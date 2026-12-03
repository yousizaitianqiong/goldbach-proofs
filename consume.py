"""Consume the pinned public GRH and AP caches on an isolated Linux runner."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import time
import zipfile
import zlib

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / 'consume-pins.json').read_bytes())
STEM = 'LFunction_ne_zero_of_half_lt_re'
WORKFLOW = '.github/workflows/ap-dependency-cache.yml'
RECIPE = ('consume.py', 'consume-pins.json', 'ap-library.sha256', 'verify.py', 'inputs.json', WORKFLOW)
LIBRARY = 'lib/lean/'
CURL = ('curl', '-q', '--fail', '--silent', '--show-error', '--location', '--proto', '=https', '--proto-redir', '=https', '--tlsv1.2', '--retry', '2', '--retry-delay', '3')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def utc():
    return datetime.now(timezone.utc).isoformat()


def sha_file(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def json_file(path, value):
    partial = path.with_suffix(path.suffix + '.tmp')
    partial.write_bytes((json.dumps(value, indent=2, sort_keys=True) + '\n').encode())
    partial.replace(path)


def load_builder():
    for name, expected in PINS['fixedBuildScripts'].items():
        require(sha_file(HERE / name) == expected, f'Changed fixed build input {name}')
    spec = importlib.util.spec_from_file_location('fixed_ap_builder', HERE / 'verify.py')
    assert spec is not None and spec.loader is not None
    builder = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(builder)
    require(builder.PINS['revision'] == PINS['upstreamCommit'], 'Fixed build source commit changed')
    return builder


def resources(work):
    meminfo = Path('/proc/meminfo').read_text().splitlines()
    mem = {k: int(v.split()[0]) for line in meminfo if (k := line.split(':', 1)[0]) in ('MemTotal', 'MemAvailable', 'SwapTotal') for v in [line.split(':', 1)[1]]}
    root = Path('/sys/fs/cgroup')
    cgroup = {key: (root/key).read_text().strip() for key in ('memory.max', 'memory.peak', 'memory.events', 'cpu.max') if (root/key).is_file()}
    return {'cpuCount':os.cpu_count(), 'memoryKiB':mem, 'cgroup':cgroup, 'diskFreeBytes':shutil.disk_usage(work).free}


def run_output(args, cwd):
    return subprocess.check_output(args, cwd=cwd).decode('utf-8').strip()


def download(url, file, max_time, expected_size, expected_sha):
    start = time.monotonic()
    partial = file.with_suffix(file.suffix+'.part')
    subprocess.run([*CURL, '--connect-timeout', '20', '--max-time', str(max_time), '--remove-on-error', '--output', str(partial), url], check=True)
    size = partial.stat().st_size
    digest = sha_file(partial)
    require(size == expected_size and digest == expected_sha, f'Release asset mismatch: {file.name}')
    partial.rename(file)
    return {'name':file.name, 'bytes':size, 'sha256':digest, 'seconds':round(time.monotonic()-start, 3)}


def script_sums():
    return {name:sha_file(HERE/name) for name in RECIPE}


def init(work, report):
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'The assets require x86_64 Linux')
    load_builder()
    report.mkdir()
    json_file(report/'identity.json', {'run':os.environ.get('GITHUB_RUN_ID'), 'attempt':os.environ.get('GITHUB_RUN_ATTEMPT'), 'commit':os.environ.get('GITHUB_SHA'), 'repository':os.environ.get('GITHUB_REPOSITORY'), 'runnerImageOS':os.environ.get('ImageOS'), 'runnerImageVersion':os.environ.get('ImageVersion'), 'platform':platform.platform(), 'initialResources':resources(work), 'pins':PINS})
    (report/'scripts.sha256').write_text(''.join(f'{digest}  {name}\n' for name,digest in sorted(script_sums().items())), encoding='ascii', newline='\n')
    shutil.copyfile(HERE/'ap-library.sha256', report/'ap-library.sha256')
    print('Initialized public receipt; runner resources:', resources(work), flush=True)


def prepare(work, report, upstream):
    builder = load_builder()
    builder.prepare(work, upstream/'lean')
    meta = json.loads((work/'environment.json').read_bytes())
    require(meta['leanBinarySHA256'] == PINS['leanBinarySHA256'] and meta['Mathlib.olean'] == PINS['mathlibRootSHA256'], 'Pinned Lean binary or Mathlib root digest differs')
    require(meta['leanCommit'] == builder.PINS['toolchainCommit'] and meta['packages']['mathlib'] == builder.PINS['mathlibCommit'], 'Unexpected environment versions')
    shutil.copyfile(work/'environment.json', report/'lean-environment.json')
    return {'toolchain':meta['leanVersion'], 'mathlib':meta['packages']['mathlib'], 'mathlibRootSHA256':meta['Mathlib.olean']}


def read_sumfile(content):
    pairs = {}
    for line in content.decode('ascii').splitlines():
        digest, path = line.split('  ', 1)
        require(re.fullmatch('[a-f0-9]{64}', digest) and path not in pairs, 'Invalid SHA-256 table')
        pairs[path] = digest
    return pairs


def git_trees(upstream):
    url = 'https://github.com/' + PINS['upstreamRepository'] + '.git'
    base = PINS['upstreamCommit']
    release = PINS['grhReleaseCommit']
    source = PINS['grhSource']
    require(run_output(['git','rev-parse','HEAD'], upstream) == base, 'Unexpected upstream checkout')
    subprocess.run(['git','fetch','-q','--no-tags','--depth=1','--filter=blob:none',url,'refs/tags/'+PINS['grhReleaseTag']],cwd=upstream,check=True)
    require(run_output(['git','rev-parse','FETCH_HEAD^{commit}'], upstream) == release, 'GRH release tag moved')
    for rev in (base,release):
        require(run_output(['git','rev-parse',rev+':'+source],upstream) == PINS['grhSourceTree'], f'GRH source tree for {rev} differs')
        for path, blob in PINS['grhPublicSourceRoots'].items():
            require(run_output(['git','rev-parse',rev+':'+source+'/'+path],upstream) == blob, path)
    names = subprocess.check_output(['git','ls-tree','-r','--name-only','-z',PINS['grhSourceTree']],cwd=upstream).decode().split('\0')
    source_oleans = {name.removesuffix('.lean')+'.olean' for name in names if name.endswith('.lean')}
    require(len(source_oleans)==803 and set(PINS['grhRoots']) <= source_oleans, 'Unexpected GRH source file count')
    return source_oleans


def get_extractor(folder):
    pin = PINS['extractor']
    src = folder/'7zz-linux.tar.xz'
    record = download(pin['url'], src, 45, pin['bytes'], pin['sha256'])
    exe = folder/'7zz'
    with tarfile.open(src, 'r:xz') as archive, exe.open('xb') as out:
        member = archive.getmember('7zz')
        require(member.isreg(), '7zz archive member type')
        data = archive.extractfile(member)
        assert data is not None
        with data:
            shutil.copyfileobj(data,out)
    exe.chmod(0o700)
    record['binarySHA256'] = sha_file(exe)
    return exe, record


def member_table(listing, prefix):
    members = {}
    for record in re.split(r'\r?\n\r?\n', listing):
        fields = dict(line.split(' = ',1) for line in record.splitlines() if ' = ' in line)
        name = fields.get('Path','')
        if not name.startswith(prefix):
            continue
        rel = name.removeprefix(prefix)
        path = PurePosixPath(rel)
        require(path.parts and '/'.join(path.parts) == rel and not path.is_absolute() and '..' not in path.parts and not re.search(r'[\x00-\x20:\\]',rel), f'Invalid GRH member: {rel!r}')
        attrs = fields.get('Attributes','').split()
        link = any(a.startswith('l') and len(a) == 10 for a in attrs) or any('Link' in key for key in fields)
        require(not link and fields.get('Encrypted','-') == '-', f'Unsupported GRH member: {rel}')
        if fields.get('Folder') == '+' or any(a.startswith('D') or (a.startswith('d') and len(a)==10) for a in attrs):
            continue
        size = int(fields['Size'])
        crc = fields.get('CRC','').upper()
        require(rel not in members and size >= 0 and (re.fullmatch('[0-9A-F]{8}',crc) or (size == 0 and not crc)), f'Missing member identity: {rel}')
        members[rel] = {'archivePath':name, 'bytes':size, 'crc32':crc}
    require(set(PINS['grhRoots']) <= set(members) and 'New/Main.olean' in members, 'GRH archive does not have the expected root hierarchy')
    return members


def verified_member(path, record):
    sha = hashlib.sha256(); crc = 0; size = 0
    with path.open('rb') as stream:
        while data := stream.read(1024*1024):
            sha.update(data); crc = zlib.crc32(data,crc); size += len(data)
    require(size == record['bytes'] and (not record['crc32'] or f'{crc:08X}' == record['crc32']), f'GRH member CRC or size mismatch: {path.name}')
    return sha.hexdigest()


def restore_grh(work, report, upstream):
    source_members = git_trees(upstream)
    require(shutil.disk_usage(work).free > 24 * 1024**3, 'GRH restore requires more than 24 GiB free disk')
    stage = work/'grh-download'
    stage.mkdir()
    url = f"https://github.com/{PINS['upstreamRepository']}/releases/download/{PINS['grhReleaseTag']}/"
    manifest = stage/'SHA256SUMS'
    manifest_receipt = download(url+manifest.name, manifest, 45, 742, PINS['grhReleaseManifestSHA256'])
    manifest_sums = read_sumfile(manifest.read_bytes())
    shutil.copyfile(manifest,report/'grh-release.sha256')
    volumes = PINS['grhVolumes']
    require(sum(v['bytes'] for v in volumes) == 6197708115 and len(volumes)==4, 'Unexpected GRH part1 volume total')
    def volume(v):
        name=v['name']
        require(manifest_sums.get(name)==v['sha256'], f'Publisher SHA-256 differs: {name}')
        item=download(url+name, stage/name, 360, v['bytes'], v['sha256'])
        item['id']=v['id']
        print('GRH volume verified:', item, flush=True)
        return item
    with ThreadPoolExecutor(max_workers=2) as pool:
        downloads=list(pool.map(volume, volumes))
    exe, extractor = get_extractor(stage)
    bundle = stage/volumes[0]['name']
    prefix = PINS['grhLibraryPrefix']
    started=time.monotonic()
    listing = run_output([str(exe),'l','-slt','-ba','-bd',str(bundle)], stage)
    members = member_table(listing, prefix)
    entries = sorted(members)
    exact_list = stage/'include.txt'
    exact_list.write_text(''.join(members[key]['archivePath']+'\n' for key in entries),encoding='utf-8',newline='\n')
    plan = {'sourceTree':PINS['grhSourceTree'], 'releaseCommit':PINS['grhReleaseCommit'], 'releaseManifest':manifest_receipt, 'volumes':downloads, 'extractor':extractor, 'listedMembers':len(members), 'listedBytes':sum(r['bytes'] for r in members.values()), 'listingSHA256':sha_bytes(listing.encode()), 'selectedPathsSHA256':sha_file(exact_list), 'listedSeconds':round(time.monotonic()-started,3)}
    json_file(report/'grh-archive.json', plan)
    require(shutil.disk_usage(work).free > plan['listedBytes'] + 2*1024**3, 'Insufficient disk for the selected GRH members')
    print('GRH extract allowlist:', len(members), 'members,', plan['listedBytes'], 'bytes', flush=True)
    dest = work/'grh'
    dest.mkdir()
    started=time.monotonic()
    subprocess.run([str(exe),'x','-y','-bd','-bso0','-bsp0','-scsUTF-8','-spd','-mmt=2','-o'+str(dest),str(bundle),'@'+str(exact_list)],cwd=stage,check=True)
    extract_seconds=round(time.monotonic()-started,3)
    lib = dest/prefix
    actual = set()
    for p in dest.rglob('*'):
        require(not p.is_symlink() and (p.is_file() or p.is_dir()), 'Unexpected extracted member type')
        if p.is_file():
            actual.add(p.relative_to(lib).as_posix())
    require(actual == set(members), 'GRH extraction differs from archive allowlist')
    started=time.monotonic()
    member_hashes = {name: verified_member(lib/name,members[name]) for name in entries}
    for name, expected in PINS['grhRoots'].items():
        require(member_hashes[name] == expected, f'GRH digest differs: {name}')
    manifest_bytes = ''.join(f'{member_hashes[name]}  {name}\n' for name in entries).encode()
    (work/'grh-members.sha256').write_bytes(manifest_bytes)
    oleans={name for name in entries if name.endswith('.olean')}
    suffixes=Counter('.'+name.split('.',1)[1] if '.' in name else '(none)' for name in entries)
    summary={**plan, 'extractedMembers':len(actual),'crcVerifiedMembers':sum(bool(m['crc32']) for m in members.values()), 'sha256VerifiedMembers':len(member_hashes), 'memberSHA256Manifest':sha_bytes(manifest_bytes), 'sizeBytes':sum(m['bytes'] for m in members.values()),'memberSuffixes':dict(suffixes), 'oleanCount':len(oleans), 'sourceOleanCount':len(source_members), 'oleansWithoutCorrespondingLeanFile':sorted(oleans-source_members)[:40], 'sourceModulesMissingOleans':sorted(source_members-oleans)[:40], 'sourceModulesMissingOleanCount':len(source_members-oleans), 'extraOleanCount':len(oleans-source_members), 'rootSHA256':{n:member_hashes[n] for n in PINS['grhRoots']}, 'extractSeconds':extract_seconds,'memberCheckSeconds':round(time.monotonic()-started,3)}
    json_file(report/'grh-archive.json',summary)
    print('Verified GRH root and', len(member_hashes), 'selected members;', len(oleans),'oleans', flush=True)
    return {'members':len(actual), 'oleans':len(oleans), 'memberSHA256Manifest':summary['memberSHA256Manifest']}


def restore_ap(work, report):
    builder = load_builder()
    pin = PINS['apArtifact']
    root = work/'ap'
    src = work/'ap-public.zip'
    url = f"https://api.github.com/repos/{pin['repository']}/actions/artifacts/{pin['artifactId']}/zip"
    fetched = subprocess.run([*CURL, '--connect-timeout', '12', '--max-time', '75', '--remove-on-error', '--output',str(src), '--write-out', '%{http_code}', url], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    status = fetched.stdout.decode('ascii').strip()
    expected = read_sumfile((HERE/'ap-library.sha256').read_bytes())
    require(len(expected)==18 and all(name.startswith(LIBRARY) for name in expected), 'Unexpected AP manifest')
    olean_paths = {LIBRARY+name.replace('.','/')+'.olean' for name in builder.ORDER}
    target = LIBRARY+builder.TARGET.replace('.','/')+'.olean'
    require(expected[target]==pin['targetSHA256'] and {p for p in expected if p.endswith('.olean')}==olean_paths, 'Expected AP olean set mismatch')
    metadata = {'publicDownloadHTTP':status,'publicCurlExit':fetched.returncode,'reference':pin, 'mode':'pending'}
    json_file(report/'ap-cache.json', metadata)
    start = time.monotonic()
    if fetched.returncode == 0:
        require(status == '200' and src.stat().st_size == pin['bytes'] and sha_file(src) == pin['sha256'], 'AP artifact ZIP does not match the fixed digest')
        with zipfile.ZipFile(src) as bundle:
            table = bundle.read('SHA256SUMS')
            require(sha_bytes(table)==pin['manifestSHA256'], 'AP artifact manifest digest')
            require({p:h for p,h in read_sumfile(table).items() if p.startswith(LIBRARY)}==expected, 'AP archive libraries differ')
            require(len(set(bundle.namelist()))==len(bundle.namelist()), 'Duplicate AP archive paths')
            for name in expected:
                dest=(root/name)
                dest.parent.mkdir(parents=True,exist_ok=True)
                with bundle.open(name) as reader, dest.open('xb') as writer:
                    shutil.copyfileobj(reader,writer)
        mode='downloaded-public-artifact'
    else:
        print(f'AP artifact anonymous HTTP {status}, curl exit {fetched.returncode}. Building from the pinned public sources.',flush=True)
        builder.build(work, root)
        mode='rebuilt-fixed-sources'
    actual = {p.relative_to(root).as_posix():sha_file(p) for p in (root/LIBRARY).rglob('*') if p.is_file()}
    require(actual.keys() == expected.keys(), 'AP library file set differs')
    different = sorted(k for k,v in actual.items() if v != expected[k])
    metadata.update({'mode':mode,'libraryFiles':len(actual),'actualLibrarySHA256':actual,'referenceSHA256Mismatches':different,'targetSHA256':actual[target], 'seconds':round(time.monotonic()-start,3)})
    json_file(report/'ap-cache.json',metadata)
    require(not (set(different)&olean_paths), 'AP .olean byte comparison failed against the fixed artifact')
    print('Verified 9 AP oleans. Mode:',mode,'target SHA-256:',actual[target],flush=True)
    return {'mode':mode, 'publicDownloadHTTP':status, 'libraryFiles':len(actual),'targetSHA256':actual[target]}


def lean_search(work, builder):
    project=work/'project'
    bin_dir=work/builder.DIST/'bin'
    home=work/'probe-home'
    home.mkdir()
    env={'PATH':str(bin_dir)+':/usr/bin:/bin','HOME':str(home),'LC_ALL':'C.UTF-8','LEAN_NUM_THREADS':'2','LEAN_SYSROOT':str(work/builder.DIST)}
    query='import os,json; print(json.dumps({k:os.environ.get(k, "") for k in ("LEAN_PATH", "LD_LIBRARY_PATH")}))'
    settings=json.loads(subprocess.check_output([str(bin_dir/'lake'),'env','python3','-I','-c',query],cwd=project,env=env))
    def resolved(key):
        return [(project / p).resolve() for p in settings[key].split(':') if p]
    packages=(project/'.lake/packages').resolve()
    toolchain=(work/builder.DIST).resolve()
    deps=[p for p in resolved('LEAN_PATH') if p!=(project/'.lake/build/lib/lean').resolve()]
    local_build=(project/'.lake/build').resolve()
    dynamic=[p for p in resolved('LD_LIBRARY_PATH') if not p.is_relative_to(local_build)]
    require(all(p.is_relative_to(packages) or p.is_relative_to(toolchain) for p in deps+dynamic), 'Unexpected locked Lean search root')
    require((packages/'mathlib/.lake/build/lib/lean').resolve() in deps, 'Mathlib is absent from the consumer search path')
    env['LEAN_PATH']=':'.join(str(p) for p in [work/'grh'/PINS['grhLibraryPrefix'],work/'ap/lib/lean',*deps])
    env['LD_LIBRARY_PATH']=':'.join(map(str,dynamic))
    return bin_dir/'lean',env


def probe(work, report, lean, env, cwd, case, args):
    started_utc = utc()
    started = time.monotonic()
    bound = PINS['leanTimeoutSeconds'][case]
    out = report/(case+'.stdout.txt')
    err = report/(case+'.stderr.txt')
    metric = work/(case+'.time')
    trace = work/(case+'.exec')
    command = ['/usr/bin/timeout','--kill-after=8s',str(bound)+'s','/usr/bin/time','-f','maxRSSKiB=%M\nexitCode=%x\nwallSeconds=%e','-o',str(metric),'/usr/bin/strace','-f','-qq','--seccomp-bpf','-e','trace=execve,execveat','-s','300','-o',str(trace),str(lean),*args]
    before=resources(work)
    with out.open('xb') as stdout, err.open('xb') as stderr:
        proc=subprocess.run(command,cwd=cwd,env=env,stdout=stdout,stderr=stderr)
    metrics = metric.read_text().splitlines() if metric.is_file() else []
    execs = [s for s in trace.read_text().splitlines() if 'execve' in s] if trace.is_file() else []
    result = {'startedUtc':started_utc, 'endedUtc':utc(), 'exit':proc.returncode,'boundSeconds':bound,'seconds':round(time.monotonic()-started,3), 'args':args, 'stdoutBytes':out.stat().st_size,'stderrBytes':err.stat().st_size, 'stdoutSHA256':sha_file(out),'stderrSHA256':sha_file(err), 'time':dict(line.split('=',1) for line in metrics if '=' in line), 'singleLeanExec':len(execs)==1 and f'execve("{lean}"' in execs[0], 'execCount':len(execs),'resourcesBefore':before,'resourcesAfter':resources(work)}
    json_file(report/(case+'.json'),result)
    print(case, 'exit',proc.returncode,'seconds',result['seconds'],'maxRSSKiB',result['time'].get('maxRSSKiB'),'stdout bytes',result['stdoutBytes'],'stderr bytes',result['stderrBytes'],flush=True)
    if case!='deps':
        for path in (out,err):
            if path.stat().st_size:
                print(path.read_text(encoding='utf-8',errors='replace'),end='',flush=True)
    return result


def axiom_result(text, name):
    match=re.search("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",text,re.S)
    if match:
        return [part.strip() for part in match[1].split(',') if part.strip()]
    if f"'{name}' does not depend on any axioms" in text:
        return []
    return None


def consume(work, report):
    builder=load_builder()
    lean,env=lean_search(work,builder)
    require(sha_file(lean)==PINS['leanBinarySHA256'], 'Consumer Lean binary digest')
    cwd=work/'empty-consumer'
    cwd.mkdir()
    initial_entries=list(cwd.iterdir())
    require(not initial_entries, 'Consumer directory was not empty')
    imports=['Main',*builder.ORDER]
    header=''.join(f'import {name}\n' for name in imports)+'\n'
    cases={
        'deps':('Deps.lean',''),
        'types':('Check.lean',f'#check {builder.TARGET} {STEM}\n'),
        'grh-axioms':('GrhAxioms.lean',f'#print axioms {STEM}\n'),
        'ap-axioms':('ApAxioms.lean',f'#print axioms {builder.TARGET}\n')
    }
    probes={}
    for key,(name,body) in cases.items():
        text=header+body
        (cwd/name).write_bytes(text.encode())
        probes[key]={'file':name,'source':text,'sha256':sha_bytes(text.encode())}
    json_file(report/'probes.json',probes)
    res=probe(work,report,lean,env,cwd,'deps',['--deps',cases['deps'][0]])
    require(res['exit']==0 and res['singleLeanExec'], 'Lean --deps failed')
    out=report/'deps.stdout.txt'
    paths={Path(line.strip()).resolve() for line in out.read_text().splitlines() if line.strip().endswith('.olean')}
    ap=read_sumfile((HERE/'ap-library.sha256').read_bytes())
    grh_root=work/'grh'/PINS['grhLibraryPrefix']
    observed={}
    for name in imports:
        p=grh_root/'Main.olean' if name=='Main' else work/'ap'/('lib/lean/'+name.replace('.','/')+'.olean')
        expected=PINS['grhRoots']['Main.olean'] if name=='Main' else ap[p.relative_to(work/'ap').as_posix()]
        digest=sha_file(p)
        require(p.resolve() in paths and digest==expected, f'Unverified Lean path: {name}')
        observed[name]={'path':str(p.resolve()),'sha256':digest}
    stat=grh_root/'Statements.olean'
    require(sha_file(stat)==PINS['grhRoots']['Statements.olean'], 'GRH Statements.olean digest')
    json_file(report/'resolution.json',{'imports':observed,'grhStatements':{'path':str(stat.resolve()),'sha256':sha_file(stat)},'consumerWasEmpty':not initial_entries, 'searchRoots':env['LEAN_PATH'].split(':')})
    results={case:probe(work,report,lean,env,cwd,case,[cases[case][0]]) for case in ('types','grh-axioms','ap-axioms')}
    grh = axiom_result((report/'grh-axioms.stdout.txt').read_text(),STEM)
    control = axiom_result((report/'ap-axioms.stdout.txt').read_text(),builder.TARGET)
    types = (report/'types.stdout.txt').read_text()
    type_present = builder.TARGET in types and STEM in types and ':' in types
    summary={'exitCodes':{case:r['exit'] for case,r in results.items()},'seconds':{case:r['seconds'] for case,r in results.items()},'typeOutputPresent':type_present,'grhAxioms':grh,'apAxioms':control}
    json_file(report/'diagnostics.json',summary)
    require(all(r['exit']==0 and r['singleLeanExec'] for r in results.values()) and type_present and grh is not None and control is not None, 'See the independently recorded Lean diagnostic outcomes')
    return summary


def phase(name, work, report, args):
    funcs={'prepare':prepare,'grh':restore_grh,'ap':restore_ap,'consume':consume}
    record={'startedUtc':utc(),'status':'started','before':resources(work)}
    timer=time.monotonic()
    path=report/(name+'-stage.json')
    json_file(path,record)
    try:
        record.update({'result':funcs[name](work,report,*args),'status':'success','exit':0})
    except Exception as error:
        record.update({'status':'failure','exit':1,'error':f'{type(error).__name__}: {error}'})
        print(record['error'],file=sys.stderr,flush=True)
        raise
    finally:
        record.update({'endedUtc':utc(),'seconds':round(time.monotonic()-timer,3),'after':resources(work)})
        json_file(path,record)


def finalize(report):
    allowed={'.json','.txt','.sha256'}
    paths=sorted(p for p in report.iterdir() if p.is_file())
    require(all(p.suffix in allowed and not p.is_symlink() for p in paths), 'Unexpected evidence file')
    require(sum(p.stat().st_size for p in paths)<1024*1024,'Evidence exceeds the short text budget')
    sums=''.join(f'{sha_file(p)}  {p.name}\n' for p in paths)
    (report/'SHA256SUMS').write_text(sums,encoding='ascii',newline='\n')
    print('Report:',len(paths),'text files; SHA256SUMS',sha_bytes(sums.encode()),flush=True)


def main():
    action,*args=sys.argv[1:]
    args=[Path(a).resolve() for a in args]
    if action=='init':
        init(*args)
    elif action=='finalize':
        finalize(*args)
    else:
        work,report,*rest=args
        phase(action,work,report,rest)


if __name__=='__main__':
    main()
