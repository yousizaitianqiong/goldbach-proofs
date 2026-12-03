"""Build the pinned public library on Linux. See .github/workflows/ap-dependency-cache.yml."""
import hashlib
import json
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / 'inputs.json').read_bytes())
VERSION = '4.36.0'
DIST = f'lean-{VERSION}-linux'
WORKFLOW = '.github/workflows/ap-dependency-cache.yml' if (HERE / '.github/workflows/ap-dependency-cache.yml').is_file() else 'workflow.yml'
ORDER = PINS['order']
TARGET = PINS['target']


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def write_json(path, value):
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + '\n').encode())


def output(args, cwd, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env).decode().strip()


def audit(source, dest=None, git_objects=False):
    files = {item['path'] for item in PINS['files']}
    actual = {p.relative_to(source).as_posix() for p in source.rglob('*') if p.is_file()}
    require(actual == files, f'Source path set differs: {actual ^ files}')
    local = {}
    for item in PINS['files']:
        path = item['path']
        if git_objects:
            spec = f"{PINS['revision']}:{PINS['sourceRoot']}/{path}"
            data = subprocess.check_output(['git', '-C', str(source.parent), 'cat-file', 'blob', spec])
        else:
            data = (source / path).read_bytes()
        blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        require((blob, sha(data), len(data)) == (item['blob'], item['sha256'], item['bytes']), path)
        lf = data.replace(b'\r\n', b'\n')
        require(b'\r' not in lf and b'\0' not in lf and not lf.startswith(b'\xef\xbb\xbf'), path)
        require(data.count(b'\r\n') == item['crlf'] and sha(lf) == item['lfSha256'], path)
        if 'module' in item:
            text = lf.decode('utf-8')
            imports = re.findall(r'^import[ \t]+([\w.]+)[ \t]*$', text, flags=re.M)
            name = item['module']
            require(imports == item['imports'] and lf.endswith(b'\n'), f'Import/LF check: {name}')
            require(re.search(r'^theorem\s+' + re.escape(name) + r'\s*:', text, flags=re.M), name)
            local[name] = [i for i in imports if i.split('.')[0] != 'Mathlib']
        if dest is not None:
            target = dest / path
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open('xb') as stream:
                stream.write(data)
    order = []

    def visit(name):
        if name not in order:
            for dep in local[name]:
                visit(dep)
            order.append(name)

    visit(TARGET)
    require(order == ORDER and set(order) == set(local) and len(order) == 9, 'Project closure mismatch')
    cfg = tomllib.loads((source / 'lakefile.toml').read_text(encoding='utf-8'))
    lib = next(x for x in cfg['lean_lib'] if x['name'] == 'Conjectures')
    require(lib == {'name':'Conjectures', 'globs':['Conjectures.+']} and not any(k in cfg for k in ('moreLeanArgs', 'leanOptions', 'weakLeanArgs')), 'Unexpected elaborator options')
    for script in ('verify.py', 'inputs.json', WORKFLOW):
        raw = (HERE / script).read_bytes()
        require(b'\r' not in raw and raw.endswith(b'\n'), f'Script is not LF: {script}')
    print('Verified fixed Git blobs, SHA-256, newline counts and the nine-module import order.', flush=True)


def packages(project):
    return json.loads((project / 'lake-manifest.json').read_bytes())['packages']


def check_packages(project):
    revisions = {}
    for pkg in packages(project):
        path = project / '.lake/packages' / pkg['name']
        observed = output(['git', 'rev-parse', 'HEAD'], path)
        require(observed == pkg['rev'] and output(['git', 'remote', 'get-url', 'origin'], path) == pkg['url'], pkg['name'])
        revisions[pkg['name']] = observed
    require(revisions['mathlib'] == PINS['mathlibCommit'], 'Mathlib revision')
    return revisions


def prepare(work, source):
    project = work / 'project'
    audit(source, project, git_objects=True)
    archive = f'{DIST}.tar.zst'
    url = f'https://github.com/leanprover/lean4/releases/download/v{VERSION}/{archive}'
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        path = Path(tmp) / archive
        subprocess.run(['curl', '--proto', '=https', '--tlsv1.2', '-fsSL', '--retry', '3', '-o', str(path), url], check=True)
        require(file_sha(path) == PINS['toolchainArchiveSHA256'], 'Lean release digest')
        subprocess.run(['tar', '--zstd', '-xf', str(path), '-C', str(work)], check=True)
    bin_dir = work / DIST / 'bin'
    env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ['PATH'], MATHLIB_NO_CACHE_ON_UPDATE='1', GIT_TERMINAL_PROMPT='0')
    lean = str(bin_dir / 'lean')
    version = output([lean, '--version'], project, env)
    commit = output([lean, '--githash'], project, env)
    require(commit == PINS['toolchainCommit'] and f'version {VERSION},' in version, version)
    print(version, flush=True)
    for pkg in packages(project):
        require(pkg['type'] == 'git' and pkg['subDir'] is None and re.fullmatch('[a-f0-9]{40}', pkg['rev']), pkg['name'])
        require(re.fullmatch(r'https://github\.com/(leanprover-community|leanprover)/[\w-]+', pkg['url']), pkg['url'])
        path = project / '.lake/packages' / pkg['name']
        path.mkdir(parents=True)
        for args in (['init', '-q'], ['remote', 'add', 'origin', pkg['url']], ['fetch', '-q', '--no-tags', '--depth=1', 'origin', pkg['rev']], ['checkout', '-q', '--detach', 'FETCH_HEAD']):
            subprocess.run(['git', *args], cwd=path, env=env, check=True)
    revisions = check_packages(project)
    mathlib = project / '.lake/packages/mathlib'
    require((mathlib / 'lean-toolchain').read_bytes() == (project / 'lean-toolchain').read_bytes(), 'Mathlib toolchain mismatch')
    before = shutil.disk_usage(work).free
    with tempfile.TemporaryDirectory(prefix='mathlib-cache-', dir=work) as tmp:
        env['MATHLIB_CACHE_DIR'] = tmp
        subprocess.run([str(bin_dir/'lake'), 'exe', 'cache', 'get', '--cache-from=master', 'Mathlib'], cwd=project, env=env, check=True)
    root_olean = mathlib / '.lake/build/lib/lean/Mathlib.olean'
    require(root_olean.is_file() and check_packages(project) == revisions, 'Incomplete cache or dependency pins')
    metadata = {'leanVersion':version, 'leanCommit':commit, 'leanBinarySHA256': file_sha(Path(lean)), 'lakeVersion':output([str(bin_dir/'lake'), '--version'], project, env), 'packages':revisions, 'Mathlib.olean':file_sha(root_olean), 'officialMathlibCache':'master', 'freeBytesBeforeCache':before, 'freeBytesAfterCache':shutil.disk_usage(work).free, 'threads':int(env.get('LEAN_NUM_THREADS','2')), 'runnerArchitecture':platform.machine()}
    write_json(work / 'environment.json', metadata)
    print('Pinned Mathlib root', metadata['Mathlib.olean'], 'free bytes', metadata['freeBytesAfterCache'], flush=True)


def lean_run(lean, args, cwd, env, log, traces):
    start = time.monotonic()
    cmd = [str(lean), *map(str, args)]
    tracer = shutil.which('strace')
    if tracer is None:
        raise RuntimeError('The Ubuntu runner needs strace for the compiler process audit')
    trace = traces / (log.stem + '.exec')
    proc = subprocess.run([tracer, '-f', '-qq', '--seccomp-bpf', '-e', 'trace=execve,execveat', '-s', '400', '-o', str(trace), *cmd], cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(proc.stdout)
    seconds = round(time.monotonic() - start, 3)
    if proc.returncode:
        print(proc.stdout.decode('utf-8', errors='replace')[-18000:], flush=True)
    require(proc.returncode == 0, f'{log.stem}: Lean exited {proc.returncode}')
    execs = [s for s in trace.read_text().splitlines() if 'execve' in s]
    require(len(execs) == 1 and f'execve("{lean}"' in execs[0], f'Unexpected executable(s) in {log.stem}: {execs[:4]}')
    print(f'{log.stem}: exit 0 in {seconds}s', flush=True)
    return {'exit':proc.returncode, 'seconds':seconds, 'execCount':len(execs), 'args':list(map(str,args))}


def compile_module(name, cwd, lean, env, log, traces):
    stem = Path(*name.split('.'))
    lib = Path('.lake/build/lib/lean') / stem
    ir = Path('.lake/build/ir') / stem
    for p in (lib, ir):
        (cwd / p).parent.mkdir(parents=True, exist_ok=True)
    args = ['--root=.', '-o', lib.with_suffix('.olean'), '-i', lib.with_suffix('.ilean'), '-c', ir.with_suffix('.c'), stem.with_suffix('.lean')]
    require(not (cwd / lib.with_suffix('.olean')).exists(), f'Existing project artifact: {name}')
    print('Compiling', name, flush=True)
    result = lean_run(lean, args, cwd, env, log, traces)
    for p in (lib.with_suffix('.olean'), lib.with_suffix('.ilean'), ir.with_suffix('.c')):
        require((cwd / p).stat().st_size > 0, str(p))
    return result


def collect(build, output_dir):
    allowed = {Path(*name.split('.')).as_posix() for name in ORDER}
    for top in ('lib/lean', 'ir'):
        for src in sorted((build/top).rglob('*')):
            if src.is_file():
                rel = src.relative_to(build/top)
                require(rel.as_posix().split('.',1)[0] in allowed and not src.is_symlink(), str(rel))
                dst = output_dir / top / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
    oleans = list((output_dir/'lib/lean').rglob('*.olean'))
    require(len(oleans) == 9 and all(o.stat().st_size for o in oleans), 'Packaged olean count')


def build(work, artifact):
    project = work / 'project'
    bin_dir = work / DIST / 'bin'
    lean = bin_dir / 'lean'
    lake = bin_dir / 'lake'
    artifact.mkdir()
    evidence = artifact / 'evidence'
    traces = evidence / 'exec'
    traces.mkdir(parents=True)
    revisions = check_packages(project)
    metadata = json.loads((work / 'environment.json').read_bytes())
    require(revisions == metadata['packages'] and output([str(lean),'--githash'], project) == PINS['toolchainCommit'], 'Build environment changed')
    keys = ('LEAN_PATH', 'LD_LIBRARY_PATH', 'LEAN_SYSROOT')
    command = 'import json,os; print(json.dumps({k:os.environ[k] for k in ' + repr(keys) + ' if k in os.environ}))'
    settings = json.loads(output([str(lake), 'env', 'python3', '-I', '-c', command], project))
    def absolute_dirs(key):
        return [str((project / p).resolve()) for p in settings.get(key,'').split(os.pathsep) if p]
    home = work / 'compiler-home'
    home.mkdir()
    env = {'PATH':str(bin_dir) + ':/usr/bin:/bin', 'HOME':str(home), 'LC_ALL':'C.UTF-8', 'LEAN_NUM_THREADS':str(metadata['threads']), 'LEAN_SYSROOT':str(work/DIST), 'LD_LIBRARY_PATH':os.pathsep.join(absolute_dirs('LD_LIBRARY_PATH'))}
    local_lib = (project / '.lake/build/lib/lean').resolve()
    search = absolute_dirs('LEAN_PATH')
    deps = [p for p in search if Path(p) != local_lib]
    packages_dir = (project / '.lake/packages').resolve()
    toolchain = (work / DIST).resolve()
    require(all(Path(p).is_relative_to(packages_dir) or Path(p).is_relative_to(toolchain) for p in deps), 'Unexpected library search root')
    env['LEAN_PATH'] = os.pathsep.join([str(local_lib), *deps])
    stats = {}
    for name in ORDER:
        item = next(row for row in PINS['files'] if row.get('module') == name)
        require(file_sha(project/item['path']) == item['sha256'], name)
        stats[name] = compile_module(name, project, lean, env, evidence / (name.split('.')[-1] + '.log'), traces)
    collect(project / '.lake/build', artifact)
    lf_checks = []
    for item in PINS['files']:
        if item['crlf']:
            name = item['module']
            alt = work / 'strict-lf'
            src = alt / item['path']
            src.parent.mkdir(parents=True, exist_ok=True)
            lf = (project/item['path']).read_bytes().replace(b'\r\n', b'\n')
            require(sha(lf) == item['lfSha256'] and b'\r' not in lf, name)
            src.write_bytes(lf)
            result = compile_module(name, alt, lean, env, evidence/'strict-lf.log', traces)
            outputs = {}
            alt_build = alt / '.lake/build'
            for f in sorted(alt_build.rglob('*')):
                if f.is_file():
                    rel = f.relative_to(alt_build)
                    outputs[rel.as_posix()] = {'upstream': file_sha(artifact/rel), 'strictLF':file_sha(f)}
            lf_checks.append({'module':name, 'rawSHA256':item['sha256'], 'lfSHA256':item['lfSha256'], 'crlf':item['crlf'], 'compile':result, 'outputHashes':outputs})
    env['LEAN_PATH'] = os.pathsep.join([str(artifact / 'lib/lean'), *deps])
    probe_dir = work / 'consumer'
    probe_dir.mkdir()
    probe = probe_dir / 'Axioms.lean'
    text = '\n'.join('import ' + name for name in ORDER) + '\n\nset_option pp.width 300\n' + '\n'.join('#print axioms ' + name for name in ORDER) + '\n'
    probe.write_bytes(text.encode())
    shutil.copyfile(probe, evidence/probe.name)
    resolution = lean_run(lean, ['--deps', probe.name], probe_dir, env, evidence/'resolution.log', traces)
    paths = {Path(line.strip()).resolve() for line in (evidence/'resolution.log').read_text().splitlines() if line.strip().endswith('.olean')}
    imports = {}
    for name in ORDER:
        rel = Path('lib/lean', *name.split('.')).with_suffix('.olean')
        require((artifact/rel).resolve() in paths, f'{name} did not resolve to the packaged library')
        imports[name] = {'path':rel.as_posix(), 'sha256':file_sha(artifact/rel)}
    probe_run = lean_run(lean, [probe.name], probe_dir, env, evidence/'axioms.log', traces)
    out = (evidence/'axioms.log').read_text()
    axioms = {}
    for name in ORDER:
        m = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", out)
        if m:
            axioms[name] = [x.strip() for x in m[1].split(',') if x.strip()]
        else:
            require("'" + name + "' does not depend on any axioms" in out, f'Missing real #print axioms for {name}')
            axioms[name] = []
    for f in ('verify.py', 'inputs.json', WORKFLOW):
        src = HERE/f
        dst = artifact/'recipe'/('workflow.yml' if f == WORKFLOW else f)
        dst.parent.mkdir(exist_ok=True)
        shutil.copyfile(src,dst)
    for item in PINS['files']:
        target = artifact/'source'/item['path']
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(project/item['path'],target)
    write_json(evidence/'environment.json', metadata)
    write_json(evidence/'result.json', {'sourceRevision':PINS['revision'],'driverRevision':os.getenv('GITHUB_SHA'),'runId':os.getenv('GITHUB_RUN_ID'),'attempt':os.getenv('GITHUB_RUN_ATTEMPT'),'order':ORDER,'compilerRuns':stats,'strictLF':lf_checks,'resolution':resolution,'resolvedLibraries':imports,'axiomProbe':probe_run,'axioms':axioms})
    sums = [file_sha(f) + '  ' + f.relative_to(artifact).as_posix() for f in sorted(artifact.rglob('*')) if f.is_file()]
    (artifact/'SHA256SUMS').write_bytes(('\n'.join(sums)+'\n').encode())
    print(out, flush=True)
    print('Verified', len(ORDER), 'module imports,', len(axioms), 'axiom queries and', len(sums), 'manifest entries.', flush=True)


if __name__ == '__main__':
    action, *params = sys.argv[1:]
    paths = [Path(p).resolve() for p in params]
    if action == 'audit' and len(paths) == 1:
        audit(paths[0])
    elif action == 'prepare' and len(paths) == 2:
        prepare(*paths)
    elif action == 'build' and len(paths) == 2:
        build(*paths)
    else:
        raise SystemExit('verify.py audit SOURCE | prepare WORK UPSTREAM/lean | build WORK ARTIFACT')
