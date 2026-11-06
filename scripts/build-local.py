#!/usr/bin/env python3
"""Build repository Lean modules using existing dependency artifacts, without invoking Lake builds."""
import concurrent.futures
import os
import fcntl
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r'^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)', re.M)


def main():
    os.chdir(ROOT)
    sources = {'.'.join(p.with_suffix('').parts): p for p in ROOT.relative_to(ROOT).glob('*.lean')
               if p.name != 'lakefile.lean'}
    sources.update({'.'.join(p.with_suffix('').parts): p for p in Path('LeanVmSecurity').rglob('*.lean')})
    sources.update({'.'.join(p.relative_to('tests').with_suffix('').parts): p
                    for p in Path('tests').rglob('*.lean')})
    roots = sys.argv[1:] or ['LeanVmSecurityTests']
    imports = {m: set(IMPORT.findall(p.read_text())) for m, p in sources.items()}
    required = set()
    external = set()

    def visit(module):
        if module not in sources:
            external.add(module)
        elif module not in required:
            required.add(module)
            for dep in imports[module]:
                visit(dep)

    for module in roots:
        visit(module)
    lean_paths = [Path(p) for p in os.environ['LEAN_PATH'].split(':') if p]
    for module in sorted(external):
        name = Path(*module.split('.')).with_suffix('.olean')
        if not any((path / name).exists() for path in lean_paths):
            raise SystemExit(f'Missing dependency artifact: {module}; dependency builds are forbidden')
    done = set()
    running = {}
    pending = set(required)

    def build(module):
        source = sources[module]
        target = Path('.lake/build/lib/lean', *module.split('.')).with_suffix('.olean')
        ir = Path('.lake/build/ir', *module.split('.')).with_suffix('.c')
        target.parent.mkdir(parents=True, exist_ok=True)
        ir.parent.mkdir(parents=True, exist_ok=True)
        with target.with_suffix('.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            deps = [Path('.lake/build/lib/lean', *m.split('.')).with_suffix('.olean')
                    for m in imports[module] if m in sources]
            if not module.startswith('LeanVmSecurityTests') and target.exists() and target.stat().st_mtime > max([source.stat().st_mtime] +
                    [p.stat().st_mtime for p in deps]):
                return module, ''
            result = subprocess.run(['lean', '-DwarningAsError=true', '-o', str(target), '-i', str(target.with_suffix('.ilean')),
                                     '-c', str(ir), str(source)], text=True, capture_output=True)
            if result.returncode or re.search(r'\bwarning:', result.stdout + result.stderr):
                target.unlink(missing_ok=True)
                target.with_suffix('.ilean').unlink(missing_ok=True)
                raise RuntimeError(f'{module}\n{result.stdout}{result.stderr}')
            return module, result.stdout + result.stderr

    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        while pending or running:
            for module in sorted(pending):
                if (imports[module] & required) <= done and len(running) < 3:
                    running[pool.submit(build, module)] = module
            pending -= set(running.values())
            if not running:
                raise SystemExit(f'Import cycle: {sorted(pending)}')
            completed, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in completed:
                del running[future]
                try:
                    module, output = future.result()
                except Exception as error:
                    for other in running:
                        other.cancel()
                    raise SystemExit(str(error))
                done.add(module)
                print(f'Checked {module}', flush=True)
                if output:
                    print(output, end='', flush=True)


if __name__ == '__main__':
    main()
