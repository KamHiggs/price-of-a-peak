"""Local replay receipt. Supply an independently retained manifest digest."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "MANIFEST.sha256"


def check(pin):
    raw = MANIFEST.read_bytes()
    if sha256(raw).hexdigest()!=pin:
        raise ValueError('wrong manifest digest')
    paths = set()
    for line in raw.decode().splitlines():
        digest, name = line.split('  ',1)
        dest = ROOT/name
        if (name in paths or not dest.resolve().is_relative_to(ROOT) or
                dest.resolve()!=dest or not dest.is_file() or dest==MANIFEST):
            raise ValueError('invalid manifest path')
        paths.add(name)
        if sha256(dest.read_bytes()).hexdigest()!=digest:
            raise ValueError('changed file '+name)
    files = set()
    for file in ROOT.rglob('*'):
        relative = file.relative_to(ROOT)
        if relative.parts[0]=='.git':
            continue
        if file.is_symlink():
            raise ValueError('unexpected symlink')
        if file!=MANIFEST and not file.is_dir():
            files.add(relative.as_posix())
    if paths!=files:
        raise ValueError('file set changed, use a fresh extraction')
    return len(paths)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pin',required=True)
    parser.add_argument('--lean',action='store_true')
    args = parser.parse_args()
    report = dict(schema=1,status='hold',python=platform.python_version(),manifest=args.pin,
                  lean='pending' if args.lean else 'skipped',replay='pending')
    try:
        if sys.version_info < (3,11):
            raise ValueError("use Python 3.11 or newer")
        report['files'] = check(args.pin)
        cmd = [sys.executable,'-IBS','verify.py']
        result = subprocess.run(cmd+([] if args.lean else ['--python-only']),
                                cwd=ROOT,capture_output=True,timeout=600)
        sys.stderr.buffer.write(result.stdout+result.stderr)
        if result.returncode or b'PASS' not in result.stdout:
            raise ValueError('replay failed, see the diagnostic stream')
        if args.lean:
            if not any(line.startswith(b"'Protocol.exact' ") and b'axioms' in line
                       for line in result.stdout.splitlines()):
                raise ValueError('missing proof audit')
            report['lean']='4.24.0 passed'
        check(args.pin)
        report.update(status='reproduced',replay='passed')
    except (ValueError,OSError,subprocess.TimeoutExpired) as e:
        report['reason']=str(e)
    print(json.dumps(report,sort_keys=True))
    return 0 if report['status']=='reproduced' else 1


if __name__=='__main__':
    raise SystemExit(run())
