#!/usr/bin/env bash
# Full offline replay in a disposable copy.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
sha256sum --strict --check SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/verify" "$work/paper" "$work/RQ" "$work/checks"
cp lean-toolchain lakefile.toml lake-manifest.json Audit.lean Report.lean RQ.lean "$work/"
cp RQ/*.lean "$work/RQ/"
cp verify/*.py verify/join.cpp verify/foundations.sha256 "$work/verify/"
cp checks/*.py "$work/checks/"
cp paper/main.tex "$work/paper/"
cd "$work"
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|partial|csimp|grind)\b' *.lean RQ/*.lean; then exit 1; fi
if grep -h '^import ' *.lean RQ/*.lean | grep -Ev '^import (Init|RQ(\.[A-Za-z]+)?)$'; then exit 1; fi
python3 -W error verify/scan.py >verify/cycles.txt
cmp "$root/verify/cycles.txt" verify/cycles.txt
python3 -W error checks/check_quotations.py
lake build --wfail
lake env lean Audit.lean >verify/axioms.txt
python3 -W error checks/audit.py verify/axioms.txt
cmp "$root/verify/axioms.txt" verify/axioms.txt
lake env lean Report.lean >verify/endpoints.txt
cmp "$root/verify/endpoints.txt" verify/endpoints.txt
pytest -v -W error -p no:cacheprovider verify
python3 -W error -u verify/run.py | tee verify/results.txt
diff -u "$root/verify/results.txt" verify/results.txt
python3 -W error checks/check_independent_sympy.py | tee independent.txt
tail -1 independent.txt | grep -Fx 'ALL INDEPENDENT CHECKS PASSED'
cd paper
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode main.tex >"pass$pass.txt" || {
        tail -40 "pass$pass.txt"
        exit 1
    }
done
if grep -iE 'warning|overfull|underfull' main.log; then exit 1; fi
pdftotext -layout main.pdf main.txt
if grep -nE '[~—–]|--' main.tex main.txt; then exit 1; fi
grep -Fx '\author{Lluis Eriksson}' main.tex
pdfinfo main.pdf | grep -E '^Author: +Lluis Eriksson$'
pdfinfo main.pdf | grep -E '^Pages: +[1-9][0-9]+$'
python3 - <<'PY'
from pathlib import Path
from subprocess import check_output
info = check_output(['pdfinfo','main.pdf'],text=True)
title, = (r[6:].strip() for r in info.splitlines() if r.startswith('Title:'))
typeset = ' '.join(Path('main.txt').read_text().split('Lluis Eriksson')[0].split())
if title!=typeset:
    raise ValueError((title,typeset))
print('Title matches the typeset heading.')
PY
cmp main.pdf "$root/paper/main.pdf"
cd "$root"
sha256sum --strict --check --quiet SHA256SUMS
echo "Replay complete"
