"""Audit exactly the public theorem declarations of the Init library."""
from pathlib import Path
import re
import sys

names = []
for p in sorted(Path('RQ').glob('*.lean'))+[Path('RQ.lean')]:
    names += re.findall(r'^(?:@\[simp\] )?theorem (\w+)',p.read_text(),re.M)
names = sorted('RQ.'+n for n in names)
source = 'import RQ\n\n'+''.join('#print axioms '+n+'\n' for n in names)
if sys.argv[1:] == ['write']:
    Path('Audit.lean').write_text(source)
    sys.exit(0)
if source != Path('Audit.lean').read_text() or not names or len(set(names)) != len(names):
    raise ValueError('incomplete theorem list')
seen = []
for line in Path(sys.argv[1]).read_text().splitlines():
    match = re.fullmatch(r"'([.\w]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
    if not match:
        raise ValueError(line)
    seen.append(match[1])
    if match[2] and set(match[2].split(', '))-{'propext','Quot.sound','Classical.choice'}:
        raise ValueError(line)
if seen != names:
    raise ValueError('incomplete audit')
print(len(names),'theorems audited')
