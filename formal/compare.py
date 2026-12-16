"""Optional local data comparison. The formal proof does not import this file."""
from hashlib import sha256
from pathlib import Path
import re

here = Path(__file__).resolve().parent
proof = (here / 'Witness.lean').read_text(encoding='utf-8')
data = (here.parent / 'outputs/candidate/candidate.txt').read_bytes()
terms = (here.parent / 'data/b006617.txt').read_bytes()
for raw, digest in [(data, 'be8a433c601ba441386ffaa5d502caafcebcb825f9fb86c88981135600cc9365'),
                    (terms, 'b63d97ae2573b0e102cd7d44a94611e3b0b10773268561a8ecd00fc03fa0c40a')]:
    if sha256(raw).hexdigest() != digest:
        raise SystemExit('Phase A input mismatch')
    print('SHA256', digest)
for n, w in [(17, 105), (16, 97)]:
    section = proof.split(f'def witness{n} :')[1].split(']')[0]
    rows = re.findall(r'0b([01]+)', section)
    block = data.decode('ascii').split(f'n {n} weight {w}\n')[1].splitlines()
    expected = [line.split()[1] for line in block[1:n+1]]
    if len(rows) != n or rows != expected or any(len(row) != n+1 for row in rows):
        raise SystemExit(f'Witness mismatch at {n}')
    if f'{n} {w+1}' not in terms.decode('ascii').splitlines():
        raise SystemExit(f'Term mismatch at {n}')
    print(f'PASS n={n}, {n*(n+1)} cells and threshold {w+1}')
