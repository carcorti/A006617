"""Audit the recorded A006617 run and its data. No production imports or writes."""
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
post = root / 'outputs/post'
run = root / 'runs/official'
old = (post / 'history/b006617.txt').read_bytes()
live = (root / 'data/b006617.txt').read_bytes()
candidate = (root / 'outputs/candidate/candidate.txt').read_bytes()


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(raw):
    return sha256(raw).hexdigest()


require(sys.argv[1:] in ([], ['--before']), 'arguments')
require(digest(old) == '2ebaa35225367f00bdb79d68321622c6da09f14e68371c67755562de65b110de', 'history')
require(digest(candidate) == 'be8a433c601ba441386ffaa5d502caafcebcb825f9fb86c88981135600cc9365', 'candidate')
require((run/'exit').read_bytes() == b'0\n' and not (run/'stderr').read_bytes(), 'execution')
result = (run/'result').read_bytes()
require(digest(result) == 'e6b5b347e089023898a10fa11b4b165c4fa287d2aecadd420a3ea35ed9f3e5a4', 'result')
table, *blocks = candidate.decode('ascii').split('\n\n')
values = [6,10,14,19,25,30,36,43,51,57,64,72,81,91,98,106]
rows = ''.join(f'{n} {v}\n' for n, v in enumerate(values, 2)).encode()
require(table.encode()+b'\n' == rows and len(blocks) == 6, 'table')
require(digest(rows) == '344f3db7259af0edaf30f7d238b1df33c1d353168504b548135b42e9b61dafa6', 'runbook rows')
require(old == b''.join(rows.splitlines(True)[:10])+b'\n', 'prior data')
total = count = 0
for n, block in enumerate(blocks, 12):
    header, labels, *lines = block.splitlines()
    cols = labels.split()[1:]
    require(len(cols) == len(set(cols)) == n+1 and len(lines) == n, 'dimensions')
    supports = {}
    for line in lines:
        label, bits = line.split()
        require(label not in supports and len(bits) == n+1 and set(bits) <= set('01'), 'row')
        supports[label] = {c for c, bit in zip(cols,bits) if bit == '1'}
    weight = sum(map(len,supports.values()))
    require(weight+1 == values[n-2] and header == f'n {n} weight {weight}', 'weight')
    # A triple of columns may belong to at most one row.
    triples = [t for support in supports.values() for t in combinations(sorted(support),3)]
    require(len(triples) == len(set(triples)), 'repeated column triple')
    pairs = comb(n,2)
    choices = pairs*comb(n+1,3)
    line = f'n={n} weight={weight} candidate={weight+1} pairs={pairs} choices={choices}'
    require(line == result.decode().splitlines()[n-12], 'official row')
    total += pairs
    count += choices
    print(line, 'distinct supported triples',len(triples))
require((total,count)==(596,340049), 'counts')
final = rows+b'\n'
require(live == (old if sys.argv[1:] else final), 'canonical bytes')
print('Data rows',digest(rows))
print('Canonical target',len(final),'bytes',final.count(b'\n'),'lines',digest(final))
print('PASS', 'pre-consolidation' if sys.argv[1:] else 'consolidated 2..17')
