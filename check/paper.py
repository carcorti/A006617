"""Finite audit of the manuscript's numerical tables and square graph."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
from hashlib import sha256

root = Path(__file__).resolve().parents[2]
tex = (root/'paper/A006617_v2.tex').read_bytes()
if not __debug__: raise RuntimeError('Assertions required')
assert sha256(tex).hexdigest() == 'f13ed08a6d01c4c2d930753a0663d6a5c7cc82bde24b0f3f37828d85747aed72'
table, *blocks = (root/'outputs/candidate/candidate.txt').read_text().split('\n\n')
assert table+'\n\n' == (root/'data/b006617.txt').read_text()
assert table.splitlines()[:10] == (root/'outputs/post/history/b006617.txt').read_text().splitlines()[:10]
assert list(map(int,table.split())) == [x for i,v in enumerate([6,10,14,19,25,30,36,43,51,57,64,72,81,91,98,106],2) for x in (i,v)]
assert len(blocks)==6
pairs=choices=0
for n,block in enumerate(blocks,12):
    header,cols,*rows=block.splitlines()
    labels=cols.split()[1:]
    r={name:{c for c,b in zip(labels,s,strict=True) if b=='1'} for name,s in map(str.split,rows)}
    assert len(r)==n and len(labels)==n+1
    assert sum(map(len,r.values()))==[63,71,80,90,97,105][n-12]
    assert max(len(x&y) for x,y in combinations(r.values(),2))==2
    assert sum(comb(len(x),3) for x in r.values())==[150,190,240,300,335,385][n-12]
    pairs+=comb(n,2)
    choices+=comb(n,2)*comb(n+1,3)
    if n<=15:
        I=set(range(16-n))
        J=[{1,2,3},{2,3},{3},set()][n-12]
        assert 96-6*(len(I)+len(J))+len(I)*len(J)-len(I&J)==sum(map(len,r.values()))
assert (pairs,choices)==(596,340049)
for letters,values in [('AB CG',[0,1,1]),('AC BG',[1,1,2]),('AG BC',[1,2,1])]:
    for x,y in letters.split():
        for i in range(3):
            for d in range(3):
                common=r[x+str(i)]&r[y+str((i+d)%3)]
                assert sum(c[0] in 'UVWX' for c in common)==values[d]
sq={i:s-{'O'} for i,s in r.items()}
assert all(len(s)==6 for s in sq.values())
assert all(sum(c in s for s in sq.values())==6 for c in labels[1:])
edges={frozenset((i,j)) for i,j in combinations(sq,2) if len(sq[i]&sq[j])<2}
cycles=['H0 H1 H2 H0','A0 C1 B2 G0 A1 C2 B0 G1 A2 C0 B1 G2 A0','P Q']
assert edges=={frozenset(e) for c in cycles for e in zip(c.split(),c.split()[1:])}
assert [t for t in combinations(sq,3) if all(frozenset(e) in edges for e in combinations(t,2))]==[('H0','H1','H2')]
print('PASS: thresholds, cuts, six witnesses, counts, 54 shifts, square weights, graph and unique triangle')
for m,v in [(16,99),(17,Fraction(3556,33))]:
    q,rho=divmod(2*(m-1),5)
    assert q*m+Fraction(7,35-rho)*(15*(m+1)-m*(m-1)+Fraction(6*rho*m,7))==v
for m,n in [(16,17),(16,18),(15,18)]:
    assert (m*(m-1)-10*n)%5==0
    assert (m==16 and 16<n<16+Fraction(11,3)) or (m==15 and 21-Fraction(11,3)<n<21)
for t,d in product(range(7),repeat=2):
    if t<=d:
        assert 20*t+9*d <=56+3*t*d+t*(t-1)
for t,d,b in product(range(3),range(8),range(2)):
    if (d!=7 or t==1) and (b==0 or t==0):
        assert 7*t+2*d+2*b<=t*d+14
assert 20*35+9*101==1609>1603==56*18+3*185+40
print('PASS: Chen et al. comparisons, shortfall and signed inequalities')

from collections import Counter
def profile(weights):
    parts = [str(w)+'^'+(str(f) if f<10 else '{'+str(f)+'}')
             for w,f in sorted(Counter(weights).items())]
    return '$'+r'\,'.join(parts)+'$'
def check_row(a, width):
    triples=[tr for row in a for tr in combinations(sorted(row),3)]
    assert len(triples)==len(set(triples))
    counts=Counter(c for row in a for c in row)
    assert len(counts)==width
    line=' & '.join([r'$%d\times%d$'%(len(a),width), profile(map(len,a)),
                     profile(counts.values()), str(len(triples))])+r'\\'
    assert tex.decode().splitlines().count(line)==1,line
    return sum(comb(w,2) for w in counts.values())
for n,block in enumerate(blocks,12):
    a=[{i for i,b in enumerate(row.split()[1]) if b=='1'} for row in block.splitlines()[2:]]
    total=check_row(a,n+1)
assert total==258 and check_row(list(sq.values()),17)==255
assert sum(len(v) for v in sq.values())==102
assert 4*35-6*16==44>40 and 2*28-2*16==24
assert 20*35+9*101-56*18==601>595==3*185+40
for y,t in product((3,4),range(5)):
    assert t*(t-1)>=10*t-2*t*y+4*y-18
assert 10*28-2*100+4*64-18*17==30>24
assert 7*28+2*106+2*2-14*18==160>28+4*32
assert all(2*(2+q)-q<=8<12 for q in range(1,5))
assert [m*(m-1)-10*n for m,n in [(16,17),(16,18),(15,18)]]==[70,60,30]
print('PASS: seven degree/triple rows, pair incidences 258/255, proof comparisons')
