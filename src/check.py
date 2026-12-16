"""A006617 finite witness verifier. Python 3.10+ and standard library only."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
HISTORY = (6, 10, 14, 19, 25, 30, 36, 43, 51, 57)
WEIGHTS = (63, 71, 80, 90, 97, 105)
# Kay, Table A.2, p. 37. Keys are (rows, columns), rows horizontal.
KAY = {(12, 13): 63, (13, 14): 71, (13, 15): 75}
REMOVED_COLUMNS = {12: (1, 2, 3), 13: (2, 3), 14: (3,), 15: (), 16: ()}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def grid(n):
    rows = list(range(16 - n, 16))
    cols = [j for j in range(16) if j not in REMOVED_COLUMNS[n]]
    if n == 16:
        cols.append(16)

    def incident(i, j):
        if j == 16:
            return i == 0
        return (i // 4 == j // 4) != (i % 4 == j % 4)

    bits = [''.join('1' if incident(i, j) else '0' for j in cols) for i in rows]
    return list(map(str, rows)), list(map(str, cols)), bits


def cyclic():
    cols = list('OEF') + [f'{c}{i}' for c in 'DUVWX' for i in range(3)]
    supports = {}
    for i in range(3):
        a, b = (i - 1) % 3, (i + 1) % 3
        supports[f'H{i}'] = f'O D{a} D{b} U{i} V{i} W{i} X{i}'
        supports[f'A{i}'] = f'E D{i} U{i} U{b} W{i} X{a}'
        supports[f'B{i}'] = f'E D{i} V{i} V{b} W{a} X{i}'
        supports[f'C{i}'] = f'F D{i} W{i} W{b} U{a} V{i}'
        supports[f'G{i}'] = f'F D{i} X{i} X{b} U{i} V{a}'
    supports['P'] = 'U0 U1 U2 V0 V1 V2'
    supports['Q'] = 'W0 W1 W2 X0 X1 X2'
    bits = []
    for label, line in supports.items():
        cells = set(line.split())
        require(cells <= set(cols) and len(cells) == (7 if label[0] == 'H' else 6),
                f'invalid support {label}')
        bits.append(''.join('1' if j in cells else '0' for j in cols))
    return list(supports), cols, bits


def intersections(bits):
    masks = [int(row, 2) for row in bits]
    count = 0
    for x, y in combinations(masks, 2):
        require((x & y).bit_count() <= 2, 'row intersection exceeds two')
        count += 1
    return count


def direct(bits):
    count = 0
    for i in range(len(bits)):
        for j in range(i):
            x, y = bits[i], bits[j]
            for a, b, c in combinations(range(len(x)), 3):
                require(x[a] + x[b] + x[c] + y[a] + y[b] + y[c] != '111111',
                        'forbidden 2 by 3')
                count += 1
    return count


def verify(n, bits, weight):
    require(len(bits) == n and all(len(row) == n + 1 for row in bits), 'shape')
    require(all(set(row) <= {'0', '1'} for row in bits), 'nonbinary')
    require(sum(row.count('1') for row in bits) == weight, 'weight')
    pairs, choices = intersections(bits), direct(bits)
    require(pairs == comb(n, 2) and choices == pairs * comb(n + 1, 3), 'coverage')
    return pairs, choices


def arithmetic():
    """Selected implications only. Structural case coverage requires the proofs."""
    def profiles(width, short, slope, total):
        return [(r, s) for r in range(width + 1) for s in range(min(r, short) + 1)
                if slope * r - s == total]

    def lower(p, total, width):
        return p * total - comb(p + 1, 2) * width

    require((KAY[12, 13], KAY[13, 14], 14 * KAY[13, 15] // 13) == WEIGHTS[:3],
            'Kay inputs or deletion')
    require(lower(5, 90, 16) == 2 * comb(15, 2) and 90 == WEIGHTS[3], 'order 15')
    for width, total in [(17, 93), (18, 96)]:
        short = 6 * width - total
        require(lower(5, total, width) == 210 and
                profiles(width, short, 5, 28) == [(6, 2), (7, 7)], '15-row equality')
        heavy = total - 90
        require(lower(3, heavy * 7, short) > 2 * comb(heavy, 2), 'short columns')
    require(98 - 92 == 6 and lower(2, 35, 16) > comb(7, 2) and
            35 - (6 * 17 - 98) > 30 and WEIGHTS[4] == 97, 'order 16')
    require(lower(2, 40, 17) > 28 and lower(2, 36, 17) == 21 and
            36 - 2 * 17 == 2 and lower(2, 20, 9) > 12 and
            lower(1, 15, 9) == 6, 'seven-row configuration')
    require(101 - 95 == 6 and lower(3, 59, 17) > 72 and 58 - 9 * 6 == 4,
            '16 by 18 outside rows')
    deficit = 108 - 101
    require(5 * 8 - 30 > deficit and 2 * (35 - 30) - deficit == 3 and
            deficit == 7 and 5 - 1 > comb(3, 2), 'deficit cases')
    require(106 - 100 == 6 and 35 - (108 - 106) > 32 and
            lower(3, 64, 17) == 90 and 4 * 17 - 64 == 4 and
            profiles(17, 4, 3, 18) == [(6, 0), (7, 3)] and
            4 * (7 - 3) > 17 - 4, 'order 17, h=0')
    p_max = 2 * (18 - 2) - 4 * 7
    require(63 - 60 == 3 and p_max == 4 and
            all(4 * (35 - 32) > 2 * (2 + p) - p for p in range(1, p_max + 1))
            and WEIGHTS[5] == 105, 'order 17, h=1')


def table(values):
    return ''.join(f'{n} {v}\n' for n, v in enumerate(values, 2))


def block(n, weight, rows, cols, bits):
    require(len(set(rows)) == len(rows) == n and len(set(cols)) == len(cols) == n + 1,
            'labels')
    return (f'\nn {n} weight {weight}\ncolumns ' + ' '.join(cols) + '\n' +
            ''.join(f'{r} {s}\n' for r, s in zip(rows, bits, strict=True)))


def match(path, expected):
    with path.open('rb') as stream:
        require(stream.read(len(expected) + 1) == expected, f'byte mismatch in {path.name}')


def run(root):
    # The supplied historical file ends with an extra blank line.
    match(root / 'data/b006617.txt', (table(HISTORY) + '\n').encode('ascii'))
    arithmetic()
    expected = table(HISTORY + tuple(w + 1 for w in WEIGHTS))
    report = []
    pairs = choices = 0
    for n, weight in enumerate(WEIGHTS, 12):
        rows, cols, bits = cyclic() if n == 17 else grid(n)
        p, c = verify(n, bits, weight)
        pairs += p
        choices += c
        expected += block(n, weight, rows, cols, bits)
        report.append(f'n={n} weight={weight} candidate={weight+1} pairs={p} choices={c}')
    require((pairs, choices) == (596, 340049), 'total coverage')
    match(root / 'outputs/candidate/candidate.txt', expected.encode('ascii'))
    return '\n'.join(report + [
        'PASS prefix 2..11, candidate 2..17, 596 pairs, 340049 choices, local arithmetic',
        'Upper bounds depend on proofs and Kay inputs. No optimality search.'])


if __name__ == '__main__':
    try:
        require(len(sys.argv) == 1, 'no arguments accepted')
        print(run(ROOT))
    except (OSError, ValueError) as exc:
        sys.exit(f'FAIL: {exc}')
