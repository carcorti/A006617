"""Independent fixture construction and regression tests for A006617."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
import check

PREFIX = 'data/b006617.txt'
DATA = 'outputs/candidate/candidate.txt'
TERMS = [6, 10, 14, 19, 25, 30, 36, 43, 51, 57, 64, 72, 81, 91, 98, 106]


def oracle(n):
    if n < 17:
        removed = {12: [1, 2, 3], 13: [2, 3], 14: [3], 15: [], 16: []}
        rows = list(range(16))[-n:]
        cols = sorted(set(range(16)) - set(removed[n]))
        neighbors = []
        for r in rows:
            line = set(range(r - r % 4, r - r % 4 + 4))
            neighbors.append((line | set(range(r % 4, 16, 4))) - {r})
        if n == 16:
            cols.append(16)
            neighbors[0].add(16)
    else:
        cols = 'O E F D0 D1 D2 U0 U1 U2 V0 V1 V2 W0 W1 W2 X0 X1 X2'.split()
        # Positions for subscript zero, then rotate each block of three.
        seeds = [[0, 4, 5, 6, 9, 12, 15], [1, 3, 6, 7, 12, 17],
                 [1, 3, 9, 10, 14, 15], [2, 3, 12, 13, 8, 9],
                 [2, 3, 15, 16, 6, 11]]
        rows, neighbors = [], []
        for i in range(3):
            for name, seed in zip('HABCG', seeds):
                rows.append(name + str(i))
                neighbors.append({cols[j if j < 3 else j // 3 * 3 + (j + i) % 3]
                                  for j in seed})
        rows.extend(['P', 'Q'])
        neighbors.extend([set(cols[6:12]), set(cols[12:])])
    bits = [''.join(str(int(c in s)) for c in cols) for s in neighbors]
    return list(map(str, rows)), list(map(str, cols)), bits


def fixture():
    lines = [f'{i} {t}' for i, t in enumerate(TERMS, 2)]
    for n in range(12, 18):
        rows, cols, bits = oracle(n)
        lines.extend(['', f'n {n} weight {TERMS[n-2]-1}', 'columns ' + ' '.join(cols)])
        lines.extend(r + ' ' + s for r, s in zip(rows, bits))
    return ('\n'.join(lines) + '\n').encode('ascii')


class Tests(unittest.TestCase):
    def test_reference(self):
        self.assertEqual((ROOT / DATA).read_bytes(), fixture())
        for n in range(12, 18):
            matrix = oracle(n)
            self.assertEqual(matrix, check.cyclic() if n == 17 else check.grid(n))
            bits = matrix[2]
            self.assertEqual(sum(map(int, ''.join(bits))), TERMS[n-2] - 1)
            for i, x in enumerate(bits):
                for y in bits[:i]:
                    self.assertLessEqual(sum(int(a)*int(b) for a, b in zip(x, y)), 2)

    def test_all_small(self):
        for cells in product('01', repeat=12):
            bits = [''.join(cells[i:i+4]) for i in (0, 4, 8)]
            bad = any(sum(a == b == '1' for a, b in zip(x, y)) >= 3
                      for x, y in [(bits[0], bits[1]), (bits[1], bits[2]), (bits[0], bits[2])])
            for method, count in [(check.direct, 12), (check.intersections, 3)]:
                if bad:
                    with self.assertRaises(ValueError):
                        method(bits)
                else:
                    self.assertEqual(method(bits), count)

    def test_geometry(self):
        self.assertEqual(check.verify(3, ['1100'] * 3, 6), (3, 12))
        for method in (check.direct, check.intersections):
            with self.assertRaises(ValueError):
                method(['10101', '00000', '00000', '10101'])
        for bits, reason in [(['111'] * 3, 'shape'), (['1100', '1100', '110'], 'shape'),
                             (['110x'] * 3, 'nonbinary'), (['1100'] * 2 + ['1000'], 'weight')]:
            with self.assertRaisesRegex(ValueError, reason):
                check.verify(3, bits, 6)

    def test_weight_preserving(self):
        for n in range(12, 18):
            bits = oracle(n)[2]
            i, j = next((i, j) for i in range(n) for j in range(i)
                        if sum(a == b == '1' for a, b in zip(bits[i], bits[j])) == 2)
            cells = list(bits[i])
            for pair, bit in [('10', '0'), ('01', '1')]:
                k = next(k for k, (a, b) in enumerate(zip(bits[i], bits[j])) if a+b == pair)
                cells[k] = bit
            bits[i] = ''.join(cells)
            self.assertEqual(''.join(bits).count('1'), TERMS[n-2]-1)
            for method in (check.direct, check.intersections):
                with self.assertRaises(ValueError):
                    method(bits)

    def test_files(self):
        with tempfile.TemporaryDirectory(dir=ROOT / 'check') as tmp:
            root = Path(tmp)
            for name in (PREFIX, DATA):
                f = root / name
                f.parent.mkdir(parents=True)
                with self.assertRaises(FileNotFoundError):
                    check.run(root)
                raw = (ROOT / name).read_bytes()
                cases = [raw[:-1], raw + b'X', raw.replace(b'2 6\n', b'3 6\n', 1)]
                if name == DATA:
                    cases += [raw.replace(a, b, 1) for a, b in [
                        (b'17 106', b'17 105'), (b'weight 63', b'weight 64'),
                        (b'O E F', b'O F E'), (b'H0 ', b'H1 '), (b'Q 0', b'Q 1'),
                        (b'P 0', b'P 2'), (b'n 12', b'n 13')]]
                for changed in cases:
                    self.assertNotEqual(raw, changed)
                    f.write_bytes(changed)
                    with self.assertRaisesRegex(ValueError, 'byte mismatch'):
                        check.run(root)
                f.write_bytes(raw)
            self.assertEqual(check.run(root), check.run(ROOT))

    def test_cli(self):
        cmd = [sys.executable, '-I', '-B', str(ROOT / 'src/check.py')]
        for arg in [[], ['18']]:
            result = subprocess.run(cmd + arg, capture_output=True, cwd=ROOT / 'check')
            self.assertEqual(result.returncode, int(bool(arg)))
            self.assertEqual(b'PASS' in result.stdout, not arg)
            self.assertEqual(bool(result.stderr), bool(arg))


if __name__ == '__main__':
    unittest.main()
