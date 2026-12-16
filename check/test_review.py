"""Round 01 supplemental regressions. Run separately from the frozen review suite."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
import check


class ReviewTests(unittest.TestCase):
    def test_kay_and_run(self):
        check.arithmetic()
        for key in check.KAY:
            with self.subTest(key=key), patch.dict(check.KAY, {key: check.KAY[key] + 1}):
                with self.assertRaisesRegex(ValueError, 'Kay inputs or deletion'):
                    check.run(ROOT)

    def test_matrix_calls(self):
        with patch.object(check, 'intersections', wraps=check.intersections) as pairs, \
             patch.object(check, 'direct', wraps=check.direct) as triples:
            check.run(ROOT)
        self.assertEqual([len(c.args[0]) for c in pairs.call_args_list], list(range(12, 18)))
        self.assertEqual(pairs.call_args_list, triples.call_args_list)

    def test_matched_corruption(self):
        # Alter both the generated matrix and the file. Byte equality alone would pass.
        rows, cols, bits = check.grid(12)
        i = next(k for k in range(13) if bits[0][k] + bits[1][k] == '10')
        j = next(k for k in range(13) if bits[0][k] + bits[1][k] == '01')
        old = bits[0]
        changed = list(old)
        changed[i], changed[j] = '0', '1'
        bits[0] = ''.join(changed)
        self.assertEqual(sum(r.count('1') for r in bits), 63)
        self.assertGreater(sum(a == b == '1' for a, b in zip(*bits[:2])), 2)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            prefix = Path('data/b006617.txt')
            data = Path('outputs/candidate/candidate.txt')
            for name in (prefix, data):
                (root / name).parent.mkdir(parents=True)
                (root / name).write_bytes((ROOT / name).read_bytes())
            raw = (root / data).read_bytes()
            self.assertEqual(raw.count(old.encode()), 1)
            (root / data).write_bytes(raw.replace(old.encode(), bits[0].encode()))
            with self.assertRaisesRegex(ValueError, 'byte mismatch'):
                check.run(root)
            grid = check.grid
            with patch.object(check, 'grid', lambda n: (rows, cols, bits) if n == 12 else grid(n)):
                with self.assertRaisesRegex(ValueError, 'row intersection'):
                    check.run(root)

    def test_format_and_geometry(self):
        for n, bits, reason in [(3, ['1100'] * 2, 'shape'),
                                (3, ['1110', '1110', '0000'], 'row intersection')]:
            with self.assertRaisesRegex(ValueError, reason):
                check.verify(n, bits, 6)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'input'
            for name in ['data/b006617.txt', 'outputs/candidate/candidate.txt']:
                raw = (ROOT / name).read_bytes()
                path.write_bytes(raw.replace(b'\n', b'\r\n'))
                with self.assertRaisesRegex(ValueError, 'byte mismatch'):
                    check.match(path, raw)

    def test_family_table(self):
        lines = (ROOT / 'outputs/candidate/candidate.txt').read_text('ascii').splitlines()
        start = lines.index('n 17 weight 105')
        labels = lines[start+1].split()[1:]
        supports = {}
        for line in lines[start+2:]:
            name, bits = line.split()
            supports[name] = {k for k, b in zip(labels, bits, strict=True)
                              if k[0] in 'UVWX' and b == '1'}
        for names, target in [('AB CG', [0, 1, 1]), ('AC BG', [1, 1, 2]), ('AG BC', [1, 2, 1])]:
            for a, b in names.split():
                for i in range(3):
                    self.assertEqual([len(supports[f'{a}{i}'] & supports[f'{b}{(i+d)%3}'])
                                      for d in range(3)], target)

    def test_deficit_obstructions(self):
        rows = set(range(5))
        pairs = set(combinations(sorted(rows), 2))
        covers = [set(combinations(s, 2)) for s in combinations(sorted(rows), 4)]
        self.assertFalse(any(a | b == pairs for a, b in combinations_with_replacement(covers, 2)))
        for deficits in [(3, 2, 2), (2, 2, 2, 1)]:
            indices = range(len(deficits))
            allowed = [set(s) for k in range(len(deficits)+1) for s in combinations(indices, k)
                       if sum(deficits[j] for j in s) >= 5]
            for supports in combinations_with_replacement(allowed, 5):
                overfull = any(sum(j in s for s in supports) > 6-deficits[j] for j in indices)
                self.assertTrue(overfull or any(len(a & b) > 2 for a, b in combinations(supports, 2)))


if __name__ == '__main__':
    unittest.main()
