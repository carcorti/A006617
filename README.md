# A006617 · Six rectangular Zarankiewicz thresholds

Carlo Corti

[Article (PDF)](paper/A006617.pdf) · [LaTeX source](paper/A006617.tex) · [Zenodo collection](https://doi.org/10.5281/zenodo.25283845)

How many ones force two rows of a binary matrix to have three ones in
common? For [OEIS A006617](https://oeis.org/A006617) the matrix has
`n` rows and `n+1` columns. Any two distinct rows and any three distinct
columns may be chosen. The orientation matters. The threshold is one
above the largest weight avoiding an all-one 2 by 3 submatrix.

| n | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|
| Avoiding weight | 63 | 71 | 80 | 90 | 97 | 105 |
| Threshold | 64 | 72 | 81 | 91 | 98 | 106 |

## Read the data

- [Indexed table](data/b006617.txt) contains 16 pairs of decimal integers
  (index, threshold). Indices 2 through 11 reproduce the historical
  record consulted on 15 December 2026. The six remaining rows correspond
  to the table above.
- [Witnesses](data/a006617.txt) contains the six labelled matrices.
  Each block starts with the order and weight, then column labels, then
  one row label and bit string per line. Labels are local to each matrix.
  For order 17, remove column O to obtain a square of weight 102 and
  threshold 103 for [A006613](https://oeis.org/A006613). The square
  result is separate from the rectangular table.
- [Article](paper/A006617.tex) gives the constructions and upper
  bounds. For orders 12 to 14 it uses the entries 63, 71 and 75 at
  (rows, columns) = (12,13), (13,14) and (13,15) in
  [Kay, Table A.2, p. 37](https://andrewkay.name/maths/Efficient_algorithms_for_the_Zarankiewicz_problem.pdf#page=37).
  Read rows horizontally and columns vertically in Kay's table.
  The third entry gives the bound at (14,15) by deleting each row in turn.
  The article proves the other three rectangular cases and the square
  without these inputs. It contains its own bibliography.

## Reproduce the finite checks

From the repository root, use Python 3.10 or later with the standard
library (tested with CPython 3.12.3). Preserve LF line endings and both
terminal line feeds in each data file. Use a clean copy.

~~~sh
python3 -I -B verify.py
~~~

The driver checks the inventory against checks.sha256, regenerates both
tables and restores the original inputs in temporary storage. It compares
the ten-term prefix, the combined table and matrices, and the original
source and test identities against run/context. That file records the
historical environment, including the operator script and interpreter
hashes for provenance. Neither is required for replay. The recorded
exit status is zero and stderr was empty. The replay compares stdout
with run/result and runs both six-test suites.

The original src/check.py checks 596 row pairs and 340049 choices of two
rows and three columns. Its arithmetic checks include an earlier case
split. The separate check/readback.py enumerates supported column triples.
The two hashes printed by that check refer to the indexed table without
and with the final blank line. The paper-specific subset of the original
audit in check/paper.py checks the profiles, graph, shifts and proof
arithmetic. The comparison in formal/compare.py checks 578 witness bits.
Run these through verify.py, which supplies the historical paths they
expect. A successful run ends with `PASS: finite replay and manuscript
checks`. Failures return a nonzero exit status.

These are finite checks on specified examples using the same Python
runtime. They do not search for an optimum, rederive the historical
entries or recompute Kay's table. To inspect regenerated data separately,
use `python3 -I -B verify.py --a` or `python3 -I -B verify.py --b`.
Each prints just the corresponding file to stdout.

## Check the proofs

Use Linux, Bash, GNU core utilities, sed, cmp and Lean 4.36.0 with its
standard library and leanchecker. With [elan](https://github.com/leanprover/elan)
installed, install the pinned toolchain once, then run the proof script.

~~~sh
elan toolchain install "$(cat formal/tool.txt)"
bash formal/prove.sh
~~~

The script restores lean-toolchain from tool.txt in a temporary directory.
It compiles all nine modules, reconstructs the combined source, checks
both sets of 12 axiom reports against formal/axioms.log and replays
Square and its imports with a fresh instance of the same kernel.
The shell must permit a 64 MiB stack limit. Success ends with
`PASS: modular and combined proofs, 12 axiom reports, fresh replay including imports`.

Start with [A006617.lean](formal/A006617.lean) for the rectangular
thresholds at 16 and 17 and [Square.lean](formal/Square.lean) for the
square. Lean also verifies auxiliary upper bounds. The Python programs,
the extension graph and the first four rectangular terms in the table
above are outside the formal proof.

## Rebuild the article

With pdfLaTeX and the packages listed in the preamble (including Latin
Modern, AMS, booktabs, microtype, geometry, xcolor and hyperref), run
the following from the root. It builds a separate PDF in a temporary
directory and prints its path. Keep the distributed PDF in place for
the checksum verification. TeX distributions and font versions may
affect the bytes of a local build.

~~~sh
(
  set -e
  build=$(mktemp -d)
  export SOURCE_DATE_EPOCH=1797379200
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
      -output-directory="$build" paper/A006617.tex > "$build/pass-$pass.txt"
  done
  if grep -E 'Warning|warning:|Overfull|Underfull|Missing character|^!' "$build/A006617.log"; then exit 1; fi
  echo "$build/A006617.pdf"
)
~~~

## Citation and license

See [CITATION.cff](CITATION.cff) and the [MIT license](LICENSE).
For this package use [GitHub release v1.0.1](https://github.com/carcorti/A006617/releases/tag/v1.0.1).
The Zenodo DOI identifies the series across releases. External papers
are cited in the article and remain with their respective rights holders.
