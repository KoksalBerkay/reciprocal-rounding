# The error frequency of division by a rounded reciprocal

Author: [Köksal Berkay Denktaş](https://orcid.org/0009-0008-9261-1007)

Preprint DOI: [10.5281/zenodo.25378208](https://doi.org/10.5281/zenodo.25378208)

This preprint proves Conjecture 1 of [Brisebarre, Muller and Raina (2004)](https://doi.org/10.1109/TC.2004.37). For independent uniform normalized binary significands, nearest-even rounding and unbounded exponents, the disagreement probability between correctly rounded division and multiplication by a rounded reciprocal tends to **13/48** (approximately 27.0833%). The paper gives a convergence bound of order $N^{-1/2}$, where $N=2^{p-1}$ at precision $p$, and extends the limit formula to every fixed radix.

An exact finite scan also identifies seven normalized divisor significands at precision 24 for which the two procedures agree for every normalized dividend in this model. The numerator list is `8388608 9831833 9925993 10437559 10610063 11230937 11686455`, with denominator 2²³. There are 19,061,267,818,306 mismatches among 70,368,744,177,664 ordered pairs (27.08769%). The model assumes unbounded exponents and excludes subnormals, overflow and nonuniform input distributions.

## Files

- [Manuscript PDF](paper/Denktas%20-%20The%20error%20frequency%20of%20division%20by%20a%20rounded%20reciprocal.pdf) and [LaTeX source](paper/paper.tex).
- `ReciprocalRounding.lean` verifies nearest-even integer rounding, binary off-diagonal formulas, integer floor correction, small grids, and endpoint arithmetic. The analytic limit and convergence proof, diagonal rule, and full finite scan are established in the manuscript or by computation outside Lean.
- `scan.cpp` reproduces the finite counts with integer arithmetic and Euclidean floor sums. `AXIOMS.txt` contains the Lean axiom audit.

## Reproduce

Install Lean 4.36.0 and a C++17 compiler supporting signed `__int128` (Clang or GCC). Run `./check.sh` from the repository root. Set `LEAN` or `CXX` to override the binaries. The script checks all Lean declarations, compares the floor sums against direct integer enumeration at precision 12, and reruns the complete precision-24 scan.

For an individual scan, compile `c++ -std=c++17 -O3 scan.cpp -o /tmp/reciprocal-scan` and run `/tmp/reciprocal-scan 24 full`. The `full` argument counts all mismatches and safe divisors. The `brute` argument cross-checks each divisor by direct integer enumeration (use it only at small precisions).

Build the PDF with two runs of `pdflatex paper.tex` from `paper/`.

## License

[CC BY 4.0](LICENSE).
