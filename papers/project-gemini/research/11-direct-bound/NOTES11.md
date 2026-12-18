# Direct bound and comparison measures

This research draft asks for an estimate of the finite signed sum that avoids using the sign of the twin count. The proposed direct estimate is 4.7872. The value 2.497784 assumes an open distribution hypothesis at exponent 0.90. The comparison values are lower bounds for artificial measures only.

Run `python3 reproduce.py full --volume 11` from the Project-Gemini directory or `python3 eleven.py` in a copy of this directory. Python 3.10+, PyMuPDF, LaTeX and enabled assertions are needed for the full build. The individual checks use only the Python standard library. The build script compiles all seven articles and the guide, makes a linked report and tests the ZIP archive. In the report, each article has its own local numbering.

| Files | What to inspect |
| --- | --- |
| `elevenmain.tex`, `elevenmain_check.py` | The coefficient at one, lower sieve from volume 10, product distribution and rational bounds on the integrals. |
| `tenthanalytic_check.py` | Repeats the numerical integration from volume 10 for the initial upper bound, marked subtraction and correction. The phase calculation is independent. |
| `ellptransfer.tex`, `ellptransfer_check.py` | Additive marks and a complete transfer from triples. The logarithm and integral routines are also used for the four-factor example. |
| `elchen.tex`, `elchen_check.py` | Partial transfers on a larger triangle and a semiprime density constraint. |
| `ellpfour.tex`, `ellpfour_check.py` | Exchange with six visible pair divisors, nonnegativity, projection caps and a lower integral over inner boxes. |
| `elbar.tex`, `elbar_check.py` | Signed comparison and absolute tail. Runs the checks for `ellptop.tex` and `elbartail.tex`, including the polynomial in `ellptop.raw`. |
| `elmom.tex`, `elmom_check.py`, `elmom.raw` | Composite correlation thresholds and the polynomial for the pair example without the gap constraint. |
| `elspec.tex`, `elspec_check.py` | Lower bound on the cost of a class of smooth divisor profiles. |

The files ending in `.raw` give integer coefficients of explicit polynomials. The checks verify the supplied witnesses. Finding an optimal polynomial is unnecessary.

## Earlier inputs

The classical estimates use the absolute expansion in the earlier article `absolute.pdf`. The stronger estimate assumes the arguments for the tail in volume 9 and the lower and marked sieve computations in volume 10. The extra argument for balancing two prime factors of the successor is in Section 4 of `elevenmain.tex`. It uses the convolution estimate in Pascadi's preprint and the two long variables estimate of Maynard. The numerical checks do not verify any of these analytic steps. To repeat the earlier volume checks separately, run `python3 reproduce.py full --volume 9` and `python3 reproduce.py full --volume 10` from the Project-Gemini directory.
