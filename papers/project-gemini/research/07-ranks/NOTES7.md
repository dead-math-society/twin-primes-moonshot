# Twin primes, ranks and short averages

These research drafts do not prove infinitely many twin primes or a bound of 1.989 on an unbounded sequence. The main draft obtains an upper bound of 2.0083167 for all sufficiently large x, using the cited earlier expansions and sieve estimates. Its proof depends on analytic arguments as well as finite numerical inequalities. The latter checks do not certify the analytic arguments. No peer review or formal verification is claimed.

Start with RankGuide.pdf. The page ranges on page 3 of RankReport.pdf link to the ten articles. Standalone versions are in articles/. The earlier drafts in dependencies/ supply background and inputs. The last article explicitly assumes an extra distribution estimate. The sign condition at shift two in the fifth article is open. The model sets in the sixth and seventh articles are not statements about the primes.

The leading constant in the first article uses a variable overlap deduction between 0.405 and 0.911, depending on the remaining support bound. A preliminary calculation with 0.467 had an invalid cancellation under a variable weight and is superseded. The corrected calculation keeps the reciprocal weight in the square. The zero-penalty run of the support calculation is used only for comparison.

## Reproducing the calculations

Extract the archive and run the commands from its top-level folder. Use Python 3.10 or newer with assertions enabled, g++ with C++17, 128-bit integers and overflow checks, TeX Live with pdflatex and Latin Modern, and PyMuPDF (imported as fitz).

* Run python3 seventh.py to execute the numerical checks, compile all articles and assemble the combined report and archive. This may take several minutes. The compiled C++ checkers use a temporary directory. Use python3 seventh.py --skipchecks to rebuild the documents only.
* For just the main result, run python3 seventhmain_check.py, python3 seventhrank_check.py, python3 seventhunion_check.py, python3 sixthoptimal_check.py and python3 seventhwalk.py. The union check does both the corrected and comparison calculations. The previous signed-position calculation retains its original filename sixthoptimal_check.py.
* The other article checkers can be run independently with python3 followed by the script name. The two articles on the cube-root transition are analytic. Arithmetic bounds in earlier drafts have their own dependencies. The previous report and selected inputs are included for reference.

The rebuild is intended to reproduce the mathematical content. Timestamps, PDF metadata, typesetting and byte counts may vary.
