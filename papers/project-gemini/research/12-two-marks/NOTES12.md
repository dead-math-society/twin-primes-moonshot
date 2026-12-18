# Volume 12 verification notes

Read the [guide](../../reports/TwoMarksGuide.pdf) and [report](../../reports/TwoMarksReport.pdf) with the [volume 11 distribution argument](../../reports/elevenmain.pdf). These are research drafts. The estimates depend on earlier analytic arguments, including the use of [Pascadi, Sections 4 and 5](https://arxiv.org/abs/2505.00653v2). The conditional route has an additional open hypothesis.

## Running the checks

From the Project-Gemini directory, use `python3 reproduce.py full --volume 12`. Alternatively run each program below from this folder with Python 3.10 or later. Keep assertions enabled. The checkers use the standard library. Two also invoke g++ with C++17 and signed-overflow instrumentation. Rebuilding the PDFs requires PyMuPDF and TeX Live. The separate level tables are witnesses. Verification requires no optimization software or random search.

| Checker | What it verifies |
| --- | --- |
| twlow_check.py | Interval covering and the 0.03139 gain from the second prime |
| twlowplus_check.py | Additional levels, the further 0.00398 gain and parity thresholds |
| twmarks_check.py | Pair coefficients, sieve functions, signed integral and correction on product simplices |
| twpar_check.py | Coarser levels in twpar.raw and the bound 0.131840 on the correction |
| twsel_check.py | Levels in twsel.raw using twsel_check.cpp and the separate square calculations in twselgain_check.py |
| twselmore_check.py | Extra columns in twselmore.raw and the intermediate weighted estimate |
| twbal_check.py | Interval verification of twbal.raw by twbal_check.cpp, followed by the combined integral bounds and final arithmetic |
| twlev_check.py | Signed error thresholds at four distribution levels |
| twpair_check.py | Values of the exact variational minimum |

On each row of twbal.raw the first two numbers index the mark intervals. The first letter specifies a candidate level for all intermediate scales, and each later letter specifies one for an interval of distinguished prime sizes. A skips the entry. The remaining letters B through Y denote levels 0.601 through 0.624. The verifier checks whole boxes by interval inequalities. Candidate levels that would exhaust its search budget fail verification.

The common upper multiplier is below 3.075930. The unweighted reductions exceed 0.012070 for semiprimes and 0.002091 for triples. The weighted reduction exceeds 0.020873. These are savings in the cost of upper estimates. The final checker uses the earlier tail and mass constants as inputs. It should print upper estimates near 4.69769668 and 4.41130693. The floating-point output is for display. The comparisons use integer and rational arithmetic.

A successful run checks the numerical parts. Review the sieve supports, distribution theorems, limiting passages and transfer of positive corrections separately. Neither the signed progression estimate nor the upper estimate for the rough Liouville ratio is assumed in the main calculation.
