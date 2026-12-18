# Volume 13 verification notes

Read the [three-page guide](../../reports/ThreeMarksGuide.pdf) and [combined report](../../reports/ThreeMarksReport.pdf). The main result is a direct estimate of the signed sum. It uses the tail from [volume 9](../../reports/ninthmain.pdf), the switched distribution arguments of [volume 10](../../reports/tenthswitch.pdf) and [volume 11](../../reports/elevenmain.pdf), and the two-prime construction in [volume 12](../../reports/TwoMarksReport.pdf). These include an application of [Pascadi's preprint](https://arxiv.org/abs/2505.00653v2). The three open hypotheses concerning the prime bias, the multiplicative correlation and the signed progression error appear in separate implications.

## Reproduction

From `papers/project-gemini/` run `python3 reproduce.py full --volume 13`. This copies inputs into a temporary directory, runs the seven checkers with up to three processes at a time, compiles the articles, assembles the report and verifies the page count and links. Use Python 3.10 or later with assertions enabled, PyMuPDF, g++ with C++17 and signed-overflow instrumentation, and TeX Live including pdflatex. The generated files go under `build/13-three-marks/`. The ZIP includes the source tables and checkers. To run a single check, invoke the corresponding Python script from this directory. Run all three of the first rows to check the combined bound.

| Program | Numerical claim checked |
| --- | --- |
| thbuch_check.py | 37,367 proposed higher levels in thbuch.raw, savings for the two product counts and the weighted sum, lower estimate at 0.276 and final bounds |
| thlow_check.py | Support conditions in thlow.raw, two gains beyond the volume 12 lower estimate |
| thmark_check.py | The signed polynomial, inherited levels, correction for negative values on composites, and initial restoration costs |
| thtri_check.py | Levels in thtri.raw and thtri_pair.raw, upper sums for rough triples, parity thresholds and the two estimates allowing semiprimes |
| thnew_check.py | Mixed pair upper estimates, exceptional products, and the constants for the family of correlations |
| thlev_check.py | Costs at five exponents for the signed progression error with full or restricted triples |
| thdual_check.py | Dual lower bound and explicit upper bound for mixtures of squares in the continuous model |

The first six programs use matching C++ sources. The files starting with tw are copies from volume 12, included to reproduce the inherited levels without a separate build. The final reported decimals are rounded outwards. Arithmetic verification does not check the distribution theorems, their applicability to all the factorizations, or the passage from the sieves to limiting integrals. These arguments need independent mathematical review.
