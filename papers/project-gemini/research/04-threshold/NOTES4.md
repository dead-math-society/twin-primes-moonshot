# Twin primes and the finite composite sum

Start with ThresholdGuide.pdf for the three-page overview. ThresholdReport.pdf collects the guide, eight new notes, and the earlier expansion on which two of the new notes depend. Click the page ranges in the guide or use the report bookmarks. The articles folder contains the separate papers. The dependencies folder contains two earlier companion papers for reference.

The twin-prime conjecture and the sufficient upper bounds on the retained sums remain open. These are research drafts. The analytic arguments have not been formally verified or independently peer reviewed. No priority claim is intended. Assumptions on recent preprints are identified in the individual papers. In particular, the main parity prediction bound assumes Hughes's prime comparison, and the last new paper uses OpenAI 007 and Pilatte.

Run python3 fourth.py in the extracted directory with TeX Live and PyMuPDF installed to run the finite checks and rebuild the report and archive. The checks use only the Python standard library, and each can be run separately.

- fourthlinear_check.py certifies the bounds on the two support integrals and Fourier integral and the numerical truncation errors.
- threshold_check.py verifies elementary constants and finite examples of orthogonality and interpolation.
- fourthtail_check.py checks the power weight estimates.
- fourthsemi_check.py checks the semiprime majorant integrals.
- fourthsieve.py checks the signed progression bounds.
- fourthcheck.py checks the two criteria in the paper on a single parity estimate.
- tailcheck.py reproduces the older comparison constants in the appendix.

The finite checks address numerical and algebraic steps. They do not prove analytic estimates about the primes.
