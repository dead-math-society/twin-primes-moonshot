# The 100-factor test and the parity barrier

Start with ParityGuide.pdf for the definitions, results and proof sketches. The same three pages open ParityReport.pdf. Page ranges in the table on the third page of the combined report link to each article. The articles folder contains individual copies with their own page numbers. The dependencies folder includes the previous report and earlier drafts used here.

The main estimate relies on prior theorems and arguments in these research drafts. No additional distribution conjecture is assumed in that estimate. The required upper bound along an unbounded sequence and the twin prime conjecture both remain open. The numerical constants are asymptotic. No particular scale is claimed to witness an unbounded sequence. Neither independent peer review nor formal verification has been completed, and no priority claim is intended.

The sign bound at shift two in the guide is an upper bound. The lower bound concerns an average. The paper on moduli near full size requires a further distribution hypothesis. The stronger moment estimates, sparse reconstruction and Gaussian sampling use the comparison stated in Section 2 of dependencies/fifthtransfer.pdf as an explicit input. The two endpoint examples use constructed sets. They give no evidence that the primes themselves realize either endpoint.

## Reproduction

Extract the archive, then run `python3 sixth.py` in the extracted directory with Python 3.10 or newer, g++ supporting C++17 and 128-bit integers, TeX Live and PyMuPDF. Leave assertions enabled. The build uses scratch/sixth for intermediate files. All eight checks can also be run separately from this directory without TeX or PyMuPDF.

* sixthmain_check.py certifies the Fourier quadrature, transfer errors, final constant and basic implications.
* seventhwalk.py checks the expected change of the running minimum using a finite Spitzer recursion.
* sixthunion_check.py runs sixthunion_check.cpp and sixthunion_pos.cpp to bound weighted support using integer enclosures.
* sixthoptimal_check.py runs sixthoptimal_check.cpp to bound the position average for independent signs.
* sixthscale_check.py checks the integrated sieve multiplier and the scale inequalities. fourthsieve.py checks earlier sieve inputs.
* sixthsieve_check.py checks the semiprime square. sixthshape_check.py checks constants for the conditional splitting argument.

These programs check finite inequalities only. For earlier numerical inputs see the cited articles. For the new guide and ten articles, the included .tex sources are the authoritative versions.
