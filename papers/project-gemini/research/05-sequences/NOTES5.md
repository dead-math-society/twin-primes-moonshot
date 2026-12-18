# A tighter bound on the twin prime sum

Start with SequenceGuide.pdf. SequenceReport.pdf includes the same three-page guide, seven new research drafts and four earlier articles used as inputs. The page ranges in the guide link to the articles in the combined report. The articles folder contains separate copies. The dependencies folder gives additional background.

The bound in the main draft is unconditional in the usual sense of relying on prior theorems and the arguments in the supplied drafts. The papers have not been independently peer reviewed or formally verified. No priority claim is intended. The bound sufficient for a positive lower estimate for twin primes on a subsequence remains open. The random-cut conclusion assumes an extra distribution estimate. The final new paper uses a comparison from Hughes as a hypothesis.

To run the checks and rebuild the documents, extract the ZIP and run python3 fifth.py in the extracted folder with Python 3.10 or newer, g++ with C++17 and 128-bit integers, TeX Live and PyMuPDF. Keep Python and C++ assertions enabled. All numerical certificates can be run separately without PyMuPDF or TeX. The checks cover finite calculations. They cannot establish the analytic results by themselves.

* fifthmain_check.py checks numerical constants for the two analytic estimates and the sieve application using rational arithmetic.
* fifthtail_check.py uses fifthtail_check.cpp for the polynomial comparison and computes the moments of the random walk minimum.
* fifthsmooth_check.py obtains seven upper bounds from the same C++ file, then calculates lower bounds for the part unaffected by resets.
* fifthunion_check.py uses fifthunion_check.cpp to propagate overlap savings through 153 steps by outward integer rounding. It takes the seven averages as inputs from fifthsmooth_check.py. Run all three probability checks to cover the chain of dependencies.
* fifthmodel_check.py verifies the bounds used for the two fixed sets on opposite sides of 2.
* tailcheck.py, fourthlinear_check.py, threshold_check.py and fourthsemi_check.py correspond to Appendices A, B, C and D.

The reported values are asymptotic. The archive contains no computation of S_100 at a particular large x.
