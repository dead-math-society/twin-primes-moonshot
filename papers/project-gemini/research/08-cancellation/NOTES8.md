# Cancellation across the 100-factor cutoff

Start with CancellationGuide.pdf. Its page ranges refer to CancellationReport.pdf.
The eleven individual articles are in articles/. Earlier proofs needed by the report
are in dependencies/. The formulation of the 100-factor test is given on the
first page of the guide. All articles are research drafts and await peer review.

## Scope

The central claim is an asymptotic upper bound of 0.00259588 for the absolute
truncation error. The direct numerical upper bound on S_100 is 2.00259588 for
sufficiently large x. No unbounded sequence below 1.989 or below the new
sufficient threshold of 1.99740412 has been proved. The signed cancellation
argument uses the linear sieve and Maynard’s large-modulus theorem. It uses no
smoothness assumption on the limiting densities. The separate grouped switching
comparison and the three final articles on decay are independent of this number.

## Reproducing the checks

Use Python 3.10 or newer without optimization, plus g++ with C++17, signed
128-bit integer support and the signed-overflow sanitizer. Run from the extracted
archive directory. No network access is required. The checks verify inequalities
and computations only. The mathematical reductions and cited results require
separate review.

* Run `python3 eighthmain_check.py --reuse` for the final rational summation
  using the supplied raw files. The displayed decimals are rounded for reading.
* Run `python3 eighthmain_check.py` to compile eighthcount.cpp, recompute both
  count tables, compare them to the supplied outputs and perform the same
  summation. The two runs use denominator 40000 with flags 1 and 0. Each
  file contains indices and nonnegative integers in units of 2^(-58).
* The small-prime cancellation estimates use eighthalt_check.py and
  eighthcube_check.py and eighthlevels_check.py, with the earlier quadrature in sixthmain_check.py.
* The first omitted term uses eighthrank_check.py, eighthlayer_check.py,
  eighthunion_check.py, eighthenergy_check.py, eighthposition_check.py and
  the earlier seventhmain_check.py, seventhrank_check.py and seventhwalk.py.
  The support program recomputes eighthunion.raw using the certified table
  eighthrank2.txt. The position code checks index 90 as well as weighted means.
* The all-cutoff comparison also uses eightharith_check.py.

The full build requires pdflatex with Latin Modern and common TeX Live packages
and Python with PyMuPDF. Run `python3 eighth.py` for the checks and the combined
report. Allow several minutes for the C++ computations. For a PDF-only rebuild
using fresh LaTeX output, run `python3 eighth.py --skipchecks`. The script
recreates the PDF files and archive in this directory. It checks the page
ranges, link targets and archive integrity. Keep all paper sizes and page breaks
when using the index in the guide.
