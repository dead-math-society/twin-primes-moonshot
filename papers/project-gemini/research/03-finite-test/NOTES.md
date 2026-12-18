# A finite test for twin primes and progress on four conjectures

Read Guide.pdf for the three-page summary or Advances.pdf for the full papers. Its bookmarks use the combined page numbers. Each article also has local numbering. The dependencies directory contains earlier research drafts used by the determinant arguments. The new papers and the earlier arguments are proposals pending independent checking. No priority claim or formal verification is made.

Run python3 third.py in the extracted directory with TeX Live and PyMuPDF installed. This checks the arithmetic, compiles and merges the notes, and tests links and output files. The scripts can also be run individually in standard Python without the PDF build tools.

- tailcheck.py checks the rational bounds in Theorem 2 of absolute.tex and the summary table.
- newtest.py checks the sieve and model integrals by integer bounds.
- coverage3check.py checks the missed-volume bounds in fewer.tex by exact finite counting.

These certificates cover the displayed numerical estimates, leaving the analytic arguments to mathematical review.
