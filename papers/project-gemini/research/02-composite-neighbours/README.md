# Composite neighbours of primes

Run `python3 second.py` in this directory to build wall-followup.pdf with Python 3, PyMuPDF and TeX Live. The script runs the two arithmetic certificates before compiling and merging the notes. The combined PDF has a linked reading guide on page 2. The guide uses fixed page ranges for this edition. If changing the lengths of the notes, update the guide and the page-count check.

The proofs are research proposals. Several invoke recent preprints, and the notes identify their inputs. The arithmetic checks certify only the explicit numerical inequalities.

- loworder_check.py uses integer interval bounds for the sieve constants and the two benchmark integrals.
- mass_check.py uses rational arithmetic to check the fixed-factor table.
- first/main.tex, first/analytic.tex, first/initial.tex and first/eh.tex supply the earlier arguments used in the supplements. To build them, change to first and run pdflatex on main.tex and eh.tex twice each.
- The determinant arguments refer to the first version of Hughes, https://arxiv.org/abs/2612.15815v1. The second progression refinement refers to https://arxiv.org/abs/2611.29075v2.

