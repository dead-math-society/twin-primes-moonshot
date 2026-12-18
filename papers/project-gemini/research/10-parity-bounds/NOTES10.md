# Volume 10 − One-sided parity estimates at shift two

These draft arguments address the one-sided inequality from volume 9. All conclusions that would imply infinitely many twin primes require an additional hypothesis. The estimates for almost primes change the first set of integers. The shift averages allow exceptions at individual shifts.

## Check the papers

From this directory run `python3 tenth.py` to execute the arithmetic checks, typeset the papers and assemble the report, guide and source archive. For a clean build in an isolated directory use `python3 reproduce.py full` from the Project-Gemini directory. Use Python 3.10 or later with assertions enabled, PyMuPDF, pdfLaTeX, and g++ with C++17, 128-bit integers and the signed overflow sanitizer. Build instructions for the earlier papers are in [REVIEW.md](../../REVIEW.md).

| Pages | Checker | What to check analytically |
| --- | --- | --- |
| 1–3 | `tenthguide_check.py` | Phase and Fourier thresholds. The lower bound 0.1705 also needs the switching certificate. |
| 4–9 | `tenthpacking_check.py` | Grouping the sieve moduli, the level for a marked prime and the limiting sieve constants. |
| 10–14 | `tenthswitch_check.py` | Permitting the prime choice to vary between remainder terms, then integrating the resulting levels. The script compiles `tenthswitch_check.cpp` to verify `tenthswitch.raw` and bound the integrals. |
| 15–20 | `tenthfixed_check.py` | Linear sieve for products of primes at residue 2 or −2, reversal of the sieve to bound discarded terms, and the cube sections for tail volumes. |
| 21–26 | `tenthanalytic_check.py` | The marked subtraction, correction for repeated marks and phase expansion. |
| 27–32 | `tenthweights_check.py` | The change of the population when the second factor is restricted. |
| 33–39 | `tenthshifts_check.py` | Distribution over shift intervals, passage to a uniform cutoff and the unresolved Fourier estimate at shift two. |
| 40–50 | `tenthmodel_check.py` | The hypotheses satisfied by the comparison sets and the decay for a single bounded weight. The sets are artificial. |
| 51–53 | `tenthpair_check.py` | Sieve bounds with the two signs of the shift, the smaller sifting cutoff and the subtraction of previously counted pairs. |

A passing run confirms the programmed finite inequalities. The use of distribution theorems, asymptotic limits, and transfer of the numerical bounds into the proofs still needs mathematical review. The volume 9 bound on the truncation error is used only when translating the new conditions into bounds on the 100-factor sum.
