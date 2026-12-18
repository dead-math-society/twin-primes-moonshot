# The 100-factor error with a moving cutoff

This volume contains eight research articles, a three-page guide and their numerical checks. The analytic arguments remain subject to review. The proposed bound is on the limsup of the absolute truncation error. The paper on variable cutoffs proves inequalities that would turn a one-sided parity estimate into the desired sequence. Establishing that estimate remains open.

## Computation

Use Python 3.10 or later with assertions enabled. C++ programs use g++ with C++17, 128-bit products and a signed-overflow sanitizer. In the source directory or the extracted archive run

```sh
python3 ninthmain_check.py --reuse
python3 ninthmain_check.py
python3 ninthsieve_check.py
```

The first command sums the archived arrays with rational arithmetic. The second compiles ninthcount.cpp, verifies all 64 zero-slack boundaries against an exact first-crossing count, and regenerates the high and low arrays. Allow several minutes for each array. Use denominator 2250, high flag 1 or 0 and the default grid of 2048 with 192 layers. The third checks the bounds in the moving-cutoff argument, including an alternative without Fouvry's result.

Run the following for the other six articles.

```sh
python3 ninthfirst_check.py
python3 ninthparity_check.py
python3 ninthadaptive_check.py
python3 ninthdual_check.py
python3 ninthdirect_check.py
python3 ninthshift_check.py
```

The separate 102-factor comparison uses the earlier rank profile, position and walk computations. Its checker finds the five needed files in the sibling 08-cancellation directory or in the extracted archive. The adaptive checker imports the parity checker and evaluates an 84000-denominator mesh. All numerical checks are independent of network access.

## Rebuilding

In a repository checkout use python3 reproduce.py pdf or python3 reproduce.py full at the root. In the extracted archive use python3 ninth.py --skipchecks or python3 ninth.py with PyMuPDF and pdflatex installed. Both scripts regenerate the combined report with internal links. Earlier results used by this volume are available in the previous reports and research directories of Project-Gemini. Earlier articles sometimes quote the volume 8 error to keep their implications independent of the new one.

## Review priorities

Check the moving sieve cutoff and selection of the two distribution theorems, the integration by parts with a discontinuous count, and the recurrence near a barrier. At zero slack the next barrier rises, so treating negative initial slack as immediate failure would understate the survival probability. For the parity test, verify the grouping of sieve moduli and the use of Pascadi's convolution estimate separately. The numerical checks do not validate applications of analytic theorems.
