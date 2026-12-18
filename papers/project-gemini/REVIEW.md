# Reviewing the direct, parity and truncation estimates

## Volume 13 proof and checks

Read the [guide](reports/ThreeMarksGuide.pdf) and [verification notes](research/13-three-marks/NOTES13.md). Page numbers refer to the [43-page report](reports/ThreeMarksReport.pdf). The first three papers give the direct bounds without a sign assumption on the twin count.

1. Pages 4–8 give the [combined proof](reports/thbuch.pdf). Check the cancellation at divisor one and the identity at the old level before inserting higher levels. The [interval verifier](research/13-three-marks/thbuch_check.cpp) checks the [level table](research/13-three-marks/thbuch.raw). The [arithmetic](research/13-three-marks/thbuch_check.py) uses a lower bound on the savings over a whole cell, including when the old level depends on a choice of prime.
2. Pages 9–14 establish the [lower estimate](reports/thlow.pdf). Check that each new mark is part of the earlier subtraction, that the two gains are disjoint and that the factors of the modulus can be grouped at the claimed levels. The earlier lower bound of 1.17611 is an input.
3. Pages 15–20 bound the [cost on rough composites](reports/thmark.pdf). Inspect the pointwise correction when the polynomial is negative, the direction of each sieve, and the dependence of the level on the sizes of the marked primes.
4. Pages 21–26 cover [rough triples](reports/thtri.pdf) and the separate estimate allowing semiprime successors. Check the opposing signs of the two decompositions and uniformity when the cutoff varies. The upper bound on the actual prime bias remains open.
5. Pages 27–33 give the [sign test](reports/thnew.pdf). Check the classification of exceptional composites, counting from both ends and the distribution estimates for both shifts. A lower bound on the correlation is still needed.
6. Pages 34–39 give a [signed error](reports/thlev.pdf). Verify the unique assignment of marks and the correction on products of five primes. Inclusion of the restricted moduli in the volume 12 set compares absolute errors only.
7. Pages 40–43 study the [semiprime weight](reports/thdual.pdf). Check the positive kernel, support extension, dual inequality and discrete limit. This obstruction applies to the specified pricing rule.

## Volume 12 proof and checks

Read the [guide](reports/TwoMarksGuide.pdf) and [verification notes](research/12-two-marks/NOTES12.md). Page numbers here refer to the [48-page report](reports/TwoMarksReport.pdf).

1. Pages 4–9 give the [combined proof](reports/twbal.pdf). Check the cancellation at divisor one, the transfer of the volume 11 product estimates and the loss from changing the exponent $0.110$ in the single-mark lower sieve. The [interval verifier](research/12-two-marks/twbal_check.cpp) checks every proposed level in [the table](research/12-two-marks/twbal.raw). The [combination step](research/12-two-marks/twbal_check.py) selects a level independently for each term, with the same underlying product mass.
2. Pages 10–19 give two lower-sieve improvements. Check that the second prime is the least factor of the cofactor, that the two restored intervals are disjoint and that the original coefficient at divisor one stays equal to one. The parity test on page 19 is sufficient for the desired sequence. The ratio estimate on the shifted primes remains open.
3. Pages 20–30 derive the five weighted upper sieves and the signs of the single and pair terms. Check the sieve supports for each ordered pair. The positive correction on the four- and five-factor simplices is charged once. Pages 31–38 concern the two-factor sum alone. Check the Selberg square on composite predecessors and the Bernstein polynomial inequalities up to the exponent $5/24$.
4. Pages 39–43 give a [conditional estimate](reports/twlev.pdf). Verify that each modulus has a unique set of marks, that its signed error enters with coefficient $-\mu(d)$ and that the unproved hypothesis is kept separate. Pages 44–48 optimize a class of squares on pairs of composites. The minimum applies only to that method.

## Volume 11 proof and checks

Read the [guide](reports/DirectBoundGuide.pdf) and [check list](research/11-direct-bound/NOTES11.md). The page ranges refer to the [50-page report](reports/DirectBoundReport.pdf). A direct proof with an upper bound below $2.5$ is still missing.

1. On pages 4–8 check the exact cancellation of the coefficient of divisor one in the [direct bound](reports/elevenmain.pdf). In particular the lower sieve must have coefficient exactly one, and the subtraction must retain $\log n/\log x$. Check the lower estimate of [volume 10](research/10-parity-bounds/tenthpacking.tex) at $a=0.276$. The cost for three or more marked factors is charged once across the two- and three-factor inputs.
2. On pages 9–11 inspect the passage from the [marked estimate](research/10-parity-bounds/tenthanalytic.tex) for primes to products of primes. For two large prime factors the draft expands each with the Heath–Brown identity. Check [Pascadi, Propositions 4.4, 5.2 and 5.5](https://arxiv.org/abs/2505.00653v2) for an intermediate variable and [Maynard, Proposition 5.2 and Section 7](https://arxiv.org/abs/2006.07088v1) for two long variables. Page 12 separates the classical input from the open level-$0.90$ hypothesis.
3. Pages 14–23 introduce the [marked weights](reports/ellptransfer.pdf) and [partial transfer](reports/elchen.pdf). Pages 24–29 use the [four-factor exchange](reports/ellpfour.pdf). Check every cancelled divisor on page 25, the loss from each triple on page 26, the limiting semiprime densities on page 27 and the inner and outer approximations on page 28. The signed variant on page 29 restores the count at divisor one by allowing negative mass on primes.
4. Pages 30–40 give a second signed construction. Its factor density bound and exponent differ from the four-factor case. Pages 41–46 give a [relation with a mixed moment](reports/elmom.pdf) at gap two. Only the comparison example in that article drops the gap constraint. Pages 47–50 study the cost of a particular class of smooth weights. None of these comparison results bounds the actual prime sum from below.

## Volume 10 proof and checks

Read the [three-page guide](reports/ParityBoundsGuide.pdf) and the [list of numerical checks](research/10-parity-bounds/NOTES10.md). Page numbers here refer to the [53-page report](reports/ParityBoundsReport.pdf). The prime-only bias inequality is an open hypothesis.

1. On pages 4–9 inspect the grouping of the lower sieve moduli and the distribution estimate for each marked prime. The main lower bound at exponent $1/4$ is $1.14074N-o(N)$.
2. On pages 10–14 check that each sieve remainder allows its own distinguished prime and that the main term stays the same. The [C++ program](research/10-parity-bounds/tenthswitch_check.cpp) verifies the candidate levels in [the table](research/10-parity-bounds/tenthswitch.raw). It also computes upper sums on a grid of denominator 336000. The [Python checker](research/10-parity-bounds/tenthswitch_check.py) combines those sums with the lower sieve using rational inequalities.
3. Pages 15–20 use a level of distribution of $1/2$ for products of primes. The [proof](reports/tenthfixed.pdf) bounds how many first entries have too many factors. The residual contribution from composites is a separate open question.
4. Pages 21–39 study a phase discrepancy, a restriction on the second smallest factor and averages over shifts. Check the domain of each estimate. An exceptional set for the shift average can include two.
5. Pages 40–50 construct two comparison sets that agree on the stated unsigned tests. The sets exhibit a limitation of those tests. They do not give a counterexample for primes.
6. Pages 51–53 apply the sieve with both signs of the shift. Check the change in the sifting limit, the small strip of balanced semiprimes, and the subtraction of mixed pairs in the [two-sided estimate](reports/tenthpair.pdf).

## Volume 9 proof and checks

Read the [volume 9 guide](reports/MovingCutoffGuide.pdf) first. The following page numbers refer to the [63-page report](reports/MovingCutoffReport.pdf). The main proof and parity test are separate arguments. Neither the parity test nor the comparison at 102 factors is an input to the truncation bound.

1. Pages 4–13 give the [main proof](reports/ninthmain.pdf). The reduction uses the [absolute expansion](reports/inputs/absolute.pdf) and [upper sieve](reports/inputs/fifthswitch.pdf). The key distinction is between the number of small factors and the total number of factors. The cutoff for a small factor is $1/2250$ in normalized logarithmic size.
2. Pages 14–20 give the [signed estimate](research/09-moving-cutoff/ninthsieve.tex). Check the passage from fixed to moving cutoffs, the selection of sieve levels, [Maynard's Corollary 1.2](https://arxiv.org/abs/2006.06572v2) and [Fouvry's Corollary 5](https://www.numdam.org/item/ASENS_1987_4_20_4_617_0/). Using Maynard alone gives a total below 0.00192799.
3. For the correction terms revisit pages 6–12. Check the two one-sided count tests, the transfer of the position weight, and the upper enclosures in [ninthcount.cpp](research/09-moving-cutoff/ninthcount.cpp). The code follows 64 deletions and counts gaps in the first 36. A separate first-crossing calculation checks every zero-slack survival value. The next barrier rises by $B$, so the recurrence must begin at $-B$. The tables use units of $2^{-57}$.
4. Pages 21–27 sharpen the unrestricted absolute coefficient at 102 factors to 0.210701. The restricted estimate on pages 4–13 is stronger for this particular cutoff.
5. Pages 28–38 develop the [rough parity test](reports/ninthadaptive.pdf). Check the restricted lower sieve support and the application of [Pascadi's Propositions 4.4 and 5.2](https://arxiv.org/abs/2505.00653v2). The interval calculation uses an 84000-denominator grid. Pages 39–63 study three other approaches using multiplicative signs, sampled entire functions and correlations. Their sufficient conditions for the desired sequence are unproved.

| Contribution | Rounded upper bound |
| --- | ---: |
| Signed sum with at least 89 small factors | 0.0000433019 |
| Correction through 100 factors | 0.0008754778 |
| 102 factors, fewer than 89 small | 0.0006447615 |
| At least 104 factors, fewer than 89 small | 0.0003453161 |
| Model and minimum-coordinate terms | $10^{-14}$ |
| **Claimed strict bound** | **0.00190886** |

The [main checker](research/09-moving-cutoff/ninthmain_check.py) verifies this sum with rational arithmetic. The [volume notes](research/09-moving-cutoff/NOTES9.md) list the individual checks. Mathematical review of the analytic arguments and prior inputs is still needed.

## Running the checks

Run these commands from the Project-Gemini directory under `papers/`. Keep assertions enabled in both Python and C++. Python 3.10 or newer is recommended. The quick command needs only the Python standard library.

| Command | What it does |
| --- | --- |
| `python3 reproduce.py quick` | Sums the volume 9 tables and checks selected bounds in volumes 10 through 13. |
| `python3 reproduce.py pdf` | Rebuilds volume 13 and its ZIP without rerunning the numerical programs. |
| `python3 reproduce.py full` | Runs the volume 13 checks and builds the report. |
| `python3 reproduce.py pdf --volume 7` | Rebuilds a selected earlier report. Any number from 1 through 13 works. |
| `python3 reproduce.py full --volume all` | Rebuilds every volume in order with its original checks. |

The PDF builds need PyMuPDF (installed with `python3 -m pip install -r requirements.txt`) and TeX Live with Latin Modern, `pdflatex`, `microtype`, `mathtools`, `booktabs`, `fancyhdr` and `hyperref`. Some earlier build scripts always run their arithmetic checks. Volume 13 and several earlier full runs also need `g++` with C++17, signed 128-bit integers and the signed integer overflow sanitizer. Allow several minutes for the larger computations.

Each volume keeps the sources and checkers used for that edition, including shared files. The [build wrapper](reproduce.py) assembles the older inputs expected by each script in a temporary directory, then copies the regenerated PDFs and ZIPs to `build/`. The original reports remain untouched. To keep single-volume builds independent, earlier PDFs included in a ZIP come from the committed reports. Timestamps and PDF metadata can change across builds.

## Volume 8 archive

The [three-page guide](reports/CancellationGuide.pdf) gives the definitions and a short proof sketch. Page references below are to the [75-page report](reports/CancellationReport.pdf). The article PDFs have their own page numbers.

### How to follow the earlier proof

1. **Expansion and normalization.** Read the [absolute expansion](reports/inputs/absolute.pdf) and [many-factor sieve](reports/inputs/fifthswitch.pdf) for the earlier reductions. The volume 8 proof uses the limiting factor densities and a model density of 8/5.
2. **Signed sum.** On pages 14–27, fix the small prime factors of the successor $p+2$ and sum over all complementary factor counts. The [variable-level argument](research/08-cancellation/eighthlevels.tex) uses 425 levels from 88/64 through 512/64. Check the application of [Maynard, Corollary 1.2](https://arxiv.org/abs/2006.06572v2) and the treatment of lists that fail at some levels.
3. **Corrections.** On pages 4–13 the proof recovers the exact cutoff at 100. A factor $q$ is small if $\log q/\log(p+2)<1/40000$. The signed sum includes every configuration with at least 86 small factors. The proof subtracts configurations through 100 that were included, and adds omitted configurations above 100 with fewer than 86 small factors. Check both count inequalities and the changes of variables in the Fourier estimate.
4. **First omitted count.** Pages 28–47 use rank comparisons, weighted unions and energy bounds for the 102-factor term. See the [previous rank argument](reports/inputs/seventhmain.pdf) and [position estimate](reports/inputs/sixthoptimal.pdf) for the earlier inputs.
5. **Independent comparisons.** Pages 48–56 give a separate estimate for all even cutoffs. Pages 57–75 study absolute and signed decay. The proposed lower bound for the absolute simplex integral does not give a lower bound for the actual error for primes. The stronger decay estimates for regular densities would require additional regularity of the prime densities to apply here.

### Earlier error budget

| Contribution | Rounded upper bound |
| --- | ---: |
| Signed sum over all counts with at least 86 small prime factors | 0.000057640 |
| Correction through 100 factors | 0.000584547 |
| 102 factors, fewer than 86 small | 0.000952325 |
| At least 104 factors, fewer than 86 small | 0.001001364 |
| Model and minimum-coordinate terms | $10^{-14}$ |
| **Claimed strict bound** | **0.00259588** |

The last figure rounds up. The [final checker](research/08-cancellation/eighthmain_check.py) verifies each subtotal and the combined bound using rational numbers. These checks leave the analytic steps, including the sieve arguments and limiting operations, for mathematical review.

### Inspecting individual steps from volume 8

Run the following from [research/08-cancellation](research/08-cancellation/) to examine particular parts. The [volume notes](research/08-cancellation/NOTES8.md) list the rest of the checks.

```sh
python3 eighthlevels_check.py
python3 eighthmain_check.py --reuse
python3 eighthmain_check.py
```

The first command bounds the coefficient of the small-prime estimate. The second consumes the supplied raw tables. The third compiles [eighthcount.cpp](research/08-cancellation/eighthcount.cpp), runs it with denominator 40000 and flags 1 and 0, and compares the resulting integers against [eighthhigh.raw](research/08-cancellation/eighthhigh.raw) and [eighthlow.raw](research/08-cancellation/eighthlow.raw). The integers use units of $2^{-58}$. The rank and support computation has its own [table](research/08-cancellation/eighthrank2.txt), [output](research/08-cancellation/eighthunion.raw) and [checker](research/08-cancellation/eighthunion_check.py).

