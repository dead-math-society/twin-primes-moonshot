# Project-Gemini

Research drafts on the [four conjectures](original/wall-conjectures.pdf) in the original problem sheet and a finite weighted sum for twin primes. Volumes 11 through 13 estimate the sum without using the sign of the twin prime count. Volume 10 studies the parity of the number of prime factors of a shifted prime. Volume 9 bounds the error from truncating the weighted sum at 100 factors.

**Twin primes remain open.** The papers give proposed mathematical arguments and reproducible numerical bounds. They have not undergone independent peer review or formal verification. Some articles state additional hypotheses explicitly.

## Start here

- [Three-page guide to volume 13](reports/ThreeMarksGuide.pdf) gives the new bounds, proof sketches and open questions.
- [Direct estimate](reports/thbuch.pdf) combines the [lower sieve](reports/thlow.pdf) and the [three-prime polynomial](reports/thmark.pdf) with a second sieve on a cofactor.
- [Successors with two or three factors](reports/thtri.pdf) improves the parity threshold and gives a lower bound when prime and semiprime successors both count.
- [Sign test](reports/thnew.pdf) gives a sufficient condition on a multiplicative correlation at distance two.
- [Signed progression error](reports/thlev.pdf) reduces the distribution exponent for the conditional estimate below 2.5.
- [Semiprime weight](reports/thdual.pdf) bounds the cost of a class of Selberg squares in a model.
- [Complete volume 13](reports/ThreeMarksReport.pdf) collects seven articles in 43 pages. The [verification notes](research/13-three-marks/NOTES13.md) list the checkers.

### Volume 12

- [Three-page guide to volume 12](reports/TwoMarksGuide.pdf) summarizes the direct estimate, the parity test and a conditional route below 2.5.
- [Combined direct estimate](reports/twbal.pdf) gives the two bounds and the interval verification for pairs of marked primes.
- [Lower sieve](reports/twlow.pdf) and [further correction](reports/twlowplus.pdf) recover terms lost in the least-prime subtraction.
- [Signed progression error](reports/twlev.pdf) specifies the additional estimate needed in the conditional argument.
- [Complete volume 12](reports/TwoMarksReport.pdf) collects nine articles in 48 pages.
- [Review and reproduction notes](REVIEW.md) connect the proofs to the source files and arithmetic checks.

### Earlier direct bounds and comparison examples

- [Three-page guide to volume 11](reports/DirectBoundGuide.pdf) summarizes the direct bound and the comparison examples.
- [Direct estimate](reports/elevenmain.pdf) gives the sieve argument and the stronger conditional result.
- [Four-factor comparison](reports/ellpfour.pdf) shows what the divisor counts through level $5/8$ can miss.
- [Mixed moments](reports/elmom.pdf) reduces the problem to a correlation over pairs of composites at gap two.
- [Complete volume 11](reports/DirectBoundReport.pdf) collects seven articles in 50 pages.

### Earlier parity results

- [Three-page guide](reports/ParityBoundsGuide.pdf) gives the main estimates, proof sketches and open conditions.
- [Switched sieve](reports/tenthswitch.pdf) derives the new sufficient thresholds for primes.
- [Fixed-gap calculation](reports/tenthfixed.pdf) proves the parity estimates on two larger sets of integers.
- [Two-sided test](reports/tenthpair.pdf) applies the same weight to both numbers at distance two.
- [Complete volume 10](reports/ParityBoundsReport.pdf) contains the guide and eight articles in 53 pages.

## What the bound says

For primes $p$ in $(x/2,x]$, let $T$ count those for which $p+2$ is prime. Write $P=\pi(x)-\pi(x/2)$ and $N=2C_2P/\log x$, with $C_2$ the twin prime constant. The sum $S_{100}$ uses squarefree $n=p+2$ with an even number of distinct prime factors from 2 through 100. It adds their weights and divides by $N$, where

$$
W(n)=\sum_{d\mid n}\mu(d)\left(\frac{\log(n/d^2)}{\log x}\right)_+.
$$

The [volume 9 proof](reports/ninthmain.pdf) argues that

$$
\limsup_{x\to\infty}\left|T/N + S_{100} - 2\right| < 0.00190886.
$$

This lowers the proposed truncation bound by **26.5%** from the previous 0.00259588. The signed estimate stops after identifying the 89 smallest factors except at very small scales. The correction tracks the size of a marked factor in 32 bands.

The inequality would give $S_{100}<2.00190886$ for all sufficiently large $x$. A bound of $S_{100}\le 1.99809114$ along an unbounded sequence would then imply infinitely many twin primes. Establishing such a sequence, including the stronger target of 1.989, remains open. A smaller truncation error alone cannot exclude $T/N\to 0$.

## Brandon's question about a direct upper bound

The [volume 13 draft](reports/thbuch.pdf) gives **$\limsup S_{100}<4.675571$**, down from [4.6977](reports/twbal.pdf). The separate two-factor bound improves from $4.41131$ to $4.397925$. Both calculations avoid using $T\ge0$. They rely on the earlier tail and distribution arguments, including [Pascadi's preprint](https://arxiv.org/abs/2505.00653v2). A classical version in [volume 11](reports/elevenmain.pdf) uses level $1/2$ and an earlier absolute tail to give $7.0612$ for the full sum.

Subtract the indicator of having no prime factor below $x^{0.276}$, weighted by $\log n/\log x$, from the divisor sum before averaging. This combines the signed factor counts and makes the coefficient of the divisor one vanish exactly. Restore only qualifying composites by sieving their predecessors. The earlier [volume 6 bound](research/06-parity/sixthsieve.tex) of $3.4809$ involves $B+2T/3+R$ after normalization. Dropping the twin term to bound the semiprime sum $B$ would use the excluded sign.

Marking a third prime and increasing the sieve levels improves the lower estimate at exponent $0.276$ from $0.597522$ to $0.61025264$. A polynomial in divisibility indicators bounds the cost of restoring the rough composites by $3.28681347$. Exposing the least prime of a cofactor saves another $0.00289942$. Together they give

$$
\limsup S_{100}<2-0.61025264+3.28681347-0.00289942+0.00190886<4.675571.
$$

**A direct upper bound below $2.5$ remains open.** The [conditional argument](reports/thlev.pdf) gives $\limsup(S_{100}-J_{7/8})<2.474665$. An upper estimate $\limsup J_{7/8}\le0.0253$ would suffice. At exponent $0.8703$ the bound with the error subtracted is $2.499973$. Both statements use the set allowing all triples in Section 3. A restricted set contained in the volume 12 moduli suffices at exponent $0.8724$ with an upper bound of zero on its limiting signed error. The required cancellation is open.

The [four-factor example](reports/ellpfour.pdf) gives artificial weights on odd composites for which the analogous sum exceeds $2.5468$ in the limit. Every odd divisor test $1<d\le x^{5/8}$ has the expected count with arbitrary logarithmic savings, even on subintervals. The example also respects upper multipliers of $3.2$ for semiprimes and $2$ for every higher fixed factor count on compact subsets of the factor simplex. These tests alone cannot force a bound below $2.5$. The example does not require $n-2$ to be prime. It gives no lower bound on the actual $S_{100}$.

## A direct test along a sequence

For $a$ in $J=[0.265,0.268]$, retain only primes $p$ in $(x/2,x]$ for which $p+2$ has no prime factor below $x^a$. Let $R_a$ be their count and $Q_a$ their sum weighted by $(-1)^{\Omega(p+2)}$, with $\Omega$ counting prime factors with multiplicity. The [lower sieve](reports/thlow.pdf) and [estimate for triples](reports/thtri.pdf) give the proposed uniform estimate

$$
2T+Q_a-0.2342R_a\ge(0.02636-o(1))N.
$$

This raises the sufficient threshold from [0.2194 in volume 12](reports/TwoMarksGuide.pdf) to **0.2342 on the same interval**. If $\liminf_{x\to\infty}\inf_{a\in J}Q_a/R_a\le 0.2342$, then $\limsup T/N\ge0.01318$ and $\liminf S_{100}<1.98872886$. The cutoff may vary with $x$. On $[0.2675,0.2685]$, a threshold of 0.2391 suffices. **The required upper estimate for primes is open.** The truncation error is unchanged.

Without a bias assumption, if $B_a$ counts prime $p$ for which $p+2$ is a product of two primes each at least $x^a$, we obtain $T+B_{0.3002}\ge (0.00041-o(1))N$. This leaves open the possibility that the semiprimes account for the entire lower bound.

The [new sign test](reports/thnew.pdf) gives another implication. Define $f_x$ by complete multiplicativity from its values on primes. Set it to zero below $x^{0.22}$, to $-1$ from there through $\sqrt x$ and to $+1$ above $\sqrt x$. Then

$$
Z_x=\frac1N\sum_{x/2<m\le x} f_x(m) f_x(m+2)\le4T/N-0.029572+o(1).
$$

Thus $\limsup Z_x>-0.029572$ would imply infinitely many twin primes. This lower estimate at the fixed shift two remains open.

The [fixed-gap paper](reports/tenthfixed.pdf) keeps the test on $m+2$ and allows $m$ to have up to three prime factors, all at least $x^{1/7}$. For this larger set the draft proves a bias below 0.1313. With up to four factors, all at least $x^{1/8}$, the bound is below $-0.0019$. Transferring either bound to prime $m$ requires controlling the contribution from composite $m$. The [two-sided paper](reports/tenthpair.pdf) instead gives sufficient conditions on a correlation at the single shift two. Those conditions also remain open.

## Reproduce the calculation

Run the commands below from this directory (`papers/project-gemini/`) with Python 3.10 or later and assertions enabled.

```sh
python3 reproduce.py quick
```

This uses only the standard library and the committed count tables. The combined total should read `0.001908857120427003`. It also checks selected volume 10 bounds, the volume 11 direct calculation and the four-factor comparison. For volume 12 it checks the conditional thresholds and the minimum cost of the square method. For volume 13 it checks the obstruction for the semiprime weight. Use the full build for the direct estimate and its interval certificates. The inequalities are checked with rational arithmetic.

To regenerate the volume 9 count tables, run the following with a C++17 compiler named `g++` that supports 128-bit integers and signed-overflow checks.

```sh
(cd research/09-moving-cutoff && python3 ninthmain_check.py)
```

For a full rebuild of volume 13, use the same C++ compiler and install TeX Live with `pdflatex`, Latin Modern and the packages used by the papers, then run

```sh
python3 -m pip install -r requirements.txt
python3 reproduce.py full
```

The PDFs and regenerated source archive go to `build/13-three-marks/`. See [REVIEW.md](REVIEW.md) for earlier volumes and a faster PDF-only build.

## Research archive

Each volume preserves its original notation and numerical bounds. Later estimates supersede earlier ones for the same quantity. The guide links open shorter summaries.

| Volume | Report | Guide | Sources and checks |
| --- | --- | --- | --- |
| 13 | [Three marked primes and a sign test](reports/ThreeMarksReport.pdf) | [3 pages](reports/ThreeMarksGuide.pdf) | [Three marks](research/13-three-marks/) |
| 12 | [Sharper direct bounds with two marked primes](reports/TwoMarksReport.pdf) | [3 pages](reports/TwoMarksGuide.pdf) | [Two marks](research/12-two-marks/) |
| 11 | [A direct bound for the 100-factor sum](reports/DirectBoundReport.pdf) | [3 pages](reports/DirectBoundGuide.pdf) | [Direct bound](research/11-direct-bound/) |
| 10 | [One-sided parity estimates at shift two](reports/ParityBoundsReport.pdf) | [3 pages](reports/ParityBoundsGuide.pdf) | [Parity bounds](research/10-parity-bounds/) |
| 9 | [The 100-factor error with a moving cutoff](reports/MovingCutoffReport.pdf) | [3 pages](reports/MovingCutoffGuide.pdf) | [Moving cutoff](research/09-moving-cutoff/) |
| 8 | [Cancellation across the 100-factor cutoff](reports/CancellationReport.pdf) | [3 pages](reports/CancellationGuide.pdf) | [Cancellation](research/08-cancellation/) |
| 7 | [Twin primes, ranks and short averages](reports/RankReport.pdf) | [3 pages](reports/RankGuide.pdf) | [Ranks](research/07-ranks/) |
| 6 | [The 100-factor test and the parity barrier](reports/ParityReport.pdf) | [3 pages](reports/ParityGuide.pdf) | [Parity](research/06-parity/) |
| 5 | [A tighter bound on the twin prime sum](reports/SequenceReport.pdf) | [3 pages](reports/SequenceGuide.pdf) | [Sequences](research/05-sequences/) |
| 4 | [Twin primes and the finite composite sum](reports/ThresholdReport.pdf) | [3 pages](reports/ThresholdGuide.pdf) | [Threshold](research/04-threshold/) |
| 3 | [A finite test and progress on four conjectures](reports/Advances.pdf) | [3 pages](reports/Guide.pdf) | [Finite test](research/03-finite-test/) |
| 2 | [Composite neighbours of primes](reports/wall-followup.pdf) | [4 pages](reports/wall-sketches.pdf) | [Composite neighbours](research/02-composite-neighbours/) |
| 1 | [Four conjectures and the gap to twin primes](reports/wall-research.pdf) | Opening pages | [Foundations](research/01-foundations/) |

[Earlier articles used as inputs](reports/inputs/) are also available individually. The papers cite their mathematical sources, including the [OpenAI mathematics collection](https://github.com/openai/math/blob/main/CONTENTS.md) and [Maynard's large-modulus theorem](https://arxiv.org/abs/2006.06572v2). The original problem sheet is preserved as supplied. Its descriptions of the literature reflect the context in which it was written.

