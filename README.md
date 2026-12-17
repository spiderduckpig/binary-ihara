# A lower bound for the binary Ihara constant

Let $N_2(g)$ be the largest number of rational points on a smooth projective
geometrically integral curve of genus $g$ over $\mathbb F_2$. The result is

$$
 A(2)=\limsup_{g\to\infty}\frac{N_2(g)}{g}
 \ \ge\ \frac{16382}{45843}=0.35735008616\ldots .
$$

The [statement](Challenge.lean) gives the function-field definition in full.
The [solution](Solution.lean) proves `BinaryIhara.lower_bound` by applying
[`UnitDistance.Ihara.Eight.ihara_lower`](UnitDistance/Ihara/Eight/Final.lean).
The theorem has no hypotheses. It guarantees high point counts along
unbounded genera. The exact value of $A(2)$ is unknown.

## What is counted

The field $K$ of a witness is finite separable over $\mathbb F_2(x)$ for a
transcendental element $x$. Every element algebraic over $\mathbb F_2$ must
belong to $\mathbb F_2$. These conditions give a function field in one
variable with full constant field.

The conventional curve interpretation uses the normalization of the
projective line in $K$. It is finite over the line and projective.
A normal curve over a perfect field is smooth, and the constant-field
condition gives geometric integrality. Conversely, a smooth projective
geometrically integral curve has a separating coordinate over this field.
The Lean statement works directly with the two rings of this normalization.
The general equivalence with the language of schemes is a mathematical
interpretation, with no separate Lean theorem here asserting that equivalence.

* `Points` takes the evaluations of the integral closure of $\mathbb F_2[x]$
  and adds only the evaluations over $x^{-1}=0$ on the reciprocal chart.
  This covers the curve without counting the overlap twice.
* `H1` is the ring on the overlap modulo the sum of the two chart rings.
  Localization of integral closure identifies the overlap with the
  normalization over $\mathbb F_2[x,x^{-1}]$. Since these opens and their
  intersection are affine, the Čech quotient computes $H^1(X,\mathcal O_X)$.
  Its finite dimension is the genus required in `Witness`.
* `HasCurve g n` asks for an injection of $n$ labels into these points.
  Taking a supremum over all such $n$ gives the same ratio as counting
  every point. The extended-real definition includes zero. Its value at
  genus zero does not affect the limit superior.

## Where the fraction comes from

The [finite-layer statement](UnitDistance/Ihara/Higher/Limit.lean) used by
[`Eight.curves`](UnitDistance/Ihara/Eight/Final.lean) is particularly useful
for reading the proof. For every threshold $m$, there are $d\ge m$ and
a witness of genus $g$ with at least $5d$ rational points and

$$d\le g\le 1+\frac{229215}{16382}d.$$

Thus $g$ tends to infinity along these witnesses. The ratio is bounded below
by $5d/(1+229215d/16382)$, which tends to the claimed fraction.

1. The [elliptic seed](UnitDistance/Ihara/Three/Seed.lean) is
   $y^2+y=x^3+x$. All five rational points split. Only one place above
   $x^7+x+1$ can ramify. The [cut](UnitDistance/Ihara/Eight/Data.lean)
   for the upper break is $z=3-19/8191=24554/8191$.
2. The [local estimate](UnitDistance/Ihara/Eight/RowBound.lean) bounds
   the dimension cost of the defining relations in the augmentation
   filtration of a finite group algebra. Dependencies among Taylor
   coefficients delay some rows and eliminate others. The calculation
   uses [22 restricted Lie elements](UnitDistance/Ihara/Eight/Signatures/Data.lean)
   through degree eight. The [certificate checks](UnitDistance/Ihara/Eight/Raw/Memo.lean)
   reduce the relevant identities in Lean's kernel.
3. At $t=22/51$ the [rational calculation](UnitDistance/Ihara/Eight/Prices/Numbers.lean)
   gives $-6391/10^{10}<1-3t+7R<-6390/10^{10}$. Keeping only one letter
   at the terminal step gives a value above $11/10^6$. The extra
   coefficient is therefore decisive for this particular estimate.
4. The [degree-seven criterion](UnitDistance/Ihara/Three/Criterion.lean)
   and [cover construction](UnitDistance/Ihara/Higher/Asymptotic.lean)
   turn the negative sign into unbounded degrees. The
   [normalized chart calculation](UnitDistance/Ihara/Genus/Main.lean)
   gives the upper slope $7(1+z)/2=229215/16382$. The
   [lower genus estimate](UnitDistance/Ihara/Index/Elliptic.lean)
   ensures $d\le g$.

## Comparisons and sources

This is the binary case of [problem 33a](https://github.com/teorth/optimizationproblems/blob/94959b2d7d760d90b6c191120364413267e689b4/constants/33a.md).
[Duursma and Mak](https://arxiv.org/abs/1102.4127) gave a lower bound
of $0.316999\ldots$ using class field towers.
[Ma, Xing and Xing](https://arxiv.org/abs/2610.33649v2) obtained
$0.317779\ldots$ with a filtration criterion.
[Feng](https://github.com/kelvinfkr/tao-33a-certificate-20261208/tree/9b9eb1d7006c5365b257ee3b6842dd5513111a64)
and [Iqbal](https://github.com/abdulrahimiqbal/verified-world-records/tree/00d4e4acac99c86358b61959a5b7b0019b10a453/examples/ihara_33a)
report $1572864/4949243$ and $49152/154187$ respectively.
The latter comparison uses a genus-330 base. Here the base has genus one
and the proof includes the construction, genus estimates and passage to the
limit. None of those numerical results is used as a premise. Priority has
not been established.

The [earlier planar project](https://github.com/spiderduckpig/planar-unit-distances-1048048/tree/8c5d817589d5ce0c64b8577347da6f4b0590650c)
supplies 379 of the 833 supporting modules, including local Taylor
calculations, augmentation powers and valuation theory. The two Ihara
directories supply the function-field construction and estimates for this
bound. The [NOTICE](NOTICE) credits Eric Naslund's development and its
port of Naganori Yamaguchi's work. The [manifest](third-party/yamaguchi/manifest.json)
identifies the selected upstream and ported sources. The
[formalization record](formalization.yaml) gives authorship, methods and
review status. The snapshot is distributed under [Apache 2.0](LICENSE).

## Reproduction

Lean is pinned to `v4.35.0-rc2` and Mathlib to
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. From a clean checkout with elan
installed and sufficient free memory and disk space, run

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build +Challenge +Solution
lake env leanchecker --fresh -v Solution
```

The [Comparator configuration](comparator.json) admits only `propext`,
`Classical.choice` and `Quot.sound`. The placeholder in the Challenge is the
statement to be checked. The Solution has a separate import graph.
The [workflow](.github/workflows/preflight.yml) runs the full Palomar
comparison and an independent clean build with axiom and replay checks.
The large certificate modules form a sequential import chain.
