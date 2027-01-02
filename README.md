# Positive metric entropy for the standard map at small parameters

For the sine standard map on the unit two-torus, normalized Lebesgue area has
**strictly positive metric entropy at every sufficiently small positive kick**.
This follows from
[Junyu Cao’s entropy transfer theorem](SmallParameterStandardMap/Top/R29.lean) and
[OpenAI’s large-parameter theorem](OAI/Dynamics/StandardMap/EntropyEndpoint.lean).
The proof gives an interval of kicks without specifying its numerical endpoint.

[Challenge.lean](Challenge.lean) gives the definitions and four statements using
only Mathlib. [Solution.lean](Solution.lean) proves each statement. The first
proof shows exactly where OpenAI’s theorem enters.

## The map and its entropy

On (ℝ/ℤ)², put y′ = y + k sin(2πx) and fₖ(x, y) = (x + y′, y′),
with both coordinates taken modulo one. With angles of period 2π, the
corresponding kick strength is 2πk.

Write H(k) for the Kolmogorov–Sinai entropy of fₖ with respect to
normalized area. For each finite measurable partition, the Lean definition
takes the infimum over n ≥ 1 of the Shannon entropy of words of length n
divided by n. It then takes the supremum over partitions. Logs are natural.
The values of H belong to the extended nonnegative reals.

## Results

All four declarations are in the `SmallParameterStandardMap` namespace.

| Theorem | Conclusion |
| --- | --- |
| `positive_entropy_near_zero` | There exists δ > 0 such that H(k) > 0 for every 0 < k < δ. |
| `large_kicks_imply_small_kicks` | Positivity for every sufficiently large kick implies this conclusion. |
| `positive_measure_implies_small_kicks` | It suffices to have positivity almost everywhere on a measurable subset of (0, ∞) of positive Lebesgue measure. |
| `entropy_liminf_lower_bound` | A single pair of constants controls the rescaled entropy for every measurable set of positive kicks, as below. |

Let a(k) = √((2πk)³/8) and ω = 2π/3.
There exist constants 0 < D₊ < D₋ such that every measurable E ⊆ (0, ∞) satisfies

```math
\liminf_{k\downarrow 0}
a(k)\exp\left(\frac{\pi^2}{3a(k)}\right)H(k)
\geq
\frac{3\omega^3(D_{+}+D_{-})}{2\pi^2}
\int_E \frac{H(t)}{t^2}\,\mathrm{d}t.
```

When E has positive measure and H is positive almost everywhere on E,
the integral is strictly positive. The lower limit then forces positivity
at **every** sufficiently small positive kick. OpenAI’s theorem supplies
such a set by giving positivity on an entire half-line.

## Reading the proof

* [Statement](SmallParameterStandardMap/Statement.lean) contains the definitions
  used by the proof library. [Main](SmallParameterStandardMap/Top/Main.lean)
  gives the two final deductions.
* [R29](SmallParameterStandardMap/Top/R29.lean) assembles the quantitative
  bound. [LimitingSlice](SmallParameterStandardMap/Top/LimitingSlice.lean)
  proves measurability of H, compares the limiting slices and derives
  the positivity implications.
* [Splitting](SmallParameterStandardMap/Splitting/) supplies the two limiting
  strengths. Using the [exact rational Bernstein certificate](SmallParameterStandardMap/Splitting/BernsteinTables.lean)
  (`product_bound_991`), the [Volterra comparison](SmallParameterStandardMap/Splitting/VolterraComparison.lean)
  proves 0 < D₊ ≤ (991/1000)D₋, which implies the strict ordering D₊ < D₋
  needed for convergence of the mean return exponent (R28) and hence for
  the entropy lower bound (R29).
  [ReturnGeom](SmallParameterStandardMap/ReturnGeom/) constructs
  the return section. [Tower](SmallParameterStandardMap/Tower/R02.lean)
  relates the return dynamics to the entropy of the original map.
* [Convergence](SmallParameterStandardMap/Convergence/R28.lean) proves the
  limiting mean expansion rate using the estimates in
  [Excursions](SmallParameterStandardMap/Excursions/),
  [Rigidity](SmallParameterStandardMap/Rigidity/) and
  [TwoPeak](SmallParameterStandardMap/TwoPeak/).

The labels R28 and R29 identify steps in the proof. The four statements
in the Challenge can be read independently of that numbering.

## Local verification

Use Lean and Mathlib v4.37.1 as pinned by `lean-toolchain` and
`lake-manifest.json`. With Elan installed, run the following in the project
root. The cache command can be skipped when the Mathlib cache is already present.

```sh
lake exe cache get
lake build
python3 scripts/check-results.py
```

The local check uses the default Lean kernel. It checks the four Solution
proofs against a fresh copy of the Challenge statements and reports their axiom
dependencies. The permitted axioms are propositional extensionality
(`propext`), choice (`Classical.choice`) and quotient soundness (`Quot.sound`).
The four deliberate `sorry` placeholders are confined to `Challenge.lean`.
The proof library and Solution contain none.

The project uses targeted Mathlib imports and includes only the part of the
OpenAI development needed here. On machines with limited memory, setting
`LEAN_NUM_THREADS` to a small positive integer can limit build concurrency.

The following checks cover the repository layout and metadata. Palomar
performs its own verification at submission.

```sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## Authorship and provenance

[Junyu Cao](https://github.com/junyucao1024) is the author of the
small-parameter entropy transfer results and maintains this formalization.
Cao reports using OpenAI GPT-6.3 in persistent mode to assist with the
mathematical research and proof development, the Lean formalization,
and the subsequent port for Palomar.

## Related work

I. I. Shevchenko, [*On the maximum Lyapunov exponent of the motion in a
chaotic layer*](https://doi.org/10.1134/1.1787098), *JETP Letters* **79**
(11), 523–528 (2004), uses a related inverse-square weight. In
[equation (10), p. 8 of the 2016 arXiv version](https://arxiv.org/pdf/1605.08623#page=8),
the substitution y = λ/K gives the weight dK/K² in a numerical
estimate of a Lyapunov exponent for a chaotic layer of the separatrix map.
In [R29](SmallParameterStandardMap/Top/R29.lean), the weight dt/t² occurs
in a lower bound for the rescaled metric entropy of the sine standard map.
The Lean proof is independent of Shevchenko’s calculation.

## Sources and licence

The transfer inequality does not assume positivity at large parameters.
For the unconditional corollary, [Solution.lean](Solution.lean) uses
`OAI.StandardMapEntropy.main_entropy` from OpenAI’s
[Positive Metric Entropy for the Standard Map at Large Parameters](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Positive-Metric-Entropy-for-the-Standard-Map-at-Large-Parameters-September-23-2026).
The [KAM modules](SmallParameterStandardMap/KAM/) specialize parts of
[KAM-dev](https://github.com/scottnarmstrong/KAM-dev/tree/b6af80d73f92877f6320683c2a85987b5d765b6b)
by Scott Armstrong and Zohar Komargodski.

See [formalization.yaml](formalization.yaml) for provenance and scope,
[NOTICE](NOTICE) for copyright notices and upstream credits, and
[LICENSE](LICENSE) for the Apache 2.0 licence.

© 2026 Junyu Cao for original contributions to the small-parameter standard map project.
