/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.PolynomialLimits

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace StandardMapEntropy
open scoped Matrix.Norms.Operator
open Filter Metric
open scoped Topology

section
variable {ι : Type*} {l : Filter ι} [filterNonempty : l.NeBot]

omit [l.NeBot] in
lemma coefficients_tendsto_of_values_filter {d : ℕ}
    (x : ι → Fin d → ℝ) (c : ι → Fin d → ℝ) (x₀ y : Fin d → ℝ)
    (hx : Tendsto x l (nhds x₀)) (hi : Function.Injective x₀)
    (hy : Tendsto (fun n => (Matrix.vandermonde (x n)).mulVec (c n)) l (nhds y)) :
    Tendsto c l (nhds ((Matrix.vandermonde x₀)⁻¹.mulVec y)) := by
  let V := fun n => Matrix.vandermonde (x n)
  let A := Matrix.vandermonde x₀
  have hdet : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  have hV : Tendsto V l (nhds A) := (vandermonde_continuous d).continuousAt.tendsto.comp hx
  have hInv : Tendsto (fun n => (V n)⁻¹) l (nhds A⁻¹) := by
    have hh : ContinuousAt Ring.inverse A.det := by
      have he : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
      rw [he]
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv A hh).tendsto.comp hV
  have hdetN : ∀ᶠ n in l, (V n).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hV).eventually_ne hdet
  have hcomp : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) =>
      q.1.mulVec q.2) := continuous_fst.matrix_mulVec continuous_snd
  have hlim := hcomp.continuousAt.tendsto.comp (hInv.prodMk_nhds hy)
  apply hlim.congr'
  filter_upwards [hdetN] with n hn
  dsimp only [V] at hn
  dsimp only [V]
  change (Matrix.vandermonde (x n))⁻¹.mulVec ((Matrix.vandermonde (x n)).mulVec (c n)) = c n
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
    Matrix.one_mulVec]

lemma polynomial_extraction_filter {d : ℕ} (S : ι → Set ℝ) (F : Set ℝ)
    (hF : F.Infinite) (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree < d + 1)
    (g : ℝ → ℝ)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hvalues : ∀ x ∈ F, ∀ y : ι → ℝ, (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l (nhds (g x))) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ x ∈ F, P.eval x = g x := by
  classical
  let z : Fin (d + 1) → ℝ := fun i => (hF.natEmbedding F i.val).val
  have hz : ∀ i, z i ∈ F := fun i => (hF.natEmbedding F i.val).property
  have hi : Function.Injective z := by
    intro i j hij
    exact Fin.ext ((hF.natEmbedding F).injective (Subtype.ext hij))
  choose y hy hyn using fun i => happrox (z i) (hz i)
  let c : ι → Fin (d + 1) → ℝ := fun n i => (p n).coeff i
  have hrec (n : ι) : coefficientPolynomial (c n) = p n :=
    coefficientPolynomial_reconstruct _ (hp n)
  have hyvec : Tendsto (fun n i => y i n) l (nhds z) :=
    tendsto_pi_nhds.mpr hyn
  have hv : Tendsto (fun n => (Matrix.vandermonde (fun i => y i n)).mulVec (c n)) l
      (nhds (fun i => g (z i))) := by
    simp_rw [coefficientPolynomial_vandermonde, hrec]
    exact tendsto_pi_nhds.mpr (fun i => hvalues (z i) (hz i) (y i) (hy i) (hyn i))
  have hc := coefficients_tendsto_of_values_filter (fun n i => y i n) c z (fun i => g (z i)) hyvec hi hv
  let c₀ := (Matrix.vandermonde z)⁻¹.mulVec (fun i => g (z i))
  refine ⟨coefficientPolynomial c₀, coefficientPolynomial_degree c₀, ?_⟩
  intro x hx
  obtain ⟨v, hv, hvlim⟩ := happrox x hx
  have hlim := (continuous_coefficientPolynomial_eval (d + 1)).continuousAt.tendsto.comp
    (hc.prodMk_nhds hvlim)
  have hlim' : Tendsto (fun n => (p n).eval (v n)) l
      (nhds ((coefficientPolynomial c₀).eval x)) := by
    change Tendsto (fun n => (coefficientPolynomial (c n)).eval (v n)) l
      (nhds ((coefficientPolynomial c₀).eval x)) at hlim
    simpa only [hrec] using hlim
  exact tendsto_nhds_unique hlim' (hvalues x hx v hv hvlim)

open Metric

omit [l.NeBot] in
lemma HasStrictDerivAt.moving_quotient_limit_filter {f : ℝ → ℝ} {x df d : ℝ}
    (hf : HasStrictDerivAt f df x) (u v ε : ι → ℝ)
    (hu : Tendsto u l (nhds x)) (hv : Tendsto v l (nhds x))
    (hε : ∀ᶠ n in l, ε n ≠ 0)
    (hd : Tendsto (fun n => (u n - v n) / ε n) l (nhds d)) :
    Tendsto (fun n => (f (u n) - f (v n)) / ε n) l (nhds (df * d)) := by
  have hsmall := hf.hasStrictFDerivAt.isLittleO.comp_tendsto (hu.prodMk_nhds hv)
  have hlarge : (fun n => u n - v n) =O[l] ε :=
    Asymptotics.isBigO_of_div_tendsto_nhds
      (hε.mono (fun n hn he => (hn he).elim)) d hd
  have hh := (hsmall.trans_isBigO hlarge).tendsto_div_nhds_zero
  have he : Tendsto (fun n => (f (u n) - f (v n) - df * (u n - v n)) / ε n)
      l (nhds 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm] using hh
  have hs := he.add (hd.const_mul df)
  simp only [zero_add] at hs
  convert! hs using 1
  funext n
  ring

omit [l.NeBot] in
lemma tendsto_product_difference_quotient_filter (a b c d ε : ι → ℝ) (x y A B : ℝ)
    (_ha : Tendsto a l (nhds x)) (hc : Tendsto c l (nhds y))
    (hA : Tendsto (fun n => (a n - b n) / ε n) l (nhds A))
    (hB : Tendsto (fun n => (c n - d n) / ε n) l (nhds B))
    (hb : Tendsto b l (nhds x)) :
    Tendsto (fun n => (a n * c n - b n * d n) / ε n) l (nhds (A * y + x * B)) := by
  have hh := (hA.mul hc).add (hb.mul hB)
  convert! hh using 1
  funext n
  ring

omit filterNonempty in
lemma opposite_reciprocal_limit_filter [l.NeBot] (x₁ x₂ y₁ y₂ δ₁ δ₂ ε : ι → ℝ)
    (z b p dp β : ℝ) (hb : b ≠ 0) (hc : Real.cos (2 * Real.pi * z) ≠ 0)
    (hx₁ : Tendsto x₁ l (nhds z)) (hx₂ : Tendsto x₂ l (nhds z))
    (hy₁ : Tendsto y₁ l (nhds b)) (hy₂ : Tendsto y₂ l (nhds b))
    (hδ₁ : Tendsto δ₁ l (nhds 0)) (hδ₂ : Tendsto δ₂ l (nhds 0))
    (hε : ∀ᶠ n in l, ε n ≠ 0)
    (hp : Tendsto (fun n => (x₂ n - x₁ n) / ε n) l (nhds p))
    (hdp : Tendsto (fun n => (y₂ n - y₁ n) / ε n) l (nhds dp))
    (hs₁ : Tendsto (fun n => δ₁ n / ε n) l (nhds (2 * β)))
    (hs₂ : Tendsto (fun n => δ₂ n / ε n) l (nhds (2 * β))) :
    Tendsto (fun n =>
      (1 / (y₁ n ^ 2 * (Real.cos (2 * Real.pi * x₁ n) + δ₁ n)) +
       1 / (y₂ n ^ 2 * (-Real.cos (2 * Real.pi * x₂ n) + δ₂ n))) / ε n)
      l (nhds ((2 / b * dp * Real.cos (2 * Real.pi * z) -
        2 * Real.pi * p * Real.sin (2 * Real.pi * z) - 4 * β) /
        (b ^ 2 * Real.cos (2 * Real.pi * z) ^ 2))) := by
  let c := Real.cos (2 * Real.pi * z)
  let s := Real.sin (2 * Real.pi * z)
  have hcos : HasStrictDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * x))
      (-2 * Real.pi * s) z := by
    convert! ((hasStrictDerivAt_id z).const_mul (2 * Real.pi)).cos using 1
    dsimp [s]
    ring
  have hcd := HasStrictDerivAt.moving_quotient_limit_filter hcos x₂ x₁ ε hx₂ hx₁ hε hp
  have hc₁ : Tendsto (fun n => Real.cos (2 * Real.pi * x₁ n)) l (nhds c) :=
    Real.continuous_cos.continuousAt.tendsto.comp (hx₁.const_mul (2 * Real.pi))
  have hc₂ : Tendsto (fun n => Real.cos (2 * Real.pi * x₂ n)) l (nhds c) :=
    Real.continuous_cos.continuousAt.tendsto.comp (hx₂.const_mul (2 * Real.pi))
  have hyd : Tendsto (fun n => (y₂ n ^ 2 - y₁ n ^ 2) / ε n) l (nhds (2 * b * dp)) := by
    have hh := (hy₂.add hy₁).mul hdp
    convert! hh using 1
    · funext n; ring
    · ring_nf
  have hprod := tendsto_product_difference_quotient_filter
    (fun n => y₂ n ^ 2) (fun n => y₁ n ^ 2)
    (fun n => Real.cos (2 * Real.pi * x₂ n)) (fun n => Real.cos (2 * Real.pi * x₁ n)) ε
    (b ^ 2) c (2 * b * dp) ((-2 * Real.pi * s) * p)
    (hy₂.pow 2) hc₂ hyd hcd (hy₁.pow 2)
  have hnum : Tendsto (fun n =>
      (y₂ n ^ 2 * (-Real.cos (2 * Real.pi * x₂ n) + δ₂ n) +
       y₁ n ^ 2 * (Real.cos (2 * Real.pi * x₁ n) + δ₁ n)) / ε n) l
      (nhds (-(2 * b * dp * c + b ^ 2 * ((-2 * Real.pi * s) * p)) +
        b ^ 2 * (2 * β) + b ^ 2 * (2 * β))) := by
    have hh := (hprod.neg.add ((hy₂.pow 2).mul hs₂)).add ((hy₁.pow 2).mul hs₁)
    convert! hh using 1
    funext n
    ring
  let a := fun n => y₁ n ^ 2 * (Real.cos (2 * Real.pi * x₁ n) + δ₁ n)
  let d := fun n => y₂ n ^ 2 * (-Real.cos (2 * Real.pi * x₂ n) + δ₂ n)
  have halim : Tendsto a l (nhds (b ^ 2 * c)) := by
    simpa only [add_zero] using (hy₁.pow 2).mul (hc₁.add hδ₁)
  have hdlim : Tendsto d l (nhds (b ^ 2 * -c)) := by
    simpa only [add_zero] using (hy₂.pow 2).mul (hc₂.neg.add hδ₂)
  have haN : b ^ 2 * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) hc
  have hdN : b ^ 2 * -c ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (neg_ne_zero.mpr hc)
  have hlim := hnum.div (halim.mul hdlim) (mul_ne_zero haN hdN)
  have hre : ∀ᶠ n in l, a n ≠ 0 ∧ d n ≠ 0 :=
    (halim.eventually_ne haN).and (hdlim.eventually_ne hdN)
  have heq : (fun n =>
      (1 / a n + 1 / d n) / ε n) =ᶠ[l]
      (fun n => ((d n + a n) / ε n) / (a n * d n)) := by
    filter_upwards [hre] with n hn
    field_simp [hn.1, hn.2]
  have hfinal := hlim.congr' heq.symm
  convert! hfinal using 1
  dsimp [c, s]
  field_simp [hb, hc]
  ring_nf

omit [l.NeBot] in
lemma tendsto_quartic_remainder_ratio_filter (f : ι → ℝ → ℝ) (a e x : ι → ℝ) (x₀ : ℝ)
    (hf : ∀ n, AnalyticOnNhd ℝ (f n) (Icc (-1) 1))
    (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e l (nhds 0))
    (ha : ∀ᶠ n in l, a n ≠ 0) (hx : ∀ n, |x n| ≤ 1)
    (hx0 : Tendsto x l (nhds x₀))
    (hd : ∀ n, ∀ y ∈ Icc (-1) 1,
      |iteratedDeriv 4 (f n) y - 24 * a n| ≤ |a n| * e n) :
    Tendsto (fun n => (f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n)) / a n)
      l (nhds (x₀ ^ 4)) := by
  have hb : ∀ᶠ n in l,
      |(f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n)) / a n - x n ^ 4| ≤ e n / 24 := by
    filter_upwards [ha] with n hn
    have hh := analytic_quartic_remainder_bound (hf n) (mul_nonneg (abs_nonneg _) (he n)) (hd n) (hx n)
    have hh' : |f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n) - a n * x n ^ 4| ≤
        |a n| * (e n / 24) := by
      have hp : |x n| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hx n)
      exact hh.trans (by nlinarith [mul_nonneg (abs_nonneg (a n)) (he n)])
    rw [show (f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n)) / a n - x n ^ 4 =
      (f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n) - a n * x n ^ 4) / a n by field_simp]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hn)]
    nlinarith only [hh']
  have hz : Tendsto (fun n =>
      (f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n)) / a n - x n ^ 4)
      l (nhds 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => e n / 24) l (nhds 0) by
      simpa only [zero_div] using he0.div_const 24)
    simpa only [Real.norm_eq_abs] using hb
  have hs := hz.add (hx0.pow 4)
  simpa only [sub_add_cancel, zero_add] using hs

omit [l.NeBot] in
lemma tendsto_reciprocal_fourth_normalized_filter (r S S₀ S₁ S₁₀ S₂ S₃ S₄ : ι → ℝ)
    (hn : ∀ᶠ n in l, r n ≠ 0 ∧ S n ≠ 0 ∧ S₀ n ≠ 0 ∧ S₁₀ n ≠ 0)
    (hS : Tendsto (fun n => S n / S₀ n) l (nhds 1))
    (h₁ : Tendsto (fun n => S₁ n / S₁₀ n) l (nhds 1))
    (h₂ : Tendsto (fun n => S₀ n * S₂ n / S₁₀ n ^ 2) l (nhds 0))
    (h₃ : Tendsto (fun n => S₀ n ^ 2 * S₃ n / S₁₀ n ^ 3) l (nhds 0))
    (h₄ : Tendsto (fun n => S₀ n ^ 3 * S₄ n / S₁₀ n ^ 4) l (nhds 0)) :
    Tendsto (fun n => ((1 / r n ^ 2) * (24 * S₁ n ^ 4 / S n ^ 5 -
      36 * S₁ n ^ 2 * S₂ n / S n ^ 4 + (6 * S₂ n ^ 2 + 8 * S₁ n * S₃ n) / S n ^ 3 -
      S₄ n / S n ^ 2)) / (S₁₀ n ^ 4 / (r n ^ 2 * S₀ n ^ 5))) l (nhds 24) := by
  have hh := (((h₁.pow 4).const_mul 24).div (hS.pow 5) (by norm_num)).sub
    ((((h₁.pow 2).const_mul 36).mul h₂).div (hS.pow 4) (by norm_num))
  have hh' := (hh.add ((((h₂.pow 2).const_mul 6).add ((h₁.const_mul 8).mul h₃)).div
    (hS.pow 3) (by norm_num))).sub (h₄.div (hS.pow 2) (by norm_num))
  norm_num only [one_pow, mul_one, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_add, add_zero, zero_div, div_one, sub_zero] at hh'
  apply hh'.congr'
  filter_upwards [hn] with n hh
  exact (reciprocal_fourth_normalized _ _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).symm

lemma polynomial_extraction_analytic_ratio_filter {d : ℕ}
    (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F) (hm : volume F ≠ 0)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree < d + 1)
    (num den : ℝ → ℝ) (hn : AnalyticOnNhd ℝ num univ)
    (hd : AnalyticOnNhd ℝ den univ) (hdn : ∃ x, den x ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hvalues : ∀ x ∈ F, den x ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l (nhds (num x / den x))) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ x : ℝ, P.eval x * den x = num x := by
  let G : Set ℝ := {x ∈ F | den x ≠ 0}
  have hz := analytic_zeros_finite hd hdn hF
  have hG : volume G ≠ 0 := by
    intro hzero
    apply hm
    apply measure_mono_null (t := G ∪ {x ∈ F | den x = 0}) _
      (measure_union_null hzero (hz.measure_zero volume))
    intro x hx
    by_cases h : den x = 0
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl ⟨hx, h⟩
  have hi : G.Infinite := by
    intro hh
    exact hG (hh.measure_zero volume)
  obtain ⟨P, hP, he⟩ := polynomial_extraction_filter S G hi p hp (fun x => num x / den x)
    (fun x hx => happrox x hx.1)
    (fun x hx y hy hyr => hvalues x hx.1 hx.2 y hy hyr)
  refine ⟨P, hP, ?_⟩
  have hid := analytic_eq_of_positive_measure
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P).mul hd) hn hF
    (show G ⊆ F from fun _ hx => hx.1) hG (fun x hx => by
      rw [he x hx, div_mul_cancel₀ _ hx.2])
  exact fun x => congrFun hid x

omit [l.NeBot] in
lemma successful_polynomial_values_tendsto_filter (S : ι → Set ℝ)
    (p : ι → Polynomial ℝ) (f : ι → ℝ → ℝ) (e : ι → ℝ)
    (he : Tendsto e l (nhds 0))
    (hb : ∀ᶠ n in l, ∀ x ∈ S n, |(p n).eval x - f n x| ≤ e n)
    (x : ι → ℝ) (hx : ∀ n, x n ∈ S n) {z : ℝ}
    (hf : Tendsto (fun n => f n (x n)) l (nhds z)) :
    Tendsto (fun n => (p n).eval (x n)) l (nhds z) := by
  have hh : Tendsto (fun n => (p n).eval (x n) - f n (x n)) l (nhds 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [hb] with n hn
    simpa only [Real.norm_eq_abs] using hn (x n) (hx n)
  simpa only [zero_add, sub_add_cancel] using hh.add hf

lemma secant_quartic_limit_null_filter (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (z b a : ℝ) (hb : b ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hvalues : ∀ x ∈ F, Real.cos (2 * Real.pi * (z + b * x)) ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l
        (nhds (1 / Real.cos (2 * Real.pi * (z + b * x)) + a * x ^ 4))) :
    volume F = 0 := by
  by_contra hm
  let c := fun x => Real.cos (2 * Real.pi * (z + b * x))
  have hc := analytic_affine_cosine z b
  have hn : AnalyticOnNhd ℝ (fun x => 1 + a * x ^ 4 * c x) univ :=
    analyticOnNhd_const.add ((analyticOnNhd_const.mul (analyticOnNhd_id.pow 4)).mul hc)
  have hcn : ∃ x, c x ≠ 0 := by
    refine ⟨-z / b, ?_⟩
    have h : z + b * (-z / b) = 0 := by field_simp; ring
    simp [c, h]
  obtain ⟨P, _, hid⟩ := polynomial_extraction_analytic_ratio_filter S F hF hm p
    (fun n => Nat.lt_succ_of_le (hp n)) (fun x => 1 + a * x ^ 4 * c x) c hn hc hcn
    happrox (fun x hx hcx y hy hyr => by
      have hh := hvalues x hx hcx y hy hyr
      have hr : (1 + a * x ^ 4 * c x) / c x = 1 / c x + a * x ^ 4 := by
        field_simp
      rw [hr]
      exact hh)
  have ht := hid ((1 / 4 - z) / b)
  have hz : c ((1 / 4 - z) / b) = 0 := by
    have h : 2 * Real.pi * (z + b * ((1 / 4 - z) / b)) = Real.pi / 2 := by
      field_simp; ring
    dsimp [c]
    rw [h, Real.cos_pi_div_two]
  rw [hz, mul_zero, mul_zero, add_zero] at ht
  norm_num at ht

lemma affine_reciprocal_limit_null_filter (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (a b : ℝ) (hb : b ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hvalues : ∀ x ∈ F, a + b * x ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l (nhds (1 / (a + b * x)))) :
    volume F = 0 := by
  by_contra hm
  have hdn : ∃ x, a + b * x ≠ 0 := by
    refine ⟨(1 - a) / b, ?_⟩
    have he : a + b * ((1 - a) / b) = 1 := by field_simp; ring
    rw [he]
    norm_num
  obtain ⟨P, _, hid⟩ := polynomial_extraction_analytic_ratio_filter S F hF hm p
    (fun n => Nat.lt_succ_of_le (hp n)) (fun _ => 1) (fun x => a + b * x)
    analyticOnNhd_const (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id))
    hdn happrox hvalues
  exact polynomial_reciprocal_affine_obstruction P a b hb hid

lemma quartic_limit_null_filter (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hvalues : ∀ x ∈ F, ∀ y : ι → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l (nhds (x ^ 4))) :
    volume F = 0 := by
  by_contra hm
  have hi : F.Infinite := fun hh => hm (hh.measure_zero volume)
  obtain ⟨P, hP, he⟩ := polynomial_extraction_filter S F hi p
    (fun n => Nat.lt_succ_of_le (hp n)) (fun x => x ^ 4) happrox hvalues
  have hsub : F ⊆ {x ∈ F | P.eval x = x ^ 4} := fun x hx => ⟨hx, he x hx⟩
  exact hm (measure_mono_null hsub (polynomial_quartic_equality_null P hP hF))

end

lemma analyticAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (p : ℕ) :
    AnalyticAt ℝ (iteratedDeriv p f) x := by
  induction p with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ p ih => simpa only [iteratedDeriv_succ] using ih.deriv

lemma analytic_derivative_variation {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1) 1)) (p : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ Icc (-1) 1, |iteratedDeriv (p + 1) f y| ≤ C)
    {x : ℝ} (hx : |x| ≤ 1) :
    |iteratedDeriv p f x - iteratedDeriv p f 0| ≤ C := by
  have hh := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := iteratedDeriv p f)
    (fun y hy => (analyticAt_iteratedDeriv (hf y hy) p).differentiableAt)
    (fun y hy => by simpa only [Real.norm_eq_abs, ← iteratedDeriv_succ] using hb y hy)
    (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (abs_le.mp hx)
  simp only [Real.norm_eq_abs, sub_zero] at hh
  exact hh.trans (mul_le_of_le_one_right hC hx)

lemma analytic_cubic_lagrange {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1) 1)) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ y ∈ Icc (-1 : ℝ) 1,
      f x - (taylorPolynomialAtZero f 3).eval x = iteratedDeriv 4 f y * x ^ 4 / 24 := by
  by_cases hz : x = 0
  · subst x
    exact ⟨0, by norm_num, by simp [taylorPolynomialAtZero_eval_zero]⟩
  have hs : uIcc (0 : ℝ) x ⊆ Icc (-1) 1 := by
    rw [uIcc]
    exact Icc_subset_Icc (le_min (by norm_num) (abs_le.mp hx).1)
      (max_le (by norm_num) (abs_le.mp hx).2)
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    (Ne.symm hz) (hf.mono hs).contDiffOn_of_completeSpace
  refine ⟨y, hs ⟨hy.1.le, hy.2.le⟩, ?_⟩
  have hp := taylorPolynomialAtZero_eval_eq f 3 (uniqueDiffOn_uIcc (Ne.symm hz))
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 x) (hf 0 (by norm_num)) x
  rw [hp, he]
  norm_num

lemma tendsto_cubic_remainder_of_fourth {ι : Type*} {l : Filter ι}
    (f : ι → ℝ → ℝ) (a x : ι → ℝ) (A x₀ : ℝ)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℝ (f n) (Icc (-1) 1))
    (hx : ∀ n, |x n| ≤ 1) (hx0 : Tendsto x l (nhds x₀))
    (hd : ∀ y : ι → ℝ, (∀ n, |y n| ≤ 1) →
      Tendsto (fun n => iteratedDeriv 4 (f n) (y n) / a n) l (nhds A)) :
    Tendsto (fun n => (f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n)) / a n)
      l (nhds (A * x₀ ^ 4 / 24)) := by
  classical
  have he : ∀ n, AnalyticOnNhd ℝ (f n) (Icc (-1) 1) →
      ∃ y ∈ Icc (-1 : ℝ) 1,
        f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n) =
          iteratedDeriv 4 (f n) y * x n ^ 4 / 24 :=
    fun n hn => analytic_cubic_lagrange hn (hx n)
  let y := fun n => if hn : AnalyticOnNhd ℝ (f n) (Icc (-1) 1) then (he n hn).choose else 0
  have hy : ∀ n, |y n| ≤ 1 := by
    intro n
    dsimp [y]
    split_ifs with hn
    · exact abs_le.mpr (he n hn).choose_spec.1
    · norm_num
  have hl := ((hd y hy).mul (hx0.pow 4)).div_const 24
  apply hl.congr'
  filter_upwards [hf] with n hn
  have hh := (he n hn).choose_spec.2
  have hy' : y n = (he n hn).choose := dite_eq_left hn
  calc
    iteratedDeriv 4 (f n) (y n) / a n * x n ^ 4 / 24 =
        (iteratedDeriv 4 (f n) (y n) * x n ^ 4 / 24) / a n := by ring
    _ = (f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n)) / a n := by
      exact congrArg (fun z => z / a n) (by simpa only [hy'] using hh.symm)

lemma analytic_iteratedDeriv_inverse {f : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ f x) (hx : f x ≠ 0) (p : ℕ) (hp : p ≤ 4) :
    iteratedDeriv p (fun y => (f y)⁻¹) x =
      scalarReciprocalJet p (fun i => iteratedDeriv i f x) := by
  let s : Set ℝ := {y | AnalyticAt ℝ f y ∧ f y ≠ 0}
  have hs : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [hy.1.eventually_analyticAt, hy.1.continuousAt.eventually_ne hy.2] with z hz hn
    exact ⟨hz, hn⟩
  have hh := iteratedDeriv_of_jets s hs
    (fun i y => scalarReciprocalJet i (fun j => iteratedDeriv j f y)) 4
    (fun i hi y hy => hasDerivAt_scalarReciprocalJet
      (fun a ha => by
        have hd := ((analyticAt_iteratedDeriv hy.1 a).differentiableAt).hasDerivAt
        simpa only [iteratedDeriv_succ] using hd)
      (by simpa only [iteratedDeriv_zero] using hy.2) i hi) p hp x ⟨hf, hx⟩
  simpa only [scalarReciprocalJet, iteratedDeriv_zero] using hh

lemma analytic_reciprocal_fourth {f : ℝ → ℝ} {x r : ℝ}
    (hf : AnalyticAt ℝ f x) (hx : f x ≠ 0) :
    iteratedDeriv 4 (fun y => 1 / (r ^ 2 * f y)) x =
      (1 / r ^ 2) * (24 * (deriv f x) ^ 4 / (f x) ^ 5 -
        36 * (deriv f x) ^ 2 * iteratedDeriv 2 f x / (f x) ^ 4 +
        (6 * (iteratedDeriv 2 f x) ^ 2 + 8 * deriv f x * iteratedDeriv 3 f x) / (f x) ^ 3 -
        iteratedDeriv 4 f x / (f x) ^ 2) := by
  have he : (fun y => 1 / (r ^ 2 * f y)) = (fun y => (1 / r ^ 2) * (f y)⁻¹) := by
    funext y
    simp [div_eq_mul_inv, mul_comm]
  rw [he, iteratedDeriv_const_mul_field, analytic_iteratedDeriv_inverse hf hx 4 (by omega)]
  simp only [scalarReciprocalJet, inverseJet₄, iteratedDeriv_zero, iteratedDeriv_one,
    div_eq_mul_inv]
  ring

lemma ultrafilter_bounded_limit {ι : Type*} (U : Ultrafilter ι) (f : ι → ℝ)
    {a b : ℝ} (hf : ∀ᶠ n in (U : Filter ι), f n ∈ Icc a b) :
    ∃ x ∈ Icc a b, Tendsto f U (nhds x) := by
  obtain ⟨x, hx, hlim⟩ := (isCompact_Icc : IsCompact (Icc a b)).ultrafilter_le_nhds'
    (U.map f) hf
  exact ⟨x, hx, hlim⟩

section
variable {ι : Type*} {l : Filter ι} [l.NeBot]
lemma polynomial_extraction_analytic_ratio_avoiding {d : ℕ}
    (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F) (hm : volume F ≠ 0)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree < d + 1)
    (num den avoid : ℝ → ℝ) (hn : AnalyticOnNhd ℝ num univ)
    (hd : AnalyticOnNhd ℝ den univ) (ha : AnalyticOnNhd ℝ avoid univ)
    (hdn : ∃ x, den x ≠ 0) (han : ∃ x, avoid x ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hvalues : ∀ x ∈ F, den x ≠ 0 → avoid x ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l (nhds (num x / den x))) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ x : ℝ, P.eval x * den x = num x := by
  have hz := analytic_zeros_finite hd hdn hF
  have hw := analytic_zeros_finite ha han hF
  have hpos : volume {x ∈ F | den x ≠ 0 ∧ avoid x ≠ 0} ≠ 0 := by
    intro he
    apply hm
    apply measure_mono_null (t := {x ∈ F | den x ≠ 0 ∧ avoid x ≠ 0} ∪
      ({x ∈ F | den x = 0} ∪ {x ∈ F | avoid x = 0})) _
      (measure_union_null he (measure_union_null (hz.measure_zero volume) (hw.measure_zero volume)))
    intro x hx
    by_cases hd0 : den x = 0
    · exact Or.inr (Or.inl ⟨hx, hd0⟩)
    by_cases ha0 : avoid x = 0
    · exact Or.inr (Or.inr ⟨hx, ha0⟩)
    exact Or.inl ⟨hx, hd0, ha0⟩
  have hprod : ∃ x, den x * avoid x ≠ 0 := by
    obtain ⟨x, hx, hd0, ha0⟩ := nonempty_of_measure_ne_zero hpos
    exact ⟨x, mul_ne_zero hd0 ha0⟩
  obtain ⟨P, hP, hid⟩ := polynomial_extraction_analytic_ratio_filter S F hF hm p hp
    (fun x => num x * avoid x) (fun x => den x * avoid x) (hn.mul ha) (hd.mul ha)
    hprod happrox (fun x hx hh y hy hyr => by
      obtain ⟨hdx, hax⟩ := mul_ne_zero_iff.mp hh
      simpa only [mul_div_mul_right _ _ hax] using hvalues x hx hdx hax y hy hyr)
  refine ⟨P, hP, ?_⟩
  have he := analytic_eq_of_positive_measure
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P).mul hd) hn hF
    (show {x ∈ F | den x ≠ 0 ∧ avoid x ≠ 0} ⊆ F from fun _ hx => hx.1)
    hpos (fun x hx => by
      have hh := hid x
      rw [← mul_assoc] at hh
      exact mul_right_cancel₀ hx.2.2 hh)
  exact fun x => congrFun he x

lemma affine_reciprocal_limit_null_avoiding (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (a b : ℝ) (hb : b ≠ 0) (avoid : ℝ → ℝ)
    (ha : AnalyticOnNhd ℝ avoid univ) (han : ∃ x, avoid x ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hvalues : ∀ x ∈ F, a + b * x ≠ 0 → avoid x ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l (nhds (1 / (a + b * x)))) :
    volume F = 0 := by
  by_contra hm
  have hdn : ∃ x, a + b * x ≠ 0 := by
    refine ⟨(1 - a) / b, ?_⟩
    have he : a + b * ((1 - a) / b) = 1 := by field_simp; ring
    rw [he]
    norm_num
  obtain ⟨P, _, hid⟩ := polynomial_extraction_analytic_ratio_avoiding S F hF hm p
    (fun n => Nat.lt_succ_of_le (hp n)) (fun _ => 1) (fun x => a + b * x)
    avoid analyticOnNhd_const (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id))
    ha hdn han happrox hvalues
  exact polynomial_reciprocal_affine_obstruction P a b hb hid

lemma quartic_limit_null_avoiding (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (avoid : ℝ → ℝ) (ha : AnalyticOnNhd ℝ avoid univ) (han : ∃ x, avoid x ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hvalues : ∀ x ∈ F, avoid x ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l (nhds (x ^ 4))) :
    volume F = 0 := by
  by_contra hm
  obtain ⟨P, hP, hid⟩ := polynomial_extraction_analytic_ratio_avoiding S F hF hm p
    (fun n => Nat.lt_succ_of_le (hp n)) (fun x => x ^ 4) (fun _ => 1)
    avoid (analyticOnNhd_id.pow 4) analyticOnNhd_const ha ⟨0, by norm_num⟩ han happrox
    (fun x hx _ hh y hy hyr => by simpa only [div_one] using hvalues x hx hh y hy hyr)
  apply polynomial_quartic_obstruction P hP
  exact fun x => by simpa only [mul_one] using hid x
end

lemma ultrafilter_scaled_limit {ι : Type*} (U : Ultrafilter ι) (f r : ι → ℝ)
    (p : ℕ) (C : ℝ) (hr : ∀ᶠ n in (U : Filter ι), 0 < r n)
    (hb : ∀ᶠ n in (U : Filter ι), |f n| ≤ C * r n ^ p) :
    ∃ a ∈ Icc (-C) C, Tendsto (fun n => f n / r n ^ p) U (nhds a) := by
  apply ultrafilter_bounded_limit U
  filter_upwards [hr, hb] with n hn hb
  apply abs_le.mp
  rw [abs_div, abs_of_pos (pow_pos hn _), div_le_iff₀ (pow_pos hn _)]
  exact hb

lemma ultrafilter_real_alternative {ι : Type*} (U : Ultrafilter ι) (f : ι → ℝ) :
    (∃ a : ℝ, Tendsto f U (nhds a)) ∨
      (Tendsto (fun n => 1 / f n) U (nhds 0) ∧ ∀ᶠ n in (U : Filter ι), f n ≠ 0) := by
  by_cases hb : ∃ C : ℝ, ∀ᶠ n in (U : Filter ι), |f n| ≤ C
  · obtain ⟨C, hC⟩ := hb
    obtain ⟨a, _, ha⟩ := ultrafilter_bounded_limit U f (hC.mono fun _ hh => abs_le.mp hh)
    exact Or.inl ⟨a, ha⟩
  right
  have hh : ∀ C : ℝ, ∀ᶠ n in (U : Filter ι), C < |f n| := by
    intro C
    have hn : ¬∀ᶠ n in (U : Filter ι), |f n| ≤ C := fun h => hb ⟨C, h⟩
    simpa only [not_le] using (U.eventually_not.mpr hn)
  refine ⟨?_, (hh 0).mono fun n hn => abs_pos.mp hn⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hh (1 / ε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_one]
  have hp : 0 < |f n| := lt_trans (one_div_pos.mpr hε) hn
  exact (div_lt_iff₀ hp).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn)

lemma reciprocal_fourth_scaled_identity (r S a b c d : ℝ) (hr : r ≠ 0) :
    (1 / r ^ 2) * (24 * a ^ 4 / S ^ 5 - 36 * a ^ 2 * b / S ^ 4 +
      (6 * b ^ 2 + 8 * a * c) / S ^ 3 - d / S ^ 2) =
    r ^ 2 * (24 * (a / r) ^ 4 / S ^ 5 -
      36 * (a / r) ^ 2 * (b / r ^ 2) / S ^ 4 +
      (6 * (b / r ^ 2) ^ 2 + 8 * (a / r) * (c / r ^ 3)) / S ^ 3 -
      (d / r ^ 4) / S ^ 2) := by
  by_cases hs : S = 0
  · simp [hs]
  field_simp

lemma slow_reciprocal_fourth_vanishes {ι : Type*} (U : Ultrafilter ι)
    (S : ι → ℝ → ℝ) (r y : ι → ℝ) (C s : ℝ)
    (hr : ∀ᶠ n in (U : Filter ι), 0 < r n)
    (hr0 : Tendsto r U (nhds 0)) (hs : s ≠ 0)
    (hy : ∀ n, |y n| ≤ 1)
    (hf : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (S n) (Icc (-1) 1))
    (hb : ∀ᶠ n in (U : Filter ι), ∀ p ∈ Icc 1 4, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv p (S n) x| ≤ C * r n ^ p)
    (hS : Tendsto (fun n => S n (y n)) U (nhds s)) :
    Tendsto (fun n => iteratedDeriv 4 (fun x => 1 / (r n ^ 2 * S n x)) (y n))
      U (nhds 0) := by
  have hd : ∀ p ∈ Icc 1 4, ∃ a ∈ Icc (-C) C,
      Tendsto (fun n => iteratedDeriv p (S n) (y n) / r n ^ p) U (nhds a) := by
    intro p hp
    apply ultrafilter_scaled_limit U _ r p C hr
    filter_upwards [hb] with n hn
    exact hn p hp (y n) (abs_le.mp (hy n))
  obtain ⟨a, _, ha⟩ := hd 1 (by norm_num)
  obtain ⟨b, _, hb⟩ := hd 2 (by norm_num)
  obtain ⟨c, _, hc⟩ := hd 3 (by norm_num)
  obtain ⟨d, _, hd⟩ := hd 4 (by norm_num)
  simp only [iteratedDeriv_one, pow_one] at ha
  have hlim := (hr0.pow 2).mul
    (((((ha.pow 4).const_mul 24).div (hS.pow 5) (pow_ne_zero _ hs)).sub
      ((((ha.pow 2).const_mul 36).mul hb).div (hS.pow 4) (pow_ne_zero _ hs))).add
        ((((hb.pow 2).const_mul 6).add ((ha.const_mul 8).mul hc)).div (hS.pow 3)
          (pow_ne_zero _ hs)) |>.sub (hd.div (hS.pow 2) (pow_ne_zero _ hs)))
  convert! hlim.congr' ?_ using 1
  · norm_num
  · filter_upwards [hf, hr, hS.eventually_ne hs] with n hf hr hs
    rw [analytic_reciprocal_fourth (hf _ (abs_le.mp (hy n))) hs]
    exact (reciprocal_fourth_scaled_identity _ _ _ _ _ _ hr.ne').symm

section
variable {ι : Type*} (U : Ultrafilter ι) (S : ι → ℝ → ℝ) (r : ι → ℝ) (C : ℝ)

lemma slow_no_zeros (hC : 0 ≤ C)
    (hr : ∀ᶠ n in (U : Filter ι), 0 < r n)
    (hf : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (S n) (Icc (-1) 1))
    (hb : ∀ᶠ n in (U : Filter ι), ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv 1 (S n) x| ≤ C * r n)
    (hS : ∀ᶠ n in (U : Filter ι), S n 0 ≠ 0)
    (hw : Tendsto (fun n => r n / |S n 0|) U (nhds 0)) :
    ∀ᶠ n in (U : Filter ι), ∀ x ∈ Icc (-1 : ℝ) 1, S n x ≠ 0 := by
  have hl := hw.const_mul C
  rw [mul_zero] at hl
  filter_upwards [hf, hb, hr, hS, hl.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hf hb hr hS hh
  have hsmall : C * r n < |S n 0| := by
    rw [← mul_div_assoc, div_lt_iff₀ (abs_pos.mpr hS)] at hh
    simpa only [one_mul] using hh
  intro x hx hn
  have hv := analytic_derivative_variation hf 0 (mul_nonneg hC hr.le) hb (abs_le.mpr hx)
  simp only [iteratedDeriv_zero, hn, zero_sub, abs_neg] at hv
  exact (not_lt_of_ge hv) hsmall

lemma slow_relative_value (hC : 0 ≤ C) (y : ι → ℝ) (hy : ∀ n, |y n| ≤ 1)
    (hr : ∀ᶠ n in (U : Filter ι), 0 < r n)
    (hf : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (S n) (Icc (-1) 1))
    (hb : ∀ᶠ n in (U : Filter ι), ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv 1 (S n) x| ≤ C * r n)
    (hS : ∀ᶠ n in (U : Filter ι), S n 0 ≠ 0)
    (hw : Tendsto (fun n => r n / |S n 0|) U (nhds 0)) :
    Tendsto (fun n => S n (y n) / S n 0) U (nhds 1) := by
  have hv : ∀ᶠ n in (U : Filter ι), |S n (y n) - S n 0| ≤ C * r n ^ 1 := by
    filter_upwards [hf, hb, hr] with n hf hb hr
    simpa only [iteratedDeriv_zero, pow_one] using
      analytic_derivative_variation hf 0 (mul_nonneg hC hr.le) hb (hy n)
  obtain ⟨a, _, ha⟩ := ultrafilter_scaled_limit U _ r 1 C hr hv
  simp only [pow_one] at ha
  have hw' : Tendsto (fun n => r n / S n 0) U (nhds 0) := by
    apply squeeze_zero_norm' _ hw
    filter_upwards [hr] with n hr
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos hr, le_refl]
  have hlim := (ha.mul hw').add_const 1
  simp only [mul_zero, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [hr, hS] with n hr hs
  field_simp
  ring

lemma slow_relative_fourth (hC : 0 ≤ C) (y : ι → ℝ) (hy : ∀ n, |y n| ≤ 1)
    (hr : ∀ᶠ n in (U : Filter ι), 0 < r n)
    (hr0 : Tendsto r U (nhds 0))
    (hf : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (S n) (Icc (-1) 1))
    (hb : ∀ᶠ n in (U : Filter ι), ∀ p ∈ Icc 1 4, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv p (S n) x| ≤ C * r n ^ p)
    (hS : ∀ᶠ n in (U : Filter ι), S n 0 ≠ 0)
    (hS0 : Tendsto (fun n => S n 0) U (nhds 0))
    (hw : Tendsto (fun n => r n / |S n 0|) U (nhds 0))
    (hd : Tendsto (fun n => |deriv (S n) 0| / r n) U (nhds (2 * Real.pi))) :
    Tendsto (fun n => iteratedDeriv 4 (fun x => 1 / (r n ^ 2 * S n x)) (y n) /
      ((deriv (S n) 0) ^ 4 / (r n ^ 2 * S n 0 ^ 5))) U (nhds 24) := by
  have hb1 : ∀ᶠ n in (U : Filter ι), ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv 1 (S n) x| ≤ C * r n := by
    filter_upwards [hb] with n hn x hx
    simpa only [pow_one] using hn 1 (by norm_num) x hx
  have hrel := slow_relative_value U S r C hC y hy hr hf hb1 hS hw
  have hzn := slow_no_zeros U S r C hC hr hf hb1 hS hw
  obtain ⟨b, _, hb0⟩ := ultrafilter_scaled_limit U (fun n => deriv (S n) 0) r 1 C hr (by
    filter_upwards [hb1] with n hn
    simpa only [pow_one, iteratedDeriv_one] using hn 0 (by norm_num))
  simp only [pow_one] at hb0
  have hab : |b| = 2 * Real.pi := by
    apply tendsto_nhds_unique (hb0.abs) ?_
    apply hd.congr'
    filter_upwards [hr] with n hr
    simp only [abs_div, abs_of_pos hr]
  have hbn : b ≠ 0 := by intro hh; simp only [hh, abs_zero] at hab; linarith [Real.pi_pos]
  have hdn : ∀ᶠ n in (U : Filter ι), deriv (S n) 0 ≠ 0 :=
    (hb0.eventually_ne hbn).mono fun n hn => fun hz => hn (by simp [hz])
  obtain ⟨a, _, ha⟩ := ultrafilter_scaled_limit U (fun n => deriv (S n) (y n) - deriv (S n) 0)
    r 2 C hr (by
      filter_upwards [hf, hb, hr] with n hf hb hr
      have hh := analytic_derivative_variation hf 1 (mul_nonneg hC (sq_nonneg _))
        (hb 2 (by norm_num)) (hy n)
      simpa only [iteratedDeriv_one] using hh)
  have hrel1 : Tendsto (fun n => deriv (S n) (y n) / deriv (S n) 0) U (nhds 1) := by
    have hl := ((ha.mul hr0).div hb0 hbn).add_const 1
    simp only [mul_zero, zero_div, zero_add] at hl
    apply hl.congr'
    filter_upwards [hr, hdn] with n hr hn
    simp only [Pi.div_apply]
    field_simp [hr.ne', hn]
    ring
  have hhigh : ∀ p ∈ Icc 2 4,
      Tendsto (fun n => (S n 0) ^ (p-1) * iteratedDeriv p (S n) (y n) /
        (deriv (S n) 0) ^ p) U (nhds 0) := by
    intro p hp
    have hp' : 2 ≤ p := hp.1
    obtain ⟨a, _, ha⟩ := ultrafilter_scaled_limit U (fun n => iteratedDeriv p (S n) (y n))
      r p C hr (by
        filter_upwards [hb] with n hb
        exact hb p ⟨by omega, hp.2⟩ (y n) (abs_le.mp (hy n)))
    have hl := ((hS0.pow (p-1)).mul ha).div (hb0.pow p) (pow_ne_zero _ hbn)
    simp only [zero_pow (by omega : p-1 ≠ 0), zero_mul, zero_div] at hl
    apply hl.congr'
    filter_upwards [hr, hdn] with n hr hn
    simp only [Pi.div_apply, div_pow]
    field_simp [hr.ne', hn]
  have hlim := tendsto_reciprocal_fourth_normalized_filter r (fun n => S n (y n))
    (fun n => S n 0) (fun n => deriv (S n) (y n)) (fun n => deriv (S n) 0)
    (fun n => iteratedDeriv 2 (S n) (y n)) (fun n => iteratedDeriv 3 (S n) (y n))
    (fun n => iteratedDeriv 4 (S n) (y n))
    (by filter_upwards [hr, hzn, hS, hdn] with n hr hn hs hd
        exact ⟨hr.ne', hn _ (abs_le.mp (hy n)), hs, hd⟩)
    hrel hrel1 (by simpa only [Nat.reduceSub, pow_one] using hhigh 2 (by norm_num))
    (by simpa only [Nat.reduceSub] using hhigh 3 (by norm_num))
    (by simpa only [Nat.reduceSub] using hhigh 4 (by norm_num))
  apply hlim.congr'
  filter_upwards [hf, hzn] with n hf hn
  exact (congrArg (fun t => t / ((deriv (S n) 0) ^ 4 / (r n ^ 2 * S n 0 ^ 5)))
    (analytic_reciprocal_fourth (hf _ (abs_le.mp (hy n))) (hn _ (abs_le.mp (hy n))))).symm
end

section
variable {ι : Type*} {l : Filter ι} [l.NeBot]

lemma analytic_affine_cosine_nonzero (z b : ℝ) (hb : b ≠ 0) :
    ∃ x, Real.cos (2 * Real.pi * (z + b * x)) ≠ 0 := by
  refine ⟨-z / b, ?_⟩
  have h : z + b * (-z / b) = 0 := by field_simp; ring
  simp [h]

lemma cubic_fast_quartic_null (A : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (f g : ι → ℝ → ℝ) (e : ι → ℝ) (z b a : ℝ) (hb : b ≠ 0)
    (hA : ∀ n, A n ⊆ Icc (-1 : ℝ) 1)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ A n) ∧ Tendsto y l (nhds x))
    (he : Tendsto e l (nhds 0))
    (hpval : ∀ᶠ n in l, ∀ x ∈ A n, |(p n).eval x - (f n x + g n x)| ≤ e n)
    (hf : ∀ x ∈ F, Real.cos (2 * Real.pi * (z + b * x)) ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ A n) → Tendsto y l (nhds x) →
      Tendsto (fun n => f n (y n)) l (nhds (1 / Real.cos (2 * Real.pi * (z + b * x)))))
    (hg : ∀ x : ℝ, ∀ y : ι → ℝ, (∀ n, |y n| ≤ 1) → Tendsto y l (nhds x) →
      Tendsto (fun n => g n (y n) - (taylorPolynomialAtZero (g n) 3).eval (y n)) l
        (nhds (a * x ^ 4))) :
    volume F = 0 := by
  let P := fun n => p n - taylorPolynomialAtZero (g n) 3
  apply secant_quartic_limit_null_filter A F hF P
    (fun n => (Polynomial.natDegree_sub_le _ _).trans (max_le (hp n) (taylorPolynomialAtZero_degree _ _))) z b a hb happrox
  intro x hx hcx y hy hyr
  have hgy := hg x y (fun n => abs_le.mpr (hA n (hy n))) hyr
  have hfy := hf x hx hcx y hy hyr
  refine successful_polynomial_values_tendsto_filter A P (fun n x => f n x +
    (g n x - (taylorPolynomialAtZero (g n) 3).eval x)) e he ?_ y hy (hfy.add hgy)
  filter_upwards [hpval] with n hn x hx
  convert hn x hx using 1
  simp only [P, Polynomial.eval_sub]
  congr 1
  ring

lemma cubic_pure_quartic_null (A : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (f g : ι → ℝ → ℝ) (e a : ι → ℝ) (z b : ℝ) (hb : b ≠ 0)
    (hA : ∀ n, A n ⊆ Icc (-1 : ℝ) 1)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ A n) ∧ Tendsto y l (nhds x))
    (he : Tendsto e l (nhds 0))
    (hpval : ∀ᶠ n in l, ∀ x ∈ A n, |(p n).eval x - (f n x + g n x)| ≤ e n)
    (hf : ∀ x ∈ F, Real.cos (2 * Real.pi * (z + b * x)) ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ A n) → Tendsto y l (nhds x) →
      Tendsto (fun n => f n (y n)) l (nhds (1 / Real.cos (2 * Real.pi * (z + b * x)))))
    (ha : Tendsto (fun n => 1 / a n) l (nhds 0))
    (hg : ∀ x : ℝ, ∀ y : ι → ℝ, (∀ n, |y n| ≤ 1) → Tendsto y l (nhds x) →
      Tendsto (fun n => (g n (y n) - (taylorPolynomialAtZero (g n) 3).eval (y n)) / a n) l
        (nhds (x ^ 4))) :
    volume F = 0 := by
  let P := fun n => Polynomial.C (1 / a n) * (p n - taylorPolynomialAtZero (g n) 3)
  have hdeg : ∀ n, (P n).natDegree ≤ 3 := by
    intro n
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (hp n) (taylorPolynomialAtZero_degree _ _))
  apply quartic_limit_null_avoiding A F hF P hdeg
    (fun x => Real.cos (2 * Real.pi * (z + b * x))) (analytic_affine_cosine z b)
    (analytic_affine_cosine_nonzero z b hb) happrox
  intro x hx hcx y hy hyr
  have hfy := (hf x hx hcx y hy hyr).mul ha
  rw [mul_zero] at hfy
  have hgy := hg x y (fun n => abs_le.mpr (hA n (hy n))) hyr
  have herr : Tendsto (fun n => ((p n).eval (y n) - (f n (y n) + g n (y n))) / a n) l (nhds 0) := by
    have h0 : Tendsto (fun n => (p n).eval (y n) - (f n (y n) + g n (y n))) l (nhds 0) := by
      apply squeeze_zero_norm' _ he
      filter_upwards [hpval] with n hn
      simpa only [Real.norm_eq_abs] using hn (y n) (hy n)
    simpa only [zero_mul, div_eq_mul_inv, one_div, one_mul] using h0.mul ha
  have hh := (herr.add hfy).add hgy
  rw [zero_add, zero_add] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall fun n => by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
    ring
end

section
variable {ι : Type*} (U : Ultrafilter ι)

lemma slow_almost_constant_scarcity (A : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (f S : ι → ℝ → ℝ) (r e : ι → ℝ) (z b C : ℝ) (hb : b ≠ 0) (hC : 0 ≤ C)
    (hA : ∀ n, A n ⊆ Icc (-1 : ℝ) 1)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ A n) ∧ Tendsto y U (nhds x))
    (he : Tendsto e U (nhds 0))
    (hpval : ∀ᶠ n in (U : Filter ι), ∀ x ∈ A n,
      |(p n).eval x - (f n x + 1 / (r n ^ 2 * S n x))| ≤ e n)
    (hf : ∀ x ∈ F, Real.cos (2 * Real.pi * (z + b * x)) ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ A n) → Tendsto y U (nhds x) →
      Tendsto (fun n => f n (y n)) U (nhds (1 / Real.cos (2 * Real.pi * (z + b * x)))))
    (hr : ∀ᶠ n in (U : Filter ι), 0 < r n)
    (hr0 : Tendsto r U (nhds 0))
    (hS : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (S n) (Icc (-1) 1))
    (hbound : ∀ᶠ n in (U : Filter ι), ∀ i ∈ Icc 0 4, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv i (S n) x| ≤ C * r n ^ i)
    (hS0 : ∀ᶠ n in (U : Filter ι), S n 0 ≠ 0)
    (hw : Tendsto (fun n => r n / |S n 0|) U (nhds 0))
    (hslope : Tendsto (fun n => S n 0) U (nhds 0) →
      Tendsto (fun n => |deriv (S n) 0| / r n) U (nhds (2 * Real.pi))) :
    volume F = 0 := by
  let g := fun n x => 1 / (r n ^ 2 * S n x)
  have hbound' : ∀ᶠ n in (U : Filter ι), ∀ i ∈ Icc 1 4, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv i (S n) x| ≤ C * r n ^ i := by
    filter_upwards [hbound] with n hn i hi x hx
    exact hn i ⟨Nat.zero_le _, hi.2⟩ x hx
  have hbound1 : ∀ᶠ n in (U : Filter ι), ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv 1 (S n) x| ≤ C * r n := by
    filter_upwards [hbound'] with n hn x hx
    simpa only [pow_one] using hn 1 (by norm_num) x hx
  have hzn := slow_no_zeros U S r C hC hr hS hbound1 hS0 hw
  have hg : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (g n) (Icc (-1) 1) := by
    filter_upwards [hS, hr, hzn] with n hs hr hz
    intro x hx
    exact analyticAt_const.div ((analyticAt_const.mul (hs x hx))) (mul_ne_zero (pow_ne_zero _ hr.ne') (hz x hx))
  obtain ⟨s, _, hs⟩ := ultrafilter_bounded_limit U (fun n => S n 0) (by
    filter_upwards [hbound] with n hn
    have hh := hn 0 (by norm_num) 0 (by norm_num)
    exact abs_le.mp (by simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hh))
  by_cases hs0 : s = 0
  · subst s
    let a := fun n => (deriv (S n) 0) ^ 4 / (r n ^ 2 * S n 0 ^ 5)
    have hd := hslope hs
    have haN : ∀ᶠ n in (U : Filter ι), a n ≠ 0 := by
      filter_upwards [hr, hS0, hd.eventually_ne (by positivity : (2 * Real.pi : ℝ) ≠ 0)] with n hr hs hd
      have hdN : deriv (S n) 0 ≠ 0 := by
        intro hz
        exact hd (by simp [hz])
      exact div_ne_zero (pow_ne_zero _ hdN) (mul_ne_zero (pow_ne_zero _ hr.ne') (pow_ne_zero _ hs))
    have hrem : ∀ x : ℝ, ∀ y : ι → ℝ, (∀ n, |y n| ≤ 1) → Tendsto y U (nhds x) →
        Tendsto (fun n => (g n (y n) - (taylorPolynomialAtZero (g n) 3).eval (y n)) / a n)
          U (nhds (x ^ 4)) := by
      intro x y hy hyr
      have hh := tendsto_cubic_remainder_of_fourth g a y 24 x hg hy hyr
        (fun v hv => slow_relative_fourth U S r C hC v hv hr hr0 hS hbound' hS0 hs hw hd)
      convert hh using 1 ; ring_nf
    rcases ultrafilter_real_alternative U a with ⟨a₀, ha₀⟩ | ⟨ha₀, _⟩
    · apply cubic_fast_quartic_null A F hF p hp f g e z b a₀ hb hA happrox he hpval hf
      intro x y hy hyr
      have hh := (hrem x y hy hyr).mul ha₀
      have hlim : Tendsto (fun n => g n (y n) - (taylorPolynomialAtZero (g n) 3).eval (y n)) U
          (nhds (x ^ 4 * a₀)) := by
        apply hh.congr'
        filter_upwards [haN] with n hn
        exact div_mul_cancel₀ _ hn
      simpa only [mul_comm] using hlim
    · exact cubic_pure_quartic_null A F hF p hp f g e a z b hb hA happrox he hpval hf ha₀ hrem
  · apply cubic_fast_quartic_null A F hF p hp f g e z b 0 hb hA happrox he hpval hf
    intro x y hy hyr
    have hder : ∀ v : ι → ℝ, (∀ n, |v n| ≤ 1) →
        Tendsto (fun n => iteratedDeriv 4 (g n) (v n)) U (nhds 0) := by
      intro v hv
      have hrel := slow_relative_value U S r C hC v hv hr hS hbound1 hS0 hw
      have hvS : Tendsto (fun n => S n (v n)) U (nhds s) := by
        have hh := hrel.mul hs
        rw [one_mul] at hh
        apply hh.congr'
        filter_upwards [hS0] with n hn
        exact div_mul_cancel₀ _ hn
      exact slow_reciprocal_fourth_vanishes U S r v C s hr hr0 hs0 hv hS hbound' hvS
    have hh := tendsto_cubic_remainder_of_fourth g (fun _ => 1) y 0 x hg hy hyr
      (fun v hv => by simpa only [div_one] using hder v hv)
    simpa only [div_one, zero_mul, zero_div] using hh
end

lemma analytic_linear_remainder_bound {f : ℝ → ℝ} {C : ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1) 1)) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Icc (-1) 1, |iteratedDeriv 2 f y| ≤ C)
    {x : ℝ} (hx : |x| ≤ 1) : |f x - f 0 - deriv f 0 * x| ≤ C := by
  let g := fun x => f x - f 0 - deriv f 0 * x
  have hg : AnalyticOnNhd ℝ g (Icc (-1) 1) :=
    (hf.sub analyticOnNhd_const).sub (analyticOnNhd_const.mul analyticOnNhd_id)
  have hd (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      HasDerivAt g (deriv f y - deriv f 0) y := by
    convert! (((hf y hy).differentiableAt.hasDerivAt).sub_const (f 0)).sub
      ((hasDerivAt_id y).const_mul (deriv f 0)) using 1 ; simp
  have hh := analytic_derivative_variation hg 0 hC (fun y hy => by
    rw [iteratedDeriv_one, (hd y hy).deriv]
    simpa only [iteratedDeriv_one] using analytic_derivative_variation hf 1 hC hb (abs_le.mpr hy)) hx
  simpa only [iteratedDeriv_zero, g, mul_zero, sub_self, sub_zero] using hh

section
variable {ι : Type*} (U : Ultrafilter ι)
lemma slow_affine_limit (S : ι → ℝ → ℝ) (r w : ι → ℝ) (C lam : ℝ)
    (hC : 0 ≤ C) (hlam : 0 < lam)
    (hr : ∀ᶠ n in (U : Filter ι), 0 < r n ∧ r n ≤ w n ∧ |S n 0| ≤ w n)
    (hr0 : Tendsto r U (nhds 0))
    (hl : Tendsto (fun n => r n / w n) U (nhds lam))
    (hS : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (S n) (Icc (-1) 1))
    (hbound : ∀ᶠ n in (U : Filter ι), ∀ i ∈ Icc 1 2, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv i (S n) x| ≤ C * r n ^ i)
    (hslope : Tendsto (fun n => S n 0) U (nhds 0) →
      Tendsto (fun n => |deriv (S n) 0| / r n) U (nhds (2 * Real.pi))) :
    ∃ α β : ℝ, β ≠ 0 ∧ Tendsto w U (nhds 0) ∧
      ∀ x : ℝ, ∀ y : ι → ℝ, (∀ n, |y n| ≤ 1) → Tendsto y U (nhds x) →
      Tendsto (fun n => S n (y n) / w n) U (nhds (α + β * x)) := by
  have hw : ∀ᶠ n in (U : Filter ι), 0 < w n := hr.mono fun _ hn => hn.1.trans_le hn.2.1
  have hw0 : Tendsto w U (nhds 0) := by
    have hh := hr0.div hl hlam.ne'
    rw [zero_div] at hh
    apply hh.congr'
    filter_upwards [hr] with n hn
    simp only [Pi.div_apply]
    field_simp [hn.1.ne', (hn.1.trans_le hn.2.1).ne']
  have hS0 : Tendsto (fun n => S n 0) U (nhds 0) := by
    apply squeeze_zero_norm' _ hw0
    exact hr.mono fun _ hn => by simpa only [Real.norm_eq_abs] using hn.2.2
  obtain ⟨α, _, hα⟩ := ultrafilter_scaled_limit U (fun n => S n 0) w 1 1 hw (by
    filter_upwards [hr] with n hn
    simpa only [pow_one, one_mul] using hn.2.2)
  obtain ⟨β, _, hβ⟩ := ultrafilter_scaled_limit U (fun n => deriv (S n) 0) w 1 C hw (by
    filter_upwards [hr, hbound] with n hn hb
    have hh := hb 1 (by norm_num) 0 (by norm_num)
    simp only [iteratedDeriv_one, pow_one] at hh ⊢
    exact hh.trans (mul_le_mul_of_nonneg_left hn.2.1 hC))
  simp only [pow_one] at hα hβ
  have hβabs : |β| = 2 * Real.pi * lam := by
    apply tendsto_nhds_unique hβ.abs
    have hh := (hslope hS0).mul hl
    apply hh.congr'
    filter_upwards [hr] with n hn
    rw [abs_div, abs_of_pos (hn.1.trans_le hn.2.1)]
    field_simp [hn.1.ne']
  have hβne : β ≠ 0 := by
    intro he
    simp only [he, abs_zero] at hβabs
    have : 0 < 2 * Real.pi * lam := by positivity
    linarith
  refine ⟨α, β, hβne, hw0, ?_⟩
  intro x y hy hyr
  obtain ⟨a, _, ha⟩ := ultrafilter_scaled_limit U
    (fun n => S n (y n) - S n 0 - deriv (S n) 0 * y n) r 2 C
    (hr.mono fun _ hn => hn.1) (by
      filter_upwards [hS, hbound] with n hs hb
      exact analytic_linear_remainder_bound hs (mul_nonneg hC (sq_nonneg _))
        (hb 2 (by norm_num)) (hy n))
  have herr := (ha.mul hr0).mul hl
  simp only [mul_zero, zero_mul] at herr
  have hh := herr.add (hα.add (hβ.mul hyr))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [hr] with n hn
  field_simp [hn.1.ne', (hn.1.trans_le hn.2.1).ne']
  ring

lemma slow_affine_scarcity (A : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (f S : ι → ℝ → ℝ) (r w e : ι → ℝ) (z b C lam : ℝ)
    (hb : b ≠ 0) (hC : 0 ≤ C) (hlam : 0 < lam)
    (hA : ∀ n, A n ⊆ Icc (-1 : ℝ) 1)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ A n) ∧ Tendsto y U (nhds x))
    (he : Tendsto e U (nhds 0))
    (hpval : ∀ᶠ n in (U : Filter ι), ∀ x ∈ A n,
      |(p n).eval x - (f n x + 1 / (r n ^ 2 * S n x))| ≤ e n)
    (hf : ∀ x ∈ F, Real.cos (2 * Real.pi * (z + b * x)) ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ A n) → Tendsto y U (nhds x) →
      Tendsto (fun n => f n (y n)) U (nhds (1 / Real.cos (2 * Real.pi * (z + b * x)))))
    (hr : ∀ᶠ n in (U : Filter ι), 0 < r n ∧ r n ≤ w n ∧ |S n 0| ≤ w n)
    (hr0 : Tendsto r U (nhds 0))
    (hl : Tendsto (fun n => r n / w n) U (nhds lam))
    (hS : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (S n) (Icc (-1) 1))
    (hbound : ∀ᶠ n in (U : Filter ι), ∀ i ∈ Icc 1 2, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv i (S n) x| ≤ C * r n ^ i)
    (hslope : Tendsto (fun n => S n 0) U (nhds 0) →
      Tendsto (fun n => |deriv (S n) 0| / r n) U (nhds (2 * Real.pi))) :
    volume F = 0 := by
  obtain ⟨α, β, hβ, hw0, hlim⟩ := slow_affine_limit U S r w C lam hC hlam hr hr0 hl hS hbound hslope
  let P := fun n => Polynomial.C (r n ^ 2 * w n) * p n
  have hdeg : ∀ n, (P n).natDegree ≤ 3 :=
    fun n => (Polynomial.natDegree_C_mul_le _ _).trans (hp n)
  apply affine_reciprocal_limit_null_avoiding A F hF P hdeg α β hβ
    (fun x => Real.cos (2 * Real.pi * (z + b * x))) (analytic_affine_cosine z b)
    (analytic_affine_cosine_nonzero z b hb) happrox
  intro x hx hαβ hcos y hy hyr
  have hsy := hlim x y (fun n => abs_le.mpr (hA n (hy n))) hyr
  have hscale := (hr0.pow 2).mul hw0
  simp only [mul_zero] at hscale
  have herr : Tendsto (fun n => (p n).eval (y n) -
      (f n (y n) + 1 / (r n ^ 2 * S n (y n)))) U (nhds 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [hpval] with n hn
    simpa only [Real.norm_eq_abs] using hn (y n) (hy n)
  have hh := (hscale.mul (herr.add (hf x hx hcos y hy hyr))).add ((tendsto_const_nhds (x := (1 : ℝ))).div hsy hαβ)
  simp only [zero_mul, zero_add] at hh
  apply hh.congr'
  filter_upwards [hr, hsy.eventually_ne hαβ] with n hn hsn
  have hsN : S n (y n) ≠ 0 := by intro hz; apply hsn; simp [hz]
  simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Pi.div_apply]
  field_simp [hn.1.ne', (hn.1.trans_le hn.2.1).ne', hsN]
  ring
end

variable {ι : Type*} (U : Ultrafilter ι)

lemma vanishing_slope_scarcity (A : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (f S : ι → ℝ → ℝ) (r e : ι → ℝ) (z b C : ℝ) (hb : b ≠ 0) (hC : 0 ≤ C)
    (hA : ∀ n, A n ⊆ Icc (-1 : ℝ) 1)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ A n) ∧ Tendsto y U (nhds x))
    (he : Tendsto e U (nhds 0))
    (hpval : ∀ᶠ n in (U : Filter ι), ∀ x ∈ A n,
      |(p n).eval x - (f n x + 1 / (r n ^ 2 * S n x))| ≤ e n)
    (hf : ∀ x ∈ F, Real.cos (2 * Real.pi * (z + b * x)) ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ A n) → Tendsto y U (nhds x) →
      Tendsto (fun n => f n (y n)) U (nhds (1 / Real.cos (2 * Real.pi * (z + b * x)))))
    (hr : ∀ᶠ n in (U : Filter ι), 0 < r n)
    (hr0 : Tendsto r U (nhds 0))
    (hS : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (S n) (Icc (-1) 1))
    (hbound : ∀ᶠ n in (U : Filter ι), ∀ i ∈ Icc 0 4, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv i (S n) x| ≤ C * r n ^ i)
    (hslope : Tendsto (fun n => S n 0) U (nhds 0) →
      Tendsto (fun n => |deriv (S n) 0| / r n) U (nhds (2 * Real.pi))) :
    volume F = 0 := by
  let w := fun n => max |S n 0| (r n)
  have hw : ∀ᶠ n in (U : Filter ι), 0 < w n :=
    hr.mono fun _ hn => hn.trans_le (le_max_right _ _)
  obtain ⟨lam, hlam, hl⟩ := ultrafilter_bounded_limit U (fun n => r n / w n) (by
    filter_upwards [hr, hw] with n hn hw
    have hp := (div_pos hn hw).le
    have hu : r n / w n ≤ 1 := (div_le_one hw).mpr (le_max_right _ _)
    exact ⟨(by linarith : (-1 : ℝ) ≤ r n / w n), hu⟩)
  have hlam0 : 0 ≤ lam := ge_of_tendsto hl (hr.and hw |>.mono fun _ hn => (div_pos hn.1 hn.2).le)
  by_cases hlamz : lam = 0
  · subst lam
    have heq : ∀ᶠ n in (U : Filter ι), w n = |S n 0| ∧ S n 0 ≠ 0 := by
      filter_upwards [hr, hw, hl.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with n hn hw hl
      have hlt : r n < w n := (div_lt_one hw).mp hl
      have he : w n = |S n 0| := by
        dsimp [w] at hlt ⊢
        exact max_eq_left (le_of_lt ((lt_max_iff.mp hlt).resolve_right (lt_irrefl _)))
      refine ⟨he, abs_pos.mp ?_⟩
      rw [← he]
      exact hw
    have hS0 := heq.mono fun _ hn => hn.2
    have hl' : Tendsto (fun n => r n / |S n 0|) U (nhds 0) := by
      apply hl.congr'
      exact heq.mono fun n hn => by change r n / w n = r n / |S n 0|; rw [hn.1]
    exact slow_almost_constant_scarcity U A F hF p hp f S r e z b C hb hC hA happrox
      he hpval hf hr hr0 hS hbound hS0 hl' hslope
  · apply slow_affine_scarcity U A F hF p hp f S r w e z b C lam hb hC
      (lt_of_le_of_ne hlam0 (Ne.symm hlamz)) hA happrox he hpval hf
      (hr.mono fun n hn => ⟨hn, le_max_right _ _, le_max_left _ _⟩) hr0 hl hS _ hslope
    filter_upwards [hbound] with n hn i hi x hx
    exact hn i ⟨Nat.zero_le _, le_trans hi.2 (by norm_num)⟩ x hx

end StandardMapEntropy
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace StandardMapEntropy

lemma two_secants_affine_polynomial_limit (p : Polynomial ℝ) (z₁ z₂ b₁ b₂ A B : ℝ)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hle : |b₂| ≤ |b₁|) (hA : 0 < A) (hB : 0 < B)
    (hid : ∀ x : ℝ,
      p.eval x * Real.cos (2 * Real.pi * (z₁ + b₁ * x)) *
        Real.cos (2 * Real.pi * (z₂ + b₂ * x)) =
      A * Real.cos (2 * Real.pi * (z₂ + b₂ * x)) +
      B * Real.cos (2 * Real.pi * (z₁ + b₁ * x))) :
    |b₂| = |b₁| ∧ A = B ∧ ∀ x : ℝ,
      Real.cos (2 * Real.pi * (z₂ + b₂ * x)) = -Real.cos (2 * Real.pi * (z₁ + b₁ * x)) := by
  let q := p.comp ((Polynomial.X - Polynomial.C z₁) * Polynomial.C (1 / b₁))
  let a := z₂ - b₂ * z₁ / b₁
  let r := b₂ / b₁
  have hr : r ≠ 0 := div_ne_zero hb₂ hb₁
  have hle' : |r| ≤ 1 := by
    dsimp [r]
    rw [abs_div, div_le_one (abs_pos.mpr hb₁)]
    exact hle
  have hh : ∀ x : ℝ,
      q.eval x * Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * (a + r * x)) =
      A * Real.cos (2 * Real.pi * (a + r * x)) + B * Real.cos (2 * Real.pi * x) := by
    intro x
    have h₁ : z₁ + b₁ * ((x - z₁) / b₁) = x := by field_simp; ring
    have h₂ : z₂ + b₂ * ((x - z₁) / b₁) = a + r * x := by dsimp [a, r]; ring
    simpa only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ← div_eq_mul_one_div, h₁, h₂] using hid ((x - z₁) / b₁)
  obtain ⟨hmag, hAB, hcos⟩ := two_secants_polynomial_limit q a r A B hr hle' hA hB hh
  refine ⟨?_, hAB, ?_⟩
  · change |b₂ / b₁| = 1 at hmag
    rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.mpr hb₁)] at hmag
    exact hmag
  · intro x
    have he : a + r * (z₁ + b₁ * x) = z₂ + b₂ * x := by
      dsimp [a, r]
      field_simp
      ring
    simpa only [he] using hcos (z₁ + b₁ * x)

lemma analytic_cosine_product_nonzero (z₁ z₂ b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    ∃ x : ℝ, Real.cos (2 * Real.pi * (z₁ + b₁ * x)) *
      Real.cos (2 * Real.pi * (z₂ + b₂ * x)) ≠ 0 := by
  have h₁ : ∃ x : ℝ, Real.cos (2 * Real.pi * (z₁ + b₁ * x)) ≠ 0 := by
    refine ⟨-z₁ / b₁, ?_⟩
    have he : z₁ + b₁ * (-z₁ / b₁) = 0 := by field_simp; ring
    simp [he]
  have h₂ : ∃ x : ℝ, Real.cos (2 * Real.pi * (z₂ + b₂ * x)) ≠ 0 := by
    refine ⟨-z₂ / b₂, ?_⟩
    have he : z₂ + b₂ * (-z₂ / b₂) = 0 := by field_simp; ring
    simp [he]
  have hz₁ := analytic_zeros_finite (analytic_affine_cosine z₁ b₁) h₁ (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  have hz₂ := analytic_zeros_finite (analytic_affine_cosine z₂ b₂) h₂ (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  by_contra hn
  push Not at hn
  have hs : Icc (-1 : ℝ) 1 ⊆ {x ∈ Icc (-1 : ℝ) 1 | Real.cos (2 * Real.pi * (z₁ + b₁ * x)) = 0} ∪
      {x ∈ Icc (-1 : ℝ) 1 | Real.cos (2 * Real.pi * (z₂ + b₂ * x)) = 0} := by
    intro x hx
    rcases mul_eq_zero.mp (hn x) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hm := measure_mono_null hs (measure_union_null (hz₁.measure_zero volume) (hz₂.measure_zero volume))
  norm_num at hm

section
variable {ι : Type*} {l : Filter ι} [l.NeBot]
lemma two_secants_limit_classification (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (hm : volume F ≠ 0) (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (z₁ z₂ b₁ b₂ A B : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hle : |b₂| ≤ |b₁|) (hA : 0 < A) (hB : 0 < B)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hlim : ∀ x ∈ F,
      Real.cos (2 * Real.pi * (z₁ + b₁ * x)) ≠ 0 →
      Real.cos (2 * Real.pi * (z₂ + b₂ * x)) ≠ 0 → ∀ y : ι → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) l
        (nhds (A / Real.cos (2 * Real.pi * (z₁ + b₁ * x)) +
          B / Real.cos (2 * Real.pi * (z₂ + b₂ * x))))) :
    |b₂| = |b₁| ∧ A = B ∧ ∀ x : ℝ,
      Real.cos (2 * Real.pi * (z₂ + b₂ * x)) = -Real.cos (2 * Real.pi * (z₁ + b₁ * x)) := by
  let c₁ := fun x => Real.cos (2 * Real.pi * (z₁ + b₁ * x))
  let c₂ := fun x => Real.cos (2 * Real.pi * (z₂ + b₂ * x))
  obtain ⟨P, _, hP⟩ := polynomial_extraction_analytic_ratio_filter S F hF hm p
    (d := 3) (fun n => by have := hp n; omega)
    (fun x => A * c₂ x + B * c₁ x) (fun x => c₁ x * c₂ x)
    ((analyticOnNhd_const.mul (analytic_affine_cosine z₂ b₂)).add
      (analyticOnNhd_const.mul (analytic_affine_cosine z₁ b₁)))
    ((analytic_affine_cosine z₁ b₁).mul (analytic_affine_cosine z₂ b₂))
    (analytic_cosine_product_nonzero z₁ z₂ b₁ b₂ hb₁ hb₂) happrox (by
      intro x hx hn y hy hyr
      have hc₁ : c₁ x ≠ 0 := (mul_ne_zero_iff.mp hn).1
      have hc₂ : c₂ x ≠ 0 := (mul_ne_zero_iff.mp hn).2
      have hh := hlim x hx hc₁ hc₂ y hy hyr
      have he : (A * c₂ x + B * c₁ x) / (c₁ x * c₂ x) = A / c₁ x + B / c₂ x := by
        field_simp
      rw [he]
      exact hh)
  apply two_secants_affine_polynomial_limit P z₁ z₂ b₁ b₂ A B hb₁ hb₂ hle hA hB
  intro x
  simpa only [mul_assoc, c₁, c₂] using hP x
end
section
variable {ι : Type*} {l : Filter ι} [l.NeBot]
lemma opposite_cubic_scarcity (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (Q₁ Q₂ D₁ D₂ δ₁ δ₂ : ι → ℝ → ℝ) (ell e : ι → ℝ)
    (A B C β z b : ℝ) (hb : b ≠ 0) (hN : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ β ≠ 0)
    (hell : ∀ᶠ n in l, ell n ≠ 0) (he : Tendsto (fun n => e n / |ell n|) l (nhds 0))
    (hpval : ∀ᶠ n in l, ∀ x ∈ S n,
      |(p n).eval x - (1 / (D₁ n x ^ 2 * (Real.cos (2 * Real.pi * Q₁ n x) + δ₁ n x)) +
       1 / (D₂ n x ^ 2 * (-Real.cos (2 * Real.pi * Q₂ n x) + δ₂ n x)))| ≤ e n)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y l (nhds x))
    (hlim : ∀ x ∈ F, ∀ y : ι → ℝ, (∀ n, y n ∈ S n) → Tendsto y l (nhds x) →
      Tendsto (fun n => Q₁ n (y n)) l (nhds (z + b * x)) ∧
      Tendsto (fun n => Q₂ n (y n)) l (nhds (z + b * x)) ∧
      Tendsto (fun n => D₁ n (y n)) l (nhds b) ∧
      Tendsto (fun n => D₂ n (y n)) l (nhds b) ∧
      Tendsto (fun n => δ₁ n (y n)) l (nhds 0) ∧
      Tendsto (fun n => δ₂ n (y n)) l (nhds 0) ∧
      Tendsto (fun n => (Q₂ n (y n) - Q₁ n (y n)) / ell n) l (nhds (A * x ^ 2 + B * x + C)) ∧
      Tendsto (fun n => (D₂ n (y n) - D₁ n (y n)) / ell n) l (nhds (2 * A * x + B)) ∧
      Tendsto (fun n => δ₁ n (y n) / ell n) l (nhds (2 * β)) ∧
      Tendsto (fun n => δ₂ n (y n) / ell n) l (nhds (2 * β))) :
    volume F = 0 := by
  by_contra hm
  let P : ι → Polynomial ℝ := fun n => Polynomial.C (1 / ell n) * p n
  let c := fun x => Real.cos (2 * Real.pi * (z + b * x))
  let s := fun x => Real.sin (2 * Real.pi * (z + b * x))
  let num := fun x => 2 / b * (2 * A * x + B) * c x -
    2 * Real.pi * (A * x ^ 2 + B * x + C) * s x - 4 * β
  let den := fun x => b ^ 2 * c x ^ 2
  have hn : AnalyticOnNhd ℝ num univ := by
    apply ((analyticOnNhd_const.mul ((analyticOnNhd_const.mul analyticOnNhd_id).add
      analyticOnNhd_const) |>.mul (analytic_affine_cosine z b)).sub ?_).sub analyticOnNhd_const
    exact (analyticOnNhd_const.mul (((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).add
      (analyticOnNhd_const.mul analyticOnNhd_id)).add analyticOnNhd_const)).mul (analytic_affine_sine z b)
  have hd : AnalyticOnNhd ℝ den univ := analyticOnNhd_const.mul ((analytic_affine_cosine z b).pow 2)
  have hdn : ∃ x, den x ≠ 0 := by
    refine ⟨-z / b, ?_⟩
    have hh : z + b * (-z / b) = 0 := by field_simp; ring
    simpa [den, c, hh] using pow_ne_zero 2 hb
  obtain ⟨R, _, hR⟩ := polynomial_extraction_analytic_ratio_filter S F hF hm P
    (d := 3) (fun n => by
      change (Polynomial.C (1 / ell n) * p n).natDegree < 4
      have := (Polynomial.natDegree_C_mul_le (1 / ell n) (p n)).trans (hp n)
      omega)
    num den hn hd hdn happrox (by
      intro x hx hden y hy hyr
      have hc : c x ≠ 0 := by
        intro he
        apply hden
        simp [den, he]
      obtain ⟨hQ₁, hQ₂, hD₁, hD₂, hδ₁, hδ₂, hq, hdq, hs₁, hs₂⟩ := hlim x hx y hy hyr
      have hh := opposite_reciprocal_limit_filter
        (fun n => Q₁ n (y n)) (fun n => Q₂ n (y n)) (fun n => D₁ n (y n)) (fun n => D₂ n (y n))
        (fun n => δ₁ n (y n)) (fun n => δ₂ n (y n)) ell (z + b * x) b
        (A * x ^ 2 + B * x + C) (2 * A * x + B) β hb hc
        hQ₁ hQ₂ hD₁ hD₂ hδ₁ hδ₂ hell hq hdq hs₁ hs₂
      apply successful_polynomial_values_tendsto_filter S P
        (fun n x => (1 / (D₁ n x ^ 2 * (Real.cos (2 * Real.pi * Q₁ n x) + δ₁ n x)) +
          1 / (D₂ n x ^ 2 * (-Real.cos (2 * Real.pi * Q₂ n x) + δ₂ n x))) / ell n)
        (fun n => e n / |ell n|) he _ y hy hh
      filter_upwards [hpval] with n hn x hx
      simpa only [P, Polynomial.eval_mul, Polynomial.eval_C, mul_comm (1 / ell n),
        ← div_eq_mul_one_div, ← sub_div, abs_div] using
        div_le_div_of_nonneg_right (hn x hx) (abs_nonneg (ell n)))
  obtain ⟨x, hx⟩ := opposite_limit_obstruction R A B C β z b hb hN
  apply hx
  dsimp [oppositeLimitDifference]
  have hh := hR x
  dsimp [den, num, c, s] at hh
  nlinarith only [hh]
end

noncomputable def coefficientScale {ι : Type*} (a b c d : ι → ℝ) (n : ι) : ℝ :=
  max (max |a n| |b n|) (max |c n| (d n))

lemma coefficientScale_bounds {ι : Type*} (a b c d : ι → ℝ) (n : ι) :
    |a n| ≤ coefficientScale a b c d n ∧ |b n| ≤ coefficientScale a b c d n ∧
    |c n| ≤ coefficientScale a b c d n ∧ d n ≤ coefficientScale a b c d n := by
  dsimp [coefficientScale]
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

lemma coefficientScale_tendsto {ι : Type*} {l : Filter ι} (a b c d : ι → ℝ)
    (ha : Tendsto a l (nhds 0)) (hb : Tendsto b l (nhds 0))
    (hc : Tendsto c l (nhds 0)) (hd : Tendsto d l (nhds 0)) :
    Tendsto (coefficientScale a b c d) l (nhds 0) := by
  unfold coefficientScale
  simpa only [abs_zero, max_self] using (ha.abs.max hb.abs).max (hc.abs.max hd)

lemma coefficientScale_extract {ι : Type*} (U : Ultrafilter ι) (a b c d : ι → ℝ)
    (hd : ∀ᶠ n in (U : Filter ι), 0 < d n) :
    ∃ A B C β : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ β ≠ 0) ∧
      Tendsto (fun n => a n / coefficientScale a b c d n) U (nhds A) ∧
      Tendsto (fun n => b n / coefficientScale a b c d n) U (nhds B) ∧
      Tendsto (fun n => c n / coefficientScale a b c d n) U (nhds C) ∧
      Tendsto (fun n => d n / coefficientScale a b c d n) U (nhds β) := by
  let ell := coefficientScale a b c d
  have he : ∀ᶠ n in (U : Filter ι), 0 < ell n :=
    hd.mono fun n hn => hn.trans_le (coefficientScale_bounds a b c d n).2.2.2
  have H (f : ι → ℝ) (hf : ∀ᶠ n in (U : Filter ι), |f n| ≤ ell n) :
      ∃ A, Tendsto (fun n => f n / ell n) U (nhds A) := by
    obtain ⟨A, _, hA⟩ := ultrafilter_scaled_limit U f ell 1 1 he (by
      simpa only [pow_one, one_mul] using hf)
    exact ⟨A, by simpa only [pow_one] using hA⟩
  obtain ⟨A, hA⟩ := H a (Eventually.of_forall fun n => (coefficientScale_bounds a b c d n).1)
  obtain ⟨B, hB⟩ := H b (Eventually.of_forall fun n => (coefficientScale_bounds a b c d n).2.1)
  obtain ⟨C, hC⟩ := H c (Eventually.of_forall fun n => (coefficientScale_bounds a b c d n).2.2.1)
  obtain ⟨β, hβ⟩ := H d (hd.mono fun n hn => by
    rw [abs_of_pos hn]; exact (coefficientScale_bounds a b c d n).2.2.2)
  refine ⟨A, B, C, β, ?_, hA, hB, hC, hβ⟩
  have hm := (hA.abs.max hB.abs).max (hC.abs.max hβ)
  have hm' : Tendsto (fun _ : ι => (1 : ℝ)) U (nhds (max (max |A| |B|) (max |C| β))) := by
    apply hm.congr'
    filter_upwards [he] with n hn
    simp only [abs_div, abs_of_pos hn]
    rw [max_div_div_right hn.le, max_div_div_right hn.le, max_div_div_right hn.le]
    exact div_self hn.ne'
  have hmax : max (max |A| |B|) (max |C| β) = 1 := tendsto_nhds_unique hm' tendsto_const_nhds
  by_contra hn
  push Not at hn
  rcases hn with ⟨rfl, rfl, rfl, rfl⟩
  norm_num at hmax

lemma error_tendsto_div_larger {ι : Type*} {l : Filter ι} (e d ell : ι → ℝ)
    (hd : ∀ᶠ n in l, 0 < d n ∧ d n ≤ ell n)
    (he : Tendsto (fun n => e n / d n) l (nhds 0)) :
    Tendsto (fun n => e n / ell n) l (nhds 0) := by
  apply squeeze_zero_norm' _ (by simpa only [abs_zero] using he.abs)
  filter_upwards [hd] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hn.1, abs_of_pos (hn.1.trans_le hn.2)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hn.1 hn.2

lemma quadratic_normalization_limit {ι : Type*} (U : Ultrafilter ι)
    (q : ι → ℝ → ℝ) (d e : ι → ℝ)
    (hd : ∀ᶠ n in (U : Filter ι), 0 < d n) (hd0 : Tendsto d U (nhds 0))
    (he : Tendsto (fun n => e n / d n) U (nhds 0))
    (hq : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (q n) (Icc (-1) 1))
    (hb : ∀ᶠ n in (U : Filter ι), 0 ≤ e n ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 3 (q n) x| ≤ e n)
    (hc0 : Tendsto (fun n => q n 0) U (nhds 0))
    (hc1 : Tendsto (fun n => deriv (q n) 0) U (nhds 0))
    (hc2 : Tendsto (fun n => iteratedDeriv 2 (q n) 0) U (nhds 0)) :
    ∃ ell : ι → ℝ, ∃ A B C β : ℝ,
      (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ β ≠ 0) ∧
      (∀ᶠ n in (U : Filter ι), 0 < ell n ∧ d n ≤ ell n) ∧
      Tendsto ell U (nhds 0) ∧ Tendsto (fun n => d n / ell n) U (nhds β) ∧
      ∀ x : ℝ, ∀ y : ι → ℝ, (∀ n, |y n| ≤ 1) → Tendsto y U (nhds x) →
      Tendsto (fun n => q n (y n) / ell n) U (nhds (A * x ^ 2 + B * x + C)) ∧
      Tendsto (fun n => deriv (q n) (y n) / ell n) U (nhds (2 * A * x + B)) := by
  let a := fun n => iteratedDeriv 2 (q n) 0 / 2
  let b := fun n => deriv (q n) 0
  let c := fun n => q n 0
  let ell := coefficientScale a b c d
  have ha0 : Tendsto a U (nhds 0) := by simpa only [zero_div] using hc2.div_const 2
  have hell := coefficientScale_tendsto a b c d ha0 hc1 hc0 hd0
  obtain ⟨A, B, C, β, hN, hA, hB, hC, hβ⟩ := coefficientScale_extract U a b c d hd
  have hde : ∀ᶠ n in (U : Filter ι), 0 < d n ∧ d n ≤ ell n :=
    hd.mono fun n hn => ⟨hn, (coefficientScale_bounds a b c d n).2.2.2⟩
  have he' := error_tendsto_div_larger e d ell hde he
  refine ⟨ell, A, B, C, β, hN, hde.mono (fun n hn => ⟨hn.1.trans_le hn.2, hn.2⟩), hell, hβ, ?_⟩
  intro x y hy hyr
  have hrem : ∀ᶠ n in (U : Filter ι),
      |q n (y n) - (c n + b n * y n + a n * y n ^ 2)| ≤ e n / 6 ∧
      |deriv (q n) (y n) - (b n + 2 * a n * y n)| ≤ e n / 2 := by
    filter_upwards [hq, hb] with n hn hb
    have hh := analytic_quadratic_taylor_C1 hn hb.1 hb.2 (hy n)
    dsimp [a, b, c]
    convert hh using 1 ; ring_nf
  have E (f : ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
      (hf : ∀ᶠ n in (U : Filter ι), |f n| ≤ e n / t) :
      Tendsto (fun n => f n / ell n) U (nhds 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => (e n / ell n) / t) U (nhds 0) by
      simpa only [zero_div] using he'.div_const t)
    filter_upwards [hde, hf] with n hn hh
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hn.1.trans_le hn.2)]
    calc |f n| / ell n ≤ (e n / t) / ell n := div_le_div_of_nonneg_right hh (hn.1.trans_le hn.2).le
         _ = _ := by ring
  have hqrem := E (fun n => q n (y n) - (c n + b n * y n + a n * y n ^ 2)) 6 (by norm_num)
    (hrem.mono fun _ hn => hn.1)
  have hdrem := E (fun n => deriv (q n) (y n) - (b n + 2 * a n * y n)) 2 (by norm_num)
    (hrem.mono fun _ hn => hn.2)
  constructor
  · have hh := hqrem.add ((hC.add (hB.mul hyr)).add (hA.mul (hyr.pow 2)))
    convert! hh using 1
    · funext n; ring
    · ring_nf
  · have hh := hdrem.add (hB.add ((hA.const_mul 2).mul hyr))
    convert! hh using 1
    · funext n; ring
    · ring_nf
section
variable {ι : Type*} {l : Filter ι}
lemma phase_moving_limit (Q : ι → ℝ → ℝ) (e : ι → ℝ) (z b : ℝ)
    (hQ : ∀ᶠ n in l, AnalyticOnNhd ℝ (Q n) (Icc (-1) 1))
    (hb : ∀ᶠ n in l, 0 ≤ e n ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 (Q n) x| ≤ e n)
    (he : Tendsto e l (nhds 0)) (hz : Tendsto (fun n => Q n 0) l (nhds z))
    (hd : Tendsto (fun n => deriv (Q n) 0) l (nhds b))
    (x : ℝ) (y : ι → ℝ) (hy : ∀ n, |y n| ≤ 1) (hyr : Tendsto y l (nhds x)) :
    Tendsto (fun n => Q n (y n)) l (nhds (z + b * x)) ∧
    Tendsto (fun n => deriv (Q n) (y n)) l (nhds b) := by
  have hq : Tendsto (fun n => Q n (y n) - Q n 0 - deriv (Q n) 0 * y n) l (nhds 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [hQ, hb] with n hn hb
    simpa only [Real.norm_eq_abs] using analytic_linear_remainder_bound hn hb.1 hb.2 (hy n)
  have hd' : Tendsto (fun n => deriv (Q n) (y n) - deriv (Q n) 0) l (nhds 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [hQ, hb] with n hn hb
    simpa only [Real.norm_eq_abs, iteratedDeriv_one] using
      analytic_derivative_variation hn 1 hb.1 hb.2 (hy n)
  constructor
  · convert! hq.add (hz.add (hd.mul hyr)) using 1
    · funext n; ring
    · ring_nf
  · simpa only [sub_add_cancel, zero_add] using hd'.add hd
end

noncomputable def centerPhase (Q : ℝ → ℝ) (x : ℝ) : ℝ := Q x - ⌊Q 0⌋

lemma centerPhase_zero_bounds (Q : ℝ → ℝ) : centerPhase Q 0 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact sub_nonneg.mpr (Int.floor_le _)
  · exact (Int.fract_lt_one (Q 0)).le

lemma centerPhase_cos (Q : ℝ → ℝ) (x : ℝ) :
    Real.cos (2 * Real.pi * centerPhase Q x) = Real.cos (2 * Real.pi * Q x) := by
  have he : 2 * Real.pi * centerPhase Q x = 2 * Real.pi * Q x - (⌊Q 0⌋ : ℝ) * (2 * Real.pi) := by
    dsimp [centerPhase]; ring
  rw [he, Real.cos_sub_int_mul_two_pi]

lemma analytic_centerPhase {Q : ℝ → ℝ} {s : Set ℝ} (hQ : AnalyticOnNhd ℝ Q s) :
    AnalyticOnNhd ℝ (centerPhase Q) s := hQ.sub analyticOnNhd_const

lemma centerPhase_iteratedDeriv (Q : ℝ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    iteratedDeriv i (centerPhase Q) = iteratedDeriv i Q := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show 1 + j = j + 1 by omega, iteratedDeriv_succ']
  have hd : deriv (centerPhase Q) = deriv Q := by
    funext x
    exact deriv_sub_const _
  rw [hd, ← iteratedDeriv_succ']

lemma opposite_phase_change (z₁ z₂ b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hmag : |b₂| = |b₁|)
    (hopp : ∀ x, Real.cos (2 * Real.pi * (z₂ + b₂ * x)) = -Real.cos (2 * Real.pi * (z₁ + b₁ * x))) :
    (b₁ / b₂) ^ 2 = 1 ∧ ∀ u, Real.cos (2 * Real.pi * u) =
      -Real.cos (2 * Real.pi * (z₁ + (b₁ / b₂) * (u - z₂))) := by
  constructor
  · have hh : |b₁ / b₂| = 1 := by rw [abs_div, hmag, div_self (abs_ne_zero.mpr hb₁)]
    nlinarith [sq_abs (b₁ / b₂)]
  · intro u
    have he : z₂ + b₂ * ((u - z₂) / b₂) = u := by field_simp; ring
    have he' : z₁ + b₁ * ((u - z₂) / b₂) = z₁ + (b₁ / b₂) * (u - z₂) := by ring
    simpa only [he, he'] using hopp ((u - z₂) / b₂)

noncomputable def phaseReciprocal (Q E : ℝ → ℝ) (d x : ℝ) : ℝ :=
  1 / ((deriv Q x) ^ 2 * (Real.cos (2 * Real.pi * Q x) + (2 - E x) * d))

lemma phaseReciprocal_tendsto {ι : Type*} {l : Filter ι}
    (Q E : ι → ℝ → ℝ) (d y : ι → ℝ) (z b : ℝ) (hb : b ≠ 0)
    (hc : Real.cos (2 * Real.pi * z) ≠ 0)
    (hq : Tendsto (fun n => Q n (y n)) l (nhds z))
    (hdq : Tendsto (fun n => deriv (Q n) (y n)) l (nhds b))
    (hE : Tendsto (fun n => E n (y n)) l (nhds 0))
    (hd : Tendsto d l (nhds 0)) :
    Tendsto (fun n => phaseReciprocal (Q n) (E n) (d n) (y n)) l
      (nhds (1 / (b ^ 2 * Real.cos (2 * Real.pi * z)))) := by
  have hs := ((tendsto_const_nhds (x := (2 : ℝ))).sub hE).mul hd
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp (hq.const_mul (2 * Real.pi))
  have H := (tendsto_const_nhds (x := (1 : ℝ))).div ((hdq.pow 2).mul (hcos.add hs))
      (by simpa only [sub_zero, mul_zero, add_zero] using mul_ne_zero (pow_ne_zero 2 hb) hc)
  convert! H using 1 ; simp only [sub_zero, mul_zero, add_zero]

lemma positive_slope_scarcity {ι : Type*} (U : Ultrafilter ι)
    (S : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ι → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (Q₁ Q₂ E₁ E₂ : ι → ℝ → ℝ) (d e t : ι → ℝ)
    (z₁ z₂ b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hle : |b₂| ≤ |b₁|)
    (hS : ∀ n, S n ⊆ Icc (-1 : ℝ) 1)
    (hd : ∀ᶠ n in (U : Filter ι), 0 < d n) (hd0 : Tendsto d U (nhds 0))
    (he : Tendsto (fun n => e n / d n) U (nhds 0))
    (ht : Tendsto (fun n => t n / d n) U (nhds 0))
    (hQ : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (Q₁ n) (Icc (-1) 1) ∧
      AnalyticOnNhd ℝ (Q₂ n) (Icc (-1) 1))
    (hc₁ : Tendsto (fun n => iteratedDeriv 2 (Q₁ n) 0) U (nhds 0))
    (hc₂ : Tendsto (fun n => iteratedDeriv 2 (Q₂ n) 0) U (nhds 0))
    (hthird : ∀ᶠ n in (U : Filter ι), 0 ≤ t n ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv 3 (Q₁ n) x| ≤ t n ∧ |iteratedDeriv 3 (Q₂ n) x| ≤ t n)
    (hphase : ∀ x : ℝ, ∀ y : ι → ℝ, (∀ n, |y n| ≤ 1) → Tendsto y U (nhds x) →
      Tendsto (fun n => Q₁ n (y n)) U (nhds (z₁ + b₁ * x)) ∧
      Tendsto (fun n => Q₂ n (y n)) U (nhds (z₂ + b₂ * x)) ∧
      Tendsto (fun n => deriv (Q₁ n) (y n)) U (nhds b₁) ∧
      Tendsto (fun n => deriv (Q₂ n) (y n)) U (nhds b₂))
    (hE : ∀ y : ι → ℝ, (∀ n, |y n| ≤ 1) →
      Tendsto (fun n => E₁ n (y n)) U (nhds 0) ∧ Tendsto (fun n => E₂ n (y n)) U (nhds 0))
    (hpval : ∀ᶠ n in (U : Filter ι), ∀ x ∈ S n,
      |(p n).eval x - (phaseReciprocal (Q₁ n) (E₁ n) (d n) x +
        phaseReciprocal (Q₂ n) (E₂ n) (d n) x)| ≤ e n)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y U (nhds x)) :
    volume F = 0 := by
  by_contra hm
  have he0 : Tendsto e U (nhds 0) := by
    have hh := he.mul hd0
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hd] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  obtain ⟨hmag, _, hopp⟩ := two_secants_limit_classification S F hF hm p hp z₁ z₂ b₁ b₂
    (1 / b₁ ^ 2) (1 / b₂ ^ 2) hb₁ hb₂ hle (by positivity) (by positivity) happrox (by
      intro x hx hcos₁ hcos₂ y hy hyr
      have hyy : ∀ n, |y n| ≤ 1 := fun n => abs_le.mpr (hS n (hy n))
      obtain ⟨h₁, h₂, hd₁, hd₂⟩ := hphase x y hyy hyr
      obtain ⟨hE₁, hE₂⟩ := hE y hyy
      have hh := (phaseReciprocal_tendsto Q₁ E₁ d y (z₁ + b₁ * x) b₁ hb₁ hcos₁ h₁ hd₁ hE₁ hd0).add
        (phaseReciprocal_tendsto Q₂ E₂ d y (z₂ + b₂ * x) b₂ hb₂ hcos₂ h₂ hd₂ hE₂ hd0)
      have heq : 1 / (b₁ ^ 2 * Real.cos (2 * Real.pi * (z₁ + b₁ * x))) +
          1 / (b₂ ^ 2 * Real.cos (2 * Real.pi * (z₂ + b₂ * x))) =
          (1 / b₁ ^ 2) / Real.cos (2 * Real.pi * (z₁ + b₁ * x)) +
          (1 / b₂ ^ 2) / Real.cos (2 * Real.pi * (z₂ + b₂ * x)) := by ring
      rw [heq] at hh
      exact successful_polynomial_values_tendsto_filter S p _ e he0 hpval y hy hh)
  let η := b₁ / b₂
  obtain ⟨hηsq, hηcos⟩ := opposite_phase_change z₁ z₂ b₁ b₂ hb₁ hb₂ hmag hopp
  have hηabs : |η| = 1 := by dsimp [η]; rw [abs_div, hmag, div_self (abs_ne_zero.mpr hb₁)]
  have hηb : η * b₂ = b₁ := div_mul_cancel₀ _ hb₂
  let R := fun n x => z₁ - η * z₂ + η * Q₂ n x
  let q := fun n x => z₁ - η * z₂ + (η * Q₂ n x - Q₁ n x)
  have hRder (n : ι) (x : ℝ) : deriv (R n) x = η * deriv (Q₂ n) x := by
    dsimp [R]
    rw [deriv_const_add, deriv_const_mul_field]
  have hqi : ∀ᶠ n in (U : Filter ι), ∀ i : ℕ, 0 < i → ∀ x ∈ Icc (-1 : ℝ) 1,
      iteratedDeriv i (q n) x = η * iteratedDeriv i (Q₂ n) x - iteratedDeriv i (Q₁ n) x := by
    filter_upwards [hQ] with n hn i hi x hx
    dsimp [q]
    rw [iteratedDeriv_const_add hi]
    have hm : AnalyticAt ℝ (fun u => η * Q₂ n u) x := analyticAt_const.mul (hn.2 x hx)
    rw [iteratedDeriv_fun_sub hm.contDiffAt ((hn.1 x hx).contDiffAt)]
    rw [iteratedDeriv_const_mul_field]
  have hq : ∀ᶠ n in (U : Filter ι), AnalyticOnNhd ℝ (q n) (Icc (-1) 1) :=
    hQ.mono fun n hn => analyticOnNhd_const.add ((analyticOnNhd_const.mul hn.2).sub hn.1)
  have hqb : ∀ᶠ n in (U : Filter ι), 0 ≤ 2 * t n ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv 3 (q n) x| ≤ 2 * t n := by
    filter_upwards [hthird, hqi] with n hn hi
    refine ⟨mul_nonneg (by norm_num) hn.1, fun x hx => ?_⟩
    rw [hi 3 (by norm_num) x hx]
    exact (abs_sub _ _).trans (by rw [abs_mul, hηabs, one_mul]; linarith [(hn.2 x hx).1, (hn.2 x hx).2])
  obtain ⟨h₁₀, h₂₀, hd₁₀, hd₂₀⟩ := hphase 0 (fun _ => 0) (fun _ => by norm_num) tendsto_const_nhds
  simp only [mul_zero, add_zero] at h₁₀ h₂₀
  have hq0 : Tendsto (fun n => q n 0) U (nhds 0) := by
    convert! (tendsto_const_nhds (x := z₁ - η * z₂)).add ((h₂₀.const_mul η).sub h₁₀) using 1 ; ring_nf
  have hq1 : Tendsto (fun n => deriv (q n) 0) U (nhds 0) := by
    have hh := (hd₂₀.const_mul η).sub hd₁₀
    rw [hηb, sub_self] at hh
    apply hh.congr'
    filter_upwards [hqi] with n hn
    simpa only [iteratedDeriv_one] using (hn 1 (by norm_num) 0 (by norm_num)).symm
  have hq2 : Tendsto (fun n => iteratedDeriv 2 (q n) 0) U (nhds 0) := by
    have hh := (hc₂.const_mul η).sub hc₁
    rw [mul_zero, sub_self] at hh
    exact hh.congr' (hqi.mono fun n hn => (hn 2 (by norm_num) 0 (by norm_num)).symm)
  obtain ⟨ell, A, B, C, β, hN, hell, hell0, hβ, hnorm⟩ := quadratic_normalization_limit U q d
    (fun n => 2 * t n) hd hd0 (by simpa only [mul_div_assoc, mul_zero] using ht.const_mul 2)
    hq hqb hq0 hq1 hq2
  apply hm
  refine opposite_cubic_scarcity S F hF p hp Q₁ R (fun n => deriv (Q₁ n)) (fun n => deriv (R n))
    (fun n x => (2 - E₁ n x) * d n) (fun n x => (2 - E₂ n x) * d n) ell e A B C β z₁ b₁ hb₁ hN
    (hell.mono fun _ hn => hn.1.ne') ?_ ?_ happrox ?_
  · have hh := error_tendsto_div_larger e d ell (hd.and hell |>.mono fun _ hn => ⟨hn.1, hn.2.2⟩) he
    apply hh.congr'
    exact hell.mono fun n hn => by simp only [abs_of_pos hn.1]
  · filter_upwards [hpval] with n hn x hx
    convert hn x hx using 1
    dsimp only [phaseReciprocal]
    rw [hRder, mul_pow, hηsq, one_mul]
    have hc : Real.cos (2 * Real.pi * Q₂ n x) = -Real.cos (2 * Real.pi * R n x) := by
      convert hηcos (Q₂ n x) using 2 ; dsimp [R, η] ; ring_nf
    rw [← hc]
  · intro x hx y hy hyr
    have hyy : ∀ n, |y n| ≤ 1 := fun n => abs_le.mpr (hS n (hy n))
    obtain ⟨h₁, h₂, hd₁, hd₂⟩ := hphase x y hyy hyr
    obtain ⟨hE₁, hE₂⟩ := hE y hyy
    obtain ⟨hq', hdq'⟩ := hnorm x y hyy hyr
    have hR : Tendsto (fun n => R n (y n)) U (nhds (z₁ + b₁ * x)) := by
      convert! (tendsto_const_nhds (x := z₁ - η * z₂)).add (h₂.const_mul η) using 1
      rw [mul_add, ← mul_assoc, hηb]; ring_nf
    have hdR : Tendsto (fun n => deriv (R n) (y n)) U (nhds b₁) := by
      simpa only [hηb, hRder] using hd₂.const_mul η
    have hδ₁ := (tendsto_const_nhds (x := (2 : ℝ))).sub hE₁ |>.mul hd0
    have hδ₂ := (tendsto_const_nhds (x := (2 : ℝ))).sub hE₂ |>.mul hd0
    simp only [sub_zero, mul_zero] at hδ₁ hδ₂
    have hs₁ := (tendsto_const_nhds (x := (2 : ℝ))).sub hE₁ |>.mul hβ
    have hs₂ := (tendsto_const_nhds (x := (2 : ℝ))).sub hE₂ |>.mul hβ
    simp only [sub_zero] at hs₁ hs₂
    refine ⟨h₁, hR, hd₁, hdR, hδ₁, hδ₂, ?_, ?_, ?_, ?_⟩
    · convert! hq' using 1
      funext n; dsimp [q, R]; ring
    · apply hdq'.congr'
      filter_upwards [hqi] with n hn
      rw [show deriv (q n) (y n) = η * deriv (Q₂ n) (y n) - deriv (Q₁ n) (y n) by
        simpa only [iteratedDeriv_one] using hn 1 (by norm_num) (y n) (abs_le.mp (hyy n)), hRder]
    · simpa only [mul_div_assoc] using hs₁
    · simpa only [mul_div_assoc] using hs₂

structure RescaledPath where
  k : ℝ
  q₀ : ℝ
  θ : ℝ
  L : ℝ
  sign : ℝ
  j : ℕ

namespace RescaledPath
noncomputable def size (P : RescaledPath) : ℝ := |tSolution (orbitCoefficient P.k P.q₀ P.θ) P.j|
noncomputable def ratio (P : RescaledPath) : ℝ := P.size / P.L
noncomputable def phase (P : RescaledPath) : ℝ → ℝ :=
  centerPhase (fun x => rescaledOrbit P.k P.q₀ P.θ P.L (P.sign * x) P.j)
noncomputable def quotient (P : RescaledPath) (x : ℝ) : ℝ :=
  terminalQuotient P.k P.q₀ P.θ P.L (P.sign * x) P.j
noncomputable def denominator (P : RescaledPath) (x : ℝ) : ℝ :=
  slowDenominator P.k P.q₀ P.θ P.L P.j (P.sign * x)

def Admissible (P : RescaledPath) : Prop :=
  1 ≤ P.k ∧ HigherControl P.k ∧ |P.sign| = 1 ∧ P.size ≤ P.L ∧
    ∃ b, GoodIndex (growthBase P.k) (orbitCoefficient P.k P.q₀ P.θ) b P.j

lemma Admissible.size_pos {P : RescaledPath} (hP : P.Admissible) : 0 < P.size := by
  obtain ⟨b,hg⟩ := hP.2.2.2.2
  exact abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four P.k (by linarith [hP.1])]))
lemma Admissible.scale_pos {P : RescaledPath} (hP : P.Admissible) : 0 < P.L := hP.size_pos.trans_le hP.2.2.2.1
lemma Admissible.ratio_bounds {P : RescaledPath} (hP : P.Admissible) : 0 < P.ratio ∧ P.ratio ≤ 1 :=
  ⟨div_pos hP.size_pos hP.scale_pos, (div_le_one hP.scale_pos).mpr hP.2.2.2.1⟩
lemma phase_iteratedDeriv (P : RescaledPath) {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    iteratedDeriv i P.phase x = P.sign ^ i *
      iteratedDeriv i (fun h => rescaledOrbit P.k P.q₀ P.θ P.L h P.j) (P.sign * x) := by
  rw [phase, centerPhase_iteratedDeriv _ hi,
    iteratedDeriv_comp_scale i (fun h => rescaledOrbit P.k P.q₀ P.θ P.L h P.j) P.sign]
lemma analytic_phase (P : RescaledPath) : AnalyticOnNhd ℝ P.phase univ :=
  analytic_centerPhase ((analytic_rescaledOrbit P.k P.q₀ P.θ P.L P.j).comp
    (analyticOnNhd_const.mul analyticOnNhd_id) (fun _ _ => mem_univ _))
lemma phase_zero_bounds (P : RescaledPath) : P.phase 0 ∈ Icc (0 : ℝ) 1 := centerPhase_zero_bounds _
lemma phase_deriv_zero (P : RescaledPath) : deriv P.phase 0 =
    P.sign * tSolution (orbitCoefficient P.k P.q₀ P.θ) P.j / P.L := by
  rw [← iteratedDeriv_one, phase_iteratedDeriv P (by norm_num)]
  simp only [pow_one, mul_zero, iteratedDeriv_one, GoodIndex.matched_phase_initial_derivative]
  ring
lemma Admissible.abs_phase_deriv_zero {P : RescaledPath} (hP : P.Admissible) :
    |deriv P.phase 0| = P.ratio := by
  rw [phase_deriv_zero, abs_div, abs_mul, hP.2.2.1, one_mul, abs_of_pos hP.scale_pos]
  rfl
lemma Admissible.phase_derivative_bound {P : RescaledPath} (hP : P.Admissible)
    {x : ℝ} (hx : |x| ≤ 1) {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 5) :
    |iteratedDeriv i P.phase x| ≤ 512 * derivativeMajorant * P.ratio ^ i *
      growthBase P.k ^ (1 - (i : ℝ) * goodExponent) := by
  obtain ⟨b,hg⟩ := hP.2.2.2.2
  rw [phase_iteratedDeriv _ (by omega), abs_mul, abs_pow, hP.2.2.1, one_pow, one_mul]
  exact hg.matched_phase_derivative_bound (by linarith [hP.1]) hP.2.1 hP.2.2.2.1
    (by simpa only [abs_mul, hP.2.2.1, one_mul] using hx) hi hi'
lemma Admissible.phase_derivative_bound_coarse {P : RescaledPath} (hP : P.Admissible)
    {x : ℝ} (hx : |x| ≤ 1) {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 5) :
    |iteratedDeriv i P.phase x| ≤ 512 * derivativeMajorant *
      growthBase P.k ^ (1 - (i : ℝ) * goodExponent) := by
  apply (hP.phase_derivative_bound hx hi hi').trans
  have hr := pow_le_one₀ hP.ratio_bounds.1.le hP.ratio_bounds.2 (n := i)
  have hM : 0 ≤ growthBase P.k ^ (1 - (i : ℝ) * goodExponent) := Real.rpow_nonneg (by linarith [growthBase_ge_four P.k (by linarith [hP.1])]) _
  have := derivativeMajorant_pos
  calc
    _ ≤ (512 * derivativeMajorant) * 1 * growthBase P.k ^ (1 - (i : ℝ) * goodExponent) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) hM
    _ = _ := by ring
lemma Admissible.analytic_quotient {P : RescaledPath} (hP : P.Admissible) :
    AnalyticOnNhd ℝ P.quotient (Icc (-1) 1) := by
  obtain ⟨b,hg⟩ := hP.2.2.2.2
  exact (hg.analytic_matched_quotient (by linarith [hP.1]) hP.2.1 hP.2.2.2.1).comp
    (analyticOnNhd_const.mul analyticOnNhd_id) (fun x hx => by
      apply abs_le.mp
      simpa only [abs_mul, hP.2.2.1, one_mul] using abs_le.mpr hx)
lemma Admissible.quotient_derivative_bound {P : RescaledPath} (hP : P.Admissible)
    {x : ℝ} (hx : |x| ≤ 1) {i : ℕ} (hi : i ≤ 4) :
    |iteratedDeriv i P.quotient x| ≤ 640000 * P.ratio ^ i * growthBase P.k ^ (-goodExponent) := by
  obtain ⟨b,hg⟩ := hP.2.2.2.2
  change |iteratedDeriv i (fun x => terminalQuotient P.k P.q₀ P.θ P.L (P.sign*x) P.j) x| ≤ _
  rw [iteratedDeriv_comp_scale i (fun h => terminalQuotient P.k P.q₀ P.θ P.L h P.j) P.sign, abs_mul, abs_pow, hP.2.2.1, one_pow, one_mul]
  exact hg.matched_quotient_derivative_bound (by linarith [hP.1]) hP.2.1 hP.2.2.2.1
    (by simpa only [abs_mul, hP.2.2.1, one_mul] using hx) hi
lemma Admissible.denominator_model {P : RescaledPath} (hP : P.Admissible) :
    P.denominator = slowDenominatorModel P.phase P.quotient (2 * Real.pi * P.k) P.ratio := by
  funext x
  have hd : deriv P.phase x = P.sign * deriv (fun h => rescaledOrbit P.k P.q₀ P.θ P.L h P.j) (P.sign*x) := by
    simpa only [iteratedDeriv_one, pow_one] using phase_iteratedDeriv P (i := 1) (by norm_num) x
  have hs : P.sign ^ 2 = 1 := by nlinarith [sq_abs P.sign, hP.2.2.1]
  change _ = (deriv P.phase x / P.ratio) ^ 2 * (Real.cos (2 * Real.pi * P.phase x) + (2 - P.quotient x) / (2 * Real.pi * P.k))
  rw [hd]
  simp only [mul_div_assoc, mul_pow, hs, one_mul, phase, centerPhase_cos]
  simp only [denominator, slowDenominator, normalizedSlope, shiftedCosine_eq _ _ _ _ _ _
    (show P.k ≠ 0 by linarith [hP.1]), ratio, size, quotient]
lemma Admissible.analytic_denominator {P : RescaledPath} (hP : P.Admissible) :
    AnalyticOnNhd ℝ P.denominator (Icc (-1) 1) := by
  rw [hP.denominator_model]
  have hc : AnalyticOnNhd ℝ (fun x => Real.cos (2 * Real.pi * P.phase x)) (Icc (-1) 1) :=
    fun x _ => Real.analyticAt_cos.comp (analyticAt_const.mul (P.analytic_phase x (mem_univ _)))
  exact ((P.analytic_phase.deriv.mono (subset_univ _)).div_const.pow 2).mul
    (hc.add ((analyticOnNhd_const.sub hP.analytic_quotient).div_const))
lemma Admissible.denominator_derivative_bound {P : RescaledPath} (hP : P.Admissible)
    {x : ℝ} (hx : |x| ≤ 1) {i : ℕ} (hi : i ≤ 4) :
    |iteratedDeriv i P.denominator x| ≤ (1024 * (640002 + 104 * derivativeMajorant)) * P.ratio ^ i := by
  obtain ⟨b,hg⟩ := hP.2.2.2.2
  change |iteratedDeriv i (fun x => slowDenominator P.k P.q₀ P.θ P.L P.j (P.sign*x)) x| ≤ _
  rw [iteratedDeriv_comp_scale i (slowDenominator P.k P.q₀ P.θ P.L P.j) P.sign, abs_mul, abs_pow, hP.2.2.1, one_pow, one_mul]
  exact hg.slowDenominator_derivative_bound hP.1 hP.2.1 hP.2.2.2.1
    (by simpa only [abs_mul, hP.2.2.1, one_mul] using hx) hi
end RescaledPath
section
variable {ι : Type*} {l : Filter ι}
lemma power_times_parameter_tendsto (k : ι → ℝ) (hk : Tendsto k l atTop) (a C : ℝ)
    (ha : a + 1 < 0) :
    Tendsto (fun n => C * growthBase (k n) ^ a * (2 * Real.pi * k n)) l (nhds 0) := by
  have hM := tendsto_growthBase.comp hk
  have h₁ : Tendsto (fun n => growthBase (k n) ^ (a+1)) l (nhds 0) := by
    simpa only [neg_neg, Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp hM
  have h₂ : Tendsto (fun n => growthBase (k n) ^ a) l (nhds 0) := by
    have ha' : a < 0 := by linarith
    simpa only [neg_neg, Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha')).comp hM
  have ht := (h₁.sub (h₂.mul_const 4)).const_mul C
  simp only [zero_mul, sub_self, mul_zero] at ht
  apply ht.congr'
  filter_upwards [hk.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
  have hm : 0 < growthBase (k n) := by linarith [growthBase_ge_four (k n) hn]
  rw [Real.rpow_add hm, Real.rpow_one]
  unfold growthBase
  ring

namespace RescaledPath
lemma parameter_inverse_tendsto (P : ι → RescaledPath) (hk : Tendsto (fun n => (P n).k) l atTop) :
    Tendsto (fun n => 1 / (2 * Real.pi * (P n).k)) l (nhds 0) := by
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (hk.const_mul_atTop (by positivity : 0 < 2 * Real.pi))
lemma curvature_bound_tendsto (P : ι → RescaledPath) (hk : Tendsto (fun n => (P n).k) l atTop) :
    Tendsto (fun n => 512 * derivativeMajorant * growthBase (P n).k ^ (1 - 2 * goodExponent)) l (nhds 0) := by
  have hh := (tendsto_rpow_neg_atTop (show 0 < 2*goodExponent-1 by norm_num [goodExponent])).comp (tendsto_growthBase.comp hk)
  convert! hh.const_mul (512 * derivativeMajorant) using 1
  · ext n; dsimp only [Function.comp_def]; congr 1; ring_nf
  · simp only [mul_zero]
lemma quotient_bound_tendsto (P : ι → RescaledPath) (hk : Tendsto (fun n => (P n).k) l atTop) :
    Tendsto (fun n => 640000 * growthBase (P n).k ^ (-goodExponent)) l (nhds 0) := by
  simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop goodExponent_pos).comp (tendsto_growthBase.comp hk)).const_mul 640000
lemma quotient_moving_tendsto (P : ι → RescaledPath) (hP : ∀ n, (P n).Admissible)
    (hk : Tendsto (fun n => (P n).k) l atTop) (y : ι → ℝ) (hy : ∀ n, |y n| ≤ 1) :
    Tendsto (fun n => (P n).quotient (y n)) l (nhds 0) := by
  apply squeeze_zero_norm' _ (quotient_bound_tendsto P hk)
  exact Eventually.of_forall fun n => by
    simpa only [Real.norm_eq_abs, iteratedDeriv_zero, pow_zero, mul_one] using
      (hP n).quotient_derivative_bound (hy n) (i := 0) (by norm_num)
lemma phase_moving_tendsto (P : ι → RescaledPath) (hP : ∀ n, (P n).Admissible)
    (hk : Tendsto (fun n => (P n).k) l atTop) (z b : ℝ)
    (hz : Tendsto (fun n => (P n).phase 0) l (nhds z))
    (hb : Tendsto (fun n => deriv (P n).phase 0) l (nhds b))
    (x : ℝ) (y : ι → ℝ) (hy : ∀ n, |y n| ≤ 1) (hyr : Tendsto y l (nhds x)) :
    Tendsto (fun n => (P n).phase (y n)) l (nhds (z+b*x)) ∧
    Tendsto (fun n => deriv (P n).phase (y n)) l (nhds b) := by
  apply phase_moving_limit (fun n => (P n).phase)
    (fun n => 512 * derivativeMajorant * growthBase (P n).k ^ (1 - 2 * goodExponent)) z b
    (Eventually.of_forall fun n => (P n).analytic_phase.mono (subset_univ _)) _
    (curvature_bound_tendsto P hk) hz hb x y hy hyr
  exact Eventually.of_forall fun n => ⟨by
    have := derivativeMajorant_pos
    have hm := growthBase_ge_four (P n).k (show 0 ≤ (P n).k by linarith [(hP n).1])
    positivity, fun x hx => (hP n).phase_derivative_bound_coarse (abs_le.mpr hx) (by norm_num) (by norm_num)⟩
lemma curvature_tendsto (P : ι → RescaledPath) (hP : ∀ n, (P n).Admissible)
    (hk : Tendsto (fun n => (P n).k) l atTop) :
    Tendsto (fun n => iteratedDeriv 2 (P n).phase 0) l (nhds 0) := by
  apply squeeze_zero_norm' _ (curvature_bound_tendsto P hk)
  exact Eventually.of_forall fun n => by
    convert! (hP n).phase_derivative_bound_coarse (x := 0) (by norm_num) (i := 2) (by norm_num) (by norm_num) using 1
lemma scaled_curvature_tendsto (P : ι → RescaledPath) (hP : ∀ n, (P n).Admissible)
    (hk : Tendsto (fun n => (P n).k) l atTop) :
    Tendsto (fun n => |deriv (deriv (P n).phase) 0| / (P n).ratio ^ 2) l (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (abs_nonneg _) (sq_nonneg _)) _
    (curvature_bound_tendsto P hk)
  exact Eventually.of_forall fun n => by
    have hb := (hP n).phase_derivative_bound (x := 0) (by norm_num) (i := 2) (by norm_num) (by norm_num)
    rw [div_le_iff₀ (sq_pos_of_pos (hP n).ratio_bounds.1)]
    convert! hb using 1
    · rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    · push_cast; ring
lemma scaled_quotient_derivative_tendsto (P : ι → RescaledPath) (hP : ∀ n, (P n).Admissible)
    (hk : Tendsto (fun n => (P n).k) l atTop) :
    Tendsto (fun n => |deriv (P n).quotient 0| / ((2 * Real.pi * (P n).k) * (P n).ratio)) l (nhds 0) := by
  have hlim := (quotient_bound_tendsto P hk).mul (parameter_inverse_tendsto P hk)
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun n => by
    apply div_nonneg (abs_nonneg _)
    have hp := (hP n).ratio_bounds.1
    have hk := (hP n).1
    positivity) _ hlim
  exact Eventually.of_forall fun n => by
    have hkp : 0 < 2 * Real.pi * (P n).k := by have := (hP n).1; positivity
    have hr := (hP n).ratio_bounds.1
    rw [div_le_iff₀ (mul_pos hkp hr)]
    have hb := (hP n).quotient_derivative_bound (x := 0) (by norm_num) (i := 1) (by norm_num)
    simp only [iteratedDeriv_one, pow_one] at hb
    convert! hb using 1
    field_simp [ne_of_gt (show 0 < (P n).k by linarith [(hP n).1])]

lemma shifted_tendsto (P : ι → RescaledPath) (hP : ∀ n, (P n).Admissible)
    (hk : Tendsto (fun n => (P n).k) l atTop) :
    Tendsto (fun n => (2 - (P n).quotient 0) / (2 * Real.pi * (P n).k)) l (nhds 0) := by
  have he := quotient_moving_tendsto P hP hk (fun _ => 0) (fun _ => by norm_num)
  have hh := ((tendsto_const_nhds (x := (2 : ℝ))).sub he).mul (parameter_inverse_tendsto P hk)
  convert! hh using 1
  · ext n; ring
  · simp only [mul_zero]
lemma denominator_nonzero_slope (P : ι → RescaledPath) (hP : ∀ n, (P n).Admissible)
    (hk : Tendsto (fun n => (P n).k) l atTop)
    (hW : Tendsto (fun n => (P n).denominator 0) l (nhds 0)) :
    Tendsto (fun n => |deriv (P n).denominator 0| / (P n).ratio) l (nhds (2*Real.pi)) := by
  convert tendsto_slow_nonzero_slope (fun n => (P n).phase) (fun n => (P n).quotient)
    (fun n => 2 * Real.pi * (P n).k) (fun n => (P n).ratio)
    (fun n => by have := (hP n).1; positivity) (fun n => (hP n).ratio_bounds.1)
    (fun n => ((P n).analytic_phase 0 (mem_univ _)).differentiableAt)
    (fun n => ((P n).analytic_phase.deriv 0 (mem_univ _)).differentiableAt)
    (fun n => ((hP n).analytic_quotient 0 (by norm_num)).differentiableAt)
    (fun n => (hP n).abs_phase_deriv_zero) _ (scaled_curvature_tendsto P hP hk)
    (scaled_quotient_derivative_tendsto P hP hk) (shifted_tendsto P hP hk) using 1
  · funext n; rw [(hP n).denominator_model]
  · simpa only [← (hP _).denominator_model] using hW
end RescaledPath
end
noncomputable def cubicError (k : ℝ) : ℝ :=
  inverseFourthMajorant (52 * derivativeMajorant) / 12 * growthBase k ^ (-(9 / 5 : ℝ)) +
    16 * growthBase k ^ (-(77 / 100 : ℝ))
noncomputable def cubicFineError (k r : ℝ) : ℝ :=
  inverseFourthMajorant (52 * derivativeMajorant) / 12 * growthBase k ^ (-(9 / 5 : ℝ)) +
    16 / r ^ 2 * growthBase k ^ (1 - 3 * goodExponent)
namespace RescaledPath
lemma Admissible.reciprocal_denominator {P : RescaledPath} (hP : P.Admissible) (x : ℝ) :
    phaseReciprocal P.phase P.quotient (1 / (2 * Real.pi * P.k)) x =
      1 / (P.ratio ^ 2 * P.denominator x) := by
  rw [hP.denominator_model]
  unfold phaseReciprocal slowDenominatorModel
  congr 1
  have hr := hP.ratio_bounds.1.ne'
  field_simp [hr]

lemma Admissible.reciprocal_eq {P : RescaledPath} (hP : P.Admissible) (x : ℝ) :
    phaseReciprocal P.phase P.quotient (1 / (2 * Real.pi * P.k)) x =
      localReciprocalTerm P.k P.q₀ P.θ P.L (P.sign * x) P.j := by
  have hs : P.sign ^ 2 = 1 := by nlinarith [sq_abs P.sign, hP.2.2.1]
  have hd : deriv P.phase x = P.sign * rescaledD₁ P.k P.q₀ P.θ P.L (P.sign*x) P.j := by
    rw [← iteratedDeriv_one, phase_iteratedDeriv _ (by norm_num)]
    rw [iteratedDeriv_one, pow_one, (hasDerivAt_rescaledOrbit _ _ _ _ _ _).deriv]
  unfold phaseReciprocal localReciprocalTerm
  rw [hd, mul_pow, hs, one_mul]
  simp only [phase, centerPhase_cos, rescaledOrbit, quotient]
  congr 1
  ring
end RescaledPath

lemma fine_cubic_error_tendsto {ι : Type*} {l : Filter ι} (k r : ι → ℝ)
    (hk : Tendsto k l atTop) {a : ℝ} (ha : a ≠ 0) (hr : Tendsto r l (nhds a)) :
    Tendsto (fun n => cubicFineError (k n) (r n) / (1 / (2 * Real.pi * k n))) l (nhds 0) := by
  have ht := power_times_parameter_tendsto k hk (1-3*goodExponent) 1 (by norm_num [goodExponent])
  simp only [one_mul] at ht
  have hs := power_times_parameter_tendsto k hk (-(9/5))
    (inverseFourthMajorant (52 * derivativeMajorant) / 12) (by norm_num)
  have hcoeff := (tendsto_const_nhds (x := (16 : ℝ))).div (hr.pow 2) (pow_ne_zero _ ha)
  convert! hs.add (hcoeff.mul ht) using 1
  · ext n
    simp only [cubicFineError, one_div, div_inv_eq_mul, Pi.div_apply]
    ring
  · simp only [mul_zero, add_zero]

lemma paired_paths_scarcity {ι : Type*} (U : Ultrafilter ι)
    (P₁ P₂ : ι → RescaledPath) (h₁ : ∀ n, (P₁ n).Admissible) (h₂ : ∀ n, (P₂ n).Admissible)
    (hK : ∀ n, (P₂ n).k = (P₁ n).k) (hfast : ∀ n, (P₁ n).ratio = 1)
    (hk : Tendsto (fun n => (P₁ n).k) U atTop)
    (A : ι → Set ℝ) (F : Set ℝ) (hF : IsCompact F) (hA : ∀ n, A n ⊆ Icc (-1 : ℝ) 1)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ A n) ∧ Tendsto y U (nhds x))
    (p₀ p₁ : ι → Polynomial ℝ) (hp₀ : ∀ n, (p₀ n).natDegree ≤ 3) (hp₁ : ∀ n, (p₁ n).natDegree ≤ 3)
    (hval₀ : ∀ᶠ n in (U : Filter ι), ∀ x ∈ A n,
      |(p₀ n).eval x - (phaseReciprocal (P₁ n).phase (P₁ n).quotient (1/(2*Real.pi*(P₁ n).k)) x +
      phaseReciprocal (P₂ n).phase (P₂ n).quotient (1/(2*Real.pi*(P₁ n).k)) x)| ≤ cubicError (P₁ n).k)
    (hval₁ : ∀ᶠ n in (U : Filter ι), ∀ x ∈ A n,
      |(p₁ n).eval x - (phaseReciprocal (P₁ n).phase (P₁ n).quotient (1/(2*Real.pi*(P₁ n).k)) x +
      phaseReciprocal (P₂ n).phase (P₂ n).quotient (1/(2*Real.pi*(P₁ n).k)) x)| ≤ cubicFineError (P₁ n).k (P₂ n).ratio) :
    volume F = 0 := by
  have hk₂ : Tendsto (fun n => (P₂ n).k) U atTop := hk.congr (fun n => (hK n).symm)
  obtain ⟨z₁,_,hz₁⟩ := ultrafilter_bounded_limit U (fun n => (P₁ n).phase 0)
    (Eventually.of_forall fun n => (P₁ n).phase_zero_bounds)
  obtain ⟨z₂,_,hz₂⟩ := ultrafilter_bounded_limit U (fun n => (P₂ n).phase 0)
    (Eventually.of_forall fun n => (P₂ n).phase_zero_bounds)
  obtain ⟨b₁,hb₁,hdb₁⟩ := ultrafilter_bounded_limit U (fun n => deriv (P₁ n).phase 0)
    (Eventually.of_forall fun n => abs_le.mp ((h₁ n).abs_phase_deriv_zero.le.trans (h₁ n).ratio_bounds.2))
  obtain ⟨b₂,hb₂,hdb₂⟩ := ultrafilter_bounded_limit U (fun n => deriv (P₂ n).phase 0)
    (Eventually.of_forall fun n => abs_le.mp ((h₂ n).abs_phase_deriv_zero.le.trans (h₂ n).ratio_bounds.2))
  have hbabs : |b₁| = 1 := by
    apply tendsto_nhds_unique hdb₁.abs
    convert tendsto_const_nhds (x := (1:ℝ)) using 1
    ext n
    exact (h₁ n).abs_phase_deriv_zero.trans (hfast n)
  have hbne : b₁ ≠ 0 := by intro hz; simp [hz] at hbabs
  have hr₂ : Tendsto (fun n => (P₂ n).ratio) U (nhds |b₂|) := by
    convert hdb₂.abs using 1
    ext n
    exact (h₂ n).abs_phase_deriv_zero.symm
  have hphase₁ := RescaledPath.phase_moving_tendsto P₁ h₁ hk z₁ b₁ hz₁ hdb₁
  have hphase₂ := RescaledPath.phase_moving_tendsto P₂ h₂ hk₂ z₂ b₂ hz₂ hdb₂
  by_cases hbz : b₂ = 0
  · have hrs : Tendsto (fun n => (P₂ n).ratio) U (nhds 0) := by simpa only [hbz, abs_zero] using hr₂
    apply vanishing_slope_scarcity U A F hF p₀ hp₀
      (fun n => phaseReciprocal (P₁ n).phase (P₁ n).quotient (1/(2*Real.pi*(P₁ n).k)))
      (fun n => (P₂ n).denominator) (fun n => (P₂ n).ratio) (fun n => cubicError (P₁ n).k)
      z₁ b₁ (1024 * (640002 + 104 * derivativeMajorant)) hbne (by
        have := derivativeMajorant_pos; positivity) hA happrox
      (tendsto_cubic_relation_error.comp hk) _ _
      (Eventually.of_forall fun n => (h₂ n).ratio_bounds.1) hrs
      (Eventually.of_forall fun n => (h₂ n).analytic_denominator) _
      (RescaledPath.denominator_nonzero_slope P₂ h₂ hk₂)
    · filter_upwards [hval₀] with n hn x hx
      simpa only [← (h₂ n).reciprocal_denominator x, hK n] using hn x hx
    · intro x hx hc y hy hyr
      have hyy : ∀ n, |y n| ≤ 1 := fun n => abs_le.mpr (hA n (hy n))
      obtain ⟨hq,hd⟩ := hphase₁ x y hyy hyr
      have hh := phaseReciprocal_tendsto (fun n => (P₁ n).phase) (fun n => (P₁ n).quotient)
        (fun n => 1/(2*Real.pi*(P₁ n).k)) y (z₁+b₁*x) b₁ hbne hc hq hd
        (RescaledPath.quotient_moving_tendsto P₁ h₁ hk y hyy) (RescaledPath.parameter_inverse_tendsto P₁ hk)
      simpa only [show b₁ ^ 2 = 1 by nlinarith [sq_abs b₁], one_mul] using hh
    · exact Eventually.of_forall fun n i hi x hx => (h₂ n).denominator_derivative_bound (abs_le.mpr hx) hi.2
  · apply positive_slope_scarcity U A F hF p₁ hp₁
      (fun n => (P₁ n).phase) (fun n => (P₂ n).phase)
      (fun n => (P₁ n).quotient) (fun n => (P₂ n).quotient)
      (fun n => 1/(2*Real.pi*(P₁ n).k)) (fun n => cubicFineError (P₁ n).k (P₂ n).ratio)
      (fun n => 512 * derivativeMajorant * growthBase (P₁ n).k ^ (1-3*goodExponent))
      z₁ z₂ b₁ b₂ hbne hbz (by rw [hbabs]; exact abs_le.mpr hb₂) hA
      (Eventually.of_forall fun n => by have := (h₁ n).1; positivity)
      (RescaledPath.parameter_inverse_tendsto P₁ hk)
      (fine_cubic_error_tendsto _ _ hk (abs_ne_zero.mpr hbz) hr₂) _
      (Eventually.of_forall fun n => ⟨(P₁ n).analytic_phase.mono (subset_univ _), (P₂ n).analytic_phase.mono (subset_univ _)⟩)
      (RescaledPath.curvature_tendsto P₁ h₁ hk) (RescaledPath.curvature_tendsto P₂ h₂ hk₂) _ _ _ hval₁ happrox
    · simpa only [one_div, div_inv_eq_mul] using power_times_parameter_tendsto (fun n => (P₁ n).k) hk
        (1-3*goodExponent) (512*derivativeMajorant) (by norm_num [goodExponent])
    · exact Eventually.of_forall fun n => ⟨by
        have := derivativeMajorant_pos
        have := growthBase_ge_four (P₁ n).k (by linarith [(h₁ n).1]); positivity,
        fun x hx => ⟨by convert! (h₁ n).phase_derivative_bound_coarse (abs_le.mpr hx) (i:=3) (by norm_num) (by norm_num) using 1,
        by convert! (h₂ n).phase_derivative_bound_coarse (abs_le.mpr hx) (i:=3) (by norm_num) (by norm_num) using 1 ; rw [hK n] ; norm_num only [Nat.cast_ofNat]⟩⟩
    · intro x y hy hyr
      exact ⟨(hphase₁ x y hy hyr).1, (hphase₂ x y hy hyr).1, (hphase₁ x y hy hyr).2, (hphase₂ x y hy hyr).2⟩
    · intro y hy
      exact ⟨RescaledPath.quotient_moving_tendsto P₁ h₁ hk y hy, RescaledPath.quotient_moving_tendsto P₂ h₂ hk₂ y hy⟩
structure LocalConfiguration where
  k : ℝ
  q₀ : ℝ
  θ : ℝ
  jm : ℕ
  jp : ℕ
namespace LocalConfiguration
noncomputable def scale (C : LocalConfiguration) : ℝ := matchedScale C.k C.q₀ C.θ C.jm C.jp
noncomputable def left (C : LocalConfiguration) : RescaledPath := ⟨C.k, C.q₀, C.θ, C.scale, 1, C.jm⟩
noncomputable def right (C : LocalConfiguration) : RescaledPath := ⟨C.k, C.q₀, phi C.k C.q₀ - C.θ, C.scale, -1, C.jp⟩
noncomputable def fast (C : LocalConfiguration) : RescaledPath :=
  if C.right.size ≤ C.left.size then C.left else C.right
noncomputable def slow (C : LocalConfiguration) : RescaledPath :=
  if C.right.size ≤ C.left.size then C.right else C.left
def successful (C : LocalConfiguration) : Set ℝ := localSuccessfulSet C.k C.q₀ C.θ C.jm C.jp
noncomputable def reciprocalSum (C : LocalConfiguration) (x : ℝ) : ℝ :=
  localReciprocalTerm C.k C.q₀ C.θ C.scale x C.jm +
    localReciprocalTerm C.k C.q₀ (phi C.k C.q₀ - C.θ) C.scale (-x) C.jp
def Valid (C : LocalConfiguration) : Prop :=
  1 ≤ C.k ∧ HigherControl C.k ∧ growthBase C.k ^ (-(47/100 : ℝ)) ≤ 1/2 ∧
    CommonGood C.k C.q₀ C.θ C.jm C.jp ∧ MatchedLogs C.k C.q₀ C.θ C.jm C.jp
lemma Valid.left_admissible {C : LocalConfiguration} (h : C.Valid) : C.left.Admissible := by
  refine ⟨h.1, h.2.1, by norm_num [left], ?_, ?_⟩
  · exact le_max_left _ _
  · obtain ⟨b, hm, hp⟩ := h.2.2.2.1
    exact ⟨b,hm⟩
lemma Valid.right_admissible {C : LocalConfiguration} (h : C.Valid) : C.right.Admissible := by
  refine ⟨h.1, h.2.1, by norm_num [right], ?_, ?_⟩
  · exact le_max_right _ _
  · obtain ⟨b, hm, hp⟩ := h.2.2.2.1
    exact ⟨potential C.k C.q₀ - b,hp⟩
lemma Valid.fast_admissible {C : LocalConfiguration} (h : C.Valid) : C.fast.Admissible := by
  unfold fast; split <;> first | exact h.left_admissible | exact h.right_admissible
lemma Valid.slow_admissible {C : LocalConfiguration} (h : C.Valid) : C.slow.Admissible := by
  unfold slow; split <;> first | exact h.left_admissible | exact h.right_admissible
lemma fast_parameter (C : LocalConfiguration) : C.fast.k = C.k := by unfold fast; split <;> rfl
lemma slow_parameter (C : LocalConfiguration) : C.slow.k = C.k := by unfold slow; split <;> rfl
lemma Valid.scale_pos {C : LocalConfiguration} (h : C.Valid) : 0 < C.scale := h.2.2.2.1.scale_pos (by linarith [h.1])
lemma Valid.fast_ratio {C : LocalConfiguration} (h : C.Valid) : C.fast.ratio = 1 := by
  have hm : C.scale = max C.left.size C.right.size := rfl
  unfold fast
  split
  · rename_i hc
    change C.left.size / C.scale = 1
    rw [hm, max_eq_left hc, div_self h.left_admissible.size_pos.ne']
  · rename_i hc
    change C.right.size / C.scale = 1
    rw [hm, max_eq_right (le_of_not_ge hc), div_self h.right_admissible.size_pos.ne']
lemma Valid.slow_min {C : LocalConfiguration} (h : C.Valid) :
    C.slow.ratio * C.scale = min C.left.size C.right.size := by
  unfold slow
  split
  · rename_i hc
    change C.right.size / C.scale * C.scale = _
    rw [div_mul_cancel₀ _ h.scale_pos.ne', min_eq_right hc]
  · rename_i hc
    change C.left.size / C.scale * C.scale = _
    rw [div_mul_cancel₀ _ h.scale_pos.ne', min_eq_left (le_of_not_ge hc)]
lemma Valid.reciprocalSum {C : LocalConfiguration} (h : C.Valid) (x : ℝ) :
    C.reciprocalSum x = phaseReciprocal C.fast.phase C.fast.quotient (1/(2*Real.pi*C.k)) x +
      phaseReciprocal C.slow.phase C.slow.quotient (1/(2*Real.pi*C.k)) x := by
  have hl := h.left_admissible.reciprocal_eq x
  have hr := h.right_admissible.reciprocal_eq x
  simp only [left, right, one_mul, neg_one_mul] at hl hr
  unfold fast slow
  split <;> dsimp only [left, right] <;> rw [hl, hr]
  · rfl
  · exact add_comm _ _
lemma Valid.cubic_relation {C : LocalConfiguration} (h : C.Valid) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 3 ∧ ∀ x ∈ C.successful,
      |p.eval x - C.reciprocalSum x| ≤ cubicError C.k :=
  h.2.2.2.1.cubic_reciprocal_relation (by linarith [h.1]) h.2.1 h.2.2.1 h.2.2.2.2
lemma Valid.fine_cubic_relation {C : LocalConfiguration} (h : C.Valid) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 3 ∧ ∀ x ∈ C.successful,
      |p.eval x - C.reciprocalSum x| ≤ cubicFineError C.k C.slow.ratio := by
  apply h.2.2.2.1.cubic_reciprocal_relation_ratio (by linarith [h.1]) h.2.1 h.2.2.1 h.slow_admissible.ratio_bounds.1
  exact h.slow_min.le
lemma successful_subset (C : LocalConfiguration) : C.successful ⊆ Icc (-1 : ℝ) 1 := fun _ hx => hx.1
lemma successful_nonempty {C : LocalConfiguration} (h : C.Valid) : C.successful.Nonempty := by
  refine ⟨0, by norm_num, ?_⟩
  simpa only [zero_div, add_zero] using h.2.2.2.1
lemma limit_null {ι : Type*} (U : Ultrafilter ι)
    (C : ι → LocalConfiguration) (hC : ∀ n, (C n).Valid)
    (hk : Tendsto (fun n => (C n).k) U atTop)
    (F : Set ℝ) (hF : IsCompact F)
    (happrox : ∀ x ∈ F, ∃ y : ι → ℝ, (∀ n, y n ∈ (C n).successful) ∧ Tendsto y U (nhds x)) :
    volume F = 0 := by
  choose p₀ hp₀ hval₀ using fun n => (hC n).cubic_relation
  choose p₁ hp₁ hval₁ using fun n => (hC n).fine_cubic_relation
  apply paired_paths_scarcity U (fun n => (C n).fast) (fun n => (C n).slow)
    (fun n => (hC n).fast_admissible) (fun n => (hC n).slow_admissible)
    (fun n => by rw [slow_parameter, fast_parameter]) (fun n => (hC n).fast_ratio)
    (by simpa only [fast_parameter] using hk)
    (fun n => (C n).successful) F hF (fun n => (C n).successful_subset) happrox p₀ p₁ hp₀ hp₁
  · exact Eventually.of_forall fun n x hx => by
      simpa only [fast_parameter, ← (hC n).reciprocalSum x] using hval₀ n x hx
  · exact Eventually.of_forall fun n x hx => by
      simpa only [fast_parameter, ← (hC n).reciprocalSum x] using hval₁ n x hx
end LocalConfiguration
end StandardMapEntropy
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace StandardMapEntropy
namespace LocalConfiguration
lemma uniform_thick_scarcity (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℝ, ∀ C : LocalConfiguration, C.Valid → k₀ ≤ C.k →
      volume {x : ℝ | ∃ y ∈ C.successful, dist x y < δ} ≤ ENNReal.ofReal η := by
  classical
  by_contra hf
  push Not at hf
  have hex (n : ℕ) := hf (1 / ((n : ℝ)+1)) (by positivity) (n : ℝ)
  choose C hC hk hbad using hex
  let K : ℕ → TopologicalSpace.NonemptyCompacts ℝ := fun n =>
    ⟨⟨closure (C n).successful,
      isCompact_Icc.of_isClosed_subset isClosed_closure
        (closure_minimal (C n).successful_subset isClosed_Icc)⟩,
      (successful_nonempty (hC n)).closure⟩
  have hKbound : ∀ n, (K n : Set ℝ) ⊆ Icc (-1 : ℝ) 1 := fun n =>
    closure_minimal (C n).successful_subset isClosed_Icc
  obtain ⟨F,hF,φ,hφ,hconv⟩ := compact_sets_subsequence K hKbound
  have hparam : Tendsto (fun n => (C n).k) atTop atTop :=
    tendsto_atTop_mono hk tendsto_natCast_atTop_atTop
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hnull : volume (F : Set ℝ) = 0 := by
    apply limit_null U (C ∘ φ) (fun n => hC (φ n)) ((hparam.comp hφ.tendsto_atTop).mono_left hU)
      (F : Set ℝ) F.isCompact
    intro x hx
    obtain ⟨y, hy, hylim⟩ := successful_points_approximation (fun n => (C (φ n)).successful)
      (K ∘ φ) F (fun _ => rfl) hconv hx
    exact ⟨y,hy,hylim.mono_left hU⟩
  have hlim := neighborhoods_null_limit (K ∘ φ) F hconv hnull (fun n => 1/((φ n : ℝ)+1))
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hle : ENNReal.ofReal η ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n => by
    apply (hbad (φ n)).le.trans
    apply measure_mono
    rintro x ⟨y,hy,hxy⟩
    exact ⟨y,subset_closure hy,hxy⟩)
  exact (ENNReal.ofReal_pos.mpr hη).not_ge hle
end LocalConfiguration

theorem local_scarcity : LocalScarcityObligation := by
  intro η hη
  obtain ⟨δ,hδ,k₀,hscarce⟩ := LocalConfiguration.uniform_thick_scarcity η hη
  obtain ⟨B,hB⟩ := (eventually_HigherControl.and eventually_chain_ratio_small).exists_forall_of_atTop
  let K₀ := max 1 (max k₀ B)
  refine ⟨δ,hδ,growthBase K₀,?_⟩
  intro k hk hM q₀ θ jm jp hg hl
  have hk₀ : K₀ ≤ k := by
    unfold growthBase at hM
    nlinarith [Real.pi_pos]
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk₀
  have hkk : k₀ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk₀)
  have hkB : B ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk₀)
  let C : LocalConfiguration := ⟨k,q₀,θ,jm,jp⟩
  exact hscarce C ⟨hk1,(hB k hkB).1,(hB k hkB).2,hg,hl⟩ hkk
end StandardMapEntropy

end OAI
