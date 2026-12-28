/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.RescaledDerivatives

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace StandardMapEntropy
open scoped Matrix.Norms.Operator

open Filter
open scoped Topology

lemma vandermonde_continuous (d : ℕ) :
    Continuous (fun x : Fin d → ℝ => Matrix.vandermonde x) := by
  unfold Matrix.vandermonde
  fun_prop

lemma coefficients_tendsto_of_values {d : ℕ}
    (x : ℕ → Fin d → ℝ) (c : ℕ → Fin d → ℝ) (x₀ y : Fin d → ℝ)
    (hx : Tendsto x atTop (nhds x₀)) (hi : Function.Injective x₀)
    (hy : Tendsto (fun n => (Matrix.vandermonde (x n)).mulVec (c n)) atTop (nhds y)) :
    Tendsto c atTop (nhds ((Matrix.vandermonde x₀)⁻¹.mulVec y)) := by
  let V := fun n => Matrix.vandermonde (x n)
  let A := Matrix.vandermonde x₀
  have hdet : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  have hV : Tendsto V atTop (nhds A) := (vandermonde_continuous d).continuousAt.tendsto.comp hx
  have hInv : Tendsto (fun n => (V n)⁻¹) atTop (nhds A⁻¹) := by
    have hh : ContinuousAt Ring.inverse A.det := by
      have he : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
      rw [he]
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv A hh).tendsto.comp hV
  have hdetN : ∀ᶠ n in atTop, (V n).det ≠ 0 :=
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

noncomputable def coefficientPolynomial {d : ℕ} (c : Fin d → ℝ) : Polynomial ℝ :=
  ∑ i : Fin d, Polynomial.monomial i.val (c i)

lemma coefficientPolynomial_eval {d : ℕ} (c : Fin d → ℝ) (x : ℝ) :
    (coefficientPolynomial c).eval x = ∑ i : Fin d, c i * x ^ i.val := by
  simp only [coefficientPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

lemma coefficientPolynomial_reconstruct {d : ℕ} (p : Polynomial ℝ) (hp : p.natDegree < d) :
    coefficientPolynomial (fun i : Fin d => p.coeff i) = p := by
  unfold coefficientPolynomial
  rw [show (∑ i : Fin d, Polynomial.monomial i.val (p.coeff i.val)) =
      ∑ i ∈ Finset.range d, Polynomial.monomial i (p.coeff i) by
    exact Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (p.coeff i)) d]
  exact (p.as_sum_range' d hp).symm

lemma coefficientPolynomial_degree {d : ℕ} (c : Fin (d + 1) → ℝ) :
    (coefficientPolynomial c).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

lemma coefficientPolynomial_vandermonde {d : ℕ} (c x : Fin d → ℝ) :
    (Matrix.vandermonde x).mulVec c = fun i => (coefficientPolynomial c).eval (x i) := by
  ext i
  simp only [coefficientPolynomial_eval, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

lemma continuous_coefficientPolynomial_eval (d : ℕ) :
    Continuous (fun q : (Fin d → ℝ) × ℝ => (coefficientPolynomial q.1).eval q.2) := by
  simp only [coefficientPolynomial_eval]
  fun_prop

lemma polynomial_extraction {d : ℕ} (S : ℕ → Set ℝ) (F : Set ℝ)
    (hF : F.Infinite) (p : ℕ → Polynomial ℝ) (hp : ∀ n, (p n).natDegree < d + 1)
    (g : ℝ → ℝ)
    (happrox : ∀ x ∈ F, ∃ y : ℕ → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y atTop (nhds x))
    (hvalues : ∀ x ∈ F, ∀ y : ℕ → ℝ, (∀ n, y n ∈ S n) → Tendsto y atTop (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) atTop (nhds (g x))) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ x ∈ F, P.eval x = g x := by
  classical
  let z : Fin (d + 1) → ℝ := fun i => (hF.natEmbedding F i.val).val
  have hz : ∀ i, z i ∈ F := fun i => (hF.natEmbedding F i.val).property
  have hi : Function.Injective z := by
    intro i j hij
    exact Fin.ext ((hF.natEmbedding F).injective (Subtype.ext hij))
  choose y hy hyn using fun i => happrox (z i) (hz i)
  let c : ℕ → Fin (d + 1) → ℝ := fun n i => (p n).coeff i
  have hrec (n : ℕ) : coefficientPolynomial (c n) = p n :=
    coefficientPolynomial_reconstruct _ (hp n)
  have hyvec : Tendsto (fun n i => y i n) atTop (nhds z) :=
    tendsto_pi_nhds.mpr hyn
  have hv : Tendsto (fun n => (Matrix.vandermonde (fun i => y i n)).mulVec (c n)) atTop
      (nhds (fun i => g (z i))) := by
    simp_rw [coefficientPolynomial_vandermonde, hrec]
    exact tendsto_pi_nhds.mpr (fun i => hvalues (z i) (hz i) (y i) (hy i) (hyn i))
  have hc := coefficients_tendsto_of_values (fun n i => y i n) c z (fun i => g (z i)) hyvec hi hv
  let c₀ := (Matrix.vandermonde z)⁻¹.mulVec (fun i => g (z i))
  refine ⟨coefficientPolynomial c₀, coefficientPolynomial_degree c₀, ?_⟩
  intro x hx
  obtain ⟨v, hv, hvlim⟩ := happrox x hx
  have hlim := (continuous_coefficientPolynomial_eval (d + 1)).continuousAt.tendsto.comp
    (hc.prodMk_nhds hvlim)
  have hlim' : Tendsto (fun n => (p n).eval (v n)) atTop
      (nhds ((coefficientPolynomial c₀).eval x)) := by
    change Tendsto (fun n => (coefficientPolynomial (c n)).eval (v n)) atTop
      (nhds ((coefficientPolynomial c₀).eval x)) at hlim
    simpa only [hrec] using hlim
  exact tendsto_nhds_unique hlim' (hvalues x hx v hv hvlim)

open Metric

lemma compact_sets_subsequence (K : ℕ → TopologicalSpace.NonemptyCompacts ℝ)
    (hK : ∀ n, (K n : Set ℝ) ⊆ Icc (-1) 1) :
    ∃ F : TopologicalSpace.NonemptyCompacts ℝ, (F : Set ℝ) ⊆ Icc (-1) 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (K ∘ φ) atTop (nhds F) := by
  exact (TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).tendsto_subseq hK

lemma neighborhoods_null_limit (K : ℕ → TopologicalSpace.NonemptyCompacts ℝ)
    (F : TopologicalSpace.NonemptyCompacts ℝ) (hK : Tendsto K atTop (nhds F))
    (hF : volume (F : Set ℝ) = 0) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n => volume {x : ℝ | ∃ y ∈ (K n : Set ℝ), dist x y < δ n}) atTop (nhds 0) := by
  have hD : Tendsto (fun n => dist (K n) F) atTop (nhds 0) := by
    simpa only [dist_self] using hK.dist (tendsto_const_nhds (x := F))
  have hm := (tendsto_measure_cthickening_of_isCompact (μ := volume) F.isCompact).comp
    (by simpa only [zero_add] using hδ.add hD)
  simp only [hF] at hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
  · intro n
    exact bot_le
  · intro n
    apply measure_mono
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hdist⟩ := F.isCompact.exists_infDist_eq_dist F.nonempty y
    have hfinite : hausdorffEDist (K n : Set ℝ) (F : Set ℝ) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (K n).nonempty F.nonempty
        (K n).isCompact.isBounded F.isCompact.isBounded
    have hh := infDist_le_hausdorffDist_of_mem hy hfinite
    rw [hdist, ← TopologicalSpace.NonemptyCompacts.dist_eq] at hh
    exact mem_cthickening_of_dist_le x z _ _ hz
      ((dist_triangle x y z).trans (add_le_add hxy.le hh))

lemma successful_points_approximation (S : ℕ → Set ℝ)
    (K : ℕ → TopologicalSpace.NonemptyCompacts ℝ)
    (F : TopologicalSpace.NonemptyCompacts ℝ)
    (hcl : ∀ n, closure (S n) = (K n : Set ℝ))
    (hK : Tendsto K atTop (nhds F)) {x : ℝ} (hx : x ∈ (F : Set ℝ)) :
    ∃ y : ℕ → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y atTop (nhds x) := by
  classical
  have hnon (n : ℕ) : (S n).Nonempty := by
    apply closure_nonempty_iff.mp
    rw [hcl n]
    exact (K n).nonempty
  have hv (n : ℕ) : ∃ y ∈ S n, dist x y < infDist x (S n) + 1 / ((n : ℝ) + 1) := by
    apply (infDist_lt_iff (hnon n)).mp
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  choose y hy hd using hv
  refine ⟨y, hy, ?_⟩
  have hdist : Tendsto (fun n => infDist x (S n)) atTop (nhds 0) := by
    have hh := ((TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const x).continuous.tendsto F).comp hK
    simp only [infDist_zero_of_mem hx] at hh
    have he : (fun n => infDist x (S n)) = fun n => infDist x (K n : Set ℝ) := by
      funext n
      rw [← infDist_closure, hcl n]
    rwa [he]
  have hlim : Tendsto (fun n => dist (y n) x) atTop (nhds 0) := by
    apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (by simpa using hdist.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [dist_comm]
    simpa only [one_div] using (hd n).le
  exact tendsto_iff_dist_tendsto_zero.mpr hlim

lemma CommonGood.scale_pos {k q₀ θ : ℝ} {jm jp : ℕ}
    (hg : CommonGood k q₀ θ jm jp) (hk : 0 ≤ k) :
    0 < matchedScale k q₀ θ jm jp := by
  obtain ⟨b, hm, _⟩ := hg
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  exact (abs_pos.mpr (hm.t_ne_zero hM)).trans_le (le_max_left _ _)

lemma CommonGood.boundary_sum_error {k q₀ θ : ℝ} {jm jp : ℕ}
    (hg : CommonGood k q₀ θ jm jp) (hk : 0 ≤ k) :
    |potential k q₀ -
      (boundaryValue (orbitCoefficient k q₀ θ) jm +
       boundaryValue (orbitCoefficient k q₀ (phi k q₀ - θ)) jp +
       1 / (tSolution (orbitCoefficient k q₀ θ) jm *
         tSolution (orbitCoefficient k q₀ θ) (jm + 1)) +
       1 / (tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp *
         tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) (jp + 1)))| ≤
      2 / ((growthBase k ^ goodExponent) ^ (3 : ℕ) *
        |tSolution (orbitCoefficient k q₀ θ) jm| ^ 2) +
      2 / ((growthBase k ^ goodExponent) ^ (3 : ℕ) *
        |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp| ^ 2) := by
  obtain ⟨b, hm, hp⟩ := hg
  have hM : 2 ≤ growthBase k := (by norm_num : (2 : ℝ) ≤ 4).trans (growthBase_ge_four k hk)
  have e₁ := hm.boundary_expansion_error hM
  have e₂ := hp.boundary_expansion_error hM
  calc
    _ = |(b - (boundaryValue (orbitCoefficient k q₀ θ) jm +
        1 / (tSolution (orbitCoefficient k q₀ θ) jm *
          tSolution (orbitCoefficient k q₀ θ) (jm + 1)))) +
        ((potential k q₀ - b) - (boundaryValue (orbitCoefficient k q₀ (phi k q₀ - θ)) jp +
        1 / (tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp *
          tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) (jp + 1))))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add e₁ e₂)

lemma matched_log_ratio {M A B : ℝ} (hM : 1 < M) (hA : 0 < A) (hB : 0 < B)
    (h : |Real.logb M A - Real.logb M B| ≤ 3 / 5) :
    M ^ (-(3 / 5 : ℝ)) * max A B ≤ min A B := by
  have ha := abs_le.mp h
  have h₁ := logb_growth M A B (-(3 / 5)) hM hA hB (by linarith)
  have h₂ := logb_growth M B A (-(3 / 5)) hM hB hA (by linarith)
  rcases le_total A B with hAB | hBA
  · simpa only [max_eq_right hAB, min_eq_left hAB] using h₂
  · simpa only [max_eq_left hBA, min_eq_right hBA] using h₁

lemma CommonGood.scale_ratio {k q₀ θ : ℝ} {jm jp : ℕ}
    (hg : CommonGood k q₀ θ jm jp) (hk : 0 ≤ k)
    (hl : MatchedLogs k q₀ θ jm jp) :
    growthBase k ^ (-(3 / 5 : ℝ)) * matchedScale k q₀ θ jm jp ≤
      min |tSolution (orbitCoefficient k q₀ θ) jm|
        |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp| := by
  obtain ⟨b, hm, hp⟩ := hg
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  unfold MatchedLogs pairLog at hl
  rw [hm.t_dominant hM, hp.t_dominant hM] at hl
  exact matched_log_ratio hM (abs_pos.mpr (hm.t_ne_zero hM))
    (abs_pos.mpr (hp.t_ne_zero hM)) hl

lemma cubic_scale_remainder {L l C e a h : ℝ}
    (hL : 0 < L) (hl : 0 < l) (hlL : l ≤ L) (hC : 0 ≤ C)
    (_he : 0 ≤ e) (ha : |a| = l / L) (hh : |h| ≤ 1)
    (hb : l ^ 2 * e ≤ C * |a * h| ^ 4 / 24) :
    L ^ 2 * e ≤ C / 24 := by
  have hr : 0 ≤ l / L := div_nonneg hl.le hL.le
  have hr₁ : l / L ≤ 1 := (div_le_one hL).mpr hlL
  have hp : (l / L) ^ 2 ≤ 1 := pow_le_one₀ hr hr₁
  have hhp : |h| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) hh
  have hb' : l ^ 2 * e ≤ C * (l / L) ^ 4 / 24 := by
    rw [abs_mul, mul_pow, ha] at hb
    exact hb.trans (by nlinarith [mul_nonneg hC (pow_nonneg hr 4)])
  have hs := mul_le_mul_of_nonneg_left hb' (show 0 ≤ L ^ 2 / l ^ 2 by positivity)
  have hid₁ : L ^ 2 / l ^ 2 * (l ^ 2 * e) = L ^ 2 * e := by field_simp
  have hid₂ : L ^ 2 / l ^ 2 * (C * (l / L) ^ 4 / 24) = C / 24 * (l / L) ^ 2 := by
    field_simp
  rw [hid₁, hid₂] at hs
  exact hs.trans (by nlinarith)

noncomputable def scaledTaylorPolynomial (f : ℝ → ℝ) (a : ℝ) : Polynomial ℝ :=
  (taylorPolynomialAtZero f 3).comp (Polynomial.C a * Polynomial.X)

lemma scaledTaylorPolynomial_degree (f : ℝ → ℝ) (a : ℝ) :
    (scaledTaylorPolynomial f a).natDegree ≤ 3 := by
  have hd : (Polynomial.C a * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  exact (Polynomial.natDegree_comp_le).trans
    ((Nat.mul_le_mul (taylorPolynomialAtZero_degree f 3) hd).trans (by norm_num))

lemma scaledTaylorPolynomial_eval (f : ℝ → ℝ) (a h : ℝ) :
    (scaledTaylorPolynomial f a).eval h = (taylorPolynomialAtZero f 3).eval (a * h) := by
  simp [scaledTaylorPolynomial]

lemma GoodIndex.scaled_boundary_taylor_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2)
    (L a h : ℝ) (hL : 0 < L)
    (hlL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    (ha : |a| = |tSolution (orbitCoefficient k q₀ θ) j| / L) (hh : |h| ≤ 1) :
    let l := |tSolution (orbitCoefficient k q₀ θ) j|
    let f := fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / l)) j
    L ^ 2 * |f (a * h) - (scaledTaylorPolynomial f a).eval h| ≤
      inverseFourthMajorant (52 * derivativeMajorant) * growthBase k ^ (-(14 / 5 : ℝ)) / 24 := by
  dsimp only
  rw [scaledTaylorPolynomial_eval]
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hl := abs_pos.mpr (hg.t_ne_zero hM)
  have ha₁ : |a| ≤ 1 := by rw [ha]; exact (div_le_one hL).mpr hlL
  apply cubic_scale_remainder hL hl hlL (by
    unfold inverseFourthMajorant derivativeMajorant; positivity) (abs_nonneg _) ha hh
  exact hg.boundary_taylor_bound hk hc hz (a * h) (by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans hh)

lemma potential_reciprocal_identity (k Q L t s u : ℝ) (hk : 0 < k)
    (hL : L ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (he : u = potential k Q * t - s) :
    (2 * Real.pi * k) * L ^ 2 / (t * u) =
      1 / ((t / L) ^ 2 * (Real.cos (2 * Real.pi * Q) + (2 - s / t) / (2 * Real.pi * k))) := by
  have hK : 2 * Real.pi * k ≠ 0 := by positivity
  have hd : Real.cos (2 * Real.pi * Q) + (2 - s / t) / (2 * Real.pi * k) =
      u / ((2 * Real.pi * k) * t) := by
    rw [he]
    unfold potential
    field_simp
    ring
  rw [hd]
  field_simp

lemma CommonGood.cubic_boundary_bound {k q₀ θ : ℝ} {jm jp : ℕ}
    (hg : CommonGood k q₀ θ jm jp) (hk : 0 ≤ k) (hc : HigherControl k)
    (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧ ∀ h : ℝ, |h| ≤ 1 →
      let L := matchedScale k q₀ θ jm jp
      |(2 * Real.pi * k) * L ^ 2 *
        (potential k q₀ - boundaryValue (orbitCoefficient k q₀ (θ + h / L)) jm -
          boundaryValue (orbitCoefficient k q₀ (phi k q₀ - (θ + h / L))) jp) - P.eval h| ≤
        (2 * Real.pi * k) * inverseFourthMajorant (52 * derivativeMajorant) *
          growthBase k ^ (-(14 / 5 : ℝ)) / 12 := by
  obtain ⟨b, hm, hp⟩ := hg
  let L := matchedScale k q₀ θ jm jp
  let lm := |tSolution (orbitCoefficient k q₀ θ) jm|
  let lp := |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp|
  let fm := fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / lm)) jm
  let fp := fun x => boundaryValue (orbitCoefficient k q₀ (phi k q₀ - θ + x / lp)) jp
  let Pm := scaledTaylorPolynomial fm (lm / L)
  let Pp := scaledTaylorPolynomial fp (-lp / L)
  let K := 2 * Real.pi * k
  let C := inverseFourthMajorant (52 * derivativeMajorant) * growthBase k ^ (-(14 / 5 : ℝ))
  refine ⟨Polynomial.C (K * L ^ 2) * (Polynomial.C (potential k q₀) - Pm - Pp), ?_, ?_⟩
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le _ (scaledTaylorPolynomial_degree fp (-lp / L))
    apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le (by simp) (scaledTaylorPolynomial_degree fm (lm / L))
  intro h hh
  have hL : 0 < L := CommonGood.scale_pos ⟨b, hm, hp⟩ hk
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hlm : 0 < lm := abs_pos.mpr (hm.t_ne_zero hM)
  have hlp : 0 < lp := abs_pos.mpr (hp.t_ne_zero hM)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have em := hm.scaled_boundary_taylor_bound hk hc hz L (lm / L) h hL
    (le_max_left _ _) (abs_of_nonneg (by positivity)) hh
  have ep := hp.scaled_boundary_taylor_bound hk hc hz L (-lp / L) h hL
    (le_max_right _ _) (by rw [abs_div, abs_neg, abs_of_pos hlp, abs_of_pos hL]) hh
  have h₁ : θ + (lm / L * h) / lm = θ + h / L := by field_simp
  have h₂ : phi k q₀ - θ + (-lp / L * h) / lp = phi k q₀ - (θ + h / L) := by
    field_simp
    ring
  change L ^ 2 * |fm (lm / L * h) - Pm.eval h| ≤ C / 24 at em
  change L ^ 2 * |fp (-lp / L * h) - Pp.eval h| ≤ C / 24 at ep
  have hev₁ : fm (lm / L * h) = boundaryValue (orbitCoefficient k q₀ (θ + h / L)) jm := by
    dsimp only [fm]; rw [h₁]
  have hev₂ : fp (-lp / L * h) =
      boundaryValue (orbitCoefficient k q₀ (phi k q₀ - (θ + h / L))) jp := by
    dsimp only [fp]; rw [h₂]
  dsimp only at ⊢
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
  have hR : (2 * Real.pi * k) * inverseFourthMajorant (52 * derivativeMajorant) *
      growthBase k ^ (-(14 / 5 : ℝ)) / 12 = K * C / 12 := by dsimp [K, C]; ring
  rw [hR]
  change |K * L ^ 2 * (potential k q₀ - _ - _) -
    K * L ^ 2 * (potential k q₀ - Pm.eval h - Pp.eval h)| ≤ K * C / 12
  rw [← hev₁, ← hev₂]
  have hid : K * L ^ 2 * (potential k q₀ - fm (lm / L * h) - fp (-lp / L * h)) -
      K * L ^ 2 * (potential k q₀ - Pm.eval h - Pp.eval h) =
      -(K * L ^ 2) * ((fm (lm / L * h) - Pm.eval h) +
        (fp (-lp / L * h) - Pp.eval h)) := by ring
  rw [hid, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hK (sq_nonneg _))]
  calc
    _ ≤ K * L ^ 2 * (|fm (lm / L * h) - Pm.eval h| +
        |fp (-lp / L * h) - Pp.eval h|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hK (sq_nonneg _))
    _ ≤ K * C / 12 := by nlinarith [mul_le_mul_of_nonneg_left em hK,
      mul_le_mul_of_nonneg_left ep hK]

lemma scaled_positive_reciprocal_bound {K L q r t : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) (hq : 0 < q) (hr : 0 < r)
    (ht : r * L / 2 ≤ |t|) :
    K * L ^ 2 * (2 / (q ^ 3 * |t| ^ 2)) ≤ 8 * K / (q ^ 3 * r ^ 2) := by
  have htp : 0 < |t| := (by positivity : 0 < r * L / 2).trans_le ht
  have hh : L / |t| ≤ 2 / r := by
    apply (div_le_div_iff₀ htp hr).mpr
    nlinarith only [ht]
  have hs : (L / |t|) ^ 2 ≤ (2 / r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hh 2
  calc
    _ = (2 * K / q ^ 3) * (L / |t|) ^ 2 := by field_simp
    _ ≤ (2 * K / q ^ 3) * (2 / r) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp; ring

lemma fourth_error_power (M : ℝ) (hM : 0 < M) :
    M * M ^ (-(14 / 5 : ℝ)) = M ^ (-(9 / 5 : ℝ)) := by
  rw [show -(9 / 5 : ℝ) = 1 + -(14 / 5 : ℝ) by norm_num,
    Real.rpow_add hM, Real.rpow_one]

lemma matched_error_power (M : ℝ) (hM : 0 < M) :
    M / ((M ^ goodExponent) ^ (3 : ℕ) * (M ^ (-(3 / 5 : ℝ))) ^ (2 : ℕ)) =
      M ^ (-(77 / 100 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hM.le, ← Real.rpow_add hM]
  conv_lhs => lhs; rw [← Real.rpow_one M]
  rw [← Real.rpow_sub hM]
  norm_num [goodExponent]

lemma CommonGood.cubic_successful_bound {k q₀ θ : ℝ} {jm jp : ℕ}
    (hg : CommonGood k q₀ θ jm jp) (hk : 0 ≤ k) (hc : HigherControl k)
    (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2)
    (hl : MatchedLogs k q₀ θ jm jp) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧ ∀ h ∈ localSuccessfulSet k q₀ θ jm jp,
      let L := matchedScale k q₀ θ jm jp
      let v₁ := orbitCoefficient k q₀ (θ + h / L)
      let v₂ := orbitCoefficient k q₀ (phi k q₀ - (θ + h / L))
      |P.eval h - ((2 * Real.pi * k) * L ^ 2 / (tSolution v₁ jm * tSolution v₁ (jm + 1)) +
        (2 * Real.pi * k) * L ^ 2 / (tSolution v₂ jp * tSolution v₂ (jp + 1)))| ≤
        inverseFourthMajorant (52 * derivativeMajorant) / 12 *
          growthBase k ^ (-(9 / 5 : ℝ)) + 16 * growthBase k ^ (-(77 / 100 : ℝ)) := by
  obtain ⟨P, hP, hPb⟩ := hg.cubic_boundary_bound hk hc hz
  refine ⟨P, hP, ?_⟩
  intro h hh
  obtain ⟨hhI, hgh⟩ := hh
  have hh₁ : |h| ≤ 1 := abs_le.mpr hhI
  let M := growthBase k
  let K := 2 * Real.pi * k
  let L := matchedScale k q₀ θ jm jp
  let lm := |tSolution (orbitCoefficient k q₀ θ) jm|
  let lp := |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp|
  let vm := orbitCoefficient k q₀ (θ + h / L)
  let vp := orbitCoefficient k q₀ (phi k q₀ - (θ + h / L))
  let r := M ^ (-(3 / 5 : ℝ))
  let q := M ^ goodExponent
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (growthBase_ge_four k hk)
  have hM₁ : 1 < M := lt_of_lt_of_le (by norm_num) (growthBase_ge_four k hk)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKM : K ≤ M := by dsimp [K, M, growthBase]; linarith
  have hL : 0 < L := hg.scale_pos hk
  have hr : 0 < r := Real.rpow_pos_of_pos hM _
  have hq : 0 < q := Real.rpow_pos_of_pos hM _
  have hmin := hg.scale_ratio hk hl
  change r * L ≤ min lm lp at hmin
  obtain ⟨b, hgm, hgp⟩ := hg
  have hlm : 0 < lm := abs_pos.mpr (hgm.t_ne_zero hM₁)
  have hlp : 0 < lp := abs_pos.mpr (hgp.t_ne_zero hM₁)
  have hascale : |lm / L * h| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hlm.le hL.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hL).mpr (le_max_left _ _))).trans hh₁
  have hbscale : |-lp / L * h| ≤ 1 := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos hlp, abs_of_pos hL]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hL).mpr (le_max_right _ _))).trans hh₁
  have hm := hgm.varied_t_lower hk hc.1 (lm / L * h) hascale
  have hp := hgp.varied_t_lower hk hc.1 (-lp / L * h) hbscale
  have hi₁ : θ + (lm / L * h) / lm = θ + h / L := by field_simp
  have hi₂ : phi k q₀ - θ + (-lp / L * h) / lp = phi k q₀ - (θ + h / L) := by
    field_simp
    ring
  change lm / 2 ≤ |tSolution (orbitCoefficient k q₀ (θ + (lm / L * h) / lm)) jm| at hm
  rw [hi₁] at hm
  change lp / 2 ≤ |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ + (-lp / L * h) / lp)) jp| at hp
  rw [hi₂] at hp
  have ht₁ : r * L / 2 ≤ |tSolution vm jm| := by
    have hh := hmin.trans (min_le_left _ _)
    change lm / 2 ≤ |tSolution vm jm| at hm
    linarith
  have ht₂ : r * L / 2 ≤ |tSolution vp jp| := by
    have hh := hmin.trans (min_le_right _ _)
    change lp / 2 ≤ |tSolution vp jp| at hp
    linarith
  have e₁ := scaled_positive_reciprocal_bound hK hL hq hr ht₁
  have e₂ := scaled_positive_reciprocal_bound hK hL hq hr ht₂
  have he := hgh.boundary_sum_error hk
  change |potential k q₀ - (boundaryValue vm jm + boundaryValue vp jp +
    1 / (tSolution vm jm * tSolution vm (jm + 1)) +
    1 / (tSolution vp jp * tSolution vp (jp + 1)))| ≤
      2 / (q ^ 3 * |tSolution vm jm| ^ 2) + 2 / (q ^ 3 * |tSolution vp jp| ^ 2) at he
  have hexp : K * L ^ 2 * |potential k q₀ - (boundaryValue vm jm + boundaryValue vp jp +
      1 / (tSolution vm jm * tSolution vm (jm + 1)) +
      1 / (tSolution vp jp * tSolution vp (jp + 1)))| ≤
      16 * M ^ (-(77 / 100 : ℝ)) := by
    calc
      _ ≤ K * L ^ 2 * (2 / (q ^ 3 * |tSolution vm jm| ^ 2) +
          2 / (q ^ 3 * |tSolution vp jp| ^ 2)) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg hK (sq_nonneg _))
      _ = K * L ^ 2 * (2 / (q ^ 3 * |tSolution vm jm| ^ 2)) +
          K * L ^ 2 * (2 / (q ^ 3 * |tSolution vp jp| ^ 2)) := by ring
      _ ≤ 8 * K / (q ^ 3 * r ^ 2) + 8 * K / (q ^ 3 * r ^ 2) := add_le_add e₁ e₂
      _ = 16 * K / (q ^ 3 * r ^ 2) := by ring
      _ ≤ 16 * M / (q ^ 3 * r ^ 2) := by gcongr
      _ = _ := by rw [mul_div_assoc, matched_error_power M hM]
  have htay := hPb h hh₁
  change |K * L ^ 2 * (potential k q₀ - boundaryValue vm jm - boundaryValue vp jp) - P.eval h| ≤
    K * inverseFourthMajorant (52 * derivativeMajorant) * M ^ (-(14 / 5 : ℝ)) / 12 at htay
  have hC : 0 ≤ inverseFourthMajorant (52 * derivativeMajorant) := by
    unfold inverseFourthMajorant derivativeMajorant; positivity
  have htay' : |K * L ^ 2 * (potential k q₀ - boundaryValue vm jm - boundaryValue vp jp) - P.eval h| ≤
      inverseFourthMajorant (52 * derivativeMajorant) / 12 * M ^ (-(9 / 5 : ℝ)) := by
    apply htay.trans
    calc
      _ ≤ M * inverseFourthMajorant (52 * derivativeMajorant) * M ^ (-(14 / 5 : ℝ)) / 12 := by gcongr
      _ = _ := by rw [show M * inverseFourthMajorant (52 * derivativeMajorant) *
          M ^ (-(14 / 5 : ℝ)) / 12 = inverseFourthMajorant (52 * derivativeMajorant) / 12 *
          (M * M ^ (-(14 / 5 : ℝ))) by ring, fourth_error_power M hM]
  dsimp only
  change |P.eval h - (K * L ^ 2 / (tSolution vm jm * tSolution vm (jm + 1)) +
    K * L ^ 2 / (tSolution vp jp * tSolution vp (jp + 1)))| ≤ _
  have htri := abs_add_le
    (P.eval h - K * L ^ 2 * (potential k q₀ - boundaryValue vm jm - boundaryValue vp jp))
    (K * L ^ 2 * (potential k q₀ - (boundaryValue vm jm + boundaryValue vp jp +
      1 / (tSolution vm jm * tSolution vm (jm + 1)) +
      1 / (tSolution vp jp * tSolution vp (jp + 1)))))
  rw [abs_mul, abs_of_nonneg (mul_nonneg hK (sq_nonneg _))] at htri
  have hid : (P.eval h - K * L ^ 2 * (potential k q₀ - boundaryValue vm jm - boundaryValue vp jp)) +
      K * L ^ 2 * (potential k q₀ - (boundaryValue vm jm + boundaryValue vp jp +
      1 / (tSolution vm jm * tSolution vm (jm + 1)) +
      1 / (tSolution vp jp * tSolution vp (jp + 1)))) =
      P.eval h - (K * L ^ 2 / (tSolution vm jm * tSolution vm (jm + 1)) +
      K * L ^ 2 / (tSolution vp jp * tSolution vp (jp + 1))) := by ring
  rw [hid] at htri
  apply htri.trans
  apply add_le_add _ hexp
  simpa only [abs_sub_comm] using htay'

noncomputable def localReciprocalTerm (k q₀ θ L h : ℝ) (j : ℕ) : ℝ :=
  1 / ((rescaledD₁ k q₀ θ L h j) ^ 2 *
    (Real.cos (2 * Real.pi * liftedOrbit k q₀ (θ + h / L) j) +
      (2 - terminalQuotient k q₀ θ L h j) / (2 * Real.pi * k)))

lemma localReciprocalTerm_eq {k q₀ θ L h b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ (θ + h / L)) b j)
    (hk : 0 < k) (hL : L ≠ 0) :
    localReciprocalTerm k q₀ θ L h j = (2 * Real.pi * k) * L ^ 2 /
      (tSolution (orbitCoefficient k q₀ (θ + h / L)) j *
       tSolution (orbitCoefficient k q₀ (θ + h / L)) (j + 1)) := by
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk.le; linarith
  have hj : j - 1 + 1 = j := Nat.sub_add_cancel (by have := hg.1; omega)
  apply (potential_reciprocal_identity k _ L _ _ _ hk hL
    (hg.t_ne_zero hM) (hg.t_next_ne_zero hM) _).symm
  simpa only [show j - 1 + 2 = j + 1 by omega, hj, tSolution, orbitCoefficient] using
    linearSolution_step (orbitCoefficient k q₀ (θ + h / L)) 0 1 (j - 1)

theorem CommonGood.cubic_reciprocal_relation {k q₀ θ : ℝ} {jm jp : ℕ}
    (hg : CommonGood k q₀ θ jm jp) (hk : 0 < k) (hc : HigherControl k)
    (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2)
    (hl : MatchedLogs k q₀ θ jm jp) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧ ∀ h ∈ localSuccessfulSet k q₀ θ jm jp,
      let L := matchedScale k q₀ θ jm jp
      |P.eval h - (localReciprocalTerm k q₀ θ L h jm +
        localReciprocalTerm k q₀ (phi k q₀ - θ) L (-h) jp)| ≤
        inverseFourthMajorant (52 * derivativeMajorant) / 12 * growthBase k ^ (-(9 / 5 : ℝ)) +
          16 * growthBase k ^ (-(77 / 100 : ℝ)) := by
  obtain ⟨P, hP, hPb⟩ := hg.cubic_successful_bound hk.le hc hz hl
  refine ⟨P, hP, ?_⟩
  intro h hh
  have hL := (hg.scale_pos hk.le).ne'
  obtain ⟨b, hm, hp⟩ := hh.2
  have hi : phi k q₀ - θ + -h / matchedScale k q₀ θ jm jp =
      phi k q₀ - (θ + h / matchedScale k q₀ θ jm jp) := by ring
  have hp' : GoodIndex (growthBase k)
      (orbitCoefficient k q₀ (phi k q₀ - θ + -h / matchedScale k q₀ θ jm jp))
      (potential k q₀ - b) jp := by simpa only [hi] using hp
  dsimp only
  rw [localReciprocalTerm_eq hm hk hL, localReciprocalTerm_eq hp' hk hL, hi]
  exact hPb h hh

lemma tendsto_cubic_relation_error :
    Tendsto (fun k : ℝ =>
      inverseFourthMajorant (52 * derivativeMajorant) / 12 * growthBase k ^ (-(9 / 5 : ℝ)) +
        16 * growthBase k ^ (-(77 / 100 : ℝ))) atTop (nhds 0) := by
  have h₁ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 9 / 5 by norm_num)).comp tendsto_growthBase
  have h₂ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 77 / 100 by norm_num)).comp tendsto_growthBase
  convert! (h₁.const_mul (inverseFourthMajorant (52 * derivativeMajorant) / 12)).add (h₂.const_mul 16) using 1 ; simp only [mul_zero, zero_add]

theorem eventually_cubic_reciprocal_relation :
    ∀ᶠ k : ℝ in atTop, ∀ q₀ θ : ℝ, ∀ jm jp : ℕ,
      CommonGood k q₀ θ jm jp → MatchedLogs k q₀ θ jm jp →
      ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧ ∀ h ∈ localSuccessfulSet k q₀ θ jm jp,
        let L := matchedScale k q₀ θ jm jp
        |P.eval h - (localReciprocalTerm k q₀ θ L h jm +
          localReciprocalTerm k q₀ (phi k q₀ - θ) L (-h) jp)| ≤
          inverseFourthMajorant (52 * derivativeMajorant) / 12 * growthBase k ^ (-(9 / 5 : ℝ)) +
            16 * growthBase k ^ (-(77 / 100 : ℝ)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_HigherControl,
    eventually_chain_ratio_small] with k hk hc hz
  intro q₀ θ jm jp hg hl
  exact hg.cubic_reciprocal_relation hk hc hz hl
lemma HasStrictDerivAt.moving_quotient_limit {f : ℝ → ℝ} {x df d : ℝ}
    (hf : HasStrictDerivAt f df x) (u v ε : ℕ → ℝ)
    (hu : Tendsto u atTop (nhds x)) (hv : Tendsto v atTop (nhds x))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hd : Tendsto (fun n => (u n - v n) / ε n) atTop (nhds d)) :
    Tendsto (fun n => (f (u n) - f (v n)) / ε n) atTop (nhds (df * d)) := by
  have hsmall := hf.hasStrictFDerivAt.isLittleO.comp_tendsto (hu.prodMk_nhds hv)
  have hlarge : (fun n => u n - v n) =O[atTop] ε :=
    Asymptotics.isBigO_of_div_tendsto_nhds
      (hε.mono (fun n hn he => (hn he).elim)) d hd
  have hh := (hsmall.trans_isBigO hlarge).tendsto_div_nhds_zero
  have he : Tendsto (fun n => (f (u n) - f (v n) - df * (u n - v n)) / ε n)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm] using hh
  have hs := he.add (hd.const_mul df)
  simp only [zero_add] at hs
  convert! hs using 1
  funext n
  ring

lemma tendsto_product_difference_quotient (a b c d ε : ℕ → ℝ) (x y A B : ℝ)
    (_ha : Tendsto a atTop (nhds x)) (hc : Tendsto c atTop (nhds y))
    (hA : Tendsto (fun n => (a n - b n) / ε n) atTop (nhds A))
    (hB : Tendsto (fun n => (c n - d n) / ε n) atTop (nhds B))
    (hb : Tendsto b atTop (nhds x)) :
    Tendsto (fun n => (a n * c n - b n * d n) / ε n) atTop (nhds (A * y + x * B)) := by
  have hh := (hA.mul hc).add (hb.mul hB)
  convert! hh using 1
  funext n
  ring

lemma opposite_reciprocal_limit (x₁ x₂ y₁ y₂ δ₁ δ₂ ε : ℕ → ℝ)
    (z b p dp β : ℝ) (hb : b ≠ 0) (hc : Real.cos (2 * Real.pi * z) ≠ 0)
    (hx₁ : Tendsto x₁ atTop (nhds z)) (hx₂ : Tendsto x₂ atTop (nhds z))
    (hy₁ : Tendsto y₁ atTop (nhds b)) (hy₂ : Tendsto y₂ atTop (nhds b))
    (hδ₁ : Tendsto δ₁ atTop (nhds 0)) (hδ₂ : Tendsto δ₂ atTop (nhds 0))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hp : Tendsto (fun n => (x₂ n - x₁ n) / ε n) atTop (nhds p))
    (hdp : Tendsto (fun n => (y₂ n - y₁ n) / ε n) atTop (nhds dp))
    (hs₁ : Tendsto (fun n => δ₁ n / ε n) atTop (nhds (2 * β)))
    (hs₂ : Tendsto (fun n => δ₂ n / ε n) atTop (nhds (2 * β))) :
    Tendsto (fun n =>
      (1 / (y₁ n ^ 2 * (Real.cos (2 * Real.pi * x₁ n) + δ₁ n)) +
       1 / (y₂ n ^ 2 * (-Real.cos (2 * Real.pi * x₂ n) + δ₂ n))) / ε n)
      atTop (nhds ((2 / b * dp * Real.cos (2 * Real.pi * z) -
        2 * Real.pi * p * Real.sin (2 * Real.pi * z) - 4 * β) /
        (b ^ 2 * Real.cos (2 * Real.pi * z) ^ 2))) := by
  let c := Real.cos (2 * Real.pi * z)
  let s := Real.sin (2 * Real.pi * z)
  have hcos : HasStrictDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * x))
      (-2 * Real.pi * s) z := by
    convert! ((hasStrictDerivAt_id z).const_mul (2 * Real.pi)).cos using 1
    dsimp [s]
    ring
  have hcd := HasStrictDerivAt.moving_quotient_limit hcos x₂ x₁ ε hx₂ hx₁ hε hp
  have hc₁ : Tendsto (fun n => Real.cos (2 * Real.pi * x₁ n)) atTop (nhds c) :=
    Real.continuous_cos.continuousAt.tendsto.comp (hx₁.const_mul (2 * Real.pi))
  have hc₂ : Tendsto (fun n => Real.cos (2 * Real.pi * x₂ n)) atTop (nhds c) :=
    Real.continuous_cos.continuousAt.tendsto.comp (hx₂.const_mul (2 * Real.pi))
  have hyd : Tendsto (fun n => (y₂ n ^ 2 - y₁ n ^ 2) / ε n) atTop (nhds (2 * b * dp)) := by
    have hh := (hy₂.add hy₁).mul hdp
    convert! hh using 1
    · funext n; ring
    · ring_nf
  have hprod := tendsto_product_difference_quotient
    (fun n => y₂ n ^ 2) (fun n => y₁ n ^ 2)
    (fun n => Real.cos (2 * Real.pi * x₂ n)) (fun n => Real.cos (2 * Real.pi * x₁ n)) ε
    (b ^ 2) c (2 * b * dp) ((-2 * Real.pi * s) * p)
    (hy₂.pow 2) hc₂ hyd hcd (hy₁.pow 2)
  have hnum : Tendsto (fun n =>
      (y₂ n ^ 2 * (-Real.cos (2 * Real.pi * x₂ n) + δ₂ n) +
       y₁ n ^ 2 * (Real.cos (2 * Real.pi * x₁ n) + δ₁ n)) / ε n) atTop
      (nhds (-(2 * b * dp * c + b ^ 2 * ((-2 * Real.pi * s) * p)) +
        b ^ 2 * (2 * β) + b ^ 2 * (2 * β))) := by
    have hh := (hprod.neg.add ((hy₂.pow 2).mul hs₂)).add ((hy₁.pow 2).mul hs₁)
    convert! hh using 1
    funext n
    ring
  let a := fun n => y₁ n ^ 2 * (Real.cos (2 * Real.pi * x₁ n) + δ₁ n)
  let d := fun n => y₂ n ^ 2 * (-Real.cos (2 * Real.pi * x₂ n) + δ₂ n)
  have halim : Tendsto a atTop (nhds (b ^ 2 * c)) := by
    simpa only [add_zero] using (hy₁.pow 2).mul (hc₁.add hδ₁)
  have hdlim : Tendsto d atTop (nhds (b ^ 2 * -c)) := by
    simpa only [add_zero] using (hy₂.pow 2).mul (hc₂.neg.add hδ₂)
  have haN : b ^ 2 * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) hc
  have hdN : b ^ 2 * -c ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (neg_ne_zero.mpr hc)
  have hlim := hnum.div (halim.mul hdlim) (mul_ne_zero haN hdN)
  have hre : ∀ᶠ n in atTop, a n ≠ 0 ∧ d n ≠ 0 :=
    (halim.eventually_ne haN).and (hdlim.eventually_ne hdN)
  have heq : (fun n =>
      (1 / a n + 1 / d n) / ε n) =ᶠ[atTop]
      (fun n => ((d n + a n) / ε n) / (a n * d n)) := by
    filter_upwards [hre] with n hn
    field_simp [hn.1, hn.2]
  have hfinal := hlim.congr' heq.symm
  convert! hfinal using 1
  dsimp [c, s]
  field_simp [hb, hc]
  ring_nf

lemma analytic_quartic_remainder_bound {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1) 1)) {a C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ x ∈ Icc (-1) 1, |iteratedDeriv 4 f x - 24 * a| ≤ C)
    {x : ℝ} (hx : |x| ≤ 1) :
    |f x - (taylorPolynomialAtZero f 3).eval x - a * x ^ 4| ≤
      C * |x| ^ 4 / 24 := by
  by_cases hz : x = 0
  · subst x; simp [taylorPolynomialAtZero_eval_zero]
  have hseg : uIcc (0 : ℝ) x ⊆ Icc (-1) 1 := by
    rw [uIcc]
    exact Icc_subset_Icc (le_min (by norm_num) (abs_le.mp hx).1)
      (max_le (by norm_num) (abs_le.mp hx).2)
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    (Ne.symm hz) (hf.mono hseg).contDiffOn_of_completeSpace
  have hp := taylorPolynomialAtZero_eval_eq f 3 (uniqueDiffOn_uIcc (Ne.symm hz))
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 x) (hf 0 (by norm_num)) x
  rw [hp, he]
  norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, sub_zero]
  have hid : iteratedDeriv 4 f y * x ^ 4 / 24 - a * x ^ 4 =
      (iteratedDeriv 4 f y - 24 * a) * x ^ 4 / 24 := by ring
  rw [hid, abs_div, abs_mul, abs_pow]
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
  gcongr
  exact hb y (hseg ⟨hy.1.le, hy.2.le⟩)

lemma tendsto_quartic_remainder_ratio (f : ℕ → ℝ → ℝ) (a e x : ℕ → ℝ) (x₀ : ℝ)
    (hf : ∀ n, AnalyticOnNhd ℝ (f n) (Icc (-1) 1))
    (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e atTop (nhds 0))
    (ha : ∀ᶠ n in atTop, a n ≠ 0) (hx : ∀ n, |x n| ≤ 1)
    (hx0 : Tendsto x atTop (nhds x₀))
    (hd : ∀ n, ∀ y ∈ Icc (-1) 1,
      |iteratedDeriv 4 (f n) y - 24 * a n| ≤ |a n| * e n) :
    Tendsto (fun n => (f n (x n) - (taylorPolynomialAtZero (f n) 3).eval (x n)) / a n)
      atTop (nhds (x₀ ^ 4)) := by
  have hb : ∀ᶠ n in atTop,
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
      atTop (nhds 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => e n / 24) atTop (nhds 0) by
      simpa only [zero_div] using he0.div_const 24)
    simpa only [Real.norm_eq_abs] using hb
  have hs := hz.add (hx0.pow 4)
  simpa only [sub_add_cancel, zero_add] using hs

lemma reciprocal_fourth_normalized (r S S₀ S₁ S₁₀ S₂ S₃ S₄ : ℝ)
    (hr : r ≠ 0) (hS : S ≠ 0) (h₀ : S₀ ≠ 0) (h₁ : S₁₀ ≠ 0) :
    ((1 / r ^ 2) * (24 * S₁ ^ 4 / S ^ 5 - 36 * S₁ ^ 2 * S₂ / S ^ 4 +
      (6 * S₂ ^ 2 + 8 * S₁ * S₃) / S ^ 3 - S₄ / S ^ 2)) /
        (S₁₀ ^ 4 / (r ^ 2 * S₀ ^ 5)) =
      24 * (S₁ / S₁₀) ^ 4 / (S / S₀) ^ 5 -
      36 * (S₁ / S₁₀) ^ 2 * (S₀ * S₂ / S₁₀ ^ 2) / (S / S₀) ^ 4 +
      (6 * (S₀ * S₂ / S₁₀ ^ 2) ^ 2 +
        8 * (S₁ / S₁₀) * (S₀ ^ 2 * S₃ / S₁₀ ^ 3)) / (S / S₀) ^ 3 -
      (S₀ ^ 3 * S₄ / S₁₀ ^ 4) / (S / S₀) ^ 2 := by
  field_simp

lemma tendsto_reciprocal_fourth_normalized (r S S₀ S₁ S₁₀ S₂ S₃ S₄ : ℕ → ℝ)
    (hn : ∀ᶠ n in atTop, r n ≠ 0 ∧ S n ≠ 0 ∧ S₀ n ≠ 0 ∧ S₁₀ n ≠ 0)
    (hS : Tendsto (fun n => S n / S₀ n) atTop (nhds 1))
    (h₁ : Tendsto (fun n => S₁ n / S₁₀ n) atTop (nhds 1))
    (h₂ : Tendsto (fun n => S₀ n * S₂ n / S₁₀ n ^ 2) atTop (nhds 0))
    (h₃ : Tendsto (fun n => S₀ n ^ 2 * S₃ n / S₁₀ n ^ 3) atTop (nhds 0))
    (h₄ : Tendsto (fun n => S₀ n ^ 3 * S₄ n / S₁₀ n ^ 4) atTop (nhds 0)) :
    Tendsto (fun n => ((1 / r n ^ 2) * (24 * S₁ n ^ 4 / S n ^ 5 -
      36 * S₁ n ^ 2 * S₂ n / S n ^ 4 + (6 * S₂ n ^ 2 + 8 * S₁ n * S₃ n) / S n ^ 3 -
      S₄ n / S n ^ 2)) / (S₁₀ n ^ 4 / (r n ^ 2 * S₀ n ^ 5))) atTop (nhds 24) := by
  have hh := (((h₁.pow 4).const_mul 24).div (hS.pow 5) (by norm_num)).sub
    ((((h₁.pow 2).const_mul 36).mul h₂).div (hS.pow 4) (by norm_num))
  have hh' := (hh.add ((((h₂.pow 2).const_mul 6).add ((h₁.const_mul 8).mul h₃)).div
    (hS.pow 3) (by norm_num))).sub (h₄.div (hS.pow 2) (by norm_num))
  norm_num only [one_pow, mul_one, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_add, add_zero, zero_div, div_one, sub_zero] at hh'
  apply hh'.congr'
  filter_upwards [hn] with n hh
  exact (reciprocal_fourth_normalized _ _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).symm

lemma rescaledOrbit_change_scale (k q₀ θ L l h : ℝ) (j : ℕ) (hl : l ≠ 0) :
    rescaledOrbit k q₀ θ L h j = rescaledOrbit k q₀ θ l ((l / L) * h) j := by
  unfold rescaledOrbit
  congr 2
  field_simp

lemma iteratedDeriv_rescaledOrbit_change_scale (k q₀ θ L l h : ℝ) (j p : ℕ)
    (hl : l ≠ 0) :
    iteratedDeriv p (fun x => rescaledOrbit k q₀ θ L x j) h =
      (l / L) ^ p * iteratedDeriv p (fun x => rescaledOrbit k q₀ θ l x j) ((l / L) * h) := by
  have hf : (fun x => rescaledOrbit k q₀ θ L x j) =
      (fun x => rescaledOrbit k q₀ θ l ((l / L) * x) j) := by
    funext x
    exact rescaledOrbit_change_scale k q₀ θ L l x j hl
  rw [hf, iteratedDeriv_comp_const_mul (analytic_rescaledOrbit k q₀ θ l j).contDiff]

lemma GoodIndex.terminal_derivative_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 5) :
    |iteratedDeriv p (fun x => rescaledOrbit k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| x j) h| ≤
      512 * derivativeMajorant * growthBase k * (growthBase k ^ (-goodExponent)) ^ p := by
  have hb := hg.rescaled_high_bounds hk hc h hh j le_rfl
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one] at hb
  interval_cases p
  · simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_rescaledOrbit k q₀ θ _ h j 1 (by omega),
      rescaledTJet, mul_assoc] using hb.1
  · simpa only [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_rescaledOrbit k q₀ θ _ h j 2 (by omega),
      rescaledTJet, mul_assoc] using hb.2.1
  · simpa only [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_rescaledOrbit k q₀ θ _ h j 3 (by omega),
      rescaledTJet, mul_assoc] using hb.2.2.1
  · simpa only [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_rescaledOrbit k q₀ θ _ h j 4 (by omega),
      rescaledTJet, mul_assoc] using hb.2.2.2

lemma scaled_rpow_bound (M a C : ℝ) (p : ℕ) (hM : 0 < M) :
    a ^ p * (C * M * (M ^ (-goodExponent)) ^ p) =
      C * a ^ p * M ^ (1 - (p : ℝ) * goodExponent) := by
  have hpow : (M ^ (-goodExponent)) ^ p = M ^ (-goodExponent * (p : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
  rw [hpow]
  rw [show 1 - (p : ℝ) * goodExponent = 1 + -goodExponent * (p : ℝ) by ring,
    Real.rpow_add hM, Real.rpow_one]
  ring

lemma GoodIndex.matched_phase_derivative_bound {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 5) :
    |iteratedDeriv p (fun x => rescaledOrbit k q₀ θ L x j) h| ≤
      (512 * derivativeMajorant) * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p *
        growthBase k ^ (1 - (p : ℝ) * goodExponent) := by
  let l := |tSolution (orbitCoefficient k q₀ θ) j|
  have hM : 0 < growthBase k := lt_of_lt_of_le (by norm_num) (growthBase_ge_four k hk)
  have hl : 0 < l := abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk]))
  have hL' : 0 < L := hl.trans_le hL
  have ha : 0 ≤ l / L := div_nonneg hl.le hL'.le
  have ha' : l / L ≤ 1 := (div_le_one hL').mpr hL
  rw [iteratedDeriv_rescaledOrbit_change_scale k q₀ θ L l h j p hl.ne']
  rw [abs_mul, abs_pow, abs_of_nonneg ha]
  have hc' : |(l / L) * h| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha]
    nlinarith [abs_nonneg h]
  have hb := hg.terminal_derivative_bound hk hc hc' hp hp'
  calc
    _ ≤ (l / L) ^ p * (512 * derivativeMajorant * growthBase k *
        (growthBase k ^ (-goodExponent)) ^ p) := mul_le_mul_of_nonneg_left hb (pow_nonneg ha _)
    _ = _ := scaled_rpow_bound _ _ _ _ hM

lemma taylorPolynomialAtZero_two_eval (f : ℝ → ℝ) (x : ℝ) :
    (taylorPolynomialAtZero f 2).eval x =
      f 0 + deriv f 0 * x + iteratedDeriv 2 f 0 / 2 * x ^ 2 := by
  simp [taylorPolynomialAtZero_eval, Finset.sum_range_succ, iteratedDeriv_zero,
    iteratedDeriv_one]

lemma taylorPolynomialAtZero_one_eval (f : ℝ → ℝ) (x : ℝ) :
    (taylorPolynomialAtZero f 1).eval x = f 0 + deriv f 0 * x := by
  simp [taylorPolynomialAtZero_eval, Finset.sum_range_succ, iteratedDeriv_zero,
    iteratedDeriv_one]

lemma analytic_quadratic_taylor_C1 {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1) 1)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ Icc (-1) 1, |iteratedDeriv 3 f y| ≤ C)
    {x : ℝ} (hx : |x| ≤ 1) :
    |f x - (f 0 + deriv f 0 * x + iteratedDeriv 2 f 0 / 2 * x ^ 2)| ≤ C / 6 ∧
    |deriv f x - (deriv f 0 + iteratedDeriv 2 f 0 * x)| ≤ C / 2 := by
  constructor
  · have hh := analytic_taylor_remainder_bound 2 hf hC hb hx
    rw [taylorPolynomialAtZero_two_eval] at hh
    norm_num only [Nat.reduceAdd, Nat.factorial, Nat.cast_ofNat] at hh
    exact hh.trans (by nlinarith [pow_le_one₀ (abs_nonneg x) hx (n := 3)])
  · have hd : ∀ y ∈ Icc (-1) 1, |iteratedDeriv 2 (deriv f) y| ≤ C := by
      simpa only [← iteratedDeriv_succ'] using hb
    have hh := analytic_taylor_remainder_bound 1 hf.deriv hC hd hx
    rw [taylorPolynomialAtZero_one_eval] at hh
    have he : deriv (deriv f) 0 = iteratedDeriv 2 f 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [he] at hh
    norm_num only [Nat.reduceAdd, Nat.factorial, Nat.cast_ofNat] at hh
    exact hh.trans (by nlinarith [pow_le_one₀ (abs_nonneg x) hx (n := 2)])

lemma GoodIndex.matched_phase_quadratic_C1 {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    {h : ℝ} (hh : |h| ≤ 1) :
    let f := fun x => rescaledOrbit k q₀ θ L x j
    let C := 512 * derivativeMajorant * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ 3 *
        growthBase k ^ (1 - 3 * goodExponent)
    |f h - (f 0 + deriv f 0 * h + iteratedDeriv 2 f 0 / 2 * h ^ 2)| ≤ C / 6 ∧
    |deriv f h - (deriv f 0 + iteratedDeriv 2 f 0 * h)| ≤ C / 2 := by
  dsimp only
  apply analytic_quadratic_taylor_C1 ((analytic_rescaledOrbit k q₀ θ L j).mono (subset_univ _))
  · have hl : 0 < |tSolution (orbitCoefficient k q₀ θ) j| :=
      abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk]))
    have hL' : 0 < L := hl.trans_le hL
    have hM : 0 < growthBase k := by linarith [growthBase_ge_four k hk]
    have hD := derivativeMajorant_pos
    positivity
  · intro y hy
    exact hg.matched_phase_derivative_bound hk hc hL (abs_le.mpr hy) (by omega) (by omega)
  · exact hh

lemma GoodIndex.matched_phase_initial_derivative {k q₀ θ L : ℝ} {j : ℕ} :
    deriv (fun x => rescaledOrbit k q₀ θ L x j) 0 =
      tSolution (orbitCoefficient k q₀ θ) j / L := by
  rw [(hasDerivAt_rescaledOrbit k q₀ θ L 0 j).deriv]
  simp only [rescaledD₁, zero_div, add_zero]

lemma GoodIndex.matched_phase_curvature_bound {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L) :
    |iteratedDeriv 2 (fun x => rescaledOrbit k q₀ θ L x j) 0| ≤
      512 * derivativeMajorant * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ 2 *
        growthBase k ^ (1 - 2 * goodExponent) := by
  exact hg.matched_phase_derivative_bound hk hc hL (by norm_num) (by omega) (by omega)

lemma iteratedDeriv_comp_scale (n : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    iteratedDeriv n (fun x => f (a * x)) =
      (fun x => a ^ n * iteratedDeriv n f (a * x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp only [smul_eq_mul, iteratedDeriv_succ, pow_succ]
    ring

lemma terminalQuotient_change_scale (k q₀ θ L l h : ℝ) (j : ℕ) (hl : l ≠ 0) :
    terminalQuotient k q₀ θ L h j = terminalQuotient k q₀ θ l ((l / L) * h) j := by
  unfold terminalQuotient
  have he : θ + (l / L * h) / l = θ + h / L := by field_simp
  rw [he]

lemma iteratedDeriv_terminalQuotient_change_scale (k q₀ θ L l h : ℝ) (j p : ℕ)
    (hl : l ≠ 0) :
    iteratedDeriv p (fun x => terminalQuotient k q₀ θ L x j) h =
      (l / L) ^ p * iteratedDeriv p (fun x => terminalQuotient k q₀ θ l x j) ((l / L) * h) := by
  have hf : (fun x => terminalQuotient k q₀ θ L x j) =
      (fun x => terminalQuotient k q₀ θ l ((l / L) * x) j) := by
    funext x
    exact terminalQuotient_change_scale k q₀ θ L l x j hl
  rw [hf]
  exact congrFun (iteratedDeriv_comp_scale p (fun x => terminalQuotient k q₀ θ l x j) (l / L)) h

lemma GoodIndex.matched_quotient_derivative_bound {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : p ≤ 4) :
    |iteratedDeriv p (fun x => terminalQuotient k q₀ θ L x j) h| ≤
      640000 * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p * growthBase k ^ (-goodExponent) := by
  let l := |tSolution (orbitCoefficient k q₀ θ) j|
  have hl : 0 < l := abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk]))
  have hL' : 0 < L := hl.trans_le hL
  have ha : 0 ≤ l / L := div_nonneg hl.le hL'.le
  have ha' : l / L ≤ 1 := (div_le_one hL').mpr hL
  rw [iteratedDeriv_terminalQuotient_change_scale k q₀ θ L l h j p hl.ne']
  rw [abs_mul, abs_pow, abs_of_nonneg ha]
  have hc' : |(l / L) * h| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha]
    nlinarith [abs_nonneg h]
  have hb := hg.quotient_derivatives hk hc _ hc' p hp
  calc
    _ ≤ (l / L) ^ p * (640000 * growthBase k ^ (-goodExponent)) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg ha _)
    _ = _ := by ring

lemma analyticAt_terminalQuotient (k q₀ θ L h : ℝ) (j : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + h / L)) j ≠ 0) :
    AnalyticAt ℝ (fun x => terminalQuotient k q₀ θ L x j) h := by
  have ha : AnalyticAt ℝ (fun x : ℝ => θ + x / L) h :=
    analyticAt_const.add (analyticAt_id.div_const)
  exact (((analytic_linearSolution (analytic_orbitCoefficient k q₀) 0 1 (j - 1) _
    (mem_univ _)).comp ha)).div
      ((analytic_linearSolution (analytic_orbitCoefficient k q₀) 0 1 j _
        (mem_univ _)).comp ha) ht

lemma GoodIndex.analytic_matched_quotient {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L) :
    AnalyticOnNhd ℝ (fun x => terminalQuotient k q₀ θ L x j) (Icc (-1) 1) := by
  intro h hh
  let l := |tSolution (orbitCoefficient k q₀ θ) j|
  have hl : 0 < l := abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk]))
  have hL' : 0 < L := hl.trans_le hL
  have hs : |l / L * h| ≤ 1 := by
    rw [abs_mul, abs_of_pos (div_pos hl hL')]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hL').mpr hL)).trans (abs_le.mpr hh)
  have ht := hg.varied_t_lower hk hc.1 (l / L * h) hs
  have he : θ + (l / L * h) / l = θ + h / L := by field_simp
  rw [he] at ht
  apply analyticAt_terminalQuotient
  apply abs_pos.mp
  exact (half_pos hl).trans_le ht

lemma CommonGood.cubic_successful_bound_ratio {k q₀ θ r : ℝ} {jm jp : ℕ}
    (hg : CommonGood k q₀ θ jm jp) (hk : 0 ≤ k) (hc : HigherControl k)
    (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2)
    (hr : 0 < r)
    (hmin : r * matchedScale k q₀ θ jm jp ≤
      min |tSolution (orbitCoefficient k q₀ θ) jm|
        |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp|) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧ ∀ h ∈ localSuccessfulSet k q₀ θ jm jp,
      let L := matchedScale k q₀ θ jm jp
      let v₁ := orbitCoefficient k q₀ (θ + h / L)
      let v₂ := orbitCoefficient k q₀ (phi k q₀ - (θ + h / L))
      |P.eval h - ((2 * Real.pi * k) * L ^ 2 / (tSolution v₁ jm * tSolution v₁ (jm + 1)) +
        (2 * Real.pi * k) * L ^ 2 / (tSolution v₂ jp * tSolution v₂ (jp + 1)))| ≤
        inverseFourthMajorant (52 * derivativeMajorant) / 12 *
          growthBase k ^ (-(9 / 5 : ℝ)) + 16 / r ^ 2 * growthBase k ^ (1 - 3 * goodExponent) := by
  obtain ⟨P, hP, hPb⟩ := hg.cubic_boundary_bound hk hc hz
  refine ⟨P, hP, ?_⟩
  intro h hh
  obtain ⟨hhI, hgh⟩ := hh
  have hh₁ : |h| ≤ 1 := abs_le.mpr hhI
  let M := growthBase k
  let K := 2 * Real.pi * k
  let L := matchedScale k q₀ θ jm jp
  let lm := |tSolution (orbitCoefficient k q₀ θ) jm|
  let lp := |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp|
  let vm := orbitCoefficient k q₀ (θ + h / L)
  let vp := orbitCoefficient k q₀ (phi k q₀ - (θ + h / L))
  let q := M ^ goodExponent
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (growthBase_ge_four k hk)
  have hM₁ : 1 < M := lt_of_lt_of_le (by norm_num) (growthBase_ge_four k hk)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKM : K ≤ M := by dsimp [K, M, growthBase]; linarith
  have hL : 0 < L := hg.scale_pos hk
  have hq : 0 < q := Real.rpow_pos_of_pos hM _
  change r * L ≤ min lm lp at hmin
  obtain ⟨b, hgm, hgp⟩ := hg
  have hlm : 0 < lm := abs_pos.mpr (hgm.t_ne_zero hM₁)
  have hlp : 0 < lp := abs_pos.mpr (hgp.t_ne_zero hM₁)
  have hascale : |lm / L * h| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hlm.le hL.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hL).mpr (le_max_left _ _))).trans hh₁
  have hbscale : |-lp / L * h| ≤ 1 := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos hlp, abs_of_pos hL]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hL).mpr (le_max_right _ _))).trans hh₁
  have hm := hgm.varied_t_lower hk hc.1 (lm / L * h) hascale
  have hp := hgp.varied_t_lower hk hc.1 (-lp / L * h) hbscale
  have hi₁ : θ + (lm / L * h) / lm = θ + h / L := by field_simp
  have hi₂ : phi k q₀ - θ + (-lp / L * h) / lp = phi k q₀ - (θ + h / L) := by
    field_simp
    ring
  change lm / 2 ≤ |tSolution (orbitCoefficient k q₀ (θ + (lm / L * h) / lm)) jm| at hm
  rw [hi₁] at hm
  change lp / 2 ≤ |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ + (-lp / L * h) / lp)) jp| at hp
  rw [hi₂] at hp
  have ht₁ : r * L / 2 ≤ |tSolution vm jm| := by
    have hh := hmin.trans (min_le_left _ _)
    change lm / 2 ≤ |tSolution vm jm| at hm
    linarith
  have ht₂ : r * L / 2 ≤ |tSolution vp jp| := by
    have hh := hmin.trans (min_le_right _ _)
    change lp / 2 ≤ |tSolution vp jp| at hp
    linarith
  have e₁ := scaled_positive_reciprocal_bound hK hL hq hr ht₁
  have e₂ := scaled_positive_reciprocal_bound hK hL hq hr ht₂
  have he := hgh.boundary_sum_error hk
  change |potential k q₀ - (boundaryValue vm jm + boundaryValue vp jp +
    1 / (tSolution vm jm * tSolution vm (jm + 1)) +
    1 / (tSolution vp jp * tSolution vp (jp + 1)))| ≤
      2 / (q ^ 3 * |tSolution vm jm| ^ 2) + 2 / (q ^ 3 * |tSolution vp jp| ^ 2) at he
  have hexp : K * L ^ 2 * |potential k q₀ - (boundaryValue vm jm + boundaryValue vp jp +
      1 / (tSolution vm jm * tSolution vm (jm + 1)) +
      1 / (tSolution vp jp * tSolution vp (jp + 1)))| ≤
      16 / r ^ 2 * M ^ (1 - 3 * goodExponent) := by
    calc
      _ ≤ K * L ^ 2 * (2 / (q ^ 3 * |tSolution vm jm| ^ 2) +
          2 / (q ^ 3 * |tSolution vp jp| ^ 2)) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg hK (sq_nonneg _))
      _ = K * L ^ 2 * (2 / (q ^ 3 * |tSolution vm jm| ^ 2)) +
          K * L ^ 2 * (2 / (q ^ 3 * |tSolution vp jp| ^ 2)) := by ring
      _ ≤ 8 * K / (q ^ 3 * r ^ 2) + 8 * K / (q ^ 3 * r ^ 2) := add_le_add e₁ e₂
      _ = 16 * K / (q ^ 3 * r ^ 2) := by ring
      _ ≤ 16 * M / (q ^ 3 * r ^ 2) := by gcongr
      _ = _ := by
        have hp : q ^ 3 = M ^ (3 * goodExponent) := by
          dsimp [q]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
          congr 1
          ring
        rw [hp, Real.rpow_sub hM, Real.rpow_one]
        ring
  have htay := hPb h hh₁
  change |K * L ^ 2 * (potential k q₀ - boundaryValue vm jm - boundaryValue vp jp) - P.eval h| ≤
    K * inverseFourthMajorant (52 * derivativeMajorant) * M ^ (-(14 / 5 : ℝ)) / 12 at htay
  have hC : 0 ≤ inverseFourthMajorant (52 * derivativeMajorant) := by
    unfold inverseFourthMajorant derivativeMajorant; positivity
  have htay' : |K * L ^ 2 * (potential k q₀ - boundaryValue vm jm - boundaryValue vp jp) - P.eval h| ≤
      inverseFourthMajorant (52 * derivativeMajorant) / 12 * M ^ (-(9 / 5 : ℝ)) := by
    apply htay.trans
    calc
      _ ≤ M * inverseFourthMajorant (52 * derivativeMajorant) * M ^ (-(14 / 5 : ℝ)) / 12 := by gcongr
      _ = _ := by rw [show M * inverseFourthMajorant (52 * derivativeMajorant) *
          M ^ (-(14 / 5 : ℝ)) / 12 = inverseFourthMajorant (52 * derivativeMajorant) / 12 *
          (M * M ^ (-(14 / 5 : ℝ))) by ring, fourth_error_power M hM]
  dsimp only
  change |P.eval h - (K * L ^ 2 / (tSolution vm jm * tSolution vm (jm + 1)) +
    K * L ^ 2 / (tSolution vp jp * tSolution vp (jp + 1)))| ≤ _
  have htri := abs_add_le
    (P.eval h - K * L ^ 2 * (potential k q₀ - boundaryValue vm jm - boundaryValue vp jp))
    (K * L ^ 2 * (potential k q₀ - (boundaryValue vm jm + boundaryValue vp jp +
      1 / (tSolution vm jm * tSolution vm (jm + 1)) +
      1 / (tSolution vp jp * tSolution vp (jp + 1)))))
  rw [abs_mul, abs_of_nonneg (mul_nonneg hK (sq_nonneg _))] at htri
  have hid : (P.eval h - K * L ^ 2 * (potential k q₀ - boundaryValue vm jm - boundaryValue vp jp)) +
      K * L ^ 2 * (potential k q₀ - (boundaryValue vm jm + boundaryValue vp jp +
      1 / (tSolution vm jm * tSolution vm (jm + 1)) +
      1 / (tSolution vp jp * tSolution vp (jp + 1)))) =
      P.eval h - (K * L ^ 2 / (tSolution vm jm * tSolution vm (jm + 1)) +
      K * L ^ 2 / (tSolution vp jp * tSolution vp (jp + 1))) := by ring
  rw [hid] at htri
  apply htri.trans
  apply add_le_add _ hexp
  simpa only [abs_sub_comm] using htay'

theorem CommonGood.cubic_reciprocal_relation_ratio {k q₀ θ r : ℝ} {jm jp : ℕ}
    (hg : CommonGood k q₀ θ jm jp) (hk : 0 < k) (hc : HigherControl k)
    (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2)
    (hr : 0 < r)
    (hmin : r * matchedScale k q₀ θ jm jp ≤
      min |tSolution (orbitCoefficient k q₀ θ) jm|
        |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jp|) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧ ∀ h ∈ localSuccessfulSet k q₀ θ jm jp,
      let L := matchedScale k q₀ θ jm jp
      |P.eval h - (localReciprocalTerm k q₀ θ L h jm +
        localReciprocalTerm k q₀ (phi k q₀ - θ) L (-h) jp)| ≤
        inverseFourthMajorant (52 * derivativeMajorant) / 12 * growthBase k ^ (-(9 / 5 : ℝ)) +
          16 / r ^ 2 * growthBase k ^ (1 - 3 * goodExponent) := by
  obtain ⟨P, hP, hPb⟩ := hg.cubic_successful_bound_ratio hk.le hc hz hr hmin
  refine ⟨P, hP, ?_⟩
  intro h hh
  have hL := (hg.scale_pos hk.le).ne'
  obtain ⟨b, hm, hp⟩ := hh.2
  have hi : phi k q₀ - θ + -h / matchedScale k q₀ θ jm jp =
      phi k q₀ - (θ + h / matchedScale k q₀ θ jm jp) := by ring
  have hp' : GoodIndex (growthBase k)
      (orbitCoefficient k q₀ (phi k q₀ - θ + -h / matchedScale k q₀ θ jm jp))
      (potential k q₀ - b) jp := by simpa only [hi] using hp
  dsimp only
  rw [localReciprocalTerm_eq hm hk hL, localReciprocalTerm_eq hp' hk hL, hi]
  exact hPb h hh

lemma polynomial_extraction_analytic_ratio {d : ℕ}
    (S : ℕ → Set ℝ) (F : Set ℝ) (hF : IsCompact F) (hm : volume F ≠ 0)
    (p : ℕ → Polynomial ℝ) (hp : ∀ n, (p n).natDegree < d + 1)
    (num den : ℝ → ℝ) (hn : AnalyticOnNhd ℝ num univ)
    (hd : AnalyticOnNhd ℝ den univ) (hdn : ∃ x, den x ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ℕ → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y atTop (nhds x))
    (hvalues : ∀ x ∈ F, den x ≠ 0 → ∀ y : ℕ → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y atTop (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) atTop (nhds (num x / den x))) :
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
  obtain ⟨P, hP, he⟩ := polynomial_extraction S G hi p hp (fun x => num x / den x)
    (fun x hx => happrox x hx.1)
    (fun x hx y hy hyr => hvalues x hx.1 hx.2 y hy hyr)
  refine ⟨P, hP, ?_⟩
  have hid := analytic_eq_of_positive_measure
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P).mul hd) hn hF
    (show G ⊆ F from fun _ hx => hx.1) hG (fun x hx => by
      rw [he x hx, div_mul_cancel₀ _ hx.2])
  exact fun x => congrFun hid x

lemma successful_polynomial_values_tendsto (S : ℕ → Set ℝ)
    (p : ℕ → Polynomial ℝ) (f : ℕ → ℝ → ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (nhds 0))
    (hb : ∀ᶠ n in atTop, ∀ x ∈ S n, |(p n).eval x - f n x| ≤ e n)
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ S n) {z : ℝ}
    (hf : Tendsto (fun n => f n (x n)) atTop (nhds z)) :
    Tendsto (fun n => (p n).eval (x n)) atTop (nhds z) := by
  have hh : Tendsto (fun n => (p n).eval (x n) - f n (x n)) atTop (nhds 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [hb] with n hn
    simpa only [Real.norm_eq_abs] using hn (x n) (hx n)
  simpa only [zero_add, sub_add_cancel] using hh.add hf

lemma secant_quartic_limit_null (S : ℕ → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ℕ → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (z b a : ℝ) (hb : b ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ℕ → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y atTop (nhds x))
    (hvalues : ∀ x ∈ F, Real.cos (2 * Real.pi * (z + b * x)) ≠ 0 → ∀ y : ℕ → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y atTop (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) atTop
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
  obtain ⟨P, _, hid⟩ := polynomial_extraction_analytic_ratio S F hF hm p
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

lemma affine_reciprocal_limit_null (S : ℕ → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ℕ → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (a b : ℝ) (hb : b ≠ 0)
    (happrox : ∀ x ∈ F, ∃ y : ℕ → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y atTop (nhds x))
    (hvalues : ∀ x ∈ F, a + b * x ≠ 0 → ∀ y : ℕ → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y atTop (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) atTop (nhds (1 / (a + b * x)))) :
    volume F = 0 := by
  by_contra hm
  have hdn : ∃ x, a + b * x ≠ 0 := by
    refine ⟨(1 - a) / b, ?_⟩
    have he : a + b * ((1 - a) / b) = 1 := by field_simp; ring
    rw [he]
    norm_num
  obtain ⟨P, _, hid⟩ := polynomial_extraction_analytic_ratio S F hF hm p
    (fun n => Nat.lt_succ_of_le (hp n)) (fun _ => 1) (fun x => a + b * x)
    analyticOnNhd_const (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id))
    hdn happrox hvalues
  exact polynomial_reciprocal_affine_obstruction P a b hb hid

lemma quartic_limit_null (S : ℕ → Set ℝ) (F : Set ℝ) (hF : IsCompact F)
    (p : ℕ → Polynomial ℝ) (hp : ∀ n, (p n).natDegree ≤ 3)
    (happrox : ∀ x ∈ F, ∃ y : ℕ → ℝ, (∀ n, y n ∈ S n) ∧ Tendsto y atTop (nhds x))
    (hvalues : ∀ x ∈ F, ∀ y : ℕ → ℝ,
      (∀ n, y n ∈ S n) → Tendsto y atTop (nhds x) →
      Tendsto (fun n => (p n).eval (y n)) atTop (nhds (x ^ 4))) :
    volume F = 0 := by
  by_contra hm
  have hi : F.Infinite := fun hh => hm (hh.measure_zero volume)
  obtain ⟨P, hP, he⟩ := polynomial_extraction S F hi p
    (fun n => Nat.lt_succ_of_le (hp n)) (fun x => x ^ 4) happrox hvalues
  have hsub : F ⊆ {x ∈ F | P.eval x = x ^ 4} := fun x hx => ⟨hx, he x hx⟩
  exact hm (measure_mono_null hsub (polynomial_quartic_equality_null P hP hF))

section

lemma iteratedDeriv_product_bound {f g : ℝ → ℝ} {x A B r : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hr : 0 ≤ r)
    (hb : ∀ i ≤ n, |iteratedDeriv i f x| ≤ A * r ^ i)
    (hc : ∀ i ≤ n, |iteratedDeriv i g x| ≤ B * r ^ i) :
    |iteratedDeriv n (fun y => f y * g y) x| ≤ 2 ^ n * A * B * r ^ n := by
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n-i) g x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B * r ^ n) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (n.choose i : ℝ) * (A * r ^ i) * (B * r ^ (n-i)) := by
          gcongr
          · exact hb i hi'
          · exact hc (n-i) (Nat.sub_le _ _)
        _ = _ := by rw [show (n.choose i : ℝ) * (A * r ^ i) * (B * r ^ (n-i)) =
            (n.choose i : ℝ) * (A * B * (r ^ i * r ^ (n-i))) by ring,
            ← pow_add, Nat.add_sub_of_le hi']
    _ = 2 ^ n * A * B * r ^ n := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

lemma iteratedDeriv_product_bound_four {f g : ℝ → ℝ} {x A B r : ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) (hn : n ≤ 4)
    (hb : ∀ i ≤ n, |iteratedDeriv i f x| ≤ A * r ^ i)
    (hc : ∀ i ≤ n, |iteratedDeriv i g x| ≤ B * r ^ i) :
    |iteratedDeriv n (fun y => f y * g y) x| ≤ 16 * A * B * r ^ n := by
  apply (iteratedDeriv_product_bound hf.contDiffAt hg.contDiffAt hA hB hr hb hc).trans
  have hpow : (2 : ℝ) ^ n ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hn
      _ = 16 := by norm_num
  gcongr

lemma GoodIndex.terminal_coarse_derivative_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 5) :
    |iteratedDeriv p (fun x => rescaledOrbit k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| x j) h| ≤ 1 := by
  have hb := hg.rescaled_coarse_high_bounds hk hc h hh j le_rfl
  simp only [Nat.sub_self, pow_zero, one_pow] at hb
  interval_cases p
  · simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_rescaledOrbit k q₀ θ _ h j 1 (by omega), rescaledTJet] using hb.1
  · simpa only [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_rescaledOrbit k q₀ θ _ h j 2 (by omega), rescaledTJet] using hb.2.1
  · simpa only [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_rescaledOrbit k q₀ θ _ h j 3 (by omega), rescaledTJet] using hb.2.2.1
  · simpa only [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_rescaledOrbit k q₀ θ _ h j 4 (by omega), rescaledTJet] using hb.2.2.2

lemma GoodIndex.matched_phase_coarse_derivative_bound {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : 1 ≤ p) (hp' : p ≤ 5) :
    |iteratedDeriv p (fun x => rescaledOrbit k q₀ θ L x j) h| ≤
      2 * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p := by
  let l := |tSolution (orbitCoefficient k q₀ θ) j|
  have hl : 0 < l := abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk]))
  have hL' : 0 < L := hl.trans_le hL
  have ha : 0 ≤ l / L := div_nonneg hl.le hL'.le
  have ha' : l / L ≤ 1 := (div_le_one hL').mpr hL
  rw [iteratedDeriv_rescaledOrbit_change_scale k q₀ θ L l h j p hl.ne']
  rw [abs_mul, abs_pow, abs_of_nonneg ha]
  have hc' : |(l / L) * h| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha]
    nlinarith [abs_nonneg h]
  have hb : |iteratedDeriv p (fun x => rescaledOrbit k q₀ θ l x j) (l/L*h)| ≤ 2 := by
    rcases eq_or_lt_of_le hp with hp₁ | hp₁
    · subst p
      rw [iteratedDeriv_one, (hasDerivAt_rescaledOrbit k q₀ θ l _ j).deriv]
      have hb := hg.rescaled_derivative hk (by linarith only [hc.1]) _ hc' j le_rfl
      simpa only [Nat.sub_self, pow_zero, mul_one, rescaledD₁, l] using hb
    · exact (hg.terminal_coarse_derivative_bound hk hc hc' (by omega) hp').trans (by norm_num)
  calc
    _ ≤ (l / L) ^ p * 2 := mul_le_mul_of_nonneg_left hb (pow_nonneg ha _)
    _ = _ := by ring

noncomputable def rescaledPotentialJet (p : ℕ) (k q₀ θ L h : ℝ) (j : ℕ) : ℝ := match p with
  | 0 => potential k (rescaledOrbit k q₀ θ L h j)
  | 1 => rescaledV₁ k q₀ θ L h j
  | 2 => rescaledV₂ k q₀ θ L h j
  | 3 => rescaledV₃ k q₀ θ L h j
  | _ => rescaledV₄ k q₀ θ L h j

lemma iteratedDeriv_rescaledPotential (k q₀ θ L h : ℝ) (j p : ℕ) (hp : p ≤ 4) :
    iteratedDeriv p (fun x => potential k (rescaledOrbit k q₀ θ L x j)) h =
      rescaledPotentialJet p k q₀ θ L h j := by
  apply iteratedDeriv_of_jets univ isOpen_univ (fun p h => rescaledPotentialJet p k q₀ θ L h j) 4 _ p hp h (mem_univ _)
  intro i hi x _
  interval_cases i
  · exact hasDerivAt_rescaledPotential k q₀ θ L x j
  · exact hasDerivAt_rescaledV₁ k q₀ θ L x j
  · exact hasDerivAt_rescaledV₂ k q₀ θ L x j
  · exact hasDerivAt_rescaledV₃ k q₀ θ L x j

lemma analytic_rescaledPotential (k q₀ θ L : ℝ) (j : ℕ) :
    AnalyticOnNhd ℝ (fun x => potential k (rescaledOrbit k q₀ θ L x j)) univ := by
  intro x _
  unfold potential
  exact analyticAt_const.add (analyticAt_const.mul
    (Real.analyticAt_cos.comp (analyticAt_const.mul (analytic_rescaledOrbit k q₀ θ L j x (mem_univ _)))))

lemma GoodIndex.terminal_potential_derivative_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : p ≤ 4) :
    |iteratedDeriv p (fun x => potential k (rescaledOrbit k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| x j)) h| ≤
      (1 + 52 * derivativeMajorant) * growthBase k := by
  have hb := hg.rescaled_potential_bounds hk hc h hh j le_rfl
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one] at hb
  have hM : 0 ≤ growthBase k := by linarith [growthBase_ge_four k hk]
  have hD := derivativeMajorant_pos.le
  rw [iteratedDeriv_rescaledPotential k q₀ θ _ h j p hp]
  interval_cases p
  · change |potential k _| ≤ _
    have := potential_bound k (rescaledOrbit k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| h j) hk
    nlinarith
  · change |rescaledV₁ k q₀ θ _ h j| ≤ _
    nlinarith [hb.1]
  · change |rescaledV₂ k q₀ θ _ h j| ≤ _
    nlinarith [hb.2.1]
  · change |rescaledV₃ k q₀ θ _ h j| ≤ _
    nlinarith [hb.2.2.1]
  · change |rescaledV₄ k q₀ θ _ h j| ≤ _
    nlinarith [hb.2.2.2]

lemma GoodIndex.matched_potential_derivative_bound {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : p ≤ 4) :
    |iteratedDeriv p (fun x => potential k (rescaledOrbit k q₀ θ L x j)) h| ≤
      (1 + 52 * derivativeMajorant) * growthBase k * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p := by
  let l := |tSolution (orbitCoefficient k q₀ θ) j|
  have hl : 0 < l := abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk]))
  have hL' : 0 < L := hl.trans_le hL
  have ha : 0 ≤ l / L := div_nonneg hl.le hL'.le
  have ha' : l / L ≤ 1 := (div_le_one hL').mpr hL
  have hf : (fun x => potential k (rescaledOrbit k q₀ θ L x j)) =
      fun x => potential k (rescaledOrbit k q₀ θ l ((l/L)*x) j) := by
    funext x
    rw [rescaledOrbit_change_scale k q₀ θ L l x j hl.ne']
  rw [hf]
  have he := congrFun (iteratedDeriv_comp_scale p (fun x => potential k (rescaledOrbit k q₀ θ l x j)) (l/L)) h
  rw [he, abs_mul, abs_pow, abs_of_nonneg ha]
  have hc' : |(l / L) * h| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha]
    nlinarith [abs_nonneg h]
  have hb := hg.terminal_potential_derivative_bound hk hc hc' hp
  calc
    _ ≤ (l/L)^p * ((1 + 52 * derivativeMajorant) * growthBase k) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg ha _)
    _ = _ := by ring

noncomputable def normalizedSlope (k q₀ θ L : ℝ) (j : ℕ) (h : ℝ) : ℝ :=
  deriv (fun x => rescaledOrbit k q₀ θ L x j) h / (|tSolution (orbitCoefficient k q₀ θ) j| / L)

noncomputable def shiftedCosine (k q₀ θ L : ℝ) (j : ℕ) (h : ℝ) : ℝ :=
  (potential k (rescaledOrbit k q₀ θ L h j) - terminalQuotient k q₀ θ L h j) / (2 * Real.pi * k)

noncomputable def slowDenominator (k q₀ θ L : ℝ) (j : ℕ) (h : ℝ) : ℝ :=
  (normalizedSlope k q₀ θ L j h) ^ 2 * shiftedCosine k q₀ θ L j h

lemma shiftedCosine_eq (k q₀ θ L : ℝ) (j : ℕ) (h : ℝ) (hk : k ≠ 0) :
    shiftedCosine k q₀ θ L j h = Real.cos (2 * Real.pi * rescaledOrbit k q₀ θ L h j) +
      (2 - terminalQuotient k q₀ θ L h j) / (2 * Real.pi * k) := by
  unfold shiftedCosine potential
  field_simp
  ring

lemma analytic_normalizedSlope (k q₀ θ L : ℝ) (j : ℕ) :
    AnalyticOnNhd ℝ (normalizedSlope k q₀ θ L j) univ :=
  (analytic_rescaledOrbit k q₀ θ L j).deriv.div_const

lemma GoodIndex.normalizedSlope_derivative_bound {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : p ≤ 4) :
    |iteratedDeriv p (normalizedSlope k q₀ θ L j) h| ≤
      2 * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p := by
  let r := |tSolution (orbitCoefficient k q₀ θ) j| / L
  have ht : 0 < |tSolution (orbitCoefficient k q₀ θ) j| :=
    abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk]))
  have hL' : 0 < L := ht.trans_le hL
  have hr : 0 < r := div_pos ht hL'
  change |iteratedDeriv p (fun h => deriv (fun x => rescaledOrbit k q₀ θ L x j) h / r) h| ≤ 2 * r ^ p
  rw [iteratedDeriv_div_const, ← iteratedDeriv_succ', abs_div, abs_of_pos hr]
  rw [div_le_iff₀ hr]
  have hb := hg.matched_phase_coarse_derivative_bound hk hc hL hh (p := p+1) (by omega) (by omega)
  simpa only [pow_succ, mul_assoc] using hb

lemma GoodIndex.analytic_shiftedCosine {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L) :
    AnalyticOnNhd ℝ (shiftedCosine k q₀ θ L j) (Icc (-1) 1) :=
  (((analytic_rescaledPotential k q₀ θ L j).mono (subset_univ _)).sub
    (hg.analytic_matched_quotient hk hc hL)).div_const

lemma GoodIndex.shiftedCosine_derivative_bound {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 1 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : p ≤ 4) :
    |iteratedDeriv p (shiftedCosine k q₀ θ L j) h| ≤
      (640002 + 104 * derivativeMajorant) * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p := by
  have hk₀ : 0 ≤ k := by linarith
  have hK : 0 < 2 * Real.pi * k := by positivity
  have hK₁ : 1 ≤ 2 * Real.pi * k := by nlinarith [Real.pi_gt_three]
  have hKM : growthBase k ≤ 2 * (2 * Real.pi * k) := by
    unfold growthBase
    nlinarith [Real.pi_gt_three]
  have hm := rescaling_ratio_bounds k hk₀
  have hD := derivativeMajorant_pos.le
  have ht : 0 < |tSolution (orbitCoefficient k q₀ θ) j| :=
    abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk₀]))
  have hL' : 0 < L := ht.trans_le hL
  have hr : 0 ≤ |tSolution (orbitCoefficient k q₀ θ) j| / L := (div_pos ht hL').le
  unfold shiftedCosine
  rw [iteratedDeriv_div_const,
    iteratedDeriv_fun_sub (analytic_rescaledPotential k q₀ θ L j h (mem_univ _)).contDiffAt
      (hg.analytic_matched_quotient hk₀ hc hL h (abs_le.mp hh)).contDiffAt,
    abs_div, abs_of_pos hK]
  apply (div_le_div_of_nonneg_right (abs_sub _ _) hK.le).trans
  have hp₁ := hg.matched_potential_derivative_bound hk₀ hc hL hh hp
  have hp₂ := hg.matched_quotient_derivative_bound hk₀ hc hL hh hp
  rw [div_le_iff₀ hK]
  calc
    _ ≤ (1 + 52 * derivativeMajorant) * growthBase k *
          (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p +
        640000 * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p * growthBase k ^ (-goodExponent) := add_le_add hp₁ hp₂
    _ ≤ (1 + 52 * derivativeMajorant) * (2 * (2 * Real.pi * k)) *
          (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p +
        640000 * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p * (2 * Real.pi * k) := by
      gcongr
      exact hm.2.trans hK₁
    _ = _ := by ring

lemma GoodIndex.slowDenominator_derivative_bound {k q₀ θ b L : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 1 ≤ k)
    (hc : HigherControl k) (hL : |tSolution (orbitCoefficient k q₀ θ) j| ≤ L)
    {h : ℝ} (hh : |h| ≤ 1) {p : ℕ} (hp : p ≤ 4) :
    |iteratedDeriv p (slowDenominator k q₀ θ L j) h| ≤
      (1024 * (640002 + 104 * derivativeMajorant)) * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ p := by
  have hk₀ : 0 ≤ k := by linarith
  have ht : 0 < |tSolution (orbitCoefficient k q₀ θ) j| :=
    abs_pos.mpr (hg.t_ne_zero (by linarith [growthBase_ge_four k hk₀]))
  have hr : 0 ≤ |tSolution (orbitCoefficient k q₀ θ) j| / L :=
    (div_pos ht (ht.trans_le hL)).le
  have ha := analytic_normalizedSlope k q₀ θ L j h (mem_univ _)
  have hb := hg.analytic_shiftedCosine hk₀ hc hL h (abs_le.mp hh)
  have ha' : ∀ i ≤ p, |iteratedDeriv i (fun x => normalizedSlope k q₀ θ L j x *
      normalizedSlope k q₀ θ L j x) h| ≤ 64 * (|tSolution (orbitCoefficient k q₀ θ) j| / L) ^ i := by
    intro i hi
    convert iteratedDeriv_product_bound_four ha ha (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2) hr
      (hi.trans hp) (fun a ha => hg.normalizedSlope_derivative_bound hk₀ hc hL hh ((ha.trans hi).trans hp))
      (fun a ha => hg.normalizedSlope_derivative_bound hk₀ hc hL hh ((ha.trans hi).trans hp)) using 1 ; ring
  unfold slowDenominator
  simp only [pow_two]
  have hC : 0 ≤ 640002 + 104 * derivativeMajorant := by have := derivativeMajorant_pos; positivity
  convert iteratedDeriv_product_bound_four (ha.mul ha) hb (by norm_num : (0 : ℝ) ≤ 64) hC hr hp ha'
    (fun i hi => hg.shiftedCosine_derivative_bound hk hc hL hh (hi.trans hp)) using 1 ; congr 2 ; norm_num

end

section

noncomputable def slowDenominatorModel (Q E : ℝ → ℝ) (K r h : ℝ) : ℝ :=
  (deriv Q h / r) ^ 2 * (Real.cos (2 * Real.pi * Q h) + (2 - E h) / K)

lemma hasDerivAt_slowDenominatorModel {Q E : ℝ → ℝ} {K r x b d e : ℝ}
    (hQ : HasDerivAt Q b x) (hd : HasDerivAt (deriv Q) d x) (hE : HasDerivAt E e x) :
    HasDerivAt (slowDenominatorModel Q E K r)
      (2 * (b / r) * (d / r) * (Real.cos (2 * Real.pi * Q x) + (2 - E x) / K) +
        (b / r) ^ 2 * (-2 * Real.pi * Real.sin (2 * Real.pi * Q x) * b - e / K)) x := by
  have hc := ((hQ.const_mul (2 * Real.pi)).cos).add ((hE.const_sub 2).div_const K)
  convert! ((hd.div_const r).pow 2).mul hc using 1
  simp only [Pi.pow_apply, Pi.add_apply, hQ.deriv, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma slowDenominatorModel_value {Q E : ℝ → ℝ} {K r x : ℝ}
    (hr : 0 < r) (hb : |deriv Q x| = r) :
    slowDenominatorModel Q E K r x = Real.cos (2 * Real.pi * Q x) + (2 - E x) / K := by
  have hs : (deriv Q x / r) ^ 2 = 1 := by
    have hab : |deriv Q x / r| = 1 := by rw [abs_div, hb, abs_of_pos hr, div_self hr.ne']
    nlinarith [sq_abs (deriv Q x / r)]
  simp only [slowDenominatorModel, hs, one_mul]

lemma abs_sin_close_one (x : ℝ) : abs (abs (Real.sin x) - 1) ≤ (Real.cos x) ^ 2 := by
  have hs := Real.abs_sin_le_one x
  rw [abs_of_nonpos (sub_nonpos.mpr hs)]
  have h := Real.sin_sq_add_cos_sq x
  nlinarith [abs_nonneg (Real.sin x), sq_abs (Real.sin x)]

lemma slowDenominatorModel_slope_bound {Q E : ℝ → ℝ} {K r x b d e : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hb : |b| = r)
    (hQ : HasDerivAt Q b x) (hd : HasDerivAt (deriv Q) d x) (hE : HasDerivAt E e x) :
    abs (abs (deriv (slowDenominatorModel Q E K r) x) / r - 2 * Real.pi) ≤
      2 * (|d| / r ^ 2) * |slowDenominatorModel Q E K r x| + |e| / (K * r) +
        2 * Real.pi * (Real.cos (2 * Real.pi * Q x)) ^ 2 := by
  let s := Real.sin (2 * Real.pi * Q x)
  let W := slowDenominatorModel Q E K r x
  have hv : W = Real.cos (2 * Real.pi * Q x) + (2 - E x) / K :=
    slowDenominatorModel_value hr (by rwa [hQ.deriv])
  have hb' : (b / r) ^ 2 = 1 := by
    have hab : |b/r| = 1 := by rw [abs_div, hb, abs_of_pos hr, div_self hr.ne']
    nlinarith [sq_abs (b/r)]
  have heq : deriv (slowDenominatorModel Q E K r) x / r =
      (2 * b * d * W / r ^ 3 - e / (K * r)) + (-2 * Real.pi * s * (b / r)) := by
    rw [(hasDerivAt_slowDenominatorModel hQ hd hE).deriv, hb', ← hv]
    dsimp [s]
    field_simp
    ring
  have hmain : |-2 * Real.pi * s * (b / r)| = 2 * Real.pi * |s| := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, hb, abs_of_pos hr, div_self hr.ne', mul_one,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [show abs (deriv (slowDenominatorModel Q E K r) x) / r =
    abs (deriv (slowDenominatorModel Q E K r) x / r) by rw [abs_div, abs_of_pos hr]]
  rw [heq]
  calc
    _ ≤ abs (abs ((2 * b * d * W / r ^ 3 - e / (K * r)) + (-2 * Real.pi * s * (b / r))) -
        abs (-2 * Real.pi * s * (b / r))) + abs (abs (-2 * Real.pi * s * (b / r)) - 2 * Real.pi) :=
      abs_sub_le _ _ _
    _ ≤ |2 * b * d * W / r ^ 3 - e / (K * r)| + abs (abs (-2 * Real.pi * s * (b / r)) - 2 * Real.pi) := by
      apply add_le_add _ le_rfl
      convert abs_abs_sub_abs_le_abs_sub
        ((2 * b * d * W / r ^ 3 - e / (K * r)) + (-2 * Real.pi * s * (b / r))) (-2 * Real.pi * s * (b / r)) using 1 ; congr 1 ; ring
    _ ≤ |2 * b * d * W / r ^ 3| + |e / (K*r)| + 2 * Real.pi * abs (abs s - 1) := by
      rw [hmain, show 2 * Real.pi * |s| - 2 * Real.pi = 2 * Real.pi * (|s| - 1) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      gcongr
      exact abs_sub _ _
    _ ≤ |2 * b * d * W / r ^ 3| + |e / (K*r)| + 2 * Real.pi * (Real.cos (2 * Real.pi * Q x)) ^ 2 := by
      gcongr
      exact abs_sin_close_one _
    _ = _ := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hr, hb,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_of_pos (mul_pos hK hr)]
      dsimp [W]
      field_simp

lemma tendsto_slow_nonzero_slope {ι : Type*} {l : Filter ι} (Q E : ι → ℝ → ℝ) (K r : ι → ℝ)
    (hK : ∀ n, 0 < K n) (hr : ∀ n, 0 < r n)
    (hQ : ∀ n, DifferentiableAt ℝ (Q n) 0)
    (hd : ∀ n, DifferentiableAt ℝ (deriv (Q n)) 0)
    (hE : ∀ n, DifferentiableAt ℝ (E n) 0)
    (hb : ∀ n, |deriv (Q n) 0| = r n)
    (hW : Tendsto (fun n => slowDenominatorModel (Q n) (E n) (K n) (r n) 0) l (nhds 0))
    (hc : Tendsto (fun n => |deriv (deriv (Q n)) 0| / (r n) ^ 2) l (nhds 0))
    (he : Tendsto (fun n => |deriv (E n) 0| / (K n * r n)) l (nhds 0))
    (hs : Tendsto (fun n => (2 - E n 0) / K n) l (nhds 0)) :
    Tendsto (fun n => |deriv (slowDenominatorModel (Q n) (E n) (K n) (r n)) 0| / r n)
      l (nhds (2 * Real.pi)) := by
  have hcos : Tendsto (fun n => Real.cos (2 * Real.pi * Q n 0)) l (nhds 0) := by
    convert hW.sub hs using 1
    · funext n
      rw [slowDenominatorModel_value (hr n) (hb n)]
      ring
    · ring_nf
  have hright : Tendsto (fun n => 2 * (|deriv (deriv (Q n)) 0| / r n ^ 2) *
      |slowDenominatorModel (Q n) (E n) (K n) (r n) 0| +
      |deriv (E n) 0| / (K n * r n) + 2 * Real.pi * (Real.cos (2 * Real.pi * Q n 0)) ^ 2)
      l (nhds 0) := by
    convert ((hc.const_mul 2).mul hW.abs).add he |>.add ((hcos.pow 2).const_mul (2 * Real.pi)) using 1 ; norm_num
  have hh : Tendsto (fun n => |deriv (slowDenominatorModel (Q n) (E n) (K n) (r n)) 0| / r n - 2 * Real.pi)
      l (nhds 0) := by
    apply squeeze_zero_norm' _ hright
    filter_upwards [] with n
    simpa only [Real.norm_eq_abs] using slowDenominatorModel_slope_bound (hr n) (hK n) (hb n)
      (hQ n).hasDerivAt (hd n).hasDerivAt (hE n).hasDerivAt
  simpa using hh.add_const (2 * Real.pi)

end

end StandardMapEntropy

end OAI
