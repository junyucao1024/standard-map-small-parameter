module

public import SmallParameterStandardMap.Splitting.R01.Step7a1_RealFrozenAndLB
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# `R01` Stage 7a2a: Hilbert Space `L2Z0`, Bounded Schrödinger Operators, and Coercive Invertibility

Sets up `L2Z := lp (fun _ : ℤ => ℝ) 2`, its closed Dirichlet subspace `L2Z0 := { u | u 0 = 0 }`,
finite cutoffs `truncL2Z N u → u`, bounded symmetric Dirichlet Schrödinger operators
`schrodDirichlet q`, and `coercive_symm_exists_unique`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric
open scoped Topology BigOperators RealInnerProductSpace ENNReal

abbrev L2Z := lp (fun _ : ℤ => ℝ) 2

lemma memℓp_two_iff {f : ℤ → ℝ} : Memℓp f 2 ↔ Summable (fun n : ℤ => (f n) ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma summable_sq_L2Z (u : L2Z) : Summable (fun n : ℤ => (u n) ^ 2) :=
  memℓp_two_iff.mp (lp.memℓp u)

lemma inner_L2Z (u v : L2Z) : ⟪u, v⟫ = ∑' n : ℤ, u n * v n := by
  rw [lp.inner_eq_tsum]; refine tsum_congr fun n => ?_; simp [RCLike.inner_apply, mul_comm]

lemma norm_sq_L2Z (u : L2Z) : ‖u‖ ^ 2 = ∑' n : ℤ, (u n) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2Z]
  exact tsum_congr fun n => (sq (u n)).symm

lemma abs_apply_le_norm_L2Z (u : L2Z) (n : ℤ) : |u n| ≤ ‖u‖ := by
  have h := lp.norm_apply_le_norm (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0) u n
  simpa [Real.norm_eq_abs] using h

/-- Construct an element of `L2Z` from a square-summable sequence `f : ℤ → ℝ`. -/
noncomputable def mkL2Z (f : ℤ → ℝ) (hf : Summable (fun n : ℤ => (f n) ^ 2)) : L2Z :=
  ⟨f, memℓp_two_iff.mpr hf⟩

@[simp] lemma mkL2Z_apply (f : ℤ → ℝ) (hf : Summable (fun n : ℤ => (f n) ^ 2)) (n : ℤ) :
    mkL2Z f hf n = f n := rfl

/-- Closed Dirichlet subspace `{ u ∈ ℓ²(ℤ) | u 0 = 0 }`. -/
def L2Z0 : Submodule ℝ L2Z where
  carrier := { u : L2Z | u 0 = 0 }
  add_mem' := fun {u v} hu hv => by
    change (u + v) 0 = 0; rw [lp.coeFn_add, Pi.add_apply]; exact add_eq_zero_iff_eq_neg.mpr (by rw [hu, hv, neg_zero])
  zero_mem' := by change (0 : L2Z) 0 = 0; simp
  smul_mem' := fun c {u} hu => by
    change (c • u) 0 = 0; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hu, mul_zero]

lemma isClosed_L2Z0 : IsClosed (L2Z0 : Set L2Z) := by
  have hcont : Continuous (fun u : L2Z => u 0) :=
    continuous_iff_continuousAt.mpr fun u => by
      rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε, hε, fun v hv => ?_⟩
      rw [Real.dist_eq, show v 0 - u 0 = (v - u) 0 by rfl]
      exact (abs_apply_le_norm_L2Z (v - u) 0).trans_lt (by simpa [dist_eq_norm] using hv)
  exact isClosed_eq hcont continuous_const

instance : CompleteSpace L2Z0 := isClosed_L2Z0.completeSpace_coe

/-- Finite-support cutoff of `u ∈ ℓ²(ℤ)` to `[-N, N]`. -/
noncomputable def truncL2Z (N : ℕ) (u : L2Z) : L2Z :=
  mkL2Z (fun n => if |n| ≤ (N : ℤ) then u n else 0) <|
    summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun n hn => by
      have hnot : ¬ (|n| ≤ (N : ℤ)) := fun h => hn (Finset.mem_Icc.mpr (abs_le.mp h))
      simp [hnot]

lemma tendsto_truncL2Z (u : L2Z) : Tendsto (fun N : ℕ => truncL2Z N u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hhs := (summable_sq_L2Z u).hasSum
  have hev : ∀ᶠ s : Finset ℤ in atTop, dist (∑ b ∈ s, (u b) ^ 2) (∑' b : ℤ, (u b) ^ 2) < ε ^ 2 :=
    hhs.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := s.sup (fun n => n.natAbs)
  refine ⟨N, fun M hM => ?_⟩
  rw [dist_eq_norm]
  have hsub : s ⊆ Finset.Icc (-(M : ℤ)) M := fun n hn => by
    have hle : (n.natAbs : ℤ) ≤ (M : ℤ) := by
      exact_mod_cast (Finset.le_sup (f := fun k : ℤ => k.natAbs) hn).trans hM
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdist := hs (Finset.Icc (-(M : ℤ)) M) hsub
  rw [Real.dist_eq] at hdist
  have hsum_le : ∑ n ∈ Finset.Icc (-(M : ℤ)) M, (u n) ^ 2 ≤ ∑' n : ℤ, (u n) ^ 2 :=
    (summable_sq_L2Z u).sum_le_tsum _ fun _ _ => sq_nonneg _
  have htail_lt : (∑' n : ℤ, (u n) ^ 2) - (∑ n ∈ Finset.Icc (-(M : ℤ)) M, (u n) ^ 2) < ε ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hsum_le)] at hdist; linarith
  have hdiff_sq : ‖truncL2Z M u - u‖ ^ 2 =
      (∑' n : ℤ, (u n) ^ 2) - (∑ n ∈ Finset.Icc (-(M : ℤ)) M, (u n) ^ 2) := by
    rw [norm_sq_L2Z]
    have hpt : ∀ n : ℤ, ((truncL2Z M u - u) n) ^ 2 + (if |n| ≤ (M : ℤ) then (u n) ^ 2 else 0) = (u n) ^ 2 := fun n => by
      change ((if |n| ≤ (M : ℤ) then u n else 0) - u n) ^ 2 + _ = _
      by_cases h : |n| ≤ (M : ℤ) <;> simp [h]
    have hsum_fin : (∑' n : ℤ, if |n| ≤ (M : ℤ) then (u n) ^ 2 else 0) =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M, (u n) ^ 2 := by
      rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ)) M)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have h : |n| ≤ (M : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
        simp [h]
      · intro n hn
        have h : ¬ (|n| ≤ (M : ℤ)) := fun hle => hn (Finset.mem_Icc.mpr (abs_le.mp hle))
        simp [h]
    have hs1 := summable_sq_L2Z (truncL2Z M u - u)
    have hs2 : Summable (fun n : ℤ => if |n| ≤ (M : ℤ) then (u n) ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(M : ℤ)) M) fun n hn => by
        have h : ¬ (|n| ≤ (M : ℤ)) := fun hle => hn (Finset.mem_Icc.mpr (abs_le.mp hle))
        simp [h]
    have hadd := hs1.tsum_add hs2
    rw [show (fun n : ℤ => ((truncL2Z M u - u) n) ^ 2 + (if |n| ≤ (M : ℤ) then (u n) ^ 2 else 0)) =
        fun n => (u n) ^ 2 from funext hpt, hsum_fin] at hadd
    linarith
  have hsq_lt : ‖truncL2Z M u - u‖ ^ 2 < ε ^ 2 := hdiff_sq.trans_lt htail_lt
  nlinarith [norm_nonneg (truncL2Z M u - u), hε]

/-! ## Bounded symmetric Schrödinger operators on `L2Z0` -/

noncomputable def schrodOp (q : ℤ → ℝ) (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  -Δseq u n + q n * u n

lemma schrodOp_sq_pointwise {q : ℤ → ℝ} {M : ℝ} (hq : ∀ n, |q n| ≤ M) (u : ℤ → ℝ) (n : ℤ) :
    (schrodOp q u n) ^ 2 ≤ 3 * ((2 + M) ^ 2 * (u n) ^ 2 + (u (n + 1)) ^ 2 + (u (n - 1)) ^ 2) := by
  have habs : |schrodOp q u n| ≤ (2 + M) * |u n| + |u (n + 1)| + |u (n - 1)| := by
    unfold schrodOp Δseq
    have heq : -(u (n + 1) - 2 * u n + u (n - 1)) + q n * u n =
        (2 + q n) * u n + (-u (n + 1)) + (-u (n - 1)) := by ring
    rw [heq]
    have hq2 : |2 + q n| ≤ 2 + M := (abs_add_le 2 (q n)).trans (by rw [abs_of_pos zero_lt_two]; linarith [hq n])
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_neg, abs_neg]
    nlinarith [mul_le_mul_of_nonneg_right hq2 (abs_nonneg (u n))]
  have hsq3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  calc (schrodOp q u n) ^ 2 = |schrodOp q u n| ^ 2 := (sq_abs _).symm
    _ ≤ ((2 + M) * |u n| + |u (n + 1)| + |u (n - 1)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ 3 * (((2 + M) * |u n|) ^ 2 + |u (n + 1)| ^ 2 + |u (n - 1)| ^ 2) := hsq3 _ _ _
    _ = 3 * ((2 + M) ^ 2 * (u n) ^ 2 + (u (n + 1)) ^ 2 + (u (n - 1)) ^ 2) := by simp only [mul_pow, sq_abs]

lemma summable_schrodOp_sq {q : ℤ → ℝ} {M : ℝ} (hq : ∀ n, |q n| ≤ M) (u : L2Z) :
    Summable (fun n : ℤ => (schrodOp q u n) ^ 2) := by
  have hs0 := summable_sq_L2Z u
  have hsp : Summable (fun n : ℤ => (u (n + 1)) ^ 2) := hs0.comp_injective fun _ _ h => by omega
  have hsm : Summable (fun n : ℤ => (u (n - 1)) ^ 2) := hs0.comp_injective fun _ _ h => by omega
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (schrodOp_sq_pointwise hq u)
    ((((hs0.mul_left ((2 + M) ^ 2)).add hsp).add hsm).mul_left 3)

/-- Dirichlet compression of `schrodOp q` as a continuous linear operator on `L2Z0`. -/
noncomputable def schrodDirichlet (q : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hq : ∀ n, |q n| ≤ M) :
    L2Z0 →L[ℝ] L2Z0 := by
  let toFun : L2Z0 → L2Z0 := fun u =>
    ⟨mkL2Z (fun n => if n = 0 then 0 else schrodOp q u.1 n) <|
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun n => by by_cases h : n = 0 <;> simp [h, sq_nonneg])
        (summable_schrodOp_sq hq u.1),
      by change (if (0 : ℤ) = 0 then (0 : ℝ) else schrodOp q u.1 0) = 0; simp⟩
  let f : L2Z0 →ₗ[ℝ] L2Z0 :=
    { toFun := toFun
      map_add' := fun u v => by
        apply Subtype.ext; ext n
        change (if n = 0 then 0 else schrodOp q (u.1 + v.1) n) =
          (if n = 0 then 0 else schrodOp q u.1 n) + (if n = 0 then 0 else schrodOp q v.1 n)
        by_cases h : n = 0
        · simp [h]
        · simp only [h, ↓reduceIte, schrodOp, Δseq, Pi.add_apply]; ring
      map_smul' := fun c u => by
        apply Subtype.ext; ext n
        change (if n = 0 then 0 else schrodOp q (c • u.1) n) =
          c * (if n = 0 then 0 else schrodOp q u.1 n)
        by_cases h : n = 0
        · simp [h]
        · simp only [h, ↓reduceIte, schrodOp, Δseq, Pi.smul_apply, smul_eq_mul]; ring }
  refine f.mkContinuous (3 * (2 + M)) fun u => ?_
  have hsq : ‖f u‖ ^ 2 ≤ (3 * (2 + M) * ‖u‖) ^ 2 := by
    change ‖(f u).1‖ ^ 2 ≤ (3 * (2 + M) * ‖u.1‖) ^ 2
    rw [norm_sq_L2Z, mul_pow, norm_sq_L2Z]
    have hs0 := summable_sq_L2Z u.1
    have hsp : Summable (fun n : ℤ => (u.1 (n + 1)) ^ 2) := hs0.comp_injective fun _ _ h => by omega
    have hsm : Summable (fun n : ℤ => (u.1 (n - 1)) ^ 2) := hs0.comp_injective fun _ _ h => by omega
    have hsum_p : (∑' n : ℤ, (u.1 (n + 1)) ^ 2) = ∑' n : ℤ, (u.1 n) ^ 2 :=
      Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n => (u.1 n) ^ 2)
    have hsum_m : (∑' n : ℤ, (u.1 (n - 1)) ^ 2) = ∑' n : ℤ, (u.1 n) ^ 2 :=
      Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun n => (u.1 n) ^ 2)
    have hpt : ∀ n : ℤ, ((f u).1 n) ^ 2 ≤
        3 * ((2 + M) ^ 2 * (u.1 n) ^ 2 + (u.1 (n + 1)) ^ 2 + (u.1 (n - 1)) ^ 2) := fun n =>
      (show ((f u).1 n) ^ 2 ≤ (schrodOp q u.1 n) ^ 2 by
        change (if n = 0 then 0 else schrodOp q u.1 n) ^ 2 ≤ _
        by_cases h : n = 0 <;> simp [h, sq_nonneg]).trans (schrodOp_sq_pointwise hq u.1 n)
    have hrhs : Summable (fun n : ℤ => 3 * ((2 + M) ^ 2 * (u.1 n) ^ 2 + (u.1 (n + 1)) ^ 2 + (u.1 (n - 1)) ^ 2)) :=
      (((hs0.mul_left ((2 + M) ^ 2)).add hsp).add hsm).mul_left 3
    calc ∑' n : ℤ, ((f u).1 n) ^ 2
        ≤ ∑' n : ℤ, 3 * ((2 + M) ^ 2 * (u.1 n) ^ 2 + (u.1 (n + 1)) ^ 2 + (u.1 (n - 1)) ^ 2) :=
          (summable_sq_L2Z (f u).1).tsum_le_tsum hpt hrhs
      _ = 3 * ((2 + M) ^ 2 * (∑' n : ℤ, (u.1 n) ^ 2) + (∑' n : ℤ, (u.1 (n + 1)) ^ 2) +
            (∑' n : ℤ, (u.1 (n - 1)) ^ 2)) := by
          rw [tsum_mul_left, Summable.tsum_add ((hs0.mul_left _).add hsp) hsm,
            Summable.tsum_add (hs0.mul_left _) hsp, tsum_mul_left]
      _ = 3 * ((2 + M) ^ 2 + 2) * ∑' n : ℤ, (u.1 n) ^ 2 := by rw [hsum_p, hsum_m]; ring
      _ ≤ (3 * (2 + M)) ^ 2 * ∑' n : ℤ, (u.1 n) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ => sq_nonneg _)
          nlinarith [sq_nonneg M]
  have hnn : 0 ≤ 3 * (2 + M) * ‖u‖ := mul_nonneg (by linarith) (norm_nonneg u)
  nlinarith [norm_nonneg (f u), hnn]

lemma schrodDirichlet_apply (q : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hq : ∀ n, |q n| ≤ M) (u : L2Z0) (n : ℤ) :
    (schrodDirichlet q hM hq u).1 n = if n = 0 then 0 else schrodOp q u.1 n := by
  simp [schrodDirichlet]

lemma schrodDirichlet_inner (q : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hq : ∀ n, |q n| ≤ M) (u v : L2Z0) :
    ⟪u, schrodDirichlet q hM hq v⟫ = ∑' n : ℤ, u.1 n * schrodOp q v.1 n := by
  change ⟪u.1, (schrodDirichlet q hM hq v).1⟫ = _
  rw [inner_L2Z]; refine tsum_congr fun n => ?_
  rw [schrodDirichlet_apply]
  by_cases h : n = 0
  · subst h; have hu0 : u.1 0 = 0 := u.2; simp [hu0]
  · simp [h]

lemma schrodDirichlet_symm (q : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hq : ∀ n, |q n| ≤ M) (u v : L2Z0) :
    ⟪u, schrodDirichlet q hM hq v⟫ = ⟪schrodDirichlet q hM hq u, v⟫ := by
  rw [real_inner_comm v (schrodDirichlet q hM hq u), schrodDirichlet_inner, schrodDirichlet_inner]
  have hs_uv : Summable (fun n : ℤ => u.1 n * v.1 n) := by
    have := lp.summable_inner (𝕜 := ℝ) u.1 v.1; simpa [RCLike.inner_apply, mul_comm] using this
  have hs_q : Summable (fun n : ℤ => q n * (u.1 n * v.1 n)) :=
    Summable.of_norm_bounded (hs_uv.abs.mul_left M) fun n => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hq n) (abs_nonneg _)
  have hs_p : Summable (fun n : ℤ => u.1 n * v.1 (n + 1)) := by
    have h := (summable_sq_L2Z u.1).add ((summable_sq_L2Z v.1).comp_injective (i := fun n : ℤ => n + 1) fun _ _ h => by dsimp at h; omega)
    refine Summable.of_norm_bounded h fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]; dsimp; nlinarith [sq_nonneg (|u.1 n| - |v.1 (n + 1)|), sq_abs (u.1 n), sq_abs (v.1 (n + 1))]
  have hs_m : Summable (fun n : ℤ => u.1 n * v.1 (n - 1)) := by
    have h := (summable_sq_L2Z u.1).add ((summable_sq_L2Z v.1).comp_injective (i := fun n : ℤ => n - 1) fun _ _ h => by dsimp at h; omega)
    refine Summable.of_norm_bounded h fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]; dsimp; nlinarith [sq_nonneg (|u.1 n| - |v.1 (n - 1)|), sq_abs (u.1 n), sq_abs (v.1 (n - 1))]
  have hs_p' : Summable (fun n : ℤ => v.1 n * u.1 (n + 1)) := by
    have h := (summable_sq_L2Z v.1).add ((summable_sq_L2Z u.1).comp_injective (i := fun n : ℤ => n + 1) fun _ _ h => by dsimp at h; omega)
    refine Summable.of_norm_bounded h fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]; dsimp; nlinarith [sq_nonneg (|v.1 n| - |u.1 (n + 1)|), sq_abs (v.1 n), sq_abs (u.1 (n + 1))]
  have hs_m' : Summable (fun n : ℤ => v.1 n * u.1 (n - 1)) := by
    have h := (summable_sq_L2Z v.1).add ((summable_sq_L2Z u.1).comp_injective (i := fun n : ℤ => n - 1) fun _ _ h => by dsimp at h; omega)
    refine Summable.of_norm_bounded h fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]; dsimp; nlinarith [sq_nonneg (|v.1 n| - |u.1 (n - 1)|), sq_abs (v.1 n), sq_abs (u.1 (n - 1))]
  have hshift1 : (∑' n : ℤ, u.1 n * v.1 (n + 1)) = ∑' n : ℤ, v.1 n * u.1 (n - 1) := by
    have h := Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun n => u.1 n * v.1 (n + 1))
    simpa [sub_add_cancel, mul_comm] using h.symm
  have hshift2 : (∑' n : ℤ, u.1 n * v.1 (n - 1)) = ∑' n : ℤ, v.1 n * u.1 (n + 1) := by
    have h := Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n => u.1 n * v.1 (n - 1))
    simpa [add_sub_cancel_right, mul_comm] using h.symm
  have hlhs : (∑' n : ℤ, u.1 n * schrodOp q v.1 n) =
      2 * (∑' n : ℤ, u.1 n * v.1 n) - (∑' n : ℤ, u.1 n * v.1 (n + 1)) -
      (∑' n : ℤ, u.1 n * v.1 (n - 1)) + ∑' n : ℤ, q n * (u.1 n * v.1 n) := by
    have heq : (fun n : ℤ => u.1 n * schrodOp q v.1 n) =
        fun n => ((2 * (u.1 n * v.1 n) - u.1 n * v.1 (n + 1)) - u.1 n * v.1 (n - 1)) + q n * (u.1 n * v.1 n) :=
      funext fun n => by unfold schrodOp Δseq; ring
    rw [heq, Summable.tsum_add (((hs_uv.mul_left 2).sub hs_p).sub hs_m) hs_q,
      Summable.tsum_sub ((hs_uv.mul_left 2).sub hs_p) hs_m,
      Summable.tsum_sub (hs_uv.mul_left 2) hs_p, tsum_mul_left]
  have hrhs : (∑' n : ℤ, v.1 n * schrodOp q u.1 n) =
      2 * (∑' n : ℤ, u.1 n * v.1 n) - (∑' n : ℤ, v.1 n * u.1 (n + 1)) -
      (∑' n : ℤ, v.1 n * u.1 (n - 1)) + ∑' n : ℤ, q n * (u.1 n * v.1 n) := by
    have heq : (fun n : ℤ => v.1 n * schrodOp q u.1 n) =
        fun n => ((2 * (u.1 n * v.1 n) - v.1 n * u.1 (n + 1)) - v.1 n * u.1 (n - 1)) + q n * (u.1 n * v.1 n) :=
      funext fun n => by unfold schrodOp Δseq; ring
    rw [heq, Summable.tsum_add (((hs_uv.mul_left 2).sub hs_p').sub hs_m') hs_q,
      Summable.tsum_sub ((hs_uv.mul_left 2).sub hs_p') hs_m',
      Summable.tsum_sub (hs_uv.mul_left 2) hs_p', tsum_mul_left]
  rw [hlhs, hrhs, hshift1, hshift2]; ring

/-- Any bounded symmetric coercive linear operator on `L2Z0` is bijective with inverse norm `≤ 1 / c`. -/
theorem coercive_symm_exists_unique (T : L2Z0 →L[ℝ] L2Z0) {c : ℝ} (hc : 0 < c)
    (_hsymm : ∀ u v : L2Z0, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hcoer : ∀ u : L2Z0, c * ‖u‖ ^ 2 ≤ ⟪u, T u⟫) :
    (∀ u : L2Z0, c * ‖u‖ ≤ ‖T u‖) ∧
    ∀ f : L2Z0, ∃! u : L2Z0, T u = f ∧ ‖u‖ ≤ (1 / c) * ‖f‖ := by
  have hnorm : ∀ u : L2Z0, c * ‖u‖ ≤ ‖T u‖ := fun u => by
    by_cases hu : ‖u‖ = 0
    · rw [hu, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      have h1 : c * ‖u‖ ^ 2 ≤ ‖u‖ * ‖T u‖ := (hcoer u).trans (real_inner_le_norm u (T u))
      nlinarith
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set L2Z0) := by
    rw [← isSeqClosed_iff_isClosed]; intro y y0 hy hlim
    choose x hx using hy
    have hx' : ∀ n, T (x n) = y n := hx
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hnorm (x m - x n)
      rw [map_sub, hx' m, hx' n] at h1
      have h2 := hN m hm n hn; rw [dist_eq_norm] at h2
      nlinarith
    obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTx : Tendsto (fun n => T (x n)) atTop (𝓝 (T x0)) := T.continuous.continuousAt.tendsto.comp hx0
    have hTx' : Tendsto y atTop (𝓝 (T x0)) := hTx.congr fun n => hx' n
    exact ⟨x0, tendsto_nhds_unique hTx' hlim⟩
  have horth : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy
    have h0 : ⟪T y, y⟫ = 0 := hy (T y) ⟨y, rfl⟩
    have hco := hcoer y
    rw [real_inner_comm] at hco
    have hsq0 : ‖y‖ ^ 2 ≤ 0 := by nlinarith [hc, hco, h0]
    have hny : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
    exact norm_eq_zero.mp hny
  have htop : LinearMap.range T.toLinearMap = ⊤ := by
    have hcl : (LinearMap.range T.toLinearMap).topologicalClosure = LinearMap.range T.toLinearMap :=
      hclosed.submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
  refine ⟨hnorm, fun f => ?_⟩
  have hf : f ∈ LinearMap.range T.toLinearMap := by rw [htop]; trivial
  obtain ⟨u, hu⟩ := hf
  have hu' : T u = f := hu
  refine ⟨u, ⟨hu', ?_⟩, fun v ⟨hv, _⟩ => ?_⟩
  · have h1 := hnorm u; rw [hu'] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]; linarith
  · have h1 := hnorm (v - u); rw [map_sub, hv, hu', sub_self, norm_zero] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (v - u)]) (norm_nonneg _)))

end R01
end Splitting
end SmallParameterStandardMap
