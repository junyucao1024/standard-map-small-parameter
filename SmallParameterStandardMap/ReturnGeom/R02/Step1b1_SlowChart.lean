module

public import SmallParameterStandardMap.ReturnGeom.R02.Step1a2_SlowCoordAsymp
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# `R02` Stage 1b1: Slow-Coordinate Chart, Reverser, 3-Cycle & `P_K` Comparison (`R02` Sec 2)

Constructs the biholomorphic inverse `φSlowInv K`, the canonical slow-coordinate chart
`slowToRad K (q, Y) = (φ(q), L(q) + a Y / φ'(q))` (constant Jacobian determinant `aOfK K`),
its inverse `radToSlow K`, exact reverser conjugation `(q, Y) ↦ (-q, Y)`, exact period-3 cycle
`(j ω, 0)`, momentum profile comparison `L(q) = P_K(φ(q)) + O(K²)`, and uniform holomorphic
asymptotics for `slowStep K` (`R02` (5)) and `slowStep3 K`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric
open scoped Topology BigOperators
open SmallParameterStandardMap.KAM

/-! ## 1. Complex radian lift, reverser, and inverse `φSlowInv` -/

/-- Complexified radian lift of the standard map: `(X, p) ↦ (X + p + K sin X, p + K sin X)`. -/
noncomputable def radianStepC (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 + z.2 + (K : ℂ) * Complex.sin z.1, z.2 + (K : ℂ) * Complex.sin z.1)

/-- Complexified radian time-reverser centered at `X = 0`: `(X, p) ↦ (-X, p + K sin X)`. -/
noncomputable def radianRevZeroC (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (-z.1, z.2 + (K : ℂ) * Complex.sin z.1)

/-- Complexified radian time-reverser centered at `X = π`: `(X, p) ↦ (2π - X, p + K sin X)`. -/
noncomputable def radianRevC (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (2 * (Real.pi : ℂ) - z.1, z.2 + (K : ℂ) * Complex.sin z.1)

/-- Smallness threshold ensuring `‖ξSlow‖ ≤ 1/4`, `‖deriv ξSlow‖ ≤ 1/2` on `strip (ρ + 1)`. -/
noncomputable def kMaxInv (ρ : ℝ) : ℝ := (1 / 4 : ℝ) * Real.exp (-(2 * (ρ + 2) + 1))

lemma kMaxInv_pos (ρ : ℝ) : 0 < kMaxInv ρ := by unfold kMaxInv; positivity

lemma kMaxInv_le_kMaxSlow {ρ : ℝ} (hρ : 0 ≤ ρ) : kMaxInv ρ ≤ kMaxSlow (ρ + 2) := by
  unfold kMaxInv kMaxSlow
  have h1 : Real.exp (-(2 * (ρ + 2) + 1)) ≤ Real.exp (-((ρ + 2) + 1 / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_pos (-((ρ + 2) + 1 / 2))]

lemma norm_ξSlow_le_quarter {ρ K : ℝ} {q : ℂ} (hρ : 0 ≤ ρ) (hq : |q.im| ≤ ρ + 2)
    (hK : |K| ≤ kMaxInv ρ) : ‖ξSlow K q‖ ≤ 1 / 4 := by
  have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
  have h1 := norm_ξSlow_le hq hKs
  have hKe : |K| * Real.exp (ρ + 2) ≤ 1 / 4 := by
    unfold kMaxInv at hK
    have he : Real.exp (ρ + 2) ≤ Real.exp (2 * (ρ + 2) + 1) := Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hK (Real.exp_pos (2 * (ρ + 2) + 1)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
    nlinarith [abs_nonneg K]
  linarith

lemma norm_deriv_ξSlow_le_half {ρ K : ℝ} {q : ℂ} (hρ : 0 ≤ ρ) (hq : |q.im| ≤ ρ + 1)
    (hK : |K| ≤ kMaxInv ρ) : ‖deriv (ξSlow K) q‖ ≤ 1 / 2 := by
  have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
  have hq' : q ∈ strip ((ρ + 2) - 1 / 2) := by rw [mem_strip]; linarith
  have h1 := norm_deriv_ξSlow_le (ρ := ρ + 2) (δ := 1 / 2) (by norm_num) hq' hKs
  have hKe : |K| * Real.exp (ρ + 2) ≤ 1 / 4 := by
    unfold kMaxInv at hK
    have he : Real.exp (ρ + 2) ≤ Real.exp (2 * (ρ + 2) + 1) := Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hK (Real.exp_pos (2 * (ρ + 2) + 1)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
    nlinarith [abs_nonneg K]
  linarith

lemma deriv_φSlow_eq {ρ K : ℝ} {q : ℂ} (hq : q ∈ strip ρ) (hK : |K| ≤ kMaxSlow ρ) :
    deriv (φSlow K) q = 1 + deriv (ξSlow K) q := by
  unfold φSlow
  have hd : DifferentiableAt ℂ (ξSlow K) q :=
    (ξSlow_differentiableOn hK).differentiableAt ((isOpen_strip ρ).mem_nhds hq)
  exact ((hasDerivAt_id q).add hd.hasDerivAt).deriv

lemma norm_deriv_φSlow_sub_one_le {ρ K : ℝ} {q : ℂ} (hρ : 0 ≤ ρ) (hq : |q.im| ≤ ρ + 1)
    (hK : |K| ≤ kMaxInv ρ) : ‖deriv (φSlow K) q - 1‖ ≤ 1 / 2 := by
  have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
  have hq2 : q ∈ strip (ρ + 2) := by rw [mem_strip]; linarith
  rw [deriv_φSlow_eq hq2 hKs, add_sub_cancel_left]
  exact norm_deriv_ξSlow_le_half hρ hq hK

lemma deriv_φSlow_ne_zero {ρ K : ℝ} {q : ℂ} (hρ : 0 ≤ ρ) (hq : |q.im| ≤ ρ + 1)
    (hK : |K| ≤ kMaxInv ρ) : deriv (φSlow K) q ≠ 0 := by
  intro h0
  have h := norm_deriv_φSlow_sub_one_le hρ hq hK
  rw [h0, zero_sub, norm_neg, norm_one] at h; linarith

/-- Picard iterates for solving `φSlow K q = X`, i.e., `q = X - ξSlow K q`. -/
noncomputable def φInvPicard (K : ℝ) : ℕ → ℂ → ℂ
  | 0, X => X
  | n + 1, X => X - ξSlow K (φInvPicard K n X)

lemma φInvPicard_mem_ball {ρ K : ℝ} {X : ℂ} (hρ : 0 ≤ ρ) (hX : |X.im| ≤ ρ)
    (hK : |K| ≤ kMaxInv ρ) (n : ℕ) : φInvPicard K n X ∈ closedBall X (1 / 2) := by
  induction n with
  | zero => exact mem_closedBall_self (by norm_num)
  | succ n ih =>
    rw [mem_closedBall, dist_eq_norm] at ih ⊢
    have him : |(φInvPicard K n X).im| ≤ ρ + 2 := by
      have h1 : |(φInvPicard K n X - X).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans ih
      calc |(φInvPicard K n X).im| = |(φInvPicard K n X - X).im + X.im| := by simp
        _ ≤ |(φInvPicard K n X - X).im| + |X.im| := abs_add_le _ _
        _ ≤ ρ + 2 := by linarith
    have hξ := norm_ξSlow_le_quarter hρ him hK
    simpa [φInvPicard] using hξ.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)

lemma ξSlow_lipschitz_half {ρ K : ℝ} {z w : ℂ} (hρ : 0 ≤ ρ) (hz : |z.im| ≤ ρ + 1)
    (hw : |w.im| ≤ ρ + 1) (hK : |K| ≤ kMaxInv ρ) :
    ‖ξSlow K z - ξSlow K w‖ ≤ (1 / 2 : ℝ) * ‖z - w‖ := by
  have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
  have hsub : strip (ρ + 1) ⊆ strip (ρ + 2) := strip_mono (by linarith)
  have hconv : Convex ℝ {u : ℂ | |u.im| ≤ ρ + 1} := by
    intro a ha b hb s t hs ht hst
    change |a.im| ≤ ρ + 1 at ha; change |b.im| ≤ ρ + 1 at hb
    change |(s • a + t • b).im| ≤ ρ + 1
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    calc |s * a.im + t * b.im| ≤ |s * a.im| + |t * b.im| := abs_add_le _ _
      _ = s * |a.im| + t * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (ρ + 1) + t * (ρ + 1) := by nlinarith
      _ = ρ + 1 := by rw [← add_mul, hst, one_mul]
  exact hconv.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (ξSlow_differentiableOn hKs).differentiableAt
      ((isOpen_strip (ρ + 2)).mem_nhds (by rw [mem_strip]; change |u.im| ≤ ρ + 1 at hu; linarith)))
    (fun u hu => norm_deriv_ξSlow_le_half hρ hu hK) hw hz

lemma φSlow_existsUnique_inv {ρ K : ℝ} {X : ℂ} (hρ : 0 ≤ ρ) (hX : |X.im| ≤ ρ)
    (hK : |K| ≤ kMaxInv ρ) :
    ∃! q : ℂ, q ∈ closedBall X (1 / 2) ∧ φSlow K q = X := by
  have him_ball : ∀ q ∈ closedBall X (1 / 2), |q.im| ≤ ρ + 1 := fun q hq => by
    rw [mem_closedBall, dist_eq_norm] at hq
    have h1 : |(q - X).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hq
    calc |q.im| = |(q - X).im + X.im| := by simp
      _ ≤ |(q - X).im| + |X.im| := abs_add_le _ _
      _ ≤ ρ + 1 := by linarith
  have hstep : ∀ n : ℕ, ‖φInvPicard K (n + 1) X - φInvPicard K n X‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero =>
      have h1 := φInvPicard_mem_ball hρ hX hK 1
      rw [mem_closedBall, dist_eq_norm] at h1; simpa [φInvPicard] using h1
    | succ n ih =>
      have hrew : φInvPicard K (n + 2) X - φInvPicard K (n + 1) X =
          -(ξSlow K (φInvPicard K (n + 1) X) - ξSlow K (φInvPicard K n X)) := by
        dsimp [φInvPicard]; ring
      rw [hrew, norm_neg]
      calc ‖ξSlow K (φInvPicard K (n + 1) X) - ξSlow K (φInvPicard K n X)‖
          ≤ (1 / 2 : ℝ) * ‖φInvPicard K (n + 1) X - φInvPicard K n X‖ :=
            ξSlow_lipschitz_half hρ (him_ball _ (φInvPicard_mem_ball hρ hX hK (n + 1)))
              (him_ball _ (φInvPicard_mem_ball hρ hX hK n)) hK
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq (fun n => φInvPicard K n X) :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) fun n => by
      rw [dist_comm, dist_eq_norm]; exact hstep n
  obtain ⟨q, hq_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hq_mem : q ∈ closedBall X (1 / 2) :=
    isClosed_closedBall.mem_of_tendsto hq_lim (Eventually.of_forall (φInvPicard_mem_ball hρ hX hK))
  have hq_fix : φSlow K q = X := by
    have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
    have hcont : ContinuousAt (ξSlow K) q :=
      ((ξSlow_differentiableOn hKs).differentiableAt
        ((isOpen_strip (ρ + 2)).mem_nhds (by rw [mem_strip]; linarith [him_ball q hq_mem]))).continuousAt
    have hlim1 : Tendsto (fun n => φInvPicard K (n + 1) X) atTop (𝓝 q) :=
      hq_lim.comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun n => X - ξSlow K (φInvPicard K n X)) atTop (𝓝 (X - ξSlow K q)) :=
      tendsto_const_nhds.sub (hcont.tendsto.comp hq_lim)
    have heq : q = X - ξSlow K q := tendsto_nhds_unique hlim1 hlim2
    unfold φSlow; linear_combination heq
  refine ⟨q, ⟨hq_mem, hq_fix⟩, ?_⟩
  rintro q' ⟨hq'_mem, hq'_fix⟩
  have hdiff : q' - q = -(ξSlow K q' - ξSlow K q) := by
    unfold φSlow at hq_fix hq'_fix; linear_combination hq'_fix - hq_fix
  have hle : ‖q' - q‖ ≤ (1 / 2 : ℝ) * ‖q' - q‖ := by
    calc ‖q' - q‖ = ‖ξSlow K q' - ξSlow K q‖ := by rw [hdiff, norm_neg]
      _ ≤ (1 / 2 : ℝ) * ‖q' - q‖ := ξSlow_lipschitz_half hρ (him_ball q' hq'_mem) (him_ball q hq_mem) hK
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

/-- Inverse `φSlowInv K X` of `φSlow K` on horizontal strips. -/
noncomputable def φSlowInv (K : ℝ) (X : ℂ) : ℂ :=
  by classical exact
    if h : ∃! q : ℂ, q ∈ closedBall X (1 / 2) ∧ φSlow K q = X
    then Classical.choose h.exists
    else X

lemma φSlowInv_spec {ρ K : ℝ} {X : ℂ} (hρ : 0 ≤ ρ) (hX : |X.im| ≤ ρ) (hK : |K| ≤ kMaxInv ρ) :
    φSlowInv K X ∈ closedBall X (1 / 2) ∧ φSlow K (φSlowInv K X) = X := by
  classical
  have hu := φSlow_existsUnique_inv hρ hX hK
  simpa only [φSlowInv, dite_eq_left hu] using Classical.choose_spec hu.exists

lemma φSlowInv_unique {ρ K : ℝ} {X q : ℂ} (hρ : 0 ≤ ρ) (hX : |X.im| ≤ ρ) (hK : |K| ≤ kMaxInv ρ)
    (hq_mem : q ∈ closedBall X (1 / 2)) (hq_eq : φSlow K q = X) : q = φSlowInv K X :=
  (φSlow_existsUnique_inv hρ hX hK).unique ⟨hq_mem, hq_eq⟩ (φSlowInv_spec hρ hX hK)

lemma φSlowInv_φSlow {ρ K : ℝ} {q : ℂ} (hρ : 0 ≤ ρ) (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxInv (ρ + 1)) :
    φSlowInv K (φSlow K q) = q := by
  have hρ1 : 0 ≤ ρ + 1 := by linarith
  have hξ := norm_ξSlow_le_quarter hρ1 (by linarith : |q.im| ≤ (ρ + 1) + 2) hK
  have hX : |(φSlow K q).im| ≤ ρ + 1 := by
    unfold φSlow
    calc |(q + ξSlow K q).im| = |q.im + (ξSlow K q).im| := rfl
      _ ≤ |q.im| + |(ξSlow K q).im| := abs_add_le _ _
      _ ≤ ρ + ‖ξSlow K q‖ := add_le_add hq (Complex.abs_im_le_norm _)
      _ ≤ ρ + 1 := by linarith
  have hmem : q ∈ closedBall (φSlow K q) (1 / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    have : q - φSlow K q = -ξSlow K q := by unfold φSlow; ring
    rw [this, norm_neg]; linarith
  exact (φSlowInv_unique hρ1 hX hK hmem rfl).symm

lemma φSlowInv_real_im {K : ℝ} {X : ℝ} (hK : |K| ≤ kMaxInv 0) :
    (φSlowInv K (X : ℂ)).im = 0 := by
  have hX : |(X : ℂ).im| ≤ 0 := by simp
  obtain ⟨hmem, heq⟩ := φSlowInv_spec le_rfl hX hK
  have hKs : |K| ≤ kMaxSlow 2 := by simpa using hK.trans (kMaxInv_le_kMaxSlow le_rfl)
  -- Star of `φSlowInv K X` is also a solution; use uniqueness on `ℝ` via `φSlow_real_im`
  -- Actually simpler: `φInvPicard K n X` is real for every `n`, so its limit is real!
  have hreal_pic : ∀ n : ℕ, (φInvPicard K n (X : ℂ)).im = 0 := fun n => by
    induction n with
    | zero => simp [φInvPicard]
    | succ n ih =>
      unfold φInvPicard
      have hre : φInvPicard K n (X : ℂ) = ((φInvPicard K n (X : ℂ)).re : ℂ) :=
        (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr ih)).symm
      have hK0 : |K| ≤ kMaxSlow 0 := hKs.trans (by unfold kMaxSlow; gcongr; norm_num)
      rw [hre]; simp [ξSlow_real_im hK0]
  have hlim : Tendsto (fun n => φInvPicard K n (X : ℂ)) atTop (𝓝 (φSlowInv K (X : ℂ))) := by
    have him_ball : ∀ q ∈ closedBall (X : ℂ) (1 / 2), |q.im| ≤ 1 := fun q hq => by
      rw [mem_closedBall, dist_eq_norm] at hq
      have h1 : |(q - (X : ℂ)).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hq
      have h2 : |q.im| = |(q - (X : ℂ)).im| := by simp
      linarith
    have hbd : ∀ n, ‖φInvPicard K n (X : ℂ) - φSlowInv K (X : ℂ)‖ ≤
        (1 / 2 : ℝ) ^ n * ‖(X : ℂ) - φSlowInv K (X : ℂ)‖ := fun n => by
      induction n with
      | zero => simp [φInvPicard]
      | succ n ih =>
        have hrew : φInvPicard K (n + 1) (X : ℂ) - φSlowInv K (X : ℂ) =
            -(ξSlow K (φInvPicard K n (X : ℂ)) - ξSlow K (φSlowInv K (X : ℂ))) := by
          dsimp only [φInvPicard]; unfold φSlow at heq; linear_combination -heq
        rw [hrew, norm_neg]
        calc _ ≤ (1 / 2 : ℝ) * ‖φInvPicard K n (X : ℂ) - φSlowInv K (X : ℂ)‖ :=
              ξSlow_lipschitz_half le_rfl (by simpa using him_ball _ (φInvPicard_mem_ball le_rfl hX hK n))
                (by simpa using him_ball _ hmem) hK
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖(X : ℂ) - φSlowInv K (X : ℂ)‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (n + 1) * ‖(X : ℂ) - φSlowInv K (X : ℂ)‖ := by rw [pow_succ]; ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const _
  have him_lim : Tendsto (fun n => (φInvPicard K n (X : ℂ)).im) atTop (𝓝 (φSlowInv K (X : ℂ)).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hlim
  simp_rw [hreal_pic] at him_lim
  exact tendsto_nhds_unique him_lim tendsto_const_nhds

theorem φSlowInv_differentiableOn {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : |K| ≤ kMaxInv ρ) :
    DifferentiableOn ℂ (φSlowInv K) (strip ρ) := by
  have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
  have hpic_diff : ∀ n : ℕ, DifferentiableOn ℂ (φInvPicard K n) (strip ρ) := fun n => by
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      refine differentiableOn_id.sub ((ξSlow_differentiableOn hKs).comp ih fun X hX => ?_)
      have hmem := φInvPicard_mem_ball hρ (le_of_lt hX) hK n
      rw [mem_closedBall, dist_eq_norm] at hmem
      rw [mem_strip] at hX ⊢
      have h1 : |(φInvPicard K n X - X).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hmem
      calc |(φInvPicard K n X).im| = |(φInvPicard K n X - X).im + X.im| := by simp
        _ ≤ |(φInvPicard K n X - X).im| + |X.im| := abs_add_le _ _
        _ < ρ + 2 := by linarith
  intro X hX
  rw [mem_strip] at hX
  let δ : ℝ := (ρ - |X.im|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsub : strip (ρ - δ) ⊆ strip ρ := strip_mono (by linarith)
  have hX_in : X ∈ strip (ρ - δ) := by rw [mem_strip]; dsimp [δ]; linarith
  have hstep : ∀ n : ℕ, ∀ Z ∈ strip ρ, ‖φInvPicard K (n + 1) Z - φInvPicard K n Z‖ ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := fun n Z hZ => by
    have him_ball : ∀ q ∈ closedBall Z (1 / 2), |q.im| ≤ ρ + 1 := fun q hq => by
      rw [mem_closedBall, dist_eq_norm] at hq
      have h1 : |(q - Z).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hq
      calc |q.im| = |(q - Z).im + Z.im| := by simp
        _ ≤ |(q - Z).im| + |Z.im| := abs_add_le _ _
        _ ≤ ρ + 1 := by linarith [le_of_lt (mem_strip.mp hZ)]
    induction n with
    | zero =>
      have h1 := φInvPicard_mem_ball hρ (le_of_lt hZ) hK 1
      rw [mem_closedBall, dist_eq_norm] at h1; simpa [φInvPicard] using h1
    | succ n ih =>
      have hrew : φInvPicard K (n + 2) Z - φInvPicard K (n + 1) Z =
          -(ξSlow K (φInvPicard K (n + 1) Z) - ξSlow K (φInvPicard K n Z)) := by
        dsimp [φInvPicard]; ring
      rw [hrew, norm_neg]
      calc _ ≤ (1 / 2 : ℝ) * ‖φInvPicard K (n + 1) Z - φInvPicard K n Z‖ :=
            ξSlow_lipschitz_half hρ (him_ball _ (φInvPicard_mem_ball hρ (le_of_lt hZ) hK (n + 1)))
              (him_ball _ (φInvPicard_mem_ball hρ (le_of_lt hZ) hK n)) hK
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hderiv_bd : ∀ n : ℕ, ∀ Z ∈ strip (ρ - δ),
      ‖deriv (φInvPicard K (n + 1)) Z - deriv (φInvPicard K n) Z‖ ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n / δ := fun n Z hZ => by
    have hd1 := (hpic_diff (n + 1)).differentiableAt ((isOpen_strip ρ).mem_nhds (hsub hZ))
    have hd0 := (hpic_diff n).differentiableAt ((isOpen_strip ρ).mem_nhds (hsub hZ))
    rw [← deriv_sub hd1 hd0]
    exact norm_deriv_le_of_strip ((hpic_diff (n + 1)).sub (hpic_diff n))
      (fun w hw => hstep n w hw) hδ hZ
  have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n / δ) := by
    have hg := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [div_eq_mul_inv, mul_assoc] using (hg.mul_left (1 / 2 : ℝ)).mul_right δ⁻¹
  have hder_unif := tendstoUniformlyOn_telescope
    (f := fun n Z => deriv (φInvPicard K n) Z) hsum hderiv_bd
  have hpt : ∀ Z ∈ strip (ρ - δ), Tendsto (fun n => φInvPicard K n Z) atTop (𝓝 (φSlowInv K Z)) := by
    intro Z hZ
    have hZρ : |Z.im| ≤ ρ := le_of_lt (hsub hZ)
    obtain ⟨hmem, heq⟩ := φSlowInv_spec hρ hZρ hK
    have him_ball : ∀ q ∈ closedBall Z (1 / 2), |q.im| ≤ ρ + 1 := fun q hq => by
      rw [mem_closedBall, dist_eq_norm] at hq
      have h1 : |(q - Z).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hq
      calc |q.im| = |(q - Z).im + Z.im| := by simp
        _ ≤ |(q - Z).im| + |Z.im| := abs_add_le _ _
        _ ≤ ρ + 1 := by linarith
    have hbd : ∀ n, ‖φInvPicard K n Z - φSlowInv K Z‖ ≤ (1 / 2 : ℝ) ^ n * ‖Z - φSlowInv K Z‖ := fun n => by
      induction n with
      | zero => simp [φInvPicard]
      | succ n ih =>
        have hrew : φInvPicard K (n + 1) Z - φSlowInv K Z =
            -(ξSlow K (φInvPicard K n Z) - ξSlow K (φSlowInv K Z)) := by
          dsimp only [φInvPicard]; unfold φSlow at heq; linear_combination -heq
        rw [hrew, norm_neg]
        calc _ ≤ (1 / 2 : ℝ) * ‖φInvPicard K n Z - φSlowInv K Z‖ :=
              ξSlow_lipschitz_half hρ (him_ball _ (φInvPicard_mem_ball hρ hZρ hK n))
                (him_ball _ hmem) hK
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖Z - φSlowInv K Z‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (n + 1) * ‖Z - φSlowInv K Z‖ := by rw [pow_succ]; ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const _
  have hdiff := (differentiableOn_of_tendstoUniformlyOn_deriv (isOpen_strip (ρ - δ))
    (fun n => (hpic_diff n).mono hsub) hpt hder_unif).1
  exact (hdiff.differentiableAt ((isOpen_strip (ρ - δ)).mem_nhds hX_in)).differentiableWithinAt

/-! ## 2. Slow-coordinate chart `slowToRad`, `radToSlow`, reverser, and 3-cycle -/

/-- Slow-to-radian coordinate chart `(q, Y) ↦ (φ(q), L(q) + a Y / φ'(q))` (`R02` Sec 2). -/
noncomputable def slowToRad (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (φSlow K z.1, LSlow K z.1 + (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1)

/-- Radian-to-slow inverse chart `(X, p) ↦ (φ⁻¹(X), φ'(φ⁻¹(X)) (p - L(φ⁻¹(X))) / a)`. -/
noncomputable def radToSlow (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  let q := φSlowInv K z.1
  (q, deriv (φSlow K) q * (z.2 - LSlow K q) / (aOfK K : ℂ))

/-- One-step standard map in slow coordinates `(q, Y)`. -/
noncomputable def slowStep (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  radToSlow K (radianStepC K (slowToRad K z))

/-- Three-step slow map shifted back by `-2π` in `q` so `(0, 0)` is a fixed point. -/
noncomputable def slowStep3 (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  let w := (slowStep K)^[3] z
  (w.1 - 2 * (Real.pi : ℂ), w.2)

lemma radToSlow_slowToRad {ρ K : ℝ} {z : ℂ × ℂ} (hρ : 0 ≤ ρ) (hK0 : 0 < K)
    (hz : |z.1.im| ≤ ρ) (hK : |K| ≤ kMaxInv (ρ + 1)) :
    radToSlow K (slowToRad K z) = z := by
  have ha : (aOfK K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (aOfK_pos hK0).ne'
  have hq : φSlowInv K (φSlow K z.1) = z.1 := φSlowInv_φSlow hρ hz hK
  have hφ' : deriv (φSlow K) z.1 ≠ 0 :=
    deriv_φSlow_ne_zero (ρ := ρ + 1) (by linarith) (by linarith) hK
  unfold radToSlow slowToRad
  dsimp only
  rw [hq]
  ext
  · rfl
  · field_simp [ha, hφ']; ring

lemma slowToRad_radToSlow {ρ K : ℝ} {z : ℂ × ℂ} (hρ : 0 ≤ ρ) (hK0 : 0 < K)
    (hz : |z.1.im| ≤ ρ) (hK : |K| ≤ kMaxInv ρ) :
    slowToRad K (radToSlow K z) = z := by
  have ha : (aOfK K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (aOfK_pos hK0).ne'
  obtain ⟨hmem, hφ⟩ := φSlowInv_spec hρ hz hK
  have him : |(φSlowInv K z.1).im| ≤ ρ + 1 := by
    rw [mem_closedBall, dist_eq_norm] at hmem
    have h1 : |(φSlowInv K z.1 - z.1).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hmem
    calc |(φSlowInv K z.1).im| = |(φSlowInv K z.1 - z.1).im + z.1.im| := by simp
      _ ≤ |(φSlowInv K z.1 - z.1).im| + |z.1.im| := abs_add_le _ _
      _ ≤ ρ + 1 := by linarith
  have hφ' : deriv (φSlow K) (φSlowInv K z.1) ≠ 0 := deriv_φSlow_ne_zero hρ him hK
  unfold slowToRad radToSlow
  dsimp only
  rw [hφ]
  ext
  · rfl
  · field_simp [ha, hφ']; ring

lemma deriv_φSlow_neg {ρ K : ℝ} {q : ℂ} (hq : q ∈ strip ρ) (hK : |K| ≤ kMaxSlow ρ) :
    deriv (φSlow K) (-q) = deriv (φSlow K) q := by
  have hq' : -q ∈ strip ρ := by simpa [mem_strip] using hq
  have hev : (fun z => φSlow K (-z)) =ᶠ[𝓝 q] (fun z => -φSlow K z) :=
    Filter.eventually_of_mem ((isOpen_strip ρ).mem_nhds hq) fun z hz => φSlow_neg (le_of_lt hz) hK
  have h1 : deriv (fun z => φSlow K (-z)) q = -deriv (φSlow K) (-q) := by
    have hd := (φSlow_differentiableOn hK).differentiableAt ((isOpen_strip ρ).mem_nhds hq')
    simpa [Function.comp_def] using (hd.hasDerivAt.comp q (hasDerivAt_neg q)).deriv
  have h2 : deriv (fun z => -φSlow K z) q = -deriv (φSlow K) q := deriv.neg
  have heq := hev.deriv_eq
  rw [h1, h2] at heq; exact neg_inj.mp heq

lemma deriv_φSlow_add_two_pi {ρ K : ℝ} {q : ℂ} (hq : q ∈ strip ρ) (hK : |K| ≤ kMaxSlow ρ) :
    deriv (φSlow K) (q + 2 * (Real.pi : ℂ)) = deriv (φSlow K) q := by
  have hev : (fun z => φSlow K (z + 2 * (Real.pi : ℂ))) =ᶠ[𝓝 q] (fun z => φSlow K z + 2 * (Real.pi : ℂ)) :=
    Filter.eventually_of_mem ((isOpen_strip ρ).mem_nhds hq) fun z hz => φSlow_add_two_pi (le_of_lt hz) hK
  have h1 : deriv (fun z => φSlow K (z + 2 * (Real.pi : ℂ))) q = deriv (φSlow K) (q + 2 * (Real.pi : ℂ)) := by
    simpa using deriv_comp_add_const (φSlow K) (2 * (Real.pi : ℂ)) q
  have h2 : deriv (fun z => φSlow K z + 2 * (Real.pi : ℂ)) q = deriv (φSlow K) q :=
    deriv_add_const _
  exact h1.symm.trans (hev.deriv_eq.trans h2)

lemma slowToRad_revZero {ρ K : ℝ} {z : ℂ × ℂ} (hz : z.1 ∈ strip ρ) (hK : |K| ≤ kMaxSlow ρ) :
    slowToRad K (-z.1, z.2) = radianRevZeroC K (slowToRad K z) := by
  unfold slowToRad radianRevZeroC
  dsimp only
  rw [φSlow_neg (le_of_lt hz) hK, LSlow_neg (le_of_lt hz) hK, deriv_φSlow_neg hz hK]
  ext <;> ring

lemma slowToRad_revPi {ρ K : ℝ} {z : ℂ × ℂ} (hz : z.1 ∈ strip ρ) (hK : |K| ≤ kMaxSlow ρ) :
    slowToRad K (2 * (Real.pi : ℂ) - z.1, z.2) = radianRevC K (slowToRad K z) := by
  have hrew : 2 * (Real.pi : ℂ) - z.1 = -z.1 + 2 * (Real.pi : ℂ) := by ring
  have hzn : -z.1 ∈ strip ρ := by simpa [mem_strip] using hz
  unfold slowToRad radianRevC; dsimp only
  rw [hrew, φSlow_add_two_pi (le_of_lt hzn) hK, φSlow_neg (le_of_lt hz) hK,
    LSlow_add_two_pi (le_of_lt hzn) hK, LSlow_neg (le_of_lt hz) hK,
    deriv_φSlow_add_two_pi hzn hK, deriv_φSlow_neg hz hK]
  ext <;> ring

lemma slowToRad_real_im {K : ℝ} {q Y : ℝ} (hK : |K| ≤ kMaxSlow 1) :
    (slowToRad K (q, Y)).1.im = 0 ∧ (slowToRad K (q, Y)).2.im = 0 := by
  have hK0 : |K| ≤ kMaxSlow 0 := hK.trans (by unfold kMaxSlow; gcongr; norm_num)
  refine ⟨φSlow_real_im hK0, ?_⟩
  unfold slowToRad; dsimp only
  have hd_im : (deriv (φSlow K) (q : ℂ)).im = 0 := by
    have hd := (φSlow_differentiableOn hK).differentiableAt
      ((isOpen_strip 1).mem_nhds (show (q : ℂ) ∈ strip 1 by simp [mem_strip]))
    have hlim : Tendsto (fun t : ℝ => ((φSlow K ((q + t : ℝ) : ℂ) - φSlow K (q : ℂ)) / (t : ℂ)).im)
        (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (φSlow K) (q : ℂ)).im) := by
      have hhas := hd.hasDerivAt
      have hsc : Tendsto (fun t : ℝ => (φSlow K ((q : ℂ) + (t : ℂ)) - φSlow K (q : ℂ)) / (t : ℂ))
          (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (φSlow K) (q : ℂ))) := by
        have ht0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (Eventually.mono self_mem_nhdsWithin fun t ht => Complex.ofReal_ne_zero.mpr ht)
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hhas).comp ht0
        simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hslope
      have := Complex.continuous_im.continuousAt.tendsto.comp hsc
      simpa only [Function.comp_def, Complex.ofReal_add] using this
    have hzero : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
        ((φSlow K ((q + t : ℝ) : ℂ) - φSlow K (q : ℂ)) / (t : ℂ)).im = 0 :=
      Eventually.of_forall fun t => by
        rw [Complex.div_ofReal_im, Complex.sub_im, φSlow_real_im hK0, φSlow_real_im hK0, sub_self, zero_div]
    exact tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
  have hφ'r : deriv (φSlow K) (q : ℂ) = ((deriv (φSlow K) (q : ℂ)).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hd_im)).symm
  rw [Complex.add_im, LSlow_real_im hK0, zero_add, hφ'r, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  simp

/-- Exact radian image of `slowToRad K (q, Y)` under one step `radianStepC K`:
`X' = φ(q + ω) + N(q)/2 + a Y / φ'(q)` (`R02` line 139). -/
lemma radianStepC_slowToRad_fst {ρ K : ℝ} {q Y : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    (radianStepC K (slowToRad K (q, Y))).1 =
      φSlow K (q + (ω : ℂ)) + NSlow K q / 2 + (aOfK K : ℂ) * Y / deriv (φSlow K) q := by
  unfold radianStepC slowToRad; dsimp only
  have h2 := φSlow_second_diff hq hK
  have hL := LSlow_eq_symm hq hK
  linear_combination hL - h2 / 2

lemma slowStep_zero_cycle {K : ℝ} (hK0 : 0 < K) (hK : K ≤ kMaxInv 1) :
    slowStep K (0, 0) = ((ω : ℂ), 0) ∧
    slowStep K ((ω : ℂ), 0) = (2 * (ω : ℂ), 0) ∧
    slowStep K (2 * (ω : ℂ), 0) = (2 * (Real.pi : ℂ), 0) ∧
    slowStep3 K (0, 0) = (0, 0) := by
  have hKa : |K| ≤ kMaxInv 1 := by rwa [abs_of_pos hK0]
  have hKs : |K| ≤ kMaxSlow 3 := by
    simpa [show (1 : ℝ) + 2 = 3 by norm_num] using hKa.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 1))
  have hK0s : |K| ≤ kMaxSlow 0 := hKs.trans (by unfold kMaxSlow; gcongr; norm_num)
  have hN0 : NSlow K 0 = 0 := NSlow_zero hK0s
  have hN1 : NSlow K (ω : ℂ) = 0 := by
    have := NSlow_add_omega (ρ := 0) (q := 0) (by simp) hK0s
    simpa [hN0] using this
  have hN2 : NSlow K (2 * (ω : ℂ)) = 0 := by
    have := NSlow_add_omega (ρ := 0) (q := (ω : ℂ)) (by simp) hK0s
    rw [show (ω : ℂ) + (ω : ℂ) = 2 * (ω : ℂ) by ring] at this
    rwa [hN1] at this
  have hstep_at : ∀ q : ℂ, |q.im| ≤ 0 → NSlow K q = 0 → NSlow K (q + (ω : ℂ)) = 0 →
      slowStep K (q, 0) = (q + (ω : ℂ), 0) := by
    intro q hq hNq hNq'
    have hrad : radianStepC K (slowToRad K (q, 0)) = slowToRad K (q + (ω : ℂ), 0) := by
      have hfst := radianStepC_slowToRad_fst (Y := 0) hq hK0s
      rw [hNq, zero_div, add_zero, mul_zero, zero_div, add_zero] at hfst
      unfold radianStepC slowToRad at hfst ⊢; dsimp only at hfst ⊢
      rw [mul_zero, zero_div, add_zero] at hfst ⊢
      refine Prod.ext hfst ?_
      have hp' : LSlow K q + (K : ℂ) * Complex.sin (φSlow K q) = LSlow K (q + (ω : ℂ)) := by
        have h1 : LSlow K (q + (ω : ℂ)) = φSlow K (q + (ω : ℂ)) - φSlow K q := by
          unfold LSlow; rw [add_sub_cancel_right, hNq', zero_div, sub_zero]
        rw [h1]; linear_combination hfst
      simpa using hp'
    unfold slowStep; rw [hrad]
    exact radToSlow_slowToRad (ρ := 0) le_rfl hK0 (by simpa using hq) (by simpa using hKa)
  have hs0 : slowStep K (0, 0) = ((ω : ℂ), 0) := by
    simpa using hstep_at 0 (by simp) hN0 (by simpa using hN1)
  have hs1 : slowStep K ((ω : ℂ), 0) = (2 * (ω : ℂ), 0) := by
    have h := hstep_at (ω : ℂ) (by simp) hN1 (by rw [show (ω : ℂ) + (ω : ℂ) = 2 * (ω : ℂ) by ring]; exact hN2)
    simpa [two_mul] using h
  have hN3 : NSlow K (2 * (ω : ℂ) + (ω : ℂ)) = 0 := by
    have := NSlow_add_omega (ρ := 0) (q := 2 * (ω : ℂ)) (by simp) hK0s
    rwa [hN2] at this
  have hs2 : slowStep K (2 * (ω : ℂ), 0) = (2 * (Real.pi : ℂ), 0) := by
    have h := hstep_at (2 * (ω : ℂ)) (by simp) hN2 hN3
    have h3ω : 2 * (ω : ℂ) + (ω : ℂ) = 2 * (Real.pi : ℂ) := by unfold ω; push_cast; ring
    rwa [h3ω] at h
  refine ⟨hs0, hs1, hs2, ?_⟩
  unfold slowStep3
  change (let w := slowStep K (slowStep K (slowStep K (0, 0))); (w.1 - 2 * (Real.pi : ℂ), w.2)) = (0, 0)
  rw [hs0, hs1, hs2]; simp

/-- Momentum profile identity `P_K(k, X) = ω - (K k / 3)(sin X - sin(X - ω))`. -/
lemma P_K_eq_sub_omega (k X : ℝ) :
    P_K k X = ω - (K k / 3) * (Real.sin X - Real.sin (X - ω)) := by
  have hsum : Real.sin (X + ω) + Real.sin (X - ω) + Real.sin X = 0 := by
    have hc := congrArg Complex.re (csin_triple_sum (X - ω : ℝ))
    rw [Fin.sum_univ_three] at hc
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_mul, add_zero,
      Nat.cast_one, one_mul, Complex.add_re, Complex.zero_re] at hc
    have h1 : ((X - ω : ℝ) : ℂ) + (ω : ℂ) = (X : ℂ) := by push_cast; ring
    have h2 : ((X - ω : ℝ) : ℂ) + ((2 : ℕ) : ℂ) * (ω : ℂ) = ((X + ω : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2] at hc
    simp only [← Complex.ofReal_sin, Complex.ofReal_re] at hc
    linarith
  unfold P_K; linear_combination -(K k / 6) * hsum

/-- Uniform momentum profile comparison `|L(q) - P_K(k, φ(q))| ≤ C * K²` on `ℝ` (`R02` Sec 2). -/
lemma abs_LSlow_re_sub_PK_le {k q : ℝ} (hK : |K k| ≤ (1 / 4 : ℝ) * Real.exp (-1)) :
    |(LSlow (K k) (q : ℂ)).re - P_K k (φSlow (K k) (q : ℂ)).re| ≤ 100 * |K k| ^ 2 := by
  have hK0 : |K k| ≤ kMaxSlow 0 := by
    unfold kMaxSlow
    linarith [Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ -(0 + 1 / 2) by norm_num), Real.exp_pos (-(0 + 1 / 2))]
  have hK1 : |K k| ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hξ_q := norm_ξVec_sub_approx2_le (ρ := 0) (q := (q : ℂ)) le_rfl (by simp) (by simpa using hK)
  have hξ_qm := norm_ξVec_sub_approx2_le (ρ := 0) (q := ((q - ω : ℝ) : ℂ)) le_rfl (by simp) (by simpa using hK)
  have hN := norm_NSlow_sub_approx_le (ρ := 0) (q := (q : ℂ)) le_rfl (by simp) (by simpa using hK)
  have hξ0 : ‖ξSlow (K k) (q : ℂ)‖ ≤ (8 / 9 : ℝ) * |K k| := by
    simpa [Real.exp_zero] using norm_ξSlow_le (ρ := 0) (q := (q : ℂ)) (by simp) hK0
  have hξ0m : ‖ξSlow (K k) ((q - ω : ℝ) : ℂ)‖ ≤ (8 / 9 : ℝ) * |K k| := by
    simpa [Real.exp_zero] using norm_ξSlow_le (ρ := 0) (q := ((q - ω : ℝ) : ℂ)) (by simp) hK0
  -- Compare `LSlow(q) = ω + ξ(q) - ξ(q-ω) - N(q)/2` with `ω - (K/3)(sin q - sin(q-ω))`
  have hξ_lin : ∀ x : ℝ, |(ξSlow (K k) (x : ℂ)).re + (K k / 3) * Real.sin x| ≤ 25 * |K k| ^ 2 := by
    intro x
    have hx := norm_ξVec_sub_approx2_le (ρ := 0) (q := (x : ℂ)) le_rfl (by simp) (by simpa using hK)
    have h0 : ‖ξSlow (K k) (x : ℂ) - (-(K k / 3 : ℂ) * Complex.sin (x : ℂ) +
        (K k : ℂ) ^ 2 / 9 * Complex.sin (x : ℂ) * Complex.cos (x : ℂ))‖ ≤ 8 * Real.exp 1 * |K k| ^ 3 := by
      have h := (norm_le_pi_norm (ξVec (K k) (x : ℂ) - ξApprox2 (K k) (x : ℂ)) 0).trans hx
      simpa [ξSlow, ξApprox2] using h
    have h2 : ‖(K k : ℂ) ^ 2 / 9 * Complex.sin (x : ℂ) * Complex.cos (x : ℂ)‖ ≤ |K k| ^ 2 / 9 := by
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hs : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
      have hc : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
      have hsc : |Real.sin x| * |Real.cos x| ≤ 1 := by nlinarith [abs_nonneg (Real.sin x), abs_nonneg (Real.cos x)]
      calc |K k| ^ 2 / 9 * |Real.sin x| * |Real.cos x| = |K k| ^ 2 / 9 * (|Real.sin x| * |Real.cos x|) := by ring
        _ ≤ |K k| ^ 2 / 9 * 1 := mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = |K k| ^ 2 / 9 := mul_one _
    have hsum : ‖ξSlow (K k) (x : ℂ) + (K k / 3 : ℂ) * Complex.sin (x : ℂ)‖ ≤
        8 * Real.exp 1 * |K k| ^ 3 + |K k| ^ 2 / 9 := by
      have heq : ξSlow (K k) (x : ℂ) + (K k / 3 : ℂ) * Complex.sin (x : ℂ) =
          (ξSlow (K k) (x : ℂ) - (-(K k / 3 : ℂ) * Complex.sin (x : ℂ) +
            (K k : ℂ) ^ 2 / 9 * Complex.sin (x : ℂ) * Complex.cos (x : ℂ))) +
          (K k : ℂ) ^ 2 / 9 * Complex.sin (x : ℂ) * Complex.cos (x : ℂ) := by ring
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add h0 h2)
    have hre : |(ξSlow (K k) (x : ℂ)).re + (K k / 3) * Real.sin x| ≤
        ‖ξSlow (K k) (x : ℂ) + (K k / 3 : ℂ) * Complex.sin (x : ℂ)‖ := by
      have := Complex.abs_re_le_norm (ξSlow (K k) (x : ℂ) + (K k / 3 : ℂ) * Complex.sin (x : ℂ))
      simpa [← Complex.ofReal_sin, ← Complex.ofReal_div, ← Complex.ofReal_mul] using this
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hcube : |K k| ^ 3 ≤ |K k| ^ 2 := by nlinarith [sq_nonneg |K k|, abs_nonneg (K k)]
    have h8 : 8 * Real.exp 1 * |K k| ^ 3 ≤ 24 * |K k| ^ 2 := by
      have : 8 * Real.exp 1 * |K k| ^ 3 ≤ 24 * |K k| ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg _) 3)
      linarith
    linarith [sq_nonneg |K k|]
  have hN_re : |(NSlow (K k) (q : ℂ)).re| ≤ 25 * |K k| ^ 2 := by
    have htri : ‖NSlow (K k) (q : ℂ)‖ ≤ 40 * Real.exp 1 * |K k| ^ 4 + |K k| ^ 3 / 24 := by
      have h1 : ‖(K k : ℂ) ^ 3 / 24 * Complex.sin (3 * (q : ℂ))‖ ≤ |K k| ^ 3 / 24 := by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
          show 3 * (q : ℂ) = ((3 * q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin,
          Complex.norm_real, Real.norm_eq_abs]
        have := Real.abs_sin_le_one (3 * q)
        nlinarith [pow_nonneg (abs_nonneg (K k)) 3]
      have heq : NSlow (K k) (q : ℂ) = (NSlow (K k) (q : ℂ) - (K k : ℂ) ^ 3 / 24 * Complex.sin (3 * (q : ℂ))) +
          (K k : ℂ) ^ 3 / 24 * Complex.sin (3 * (q : ℂ)) := by ring
      rw [heq]; refine (norm_add_le _ _).trans (add_le_add ?_ h1)
      simpa using hN
    have hre : |(NSlow (K k) (q : ℂ)).re| ≤ ‖NSlow (K k) (q : ℂ)‖ := Complex.abs_re_le_norm _
    have hKe : |K k| * Real.exp 1 ≤ 1 / 4 := by
      have h := mul_le_mul_of_nonneg_right hK (Real.exp_pos 1).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have h4 : 40 * Real.exp 1 * |K k| ^ 4 = 40 * (|K k| * Real.exp 1) * |K k| * |K k| ^ 2 := by ring
    have h3 : |K k| ^ 3 ≤ |K k| ^ 2 := by nlinarith [sq_nonneg |K k|, abs_nonneg (K k)]
    have h4_le : 40 * Real.exp 1 * |K k| ^ 4 ≤ 10 * |K k| ^ 2 := by
      rw [h4]
      have h1 : 40 * (|K k| * Real.exp 1) * |K k| ≤ 10 := by nlinarith [abs_nonneg (K k)]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith [sq_nonneg |K k|]
  -- Difference between `sin(φ(q))` and `sin(q)`
  have hφ_re : (φSlow (K k) (q : ℂ)).re = q + (ξSlow (K k) (q : ℂ)).re := by unfold φSlow; simp
  have hsin_diff1 : |Real.sin (φSlow (K k) (q : ℂ)).re - Real.sin q| ≤ (8 / 9 : ℝ) * |K k| := by
    have hlip : |Real.sin (φSlow (K k) (q : ℂ)).re - Real.sin q| ≤ |(φSlow (K k) (q : ℂ)).re - q| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul _ _
    rw [hφ_re, add_sub_cancel_left] at hlip
    exact hlip.trans ((Complex.abs_re_le_norm _).trans hξ0)
  have hsin_diff2 : |Real.sin ((φSlow (K k) (q : ℂ)).re - ω) - Real.sin (q - ω)| ≤ (8 / 9 : ℝ) * |K k| := by
    have hlip : |Real.sin ((φSlow (K k) (q : ℂ)).re - ω) - Real.sin (q - ω)| ≤
        |((φSlow (K k) (q : ℂ)).re - ω) - (q - ω)| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul ((φSlow (K k) (q : ℂ)).re - ω) (q - ω)
    rw [show (φSlow (K k) (q : ℂ)).re - ω - (q - ω) = (ξSlow (K k) (q : ℂ)).re by rw [hφ_re]; ring] at hlip
    exact hlip.trans ((Complex.abs_re_le_norm _).trans hξ0)
  have hL_re : (LSlow (K k) (q : ℂ)).re =
      ω + (ξSlow (K k) (q : ℂ)).re - (ξSlow (K k) ((q - ω : ℝ) : ℂ)).re - (NSlow (K k) (q : ℂ)).re / 2 := by
    unfold LSlow φSlow
    rw [show (q : ℂ) - (ω : ℂ) = ((q - ω : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      show (NSlow (K k) (q : ℂ) / 2).re = (NSlow (K k) (q : ℂ)).re / 2 by simp]
    ring
  rw [P_K_eq_sub_omega, hL_re]
  have hsplit : (ω + (ξSlow (K k) (q : ℂ)).re - (ξSlow (K k) ((q - ω : ℝ) : ℂ)).re -
      (NSlow (K k) (q : ℂ)).re / 2) - (ω - K k / 3 * (Real.sin (φSlow (K k) (q : ℂ)).re -
        Real.sin ((φSlow (K k) (q : ℂ)).re - ω))) =
      ((ξSlow (K k) (q : ℂ)).re + K k / 3 * Real.sin q) -
      ((ξSlow (K k) ((q - ω : ℝ) : ℂ)).re + K k / 3 * Real.sin (q - ω)) -
      (NSlow (K k) (q : ℂ)).re / 2 +
      (K k / 3) * (Real.sin (φSlow (K k) (q : ℂ)).re - Real.sin q) -
      (K k / 3) * (Real.sin ((φSlow (K k) (q : ℂ)).re - ω) - Real.sin (q - ω)) := by ring
  rw [hsplit]
  have hK_mul1 : |K k / 3 * (Real.sin (φSlow (K k) (q : ℂ)).re - Real.sin q)| ≤ |K k| ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [abs_nonneg (K k)]
  have hK_mul2 : |K k / 3 * (Real.sin ((φSlow (K k) (q : ℂ)).re - ω) - Real.sin (q - ω))| ≤ |K k| ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [abs_nonneg (K k)]
  have h1 := hξ_lin q
  have h2 := hξ_lin (q - ω)
  have h3 : |(NSlow (K k) (q : ℂ)).re / 2| ≤ 25 / 2 * |K k| ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have htri : ∀ a b c d e : ℝ, |a - b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
    have := abs_sub (a - b - c + d) e
    have := abs_add_le (a - b - c) d
    have := abs_sub (a - b) c
    have := abs_sub a b
    linarith
  exact (htri _ _ _ _ _).trans (by linarith [sq_nonneg |K k|])

end SmallParameterStandardMap.ReturnGeom.R02
