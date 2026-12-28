module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2b2_MoserFixedPoint
public import SmallParameterStandardMap.KAM.Strip
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# `R02` Stage 2c1a: 2-Variable Cauchy–Taylor Extraction and `2 × 2` Complex Jacobians

1. General 2-variable Cauchy–Taylor extraction `taylor2` for separately holomorphic bounded
   functions on complex bidisks `ball 0 R₀ ×ˢ ball 0 R₀` into the weighted `ℓ¹_R` power-series
   Banach algebra (`HasS2Norm`).
2. `2 × 2` complex Jacobian matrix `jacMat f z` with chain rule `jacMat_comp` and realness
   preservation for derivatives on `ℝ`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. 1-variable uniform remainder and iterated holomorphy -/

lemma differentiableOn_iteratedDeriv {s : Set ℂ} (hs : IsOpen s) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f s) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n f) s := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (ih.analyticOnNhd hs).deriv.differentiableOn

/-- 1-variable uniform complex difference-quotient remainder bound on a disk. -/
lemma norm_slope_sub_deriv_le {g : ℂ → ℂ} {z₀ t : ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hg : DifferentiableOn ℂ g (ball z₀ δ))
    (hbd : ∀ w ∈ ball z₀ δ, ‖g w‖ ≤ M) (ht0 : t ≠ 0) (ht : ‖t‖ ≤ δ / 4) :
    ‖(g (z₀ + t) - g z₀) / t - deriv g z₀‖ ≤ 8 * M / δ ^ 2 * ‖t‖ := by
  have hz_mem : z₀ + t ∈ ball z₀ δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hsum := Complex.hasSum_taylorSeries_on_ball hg hz_mem
  have hsum_eq : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g z₀) * t ^ n) (g (z₀ + t)) := by
    convert hsum using 1; funext n; simp only [add_sub_cancel_left, smul_eq_mul]; ring
  have htail_sum := (hasSum_nat_add_iff' 2).mpr hsum_eq
  have hfin : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g z₀) * t ^ i =
      g z₀ + deriv g z₀ * t := by
    simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  rw [hfin] at htail_sum
  have hsub_eq : (g (z₀ + t) - g z₀) / t - deriv g z₀ = (g (z₀ + t) - (g z₀ + deriv g z₀ * t)) / t := by
    field_simp [ht0]; ring
  rw [hsub_eq]
  have hdiv_sum : HasSum
      (fun n : ℕ => (((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) g z₀) * t ^ (n + 1))
      ((g (z₀ + t) - (g z₀ + deriv g z₀ * t)) / t) := by
    have h1 := htail_sum.div_const t
    convert h1 using 1; funext n
    rw [mul_div_assoc, pow_succ (n := n + 1), mul_div_cancel_right₀ _ ht0]
  have hcb : closedBall z₀ (δ / 2) ⊆ ball z₀ δ := closedBall_subset_ball (by linarith)
  have hterm : ∀ n : ℕ, ‖(((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) g z₀) * t ^ (n + 1)‖ ≤
      (4 * M / δ ^ 2 * ‖t‖) * (1 / 2 : ℝ) ^ n := fun n => by
    have hd := norm_iteratedDeriv_le_of_closedBall hg (by linarith : 0 < δ / 2) hcb
      (fun w hw => hbd w (hcb hw)) (n + 2)
    have hfac_pos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
    have hcoeff : ‖((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) g z₀‖ ≤ M / (δ / 2) ^ (n + 2) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (((n + 2).factorial : ℝ))⁻¹ * ‖iteratedDeriv (n + 2) g z₀‖
          ≤ (((n + 2).factorial : ℝ))⁻¹ * (((n + 2).factorial : ℝ) * M / (δ / 2) ^ (n + 2)) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = M / (δ / 2) ^ (n + 2) := by field_simp [hfac_pos.ne']
    have hpow : ‖t‖ ^ n ≤ (δ / 4) ^ n := pow_le_pow_left₀ (norm_nonneg t) ht n
    rw [norm_mul, norm_pow, pow_succ']
    calc ‖((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) g z₀‖ * (‖t‖ * ‖t‖ ^ n)
        ≤ (M / (δ / 2) ^ (n + 2)) * (‖t‖ * (δ / 4) ^ n) :=
          mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hpow (norm_nonneg t)) (by positivity) (by positivity)
      _ = (4 * M / δ ^ 2 * ‖t‖) * (1 / 2 : ℝ) ^ n := by
          rw [show (δ / 4 : ℝ) = (1 / 2 : ℝ) * (δ / 2) by ring, mul_pow, pow_add]
          field_simp [hδ.ne']; ring
  have hgeom : Summable (fun n : ℕ => (4 * M / δ ^ 2 * ‖t‖) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ‖(g (z₀ + t) - (g z₀ + deriv g z₀ * t)) / t‖ ≤
      ∑' n : ℕ, (4 * M / δ ^ 2 * ‖t‖) * (1 / 2 : ℝ) ^ n := by
    rw [← hdiv_sum.tsum_eq]
    exact tsum_of_norm_bounded hgeom.hasSum hterm
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)] at hle
  exact hle.trans_eq (by ring)

/-- Holomorphy in `u` of iterated `v`-derivatives of a bounded separately holomorphic function. -/
lemma differentiableOn_iteratedDeriv_snd {f : ℂ × ℂ → ℂ} {R₀ M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ v ∈ ball (0 : ℂ) R₀, DifferentiableOn ℂ (fun u => f (u, v)) (ball 0 R₀))
    (hv : ∀ u ∈ ball (0 : ℂ) R₀, DifferentiableOn ℂ (fun v => f (u, v)) (ball 0 R₀))
    (hbd : ∀ u ∈ ball (0 : ℂ) R₀, ∀ v ∈ ball (0 : ℂ) R₀, ‖f (u, v)‖ ≤ M) :
    ∀ n : ℕ, ∀ v₀ ∈ ball (0 : ℂ) R₀,
      DifferentiableOn ℂ (fun u => iteratedDeriv n (fun v => f (u, v)) v₀) (ball 0 R₀) := by
  intro n
  induction n with
  | zero =>
    intro v₀ hv₀
    simpa only [iteratedDeriv_zero] using hu v₀ hv₀
  | succ n ih =>
    intro v₀ hv₀
    have hv₀_lt : ‖v₀‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hv₀
    let δ : ℝ := (R₀ - ‖v₀‖) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hball_sub : ball v₀ δ ⊆ ball 0 R₀ := by
      intro w hw; rw [mem_ball, dist_eq_norm] at hw ⊢; rw [sub_zero]
      have htri := norm_add_le (w - v₀) v₀; rw [sub_add_cancel] at htri; dsimp [δ] at hw; linarith
    let Mn : ℝ := (n.factorial : ℝ) * M / (δ / 2) ^ n
    have hMn0 : 0 ≤ Mn := by dsimp [Mn]; positivity
    have hg_diff : ∀ u ∈ ball (0 : ℂ) R₀,
        DifferentiableOn ℂ (fun w => iteratedDeriv n (fun v => f (u, v)) w) (ball v₀ δ) := fun u hu_mem =>
      (differentiableOn_iteratedDeriv isOpen_ball (hv u hu_mem) n).mono hball_sub
    have hg_bd : ∀ u ∈ ball (0 : ℂ) R₀, ∀ w ∈ ball v₀ δ,
        ‖iteratedDeriv n (fun v => f (u, v)) w‖ ≤ Mn := fun u hu_mem w hw => by
      have hcb_w : closedBall w (δ / 2) ⊆ ball 0 R₀ := by
        intro z hz; rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball, dist_eq_norm] at hw ⊢
        rw [sub_zero]
        have h1 := norm_add_le (z - w) w; rw [sub_add_cancel] at h1
        have h2 := norm_add_le (w - v₀) v₀; rw [sub_add_cancel] at h2
        dsimp [δ] at hw hz; linarith
      exact norm_iteratedDeriv_le_of_closedBall (hv u hu_mem) (by linarith : 0 < δ / 2) hcb_w
        (fun z hz => hbd u hu_mem z (hcb_w hz)) n
    let tk : ℕ → ℂ := fun k => ((δ / (4 * ((k : ℝ) + 1)) : ℝ) : ℂ)
    have htk_pos : ∀ k : ℕ, 0 < δ / (4 * ((k : ℝ) + 1)) := fun k => by positivity
    have htk_norm : ∀ k : ℕ, ‖tk k‖ = δ / (4 * ((k : ℝ) + 1)) := fun k => by
      dsimp [tk]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (htk_pos k)]
    have htk_le : ∀ k : ℕ, ‖tk k‖ ≤ δ / 4 := fun k => by
      rw [htk_norm k]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith
    have htk_mem : ∀ k : ℕ, v₀ + tk k ∈ ball (0 : ℂ) R₀ := fun k =>
      hball_sub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith [htk_le k])
    let F : ℕ → ℂ → ℂ := fun k u =>
      (iteratedDeriv n (fun v => f (u, v)) (v₀ + tk k) - iteratedDeriv n (fun v => f (u, v)) v₀) / tk k
    have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (ball 0 R₀) := fun k =>
      ((ih (v₀ + tk k) (htk_mem k)).sub (ih v₀ hv₀)).div_const (tk k)
    have hF_unif : TendstoUniformlyOn F (fun u => iteratedDeriv (n + 1) (fun v => f (u, v)) v₀) atTop (ball 0 R₀) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htend : Tendsto (fun k : ℕ => 2 * Mn / (δ * ((k : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := h1.const_mul (2 * Mn / δ)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
      filter_upwards [htend.eventually (gt_mem_nhds hε)] with k hk u hu_mem
      rw [dist_comm, dist_eq_norm, iteratedDeriv_succ]
      have htk_ne : tk k ≠ 0 := by intro h0; have := htk_norm k; rw [h0, norm_zero] at this; linarith [htk_pos k]
      have h1 := norm_slope_sub_deriv_le hδ hMn0 (hg_diff u hu_mem) (hg_bd u hu_mem) htk_ne (htk_le k)
      have h2 : 8 * Mn / δ ^ 2 * ‖tk k‖ = 2 * Mn / (δ * ((k : ℝ) + 1)) := by
        rw [htk_norm k]; field_simp [hδ.ne']; ring
      linarith
    exact hF_unif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hF_diff) isOpen_ball

/-! ## 2. 2-variable Cauchy–Taylor extraction (`taylor2`) -/

/-- 2-variable Taylor coefficients of `f : ℂ × ℂ → ℂ` at `(0, 0)`. -/
noncomputable def taylor2 (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) : ℂ :=
  iteratedDeriv p.1 (fun u => iteratedDeriv p.2 (fun v => f (u, v)) 0) 0 /
    ((p.1.factorial : ℂ) * (p.2.factorial : ℂ))

/-- Full 2-variable Cauchy–Taylor extraction into `HasS2Norm R` (`R < R₁ < R₀`). -/
theorem taylor2_spec {f : ℂ × ℂ → ℂ} {R₀ R₁ R M : ℝ}
    (hR : 0 < R) (hRR₁ : R < R₁) (hR₁R₀ : R₁ < R₀) (hM : 0 ≤ M)
    (hu : ∀ v ∈ ball (0 : ℂ) R₀, DifferentiableOn ℂ (fun u => f (u, v)) (ball 0 R₀))
    (hv : ∀ u ∈ ball (0 : ℂ) R₀, DifferentiableOn ℂ (fun v => f (u, v)) (ball 0 R₀))
    (hbd : ∀ u ∈ ball (0 : ℂ) R₀, ∀ v ∈ ball (0 : ℂ) R₀, ‖f (u, v)‖ ≤ M) :
    (∀ p : ℕ × ℕ, ‖taylor2 f p‖ ≤ M / R₁ ^ (p.1 + p.2)) ∧
    HasS2Norm R (taylor2 f) ∧
    s2Norm R (taylor2 f) ≤ M / (1 - R / R₁) ^ 2 ∧
    (∀ {u v : ℂ}, ‖u‖ ≤ R → ‖v‖ ≤ R → s2Eval (taylor2 f) u v = f (u, v)) := by
  have hR₁ : 0 < R₁ := lt_trans hR hRR₁
  have hR₀ : 0 < R₀ := lt_trans hR₁ hR₁R₀
  have hcb : closedBall (0 : ℂ) R₁ ⊆ ball 0 R₀ := closedBall_subset_ball hR₁R₀
  have hgn_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun u => iteratedDeriv n (fun v => f (u, v)) 0) (ball 0 R₀) :=
    fun n => differentiableOn_iteratedDeriv_snd hM hu hv hbd n 0 (mem_ball_self hR₀)
  have hgn_bd : ∀ n : ℕ, ∀ u ∈ closedBall (0 : ℂ) R₁,
      ‖iteratedDeriv n (fun v => f (u, v)) 0‖ ≤ (n.factorial : ℝ) * M / R₁ ^ n := fun n u hu_cb =>
    norm_iteratedDeriv_le_of_closedBall (hv u (hcb hu_cb)) hR₁ hcb (fun v hv_cb => hbd u (hcb hu_cb) v (hcb hv_cb)) n
  have hcoeff : ∀ p : ℕ × ℕ, ‖taylor2 f p‖ ≤ M / R₁ ^ (p.1 + p.2) := by
    rintro ⟨m, n⟩
    have hm := norm_iteratedDeriv_le_of_closedBall (hgn_diff n) hR₁ hcb (hgn_bd n) m
    unfold taylor2; dsimp only
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    calc ‖iteratedDeriv m (fun u => iteratedDeriv n (fun v => f (u, v)) 0) 0‖ / ((m.factorial : ℝ) * (n.factorial : ℝ))
        ≤ ((m.factorial : ℝ) * ((n.factorial : ℝ) * M / R₁ ^ n) / R₁ ^ m) / ((m.factorial : ℝ) * (n.factorial : ℝ)) :=
          div_le_div_of_nonneg_right hm (by positivity)
      _ = M / R₁ ^ (m + n) := by rw [pow_add]; field_simp [hmf.ne', hnf.ne', hR₁.ne']
  set q : ℝ := R / R₁
  have hq_lt1 : q < 1 := (div_lt_one hR₁).mpr hRR₁
  have hq_nn : 0 ≤ q := div_nonneg hR.le hR₁.le
  have hgeom : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq_nn hq_lt1
  have hmaj : Summable (fun p : ℕ × ℕ => M * (q ^ p.1 * q ^ p.2)) := by
    refine (summable_prod_of_nonneg fun _ => by positivity).mpr ⟨fun m => (hgeom.mul_left (q ^ m)).mul_left M, ?_⟩
    simp_rw [tsum_mul_left]; exact (hgeom.mul_right _).mul_left M
  have hterm_le : ∀ p : ℕ × ℕ, ‖taylor2 f p‖ * R ^ (p.1 + p.2) ≤ M * (q ^ p.1 * q ^ p.2) := by
    rintro ⟨m, n⟩
    calc ‖taylor2 f (m, n)‖ * R ^ (m + n)
        ≤ (M / R₁ ^ (m + n)) * R ^ (m + n) := mul_le_mul_of_nonneg_right (hcoeff (m, n)) (by positivity)
      _ = M * (q ^ m * q ^ n) := by dsimp [q]; rw [pow_add, pow_add, div_pow, div_pow]; field_simp [hR₁.ne']
  have hs2 : HasS2Norm R (taylor2 f) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hmaj
  have hmaj_sum : ∑' p : ℕ × ℕ, M * (q ^ p.1 * q ^ p.2) = M / (1 - q) ^ 2 := by
    rw [hmaj.tsum_prod' (fun m => (hgeom.mul_left (q ^ m)).mul_left M)]
    have h1 : ∀ m : ℕ, ∑' n : ℕ, M * (q ^ m * q ^ n) = M * q ^ m * (1 - q)⁻¹ := fun m => by
      rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]; ring
    simp_rw [h1, tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
    rw [div_eq_mul_inv, sq, mul_inv]; ring
  have hnorm_le : s2Norm R (taylor2 f) ≤ M / (1 - q) ^ 2 :=
    (hs2.tsum_le_tsum hterm_le hmaj).trans_eq hmaj_sum
  refine ⟨hcoeff, hs2, hnorm_le, ?_⟩
  intro u v hu_le hv_le
  have hu_ball : u ∈ ball (0 : ℂ) R₀ := by rw [mem_ball, dist_zero_right]; linarith
  have hv_ball : v ∈ ball (0 : ℂ) R₀ := by rw [mem_ball, dist_zero_right]; linarith
  have hsum_eval := summable_s2Eval hR.le hs2 hu_le hv_le
  unfold s2Eval
  rw [hsum_eval.tsum_prod' (fun m => hsum_eval.prod_factor m)]
  have hcomm : ∑' m : ℕ, ∑' n : ℕ, taylor2 f (m, n) * u ^ m * v ^ n =
      ∑' n : ℕ, ∑' m : ℕ, taylor2 f (m, n) * u ^ m * v ^ n :=
    (Summable.tsum_comm (f := fun m n => taylor2 f (m, n) * u ^ m * v ^ n) hsum_eval).symm
  rw [hcomm]
  have hinner : ∀ n : ℕ, ∑' m : ℕ, taylor2 f (m, n) * u ^ m * v ^ n =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w => f (u, w)) 0 * v ^ n := fun n => by
    have htu := Complex.hasSum_taylorSeries_on_ball (hgn_diff n) hu_ball
    have htu' : ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun z => iteratedDeriv n (fun w => f (z, w)) 0) 0) * u ^ m =
        iteratedDeriv n (fun w => f (u, w)) 0 := by
      rw [← htu.tsum_eq]; congr 1; funext m; simp only [sub_zero, smul_eq_mul]; ring
    have hrew : (fun m : ℕ => taylor2 f (m, n) * u ^ m * v ^ n) =
        fun m => (((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun z => iteratedDeriv n (fun w => f (z, w)) 0) 0) * u ^ m) *
          ((n.factorial : ℂ)⁻¹ * v ^ n) := by
      funext m; unfold taylor2; dsimp only; rw [div_eq_mul_inv, mul_inv]; ring
    rw [hrew, tsum_mul_right, htu']; ring
  simp_rw [hinner]
  have htv := Complex.hasSum_taylorSeries_on_ball (hv u hu_ball) hv_ball
  rw [← htv.tsum_eq]; congr 1; funext n; simp only [sub_zero, smul_eq_mul]; ring

lemma taylor2_hasOrderGe2 {f : ℂ × ℂ → ℂ}
    (h00 : f (0, 0) = 0) (h10 : deriv (fun u => f (u, 0)) 0 = 0) (h01 : deriv (fun v => f (0, v)) 0 = 0) :
    HasOrderGe 2 (taylor2 f) := by
  rintro ⟨m, n⟩ hlt
  have hcases : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [taylor2, h00]
  · simp [taylor2, iteratedDeriv_zero, iteratedDeriv_one, h10]
  · simp [taylor2, iteratedDeriv_zero, iteratedDeriv_one, h01]

/-- Real-valued holomorphic functions on `ball 0 R₀` have real derivatives on `(-R₀, R₀)`. -/
lemma deriv_real_im_on_ball {g : ℂ → ℂ} {R₀ : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R₀))
    (hreal : ∀ x : ℝ, |x| < R₀ → (g (x : ℂ)).im = 0) :
    ∀ x : ℝ, |x| < R₀ → (deriv g (x : ℂ)).im = 0 := by
  intro x hx
  have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) R₀ := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx
  have hd := (hg.differentiableAt (isOpen_ball.mem_nhds hx_ball)).hasDerivAt
  have ht0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Eventually.mono self_mem_nhdsWithin fun _ ht => Complex.ofReal_ne_zero.mpr ht)
  have hsc : Tendsto (fun t : ℝ => (g ((x + t : ℝ) : ℂ) - g (x : ℂ)) / (t : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv g (x : ℂ))) := by
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht0
    simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul, Complex.ofReal_add] using hslope
  have him := Complex.continuous_im.continuousAt.tendsto.comp hsc
  have hzero : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ((g ((x + t : ℝ) : ℂ) - g (x : ℂ)) / (t : ℂ)).im = 0 := by
    have hnhds : Ioo (-(R₀ - |x|)) (R₀ - |x|) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
    have hxt : |x + t| < R₀ := by
      have h1 : |t| < R₀ - |x| := abs_lt.mpr ht
      exact (abs_add_le x t).trans_lt (by linarith)
    rw [Complex.div_ofReal_im, Complex.sub_im, hreal (x + t) hxt, hreal x hx, sub_self, zero_div]
  exact tendsto_nhds_unique (him.congr' hzero) tendsto_const_nhds

lemma iteratedDeriv_real_im_on_ball {g : ℂ → ℂ} {R₀ : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R₀))
    (hreal : ∀ x : ℝ, |x| < R₀ → (g (x : ℂ)).im = 0) :
    ∀ n : ℕ, ∀ x : ℝ, |x| < R₀ → (iteratedDeriv n g (x : ℂ)).im = 0 := fun n => by
  induction n with
  | zero => intro x hx; simpa using hreal x hx
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    exact deriv_real_im_on_ball (differentiableOn_iteratedDeriv isOpen_ball hg n) ih x hx

lemma taylor2_isReal {f : ℂ × ℂ → ℂ} {R₀ M : ℝ} (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    (hu : ∀ v ∈ ball (0 : ℂ) R₀, DifferentiableOn ℂ (fun u => f (u, v)) (ball 0 R₀))
    (hv : ∀ u ∈ ball (0 : ℂ) R₀, DifferentiableOn ℂ (fun v => f (u, v)) (ball 0 R₀))
    (hbd : ∀ u ∈ ball (0 : ℂ) R₀, ∀ v ∈ ball (0 : ℂ) R₀, ‖f (u, v)‖ ≤ M)
    (hreal : ∀ x y : ℝ, |x| < R₀ → |y| < R₀ → (f (x, y)).im = 0) :
    IsRealS2 (taylor2 f) := by
  rintro ⟨m, n⟩
  have hgn_diff := differentiableOn_iteratedDeriv_snd hM hu hv hbd n 0 (mem_ball_self hR₀)
  have hgn_real : ∀ x : ℝ, |x| < R₀ → (iteratedDeriv n (fun v => f ((x : ℂ), v)) 0).im = 0 := fun x hx => by
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) R₀ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx
    simpa using iteratedDeriv_real_im_on_ball (hv x hx_ball) (fun y hy => hreal x y hx hy) n 0 (by simpa)
  have hnum : (iteratedDeriv m (fun u => iteratedDeriv n (fun v => f (u, v)) 0) 0).im = 0 := by
    simpa using iteratedDeriv_real_im_on_ball hgn_diff hgn_real m 0 (by simpa)
  unfold taylor2; dsimp only
  rw [show ((m.factorial : ℂ) * (n.factorial : ℂ)) = (((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_im, hnum, zero_div]

/-! ## 3. `2 × 2` complex Jacobian matrices -/

/-- The `2 × 2` complex Jacobian matrix of `f : ℂ × ℂ → ℂ × ℂ` at `z`. -/
noncomputable def jacMat (f : ℂ × ℂ → ℂ × ℂ) (z : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let L := fderiv ℂ f z
  !![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2]

lemma jacMat_eq_of_hasFDerivAt {f : ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    {L : ℂ × ℂ →L[ℂ] ℂ × ℂ} (hL : HasFDerivAt f L z)
    (h10 : L (1, 0) = (M 0 0, M 1 0)) (h01 : L (0, 1) = (M 0 1, M 1 1)) :
    jacMat f z = M := by
  unfold jacMat; dsimp only; rw [hL.fderiv, h10, h01]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma jacMat_comp {g f : ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ}
    (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z) :
    jacMat (g ∘ f) z = jacMat g (f z) * jacMat f z := by
  have hcomp : fderiv ℂ (g ∘ f) z = (fderiv ℂ g (f z)).comp (fderiv ℂ f z) :=
    fderiv_comp z hg hf
  have hlin : ∀ (L : ℂ × ℂ →L[ℂ] ℂ × ℂ) (w : ℂ × ℂ),
      L w = w.1 • L (1, 0) + w.2 • L (0, 1) := fun L ⟨a, b⟩ => by
    have hw : (a, b) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  unfold jacMat; dsimp only; rw [hcomp]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ContinuousLinearMap.comp_apply,
      hlin (fderiv ℂ g (f z)) (fderiv ℂ f z (1, 0)),
      hlin (fderiv ℂ g (f z)) (fderiv ℂ f z (0, 1)), mul_comm]

lemma jacMat_id (z : ℂ × ℂ) : jacMat id z = 1 := by
  unfold jacMat; dsimp only; rw [fderiv_id]; ext i j; fin_cases i <;> fin_cases j <;> simp

lemma jacMat_congr_nhds {f g : ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ} (h : f =ᶠ[𝓝 z] g) :
    jacMat f z = jacMat g z := by
  unfold jacMat; dsimp only; rw [h.fderiv_eq]

end SmallParameterStandardMap.ReturnGeom.R02
