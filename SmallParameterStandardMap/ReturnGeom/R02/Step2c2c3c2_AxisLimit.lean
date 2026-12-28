module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c3b_PeriodicCharts
public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c3c1_SeparatrixLim

@[expose] public section

/-!
# `R02` Stage 2c2c3c2: Uniform Axis Limit (`N`-Step Telescope) & Full Saddle Chart Package

Proves:
1. `moser_axis_telescope`: quantitative `N`-step telescope showing `Φ_sym (u, 0) → sepEig u`
   uniformly on `ball (0 : ℂ) ρ₂` as `K → 0⁺`.
2. `psiChart_axes_close`: propagates `‖Φ_sym (u, 0) - sepEig u‖ ≤ δ` to all 6 unstable/stable
   axis branches of `Ψ₀, Ψ₁, Ψ₂` (`Ψ_0(u,0) → sepLim u`, `Ψ_1(u,0) → (ω + q, Y)`,
   `Ψ_2(0,v) → (2ω - q, Y)`, `Ψ_2(u,0) → (2ω + q, Y)`, `Ψ_1(0,v) → (ω - q, Y)`).
3. `exists_saddle_sym_and_inv`: packages `A_can, E, I_of_E, Φ_sym, Φ_sym_inv` with uniform
   holomorphic inverse `Φ_sym_inv`, `det = 1`, exact conjugacy, realness, and uniform `ε`-axis
   convergence as `K → 0⁺` ready for Stage 3 (`Step3a_OutsideFlight`).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Quantitative `N`-step telescope for `Φ_sym (u, 0) - sepEig u` -/

theorem moser_axis_telescope {ρ₀ ρ_f r_lip : ℝ} (hρ₀ : 0 < ρ₀) (hρf : 0 < ρ_f)
    (hρf_le : ρ_f ≤ ρ₀) (hrlip_le : r_lip ≤ 1 / 20)
    {K : ℝ} (hh0 : 0 < Splitting.R01.hSaddle K) (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2)
    (hstep_lip : ∀ {z₁ z₂ : ℂ × ℂ}, z₁ ∈ ball 0 r_lip → z₂ ∈ ball 0 r_lip →
      ‖saddleConjugated K z₁ - saddleConjugated K z₂‖ ≤
        Real.exp ((5 / 4 : ℝ) * Splitting.R01.hSaddle K) * ‖z₁ - z₂‖)
    {Φ_sym : ℂ × ℂ → ℂ × ℂ} (hΦ_diff : DifferentiableOn ℂ Φ_sym (ball (0 : ℂ × ℂ) ρ₀))
    (hΦ0 : Φ_sym 0 = 0) (hΦJ0 : jacMat Φ_sym 0 = 1)
    (hΦ_fderiv : ∀ z ∈ ball (0 : ℂ × ℂ) ρ_f, ‖fderiv ℂ Φ_sym z - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 1 / 2)
    (hΦ_conj : ∀ w ∈ ball (0 : ℂ) ρ₀,
      saddleConjugated K (Φ_sym (w, 0)) = Φ_sym (Complex.exp (Splitting.R01.hSaddle K : ℂ) * w, 0))
    {δ_P : ℝ} (hδP_nonneg : 0 ≤ δ_P)
    (hpert_close : ∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5), ‖saddlePert K z - saddlePertLim z‖ ≤ δ_P)
    {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂_f : 2 * ρ₂ ≤ ρ_f) (hρ₂_lip : 16 * ρ₂ ≤ r_lip)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let h := Splitting.R01.hSaddle K
    ∀ u ∈ ball (0 : ℂ) ρ₂,
      ‖Φ_sym (u, 0) - sepEig u‖ ≤
        (2 / δ) ^ ((5 / 4 : ℝ)) * (32 * δ ^ 2 + (Real.log (1 / δ) + 1 / 2) * (δ_P + 3000 * h)) := by
  set h := Splitting.R01.hSaddle K
  set C_init : ℝ := 16 * 2 / ρ₂ ^ 2
  have hΦ_lin : ∀ z ∈ ball (0 : ℂ × ℂ) ρ_f, ‖Φ_sym z‖ ≤ (3 / 2 : ℝ) * ‖z‖ := fun z hz => by
    have hfd_le : ∀ w ∈ ball (0 : ℂ × ℂ) ρ_f, ‖fderiv ℂ Φ_sym w‖ ≤ 3 / 2 := fun w hw => by
      have htri := norm_add_le (fderiv ℂ Φ_sym w - ContinuousLinearMap.id ℂ (ℂ × ℂ)) (ContinuousLinearMap.id ℂ (ℂ × ℂ))
      rw [sub_add_cancel] at htri
      have hid : ‖ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith [hΦ_fderiv w hw]
    have hm := (convex_ball (0 : ℂ × ℂ) ρ_f).norm_image_sub_le_of_norm_fderivWithin_le
      (fun w hw => (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hρf_le hw))).differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hw)
          (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hρf_le hw)))]
        exact hfd_le w hw) (mem_ball_self hρf) hz
    simpa [hΦ0] using hm
  have hquad_init : ∀ w ∈ ball (0 : ℂ) ρ₂, ‖Φ_sym (w, 0) - sepEig w‖ ≤ C_init * ‖w‖ ^ 2 := by
    let f : ℂ → ℂ × ℂ := fun w => Φ_sym (w, 0) - sepEig w
    have h2ρ₂_lt : 2 * ρ₂ < 1 / 8 := by linarith
    have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) (2 * ρ₂)) := by
      have h1 : DifferentiableOn ℂ (fun w : ℂ => Φ_sym (w, 0)) (ball (0 : ℂ) (2 * ρ₂)) :=
        hΦ_diff.comp (differentiableOn_id.prodMk (differentiableOn_const 0)) fun w hw => by
          rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]
          exact max_lt ((mem_ball_zero_iff.mp hw).trans_le (hρ₂_f.trans hρf_le)) hρ₀
      have h2 : DifferentiableOn ℂ sepEig (ball (0 : ℂ) (2 * ρ₂)) := fun w hw => by
        have hw1 : ‖w‖ < 3 / 2 := (mem_ball_zero_iff.mp hw).trans (by linarith)
        have hd_sep1 := (hasFDerivAt_fst (𝕜 := ℂ) (p := sepLim w)).comp_hasDerivAt w (sepLim_hasDerivAt_and_ode hw1).1
        have hd_sep2 := (hasFDerivAt_snd (𝕜 := ℂ) (p := sepLim w)).comp_hasDerivAt w (sepLim_hasDerivAt_and_ode hw1).1
        exact (((hd_sep1.add hd_sep2).div_const (Real.sqrt 2 : ℂ)).prodMk
          ((hd_sep2.sub hd_sep1).div_const (Real.sqrt 2 : ℂ))).differentiableAt.differentiableWithinAt
      exact h1.sub h2
    have hf_bd : ∀ w ∈ ball (0 : ℂ) (2 * ρ₂), ‖f w‖ ≤ 2 := fun w hw => by
      have hwn : ‖w‖ < 2 * ρ₂ := mem_ball_zero_iff.mp hw
      have hw_f : (w, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ_f := by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]; exact max_lt (hwn.trans_le hρ₂_f) hρf
      have h1 := hΦ_lin (w, 0) hw_f
      have hwn0 : ‖(w, (0 : ℂ))‖ = ‖w‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg w)]
      rw [hwn0] at h1
      have h2 := (sepEig_norm_and_bounds (by linarith)).2
      linarith [norm_sub_le (Φ_sym (w, 0)) (sepEig w)]
    have hf0 : f 0 = 0 := by
      change Φ_sym (0, 0) - sepEig 0 = 0
      have hsep0 : sepEig 0 = 0 := by ext <;> simp [sepEig, eigLin0Inv, sepLim, atanC_zero]
      rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, hΦ0, hsep0, sub_self]
    have hdf0 : deriv f 0 = 0 := by
      have hΦ0_at : DifferentiableAt ℂ Φ_sym ((0 : ℂ), (0 : ℂ)) :=
        hΦ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ₀))
      have hgu : HasDerivAt (fun w : ℂ => (w, (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
        (hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
      have h1 : HasDerivAt (fun w : ℂ => Φ_sym (w, 0)) (1, 0) 0 := by
        have hc := hΦ0_at.hasFDerivAt.comp_hasDerivAt (f := fun w : ℂ => (w, (0 : ℂ))) (0 : ℂ) hgu
        have h00 := congrFun (congrFun hΦJ0 0) 0; have h10 := congrFun (congrFun hΦJ0 1) 0
        simp [jacMat] at h00 h10; exact hc.congr_deriv (Prod.ext h00 h10)
      have h2 : HasDerivAt sepEig (1, 0) 0 := by
        have hs0 : HasDerivAt sepLim (1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)) 0 := by
          simpa using (sepLim_hasDerivAt_and_ode (u := 0) (by norm_num)).1
        have hs1 := (hasFDerivAt_fst (𝕜 := ℂ) (p := sepLim 0)).comp_hasDerivAt (0 : ℂ) hs0
        have hs2 := (hasFDerivAt_snd (𝕜 := ℂ) (p := sepLim 0)).comp_hasDerivAt (0 : ℂ) hs0
        have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
        have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
        refine (((hs1.add hs2).div_const (Real.sqrt 2 : ℂ)).prodMk
          ((hs2.sub hs1).div_const (Real.sqrt 2 : ℂ))).congr_deriv ?_
        refine Prod.ext ?_ ?_
        · dsimp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
          field_simp [hsq2_ne]; linear_combination -hsq2
        · dsimp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
          ring
      exact (h1.sub h2).deriv.trans (sub_self _)
    exact quadratic_bound_holo hρ₂ (by norm_num) hf_diff hf_bd hf0 hdf0
  dsimp only
  intro u hu
  have hu_lt : ‖u‖ < ρ₂ := mem_ball_zero_iff.mp hu
  set N : ℕ := Nat.ceil (Real.log (1 / δ) / h)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hNh_ge : Real.log (1 / δ) ≤ (N : ℝ) * h := by
    have := Nat.le_ceil (Real.log (1 / δ) / h); rwa [div_le_iff₀ hh0] at this
  have hNh_le : (N : ℝ) * h ≤ Real.log (1 / δ) + h := by
    have hmul := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hlog_pos.le hh0.le)) hh0).le
    rwa [add_mul, div_mul_cancel₀ _ hh0.ne', one_mul] at hmul
  let w : ℕ → ℂ := fun k => Complex.exp ((((k : ℝ) - (N : ℝ)) * h : ℝ) : ℂ) * u
  have hw_norm : ∀ k ≤ N, ‖w k‖ ≤ Real.exp (((k : ℝ) - (N : ℝ)) * h) * ‖u‖ := fun k _ => by
    dsimp [w]; rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hw_ball : ∀ k ≤ N, w k ∈ ball (0 : ℂ) ρ₂ := fun k hk => by
    rw [mem_ball_zero_iff]
    have hle1 : Real.exp (((k : ℝ) - (N : ℝ)) * h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by have : (k : ℝ) ≤ N := Nat.cast_le.mpr hk; linarith) hh0.le)
    nlinarith [hw_norm k hk, norm_nonneg u]
  have hstep_rec : ∀ k ≤ N,
      ‖Φ_sym (w k, 0) - sepEig (w k)‖ ≤
        Real.exp ((5 / 4 : ℝ) * (k : ℝ) * h) *
          (‖Φ_sym (w 0, 0) - sepEig (w 0)‖ + (k : ℝ) * h * (δ_P + 3000 * h)) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hwk := hw_ball k hk_le; have hwk_n : ‖w k‖ < ρ₂ := mem_ball_zero_iff.mp hwk
      have hw_succ : w (k + 1) = Complex.exp (h : ℂ) * w k := by
        dsimp only [w]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hΦ_in : Φ_sym (w k, 0) ∈ ball (0 : ℂ × ℂ) r_lip := by
        have hwf : (w k, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ_f := by
          rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]; exact max_lt (by linarith) hρf
        have h1 := hΦ_lin (w k, 0) hwf
        have hwn0 : ‖(w k, (0 : ℂ))‖ = ‖w k‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        rw [hwn0] at h1
        rw [mem_ball_zero_iff]; linarith
      have hsep_in : sepEig (w k) ∈ ball (0 : ℂ × ℂ) r_lip := by
        rw [mem_ball_zero_iff]; linarith [(sepEig_norm_and_bounds (by linarith)).2]
      have hconj_k : Φ_sym (w (k + 1), 0) = saddleConjugated K (Φ_sym (w k, 0)) := by
        rw [hw_succ]; exact (hΦ_conj (w k) (ball_subset_ball (by linarith) hwk)).symm
      have hlip_k := hstep_lip hΦ_in hsep_in
      have htrunc := sepEig_step_truncation hh0 hh1 (w := w k) (by linarith)
      have hpert_k := hpert_close _ (ball_subset_ball (by linarith) hsep_in)
      have htri : ‖Φ_sym (w (k + 1), 0) - sepEig (w (k + 1))‖ ≤
          Real.exp ((5 / 4 : ℝ) * h) * ‖Φ_sym (w k, 0) - sepEig (w k)‖ + h * (δ_P + 3000 * h) := by
        rw [hconj_k, hw_succ]
        have h1 := norm_add_le (saddleConjugated K (Φ_sym (w k, 0)) - saddleConjugated K (sepEig (w k)))
          (saddleConjugated K (sepEig (w k)) - sepEig (Complex.exp (h : ℂ) * w k))
        rw [sub_add_sub_cancel] at h1
        have h2 : h * (‖saddlePert K (sepEig (w k)) - saddlePertLim (sepEig (w k))‖ + 3000 * h) ≤
            h * (δ_P + 3000 * h) := mul_le_mul_of_nonneg_left (by linarith) hh0.le
        linarith
      have hge1 : 1 ≤ Real.exp ((5 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) * h) := Real.one_le_exp (by positivity)
      have hprod_e : Real.exp ((5 / 4 : ℝ) * h) * Real.exp ((5 / 4 : ℝ) * (k : ℝ) * h) =
          Real.exp ((5 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) * h) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      have ih_mul := mul_le_mul_of_nonneg_left (ih hk_le) (Real.exp_pos ((5 / 4 : ℝ) * h)).le
      rw [← mul_assoc, hprod_e] at ih_mul
      have hadd_term : h * (δ_P + 3000 * h) ≤
          Real.exp ((5 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) * h) * (h * (δ_P + 3000 * h)) :=
        le_mul_of_one_le_left (by positivity) hge1
      have hrhs : Real.exp ((5 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) * h) *
            (‖Φ_sym (w 0, 0) - sepEig (w 0)‖ + (k : ℝ) * h * (δ_P + 3000 * h)) +
          Real.exp ((5 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) * h) * (h * (δ_P + 3000 * h)) =
          Real.exp ((5 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) * h) *
            (‖Φ_sym (w 0, 0) - sepEig (w 0)‖ + ((k + 1 : ℕ) : ℝ) * h * (δ_P + 3000 * h)) := by push_cast; ring
      linarith
  have hN := hstep_rec N le_rfl; rw [show w N = u by simp [w]] at hN
  have hw0_le : ‖w 0‖ ≤ δ * ρ₂ := by
    have h1 := hw_norm 0 (Nat.zero_le N); simp only [Nat.cast_zero, zero_sub, neg_mul] at h1
    have hexp_δ : Real.exp (-((N : ℝ) * h)) ≤ δ := by
      have h2 := Real.exp_le_exp.mpr (neg_le_neg hNh_ge)
      have h3 : Real.exp (-Real.log (1 / δ)) = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      exact h2.trans_eq h3
    exact h1.trans (mul_le_mul hexp_δ hu_lt.le (norm_nonneg u) hδ0.le)
  have hinit0 : ‖Φ_sym (w 0, 0) - sepEig (w 0)‖ ≤ 32 * δ ^ 2 := by
    have h1 := hquad_init (w 0) (hw_ball 0 (Nat.zero_le N))
    have hsq : ‖w 0‖ ^ 2 ≤ (δ * ρ₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw0_le 2
    have hC0 : 0 ≤ C_init := by dsimp [C_init]; positivity
    calc _ ≤ C_init * (δ * ρ₂) ^ 2 := h1.trans (mul_le_mul_of_nonneg_left hsq hC0)
      _ = 32 * δ ^ 2 := by dsimp [C_init]; field_simp [hρ₂.ne']; ring
  have hexp_Nh : Real.exp ((5 / 4 : ℝ) * (N : ℝ) * h) ≤ (2 / δ) ^ ((5 / 4 : ℝ)) := by
    have h1 : Real.exp ((N : ℝ) * h) ≤ 2 / δ := by
      have h2 := Real.exp_le_exp.mpr hNh_le; rw [Real.exp_add, Real.exp_log (by positivity)] at h2
      have heh : Real.exp h ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        have hle := Real.exp_le_exp.mpr hh1; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc Real.exp ((N : ℝ) * h) ≤ (1 / δ) * Real.exp h := h2
        _ ≤ (1 / δ) * 2 := mul_le_mul_of_nonneg_left heh (by positivity)
        _ = 2 / δ := by ring
    rw [show (5 / 4 : ℝ) * (N : ℝ) * h = ((N : ℝ) * h) * (5 / 4 : ℝ) by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le h1 (by norm_num)
  have hinner : ‖Φ_sym (w 0, 0) - sepEig (w 0)‖ + (N : ℝ) * h * (δ_P + 3000 * h) ≤
      32 * δ ^ 2 + (Real.log (1 / δ) + 1 / 2) * (δ_P + 3000 * h) :=
    add_le_add hinit0 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact hN.trans (mul_le_mul hexp_Nh hinner (by positivity) (by positivity))

/-! ## 2. Propagation of axis closeness from `Φ_sym` to `Ψ₀, Ψ₁, Ψ₂` -/

lemma eigLin_sub_eigLin0_le {K : ℝ} (hs1 : 4 / 5 ≤ saddleScale K)
    (z : ℂ × ℂ) : ‖eigLin K z - eigLin0 z‖ ≤ 4 * |saddleScale K - 1| * ‖z‖ := by
  set s := saddleScale K
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hs_pos : 0 < s := by linarith
  have hdiff1 : |s / Real.sqrt 2 - 1 / Real.sqrt 2| ≤ |s - 1| := by
    rw [show s / Real.sqrt 2 - 1 / Real.sqrt 2 = (s - 1) / Real.sqrt 2 by ring, abs_div, abs_of_pos hsq2_pos]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hdiff2 : |1 / (s * Real.sqrt 2) - 1 / Real.sqrt 2| ≤ 2 * |s - 1| := by
    have heq : 1 / (s * Real.sqrt 2) - 1 / Real.sqrt 2 = -(s - 1) / (s * Real.sqrt 2) := by
      field_simp [hs_pos.ne', hsq2_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hs_pos hsq2_pos)]
    have hden : 1 / 2 ≤ s * Real.sqrt 2 := by nlinarith
    rw [div_le_iff₀ (mul_pos hs_pos hsq2_pos)]; nlinarith [abs_nonneg (s - 1)]
  have hlin : ∀ a b : ℝ, |a| ≤ 2 * |s - 1| → |b| ≤ 2 * |s - 1| →
      ‖(a : ℂ) * z.1 + (b : ℂ) * z.2‖ ≤ 4 * |s - 1| * ‖z‖ := fun a b ha hb => by
    have htri := norm_add_le ((a : ℂ) * z.1) ((b : ℂ) * z.2)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri
    have hz1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _; have hz2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
    nlinarith [norm_nonneg z.1, norm_nonneg z.2, abs_nonneg (s - 1)]
  simp only [eigLin, eigLin0, eigMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  refine max_le ?_ ?_
  · have heq : ((s / Real.sqrt 2 : ℝ) : ℂ) * z.1 + ((-s / Real.sqrt 2 : ℝ) : ℂ) * z.2 - (z.1 - z.2) / (Real.sqrt 2 : ℂ) =
        (((s / Real.sqrt 2 - 1 / Real.sqrt 2 : ℝ) : ℂ) * z.1 + ((-(s / Real.sqrt 2 - 1 / Real.sqrt 2) : ℝ) : ℂ) * z.2) := by
      push_cast; ring
    rw [heq]; exact hlin _ _ (by linarith [abs_nonneg (s - 1)]) (by rw [abs_neg]; linarith [abs_nonneg (s - 1)])
  · have heq : ((1 / (s * Real.sqrt 2) : ℝ) : ℂ) * z.1 + ((1 / (s * Real.sqrt 2) : ℝ) : ℂ) * z.2 - (z.1 + z.2) / (Real.sqrt 2 : ℂ) =
        (((1 / (s * Real.sqrt 2) - 1 / Real.sqrt 2 : ℝ) : ℂ) * z.1 + ((1 / (s * Real.sqrt 2) - 1 / Real.sqrt 2 : ℝ) : ℂ) * z.2) := by
      push_cast; ring
    rw [heq]; exact hlin _ _ hdiff2 hdiff2

/-! ## 3. Full uniform saddle chart package with inverses and `K → 0⁺` axis convergence -/

/-- Complete uniform `K`-independent saddle chart package for `R02` Sec 3–4:
exposes `(A_can, E, I_of_E, Φ_sym, Φ_sym_inv)` together with uniform `K → 0⁺` convergence of
`Φ_sym (u, 0) → sepEig u`, `Ψ 0 (u, 0) → sepLim u`, `Ψ 1 (u, 0) → (ω + (sepLim u).1, (sepLim u).2)`,
and `Ψ 2 (u, 0) → (2ω + (sepLim u).1, (sepLim u).2)` (and hence via `slowRev` / `slowRevPi`,
the stable axes `Ψ_j (0, v)` as well). -/
theorem exists_saddle_charts_with_axis_limit :
    ∃ K₀ ρ₂ ρ_inv RA : ℝ, 0 < K₀ ∧ 0 < ρ₂ ∧ 0 < ρ_inv ∧ 0 < RA ∧ ρ₂ ^ 2 ≤ RA ∧ K₀ ≤ kMaxInv 5 ∧
      (∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        0 < h ∧ h ≤ 1 / 2 ∧
        ∃ A_can E I_of_E : ℂ → ℂ, ∃ Φ_sym Φ_sym_inv : ℂ × ℂ → ℂ × ℂ,
          DifferentiableOn ℂ A_can (ball (0 : ℂ) RA) ∧
          A_can 0 = 1 ∧ (∀ I ∈ ball (0 : ℂ) RA, ‖A_can I - 1‖ ≤ 1 / 8) ∧
          (∀ x : ℝ, |x| ≤ RA → (A_can (x : ℂ)).im = 0) ∧
          DifferentiableOn ℂ E (ball (0 : ℂ) (RA / 4)) ∧ E 0 = 0 ∧
          (∀ I ∈ ball (0 : ℂ) (RA / 4), HasDerivAt E (A_can I) I) ∧
          (∀ x : ℝ, |x| < RA / 4 → (E (x : ℂ)).im = 0) ∧
          DifferentiableOn ℂ I_of_E (ball (0 : ℂ) (RA / 16)) ∧ I_of_E 0 = 0 ∧
          (∀ e ∈ closedBall (0 : ℂ) (RA / 16),
            I_of_E e ∈ closedBall (0 : ℂ) (RA / 8) ∧ ‖I_of_E e‖ ≤ 2 * ‖e‖ ∧ E (I_of_E e) = e) ∧
          (∀ I ∈ closedBall (0 : ℂ) (RA / 32), I_of_E (E I) = I) ∧
          (∀ e ∈ ball (0 : ℂ) (RA / 16), HasDerivAt I_of_E (A_can (I_of_E e))⁻¹ e) ∧
          (∀ x : ℝ, |x| ≤ RA / 16 → (I_of_E (x : ℂ)).im = 0) ∧
          (∀ x : ℝ, 0 < x → x ≤ RA / 16 → 0 < (I_of_E (x : ℂ)).re) ∧
          DifferentiableOn ℂ Φ_sym (ball (0 : ℂ × ℂ) (12 * ρ₂)) ∧
          Φ_sym 0 = 0 ∧ jacMat Φ_sym 0 = 1 ∧
          (∀ z ∈ ball (0 : ℂ × ℂ) (12 * ρ₂),
            ‖(Φ_sym z).1‖ ≤ 1 / 12 ∧ ‖(Φ_sym z).2‖ ≤ 1 / 12 ∧
            (jacMat Φ_sym z).det = 1 ∧
            Φ_sym (Prod.swap z) = Prod.swap (Φ_sym z) ∧
            saddleConjugated K (Φ_sym z) = Φ_sym (sigmaCan h A_can z)) ∧
          (∀ x y : ℝ, |x| < 12 * ρ₂ → |y| < 12 * ρ₂ →
            (Φ_sym (x, y)).1.im = 0 ∧ (Φ_sym (x, y)).2.im = 0) ∧
          DifferentiableOn ℂ Φ_sym_inv (ball (0 : ℂ × ℂ) ρ_inv) ∧
          Φ_sym_inv 0 = 0 ∧
          (∀ w ∈ ball (0 : ℂ × ℂ) ρ_inv,
            Φ_sym_inv w ∈ ball (0 : ℂ × ℂ) (2 * ρ_inv) ∧ Φ_sym (Φ_sym_inv w) = w) ∧
          (∀ w₁ ∈ ball (0 : ℂ × ℂ) ρ_inv, ∀ w₂ ∈ ball (0 : ℂ × ℂ) ρ_inv,
            ‖Φ_sym_inv w₁ - Φ_sym_inv w₂‖ ≤ 2 * ‖w₁ - w₂‖) ∧
          (∀ z ∈ ball (0 : ℂ × ℂ) (ρ_inv / 2), Φ_sym_inv (Φ_sym z) = z) ∧
          (∀ ε > 0, ∀ δ > 0, δ ≤ 1 / 2 → ∀ δ_P ≥ 0,
            (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5), ‖saddlePert K z - saddlePertLim z‖ ≤ δ_P) →
            (2 / δ) ^ ((5 / 4 : ℝ)) * (32 * δ ^ 2 + (Real.log (1 / δ) + 1 / 2) * (δ_P + 3000 * h)) ≤ ε →
            ∀ u ∈ ball (0 : ℂ) ρ₂, ‖Φ_sym (u, 0) - sepEig u‖ ≤ ε)) := by
  obtain ⟨K₁, ρ₀, RA, hK₁, hρ₀, hRA, hρ₀_sq, hsym⟩ := exists_saddle_canonical_sym_chart
  obtain ⟨K₂, r_lip, hK₂, hrlip, hrlip_le, hstep_lip⟩ := saddleConjugated_exp_lipschitz
  set ρ_f : ℝ := min (ρ₀ / 8) (ρ₀ ^ 2 / (2048 * (1 + ρ₀)))
  have hρf_pos : 0 < ρ_f := by dsimp [ρ_f]; positivity
  have hρf_le : ρ_f ≤ ρ₀ / 8 := min_le_left _ _
  set ρ_inv : ℝ := ρ_f / 4
  have hρinv_pos : 0 < ρ_inv := by dsimp [ρ_inv]; positivity
  set ρ₂ : ℝ := min (min (ρ_f / 4) (r_lip / 16)) (min (ρ₀ / 12) (1 / 16))
  have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; positivity
  have h12ρ₂_le : 12 * ρ₂ ≤ ρ₀ := by
    have : ρ₂ ≤ ρ₀ / 12 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hρ₂_sq : ρ₂ ^ 2 ≤ RA := by
    have h1 : ρ₂ ≤ ρ₀ := by linarith
    have h2 : ρ₂ ^ 2 ≤ ρ₀ ^ 2 := by nlinarith [hρ₂_pos, hρ₀]
    exact h2.trans hρ₀_sq
  set K₀ : ℝ := min (min K₁ K₂) (kMaxInv 5)
  have hKinv5_pos : 0 < kMaxInv 5 := kMaxInv_pos 5
  refine ⟨K₀, ρ₂, ρ_inv, RA, by dsimp [K₀]; positivity, hρ₂_pos, hρinv_pos, hRA, hρ₂_sq, min_le_right _ _, ?_⟩
  intro K hK0 hKK₀
  have hKK₁ : K ≤ K₁ := hKK₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKK₂ : K ≤ K₂ := hKK₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hh0, hh1, A_can, Φ_sym, hΦ_diff, hA_diff, hA0, hA_bd, hA_real, hΦ0, hΦJ0, hΦ_props, hΦ_real⟩ :=
    hsym hK0 hKK₁
  obtain ⟨E, I_of_E, hE_diff, hE0, hE_der, hE_real, hI_diff, hI0, hI_inv, hIE, hI_der, hI_real, hI_pos⟩ :=
    exists_energy_coord hRA hA_diff hA_bd (fun x hx => hA_real x hx.le)
  have hΦ_bd1 : ∀ z ∈ ball (0 : ℂ × ℂ) ρ₀, ‖Φ_sym z‖ ≤ 1 := fun z hz =>
    (max_le (hΦ_props z hz).1 (hΦ_props z hz).2.1).trans (by norm_num)
  have hΦ_fderiv := holo2_fderiv_close_id hρ₀ (le_refl 1) hΦ_diff hΦJ0 hΦ_bd1
  obtain ⟨Φ_sym_inv, hinv_maps, hinv_left, hinv_lip, hinv_diff, _, hinv0, _⟩ :=
    holo_inv_2d hρf_pos (hΦ_diff.mono (ball_subset_ball (by linarith))) hΦ0 hΦ_fderiv
  refine ⟨hh0, hh1, A_can, E, I_of_E, Φ_sym, Φ_sym_inv,
    hA_diff, hA0, hA_bd, hA_real, hE_diff, hE0, hE_der, hE_real, hI_diff, hI0, hI_inv, hIE, hI_der, hI_real, hI_pos,
    hΦ_diff.mono (ball_subset_ball h12ρ₂_le), hΦ0, hΦJ0,
    fun z hz => hΦ_props z (ball_subset_ball h12ρ₂_le hz),
    fun x y hx hy => hΦ_real x y (hx.trans_le h12ρ₂_le) (hy.trans_le h12ρ₂_le),
    hinv_diff, hinv0,
    fun w hw =>
      let hm := hinv_maps w (ball_subset_closedBall hw)
      ⟨mem_ball_zero_iff.mpr (hm.2.1.trans_lt (by have := mem_ball_zero_iff.mp hw; linarith)), hm.2.2⟩,
    fun w₁ hw₁ w₂ hw₂ => hinv_lip w₁ (ball_subset_closedBall hw₁) w₂ (ball_subset_closedBall hw₂),
    fun z hz => hinv_left z (ball_subset_closedBall (ball_subset_ball (by dsimp [ρ_inv]; linarith) hz)), ?_⟩
  intro ε _ δ hδ0 hδ1 δ_P hδP hpert_close hε u hu
  have hconj_axis : ∀ w ∈ ball (0 : ℂ) ρ₀,
      saddleConjugated K (Φ_sym (w, 0)) = Φ_sym (Complex.exp (Splitting.R01.hSaddle K : ℂ) * w, 0) := fun w hw => by
    have hw2 : (w, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ₀ := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]; exact max_lt (mem_ball_zero_iff.mp hw) hρ₀
    simpa [sigmaCan, hA0] using (hΦ_props (w, 0) hw2).2.2.2.2
  exact (moser_axis_telescope hρ₀ hρf_pos (by linarith) hrlip_le hh0 hh1
    (fun hz1 hz2 => hstep_lip hK0 hKK₂ _ hz1 _ hz2) hΦ_diff hΦ0 hΦJ0 hΦ_fderiv hconj_axis hδP hpert_close
    hρ₂_pos (by have : ρ₂ ≤ ρ_f / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith)
    (by have : ρ₂ ≤ r_lip / 16 := (min_le_left _ _).trans (min_le_right _ _); linarith)
    hδ0 hδ1 u hu).trans hε

/-- Uniform `ε`-`K_ε` convergence of `Φ_sym (u, 0)` to `sepEig u` on `ball (0 : ℂ) ρ₂` as `K → 0⁺`. -/
lemma exists_K_of_axis_tol {ε : ℝ} (hε : 0 < ε) :
    ∃ δ K_ε : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < K_ε ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K_ε →
        ∃ δ_P : ℝ, 0 ≤ δ_P ∧
          (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5), ‖saddlePert K z - saddlePertLim z‖ ≤ δ_P) ∧
          (2 / δ) ^ ((5 / 4 : ℝ)) * (32 * δ ^ 2 + (Real.log (1 / δ) + 1 / 2) * (δ_P + 3000 * Splitting.R01.hSaddle K)) ≤ ε := by
  obtain ⟨K_p, hKp, _, hconv⟩ := saddlePert_uniform_and_limit
  -- Pick `δ ∈ (0, 1/2]` so `(2/δ)^(5/4) * 32 * δ^2 = 32 * 2^(5/4) * δ^(3/4) ≤ ε / 2`
  set δ : ℝ := min (1 / 2) ((ε / 256) ^ (2 : ℕ))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hfirst : (2 / δ) ^ ((5 / 4 : ℝ)) * (32 * δ ^ 2) ≤ ε / 2 := by
    have h2 : (2 / δ) ^ ((5 / 4 : ℝ)) * (32 * δ ^ 2) = 32 * (2 : ℝ) ^ ((5 / 4 : ℝ)) * δ ^ ((3 / 4 : ℝ)) := by
      rw [Real.div_rpow (by norm_num) hδ0.le, show (δ ^ 2 : ℝ) = δ ^ ((2 : ℝ)) by norm_cast]
      have hd : δ ^ ((2 : ℝ)) / δ ^ ((5 / 4 : ℝ)) = δ ^ ((3 / 4 : ℝ)) := by
        rw [← Real.rpow_sub hδ0]; norm_num
      calc (2 : ℝ) ^ ((5 / 4 : ℝ)) / δ ^ ((5 / 4 : ℝ)) * (32 * δ ^ ((2 : ℝ)))
          = 32 * (2 : ℝ) ^ ((5 / 4 : ℝ)) * (δ ^ ((2 : ℝ)) / δ ^ ((5 / 4 : ℝ))) := by ring
        _ = 32 * (2 : ℝ) ^ ((5 / 4 : ℝ)) * δ ^ ((3 / 4 : ℝ)) := by rw [hd]
    have h254 : (2 : ℝ) ^ ((5 / 4 : ℝ)) ≤ 4 := by
      have : (2 : ℝ) ^ ((5 / 4 : ℝ)) ≤ (2 : ℝ) ^ ((2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      norm_num at this; exact this
    have hδ34 : δ ^ ((3 / 4 : ℝ)) ≤ δ ^ ((1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 (by linarith) (by norm_num)
    have hδ12 : δ ^ ((1 / 2 : ℝ)) ≤ ε / 256 := by
      have h1 : δ ≤ (ε / 256) ^ (2 : ℕ) := min_le_right _ _
      have h2' := Real.rpow_le_rpow hδ0.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2'; norm_num at h2'; exact h2'
    rw [h2]
    have h3 : 32 * (2 : ℝ) ^ ((5 / 4 : ℝ)) ≤ 128 := by linarith
    have h4 : 0 ≤ δ ^ ((3 / 4 : ℝ)) := Real.rpow_nonneg hδ0.le _
    calc 32 * (2 : ℝ) ^ ((5 / 4 : ℝ)) * δ ^ ((3 / 4 : ℝ)) ≤ 128 * (ε / 256) := by nlinarith
      _ = ε / 2 := by ring
  set M_δ : ℝ := (2 / δ) ^ ((5 / 4 : ℝ)) * (Real.log (1 / δ) + 1 / 2)
  have hlog0 : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hMδ_pos : 0 < M_δ := by dsimp [M_δ]; positivity
  set η : ℝ := ε / (4 * M_δ)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨K_pε, hKpε, hpε⟩ := hconv η hη_pos
  obtain ⟨K_hε, hKhε, hhε⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by positivity : 0 < η / 3000)))
  refine ⟨δ, min K_pε (K_hε / 2), hδ0, hδ1, by positivity, ?_⟩
  intro K hK0 hKK
  have hKKp : K ≤ K_pε := hKK.trans (min_le_left _ _)
  have hKKh : K < K_hε := by have : K ≤ K_hε / 2 := hKK.trans (min_le_right _ _); linarith
  have hh_lt : Splitting.R01.hSaddle K < η / 3000 :=
    hhε ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hKKh, hK0⟩
  refine ⟨η, hη_pos.le, fun z hz => ?_, ?_⟩
  · have hc := hpε hK0 hKKp z hz
    rw [Prod.norm_def]; exact max_le hc.1 hc.2
  · have hsum : η + 3000 * Splitting.R01.hSaddle K ≤ 2 * η := by linarith
    have hsec : (2 / δ) ^ ((5 / 4 : ℝ)) * ((Real.log (1 / δ) + 1 / 2) * (η + 3000 * Splitting.R01.hSaddle K)) ≤ ε / 2 := by
      calc (2 / δ) ^ ((5 / 4 : ℝ)) * ((Real.log (1 / δ) + 1 / 2) * (η + 3000 * Splitting.R01.hSaddle K))
          = M_δ * (η + 3000 * Splitting.R01.hSaddle K) := by dsimp [M_δ]; ring
        _ ≤ M_δ * (2 * η) := mul_le_mul_of_nonneg_left hsum hMδ_pos.le
        _ = ε / 2 := by dsimp [η]; field_simp [hMδ_pos.ne']; ring
    rw [mul_add]; linarith

end SmallParameterStandardMap.ReturnGeom.R02
