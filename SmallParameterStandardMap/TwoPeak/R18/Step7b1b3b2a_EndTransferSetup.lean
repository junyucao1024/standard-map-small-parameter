module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b1_WindowGermConv
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b3b1_ArmRealMatch

@[expose] public section

/-!
# `R18` Step 7b1b3b2a: End-to-End Transfer Setup, Uniform Constants & Frame Bounds

1. Explicit `SL(2, ℂ)` adjugate inverse `cMatInv` and Cauchy / matrix-product / frame-entry helpers.
2. Uniform end-transfer constants `endTransferRadius`, `endFrameBound`, `endShearRemBound`
   depending ONLY on `(C_T, d_min, B_term, L_max, M_end)` (independent of `j, p, K`).
3. `EndTransferSetup` & `build_endTransferSetup`: builds the canonical arm propagations `(PLc, PRc)`,
   terminal continuations `(ΨL, DΨL)` on `[0, bL]` and `(ΨR, DΨR)` on `[bR, j]`, end-to-end
   holomorphic transfer matrix `A_end`, and lower bounds `1 / 4 ≤ ‖cDet2 (E_c 0) (X_0 t)‖` and
   `1 / 4 ≤ ‖cDet2 (E_c j) (X_j t)‖` on `ball 0 r_end`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Explicit `SL(2, ℂ)` Adjugate Inverse & Helper Bounds -/

/-- Explicit `2 × 2` adjugate inverse (equals `M⁻¹` whenever `M.det = 1`). -/
def cMatInv (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

lemma cMatInv_mul {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det = 1) : cMatInv M * M = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [cMatInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      Fin.zero_eta, Fin.mk_one, ne_eq, Fin.reduceEq, not_false_eq_true]
  · rw [Matrix.det_fin_two] at h; linear_combination h
  · ring
  · ring
  · rw [Matrix.det_fin_two] at h; linear_combination h

lemma mul_cMatInv {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det = 1) : M * cMatInv M = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [cMatInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      Fin.zero_eta, Fin.mk_one, ne_eq, Fin.reduceEq, not_false_eq_true]
  · rw [Matrix.det_fin_two] at h; linear_combination h
  · ring
  · ring
  · rw [Matrix.det_fin_two] at h; linear_combination h

lemma cMatInv_det {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det = 1) : (cMatInv M).det = 1 := by
  have h1 := congrArg Matrix.det (cMatInv_mul h); rw [Matrix.det_mul, h, Matrix.det_one, mul_one] at h1; exact h1

lemma cMatOfReal_mul_end (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cMatOfReal (A * B) = cMatOfReal A * cMatOfReal B := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [cMatOfReal, Matrix.mul_apply, Fin.sum_univ_two]

lemma cMatInv_cMatOfReal {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    cMatInv (cMatOfReal M) = cMatOfReal M⁻¹ := by
  have hdet_c : (cMatOfReal M).det = 1 := by
    simp only [cMatOfReal, Matrix.det_fin_two, Matrix.map_apply]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact_mod_cast (by simpa [Matrix.det_fin_two] using h)
  have hmul : cMatOfReal M⁻¹ * cMatOfReal M = 1 := by
    rw [← cMatOfReal_mul_end, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr (by rw [h]; exact one_ne_zero))]
    ext p q; fin_cases p <;> fin_cases q <;> simp [cMatOfReal]
  calc cMatInv (cMatOfReal M) = 1 * cMatInv (cMatOfReal M) := (Matrix.one_mul _).symm
    _ = (cMatOfReal M⁻¹ * cMatOfReal M) * cMatInv (cMatOfReal M) := by rw [hmul]
    _ = cMatOfReal M⁻¹ * (cMatOfReal M * cMatInv (cMatOfReal M)) := Matrix.mul_assoc _ _ _
    _ = cMatOfReal M⁻¹ := by rw [mul_cMatInv hdet_c, Matrix.mul_one]

/-- Uniform disk radius for end-to-end displaced transfer matrix composition (independent of `j, p, K`). -/
def endTransferRadius (C_T d_min B_term : ℝ) (L_max : ℕ) (M_end : ℝ) : ℝ :=
  let C_4 := C_T * max 1 d_min⁻¹
  let C_5 := 2 * C_4
  let r_term_uni := (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max
  let K_bdry := C_5 * (2 + M_end) ^ C_5
  let r_1 := min 1 (r_term_uni / (2 * K_bdry))
  min (r_1 / 4) (r_1 / (16 * Real.exp M_end * (2 * B_term) ^ L_max * K_bdry))

/-- Uniform entry bound on the end boundary frames `F_0(t), F_0(t)⁻¹, F_j(t), F_j(t)⁻¹`. -/
def endFrameBound (C_T d_min B_term : ℝ) (L_max : ℕ) (M_end : ℝ) : ℝ :=
  let C_4 := C_T * max 1 d_min⁻¹
  let C_5 := 2 * C_4
  let K_bdry := C_5 * (2 + M_end) ^ C_5
  max (4 * Real.exp M_end) (2 * (2 * B_term) ^ L_max * K_bdry)

/-- Uniform bound on the non-polynomial remainder `R_tot(t)` in the total unipotent shear. -/
def endShearRemBound (C_T d_min B_term : ℝ) (L_max : ℕ) (M_end : ℝ) : ℝ :=
  8 * (endFrameBound C_T d_min B_term L_max M_end) ^ 2 * (2 * B_term) ^ L_max + 8

lemma endTransferRadius_pos {C_T d_min B_term M_end : ℝ} {L_max : ℕ}
    (hCT : 2 ≤ C_T) (hB : 2 ≤ B_term) (hM : 0 ≤ M_end) :
    0 < endTransferRadius C_T d_min B_term L_max M_end := by
  unfold endTransferRadius
  have hC4 : 0 < C_T * max 1 d_min⁻¹ := mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hC5 : 0 < 2 * (C_T * max 1 d_min⁻¹) := by linarith
  have hrt : 0 < (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max := by positivity
  have hK : 0 < 2 * (C_T * max 1 d_min⁻¹) * (2 + M_end) ^ (2 * (C_T * max 1 d_min⁻¹)) :=
    mul_pos hC5 (Real.rpow_pos_of_pos (by linarith) _)
  have hr1 : 0 < min 1 (((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max) /
      (2 * (2 * (C_T * max 1 d_min⁻¹) * (2 + M_end) ^ (2 * (C_T * max 1 d_min⁻¹))))) :=
    lt_min zero_lt_one (div_pos hrt (by positivity))
  exact lt_min (by positivity) (div_pos hr1 (by positivity))

lemma endTransferRadius_le_quarter {C_T d_min B_term M_end : ℝ} {L_max : ℕ} :
    endTransferRadius C_T d_min B_term L_max M_end ≤ 1 / 4 := by
  unfold endTransferRadius
  exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))

lemma holo_sub_zero_le_of_ball {g : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hgb : ∀ s ∈ ball (0 : ℂ) r, ‖g s‖ ≤ M)
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) (r / 4)) :
    ‖g t - g 0‖ ≤ (2 * M / r) * ‖t‖ := by
  have hder : ∀ s ∈ closedBall (0 : ℂ) (r / 4), ‖deriv g s‖ ≤ 2 * M / r := fun s hs => by
    have hsub : closedBall s (r / 2) ⊆ ball (0 : ℂ) r := fun w hw => by
      rw [mem_closedBall, dist_eq_norm] at hs hw; rw [mem_ball, dist_zero_right]
      calc ‖w‖ = ‖(w - s) + s‖ := by abel_nf
        _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
        _ ≤ r / 2 + r / 4 := add_le_add hw (by simpa using hs)
        _ < r := by linarith
    have hc := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hg (half_pos hr) hsub (fun w hw => hgb w (hsub hw))
    rwa [div_div_eq_mul_div, mul_comm M 2] at hc
  have hsub4 : closedBall (0 : ℂ) (r / 4) ⊆ ball (0 : ℂ) r := closedBall_subset_ball (by linarith)
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (r / 4) := mem_closedBall_self (by positivity)
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => hg.differentiableAt (isOpen_ball.mem_nhds (hsub4 hs)))
    hder (convex_closedBall (0 : ℂ) (r / 4)) h0_mem ht
  simpa only [sub_zero] using hlip

lemma entry_mul3_le (A B C : Matrix (Fin 2) (Fin 2) ℂ) {K₁ K₂ K₃ : ℝ}
    (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂)
    (hA : ∀ p q, ‖A p q‖ ≤ K₁) (hB : ∀ p q, ‖B p q‖ ≤ K₂) (hC : ∀ p q, ‖C p q‖ ≤ K₃)
    (p q : Fin 2) : ‖(A * B * C) p q‖ ≤ 4 * K₁ * K₂ * K₃ := by
  have hAB : ∀ i j, ‖(A * B) i j‖ ≤ 2 * K₁ * K₂ := fun i j => by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc ‖A i 0 * B 0 j + A i 1 * B 1 j‖
        ≤ ‖A i 0‖ * ‖B 0 j‖ + ‖A i 1‖ * ‖B 1 j‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ K₁ * K₂ + K₁ * K₂ := add_le_add (mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) h1)
          (mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) h1)
      _ = 2 * K₁ * K₂ := by ring
  have hmul : (A * B * C) p q = (A * B) p 0 * C 0 q + (A * B) p 1 * C 1 q := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul]
  calc ‖(A * B) p 0 * C 0 q + (A * B) p 1 * C 1 q‖
      ≤ ‖(A * B) p 0‖ * ‖C 0 q‖ + ‖(A * B) p 1‖ * ‖C 1 q‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ (2 * K₁ * K₂) * K₃ + (2 * K₁ * K₂) * K₃ := add_le_add
        (mul_le_mul (hAB _ _) (hC _ _) (norm_nonneg _) (by positivity))
        (mul_le_mul (hAB _ _) (hC _ _) (norm_nonneg _) (by positivity))
    _ = 4 * K₁ * K₂ * K₃ := by ring

lemma frameMat_entries_le {E_v X_v : ℂ × ℂ} {B_fr : ℝ}
    (hdet : 1 / 4 ≤ ‖cDet2 E_v X_v‖) (hE : 4 * cNorm E_v ≤ B_fr) (hX : cNorm X_v ≤ B_fr)
    (p q : Fin 2) :
    ‖frameMat E_v X_v p q‖ ≤ B_fr ∧ ‖frameMatInv E_v X_v p q‖ ≤ B_fr := by
  have hinv : ‖(cDet2 E_v X_v)⁻¹‖ ≤ 4 := by
    rw [norm_inv]; exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hEe : ‖E_v.1‖ ≤ cNorm E_v ∧ ‖E_v.2‖ ≤ cNorm E_v := by
    have h := norm_le_cNorm E_v; rw [Prod.norm_def, max_le_iff] at h; exact h
  have hXe : ‖X_v.1‖ ≤ B_fr ∧ ‖X_v.2‖ ≤ B_fr := by
    have h := (norm_le_cNorm X_v).trans hX; rw [Prod.norm_def, max_le_iff] at h; exact h
  have hinvE1 : ‖(cDet2 E_v X_v)⁻¹ * E_v.1‖ ≤ B_fr := by
    rw [norm_mul]; exact (mul_le_mul hinv hEe.1 (norm_nonneg _) (by norm_num)).trans hE
  have hinvE2 : ‖(cDet2 E_v X_v)⁻¹ * E_v.2‖ ≤ B_fr := by
    rw [norm_mul]; exact (mul_le_mul hinv hEe.2 (norm_nonneg _) (by norm_num)).trans hE
  fin_cases p <;> fin_cases q <;> constructor <;> dsimp [frameMat, frameMatInv]
  · exact hinvE1
  · exact hXe.2
  · exact hXe.1
  · rw [norm_neg]; exact hXe.1
  · exact hinvE2
  · rw [norm_neg]; exact hinvE2
  · exact hXe.2
  · exact hinvE1

lemma glueArmZ_real_all {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch) {t₀ : ℝ}
    (ht₀ : |t₀| < Real.exp (ctx.ε * ctx.M_cut)) (i : ℤ) :
    (glueArmZ P (t₀ : ℂ) i).1.im = 0 ∧ (glueArmZ P (t₀ : ℂ) i).2.im = 0 := by
  unfold glueArmZ
  split_ifs with h1 h2
  · let k := h1.choose
    have hch := h1.choose_spec
    have hres := P.Z_blk_real k i.toNat hch.1 t₀
      (ht₀.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le)))
    rwa [Int.toNat_of_nonneg hch.2] at hres
  · simp [ArmBlockCtx.X₀_c]
  · exact ⟨rfl, rfl⟩

lemma glueArmZ_zero_all {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch) (i : ℤ) :
    glueArmZ P 0 i = (0, 0) := by
  unfold glueArmZ
  split_ifs with h1 h2
  · let k := h1.choose
    have hch := h1.choose_spec
    let v : ℂ × ℂ := P.Z_blk k (i.toNat : ℤ) 0
    have hle := P.Z_blk_le k i.toNat hch.1 0 (mem_ball_self (Real.exp_pos _))
    rw [norm_zero, mul_zero, zero_mul] at hle
    have h0 : cNorm v = 0 := le_antisymm hle (cNorm_nonneg _)
    have hsq0 : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 0 := by
      have h := congrArg (· ^ 2) h0; rw [cNorm_sq, zero_pow two_ne_zero] at h; exact h
    have hv0 : v = (0, 0) :=
      Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.1]))
        (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.2]))
    simpa only [v, Int.toNat_of_nonneg hch.2] using hv0
  · ext <;> simp
  · rfl

/-! ## 2. Arm Boundary Bounds & Terminal Holomorphic Jacobian Bundle -/

/-- Boundary disk containment & velocity bound at the outer end of a `LargeBlockChain`. -/
lemma arm_end_bdry_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} (h0_nn : 0 ≤ ctx.Δ ctx.p)
    (ch : ArmBlockCtx.LargeBlockChain ctx) (P : ArmBlockCtx.LargeBlockPropData ch)
    {L_max : ℕ} {B_term M_end : ℝ} (hB2 : 2 ≤ B_term) (hM_nn : 0 ≤ M_end)
    (hΔ_end : ctx.Δ (ch.b (Fin.last ch.K)) ≤ M_end) :
    let R₀ : ℝ := 2 * Real.exp (ctx.ε * ctx.M_cut / 2)
    let K_bdry : ℝ := ctx.C_5 * (2 + M_end) ^ ctx.C_5
    let r_term_uni : ℝ := (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max
    let r_1 : ℝ := min 1 (r_term_uni / (2 * K_bdry))
    DifferentiableOn ℂ (P.Z_bdry (Fin.last ch.K)) (ball 0 R₀) ∧
    (∀ t ∈ ball (0 : ℂ) r_1, P.Z_bdry (Fin.last ch.K) t ∈ cBall (r_term_uni / 2)) ∧
    (∀ t ∈ closedBall (0 : ℂ) 1, cNorm (deriv (P.Z_bdry (Fin.last ch.K)) t) ≤ K_bdry) := by
  intro R₀ K_bdry r_term_uni r_1
  have hC4_ge2 : 2 ≤ ctx.C_4 := ctx.C_4_ge_two
  have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith
  have hK_ge4 : 4 ≤ K_bdry := by
    have h1 : (1 : ℝ) ≤ (2 + M_end) ^ ctx.C_5 := Real.one_le_rpow (by linarith) (by linarith)
    dsimp only [K_bdry]; nlinarith
  have hrt_pos : 0 < r_term_uni := by dsimp only [r_term_uni]; positivity
  have h4_cut : 4 ≤ Real.exp (ctx.ε * ctx.M_cut / 2) := by
    have := (div_le_iff₀ ctx.ε_pos).mp ctx.M_cut_ge_eight_div_eps
    linarith [Real.add_one_le_exp (ctx.ε * ctx.M_cut / 2)]
  have hR_exp_ge16 : 16 ≤ Real.exp (ctx.ε * ctx.M_cut) := by
    have hsq : Real.exp (ctx.ε * ctx.M_cut / 2) * Real.exp (ctx.ε * ctx.M_cut / 2) = Real.exp (ctx.ε * ctx.M_cut) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have hdiff_R : DifferentiableOn ℂ (P.Z_bdry (Fin.last ch.K)) (ball 0 (Real.exp (ctx.ε * ctx.M_cut))) := by
    by_cases hK0 : ch.K = 0
    · have h0 : Fin.last ch.K = 0 := Fin.ext hK0
      rw [h0, show P.Z_bdry 0 = fun s : ℂ => s • ctx.X₀_c ctx.p from funext P.Z_zero_eq]
      exact (differentiable_id.smul_const _).differentiableOn
    · have hle : ctx.M_cut ≤ ctx.Δ (ch.b ⟨(Fin.last ch.K).val - 1, by omega⟩) := by
        have := ch.depth_ge_cut ⟨ch.K - 1, by omega⟩; convert this using 2; exact congrArg ch.b (Fin.ext (by simp))
      have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) ⊆
          ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨(Fin.last ch.K).val - 1, by omega⟩))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ctx.ε_pos.le))
      exact (P.Z_bdry_diff (Fin.last ch.K)).mono (by simpa only [Fin.val_last, hK0, ↓reduceDIte] using hsub)
  refine ⟨hdiff_R.mono (ball_subset_ball (by
    have hsq : Real.exp (ctx.ε * ctx.M_cut / 2) * Real.exp (ctx.ε * ctx.M_cut / 2) = Real.exp (ctx.ε * ctx.M_cut) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [R₀]; nlinarith)), fun t ht => ?_, fun t ht => ?_⟩
  · have ht_lt : ‖t‖ < r_1 := by simpa [mem_ball, dist_zero_right] using ht
    have ht_big : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * (if _hk : (Fin.last ch.K).val = 0 then ctx.M_cut
        else ctx.Δ (ch.b ⟨(Fin.last ch.K).val - 1, by omega⟩)))) := by
      rw [mem_ball, dist_zero_right]; have hr1_le1 : r_1 ≤ 1 := min_le_left _ _
      split_ifs with h0
      · linarith
      · have hle : ctx.M_cut ≤ ctx.Δ (ch.b ⟨(Fin.last ch.K).val - 1, by omega⟩) := by
          have := ch.depth_ge_cut ⟨ch.K - 1, by omega⟩; convert this using 2; exact congrArg ch.b (Fin.ext (by simp))
        have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ctx.ε_pos.le); linarith
    have hble := P.Z_bdry_le (Fin.last ch.K) t ht_big
    have hnn := ch.depth_nonneg (Fin.last ch.K) h0_nn
    have hpow : (2 + ctx.Δ (ch.b (Fin.last ch.K))) ^ ctx.C_5 ≤ (2 + M_end) ^ ctx.C_5 :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hexp : Real.exp (-ctx.Δ (ch.b (Fin.last ch.K))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hle_K : cNorm (P.Z_bdry (Fin.last ch.K) t) ≤ K_bdry * ‖t‖ :=
      hble.trans <| by
        have h1 : ctx.C_5 * (2 + ctx.Δ (ch.b (Fin.last ch.K))) ^ ctx.C_5 * ‖t‖ *
            Real.exp (-ctx.Δ (ch.b (Fin.last ch.K))) ≤ ctx.C_5 * (2 + M_end) ^ ctx.C_5 * ‖t‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (norm_nonneg t))
            hexp (Real.exp_pos _).le (by positivity)
        simpa only [K_bdry, mul_one] using h1
    rw [mem_cBall_iff (half_pos hrt_pos)]
    calc cNorm (P.Z_bdry (Fin.last ch.K) t) ≤ K_bdry * ‖t‖ := hle_K
      _ < K_bdry * r_1 := mul_lt_mul_of_pos_left ht_lt (by linarith)
      _ ≤ K_bdry * (r_term_uni / (2 * K_bdry)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = r_term_uni / 2 := by field_simp [(show K_bdry ≠ 0 by linarith)]
  · by_cases hK0 : ch.K = 0
    · have h0 : Fin.last ch.K = 0 := Fin.ext hK0
      rw [h0, show P.Z_bdry 0 = fun s : ℂ => s • ctx.X₀_c ctx.p from funext P.Z_zero_eq,
        show deriv (fun s : ℂ => s • ctx.X₀_c ctx.p) t = ctx.X₀_c ctx.p from by
          simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (ctx.X₀_c ctx.p)).deriv,
        ctx.cNorm_X₀_c_eq]
      have hp_le : ctx.Δ ctx.p ≤ M_end := by rwa [h0, ch.b_zero] at hΔ_end
      have hmin : ∀ i : ℕ, inSeg ctx.p ctx.p i → ctx.Δ ctx.p ≤ ctx.Δ i := fun i hi => by
        dsimp only [inSeg] at hi; rw [min_self, max_self] at hi; rw [show i = ctx.p by omega]
      have hn := ctx.norm2_X₀_le ctx.hpj hmin; rw [abs_of_nonneg h0_nn] at hn
      have hC45 : ctx.C_4 * (2 + ctx.Δ ctx.p) ^ ctx.C_4 ≤ K_bdry := by
        have h1 : (2 + ctx.Δ ctx.p) ^ ctx.C_4 ≤ (2 + M_end) ^ ctx.C_5 :=
          (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [ArmBlockCtx.C_5]; linarith))
        dsimp only [K_bdry]; exact mul_le_mul (by dsimp only [ArmBlockCtx.C_5]; linarith) h1 (by positivity) (by linarith)
      exact hn.trans ((mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))).trans hC45)
    · let kl : Fin ch.K := ⟨ch.K - 1, by omega⟩
      have hks : kl.succ = Fin.last ch.K := Fin.ext (by simp [kl]; omega)
      have hmk : ctx.M_cut ≤ ctx.Δ (ch.b kl.castSucc) := ch.depth_ge_cut kl
      have ht_in : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b kl.castSucc))) := by
        rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at ht
        have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmk ctx.ε_pos.le); linarith
      have hev : P.Z_bdry (Fin.last ch.K) =ᶠ[𝓝 t] P.Z_blk kl (ch.b (Fin.last ch.K) : ℤ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds ht_in) fun s hs => by rw [← hks, P.Z_blk_end kl s hs]
      rw [hev.deriv_eq]
      have ht_cl : t ∈ closedBall (0 : ℂ) (2 * Real.exp (ctx.ε * ctx.Δ (ch.b kl.castSucc) / 2)) :=
        closedBall_subset_closedBall (by
          have h1 : ctx.ε * ctx.M_cut / 2 ≤ ctx.ε * ctx.Δ (ch.b kl.castSucc) / 2 := by nlinarith [ctx.ε_pos]
          have := Real.exp_le_exp.mpr h1; linarith) ht
      have hle1 := (P.X_blk_le kl (ch.b (Fin.last ch.K)) (by rw [← hks]; exact ⟨min_le_right _ _, le_max_right _ _⟩) t ht_cl).trans
        (Real.exp_le_one_iff.mpr (by nlinarith [ctx.hκ_pos, ctx.M_cut_ge_two]))
      linarith

/-- Holomorphy of Jacobian entries `DΨ ζ p q'` on `cBall r_t`. -/
lemma holo_jacobian_entries {r_t : ℝ} {Ψ : ℂ × ℂ → ℂ × ℂ} {DΨ : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hd : DifferentiableOn ℂ Ψ (cBall r_t)) (hj : ∀ ζ ∈ cBall r_t, ∀ w, fderiv ℂ Ψ ζ w = cMatApp (DΨ ζ) w)
    (p q' : Fin 2) : DifferentiableOn ℂ (fun ζ => DΨ ζ p q') (cBall r_t) := by
  have ho := isOpen_cBall r_t
  have h1 := differentiable_fst.comp_differentiableOn hd
  have h2 := differentiable_snd.comp_differentiableOn hd
  have heq : ∀ ζ ∈ cBall r_t, DΨ ζ p q' =
      fderiv ℂ (fun w => if p = 0 then (Ψ w).1 else (Ψ w).2) ζ (if q' = 0 then (1, 0) else (0, 1)) := fun ζ hζ => by
    have ha := hd.differentiableAt (ho.mem_nhds hζ)
    have hf1 : fderiv ℂ (fun w => (Ψ w).1) ζ = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ Ψ ζ) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    have hf2 : fderiv ℂ (fun w => (Ψ w).2) ζ = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ Ψ ζ) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    fin_cases p <;> fin_cases q'
    · simp only [Fin.zero_eta, ↓reduceIte]; rw [hf1, ContinuousLinearMap.comp_apply, hj ζ hζ (1, 0)]; simp [cMatApp]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf1, ContinuousLinearMap.comp_apply, hj ζ hζ (0, 1)]; simp [cMatApp]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf2, ContinuousLinearMap.comp_apply, hj ζ hζ (1, 0)]; simp [cMatApp]
    · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf2, ContinuousLinearMap.comp_apply, hj ζ hζ (0, 1)]; simp [cMatApp]
  refine DifferentiableOn.congr ?_ heq
  fin_cases p <;> [exact h1.fderiv_apply_prod ho _; exact h2.fderiv_apply_prod ho _]

/-- Lower bound `1 / 4 ≤ ‖cDet2 (E_c c) (cMatApp (M_t t) X_a)‖` propagated across a terminal window. -/
lemma terminal_frame_det_lb {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {L_max : ℕ} {B_term M_end : ℝ} (hB2 : 2 ≤ B_term) (hM_nn : 0 ≤ M_end)
    {a c : ℕ} {M_t : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {X_a : ℂ × ℂ} {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) (endTransferRadius ctx.C_T ctx.d_min B_term L_max M_end))
    (hMd : ∀ p q', DifferentiableOn ℂ (fun s => M_t s p q')
      (ball 0 (min 1 (((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max) /
        (2 * (ctx.C_5 * (2 + M_end) ^ ctx.C_5))))))
    (hMe : ∀ s ∈ ball (0 : ℂ) (min 1 (((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max) /
        (2 * (ctx.C_5 * (2 + M_end) ^ ctx.C_5)))), ∀ p q', ‖M_t s p q'‖ ≤ (2 * B_term) ^ L_max)
    (hM0 : M_t 0 = cMatOfReal (ctx.T a c))
    (hda : 1 / 2 ≤ ‖cDet2 (ctx.E_c a) X_a‖)
    (hXa : cNorm X_a ≤ ctx.C_5 * (2 + M_end) ^ ctx.C_5)
    (hΔc : |ctx.Δ c| ≤ M_end) :
    1 / 4 ≤ ‖cDet2 (ctx.E_c c) (cMatApp (M_t t) X_a)‖ := by
  let K_bdry : ℝ := ctx.C_5 * (2 + M_end) ^ ctx.C_5
  let r_term_uni : ℝ := (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max
  let r_1 : ℝ := min 1 (r_term_uni / (2 * K_bdry))
  let r_end : ℝ := endTransferRadius ctx.C_T ctx.d_min B_term L_max M_end
  have hC4_ge2 : 2 ≤ ctx.C_4 := ctx.C_4_ge_two
  have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith
  have hK_ge4 : 4 ≤ K_bdry := by
    have h1 : (1 : ℝ) ≤ (2 + M_end) ^ ctx.C_5 := Real.one_le_rpow (by linarith) (by linarith)
    dsimp only [K_bdry]; nlinarith
  have hr1_pos : 0 < r_1 := lt_min zero_lt_one (div_pos (by dsimp only [r_term_uni]; positivity) (by linarith))
  have ht_lt : ‖t‖ < r_end := by simpa [mem_ball, dist_zero_right] using ht
  have hr_le1 : r_end ≤ r_1 / 4 := min_le_left _ _
  have hr_le2 : r_end ≤ r_1 / (16 * Real.exp M_end * (2 * B_term) ^ L_max * K_bdry) := min_le_right _ _
  have ht_cl4 : t ∈ closedBall (0 : ℂ) (r_1 / 4) := by rw [mem_closedBall, dist_zero_right]; linarith
  have hE_tr : cMatApp (cMatOfReal (ctx.T a c)) (ctx.E_c a) = ctx.E_c c := by
    have hreal : matApp (ctx.T a c) (ctx.E a) = ctx.E c := by
      dsimp only [ArmBlockCtx.E, ArmBlockCtx.T, ArmBlockCtx.Δ]
      change sl2MatApp _ (_ • _) = _
      rw [sl2MatApp_smul, show sl2MatApp _ _ = matApp _ _ from rfl,
        transferMat_app_e ctx.hcons (a : ℤ) (c : ℤ), smul_smul, ← Real.exp_add]; congr 2; ring
    rw [ArmBlockCtx.E_c, cMatApp_cMatOfReal_real, hreal]; rfl
  have hdet0 : cDet2 (ctx.E_c c) (cMatApp (M_t 0) X_a) = cDet2 (ctx.E_c a) X_a := by
    rw [hM0, ← hE_tr, cDet2_cMatApp]
    have hd1 : (cMatOfReal (ctx.T a c)).det = 1 := by
      simp only [cMatOfReal, Matrix.det_fin_two, Matrix.map_apply]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact_mod_cast (by simpa [Matrix.det_fin_two] using ctx.det_T a c)
    rw [hd1, one_mul]
  have hsub_ent : ∀ p q', ‖(M_t t - M_t 0) p q'‖ ≤ (2 * (2 * B_term) ^ L_max / r_1) * ‖t‖ := fun p q' =>
    holo_sub_zero_le_of_ball hr1_pos (hMd p q') (fun s hs => hMe s hs p q') ht_cl4
  have hdiff_le : ‖cDet2 (ctx.E_c c) (cMatApp (M_t t) X_a) - cDet2 (ctx.E_c a) X_a‖ ≤ 1 / 4 := by
    rw [← hdet0, ← cDet2_sub_right, show cMatApp (M_t t) X_a - cMatApp (M_t 0) X_a =
        cMatApp (M_t t - M_t 0) X_a by ext <;> simp [cMatApp] <;> ring]
    have hE_le : cNorm (ctx.E_c c) ≤ Real.exp M_end := by
      rw [ctx.cNorm_E_c]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans hΔc)
    have hmat_le := cNorm_cMatApp_le_of_entry_le (by positivity) hsub_ent X_a
    calc ‖cDet2 (ctx.E_c c) (cMatApp (M_t t - M_t 0) X_a)‖
        ≤ cNorm (ctx.E_c c) * cNorm (cMatApp (M_t t - M_t 0) X_a) := cDet2_norm_le _ _
      _ ≤ Real.exp M_end * (2 * ((2 * (2 * B_term) ^ L_max / r_1) * ‖t‖) * K_bdry) :=
          mul_le_mul hE_le (hmat_le.trans (mul_le_mul_of_nonneg_left hXa (by positivity))) (cNorm_nonneg _) (Real.exp_pos _).le
      _ = (4 * Real.exp M_end * (2 * B_term) ^ L_max * K_bdry / r_1) * ‖t‖ := by ring
      _ ≤ (4 * Real.exp M_end * (2 * B_term) ^ L_max * K_bdry / r_1) *
            (r_1 / (16 * Real.exp M_end * (2 * B_term) ^ L_max * K_bdry)) :=
          mul_le_mul_of_nonneg_left (ht_lt.le.trans hr_le2) (by positivity)
      _ = 1 / 4 := by
          have hne1 : r_1 ≠ 0 := hr1_pos.ne'
          have hne2 : Real.exp M_end ≠ 0 := (Real.exp_pos _).ne'
          have hne3 : (2 * B_term) ^ L_max ≠ 0 := by positivity
          have hne4 : K_bdry ≠ 0 := by linarith
          field_simp [hne1, hne2, hne3, hne4]; norm_num
  have htri := norm_sub_norm_le (cDet2 (ctx.E_c a) X_a) (cDet2 (ctx.E_c c) (cMatApp (M_t t) X_a))
  rw [norm_sub_rev] at htri; linarith

/-- Holomorphy of composed arm matrices on a disk. -/
lemma armComposeMat_diffOn {K : ℕ} {U : Set ℂ} {M : Fin K → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ k p q', DifferentiableOn ℂ (fun t => M k t p q') U) (p q' : Fin 2) :
    DifferentiableOn ℂ (fun t => armComposeMat (fun k => M k t) p q') U := by
  induction K generalizing p q' with
  | zero => simp only [armComposeMat]; exact differentiableOn_const _
  | succ m ih =>
    dsimp only [armComposeMat]; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hM (Fin.last m) p 0).mul (ih (fun k p' q'' => hM k.castSucc p' q'') 0 q')).add
      ((hM (Fin.last m) p 1).mul (ih (fun k p' q'' => hM k.castSucc p' q'') 1 q'))

/-- Real & `stepBound⁻¹`-ball propagation across a terminal window `[a_t, b_t]` of length `≤ L_max`. -/
lemma terminal_real_small_ball {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {L_max : ℕ} {B_term : ℝ} (hB2 : 2 ≤ B_term)
    {a_t b_t : ℤ} {Ψ : ℤ → ℂ × ℂ → ℂ × ℂ} {Z_a : ℂ × ℂ}
    (hreg : ∀ i ∈ Finset.Icc a_t b_t,
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall ((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ (b_t - a_t).toNat) →
        (Ψ i (u, v)).1.im = 0 ∧ (Ψ i (u, v)).2.im = 0) ∧
      (∀ ζ ∈ cBall ((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ (b_t - a_t).toNat),
        cNorm (Ψ i ζ) ≤ (2 * B_term) ^ (b_t - a_t).toNat * cNorm ζ))
    (hst : ∀ i : ℤ, a_t ≤ i → i ≤ b_t → (F.sec k_s).stepBound (ctx.orb i) ≤ B_term)
    (hlen : (b_t - a_t).toNat ≤ L_max) (hre : Z_a.1.im = 0 ∧ Z_a.2.im = 0)
    (hZa : Z_a ∈ cBall (((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max) / 2))
    {i : ℤ} (hi1 : a_t ≤ i) (hi2 : i ≤ b_t) :
    (Ψ i Z_a).1.im = 0 ∧ (Ψ i Z_a).2.im = 0 ∧
    (Ψ i Z_a).1.re ^ 2 + (Ψ i Z_a).2.re ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := by
  let r_term_uni : ℝ := (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max
  have h2B_ge1 : (1 : ℝ) ≤ 2 * B_term := by linarith
  have hrt_pos : 0 < r_term_uni := by dsimp only [r_term_uni]; positivity
  have hr_le : r_term_uni / 2 ≤ (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ (b_t - a_t).toNat :=
    (half_le_self hrt_pos.le).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h2B_ge1) hlen) (by positivity))
  have hZa_mem : Z_a ∈ cBall ((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ (b_t - a_t).toNat) :=
    cBall_mono (half_pos hrt_pos).le hr_le hZa
  have hZa_re : Z_a = ((Z_a.1.re : ℂ), (Z_a.2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl (hre.1.trans (Complex.ofReal_im _).symm))
      (Complex.ext rfl (hre.2.trans (Complex.ofReal_im _).symm))
  have hi_mem := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
  have him : (Ψ i Z_a).1.im = 0 ∧ (Ψ i Z_a).2.im = 0 := by rw [hZa_re]; exact (hreg i hi_mem).1 _ _ (by rwa [← hZa_re])
  have hB2i : 2 ≤ (F.sec k_s).stepBound (ctx.orb i) := (SD.germ_spec (ctx.hcons.2 i).1).1
  have hcN : cNorm (Ψ i Z_a) < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := by
    have h1 := (hreg i hi_mem).2 Z_a hZa_mem
    have h2 : cNorm Z_a < r_term_uni / 2 := (mem_cBall_iff (half_pos hrt_pos)).mp hZa
    have hpow : (2 * B_term) ^ (b_t - a_t).toNat ≤ (2 * B_term) ^ L_max := pow_le_pow_right₀ h2B_ge1 hlen
    have hB_lt : (2 * B_term ^ 2)⁻¹ < B_term⁻¹ := inv_strictAnti₀ (by linarith) (by nlinarith)
    have hst_le : B_term⁻¹ ≤ ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := inv_anti₀ (by linarith) (hst i hi1 hi2)
    calc cNorm (Ψ i Z_a) ≤ (2 * B_term) ^ (b_t - a_t).toNat * cNorm Z_a := h1
      _ < (2 * B_term) ^ L_max * (r_term_uni / 2) :=
          (mul_le_mul_of_nonneg_right hpow (cNorm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h2 (by positivity))
      _ ≤ (2 * B_term) ^ L_max * r_term_uni := mul_le_mul_of_nonneg_left (half_le_self hrt_pos.le) (by positivity)
      _ = (2 * B_term ^ 2)⁻¹ := by
          dsimp only [r_term_uni]; rw [← mul_assoc, mul_comm ((2 * B_term) ^ L_max), mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (by linarith), one_pow, mul_one]
      _ < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := hB_lt.trans_le hst_le
  have hsq := (mem_cBall_iff (inv_pos.mpr (by linarith))).mpr hcN
  change ‖(Ψ i Z_a).1‖ ^ 2 + ‖(Ψ i Z_a).2‖ ^ 2 < _ at hsq
  rw [Complex.sq_norm, Complex.normSq_apply, him.1, Complex.sq_norm, Complex.normSq_apply, him.2] at hsq
  exact ⟨him.1, him.2, by linarith⟩

end

end SmallParameterStandardMap.TwoPeak.R18
