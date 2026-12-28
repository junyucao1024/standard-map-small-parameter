module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a2b1_SingleBlockExt

@[expose] public section

/-!
# `R18` Step 7b1a2b2: Full Arm Propagation & Unipotent Shear Decomposition (`R07` L63–92, L140–151)

1. Completes `arm_large_block_propagation` (`R07` eqs. (3)–(5)) by induction on chain length `K`
   from `arm_prop_zero`, `arm_prop_single_block`, and `arm_prop_step`.
2. Develops complex `2 × 2` boundary frame algebra (`frameMat`, `frameMatInv`, `lowerUnipMat`) and
   composed arm Jacobian `armComposeMat`.
3. Proves `arm_unipotent_shear_decomp` (`R07` L140–151): in the determinant-one boundary frames
   `F_r(t) = [E_r / det(E_r, X_r(t)) | X_r(t)]`, the composed arm Jacobian is lower unipotent with
   holomorphic shear `s_arm(t)` decomposed on `|t| ≤ 1` as a degree-`q` polynomial (`q = ⌈15 / ε⌉₊`)
   plus a remainder of norm `≤ 4 * ‖t‖ ^ (q + 1)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

namespace ArmBlockCtx

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C}
  {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}

/-! ## 1. Full Arm Propagation Theorem (`R07` eqs. (3)–(5)) -/

private lemma arm_prop_zero {ctx : ArmBlockCtx SD} (ch : LargeBlockChain ctx)
    (hK : ch.K = 0) (h0_nn : 0 ≤ ctx.Δ ctx.p) :
    Nonempty (LargeBlockPropData ch) := by
  have hb0 : ∀ k : Fin (ch.K + 1), k = 0 := fun k => Fin.ext (by omega)
  have hnorm0 : cNorm (ctx.X₀_c ctx.p) ≤ ctx.C_4 * (2 + ctx.Δ ctx.p) ^ ctx.C_4 * Real.exp (-ctx.Δ ctx.p) := by
    rw [ctx.cNorm_X₀_c_eq]
    have hmin : ∀ i : ℕ, inSeg ctx.p ctx.p i → ctx.Δ ctx.p ≤ ctx.Δ i := fun i hi => by
      dsimp only [inSeg] at hi; rw [min_self, max_self] at hi; rw [show i = ctx.p by omega]
    simpa only [abs_of_nonneg h0_nn] using ctx.norm2_X₀_le ctx.hpj hmin
  have hC45 : ctx.C_4 * (2 + ctx.Δ ctx.p) ^ ctx.C_4 ≤ ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 :=
    mul_le_mul (by dsimp only [C_5]; linarith [ctx.C_4_ge_two])
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [C_5]; linarith [ctx.C_4_ge_two]))
      (by positivity) (by dsimp only [C_5]; linarith [ctx.C_4_ge_two])
  refine ⟨{
    Z_bdry := fun _ t => t • ctx.X₀_c ctx.p
    Z_blk := fun k => absurd k.isLt (by omega)
    M_blk := fun k => absurd k.isLt (by omega)
    err := fun k => absurd k.isLt (by omega)
    Z_zero_eq := fun _ => rfl
    Z_bdry_zero := fun _ => by ext <;> simp
    Z_bdry_real := fun _ t _ => by simp [X₀_c]
    Z_bdry_diff := fun _ => (differentiable_id.smul_const _).differentiableOn
    Z_blk_diff := fun k => absurd k.isLt (by omega)
    Z_blk_start := fun k => absurd k.isLt (by omega)
    Z_blk_end := fun k => absurd k.isLt (by omega)
    Z_blk_real := fun k => absurd k.isLt (by omega)
    Z_blk_step := fun k => absurd k.isLt (by omega)
    M_blk_diff := fun k => absurd k.isLt (by omega)
    M_blk_det := fun k => absurd k.isLt (by omega)
    M_blk_deriv := fun k => absurd k.isLt (by omega)
    M_blk_entry_le := fun k => absurd k.isLt (by omega)
    err_le := fun k => absurd k.isLt (by omega)
    telescope_eq := fun k t _ => by
      have hk := hb0 k; subst hk; rw [ch.b_zero, sub_self]
      exact (Finset.sum_eq_zero fun r _ => absurd r.isLt (by simp)).symm
    Z_bdry_err_le := fun k => absurd k.isLt (by omega)
    Z_bdry_le := fun k t _ => by
      have hk := hb0 k; subst hk; rw [ch.b_zero, cNorm_smul]
      calc ‖t‖ * cNorm (ctx.X₀_c ctx.p)
          ≤ ‖t‖ * (ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 * Real.exp (-ctx.Δ ctx.p)) :=
            mul_le_mul_of_nonneg_left (hnorm0.trans (mul_le_mul_of_nonneg_right hC45 (Real.exp_pos _).le)) (norm_nonneg t)
        _ = ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.Δ ctx.p) := by ring
    Z_blk_le := fun k => absurd k.isLt (by omega)
    X_blk_le := fun k => absurd k.isLt (by omega)
    X_bdry_err_le := fun k => absurd k.isLt (by omega)
  }⟩

private lemma arm_prop_step {ctx : ArmBlockCtx SD} {K : ℕ} (ch : LargeBlockChain ctx)
    (hK : ch.K = K + 1) (P : LargeBlockPropData (prefixChain ch hK)) (E : OneBlockExt ch hK P) :
    Nonempty (LargeBlockPropData ch) := by
  have hb_cast : ∀ (k : Fin ch.K), ¬ k.val < K → ch.b k.castSucc = ch.b ⟨K, by omega⟩ := fun k hk => by
    congr 1; ext; simp only [Fin.val_castSucc]; omega
  have hb_succ : ∀ (k : Fin ch.K), ¬ k.val < K → ch.b k.succ = ch.b ⟨K + 1, by omega⟩ := fun k hk => by
    congr 1; ext; simp only [Fin.val_succ]; omega
  refine ⟨{
    Z_bdry := fun r => if hr : r.val < K + 1 then P.Z_bdry ⟨r.val, hr⟩ else E.Z_end
    Z_blk := fun k => if hk : k.val < K then P.Z_blk ⟨k.val, hk⟩ else E.Z_new
    M_blk := fun k => if hk : k.val < K then P.M_blk ⟨k.val, hk⟩ else E.M_new
    err := fun k => if hk : k.val < K then P.err ⟨k.val, hk⟩ else E.err_new
    Z_zero_eq := fun t => by simp [P.Z_zero_eq]
    Z_bdry_zero := fun r => by by_cases hr : r.val < K + 1 <;> simp [hr, P.Z_bdry_zero, E.Z_end_zero]
    Z_bdry_real := fun r t ht => by
      by_cases hr : r.val < K + 1
      · simp only [hr, ↓reduceDIte]; exact P.Z_bdry_real ⟨r.val, hr⟩ t ht
      · simp only [hr, ↓reduceDIte]; exact E.Z_end_real t ht
    Z_bdry_diff := fun r => by
      by_cases hr : r.val < K + 1
      · simp only [hr, ↓reduceDIte]; exact P.Z_bdry_diff ⟨r.val, hr⟩
      · have hne : r.val ≠ 0 := by omega
        have heq : ch.b ⟨r.val - 1, by omega⟩ = ch.b ⟨K, by omega⟩ := by congr 1; ext; dsimp only; omega
        simp only [hr, hne, ↓reduceDIte, heq]; exact E.Z_end_diff
    Z_blk_diff := fun k i hi => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.Z_blk_diff ⟨k.val, hk⟩ i hi
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk, hb_succ k hk] at hi; rw [hb_cast k hk]; exact E.Z_new_diff i hi
    Z_blk_start := fun k t ht => by
      by_cases hk : k.val < K
      · have hk' : k.castSucc.val < K + 1 := by simp only [Fin.val_castSucc]; omega
        simp only [hk, hk', ↓reduceDIte]; exact P.Z_blk_start ⟨k.val, hk⟩ t ht
      · have hk' : k.castSucc.val < K + 1 := by simp only [Fin.val_castSucc]; omega
        simp only [hk, hk', ↓reduceDIte]; rw [hb_cast k hk] at ht ⊢
        have hlast : (⟨k.castSucc.val, hk'⟩ : Fin ((prefixChain ch hK).K + 1)) = Fin.last K :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        rw [hlast]; exact E.Z_new_start t ht
    Z_blk_end := fun k t ht => by
      by_cases hk : k.val < K
      · have hk' : k.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hk, hk', ↓reduceDIte]; exact P.Z_blk_end ⟨k.val, hk⟩ t ht
      · have hno : ¬ k.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hk, hno, ↓reduceDIte]; rw [hb_succ k hk]; exact E.Z_new_end t
    Z_blk_real := fun k i hi t ht => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.Z_blk_real ⟨k.val, hk⟩ i hi t ht
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk, hb_succ k hk] at hi; rw [hb_cast k hk] at ht; exact E.Z_new_real i hi t ht
    Z_blk_step := fun k i hi1 hi2 t ht => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.Z_blk_step ⟨k.val, hk⟩ i hi1 hi2 t ht
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk, hb_succ k hk] at hi1 hi2; rw [hb_cast k hk] at ht; exact E.Z_new_step i hi1 hi2 t ht
    M_blk_diff := fun k p q => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.M_blk_diff ⟨k.val, hk⟩ p q
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk]; exact E.M_new_diff p q
    M_blk_det := fun k t ht => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.M_blk_det ⟨k.val, hk⟩ t ht
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk] at ht; exact E.M_new_det t ht
    M_blk_deriv := fun k t ht => by
      by_cases hk : k.val < K
      · have hk1 : k.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
        have hk2 : k.castSucc.val < K + 1 := by simp only [Fin.val_castSucc]; omega
        simp only [hk, hk1, hk2, ↓reduceDIte]; exact P.M_blk_deriv ⟨k.val, hk⟩ t ht
      · have hno : ¬ k.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
        have hyes : k.castSucc.val < K + 1 := by simp only [Fin.val_castSucc]; omega
        simp only [hk, hno, hyes, ↓reduceDIte]; rw [hb_cast k hk] at ht
        have hlast : (⟨k.castSucc.val, hyes⟩ : Fin ((prefixChain ch hK).K + 1)) = Fin.last K :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        rw [hlast]; exact E.M_new_deriv t ht
    M_blk_entry_le := fun k t ht p q => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.M_blk_entry_le ⟨k.val, hk⟩ t ht p q
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk] at ht ⊢; exact E.M_new_entry t ht p q
    err_le := fun k t ht => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.err_le ⟨k.val, hk⟩ t ht
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk] at ht ⊢; rw [hb_succ k hk]; exact E.err_new_le t ht
    telescope_eq := fun r t ht => by
      by_cases hr : r.val < K + 1
      · simp only [hr, ↓reduceDIte]
        have hpt := P.telescope_eq ⟨r.val, hr⟩ t ht
        refine hpt.trans (Finset.sum_congr rfl fun s _ => ?_)
        have hsr : s.val < r.val := s.isLt
        have hs : s.val < K := by omega
        simp only [hs, ↓reduceDIte]; rfl
      · have hne : r.val ≠ 0 := by omega
        have heq1 : ch.b ⟨r.val - 1, by omega⟩ = ch.b ⟨K, by omega⟩ := by congr 1; ext; dsimp only; omega
        have heq2 : ch.b r = ch.b ⟨K + 1, by omega⟩ := by congr 1; ext; dsimp only; omega
        simp only [hr, ↓reduceDIte]; simp only [hne, ↓reduceDIte, heq1] at ht; rw [heq2, E.tele_end t ht]
        refine Finset.sum_bij (fun (s : Fin (K + 1)) _ => (⟨s.val, by omega⟩ : Fin r.val))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun s _ => ⟨⟨s.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun s _ => ?_
        by_cases hs : s.val < K <;> simp [hs]
    Z_bdry_err_le := fun k t ht => by
      by_cases hk : k.val < K
      · have hk' : k.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hk', ↓reduceDIte]; exact P.Z_bdry_err_le ⟨k.val, hk⟩ t ht
      · have hno : ¬ k.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hno, ↓reduceDIte]; rw [hb_cast k hk] at ht ⊢; rw [hb_succ k hk]; exact E.Z_end_err_le t ht
    Z_bdry_le := fun r t ht => by
      by_cases hr : r.val < K + 1
      · simp only [hr, ↓reduceDIte]; exact P.Z_bdry_le ⟨r.val, hr⟩ t ht
      · have hne : r.val ≠ 0 := by omega
        have heq1 : ch.b ⟨r.val - 1, by omega⟩ = ch.b ⟨K, by omega⟩ := by congr 1; ext; dsimp only; omega
        have heq2 : ch.b r = ch.b ⟨K + 1, by omega⟩ := by congr 1; ext; dsimp only; omega
        simp only [hr, ↓reduceDIte]; simp only [hne, ↓reduceDIte, heq1] at ht; rw [heq2]; exact E.Z_end_le t ht
    Z_blk_le := fun k i hi t ht => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.Z_blk_le ⟨k.val, hk⟩ i hi t ht
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk, hb_succ k hk] at hi; rw [hb_cast k hk] at ht ⊢; exact E.Z_new_le i hi t ht
    X_blk_le := fun k i hi t ht => by
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceDIte]; exact P.X_blk_le ⟨k.val, hk⟩ i hi t ht
      · simp only [hk, ↓reduceDIte]; rw [hb_cast k hk, hb_succ k hk] at hi; rw [hb_cast k hk] at ht ⊢; exact E.X_new_le i hi t ht
    X_bdry_err_le := fun k t ht => by
      by_cases hk : k.val < K
      · have hk1 : k.castSucc.val < K + 1 := by simp only [Fin.val_castSucc]; omega
        have hk2 : k.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hk1, hk2, ↓reduceDIte]; exact P.X_bdry_err_le ⟨k.val, hk⟩ t ht
      · have hyes : k.castSucc.val < K + 1 := by simp only [Fin.val_castSucc]; omega
        have hno : ¬ k.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hyes, hno, ↓reduceDIte]; rw [hb_cast k hk] at ht ⊢; rw [hb_succ k hk]
        have hlast : (⟨k.castSucc.val, hyes⟩ : Fin ((prefixChain ch hK).K + 1)) = Fin.last K :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        rw [hlast]; exact E.X_bdry_err t ht
  }⟩

/-- Main large-block holomorphic arm propagation theorem (`R07` eqs. (3)–(5)). -/
theorem arm_large_block_propagation {ctx : ArmBlockCtx SD} (ch : LargeBlockChain ctx)
    (h0_nn : 0 ≤ ctx.Δ ctx.p) :
    Nonempty (LargeBlockPropData ch) := by
  suffices h : ∀ (K : ℕ) (ch : LargeBlockChain ctx), ch.K = K → Nonempty (LargeBlockPropData ch) from
    h ch.K ch rfl
  intro K
  induction K with
  | zero => intro ch hK; exact arm_prop_zero ch hK h0_nn
  | succ K ih =>
    intro ch hK
    obtain ⟨P⟩ := ih (prefixChain ch hK) rfl
    obtain ⟨E⟩ := arm_prop_single_block ch hK h0_nn P
    exact arm_prop_step ch hK P E

end ArmBlockCtx

/-! ## 2. Complex Unipotent Boundary-Frame Algebra (`R07` L140–151) -/

lemma cDet2_norm_le (u v : ℂ × ℂ) : ‖cDet2 u v‖ ≤ cNorm u * cNorm v := by
  have hsq : ‖cDet2 u v‖ ^ 2 ≤ cNormSq u * cNormSq v := by
    have htri : ‖cDet2 u v‖ ≤ ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ := by
      dsimp only [cDet2]
      exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    have h1 : ‖cDet2 u v‖ ^ 2 ≤ (‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖) ^ 2 ≤ (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u.1‖ * ‖v.1‖ - ‖u.2‖ * ‖v.2‖)]
    exact h1.trans hcs
  calc ‖cDet2 u v‖ = Real.sqrt (‖cDet2 u v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (cNormSq u * cNormSq v) := Real.sqrt_le_sqrt hsq
    _ = cNorm u * cNorm v := Real.sqrt_mul (by unfold cNormSq; positivity) _

lemma cDet2_sub_right (u v w : ℂ × ℂ) : cDet2 u (v - w) = cDet2 u v - cDet2 u w := by
  simp only [cDet2, Prod.fst_sub, Prod.snd_sub]; ring

/-- Determinant-one boundary frame `F(E, X) = [E / det(E, X) | X]` (`R07` L142). -/
def frameMat (E_v X_v : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(cDet2 E_v X_v)⁻¹ * E_v.1, X_v.1; (cDet2 E_v X_v)⁻¹ * E_v.2, X_v.2]

/-- Inverse boundary frame `F(E, X)⁻¹` (adjugate of `frameMat`). -/
def frameMatInv (E_v X_v : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![X_v.2, -X_v.1; -((cDet2 E_v X_v)⁻¹ * E_v.2), (cDet2 E_v X_v)⁻¹ * E_v.1]

/-- Lower-unipotent `2 × 2` complex matrix `!![1, 0; s, 1]`. -/
def lowerUnipMat (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; s, 1]

lemma frameMat_det {E_v X_v : ℂ × ℂ} (h : cDet2 E_v X_v ≠ 0) :
    (frameMat E_v X_v).det = 1 := by
  simp only [frameMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  calc (cDet2 E_v X_v)⁻¹ * E_v.1 * X_v.2 - X_v.1 * ((cDet2 E_v X_v)⁻¹ * E_v.2)
      = (cDet2 E_v X_v)⁻¹ * cDet2 E_v X_v := by dsimp only [cDet2]; ring
    _ = 1 := inv_mul_cancel₀ h

lemma frameMatInv_mul_frameMat {E_v X_v : ℂ × ℂ} (h : cDet2 E_v X_v ≠ 0) :
    frameMatInv E_v X_v * frameMat E_v X_v = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [frameMatInv, frameMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, ne_eq, Fin.reduceEq, not_false_eq_true]
  · calc X_v.2 * ((cDet2 E_v X_v)⁻¹ * E_v.1) + -X_v.1 * ((cDet2 E_v X_v)⁻¹ * E_v.2)
        = (cDet2 E_v X_v)⁻¹ * cDet2 E_v X_v := by dsimp only [cDet2]; ring
      _ = 1 := inv_mul_cancel₀ h
  · ring
  · ring
  · calc -((cDet2 E_v X_v)⁻¹ * E_v.2) * X_v.1 + (cDet2 E_v X_v)⁻¹ * E_v.1 * X_v.2
        = (cDet2 E_v X_v)⁻¹ * cDet2 E_v X_v := by dsimp only [cDet2]; ring
      _ = 1 := inv_mul_cancel₀ h

lemma frameMat_mul_frameMatInv {E_v X_v : ℂ × ℂ} (h : cDet2 E_v X_v ≠ 0) :
    frameMat E_v X_v * frameMatInv E_v X_v = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [frameMatInv, frameMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, ne_eq, Fin.reduceEq, not_false_eq_true]
  · calc (cDet2 E_v X_v)⁻¹ * E_v.1 * X_v.2 + X_v.1 * -((cDet2 E_v X_v)⁻¹ * E_v.2)
        = (cDet2 E_v X_v)⁻¹ * cDet2 E_v X_v := by dsimp only [cDet2]; ring
      _ = 1 := inv_mul_cancel₀ h
  · ring
  · ring
  · calc (cDet2 E_v X_v)⁻¹ * E_v.2 * -X_v.1 + X_v.2 * ((cDet2 E_v X_v)⁻¹ * E_v.1)
        = (cDet2 E_v X_v)⁻¹ * cDet2 E_v X_v := by dsimp only [cDet2]; ring
      _ = 1 := inv_mul_cancel₀ h

lemma frameMatInv_det {E_v X_v : ℂ × ℂ} (h : cDet2 E_v X_v ≠ 0) :
    (frameMatInv E_v X_v).det = 1 := by
  have h1 := congrArg Matrix.det (frameMatInv_mul_frameMat h)
  rw [Matrix.det_mul, frameMat_det h, Matrix.det_one, mul_one] at h1; exact h1

lemma frameMat_app_e2 (E_v X_v : ℂ × ℂ) : cMatApp (frameMat E_v X_v) (0, 1) = X_v := by
  ext <;> simp [frameMat, cMatApp]

lemma frameMatInv_app_second {E_v X_v : ℂ × ℂ} (h : cDet2 E_v X_v ≠ 0) :
    cMatApp (frameMatInv E_v X_v) X_v = (0, 1) := by
  have h1 : cMatApp (frameMatInv E_v X_v) (cMatApp (frameMat E_v X_v) (0, 1)) = (0, 1) := by
    rw [← cMatApp_mul, frameMatInv_mul_frameMat h]; ext <;> simp [cMatApp]
  rwa [frameMat_app_e2] at h1

lemma eq_lowerUnipMat_of_det_one_fix_e2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : U.det = 1) (hfix : cMatApp U (0, 1) = (0, 1)) :
    U = lowerUnipMat (U 1 0) := by
  have h01 : U 0 1 = 0 := by simpa [cMatApp] using congrArg Prod.fst hfix
  have h11 : U 1 1 = 1 := by simpa [cMatApp] using congrArg Prod.snd hfix
  have h00 : U 0 0 = 1 := by
    rw [Matrix.det_fin_two, h01, h11, mul_one, zero_mul, sub_zero] at hdet; exact hdet
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipMat, h00, h01, h11]

lemma lowerUnipMat_mul (a b : ℂ) : lowerUnipMat a * lowerUnipMat b = lowerUnipMat (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma lowerUnipMat_zero : lowerUnipMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipMat]

/-- Composed product `M (K - 1) * ... * M 0` of block Jacobians along an arm. -/
def armComposeMat : ∀ {K : ℕ}, (Fin K → Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | K + 1, M => M (Fin.last K) * armComposeMat (fun k : Fin K => M k.castSucc)

lemma armComposeMat_det_one {K : ℕ} {M : Fin K → Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ k : Fin K, (M k).det = 1) : (armComposeMat M).det = 1 := by
  induction K with
  | zero => simp [armComposeMat]
  | succ K ih =>
    dsimp only [armComposeMat]
    rw [Matrix.det_mul, hdet (Fin.last K), ih (fun k => hdet k.castSucc), one_mul]

lemma armComposeMat_app {K : ℕ} {M : Fin K → Matrix (Fin 2) (Fin 2) ℂ} {X : Fin (K + 1) → ℂ × ℂ}
    (hstep : ∀ k : Fin K, X k.succ = cMatApp (M k) (X k.castSucc)) :
    X (Fin.last K) = cMatApp (armComposeMat M) (X 0) := by
  induction K with
  | zero => ext <;> simp [armComposeMat, cMatApp]
  | succ K ih =>
    dsimp only [armComposeMat]
    have hprev := ih (X := fun r => X r.castSucc) (fun k => hstep k.castSucc)
    rw [Fin.castSucc_zero] at hprev
    rw [cMatApp_mul, ← hprev, ← hstep (Fin.last K)]; rfl

lemma armComposeMat_conjugate_lowerUnip {K : ℕ}
    {M : Fin K → Matrix (Fin 2) (Fin 2) ℂ} {F_m F_inv : Fin (K + 1) → Matrix (Fin 2) (Fin 2) ℂ}
    {s : Fin K → ℂ}
    (hinv_l : ∀ k : Fin (K + 1), F_inv k * F_m k = 1)
    (hinv_r : ∀ k : Fin (K + 1), F_m k * F_inv k = 1)
    (hconj : ∀ k : Fin K, F_inv k.succ * M k * F_m k.castSucc = lowerUnipMat (s k)) :
    F_inv (Fin.last K) * armComposeMat M * F_m 0 = lowerUnipMat (∑ k : Fin K, s k) := by
  induction K with
  | zero =>
    simp only [armComposeMat, Matrix.mul_one, Fin.last_zero, Fin.sum_univ_zero, lowerUnipMat_zero]
    exact hinv_l 0
  | succ K ih =>
    dsimp only [armComposeMat]
    have hprev := ih (fun k => hinv_l k.castSucc) (fun k => hinv_r k.castSucc) (fun k => hconj k.castSucc)
    rw [Fin.castSucc_zero] at hprev
    have hstep := hconj (Fin.last K)
    have hid : F_m (Fin.last K).castSucc * F_inv (Fin.last K).castSucc = 1 := hinv_r _
    calc F_inv (Fin.last (K + 1)) * (M (Fin.last K) * armComposeMat (fun k : Fin K => M k.castSucc)) * F_m 0
        = F_inv (Fin.last K).succ * M (Fin.last K) * (F_m (Fin.last K).castSucc * F_inv (Fin.last K).castSucc) *
            armComposeMat (fun k : Fin K => M k.castSucc) * F_m 0 := by
          rw [hid, Matrix.mul_one]; simp only [Matrix.mul_assoc]; rfl
      _ = (F_inv (Fin.last K).succ * M (Fin.last K) * F_m (Fin.last K).castSucc) *
            (F_inv (Fin.last K).castSucc * armComposeMat (fun k : Fin K => M k.castSucc) * F_m 0) := by
          simp only [Matrix.mul_assoc]
      _ = lowerUnipMat (s (Fin.last K)) * lowerUnipMat (∑ k : Fin K, s k.castSucc) := by rw [hstep, hprev]
      _ = lowerUnipMat (s (Fin.last K) + ∑ k : Fin K, s k.castSucc) := lowerUnipMat_mul _ _
      _ = lowerUnipMat (∑ k : Fin (K + 1), s k) := by rw [Fin.sum_univ_castSucc, add_comm]

/-! ## 3. Unipotent Arm Shear Polynomial + Bounded Remainder (`R07` L147–151) -/

/-- Polynomial degree `q = ⌈15 / ε⌉₊` giving `(q + 1) * ε / 2 > 7`. -/
def armShearDeg (κ : ℝ) : ℕ := Nat.ceil (15 / armPropEps κ)

private lemma thirtytwo_le_exp_four : (32 : ℝ) ≤ Real.exp 4 := by
  have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have hpow : (5 / 4 : ℝ) ^ 16 ≤ (Real.exp (1 / 4)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
  rw [← Real.exp_natCast_mul] at hpow
  have h16 : ((16 : ℕ) : ℝ) * (1 / 4 : ℝ) = 4 := by norm_num
  rw [h16] at hpow
  exact (by norm_num : (32 : ℝ) ≤ (5 / 4 : ℝ) ^ 16).trans hpow

/-- Main unipotent arm shear decomposition (`R07` L140–151): the composed large-block arm Jacobian
`M_arm t` is conjugated by the determinant-one boundary frames into `lowerUnipMat (s_arm t)`, where
`s_arm` is holomorphic on `ball 0 (2 * exp (ε M_cut / 2))` and admits a degree-`q` polynomial
approximation with remainder `≤ 4 * ‖t‖ ^ (q + 1)` on `closedBall 0 1`. -/
theorem arm_unipotent_shear_decomp {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch) :
    let R₀ : ℝ := 2 * Real.exp (ctx.ε * ctx.M_cut / 2)
    let M_arm : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => armComposeMat (fun k => P.M_blk k t)
    let X_bdry : Fin (ch.K + 1) → ℂ → ℂ × ℂ := fun r t => deriv (P.Z_bdry r) t
    let q : ℕ := armShearDeg ctx.κ
    ∃ (s_arm : ℂ → ℂ) (c_poly : Fin (q + 1) → ℂ),
      DifferentiableOn ℂ s_arm (ball 0 R₀) ∧
      (∀ t ∈ ball (0 : ℂ) R₀,
        (M_arm t).det = 1 ∧
        X_bdry (Fin.last ch.K) t = cMatApp (M_arm t) (X_bdry 0 t) ∧
        (∀ r : Fin (ch.K + 1), 1 / 2 ≤ ‖cDet2 (ctx.E_c (ch.b r)) (X_bdry r t)‖) ∧
        frameMatInv (ctx.E_c (ch.b (Fin.last ch.K))) (X_bdry (Fin.last ch.K) t) * M_arm t *
          frameMat (ctx.E_c (ch.b 0)) (X_bdry 0 t) = lowerUnipMat (s_arm t)) ∧
      (∀ t ∈ closedBall (0 : ℂ) 1,
        ‖s_arm t - ∑ r : Fin (q + 1), c_poly r * t ^ r.val‖ ≤ 4 * ‖t‖ ^ (q + 1)) := by
  intro R₀ M_arm X_bdry q
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have hM2 : 2 ≤ ctx.M_cut := ctx.M_cut_ge_two
  have h4_cut : 4 ≤ Real.exp (ctx.ε * ctx.M_cut / 2) := by
    have := (div_le_iff₀ hε_pos).mp ctx.M_cut_ge_eight_div_eps
    linarith [Real.add_one_le_exp (ctx.ε * ctx.M_cut / 2)]
  -- Helper: `R_k = exp(ε m_k / 2)` for each block `k : Fin ch.K`
  let m_k (k : Fin ch.K) : ℝ := ctx.Δ (ch.b k.castSucc)
  let R_k (k : Fin ch.K) : ℝ := Real.exp (ctx.ε * m_k k / 2)
  have hm_ge : ∀ k : Fin ch.K, ctx.M_cut ≤ m_k k := ch.depth_ge_cut
  have hR_ge4 : ∀ k : Fin ch.K, 4 ≤ R_k k := fun k =>
    h4_cut.trans (Real.exp_le_exp.mpr (by nlinarith [hm_ge k]))
  have h2R_lt : ∀ k : Fin ch.K, 2 * R_k k < Real.exp (ctx.ε * m_k k) := fun k => by
    have hsq : R_k k * R_k k = Real.exp (ctx.ε * m_k k) := by dsimp only [R_k]; rw [← Real.exp_add]; congr 1; ring
    nlinarith [hR_ge4 k]
  have hR₀_le : ∀ k : Fin ch.K, R₀ ≤ 2 * R_k k := fun k =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hm_ge k])) zero_le_two
  -- Boundary derivative identity with `X₀` at `r = 0` and denominator bounds at all `r`
  have hX0_eq : ∀ t : ℂ, X_bdry 0 t = ctx.X₀_c (ch.b 0) := fun t => by
    dsimp only [X_bdry]; rw [show P.Z_bdry 0 = fun s : ℂ => s • ctx.X₀_c ctx.p from funext P.Z_zero_eq, ch.b_zero]
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (ctx.X₀_c ctx.p)).deriv
  have hdet_one_0 : ∀ i : ℕ, cDet2 (ctx.E_c i) (ctx.X₀_c i) = 1 := fun i => by
    have h := ctx.det2_E_X₀ i
    dsimp only [cDet2, ArmBlockCtx.E_c, ArmBlockCtx.X₀_c]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact_mod_cast h
  have hdenom_blk : ∀ (k : Fin ch.K) (t : ℂ), t ∈ closedBall (0 : ℂ) (2 * R_k k) →
      1 / 2 ≤ ‖cDet2 (ctx.E_c (ch.b k.castSucc)) (X_bdry k.castSucc t)‖ ∧
      1 / 2 ≤ ‖cDet2 (ctx.E_c (ch.b k.succ)) (X_bdry k.succ t)‖ := fun k t ht => by
    have herr := P.X_bdry_err_le k t ht
    have he_small : Real.exp (-4 * ctx.ε * m_k k) ≤ 1 / 2 := by
      have h1 : (4 : ℝ) ≤ Real.exp (4 * ctx.ε * m_k k) := (hR_ge4 k).trans (Real.exp_le_exp.mpr (by nlinarith [hm_ge k]))
      rw [show -4 * ctx.ε * m_k k = -(4 * ctx.ε * m_k k) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have haux : ∀ (r : Fin (ch.K + 1)),
        cNorm (X_bdry r t - ctx.X₀_c (ch.b r)) ≤ Real.exp (-ctx.Δ (ch.b r) - 4 * ctx.ε * m_k k) →
        1 / 2 ≤ ‖cDet2 (ctx.E_c (ch.b r)) (X_bdry r t)‖ := fun r hr => by
      have hsub : ‖cDet2 (ctx.E_c (ch.b r)) (X_bdry r t) - 1‖ ≤ 1 / 2 := by
        rw [← hdet_one_0 (ch.b r), ← cDet2_sub_right]
        calc ‖cDet2 (ctx.E_c (ch.b r)) (X_bdry r t - ctx.X₀_c (ch.b r))‖
            ≤ cNorm (ctx.E_c (ch.b r)) * cNorm (X_bdry r t - ctx.X₀_c (ch.b r)) := cDet2_norm_le _ _
          _ ≤ Real.exp (ctx.Δ (ch.b r)) * Real.exp (-ctx.Δ (ch.b r) - 4 * ctx.ε * m_k k) := by
              rw [ctx.cNorm_E_c]; exact mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
          _ = Real.exp (-4 * ctx.ε * m_k k) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ 1 / 2 := he_small
      have htri := norm_sub_norm_le (1 : ℂ) (cDet2 (ctx.E_c (ch.b r)) (X_bdry r t))
      rw [norm_one, norm_sub_rev] at htri; linarith
    exact ⟨haux k.castSucc herr.1, haux k.succ herr.2⟩
  have hdenom_all : ∀ (r : Fin (ch.K + 1)) (t : ℂ), t ∈ ball (0 : ℂ) R₀ →
      1 / 2 ≤ ‖cDet2 (ctx.E_c (ch.b r)) (X_bdry r t)‖ := fun r t ht => by
    by_cases hr0 : r.val = 0
    · have : r = 0 := Fin.ext hr0; subst this; rw [hX0_eq t, hdet_one_0, norm_one]; norm_num
    · let k : Fin ch.K := ⟨r.val - 1, by omega⟩
      have hks : k.succ = r := Fin.ext (by simp only [Fin.val_succ, k]; omega)
      rw [← hks]
      exact (hdenom_blk k t (closedBall_subset_closedBall (hR₀_le k) (ball_subset_closedBall ht))).2
  -- Block shears `s_k t := (F_{k+1}⁻¹ * M_k * F_k) 1 0`
  let s_blk (k : Fin ch.K) (t : ℂ) : ℂ :=
    (frameMatInv (ctx.E_c (ch.b k.succ)) (X_bdry k.succ t) * P.M_blk k t *
      frameMat (ctx.E_c (ch.b k.castSucc)) (X_bdry k.castSucc t)) 1 0
  have hs_blk_unip : ∀ (k : Fin ch.K) (t : ℂ), t ∈ ball (0 : ℂ) (2 * R_k k) →
      frameMatInv (ctx.E_c (ch.b k.succ)) (X_bdry k.succ t) * P.M_blk k t *
        frameMat (ctx.E_c (ch.b k.castSucc)) (X_bdry k.castSucc t) = lowerUnipMat (s_blk k t) := fun k t ht => by
    have ht_big : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m_k k)) := ball_subset_ball (h2R_lt k).le ht
    have hden := hdenom_blk k t (ball_subset_closedBall ht)
    have hd1 : cDet2 (ctx.E_c (ch.b k.castSucc)) (X_bdry k.castSucc t) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hden; linarith
    have hd2 : cDet2 (ctx.E_c (ch.b k.succ)) (X_bdry k.succ t) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hden; linarith
    refine eq_lowerUnipMat_of_det_one_fix_e2 ?_ ?_
    · rw [Matrix.det_mul, Matrix.det_mul, frameMatInv_det hd2, P.M_blk_det k t ht_big, frameMat_det hd1, one_mul, one_mul]
    · rw [cMatApp_mul, cMatApp_mul, frameMat_app_e2, ← P.M_blk_deriv k t ht_big, frameMatInv_app_second hd2]
  -- Holomorphy of `X_bdry r` on `ball 0 (2 * R_k k)` for `r = k.castSucc, k.succ`
  have hX_diff_blk : ∀ (k : Fin ch.K),
      DifferentiableOn ℂ (X_bdry k.castSucc) (ball 0 (2 * R_k k)) ∧
      DifferentiableOn ℂ (X_bdry k.succ) (ball 0 (2 * R_k k)) := fun k => by
    have hsub_big : ball (0 : ℂ) (2 * R_k k) ⊆ ball 0 (Real.exp (ctx.ε * m_k k)) := ball_subset_ball (h2R_lt k).le
    have hd_succ : DifferentiableOn ℂ (P.Z_bdry k.succ) (ball 0 (Real.exp (ctx.ε * m_k k))) := by
      have h1 := P.Z_bdry_diff k.succ
      have hne : k.succ.val ≠ 0 := by simp
      have heq : ch.b ⟨k.succ.val - 1, by omega⟩ = ch.b k.castSucc := congrArg ch.b (Fin.ext (by simp))
      simpa only [hne, ↓reduceDIte, heq] using h1
    have hd_cast : DifferentiableOn ℂ (P.Z_bdry k.castSucc) (ball 0 (Real.exp (ctx.ε * m_k k))) := by
      by_cases hk0 : k.val = 0
      · have : k.castSucc = 0 := Fin.ext (by simp [hk0])
        rw [this, show P.Z_bdry 0 = fun s : ℂ => s • ctx.X₀_c ctx.p from funext P.Z_zero_eq]
        exact (differentiable_id.smul_const _).differentiableOn
      · have hne : k.castSucc.val ≠ 0 := by simpa using hk0
        have hle : m_k k ≤ ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩) :=
          ch.depth_antitone (show (⟨k.castSucc.val - 1, by omega⟩ : Fin (ch.K + 1)) ≤ k.castSucc by
            change k.castSucc.val - 1 ≤ k.castSucc.val; omega)
        have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * m_k k)) ⊆
            ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩))) :=
          ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hε_pos.le))
        exact (P.Z_bdry_diff k.castSucc).mono (by simpa only [hne, ↓reduceDIte] using hsub)
    exact ⟨(hd_cast.deriv isOpen_ball).mono hsub_big, (hd_succ.deriv isOpen_ball).mono hsub_big⟩
  have hs_blk_diff : ∀ k : Fin ch.K, DifferentiableOn ℂ (s_blk k) (ball 0 (2 * R_k k)) := fun k => by
    have hX := hX_diff_blk k
    have hsub_big : ball (0 : ℂ) (2 * R_k k) ⊆ ball 0 (Real.exp (ctx.ε * m_k k)) := ball_subset_ball (h2R_lt k).le
    have hF_diff : ∀ (r : Fin (ch.K + 1)), DifferentiableOn ℂ (X_bdry r) (ball 0 (2 * R_k k)) →
        (∀ t ∈ ball (0 : ℂ) (2 * R_k k), cDet2 (ctx.E_c (ch.b r)) (X_bdry r t) ≠ 0) →
        ∀ p q : Fin 2, DifferentiableOn ℂ (fun t => frameMat (ctx.E_c (ch.b r)) (X_bdry r t) p q) (ball 0 (2 * R_k k)) ∧
          DifferentiableOn ℂ (fun t => frameMatInv (ctx.E_c (ch.b r)) (X_bdry r t) p q) (ball 0 (2 * R_k k)) := fun r hXr hnz p q => by
      have h1 : DifferentiableOn ℂ (fun t => (X_bdry r t).1) (ball 0 (2 * R_k k)) := differentiable_fst.comp_differentiableOn hXr
      have h2 : DifferentiableOn ℂ (fun t => (X_bdry r t).2) (ball 0 (2 * R_k k)) := differentiable_snd.comp_differentiableOn hXr
      have hdet_d : DifferentiableOn ℂ (fun t => cDet2 (ctx.E_c (ch.b r)) (X_bdry r t)) (ball 0 (2 * R_k k)) :=
        ((differentiableOn_const _).mul h2).sub ((differentiableOn_const _).mul h1)
      have hinv_d : DifferentiableOn ℂ (fun t => (cDet2 (ctx.E_c (ch.b r)) (X_bdry r t))⁻¹) (ball 0 (2 * R_k k)) :=
        hdet_d.inv hnz
      fin_cases p <;> fin_cases q <;> constructor <;> dsimp only [frameMat, frameMatInv]
      · exact hinv_d.mul (differentiableOn_const _)
      · exact h2
      · exact h1
      · exact h1.neg
      · exact hinv_d.mul (differentiableOn_const _)
      · exact (hinv_d.mul (differentiableOn_const _)).neg
      · exact h2
      · exact hinv_d.mul (differentiableOn_const _)
    have hnz1 : ∀ t ∈ ball (0 : ℂ) (2 * R_k k), cDet2 (ctx.E_c (ch.b k.castSucc)) (X_bdry k.castSucc t) ≠ 0 := fun t ht h0 => by
      have := (hdenom_blk k t (ball_subset_closedBall ht)).1; rw [h0, norm_zero] at this; linarith
    have hnz2 : ∀ t ∈ ball (0 : ℂ) (2 * R_k k), cDet2 (ctx.E_c (ch.b k.succ)) (X_bdry k.succ t) ≠ 0 := fun t ht h0 => by
      have := (hdenom_blk k t (ball_subset_closedBall ht)).2; rw [h0, norm_zero] at this; linarith
    have hF1 := hF_diff k.castSucc hX.1 hnz1
    have hF2 := hF_diff k.succ hX.2 hnz2
    dsimp only [s_blk]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have hM := fun p q => (P.M_blk_diff k p q).mono hsub_big
    exact ((((hF2 1 0).2.mul (hM 0 0)).add ((hF2 1 1).2.mul (hM 1 0))).mul (hF1 0 0).1).add
      ((((hF2 1 0).2.mul (hM 0 1)).add ((hF2 1 1).2.mul (hM 1 1))).mul (hF1 1 0).1)
  -- Uniform bound `‖s_blk k t‖ ≤ exp (5 * m_k k)` on `closedBall 0 (R_k k)`
  have hs_blk_le : ∀ (k : Fin ch.K) (t : ℂ), t ∈ closedBall (0 : ℂ) (R_k k) →
      ‖s_blk k t‖ ≤ Real.exp (5 * m_k k) := fun k t ht => by
    have ht_2R : t ∈ closedBall (0 : ℂ) (2 * R_k k) :=
      closedBall_subset_closedBall (by linarith [hR_ge4 k]) ht
    have ht_big : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m_k k)) :=
      (closedBall_subset_ball (by linarith [hR_ge4 k])).trans (ball_subset_ball (h2R_lt k).le) ht
    have hden := hdenom_blk k t ht_2R
    have hinv1 : ‖(cDet2 (ctx.E_c (ch.b k.castSucc)) (X_bdry k.castSucc t))⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact (inv_le_comm₀ (by linarith [hden.1]) zero_lt_two).mpr (by linarith [hden.1])
    have hinv2 : ‖(cDet2 (ctx.E_c (ch.b k.succ)) (X_bdry k.succ t))⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact (inv_le_comm₀ (by linarith [hden.2]) zero_lt_two).mpr (by linarith [hden.2])
    have hX_le1 : ∀ (r : Fin (ch.K + 1)), (r = k.castSucc ∨ r = k.succ) → cNorm (X_bdry r t) ≤ 1 := fun r hr => by
      have hball_nhds : ball (0 : ℂ) (Real.exp (ctx.ε * m_k k)) ∈ 𝓝 t := isOpen_ball.mem_nhds ht_big
      have hfeq : P.Z_bdry r =ᶠ[𝓝 t] P.Z_blk k (ch.b r : ℤ) := Filter.eventually_of_mem hball_nhds fun s hs => by
        rcases hr with rfl | rfl
        · exact (P.Z_blk_start k s hs).symm
        · exact (P.Z_blk_end k s hs).symm
      have hd_eq : X_bdry r t = deriv (P.Z_blk k (ch.b r : ℤ)) t := hfeq.deriv_eq
      rw [hd_eq]
      have hin : inSeg (ch.b k.castSucc) (ch.b k.succ) (ch.b r) := by
        rcases hr with rfl | rfl
        · exact ⟨min_le_left _ _, le_max_left _ _⟩
        · exact ⟨min_le_right _ _, le_max_right _ _⟩
      exact (P.X_blk_le k (ch.b r) hin t ht_2R).trans (Real.exp_le_one_iff.mpr (by nlinarith [ctx.hκ_pos, hm_ge k]))
    have hB : 0 ≤ 2 * Real.exp (m_k k) := by positivity
    have hE_ent : ∀ (r : Fin (ch.K + 1)), ctx.Δ (ch.b r) ≤ m_k k →
        ‖(ctx.E_c (ch.b r)).1‖ ≤ Real.exp (m_k k) ∧ ‖(ctx.E_c (ch.b r)).2‖ ≤ Real.exp (m_k k) := fun r hr => by
      have hcn : cNorm (ctx.E_c (ch.b r)) ≤ Real.exp (m_k k) := by rw [ctx.cNorm_E_c]; exact Real.exp_le_exp.mpr hr
      have hn := (norm_le_cNorm (ctx.E_c (ch.b r))).trans hcn
      rw [Prod.norm_def, max_le_iff] at hn; exact hn
    have hX_ent : ∀ (r : Fin (ch.K + 1)), (r = k.castSucc ∨ r = k.succ) →
        ‖(X_bdry r t).1‖ ≤ 2 * Real.exp (m_k k) ∧ ‖(X_bdry r t).2‖ ≤ 2 * Real.exp (m_k k) := fun r hr => by
      have hn := (norm_le_cNorm (X_bdry r t)).trans (hX_le1 r hr)
      rw [Prod.norm_def, max_le_iff] at hn
      have h1 : (1 : ℝ) ≤ 2 * Real.exp (m_k k) := by linarith [Real.one_le_exp (show 0 ≤ m_k k by linarith [hm_ge k])]
      exact ⟨hn.1.trans h1, hn.2.trans h1⟩
    have hF1_le : ∀ p q : Fin 2, ‖frameMat (ctx.E_c (ch.b k.castSucc)) (X_bdry k.castSucc t) p q‖ ≤ 2 * Real.exp (m_k k) := fun p q => by
      have hE := hE_ent k.castSucc le_rfl; have hX := hX_ent k.castSucc (Or.inl rfl)
      fin_cases p <;> fin_cases q <;> dsimp [frameMat]
      · rw [norm_mul]; exact mul_le_mul hinv1 hE.1 (norm_nonneg _) zero_le_two
      · exact hX.1
      · rw [norm_mul]; exact mul_le_mul hinv1 hE.2 (norm_nonneg _) zero_le_two
      · exact hX.2
    have hF2_le : ∀ p q : Fin 2, ‖frameMatInv (ctx.E_c (ch.b k.succ)) (X_bdry k.succ t) p q‖ ≤ 2 * Real.exp (m_k k) := fun p q => by
      have hE := hE_ent k.succ (by linarith [ch.depth_drop k]); have hX := hX_ent k.succ (Or.inr rfl)
      fin_cases p <;> fin_cases q <;> dsimp [frameMatInv]
      · exact hX.2
      · rw [norm_neg]; exact hX.1
      · rw [norm_neg, norm_mul]; exact mul_le_mul hinv2 hE.2 (norm_nonneg _) zero_le_two
      · rw [norm_mul]; exact mul_le_mul hinv2 hE.1 (norm_nonneg _) zero_le_two
    have hM_le : ∀ p q : Fin 2, ‖P.M_blk k t p q‖ ≤ 2 * Real.exp (m_k k) := fun p q =>
      (P.M_blk_entry_le k t ht_big p q).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ctx.hκ_pos, hm_ge k])) zero_le_two)
    have hprod_le : ∀ (A B' C' : Matrix (Fin 2) (Fin 2) ℂ) (K_b : ℝ), 0 ≤ K_b →
        (∀ p q, ‖A p q‖ ≤ K_b) → (∀ p q, ‖B' p q‖ ≤ K_b) → (∀ p q, ‖C' p q‖ ≤ K_b) →
        ‖(A * B' * C') 1 0‖ ≤ 4 * K_b ^ 3 := fun A B' C' K_b hK hA hB' hC' => by
      have hAB : ∀ p q, ‖(A * B') p q‖ ≤ 2 * K_b ^ 2 := fun p q => by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        calc ‖A p 0 * B' 0 q + A p 1 * B' 1 q‖
            ≤ ‖A p 0‖ * ‖B' 0 q‖ + ‖A p 1‖ * ‖B' 1 q‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ K_b * K_b + K_b * K_b := add_le_add (mul_le_mul (hA _ _) (hB' _ _) (norm_nonneg _) hK)
              (mul_le_mul (hA _ _) (hB' _ _) (norm_nonneg _) hK)
          _ = 2 * K_b ^ 2 := by ring
      have hmul : (A * B' * C') 1 0 = (A * B') 1 0 * C' 0 0 + (A * B') 1 1 * C' 1 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul]
      calc ‖(A * B') 1 0 * C' 0 0 + (A * B') 1 1 * C' 1 0‖
          ≤ ‖(A * B') 1 0‖ * ‖C' 0 0‖ + ‖(A * B') 1 1‖ * ‖C' 1 0‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (2 * K_b ^ 2) * K_b + (2 * K_b ^ 2) * K_b :=
            add_le_add (mul_le_mul (hAB _ _) (hC' _ _) (norm_nonneg _) (by positivity))
              (mul_le_mul (hAB _ _) (hC' _ _) (norm_nonneg _) (by positivity))
        _ = 4 * K_b ^ 3 := by ring
    have h32 : (32 : ℝ) ≤ Real.exp (2 * m_k k) :=
      thirtytwo_le_exp_four.trans (Real.exp_le_exp.mpr (by linarith [hm_ge k]))
    calc ‖s_blk k t‖ ≤ 4 * (2 * Real.exp (m_k k)) ^ 3 := hprod_le _ _ _ _ hB hF2_le hM_le hF1_le
      _ = 32 * Real.exp (3 * m_k k) := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring
      _ ≤ Real.exp (2 * m_k k) * Real.exp (3 * m_k k) := mul_le_mul_of_nonneg_right h32 (Real.exp_pos _).le
      _ = Real.exp (5 * m_k k) := by rw [← Real.exp_add]; congr 1; ring
  -- Assemble total shear `s_arm := ∑ k, s_blk k` and degree-`q` Taylor polynomial
  let s_arm : ℂ → ℂ := fun t => ∑ k : Fin ch.K, s_blk k t
  let c_poly : Fin (q + 1) → ℂ := fun r =>
    ∑ k : Fin ch.K, ((r.val.factorial : ℂ)⁻¹ * iteratedDeriv r.val (s_blk k) 0)
  refine ⟨s_arm, c_poly, ?_, ?_, ?_⟩
  · exact DifferentiableOn.fun_sum fun k _ => (hs_blk_diff k).mono (ball_subset_ball (hR₀_le k))
  · intro t ht
    have ht_big : ∀ k : Fin ch.K, t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m_k k)) := fun k =>
      ball_subset_ball ((hR₀_le k).trans (h2R_lt k).le) ht
    have hden_t := fun r => hdenom_all r t ht
    refine ⟨armComposeMat_det_one (fun k => P.M_blk_det k t (ht_big k)),
      armComposeMat_app (X := fun r => X_bdry r t) (fun k => P.M_blk_deriv k t (ht_big k)), hden_t, ?_⟩
    exact armComposeMat_conjugate_lowerUnip
      (F_m := fun r => frameMat (ctx.E_c (ch.b r)) (X_bdry r t))
      (F_inv := fun r => frameMatInv (ctx.E_c (ch.b r)) (X_bdry r t))
      (s := fun k => s_blk k t)
      (fun r => frameMatInv_mul_frameMat (fun h0 => by have := hden_t r; rw [h0, norm_zero] at this; linarith))
      (fun r => frameMat_mul_frameMatInv (fun h0 => by have := hden_t r; rw [h0, norm_zero] at this; linarith))
      (fun k => hs_blk_unip k t (ball_subset_ball (hR₀_le k) ht))
  · intro t ht
    let β : ℝ := 5 - ((q + 1 : ℕ) : ℝ) * ctx.ε / 2
    have hβ_lt : β < -2 := by
      have hceil : 15 / ctx.ε ≤ (q : ℝ) := Nat.le_ceil _
      have h15 : 15 ≤ (q : ℝ) * ctx.ε := (div_le_iff₀ hε_pos).mp hceil
      have hq1 : 15 < ((q + 1 : ℕ) : ℝ) * ctx.ε := by push_cast; linarith
      dsimp only [β]; linarith
    have hsub_sum : s_arm t - ∑ r : Fin (q + 1), c_poly r * t ^ r.val =
        ∑ k : Fin ch.K, (s_blk k t - ∑ r ∈ Finset.range (q + 1),
          ((r.factorial : ℂ)⁻¹ * iteratedDeriv r (s_blk k) 0) * t ^ r) := by
      dsimp only [s_arm, c_poly]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; exact Fin.sum_univ_eq_sum_range (fun r => ((r.factorial : ℂ)⁻¹ * iteratedDeriv r (s_blk k) 0) * t ^ r) (q + 1)
    rw [hsub_sum]
    have hterm_k : ∀ k : Fin ch.K,
        ‖s_blk k t - ∑ r ∈ Finset.range (q + 1), ((r.factorial : ℂ)⁻¹ * iteratedDeriv r (s_blk k) 0) * t ^ r‖ ≤
          2 * Real.exp (β * m_k k) * ‖t‖ ^ (q + 1) := fun k => by
      have hc := complex_taylor_poly_tail_le (by linarith [hR_ge4 k]) (Real.exp_pos _).le (hs_blk_diff k)
        (hs_blk_le k) q t ht
      refine hc.trans_eq ?_
      have hpow : (R_k k)⁻¹ ^ (q + 1) = Real.exp (-(((q + 1 : ℕ) : ℝ) * (ctx.ε * m_k k / 2))) := by
        dsimp only [R_k]; rw [← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
      rw [hpow, mul_assoc (2 : ℝ) (Real.exp (5 * m_k k)), ← Real.exp_add]
      congr 2; congr 1; dsimp only [β]; ring
    have hm_sep : ∀ k : Fin ch.K, ((ch.K - 1 - k.val : ℕ) : ℝ) ≤ m_k k := fun k => by
      have hback : ∀ (n : ℕ) (hn : n < ch.K), (n : ℝ) ≤ m_k ⟨ch.K - 1 - n, by omega⟩ := fun n => by
        induction n with
        | zero => intro _; have := hm_ge ⟨ch.K - 1 - 0, by omega⟩; push_cast; linarith
        | succ d ih =>
          intro hd
          have hdrop := ch.depth_drop ⟨ch.K - 1 - (d + 1), by omega⟩
          have hprev := ih (by omega)
          have heq1 : (⟨ch.K - 1 - (d + 1), by omega⟩ : Fin ch.K).succ = (⟨ch.K - 1 - d, by omega⟩ : Fin ch.K).castSucc := by
            ext; simp; omega
          rw [heq1] at hdrop; change m_k ⟨ch.K - 1 - d, by omega⟩ ≤ m_k ⟨ch.K - 1 - (d + 1), by omega⟩ - 1 at hdrop
          push_cast; linarith
      have hres := hback (ch.K - 1 - k.val) (by omega)
      convert hres using 2; ext; dsimp only; omega
    have hr_le : Real.exp β ≤ (2 : ℝ)⁻¹ := by
      have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      exact (Real.exp_le_exp.mpr hβ_lt.le).trans (by rw [Real.exp_neg]; exact inv_anti₀ zero_lt_two h1)
    calc ‖∑ k : Fin ch.K, (s_blk k t - ∑ r ∈ Finset.range (q + 1), ((r.factorial : ℂ)⁻¹ * iteratedDeriv r (s_blk k) 0) * t ^ r)‖
        ≤ ∑ k : Fin ch.K, ‖s_blk k t - ∑ r ∈ Finset.range (q + 1), ((r.factorial : ℂ)⁻¹ * iteratedDeriv r (s_blk k) 0) * t ^ r‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin ch.K, 2 * Real.exp (β * m_k k) * ‖t‖ ^ (q + 1) := Finset.sum_le_sum fun k _ => hterm_k k
      _ ≤ ∑ k : Fin ch.K, (2 * ‖t‖ ^ (q + 1)) * ((2 : ℝ)⁻¹) ^ (ch.K - 1 - k.val) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : Real.exp (β * m_k k) ≤ ((2 : ℝ)⁻¹) ^ (ch.K - 1 - k.val) := by
            calc Real.exp (β * m_k k) ≤ Real.exp (β * ((ch.K - 1 - k.val : ℕ) : ℝ)) :=
                  Real.exp_le_exp.mpr (by nlinarith [hm_sep k])
              _ = (Real.exp β) ^ (ch.K - 1 - k.val) := by rw [← Real.exp_natCast_mul]; congr 1; ring
              _ ≤ ((2 : ℝ)⁻¹) ^ (ch.K - 1 - k.val) := pow_le_pow_left₀ (Real.exp_pos _).le hr_le _
          calc 2 * Real.exp (β * m_k k) * ‖t‖ ^ (q + 1) = (2 * ‖t‖ ^ (q + 1)) * Real.exp (β * m_k k) := by ring
            _ ≤ (2 * ‖t‖ ^ (q + 1)) * ((2 : ℝ)⁻¹) ^ (ch.K - 1 - k.val) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * ‖t‖ ^ (q + 1)) * ∑ r ∈ Finset.range ch.K, ((2 : ℝ)⁻¹) ^ r := by
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_bij (fun (k : Fin ch.K) _ => ch.K - 1 - k.val) (fun k _ => Finset.mem_range.mpr (by omega))
            (fun k₁ _ k₂ _ h => Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
            (fun r hr => ⟨⟨ch.K - 1 - r, by rw [Finset.mem_range] at hr; omega⟩, Finset.mem_univ _, by rw [Finset.mem_range] at hr; dsimp only; omega⟩)
            fun _ _ => rfl
      _ ≤ (2 * ‖t‖ ^ (q + 1)) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          have hrew : (((2 : ℝ)⁻¹) ^ ch.K - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - ((2 : ℝ)⁻¹) ^ ch.K) := by ring
          rw [hrew]
          have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ ch.K := by positivity
          linarith
      _ = 4 * ‖t‖ ^ (q + 1) := by ring

end

end SmallParameterStandardMap.TwoPeak.R18
