module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c1b_EndpointDomination
public import SmallParameterStandardMap.TwoPeak.R18.Step5e_CrossingAC

@[expose] public section

/-!
# `R18` Step 6e2c2a1: Canonical Inward Crossings & Shift Equivariance (`R04`, `R07`, `R18` L102–110)

Constructs `shiftKLimZ`, the explicit measurable inward frame inverse `limInwardFrameInv`,
`limInwardVec`, and `limInwardCrossing` on `KLimPath × ℝ`, and proves exact equivariance of both
left- and right-inward crossings under `shiftKLimZ` and simultaneous `-r` level shifts.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Two-Sided Shift `shiftKLimZ` & Explicit Inward Frame Inverse -/

/-- Two-sided integer time shift on `KLimPath`. -/
def shiftKLimZ (k : ℤ) (w : KLimPath) : KLimPath := fun t => w (t + k)

lemma continuous_shiftKLimZ (k : ℤ) : Continuous (shiftKLimZ k) :=
  continuous_pi fun t => continuous_apply (t + k)

lemma measurable_shiftKLimZ (k : ℤ) : Measurable (shiftKLimZ k) :=
  measurable_pi_iff.mpr fun t => measurable_pi_apply (X := fun _ : ℤ => KLimStep) (t + k)

lemma shiftKLimZ_liftToKLim {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_param : ℝ) (j : ℤ) (z : LiftState Torus) :
    liftToKLim h_mult F k_param (liftShiftZ j z) = shiftKLimZ j (liftToKLim h_mult F k_param z) := by
  funext t; rfl

lemma limX_shiftKLimZ (k : ℤ) (w : KLimPath) (t : ℤ) : limX (shiftKLimZ k w) t = limX w (t + k) := rfl
lemma limE_shiftKLimZ (k : ℤ) (w : KLimPath) (t : ℤ) : limE (shiftKLimZ k w) t = limE w (t + k) := rfl

/-- Explicit measurable inverse of `limInwardFrame isLeft s` (exact for all `s ≠ 0`). -/
noncomputable def limInwardFrameInv (isLeft : Bool) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![2 * Real.pi, 0; 2 * Real.pi, -(2 * Real.pi) / s]
  if isLeft then N else reversalFrame * N

lemma limInwardFrameInv_eq {isLeft : Bool} {s : ℝ} (hs : s ≠ 0) :
    limInwardFrameInv isLeft s = (limInwardFrame isLeft s)⁻¹ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hdetA : (actionFrame s).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 hpi)
  have hdetR : reversalFrame.det ≠ 0 := by rw [reversalFrame_det]; norm_num
  cases isLeft
  · dsimp only [limInwardFrameInv, limInwardFrame]
    rw [← actionFrame_inv_eq hs]
    have hmul : (actionFrame s * reversalFrame) * (reversalFrame * (actionFrame s)⁻¹) = 1 := by
      calc (actionFrame s * reversalFrame) * (reversalFrame * (actionFrame s)⁻¹)
          = actionFrame s * (reversalFrame * reversalFrame) * (actionFrame s)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = actionFrame s * (actionFrame s)⁻¹ := by rw [reversalFrame_mul_self, Matrix.mul_one]
        _ = 1 := (sl2Mat_mul_inv hdetA).1
    have hdetAR : (actionFrame s * reversalFrame).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero hdetA hdetR
    calc reversalFrame * (actionFrame s)⁻¹
        = ((actionFrame s * reversalFrame)⁻¹ * (actionFrame s * reversalFrame)) *
            (reversalFrame * (actionFrame s)⁻¹) := by rw [(sl2Mat_mul_inv hdetAR).2, Matrix.one_mul]
      _ = (actionFrame s * reversalFrame)⁻¹ *
            ((actionFrame s * reversalFrame) * (reversalFrame * (actionFrame s)⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = (actionFrame s * reversalFrame)⁻¹ := by rw [hmul, Matrix.mul_one]
  · dsimp only [limInwardFrameInv, limInwardFrame]; exact (actionFrame_inv_eq hs).symm

/-- Canonical inward tangent vector in angle coordinates on `KLimPath × ℝ`. -/
noncomputable def limInwardVec (isLeft : Bool) (w : KLimPath) (u : ℝ) : ℝ × ℝ :=
  Real.exp (-u) • sl2MatApp (limInwardFrameInv isLeft (limX w 0).1) (limE w 0)

/-- Canonical inward `LabeledCrossing (D_minus / D_plus)` on `KLimPath × ℝ`. -/
noncomputable def limInwardCrossing {D_plus D_minus C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) (w : KLimPath) (u : ℝ) : LabeledCrossing (D_minus / D_plus) :=
  mkLimitingCrossing hDp hDm hC isLeft (limInwardState isLeft (limX w 0)) (limInwardVec isLeft w u)

lemma measurable_limInwardFrameInv_apply (isLeft : Bool) :
    Measurable fun w : KLimPath => sl2MatApp (limInwardFrameInv isLeft (limX w 0).1) (limE w 0) := by
  have hM : Measurable fun s : ℝ => limInwardFrameInv isLeft s := by
    rw [measurable_matrix_iff]; intro i j
    cases isLeft <;> fin_cases i <;> fin_cases j <;>
      simp only [limInwardFrameInv, reversalFrame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte] <;>
      fun_prop
  have hM' : Measurable fun w : KLimPath => limInwardFrameInv isLeft (limX w 0).1 :=
    hM.comp (measurable_fst.comp (measurable_limX 0))
  rw [measurable_matrix_iff] at hM'
  have hE := measurable_limE 0
  exact (((hM' 0 0).mul hE.fst).add ((hM' 0 1).mul hE.snd)).prodMk
    (((hM' 1 0).mul hE.fst).add ((hM' 1 1).mul hE.snd))

lemma measurable_limInwardVec (isLeft : Bool) :
    Measurable fun q : KLimPath × ℝ => limInwardVec isLeft q.1 q.2 := by
  have happ : Measurable fun q : KLimPath × ℝ =>
      sl2MatApp (limInwardFrameInv isLeft (limX q.1 0).1) (limE q.1 0) :=
    (measurable_limInwardFrameInv_apply isLeft).comp measurable_fst
  have hexp : Measurable fun q : KLimPath × ℝ => Real.exp (-q.2) :=
    Real.measurable_exp.comp measurable_snd.neg
  exact (hexp.mul happ.fst).prodMk (hexp.mul happ.snd)

lemma measurableCrossingRV_limInwardCrossing {Ω : Type*} [MeasurableSpace Ω]
    {D_plus D_minus C : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) {W : Ω → KLimPath} {U : Ω → ℝ} (hW : Measurable W) (hU : Measurable U) :
    MeasurableCrossingRV (fun ω => limInwardCrossing hDp hDm hC isLeft (W ω) (U ω)) :=
  measurableCrossingRV_mkLimitingCrossing hDp hDm hC isLeft
    ((measurable_limInwardState isLeft).comp ((measurable_limX 0).comp hW))
    ((measurable_limInwardVec isLeft).comp (hW.prodMk hU))

/-! ## 2. Exact `shiftKLimZ` & Height-Shift Equivariance -/

private lemma bwdCocycle_equivariant_dirs_sys {X : Type*} [MeasurableSpace X]
    (S : InvertibleSL2System X) {x : X} (hx : x ∈ S.oseledetsSet) (hχ : 0 < S.chi x) (n : ℕ) :
    S.T_inv^[n] x ∈ S.oseledetsSet ∧ S.chi (S.T_inv^[n] x) = S.chi x ∧
    (∃ cE : ℝ, cE ≠ 0 ∧ sl2MatApp (cocycleFwd S.T_inv S.M_bwd x n) (S.E_dir x) = cE • S.E_dir (S.T_inv^[n] x)) ∧
    (∃ cY : ℝ, cY ≠ 0 ∧ sl2MatApp (cocycleFwd S.T_inv S.M_bwd x n) (S.Y_dir x) = cY • S.Y_dir (S.T_inv^[n] x)) := by
  induction n with
  | zero =>
    exact ⟨hx, rfl, ⟨1, one_ne_zero, by simp [cocycleFwd, sl2MatApp_one]⟩,
      ⟨1, one_ne_zero, by simp [cocycleFwd, sl2MatApp_one]⟩⟩
  | succ k ih =>
    obtain ⟨hxk, hχk, ⟨cE, hcE, hE_eq⟩, ⟨cY, hcY, hY_eq⟩⟩ := ih
    let xk := S.T_inv^[k] x
    let xk1 := S.T_inv xk
    have hxk1 : xk1 ∈ S.oseledetsSet := S.mapsTo_T_inv_oseledetsSet hxk
    have hχk1 : S.chi xk1 = S.chi x := (S.chi_T_inv_of_oseledetsSet hxk).trans hχk
    have hsp := S.pos_chi_splitting hxk1 (by rw [hχk1]; exact hχ)
    have hT_xk1 : S.T xk1 = xk := S.right_inv xk (S.oseledetsSet_subset_G₀ hxk)
    have hG_xk1 : xk1 ∈ S.G₀ := S.oseledetsSet_subset_G₀ hxk1
    have hMc : S.M_clean xk1 = S.M xk1 := by classical dsimp only [InvertibleSL2System.M_clean]; split_ifs; rfl
    have hdet_sq : (S.M xk1).det ^ 2 = 1 := hMc ▸ S.det_sq_M_clean xk1
    have hdet : (S.M xk1).det ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hdet_sq; norm_num at hdet_sq
    have hMbwd : S.M_bwd xk = (S.M xk1)⁻¹ := by
      classical
      dsimp only [InvertibleSL2System.M_bwd, InvertibleSL2System.M_clean]
      rw [ite_eq_left_iff.mpr fun h => absurd hG_xk1 h]
      exact sl2DetInv_eq_inv hdet_sq
    have hstep_dir : ∀ (u v : ℝ × ℝ), sl2NormSq2 u = 1 → sl2NormSq2 v = 1 →
        sl2Det2 v (sl2MatApp (S.M xk1) u) = 0 →
        ∃ c : ℝ, c ≠ 0 ∧ sl2MatApp (S.M_bwd xk) v = c • u := fun u v hu hv hdet0 => by
      obtain ⟨hcol, habs⟩ := collinear_unit_eq hv hdet0
      have hpos : 0 < sl2Norm2 (sl2MatApp (S.M xk1) u) :=
        lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hdet_sq)))
          (sl2Norm2_matApp_ge_inv_of_unit hdet_sq hu)
      have ha_ne : sl2Inner2 v (sl2MatApp (S.M xk1) u) ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at habs; exact hpos.ne' habs.symm
      refine ⟨(sl2Inner2 v (sl2MatApp (S.M xk1) u))⁻¹, inv_ne_zero ha_ne, ?_⟩
      rw [hMbwd]
      have h1 := congrArg (sl2MatApp (S.M xk1)⁻¹) hcol
      rw [← sl2MatApp_mul, (sl2Mat_mul_inv hdet).2, sl2MatApp_one, sl2MatApp_smul] at h1
      have h2 := congrArg ((sl2Inner2 v (sl2MatApp (S.M xk1) u))⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul] at h2; exact h2.symm
    obtain ⟨aE, haE, hME⟩ := hstep_dir (S.E_dir xk1) (S.E_dir xk) (S.normSq2_E_dir _) (S.normSq2_E_dir _)
      (by simpa [hT_xk1] using hsp.2.2.1)
    obtain ⟨aY, haY, hMY⟩ := hstep_dir (S.Y_dir xk1) (S.Y_dir xk) (S.normSq2_Y_dir _) (S.normSq2_Y_dir _)
      (by simpa [hT_xk1] using hsp.2.1)
    refine ⟨by simpa only [Function.iterate_succ_apply'] using hxk1,
      by simpa only [Function.iterate_succ_apply'] using hχk1,
      ⟨aE * cE, mul_ne_zero haE hcE, ?_⟩, ⟨aY * cY, mul_ne_zero haY hcY, ?_⟩⟩
    · dsimp only [cocycleFwd]; rw [sl2MatApp_mul, hE_eq, sl2MatApp_smul, hME, smul_smul, mul_comm cE aE]
      simp only [Function.iterate_succ_apply']; rfl
    · dsimp only [cocycleFwd]; rw [sl2MatApp_mul, hY_eq, sl2MatApp_smul, hMY, smul_smul, mul_comm cY aY]
      simp only [Function.iterate_succ_apply']; rfl

/-- Core negative-date-shift equivariance for `mkLimitingCrossing` at any regular `x`. -/
private lemma mkLimitingCrossing_shiftDate_neg {D_plus D_minus C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) {x : LimitingState} (hx : x ∈ (limSys D_plus D_minus hC).oseledetsSet)
    (hχ : 0 < (limSys D_plus D_minus hC).chi x) {E : ℝ × ℝ} {c : ℝ} (hc : c ≠ 0)
    (hE : E = c • (limSys D_plus D_minus hC).E_dir x) (n : ℕ) :
    let S := limSys D_plus D_minus hC
    let M := cocycleFwd (limitingInvMap D_plus D_minus) S.M_bwd x n
    (mkLimitingCrossing hDp hDm hC isLeft ((limitingInvMap D_plus D_minus)^[n] x) (sl2MatApp M E)).encode =
      ((mkLimitingCrossing hDp hDm hC isLeft x E).shiftDate (-(n : ℤ))).encode := by
  let S := limSys D_plus D_minus hC
  have hG0 : x ∈ S.G₀ := S.oseledetsSet_subset_G₀ hx
  have hs0 : x.1 ≠ 0 := hG0.1
  obtain ⟨hxn, hχn, ⟨cE, hcE, hME⟩, ⟨cY, hcY, hMY⟩⟩ := bwdCocycle_equivariant_dirs_sys S hx hχ n
  have hfst_all : ∀ k : ℕ, ((limitingInvMap D_plus D_minus)^[k] x).1 = x.1 := fun k => by
    induction k with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', limitingInvMap_fst, ih]
  have hsc_all : ∀ k : ℕ, limScale D_plus D_minus ((limitingInvMap D_plus D_minus)^[k] x) =
      limScale D_plus D_minus x := fun k => by
    induction k with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', limScale_limitingInvMap, ih]
  have hpt : limPointAt (D_minus / D_plus) x.1 ((limitingInvMap D_plus D_minus)^[n] x) =
      scheduleShiftPoint (limScale D_plus D_minus x) (limSchedule (D_minus / D_plus) x.1)
        (-(n : ℤ)) (limPointAt (D_minus / D_plus) x.1 x) := by
    have hiter : ∀ k : ℕ, limPointAt (D_minus / D_plus) x.1 ((limitingInvMap D_plus D_minus)^[k] x) =
        (scheduleInvMap (limScale D_plus D_minus x) (limSchedule (D_minus / D_plus) x.1))^[k]
          (limPointAt (D_minus / D_plus) x.1 x) := fun k => by
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          limPointAt_limitingInvMap hDp hs0 (hfst_all m), hsc_all m, ih]
    rw [hiter n]; cases n with | zero => rfl | succ m => rfl
  let M := cocycleFwd (limitingInvMap D_plus D_minus) S.M_bwd x n
  have hcoc : scheduleShiftCocycle (limScale D_plus D_minus x) (limSchedule (D_minus / D_plus) x.1)
      (-(n : ℤ)) (limPointAt (D_minus / D_plus) x.1 x) = M := by
    cases n with
    | zero => rfl
    | succ m => exact cocycleProdGen_scheduleInvMap_limPointAt hDp hC hG0 rfl (m + 1)
  have hdetM : M.det = 1 := by rw [← hcoc]; exact scheduleShiftCocycle_det_one _ _ _ _
  have hreg0 := mkLimitingCrossing_regular hDp hDm hC isLeft hx hχ hc hE
  have hxn' : (limitingInvMap D_plus D_minus)^[n] x ∈ S.oseledetsSet := hxn
  have hχn' : S.chi ((limitingInvMap D_plus D_minus)^[n] x) = S.chi x := hχn
  have hME_eq : sl2MatApp M E = (c * cE) • S.E_dir ((limitingInvMap D_plus D_minus)^[n] x) := by
    have hME' : sl2MatApp M (S.E_dir x) = cE • S.E_dir ((limitingInvMap D_plus D_minus)^[n] x) := hME
    rw [hE, sl2MatApp_smul]; exact (congrArg (c • ·) hME').trans (smul_smul c cE _)
  have hregn := mkLimitingCrossing_regular hDp hDm hC isLeft hxn' (by rw [hχn']; exact hχ) (mul_ne_zero hc hcE) hME_eq
  have hY_eq : (mkLimitingCrossing hDp hDm hC isLeft ((limitingInvMap D_plus D_minus)^[n] x) (sl2MatApp M E)).Y =
      matApp M (mkLimitingCrossing hDp hDm hC isLeft x E).Y := by
    rw [hregn.2.1, hreg0.2.1]
    have hMY' : sl2MatApp M (S.Y_dir x) = cY • S.Y_dir ((limitingInvMap D_plus D_minus)^[n] x) := hMY
    change (limMult isLeft ((limitingInvMap D_plus D_minus)^[n] x).1 *
        det2 (sl2MatApp M E) (S.Y_dir ((limitingInvMap D_plus D_minus)^[n] x)))⁻¹ •
        S.Y_dir ((limitingInvMap D_plus D_minus)^[n] x) =
      sl2MatApp M ((limMult isLeft x.1 * det2 E (S.Y_dir x))⁻¹ • S.Y_dir x)
    rw [hfst_all n, sl2MatApp_smul, hMY', smul_smul]
    have hdet_pres : det2 (sl2MatApp M E) (S.Y_dir ((limitingInvMap D_plus D_minus)^[n] x)) =
        cY⁻¹ * det2 E (S.Y_dir x) := by
      have h1 : S.Y_dir ((limitingInvMap D_plus D_minus)^[n] x) = cY⁻¹ • sl2MatApp M (S.Y_dir x) := by
        rw [hMY', smul_smul, inv_mul_cancel₀ hcY, one_smul]
      rw [h1, det2_smul_right]; congr 1
      change sl2Det2 (sl2MatApp M E) (sl2MatApp M (S.Y_dir x)) = sl2Det2 E (S.Y_dir x)
      rw [sl2Det2_matApp, hdetM, one_mul]
    rw [hdet_pres]; congr 1
    have hd_ne : limMult isLeft x.1 * det2 E (S.Y_dir x) ≠ 0 := by
      rw [hE, det2_smul_left]; exact mul_ne_zero (limMult_ne_zero isLeft _) (mul_ne_zero hc (S.pos_chi_splitting hx hχ).1)
    field_simp [hcY, limMult_ne_zero isLeft x.1, hd_ne]
  rw [shiftDate_encode (-(n : ℤ)) (mkLimitingCrossing hDp hDm hC isLeft x E)]
  dsimp only [LabeledCrossing.encode]
  have h1 : (limSchedule (D_minus / D_plus) ((limitingInvMap D_plus D_minus)^[n] x).1).isAlternating =
      (limSchedule (D_minus / D_plus) x.1).isAlternating := by rw [hfst_all n]
  have h3 : limMult isLeft ((limitingInvMap D_plus D_minus)^[n] x).1 = limMult isLeft x.1 := by rw [hfst_all n]
  have h4 : (limPointAt (D_minus / D_plus) ((limitingInvMap D_plus D_minus)^[n] x).1
      ((limitingInvMap D_plus D_minus)^[n] x)).1.val =
      (scheduleShiftPoint (limScale D_plus D_minus x) (limSchedule (D_minus / D_plus) x.1)
        (-(n : ℤ)) (limPointAt (D_minus / D_plus) x.1 x)).1.val := by
    rw [← hpt]; simp [limPointAt, limIdxValAt, hfst_all n]
  have h5 : (limPointAt (D_minus / D_plus) ((limitingInvMap D_plus D_minus)^[n] x).1
      ((limitingInvMap D_plus D_minus)^[n] x)).2 =
      (scheduleShiftPoint (limScale D_plus D_minus x) (limSchedule (D_minus / D_plus) x.1)
        (-(n : ℤ)) (limPointAt (D_minus / D_plus) x.1 x)).2 := by rw [← hpt]; rfl
  have h6 : (mkLimitingCrossing hDp hDm hC isLeft ((limitingInvMap D_plus D_minus)^[n] x) (sl2MatApp M E)).E =
      matApp (scheduleShiftCocycle (limScale D_plus D_minus x) (limSchedule (D_minus / D_plus) x.1)
        (-(n : ℤ)) (limPointAt (D_minus / D_plus) x.1 x))
        (mkLimitingCrossing hDp hDm hC isLeft x E).E := by
    rw [hcoc, hregn.1, hreg0.1]; rfl
  have h7 : (mkLimitingCrossing hDp hDm hC isLeft ((limitingInvMap D_plus D_minus)^[n] x) (sl2MatApp M E)).Y =
      matApp (scheduleShiftCocycle (limScale D_plus D_minus x) (limSchedule (D_minus / D_plus) x.1)
        (-(n : ℤ)) (limPointAt (D_minus / D_plus) x.1 x))
        (mkLimitingCrossing hDp hDm hC isLeft x E).Y := by
    rw [hcoc]; exact hY_eq
  exact Prod.ext h1 (Prod.ext (hsc_all n) (Prod.ext h3 (Prod.ext h4 (Prod.ext h5 (Prod.ext h6 h7)))))

private lemma limE_transport_nat {D_plus D_minus C₁ C : ℝ} (hC : 0 < C) {w : KLimPath}
    (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (n : ℕ) :
    sl2MatApp (cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) (limX w 0) n)
      (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)) =
      Real.exp (limH D_plus D_minus C₁ w (n : ℤ)) •
        sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w (n : ℤ)) := by
  have hs0 : (limX w 0).1 ≠ 0 := ((limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1).1
  have hdetA : (actionFrame (limX w 0).1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have horb : ∀ m : ℕ, (limitingMap D_plus D_minus)^[m] (limX w 0) = limX w (m : ℤ) :=
    fun m => (hw.2.1 (m : ℤ)).symm
  have hfst : ∀ m : ℕ, (limX w (m : ℤ)).1 = (limX w 0).1 := fun m => by
    rw [← horb m]; clear horb; induction m with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', limitingMap_fst, ih]
  induction n with
  | zero => simp [cocycleFwd, sl2MatApp_one, limH_zero]
  | succ k ih =>
    dsimp only [cocycleFwd]; rw [sl2MatApp_mul, ih, sl2MatApp_smul, horb k]
    have hphys : limitingPhysDeriv D_plus D_minus (limX w (k : ℤ)) =
        actionFrame (limX w 0).1 * limitingAngleDeriv D_plus D_minus (limX w (k : ℤ)) *
          (actionFrame (limX w 0).1)⁻¹ := by
      unfold limitingPhysDeriv; rw [hfst k, ite_eq_right_iff.mpr fun h => absurd h hs0]
    have hconj : sl2MatApp (limitingAngleDeriv D_plus D_minus (limX w (k : ℤ)))
        (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w (k : ℤ))) =
        sl2MatApp (actionFrame (limX w 0).1)⁻¹
          (sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w (k : ℤ))) (limE w (k : ℤ))) := by
      rw [hphys, Matrix.mul_assoc, sl2MatApp_mul, ← sl2MatApp_mul (actionFrame (limX w 0).1)⁻¹,
        (sl2Mat_mul_inv hdetA).2, sl2MatApp_one, sl2MatApp_mul]
    rw [hconj, hw.2.2.2 (k : ℤ), sl2MatApp_smul, smul_smul, ← Real.exp_add]; congr 2; push_cast; ring

private lemma limE_transport_neg {D_plus D_minus C₁ C : ℝ} (hC : 0 < C) {w : KLimPath}
    (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (n : ℕ) :
    sl2MatApp (cocycleFwd (limitingInvMap D_plus D_minus) (limSys D_plus D_minus hC).M_bwd (limX w 0) n)
      (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)) =
      Real.exp (limH D_plus D_minus C₁ w (-(n : ℤ))) •
        sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w (-(n : ℤ))) := by
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hdetA : (actionFrame (limX w 0).1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hG0.1) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hGk : ∀ k : ℕ, (limitingInvMap D_plus D_minus)^[k] (limX w 0) ∈ (limSys D_plus D_minus hC).G₀ := fun k => by
    induction k with
    | zero => exact hG0
    | succ k ih => rw [Function.iterate_succ_apply']; exact (limSys D_plus D_minus hC).mapsTo_T_inv _ ih
  have horb_neg : ∀ k : ℕ, (limitingInvMap D_plus D_minus)^[k] (limX w 0) = limX w (-(k : ℤ)) := fun k => by
    cases k with | zero => rfl | succ m => exact (hw.2.1 (-((m + 1 : ℕ) : ℤ))).symm
  have hfst : ∀ k : ℕ, (limX w (-(k : ℤ))).1 = (limX w 0).1 := fun k => by
    rw [← horb_neg k]; clear horb_neg; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', limitingInvMap_fst, ih]
  induction n with
  | zero => simp [cocycleFwd, sl2MatApp_one, limH_zero]
  | succ k ih =>
    dsimp only [cocycleFwd]; rw [sl2MatApp_mul, ih, sl2MatApp_smul, limSys_M_bwd_eq_inv hC (hGk k)]
    have hprev : limitingInvMap D_plus D_minus ((limitingInvMap D_plus D_minus)^[k] (limX w 0)) =
        limX w (-((k + 1 : ℕ) : ℤ)) := by
      rw [← Function.iterate_succ_apply' (limitingInvMap D_plus D_minus) k (limX w 0)]; exact horb_neg (k + 1)
    rw [hprev]
    have hstep := hw.2.2.2 (-((k + 1 : ℕ) : ℤ))
    rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega] at hstep
    have hdetL : (limitingAngleDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ)))).det ≠ 0 := by
      rw [limitingAngleDeriv_det_one]; exact one_ne_zero
    have hphys : limitingPhysDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ))) =
        actionFrame (limX w 0).1 * limitingAngleDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ))) *
          (actionFrame (limX w 0).1)⁻¹ := by
      unfold limitingPhysDeriv; rw [hfst (k + 1), ite_eq_right_iff.mpr fun h => absurd h hG0.1]
    have hstep_ang : sl2MatApp (limitingAngleDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ))))
        (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w (-((k + 1 : ℕ) : ℤ)))) =
        Real.exp (limH D_plus D_minus C₁ w (-(k : ℤ)) - limH D_plus D_minus C₁ w (-((k + 1 : ℕ) : ℤ))) •
          sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w (-(k : ℤ))) := by
      rw [← sl2MatApp_smul, ← hstep, hphys, Matrix.mul_assoc, sl2MatApp_mul,
        ← sl2MatApp_mul (actionFrame (limX w 0).1)⁻¹, (sl2Mat_mul_inv hdetA).2, sl2MatApp_one, sl2MatApp_mul]
    have h1 := congrArg (sl2MatApp (limitingAngleDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ))))⁻¹) hstep_ang
    rw [← sl2MatApp_mul, (sl2Mat_mul_inv hdetL).2, sl2MatApp_one, sl2MatApp_smul] at h1
    have h2 := congrArg (Real.exp (limH D_plus D_minus C₁ w (-((k + 1 : ℕ) : ℤ)) -
      limH D_plus D_minus C₁ w (-(k : ℤ))) • ·) h1
    rw [smul_smul, ← Real.exp_add, show (limH D_plus D_minus C₁ w (-((k + 1 : ℕ) : ℤ)) -
      limH D_plus D_minus C₁ w (-(k : ℤ))) + (limH D_plus D_minus C₁ w (-(k : ℤ)) -
      limH D_plus D_minus C₁ w (-((k + 1 : ℕ) : ℤ))) = 0 by ring, Real.exp_zero, one_smul] at h2
    rw [← h2, smul_smul, ← Real.exp_add]; congr 2; ring

/-- Alignment of `limInwardVec` with `± S.E_dir (limInwardState isLeft (limX w 0))`. -/
lemma limInwardVec_align_eq {D_plus D_minus C₁ C : ℝ} (hC : 0 < C)
    (isLeft : Bool) {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    (hrev : isLeft = false → limitingRightRev (limX w 0) ∈ (limSys D_plus D_minus hC).oseledetsSet)
    (hχ : 0 < (limSys D_plus D_minus hC).chi (limX w 0))
    (halign : if isLeft then
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = (limSys D_plus D_minus hC).E_dir (limX w 0) ∨
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -(limSys D_plus D_minus hC).E_dir (limX w 0)
      else
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = (limSys D_plus D_minus hC).Y_dir (limX w 0) ∨
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -(limSys D_plus D_minus hC).Y_dir (limX w 0))
    (u : ℝ) :
    let S := limSys D_plus D_minus hC
    let normA := sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0))
    0 < normA ∧
    ∃ sgn : Bool,
      limInwardVec isLeft w u =
        Real.exp (-(u - Real.log normA)) • ((if sgn then (1 : ℝ) else -1) • S.E_dir (limInwardState isLeft (limX w 0))) := by
  let S := limSys D_plus D_minus hC
  have hs0 : (limX w 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hw.1).1
  have hdetA : (actionFrame (limX w 0).1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hv_ne : sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0) ≠ 0 := fun h0 => by
    have h1 := congrArg (sl2MatApp (actionFrame (limX w 0).1)) h0
    rw [← sl2MatApp_mul, (sl2Mat_mul_inv hdetA).1, sl2MatApp_one] at h1
    have h0' : sl2MatApp (actionFrame (limX w 0).1) 0 = 0 := by simp [sl2MatApp]
    rw [h0'] at h1
    have hsq := hw.2.2.1 0; rw [h1] at hsq; simp [sl2NormSq2] at hsq
  have hnorm_pos : 0 < sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)) := by
    refine Real.sqrt_pos.mpr ?_
    let v := sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)
    by_contra hle; push Not at hle
    have hsq0 : v.1 ^ 2 + v.2 ^ 2 = 0 := le_antisymm hle (by positivity)
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv_ne (Prod.ext h1 h2)
  refine ⟨hnorm_pos, ?_⟩
  have hde : sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0) =
      sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)) •
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) := by
    unfold sl2UnitStep; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  have hexp_eq : Real.exp (-(u - Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0))))) =
      Real.exp (-u) * sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)) := by
    rw [show -(u - Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)))) =
      -u + Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0))) by ring,
      Real.exp_add, Real.exp_log hnorm_pos]
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at halign
    have hsw := ((limSys_rightRev_splitting hC hw.1 (hrev rfl)).2 hχ).1
    have hvec_r : limInwardVec false w u =
        (Real.exp (-u) * sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0))) •
          sl2MatApp reversalFrame (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0)) := by
      unfold limInwardVec; dsimp only [limInwardFrameInv]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← actionFrame_inv_eq hs0, sl2MatApp_mul]
      conv_lhs => rw [hde]
      rw [sl2MatApp_smul, smul_smul]
    have hneg_app : ∀ v : ℝ × ℝ, sl2MatApp reversalFrame (-v) = -sl2MatApp reversalFrame v := fun v => by
      have := sl2MatApp_smul reversalFrame (-1) v; simpa using this
    rcases halign with ha | ha <;> rcases hsw with hs | hs
    · exact ⟨true, by rw [hvec_r, ha, hexp_eq]; simp only [limInwardState, Bool.false_eq_true, ↓reduceIte, one_smul]; exact congrArg (_ • ·) hs⟩
    · exact ⟨false, by rw [hvec_r, ha, hexp_eq]; simp only [limInwardState, Bool.false_eq_true, ↓reduceIte, neg_one_smul]; exact congrArg (_ • ·) hs⟩
    · exact ⟨false, by rw [hvec_r, ha, hneg_app, hexp_eq]; simp only [limInwardState, Bool.false_eq_true, ↓reduceIte, neg_one_smul]; exact congrArg (fun v => _ • -v) hs⟩
    · exact ⟨true, by
        rw [hvec_r, ha, hneg_app, hexp_eq]; simp only [limInwardState, Bool.false_eq_true, ↓reduceIte, one_smul]
        rw [show sl2MatApp reversalFrame (S.Y_dir (limX w 0)) = -S.E_dir (limitingRightRev (limX w 0)) from hs, neg_neg]⟩
  · simp only [↓reduceIte] at halign
    have hvec_l : limInwardVec true w u =
        (Real.exp (-u) * sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0))) •
          sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) := by
      unfold limInwardVec; dsimp only [limInwardFrameInv]; simp only [↓reduceIte]
      rw [← actionFrame_inv_eq hs0]; conv_lhs => rw [hde]
      rw [smul_smul]
    rcases halign with ha | ha
    · exact ⟨true, by rw [hvec_l, ha, hexp_eq]; simp only [limInwardState, ↓reduceIte, one_smul]⟩
    · exact ⟨false, by rw [hvec_l, ha, hexp_eq]; simp only [limInwardState, Bool.false_eq_true, ↓reduceIte, neg_one_smul]⟩

/-- Exact equivariance of left-inward crossing under `shiftKLimZ (-n)` and `-r` level shift. -/
lemma limInwardCrossing_shift_left_neg {D_plus D_minus C₁ C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    (hχ : 0 < (limSys D_plus D_minus hC).chi (limX w 0))
    (halign : sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = (limSys D_plus D_minus hC).E_dir (limX w 0) ∨
      sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -(limSys D_plus D_minus hC).E_dir (limX w 0))
    (u r : ℝ) (n : ℕ) :
    (limInwardCrossing hDp hDm hC true (shiftKLimZ (-(n : ℤ)) w) (u - r - limH D_plus D_minus C₁ w (-(n : ℤ)))).encode =
      (((limInwardCrossing hDp hDm hC true w u).heightShift (-r)).shiftDate (-(n : ℤ))).encode := by
  let S := limSys D_plus D_minus hC
  have hs0 : (limX w 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hw.1).1
  obtain ⟨_, sgn, hvec⟩ := limInwardVec_align_eq hC true hw (fun h => Bool.noConfusion h) hχ halign u
  let c : ℝ := Real.exp (-(u - Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0))))) *
    (if sgn then (1 : ℝ) else -1)
  have hc_ne : c ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (by cases sgn <;> norm_num)
  have hvec_c : limInwardVec true w u = c • S.E_dir (limX w 0) := by rw [hvec, smul_smul]; rfl
  have hd0 : (limLabel hDp hDm true (limX w 0)).multiplier * det2 (limInwardVec true w u) (S.Y_dir (limX w 0)) ≠ 0 := by
    rw [hvec_c, det2_smul_left]; exact mul_ne_zero (limMult_ne_zero true _) (mul_ne_zero hc_ne (S.pos_chi_splitting hw.1 hχ).1)
  have hhs : limInwardCrossing hDp hDm hC true w (u - r) = (limInwardCrossing hDp hDm hC true w u).heightShift (-r) := by
    unfold limInwardCrossing; dsimp only [limInwardState]
    rw [show limInwardVec true w (u - r) = Real.exp (-(-r)) • limInwardVec true w u by
      unfold limInwardVec; rw [smul_smul, ← Real.exp_add]; congr 2; ring]
    exact mkLimitingCrossing_heightShift hDp hDm hC true (limX w 0) _ (-r) hd0
  rw [← hhs]
  have hvec_ur : limInwardVec true w (u - r) = (Real.exp r * c) • S.E_dir (limX w 0) := by
    rw [show limInwardVec true w (u - r) = Real.exp r • limInwardVec true w u by
      unfold limInwardVec; rw [smul_smul, ← Real.exp_add]; congr 2; ring, hvec_c, smul_smul]
  have hw_sh : limX (shiftKLimZ (-(n : ℤ)) w) 0 = (limitingInvMap D_plus D_minus)^[n] (limX w 0) := by
    rw [limX_shiftKLimZ, zero_add]; cases n with | zero => rfl | succ m => exact hw.2.1 (-((m + 1 : ℕ) : ℤ))
  have hfst_sh : (limX (shiftKLimZ (-(n : ℤ)) w) 0).1 = (limX w 0).1 := by
    rw [hw_sh]; clear hw_sh; induction n with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', limitingInvMap_fst, ih]
  have hE_sh : limInwardVec true (shiftKLimZ (-(n : ℤ)) w) (u - r - limH D_plus D_minus C₁ w (-(n : ℤ))) =
      sl2MatApp (cocycleFwd (limitingInvMap D_plus D_minus) S.M_bwd (limX w 0) n) (limInwardVec true w (u - r)) := by
    unfold limInwardVec
    rw [hfst_sh, limE_shiftKLimZ, zero_add]; dsimp only [limInwardFrameInv]; simp only [↓reduceIte]
    rw [← actionFrame_inv_eq hs0, sl2MatApp_smul, limE_transport_neg hC hw n, smul_smul, ← Real.exp_add]
    congr 2; ring
  unfold limInwardCrossing; dsimp only [limInwardState]
  rw [hw_sh, hE_sh]
  exact mkLimitingCrossing_shiftDate_neg hDp hDm hC true hw.1 hχ (mul_ne_zero (Real.exp_ne_zero r) hc_ne) hvec_ur n

/-- Exact equivariance of right-inward crossing under `shiftKLimZ n` and `-r` level shift. -/
lemma limInwardCrossing_shift_right_pos {D_plus D_minus C₁ C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    (hrev : limitingRightRev (limX w 0) ∈ (limSys D_plus D_minus hC).oseledetsSet)
    (hχ : 0 < (limSys D_plus D_minus hC).chi (limX w 0))
    (halign : sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = (limSys D_plus D_minus hC).Y_dir (limX w 0) ∨
      sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -(limSys D_plus D_minus hC).Y_dir (limX w 0))
    (u r : ℝ) (n : ℕ) :
    (limInwardCrossing hDp hDm hC false (shiftKLimZ (n : ℤ) w) (u - r - limH D_plus D_minus C₁ w (n : ℤ))).encode =
      (((limInwardCrossing hDp hDm hC false w u).heightShift (-r)).shiftDate (-(n : ℤ))).encode := by
  let S := limSys D_plus D_minus hC
  have hs0 : (limX w 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hw.1).1
  have hχ_rev : 0 < S.chi (limitingRightRev (limX w 0)) := by
    rw [(limSys_rightRev_splitting hC hw.1 hrev).1]; exact hχ
  obtain ⟨_, sgn, hvec⟩ := limInwardVec_align_eq hC false hw (fun _ => hrev) hχ halign u
  let c : ℝ := Real.exp (-(u - Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0))))) *
    (if sgn then (1 : ℝ) else -1)
  have hc_ne : c ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (by cases sgn <;> norm_num)
  have hvec_c : limInwardVec false w u = c • S.E_dir (limitingRightRev (limX w 0)) := by rw [hvec, smul_smul]; rfl
  have hd0 : (limLabel hDp hDm false (limitingRightRev (limX w 0))).multiplier *
      det2 (limInwardVec false w u) (S.Y_dir (limitingRightRev (limX w 0))) ≠ 0 := by
    rw [hvec_c, det2_smul_left]
    exact mul_ne_zero (limMult_ne_zero false _) (mul_ne_zero hc_ne (S.pos_chi_splitting hrev hχ_rev).1)
  have hhs : limInwardCrossing hDp hDm hC false w (u - r) = (limInwardCrossing hDp hDm hC false w u).heightShift (-r) := by
    unfold limInwardCrossing; dsimp only [limInwardState]
    rw [show limInwardVec false w (u - r) = Real.exp (-(-r)) • limInwardVec false w u by
      unfold limInwardVec; rw [smul_smul, ← Real.exp_add]; congr 2; ring]
    exact mkLimitingCrossing_heightShift hDp hDm hC false (limitingRightRev (limX w 0)) _ (-r) hd0
  rw [← hhs]
  have hvec_ur : limInwardVec false w (u - r) = (Real.exp r * c) • S.E_dir (limitingRightRev (limX w 0)) := by
    rw [show limInwardVec false w (u - r) = Real.exp r • limInwardVec false w u by
      unfold limInwardVec; rw [smul_smul, ← Real.exp_add]; congr 2; ring, hvec_c, smul_smul]
  have hfst_fwd : ∀ m : ℕ, ((limitingMap D_plus D_minus)^[m] (limX w 0)).1 = (limX w 0).1 := fun m => by
    induction m with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', limitingMap_fst, ih]
  have hw_sh : limitingRightRev (limX (shiftKLimZ (n : ℤ) w) 0) =
      (limitingInvMap D_plus D_minus)^[n] (limitingRightRev (limX w 0)) := by
    rw [limX_shiftKLimZ, zero_add, hw.2.1 (n : ℤ)]
    change limitingRightRev ((limitingMap D_plus D_minus)^[n] (limX w 0)) = _
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      have hfk : ((limitingMap D_plus D_minus)^[k] (limX w 0)).1 ≠ 0 := by rw [hfst_fwd k]; exact hs0
      have h1 := limitingRightRev_limitingInvMap D_plus D_minus (x := limitingRightRev ((limitingMap D_plus D_minus)^[k] (limX w 0)))
        (by simpa [limitingRightRev] using hfk)
      rw [limitingRightRev_involutive] at h1
      have h2 := congrArg (limitingRightRev) h1
      rw [limitingRightRev_involutive] at h2
      exact h2.symm
  have hfst_sh : (limX (shiftKLimZ (n : ℤ) w) 0).1 = (limX w 0).1 := by
    rw [limX_shiftKLimZ, zero_add, hw.2.1 (n : ℤ)]; exact hfst_fwd n
  have hbwd_conj : cocycleFwd (limitingInvMap D_plus D_minus) S.M_bwd (limitingRightRev (limX w 0)) n =
      reversalFrame * cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) (limX w 0) n *
        reversalFrame := by
    have h1 := cocycleFwd_limitingRightRev hC (S.oseledetsSet_subset_G₀ hrev) n
    rw [limitingRightRev_involutive] at h1
    calc cocycleFwd (limitingInvMap D_plus D_minus) S.M_bwd (limitingRightRev (limX w 0)) n
        = (reversalFrame * reversalFrame) *
            cocycleFwd (limitingInvMap D_plus D_minus) S.M_bwd (limitingRightRev (limX w 0)) n *
            (reversalFrame * reversalFrame) := by rw [reversalFrame_mul_self, Matrix.one_mul, Matrix.mul_one]
      _ = reversalFrame * (reversalFrame * cocycleFwd (limitingInvMap D_plus D_minus) S.M_bwd
            (limitingRightRev (limX w 0)) n * reversalFrame) * reversalFrame := by simp only [Matrix.mul_assoc]
      _ = reversalFrame * cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) (limX w 0) n *
            reversalFrame := by rw [← h1]
  have hE_sh : limInwardVec false (shiftKLimZ (n : ℤ) w) (u - r - limH D_plus D_minus C₁ w (n : ℤ)) =
      sl2MatApp (cocycleFwd (limitingInvMap D_plus D_minus) S.M_bwd (limitingRightRev (limX w 0)) n)
        (limInwardVec false w (u - r)) := by
    unfold limInwardVec
    rw [hfst_sh, limE_shiftKLimZ, zero_add]; dsimp only [limInwardFrameInv]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← actionFrame_inv_eq hs0, hbwd_conj, sl2MatApp_smul, Matrix.mul_assoc, sl2MatApp_mul, sl2MatApp_mul,
      sl2MatApp_mul, sl2MatApp_mul, ← sl2MatApp_mul reversalFrame reversalFrame, reversalFrame_mul_self, sl2MatApp_one,
      limE_transport_nat hC hw n, sl2MatApp_smul, smul_smul, ← Real.exp_add]; congr 2; ring
  unfold limInwardCrossing; dsimp only [limInwardState]
  rw [hw_sh, hE_sh]
  exact mkLimitingCrossing_shiftDate_neg hDp hDm hC false hrev hχ_rev (mul_ne_zero (Real.exp_ne_zero r) hc_ne) hvec_ur n

end SmallParameterStandardMap.TwoPeak.R18
