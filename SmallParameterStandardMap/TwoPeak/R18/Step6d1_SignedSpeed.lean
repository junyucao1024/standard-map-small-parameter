module

public import SmallParameterStandardMap.TwoPeak.R18.Step6c1_LimitingSpace

@[expose] public section

/-!
# `R18` Step 6d1: Pointwise Oseledets Rate Dichotomy & Two-Sided Signed Speed `limSignedSpeed` (`R18` L77–89)

Defines the shift-invariant good physical-chain set `GoodLim`, proves the unconditional forward
and backward Oseledets height-rate dichotomy on `GoodLim`, eliminates mixed-component vectors
(`L.μ_K BadMix = 0`) by forward/backward stationarity cancellation, and constructs the explicit
measurable shift-invariant signed speed `limSignedSpeed` on `CleanLim = GoodLim \ BadMix`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Shift-Invariant Good Physical-Chain Set `GoodLim` -/

noncomputable def GoodLim (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) : Set KLimPath :=
  let S := limSys D_plus D_minus hC
  { w | limX w 0 ∈ S.oseledetsSet ∧
    (∀ t : ℤ, limX w t = S.orb (limX w 0) t) ∧
    (∀ t : ℤ, sl2NormSq2 (limE w t) = 1) ∧
    (∀ t : ℤ, sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t)) (limE w t) =
      Real.exp (limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t) •
        limE w (t + 1)) }

private lemma measurableSet_eq_limitingState {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → LimitingState} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet { ω | f ω = g ω } := by
  have : SecondCountableTopology KFast := inferInstance
  have : BorelSpace KFast := inferInstance
  have heq : { ω | f ω = g ω } = { ω | dist (sqFast (f ω)) (sqFast (g ω)) = 0 } := by
    ext ω; simp only [mem_ofPred_eq, dist_eq_zero]
    exact ⟨fun h => by rw [h], fun h => by
      have := congrArg unsqFast h; rwa [unsqFast_sqFast, unsqFast_sqFast] at this⟩
  rw [heq]
  exact measurableSet_eq_fun
    (continuous_dist.measurable.comp
      ((continuous_sqFast.measurable.comp hf).prodMk (continuous_sqFast.measurable.comp hg)))
    measurable_const

lemma measurableSet_GoodLim (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) :
    MeasurableSet (GoodLim D_plus D_minus C₁ hC) := by
  let S := limSys D_plus D_minus hC
  have hm1 : MeasurableSet { w : KLimPath | limX w 0 ∈ S.oseledetsSet } :=
    S.measurableSet_oseledetsSet.preimage (measurable_limX 0)
  have hm2 : MeasurableSet { w : KLimPath | ∀ t : ℤ, limX w t = S.orb (limX w 0) t } := by
    rw [show { w : KLimPath | ∀ t : ℤ, limX w t = S.orb (limX w 0) t } =
      ⋂ t : ℤ, { w | limX w t = S.orb (limX w 0) t } by ext; simp]
    exact MeasurableSet.iInter fun t =>
      measurableSet_eq_limitingState (measurable_limX t) ((S.measurable_orb t).comp (measurable_limX 0))
  have hm3 : MeasurableSet { w : KLimPath | ∀ t : ℤ, sl2NormSq2 (limE w t) = 1 } := by
    rw [show { w : KLimPath | ∀ t : ℤ, sl2NormSq2 (limE w t) = 1 } =
      ⋂ t : ℤ, { w | sl2NormSq2 (limE w t) = 1 } by ext; simp]
    exact MeasurableSet.iInter fun t => measurableSet_eq_fun
      ((by unfold sl2NormSq2; fun_prop : Continuous sl2NormSq2).measurable.comp (measurable_limE t))
      measurable_const
  have hm4 : MeasurableSet { w : KLimPath |
      ∀ t : ℤ, sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t)) (limE w t) =
        Real.exp (limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t) •
          limE w (t + 1) } := by
    rw [show { w : KLimPath |
        ∀ t : ℤ, sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t)) (limE w t) =
          Real.exp (limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t) •
            limE w (t + 1) } =
      ⋂ t : ℤ, { w | sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t)) (limE w t) =
        Real.exp (limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t) •
          limE w (t + 1) } by ext; simp]
    refine MeasurableSet.iInter fun t => ?_
    have hM := (measurable_limitingPhysDeriv D_plus D_minus).comp (measurable_limX t)
    rw [measurable_matrix_iff] at hM
    have he := measurable_limE t
    have he1 := measurable_limE (t + 1)
    have hlhs : Measurable fun w : KLimPath =>
        sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t)) (limE w t) :=
      (((hM 0 0).mul he.fst).add ((hM 0 1).mul he.snd)).prodMk
        (((hM 1 0).mul he.fst).add ((hM 1 1).mul he.snd))
    have hexp : Measurable fun w : KLimPath =>
        Real.exp (limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t) :=
      Real.measurable_exp.comp
        ((measurable_limH D_plus D_minus C₁ (t + 1)).sub (measurable_limH D_plus D_minus C₁ t))
    exact measurableSet_eq_fun hlhs ((hexp.mul he1.fst).prodMk (hexp.mul he1.snd))
  exact hm1.inter (hm2.inter (hm3.inter hm4))

private lemma orb_shift_one {X : Type*} [MeasurableSpace X] (S : InvertibleSL2System X)
    {x₀ : X} (hx₀ : x₀ ∈ S.G₀) (t : ℤ) :
    S.orb (S.orb x₀ 1) t = S.orb x₀ (t + 1) := by
  have hx1 : S.orb x₀ 1 ∈ S.G₀ := S.orb_mem_G₀ hx₀ 1
  induction t using Int.induction_on with
  | zero => simp [InvertibleSL2System.orb]
  | succ k ih =>
    rw [S.orb_add_one hx1 (k : ℤ), ih, S.orb_add_one hx₀ ((k : ℤ) + 1)]
  | pred k ih =>
    have h1 := S.orb_add_one hx1 (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h1
    have h2 := S.orb_add_one hx₀ (-(k : ℤ))
    rw [show (-(k : ℤ) - 1 : ℤ) + 1 = -(k : ℤ) by omega]
    have h3 : S.T (S.orb (S.orb x₀ 1) (-(k : ℤ) - 1)) = S.T (S.orb x₀ (-(k : ℤ))) := by
      rw [← h1, ih, h2]
    have h4 := congrArg S.T_inv h3
    rwa [S.left_inv _ (S.orb_mem_G₀ hx1 _), S.left_inv _ (S.orb_mem_G₀ hx₀ _)] at h4

lemma preimage_shiftKLim_GoodLim (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) :
    shiftKLim ⁻¹' GoodLim D_plus D_minus C₁ hC = GoodLim D_plus D_minus C₁ hC := by
  let S := limSys D_plus D_minus hC
  ext w; simp only [mem_preimage]; constructor
  · rintro ⟨hos1, horb1, hunit1, hstep1⟩
    have hx1_0 : limX w 1 ∈ S.G₀ := S.oseledetsSet_subset_G₀ hos1
    have hx0_eq : limX w 0 = S.orb (limX w 1) (-1) := by
      simpa [shiftKLim, limX] using horb1 (-1)
    have hos0 : limX w 0 ∈ S.oseledetsSet := by
      rw [hx0_eq]; exact S.orb_mem_oseledetsSet hos1 (-1)
    have hx1_orb0 : S.orb (limX w 0) 1 = limX w 1 := by
      rw [hx0_eq]; exact (S.orb_add_one hx1_0 (-1)).symm
    have horb0 : ∀ t : ℤ, limX w t = S.orb (limX w 0) t := fun t => by
      have ht := horb1 (t - 1)
      change limX w ((t - 1) + 1) = S.orb (limX w 1) (t - 1) at ht
      rw [sub_add_cancel, ← hx1_orb0, orb_shift_one S (S.oseledetsSet_subset_G₀ hos0) (t - 1),
        sub_add_cancel] at ht
      exact ht
    have hunit0 : ∀ t : ℤ, sl2NormSq2 (limE w t) = 1 := fun t => by
      simpa [shiftKLim, limE, sub_add_cancel] using hunit1 (t - 1)
    have hstep0 : ∀ t : ℤ, sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t)) (limE w t) =
        Real.exp (limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t) •
          limE w (t + 1) := fun t => by
      have hs := hstep1 (t - 1)
      rw [limH_step] at hs; rw [limH_step]
      simpa only [shiftKLim, limX, limE, limStepLog, sub_add_cancel] using hs
    exact ⟨hos0, horb0, hunit0, hstep0⟩
  · rintro ⟨hos0, horb0, hunit0, hstep0⟩
    have hx0G : limX w 0 ∈ S.G₀ := S.oseledetsSet_subset_G₀ hos0
    have hos1 : limX (shiftKLim w) 0 ∈ S.oseledetsSet := by
      change limX w 1 ∈ _; rw [horb0 1]; exact S.orb_mem_oseledetsSet hos0 1
    have horb1 : ∀ t : ℤ, limX (shiftKLim w) t = S.orb (limX (shiftKLim w) 0) t := fun t => by
      change limX w (t + 1) = S.orb (limX w 1) t
      rw [horb0 1, orb_shift_one S hx0G t, horb0 (t + 1)]
    refine ⟨hos1, horb1, fun t => hunit0 (t + 1), fun t => ?_⟩
    have hs := hstep0 (t + 1)
    rw [limH_step] at hs ⊢
    exact hs

/-! ## 2. Unconditional Oseledets Rate Dichotomy on `GoodLim` -/

noncomputable def limSignedSpeed (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) (w : KLimPath) : ℝ :=
  let S := limSys D_plus D_minus hC
  let x₀ := limX w 0
  let u₀ := sl2UnitStep (actionFrame x₀.1)⁻¹ (limE w 0)
  if sl2Det2 u₀ (S.Y_dir x₀) = 0 then -S.chi x₀ else S.chi x₀

lemma abs_limSignedSpeed_eq_chi (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) (w : KLimPath) :
    |limSignedSpeed D_plus D_minus hC w| = (limSys D_plus D_minus hC).chi (limX w 0) := by
  dsimp only [limSignedSpeed]; split_ifs
  · rw [abs_neg, abs_of_nonneg ((limSys D_plus D_minus hC).chi_nonneg _)]
  · exact abs_of_nonneg ((limSys D_plus D_minus hC).chi_nonneg _)

private lemma measurable_actionFrame_inv_limX0 :
    Measurable fun w : KLimPath => (actionFrame (limX w 0).1)⁻¹ := by
  have hs0 : MeasurableSet { w : KLimPath | (limX w 0).1 = 0 } :=
    (measurable_fst.comp (measurable_limX 0)) (MeasurableSingletonClass.measurableSet_singleton 0)
  have heq : (fun w : KLimPath => (actionFrame (limX w 0).1)⁻¹) = fun w =>
      if (limX w 0).1 = 0 then (actionFrame 0)⁻¹
      else !![2 * Real.pi, 0; 2 * Real.pi, -(2 * Real.pi) / (limX w 0).1] := by
    funext w; by_cases h : (limX w 0).1 = 0 <;> simp [h, actionFrame_inv_eq]
  rw [heq]; refine Measurable.ite hs0 measurable_const ?_
  rw [measurable_matrix_iff]; intro a b
  fin_cases a <;> fin_cases b <;> dsimp
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const.div (measurable_fst.comp (measurable_limX 0))

lemma measurable_limSignedSpeed (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) :
    Measurable (limSignedSpeed D_plus D_minus hC) := by
  let S := limSys D_plus D_minus hC
  have hu : Measurable fun w : KLimPath => sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) :=
    measurable_sl2UnitStep_comp measurable_actionFrame_inv_limX0 (measurable_limE 0)
  have hY : Measurable fun w : KLimPath => S.Y_dir (limX w 0) :=
    S.measurable_Y_dir.comp (measurable_limX 0)
  have hdet : Measurable fun w : KLimPath =>
      sl2Det2 (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0)) (S.Y_dir (limX w 0)) :=
    (hu.fst.mul hY.snd).sub (hu.snd.mul hY.fst)
  have hchi : Measurable fun w : KLimPath => S.chi (limX w 0) :=
    S.measurable_chi.comp (measurable_limX 0)
  exact Measurable.ite (measurableSet_eq_fun hdet measurable_const) hchi.neg hchi

noncomputable def BadMix (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) : Set KLimPath :=
  let S := limSys D_plus D_minus hC
  { w ∈ GoodLim D_plus D_minus C₁ hC |
    0 < S.chi (limX w 0) ∧
    sl2Det2 (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0)) (S.Y_dir (limX w 0)) ≠ 0 ∧
    sl2Det2 (S.E_dir (limX w 0)) (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0)) ≠ 0 }

lemma measurableSet_BadMix (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) :
    MeasurableSet (BadMix D_plus D_minus C₁ hC) := by
  let S := limSys D_plus D_minus hC
  have hu : Measurable fun w : KLimPath => sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) :=
    measurable_sl2UnitStep_comp measurable_actionFrame_inv_limX0 (measurable_limE 0)
  have hY : Measurable fun w : KLimPath => S.Y_dir (limX w 0) :=
    S.measurable_Y_dir.comp (measurable_limX 0)
  have hE : Measurable fun w : KLimPath => S.E_dir (limX w 0) :=
    S.measurable_E_dir.comp (measurable_limX 0)
  have hdY : MeasurableSet { w : KLimPath |
      sl2Det2 (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0)) (S.Y_dir (limX w 0)) ≠ 0 } :=
    (measurableSet_eq_fun ((hu.fst.mul hY.snd).sub (hu.snd.mul hY.fst)) measurable_const).compl
  have hdE : MeasurableSet { w : KLimPath |
      sl2Det2 (S.E_dir (limX w 0)) (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0)) ≠ 0 } :=
    (measurableSet_eq_fun ((hE.fst.mul hu.snd).sub (hE.snd.mul hu.fst)) measurable_const).compl
  exact (measurableSet_GoodLim D_plus D_minus C₁ hC).inter
    ((measurableSet_lt measurable_const (S.measurable_chi.comp (measurable_limX 0))).inter
      (hdY.inter hdE))

private lemma tendsto_log_conj {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hAdet : ∀ n, (A n).det ^ 2 = 1)
    {v u : ℝ × ℝ} {c_pos r : ℝ} (hu : sl2NormSq2 u = 1) (hc : 0 < c_pos)
    (hw : sl2MatApp B⁻¹ v = c_pos • u)
    (hlim : Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (A n) u)) / (n : ℝ))
      atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v)) / (n : ℝ))
      atTop (𝓝 r) := by
  have hB_pos : 0 < sl2OpNorm B := sl2OpNorm_pos_of_det_ne_zero hB
  have hBi_pos : 0 < sl2OpNorm B⁻¹ := sl2OpNorm_pos_of_det_ne_zero fun h0 => by
    have h1 := congrArg Matrix.det (sl2Mat_mul_inv hB).1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact zero_ne_one h1
  let K : ℝ := max |Real.log (c_pos * sl2OpNorm B)| |Real.log (c_pos * (sl2OpNorm B⁻¹)⁻¹)|
  have hd0 : Tendsto (fun n : ℕ =>
      Real.log (sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v)) / (n : ℝ) -
        Real.log (sl2Norm2 (sl2MatApp (A n) u)) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => K / (n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hAu_pos : 0 < sl2Norm2 (sl2MatApp (A n) u) := lt_of_lt_of_le
      (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hAdet n))))
      (sl2Norm2_matApp_ge_inv_of_unit (hAdet n) hu)
    have happ : sl2MatApp (B * A n * B⁻¹) v = c_pos • sl2MatApp B (sl2MatApp (A n) u) := by
      rw [Matrix.mul_assoc, sl2MatApp_mul, sl2MatApp_mul, hw, sl2MatApp_smul, sl2MatApp_smul]
    have hup : sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v) ≤
        (c_pos * sl2OpNorm B) * sl2Norm2 (sl2MatApp (A n) u) := by
      rw [happ, sl2Norm2_smul, abs_of_pos hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sl2Norm2_matApp_le B _) hc.le
    have hlo : (c_pos * (sl2OpNorm B⁻¹)⁻¹) * sl2Norm2 (sl2MatApp (A n) u) ≤
        sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v) := by
      rw [happ, sl2Norm2_smul, abs_of_pos hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hBi_pos).mpr ?_) hc.le
      have hinv := sl2Norm2_matApp_le B⁻¹ (sl2MatApp B (sl2MatApp (A n) u))
      rwa [← sl2MatApp_mul, (sl2Mat_mul_inv hB).2, sl2MatApp_one] at hinv
    have hlu := Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hup
    have hll := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) hAu_pos.ne'] at hlu hll
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hnpos]
    refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hnpos.le
    have hK1 := abs_le.mp (le_max_left |Real.log (c_pos * sl2OpNorm B)|
      |Real.log (c_pos * (sl2OpNorm B⁻¹)⁻¹)|)
    have hK2 := abs_le.mp (le_max_right |Real.log (c_pos * sl2OpNorm B)|
      |Real.log (c_pos * (sl2OpNorm B⁻¹)⁻¹)|)
    constructor <;> linarith
  simpa only [add_zero] using (hlim.add hd0).congr fun n => by ring

private lemma sl2Norm2_add_le (u v : ℝ × ℝ) : sl2Norm2 (u + v) ≤ sl2Norm2 u + sl2Norm2 v := by
  rw [← Real.sqrt_sq (add_nonneg (sl2Norm2_nonneg u) (sl2Norm2_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  have hcs : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (sl2Norm2 u * sl2Norm2 v) ^ 2 := by
    rw [mul_pow, sl2Norm2_sq, sl2Norm2_sq]
    dsimp only [sl2NormSq2]; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  have hinner : u.1 * v.1 + u.2 * v.2 ≤ sl2Norm2 u * sl2Norm2 v := by
    nlinarith [mul_nonneg (sl2Norm2_nonneg u) (sl2Norm2_nonneg v)]
  have hsq_u := sl2Norm2_sq u; have hsq_v := sl2Norm2_sq v
  dsimp only [sl2NormSq2, Prod.fst_add, Prod.snd_add] at hsq_u hsq_v ⊢; nlinarith

private lemma dominant_rate {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {e₁ e₂ : ℝ × ℝ} {χ α β : ℝ} (hχ : 0 < χ) (hα : α ≠ 0)
    (hr₁ : Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (A n) e₁)) / (n : ℝ)) atTop (𝓝 χ))
    (hr₂ : Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (A n) e₂)) / (n : ℝ))
      atTop (𝓝 (-χ))) :
    Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (A n) (α • e₁ + β • e₂))) / (n : ℝ))
      atTop (𝓝 χ) := by
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hgrow : ∀ᶠ n : ℕ in atTop, 2 * (|β| + 1) / |α| < sl2Norm2 (sl2MatApp (A n) e₁) := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hr₁.eventually (lt_mem_nhds (half_lt_self hχ)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((max 0 (Real.log (2 * (|β| + 1) / |α|)) + 1) / (χ / 2))
    filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
    have h1 := (lt_div_iff₀ hnpos).mp (hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)))
    have h2 := (div_lt_iff₀ (half_pos hχ)).mp (lt_of_lt_of_le hN₂
      (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_left _ _).trans hn))))
    have hlog_gt : Real.log (2 * (|β| + 1) / |α|) < Real.log (sl2Norm2 (sl2MatApp (A n) e₁)) := by
      nlinarith [le_max_right (0 : ℝ) (Real.log (2 * (|β| + 1) / |α|))]
    have hne0 : sl2Norm2 (sl2MatApp (A n) e₁) ≠ 0 := fun h0 => by
      rw [h0, Real.log_zero] at h1; nlinarith
    exact (Real.log_lt_log_iff (by positivity)
      (lt_of_le_of_ne (sl2Norm2_nonneg _) hne0.symm)).mp hlog_gt
  have hdecay : ∀ᶠ n : ℕ in atTop, sl2Norm2 (sl2MatApp (A n) e₂) ≤ 1 := by
    filter_upwards [hr₂.eventually (gt_mem_nhds (neg_lt_zero.mpr hχ)), eventually_ge_atTop 1]
      with n hn hn1
    by_cases h0 : sl2Norm2 (sl2MatApp (A n) e₂) = 0
    · linarith
    · have hp : 0 < sl2Norm2 (sl2MatApp (A n) e₂) :=
        lt_of_le_of_ne (sl2Norm2_nonneg _) (Ne.symm h0)
      have := (div_lt_iff₀ (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)).mp hn
      exact (le_of_lt ((Real.log_lt_iff_lt_exp hp).mp (by linarith))).trans_eq Real.exp_zero
  let K : ℝ := max |Real.log (|α| / 2)| |Real.log (2 * |α|)|
  have hd0 : Tendsto (fun n : ℕ =>
      Real.log (sl2Norm2 (sl2MatApp (A n) (α • e₁ + β • e₂))) / (n : ℝ) -
        Real.log (sl2Norm2 (sl2MatApp (A n) e₁)) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => K / (n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hgrow, hdecay, eventually_ge_atTop 1] with n hgr hde hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn1_pos : 0 < sl2Norm2 (sl2MatApp (A n) e₁) := lt_trans (by positivity) hgr
    have hβ_le : |β| * sl2Norm2 (sl2MatApp (A n) e₂) ≤ (|α| / 2) * sl2Norm2 (sl2MatApp (A n) e₁) := by
      have h1 : |β| * sl2Norm2 (sl2MatApp (A n) e₂) ≤ |β| + 1 := by
        nlinarith [abs_nonneg β, sl2Norm2_nonneg (sl2MatApp (A n) e₂)]
      linarith [(div_lt_iff₀ hα_pos).mp hgr]
    have hlin : sl2MatApp (A n) (α • e₁ + β • e₂) =
        α • sl2MatApp (A n) e₁ + β • sl2MatApp (A n) e₂ := by
      ext <;> dsimp [sl2MatApp] <;> ring
    have hup : sl2Norm2 (sl2MatApp (A n) (α • e₁ + β • e₂)) ≤
        (2 * |α|) * sl2Norm2 (sl2MatApp (A n) e₁) := by
      rw [hlin]
      calc sl2Norm2 (α • sl2MatApp (A n) e₁ + β • sl2MatApp (A n) e₂)
          ≤ sl2Norm2 (α • sl2MatApp (A n) e₁) + sl2Norm2 (β • sl2MatApp (A n) e₂) :=
            sl2Norm2_add_le _ _
        _ ≤ (2 * |α|) * sl2Norm2 (sl2MatApp (A n) e₁) := by
            rw [sl2Norm2_smul, sl2Norm2_smul]; nlinarith
    have hlo : (|α| / 2) * sl2Norm2 (sl2MatApp (A n) e₁) ≤
        sl2Norm2 (sl2MatApp (A n) (α • e₁ + β • e₂)) := by
      have htri := sl2Norm2_add_le (sl2MatApp (A n) (α • e₁ + β • e₂)) (-(β • sl2MatApp (A n) e₂))
      rw [show sl2MatApp (A n) (α • e₁ + β • e₂) + -(β • sl2MatApp (A n) e₂) =
            α • sl2MatApp (A n) e₁ by rw [hlin]; ext <;> simp,
        sl2Norm2_smul, show -(β • sl2MatApp (A n) e₂) = (-β) • sl2MatApp (A n) e₂ by ext <;> simp,
        sl2Norm2_smul, abs_neg] at htri
      linarith
    have hlu := Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hup
    have hll := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) hn1_pos.ne'] at hlu hll
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hnpos]
    refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hnpos.le
    have hK1 := abs_le.mp (le_max_left |Real.log (|α| / 2)| |Real.log (2 * |α|)|)
    have hK2 := abs_le.mp (le_max_right |Real.log (|α| / 2)| |Real.log (2 * |α|)|)
    constructor <;> linarith
  simpa only [add_zero] using (hr₁.add hd0).congr fun n => by ring

/-- Pointwise forward and backward Oseledets height-rate dichotomy on `GoodLim`. -/
theorem goodLim_rates {D_plus D_minus C₁ C : ℝ} (hC : 0 < C)
    {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC) :
    let S := limSys D_plus D_minus hC
    (w ∉ BadMix D_plus D_minus C₁ hC →
      Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (n : ℤ) / (n : ℝ))
        atTop (𝓝 (limSignedSpeed D_plus D_minus hC w)) ∧
      Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (-(n : ℝ)))
        atTop (𝓝 (limSignedSpeed D_plus D_minus hC w))) ∧
    (w ∈ BadMix D_plus D_minus C₁ hC →
      Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (n : ℤ) / (n : ℝ))
        atTop (𝓝 (S.chi (limX w 0))) ∧
      Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (n : ℝ))
        atTop (𝓝 (S.chi (limX w 0)))) := by
  classical
  rcases hw with ⟨hos0, horb, hunit, hstep⟩
  let S := limSys D_plus D_minus hC
  let x₀ := limX w 0
  change x₀ ∈ S.oseledetsSet at hos0
  have hxG : x₀ ∈ S.G₀ := S.oseledetsSet_subset_G₀ hos0
  have hs₀ : x₀.1 ≠ 0 := hxG.1
  have hB_det : (actionFrame x₀.1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs₀) (by positivity)
  let w₀ := sl2MatApp (actionFrame x₀.1)⁻¹ (limE w 0)
  let c₀ := sl2Norm2 w₀
  let u₀ := sl2UnitStep (actionFrame x₀.1)⁻¹ (limE w 0)
  have hc₀_pos : 0 < c₀ := by
    by_contra hle; push Not at hle
    have hsq : sl2NormSq2 w₀ = 0 := by rw [← sl2Norm2_sq]; nlinarith [sl2Norm2_nonneg w₀]
    have hw0 : w₀ = (0, 0) := Prod.ext (by dsimp [sl2NormSq2] at hsq; nlinarith [sq_nonneg w₀.2])
      (by dsimp [sl2NormSq2] at hsq; nlinarith [sq_nonneg w₀.1])
    have he0 : limE w 0 = (0, 0) := by
      calc limE w 0 = sl2MatApp (actionFrame x₀.1 * (actionFrame x₀.1)⁻¹) (limE w 0) := by
            rw [(sl2Mat_mul_inv hB_det).1, sl2MatApp_one]
        _ = sl2MatApp (actionFrame x₀.1) w₀ := sl2MatApp_mul _ _ _
        _ = (0, 0) := by rw [hw0]; simp [sl2MatApp]
    have h1 := hunit 0; rw [he0] at h1; simp [sl2NormSq2] at h1
  have hu₀_unit : sl2NormSq2 u₀ = 1 := by
    have hn : sl2Norm2 u₀ = 1 := by
      dsimp only [u₀, sl2UnitStep]
      rw [sl2Norm2_smul, abs_of_pos (inv_pos.mpr hc₀_pos), inv_mul_cancel₀ hc₀_pos.ne']
    rw [← sl2Norm2_sq, hn, one_pow]
  have hw₀_eq : sl2MatApp (actionFrame x₀.1)⁻¹ (limE w 0) = c₀ • u₀ := by
    dsimp only [u₀, sl2UnitStep, c₀, w₀]; rw [smul_smul, mul_inv_cancel₀ hc₀_pos.ne', one_smul]
  have hAdet_f : ∀ n, (cocycleFwd S.T S.M x₀ n).det ^ 2 = 1 :=
    det_sq_cocycleFwd S.T
      (fun y => show (limitingAngleDeriv D_plus D_minus y).det ^ 2 = 1 by
        rw [limitingAngleDeriv_det_one, one_pow]) x₀
  have hAdet_b : ∀ n, (cocycleFwd S.T_inv S.M_bwd x₀ n).det ^ 2 = 1 :=
    det_sq_cocycleFwd S.T_inv S.det_sq_M_bwd x₀
  have hH_fwd : ∀ n : ℕ, limH D_plus D_minus C₁ w (n : ℤ) = Real.log (sl2Norm2 (sl2MatApp
      (actionFrame x₀.1 * cocycleFwd S.T S.M x₀ n * (actionFrame x₀.1)⁻¹) (limE w 0))) := fun n => by
    have hcoc : sl2MatApp (cocycleFwd S.T (limitingPhysDeriv D_plus D_minus) x₀ n) (limE w 0) =
        Real.exp (limH D_plus D_minus C₁ w (n : ℤ)) • limE w (n : ℤ) := by
      induction n with
      | zero => simp [cocycleFwd, sl2MatApp_one, limH_zero]
      | succ n ih =>
        simp only [cocycleFwd, sl2MatApp_mul]
        rw [ih, sl2MatApp_smul, show S.T^[n] x₀ = limX w (n : ℤ) from (horb (n : ℤ)).symm,
          hstep (n : ℤ), smul_smul, ← Real.exp_add]
        congr 2; push_cast; ring
    have hc_eq : cocycleFwd S.T (limitingPhysDeriv D_plus D_minus) x₀ n =
        actionFrame x₀.1 * cocycleFwd S.T S.M x₀ n * (actionFrame x₀.1)⁻¹ :=
      cocycleFwd_limitingPhysDeriv D_plus D_minus hs₀ n
    rw [← hc_eq, hcoc, sl2Norm2_smul,
      abs_of_pos (Real.exp_pos _), show sl2Norm2 (limE w (n : ℤ)) = 1 by simp [sl2Norm2, hunit],
      mul_one, Real.log_exp]
  have hfst_bwd : ∀ m : ℕ, (S.T_inv^[m] x₀).1 = x₀.1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']; dsimp only [S, limSys, limitingInvMap]
      split_ifs <;> exact ih
  have hH_bwd : ∀ n : ℕ, limH D_plus D_minus C₁ w (-(n : ℤ)) = Real.log (sl2Norm2 (sl2MatApp
      (actionFrame x₀.1 * cocycleFwd S.T_inv S.M_bwd x₀ n * (actionFrame x₀.1)⁻¹)
      (limE w 0))) := fun n => by
    have hcoc : sl2MatApp (actionFrame x₀.1 * cocycleFwd S.T_inv S.M_bwd x₀ n *
        (actionFrame x₀.1)⁻¹) (limE w 0) =
        Real.exp (limH D_plus D_minus C₁ w (-(n : ℤ))) • limE w (-(n : ℤ)) := by
      induction n with
      | zero =>
        simp only [cocycleFwd, Matrix.mul_one, (sl2Mat_mul_inv hB_det).1, sl2MatApp_one,
          Nat.cast_zero, neg_zero, limH_zero, Real.exp_zero, one_smul]
      | succ n ih =>
        have hmul_bwd : actionFrame x₀.1 * cocycleFwd S.T_inv S.M_bwd x₀ (n + 1) *
            (actionFrame x₀.1)⁻¹ =
            (actionFrame x₀.1 * S.M_bwd (S.T_inv^[n] x₀) * (actionFrame x₀.1)⁻¹) *
              (actionFrame x₀.1 * cocycleFwd S.T_inv S.M_bwd x₀ n * (actionFrame x₀.1)⁻¹) := by
          calc actionFrame x₀.1 * (S.M_bwd (S.T_inv^[n] x₀) * cocycleFwd S.T_inv S.M_bwd x₀ n) *
                  (actionFrame x₀.1)⁻¹
              = actionFrame x₀.1 * S.M_bwd (S.T_inv^[n] x₀) *
                  ((actionFrame x₀.1)⁻¹ * actionFrame x₀.1) *
                  cocycleFwd S.T_inv S.M_bwd x₀ n * (actionFrame x₀.1)⁻¹ := by
                rw [(sl2Mat_mul_inv hB_det).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hmul_bwd, sl2MatApp_mul, ih, sl2MatApp_smul]
        let y := S.orb x₀ (-((n + 1 : ℕ) : ℤ))
        have hy_orb : S.T_inv (S.T_inv^[n] x₀) = y :=
          (Function.iterate_succ_apply' S.T_inv n x₀).symm
        have hyG : y ∈ S.G₀ := S.oseledetsSet_subset_G₀ (S.orb_mem_oseledetsSet hos0 _)
        have hy_s : y.1 = x₀.1 := hfst_bwd (n + 1)
        have hMbwd : actionFrame x₀.1 * S.M_bwd (S.T_inv^[n] x₀) * (actionFrame x₀.1)⁻¹ =
            sl2DetInv (limitingPhysDeriv D_plus D_minus y) := by
          dsimp only [InvertibleSL2System.M_bwd, InvertibleSL2System.M_clean]
          rw [show S.T_inv (S.T_inv^[n] x₀) = y from hy_orb,
            ite_eq_left_iff.mpr fun hnot => absurd hyG hnot]
          change actionFrame x₀.1 * sl2DetInv (limitingAngleDeriv D_plus D_minus y) *
            (actionFrame x₀.1)⁻¹ = sl2DetInv (limitingPhysDeriv D_plus D_minus y)
          have hd1 : (limitingAngleDeriv D_plus D_minus y).det ^ 2 = 1 := by
            rw [limitingAngleDeriv_det_one, one_pow]
          have hdp : (limitingPhysDeriv D_plus D_minus y).det ^ 2 = 1 := by
            rw [limitingPhysDeriv_det_one, one_pow]
          rw [sl2DetInv_eq_inv hd1, sl2DetInv_eq_inv hdp]
          have hmul1 : (actionFrame x₀.1 * (limitingAngleDeriv D_plus D_minus y)⁻¹ *
              (actionFrame x₀.1)⁻¹) * limitingPhysDeriv D_plus D_minus y = 1 := by
            dsimp only [limitingPhysDeriv]
            rw [ite_eq_right_iff.mpr fun h0 => absurd (by rwa [hy_s] at h0) hs₀, hy_s]
            calc (actionFrame x₀.1 * (limitingAngleDeriv D_plus D_minus y)⁻¹ *
                    (actionFrame x₀.1)⁻¹) *
                  (actionFrame x₀.1 * limitingAngleDeriv D_plus D_minus y *
                    (actionFrame x₀.1)⁻¹)
                = actionFrame x₀.1 * (limitingAngleDeriv D_plus D_minus y)⁻¹ *
                    ((actionFrame x₀.1)⁻¹ * actionFrame x₀.1) *
                    limitingAngleDeriv D_plus D_minus y * (actionFrame x₀.1)⁻¹ := by
                  simp only [Matrix.mul_assoc]
              _ = actionFrame x₀.1 * ((limitingAngleDeriv D_plus D_minus y)⁻¹ *
                    limitingAngleDeriv D_plus D_minus y) * (actionFrame x₀.1)⁻¹ := by
                  rw [(sl2Mat_mul_inv hB_det).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = 1 := by
                  rw [(sl2Mat_mul_inv (by rw [limitingAngleDeriv_det_one]; exact one_ne_zero)).2,
                    Matrix.mul_one, (sl2Mat_mul_inv hB_det).1]
          have hp_ne : (limitingPhysDeriv D_plus D_minus y).det ≠ 0 := by
            rw [limitingPhysDeriv_det_one]; exact one_ne_zero
          calc actionFrame x₀.1 * (limitingAngleDeriv D_plus D_minus y)⁻¹ * (actionFrame x₀.1)⁻¹
              = ((actionFrame x₀.1 * (limitingAngleDeriv D_plus D_minus y)⁻¹ *
                  (actionFrame x₀.1)⁻¹) * limitingPhysDeriv D_plus D_minus y) *
                  (limitingPhysDeriv D_plus D_minus y)⁻¹ := by
                simp only [Matrix.mul_assoc, (sl2Mat_mul_inv hp_ne).1, Matrix.mul_one]
            _ = (limitingPhysDeriv D_plus D_minus y)⁻¹ := by rw [hmul1, Matrix.one_mul]
        rw [hMbwd]
        have hst := hstep (-((n + 1 : ℕ) : ℤ))
        rw [horb (-((n + 1 : ℕ) : ℤ)), show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hst
        have hdp : (limitingPhysDeriv D_plus D_minus y).det ^ 2 = 1 := by
          rw [limitingPhysDeriv_det_one, one_pow]
        have hinv_e : sl2MatApp (sl2DetInv (limitingPhysDeriv D_plus D_minus y))
            (limE w (-(n : ℤ))) =
            Real.exp (-(limH D_plus D_minus C₁ w (-(n : ℤ)) -
              limH D_plus D_minus C₁ w (-((n + 1 : ℕ) : ℤ)))) •
              limE w (-((n + 1 : ℕ) : ℤ)) := by
          have h1 := congrArg (sl2MatApp (sl2DetInv (limitingPhysDeriv D_plus D_minus y))) hst
          rw [sl2MatApp_detInv_cancel hdp, sl2MatApp_smul] at h1
          have h2 := congrArg (fun z => Real.exp (-(limH D_plus D_minus C₁ w (-(n : ℤ)) -
            limH D_plus D_minus C₁ w (-((n + 1 : ℕ) : ℤ)))) • z) h1
          rw [smul_smul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul,
            ← Real.exp_neg] at h2
          exact h2.symm
        rw [hinv_e, smul_smul, ← Real.exp_add]
        congr 2; push_cast; ring
    rw [hcoc, sl2Norm2_smul, abs_of_pos (Real.exp_pos _),
      show sl2Norm2 (limE w (-(n : ℤ))) = 1 by simp [sl2Norm2, hunit], mul_one, Real.log_exp]
  rcases eq_or_lt_of_le (S.chi_nonneg x₀) with hχ0 | hχ_pos
  · obtain ⟨h0_f, h0_b⟩ := S.zero_chi_unit_rates hos0 hχ0.symm hu₀_unit
    have hvf : Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (n : ℤ) / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_log_conj hB_det hAdet_f hu₀_unit hc₀_pos hw₀_eq h0_f).congr fun n => by
        rw [← hH_fwd n]
    have hvb : Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_log_conj hB_det hAdet_b hu₀_unit hc₀_pos hw₀_eq h0_b).congr fun n => by
        rw [← hH_bwd n]
    have hvb' : Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (-(n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [neg_zero] using hvb.neg.congr fun n => by rw [div_neg]
    have hv_eq0 : limSignedSpeed D_plus D_minus hC w = 0 := by
      dsimp only [limSignedSpeed]; change (if _ then -S.chi x₀ else S.chi x₀) = 0
      rw [← hχ0, neg_zero]; split_ifs <;> rfl
    exact ⟨fun _ => ⟨by rwa [hv_eq0], by rwa [hv_eq0]⟩,
      fun hbm => absurd hbm.2.1 (by change ¬ (0 < S.chi x₀); rw [← hχ0]; exact lt_irrefl 0)⟩
  · obtain ⟨htrans, _, _, hfY, hfE, hbE, hbY, _⟩ := S.pos_chi_splitting hos0 hχ_pos
    let α : ℝ := sl2Det2 u₀ (S.Y_dir x₀) / sl2Det2 (S.E_dir x₀) (S.Y_dir x₀)
    let β : ℝ := sl2Det2 (S.E_dir x₀) u₀ / sl2Det2 (S.E_dir x₀) (S.Y_dir x₀)
    have hu_dec : u₀ = α • S.E_dir x₀ + β • S.Y_dir x₀ := by
      ext <;> dsimp only [α, β, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [htrans] <;> dsimp only [sl2Det2] <;> ring
    have hneg_norm : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ),
        sl2Norm2 (sl2MatApp A (-v)) = sl2Norm2 (sl2MatApp A v) := fun A v => by
      rw [sl2MatApp_neg]; dsimp [sl2Norm2, sl2NormSq2]; rw [neg_sq, neg_sq]
    constructor
    · intro hnot_bm
      by_cases hdetY : sl2Det2 u₀ (S.Y_dir x₀) = 0
      · have hY_col : sl2Det2 (S.Y_dir x₀) u₀ = 0 := by dsimp [sl2Det2] at hdetY ⊢; linarith
        obtain ⟨heq, habs⟩ := collinear_unit_eq (S.normSq2_Y_dir x₀) hY_col
        rw [show sl2Norm2 u₀ = 1 by simp [sl2Norm2, hu₀_unit]] at habs
        have hu_f : Tendsto (fun n : ℕ =>
            Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x₀ n) u₀)) / (n : ℝ))
            atTop (𝓝 (-S.chi x₀)) := by
          rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
          · rwa [heq, h1, one_smul]
          · rw [heq, h1, neg_one_smul]; exact hfY.congr fun n => by rw [hneg_norm]
        have hu_b : Tendsto (fun n : ℕ =>
            Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x₀ n) u₀)) / (n : ℝ))
            atTop (𝓝 (S.chi x₀)) := by
          rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
          · rwa [heq, h1, one_smul]
          · rw [heq, h1, neg_one_smul]; exact hbY.congr fun n => by rw [hneg_norm]
        have hvf := (tendsto_log_conj hB_det hAdet_f hu₀_unit hc₀_pos hw₀_eq hu_f).congr
          fun n => by rw [← hH_fwd n]
        have hvb : Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (-(n : ℝ)))
            atTop (𝓝 (-S.chi x₀)) :=
          ((tendsto_log_conj hB_det hAdet_b hu₀_unit hc₀_pos hw₀_eq hu_b).congr
            fun n => by rw [← hH_bwd n]).neg.congr fun n => by rw [div_neg]
        have hv_eq : limSignedSpeed D_plus D_minus hC w = -S.chi x₀ := by
          dsimp only [limSignedSpeed]; exact ite_eq_left_iff.mpr fun h => absurd hdetY h
        rw [hv_eq]; exact ⟨hvf, hvb⟩
      · have hdetE : sl2Det2 (S.E_dir x₀) u₀ = 0 := by
          by_contra hneE
          exact hnot_bm ⟨⟨hos0, horb, hunit, hstep⟩, hχ_pos, hdetY, hneE⟩
        have hα_ne : α ≠ 0 := div_ne_zero hdetY htrans
        have hu_f : Tendsto (fun n : ℕ =>
            Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x₀ n) u₀)) / (n : ℝ))
            atTop (𝓝 (S.chi x₀)) := by
          rw [hu_dec]; exact dominant_rate hχ_pos hα_ne hfE hfY
        obtain ⟨heq, habs⟩ := collinear_unit_eq (S.normSq2_E_dir x₀) hdetE
        rw [show sl2Norm2 u₀ = 1 by simp [sl2Norm2, hu₀_unit]] at habs
        have hu_b : Tendsto (fun n : ℕ =>
            Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x₀ n) u₀)) / (n : ℝ))
            atTop (𝓝 (-S.chi x₀)) := by
          rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
          · rwa [heq, h1, one_smul]
          · rw [heq, h1, neg_one_smul]; exact hbE.congr fun n => by rw [hneg_norm]
        have hvf := (tendsto_log_conj hB_det hAdet_f hu₀_unit hc₀_pos hw₀_eq hu_f).congr
          fun n => by rw [← hH_fwd n]
        have hvb : Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (-(n : ℝ)))
            atTop (𝓝 (S.chi x₀)) := by
          simpa only [neg_neg] using
            (((tendsto_log_conj hB_det hAdet_b hu₀_unit hc₀_pos hw₀_eq hu_b).congr
              fun n => by rw [← hH_bwd n]).neg.congr
              (f₂ := fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (-(n : ℝ)))
              fun n => by rw [div_neg])
        have hv_eq : limSignedSpeed D_plus D_minus hC w = S.chi x₀ := by
          dsimp only [limSignedSpeed]; exact ite_eq_right_iff.mpr fun h => absurd h hdetY
        rw [hv_eq]; exact ⟨hvf, hvb⟩
    · rintro ⟨_, _, hdetY, hdetE⟩
      have hu_f : Tendsto (fun n : ℕ =>
          Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x₀ n) u₀)) / (n : ℝ))
          atTop (𝓝 (S.chi x₀)) := by
        rw [hu_dec]; exact dominant_rate hχ_pos (div_ne_zero hdetY htrans) hfE hfY
      have hu_b : Tendsto (fun n : ℕ =>
          Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x₀ n) u₀)) / (n : ℝ))
          atTop (𝓝 (S.chi x₀)) := by
        rw [hu_dec, add_comm]; exact dominant_rate hχ_pos (div_ne_zero hdetE htrans) hbY hbE
      exact ⟨(tendsto_log_conj hB_det hAdet_f hu₀_unit hc₀_pos hw₀_eq hu_f).congr
          fun n => by rw [← hH_fwd n],
        (tendsto_log_conj hB_det hAdet_b hu₀_unit hc₀_pos hw₀_eq hu_b).congr
          fun n => by rw [← hH_bwd n]⟩

end SmallParameterStandardMap.TwoPeak.R18
