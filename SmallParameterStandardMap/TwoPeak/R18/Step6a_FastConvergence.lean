module

public import SmallParameterStandardMap.Excursions.DiskReduction
public import SmallParameterStandardMap.TwoPeak.R18.Step4c_TieAndHeight
public import SmallParameterStandardMap.TwoPeak.R18.Step5c_ScheduleConjugacy

@[expose] public section

/-!
# `R18` Step 6a: Fast-Coordinate Map & `limitingPhysDeriv` Oseledets Classification

Defines `fastLiftOf` and `limitingPhysDeriv`, proves measurability and cocycle conjugacy, and
establishes the two-sided Oseledets speed and direction classification for unit physical chains
over `limitingPhysDeriv` (`|v| = χ`, `v > 0 → u₀ = ± E_dir`, `v < 0 → u₀ = ± Y_dir`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Prelimit Fast-Coordinate Map `fastLiftOf` & `limitingPhysDeriv` -/

/-- Prelimit fast-coordinate lift `z ↦ (s, sheet, q, p) : LimitingState` (`Defs.lean` L577–582). -/
noncomputable def fastLiftOf {d_plus d_minus : ℝ → ℝ} (h_mult : ℝ → ℝ) {b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : Torus) : LimitingState :=
  let s := (F.sec k).action (h_mult k) z
  let i := (F.sec k).sheet z
  let q_real := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
  let p_real := q_real - 2 * Real.pi * F.delay k i ((F.sec k).energy z)
  (s, i, (q_real : RadianCircle), (p_real : RadianCircle))

lemma measurable_fastLiftOf {d_plus d_minus : ℝ → ℝ} (h_mult : ℝ → ℝ) {b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) :
    Measurable (fastLiftOf h_mult F k) := by
  have hm_s : Measurable fun z : Torus => (F.sec k).action (h_mult k) z :=
    measurable_const.mul (F.sec k).measurable_energy
  have hm_i : Measurable (F.sec k).sheet := (F.sec k).measurable_sheet
  have hm_q : Measurable fun z : Torus =>
      2 * Real.pi * (F.phaseLift k z + if (F.sec k).action (h_mult k) z < 0 then (1 / 2 : ℝ) else 0) :=
    measurable_const.mul ((F.measurable_phaseLift k).add
      (Measurable.ite (hm_s measurableSet_Iio) measurable_const measurable_const))
  have hm_del : Measurable fun z : Torus => F.delay k ((F.sec k).sheet z) ((F.sec k).energy z) := by
    have heq : (fun z : Torus => F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)) =
        fun z => if (F.sec k).sheet z then F.delay k true ((F.sec k).energy z)
          else F.delay k false ((F.sec k).energy z) := by
      funext z; cases (F.sec k).sheet z <;> rfl
    rw [heq]
    exact Measurable.ite (hm_i (MeasurableSingletonClass.measurableSet_singleton true))
      ((F.measurable_delay k true).comp (F.sec k).measurable_energy)
      ((F.measurable_delay k false).comp (F.sec k).measurable_energy)
  have hm_coe : Measurable (fun r : ℝ => (r : RadianCircle)) :=
    (QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (2 * Real.pi))).measurable
  exact hm_s.prodMk (hm_i.prodMk ((hm_coe.comp hm_q).prodMk
    (hm_coe.comp (hm_q.sub (measurable_const.mul hm_del)))))

/-- Limiting one-step derivative matrix conjugated into physical `(dx, dw)` coordinates by
`actionFrame x.1` (`Defs.lean` L247–254, `R18` L63–65). -/
noncomputable def limitingPhysDeriv (D_plus D_minus : ℝ) (x : LimitingState) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if x.1 = 0 then 1
  else actionFrame x.1 * limitingAngleDeriv D_plus D_minus x * (actionFrame x.1)⁻¹

lemma limitingPhysDeriv_det_one (D_plus D_minus : ℝ) (x : LimitingState) :
    (limitingPhysDeriv D_plus D_minus x).det = 1 := by
  dsimp only [limitingPhysDeriv]; split_ifs with hs
  · exact Matrix.det_one
  · have hdet_ne : (actionFrame x.1).det ≠ 0 := by
      rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs) (by positivity)
    have hd_inv : (actionFrame x.1).det * ((actionFrame x.1)⁻¹).det = 1 := by
      rw [← Matrix.det_mul, (sl2Mat_mul_inv hdet_ne).1, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, limitingAngleDeriv_det_one, mul_one, hd_inv]

lemma measurable_limitingPhysDeriv (D_plus D_minus : ℝ) :
    Measurable (limitingPhysDeriv D_plus D_minus) := by
  have hs0 : MeasurableSet { x : LimitingState | x.1 = 0 } :=
    measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)
  have hmA : Measurable fun x : LimitingState => actionFrame x.1 := by
    rw [measurable_matrix_iff]; intro a b
    fin_cases a <;> fin_cases b <;> dsimp [actionFrame]
    · exact measurable_const
    · exact measurable_const
    · exact measurable_fst.mul measurable_const
    · exact measurable_fst.neg.mul measurable_const
  have hmA_inv : Measurable fun x : LimitingState => (actionFrame x.1)⁻¹ := by
    have heq : (fun x : LimitingState => (actionFrame x.1)⁻¹) = fun x =>
        if x.1 = 0 then (actionFrame 0)⁻¹
        else !![2 * Real.pi, 0; 2 * Real.pi, -(2 * Real.pi) / x.1] := by
      funext x; by_cases hx : x.1 = 0 <;> simp [hx, actionFrame_inv_eq]
    rw [heq]; refine Measurable.ite hs0 measurable_const ?_
    rw [measurable_matrix_iff]; intro a b
    fin_cases a <;> fin_cases b <;> dsimp
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const.div measurable_fst
  refine Measurable.ite hs0 measurable_const ?_
  rw [measurable_matrix_iff]; intro a b
  have hM := measurable_matrix_iff.mp (measurable_limitingAngleDeriv D_plus D_minus)
  have hA := measurable_matrix_iff.mp hmA
  have hAi := measurable_matrix_iff.mp hmA_inv
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    exact (((hA _ _).mul (hM _ _)).add ((hA _ _).mul (hM _ _))).mul (hAi _ _) |>.add
      ((((hA _ _).mul (hM _ _)).add ((hA _ _).mul (hM _ _))).mul (hAi _ _))

lemma cocycleFwd_limitingPhysDeriv (D_plus D_minus : ℝ) {x : LimitingState} (hs : x.1 ≠ 0) :
    ∀ n : ℕ, cocycleFwd (limitingMap D_plus D_minus) (limitingPhysDeriv D_plus D_minus) x n =
      actionFrame x.1 *
        cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) x n *
        (actionFrame x.1)⁻¹ := by
  have hdet_ne : (actionFrame x.1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs) (by positivity)
  have hfst : ∀ m : ℕ, (((limitingMap D_plus D_minus)^[m] x)).1 = x.1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply']; dsimp only [limitingMap]; split_ifs <;> exact ih
  intro n; induction n with
  | zero => simp only [cocycleFwd, Matrix.mul_one, (sl2Mat_mul_inv hdet_ne).1]
  | succ n ih =>
    simp only [cocycleFwd]
    have hsn : (((limitingMap D_plus D_minus)^[n] x)).1 ≠ 0 := by rw [hfst n]; exact hs
    dsimp only [limitingPhysDeriv]
    rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hsn, hfst n, ih]
    calc (actionFrame x.1 *
            limitingAngleDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[n] x) *
            (actionFrame x.1)⁻¹) *
          (actionFrame x.1 *
            cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) x n *
            (actionFrame x.1)⁻¹)
        = actionFrame x.1 *
            limitingAngleDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[n] x) *
            ((actionFrame x.1)⁻¹ * actionFrame x.1) *
            cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) x n *
            (actionFrame x.1)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = actionFrame x.1 *
            (limitingAngleDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[n] x) *
              cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) x n) *
            (actionFrame x.1)⁻¹ := by
          rw [(sl2Mat_mul_inv hdet_ne).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ## 2. Oseledets Speed & Direction Classification for `limitingPhysDeriv` Chains -/

private lemma sl2Norm2_add_le (u v : ℝ × ℝ) : sl2Norm2 (u + v) ≤ sl2Norm2 u + sl2Norm2 v := by
  rw [← Real.sqrt_sq (add_nonneg (sl2Norm2_nonneg u) (sl2Norm2_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  have hcs : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (sl2Norm2 u * sl2Norm2 v) ^ 2 := by
    rw [mul_pow, sl2Norm2_sq, sl2Norm2_sq]
    dsimp only [sl2NormSq2]; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  have hinner : u.1 * v.1 + u.2 * v.2 ≤ sl2Norm2 u * sl2Norm2 v := by
    nlinarith [mul_nonneg (sl2Norm2_nonneg u) (sl2Norm2_nonneg v)]
  have hsq_u := sl2Norm2_sq u; have hsq_v := sl2Norm2_sq v
  dsimp only [sl2NormSq2, Prod.fst_add, Prod.snd_add] at hsq_u hsq_v ⊢
  nlinarith

private lemma tendsto_log_norm_conj_eq {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hAdet : ∀ n, (A n).det ^ 2 = 1)
    {v u : ℝ × ℝ} {c_pos rate : ℝ} (hu : sl2NormSq2 u = 1)
    (hc : 0 < c_pos) (hv : sl2MatApp B⁻¹ v = c_pos • u)
    (hlim : Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (A n) u)) / (n : ℝ))
      atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v)) / (n : ℝ))
      atTop (𝓝 rate) := by
  have h1_le : (1 : ℝ) ≤ sl2OpNorm B⁻¹ * sl2OpNorm B := by
    have he : sl2Norm2 ((1 : ℝ), (0 : ℝ)) = 1 := by simp [sl2Norm2, sl2NormSq2]
    have hid : sl2MatApp B⁻¹ (sl2MatApp B ((1 : ℝ), (0 : ℝ))) = (1, 0) := by
      rw [← sl2MatApp_mul, (sl2Mat_mul_inv hB).2, sl2MatApp_one]
    calc (1 : ℝ) = sl2Norm2 (sl2MatApp B⁻¹ (sl2MatApp B ((1 : ℝ), (0 : ℝ)))) := by rw [hid, he]
      _ ≤ sl2OpNorm B⁻¹ * sl2Norm2 (sl2MatApp B (1, 0)) := sl2Norm2_matApp_le _ _
      _ ≤ sl2OpNorm B⁻¹ * (sl2OpNorm B * sl2Norm2 (1, 0)) :=
          mul_le_mul_of_nonneg_left (sl2Norm2_matApp_le _ _) (sl2OpNorm_nonneg _)
      _ = sl2OpNorm B⁻¹ * sl2OpNorm B := by rw [he, mul_one]
  have hB_pos : 0 < sl2OpNorm B := by by_contra hle; nlinarith [sl2OpNorm_nonneg B⁻¹]
  have hBi_pos : 0 < sl2OpNorm B⁻¹ := by by_contra hle; nlinarith [sl2OpNorm_nonneg B]
  let K : ℝ := max |Real.log (c_pos * sl2OpNorm B)| |Real.log (c_pos * (sl2OpNorm B⁻¹)⁻¹)|
  have hdiff_zero : Tendsto (fun n : ℕ =>
      Real.log (sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v)) / (n : ℝ) -
        Real.log (sl2Norm2 (sl2MatApp (A n) u)) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => K / (n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hAu_pos : 0 < sl2Norm2 (sl2MatApp (A n) u) :=
      lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hAdet n))))
        (sl2Norm2_matApp_ge_inv_of_unit (hAdet n) hu)
    have happ : sl2MatApp (B * A n * B⁻¹) v = c_pos • sl2MatApp B (sl2MatApp (A n) u) := by
      rw [Matrix.mul_assoc, sl2MatApp_mul, sl2MatApp_mul, hv, sl2MatApp_smul, sl2MatApp_smul]
    have hup : sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v) ≤
        (c_pos * sl2OpNorm B) * sl2Norm2 (sl2MatApp (A n) u) := by
      rw [happ, sl2Norm2_smul, abs_of_pos hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sl2Norm2_matApp_le B _) hc.le
    have hlo : (c_pos * (sl2OpNorm B⁻¹)⁻¹) * sl2Norm2 (sl2MatApp (A n) u) ≤
        sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v) := by
      rw [happ, sl2Norm2_smul, abs_of_pos hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have hinv := sl2Norm2_matApp_le B⁻¹ (sl2MatApp B (sl2MatApp (A n) u))
      rw [← sl2MatApp_mul, (sl2Mat_mul_inv hB).2, sl2MatApp_one] at hinv
      rwa [inv_mul_le_iff₀ hBi_pos]
    have hBw_pos : 0 < sl2Norm2 (sl2MatApp (B * A n * B⁻¹) v) := lt_of_lt_of_le (by positivity) hlo
    have hlog_up := Real.log_le_log hBw_pos hup
    have hlog_lo := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) hAu_pos.ne'] at hlog_up hlog_lo
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hnpos]
    refine div_le_div_of_nonneg_right ?_ hnpos.le
    rw [abs_le]
    have hK1 := abs_le.mp (le_max_left |Real.log (c_pos * sl2OpNorm B)|
      |Real.log (c_pos * (sl2OpNorm B⁻¹)⁻¹)|)
    have hK2 := abs_le.mp (le_max_right |Real.log (c_pos * sl2OpNorm B)|
      |Real.log (c_pos * (sl2OpNorm B⁻¹)⁻¹)|)
    constructor <;> linarith
  simpa only [add_zero] using (hlim.add hdiff_zero).congr fun n => by ring

private lemma dominant_basis_rate {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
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
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn2 : (max 0 (Real.log (2 * (|β| + 1) / |α|)) + 1) / (χ / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn))
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
    have hlog_gt : Real.log (2 * (|β| + 1) / |α|) < Real.log (sl2Norm2 (sl2MatApp (A n) e₁)) := by
      have h1 := (lt_div_iff₀ hnpos).mp (hN₁ n hn1)
      have h2 := (div_lt_iff₀ (half_pos hχ)).mp hn2
      have h3 : Real.log (2 * (|β| + 1) / |α|) ≤ max 0 (Real.log (2 * (|β| + 1) / |α|)) :=
        le_max_right _ _
      nlinarith
    have hne0 : sl2Norm2 (sl2MatApp (A n) e₁) ≠ 0 := fun h0 => by
      have h1 := hN₁ n hn1; rw [h0, Real.log_zero, zero_div] at h1; linarith
    exact (Real.log_lt_log_iff (by positivity)
      (lt_of_le_of_ne (sl2Norm2_nonneg _) hne0.symm)).mp hlog_gt
  have hdecay : ∀ᶠ n : ℕ in atTop, sl2Norm2 (sl2MatApp (A n) e₂) ≤ 1 := by
    filter_upwards [hr₂.eventually (gt_mem_nhds (neg_lt_zero.mpr hχ)), eventually_ge_atTop 1]
      with n hn hn1
    by_cases h0 : sl2Norm2 (sl2MatApp (A n) e₂) = 0
    · linarith
    · have hp : 0 < sl2Norm2 (sl2MatApp (A n) e₂) :=
        lt_of_le_of_ne (sl2Norm2_nonneg _) (Ne.symm h0)
      have hlog_neg : Real.log (sl2Norm2 (sl2MatApp (A n) e₂)) < 0 := by
        have := (div_lt_iff₀ (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)).mp hn; linarith
      exact (le_of_lt ((Real.log_lt_iff_lt_exp hp).mp hlog_neg)).trans_eq Real.exp_zero
  let C_b : ℝ := max |Real.log (|α| / 2)| |Real.log (2 * |α|)|
  have hdiff0 : Tendsto (fun n : ℕ =>
      Real.log (sl2Norm2 (sl2MatApp (A n) (α • e₁ + β • e₂))) / (n : ℝ) -
        Real.log (sl2Norm2 (sl2MatApp (A n) e₁)) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => C_b / (n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hgrow, hdecay, eventually_ge_atTop 1] with n hgr hde hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn1_pos : 0 < sl2Norm2 (sl2MatApp (A n) e₁) := lt_trans (by positivity) hgr
    have hβ_le : |β| * sl2Norm2 (sl2MatApp (A n) e₂) ≤ (|α| / 2) * sl2Norm2 (sl2MatApp (A n) e₁) := by
      have h1 : |β| * sl2Norm2 (sl2MatApp (A n) e₂) ≤ |β| + 1 := by
        nlinarith [abs_nonneg β, sl2Norm2_nonneg (sl2MatApp (A n) e₂)]
      have h2 := (div_lt_iff₀ hα_pos).mp hgr
      linarith
    have hlin : sl2MatApp (A n) (α • e₁ + β • e₂) =
        α • sl2MatApp (A n) e₁ + β • sl2MatApp (A n) e₂ := by
      ext <;> dsimp [sl2MatApp] <;> ring
    have hup : sl2Norm2 (sl2MatApp (A n) (α • e₁ + β • e₂)) ≤
        (2 * |α|) * sl2Norm2 (sl2MatApp (A n) e₁) := by
      rw [hlin]
      calc sl2Norm2 (α • sl2MatApp (A n) e₁ + β • sl2MatApp (A n) e₂)
          ≤ sl2Norm2 (α • sl2MatApp (A n) e₁) + sl2Norm2 (β • sl2MatApp (A n) e₂) :=
            sl2Norm2_add_le _ _
        _ = |α| * sl2Norm2 (sl2MatApp (A n) e₁) + |β| * sl2Norm2 (sl2MatApp (A n) e₂) := by
            rw [sl2Norm2_smul, sl2Norm2_smul]
        _ ≤ (2 * |α|) * sl2Norm2 (sl2MatApp (A n) e₁) := by nlinarith
    have hlo : (|α| / 2) * sl2Norm2 (sl2MatApp (A n) e₁) ≤
        sl2Norm2 (sl2MatApp (A n) (α • e₁ + β • e₂)) := by
      have htri := sl2Norm2_add_le (sl2MatApp (A n) (α • e₁ + β • e₂)) (-(β • sl2MatApp (A n) e₂))
      have hcancel : sl2MatApp (A n) (α • e₁ + β • e₂) + -(β • sl2MatApp (A n) e₂) =
          α • sl2MatApp (A n) e₁ := by rw [hlin]; ext <;> simp
      have hneg_norm : sl2Norm2 (-(β • sl2MatApp (A n) e₂)) = |β| * sl2Norm2 (sl2MatApp (A n) e₂) := by
        rw [show -(β • sl2MatApp (A n) e₂) = (-β) • sl2MatApp (A n) e₂ by ext <;> simp,
          sl2Norm2_smul, abs_neg]
      rw [hcancel, sl2Norm2_smul, hneg_norm] at htri
      linarith
    have hcomb_pos : 0 < sl2Norm2 (sl2MatApp (A n) (α • e₁ + β • e₂)) :=
      lt_of_lt_of_le (by positivity) hlo
    have hlu := Real.log_le_log hcomb_pos hup
    have hll := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) hn1_pos.ne'] at hlu hll
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hnpos]
    refine div_le_div_of_nonneg_right ?_ hnpos.le
    rw [abs_le]
    have hC1 := abs_le.mp (le_max_left |Real.log (|α| / 2)| |Real.log (2 * |α|)|)
    have hC2 := abs_le.mp (le_max_right |Real.log (|α| / 2)| |Real.log (2 * |α|)|)
    constructor <;> linarith
  simpa only [add_zero] using (hr₁.add hdiff0).congr fun n => by ring

/-- Any two-sided unit physical chain over `limitingPhysDeriv` along `x₀ ∈ (limSys).oseledetsSet`
whose forward and backward height averages converge to the same speed `v` satisfies
`|v| = (limSys).chi x₀`, with `v > 0 → u₀ = ± E_dir x₀` and `v < 0 → u₀ = ± Y_dir x₀`. -/
theorem limitingPhysDeriv_chi_and_splitting {D_plus D_minus C : ℝ} (hC : 0 < C)
    {x₀ : LimitingState} (hx₀ : x₀ ∈ (limSys D_plus D_minus hC).oseledetsSet)
    {e : ℤ → ℝ × ℝ} {H : ℤ → ℝ} {v : ℝ}
    (hH0 : H 0 = 0)
    (hunit : ∀ t : ℤ, sl2NormSq2 (e t) = 1)
    (hstep : ∀ t : ℤ,
      sl2MatApp (limitingPhysDeriv D_plus D_minus ((limSys D_plus D_minus hC).orb x₀ t)) (e t) =
        Real.exp (H (t + 1) - H t) • e (t + 1))
    (hfwd : Tendsto (fun n : ℕ => H (n : ℤ) / (n : ℝ)) atTop (𝓝 v))
    (hbwd : Tendsto (fun n : ℕ => H (-(n : ℤ)) / (-(n : ℝ))) atTop (𝓝 v)) :
    let S := limSys D_plus D_minus hC
    let u₀ := sl2UnitStep (actionFrame x₀.1)⁻¹ (e 0)
    |v| = S.chi x₀ ∧
    sl2NormSq2 u₀ = 1 ∧
    (0 < v → 0 < S.chi x₀ ∧ v = S.chi x₀ ∧ (u₀ = S.E_dir x₀ ∨ u₀ = -S.E_dir x₀)) ∧
    (v < 0 → 0 < S.chi x₀ ∧ v = -S.chi x₀ ∧ (u₀ = S.Y_dir x₀ ∨ u₀ = -S.Y_dir x₀)) := by
  classical
  let S := limSys D_plus D_minus hC
  have hxG : x₀ ∈ S.G₀ := S.oseledetsSet_subset_G₀ hx₀
  have hs₀ : x₀.1 ≠ 0 := hxG.1
  have hB_det : (actionFrame x₀.1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs₀) (by positivity)
  let w₀ := sl2MatApp (actionFrame x₀.1)⁻¹ (e 0)
  let c₀ := sl2Norm2 w₀
  let u₀ := sl2UnitStep (actionFrame x₀.1)⁻¹ (e 0)
  have hc₀_pos : 0 < c₀ := by
    by_contra hle; push Not at hle
    have hsq : sl2NormSq2 w₀ = 0 := by rw [← sl2Norm2_sq]; nlinarith [sl2Norm2_nonneg w₀]
    have hw0 : w₀ = (0, 0) := Prod.ext (by dsimp [sl2NormSq2] at hsq; nlinarith [sq_nonneg w₀.2])
      (by dsimp [sl2NormSq2] at hsq; nlinarith [sq_nonneg w₀.1])
    have he0 : e 0 = (0, 0) := by
      calc e 0 = sl2MatApp (actionFrame x₀.1 * (actionFrame x₀.1)⁻¹) (e 0) := by
            rw [(sl2Mat_mul_inv hB_det).1, sl2MatApp_one]
        _ = sl2MatApp (actionFrame x₀.1) w₀ := sl2MatApp_mul _ _ _
        _ = (0, 0) := by rw [hw0]; simp [sl2MatApp]
    have h1 := hunit 0; rw [he0] at h1; simp [sl2NormSq2] at h1
  have hu₀_unit : sl2NormSq2 u₀ = 1 := by
    have hn : sl2Norm2 u₀ = 1 := by
      dsimp only [u₀, sl2UnitStep]
      rw [sl2Norm2_smul, abs_of_pos (inv_pos.mpr hc₀_pos), inv_mul_cancel₀ hc₀_pos.ne']
    rw [← sl2Norm2_sq, hn, one_pow]
  have hw₀_eq : sl2MatApp (actionFrame x₀.1)⁻¹ (e 0) = c₀ • u₀ := by
    dsimp only [u₀, sl2UnitStep, c₀, w₀]; rw [smul_smul, mul_inv_cancel₀ hc₀_pos.ne', one_smul]
  have hAdet_f : ∀ n, (cocycleFwd S.T S.M x₀ n).det ^ 2 = 1 :=
    det_sq_cocycleFwd S.T
      (fun y => show (limitingAngleDeriv D_plus D_minus y).det ^ 2 = 1 by
        rw [limitingAngleDeriv_det_one, one_pow]) x₀
  have hAdet_b : ∀ n, (cocycleFwd S.T_inv S.M_bwd x₀ n).det ^ 2 = 1 :=
    det_sq_cocycleFwd S.T_inv S.det_sq_M_bwd x₀
  have hH_fwd_eq : ∀ n : ℕ, H (n : ℤ) = Real.log (sl2Norm2 (sl2MatApp
      (actionFrame x₀.1 * cocycleFwd S.T S.M x₀ n * (actionFrame x₀.1)⁻¹) (e 0))) := fun n => by
    have hcoc : sl2MatApp (cocycleFwd S.T (limitingPhysDeriv D_plus D_minus) x₀ n) (e 0) =
        Real.exp (H (n : ℤ)) • e (n : ℤ) := by
      induction n with
      | zero => simp [cocycleFwd, sl2MatApp_one, hH0]
      | succ n ih =>
        simp only [cocycleFwd, sl2MatApp_mul]
        rw [ih, sl2MatApp_smul, show S.T^[n] x₀ = S.orb x₀ (n : ℤ) by rfl, hstep (n : ℤ),
          smul_smul, ← Real.exp_add]
        push_cast; ring_nf
    have hc_eq : cocycleFwd S.T (limitingPhysDeriv D_plus D_minus) x₀ n =
        actionFrame x₀.1 * cocycleFwd S.T S.M x₀ n * (actionFrame x₀.1)⁻¹ :=
      cocycleFwd_limitingPhysDeriv D_plus D_minus hs₀ n
    rw [← hc_eq, hcoc, sl2Norm2_smul, abs_of_pos (Real.exp_pos _),
      show sl2Norm2 (e (n : ℤ)) = 1 by simp [sl2Norm2, hunit], mul_one, Real.log_exp]
  have hfst_bwd : ∀ m : ℕ, (S.T_inv^[m] x₀).1 = x₀.1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']; dsimp only [S, limSys, limitingInvMap]
      split_ifs <;> exact ih
  have hH_bwd_eq : ∀ n : ℕ, H (-(n : ℤ)) = Real.log (sl2Norm2 (sl2MatApp
      (actionFrame x₀.1 * cocycleFwd S.T_inv S.M_bwd x₀ n * (actionFrame x₀.1)⁻¹) (e 0))) :=
    fun n => by
      have hcoc : sl2MatApp (actionFrame x₀.1 * cocycleFwd S.T_inv S.M_bwd x₀ n *
          (actionFrame x₀.1)⁻¹) (e 0) = Real.exp (H (-(n : ℤ))) • e (-(n : ℤ)) := by
        induction n with
        | zero =>
          simp only [cocycleFwd, Matrix.mul_one, (sl2Mat_mul_inv hB_det).1, sl2MatApp_one,
            Nat.cast_zero, neg_zero, hH0, Real.exp_zero, one_smul]
        | succ n ih =>
          have hstep_bwd : actionFrame x₀.1 * cocycleFwd S.T_inv S.M_bwd x₀ (n + 1) *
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
          rw [hstep_bwd, sl2MatApp_mul, ih, sl2MatApp_smul]
          let y := S.orb x₀ (-((n + 1 : ℕ) : ℤ))
          have hy_orb : S.T_inv (S.T_inv^[n] x₀) = y :=
            (Function.iterate_succ_apply' S.T_inv n x₀).symm
          have hyG : y ∈ S.G₀ := S.oseledetsSet_subset_G₀ (S.orb_mem_oseledetsSet hx₀ _)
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
            have hd_p : (limitingPhysDeriv D_plus D_minus y).det ^ 2 = 1 := by
              rw [limitingPhysDeriv_det_one, one_pow]
            rw [sl2DetInv_eq_inv hd1, sl2DetInv_eq_inv hd_p]
            have hmul : (actionFrame x₀.1 * (limitingAngleDeriv D_plus D_minus y)⁻¹ *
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
              _ = (limitingPhysDeriv D_plus D_minus y)⁻¹ := by rw [hmul, Matrix.one_mul]
          rw [hMbwd]
          have hst := hstep (-((n + 1 : ℕ) : ℤ))
          rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hst
          have hd_p : (limitingPhysDeriv D_plus D_minus y).det ^ 2 = 1 := by
            rw [limitingPhysDeriv_det_one, one_pow]
          have hinv_e : sl2MatApp (sl2DetInv (limitingPhysDeriv D_plus D_minus y)) (e (-(n : ℤ))) =
              Real.exp (-(H (-(n : ℤ)) - H (-((n + 1 : ℕ) : ℤ)))) • e (-((n + 1 : ℕ) : ℤ)) := by
            have h1 := congrArg (sl2MatApp (sl2DetInv (limitingPhysDeriv D_plus D_minus y))) hst
            change sl2MatApp (sl2DetInv (limitingPhysDeriv D_plus D_minus y))
                (sl2MatApp (limitingPhysDeriv D_plus D_minus y) (e (-((n + 1 : ℕ) : ℤ)))) = _ at h1
            rw [sl2MatApp_detInv_cancel hd_p, sl2MatApp_smul] at h1
            have h2 := congrArg (fun z => Real.exp (-(H (-(n : ℤ)) - H (-((n + 1 : ℕ) : ℤ)))) • z) h1
            rw [smul_smul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul,
              ← Real.exp_neg] at h2
            exact h2.symm
          rw [hinv_e, smul_smul, ← Real.exp_add]
          congr 2; push_cast; ring
      rw [hcoc, sl2Norm2_smul, abs_of_pos (Real.exp_pos _),
        show sl2Norm2 (e (-(n : ℤ))) = 1 by simp [sl2Norm2, hunit], mul_one, Real.log_exp]
  have hbwd' : Tendsto (fun n : ℕ => H (-(n : ℤ)) / (n : ℝ)) atTop (𝓝 (-v)) :=
    hbwd.neg.congr fun n => by rw [div_neg, neg_neg]
  rcases eq_or_lt_of_le (S.chi_nonneg x₀) with hχ0 | hχ_pos
  · obtain ⟨h0_f, _⟩ := S.zero_chi_unit_rates hx₀ hχ0.symm hu₀_unit
    have hvf : Tendsto (fun n : ℕ => H (n : ℤ) / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_log_norm_conj_eq hB_det hAdet_f hu₀_unit hc₀_pos hw₀_eq h0_f).congr
        fun n => by rw [hH_fwd_eq n]
    have hv0 : v = 0 := tendsto_nhds_unique hfwd hvf
    exact ⟨by rw [hv0, abs_zero, hχ0], hu₀_unit,
      fun hp => absurd hp (by rw [hv0]; exact lt_irrefl 0),
      fun hn => absurd hn (by rw [hv0]; exact lt_irrefl 0)⟩
  · obtain ⟨htrans, _, _, hfY, hfE, hbE, hbY, _⟩ := S.pos_chi_splitting hx₀ hχ_pos
    let α : ℝ := sl2Det2 u₀ (S.Y_dir x₀) / sl2Det2 (S.E_dir x₀) (S.Y_dir x₀)
    let β : ℝ := sl2Det2 (S.E_dir x₀) u₀ / sl2Det2 (S.E_dir x₀) (S.Y_dir x₀)
    have hu_decomp : u₀ = α • S.E_dir x₀ + β • S.Y_dir x₀ := by
      ext <;> dsimp only [α, β, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [htrans] <;> dsimp only [sl2Det2] <;> ring
    by_cases hα0 : α = 0
    · have hY_col : sl2Det2 (S.Y_dir x₀) u₀ = 0 := by
        have h0 : sl2Det2 u₀ (S.Y_dir x₀) = 0 :=
          (div_eq_zero_iff.mp hα0).resolve_right htrans
        dsimp only [sl2Det2] at h0 ⊢; linarith
      obtain ⟨heq, habs⟩ := collinear_unit_eq (S.normSq2_Y_dir x₀) hY_col
      rw [show sl2Norm2 u₀ = 1 by simp [sl2Norm2, hu₀_unit]] at habs
      have huY : u₀ = S.Y_dir x₀ ∨ u₀ = -S.Y_dir x₀ := by
        rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
        · left; rw [heq, h1, one_smul]
        · right; rw [heq, h1, neg_one_smul]
      have hu_rate : Tendsto (fun n : ℕ =>
          Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x₀ n) u₀)) / (n : ℝ))
          atTop (𝓝 (-S.chi x₀)) := by
        rcases huY with h1 | h1
        · rwa [h1]
        · refine hfY.congr fun n => ?_
          have hneg : sl2Norm2 (-sl2MatApp (cocycleFwd S.T S.M x₀ n) (S.Y_dir x₀)) =
              sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x₀ n) (S.Y_dir x₀)) := by
            dsimp only [sl2Norm2, sl2NormSq2, Prod.fst_neg, Prod.snd_neg]; rw [neg_sq, neg_sq]
          rw [h1, sl2MatApp_neg, hneg]
      have hv_eq : v = -S.chi x₀ := tendsto_nhds_unique hfwd
        ((tendsto_log_norm_conj_eq hB_det hAdet_f hu₀_unit hc₀_pos hw₀_eq hu_rate).congr
          fun n => by rw [hH_fwd_eq n])
      exact ⟨by rw [hv_eq, abs_neg, abs_of_pos hχ_pos], hu₀_unit,
        fun hp => absurd hp (by linarith), fun _ => ⟨hχ_pos, hv_eq, huY⟩⟩
    · have hu_fwd : Tendsto (fun n : ℕ =>
          Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x₀ n) u₀)) / (n : ℝ))
          atTop (𝓝 (S.chi x₀)) := by
        rw [hu_decomp]; exact dominant_basis_rate hχ_pos hα0 hfE hfY
      have hv_eq : v = S.chi x₀ := tendsto_nhds_unique hfwd
        ((tendsto_log_norm_conj_eq hB_det hAdet_f hu₀_unit hc₀_pos hw₀_eq hu_fwd).congr
          fun n => by rw [hH_fwd_eq n])
      have hβ0 : β = 0 := by
        by_contra hβ_ne
        have hu_bwd : Tendsto (fun n : ℕ =>
            Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x₀ n) u₀)) / (n : ℝ))
            atTop (𝓝 (S.chi x₀)) := by
          rw [hu_decomp, add_comm]; exact dominant_basis_rate hχ_pos hβ_ne hbY hbE
        have hvb : -v = S.chi x₀ := tendsto_nhds_unique hbwd'
          ((tendsto_log_norm_conj_eq hB_det hAdet_b hu₀_unit hc₀_pos hw₀_eq hu_bwd).congr
            fun n => by rw [hH_bwd_eq n])
        linarith
      have hE_col : sl2Det2 (S.E_dir x₀) u₀ = 0 :=
        (div_eq_zero_iff.mp hβ0).resolve_right htrans
      obtain ⟨heq, habs⟩ := collinear_unit_eq (S.normSq2_E_dir x₀) hE_col
      rw [show sl2Norm2 u₀ = 1 by simp [sl2Norm2, hu₀_unit]] at habs
      have huE : u₀ = S.E_dir x₀ ∨ u₀ = -S.E_dir x₀ := by
        rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
        · left; rw [heq, h1, one_smul]
        · right; rw [heq, h1, neg_one_smul]
      exact ⟨by rw [hv_eq, abs_of_pos hχ_pos], hu₀_unit,
        fun _ => ⟨hχ_pos, hv_eq, huE⟩, fun hn => absurd hn (by linarith)⟩

end SmallParameterStandardMap.TwoPeak.R18
