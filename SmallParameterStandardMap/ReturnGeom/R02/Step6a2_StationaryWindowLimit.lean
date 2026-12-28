module

public import SmallParameterStandardMap.ReturnGeom.R02.Step6a1b_OnePointWeakLimit

@[expose] public section

/-!
# `R02` Stage 6a2: Uniform Fast-Coordinate Propagation and `stationary_window_limit`

Builds on `Step6a1b_OnePointWeakLimit` to prove:
1. Elementary metric/trig/log helpers: `continuous_sineRad`, `continuous_cosRad`,
   `dist_radianCircle_le_abs_add_int`, `abs_sineRad_sub_le_dist`, `abs_cosRad_sub_le_dist`,
   `abs_log_one_add_sub_le`.
2. `stateClose` proximity on `LimitingState`, explicit Lipschitz continuity of `limitingMap` away
   from `s = 0` (`stateClose_limitingMap`), `continuousOn_limitingMap_iter`, and uniform continuity
   on compact action strips (`exists_stateClose_fin_uniform`).
3. Uniform one-step (`oneStep_fastLift_stateClose_ev`) and `m`-step (`multiStep_fastLift_stateClose_ev`)
   fast-coordinate propagation on `{ z ∈ goodCarrier k | δ ≤ |s| ≤ C + 1 }`.
4. `stationary_window_limit_of_preLimit`: proves the `stationary_window_limit` field of
   `ReturnGeomFamily` (`Defs.lean` L570–587) by smooth cutoff reduction to
   `onePoint_fastLift_tendsto_seq`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Elementary metric, trigonometric, and `stateClose` helpers -/

lemma continuous_sineRad : Continuous SmallParameterStandardMap.sineRad :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr Real.continuous_sin

lemma continuous_cosRad : Continuous SmallParameterStandardMap.cosRad :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr Real.continuous_cos

lemma sineRad_coe (r : ℝ) : SmallParameterStandardMap.sineRad (r : SmallParameterStandardMap.RadianCircle) = Real.sin r :=
  Real.sin_periodic.lift_coe r

lemma cosRad_coe (r : ℝ) : SmallParameterStandardMap.cosRad (r : SmallParameterStandardMap.RadianCircle) = Real.cos r :=
  Real.cos_periodic.lift_coe r

lemma dist_radianCircle_le_abs_add_int (a b : ℝ) (m : ℤ) :
    dist (a : SmallParameterStandardMap.RadianCircle) (b : SmallParameterStandardMap.RadianCircle) ≤
      |a + (m : ℝ) * (2 * Real.pi) - b| := by
  have hm : (((m : ℝ) * (2 * Real.pi) : ℝ) : SmallParameterStandardMap.RadianCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨m, by simp [zsmul_eq_mul]⟩
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  have heq : ((a - b : ℝ) : SmallParameterStandardMap.RadianCircle) =
      ((a + (m : ℝ) * (2 * Real.pi) - b : ℝ) : SmallParameterStandardMap.RadianCircle) := by
    rw [show a + (m : ℝ) * (2 * Real.pi) - b = (a - b) + (m : ℝ) * (2 * Real.pi) by ring,
      QuotientAddGroup.mk_add, hm, add_zero]
  rw [heq]
  exact QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)

lemma abs_sineRad_sub_le_dist (q₁ q₂ : SmallParameterStandardMap.RadianCircle) :
    |SmallParameterStandardMap.sineRad q₁ - SmallParameterStandardMap.sineRad q₂| ≤ dist q₁ q₂ := by
  induction q₁ using QuotientAddGroup.induction_on with | H r₁ =>
  induction q₂ using QuotientAddGroup.induction_on with | H r₂ =>
  rw [sineRad_coe, sineRad_coe, dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  refine (Metric.le_infDist ⟨0, AddSubgroup.zero_mem _⟩).mpr ?_
  rintro y ⟨m, rfl⟩
  have hper : Real.sin (r₂ + (m : ℝ) * (2 * Real.pi)) = Real.sin r₂ := Real.sin_periodic.int_mul m r₂
  rw [← hper]
  have hlip := Real.lipschitzWith_sin.dist_le_mul r₁ (r₂ + (m : ℝ) * (2 * Real.pi))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  dsimp only
  rw [Real.dist_eq, zsmul_eq_mul, show r₁ - r₂ - (m : ℝ) * (2 * Real.pi) = r₁ - (r₂ + (m : ℝ) * (2 * Real.pi)) by ring]
  exact hlip

lemma abs_cosRad_sub_le_dist (q₁ q₂ : SmallParameterStandardMap.RadianCircle) :
    |SmallParameterStandardMap.cosRad q₁ - SmallParameterStandardMap.cosRad q₂| ≤ dist q₁ q₂ := by
  induction q₁ using QuotientAddGroup.induction_on with | H r₁ =>
  induction q₂ using QuotientAddGroup.induction_on with | H r₂ =>
  rw [cosRad_coe, cosRad_coe, dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  refine (Metric.le_infDist ⟨0, AddSubgroup.zero_mem _⟩).mpr ?_
  rintro y ⟨m, rfl⟩
  have hper : Real.cos (r₂ + (m : ℝ) * (2 * Real.pi)) = Real.cos r₂ := Real.cos_periodic.int_mul m r₂
  rw [← hper]
  have hlip := Real.lipschitzWith_cos.dist_le_mul r₁ (r₂ + (m : ℝ) * (2 * Real.pi))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  dsimp only
  rw [Real.dist_eq, zsmul_eq_mul, show r₁ - r₂ - (m : ℝ) * (2 * Real.pi) = r₁ - (r₂ + (m : ℝ) * (2 * Real.pi)) by ring]
  exact hlip

lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hup : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos h1u_pos; linarith
  have hlo : u / (1 + u) ≤ Real.log (1 + u) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u_pos.ne']; ring
    linarith
  rw [abs_le]
  constructor
  · have hdiff : u / (1 + u) - u = -(u ^ 2 / (1 + u)) := by field_simp [h1u_pos.ne']; ring
    have hbd : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ h1u_pos]; nlinarith [sq_nonneg u, h1u_ge]
    linarith
  · linarith [sq_nonneg u]

/-- Componentwise proximity predicate on `LimitingState = ℝ × Bool × RadianCircle × RadianCircle`. -/
def stateClose (ε : ℝ) (x y : SmallParameterStandardMap.LimitingState) : Prop :=
  |x.1 - y.1| < ε ∧ x.2.1 = y.2.1 ∧ dist x.2.2.1 y.2.2.1 < ε ∧ dist x.2.2.2 y.2.2.2 < ε

lemma stateClose_self {ε : ℝ} (hε : 0 < ε) (x : SmallParameterStandardMap.LimitingState) : stateClose ε x x :=
  ⟨by simpa using hε, rfl, by simpa using hε, by simpa using hε⟩

lemma stateClose_symm {ε : ℝ} {x y : SmallParameterStandardMap.LimitingState} (h : stateClose ε x y) :
    stateClose ε y x :=
  ⟨by rw [abs_sub_comm]; exact h.1, h.2.1.symm, by rw [dist_comm]; exact h.2.2.1,
   by rw [dist_comm]; exact h.2.2.2⟩

lemma stateClose_trans {ε₁ ε₂ : ℝ} {x y z : SmallParameterStandardMap.LimitingState}
    (h1 : stateClose ε₁ x y) (h2 : stateClose ε₂ y z) : stateClose (ε₁ + ε₂) x z :=
  ⟨by have := abs_add_le (x.1 - y.1) (y.1 - z.1); rw [sub_add_sub_cancel] at this; linarith [h1.1, h2.1],
   h1.2.1.trans h2.2.1,
   (dist_triangle x.2.2.1 y.2.2.1 z.2.2.1).trans_lt (add_lt_add h1.2.2.1 h2.2.2.1),
   (dist_triangle x.2.2.2 y.2.2.2 z.2.2.2).trans_lt (add_lt_add h1.2.2.2 h2.2.2.2)⟩

lemma stateClose_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) {x y : SmallParameterStandardMap.LimitingState}
    (hxy : stateClose ε₁ x y) : stateClose ε₂ x y :=
  ⟨hxy.1.trans_le h, hxy.2.1, hxy.2.2.1.trans_le h, hxy.2.2.2.trans_le h⟩

lemma isOpen_stateClose (ε : ℝ) (x : SmallParameterStandardMap.LimitingState) :
    IsOpen { y : SmallParameterStandardMap.LimitingState | stateClose ε y x } := by
  have h1 : IsOpen { y : SmallParameterStandardMap.LimitingState | |y.1 - x.1| < ε } :=
    isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
  have h2 : IsOpen { y : SmallParameterStandardMap.LimitingState | y.2.1 = x.2.1 } :=
    (isOpen_discrete ({x.2.1} : Set Bool)).preimage (continuous_fst.comp continuous_snd)
  have h3 : IsOpen { y : SmallParameterStandardMap.LimitingState | dist y.2.2.1 x.2.2.1 < ε } :=
    isOpen_lt ((continuous_fst.comp (continuous_snd.comp continuous_snd)).dist continuous_const) continuous_const
  have h4 : IsOpen { y : SmallParameterStandardMap.LimitingState | dist y.2.2.2 x.2.2.2 < ε } :=
    isOpen_lt ((continuous_snd.comp (continuous_snd.comp continuous_snd)).dist continuous_const) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma exists_stateClose_subset_of_isOpen {U : Set SmallParameterStandardMap.LimitingState}
    (hU : IsOpen U) {x : SmallParameterStandardMap.LimitingState} (hx : x ∈ U) :
    ∃ ε > 0, { y | stateClose ε y x } ⊆ U := by
  rw [isOpen_prod_iff] at hU
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hU12⟩ := hU _ _ hx
  rw [isOpen_prod_iff] at hU₂
  obtain ⟨V_b, V_qp, _, hVqp, hxb, hxqp, hV2⟩ := hU₂ _ _ hx₂
  rw [isOpen_prod_iff] at hVqp
  obtain ⟨V_q, V_p, hVq, hVp, hxq, hxp, hVqp2⟩ := hVqp _ _ hxqp
  obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.isOpen_iff.mp hU₁ _ hx₁
  obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.isOpen_iff.mp hVq _ hxq
  obtain ⟨ε₃, hε₃, hB₃⟩ := Metric.isOpen_iff.mp hVp _ hxp
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun y hy => ?_⟩
  refine hU12 ⟨hB₁ (by rw [Metric.mem_ball, Real.dist_eq]; exact hy.1.trans_le (min_le_left _ _)),
    hV2 ⟨by rwa [hy.2.1], hVqp2 ⟨hB₂ (hy.2.2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      hB₃ (hy.2.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩⟩

lemma limitingMap_fst (D_plus D_minus : ℝ) (x : SmallParameterStandardMap.LimitingState) :
    (SmallParameterStandardMap.limitingMap D_plus D_minus x).1 = x.1 := by
  unfold SmallParameterStandardMap.limitingMap; dsimp only; split_ifs <;> rfl

lemma limitingMap_iter_fst (D_plus D_minus : ℝ) (x : SmallParameterStandardMap.LimitingState) :
    ∀ r : ℕ, ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x).1 = x.1
  | 0 => rfl
  | r + 1 => by
      rw [Function.iterate_succ_apply', limitingMap_fst]
      exact limitingMap_iter_fst D_plus D_minus x r

/-- Explicit Lipschitz continuity of `limitingMap` away from `s = 0`. -/
lemma stateClose_limitingMap (D_plus D_minus : ℝ) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hρ_lt : ρ ≤ δ / 2) {x y : SmallParameterStandardMap.LimitingState}
    (hx : δ ≤ |x.1|) (hxy : stateClose ρ x y) :
    let L : ℝ := 3 + 2 * Real.pi * max |D_plus| |D_minus| * (δ⁻¹ + 2 * δ⁻¹ ^ 2)
    stateClose (L * ρ) (SmallParameterStandardMap.limitingMap D_plus D_minus x)
      (SmallParameterStandardMap.limitingMap D_plus D_minus y) := by
  intro L
  have hx_ne : x.1 ≠ 0 := fun h0 => by simp [h0] at hx; linarith
  have hy_abs : δ / 2 ≤ |y.1| := by
    have := abs_sub_abs_le_abs_sub x.1 y.1; linarith [hxy.1]
  have hy_ne : y.1 ≠ 0 := fun h0 => by simp [h0] at hy_abs; linarith
  have hsgn : (0 < x.1) ↔ (0 < y.1) := by
    have hdiff := abs_lt.mp hxy.1
    rcases lt_or_gt_of_ne hx_ne with hxn | hxp
    · rw [abs_of_neg hxn] at hx; constructor <;> intro h <;> linarith
    · rw [abs_of_pos hxp] at hx; constructor <;> intro h <;> linarith
  have hL_ge3 : 3 ≤ L := by
    dsimp [L]; have : 0 ≤ 2 * Real.pi * max |D_plus| |D_minus| * (δ⁻¹ + 2 * δ⁻¹ ^ 2) := by positivity
    linarith
  have hD_le : |SmallParameterStandardMap.sheetD D_plus D_minus x.2.1| ≤ max |D_plus| |D_minus| := by
    unfold SmallParameterStandardMap.sheetD; split_ifs; exact le_max_left _ _; exact le_max_right _ _
  unfold SmallParameterStandardMap.limitingMap
  simp only [hx_ne, hy_ne, ↓reduceIte, ← hxy.2.1, hsgn]
  refine ⟨by nlinarith [hxy.1], rfl, ?_, by nlinarith [hxy.2.2.1]⟩
  set ax : ℝ := 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 / |x.1|) * SmallParameterStandardMap.sineRad x.2.2.1
  set ay : ℝ := 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 / |y.1|) * SmallParameterStandardMap.sineRad y.2.2.1
  have htri : dist (x.2.2.1 + x.2.2.1 - x.2.2.2 + (ax : SmallParameterStandardMap.RadianCircle))
      (y.2.2.1 + y.2.2.1 - y.2.2.2 + (ay : SmallParameterStandardMap.RadianCircle)) ≤
      dist x.2.2.1 y.2.2.1 + dist x.2.2.1 y.2.2.1 + dist x.2.2.2 y.2.2.2 + |ax - ay| := by
    have h1 := dist_add_add_le (x.2.2.1 + x.2.2.1 - x.2.2.2) (ax : SmallParameterStandardMap.RadianCircle)
      (y.2.2.1 + y.2.2.1 - y.2.2.2) (ay : SmallParameterStandardMap.RadianCircle)
    have h2 : dist (x.2.2.1 + x.2.2.1 - x.2.2.2) (y.2.2.1 + y.2.2.1 - y.2.2.2) ≤
        dist x.2.2.1 y.2.2.1 + dist x.2.2.1 y.2.2.1 + dist x.2.2.2 y.2.2.2 := by
      have ha := dist_sub_sub_le (x.2.2.1 + x.2.2.1) x.2.2.2 (y.2.2.1 + y.2.2.1) y.2.2.2
      have hb := dist_add_add_le x.2.2.1 x.2.2.1 y.2.2.1 y.2.2.1
      linarith
    have h3 : dist (ax : SmallParameterStandardMap.RadianCircle) (ay : SmallParameterStandardMap.RadianCircle) ≤ |ax - ay| := by
      simpa using dist_radianCircle_le_abs_add_int ax ay 0
    linarith
  have ha_diff : |ax - ay| ≤
      2 * Real.pi * max |D_plus| |D_minus| * (δ⁻¹ + 2 * δ⁻¹ ^ 2) * ρ := by
    set D := SmallParameterStandardMap.sheetD D_plus D_minus x.2.1
    have hsplit : ax - ay = 2 * Real.pi * D * ((SmallParameterStandardMap.sineRad x.2.2.1 - SmallParameterStandardMap.sineRad y.2.2.1) / |x.1| +
        SmallParameterStandardMap.sineRad y.2.2.1 * ((|y.1| - |x.1|) / (|x.1| * |y.1|))) := by
      dsimp [ax, ay, D]
      have hx0 : |x.1| ≠ 0 := (abs_pos.mpr hx_ne).ne'
      have hy0 : |y.1| ≠ 0 := (abs_pos.mpr hy_ne).ne'
      field_simp [hx0, hy0]; ring
    rw [hsplit, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    have hsin_bd : |SmallParameterStandardMap.sineRad y.2.2.1| ≤ 1 := by
      induction y.2.2.1 using QuotientAddGroup.induction_on with | H r =>
      rw [sineRad_coe]; exact Real.abs_sin_le_one r
    have ht1 : abs ((SmallParameterStandardMap.sineRad x.2.2.1 - SmallParameterStandardMap.sineRad y.2.2.1) / |x.1|) ≤ δ⁻¹ * ρ := by
      rw [abs_div, abs_abs, div_eq_mul_inv, mul_comm]
      exact mul_le_mul (inv_anti₀ hδ hx) ((abs_sineRad_sub_le_dist _ _).trans hxy.2.2.1.le)
        (abs_nonneg _) (by positivity)
    have ht2 : abs (SmallParameterStandardMap.sineRad y.2.2.1 * ((|y.1| - |x.1|) / (|x.1| * |y.1|))) ≤ 2 * δ⁻¹ ^ 2 * ρ := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos (abs_pos.mpr hx_ne) (abs_pos.mpr hy_ne))]
      have hxy_abs : abs (|y.1| - |x.1|) ≤ ρ := by
        rw [abs_sub_comm]; exact (abs_abs_sub_abs_le_abs_sub x.1 y.1).trans hxy.1.le
      have hprod_ge : δ ^ 2 / 2 ≤ |x.1| * |y.1| := by nlinarith
      have hinv_le : (|x.1| * |y.1|)⁻¹ ≤ 2 * δ⁻¹ ^ 2 := by
        have h1 := inv_anti₀ (by positivity : 0 < δ ^ 2 / 2) hprod_ge
        calc (|x.1| * |y.1|)⁻¹ ≤ (δ ^ 2 / 2)⁻¹ := h1
          _ = 2 * δ⁻¹ ^ 2 := by field_simp [hδ.ne']
      calc |SmallParameterStandardMap.sineRad y.2.2.1| * (abs (|y.1| - |x.1|) / (|x.1| * |y.1|))
          ≤ 1 * (ρ * (2 * δ⁻¹ ^ 2)) := by
            rw [div_eq_mul_inv]
            exact mul_le_mul hsin_bd (mul_le_mul hxy_abs hinv_le (by positivity) hρ.le)
              (by positivity) zero_le_one
        _ = 2 * δ⁻¹ ^ 2 * ρ := by ring
    have hsum : |(SmallParameterStandardMap.sineRad x.2.2.1 - SmallParameterStandardMap.sineRad y.2.2.1) / |x.1| +
        SmallParameterStandardMap.sineRad y.2.2.1 * ((|y.1| - |x.1|) / (|x.1| * |y.1|))| ≤ (δ⁻¹ + 2 * δ⁻¹ ^ 2) * ρ := by
      have := abs_add_le ((SmallParameterStandardMap.sineRad x.2.2.1 - SmallParameterStandardMap.sineRad y.2.2.1) / |x.1|)
        (SmallParameterStandardMap.sineRad y.2.2.1 * ((|y.1| - |x.1|) / (|x.1| * |y.1|)))
      linarith
    calc 2 * Real.pi * |D| * |(SmallParameterStandardMap.sineRad x.2.2.1 - SmallParameterStandardMap.sineRad y.2.2.1) / |x.1| +
          SmallParameterStandardMap.sineRad y.2.2.1 * ((|y.1| - |x.1|) / (|x.1| * |y.1|))|
        ≤ 2 * Real.pi * max |D_plus| |D_minus| * ((δ⁻¹ + 2 * δ⁻¹ ^ 2) * ρ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_le Real.two_pi_pos.le) hsum (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * max |D_plus| |D_minus| * (δ⁻¹ + 2 * δ⁻¹ ^ 2) * ρ := by ring
  dsimp [L]
  linarith [hxy.2.2.1, hxy.2.2.2, htri, ha_diff]

lemma continuousOn_limitingMap (D_plus D_minus : ℝ) :
    ContinuousOn (SmallParameterStandardMap.limitingMap D_plus D_minus) { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } := by
  intro x hx
  have hδ : 0 < |x.1| := abs_pos.mpr hx
  have h1 : ContinuousAt (SmallParameterStandardMap.limitingMap D_plus D_minus) x :=
    continuousAt_def.mpr fun U hU => by
      rw [_root_.mem_nhds_iff] at hU
      obtain ⟨V, hVU, hVopen, hTxV⟩ := hU
      obtain ⟨ε, hε, hεV⟩ := exists_stateClose_subset_of_isOpen hVopen hTxV
      set L : ℝ := 3 + 2 * Real.pi * max |D_plus| |D_minus| * (|x.1|⁻¹ + 2 * |x.1|⁻¹ ^ 2)
      have hL_pos : 0 < L := by dsimp [L]; positivity
      set ρ : ℝ := min (|x.1| / 2) (ε / L)
      have hρ_pos : 0 < ρ := lt_min (by positivity) (div_pos hε hL_pos)
      refine _root_.mem_nhds_iff.mpr ⟨{ y | stateClose ρ y x }, fun y hy => hVU (hεV ?_),
        isOpen_stateClose ρ x, stateClose_self hρ_pos x⟩
      have hcl := stateClose_limitingMap D_plus D_minus hδ hρ_pos (min_le_left _ _) le_rfl (stateClose_symm hy)
      have hLρ : L * ρ ≤ ε :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le).trans_eq (mul_div_cancel₀ _ hL_pos.ne')
      exact stateClose_mono hLρ (stateClose_symm hcl)
  exact h1.continuousWithinAt

lemma continuousOn_limitingMap_iter (D_plus D_minus : ℝ) :
    ∀ r : ℕ, ContinuousOn ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r]) { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 }
  | 0 => continuousOn_id
  | r + 1 => by
      rw [Function.iterate_succ']
      refine (continuousOn_limitingMap D_plus D_minus).comp (continuousOn_limitingMap_iter D_plus D_minus r) ?_
      intro x hx; show ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x).1 ≠ 0
      rwa [limitingMap_iter_fst]

/-- Uniform continuity of any continuous `φ : (Fin (m+1) → LimitingState) → ℝ` on compact action strips
with respect to `stateClose`. -/
lemma exists_stateClose_fin_uniform {m : ℕ} {B η : ℝ} (_hB : 0 ≤ B) (hη : 0 < η)
    (φ : (Fin (m + 1) → SmallParameterStandardMap.LimitingState) → ℝ) (hφ : Continuous φ) :
    ∃ ρ > 0, ∀ (w w' : Fin (m + 1) → SmallParameterStandardMap.LimitingState),
      (∀ r, |(w r).1| ≤ B) → (∀ r, stateClose ρ (w' r) (w r)) → |φ w' - φ w| < η := by
  let K0 : Set SmallParameterStandardMap.LimitingState := Icc (-B) B ×ˢ (univ : Set (Bool × SmallParameterStandardMap.RadianTorus))
  let K : Set (Fin (m + 1) → SmallParameterStandardMap.LimitingState) := Set.pi univ (fun _ => K0)
  have hK0_comp : IsCompact K0 := isCompact_Icc.prod isCompact_univ
  have hK_comp : IsCompact K := isCompact_univ_pi (fun _ => hK0_comp)
  have hloc : ∀ w : Fin (m + 1) → SmallParameterStandardMap.LimitingState,
      ∃ r_w > 0, ∀ w', (∀ r, stateClose (2 * r_w) (w' r) (w r)) → |φ w' - φ w| < η / 2 := fun w => by
    have hpre : IsOpen (φ ⁻¹' Ioo (φ w - η / 2) (φ w + η / 2)) :=
      isOpen_Ioo.preimage hφ
    have hmem : w ∈ φ ⁻¹' Ioo (φ w - η / 2) (φ w + η / 2) := ⟨by linarith, by linarith⟩
    rw [isOpen_pi_iff] at hpre
    obtain ⟨I, U, hU_open, hU_sub⟩ := hpre w hmem
    have hrad : ∀ r : Fin (m + 1), ∃ ε > 0, { y | stateClose ε y (w r) } ⊆ if r ∈ I then U r else univ := fun r => by
      split_ifs with hr
      · exact exists_stateClose_subset_of_isOpen (hU_open r hr).1 (hU_open r hr).2
      · exact ⟨1, zero_lt_one, subset_univ _⟩
    choose ε_r hε_pos hε_sub using hrad
    set ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ε_r
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ => hε_pos r
    refine ⟨ε₀ / 2, half_pos hε₀_pos, fun w' hw' => ?_⟩
    have hw'_in : w' ∈ Set.pi (I : Set (Fin (m + 1))) U := fun r hr => by
      have hle : ε₀ ≤ ε_r r := Finset.inf'_le ε_r (Finset.mem_univ r)
      have hcl : stateClose (ε_r r) (w' r) (w r) := stateClose_mono (by linarith) (hw' r)
      have hsub := hε_sub r hcl
      have hrI : r ∈ I := hr
      simp only [hrI, ↓reduceIte] at hsub
      exact hsub
    have hval := hU_sub hw'_in
    rw [mem_preimage, mem_Ioo] at hval
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  choose r_w hr_pos hr_bd using hloc
  let U_cov (w : Fin (m + 1) → SmallParameterStandardMap.LimitingState) : Set (Fin (m + 1) → SmallParameterStandardMap.LimitingState) :=
    Set.pi univ (fun r => { y | stateClose (r_w w) y (w r) })
  have hU_open : ∀ w, IsOpen (U_cov w) := fun w =>
    isOpen_set_pi finite_univ fun r _ => isOpen_stateClose (r_w w) (w r)
  have hcov : K ⊆ ⋃ w, U_cov w := fun w _ =>
    mem_iUnion.mpr ⟨w, fun r _ => stateClose_self (hr_pos w) (w r)⟩
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover U_cov hU_open hcov
  by_cases hFe : F.Nonempty
  · set ρ : ℝ := F.inf' hFe r_w
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hFe).mpr fun u _ => hr_pos u
    refine ⟨ρ, hρ_pos, fun w w' hw hw' => ?_⟩
    have hwK : w ∈ K := fun r _ => ⟨abs_le.mp (hw r), mem_univ _⟩
    obtain ⟨u, huF, hwu⟩ := mem_iUnion₂.mp (hF_cov hwK)
    have hρ_le : ρ ≤ r_w u := Finset.inf'_le r_w huF
    have h1 : |φ w - φ u| < η / 2 :=
      hr_bd u w fun r => stateClose_mono (by linarith [hr_pos u]) (hwu r (mem_univ r))
    have h2 : |φ w' - φ u| < η / 2 :=
      hr_bd u w' fun r => stateClose_mono (by linarith) (stateClose_trans (hw' r) (hwu r (mem_univ r)))
    have htri := abs_add_le (φ w' - φ u) (φ u - φ w)
    rw [sub_add_sub_cancel, abs_sub_comm (φ u) (φ w)] at htri
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    refine ⟨1, zero_lt_one, fun w _ hw _ => ?_⟩
    have hwK : w ∈ K := fun r _ => ⟨abs_le.mp (hw r), mem_univ _⟩
    have := hF_cov hwK; simp [hFe] at this

/-! ## 2. Uniform one-step and multi-step fast-coordinate propagation -/

/-- Purely algebraic 5-term bound for the one-step radian angle error in `oneStep_fastLift_stateClose_ev`. -/
private lemma q1_angle_error_lt {h s₀ x₀ x₁ w₀ w₁ x_out d₀ d₁ c₀ α D_i δ ε η D_max M_del c_exp : ℝ}
    {m_step : ℤ}
    (hh_pos : 0 < h) (hδ : 0 < δ) (_hε : 0 < ε) (hη_pos : 0 < η)
    (hs₀_eq : s₀ = h * w₀) (hs₀_ge : δ ≤ |s₀|)
    (hsgn_w₀ : (0 < w₀) ↔ (0 < s₀)) (hsgn_w₁ : (0 < w₁) ↔ (0 < s₀))
    (hx₁_eq : x₁ + (m_step : ℝ) = x_out + d₁)
    (hx_err : |x_out - x₀| < η)
    (hw_err : |w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))| < η)
    (hdw_bd : |w₁ - w₀| ≤ D_max + 1)
    (hh_D : h * (D_max + 1) < δ / 2)
    (hη1 : η ≤ ε / (16 * Real.pi)) (hη2 : η ≤ ε * δ / (16 * Real.pi))
    (hα2 : |α - D_i| < ε * δ / (16 * Real.pi))
    (hd0 : |d₀ - (c₀ + h⁻¹ * Real.log |w₀|)| ≤ M_del * Real.exp (-c_exp / h))
    (hd1 : |d₁ - (c₀ + h⁻¹ * Real.log |w₁|)| ≤ M_del * Real.exp (-c_exp / h))
    (hexp_bd : 4 * Real.pi * M_del * Real.exp (-c_exp / h) < ε / 4)
    (hquad_bd : 4 * Real.pi * h * (D_max + 1) ^ 2 / δ ^ 2 < ε / 4) :
    let sh : ℝ := if s₀ < 0 then (1 / 2 : ℝ) else 0
    let q₀_r : ℝ := 2 * Real.pi * (x₀ + sh)
    let p₀_r : ℝ := q₀_r - 2 * Real.pi * d₀
    let q₁_r : ℝ := 2 * Real.pi * (x₁ + sh)
    dist (q₁_r : SmallParameterStandardMap.RadianCircle)
      ((q₀_r : SmallParameterStandardMap.RadianCircle) + (q₀_r : SmallParameterStandardMap.RadianCircle) - (p₀_r : SmallParameterStandardMap.RadianCircle) +
        ((2 * Real.pi * (D_i / |s₀|) * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) : ℝ) :
          SmallParameterStandardMap.RadianCircle)) < ε := by
  intro sh q₀_r p₀_r q₁_r
  have hs₀_ne : s₀ ≠ 0 := fun h0 => by simp [h0] at hs₀_ge; linarith
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hs₀_ne (by rw [hs₀_eq, h0, mul_zero])
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    have h1 : |s₀| = h * |w₁ - w₀| := by rw [h0, zero_sub, abs_neg, ← abs_of_pos hh_pos, ← abs_mul, ← hs₀_eq]
    have h2 : h * |w₁ - w₀| ≤ h * (D_max + 1) := mul_le_mul_of_nonneg_left hdw_bd hh_pos.le
    linarith
  have hsin_eq : Real.sin (2 * Real.pi * x₀) / s₀ = SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) / |s₀| := by
    rw [sineRad_coe]; dsimp [q₀_r, sh]
    rcases lt_or_gt_of_ne hs₀_ne with hsn | hsp
    · simp only [hsn, ↓reduceIte, abs_of_neg hsn]
      rw [show 2 * Real.pi * (x₀ + 1 / 2) = 2 * Real.pi * x₀ + Real.pi by ring, Real.sin_add_pi, neg_div_neg_eq]
    · simp only [not_lt.mpr hsp.le, ↓reduceIte, add_zero, abs_of_pos hsp]
  have htarget_eq :
      ((q₀_r : SmallParameterStandardMap.RadianCircle) + (q₀_r : SmallParameterStandardMap.RadianCircle) - (p₀_r : SmallParameterStandardMap.RadianCircle) +
        ((2 * Real.pi * (D_i / |s₀|) * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) : ℝ) : SmallParameterStandardMap.RadianCircle)) =
      (((2 * q₀_r - p₀_r + 2 * Real.pi * (D_i / |s₀|) * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) : ℝ) :
        SmallParameterStandardMap.RadianCircle)) := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
    congr 1; ring
  rw [htarget_eq]
  refine (dist_radianCircle_le_abs_add_int q₁_r _ m_step).trans_lt ?_
  have hdiff_q : q₁_r + (m_step : ℝ) * (2 * Real.pi) -
      (2 * q₀_r - p₀_r + 2 * Real.pi * (D_i / |s₀|) * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle)) =
      2 * Real.pi * (x_out - x₀) +
      2 * Real.pi * ((d₁ - d₀) - h⁻¹ * Real.log (1 + h * (w₁ - w₀) / s₀)) +
      2 * Real.pi * (h⁻¹ * (Real.log (1 + h * (w₁ - w₀) / s₀) - h * (w₁ - w₀) / s₀)) +
      2 * Real.pi * ((w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))) / s₀) +
      2 * Real.pi * ((α - D_i) * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) / |s₀|) := by
    have h1 : q₁_r + (m_step : ℝ) * (2 * Real.pi) = 2 * Real.pi * (x_out + d₁ + sh) := by
      calc q₁_r + (m_step : ℝ) * (2 * Real.pi) = 2 * Real.pi * ((x₁ + (m_step : ℝ)) + sh) := by dsimp [q₁_r]; ring
        _ = 2 * Real.pi * (x_out + d₁ + sh) := by rw [hx₁_eq]
    have h2 : 2 * q₀_r - p₀_r = 2 * Real.pi * (x₀ + sh + d₀) := by dsimp [q₀_r, p₀_r]; ring
    have h3 : h⁻¹ * (h * (w₁ - w₀) / s₀) = (w₁ - w₀) / s₀ := by field_simp [hh_pos.ne']
    have h4 : α * Real.sin (2 * Real.pi * x₀) / s₀ = α * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) / |s₀| := by
      rw [mul_div_assoc, hsin_eq, mul_div_assoc]
    rw [h1, h2, mul_sub h⁻¹, h3]
    have h5 : (w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))) / s₀ =
        (w₁ - w₀) / s₀ - α * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) / |s₀| := by
      rw [← h4, ← sub_div]; congr 1; ring
    rw [h5]; ring
  rw [hdiff_q]
  have ht1 : |2 * Real.pi * (x_out - x₀)| < ε / 8 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    calc 2 * Real.pi * |x_out - x₀| < 2 * Real.pi * η := mul_lt_mul_of_pos_left hx_err Real.two_pi_pos
      _ ≤ 2 * Real.pi * (ε / (16 * Real.pi)) := mul_le_mul_of_nonneg_left hη1 Real.two_pi_pos.le
      _ = ε / 8 := by field_simp [Real.pi_pos.ne']; ring
  have hlog_id : Real.log |w₁| - Real.log |w₀| = Real.log (1 + h * (w₁ - w₀) / s₀) := by
    rw [← Real.log_div (abs_pos.mpr hw₁_ne).ne' (abs_pos.mpr hw₀_ne).ne']
    congr 1
    have hrat : |w₁| / |w₀| = w₁ / w₀ := by
      rcases lt_or_gt_of_ne hs₀_ne with hsn | hsp
      · have hw₀n : w₀ < 0 := lt_of_le_of_ne (not_lt.mp fun h => absurd (hsgn_w₀.mp h) (not_lt.mpr hsn.le)) hw₀_ne
        have hw₁n : w₁ < 0 := lt_of_le_of_ne (not_lt.mp fun h => absurd (hsgn_w₁.mp h) (not_lt.mpr hsn.le)) hw₁_ne
        rw [abs_of_neg hw₁n, abs_of_neg hw₀n, neg_div_neg_eq]
      · rw [abs_of_pos (hsgn_w₁.mpr hsp), abs_of_pos (hsgn_w₀.mpr hsp)]
    rw [hrat, hs₀_eq]; field_simp [hh_pos.ne', hw₀_ne]; ring
  have ht2 : |2 * Real.pi * ((d₁ - d₀) - h⁻¹ * Real.log (1 + h * (w₁ - w₀) / s₀))| < ε / 4 := by
    have hsub_d : (d₁ - d₀) - h⁻¹ * Real.log (1 + h * (w₁ - w₀) / s₀) =
        (d₁ - (c₀ + h⁻¹ * Real.log |w₁|)) - (d₀ - (c₀ + h⁻¹ * Real.log |w₀|)) := by
      rw [← hlog_id]; ring
    rw [hsub_d, abs_mul, abs_of_pos Real.two_pi_pos]
    have habs := abs_sub_le (d₁ - (c₀ + h⁻¹ * Real.log |w₁|)) 0 (d₀ - (c₀ + h⁻¹ * Real.log |w₀|))
    simp only [sub_zero, zero_sub, abs_neg] at habs
    have h2m : 2 * Real.pi * (2 * (M_del * Real.exp (-c_exp / h))) = 4 * Real.pi * M_del * Real.exp (-c_exp / h) := by ring
    nlinarith [Real.two_pi_pos, hexp_bd]
  have ht3 : |2 * Real.pi * (h⁻¹ * (Real.log (1 + h * (w₁ - w₀) / s₀) - h * (w₁ - w₀) / s₀))| < ε / 4 := by
    set u : ℝ := h * (w₁ - w₀) / s₀
    have hu_le : |u| ≤ 1 / 2 := by
      dsimp [u]; rw [abs_div, abs_mul, abs_of_pos hh_pos, div_le_iff₀ (abs_pos.mpr hs₀_ne)]
      have h1 : h * |w₁ - w₀| < δ / 2 := (mul_le_mul_of_nonneg_left hdw_bd hh_pos.le).trans_lt hh_D
      linarith
    have hlog_u := abs_log_one_add_sub_le hu_le
    rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
    have hu2_le : h⁻¹ * (2 * u ^ 2) ≤ 2 * h * (D_max + 1) ^ 2 / δ ^ 2 := by
      dsimp [u]
      have h1 : h⁻¹ * (2 * (h * (w₁ - w₀) / s₀) ^ 2) = 2 * h * (w₁ - w₀) ^ 2 / s₀ ^ 2 := by
        field_simp [hh_pos.ne', hs₀_ne]
      rw [h1]
      have hnum : (w₁ - w₀) ^ 2 ≤ (D_max + 1) ^ 2 := by
        rw [← sq_abs (w₁ - w₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hdw_bd 2
      have hden : δ ^ 2 ≤ s₀ ^ 2 := by
        rw [← sq_abs s₀]; exact pow_le_pow_left₀ hδ.le hs₀_ge 2
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity) hden
    have hmul_le : 2 * Real.pi * (h⁻¹ * |Real.log (1 + u) - u|) ≤ 4 * Real.pi * h * (D_max + 1) ^ 2 / δ ^ 2 := by
      calc 2 * Real.pi * (h⁻¹ * |Real.log (1 + u) - u|)
          ≤ 2 * Real.pi * (h⁻¹ * (2 * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_u (by positivity)) Real.two_pi_pos.le
        _ ≤ 2 * Real.pi * (2 * h * (D_max + 1) ^ 2 / δ ^ 2) :=
            mul_le_mul_of_nonneg_left hu2_le Real.two_pi_pos.le
        _ = 4 * Real.pi * h * (D_max + 1) ^ 2 / δ ^ 2 := by ring
    exact hmul_le.trans_lt hquad_bd
  have ht4 : |2 * Real.pi * ((w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))) / s₀)| < ε / 8 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_div]
    have hdiv_lt : |w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))| / |s₀| < η / δ := by
      calc |w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))| / |s₀|
          < η / |s₀| := div_lt_div_of_pos_right hw_err (abs_pos.mpr hs₀_ne)
        _ ≤ η / δ := div_le_div_of_nonneg_left hη_pos.le hδ hs₀_ge
    calc 2 * Real.pi * (|w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))| / |s₀|)
        < 2 * Real.pi * (η / δ) := mul_lt_mul_of_pos_left hdiv_lt Real.two_pi_pos
      _ ≤ 2 * Real.pi * (ε * δ / (16 * Real.pi) / δ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hη2 hδ.le) Real.two_pi_pos.le
      _ = ε / 8 := by field_simp [Real.pi_pos.ne', hδ.ne']; ring
  have ht5 : |2 * Real.pi * ((α - D_i) * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) / |s₀|)| < ε / 8 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_div, abs_mul, abs_abs, sineRad_coe]
    have hnum : |α - D_i| * |Real.sin q₀_r| < ε * δ / (16 * Real.pi) :=
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_lt (by simpa using hα2)
    calc 2 * Real.pi * (|α - D_i| * |Real.sin q₀_r| / |s₀|)
        < 2 * Real.pi * ((ε * δ / (16 * Real.pi)) / |s₀|) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hnum (abs_pos.mpr hs₀_ne)) Real.two_pi_pos
      _ ≤ 2 * Real.pi * ((ε * δ / (16 * Real.pi)) / δ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hδ hs₀_ge) Real.two_pi_pos.le
      _ = ε / 8 := by field_simp [Real.pi_pos.ne', hδ.ne']; ring
  have hab1 := abs_add_le
    (2 * Real.pi * (x_out - x₀) +
      2 * Real.pi * ((d₁ - d₀) - h⁻¹ * Real.log (1 + h * (w₁ - w₀) / s₀)) +
      2 * Real.pi * (h⁻¹ * (Real.log (1 + h * (w₁ - w₀) / s₀) - h * (w₁ - w₀) / s₀)) +
      2 * Real.pi * ((w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))) / s₀))
    (2 * Real.pi * ((α - D_i) * SmallParameterStandardMap.sineRad (q₀_r : SmallParameterStandardMap.RadianCircle) / |s₀|))
  have hab2 := abs_add_le
    (2 * Real.pi * (x_out - x₀) +
      2 * Real.pi * ((d₁ - d₀) - h⁻¹ * Real.log (1 + h * (w₁ - w₀) / s₀)) +
      2 * Real.pi * (h⁻¹ * (Real.log (1 + h * (w₁ - w₀) / s₀) - h * (w₁ - w₀) / s₀)))
    (2 * Real.pi * ((w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))) / s₀))
  have hab3 := abs_add_le
    (2 * Real.pi * (x_out - x₀) +
      2 * Real.pi * ((d₁ - d₀) - h⁻¹ * Real.log (1 + h * (w₁ - w₀) / s₀)))
    (2 * Real.pi * (h⁻¹ * (Real.log (1 + h * (w₁ - w₀) / s₀) - h * (w₁ - w₀) / s₀)))
  have hab4 := abs_add_le
    (2 * Real.pi * (x_out - x₀))
    (2 * Real.pi * ((d₁ - d₀) - h⁻¹ * Real.log (1 + h * (w₁ - w₀) / s₀)))
  linarith

/-- Uniform one-step convergence of `fastLift k (R z)` to `limitingMap D_+ D_- (fastLift k z)`
on `{ z ∈ goodCarrier k | δ ≤ |s| ≤ B_s }`. -/
lemma oneStep_fastLift_stateClose_ev {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    {D_plus D_minus : ℝ}
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {δ B_s ε : ℝ} (hδ : 0 < δ) (hBs : δ ≤ B_s) (hBsC : B_s < (3 / 2 : ℝ) * C) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ z ∈ pre.goodCarrier (ks n),
        let s₀ := (pre.sec (ks n)).action (h_mult (ks n)) z
        δ ≤ |s₀| → |s₀| ≤ B_s →
        stateClose ε (pre.fastLift (ks n) ((pre.sec (ks n)).returnMap z))
          (SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) z)) := by
  have hC0 : 0 < C := by linarith
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
  have hKt : Tendsto (fun n => SmallParameterStandardMap.K (ks n)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K, Function.comp_def] using (hc.tendsto 0).comp hks_zero
    · exact Eventually.of_forall fun n => mul_pos Real.two_pi_pos (hks_pos n)
  have hh_zero : Tendsto (fun n => Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n))) atTop (𝓝 0) :=
    Splitting.R01.tendsto_hSaddle_zero.comp hKt
  obtain ⟨c_delay, c_exp, M_del, hc_exp, hMdel, hgerms_ev⟩ := pre.analytic_germs
  set D_max : ℝ := max |D_plus| |D_minus| + 2
  have hDmax_pos : 0 < D_max := by dsimp [D_max]; positivity
  -- Choose `η > 0` small enough for the kick-map error
  set η : ℝ := min (1 / 2) (min (ε / (16 * Real.pi)) (ε * δ / (16 * Real.pi)))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hkick_ev := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
    (L := 0) le_rfl (B_s := 2 * C) (by linarith) η hη_pos
  have hslope_close : ∀ᶠ n in atTop,
      |SmallParameterStandardMap.normSlope d_plus b (ks n) - D_plus| < min 1 (ε * δ / (16 * Real.pi)) ∧
      |SmallParameterStandardMap.normSlope d_minus b (ks n) - D_minus| < min 1 (ε * δ / (16 * Real.pi)) := by
    have hrad_pos : (0 : ℝ) < min 1 (ε * δ / (16 * Real.pi)) := lt_min zero_lt_one (by positivity)
    have h1 := hDp.eventually (Metric.ball_mem_nhds D_plus hrad_pos)
    have h2 := hDm.eventually (Metric.ball_mem_nhds D_minus hrad_pos)
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hn1,
      by simpa [Metric.mem_ball, Real.dist_eq] using hn2⟩
  have hsmall_h : ∀ᶠ n in atTop,
      let h := Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n))
      0 < h ∧
      h * (D_max + 1) < min (δ / 2) (min ε ((2 * C - B_s) / 2)) ∧
      4 * Real.pi * M_del * Real.exp (-c_exp / h) < ε / 4 ∧
      4 * Real.pi * h * (D_max + 1) ^ 2 / δ ^ 2 < ε / 4 := by
    have hexp : Tendsto (fun n => 4 * Real.pi * M_del *
        Real.exp (-c_exp / Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)))) atTop (𝓝 0) := by
      have hhs_gt : Tendsto (fun n => Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n))) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_zero ?_
        filter_upwards [hks_gt.eventually hkick_ev] with n hn
        exact (pack.hSaddle_bds hn.1 (hn.2.1.trans loc.hK₀'_le)).1
      have hinv : Tendsto (fun h : ℝ => c_exp / h) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop hc_exp tendsto_inv_nhdsGT_zero
      have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv).comp hhs_gt).const_mul (4 * Real.pi * M_del)
      rw [mul_zero] at h1
      exact h1.congr fun n => by simp [Function.comp_apply, neg_div]
    have h1 := (hh_zero.mul_const (D_max + 1)).eventually
      (Iio_mem_nhds (show (0 : ℝ) * (D_max + 1) < min (δ / 2) (min ε ((2 * C - B_s) / 2)) by
        rw [zero_mul]; exact lt_min (by positivity) (lt_min hε (by linarith))))
    have h2 := hexp.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
    have h3 := (((hh_zero.const_mul (4 * Real.pi)).mul_const ((D_max + 1) ^ 2)).div_const (δ ^ 2)).eventually
      (Iio_mem_nhds (show 4 * Real.pi * 0 * (D_max + 1) ^ 2 / δ ^ 2 < ε / 4 by
        rw [mul_zero, zero_mul, zero_div]; positivity))
    filter_upwards [hks_gt.eventually hkick_ev, h1, h2, h3] with n hk h1n h2n h3n
    exact ⟨(pack.hSaddle_bds hk.1 (hk.2.1.trans loc.hK₀'_le)).1, h1n, h2n, h3n⟩
  filter_upwards [hks_gt.eventually hkick_ev, hks_gt.eventually pre.good_return_step,
    hks_gt.eventually pre.delay_eq_delayReal, hks_gt.eventually hgerms_ev,
    hslope_close, hsmall_h] with n hkick hstep hdel_real hgerms hsl hsm
  obtain ⟨_, _, hhm, _, _, _, hkick_i⟩ := hkick
  obtain ⟨_, hdel_asymp, hcyl_im, _, _, hgood_all⟩ := hgerms
  obtain ⟨hDp_cl, hDm_cl⟩ := hsl
  obtain ⟨hh_pos, hh_D, hexp_bd, hquad_bd⟩ := hsm
  set k := ks n
  set K := SmallParameterStandardMap.K k
  set h := Splitting.R01.hSaddle K
  intro z hz
  dsimp only
  intro hs₀_ge hs₀_le
  set s₀ : ℝ := (pre.sec k).action (h_mult k) z
  set x₀ : ℝ := pre.phaseLift k z
  set w₀ : ℝ := (pre.sec k).energy z
  set i₀ : Bool := (pre.sec k).sheet z
  set z₁ : SmallParameterStandardMap.Torus := (pre.sec k).returnMap z
  set s₁ : ℝ := (pre.sec k).action (h_mult k) z₁
  set x₁ : ℝ := pre.phaseLift k z₁
  set w₁ : ℝ := (pre.sec k).energy z₁
  set i₁ : Bool := (pre.sec k).sheet z₁
  have hs₀_eq : s₀ = h * w₀ := by dsimp [s₀, SmallParameterStandardMap.ReturnSection.action, w₀]; rw [hhm]
  have hs₁_eq : s₁ = h * w₁ := by dsimp [s₁, SmallParameterStandardMap.ReturnSection.action, w₁]; rw [hhm]
  have hs₀_ne : s₀ ≠ 0 := fun h0 => by simp [h0] at hs₀_ge; linarith
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hs₀_ne (by rw [hs₀_eq, h0, mul_zero])
  have hstep_z := hstep z hz
  set w_out := kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k) ((x₀ : ℂ), (w₀ : ℂ))
  have hw₁_eq : w_out.2.re = w₁ := hstep_z.1
  have hi₁_eq : i₁ = if 0 < w₁ then i₀ else !i₀ := by rw [← hw₁_eq]; exact hstep_z.2.1
  -- Apply `kickMap_holo_asymp` at `(x₀, w₀)`
  have hkick_z := (hkick_i i₀).2 ((x₀ : ℂ), (w₀ : ℂ)) (by simp) (by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, ← hs₀_eq]; linarith)
  set α : ℝ := SmallParameterStandardMap.normSlope (if i₀ then d_plus else d_minus) b k
  set D_i : ℝ := SmallParameterStandardMap.sheetD D_plus D_minus i₀
  have hα_close : |α - D_i| < min 1 (ε * δ / (16 * Real.pi)) := by
    cases hi₀ : i₀
    · simp only [α, D_i, SmallParameterStandardMap.sheetD, hi₀, Bool.false_eq_true, ↓reduceIte]; exact hDm_cl
    · simp only [α, D_i, SmallParameterStandardMap.sheetD, hi₀, ↓reduceIte]; exact hDp_cl
  have hα_bd : |α| ≤ D_max := by
    have hD_le : |D_i| ≤ max |D_plus| |D_minus| := by
      cases hi₀ : i₀ <;> simp [D_i, SmallParameterStandardMap.sheetD, hi₀]
    have := abs_sub_abs_le_abs_sub α D_i
    have h1 : |α - D_i| < 1 := hα_close.trans_le (min_le_left _ _)
    dsimp [D_max]; linarith
  have hx_err : |w_out.1.re - x₀| < η := by
    have h1 := hkick_z.2.2.2.1
    have h2 : |w_out.1.re - x₀| ≤ ‖w_out.1 - (x₀ : ℂ)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w_out.1 - (x₀ : ℂ))
    exact h2.trans_lt h1
  have hw_err : |w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))| < η := by
    have h1 := hkick_z.2.2.2.2
    have hre : (w_out.2 - ((w₀ : ℂ) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ)))).re =
        w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀)) := by
      rw [Complex.sub_re, hw₁_eq, Complex.add_re, Complex.ofReal_re,
        show (2 : ℂ) * (Real.pi : ℂ) * (x₀ : ℂ) = ((2 * Real.pi * x₀ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : |w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))| ≤
        ‖w_out.2 - ((w₀ : ℂ) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ)))‖ := by
      rw [← hre]; exact Complex.abs_re_le_norm _
    exact h2.trans_lt h1
  have hdw_bd : |w₁ - w₀| ≤ D_max + 1 := by
    have h1 : w₁ - w₀ = (w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))) + α * Real.sin (2 * Real.pi * x₀) := by ring
    rw [h1]
    have h2 := abs_add_le (w₁ - (w₀ + α * Real.sin (2 * Real.pi * x₀))) (α * Real.sin (2 * Real.pi * x₀))
    have h3 : |α * Real.sin (2 * Real.pi * x₀)| ≤ D_max := by
      rw [abs_mul]
      calc |α| * |Real.sin (2 * Real.pi * x₀)| ≤ D_max * 1 :=
            mul_le_mul hα_bd (Real.abs_sin_le_one _) (abs_nonneg _) hDmax_pos.le
        _ = D_max := mul_one _
    have hη1 : η ≤ 1 / 2 := min_le_left _ _
    linarith
  have hds_bd : |s₁ - s₀| < min (δ / 2) (min ε ((2 * C - B_s) / 2)) := by
    rw [hs₁_eq, hs₀_eq, ← mul_sub, abs_mul, abs_of_pos hh_pos]
    exact (mul_le_mul_of_nonneg_left hdw_bd hh_pos.le).trans_lt hh_D
  have hs₁_lt_2C : |h_mult k * w₁| < 2 * C := by
    rw [hhm, ← hs₁_eq]
    have := abs_sub_abs_le_abs_sub s₁ s₀
    have h1 : |s₁ - s₀| < (2 * C - B_s) / 2 := hds_bd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hs₁_ge_half : δ / 2 < |s₁| := by
    have := abs_sub_abs_le_abs_sub s₀ s₁
    rw [abs_sub_comm] at this
    have h1 : |s₁ - s₀| < δ / 2 := hds_bd.trans_le (min_le_left _ _)
    linarith
  have hs₁_ne : s₁ ≠ 0 := fun h0 => by simp [h0] at hs₁_ge_half; linarith
  have hw₁_ne : w₁ ≠ 0 := fun h0 => hs₁_ne (by rw [hs₁_eq, h0, mul_zero])
  have hsgn_s : (0 < s₁) ↔ (0 < s₀) := by
    have h1 : |s₁ - s₀| < δ / 2 := hds_bd.trans_le (min_le_left _ _)
    have hdiff := abs_lt.mp h1
    rcases lt_or_gt_of_ne hs₀_ne with hsn | hsp
    · rw [abs_of_neg hsn] at hs₀_ge; constructor <;> intro h <;> linarith
    · rw [abs_of_pos hsp] at hs₀_ge; constructor <;> intro h <;> linarith
  have hsgn_neg : (s₁ < 0) ↔ (s₀ < 0) := by
    rcases lt_or_gt_of_ne hs₀_ne with hsn | hsp
    · have hs₁n : s₁ < 0 := lt_of_le_of_ne (not_lt.mp fun h => absurd (hsgn_s.mp h) (not_lt.mpr hsn.le)) hs₁_ne
      simp [hsn, hs₁n]
    · have hs₁p : 0 < s₁ := hsgn_s.mpr hsp
      simp [not_lt.mpr hsp.le, not_lt.mpr hs₁p.le]
  have hsgn_w₀ : (0 < w₀) ↔ (0 < s₀) := by rw [hs₀_eq]; exact (mul_pos_iff_of_pos_left hh_pos).symm
  have hsgn_w₁ : (0 < w₁) ↔ (0 < s₀) := by rw [← hsgn_s, hs₁_eq]; exact (mul_pos_iff_of_pos_left hh_pos).symm
  -- Exact sheet match
  have hsheet_eq : i₁ = if 0 < s₀ then i₀ else !i₀ := by rw [hi₁_eq]; simp only [hsgn_w₁]
  -- Extract `x₁ + m_step = w_out.1.re + pre.delay k i₀ w₁` and `pre.delay k i₁ w₁ = pre.delay k i₀ w₁`
  have hgood_z := hgood_all z hz
  obtain ⟨m_step, hm_step⟩ := hgood_z.2.2.2.2.2.2.2.2.1
  rw [pre.sectionLiftStep_eq] at hm_step
  have hstep_re : w_out.1.re + (delayHolo pack ρ₂_s loc K (b k) i₀ w_out.2).re = x₁ + (m_step : ℝ) := by
    have h1 := congrArg (fun p : ℂ × ℂ => p.1.re) hm_step
    simpa [sectionLiftStep, delayMap, w_out, x₁] using h1
  have hw_out2_im : w_out.2.im = 0 := by
    have h1 := (hcyl_im i₀ x₀ w₀ (by rw [hhm, ← hs₀_eq]; linarith)).1
    rw [pre.sectionLiftStep_eq] at h1
    simpa [sectionLiftStep, delayMap, w_out] using h1
  have hw_out2_eq : w_out.2 = (w₁ : ℂ) := Complex.ext hw₁_eq hw_out2_im
  have hdel_symm : pre.delay k i₁ w₁ = pre.delay k i₀ w₁ := by
    rw [hdel_real i₁ w₁ hw₁_ne hs₁_lt_2C, hdel_real i₀ w₁ hw₁_ne hs₁_lt_2C]
    dsimp [delayReal]
    have hsym := delayHolo_symm pack ρ₂_s loc K (b k) i₀ (w := (w₁ : ℂ))
    simp only [Complex.ofReal_re, ← hi₁_eq] at hsym
    exact congrArg Complex.re hsym
  have hdel_w₁_eq : (delayHolo pack ρ₂_s loc K (b k) i₀ w_out.2).re = pre.delay k i₀ w₁ := by
    rw [hw_out2_eq, hdel_real i₀ w₁ hw₁_ne hs₁_lt_2C]; rfl
  have hx₁_eq : x₁ + (m_step : ℝ) = w_out.1.re + pre.delay k i₀ w₁ := by
    rw [← hdel_w₁_eq, hstep_re]
  -- Now compare `fastLift k z₁` and `limitingMap D_+ D_- (fastLift k z)`
  change stateClose ε (pre.fastLift k z₁) (SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift k z))
  dsimp only [PreLimitReturnGeom.fastLift, SmallParameterStandardMap.limitingMap]
  have hs₀_ne' : (pre.sec k).action (h_mult k) z ≠ 0 := hs₀_ne
  simp only [hs₀_ne', ↓reduceIte]
  refine ⟨hds_bd.trans_le ((min_le_right _ _).trans (min_le_left _ _)), hsheet_eq, ?_, ?_⟩
  · -- `q₁` component: delegate to `q1_angle_error_lt`
    set sh : ℝ := if s₀ < 0 then (1 / 2 : ℝ) else 0
    have hsh₁ : (if s₁ < 0 then (1 / 2 : ℝ) else 0) = sh := by dsimp [sh]; simp only [hsgn_neg]
    rw [hsh₁]
    have hd1 := hdel_asymp i₀ w₁ hw₁_ne hs₁_lt_2C
    have hd0 := hdel_asymp i₀ w₀ hw₀_ne (by rw [hhm, ← hs₀_eq]; linarith)
    dsimp only at hd1 hd0
    simp only [hsgn_w₁, hsgn_w₀, hhm] at hd1 hd0
    exact q1_angle_error_lt hh_pos hδ hε hη_pos hs₀_eq hs₀_ge hsgn_w₀ hsgn_w₁ hx₁_eq hx_err hw_err
      hdw_bd (hh_D.trans_le (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) (hα_close.trans_le (min_le_right _ _))
      hd0 hd1 hexp_bd hquad_bd
  · -- `p₁` component: compare `2π (x₁ + sh - delay(i₁, w₁))` vs `2π (x₀ + sh)`
    set sh : ℝ := if s₀ < 0 then (1 / 2 : ℝ) else 0
    have hsh₁ : (if s₁ < 0 then (1 / 2 : ℝ) else 0) = sh := by dsimp [sh]; simp only [hsgn_neg]
    rw [hsh₁, hdel_symm]
    refine (dist_radianCircle_le_abs_add_int _ _ m_step).trans_lt ?_
    have hdiff_p : (2 * Real.pi * (x₁ + sh) - 2 * Real.pi * pre.delay k i₀ w₁) + (m_step : ℝ) * (2 * Real.pi) -
        2 * Real.pi * (x₀ + sh) = 2 * Real.pi * (w_out.1.re - x₀) := by
      calc (2 * Real.pi * (x₁ + sh) - 2 * Real.pi * pre.delay k i₀ w₁) + (m_step : ℝ) * (2 * Real.pi) -
            2 * Real.pi * (x₀ + sh)
          = 2 * Real.pi * ((x₁ + (m_step : ℝ)) - pre.delay k i₀ w₁ - x₀) := by ring
        _ = 2 * Real.pi * (w_out.1.re - x₀) := by rw [hx₁_eq]; ring
    rw [hdiff_p, abs_mul, abs_of_pos Real.two_pi_pos]
    have hη1 : η ≤ ε / (16 * Real.pi) := (min_le_right _ _).trans (min_le_left _ _)
    calc 2 * Real.pi * |w_out.1.re - x₀| < 2 * Real.pi * η := mul_lt_mul_of_pos_left hx_err Real.two_pi_pos
      _ ≤ 2 * Real.pi * (ε / (16 * Real.pi)) := mul_le_mul_of_nonneg_left hη1 Real.two_pi_pos.le
      _ = ε / 8 := by field_simp [Real.pi_pos.ne']; ring
      _ < ε := by linarith

/-- Uniform `m`-step fast-coordinate propagation on `{ z ∈ goodCarrier k | δ ≤ |s| ≤ C + 1 }`. -/
lemma multiStep_fastLift_stateClose_ev {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    {D_plus D_minus : ℝ}
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hC4 : 4 ≤ C) :
    ∀ (m : ℕ) {δ ε : ℝ}, 0 < δ → δ ≤ C / 2 → 0 < ε →
      ∀ᶠ n in atTop,
        ∀ z ∈ pre.goodCarrier (ks n),
          δ ≤ |(pre.sec (ks n)).action (h_mult (ks n)) z| →
          |(pre.sec (ks n)).action (h_mult (ks n)) z| ≤ C + 1 →
          ∀ r : ℕ, r ≤ m →
            ((pre.sec (ks n)).returnMap)^[r] z ∈ pre.goodCarrier (ks n) ∧
            stateClose ε (pre.fastLift (ks n) (((pre.sec (ks n)).returnMap)^[r] z))
              ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] (pre.fastLift (ks n) z)) := by
  intro m
  induction m with
  | zero =>
      intro δ ε _ _ hε
      refine Eventually.of_forall fun n z hz _ _ r hr => ?_
      rcases Nat.le_zero.mp hr with rfl
      exact ⟨hz, stateClose_self hε _⟩
  | succ m ih =>
      intro δ ε hδ hδC hε
      have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
      obtain ⟨_, _, _, _, _, hgerms_ev⟩ := pre.analytic_germs
      set L : ℝ := 3 + 2 * Real.pi * max |D_plus| |D_minus| * (δ⁻¹ + 2 * δ⁻¹ ^ 2)
      have hL_pos : 0 < L := by dsimp [L]; positivity
      set ε₁ : ℝ := min (min (δ / 2) (1 / 2)) (min (ε / (2 * L)) (ε / 2))
      have hε₁_pos : 0 < ε₁ := lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
      have hih := ih hδ hδC hε₁_pos
      have h1step := oneStep_fastLift_stateClose_ev hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
        hks_pos hks_zero hDp hDm (δ := δ / 2) (B_s := C + 3 / 2) (ε := ε / 2)
        (by positivity) (by linarith) (by linarith) (half_pos hε)
      filter_upwards [hih, h1step, hks_gt.eventually hgerms_ev] with n hih_n h1_n hgm_n
      intro z hz hs_ge hs_le r hr
      rcases Nat.lt_or_eq_of_le hr with hlt | rfl
      · obtain ⟨hgc, hcl⟩ := hih_n z hz hs_ge hs_le r (Nat.lt_succ_iff.mp hlt)
        exact ⟨hgc, stateClose_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))) hcl⟩
      · obtain ⟨hgc_m, hcl_m⟩ := hih_n z hz hs_ge hs_le m le_rfl
        set zm := ((pre.sec (ks n)).returnMap)^[m] z
        have hgc_succ : (pre.sec (ks n)).returnMap zm ∈ pre.goodCarrier (ks n) :=
          (hgm_n.2.2.2.2.2 zm hgc_m).1
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨hgc_succ, ?_⟩
        -- Compare `s(zm)` with `s(z)` via `hcl_m`
        have hs_m_eq : ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[m] (pre.fastLift (ks n) z)).1 =
            (pre.sec (ks n)).action (h_mult (ks n)) z := limitingMap_iter_fst D_plus D_minus _ m
        have hs_m_diff : |(pre.sec (ks n)).action (h_mult (ks n)) zm -
            (pre.sec (ks n)).action (h_mult (ks n)) z| < ε₁ := by
          have hcl1 := hcl_m.1
          rw [hs_m_eq] at hcl1
          exact hcl1
        have hs_m_ge : δ / 2 ≤ |(pre.sec (ks n)).action (h_mult (ks n)) zm| := by
          have := abs_sub_abs_le_abs_sub ((pre.sec (ks n)).action (h_mult (ks n)) z)
            ((pre.sec (ks n)).action (h_mult (ks n)) zm)
          rw [abs_sub_comm] at this
          have h1 : ε₁ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have hs_m_le : |(pre.sec (ks n)).action (h_mult (ks n)) zm| ≤ C + 3 / 2 := by
          have := abs_sub_abs_le_abs_sub ((pre.sec (ks n)).action (h_mult (ks n)) zm)
            ((pre.sec (ks n)).action (h_mult (ks n)) z)
          have h1 : ε₁ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        have hstep1 := h1_n zm hgc_m hs_m_ge hs_m_le
        have hlip := stateClose_limitingMap D_plus D_minus hδ hε₁_pos
          ((min_le_left _ _).trans (min_le_left _ _))
          (by rw [hs_m_eq]; exact hs_ge) (stateClose_symm hcl_m)
        have hLε₁ : L * ε₁ ≤ ε / 2 := by
          have hle : ε₁ ≤ ε / (2 * L) := (min_le_right _ _).trans (min_le_left _ _)
          calc L * ε₁ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left hle hL_pos.le
            _ = ε / 2 := by field_simp [hL_pos.ne']
        have htri := stateClose_trans hstep1 (stateClose_mono hLε₁ (stateClose_symm hlip))
        simpa [add_halves] using htri

/-! ## 3. Main `stationary_window_limit` theorem -/

/-- Smooth-cutoff reduction of `stationary_window_limit` (`Defs.lean` L570–587) to
`onePoint_fastLift_tendsto_seq` and `multiStep_fastLift_stateClose_ev`. -/
theorem stationary_window_limit_of_preLimit {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    (hC4 : 4 ≤ C)
    (ks : ℕ → ℝ) (D_plus D_minus : ℝ)
    (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (m : ℕ) (φ : (Fin (m + 1) → SmallParameterStandardMap.LimitingState) → ℝ)
    (hφ_cont : Continuous φ) (hφ_bd : ∃ B_φ : ℝ, ∀ w, |φ w| ≤ B_φ) :
    Tendsto
      (fun n => ∫ z, φ (fun r => pre.fastLift (ks n) (((pre.sec (ks n)).returnMap)^[r.val] z))
        ∂(pre.sec (ks n)).prob)
      atTop
      (𝓝 (∫ x, φ (fun r => ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r.val] x))
        ∂SmallParameterStandardMap.limitingMeasure C)) := by
  have hC0 : 0 < C := by linarith
  have hfin_lim := isFiniteMeasure_limitingMeasure hC0
  have hfin_area := isFiniteMeasure_radianArea
  obtain ⟨B_φ, hB_φ⟩ := hφ_bd
  set B0 : ℝ := max 1 B_φ
  have hB0_pos : 0 < B0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_le : ∀ w, |φ w| ≤ B0 := fun w => (hB_φ w).trans (le_max_right _ _)
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
  rw [Metric.tendsto_atTop]; intro ε hε
  -- Pick cutoff scale `δ` so `B0 * (2 δ / C) < ε / 8`
  set δ : ℝ := min (C / 4) (ε * C / (24 * B0))
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδC : δ ≤ C / 4 := min_le_left _ _
  have hδ_tail : B0 * (2 * δ / C) ≤ ε / 12 := by
    have hle : δ ≤ ε * C / (24 * B0) := min_le_right _ _
    calc B0 * (2 * δ / C) = (2 * B0 / C) * δ := by ring
      _ ≤ (2 * B0 / C) * (ε * C / (24 * B0)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 12 := by field_simp [hC0.ne', hB0_pos.ne']; ring
  -- Continuous ramp cutoff `χ(s) = max 0 (min 1 ((|s| - δ) / δ))`
  let χ : ℝ → ℝ := fun s => max 0 (min 1 ((|s| - δ) / δ))
  have hχ_cont : Continuous χ := by
    dsimp [χ]; fun_prop
  have hχ_bds : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_zero : ∀ s, |s| ≤ δ → χ s = 0 := fun s hs => by
    dsimp [χ]
    have h1 : (|s| - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
    rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  have hχ_one : ∀ s, 2 * δ ≤ |s| → χ s = 1 := fun s hs => by
    dsimp [χ]
    have h1 : 1 ≤ (|s| - δ) / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    rw [min_eq_left h1, max_eq_right zero_le_one]
  -- Globally continuous bounded observable `ψ(x) = χ(x.1) * φ (limOrbit x)`
  let limOrbit (x : SmallParameterStandardMap.LimitingState) : Fin (m + 1) → SmallParameterStandardMap.LimitingState :=
    fun r => (SmallParameterStandardMap.limitingMap D_plus D_minus)^[r.val] x
  let ψ : SmallParameterStandardMap.LimitingState → ℝ := fun x => χ x.1 * φ (limOrbit x)
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]; intro x
    rcases lt_or_ge |x.1| δ with hlt | hge
    · have hev : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen { y : SmallParameterStandardMap.LimitingState | |y.1| < δ } :=
          isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with y hy
        dsimp [ψ]; rw [hχ_zero y.1 hy.le, zero_mul]
      exact continuousAt_const.congr hev.symm
    · have hopen : IsOpen { y : SmallParameterStandardMap.LimitingState | y.1 ≠ 0 } :=
        isOpen_ne.preimage continuous_fst
      have hx_ne : x.1 ≠ 0 := fun h0 => by simp [h0] at hge; linarith
      have hcont_on : ContinuousOn ψ { y : SmallParameterStandardMap.LimitingState | y.1 ≠ 0 } := by
        refine (hχ_cont.comp continuous_fst).continuousOn.mul ?_
        refine hφ_cont.comp_continuousOn ?_
        exact continuousOn_pi.mpr fun r => continuousOn_limitingMap_iter D_plus D_minus r.val
      exact hcont_on.continuousAt (hopen.mem_nhds hx_ne)
  have hψ_bd : ∀ x, |ψ x| ≤ B0 := fun x => by
    dsimp [ψ]; rw [abs_mul, abs_of_nonneg (hχ_bds x.1).1]
    calc χ x.1 * |φ (limOrbit x)| ≤ 1 * B0 :=
          mul_le_mul (hχ_bds x.1).2 (hB_le _) (abs_nonneg _) zero_le_one
      _ = B0 := one_mul _
  -- Apply `onePoint_fastLift_tendsto_seq` to `ψ` and to `1 - χ(x.1)`
  have hlim_ψ := onePoint_fastLift_tendsto_seq pre hsplit hC0 hks_pos hks_zero ψ hψ_cont ⟨B0, hψ_bd⟩
  have hlim_tail := onePoint_fastLift_tendsto_seq pre hsplit hC0 hks_pos hks_zero
    (fun x => 1 - χ x.1) (continuous_const.sub (hχ_cont.comp continuous_fst))
    ⟨1, fun x => by rw [abs_of_nonneg (by linarith [(hχ_bds x.1).2])]; linarith [(hχ_bds x.1).1]⟩
  -- Bound `∫ x, (1 - χ x.1) ∂limitingMeasure C ≤ 2 δ / C`
  have htail_int_le : (∫ x, (1 - χ x.1) ∂SmallParameterStandardMap.limitingMeasure C) ≤ 2 * δ / C := by
    rw [integral_limitingMeasure_eq hC0 (fun x => 1 - χ x.1) (continuous_const.sub (hχ_cont.comp continuous_fst))
      (B_ψ := 1) (fun x => by rw [abs_of_nonneg (by linarith [(hχ_bds x.1).2])]; linarith [(hχ_bds x.1).1])]
    have hconst_i : ∀ i : Bool, (∫ s in Ioo (-C) C, ∫ _qp : SmallParameterStandardMap.RadianTorus, (1 - χ s) ∂SmallParameterStandardMap.radianArea) ≤ 4 * δ := fun i => by
      simp_rw [integral_const, Measure.real_def, radianArea_univ, ENNReal.toReal_one, one_smul]
      have hsub : Ioo (-2 * δ) (2 * δ) ⊆ Ioo (-C) C := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 : (∫ s in Ioo (-C) C, (1 - χ s)) = ∫ s in Ioo (-2 * δ) (2 * δ), (1 - χ s) := by
        have hint : IntegrableOn (fun s => 1 - χ s) (Ioo (-C) C) volume :=
          (continuous_const.sub hχ_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        rw [← union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_self_right
          (measurableSet_Ioo.diff measurableSet_Ioo) (hint.mono_set hsub) (hint.mono_set sdiff_subset)]
        have hzero : (∫ s in Ioo (-C) C \ Ioo (-2 * δ) (2 * δ), (1 - χ s)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          have hge : 2 * δ ≤ |s| := by
            by_contra hlt; push Not at hlt
            exact hs.2 ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
          rw [hχ_one s hge, sub_self]
        rw [hzero, add_zero]
      rw [h1]
      have hle := norm_setIntegral_le_of_norm_le_const (hs := (measure_Ioo_lt_top : volume (Ioo (-2 * δ) (2 * δ)) < ⊤))
        (f := fun s => 1 - χ s) (C := 1) (fun s _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ_bds s).2])]; linarith [(hχ_bds s).1])
      have hvol : volume.real (Ioo (-2 * δ) (2 * δ)) = 4 * δ := by
        rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
      rw [Real.norm_eq_abs, hvol, one_mul] at hle
      exact (le_abs_self _).trans hle
    have hsum : (∑ i : Bool, ∫ s in Ioo (-C) C, ∫ _qp : SmallParameterStandardMap.RadianTorus, (1 - χ s) ∂SmallParameterStandardMap.radianArea) ≤ 8 * δ := by
      calc ∑ i : Bool, _ ≤ ∑ _i : Bool, (4 * δ) := Finset.sum_le_sum fun i _ => hconst_i i
        _ = 8 * δ := by simp; ring
    calc (4 * C)⁻¹ * ∑ i : Bool, _ ≤ (4 * C)⁻¹ * (8 * δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * δ / C := by field_simp [hC0.ne']; ring
  -- Uniform continuity of `φ` on `{ |s| ≤ C + 1 }`
  obtain ⟨ρ_u, hρu_pos, hρu_unif⟩ := exists_stateClose_fin_uniform (m := m) (B := C + 1) (η := ε / 4)
    (by linarith) (by positivity) φ hφ_cont
  have hmulti := multiStep_fastLift_stateClose_ev hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
    hks_pos hks_zero hDp hDm hC4 m hδ0 (by linarith) hρu_pos
  obtain ⟨M₀, _, hflat_ev⟩ := pre.flat_chart
  obtain ⟨_, _, _, _, _, hgerms_ev⟩ := pre.analytic_germs
  have hM₀_sm : ∀ᶠ n in atTop, h_mult (ks n) * M₀ ≤ 1 ∧ 0 < h_mult (ks n) := by
    have haScale_pos : ∀ k : ℝ, 0 < k → 0 < SmallParameterStandardMap.aScale k := fun k hk => by
      unfold SmallParameterStandardMap.aScale
      exact Real.rpow_pos_of_pos (div_pos (pow_pos (mul_pos Real.two_pi_pos hk) 3) (by norm_num)) _
    have hh_zero : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0) := by
      have ha_zero : Tendsto (fun k : ℝ => 3 * SmallParameterStandardMap.aScale k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun k : ℝ => 3 * SmallParameterStandardMap.aScale k) := by
          unfold SmallParameterStandardMap.aScale
          exact continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop))
        have h0 : 3 * SmallParameterStandardMap.aScale 0 = 0 := by unfold SmallParameterStandardMap.aScale; norm_num
        simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmul := (hsplit.h_asymp.mul ha_zero).comp hks_gt
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hks_gt.eventually self_mem_nhdsWithin] with n (hkn : 0 < ks n)
      simp only [Function.comp_apply,
        div_mul_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 3) (haScale_pos _ hkn)).ne']
    have h1 := (hh_zero.mul_const M₀).eventually (Iic_mem_nhds (show (0 : ℝ) * M₀ < 1 by rw [zero_mul]; norm_num))
    filter_upwards [h1, hks_gt.eventually hsplit.pos_h] with n h1n h2n; exact ⟨h1n, h2n⟩
  have hψ_close := hlim_ψ.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))
  have htail_close := hlim_tail.eventually (Iio_mem_nhds (show (∫ x, (1 - χ x.1) ∂SmallParameterStandardMap.limitingMeasure C) <
    2 * δ / C + ε / (12 * B0) by linarith [htail_int_le, show 0 < ε / (12 * B0) by positivity]))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hmulti.and (hψ_close.and (htail_close.and
    (hM₀_sm.and ((hks_gt.eventually hflat_ev).and (hks_gt.eventually hgerms_ev))))))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hmult_n, hψ_n, htail_n, ⟨hM₀_le1, hh_pos⟩, hflat_n, hgerms_n⟩ := hN₀ n hn
  set k := ks n
  -- `prob` is a probability measure because `goodCarrier` has prob `1`
  have hprob_univ : (pre.sec k).prob univ = 1 := by
    have h1 : (pre.sec k).prob (pre.goodCarrier k) ≤ (pre.sec k).prob univ := measure_mono (subset_univ _)
    have h2 : (pre.sec k).prob univ ≤ 1 := by
      dsimp only [SmallParameterStandardMap.ReturnSection.prob]
      rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    exact le_antisymm h2 (hgerms_n.2.2.2.2.1 ▸ h1)
  have hfin_prob : IsFiniteMeasure (pre.sec k).prob := ⟨by rw [hprob_univ]; exact ENNReal.one_lt_top⟩
  have hgood_ae : ∀ᵐ z ∂(pre.sec k).prob, z ∈ pre.goodCarrier k := by
    rw [ae_iff, show { z | z ∉ pre.goodCarrier k } = (pre.goodCarrier k)ᶜ from rfl]
    have h1 : (pre.sec k).prob (pre.goodCarrier k) + (pre.sec k).prob (pre.goodCarrier k)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right (pre.measurable_goodCarrier k).compl, union_compl_self, hprob_univ]
    rw [hgerms_n.2.2.2.2.1] at h1
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h1)
  -- Measurability & integrability of orbit observable and `ψ ∘ fastLift`
  have : BorelSpace SmallParameterStandardMap.RadianCircle :=
    ⟨(AddCircle.continuous_mk' (2 * Real.pi)).map_eq_borel QuotientAddGroup.mk_surjective⟩
  have : BorelSpace SmallParameterStandardMap.RadianTorus := Prod.borelSpace
  have : BorelSpace (Bool × SmallParameterStandardMap.RadianTorus) := Prod.borelSpace
  have : BorelSpace SmallParameterStandardMap.LimitingState := Prod.borelSpace
  have : BorelSpace (Fin (m + 1) → SmallParameterStandardMap.LimitingState) := Pi.borelSpace
  let orbFn (z : SmallParameterStandardMap.Torus) : Fin (m + 1) → SmallParameterStandardMap.LimitingState :=
    fun r => pre.fastLift k (((pre.sec k).returnMap)^[r.val] z)
  have hmeas_orb : Measurable orbFn :=
    measurable_pi_iff.mpr fun r : Fin (m + 1) =>
      (pre.measurable_fastLift k).comp ((hflat_n.1.measurable).iterate r.val)
  have hint_orb : Integrable (fun z => φ (orbFn z)) (pre.sec k).prob :=
    Integrable.of_bound (hφ_cont.measurable.comp hmeas_orb).aestronglyMeasurable B0
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB_le _)
  have hint_ψk : Integrable (fun z => ψ (pre.fastLift k z)) (pre.sec k).prob :=
    Integrable.of_bound (hψ_cont.measurable.comp (pre.measurable_fastLift k)).aestronglyMeasurable B0
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hψ_bd _)
  have hint_tailk : Integrable (fun z => 1 - χ (pre.fastLift k z).1) (pre.sec k).prob :=
    Integrable.of_bound ((continuous_const.sub (hχ_cont.comp continuous_fst)).measurable.comp
      (pre.measurable_fastLift k)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ_bds (pre.fastLift k z).1).2])]
        linarith [(hχ_bds (pre.fastLift k z).1).1])
  -- Pointwise a.e. bound `|φ (orbFn z) - ψ (fastLift k z)| ≤ B0 * (1 - χ s) + ε / 4`
  have hpt_ae : ∀ᵐ z ∂(pre.sec k).prob,
      |φ (orbFn z) - ψ (pre.fastLift k z)| ≤ B0 * (1 - χ (pre.fastLift k z).1) + ε / 4 := by
    filter_upwards [hgood_ae] with z hz
    set s := (pre.sec k).action (h_mult k) z
    have hs_eq : (pre.fastLift k z).1 = s := rfl
    rw [hs_eq]
    have hdecomp : φ (orbFn z) - ψ (pre.fastLift k z) =
        (1 - χ s) * φ (orbFn z) + χ s * (φ (orbFn z) - φ (limOrbit (pre.fastLift k z))) := by
      dsimp [ψ]; rw [hs_eq]; ring
    rw [hdecomp]
    have ht1 : |(1 - χ s) * φ (orbFn z)| ≤ B0 * (1 - χ s) := by
      rw [abs_mul, abs_of_nonneg (by linarith [(hχ_bds s).2]), mul_comm]
      exact mul_le_mul_of_nonneg_right (hB_le _) (by linarith [(hχ_bds s).2])
    have ht2 : |χ s * (φ (orbFn z) - φ (limOrbit (pre.fastLift k z)))| ≤ ε / 4 := by
      rcases le_or_gt |s| δ with hle | hgt
      · rw [hχ_zero s hle, zero_mul, abs_zero]; positivity
      · rw [abs_mul, abs_of_nonneg (hχ_bds s).1]
        have hs_le : |s| ≤ C + 1 := by
          obtain ⟨_, _, _, _, hgood_flat, _, _, _⟩ := hflat_n.2
          have hen := (hgood_flat z hz).1
          have hmul := mul_lt_mul_of_pos_left hen hh_pos
          rw [mul_add, mul_div_cancel₀ _ hh_pos.ne'] at hmul
          dsimp [s, SmallParameterStandardMap.ReturnSection.action]
          rw [abs_mul, abs_of_pos hh_pos]
          linarith
        have hclose : ∀ r : Fin (m + 1), stateClose ρ_u (orbFn z r) (limOrbit (pre.fastLift k z) r) := fun r =>
          (hmult_n z hz hgt.le hs_le r.val (Nat.le_of_lt_succ r.isLt)).2
        have hlim_bd : ∀ r : Fin (m + 1), |(limOrbit (pre.fastLift k z) r).1| ≤ C + 1 := fun r => by
          dsimp [limOrbit]; rw [limitingMap_iter_fst]; exact hs_le
        have hφ_lt := hρu_unif (limOrbit (pre.fastLift k z)) (orbFn z) hlim_bd hclose
        calc χ s * |φ (orbFn z) - φ (limOrbit (pre.fastLift k z))|
            ≤ 1 * (ε / 4) := mul_le_mul (hχ_bds s).2 hφ_lt.le (abs_nonneg _) zero_le_one
          _ = ε / 4 := one_mul _
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  -- Integrate the a.e. bound over `(sec k).prob`
  have hdiff_k : |(∫ z, φ (orbFn z) ∂(pre.sec k).prob) - ∫ z, ψ (pre.fastLift k z) ∂(pre.sec k).prob| ≤
      ε / 6 + ε / 4 := by
    rw [← integral_sub hint_orb hint_ψk]
    have h1 : |∫ z, (φ (orbFn z) - ψ (pre.fastLift k z)) ∂(pre.sec k).prob| ≤
        ∫ z, |φ (orbFn z) - ψ (pre.fastLift k z)| ∂(pre.sec k).prob :=
      abs_integral_le_integral_abs
    have h2 : (∫ z, |φ (orbFn z) - ψ (pre.fastLift k z)| ∂(pre.sec k).prob) ≤
        ∫ z, (B0 * (1 - χ (pre.fastLift k z).1) + ε / 4) ∂(pre.sec k).prob :=
      integral_mono_ae (hint_orb.sub hint_ψk).abs ((hint_tailk.const_mul B0).add (integrable_const _)) hpt_ae
    have h3 : (∫ z, (B0 * (1 - χ (pre.fastLift k z).1) + ε / 4) ∂(pre.sec k).prob) =
        B0 * (∫ z, (1 - χ (pre.fastLift k z).1) ∂(pre.sec k).prob) + ε / 4 := by
      rw [integral_add (hint_tailk.const_mul B0) (integrable_const _), integral_const_mul,
        integral_const, Measure.real_def, hprob_univ, ENNReal.toReal_one, one_smul]
    have h4 : B0 * (∫ z, (1 - χ (pre.fastLift k z).1) ∂(pre.sec k).prob) ≤ ε / 6 := by
      have hmul := mul_lt_mul_of_pos_left (show (∫ z, (1 - χ (pre.fastLift k z).1) ∂(pre.sec k).prob) <
        2 * δ / C + ε / (12 * B0) from htail_n) hB0_pos
      have hsimp : B0 * (2 * δ / C + ε / (12 * B0)) = B0 * (2 * δ / C) + ε / 12 := by
        rw [mul_add]; congr 1; field_simp [hB0_pos.ne']
      linarith
    linarith
  -- Bound `|∫ ψ ∂limitingMeasure - ∫ φ(limOrbit) ∂limitingMeasure| ≤ ε / 12`
  have hdiff_lim : |(∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) -
      ∫ x, φ (limOrbit x) ∂SmallParameterStandardMap.limitingMeasure C| ≤ ε / 12 := by
    have hmeas_limOrb : Measurable limOrbit :=
      measurable_pi_iff.mpr fun r : Fin (m + 1) => by
        -- `limitingMap` is measurable (continuous on `{s ≠ 0}` and identity on `{s = 0}`)
        have hstep_m : Measurable (SmallParameterStandardMap.limitingMap D_plus D_minus) := by
          have hs0 : MeasurableSet { x : SmallParameterStandardMap.LimitingState | x.1 = 0 } :=
            (isClosed_singleton.preimage continuous_fst).measurableSet
          have hbranch : Measurable (fun x : SmallParameterStandardMap.LimitingState =>
              (x.1, if 0 < x.1 then x.2.1 else !x.2.1,
                x.2.2.1 + x.2.2.1 - x.2.2.2 +
                  ((2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 / |x.1|) *
                    SmallParameterStandardMap.sineRad x.2.2.1 : ℝ) : SmallParameterStandardMap.RadianCircle),
                x.2.2.1)) := by
            have hsh : Measurable (fun x : SmallParameterStandardMap.LimitingState => if 0 < x.1 then x.2.1 else !x.2.1) :=
              Measurable.ite (isOpen_lt continuous_const continuous_fst).measurableSet
                (measurable_fst.comp measurable_snd) ((measurable_of_countable (fun b : Bool => !b)).comp (measurable_fst.comp measurable_snd))
            have hD : Measurable (fun x : SmallParameterStandardMap.LimitingState => SmallParameterStandardMap.sheetD D_plus D_minus x.2.1) :=
              (measurable_of_countable (SmallParameterStandardMap.sheetD D_plus D_minus)).comp (measurable_fst.comp measurable_snd)
            have hq : Measurable (fun x : SmallParameterStandardMap.LimitingState => x.2.2.1) :=
              measurable_fst.comp (measurable_snd.comp measurable_snd)
            have hp : Measurable (fun x : SmallParameterStandardMap.LimitingState => x.2.2.2) :=
              measurable_snd.comp (measurable_snd.comp measurable_snd)
            have hang : Measurable (fun x : SmallParameterStandardMap.LimitingState =>
                ((2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 / |x.1|) *
                  SmallParameterStandardMap.sineRad x.2.2.1 : ℝ) : SmallParameterStandardMap.RadianCircle)) :=
              QuotientAddGroup.continuous_mk.measurable.comp
                ((measurable_const.mul (hD.div (continuous_abs.measurable.comp measurable_fst))).mul
                  (continuous_sineRad.measurable.comp hq))
            exact measurable_fst.prodMk (hsh.prodMk ((((hq.add hq).sub hp).add hang).prodMk hq))
          exact Measurable.ite hs0 measurable_id hbranch
        exact hstep_m.iterate r.val
    have hint_lim_ψ : Integrable ψ (SmallParameterStandardMap.limitingMeasure C) :=
      Integrable.of_bound hψ_cont.aestronglyMeasurable B0 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψ_bd x)
    have hint_lim_φ : Integrable (fun x => φ (limOrbit x)) (SmallParameterStandardMap.limitingMeasure C) :=
      Integrable.of_bound (hφ_cont.measurable.comp hmeas_limOrb).aestronglyMeasurable B0
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB_le _)
    have hint_lim_t : Integrable (fun x : SmallParameterStandardMap.LimitingState => 1 - χ x.1) (SmallParameterStandardMap.limitingMeasure C) :=
      Integrable.of_bound (continuous_const.sub (hχ_cont.comp continuous_fst)).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ_bds x.1).2])]; linarith [(hχ_bds x.1).1])
    rw [← integral_sub hint_lim_ψ hint_lim_φ]
    have h1 : |∫ x, (ψ x - φ (limOrbit x)) ∂SmallParameterStandardMap.limitingMeasure C| ≤
        ∫ x, |ψ x - φ (limOrbit x)| ∂SmallParameterStandardMap.limitingMeasure C := abs_integral_le_integral_abs
    have h2 : (∫ x, |ψ x - φ (limOrbit x)| ∂SmallParameterStandardMap.limitingMeasure C) ≤
        ∫ x, (B0 * (1 - χ x.1)) ∂SmallParameterStandardMap.limitingMeasure C := by
      refine integral_mono (hint_lim_ψ.sub hint_lim_φ).abs (hint_lim_t.const_mul B0) fun x => ?_
      dsimp [ψ]
      rw [show χ x.1 * φ (limOrbit x) - φ (limOrbit x) = -(1 - χ x.1) * φ (limOrbit x) by ring,
        abs_mul, abs_neg, abs_of_nonneg (by linarith [(hχ_bds x.1).2]), mul_comm]
      exact mul_le_mul_of_nonneg_right (hB_le _) (by linarith [(hχ_bds x.1).2])
    rw [integral_const_mul] at h2
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left htail_int_le hB0_pos.le).trans hδ_tail))
  have hψ_lt : |(∫ z, ψ (pre.fastLift k z) ∂(pre.sec k).prob) - ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C| < ε / 4 := by
    simpa [Metric.mem_ball, Real.dist_eq, k] using hψ_n
  rw [Real.dist_eq]
  have ht1 := abs_add_le
    ((∫ z, φ (orbFn z) ∂(pre.sec k).prob) - ∫ z, ψ (pre.fastLift k z) ∂(pre.sec k).prob)
    ((∫ z, ψ (pre.fastLift k z) ∂(pre.sec k).prob) - ∫ x, φ (limOrbit x) ∂SmallParameterStandardMap.limitingMeasure C)
  have ht2 := abs_add_le
    ((∫ z, ψ (pre.fastLift k z) ∂(pre.sec k).prob) - ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C)
    ((∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) - ∫ x, φ (limOrbit x) ∂SmallParameterStandardMap.limitingMeasure C)
  rw [sub_add_sub_cancel] at ht1 ht2
  linarith

end SmallParameterStandardMap.ReturnGeom.R02
