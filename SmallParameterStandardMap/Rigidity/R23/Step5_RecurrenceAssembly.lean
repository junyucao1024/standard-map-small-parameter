module

public import SmallParameterStandardMap.Rigidity.R23.Step4e_ShortArcTransfer
public import Mathlib.Dynamics.Ergodic.Conservative

@[expose] public section

/-! # Track 5 (`R23` Part 4, Stage 5, `≤ 600` lines): Poincaré recurrence & Part 4 assembly. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
namespace SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap SmallParameterStandardMap.TwoPeak.R18 SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 5.1. Lift invariance, frame scaling, and forward shift of `CanonicalStableCurve` -/

private lemma radianLiftProj_twoSidedOrb_eq (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    {z₁ z₂ : ℝ × ℝ} (hproj : radianLiftProj z₁ = radianLiftProj z₂) (i : ℤ) :
    radianLiftProj (scheduleTwoSidedOrb A d i₀.val z₁ i) =
      radianLiftProj (scheduleTwoSidedOrb A d i₀.val z₂ i) := by
  cases i with
  | ofNat n =>
    have h1 := congrArg Prod.snd (scheduleMap_iter_lift A d i₀ z₁ n)
    have h2 := congrArg Prod.snd (scheduleMap_iter_lift A d i₀ z₂ n)
    dsimp only at h1 h2; rw [hproj] at h1
    exact h1.symm.trans h2
  | negSucc k =>
    have h1 := congrArg Prod.snd (scheduleInvMap_iter_lift A d i₀ z₁ (k + 1))
    have h2 := congrArg Prod.snd (scheduleInvMap_iter_lift A d i₀ z₂ (k + 1))
    dsimp only at h1 h2; rw [hproj] at h1
    exact h1.symm.trans h2

private lemma sin_cos_eq_of_radianLiftProj_eq {u v : ℝ × ℝ}
    (h : radianLiftProj u = radianLiftProj v) :
    Real.sin u.1 = Real.sin v.1 ∧ Real.cos u.1 = Real.cos v.1 := by
  have h1 : (u.1 : RadianCircle) = (v.1 : RadianCircle) := congrArg Prod.fst h
  exact ⟨by rw [← sineRad_coe, ← sineRad_coe, h1], by rw [← cosRad_coe, ← cosRad_coe, h1]⟩

private lemma scheduleLiftDerivIter_eq_of_radianLiftProj_eq (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) {z₁ z₂ : ℝ × ℝ} (hproj : radianLiftProj z₁ = radianLiftProj z₂) (n : ℕ) :
    scheduleLiftDerivIter A d i₀.val n z₁ = scheduleLiftDerivIter A d i₀.val n z₂ := by
  rw [← cocycleProdGen_eq_scheduleLiftDerivIter A d (i₀, radianLiftProj z₁) z₁ rfl n,
    ← cocycleProdGen_eq_scheduleLiftDerivIter A d (i₀, radianLiftProj z₁) z₂ hproj.symm n]

lemma radianLiftProj_canonicalCurve_eq_scale {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {z : Fin d.period × RadianTorus}
    {z_lift₁ E₁ Y₁ : ℝ × ℝ} {χ₁ d₁ : ℝ}
    (hd₁ : d₁ ≠ 0) (hz₁ : radianLiftProj z_lift₁ = z.2)
    (hreg₁ : IsScheduleRegular A d z E₁ Y₁ χ₁) (hbr₁ : d₁ * det2 E₁ Y₁ = 1)
    (C₁ : CanonicalStableCurve A d z.1.val z_lift₁ E₁ Y₁ d₁)
    {z_lift₂ E₂ Y₂ : ℝ × ℝ} {χ₂ d₂ : ℝ}
    (hd₂ : d₂ ≠ 0) (hz₂ : radianLiftProj z_lift₂ = z.2)
    (hreg₂ : IsScheduleRegular A d z E₂ Y₂ χ₂) (hbr₂ : d₂ * det2 E₂ Y₂ = 1)
    (C₂ : CanonicalStableCurve A d z.1.val z_lift₂ E₂ Y₂ d₂) :
    ∃ b : ℝ, b ≠ 0 ∧ Y₂ = b • Y₁ ∧
      (∀ t : ℝ, C₂.Γ 0 t = z_lift₂ + (C₁.Γ 0 (b * t) - z_lift₁)) ∧
      (∀ t : ℝ, radianLiftProj (C₂.Γ 0 t) = radianLiftProj (C₁.Γ 0 (b * t))) := by
  have hs₁ := scheduleSel_spec_of_regular hreg₁
  have hs₂ := scheduleSel_spec_of_regular hreg₂
  obtain ⟨hY₁_col, hc₁_abs⟩ := collinear_unit_eq (normSq2_scheduleYSel A d z) hs₁.2.1
  obtain ⟨hY₂_col, hc₂_abs⟩ := collinear_unit_eq (normSq2_scheduleYSel A d z) hs₂.2.1
  set c₁ := sl2Inner2 (scheduleYSel A d z) Y₁
  set c₂ := sl2Inner2 (scheduleYSel A d z) Y₂
  have hc₁_ne : c₁ ≠ 0 := fun h0 => by
    have hY0 : Y₁ = 0 := by rw [hY₁_col, h0, zero_smul]
    rw [hY0] at hbr₁; simp [det2] at hbr₁
  have hc₂_ne : c₂ ≠ 0 := fun h0 => by
    have hY0 : Y₂ = 0 := by rw [hY₂_col, h0, zero_smul]
    rw [hY0] at hbr₂; simp [det2] at hbr₂
  let b : ℝ := c₂ * c₁⁻¹
  have hb_ne : b ≠ 0 := mul_ne_zero hc₂_ne (inv_ne_zero hc₁_ne)
  have hY_eq : Y₂ = b • Y₁ := by
    rw [hY₁_col, hY₂_col, smul_smul]; dsimp [b]; rw [mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]
  have hE₁_eq := (hs₁.2.2.2.2.2.2 d₁ hd₁).2.2 hbr₁
  have hE₂_eq := (hs₂.2.2.2.2.2.2 d₂ hd₂).2.2 hbr₂
  have hEY₁_ne : det2 (scheduleERaw A d z) Y₁ ≠ 0 := by
    rw [hY₁_col, show det2 (scheduleERaw A d z) (c₁ • scheduleYSel A d z) =
      c₁ * det2 (scheduleERaw A d z) (scheduleYSel A d z) by dsimp [det2]; ring]
    exact mul_ne_zero hc₁_ne hs₁.2.2.2.1
  have hE_eq : E₂ = (d₁ * (d₂ * b)⁻¹) • E₁ := by
    rw [hE₁_eq, hE₂_eq, hY_eq]; dsimp only [scheduleUniqueE]; rw [smul_smul]; congr 1
    rw [show det2 (scheduleERaw A d z) (b • Y₁) = b * det2 (scheduleERaw A d z) Y₁ by
      dsimp [det2]; ring]
    field_simp [hd₁, hd₂, hb_ne, hEY₁_ne]
  have hproj12 : radianLiftProj z_lift₁ = radianLiftProj z_lift₂ := hz₁.trans hz₂.symm
  let u₁ : ℤ → ℝ × ℝ := scheduleTwoSidedOrb A d z.1.val z_lift₁
  let u₂ : ℤ → ℝ × ℝ := scheduleTwoSidedOrb A d z.1.val z_lift₂
  let C_tr : CanonicalStableCurve A d z.1.val z_lift₂ E₂ Y₂ d₂ :=
    { Γ := fun i t => u₂ i + (C₁.Γ i (b * t) - u₁ i)
      analytic := fun i =>
        analyticOnNhd_const.add
          (((C₁.analytic i).comp (analyticOnNhd_const.mul analyticOnNhd_id)
            (mapsTo_univ _ _)).sub analyticOnNhd_const)
      base := by dsimp [u₁, u₂, scheduleTwoSidedOrb, scheduleLiftIter]; rw [mul_zero, C₁.base]; abel_nf
      vel0 := by
        have hd1 : HasDerivAt (C₁.Γ 0) Y₁ (b * 0) := by
          simpa only [mul_zero, C₁.vel0] using ((C₁.analytic 0 0 trivial).differentiableAt).hasDerivAt
        have hd2 : HasDerivAt (fun t : ℝ => b * t) b 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
        have hdc := ((hd1.scomp 0 hd2).sub_const (u₁ 0)).const_add (u₂ 0)
        exact hY_eq ▸ hdc.deriv
      transport := fun i t => by
        have hu_proj := radianLiftProj_twoSidedOrb_eq A d z.1 hproj12 i
        have hu1 : ((u₁ i).1 : RadianCircle) = ((u₂ i).1 : RadianCircle) :=
          congrArg Prod.fst hu_proj
        have h1 : ((u₂ i + (C₁.Γ i (b * t) - u₁ i)).1 : RadianCircle) =
            ((C₁.Γ i (b * t)).1 : RadianCircle) := by
          rw [Prod.fst_add, Prod.fst_sub, radianCircle_coe_add, radianCircle_coe_sub, hu1]; abel
        have hsin : Real.sin (u₂ i + (C₁.Γ i (b * t) - u₁ i)).1 =
            Real.sin (C₁.Γ i (b * t)).1 := by rw [← sineRad_coe, ← sineRad_coe, h1]
        have hsin_u := (sin_cos_eq_of_radianLiftProj_eq hu_proj).1
        dsimp only [u₁, u₂] at hsin hsin_u ⊢
        rw [C₁.transport i (b * t), scheduleTwoSidedOrb_step, scheduleTwoSidedOrb_step]
        dsimp only [scheduleLift]; rw [hsin, hsin_u]
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]; ring
        · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
      decay := fun t => by
        obtain ⟨c, hc, K, hK⟩ := C₁.decay (b * t)
        refine ⟨c, hc, K, fun n => ?_⟩
        simpa only [u₁, u₂, scheduleTwoSidedOrb, add_sub_cancel_left] using hK n
      normalization := fun t => by
        have hEq : ∀ n : ℕ,
            d₂ * det2 (matApp (scheduleLiftDerivIter A d z.1.val n z_lift₂) E₂)
              ((u₂ n + (C₁.Γ n (b * t) - u₁ n)) - scheduleLiftIter A d z.1.val n z_lift₂) =
            b⁻¹ * (d₁ * det2 (matApp (scheduleLiftDerivIter A d z.1.val n z_lift₁) E₁)
              (C₁.Γ n (b * t) - scheduleLiftIter A d z.1.val n z_lift₁)) := fun n => by
          rw [show u₂ n = scheduleLiftIter A d z.1.val n z_lift₂ from rfl,
            show u₁ n = scheduleLiftIter A d z.1.val n z_lift₁ from rfl, add_sub_cancel_left,
            scheduleLiftDerivIter_eq_of_radianLiftProj_eq A d z.1 hproj12.symm n, hE_eq]
          dsimp [matApp, det2]; field_simp [hd₁, hd₂, hb_ne]
        simp_rw [hEq]
        have hlim := (C₁.normalization (b * t)).const_mul b⁻¹
        rwa [inv_mul_cancel_left₀ hb_ne] at hlim }
  have hΓ0 : ∀ t : ℝ, C₂.Γ 0 t = z_lift₂ + (C₁.Γ 0 (b * t) - z_lift₁) := fun t => by
    have hu := canonicalCurve_unique hA hd₂ hz₂ hreg₂ hbr₂ C₂ C_tr 0 t
    simpa only [C_tr, u₁, u₂, scheduleTwoSidedOrb, scheduleLiftIter] using hu
  refine ⟨b, hb_ne, hY_eq, hΓ0, fun t => ?_⟩
  rw [hΓ0 t]
  have hp1 : (z_lift₁.1 : RadianCircle) = (z_lift₂.1 : RadianCircle) := congrArg Prod.fst hproj12
  have hp2 : (z_lift₁.2 : RadianCircle) = (z_lift₂.2 : RadianCircle) := congrArg Prod.snd hproj12
  apply Prod.ext
  · dsimp only [radianLiftProj]
    rw [Prod.fst_add, Prod.fst_sub, radianCircle_coe_add, radianCircle_coe_sub, hp1]; abel
  · dsimp only [radianLiftProj]
    rw [Prod.snd_add, Prod.snd_sub, radianCircle_coe_add, radianCircle_coe_sub, hp2]; abel

private lemma isScheduleRegular_iterate {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) (n : ℕ) :
    IsScheduleRegular A d ((scheduleMap A d)^[n] z)
      (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) E)
      (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) Y) χ := by
  induction n with
  | zero => simpa [cocycleProdGen, matApp] using hreg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa only [cocycleProdGen, matApp_mul] using isScheduleRegular_scheduleMap ih

private lemma scheduleLift_sheet_mod (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (n : ℕ) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLift A d (((((scheduleMap A d)^[n] (i₀, radianLiftProj w)).1.val : ℤ)) + j) =
      scheduleLift A d ((i₀.val : ℤ) + ((n : ℤ) + j)) := by
  funext u
  rw [scheduleMap_iter_lift]
  dsimp only [scheduleLift]
  have hent : d.entry ((((i₀.val + n) % d.period : ℕ) : ℤ) + j).natAbs =
      d.entry ((i₀.val : ℤ) + ((n : ℤ) + j)).natAbs := by
    rw [entry_natAbs_emod, entry_natAbs_emod (d := d) (m := (i₀.val : ℤ) + ((n : ℤ) + j))]
    congr 2
    cases d with
    | constant => simp [SineSchedule.period]
    | alternating γ => simp [SineSchedule.period]; omega
  rw [hent]

private lemma canonicalCurve_shift_nat {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀) (n : ℕ) :
    let z_n := (scheduleMap A d)^[n] z
    let z_nl := scheduleLiftIter A d z.1.val n z_lift
    let M_n := scheduleLiftDerivIter A d z.1.val n z_lift
    radianLiftProj z_nl = z_n.2 ∧
    IsScheduleRegular A d z_n (matApp M_n E) (matApp M_n Y) χ ∧
    d₀ * det2 (matApp M_n E) (matApp M_n Y) = 1 ∧
    (∃ C_n : CanonicalStableCurve A d z_n.1.val z_nl (matApp M_n E) (matApp M_n Y) d₀,
      ∀ (i : ℤ) (t : ℝ), C_n.Γ i t = C.Γ ((n : ℤ) + i) t) ∧
    (∀ t : ℝ, (z_n.1, radianLiftProj (C.Γ (n : ℤ) t)) =
      (scheduleMap A d)^[n] (z.1, radianLiftProj (C.Γ 0 t))) := by
  intro z_n z_nl M_n
  have hzeq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz.symm
  have hzn_eq : z_n = (⟨(z.1.val + n) % d.period, Nat.mod_lt _ d.period_pos⟩,
      radianLiftProj z_nl) := by
    dsimp only [z_n, z_nl]; conv_lhs => rw [hzeq, scheduleMap_iter_lift]
  have hproj_nl : radianLiftProj z_nl = z_n.2 := (congrArg Prod.snd hzn_eq).symm
  have hreg_n : IsScheduleRegular A d z_n (matApp M_n E) (matApp M_n Y) χ := by
    dsimp only [z_n, M_n]
    rw [← cocycleProdGen_eq_scheduleLiftDerivIter A d z z_lift hz n]
    exact isScheduleRegular_iterate hreg n
  have hdet_Mn : M_n.det = 1 := by
    dsimp only [M_n]; rw [← sineDerivProd_eq_scheduleLiftDerivIter]; exact det_sineDerivProd _ _ _
  have hbr_n : d₀ * det2 (matApp M_n E) (matApp M_n Y) = 1 := by
    change d₀ * det2R (matAppR M_n E) (matAppR M_n Y) = 1
    rw [det2R_matAppR, hdet_Mn, one_mul]; exact hbr
  have hΓ_iter : ∀ (k : ℕ) (t : ℝ), C.Γ (k : ℤ) t = scheduleLiftIter A d z.1.val k (C.Γ 0 t) := by
    intro k t; induction k with
    | zero => rfl
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, C.transport, ih]; rfl
  let D := mkRegularOrbitData hA hd₀ hz hreg hbr
  have hC_D : ∀ i t, C.Γ i t = D.Γ i t :=
    canonicalCurve_unique hA hd₀ hz hreg hbr C (mkCanonicalCurve hA hd₀ hz hreg hbr)
  have hsh_mod : ∀ j : ℤ,
      scheduleLift A d ((z_n.1.val : ℤ) + j) = scheduleLift A d ((z.1.val : ℤ) + ((n : ℤ) + j)) := by
    intro j
    have hfst : z_n.1 = ((scheduleMap A d)^[n] (z.1, radianLiftProj z_lift)).1 := by
      dsimp only [z_n]; rw [← hzeq]
    rw [hfst]; exact scheduleLift_sheet_mod A d z.1 n j z_lift
  have hiter_add : ∀ k : ℕ,
      scheduleLiftIter A d z_n.1.val k z_nl = scheduleLiftIter A d z.1.val (n + k) z_lift := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change scheduleLift A d ((z_n.1.val : ℤ) + (k : ℤ)) (scheduleLiftIter A d z_n.1.val k z_nl) =
        scheduleLift A d ((z.1.val : ℤ) + ((n + k : ℕ) : ℤ))
          (scheduleLiftIter A d z.1.val (n + k) z_lift)
      rw [ih, hsh_mod (k : ℤ), show ((n + k : ℕ) : ℤ) = (n : ℤ) + (k : ℤ) by omega]
  have hder_mul : ∀ k : ℕ,
      scheduleLiftDerivIter A d z_n.1.val k z_nl * M_n =
        scheduleLiftDerivIter A d z.1.val (n + k) z_lift := by
    intro k; induction k with
    | zero => dsimp only [scheduleLiftDerivIter]; exact Matrix.one_mul M_n
    | succ k ih =>
      change (scheduleLiftDeriv A d ((z_n.1.val : ℤ) + (k : ℤ))
          (scheduleLiftIter A d z_n.1.val k z_nl) *
          scheduleLiftDerivIter A d z_n.1.val k z_nl) * M_n =
        scheduleLiftDeriv A d ((z.1.val : ℤ) + ((n + k : ℕ) : ℤ))
          (scheduleLiftIter A d z.1.val (n + k) z_lift) *
          scheduleLiftDerivIter A d z.1.val (n + k) z_lift
      rw [Matrix.mul_assoc, ih, hiter_add k]
      congr 1
      have hent : d.entry ((z_n.1.val : ℤ) + (k : ℤ)).natAbs =
          d.entry ((z.1.val : ℤ) + ((n + k : ℕ) : ℤ)).natAbs := by
        rw [hzn_eq, entry_natAbs_emod,
          entry_natAbs_emod (d := d) (m := (z.1.val : ℤ) + ((n + k : ℕ) : ℤ))]
        congr 2
        cases d with
        | constant => simp [SineSchedule.period]
        | alternating γ => simp [SineSchedule.period]; omega
      dsimp only [scheduleLiftDeriv]; rw [hent]
  refine ⟨hproj_nl, hreg_n, hbr_n, ⟨{
    Γ := fun i t => C.Γ ((n : ℤ) + i) t
    analytic := fun i => C.analytic ((n : ℤ) + i)
    base := by rw [add_zero, hΓ_iter n 0, C.base]
    vel0 := by
      have hfun : C.Γ (n : ℤ) = D.Γ (n : ℤ) := funext (hC_D (n : ℤ))
      rw [add_zero, hfun, D.deriv_Γ_eq_re2 (n : ℤ) 0, Complex.ofReal_zero,
        (D.Γ_C_zero_at_nat n).2, re2_toC2]
      dsimp only [RegularOrbitData.Y_seq, D, mkRegularOrbitData]
      rw [sineDerivProd_eq_scheduleLiftDerivIter]; rfl
    transport := fun i t => by
      rw [show (n : ℤ) + (i + 1) = ((n : ℤ) + i) + 1 by omega, C.transport, hsh_mod i]
    decay := fun t => by
      obtain ⟨c, hc, K, hK⟩ := C.decay t
      refine ⟨c, hc, max K 0 * Real.exp (-c * (n : ℝ)), fun k => ?_⟩
      rw [hiter_add k, show (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) by omega]
      refine (hK (n + k)).trans ?_
      have hle : K ≤ max K 0 := le_max_left _ _
      exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring)
    normalization := fun t => by
      have hcomp := (C.normalization t).comp (tendsto_add_atTop_nat n)
      refine hcomp.congr fun k => ?_
      dsimp only [Function.comp_apply]
      rw [Nat.add_comm k n, ← hiter_add k, ← hder_mul k, matApp_mul,
        show ((n + k : ℕ) : ℤ) = (n : ℤ) + (k : ℤ) by omega]
  }, fun _ _ => rfl⟩, fun t => ?_⟩
  rw [hΓ_iter n t, scheduleMap_iter_lift]
  have hfst : z_n.1 = ⟨(z.1.val + n) % d.period, Nat.mod_lt _ d.period_pos⟩ :=
    congrArg Prod.fst hzn_eq
  rw [hfst]

/-! ### 5.2. Forward boundedness of curve velocity & Lebesgue scaling helpers -/

private lemma deriv_canonicalCurve_fwd_bounded {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀) (t : ℝ) :
    let z_t : Fin d.period × RadianTorus := (z.1, radianLiftProj (C.Γ 0 t))
    deriv (C.Γ 0) t ≠ 0 ∧
    ∃ M_t : ℝ, ∀ n : ℕ,
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z_t n)
        (deriv (C.Γ 0) t)) ≤ M_t := by
  intro z_t
  let D := mkRegularOrbitData hA hd₀ hz hreg hbr
  have hC_D : ∀ i, C.Γ i = D.Γ i := fun i =>
    funext (canonicalCurve_unique hA hd₀ hz hreg hbr C (mkCanonicalCurve hA hd₀ hz hreg hbr) i)
  have hvel_ne : deriv (C.Γ 0) t ≠ 0 := by rw [hC_D 0]; exact D.deriv_Γ_ne_zero t
  have hΓ_iter : ∀ n : ℕ, D.Γ (n : ℤ) t = scheduleLiftIter A d z.1.val n (D.Γ 0 t) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, ← hC_D, C.transport, hC_D, ih]; rfl
  have hderiv_trans : ∀ n : ℕ,
      deriv (D.Γ (n : ℤ)) t =
        matApp (sineDerivProd D.K_seq (D.Γ 0 t) n) (deriv (D.Γ 0) t) := by
    intro n; induction n with
    | zero => simp [sineDerivProd, matApp_one]
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have hd_step := hasDerivAt_comp_sineStepC D.K_seq (n : ℤ)
        (D.differentiable_Γ_C (n : ℤ) (t : ℂ)).hasDerivAt
      have hfun : D.Γ_C ((n + 1 : ℕ) : ℤ) = fun w => sineStepC D.K_seq (n : ℤ) (D.Γ_C (n : ℤ) w) := by
        funext w; rw [hcast, D.Γ_C_step]
      have hderC : deriv (D.Γ_C ((n + 1 : ℕ) : ℤ)) (t : ℂ) =
          sineDerivAppC D.K_seq (n : ℤ) (D.Γ_C (n : ℤ) (t : ℂ)) (deriv (D.Γ_C (n : ℤ)) (t : ℂ)) := by
        rw [hfun, hd_step.deriv]
      have hpt : D.Γ_C (n : ℤ) (t : ℂ) = toC2 (sineOrbit D.K_seq (D.Γ 0 t) n) := by
        rw [← D.toC2_Γ (n : ℤ) t]; congr 1
        have hDK : D.K_seq = scheduleKickSeq A d z.1.val := rfl
        rw [hDK, sineOrbit_eq_scheduleLiftIter, hΓ_iter n]
      have hv : deriv (D.Γ_C (n : ℤ)) (t : ℂ) =
          toC2 (matApp (sineDerivProd D.K_seq (D.Γ 0 t) n) (deriv (D.Γ 0) t)) := by
        rw [← D.toC2_deriv_Γ (n : ℤ) t, ih]
      have happ : sineDerivAppC D.K_seq (n : ℤ) (toC2 (sineOrbit D.K_seq (D.Γ 0 t) n))
          (toC2 (matApp (sineDerivProd D.K_seq (D.Γ 0 t) n) (deriv (D.Γ 0) t))) =
          toC2 (matApp (sineDerivMat D.K_seq n (sineOrbit D.K_seq (D.Γ 0 t) n))
            (matApp (sineDerivProd D.K_seq (D.Γ 0 t) n) (deriv (D.Γ 0) t))) := by
        apply Prod.ext
        · simp [sineDerivAppC, toC2, matApp, sineDerivMat, Complex.ofReal_cos]; ring
        · simp [sineDerivAppC, toC2, matApp, sineDerivMat]
      rw [hpt, hv, happ] at hderC
      have hre := congrArg re2 hderC
      rw [← D.deriv_Γ_eq_re2 ((n + 1 : ℕ) : ℤ) t, re2_toC2] at hre
      rw [hre]; simp [sineDerivProd, matApp_mul]
  set R₀ := |t| + 2
  have hR₀2 : 2 ≤ R₀ := by dsimp [R₀]; linarith [abs_nonneg t]
  have ht_b : (t : ℂ) ∈ ball (0 : ℂ) (R₀ - 1) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp [R₀]; linarith
  let N_t : ℕ := D.radAnchor ⌈R₀⌉₊
  let M_head : ℝ := ∑ k ∈ Finset.range N_t, norm2 (deriv (D.Γ (k : ℤ)) t)
  let M_tail : ℝ := 2 * D.opConst + D.K₀
  refine ⟨hvel_ne, M_head + M_tail, fun n => ?_⟩
  rw [cocycleProdGen_eq_scheduleLiftDerivIter A d z_t (C.Γ 0 t) rfl n]
  change norm2 (matApp (scheduleLiftDerivIter A d z.1.val n (C.Γ 0 t)) (deriv (C.Γ 0) t)) ≤ _
  rw [← sineDerivProd_eq_scheduleLiftDerivIter, hC_D 0]
  have hDK : scheduleKickSeq A d z.1.val = D.K_seq := rfl
  rw [hDK, ← hderiv_trans n]
  have hhead_nn : 0 ≤ M_head := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have htail_nn : 0 ≤ M_tail := by
    have := D.opConst_nonneg; have := D.one_le_K₀; dsimp [M_tail]; linarith
  by_cases hn : n < N_t
  · have hle_sum : norm2 (deriv (D.Γ (n : ℤ)) t) ≤ M_head :=
      Finset.single_le_sum (f := fun k : ℕ => norm2 (deriv (D.Γ (k : ℤ)) t))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr hn)
    exact hle_sum.trans (le_add_of_nonneg_right htail_nn)
  · have hn_ge : N_t ≤ n := not_lt.mp hn
    have herrC := D.norm_deriv_Γ_C_sub_Y_le hR₀2 hn_ge ht_b
    rw [← D.toC2_deriv_Γ (n : ℤ) t, ← toC2_sub] at herrC
    have hexp1 : Real.exp (-(194 / 100) * D.χ * (n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg D.χ_pos.le (Nat.cast_nonneg n); linarith)
    have herrR : norm2 (deriv (D.Γ (n : ℤ)) t - D.Y_seq n) ≤ 2 * D.opConst :=
      (eucNorm2_le_two_mul_norm_toC2 _).trans ((mul_le_mul_of_nonneg_left
        (herrC.trans ((mul_le_mul_of_nonneg_left hexp1 D.opConst_nonneg).trans_eq (mul_one _)))
        zero_le_two))
    have hY_bd : norm2 (D.Y_seq n) ≤ D.K₀ := by
      have hexpY : Real.exp ((-D.χ + D.eps) * (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := Nat.cast_nonneg (α := ℝ) n; dsimp [RegularOrbitData.eps]; nlinarith [D.χ_pos])
      exact (D.Y_seq_le n).trans ((mul_le_mul_of_nonneg_left hexpY
        (le_trans zero_le_one D.one_le_K₀)).trans_eq (mul_one _))
    have htri : norm2 (deriv (D.Γ (n : ℤ)) t) ≤ M_tail := by
      rw [show deriv (D.Γ (n : ℤ)) t = (deriv (D.Γ (n : ℤ)) t - D.Y_seq n) + D.Y_seq n by abel_nf]
      exact (norm2_add_le _ _).trans (add_le_add herrR hY_bd)
    exact htri.trans (le_add_of_nonneg_left hhead_nn)

private lemma ae_comp_mul_nonzero {b : ℝ} (hb : b ≠ 0) {Q : ℝ → Prop}
    (hQ : ∀ᵐ s ∂(volume : Measure ℝ), Q s) :
    ∀ᵐ t ∂(volume : Measure ℝ), Q (b * t) := by
  rw [ae_iff] at hQ ⊢
  let B_s : Set ℝ := {s : ℝ | ¬ Q s}
  have hsub : {t : ℝ | ¬ Q (b * t)} ⊆ (fun s : ℝ => (b⁻¹) • s) '' B_s := fun t ht =>
    ⟨b * t, ht, by dsimp only [smul_eq_mul]; rw [inv_mul_cancel_left₀ hb]⟩
  have himg := (lipschitzWith_smul (b⁻¹)).hausdorffMeasure_image_le (d := 1) zero_le_one B_s
  rw [hausdorffMeasure_real, show (volume : Measure ℝ) B_s = 0 from hQ, mul_zero,
    nonpos_iff_eq_zero] at himg
  exact measure_mono_null hsub himg

private lemma ae_Ioo_comp_mul_of_short {b R η : ℝ} (hb : b ≠ 0) (_hR : 0 < R) (hbR : |b| * R ≤ η)
    {Q : ℝ → Prop} (hQ : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo (-η) η → Q s) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (-R) R → Q (b * t) := by
  refine (ae_comp_mul_nonzero hb hQ).mono fun t ht ht_ioo => ht ?_
  have ht_lt : |t| < R := abs_lt.mpr ht_ioo
  have hbs : |b * t| < η := by
    rw [abs_mul]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left ht_lt (abs_pos.mpr hb)) hbR
  exact abs_lt.mp hbs

private lemma reg_and_coord_of_mem_projPiece {A : ℝ} {d : SineSchedule} {m : ℕ}
    {idx : Bool} (hidx : decodeIdx m = idx)
    {z : Fin d.period × RadianTorus} (hz : z ∈ projPiece A d m) :
    z ∈ scheduleRegSet A d ∧ (1 / 2 : ℝ) ≤ |coordProj idx (scheduleYSel A d z)| := by
  rw [← hidx]; exact ⟨hz.1, hz.2.2.1⟩

private lemma tendsto_Y_seq_mul_zero (D : RegularOrbitData) (R : ℝ) :
    Tendsto (fun n : ℕ => norm2 (D.Y_seq n) * R) atTop (𝓝 0) := by
  have hbd : ∀ n : ℕ, norm2 (D.Y_seq n) ≤
      D.K₀ * Real.exp ((-((99 / 100 : ℝ) * D.χ)) * (n : ℝ)) := fun n => by
    have h1 : norm2 (D.Y_seq n) ≤ D.K₀ * Real.exp ((-D.χ + D.eps) * (n : ℝ)) := D.Y_seq_le n
    refine h1.trans_eq ?_
    congr 2; dsimp only [RegularOrbitData.eps]; ring
  have hpos_c : 0 < (99 / 100 : ℝ) * D.χ := by have hχ := D.χ_pos; linarith only [hχ]
  have h0 : Tendsto (fun n : ℕ => norm2 (D.Y_seq n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) hbd
      (by simpa only [mul_zero] using (tendsto_exp_neg_mul_nat hpos_c).const_mul D.K₀)
  simpa only [zero_mul] using h0.mul_const R

private lemma abs_coordProj_le_norm2 (idx : Bool) (v : ℝ × ℝ) :
    |coordProj idx v| ≤ norm2 v := by
  cases idx <;> {
    simp only [coordProj, norm2, normSq2, Bool.false_eq_true, ↓reduceIte]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith) }

/-! ### 5.3. Complete `R23` Part 4 theorem (`full_set_transfer_part4`) -/

theorem full_set_transfer_part4 {d : SineSchedule} {A : ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : 0 < A) (hB : B.det ≠ 0)
    (N P : Set (Fin d.period × RadianTorus))
    (hN_meas : MeasurableSet N) (hN_null : scheduleArea d N = 0)
    (hP_meas : MeasurableSet P) (hP_inv : ∀ᵐ w ∂scheduleArea d, w ∈ P ↔ scheduleMap A d w ∈ P) :
    ∀ᵐ z ∂scheduleArea d,
      ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
        radianLiftProj z_lift = z.2 →
        IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
        ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
          ∀ᵐ t ∂(volume : Measure ℝ),
            let z_t : Fin d.period × RadianTorus := (z.1, radianLiftProj (C.Γ 0 t))
            z_t ∉ N ∧ (z_t ∈ P ↔ z ∈ P) ∧
            ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
              B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
              IsScheduleRegular A d z_t E_t (deriv (C.Γ 0) t) χ_t := by
  obtain ⟨T, hT_meas, hT_null, hT_avoid, hT_map, _, hT_asymp⟩ :=
    exists_invariant_asymptotic_full_set_R23 A d hN_meas hN_null hP_meas hP_inv
  have hT_iter : ∀ (n : ℕ) (w : Fin d.period × RadianTorus),
      (scheduleMap A d)^[n] w ∈ T ↔ w ∈ T := fun n w => by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hT_map, ih]
  choose η hη_pos hη_ae using fun m : ℕ => shortArc_transfer_on_projPiece hA d m hT_null
  have hcons := (measurePreserving_scheduleMap A d).conservative
  have hae_piece : ∀ m : ℕ, ∀ᵐ z ∂(scheduleArea d), z ∈ projPiece A d m →
      ∀ (C_m : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
        (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1),
        ∀ᵐ t ∂(volume : Measure ℝ), (z.1, radianLiftProj (C_m.Γ 0 t)) ∈ T := fun m => by
    have hη_m := hη_ae m
    obtain ⟨idx, hidx⟩ : ∃ idx : Bool, decodeIdx m = idx := ⟨_, rfl⟩
    rw [hidx] at hη_m ⊢
    have hae_orb : ∀ᵐ z ∂(scheduleArea d), ∀ n : ℕ,
        let z_n := (scheduleMap A d)^[n] z
        z_n ∈ projPiece A d m →
          ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo (-(η m)) (η m) →
            ∀ (C : CanonicalStableCurve A d z_n.1.val (torusCanonLift z_n.2)
              (normE idx A d z_n) (normY idx A d z_n) 1),
              (z_n.1, radianLiftProj (C.Γ 0 s)) ∉ Tᶜ :=
      ae_all_iff.mpr fun n =>
        (((measurePreserving_scheduleMap A d).iterate n).quasiMeasurePreserving.ae hη_m)
    have hae_rec := hcons.ae_mem_imp_frequently_image_mem (measurableSet_projPiece A d m).nullMeasurableSet
    filter_upwards [hae_orb, hae_rec] with z hz_orb hz_rec hz_m C_m
    have hae_M : ∀ M : ℕ, ∀ᵐ t ∂(volume : Measure ℝ),
        t ∈ Ioo (-((M : ℝ) + 1)) ((M : ℝ) + 1) → (z.1, radianLiftProj (C_m.Γ 0 t)) ∈ T := by
      intro M
      obtain ⟨hz_reg, hcoord⟩ := reg_and_coord_of_mem_projPiece hidx hz_m
      obtain ⟨_, hbr_z, hreg_z⟩ := normYE_spec_of_regSet hz_reg hcoord
      obtain ⟨D_z, hDz⟩ : ∃ D_z : RegularOrbitData,
          D_z = mkRegularOrbitData hA one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_z hbr_z :=
        ⟨_, rfl⟩
      have hev_small := (tendsto_Y_seq_mul_zero D_z ((M : ℝ) + 1)).eventually
        (gt_mem_nhds (hη_pos m))
      obtain ⟨n, hn_mem, hn_small⟩ := ((hz_rec hz_m).and_eventually hev_small).exists
      set z_n := (scheduleMap A d)^[n] z
      obtain ⟨hproj_nl, hreg_nl, hbr_nl, ⟨C_sh, hC_sh⟩, hmap_n⟩ :=
        canonicalCurve_shift_nat hA one_ne_zero (radianLiftProj_torusCanonLift z.2)
          hreg_z hbr_z C_m n
      obtain ⟨hzn_reg, hzn_coord⟩ := reg_and_coord_of_mem_projPiece hidx hn_mem
      obtain ⟨hunit_n, hbr_zn, hreg_zn⟩ := normYE_spec_of_regSet hzn_reg hzn_coord
      let C_zn := mkCanonicalCurve hA one_ne_zero (radianLiftProj_torusCanonLift z_n.2)
        hreg_zn hbr_zn
      obtain ⟨b_n, hbn_ne, hYn_eq, _, hproj_bn⟩ :=
        radianLiftProj_canonicalCurve_eq_scale hA one_ne_zero
          (radianLiftProj_torusCanonLift z_n.2) hreg_zn hbr_zn C_zn
          one_ne_zero hproj_nl hreg_nl hbr_nl C_sh
      have hbn_le : |b_n| ≤ norm2 (D_z.Y_seq n) := by
        have hcoord_Yn : coordProj idx
            (matApp (scheduleLiftDerivIter A d z.1.val n (torusCanonLift z.2))
              (normY idx A d z)) = b_n := by
          rw [hYn_eq]
          cases idx <;> {
            simp only [coordProj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              Bool.false_eq_true, ↓reduceIte] at hunit_n ⊢
            rw [hunit_n, mul_one] }
        rw [← hcoord_Yn]
        have hYseq_eq : matApp (scheduleLiftDerivIter A d z.1.val n (torusCanonLift z.2))
            (normY idx A d z) = D_z.Y_seq n := by
          rw [hDz]; dsimp only [mkRegularOrbitData, RegularOrbitData.Y_seq]
          rw [sineDerivProd_eq_scheduleLiftDerivIter]; rfl
        rw [hYseq_eq]
        exact abs_coordProj_le_norm2 idx (D_z.Y_seq n)
      have hbn_M : |b_n| * ((M : ℝ) + 1) ≤ η m :=
        (mul_le_mul_of_nonneg_right hbn_le (by positivity)).trans (le_of_lt hn_small)
      have hae_zn : ∀ᵐ s ∂(volume : Measure ℝ),
          s ∈ Ioo (-(η m)) (η m) → (z_n.1, radianLiftProj (C_zn.Γ 0 s)) ∈ T :=
        (hz_orb n hn_mem).mono fun s hs hs_ioo => not_not.mp (hs hs_ioo C_zn)
      refine (ae_Ioo_comp_mul_of_short hbn_ne (by positivity : (0 : ℝ) < (M : ℝ) + 1)
        hbn_M hae_zn).mono fun t ht ht_ioo => ?_
      have hzn_T : (z_n.1, radianLiftProj (C_zn.Γ 0 (b_n * t))) ∈ T := ht ht_ioo
      rw [← hproj_bn t, hC_sh 0 t, add_zero, hmap_n t, hT_iter n] at hzn_T
      exact hzn_T
    refine (ae_all_iff.mpr hae_M).mono fun t ht => ?_
    obtain ⟨M, hM⟩ : ∃ M : ℕ, |t| < (M : ℝ) + 1 :=
      ⟨⌊|t|⌋₊, Nat.lt_floor_add_one |t|⟩
    exact ht M (abs_lt.mp hM)
  have hae_T : ∀ᵐ z ∂(scheduleArea d), z ∈ T := ae_iff.mpr hT_null
  filter_upwards [hae_T, ae_all_iff.mpr hae_piece] with z hz_T hz_all z_lift E Y χ hz_proj hreg hbr C
  have hz_reg : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
  rw [scheduleRegSet_eq_iUnion_projPiece hA d, mem_iUnion] at hz_reg
  obtain ⟨m, hzm⟩ := hz_reg
  obtain ⟨idx, hidx⟩ : ∃ idx : Bool, decodeIdx m = idx := ⟨_, rfl⟩
  have hzm_all := hz_all m hzm; rw [hidx] at hzm_all
  obtain ⟨hzm_reg, hzm_coord⟩ := reg_and_coord_of_mem_projPiece hidx hzm
  obtain ⟨_, hbr_m, hreg_m⟩ := normYE_spec_of_regSet hzm_reg hzm_coord
  let C_m := mkCanonicalCurve hA one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m
  obtain ⟨b, hb_ne, _, _, hproj_b⟩ := radianLiftProj_canonicalCurve_eq_scale hA
    one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m C_m
    hB hz_proj hreg hbr C
  refine (ae_comp_mul_nonzero hb_ne (hzm_all C_m)).mono fun t hzt_m => ?_
  let z_t : Fin d.period × RadianTorus := (z.1, radianLiftProj (C.Γ 0 t))
  have hz_t : z_t ∈ T := by dsimp only [z_t]; rwa [hproj_b t]
  have hΓ_iter : ∀ n : ℕ, C.Γ (n : ℤ) t = scheduleLiftIter A d z.1.val n (C.Γ 0 t) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, C.transport, ih]; rfl
  have hexp_dist : ∃ C₀ β : ℝ, 0 < β ∧ ∀ n : ℕ,
      dist ((scheduleMap A d)^[n] z_t).2 ((scheduleMap A d)^[n] z).2 ≤
        C₀ * Real.exp (-β * (n : ℝ)) := by
    obtain ⟨c, hc, K, hK⟩ := C.decay t
    refine ⟨K, c, hc, fun n => ?_⟩
    have hzeq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz_proj.symm
    have h1 := congrArg Prod.snd (scheduleMap_iter_lift A d z.1 (C.Γ 0 t) n)
    have h2 : ((scheduleMap A d)^[n] z).2 =
        radianLiftProj (scheduleLiftIter A d z.1.val n z_lift) := by
      conv_lhs => rw [hzeq, scheduleMap_iter_lift]
    dsimp only [z_t]; rw [h1, h2, ← hΓ_iter n]
    exact (dist_radianLiftProj_le_norm2 _ _).trans (hK n)
  obtain ⟨hreg_iff, hP_iff⟩ := hT_asymp hz_t hz_T rfl hexp_dist
  have hzt_reg : z_t ∈ scheduleRegSet A d := hreg_iff.mpr ⟨E, Y, χ, hreg⟩
  obtain ⟨hvel_ne, hbdd⟩ := deriv_canonicalCurve_fwd_bounded hA hB hz_proj hreg hbr C t
  obtain ⟨_, hbr_t, hreg_t⟩ := isScheduleRegular_of_regSet_and_bounded_fwd hzt_reg hvel_ne hB hbdd
  exact ⟨hT_avoid z_t hz_t, hP_iff, _, _, hbr_t, hreg_t⟩

end SmallParameterStandardMap.Rigidity.R23
