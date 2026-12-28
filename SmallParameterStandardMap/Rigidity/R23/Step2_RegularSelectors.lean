module

public import SmallParameterStandardMap.Rigidity.R23.Step1_MeasurePreserving

@[expose] public section

/-! # Track 5 (`R23` Part 4, Stage 2, `≤ 600` lines): Borel Oseledets regular set & selectors. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal Topology Matrix
namespace SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap SmallParameterStandardMap.TwoPeak.R18

/-- Set `H` of two-sided hyperbolic regular points for `scheduleMap A d`. -/
def scheduleRegSet (A : ℝ) (d : SineSchedule) : Set (Fin d.period × RadianTorus) :=
  { z | ∃ E Y : ℝ × ℝ, ∃ χ : ℝ, IsScheduleRegular A d z E Y χ }

/-- Borel measurable Lyapunov exponent selector on `Fin d.period × RadianTorus`. -/
noncomputable def scheduleChiSel (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ℝ :=
  realBoundedLim fun n =>
    Real.log (sl2OpNorm (cocycleFwd (scheduleMap A d) (scheduleDerivMat A d) z n)) / (n : ℝ)

/-- Borel measurable unit stable vector selector (`normSq2 = 1` everywhere). -/
noncomputable def scheduleYSel (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  unitizeFallback (oseledetsLimitDir fun n =>
    cocycleFwd (scheduleMap A d) (scheduleDerivMat A d) z n)

/-- Borel measurable unit unstable vector selector (`normSq2 = 1` everywhere). -/
noncomputable def scheduleERaw (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  unitizeFallback (oseledetsLimitDir fun n =>
    cocycleFwd (scheduleInvMap A d) (scheduleInvDerivMat A d) z n)

/-- Borel measurable unstable vector normalized against `y` so `d₀ * det2 E y = 1`. -/
noncomputable def scheduleUniqueE (A : ℝ) (d : SineSchedule) (d₀ : ℝ)
    (z : Fin d.period × RadianTorus) (y : ℝ × ℝ) : ℝ × ℝ :=
  (d₀ * det2 (scheduleERaw A d z) y)⁻¹ • scheduleERaw A d z

/-- Borel measurable unstable vector normalized against `scheduleYSel A d z`. -/
noncomputable def scheduleESel (A : ℝ) (d : SineSchedule) (d₀ : ℝ)
    (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  scheduleUniqueE A d d₀ z (scheduleYSel A d z)

lemma measurable_scheduleChiSel (A : ℝ) (d : SineSchedule) :
    Measurable (scheduleChiSel A d) :=
  measurable_realBoundedLim fun n =>
    (Real.measurable_log.comp (continuous_sl2OpNorm.measurable.comp
      (measurable_cocycleFwd (measurable_scheduleMap A d)
        (measurable_scheduleDerivMat A d) n))).div_const (n : ℝ)

lemma measurable_scheduleYSel (A : ℝ) (d : SineSchedule) :
    Measurable (scheduleYSel A d) :=
  measurable_unitizeFallback.comp (measurable_oseledetsLimitDir
    (measurable_cocycleFwd (measurable_scheduleMap A d) (measurable_scheduleDerivMat A d)))

lemma measurable_scheduleERaw (A : ℝ) (d : SineSchedule) :
    Measurable (scheduleERaw A d) :=
  measurable_unitizeFallback.comp (measurable_oseledetsLimitDir
    (measurable_cocycleFwd (measurable_scheduleInvMap A d) (measurable_scheduleInvDerivMat A d)))

lemma measurable_scheduleUniqueE_comp {α : Type*} [MeasurableSpace α]
    (A : ℝ) (d : SineSchedule) (d₀ : ℝ)
    {f : α → Fin d.period × RadianTorus} {g : α → ℝ × ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => scheduleUniqueE A d d₀ (f a) (g a)) := by
  have hE : Measurable (fun a => scheduleERaw A d (f a)) :=
    (measurable_scheduleERaw A d).comp hf
  have hdet : Measurable (fun a =>
      (d₀ * ((scheduleERaw A d (f a)).1 * (g a).2 - (scheduleERaw A d (f a)).2 * (g a).1))⁻¹) :=
    (measurable_const.mul (((hE.fst).mul hg.snd).sub ((hE.snd).mul hg.fst))).inv
  exact (hdet.mul hE.fst).prodMk (hdet.mul hE.snd)

lemma measurable_scheduleUniqueE (A : ℝ) (d : SineSchedule) (d₀ : ℝ) :
    Measurable (fun p : (Fin d.period × RadianTorus) × (ℝ × ℝ) =>
      scheduleUniqueE A d d₀ p.1 p.2) :=
  measurable_scheduleUniqueE_comp A d d₀ measurable_fst measurable_snd

lemma measurable_scheduleESel (A : ℝ) (d : SineSchedule) (d₀ : ℝ) :
    Measurable (scheduleESel A d d₀) :=
  measurable_scheduleUniqueE_comp A d d₀ measurable_id (measurable_scheduleYSel A d)

lemma normSq2_scheduleYSel (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    normSq2 (scheduleYSel A d z) = 1 :=
  sl2NormSq2_unitizeFallback _

lemma normSq2_scheduleERaw (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    normSq2 (scheduleERaw A d z) = 1 :=
  sl2NormSq2_unitizeFallback _

private lemma matApp_ne_zero_of_det_sq_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.det ^ 2 = 1) {v : ℝ × ℝ} (hv : v ≠ 0) :
    matApp M v ≠ 0 := by
  intro h0
  have hne : M.det ≠ 0 := fun h => by rw [h] at hM; norm_num at hM
  have hrec : sl2MatApp (M⁻¹ * M) v = 0 := by
    rw [sl2MatApp_mul]
    change sl2MatApp M⁻¹ (matApp M v) = 0
    rw [h0]; simp [sl2MatApp]
  rw [(sl2Mat_mul_inv hne).2, sl2MatApp_one] at hrec
  exact hv hrec

private lemma norm2_ne_zero_of_ne_zero {w : ℝ × ℝ} (hw : w ≠ 0) : norm2 w ≠ 0 := by
  intro h0
  have hsq : normSq2 w ≤ 0 := by
    by_contra hgt
    exact (Real.sqrt_pos.mpr (not_le.mp hgt)).ne' h0
  dsimp [normSq2] at hsq
  exact hw (Prod.ext (by simp; nlinarith [sq_nonneg w.1, sq_nonneg w.2])
    (by simp; nlinarith [sq_nonneg w.1, sq_nonneg w.2]))

private lemma normSq2_unitize_of_ne_zero {w : ℝ × ℝ} (hw : norm2 w ≠ 0) :
    normSq2 ((norm2 w)⁻¹ • w) = 1 := by
  have hn : sl2Norm2 ((norm2 w)⁻¹ • w) = 1 := by
    rw [sl2Norm2_smul, abs_inv]
    change |sl2Norm2 w|⁻¹ * sl2Norm2 w = 1
    rw [abs_of_nonneg (sl2Norm2_nonneg w)]
    exact inv_mul_cancel₀ hw
  rw [show normSq2 ((norm2 w)⁻¹ • w) = sl2NormSq2 ((norm2 w)⁻¹ • w) from rfl,
    ← sl2Norm2_sq, hn, one_pow]

private lemma tendsto_rate_smul {T_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ n, (T_seq n).det ^ 2 = 1) {v : ℝ × ℝ} (hv0 : v ≠ 0)
    {c L : ℝ} (hc : c ≠ 0)
    (hv : Tendsto (fun n : ℕ => Real.log (norm2 (matApp (T_seq n) v)) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log (norm2 (matApp (T_seq n) (c • v))) / (n : ℝ)) atTop (𝓝 L) := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hsum : Tendsto (fun n : ℕ =>
      Real.log |c| / (n : ℝ) + Real.log (norm2 (matApp (T_seq n) v)) / (n : ℝ))
      atTop (𝓝 L) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hv
  refine hsum.congr fun n => ?_
  have hw_ne : norm2 (matApp (T_seq n) v) ≠ 0 :=
    norm2_ne_zero_of_ne_zero (matApp_ne_zero_of_det_sq_one (hdet n) hv0)
  have hsm : norm2 (matApp (T_seq n) (c • v)) = |c| * norm2 (matApp (T_seq n) v) := by
    change sl2Norm2 (sl2MatApp (T_seq n) (c • v)) = |c| * sl2Norm2 (sl2MatApp (T_seq n) v)
    rw [sl2MatApp_smul, sl2Norm2_smul]
  rw [hsm, Real.log_mul hc_pos.ne' hw_ne, add_div]

/-- Pointwise recovery of `(χ, Y_line, E_line, E_unique)` by the Borel selectors at **every**
`IsScheduleRegular` point `z`. -/
theorem scheduleSel_spec_of_regular {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) :
    scheduleChiSel A d z = χ ∧
    det2 (scheduleYSel A d z) Y = 0 ∧
    det2 (scheduleERaw A d z) E = 0 ∧
    det2 (scheduleERaw A d z) (scheduleYSel A d z) ≠ 0 ∧
    IsScheduleRegular A d z (scheduleERaw A d z) (scheduleYSel A d z) (scheduleChiSel A d z) ∧
    (∀ u : ℝ × ℝ, normSq2 u = 1 → det2 (scheduleYSel A d z) u ≠ 0 →
      Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) u)) /
          (n : ℝ)) atTop (𝓝 χ)) ∧
    (∀ d₀ : ℝ, d₀ ≠ 0 →
      d₀ * det2 (scheduleESel A d d₀ z) (scheduleYSel A d z) = 1 ∧
      IsScheduleRegular A d z (scheduleESel A d d₀ z) (scheduleYSel A d z)
        (scheduleChiSel A d z) ∧
      (d₀ * det2 E Y = 1 → E = scheduleUniqueE A d d₀ z Y)) := by
  rcases hreg with ⟨hχ, hEY, hfE, hfY, hbE, hbY⟩
  have hdet_fwd1 : ∀ x, (scheduleDerivMat A d x).det ^ 2 = 1 := fun x => by
    rw [scheduleDerivMat_det]; norm_num
  have hdet_bwd1 : ∀ x, (scheduleInvDerivMat A d x).det ^ 2 = 1 := fun x => by
    rw [scheduleInvDerivMat_det]; norm_num
  have hdet_fwd : ∀ n, (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).det ^ 2 = 1 :=
    fun n => by rw [cocycleProdGen_eq_cocycleFwd]; exact det_sq_cocycleFwd _ hdet_fwd1 z n
  have hdet_bwd : ∀ n,
      (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n).det ^ 2 = 1 :=
    fun n => by rw [cocycleProdGen_eq_cocycleFwd]; exact det_sq_cocycleFwd _ hdet_bwd1 z n
  have hop_fwd0 := tendsto_log_sl2OpNorm_of_basis_rates hdet_fwd hχ hEY hfE hfY
  have hop_fwd : Tendsto (fun n : ℕ =>
      Real.log (sl2OpNorm (cocycleFwd (scheduleMap A d) (scheduleDerivMat A d) z n)) / (n : ℝ))
      atTop (𝓝 χ) :=
    hop_fwd0.congr fun n => by rw [cocycleProdGen_eq_cocycleFwd]
  have hBY : det2 Y E ≠ 0 := by intro h0; apply hEY; dsimp [det2] at h0 ⊢; linarith
  have hop_bwd0 := tendsto_log_sl2OpNorm_of_basis_rates hdet_bwd hχ hBY hbY hbE
  have hop_bwd : Tendsto (fun n : ℕ =>
      Real.log (sl2OpNorm (cocycleFwd (scheduleInvMap A d) (scheduleInvDerivMat A d) z n)) /
        (n : ℝ)) atTop (𝓝 χ) :=
    hop_bwd0.congr fun n => by rw [cocycleProdGen_eq_cocycleFwd]
  have hchi_eq : scheduleChiSel A d z = χ :=
    realBoundedLim_eq_of_tendsto (fun n => by
      have hn : 0 ≤ Real.log (sl2OpNorm
          (cocycleFwd (scheduleMap A d) (scheduleDerivMat A d) z n)) / (n : ℝ) :=
        div_nonneg (Real.log_nonneg (sl2OpNorm_ge_one_of_det_sq_one
          (det_sq_cocycleFwd _ hdet_fwd1 z n))) (Nat.cast_nonneg n)
      linarith) hop_fwd
  -- Forward deterministic Oseledets at `z`
  let Af_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k => scheduleDerivMat A d ((scheduleMap A d)^[k] z)
  have hseq_f : (fun n => cocycleFwd (scheduleMap A d) (scheduleDerivMat A d) z n) =
      fun n => cocycleFwd Nat.succ Af_seq 0 n :=
    funext (cocycleFwd_eq_seq (scheduleMap A d) (scheduleDerivMat A d) z)
  obtain ⟨hYf_unit, hYf_contr0, hYf_exp0⟩ := deterministic_sl2_oseledets
    (fun k => hdet_fwd1 _) hχ (hop_fwd.congr fun n => by rw [cocycleFwd_eq_seq])
    (tendsto_log_step_opNorm_zero A d z).1
  have hYsel_eq : scheduleYSel A d z = oseledetsLimitDir (fun n => cocycleFwd Nat.succ Af_seq 0 n) := by
    dsimp only [scheduleYSel]; rw [hseq_f, unitizeFallback_of_unit hYf_unit]
  have hYf_contr : Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
        (scheduleYSel A d z))) / (n : ℝ)) atTop (𝓝 (-χ)) :=
    hYf_contr0.congr fun n => by
      dsimp only
      rw [hYsel_eq, ← cocycleFwd_eq_seq, ← cocycleProdGen_eq_cocycleFwd]; rfl
  have hYf_exp : ∀ u : ℝ × ℝ, normSq2 u = 1 → det2 (scheduleYSel A d z) u ≠ 0 →
      Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) u)) /
          (n : ℝ)) atTop (𝓝 χ) := fun u hu hne =>
    (hYf_exp0 u hu (by change det2 (scheduleYSel A d z) u ≠ 0 at hne; rwa [← hYsel_eq])).congr
      fun n => by
        dsimp only
        rw [← cocycleFwd_eq_seq, ← cocycleProdGen_eq_cocycleFwd]; rfl
  -- Backward deterministic Oseledets at `z`
  let Ab_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k => scheduleInvDerivMat A d ((scheduleInvMap A d)^[k] z)
  have hseq_b : (fun n => cocycleFwd (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) =
      fun n => cocycleFwd Nat.succ Ab_seq 0 n :=
    funext (cocycleFwd_eq_seq (scheduleInvMap A d) (scheduleInvDerivMat A d) z)
  obtain ⟨hEb_unit, hEb_contr0, hEb_exp0⟩ := deterministic_sl2_oseledets
    (fun k => hdet_bwd1 _) hχ (hop_bwd.congr fun n => by rw [cocycleFwd_eq_seq])
    (tendsto_log_step_opNorm_zero A d z).2
  have hEraw_eq : scheduleERaw A d z = oseledetsLimitDir (fun n => cocycleFwd Nat.succ Ab_seq 0 n) := by
    dsimp only [scheduleERaw]; rw [hseq_b, unitizeFallback_of_unit hEb_unit]
  have hEb_contr : Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n)
        (scheduleERaw A d z))) / (n : ℝ)) atTop (𝓝 (-χ)) :=
    hEb_contr0.congr fun n => by
      dsimp only
      rw [hEraw_eq, ← cocycleFwd_eq_seq, ← cocycleProdGen_eq_cocycleFwd]; rfl
  have hEb_exp : ∀ u : ℝ × ℝ, normSq2 u = 1 → det2 (scheduleERaw A d z) u ≠ 0 →
      Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n)
          u)) / (n : ℝ)) atTop (𝓝 χ) := fun u hu hne =>
    (hEb_exp0 u hu (by change det2 (scheduleERaw A d z) u ≠ 0 at hne; rwa [← hEraw_eq])).congr
      fun n => by
        dsimp only
        rw [← cocycleFwd_eq_seq, ← cocycleProdGen_eq_cocycleFwd]; rfl
  -- Collinearity `det2 (scheduleYSel A d z) Y = 0` and `det2 (scheduleERaw A d z) E = 0`
  have hY_ne : Y ≠ 0 := by intro h0; apply hEY; simp [h0, det2]
  have hE_ne : E ≠ 0 := by intro h0; apply hEY; simp [h0, det2]
  have hY_norm_ne : norm2 Y ≠ 0 := norm2_ne_zero_of_ne_zero hY_ne
  have hE_norm_ne : norm2 E ≠ 0 := norm2_ne_zero_of_ne_zero hE_ne
  have hcol_of_contr : ∀ {T_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {v₀ w : ℝ × ℝ},
      (∀ n, (T_seq n).det ^ 2 = 1) → w ≠ 0 →
      (∀ u : ℝ × ℝ, normSq2 u = 1 → det2 v₀ u ≠ 0 →
        Tendsto (fun n : ℕ => Real.log (norm2 (matApp (T_seq n) u)) / (n : ℝ)) atTop (𝓝 χ)) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (T_seq n) w)) / (n : ℝ)) atTop (𝓝 (-χ)) →
      det2 v₀ w = 0 := by
    intro T_seq v₀ w hdet hw hexp hcontr
    have hnw : norm2 w ≠ 0 := norm2_ne_zero_of_ne_zero hw
    by_contra hne
    have hu_ne : det2 v₀ ((norm2 w)⁻¹ • w) ≠ 0 := fun h0 => hne <|
      (mul_eq_zero.mp ((show (norm2 w)⁻¹ * det2 v₀ w = det2 v₀ ((norm2 w)⁻¹ • w) by
        dsimp [det2]; ring).trans h0)).resolve_left (inv_ne_zero hnw)
    linarith [tendsto_nhds_unique (hexp _ (normSq2_unitize_of_ne_zero hnw) hu_ne)
      (tendsto_rate_smul hdet hw (inv_ne_zero hnw) hcontr)]
  have hdet_YY : det2 (scheduleYSel A d z) Y = 0 := hcol_of_contr hdet_fwd hY_ne hYf_exp hfY
  have hdet_EE : det2 (scheduleERaw A d z) E = 0 := hcol_of_contr hdet_bwd hE_ne hEb_exp hbE
  -- Extract nonzero scalars `Y = cY • Y_sel` and `E = cE • E_raw`
  obtain ⟨hY_col, hcY_abs⟩ := collinear_unit_eq (normSq2_scheduleYSel A d z) hdet_YY
  obtain ⟨hE_col, hcE_abs⟩ := collinear_unit_eq (normSq2_scheduleERaw A d z) hdet_EE
  set cY := sl2Inner2 (scheduleYSel A d z) Y
  set cE := sl2Inner2 (scheduleERaw A d z) E
  have hcY_ne : cY ≠ 0 := fun h0 => hY_norm_ne (by
    have : |cY| = norm2 Y := hcY_abs
    rw [h0, abs_zero] at this; exact this.symm)
  have hcE_ne : cE ≠ 0 := fun h0 => hE_norm_ne (by
    have : |cE| = norm2 E := hcE_abs
    rw [h0, abs_zero] at this; exact this.symm)
  have hEY_sel_ne : det2 (scheduleERaw A d z) (scheduleYSel A d z) ≠ 0 := by
    intro h0; apply hEY
    rw [hE_col, hY_col]
    have : det2 (cE • scheduleERaw A d z) (cY • scheduleYSel A d z) =
        (cE * cY) * det2 (scheduleERaw A d z) (scheduleYSel A d z) := by dsimp [det2]; ring
    rw [this, h0, mul_zero]
  have hYsel_ne : scheduleYSel A d z ≠ 0 := by
    intro h0; apply hEY_sel_ne; simp [h0, det2]
  have hEraw_ne : scheduleERaw A d z ≠ 0 := by
    intro h0; apply hEY_sel_ne; simp [h0, det2]
  have hEf_exp : Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
        (scheduleERaw A d z))) / (n : ℝ)) atTop (𝓝 χ) :=
    hYf_exp (scheduleERaw A d z) (normSq2_scheduleERaw A d z)
      (fun h0 => hEY_sel_ne (by dsimp [det2] at h0 ⊢; linarith))
  have hYb_exp : Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n)
        (scheduleYSel A d z))) / (n : ℝ)) atTop (𝓝 χ) :=
    hEb_exp (scheduleYSel A d z) (normSq2_scheduleYSel A d z) hEY_sel_ne
  have hreg_raw : IsScheduleRegular A d z
      (scheduleERaw A d z) (scheduleYSel A d z) (scheduleChiSel A d z) := by
    rw [hchi_eq]
    exact ⟨hχ, hEY_sel_ne, hEf_exp, hYf_contr, hEb_contr, hYb_exp⟩
  refine ⟨hchi_eq, hdet_YY, hdet_EE, hEY_sel_ne, hreg_raw, hYf_exp, fun d₀ hd₀ => ?_⟩
  set α_d := (d₀ * det2 (scheduleERaw A d z) (scheduleYSel A d z))⁻¹
  have hα_ne : α_d ≠ 0 := inv_ne_zero (mul_ne_zero hd₀ hEY_sel_ne)
  have hbr_sel : d₀ * det2 (scheduleESel A d d₀ z) (scheduleYSel A d z) = 1 := by
    dsimp only [scheduleESel, scheduleUniqueE]
    have : d₀ * det2 (α_d • scheduleERaw A d z) (scheduleYSel A d z) =
        α_d * (d₀ * det2 (scheduleERaw A d z) (scheduleYSel A d z)) := by dsimp [det2]; ring
    rw [this]
    exact inv_mul_cancel₀ (mul_ne_zero hd₀ hEY_sel_ne)
  have hreg_sel : IsScheduleRegular A d z
      (scheduleESel A d d₀ z) (scheduleYSel A d z) (scheduleChiSel A d z) := by
    rw [hchi_eq]
    refine ⟨hχ, fun h0 => by rw [h0, mul_zero] at hbr_sel; exact zero_ne_one hbr_sel,
      tendsto_rate_smul hdet_fwd hEraw_ne hα_ne hEf_exp, hYf_contr,
      tendsto_rate_smul hdet_bwd hEraw_ne hα_ne hEb_contr, hYb_exp⟩
  refine ⟨hbr_sel, hreg_sel, fun hbr_EY => ?_⟩
  have hbr_cE : cE * (d₀ * det2 (scheduleERaw A d z) Y) = 1 := by
    calc cE * (d₀ * det2 (scheduleERaw A d z) Y)
        = d₀ * det2 (cE • scheduleERaw A d z) Y := by dsimp [det2]; ring
      _ = d₀ * det2 E Y := by rw [← hE_col]
      _ = 1 := hbr_EY
  have hcE_inv : cE = (d₀ * det2 (scheduleERaw A d z) Y)⁻¹ :=
    eq_inv_of_mul_eq_one_left hbr_cE
  dsimp only [scheduleUniqueE]
  rw [← hcE_inv, ← hE_col]

lemma mem_scheduleRegSet_iff_sel (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) :
    z ∈ scheduleRegSet A d ↔
      IsScheduleRegular A d z (scheduleERaw A d z) (scheduleYSel A d z) (scheduleChiSel A d z) :=
  ⟨fun ⟨_, _, _, h⟩ => (scheduleSel_spec_of_regular h).2.2.2.2.1,
   fun h => ⟨_, _, _, h⟩⟩

theorem measurableSet_scheduleRegSet (A : ℝ) (d : SineSchedule) :
    MeasurableSet (scheduleRegSet A d) := by
  have hEq : scheduleRegSet A d =
      { z | 0 < scheduleChiSel A d z } ∩
      ({ z | det2 (scheduleERaw A d z) (scheduleYSel A d z) ≠ 0 } ∩
       ({ z | Tendsto (fun n : ℕ =>
            Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
              (scheduleERaw A d z))) / (n : ℝ)) atTop (𝓝 (scheduleChiSel A d z)) } ∩
        ({ z | Tendsto (fun n : ℕ =>
            Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
              (scheduleYSel A d z))) / (n : ℝ)) atTop (𝓝 (-scheduleChiSel A d z)) } ∩
         ({ z | Tendsto (fun n : ℕ =>
            Real.log (norm2 (matApp
              (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n)
              (scheduleERaw A d z))) / (n : ℝ)) atTop (𝓝 (-scheduleChiSel A d z)) } ∩
          { z | Tendsto (fun n : ℕ =>
            Real.log (norm2 (matApp
              (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n)
              (scheduleYSel A d z))) / (n : ℝ)) atTop (𝓝 (scheduleChiSel A d z)) })))) := by
    ext z
    rw [mem_scheduleRegSet_iff_sel]
    simp only [IsScheduleRegular, mem_inter_iff, mem_ofPred]
  rw [hEq]
  have hchi := measurable_scheduleChiSel A d
  have hY := measurable_scheduleYSel A d
  have hE := measurable_scheduleERaw A d
  have hdet_m : Measurable (fun z => det2 (scheduleERaw A d z) (scheduleYSel A d z)) :=
    (hE.fst.mul hY.snd).sub (hE.snd.mul hY.fst)
  have hrate_m : ∀ (f : Fin d.period × RadianTorus → Fin d.period × RadianTorus)
      (M : Fin d.period × RadianTorus → Matrix (Fin 2) (Fin 2) ℝ)
      (v : Fin d.period × RadianTorus → ℝ × ℝ),
      Measurable f → Measurable M → Measurable v → ∀ n : ℕ,
      Measurable (fun z =>
        Real.log (norm2 (matApp (cocycleProdGen f M z n) (v z))) / (n : ℝ)) := by
    intro f M v hf hM hv n
    have hcoc : Measurable (fun z => cocycleProdGen f M z n) := by
      have : (fun z => cocycleProdGen f M z n) = fun z => cocycleFwd f M z n :=
        funext fun z => cocycleProdGen_eq_cocycleFwd f M z n
      rw [this]; exact measurable_cocycleFwd hf hM n
    rw [measurable_matrix_iff] at hcoc
    have ha1 := ((hcoc 0 0).mul hv.fst).add ((hcoc 0 1).mul hv.snd)
    have ha2 := ((hcoc 1 0).mul hv.fst).add ((hcoc 1 1).mul hv.snd)
    have hnorm := Real.continuous_sqrt.measurable.comp ((ha1.pow_const 2).add (ha2.pow_const 2))
    exact (Real.measurable_log.comp hnorm).div_const (n : ℝ)
  have hm1 : MeasurableSet { z | 0 < scheduleChiSel A d z } :=
    measurableSet_lt measurable_const hchi
  have hm2 : MeasurableSet { z | det2 (scheduleERaw A d z) (scheduleYSel A d z) ≠ 0 } :=
    (measurableSet_eq_fun hdet_m measurable_const).compl
  have hm3 := measurableSet_tendsto_real
    (hrate_m _ _ _ (measurable_scheduleMap A d) (measurable_scheduleDerivMat A d) hE) hchi
  have hm4 := measurableSet_tendsto_real
    (hrate_m _ _ _ (measurable_scheduleMap A d) (measurable_scheduleDerivMat A d) hY) hchi.neg
  have hm5 := measurableSet_tendsto_real
    (hrate_m _ _ _ (measurable_scheduleInvMap A d) (measurable_scheduleInvDerivMat A d) hE)
    hchi.neg
  have hm6 := measurableSet_tendsto_real
    (hrate_m _ _ _ (measurable_scheduleInvMap A d) (measurable_scheduleInvDerivMat A d) hY) hchi
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm5.inter hm6))))

/-- Any nonzero vector `y` at `z ∈ scheduleRegSet A d` with bounded forward transported norms
lies on the stable line and has unique regular complement `scheduleUniqueE A d d₀ z y`. -/
theorem isScheduleRegular_of_regSet_and_bounded_fwd {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {y : ℝ × ℝ} (hy : y ≠ 0) {d₀ : ℝ} (hd₀ : d₀ ≠ 0)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ,
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) y) ≤ C) :
    det2 (scheduleYSel A d z) y = 0 ∧
    d₀ * det2 (scheduleUniqueE A d d₀ z y) y = 1 ∧
    IsScheduleRegular A d z (scheduleUniqueE A d d₀ z y) y (scheduleChiSel A d z) := by
  have hreg_raw := (mem_scheduleRegSet_iff_sel A d z).mp hz
  obtain ⟨_, _, _, hEY_ne, _, hYf_exp, _⟩ := scheduleSel_spec_of_regular hreg_raw
  rcases hreg_raw with ⟨hχ, _, hfE, hfY, hbE, hbY⟩
  have hdet_fwd : ∀ n, (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).det ^ 2 = 1 :=
    fun n => by
      rw [cocycleProdGen_eq_cocycleFwd]
      exact det_sq_cocycleFwd _ (fun x => by rw [scheduleDerivMat_det]; norm_num) z n
  have hdet_bwd : ∀ n,
      (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n).det ^ 2 = 1 :=
    fun n => by
      rw [cocycleProdGen_eq_cocycleFwd]
      exact det_sq_cocycleFwd _ (fun x => by rw [scheduleInvDerivMat_det]; norm_num) z n
  obtain ⟨C, hC⟩ := hbdd
  have hy_norm_ne : norm2 y ≠ 0 := norm2_ne_zero_of_ne_zero hy
  have hdet_Yy : det2 (scheduleYSel A d z) y = 0 := by
    by_contra hne
    let uy := (norm2 y)⁻¹ • y
    have huy_unit : normSq2 uy = 1 := normSq2_unitize_of_ne_zero hy_norm_ne
    have huy_ne : det2 (scheduleYSel A d z) uy ≠ 0 := by
      intro h0; apply hne
      have : det2 (scheduleYSel A d z) uy = (norm2 y)⁻¹ * det2 (scheduleYSel A d z) y := by
        dsimp [uy, det2]; ring
      rw [this] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hy_norm_ne)
    have hexp := hYf_exp uy huy_unit huy_ne
    have hy_exp : Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) y)) /
          (n : ℝ)) atTop (𝓝 (scheduleChiSel A d z)) := by
      have hsm := tendsto_rate_smul hdet_fwd (v := uy)
        (fun h0 => by rw [h0] at huy_unit; norm_num [normSq2] at huy_unit) hy_norm_ne hexp
      refine hsm.congr fun n => ?_
      have : norm2 y • uy = y := by dsimp [uy]; rw [smul_smul, mul_inv_cancel₀ hy_norm_ne, one_smul]
      rw [this]
    have hub_lim : Tendsto (fun n : ℕ => Real.log (max C 1) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hle_zero : scheduleChiSel A d z ≤ 0 := by
      refine le_of_tendsto_of_tendsto hy_exp hub_lim ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      have hw_pos : 0 < norm2
          (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) y) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _)
          (Ne.symm (norm2_ne_zero_of_ne_zero (matApp_ne_zero_of_det_sq_one (hdet_fwd n) hy)))
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hw_pos ((hC n).trans (le_max_left _ _))) (Nat.cast_nonneg n)
    linarith
  obtain ⟨hy_col, hcy_abs⟩ := collinear_unit_eq (normSq2_scheduleYSel A d z) hdet_Yy
  set cy := sl2Inner2 (scheduleYSel A d z) y
  have hcy_ne : cy ≠ 0 := fun h0 => hy_norm_ne (by
    have : |cy| = norm2 y := hcy_abs
    rw [h0, abs_zero] at this; exact this.symm)
  have hEy_ne : det2 (scheduleERaw A d z) y ≠ 0 := by
    rw [hy_col]
    have : det2 (scheduleERaw A d z) (cy • scheduleYSel A d z) =
        cy * det2 (scheduleERaw A d z) (scheduleYSel A d z) := by dsimp [det2]; ring
    rw [this]; exact mul_ne_zero hcy_ne hEY_ne
  set α_y := (d₀ * det2 (scheduleERaw A d z) y)⁻¹
  have hαy_ne : α_y ≠ 0 := inv_ne_zero (mul_ne_zero hd₀ hEy_ne)
  have hbr_y : d₀ * det2 (scheduleUniqueE A d d₀ z y) y = 1 := by
    dsimp only [scheduleUniqueE]
    have : d₀ * det2 (α_y • scheduleERaw A d z) y =
        α_y * (d₀ * det2 (scheduleERaw A d z) y) := by dsimp [det2]; ring
    rw [this]; exact inv_mul_cancel₀ (mul_ne_zero hd₀ hEy_ne)
  have hYsel_ne : scheduleYSel A d z ≠ 0 := by intro h0; apply hEY_ne; simp [h0, det2]
  have hEraw_ne : scheduleERaw A d z ≠ 0 := by intro h0; apply hEY_ne; simp [h0, det2]
  refine ⟨hdet_Yy, hbr_y, hχ, fun h0 => by rw [h0, mul_zero] at hbr_y; exact zero_ne_one hbr_y,
    tendsto_rate_smul hdet_fwd hEraw_ne hαy_ne hfE,
    by rw [hy_col]; exact tendsto_rate_smul hdet_fwd hYsel_ne hcy_ne hfY,
    tendsto_rate_smul hdet_bwd hEraw_ne hαy_ne hbE,
    by rw [hy_col]; exact tendsto_rate_smul hdet_bwd hYsel_ne hcy_ne hbY⟩

private lemma tendsto_div_shift_right {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => a (n + 1) / (n : ℝ)) atTop (𝓝 L) := by
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have hrat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hne]
  have hmul := h1.mul hrat
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]; field_simp [hne1]

private lemma tendsto_div_shift_left {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => a n / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) := by
  have hrat : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [sub_zero] at h0
    exact h0.congr fun n => by
      have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hne1]; ring
  have hmul := h.mul hrat
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

private lemma tendsto_cocycle_step_fwd {α : Type*} (f : α → α)
    (Mf : α → Matrix (Fin 2) (Fin 2) ℝ) (z : α) (v : ℝ × ℝ) {L : ℝ}
    (hv : Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen f Mf z n) v)) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen f Mf (f z) n) (matApp (Mf z) v))) / (n : ℝ))
      atTop (𝓝 L) := by
  refine (tendsto_div_shift_right hv).congr fun n => ?_
  have hcoc : cocycleProdGen f Mf z (n + 1) = cocycleProdGen f Mf (f z) n * Mf z := by
    rw [cocycleProdGen_eq_cocycleFwd, cocycleProdGen_eq_cocycleFwd,
      show n + 1 = 1 + n by omega, cocycleFwd_add]
    dsimp only [cocycleFwd]
    rw [Function.iterate_zero, id_eq, Matrix.mul_one, Function.iterate_one]
  have happ : matApp (cocycleProdGen f Mf z (n + 1)) v =
      matApp (cocycleProdGen f Mf (f z) n) (matApp (Mf z) v) := by
    rw [hcoc]; change sl2MatApp (_ * Mf z) v = _; rw [sl2MatApp_mul]; rfl
  rw [happ]

private lemma tendsto_cocycle_step_bwd {α : Type*} (f g : α → α)
    (Mf Mg : α → Matrix (Fin 2) (Fin 2) ℝ) (z : α)
    (hgf : g (f z) = z) (hM : Mg (f z) * Mf z = 1) (v : ℝ × ℝ) {L : ℝ}
    (hv : Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen g Mg z n) v)) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen g Mg (f z) n) (matApp (Mf z) v))) / (n : ℝ))
      atTop (𝓝 L) := by
  have hsh := (tendsto_div_shift_left hv).comp (Filter.tendsto_sub_atTop_nat 1)
  refine hsh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Function.comp_apply, Nat.add_sub_cancel]
  have hcoc : cocycleProdGen g Mg (f z) (n + 1) * Mf z = cocycleProdGen g Mg z n := by
    rw [cocycleProdGen_eq_cocycleFwd, cocycleProdGen_eq_cocycleFwd,
      show n + 1 = 1 + n by omega, cocycleFwd_add]
    have h1 : g^[1] (f z) = z := hgf
    have hc1 : cocycleFwd g Mg (f z) 1 = Mg (f z) := by
      dsimp only [cocycleFwd]; rw [Function.iterate_zero, id_eq, Matrix.mul_one]
    rw [h1, hc1, Matrix.mul_assoc, hM, Matrix.mul_one]
  have happ : matApp (cocycleProdGen g Mg (f z) (n + 1)) (matApp (Mf z) v) =
      matApp (cocycleProdGen g Mg z n) v := by
    change sl2MatApp _ (sl2MatApp (Mf z) v) = _; rw [← sl2MatApp_mul, hcoc]; rfl
  rw [happ]

/-- Strict forward invariance of `IsScheduleRegular` under `(scheduleMap A d, scheduleDerivMat A d)`. -/
lemma isScheduleRegular_scheduleMap {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) :
    IsScheduleRegular A d (scheduleMap A d z)
      (matApp (scheduleDerivMat A d z) E) (matApp (scheduleDerivMat A d z) Y) χ := by
  rcases hreg with ⟨hχ, hEY, hfE, hfY, hbE, hbY⟩
  have hM_det : (scheduleDerivMat A d z).det = 1 := scheduleDerivMat_det A d z
  have hEY' : det2 (matApp (scheduleDerivMat A d z) E) (matApp (scheduleDerivMat A d z) Y) ≠ 0 := by
    rw [show det2 (matApp (scheduleDerivMat A d z) E) (matApp (scheduleDerivMat A d z) Y) =
      (scheduleDerivMat A d z).det * det2 E Y from sl2Det2_matApp _ E Y, hM_det, one_mul]
    exact hEY
  have hinvM : scheduleInvDerivMat A d (scheduleMap A d z) * scheduleDerivMat A d z = 1 := by
    dsimp only [scheduleInvDerivMat]; rw [scheduleInvMap_scheduleMap]
    exact (sl2Mat_mul_inv (by rw [hM_det]; exact one_ne_zero)).2
  exact ⟨hχ, hEY',
    tendsto_cocycle_step_fwd _ _ z E hfE, tendsto_cocycle_step_fwd _ _ z Y hfY,
    tendsto_cocycle_step_bwd _ _ _ _ z (scheduleInvMap_scheduleMap A d z) hinvM E hbE,
    tendsto_cocycle_step_bwd _ _ _ _ z (scheduleInvMap_scheduleMap A d z) hinvM Y hbY⟩

/-- Strict backward invariance of `IsScheduleRegular` under `scheduleInvMap A d`. -/
lemma isScheduleRegular_scheduleInvMap {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) :
    IsScheduleRegular A d (scheduleInvMap A d z)
      (matApp (scheduleInvDerivMat A d z) E) (matApp (scheduleInvDerivMat A d z) Y) χ := by
  rcases hreg with ⟨hχ, hEY, hfE, hfY, hbE, hbY⟩
  have hMinv_det : (scheduleInvDerivMat A d z).det = 1 := scheduleInvDerivMat_det A d z
  have hEY' :
      det2 (matApp (scheduleInvDerivMat A d z) E) (matApp (scheduleInvDerivMat A d z) Y) ≠ 0 := by
    rw [show det2 (matApp (scheduleInvDerivMat A d z) E) (matApp (scheduleInvDerivMat A d z) Y) =
      (scheduleInvDerivMat A d z).det * det2 E Y from sl2Det2_matApp _ E Y, hMinv_det, one_mul]
    exact hEY
  have hinvM : scheduleDerivMat A d (scheduleInvMap A d z) * scheduleInvDerivMat A d z = 1 :=
    (sl2Mat_mul_inv (by rw [scheduleDerivMat_det]; exact one_ne_zero)).1
  exact ⟨hχ, hEY',
    tendsto_cocycle_step_bwd _ _ _ _ z (scheduleMap_scheduleInvMap A d z) hinvM E hfE,
    tendsto_cocycle_step_bwd _ _ _ _ z (scheduleMap_scheduleInvMap A d z) hinvM Y hfY,
    tendsto_cocycle_step_fwd _ _ z E hbE, tendsto_cocycle_step_fwd _ _ z Y hbY⟩

lemma mem_scheduleRegSet_map_iff (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) :
    scheduleMap A d z ∈ scheduleRegSet A d ↔ z ∈ scheduleRegSet A d := by
  constructor
  · rintro ⟨E, Y, χ, h⟩
    have := isScheduleRegular_scheduleInvMap h
    rw [scheduleInvMap_scheduleMap] at this
    exact ⟨_, _, _, this⟩
  · rintro ⟨E, Y, χ, h⟩
    exact ⟨_, _, _, isScheduleRegular_scheduleMap h⟩

lemma mem_scheduleRegSet_invMap_iff (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) :
    scheduleInvMap A d z ∈ scheduleRegSet A d ↔ z ∈ scheduleRegSet A d := by
  rw [← mem_scheduleRegSet_map_iff A d (scheduleInvMap A d z), scheduleMap_scheduleInvMap]

end SmallParameterStandardMap.Rigidity.R23
