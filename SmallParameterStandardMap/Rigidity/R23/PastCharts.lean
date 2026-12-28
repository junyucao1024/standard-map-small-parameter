module

public import SmallParameterStandardMap.Rigidity.R23.ShearBounds

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! #### Measurable `Nat.find + 1` selector, chart bins `chartBin`, `chartIdx`, and `L_chart` -/

lemma measurable_natFind_succ {α : Type*} [MeasurableSpace α] {S : ℕ → Set α}
    (hS : ∀ idx : ℕ, MeasurableSet (S idx)) :
    Measurable (β := ℕ) (fun x : α => by
      classical
      exact if h : ∃ idx : ℕ, x ∈ S idx then Nat.find h + 1 else 0) := by
  classical
  let f : α → ℕ := fun x => if h : ∃ idx : ℕ, x ∈ S idx then Nat.find h + 1 else 0
  change Measurable f
  have hpre_single : ∀ m : ℕ, MeasurableSet (f ⁻¹' {m}) := by
    intro m
    cases m with
    | zero =>
      have hEq : f ⁻¹' {0} = (⋃ idx : ℕ, S idx)ᶜ := by
        ext x
        simp only [f, mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
        split_ifs with h
        · simp [h]
        · simp [h]
      rw [hEq]
      exact (MeasurableSet.iUnion hS).compl
    | succ idx =>
      have hEq : f ⁻¹' {idx + 1} = S idx ∩ (⋃ j ∈ Finset.range idx, S j)ᶜ := by
        ext x
        simp only [f, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff,
          mem_iUnion, Finset.mem_range]
        constructor
        · intro hfx
          split_ifs at hfx with h
          have hfind : Nat.find h = idx := Nat.succ.inj hfx
          refine ⟨hfind ▸ Nat.find_spec h, ?_⟩
          rintro ⟨j, hj, hxj⟩
          exact Nat.find_min h (hfind.symm ▸ hj) hxj
        · rintro ⟨hx_idx, hmin⟩
          have h : ∃ k : ℕ, x ∈ S k := ⟨idx, hx_idx⟩
          split_ifs
          congr 1
          refine le_antisymm (Nat.find_min' h hx_idx) ?_
          by_contra hlt
          exact hmin ⟨Nat.find h, not_le.mp hlt, Nat.find_spec h⟩
      rw [hEq]
      exact (hS idx).inter (Finset.measurableSet_biUnion _ fun j _ => hS j).compl
  intro T _
  have hT_eq : f ⁻¹' T = ⋃ m : ℕ, if m ∈ T then f ⁻¹' {m} else ∅ := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hx; exact ⟨f x, by split_ifs; simp⟩
    · rintro ⟨m, hm⟩
      by_cases h : m ∈ T
      · simp [h] at hm; rwa [hm]
      · simp [h] at hm
  rw [hT_eq]
  refine MeasurableSet.iUnion fun m => ?_
  by_cases hm : m ∈ T
  · simp [hm, hpre_single m]
  · simp [hm]

lemma le_on_Icc_of_rat_Ioo {f : ℝ → ℝ} {M η : ℝ} (_hM : 0 < M)
    (hf : Continuous f)
    (hrat : ∀ q : ℚ, (q : ℝ) ∈ Ioo (-M) M → η ≤ f (q : ℝ)) :
    ∀ s ∈ Icc (-M) M, η ≤ f s := by
  intro s hs
  by_contra hnot
  have hlt : f s < η := not_le.mp hnot
  set ε := (η - f s) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := s)) ε hε
  have hlo_lt_hi : max (s - δ) (-M) < min (s + δ) M := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt_hi
  have hq_Ioo : (q : ℝ) ∈ Ioo (-M) M :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hq1, lt_of_lt_of_le hq2 (min_le_right _ _)⟩
  have hq_dist : dist (q : ℝ) s < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_left (s - δ) (-M)], by linarith [min_le_left (s + δ) M]⟩
  have hfs_close := hδ hq_dist
  rw [Real.dist_eq, abs_lt] at hfs_close
  have hq_ge := hrat q hq_Ioo
  dsimp [ε] at hfs_close
  linarith

noncomputable def safeBFam (B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  B_fam (if 0 < A then A else 1)

lemma safeBFam_of_pos (B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {A : ℝ} (hA : 0 < A) :
    safeBFam B_fam A = B_fam A := by
  dsimp [safeBFam]
  have h : (if 0 < A then A else 1) = A := by split_ifs; rfl
  rw [h]

lemma continuous_normSq2_matApp (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun v : ℝ × ℝ => normSq2 (matApp B v)) := by
  have hu1 : Continuous (fun v : ℝ × ℝ => B 0 0 * v.1 + B 0 1 * v.2) :=
    ((continuous_const : Continuous fun _ : ℝ × ℝ => B 0 0).mul continuous_fst).add
      ((continuous_const : Continuous fun _ : ℝ × ℝ => B 0 1).mul continuous_snd)
  have hu2 : Continuous (fun v : ℝ × ℝ => B 1 0 * v.1 + B 1 1 * v.2) :=
    ((continuous_const : Continuous fun _ : ℝ × ℝ => B 1 0).mul continuous_fst).add
      ((continuous_const : Continuous fun _ : ℝ × ℝ => B 1 1).mul continuous_snd)
  exact (hu1.pow 2).add (hu2.pow 2)

lemma measurable_safeBFam_entry {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (u v : Fin 2) :
    Measurable (fun A : ℝ => safeBFam B_fam A u v) := by
  let posSub : ℝ → Ioi (0 : ℝ) := fun A =>
    ⟨if 0 < A then A else 1, by
      show (0 : ℝ) < if 0 < A then A else 1
      split_ifs with h
      · exact h
      · exact zero_lt_one⟩
  have hpos_meas : Measurable posSub :=
    Measurable.subtype_mk (measurable_id.ite measurableSet_Ioi measurable_const)
  have hcd : ContDiffOn ℝ 2 (fun A => B_fam A u v) (Ioi 0) :=
    (hB_ana u v).contDiffOn isOpen_Ioi.uniqueDiffOn
  have hcont_sub : Continuous (fun x : Ioi (0 : ℝ) => B_fam x.1 u v) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hcd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds x.2)).comp
        continuous_subtypeVal.continuousAt
  exact hcont_sub.measurable.comp hpos_meas

abbrev ChartState (d : SineSchedule) : Type :=
  ℝ × Fin d.period × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

lemma measurableSet_on_chartState {d : SineSchedule} {P : ChartState d → Prop}
    (hP : ∀ i₀ : Fin d.period,
      MeasurableSet {q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | P (q.1, i₀, q.2)}) :
    MeasurableSet {p : ChartState d | P p} := by
  have hEq : {p : ChartState d | P p} =
      ⋃ i₀ : Fin d.period,
        ((fun p : ChartState d => p.2.1) ⁻¹' {i₀}) ∩
          ((fun p : ChartState d => (p.1, p.2.2)) ⁻¹' {q | P (q.1, i₀, q.2)}) := by
    ext ⟨A, i₀, rest⟩; simp
  rw [hEq]
  have : Countable (Fin d.period) := Finite.to_countable
  refine MeasurableSet.iUnion fun i₀ => ?_
  have h1 : MeasurableSet ((fun p : ChartState d => p.2.1) ⁻¹' {i₀}) :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton i₀)
  have h2 : MeasurableSet ((fun p : ChartState d => (p.1, p.2.2)) ⁻¹' {q | P (q.1, i₀, q.2)}) :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (hP i₀)
  exact h1.inter h2

noncomputable def binKBOf {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (a : ℕ) : ℝ :=
  (exists_B_fam_scale_bounds hB_ana hB_det a).choose

lemma binKBOf_spec {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (a : ℕ) :
    let K_B := binKBOf hB_ana hB_det a
    1 ≤ K_B ∧
      (∀ A ∈ Icc (scaleLo a) (scaleHi a),
        K_B⁻¹ ≤ |(B_fam A).det| ∧ |(B_fam A).det| ≤ K_B ∧
        (∀ w : ℂ × ℂ, ‖matAppC (B_fam A) w‖ ≤ K_B * ‖w‖) ∧
        (∀ w : ℂ × ℂ, ‖matAppC (B_fam A)⁻¹ w‖ ≤ K_B * ‖w‖) ∧
        (∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp (B_fam A) y))) ∧
      (∀ A ∈ Icc (scaleLo a) (scaleHi a), ∀ A' ∈ Icc (scaleLo a) (scaleHi a),
        |(B_fam A').det - (B_fam A).det| ≤ K_B * |A' - A| ∧
        |((B_fam A').det)⁻¹ - ((B_fam A).det)⁻¹| ≤ K_B * |A' - A| ∧
        (∀ w : ℂ × ℂ, ‖matAppC (B_fam A') w - matAppC (B_fam A) w‖ ≤ K_B * |A' - A| * ‖w‖) ∧
        (∀ w : ℂ × ℂ, ‖matAppC (B_fam A')⁻¹ w - matAppC (B_fam A)⁻¹ w‖ ≤ K_B * |A' - A| * ‖w‖)) :=
  (exists_B_fam_scale_bounds hB_ana hB_det a).choose_spec

/-- `idx`-th Borel chart bin on `ChartState d` decoding `(a, q_χ, m_f, m_Q) : ℕ × ℚ × ℕ × ℕ`. -/
noncomputable def chartBin (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (idx : ℕ) :
    Set (ChartState d) :=
  let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  let a : ℕ := code.1
  let q_χ : ℚ := code.2.1
  let m_f : ℕ := code.2.2.1
  let m_Q : ℕ := code.2.2.2
  let K_B : ℝ := binKBOf hB_ana hB_det a
  let K_f : ℝ := (m_f + 1 : ℝ)
  let A_hi : ℝ := scaleHi a
  let d_max : ℝ := schedEntryMax d
  let C_q : ℝ := binCQuad K_B K_f A_hi d_max (q_χ : ℝ)
  let i_ref : ℕ := binCutoffShear K_B K_f A_hi d_max (q_χ : ℝ) R C_q
  { p : ChartState d |
    (0 : ℝ) < (q_χ : ℝ) ∧
    p.1 ∈ Icc (scaleLo a) (scaleHi a) ∧
    (∀ n : ℕ,
      norm2 (matApp (sineDerivProd (scheduleKickSeq p.1 d p.2.1.val) p.2.2.1 n) p.2.2.2.1) ≤
        K_f * Real.exp ((1001 / 1000) * (q_χ : ℝ) * (n : ℝ)) ∧
      norm2 (matApp (sineDerivProd (scheduleKickSeq p.1 d p.2.1.val) p.2.2.1 n) p.2.2.2.2) ≤
        K_f * Real.exp (-(999 / 1000) * (q_χ : ℝ) * (n : ℝ))) ∧
    (∀ j ∈ Finset.range (i_ref + 1),
      ∀ q : ℚ, (q : ℝ) ∈ Ioo (-(R + 1)) (R + 1) →
        ((2 : ℝ) ^ m_Q)⁻¹ ≤
          borelLimSeq (fun k (p' : ChartState d) =>
            normSq2 (matApp (safeBFam B_fam p'.1)
              (velFin (scheduleKickSeq p'.1 d p'.2.1.val) p'.2.2.1 p'.2.2.2.2
                i_ref k j (q : ℝ)))) p) }

lemma measurableSet_chartBin (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (idx : ℕ) :
    MeasurableSet (chartBin d R hB_ana hB_det idx) := by
  dsimp only [chartBin]
  set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  set a := code.1; set q_χ := code.2.1; set m_f := code.2.2.1; set m_Q := code.2.2.2
  set K_B := binKBOf hB_ana hB_det a
  set K_f := (m_f + 1 : ℝ); set A_hi := scaleHi a; set d_max := schedEntryMax d
  set C_q := binCQuad K_B K_f A_hi d_max (q_χ : ℝ)
  set i_ref := binCutoffShear K_B K_f A_hi d_max (q_χ : ℝ) R C_q
  -- Measurability of the `borelLimSeq` velocity-quadratic observable for any `j, q`
  have hmeas_velQ : ∀ (j : ℕ) (q : ℚ),
      Measurable (borelLimSeq (fun k (p' : ChartState d) =>
        normSq2 (matApp (safeBFam B_fam p'.1)
          (velFin (scheduleKickSeq p'.1 d p'.2.1.val) p'.2.2.1 p'.2.2.2.2
            i_ref k j (q : ℝ))))) := by
    intro j q
    refine measurable_borelLimSeq fun k => ?_
    have hvel_meas : Measurable (fun p' : ChartState d =>
        velFin (scheduleKickSeq p'.1 d p'.2.1.val) p'.2.2.1 p'.2.2.2.2 i_ref k j (q : ℝ)) := by
      intro T hT
      refine measurableSet_on_chartState fun i₀ => ?_
      have hcont : Continuous (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
          velFin (scheduleKickSeq x.1 d i₀.val) x.2.1 x.2.2.2 i_ref k j (q : ℝ)) := by
        let g1 : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ :=
          fun x => (x.1, x.2.1, x.2.2.2, ((q : ℝ) + ((k + 1 : ℝ))⁻¹ : ℂ))
        let g2 : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ :=
          fun x => (x.1, x.2.1, x.2.2.2, ((q : ℝ) : ℂ))
        have hg1 : Continuous g1 := continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk continuous_const))
        have hg2 : Continuous g2 := continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk continuous_const))
        have hc1 := (continuous_gammaFin_joint d i₀.val i_ref k j).comp hg1
        have hc2 := (continuous_gammaFin_joint d i₀.val i_ref k j).comp hg2
        have hre : Continuous (re2 : ℂ × ℂ → ℝ × ℝ) :=
          (Complex.continuous_re.comp continuous_fst).prodMk
            (Complex.continuous_re.comp continuous_snd)
        exact ((continuous_const : Continuous fun _ : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
          (k + 1 : ℝ)).smul (hre.comp (hc1.sub hc2))).congr fun x => by
            simp [velFin, g1, g2]
      exact hcont.measurable hT
    have hp1 : Measurable (fun p' : ChartState d => p'.1) := measurable_fst
    have hB00 := (measurable_safeBFam_entry hB_ana 0 0).comp hp1
    have hB01 := (measurable_safeBFam_entry hB_ana 0 1).comp hp1
    have hB10 := (measurable_safeBFam_entry hB_ana 1 0).comp hp1
    have hB11 := (measurable_safeBFam_entry hB_ana 1 1).comp hp1
    have hv1 := measurable_fst.comp hvel_meas
    have hv2 := measurable_snd.comp hvel_meas
    have hu1 := (hB00.mul hv1).add (hB01.mul hv2)
    have hu2 := (hB10.mul hv1).add (hB11.mul hv2)
    exact (hu1.pow_const 2).add (hu2.pow_const 2)
  refine measurableSet_on_chartState fun i₀ => ?_
  have hs0 : MeasurableSet {x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | (0 : ℝ) < (q_χ : ℝ)} :=
    MeasurableSet.const _
  have hs1 : MeasurableSet {x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      x.1 ∈ Icc (scaleLo a) (scaleHi a)} :=
    measurable_fst measurableSet_Icc
  have hs2 : MeasurableSet {x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      ∀ n : ℕ,
        norm2 (matApp (sineDerivProd (scheduleKickSeq x.1 d i₀.val) x.2.1 n) x.2.2.1) ≤
          K_f * Real.exp ((1001 / 1000) * (q_χ : ℝ) * (n : ℝ)) ∧
        norm2 (matApp (sineDerivProd (scheduleKickSeq x.1 d i₀.val) x.2.1 n) x.2.2.2) ≤
          K_f * Real.exp (-(999 / 1000) * (q_χ : ℝ) * (n : ℝ))} := by
    have hEq : {x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        ∀ n : ℕ,
          norm2 (matApp (sineDerivProd (scheduleKickSeq x.1 d i₀.val) x.2.1 n) x.2.2.1) ≤
            K_f * Real.exp ((1001 / 1000) * (q_χ : ℝ) * (n : ℝ)) ∧
          norm2 (matApp (sineDerivProd (scheduleKickSeq x.1 d i₀.val) x.2.1 n) x.2.2.2) ≤
            K_f * Real.exp (-(999 / 1000) * (q_χ : ℝ) * (n : ℝ))} =
        ⋂ n : ℕ,
          {x | norm2 (matApp (sineDerivProd (scheduleKickSeq x.1 d i₀.val) x.2.1 n) x.2.2.1) ≤
            K_f * Real.exp ((1001 / 1000) * (q_χ : ℝ) * (n : ℝ))} ∩
          {x | norm2 (matApp (sineDerivProd (scheduleKickSeq x.1 d i₀.val) x.2.1 n) x.2.2.2) ≤
            K_f * Real.exp (-(999 / 1000) * (q_χ : ℝ) * (n : ℝ))} := by
      ext x; simp
    rw [hEq]
    refine MeasurableSet.iInter fun n => ?_
    let pz : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun x => (x.1, x.2.1)
    have hpz : Continuous pz := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hP := fun u v => (continuous_sineDerivProd_joint d i₀.val n u v).comp hpz
    have hnorm2_cont : Continuous (norm2 : ℝ × ℝ → ℝ) :=
      Real.continuous_sqrt.comp
        (((continuous_fst.pow 2).add (continuous_snd.pow 2)))
    have hE_cont : Continuous (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        norm2 (matApp (sineDerivProd (scheduleKickSeq x.1 d i₀.val) x.2.1 n) x.2.2.1)) := by
      have hv1 : Continuous (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => x.2.2.1.1) :=
        continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hv2 : Continuous (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => x.2.2.1.2) :=
        continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      exact hnorm2_cont.comp
        ((((hP 0 0).mul hv1).add ((hP 0 1).mul hv2)).prodMk
          (((hP 1 0).mul hv1).add ((hP 1 1).mul hv2)))
    have hY_cont : Continuous (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        norm2 (matApp (sineDerivProd (scheduleKickSeq x.1 d i₀.val) x.2.1 n) x.2.2.2)) := by
      have hv1 : Continuous (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => x.2.2.2.1) :=
        continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
      have hv2 : Continuous (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => x.2.2.2.2) :=
        continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
      exact hnorm2_cont.comp
        ((((hP 0 0).mul hv1).add ((hP 0 1).mul hv2)).prodMk
          (((hP 1 0).mul hv1).add ((hP 1 1).mul hv2)))
    exact (isClosed_le hE_cont continuous_const).measurableSet.inter
      (isClosed_le hY_cont continuous_const).measurableSet
  have hs3 : MeasurableSet {x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      ∀ j ∈ Finset.range (i_ref + 1), ∀ q : ℚ, (q : ℝ) ∈ Ioo (-(R + 1)) (R + 1) →
        ((2 : ℝ) ^ m_Q)⁻¹ ≤
          borelLimSeq (fun k (p' : ChartState d) =>
            normSq2 (matApp (safeBFam B_fam p'.1)
              (velFin (scheduleKickSeq p'.1 d p'.2.1.val) p'.2.2.1 p'.2.2.2.2
                i_ref k j (q : ℝ)))) (x.1, i₀, x.2)} := by
    have hEq : {x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        ∀ j ∈ Finset.range (i_ref + 1), ∀ q : ℚ, (q : ℝ) ∈ Ioo (-(R + 1)) (R + 1) →
          ((2 : ℝ) ^ m_Q)⁻¹ ≤
            borelLimSeq (fun k (p' : ChartState d) =>
              normSq2 (matApp (safeBFam B_fam p'.1)
                (velFin (scheduleKickSeq p'.1 d p'.2.1.val) p'.2.2.1 p'.2.2.2.2
                  i_ref k j (q : ℝ)))) (x.1, i₀, x.2)} =
        ⋂ j ∈ Finset.range (i_ref + 1), ⋂ q : ℚ,
          {x | (q : ℝ) ∈ Ioo (-(R + 1)) (R + 1)}ᶜ ∪
            {x | ((2 : ℝ) ^ m_Q)⁻¹ ≤
              borelLimSeq (fun k (p' : ChartState d) =>
                normSq2 (matApp (safeBFam B_fam p'.1)
                  (velFin (scheduleKickSeq p'.1 d p'.2.1.val) p'.2.2.1 p'.2.2.2.2
                    i_ref k j (q : ℝ)))) (x.1, i₀, x.2)} := by
      ext x; simp [imp_iff_not_or]
    rw [hEq]
    refine Finset.measurableSet_biInter _ fun j _ => MeasurableSet.iInter fun q => ?_
    have hem : Measurable (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (x.1, i₀, x.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    exact (MeasurableSet.const _).compl.union (((hmeas_velQ j q).comp hem) measurableSet_Ici)
  exact hs0.inter (hs1.inter (hs2.inter hs3))

/-- Measurable chart index `chartIdx : ChartState d → ℕ`. -/
noncomputable def chartIdxOf (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (p : ChartState d) : ℕ := by
  classical
  exact if h : ∃ idx : ℕ, p ∈ chartBin d R hB_ana hB_det idx then Nat.find h + 1 else 0

lemma measurable_chartIdxOf (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) :
    Measurable (chartIdxOf d R hB_ana hB_det) :=
  measurable_natFind_succ (measurableSet_chartBin d R hB_ana hB_det)

/-- Per-chart Lipschitz constant `L_chart : ℕ → ℝ`. -/
noncomputable def chartLipOf (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) : ℕ → ℝ
  | 0 => 0
  | idx + 1 =>
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    let a : ℕ := code.1
    let q_χ : ℚ := code.2.1
    let m_f : ℕ := code.2.2.1
    let m_Q : ℕ := code.2.2.2
    let χ₀ : ℝ := (q_χ : ℝ)
    let K_B : ℝ := binKBOf hB_ana hB_det a
    let K_f : ℝ := (m_f + 1 : ℝ)
    let A_hi : ℝ := scaleHi a
    let d_max : ℝ := schedEntryMax d
    let C_q : ℝ := binCQuad K_B K_f A_hi d_max χ₀
    let C_w2 : ℝ := binCw2All (A_hi * d_max) K_f C_q χ₀ (binCutoff K_B K_f A_hi d_max χ₀ R)
    let C_DZ : ℝ := binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2
    let i_ref : ℕ := binCutoffShear K_B K_f A_hi d_max χ₀ R C_q
    let η_Q : ℝ := ((2 : ℝ) ^ m_Q)⁻¹
    ((i_ref : ℝ) + 1) * binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref +
      binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 *
        (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹

/-- Every regular state `(A, i₀, z_lift, E, Y)` (`0 < A`, `(B_fam A).det * det2 E Y = 1`) belongs
to some `chartBin d R hB_ana hB_det idx`. -/
lemma exists_chartBin_of_regular {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {A : ℝ} (hA : 0 < A) {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : (B_fam A).det * det2 E Y = 1) :
    ∃ idx : ℕ, (A, i₀, z_lift, E, Y) ∈ chartBin d R hB_ana hB_det idx := by
  obtain ⟨a, hA_mem⟩ := exists_mem_scaleIcc hA
  have hχ_pos : 0 < χ := hreg.1
  have hwin : (1000 / 1001 : ℝ) * χ < (1000 / 999 : ℝ) * χ := by linarith
  obtain ⟨q_χ, hq_lo, hq_hi⟩ := exists_rat_btwn hwin
  have hq_pos : (0 : ℝ) < (q_χ : ℝ) := lt_trans (by positivity) hq_lo
  have hχ_lo : (999 / 1000) * (q_χ : ℝ) < χ := by linarith
  have hχ_hi : χ < (1001 / 1000) * (q_χ : ℝ) := by linarith
  -- Extract finite prefactor `m_f : ℕ` so `K_f = m_f + 1` bounds `E_n` and `Y_n` for all `n`
  let D := mkRegularOrbitData hA (hB_det A hA) (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
  set ε_f := min ((1001 / 1000) * (q_χ : ℝ) - χ) (χ - (999 / 1000) * (q_χ : ℝ))
  have hε_pos : 0 < ε_f := lt_min (by linarith) (by linarith)
  obtain ⟨K_raw, hKr1, hE_raw, hY_raw⟩ := exists_frameConst_eps D hε_pos
  set m_f : ℕ := ⌈K_raw⌉₊
  have hKf_ge : K_raw ≤ (m_f + 1 : ℝ) := le_trans (Nat.le_ceil K_raw) (by linarith)
  have hEY_bd : ∀ n : ℕ,
      norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) E) ≤
        (m_f + 1 : ℝ) * Real.exp ((1001 / 1000) * (q_χ : ℝ) * (n : ℝ)) ∧
      norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) Y) ≤
        (m_f + 1 : ℝ) * Real.exp (-(999 / 1000) * (q_χ : ℝ) * (n : ℝ)) := by
    intro n
    have hε1 : ε_f ≤ (1001 / 1000) * (q_χ : ℝ) - χ := min_le_left _ _
    have hε2 : ε_f ≤ χ - (999 / 1000) * (q_χ : ℝ) := min_le_right _ _
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ⟨(hE_raw n).trans (mul_le_mul hKf_ge (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) (by positivity)),
      (hY_raw n).trans (mul_le_mul hKf_ge (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) (by positivity))⟩
    · change (χ + ε_f) * (n : ℝ) ≤ _; nlinarith
    · change (-χ + ε_f) * (n : ℝ) ≤ _; nlinarith
  -- Extract `m_Q : ℕ` so `((2 : ℝ) ^ m_Q)⁻¹` bounds `normSq2 (B_fam A (deriv (D.Γ j) s))`
  set K_B := binKBOf hB_ana hB_det a
  set K_f := (m_f + 1 : ℝ)
  set A_hi := scaleHi a
  set d_max := schedEntryMax d
  set C_q := binCQuad K_B K_f A_hi d_max (q_χ : ℝ)
  set i_ref := binCutoffShear K_B K_f A_hi d_max (q_χ : ℝ) R C_q
  obtain ⟨hKB1, hKB_pt, _⟩ := binKBOf_spec hB_ana hB_det a
  have hKf1 : 1 ≤ K_f := by dsimp [K_f]; linarith [Nat.cast_nonneg (α := ℝ) m_f]
  have hAhi1 : 1 ≤ A_hi := one_le_scaleHi a
  have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
  have hCq0 : 0 ≤ C_q := binCQuad_nonneg hq_pos hKB1 hKf1 hAhi1 hd1
  have hiref_ge : binCutoff K_B K_f A_hi d_max (q_χ : ℝ) R ≤ i_ref :=
    (binCutoffShear_ge K_B K_f A_hi d_max (q_χ : ℝ) R C_q).2.1
  obtain ⟨_, hvel_tend⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift))
    hA hA_mem.2 (hB_det A hA) (hKB_pt A hA_mem).2.1 hq_pos hχ_lo.le hKB1 hKf1 hAhi1 hd1 hR
    (fun n => abs_entry_le_schedEntryMax d _) rfl hreg hbr
    (fun n => (hEY_bd n).1) (fun n => (hEY_bd n).2)
  have hmin_j : ∀ j : ℕ, ∃ η_j : ℝ, 0 < η_j ∧
      ∀ s ∈ Icc (-(R + 1)) (R + 1),
        η_j ≤ normSq2 (matApp (B_fam A) (deriv (D.Γ (j : ℤ)) s)) := by
    intro j
    let g_j : ℝ → ℝ := fun s => normSq2 (matApp (B_fam A) (deriv (D.Γ (j : ℤ)) s))
    have hcd : ContDiff ℝ 2 (D.Γ (j : ℤ)) :=
      (D.analytic_Γ (j : ℤ)).contDiff
    have hcont_d : Continuous (deriv (D.Γ (j : ℤ))) := hcd.continuous_deriv (by norm_num)
    have hcont_g : Continuous g_j := (continuous_normSq2_matApp (B_fam A)).comp hcont_d
    have hne : (Icc (-(R + 1)) (R + 1)).Nonempty := ⟨0, by linarith, by linarith⟩
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont_g.continuousOn
    have hvel_ne : deriv (D.Γ (j : ℤ)) s₀ ≠ 0 := deriv_Γ_all_ne_zero D (j : ℤ) s₀
    have hBy_ne : matApp (B_fam A) (deriv (D.Γ (j : ℤ)) s₀) ≠ 0 := by
      intro h0; apply hvel_ne
      rw [← matApp_inv_matApp (hB_det A hA) (deriv (D.Γ (j : ℤ)) s₀), h0]; simp [matApp]
    exact ⟨g_j s₀, normSq2_pos_of_ne_zero hBy_ne, fun s hs => hmin hs⟩
  choose η_seq hη_pos hη_bd using hmin_j
  let η_all : ℝ := (Finset.range (i_ref + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ η_seq
  have hη_all_pos : 0 < η_all :=
    (Finset.lt_inf'_iff _).mpr fun j _ => hη_pos j
  set m_Q : ℕ := ⌈η_all⁻¹⌉₊
  have hmQ_le : ((2 : ℝ) ^ m_Q)⁻¹ ≤ η_all := by
    rw [inv_le_comm₀ (by positivity) hη_all_pos]
    have h1 : η_all⁻¹ ≤ (m_Q : ℝ) := Nat.le_ceil _
    have h2 : (m_Q : ℝ) ≤ (2 : ℝ) ^ m_Q := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    exact h1.trans h2
  refine ⟨(Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)) (a, q_χ, m_f, m_Q), ?_⟩
  dsimp only [chartBin]
  rw [Equiv.symm_apply_apply]
  refine ⟨hq_pos, hA_mem, hEY_bd, fun j hj q hq => ?_⟩
  have hj_le : j ≤ i_ref := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hq_Icc : (q : ℝ) ∈ Icc (-(R + 1)) (R + 1) := Ioo_subset_Icc_self hq
  have htend_v := (hvel_tend i_ref hiref_ge j hj_le (q : ℝ) hq_Icc).2
  have hcont_Q : Continuous (fun v : ℝ × ℝ => normSq2 (matApp (B_fam A) v)) :=
    continuous_normSq2_matApp (B_fam A)
  have htend_Q : Tendsto (fun k : ℕ =>
      normSq2 (matApp (safeBFam B_fam A)
        (velFin (scheduleKickSeq A d i₀.val) z_lift Y i_ref k j (q : ℝ))))
      atTop (𝓝 (normSq2 (matApp (B_fam A) (deriv (D.Γ (j : ℤ)) (q : ℝ))))) := by
    rw [safeBFam_of_pos B_fam hA]
    exact (hcont_Q.tendsto _).comp htend_v
  rw [borelLimSeq_eq_of_tendsto htend_Q]
  exact hmQ_le.trans ((Finset.inf'_le η_seq hj).trans (hη_bd j (q : ℝ) hq_Icc))

/-- If `chartIdxOf p = k` for a regular state `p`, then `∃ idx, k = idx + 1 ∧ p ∈ chartBin idx`. -/
lemma mem_chartBin_of_chartIdx_eq {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {A : ℝ} (hA : 0 < A) {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : (B_fam A).det * det2 E Y = 1)
    {k : ℕ} (hk : chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k) :
    ∃ idx : ℕ, k = idx + 1 ∧ (A, i₀, z_lift, E, Y) ∈ chartBin d R hB_ana hB_det idx := by
  classical
  have hex := exists_chartBin_of_regular hR hB_ana hB_det hA hreg hbr
  dsimp [chartIdxOf] at hk
  split_ifs at hk with h
  · exact ⟨Nat.find h, hk.symm, Nat.find_spec h⟩
  · exact absurd hex h

/-- `R23` Part 2 theorem: per-chart Lipschitz dependence of `(C.Γ 0, curveCompSeq 0, curveShearSeries)`
on `(A, z_lift, deriv (C.Γ 0) 0, Γ''(0))` over `t ∈ Icc (-R) R`. -/
theorem chart_lipschitz_part2 (d : SineSchedule) {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    (k : ℕ) (A A' : ℝ) (i₀ : Fin d.period)
    (z_lift z_lift' E E' Y Y' : ℝ × ℝ) (χ χ' : ℝ)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
    (hA : 0 < A) (hA' : 0 < A')
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ')
    (hbr : (B_fam A).det * det2 E Y = 1)
    (hbr' : (B_fam A').det * det2 E' Y' = 1)
    (hidx : chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k)
    (hidx' : chartIdxOf d R hB_ana hB_det (A', i₀, z_lift', E', Y') = k) :
    let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
      iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
    let q₂' : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
      iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
    let d_jet : ℝ := |A' - A| + norm2 (z_lift' - z_lift) +
      norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂)
    ∀ t ∈ Icc (-R) R,
      norm2 (C'.Γ 0 t - C.Γ 0 t) ≤ chartLipOf d R hB_ana hB_det k * d_jet ∧
      norm2 (curveCompSeq (B_fam A') C' 0 t - curveCompSeq (B_fam A) C 0 t) ≤
        chartLipOf d R hB_ana hB_det k * d_jet ∧
      |curveShearSeries (B_fam A') C' t - curveShearSeries (B_fam A) C t| ≤
        chartLipOf d R hB_ana hB_det k * d_jet := by
  intro q₂ q₂' d_jet t ht
  obtain ⟨idx, rfl, hbin⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA hreg hbr hidx
  obtain ⟨idx', hidx_eq, hbin'⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA' hreg' hbr' hidx'
  have hidx_same : idx' = idx := Nat.succ.inj hidx_eq.symm
  rw [hidx_same] at hbin'
  clear hidx_eq hidx_same hidx hidx'
  dsimp only [chartBin] at hbin hbin'
  set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  set a := code.1; set q_χ := code.2.1; set m_f := code.2.2.1; set m_Q := code.2.2.2
  set χ₀ : ℝ := (q_χ : ℝ)
  set K_B := binKBOf hB_ana hB_det a
  set K_f := (m_f + 1 : ℝ); set A_hi := scaleHi a; set d_max := schedEntryMax d
  set C_q := binCQuad K_B K_f A_hi d_max χ₀
  set C_w2 := binCw2All (A_hi * d_max) K_f C_q χ₀ (binCutoff K_B K_f A_hi d_max χ₀ R)
  set C_DZ := binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2
  set i_ref := binCutoffShear K_B K_f A_hi d_max χ₀ R C_q
  set η_Q := ((2 : ℝ) ^ m_Q)⁻¹
  rcases hbin with ⟨hχ₀, hA_mem, hEY, hQ_bor⟩
  rcases hbin' with ⟨_, hA'_mem, hEY', hQ'_bor⟩
  obtain ⟨hKB, hKB_pt, hKB_lip⟩ := binKBOf_spec hB_ana hB_det a
  have hKf : 1 ≤ K_f := by dsimp [K_f]; linarith [Nat.cast_nonneg (α := ℝ) m_f]
  have hAhi : 1 ≤ A_hi := one_le_scaleHi a
  have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
  have hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max := abs_entry_le_schedEntryMax d
  have hCq : 0 ≤ C_q := binCQuad_nonneg hχ₀ hKB hKf hAhi hd1
  have hCw2 : 0 ≤ C_w2 := binCw2All_nonneg (by positivity) (by linarith) hCq χ₀ _
  have hCDZ : 0 ≤ C_DZ := binCDZ_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  have hη : 0 < η_Q := by dsimp [η_Q]; positivity
  have hB_pt := hKB_pt A hA_mem
  have hB'_pt := hKB_pt A' hA'_mem
  have hBB'_lip := hKB_lip A hA_mem A' hA'_mem
  have hd_jet_nn : 0 ≤ d_jet :=
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hΔ_jet : |A' - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) +
      (1 / 2 : ℝ) * norm2 (q₂' - q₂) ≤ d_jet := by
    dsimp [d_jet]
    rw [C'.vel0, C.vel0]
    have := Real.sqrt_nonneg (normSq2 (q₂' - q₂)); dsimp [norm2]; linarith
  have hΔ0 : |A' - A| + norm2 (z_lift' - z_lift) ≤ d_jet := by
    dsimp [d_jet]
    have := Real.sqrt_nonneg (normSq2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0))
    have := Real.sqrt_nonneg (normSq2 (q₂' - q₂))
    dsimp [norm2]; linarith
  obtain ⟨_, _, hZ_1, hZ'_1, hZ_diff⟩ := two_curve_bin_Z_diff hχ₀ hKB hKf hAhi hd1
    hR hCq hCw2 hd_bd hA hA_mem.2 hA' hA'_mem.2 hreg hreg' (hB_det A hA) (hB_det A' hA')
    hbr hbr' hB_pt.2.1 hB'_pt.2.1 C C' rfl rfl
    (fun n => (hEY n).1) (fun n => (hEY n).2)
    (fun n => (hEY' n).1) (fun n => (hEY' n).2) rfl rfl hΔ_jet
  have hiref_cut : binCutoff K_B K_f A_hi d_max χ₀ R ≤ i_ref :=
    (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.1
  have hiref_Z : binCutoffZ K_B K_f A_hi d_max χ₀ R C_q ≤ i_ref :=
    (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.2
  have hR3 : R + 3 ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) :=
    (binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR hiref_cut).1
  -- Recover `η_Q ≤ normSq2 (matApp (B_fam A) (deriv (D.Γ j) s))` on `Icc (-R) R` from `borelLimSeq`
  have hχ_lo : (999 / 1000) * χ₀ ≤ χ :=
    regular_exponent_ge_of_decay hKf rfl hreg (fun n => (hEY n).2)
  have hχ'_lo : (999 / 1000) * χ₀ ≤ χ' :=
    regular_exponent_ge_of_decay hKf rfl hreg' (fun n => (hEY' n).2)
  obtain ⟨_, hvel_tend⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift))
    hA hA_mem.2 (hB_det A hA) hB_pt.2.1 hχ₀ hχ_lo hKB hKf hAhi hd1 hR
    (fun n => hd_bd _) rfl hreg hbr (fun n => (hEY n).1) (fun n => (hEY n).2)
  obtain ⟨_, hvel'_tend⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift'))
    hA' hA'_mem.2 (hB_det A' hA') hB'_pt.2.1 hχ₀ hχ'_lo hKB hKf hAhi hd1 hR
    (fun n => hd_bd _) rfl hreg' hbr' (fun n => (hEY' n).1) (fun n => (hEY' n).2)
  have hreal_Q : ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R,
      η_Q ≤ normSq2 (matApp (B_fam A)
        (deriv ((mkRegularOrbitData hA (hB_det A hA)
          (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).Γ (j : ℤ)) s)) := by
    intro j hj s hs
    have hcd : ContDiff ℝ 2 ((mkRegularOrbitData hA (hB_det A hA)
        (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).Γ (j : ℤ)) :=
      ((mkRegularOrbitData hA (hB_det A hA)
        (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).analytic_Γ (j : ℤ)).contDiff
    have hcont_f : Continuous (fun u : ℝ => normSq2 (matApp (B_fam A)
        (deriv ((mkRegularOrbitData hA (hB_det A hA)
          (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).Γ (j : ℤ)) u))) :=
      (continuous_normSq2_matApp (B_fam A)).comp (hcd.continuous_deriv (by norm_num))
    refine le_on_Icc_of_rat_Ioo (M := R + 1) (by linarith only [hR]) hcont_f (fun q hq => ?_) s
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hcont_Q := continuous_normSq2_matApp (B_fam A)
    have htend_Q : Tendsto (fun k : ℕ =>
        normSq2 (matApp (safeBFam B_fam A)
          (velFin (scheduleKickSeq A d i₀.val) z_lift Y i_ref k j (q : ℝ))))
        atTop (𝓝 (normSq2 (matApp (B_fam A)
          (deriv ((mkRegularOrbitData hA (hB_det A hA)
            (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).Γ (j : ℤ)) (q : ℝ))))) := by
      rw [safeBFam_of_pos B_fam hA]
      exact (hcont_Q.tendsto _).comp ((hvel_tend i_ref hiref_cut j hj (q : ℝ) (Ioo_subset_Icc_self hq)).2)
    have hb := hQ_bor j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) q hq
    rwa [borelLimSeq_eq_of_tendsto htend_Q] at hb
  have hreal'_Q : ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R,
      η_Q ≤ normSq2 (matApp (B_fam A')
        (deriv ((mkRegularOrbitData hA' (hB_det A' hA')
          (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr').Γ (j : ℤ)) s)) := by
    intro j hj s hs
    have hcd : ContDiff ℝ 2 ((mkRegularOrbitData hA' (hB_det A' hA')
        (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr').Γ (j : ℤ)) :=
      ((mkRegularOrbitData hA' (hB_det A' hA')
        (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr').analytic_Γ (j : ℤ)).contDiff
    have hcont_f : Continuous (fun u : ℝ => normSq2 (matApp (B_fam A')
        (deriv ((mkRegularOrbitData hA' (hB_det A' hA')
          (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr').Γ (j : ℤ)) u))) :=
      (continuous_normSq2_matApp (B_fam A')).comp (hcd.continuous_deriv (by norm_num))
    refine le_on_Icc_of_rat_Ioo (M := R + 1) (by linarith only [hR]) hcont_f (fun q hq => ?_) s
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hcont_Q := continuous_normSq2_matApp (B_fam A')
    have htend_Q : Tendsto (fun k : ℕ =>
        normSq2 (matApp (safeBFam B_fam A')
          (velFin (scheduleKickSeq A' d i₀.val) z_lift' Y' i_ref k j (q : ℝ))))
        atTop (𝓝 (normSq2 (matApp (B_fam A')
          (deriv ((mkRegularOrbitData hA' (hB_det A' hA')
            (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr').Γ (j : ℤ)) (q : ℝ))))) := by
      rw [safeBFam_of_pos B_fam hA']
      exact (hcont_Q.tendsto _).comp ((hvel'_tend i_ref hiref_cut j hj (q : ℝ) (Ioo_subset_Icc_self hq)).2)
    have hb := hQ'_bor j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) q hq
    rwa [borelLimSeq_eq_of_tendsto htend_Q] at hb
  -- Apply `two_curve_head_lip` and `two_curve_shear_tail_lip`!
  obtain ⟨hΓ_lip, hD_lip, hsh_head⟩ := two_curve_head_lip
    (mkRegularOrbitData hA (hB_det A hA) (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr)
    (mkRegularOrbitData hA' (hB_det A' hA') (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr')
    hKB hAhi hd1 hR hCDZ hη hd_jet_nn hd_bd hA hA_mem.2 hA' hA'_mem.2
    hreg hreg' (hB_det A hA) (hB_det A' hA') hbr hbr' C C' rfl rfl hΔ0 hR3
    hB_pt.2.1 hB'_pt.2.1 hB_pt.2.2.1 hB'_pt.2.2.1 hB_pt.2.2.2.1 hB'_pt.2.2.2.1
    hBB'_lip.1 hBB'_lip.2.2.1 hBB'_lip.2.2.2 hreal_Q hreal'_Q
    (fun w hw => (hZ_1 i_ref hiref_cut w hw).1)
    (fun w hw => (hZ'_1 i_ref hiref_cut w hw).1)
    (fun w hw => hZ_diff i_ref hiref_Z w hw) ht
  have hsh_tail : ∀ i ≥ i_ref,
      |(curveShearStep (B_fam A') C' i t - tay4 (curveShearStep (B_fam A') C' i) t) -
          (curveShearStep (B_fam A) C i t - tay4 (curveShearStep (B_fam A) C i) t)| ≤
        binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 * d_jet *
          Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := fun i hi =>
    two_curve_shear_tail_lip hχ₀ hKB hKf hAhi hd1 hR hCq hCw2 hi hd_bd
      hA hA_mem.2 hA' hA'_mem.2 hreg hreg' (hB_det A hA) (hB_det A' hA') hbr hbr' C C'
      ⟨hB_pt.2.1, hB'_pt.2.1, hB_pt.2.2.1, hB'_pt.2.2.1, hB_pt.2.2.2.1, hB'_pt.2.2.2.1,
        hB_pt.2.2.2.2, hB'_pt.2.2.2.2, hBB'_lip.1, hBB'_lip.2.2.1, hBB'_lip.2.2.2⟩
      (fun n => (hEY n).1) (fun n => (hEY n).2)
      (fun n => (hEY' n).1) (fun n => (hEY' n).2) rfl rfl hΔ_jet ht
  clear hZ_1 hZ'_1 hZ_diff hvel_tend hvel'_tend hreal_Q hreal'_Q
  -- Sum head (`i < i_ref`) and tail (`i ≥ i_ref`) for `curveShearSeries`!
  have hrat961 : Real.exp (-(961 / 1000) * χ₀) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])
  have hHead_nn := binCHeadLip_nonneg (R := R) (i_ref := i_ref) (χ₀ := χ₀)
    hKB hAhi hd1 hR hCDZ hη
  have hTail_nn := binCShearTail_nonneg hχ₀ hKB hKf hAhi hd1 hR hCq hCw2
  have hL_ge_head : binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref ≤
      chartLipOf d R hB_ana hB_det (idx + 1) := by
    have hinv_nn : 0 ≤ (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ :=
      le_of_lt (inv_pos.mpr (sub_pos.mpr hrat961))
    have hi_nn : 1 ≤ (i_ref : ℝ) + 1 := by
      have h0 := Nat.cast_nonneg (α := ℝ) i_ref; linarith only [h0]
    dsimp only [chartLipOf]
    calc binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref
        = 1 * binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref + 0 := by ring
      _ ≤ ((i_ref : ℝ) + 1) * binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref +
            binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 *
              (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_right hi_nn hHead_nn) (mul_nonneg hTail_nn hinv_nn)
  refine ⟨hΓ_lip.trans (mul_le_mul_of_nonneg_right hL_ge_head hd_jet_nn),
    hD_lip.trans (mul_le_mul_of_nonneg_right hL_ge_head hd_jet_nn), ?_⟩
  have hsum_C := ((curveShearSeries_summable_and_analytic hA (hB_det A hA)
    (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr C).1 t).2
  have hsum_C' := ((curveShearSeries_summable_and_analytic hA' (hB_det A' hA')
    (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr' C').1 t).2
  dsimp [curveShearSeries]
  rw [← Summable.tsum_sub hsum_C' hsum_C]
  let g_sh : ℕ → ℝ := fun i =>
    (curveShearStep (B_fam A') C' i t - tay4 (curveShearStep (B_fam A') C' i) t) -
      (curveShearStep (B_fam A) C i t - tay4 (curveShearStep (B_fam A) C i) t)
  change |∑' i : ℕ, g_sh i| ≤ _
  rw [← sum_range_add_tsum_nat_add (hsum_C'.sub hsum_C) i_ref]
  have hfin_bd : |∑ i ∈ Finset.range i_ref, g_sh i| ≤
      ((i_ref : ℝ) + 1) * binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref * d_jet := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range i_ref, |g_sh i|
        ≤ ∑ _i ∈ Finset.range i_ref, (binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref * d_jet) :=
          Finset.sum_le_sum fun i hi => hsh_head i (Finset.mem_range.mp hi)
      _ = (i_ref : ℝ) * (binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref * d_jet) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((i_ref : ℝ) + 1) * (binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref * d_jet) :=
          mul_le_mul_of_nonneg_right (by linarith only) (mul_nonneg hHead_nn hd_jet_nn)
      _ = _ := by ring
  have htail_bd : |∑' m : ℕ, g_sh (m + i_ref)| ≤
      (binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 *
        (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹) * d_jet := by
    have hgeom : Summable (fun m : ℕ =>
        (binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 * d_jet) *
          (Real.exp (-(961 / 1000) * χ₀)) ^ m) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat961).mul_left _
    have hterm_m : ∀ m : ℕ, |g_sh (m + i_ref)| ≤
        (binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 * d_jet) *
          (Real.exp (-(961 / 1000) * χ₀)) ^ m := fun m => by
      have h1 := hsh_tail (m + i_ref) (Nat.le_add_left i_ref m)
      have hex : Real.exp (-(961 / 1000) * χ₀ * ((m + i_ref : ℕ) : ℝ)) ≤
          (Real.exp (-(961 / 1000) * χ₀)) ^ m := by
        rw [← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        have h0 : 0 ≤ χ₀ * (i_ref : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg i_ref)
        linarith only [h0]
      exact h1.trans (mul_le_mul_of_nonneg_left hex (mul_nonneg hTail_nn hd_jet_nn))
    have habs_sum : Summable (fun m : ℕ => |g_sh (m + i_ref)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_m hgeom
    calc |∑' m : ℕ, g_sh (m + i_ref)|
        = ‖∑' m : ℕ, g_sh (m + i_ref)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖g_sh (m + i_ref)‖ := norm_tsum_le_tsum_norm habs_sum
      _ = ∑' m : ℕ, |g_sh (m + i_ref)| := tsum_congr fun _ => Real.norm_eq_abs _
      _ ≤ ∑' m : ℕ, (binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 * d_jet) *
            (Real.exp (-(961 / 1000) * χ₀)) ^ m :=
          Summable.tsum_le_tsum hterm_m habs_sum hgeom
      _ = (binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 * d_jet) *
            (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat961]
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add hfin_bd htail_bd).trans (le_of_eq ?_))
  dsimp only [chartLipOf]; ring

/-! ### 6. Past cutoff `m_cut`, Lipschitz `(e, c)`, and signed secant convergence (`R23` Part 3) -/

/-- Automatic Lyapunov exponent ceiling `χ ≤ (1001 / 1000) * χ₀` from `1.001 * χ₀` forward growth. -/
lemma regular_exponent_le_of_growth {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ K_f χ₀ : ℝ}
    (hKf : 1 ≤ K_f) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ))) :
    χ ≤ (1001 / 1000) * χ₀ := by
  have hE_ne : ∀ n : ℕ,
      0 < norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) E) := by
    intro n
    rw [cocycleProdGen_eq_scheduleLiftDerivIter A d z z_lift hz n,
      ← sineDerivProd_eq_scheduleLiftDerivIter]
    have hdet_ne : det2 (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) E)
        (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) Y) ≠ 0 := by
      rw [det2_matApp, det_sineDerivProd, one_mul]
      exact hreg.2.1
    have hv_ne : matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) E ≠ 0 := by
      intro h0; rw [h0] at hdet_ne; simp [det2] at hdet_ne
    exact Real.sqrt_pos.mpr (normSq2_pos_of_ne_zero hv_ne)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) E)) /
          (n : ℝ) ≤
        Real.log K_f / (n : ℝ) + (1001 / 1000) * χ₀ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hbd_n : norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) E) ≤
        K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) := by
      rw [cocycleProdGen_eq_scheduleLiftDerivIter A d z z_lift hz n,
        ← sineDerivProd_eq_scheduleLiftDerivIter]
      exact hE n
    have hlog := Real.log_le_log (hE_ne n) hbd_n
    rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp] at hlog
    calc Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) E)) /
            (n : ℝ)
        ≤ (Real.log K_f + (1001 / 1000) * χ₀ * (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
      _ = Real.log K_f / (n : ℝ) + (1001 / 1000) * χ₀ := by
          rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne']
  have hinv : Tendsto (fun n : ℕ => Real.log K_f / (n : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log K_f)
    rw [mul_zero] at h0
    exact h0.congr fun n => by simp [div_eq_mul_inv, Function.comp]
  have hlim_rhs : Tendsto (fun n : ℕ => Real.log K_f / (n : ℝ) + (1001 / 1000) * χ₀)
      atTop (𝓝 (0 + (1001 / 1000) * χ₀)) :=
    hinv.add tendsto_const_nhds
  have hineq := le_of_tendsto_of_tendsto hreg.2.2.1 hlim_rhs hle_ev
  linarith

/-- Any regular argument `x` along a `CanonicalStableCurve` has the same Lyapunov exponent `χ_x = χ`. -/
lemma regular_arg_exponent_eq {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ} (hd₀ : d₀ ≠ 0)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y d₀)
    {x : ℝ} {e_x : ℝ × ℝ} {χ_x : ℝ}
    (hreg_x : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x)
    (hbr_x : d₀ * det2 e_x (deriv (C.Γ 0) x) = 1) :
    χ_x = χ := by
  let D := mkRegularOrbitData hA hd₀ (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
  let D₀ := mkRegularOrbitData hA hd₀ (z := (i₀, radianLiftProj (C.Γ 0 x))) rfl hreg_x hbr_x
  have hC_eq : ∀ (i : ℤ) (s : ℝ), C.Γ i s = D.Γ i s := fun i s =>
    canonicalCurve_unique hA hd₀ (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
      C (mkCanonicalCurve hA hd₀ rfl hreg hbr) i s
  have hC0_eq : C.Γ 0 = D.Γ 0 := funext (hC_eq 0)
  have hiter_x : ∀ n : ℕ, scheduleLiftIter A d i₀.val n (C.Γ 0 x) = C.Γ n x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [scheduleLiftIter, ih]
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [this, C.transport]
  have hderiv_trans : ∀ n : ℕ, deriv (D.Γ (n : ℤ)) x = D₀.Y_seq n := by
    intro n
    induction n with
    | zero =>
      simp [D₀, mkRegularOrbitData, RegularOrbitData.Y_seq, sineDerivProd, matApp_one, hC0_eq]
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      have hd_n : HasDerivAt (D.Γ_C (n : ℤ)) (deriv (D.Γ_C (n : ℤ)) (x : ℂ)) (x : ℂ) :=
        (D.differentiable_Γ_C (n : ℤ) (x : ℂ)).hasDerivAt
      have hd_step := hasDerivAt_comp_sineStepC D.K_seq (n : ℤ) hd_n
      have hfun : D.Γ_C ((n + 1 : ℕ) : ℤ) = fun w =>
          sineStepC D.K_seq (n : ℤ) (D.Γ_C (n : ℤ) w) := by
        funext w; rw [hcast, D.Γ_C_step]
      have hderC : deriv (D.Γ_C ((n + 1 : ℕ) : ℤ)) (x : ℂ) =
          sineDerivAppC D.K_seq (n : ℤ) (D.Γ_C (n : ℤ) (x : ℂ))
            (deriv (D.Γ_C (n : ℤ)) (x : ℂ)) := by
        rw [hfun, hd_step.deriv]
      have hpt : D.Γ_C (n : ℤ) (x : ℂ) = toC2 (sineOrbit D₀.K_seq D₀.z₀ n) := by
        rw [← D.toC2_Γ (n : ℤ) x]
        congr 1
        dsimp [D₀, mkRegularOrbitData]
        rw [sineOrbit_eq_scheduleLiftIter, hiter_x n, hC_eq]
      have hv : deriv (D.Γ_C (n : ℤ)) (x : ℂ) = toC2 (D₀.Y_seq n) := by
        rw [← D.toC2_deriv_Γ (n : ℤ) x, ih]
      have happ : sineDerivAppC D.K_seq (n : ℤ) (toC2 (sineOrbit D₀.K_seq D₀.z₀ n))
          (toC2 (D₀.Y_seq n)) =
          toC2 (matApp (sineDerivMat D₀.K_seq n (sineOrbit D₀.K_seq D₀.z₀ n)) (D₀.Y_seq n)) := by
        apply Prod.ext
        · simp [sineDerivAppC, toC2, matApp, sineDerivMat, D, D₀, mkRegularOrbitData,
            Complex.ofReal_cos]; ring
        · simp [sineDerivAppC, toC2, matApp, sineDerivMat]
      rw [hpt, hv, happ] at hderC
      have := congrArg re2 hderC
      rw [← D.deriv_Γ_eq_re2 ((n + 1 : ℕ) : ℤ) x, re2_toC2] at this
      rw [this]
      simp [RegularOrbitData.Y_seq, sineDerivProd, matApp_mul]
  set R₀ := |x| + 2
  have hR₀2 : 2 ≤ R₀ := by dsimp [R₀]; linarith [abs_nonneg x]
  have hx_b : (x : ℂ) ∈ ball (0 : ℂ) (R₀ - 1) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp [R₀]; linarith
  have hlim_ratio : Tendsto (fun n : ℕ =>
      (2 * D.opConst * D.K₀) * Real.exp (-(93 / 100) * D.χ * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (93 / 100) * D.χ)
      (by linarith [D.χ_pos])).const_mul (2 * D.opConst * D.K₀)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hlim_ratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hrate_eq : Tendsto (fun n : ℕ =>
      Real.log (eucNorm2 (D₀.Y_seq n)) / (n : ℝ)) atTop (𝓝 (-D.χ)) := by
    have hdiff_zero : Tendsto (fun n : ℕ =>
        (Real.log (eucNorm2 (D₀.Y_seq n)) - Real.log (eucNorm2 (D.Y_seq n))) / (n : ℝ))
        atTop (𝓝 0) := by
      have hbd_ev : ∀ᶠ n : ℕ in atTop,
          |(Real.log (eucNorm2 (D₀.Y_seq n)) - Real.log (eucNorm2 (D.Y_seq n))) / (n : ℝ)| ≤
            Real.log 2 / (n : ℝ) := by
        rw [Filter.eventually_atTop]
        refine ⟨max (max N₁ (D.radAnchor ⌈R₀⌉₊)) 1, fun n hn => ?_⟩
        have hn_anc : D.radAnchor ⌈R₀⌉₊ ≤ n :=
          le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
        have hn1 : N₁ ≤ n :=
          le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
        have herrC := D.norm_deriv_Γ_C_sub_Y_le hR₀2 hn_anc hx_b
        rw [← D.toC2_deriv_Γ (n : ℤ) x, hderiv_trans n, ← toC2_sub] at herrC
        have herrR : norm2 (D₀.Y_seq n - D.Y_seq n) ≤ (1 / 2) * norm2 (D.Y_seq n) := by
          have h1 : norm2 (D₀.Y_seq n - D.Y_seq n) ≤
              2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) :=
            (eucNorm2_le_two_mul_norm_toC2 _).trans
              ((mul_le_mul_of_nonneg_left herrC (by norm_num)).trans (by ring_nf; exact le_rfl))
          have h2 : 2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) =
              ((2 * D.opConst * D.K₀) * Real.exp (-(93 / 100) * D.χ * (n : ℝ))) *
              (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ))) := by
            have hK0 : D.K₀ ≠ 0 := (lt_of_lt_of_le zero_lt_one D.one_le_K₀).ne'
            rw [show ((2 * D.opConst * D.K₀) * Real.exp (-(93 / 100) * D.χ * (n : ℝ))) *
              (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ))) =
              2 * D.opConst * (D.K₀ * D.K₀⁻¹) *
                (Real.exp (-(93 / 100) * D.χ * (n : ℝ)) *
                  Real.exp ((-D.χ - D.eps) * (n : ℝ))) by ring,
              mul_inv_cancel₀ hK0, mul_one, ← Real.exp_add]
            dsimp [RegularOrbitData.eps]; congr 2; ring
          refine h1.trans ?_
          rw [h2]
          exact mul_le_mul ((hN₁ n hn1).le) (D.Y_seq_ge n)
            (mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one D.one_le_K₀)) (Real.exp_nonneg _))
            (by norm_num)
        have hYn_pos : 0 < norm2 (D.Y_seq n) := D.Y_seq_norm_pos n
        have hlo : (1 / 2) * norm2 (D.Y_seq n) ≤ norm2 (D₀.Y_seq n) := by
          have hsym : norm2 (D.Y_seq n - D₀.Y_seq n) = norm2 (D₀.Y_seq n - D.Y_seq n) := by
            rw [← neg_sub, norm2_neg]
          have htri : norm2 (D.Y_seq n) ≤ norm2 (D.Y_seq n - D₀.Y_seq n) + norm2 (D₀.Y_seq n) := by
            simpa using norm2_add_le (D.Y_seq n - D₀.Y_seq n) (D₀.Y_seq n)
          linarith
        have hhi : norm2 (D₀.Y_seq n) ≤ 2 * norm2 (D.Y_seq n) := by
          have htri : norm2 (D₀.Y_seq n) ≤ norm2 (D₀.Y_seq n - D.Y_seq n) + norm2 (D.Y_seq n) := by
            simpa using norm2_add_le (D₀.Y_seq n - D.Y_seq n) (D.Y_seq n)
          linarith
        have hD₀Y_pos : 0 < norm2 (D₀.Y_seq n) := lt_of_lt_of_le (by positivity) hlo
        have hlog_lo : Real.log (norm2 (D.Y_seq n)) - Real.log 2 ≤
            Real.log (norm2 (D₀.Y_seq n)) := by
          have hlo' : (2 : ℝ)⁻¹ * norm2 (D.Y_seq n) ≤ norm2 (D₀.Y_seq n) := by linarith
          have := Real.log_le_log (by positivity) hlo'
          rw [Real.log_mul (by norm_num) hYn_pos.ne', Real.log_inv] at this
          linarith
        have hlog_hi : Real.log (norm2 (D₀.Y_seq n)) ≤
            Real.log (norm2 (D.Y_seq n)) + Real.log 2 := by
          have := Real.log_le_log hD₀Y_pos hhi
          rw [Real.log_mul (by norm_num) hYn_pos.ne'] at this
          linarith
        rw [abs_div, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        rw [eucNorm2_eq_norm2, abs_le]
        exact ⟨by linarith, by linarith⟩
      have h0 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact squeeze_zero_norm' hbd_ev h0
    have hsum : Tendsto (fun n : ℕ =>
        Real.log (eucNorm2 (D.Y_seq n)) / (n : ℝ) +
          (Real.log (eucNorm2 (D₀.Y_seq n)) - Real.log (eucNorm2 (D.Y_seq n))) / (n : ℝ))
        atTop (𝓝 (-D.χ + 0)) := D.rate_Y.add hdiff_zero
    rw [add_zero] at hsum
    exact hsum.congr fun n => by ring
  exact neg_injective (tendsto_nhds_unique D₀.rate_Y hrate_eq)

/-- Bracket identity `B.det * det2 (frameComp B y) y = 1` and affine Cramer decomposition
`e = frameComp B y + (B.det * det2 (frameComp B y) e) • y` when `B.det * det2 e y = 1`. -/
lemma frameComp_det2_and_cramer {B : Matrix (Fin 2) (Fin 2) ℝ} {e y : ℝ × ℝ}
    (hB : B.det ≠ 0) (hy : y ≠ 0) (hbr : B.det * det2 e y = 1) :
    B.det * det2 (frameComp B y) y = 1 ∧
    e = frameComp B y + (B.det * det2 (frameComp B y) e) • y := by
  have hu_ne : matApp B y ≠ 0 := by
    intro h0; apply hy
    rw [← matApp_inv_matApp hB y, h0]; simp [matApp]
  have hns_ne : normSq2 (matApp B y) ≠ 0 := (normSq2_pos_of_ne_zero hu_ne).ne'
  have heuc : det2 (eucComp (matApp B y)) (matApp B y) = 1 := by
    set u := matApp B y
    have h1 : (u.2 / normSq2 u) * u.2 - (-u.1 / normSq2 u) * u.1 =
        (u.1 ^ 2 + u.2 ^ 2) / normSq2 u := by ring
    dsimp [det2, eucComp]
    rw [h1]
    exact div_self hns_ne
  have hD_br : B.det * det2 (frameComp B y) y = 1 := by
    calc B.det * det2 (frameComp B y) y
        = B.det * det2 (matApp B⁻¹ (eucComp (matApp B y))) (matApp B⁻¹ (matApp B y)) := by
          unfold frameComp; rw [matApp_inv_matApp hB y]
      _ = 1 := by rw [det2_matApp, det_inv_of_det_ne_zero hB, heuc, mul_one, mul_inv_cancel₀ hB]
  refine ⟨hD_br, ?_⟩
  set D_y := frameComp B y
  set c := B.det * det2 D_y e
  have hd1 : B.det * (D_y.1 * y.2 - D_y.2 * y.1) = 1 := hD_br
  have hd2 : B.det * (e.1 * y.2 - e.2 * y.1) = 1 := hbr
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, c, det2]
    calc e.1 = e.1 * (B.det * (D_y.1 * y.2 - D_y.2 * y.1)) := by rw [hd1, mul_one]
      _ = D_y.1 * (B.det * (e.1 * y.2 - e.2 * y.1)) +
          B.det * (D_y.1 * e.2 - D_y.2 * e.1) * y.1 := by ring
      _ = D_y.1 + B.det * (D_y.1 * e.2 - D_y.2 * e.1) * y.1 := by rw [hd2, mul_one]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, c, det2]
    calc e.2 = e.2 * (B.det * (D_y.1 * y.2 - D_y.2 * y.1)) := by rw [hd1, mul_one]
      _ = D_y.2 * (B.det * (e.1 * y.2 - e.2 * y.1)) +
          B.det * (D_y.1 * e.2 - D_y.2 * e.1) * y.2 := by ring
      _ = D_y.2 + B.det * (D_y.1 * e.2 - D_y.2 * e.1) * y.2 := by rw [hd2, mul_one]

lemma safeBFam_det_ne_zero {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (A : ℝ) :
    (safeBFam B_fam A).det ≠ 0 := by
  dsimp [safeBFam]
  split_ifs with h
  · exact hB_det A h
  · exact hB_det 1 zero_lt_one

lemma measurable_frameComp_safeBFam {α : Type*} [MeasurableSpace α]
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {fA : α → ℝ} {fy : α → ℝ × ℝ} (hfA : Measurable fA) (hfy : Measurable fy) :
    Measurable (fun w : α => frameComp (safeBFam B_fam (fA w)) (fy w)) := by
  have hB : ∀ u v : Fin 2, Measurable (fun w : α => safeBFam B_fam (fA w) u v) :=
    fun u v => (measurable_safeBFam_entry hB_ana u v).comp hfA
  have hdet : Measurable (fun w : α => (safeBFam B_fam (fA w)).det) := by
    have hEq : (fun w : α => (safeBFam B_fam (fA w)).det) =
        fun w : α => safeBFam B_fam (fA w) 0 0 * safeBFam B_fam (fA w) 1 1 -
          safeBFam B_fam (fA w) 0 1 * safeBFam B_fam (fA w) 1 0 := by
      funext w; simp [Matrix.det_fin_two]
    rw [hEq]
    exact ((hB 0 0).mul (hB 1 1)).sub ((hB 0 1).mul (hB 1 0))
  have hBi : ∀ u v : Fin 2, Measurable (fun w : α => (safeBFam B_fam (fA w))⁻¹ u v) := by
    intro u v
    have hEq : (fun w : α => (safeBFam B_fam (fA w))⁻¹ u v) =
        fun w : α => matInv2 (safeBFam B_fam (fA w)) u v := by
      funext w; rw [inv_eq_matInv2 (safeBFam_det_ne_zero hB_det (fA w))]
    rw [hEq]
    fin_cases u <;> fin_cases v
    · exact hdet.inv.mul (hB 1 1)
    · exact hdet.inv.mul (hB 0 1).neg
    · exact hdet.inv.mul (hB 1 0).neg
    · exact hdet.inv.mul (hB 0 0)
  have hy1 := measurable_fst.comp hfy
  have hy2 := measurable_snd.comp hfy
  have hu1 := ((hB 0 0).mul hy1).add ((hB 0 1).mul hy2)
  have hu2 := ((hB 1 0).mul hy1).add ((hB 1 1).mul hy2)
  have hns := (hu1.pow_const 2).add (hu2.pow_const 2)
  have he1 := hu2.div hns
  have he2 := hu1.neg.div hns
  have ho1 := ((hBi 0 0).mul he1).add ((hBi 0 1).mul he2)
  have ho2 := ((hBi 1 0).mul he1).add ((hBi 1 1).mul he2)
  have hEq_f : (fun w : α => frameComp (safeBFam B_fam (fA w)) (fy w)) =
      fun w : α =>
        ((safeBFam B_fam (fA w))⁻¹ 0 0 *
            ((safeBFam B_fam (fA w) 1 0 * (fy w).1 + safeBFam B_fam (fA w) 1 1 * (fy w).2) /
              ((safeBFam B_fam (fA w) 0 0 * (fy w).1 + safeBFam B_fam (fA w) 0 1 * (fy w).2) ^ 2 +
                (safeBFam B_fam (fA w) 1 0 * (fy w).1 + safeBFam B_fam (fA w) 1 1 * (fy w).2) ^ 2)) +
          (safeBFam B_fam (fA w))⁻¹ 0 1 *
            (-(safeBFam B_fam (fA w) 0 0 * (fy w).1 + safeBFam B_fam (fA w) 0 1 * (fy w).2) /
              ((safeBFam B_fam (fA w) 0 0 * (fy w).1 + safeBFam B_fam (fA w) 0 1 * (fy w).2) ^ 2 +
                (safeBFam B_fam (fA w) 1 0 * (fy w).1 + safeBFam B_fam (fA w) 1 1 * (fy w).2) ^ 2)),
         (safeBFam B_fam (fA w))⁻¹ 1 0 *
            ((safeBFam B_fam (fA w) 1 0 * (fy w).1 + safeBFam B_fam (fA w) 1 1 * (fy w).2) /
              ((safeBFam B_fam (fA w) 0 0 * (fy w).1 + safeBFam B_fam (fA w) 0 1 * (fy w).2) ^ 2 +
                (safeBFam B_fam (fA w) 1 0 * (fy w).1 + safeBFam B_fam (fA w) 1 1 * (fy w).2) ^ 2)) +
          (safeBFam B_fam (fA w))⁻¹ 1 1 *
            (-(safeBFam B_fam (fA w) 0 0 * (fy w).1 + safeBFam B_fam (fA w) 0 1 * (fy w).2) /
              ((safeBFam B_fam (fA w) 0 0 * (fy w).1 + safeBFam B_fam (fA w) 0 1 * (fy w).2) ^ 2 +
                (safeBFam B_fam (fA w) 1 0 * (fy w).1 + safeBFam B_fam (fA w) 1 1 * (fy w).2) ^ 2))) := by
    funext w; simp [frameComp, matApp, eucComp, normSq2]
  rw [hEq_f]
  exact ho1.prodMk ho2

lemma scheduleVecPast_linear (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ)
    (c₁ c₂ : ℝ) (u₁ u₂ : ℝ × ℝ) (l : ℕ) :
    scheduleVecPast A d i₀ z₀ (c₁ • u₁ + c₂ • u₂) l =
      c₁ • scheduleVecPast A d i₀ z₀ u₁ l + c₂ • scheduleVecPast A d i₀ z₀ u₂ l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [scheduleVecPast, ih]
    set M_inv := (scheduleLiftDeriv A d (i₀ + -((l + 1 : ℕ) : ℤ))
      (scheduleTwoSidedOrb A d i₀ z₀ (-((l + 1 : ℕ) : ℤ))))⁻¹
    apply Prod.ext <;> (simp [matApp]; ring)

lemma continuous_scheduleLiftPast_joint (d : SineSchedule) (i₀ : ℤ) (l : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => scheduleLiftPast p.1 d i₀ l p.2) := by
  induction l with
  | zero => exact continuous_snd
  | succ l ih =>
    have h1 := continuous_fst.comp ih
    have h2 := continuous_snd.comp ih
    have hc : Continuous (fun _ : ℝ × (ℝ × ℝ) => d.entry (i₀ - ((l + 1 : ℕ) : ℤ)).natAbs) :=
      continuous_const
    have h2c : Continuous (fun _ : ℝ × (ℝ × ℝ) => (2 : ℝ)) := continuous_const
    exact h2.prodMk (((h2c.mul h2).add ((continuous_fst.mul hc).mul
      (Real.continuous_sin.comp h2))).sub h1)

lemma continuous_scheduleVecPast_joint (d : SineSchedule) (i₀ : ℤ) (l : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
      scheduleVecPast p.1 d i₀ p.2.1 p.2.2 l) := by
  induction l with
  | zero => exact continuous_snd.comp continuous_snd
  | succ l ih =>
    let pz : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (p.1, p.2.1)
    have hpz : Continuous pz := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hzj := (continuous_scheduleLiftPast_joint d i₀ (l + 1)).comp hpz
    have hq := continuous_fst.comp hzj
    have hu1 := continuous_fst.comp ih
    have hu2 := continuous_snd.comp ih
    have hc : Continuous (fun _ : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        d.entry (i₀ + Int.negSucc l).natAbs) := continuous_const
    have h2c : Continuous (fun _ : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (2 : ℝ)) := continuous_const
    have htr := h2c.add ((continuous_fst.mul hc).mul (Real.continuous_cos.comp hq))
    refine (hu2.prodMk (hu1.neg.add (htr.mul hu2))).congr fun p => ?_
    dsimp only [scheduleVecPast]
    have hneg : -((l + 1 : ℕ) : ℤ) = Int.negSucc l := rfl
    rw [hneg, scheduleLiftDeriv_inv_eq_sl2Inv]
    simp [sl2Inv, scheduleLiftDeriv, matApp, scheduleTwoSidedOrb, pz]

/-! #### Chart reference helpers & Borel curve observables at `(p, x)` -/

noncomputable def iRefOfChart (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) : ℕ → ℕ
  | 0 => 0
  | idx + 1 =>
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    let a := code.1; let q_χ := code.2.1; let m_f := code.2.2.1
    let K_B := binKBOf hB_ana hB_det a
    let K_f := (m_f + 1 : ℝ); let A_hi := scaleHi a; let d_max := schedEntryMax d
    let C_q := binCQuad K_B K_f A_hi d_max (q_χ : ℝ)
    binCutoffShear K_B K_f A_hi d_max (q_χ : ℝ) R C_q

noncomputable def chi0OfChart : ℕ → ℝ
  | 0 => 0
  | idx + 1 => (((Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx).2.1 : ℝ)

noncomputable def borelPosChart (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (k : ℕ) :
    ChartState d × ℝ → ℝ × ℝ :=
  borelLimPair (fun n (q : ChartState d × ℝ) =>
    posFin (scheduleKickSeq q.1.1 d q.1.2.1.val) q.1.2.2.1 q.1.2.2.2.2
      (iRefOfChart d R hB_ana hB_det k) n 0 q.2)

noncomputable def borelVelChart (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (k : ℕ) :
    ChartState d × ℝ → ℝ × ℝ :=
  borelLimPair (fun n (q : ChartState d × ℝ) =>
    velFin (scheduleKickSeq q.1.1 d q.1.2.1.val) q.1.2.2.1 q.1.2.2.2.2
      (iRefOfChart d R hB_ana hB_det k) n 0 q.2)

lemma measurableSet_on_chartState_arg {d : SineSchedule} {P : ChartState d × ℝ → Prop}
    (hP : ∀ i₀ : Fin d.period,
      MeasurableSet {r : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ |
        P ((r.1.1, i₀, r.1.2), r.2)}) :
    MeasurableSet {q : ChartState d × ℝ | P q} := by
  have hEq : {q : ChartState d × ℝ | P q} =
      ⋃ i₀ : Fin d.period,
        ((fun q : ChartState d × ℝ => q.1.2.1) ⁻¹' {i₀}) ∩
          ((fun q : ChartState d × ℝ => ((q.1.1, q.1.2.2), q.2)) ⁻¹'
            {r | P ((r.1.1, i₀, r.1.2), r.2)}) := by
    ext ⟨⟨A, i₀, rest⟩, x⟩; simp
  rw [hEq]
  have : Countable (Fin d.period) := Finite.to_countable
  refine MeasurableSet.iUnion fun i₀ => ?_
  have h1 : MeasurableSet ((fun q : ChartState d × ℝ => q.1.2.1) ⁻¹' {i₀}) :=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)) (MeasurableSet.singleton i₀)
  have h2 : MeasurableSet ((fun q : ChartState d × ℝ => ((q.1.1, q.1.2.2), q.2)) ⁻¹'
      {r | P ((r.1.1, i₀, r.1.2), r.2)}) :=
    (((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd) (hP i₀)
  exact h1.inter h2

lemma measurable_borelPosVelChart (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (k : ℕ) :
    Measurable (borelPosChart d R hB_ana hB_det k) ∧
    Measurable (borelVelChart d R hB_ana hB_det k) := by
  set i_ref := iRefOfChart d R hB_ana hB_det k
  have hre : Continuous (re2 : ℂ × ℂ → ℝ × ℝ) :=
    (Complex.continuous_re.comp continuous_fst).prodMk
      (Complex.continuous_re.comp continuous_snd)
  refine ⟨measurable_borelLimPair fun n => ?_, measurable_borelLimPair fun n => ?_⟩
  · intro T hT
    refine measurableSet_on_chartState_arg fun i₀ => ?_
    let g0 : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ :=
      fun r => (r.1.1, r.1.2.1, r.1.2.2.2, (r.2 : ℂ))
    have hg0 : Continuous g0 := (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
        (((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk
          (Complex.continuous_ofReal.comp continuous_snd)))
    exact (hre.comp ((continuous_gammaFin_joint d i₀.val i_ref n 0).comp hg0)).measurable hT
  · intro T hT
    refine measurableSet_on_chartState_arg fun i₀ => ?_
    let g1 : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ :=
      fun r => (r.1.1, r.1.2.1, r.1.2.2.2, ((r.2 + ((n + 1 : ℝ))⁻¹ : ℝ) : ℂ))
    let g2 : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ :=
      fun r => (r.1.1, r.1.2.1, r.1.2.2.2, (r.2 : ℂ))
    have hc_inv : Continuous (fun _ : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ => ((n + 1 : ℝ))⁻¹) :=
      continuous_const
    have hg1 : Continuous g1 := (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
        (((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk
          (Complex.continuous_ofReal.comp (continuous_snd.add hc_inv))))
    have hg2 : Continuous g2 := (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
        (((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk
          (Complex.continuous_ofReal.comp continuous_snd)))
    have hc1 := (continuous_gammaFin_joint d i₀.val i_ref n 0).comp hg1
    have hc2 := (continuous_gammaFin_joint d i₀.val i_ref n 0).comp hg2
    have hcont : Continuous (fun r : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        velFin (scheduleKickSeq r.1.1 d i₀.val) r.1.2.1 r.1.2.2.2 i_ref n 0 r.2) :=
      ((continuous_const : Continuous fun _ : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        (n + 1 : ℝ)).smul (hre.comp (hc1.sub hc2))).congr fun r => by simp [velFin, g1, g2]
    exact hcont.measurable hT

lemma borelPosVelChart_eq_of_regular {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {A : ℝ} (hA : 0 < A) {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : (B_fam A).det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    {k : ℕ} (hk : chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k)
    {x : ℝ} (hx : x ∈ Icc (-R) R) :
    borelPosChart d R hB_ana hB_det k ((A, i₀, z_lift, E, Y), x) = C.Γ 0 x ∧
    borelVelChart d R hB_ana hB_det k ((A, i₀, z_lift, E, Y), x) = deriv (C.Γ 0) x := by
  obtain ⟨idx, rfl, hbin⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA hreg hbr hk
  dsimp only [chartBin] at hbin
  set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  set a := code.1; set q_χ := code.2.1; set m_f := code.2.2.1
  rcases hbin with ⟨hχ₀, hA_mem, hEY, _⟩
  obtain ⟨hKB, hKB_pt, _⟩ := binKBOf_spec hB_ana hB_det a
  have hKf : 1 ≤ (m_f + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m_f]
  have hAhi : 1 ≤ scaleHi a := one_le_scaleHi a
  have hd1 : 1 ≤ schedEntryMax d := one_le_schedEntryMax d
  have hχ_lo : (999 / 1000) * (q_χ : ℝ) ≤ χ :=
    regular_exponent_ge_of_decay hKf rfl hreg (fun n => (hEY n).2)
  obtain ⟨_, hvel_tend⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift))
    hA hA_mem.2 (hB_det A hA) (hKB_pt A hA_mem).2.1 hχ₀ hχ_lo hKB hKf hAhi hd1 hR
    (fun n => abs_entry_le_schedEntryMax d _) rfl hreg hbr
    (fun n => (hEY n).1) (fun n => (hEY n).2)
  set i_ref := iRefOfChart d R hB_ana hB_det (idx + 1)
  have hiref_ge : binCutoff (binKBOf hB_ana hB_det a) (m_f + 1 : ℝ) (scaleHi a)
      (schedEntryMax d) (q_χ : ℝ) R ≤ i_ref :=
    (binCutoffShear_ge _ _ _ _ _ _ _).2.1
  have hx_R1 : x ∈ Icc (-(R + 1)) (R + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ht_pos, ht_vel⟩ := hvel_tend i_ref hiref_ge 0 (Nat.zero_le _) x hx_R1
  have hC0_eq : C.Γ 0 = (mkRegularOrbitData hA (hB_det A hA)
      (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).Γ ((0 : ℕ) : ℤ) :=
    funext (canonicalCurve_unique hA (hB_det A hA) (z := (i₀, radianLiftProj z_lift))
      rfl hreg hbr C (mkCanonicalCurve hA (hB_det A hA) rfl hreg hbr) 0)
  rw [← hC0_eq] at ht_pos ht_vel
  exact ⟨borelLimPair_eq_of_tendsto ht_pos, borelLimPair_eq_of_tendsto ht_vel⟩

/-! #### Past regularity bins `pastBin`, `mCutOf`, and backward exponential bounds -/

/-- `idx_p`-th Borel past bin on `ChartState d × ℝ`, decoding `(q_χp, m_p) : ℚ × ℕ`. -/
noncomputable def pastBin (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (idx_p : ℕ) :
    Set (ChartState d × ℝ) :=
  let code_p := (Denumerable.eqv (ℚ × ℕ)).symm idx_p
  let q_χp : ℚ := code_p.1
  let m_p : ℕ := code_p.2
  let χ_p : ℝ := (q_χp : ℝ)
  let K_p : ℝ := (m_p + 1 : ℝ)
  { r : ChartState d × ℝ |
    let k := chartIdxOf d R hB_ana hB_det r.1
    let χ₀ := chi0OfChart k
    let z_x := borelPosChart d R hB_ana hB_det k r
    let y_x := borelVelChart d R hB_ana hB_det k r
    let D_x := frameComp (safeBFam B_fam r.1.1) y_x
    1 ≤ k ∧ (0 : ℝ) < χ_p ∧ (1 / 2 : ℝ) * χ₀ ≤ χ_p ∧ χ_p ≤ 2 * χ₀ ∧
    (∀ l : ℕ,
      norm2 (scheduleVecPast r.1.1 d r.1.2.1.val z_x y_x l) ≤
        K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ))) ∧
    (∀ N : ℕ, ∃ q : ℚ, |(q : ℝ)| ≤ K_p ∧
      ∀ l ∈ Finset.range (N + 1),
        norm2 (scheduleVecPast r.1.1 d r.1.2.1.val z_x (D_x + (q : ℝ) • y_x) l) ≤
          K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + ((N + 1 : ℝ))⁻¹) }

lemma measurableSet_pastBin (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (idx_p : ℕ) :
    MeasurableSet (pastBin d R hB_ana hB_det idx_p) := by
  dsimp only [pastBin]
  set code_p := (Denumerable.eqv (ℚ × ℕ)).symm idx_p
  set q_χp := code_p.1; set m_p := code_p.2
  set χ_p : ℝ := (q_χp : ℝ); set K_p : ℝ := (m_p + 1 : ℝ)
  let kFn : ChartState d × ℝ → ℕ := fun r => chartIdxOf d R hB_ana hB_det r.1
  have hk_meas : Measurable kFn := (measurable_chartIdxOf d R hB_ana hB_det).comp measurable_fst
  -- Partition by `k = kFn r : ℕ` so `borelPosChart k` and `borelVelChart k` have fixed `k`!
  let fiberSet : ℕ → Set (ChartState d × ℝ) := fun k =>
    { r : ChartState d × ℝ |
      let χ₀ := chi0OfChart k
      let z_x := borelPosChart d R hB_ana hB_det k r
      let y_x := borelVelChart d R hB_ana hB_det k r
      let D_x := frameComp (safeBFam B_fam r.1.1) y_x
      1 ≤ k ∧ (0 : ℝ) < χ_p ∧ (1 / 2 : ℝ) * χ₀ ≤ χ_p ∧ χ_p ≤ 2 * χ₀ ∧
      (∀ l : ℕ,
        norm2 (scheduleVecPast r.1.1 d r.1.2.1.val z_x y_x l) ≤
          K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ))) ∧
      (∀ N : ℕ, ∃ q : ℚ, |(q : ℝ)| ≤ K_p ∧
        ∀ l ∈ Finset.range (N + 1),
          norm2 (scheduleVecPast r.1.1 d r.1.2.1.val z_x (D_x + (q : ℝ) • y_x) l) ≤
            K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + ((N + 1 : ℝ))⁻¹) }
  have hpart : { r : ChartState d × ℝ | r ∈ pastBin d R hB_ana hB_det idx_p } =
      ⋃ k : ℕ, (kFn ⁻¹' {k}) ∩ fiberSet k := by
    ext r
    simp only [Set.mem_ofPred, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro hr; exact ⟨kFn r, rfl, hr⟩
    · rintro ⟨k, rfl, hr⟩; exact hr
  change MeasurableSet { r : ChartState d × ℝ | r ∈ pastBin d R hB_ana hB_det idx_p }
  rw [hpart]
  refine MeasurableSet.iUnion fun k => (hk_meas (MeasurableSet.singleton k)).inter ?_
  obtain ⟨hpos_m, hvel_m⟩ := measurable_borelPosVelChart d R hB_ana hB_det k
  have hfA : Measurable (fun r : ChartState d × ℝ => r.1.1) :=
    measurable_fst.comp measurable_fst
  have hD_m : Measurable (fun r : ChartState d × ℝ =>
      frameComp (safeBFam B_fam r.1.1) (borelVelChart d R hB_ana hB_det k r)) :=
    measurable_frameComp_safeBFam hB_ana hB_det hfA hvel_m
  have hnorm2_cont : Continuous (norm2 : ℝ × ℝ → ℝ) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hvec_meas : ∀ (fv : ChartState d × ℝ → ℝ × ℝ), Measurable fv → ∀ l : ℕ,
      Measurable (fun r : ChartState d × ℝ =>
        norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
          (borelPosChart d R hB_ana hB_det k r) (fv r) l)) := by
    intro fv hfv l T hT
    refine measurableSet_on_chartState_arg fun i₀ => ?_
    let emb : (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ChartState d × ℝ :=
      fun s => ((s.1.1, i₀, s.1.2), s.2)
    have hemb : Measurable emb :=
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_fst))).prodMk measurable_snd
    have htriple : Measurable (fun s =>
        ((emb s).1.1, borelPosChart d R hB_ana hB_det k (emb s), fv (emb s))) :=
      (hfA.comp hemb).prodMk ((hpos_m.comp hemb).prodMk (hfv.comp hemb))
    exact ((hnorm2_cont.comp (continuous_scheduleVecPast_joint d i₀.val l)).measurable.comp
      htriple) hT
  have hc0 : MeasurableSet { _r : ChartState d × ℝ |
      1 ≤ k ∧ (0 : ℝ) < χ_p ∧ (1 / 2 : ℝ) * chi0OfChart k ≤ χ_p ∧ χ_p ≤ 2 * chi0OfChart k } :=
    MeasurableSet.const _
  have hc1 : MeasurableSet { r : ChartState d × ℝ |
      ∀ l : ℕ, norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
        (borelPosChart d R hB_ana hB_det k r) (borelVelChart d R hB_ana hB_det k r) l) ≤
          K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) } := by
    have hEq : { r : ChartState d × ℝ | ∀ l : ℕ,
        norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
          (borelPosChart d R hB_ana hB_det k r) (borelVelChart d R hB_ana hB_det k r) l) ≤
            K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) } =
        ⋂ l : ℕ, { r | norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
          (borelPosChart d R hB_ana hB_det k r) (borelVelChart d R hB_ana hB_det k r) l) ≤
            K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) } := by ext r; simp
    rw [hEq]
    exact MeasurableSet.iInter fun l => (hvec_meas _ hvel_m l) measurableSet_Iic
  have hc2 : MeasurableSet { r : ChartState d × ℝ |
      ∀ N : ℕ, ∃ q : ℚ, |(q : ℝ)| ≤ K_p ∧
        ∀ l ∈ Finset.range (N + 1),
          norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
            (borelPosChart d R hB_ana hB_det k r)
            (frameComp (safeBFam B_fam r.1.1) (borelVelChart d R hB_ana hB_det k r) +
              (q : ℝ) • borelVelChart d R hB_ana hB_det k r) l) ≤
            K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + ((N + 1 : ℝ))⁻¹ } := by
    have hEq : { r : ChartState d × ℝ |
        ∀ N : ℕ, ∃ q : ℚ, |(q : ℝ)| ≤ K_p ∧
          ∀ l ∈ Finset.range (N + 1),
            norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
              (borelPosChart d R hB_ana hB_det k r)
              (frameComp (safeBFam B_fam r.1.1) (borelVelChart d R hB_ana hB_det k r) +
                (q : ℝ) • borelVelChart d R hB_ana hB_det k r) l) ≤
              K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + ((N + 1 : ℝ))⁻¹ } =
        ⋂ N : ℕ, ⋃ q : ℚ,
          { _r | |(q : ℝ)| ≤ K_p } ∩
            ⋂ l ∈ Finset.range (N + 1),
              { r | norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
                (borelPosChart d R hB_ana hB_det k r)
                (frameComp (safeBFam B_fam r.1.1) (borelVelChart d R hB_ana hB_det k r) +
                  (q : ℝ) • borelVelChart d R hB_ana hB_det k r) l) ≤
                K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + ((N + 1 : ℝ))⁻¹ } := by
      ext r; simp
    rw [hEq]
    refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun q =>
      (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun l _ => ?_)
    have hcand_m : Measurable (fun r : ChartState d × ℝ =>
        frameComp (safeBFam B_fam r.1.1) (borelVelChart d R hB_ana hB_det k r) +
          (q : ℝ) • borelVelChart d R hB_ana hB_det k r) := by
      have h1 := ((measurable_fst.comp hD_m).add
        ((measurable_const : Measurable fun _ : ChartState d × ℝ => (q : ℝ)).mul
          (measurable_fst.comp hvel_m)))
      have h2 := ((measurable_snd.comp hD_m).add
        ((measurable_const : Measurable fun _ : ChartState d × ℝ => (q : ℝ)).mul
          (measurable_snd.comp hvel_m)))
      exact h1.prodMk h2
    exact (hvec_meas _ hcand_m l) measurableSet_Iic
  have hfib_eq : fiberSet k =
      { _r | 1 ≤ k ∧ (0 : ℝ) < χ_p ∧ (1 / 2 : ℝ) * chi0OfChart k ≤ χ_p ∧ χ_p ≤ 2 * chi0OfChart k } ∩
      ({ r | ∀ l : ℕ, norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
          (borelPosChart d R hB_ana hB_det k r) (borelVelChart d R hB_ana hB_det k r) l) ≤
            K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) } ∩
       { r | ∀ N : ℕ, ∃ q : ℚ, |(q : ℝ)| ≤ K_p ∧
          ∀ l ∈ Finset.range (N + 1),
            norm2 (scheduleVecPast r.1.1 d r.1.2.1.val
              (borelPosChart d R hB_ana hB_det k r)
              (frameComp (safeBFam B_fam r.1.1) (borelVelChart d R hB_ana hB_det k r) +
                (q : ℝ) • borelVelChart d R hB_ana hB_det k r) l) ≤
              K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + ((N + 1 : ℝ))⁻¹ }) := by
    ext r; simp [fiberSet, and_assoc]
  rw [hfib_eq]
  exact hc0.inter (hc1.inter hc2)

/-- Measurable past-regularity cutoff `m_cut : ChartState d × ℝ → ℕ`. -/
noncomputable def mCutOf (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (r : ChartState d × ℝ) : ℕ := by
  classical
  exact if h : ∃ idx_p : ℕ, r ∈ pastBin d R hB_ana hB_det idx_p then Nat.find h + 1 else 0

lemma measurable_mCutOf (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) :
    Measurable (mCutOf d R hB_ana hB_det) :=
  measurable_natFind_succ (measurableSet_pastBin d R hB_ana hB_det)

/-- Every regular argument `(p, x)` (`x ∈ Icc (-R) R`) belongs to some `pastBin idx_p`. -/
lemma exists_pastBin_of_regular_arg {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {A : ℝ} (hA : 0 < A) {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : (B_fam A).det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    {x : ℝ} (hx : x ∈ Icc (-R) R) {e_x : ℝ × ℝ} {χ_x : ℝ}
    (hreg_x : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x)
    (hbr_x : (B_fam A).det * det2 e_x (deriv (C.Γ 0) x) = 1) :
    ∃ idx_p : ℕ, ((A, i₀, z_lift, E, Y), x) ∈ pastBin d R hB_ana hB_det idx_p := by
  set p : ChartState d := (A, i₀, z_lift, E, Y)
  set k := chartIdxOf d R hB_ana hB_det p
  obtain ⟨idx, hk_eq, hbin⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA hreg hbr
    (rfl : chartIdxOf d R hB_ana hB_det p = k)
  obtain ⟨hpos_eq, hvel_eq⟩ := borelPosVelChart_eq_of_regular hR hB_ana hB_det hA hreg hbr C
    (rfl : chartIdxOf d R hB_ana hB_det p = k) hx
  dsimp only [chartBin] at hbin
  set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  rcases hbin with ⟨hχ₀_pos, h_u1, hEY, h_u2⟩
  clear h_u1 h_u2
  have hKf : 1 ≤ (code.2.2.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) code.2.2.1]
  have hχ_lo : (999 / 1000) * (code.2.1 : ℝ) ≤ χ :=
    regular_exponent_ge_of_decay hKf rfl hreg (fun n => (hEY n).2)
  have hχ_hi : χ ≤ (1001 / 1000) * (code.2.1 : ℝ) :=
    regular_exponent_le_of_growth hKf rfl hreg (fun n => (hEY n).1)
  clear hEY
  have hχx_eq : χ_x = χ := regular_arg_exponent_eq hA (hB_det A hA) hreg hbr C hreg_x hbr_x
  have hχx_pos : 0 < χ_x := hreg_x.1
  obtain ⟨q_χp, hqp_lo, hqp_hi⟩ := exists_rat_btwn
    (show (1000 / 1001 : ℝ) * χ_x < (1000 / 999 : ℝ) * χ_x by linarith only [hχx_pos])
  set χ_p : ℝ := (q_χp : ℝ)
  have hχp_pos : 0 < χ_p := lt_trans (by positivity) hqp_lo
  change k = idx + 1 at hk_eq
  have hχ₀_eq : chi0OfChart k = (code.2.1 : ℝ) := by rw [hk_eq]; rfl
  -- Extract past frame prefactor `K_raw` at slack `ε_p > 0`
  set z_x := C.Γ 0 x
  set y_x := deriv (C.Γ 0) x
  set ε_p := min ((1001 / 1000) * χ_p - χ_x) (χ_x - (999 / 1000) * χ_p)
  have hεp_pos : 0 < ε_p := lt_min (by linarith) (by linarith)
  let e_past := scheduleVecPast A d i₀.val z_x e_x
  let y_past := scheduleVecPast A d i₀.val z_x y_x
  have hdet_past : ∀ l : ℕ, (B_fam A).det * det2 (e_past l) (y_past l) = 1 := by
    intro l; induction l with
    | zero => exact hbr_x
    | succ l ih =>
      dsimp [e_past, y_past, scheduleVecPast]
      rw [det2_matApp, det_inv_of_det_ne_zero (by rw [det_scheduleLiftDeriv]; exact one_ne_zero),
        det_scheduleLiftDeriv, inv_one, one_mul]; exact ih
  have he_rate : Tendsto (fun l : ℕ => Real.log (norm2 (e_past l)) / (l : ℝ)) atTop (𝓝 (-χ_x)) :=
    hreg_x.2.2.2.2.1.congr fun l => by
      rw [cocycleProdGen_inv_eq_scheduleVecPast A d (i₀, radianLiftProj z_x) z_x e_x rfl l]
  have hy_rate : Tendsto (fun l : ℕ => Real.log (norm2 (y_past l)) / (l : ℝ)) atTop (𝓝 χ_x) :=
    hreg_x.2.2.2.2.2.congr fun l => by
      rw [cocycleProdGen_inv_eq_scheduleVecPast A d (i₀, radianLiftProj z_x) z_x y_x rfl l]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (he_rate.eventually (gt_mem_nhds (by linarith : -χ_x < -χ_x + ε_p)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hy_rate.eventually (gt_mem_nhds (by linarith : χ_x < χ_x + ε_p)))
  set N₀ := max (max N₁ N₂) 1
  let pterm : ℕ → ℝ := fun l =>
    norm2 (e_past l) * Real.exp (-((-χ_x + ε_p) * (l : ℝ))) +
    norm2 (y_past l) * Real.exp (-((χ_x + ε_p) * (l : ℝ)))
  have hpt_nn : ∀ l, 0 ≤ pterm l := fun l =>
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
  set D_x := frameComp (B_fam A) y_x
  set c_x := (B_fam A).det * det2 D_x e_x
  have hyx_ne : y_x ≠ 0 := by
    intro h0; have := hbr_x; simp [y_x, h0, det2] at this
  have hex_decomp : e_x = D_x + c_x • y_x :=
    (frameComp_det2_and_cramer (hB_det A hA) hyx_ne hbr_x).2
  set K_raw := 1 + |c_x| + ∑ l ∈ Finset.range N₀, pterm l
  set m_p : ℕ := ⌈K_raw⌉₊
  set K_p : ℝ := (m_p + 1 : ℝ)
  have hKp_ge : K_raw ≤ K_p := le_trans (Nat.le_ceil K_raw) (by dsimp [K_p]; linarith)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range N₀, pterm l := Finset.sum_nonneg fun l _ => hpt_nn l
  have hKp1 : 1 ≤ K_p := by dsimp [K_raw] at hKp_ge; linarith [abs_nonneg c_x]
  have hcx_1 : |c_x| + 1 ≤ K_p := by dsimp [K_raw] at hKp_ge; linarith
  have he_bd : ∀ l : ℕ, norm2 (e_past l) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) := by
    intro l
    have hε2 : -χ_x + ε_p ≤ -(999 / 1000) * χ_p := by
      have := min_le_right ((1001 / 1000) * χ_p - χ_x) (χ_x - (999 / 1000) * χ_p)
      linarith
    have hex_le : Real.exp ((-χ_x + ε_p) * (l : ℝ)) ≤
        Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε2 (Nat.cast_nonneg l))
    by_cases hl : l < N₀
    · have hs := Finset.single_le_sum (fun m _ => hpt_nn m) (Finset.mem_range.mpr hl)
      have h1 : norm2 (e_past l) * Real.exp (-((-χ_x + ε_p) * (l : ℝ))) ≤ K_p := by
        have : 0 ≤ norm2 (y_past l) * Real.exp (-((χ_x + ε_p) * (l : ℝ))) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
        dsimp [K_raw, pterm] at hKp_ge hs; linarith [abs_nonneg c_x]
      calc norm2 (e_past l)
          = (norm2 (e_past l) * Real.exp (-((-χ_x + ε_p) * (l : ℝ)))) *
              Real.exp ((-χ_x + ε_p) * (l : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
            mul_le_mul h1 hex_le (Real.exp_nonneg _) (by linarith)
    · have hlN : N₀ ≤ l := not_lt.mp hl
      have hl1 : N₁ ≤ l := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlN)
      have hpos : (0 : ℝ) < (l : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hlN))
      have he_ne : e_past l ≠ 0 := by intro h0; have := hdet_past l; simp [h0, det2] at this
      have hlt := (div_lt_iff₀ hpos).mp (hN₁ l hl1)
      have hexp : norm2 (e_past l) ≤ Real.exp ((-χ_x + ε_p) * (l : ℝ)) := by
        rw [← Real.exp_log (norm2_pos_of_ne_zero he_ne)]; exact Real.exp_le_exp.mpr hlt.le
      calc norm2 (e_past l)
          ≤ 1 * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) := by
            rw [one_mul]; exact hexp.trans hex_le
        _ ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
            mul_le_mul_of_nonneg_right hKp1 (Real.exp_nonneg _)
  have hy_bd : ∀ l : ℕ, norm2 (y_past l) ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) := by
    intro l
    have hε1 : χ_x + ε_p ≤ (1001 / 1000) * χ_p := by
      have := min_le_left ((1001 / 1000) * χ_p - χ_x) (χ_x - (999 / 1000) * χ_p)
      linarith
    have hex_le : Real.exp ((χ_x + ε_p) * (l : ℝ)) ≤
        Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg l))
    by_cases hl : l < N₀
    · have hs := Finset.single_le_sum (fun m _ => hpt_nn m) (Finset.mem_range.mpr hl)
      have h1 : norm2 (y_past l) * Real.exp (-((χ_x + ε_p) * (l : ℝ))) ≤ K_p := by
        have : 0 ≤ norm2 (e_past l) * Real.exp (-((-χ_x + ε_p) * (l : ℝ))) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
        dsimp [K_raw, pterm] at hKp_ge hs; linarith [abs_nonneg c_x]
      calc norm2 (y_past l)
          = (norm2 (y_past l) * Real.exp (-((χ_x + ε_p) * (l : ℝ)))) *
              Real.exp ((χ_x + ε_p) * (l : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) :=
            mul_le_mul h1 hex_le (Real.exp_nonneg _) (by linarith)
    · have hlN : N₀ ≤ l := not_lt.mp hl
      have hl2 : N₂ ≤ l := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlN)
      have hpos : (0 : ℝ) < (l : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hlN))
      have hy_ne : y_past l ≠ 0 := by intro h0; have := hdet_past l; simp [h0, det2] at this
      have hlt := (div_lt_iff₀ hpos).mp (hN₂ l hl2)
      have hexp : norm2 (y_past l) ≤ Real.exp ((χ_x + ε_p) * (l : ℝ)) := by
        rw [← Real.exp_log (norm2_pos_of_ne_zero hy_ne)]; exact Real.exp_le_exp.mpr hlt.le
      calc norm2 (y_past l)
          ≤ 1 * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) := by
            rw [one_mul]; exact hexp.trans hex_le
        _ ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) :=
            mul_le_mul_of_nonneg_right hKp1 (Real.exp_nonneg _)
  refine ⟨(Denumerable.eqv (ℚ × ℕ)) (q_χp, m_p), ?_⟩
  dsimp only [pastBin]
  rw [Equiv.symm_apply_apply]
  change 1 ≤ k ∧ (0 : ℝ) < χ_p ∧ (1 / 2 : ℝ) * chi0OfChart k ≤ χ_p ∧ χ_p ≤ 2 * chi0OfChart k ∧ _
  rw [hpos_eq, hvel_eq, safeBFam_of_pos B_fam hA, hχ₀_eq]
  refine ⟨by omega, hχp_pos, by linarith only [hχ_lo, hχx_eq, hqp_lo, hχ₀_pos],
    by linarith only [hχ_hi, hχx_eq, hqp_hi, hχ₀_pos], hy_bd, fun N => ?_⟩
  set M_N := K_p * Real.exp ((1001 / 1000) * χ_p * (N : ℝ))
  have hMN_pos : 0 < M_N := mul_pos (lt_of_lt_of_le zero_lt_one hKp1) (Real.exp_pos _)
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := Nat.cast_add_one_pos N
  set δ_N := min 1 (((N + 1 : ℝ) * M_N)⁻¹)
  have hδ_pos : 0 < δ_N := lt_min zero_lt_one (inv_pos.mpr (mul_pos hN1_pos hMN_pos))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c_x < c_x + δ_N by linarith only [hδ_pos])
  have hqc_le : |(q : ℝ) - c_x| ≤ δ_N := by
    rw [abs_of_pos (by linarith only [hq1])]; linarith only [hq2]
  have hq_abs : |(q : ℝ)| ≤ K_p := by
    have htri := abs_add_le c_x ((q : ℝ) - c_x)
    have h1 : δ_N ≤ 1 := min_le_left _ _
    rw [add_sub_cancel] at htri; linarith only [htri, hqc_le, h1, hcx_1]
  refine ⟨q, hq_abs, fun l hl => ?_⟩
  have hl_le : (l : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hcand_eq : D_x + (q : ℝ) • y_x = (1 : ℝ) • e_x + ((q : ℝ) - c_x) • y_x := by
    rw [hex_decomp]; ext <;> (simp; ring)
  rw [hcand_eq, scheduleVecPast_linear, one_smul]
  refine (norm2_add_le _ _).trans (add_le_add (he_bd l) ?_)
  rw [norm2_smul]
  have hex_lN : Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) ≤
      Real.exp ((1001 / 1000) * χ_p * (N : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl_le (by linarith only [hχp_pos]))
  have hδ2 : δ_N ≤ ((N + 1 : ℝ) * M_N)⁻¹ := min_le_right _ _
  calc |(q : ℝ) - c_x| * norm2 (y_past l)
      ≤ δ_N * M_N :=
        mul_le_mul hqc_le ((hy_bd l).trans (mul_le_mul_of_nonneg_left hex_lN (by linarith only [hKp1])))
          (Real.sqrt_nonneg _) hδ_pos.le
    _ ≤ ((N + 1 : ℝ) * M_N)⁻¹ * M_N := mul_le_mul_of_nonneg_right hδ2 hMN_pos.le
    _ = ((N + 1 : ℝ))⁻¹ := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hMN_pos.ne', mul_one]

/-- Unpacks `mCutOf ((A, i₀, z_lift, E, Y), x) ≤ M` for a regular argument `x ∈ Icc (-R) R`,
recovering `idx_p < M`, `(1/2) χ₀ ≤ χ_p ≤ 2 χ₀`, `|c_x| ≤ K_p`, and two-sided backward bounds
`norm2 (y_{-l}) ≤ K_p * exp (1.001 χ_p l)` and `norm2 (e_{-l}) ≤ K_p * exp (-0.999 χ_p l)`. -/
lemma pastBin_regular_bounds {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {A : ℝ} (hA : 0 < A) {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : (B_fam A).det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    {k M : ℕ} (hk : chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k)
    {x : ℝ} (hx : x ∈ Icc (-R) R) {e_x : ℝ × ℝ} {χ_x : ℝ}
    (hreg_x : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x)
    (hbr_x : (B_fam A).det * det2 e_x (deriv (C.Γ 0) x) = 1)
    (hm : mCutOf d R hB_ana hB_det ((A, i₀, z_lift, E, Y), x) ≤ M) :
    ∃ idx_p : ℕ, idx_p < M ∧
      let code_p := (Denumerable.eqv (ℚ × ℕ)).symm idx_p
      let χ_p : ℝ := (code_p.1 : ℝ)
      let K_p : ℝ := (code_p.2 + 1 : ℝ)
      (0 : ℝ) < χ_p ∧ (1 / 2 : ℝ) * chi0OfChart k ≤ χ_p ∧ χ_p ≤ 2 * chi0OfChart k ∧
      |(B_fam A).det * det2 (curveCompSeq (B_fam A) C 0 x) e_x| ≤ K_p ∧
      (∀ l : ℕ, norm2 (scheduleVecPast A d i₀.val (C.Γ 0 x) (deriv (C.Γ 0) x) l) ≤
        K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ))) ∧
      (∀ l : ℕ, norm2 (scheduleVecPast A d i₀.val (C.Γ 0 x) e_x l) ≤
        K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) := by
  classical
  have hex := exists_pastBin_of_regular_arg hR hB_ana hB_det hA hreg hbr C hx hreg_x hbr_x
  dsimp [mCutOf] at hm
  split_ifs at hm with h
  swap
  · exact absurd hex h
  set idx_p := Nat.find h
  have hlt_M : idx_p < M := Nat.lt_of_succ_le hm
  have hpast := Nat.find_spec h
  obtain ⟨hpos_eq, hvel_eq⟩ := borelPosVelChart_eq_of_regular hR hB_ana hB_det hA hreg hbr C hk hx
  dsimp only [pastBin] at hpast
  rw [Set.mem_ofPred] at hpast
  dsimp only at hpast
  rw [hk, hpos_eq, hvel_eq, safeBFam_of_pos B_fam hA] at hpast
  set code_p := (Denumerable.eqv (ℚ × ℕ)).symm idx_p
  set χ_p : ℝ := (code_p.1 : ℝ)
  set K_p : ℝ := (code_p.2 + 1 : ℝ)
  rcases hpast with ⟨_, hχp_pos, hχp_lo, hχp_hi, hy_bd, hrat_N⟩
  choose q_seq hq_abs hq_bd using hrat_N
  set z_x := C.Γ 0 x
  set y_x := deriv (C.Γ 0) x
  set D_x := frameComp (B_fam A) y_x
  change (0 : ℝ) < χ_p at hχp_pos
  change (1 / 2 : ℝ) * chi0OfChart k ≤ χ_p at hχp_lo
  change χ_p ≤ 2 * chi0OfChart k at hχp_hi
  change ∀ N : ℕ, |(q_seq N : ℝ)| ≤ K_p at hq_abs
  change ∀ l : ℕ, norm2 (scheduleVecPast A d i₀.val z_x y_x l) ≤
    K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) at hy_bd
  change ∀ (N l : ℕ), l ∈ Finset.range (N + 1) →
    norm2 (scheduleVecPast A d i₀.val z_x (D_x + (q_seq N : ℝ) • y_x) l) ≤
      K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + ((N + 1 : ℝ))⁻¹ at hq_bd
  set c_x := (B_fam A).det * det2 D_x e_x
  have hyx_ne : y_x ≠ 0 := by intro h0; have := hbr_x; simp [y_x, h0, det2] at this
  have hex_decomp : e_x = D_x + c_x • y_x :=
    (frameComp_det2_and_cramer (hB_det A hA) hyx_ne hbr_x).2
  -- Show `(q_seq N : ℝ) → c_x` as `N → ∞` by testing `l = N`!
  let e_past := scheduleVecPast A d i₀.val z_x e_x
  let y_past := scheduleVecPast A d i₀.val z_x y_x
  have hdet_past : ∀ l : ℕ, (B_fam A).det * det2 (e_past l) (y_past l) = 1 := by
    intro l; induction l with
    | zero => exact hbr_x
    | succ l ih =>
      dsimp [e_past, y_past, scheduleVecPast]
      rw [det2_matApp, det_inv_of_det_ne_zero (by rw [det_scheduleLiftDeriv]; exact one_ne_zero),
        det_scheduleLiftDeriv, inv_one, one_mul]; exact ih
  have he_rate : Tendsto (fun l : ℕ => Real.log (norm2 (e_past l)) / (l : ℝ)) atTop (𝓝 (-χ_x)) :=
    hreg_x.2.2.2.2.1.congr fun l => by
      rw [cocycleProdGen_inv_eq_scheduleVecPast A d (i₀, radianLiftProj z_x) z_x e_x rfl l]
  have hχx_pos : 0 < χ_x := hreg_x.1
  have he_zero : Tendsto (fun N : ℕ => norm2 (e_past N)) atTop (𝓝 0) := by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (he_rate.eventually (gt_mem_nhds (show -χ_x < -(χ_x / 2) by linarith)))
    have hbd_ev : ∀ᶠ N : ℕ in atTop, norm2 (e_past N) ≤ Real.exp (-(χ_x / 2) * (N : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (max N₁ 1)] with N hN
      have hpos : (0 : ℝ) < (N : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
      have he_ne : e_past N ≠ 0 := by intro h0; have := hdet_past N; simp [h0, det2] at this
      have hlt := (div_lt_iff₀ hpos).mp (hN₁ N (le_trans (le_max_left _ _) hN))
      rw [← Real.exp_log (norm2_pos_of_ne_zero he_ne)]
      exact Real.exp_le_exp.mpr hlt.le
    exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hbd_ev
      (by simpa [neg_mul] using tendsto_exp_neg_mul_nat (c := χ_x / 2) (by linarith))
  have hy_ge1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ norm2 (y_past N) := by
    have hsmall : ∀ᶠ N : ℕ in atTop, norm2 (e_past N) < (2 * |(B_fam A).det|)⁻¹ :=
      he_zero.eventually (gt_mem_nhds (inv_pos.mpr (mul_pos two_pos (abs_pos.mpr (hB_det A hA)))))
    filter_upwards [hsmall] with N hN
    have h1 : (1 : ℝ) ≤ 2 * |(B_fam A).det| * norm2 (e_past N) * norm2 (y_past N) := by
      have hEq : (1 : ℝ) = |(B_fam A).det * det2 (e_past N) (y_past N)| := by
        rw [hdet_past N]; norm_num
      rw [hEq, abs_mul]
      calc |(B_fam A).det| * |det2 (e_past N) (y_past N)|
          ≤ |(B_fam A).det| * (2 * norm2 (e_past N) * norm2 (y_past N)) :=
            mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
        _ = _ := by ring
    have h2 : 2 * |(B_fam A).det| * norm2 (e_past N) ≤ 1 := by
      have hpos2 : 0 < 2 * |(B_fam A).det| := mul_pos two_pos (abs_pos.mpr (hB_det A hA))
      have hlt := mul_lt_mul_of_pos_left hN hpos2
      rw [mul_inv_cancel₀ hpos2.ne'] at hlt
      exact hlt.le
    have hy_nn : 0 ≤ norm2 (y_past N) := Real.sqrt_nonneg _
    nlinarith
  have hrhs_zero : Tendsto (fun N : ℕ =>
      norm2 (e_past N) + K_p * Real.exp (-(999 / 1000) * χ_p * (N : ℝ)) + ((N + 1 : ℝ))⁻¹)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => K_p * Real.exp (-(999 / 1000) * χ_p * (N : ℝ)))
        atTop (𝓝 0) := by
      simpa [neg_mul] using (tendsto_exp_neg_mul_nat
        (c := (999 / 1000) * χ_p) (by linarith)).const_mul K_p
    have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact this.congr fun N => rfl
    simpa using (he_zero.add h1).add h2
  have hqc_zero : Tendsto (fun N : ℕ => |(q_seq N : ℝ) - c_x|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hrhs_zero
    filter_upwards [hy_ge1] with N hN
    have hcand_N := hq_bd N N (Finset.mem_range.mpr (Nat.lt_succ_self N))
    have hlin : D_x + (q_seq N : ℝ) • y_x = (1 : ℝ) • e_x + ((q_seq N : ℝ) - c_x) • y_x := by
      rw [hex_decomp]; ext <;> (simp; ring)
    rw [hlin, scheduleVecPast_linear, one_smul] at hcand_N
    have htri : norm2 (((q_seq N : ℝ) - c_x) • y_past N) ≤
        norm2 (e_past N + ((q_seq N : ℝ) - c_x) • y_past N) + norm2 (e_past N) := by
      have := norm2_sub_le (e_past N + ((q_seq N : ℝ) - c_x) • y_past N) (e_past N)
      rwa [add_sub_cancel_left] at this
    rw [norm2_smul] at htri
    calc |(q_seq N : ℝ) - c_x|
        = |(q_seq N : ℝ) - c_x| * 1 := (mul_one _).symm
      _ ≤ |(q_seq N : ℝ) - c_x| * norm2 (y_past N) :=
          mul_le_mul_of_nonneg_left hN (abs_nonneg _)
      _ ≤ _ := by linarith
  have hq_tend : Tendsto (fun N : ℕ => (q_seq N : ℝ)) atTop (𝓝 c_x) := by
    have h1 : Tendsto (fun N : ℕ => (q_seq N : ℝ) - c_x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hqc_zero)
    simpa using h1.add (tendsto_const_nhds (x := c_x))
  have hc_abs : |c_x| ≤ K_p :=
    le_of_tendsto' hq_tend.abs hq_abs
  refine ⟨idx_p, hlt_M, hχp_pos, hχp_lo, hχp_hi, hc_abs, hy_bd, fun l => ?_⟩
  have hl_lim : Tendsto (fun N : ℕ =>
      norm2 (scheduleVecPast A d i₀.val z_x (D_x + (q_seq N : ℝ) • y_x) l))
      atTop (𝓝 (norm2 (e_past l))) := by
    have hlin_N : ∀ N : ℕ, scheduleVecPast A d i₀.val z_x (D_x + (q_seq N : ℝ) • y_x) l =
        e_past l + ((q_seq N : ℝ) - c_x) • y_past l := fun N => by
      have : D_x + (q_seq N : ℝ) • y_x = (1 : ℝ) • e_x + ((q_seq N : ℝ) - c_x) • y_x := by
        rw [hex_decomp]; ext <;> (simp; ring)
      rw [this, scheduleVecPast_linear, one_smul]
    have hnorm2_c : Continuous (norm2 : ℝ × ℝ → ℝ) :=
      Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hsub0 : Tendsto (fun N : ℕ => (q_seq N : ℝ) - c_x) atTop (𝓝 0) := by
      simpa using hq_tend.sub (tendsto_const_nhds (x := c_x))
    have hv_lim : Tendsto (fun N : ℕ => e_past l + ((q_seq N : ℝ) - c_x) • y_past l)
        atTop (𝓝 (e_past l)) := by
      simpa using (tendsto_const_nhds (x := e_past l)).add (hsub0.smul_const (y_past l))
    exact ((hnorm2_c.tendsto _).comp hv_lim).congr fun N => by
      dsimp only [Function.comp_apply]; rw [hlin_N N]
  have hr_lim : Tendsto (fun N : ℕ =>
      K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + ((N + 1 : ℝ))⁻¹)
      atTop (𝓝 (K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    exact this.congr fun N => rfl
  rw [add_zero] at hr_lim
  refine le_of_tendsto_of_tendsto hl_lim hr_lim ?_
  filter_upwards [Filter.eventually_ge_atTop l] with N hN
  exact hq_bd N l (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))

/-! #### Joint `(p, x)` Lipschitz control of `(Γ 0 x, deriv (Γ 0) x, curveCompSeq)` in a chart -/

noncomputable def chartArgLipOf (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) : ℕ → ℝ
  | 0 => 0
  | idx + 1 =>
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    let a := code.1; let q_χ := code.2.1; let m_f := code.2.2.1; let m_Q := code.2.2.2
    let χ₀ : ℝ := (q_χ : ℝ)
    let K_B := binKBOf hB_ana hB_det a
    let K_f := (m_f + 1 : ℝ); let A_hi := scaleHi a; let d_max := schedEntryMax d
    let C_q := binCQuad K_B K_f A_hi d_max χ₀
    let C_w2 := binCw2All (A_hi * d_max) K_f C_q χ₀ (binCutoff K_B K_f A_hi d_max χ₀ R)
    let C_DZ := binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2
    let i_ref := binCutoffShear K_B K_f A_hi d_max χ₀ R C_q
    let η_Q := ((2 : ℝ) ^ m_Q)⁻¹
    let M_pull := pullbackLipConst (A_hi * d_max) i_ref
    let C_dΓ := binCDGammaHead A_hi d_max χ₀ C_DZ i_ref
    chartLipOf d R hB_ana hB_det (idx + 1) + 20 * C_dΓ + 200 * M_pull +
      2 * compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q) +
      2 * compLipConst K_B (10 * M_pull) (100 * M_pull) ((1 / 4 : ℝ) * η_Q)

lemma chart_arg_pos_vel_comp_lip {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {k : ℕ} {A A' : ℝ} {i₀ : Fin d.period}
    {z_lift z_lift' E E' Y Y' : ℝ × ℝ} {χ χ' : ℝ}
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
    (hA : 0 < A) (hA' : 0 < A')
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ')
    (hbr : (B_fam A).det * det2 E Y = 1)
    (hbr' : (B_fam A').det * det2 E' Y' = 1)
    (hidx : chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k)
    (hidx' : chartIdxOf d R hB_ana hB_det (A', i₀, z_lift', E', Y') = k)
    {x x' : ℝ} (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
      iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
    let q₂' : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
      iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
    let d_arg : ℝ := |A' - A| + norm2 (z_lift' - z_lift) +
      norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂) + |x' - x|
    let L_a := chartArgLipOf d R hB_ana hB_det k
    0 ≤ L_a ∧
    norm2 (curveCompSeq (B_fam A) C 0 x) ≤ L_a ∧
    norm2 (C'.Γ 0 x' - C.Γ 0 x) ≤ L_a * d_arg ∧
    norm2 (deriv (C'.Γ 0) x' - deriv (C.Γ 0) x) ≤ L_a * d_arg ∧
    norm2 (curveCompSeq (B_fam A') C' 0 x' - curveCompSeq (B_fam A) C 0 x) ≤ L_a * d_arg := by
  intro q₂ q₂' d_arg L_a
  obtain ⟨hΓ_jet, hD_jet, _⟩ := chart_lipschitz_part2 d hR hB_ana hB_det k A A' i₀
    z_lift z_lift' E E' Y Y' χ χ' C C' hA hA' hreg hreg' hbr hbr' hidx hidx' x' hx'
  obtain ⟨idx, rfl, hbin⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA hreg hbr hidx
  obtain ⟨idx', hidx_eq, hbin'⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA' hreg' hbr' hidx'
  have hidx_same : idx' = idx := Nat.succ.inj hidx_eq.symm
  rw [hidx_same] at hbin'
  clear hidx_eq hidx_same hidx hidx'
  dsimp only [chartBin] at hbin hbin'
  set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  set a := code.1; set q_χ := code.2.1; set m_f := code.2.2.1; set m_Q := code.2.2.2
  set χ₀ : ℝ := (q_χ : ℝ); set K_B := binKBOf hB_ana hB_det a
  set K_f := (m_f + 1 : ℝ); set A_hi := scaleHi a; set d_max := schedEntryMax d
  set C_q := binCQuad K_B K_f A_hi d_max χ₀
  set C_w2 := binCw2All (A_hi * d_max) K_f C_q χ₀ (binCutoff K_B K_f A_hi d_max χ₀ R)
  set C_DZ := binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2
  set i_ref := binCutoffShear K_B K_f A_hi d_max χ₀ R C_q
  set η_Q := ((2 : ℝ) ^ m_Q)⁻¹
  set M_pull := pullbackLipConst (A_hi * d_max) i_ref
  set C_dΓ := binCDGammaHead A_hi d_max χ₀ C_DZ i_ref
  rcases hbin with ⟨hχ₀, hA_mem, hEY, hQ_bor⟩
  rcases hbin' with ⟨_, hA'_mem, hEY', _⟩
  obtain ⟨hKB, hKB_pt, _⟩ := binKBOf_spec hB_ana hB_det a
  have hKf : 1 ≤ K_f := by dsimp [K_f]; linarith [Nat.cast_nonneg (α := ℝ) m_f]
  have hAhi : 1 ≤ A_hi := one_le_scaleHi a
  have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
  have hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max := abs_entry_le_schedEntryMax d
  have hCq : 0 ≤ C_q := binCQuad_nonneg hχ₀ hKB hKf hAhi hd1
  have hCw2 : 0 ≤ C_w2 := binCw2All_nonneg (by positivity) (by linarith) hCq χ₀ _
  have hCDZ : 0 ≤ C_DZ := binCDZ_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  have hη : 0 < η_Q := by dsimp [η_Q]; positivity
  have hB_pt := hKB_pt A hA_mem; have hB'_pt := hKB_pt A' hA'_mem
  set d_jet : ℝ := |A' - A| + norm2 (z_lift' - z_lift) +
    norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂)
  have hd_jet_nn : 0 ≤ d_jet := add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hd_arg_nn : 0 ≤ d_arg := add_nonneg hd_jet_nn (abs_nonneg _)
  have hjet_le_arg : d_jet ≤ d_arg := le_add_of_nonneg_right (abs_nonneg _)
  have hx_le_arg : |x' - x| ≤ d_arg := le_add_of_nonneg_left hd_jet_nn
  have hΔ_jet : |A' - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) +
      (1 / 2 : ℝ) * norm2 (q₂' - q₂) ≤ d_jet := by
    dsimp [d_jet]; rw [C'.vel0, C.vel0]
    have := Real.sqrt_nonneg (normSq2 (q₂' - q₂)); dsimp [norm2]; linarith
  have hΔ0 : |A' - A| + norm2 (z_lift' - z_lift) ≤ d_jet := by
    dsimp [d_jet]
    have := Real.sqrt_nonneg (normSq2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0))
    have := Real.sqrt_nonneg (normSq2 (q₂' - q₂)); dsimp [norm2]; linarith
  obtain ⟨_, _, hZ_1, hZ'_1, hZ_diff⟩ := two_curve_bin_Z_diff hχ₀ hKB hKf hAhi hd1
    hR hCq hCw2 hd_bd hA hA_mem.2 hA' hA'_mem.2 hreg hreg' (hB_det A hA) (hB_det A' hA')
    hbr hbr' hB_pt.2.1 hB'_pt.2.1 C C' rfl rfl
    (fun n => (hEY n).1) (fun n => (hEY n).2)
    (fun n => (hEY' n).1) (fun n => (hEY' n).2) rfl rfl hΔ_jet
  have hiref_cut := (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.1
  have hiref_Z := (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.2
  have hR3 := (binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR hiref_cut).1
  have hχ_lo := regular_exponent_ge_of_decay hKf rfl hreg (fun n => (hEY n).2)
  obtain ⟨_, hvel_tend⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift))
    hA hA_mem.2 (hB_det A hA) hB_pt.2.1 hχ₀ hχ_lo hKB hKf hAhi hd1 hR
    (fun n => hd_bd _) rfl hreg hbr (fun n => (hEY n).1) (fun n => (hEY n).2)
  let D0 := mkRegularOrbitData hA (hB_det A hA) (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
  let D0' := mkRegularOrbitData hA' (hB_det A' hA') (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr'
  have hreal_Q0 : ∀ s ∈ Icc (-R) R, η_Q ≤ normSq2 (matApp (B_fam A) (deriv (D0.Γ 0) s)) := by
    intro s hs
    have hcd : ContDiff ℝ 2 (D0.Γ 0) := (D0.analytic_Γ 0).contDiff
    have hcont_f := (continuous_normSq2_matApp (B_fam A)).comp (hcd.continuous_deriv (by norm_num))
    refine le_on_Icc_of_rat_Ioo (M := R + 1) (by linarith only [hR]) hcont_f (fun q hq => ?_) s
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have htend_Q : Tendsto (fun n : ℕ =>
        normSq2 (matApp (safeBFam B_fam A)
          (velFin (scheduleKickSeq A d i₀.val) z_lift Y i_ref n 0 (q : ℝ))))
        atTop (𝓝 (normSq2 (matApp (B_fam A) (deriv (D0.Γ 0) (q : ℝ))))) := by
      rw [safeBFam_of_pos B_fam hA]
      exact ((continuous_normSq2_matApp (B_fam A)).tendsto _).comp
        ((hvel_tend i_ref hiref_cut 0 (Nat.zero_le _) (q : ℝ) (Ioo_subset_Icc_self hq)).2)
    have hb := hQ_bor 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)) q hq
    rwa [borelLimSeq_eq_of_tendsto htend_Q] at hb
  -- Two-curve velocity diff at `x'` and single-curve `x` to `x'` bounds on `D0`
  have hdvel_jet : norm2 (deriv (C'.Γ 0) x' - deriv (C.Γ 0) x') ≤ 20 * C_dΓ * d_jet := by
    have hg0 := (two_curve_head_gamma_and_vel D0 D0' hAhi hd1 hR hCDZ hd_jet_nn
      (c_seq := fun m => d.entry (i₀.val + m).natAbs) (fun n => hd_bd _)
      hA.le hA_mem.2 hA'.le hA'_mem.2 rfl rfl hΔ0 hR3
      (fun w hw => (hZ_1 i_ref hiref_cut w hw).1)
      (fun w hw => (hZ'_1 i_ref hiref_cut w hw).1)
      (fun w hw => hZ_diff i_ref hiref_Z w hw) (j := 0) (Nat.zero_le _)).2
      (x' : ℂ) (by
        rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        have := abs_le.mpr hx'; linarith only [this])
    have hC0 : C.Γ 0 = D0.Γ 0 := funext (canonicalCurve_unique hA (hB_det A hA)
      (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr C (mkCanonicalCurve hA (hB_det A hA) rfl hreg hbr) 0)
    have hC0' : C'.Γ 0 = D0'.Γ 0 := funext (canonicalCurve_unique hA' (hB_det A' hA')
      (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr' C' (mkCanonicalCurve hA' (hB_det A' hA') rfl hreg' hbr') 0)
    rw [hC0, hC0']
    have hto : toC2 (deriv (D0'.Γ 0) x' - deriv (D0.Γ 0) x') =
        deriv (D0'.Γ_C 0) (x' : ℂ) - deriv (D0.Γ_C 0) (x' : ℂ) := by
      rw [← D0'.toC2_deriv_Γ 0 x', ← D0.toC2_deriv_Γ 0 x']; ext <;> simp [toC2]
    calc norm2 (deriv (D0'.Γ 0) x' - deriv (D0.Γ 0) x')
        ≤ 2 * ‖toC2 (deriv (D0'.Γ 0) x' - deriv (D0.Γ 0) x')‖ := eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * (10 * C_dΓ * d_jet) := by rw [hto]; exact mul_le_mul_of_nonneg_left hg0 (by norm_num)
      _ = 20 * C_dΓ * d_jet := by ring
  -- Single-curve `D0.Γ_C 0` 1st and 2nd derivative bounds on `closedBall 0 (R + 2)`
  have hcau_D0 : ∀ ζ ∈ closedBall (0 : ℂ) (R + 2),
      ‖deriv (D0.Γ_C 0) ζ‖ ≤ 10 * M_pull ∧ ‖deriv (deriv (D0.Γ_C 0)) ζ‖ ≤ 100 * M_pull := by
    have hpull0 : ∀ ξ ∈ ball (0 : ℂ) ((R + 2) + 1), ‖D0.Γ_C 0 ξ - D0.Γ_C 0 0‖ ≤ M_pull := by
      intro ξ hξ
      have hR_pos : 0 < Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := Real.exp_pos _
      have hξ4 : ξ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
        rw [mem_ball, dist_zero_right] at hξ ⊢; linarith only [hξ, hR3, hR_pos]
      have h0_eq : D0.Γ_C (i_ref : ℤ) 0 = toC2 (sineOrbit D0.K_seq D0.z₀ i_ref) :=
        (D0.Γ_C_zero_at_nat i_ref).1
      set u0 := D0.Γ_C (i_ref : ℤ) 0; set uξ := D0.Γ_C (i_ref : ℤ) ξ
      have hu0_im : |u0.1.im| ≤ 1 ∧ |u0.2.im| ≤ 1 := by
        rw [show u0 = _ from h0_eq]; simp [toC2]
      have huξ_bd : ‖uξ - u0‖ ≤ 1 := by rw [show u0 = _ from h0_eq]; exact (hZ_1 i_ref hiref_cut ξ hξ4).1
      have huξ_im : |uξ.1.im| ≤ 1 ∧ |uξ.2.im| ≤ 1 := by
        have h1 : uξ.1.im = (uξ - u0).1.im := by rw [show u0 = _ from h0_eq]; simp [toC2]
        have h2 : uξ.2.im = (uξ - u0).2.im := by rw [show u0 = _ from h0_eq]; simp [toC2]
        rw [h1, h2]
        exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans huξ_bd,
          ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans huξ_bd⟩
      have hp0 := pullbackInvC_Γ_C D0 0 i_ref 0
      have hpξ := pullbackInvC_Γ_C D0 0 i_ref ξ
      rw [Nat.zero_add] at hp0 hpξ
      change pullbackInvC (fun m => A * d.entry (i₀.val + m).natAbs) 0 i_ref u0 = D0.Γ_C 0 0 at hp0
      change pullbackInvC (fun m => A * d.entry (i₀.val + m).natAbs) 0 i_ref uξ = D0.Γ_C 0 ξ at hpξ
      have hpl := (pullbackInvC_strip_lip (c_seq := fun m => d.entry (i₀.val + m).natAbs)
        hd1 hAhi (fun n => hd_bd _) hA.le hA_mem.2 hA.le hA_mem.2 0 i_ref hu0_im huξ_im).2.2
      rw [hpξ, hp0, sub_self, abs_zero, mul_zero, zero_add] at hpl
      have hKm_nn : 0 ≤ A_hi * d_max := mul_nonneg (by linarith only [hAhi]) (by linarith only [hd1])
      exact (hpl.trans (mul_le_mul_of_nonneg_left huξ_bd
        (le_trans zero_le_one (pullbackLipConst_ge_one hKm_nn i_ref)))).trans (by rw [mul_one])
    intro ζ hζ
    have hKm_nn : 0 ≤ A_hi * d_max := mul_nonneg (by linarith only [hAhi]) (by linarith only [hd1])
    have hMp_nn : 0 ≤ M_pull := le_trans zero_le_one (pullbackLipConst_ge_one hKm_nn i_ref)
    have hc := cauchy_deriv_shifted_le (by linarith only [hR] : 0 ≤ R + 2) one_pos hMp_nn
      ((D0.differentiable_Γ_C 0).sub (differentiable_const _)).differentiableOn hpull0 hζ
    have hd1_eq : deriv (D0.Γ_C 0 - fun _ => D0.Γ_C 0 0) = deriv (D0.Γ_C 0) := by
      funext ξ; exact ((D0.differentiable_Γ_C 0 ξ).hasDerivAt.sub_const _).deriv
    rw [hd1_eq] at hc
    exact ⟨hc.1.trans (le_of_eq (by ring)), hc.2.trans (le_of_eq (by ring))⟩
  have hq0_x := single_curve_head_quad_lower D0 hKB hAhi hd1 hR hη
    (c_seq := fun m => d.entry (i₀.val + m).natAbs) (fun n => hd_bd _)
    hA.le hA_mem.2 rfl hR3 (fun w hw => (hZ_1 i_ref hiref_cut w hw).1) hB_pt.2.2.1
    hreal_Q0 (Nat.zero_le i_ref) hx
    (mem_closedBall_self (headRadius_pos hKB (mul_nonneg (by linarith only [hAhi])
      (by linarith only [hd1])) i_ref hη).1.le)
  have hq0_x' := single_curve_head_quad_lower D0 hKB hAhi hd1 hR hη
    (c_seq := fun m => d.entry (i₀.val + m).natAbs) (fun n => hd_bd _)
    hA.le hA_mem.2 rfl hR3 (fun w hw => (hZ_1 i_ref hiref_cut w hw).1) hB_pt.2.2.1
    hreal_Q0 (Nat.zero_le i_ref) hx'
    (mem_closedBall_self (headRadius_pos hKB (mul_nonneg (by linarith only [hAhi])
      (by linarith only [hd1])) i_ref hη).1.le)
  have hreal_D0 := (shearStepComplex_real_and_tay4 hA (hB_det A hA)
    (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr C).1 0
  have hC0_D0 : C.Γ 0 = D0.Γ 0 := funext (canonicalCurve_unique hA (hB_det A hA)
    (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr C (mkCanonicalCurve hA (hB_det A hA) rfl hreg hbr) 0)
  clear hZ_1 hZ'_1 hZ_diff hvel_tend hreal_Q0
  have hx_cb : (x : ℂ) ∈ closedBall (0 : ℂ) (R + 2) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.mpr hx; linarith only [this]
  have hx'_cb : (x' : ℂ) ∈ closedBall (0 : ℂ) (R + 2) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.mpr hx'; linarith only [this]
  have hdΓ_diff : Differentiable ℂ (deriv (D0.Γ_C 0)) :=
    differentiableOn_univ.mp ((D0.differentiable_Γ_C 0).differentiableOn.deriv isOpen_univ)
  have hKm_nn : 0 ≤ A_hi * d_max := mul_nonneg (by linarith only [hAhi]) (by linarith only [hd1])
  have hMp_ge1 := pullbackLipConst_ge_one hKm_nn i_ref
  have hpos_xx' : ‖D0.Γ_C 0 (x' : ℂ) - D0.Γ_C 0 (x : ℂ)‖ ≤ 10 * M_pull * |x' - x| := by
    have hmv := (convex_closedBall (0 : ℂ) (R + 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ζ _ => (D0.differentiable_Γ_C 0 ζ).hasDerivAt.hasDerivWithinAt)
      (fun ζ hζ => (hcau_D0 ζ hζ).1) hx_cb hx'_cb
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmv
  have hvel_xx' : ‖deriv (D0.Γ_C 0) (x' : ℂ) - deriv (D0.Γ_C 0) (x : ℂ)‖ ≤
      100 * M_pull * |x' - x| := by
    have hmv := (convex_closedBall (0 : ℂ) (R + 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ζ _ => (hdΓ_diff ζ).hasDerivAt.hasDerivWithinAt)
      (fun ζ hζ => (hcau_D0 ζ hζ).2) hx_cb hx'_cb
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmv
  have hD_x_bd : norm2 (curveCompSeq (B_fam A) C 0 x) ≤
      2 * compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q) := by
    have hc0 := norm_vecCompC_le (M_v := 10 * M_pull) (η_Q := (1 / 4 : ℝ) * η_Q)
      (by linarith only [hKB]) (by linarith only [hMp_ge1]) (by positivity)
      hq0_x.2.1 hB_pt.2.2.1 hB_pt.2.2.2.1 hq0_x.2.2.1
    calc norm2 (curveCompSeq (B_fam A) C 0 x)
        ≤ 2 * ‖toC2 (curveCompSeq (B_fam A) C 0 x)‖ := eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ _ := by
          rw [← (hreal_D0 x).2.2]
          exact mul_le_mul_of_nonneg_left hc0 (by norm_num)
  have hD_xx' : norm2 (curveCompSeq (B_fam A) C 0 x' - curveCompSeq (B_fam A) C 0 x) ≤
      2 * compLipConst K_B (10 * M_pull) (100 * M_pull) ((1 / 4 : ℝ) * η_Q) * |x' - x| := by
    have hdc := norm_vecCompC_sub_le (B := B_fam A) (B' := B_fam A)
      (M_v := 10 * M_pull) (C_dv := 100 * M_pull) (η_Q := (1 / 4 : ℝ) * η_Q) (Δ := |x' - x|)
      hKB (by linarith only [hMp_ge1]) (by linarith only [hMp_ge1]) (by positivity) (abs_nonneg _)
      hq0_x.2.1 hq0_x'.2.1 hvel_xx' hB_pt.2.2.1 hB_pt.2.2.1 hB_pt.2.2.2.1
      (fun z => by rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg (by linarith only [hKB]) (abs_nonneg _)) (norm_nonneg z))
      (fun z => by rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg (by linarith only [hKB]) (abs_nonneg _)) (norm_nonneg z))
      hq0_x.2.2.1 hq0_x'.2.2.1
    have hto : toC2 (curveCompSeq (B_fam A) C 0 x' - curveCompSeq (B_fam A) C 0 x) =
        compComplex (B_fam A) (D0.Γ_C 0) (x' : ℂ) - compComplex (B_fam A) (D0.Γ_C 0) (x : ℂ) := by
      have hsub : toC2 (curveCompSeq (B_fam A) C 0 x' - curveCompSeq (B_fam A) C 0 x) =
          toC2 (curveCompSeq (B_fam A) C 0 x') - toC2 (curveCompSeq (B_fam A) C 0 x) := by
        ext <;> simp [toC2]
      rw [hsub, ← (hreal_D0 x').2.2, ← (hreal_D0 x).2.2]
    calc norm2 (curveCompSeq (B_fam A) C 0 x' - curveCompSeq (B_fam A) C 0 x)
        ≤ 2 * ‖toC2 (curveCompSeq (B_fam A) C 0 x' - curveCompSeq (B_fam A) C 0 x)‖ :=
          eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * (compLipConst K_B (10 * M_pull) (100 * M_pull) ((1 / 4 : ℝ) * η_Q) * |x' - x|) := by
          rw [hto]; exact mul_le_mul_of_nonneg_left hdc (by norm_num)
      _ = _ := by ring
  -- Nonnegativity of all pieces of `L_a = chartArgLipOf ... (idx + 1)`
  have hLch_nn : 0 ≤ chartLipOf d R hB_ana hB_det (idx + 1) := by
    have hrat961 : Real.exp (-(961 / 1000) * χ₀) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])
    have h1 := binCHeadLip_nonneg (R := R) (i_ref := i_ref) (χ₀ := χ₀) hKB hAhi hd1 hR hCDZ hη
    have h2 := binCShearTail_nonneg hχ₀ hKB hKf hAhi hd1 hR hCq hCw2
    have h3 : 0 ≤ (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ :=
      le_of_lt (inv_pos.mpr (sub_pos.mpr hrat961))
    have h4 : 0 ≤ (i_ref : ℝ) + 1 := by
      have h0 := Nat.cast_nonneg (α := ℝ) i_ref; linarith only [h0]
    dsimp only [chartLipOf]
    exact add_nonneg (mul_nonneg h4 h1) (mul_nonneg h2 h3)
  have hCdΓ_nn := binCDGammaHead_nonneg hAhi hd1 χ₀ hCDZ i_ref
  have hMc_nn := compBoundConst_nonneg (K_B := K_B) (M_v := 10 * M_pull)
    (η_Q := (1 / 4 : ℝ) * η_Q) (by linarith only [hKB]) (by linarith only [hMp_ge1]) (by positivity)
  have hLc_nn := compLipConst_nonneg (K_B := K_B) (M_v := 10 * M_pull) (C_dv := 100 * M_pull)
    (η_Q := (1 / 4 : ℝ) * η_Q) (by linarith only [hKB]) (by linarith only [hMp_ge1])
    (by linarith only [hMp_ge1]) (by positivity)
  have hpos_r_xx' : norm2 (C.Γ 0 x' - C.Γ 0 x) ≤ 20 * M_pull * |x' - x| := by
    rw [hC0_D0]
    have hto : toC2 (D0.Γ 0 x' - D0.Γ 0 x) = D0.Γ_C 0 (x' : ℂ) - D0.Γ_C 0 (x : ℂ) := by
      rw [← D0.toC2_Γ 0 x', ← D0.toC2_Γ 0 x]; ext <;> simp [toC2]
    calc norm2 (D0.Γ 0 x' - D0.Γ 0 x)
        ≤ 2 * ‖toC2 (D0.Γ 0 x' - D0.Γ 0 x)‖ := eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * (10 * M_pull * |x' - x|) := by
          rw [hto]; exact mul_le_mul_of_nonneg_left hpos_xx' (by norm_num)
      _ = _ := by ring
  have hvel_r_xx' : norm2 (deriv (C.Γ 0) x' - deriv (C.Γ 0) x) ≤ 200 * M_pull * |x' - x| := by
    rw [hC0_D0]
    have hto : toC2 (deriv (D0.Γ 0) x' - deriv (D0.Γ 0) x) =
        deriv (D0.Γ_C 0) (x' : ℂ) - deriv (D0.Γ_C 0) (x : ℂ) := by
      rw [← D0.toC2_deriv_Γ 0 x', ← D0.toC2_deriv_Γ 0 x]; ext <;> simp [toC2]
    calc norm2 (deriv (D0.Γ 0) x' - deriv (D0.Γ 0) x)
        ≤ 2 * ‖toC2 (deriv (D0.Γ 0) x' - deriv (D0.Γ 0) x)‖ := eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * (100 * M_pull * |x' - x|) := by
          rw [hto]; exact mul_le_mul_of_nonneg_left hvel_xx' (by norm_num)
      _ = _ := by ring
  set L0 := chartLipOf d R hB_ana hB_det (idx + 1)
  set CB := compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q)
  set CL := compLipConst K_B (10 * M_pull) (100 * M_pull) ((1 / 4 : ℝ) * η_Q)
  have hLa_eq : L_a = L0 + 20 * C_dΓ + 200 * M_pull + 2 * CB + 2 * CL := rfl
  rw [hLa_eq]
  refine ⟨by linarith only [hLch_nn, hCdΓ_nn, hMp_ge1, hMc_nn, hLc_nn],
    hD_x_bd.trans (by linarith only [hLch_nn, hCdΓ_nn, hMp_ge1, hMc_nn, hLc_nn]), ?_, ?_, ?_⟩
  · have hsplit : C'.Γ 0 x' - C.Γ 0 x = (C'.Γ 0 x' - C.Γ 0 x') + (C.Γ 0 x' - C.Γ 0 x) := by abel
    rw [hsplit]
    refine (norm2_add_le _ _).trans ((add_le_add hΓ_jet hpos_r_xx').trans ?_)
    have h1 : L0 * d_jet ≤ L0 * d_arg := mul_le_mul_of_nonneg_left hjet_le_arg hLch_nn
    have h2 : 20 * M_pull * |x' - x| ≤ 200 * M_pull * d_arg := by
      have hm1 := mul_le_mul_of_nonneg_left hx_le_arg (by linarith only [hMp_ge1] : 0 ≤ 20 * M_pull)
      have hm2 : 20 * M_pull * d_arg ≤ 200 * M_pull * d_arg :=
        mul_le_mul_of_nonneg_right (by linarith only [hMp_ge1]) hd_arg_nn
      linarith only [hm1, hm2]
    have h3 : 0 ≤ (20 * C_dΓ + 2 * CB + 2 * CL) * d_arg :=
      mul_nonneg (by linarith only [hCdΓ_nn, hMc_nn, hLc_nn]) hd_arg_nn
    linarith only [h1, h2, h3]
  · have hsplit : deriv (C'.Γ 0) x' - deriv (C.Γ 0) x =
        (deriv (C'.Γ 0) x' - deriv (C.Γ 0) x') + (deriv (C.Γ 0) x' - deriv (C.Γ 0) x) := by abel
    rw [hsplit]
    refine (norm2_add_le _ _).trans ((add_le_add hdvel_jet hvel_r_xx').trans ?_)
    have h1 : 20 * C_dΓ * d_jet ≤ 20 * C_dΓ * d_arg :=
      mul_le_mul_of_nonneg_left hjet_le_arg (by linarith only [hCdΓ_nn])
    have h2 : 200 * M_pull * |x' - x| ≤ 200 * M_pull * d_arg :=
      mul_le_mul_of_nonneg_left hx_le_arg (by linarith only [hMp_ge1])
    have h3 : 0 ≤ (L0 + 2 * CB + 2 * CL) * d_arg :=
      mul_nonneg (by linarith only [hLch_nn, hMc_nn, hLc_nn]) hd_arg_nn
    linarith only [h1, h2, h3]
  · have hsplit : curveCompSeq (B_fam A') C' 0 x' - curveCompSeq (B_fam A) C 0 x =
        (curveCompSeq (B_fam A') C' 0 x' - curveCompSeq (B_fam A) C 0 x') +
        (curveCompSeq (B_fam A) C 0 x' - curveCompSeq (B_fam A) C 0 x) := by abel
    rw [hsplit]
    refine (norm2_add_le _ _).trans ((add_le_add hD_jet hD_xx').trans ?_)
    have h1 : L0 * d_jet ≤ L0 * d_arg := mul_le_mul_of_nonneg_left hjet_le_arg hLch_nn
    have h2 : 2 * CL * |x' - x| ≤ 2 * CL * d_arg :=
      mul_le_mul_of_nonneg_left hx_le_arg (by linarith only [hLc_nn])
    have h3 : 0 ≤ (20 * C_dΓ + 200 * M_pull + 2 * CB) * d_arg :=
      mul_nonneg (by linarith only [hCdΓ_nn, hMp_ge1, hMc_nn]) hd_arg_nn
    linarith only [h1, h2, h3]

attribute [irreducible] chartArgLipOf binKBOf

end SmallParameterStandardMap.Rigidity.R23
