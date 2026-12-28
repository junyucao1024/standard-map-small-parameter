module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2b1a_PeakBijection

@[expose] public section

/-! # `R18` Step 6e2b2a1: Valley Side Rises & Almost-Sure Finiteness (`R12` L15–18, L84) -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Side Rises & Valley Peaks -/

/-- Distance `d ≥ 1` to the first strictly lower rank on side `dir ∈ {-1, 1}` (`0` if none). -/
noncomputable def firstLowerDist (H r : ℤ → ℝ) (dir : ℤ) : ℕ :=
  by classical
    exact if h : ∃ n : ℕ, lexLt H r (dir * ((n + 1 : ℕ) : ℤ)) 0 then Nat.find h + 1 else 0

lemma measurable_firstLowerDist {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (dir : ℤ) :
    Measurable fun x : LiftState Torus => firstLowerDist (SL.H x) x.2.2 dir := by
  classical
  refine measurable_to_countable' fun m => ?_
  cases m with
  | zero =>
    have hpre : (fun x : LiftState Torus => firstLowerDist (SL.H x) x.2.2 dir) ⁻¹' {0} =
        (⋃ n : ℕ, { x : LiftState Torus | lexLt (SL.H x) x.2.2 (dir * ((n + 1 : ℕ) : ℤ)) 0 })ᶜ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        firstLowerDist]
      by_cases h : ∃ n : ℕ, lexLt (SL.H x) x.2.2 (dir * ((n + 1 : ℕ) : ℤ)) 0
      · rw [dite_eq_left_of_eq_true (eq_true h)]; exact ⟨fun h0 => by omega, fun hno => (hno h).elim⟩
      · rw [dite_eq_right_of_eq_false (eq_false h)]; exact ⟨fun _ => h, fun _ => rfl⟩
    rw [hpre]; exact (MeasurableSet.iUnion fun n => measurableSet_lexLt SL _ 0).compl
  | succ k =>
    have hpre : (fun x : LiftState Torus => firstLowerDist (SL.H x) x.2.2 dir) ⁻¹' {k + 1} =
        { x | lexLt (SL.H x) x.2.2 (dir * ((k + 1 : ℕ) : ℤ)) 0 } ∩
        ⋂ s ∈ Finset.range k, { x | lexLt (SL.H x) x.2.2 (dir * ((s + 1 : ℕ) : ℤ)) 0 }ᶜ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
        mem_compl_iff, mem_ofPred_eq, firstLowerDist]
      constructor
      · intro h
        by_cases hex : ∃ n : ℕ, lexLt (SL.H x) x.2.2 (dir * ((n + 1 : ℕ) : ℤ)) 0
        · rw [dite_eq_left_of_eq_true (eq_true hex)] at h
          have hfk : Nat.find hex = k := by omega
          exact ⟨hfk ▸ Nat.find_spec hex, fun s hs => Nat.find_min hex (hfk.symm ▸ hs)⟩
        · rw [dite_eq_right_of_eq_false (eq_false hex)] at h; omega
      · rintro ⟨hk, hmin⟩
        have hex : ∃ n : ℕ, lexLt (SL.H x) x.2.2 (dir * ((n + 1 : ℕ) : ℤ)) 0 := ⟨k, hk⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact congrArg (· + 1) (le_antisymm (Nat.find_min' hex hk)
          (not_lt.mp fun hlt => hmin _ hlt (Nat.find_spec hex)))
    rw [hpre]
    exact (measurableSet_lexLt SL _ 0).inter
      (Finset.measurableSet_biInter _ fun s _ => (measurableSet_lexLt SL _ 0).compl)

lemma firstLowerDist_spec {H r : ℤ → ℝ} {dir : ℤ} {d : ℕ}
    (hd : firstLowerDist H r dir = d) (hd1 : 1 ≤ d) :
    lexLt H r (dir * (d : ℤ)) 0 ∧
    ∀ s : ℕ, 1 ≤ s → s < d → ¬ lexLt H r (dir * (s : ℤ)) 0 := by
  classical
  unfold firstLowerDist at hd
  by_cases hex : ∃ n : ℕ, lexLt H r (dir * ((n + 1 : ℕ) : ℤ)) 0
  · rw [dite_eq_left_of_eq_true (eq_true hex)] at hd
    have hfk : Nat.find hex = d - 1 := by omega
    refine ⟨?_, fun s hs1 hslt => ?_⟩
    · have h := Nat.find_spec hex
      rwa [hfk, show (d - 1 + 1 : ℕ) = d by omega] at h
    · have h := Nat.find_min hex (by omega : s - 1 < Nat.find hex)
      rwa [show (s - 1 + 1 : ℕ) = s by omega] at h
  · rw [dite_eq_right_of_eq_false (eq_false hex)] at hd; omega

/-- One-sided rise above `H 0 = 0` in `ℝ≥0∞`: `⊤` if no lower rank, `0` if empty, else `sup` of
`ENNReal.ofReal (H (dir * s))` for `1 ≤ s < firstLowerDist`. -/
noncomputable def sideRise (H r : ℤ → ℝ) (dir : ℤ) : ℝ≥0∞ :=
  let d := firstLowerDist H r dir
  if d = 0 then ⊤
  else ⨆ s ∈ Finset.Ioo 0 d, ENNReal.ofReal (H (dir * (s : ℤ)))

lemma measurable_sideRise {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (dir : ℤ) :
    Measurable fun x : LiftState Torus => sideRise (SL.H x) x.2.2 dir :=
  measurable_of_nat_partition (measurable_firstLowerDist SL dir)
    (fun d (x : LiftState Torus) => if d = 0 then ⊤
      else ⨆ s ∈ Finset.Ioo 0 d, ENNReal.ofReal (SL.H x (dir * (s : ℤ))))
    (fun d => by
      by_cases h0 : d = 0
      · simp only [h0, ↓reduceIte]; exact measurable_const
      · simp only [h0, ↓reduceIte]
        exact Measurable.iSup fun s => Measurable.iSup fun _ =>
          ENNReal.measurable_ofReal.comp (SL.measurable_H _))

/-- Peak date `dir * s` (`1 ≤ s < firstLowerDist`) of side `dir` when `2 ≤ firstLowerDist` (`0` else). -/
noncomputable def sidePeakDate (H r : ℤ → ℝ) (dir : ℤ) : ℤ :=
  let d := firstLowerDist H r dir
  if 2 ≤ d then
    dir * ((1 + lexMaxIdx (fun t => H (dir * t)) (fun t => r (dir * t)) 1 (d - 2) : ℕ) : ℤ)
  else 0

lemma measurable_sidePeakDate {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (dir : ℤ) :
    Measurable fun x : LiftState Torus => sidePeakDate (SL.H x) x.2.2 dir := by
  have hm_lex : ∀ n : ℕ, Measurable fun x : LiftState Torus =>
      lexMaxIdx (fun t => SL.H x (dir * t)) (fun t => x.2.2 (dir * t)) 1 n := fun n => by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hcond : MeasurableSet { x : LiftState Torus |
          lexLt (fun t => SL.H x (dir * t)) (fun t => x.2.2 (dir * t))
            (1 + (lexMaxIdx (fun t => SL.H x (dir * t)) (fun t => x.2.2 (dir * t)) 1 n : ℤ))
            (1 + ((n + 1 : ℕ) : ℤ)) } := by
        have heq : { x : LiftState Torus |
            lexLt (fun t => SL.H x (dir * t)) (fun t => x.2.2 (dir * t))
              (1 + (lexMaxIdx (fun t => SL.H x (dir * t)) (fun t => x.2.2 (dir * t)) 1 n : ℤ))
              (1 + ((n + 1 : ℕ) : ℤ)) } =
            ⋃ m : ℕ, { x | lexMaxIdx (fun t => SL.H x (dir * t)) (fun t => x.2.2 (dir * t)) 1 n = m } ∩
              { x | lexLt (SL.H x) x.2.2 (dir * (1 + (m : ℤ))) (dir * (1 + ((n + 1 : ℕ) : ℤ))) } := by
          ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, lexLt]
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
        rw [heq]; exact MeasurableSet.iUnion fun m =>
          (ih (measurableSet_singleton m)).inter (measurableSet_lexLt SL _ _)
      exact Measurable.ite hcond measurable_const ih
  exact measurable_of_nat_partition (measurable_firstLowerDist SL dir)
    (fun d (x : LiftState Torus) => if 2 ≤ d then
      dir * ((1 + lexMaxIdx (fun t => SL.H x (dir * t)) (fun t => x.2.2 (dir * t)) 1 (d - 2) : ℕ) : ℤ)
      else 0)
    (fun d => by
      by_cases h2 : 2 ≤ d
      · simp only [h2, ↓reduceIte]
        exact measurable_const.mul (Measurable.comp (measurable_of_countable _)
          (measurable_const.add (hm_lex (d - 2))))
      · simp only [h2, ↓reduceIte]; exact measurable_const)

lemma sidePeakDate_spec {H r : ℤ → ℝ} {dir : ℤ} (hdir : dir = -1 ∨ dir = 1)
    (hr : Function.Injective r) (hH0 : H 0 = 0)
    (hd : 2 ≤ firstLowerDist H r dir) :
    let d := firstLowerDist H r dir
    let pk := sidePeakDate H r dir
    (∃ s : ℕ, 1 ≤ s ∧ s < d ∧ pk = dir * (s : ℤ)) ∧
    ENNReal.ofReal (H pk) = sideRise H r dir ∧
    0 ≤ H pk ∧
    ∀ s : ℕ, 1 ≤ s → s < d → dir * (s : ℤ) ≠ pk → lexLt H r (dir * (s : ℤ)) pk := by
  set d := firstLowerDist H r dir
  have hr_dir : Function.Injective (fun t : ℤ => r (dir * t)) := fun t₁ t₂ h => by
    have h1 := hr h; rcases hdir with rfl | rfl <;> omega
  set k := lexMaxIdx (fun t => H (dir * t)) (fun t => r (dir * t)) 1 (d - 2)
  have hk_le : k ≤ d - 2 := lexMaxIdx_le _ _ 1 (d - 2)
  have hpk_eq : sidePeakDate H r dir = dir * ((1 + k : ℕ) : ℤ) := by
    unfold sidePeakDate; exact ite_eq_left_of_eq_true _ _ (eq_true hd)
  have hfirst := firstLowerDist_spec (rfl : firstLowerDist H r dir = d) (by omega)
  have hH_nn : 0 ≤ H (sidePeakDate H r dir) := by
    have hnot := hfirst.2 (1 + k) (by omega) (by omega)
    have hne : dir * ((1 + k : ℕ) : ℤ) ≠ 0 := by rcases hdir with rfl | rfl <;> omega
    rcases (lexLt_trichotomous hr hne).resolve_left hnot with h | ⟨h, _⟩ <;> [rw [hpk_eq]; rw [hpk_eq]] <;> linarith
  refine ⟨⟨1 + k, by omega, by omega, hpk_eq⟩, ?_, hH_nn, fun s hs1 hsd hne => ?_⟩
  · unfold sideRise; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : d ≠ 0))]
    apply le_antisymm
    · exact le_iSup₂_of_le (1 + k) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (by rw [hpk_eq])
    · refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
      rw [Finset.mem_Ioo] at hs
      have hge := lexMaxIdx_H_ge (H := fun t => H (dir * t)) hr_dir 1 (d - 2) (s - 1) (by omega)
      change H (dir * ((1 : ℤ) + ((s - 1 : ℕ) : ℤ))) ≤ H (dir * ((1 : ℤ) + (k : ℤ))) at hge
      rw [hpk_eq]
      simpa only [show (1 : ℤ) + ((s - 1 : ℕ) : ℤ) = (s : ℤ) by omega,
        show (1 : ℤ) + (k : ℤ) = ((1 + k : ℕ) : ℤ) by omega] using hge
  · have hs_ne : s - 1 ≠ k := by
      intro h; apply hne; rw [hpk_eq, show (1 + k : ℕ) = s by omega]
    have hlt := lexMaxIdx_spec (H := fun t => H (dir * t)) hr_dir 1 (d - 2) (s - 1) (by omega) hs_ne
    rw [hpk_eq]; dsimp only [lexLt] at hlt ⊢
    rwa [show (1 : ℤ) + ((s - 1 : ℕ) : ℤ) = (s : ℤ) by omega,
      show (1 : ℤ) + (k : ℤ) = ((1 + k : ℕ) : ℤ) by omega] at hlt

/-- Smaller valley rise `b_0 = min (sideRise (-1)) (sideRise 1) : ℝ≥0∞`. -/
noncomputable def valleySmallerRise (H r : ℤ → ℝ) : ℝ≥0∞ :=
  min (sideRise H r (-1)) (sideRise H r 1)

/-- Larger valley rise `B_0 = max (sideRise (-1)) (sideRise 1) : ℝ≥0∞`. -/
noncomputable def valleyLargerRise (H r : ℤ → ℝ) : ℝ≥0∞ :=
  max (sideRise H r (-1)) (sideRise H r 1)

lemma measurable_valleySmallerRise {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun x : LiftState Torus => valleySmallerRise (SL.H x) x.2.2 :=
  (measurable_sideRise SL (-1)).min (measurable_sideRise SL 1)

/-- Direction `∈ {-1, 1}` of the smaller-rise side (breaking finite ties by rank of side peaks). -/
noncomputable def valleyQDir (H r : ℤ → ℝ) : ℤ :=
  by classical
    exact if sideRise H r (-1) < sideRise H r 1 then -1
      else if sideRise H r 1 < sideRise H r (-1) then 1
      else if lexLt H r (sidePeakDate H r (-1)) (sidePeakDate H r 1) then -1 else 1

/-- Date `Q = sidePeakDate H r (valleyQDir H r)` of the smaller-rise side peak. -/
noncomputable def valleyQDate (H r : ℤ → ℝ) : ℤ :=
  sidePeakDate H r (valleyQDir H r)

lemma measurable_valleyQDir {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun x : LiftState Torus => valleyQDir (SL.H x) x.2.2 := by
  have hm_lt1 : MeasurableSet { x : LiftState Torus | sideRise (SL.H x) x.2.2 (-1) < sideRise (SL.H x) x.2.2 1 } :=
    measurableSet_lt (measurable_sideRise SL (-1)) (measurable_sideRise SL 1)
  have hm_lt2 : MeasurableSet { x : LiftState Torus | sideRise (SL.H x) x.2.2 1 < sideRise (SL.H x) x.2.2 (-1) } :=
    measurableSet_lt (measurable_sideRise SL 1) (measurable_sideRise SL (-1))
  have hm_tie : MeasurableSet { x : LiftState Torus |
      lexLt (SL.H x) x.2.2 (sidePeakDate (SL.H x) x.2.2 (-1)) (sidePeakDate (SL.H x) x.2.2 1) } := by
    have heq : { x : LiftState Torus |
        lexLt (SL.H x) x.2.2 (sidePeakDate (SL.H x) x.2.2 (-1)) (sidePeakDate (SL.H x) x.2.2 1) } =
        ⋃ a : ℤ, ⋃ b : ℤ, ({ x | sidePeakDate (SL.H x) x.2.2 (-1) = a } ∩
          { x | sidePeakDate (SL.H x) x.2.2 1 = b }) ∩ { x | lexLt (SL.H x) x.2.2 a b } := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ha ▸ hb ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      ((measurable_sidePeakDate SL (-1) (measurableSet_singleton a)).inter
        (measurable_sidePeakDate SL 1 (measurableSet_singleton b))).inter (measurableSet_lexLt SL a b)
  exact Measurable.ite hm_lt1 measurable_const
    (Measurable.ite hm_lt2 measurable_const (Measurable.ite hm_tie measurable_const measurable_const))

lemma measurable_valleyQDate {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun x : LiftState Torus => valleyQDate (SL.H x) x.2.2 := by
  have heq : (fun x : LiftState Torus => valleyQDate (SL.H x) x.2.2) =
      fun x => if valleyQDir (SL.H x) x.2.2 = -1 then sidePeakDate (SL.H x) x.2.2 (-1)
        else sidePeakDate (SL.H x) x.2.2 1 := funext fun x => by
    unfold valleyQDate valleyQDir; split_ifs <;> first | rfl | contradiction
  rw [heq]
  exact Measurable.ite (measurable_valleyQDir SL (measurableSet_singleton (-1)))
    (measurable_sidePeakDate SL (-1)) (measurable_sidePeakDate SL 1)

/-! ## 2. Almost-Sure Finiteness of Left Side Rise (`R12` L84) -/

private lemma tendsto_finset_max_div_zero {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |a j|)) /
      ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (by linarith)
  let M : ℝ := (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun j => |a j|)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max K N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    ((abs_nonneg (a 0)).trans (Finset.le_sup' (f := fun j => |a j|) (Finset.mem_range.mpr (Nat.succ_pos N))))
    (by positivity))]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
  have hsup_le : (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |a j|) ≤
      max M ((ε / 2) * ((N + 1 : ℕ) : ℝ)) := by
    refine Finset.sup'_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjK : j ≤ K
    · exact (Finset.le_sup' (f := fun j => |a j|) (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
    · have h1 := hK j (by omega)
      have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
      rw [Real.dist_eq, sub_zero, abs_div, hj_abs] at h1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 := (div_lt_iff₀ hj_pos).mp h1
      have h3 : (j : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hj.le
      exact (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by linarith))).trans (le_max_right _ _)
  have hM_lt : M < (ε / 2) * ((N + 1 : ℕ) : ℝ) := by
    have hN' : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right K N₀).trans hN
    have h1 := (div_lt_iff₀ hε).mp (hN₀.trans_le hN')
    have h2 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  exact lt_of_le_of_lt hsup_le (by rw [max_eq_right hM_lt.le]; nlinarith)

private lemma sum_visit_jump_le {A : ℕ → Prop} [DecidablePred A] {f : ℕ → ℝ}
    {g : ℕ → ℝ} (hg_le1 : ∀ j, g j ≤ 1)
    (hg_zero : ∀ j, ¬ A j → g j = 0)
    (hg_step : ∀ j k, j < k → A j → A k → (∀ i, j < i → i < k → ¬ A i) → g j ≤ f k - f j) :
    ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), g j) ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |f j|) +
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |f j|) + 1 := fun N => by
  let S : Finset ℕ := (Finset.range (N + 1)).filter A
  have hsum_eq : ∑ j ∈ Finset.range (N + 1), g j = ∑ j ∈ S, g j := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ => by split_ifs with h <;> [rfl; exact hg_zero j h]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · have haux : ∀ (T : Finset ℕ) (hT : T.Nonempty), (∀ j ∈ T, A j) →
        (∀ j ∈ T, ∀ k ∈ T, j < k → (∀ i, j < i → i < k → ¬ A i) → g j ≤ f k - f j) →
        (∀ j ∈ T, ∀ i, j < i → i < T.max' hT → A i → i ∈ T) →
        ∑ j ∈ T, g j ≤ f (T.max' hT) - f (T.min' hT) + 1 := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hT hTA hTstep hTconv
        by_cases hcard : T.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
          simp only [Finset.sum_singleton, Finset.max'_singleton, Finset.min'_singleton, sub_self, zero_add]
          exact hg_le1 x
        · let m := T.min' hT
          have hm_mem : m ∈ T := Finset.min'_mem T hT
          let T' := T.erase m
          have hT'_ne : T'.Nonempty := by
            by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; dsimp only [T'] at hem
            have := Finset.card_erase_of_mem hm_mem; rw [hem, Finset.card_empty] at this
            have := hT.card_pos; exact hcard (by omega)
          let m' := T'.min' hT'_ne
          have hm'_mem : m' ∈ T' := Finset.min'_mem T' hT'_ne
          have hm_lt : m < m' := lt_of_le_of_ne (Finset.min'_le T m' (Finset.mem_of_mem_erase hm'_mem))
            (Ne.symm (Finset.ne_of_mem_erase hm'_mem))
          have hmax_eq : T'.max' hT'_ne = T.max' hT := le_antisymm
            (Finset.le_max' T _ (Finset.mem_of_mem_erase (Finset.max'_mem T' hT'_ne)))
            (Finset.le_max' T' _ (Finset.mem_erase.mpr ⟨fun heq => by
              have hle := Finset.le_max' T m' (Finset.mem_of_mem_erase hm'_mem); omega, Finset.max'_mem T hT⟩))
          have hno_mid : ∀ i, m < i → i < m' → ¬ A i := fun i h1 h2 hAi =>
            not_lt_of_ge (Finset.min'_le T' i (Finset.mem_erase.mpr ⟨by omega,
              hTconv m hm_mem i h1 (lt_of_lt_of_le h2 (Finset.le_max' T m' (Finset.mem_of_mem_erase hm'_mem))) hAi⟩)) h2
          have hgm := hTstep m hm_mem m' (Finset.mem_of_mem_erase hm'_mem) hm_lt hno_mid
          have hih := ih T' (Finset.erase_ssubset hm_mem) hT'_ne (fun j hj => hTA j (Finset.mem_of_mem_erase hj))
            (fun j hj k hk => hTstep j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk))
            (fun j hj i hji him hAi => Finset.mem_erase.mpr ⟨by
              have := Finset.min'_le T j (Finset.mem_of_mem_erase hj); omega,
              hTconv j (Finset.mem_of_mem_erase hj) i hji (hmax_eq ▸ him) hAi⟩)
          rw [← Finset.add_sum_erase T g hm_mem, hmax_eq] at *; linarith
    have hmain := haux S hS (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun j hj k hk hlt hno => hg_step j k hlt (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2 hno)
      (fun j _ i _ him hAi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_trans him (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1)), hAi⟩)
    have h1 : f (S.max' hS) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |f j|) :=
      (le_abs_self _).trans (Finset.le_sup' (f := fun j => |f j|) (Finset.mem_filter.mp (Finset.max'_mem S hS)).1)
    have h2 : -f (S.min' hS) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |f j|) :=
      (neg_le_abs _).trans (Finset.le_sup' (f := fun j => |f j|) (Finset.mem_filter.mp (Finset.min'_mem S hS)).1)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    linarith [(abs_nonneg (f 0)).trans (Finset.le_sup' (f := fun j => |f j|) (Finset.mem_range.mpr (Nat.succ_pos N)))]

/-- `R12` L84: `SL.ν`-a.s., `firstLowerDist (SL.H x) x.2.2 (-1) ≥ 1`, hence `sideRise (-1) ≠ ⊤`
and `valleySmallerRise ≠ ⊤`. -/
theorem ae_firstLowerDist_left_pos {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    (∀ᵐ x ∂SL.ν, 1 ≤ firstLowerDist (SL.H x) x.2.2 (-1)) ∧
    (∀ᵐ x ∂SL.ν, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤) := by
  have := SL.isProb
  let A : Set (LiftState Torus) := { x | firstLowerDist (SL.H x) x.2.2 (-1) = 0 }
  have hA_meas : MeasurableSet A := measurable_firstLowerDist SL (-1) (measurableSet_singleton 0)
  have hA_iff : ∀ x, Function.Injective x.2.2 →
      (x ∈ A ↔ ∀ n : ℕ, 1 ≤ n → lexLt (SL.H x) x.2.2 0 (-(n : ℤ))) := fun x hr => by
    simp only [A, mem_ofPred_eq, firstLowerDist]
    by_cases hex : ∃ n : ℕ, lexLt (SL.H x) x.2.2 (-1 * ((n + 1 : ℕ) : ℤ)) 0
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      constructor
      · intro h0; omega
      · intro hall; obtain ⟨n, hn⟩ := hex
        have h1 := hall (n + 1) (by omega); simp only [neg_one_mul] at hn
        exact (lexLt_irrefl _ _ 0 (lexLt_trans h1 hn)).elim
    · rw [dite_eq_right_of_eq_false (eq_false hex)]
      refine ⟨fun _ n hn => ?_, fun _ => rfl⟩
      have hnot : ¬ lexLt (SL.H x) x.2.2 (-(n : ℤ)) 0 := fun hlt => hex ⟨n - 1, by
        rwa [neg_one_mul, show (n - 1 + 1 : ℕ) = n by omega]⟩
      exact (lexLt_trichotomous hr (by omega : -(n : ℤ) ≠ 0)).resolve_left hnot
  -- No last backward visit to `A`
  let B : Set (LiftState Torus) := A ∩ ⋂ m : ℕ, liftShiftZ (-((m + 1 : ℕ) : ℤ)) ⁻¹' Aᶜ
  have hB_meas : MeasurableSet B := hA_meas.inter (MeasurableSet.iInter fun m =>
    hA_meas.compl.preimage (measurable_liftShiftZ _))
  have hB_zero : SL.ν B = 0 := by
    have hdisj : Pairwise fun m₁ m₂ : ℕ => Disjoint (liftShiftZ (m₁ : ℤ) ⁻¹' B) (liftShiftZ (m₂ : ℤ) ⁻¹' B) := by
      intro m₁ m₂ hne; rw [disjoint_left]; intro x h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2m := mem_iInter.mp h2.2 (m₂ - m₁ - 1)
        simp only [mem_preimage, mem_compl_iff, liftShiftZ_add] at h2m
        rw [show -((m₂ - m₁ - 1 + 1 : ℕ) : ℤ) + (m₂ : ℤ) = (m₁ : ℤ) by omega] at h2m
        exact h2m h1.1
      · have h1m := mem_iInter.mp h1.2 (m₁ - m₂ - 1)
        simp only [mem_preimage, mem_compl_iff, liftShiftZ_add] at h1m
        rw [show -((m₁ - m₂ - 1 + 1 : ℕ) : ℤ) + (m₁ : ℤ) = (m₂ : ℤ) by omega] at h1m
        exact h1m h2.1
    by_contra hpos
    have hsum := measure_iUnion (μ := SL.ν) hdisj fun m => hB_meas.preimage (measurable_liftShiftZ _)
    have heq_m : ∀ m : ℕ, SL.ν (liftShiftZ (m : ℤ) ⁻¹' B) = SL.ν B := fun m =>
      (liftShiftZ_mp SL (m : ℤ)).measure_preimage hB_meas.nullMeasurableSet
    simp_rw [heq_m] at hsum
    have htop : (∑' _ : ℕ, SL.ν B) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hpos
    rw [htop] at hsum
    exact (ne_top_of_le_ne_top (measure_ne_top SL.ν univ) (hsum.symm ▸ measure_mono (subset_univ _))) rfl
  have hae_no_last : ∀ᵐ x ∂SL.ν, ∀ m : ℕ, liftShiftZ (-(m : ℤ)) x ∈ A →
      ∃ k : ℕ, liftShiftZ (-((m + k + 1 : ℕ) : ℤ)) x ∈ A := by
    have hnull : SL.ν (⋃ m : ℕ, liftShiftZ (-(m : ℤ)) ⁻¹' B) = 0 :=
      measure_iUnion_null fun m => by
        rw [(liftShiftZ_mp SL (-(m : ℤ))).measure_preimage hB_meas.nullMeasurableSet]; exact hB_zero
    rw [ae_iff]; refine measure_mono_null (fun x hx => ?_) hnull
    simp only [mem_ofPred_eq, not_forall, not_exists] at hx
    obtain ⟨m, hmA, hno⟩ := hx
    refine mem_iUnion.mpr ⟨m, hmA, mem_iInter.mpr fun k => ?_⟩
    simp only [mem_preimage, mem_compl_iff, liftShiftZ_add]
    rw [show -((k + 1 : ℕ) : ℤ) + -(m : ℤ) = -((m + k + 1 : ℕ) : ℤ) by omega]
    exact hno k
  -- Next backward visit distance `nextVis x ≥ 1`
  let nextVis (x : LiftState Torus) : ℕ :=
    by classical
      exact if h : ∃ k : ℕ, liftShiftZ (-((k + 1 : ℕ) : ℤ)) x ∈ A then Nat.find h + 1 else 0
  have hm_nextVis : Measurable nextVis := by
    refine measurable_to_countable' fun m => ?_
    cases m with
    | zero =>
      rw [show nextVis ⁻¹' {0} = (⋃ k : ℕ, liftShiftZ (-((k + 1 : ℕ) : ℤ)) ⁻¹' A)ᶜ by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, nextVis]
        by_cases h : ∃ k : ℕ, liftShiftZ (-((k + 1 : ℕ) : ℤ)) x ∈ A
        · rw [dite_eq_left_of_eq_true (eq_true h)]; exact ⟨fun h0 => by omega, fun hno => (hno h).elim⟩
        · rw [dite_eq_right_of_eq_false (eq_false h)]; exact ⟨fun _ => h, fun _ => rfl⟩]
      exact (MeasurableSet.iUnion fun k => hA_meas.preimage (measurable_liftShiftZ _)).compl
    | succ k =>
      rw [show nextVis ⁻¹' {k + 1} = (liftShiftZ (-((k + 1 : ℕ) : ℤ)) ⁻¹' A) ∩
          ⋂ s ∈ Finset.range k, (liftShiftZ (-((s + 1 : ℕ) : ℤ)) ⁻¹' A)ᶜ by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
          mem_compl_iff, nextVis]
        constructor
        · intro h; by_cases hex : ∃ n : ℕ, liftShiftZ (-((n + 1 : ℕ) : ℤ)) x ∈ A
          · rw [dite_eq_left_of_eq_true (eq_true hex)] at h
            have hfk : Nat.find hex = k := by omega
            exact ⟨hfk ▸ Nat.find_spec hex, fun s hs => Nat.find_min hex (hfk.symm ▸ hs)⟩
          · rw [dite_eq_right_of_eq_false (eq_false hex)] at h; omega
        · rintro ⟨hk, hmin⟩
          have hex : ∃ n : ℕ, liftShiftZ (-((n + 1 : ℕ) : ℤ)) x ∈ A := ⟨k, hk⟩
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          exact congrArg (· + 1) (le_antisymm (Nat.find_min' hex hk)
            (not_lt.mp fun hlt => hmin _ hlt (Nat.find_spec hex)))]
      exact (hA_meas.preimage (measurable_liftShiftZ _)).inter
        (Finset.measurableSet_biInter _ fun s _ => (hA_meas.preimage (measurable_liftShiftZ _)).compl)
  -- Step 1: On `A`, `SL.eta x = 0` and height jump to next backward visit is `0` a.s.
  let g (x : LiftState Torus) : ℝ :=
    if x ∈ A ∧ 1 ≤ nextVis x then max 0 (min 1 (SL.H x (-(nextVis x : ℤ)))) else 0
  have hm_g : Measurable g :=
    Measurable.ite (hA_meas.inter (measurableSet_le measurable_const hm_nextVis))
      (measurable_const.max (measurable_const.min
        (measurable_of_nat_partition hm_nextVis (fun d x => SL.H x (-(d : ℤ)))
          fun d => SL.measurable_H _))) measurable_const
  have hg_bounds : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => by
    dsimp only [g]; split_ifs
    · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hg_int : Integrable g SL.ν := (integrable_const (1 : ℝ)).mono' hm_g.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg_bounds x).1]; exact (hg_bounds x).2)
  have havg_zero : ∀ (φ : LiftState Torus → ℝ), Measurable φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      (∀ᵐ x ∂SL.ν, Tendsto (fun N : ℕ =>
        (∑ j ∈ Finset.range (N + 1), φ (liftShiftZ (-(j : ℤ)) x)) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0)) →
      ∫ x, φ x ∂SL.ν = 0 := fun φ hφm hφb hae_t => by
    have hφ_int : Integrable φ SL.ν := (integrable_const (1 : ℝ)).mono' hφm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφb x).1]; exact (hφb x).2)
    have hconst : ∀ N : ℕ, ∫ x, (∑ j ∈ Finset.range (N + 1), φ (liftShiftZ (-(j : ℤ)) x)) / ((N + 1 : ℕ) : ℝ) ∂SL.ν =
        ∫ x, φ x ∂SL.ν := fun N => by
      rw [integral_div, integral_finsetSum (f := fun (j : ℕ) x => φ (liftShiftZ (-(j : ℤ)) x)) _
        fun j _ => (liftShiftZ_mp SL _).integrable_comp_of_integrable hφ_int]
      have hterm : ∀ j : ℕ, ∫ x, φ (liftShiftZ (-(j : ℤ)) x) ∂SL.ν = ∫ x, φ x ∂SL.ν := fun j =>
        integral_comp_measurePreserving (liftShiftZ_mp SL _) hφm.aestronglyMeasurable
      have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN]
    have hdct : Tendsto (fun N : ℕ => ∫ x, (∑ j ∈ Finset.range (N + 1), φ (liftShiftZ (-(j : ℤ)) x)) /
        ((N + 1 : ℕ) : ℝ) ∂SL.ν) atTop (𝓝 (∫ _x, (0 : ℝ) ∂SL.ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun N => ((Finset.measurable_sum _ fun j _ => hφm.comp (measurable_liftShiftZ _)).div_const _).aestronglyMeasurable)
        (integrable_const 1)
        (fun N => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => (hφb _).1) (by positivity))]
          refine (div_le_one (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).mpr ?_
          calc ∑ j ∈ Finset.range (N + 1), φ (liftShiftZ (-(j : ℤ)) x)
              ≤ ∑ _j ∈ Finset.range (N + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => (hφb _).2
            _ = ((N + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one])
        hae_t
    simp only [hconst, integral_zero] at hdct
    exact tendsto_nhds_unique tendsto_const_nhds hdct
  have hnv_eq : ∀ (x : LiftState Torus) (j k : ℕ), j < k → liftShiftZ (-(k : ℤ)) x ∈ A →
      (∀ i, j < i → i < k → liftShiftZ (-(i : ℤ)) x ∉ A) →
      nextVis (liftShiftZ (-(j : ℤ)) x) = k - j := fun x j k hlt hAk hno => by
    have hex : ∃ m : ℕ, liftShiftZ (-((m + 1 : ℕ) : ℤ)) (liftShiftZ (-(j : ℤ)) x) ∈ A :=
      ⟨k - j - 1, by rwa [liftShiftZ_add, show -((k - j - 1 + 1 : ℕ) : ℤ) + -(j : ℤ) = -(k : ℤ) by omega]⟩
    dsimp only [nextVis]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hfk : Nat.find hex = k - j - 1 := le_antisymm
      (Nat.find_min' hex (by rwa [liftShiftZ_add, show -((k - j - 1 + 1 : ℕ) : ℤ) + -(j : ℤ) = -(k : ℤ) by omega]))
      (not_lt.mp fun hlt' => hno (j + Nat.find hex + 1) (by omega) (by omega) (by
        have hsp := Nat.find_spec hex; rw [liftShiftZ_add] at hsp
        rwa [show -((Nat.find hex + 1 : ℕ) : ℤ) + -(j : ℤ) = -((j + Nat.find hex + 1 : ℕ) : ℤ) by omega] at hsp))
    omega
  have hint_g : ∫ x, g x ∂SL.ν = 0 := by
    refine havg_zero g hm_g hg_bounds ?_
    filter_upwards [SL.ae_consistent] with x hx
    by_cases hA_ev : ∃ j : ℕ, liftShiftZ (-(j : ℤ)) x ∈ A
    · obtain ⟨j₀, hj₀⟩ := hA_ev
      have heta0 : SL.eta x = 0 := by
        by_contra hne
        have hpos : 0 < SL.eta x := lt_of_le_of_ne (SL.eta_nonneg x) (Ne.symm hne)
        have hpos_r : Tendsto (fun n : ℕ => (-SL.H x (-(n : ℤ))) / (n : ℝ)) atTop (𝓝 (SL.eta x)) :=
          hx.2.2.2.2.2.congr fun n => by rw [div_neg, neg_div]
        have hmul := Filter.Tendsto.pos_mul_atTop hpos hpos_r tendsto_natCast_atTop_atTop
        have hminf : Tendsto (fun n : ℕ => -SL.H x (-(n : ℤ))) atTop atTop :=
          hmul.congr' (eventually_ge_atTop 1 |>.mono fun n hn => by
            have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; field_simp [hnp.ne'])
        obtain ⟨m, hm⟩ := ((Filter.tendsto_atTop.mp hminf (|SL.H x (-(j₀ : ℤ))| + 1)).and
          (eventually_gt_atTop j₀)).exists
        have hA_m := (hA_iff _ (fun t₁ t₂ h => by have := hx.1.2 h; omega)).mp hj₀ (m - j₀) (by omega)
        have hH_le : 0 ≤ SL.H (liftShiftZ (-(j₀ : ℤ)) x) (-((m - j₀ : ℕ) : ℤ)) := by
          rcases hA_m with h | ⟨h, _⟩ <;> [rw [SL.H_zero] at h; rw [SL.H_zero] at h] <;> linarith
        rw [H_shiftZ, show -((m - j₀ : ℕ) : ℤ) + -(j₀ : ℤ) = -(m : ℤ) by omega] at hH_le
        linarith [le_abs_self (SL.H x (-(j₀ : ℤ))), neg_le_abs (SL.H x (-(j₀ : ℤ))), hm.1]
      have hH_div : Tendsto (fun n : ℕ => SL.H x (-(n : ℤ)) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 := hx.2.2.2.2.2.neg.congr fun n => by rw [div_neg, neg_neg]
        rwa [heta0, neg_zero] at h1
      have hsup_t := tendsto_finset_max_div_zero hH_div
      have hdom : Tendsto (fun N : ℕ =>
          ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |SL.H x (-(j : ℤ))|) +
           (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |SL.H x (-(j : ℤ))|) + 1) /
          ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h1 := (hsup_t.add hsup_t).add (tendsto_one_div_add_atTop_nhds_zero_nat)
        simp only [add_zero] at h1; exact h1.congr fun N => by push_cast; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
        (fun N => div_nonneg (Finset.sum_nonneg fun j _ => (hg_bounds _).1) (by positivity))
        (fun N => div_le_div_of_nonneg_right ?_ (by positivity))
      refine sum_visit_jump_le (A := fun j => liftShiftZ (-(j : ℤ)) x ∈ A)
        (f := fun j => SL.H x (-(j : ℤ))) (fun j => (hg_bounds _).2)
        (fun j hj => by dsimp only [g]; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.1))
        (fun j k hlt hAj hAk hno => ?_) N
      have hnv := hnv_eq x j k hlt hAk hno
      dsimp only [g]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hAj, by omega⟩), hnv, H_shiftZ,
        show -((k - j : ℕ) : ℤ) + -(j : ℤ) = -(k : ℤ) by omega]
      have hle_diff : 0 ≤ SL.H x (-(k : ℤ)) - SL.H x (-(j : ℤ)) := by
        have hlt_j := (hA_iff _ (fun t₁ t₂ h => by have := hx.1.2 h; omega)).mp hAj (k - j) (by omega)
        have h0 : 0 ≤ SL.H (liftShiftZ (-(j : ℤ)) x) (-((k - j : ℕ) : ℤ)) := by
          rcases hlt_j with h | ⟨h, _⟩ <;> [rw [SL.H_zero] at h; rw [SL.H_zero] at h] <;> linarith
        rwa [H_shiftZ, show -((k - j : ℕ) : ℤ) + -(j : ℤ) = -(k : ℤ) by omega] at h0
      exact max_le hle_diff (min_le_right _ _)
    · push Not at hA_ev
      refine tendsto_const_nhds.congr fun N => ?_
      have hz : ∀ j ∈ Finset.range (N + 1), g (liftShiftZ (-(j : ℤ)) x) = 0 := fun j _ => by
        dsimp only [g]; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hA_ev j h.1)
      rw [Finset.sum_eq_zero hz, zero_div]
  have hae_g0 : ∀ᵐ x ∂SL.ν, g x = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => (hg_bounds x).1) hg_int).mp hint_g
  have hae_g0_all : ∀ᵐ x ∂SL.ν, ∀ j : ℕ, g (liftShiftZ (-(j : ℤ)) x) = 0 :=
    ae_all_iff.mpr fun j => (liftShiftZ_mp SL (-(j : ℤ))).quasiMeasurePreserving.ae hae_g0
  have hm_r : ∀ t : ℤ, Measurable fun x : LiftState Torus => x.2.2 t := fun t =>
    (measurable_pi_apply (X := fun _ : ℤ => ℝ) t).comp (measurable_snd.comp measurable_snd)
  let h_tie (x : LiftState Torus) : ℝ :=
    if x ∈ A ∧ 1 ≤ nextVis x then max 0 (min 1 (x.2.2 (-(nextVis x : ℤ)) - x.2.2 0)) else 0
  have hm_h : Measurable h_tie :=
    Measurable.ite (hA_meas.inter (measurableSet_le measurable_const hm_nextVis))
      (measurable_const.max (measurable_const.min
        ((measurable_of_nat_partition hm_nextVis (fun d x => x.2.2 (-(d : ℤ))) fun d => hm_r _).sub (hm_r 0))))
      measurable_const
  have hh_bounds : ∀ x, 0 ≤ h_tie x ∧ h_tie x ≤ 1 := fun x => by
    dsimp only [h_tie]; split_ifs
    · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hh_int : Integrable h_tie SL.ν := (integrable_const (1 : ℝ)).mono' hm_h.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hh_bounds x).1]; exact (hh_bounds x).2)
  have hint_h : ∫ x, h_tie x ∂SL.ν = 0 := by
    refine havg_zero h_tie hm_h hh_bounds ?_
    filter_upwards [SL.ae_consistent, hae_g0_all] with x hx hg_all
    have hdom : Tendsto (fun N : ℕ => (3 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 := tendsto_const_nhds (x := (3 : ℝ)) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h1; exact h1.congr fun N => by push_cast; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
      (fun N => div_nonneg (Finset.sum_nonneg fun j _ => (hh_bounds _).1) (by positivity))
      (fun N => div_le_div_of_nonneg_right ?_ (by positivity))
    have hsum_le := sum_visit_jump_le (A := fun j => liftShiftZ (-(j : ℤ)) x ∈ A)
      (f := fun j => x.2.2 (-(j : ℤ))) (fun j => (hh_bounds _).2)
      (fun j hj => by dsimp only [h_tie]; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.1))
      (fun j k hlt hAj hAk hno => by
        have hnv := hnv_eq x j k hlt hAk hno; have hgj0 := hg_all j
        dsimp only [g] at hgj0; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hAj, by omega⟩), hnv] at hgj0
        have hr_lt : x.2.2 (-(j : ℤ)) < x.2.2 (-(k : ℤ)) := by
          rcases (hA_iff _ (fun t₁ t₂ h => by have := hx.1.2 h; omega)).mp hAj (k - j) (by omega) with hH | ⟨_, hr⟩
          · exfalso; rw [SL.H_zero] at hH
            linarith [lt_min zero_lt_one hH,
              le_max_right (0 : ℝ) (min 1 (SL.H (liftShiftZ (-(j : ℤ)) x) (-((k - j : ℕ) : ℤ))))]
          · dsimp only [liftShiftZ] at hr
            rwa [zero_add, show -((k - j : ℕ) : ℤ) + -(j : ℤ) = -(k : ℤ) by omega] at hr
        dsimp only [h_tie]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hAj, by omega⟩), hnv]; dsimp only [liftShiftZ]
        rw [zero_add, show -((k - j : ℕ) : ℤ) + -(j : ℤ) = -(k : ℤ) by omega]
        exact max_le (sub_pos.mpr hr_lt).le (min_le_right _ _)) N
    have hsup1 : (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => |x.2.2 (-(j : ℤ))|) ≤ 1 :=
      Finset.sup'_le _ _ fun j _ => by rw [abs_of_pos (hx.1.1 _).1]; exact (hx.1.1 _).2.le
    linarith
  have hae_h0 : ∀ᵐ x ∂SL.ν, h_tie x = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => (hh_bounds x).1) hh_int).mp hint_h
  have hae_pos : ∀ᵐ x ∂SL.ν, 1 ≤ firstLowerDist (SL.H x) x.2.2 (-1) := by
    filter_upwards [SL.ae_consistent, hae_no_last, hae_g0, hae_h0] with x hx hnolast hg0 hh0
    by_contra hlt; push Not at hlt
    have hxA : x ∈ A := by show firstLowerDist (SL.H x) x.2.2 (-1) = 0; omega
    obtain ⟨k, hk⟩ := hnolast 0 (by simpa [liftShiftZ_zero] using hxA)
    have hnv_pos : 1 ≤ nextVis x := by
      dsimp only [nextVis]; rw [dite_eq_left_of_eq_true (eq_true ⟨k, by simpa using hk⟩)]; omega
    dsimp only [g] at hg0; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hxA, hnv_pos⟩)] at hg0
    dsimp only [h_tie] at hh0; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hxA, hnv_pos⟩)] at hh0
    rcases (hA_iff x hx.1.2).mp hxA (nextVis x) hnv_pos with hH | ⟨_, hr⟩
    · rw [SL.H_zero] at hH; linarith [lt_min zero_lt_one hH, le_max_right (0 : ℝ) (min 1 (SL.H x (-(nextVis x : ℤ))))]
    · linarith [lt_min zero_lt_one (sub_pos.mpr hr), le_max_right (0 : ℝ) (min 1 (x.2.2 (-(nextVis x : ℤ)) - x.2.2 0))]
  refine ⟨hae_pos, hae_pos.mono fun x hx => ?_⟩
  have h1 : sideRise (SL.H x) x.2.2 (-1) < ⊤ := by
    unfold sideRise; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : firstLowerDist (SL.H x) x.2.2 (-1) ≠ 0))]
    refine lt_of_le_of_lt (b := ENNReal.ofReal (∑ s ∈ Finset.Ioo 0 (firstLowerDist (SL.H x) x.2.2 (-1)),
        |SL.H x (-1 * (s : ℤ))|)) (iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun (s : ℕ) => |SL.H x (-1 * (s : ℤ))|) (fun _ _ => abs_nonneg _) hs))) ENNReal.ofReal_lt_top
  exact ne_of_lt (lt_of_le_of_lt (min_le_left _ _) h1)


end SmallParameterStandardMap.TwoPeak.R18
