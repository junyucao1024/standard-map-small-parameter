module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e1b_PairBijection

@[expose] public section

/-! # `R18` Step 6e2b1a: Lexicographical Peak Bijection & Peak Persistence (`R04`, `R12`) -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Lexicographical Rank `(H, r)` & Pair Peak -/

/-- Lexicographical strict order on dates `i, j : ℤ` by height `H` and tie mark `r`. -/
def lexLt (H r : ℤ → ℝ) (i j : ℤ) : Prop :=
  H i < H j ∨ (H i = H j ∧ r i < r j)

lemma lexLt_irrefl (H r : ℤ → ℝ) (i : ℤ) : ¬ lexLt H r i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma lexLt_trans {H r : ℤ → ℝ} {i j k : ℤ}
    (h1 : lexLt H r i j) (h2 : lexLt H r j k) : lexLt H r i k := by
  rcases h1 with h1 | ⟨e1, r1⟩ <;> rcases h2 with h2 | ⟨e2, r2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans r1 r2⟩

lemma lexLt_trichotomous {H r : ℤ → ℝ} (hr : Function.Injective r) {i j : ℤ} (hne : i ≠ j) :
    lexLt H r i j ∨ lexLt H r j i := by
  rcases lt_trichotomy (H i) (H j) with h | heq | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (r i) (r j) with h' | hr' | h'
    · exact Or.inl (Or.inr ⟨heq, h'⟩)
    · exact (hne (hr hr')).elim
    · exact Or.inr (Or.inr ⟨heq.symm, h'⟩)
  · exact Or.inr (Or.inl h)

lemma lexLt_shiftZ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (m i j : ℤ) (x : LiftState Torus) :
    lexLt (SL.H (liftShiftZ m x)) (liftShiftZ m x).2.2 i j ↔
      lexLt (SL.H x) x.2.2 (i + m) (j + m) := by
  rw [lexLt, lexLt, H_shiftZ, H_shiftZ]
  dsimp only [liftShiftZ]
  simp only [sub_lt_sub_iff_right, sub_left_inj]

lemma measurableSet_lexLt {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (i j : ℤ) :
    MeasurableSet { x : LiftState Torus | lexLt (SL.H x) x.2.2 i j } := by
  have hm_r : ∀ t : ℤ, Measurable fun x : LiftState Torus => x.2.2 t := fun t =>
    (measurable_pi_apply (X := fun _ : ℤ => ℝ) t).comp (measurable_snd.comp measurable_snd)
  exact (measurableSet_lt (SL.measurable_H i) (SL.measurable_H j)).union
    ((measurableSet_eq_fun (SL.measurable_H i) (SL.measurable_H j)).inter
      (measurableSet_lt (hm_r i) (hm_r j)))

/-- Index `k ≤ n` maximizing `(H (a + k), r (a + k))` lexicographically. -/
noncomputable def lexMaxIdx (H r : ℤ → ℝ) (a : ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let best := lexMaxIdx H r a n
    by classical
      exact if lexLt H r (a + (best : ℤ)) (a + ((n + 1 : ℕ) : ℤ)) then n + 1 else best

lemma lexMaxIdx_le (H r : ℤ → ℝ) (a : ℤ) : ∀ n : ℕ, lexMaxIdx H r a n ≤ n
  | 0 => le_rfl
  | n + 1 => by
    dsimp only [lexMaxIdx]; split_ifs
    · exact le_rfl
    · exact (lexMaxIdx_le H r a n).trans (Nat.le_succ n)

lemma lexMaxIdx_spec {H r : ℤ → ℝ} (hr : Function.Injective r) (a : ℤ) :
    ∀ (n i : ℕ), i ≤ n → i ≠ lexMaxIdx H r a n →
      lexLt H r (a + (i : ℤ)) (a + (lexMaxIdx H r a n : ℤ))
  | 0, i, hi, hne => by exfalso; dsimp only [lexMaxIdx] at hne; omega
  | n + 1, i, hi, hne => by
    dsimp only [lexMaxIdx] at hne ⊢
    split_ifs at hne ⊢ with hlt
    · have hi' : i ≤ n := by omega
      by_cases heq : i = lexMaxIdx H r a n
      · rwa [heq]
      · exact lexLt_trans (lexMaxIdx_spec hr a n i hi' heq) hlt
    · by_cases hi' : i = n + 1
      · subst hi'
        have hne_z : a + ((n + 1 : ℕ) : ℤ) ≠ a + (lexMaxIdx H r a n : ℤ) := by
          have := lexMaxIdx_le H r a n; omega
        exact (lexLt_trichotomous hr hne_z).resolve_right hlt
      · exact lexMaxIdx_spec hr a n i (by omega) hne

lemma lexMaxIdx_H_ge {H r : ℤ → ℝ} (hr : Function.Injective r) (a : ℤ) (n i : ℕ) (hi : i ≤ n) :
    H (a + (i : ℤ)) ≤ H (a + (lexMaxIdx H r a n : ℤ)) := by
  by_cases heq : i = lexMaxIdx H r a n
  · rw [heq]
  · rcases lexMaxIdx_spec (H := H) hr a n i hi heq with h | ⟨h, _⟩ <;> exact h.le

lemma measurable_lexMaxIdx {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a : ℤ) :
    ∀ n : ℕ, Measurable fun x : LiftState Torus => lexMaxIdx (SL.H x) x.2.2 a n
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_lexMaxIdx SL a n
    have hcond : MeasurableSet { x : LiftState Torus |
        lexLt (SL.H x) x.2.2 (a + (lexMaxIdx (SL.H x) x.2.2 a n : ℤ)) (a + ((n + 1 : ℕ) : ℤ)) } := by
      have heq : { x : LiftState Torus |
          lexLt (SL.H x) x.2.2 (a + (lexMaxIdx (SL.H x) x.2.2 a n : ℤ)) (a + ((n + 1 : ℕ) : ℤ)) } =
          ⋃ m : ℕ, { x | lexMaxIdx (SL.H x) x.2.2 a n = m } ∩
            { x | lexLt (SL.H x) x.2.2 (a + (m : ℤ)) (a + ((n + 1 : ℕ) : ℤ)) } := by
        ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
      rw [heq]
      exact MeasurableSet.iUnion fun m =>
        (ih (measurableSet_singleton m)).inter (measurableSet_lexLt SL _ _)
    exact Measurable.ite hcond measurable_const ih

/-- Lexicographical peak index `1 ≤ p < pairLag H u` of a left-rooted finite pair (`0` otherwise). -/
noncomputable def pairPeakIdx (H r : ℤ → ℝ) (u : ℝ) : ℕ :=
  if 2 ≤ pairLag H u then 1 + lexMaxIdx H r 1 (pairLag H u - 2) else 0

lemma measurable_pairPeakIdx {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun p : LiftState Torus × ℝ => pairPeakIdx (SL.H p.1) p.1.2.2 p.2 := by
  refine Measurable.ite (measurableSet_le measurable_const (measurable_pairLag SL)) ?_ measurable_const
  exact measurable_const.add (measurable_of_nat_partition
    ((measurable_pairLag SL).sub measurable_const)
    (fun n (p : LiftState Torus × ℝ) => lexMaxIdx (SL.H p.1) p.1.2.2 1 n)
    (fun n => (measurable_lexMaxIdx SL 1 n).comp measurable_fst))

lemma pairPeakIdx_spec {H r : ℤ → ℝ} {u : ℝ} (hr : Function.Injective r)
    (hlag : 2 ≤ pairLag H u) :
    let p := pairPeakIdx H r u
    let j := pairLag H u
    1 ≤ p ∧ p < j ∧ H (p : ℤ) - u = pairHeight H u ∧
    ∀ i : ℕ, 0 < i → i < j → i ≠ p → lexLt H r (i : ℤ) (p : ℤ) := by
  dsimp only [pairPeakIdx, pairHeight]; simp only [hlag, ↓reduceDIte, ↓reduceIte]
  have hle := lexMaxIdx_le H r 1 (pairLag H u - 2)
  refine ⟨by omega, by omega, ?_, fun i hi0 hij hne => ?_⟩
  · apply le_antisymm
    · exact Finset.le_sup' (f := fun i : ℕ => H (i : ℤ) - u)
        (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
    · refine Finset.sup'_le _ _ fun i hi => ?_
      rw [Finset.mem_Ioo] at hi
      have hge := lexMaxIdx_H_ge (H := H) hr 1 (pairLag H u - 2) (i - 1) (by omega)
      have h1 : (1 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) := by omega
      have h2 : (1 : ℤ) + (lexMaxIdx H r 1 (pairLag H u - 2) : ℤ) =
          ((1 + lexMaxIdx H r 1 (pairLag H u - 2) : ℕ) : ℤ) := by omega
      rw [h1, h2] at hge; linarith
  · have hlt := lexMaxIdx_spec (H := H) hr 1 (pairLag H u - 2) (i - 1) (by omega) (by omega)
    have h1 : (1 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) := by omega
    have h2 : (1 : ℤ) + (lexMaxIdx H r 1 (pairLag H u - 2) : ℤ) =
        ((1 + lexMaxIdx H r 1 (pairLag H u - 2) : ℕ) : ℤ) := by omega
    rwa [h1, h2] at hlt

/-! ## 2. Peak Persistence & Exact Peak-Coordinate Bijection -/

/-- One-sided peak persistence in `ℝ≥0∞`: supremum of `-H(dir * (n + 1))` over `n` before the
first strictly higher rank on side `dir ∈ {-1, 1}`. -/
noncomputable def peakPersistSide (H r : ℤ → ℝ) (dir : ℤ) : ℝ≥0∞ :=
  ⨆ n : ℕ,
    by classical
      exact if ∀ s ∈ Finset.range (n + 1), lexLt H r (dir * ((s + 1 : ℕ) : ℤ)) 0
        then ENNReal.ofReal (-H (dir * ((n + 1 : ℕ) : ℤ))) else 0

/-- Peak persistence `min (peakPersistSide (-1)) (peakPersistSide 1) : ℝ≥0∞`. -/
noncomputable def peakPersist (H r : ℤ → ℝ) : ℝ≥0∞ :=
  min (peakPersistSide H r (-1)) (peakPersistSide H r 1)

lemma measurable_peakPersistSide {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (dir : ℤ) :
    Measurable fun x : LiftState Torus => peakPersistSide (SL.H x) x.2.2 dir := by
  refine Measurable.iSup fun n => Measurable.ite ?_
    (ENNReal.measurable_ofReal.comp (SL.measurable_H _).neg) measurable_const
  have heq : { x : LiftState Torus | ∀ s ∈ Finset.range (n + 1),
      lexLt (SL.H x) x.2.2 (dir * ((s + 1 : ℕ) : ℤ)) 0 } =
      ⋂ s ∈ Finset.range (n + 1), { x | lexLt (SL.H x) x.2.2 (dir * ((s + 1 : ℕ) : ℤ)) 0 } := by
    ext x; simp
  rw [heq]; exact Finset.measurableSet_biInter _ fun s _ => measurableSet_lexLt SL _ 0

lemma measurable_peakPersist {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun x : LiftState Torus => peakPersist (SL.H x) x.2.2 :=
  (measurable_peakPersistSide SL (-1)).min (measurable_peakPersistSide SL 1)

/-- Peak-coordinate re-rooting map `(x, u) ↦ (liftShiftZ p x, H p - u)` (`p = pairPeakIdx`). -/
noncomputable def toPeakEnd {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (p : LiftState Torus × ℝ) :
    LiftState Torus × ℝ :=
  let m := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
  (liftShiftZ (m : ℤ) p.1, SL.H p.1 (m : ℤ) - p.2)

lemma measurable_toPeakEnd {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable (toPeakEnd SL) :=
  measurable_of_nat_partition (measurable_pairPeakIdx SL)
    (fun m (p : LiftState Torus × ℝ) => (liftShiftZ (m : ℤ) p.1, SL.H p.1 (m : ℤ) - p.2))
    (fun m => ((measurable_liftShiftZ (m : ℤ)).comp measurable_fst).prodMk
      (((SL.measurable_H (m : ℤ)).comp measurable_fst).sub measurable_snd))

/-- First drop distance `l ≥ 1` on side `dir` where `H (dir * l) < -Δ` (`0` if none). -/
noncomputable def firstDropSide (H : ℤ → ℝ) (dir : ℤ) (Δ : ℝ) : ℕ :=
  by classical
    exact if h : ∃ n : ℕ, H (dir * ((n + 1 : ℕ) : ℤ)) < -Δ then Nat.find h + 1 else 0

lemma measurable_firstDropSide {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (dir : ℤ) :
    Measurable fun q : LiftState Torus × ℝ => firstDropSide (SL.H q.1) dir q.2 := by
  refine measurable_to_countable' fun m => ?_
  cases m with
  | zero =>
    have hpre : (fun q : LiftState Torus × ℝ => firstDropSide (SL.H q.1) dir q.2) ⁻¹' {0} =
        (⋃ n : ℕ, { q : LiftState Torus × ℝ | SL.H q.1 (dir * ((n + 1 : ℕ) : ℤ)) < -q.2 })ᶜ := by
      ext q; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        firstDropSide]
      by_cases h : ∃ n : ℕ, SL.H q.1 (dir * ((n + 1 : ℕ) : ℤ)) < -q.2
      · rw [dite_eq_left_of_eq_true (eq_true h)]; exact ⟨fun h0 => by omega, fun hno => (hno h).elim⟩
      · rw [dite_eq_right_of_eq_false (eq_false h)]; exact ⟨fun _ => h, fun _ => rfl⟩
    rw [hpre]
    exact (MeasurableSet.iUnion fun n =>
      measurableSet_lt ((SL.measurable_H _).comp measurable_fst) measurable_snd.neg).compl
  | succ k =>
    have hpre : (fun q : LiftState Torus × ℝ => firstDropSide (SL.H q.1) dir q.2) ⁻¹' {k + 1} =
        { q : LiftState Torus × ℝ | SL.H q.1 (dir * ((k + 1 : ℕ) : ℤ)) < -q.2 } ∩
        ⋂ s ∈ Finset.range k, { q : LiftState Torus × ℝ | -q.2 ≤ SL.H q.1 (dir * ((s + 1 : ℕ) : ℤ)) } := by
      ext q; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
        mem_ofPred_eq, firstDropSide]
      constructor
      · intro h
        by_cases hex : ∃ n : ℕ, SL.H q.1 (dir * ((n + 1 : ℕ) : ℤ)) < -q.2
        · rw [dite_eq_left_of_eq_true (eq_true hex)] at h
          have hfk : Nat.find hex = k := by omega
          exact ⟨hfk ▸ Nat.find_spec hex, fun s hs => not_lt.mp (Nat.find_min hex (hfk.symm ▸ hs))⟩
        · rw [dite_eq_right_of_eq_false (eq_false hex)] at h; omega
      · rintro ⟨hk, hmin⟩
        have hex : ∃ n : ℕ, SL.H q.1 (dir * ((n + 1 : ℕ) : ℤ)) < -q.2 := ⟨k, hk⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact congrArg (· + 1) (le_antisymm (Nat.find_min' hex hk)
          (not_lt.mp fun hlt => not_lt_of_ge (hmin _ hlt) (Nat.find_spec hex)))
    rw [hpre]
    exact (measurableSet_lt ((SL.measurable_H _).comp measurable_fst) measurable_snd.neg).inter
      (Finset.measurableSet_biInter _ fun s _ =>
        measurableSet_le measurable_snd.neg ((SL.measurable_H _).comp measurable_fst))

/-- Inverse map `fromPeakEnd SL : (x', Δ) ↦ (liftShiftZ (-l) x', -Δ - H(-l))` from peak coordinates
to left-rooted pair coordinates. -/
noncomputable def fromPeakEnd {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (q : LiftState Torus × ℝ) :
    LiftState Torus × ℝ :=
  let l := firstDropSide (SL.H q.1) (-1) q.2
  (liftShiftZ (-(l : ℤ)) q.1, -q.2 - SL.H q.1 (-(l : ℤ)))

lemma measurable_fromPeakEnd {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable (fromPeakEnd SL) :=
  measurable_of_nat_partition (measurable_firstDropSide SL (-1))
    (fun l (q : LiftState Torus × ℝ) => (liftShiftZ (-(l : ℤ)) q.1, -q.2 - SL.H q.1 (-(l : ℤ))))
    (fun l => ((measurable_liftShiftZ (-(l : ℤ))).comp measurable_fst).prodMk
      (measurable_snd.neg.sub ((SL.measurable_H (-(l : ℤ))).comp measurable_fst)))

lemma firstDropSide_lt_peakPersist {H r : ℤ → ℝ} {dir : ℤ} {Δ : ℝ}
    (hΔ : 0 < Δ) (hlt : ENNReal.ofReal Δ < peakPersistSide H r dir) :
    let d := firstDropSide H dir Δ
    1 ≤ d ∧ H (dir * (d : ℤ)) < -Δ ∧
    (∀ s : ℕ, 1 ≤ s → s < d → -Δ ≤ H (dir * (s : ℤ))) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ d → lexLt H r (dir * (s : ℤ)) 0) := by
  unfold peakPersistSide at hlt
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
  have hcond : ∀ s ∈ Finset.range (n + 1), lexLt H r (dir * ((s + 1 : ℕ) : ℤ)) 0 := by
    by_contra hno; rw [ite_eq_right_of_eq_false _ _ (eq_false hno)] at hn; exact not_lt_zero hn
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hn
  have hdrop_n : H (dir * ((n + 1 : ℕ) : ℤ)) < -Δ := by
    have h1 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hΔ.le).mp hn; linarith
  have hex : ∃ m : ℕ, H (dir * ((m + 1 : ℕ) : ℤ)) < -Δ := ⟨n, hdrop_n⟩
  dsimp only [firstDropSide]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hle_n : Nat.find hex ≤ n := Nat.find_min' hex hdrop_n
  refine ⟨by omega, Nat.find_spec hex, fun s hs1 hslt => ?_, fun s hs1 hsle => ?_⟩
  · have h := Nat.find_min hex (by omega : s - 1 < Nat.find hex)
    rw [show (s - 1 + 1 : ℕ) = s by omega] at h; exact not_lt.mp h
  · have h := hcond (s - 1) (Finset.mem_range.mpr (by omega))
    rwa [show (s - 1 + 1 : ℕ) = s by omega] at h

lemma fromPeakEnd_spec {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {q : LiftState Torus × ℝ}
    (hr : Function.Injective q.1.2.2) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hΔ : 0 < q.2) (hlt : ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2) :
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let r_d := firstDropSide (SL.H q.1) 1 q.2
    let p := fromPeakEnd SL q
    1 ≤ l ∧ 1 ≤ r_d ∧ IsFinitePair (SL.H p.1) (l + r_d) p.2 ∧
    pairPeakIdx (SL.H p.1) p.1.2.2 p.2 = l ∧ pairHeight (SL.H p.1) p.2 = q.2 ∧
    toPeakEnd SL p = q := by
  have hL := firstDropSide_lt_peakPersist hΔ (lt_of_lt_of_le hlt (min_le_left _ _))
  have hR := firstDropSide_lt_peakPersist hΔ (lt_of_lt_of_le hlt (min_le_right _ _))
  set l := firstDropSide (SL.H q.1) (-1) q.2
  set r_d := firstDropSide (SL.H q.1) 1 q.2
  have hpair : IsFinitePair (SL.H (fromPeakEnd SL q).1) (l + r_d) (fromPeakEnd SL q).2 := by
    dsimp only [fromPeakEnd]
    refine ⟨by omega, ?_, ?_, fun i hi0 hilt => ?_⟩
    · have h1 := hL.2.1; simp only [neg_one_mul] at h1; linarith
    · rw [H_shiftZ, show ((l + r_d : ℕ) : ℤ) + -(l : ℤ) = (r_d : ℤ) by omega]
      have h1 := hR.2.1; simp only [one_mul] at h1; linarith
    · rw [H_shiftZ]
      by_cases hlt_l : i < l
      · have hge := hL.2.2.1 (l - i) (by omega) (by omega)
        have hne := hno (-((l - i : ℕ) : ℤ)); simp only [neg_one_mul] at hge
        rw [show (i : ℤ) + -(l : ℤ) = -((l - i : ℕ) : ℤ) by omega]
        exact lt_of_le_of_ne (by linarith) (fun heq => hne (by linarith))
      · by_cases heq_l : i = l
        · rw [heq_l, add_neg_cancel, SL.H_zero]; linarith
        · have hge := hR.2.2.1 (i - l) (by omega) (by omega)
          have hne := hno ((i - l : ℕ) : ℤ); simp only [one_mul] at hge
          rw [show (i : ℤ) + -(l : ℤ) = ((i - l : ℕ) : ℤ) by omega]
          exact lt_of_le_of_ne (by linarith) (fun heq => hne (by linarith))
  have hlag_eq : pairLag (SL.H (fromPeakEnd SL q).1) (fromPeakEnd SL q).2 = l + r_d :=
    (pairLag_eq_iff hpair.1).mpr hpair
  have hr_p : Function.Injective (fromPeakEnd SL q).1.2.2 := fun t₁ t₂ heq => by
    have := hr heq; omega
  have hpk_spec := pairPeakIdx_spec hr_p (hlag_eq ▸ hpair.1)
  have hpk_eq : pairPeakIdx (SL.H (fromPeakEnd SL q).1) (fromPeakEnd SL q).1.2.2 (fromPeakEnd SL q).2 = l := by
    by_contra hne
    have hlt_pk := hpk_spec.2.2.2 l (by omega) (by rw [hlag_eq]; omega) (Ne.symm hne)
    set pk := pairPeakIdx (SL.H (fromPeakEnd SL q).1) (fromPeakEnd SL q).1.2.2 (fromPeakEnd SL q).2
    have hshift := (lexLt_shiftZ SL (-(l : ℤ)) (l : ℤ) (pk : ℤ) q.1).mp hlt_pk
    rw [add_neg_cancel] at hshift
    have hpk_lt : pk < l + r_d := hlag_eq ▸ hpk_spec.2.1
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 := hL.2.2.2 (l - pk) (by omega) (by omega); simp only [neg_one_mul] at h2
      rw [show (pk : ℤ) + -(l : ℤ) = -((l - pk : ℕ) : ℤ) by omega] at hshift
      exact lexLt_irrefl _ _ 0 (lexLt_trans hshift h2)
    · have h2 := hR.2.2.2 (pk - l) (by omega) (by omega); simp only [one_mul] at h2
      rw [show (pk : ℤ) + -(l : ℤ) = ((pk - l : ℕ) : ℤ) by omega] at hshift
      exact lexLt_irrefl _ _ 0 (lexLt_trans hshift h2)
  have hht_eq : pairHeight (SL.H (fromPeakEnd SL q).1) (fromPeakEnd SL q).2 = q.2 := by
    rw [← hpk_spec.2.2.1, hpk_eq]; dsimp only [fromPeakEnd]
    rw [H_shiftZ, add_neg_cancel, SL.H_zero]; ring
  have hinv : toPeakEnd SL (fromPeakEnd SL q) = q := by
    dsimp only [toPeakEnd]; rw [hpk_eq]; dsimp only [fromPeakEnd]
    refine Prod.ext (by rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero])
      (by rw [H_shiftZ, add_neg_cancel, SL.H_zero]; ring)
  exact ⟨hL.1, hR.1, hpair, hpk_eq, hht_eq, hinv⟩

lemma toPeakEnd_spec {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {p : LiftState Torus × ℝ}
    (hr : Function.Injective p.1.2.2) (hlag : 2 ≤ pairLag (SL.H p.1) p.2) :
    let q := toPeakEnd SL p
    let pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
    let j := pairLag (SL.H p.1) p.2
    0 < q.2 ∧ q.2 = pairHeight (SL.H p.1) p.2 ∧
    ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 ∧
    firstDropSide (SL.H q.1) (-1) q.2 = pk ∧
    firstDropSide (SL.H q.1) 1 q.2 = j - pk ∧
    fromPeakEnd SL q = p := by
  have hp := isFinitePair_pairLag hlag
  have hpk := pairPeakIdx_spec hr hlag
  set pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
  set j := pairLag (SL.H p.1) p.2
  have hq2_pos : 0 < (toPeakEnd SL p).2 := by
    dsimp only [toPeakEnd]; linarith [hp.2.2.2 pk (by omega) hpk.2.1]
  have hlt_L : ENNReal.ofReal (toPeakEnd SL p).2 < peakPersistSide (SL.H (toPeakEnd SL p).1) (toPeakEnd SL p).1.2.2 (-1) := by
    unfold peakPersistSide; refine lt_iSup_iff.mpr ⟨pk - 1, ?_⟩
    have hcond : ∀ s ∈ Finset.range (pk - 1 + 1),
        lexLt (SL.H (toPeakEnd SL p).1) (toPeakEnd SL p).1.2.2 (-1 * ((s + 1 : ℕ) : ℤ)) 0 := fun s hs => by
      rw [Finset.mem_range] at hs; dsimp only [toPeakEnd]; rw [lexLt_shiftZ, zero_add]
      by_cases hlt : s + 1 < pk
      · rw [show -1 * ((s + 1 : ℕ) : ℤ) + (pk : ℤ) = ((pk - (s + 1) : ℕ) : ℤ) by omega]
        exact hpk.2.2.2 (pk - (s + 1)) (by omega) (by omega) (by omega)
      · rw [show -1 * ((s + 1 : ℕ) : ℤ) + (pk : ℤ) = 0 by omega]; left; rw [SL.H_zero]
        linarith [hp.2.1, hp.2.2.2 pk (by omega) hpk.2.1]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; dsimp only [toPeakEnd]
    rw [show -1 * ((pk - 1 + 1 : ℕ) : ℤ) = -(pk : ℤ) by omega, H_shiftZ, neg_add_cancel, SL.H_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hp.2.1, hp.2.2.2 pk (by omega) hpk.2.1])).mpr
      (by linarith [hp.2.1])
  have hlt_R : ENNReal.ofReal (toPeakEnd SL p).2 < peakPersistSide (SL.H (toPeakEnd SL p).1) (toPeakEnd SL p).1.2.2 1 := by
    unfold peakPersistSide; refine lt_iSup_iff.mpr ⟨j - pk - 1, ?_⟩
    have hcond : ∀ s ∈ Finset.range (j - pk - 1 + 1),
        lexLt (SL.H (toPeakEnd SL p).1) (toPeakEnd SL p).1.2.2 (1 * ((s + 1 : ℕ) : ℤ)) 0 := fun s hs => by
      rw [Finset.mem_range] at hs; dsimp only [toPeakEnd]; rw [lexLt_shiftZ, zero_add]
      by_cases hlt : pk + (s + 1) < j
      · rw [show 1 * ((s + 1 : ℕ) : ℤ) + (pk : ℤ) = ((pk + (s + 1) : ℕ) : ℤ) by omega]
        exact hpk.2.2.2 (pk + (s + 1)) (by omega) (by omega) (by omega)
      · rw [show 1 * ((s + 1 : ℕ) : ℤ) + (pk : ℤ) = (j : ℤ) by omega]; left
        linarith [hp.2.2.1, hp.2.2.2 pk (by omega) hpk.2.1]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; dsimp only [toPeakEnd]
    rw [show 1 * ((j - pk - 1 + 1 : ℕ) : ℤ) = ((j - pk : ℕ) : ℤ) by omega, H_shiftZ,
      show ((j - pk : ℕ) : ℤ) + (pk : ℤ) = (j : ℤ) by omega]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hp.2.2.1, hp.2.2.2 pk (by omega) hpk.2.1])).mpr
      (by linarith [hp.2.2.1])
  have hdropL : firstDropSide (SL.H (toPeakEnd SL p).1) (-1) (toPeakEnd SL p).2 = pk := by
    have hspec := firstDropSide_lt_peakPersist hq2_pos hlt_L
    set d := firstDropSide (SL.H (toPeakEnd SL p).1) (-1) (toPeakEnd SL p).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hspec.2.1; dsimp only [toPeakEnd] at h1
      rw [H_shiftZ, show -1 * (d : ℤ) + (pk : ℤ) = ((pk - d : ℕ) : ℤ) by omega] at h1
      linarith [hp.2.2.2 (pk - d) (by omega) (by omega)]
    · have h1 := hspec.2.2.1 pk hpk.1 hgt; dsimp only [toPeakEnd] at h1
      rw [H_shiftZ, show -1 * (pk : ℤ) + (pk : ℤ) = 0 by omega, SL.H_zero] at h1; linarith [hp.2.1]
  have hdropR : firstDropSide (SL.H (toPeakEnd SL p).1) 1 (toPeakEnd SL p).2 = j - pk := by
    have hspec := firstDropSide_lt_peakPersist hq2_pos hlt_R
    set d := firstDropSide (SL.H (toPeakEnd SL p).1) 1 (toPeakEnd SL p).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hspec.2.1; dsimp only [toPeakEnd] at h1
      rw [H_shiftZ, show 1 * (d : ℤ) + (pk : ℤ) = ((pk + d : ℕ) : ℤ) by omega] at h1
      linarith [hp.2.2.2 (pk + d) (by omega) (by omega)]
    · have h1 := hspec.2.2.1 (j - pk) (by omega) hgt; dsimp only [toPeakEnd] at h1
      rw [H_shiftZ, show 1 * ((j - pk : ℕ) : ℤ) + (pk : ℤ) = (j : ℤ) by omega] at h1; linarith [hp.2.2.1]
  have hinv : fromPeakEnd SL (toPeakEnd SL p) = p := by
    dsimp only [fromPeakEnd]; rw [hdropL]; dsimp only [toPeakEnd]
    refine Prod.ext (by rw [liftShiftZ_add, neg_add_cancel, liftShiftZ_zero])
      (by rw [H_shiftZ, neg_add_cancel, SL.H_zero]; ring)
  exact ⟨hq2_pos, hpk.2.2.1, lt_min hlt_L hlt_R, hdropL, hdropR, hinv⟩

/-- Null sets on `SL.ν.prod volume`: tie-mark collisions and countable height-level hits. -/
lemma prod_null_tie_and_inj {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    MeasurableSet { x : LiftState Torus | Function.Injective x.2.2 } ∧
    (SL.ν.prod (volume : Measure ℝ)) { q : LiftState Torus × ℝ | ¬ Function.Injective q.1.2.2 } = 0 ∧
    MeasurableSet { q : LiftState Torus × ℝ | ∃ t : ℤ, SL.H q.1 t = -q.2 } ∧
    (SL.ν.prod (volume : Measure ℝ)) { q : LiftState Torus × ℝ | ∃ t : ℤ, SL.H q.1 t = -q.2 } = 0 := by
  have := SL.isProb
  have hm_r : ∀ t : ℤ, Measurable fun x : LiftState Torus => x.2.2 t := fun t =>
    (measurable_pi_apply (X := fun _ : ℤ => ℝ) t).comp (measurable_snd.comp measurable_snd)
  have hm_inj : MeasurableSet { x : LiftState Torus | Function.Injective x.2.2 } := by
    have heq : { x : LiftState Torus | Function.Injective x.2.2 } =
        ⋂ t₁ : ℤ, ⋂ t₂ : ℤ, { x | t₁ = t₂ } ∪ { x | x.2.2 t₁ ≠ x.2.2 t₂ } := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_union, Function.Injective]
      exact ⟨fun h t₁ t₂ => by by_cases e : t₁ = t₂; exact Or.inl e; exact Or.inr fun h' => e (h h'),
        fun h t₁ t₂ h' => (h t₁ t₂).resolve_right (not_not.mpr h')⟩
    rw [heq]; exact MeasurableSet.iInter fun t₁ => MeasurableSet.iInter fun t₂ =>
      (MeasurableSet.const _).union (measurableSet_eq_fun (hm_r t₁) (hm_r t₂)).compl
  have hnull_inj : (SL.ν.prod (volume : Measure ℝ)) { q : LiftState Torus × ℝ | ¬ Function.Injective q.1.2.2 } = 0 := by
    have hae : ∀ᵐ x ∂SL.ν, Function.Injective x.2.2 := SL.ae_consistent.mono fun _ h => h.1.2
    have h0 : SL.ν { x : LiftState Torus | Function.Injective x.2.2 }ᶜ = 0 := ae_iff.mp hae
    rw [show { q : LiftState Torus × ℝ | ¬ Function.Injective q.1.2.2 } =
      { x : LiftState Torus | Function.Injective x.2.2 }ᶜ ×ˢ univ by ext q; simp,
      Measure.prod_prod, h0, zero_mul]
  have hm_tie : MeasurableSet { q : LiftState Torus × ℝ | ∃ t : ℤ, SL.H q.1 t = -q.2 } := by
    rw [show { q : LiftState Torus × ℝ | ∃ t : ℤ, SL.H q.1 t = -q.2 } =
        ⋃ t : ℤ, { q | SL.H q.1 t = -q.2 } by ext q; simp]
    exact MeasurableSet.iUnion fun t =>
      measurableSet_eq_fun ((SL.measurable_H t).comp measurable_fst) measurable_snd.neg
  have hnull_tie : (SL.ν.prod (volume : Measure ℝ)) { q : LiftState Torus × ℝ | ∃ t : ℤ, SL.H q.1 t = -q.2 } = 0 := by
    rw [show { q : LiftState Torus × ℝ | ∃ t : ℤ, SL.H q.1 t = -q.2 } =
        ⋃ t : ℤ, { q | SL.H q.1 t = -q.2 } by ext q; simp]
    refine measure_iUnion_null fun t => ?_
    have hm : MeasurableSet { q : LiftState Torus × ℝ | SL.H q.1 t = -q.2 } :=
      measurableSet_eq_fun ((SL.measurable_H t).comp measurable_fst) measurable_snd.neg
    rw [Measure.prod_apply hm]
    have hs : ∀ x, (volume : Measure ℝ) (Prod.mk x ⁻¹' { q | SL.H q.1 t = -q.2 }) = 0 := fun x => by
      have : Prod.mk x ⁻¹' { q : LiftState Torus × ℝ | SL.H q.1 t = -q.2 } = {-SL.H x t} := by
        ext u; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;> linarith
      rw [this, Real.volume_singleton]
    simp_rw [hs]; simp
  exact ⟨hm_inj, hnull_inj, hm_tie, hnull_tie⟩

/-- Exact measure-preserving bijection of `pairMeas` and `highPairMeas` into peak coordinates. -/
theorem map_toPeakEnd_pairMeas_and_highPairMeas {d_plus d_minus h_mult b : ℝ → ℝ}
    {C C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measure.map (toPeakEnd SL) (pairMeas SL) =
      (SL.ν.prod (volume : Measure ℝ)).restrict
        { q | 0 < q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } ∧
    (∀ J : ℝ, 0 < J →
      Measure.map (toPeakEnd SL) (highPairMeas SL J) =
        (SL.ν.prod (volume : Measure ℝ)).restrict
          { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 }) ∧
    (∫⁻ x, peakPersist (SL.H x) x.2.2 ∂SL.ν) = pairMeas SL univ := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  obtain ⟨_, hnull_inj, _, hnull_tie⟩ := prod_null_tie_and_inj SL
  have hneg_reroot_mp : ∀ m : ℤ,
      MeasurePreserving (fun p : LiftState Torus × ℝ => (liftShiftZ m p.1, SL.H p.1 m - p.2)) μP μP := fun m => by
    have hneg_mp : MeasurePreserving (Prod.map id (Neg.neg : ℝ → ℝ)) μP μP :=
      (MeasurePreserving.id SL.ν).prod ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
    have heq : (fun p : LiftState Torus × ℝ => (liftShiftZ m p.1, SL.H p.1 m - p.2)) =
        (Prod.map id Neg.neg) ∘ reroot SL m := funext fun p => by simp [reroot]
    rw [heq]; exact hneg_mp.comp (reroot_mp SL m)
  have hcore : ∀ J : ℝ, 0 ≤ J →
      Measure.map (toPeakEnd SL)
        (μP.restrict { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ (J = 0 ∨ J ≤ pairHeight (SL.H p.1) p.2) }) =
      μP.restrict { q | 0 < q.2 ∧ (J = 0 ∨ J ≤ q.2) ∧
        ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } := fun J _ => by
    ext A hA
    rw [Measure.map_apply (measurable_toPeakEnd SL) hA,
      Measure.restrict_apply (hA.preimage (measurable_toPeakEnd SL)), Measure.restrict_apply hA]
    let Dom : Set (LiftState Torus × ℝ) :=
      { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ (J = 0 ∨ J ≤ pairHeight (SL.H p.1) p.2) }
    let Cod : Set (LiftState Torus × ℝ) :=
      { q | 0 < q.2 ∧ (J = 0 ∨ J ≤ q.2) ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 }
    let f (m : ℕ) (p : LiftState Torus × ℝ) : LiftState Torus × ℝ :=
      (liftShiftZ (m : ℤ) p.1, SL.H p.1 (m : ℤ) - p.2)
    have hP_m : ∀ m : ℕ, MeasurableSet (toPeakEnd SL ⁻¹' A ∩ Dom ∩ { p | pairPeakIdx (SL.H p.1) p.1.2.2 p.2 = m }) :=
      fun m => ((hA.preimage (measurable_toPeakEnd SL)).inter
        ((measurableSet_le measurable_const (measurable_pairLag SL)).inter
          ((MeasurableSet.const _).union (measurableSet_le measurable_const (measurable_pairHeight SL))))).inter
        (measurable_pairPeakIdx SL (measurableSet_singleton m))
    have hQ_m : ∀ m : ℕ, MeasurableSet (A ∩ Cod ∩ { q | firstDropSide (SL.H q.1) (-1) q.2 = m }) :=
      fun m => (hA.inter ((measurableSet_lt measurable_const measurable_snd).inter
        (((MeasurableSet.const _).union (measurableSet_le measurable_const measurable_snd)).inter
          (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
            ((measurable_peakPersist SL).comp measurable_fst))))).inter
        (measurable_firstDropSide SL (-1) (measurableSet_singleton m))
    rw [show toPeakEnd SL ⁻¹' A ∩ Dom = ⋃ m : ℕ, (toPeakEnd SL ⁻¹' A ∩ Dom ∩ { p | pairPeakIdx (SL.H p.1) p.1.2.2 p.2 = m }) by
          ext p; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]; exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩,
      show A ∩ Cod = ⋃ m : ℕ, (A ∩ Cod ∩ { q | firstDropSide (SL.H q.1) (-1) q.2 = m }) by
          ext q; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]; exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩,
      measure_iUnion (f := fun m : ℕ => toPeakEnd SL ⁻¹' A ∩ Dom ∩ {p | pairPeakIdx (SL.H p.1) p.1.2.2 p.2 = m})
        (fun _ _ hne => disjoint_left.mpr fun _ h1 h2 => hne (h1.2.symm.trans h2.2)) hP_m,
      measure_iUnion (f := fun m : ℕ => A ∩ Cod ∩ {q | firstDropSide (SL.H q.1) (-1) q.2 = m})
        (fun _ _ hne => disjoint_left.mpr fun _ h1 h2 => hne (h1.2.symm.trans h2.2)) hQ_m]
    refine tsum_congr fun m => ?_
    rw [← (hneg_reroot_mp (m : ℤ)).measure_preimage (hQ_m m).nullMeasurableSet]
    refine measure_congr ?_
    have hgood_p : ∀ᵐ p ∂μP, Function.Injective p.1.2.2 ∧ (∀ t : ℤ, SL.H (f m p).1 t ≠ -(f m p).2) := by
      have h2 : ∀ᵐ q ∂μP, ∀ t : ℤ, SL.H q.1 t ≠ -q.2 := by
        rw [ae_iff]; simpa only [not_forall, not_not] using hnull_tie
      exact (ae_iff.mpr hnull_inj).and ((hneg_reroot_mp (m : ℤ)).quasiMeasurePreserving.ae h2)
    filter_upwards [hgood_p] with p ⟨hrp, hnotie⟩
    constructor
    · rintro ⟨⟨hpA, hlag, hJ⟩, hpk_m⟩
      have hspec := toPeakEnd_spec SL hrp hlag
      have hfm : f m p = toPeakEnd SL p := by dsimp only [f, toPeakEnd]; rw [hpk_m]
      change f m p ∈ A ∩ Cod ∩ { q | firstDropSide (SL.H q.1) (-1) q.2 = m }
      rw [hfm]
      refine ⟨⟨hpA, hspec.1, ?_, hspec.2.2.1⟩, hspec.2.2.2.1.trans hpk_m⟩
      rcases hJ with rfl | hJ'
      · exact Or.inl rfl
      · exact Or.inr (hspec.2.1.symm ▸ hJ')
    · rintro ⟨⟨hqA, hq0, hqJ, hqlt⟩, hdrop_m⟩
      have hrq : Function.Injective (f m p).1.2.2 := fun t₁ t₂ h => by have := hrp h; omega
      have hspec := fromPeakEnd_spec SL hrq hnotie hq0 hqlt
      have hfrom_eq : fromPeakEnd SL (f m p) = p := by
        dsimp only [fromPeakEnd]; rw [hdrop_m]; dsimp only [f]
        refine Prod.ext (by rw [liftShiftZ_add, neg_add_cancel, liftShiftZ_zero])
          (by rw [H_shiftZ, neg_add_cancel, SL.H_zero]; ring)
      have hlag : 2 ≤ pairLag (SL.H p.1) p.2 := by
        have heq := (pairLag_eq_iff hspec.2.2.1.1).mpr hspec.2.2.1
        rw [hfrom_eq] at heq; have := hspec.2.2.1.1; omega
      have hpk_m : pairPeakIdx (SL.H p.1) p.1.2.2 p.2 = m := by
        have h1 := hspec.2.2.2.1; rw [hfrom_eq] at h1; exact h1.trans hdrop_m
      have hfm : toPeakEnd SL p = f m p := by dsimp only [toPeakEnd, f]; rw [hpk_m]
      refine ⟨⟨by rwa [mem_preimage, hfm], hlag, ?_⟩, hpk_m⟩
      rcases hqJ with rfl | hqJ'
      · exact Or.inl rfl
      · right; have hht := hspec.2.2.2.2.1; rw [hfrom_eq] at hht; exact hht.symm ▸ hqJ'
  have h1 : Measure.map (toPeakEnd SL) (pairMeas SL) =
      μP.restrict { q | 0 < q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } := by
    simpa [pairMeas] using hcore 0 le_rfl
  refine ⟨h1, fun J hJ => ?_, ?_⟩
  · have hc := hcore J hJ.le
    have hL : { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧
        (J = 0 ∨ J ≤ pairHeight (SL.H p.1) p.2) } =
        { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } := by ext p; simp [hJ.ne']
    have hR : { q : LiftState Torus × ℝ | 0 < q.2 ∧ (J = 0 ∨ J ≤ q.2) ∧
        ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } =
        { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } := by
      ext q; simp only [mem_ofPred_eq, hJ.ne', false_or]
      exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨lt_of_lt_of_le hJ h2, h2, h3⟩⟩
    rw [hL, hR] at hc; exact hc
  · have huniv := congr_arg (fun μ : Measure (LiftState Torus × ℝ) => μ univ) h1
    rw [Measure.map_apply (measurable_toPeakEnd SL) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at huniv
    have hm : MeasurableSet { q : LiftState Torus × ℝ | 0 < q.2 ∧
        ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
          ((measurable_peakPersist SL).comp measurable_fst))
    rw [Measure.prod_apply hm] at huniv
    rw [huniv]
    refine lintegral_congr fun x => ?_
    cases hP : peakPersist (SL.H x) x.2.2 with
    | top =>
      rw [show Prod.mk x ⁻¹' { q : LiftState Torus × ℝ | 0 < q.2 ∧
          ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } = Ioi (0 : ℝ) by
        ext u; simp [hP, ENNReal.ofReal_lt_top], Real.volume_Ioi]
    | coe a =>
      rw [show Prod.mk x ⁻¹' { q : LiftState Torus × ℝ | 0 < q.2 ∧
          ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } = Ioo (0 : ℝ) (a : ℝ) by
        ext u; simp only [mem_preimage, mem_ofPred_eq, mem_Ioo, hP]
        exact ⟨fun ⟨hu, hlt⟩ => ⟨hu, by rwa [← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le] at hlt⟩,
          fun ⟨hu, hlt⟩ => ⟨hu, by rwa [← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le]⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]

end SmallParameterStandardMap.TwoPeak.R18
