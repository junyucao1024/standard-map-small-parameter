module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b2a2_SinglePeakProps
public import SmallParameterStandardMap.TwoPeak.R18.Step9cPath1_Defs

@[expose] public section

/-!
# R18 Step 9c. Exterior limits and the arm from a side peak

We use the lower pair's left root for the block estimates and the valley root for
comparing two orbits. The latter gives a common date for the moved peak. The
convergence of end records controls every fixed window at an exterior, including
the height at a bounded shift of that exterior.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped Topology

noncomputable section

namespace ExteriorShift

/-- Coordinates in the end record on the selected temporal side. -/
def side (left : Bool) (e : EndRecSpace) : KLimPath × I1 :=
  if left then e.1 else e.2

abbrev level (left : Bool) (e : EndRecSpace) := unsquashReal ((side left e).2 : ℝ)

variable {D_plus D_minus C₁ C : ℝ} {hC : 0 < C}

lemma crossing_eq (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (left : Bool) (e : EndRecSpace) :
    endCrossing hDp hDm hC left e =
      limInwardCrossing hDp hDm hC left (side left e).1 (level left e) := by
  cases left <;> rfl

lemma crossing_props (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hRP : RegularProfilesProp) {e : EndRecSpace} (he : e ∈ GoodEndRecSet D_plus D_minus C₁ hC)
    (left : Bool) :
    let w := (side left e).1
    let X := limInwardCrossing hDp hDm hC left w (level left e)
    w ∈ GoodLim D_plus D_minus C₁ hC ∧
    (∃ χ, IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) ∧
    X.E = limInwardVec left w (level left e) ∧
    Nonempty (CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (radianTorusLift X.point.2) X.E X.Y X.label.multiplier) := by
  obtain ⟨hL, eL, hR, eR, cL, cR⟩ := goodEndRec_crossing_props hDp hDm hC hRP he
  cases left
  · exact ⟨he.2.2.2.2.2.2.1, hR, eR, cR⟩
  · exact ⟨he.2.2.1, hL, eL, cL⟩

variable {d_plus d_minus h_mult b : ℝ → ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
  {M₀ M_area C₂ k lam C_B C_T d_shape W L_cut : ℝ}

section SingleStage

variable {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k}
  {SL : SectionStationaryLift h_mult b C F C₂ k} {q : LiftState Torus × ℝ}
  (P : PathOffset SD SL q lam C_B C_T d_shape W L_cut)

include P in
lemma base_eq (left : Bool) (i : ℤ) :
    let j := pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2
    (if left then 0 else (j : ℤ)) + i - (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) =
      lowerEndDate SL left q + i := by
  intro j
  have hlag : j = _ := P.hlag
  cases left <;> simp only [lowerEndDate, Bool.false_eq_true, ↓reduceIte] <;> omega

include P in
lemma peak_height_ge (hinj : Function.Injective q.1.2.2) :
    let p := lowerPairMap SL q
    q.2 ≤ SL.H p.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ) - p.2 := by
  intro p
  let l := firstDropSide (SL.H q.1) (-1) q.2
  let j := pairLag (SL.H p.1) p.2
  have hl : 1 ≤ l := by
    have h := (P.hpk (-1) (.inl rfl)).2.2.2.1
    simp only [↓reduceIte] at h
    exact Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt h)
  have hj : l < j := by
    have h := P.hpk 1 (.inr rfl)
    exact lt_trans (by simpa only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] using h.2.2.2.1)
      h.2.2.1
  have hr : Function.Injective p.1.2.2 := by
    intro s t hst
    exact add_right_cancel (hinj (show q.1.2.2 (s + -(l : ℤ)) = q.1.2.2 (t + -(l : ℤ)) from hst))
  have hge := lexMaxIdx_H_ge (H := SL.H p.1) hr 1 (j - 2) (l - 1) (by omega)
  have ht : (1 : ℤ) + ((l - 1 : ℕ) : ℤ) = l := by omega
  have hp : (1 : ℤ) + (lexMaxIdx (SL.H p.1) p.1.2.2 1 (j - 2) : ℤ) =
      (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ) := by
    simp only [pairPeakIdx, show 2 ≤ pairLag (SL.H p.1) p.2 from (by omega : 2 ≤ j),
      ↓reduceIte, Nat.cast_add, Nat.cast_one, j]
  rw [ht, hp] at hge
  have hval : SL.H p.1 (l : ℤ) - p.2 = q.2 := by
    rw [lowerPairMap_H_sub, show (l : ℤ) - (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) = 0 from sub_self _,
      SL.H_zero, zero_add]
  exact hval.ge.trans (sub_le_sub_right hge _)

end SingleStage

/-- Limits around an exterior, in the original valley coordinates. -/
structure Window {kseq : ℕ → ℝ} (SL : ∀ n, SectionStationaryLift h_mult b C F C₂ (kseq n))
    (x : ℕ → LiftState Torus) (Y : ℕ → ℝ) (D_plus D_minus C₁ : ℝ)
    (left : Bool) (e : EndRecSpace) : Prop where
  fast : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (kseq n)
    ((x n).1 (lowerEndDate (SL n) left (x n, Y n) + i))) atTop (𝓝 (limX (side left e).1 i))
  height : ∀ i : ℤ, Tendsto (fun n =>
    (SL n).H (x n) (lowerEndDate (SL n) left (x n, Y n) + i) + Y n) atTop
      (𝓝 (limH D_plus D_minus C₁ (side left e).1 i - level left e))
  vec : ∀ i : ℤ, Tendsto (fun n =>
    (x n).2.1 (lowerEndDate (SL n) left (x n, Y n) + i)) atTop (𝓝 (limE (side left e).1 i))

namespace Window

variable {kseq : ℕ → ℝ} {SL : ∀ n, SectionStationaryLift h_mult b C F C₂ (kseq n)}
  {x : ℕ → LiftState Torus} {Y : ℕ → ℝ} {left : Bool} {e : EndRecSpace}
  (hw : Window SL x Y D_plus D_minus C₁ left e)

include hw

lemma end_vec :
    Tendsto (fun n => let o := lowerEndDate (SL n) left (x n, Y n)
      Real.exp ((SL n).H (x n) o + Y n) • (x n).2.1 o) atTop
      (𝓝 (Real.exp (-level left e) • limE (side left e).1 0)) := by
  simpa only [add_zero, limH_zero, zero_sub] using (hw.height 0).rexp.smul (hw.vec 0)

/-- Uniform height bound on all integer dates within a fixed distance from the end. -/
lemma height_bound (R : ℕ) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ i : ℤ,
      |i - lowerEndDate (SL n) left (x n, Y n)| ≤ (R : ℤ) → |(SL n).H (x n) i + Y n| ≤ B := by
  let s := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let g (i : ℤ) := |limH D_plus D_minus C₁ (side left e).1 i - level left e|
  have hs : s.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨j, _, hj⟩ := s.exists_max_image g hs
  refine ⟨g j + 1, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ i ∈ s,
      |(SL n).H (x n) (lowerEndDate (SL n) left (x n, Y n) + i) + Y n| ≤ g j + 1 :=
    (eventually_all_finset s).mpr fun i hi => (hw.height i).abs.eventually
      (ge_mem_nhds ((hj i hi).trans_lt (lt_add_one (g j))))
  filter_upwards [hall] with n hn
  intro i hi
  simpa only [add_sub_cancel] using hn _ (Finset.mem_Icc.mpr (abs_le.mp hi))

/-- A peak whose depth goes to infinity recedes from either end of the pair. -/
lemma far {J : ℕ → ℤ} (hΔ : Tendsto (fun n => (SL n).H (x n) (J n) + Y n) atTop atTop) :
    Tendsto (fun n => (J n - lowerEndDate (SL n) left (x n, Y n)).natAbs) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  obtain ⟨B, hB⟩ := hw.height_bound R
  filter_upwards [hB, hΔ.eventually (eventually_gt_atTop B)] with n hn hgt
  by_contra hlt
  exact hgt.not_ge ((le_abs_self _).trans (hn (J n) (by rw [abs_le]; omega)))

/-- Use a single integer bound for the date difference and both heights on this path. -/
lemma shifted_heights {o : ℕ → ℤ}
    (hb : ∃ R : ℕ, ∀ᶠ n in atTop, |lowerEndDate (SL n) left (x n, Y n) - o n| ≤ (R : ℤ)) :
    ∃ R : ℕ, ∀ᶠ n in atTop,
      |lowerEndDate (SL n) left (x n, Y n) - o n| ≤ (R : ℤ) ∧
      |(SL n).H (x n) (lowerEndDate (SL n) left (x n, Y n)) + Y n| ≤ (R : ℝ) ∧
      |(SL n).H (x n) (o n) + Y n| ≤ (R : ℝ) := by
  obtain ⟨R, hR⟩ := hb
  obtain ⟨B, hB⟩ := hw.height_bound R
  obtain ⟨K, hK⟩ := exists_nat_ge B
  have hBK : B ≤ ((max R K : ℕ) : ℝ) := hK.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨max R K, ?_⟩
  filter_upwards [hR, hB] with n hn hbound
  exact ⟨hn.trans (Int.ofNat_le.mpr (le_max_left _ _)),
    (hbound _ (by simp)).trans hBK,
    (hbound _ (by rw [abs_sub_comm]; exact hn)).trans hBK⟩

end Window

section Sequence

variable {ks : ℕ → ℝ} {ℓ : ℝ}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {σ : ℕ → ℕ} {x : ℕ → LiftState Torus} {Y : ℕ → ℝ} {e : EndRecSpace}

/-- A diverging offset places the lower pair in the high excursion regime. -/
lemma window_of_stageEndRec
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hσ : StrictMono σ) (hY : Tendsto Y atTop atTop)
    (P : ∀ n, PathOffset (SD_all (σ n)) (L.SL (σ n)) (x n, Y n) lam C_B C_T d_shape W L_cut)
    (hinj : ∀ n, Function.Injective (x n).2.2)
    (he : e ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (htend : Tendsto (fun n => stageEndRec L σ n
      (lowerPairMap (L.SL (σ n)) (x n, Y n))) atTop (𝓝 e))
    (left : Bool) :
    Window (fun n => L.SL (σ n)) x Y D_plus D_minus L.C₁ left e := by
  let p (n : ℕ) := lowerPairMap (L.SL (σ n)) (x n, Y n)
  have hcons : ∀ n, IsConsistentSectionOrbit F (ks (L.sub (σ n))) (p n).1.1
      ((L.SL (σ n)).H (p n).1) (p n).1.2.1 := fun n =>
    BaseGoodPairSet.hcons (P n).hbase.choose_spec.2
  obtain ⟨hfL, hhL, hvL, _, hfR, hhR, hvR, _⟩ := stage_end_tendsto_of_goodEndRec
    hks_pos hks_lim hDp_lim hDm_lim L hσ hY strictMono_id (p := p)
    hcons (fun n => peak_height_ge (P n) (hinj n)) he htend
  let base (n : ℕ) : ℤ :=
    if left then 0 else (pairLag ((L.SL (σ n)).H (p n).1) (p n).2 : ℤ)
  have hdate (n : ℕ) (i : ℤ) :
      base n + i + -(firstDropSide ((L.SL (σ n)).H (x n)) (-1) (Y n) : ℤ) =
        lowerEndDate (L.SL (σ n)) left (x n, Y n) + i := base_eq (P n) left i
  constructor
  · intro i
    have hh : Tendsto (fun n => fastLiftOf h_mult F (ks (L.sub (σ n))) ((p n).1.1 (base n + i)))
        atTop (𝓝 (limX (side left e).1 i)) := by
      cases left
      · exact hfR i
      · simp only [base, ↓reduceIte, zero_add]; exact hfL i
    exact hh.congr fun n => congrArg (fastLiftOf h_mult F _) (congrArg (x n).1 (hdate n i))
  · intro i
    have hh : Tendsto (fun n => (L.SL (σ n)).H (p n).1 (base n + i) - (p n).2) atTop
        (𝓝 (limH D_plus D_minus L.C₁ (side left e).1 i - level left e)) := by
      cases left
      · exact hhR i
      · simp only [base, ↓reduceIte, zero_add]; exact hhL i
    exact hh.congr fun n => (lowerPairMap_H_sub _ _ _).trans
      (congrArg (fun t => (L.SL (σ n)).H (x n) t + Y n) (hdate n i))
  · intro i
    have hh : Tendsto (fun n => (p n).1.2.1 (base n + i)) atTop
        (𝓝 (limE (side left e).1 i)) := by
      cases left
      · exact hvR i
      · simp only [base, ↓reduceIte, zero_add]; exact hvL i
    exact hh.congr fun n => congrArg (x n).2.1 (hdate n i)

end Sequence

end ExteriorShift

end

end SmallParameterStandardMap.TwoPeak.R18
