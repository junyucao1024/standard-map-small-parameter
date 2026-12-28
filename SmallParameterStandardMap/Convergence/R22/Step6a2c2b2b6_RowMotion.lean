module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b5_WindowTransfer

@[expose] public section

/-!
# R22 Step 6a2c2b2b6. Exact row motion for arbitrary matched orbits
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}


variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}
 {K : ℕ}

open AnchorExtZData

/-- The displacement at the peak is the prescribed straight motion. -/
lemma AnchorExtZData.peak_ev {anc : AnchorArcData T deg M_idx ω idx isP}
    (E : AnchorExtZData T deg M_idx ω idx isP anc K) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 →
      let J := inwardDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd (anc.EA.armLen n)
      E.orbitU n s J = (s:ℂ) • ofReal2
        (centralVel (F.sec (anc.EA.S.ks n)).returnDeriv (anc.EA.S.orb n) (anc.EA.H n)
          J (anc.EA.v_J n) (anc.EA.d_J n) J) := by
  filter_upwards [anc.harm_full 4 (by norm_num)] with n hn s hs
  dsimp only
  rw [E.orbitU_nat]
  exact hn.1 s (by simpa [Metric.mem_ball])

lemma chartDate_peak {o J : ℤ} {f : Bool} (ho : if f then o < J else J < o) :
    inwardDate o f (J-o).natAbs = J := by
  cases f <;> simp only [inwardDate,Bool.false_eq_true,↓reduceIte] at ho ⊢ <;> omega

/-- The whole window fits between the extended outer endpoint and the peak. -/
lemma signed_window_dates {o J a : ℤ} {f : Bool} {K : ℕ}
    (ho : if f then o < a ∧ a < J else J < a ∧ a < o)
    (hK : K ≤ (J-o).natAbs) :
    let w := chartDate o f (-(K:ℤ))
    let I := Set.Icc (min J w) (max J w)
    o ∈ I ∧ a ∈ I ∧ (if f then o < a else a < o) ∧
    (∀ i ∈ I, -(K:ℤ) ≤ chartIndex o f i ∧ chartIndex o f i ≤ ((J-o).natAbs:ℤ)) ∧
    (∀ j : ℤ, |j| ≤ (K:ℤ) → chartDate o f j ∈ I) := by
  dsimp only
  have hp : (if f then o < J else J < o) := by cases f <;> simp at ho ⊢ <;> omega
  have he : chartDate o f ((J-o).natAbs:ℤ) = J := chartDate_peak hp
  let w := chartDate o f (-(K:ℤ))
  let I := Set.Icc (min J w) (max J w)
  have ha : o ∈ I ∧ a ∈ I ∧ (if f then o < a else a < o) := by
    cases f <;> simp [I,w,chartDate] at ho ⊢ <;> omega
  refine ⟨ha.1,ha.2.1,ha.2.2,?_,?_⟩
  · intro i hi
    apply chartIndex_mem (by omega)
    rwa [he,min_comm,max_comm]
  intro j hj
  have hb := abs_le.mp hj
  change chartDate o f j ∈ I
  by_cases hj' : j < 0
  · exact chartDate_mem ha.1 (show chartDate o f (-(K:ℤ)) ∈ I from
      ⟨min_le_right _ _,le_max_right _ _⟩) ⟨by omega,by omega⟩
  exact chartDate_mem ha.1 (show chartDate o f ((J-o).natAbs:ℤ) ∈ I by
    rw [he]; exact ⟨min_le_left _ _,le_max_left _ _⟩) ⟨by omega,by omega⟩

def rowPeakInput (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (idx n : ℕ) : ℝ × ℝ :=
  let J := T.dateP n (idx+1) 0 ω
  centralVel (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n (idx+1) 0 ω)
    (fun t => T.mainH n (idx+1) 0 ω t + T.x_off n ω) J (T.axisP n ω)
    (det2 (T.mainVec n (idx+1) 0 ω J) (T.axisP n ω)) J

/-- Matched values and derivatives at all signed exterior dates of the row. -/
def RowExactAt {anc : AnchorArcData T deg M_idx ω idx true}
    (E : AnchorExtZData T deg M_idx ω idx true anc K) (n : ℕ) (orb : ℤ → Torus) (s : ℝ) : Prop :=
  let k := ks (T.sub n)
  let orb₀ := T.mainOrb n (idx+1) 0 ω
  let o := T.extP_x n (idx+1) 0 ω
  let a := T.extP_X n (idx+1) 0 ω
  (∀ j : ℤ, |j| ≤ (K:ℤ) →
    let i := chartDate o T.pOnLeft j
    LiftMatch F k (orb₀ i) (orb i) (E.u_ext_Z n j s) 0 ∧
    E.M_tr_Z n j s = transferMat (F.sec k).returnDeriv orb i o) ∧
  (∀ w, anc.L_ao n s w = matAppComplex (transferMat (F.sec k).returnDeriv orb a o) w)

set_option maxHeartbeats 1200000 in
theorem eventually_row_exact_of_bound
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (anc : AnchorArcData T deg M_idx ω idx true)
    (E : AnchorExtZData T deg M_idx ω idx true anc K)
    (W : ℕ → ℝ) (hW : ∀ j, 0 < W j) :
    ∀ᶠ n in atTop,
      let k := ks (T.sub n)
      let orb₀ := T.mainOrb n (idx+1) 0 ω
      let J := T.dateP n (idx+1) 0 ω
      let o := T.extP_x n (idx+1) 0 ω
      ∀ {orb h e}, IsConsistentSectionOrbit F k orb h e →
      (∀ i, (F.sec k).stepBound (orb i) ≤ W (i-o).natAbs) →
      ∀ s : ℝ, |s| ≤ 7/2 →
      LiftMatch F k (orb₀ J) (orb J) ((s:ℂ) • ofReal2 (rowPeakInput T ω idx n)) 0 →
      RowExactAt E n orb s := by
  obtain ⟨_,_,N,_,_,hlaw⟩ := hω.array_laws
  obtain ⟨M₀,C₁,hR⟩ := eventually_liftRules F hSplit hC hks_pos hks_lim hDp hDm
  filter_upwards [eventually_ge_atTop N,T.strictMono_sub.tendsto_atTop.eventually hR,
    E.match_transfers hSplit hC hω hi W hW, E.peak_ev, anc.EA.harmLen_top.eventually
      (eventually_ge_atTop K)] with n hn R hm hp hK
  let r := idx+1
  let J := T.dateP n r 0 ω
  let o := T.extP_x n r 0 ω
  let a := T.extP_X n r 0 ω
  let k := ks (T.sub n)
  let orb₀ := T.mainOrb n r 0 ω
  let w := chartDate o T.pOnLeft (-(K:ℤ))
  let lo := min J w
  let hi' := max J w
  have hz := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hi 0 (Nat.zero_le _)
  have hc₀ := hz.1
  have hord : if T.pOnLeft then o < a ∧ a < J else J < a ∧ a < o := by
    have h := hz.2.2.1
    dsimp only [o,a,J]
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hf | hf <;>
      simp only [hf,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega
  rw [anc.hEA_ks,anc.hEA_orb,anc.hEA_o,anc.hEA_fwd,anc.hEA_arm] at hm
  rw [anc.hEA_ks,anc.hEA_orb,anc.hEA_o,anc.hEA_fwd,anc.hEA_arm,anc.hEA_H,anc.hEA_v,anc.hEA_d] at hp
  rw [anc.hEA_arm] at hK
  change K ≤ (J-o).natAbs at hK
  obtain ⟨ho,ha,hoa,hwin,hd⟩ := signed_window_dates hord hK
  dsimp only
  intro orb h e hc hsb s hs he
  have hJ := chartDate_peak (o := o) (J := J) (f := T.pOnLeft) (by
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hf | hf <;>
      simp only [hf,Bool.false_eq_true,↓reduceIte] at hord ⊢ <;> omega)
  have hpeak : E.orbitU n s J = (s:ℂ) • ofReal2 (rowPeakInput T ω idx n) := by
    have ht := hp s (by linarith)
    change E.orbitU n s (inwardDate o T.pOnLeft (J-o).natAbs) =
      (s:ℂ) • ofReal2 (centralVel (F.sec k).returnDeriv orb₀ (fun t => T.mainH n r 0 ω t + T.x_off n ω)
        (inwardDate o T.pOnLeft (J-o).natAbs) (T.axisP n ω)
        (det2 (T.mainVec n r 0 ω J) (T.axisP n ω)) (inwardDate o T.pOnLeft (J-o).natAbs)) at ht
    rw [hJ] at ht
    exact ht
  have h₁ : lo ≤ J := min_le_left _ _
  have h₂ : J ≤ hi' := le_max_left _ _
  have htr := hm R hc hsb h₁ h₂ ho ha hoa hwin s hs (fun _ => 0) (fun _ _ => ⟨rfl,rfl⟩)
    (fun i _ _ => ⟨(centeredSectionLiftStep_zero F k (orb i)).symm,
      SmallWindowStep.zero (hc₀.2 i).2.2.2.2.2.2.1 (hc.2 i).2.2.2.2.2.2.1⟩)
    (by rw [hpeak]; exact he) (WindowTransfer.centered R hc 0 lo hi')
  have hdet : ∀ i, ((F.sec k).returnDeriv (orb i)).det = 1 := fun i => (hc.2 i).2.2.2.1
  have hid : ∀ i, transferMat (F.sec k).returnDeriv orb 0 o *
      (transferMat (F.sec k).returnDeriv orb 0 i)⁻¹ = transferMat (F.sec k).returnDeriv orb i o := by
    intro i
    rw [transferMat_inv hdet,transferMat_comp hdet]
  constructor
  · intro j hj
    obtain ⟨hl,hm'⟩ := htr.1 j hj (hd j hj)
    exact ⟨hl,hm'.trans (hid _)⟩
  intro v
  exact (htr.2.1 v).trans (congrArg (fun M => matAppComplex M v) (hid a))

theorem eventually_row_exact_motion
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (anc : AnchorArcData T deg M_idx ω idx true)
    (E : AnchorExtZData T deg M_idx ω idx true anc K)
    (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ n in atTop,
      let k := ks (T.sub n)
      let orb₀ := T.mainOrb n (idx+1) 0 ω
      let J := T.dateP n (idx+1) 0 ω
      let o := T.extP_x n (idx+1) 0 ω
      ∀ {orb h e}, IsConsistentSectionOrbit F k orb h e →
      (∀ i, (F.sec k).stepBound (orb i) ≤ B * (2 + ((i-o).natAbs:ℝ)) ^ B) →
      ∀ s : ℝ, |s| ≤ 7/2 →
      LiftMatch F k (orb₀ J) (orb J) ((s:ℂ) • ofReal2 (rowPeakInput T ω idx n)) 0 →
      RowExactAt E n orb s := by
  have hb : 0 < B := by linarith
  exact eventually_row_exact_of_bound hSplit hC hks_pos hks_lim hDp hDm hω hi anc E
    (fun j => B * (2+(j:ℝ))^B) (by intro j; positivity)
