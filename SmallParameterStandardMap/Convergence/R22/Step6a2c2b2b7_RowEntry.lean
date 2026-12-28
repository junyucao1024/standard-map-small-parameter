module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b6_RowMotion

@[expose] public section

/-!
# R22 Step 6a2c2b2b7. Exterior states of the entries and exact row witnesses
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
 {K m : ℕ}

open AnchorExtZData

/-- Choose a sequence of witnesses to an eventual assertion. -/
lemma choose_eventual {α : Type*} [Nonempty α] {p : ℕ → α → Prop}
    (hp : ∀ᶠ n in atTop, ∃ a, p n a) : ∃ f : ℕ → α, ∀ᶠ n in atTop, p n (f n) := by
  let f (n : ℕ) := if h : ∃ a, p n a then h.choose else Classical.arbitrary α
  refine ⟨f,?_⟩
  filter_upwards [hp] with n hn
  unfold f
  rw [dite_eq_left hn]
  exact hn.choose_spec

/-- The physical fast state in the two possible readings of the exterior. -/
def entryAngles (f : Bool) (y : ℝ × ℝ) : ℝ × ℝ :=
  (if f then y.1 else -y.2, if f then y.2 else -y.1)

lemma entryAngles_displacement (s : ℝ) (f : Bool) (x y : ℝ × ℝ) :
    matApp (inwardFrame s f) (y - (if f then x else matApp reversalFrame x)) =
      matApp (actionFrame s) ((entryAngles f y).1 - x.1,(entryAngles f y).2 - x.2) := by
  cases f
  · simp only [inwardFrame,Bool.false_eq_true,↓reduceIte,matApp_mul_eq]
    congr 1
    ext <;> simp [entryAngles,matApp,reversalFrame] <;> ring
  · rfl

/-- Sheet, action and the two fast angles at the anchor's outer date. -/
structure EntryFastState (anc : AnchorArcData T deg M_idx ω idx isP) (z : ℕ → Torus)
    (t : ℝ) : Prop where
  sheet : ∀ᶠ n in atTop, (F.sec (ks (T.sub n))).sheet (z n) = anc.EA.S.i₀
  action : Tendsto (fun n => (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) (z n))
    atTop (𝓝 anc.EA.S.s₀)
  angleQ : Tendsto (fun n =>
    let k := ks (T.sub n)
    let s := (F.sec k).action (h_mult k) (z n)
    ((2 * Real.pi * (F.phaseLift k (z n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
    atTop (𝓝 ((entryAngles anc.EA.S.inwardFwd (anc.EA.C_canon.Γ 0 t)).1 : RadianCircle))
  angleP : Tendsto (fun n =>
    let k := ks (T.sub n)
    let s := (F.sec k).action (h_mult k) (z n)
    let q := 2 * Real.pi * (F.phaseLift k (z n) + if s < 0 then (1 / 2 : ℝ) else 0)
    ((q - 2 * Real.pi * F.delay k ((F.sec k).sheet (z n)) ((F.sec k).energy (z n)) : ℝ) :
      RadianCircle)) atTop (𝓝 ((entryAngles anc.EA.S.inwardFwd (anc.EA.C_canon.Γ 0 t)).2 : RadianCircle))

lemma AnchorExtZData.eval_at_sample {anc : AnchorArcData T deg M_idx ω idx isP}
    (E : AnchorExtZData T deg M_idx ω idx isP anc K) {t : ℕ → ℝ} {t₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) (ht₀ : |t₀| < 3) :
    let S := anc.EA.S
    let y := entryAngles S.inwardFwd (anc.EA.C_canon.Γ 0 t₀)
    Tendsto (fun n => rePair (E.u_ext_Z n 0 (t n))) atTop
      (𝓝 (matApp (actionFrame S.s₀) (y.1-S.q₀,y.2-S.p₀))) := by
  have hm : Tendsto t atTop (𝓝[Set.Icc (-(7/2:ℝ)) (7/2)] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
      (ht.eventually (Icc_mem_nhds (by linarith [(abs_lt.mp ht₀).1]) (by linarith [(abs_lt.mp ht₀).2])))
  have hu := E.hu_eval_unif 0 (by simp)
  have hγ := (anc.EA.C_canon.analytic 0 t₀ trivial).continuousAt
  let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
  have hh : ContinuousAt (fun t => matApp B (anc.EA.C_canon.Γ 0 t - anc.EA.C_canon.Γ 0 0)) t₀ := by
    unfold matApp
    fun_prop
  have h := hu.tendsto_comp hh.continuousWithinAt hm
  rw [anc.EA.C_canon.base,entryAngles_displacement] at h
  exact h

theorem entry_fast_state (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    {anc : AnchorArcData T deg M_idx ω idx isP}
    (E : AnchorExtZData T deg M_idx ω idx isP anc K) {t : ℕ → ℝ} {t₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) (ht₀ : |t₀| < 3) {z : ℕ → Torus} {u : ℕ → ℂ × ℂ}
    (hu : Tendsto (fun n => rePair (u n)) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, LiftMatch F (ks (T.sub n)) (anc.EA.S.orb n (anc.EA.S.o_ext n))
      (z n) (E.u_ext_Z n 0 (t n)) (u n)) :
    EntryFastState anc z t₀ := by
  let S := anc.EA.S
  let z₀ := fun n => S.orb n (S.o_ext n)
  have hm' : ∀ᶠ n in atTop, LiftMatch F (S.ks n) (z₀ n) (z n) (E.u_ext_Z n 0 (t n)) (u n) := by
    unfold z₀ S
    rw [anc.hEA_ks]
    exact hm
  obtain ⟨m,hm₁⟩ := choose_eventual (hm'.mono fun _ h => h.2)
  have hdisp := (E.eval_at_sample ht ht₀).sub hu
  rw [sub_zero] at hdisp
  let y := entryAngles S.inwardFwd (anc.EA.C_canon.Γ 0 t₀)
  have hd : Tendsto (fun n =>
      (F.phaseLift (S.ks n) (z n) + (m n : ℝ) - F.phaseLift (S.ks n) (z₀ n),
       (F.sec (S.ks n)).energy (z n) - (F.sec (S.ks n)).energy (z₀ n)))
      atTop (𝓝 (matApp (actionFrame S.s₀) (y.1 - S.q₀, y.2 - S.p₀))) := by
    refine hdisp.congr' ?_
    filter_upwards [hm₁] with n hn
    ext <;> simp only [rePair,Prod.fst_sub,Prod.snd_sub] <;> linarith [hn.1,hn.2]
  have hk := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := Ioi (0:ℝ)) _ S.hks_lim (Eventually.of_forall S.hks_pos)
  have h := shifted_fast_state_converges F S.hks_pos S.hks_lim (hk.eventually hSplit.pos_h)
    S.hh_lim (z₀ := z₀) (z := z) S.hs₀ S.hs₀_le S.hsh0 (hm'.mono fun _ h => h.1.symm)
    S.hs0 S.hq0 S.hp0 hd
  rw [add_sub_cancel,add_sub_cancel] at h
  unfold S at h
  rw [anc.hEA_ks] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

lemma row_position_lt (hω : GoodTwoPeakOmega T D_exc M_idx ω) (j : ℕ) :
    |T.t_pos j ω| < 3 :=
  abs_lt.mpr ⟨hω.intervals.2.2.2.1.trans_lt (hω.intervals.2.2.2.2.2.2.2 j).1,
    (hω.intervals.2.2.2.2.2.2.2 j).2.trans_le hω.intervals.2.2.2.2.2.1⟩

lemma col_position_lt (hω : GoodTwoPeakOmega T D_exc M_idx ω) (i : ℕ) :
    |T.s_pos i ω| < 3 :=
  abs_lt.mpr ⟨hω.intervals.1.trans_lt (hω.intervals.2.2.2.2.2.2.1 i).1,
    (hω.intervals.2.2.2.2.2.2.1 i).2.trans_le hω.intervals.2.2.1⟩


/-- Match of a prescribed peak move, with the integer turn taken from the array. -/
lemma peak_lift_of_displacement {z₀ z : Torus} {v : ℝ × ℝ} {H x d t : ℝ}
    (hs : (F.sec k).sheet z = (F.sec k).sheet z₀)
    (hm : ∃ m : ℤ, (F.phaseLift k z + (m:ℝ) - F.phaseLift k z₀,
        (F.sec k).energy z - (F.sec k).energy z₀) = (Real.exp (-H-x)*t/d) • v) :
    LiftMatch F k z₀ z ((t:ℂ) • ofReal2 ((Real.exp (-(H+x))/d) • v)) 0 := by
  obtain ⟨m,h⟩ := hm
  rw [neg_add,← sub_eq_add_neg]
  refine ⟨hs.symm,m,?_⟩
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [ofReal2,-Complex.ofReal_exp] at h₁ h₂ ⊢
  constructor
  · linear_combination -h₁
  · linear_combination -h₂

theorem row_peak_match (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (hm : m ≤ M_idx) :
    ∀ᶠ n in atTop,
      let J := T.dateP n (idx+1) 0 ω
      LiftMatch F (ks (T.sub n)) (T.mainOrb n (idx+1) 0 ω J) (T.mainOrb n (idx+1) m ω J)
        ((T.t_move n (idx+1) m ω:ℂ) • ofReal2 (rowPeakInput T ω idx n)) 0 := by
  obtain ⟨_,_,N,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := ((hlaw n hn).2.2.2.2.2.2.2.2.2 (idx+1) hi m hm).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only at h ⊢
  rw [← h.1] at h
  simp only [rowPeakInput,centralVel,transferMat_self,matApp_one]
  exact peak_lift_of_displacement h.2.1 h.2.2

lemma chartIndex_shift_le {o i : ℤ} {f : Bool} (hi : |i-o| ≤ (K:ℤ)) :
    |chartIndex o f i| ≤ (K:ℤ) := by
  cases f
  · simp only [chartIndex,Bool.false_eq_true,↓reduceIte,abs_sub_comm o i]
    exact hi
  exact hi

set_option maxHeartbeats 900000 in
theorem row_entry_motion
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (hm₁ : 1 ≤ m) (hm : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K) (anc : AnchorArcData T deg M_idx ω idx true)
    (E : AnchorExtZData T deg M_idx ω idx true anc K) :
    ∀ᶠ n in atTop,
      let o := T.extP_x n (idx+1) 0 ω
      let o' := T.extP_x n (idx+1) m ω
      RowExactAt E n (T.mainOrb n (idx+1) m ω) (T.t_move n (idx+1) m ω) ∧
        |chartIndex o T.pOnLeft o'| ≤ (K:ℤ) := by
  let B := hω.array_laws.choose
  obtain ⟨_,N,hB,_,hlaw⟩ := hω.array_laws.choose_spec
  have ht := (hω.moves _ hi m hm).2.1 hm₁
  have h₀ := (row_position_lt hω (m-1)).trans (by norm_num : (3:ℝ) < 7/2)
  filter_upwards [eventually_ge_atTop N,ht.abs.eventually (gt_mem_nhds h₀),
    main_step_bound hω hi hm, row_peak_match hω hi hm,
    eventually_row_exact_of_bound hSplit hC hks_pos hks_lim hDp hDm hω hi anc E
      (shiftBudget B K) (shiftBudget_pos hB K)] with n hn ht' hsb hp he
  have hz := (hlaw n hn).2.2.2.2.2.2.2.2.2 _ hi m hm
  have hs : |T.extP_x n (idx+1) m ω - T.extP_x n (idx+1) 0 ω| ≤ (K:ℤ) :=
    le_trans hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int.ofNat_le.mpr hK)
  exact ⟨he hz.1 (fun i => stepBound_le_shiftBudget hB hs (hsb i).1) _ ht'.le hp,
    chartIndex_shift_le hs⟩

theorem build_row_entry
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (hm₁ : 1 ≤ m) (hm : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K) (anc : AnchorArcData T deg M_idx ω idx true)
    (E : AnchorExtZData T deg M_idx ω idx true anc K) :
    Nonempty (EntryExteriorMatch T deg M_idx ω idx true anc K E m) := by
  have h := row_entry_motion hSplit hC hks_pos hks_lim hDp hDm hω hi hm₁ hm hK anc E
  let z := fun n => T.mainOrb n (idx+1) m ω (anc.EA.S.o_ext n)
  have hstate := entry_fast_state hSplit E ((hω.moves _ hi m hm).2.1 hm₁)
    (row_position_lt hω _) (z := z) (u := fun _ => 0) tendsto_const_nhds (by
      filter_upwards [h] with n hn
      have he := (hn.1.1 0 (by simp)).1
      unfold z
      rw [anc.hEA_orb,anc.hEA_o]
      rw [chartDate_base] at he
      exact he)
  refine ⟨{ hsh_0 := hstate.sheet, hs_0 := hstate.action, hq_0 := hstate.angleQ, hp_0 := hstate.angleP
            C_Q := 1, hCQ1 := le_rfl
            Φ_Q := fun _ _ => id
            DΦ_Q := fun _ _ _ => 1
            p₀_Q := fun _ => 0
            δ_Q := fun _ => 1
            hP_exact := ?_
            hQ_exact := fun h => by cases h }⟩
  intro _
  filter_upwards [h] with n hn
  have ht := (hn.1.1 _ hn.2).2
  rw [chartDate_index] at ht
  dsimp only
  rw [anc.hEA_fwd]
  exact ⟨ht,hn.1.2⟩

end

end SmallParameterStandardMap.R22.Step6
