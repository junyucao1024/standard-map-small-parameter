module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b2_MixedOrbitMatch

@[expose] public section

/-!
# R22 Step 6a2c2b2b3. Uniform control along the anchor arm

Use a fixed high cutoff for the deep estimates. Only a bounded number of
dates remain near the exterior. The fixed-date compact-ball convergence
controls these dates, including a bounded change of exterior.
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

/-- Local injectivity at arbitrary dates, in the form needed for gluing curves. -/
lemma consistent_step_inj {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hc : IsConsistentSectionOrbit F k orb h e) (i : ℤ) :
    ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k (orb i) ζ₁ = centeredSectionLiftStep F k (orb i) ζ₂ → ζ₁ = ζ₂ := by
  obtain ⟨hB,_,_,g,gI,_,_,hg,_,_,hi,_⟩ := (hc.2 i).2.2.2.2.2.2
  exact centeredSectionLiftStep_local_inj hB ⟨g,gI,hg,fun ζ hζ => (hi ζ hζ).2.1⟩

set_option maxHeartbeats 1200000 in
/-- Uniform control for an entire deep portion starting at a peak. -/
lemma outer_motion_deep_bound {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {x lam C_B C_tr C_adj M_cut m_min : ℝ} {goNeg : Bool} {oP oQ o : ℤ}
    {L splitIdx : ℕ} {d : ℝ} {v : ℝ × ℝ}
    (hc : IsConsistentSectionOrbit F k orb h e)
    (hlam₁ : 1 ≤ lam) (hlam₂ : lam < 2) (hCB : 1 ≤ C_B) (hCtr : 1 ≤ C_tr)
    (hm : 0 < m_min) (hmcut : 2*m_min ≤ M_cut)
    (hpoly : ∀ m : ℝ, m_min ≤ m →
      5 ≤ Real.exp (2 * ((2-lam)/1000) * m) ∧
      32 * 5 * (C_B * (2 + (C_B * (2 * m + 2*C_B)) ^ (5/4 : ℝ)) ^ C_B) ^ 2 <
        Real.exp (4 * ((2-lam)/1000) * m) ∧
      (max (4 * Real.sqrt 2 * C_tr) C_tr + 1) * (2+m) ^ (max (4 * Real.sqrt 2 * C_tr) C_tr + 1) *
        Real.exp (-(m/2)) ≤ 1 ∧
      2 + C_adj * Real.log (2+m) ≤ m/2)
    (hsb : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      C_B * (2 + min ((t-oP).natAbs : ℝ) ((t-oQ).natAbs : ℝ)) ^ C_B)
    (hend : ∀ t : ℤ, min oP oQ ≤ t → t ≤ max oP oQ →
      min ((t-oP).natAbs : ℝ) ((t-oQ).natAbs : ℝ) ^ (4/5 : ℝ) / C_B - C_B ≤ x + h t)
    (ho : h o + x ≤ M_cut)
    (hJ : M_cut < h (inwardDate o goNeg L) + x)
    (hsub : let J := inwardDate o goNeg L
      min oP oQ ≤ min J o ∧ max J o ≤ max oP oQ)
    (hshape : let J := inwardDate o goNeg L
      ∀ t : ℤ, min J o ≤ t → t ≤ max J o → ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
      x + h t ≤ lam * (x + h s) + C_B)
    (out : DeepArmMotionOutput F k orb (fun i => h i + x) (inwardDate o goNeg L)
      goNeg L splitIdx v d ((2-lam)/1000) C_tr C_adj M_cut)
    {u : ℕ → ℂ → ℂ × ℂ}
    (hpeak : ∀ t ∈ ball (0 : ℂ) 5,
      u L t = t • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun i => h i + x)
        (inwardDate o goNeg L) v d (inwardDate o goNeg L)))
    (hu : ∀ j ≤ L, DifferentiableOn ℂ (u j) (ball (0 : ℂ) 5) ∧ u j 0 = (0,0) ∧
      ∀ s : ℝ, |s| < 5 → realPair (u j s))
    (hstep : ∀ j < L, ∀ w ∈ ball (0 : ℂ) 5,
      if goNeg then centeredSectionLiftStep F k (orb (inwardDate o true j)) (u j w) = u (j+1) w
      else u j w = centeredSectionLiftStep F k (orb (inwardDate o false (j+1))) (u (j+1) w))
    {K : ℕ}
    (hK : ∀ j ≤ L, h (inwardDate o goNeg j) + x ≤ M_cut → j ≤ K) :
    ∀ j : ℕ, K ≤ j → j < L → ∀ s : ℝ, |s| < 4 →
      let i := if goNeg then o + (j : ℤ) else o - ((j+1 : ℕ) : ℤ)
      norm2C (u j s) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (u (j+1) s) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
  let J := inwardDate o goNeg L
  let last := Fin.last out.numBlocks
  let K₀ := L - out.idx last
  let date (r : Fin (out.numBlocks+1)) :=
    if goNeg then J - (out.idx r : ℤ) else J + (out.idx r : ℤ)
  have hdate (r) : date r = inwardDate o goNeg (L - out.idx r) :=
    inwardDate_from_peak o goNeg (out.idx_le r)
  have hlast : h (date last) + x ≤ M_cut := by
    rcases out.last_stop with hfin | hfin
    · rw [hdate,show out.idx last = L from hfin,Nat.sub_self,inwardDate_zero]
      exact ho
    · exact hfin
  have hstart : date 0 = J := by simp [date,out.idx_zero]
  have hnum : 0 < out.numBlocks := by
    by_contra! hn
    have h0 : last = 0 := Fin.ext (by simp [last]; omega)
    rw [h0,hstart] at hlast
    exact hJ.not_ge hlast
  have hlo : m_min ≤ h (date last) + x := by
    let r : Fin out.numBlocks := ⟨out.numBlocks - 1, by omega⟩
    have hr : r.succ = last := Fin.ext (by simp [r,last]; omega)
    have hb := out.boundary_deep r
    have hd := (out.boundary_drop r).1
    rw [hr] at hd
    have hp := (hpoly _ (show m_min ≤ h (date r.castSucc) + x by
      change M_cut < h (date r.castSucc) + x at hb
      linarith)).2.2.2
    change h (date r.castSucc) + x - 2 - C_adj * Real.log (2 + (h (date r.castSucc) + x)) ≤ h (date last) + x at hd
    change M_cut < h (date r.castSucc) + x at hb
    linarith only [hp,hmcut,hb,hd]
  have hk0 : K₀ ≤ K := hK K₀ (Nat.sub_le _ _) (by rw [←hdate]; exact hlast)
  have hκ : 0 < (2-lam)/1000 := by linarith only [hlam₂]
  have hrad : 5 ≤ Real.exp (4 * ((2-lam)/1000) * (h (date last) + x)) :=
    (hpoly _ hlo).1.trans (exp_le_exp.mpr (by nlinarith only [hκ,hm,hlo]))
  rw [hdate last] at hlo hrad
  have heq := out_u_arm_eq_u_ext hκ (by norm_num : (0:ℝ)<5) out hnum (hm.le.trans hlo)
    hrad (consistent_step_inj hc) hpeak (fun j hj => ⟨(hu j hj).1,(hu j hj).2.1⟩) hstep
  have hsub' : min oP oQ ≤ min J o ∧ max J o ≤ max oP oQ := hsub
  have hsh : ∀ r : Fin out.numBlocks, r.castSucc < last →
      ∀ t ∈ Finset.Icc (min (date r.castSucc) (date r.succ)) (max (date r.castSucc) (date r.succ)),
      x + h t ≤ 2 * (h (date r.castSucc) + x) + C_B := by
    intro r _ t ht
    rw [Finset.mem_Icc] at ht
    have hle := out.idx_strictMono.monotone (Fin.castSucc_le_succ r)
    have hle' := out.idx_le r.succ
    have hs : x + h t ≤ lam * (x + h (date r.castSucc)) + C_B := by
      refine hshape t ?_ ?_ _ ?_ ?_ <;>
        cases goNeg <;> simp only [date,J,inwardDate,Bool.false_eq_true,↓reduceIte] at ht ⊢ <;> omega
    have hb : M_cut < h (date r.castSucc) + x := out.boundary_deep r
    nlinarith only [hs,hmcut,hb,hm,hlam₂]
  intro j hj hjL s hs
  have hs5 : |s| < 5 := by linarith only [hs]
  have hq := deep_arm_u_small_quarter (x := x) (m_min := m_min) (K_m := 2) (R_z := 5)
    out last hlam₁ hlam₂ (by linarith only [hCtr]) hCB hm (by norm_num) (by norm_num)
    (by rw [← hdate last] at hlo; exact hlo)
    (by
      have ht := out.idx_le last
      cases goNeg <;> simp only [J,inwardDate,Bool.false_eq_true,↓reduceIte] at hsub' ⊢ <;> omega)
    hsb hend hsh (fun i => (hc.2 i).2.2.2.2.2.2.1) hpoly
    (z := (s:ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hs5.le)
  have hsball : (s:ℂ) ∈ ball (0:ℂ) 5 := by simpa [Metric.mem_ball] using hs5
  have heqj := heq j (hk0.trans hj) hjL.le _ hsball
  have heqj' := heq (j+1) (by change K₀ ≤ _; omega) hjL _ hsball
  have hr := (hu j hjL.le).2.2 s hs5
  have hr' := (hu _ hjL).2.2 s hs5
  rw [← heqj] at hr ⊢
  rw [← heqj'] at hr' ⊢
  dsimp only [K₀] at hk0
  cases goNeg
  · simp only [inwardDate,Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_one] at hr hr' hq ⊢
    have he : o - ((j:ℤ)+1) + 1 = o - (j:ℤ) := by ring
    rw [← he] at hr
    have h := hq (o - ((j:ℤ)+1)) (by omega) (by omega) hr' hr
    rw [he] at h
    exact ⟨h.2.1,h.1⟩
  · simp only [inwardDate,↓reduceIte,Nat.cast_add,Nat.cast_one] at hr hr' hq ⊢
    rw [← add_assoc] at hr' ⊢
    have h := hq (o + j) (by omega) (by omega) hr hr'
    exact ⟨h.1,h.2.1⟩


variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}

set_option maxHeartbeats 1500000 in
theorem anchor_deep_tail (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx isP) :
    ∃ K : ℕ, ∀ᶠ n in atTop, ∀ j : ℕ, K ≤ j → j < anc.EA.armLen n → ∀ s : ℝ, |s| < 4 →
      let i := if anc.EA.S.inwardFwd then anc.EA.S.o_ext n + (j : ℤ)
               else anc.EA.S.o_ext n - ((j+1 : ℕ) : ℤ)
      norm2C (anc.u_ext n j s) < (4 * ((F.sec (anc.EA.S.ks n)).stepBound (anc.EA.S.orb n i)) ^ 2)⁻¹ ∧
      norm2C (anc.u_ext n (j+1) s) < (4 * ((F.sec (anc.EA.S.ks n)).stepBound (anc.EA.S.orb n i)) ^ 2)⁻¹ := by
  let r := if isP then idx+1 else 0
  let c := if isP then 0 else idx+1
  have hr : r ≤ M_idx := by dsimp [r]; split <;> omega
  have hc : c ≤ M_idx := by dsimp [c]; split <;> omega
  let o := fun n => if isP then T.extP_x n r c ω else T.extQ_x n r c ω
  let J := fun n => if isP then T.dateP n r c ω else T.dateQ n r c ω
  let v := fun n => if isP then T.axisP n ω else T.axisQ n ω
  let d := fun n => det2 (T.mainVec n r c ω (J n)) (v n)
  let fwd := if isP then T.pOnLeft else !T.pOnLeft
  let L := fun n => (J n - o n).natAbs
  have ho : anc.EA.S.o_ext = o := by rw [anc.hEA_o]; cases isP <;> rfl
  have hL : anc.EA.armLen = L := by rw [anc.hEA_arm]; cases isP <;> rfl
  have hd : anc.EA.d_J = d := by rw [anc.hEA_d]; cases isP <;> rfl
  obtain ⟨B,_,n₀,hB,_,hlaw⟩ := hω.array_laws
  obtain ⟨Ct,Ca,M,_,hCt,_,_,_,hsplit⟩ := split_outer_arm_motion T hω hr hc isP
  obtain ⟨A,hA⟩ := (row_col_thresholds (C_B := B) (C_tr_out := Ct) (C_adj_out := Ca)
    (C_tr_in := Ct) (C_adj_in := Ca) (R_mv := 5) 0 T.lam_ge_one T.lam_lt_two hB
    (by linarith) (by linarith) (by norm_num)).2.exists
  have hA0 : 0 < A / 200 := by linarith only [hB,hA.1]
  let cut := max M (max B (2*(A/200)))
  obtain ⟨K,hK⟩ := anc.EA.hend cut
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop n₀,hsplit cut (le_max_left _ _),hK,
    anc.EA.harmLen_top.eventually (eventually_gt_atTop K),anc.harm_full 5 (by norm_num)] with n hn hout hk hnK hu
  obtain ⟨out,_,_,_,_⟩ := hout
  have hz := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hr c hc
  have hord := hz.2.2.1
  have hord' : (if fwd then o n < J n else J n < o n) ∧
      min (T.extP_x n r c ω) (T.extQ_x n r c ω) ≤ min (J n) (o n) ∧
      max (J n) (o n) ≤ max (T.extP_x n r c ω) (T.extQ_x n r c ω) := by
    dsimp only [fwd,J,o]
    rcases Bool.eq_false_or_eq_true isP with hp | hp <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [hp,hpl,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at hord ⊢ <;> omega
  have he : J n = inwardDate (o n) fwd (L n) := by
    dsimp only [L,inwardDate]
    rcases Bool.eq_false_or_eq_true fwd with hf | hf <;>
      simp only [hf,Bool.false_eq_true,↓reduceIte] at hord' ⊢ <;> omega
  have hb : T.mainH n r c ω (o n) + T.x_off n ω ≤ cut := by
    have hh : |T.mainH n r c ω (o n) + T.x_off n ω| ≤ B := by
      dsimp only [o]; split
      · exact hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (le_abs_self _).trans (hh.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hshape : ∀ t, min (J n) (o n) ≤ t → t ≤ max (J n) (o n) →
      ∀ s, min (J n) t ≤ s → s ≤ max (J n) t →
        T.x_off n ω + T.mainH n r c ω t ≤ T.lam * (T.x_off n ω + T.mainH n r c ω s) + B := by
    intro t ht ht' s hs hs'
    dsimp only [J,o] at ht ht' hs hs'
    by_cases hp : isP = true
    · simp only [hp,↓reduceIte] at ht ht' hs hs'
      exact (hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)).2 s hs hs'
    · simp only [hp,Bool.false_eq_true,↓reduceIte] at ht ht' hs hs'
      exact (hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)).2 s hs hs'
  rw [anc.hEA_ks,anc.hEA_orb,ho,anc.hEA_fwd,hL,anc.hEA_H,anc.hEA_v,hd] at hu
  rw [hL,anc.hEA_H,ho,anc.hEA_fwd] at hk
  rw [hL] at hnK
  rw [anc.hEA_ks,anc.hEA_orb,ho,anc.hEA_fwd,hL]
  have hJ : cut < T.mainH n r c ω (inwardDate (o n) fwd (L n)) + T.x_off n ω :=
    lt_of_not_ge fun h => hnK.not_ge (hk _ le_rfl h)
  have hout' : Nonempty (DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
      (fun t => T.mainH n r c ω t + T.x_off n ω) (inwardDate (o n) fwd (L n)) fwd
      (L n) (J n - (if isP then T.extP_X n r c ω else T.extQ_X n r c ω)).natAbs
      (v n) (d n) ((2-T.lam)/1000) Ct Ca cut) := by
    rw [← he]
    exact ⟨out⟩
  obtain ⟨out'⟩ := hout'
  refine outer_motion_deep_bound hz.1 T.lam_ge_one T.lam_lt_two hB hCt hA0
    ((le_max_right _ _).trans (le_max_right _ _)) hA.2.2.2.2.2.1
    (oP := T.extP_x n r c ω) (oQ := T.extQ_x n r c ω)
    (fun t => (hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t).1)
    (fun t ht ht' => hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht ht')
    hb hJ ?_ ?_ out' hu.1 hu.2.1 hu.2.2 hk
  · rw [← he]
    exact hord'.2
  · rw [← he]
    exact hshape


/-- Calendar date corresponding to an arbitrary signed index in the inward reading. -/
def chartDate (o : ℤ) (f : Bool) (j : ℤ) : ℤ := if f then o+j else o-j

def chartIndex (o : ℤ) (f : Bool) (i : ℤ) : ℤ := if f then i-o else o-i

lemma chartDate_index (o : ℤ) (f : Bool) (i : ℤ) :
    chartDate o f (chartIndex o f i) = i := by
  cases f <;> simp [chartDate,chartIndex]

lemma chartIndex_date (o : ℤ) (f : Bool) (j : ℤ) :
    chartIndex o f (chartDate o f j) = j := by
  cases f <;> simp [chartDate,chartIndex]

lemma chartDate_nat (o : ℤ) (f : Bool) (j : ℕ) :
    chartDate o f (j : ℤ) = inwardDate o f j := rfl

lemma forward_germ_at_signed_date (S : ConvergingExteriorSeq F)
    (j : ℤ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n in atTop, DifferentiableOn ℂ
      (centeredSectionLiftStep F (S.ks n) (S.orb n (chartDate (S.o_ext n) S.inwardFwd j)))
      (ball (0:ℂ × ℂ) R) := by
  have h (P : ConvergingExteriorSeq F) (a : ℕ) :
      ∀ᶠ n in atTop, DifferentiableOn ℂ
        (centeredSectionLiftStep F (P.ks n) (P.orb n (inwardDate (P.o_ext n) P.inwardFwd a)))
        (ball (0:ℂ × ℂ) R) := by
    obtain ⟨hsh,hs,hq,hp⟩ := inward_fast_state_converges P a
    have hl := centered_germ_limit_eventually F P.hks_pos P.hks_lim P.hDp P.hDm P.hs₀ P.hs₀_le
      (P.horb_good.mono fun _ h₀ => h₀ _) hsh hs hq hp
    exact (hl.2.2 R hR).mono fun _ hn => hn.1
  rcases le_total 0 j with hj | hj
  · rw [← Int.toNat_of_nonneg hj]
    exact h S _
  · let P := { S with inwardFwd := !S.inwardFwd }
    have hd (o : ℤ) : chartDate o S.inwardFwd j = inwardDate o (!S.inwardFwd) (-j).toNat := by
      cases S.inwardFwd <;> simp [chartDate,inwardDate] <;> omega
    simp_rw [hd]
    exact h P _

namespace AnchorExtZData

variable {anc : AnchorArcData T deg M_idx ω idx isP} {K : ℕ}
  (E : AnchorExtZData T deg M_idx ω idx isP anc K)

/-- Concatenate the finite signed extension with the original curve up to the peak. -/
def motion (n : ℕ) (j : ℤ) (s : ℝ) : ℂ × ℂ :=
  if j < 0 then E.u_ext_Z n j s else anc.u_ext n j.toNat s

lemma motion_nat (n j : ℕ) (s : ℝ) :
    E.motion n (j : ℤ) s = anc.u_ext n j s := by simp [motion]

lemma motion_ext (j : ℤ) (hj : |j| ≤ (K:ℤ)) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 → E.motion n j s = E.u_ext_Z n j s := by
  by_cases hn : j < 0
  · exact Eventually.of_forall fun _ _ _ => ite_eq_left hn
  filter_upwards [E.hu_nonneg j.toNat (by have := abs_le.mp hj; omega)] with n h s hs
  rw [motion,ite_eq_right hn,←h (s:ℂ) (by simpa [Metric.mem_ball] using (show |s| < 9/2 by linarith)),
    Int.toNat_of_nonneg (by omega : 0 ≤ j)]

lemma motion_fixed_bound (j : ℤ) (hj : -(K:ℤ) ≤ j) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ 7/2 → ‖E.motion n j s‖ < B := by
  by_cases hn : j < 0
  · have hk : |j| ≤ (K:ℤ) := abs_le.mpr ⟨hj,by omega⟩
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    let f := fun s => matApp B (anc.EA.C_canon.Γ j s - anc.EA.C_canon.Γ j 0)
    have hf : Continuous f := by
      have hc : Continuous (anc.EA.C_canon.Γ j) :=
        continuous_iff_continuousAt.mpr fun t => (anc.EA.C_canon.analytic j t (mem_univ _)).continuousAt
      dsimp only [f,matApp]
      fun_prop
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc (-(7/2:ℝ)) (7/2)))
    refine ⟨|M|+2,by positivity,?_⟩
    filter_upwards [E.hu_ev j hk,Metric.tendstoUniformlyOn_iff.mp (E.hu_eval_unif j hk) 1 zero_lt_one]
      with n hu hv s hs
    have hs' := abs_le.mp hs
    have hreal : realPair (E.u_ext_Z n j s) := hu.2.2 s (by linarith only [hs])
    have hd : dist (f s) (rePair (E.u_ext_Z n j s)) < 1 := hv s hs'
    rw [dist_eq_norm] at hd
    have hnorm := neg_le_abs ((‖f s‖ - ‖rePair (E.u_ext_Z n j s)‖)) |>.trans (abs_norm_sub_norm_le _ _)
    have hco : ‖ofReal2 (rePair (E.u_ext_Z n j s))‖ = ‖rePair (E.u_ext_Z n j s)‖ := by
      simp [ofReal2,Prod.norm_def]
    rw [motion,ite_eq_left hn,← hreal.coe, hco]
    linarith only [hnorm,hd,hM s hs',le_abs_self M]
  · obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 5).exists_bound_of_continuousOn
      (anc.hcanon_diff j.toNat).continuous.continuousOn
    refine ⟨|M|+2,by positivity,?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (anc.hunif j.toNat 5 (by norm_num)).1 1 zero_lt_one]
      with n h s hs
    have hs' : (s:ℂ) ∈ closedBall (0:ℂ) 5 := by
      simpa [Metric.mem_closedBall] using (show |s| ≤ 5 by linarith)
    have hd := h _ hs'
    rw [dist_eq_norm] at hd
    have hnorm := (neg_le_abs (‖anc.u_canon j.toNat s‖ - ‖anc.u_ext n j.toNat s‖)).trans (abs_norm_sub_norm_le _ _)
    rw [motion,ite_eq_right hn]
    linarith only [hnorm,hd,hM _ hs',le_abs_self M]

lemma motion_fixed_germ (j : ℤ) (hj : -(K:ℤ) ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ 7/2 →
      |h_mult (anc.EA.S.ks n) * (E.motion n j s).2.re| < ε ∧
      DifferentiableAt ℂ (centeredSectionLiftStep F (anc.EA.S.ks n)
        (anc.EA.S.orb n (chartDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd j))) (E.motion n j s) := by
  obtain ⟨B,hB,hbound⟩ := E.motion_fixed_bound j hj
  have hε' : |(0:ℝ)| * B < ε := by simpa
  filter_upwards [hbound,forward_germ_at_signed_date anc.EA.S j hB,
    (anc.EA.S.hh_lim.abs.mul_const B).eventually (gt_mem_nhds hε')] with n hn hg ht s hs
  refine ⟨?_,hg.differentiableAt (isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hn s hs))⟩
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans (hn s hs).le)) (abs_nonneg _)) ht

end AnchorExtZData

end

end SmallParameterStandardMap.R22.Step6
