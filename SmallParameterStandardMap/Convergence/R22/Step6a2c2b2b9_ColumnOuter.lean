module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b8_ColumnWindow

@[expose] public section

/-!
# R22 Step 6a2c2b2b9. Derivative matching along the corrected column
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

namespace ColWindow

variable {M₀ C₁ D B : ℝ} {orb₀ orb : ℤ → Torus} {J a o o' : ℤ}
  {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}

namespace Ready

variable (w : Ready F k D B orb₀ orb J a o o')

def displacement (p : ℝ × ℝ) (i : ℤ) := w.disk.Φ_Q i (ofReal2 p)

def differential (p : ℝ × ℝ) (i : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => (w.disk.DΦ_Q i (ofReal2 p) a b).re

include w in
lemma mem {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D)) :
    ofReal2 p ∈ domain D := domain_mem (by linarith only [w.large]) w.hrad hp

lemma real {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D))
    {i : ℤ} (hi : i ∈ dates o o') : realPair (w.displacement p i) :=
  (w.disk.hΦ_reg i hi).2.2.1 p.1 p.2 (w.mem hp)

lemma small {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D)) {i : ℤ}
    (hi : i ∈ dates o o') : norm2C (w.displacement p i) ≤ Real.exp (-15*D) := by
  have hr := w.real hp hi
  rw [norm2C_eq_norm2_re hr.1 hr.2]
  exact (w.disk.hΦ_24 p hp i hi).1

lemma peak {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D)) :
    w.displacement p J = ofReal2 p := w.disk.hΦ_id _ (w.mem hp)

lemma differentiableAt {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D)) {i : ℤ}
    (hi : i ∈ dates o o') : DifferentiableAt ℂ (w.disk.Φ_Q i) (ofReal2 p) :=
  (w.disk.hΦ_reg i hi).2.1.differentiableAt ((domain_open D).mem_nhds (w.mem hp))

lemma det_one (R : LiftRules F k M₀ C₁) (hc : IsConsistentSectionOrbit F k orb h e)
    {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D)) :
    ∀ i ∈ dates o o', (w.differential p i).det = 1 := by
  have hs := qDisk_D_re_det_one (F := F) (k := k) (orb := orb)
    (domain_open D) (w.mem hp) (Finset.mem_Icc.mp w.hJ) w.disk.hΦ_id
    (fun i hi => (w.disk.hΦ_reg i hi).2) w.disk.hΦ_step
    (fun i _ _ => ⟨(R.hgerm_gc _ (hc.2 i).1).2.2.2.2.2,
      R.hdet _ (hc.2 i).1,R.hreal _ (hc.2 i).1⟩)
  exact hs.1

lemma transfer (R : LiftRules F k M₀ C₁) (hc : IsConsistentSectionOrbit F k orb h e)
    {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D)) :
    WindowTransfer F k orb (w.displacement p) (w.differential p)
      (min (min o o') 0) (max (max o o') 0) := by
  have hd := w.det_one R hc hp
  refine ⟨fun i hi => (hd i (Finset.mem_Icc.mpr hi)).trans_ne one_ne_zero, ?_⟩
  intro i hi hi' v
  have he := blockCompCLM_eq_DΦ_mul_inv (F := F) (k := k) (orb := orb)
    (Φ := w.disk.Φ_Q) (DΦ := w.disk.DΦ_Q) (domain_open D) (w.mem hp)
    (show i ≤ i+1 by omega)
    (fun j hj => (w.disk.hΦ_reg j (Finset.mem_Icc.mpr
      ⟨hi.trans hj.1, hj.2.trans (by omega)⟩)).2)
    (fun j h₁ h₂ => w.disk.hΦ_step j (hi.trans h₁) (by omega))
    (fun j _ _ => (R.hgerm_gc _ (hc.2 j).1).2.2.2.2.2)
    ((hd i (Finset.mem_Icc.mpr ⟨hi,hi'.le⟩)).trans_ne one_ne_zero) v
  simpa only [displacement,differential,add_sub_cancel_left,Int.toNat_one,blockCompCLM,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,Nat.cast_zero,add_zero] using he

private lemma reciprocal_radius {b : ℝ} (hD : 100 ≤ D) (hb : 2 ≤ b) (hh : b ≤ Real.exp D) :
    Real.exp (-15*D) < (4*b^2)⁻¹ := by
  have hp : 0 < b := by linarith
  rw [lt_inv_comm₀ (Real.exp_pos _) (by positivity),← Real.exp_neg]
  calc 4*b^2 ≤ 4*Real.exp D ^ 2 := by gcongr
    _ < Real.exp (13*D)*Real.exp D ^ 2 := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      linarith only [Real.add_one_le_exp (13*D),hD]
    _ = _ := by rw [sq,← Real.exp_add,← Real.exp_add]; congr 1; ring

lemma step (R : LiftRules F k M₀ C₁)
    {h₀ : ℤ → ℝ} {e₀ : ℤ → ℝ × ℝ} (hc₀ : IsConsistentSectionOrbit F k orb₀ h₀ e₀)
    (hc : IsConsistentSectionOrbit F k orb h e)
    {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D))
    (i : ℤ) (hl : min (min o o') 0 ≤ i) (hr : i < max (max o o') 0) :
    w.displacement p (i+1) = centeredSectionLiftStep F k (orb i) (w.displacement p i) ∧
    SmallWindowStep ((F.sec k).stepBound (orb₀ i)) ((F.sec k).stepBound (orb i))
      (w.displacement p i) (w.displacement p (i+1)) := by
  have hi : i ∈ dates o o' := Finset.mem_Icc.mpr ⟨hl,hr.le⟩
  have hj : i+1 ∈ dates o o' := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have h₁ := reciprocal_radius w.large (R.hgerm_gc _ (hc₀.2 i).1).2.1 (w.steps i hi).1
  have h₂ := reciprocal_radius w.large (R.hgerm_gc _ (hc.2 i).1).2.1 (w.steps i hi).2
  exact ⟨(w.disk.hΦ_step i hl hr _ (w.mem hp)).2,
    ⟨(w.small hp hi).trans_lt h₁,(w.small hp hj).trans_lt h₁⟩,
    ⟨(w.small hp hi).trans_lt h₂,(w.small hp hj).trans_lt h₂⟩⟩

end Ready

/-- On the segment from the peak to the farther exterior the signed indices
lie between the allowed outward extension and the length of the original arm. -/
lemma index_range {K : ℕ} {f : Bool} (hsh : |o'-o| ≤ (K:ℤ))
    (hord : if f then o < a ∧ a < J ∧ o' < J else J < a ∧ a < o ∧ J < o') :
    let l := min (min o o') J
    let r := max (max o o') J
    (if f then o < a else a < o) ∧
    inwardDate o f (J-o).natAbs = J ∧
    J ∈ Set.Icc l r ∧ a ∈ Set.Icc l r ∧ o ∈ Set.Icc l r ∧ o' ∈ Set.Icc l r ∧
    (∀ i ∈ Set.Icc l r, -(K:ℤ) ≤ chartIndex o f i ∧ chartIndex o f i ≤ ((J-o).natAbs:ℤ)) := by
  have hs := abs_le.mp hsh
  have hJ : if f then o < J else J < o := by cases f <;> simp at hord ⊢ <;> omega
  refine ⟨by cases f <;> simp at hord ⊢ <;> omega,chartDate_peak hJ,⟨by omega,by omega⟩,?_,
    ⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_⟩
  · cases f <;> simp at hord ⊢ <;> omega
  intro i hi
  cases f <;> simp only [Bool.false_eq_true,↓reduceIte,chartIndex,Set.mem_Icc] at hord hi ⊢ <;> omega


variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}
 {K m : ℕ}

open AnchorExtZData

/-- All signed-window data required in the column construction. -/
def OuterAt {anc : AnchorArcData T deg M_idx ω idx false}
    (E : AnchorExtZData T deg M_idx ω idx false anc K) {n : ℕ}
    (w : At T ω idx m n B) (s : ℝ) (p : ℝ × ℝ) : Prop :=
  let k := ks (T.sub n)
  let orb₀ := T.mainOrb n 0 (idx+1) ω
  let orb := T.mainOrb n m (idx+1) ω
  let a := T.extQ_X n 0 (idx+1) ω
  let o := T.extQ_x n 0 (idx+1) ω
  let o' := T.extQ_x n m (idx+1) ω
  let j := chartIndex o (!T.pOnLeft) o'
  LiftMatch F k (orb₀ o) (orb o) (E.u_ext_Z n 0 s) (w.displacement p o) ∧
  LiftMatch F k (orb₀ o') (orb o') (E.u_ext_Z n j s) (w.displacement p o') ∧
  E.M_tr_Z n j s = w.differential p o * (w.differential p o')⁻¹ ∧
  ∀ v, anc.L_ao n s v = matAppComplex (w.differential p o * (w.differential p a)⁻¹) v


set_option maxHeartbeats 1000000 in
theorem outer_ev (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (hm : m ≤ M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (anc : AnchorArcData T deg M_idx ω idx false)
    (E : AnchorExtZData T deg M_idx ω idx false anc K)
    (hR : ∀ᶠ n in atTop, LiftRules F (ks (T.sub n)) M₀ C₁) :
    ∀ᶠ n in atTop, ∀ {B : ℝ} (w : At T ω idx m n B) (s : ℝ), |s| ≤ 7/2 →
      ∀ p : ℝ × ℝ, norm2 p ≤ Real.exp (-24*T.D_band n ω) →
      let J := T.dateQ n 0 (idx+1) ω
      LiftMatch F (ks (T.sub n)) (T.mainOrb n 0 (idx+1) ω J) (T.mainOrb n m (idx+1) ω J)
        ((s:ℂ) • ofReal2 (colPeakVel T ω idx n)) (ofReal2 p) →
      OuterAt E w s p := by
  let B₀ := hω.array_laws.choose
  obtain ⟨_,N,hB,_,hlaw⟩ := hω.array_laws.choose_spec
  filter_upwards [eventually_ge_atTop N,hR,E.peak_ev,main_step_bound hω hm hi,
    E.match_transfers hSplit hC hω hi (shiftBudget B₀ K) (shiftBudget_pos hB K)]
    with n hn R hp hsb hmatch
  let k := ks (T.sub n)
  let c := idx+1
  let J := T.dateQ n 0 c ω
  let a := T.extQ_X n 0 c ω
  let o := T.extQ_x n 0 c ω
  let o' := T.extQ_x n m c ω
  let f := !T.pOnLeft
  let orb₀ := T.mainOrb n 0 c ω
  let orb := T.mainOrb n m c ω
  let l := min (min o o') J
  let r := max (max o o') J
  let j := chartIndex o f o'
  have hl := (hlaw n hn).2.2.2.2.2.2.2.2.2
  have h₀ := hl 0 (Nat.zero_le _) c hi
  have h₁ := hl m hm c hi
  have hsh : |o'-o| ≤ (K:ℤ) := h₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (Int.ofNat_le.mpr hK)
  have hdate : T.dateQ n m c ω = J := h₁.2.1.trans h₀.2.1.symm
  have hord : if f then o < a ∧ a < J ∧ o' < J else J < a ∧ a < o ∧ J < o' := by
    have h := h₀.2.2.1
    have h' := h₁.2.2.1
    unfold J at hdate
    dsimp only [f,o,a,J,o']
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hf | hf <;>
      simp only [hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h h' ⊢ <;> omega
  obtain ⟨hoa,hJ,hJmem,ha,ho,ho',hwin⟩ := index_range hsh hord
  rw [anc.hEA_ks,anc.hEA_orb,anc.hEA_o,anc.hEA_fwd,anc.hEA_arm] at hmatch
  rw [anc.hEA_ks,anc.hEA_orb,anc.hEA_o,anc.hEA_fwd,anc.hEA_arm,anc.hEA_H,anc.hEA_v,anc.hEA_d] at hp
  intro B w s hs p hq
  dsimp only
  intro he
  have hpk : E.orbitU n s J = (s:ℂ) • ofReal2 (colPeakVel T ω idx n) := by
    have ht := hp s (by linarith)
    change E.orbitU n s (inwardDate o f (J-o).natAbs) =
      (s:ℂ) • ofReal2 (centralVel (F.sec k).returnDeriv orb₀ (fun t => T.mainH n 0 c ω t + T.x_off n ω)
        (inwardDate o f (J-o).natAbs) (T.axisQ n ω)
        (det2 (T.mainVec n 0 c ω J) (T.axisQ n ω)) (inwardDate o f (J-o).natAbs)) at ht
    rw [hJ] at ht
    exact ht
  have hwJ : min (min o o') 0 ≤ J ∧ J ≤ max (max o o') 0 := Finset.mem_Icc.mp w.hJ
  have hl' : min (min o o') 0 ≤ l := by unfold l; omega
  have hr' : r ≤ max (max o o') 0 := by unfold r; omega
  have h₃ := hmatch R h₁.1 (fun i => stepBound_le_shiftBudget hB hsh (hsb i).2)
    hJmem.1 hJmem.2 ho ha hoa hwin s hs (w.displacement p)
    (fun _ h => w.real hq (Finset.mem_Icc.mpr ⟨hl'.trans h.1,h.2.trans hr'⟩))
    (fun i h h' => w.step R h₀.1 h₁.1 hq i (hl'.trans h) (h'.trans_le hr'))
    (by rw [hpk,w.peak hq]; exact he) ((w.transfer R h₁.1 hq).restrict hl' hr')
  have hzero : chartDate o f 0 ∈ Set.Icc l r := by rw [chartDate_base]; exact ho
  have hshift : chartDate o f j ∈ Set.Icc l r := by unfold j; rw [chartDate_index]; exact ho'
  have h₄ := (h₃.1 0 (by simp) hzero).1
  have h₅ := h₃.1 j (chartIndex_shift_le hsh) hshift
  have he₄ : LiftMatch F k (orb₀ (chartDate o f 0)) (orb (chartDate o f 0))
      (E.u_ext_Z n 0 s) (w.displacement p (chartDate o f 0)) := h₄
  have he₅ : LiftMatch F k (orb₀ (chartDate o f j)) (orb (chartDate o f j))
        (E.u_ext_Z n j s) (w.displacement p (chartDate o f j)) ∧
      E.M_tr_Z n j s = w.differential p o * (w.differential p (chartDate o f j))⁻¹ := h₅
  rw [chartDate_base] at he₄
  rw [show chartDate o f j = o' from chartDate_index _ _ _] at he₅
  exact ⟨he₄,he₅.1,he₅.2,h₃.2.1⟩


/-- The integer phase turn in a real lift is locally constant. -/
lemma lift_eq_near {z₀ z : Torus} {s₀ : ℝ} {u v : ℝ → ℂ × ℂ}
    (hu : ContinuousAt u s₀) (hv : ContinuousAt v s₀)
    (hm : ∀ᶠ s in 𝓝 s₀, LiftMatch F k z₀ z (u s) (v s) ∧ realPair (u s) ∧ realPair (v s)) :
    ∀ᶠ s in 𝓝 s₀, v s = u s - u s₀ + v s₀ := by
  let d := fun s => (u s).1.re - (v s).1.re
  have hd : ContinuousAt d s₀ := by unfold d; fun_prop
  have he : ∀ᶠ s in 𝓝 s₀, |d s - d s₀| < 1 :=
    (hd.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simp [d]))
  obtain ⟨⟨_,m₀,hx₀,hy₀⟩,hu₀,hv₀⟩ := hm.self_of_nhds
  filter_upwards [hm,he] with s hs he'
  obtain ⟨⟨_,m,hx,hy⟩,hu',hv'⟩ := hs
  have hij : d s - d s₀ = ((m-m₀:ℤ):ℝ) := by
    unfold d
    push_cast
    linarith
  rw [hij] at he'
  have hij' : |m-m₀| < 1 := by exact_mod_cast he'
  have heq : m = m₀ := by have := abs_lt.mp hij'; omega
  rw [heq] at hx
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,
    Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,hu'.1,hu'.2,hv'.1,hv'.2,
    hu₀.1,hu₀.2,hv₀.1,hv₀.2] <;> linarith

lemma valley_small (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    ∀ᶠ n in atTop, norm2 (valleyDisp T ω n r c) < 1/4 := by
  obtain ⟨_,_,N,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop N,hω.D_top.eventually (eventually_gt_atTop 4)] with n hn hD
  have hz := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hr c hc
  obtain ⟨m,hm⟩ := hz.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr' : (T.D_band n ω)⁻¹ < 1/4 := by
    rw [one_div]
    exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hD
  rw [valleyDisp_eq_of_norm2_lt T (hm.trans_lt (show (T.D_band n ω)⁻¹ < 1/2 by linarith))]
  exact hm.trans_lt hr'

lemma valley_position {n r c : ℕ} {u v : ℂ × ℂ}
    (h₀ : norm2 (valleyDisp T ω n 0 c) < 1/4)
    (h₁ : norm2 (valleyDisp T ω n r c) < 1/4)
    (hu : realPair u) (hv : realPair v) (hu' : norm2C u < 1/8) (hv' : norm2C v < 1/8)
    (hm : LiftMatch F (ks (T.sub n)) (T.mainOrb n 0 c ω 0) (T.mainOrb n r c ω 0) u v) :
    ofReal2 (valleyCoord T ω n r c) +
        (Real.exp (T.x_off n ω):ℂ) • matAppComplex (valleyU T ω n)⁻¹ v =
      ofReal2 (valleyCoord T ω n 0 c) +
        (Real.exp (T.x_off n ω):ℂ) • matAppComplex (valleyU T ω n)⁻¹ u := by
  obtain ⟨_,m,hx,hy⟩ := hm
  have h : (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m:ℝ) -
      F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 c ω 0),
      (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
      (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 c ω 0)) = rePair (u-v) := by
    ext <;> simp only [rePair,Prod.fst_sub,Prod.snd_sub,Complex.sub_re] <;> linarith
  have hsub : norm2 (rePair (u-v)) < 1/4 := by
    have hr : realPair (u-v) := by simp [realPair,hu.1,hu.2,hv.1,hv.2]
    have hle := norm2C_sub_le u v
    rw [norm2C_eq_norm2_re hr.1 hr.2] at hle
    exact hle.trans_lt (by linarith)
  have hEq := valleyDisp_sub_eq_of_norm2_lt T h₀ h₁ (m_rel := m) (by rw [h]; exact hsub)
  rw [h] at hEq
  have hvp : valleyDisp T ω n r c = rePair (u-v) + valleyDisp T ω n 0 c := sub_eq_iff_eq_add.mp hEq
  have he : ofReal2 (rePair (u-v)) = u-v :=
    realPair.coe (by simp [realPair,hu.1,hu.2,hv.1,hv.2])
  have hlin : ∀ (x : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ × ℝ),
      ofReal2 (matApp A (x • (p+q))) =
        (x:ℂ) • matAppComplex A (ofReal2 p) + ofReal2 (matApp A (x • q)) := by
    intro x A p q
    ext <;> simp [ofReal2,matApp,matAppComplex] <;> ring
  rw [valleyCoord,valleyCoord,hvp,hlin,he,matAppComplex_sub,smul_sub]
  abel

end ColWindow

end

end SmallParameterStandardMap.R22.Step6
