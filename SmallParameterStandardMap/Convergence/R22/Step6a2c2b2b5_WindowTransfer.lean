module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b4_WindowComparison

@[expose] public section

/-!
# R22 Step 6a2c2b2b5. Derivative transfers on subintervals of the signed window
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

/-- A forward derivative written in terms of one family of invertible matrices. -/
def WindowTransfer (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (orb : ℤ → Torus) (u : ℤ → ℂ × ℂ) (D : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (a b : ℤ) : Prop :=
  (∀ i ∈ Set.Icc a b, (D i).det ≠ 0) ∧
  (∀ i, a ≤ i → i < b → ∀ w : ℂ × ℂ,
    fderiv ℂ (centeredSectionLiftStep F k (orb i)) (u i) w =
      matAppComplex (D (i+1) * (D i)⁻¹) w)

lemma WindowTransfer.restrict {orb : ℤ → Torus} {u : ℤ → ℂ × ℂ}
    {D : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {a b a' b' : ℤ} (h : WindowTransfer F k orb u D a b)
    (ha : a ≤ a') (hb : b' ≤ b) : WindowTransfer F k orb u D a' b' :=
  ⟨fun i hi => h.1 i ⟨ha.trans hi.1, hi.2.trans hb⟩,
   fun i hl hr => h.2 i (ha.trans hl) (hr.trans_le hb)⟩

lemma WindowTransfer.of_match {orb orb' : ℤ → Torus} {u u' : ℤ → ℂ × ℂ}
    {D : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℤ} (h : WindowTransfer F k orb' u' D a b)
    (he : ∀ i, a ≤ i → i < b →
      fderiv ℂ (centeredSectionLiftStep F k (orb i)) (u i) =
        fderiv ℂ (centeredSectionLiftStep F k (orb' i)) (u' i)) :
    WindowTransfer F k orb u D a b :=
  ⟨h.1, fun i hl hr w => by rw [he i hl hr,h.2 i hl hr]⟩

lemma WindowTransfer.centered {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {M₀ C₁ : ℝ} (R : LiftRules F k M₀ C₁) (hc : IsConsistentSectionOrbit F k orb h e)
    (z a b : ℤ) :
    WindowTransfer F k orb (fun _ => 0) (transferMat (F.sec k).returnDeriv orb z) a b := by
  have hdet : ∀ i, ((F.sec k).returnDeriv (orb i)).det = 1 := fun i => (hc.2 i).2.2.2.1
  refine ⟨fun i _ => (transferMat_det hdet z i).trans_ne one_ne_zero, ?_⟩
  intro i _ _ w
  rw [transferMat_inv hdet,transferMat_comp hdet,transferMat_step_fwd]
  exact R.hfd _ (hc.2 i).1 w

lemma germRealMat_eq_mat_of_real {g : ℂ × ℂ → ℂ × ℂ} {u : ℂ × ℂ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hu : realPair u)
    (he : ∀ w, fderiv ℂ g u w = matAppComplex M w) :
    germRealMat g (rePair u) = M := by
  change Matrix.of (fun a b => (germMatC g (ofReal2 (rePair u)) a b).re) = M
  rw [hu.coe]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [germMatC,he,matAppComplex]

lemma chartDate_base (o : ℤ) (f : Bool) : chartDate o f 0 = o := by simp [chartDate]

lemma chartDate_mem {o l a b j : ℤ} {f : Bool} (ho : o ∈ Set.Icc a b)
    (hl : chartDate o f l ∈ Set.Icc a b)
    (hj : j ∈ Set.Icc (min 0 l) (max 0 l)) : chartDate o f j ∈ Set.Icc a b := by
  cases f <;> simp [chartDate] at ho hl hj ⊢ <;> omega

lemma chartIndex_mem {o l m i : ℤ} {f : Bool} (hl : l ≤ m)
    (hi : i ∈ Set.Icc (min (chartDate o f l) (chartDate o f m))
                      (max (chartDate o f l) (chartDate o f m))) :
    l ≤ chartIndex o f i ∧ chartIndex o f i ≤ m := by
  cases f <;> simp [chartDate,chartIndex] at hi ⊢ <;> omega

private lemma eq_zero_of_adjacent {α : Type*} {g : ℤ → α} {l : ℤ}
    (h : ∀ j, min 0 l ≤ j → j < max 0 l → g (j+1) = g j) :
    g l = g 0 := by
  suffices ∀ j : ℤ, min 0 l ≤ j → j ≤ max 0 l → g j = g 0 from
    this l (min_le_right _ _) (le_max_right _ _)
  intro j
  induction j using Int.inductionOn' (b := 0) with
  | zero => exact fun _ _ => rfl
  | succ j _ ih =>
    intro _ hj
    exact (h j (by omega) (by omega)).trans (ih (by omega) (by omega))
  | pred j _ ih =>
    intro hj _
    rw [← h (j-1) hj (by omega),sub_add_cancel]
    exact ih (by omega) (by omega)

/-- Equality of transfers at the two endpoints of a possibly asymmetric window. -/
private lemma transfer_eq_of_chart_step {M D : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    {o l : ℤ} {f : Bool} (h0 : M 0 = 1) (hd : (D (chartDate o f l)).det ≠ 0)
    (hs : ∀ j, min 0 l ≤ j → j < max 0 l →
      M (j+1) * D (chartDate o f (j+1)) = M j * D (chartDate o f j)) :
    M l = D o * (D (chartDate o f l))⁻¹ := by
  have he := eq_zero_of_adjacent (g := fun j => M j * D (chartDate o f j)) hs
  rw [h0,chartDate_base,one_mul] at he
  rw [← he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.mul_one]


variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}


namespace AnchorExtZData

variable {anc : AnchorArcData T deg M_idx ω idx isP} {K : ℕ}
  (E : AnchorExtZData T deg M_idx ω idx isP anc K)

theorem M_transfer_ev : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 →
    let o := anc.EA.S.o_ext n
    let f := anc.EA.S.inwardFwd
    ∀ (l : ℤ), |l| ≤ (K:ℤ) → ∀ {a b : ℤ}, o ∈ Set.Icc a b → chartDate o f l ∈ Set.Icc a b →
      ∀ {D : ℤ → Matrix (Fin 2) (Fin 2) ℝ},
        WindowTransfer F (anc.EA.S.ks n) (anc.EA.S.orb n) (E.orbitU n s) D a b →
        E.M_tr_Z n l s = D o * (D (chartDate o f l))⁻¹ := by
  have hstep := (eventually_all_finset (Finset.Ico (-(K:ℤ)) (K:ℤ))).mpr fun j hj =>
    E.hM_step j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  have hur := (eventually_all_finset (Finset.Icc (-(K:ℤ)) (K:ℤ))).mpr fun j hj =>
    E.hu_ev j (abs_le.mpr (Finset.mem_Icc.mp hj))
  filter_upwards [hstep,hur,E.hM_zero,E.orbitU_ext] with n hM hr h0 he s hs
  let o := anc.EA.S.o_ext n
  let f := anc.EA.S.inwardFwd
  dsimp only
  intro l hl a b ho ht D hD
  have hs' : s ∈ Ioo (-4:ℝ) 4 := abs_lt.mp hs
  refine transfer_eq_of_chart_step (M := fun j => E.M_tr_Z n j s)
    (h0 s hs') (hD.1 _ ht) ?_
  intro j hj hj'
  have hl' := abs_le.mp hl
  have h1 : -(K:ℤ) ≤ j ∧ j < K := by omega
  have h2 : |j| ≤ (K:ℤ) := abs_le.mpr (by omega)
  have h3 : |j+1| ≤ (K:ℤ) := abs_le.mpr (by omega)
  have h4 := chartDate_mem ho ht (j := j) ⟨hj,hj'.le⟩
  have h5 := chartDate_mem ho ht (j := j+1) ⟨by omega,by omega⟩
  have hm := hM j (Finset.mem_Ico.mpr h1) s hs'
  dsimp only at hm
  have hg : ∀ t, |t| ≤ (K:ℤ) → a ≤ chartDate o f t → chartDate o f t < b →
      germRealMat (centeredSectionLiftStep F (anc.EA.S.ks n)
        (anc.EA.S.orb n (chartDate o f t))) (rePair (E.u_ext_Z n t s)) * D (chartDate o f t) =
        D (chartDate o f t + 1) := by
    intro t ht hlo hhi
    have hv := hD.2 _ hlo hhi
    rw [he t ht s hs] at hv
    have hr' : realPair (E.u_ext_Z n t s) := (hr t (Finset.mem_Icc.mpr (abs_le.mp ht))).2.2 s
      (by linarith)
    rw [germRealMat_eq_mat_of_real hr' hv, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hD.1 _ ⟨hlo,hhi.le⟩)),Matrix.mul_one]
  change E.M_tr_Z n (j+1) s * D (chartDate o f (j+1)) = E.M_tr_Z n j s * D (chartDate o f j)
  change chartDate o f j ∈ Set.Icc a b at h4
  change chartDate o f (j+1) ∈ Set.Icc a b at h5
  by_cases hf : anc.EA.S.inwardFwd = true
  · have heq : chartDate o f (j+1) = chartDate o f j + 1 := by simp [chartDate,f,hf,add_assoc]
    rw [ite_eq_left hf] at hm
    have hsj := hg j h2 h4.1 (by have := h5.2; omega)
    rw [heq, ← hsj, ← Matrix.mul_assoc]
    exact congrArg (· * D (chartDate o f j)) hm
  have heq : chartDate o f j = chartDate o f (j+1) + 1 := by simp [chartDate,f,hf]; omega
  rw [ite_eq_right hf] at hm
  have hsj := hg (j+1) h3 h5.1 (by have := h4.2; omega)
  rw [hm,Matrix.mul_assoc,heq]
  exact congrArg (E.M_tr_Z n j s * ·) hsj


/-- The intermediate exterior on the same anchor. -/
def shortDate (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (idx : ℕ) (isP : Bool) (n : ℕ) : ℤ :=
  if isP then T.extP_X n (idx+1) 0 ω else T.extQ_X n 0 (idx+1) ω

lemma L_transfer_ev : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 →
    let o := anc.EA.S.o_ext n
    let a := shortDate T ω idx isP n
    (if anc.EA.S.inwardFwd then o < a else a < o) →
    ∀ {u v : ℤ}, o ∈ Set.Icc u v → a ∈ Set.Icc u v →
      ∀ {D : ℤ → Matrix (Fin 2) (Fin 2) ℝ},
        WindowTransfer F (anc.EA.S.ks n) (anc.EA.S.orb n) (E.orbitU n s) D u v →
        ∀ w, anc.L_ao n s w = matAppComplex (D o * (D a)⁻¹) w := by
  filter_upwards [anc.hmain_ev] with n ha s hs
  have hbox : (s:ℂ) ∈ openBox 4 anc.r₀_box :=
    ⟨by simpa using (show |s| < 4 + anc.r₀_box by linarith [anc.hr₀_pos]), by simpa using anc.hr₀_pos⟩
  let o := anc.EA.S.o_ext n
  let a := shortDate T ω idx isP n
  let f := anc.EA.S.inwardFwd
  dsimp only
  intro hord u v ho ha' D hD
  have hL : if f then
      (forwardChainCLM F (anc.EA.S.ks n) (anc.EA.S.orb n) o true (anc.u_ext n) 0 (a-o).natAbs s).comp
          (anc.L_ao n s) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else anc.L_ao n s = forwardChainCLM F (anc.EA.S.ks n) (anc.EA.S.orb n) o false
        (anc.u_ext n) 0 (a-o).natAbs s := by
    unfold o a shortDate
    rw [anc.hEA_ks,anc.hEA_orb,anc.hEA_o]
    have h := (ha.2.2.2.2.2.2.2.2.2.2.2.1 _ hbox).2.2
    cases isP <;> exact h
  refine L_ao_eq_D_mul_inv (inwardFwd := f) hord hL
    (hD.restrict (le_min ho.1 ha'.1) (max_le ho.2 ha'.2)).1 ?_
  intro j hj
  change (if f then o < a else a < o) at hord
  change o ∈ Set.Icc u v at ho
  change a ∈ Set.Icc u v at ha'
  change j < (a-o).natAbs at hj
  have h₁ := ho.1
  have h₂ := ho.2
  have h₃ := ha'.1
  have h₄ := ha'.2
  by_cases hf : anc.EA.S.inwardFwd = true
  · have ht : f = true := hf
    rw [ite_eq_left ht] at hord ⊢
    have hd := hD.2 (o+(j:ℤ)) (by omega) (by omega)
    have hz := E.orbitU_nat n s j
    rw [show inwardDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd j = o+(j:ℤ) by
      simp [inwardDate,hf,o]] at hz
    rw [hz] at hd
    exact hd
  have ht : ¬ f = true := hf
  rw [ite_eq_right ht] at hord ⊢
  have hd := hD.2 (a+(j:ℤ)) (by omega) (by omega)
  have hz := E.orbitU_nat n s ((a-o).natAbs - j)
  rw [show inwardDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd ((a-o).natAbs-j) = a+(j:ℤ) by
    simp only [inwardDate,ite_eq_right hf]
    change o - _ = _
    omega] at hz
  rw [hz] at hd
  exact hd

/-- A polynomial bound centered at a specified date after an integer translation. -/
def shiftBudget (B : ℝ) (K : ℕ) (d : ℕ) : ℝ := B * (2 + (d:ℝ) + K) ^ B

lemma shiftBudget_pos {B : ℝ} (hB : 1 ≤ B) (J d : ℕ) : 0 < shiftBudget B J d := by
  have : 0 < B := by linarith
  unfold shiftBudget
  positivity

lemma stepBound_le_shiftBudget {B W : ℝ} (hB : 1 ≤ B) {o o' i : ℤ} {J : ℕ}
    (hshift : |o' - o| ≤ (J:ℤ)) (hw : W ≤ B * (2 + ((i - o').natAbs : ℝ)) ^ B) :
    W ≤ shiftBudget B J (i-o).natAbs := by
  have hn : (i-o').natAbs ≤ (i-o).natAbs + J := by
    have := abs_le.mp hshift
    omega
  have hp : 0 < B := by linarith
  have ht : ((i-o').natAbs : ℝ) ≤ ((i-o).natAbs:ℝ) + J := by exact_mod_cast hn
  exact hw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) hp.le) hp.le)

lemma main_step_bound (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    ∀ᶠ n in atTop, ∀ i : ℤ,
      let Fk := F.sec (ks (T.sub n))
      let z := T.mainOrb n r c ω i
      let B := hω.array_laws.choose
      Fk.stepBound z ≤ B * (2 + ((i - T.extP_x n r c ω).natAbs : ℝ)) ^ B ∧
      Fk.stepBound z ≤ B * (2 + ((i - T.extQ_x n r c ω).natAbs : ℝ)) ^ B := by
  obtain ⟨_,N,hB,_,hlaw⟩ := hω.array_laws.choose_spec
  have hp : 0 < hω.array_laws.choose := by linarith
  filter_upwards [eventually_ge_atTop N] with n hn i
  have hz := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hr c hc
  have h := (hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).1
  constructor
  · exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (add_le_add_right (min_le_left _ _) _) hp.le) hp.le)
  · exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (add_le_add_right (min_le_right _ _) _) hp.le) hp.le)

lemma anchor_step_bound (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx isP) :
    ∀ᶠ n in atTop, ∀ i : ℤ,
      (F.sec (anc.EA.S.ks n)).stepBound (anc.EA.S.orb n i) ≤
        hω.array_laws.choose * (2 + ((i - anc.EA.S.o_ext n).natAbs : ℝ)) ^ hω.array_laws.choose := by
  rw [anc.hEA_ks,anc.hEA_orb,anc.hEA_o]
  cases isP
  · filter_upwards [main_step_bound hω (Nat.zero_le _) hi] with n hn i
    exact (hn i).2
  · filter_upwards [main_step_bound hω hi (Nat.zero_le _)] with n hn i
    exact (hn i).1

/-- Polynomial estimates suffice for the comparison of the two motions.
The target polynomial may have different coefficients from the anchor. -/
theorem match_transfers (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (W : ℕ → ℝ) (hW : ∀ j, 0 < W j) :
    ∀ᶠ n in atTop,
      let k := anc.EA.S.ks n
      let orb₀ := anc.EA.S.orb n
      let o := anc.EA.S.o_ext n
      let a := shortDate T ω idx isP n
      let f := anc.EA.S.inwardFwd
      ∀ {M₀ C₁ : ℝ}, LiftRules F k M₀ C₁ →
      ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}, IsConsistentSectionOrbit F k orb h e →
      (∀ i, (F.sec k).stepBound (orb i) ≤ W (i-o).natAbs) →
      ∀ {l r t : ℤ}, l ≤ t → t ≤ r → o ∈ Set.Icc l r → a ∈ Set.Icc l r →
      (if f then o < a else a < o) →
      (∀ i ∈ Set.Icc l r, -(K:ℤ) ≤ chartIndex o f i ∧ chartIndex o f i ≤ anc.EA.armLen n) →
      ∀ (s : ℝ), |s| ≤ 7/2 → ∀ u : ℤ → ℂ × ℂ,
      (∀ i ∈ Set.Icc l r, realPair (u i)) →
      (∀ i : ℤ, l ≤ i → i < r →
        u (i + 1) = centeredSectionLiftStep F k (orb i) (u i) ∧
        SmallWindowStep ((F.sec k).stepBound (orb₀ i)) ((F.sec k).stepBound (orb i))
          (u i) (u (i+1))) →
      LiftMatch F k (orb₀ t) (orb t) (E.orbitU n s t) (u t) →
      ∀ {D : ℤ → Matrix (Fin 2) (Fin 2) ℝ}, WindowTransfer F k orb u D l r →
      (∀ j : ℤ, |j| ≤ (K:ℤ) → chartDate o f j ∈ Set.Icc l r →
        let i := chartDate o f j
        LiftMatch F k (orb₀ i) (orb i) (E.u_ext_Z n j s) (u i) ∧
        E.M_tr_Z n j s = D o * (D i)⁻¹) ∧
      (∀ w, anc.L_ao n s w = matAppComplex (D o * (D a)⁻¹) w) ∧
      WindowTransfer F k orb₀ (E.orbitU n s) D l r := by
  let B := hω.array_laws.choose
  obtain ⟨_,_,hB,_⟩ := hω.array_laws.choose_spec
  have hbp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let Bd := fun j : ℤ => max (B * (2+(j.natAbs:ℝ))^B) (W j.natAbs)
  have hBd : ∀ j, 0 < Bd j := fun j => (hW _).trans_le (le_max_right _ _)
  filter_upwards [E.window_comparison hSplit hC hω hi Bd hBd, anchor_step_bound hω hi anc,
    E.M_transfer_ev, E.L_transfer_ev, E.orbitU_ext] with n hm ha hM hL he
  dsimp only
  intro M₀ C₁ R orb h e hc hw l r t hl hr ho ha' hord hwin s hs u hu hu' ht D hD
  have hmatch := hm R hc hl hr hwin (fun i _ _ => by
    dsimp only [Bd]
    rw [chartIndex_abs]
    exact ⟨(ha i).trans (le_max_left _ _),(hw i).trans (le_max_right _ _)⟩) s hs u hu hu' ht
  have htr := hD.of_match hmatch.2
  have hs' : |s| < 4 := by linarith
  refine ⟨?_,hL s hs' hord ho ha' htr,htr⟩
  intro j hj hj'
  refine ⟨?_,hM s hs' j hj ho hj' htr⟩
  rw [← he _ hj s hs']
  exact hmatch.1 _ hj'

end AnchorExtZData

end

end SmallParameterStandardMap.R22.Step6
