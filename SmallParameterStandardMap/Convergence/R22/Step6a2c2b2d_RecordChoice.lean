module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b2_MixedOrbitMatch

@[expose] public section

/-!
# R22 Shared stops and line germs for sampled jets and sparse tests

Both occurrences of the local exterior form must be based on the same
outward record. Choose the earliest stop at the array bound. The choices on
early arrays, where no record is available, have no effect on the estimates.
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

def HasRecordStop {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (orb : ℤ → Torus) (e_start : ℝ × ℝ) (o_start : ℤ) (goNeg : Bool) (ℓ_n C_B : ℝ) (n_stop : ℕ) : Prop :=
  let dateOf (u : ℕ) : ℤ := if goNeg then o_start - (u : ℤ) else o_start + (u : ℤ)
  let T_out (u : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
    transferMat ((F.sec k).returnDeriv) orb o_start (dateOf u)
  let E_out (u : ℕ) : ℝ × ℝ := matApp (T_out u) e_start
  let P_rec (u : ℕ) : ℝ :=
    Finset.sup' (Finset.range (u + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩
      (fun v => -Real.log (norm2 (E_out v)))
  (97 / 100 : ℝ) * ℓ_n ≤ P_rec n_stop ∧ P_rec n_stop ≤ (102 / 100 : ℝ) * ℓ_n ∧
    ∀ u ≤ n_stop,
      norm2 (E_out u) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * P_rec u) ∧
      eucOpNorm (T_out u) ≤ C_B * Real.exp ((1005 / 1000 : ℝ) * P_rec u) ∧
      (u : ℝ) ≤ C_B * (2 + P_rec u) ^ (4 / 3 : ℝ) ∧
      (F.sec k).stepBound (orb (dateOf u)) ≤ C_B * (2 + (u : ℝ)) ^ C_B

def recordStop (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (orb : ℤ → Torus) (e : ℝ × ℝ) (o : ℤ) (g : Bool) (l B : ℝ) : ℕ :=
  if h : ∃ N : ℕ, HasRecordStop F k orb e o g l B N then Nat.find h else 0

lemma recordStop_spec {orb : ℤ → Torus} {e : ℝ × ℝ} {o : ℤ} {g : Bool} {l B : ℝ}
    (h : IsOutwardRecordAt F k orb e o g l B) :
    HasRecordStop F k orb e o g l B (recordStop F k orb e o g l B) := by
  have h' : ∃ N, HasRecordStop F k orb e o g l B N := h
  rw [recordStop,dite_eq_left h']
  exact Nat.find_spec h'

section MainForms

variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}

/-- Exterior of the actual entry on the specified side. -/
def mainExterior (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (isP : Bool) (r c n : ℕ) : ℤ :=
  if isP then T.extP_x n r c ω else T.extQ_x n r c ω

def mainOutward (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (isP : Bool) : Bool :=
  if isP then T.pOnLeft else !T.pOnLeft

def mainStop (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool) (r c n : ℕ) : ℕ :=
  let o := mainExterior T ω isP r c n
  recordStop F (ks (T.sub n)) (T.mainOrb n r c ω) (T.mainVec n r c ω o) o
    (mainOutward T isP) (T.b_edge n ω - T.x_off n ω) hω.array_laws.choose

def mainForm (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool) (r c n : ℕ) : ℝ × ℝ → ℝ :=
  let o := mainExterior T ω isP r c n
  let g := mainOutward T isP
  outwardLocalForm (mainStop hω isP r c n)
    (outwardStepMat F (ks (T.sub n)) (T.mainOrb n r c ω) o g)
    (outwardStepD2 F (ks (T.sub n)) (T.mainOrb n r c ω) o g) (T.mainVec n r c ω o)

def mainFormC (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool) (r c n : ℕ) : ℂ × ℂ → ℂ :=
  let o := mainExterior T ω isP r c n
  let g := mainOutward T isP
  outwardLocalFormC (mainStop hω isP r c n)
    (outwardStepMat F (ks (T.sub n)) (T.mainOrb n r c ω) o g)
    (outwardStepD2 F (ks (T.sub n)) (T.mainOrb n r c ω) o g) (T.mainVec n r c ω o)

def mainLine (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool) (r c n : ℕ)
    (v : ℝ × ℝ) : ℝ × ℝ :=
  let e := T.mainVec n r c ω (mainExterior T ω isP r c n)
  e + mainForm hω isP r c n v • rot90 e

def mainLineC (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool) (r c n : ℕ)
    (v : ℂ × ℂ) : ℂ × ℂ :=
  let e := T.mainVec n r c ω (mainExterior T ω isP r c n)
  ofReal2 e + mainFormC hω isP r c n v • ofReal2 (rot90 e)

lemma mainStop_spec (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    ∀ᶠ n in atTop,
      let o := mainExterior T ω isP r c n
      HasRecordStop F (ks (T.sub n)) (T.mainOrb n r c ω) (T.mainVec n r c ω o) o
        (mainOutward T isP) (T.b_edge n ω - T.x_off n ω) hω.array_laws.choose
        (mainStop hω isP r c n) := by
  obtain ⟨_,n₀,_,_,h⟩ := hω.array_laws.choose_spec
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hrc := (h n hn).2.2.2.2.2.2.2.2.2 r hr c hc
  apply recordStop_spec
  cases isP
  · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma mainFormC_ofReal (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) (v : ℝ × ℝ) :
    mainFormC hω isP r c n (ofReal2 v) = (mainForm hω isP r c n v : ℂ) :=
  outwardLocalFormC_ofReal2 _ _ _ _ _

lemma mainLineC_ofReal (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) (v : ℝ × ℝ) :
    mainLineC hω isP r c n (ofReal2 v) = ofReal2 (mainLine hω isP r c n v) := by
  dsimp only [mainLineC,mainLine]
  rw [mainFormC_ofReal]
  ext <;> simp [ofReal2]

lemma mainFormC_zero (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) : mainFormC hω isP r c n 0 = 0 := by
  simp [mainFormC,outwardLocalFormC]

lemma mainLineC_zero (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) : mainLineC hω isP r c n 0 =
    ofReal2 (T.mainVec n r c ω (mainExterior T ω isP r c n)) := by
  simp [mainLineC,mainFormC_zero]

lemma mainForm_zero (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) : mainForm hω isP r c n 0 = 0 := by
  apply Complex.ofReal_injective
  rw [← mainFormC_ofReal,Complex.ofReal_zero]
  exact mainFormC_zero _ _ _ _ _

lemma mainLine_zero (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) : mainLine hω isP r c n 0 =
    T.mainVec n r c ω (mainExterior T ω isP r c n) := by
  simp [mainLine,mainForm_zero]

lemma mainForm_add (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) (v w : ℝ × ℝ) :
    mainForm hω isP r c n (v+w) = mainForm hω isP r c n v + mainForm hω isP r c n w :=
  outwardLocalForm_add _ _ _ _ _ _

lemma mainForm_smul (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) (a : ℝ) (v : ℝ × ℝ) :
    mainForm hω isP r c n (a • v) = a * mainForm hω isP r c n v :=
  outwardLocalForm_smul _ _ _ _ _ _

lemma differentiable_mainFormC (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) : Differentiable ℂ (mainFormC hω isP r c n) := by
  unfold mainFormC outwardLocalFormC
  exact (differentiable_fst.const_mul _).add (differentiable_snd.const_mul _)

lemma differentiable_mainLineC (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    (r c n : ℕ) : Differentiable ℂ (mainLineC hω isP r c n) :=
  (differentiable_const _).add ((differentiable_mainFormC hω isP r c n).smul (differentiable_const _))

end MainForms


/-- A common constant for the outward records and their derivatives. -/
def recordBound (B : ℝ) : ℝ := 16 * B^2 + 4*B

lemma le_recordBound {B : ℝ} (hB : 1 ≤ B) : B ≤ recordBound B := by
  unfold recordBound
  nlinarith

section RecordEstimates

variable {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {o : ℤ} {g : Bool}
  {l B : ℝ} {N : ℕ}

lemma HasRecordStop.hrec (hr : HasRecordStop F k orb (e o) o g l B N)
    (hc : IsConsistentSectionOrbit F k orb h e) (hB : 1 ≤ B) :
    ∀ m ≤ N,
      let A := outwardStepMat F k orb o g
      let E_m := matApp (outTransfer A 0 m) (e o)
      let P_m := outRecMax (fun u => matApp (outTransfer A 0 u) (e o)) m
      norm2 E_m ≤ recordBound B * Real.exp (-(995 / 1000 : ℝ) * P_m) ∧
      eucOpNorm (outTransfer A 0 m) ≤ recordBound B * Real.exp ((1005 / 1000 : ℝ) * P_m) ∧
      (m : ℝ) ≤ recordBound B * (2 + P_m) ^ (4 / 3 : ℝ) := by
  intro m hm A E_m P_m
  have he : outTransfer A 0 = fun j =>
      transferMat (F.sec k).returnDeriv orb o (outwardDate o g j) :=
    funext fun j => outTransfer_outwardStepMat (fun t => (hc.2 t).2.2.2.1) o g j
  have hn : 0 ≤ P_m := by
    have h0 : -Real.log (norm2 (matApp (outTransfer A 0 0) (e o))) ≤ P_m :=
      Finset.le_sup' (f := fun j => -Real.log (norm2 (matApp (outTransfer A 0 j) (e o))))
        (Finset.mem_range.mpr (Nat.succ_pos m))
    rwa [outTransfer_self,matApp_one,(hc.2 o).2.2.2.2.1,Real.log_one,neg_zero] at h0
  dsimp only [E_m,P_m] at hn ⊢
  rw [he] at hn ⊢
  obtain ⟨h1,h2,h3,_⟩ := hr.2.2 m hm
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_recordBound hB) (exp_pos _).le),
    h2.trans (mul_le_mul_of_nonneg_right (le_recordBound hB) (exp_pos _).le),
    h3.trans (mul_le_mul_of_nonneg_right (le_recordBound hB)
      (Real.rpow_nonneg (add_nonneg zero_le_two hn) _))⟩

lemma HasRecordStop.hDA_bd (hr : HasRecordStop F k orb (e o) o g l B N)
    (hc : IsConsistentSectionOrbit F k orb h e) (hB : 1 ≤ B) :
    ∀ m < N, ∀ v : ℝ × ℝ, eucOpNorm (outwardStepD2 F k orb o g m v) ≤
      recordBound B * (2 + (m : ℝ)) ^ recordBound B * norm2 v := by
  intro m hm v
  let j := if g then m+1 else m
  let i := if g then o - ((m+1 : ℕ) : ℤ) else o + (m : ℤ)
  have hji : outwardDate o g j = i := by cases g <;> rfl
  have hbj := (hr.2.2 j (by dsimp [j]; split <;> omega)).2.2.2
  change (F.sec k).stepBound (orb (outwardDate o g j)) ≤ _ at hbj
  rw [hji] at hbj
  have hz := (hc.2 i).2.2.2.2.2.2
  have ht := (outwardStepD2_norm_le (F := F) (k := k) (orb := orb) (m := m)
    (o_start := o) (goNeg := g) (fun t => (hc.2 t).2.2.2.1) ⟨hz.1,hz.2.2.2⟩).1 v
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have h0' : 0 ≤ B := by linarith
  have hmn : 0 ≤ 2 + (m:ℝ) := by linarith
  have hj : 2 + (j:ℝ) ≤ (2 + (m:ℝ)) ^ 2 := by
    have hj' : (j:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show j ≤ m+1 by dsimp [j]; split <;> omega)
    nlinarith
  have hz' : (F.sec k).stepBound (orb i) ≤ B * (2 + (m:ℝ)) ^ (2*B) := by
    rw [Real.rpow_mul hmn,Real.rpow_two]
    exact hbj.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hj h0') h0')
  have h16 : 16 * B ^ 2 ≤ recordBound B := by unfold recordBound; linarith
  have h4 : 2*B + 2*B ≤ recordBound B := by unfold recordBound; nlinarith
  calc 16 * (F.sec k).stepBound (orb i) ^ 2
      ≤ 16 * (B * (2 + (m:ℝ)) ^ (2*B)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_two.trans hz.1) hz' 2) (by norm_num)
    _ = (16 * B^2) * (2 + (m:ℝ)) ^ (2*B + 2*B) := by
      rw [Real.rpow_add (by positivity)]; ring
    _ ≤ _ := mul_le_mul h16 (Real.rpow_le_rpow_of_exponent_le (by linarith) h4)
      (by positivity) (by linarith [le_recordBound hB])

end RecordEstimates

lemma HasRecordStop.form_estimates {B : ℝ} (hB : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {k : ℝ} {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
      {o : ℤ} {g : Bool} {l : ℝ} {N : ℕ}, IsConsistentSectionOrbit F k orb h e →
      HasRecordStop F k orb (e o) o g l B N →
      let L := outwardLocalForm N (outwardStepMat F k orb o g) (outwardStepD2 F k orb o g) (e o)
      let Lc := outwardLocalFormC N (outwardStepMat F k orb o g) (outwardStepD2 F k orb o g) (e o)
      (∀ v : ℝ × ℝ, |L v| ≤ A * norm2 v) ∧
      (∀ v : ℂ × ℂ, ‖Lc v‖ ≤ A * norm2C v) := by
  let D := recordBound B
  let a := (985 / 1000 : ℝ) * D ^ (-(3 / 4 : ℝ))
  let A := max 1 (∑' m : ℕ, (D ^ 3 * D * Real.exp 2) * (2 + (m : ℝ)) ^ D *
      Real.exp (-a * (m : ℝ) ^ (3 / 4 : ℝ)))
  have hA : 1 ≤ A := le_max_left _ _
  have h0 : 0 ≤ A := zero_le_one.trans hA
  have hD := hB.trans (le_recordBound hB)
  refine ⟨2*A,by linarith,?_⟩
  intro k orb h e o g l N hc hr L Lc
  have h := (abs_outwardLocalForm_le hD hD (hc.2 o).2.2.2.2.1 (hr.hrec hc hB) (hr.hDA_bd hc hB)).2
  have hL : ∀ v : ℝ × ℝ, |L v| ≤ A * norm2 v := fun v =>
    (h v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  refine ⟨fun v => (hL v).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)),?_⟩
  intro v
  have hb₁ : |L (1,0)| ≤ A := by simpa [norm2,normSq2] using hL (1,0)
  have hb₂ : |L (0,1)| ≤ A := by simpa [norm2,normSq2] using hL (0,1)
  change ‖(L (1,0) : ℂ)*v.1 + (L (0,1) : ℂ)*v.2‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  calc _ ≤ A * norm2C v + A * norm2C v :=
          add_le_add (mul_le_mul hb₁ ((norm_fst_le v).trans (Step2.norm_le_norm2C v)) (norm_nonneg _) h0)
            (mul_le_mul hb₂ ((norm_snd_le v).trans (Step2.norm_le_norm2C v)) (norm_nonneg _) h0)
       _ = _ := by ring

section MainBounds

variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}

theorem mainForm_bounds (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop,
      (∀ v, |mainForm hω isP r c n v| ≤ A * norm2 v) ∧
      (∀ v, ‖mainFormC hω isP r c n v‖ ≤ A * norm2C v) := by
  obtain ⟨_,n₀,hB,_,h⟩ := hω.array_laws.choose_spec
  obtain ⟨A,hA,hL⟩ := HasRecordStop.form_estimates (F := F) hB
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop n₀,mainStop_spec hω isP hr hc] with n hn hs
  exact hL ((h n hn).2.2.2.2.2.2.2.2.2 r hr c hc).1 hs

end MainBounds

end

end SmallParameterStandardMap.R22.Step6
