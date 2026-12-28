module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b3_AnchorTail

@[expose] public section

/-!
# R22 Step 6a2c2b2b4. Matching on the signed exterior window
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

/-- Both smallness requirements for the second trajectory at a particular step. -/
def SmallWindowStep (B₁ B₂ : ℝ) (u v : ℂ × ℂ) : Prop :=
  (norm2C u < (4 * B₁ ^ 2)⁻¹ ∧ norm2C v < (4 * B₁ ^ 2)⁻¹) ∧
  (norm2C u < (4 * B₂ ^ 2)⁻¹ ∧ norm2C v < (4 * B₂ ^ 2)⁻¹)

lemma SmallWindowStep.zero {B₁ B₂ : ℝ} (h₁ : 2 ≤ B₁) (h₂ : 2 ≤ B₂) :
    SmallWindowStep B₁ B₂ 0 0 := by
  have ha : 0 < B₁ := by linarith
  have hb : 0 < B₂ := by linarith
  simp only [SmallWindowStep, norm2C, Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, and_self]
  constructor <;> positivity

private lemma half_inv_sq_add {B a b : ℝ} (ha : a < (4 * B ^ 2)⁻¹)
    (hb : b < (4 * B ^ 2)⁻¹) : a + b < (2 * B ^ 2)⁻¹ := by
  have he : (4 * B ^ 2)⁻¹ + (4 * B ^ 2)⁻¹ = (2 * B ^ 2)⁻¹ := by
    rw [mul_inv, mul_inv]
    ring
  exact (add_lt_add ha hb).trans_eq he

lemma SmallWindowStep.deep {z₁ z₂ w₁ w₂ : Torus} {u₁ u₂ v₁ v₂ : ℂ × ℂ}
    (h : SmallWindowStep ((F.sec k).stepBound z₁) ((F.sec k).stepBound z₂) u₂ v₂)
    (ha : norm2C u₁ < (4 * ((F.sec k).stepBound z₁) ^ 2)⁻¹ ∧
          norm2C v₁ < (4 * ((F.sec k).stepBound z₁) ^ 2)⁻¹) :
    ComparisonStep F k z₁ w₁ z₂ w₂ u₁ v₁ u₂ v₂ := by
  refine Or.inl ⟨half_inv_sq_add ha.1 h.1.1, half_inv_sq_add ha.2 h.1.2, ?_, ?_⟩
  · exact le_add_of_nonneg_right (norm2C_nonneg u₂) |>.trans_lt (half_inv_sq_add h.2.1 h.2.1)
  · exact le_add_of_nonneg_right (norm2C_nonneg v₂) |>.trans_lt (half_inv_sq_add h.2.2 h.2.2)

private lemma small_step_norm {u : ℂ × ℂ} {B : ℝ} (hB : 2 ≤ B)
    (hu : norm2C u < (4 * B ^ 2)⁻¹) :
    |u.2.re| ≤ 1 ∧ ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 < B⁻¹ ^ 2 := by
  have hp : 0 < B := by linarith
  have hb : norm2C u < B⁻¹ :=
    hu.trans ((inv_lt_inv₀ (by positivity) hp).mpr (by nlinarith))
  refine ⟨(Complex.abs_re_le_norm _).trans ((norm_snd_le u).trans
    ((Step2.norm_le_norm2C u).trans (hb.le.trans (inv_le_one_of_one_le₀ (by linarith))))), ?_⟩
  rw [← norm2C_sq]
  exact pow_lt_pow_left₀ hb (norm2C_nonneg u) (by decide)

private lemma small_step_diff {z : Torus} {u : ℂ × ℂ} {M₀ C₁ : ℝ}
    (R : LiftRules F k M₀ C₁) (hz : z ∈ F.goodCarrier k)
    (hu : norm2C u < (4 * ((F.sec k).stepBound z) ^ 2)⁻¹) :
    DifferentiableAt ℂ (centeredSectionLiftStep F k z) u := by
  have hg := R.hgerm_gc z hz
  exact hg.2.2.2.2.2.differentiableAt
    ((isOpen_lt (show Continuous (fun v : ℂ × ℂ => ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) by fun_prop)
      continuous_const).mem_nhds (small_step_norm hg.2.1 hu).2)

lemma chartIndex_next (o i : ℤ) (f : Bool) :
    chartIndex o f (i+1) = if f then chartIndex o f i + 1 else chartIndex o f i - 1 := by
  cases f <;> simp [chartIndex] <;> omega

lemma chartIndex_abs (o i : ℤ) (f : Bool) :
    (chartIndex o f i).natAbs = (i-o).natAbs := by
  cases f <;> simp [chartIndex]
  omega


variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}


namespace AnchorExtZData

variable {anc : AnchorArcData T deg M_idx ω idx isP} {K : ℕ}
  (E : AnchorExtZData T deg M_idx ω idx isP anc K)

def orbitU (n : ℕ) (s : ℝ) (i : ℤ) : ℂ × ℂ :=
  E.motion n (chartIndex (anc.EA.S.o_ext n) anc.EA.S.inwardFwd i) s

lemma orbitU_date (n : ℕ) (s : ℝ) (j : ℤ) :
    E.orbitU n s (chartDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd j) = E.motion n j s := by
  rw [orbitU,chartIndex_date]

lemma orbitU_nat (n : ℕ) (s : ℝ) (j : ℕ) :
    E.orbitU n s (inwardDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd j) = anc.u_ext n j s :=
  (E.orbitU_date n s (j:ℤ)).trans (E.motion_nat n j s)

lemma orbitU_ext : ∀ᶠ n in atTop, ∀ j : ℤ, |j| ≤ (K:ℤ) → ∀ s : ℝ, |s| < 4 →
    E.orbitU n s (chartDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd j) = E.u_ext_Z n j s := by
  have hf := (eventually_all_finset (Finset.Icc (-(K:ℤ)) (K:ℤ))).mpr fun j hj =>
    E.motion_ext j (abs_le.mpr (Finset.mem_Icc.mp hj))
  filter_upwards [hf] with n hn j hj s hs
  rw [E.orbitU_date, hn j (Finset.mem_Icc.mpr (abs_le.mp hj)) s hs]

lemma motion_real_ev : ∀ᶠ n in atTop, ∀ j : ℤ, -(K:ℤ) ≤ j → j ≤ anc.EA.armLen n →
    ∀ s : ℝ, |s| < 4 → realPair (E.motion n j s) := by
  have hf := (eventually_all_finset (Finset.Icc (-(K:ℤ)) (K:ℤ))).mpr fun j hj =>
    E.hu_ev j (abs_le.mpr (Finset.mem_Icc.mp hj))
  filter_upwards [hf, anc.harm_full 4 (by norm_num)] with n hn ha j hj hj' s hs
  by_cases hj0 : j < 0
  · rw [motion, ite_eq_left hj0]
    exact (hn j (Finset.mem_Icc.mpr ⟨hj, by omega⟩)).2.2 s (by linarith)
  rw [motion, ite_eq_right hj0]
  exact (ha.2.1 j.toNat (by omega)).2.2 s hs

lemma motion_step_ev : ∀ᶠ n in atTop, ∀ j : ℤ, -(K:ℤ) ≤ j → j < anc.EA.armLen n →
    ∀ s : ℝ, |s| < 4 →
      let u := fun j => E.motion n j s
      let z := fun j => anc.EA.S.orb n (chartDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd j)
      if anc.EA.S.inwardFwd then centeredSectionLiftStep F (anc.EA.S.ks n) (z j) (u j) = u (j+1)
      else u j = centeredSectionLiftStep F (anc.EA.S.ks n) (z (j+1)) (u (j+1)) := by
  have hf := (eventually_all_finset (Finset.Ico (-(K:ℤ)) (K:ℤ))).mpr fun j hj =>
    E.hstep_ev j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  have he := (eventually_all_finset (Finset.Icc (-(K:ℤ)) (K:ℤ))).mpr fun j hj =>
    E.motion_ext j (abs_le.mpr (Finset.mem_Icc.mp hj))
  filter_upwards [hf, he, anc.harm_full 4 (by norm_num)] with n hn he' ha j hj hj' s hs
  dsimp only
  by_cases hj0 : j < 0
  · rw [he' j (Finset.mem_Icc.mpr ⟨hj,by omega⟩) s hs,
        he' (j+1) (Finset.mem_Icc.mpr (by omega)) s hs]
    exact hn j (Finset.mem_Ico.mpr ⟨hj,by omega⟩) s
      (by simpa [Metric.mem_ball] using (show |s| < 9/2 by linarith))
  obtain ⟨l,rfl⟩ : ∃ l : ℕ, j = l := ⟨j.toNat, by omega⟩
  have h := ha.2.2 l (by omega) s (by simpa [Metric.mem_ball])
  rw [← Nat.cast_succ, E.motion_nat, E.motion_nat]
  cases hf : anc.EA.S.inwardFwd <;> simpa [hf,chartDate,inwardDate] using h


lemma orbitU_step_ev : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 → ∀ i : ℤ,
    let j := chartIndex (anc.EA.S.o_ext n) anc.EA.S.inwardFwd
    (-(K:ℤ)) ≤ j i → j i ≤ anc.EA.armLen n → -(K:ℤ) ≤ j (i+1) → j (i+1) ≤ anc.EA.armLen n →
    E.orbitU n s (i+1) =
      centeredSectionLiftStep F (anc.EA.S.ks n) (anc.EA.S.orb n i) (E.orbitU n s i) := by
  filter_upwards [E.motion_step_ev] with n hn s hs i
  let j := chartIndex (anc.EA.S.o_ext n) anc.EA.S.inwardFwd i
  have hj : chartIndex (anc.EA.S.o_ext n) anc.EA.S.inwardFwd (i+1) =
      if anc.EA.S.inwardFwd then j+1 else j-1 := chartIndex_next _ _ _
  have he : chartDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd j = i := chartDate_index _ _ _
  dsimp only
  unfold orbitU
  rw [hj]
  change -(K:ℤ) ≤ j → j ≤ _ → _
  by_cases hf : anc.EA.S.inwardFwd = true
  · rw [ite_eq_left hf]
    intro hlo _ _ hhi
    have h := hn j hlo (by omega) s hs
    dsimp only at h
    rw [ite_eq_left hf,he] at h
    exact h.symm
  rw [ite_eq_right hf]
  intro _ hhi hlo _
  have h := hn (j-1) hlo (by omega) s hs
  dsimp only at h
  rw [ite_eq_right hf,sub_add_cancel,he] at h
  exact h

lemma orbitU_tail_ev (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx) :
    ∃ N : ℕ, ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 → ∀ i : ℤ,
      let j := chartIndex (anc.EA.S.o_ext n) anc.EA.S.inwardFwd
      let B := (F.sec (anc.EA.S.ks n)).stepBound (anc.EA.S.orb n i)
      N ≤ j i → j i ≤ anc.EA.armLen n → N ≤ j (i+1) → j (i+1) ≤ anc.EA.armLen n →
      norm2C (E.orbitU n s i) < (4 * B ^ 2)⁻¹ ∧ norm2C (E.orbitU n s (i+1)) < (4 * B ^ 2)⁻¹ := by
  obtain ⟨N,hN⟩ := anchor_deep_tail hω hi anc
  refine ⟨N,?_⟩
  filter_upwards [hN] with n hn s hs i
  dsimp only
  intro hi₁ hi₂ hi₃ hi₄
  let o := anc.EA.S.o_ext n
  let f := anc.EA.S.inwardFwd
  let j := min (chartIndex o f i) (chartIndex o f (i+1))
  have hj0 : (N:ℤ) ≤ j := le_min hi₁ hi₃
  have hj1 : j < anc.EA.armLen n := by
    have he := chartIndex_next o i f
    change chartIndex o f i ≤ _ at hi₂
    change chartIndex o f (i+1) ≤ _ at hi₄
    unfold j
    split at he <;> omega
  have h := hn j.toNat (by omega) (by omega) s hs
  have hdate : (if f then o + (j.toNat:ℤ) else o - ((j.toNat+1:ℕ):ℤ)) = i := by
    dsimp [j,chartIndex] at hj0 ⊢
    by_cases hf : f = true <;> simp [hf] at hj0 ⊢ <;> omega
  dsimp only at h
  rw [hdate, ← E.orbitU_nat, ← E.orbitU_nat] at h
  have hp : inwardDate o f j.toNat = (if f then i else i+1) ∧
      inwardDate o f (j.toNat+1) = (if f then i+1 else i) := by
    by_cases hf : f = true <;> simp [hf,inwardDate] at hdate ⊢ <;> omega
  rw [hp.1, hp.2] at h
  by_cases hf : f = true <;> simp only [hf, ↓reduceIte] at h
  · exact h
  · exact h.symm

private lemma fixed_step_ev (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hC : 0 < C) (j j' : ℤ) (hj : -(K:ℤ) ≤ j) (hj' : -(K:ℤ) ≤ j')
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ n in atTop, ∀ {M₀ C₁ : ℝ}, LiftRules F (anc.EA.S.ks n) M₀ C₁ →
      ∀ s : ℝ, |s| ≤ 7/2 →
      let k := anc.EA.S.ks n
      let z := anc.EA.S.orb n (chartDate (anc.EA.S.o_ext n) anc.EA.S.inwardFwd j)
      (F.sec k).stepBound z ≤ B → ∀ z' ∈ F.goodCarrier k, (F.sec k).stepBound z' ≤ B →
      ∀ u v : ℂ × ℂ, SmallWindowStep ((F.sec k).stepBound z) ((F.sec k).stepBound z') u v →
      ComparisonStep F k z ((F.sec k).returnMap z) z' ((F.sec k).returnMap z')
        (E.motion n j s) (E.motion n j' s) u v := by
  let S := anc.EA.S
  let ε := min (C/4) (2/B)
  have hε : 0 < ε := by unfold ε; positivity
  have he := sheet_and_action_returnMap_of_action_ge hSplit F S.hks_pos S.hks_lim S.hDp S.hDm hε
  filter_upwards [he, S.horb_good, E.motion_fixed_germ j hj hε, E.motion_fixed_germ j' hj' hε,
    S.hh_lim.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa))] with n hsh hg hu hv hsm
  intro M₀ C₁ R s hs
  dsimp only
  intro hb z' hz' hb' u v h
  let z := S.orb n (chartDate (S.o_ext n) S.inwardFwd j)
  have hz : z ∈ F.goodCarrier (S.ks n) := hg _
  have h1 := R.action_lower hz hb
  have h2 := R.action_lower hz' hb'
  have hC' : ε ≤ C/4 := min_le_left _ _
  have hB' : ε ≤ 2/B := min_le_right _ _
  have hzsm : ∀ w : ℂ × ℂ, norm2C w < (4*((F.sec (S.ks n)).stepBound z')^2)⁻¹ →
      |h_mult (S.ks n) * w.2.re| < ε := by
    intro w hw
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (small_step_norm (R.hgerm_gc z' hz').2.1 hw).1).trans_lt hsm
  refine Or.inr ⟨R.exteriorStep hz (hsh z hz (hB'.trans h1.1)).1
    ((hu s hs).1.trans_le hC') ((hv s hs).1.trans_le (hB'.trans h1.2)) (hu s hs).2, ?_⟩
  exact R.exteriorStep hz' (hsh z' hz' (hB'.trans h2.1)).1
    ((hzsm u h.2.1).trans_le hC') ((hzsm v h.2.2).trans_le (hB'.trans h2.2))
    (small_step_diff R hz' h.2.1)


/-- Matching and equality of the derivative of each forward step throughout any
subinterval of the extended arm. The second real motion need only be small at
the two endpoints of each step relative to the corresponding reciprocal radii. -/
theorem window_comparison (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (B : ℤ → ℝ) (hB : ∀ j, 0 < B j) :
    ∀ᶠ n in atTop,
      let k := anc.EA.S.ks n
      let orb₀ := anc.EA.S.orb n
      let j := chartIndex (anc.EA.S.o_ext n) anc.EA.S.inwardFwd
      ∀ {M₀ C₁ : ℝ}, LiftRules F k M₀ C₁ →
      ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}, IsConsistentSectionOrbit F k orb h e →
      ∀ {a b t : ℤ}, a ≤ t → t ≤ b →
      (∀ i ∈ Set.Icc a b, -(K:ℤ) ≤ j i ∧ j i ≤ anc.EA.armLen n) →
      (∀ i : ℤ, a ≤ i → i < b → (F.sec k).stepBound (orb₀ i) ≤ B (j i) ∧
                                 (F.sec k).stepBound (orb i) ≤ B (j i)) →
      ∀ (s : ℝ), |s| ≤ 7/2 → ∀ u : ℤ → ℂ × ℂ,
      (∀ i ∈ Set.Icc a b, realPair (u i)) →
      (∀ i : ℤ, a ≤ i → i < b →
        u (i + 1) = centeredSectionLiftStep F k (orb i) (u i) ∧
        SmallWindowStep ((F.sec k).stepBound (orb₀ i)) ((F.sec k).stepBound (orb i))
          (u i) (u (i+1))) →
      LiftMatch F k (orb₀ t) (orb t) (E.orbitU n s t) (u t) →
      (∀ i ∈ Set.Icc a b, LiftMatch F k (orb₀ i) (orb i) (E.orbitU n s i) (u i)) ∧
      (∀ i : ℤ, a ≤ i → i < b → fderiv ℂ (centeredSectionLiftStep F k (orb₀ i)) (E.orbitU n s i) =
        fderiv ℂ (centeredSectionLiftStep F k (orb i)) (u i)) := by
  obtain ⟨N,hN⟩ := E.orbitU_tail_ev hω hi
  let I := Finset.Icc (-(K:ℤ)) (N:ℤ)
  have hfix := (eventually_all_finset I).mpr fun j hj =>
    (eventually_all_finset I).mpr fun j' hj' =>
      E.fixed_step_ev hSplit hC j j' (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj').1 (hB j)
  filter_upwards [anc.EA.S.horb_good, anc.EA.S.horb_step, E.motion_real_ev, E.orbitU_step_ev,
    hN, hfix] with n hg ho hr hst htail hf
  dsimp only
  intro M₀ C₁ R orb h e hcons a b t hat htb hw hsb s hs u hur hus hmatch
  have hs' : |s| < 4 := by linarith
  refine R.mixed_match (orb₁ := anc.EA.S.orb n) (orb₂ := orb) (u₁ := E.orbitU n s)
    (u₂ := u) hat htb (fun i => ⟨hg i,(ho i).1⟩)
    (fun i => ⟨(hcons.2 i).1,(hcons.2 i).2.2.1⟩)
    (fun i hi => hr _ (hw i hi).1 (hw i hi).2 s hs') hur ?_
    (fun i h₁ h₂ => (hus i h₁ h₂).1) ?_ hmatch
  · intro i hai hib
    obtain ⟨hi,hj⟩ := hw i ⟨hai,hib.le⟩
    obtain ⟨hi',hj'⟩ := hw (i+1) ⟨by omega, by omega⟩
    exact hst s hs' i hi hj hi' hj'
  intro i hai hib
  obtain ⟨hi,hj⟩ := hw i ⟨hai,hib.le⟩
  obtain ⟨hi',hj'⟩ := hw (i+1) ⟨by omega, by omega⟩
  let j := chartIndex (anc.EA.S.o_ext n) anc.EA.S.inwardFwd
  have hsmall := (hus i hai hib).2
  by_cases hd : (N:ℤ) ≤ j i ∧ (N:ℤ) ≤ j (i+1)
  · exact hsmall.deep (htail s hs' i hd.1 hj hd.2 hj')
  have hsucc : j (i+1) = if anc.EA.S.inwardFwd then j i + 1 else j i - 1 :=
    chartIndex_next _ _ _
  have hu : j i ≤ (N:ℤ) ∧ j (i+1) ≤ (N:ℤ) := by split at hsucc <;> omega
  have hstep := hf (j i) (Finset.mem_Icc.mpr ⟨hi,hu.1⟩) (j (i+1))
    (Finset.mem_Icc.mpr ⟨hi',hu.2⟩) R s hs
  dsimp only [j] at hstep
  rw [chartDate_index] at hstep
  rw [(ho i).1, (hcons.2 i).2.2.1]
  exact hstep (hsb i hai hib).1 _ (hcons.2 i).1 (hsb i hai hib).2 _ _ hsmall

end AnchorExtZData
