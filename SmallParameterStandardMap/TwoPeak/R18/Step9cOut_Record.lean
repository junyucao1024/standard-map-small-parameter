module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cOut_Shift

@[expose] public section

/-!
# R18 Step 9c. Uniform outward records from good offsets

This is the trimmed-band version of Step 8a2c. We allow `b₀ ≤ 64 ℓ` and any prescribed
date-shift bound `K`. A single polynomial estimate controls both the last height jump
and the height-frame shear prefactor, uniformly for either temporal orientation.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open Set SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}

namespace Outward

def stepMax (B : ℝ) (K u : ℕ) : ℝ := B * (2 + (K : ℝ) + u) ^ B

def margin (B : ℝ) (K : ℕ) : ℝ := B + K * (2 * stepMax B K 0)

def overhead (B T : ℝ) (K : ℕ) : ℝ :=
  polyExpThresh (2 * B * (3 + (K : ℝ) + T) ^ (B + 1)) ((4 / 3 : ℝ) * (B + 1)) (1 / 1000)

variable {B T P : ℝ} {K u : ℕ} {o s : ℤ}

private lemma le_stepMax (hB : 1 ≤ B) (K u : ℕ) : B ≤ stepMax B K u :=
  le_mul_of_one_le_right (by linarith) (Real.one_le_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) u]) (by linarith))

private lemma stepMax_bound (hB : 1 ≤ B) {C_out : ℝ} (hc : stepMax B K 0 ≤ C_out) (u : ℕ) :
    stepMax B K u ≤ C_out * (2 + (u : ℝ)) ^ C_out := by
  have hbase : 2 + (K : ℝ) + u ≤ (2 + (K : ℝ) + (0 : ℕ)) * (2 + (u : ℝ)) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) u]
  have hBC := (le_stepMax hB K 0).trans hc
  calc
    _ ≤ B * ((2 + (K : ℝ) + (0 : ℕ)) * (2 + (u : ℝ))) ^ B :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by linarith)) (by linarith)
    _ = stepMax B K 0 * (2 + (u : ℝ)) ^ B := by
      rw [Real.mul_rpow (by positivity) (by positivity), stepMax, mul_assoc]
    _ ≤ _ := mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) u]) hBC) (by positivity) (by linarith)

private lemma overhead_nonneg (B T : ℝ) (K : ℕ) : 0 ≤ overhead B T K :=
  (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)

/-- Use the time bound at `u` to control all steps through the next date. -/
private lemma prefactor (hB : 1 ≤ B) (hT : 1 ≤ T) (hP : 0 ≤ P)
    (ht : (u : ℝ) ≤ T * (2 + P) ^ (4 / 3 : ℝ)) (K : ℕ) :
    2 * ((u : ℝ) + 1) * stepMax B K (u + 1) ≤
      Real.exp (overhead B T K + (1 / 1000 : ℝ) * P) := by
  let L := 2 + (K : ℝ) + ((u + 1 : ℕ) : ℝ)
  let A := 2 * B * (3 + (K : ℝ) + T) ^ (B + 1)
  let p := (4 / 3 : ℝ) * (B + 1)
  let E := overhead B T K
  have hE : 0 ≤ E := overhead_nonneg _ _ _
  have hp : 0 ≤ p := by unfold p; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hL : L ≤ (3 + (K : ℝ) + T) * (2 + P) ^ (4 / 3 : ℝ) := by
    have h1 : 1 ≤ (2 + P) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    unfold L
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hstep : 0 ≤ stepMax B K (u + 1) := zero_le_one.trans (hB.trans (le_stepMax hB _ _))
  calc
    _ ≤ 2 * L * stepMax B K (u + 1) := by
      apply mul_le_mul_of_nonneg_right _ hstep
      unfold L
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) K]
    _ = 2 * B * L ^ (B + 1) := by
      rw [Real.rpow_add_one (by unfold L; positivity)]
      change 2 * L * (B * L ^ B) = _
      ring
    _ ≤ 2 * B * ((3 + (K : ℝ) + T) * (2 + P) ^ (4 / 3 : ℝ)) ^ (B + 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold L; positivity) hL
        (by positivity)) (by positivity)
    _ = A * (2 + P) ^ p := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), ← mul_assoc]
    _ ≤ A * (2 + (E + P)) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hp) hA
    _ ≤ Real.exp ((1 / 1000 : ℝ) * (E + P)) :=
      poly_le_exp_of_ge hA hp (by norm_num) (le_add_of_nonneg_right hP)
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hE])

private lemma step_le (hB : 1 ≤ B)
    (hstep : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ B * (2 + ((t - o).natAbs : ℝ)) ^ B)
    {t : ℤ} (ht : (t - o).natAbs ≤ K + u) :
    (F.sec k).stepBound (orb t) ≤ stepMax B K u := by
  have hd : ((t - o).natAbs : ℝ) ≤ (K : ℝ) + u := by exact_mod_cast ht
  exact (hstep t).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith))

private lemma exp_abs_step (hcons : IsConsistentSectionOrbit F k orb h e) (t : ℤ) :
    Real.exp |h (t + 1) - h t| ≤ 2 * (F.sec k).stepBound (orb t) := by
  have hbound (a b' : ℤ) : Real.exp (h b' - h a) ≤
      eucOpNorm (transferMat (F.sec k).returnDeriv orb a b') := by
    have hm := norm2_matApp_le_eucOpNorm (transferMat (F.sec k).returnDeriv orb a b') (e a)
    rwa [transferMat_app_e hcons, norm2_smul_eq, abs_of_pos (Real.exp_pos _),
      (hcons.2 b').2.2.2.2.1, (hcons.2 a).2.2.2.2.1, mul_one, mul_one] at hm
  have hstep : eucOpNorm (transferMat (F.sec k).returnDeriv orb t (t + 1)) ≤
      2 * (F.sec k).stepBound (orb t) := by
    simpa [transferMat, forwardTransfer, eucOpNorm, sl2OpNorm] using
      returnDeriv_opNorm_le_two_stepBound_of_cons hcons t
  apply le_trans _ hstep
  rcases le_total (h t) (h (t + 1)) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hbound _ _
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
      eucOpNorm_transferMat_symm (fun j => (hcons.2 j).2.2.2.1)]
    exact hbound _ _

/-- A uniform height bound in a fixed date window about an exterior. -/
lemma height_near (hcons : IsConsistentSectionOrbit F k orb h e) (hB : 1 ≤ B)
    (hstep : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ B * (2 + ((t - o).natAbs : ℝ)) ^ B)
    {z : ℤ} (hz : (z - o).natAbs ≤ K) :
    |h z - h o| ≤ (K : ℝ) * (2 * stepMax B K 0) := by
  let n := (z - o).natAbs
  let l := min z o
  let R := 2 * stepMax B K 0
  have hR : 0 ≤ R := mul_nonneg zero_le_two (zero_le_one.trans (hB.trans (le_stepMax hB _ _)))
  have hdist := dist_le_range_sum_of_dist_le (f := fun j => h (l + (j : ℤ))) n (d := fun _ => R)
    (by
      intro j hj
      let t := l + (j : ℤ)
      have ht : (t - o).natAbs ≤ K + 0 := by unfold n at hj; unfold t l; omega
      have hb : Real.exp |h (t + 1) - h t| ≤ R :=
        (exp_abs_step hcons t).trans (mul_le_mul_of_nonneg_left (step_le hB hstep ht) zero_le_two)
      rw [Real.dist_eq, Nat.cast_succ, ← add_assoc, abs_sub_comm]
      linarith only [Real.add_one_le_exp |h (t + 1) - h t|, hb])
  rw [Real.dist_eq, Nat.cast_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show l + (n : ℤ) = max z o by unfold l n; omega] at hdist
  have he : |h z - h o| = |h l - h (max z o)| := by
    unfold l
    rcases le_total z o with hzo | hoz
    · rw [min_eq_left hzo, max_eq_right hzo]
    · rw [min_eq_right hoz, max_eq_left hoz, abs_sub_comm]
  rw [he]
  exact hdist.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) hR)

private lemma height_jump (hcons : IsConsistentSectionOrbit F k orb h e)
    (hB : 1 ≤ B) (hT : 1 ≤ T) (hP : 0 ≤ P)
    (hstep : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ B * (2 + ((t - o).natAbs : ℝ)) ^ B)
    (hs : (s - o).natAbs ≤ K) (goNeg : Bool)
    (ht : (u : ℝ) ≤ T * (2 + P) ^ (4 / 3 : ℝ)) :
    |h (date goNeg s (u + 1)) - h (date goNeg s u)| ≤ overhead B T K + (1 / 1000 : ℝ) * P := by
  let t := min (date goNeg s u) (date goNeg s (u + 1))
  have hdist : (t - o).natAbs ≤ K + (u + 1) := by
    unfold t date; cases goNeg <;> simp <;> omega
  have he : |h (date goNeg s (u + 1)) - h (date goNeg s u)| = |h (t + 1) - h t| := by
    unfold t date
    cases goNeg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_succ, ← add_assoc]
      rw [min_eq_left (by omega)]
    · simp only [↓reduceIte]
      rw [min_eq_right (by omega), show s - ((u + 1 : ℕ) : ℤ) + 1 = s - (u : ℤ) by omega,
        abs_sub_comm]
  rw [he, ← Real.exp_le_exp]
  refine (exp_abs_step hcons t).trans (le_trans ?_ (prefactor hB hT hP ht K))
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) u]) (step_le hB hstep hdist)
    (zero_le_two.trans (hcons.2 t).2.2.2.2.2.2.1) (by positivity)

private lemma transfer_bound (hcons : IsConsistentSectionOrbit F k orb h e)
    (hB : 1 ≤ B) (hT : 1 ≤ T) (hP : 0 ≤ P)
    (hstep : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ B * (2 + ((t - o).natAbs : ℝ)) ^ B)
    (hs : (s - o).natAbs ≤ K) (goNeg : Bool)
    (ht : (u : ℝ) ≤ T * (2 + P) ^ (4 / 3 : ℝ)) {A : ℝ}
    (hd : P - (h s - h (date goNeg s u)) ≤ (1 / 1000 : ℝ) * P + A)
    (hmin : ∀ j ≤ u, h s - h (date goNeg s j) ≤ P) :
    eucOpNorm (transferMat (F.sec k).returnDeriv orb s (date goNeg s u)) ≤
      Real.exp (A + overhead B T K) * Real.exp ((1005 / 1000 : ℝ) * P) := by
  have hraw := eucOpNorm_transferMat_le_of_stepMax hcons s (date goNeg s u)
    (m₀ := h s - P) (hB.trans (le_stepMax hB K (u + 1)))
    (by
      intro t h1 h2
      have hj : (t - s).natAbs ≤ u ∧ date goNeg s (t - s).natAbs = t := by
        unfold date at h1 h2 ⊢
        cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega
      have hb := hmin _ hj.1
      rw [hj.2] at hb
      linarith only [hb])
    (by
      intro t h1 h2
      apply step_le hB hstep
      unfold date at h1 h2
      cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> omega)
  rw [show (date goNeg s u - s).natAbs = u by unfold date; cases goNeg <;> simp] at hraw
  refine hraw.trans ((mul_le_mul_of_nonneg_right (prefactor hB hT hP ht K)
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hd, hP]

end Outward

open Outward

/-- Common bound for all outward records with date shifts at most `K`. -/
def outwardRecordConst (C_B C₃ C_B0 : ℝ) (m₀ K : ℕ) : ℝ :=
  let M := margin C_B K
  let T := shiftedTime (timeScale C_B0 m₀) M K
  max T (max (stepMax C_B K 0) (Real.exp (C₃ + 4 * M + overhead C_B T K)))

/-- Sufficient lower bound on the dyadic band for the shifted record estimates. -/
def outwardRecordCut (C_B C₃ C_B0 : ℝ) (m₀ K : ℕ) : ℝ :=
  let M := margin C_B K
  let T := shiftedTime (timeScale C_B0 m₀) M K
  32 * (100 * (M + 1) + 100 * (C₃ + overhead C_B T K))

/-- Outward records at either exterior at `x_off`, also valid at every start date within
`K` of that exterior. The final constant may be increased to a common array bound. -/
theorem isOutwardRecordAt_of_goodOffsetSet {M₀ M_area C₁ C₂ : ℝ}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D C_B C₃ C₄ C_B0 C₃0 C₄0 ρ β : ℝ} {GoodDisk GoodDisk0 : Set Torus} {m₀ m₀0 : ℕ}
    {x : LiftState Torus} {x_off : ℝ}
    (hD : 1 ≤ D) (hCB : 1 ≤ C_B) (hC3 : 0 ≤ C₃) (hCB0 : 1 ≤ C_B0)
    (hx : x ∈ GoodValleySelection SD SL D GoodDisk0 C_B0 C₃0 C₄0 m₀0 ρ β)
    (hq : (x, x_off) ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀)
    (htrim : (x, x_off) ∈ TrimmedOffsetDom SL)
    (hcons : IsConsistentSectionOrbit F k x.1 (SL.H x) x.2.1)
    (goNeg : Bool)
    (hstep_poly : ∀ t : ℤ, (F.sec k).stepBound (x.1 t) ≤
      C_B * (2 + ((t - lowerEndDate SL goNeg (x, x_off)).natAbs : ℝ)) ^ C_B)
    (ha0 : -x_off - SL.H x (lowerEndDate SL goNeg (x, x_off)) ∈ Icc 0 C_B)
    {K : ℕ} {o : ℤ} (hshift : (o - lowerEndDate SL goNeg (x, x_off)).natAbs ≤ K)
    (hcut : outwardRecordCut C_B C₃ C_B0 m₀ K ≤
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal)
    {C_out : ℝ} (hC : outwardRecordConst C_B C₃ C_B0 m₀ K ≤ C_out) :
    IsOutwardRecordAt F k x.1 (x.2.1 o) o goNeg
      (lowerBinEdge (valleySmallerRise (SL.H x) x.2.2).toReal - x_off) C_out := by
  let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
  let ℓ := lowerBinEdge b₀ - x_off
  let endpoint := lowerEndDate SL goNeg (x, x_off)
  let a := fun t => -x_off - SL.H x t
  let f := fun u => a (date goNeg o u) - a o
  let M := margin C_B K
  let T := shiftedTime (timeScale C_B0 m₀) M K
  let E := overhead C_B T K
  have hM : 1 ≤ M := by
    unfold M margin
    exact le_add_of_le_of_nonneg hCB (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two
      (zero_le_one.trans (hCB.trans (le_stepMax hCB K 0)))))
  have hT : 1 ≤ T := shiftedTime_ge_one (timeScale_ge_one _ _) hM K
  have hE : 0 ≤ E := overhead_nonneg _ _ _
  change max T (max (stepMax C_B K 0) (Real.exp (C₃ + 4 * M + E))) ≤ C_out at hC
  obtain ⟨hTC, hrest⟩ := max_le_iff.mp hC
  obtain ⟨hSC, hEC⟩ := max_le_iff.mp hrest
  obtain ⟨htrimℓ, i, htop, hgood⟩ :=
    offset_stop SD SL hD hCB hC3 hCB0 hx hq htrim goNeg ha0.1
  change dyadicBand b₀ / 32 < ℓ at htrimℓ
  change 32 * (100 * (M + 1) + 100 * (C₃ + E)) ≤ dyadicBand b₀ at hcut
  have hℓ : 100 * (M + 1) ≤ ℓ := by linarith only [htrimℓ, hcut, hC3, hE]
  have hℓ' : 100 * E ≤ ℓ := by linarith only [htrimℓ, hcut, hC3, hM]
  have hnear (z : ℤ) (hz : (z - endpoint).natAbs ≤ K) : |a z| ≤ M := by
    have ha : |a endpoint| ≤ C_B := by rw [abs_of_nonneg ha0.1]; exact ha0.2
    have hh := height_near hcons hCB hstep_poly hz
    rw [show a z = a endpoint + (SL.H x endpoint - SL.H x z) by unfold a; ring]
    exact (abs_add_le _ _).trans (add_le_add ha (by rwa [abs_sub_comm]))
  obtain ⟨n, hn, hbound⟩ := shifted_stop (a := a) (i := i) goNeg hC3 hM
    (timeScale_ge_one C_B0 m₀) hℓ hshift ha0.1 hnear htop hgood
  have hf (u : ℕ) : f u = SL.H x o - SL.H x (date goNeg o u) := by unfold f a; ring
  have hf0 : f 0 = 0 := by simp [hf, date]
  have hP (u : ℕ) : 0 ≤ record f u := hf0.ge.trans (le_record (Nat.zero_le _))
  obtain ⟨m, hmn, hmlo, hmhi⟩ := first_record (f := f) (ℓ := ℓ)
    (by linarith only [hℓ, hM]) hf0 hn (by
      intro u hu hp
      have hj := height_jump hcons hCB hT (hP u) hstep_poly hshift goNeg (hbound u hu.le).2
      rw [hf, hf]
      linarith only [hℓ', hp, (abs_le.mp hj).1, hP u])
  unfold IsOutwardRecordAt
  intro dateOf T_out E_out P_rec
  have hnorm (u : ℕ) : norm2 (E_out u) = Real.exp (-f u) := by
    dsimp only [E_out, T_out]
    rw [transferMat_app_e hcons, norm2_smul_eq, abs_of_pos (Real.exp_pos _),
      (hcons.2 (dateOf u)).2.2.2.2.1, mul_one, hf, neg_sub]
    rfl
  have heq : P_rec = record f := by
    have hh : (fun u => -Real.log (norm2 (E_out u))) = f := by
      funext u
      rw [hnorm, Real.log_exp, neg_neg]
    rw [← hh]
    rfl
  rw [heq]
  refine ⟨m, hmlo, hmhi, ?_⟩
  intro u hu
  obtain ⟨hd, ht⟩ := hbound u (hu.trans hmn)
  change record f u - f u ≤ (1 / 1000 : ℝ) * record f u + (C₃ + 4 * M) at hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnorm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hEC (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hd, hE, hP u]
  · rw [hf] at hd
    have hmin : ∀ j ≤ u, SL.H x o - SL.H x (date goNeg o j) ≤ record f u := by
      intro j hj
      rw [← hf]
      exact le_record hj
    exact (transfer_bound hcons hCB hT (hP u) hstep_poly hshift goNeg ht hd hmin).trans
      (mul_le_mul_of_nonneg_right hEC (Real.exp_pos _).le)
  · exact ht.trans (mul_le_mul_of_nonneg_right hTC
      (Real.rpow_nonneg (by linarith only [hP u]) _))
  · refine le_trans (step_le hCB hstep_poly ?_) (stepMax_bound hCB hSC u)
    change (date goNeg o u - endpoint).natAbs ≤ K + u
    unfold date endpoint
    cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

end

end SmallParameterStandardMap.TwoPeak.R18
