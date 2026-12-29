module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c1_ColumnJetDefs
public import SmallParameterStandardMap.Convergence.R22.Step5b_CurvedArrayTransverse

@[expose] public section

/-!
# R22 Step 6a3c4. Recovering the analytic frame at the valley

The valley motion is a constant affine change of the coordinate arc. The
projective scalar fixes the direction of its complementary vector. Pairing
with the velocity gives the scale, since the determinant is one.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}


open Real

private lemma recover_Z {Ω : Set ℂ} {Y Z : ℂ → ℂ × ℂ} {U : Matrix (Fin 2) (Fin 2) ℝ}
    {b : ℝ × ℝ} {x : ℝ} (hu : U.det ≠ 0)
    (hY : ∀ t, Y t = ofReal2 b + (exp x : ℂ) • matAppComplex U⁻¹ (Z t))
    (hd : DifferentiableOn ℂ Y Ω)
    (hr : ∀ t : ℝ, (t : ℂ) ∈ Ω → realPair (Y t)) :
    DifferentiableOn ℂ Z Ω ∧ ∀ t : ℝ, (t : ℂ) ∈ Ω → realPair (Z t) := by
  have hz (t : ℂ) : Z t = (exp x : ℂ)⁻¹ • matAppComplex U (Y t - ofReal2 b) := by
    rw [hY,add_sub_cancel_left,matAppComplex_smul,← matAppComplex_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),matAppComplex_one,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')]
  have h := hd.sub (differentiableOn_const (ofReal2 b))
  constructor
  · have hd' : DifferentiableOn ℂ (fun t => matAppComplex U (Y t - ofReal2 b)) Ω :=
      ((h.fst.const_mul _).add (h.snd.const_mul _)).prodMk
        ((h.fst.const_mul _).add (h.snd.const_mul _))
    exact (hd'.const_smul (exp x : ℂ)⁻¹).congr fun t _ => hz t
  · intro t ht
    rw [hz,← (hr t ht).coe, matAppComplex_sub,matAppComplex_ofReal2,matAppComplex_ofReal2,
      ← Complex.ofReal_inv]
    simp [realPair, ofReal2]

/-- The scaled projection stays in the disk of radius `ε` about one. -/
lemma dot2C_close_unit {e : ℝ × ℝ} {w : ℂ × ℂ} {u : ℂ} {ε : ℝ}
    (he : norm2 e = 1) (hw : norm2C (u • w - ofReal2 e) ≤ ε) :
    ‖u * dot2C (ofReal2 e) w - 1‖ ≤ ε := by
  have h := norm_dot2C_le (ofReal2 e) (u • w - ofReal2 e)
  rw [norm2C_ofReal2,he,one_mul] at h
  have he' : dot2C (ofReal2 e) (ofReal2 e) = 1 := by
    have h1 := congrArg (· ^ 2) he
    rw [norm2, Real.sq_sqrt (normSq2_nonneg e),one_pow] at h1
    rw [dot2C_ofReal2,show dot2 e e = 1 by simpa [dot2,normSq2,sq] using h1,Complex.ofReal_one]
  rw [show u * dot2C (ofReal2 e) w - 1 = dot2C (ofReal2 e) (u • w - ofReal2 e) by
    rw [← he']; simp only [dot2C,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub]; ring]
  exact h.trans hw

private lemma recover_N {R x : ℝ} {N Z : ℂ → ℂ × ℂ} {A : ℂ → ℂ} {e : ℝ × ℝ}
    (he : norm2 e = 1) (hx : 0 < x)
    (hZ : DifferentiableOn ℂ Z (ball 0 R))
    (hZr : ∀ t : ℝ, (t : ℂ) ∈ ball 0 R → realPair (Z t))
    (hA : DifferentiableOn ℂ A (ball 0 R))
    (hAr : ∀ t : ℝ, |t| < R → (A t).im = 0)
    (heq : ∀ t, A t = (exp (2*x) : ℂ) * F_C_ratio e (N t))
    (hm : ∀ t ∈ ball (0 : ℂ) R, Step3.det2C (N t) (deriv Z t) = 1 ∧
      norm2C ((exp (-x) : ℂ) • N t - ofReal2 e) ≤ exp (-(8/1000 : ℝ)*x)) :
    DifferentiableOn ℂ N (ball 0 R) ∧ ∀ t : ℝ, (t : ℂ) ∈ ball 0 R → realPair (N t) := by
  let W := fun t => ofReal2 e + (A t / (exp (2*x) : ℂ)) • ofReal2 (rot90 e)
  let D := fun t => Step3.det2C (W t) (deriv Z t)
  have hWd : DifferentiableOn ℂ W (ball 0 R) :=
    (differentiableOn_const _).add ((hA.div_const _).smul_const _)
  have hd := hZ.deriv isOpen_ball
  have hDd : DifferentiableOn ℂ D (ball 0 R) :=
    (hWd.fst.mul hd.snd).sub (hWd.snd.mul hd.fst)
  have hformula (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      D t ≠ 0 ∧ N t = (D t)⁻¹ • W t := by
    let a := dot2C (ofReal2 e) (N t)
    have ha : a ≠ 0 := by
      intro hh
      have h := (dot2C_close_unit he (hm t ht).2).trans_lt
        (exp_lt_one_iff.mpr (by linarith : -(8/1000 : ℝ)*x < 0))
      rw [show dot2C (ofReal2 e) (N t) = 0 from hh,mul_zero,zero_sub,norm_neg,norm_one] at h
      exact lt_irrefl _ h
    have hw : a • W t = N t := by
      have he2 := congrArg (· ^ 2) he
      rw [norm2,Real.sq_sqrt (normSq2_nonneg _),one_pow] at he2
      have hec : (e.1 : ℂ)^2 + (e.2 : ℂ)^2 = 1 := by exact_mod_cast he2
      have hA' : A t / (exp (2*x) : ℂ) = Step3.det2C (ofReal2 e) (N t) / a := by
        rw [heq,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')]; rfl
      unfold W
      rw [hA',smul_add,smul_smul,mul_div_cancel₀ _ ha]
      apply Prod.ext <;> simp only [a,dot2C,Step3.det2C,ofReal2,rot90,Prod.fst_add,Prod.snd_add,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_neg]
      · linear_combination (N t).1 * hec
      · linear_combination (N t).2 * hec
    have haD : a * D t = 1 := by
      unfold D; rw [← Step3.det2C_smul_left,hw,(hm t ht).1]
    exact ⟨right_ne_zero_of_mul_eq_one haD, by rw [← eq_inv_of_mul_eq_one_left haD,hw]⟩
  refine ⟨((hDd.inv (fun t ht => (hformula t ht).1)).smul hWd).congr
    (fun t ht => (hformula t ht).2),?_⟩
  intro t ht
  have ht' : |t| < R := by simpa [mem_ball] using ht
  have hw : realPair (W t) := by
    have hq : (A t / (exp (2*x) : ℂ)).im = 0 := by rw [Complex.div_ofReal_im,hAr t ht',zero_div]
    simp only [W,realPair,ofReal2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Complex.add_im,Complex.mul_im,Complex.ofReal_im,hq]
    simp
  have hz : realPair (deriv Z t) :=
    deriv_pair_im_zero_of_real hZ (fun y hy => hZr y (by simpa [mem_ball] using hy)) ht'
  have hi : (D t).im = 0 := by simp [D,Step3.det2C, hw.1,hw.2,hz.1,hz.2]
  rw [(hformula _ ht).2]
  simp [realPair, hw.1,hw.2,Complex.inv_im,hi]

/-- Holomorphicity and real values on the entire anchor disk, on either side. -/
theorem anchor_N_Z_regular
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {D_exc : Set ℝ} {M_idx idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) {isP : Bool} (_hidx : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx isP) :
    ∀ᶠ n in atTop,
      let Ω := ball (0 : ℂ) (exp (deg.c_disk * T.x_off n ω))
      DifferentiableOn ℂ (anc.Z_in n) Ω ∧ DifferentiableOn ℂ (anc.N_vec n) Ω ∧
      ∀ t : ℝ, (t : ℂ) ∈ Ω → realPair (anc.Z_in n t) ∧ realPair (anc.N_vec n t) := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [anc.hmain_ev,eventually_ge_atTop n₀,
    (goodOmega_x_off_top hω).1.eventually (eventually_gt_atTop 0)] with n hn hn₀ hx
  have h₀ := (hlaw n hn₀).cell 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have he : norm2 (valleyE0 T ω n) = 1 := (h₀.consistent.2 0).2.2.2.2.1
  have hu : (valleyU T ω n).det ≠ 0 := by
    rw [valleyU,colMat_det]
    exact h₀.transverse
  have ha := hn.scalar_diff
  have har := hn.scalar_real
  have hy := hn.arc_diff
  have hyr := hn.arc_real
  have hp := hn.transfer
  obtain ⟨hz,hzr⟩ := recover_Z hu (anc.hY_def n) hy
    (fun t ht => hyr t (by simpa [mem_ball] using ht))
  obtain ⟨hd,hr⟩ := recover_N he hx hz hzr ha har (anc.hA_def n)
    (fun t ht => ⟨(hp t ht).2.2.2.2.1,(hp t ht).2.2.2.2.2.1⟩)
  exact ⟨hz,hd,fun t ht => ⟨hzr t ht,hr t ht⟩⟩

end

end SmallParameterStandardMap.R22.Step6
