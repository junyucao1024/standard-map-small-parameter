module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3a1_HeightFrameDefs

@[expose] public section

/-!
# Real transfer comparison on a scale disk

A nearby genuine orbit, matched in a local lift at a single date, follows the real
slice of the holomorphic displacement disk throughout the segment. The entrywise
derivative estimate gives relative error at most `2ε` in the Euclidean operator norm.
The bound also holds when the anchor lies at either endpoint.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped Matrix

noncomputable section

private lemma perturb_cNorm_ofReal (x : ℝ × ℝ) :
    cNorm ((x.1 : ℂ), (x.2 : ℂ)) = norm2 x := by
  simp only [cNorm, cNormSq, norm2, normSq2, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Convert the coordinatewise disk estimate directly to an operator norm estimate
using the real restriction of the complex matrix action. -/
private lemma perturb_opNorm_of_complex_entries {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p q, ‖(A p q : ℂ) - (B p q : ℂ)‖ ≤ δ) :
    eucOpNorm (A - B) ≤ 2 * δ := by
  have hC : ∀ p q, ‖cMatOfReal (A - B) p q‖ ≤ δ := by
    intro p q
    simpa only [cMatOfReal, Matrix.map_apply, Matrix.sub_apply, Complex.ofReal_sub] using h p q
  refine eucOpNorm_le_of_bound _ (by positivity) fun v => ?_
  have heq : cMatApp (cMatOfReal (A - B)) ((v.1 : ℂ), (v.2 : ℂ)) =
      (((matApp (A - B) v).1 : ℂ), ((matApp (A - B) v).2 : ℂ)) := by
    simp only [cMatApp, cMatOfReal, Matrix.map_apply, matApp,
      Complex.ofReal_add, Complex.ofReal_mul]
  have hle := cNorm_cMatApp_le_of_entry_le hδ hC ((v.1 : ℂ), (v.2 : ℂ))
  rwa [heq, perturb_cNorm_ofReal, perturb_cNorm_ofReal] at hle

/-- The final date also lies strictly inside its own step ball. This is needed to
identify the last derivative, including on segments read backwards. -/
private lemma perturb_inside_step {B ε : ℝ} (hB : 2 ≤ B) (hstep : B * ε ≤ 1 / 100)
    {z : ℂ × ℂ} (hz : cNorm z ≤ 2 * ε) (hre : z.1.im = 0 ∧ z.2.im = 0) :
    z.1.re ^ 2 + z.2.re ^ 2 < B⁻¹ ^ 2 ∧ |z.2.re| < B⁻¹ := by
  have hBp : 0 < B := by linarith
  have hlt : cNorm z < B⁻¹ := by
    refine hz.trans_lt ?_
    rw [← one_div, lt_div_iff₀ hBp]
    linarith
  have hsq : z.1.re ^ 2 + z.2.re ^ 2 < B⁻¹ ^ 2 := by
    have h := (mem_cBall_iff (inv_pos.mpr hBp)).mpr hlt
    change ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < B⁻¹ ^ 2 at h
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      hre.1, hre.2] at h
    nlinarith
  refine ⟨hsq, ?_⟩
  have h2 : |z.2.re| ^ 2 < B⁻¹ ^ 2 := by
    rw [sq_abs]
    linarith [sq_nonneg z.1.re]
  nlinarith [abs_nonneg z.2.re, inv_pos.mpr hBp]

/-! ## Genuine orbits on the real slice -/

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (n : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s →
      p ∈ stepBall F k_s z → p ∈ B_lift n → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (n + 1))
    (hB_avoid : ∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n)
    {orb orb' : ℤ → Torus} {a b_end s₀ ext : ℤ} {W L m M ε : ℝ} {ζ : ℝ × ℝ}
    (horb : ∀ i, orb i ∈ F.goodCarrier k_s ∧
      orb (i + 1) = (F.sec k_s).returnMap (orb i))
    (horb' : ∀ i, orb' i ∈ F.goodCarrier k_s ∧
      orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    (hnotB : orb' s₀ ∉ B_torus)
    (hdisk : HasScaleTransferDisks F k_s orb ext W L)
    (hm : L ≤ m) (hm0 : 0 ≤ m) (ha : a ≤ s₀) (hb : s₀ ≤ b_end)
    (hwL : ((a - ext).natAbs : ℝ) ≤ W * m ^ (4 / 3 : ℝ))
    (hwR : ((b_end - ext).natAbs : ℝ) ≤ W * m ^ (4 / 3 : ℝ))
    (hM : ∀ i, a ≤ i → i ≤ b_end →
      eucOpNorm (transferMat (F.sec k_s).returnDeriv orb s₀ i) ≤ M)
    (hstep : ∀ i, a ≤ i → i ≤ b_end → (F.sec k_s).stepBound (orb i) * ε ≤ 1 / 100)
    (hsmall : Real.exp (m ^ (9 / 10 : ℝ)) * M * norm2 ζ ≤ ε)
    (hε : ε < 1 / 100)
    (hsh : (F.sec k_s).sheet (orb' s₀) = (F.sec k_s).sheet (orb s₀))
    (hen : (F.sec k_s).energy (orb' s₀) - (F.sec k_s).energy (orb s₀) = ζ.2)
    (hph : ∃ k_int : ℤ, F.phaseLift k_s (orb' s₀) + (k_int : ℝ) -
      F.phaseLift k_s (orb s₀) = ζ.1)

include SD hB0 hB_step hB_avoid horb horb' hnotB hdisk hm hm0 ha hb hwL hwR
  hM hstep hsmall hε hsh hen hph

/-- Simultaneous control of the transfer error and lifted displacement for every
date on the segment. The constants involve the central transfer to that date. -/
theorem real_displacement_and_transfer_change_le :
    ∀ i, a ≤ i → i ≤ b_end →
      eucOpNorm (transferMat (F.sec k_s).returnDeriv orb' s₀ i -
        transferMat (F.sec k_s).returnDeriv orb s₀ i) ≤
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb s₀ i) * (2 * ε) ∧
      (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (orb i) ∧
      ∃ k_int : ℤ, norm2 (F.phaseLift k_s (orb' i) + (k_int : ℝ) - F.phaseLift k_s (orb i),
        (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (orb i)) ≤
          eucOpNorm (transferMat (F.sec k_s).returnDeriv orb s₀ i) * (1 + 2 * ε) * norm2 ζ := by
  let T (i : ℤ) := transferMat (F.sec k_s).returnDeriv orb s₀ i
  let I := Finset.Icc a b_end
  have hmem : s₀ ∈ I := Finset.mem_Icc.mpr ⟨ha, hb⟩
  let K := I.sup' ⟨s₀, hmem⟩ (fun i => eucOpNorm (T i))
  let u := m ^ (9 / 10 : ℝ)
  let rad := Real.exp (-u) / K
  let z : ℂ × ℂ := ((ζ.1 : ℂ), (ζ.2 : ℂ))
  have hz : cNorm z = norm2 ζ := perturb_cNorm_ofReal _
  have hT : ∀ i ∈ I, eucOpNorm (T i) ≤ K :=
    fun i hi => Finset.le_sup' (f := fun j => eucOpNorm (T j)) hi
  have hK : 0 < K := by
    have hdet : 1 ≤ |(T s₀).det| := by simp [T, transferMat, forwardTransfer]
    exact zero_lt_one.trans_le ((one_le_eucOpNorm_of_det_abs_ge_one hdet).trans (hT _ hmem))
  have hKM : K ≤ M := Finset.sup'_le _ _ fun i hi =>
    hM i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hscale : Real.exp u * K * cNorm z ≤ ε := by
    refine le_trans ?_ hsmall
    rw [← hz]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKM (Real.exp_pos _).le)
      (cNorm_nonneg z)
  have hε0 : 0 ≤ ε :=
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le hK.le) (cNorm_nonneg z)).trans hscale
  have hrad : 0 < rad := div_pos (Real.exp_pos _) hK
  have hzrad : z ∈ cBall rad := by
    rw [mem_cBall_iff hrad, show rad = Real.exp (-u) / K from rfl, lt_div_iff₀ hK,
      ← mul_lt_mul_iff_right₀ (Real.exp_pos u), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith only [hscale, hε]
  obtain ⟨Φ, DΦ, hanc, hreg, hrec, hder⟩ := hdisk m hm a b_end s₀ ha hb hwL hwR
  have hpoint : ∀ i ∈ I, cNorm (Φ i z) ≤ eucOpNorm (T i) * (1 + 2 * ε) * cNorm z := by
    intro i hi
    obtain ⟨hzero, hdiff, _, hjac⟩ := hreg i hi
    have h := (single_block_holomorphic_error (T_ai := T i) (m := m) (DΦi := DΦ i)
      hrad hK.le hzero hdiff hjac (hder i hi) hzrad).2
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by dsimp only [u] at hscale; linarith only [hscale])
        (norm_nonneg _)) (cNorm_nonneg _))
  have hsize : ∀ i ∈ I, cNorm (Φ i z) ≤ 2 * ε := by
    have hu : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr (Real.rpow_nonneg hm0 _)
    have hKz : K * cNorm z ≤ ε := by
      rw [mul_assoc] at hscale
      exact (le_mul_of_one_le_left (mul_nonneg hK.le (cNorm_nonneg z)) hu).trans hscale
    intro i hi
    calc cNorm (Φ i z)
        ≤ eucOpNorm (T i) * (1 + 2 * ε) * cNorm z := hpoint i hi
      _ ≤ K * 2 * cNorm z := mul_le_mul_of_nonneg_right
          (mul_le_mul (hT i hi) (by linarith only [hε]) (by positivity) hK.le) (cNorm_nonneg z)
      _ ≤ 2 * ε := by linarith only [hKz]
  have hreal : ∀ i, a ≤ i → i ≤ b_end → (Φ i z).1.im = 0 ∧ (Φ i z).2.im = 0 :=
    fun i hi hj => (hreg i (Finset.mem_Icc.mpr ⟨hi, hj⟩)).2.2.1 ζ.1 ζ.2 hzrad
  have hinside (i : ℤ) (hi : a ≤ i) (hj : i ≤ b_end) := perturb_inside_step
    (SD.germ_spec (horb i).1).1 (hstep i hi hj)
    (hsize i (Finset.mem_Icc.mpr ⟨hi, hj⟩)) (hreal i hi hj)
  have hmatch := real_branch_consistency_seg SD hB0 hB_step hB_avoid ha hb horb horb'
    hnotB (Z := fun i => Φ i z) hreal (fun i hi hj => (hinside i hi hj).1)
    (fun i hi hj => (hrec i hi hj z hzrad).2)
    (by rw [hanc z hzrad]; exact ⟨hsh, hen, hph⟩)
  have hJ := holo_seg_jacobian_eq_transferMat SD ha hb horb horb'
    (Ψ := Φ) (DΨ := DΦ) (r_rad := rad) hanc (fun i hi => (hreg i hi).2.1)
    (fun i hi => (hreg i hi).2.2.2) hrec hzrad (by
      intro i hi hj
      obtain ⟨hre₁, hre₂⟩ := hreal i hi hj
      obtain ⟨hsh', hen', hph'⟩ := hmatch i hi hj
      exact ⟨hre₁, hre₂, hsh', hen', hph', (hinside i hi hj).2⟩)
  intro i hi hj
  have hI : i ∈ I := Finset.mem_Icc.mpr ⟨hi, hj⟩
  obtain ⟨hsh', hen', k, hk⟩ := hmatch i hi hj
  refine ⟨?_, hsh', k, ?_⟩
  · have hentries : ∀ p q, ‖((transferMat (F.sec k_s).returnDeriv orb' s₀ i p q : ℝ) : ℂ) -
        (T i p q : ℂ)‖ ≤ eucOpNorm (T i) * ε := by
      intro p q
      have hh := hder i hI z hzrad p q
      rw [hJ i hI] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hscale (norm_nonneg _))
    have hδ : 0 ≤ eucOpNorm (T i) * ε := mul_nonneg (norm_nonneg _) hε0
    exact (perturb_opNorm_of_complex_entries hδ hentries).trans_eq (by dsimp only [T]; ring)
  · rw [hk, hen', ← hz]
    have hre := hreal i hi hj
    have heq : norm2 ((Φ i z).1.re, (Φ i z).2.re) = cNorm (Φ i z) := by
      simp only [norm2, normSq2, cNorm, cNormSq, Complex.sq_norm, Complex.normSq_apply,
        hre.1, hre.2, mul_zero, add_zero]
      rw [pow_two, pow_two]
    rw [heq]
    exact hpoint i hI

/-- Relative transfer change on the entire segment of a genuine nearby orbit. -/
theorem real_transfer_change_le :
    ∀ i, a ≤ i → i ≤ b_end →
      eucOpNorm (transferMat (F.sec k_s).returnDeriv orb' s₀ i -
        transferMat (F.sec k_s).returnDeriv orb s₀ i) ≤
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb s₀ i) * (2 * ε) :=
  fun i hi hj => (real_displacement_and_transfer_change_le SD hB0 hB_step hB_avoid
    horb horb' hnotB hdisk hm hm0 ha hb hwL hwR hM hstep hsmall hε hsh hen hph i hi hj).1

end

end SmallParameterStandardMap.TwoPeak.R18
