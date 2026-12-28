module

public import SmallParameterStandardMap.Excursions.StageData

@[expose] public section

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter Metric
open scoped ENNReal BigOperators Topology Matrix

/-! ### 3. Multi-step holomorphic germ continuation and real/complex branch shift invariance -/

section StageGerms

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
variable {F : ReturnGeomFamily d_plus d_minus h_mult b C}

private lemma ofReal_prod_mem_cBall {u v r : ℝ} (h : u ^ 2 + v ^ 2 < r ^ 2) :
    ((u : ℂ), (v : ℂ)) ∈ cBall r := by
  change ‖(u : ℂ)‖ ^ 2 + ‖(v : ℂ)‖ ^ 2 < r ^ 2
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- Radial mean-value bound in `cNorm`: if `g : ℂ × ℂ → ℂ × ℂ` is holomorphic on `cBall R` (`0 < R`),
vanishes at `(0, 0)`, and satisfies `cNorm (fderiv ℂ g u w) ≤ K * cNorm w` (`0 ≤ K`) on `cBall R`,
then `cNorm (g ζ) ≤ K * cNorm ζ` for all `ζ ∈ cBall R`. -/
lemma cNorm_le_of_fderiv_cNorm_le {g : ℂ × ℂ → ℂ × ℂ} {R K : ℝ}
    (hR : 0 < R) (_hK : 0 ≤ K)
    (hg : DifferentiableOn ℂ g (cBall R))
    (hg0 : g (0, 0) = (0, 0))
    (hder : ∀ u ∈ cBall R, ∀ w : ℂ × ℂ, cNorm (fderiv ℂ g u w) ≤ K * cNorm w) :
    ∀ ζ ∈ cBall R, cNorm (g ζ) ≤ K * cNorm ζ := by
  intro ζ hζ
  let γ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t => toEucC2 (g ((t : ℂ) • ζ))
  have hmem_seg : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) • ζ) ∈ cBall R := by
    intro t ht
    rw [mem_cBall_iff hR] at hζ ⊢
    rw [cNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * cNorm ζ ≤ 1 * cNorm ζ := mul_le_mul_of_nonneg_right ht.2 (cNorm_nonneg ζ)
      _ < R := by rw [one_mul]; exact hζ
  let toEucCLM : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := toEucC2
        map_add' := toEucC2_add
        map_smul' := fun r v => by
          have : (r : ℝ) • v = ((r : ℂ) • v) := by ext <;> simp [Complex.real_smul]
          rw [this, toEucC2_smul]
          ext i; fin_cases i <;> simp [Complex.real_smul] }
  have hhasDeriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt γ (toEucC2 (fderiv ℂ g ((t : ℂ) • ζ) ζ)) t := by
    intro t ht
    have hpt : ((t : ℂ) • ζ) ∈ cBall R := hmem_seg t ht
    have hd_g : HasFDerivAt g (fderiv ℂ g ((t : ℂ) • ζ)) ((t : ℂ) • ζ) :=
      (hg.differentiableAt ((isOpen_cBall R).mem_nhds hpt)).hasFDerivAt
    have hd_c : HasDerivAt (fun u : ℂ => g (u • ζ)) (fderiv ℂ g ((t : ℂ) • ζ) ζ) (t : ℂ) := by
      have hsm : HasDerivAt (fun u : ℂ => u • ζ) ζ (t : ℂ) := by
        simpa only [one_smul] using (hasDerivAt_id' (t : ℂ)).smul_const ζ
      exact hd_g.comp_hasDerivAt (t : ℂ) hsm
    have hd_r : HasDerivAt (fun s : ℝ => g ((s : ℂ) • ζ))
        (fderiv ℂ g ((t : ℂ) • ζ) ζ) t := by
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have hcomp := HasFDerivAt.comp_hasDerivAt t (hd_c.hasFDerivAt.restrictScalars ℝ) hof
      convert hcomp using 1
      · ext s <;> rfl
      · simp
    exact toEucCLM.hasFDerivAt.comp_hasDerivAt t hd_r
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := γ) (f' := fun t => toEucC2 (fderiv ℂ g ((t : ℂ) • ζ) ζ))
    (s := Icc (0 : ℝ) 1) (C := K * cNorm ζ)
    (fun t ht => (hhasDeriv t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_toEucC2]
      exact hder _ (hmem_seg t ht) ζ)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hγ0 : γ 0 = 0 := by
    dsimp only [γ]
    have : ((0 : ℝ) : ℂ) • ζ = ((0 : ℂ), (0 : ℂ)) := by ext <;> simp
    rw [this, hg0, toEucC2_zero]
  have hγ1 : γ 1 = toEucC2 (g ζ) := by
    dsimp only [γ]
    have : ((1 : ℝ) : ℂ) • ζ = ζ := by ext <;> simp
    rw [this]
  rw [hγ1, hγ0, sub_zero, norm_toEucC2, Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one,
    mul_one] at hmvt
  exact hmvt

/-- Forward one-step holomorphic germ at `z` chosen from `SectionStageData`. -/
noncomputable def SectionStageData.germFwd
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) : ℂ × ℂ → ℂ × ℂ := by
  classical
  exact if hz : z ∈ F.goodCarrier k then
    Classical.choose (S.good_germs z hz).2.2.2.2.2.2.2.2.2.2
  else id

/-- Inverse one-step holomorphic germ at `z` chosen from `SectionStageData`. -/
noncomputable def SectionStageData.germInv
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) : ℂ × ℂ → ℂ × ℂ := by
  classical
  exact if hz : z ∈ F.goodCarrier k then
    Classical.choose (Classical.choose_spec (S.good_germs z hz).2.2.2.2.2.2.2.2.2.2)
  else id

lemma SectionStageData.germ_spec
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) {z : Torus} (hz : z ∈ F.goodCarrier k) :
    let Bz := (F.sec k).stepBound z
    let r := Bz⁻¹
    let r2 := (2 * Bz ^ 2)⁻¹
    let x₀ : ℝ := F.phaseLift k z
    let w₀ : ℝ := (F.sec k).energy z
    let sh₀ : Bool := (F.sec k).sheet z
    2 ≤ Bz ∧
    DifferentiableOn ℂ (S.germFwd z) (cBall r) ∧
    DifferentiableOn ℂ (S.germInv z) (cBall r) ∧
    (∀ ζ ∈ cBall r,
      let base := F.sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ))
      let shifted := F.sectionLiftStep k sh₀ ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
      S.germFwd z ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
    S.germFwd z (0, 0) = (0, 0) ∧
    S.germInv z (0, 0) = (0, 0) ∧
    (∀ ζ ∈ cBall r2,
      S.germFwd z ζ ∈ cBall r ∧ S.germInv z (S.germFwd z ζ) = ζ ∧
      S.germInv z ζ ∈ cBall r ∧ S.germFwd z (S.germInv z ζ) = ζ) ∧
    (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall r →
      (S.germFwd z (u, v)).1.im = 0 ∧ (S.germFwd z (u, v)).2.im = 0 ∧
      (S.germInv z (u, v)).1.im = 0 ∧ (S.germInv z (u, v)).2.im = 0) ∧
    (∀ ζ ∈ cBall r, ‖fderiv ℂ (S.germFwd z) ζ‖ ≤ Bz ∧ ‖fderiv ℂ (S.germInv z) ζ‖ ≤ Bz) ∧
    (∀ u v : ℝ,
      let w := matApp ((F.sec k).returnDeriv z) (u, v)
      fderiv ℂ (S.germFwd z) (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
    (∀ u v : ℝ,
      let w := matApp ((F.sec k).returnDeriv z)⁻¹ (u, v)
      fderiv ℂ (S.germInv z) (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) := by
  classical
  have hg := (S.good_germs z hz).2.2.2.2.2.2
  have hBz : 2 ≤ (F.sec k).stepBound z := hg.1
  dsimp only [SectionStageData.germFwd, SectionStageData.germInv]
  simp only [hz, ↓reduceDIte]
  exact ⟨hBz, Classical.choose_spec
    (Classical.choose_spec (S.good_germs z hz).2.2.2.2.2.2.2.2.2.2)⟩

lemma SectionStageData.cNorm_germ_le
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) {z : Torus} (hz : z ∈ F.goodCarrier k) :
    let Bz := (F.sec k).stepBound z
    (∀ ζ ∈ cBall Bz⁻¹, ∀ w : ℂ × ℂ,
      cNorm (fderiv ℂ (S.germFwd z) ζ w) ≤ 2 * Bz * cNorm w ∧
      cNorm (fderiv ℂ (S.germInv z) ζ w) ≤ 2 * Bz * cNorm w) ∧
    (∀ ζ ∈ cBall Bz⁻¹,
      cNorm (S.germFwd z ζ) ≤ 2 * Bz * cNorm ζ ∧
      cNorm (S.germInv z ζ) ≤ 2 * Bz * cNorm ζ) := by
  obtain ⟨hBz, hdf, hdi, _, hf0, hi0, _, _, hnorm, _, _⟩ := S.germ_spec hz
  have hBz0 : 0 ≤ (F.sec k).stepBound z := by linarith
  have hr_pos : 0 < ((F.sec k).stepBound z)⁻¹ := inv_pos.mpr (by linarith)
  have hder : ∀ ζ ∈ cBall ((F.sec k).stepBound z)⁻¹, ∀ w : ℂ × ℂ,
      cNorm (fderiv ℂ (S.germFwd z) ζ w) ≤ 2 * (F.sec k).stepBound z * cNorm w ∧
      cNorm (fderiv ℂ (S.germInv z) ζ w) ≤ 2 * (F.sec k).stepBound z * cNorm w := by
    intro ζ hζ w
    have hn := hnorm ζ hζ
    constructor
    · have happ : fderiv ℂ (S.germFwd z) ζ w = cMatApp (cLinMat (fderiv ℂ (S.germFwd z) ζ)) w :=
        cLinMat_apply _ _
      rw [happ]
      exact cNorm_cMatApp_le hBz0 (fun p q => (norm_cLinMat_entry_le _ p q).trans hn.1) w
    · have happ : fderiv ℂ (S.germInv z) ζ w = cMatApp (cLinMat (fderiv ℂ (S.germInv z) ζ)) w :=
        cLinMat_apply _ _
      rw [happ]
      exact cNorm_cMatApp_le hBz0 (fun p q => (norm_cLinMat_entry_le _ p q).trans hn.2) w
  refine ⟨hder, fun ζ hζ => ⟨?_, ?_⟩⟩
  · exact cNorm_le_of_fderiv_cNorm_le hr_pos (by positivity) hdf hf0
      (fun u hu w => (hder u hu w).1) ζ hζ
  · exact cNorm_le_of_fderiv_cNorm_le hr_pos (by positivity) hdi hi0
      (fun u hu w => (hder u hu w).2) ζ hζ

/-- Forward step bound vs reciprocal energy: `((F.sec k).stepBound z)⁻¹ ≤ |energy (returnMap z)| / 2`
and `((F.sec k).stepBound z)⁻¹ ≤ |energy z| / 2` on `F.goodCarrier k`. -/
lemma SectionStageData.inv_stepBound_le_half_energy
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) {z : Torus} (hz : z ∈ F.goodCarrier k) :
    ((F.sec k).stepBound z)⁻¹ ≤ |(F.sec k).energy z| / 2 ∧
    ((F.sec k).stepBound z)⁻¹ ≤ |(F.sec k).energy ((F.sec k).returnMap z)| / 2 := by
  obtain ⟨hs_ne, hs'_ne, hB_eq⟩ := S.stepBound_good z hz
  have hh_pos := S.hh_pos
  have hh_le1 := S.hh_le_one
  have hC₁ := S.hC₁_ge
  have hw_ne : (F.sec k).energy z ≠ 0 := by
    intro h0; apply hs_ne; simp [ReturnSection.action, h0]
  have hw'_ne : (F.sec k).energy ((F.sec k).returnMap z) ≠ 0 := by
    intro h0; apply hs'_ne; simp [ReturnSection.action, h0]
  have hs_pos : 0 < |(F.sec k).action (h_mult k) z| := abs_pos.mpr hs_ne
  have hs'_pos : 0 < |(F.sec k).action (h_mult k) ((F.sec k).returnMap z)| := abs_pos.mpr hs'_ne
  have hs_le : |(F.sec k).action (h_mult k) z| ≤ |(F.sec k).energy z| := by
    dsimp only [ReturnSection.action]
    rw [abs_mul, abs_of_pos hh_pos]
    nlinarith [abs_pos.mpr hw_ne]
  have hs'_le : |(F.sec k).action (h_mult k) ((F.sec k).returnMap z)| ≤
      |(F.sec k).energy ((F.sec k).returnMap z)| := by
    dsimp only [ReturnSection.action]
    rw [abs_mul, abs_of_pos hh_pos]
    nlinarith [abs_pos.mpr hw'_ne]
  have hB1 : 2 / |(F.sec k).energy z| ≤ (F.sec k).stepBound z := by
    rw [hB_eq]
    have h1 : (|(F.sec k).energy z|)⁻¹ ≤ (|(F.sec k).action (h_mult k) z|)⁻¹ :=
      inv_anti₀ hs_pos hs_le
    have h2 : 0 ≤ (|(F.sec k).action (h_mult k) ((F.sec k).returnMap z)|)⁻¹ := inv_nonneg.mpr hs'_pos.le
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr (abs_nonneg ((F.sec k).energy z))]
  have hB2 : 2 / |(F.sec k).energy ((F.sec k).returnMap z)| ≤ (F.sec k).stepBound z := by
    rw [hB_eq]
    have h1 : (|(F.sec k).energy ((F.sec k).returnMap z)|)⁻¹ ≤
        (|(F.sec k).action (h_mult k) ((F.sec k).returnMap z)|)⁻¹ :=
      inv_anti₀ hs'_pos hs'_le
    have h2 : 0 ≤ (|(F.sec k).action (h_mult k) z|)⁻¹ := inv_nonneg.mpr hs_pos.le
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr (abs_nonneg ((F.sec k).energy ((F.sec k).returnMap z)))]
  constructor
  · have hpos : 0 < 2 / |(F.sec k).energy z| := div_pos zero_lt_two (abs_pos.mpr hw_ne)
    calc ((F.sec k).stepBound z)⁻¹ ≤ (2 / |(F.sec k).energy z|)⁻¹ := inv_anti₀ hpos hB1
      _ = |(F.sec k).energy z| / 2 := inv_div _ _
  · have hpos : 0 < 2 / |(F.sec k).energy ((F.sec k).returnMap z)| :=
      div_pos zero_lt_two (abs_pos.mpr hw'_ne)
    calc ((F.sec k).stepBound z)⁻¹ ≤
          (2 / |(F.sec k).energy ((F.sec k).returnMap z)|)⁻¹ := inv_anti₀ hpos hB2
      _ = |(F.sec k).energy ((F.sec k).returnMap z)| / 2 := inv_div _ _

/-- Multi-step forward holomorphic germ continuation `n` steps from date `a`. -/
noncomputable def SectionStageData.fwdPhi
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) (a : ℤ) :
    ℕ → ℂ × ℂ → ℂ × ℂ
  | 0 => id
  | n + 1 => fun ζ => S.germFwd (goodOrb F k z (a + (n : ℤ))) (S.fwdPhi z a n ζ)

/-- Multi-step backward holomorphic germ continuation `n` steps from date `a`. -/
noncomputable def SectionStageData.bwdPhi
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) (a : ℤ) :
    ℕ → ℂ × ℂ → ℂ × ℂ
  | 0 => id
  | n + 1 => fun ζ => S.germInv (goodOrb F k z (a - (n + 1 : ℤ))) (S.bwdPhi z a n ζ)

/-- Two-sided multi-step holomorphic germ continuation from date `a` to any date `i : ℤ`. -/
noncomputable def SectionStageData.orbitPhi
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) (a i : ℤ) :
    ℂ × ℂ → ℂ × ℂ :=
  if a ≤ i then S.fwdPhi z a (i - a).toNat else S.bwdPhi z a (a - i).toNat

/-- Complex `2 × 2` Jacobian matrix of `S.orbitPhi z a i` at `ζ`. -/
noncomputable def SectionStageData.orbitDPhi
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) (a i : ℤ) (ζ : ℂ × ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  cLinMat (fderiv ℂ (S.orbitPhi z a i) ζ)

lemma SectionStageData.orbitPhi_start
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) (a : ℤ) (ζ : ℂ × ℂ) :
    S.orbitPhi z a a ζ = ζ := by
  unfold SectionStageData.orbitPhi
  simp [SectionStageData.fwdPhi]

lemma SectionStageData.orbitPhi_succ_of_ge
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) {a i : ℤ}
    (hai : a ≤ i) (ζ : ℂ × ℂ) :
    S.orbitPhi z a (i + 1) ζ = S.germFwd (goodOrb F k z i) (S.orbitPhi z a i ζ) := by
  have hai1 : a ≤ i + 1 := by omega
  have hto : (i + 1 - a).toNat = (i - a).toNat + 1 := by omega
  have hidx : a + ((i - a).toNat : ℤ) = i := by omega
  unfold SectionStageData.orbitPhi
  simp only [hai, hai1, ↓reduceIte, hto, SectionStageData.fwdPhi, hidx]

lemma SectionStageData.orbitPhi_pred_of_le
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) {a i : ℤ}
    (hia : i ≤ a) (ζ : ℂ × ℂ) :
    S.orbitPhi z a (i - 1) ζ = S.germInv (goodOrb F k z (i - 1)) (S.orbitPhi z a i ζ) := by
  have hnot1 : ¬(a ≤ i - 1) := by omega
  by_cases heq : i = a
  · subst heq
    unfold SectionStageData.orbitPhi
    simp [hnot1, SectionStageData.bwdPhi, SectionStageData.fwdPhi]
  · have hlt : ¬(a ≤ i) := by omega
    have hto : (a - (i - 1)).toNat = (a - i).toNat + 1 := by omega
    have hidx : a - ((a - i).toNat + 1 : ℤ) = i - 1 := by omega
    unfold SectionStageData.orbitPhi
    simp only [hnot1, hlt, ↓reduceIte, hto, SectionStageData.bwdPhi, hidx]

/-- Predicate asserting that `S.orbitPhi z a` stays within `(4 * B_j^2)⁻¹` of every incident edge
across `[L, R_idx]` on `cBall R_rad`. -/
def SectionStageData.HasValidContinuation
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (z : Torus) (a L R_idx : ℤ) (R_rad : ℝ) : Prop :=
  z ∈ F.goodCarrier k ∧ L ≤ a ∧ a ≤ R_idx ∧ 0 < R_rad ∧
  (∀ i : ℤ, L ≤ i → i < R_idx → ∀ ζ ∈ cBall R_rad,
    cNorm (S.orbitPhi z a i ζ) < (4 * ((F.sec k).stepBound (goodOrb F k z i)) ^ 2)⁻¹ ∧
    cNorm (S.orbitPhi z a (i + 1) ζ) < (4 * ((F.sec k).stepBound (goodOrb F k z i)) ^ 2)⁻¹)

lemma SectionStageData.orb_mem
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) {z : Torus} (hz : z ∈ F.goodCarrier k)
    (t : ℤ) : goodOrb F k z t ∈ F.goodCarrier k :=
  goodOrb_mem F (fun w hw => (S.good_germs w hw).1) (fun w hw => (S.good_germs w hw).2.1) hz t

/-- Algebraic helper for backward `transferMat` step `a → i - 1` (`i ≤ a`). -/
private lemma transferMat_pred_of_le
    {M : Torus → Matrix (Fin 2) (Fin 2) ℝ} {orb : ℤ → Torus}
    (hdet : ∀ t : ℤ, (M (orb t)).det = 1) {a i : ℤ} (hia : i ≤ a) :
    transferMat M orb a (i - 1) = (M (orb (i - 1)))⁻¹ * transferMat M orb a i := by
  have hfwd_split : ∀ (j : ℤ) (n : ℕ),
      forwardTransfer M orb (j - 1) (n + 1) = forwardTransfer M orb j n * M (orb (j - 1)) := by
    intro j n
    induction n with
    | zero =>
      dsimp only [forwardTransfer]
      rw [Nat.cast_zero, add_zero, mul_one, one_mul]
    | succ n ih =>
      have hidx : j - 1 + ((n + 1 : ℕ) : ℤ) = j + (n : ℤ) := by push_cast; ring
      calc forwardTransfer M orb (j - 1) (n + 2)
          = M (orb (j - 1 + ((n + 1 : ℕ) : ℤ))) * forwardTransfer M orb (j - 1) (n + 1) := rfl
        _ = M (orb (j + (n : ℤ))) * (forwardTransfer M orb j n * M (orb (j - 1))) := by
            rw [hidx, ih]
        _ = forwardTransfer M orb j (n + 1) * M (orb (j - 1)) := by
            dsimp only [forwardTransfer]; rw [mul_assoc]
  have hfwd_det : ∀ (j : ℤ) (n : ℕ), (forwardTransfer M orb j n).det = 1 := by
    intro j n
    induction n with
    | zero => dsimp only [forwardTransfer]; exact Matrix.det_one
    | succ n ih =>
      dsimp only [forwardTransfer]
      rw [Matrix.det_mul, hdet _, ih, mul_one]
  have hnot1 : ¬(a ≤ i - 1) := by omega
  by_cases heq : i = a
  · subst heq
    have hto : (i - (i - 1)).toNat = 1 := by omega
    dsimp only [transferMat]
    simp only [hnot1, le_rfl, ↓reduceIte, sub_self, Int.toNat_zero, hto, forwardTransfer,
      Nat.cast_zero, add_zero, mul_one]
  · have hnot2 : ¬(a ≤ i) := by omega
    have hto : (a - (i - 1)).toNat = (a - i).toNat + 1 := by omega
    dsimp only [transferMat]
    simp only [hnot1, hnot2, ↓reduceIte, hto]
    rw [hfwd_split i (a - i).toNat]
    let A := forwardTransfer M orb i (a - i).toNat
    let B := M (orb (i - 1))
    have hA_unit : IsUnit A.det := by rw [hfwd_det]; exact isUnit_one
    have hB_unit : IsUnit B.det := by rw [hdet]; exact isUnit_one
    have hAB_unit : IsUnit (A * B).det := by
      rw [Matrix.det_mul, hfwd_det, hdet, mul_one]; exact isUnit_one
    have hcancel : (A * B) * (B⁻¹ * A⁻¹) = 1 := by
      calc (A * B) * (B⁻¹ * A⁻¹) = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A * 1 * A⁻¹ := by rw [Matrix.mul_nonsing_inv B hB_unit]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv A hA_unit]
    calc (A * B)⁻¹ = (A * B)⁻¹ * ((A * B) * (B⁻¹ * A⁻¹)) := by rw [hcancel, Matrix.mul_one]
      _ = ((A * B)⁻¹ * (A * B)) * (B⁻¹ * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * A⁻¹ := by rw [Matrix.nonsing_inv_mul (A * B) hAB_unit, Matrix.one_mul]

/-- Fundamental regularity, real-preservation, forward-step relation, central derivative, and
entrywise derivative bound for any `HasValidContinuation`. -/
theorem SectionStageData.validContinuation_props
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z : Torus} {a L R_idx : ℤ} {R_rad : ℝ}
    (hv : S.HasValidContinuation z a L R_idx R_rad) :
    let I_seg := Finset.Icc L R_idx
    (∀ i ∈ I_seg,
      S.orbitPhi z a i (0, 0) = (0, 0) ∧
      DifferentiableOn ℂ (S.orbitPhi z a i) (cBall R_rad) ∧
      (∀ p q : Fin 2, DifferentiableOn ℂ (fun ζ => S.orbitDPhi z a i ζ p q) (cBall R_rad)) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall R_rad →
        (S.orbitPhi z a i (u, v)).1.im = 0 ∧ (S.orbitPhi z a i (u, v)).2.im = 0) ∧
      (∀ ζ ∈ cBall R_rad, ∀ w : ℂ × ℂ,
        fderiv ℂ (S.orbitPhi z a i) ζ w = cMatApp (S.orbitDPhi z a i ζ) w) ∧
      S.orbitDPhi z a i (0, 0) =
        (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i).map Complex.ofReal) ∧
    (∀ i : ℤ, L ≤ i → i < R_idx → ∀ ζ ∈ cBall R_rad,
      let zi := goodOrb F k z i
      let x₀ : ℂ := (F.phaseLift k zi : ℂ)
      let w₀ : ℂ := ((F.sec k).energy zi : ℂ)
      let sh₀ : Bool := (F.sec k).sheet zi
      S.orbitPhi z a i ζ ∈ cBall (((F.sec k).stepBound zi)⁻¹) ∧
      let base := F.sectionLiftStep k sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k sh₀ (x₀ + (S.orbitPhi z a i ζ).1,
        w₀ + (S.orbitPhi z a i ζ).2)
      S.orbitPhi z a (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) := by
  obtain ⟨hz, hLa, haR, hRpos, hmargin⟩ := hv
  have h0_ball : ((0 : ℂ), (0 : ℂ)) ∈ cBall R_rad := zero_mem_cBall hRpos
  -- Step-by-step margin helper: `4 B^2 ≥ 2 B^2 ≥ B` since `B ≥ 2`
  have hmargin_r : ∀ j : ℤ, L ≤ j → j < R_idx → ∀ ζ ∈ cBall R_rad,
      let Bj := (F.sec k).stepBound (goodOrb F k z j)
      S.orbitPhi z a j ζ ∈ cBall (2 * Bj ^ 2)⁻¹ ∧
      S.orbitPhi z a j ζ ∈ cBall Bj⁻¹ ∧
      S.orbitPhi z a (j + 1) ζ ∈ cBall (2 * Bj ^ 2)⁻¹ ∧
      S.orbitPhi z a (j + 1) ζ ∈ cBall Bj⁻¹ := by
    intro j hLj hjR ζ hζ
    have hBj : 2 ≤ (F.sec k).stepBound (goodOrb F k z j) :=
      (S.germ_spec (S.orb_mem hz j)).1
    let Bj := (F.sec k).stepBound (goodOrb F k z j)
    have h1 : (4 * Bj ^ 2)⁻¹ < (2 * Bj ^ 2)⁻¹ :=
      inv_strictAnti₀ (by nlinarith) (by nlinarith)
    have h2 : (2 * Bj ^ 2)⁻¹ < Bj⁻¹ :=
      inv_strictAnti₀ (by linarith) (by nlinarith)
    have hr2_pos : 0 < (2 * Bj ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
    have hr_pos : 0 < Bj⁻¹ := inv_pos.mpr (by linarith)
    have hm := hmargin j hLj hjR ζ hζ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_cBall_iff hr2_pos]; exact lt_trans hm.1 h1
    · rw [mem_cBall_iff hr_pos]; exact lt_trans (lt_trans hm.1 h1) h2
    · rw [mem_cBall_iff hr2_pos]; exact lt_trans hm.2 h1
    · rw [mem_cBall_iff hr_pos]; exact lt_trans (lt_trans hm.2 h1) h2
  -- Forward induction for `a ≤ i ≤ R_idx`
  have hfwd_ind : ∀ n : ℕ, a + (n : ℤ) ≤ R_idx →
      S.orbitPhi z a (a + (n : ℤ)) (0, 0) = (0, 0) ∧
      DifferentiableOn ℂ (S.orbitPhi z a (a + (n : ℤ))) (cBall R_rad) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall R_rad →
        (S.orbitPhi z a (a + (n : ℤ)) (u, v)).1.im = 0 ∧
        (S.orbitPhi z a (a + (n : ℤ)) (u, v)).2.im = 0) ∧
      S.orbitDPhi z a (a + (n : ℤ)) (0, 0) =
        (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a (a + (n : ℤ))).map
          Complex.ofReal := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero]
      have hfun : S.orbitPhi z a a = id := funext (S.orbitPhi_start z a)
      refine ⟨S.orbitPhi_start z a (0, 0), ?_, ?_, ?_⟩
      · rw [hfun]; exact differentiableOn_id
      · intro u v _; simp [S.orbitPhi_start]
      · unfold SectionStageData.orbitDPhi
        rw [hfun, (hasFDerivAt_id ((0 : ℂ), (0 : ℂ))).fderiv, cLinMat_id]
        dsimp only [transferMat]
        simp only [le_rfl, ↓reduceIte, sub_self, Int.toNat_zero, forwardTransfer]
        ext p q; fin_cases p <;> fin_cases q <;> simp
    | succ n ih =>
      intro hnR
      have hi_add : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
      set i : ℤ := a + (n : ℤ)
      have hiR : i < R_idx := by omega
      have hLi : L ≤ i := by omega
      have hai : a ≤ i := by omega
      obtain ⟨hi0, hidiff, hireal, hider⟩ := ih hiR.le
      have hspec := S.germ_spec (S.orb_mem hz i)
      obtain ⟨hBi, hdf_i, _, _, hf0_i, _, _, hreal_i, _, hdf0_i, _⟩ := hspec
      have hnext_eq : S.orbitPhi z a (i + 1) =
          S.germFwd (goodOrb F k z i) ∘ S.orbitPhi z a i :=
        funext (S.orbitPhi_succ_of_ge z hai)
      rw [hi_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hnext_eq]; simp only [Function.comp_apply, hi0, hf0_i]
      · rw [hnext_eq]
        exact hdf_i.comp hidiff (fun ζ hζ => (hmargin_r i hLi hiR ζ hζ).2.1)
      · intro u v huv
        rw [hnext_eq]; dsimp only [Function.comp_apply]
        have him := hireal u v huv
        have hre_eq : S.orbitPhi z a i (u, v) =
            (((S.orbitPhi z a i (u, v)).1.re : ℂ), ((S.orbitPhi z a i (u, v)).2.re : ℂ)) := by
          ext <;> simp [Complex.ext_iff, him.1, him.2]
        have hmem_r : (((S.orbitPhi z a i (u, v)).1.re : ℂ),
            ((S.orbitPhi z a i (u, v)).2.re : ℂ)) ∈
            cBall ((F.sec k).stepBound (goodOrb F k z i))⁻¹ := by
          rw [← hre_eq]; exact (hmargin_r i hLi hiR (u, v) huv).2.1
        rw [hre_eq]
        exact ⟨(hreal_i _ _ hmem_r).1, (hreal_i _ _ hmem_r).2.1⟩
      · unfold SectionStageData.orbitDPhi
        have hr_pos : 0 < ((F.sec k).stepBound (goodOrb F k z i))⁻¹ := inv_pos.mpr (by linarith)
        have hd_at1 : DifferentiableAt ℂ (S.orbitPhi z a i) (0, 0) :=
          hidiff.differentiableAt ((isOpen_cBall R_rad).mem_nhds h0_ball)
        have hd_at2 : DifferentiableAt ℂ (S.germFwd (goodOrb F k z i)) (S.orbitPhi z a i (0, 0)) := by
          rw [hi0]
          exact hdf_i.differentiableAt ((isOpen_cBall _).mem_nhds (zero_mem_cBall hr_pos))
        rw [hnext_eq, fderiv_comp (0, 0) hd_at2 hd_at1, hi0, cLinMat_comp]
        have hmat1 : cLinMat (fderiv ℂ (S.germFwd (goodOrb F k z i)) (0, 0)) =
            ((F.sec k).returnDeriv (goodOrb F k z i)).map Complex.ofReal := by
          ext p q; exact cLinMat_eq_ofReal_of_matApp hdf0_i p q
        change cLinMat (fderiv ℂ (S.germFwd (goodOrb F k z i)) (0, 0)) *
          S.orbitDPhi z a i (0, 0) = _
        rw [hmat1, hider]
        have htr_next : transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a (i + 1) =
            (F.sec k).returnDeriv (goodOrb F k z i) *
              transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i := by
          have hai1 : a ≤ i + 1 := by omega
          have hto : (i + 1 - a).toNat = (i - a).toNat + 1 := by omega
          have hidx : a + ((i - a).toNat : ℤ) = i := by omega
          dsimp only [transferMat]
          simp only [hai, hai1, ↓reduceIte, hto, forwardTransfer, hidx]
        rw [htr_next]
        change _ = ((F.sec k).returnDeriv (goodOrb F k z i) *
          transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i).map ⇑Complex.ofRealHom
        rw [Matrix.map_mul]
        rfl
  -- Backward induction for `L ≤ i ≤ a`
  have hbwd_ind : ∀ n : ℕ, L ≤ a - (n : ℤ) →
      S.orbitPhi z a (a - (n : ℤ)) (0, 0) = (0, 0) ∧
      DifferentiableOn ℂ (S.orbitPhi z a (a - (n : ℤ))) (cBall R_rad) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall R_rad →
        (S.orbitPhi z a (a - (n : ℤ)) (u, v)).1.im = 0 ∧
        (S.orbitPhi z a (a - (n : ℤ)) (u, v)).2.im = 0) ∧
      S.orbitDPhi z a (a - (n : ℤ)) (0, 0) =
        (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a (a - (n : ℤ))).map
          Complex.ofReal := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, sub_zero, add_zero] using
        hfwd_ind 0 (by simpa only [Nat.cast_zero, add_zero] using haR)
    | succ n ih =>
      intro hLn
      have hi_sub : a - ((n + 1 : ℕ) : ℤ) = (a - (n : ℤ)) - 1 := by push_cast; ring
      set i : ℤ := a - (n : ℤ)
      have hLi1 : L ≤ i - 1 := by omega
      have hi1R : i - 1 < R_idx := by omega
      have hia : i ≤ a := by omega
      obtain ⟨hi0, hidiff, hireal, hider⟩ := ih (by omega)
      have hspec := S.germ_spec (S.orb_mem hz (i - 1))
      obtain ⟨hBi, _, hdi_i, _, _, hi0_i, _, hreal_i, _, _, hdi0_i⟩ := hspec
      have hprev_eq : S.orbitPhi z a (i - 1) =
          S.germInv (goodOrb F k z (i - 1)) ∘ S.orbitPhi z a i :=
        funext (S.orbitPhi_pred_of_le z hia)
      rw [hi_sub]
      have hstep_mem : ∀ ζ ∈ cBall R_rad,
          S.orbitPhi z a i ζ ∈ cBall ((F.sec k).stepBound (goodOrb F k z (i - 1)))⁻¹ := by
        intro ζ hζ
        have hm := (hmargin_r (i - 1) hLi1 hi1R ζ hζ).2.2.2
        simpa only [sub_add_cancel] using hm
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hprev_eq]; simp only [Function.comp_apply, hi0, hi0_i]
      · rw [hprev_eq]
        exact hdi_i.comp hidiff hstep_mem
      · intro u v huv
        rw [hprev_eq]; dsimp only [Function.comp_apply]
        have him := hireal u v huv
        have hre_eq : S.orbitPhi z a i (u, v) =
            (((S.orbitPhi z a i (u, v)).1.re : ℂ), ((S.orbitPhi z a i (u, v)).2.re : ℂ)) := by
          ext <;> simp [Complex.ext_iff, him.1, him.2]
        have hmem_r : (((S.orbitPhi z a i (u, v)).1.re : ℂ),
            ((S.orbitPhi z a i (u, v)).2.re : ℂ)) ∈
            cBall ((F.sec k).stepBound (goodOrb F k z (i - 1)))⁻¹ := by
          rw [← hre_eq]; exact hstep_mem (u, v) huv
        rw [hre_eq]
        exact ⟨(hreal_i _ _ hmem_r).2.2.1, (hreal_i _ _ hmem_r).2.2.2⟩
      · unfold SectionStageData.orbitDPhi
        have hr_pos : 0 < ((F.sec k).stepBound (goodOrb F k z (i - 1)))⁻¹ :=
          inv_pos.mpr (by linarith)
        have hd_at1 : DifferentiableAt ℂ (S.orbitPhi z a i) (0, 0) :=
          hidiff.differentiableAt ((isOpen_cBall R_rad).mem_nhds h0_ball)
        have hd_at2 : DifferentiableAt ℂ (S.germInv (goodOrb F k z (i - 1)))
            (S.orbitPhi z a i (0, 0)) := by
          rw [hi0]
          exact hdi_i.differentiableAt ((isOpen_cBall _).mem_nhds (zero_mem_cBall hr_pos))
        rw [hprev_eq, fderiv_comp (0, 0) hd_at2 hd_at1, hi0, cLinMat_comp]
        have hmat1 : cLinMat (fderiv ℂ (S.germInv (goodOrb F k z (i - 1))) (0, 0)) =
            (((F.sec k).returnDeriv (goodOrb F k z (i - 1)))⁻¹).map Complex.ofReal := by
          ext p q; exact cLinMat_eq_ofReal_of_matApp hdi0_i p q
        change cLinMat (fderiv ℂ (S.germInv (goodOrb F k z (i - 1))) (0, 0)) *
          S.orbitDPhi z a i (0, 0) = _
        rw [hmat1, hider]
        have htr_prev := transferMat_pred_of_le
          (M := (F.sec k).returnDeriv) (orb := goodOrb F k z)
          (fun t => (S.good_germs _ (S.orb_mem hz t)).2.2.2.2.1) hia
        rw [htr_prev]
        change _ = (((F.sec k).returnDeriv (goodOrb F k z (i - 1)))⁻¹ *
          transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i).map ⇑Complex.ofRealHom
        rw [Matrix.map_mul]
        rfl
  constructor
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hcore : S.orbitPhi z a i (0, 0) = (0, 0) ∧
        DifferentiableOn ℂ (S.orbitPhi z a i) (cBall R_rad) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall R_rad →
          (S.orbitPhi z a i (u, v)).1.im = 0 ∧ (S.orbitPhi z a i (u, v)).2.im = 0) ∧
        S.orbitDPhi z a i (0, 0) =
          (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i).map Complex.ofReal := by
      by_cases hai : a ≤ i
      · have heq : a + ((i - a).toNat : ℤ) = i := by omega
        have h := hfwd_ind (i - a).toNat (by omega)
        rwa [heq] at h
      · have heq : a - ((a - i).toNat : ℤ) = i := by omega
        have h := hbwd_ind (a - i).toNat (by omega)
        rwa [heq] at h
    obtain ⟨h00, hdiff, hreal, hder0⟩ := hcore
    refine ⟨h00, hdiff, ?_, hreal, ?_, hder0⟩
    · -- Holomorphicity of every Jacobian entry `ζ ↦ S.orbitDPhi z a i ζ p q`
      intro p q
      let Φ₁ : ℂ × ℂ → ℂ := fun ζ => (S.orbitPhi z a i ζ).1
      let Φ₂ : ℂ × ℂ → ℂ := fun ζ => (S.orbitPhi z a i ζ).2
      have hΦ₁ : DifferentiableOn ℂ Φ₁ (cBall R_rad) := differentiable_fst.comp_differentiableOn hdiff
      have hΦ₂ : DifferentiableOn ℂ Φ₂ (cBall R_rad) := differentiable_snd.comp_differentiableOn hdiff
      have heq_fst : ∀ v : ℂ × ℂ, ∀ ζ ∈ cBall R_rad,
          (fderiv ℂ (S.orbitPhi z a i) ζ v).1 = fderiv ℂ Φ₁ ζ v := by
        intro v ζ hζ
        have hda := hdiff.differentiableAt ((isOpen_cBall R_rad).mem_nhds hζ)
        have hcomp := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ hda.hasFDerivAt
        change HasFDerivAt Φ₁ ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ (S.orbitPhi z a i) ζ)) ζ at hcomp
        rw [hcomp.fderiv]
        rfl
      have heq_snd : ∀ v : ℂ × ℂ, ∀ ζ ∈ cBall R_rad,
          (fderiv ℂ (S.orbitPhi z a i) ζ v).2 = fderiv ℂ Φ₂ ζ v := by
        intro v ζ hζ
        have hda := hdiff.differentiableAt ((isOpen_cBall R_rad).mem_nhds hζ)
        have hcomp := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ hda.hasFDerivAt
        change HasFDerivAt Φ₂ ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ (S.orbitPhi z a i) ζ)) ζ at hcomp
        rw [hcomp.fderiv]
        rfl
      fin_cases p <;> fin_cases q
      · exact (DifferentiableOn.fderiv_apply_prod (isOpen_cBall R_rad) hΦ₁ (1, 0)).congr
          (fun ζ hζ => heq_fst (1, 0) ζ hζ)
      · exact (DifferentiableOn.fderiv_apply_prod (isOpen_cBall R_rad) hΦ₁ (0, 1)).congr
          (fun ζ hζ => heq_fst (0, 1) ζ hζ)
      · exact (DifferentiableOn.fderiv_apply_prod (isOpen_cBall R_rad) hΦ₂ (1, 0)).congr
          (fun ζ hζ => heq_snd (1, 0) ζ hζ)
      · exact (DifferentiableOn.fderiv_apply_prod (isOpen_cBall R_rad) hΦ₂ (0, 1)).congr
          (fun ζ hζ => heq_snd (0, 1) ζ hζ)
    · intro ζ _ w
      exact cLinMat_apply (fderiv ℂ (S.orbitPhi z a i) ζ) w
  · intro i hLi hiR ζ hζ
    have hm := hmargin_r i hLi hiR ζ hζ
    have hspec := S.germ_spec (S.orb_mem hz i)
    refine ⟨hm.2.1, ?_⟩
    have hf_eq := hspec.2.2.2.1 (S.orbitPhi z a i ζ) hm.2.1
    by_cases hai : a ≤ i
    · rw [S.orbitPhi_succ_of_ge z hai ζ]
      exact hf_eq
    · have hi1a : i + 1 ≤ a := by omega
      have hpred := S.orbitPhi_pred_of_le z hi1a ζ
      rw [add_sub_cancel_right] at hpred
      have hinv_fwd := (hspec.2.2.2.2.2.2.1 (S.orbitPhi z a (i + 1) ζ) hm.2.2.1).2.2.2
      rw [← hpred] at hinv_fwd
      rw [← hinv_fwd]
      exact hf_eq

/-- Entrywise derivative bound `‖S.orbitDPhi z a i ζ p q‖ ≤ (2 * B_max) ^ (R_idx - L).toNat`
when all incident step bounds on `[L, R_idx)` are at most `B_max ≥ 2`. -/
lemma SectionStageData.orbitDPhi_entry_le_pow
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z : Torus} {a L R_idx : ℤ} {R_rad B_max : ℝ}
    (hv : S.HasValidContinuation z a L R_idx R_rad)
    (hB2 : 2 ≤ B_max)
    (hB : ∀ j : ℤ, L ≤ j → j < R_idx → (F.sec k).stepBound (goodOrb F k z j) ≤ B_max) :
    ∀ i ∈ Finset.Icc L R_idx, ∀ ζ ∈ cBall R_rad, ∀ p q : Fin 2,
      ‖S.orbitDPhi z a i ζ p q‖ ≤ (2 * B_max) ^ (R_idx - L).toNat := by
  obtain ⟨hz, hLa, haR, hRpos, hmargin⟩ := hv
  have hv_props := (S.validContinuation_props ⟨hz, hLa, haR, hRpos, hmargin⟩).1
  have hpow_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → (2 * B_max) ^ m₁ ≤ (2 * B_max) ^ m₂ :=
    fun m₁ m₂ h => pow_le_pow_right₀ (by linarith) h
  -- Bound `cNorm (fderiv ℂ (orbitPhi z a i) ζ w) ≤ (2 * B_max)^{|i - a|} * cNorm w`
  have hfwd_cNorm : ∀ n : ℕ, a + (n : ℤ) ≤ R_idx → ∀ ζ ∈ cBall R_rad, ∀ w : ℂ × ℂ,
      cNorm (fderiv ℂ (S.orbitPhi z a (a + (n : ℤ))) ζ w) ≤ (2 * B_max) ^ n * cNorm w := by
    intro n
    induction n with
    | zero =>
      intro _ ζ _ w
      simp only [Nat.cast_zero, add_zero, pow_zero, one_mul]
      have hfun : S.orbitPhi z a a = id := funext (S.orbitPhi_start z a)
      rw [hfun, (hasFDerivAt_id ζ).fderiv, ContinuousLinearMap.id_apply]
    | succ n ih =>
      intro hnR ζ hζ w
      let i := a + (n : ℤ)
      have hLi : L ≤ i := by dsimp only [i]; omega
      have hiR : i < R_idx := by dsimp only [i]; omega
      have hai : a ≤ i := by dsimp only [i]; omega
      have hi_mem : i ∈ Finset.Icc L R_idx := Finset.mem_Icc.mpr ⟨hLi, hiR.le⟩
      have hd_i : DifferentiableAt ℂ (S.orbitPhi z a i) ζ :=
        (hv_props i hi_mem).2.1.differentiableAt ((isOpen_cBall R_rad).mem_nhds hζ)
      have hBi : 2 ≤ (F.sec k).stepBound (goodOrb F k z i) :=
        (S.germ_spec (S.orb_mem hz i)).1
      have hΦ_mem : S.orbitPhi z a i ζ ∈ cBall ((F.sec k).stepBound (goodOrb F k z i))⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        exact lt_trans (hmargin i hLi hiR ζ hζ).1
          (inv_strictAnti₀ (by linarith) (by nlinarith))
      have hd_g : DifferentiableAt ℂ (S.germFwd (goodOrb F k z i)) (S.orbitPhi z a i ζ) :=
        (S.germ_spec (S.orb_mem hz i)).2.1.differentiableAt
          ((isOpen_cBall _).mem_nhds hΦ_mem)
      have hi_add : a + ((n + 1 : ℕ) : ℤ) = i + 1 := by dsimp only [i]; push_cast; ring
      have hnext_eq : S.orbitPhi z a (i + 1) =
          S.germFwd (goodOrb F k z i) ∘ S.orbitPhi z a i :=
        funext (S.orbitPhi_succ_of_ge z hai)
      rw [hi_add, hnext_eq, fderiv_comp ζ hd_g hd_i, ContinuousLinearMap.comp_apply]
      calc cNorm (fderiv ℂ (S.germFwd (goodOrb F k z i)) (S.orbitPhi z a i ζ)
              (fderiv ℂ (S.orbitPhi z a i) ζ w))
          ≤ 2 * (F.sec k).stepBound (goodOrb F k z i) *
              cNorm (fderiv ℂ (S.orbitPhi z a i) ζ w) :=
            ((S.cNorm_germ_le (S.orb_mem hz i)).1 _ hΦ_mem _).1
        _ ≤ 2 * B_max * ((2 * B_max) ^ n * cNorm w) :=
            mul_le_mul (by linarith [hB i hLi hiR]) (ih hiR.le ζ hζ w)
              (cNorm_nonneg _) (by linarith)
        _ = (2 * B_max) ^ (n + 1) * cNorm w := by rw [pow_succ']; ring
  have hbwd_cNorm : ∀ n : ℕ, L ≤ a - (n : ℤ) → ∀ ζ ∈ cBall R_rad, ∀ w : ℂ × ℂ,
      cNorm (fderiv ℂ (S.orbitPhi z a (a - (n : ℤ))) ζ w) ≤ (2 * B_max) ^ n * cNorm w := by
    intro n
    induction n with
    | zero =>
      intro _ ζ hζ w
      simpa only [Nat.cast_zero, sub_zero, add_zero] using
        hfwd_cNorm 0 (by simpa only [Nat.cast_zero, add_zero] using haR) ζ hζ w
    | succ n ih =>
      intro hLn ζ hζ w
      let i := a - (n : ℤ)
      have hLi1 : L ≤ i - 1 := by dsimp only [i]; push_cast at hLn; omega
      have hi1R : i - 1 < R_idx := by dsimp only [i]; omega
      have hia : i ≤ a := by dsimp only [i]; omega
      have hi_mem : i ∈ Finset.Icc L R_idx := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hd_i : DifferentiableAt ℂ (S.orbitPhi z a i) ζ :=
        (hv_props i hi_mem).2.1.differentiableAt ((isOpen_cBall R_rad).mem_nhds hζ)
      have hBi : 2 ≤ (F.sec k).stepBound (goodOrb F k z (i - 1)) :=
        (S.germ_spec (S.orb_mem hz (i - 1))).1
      have hΦ_mem : S.orbitPhi z a i ζ ∈
          cBall ((F.sec k).stepBound (goodOrb F k z (i - 1)))⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        have hm := (hmargin (i - 1) hLi1 hi1R ζ hζ).2
        rw [sub_add_cancel] at hm
        exact lt_trans hm (inv_strictAnti₀ (by linarith) (by nlinarith))
      have hd_g : DifferentiableAt ℂ (S.germInv (goodOrb F k z (i - 1))) (S.orbitPhi z a i ζ) :=
        (S.germ_spec (S.orb_mem hz (i - 1))).2.2.1.differentiableAt
          ((isOpen_cBall _).mem_nhds hΦ_mem)
      have hi_sub : a - ((n + 1 : ℕ) : ℤ) = i - 1 := by dsimp only [i]; push_cast; ring
      have hprev_eq : S.orbitPhi z a (i - 1) =
          S.germInv (goodOrb F k z (i - 1)) ∘ S.orbitPhi z a i :=
        funext (S.orbitPhi_pred_of_le z hia)
      rw [hi_sub, hprev_eq, fderiv_comp ζ hd_g hd_i, ContinuousLinearMap.comp_apply]
      calc cNorm (fderiv ℂ (S.germInv (goodOrb F k z (i - 1))) (S.orbitPhi z a i ζ)
              (fderiv ℂ (S.orbitPhi z a i) ζ w))
          ≤ 2 * (F.sec k).stepBound (goodOrb F k z (i - 1)) *
              cNorm (fderiv ℂ (S.orbitPhi z a i) ζ w) :=
            ((S.cNorm_germ_le (S.orb_mem hz (i - 1))).1 _ hΦ_mem _).2
        _ ≤ 2 * B_max * ((2 * B_max) ^ n * cNorm w) :=
            mul_le_mul (by linarith [hB (i - 1) hLi1 hi1R]) (ih (by omega) ζ hζ w)
              (cNorm_nonneg _) (by linarith)
        _ = (2 * B_max) ^ (n + 1) * cNorm w := by rw [pow_succ']; ring
  intro i hi ζ hζ p q
  rw [Finset.mem_Icc] at hi
  have hcN : ∀ w : ℂ × ℂ,
      cNorm (fderiv ℂ (S.orbitPhi z a i) ζ w) ≤ (2 * B_max) ^ (R_idx - L).toNat * cNorm w := by
    intro w
    by_cases hai : a ≤ i
    · have heq : a + ((i - a).toNat : ℤ) = i := by omega
      have h1 := hfwd_cNorm (i - a).toNat (by omega) ζ hζ w
      rw [heq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hpow_mono _ _ (by omega)) (cNorm_nonneg w))
    · have heq : a - ((a - i).toNat : ℤ) = i := by omega
      have h1 := hbwd_cNorm (a - i).toNat (by omega) ζ hζ w
      rw [heq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hpow_mono _ _ (by omega)) (cNorm_nonneg w))
  have h10 : cNorm ((1 : ℂ), (0 : ℂ)) = 1 := by unfold cNorm cNormSq; simp
  have h01 : cNorm ((0 : ℂ), (1 : ℂ)) = 1 := by unfold cNorm cNormSq; simp
  unfold SectionStageData.orbitDPhi cLinMat
  fin_cases p <;> fin_cases q
  · exact (le_max_left _ _).trans ((norm_le_cNorm _).trans ((hcN (1, 0)).trans (by rw [h10, mul_one])))
  · exact (le_max_left _ _).trans ((norm_le_cNorm _).trans ((hcN (0, 1)).trans (by rw [h01, mul_one])))
  · exact (le_max_right _ _).trans ((norm_le_cNorm _).trans ((hcN (1, 0)).trans (by rw [h10, mul_one])))
  · exact (le_max_right _ _).trans ((norm_le_cNorm _).trans ((hcN (0, 1)).trans (by rw [h01, mul_one])))

/-- Extending `HasValidContinuation` on `[L, R_idx]` (`t₁ ≤ L ≤ a ≤ R_idx ≤ t₂`) by up to `m_ext`
steps on each side to `[max t₁ (L - m_ext), min t₂ (R_idx + m_ext)]` whenever all step bounds on
`[t₁, t₂)` are at most `B_max ≥ 2`, `cNorm (orbitPhi i ζ) ≤ 2 * M' * cNorm ζ` at `L` and `R_idx`,
and `2 * M' * R_rad * (2 * B_max) ^ m_ext < (4 * B_max ^ 2)⁻¹`. -/
lemma SectionStageData.extend_validContinuation
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z : Torus} {t₁ t₂ a L R_idx : ℤ} {m_ext : ℕ} {R_rad M' B_max : ℝ}
    (hv : S.HasValidContinuation z a L R_idx R_rad)
    (ht₁L : t₁ ≤ L) (hRt₂ : R_idx ≤ t₂)
    (hB2 : 2 ≤ B_max) (hM'0 : 0 ≤ M')
    (hB : ∀ j : ℤ, t₁ ≤ j → j < t₂ → (F.sec k).stepBound (goodOrb F k z j) ≤ B_max)
    (hend_L : ∀ ζ ∈ cBall R_rad, cNorm (S.orbitPhi z a L ζ) ≤ 2 * M' * cNorm ζ)
    (hend_R : ∀ ζ ∈ cBall R_rad, cNorm (S.orbitPhi z a R_idx ζ) ≤ 2 * M' * cNorm ζ)
    (hsmall : 2 * M' * R_rad * (2 * B_max) ^ m_ext ≤ (5 * B_max ^ 2)⁻¹) :
    S.HasValidContinuation z a (max t₁ (L - (m_ext : ℤ))) (min t₂ (R_idx + (m_ext : ℤ))) R_rad := by
  obtain ⟨hz, hLa, haR, hRpos, hmargin⟩ := hv
  let L' := max t₁ (L - (m_ext : ℤ))
  let R' := min t₂ (R_idx + (m_ext : ℤ))
  have hL'L : L' ≤ L := by dsimp only [L']; omega
  have hRR' : R_idx ≤ R' := by dsimp only [R']; omega
  have htarget_lt : ∀ j : ℤ, t₁ ≤ j → j < t₂ →
      (5 * B_max ^ 2)⁻¹ < (4 * ((F.sec k).stepBound (goodOrb F k z j)) ^ 2)⁻¹ := by
    intro j h1 h2
    have hBj : 2 ≤ (F.sec k).stepBound (goodOrb F k z j) :=
      (S.germ_spec (S.orb_mem hz j)).1
    have hBj_le := hB j h1 h2
    apply inv_strictAnti₀ (by nlinarith)
    have hsq : ((F.sec k).stepBound (goodOrb F k z j)) ^ 2 ≤ B_max ^ 2 :=
      pow_le_pow_left₀ (by linarith) hBj_le 2
    nlinarith
  -- Rightward step bound for `0 ≤ r ≤ m_ext` with `R_idx + r ≤ R'`
  have hright : ∀ r : ℕ, r ≤ m_ext → R_idx + (r : ℤ) ≤ R' → ∀ ζ ∈ cBall R_rad,
      cNorm (S.orbitPhi z a (R_idx + (r : ℤ)) ζ) ≤ 2 * M' * R_rad * (2 * B_max) ^ r := by
    intro r
    induction r with
    | zero =>
      intro _ _ ζ hζ
      simp only [Nat.cast_zero, add_zero, pow_zero, mul_one]
      have hζ_lt : cNorm ζ < R_rad := (mem_cBall_iff hRpos).mp hζ
      exact (hend_R ζ hζ).trans (mul_le_mul_of_nonneg_left hζ_lt.le (by positivity))
    | succ r ih =>
      intro hrm hrR' ζ hζ
      let j := R_idx + (r : ℤ)
      have hj_t₁ : t₁ ≤ j := by dsimp only [j]; omega
      have hj_t₂ : j < t₂ := by dsimp only [j, R'] at hrR' ⊢; omega
      have hprev := ih (by omega) (by omega) ζ hζ
      have hprev_5 : cNorm (S.orbitPhi z a j ζ) ≤ (5 * B_max ^ 2)⁻¹ := by
        calc cNorm (S.orbitPhi z a j ζ)
            ≤ 2 * M' * R_rad * (2 * B_max) ^ r := hprev
          _ ≤ 2 * M' * R_rad * (2 * B_max) ^ m_ext :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
          _ ≤ (5 * B_max ^ 2)⁻¹ := hsmall
      have hBj : 2 ≤ (F.sec k).stepBound (goodOrb F k z j) :=
        (S.germ_spec (S.orb_mem hz j)).1
      have hmem_Bj : S.orbitPhi z a j ζ ∈ cBall ((F.sec k).stepBound (goodOrb F k z j))⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        exact lt_trans (lt_of_le_of_lt hprev_5 (htarget_lt j hj_t₁ hj_t₂))
          (inv_strictAnti₀ (by linarith) (by nlinarith))
      have hai : a ≤ j := by dsimp only [j]; omega
      have hj_add : R_idx + ((r + 1 : ℕ) : ℤ) = j + 1 := by dsimp only [j]; push_cast; ring
      rw [hj_add, S.orbitPhi_succ_of_ge z hai ζ]
      calc cNorm (S.germFwd (goodOrb F k z j) (S.orbitPhi z a j ζ))
          ≤ 2 * (F.sec k).stepBound (goodOrb F k z j) * cNorm (S.orbitPhi z a j ζ) :=
            ((S.cNorm_germ_le (S.orb_mem hz j)).2 _ hmem_Bj).1
        _ ≤ (2 * B_max) * (2 * M' * R_rad * (2 * B_max) ^ r) :=
            mul_le_mul (by linarith [hB j hj_t₁ hj_t₂]) hprev (cNorm_nonneg _) (by linarith)
        _ = 2 * M' * R_rad * (2 * B_max) ^ (r + 1) := by rw [pow_succ]; ring
  -- Leftward step bound for `0 ≤ r ≤ m_ext` with `L' ≤ L - r`
  have hleft : ∀ r : ℕ, r ≤ m_ext → L' ≤ L - (r : ℤ) → ∀ ζ ∈ cBall R_rad,
      cNorm (S.orbitPhi z a (L - (r : ℤ)) ζ) ≤ 2 * M' * R_rad * (2 * B_max) ^ r := by
    intro r
    induction r with
    | zero =>
      intro _ _ ζ hζ
      simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one]
      have hζ_lt : cNorm ζ < R_rad := (mem_cBall_iff hRpos).mp hζ
      exact (hend_L ζ hζ).trans (mul_le_mul_of_nonneg_left hζ_lt.le (by positivity))
    | succ r ih =>
      intro hrm hrL' ζ hζ
      let j := L - (r : ℤ)
      have hj1_t₁ : t₁ ≤ j - 1 := by dsimp only [j, L'] at hrL' ⊢; push_cast at hrL'; omega
      have hj1_t₂ : j - 1 < t₂ := by dsimp only [j]; omega
      have hprev := ih (by omega) (by omega) ζ hζ
      have hprev_5 : cNorm (S.orbitPhi z a j ζ) ≤ (5 * B_max ^ 2)⁻¹ := by
        calc cNorm (S.orbitPhi z a j ζ)
            ≤ 2 * M' * R_rad * (2 * B_max) ^ r := hprev
          _ ≤ 2 * M' * R_rad * (2 * B_max) ^ m_ext :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
          _ ≤ (5 * B_max ^ 2)⁻¹ := hsmall
      have hBj : 2 ≤ (F.sec k).stepBound (goodOrb F k z (j - 1)) :=
        (S.germ_spec (S.orb_mem hz (j - 1))).1
      have hmem_Bj : S.orbitPhi z a j ζ ∈
          cBall ((F.sec k).stepBound (goodOrb F k z (j - 1)))⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        exact lt_trans (lt_of_le_of_lt hprev_5 (htarget_lt (j - 1) hj1_t₁ hj1_t₂))
          (inv_strictAnti₀ (by linarith) (by nlinarith))
      have hja : j ≤ a := by dsimp only [j]; omega
      have hj_sub : L - ((r + 1 : ℕ) : ℤ) = j - 1 := by dsimp only [j]; push_cast; ring
      rw [hj_sub, S.orbitPhi_pred_of_le z hja ζ]
      calc cNorm (S.germInv (goodOrb F k z (j - 1)) (S.orbitPhi z a j ζ))
          ≤ 2 * (F.sec k).stepBound (goodOrb F k z (j - 1)) * cNorm (S.orbitPhi z a j ζ) :=
            ((S.cNorm_germ_le (S.orb_mem hz (j - 1))).2 _ hmem_Bj).2
        _ ≤ (2 * B_max) * (2 * M' * R_rad * (2 * B_max) ^ r) :=
            mul_le_mul (by linarith [hB (j - 1) hj1_t₁ hj1_t₂]) hprev (cNorm_nonneg _) (by linarith)
        _ = 2 * M' * R_rad * (2 * B_max) ^ (r + 1) := by rw [pow_succ]; ring
  refine ⟨hz, by omega, by omega, hRpos, fun i hL'i hiR' ζ hζ => ?_⟩
  by_cases hmid : L ≤ i ∧ i < R_idx
  · exact hmargin i hmid.1 hmid.2 ζ hζ
  · have hit₁ : t₁ ≤ i := (le_max_left _ _).trans hL'i
    have hit₂ : i < t₂ := lt_of_lt_of_le hiR' (min_le_left _ _)
    by_cases hltL : i < L
    · -- Both `i` and `i + 1` are `≤ L`
      let r₁ : ℕ := (L - i).toNat
      let r₂ : ℕ := (L - (i + 1)).toNat
      have hr₁_eq : L - (r₁ : ℤ) = i := by dsimp only [r₁]; omega
      have hr₂_eq : L - (r₂ : ℤ) = i + 1 := by dsimp only [r₂]; omega
      have hr₁_le : r₁ ≤ m_ext := by dsimp only [r₁, L'] at hL'i ⊢; omega
      have hr₂_le : r₂ ≤ m_ext := by dsimp only [r₂, L'] at hL'i ⊢; omega
      have hb₁ : cNorm (S.orbitPhi z a i ζ) ≤ (5 * B_max ^ 2)⁻¹ := by
        rw [← hr₁_eq]
        exact (hleft r₁ hr₁_le (by omega) ζ hζ).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hr₁_le) (by positivity)).trans
            hsmall)
      have hb₂ : cNorm (S.orbitPhi z a (i + 1) ζ) ≤ (5 * B_max ^ 2)⁻¹ := by
        rw [← hr₂_eq]
        exact (hleft r₂ hr₂_le (by omega) ζ hζ).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hr₂_le) (by positivity)).trans
            hsmall)
      exact ⟨lt_of_le_of_lt hb₁ (htarget_lt i hit₁ hit₂),
        lt_of_le_of_lt hb₂ (htarget_lt i hit₁ hit₂)⟩
    · -- Both `i` and `i + 1` are `≥ R_idx`
      have hRi : R_idx ≤ i := by omega
      let r₁ : ℕ := (i - R_idx).toNat
      let r₂ : ℕ := (i + 1 - R_idx).toNat
      have hr₁_eq : R_idx + (r₁ : ℤ) = i := by dsimp only [r₁]; omega
      have hr₂_eq : R_idx + (r₂ : ℤ) = i + 1 := by dsimp only [r₂]; omega
      have hr₁_le : r₁ ≤ m_ext := by dsimp only [r₁, R'] at hiR' ⊢; omega
      have hr₂_le : r₂ ≤ m_ext := by dsimp only [r₂, R'] at hiR' ⊢; omega
      have hb₁ : cNorm (S.orbitPhi z a i ζ) ≤ (5 * B_max ^ 2)⁻¹ := by
        rw [← hr₁_eq]
        exact (hright r₁ hr₁_le (by omega) ζ hζ).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hr₁_le) (by positivity)).trans
            hsmall)
      have hb₂ : cNorm (S.orbitPhi z a (i + 1) ζ) ≤ (5 * B_max ^ 2)⁻¹ := by
        rw [← hr₂_eq]
        exact (hright r₂ hr₂_le (by omega) ζ hζ).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hr₂_le) (by positivity)).trans
            hsmall)
      exact ⟨lt_of_le_of_lt hb₁ (htarget_lt i hit₁ hit₂),
        lt_of_le_of_lt hb₂ (htarget_lt i hit₁ hit₂)⟩

/-! #### Real 1-periodicity, inner-chart Lebesgue-null bad set, and complex germ shift equality -/

/-- Integer 1-periodicity of `F.sectionLiftStep k sh` when both endpoints have `.2.re ≠ 0` and
`|h_mult k * w| < (3/2) * C`. -/
lemma SectionStageData.sectionLiftStep_int_shift
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (sh : Bool) {x w : ℝ} (hw : |h_mult k * w| < (3 / 2 : ℝ) * C) (m : ℤ)
    (hne0 : (F.sectionLiftStep k sh ((x : ℂ), (w : ℂ))).2.re ≠ 0)
    (hnem : (F.sectionLiftStep k sh (((x + (m : ℝ) : ℝ) : ℂ), (w : ℂ))).2.re ≠ 0) :
    F.sectionLiftStep k sh (((x + (m : ℝ) : ℝ) : ℂ), (w : ℂ)) =
      ((F.sectionLiftStep k sh ((x : ℂ), (w : ℂ))).1 + (m : ℂ),
       (F.sectionLiftStep k sh ((x : ℂ), (w : ℂ))).2) := by
  have hnat : ∀ (u : ℝ), (F.sectionLiftStep k sh ((u : ℂ), (w : ℂ))).2.re ≠ 0 →
      ∀ n : ℕ,
        F.sectionLiftStep k sh (((u + (n : ℝ) : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k sh ((u : ℂ), (w : ℂ))).1 + (n : ℂ),
           (F.sectionLiftStep k sh ((u : ℂ), (w : ℂ))).2) := by
    intro u hu n
    induction n with
    | zero => simp
    | succ n ih =>
      have hne_n : (F.sectionLiftStep k sh (((u + (n : ℝ) : ℝ) : ℂ), (w : ℂ))).2.re ≠ 0 := by
        rw [ih]; exact hu
      have hstep := ((S.lift_per sh (u + (n : ℝ)) w hw).2 hne_n).2
      have hrew : u + ((n + 1 : ℕ) : ℝ) = (u + (n : ℝ)) + 1 := by push_cast; ring
      rw [hrew, hstep, ih]
      ext <;> push_cast <;> ring
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hnat x hne0 n
  | negSucc n =>
    have hback := hnat (x + (Int.negSucc n : ℝ)) hnem (n + 1)
    have hcancel : (x + (Int.negSucc n : ℝ)) + ((n + 1 : ℕ) : ℝ) = x := by
      push_cast; ring
    rw [hcancel] at hback
    ext
    · have h1 := congr_arg Prod.fst hback
      dsimp only
      rw [h1]
      push_cast
      ring
    · exact (congr_arg Prod.snd hback).symm

/-- Real-part `ℝ`-differentiability of `S.germFwd z` on the open Euclidean ball `u² + v² < Bz⁻²`. -/
lemma SectionStageData.differentiableOn_real_germFwd
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) {z : Torus} (hz : z ∈ F.goodCarrier k) :
    let r := ((F.sec k).stepBound z)⁻¹
    let U_real : Set (ℝ × ℝ) := { p | p.1 ^ 2 + p.2 ^ 2 < r ^ 2 }
    DifferentiableOn ℝ
      (fun p : ℝ × ℝ => ((S.germFwd z ((p.1 : ℂ), (p.2 : ℂ))).1.re,
        (S.germFwd z ((p.1 : ℂ), (p.2 : ℂ))).2.re)) U_real := by
  intro r U_real
  have hdf := (S.germ_spec hz).2.1
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 < r ^ 2 at hp
  have hmem_c : ((p.1 : ℂ), (p.2 : ℂ)) ∈ cBall r := ofReal_prod_mem_cBall hp
  have hd_c : DifferentiableAt ℂ (S.germFwd z) ((p.1 : ℂ), (p.2 : ℂ)) :=
    hdf.differentiableAt ((isOpen_cBall r).mem_nhds hmem_c)
  have hd_r : DifferentiableAt ℝ (S.germFwd z) ((p.1 : ℂ), (p.2 : ℂ)) :=
    hd_c.restrictScalars ℝ
  let embR : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
    Complex.ofRealCLM.prodMap Complex.ofRealCLM
  let projR : (ℂ × ℂ) →L[ℝ] (ℝ × ℝ) :=
    Complex.reCLM.prodMap Complex.reCLM
  have hcomp : DifferentiableAt ℝ (projR ∘ S.germFwd z ∘ embR) p :=
    projR.differentiableAt.comp p (hd_r.comp p embR.differentiableAt)
  exact hcomp.differentiableWithinAt

/-- Inner flat-chart rectangle `Ico 0 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀)`. -/
noncomputable def SectionStageData.innerRect
    (_S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀)

/-- Points `p ∈ innerRect` whose chart embedding `S.emb sh p` lands in `F.goodCarrier k` with
consistent `(sheet, phaseLift, energy)`. -/
def SectionStageData.chartGood
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (sh : Bool) : Set (ℝ × ℝ) :=
  { p ∈ S.innerRect |
    S.emb sh p ∈ F.goodCarrier k ∧
    (F.sec k).sheet (S.emb sh p) = sh ∧
    F.phaseLift k (S.emb sh p) = p.1 ∧
    (F.sec k).energy (S.emb sh p) = p.2 }

/-- 1-periodic union of `innerRect \ chartGood sh` across all integer horizontal translates. -/
noncomputable def SectionStageData.chartBadPer
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (sh : Bool) : Set (ℝ × ℝ) :=
  ⋃ m : ℤ, (fun p : ℝ × ℝ => (p.1 + (m : ℝ), p.2)) '' (S.innerRect \ S.chartGood sh)

lemma SectionStageData.volume_chartBadPer
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (sh : Bool) :
    volume (S.chartBadPer sh) = 0 := by
  -- Step 1: `area ((F.sec k).carrier \ F.goodCarrier k) = 0` from `prob_goodCarrier = 1`
  have hlt_top : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by
    unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
  have hprob_univ : (F.sec k).prob Set.univ = 1 := by
    dsimp only [ReturnSection.prob]
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (F.sec k).area_pos.ne' hlt_top.ne
  have hprob_compl : (F.sec k).prob (F.goodCarrier k)ᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := (F.sec k).prob) (F.measurable_goodCarrier k)
    rw [S.prob_goodCarrier, hprob_univ] at hadd
    have h1 : (1 : ℝ≥0∞) + (F.sec k).prob (F.goodCarrier k)ᶜ = 1 + 0 := by
      rw [add_zero]; exact hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1
  let E_bad : Set Torus := (F.sec k).carrier \ F.goodCarrier k
  have hE_meas : MeasurableSet E_bad :=
    (F.sec k).measurable_carrier.diff (F.measurable_goodCarrier k)
  have harea_bad : SmallParameterStandardMap.area E_bad = 0 := by
    have hset : (F.goodCarrier k)ᶜ ∩ (F.sec k).carrier = E_bad := by
      ext x; simp [E_bad, and_comm]
    have hp : (F.sec k).prob (F.goodCarrier k)ᶜ =
        (SmallParameterStandardMap.area (F.sec k).carrier)⁻¹ * SmallParameterStandardMap.area E_bad := by
      dsimp only [ReturnSection.prob]
      rw [Measure.smul_apply, Measure.restrict_apply (F.measurable_goodCarrier k).compl,
        smul_eq_mul, hset]
    rw [hprob_compl] at hp
    have hinv_ne : (SmallParameterStandardMap.area (F.sec k).carrier)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr hlt_top.ne
    exact ((mul_eq_zero.mp hp.symm).resolve_left hinv_ne)
  -- Step 2: chart preimage of `E_bad` has 2D Lebesgue measure `0`
  have hchart_bad0 :
      volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k + M₀ ∧
        S.emb sh p ∈ E_bad } = 0 := by
    have harea_sh : SmallParameterStandardMap.area (E_bad ∩ { z | (F.sec k).sheet z = sh }) = 0 :=
      measure_mono_null Set.inter_subset_left harea_bad
    rw [S.area_chart E_bad hE_meas Set.sdiff_subset sh] at harea_sh
    have hpref_pos : 0 < aScale k * h_mult k * b k / (4 * Real.pi ^ 2) := by
      have := S.ha_pos; have := S.hh_pos; have := S.hb_pos; positivity
    have hpref_ne : ENNReal.ofReal (aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hpref_pos
    exact (mul_eq_zero.mp harea_sh).resolve_left hpref_ne
  -- Step 3: `volume (innerRect \ chartGood sh) = 0`
  have hinner_ae : volume (S.innerRect \ { p ∈ S.innerRect |
      S.emb sh p ∈ (F.sec k).carrier ∧
      (F.sec k).sheet (S.emb sh p) = sh ∧
      F.phaseLift k (S.emb sh p) = p.1 ∧
      (F.sec k).energy (S.emb sh p) = p.2 }) = 0 := by
    have hae := S.emb_inner sh
    rw [ae_restrict_iff' (measurableSet_Ico.prod measurableSet_Ioo), ae_iff] at hae
    refine measure_mono_null (fun p hp => ?_) hae
    intro himp
    exact hp.2 ⟨hp.1, himp hp.1⟩
  have hbase0 : volume (S.innerRect \ S.chartGood sh) = 0 := by
    refine measure_mono_null ?_ (measure_union_null hinner_ae hchart_bad0)
    intro p ⟨hp_in, hp_not⟩
    by_cases hreg : S.emb sh p ∈ (F.sec k).carrier ∧
        (F.sec k).sheet (S.emb sh p) = sh ∧
        F.phaseLift k (S.emb sh p) = p.1 ∧
        (F.sec k).energy (S.emb sh p) = p.2
    · right
      have hnot_good : S.emb sh p ∉ F.goodCarrier k := fun hg =>
        hp_not ⟨hp_in, hg, hreg.2.1, hreg.2.2.1, hreg.2.2.2⟩
      refine ⟨hp_in.1, ?_, ⟨hreg.1, hnot_good⟩⟩
      have hp2 := hp_in.2
      rw [Set.mem_Ioo] at hp2
      rw [abs_lt]
      have hM0 := S.hM₀_nn
      exact ⟨by linarith, by linarith⟩
    · left
      exact ⟨hp_in, fun h => hreg h.2⟩
  -- Step 4: countable union of integer horizontal translates has measure `0`
  unfold SectionStageData.chartBadPer
  refine measure_iUnion_null fun m => ?_
  have hshift : (fun p : ℝ × ℝ => (p.1 + (m : ℝ), p.2)) =
      fun p => p + ((m : ℝ), (0 : ℝ)) := by
    ext p <;> simp
  rw [hshift]
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ := volume) (differentiable_id.add_const _).differentiableOn hbase0


/-- Real one-step forward displacement map `(u, v) ↦ Re(germFwd (orb t) (u, v))` on `ℝ × ℝ`. -/
noncomputable def SectionStageData.realStep
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z_ref : Torus) (t : ℤ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  let out := S.germFwd (goodOrb F k z_ref t) ((p.1 : ℂ), (p.2 : ℂ))
  (out.1.re, out.2.re)

/-- Multi-step real forward displacement `n` steps from date `j` along `z_ref`. -/
noncomputable def SectionStageData.realFwd
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z_ref : Torus) (j : ℤ) :
    ℕ → ℝ × ℝ → ℝ × ℝ
  | 0 => id
  | n + 1 => S.realStep z_ref (j + (n : ℤ)) ∘ S.realFwd z_ref j n

/-- Open domain of `realFwd z_ref j n` keeping every intermediate step inside `U_real`. -/
noncomputable def SectionStageData.domFwd
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z_ref : Torus) (j : ℤ) :
    ℕ → Set (ℝ × ℝ)
  | 0 => Set.univ
  | n + 1 =>
    S.domFwd z_ref j n ∩
      (S.realFwd z_ref j n) ⁻¹'
        { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 <
          ((F.sec k).stepBound (goodOrb F k z_ref (j + (n : ℤ))))⁻¹ ^ 2 }

/-- Measurable Lebesgue-null set `MeasNull ⊆ ℝ × ℝ` at date `a` avoiding `chartBadPer` on all
backward inner-chart steps `j ∈ [L, a)`. -/
lemma SectionStageData.exists_measurable_null_backward_chart
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z_ref : Torus} {a L R_idx : ℤ} {R_rad : ℝ}
    (hv_ref : S.HasValidContinuation z_ref a L R_idx R_rad) :
    ∃ MeasNull : Set (ℝ × ℝ),
      MeasurableSet MeasNull ∧
      volume MeasNull = 0 ∧
      ∀ Δ_a : ℝ × ℝ,
        ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) ∈ cBall R_rad →
        Δ_a ∉ MeasNull →
        ∀ j : ℤ, L ≤ j → j < a →
          let zj := goodOrb F k z_ref j
          let dup := (S.orbitPhi z_ref a j ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).1.re
          let dvp := (S.orbitPhi z_ref a j ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).2.re
          (F.phaseLift k zj + dup, (F.sec k).energy zj + dvp) ∉
            S.chartBadPer ((F.sec k).sheet zj) := by
  obtain ⟨hz_ref, hLa, haR, hRpos, hmargin_ref⟩ := hv_ref
  have href_props := S.validContinuation_props ⟨hz_ref, hLa, haR, hRpos, hmargin_ref⟩
  have hdom_diff : ∀ (j : ℤ) (n : ℕ),
      IsOpen (S.domFwd z_ref j n) ∧
      DifferentiableOn ℝ (S.realFwd z_ref j n) (S.domFwd z_ref j n) := by
    intro j n
    induction n with
    | zero =>
      exact ⟨isOpen_univ, differentiableOn_id⟩
    | succ n ih =>
      have hd_step : DifferentiableOn ℝ (S.realStep z_ref (j + (n : ℤ)))
          { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 <
            ((F.sec k).stepBound (goodOrb F k z_ref (j + (n : ℤ))))⁻¹ ^ 2 } :=
        S.differentiableOn_real_germFwd (S.orb_mem hz_ref (j + (n : ℤ)))
      have hop_ball : IsOpen { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 <
          ((F.sec k).stepBound (goodOrb F k z_ref (j + (n : ℤ))))⁻¹ ^ 2 } :=
        isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      refine ⟨ih.2.continuousOn.isOpen_inter_preimage ih.1 hop_ball, ?_⟩
      exact hd_step.comp (ih.2.mono Set.inter_subset_left) (fun _ h => h.2)
  let rawBadAt (j : ℤ) : Set (ℝ × ℝ) :=
    let zj := goodOrb F k z_ref j
    let shiftedBad : Set (ℝ × ℝ) :=
      (fun p : ℝ × ℝ => (p.1 - F.phaseLift k zj, p.2 - (F.sec k).energy zj)) ''
        S.chartBadPer ((F.sec k).sheet zj)
    (S.realFwd z_ref j (a - j).toNat) '' (S.domFwd z_ref j (a - j).toNat ∩ shiftedBad)
  have hvol_raw : ∀ j : ℤ, volume (rawBadAt j) = 0 := by
    intro j
    dsimp only [rawBadAt]
    let zj := goodOrb F k z_ref j
    have hsh_vol : volume ((fun p : ℝ × ℝ => (p.1 - F.phaseLift k zj, p.2 - (F.sec k).energy zj)) ''
        S.chartBadPer ((F.sec k).sheet zj)) = 0 := by
      have htr : (fun p : ℝ × ℝ => (p.1 - F.phaseLift k zj, p.2 - (F.sec k).energy zj)) =
          fun p => p + (-F.phaseLift k zj, -(F.sec k).energy zj) := by
        ext p <;> simp [sub_eq_add_neg]
      rw [htr]
      exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        (μ := volume) (differentiable_id.add_const _).differentiableOn (S.volume_chartBadPer _)
    have hinter0 : volume (S.domFwd z_ref j (a - j).toNat ∩
        ((fun p : ℝ × ℝ => (p.1 - F.phaseLift k zj, p.2 - (F.sec k).energy zj)) ''
          S.chartBadPer ((F.sec k).sheet zj))) = 0 :=
      measure_mono_null Set.inter_subset_right hsh_vol
    exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (μ := volume) ((hdom_diff j (a - j).toNat).2.mono Set.inter_subset_left) hinter0
  let rawUnion : Set (ℝ × ℝ) := ⋃ j ∈ Finset.Ico L a, rawBadAt j
  have hvol_union : volume rawUnion = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc volume rawUnion ≤ ∑ j ∈ Finset.Ico L a, volume (rawBadAt j) :=
          measure_biUnion_finset_le (Finset.Ico L a) rawBadAt
      _ = 0 := Finset.sum_eq_zero fun j _ => hvol_raw j
  obtain ⟨MeasNull, hraw_sub, hmeas_null, hvol_null⟩ :=
    exists_measurable_superset_of_null hvol_union
  refine ⟨MeasNull, hmeas_null, hvol_null, fun Δ_a hΔ_mem hΔ_not_null => ?_⟩
  have hfwd_shift : ∀ (i : ℤ) (m : ℕ) (q : ℝ × ℝ),
      S.realFwd z_ref (i - 1) (m + 1) q = S.realFwd z_ref i m (S.realStep z_ref (i - 1) q) ∧
      (q.1 ^ 2 + q.2 ^ 2 < ((F.sec k).stepBound (goodOrb F k z_ref (i - 1)))⁻¹ ^ 2 →
        S.realStep z_ref (i - 1) q ∈ S.domFwd z_ref i m →
        q ∈ S.domFwd z_ref (i - 1) (m + 1)) := by
    intro i m
    induction m with
    | zero =>
      intro q
      refine ⟨?_, fun hq _ => ⟨Set.mem_univ q, ?_⟩⟩
      · dsimp only [SectionStageData.realFwd, Function.comp_apply, id_eq]
        rw [Nat.cast_zero, add_zero]
      · dsimp only [SectionStageData.realFwd, id_eq]
        rwa [Nat.cast_zero, add_zero]
    | succ m ihm =>
      intro q
      have hidx : i - 1 + ((m + 1 : ℕ) : ℤ) = i + (m : ℤ) := by push_cast; ring
      have hval : S.realFwd z_ref (i - 1) (m + 2) q =
          S.realFwd z_ref i (m + 1) (S.realStep z_ref (i - 1) q) := by
        change S.realStep z_ref (i - 1 + ((m + 1 : ℕ) : ℤ)) (S.realFwd z_ref (i - 1) (m + 1) q) =
          S.realStep z_ref (i + (m : ℤ)) (S.realFwd z_ref i m (S.realStep z_ref (i - 1) q))
        rw [hidx, (ihm q).1]
      refine ⟨hval, fun hq hdom_m => ⟨(ihm q).2 hq hdom_m.1, ?_⟩⟩
      change (S.realFwd z_ref (i - 1) (m + 1) q).1 ^ 2 +
          (S.realFwd z_ref (i - 1) (m + 1) q).2 ^ 2 <
        ((F.sec k).stepBound (goodOrb F k z_ref (i - 1 + ((m + 1 : ℕ) : ℤ))))⁻¹ ^ 2
      rw [hidx, (ihm q).1]
      exact hdom_m.2
  have hrealFwd_inv : ∀ n : ℕ, L ≤ a - (n : ℤ) →
      let j := a - (n : ℤ)
      let pj : ℝ × ℝ :=
        ((S.orbitPhi z_ref a j ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).1.re,
         (S.orbitPhi z_ref a j ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).2.re)
      pj ∈ S.domFwd z_ref j n ∧ S.realFwd z_ref j n pj = Δ_a := by
    intro n
    induction n with
    | zero =>
      intro _
      dsimp only [SectionStageData.domFwd, SectionStageData.realFwd, id_eq]
      rw [Nat.cast_zero, sub_zero, S.orbitPhi_start]
      exact ⟨Set.mem_univ _, by ext <;> simp⟩
    | succ n ih =>
      intro hLn
      let i := a - (n : ℤ)
      have hLi1 : L ≤ i - 1 := by dsimp only [i]; push_cast at hLn; omega
      have hi1R : i - 1 < R_idx := by dsimp only [i]; omega
      have hi1_mem : i - 1 ∈ Finset.Icc L R_idx := Finset.mem_Icc.mpr ⟨hLi1, hi1R.le⟩
      obtain ⟨hdom_i, hval_i⟩ := ih (by omega)
      have hi_sub : a - ((n + 1 : ℕ) : ℤ) = i - 1 := by dsimp only [i]; push_cast; ring
      let pi1 : ℝ × ℝ :=
        ((S.orbitPhi z_ref a (i - 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).1.re,
         (S.orbitPhi z_ref a (i - 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).2.re)
      let pi : ℝ × ℝ :=
        ((S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).1.re,
         (S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).2.re)
      have him_i1 := (href_props.1 (i - 1) hi1_mem).2.2.2.1 Δ_a.1 Δ_a.2 hΔ_mem
      have hc_pi1 : ((pi1.1 : ℂ), (pi1.2 : ℂ)) =
          S.orbitPhi z_ref a (i - 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) := by
        ext <;> simp [pi1, Complex.ext_iff, him_i1.1, him_i1.2]
      have hstep_eq : S.realStep z_ref (i - 1) pi1 = pi := by
        dsimp only [SectionStageData.realStep]
        rw [hc_pi1]
        have hBi1 : 2 ≤ (F.sec k).stepBound (goodOrb F k z_ref (i - 1)) :=
          (S.germ_spec (S.orb_mem hz_ref (i - 1))).1
        have hm := (hmargin_ref (i - 1) hLi1 hi1R ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) hΔ_mem).2
        rw [sub_add_cancel] at hm
        have hmem_r2 : S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) ∈
            cBall (2 * ((F.sec k).stepBound (goodOrb F k z_ref (i - 1))) ^ 2)⁻¹ := by
          rw [mem_cBall_iff (inv_pos.mpr (by nlinarith))]
          exact lt_trans hm (inv_strictAnti₀ (by nlinarith) (by nlinarith))
        have hia : i ≤ a := by dsimp only [i]; omega
        rw [S.orbitPhi_pred_of_le z_ref hia,
          ((S.germ_spec (S.orb_mem hz_ref (i - 1))).2.2.2.2.2.2.1 _ hmem_r2).2.2.2]
      have hpi1_ball : pi1.1 ^ 2 + pi1.2 ^ 2 <
          ((F.sec k).stepBound (goodOrb F k z_ref (i - 1)))⁻¹ ^ 2 := by
        have hBi1 : 2 ≤ (F.sec k).stepBound (goodOrb F k z_ref (i - 1)) :=
          (S.germ_spec (S.orb_mem hz_ref (i - 1))).1
        have hm : ((pi1.1 : ℂ), (pi1.2 : ℂ)) ∈
            cBall ((F.sec k).stepBound (goodOrb F k z_ref (i - 1)))⁻¹ := by
          rw [hc_pi1, mem_cBall_iff (inv_pos.mpr (by linarith))]
          exact lt_trans (hmargin_ref (i - 1) hLi1 hi1R _ hΔ_mem).1
            (inv_strictAnti₀ (by linarith) (by nlinarith))
        change ‖(pi1.1 : ℂ)‖ ^ 2 + ‖(pi1.2 : ℂ)‖ ^ 2 < _ at hm
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hm
      dsimp only
      rw [hi_sub]
      refine ⟨(hfwd_shift i n pi1).2 hpi1_ball (by rwa [hstep_eq]), ?_⟩
      rw [(hfwd_shift i n pi1).1, hstep_eq, hval_i]
  intro j hLj hja zj dup dvp hmem_bad
  let n : ℕ := (a - j).toNat
  have hn_eq : a - (n : ℤ) = j := by dsimp only [n]; omega
  have hinv_j := hrealFwd_inv n (by omega)
  dsimp only at hinv_j
  rw [hn_eq] at hinv_j
  have hmem_raw : Δ_a ∈ rawBadAt j := by
    dsimp only [rawBadAt]
    refine ⟨(dup, dvp), ⟨hinv_j.1, ?_⟩, hinv_j.2⟩
    refine ⟨(F.phaseLift k zj + dup, (F.sec k).energy zj + dvp), hmem_bad, ?_⟩
    ext <;> dsimp only [zj] <;> ring
  exact hΔ_not_null (hraw_sub (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨hLj, hja⟩, hmem_raw⟩))

/-- One-step forward real branch tracking from `(z0, z1)` to `(returnMap z0, returnMap z1)`. -/
private lemma SectionStageData.real_branch_step_fwd
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z0 z1 : Torus} (hz0 : z0 ∈ F.goodCarrier k) (hz1 : z1 ∈ F.goodCarrier k)
    (hsh : (F.sec k).sheet z1 = (F.sec k).sheet z0)
    {m_i : ℤ} {Δ_i : ℂ × ℂ}
    (hm_i : Δ_i = (((F.phaseLift k z1 + (m_i : ℝ) - F.phaseLift k z0 : ℝ) : ℂ),
      (((F.sec k).energy z1 - (F.sec k).energy z0 : ℝ) : ℂ)))
    (hcN : cNorm Δ_i < (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹) :
    (F.sec k).sheet ((F.sec k).returnMap z1) = (F.sec k).sheet ((F.sec k).returnMap z0) ∧
    ∃ m_next : ℤ,
      S.germFwd z0 Δ_i =
        (((F.phaseLift k ((F.sec k).returnMap z1) + (m_next : ℝ) -
            F.phaseLift k ((F.sec k).returnMap z0) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z1) -
            (F.sec k).energy ((F.sec k).returnMap z0) : ℝ) : ℂ)) := by
  let du : ℝ := F.phaseLift k z1 + (m_i : ℝ) - F.phaseLift k z0
  let dv : ℝ := (F.sec k).energy z1 - (F.sec k).energy z0
  have hBi : 2 ≤ (F.sec k).stepBound z0 := (S.germ_spec hz0).1
  have hdu_cNorm : cNorm ((du : ℂ), (dv : ℂ)) < (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ := by
    simpa only [hm_i] using hcN
  have hmem_Bj : ((du : ℂ), (dv : ℂ)) ∈ cBall ((F.sec k).stepBound z0)⁻¹ := by
    rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
    exact lt_trans hdu_cNorm (inv_strictAnti₀ (by linarith) (by nlinarith))
  have hdu_sq : du ^ 2 + dv ^ 2 < ((F.sec k).stepBound z0)⁻¹ ^ 2 := by
    change ‖(du : ℂ)‖ ^ 2 + ‖(dv : ℂ)‖ ^ 2 < _ at hmem_Bj
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hmem_Bj
  have hsgn_next :
      0 < (F.sec k).energy ((F.sec k).returnMap z1) *
        (F.sec k).energy ((F.sec k).returnMap z0) := by
    have hdiff_le : ‖(S.germFwd z0 ((du : ℂ), (dv : ℂ))).2‖ <
        |(F.sec k).energy ((F.sec k).returnMap z0)| / 2 := by
      calc ‖(S.germFwd z0 ((du : ℂ), (dv : ℂ))).2‖
          ≤ cNorm (S.germFwd z0 ((du : ℂ), (dv : ℂ))) :=
            (le_max_right _ _).trans (norm_le_cNorm _)
        _ ≤ 2 * (F.sec k).stepBound z0 * cNorm ((du : ℂ), (dv : ℂ)) :=
            ((S.cNorm_germ_le hz0).2 _ hmem_Bj).1
        _ < 2 * (F.sec k).stepBound z0 * (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ :=
            mul_lt_mul_of_pos_left hdu_cNorm (by linarith)
        _ = (2 * (F.sec k).stepBound z0)⁻¹ := by
            have hne : (F.sec k).stepBound z0 ≠ 0 := by linarith
            field_simp [hne]; ring
        _ < ((F.sec k).stepBound z0)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
        _ ≤ |(F.sec k).energy ((F.sec k).returnMap z0)| / 2 :=
            (S.inv_stepBound_le_half_energy hz0).2
    obtain ⟨m_s0, hm_s0⟩ := (S.good_germs z0 hz0).2.2.2.2.2.2.2.2.1
    obtain ⟨m_s1, hm_s1⟩ := (S.good_germs z1 hz1).2.2.2.2.2.2.2.2.1
    have hg_eq := (S.germ_spec hz0).2.2.2.1 ((du : ℂ), (dv : ℂ)) hmem_Bj
    dsimp only at hg_eq
    have hsh_2 : (F.sectionLiftStep k ((F.sec k).sheet z0)
        (((F.phaseLift k z0 + du : ℝ) : ℂ), (((F.sec k).energy z0 + dv : ℝ) : ℂ))).2 =
        (((F.sec k).energy ((F.sec k).returnMap z0) : ℝ) : ℂ) +
          (S.germFwd z0 ((du : ℂ), (dv : ℂ))).2 := by
      have h1 := congr_arg Prod.snd hg_eq
      dsimp only at h1
      rw [hm_s0] at h1
      dsimp only at h1
      have hcast : (((F.phaseLift k z0 + du : ℝ) : ℂ), (((F.sec k).energy z0 + dv : ℝ) : ℂ)) =
          ((F.phaseLift k z0 : ℂ) + (du : ℂ), ((F.sec k).energy z0 : ℂ) + (dv : ℂ)) := by
        ext <;> push_cast <;> ring
      rw [hcast]
      linear_combination -h1
    have hre_diff : |(F.sectionLiftStep k ((F.sec k).sheet z0)
        (((F.phaseLift k z0 + du : ℝ) : ℂ), (((F.sec k).energy z0 + dv : ℝ) : ℂ))).2.re -
        (F.sec k).energy ((F.sec k).returnMap z0)| <
        |(F.sec k).energy ((F.sec k).returnMap z0)| / 2 := by
      have h2 := congr_arg Complex.re hsh_2
      simp only [Complex.add_re, Complex.ofReal_re] at h2
      rw [h2, add_sub_cancel_left]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hdiff_le
    have hw0_pos : 0 < ((F.sec k).energy ((F.sec k).returnMap z0)) ^ 2 :=
      (S.good_germs z0 hz0).2.2.2.2.2.2.2.1
    have hw0_ne : (F.sec k).energy ((F.sec k).returnMap z0) ≠ 0 :=
      fun h0 => by rw [h0] at hw0_pos; norm_num at hw0_pos
    have hw1_pos : 0 < ((F.sec k).energy ((F.sec k).returnMap z1)) ^ 2 :=
      (S.good_germs z1 hz1).2.2.2.2.2.2.2.1
    have hsh_prod : 0 < (F.sectionLiftStep k ((F.sec k).sheet z0)
        (((F.phaseLift k z0 + du : ℝ) : ℂ), (((F.sec k).energy z0 + dv : ℝ) : ℂ))).2.re *
        (F.sec k).energy ((F.sec k).returnMap z0) := by
      rw [abs_lt] at hre_diff
      by_cases hp : 0 < (F.sec k).energy ((F.sec k).returnMap z0)
      · rw [abs_of_pos hp] at hre_diff; nlinarith
      · have hn : (F.sec k).energy ((F.sec k).returnMap z0) < 0 :=
          lt_of_le_of_ne (not_lt.mp hp) hw0_ne
        rw [abs_of_neg hn] at hre_diff; nlinarith
    have hw1_cyl : |h_mult k * (F.sec k).energy z1| < (3 / 2 : ℝ) * C := by
      have he1 := (S.emb_good z1 hz1).1
      rw [abs_mul, abs_of_pos S.hh_pos]
      have hmul := mul_lt_mul_of_pos_left he1 S.hh_pos
      rw [mul_add, mul_div_cancel₀ _ S.hh_pos.ne'] at hmul
      linarith [S.hh_small_chart, S.hC_pos, S.hM₀_nn, S.hh_pos]
    have hdu_eq : F.phaseLift k z0 + du = F.phaseLift k z1 + (m_i : ℝ) := by
      dsimp only [du]; ring
    have hdv_eq : (F.sec k).energy z0 + dv = (F.sec k).energy z1 := by
      dsimp only [dv]; ring
    have hne_z1 : (F.sectionLiftStep k ((F.sec k).sheet z0)
        ((F.phaseLift k z1 : ℂ), ((F.sec k).energy z1 : ℂ))).2.re ≠ 0 := by
      rw [← hsh, hm_s1]; simp only [Complex.ofReal_re]
      intro h0; rw [h0] at hw1_pos; norm_num at hw1_pos
    have hne_z1m : (F.sectionLiftStep k ((F.sec k).sheet z0)
        (((F.phaseLift k z1 + (m_i : ℝ) : ℝ) : ℂ), ((F.sec k).energy z1 : ℂ))).2.re ≠ 0 := by
      rw [← hdu_eq, ← hdv_eq]
      intro h0; rw [h0, zero_mul] at hsh_prod; exact lt_irrefl 0 hsh_prod
    have hper := S.sectionLiftStep_int_shift ((F.sec k).sheet z0) hw1_cyl m_i hne_z1 hne_z1m
    have h2_eq : (F.sectionLiftStep k ((F.sec k).sheet z0)
        (((F.phaseLift k z0 + du : ℝ) : ℂ), (((F.sec k).energy z0 + dv : ℝ) : ℂ))).2.re =
        (F.sec k).energy ((F.sec k).returnMap z1) := by
      rw [hdu_eq, hdv_eq, hper]
      dsimp only
      rw [← hsh, hm_s1]
      simp
    rwa [h2_eq] at hsh_prod
  obtain ⟨hsh_next, m₁, hm₁⟩ :=
    (S.good_germs z0 hz0).2.2.2.2.2.2.2.2.2.1 z1 hz1 hsh hsgn_next m_i hdu_sq
  obtain ⟨m_s0, hm_s0⟩ := (S.good_germs z0 hz0).2.2.2.2.2.2.2.2.1
  refine ⟨hsh_next, m₁ - m_s0, ?_⟩
  rw [hm_i]
  have hg_eq := (S.germ_spec hz0).2.2.2.1 ((du : ℂ), (dv : ℂ)) hmem_Bj
  dsimp only [du, dv] at hm₁ hg_eq ⊢
  rw [hg_eq, hm_s0]
  have hm₁' : F.sectionLiftStep k ((F.sec k).sheet z0)
      ((F.phaseLift k z0 : ℂ) + ((F.phaseLift k z1 + (m_i : ℝ) - F.phaseLift k z0 : ℝ) : ℂ),
       ((F.sec k).energy z0 : ℂ) + (((F.sec k).energy z1 - (F.sec k).energy z0 : ℝ) : ℂ)) =
      (((F.phaseLift k ((F.sec k).returnMap z1) + (m₁ : ℝ) : ℝ) : ℂ),
       (((F.sec k).energy ((F.sec k).returnMap z1) : ℝ) : ℂ)) := by
    convert hm₁ using 2; ext <;> push_cast <;> ring
  rw [hm₁']
  ext <;> push_cast <;> ring

/-- One-step backward real branch tracking from `(zi0, zi1)` to `(zp0, zp1)` outside `chartBadPer`. -/
private lemma SectionStageData.real_branch_step_bwd
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {zp0 zp1 zi0 zi1 : Torus}
    (hzp0 : zp0 ∈ F.goodCarrier k) (hzp1 : zp1 ∈ F.goodCarrier k)
    (hzi0 : zi0 ∈ F.goodCarrier k) (hzi1 : zi1 ∈ F.goodCarrier k)
    (hret_zp0 : (F.sec k).returnMap zp0 = zi0)
    (hret_zp1 : (F.sec k).returnMap zp1 = zi1)
    (hinv_zi0 : F.returnInv k zi0 = zp0)
    (hinv_zi1 : F.returnInv k zi1 = zp1)
    (hsh_i : (F.sec k).sheet zi1 = (F.sec k).sheet zi0)
    {m_i : ℤ} {dup dvp : ℝ}
    (hdup_cNorm : cNorm ((dup : ℂ), (dvp : ℂ)) < (4 * ((F.sec k).stepBound zp0) ^ 2)⁻¹)
    (hdui_cNorm :
      let dui := F.phaseLift k zi1 + (m_i : ℝ) - F.phaseLift k zi0
      let dvi := (F.sec k).energy zi1 - (F.sec k).energy zi0
      cNorm ((dui : ℂ), (dvi : ℂ)) < (4 * ((F.sec k).stepBound zp0) ^ 2)⁻¹)
    (hfwd_dup :
      let dui := F.phaseLift k zi1 + (m_i : ℝ) - F.phaseLift k zi0
      let dvi := (F.sec k).energy zi1 - (F.sec k).energy zi0
      S.germFwd zp0 ((dup : ℂ), (dvp : ℂ)) = ((dui : ℂ), (dvi : ℂ)))
    (hnot_bad : (F.phaseLift k zp0 + dup, (F.sec k).energy zp0 + dvp) ∉
      S.chartBadPer ((F.sec k).sheet zp0)) :
    (F.sec k).sheet zp1 = (F.sec k).sheet zp0 ∧
    ∃ m_prev : ℤ,
      ((dup : ℂ), (dvp : ℂ)) =
        (((F.phaseLift k zp1 + (m_prev : ℝ) - F.phaseLift k zp0 : ℝ) : ℂ),
         (((F.sec k).energy zp1 - (F.sec k).energy zp0 : ℝ) : ℂ)) := by
  let dui : ℝ := F.phaseLift k zi1 + (m_i : ℝ) - F.phaseLift k zi0
  let dvi : ℝ := (F.sec k).energy zi1 - (F.sec k).energy zi0
  have hBp0 : 2 ≤ (F.sec k).stepBound zp0 := (S.germ_spec hzp0).1
  have hdup_r : ((dup : ℂ), (dvp : ℂ)) ∈ cBall ((F.sec k).stepBound zp0)⁻¹ := by
    rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
    exact lt_trans hdup_cNorm (inv_strictAnti₀ (by linarith) (by nlinarith))
  obtain ⟨m_sp0, hm_sp0⟩ := (S.good_germs zp0 hzp0).2.2.2.2.2.2.2.2.1
  rw [hret_zp0] at hm_sp0
  have hshifted_p0 :
      F.sectionLiftStep k ((F.sec k).sheet zp0)
        (((F.phaseLift k zp0 + dup : ℝ) : ℂ), (((F.sec k).energy zp0 + dvp : ℝ) : ℂ)) =
      (((F.phaseLift k zi1 + ((m_sp0 + m_i : ℤ) : ℝ) : ℝ) : ℂ),
       (((F.sec k).energy zi1 : ℝ) : ℂ)) := by
    have hg := (S.germ_spec hzp0).2.2.2.1 ((dup : ℂ), (dvp : ℂ)) hdup_r
    dsimp only at hg hfwd_dup
    rw [hfwd_dup, hm_sp0] at hg
    have hcast : (((F.phaseLift k zp0 + dup : ℝ) : ℂ),
        (((F.sec k).energy zp0 + dvp : ℝ) : ℂ)) =
        ((F.phaseLift k zp0 : ℂ) + (dup : ℂ), ((F.sec k).energy zp0 : ℂ) + (dvp : ℂ)) := by
      ext <;> push_cast <;> ring
    rw [hcast]
    ext
    · have h1 := congr_arg Prod.fst hg
      dsimp only at h1; push_cast at h1 ⊢; linear_combination -h1
    · have h2 := congr_arg Prod.snd hg
      dsimp only at h2; push_cast at h2 ⊢; linear_combination -h2
  have hsgn_i : 0 < (F.sec k).energy zi1 * (F.sec k).energy zi0 := by
    dsimp only at hdui_cNorm
    have hdvi_abs : |dvi| < |(F.sec k).energy zi0| / 2 := by
      have h1 : |dvi| ≤ cNorm ((dui : ℂ), (dvi : ℂ)) := by
        have := (le_max_right ‖(dui : ℂ)‖ ‖(dvi : ℂ)‖).trans
          (norm_le_cNorm ((dui : ℂ), (dvi : ℂ)))
        simpa only [Complex.norm_real, Real.norm_eq_abs] using this
      have h2 : (4 * ((F.sec k).stepBound zp0) ^ 2)⁻¹ < ((F.sec k).stepBound zp0)⁻¹ :=
        inv_strictAnti₀ (by linarith) (by nlinarith)
      have h3 := (S.inv_stepBound_le_half_energy hzp0).2
      rw [hret_zp0] at h3
      linarith
    have hw0_pos : 0 < ((F.sec k).energy zi0) ^ 2 := by
      have hsq := (S.good_germs zp0 hzp0).2.2.2.2.2.2.2.1
      rwa [hret_zp0] at hsq
    have hw0_ne : (F.sec k).energy zi0 ≠ 0 :=
      fun h0 => by rw [h0] at hw0_pos; norm_num at hw0_pos
    dsimp only [dvi] at hdvi_abs
    rw [abs_lt] at hdvi_abs
    by_cases hp : 0 < (F.sec k).energy zi0
    · rw [abs_of_pos hp] at hdvi_abs; nlinarith
    · have hn : (F.sec k).energy zi0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hw0_ne
      rw [abs_of_neg hn] at hdvi_abs; nlinarith
  have hdvp_le : |dvp| ≤ (1 / 2 : ℝ) := by
    have h1 : |dvp| ≤ cNorm ((dup : ℂ), (dvp : ℂ)) := by
      have := (le_max_right ‖(dup : ℂ)‖ ‖(dvp : ℂ)‖).trans
        (norm_le_cNorm ((dup : ℂ), (dvp : ℂ)))
      simpa only [Complex.norm_real, Real.norm_eq_abs] using this
    have h2 : (4 * ((F.sec k).stepBound zp0) ^ 2)⁻¹ ≤ (1 / 2 : ℝ) := by
      have : (2 : ℝ) ≤ 4 * ((F.sec k).stepBound zp0) ^ 2 := by nlinarith
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) this
    linarith
  have hzi1_ne : (F.sec k).energy zi1 ≠ 0 := by
    have hsq := (S.good_germs zp1 hzp1).2.2.2.2.2.2.2.1
    rw [hret_zp1] at hsq
    intro h0; rw [h0] at hsq; norm_num at hsq
  by_cases houter : C / 4 ≤ |(F.sec k).action (h_mult k) zi0|
  · dsimp only at hdui_cNorm
    have hdvi_half : |dvi| ≤ (1 / 2 : ℝ) := by
      have h1 : |dvi| ≤ cNorm ((dui : ℂ), (dvi : ℂ)) := by
        have := (le_max_right ‖(dui : ℂ)‖ ‖(dvi : ℂ)‖).trans
          (norm_le_cNorm ((dui : ℂ), (dvi : ℂ)))
        simpa only [Complex.norm_real, Real.norm_eq_abs] using this
      have h2 : (4 * ((F.sec k).stepBound zp0) ^ 2)⁻¹ ≤ (1 / 2 : ℝ) := by
        have : (2 : ℝ) ≤ 4 * ((F.sec k).stepBound zp0) ^ 2 := by nlinarith
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) this
      linarith
    have hact_diff : |(F.sec k).action (h_mult k) zi0 - (F.sec k).action (h_mult k) zi1| ≤
        C / 24 := by
      rw [abs_sub_comm]
      dsimp only [ReturnSection.action]
      rw [← mul_sub, abs_mul, abs_of_pos S.hh_pos]
      have hh12 : h_mult k ≤ C / 12 := by
        nlinarith [S.hh_small_chart, S.hM₀_nn, S.hh_pos]
      have hC_nn : 0 ≤ C / 12 := by have := S.hC_pos; positivity
      calc h_mult k * |dvi| ≤ (C / 12) * (1 / 2) :=
            mul_le_mul hh12 hdvi_half (abs_nonneg _) hC_nn
        _ = C / 24 := by ring
    have hzi0_6 : C / 6 ≤ |(F.sec k).action (h_mult k) zi0| := by linarith [S.hC_pos]
    have hzi1_6 : C / 6 ≤ |(F.sec k).action (h_mult k) zi1| := by
      have := abs_sub_abs_le_abs_sub ((F.sec k).action (h_mult k) zi0)
        ((F.sec k).action (h_mult k) zi1)
      linarith [S.hC_pos]
    have hsh_p0 := S.outer_returnInv_sheet zi0 hzi0 hzi0_6
    have hsh_p1 := S.outer_returnInv_sheet zi1 hzi1 hzi1_6
    rw [hinv_zi0] at hsh_p0
    rw [hinv_zi1] at hsh_p1
    have hpos_iff : (0 < (F.sec k).energy zi1) ↔ (0 < (F.sec k).energy zi0) :=
      ⟨fun _ => by nlinarith [hsgn_i], fun _ => by nlinarith [hsgn_i]⟩
    have hsh_p_eq : (F.sec k).sheet zp1 = (F.sec k).sheet zp0 := by
      rw [hsh_p0, hsh_p1, hsh_i]
      by_cases h0 : 0 < (F.sec k).energy zi0
      · simp [h0, hpos_iff.mpr h0]
      · have h1 : ¬(0 < (F.sec k).energy zi1) := fun h => h0 (hpos_iff.mp h)
        simp [h0, h1]
    obtain ⟨m_sp1, hm_sp1⟩ := (S.good_germs zp1 hzp1).2.2.2.2.2.2.2.2.1
    rw [hret_zp1] at hm_sp1
    have hw_p0_cyl : |h_mult k * ((F.sec k).energy zp0 + dvp)| < (3 / 2 : ℝ) * C := by
      have he := (S.emb_good zp0 hzp0).1
      rw [abs_mul, abs_of_pos S.hh_pos]
      have hsum : |(F.sec k).energy zp0 + dvp| < C / h_mult k + M₀ + 1 :=
        lt_of_le_of_lt (abs_add_le _ _) (by linarith)
      have hmul := mul_lt_mul_of_pos_left hsum S.hh_pos
      rw [mul_add, mul_add, mul_div_cancel₀ _ S.hh_pos.ne'] at hmul
      linarith [S.hh_small_chart, S.hC_pos, S.hM₀_nn, S.hh_pos]
    have hw_p1_cyl : |h_mult k * (F.sec k).energy zp1| < (3 / 2 : ℝ) * C := by
      have he := (S.emb_good zp1 hzp1).1
      rw [abs_mul, abs_of_pos S.hh_pos]
      have hmul := mul_lt_mul_of_pos_left he S.hh_pos
      rw [mul_add, mul_div_cancel₀ _ S.hh_pos.ne'] at hmul
      linarith [S.hh_small_chart, S.hC_pos, S.hM₀_nn, S.hh_pos]
    have hinj := S.lift_inj ((F.sec k).sheet zp0) ((F.sec k).sheet zp1)
      (F.phaseLift k zp0 + dup) ((F.sec k).energy zp0 + dvp)
      (F.phaseLift k zp1) ((F.sec k).energy zp1)
      hw_p0_cyl hw_p1_cyl
      (by rw [hshifted_p0]; simp [hzi1_ne])
      (by rw [hm_sp1]; simp [hzi1_ne])
      (by rw [hshifted_p0, hm_sp1, hsh_p_eq])
      (by rw [hshifted_p0, hm_sp1])
      ⟨m_sp1 - (m_sp0 + m_i), by
        rw [hshifted_p0, hm_sp1]
        simp only [Complex.ofReal_re, Int.cast_sub, Int.cast_add]
        ring⟩
    obtain ⟨_, hw_eq, m₀, hx_eq⟩ := hinj
    refine ⟨hsh_p_eq, -m₀, ?_⟩
    have hdup_val : dup = F.phaseLift k zp1 + ((-m₀ : ℤ) : ℝ) - F.phaseLift k zp0 := by
      push_cast; linarith
    have hdvp_val : dvp = (F.sec k).energy zp1 - (F.sec k).energy zp0 := by linarith
    rw [hdup_val, hdvp_val]
  · push Not at houter
    have hact_p0 : |(F.sec k).action (h_mult k) zp0| < C / 3 := by
      rw [← hinv_zi0]; exact S.inner_returnInv_action zi0 hzi0 houter
    have hwp0_lt : |(F.sec k).energy zp0| < C / (3 * h_mult k) := by
      dsimp only [ReturnSection.action] at hact_p0
      rw [abs_mul, abs_of_pos S.hh_pos] at hact_p0
      have hh3 : 0 < 3 * h_mult k := by linarith [S.hh_pos]
      rw [lt_div_iff₀ hh3]
      linarith
    let u_raw : ℝ := F.phaseLift k zp0 + dup
    let w_cand_val : ℝ := (F.sec k).energy zp0 + dvp
    let u_frac : ℝ := Int.fract u_raw
    let m_fl : ℤ := ⌊u_raw⌋
    have hp_inner : (u_frac, w_cand_val) ∈ S.innerRect := by
      refine ⟨⟨Int.fract_nonneg u_raw, Int.fract_lt_one u_raw⟩, ?_⟩
      rw [Set.mem_Ioo, ← abs_lt]
      have h1 : C / (3 * h_mult k) + 1 / 2 < C / h_mult k - M₀ := by
        have hh_pos := S.hh_pos
        have hch := S.hh_small_chart
        have hC := S.hC_pos
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hh_pos]
        have hdiv3 : C / (3 * h_mult k) * h_mult k = C / 3 := by
          rw [div_eq_mul_inv, mul_inv,
            show C * (3⁻¹ * (h_mult k)⁻¹) * h_mult k = C / 3 * ((h_mult k)⁻¹ * h_mult k) by ring,
            inv_mul_cancel₀ hh_pos.ne', mul_one]
        calc (C / (3 * h_mult k) + 1 / 2 + M₀) * h_mult k
            = C / (3 * h_mult k) * h_mult k + h_mult k * (M₀ + 1 / 2) := by ring
          _ = C / 3 + h_mult k * (M₀ + 1 / 2) := by rw [hdiv3]
          _ ≤ C / 3 + h_mult k * (M₀ + 2) := by nlinarith [hh_pos]
          _ ≤ C / 3 + C / 12 := by linarith
          _ < C := by linarith
      exact lt_trans (lt_of_le_of_lt (abs_add_le _ _) (add_lt_add_of_lt_of_le hwp0_lt hdvp_le)) h1
    have hp_chartGood : (u_frac, w_cand_val) ∈ S.chartGood ((F.sec k).sheet zp0) := by
      by_contra hnot_cg
      apply hnot_bad
      unfold SectionStageData.chartBadPer
      rw [Set.mem_iUnion]
      refine ⟨m_fl, (u_frac, w_cand_val), ⟨hp_inner, hnot_cg⟩, ?_⟩
      ext
      · dsimp only [u_frac, m_fl]; exact Int.fract_add_floor u_raw
      · rfl
    let w_cand := S.emb ((F.sec k).sheet zp0) (u_frac, w_cand_val)
    obtain ⟨_, hwc_good, hwc_sh, hwc_ph, hwc_en⟩ := hp_chartGood
    dsimp only at hwc_ph hwc_en
    obtain ⟨m_wc, hm_wc⟩ := (S.good_germs w_cand hwc_good).2.2.2.2.2.2.2.2.1
    have hw_cand_cyl : |h_mult k * w_cand_val| < (3 / 2 : ℝ) * C := by
      have he := (S.emb_good w_cand hwc_good).1
      rw [hwc_en] at he
      rw [abs_mul, abs_of_pos S.hh_pos]
      have hmul := mul_lt_mul_of_pos_left he S.hh_pos
      rw [mul_add, mul_div_cancel₀ _ S.hh_pos.ne'] at hmul
      linarith [S.hh_small_chart, S.hC_pos, S.hM₀_nn, S.hh_pos]
    have hwc_ne : (F.sectionLiftStep k ((F.sec k).sheet zp0)
        ((u_frac : ℂ), (w_cand_val : ℂ))).2.re ≠ 0 := by
      have hw1 := (S.good_germs w_cand hwc_good).2.2.2.2.2.2.2.1
      have hm_wc' := hm_wc
      rw [hwc_sh, hwc_ph, hwc_en] at hm_wc'
      rw [hm_wc']
      simp only [Complex.ofReal_re]
      intro h0; rw [h0] at hw1; norm_num at hw1
    have huraw_eq : u_frac + (m_fl : ℝ) = u_raw := Int.fract_add_floor u_raw
    have hper_wc := S.sectionLiftStep_int_shift ((F.sec k).sheet zp0) hw_cand_cyl m_fl
      hwc_ne (by rw [huraw_eq]; dsimp only [u_raw, w_cand_val]; rw [hshifted_p0]; simp [hzi1_ne])
    rw [huraw_eq] at hper_wc
    have hstep_wc_eq :
        F.sectionLiftStep k ((F.sec k).sheet zp0) ((u_frac : ℂ), (w_cand_val : ℂ)) =
          (((F.phaseLift k zi1 + ((m_sp0 + m_i - m_fl : ℤ) : ℝ) : ℝ) : ℂ),
           (((F.sec k).energy zi1 : ℝ) : ℂ)) := by
      dsimp only [u_raw, w_cand_val] at hper_wc ⊢
      rw [hshifted_p0] at hper_wc
      ext
      · have h1 := congr_arg Prod.fst hper_wc
        dsimp only at h1; push_cast at h1 ⊢; linear_combination -h1
      · exact (congr_arg Prod.snd hper_wc).symm
    have hret_wc_en : (F.sec k).energy ((F.sec k).returnMap w_cand) =
        (F.sec k).energy zi1 := by
      have h := hm_wc
      rw [hwc_sh, hwc_ph, hwc_en, hstep_wc_eq] at h
      have h2 := congr_arg (Complex.re ∘ Prod.snd) h
      simpa using h2.symm
    have hret_wc_ph : F.phaseLift k ((F.sec k).returnMap w_cand) =
        F.phaseLift k zi1 := by
      have h := hm_wc
      rw [hwc_sh, hwc_ph, hwc_en, hstep_wc_eq] at h
      have h1 := congr_arg (Complex.re ∘ Prod.fst) h
      simp only [Function.comp_apply, Complex.ofReal_re] at h1
      have hph1 := F.phaseLift_mem k ((F.sec k).returnMap w_cand)
      have hph2 := F.phaseLift_mem k zi1
      rw [Set.mem_Ico] at hph1 hph2
      have hint_zero : ((m_sp0 + m_i - m_fl - m_wc : ℤ) : ℝ) =
          F.phaseLift k ((F.sec k).returnMap w_cand) - F.phaseLift k zi1 := by
        push_cast at h1 ⊢; linarith
      have habs_lt1 : (-1 : ℝ) < ((m_sp0 + m_i - m_fl - m_wc : ℤ) : ℝ) ∧
          ((m_sp0 + m_i - m_fl - m_wc : ℤ) : ℝ) < 1 := by
        rw [hint_zero]; constructor <;> linarith
      have hm0 : m_sp0 + m_i - m_fl - m_wc = 0 := by
        have h1z : (-1 : ℤ) < m_sp0 + m_i - m_fl - m_wc := by exact_mod_cast habs_lt1.1
        have h2z : m_sp0 + m_i - m_fl - m_wc < 1 := by exact_mod_cast habs_lt1.2
        omega
      rw [hm0, Int.cast_zero] at hint_zero
      linarith
    have hdup_sq : (u_frac + (m_fl : ℝ) - F.phaseLift k zp0) ^ 2 +
        (w_cand_val - (F.sec k).energy zp0) ^ 2 <
        ((F.sec k).stepBound zp0)⁻¹ ^ 2 := by
      rw [huraw_eq]
      dsimp only [u_raw, w_cand_val]
      rw [add_sub_cancel_left, add_sub_cancel_left]
      change ‖(dup : ℂ)‖ ^ 2 + ‖(dvp : ℂ)‖ ^ 2 < _ at hdup_r
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hdup_r
    have hret_wc_sh : (F.sec k).sheet ((F.sec k).returnMap w_cand) =
        (F.sec k).sheet zi1 := by
      have hbr := (S.good_germs zp0 hzp0).2.2.2.2.2.2.2.2.2.1 w_cand hwc_good hwc_sh
        (by rw [hret_wc_en, hret_zp0]; exact hsgn_i) m_fl
        (by rw [hwc_ph, hwc_en]; exact hdup_sq)
      rw [hret_zp0, ← hsh_i] at hbr
      exact hbr.1
    have hret_wc_eq : (F.sec k).returnMap w_cand = zi1 := by
      have hw1_g : (F.sec k).returnMap w_cand ∈ F.goodCarrier k :=
        (S.good_germs w_cand hwc_good).1
      rw [← (S.emb_good _ hw1_g).2, ← (S.emb_good _ hzi1).2,
        hret_wc_sh, hret_wc_ph, hret_wc_en]
    have hzp1_eq : zp1 = w_cand := by
      rw [← hinv_zi1, ← hret_wc_eq, (S.good_germs w_cand hwc_good).2.2.1]
    rw [hzp1_eq]
    refine ⟨hwc_sh, m_fl, ?_⟩
    rw [hwc_ph, hwc_en, huraw_eq]
    dsimp only [u_raw, w_cand_val]
    ext <;> push_cast <;> ring

/-- Forward and backward real branch tracking from `z_ref` to `z` across `[L, R_idx]` outside
the inner-chart null set. -/
lemma SectionStageData.real_branch_tracking
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z_ref z : Torus} {a L R_idx : ℤ} {R_rad : ℝ}
    (hv_ref : S.HasValidContinuation z_ref a L R_idx R_rad)
    (hz : z ∈ F.goodCarrier k)
    (hsh_a : (F.sec k).sheet (goodOrb F k z a) = (F.sec k).sheet (goodOrb F k z_ref a))
    (hΔ_mem : let Δ_a :=
        (F.phaseLift k (goodOrb F k z a) - F.phaseLift k (goodOrb F k z_ref a),
         (F.sec k).energy (goodOrb F k z a) - (F.sec k).energy (goodOrb F k z_ref a))
      ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) ∈ cBall R_rad)
    (hno_bad : let Δ_a :=
        (F.phaseLift k (goodOrb F k z a) - F.phaseLift k (goodOrb F k z_ref a),
         (F.sec k).energy (goodOrb F k z a) - (F.sec k).energy (goodOrb F k z_ref a))
      ∀ j : ℤ, L ≤ j → j < a →
        let zj := goodOrb F k z_ref j
        let dup := (S.orbitPhi z_ref a j ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).1.re
        let dvp := (S.orbitPhi z_ref a j ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).2.re
        (F.phaseLift k zj + dup, (F.sec k).energy zj + dvp) ∉
          S.chartBadPer ((F.sec k).sheet zj)) :
    let Δ_a :=
      (F.phaseLift k (goodOrb F k z a) - F.phaseLift k (goodOrb F k z_ref a),
       (F.sec k).energy (goodOrb F k z a) - (F.sec k).energy (goodOrb F k z_ref a))
    ∀ i ∈ Finset.Icc L R_idx,
      (F.sec k).sheet (goodOrb F k z i) = (F.sec k).sheet (goodOrb F k z_ref i) ∧
      ∃ m_i : ℤ,
        S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
          (((F.phaseLift k (goodOrb F k z i) + (m_i : ℝ) -
              F.phaseLift k (goodOrb F k z_ref i) : ℝ) : ℂ),
           (((F.sec k).energy (goodOrb F k z i) -
              (F.sec k).energy (goodOrb F k z_ref i) : ℝ) : ℂ)) := by
  obtain ⟨hz_ref, hLa, haR, hRpos, hmargin_ref⟩ := hv_ref
  have href_real : ∀ i ∈ Finset.Icc L R_idx, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall R_rad →
      (S.orbitPhi z_ref a i (u, v)).1.im = 0 ∧ (S.orbitPhi z_ref a i (u, v)).2.im = 0 :=
    fun i hi => ((S.validContinuation_props ⟨hz_ref, hLa, haR, hRpos, hmargin_ref⟩).1 i hi).2.2.2.1
  intro Δ_a
  have htrack_fwd : ∀ n : ℕ, a + (n : ℤ) ≤ R_idx →
      (F.sec k).sheet (goodOrb F k z (a + (n : ℤ))) =
        (F.sec k).sheet (goodOrb F k z_ref (a + (n : ℤ))) ∧
      ∃ m_i : ℤ,
        S.orbitPhi z_ref a (a + (n : ℤ)) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
          (((F.phaseLift k (goodOrb F k z (a + (n : ℤ))) + (m_i : ℝ) -
              F.phaseLift k (goodOrb F k z_ref (a + (n : ℤ))) : ℝ) : ℂ),
           (((F.sec k).energy (goodOrb F k z (a + (n : ℤ))) -
              (F.sec k).energy (goodOrb F k z_ref (a + (n : ℤ))) : ℝ) : ℂ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero]
      exact ⟨hsh_a, 0, by simp [S.orbitPhi_start, Δ_a]⟩
    | succ n ih =>
      intro hnR
      have hi_add : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
      set i : ℤ := a + (n : ℤ)
      have hLi : L ≤ i := by omega
      have hiR : i < R_idx := by omega
      have hai : a ≤ i := by omega
      obtain ⟨hsh_i, m_i, hm_i⟩ := ih hiR.le
      have hz0_next : goodOrb F k z_ref (i + 1) = (F.sec k).returnMap (goodOrb F k z_ref i) :=
        goodOrb_succ F (fun w hw => (S.good_germs w hw).2.1)
          (fun w hw => (S.good_germs w hw).2.2.2.1) hz_ref i
      have hz1_next : goodOrb F k z (i + 1) = (F.sec k).returnMap (goodOrb F k z i) :=
        goodOrb_succ F (fun w hw => (S.good_germs w hw).2.1)
          (fun w hw => (S.good_germs w hw).2.2.2.1) hz i
      rw [hi_add, S.orbitPhi_succ_of_ge z_ref hai, hz0_next, hz1_next]
      exact S.real_branch_step_fwd (S.orb_mem hz_ref i) (S.orb_mem hz i) hsh_i hm_i
        (hmargin_ref i hLi hiR _ hΔ_mem).1
  have htrack_bwd : ∀ n : ℕ, L ≤ a - (n : ℤ) →
      (F.sec k).sheet (goodOrb F k z (a - (n : ℤ))) =
        (F.sec k).sheet (goodOrb F k z_ref (a - (n : ℤ))) ∧
      ∃ m_i : ℤ,
        S.orbitPhi z_ref a (a - (n : ℤ)) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
          (((F.phaseLift k (goodOrb F k z (a - (n : ℤ))) + (m_i : ℝ) -
              F.phaseLift k (goodOrb F k z_ref (a - (n : ℤ))) : ℝ) : ℂ),
           (((F.sec k).energy (goodOrb F k z (a - (n : ℤ))) -
              (F.sec k).energy (goodOrb F k z_ref (a - (n : ℤ))) : ℝ) : ℂ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, sub_zero, add_zero] using
        htrack_fwd 0 (by simpa only [Nat.cast_zero, add_zero] using haR)
    | succ n ih =>
      intro hLn
      have hi_sub : a - ((n + 1 : ℕ) : ℤ) = (a - (n : ℤ)) - 1 := by push_cast; ring
      set i : ℤ := a - (n : ℤ)
      have hLi1 : L ≤ i - 1 := by omega
      have hi1R : i - 1 < R_idx := by omega
      have hia : i ≤ a := by omega
      obtain ⟨hsh_i, m_i, hm_i⟩ := ih (by omega)
      have hret_zp0 : (F.sec k).returnMap (goodOrb F k z_ref (i - 1)) = goodOrb F k z_ref i := by
        have h := goodOrb_succ F (fun w hw => (S.good_germs w hw).2.1)
          (fun w hw => (S.good_germs w hw).2.2.2.1) hz_ref (i - 1)
        rw [sub_add_cancel] at h; exact h.symm
      have hret_zp1 : (F.sec k).returnMap (goodOrb F k z (i - 1)) = goodOrb F k z i := by
        have h := goodOrb_succ F (fun w hw => (S.good_germs w hw).2.1)
          (fun w hw => (S.good_germs w hw).2.2.2.1) hz (i - 1)
        rw [sub_add_cancel] at h; exact h.symm
      have hinv_zi0 : F.returnInv k (goodOrb F k z_ref i) = goodOrb F k z_ref (i - 1) :=
        (goodOrb_pred F (fun w hw => (S.good_germs w hw).1)
          (fun w hw => (S.good_germs w hw).2.1)
          (fun w hw => (S.good_germs w hw).2.2.1)
          (fun w hw => (S.good_germs w hw).2.2.2.1) hz_ref i).symm
      have hinv_zi1 : F.returnInv k (goodOrb F k z i) = goodOrb F k z (i - 1) :=
        (goodOrb_pred F (fun w hw => (S.good_germs w hw).1)
          (fun w hw => (S.good_germs w hw).2.1)
          (fun w hw => (S.good_germs w hw).2.2.1)
          (fun w hw => (S.good_germs w hw).2.2.2.1) hz i).symm
      let dup : ℝ := (S.orbitPhi z_ref a (i - 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).1.re
      let dvp : ℝ := (S.orbitPhi z_ref a (i - 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))).2.re
      have him_p := href_real (i - 1) (Finset.mem_Icc.mpr ⟨hLi1, hi1R.le⟩) Δ_a.1 Δ_a.2 hΔ_mem
      have hc_p : S.orbitPhi z_ref a (i - 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
          ((dup : ℂ), (dvp : ℂ)) := by
        ext <;> simp [dup, dvp, Complex.ext_iff, him_p.1, him_p.2]
      have hdup_cNorm : cNorm ((dup : ℂ), (dvp : ℂ)) <
          (4 * ((F.sec k).stepBound (goodOrb F k z_ref (i - 1))) ^ 2)⁻¹ := by
        rw [← hc_p]; exact (hmargin_ref (i - 1) hLi1 hi1R _ hΔ_mem).1
      have hm_i_cNorm : cNorm (S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))) <
          (4 * ((F.sec k).stepBound (goodOrb F k z_ref (i - 1))) ^ 2)⁻¹ := by
        have hm := (hmargin_ref (i - 1) hLi1 hi1R _ hΔ_mem).2
        rwa [sub_add_cancel] at hm
      have hBi1 : 2 ≤ (F.sec k).stepBound (goodOrb F k z_ref (i - 1)) :=
        (S.germ_spec (S.orb_mem hz_ref (i - 1))).1
      have hm_i_r2 : S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) ∈
          cBall (2 * ((F.sec k).stepBound (goodOrb F k z_ref (i - 1))) ^ 2)⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by nlinarith))]
        exact lt_trans hm_i_cNorm (inv_strictAnti₀ (by nlinarith) (by nlinarith))
      have hfwd_dup : S.germFwd (goodOrb F k z_ref (i - 1)) ((dup : ℂ), (dvp : ℂ)) =
          S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) := by
        rw [← hc_p, S.orbitPhi_pred_of_le z_ref hia]
        exact ((S.germ_spec (S.orb_mem hz_ref (i - 1))).2.2.2.2.2.2.1 _ hm_i_r2).2.2.2
      rw [hi_sub, hc_p]
      exact S.real_branch_step_bwd (m_i := m_i)
        (S.orb_mem hz_ref (i - 1)) (S.orb_mem hz (i - 1))
        (S.orb_mem hz_ref i) (S.orb_mem hz i) hret_zp0 hret_zp1 hinv_zi0 hinv_zi1 hsh_i
        hdup_cNorm (by dsimp only; rwa [← hm_i]) (by dsimp only; rwa [← hm_i])
        (hno_bad (i - 1) hLi1 (by omega))
  intro i hi
  rw [Finset.mem_Icc] at hi
  by_cases hai : a ≤ i
  · have heq : a + ((i - a).toNat : ℤ) = i := by omega
    have h := htrack_fwd (i - a).toNat (by omega)
    rwa [heq] at h
  · have heq : a - ((a - i).toNat : ℤ) = i := by omega
    have h := htrack_bwd (a - i).toNat (by omega)
    rwa [heq] at h

/-- One-step complex `germFwd` and `germInv` shift equality around any real-tracked step
`(z0, z1) ∈ (goodCarrier k)²`. -/
lemma SectionStageData.one_step_complex_germ_shift
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z0 z1 : Torus} (hz0 : z0 ∈ F.goodCarrier k) (hz1 : z1 ∈ F.goodCarrier k)
    (hsh : (F.sec k).sheet z1 = (F.sec k).sheet z0)
    {m_j : ℤ} {Δj Δj1 : ℂ × ℂ}
    (hm_j : Δj = (((F.phaseLift k z1 + (m_j : ℝ) - F.phaseLift k z0 : ℝ) : ℂ),
      (((F.sec k).energy z1 - (F.sec k).energy z0 : ℝ) : ℂ)))
    (hΔj_cN : cNorm Δj < (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹)
    (hΔj1_cN : cNorm Δj1 < (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹)
    (hΔj_step : Δj1 = S.germFwd z0 Δj) :
    ∃ ρ_j : ℝ, 0 < ρ_j ∧
      (∀ w ∈ cBall ρ_j, S.germFwd z0 (Δj + w) - Δj1 = S.germFwd z1 w) ∧
      (∀ w ∈ cBall ρ_j, S.germInv z0 (Δj1 + w) - Δj = S.germInv z1 w) := by
  have hB0 : 2 ≤ (F.sec k).stepBound z0 := (S.germ_spec hz0).1
  have hB1 : 2 ≤ (F.sec k).stepBound z1 := (S.germ_spec hz1).1
  let ρ₁ : ℝ :=
    min ((4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ - max (cNorm Δj) (cNorm Δj1))
      (4 * ((F.sec k).stepBound z1) ^ 2)⁻¹
  have hρ₁_pos : 0 < ρ₁ := by
    dsimp only [ρ₁]
    refine lt_min ?_ (inv_pos.mpr (by nlinarith))
    rw [sub_pos, max_lt_iff]
    exact ⟨hΔj_cN, hΔj1_cN⟩
  have hfwd_eq_ρ₁ : ∀ w ∈ cBall ρ₁, S.germFwd z0 (Δj + w) - Δj1 = S.germFwd z1 w := by
    have he1 := (S.emb_good z1 hz1).1
    let ρ_re : ℝ := min ρ₁ (C / (8 * h_mult k))
    have hρ_re_pos : 0 < ρ_re := lt_min hρ₁_pos (div_pos S.hC_pos (by linarith [S.hh_pos]))
    have hne_from_germ : ∀ (z_b : Torus) (hz_b : z_b ∈ F.goodCarrier k) (w_c : ℂ × ℂ),
        cNorm w_c < (4 * ((F.sec k).stepBound z_b) ^ 2)⁻¹ →
        (F.sectionLiftStep k ((F.sec k).sheet z_b)
          ((F.phaseLift k z_b : ℂ) + w_c.1, ((F.sec k).energy z_b : ℂ) + w_c.2)).2.re ≠ 0 := by
      intro z_b hz_b w_c hwc4
      have hBb : 2 ≤ (F.sec k).stepBound z_b := (S.germ_spec hz_b).1
      have hwc_r : w_c ∈ cBall ((F.sec k).stepBound z_b)⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        exact lt_trans hwc4 (inv_strictAnti₀ (by linarith) (by nlinarith))
      obtain ⟨m_sb, hm_sb⟩ := (S.good_germs z_b hz_b).2.2.2.2.2.2.2.2.1
      have hgb := (S.germ_spec hz_b).2.2.2.1 w_c hwc_r
      dsimp only at hgb; rw [hm_sb] at hgb
      have hdiff : ‖(S.germFwd z_b w_c).2‖ <
          |(F.sec k).energy ((F.sec k).returnMap z_b)| / 2 := by
        calc ‖(S.germFwd z_b w_c).2‖ ≤ cNorm (S.germFwd z_b w_c) :=
              (le_max_right _ _).trans (norm_le_cNorm _)
          _ ≤ 2 * (F.sec k).stepBound z_b * cNorm w_c :=
              ((S.cNorm_germ_le hz_b).2 _ hwc_r).1
          _ < 2 * (F.sec k).stepBound z_b * (4 * ((F.sec k).stepBound z_b) ^ 2)⁻¹ :=
              mul_lt_mul_of_pos_left hwc4 (by linarith)
          _ = (2 * (F.sec k).stepBound z_b)⁻¹ := by
              have hne : (F.sec k).stepBound z_b ≠ 0 := by linarith
              field_simp [hne]; ring
          _ < ((F.sec k).stepBound z_b)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
          _ ≤ |(F.sec k).energy ((F.sec k).returnMap z_b)| / 2 :=
              (S.inv_stepBound_le_half_energy hz_b).2
      have h2 := congr_arg (Complex.re ∘ Prod.snd) hgb
      simp only [Function.comp_apply, Complex.sub_re, Complex.ofReal_re] at h2
      have habs : |(F.sectionLiftStep k ((F.sec k).sheet z_b)
          ((F.phaseLift k z_b : ℂ) + w_c.1, ((F.sec k).energy z_b : ℂ) + w_c.2)).2.re -
          (F.sec k).energy ((F.sec k).returnMap z_b)| <
          |(F.sec k).energy ((F.sec k).returnMap z_b)| / 2 := by
        rw [← h2]; exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hdiff
      intro h0; rw [h0, zero_sub, abs_neg] at habs
      have hwb_pos := (S.good_germs z_b hz_b).2.2.2.2.2.2.2.1
      have : 0 < |(F.sec k).energy ((F.sec k).returnMap z_b)| :=
        abs_pos.mpr (fun hz => by rw [hz] at hwb_pos; norm_num at hwb_pos)
      linarith
    have hreal_agree : ∀ u v : ℝ, u ^ 2 + v ^ 2 < ρ_re ^ 2 →
        S.germFwd z0 (Δj + ((u : ℂ), (v : ℂ))) - Δj1 = S.germFwd z1 ((u : ℂ), (v : ℂ)) := by
      intro u v huv
      have hw_ρ₁ : ((u : ℂ), (v : ℂ)) ∈ cBall ρ₁ :=
        ofReal_prod_mem_cBall (lt_of_lt_of_le huv (pow_le_pow_left₀ hρ_re_pos.le (min_le_left _ _) 2))
      have hΔw_4 : cNorm (Δj + ((u : ℂ), (v : ℂ))) < (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ := by
        have hw_cN : cNorm ((u : ℂ), (v : ℂ)) < ρ₁ := (mem_cBall_iff hρ₁_pos).mp hw_ρ₁
        have h1 : ρ₁ ≤ (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ - max (cNorm Δj) (cNorm Δj1) :=
          min_le_left _ _
        have h2 : cNorm Δj ≤ max (cNorm Δj) (cNorm Δj1) := le_max_left _ _
        exact lt_of_le_of_lt (cNorm_triangle _ _) (by linarith)
      have hΔw_r0 : Δj + ((u : ℂ), (v : ℂ)) ∈ cBall ((F.sec k).stepBound z0)⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        exact lt_trans hΔw_4 (inv_strictAnti₀ (by linarith) (by nlinarith))
      have hΔ_r0 : Δj ∈ cBall ((F.sec k).stepBound z0)⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        exact lt_trans hΔj_cN (inv_strictAnti₀ (by linarith) (by nlinarith))
      have hw_4_z1 : cNorm ((u : ℂ), (v : ℂ)) < (4 * ((F.sec k).stepBound z1) ^ 2)⁻¹ :=
        lt_of_lt_of_le ((mem_cBall_iff hρ₁_pos).mp hw_ρ₁) (min_le_right _ _)
      have hw_r1 : ((u : ℂ), (v : ℂ)) ∈ cBall ((F.sec k).stepBound z1)⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        exact lt_trans hw_4_z1 (inv_strictAnti₀ (by linarith) (by nlinarith))
      have hw1v_cyl : |h_mult k * ((F.sec k).energy z1 + v)| < (3 / 2 : ℝ) * C := by
        have hv_lt : |v| < C / (8 * h_mult k) := by
          have hv2 : v ^ 2 < ρ_re ^ 2 := by nlinarith [sq_nonneg u]
          have habs : |v| < ρ_re := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hρ_re_pos.le]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hv2
          exact lt_of_lt_of_le habs (min_le_right _ _)
        rw [abs_mul, abs_of_pos S.hh_pos]
        have hsum : |(F.sec k).energy z1 + v| < C / h_mult k + M₀ + C / (8 * h_mult k) :=
          lt_of_le_of_lt (abs_add_le _ _) (add_lt_add he1 hv_lt)
        have hmul := mul_lt_mul_of_pos_left hsum S.hh_pos
        have h8 : h_mult k * (C / (8 * h_mult k)) = C / 8 := by field_simp [S.hh_pos.ne']
        rw [mul_add, mul_add, mul_div_cancel₀ _ S.hh_pos.ne', h8] at hmul
        linarith [S.hh_small_chart, S.hC_pos, S.hM₀_nn, S.hh_pos]
      have hw1_cyl0 : |h_mult k * (F.sec k).energy z1| < (3 / 2 : ℝ) * C := by
        rw [abs_mul, abs_of_pos S.hh_pos]
        have hmul := mul_lt_mul_of_pos_left he1 S.hh_pos
        rw [mul_add, mul_div_cancel₀ _ S.hh_pos.ne'] at hmul
        linarith [S.hh_small_chart, S.hC_pos, S.hM₀_nn, S.hh_pos]
      have hcast_uv : (((F.phaseLift k z1 + u : ℝ) : ℂ), (((F.sec k).energy z1 + v : ℝ) : ℂ)) =
          ((F.phaseLift k z1 : ℂ) + (u : ℂ), ((F.sec k).energy z1 : ℂ) + (v : ℂ)) := by
        ext <;> push_cast <;> ring
      have hcoord_eq :
          (((F.phaseLift k z1 + u + (m_j : ℝ) : ℝ) : ℂ),
           (((F.sec k).energy z1 + v : ℝ) : ℂ)) =
          ((F.phaseLift k z0 : ℂ) + (Δj + ((u : ℂ), (v : ℂ))).1,
           ((F.sec k).energy z0 : ℂ) + (Δj + ((u : ℂ), (v : ℂ))).2) := by
        change _ = ((F.phaseLift k z0 : ℂ) + (Δj.1 + (u : ℂ)),
          ((F.sec k).energy z0 : ℂ) + (Δj.2 + (v : ℂ)))
        rw [hm_j]; ext <;> push_cast <;> ring
      have hcoord_eq0 :
          (((F.phaseLift k z1 + (m_j : ℝ) : ℝ) : ℂ), (((F.sec k).energy z1 : ℝ) : ℂ)) =
          ((F.phaseLift k z0 : ℂ) + Δj.1, ((F.sec k).energy z0 : ℂ) + Δj.2) := by
        rw [hm_j]; ext <;> push_cast <;> ring
      have hper_uv := S.sectionLiftStep_int_shift ((F.sec k).sheet z0) hw1v_cyl m_j
        (by rw [← hsh, hcast_uv]; exact hne_from_germ z1 hz1 ((u : ℂ), (v : ℂ)) hw_4_z1)
        (by rw [hcoord_eq]; exact hne_from_germ z0 hz0 (Δj + ((u : ℂ), (v : ℂ))) hΔw_4)
      have hper_00 := S.sectionLiftStep_int_shift ((F.sec k).sheet z0) hw1_cyl0 m_j
        (by
          have h0 : ((F.phaseLift k z1 : ℂ), ((F.sec k).energy z1 : ℂ)) =
              ((F.phaseLift k z1 : ℂ) + 0, ((F.sec k).energy z1 : ℂ) + 0) := by ext <;> simp
          rw [← hsh, h0]
          exact hne_from_germ z1 hz1 (0, 0) (by rw [cNorm_zero]; exact inv_pos.mpr (by nlinarith)))
        (by rw [hcoord_eq0]; exact hne_from_germ z0 hz0 Δj hΔj_cN)
      rw [hΔj_step,
        (S.germ_spec hz0).2.2.2.1 (Δj + ((u : ℂ), (v : ℂ))) hΔw_r0,
        (S.germ_spec hz0).2.2.2.1 Δj hΔ_r0,
        (S.germ_spec hz1).2.2.2.1 ((u : ℂ), (v : ℂ)) hw_r1]
      dsimp only
      rw [← hcoord_eq, ← hcoord_eq0, hper_uv, hper_00, hsh, hcast_uv]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
    have hd_lhs : DifferentiableOn ℂ (fun w => S.germFwd z0 (Δj + w) - Δj1) (cBall ρ₁) := by
      refine ((S.germ_spec hz0).2.1.comp
        (differentiable_id.const_add Δj).differentiableOn ?_).sub (differentiableOn_const _)
      intro w hw
      rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
      have hw_cN : cNorm w < ρ₁ := (mem_cBall_iff hρ₁_pos).mp hw
      have h1 : ρ₁ ≤ (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ - max (cNorm Δj) (cNorm Δj1) :=
        min_le_left _ _
      have h2 : cNorm Δj ≤ max (cNorm Δj) (cNorm Δj1) := le_max_left _ _
      have hsum4 : cNorm (Δj + w) < (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ :=
        lt_of_le_of_lt (cNorm_triangle _ _) (by linarith)
      exact lt_trans hsum4 (inv_strictAnti₀ (by linarith) (by nlinarith))
    have hd_rhs : DifferentiableOn ℂ (S.germFwd z1) (cBall ρ₁) :=
      (S.germ_spec hz1).2.1.mono (cBall_mono hρ₁_pos.le
        ((min_le_right _ _).trans (inv_anti₀ (by linarith) (by nlinarith))))
    intro w hw
    ext
    · exact eqOn_cBall_of_real hρ_re_pos (min_le_left _ _)
        (differentiable_fst.comp_differentiableOn hd_lhs)
        (differentiable_fst.comp_differentiableOn hd_rhs)
        (fun u v huv => congr_arg Prod.fst (hreal_agree u v huv)) w hw
    · exact eqOn_cBall_of_real hρ_re_pos (min_le_left _ _)
        (differentiable_snd.comp_differentiableOn hd_lhs)
        (differentiable_snd.comp_differentiableOn hd_rhs)
        (fun u v huv => congr_arg Prod.snd (hreal_agree u v huv)) w hw
  let ρ_j : ℝ := ρ₁ / (2 * (F.sec k).stepBound z1 + 1)
  have hρ_j_pos : 0 < ρ_j := div_pos hρ₁_pos (by linarith)
  refine ⟨ρ_j, hρ_j_pos, fun w hw => hfwd_eq_ρ₁ w (cBall_mono hρ_j_pos.le
    (div_le_self hρ₁_pos.le (by linarith)) hw), ?_⟩
  intro w hw
  have hw_cN : cNorm w < ρ_j := (mem_cBall_iff hρ_j_pos).mp hw
  have hw_r2_z1 : w ∈ cBall (2 * ((F.sec k).stepBound z1) ^ 2)⁻¹ := by
    rw [mem_cBall_iff (inv_pos.mpr (by nlinarith))]
    have hρ_le : ρ_j ≤ ρ₁ := div_le_self hρ₁_pos.le (by linarith)
    exact lt_trans (lt_of_lt_of_le hw_cN (hρ_le.trans (min_le_right _ _)))
      (inv_strictAnti₀ (by nlinarith) (by nlinarith))
  have hw_r1 : w ∈ cBall ((F.sec k).stepBound z1)⁻¹ :=
    cBall_mono (by positivity) (inv_anti₀ (by linarith) (by nlinarith)) hw_r2_z1
  have hinv_cN : cNorm (S.germInv z1 w) < ρ₁ := by
    calc cNorm (S.germInv z1 w)
        ≤ 2 * (F.sec k).stepBound z1 * cNorm w := ((S.cNorm_germ_le hz1).2 w hw_r1).2
      _ < (2 * (F.sec k).stepBound z1 + 1) * ρ_j := by nlinarith [cNorm_nonneg w]
      _ = ρ₁ := mul_div_cancel₀ _ (by linarith)
  have heq_f := hfwd_eq_ρ₁ (S.germInv z1 w) ((mem_cBall_iff hρ₁_pos).mpr hinv_cN)
  rw [((S.germ_spec hz1).2.2.2.2.2.2.1 w hw_r2_z1).2.2.2] at heq_f
  have hsum_eq : S.germFwd z0 (Δj + S.germInv z1 w) = Δj1 + w :=
    (add_sub_cancel Δj1 (S.germFwd z0 (Δj + S.germInv z1 w))).symm.trans (by rw [heq_f])
  have hsum_r2_z0 : Δj + S.germInv z1 w ∈ cBall (2 * ((F.sec k).stepBound z0) ^ 2)⁻¹ := by
    rw [mem_cBall_iff (inv_pos.mpr (by nlinarith))]
    have h1 : ρ₁ ≤ (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ - max (cNorm Δj) (cNorm Δj1) :=
      min_le_left _ _
    have h2 : cNorm Δj ≤ max (cNorm Δj) (cNorm Δj1) := le_max_left _ _
    have hsum4 : cNorm (Δj + S.germInv z1 w) < (4 * ((F.sec k).stepBound z0) ^ 2)⁻¹ :=
      lt_of_le_of_lt (cNorm_triangle _ _) (by linarith)
    exact lt_trans hsum4 (inv_strictAnti₀ (by nlinarith) (by nlinarith))
  have happly := ((S.germ_spec hz0).2.2.2.2.2.2.1 _ hsum_r2_z0).2.1
  rw [hsum_eq] at happly
  rw [happly, add_sub_cancel_left]

/-- **Two-Sided Branch & Complex Germ Shift Invariance**:
Given `S.HasValidContinuation z_ref a L R_idx R_rad`, there is a measurable Lebesgue-null set
`MeasNull ⊆ ℝ × ℝ` (`volume MeasNull = 0`) such that every `z` with
`S.HasValidContinuation z a L R_idx R_rad`, matching sheet at `a`, real offset
`Δ_a = (x_z - x_ref, w_z - w_ref)` satisfying `Δ_a.1² + Δ_a.2² < (R_rad / 4)²`, and
`Δ_a ∉ MeasNull` has identical shifted Jacobian matrices
`S.orbitDPhi z a i ζ = S.orbitDPhi z_ref a i (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ)`
for all `i ∈ [L, R_idx]` and `ζ ∈ cBall (R_rad / 2)`. -/
theorem SectionStageData.exists_measurable_null_germ_shift
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z_ref : Torus} {a L R_idx : ℤ} {R_rad : ℝ}
    (hv_ref : S.HasValidContinuation z_ref a L R_idx R_rad) :
    ∃ MeasNull : Set (ℝ × ℝ),
      MeasurableSet MeasNull ∧
      volume MeasNull = 0 ∧
      ∀ {z : Torus},
        S.HasValidContinuation z a L R_idx R_rad →
        (F.sec k).sheet (goodOrb F k z a) = (F.sec k).sheet (goodOrb F k z_ref a) →
        let Δ_a : ℝ × ℝ :=
          (F.phaseLift k (goodOrb F k z a) - F.phaseLift k (goodOrb F k z_ref a),
           (F.sec k).energy (goodOrb F k z a) - (F.sec k).energy (goodOrb F k z_ref a))
        Δ_a.1 ^ 2 + Δ_a.2 ^ 2 < (R_rad / 4) ^ 2 →
        Δ_a ∉ MeasNull →
        ∀ i ∈ Finset.Icc L R_idx, ∀ ζ ∈ cBall (R_rad / 2), ∀ p q : Fin 2,
          S.orbitDPhi z a i ζ p q =
            S.orbitDPhi z_ref a i (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) p q := by
  obtain ⟨MeasNull, hmeas_null, hvol_null, hno_bad_of⟩ :=
    S.exists_measurable_null_backward_chart hv_ref
  refine ⟨MeasNull, hmeas_null, hvol_null, ?_⟩
  intro z hv_z hsh_a Δ_a hΔ_sq hΔ_not_null
  obtain ⟨hz_ref, hLa, haR, hRpos, hmargin_ref⟩ := hv_ref
  obtain ⟨hz, _, _, _, hmargin_z⟩ := hv_z
  have href_props := S.validContinuation_props ⟨hz_ref, hLa, haR, hRpos, hmargin_ref⟩
  have hz_props := S.validContinuation_props ⟨hz, hLa, haR, hRpos, hmargin_z⟩
  have hΔ_mem : ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) ∈ cBall R_rad :=
    ofReal_prod_mem_cBall (lt_trans hΔ_sq (by nlinarith))
  have htrack := S.real_branch_tracking ⟨hz_ref, hLa, haR, hRpos, hmargin_ref⟩ hz hsh_a hΔ_mem
    (hno_bad_of Δ_a hΔ_mem hΔ_not_null)
  have hstep_germ_eq : ∀ j : ℤ, L ≤ j → j < R_idx →
      let Δj := S.orbitPhi z_ref a j ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))
      let Δj1 := S.orbitPhi z_ref a (j + 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))
      ∃ ρ_j : ℝ, 0 < ρ_j ∧
        (∀ w ∈ cBall ρ_j,
          S.germFwd (goodOrb F k z_ref j) (Δj + w) - Δj1 = S.germFwd (goodOrb F k z j) w) ∧
        (∀ w ∈ cBall ρ_j,
          S.germInv (goodOrb F k z_ref j) (Δj1 + w) - Δj = S.germInv (goodOrb F k z j) w) := by
    intro j hLj hjR
    obtain ⟨hsh_j, m_j, hm_j⟩ := htrack j (Finset.mem_Icc.mpr ⟨hLj, hjR.le⟩)
    have hst := href_props.2 j hLj hjR ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) hΔ_mem
    have hspec := (S.germ_spec (S.orb_mem hz_ref j)).2.2.2.1 _ hst.1
    exact S.one_step_complex_germ_shift (S.orb_mem hz_ref j) (S.orb_mem hz j) hsh_j hm_j
      (hmargin_ref j hLj hjR _ hΔ_mem).1 (hmargin_ref j hLj hjR _ hΔ_mem).2
      (by dsimp only at hspec; rw [hst.2, hspec])
  have hR34 : 0 < (3 / 4 : ℝ) * R_rad := by positivity
  have hsub_ref : ∀ ζ ∈ cBall ((3 / 4 : ℝ) * R_rad),
      ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ ∈ cBall R_rad := by
    intro ζ hζ
    rw [mem_cBall_iff hRpos]
    have h1 : cNorm ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) < R_rad / 4 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ R_rad / 4)]
      unfold cNorm cNormSq
      apply Real.sqrt_lt_sqrt (by positivity)
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hΔ_sq
    have h2 : cNorm ζ < (3 / 4 : ℝ) * R_rad := (mem_cBall_iff hR34).mp hζ
    calc cNorm (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ)
        ≤ cNorm ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + cNorm ζ := cNorm_triangle _ _
      _ < R_rad / 4 + (3 / 4 : ℝ) * R_rad := add_lt_add h1 h2
      _ = R_rad := by ring
  have hsub_z : cBall ((3 / 4 : ℝ) * R_rad) ⊆ cBall R_rad :=
    cBall_mono hR34.le (by linarith)
  have hfwd_all : ∀ n : ℕ, a + (n : ℤ) ≤ R_idx →
      ∀ ζ ∈ cBall ((3 / 4 : ℝ) * R_rad),
        S.orbitPhi z_ref a (a + (n : ℤ)) (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) -
          S.orbitPhi z_ref a (a + (n : ℤ)) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
          S.orbitPhi z a (a + (n : ℤ)) ζ := by
    intro n
    induction n with
    | zero =>
      intro _ ζ _
      rw [Nat.cast_zero, add_zero, S.orbitPhi_start, S.orbitPhi_start, S.orbitPhi_start,
        add_sub_cancel_left]
    | succ n ih =>
      intro hnR
      let i := a + (n : ℤ)
      have hLi : L ≤ i := by dsimp only [i]; omega
      have hiR : i < R_idx := by dsimp only [i]; omega
      have hai : a ≤ i := by dsimp only [i]; omega
      have hi_mem : i ∈ Finset.Icc L R_idx := Finset.mem_Icc.mpr ⟨hLi, hiR.le⟩
      have hi1_mem : i + 1 ∈ Finset.Icc L R_idx := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨ρ_i, hρ_i_pos, hgf_eq, _⟩ := hstep_germ_eq i hLi hiR
      have hcont0 : ContinuousAt (S.orbitPhi z a i) (0, 0) :=
        ((hz_props.1 i hi_mem).2.1.differentiableAt
          ((isOpen_cBall R_rad).mem_nhds (zero_mem_cBall hRpos))).continuousAt
      have h0_eq : S.orbitPhi z a i (0, 0) = (0, 0) := (hz_props.1 i hi_mem).1
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont0 (ρ_i / 2) (half_pos hρ_i_pos)
      let ρ₀ : ℝ := min ((3 / 4 : ℝ) * R_rad) (δ₀ / 2)
      have hρ₀_pos : 0 < ρ₀ := lt_min hR34 (half_pos hδ₀_pos)
      have hsmall_eq : ∀ ζ ∈ cBall ρ₀,
          S.orbitPhi z_ref a (i + 1) (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) -
            S.orbitPhi z_ref a (i + 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
            S.orbitPhi z a (i + 1) ζ := by
        intro ζ hζ
        have hih := ih hiR.le ζ (cBall_mono hρ₀_pos.le (min_le_left _ _) hζ)
        have hsum_i : S.orbitPhi z_ref a i (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) =
            S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + S.orbitPhi z a i ζ := by
          rw [← hih, add_sub_cancel]
        have hdist : dist ζ (0, 0) < δ₀ := by
          rw [Prod.mk_zero_zero, dist_zero_right]
          exact lt_of_le_of_lt (norm_le_cNorm ζ)
            (lt_of_lt_of_le ((mem_cBall_iff hρ₀_pos).mp hζ)
              ((min_le_right _ _).trans (half_lt_self hδ₀_pos).le))
        have hΦ_norm : ‖S.orbitPhi z a i ζ‖ < ρ_i / 2 := by
          have hd := hδ₀ hdist; rwa [h0_eq, Prod.mk_zero_zero, dist_zero_right] at hd
        have hΦ_ρ : S.orbitPhi z a i ζ ∈ cBall ρ_i := by
          rw [mem_cBall_iff hρ_i_pos]
          have hsqrt2 : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
          calc cNorm (S.orbitPhi z a i ζ)
              ≤ Real.sqrt 2 * ‖S.orbitPhi z a i ζ‖ := cNorm_le_sqrt_two_mul_norm _
            _ < 2 * (ρ_i / 2) := lt_of_le_of_lt
                (mul_le_mul_of_nonneg_right hsqrt2 (norm_nonneg _))
                (mul_lt_mul_of_pos_left hΦ_norm zero_lt_two)
            _ = ρ_i := mul_div_cancel₀ _ two_ne_zero
        rw [S.orbitPhi_succ_of_ge z_ref hai (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ),
          hsum_i, S.orbitPhi_succ_of_ge z hai ζ]
        exact hgf_eq (S.orbitPhi z a i ζ) hΦ_ρ
      have hi_add : a + ((n + 1 : ℕ) : ℤ) = i + 1 := by dsimp only [i]; push_cast; ring
      rw [hi_add]
      have hd_lhs : DifferentiableOn ℂ
          (fun ζ => S.orbitPhi z_ref a (i + 1) (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) -
            S.orbitPhi z_ref a (i + 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)))
          (cBall ((3 / 4 : ℝ) * R_rad)) :=
        (((href_props.1 (i + 1) hi1_mem).2.1).comp
          (differentiable_id.const_add _).differentiableOn hsub_ref).sub
          (differentiableOn_const _)
      have hd_rhs : DifferentiableOn ℂ (S.orbitPhi z a (i + 1)) (cBall ((3 / 4 : ℝ) * R_rad)) :=
        ((hz_props.1 (i + 1) hi1_mem).2.1).mono hsub_z
      intro ζ hζ
      have hre_mem : ∀ u v : ℝ, u ^ 2 + v ^ 2 < ρ₀ ^ 2 → ((u : ℂ), (v : ℂ)) ∈ cBall ρ₀ :=
        fun _ _ huv => ofReal_prod_mem_cBall huv
      ext
      · exact eqOn_cBall_of_real hρ₀_pos (min_le_left _ _)
          (differentiable_fst.comp_differentiableOn hd_lhs)
          (differentiable_fst.comp_differentiableOn hd_rhs)
          (fun u v huv => congr_arg Prod.fst (hsmall_eq _ (hre_mem u v huv))) ζ hζ
      · exact eqOn_cBall_of_real hρ₀_pos (min_le_left _ _)
          (differentiable_snd.comp_differentiableOn hd_lhs)
          (differentiable_snd.comp_differentiableOn hd_rhs)
          (fun u v huv => congr_arg Prod.snd (hsmall_eq _ (hre_mem u v huv))) ζ hζ
  have hbwd_all : ∀ n : ℕ, L ≤ a - (n : ℤ) →
      ∀ ζ ∈ cBall ((3 / 4 : ℝ) * R_rad),
        S.orbitPhi z_ref a (a - (n : ℤ)) (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) -
          S.orbitPhi z_ref a (a - (n : ℤ)) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
          S.orbitPhi z a (a - (n : ℤ)) ζ := by
    intro n
    induction n with
    | zero =>
      intro _ ζ hζ
      simpa only [Nat.cast_zero, sub_zero, add_zero] using
        hfwd_all 0 (by simpa only [Nat.cast_zero, add_zero] using haR) ζ hζ
    | succ n ih =>
      intro hLn
      let i := a - (n : ℤ)
      have hLi1 : L ≤ i - 1 := by dsimp only [i]; push_cast at hLn; omega
      have hi1R : i - 1 < R_idx := by dsimp only [i]; omega
      have hia : i ≤ a := by dsimp only [i]; omega
      have hi_mem : i ∈ Finset.Icc L R_idx := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hi1_mem : i - 1 ∈ Finset.Icc L R_idx := Finset.mem_Icc.mpr ⟨hLi1, hi1R.le⟩
      obtain ⟨ρ_i, hρ_i_pos, _, hgi_eq⟩ := hstep_germ_eq (i - 1) hLi1 hi1R
      have hcont0 : ContinuousAt (S.orbitPhi z a i) (0, 0) :=
        ((hz_props.1 i hi_mem).2.1.differentiableAt
          ((isOpen_cBall R_rad).mem_nhds (zero_mem_cBall hRpos))).continuousAt
      have h0_eq : S.orbitPhi z a i (0, 0) = (0, 0) := (hz_props.1 i hi_mem).1
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont0 (ρ_i / 2) (half_pos hρ_i_pos)
      let ρ₀ : ℝ := min ((3 / 4 : ℝ) * R_rad) (δ₀ / 2)
      have hρ₀_pos : 0 < ρ₀ := lt_min hR34 (half_pos hδ₀_pos)
      have hsmall_eq : ∀ ζ ∈ cBall ρ₀,
          S.orbitPhi z_ref a (i - 1) (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) -
            S.orbitPhi z_ref a (i - 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
            S.orbitPhi z a (i - 1) ζ := by
        intro ζ hζ
        have hih := ih (by omega) ζ (cBall_mono hρ₀_pos.le (min_le_left _ _) hζ)
        have hsum_i : S.orbitPhi z_ref a i (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) =
            S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + S.orbitPhi z a i ζ := by
          rw [← hih, add_sub_cancel]
        have hdist : dist ζ (0, 0) < δ₀ := by
          rw [Prod.mk_zero_zero, dist_zero_right]
          exact lt_of_le_of_lt (norm_le_cNorm ζ)
            (lt_of_lt_of_le ((mem_cBall_iff hρ₀_pos).mp hζ)
              ((min_le_right _ _).trans (half_lt_self hδ₀_pos).le))
        have hΦ_norm : ‖S.orbitPhi z a i ζ‖ < ρ_i / 2 := by
          have hd := hδ₀ hdist; rwa [h0_eq, Prod.mk_zero_zero, dist_zero_right] at hd
        have hΦ_ρ : S.orbitPhi z a i ζ ∈ cBall ρ_i := by
          rw [mem_cBall_iff hρ_i_pos]
          have hsqrt2 : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
          calc cNorm (S.orbitPhi z a i ζ)
              ≤ Real.sqrt 2 * ‖S.orbitPhi z a i ζ‖ := cNorm_le_sqrt_two_mul_norm _
            _ < 2 * (ρ_i / 2) := lt_of_le_of_lt
                (mul_le_mul_of_nonneg_right hsqrt2 (norm_nonneg _))
                (mul_lt_mul_of_pos_left hΦ_norm zero_lt_two)
            _ = ρ_i := mul_div_cancel₀ _ two_ne_zero
        rw [S.orbitPhi_pred_of_le z_ref hia (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ),
          hsum_i, S.orbitPhi_pred_of_le z hia ζ]
        have hgi := hgi_eq (S.orbitPhi z a i ζ) hΦ_ρ
        simpa only [sub_add_cancel] using hgi
      have hi_sub : a - ((n + 1 : ℕ) : ℤ) = i - 1 := by dsimp only [i]; push_cast; ring
      rw [hi_sub]
      have hd_lhs : DifferentiableOn ℂ
          (fun ζ => S.orbitPhi z_ref a (i - 1) (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) -
            S.orbitPhi z_ref a (i - 1) ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)))
          (cBall ((3 / 4 : ℝ) * R_rad)) :=
        (((href_props.1 (i - 1) hi1_mem).2.1).comp
          (differentiable_id.const_add _).differentiableOn hsub_ref).sub
          (differentiableOn_const _)
      have hd_rhs : DifferentiableOn ℂ (S.orbitPhi z a (i - 1)) (cBall ((3 / 4 : ℝ) * R_rad)) :=
        ((hz_props.1 (i - 1) hi1_mem).2.1).mono hsub_z
      intro ζ hζ
      have hre_mem : ∀ u v : ℝ, u ^ 2 + v ^ 2 < ρ₀ ^ 2 → ((u : ℂ), (v : ℂ)) ∈ cBall ρ₀ :=
        fun _ _ huv => ofReal_prod_mem_cBall huv
      ext
      · exact eqOn_cBall_of_real hρ₀_pos (min_le_left _ _)
          (differentiable_fst.comp_differentiableOn hd_lhs)
          (differentiable_fst.comp_differentiableOn hd_rhs)
          (fun u v huv => congr_arg Prod.fst (hsmall_eq _ (hre_mem u v huv))) ζ hζ
      · exact eqOn_cBall_of_real hρ₀_pos (min_le_left _ _)
          (differentiable_snd.comp_differentiableOn hd_lhs)
          (differentiable_snd.comp_differentiableOn hd_rhs)
          (fun u v huv => congr_arg Prod.snd (hsmall_eq _ (hre_mem u v huv))) ζ hζ
  have hPhi_eq : ∀ i ∈ Finset.Icc L R_idx, ∀ ζ ∈ cBall ((3 / 4 : ℝ) * R_rad),
      S.orbitPhi z_ref a i (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) -
        S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) =
        S.orbitPhi z a i ζ := by
    intro i hi ζ hζ
    rw [Finset.mem_Icc] at hi
    by_cases hai : a ≤ i
    · have heq : a + ((i - a).toNat : ℤ) = i := by omega
      have h := hfwd_all (i - a).toNat (by omega) ζ hζ
      rwa [heq] at h
    · have heq : a - ((a - i).toNat : ℤ) = i := by omega
      have h := hbwd_all (a - i).toNat (by omega) ζ hζ
      rwa [heq] at h
  intro i hi ζ hζ p q
  have hζ_34 : ζ ∈ cBall ((3 / 4 : ℝ) * R_rad) :=
    cBall_mono (half_pos hRpos).le (by linarith) hζ
  have hev : S.orbitPhi z a i =ᶠ[𝓝 ζ]
      fun w => S.orbitPhi z_ref a i (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + w) -
        S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) :=
    Filter.eventually_of_mem ((isOpen_cBall ((3 / 4 : ℝ) * R_rad)).mem_nhds hζ_34)
      (fun w hw => (hPhi_eq i hi w hw).symm)
  have hΔζ_mem : ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ ∈ cBall R_rad :=
    hsub_ref ζ hζ_34
  have hd_ref : HasFDerivAt (S.orbitPhi z_ref a i)
      (fderiv ℂ (S.orbitPhi z_ref a i) (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ))
      (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ) :=
    ((href_props.1 i hi).2.1.differentiableAt ((isOpen_cBall R_rad).mem_nhds hΔζ_mem)).hasFDerivAt
  have hd_shift : HasFDerivAt (fun w => ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + w)
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) ζ := by
    simpa using (hasFDerivAt_id ζ).const_add ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))
  have hd_comp : HasFDerivAt
      (fun w => S.orbitPhi z_ref a i (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + w) -
        S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)))
      (fderiv ℂ (S.orbitPhi z_ref a i) (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + ζ)) ζ := by
    simpa using (hd_ref.comp ζ hd_shift).sub_const
      (S.orbitPhi z_ref a i ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)))
  unfold SectionStageData.orbitDPhi
  rw [hev.fderiv_eq, hd_comp.fderiv]

end StageGerms

end SmallParameterStandardMap.Excursions
