module

public import SmallParameterStandardMap.Rigidity.R23.ShearSeries

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 5. Countable Borel Lipschitz jet charts on `[-R, R]` (`R23` Part 2) -/

/-- Borel measurable pointwise limit functional `(limsup (u k x : EReal)).toReal` for real sequences. -/
noncomputable def borelLimSeq {α : Type*} (u : ℕ → α → ℝ) (x : α) : ℝ :=
  (Filter.limsup (fun k : ℕ => (u k x : EReal)) atTop).toReal

lemma measurable_borelLimSeq {α : Type*} [MeasurableSpace α] {u : ℕ → α → ℝ}
    (hu : ∀ k : ℕ, Measurable (u k)) :
    Measurable (borelLimSeq u) := by
  unfold borelLimSeq
  have h1 : Measurable (fun x : α => Filter.limsup (fun k : ℕ => (u k x : EReal)) atTop) :=
    Measurable.limsup fun k => (hu k).coe_real_ereal
  exact h1.ereal_toReal

lemma borelLimSeq_eq_of_tendsto {α : Type*} {u : ℕ → α → ℝ} {x : α} {L : ℝ}
    (h : Tendsto (fun k : ℕ => u k x) atTop (𝓝 L)) :
    borelLimSeq u x = L := by
  unfold borelLimSeq
  have hE : Tendsto (fun k : ℕ => (u k x : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp h
  rw [hE.limsup_eq, EReal.toReal_coe]

attribute [irreducible] borelLimSeq

/-- Borel measurable pointwise limit functional on `ℝ × ℝ`. -/
noncomputable def borelLimPair {α : Type*} (u : ℕ → α → ℝ × ℝ) (x : α) : ℝ × ℝ :=
  (borelLimSeq (fun k y => (u k y).1) x, borelLimSeq (fun k y => (u k y).2) x)

lemma measurable_borelLimPair {α : Type*} [MeasurableSpace α] {u : ℕ → α → ℝ × ℝ}
    (hu : ∀ k : ℕ, Measurable (u k)) :
    Measurable (borelLimPair u) :=
  (measurable_borelLimSeq fun k => measurable_fst.comp (hu k)).prodMk
    (measurable_borelLimSeq fun k => measurable_snd.comp (hu k))

lemma borelLimPair_eq_of_tendsto {α : Type*} {u : ℕ → α → ℝ × ℝ} {x : α} {L : ℝ × ℝ}
    (h : Tendsto (fun k : ℕ => u k x) atTop (𝓝 L)) :
    borelLimPair u x = L := by
  rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at h
  exact Prod.ext (borelLimSeq_eq_of_tendsto h.1) (borelLimSeq_eq_of_tendsto h.2)

/-- Compact dyadic scale subinterval `[2^{-(a+1)}, 2^{a+1}] ⊆ (0, ∞)`. -/
noncomputable def scaleLo (a : ℕ) : ℝ := ((2 : ℝ) ^ (a + 1))⁻¹
noncomputable def scaleHi (a : ℕ) : ℝ := (2 : ℝ) ^ (a + 1)

lemma scaleLo_pos (a : ℕ) : 0 < scaleLo a := by unfold scaleLo; positivity
lemma scaleHi_pos (a : ℕ) : 0 < scaleHi a := by unfold scaleHi; positivity
lemma one_le_scaleHi (a : ℕ) : 1 ≤ scaleHi a := by
  unfold scaleHi
  have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (a + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_pos a)
  linarith

lemma exists_mem_scaleIcc {A : ℝ} (hA : 0 < A) :
    ∃ a : ℕ, A ∈ Icc (scaleLo a) (scaleHi a) := by
  set a := max ⌈A⌉₊ ⌈A⁻¹⌉₊
  refine ⟨a, ?_, ?_⟩
  · have hpow : ((a : ℝ) + 1) ≤ (2 : ℝ) ^ (a + 1) := by
      have hnat : a + 1 ≤ 2 ^ (a + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast hnat
    have ha_inv : A⁻¹ ≤ (a : ℝ) + 1 := by
      have : A⁻¹ ≤ (⌈A⁻¹⌉₊ : ℝ) := Nat.le_ceil A⁻¹
      have hle : (⌈A⁻¹⌉₊ : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hinv_le : A⁻¹ ≤ (2 : ℝ) ^ (a + 1) := ha_inv.trans hpow
    unfold scaleLo
    rw [inv_le_comm₀ (by positivity) hA]
    exact hinv_le
  · have hpow : ((a : ℝ) + 1) ≤ (2 : ℝ) ^ (a + 1) := by
      have hnat : a + 1 ≤ 2 ^ (a + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast hnat
    have ha_A : A ≤ (a : ℝ) + 1 := by
      have : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
      have hle : (⌈A⌉₊ : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      linarith
    unfold scaleHi
    exact ha_A.trans hpow

/-- Uniform norm, lower-bound, and Lipschitz constants for an analytic invertible `2 × 2` frame
family `B_fam` on `[scaleLo a, scaleHi a]`. -/
lemma exists_B_fam_scale_bounds {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A i j) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (a : ℕ) :
    ∃ K_B : ℝ, 1 ≤ K_B ∧
      (∀ A ∈ Icc (scaleLo a) (scaleHi a),
        K_B⁻¹ ≤ |(B_fam A).det| ∧ |(B_fam A).det| ≤ K_B ∧
        (∀ w : ℂ × ℂ, ‖matAppC (B_fam A) w‖ ≤ K_B * ‖w‖) ∧
        (∀ w : ℂ × ℂ, ‖matAppC (B_fam A)⁻¹ w‖ ≤ K_B * ‖w‖) ∧
        (∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp (B_fam A) y))) ∧
      (∀ A ∈ Icc (scaleLo a) (scaleHi a), ∀ A' ∈ Icc (scaleLo a) (scaleHi a),
        |(B_fam A').det - (B_fam A).det| ≤ K_B * |A' - A| ∧
        |((B_fam A').det)⁻¹ - ((B_fam A).det)⁻¹| ≤ K_B * |A' - A| ∧
        (∀ w : ℂ × ℂ, ‖matAppC (B_fam A') w - matAppC (B_fam A) w‖ ≤ K_B * |A' - A| * ‖w‖) ∧
        (∀ w : ℂ × ℂ, ‖matAppC (B_fam A')⁻¹ w - matAppC (B_fam A)⁻¹ w‖ ≤ K_B * |A' - A| * ‖w‖)) := by
  set I_a := Icc (scaleLo a) (scaleHi a)
  have hI_sub : I_a ⊆ Ioi (0 : ℝ) := fun A hA => lt_of_lt_of_le (scaleLo_pos a) hA.1
  have hI_comp : IsCompact I_a := isCompact_Icc
  have hI_conv : Convex ℝ I_a := convex_Icc _ _
  have hI_ne : I_a.Nonempty := ⟨scaleLo a, left_mem_Icc.mpr (le_trans (by
    have : scaleLo a ≤ 1 := inv_le_one_of_one_le₀ (one_le_scaleHi a)
    exact this) (one_le_scaleHi a))⟩
  -- Analyticity on `Ioi 0` of `B_fam`, `det`, `det⁻¹`, and `matInv2 (B_fam A)`
  have hdet_ana : AnalyticOnNhd ℝ (fun A => (B_fam A).det) (Ioi 0) := by
    have hEq : (fun A => (B_fam A).det) =
        fun A => B_fam A 0 0 * B_fam A 1 1 - B_fam A 0 1 * B_fam A 1 0 := by
      funext A; simp [Matrix.det_fin_two]
    rw [hEq]
    exact ((hB_ana 0 0).mul (hB_ana 1 1)).sub ((hB_ana 0 1).mul (hB_ana 1 0))
  have hdet_inv_ana : AnalyticOnNhd ℝ (fun A => ((B_fam A).det)⁻¹) (Ioi 0) :=
    fun A hA => (hdet_ana A hA).inv (hB_det A hA)
  have hinv_ana : ∀ i j : Fin 2,
      AnalyticOnNhd ℝ (fun A => matInv2 (B_fam A) i j) (Ioi 0) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hdet_inv_ana.mul (hB_ana 1 1)
    · exact hdet_inv_ana.mul (hB_ana 0 1).neg
    · exact hdet_inv_ana.mul (hB_ana 1 0).neg
    · exact hdet_inv_ana.mul (hB_ana 0 0)
  -- Helper: any function `f` analytic on `Ioi 0` is bounded and Lipschitz on `I_a`
  have h_ana_lip : ∀ {f : ℝ → ℝ}, AnalyticOnNhd ℝ f (Ioi 0) →
      ∃ C : ℝ, 1 ≤ C ∧ (∀ A ∈ I_a, |f A| ≤ C) ∧
        (∀ A ∈ I_a, ∀ A' ∈ I_a, |f A' - f A| ≤ C * |A' - A|) := by
    intro f hf
    have hcd : ContDiffOn ℝ 2 f (Ioi 0) := hf.contDiffOn isOpen_Ioi.uniqueDiffOn
    have hcont_f : ContinuousOn f I_a := hcd.continuousOn.mono hI_sub
    have hdiff_f : DifferentiableOn ℝ f (Ioi 0) :=
      hcd.differentiableOn (by norm_num)
    have hcont_df : ContinuousOn (deriv f) I_a := by
      have h1 : ContDiffOn ℝ 1 (derivWithin f (Ioi 0)) (Ioi 0) :=
        hcd.derivWithin isOpen_Ioi.uniqueDiffOn (le_refl _)
      have heq : EqOn (derivWithin f (Ioi 0)) (deriv f) (Ioi 0) :=
        fun x hx => derivWithin_of_isOpen isOpen_Ioi hx
      exact (h1.continuousOn.congr heq.symm).mono hI_sub
    obtain ⟨C₀, hC₀⟩ := hI_comp.exists_bound_of_continuousOn hcont_f
    obtain ⟨C₁, hC₁⟩ := hI_comp.exists_bound_of_continuousOn hcont_df
    set C := max 1 (max C₀ C₁)
    have hC1 : 1 ≤ C := le_max_left _ _
    refine ⟨C, hC1, fun A hA => ?_, fun A hA A' hA' => ?_⟩
    · have := hC₀ A hA; rw [Real.norm_eq_abs] at this
      exact this.trans (le_trans (le_max_left C₀ C₁) (le_max_right 1 _))
    · have hmv := hI_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := deriv f)
        (fun x hx => ((hdiff_f x (hI_sub hx)).differentiableAt
          (isOpen_Ioi.mem_nhds (hI_sub hx))).hasDerivAt.hasDerivWithinAt)
        (fun x hx => (hC₁ x hx).trans (le_trans (le_max_right C₀ C₁) (le_max_right 1 _)))
        hA hA'
      simpa [Real.norm_eq_abs] using hmv
  obtain ⟨Cd, hCd1, hCd_bd, hCd_lip⟩ := h_ana_lip hdet_ana
  obtain ⟨Cdi, hCdi1, hCdi_bd, hCdi_lip⟩ := h_ana_lip hdet_inv_ana
  obtain ⟨Cb00, _, hCb00_bd, hCb00_lip⟩ := h_ana_lip (hB_ana 0 0)
  obtain ⟨Cb01, _, hCb01_bd, hCb01_lip⟩ := h_ana_lip (hB_ana 0 1)
  obtain ⟨Cb10, _, hCb10_bd, hCb10_lip⟩ := h_ana_lip (hB_ana 1 0)
  obtain ⟨Cb11, _, hCb11_bd, hCb11_lip⟩ := h_ana_lip (hB_ana 1 1)
  obtain ⟨Ci00, _, hCi00_bd, hCi00_lip⟩ := h_ana_lip (hinv_ana 0 0)
  obtain ⟨Ci01, _, hCi01_bd, hCi01_lip⟩ := h_ana_lip (hinv_ana 0 1)
  obtain ⟨Ci10, _, hCi10_bd, hCi10_lip⟩ := h_ana_lip (hinv_ana 1 0)
  obtain ⟨Ci11, _, hCi11_bd, hCi11_lip⟩ := h_ana_lip (hinv_ana 1 1)
  set K_B := 2 * (Cd + Cdi + Cb00 + Cb01 + Cb10 + Cb11 + Ci00 + Ci01 + Ci10 + Ci11)
  have hnn : ∀ {f : ℝ → ℝ} {C : ℝ}, (∀ x ∈ I_a, |f x| ≤ C) → 0 ≤ C := by
    intro f C h; obtain ⟨x₀, hx₀⟩ := hI_ne; exact le_trans (abs_nonneg _) (h x₀ hx₀)
  have h0_b00 := hnn hCb00_bd; have h0_b01 := hnn hCb01_bd
  have h0_b10 := hnn hCb10_bd; have h0_b11 := hnn hCb11_bd
  have h0_i00 := hnn hCi00_bd; have h0_i01 := hnn hCi01_bd
  have h0_i10 := hnn hCi10_bd; have h0_i11 := hnn hCi11_bd
  have hKB1 : 1 ≤ K_B := by dsimp [K_B]; linarith
  have hKB_pos : 0 < K_B := lt_of_lt_of_le zero_lt_one hKB1
  have hinv_eq : ∀ A ∈ I_a, (B_fam A)⁻¹ = matInv2 (B_fam A) :=
    fun A hA => inv_eq_matInv2 (hB_det A (hI_sub hA))
  -- Matrix action helper: if `|M i j| ≤ S`, then `‖matAppC M w‖ ≤ 2 S * ‖w‖`
  have hmat_bd : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (S : ℝ), 0 ≤ S →
      |M 0 0| ≤ S → |M 0 1| ≤ S → |M 1 0| ≤ S → |M 1 1| ≤ S →
      ∀ w : ℂ × ℂ, ‖matAppC M w‖ ≤ (2 * S) * ‖w‖ := by
    intro M S hS h00 h01 h10 h11 w
    have hw1 : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
    have hw2 : ‖w.2‖ ≤ ‖w‖ := le_max_right _ _
    rw [Prod.norm_def]
    apply max_le
    · calc ‖(M 0 0 : ℂ) * w.1 + (M 0 1 : ℂ) * w.2‖
          ≤ ‖(M 0 0 : ℂ) * w.1‖ + ‖(M 0 1 : ℂ) * w.2‖ := norm_add_le _ _
        _ = |M 0 0| * ‖w.1‖ + |M 0 1| * ‖w.2‖ := by simp [Complex.norm_real]
        _ ≤ S * ‖w‖ + S * ‖w‖ := add_le_add (mul_le_mul h00 hw1 (norm_nonneg _) hS)
            (mul_le_mul h01 hw2 (norm_nonneg _) hS)
        _ = (2 * S) * ‖w‖ := by ring
    · calc ‖(M 1 0 : ℂ) * w.1 + (M 1 1 : ℂ) * w.2‖
          ≤ ‖(M 1 0 : ℂ) * w.1‖ + ‖(M 1 1 : ℂ) * w.2‖ := norm_add_le _ _
        _ = |M 1 0| * ‖w.1‖ + |M 1 1| * ‖w.2‖ := by simp [Complex.norm_real]
        _ ≤ S * ‖w‖ + S * ‖w‖ := add_le_add (mul_le_mul h10 hw1 (norm_nonneg _) hS)
            (mul_le_mul h11 hw2 (norm_nonneg _) hS)
        _ = (2 * S) * ‖w‖ := by ring
  refine ⟨K_B, hKB1, fun A hA => ?_, fun A hA A' hA' => ?_⟩
  · have hdet_ne : (B_fam A).det ≠ 0 := hB_det A (hI_sub hA)
    have hdet_lo : K_B⁻¹ ≤ |(B_fam A).det| := by
      have h1 : |((B_fam A).det)⁻¹| ≤ K_B := (hCdi_bd A hA).trans (by dsimp [K_B]; linarith)
      rw [abs_inv] at h1
      rw [inv_le_comm₀ hKB_pos (abs_pos.mpr hdet_ne)]
      exact h1
    have hdet_hi : |(B_fam A).det| ≤ K_B := (hCd_bd A hA).trans (by dsimp [K_B]; linarith)
    have hB_w : ∀ w : ℂ × ℂ, ‖matAppC (B_fam A) w‖ ≤ K_B * ‖w‖ := fun w => by
      set S := K_B / 2
      refine (hmat_bd (B_fam A) S (by positivity)
        ((hCb00_bd A hA).trans (by dsimp [S, K_B]; linarith))
        ((hCb01_bd A hA).trans (by dsimp [S, K_B]; linarith))
        ((hCb10_bd A hA).trans (by dsimp [S, K_B]; linarith))
        ((hCb11_bd A hA).trans (by dsimp [S, K_B]; linarith)) w).trans (le_of_eq (by dsimp [S]; ring))
    have hBi_w : ∀ w : ℂ × ℂ, ‖matAppC (B_fam A)⁻¹ w‖ ≤ K_B * ‖w‖ := fun w => by
      rw [hinv_eq A hA]
      set S := K_B / 2
      refine (hmat_bd (matInv2 (B_fam A)) S (by positivity)
        ((hCi00_bd A hA).trans (by dsimp [S, K_B]; linarith))
        ((hCi01_bd A hA).trans (by dsimp [S, K_B]; linarith))
        ((hCi10_bd A hA).trans (by dsimp [S, K_B]; linarith))
        ((hCi11_bd A hA).trans (by dsimp [S, K_B]; linarith)) w).trans (le_of_eq (by dsimp [S]; ring))
    refine ⟨hdet_lo, hdet_hi, hB_w, hBi_w, fun y => ?_⟩
    have hy : y = matApp (B_fam A)⁻¹ (matApp (B_fam A) y) := (matApp_inv_matApp hdet_ne y).symm
    have h1 : norm2 y ≤ 2 * ‖toC2 (matApp (B_fam A)⁻¹ (matApp (B_fam A) y))‖ := by
      conv_lhs => rw [hy]
      exact eucNorm2_le_two_mul_norm_toC2 _
    have h2 : ‖toC2 (matApp (B_fam A)⁻¹ (matApp (B_fam A) y))‖ ≤ K_B * norm2 (matApp (B_fam A) y) := by
      rw [toC2_matApp]
      exact (hBi_w _).trans (mul_le_mul_of_nonneg_left (norm_toC2_le_eucNorm2 _) hKB_pos.le)
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  · refine ⟨(hCd_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _)),
      (hCdi_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _)),
      fun w => ?_, fun w => ?_⟩
    · have hsub : matAppC (B_fam A') w - matAppC (B_fam A) w = matAppC (B_fam A' - B_fam A) w := by
        ext <;> simp [matAppC] <;> ring
      rw [hsub]
      set S := (K_B / 2) * |A' - A|
      refine (hmat_bd (B_fam A' - B_fam A) S (by dsimp [S]; positivity)
        (by simpa using (hCb00_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _)))
        (by simpa using (hCb01_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _)))
        (by simpa using (hCb10_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _)))
        (by simpa using (hCb11_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _))) w).trans
        (le_of_eq (by dsimp [S]; ring))
    · rw [hinv_eq A' hA', hinv_eq A hA]
      have hsub : matAppC (matInv2 (B_fam A')) w - matAppC (matInv2 (B_fam A)) w =
          matAppC (matInv2 (B_fam A') - matInv2 (B_fam A)) w := by
        ext <;> simp [matAppC] <;> ring
      rw [hsub]
      set S := (K_B / 2) * |A' - A|
      refine (hmat_bd (matInv2 (B_fam A') - matInv2 (B_fam A)) S (by dsimp [S]; positivity)
        (by simpa using (hCi00_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _)))
        (by simpa using (hCi01_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _)))
        (by simpa using (hCi10_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _)))
        (by simpa using (hCi11_lip A hA A' hA').trans (mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith) (abs_nonneg _))) w).trans
        (le_of_eq (by dsimp [S]; ring))

/-- Degree-2 Taylor remainder bound on `ball 0 (R / 2)` for `F : ℂ → ℂ` with `F 0 = 0`,
`deriv F 0 = 0`, and `‖F ζ‖ ≤ M` on `ball 0 R`:
`‖iteratedDeriv 2 F 0 / 2‖ ≤ 50 * M / R ^ 2` and
`‖F w - (iteratedDeriv 2 F 0 / 2) * w ^ 2‖ ≤ (500 * M) * (‖w‖ / R) ^ 3`. -/
lemma norm_sub_tay2C_scalar_le {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) R))
    (hF0 : F 0 = 0) (hdF0 : deriv F 0 = 0)
    (hbd : ∀ ζ ∈ ball (0 : ℂ) R, ‖F ζ‖ ≤ M) :
    ‖iteratedDeriv 2 F 0 / 2‖ ≤ 50 * M / R ^ 2 ∧
    ∀ w ∈ ball (0 : ℂ) (R / 2),
      ‖F w - (iteratedDeriv 2 F 0 / 2) * w ^ 2‖ ≤ (500 * M) * (‖w‖ / R) ^ 3 := by
  have h2_0 : ‖iteratedDeriv 2 F 0 / 2‖ ≤ 50 * M / R ^ 2 := by
    have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) (R - ((2 : ℕ) : ℝ) * (R / 10)) := by
      rw [mem_ball, dist_self]; push_cast; linarith
    have h2 := (norm_iteratedDeriv_le_of_ball hR hM hF hbd 2).2 (by norm_num) 0 h0_in
    rw [norm_div, Complex.norm_ofNat]
    calc ‖iteratedDeriv 2 F 0‖ / 2 ≤ ((10 / R) ^ 2 * M) / 2 :=
          div_le_div_of_nonneg_right h2 (by norm_num)
      _ = 50 * M / R ^ 2 := by rw [div_pow]; ring
  refine ⟨h2_0, fun w hw => ?_⟩
  have hw_lt : ‖w‖ < R / 2 := by simpa using hw
  let Φ : ℝ → ℂ := fun s =>
    F ((s : ℂ) * w) +
    ((1 - s : ℝ) : ℂ) * w * iteratedDeriv 1 F ((s : ℂ) * w) +
    (((1 - s : ℝ) : ℂ) ^ 2 / 2) * w ^ 2 * iteratedDeriv 2 F ((s : ℂ) * w)
  have hΦ1 : Φ 1 = F w := by simp [Φ]
  have hΦ0 : Φ 0 = (iteratedDeriv 2 F 0 / 2) * w ^ 2 := by
    simp [Φ, iteratedDeriv_one, hF0, hdF0]
    ring
  have hsw_ball : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * w ∈ ball (0 : ℂ) (R / 2) := by
    intro s hs
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    calc s * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
      _ < R / 2 := by simpa using hw_lt
  have hder_k : ∀ (k : ℕ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun u : ℝ => iteratedDeriv k F ((u : ℂ) * w))
        (w * iteratedDeriv (k + 1) F ((s : ℂ) * w)) s := by
    intro k s hs
    have hFk := (norm_iteratedDeriv_le_of_ball hR hM hF hbd k).1
    have hsb : (s : ℂ) * w ∈ ball (0 : ℂ) R :=
      (ball_subset_ball (by linarith)) (hsw_ball s hs)
    have hdC : HasDerivAt (iteratedDeriv k F)
        (deriv (iteratedDeriv k F) ((s : ℂ) * w)) ((s : ℂ) * w) :=
      (hFk.differentiableAt (isOpen_ball.mem_nhds hsb)).hasDerivAt
    rw [← iteratedDeriv_succ] at hdC
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
    rw [Asymptotics.isLittleO_iff] at hdC ⊢
    intro ε hε
    by_cases hw0 : w = 0
    · refine Eventually.of_forall fun h => ?_
      simp [hw0]
      exact mul_nonneg hε.le (abs_nonneg h)
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hlim : Tendsto (fun h : ℝ => (h : ℂ) * w) (𝓝 0) (𝓝 0) := by
        simpa using (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)).mul_const w
      filter_upwards [hlim.eventually (hdC (div_pos hε hw_pos))] with h hh
      have hpt : ((s + h : ℝ) : ℂ) * w = (s : ℂ) * w + (h : ℂ) * w := by push_cast; ring
      have hsm : h • (w * iteratedDeriv (k + 1) F ((s : ℂ) * w)) =
          ((h : ℂ) * w) • iteratedDeriv (k + 1) F ((s : ℂ) * w) := by
        rw [← Complex.coe_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [hpt, hsm]
      refine hh.trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      field_simp [hw_pos.ne']
  have h1ms : ∀ (m : ℕ) (s : ℝ),
      HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ) ^ (m + 1))
        (-((m + 1 : ℕ) : ℂ) * ((1 - s : ℝ) : ℂ) ^ m) s := by
    intro m s
    have hbase : HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ)) (-1 : ℂ) s := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      refine Eventually.of_forall fun h => ?_
      have h0 : ((1 - (s + h) : ℝ) : ℂ) - ((1 - s : ℝ) : ℂ) - h • (-1 : ℂ) = 0 := by
        rw [← Complex.coe_smul]; push_cast; ring
      rw [h0, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg h)
    have hpow : HasDerivAt (fun z : ℂ => z ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * ((1 - s : ℝ) : ℂ) ^ m) ((1 - s : ℝ) : ℂ) := by
      simpa using hasDerivAt_pow (m + 1) ((1 - s : ℝ) : ℂ)
    have hc := hpow.scomp s hbase
    have hfun : (fun u : ℝ => ((1 - u : ℝ) : ℂ) ^ (m + 1)) =
        (fun z : ℂ => z ^ (m + 1)) ∘ fun u : ℝ => ((1 - u : ℝ) : ℂ) := rfl
    rw [hfun]
    convert hc using 1
    rw [smul_eq_mul]
    ring
  have hΦ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt Φ ((((1 - s : ℝ) : ℂ) ^ 2 / 2) * w ^ 3 *
        iteratedDeriv 3 F ((s : ℂ) * w)) s := by
    intro s hs
    have hd0 := hder_k 0 s hs
    simp only [iteratedDeriv_zero] at hd0
    have hd1 := ((h1ms 0 s).mul_const w).mul (hder_k 1 s hs)
    have hd2 := (((h1ms 1 s).div_const (2 : ℂ)).mul_const (w ^ 2)).mul (hder_k 2 s hs)
    have hsum := (hd0.add hd1).add hd2
    have hF_eq : Φ = fun u : ℝ =>
        F ((u : ℂ) * w) +
        (((1 - u : ℝ) : ℂ) ^ 1 * w) * iteratedDeriv 1 F ((u : ℂ) * w) +
        ((((1 - u : ℝ) : ℂ) ^ 2 / 2) * w ^ 2) * iteratedDeriv 2 F ((u : ℂ) * w) := by
      funext u; dsimp [Φ]; ring
    rw [hF_eq]
    convert hsum using 1
    push_cast
    ring
  have hΦ_bd : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(((1 - s : ℝ) : ℂ) ^ 2 / 2) * w ^ 3 * iteratedDeriv 3 F ((s : ℂ) * w)‖ ≤
        (500 * M) * (‖w‖ / R) ^ 3 := by
    intro s hs
    have h3_bd : ‖iteratedDeriv 3 F ((s : ℂ) * w)‖ ≤ (10 / R) ^ 3 * M := by
      have h3 := (norm_iteratedDeriv_le_of_ball hR hM hF hbd 3).2 (by norm_num) ((s : ℂ) * w)
      have hsub3 : ball (0 : ℂ) (R / 2) ⊆ ball (0 : ℂ) (R - ((3 : ℕ) : ℝ) * (R / 10)) :=
        ball_subset_ball (by push_cast; linarith)
      exact h3 (hsub3 (hsw_ball s hs))
    have h1s_le : ‖((1 - s : ℝ) : ℂ) ^ 2 / 2‖ ≤ (1 / 2 : ℝ) := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]), Complex.norm_ofNat]
      have h1 : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
      linarith
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖((1 - s : ℝ) : ℂ) ^ 2 / 2‖ * ‖w‖ ^ 3 * ‖iteratedDeriv 3 F ((s : ℂ) * w)‖
        ≤ (1 / 2 : ℝ) * ‖w‖ ^ 3 * ((10 / R) ^ 3 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1s_le (pow_nonneg (norm_nonneg w) 3))
            h3_bd (norm_nonneg _) (by positivity)
      _ = (500 * M) * (‖w‖ / R) ^ 3 := by rw [div_pow, div_pow]; ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hΦ_deriv s hs).hasDerivWithinAt) hΦ_bd (convex_Icc 0 1)
    (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
  rw [hΦ1, hΦ0] at hmv
  simpa using hmv

/-- Cubic sine remainder `sin(q + u) - sin q - cos q * u + (1/2) sin q * u²`. -/
noncomputable def sinRem3 (q : ℝ) (u : ℂ) : ℂ :=
  sinRem q u + ((1 / 2 : ℂ) * Complex.sin (q : ℂ)) * u ^ 2

lemma sinRem3_eq_trig_factor (q : ℝ) (u : ℂ) :
    sinRem3 q u =
      (Real.sin q : ℂ) * (Complex.cos u - 1 + (1 / 2 : ℂ) * u ^ 2) +
      (Real.cos q : ℂ) * (Complex.sin u - u) := by
  unfold sinRem3 sinRem
  rw [Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  ring

lemma norm_sinRem3_sub_u_le (q : ℝ) {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖sinRem3 q u - sinRem3 q v‖ ≤ Real.exp 1 * (max ‖u‖ ‖v‖) ^ 2 * ‖u - v‖ := by
  set r := max ‖u‖ ‖v‖
  have hr_le1 : r ≤ 1 := max_le hu hv
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg u) (le_max_left _ _)
  -- Step 1: `‖-sin(q + ζ) + sin q‖ ≤ exp 1 * ‖ζ‖` on `‖ζ‖ ≤ 1`
  have h_sin1 : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      ‖-Complex.sin ((q : ℂ) + ζ) + Complex.sin (q : ℂ)‖ ≤ Real.exp 1 * ‖ζ‖ := by
    intro ζ hζ
    let g1 : ℂ → ℂ := fun z => -Complex.sin ((q : ℂ) + z)
    have hdg1 : ∀ z ∈ closedBall (0 : ℂ) 1,
        HasDerivWithinAt g1 (-Complex.cos ((q : ℂ) + z)) (closedBall (0 : ℂ) 1) z := by
      intro z _
      have h1 : HasDerivAt (fun z : ℂ => (q : ℂ) + z) 1 z := (hasDerivAt_id z).const_add (q : ℂ)
      have h2 : HasDerivAt (Complex.sin ∘ fun z : ℂ => (q : ℂ) + z)
          (Complex.cos ((q : ℂ) + z) * 1) z := (Complex.hasDerivAt_sin ((q : ℂ) + z)).comp z h1
      rw [mul_one] at h2
      exact h2.neg.hasDerivWithinAt
    have hbg1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖-Complex.cos ((q : ℂ) + z)‖ ≤ Real.exp 1 := by
      intro z hz
      rw [norm_neg]
      apply norm_complex_cos_le_exp_one
      have hzim : ((q : ℂ) + z).im = z.im := by simp
      rw [hzim]
      exact (Complex.abs_im_le_norm z).trans (by simpa using hz)
    have h := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdg1 hbg1 (mem_closedBall_self zero_le_one) (by simpa using hζ)
    simpa [g1, sub_neg_eq_add] using h
  -- Step 2: `‖cos(q + ζ) - cos q + sin q * ζ‖ ≤ exp 1 * ‖ζ‖ ^ 2` on `‖ζ‖ ≤ r`
  have h_cos2 : ∀ ζ ∈ closedBall (0 : ℂ) r,
      ‖Complex.cos ((q : ℂ) + ζ) - Complex.cos (q : ℂ) + Complex.sin (q : ℂ) * ζ‖ ≤
        Real.exp 1 * r ^ 2 := by
    intro ζ hζ
    have hζ_r : ‖ζ‖ ≤ r := by simpa using hζ
    let g2 : ℂ → ℂ := fun z =>
      Complex.cos ((q : ℂ) + z) - Complex.cos (q : ℂ) + Complex.sin (q : ℂ) * z
    have hdg2 : ∀ z ∈ closedBall (0 : ℂ) r,
        HasDerivWithinAt g2 (-Complex.sin ((q : ℂ) + z) + Complex.sin (q : ℂ))
          (closedBall (0 : ℂ) r) z := by
      intro z _
      have h1 : HasDerivAt (fun z : ℂ => (q : ℂ) + z) 1 z := (hasDerivAt_id z).const_add (q : ℂ)
      have h2 : HasDerivAt (Complex.cos ∘ fun z : ℂ => (q : ℂ) + z)
          (-Complex.sin ((q : ℂ) + z) * 1) z := (Complex.hasDerivAt_cos ((q : ℂ) + z)).comp z h1
      rw [mul_one] at h2
      have hfun : (Complex.cos ∘ fun z : ℂ => (q : ℂ) + z) = fun z : ℂ => Complex.cos ((q : ℂ) + z) := rfl
      rw [hfun] at h2
      have h3 : HasDerivAt (fun z : ℂ => Complex.sin (q : ℂ) * z) (Complex.sin (q : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (Complex.sin (q : ℂ))
      exact ((h2.sub_const _).add h3).hasDerivWithinAt
    have hbg2 : ∀ z ∈ closedBall (0 : ℂ) r,
        ‖-Complex.sin ((q : ℂ) + z) + Complex.sin (q : ℂ)‖ ≤ Real.exp 1 * r := by
      intro z hz
      have hz_r : ‖z‖ ≤ r := by simpa using hz
      exact (h_sin1 z (hz_r.trans hr_le1)).trans (mul_le_mul_of_nonneg_left hz_r (Real.exp_nonneg 1))
    have h := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdg2 hbg2 (mem_closedBall_self hr_nn) hζ
    have hg2_0 : g2 0 = 0 := by simp [g2]
    rw [hg2_0, sub_zero, sub_zero] at h
    exact h.trans (by
      calc Real.exp 1 * r * ‖ζ‖ ≤ Real.exp 1 * r * r :=
            mul_le_mul_of_nonneg_left hζ_r (mul_nonneg (Real.exp_nonneg 1) hr_nn)
        _ = Real.exp 1 * r ^ 2 := by ring)
  -- Step 3: integrate `sinRem3 q` from `v` to `u` on `closedBall 0 r`
  have hdg3 : ∀ z ∈ closedBall (0 : ℂ) r,
      HasDerivWithinAt (sinRem3 q)
        (Complex.cos ((q : ℂ) + z) - Complex.cos (q : ℂ) + Complex.sin (q : ℂ) * z)
        (closedBall (0 : ℂ) r) z := by
    intro z _
    have h1 : HasDerivAt (fun z : ℂ => (q : ℂ) + z) 1 z := (hasDerivAt_id z).const_add (q : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => Complex.sin ((q : ℂ) + z))
        (Complex.cos ((q : ℂ) + z)) z := by
      have hc := (Complex.hasDerivAt_sin ((q : ℂ) + z)).comp z h1
      rw [mul_one] at hc; exact hc
    have h3 : HasDerivAt (fun z : ℂ => Complex.cos (q : ℂ) * z) (Complex.cos (q : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (Complex.cos (q : ℂ))
    have h4 : HasDerivAt (fun z : ℂ => ((1 / 2 : ℂ) * Complex.sin (q : ℂ)) * z ^ 2)
        (Complex.sin (q : ℂ) * z) z := by
      have hp := ((hasDerivAt_pow 2 z).const_mul ((1 / 2 : ℂ) * Complex.sin (q : ℂ)))
      convert hp using 1; ring
    have htot := (((h2.sub_const (Complex.sin (q : ℂ))).sub h3).add h4)
    have hfun : sinRem3 q = fun z : ℂ =>
        Complex.sin ((q : ℂ) + z) - Complex.sin (q : ℂ) - Complex.cos (q : ℂ) * z +
          ((1 / 2 : ℂ) * Complex.sin (q : ℂ)) * z ^ 2 := rfl
    rw [hfun]
    exact htot.hasDerivWithinAt
  have hu_cb : u ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall, dist_zero_right]; exact le_max_left _ _
  have hv_cb : v ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall, dist_zero_right]; exact le_max_right _ _
  exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdg3 h_cos2 hv_cb hu_cb

lemma norm_sinRem3_le (q : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖sinRem3 q u‖ ≤ Real.exp 1 * ‖u‖ ^ 3 := by
  have h := norm_sinRem3_sub_u_le q hu (by simp : ‖(0 : ℂ)‖ ≤ 1)
  have h0 : sinRem3 q 0 = 0 := by simp [sinRem3, sinRem_zero]
  rw [h0, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg u)] at h
  exact h.trans (le_of_eq (by ring))

lemma norm_sinRem3_sub_q_le (q q' : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖sinRem3 q' u - sinRem3 q u‖ ≤
      Real.exp 1 * (|Real.sin q' - Real.sin q| + |Real.cos q' - Real.cos q|) * ‖u‖ ^ 3 := by
  have hcos_u : ‖Complex.cos u - 1 + (1 / 2 : ℂ) * u ^ 2‖ ≤ Real.exp 1 * ‖u‖ ^ 3 := by
    have h1 := norm_sinRem3_le (Real.pi / 2) hu
    rw [sinRem3_eq_trig_factor, Real.sin_pi_div_two, Real.cos_pi_div_two] at h1
    simpa using h1
  have hsin_u : ‖Complex.sin u - u‖ ≤ Real.exp 1 * ‖u‖ ^ 3 := by
    have h1 := norm_sinRem3_le 0 hu
    rw [sinRem3_eq_trig_factor, Real.sin_zero, Real.cos_zero] at h1
    simpa using h1
  have hdiff : sinRem3 q' u - sinRem3 q u =
      ((Real.sin q' - Real.sin q : ℝ) : ℂ) * (Complex.cos u - 1 + (1 / 2 : ℂ) * u ^ 2) +
      ((Real.cos q' - Real.cos q : ℝ) : ℂ) * (Complex.sin u - u) := by
    rw [sinRem3_eq_trig_factor q' u, sinRem3_eq_trig_factor q u]
    simp only [Complex.ofReal_sub]
    ring
  rw [hdiff]
  calc ‖((Real.sin q' - Real.sin q : ℝ) : ℂ) * (Complex.cos u - 1 + (1 / 2 : ℂ) * u ^ 2) +
          ((Real.cos q' - Real.cos q : ℝ) : ℂ) * (Complex.sin u - u)‖
      ≤ ‖((Real.sin q' - Real.sin q : ℝ) : ℂ) * (Complex.cos u - 1 + (1 / 2 : ℂ) * u ^ 2)‖ +
        ‖((Real.cos q' - Real.cos q : ℝ) : ℂ) * (Complex.sin u - u)‖ := norm_add_le _ _
    _ = |Real.sin q' - Real.sin q| * ‖Complex.cos u - 1 + (1 / 2 : ℂ) * u ^ 2‖ +
        |Real.cos q' - Real.cos q| * ‖Complex.sin u - u‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |Real.sin q' - Real.sin q| * (Real.exp 1 * ‖u‖ ^ 3) +
        |Real.cos q' - Real.cos q| * (Real.exp 1 * ‖u‖ ^ 3) := add_le_add
          (mul_le_mul_of_nonneg_left hcos_u (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hsin_u (abs_nonneg _))
    _ = Real.exp 1 * (|Real.sin q' - Real.sin q| + |Real.cos q' - Real.cos q|) * ‖u‖ ^ 3 := by ring

/-- General Green-kernel decay bound for an inhomogeneous planar recurrence
`v (l + 1) = matApp (M_seq l) (v l) + g l` (`det (M_seq l) = 1`, `v l → 0`) resolved in a
hyperbolic basis `(E_seq l, Y_seq l)` with `d₀ * det2 (E_seq l) (Y_seq l) = 1`,
`norm2 (E_seq l) ≤ K_f * exp (1.001 * χ₀ * l)`, `norm2 (Y_seq l) ≤ K_f * exp (-0.999 * χ₀ * l)`:
if `norm2 (g l) ≤ C_g * exp (σ * χ₀ * l)` with `|σ| ≤ 95 / 100`, then for all `l : ℕ`,
`norm2 (v l) ≤ C_out * (norm2 (v 0) + C_g) * exp (max (σ + 9 / 1000) (-99 / 100) * χ₀ * l)`. -/
lemma green_kernel_inhomog_bound {M_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {E_seq Y_seq v g : ℕ → ℝ × ℝ} {d₀ K_f χ₀ C_g σ : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hCg : 0 ≤ C_g) (hσ : |σ| ≤ 95 / 100)
    (hdetM : ∀ l : ℕ, (M_seq l).det = 1)
    (hE_step : ∀ l : ℕ, E_seq (l + 1) = matApp (M_seq l) (E_seq l))
    (hY_step : ∀ l : ℕ, Y_seq (l + 1) = matApp (M_seq l) (Y_seq l))
    (hbr0 : d₀ * det2 (E_seq 0) (Y_seq 0) = 1)
    (hE_bd : ∀ l : ℕ, norm2 (E_seq l) ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY_bd : ∀ l : ℕ, norm2 (Y_seq l) ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hv_step : ∀ l : ℕ, v (l + 1) = matApp (M_seq l) (v l) + g l)
    (hv_zero : Tendsto (fun l : ℕ => norm2 (v l)) atTop (𝓝 0))
    (hg_bd : ∀ l : ℕ, norm2 (g l) ≤ C_g * Real.exp (σ * χ₀ * (l : ℝ))) :
    let C_out : ℝ := 8 * |d₀| * K_f ^ 2 *
      (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀))
    ∀ l : ℕ,
      norm2 (v l) ≤ C_out * (norm2 (v 0) + C_g) *
        Real.exp (max (σ + 9 / 1000) (-(990 / 1000)) * χ₀ * (l : ℝ)) := by
  intro C_out l
  have hσ_lo : -(95 / 100 : ℝ) ≤ σ := (abs_le.mp hσ).1
  have hσ_hi : σ ≤ 95 / 100 := (abs_le.mp hσ).2
  have hbr_all : ∀ k : ℕ, d₀ * det2 (E_seq k) (Y_seq k) = 1 := by
    intro k
    induction k with
    | zero => exact hbr0
    | succ k ih =>
      rw [hE_step k, hY_step k, det2_matApp, hdetM k, one_mul]
      exact ih
  let α : ℕ → ℝ := fun k => d₀ * det2 (v k) (Y_seq k)
  let β : ℕ → ℝ := fun k => d₀ * det2 (E_seq k) (v k)
  have hcramer : ∀ k : ℕ, v k = α k • E_seq k + β k • Y_seq k := by
    intro k
    have hbr := hbr_all k
    apply Prod.ext
    · have : α k * (E_seq k).1 + β k * (Y_seq k).1 =
          (v k).1 * (d₀ * det2 (E_seq k) (Y_seq k)) := by
        dsimp [α, β]; simp [det2]; ring
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [this, hbr, mul_one]
    · have : α k * (E_seq k).2 + β k * (Y_seq k).2 =
          (v k).2 * (d₀ * det2 (E_seq k) (Y_seq k)) := by
        dsimp [α, β]; simp [det2]; ring
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [this, hbr, mul_one]
  -- Step 1: Forward stable coefficient `β l = β 0 + ∑_{j < l} d₀ * det2 (E_seq (j + 1)) (g j)`
  have hβ_step : ∀ j : ℕ, β (j + 1) = β j + d₀ * det2 (E_seq (j + 1)) (g j) := by
    intro j
    have hlin : det2 (E_seq (j + 1)) (matApp (M_seq j) (v j)) = det2 (E_seq j) (v j) := by
      rw [hE_step j, det2_matApp, hdetM j, one_mul]
    have hadd : det2 (E_seq (j + 1)) (v (j + 1)) =
        det2 (E_seq (j + 1)) (matApp (M_seq j) (v j)) + det2 (E_seq (j + 1)) (g j) := by
      rw [hv_step j]; simp [det2]; ring
    dsimp [β]; rw [hadd, hlin]; ring
  have hβ_bd : |β l| * norm2 (Y_seq l) ≤
      (4 * |d₀| * K_f ^ 2 * (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀))) *
        (norm2 (v 0) + C_g) *
        Real.exp (max (σ + 9 / 1000) (-(990 / 1000)) * χ₀ * (l : ℝ)) := by
    have hβ_ind : ∀ k : ℕ, |β k| ≤ 2 * |d₀| * K_f * norm2 (v 0) +
        (2 * |d₀| * K_f * Real.exp ((1001 / 1000) * χ₀) * C_g) *
          ∑ j ∈ Finset.range k, Real.exp (((1001 / 1000) + σ) * χ₀ * (j : ℝ)) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        dsimp [β]
        rw [abs_mul]
        calc |d₀| * |det2 (E_seq 0) (v 0)|
            ≤ |d₀| * (2 * norm2 (E_seq 0) * norm2 (v 0)) :=
              mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
          _ ≤ |d₀| * (2 * K_f * norm2 (v 0)) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by simpa using hE_bd 0) (by norm_num))
                (Real.sqrt_nonneg _)
          _ = _ := by ring
      | succ k ih =>
        rw [hβ_step k, Finset.sum_range_succ]
        have hEj1 : norm2 (E_seq (k + 1)) ≤
            K_f * Real.exp ((1001 / 1000) * χ₀) * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) := by
          refine (hE_bd (k + 1)).trans (le_of_eq ?_)
          push_cast
          rw [show (1001 / 1000) * χ₀ * ((k : ℝ) + 1) =
            (1001 / 1000) * χ₀ + (1001 / 1000) * χ₀ * (k : ℝ) by ring, Real.exp_add]
          ring
        have htk : |d₀ * det2 (E_seq (k + 1)) (g k)| ≤
            (2 * |d₀| * K_f * Real.exp ((1001 / 1000) * χ₀) * C_g) *
              Real.exp (((1001 / 1000) + σ) * χ₀ * (k : ℝ)) := by
          rw [abs_mul]
          calc |d₀| * |det2 (E_seq (k + 1)) (g k)|
              ≤ |d₀| * (2 * norm2 (E_seq (k + 1)) * norm2 (g k)) :=
                mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
            _ ≤ |d₀| * (2 * (K_f * Real.exp ((1001 / 1000) * χ₀) *
                  Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) *
                  (C_g * Real.exp (σ * χ₀ * (k : ℝ)))) := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hEj1 (by norm_num)) (hg_bd k)
                  (Real.sqrt_nonneg _) (by positivity)
            _ = (2 * |d₀| * K_f * Real.exp ((1001 / 1000) * χ₀) * C_g) *
                  (Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) * Real.exp (σ * χ₀ * (k : ℝ))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
        calc |β k + d₀ * det2 (E_seq (k + 1)) (g k)|
            ≤ |β k| + |d₀ * det2 (E_seq (k + 1)) (g k)| := abs_add_le _ _
          _ ≤ _ := by linarith
    -- Bound the geometric sum `∑_{j < l} exp((1.001 + σ) χ₀ j)`: note `1.001 + σ ≥ 1.001 - 0.95 = 0.051 ≥ 0.04`!
    have hrat_lo : Real.exp (-(40 / 1000) * χ₀) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hsum_β : ∑ j ∈ Finset.range l, Real.exp (((1001 / 1000) + σ) * χ₀ * (j : ℝ)) ≤
        (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) := by
      have hterm_le : ∀ j ∈ Finset.range l,
          Real.exp (((1001 / 1000) + σ) * χ₀ * (j : ℝ)) ≤
            Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) *
              (Real.exp (-(40 / 1000) * χ₀)) ^ (l - 1 - j) := by
        intro j hj
        have hjl : j < l := Finset.mem_range.mp hj
        have hsub_eq : ((l - 1 - j : ℕ) : ℝ) = (l : ℝ) - 1 - (j : ℝ) := by
          have h1 : j ≤ l - 1 := Nat.le_sub_one_of_lt hjl
          have h2 : 1 ≤ l := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le j) hjl)
          rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
        rw [← Real.exp_natCast_mul, ← Real.exp_add, hsub_eq]
        apply Real.exp_le_exp.mpr
        have hdiff_nn : (0 : ℝ) ≤ (l : ℝ) - (j : ℝ) := by
          exact sub_nonneg.mpr (Nat.cast_le.mpr hjl.le)
        have hdiff1 : (1 : ℝ) ≤ (l : ℝ) - (j : ℝ) := by
          have : j + 1 ≤ l := hjl
          have hcast : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast this
          linarith
        have h_lin : (40 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) ≤
            ((1001 / 1000) + σ) * ((l : ℝ) - (j : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
        have h_mul := mul_le_mul_of_nonneg_left h_lin hχ₀.le
        nlinarith
      calc ∑ j ∈ Finset.range l, Real.exp (((1001 / 1000) + σ) * χ₀ * (j : ℝ))
          ≤ ∑ j ∈ Finset.range l, Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) *
              (Real.exp (-(40 / 1000) * χ₀)) ^ (l - 1 - j) :=
            Finset.sum_le_sum hterm_le
        _ = Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) *
              ∑ j ∈ Finset.range l, (Real.exp (-(40 / 1000) * χ₀)) ^ (l - 1 - j) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) *
              (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
            -- `j ↦ l - 1 - j` is injective on `Finset.range l`, so its sum is `≤ tsum`!
            have hbij : ∑ j ∈ Finset.range l, (Real.exp (-(40 / 1000) * χ₀)) ^ (l - 1 - j) =
                ∑ m ∈ Finset.range l, (Real.exp (-(40 / 1000) * χ₀)) ^ m :=
              Finset.sum_range_reflect (fun m => (Real.exp (-(40 / 1000) * χ₀)) ^ m) l
            rw [hbij, ← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat_lo]
            exact Summable.sum_le_tsum (Finset.range l)
              (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
              (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat_lo)
        _ = _ := by ring
    set μ_out := max (σ + 9 / 1000) (-(990 / 1000))
    have hχl : 0 ≤ χ₀ * (l : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg l)
    have hexp_v0 : Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ≤ Real.exp (μ_out * χ₀ * (l : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 : -(999 / 1000 : ℝ) ≤ μ_out := le_trans (by norm_num) (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hχl
      linarith
    have hexp_Cg : Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) *
        Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ≤ Real.exp (μ_out * χ₀ * (l : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : σ + 2 / 1000 ≤ μ_out := le_trans (by linarith) (le_max_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hχl
      linarith
    have hexp_2 : Real.exp ((1001 / 1000) * χ₀) ≤ Real.exp (2 * χ₀) :=
      Real.exp_le_exp.mpr (by linarith)
    have hv0_nn : 0 ≤ norm2 (v 0) := Real.sqrt_nonneg _
    have hinv_pos : 0 < (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ :=
      inv_pos.mpr (sub_pos.mpr hrat_lo)
    have hβ_l : |β l| ≤ 2 * |d₀| * K_f * norm2 (v 0) +
        (2 * |d₀| * K_f * Real.exp (2 * χ₀) * C_g *
          (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
          Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_β
        (by positivity : 0 ≤ 2 * |d₀| * K_f * Real.exp ((1001 / 1000) * χ₀) * C_g)
      have h2 : (2 * |d₀| * K_f * Real.exp ((1001 / 1000) * χ₀) * C_g) *
          ((1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ *
            Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ))) ≤
          (2 * |d₀| * K_f * Real.exp (2 * χ₀) * C_g *
            (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
            Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) := by
        have : 0 ≤ 2 * |d₀| * K_f * C_g * (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ *
            Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) := by positivity
        nlinarith
      linarith [hβ_ind l]
    calc |β l| * norm2 (Y_seq l)
        ≤ (2 * |d₀| * K_f * norm2 (v 0) +
            (2 * |d₀| * K_f * Real.exp (2 * χ₀) * C_g *
              (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
              Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ))) *
          (K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) :=
          mul_le_mul hβ_l (hY_bd l) (Real.sqrt_nonneg _) (le_trans (abs_nonneg _) hβ_l)
      _ = (2 * |d₀| * K_f ^ 2 * norm2 (v 0)) * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) +
          (2 * |d₀| * K_f ^ 2 * Real.exp (2 * χ₀) * C_g *
            (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
            (Real.exp (((1001 / 1000) + σ) * χ₀ * (l : ℝ)) *
              Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) := by ring
      _ ≤ (2 * |d₀| * K_f ^ 2 * norm2 (v 0)) * Real.exp (μ_out * χ₀ * (l : ℝ)) +
          (2 * |d₀| * K_f ^ 2 * Real.exp (2 * χ₀) * C_g *
            (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
            Real.exp (μ_out * χ₀ * (l : ℝ)) := add_le_add
          (mul_le_mul_of_nonneg_left hexp_v0 (by positivity))
          (mul_le_mul_of_nonneg_left hexp_Cg (by positivity))
      _ = (|d₀| * K_f ^ 2 * Real.exp (μ_out * χ₀ * (l : ℝ))) *
            (2 * norm2 (v 0) +
              2 * ((1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)) * C_g) := by ring
      _ ≤ (|d₀| * K_f ^ 2 * Real.exp (μ_out * χ₀ * (l : ℝ))) *
            (4 * (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)) *
              (norm2 (v 0) + C_g)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          set R_c := (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)
          have hRc0 : 0 ≤ R_c := by dsimp [R_c]; positivity
          nlinarith
      _ = _ := by ring
  -- Step 2: Backward unstable coefficient `α l` via telescoping `α k → 0` as `k → ∞`
  have hα_diff : ∀ k : ℕ, α (k + 1) - α k = d₀ * det2 (g k) (Y_seq (k + 1)) := by
    intro k
    have hlin : det2 (matApp (M_seq k) (v k)) (Y_seq (k + 1)) = det2 (v k) (Y_seq k) := by
      rw [hY_step k, det2_matApp, hdetM k, one_mul]
    have hadd : det2 (v (k + 1)) (Y_seq (k + 1)) =
        det2 (matApp (M_seq k) (v k)) (Y_seq (k + 1)) + det2 (g k) (Y_seq (k + 1)) := by
      rw [hv_step k]; simp [det2]; ring
    dsimp [α]; rw [hadd, hlin]; ring
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    have hbd : ∀ k : ℕ, |α k| ≤ (2 * |d₀| * K_f) * norm2 (v k) := by
      intro k
      have hY1 : norm2 (Y_seq k) ≤ K_f := by
        have : Real.exp (-(999 / 1000) * χ₀ * (k : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith)
        exact (hY_bd k).trans (mul_le_of_le_one_right (by linarith) this)
      dsimp [α]; rw [abs_mul]
      calc |d₀| * |det2 (v k) (Y_seq k)|
          ≤ |d₀| * (2 * norm2 (v k) * norm2 (Y_seq k)) :=
            mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
        _ ≤ |d₀| * (2 * norm2 (v k) * K_f) := by
            have hv_nn : 0 ≤ norm2 (v k) := Real.sqrt_nonneg _
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left hY1 (by positivity)
        _ = _ := by ring
    exact squeeze_zero_norm hbd (by simpa using hv_zero.const_mul (2 * |d₀| * K_f))
  have hα_bd : |α l| * norm2 (E_seq l) ≤
      (4 * |d₀| * K_f ^ 2 * (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀))) *
        (norm2 (v 0) + C_g) *
        Real.exp (max (σ + 9 / 1000) (-(990 / 1000)) * χ₀ * (l : ℝ)) := by
    have hrat_lo : Real.exp (-(40 / 1000) * χ₀) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hdiff_k : ∀ m : ℕ, |α (l + m + 1) - α (l + m)| ≤
        (2 * |d₀| * K_f * C_g) * Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ)) *
          (Real.exp (-(40 / 1000) * χ₀)) ^ m := by
      intro m
      have hY1 : norm2 (Y_seq (l + m + 1)) ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ)) := by
        refine (hY_bd (l + m + 1)).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.exp_le_exp.mpr
        push_cast; nlinarith
      rw [hα_diff (l + m), abs_mul]
      calc |d₀| * |det2 (g (l + m)) (Y_seq (l + m + 1))|
          ≤ |d₀| * (2 * norm2 (g (l + m)) * norm2 (Y_seq (l + m + 1))) :=
            mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
        _ ≤ |d₀| * (2 * (C_g * Real.exp (σ * χ₀ * ((l + m : ℕ) : ℝ))) *
              (K_f * Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ)))) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hg_bd (l + m)) (by norm_num)) hY1
              (Real.sqrt_nonneg _) (by positivity)
        _ = (2 * |d₀| * K_f * C_g) *
              (Real.exp (σ * χ₀ * ((l + m : ℕ) : ℝ)) *
                Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ))) := by ring
        _ ≤ (2 * |d₀| * K_f * C_g) *
              (Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ)) *
                (Real.exp (-(40 / 1000) * χ₀)) ^ m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            push_cast
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have h1 : (σ - 999 / 1000) * (m : ℝ) ≤ -(40 / 1000) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hm0
            have h2 := mul_le_mul_of_nonneg_left h1 hχ₀.le
            linarith
        _ = _ := by ring
    have hα_l : |α l| ≤ (2 * |d₀| * K_f * C_g * (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
        Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ)) := by
      have hshift : Tendsto (fun M : ℕ => |α l - α (l + M)|) atTop (𝓝 |α l|) := by
        have h1 : Tendsto (fun M : ℕ => α (M + l)) atTop (𝓝 0) :=
          hα_zero.comp (tendsto_add_atTop_nat l)
        simp only [Nat.add_comm _ l] at h1
        simpa using (tendsto_const_nhds.sub h1).abs
      refine le_of_tendsto hshift (Eventually.of_forall fun M => ?_)
      have htel : ∀ m : ℕ, |α l - α (l + m)| ≤
          (2 * |d₀| * K_f * C_g) * Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ)) *
            ∑ j ∈ Finset.range m, (Real.exp (-(40 / 1000) * χ₀)) ^ j := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have htri : |α l - α (l + (m + 1))| ≤ |α l - α (l + m)| + |α (l + m + 1) - α (l + m)| := by
            calc |α l - α (l + (m + 1))|
                = |(α l - α (l + m)) - (α (l + m + 1) - α (l + m))| := by
                    have : l + (m + 1) = l + m + 1 := by omega
                    rw [this]; ring_nf
              _ ≤ _ := abs_sub _ _
          rw [Finset.sum_range_succ, mul_add]
          exact htri.trans (add_le_add ihm (hdiff_k m))
      refine (htel M).trans ?_
      have hgeom : ∑ j ∈ Finset.range M, (Real.exp (-(40 / 1000) * χ₀)) ^ j ≤
          (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ := by
        rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat_lo]
        exact Summable.sum_le_tsum (Finset.range M)
          (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
          (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat_lo)
      calc (2 * |d₀| * K_f * C_g) * Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ)) *
              ∑ j ∈ Finset.range M, (Real.exp (-(40 / 1000) * χ₀)) ^ j
          ≤ (2 * |d₀| * K_f * C_g) * Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ)) *
              (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = _ := by ring
    set μ_out := max (σ + 9 / 1000) (-(990 / 1000))
    have hχl : 0 ≤ χ₀ * (l : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg l)
    have hexp_α : Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ)) *
        Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ≤ Real.exp (μ_out * χ₀ * (l : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : σ + 2 / 1000 ≤ μ_out := le_trans (by linarith) (le_max_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hχl
      linarith
    have hinv_pos : 0 < (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ :=
      inv_pos.mpr (sub_pos.mpr hrat_lo)
    have hexp2_ge1 : 1 ≤ Real.exp (2 * χ₀) := Real.one_le_exp_iff.mpr (by linarith)
    have hv0_nn : 0 ≤ norm2 (v 0) := Real.sqrt_nonneg _
    calc |α l| * norm2 (E_seq l)
        ≤ ((2 * |d₀| * K_f * C_g * (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
            Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ))) *
          (K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ))) :=
          mul_le_mul hα_l (hE_bd l) (Real.sqrt_nonneg _) (le_trans (abs_nonneg _) hα_l)
      _ = (2 * |d₀| * K_f ^ 2 * C_g * (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
            (Real.exp ((σ - (999 / 1000)) * χ₀ * (l : ℝ)) *
              Real.exp ((1001 / 1000) * χ₀ * (l : ℝ))) := by ring
      _ ≤ (2 * |d₀| * K_f ^ 2 * C_g * (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹) *
            Real.exp (μ_out * χ₀ * (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_α (by positivity)
      _ = (|d₀| * K_f ^ 2 * Real.exp (μ_out * χ₀ * (l : ℝ))) *
            (2 * (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * C_g) := by ring
      _ ≤ (|d₀| * K_f ^ 2 * Real.exp (μ_out * χ₀ * (l : ℝ))) *
            (4 * (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)) *
              (norm2 (v 0) + C_g)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 : (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * 1 ≤
              (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀) :=
            mul_le_mul_of_nonneg_left hexp2_ge1 hinv_pos.le
          set R_c := (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)
          have hRc0 : 0 ≤ R_c := by dsimp [R_c]; positivity
          nlinarith
      _ = _ := by ring
  rw [hcramer l]
  refine (norm2_add_le _ _).trans ?_
  rw [norm2_smul, norm2_smul]
  dsimp [C_out]
  linarith

/-- Coordinate swap `(q, p) ↦ (p, q)` conjugating backward sine recurrences to forward ones. -/
def swap2 (z : ℝ × ℝ) : ℝ × ℝ := (z.2, z.1)

@[simp] lemma swap2_swap2 (z : ℝ × ℝ) : swap2 (swap2 z) = z := by
  cases z; rfl

@[simp] lemma norm2_swap2 (z : ℝ × ℝ) : norm2 (swap2 z) = norm2 z := by
  simp [swap2, norm2, normSq2, add_comm]

@[simp] lemma det2_swap2 (u v : ℝ × ℝ) : det2 (swap2 u) (swap2 v) = -det2 u v := by
  dsimp [swap2, det2]; ring

/-- Reversed kick sequence `K_bwd A d i₀ j = A * d.entry (i₀ - (j + 1)).natAbs`. -/
noncomputable def scheduleKickBwd (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (j : ℤ) : ℝ :=
  A * d.entry (i₀ - (j + 1)).natAbs

lemma swap2_scheduleLiftPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (k : ℕ) :
    swap2 (scheduleLiftPast A d i₀ k z₀) =
      sineOrbit (scheduleKickBwd A d i₀) (swap2 z₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scheduleLiftPast, sineOrbit, ← ih]
    dsimp [swap2, scheduleLiftInv, sineStepR, scheduleKickBwd]

lemma swap2_scheduleVecPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ v₀ : ℝ × ℝ) (k : ℕ) :
    swap2 (scheduleVecPast A d i₀ z₀ v₀ k) =
      matApp (sineDerivProd (scheduleKickBwd A d i₀) (swap2 z₀) k) (swap2 v₀) := by
  induction k with
  | zero => simp [scheduleVecPast, sineDerivProd, matApp, swap2]
  | succ k ih =>
    simp only [scheduleVecPast, sineDerivProd, matApp_mul]
    rw [scheduleLiftDeriv_inv_eq_sl2Inv, ← ih]
    set j : ℤ := -((k + 1 : ℕ) : ℤ)
    have hz_fst : (scheduleTwoSidedOrb A d i₀ z₀ j).1 =
        (sineOrbit (scheduleKickBwd A d i₀) (swap2 z₀) k).1 := by
      have hneg : j = Int.negSucc k := rfl
      rw [hneg, scheduleTwoSidedOrb, scheduleLiftPast, scheduleLiftInv]
      have := congrArg Prod.fst (swap2_scheduleLiftPast A d i₀ z₀ k)
      simpa [swap2] using this
    have hkick : A * d.entry (i₀ + j).natAbs = scheduleKickBwd A d i₀ k := by
      dsimp [scheduleKickBwd, j]; congr 2
    dsimp [matApp, sl2Inv, scheduleLiftDeriv, sineDerivMat, swap2] at hz_fst ⊢
    rw [hz_fst, hkick]
    apply Prod.ext <;> ring

/-- Universal forward & backward matrix transfer bound in a frame `(E_seq, Y_seq)` satisfying
`d₀ * det2 (E_seq l) (Y_seq l) = 1`, `norm2 (E_seq l) ≤ K_f * exp (1.001 * χ₀ * l)`, and
`norm2 (Y_seq l) ≤ K_f * exp (-0.999 * χ₀ * l)`. -/
lemma norm_transfer_bin_le {K_seq : ℤ → ℝ} {z₀ E₀ Y₀ : ℝ × ℝ} {d₀ K_f χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (_hKf : 1 ≤ K_f) (hd₀ : d₀ ≠ 0)
    (hbr : d₀ * det2 E₀ Y₀ = 1)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ n) E₀) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ n) Y₀) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :
    -- (a) Forward transfer `T_{i → l} = P_l * sl2Inv P_i` (`i ≤ l`)
    (∀ {i l : ℕ}, i ≤ l → ∀ v : ℝ × ℝ,
      norm2 (matApp (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ i)) v) ≤
        (8 * |d₀| * K_f ^ 2) *
          Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
            (2 / 1000) * χ₀ * (i : ℝ)) * norm2 v) ∧
    -- (b) Backward transfer `T_{l → i} = P_i * sl2Inv P_l` (`i ≤ l`) on `ℂ × ℂ`
    (∀ {i l : ℕ}, i ≤ l → ∀ w : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_seq z₀ i * sl2Inv (sineDerivProd K_seq z₀ l)) w‖ ≤
        (4 * |d₀| * K_f ^ 2) *
          Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
            (2 / 1000) * χ₀ * (i : ℝ)) * ‖w‖) := by
  let E_s : ℕ → ℝ × ℝ := fun n => matApp (sineDerivProd K_seq z₀ n) E₀
  let Y_s : ℕ → ℝ × ℝ := fun n => matApp (sineDerivProd K_seq z₀ n) Y₀
  have hdet_n : ∀ n : ℕ, d₀ * det2 (E_s n) (Y_s n) = 1 := fun n => by
    dsimp [E_s, Y_s]
    rw [det2_matApp, det_sineDerivProd, one_mul]
    exact hbr
  refine ⟨fun {i l} hil v => ?_, fun {i l} hil w => ?_⟩
  · -- Resolve `v` at `i` in `(E_s i, Y_s i)` and transport forward to `(E_s l, Y_s l)`
    have hc : v = (d₀ * det2 v (Y_s i)) • E_s i + (d₀ * det2 (E_s i) v) • Y_s i := by
      have hb := hdet_n i
      apply Prod.ext
      · have : d₀ * det2 v (Y_s i) * (E_s i).1 + d₀ * det2 (E_s i) v * (Y_s i).1 =
            v.1 * (d₀ * det2 (E_s i) (Y_s i)) := by simp [det2]; ring
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [this, hb, mul_one]
      · have : d₀ * det2 v (Y_s i) * (E_s i).2 + d₀ * det2 (E_s i) v * (Y_s i).2 =
            v.2 * (d₀ * det2 (E_s i) (Y_s i)) := by simp [det2]; ring
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [this, hb, mul_one]
    have hT_E : matApp (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ i)) (E_s i) =
        E_s l := by
      dsimp [E_s]
      rw [← matApp_mul, Matrix.mul_assoc,
        sl2Inv_mul (det_sineDerivProd K_seq z₀ i), Matrix.mul_one]
    have hT_Y : matApp (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ i)) (Y_s i) =
        Y_s l := by
      dsimp [Y_s]
      rw [← matApp_mul, Matrix.mul_assoc,
        sl2Inv_mul (det_sineDerivProd K_seq z₀ i), Matrix.mul_one]
    have hv_app : matApp (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ i)) v =
        (d₀ * det2 v (Y_s i)) • E_s l + (d₀ * det2 (E_s i) v) • Y_s l := by
      conv_lhs => rw [hc]
      have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (x y : ℝ × ℝ),
          matApp M (a • x + b • y) = a • matApp M x + b • matApp M y := by
        intro M a b x y; ext <;> simp [matApp] <;> ring
      rw [hlin, hT_E, hT_Y]
    rw [hv_app]
    have hilR : (i : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hil
    have hexp1 : Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) *
        Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) =
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
          (2 / 1000) * χ₀ * (i : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp ((1001 / 1000) * χ₀ * (i : ℝ)) *
        Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ≤
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
          (2 / 1000) * χ₀ * (i : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiff_nn : (0 : ℝ) ≤ (l : ℝ) - (i : ℝ) := sub_nonneg.mpr hilR
      have := mul_nonneg hχ₀.le hdiff_nn
      linarith
    have h1 : |d₀ * det2 v (Y_s i)| * norm2 (E_s l) ≤
        (4 * |d₀| * K_f ^ 2) *
          Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
            (2 / 1000) * χ₀ * (i : ℝ)) * norm2 v := by
      rw [abs_mul]
      calc |d₀| * |det2 v (Y_s i)| * norm2 (E_s l)
          ≤ |d₀| * (2 * norm2 v * norm2 (Y_s i)) * norm2 (E_s l) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _))
              (Real.sqrt_nonneg _)
        _ = 2 * |d₀| * (norm2 (Y_s i) * norm2 (E_s l)) * norm2 v := by ring
        _ ≤ 2 * |d₀| * ((K_f * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))) *
              (K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))) * norm2 v := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (hY i) (hE l) (Real.sqrt_nonneg _) (by positivity)
        _ = (2 * |d₀| * K_f ^ 2) *
              Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
                (2 / 1000) * χ₀ * (i : ℝ)) * norm2 v := by
            rw [← hexp1]; ring
        _ ≤ _ := by
            have hv_nn : 0 ≤ norm2 v := Real.sqrt_nonneg _
            have : 0 ≤ |d₀| * K_f ^ 2 *
                Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
                  (2 / 1000) * χ₀ * (i : ℝ)) * norm2 v := by positivity
            linarith
    have h2 : |d₀ * det2 (E_s i) v| * norm2 (Y_s l) ≤
        (4 * |d₀| * K_f ^ 2) *
          Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
            (2 / 1000) * χ₀ * (i : ℝ)) * norm2 v := by
      rw [abs_mul]
      calc |d₀| * |det2 (E_s i) v| * norm2 (Y_s l)
          ≤ |d₀| * (2 * norm2 (E_s i) * norm2 v) * norm2 (Y_s l) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _))
              (Real.sqrt_nonneg _)
        _ = 2 * |d₀| * (norm2 (E_s i) * norm2 (Y_s l)) * norm2 v := by ring
        _ ≤ 2 * |d₀| * ((K_f * Real.exp ((1001 / 1000) * χ₀ * (i : ℝ))) *
              (K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))) * norm2 v := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (hE i) (hY l) (Real.sqrt_nonneg _) (by positivity)
        _ = (2 * |d₀| * K_f ^ 2) *
              (Real.exp ((1001 / 1000) * χ₀ * (i : ℝ)) *
                Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) * norm2 v := by ring
        _ ≤ (2 * |d₀| * K_f ^ 2) *
              Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
                (2 / 1000) * χ₀ * (i : ℝ)) * norm2 v := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ ≤ _ := by
            have hv_nn : 0 ≤ norm2 v := Real.sqrt_nonneg _
            have : 0 ≤ |d₀| * K_f ^ 2 *
                Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
                  (2 / 1000) * χ₀ * (i : ℝ)) * norm2 v := by positivity
            linarith
    refine (norm2_add_le _ _).trans ?_
    rw [norm2_smul, norm2_smul]
    linarith
  · -- Backward transfer on `ℂ × ℂ`: resolve `w` at `l` in `(E_s l, Y_s l)` and transport to `i`
    have hdet_eq : det2R (E_s l) (Y_s l) = d₀⁻¹ := by
      rw [det2R_eq_det2]; exact eq_inv_of_mul_eq_one_right (hdet_n l)
    have hc := SmallParameterStandardMap.Rigidity.CanonicalCurve.cramer_decomp
      (E_s l) (Y_s l) hdet_eq (inv_ne_zero hd₀) w
    have hT_E : matAppC (sineDerivProd K_seq z₀ i * sl2Inv (sineDerivProd K_seq z₀ l))
        (toC2 (E_s l)) = toC2 (E_s i) := by
      dsimp [E_s]
      rw [matAppC_toC2]
      congr 1
      change matApp _ (matApp _ _) = _
      rw [← matApp_mul, Matrix.mul_assoc,
        sl2Inv_mul (det_sineDerivProd K_seq z₀ l), Matrix.mul_one]
    have hT_Y : matAppC (sineDerivProd K_seq z₀ i * sl2Inv (sineDerivProd K_seq z₀ l))
        (toC2 (Y_s l)) = toC2 (Y_s i) := by
      dsimp [Y_s]
      rw [matAppC_toC2]
      congr 1
      change matApp _ (matApp _ _) = _
      rw [← matApp_mul, Matrix.mul_assoc,
        sl2Inv_mul (det_sineDerivProd K_seq z₀ l), Matrix.mul_one]
    have hw_app : matAppC (sineDerivProd K_seq z₀ i * sl2Inv (sineDerivProd K_seq z₀ l)) w =
        (det2C w (toC2 (Y_s l)) * (d₀ : ℂ)) • toC2 (E_s i) +
        (det2C (toC2 (E_s l)) w * (d₀ : ℂ)) • toC2 (Y_s i) := by
      conv_lhs => rw [hc]
      rw [matAppC_add, matAppC_smul, matAppC_smul, hT_E, hT_Y]
      simp [div_eq_mul_inv]
    rw [hw_app]
    have hilR : (i : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hil
    have hexp1 : Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) *
        Real.exp ((1001 / 1000) * χ₀ * (i : ℝ)) ≤
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
          (2 / 1000) * χ₀ * (i : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiff_nn : (0 : ℝ) ≤ (l : ℝ) - (i : ℝ) := sub_nonneg.mpr hilR
      have := mul_nonneg hχ₀.le hdiff_nn
      linarith
    have hexp2 : Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) *
        Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) =
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
          (2 / 1000) * χ₀ * (i : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : ‖(det2C w (toC2 (Y_s l)) * (d₀ : ℂ)) • toC2 (E_s i)‖ ≤
        (2 * |d₀| * K_f ^ 2) *
          Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
            (2 / 1000) * χ₀ * (i : ℝ)) * ‖w‖ := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha := mul_le_mul_of_nonneg_right (norm_det2C_le w (Y_s l)) (abs_nonneg d₀)
      have hb := mul_le_mul ha (norm_toC2_le_eucNorm2 (E_s i)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg w))
          (abs_nonneg _))
      rw [eucNorm2_eq_norm2] at hb
      calc ‖det2C w (toC2 (Y_s l))‖ * |d₀| * ‖toC2 (E_s i)‖
          ≤ (2 * norm2 (Y_s l) * ‖w‖ * |d₀|) * norm2 (E_s i) := hb
        _ = 2 * |d₀| * (norm2 (Y_s l) * norm2 (E_s i)) * ‖w‖ := by ring
        _ ≤ 2 * |d₀| * ((K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) *
              (K_f * Real.exp ((1001 / 1000) * χ₀ * (i : ℝ)))) * ‖w‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (hY l) (hE i) (Real.sqrt_nonneg _) (by positivity)
        _ = (2 * |d₀| * K_f ^ 2) *
              (Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) *
                Real.exp ((1001 / 1000) * χ₀ * (i : ℝ))) * ‖w‖ := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
            exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have h2 : ‖(det2C (toC2 (E_s l)) w * (d₀ : ℂ)) • toC2 (Y_s i)‖ ≤
        (2 * |d₀| * K_f ^ 2) *
          Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (i : ℝ)) +
            (2 / 1000) * χ₀ * (i : ℝ)) * ‖w‖ := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha := mul_le_mul_of_nonneg_right (norm_det2C_left_le (E_s l) w) (abs_nonneg d₀)
      have hb := mul_le_mul ha (norm_toC2_le_eucNorm2 (Y_s i)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg w))
          (abs_nonneg _))
      rw [eucNorm2_eq_norm2] at hb
      calc ‖det2C (toC2 (E_s l)) w‖ * |d₀| * ‖toC2 (Y_s i)‖
          ≤ (2 * norm2 (E_s l) * ‖w‖ * |d₀|) * norm2 (Y_s i) := hb
        _ = 2 * |d₀| * (norm2 (E_s l) * norm2 (Y_s i)) * ‖w‖ := by ring
        _ ≤ 2 * |d₀| * ((K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ))) *
              (K_f * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)))) * ‖w‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (hE l) (hY i) (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by rw [← hexp2]; ring
    calc ‖(det2C w (toC2 (Y_s l)) * (d₀ : ℂ)) • toC2 (E_s i) +
            (det2C (toC2 (E_s l)) w * (d₀ : ℂ)) • toC2 (Y_s i)‖
        ≤ _ + _ := norm_add_le _ _
      _ ≤ _ + _ := add_le_add h1 h2
      _ = _ := by ring

/-- Universal orbit & trigonometric difference bound for ALL `l : ℕ` (`R23` L76–80):
combining small-displacement Duhamel induction with boundedness of `sin` and `cos` gives
`|sin q'_l - sin q_l| + |cos q'_l - cos q_l| ≤ C_trig * (|A' - A| + norm2 (z₀' - z₀)) * exp (1.02 * χ₀ * l)`
for EVERY `l : ℕ` (usable both forward and, via `swap2`, backward!). -/
lemma sineOrbit_trig_diff_bound {c_seq : ℤ → ℝ} {d_max A_hi K_B K_f χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hKB : 1 ≤ K_B) (hd1 : 1 ≤ d_max) (hAhi : 1 ≤ A_hi)
    (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max)
    {A A' : ℝ} (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (_hA'_hi : A' ≤ A_hi)
    {z₀ z₀' E₀ Y₀ : ℝ × ℝ} {d₀ : ℝ} (hd₀_ne : d₀ ≠ 0) (hd₀_hi : |d₀| ≤ K_B)
    (hbr : d₀ * det2 E₀ Y₀ = 1)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd (fun j => A * c_seq j) z₀ n) E₀) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd (fun j => A * c_seq j) z₀ n) Y₀) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :
    let z_s := sineOrbit (fun j => A * c_seq j) z₀
    let z_s' := sineOrbit (fun j => A' * c_seq j) z₀'
    let C_T : ℝ := 8 * K_B * K_f ^ 2
    let S_g : ℝ := (1 - Real.exp (-(7 / 1000) * χ₀))⁻¹
    let C_0 : ℝ := C_T * (1 + d_max * S_g)
    let C_2 : ℝ := 4 * C_T * A_hi * d_max * C_0 ^ 2 * S_g
    let δ_orb : ℝ := C_0 / (C_2 + 1)
    let C_trig : ℝ := 4 * C_0 + 4 / δ_orb
    ∀ l : ℕ,
      |Real.sin (z_s' l).1 - Real.sin (z_s l).1| +
        |Real.cos (z_s' l).1 - Real.cos (z_s l).1| ≤
        C_trig * (|A' - A| + norm2 (z₀' - z₀)) *
          Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) := by
  intro z_s z_s' C_T S_g C_0 C_2 δ_orb C_trig
  let K_s : ℤ → ℝ := fun j => A * c_seq j
  let K_s' : ℤ → ℝ := fun j => A' * c_seq j
  obtain ⟨hT, _⟩ := norm_transfer_bin_le hχ₀ hKf hd₀_ne hbr hE hY
  have hCT_pos : 0 < C_T := by dsimp [C_T]; positivity
  have hrat1 : Real.exp (-(7 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hSg_pos : 0 < S_g := inv_pos.mpr (sub_pos.mpr hrat1)
  have hC0_pos : 0 < C_0 := by dsimp [C_0]; positivity
  have hC2_pos : 0 < C_2 := by dsimp [C_2]; positivity
  have hδ_pos : 0 < δ_orb := div_pos hC0_pos (by linarith)
  set Δ₀ := |A' - A| + norm2 (z₀' - z₀)
  have hΔ₀_nn : 0 ≤ Δ₀ := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  let Δz : ℕ → ℝ × ℝ := fun l => z_s' l - z_s l
  let f_src : ℕ → ℝ × ℝ := fun j =>
    (((A' - A) * c_seq j * Real.sin (z_s' j).1, (0 : ℝ)) + sineNonlinR K_s z₀ j (Δz j))
  have hΔ_step : ∀ j : ℕ,
      Δz (j + 1) = matApp (sineDerivMat K_s j (z_s j)) (Δz j) + f_src j := by
    intro j
    apply Prod.ext <;>
      (simp [Δz, z_s', z_s, sineOrbit, sineStepR, matApp, sineDerivMat, f_src, sineNonlinR,
        K_s]; try ring)
  -- Duhamel formula: `Δz l = T_{0 → l} (Δz 0) + ∑_{j < l} T_{j+1 → l} (f_src j)`
  have hduhamel : ∀ l : ℕ,
      Δz l = matApp (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ 0)) (Δz 0) +
        ∑ j ∈ Finset.range l,
          matApp (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (j + 1))) (f_src j) := by
    intro l
    induction l with
    | zero =>
      simp [sineDerivProd, sl2Inv, matApp]
    | succ l ihl =>
      rw [hΔ_step l, ihl, Finset.sum_range_succ]
      set M_l := sineDerivMat K_s l (z_s l)
      have hlin_add : ∀ u v : ℝ × ℝ, matApp M_l (u + v) = matApp M_l u + matApp M_l v := by
        intro u v; ext <;> simp [matApp] <;> ring
      have hlin_sum : ∀ (s : Finset ℕ) (g : ℕ → ℝ × ℝ),
          matApp M_l (∑ j ∈ s, g j) = ∑ j ∈ s, matApp M_l (g j) := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp [matApp]
        | cons a s ha ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, hlin_add, ihs]
      rw [hlin_add, ← matApp_mul, hlin_sum]
      have hP_succ : M_l * sineDerivProd K_s z₀ l = sineDerivProd K_s z₀ (l + 1) := rfl
      have h0_mul : M_l * (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ 0)) =
          sineDerivProd K_s z₀ (l + 1) * sl2Inv (sineDerivProd K_s z₀ 0) := by
        rw [← Matrix.mul_assoc, hP_succ]
      have hj_mul : ∀ j : ℕ, M_l * (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (j + 1))) =
          sineDerivProd K_s z₀ (l + 1) * sl2Inv (sineDerivProd K_s z₀ (j + 1)) := fun j => by
        rw [← Matrix.mul_assoc, hP_succ]
      have hself : matApp (sineDerivProd K_s z₀ (l + 1) * sl2Inv (sineDerivProd K_s z₀ (l + 1)))
          (f_src l) = f_src l := by
        rw [mul_sl2Inv (det_sineDerivProd K_s z₀ (l + 1))]
        ext <;> simp [matApp]
      rw [h0_mul, hself]
      simp_rw [← matApp_mul, hj_mul]
      abel
  -- Strong induction for small regime `Δ₀ * exp(1.02 χ₀ l) ≤ δ_orb`: `norm2 (Δz l) ≤ 2 * C_0 * Δ₀ * exp(1.010 χ₀ l)`
  have hsmall_ind : ∀ l : ℕ,
      Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) ≤ δ_orb →
      norm2 (Δz l) ≤ 2 * C_0 * Δ₀ * Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) := by
    intro l
    induction' l using Nat.strong_induction_on with l ih
    intro hsmall_l
    rw [hduhamel l]
    have hT_le : ∀ {i m : ℕ}, i ≤ m → ∀ v : ℝ × ℝ,
        norm2 (matApp (sineDerivProd K_s z₀ m * sl2Inv (sineDerivProd K_s z₀ i)) v) ≤
          C_T * Real.exp ((1001 / 1000) * χ₀ * ((m : ℝ) - (i : ℝ)) +
            (2 / 1000) * χ₀ * (i : ℝ)) * norm2 v := by
      intro i m him v
      refine (hT him v).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      dsimp [C_T]
      have : 0 ≤ K_f ^ 2 := sq_nonneg K_f
      nlinarith
    have hterm0 : norm2 (matApp (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ 0)) (Δz 0)) ≤
        C_T * Δ₀ * Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) := by
      have h0 := hT_le (Nat.zero_le l) (Δz 0)
      simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero] at h0
      have hΔ0_le : norm2 (Δz 0) ≤ Δ₀ := le_add_of_nonneg_left (abs_nonneg (A' - A))
      have hexp0 : Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ≤
          Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) :=
        Real.exp_le_exp.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg l); linarith)
      calc _ ≤ C_T * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) * norm2 (Δz 0) := h0
        _ ≤ C_T * Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) * Δ₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp0 hCT_pos.le) hΔ0_le
              (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have hK_bd : ∀ j : ℕ, |K_s j| ≤ A_hi * d_max := fun j => by
      dsimp [K_s]; rw [abs_mul, abs_of_pos hA_pos]
      exact mul_le_mul hA_hi (hc_bd j) (abs_nonneg _) (by linarith)
    have hsum_j : norm2 (∑ j ∈ Finset.range l,
        matApp (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (j + 1))) (f_src j)) ≤
        ∑ j ∈ Finset.range l,
          norm2 (matApp (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (j + 1))) (f_src j)) := by
      have hfin_norm : ∀ (s : Finset ℕ) (g : ℕ → ℝ × ℝ),
          norm2 (∑ j ∈ s, g j) ≤ ∑ j ∈ s, norm2 (g j) := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp [norm2, normSq2]
        | cons a s ha ihs =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact (norm2_add_le _ _).trans (add_le_add_right ihs _)
      exact hfin_norm _ _
    have hterm_j : ∀ j ∈ Finset.range l,
        norm2 (matApp (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (j + 1))) (f_src j)) ≤
          ((C_T * d_max * Δ₀ + 4 * C_T * A_hi * d_max * C_0 ^ 2 * Δ₀ ^ 2 *
              Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))) *
            Real.exp ((1010 / 1000) * χ₀ * (l : ℝ))) *
            (Real.exp (-(7 / 1000) * χ₀)) ^ (l - 1 - j) := by
      intro j hj
      have hjl : j < l := Finset.mem_range.mp hj
      have hj1_le : j + 1 ≤ l := hjl
      have hsmall_j : Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (j : ℝ)) ≤ δ_orb := by
        refine (mul_le_mul_of_nonneg_left ?_ hΔ₀_nn).trans hsmall_l
        apply Real.exp_le_exp.mpr
        have : (j : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hjl.le
        have := mul_le_mul_of_nonneg_left this hχ₀.le
        linarith
      have hΔj := ih j hjl hsmall_j
      have hf_j : norm2 (f_src j) ≤ d_max * Δ₀ +
          4 * A_hi * d_max * C_0 ^ 2 * Δ₀ ^ 2 * Real.exp ((2020 / 1000) * χ₀ * (j : ℝ)) := by
        dsimp [f_src]
        refine (norm2_add_le _ _).trans (add_le_add ?_ ?_)
        · simp only [norm2, normSq2, sq, zero_mul, add_zero, Real.sqrt_mul_self_eq_abs, abs_mul]
          calc |A' - A| * |c_seq j| * |Real.sin (z_s' j).1|
              ≤ Δ₀ * d_max * 1 := by
                have hA_le : |A' - A| ≤ Δ₀ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
                exact mul_le_mul (mul_le_mul hA_le (hc_bd j) (abs_nonneg _) hΔ₀_nn)
                  (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hΔ₀_nn (by linarith))
            _ = d_max * Δ₀ := by ring
        · calc norm2 (sineNonlinR K_s z₀ j (Δz j))
              ≤ (A_hi * d_max) * (norm2 (Δz j)) ^ 2 :=
                norm2_sineNonlinR_le hK_bd (by positivity) z₀ j (Δz j)
            _ ≤ (A_hi * d_max) * (2 * C_0 * Δ₀ * Real.exp ((1010 / 1000) * χ₀ * (j : ℝ))) ^ 2 := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [sq, sq]; exact mul_self_le_mul_self (Real.sqrt_nonneg _) hΔj
            _ = 4 * A_hi * d_max * C_0 ^ 2 * Δ₀ ^ 2 *
                  (Real.exp ((1010 / 1000) * χ₀ * (j : ℝ)) *
                    Real.exp ((1010 / 1000) * χ₀ * (j : ℝ))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
      have hsub_eq : ((l - 1 - j : ℕ) : ℝ) = (l : ℝ) - 1 - (j : ℝ) := by
        have h1 : j ≤ l - 1 := Nat.le_sub_one_of_lt hjl
        have h2 : 1 ≤ l := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le j) hjl)
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
      have hexp_j1 : Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
            (2 / 1000) * χ₀ * ((j + 1 : ℕ) : ℝ)) ≤
          Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(7 / 1000) * χ₀)) ^ (l - 1 - j) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, hsub_eq]
        apply Real.exp_le_exp.mpr
        push_cast
        have h1 : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hj1_le
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have h_lin : (1001 / 1000) * ((l : ℝ) - ((j : ℝ) + 1)) + (2 / 1000) * ((j : ℝ) + 1) ≤
            (1010 / 1000) * (l : ℝ) - (7 / 1000) * ((l : ℝ) - 1 - (j : ℝ)) := by linarith
        have := mul_le_mul_of_nonneg_left h_lin hχ₀.le
        linarith
      have hexp_j2 : Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
            (2 / 1000) * χ₀ * ((j + 1 : ℕ) : ℝ)) *
            Real.exp ((2020 / 1000) * χ₀ * (j : ℝ)) ≤
          Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(7 / 1000) * χ₀)) ^ (l - 1 - j) := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, hsub_eq]
        apply Real.exp_le_exp.mpr
        push_cast
        have h1 : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hj1_le
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have h_lin : (1001 / 1000) * ((l : ℝ) - ((j : ℝ) + 1)) + (2 / 1000) * ((j : ℝ) + 1) +
              (2020 / 1000) * (j : ℝ) ≤
            (2030 / 1000) * (l : ℝ) - (7 / 1000) * ((l : ℝ) - 1 - (j : ℝ)) := by linarith
        have := mul_le_mul_of_nonneg_left h_lin hχ₀.le
        linarith
      calc norm2 (matApp (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (j + 1))) (f_src j))
          ≤ C_T * Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
              (2 / 1000) * χ₀ * ((j + 1 : ℕ) : ℝ)) * norm2 (f_src j) :=
            hT_le hj1_le (f_src j)
        _ ≤ C_T * Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
              (2 / 1000) * χ₀ * ((j + 1 : ℕ) : ℝ)) *
              (d_max * Δ₀ + 4 * A_hi * d_max * C_0 ^ 2 * Δ₀ ^ 2 *
                Real.exp ((2020 / 1000) * χ₀ * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hf_j (by positivity)
        _ = (C_T * d_max * Δ₀) *
              Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
                (2 / 1000) * χ₀ * ((j + 1 : ℕ) : ℝ)) +
            (4 * C_T * A_hi * d_max * C_0 ^ 2 * Δ₀ ^ 2) *
              (Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
                  (2 / 1000) * χ₀ * ((j + 1 : ℕ) : ℝ)) *
                Real.exp ((2020 / 1000) * χ₀ * (j : ℝ))) := by ring
        _ ≤ (C_T * d_max * Δ₀) *
              (Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) *
                (Real.exp (-(7 / 1000) * χ₀)) ^ (l - 1 - j)) +
            (4 * C_T * A_hi * d_max * C_0 ^ 2 * Δ₀ ^ 2) *
              (Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) *
                Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) *
                (Real.exp (-(7 / 1000) * χ₀)) ^ (l - 1 - j)) := add_le_add
            (mul_le_mul_of_nonneg_left hexp_j1 (by positivity))
            (mul_le_mul_of_nonneg_left hexp_j2 (by positivity))
        _ = _ := by ring
    have hgeom_l : ∑ j ∈ Finset.range l, (Real.exp (-(7 / 1000) * χ₀)) ^ (l - 1 - j) ≤ S_g := by
      have hbij : ∑ j ∈ Finset.range l, (Real.exp (-(7 / 1000) * χ₀)) ^ (l - 1 - j) =
          ∑ m ∈ Finset.range l, (Real.exp (-(7 / 1000) * χ₀)) ^ m :=
        Finset.sum_range_reflect (fun m => (Real.exp (-(7 / 1000) * χ₀)) ^ m) l
      rw [hbij]
      dsimp [S_g]
      rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat1]
      exact Summable.sum_le_tsum (Finset.range l)
        (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
        (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat1)
    have hsum_tot : norm2 (∑ j ∈ Finset.range l,
        matApp (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (j + 1))) (f_src j)) ≤
        (C_T * d_max * S_g * Δ₀ + C_2 * Δ₀ ^ 2 * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))) *
          Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) := by
      refine hsum_j.trans ((Finset.sum_le_sum hterm_j).trans ?_)
      rw [← Finset.mul_sum]
      calc ((C_T * d_max * Δ₀ + 4 * C_T * A_hi * d_max * C_0 ^ 2 * Δ₀ ^ 2 *
              Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))) *
            Real.exp ((1010 / 1000) * χ₀ * (l : ℝ))) *
            ∑ j ∈ Finset.range l, (Real.exp (-(7 / 1000) * χ₀)) ^ (l - 1 - j)
          ≤ ((C_T * d_max * Δ₀ + 4 * C_T * A_hi * d_max * C_0 ^ 2 * Δ₀ ^ 2 *
              Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))) *
            Real.exp ((1010 / 1000) * χ₀ * (l : ℝ))) * S_g :=
            mul_le_mul_of_nonneg_left hgeom_l (by positivity)
        _ = _ := by dsimp [C_2]; ring
    have hquad_le : C_2 * Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) ≤ C_0 := by
      have h2 : C_2 * δ_orb ≤ C_0 := by
        have hEq : C_2 * δ_orb = (C_2 * C_0) / (C_2 + 1) := by
          change C_2 * (C_0 / (C_2 + 1)) = _; ring
        rw [hEq, div_le_iff₀ (by linarith)]
        nlinarith
      calc C_2 * Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))
          = C_2 * (Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))) := by ring
        _ ≤ C_2 * δ_orb := mul_le_mul_of_nonneg_left hsmall_l hC2_pos.le
        _ ≤ C_0 := h2
    refine (norm2_add_le _ _).trans ((add_le_add hterm0 hsum_tot).trans ?_)
    have hlin_part : C_T * Δ₀ + C_T * d_max * S_g * Δ₀ = C_0 * Δ₀ := by dsimp [C_0]; ring
    have hq_part : (C_2 * Δ₀ ^ 2 * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))) *
        Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) ≤
        C_0 * Δ₀ * Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) := by
      have hfac : C_2 * Δ₀ ^ 2 * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) =
          (C_2 * Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))) * Δ₀ := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hquad_le hΔ₀_nn) (Real.exp_nonneg _)
    linarith
  -- Now prove the unconditional bound for ALL `l : ℕ`!
  intro l
  by_cases hcase : Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) ≤ δ_orb
  · have hΔl := hsmall_ind l hcase
    have h1 : |(z_s' l).1 - (z_s l).1| ≤ norm2 (Δz l) := by
      dsimp [Δz]; rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg ((z_s' l - z_s l).2)])
    have hsin_lip : |Real.sin (z_s' l).1 - Real.sin (z_s l).1| ≤ |(z_s' l).1 - (z_s l).1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (z_s' l).1 (z_s l).1
    have hcos_lip : |Real.cos (z_s' l).1 - Real.cos (z_s l).1| ≤ |(z_s' l).1 - (z_s l).1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (z_s' l).1 (z_s l).1
    have hexp_le : Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) ≤
        Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) :=
      Real.exp_le_exp.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg l); linarith)
    calc |Real.sin (z_s' l).1 - Real.sin (z_s l).1| + |Real.cos (z_s' l).1 - Real.cos (z_s l).1|
        ≤ 2 * norm2 (Δz l) := by linarith
      _ ≤ 4 * C_0 * Δ₀ * Real.exp ((1010 / 1000) * χ₀ * (l : ℝ)) := by linarith
      _ ≤ 4 * C_0 * Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ C_trig * Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          apply mul_le_mul_of_nonneg_right _ hΔ₀_nn
          dsimp [C_trig]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ_pos]
  · have hgt : δ_orb < Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) := not_le.mp hcase
    have h4 : |Real.sin (z_s' l).1 - Real.sin (z_s l).1| +
        |Real.cos (z_s' l).1 - Real.cos (z_s l).1| ≤ 4 := by
      have hs1 := Real.abs_sin_le_one (z_s' l).1
      have hs2 := Real.abs_sin_le_one (z_s l).1
      have hc1 := Real.abs_cos_le_one (z_s' l).1
      have hc2 := Real.abs_cos_le_one (z_s l).1
      linarith [abs_sub (Real.sin (z_s' l).1) (Real.sin (z_s l).1),
        abs_sub (Real.cos (z_s' l).1) (Real.cos (z_s l).1)]
    calc |Real.sin (z_s' l).1 - Real.sin (z_s l).1| + |Real.cos (z_s' l).1 - Real.cos (z_s l).1|
        ≤ 4 := h4
      _ = (4 / δ_orb) * δ_orb := by field_simp [hδ_pos.ne']
      _ ≤ (4 / δ_orb) * (Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left hgt.le (by positivity)
      _ ≤ C_trig * Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) := by
          have : 0 ≤ C_0 * Δ₀ * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) := by positivity
          dsimp [C_trig]; linarith

/-- Finite-sum Picard approximants (no `tsum`), jointly continuous in `(A, z₀, Y₀, w)` and entire
holomorphic in `w`. -/
noncomputable def picardFin (K_seq : ℤ → ℝ) (z₀ Y₀ : ℝ × ℝ) : ℕ → ℕ → ℂ → ℂ × ℂ
  | 0, _, _ => 0
  | k + 1, l, w =>
    w • toC2 (matApp (sineDerivProd K_seq z₀ l) Y₀) -
      ∑ m ∈ Finset.range (k + 1),
        matAppC (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + m + 1)))
          (sineNonlin K_seq z₀ (l + m) (picardFin K_seq z₀ Y₀ k (l + m) w))

/-- Finite `s`-step complex inverse pullback from date `j + s` down to date `j`. -/
noncomputable def pullbackInvC (K_seq : ℤ → ℝ) (j : ℕ) : ℕ → (ℂ × ℂ) → ℂ × ℂ
  | 0, u => u
  | s + 1, u => pullbackInvC K_seq j s (sineStepInvC K_seq ((j + s : ℕ) : ℤ) u)

lemma pullbackInvC_Γ_C (D : RegularOrbitData) (j s : ℕ) (w : ℂ) :
    pullbackInvC D.K_seq j s (D.Γ_C ((j + s : ℕ) : ℤ) w) = D.Γ_C (j : ℤ) w := by
  induction s with
  | zero => simp [pullbackInvC]
  | succ s ih =>
    simp only [pullbackInvC]
    have hcast : ((j + (s + 1) : ℕ) : ℤ) = ((j + s : ℕ) : ℤ) + 1 := by omega
    rw [hcast, D.Γ_C_step, sineStepInvC_step, ih]

/-- Finite-sum complex curve approximant at date `j ≤ i_cut` obtained by pulling back `picardFin`
from `i_cut` to `j`. -/
noncomputable def gammaFin (K_seq : ℤ → ℝ) (z₀ Y₀ : ℝ × ℝ) (i_cut k j : ℕ) (w : ℂ) : ℂ × ℂ :=
  pullbackInvC K_seq j (i_cut - j)
    (toC2 (sineOrbit K_seq z₀ i_cut) + picardFin K_seq z₀ Y₀ k i_cut w)

noncomputable def posFin (K_seq : ℤ → ℝ) (z₀ Y₀ : ℝ × ℝ) (i_cut k j : ℕ) (t : ℝ) : ℝ × ℝ :=
  re2 (gammaFin K_seq z₀ Y₀ i_cut k j (t : ℂ))

noncomputable def velFin (K_seq : ℤ → ℝ) (z₀ Y₀ : ℝ × ℝ) (i_cut k j : ℕ) (t : ℝ) : ℝ × ℝ :=
  ((k + 1 : ℝ)) •
    re2 (gammaFin K_seq z₀ Y₀ i_cut k j (((t + ((k + 1 : ℝ))⁻¹) : ℝ) : ℂ) -
      gammaFin K_seq z₀ Y₀ i_cut k j (t : ℂ))

lemma differentiable_finset_sum_C2 {s : Finset ℕ} {g : ℕ → ℂ → ℂ × ℂ}
    (hg : ∀ m ∈ s, Differentiable ℂ (g m)) :
    Differentiable ℂ (fun w : ℂ => ∑ m ∈ s, g m w) := by
  induction s using Finset.cons_induction with
  | empty => exact differentiable_const _
  | cons a s ha ihs =>
    have hEq : (fun w : ℂ => ∑ m ∈ Finset.cons a s ha, g m w) =
        fun w : ℂ => g a w + ∑ m ∈ s, g m w := by
      funext w; exact Finset.sum_cons ha
    rw [hEq]
    exact (hg a (Finset.mem_cons_self a s)).add
      (ihs fun m hm => hg m (Finset.mem_cons_of_mem hm))

lemma differentiable_picardFin (K_seq : ℤ → ℝ) (z₀ Y₀ : ℝ × ℝ) (k l : ℕ) :
    Differentiable ℂ (picardFin K_seq z₀ Y₀ k l) := by
  induction k generalizing l with
  | zero => exact differentiable_const _
  | succ k ih =>
    have hlin : Differentiable ℂ (fun w : ℂ => w • toC2 (matApp (sineDerivProd K_seq z₀ l) Y₀)) :=
      differentiable_id.smul_const _
    have hsum : Differentiable ℂ (fun w : ℂ => ∑ m ∈ Finset.range (k + 1),
        matAppC (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + m + 1)))
          (sineNonlin K_seq z₀ (l + m) (picardFin K_seq z₀ Y₀ k (l + m) w))) := by
      refine differentiable_finset_sum_C2 fun m _ => ?_
      have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp (ih (l + m)))
      have hnl : Differentiable ℂ (fun w : ℂ =>
          sineNonlin K_seq z₀ (l + m) (picardFin K_seq z₀ Y₀ k (l + m) w)) :=
        (((differentiable_sinRem _).comp h1).const_mul _).prodMk (differentiable_const 0)
      exact (matAppCLM _).differentiable.comp hnl
    exact hlin.sub hsum

lemma differentiable_gammaFin (K_seq : ℤ → ℝ) (z₀ Y₀ : ℝ × ℝ) (i_cut k j : ℕ) :
    Differentiable ℂ (gammaFin K_seq z₀ Y₀ i_cut k j) := by
  have hpull : ∀ (s : ℕ) {f : ℂ → ℂ × ℂ}, Differentiable ℂ f →
      Differentiable ℂ (fun w => pullbackInvC K_seq j s (f w)) := by
    intro s
    induction s with
    | zero => intro f hf; exact hf
    | succ s ih =>
      intro f hf
      have hinv : Differentiable ℂ (sineStepInvC K_seq ((j + s : ℕ) : ℤ)) := by
        unfold sineStepInvC; fun_prop
      exact ih (hinv.comp hf)
  exact hpull (i_cut - j) ((differentiable_const _).add (differentiable_picardFin K_seq z₀ Y₀ k i_cut))

lemma continuous_sineOrbit_joint (d : SineSchedule) (i₀ : ℤ) (n : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => sineOrbit (scheduleKickSeq p.1 d i₀) p.2 n) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have h1 := continuous_fst.comp ih
    have h2 := continuous_snd.comp ih
    exact (((continuous_const.mul h1).add
      ((continuous_fst.mul continuous_const).mul (Real.continuous_sin.comp h1))).sub h2).prodMk h1

lemma continuous_sineDerivProd_joint (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (a b : Fin 2) :
    Continuous (fun p : ℝ × (ℝ × ℝ) =>
      sineDerivProd (scheduleKickSeq p.1 d i₀) p.2 n a b) := by
  induction n generalizing a b with
  | zero => exact continuous_const
  | succ n ih =>
    have hM : ∀ u v : Fin 2, Continuous (fun p : ℝ × (ℝ × ℝ) =>
        sineDerivMat (scheduleKickSeq p.1 d i₀) n
          (sineOrbit (scheduleKickSeq p.1 d i₀) p.2 n) u v) := by
      intro u v
      have hq := continuous_fst.comp (continuous_sineOrbit_joint d i₀ n)
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨v, rfl⟩ with rfl | rfl
      · exact continuous_const.add ((continuous_fst.mul continuous_const).mul
          (Real.continuous_cos.comp hq))
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    have hEq : (fun p : ℝ × (ℝ × ℝ) => sineDerivProd (scheduleKickSeq p.1 d i₀) p.2 (n + 1) a b) =
        fun p : ℝ × (ℝ × ℝ) =>
          sineDerivMat (scheduleKickSeq p.1 d i₀) n (sineOrbit (scheduleKickSeq p.1 d i₀) p.2 n) a 0 *
            sineDerivProd (scheduleKickSeq p.1 d i₀) p.2 n 0 b +
          sineDerivMat (scheduleKickSeq p.1 d i₀) n (sineOrbit (scheduleKickSeq p.1 d i₀) p.2 n) a 1 *
            sineDerivProd (scheduleKickSeq p.1 d i₀) p.2 n 1 b := by
      funext p; simp [sineDerivProd, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hEq]
    exact ((hM a 0).mul (ih 0 b)).add ((hM a 1).mul (ih 1 b))

lemma continuous_sl2Inv_sineDerivProd_joint (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (a b : Fin 2) :
    Continuous (fun p : ℝ × (ℝ × ℝ) =>
      sl2Inv (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2 n) a b) := by
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · exact continuous_sineDerivProd_joint d i₀ n 1 1
  · exact (continuous_sineDerivProd_joint d i₀ n 0 1).neg
  · exact (continuous_sineDerivProd_joint d i₀ n 1 0).neg
  · exact continuous_sineDerivProd_joint d i₀ n 0 0

lemma continuous_finset_sum_C2 {α : Type*} [TopologicalSpace α] {s : Finset ℕ}
    {g : ℕ → α → ℂ × ℂ} (hg : ∀ m ∈ s, Continuous (g m)) :
    Continuous (fun x : α => ∑ m ∈ s, g m x) := by
  induction s using Finset.cons_induction with
  | empty => exact continuous_const
  | cons a s ha ihs =>
    have hEq : (fun x : α => ∑ m ∈ Finset.cons a s ha, g m x) =
        fun x : α => g a x + ∑ m ∈ s, g m x := by
      funext x; exact Finset.sum_cons ha
    rw [hEq]
    exact (hg a (Finset.mem_cons_self a s)).add
      (ihs fun m hm => hg m (Finset.mem_cons_of_mem hm))

lemma continuous_picardFin_joint (d : SineSchedule) (i₀ : ℤ) (k l : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
      picardFin (scheduleKickSeq p.1 d i₀) p.2.1 p.2.2.1 k l p.2.2.2) := by
  induction k generalizing l with
  | zero => exact continuous_const
  | succ k ih =>
    let pz : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ → ℝ × (ℝ × ℝ) := fun p => (p.1, p.2.1)
    have hpz : Continuous pz := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hY : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ => p.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hw : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ => p.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hYl : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
        toC2 (matApp (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 l) p.2.2.1)) := by
      have hP := fun a b => (continuous_sineDerivProd_joint d i₀ l a b).comp hpz
      have hY1 := continuous_fst.comp hY
      have hY2 := continuous_snd.comp hY
      exact (Complex.continuous_ofReal.comp (((hP 0 0).mul hY1).add ((hP 0 1).mul hY2))).prodMk
        (Complex.continuous_ofReal.comp (((hP 1 0).mul hY1).add ((hP 1 1).mul hY2)))
    have hsum : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
        ∑ m ∈ Finset.range (k + 1),
          matAppC (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 l *
              sl2Inv (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 (l + m + 1)))
            (sineNonlin (scheduleKickSeq p.1 d i₀) p.2.1 (l + m)
              (picardFin (scheduleKickSeq p.1 d i₀) p.2.1 p.2.2.1 k (l + m) p.2.2.2))) := by
      refine continuous_finset_sum_C2 fun m _ => ?_
      have hP1 := fun u v => (continuous_sineDerivProd_joint d i₀ l u v).comp hpz
      have hP2 := fun u v => (continuous_sl2Inv_sineDerivProd_joint d i₀ (l + m + 1) u v).comp hpz
      have hT : ∀ a b : Fin 2, Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
          (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 l *
            sl2Inv (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 (l + m + 1))) a b) := by
        intro a b
        have hEq : (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
            (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 l *
              sl2Inv (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 (l + m + 1))) a b) =
            fun p =>
              sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 l a 0 *
                sl2Inv (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 (l + m + 1)) 0 b +
              sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 l a 1 *
                sl2Inv (sineDerivProd (scheduleKickSeq p.1 d i₀) p.2.1 (l + m + 1)) 1 b := by
          funext p; simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hEq]
        exact ((hP1 a 0).mul (hP2 0 b)).add ((hP1 a 1).mul (hP2 1 b))
      have hq := Complex.continuous_ofReal.comp
        (continuous_fst.comp ((continuous_sineOrbit_joint d i₀ (l + m)).comp hpz))
      have hu := continuous_fst.comp (ih (l + m))
      have hK : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
          (scheduleKickSeq p.1 d i₀ (l + m) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_fst (X := ℝ) (Y := (ℝ × ℝ) × (ℝ × ℝ) × ℂ)).mul
            (continuous_const (y := d.entry (i₀ + ((l + m : ℕ) : ℤ)).natAbs)))
      have hnl1 : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
          (sineNonlin (scheduleKickSeq p.1 d i₀) p.2.1 (l + m)
            (picardFin (scheduleKickSeq p.1 d i₀) p.2.1 p.2.2.1 k (l + m) p.2.2.2)).1) :=
        hK.mul (((Complex.continuous_sin.comp (hq.add hu)).sub
          (Complex.continuous_sin.comp hq)).sub ((Complex.continuous_cos.comp hq).mul hu))
      have hnl2 : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
          (sineNonlin (scheduleKickSeq p.1 d i₀) p.2.1 (l + m)
            (picardFin (scheduleKickSeq p.1 d i₀) p.2.1 p.2.2.1 k (l + m) p.2.2.2)).2) :=
        continuous_const
      exact ((((Complex.continuous_ofReal.comp (hT 0 0)).mul hnl1).add
          ((Complex.continuous_ofReal.comp (hT 0 1)).mul hnl2)).prodMk
        (((Complex.continuous_ofReal.comp (hT 1 0)).mul hnl1).add
          ((Complex.continuous_ofReal.comp (hT 1 1)).mul hnl2)))
    exact (hw.smul hYl).sub hsum

/-- Joint continuity of `(A, z₀, Y₀, w) ↦ gammaFin (scheduleKickSeq A d i₀) z₀ Y₀ i_cut k j w`. -/
lemma continuous_gammaFin_joint (d : SineSchedule) (i₀ : ℤ) (i_cut k j : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
      gammaFin (scheduleKickSeq p.1 d i₀) p.2.1 p.2.2.1 i_cut k j p.2.2.2) := by
  have hpull_cont : ∀ (s : ℕ) {f : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ → ℂ × ℂ},
      Continuous f →
      Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
        pullbackInvC (scheduleKickSeq p.1 d i₀) j s (f p)) := by
    intro s
    induction s with
    | zero => intro f hf; exact hf
    | succ s ih =>
      intro f hf
      refine ih ?_
      have hf1 := continuous_fst.comp hf
      have hf2 := continuous_snd.comp hf
      have hK : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
          (scheduleKickSeq p.1 d i₀ ((j + s : ℕ) : ℤ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_fst (X := ℝ) (Y := (ℝ × ℝ) × (ℝ × ℝ) × ℂ)).mul
            (continuous_const (y := d.entry (i₀ + ((j + s : ℕ) : ℤ)).natAbs)))
      exact hf2.prodMk (((continuous_const.mul hf2).add
        (hK.mul (Complex.continuous_sin.comp hf2))).sub hf1)
  let pz : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ → ℝ × (ℝ × ℝ) := fun p => (p.1, p.2.1)
  have hpz : Continuous pz := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have horb_cut : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℂ =>
      toC2 (sineOrbit (scheduleKickSeq p.1 d i₀) p.2.1 i_cut)) :=
    ((Complex.continuous_ofReal.comp
        (continuous_fst.comp ((continuous_sineOrbit_joint d i₀ i_cut).comp hpz))).prodMk
      (Complex.continuous_ofReal.comp
        (continuous_snd.comp ((continuous_sineOrbit_joint d i₀ i_cut).comp hpz))))
  exact hpull_cont (i_cut - j) (horb_cut.add (continuous_picardFin_joint d i₀ k i_cut))

end SmallParameterStandardMap.Rigidity.R23
