module

public import SmallParameterStandardMap.Rigidity.R23.Core
public import SmallParameterStandardMap.Convergence.R27.Step4a_HolomorphicMontel

@[expose] public section

/-!
# R27 Step 8a1b1a: Complex-Box Chart Definitions, Tail Helper, & Piecewise-Lipschitz Measurability

Provides the shared foundations for the complex-box chart bounds (`Step8a1b1b`, `Step8a1b1c`):
1. `measurable_of_piecewise_lipschitz_factor`: Borel measurability of piecewise Lipschitz factors.
2. `openComplexBox_mem_closedBall_Icc`: covering `openComplexBox R (r_h / 2)` by `closedBall s r_h`.
3. `shearSeriesComplex`, `curvePhiC`, `chartBoxRad`, `chartBoxLip`, `norm_shearStepComplex_le`,
   `real_Q_of_chartBin`.
4. `single_curve_shear_tail_box`: opaque-parameter tail holomorphy & geometric decay bound on
   `ball 0 (R + 2)` for `shearStepComplex - tay4C`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory Filter Set Metric Topology
open scoped BigOperators
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23 SmallParameterStandardMap.R27.Step4

/-! ## 1. Piecewise-Lipschitz measurability & complex box geometry -/

/-- Any `f : α → E` (`CompleteSpace E`, `BorelSpace E`) vanishing outside `⋃ k, A k` and
Lipschitz in a measurable `φ : α → β` on each measurable piece `A k` is Borel measurable. -/
theorem measurable_of_piecewise_lipschitz_factor {α β E : Type*}
    [MeasurableSpace α] [PseudoMetricSpace β] [MeasurableSpace β] [BorelSpace β]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {A : ℕ → Set α} (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂))
    {φ : α → β} (hφ : Measurable φ) {f : α → E}
    (hzero : ∀ a, a ∉ ⋃ k, A k → f a = 0)
    (hlip : ∀ k, ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ A k, ∀ a' ∈ A k, ‖f a' - f a‖ ≤ L * dist (φ a') (φ a)) :
    Measurable f := by
  classical
  have hpiece : ∀ k : ℕ, ∃ h_k : β → E, Measurable h_k ∧ ∀ a ∈ A k, h_k (φ a) = f a := by
    intro k
    obtain ⟨L, hL0, hLk⟩ := hlip k
    let S : Set β := φ '' A k
    let g₀ : β → E := fun y =>
      if hy : y ∈ S then f (Classical.choose hy) else 0
    have hg₀_eq : ∀ a ∈ A k, g₀ (φ a) = f a := fun a ha => by
      have hy : φ a ∈ S := ⟨a, ha, rfl⟩
      simp only [g₀, hy, ↓reduceDIte]
      obtain ⟨ha', hφ'⟩ := Classical.choose_spec hy
      have h0 := hLk a ha (Classical.choose hy) ha'
      rw [hφ', dist_self, mul_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    have hg₀_lip : ∀ y ∈ S, ∀ y' ∈ S, dist (g₀ y') (g₀ y) ≤ L * dist y' y := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
      rw [hg₀_eq a ha, hg₀_eq a' ha', dist_eq_norm]
      exact hLk a ha a' ha'
    have hg₀_uc : UniformContinuousOn g₀ S := by
      rw [Metric.uniformContinuousOn_iff]
      intro ε hε
      refine ⟨ε / (L + 1), by positivity, fun y hy y' hy' hdist => ?_⟩
      calc dist (g₀ y) (g₀ y') ≤ L * dist y y' := hg₀_lip y' hy' y hy
        _ ≤ (L + 1) * dist y y' := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    let g_ext : β → E := fun y => if y ∈ closure S then limUnder (𝓝[S] y) g₀ else 0
    have hg_tend : ∀ y ∈ closure S, Tendsto g₀ (𝓝[S] y) (𝓝 (g_ext y)) := by
      intro y hy
      have hne : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
      have hcau : Cauchy (Filter.map g₀ (𝓝[S] y)) := by
        rw [Metric.cauchy_iff]
        refine ⟨hne.map g₀, fun ε hε => ?_⟩
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hg₀_uc ε hε
        refine ⟨g₀ '' (S ∩ Metric.ball y (δ / 2)), ?_, ?_⟩
        · exact Filter.image_mem_map (inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds y (half_pos hδ))))
        · rintro _ ⟨z₁, ⟨hz₁S, hz₁b⟩, rfl⟩ _ ⟨z₂, ⟨hz₂S, hz₂b⟩, rfl⟩
          refine hδ_uc z₁ hz₁S z₂ hz₂S ?_
          calc dist z₁ z₂ ≤ dist z₁ y + dist y z₂ := dist_triangle z₁ y z₂
            _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hz₁b)
                (by rw [dist_comm]; exact Metric.mem_ball.mp hz₂b)
            _ = δ := by ring
      obtain ⟨l, hl⟩ := CompleteSpace.complete hcau
      have hlim : Tendsto g₀ (𝓝[S] y) (𝓝 (limUnder (𝓝[S] y) g₀)) :=
        tendsto_nhds_limUnder ⟨l, hl⟩
      simpa [g_ext, hy] using hlim
    have hg_cont : ContinuousOn g_ext (closure S) := by
      rw [Metric.continuousOn_iff]
      intro y hy ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hg₀_uc (ε / 3) (by positivity)
      refine ⟨δ / 2, half_pos hδ, fun y' hy' hdist => ?_⟩
      have : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
      have : (𝓝[S] y').NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy'
      have h1 : ∀ᶠ z in 𝓝[S] y, dist (g₀ z) (g_ext y) < ε / 3 ∧ dist z y < δ / 4 :=
        ((hg_tend y hy).eventually (Metric.ball_mem_nhds _ (by positivity))).and
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds y (by positivity)))
      have h2 : ∀ᶠ z' in 𝓝[S] y', dist (g₀ z') (g_ext y') < ε / 3 ∧ dist z' y' < δ / 4 :=
        ((hg_tend y' hy').eventually (Metric.ball_mem_nhds _ (by positivity))).and
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds y' (by positivity)))
      obtain ⟨z, ⟨hz1, hz2⟩, hzS⟩ := (h1.and self_mem_nhdsWithin).exists
      obtain ⟨z', ⟨hz'1, hz'2⟩, hz'S⟩ := (h2.and self_mem_nhdsWithin).exists
      have hzz' : dist z' z < δ := by
        calc dist z' z ≤ dist z' y' + dist y' y + dist y z := dist_triangle4 z' y' y z
          _ < δ / 4 + δ / 2 + δ / 4 := by rw [dist_comm y z]; linarith
          _ = δ := by ring
      have hgg := hδ_uc z' hz'S z hzS hzz'
      calc dist (g_ext y') (g_ext y)
          ≤ dist (g_ext y') (g₀ z') + dist (g₀ z') (g₀ z) + dist (g₀ z) (g_ext y) :=
            dist_triangle4 _ _ _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by rw [dist_comm (g_ext y')]; linarith
        _ = ε := by ring
    have hg_meas : Measurable g_ext := by
      intro U hU
      have hEq : g_ext ⁻¹' U = (closure S ∩ g_ext ⁻¹' U) ∪ ((closure S)ᶜ ∩ { y | (0 : E) ∈ U }) := by
        ext y; by_cases hy : y ∈ closure S <;> simp [g_ext, hy]
      rw [hEq]
      refine MeasurableSet.union ?_ (isClosed_closure.measurableSet.compl.inter (MeasurableSet.const _))
      have hsub : MeasurableSet ((Subtype.val : closure S → β) ⁻¹' (g_ext ⁻¹' U)) :=
        hg_cont.domRestrict.measurable hU
      have himg : (Subtype.val : closure S → β) '' ((Subtype.val : closure S → β) ⁻¹' (g_ext ⁻¹' U)) =
          closure S ∩ g_ext ⁻¹' U := by
        ext y; simp
      rw [← himg]
      exact (MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet).measurableSet_image.mpr hsub
    refine ⟨g_ext, hg_meas, fun a ha => ?_⟩
    have hyS : φ a ∈ S := ⟨a, ha, rfl⟩
    have hy_cl : φ a ∈ closure S := subset_closure hyS
    have hcont_at : Tendsto g₀ (𝓝[S] (φ a)) (𝓝 (g₀ (φ a))) :=
      hg₀_uc.continuousOn.continuousWithinAt hyS
    have : (𝓝[S] (φ a)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
    rw [← hg₀_eq a ha]
    exact tendsto_nhds_unique (hg_tend (φ a) hy_cl) hcont_at
  choose h_k hh_meas hh_eq using hpiece
  intro U hU
  have hEq : f ⁻¹' U = ((⋃ k, A k)ᶜ ∩ { a | (0 : E) ∈ U }) ∪ ⋃ k, (A k ∩ (h_k k ∘ φ) ⁻¹' U) := by
    ext a
    by_cases ha : a ∈ ⋃ k, A k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp ha
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, ha, not_true_eq_false,
        false_and, false_or, mem_iUnion, Function.comp_apply]
      constructor
      · intro hfa; exact ⟨k, hk, by rwa [hh_eq k a hk]⟩
      · rintro ⟨k', hk', hfk'⟩
        have hkk' : k' = k := by
          by_contra hne; exact Set.disjoint_left.mp (hA_disj hne) hk' hk
        subst hkk'; rwa [hh_eq k' a hk'] at hfk'
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, ha, not_false_eq_true,
        true_and, mem_ofPred_eq, mem_iUnion, Function.comp_apply, hzero a ha]
      constructor
      · intro h0; exact Or.inl h0
      · rintro (h0 | ⟨k, hk, _⟩)
        · exact h0
        · exact absurd (mem_iUnion.mpr ⟨k, hk⟩) ha
  rw [hEq]
  exact ((MeasurableSet.iUnion hA_meas).compl.inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun k => (hA_meas k).inter ((hh_meas k).comp hφ hU))

/-- Every `w ∈ openComplexBox R (r_h / 2)` (`0 < R`, `0 < r_h ≤ 1 / 2`) lies in `closedBall (s : ℂ) r_h`
for some `s ∈ Icc (-R) R`, and satisfies `‖w‖ ≤ R + 1`. -/
lemma openComplexBox_mem_closedBall_Icc {R r_h : ℝ} (hR : 0 < R) (hr_pos : 0 < r_h)
    (hr_half : r_h ≤ 1 / 2) {w : ℂ} (hw : w ∈ openComplexBox R (r_h / 2)) :
    (∃ s ∈ Icc (-R) R, w ∈ closedBall (s : ℂ) r_h) ∧ ‖w‖ ≤ R + 1 := by
  let s : ℝ := max (-R) (min R w.re)
  have hs_mem : s ∈ Icc (-R) R := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hre_sub : |w.re - s| ≤ r_h / 2 := by
    have hre_lt := abs_lt.mp hw.1
    rw [abs_le]; dsimp [s]
    by_cases hhi : R ≤ w.re
    · rw [min_eq_left hhi, max_eq_right (by linarith)]; constructor <;> linarith
    · push Not at hhi; rw [min_eq_right hhi.le]
      by_cases hlo : w.re ≤ -R
      · rw [max_eq_left hlo]; constructor <;> linarith
      · push Not at hlo; rw [max_eq_right hlo.le]; constructor <;> linarith
  have hw_ball : w ∈ closedBall (s : ℂ) r_h := by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖w - (s : ℂ)‖
        ≤ |(w - (s : ℂ)).re| + |(w - (s : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |w.re - s| + |w.im| := by simp
      _ ≤ r_h / 2 + r_h / 2 := add_le_add hre_sub hw.2.le
      _ = r_h := by ring
  have hw_norm : ‖w‖ ≤ R + 1 := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ (R + r_h / 2) + r_h / 2 := add_le_add hw.1.le hw.2.le
      _ ≤ R + 1 := by linarith
  exact ⟨⟨s, hs_mem, hw_ball⟩, hw_norm⟩

/-! ## 2. Complex 5-component chart map `curvePhiC`, radius `chartBoxRad`, and constants -/

/-- Complex shear series `∑'_{i ≥ 0} (U_C i w - tay4C (U_C i) w)` for `D : RegularOrbitData`. -/
noncomputable def shearSeriesComplex (B : Matrix (Fin 2) (Fin 2) ℝ) (D : RegularOrbitData)
    (w : ℂ) : ℂ :=
  ∑' i : ℕ,
    (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) w -
     tay4C (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))) w)

/-- The 5-component complex analytic vector `(Γ₁, Γ₂, D₁, D₂, G)` attached to `(B, D)`. -/
noncomputable def curvePhiC (B : Matrix (Fin 2) (Fin 2) ℝ) (D : RegularOrbitData)
    (w : ℂ) : Fin 5 → ℂ :=
  ![ (D.Γ_C 0 w).1, (D.Γ_C 0 w).2,
     (compComplex B (D.Γ_C 0) w).1, (compComplex B (D.Γ_C 0) w).2,
     shearSeriesComplex B D w ]

/-- Positive complex box half-width `r_k` for the `k`-th `R23` chart bin (`headRadius / 2`). -/
noncomputable def chartBoxRad (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) : ℕ → ℝ
  | 0 => 1 / 4
  | idx + 1 =>
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    let χ₀ : ℝ := (code.2.1 : ℝ)
    if 0 < χ₀ then
      let K_B := binKBOf hB_ana hB_det code.1
      let K_f := (code.2.2.1 + 1 : ℝ)
      let A_hi := scaleHi code.1
      let d_max := schedEntryMax d
      let C_q := binCQuad K_B K_f A_hi d_max χ₀
      let i_ref := binCutoffShear K_B K_f A_hi d_max χ₀ R C_q
      let η_Q := ((2 : ℝ) ^ code.2.2.2)⁻¹
      headRadius K_B (A_hi * d_max) i_ref η_Q / 2
    else 1 / 4

lemma chartBoxRad_pos (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (k : ℕ) :
    0 < chartBoxRad d R hB_ana hB_det k := by
  cases k with
  | zero => dsimp [chartBoxRad]; norm_num
  | succ idx =>
    dsimp [chartBoxRad]
    set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    split_ifs with hχ
    · have hKB := (binKBOf_spec hB_ana hB_det code.1).1
      have hAhi := one_le_scaleHi code.1
      have hd1 := one_le_schedEntryMax d
      have hη : (0 : ℝ) < ((2 : ℝ) ^ code.2.2.2)⁻¹ := by positivity
      exact half_pos (headRadius_pos (K_max := scaleHi code.1 * schedEntryMax d) hKB (by positivity) _ hη).1
    · norm_num

/-- Elementary norm bound on a single complex shear step `shearStepComplex`. -/
lemma norm_shearStepComplex_le {B : Matrix (Fin 2) (Fin 2) ℝ} {K_seq : ℤ → ℝ}
    {j : ℤ} {Γ₀ Γ₁ : ℂ → ℂ × ℂ} {w : ℂ} {K_B K_max M_c M_cos : ℝ}
    (hKB : 0 ≤ K_B) (hKm : 0 ≤ K_max) (hMc : 0 ≤ M_c) (hMcos : 0 ≤ M_cos)
    (hBdet : |B.det| ≤ K_B) (hKj : |K_seq j| ≤ K_max)
    (hcos : ‖Complex.cos (Γ₀ w).1‖ ≤ M_cos)
    (hc0 : ‖compComplex B Γ₀ w‖ ≤ M_c) (hc1 : ‖compComplex B Γ₁ w‖ ≤ M_c) :
    ‖shearStepComplex B K_seq j Γ₀ Γ₁ w‖ ≤
      K_B * (2 * M_c * ((3 + K_max * M_cos) * M_c)) := by
  dsimp [shearStepComplex, det2C, sineDerivAppC]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  set c0 := compComplex B Γ₀ w
  set c1 := compComplex B Γ₁ w
  have hc0_1 : ‖c0.1‖ ≤ M_c := (le_max_left _ _).trans hc0
  have hc0_2 : ‖c0.2‖ ≤ M_c := (le_max_right _ _).trans hc0
  have hc1_1 : ‖c1.1‖ ≤ M_c := (le_max_left _ _).trans hc1
  have hc1_2 : ‖c1.2‖ ≤ M_c := (le_max_right _ _).trans hc1
  have happ : ‖(2 + (K_seq j : ℂ) * Complex.cos (Γ₀ w).1) * c0.1 - c0.2‖ ≤
      (3 + K_max * M_cos) * M_c := by
    have hcoeff : ‖(2 : ℂ) + (K_seq j : ℂ) * Complex.cos (Γ₀ w).1‖ ≤ 2 + K_max * M_cos := by
      refine (norm_add_le _ _).trans (add_le_add (by norm_num) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hKj hcos (norm_nonneg _) hKm
    calc ‖(2 + (K_seq j : ℂ) * Complex.cos (Γ₀ w).1) * c0.1 - c0.2‖
        ≤ ‖(2 + (K_seq j : ℂ) * Complex.cos (Γ₀ w).1) * c0.1‖ + ‖c0.2‖ := norm_sub_le _ _
      _ ≤ (2 + K_max * M_cos) * M_c + M_c := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hcoeff hc0_1 (norm_nonneg _) (by positivity)) hc0_2
      _ = (3 + K_max * M_cos) * M_c := by ring
  have hdet : ‖c1.1 * c0.1 - c1.2 * ((2 + (K_seq j : ℂ) * Complex.cos (Γ₀ w).1) * c0.1 - c0.2)‖ ≤
      2 * M_c * ((3 + K_max * M_cos) * M_c) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖c1.1‖ * ‖c0.1‖ ≤ M_c * ((3 + K_max * M_cos) * M_c) := by
      have h1a : M_c ≤ (3 + K_max * M_cos) * M_c := by nlinarith [mul_nonneg hKm hMcos]
      exact (mul_le_mul hc1_1 hc0_1 (norm_nonneg _) hMc).trans (mul_le_mul_of_nonneg_left h1a hMc)
    have h2 : ‖c1.2‖ * ‖(2 + (K_seq j : ℂ) * Complex.cos (Γ₀ w).1) * c0.1 - c0.2‖ ≤
        M_c * ((3 + K_max * M_cos) * M_c) :=
      mul_le_mul hc1_2 happ (norm_nonneg _) hMc
    linarith
  exact mul_le_mul hBdet hdet (norm_nonneg _) hKB

/-- Recovers `η_Q ≤ normSq2 (matApp (B_fam A) (deriv (D.Γ j) s))` on `[-R, R]` (`j ≤ i_ref`)
from `chartBin` membership. -/
lemma real_Q_of_chartBin {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {idx : ℕ} {A : ℝ} (hA : 0 < A) {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : (B_fam A).det * det2 E Y = 1)
    (hbin : (A, i₀, z_lift, E, Y) ∈ chartBin d R hB_ana hB_det idx) :
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    let χ₀ : ℝ := (code.2.1 : ℝ)
    let K_B := binKBOf hB_ana hB_det code.1
    let K_f := (code.2.2.1 + 1 : ℝ)
    let A_hi := scaleHi code.1
    let d_max := schedEntryMax d
    let C_q := binCQuad K_B K_f A_hi d_max χ₀
    let i_ref := binCutoffShear K_B K_f A_hi d_max χ₀ R C_q
    let η_Q := ((2 : ℝ) ^ code.2.2.2)⁻¹
    let D := SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA (hB_det A hA)
      (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
    ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R, η_Q ≤ normSq2 (matApp (B_fam A) (deriv (D.Γ (j : ℤ)) s)) := by
  intro code χ₀ K_B K_f A_hi d_max C_q i_ref η_Q D j hj s hs
  dsimp only [chartBin] at hbin
  rcases hbin with ⟨hχ₀, hA_mem, hEY, hQ_bor⟩
  dsimp only at hA_mem hEY hQ_bor
  obtain ⟨hKB, hKB_pt, _⟩ := binKBOf_spec hB_ana hB_det code.1
  have hKf : 1 ≤ K_f := by dsimp [K_f]; linarith [Nat.cast_nonneg (α := ℝ) code.2.2.1]
  have hAhi : 1 ≤ A_hi := one_le_scaleHi code.1
  have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
  have hχ_lo : (999 / 1000) * χ₀ ≤ χ :=
    regular_exponent_ge_of_decay hKf rfl hreg (fun n => (hEY n).2)
  have hiref_cut : binCutoff K_B K_f A_hi d_max χ₀ R ≤ i_ref :=
    (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.1
  obtain ⟨_, hvel_tend⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift))
    hA hA_mem.2 (hB_det A hA) (hKB_pt A hA_mem).2.1 hχ₀ hχ_lo hKB hKf hAhi hd1 hR
    (fun n => abs_entry_le_schedEntryMax d _) rfl hreg hbr (fun n => (hEY n).1) (fun n => (hEY n).2)
  have hcd : ContDiff ℝ 2 (D.Γ (j : ℤ)) := (D.analytic_Γ (j : ℤ)).contDiff
  have hcont_f : Continuous (fun u : ℝ => normSq2 (matApp (B_fam A) (deriv (D.Γ (j : ℤ)) u))) :=
    (continuous_normSq2_matApp (B_fam A)).comp (hcd.continuous_deriv (by norm_num))
  refine le_on_Icc_of_rat_Ioo (M := R + 1) (by linarith only [hR]) hcont_f (fun q hq => ?_) s
    ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have htend_Q : Tendsto (fun k : ℕ =>
      normSq2 (matApp (safeBFam B_fam A)
        (velFin (scheduleKickSeq A d i₀.val) z_lift Y i_ref k j (q : ℝ))))
      atTop (𝓝 (normSq2 (matApp (B_fam A) (deriv (D.Γ (j : ℤ)) (q : ℝ))))) := by
    rw [safeBFam_of_pos B_fam hA]
    exact ((continuous_normSq2_matApp (B_fam A)).tendsto _).comp
      ((hvel_tend i_ref hiref_cut j hj (q : ℝ) (Ioo_subset_Icc_self hq)).2)
  have hb := hQ_bor j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) q hq
  rwa [borelLimSeq_eq_of_tendsto htend_Q] at hb

/-- Per-chart uniform complex-box norm & Lipschitz bound constant `chartBoxLip k ≥ 0`. -/
noncomputable def chartBoxLip (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) : ℕ → ℝ
  | 0 => 0
  | idx + 1 =>
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    let χ₀ : ℝ := (code.2.1 : ℝ)
    if 0 < χ₀ then
      let K_B := binKBOf hB_ana hB_det code.1
      let K_f := (code.2.2.1 + 1 : ℝ)
      let A_hi := scaleHi code.1
      let d_max := schedEntryMax d
      let K_max := A_hi * d_max
      let C_q := binCQuad K_B K_f A_hi d_max χ₀
      let C_w2 := binCw2All K_max K_f C_q χ₀ (binCutoff K_B K_f A_hi d_max χ₀ R)
      let C_DZ := binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2
      let i_ref := binCutoffShear K_B K_f A_hi d_max χ₀ R C_q
      let η_Q := ((2 : ℝ) ^ code.2.2.2)⁻¹
      let M_pull := pullbackLipConst K_max i_ref
      let M_im := pullbackImBound K_max i_ref
      let r_h := headRadius K_B K_max i_ref η_Q
      let M_c := compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q)
      let M_U_hd := K_B * (2 * M_c * ((3 + K_max * Real.exp M_im) * M_c))
      let η_0 := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
      let M_c0 := compBoundConst K_B (K_f + 90 * C_q) η_0
      let M_U_tl := K_B * (2 * M_c0 * ((3 + K_max * Real.exp 1) * M_c0))
      let C_single : ℝ := (10 + M_pull) + M_c +
        (i_ref : ℝ) * (1 + ∑ k ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ k) * M_U_hd +
        (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹
      let C_dΓ := binCDGammaHead A_hi d_max χ₀ C_DZ i_ref
      let L_c := compLipConst K_B (10 * M_pull) (10 * C_dΓ) ((1 / 4 : ℝ) * η_Q)
      let C_U := shearBilinLipConst K_B K_max d_max M_c L_c (Real.exp M_im) (Real.exp M_im * C_dΓ)
      let C_ΔU0 := shearBilinLipConst K_B K_max d_max M_c0
        (compLipConst K_B (K_f + 90 * C_q) (10 * C_DZ * Real.exp ((30 / 1000) * χ₀)) η_0)
        (Real.exp 1) (Real.exp 1 * (binCTrig K_B K_f A_hi d_max χ₀ + 2 * C_DZ))
      let C_lip : ℝ := C_dΓ + L_c +
        (i_ref : ℝ) * (1 + ∑ k ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ k) * C_U +
        (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹
      max C_single C_lip
    else 0

private lemma chartBoxLip_single_nonneg {K_B K_f A_hi d_max χ₀ R C_q η_Q : ℝ} {i_ref : ℕ}
    (hχ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hR : 0 < R) (hCq : 0 ≤ C_q) (hη : 0 < η_Q) :
    let K_max := A_hi * d_max
    let M_pull := pullbackLipConst K_max i_ref
    let M_im := pullbackImBound K_max i_ref
    let r_h := headRadius K_B K_max i_ref η_Q
    let M_c := compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q)
    let M_U_hd := K_B * (2 * M_c * ((3 + K_max * Real.exp M_im) * M_c))
    let η_0 := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
    let M_c0 := compBoundConst K_B (K_f + 90 * C_q) η_0
    let M_U_tl := K_B * (2 * M_c0 * ((3 + K_max * Real.exp 1) * M_c0))
    0 ≤ (10 + M_pull) + M_c +
      (i_ref : ℝ) * (1 + ∑ k ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ k) * M_U_hd +
      (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ := by
  intro K_max M_pull M_im r_h M_c M_U_hd η_0 M_c0 M_U_tl
  have hKm : 0 ≤ K_max := by dsimp [K_max]; positivity
  have hMp : 1 ≤ M_pull := pullbackLipConst_ge_one hKm i_ref
  have hrh : 0 < r_h := (headRadius_pos hKB hKm i_ref hη).1
  have hMc : 0 ≤ M_c := compBoundConst_nonneg (by linarith) (by positivity) (by positivity)
  have hη0 : 0 < η_0 := by dsimp [η_0]; positivity
  have hMc0 : 0 ≤ M_c0 := compBoundConst_nonneg (by linarith) (by positivity) hη0
  have hsub : 0 < 1 - Real.exp (-(1994 / 1000) * χ₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsum : 0 ≤ ∑ k ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ k :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (by positivity) _
  have h1 : 0 ≤ M_U_hd := by dsimp [M_U_hd]; positivity
  have h2 : 0 ≤ M_U_tl := by dsimp [M_U_tl]; positivity
  positivity

lemma chartBoxLip_nonneg (d : SineSchedule) {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (k : ℕ) :
    0 ≤ chartBoxLip d R hB_ana hB_det k := by
  cases k with
  | zero => exact le_rfl
  | succ idx =>
    dsimp [chartBoxLip]
    set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    split_ifs with hχ
    · have hKB := (binKBOf_spec hB_ana hB_det code.1).1
      have hAhi := one_le_scaleHi code.1
      have hd1 := one_le_schedEntryMax d
      have hKf : 1 ≤ (code.2.2.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) code.2.2.1]
      have hη : (0 : ℝ) < ((2 : ℝ) ^ code.2.2.2)⁻¹ := by positivity
      have hCq := binCQuad_nonneg hχ hKB hKf hAhi hd1
      exact le_trans (chartBoxLip_single_nonneg hχ hKB hKf hAhi hd1 hR hCq hη) (le_max_left _ _)
    · exact le_rfl

/-! ## 3. Opaque-parameter tail holomorphy & geometric decay helper -/

/-- For opaque bin parameters `(K_B, K_f, A_hi, d_max, χ₀, R, C_q)` and any `i ≥ binCutoffShear`,
`U_C i - tay4C (U_C i)` is holomorphic on `ball 0 (R + 2)` and decays geometrically as
`exp (-1.994 * χ₀ * i)` for `‖w‖ ≤ R + 1`. -/
lemma single_curve_shear_tail_box (D : RegularOrbitData)
    {B : Matrix (Fin 2) (Fin 2) ℝ} {K_B K_f A_hi d_max χ₀ R C_q : ℝ} {i : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hR : 0 < R) (hCq : 0 ≤ C_q)
    (hi : binCutoffShear K_B K_f A_hi d_max χ₀ R C_q ≤ i)
    (hBdet : |B.det| ≤ K_B) (hd₀ : D.d₀ = B.det)
    (hB_hi : ∀ v : ℂ × ℂ, ‖matAppC B v‖ ≤ K_B * ‖v‖)
    (hBi_hi : ∀ v : ℂ × ℂ, ‖matAppC B⁻¹ v‖ ≤ K_B * ‖v‖)
    (hB_lo : ∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp B y))
    (hKi : |D.K_seq (i : ℤ)| ≤ A_hi * d_max)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hZ_1 : ∀ j ≥ binCutoff K_B K_f A_hi d_max χ₀ R,
      ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)‖ ≤ 1 ∧
        ‖(D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)) -
            w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ j) D.Y)‖ ≤
          C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ))) :
    let U := shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))
    let η_0 := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
    let M_c0 := compBoundConst K_B (K_f + 90 * C_q) η_0
    let M_U_tl := K_B * (2 * M_c0 * ((3 + (A_hi * d_max) * Real.exp 1) * M_c0))
    DifferentiableOn ℂ (fun w => U w - tay4C U w) (ball (0 : ℂ) (R + 2)) ∧
    ∀ w ∈ ball (0 : ℂ) (R + 2), ‖w‖ ≤ R + 1 →
      ‖U w - tay4C U w‖ ≤
        (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ)) := by
  intro U η_0 M_c0 M_U_tl
  set R_i := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
  have hRi_pos : 0 < R_i := Real.exp_pos _
  have hKm_nn : 0 ≤ A_hi * d_max := by positivity
  have hη0_pos : 0 < η_0 := by dsimp [η_0]; positivity
  have hMc0_nn : 0 ≤ M_c0 := compBoundConst_nonneg (by linarith) (by positivity) hη0_pos
  have hMU_tl_nn : 0 ≤ M_U_tl := by dsimp [M_U_tl]; positivity
  have hi_cut : binCutoff K_B K_f A_hi d_max χ₀ R ≤ i :=
    le_trans (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.1 hi
  have hR3_i : R + 3 ≤ R_i := (binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR hi_cut).1
  have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
  have hdate : ∀ j : ℕ, i ≤ j → j ≤ i + 1 → ∀ w ∈ closedBall (0 : ℂ) (2 * R_i),
      ‖compComplex B (D.Γ_C (j : ℤ)) w‖ ≤ M_c0 * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) ∧
      qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 ∧ ‖Complex.cos (D.Γ_C (j : ℤ) w).1‖ ≤ Real.exp 1 := by
    intro j hji hj1 w hw
    have hij_ge : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hji
    have hij_le : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hj1
    have hRi_Rj : R_i ≤ Real.exp ((800 / 1000) * χ₀ * (j : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hij_ge (by positivity))
    have hq := single_curve_tail_quad_lower D hχ₀ hKB hKf hAhi hd1 hR hCq (le_trans hi hji)
      (hd₀ ▸ hBdet) hB_hi hB_lo hE hY (hZ_1 j (le_trans hi_cut hji))
      (closedBall_subset_closedBall (by linarith) hw)
    have hv_le : ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ (K_f + 90 * C_q) * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) :=
      hq.1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hij_ge hχ₀.le])) (by positivity))
    have hq_ge : η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ := by
      refine le_trans ?_ hq.2.1
      dsimp [η_0]; rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hij_le hχ₀.le])) (by positivity)
    have hc_bd := norm_vecCompC_le (by linarith) (by positivity) (by positivity) hv_le hB_hi hBi_hi hq_ge
    have hMc_sc : compBoundConst K_B ((K_f + 90 * C_q) * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)))
        (η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) = M_c0 * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) :=
      (comp_and_shear_exp_scale (K_B := K_B) (K_max := A_hi * d_max) (d_max := d_max)
        (M_v0 := K_f + 90 * C_q) (C_dv0 := 1) (η_0 := η_0) (C_dcos0 := 1)
        hKB hKm_nn (by linarith) (by positivity) zero_le_one hη0_pos zero_le_one hχ₀ i).2.2.1
    exact ⟨hMc_sc ▸ hc_bd, hq.2.2.1, hq.2.2.2⟩
  have hhol_2Ri : DifferentiableOn ℂ U (ball (0 : ℂ) (2 * R_i)) :=
    (shearStepComplex_holo B D.K_seq (i : ℤ) (D.differentiable_Γ_C _) (D.differentiable_Γ_C _)
      (fun w hw => (hdate i le_rfl (Nat.le_succ i) w (ball_subset_closedBall hw)).2.1)
      (fun w hw => by rw [← hcast1]; exact (hdate (i + 1) (Nat.le_succ i) le_rfl w (ball_subset_closedBall hw)).2.1)).2.2
  have hbd_2Ri : ∀ w ∈ ball (0 : ℂ) (2 * R_i), ‖U w‖ ≤ M_U_tl * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) := by
    intro w hw
    have h0 := hdate i le_rfl (Nat.le_succ i) w (ball_subset_closedBall hw)
    have h1 := hdate (i + 1) (Nat.le_succ i) le_rfl w (ball_subset_closedBall hw); rw [hcast1] at h1
    refine (norm_shearStepComplex_le (by linarith) hKm_nn (by positivity) (Real.exp_nonneg 1)
      hBdet hKi h0.2.2 h0.1 h1.1).trans (le_of_eq ?_)
    dsimp [M_U_tl]
    have : Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) =
        Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← this]; ring
  have htay_diff : DifferentiableOn ℂ (tay4C U) (ball (0 : ℂ) (R + 2)) :=
    (Differentiable.fun_sum fun m _ =>
      (differentiable_const _).mul (differentiable_id.pow m)).differentiableOn
  refine ⟨(hhol_2Ri.mono (ball_subset_ball (by linarith))).sub htay_diff, fun w _ hw_norm => ?_⟩
  have hw_half : w ∈ ball (0 : ℂ) ((2 * R_i) / 2) := by rw [mem_ball, dist_zero_right]; linarith
  have hrem := norm_sub_tay4C_le (by positivity : 0 < 2 * R_i) (by positivity) hhol_2Ri hbd_2Ri hw_half
  have hq5 : (‖w‖ / (2 * R_i)) ^ 5 ≤ ((R + 1) / 2) ^ 5 * Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ)) := by
    calc (‖w‖ / (2 * R_i)) ^ 5
        ≤ ((R + 1) / (2 * R_i)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw_norm (by positivity)) 5
      _ = ((R + 1) / 2) ^ 5 * (R_i ^ 5)⁻¹ := by rw [div_pow, mul_pow, div_pow]; ring
      _ = _ := by
          congr 1; rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  refine hrem.trans ((mul_le_mul_of_nonneg_left hq5 (by positivity)).trans (le_of_eq ?_))
  have hexp : Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) * Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ)) =
      Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]; ring

end SmallParameterStandardMap.R27.Step8
