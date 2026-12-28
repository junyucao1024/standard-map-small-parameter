module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a1_SingleBlockEst

@[expose] public section

/-!
# `R18` Step 7b1a1b: Complex Jacobian Determinant One on `HasScaleTransferDisks`

Constructs the full-measure measurable subset `denseGoodCarrier SD ⊆ F.goodCarrier k` of points
whose `(phaseLift, energy)` chart coordinates are Lebesgue support points of `goodCarrier k`, and
proves:
1. `(F.sec k).prob (denseGoodCarrier SD) = 1`, hence `SL.ν`-a.e. every two-sided lift orbit stays
   inside `denseGoodCarrier SD`.
2. For every `z ∈ denseGoodCarrier SD`, the complex one-step germ `germFwd` satisfies
   `(cLinMat (fderiv ℂ germFwd ζ)).det = 1` on the entire disk `cBall (stepBound z)⁻¹`.
3. Consequently, along any `denseGoodCarrier SD` orbit, every `HasScaleTransferDisks` witness
   `(Φ, DΦ)` has `(DΦ i ζ).det = 1` for all `i ∈ [t₁, t₂]` and all `ζ ∈ U_disk`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Support-Point Density & 2D Complex Identity Theorem from Positive-Measure Real Zeros -/

/-- For any measurable `S : Set (ℝ × ℝ)`, the set of points in `S` with positive `volume` in every
open ball around them is measurable and has full measure inside `S`. -/
private lemma measurableSet_and_volume_diff_support_zero {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    let S_supp : Set (ℝ × ℝ) := S ∩ { p | ∀ r : ℝ, 0 < r → 0 < volume (ball p r ∩ S) }
    MeasurableSet S_supp ∧ volume (S \ S_supp) = 0 := by
  intro S_supp
  let qBall (q : ℚ × ℚ) (n : ℕ) : Set (ℝ × ℝ) :=
    ball ((q.1 : ℝ), (q.2 : ℝ)) ((n + 1 : ℝ)⁻¹)
  let badIdx : Set ((ℚ × ℚ) × ℕ) := { idx | volume (qBall idx.1 idx.2 ∩ S) = 0 }
  let U_bad : Set (ℝ × ℝ) := ⋃ idx ∈ badIdx, qBall idx.1 idx.2
  have hU_open : IsOpen U_bad := isOpen_biUnion fun _ _ => isOpen_ball
  have hS_supp_eq : S_supp = S \ U_bad := by
    ext p; simp only [S_supp, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, U_bad, mem_iUnion, badIdx]
    constructor
    · rintro ⟨hpS, hpos⟩; refine ⟨hpS, ?_⟩
      rintro ⟨⟨q, n⟩, hvol0, hpB⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_ball p hpB
      have h0 : volume (ball p r ∩ S) = 0 :=
        measure_mono_null (inter_subset_inter_left S hr_sub) hvol0
      exact (hpos r hr_pos).ne' h0
    · rintro ⟨hpS, hnot⟩; refine ⟨hpS, fun r hr_pos => ?_⟩
      by_contra hle; push Not at hle
      have h0 : volume (ball p r ∩ S) = 0 := nonpos_iff_eq_zero.mp hle
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hrad_lt : 2 * (n + 1 : ℝ)⁻¹ < r := by
        rw [mul_inv_lt_iff₀ hn_pos]
        have h1 : 2 < r * (n : ℝ) := by rwa [div_lt_iff₀ hr_pos, mul_comm] at hn
        have h2 : (n : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_self n
        nlinarith
      obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show p.1 - (n + 1 : ℝ)⁻¹ < p.1 + (n + 1 : ℝ)⁻¹ by
        have : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr hn_pos; linarith)
      obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show p.2 - (n + 1 : ℝ)⁻¹ < p.2 + (n + 1 : ℝ)⁻¹ by
        have : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr hn_pos; linarith)
      have hpq : p ∈ qBall (q₁, q₂) n := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hsub : qBall (q₁, q₂) n ⊆ ball p r := fun x hx => by
        rw [mem_ball] at hx hpq ⊢
        calc dist x p ≤ dist x ((q₁ : ℝ), (q₂ : ℝ)) + dist ((q₁ : ℝ), (q₂ : ℝ)) p := dist_triangle _ _ _
          _ = dist x ((q₁ : ℝ), (q₂ : ℝ)) + dist p ((q₁ : ℝ), (q₂ : ℝ)) := by rw [dist_comm p]
          _ < (n + 1 : ℝ)⁻¹ + (n + 1 : ℝ)⁻¹ := add_lt_add hx hpq
          _ = 2 * (n + 1 : ℝ)⁻¹ := by ring
          _ < r := hrad_lt
      exact hnot ⟨((q₁, q₂), n), measure_mono_null (inter_subset_inter_left S hsub) h0, hpq⟩
  refine ⟨by rw [hS_supp_eq]; exact hS.diff hU_open.measurableSet, ?_⟩
  rw [hS_supp_eq, show S \ (S \ U_bad) = U_bad ∩ S by ext x; simp [and_comm]]
  have hunion : U_bad ∩ S = ⋃ idx ∈ badIdx, (qBall idx.1 idx.2 ∩ S) := by
    ext x; simp only [U_bad, mem_inter_iff, mem_iUnion]; tauto
  rw [hunion]
  exact (measure_biUnion_null_iff (to_countable badIdx)).mpr fun idx hidx => hidx

/-- 1D complex identity theorem from a positive-Lebesgue-measure real zero set. -/
private lemma eq_zero_on_ball_of_pos_volume_real_zeros {g : ℂ → ℂ} {R δ : ℝ}
    (_hδ : 0 < δ) (hδR : δ < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    {E : Set ℝ} (hE_sub : E ⊆ Ioo (-δ) δ) (hE_pos : 0 < volume E)
    (hE_zero : ∀ x ∈ E, g (x : ℂ) = 0) :
    ∀ z ∈ ball (0 : ℂ) R, g z = 0 := by
  have hE_inf : E.Infinite := fun hfin => hE_pos.ne' (hfin.measure_zero volume)
  let emb := hE_inf.natEmbedding
  have hmem : ∀ n : ℕ, (emb n : ℝ) ∈ Icc (-δ) δ := fun n =>
    Ioo_subset_Icc_self (hE_sub (emb n).2)
  obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hmem
  have hx₀_ball : (x₀ : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx₀_mem.1], by linarith [hx₀_mem.2]⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff] at hU
    obtain ⟨ε, hε_pos, hε_sub⟩ := hU
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_tend) ε hε_pos
    have hneq : (emb (φ N) : ℝ) ≠ x₀ ∨ (emb (φ (N + 1)) : ℝ) ≠ x₀ := by
      by_contra hboth; push Not at hboth
      have hinj : emb (φ N) = emb (φ (N + 1)) := Subtype.ext (hboth.1.trans hboth.2.symm)
      exact (Nat.lt_succ_self N).ne (hφ_mono.injective (emb.injective hinj))
    rcases hneq with hne | hne
    · refine ⟨((emb (φ N) : ℝ) : ℂ), hε_sub ⟨?_, fun heq => hne (Complex.ofReal_injective heq)⟩,
        hE_zero _ (emb (φ N)).2⟩
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
      exact hN N le_rfl
    · refine ⟨((emb (φ (N + 1)) : ℝ) : ℂ), hε_sub ⟨?_, fun heq => hne (Complex.ofReal_injective heq)⟩,
        hE_zero _ (emb (φ (N + 1))).2⟩
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
      exact hN (N + 1) (Nat.le_succ N)
  have hana : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  exact fun z hz => hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball 0 R).isPreconnected hx₀_ball hfreq hz

/-- 2D complex identity theorem on `cBall ρ` from a positive-2D-measure real zero set inside
`ball 0 δ` (`0 < δ ≤ ρ / 4`). -/
private lemma eq_zero_on_cBall_of_pos_volume_real_zeros {F : ℂ × ℂ → ℂ} {ρ δ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ / 4) (hF : DifferentiableOn ℂ F (cBall ρ))
    {A : Set (ℝ × ℝ)} (hA_m : MeasurableSet A) (hA_sub : A ⊆ Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
    (hA_pos : 0 < volume A) (hA_zero : ∀ p ∈ A, F ((p.1 : ℂ), (p.2 : ℂ)) = 0) :
    ∀ ζ ∈ cBall ρ, F ζ = 0 := by
  have hρ_pos : 0 < ρ := by linarith
  have hslice_pos : 0 < volume { u : ℝ | 0 < volume (Prod.mk u ⁻¹' A) } := by
    by_contra hle; push Not at hle
    have h0 : volume { u : ℝ | 0 < volume (Prod.mk u ⁻¹' A) } = 0 := nonpos_iff_eq_zero.mp hle
    have hae : ∀ᵐ u ∂(volume : Measure ℝ), volume (Prod.mk u ⁻¹' A) = 0 := by
      rw [ae_iff]
      exact measure_mono_null (fun u hu => pos_iff_ne_zero.mpr hu) h0
    have hA0 : volume A = 0 := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hA_m,
        lintegral_congr_ae hae, lintegral_zero]
    exact hA_pos.ne' hA0
  let E₁ : Set ℝ := { u : ℝ | u ∈ Ioo (-δ) δ ∧ 0 < volume (Prod.mk u ⁻¹' A) }
  have hE₁_eq : E₁ = { u : ℝ | 0 < volume (Prod.mk u ⁻¹' A) } := by
    ext u; simp only [E₁, mem_ofPred_eq, and_iff_right_iff_imp]
    intro hpos
    by_contra hnot
    have hemp : Prod.mk u ⁻¹' A = ∅ := by
      ext v; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hmem; exact hnot (hA_sub hmem).1
    rw [hemp, measure_empty] at hpos; exact lt_irrefl 0 hpos
  have hE₁_pos : 0 < volume E₁ := hE₁_eq ▸ hslice_pos
  have h1 : ∀ u ∈ E₁, ∀ v ∈ Ioo (-δ) δ, F ((u : ℂ), (v : ℂ)) = 0 := fun u hu v hv => by
    have hsub_u : Prod.mk u ⁻¹' A ⊆ Ioo (-δ) δ := fun y hy => (hA_sub hy).2
    have hdiff_u : DifferentiableOn ℂ (fun w : ℂ => F ((u : ℂ), w)) (ball 0 (ρ / 2)) := by
      refine hF.comp ((differentiable_const (u : ℂ)).prodMk differentiable_id).differentiableOn fun w hw => ?_
      rw [mem_cBall_iff hρ_pos]; rw [mem_ball, dist_zero_right] at hw
      have hu_lt : ‖(u : ℂ)‖ < ρ / 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
      unfold cNorm cNormSq
      rw [Real.sqrt_lt' hρ_pos]
      nlinarith [norm_nonneg (u : ℂ), norm_nonneg w]
    have hv_ball : (v : ℂ) ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact eq_zero_on_ball_of_pos_volume_real_zeros hδ (by linarith) hdiff_u hsub_u hu.2
      (fun y hy => hA_zero (u, y) hy) (v : ℂ) hv_ball
  have h2 : ∀ u v : ℝ, u ^ 2 + v ^ 2 < δ ^ 2 → F ((u : ℂ), (v : ℂ)) = 0 := fun u v huv => by
    have hu_in : u ∈ Ioo (-δ) δ := by
      rw [mem_Ioo]; have : |u| < δ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hδ.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg u) (by nlinarith [sq_nonneg v])
      exact abs_lt.mp this
    have hv_in : v ∈ Ioo (-δ) δ := by
      rw [mem_Ioo]; have : |v| < δ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hδ.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg v) (by nlinarith [sq_nonneg u])
      exact abs_lt.mp this
    have hdiff_v : DifferentiableOn ℂ (fun w : ℂ => F (w, (v : ℂ))) (ball 0 (ρ / 2)) := by
      refine hF.comp (differentiable_id.prodMk (differentiable_const (v : ℂ))).differentiableOn fun w hw => ?_
      rw [mem_cBall_iff hρ_pos]; rw [mem_ball, dist_zero_right] at hw
      have hv_lt : ‖(v : ℂ)‖ < ρ / 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hv_in.1], by linarith [hv_in.2]⟩
      unfold cNorm cNormSq; rw [Real.sqrt_lt' hρ_pos]; nlinarith [norm_nonneg w, norm_nonneg (v : ℂ)]
    have hu_ball : (u : ℂ) ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
    exact eq_zero_on_ball_of_pos_volume_real_zeros hδ (by linarith) hdiff_v (fun x (hx : x ∈ E₁) => hx.1) hE₁_pos
      (fun x hx => h1 x hx v hv_in) (u : ℂ) hu_ball
  exact eqOn_cBall_of_real hδ (by linarith) hF (differentiableOn_const 0) h2

/-! ## 2. Full-Measure `denseGoodCarrier` & Complex Jacobian `det = 1` -/

/-- Chart-level good points on sheet `i : Bool`. -/
def chartGoodSet {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (i : Bool) : Set (ℝ × ℝ) :=
  { p | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k + M₀ ∧ SD.emb i p ∈ F.goodCarrier k }

/-- Support-point refinement of `F.goodCarrier k` in `(phaseLift, energy)` coordinates. -/
def denseGoodCarrier {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) : Set Torus :=
  F.goodCarrier k ∩ { z | ∀ r : ℝ, 0 < r →
    0 < volume (ball (F.phaseLift k z, (F.sec k).energy z) r ∩ chartGoodSet SD ((F.sec k).sheet z)) }

lemma denseGoodCarrier_subset {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) :
    denseGoodCarrier SD ⊆ F.goodCarrier k := inter_subset_left

lemma measurableSet_and_prob_denseGoodCarrier {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) :
    MeasurableSet (denseGoodCarrier SD) ∧ (F.sec k).prob (denseGoodCarrier SD) = 1 := by
  have hcg_m : ∀ i : Bool, MeasurableSet (chartGoodSet SD i) := fun i =>
    (measurableSet_Ico.preimage measurable_fst).inter
      (((measurableSet_lt (continuous_abs.measurable.comp measurable_snd) measurable_const)).inter
        ((SD.emb_meas i) (F.measurable_goodCarrier k)))
  have hsupp : ∀ i : Bool,
      MeasurableSet (chartGoodSet SD i ∩ { p | ∀ r : ℝ, 0 < r → 0 < volume (ball p r ∩ chartGoodSet SD i) }) ∧
      volume (chartGoodSet SD i \ (chartGoodSet SD i ∩ { p | ∀ r : ℝ, 0 < r → 0 < volume (ball p r ∩ chartGoodSet SD i) })) = 0 :=
    fun i => measurableSet_and_volume_diff_support_zero (hcg_m i)
  let coord : Torus → ℝ × ℝ := fun z => (F.phaseLift k z, (F.sec k).energy z)
  have hcoord_m : Measurable coord :=
    (F.measurable_phaseLift k).prodMk (F.sec k).measurable_energy
  have hmeas : MeasurableSet (denseGoodCarrier SD) := by
    have heq : denseGoodCarrier SD =
        (F.goodCarrier k ∩ { z | (F.sec k).sheet z = true } ∩
          coord ⁻¹' (chartGoodSet SD true ∩ { p | ∀ r : ℝ, 0 < r → 0 < volume (ball p r ∩ chartGoodSet SD true) })) ∪
        (F.goodCarrier k ∩ { z | (F.sec k).sheet z = false } ∩
          coord ⁻¹' (chartGoodSet SD false ∩ { p | ∀ r : ℝ, 0 < r → 0 < volume (ball p r ∩ chartGoodSet SD false) })) := by
      ext z; simp only [denseGoodCarrier, coord, mem_union, mem_inter_iff, mem_preimage, mem_ofPred_eq, chartGoodSet]
      cases hs : (F.sec k).sheet z
      · simp only [Bool.false_eq_true, and_false, false_and, and_true, false_or]
        constructor
        · rintro ⟨hzg, hd⟩
          have heg := SD.emb_good z hzg; rw [hs] at heg
          exact ⟨hzg, ⟨⟨F.phaseLift_mem k z, heg.1, heg.2.symm ▸ hzg⟩, hd⟩⟩
        · rintro ⟨hzg, ⟨_, hd⟩⟩; exact ⟨hzg, hd⟩
      · simp only [Bool.true_eq_false, and_false, false_and, and_true, or_false]
        constructor
        · rintro ⟨hzg, hd⟩
          have heg := SD.emb_good z hzg; rw [hs] at heg
          exact ⟨hzg, ⟨⟨F.phaseLift_mem k z, heg.1, heg.2.symm ▸ hzg⟩, hd⟩⟩
        · rintro ⟨hzg, ⟨_, hd⟩⟩; exact ⟨hzg, hd⟩
    rw [heq]
    exact (((F.measurable_goodCarrier k).inter ((F.sec k).measurable_sheet (measurableSet_singleton true))).inter
        (hcoord_m (hsupp true).1)).union
      (((F.measurable_goodCarrier k).inter ((F.sec k).measurable_sheet (measurableSet_singleton false))).inter
        (hcoord_m (hsupp false).1))
  refine ⟨hmeas, ?_⟩
  have hdiff_sub : F.goodCarrier k \ denseGoodCarrier SD ⊆ (F.sec k).carrier :=
    Set.sdiff_subset.trans (F.goodCarrier_subset k)
  have hdiff_area : SmallParameterStandardMap.area (F.goodCarrier k \ denseGoodCarrier SD) = 0 := by
    have hsplit : F.goodCarrier k \ denseGoodCarrier SD =
        ((F.goodCarrier k \ denseGoodCarrier SD) ∩ { z | (F.sec k).sheet z = true }) ∪
        ((F.goodCarrier k \ denseGoodCarrier SD) ∩ { z | (F.sec k).sheet z = false }) := by
      ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      cases (F.sec k).sheet z <;> simp
    have hpart : ∀ i : Bool, SmallParameterStandardMap.area ((F.goodCarrier k \ denseGoodCarrier SD) ∩ { z | (F.sec k).sheet z = i }) = 0 := fun i => by
      rw [SD.area_chart _ ((F.measurable_goodCarrier k).diff hmeas) hdiff_sub i]
      have hsub_p : { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k + M₀ ∧
            SD.emb i p ∈ F.goodCarrier k \ denseGoodCarrier SD } ⊆
          chartGoodSet SD i \ (chartGoodSet SD i ∩ { p | ∀ r : ℝ, 0 < r → 0 < volume (ball p r ∩ chartGoodSet SD i) }) := by
        rintro p ⟨hp1, hp2, hzg, hnot⟩
        refine ⟨⟨hp1, hp2, hzg⟩, fun h => hnot ⟨hzg, ?_⟩⟩
        have heg := SD.emb_good (SD.emb i p) hzg
        have hlt2C : ∀ w : ℝ, |w| < C / h_mult k + M₀ → |w| < 2 * C / h_mult k := fun w hw => by
          have h1 : M₀ < C / h_mult k := by
            have := SD.hh_small_chart; have := SD.hh_pos; rw [lt_div_iff₀ SD.hh_pos]; nlinarith [SD.hC_pos, SD.hM₀_nn]
          linarith [show 2 * C / h_mult k = C / h_mult k + C / h_mult k by ring]
        have hinj := SD.emb_inj
          (show ((F.sec k).sheet (SD.emb i p), (F.phaseLift k (SD.emb i p), (F.sec k).energy (SD.emb i p))) ∈
            { q : Bool × ℝ × ℝ | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |q.2.2| < 2 * C / h_mult k } from
            ⟨F.phaseLift_mem k _, hlt2C _ heg.1⟩)
          (show (i, p) ∈ { q : Bool × ℝ × ℝ | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |q.2.2| < 2 * C / h_mult k } from
            ⟨hp1, hlt2C _ hp2⟩)
          heg.2
        have hsh : (F.sec k).sheet (SD.emb i p) = i := congrArg Prod.fst hinj
        have hco : (F.phaseLift k (SD.emb i p), (F.sec k).energy (SD.emb i p)) = p := congrArg Prod.snd hinj
        change ∀ r : ℝ, 0 < r → 0 < volume (ball (F.phaseLift k (SD.emb i p), (F.sec k).energy (SD.emb i p)) r ∩
          chartGoodSet SD ((F.sec k).sheet (SD.emb i p)))
        rw [hsh, hco]; exact h.2
      rw [measure_mono_null hsub_p (hsupp i).2, mul_zero]
    rw [hsplit]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hpart true, hpart false, add_zero]))
  have hdiff_prob : (F.sec k).prob (F.goodCarrier k \ denseGoodCarrier SD) = 0 := by
    rw [ReturnSection.prob, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply ((F.measurable_goodCarrier k).diff hmeas),
      inter_eq_left.mpr hdiff_sub, hdiff_area, mul_zero]
  have hadd := measure_inter_add_sdiff (F.goodCarrier k) hmeas (μ := (F.sec k).prob)
  rw [inter_eq_right.mpr (denseGoodCarrier_subset SD), hdiff_prob, add_zero, SD.prob_goodCarrier] at hadd
  exact hadd

/-- For every `z ∈ denseGoodCarrier SD`, the complex Jacobian of `germFwd` has `det = 1` on the
entire disk `cBall ((F.sec k).stepBound z)⁻¹`. -/
lemma denseGood_germFwd_det_one {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z : Torus} (hz : z ∈ denseGoodCarrier SD)
    {germFwd : ℂ × ℂ → ℂ × ℂ}
    (hdiff : DifferentiableOn ℂ germFwd (cBall ((F.sec k).stepBound z)⁻¹))
    (hshift : ∀ ζ ∈ cBall ((F.sec k).stepBound z)⁻¹,
      let x₀ : ℂ := (F.phaseLift k z : ℂ)
      let w₀ : ℂ := ((F.sec k).energy z : ℂ)
      let sh₀ : Bool := (F.sec k).sheet z
      let base := F.sectionLiftStep k sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k sh₀ (x₀ + ζ.1, w₀ + ζ.2)
      germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) :
    ∀ ζ ∈ cBall ((F.sec k).stepBound z)⁻¹, (cLinMat (fderiv ℂ germFwd ζ)).det = 1 := by
  have hzg : z ∈ F.goodCarrier k := hz.1
  set r : ℝ := ((F.sec k).stepBound z)⁻¹
  have hBz2 : 2 ≤ (F.sec k).stepBound z := (SD.good_germs z hzg).2.2.2.2.2.2.1
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  let x₀ : ℝ := F.phaseLift k z
  let w₀ : ℝ := (F.sec k).energy z
  let sh₀ : Bool := (F.sec k).sheet z
  let detFn (ζ : ℂ × ℂ) : ℂ := (cLinMat (fderiv ℂ germFwd ζ)).det - 1
  have hdet_diff : DifferentiableOn ℂ detFn (cBall r) := by
    have h1 : DifferentiableOn ℂ (fun ζ => (germFwd ζ).1) (cBall r) := differentiable_fst.comp_differentiableOn hdiff
    have h2 : DifferentiableOn ℂ (fun ζ => (germFwd ζ).2) (cBall r) := differentiable_snd.comp_differentiableOn hdiff
    have heq : ∀ ζ ∈ cBall r, detFn ζ =
        fderiv ℂ (fun w => (germFwd w).1) ζ (1, 0) * fderiv ℂ (fun w => (germFwd w).2) ζ (0, 1) -
        fderiv ℂ (fun w => (germFwd w).1) ζ (0, 1) * fderiv ℂ (fun w => (germFwd w).2) ζ (1, 0) - 1 := fun ζ hζ => by
      have ha : DifferentiableAt ℂ germFwd ζ := hdiff.differentiableAt ((isOpen_cBall r).mem_nhds hζ)
      have hf1 : fderiv ℂ (fun w => (germFwd w).1) ζ = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ germFwd ζ) :=
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
      have hf2 : fderiv ℂ (fun w => (germFwd w).2) ζ = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ germFwd ζ) :=
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
      simp only [detFn, cLinMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hf1, hf2, ContinuousLinearMap.comp_apply]
      rfl
    refine DifferentiableOn.congr ?_ heq
    have ho := isOpen_cBall r
    exact (((h1.fderiv_apply_prod ho (1, 0)).mul (h2.fderiv_apply_prod ho (0, 1))).sub
      ((h1.fderiv_apply_prod ho (0, 1)).mul (h2.fderiv_apply_prod ho (1, 0)))).sub (differentiableOn_const 1)
  let δ : ℝ := r / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let A : Set (ℝ × ℝ) := (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ∩ { uv | (x₀ + uv.1, w₀ + uv.2) ∈ chartGoodSet SD sh₀ }
  have hcg_m : MeasurableSet (chartGoodSet SD sh₀) :=
    (measurableSet_Ico.preimage measurable_fst).inter
      ((measurableSet_lt (continuous_abs.measurable.comp measurable_snd) measurable_const).inter
        ((SD.emb_meas sh₀) (F.measurable_goodCarrier k)))
  have hA_m : MeasurableSet A :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter
      (hcg_m.preimage ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)))
  have hA_pos : 0 < volume A := by
    have htr : A = (fun p : ℝ × ℝ => (p.1 - x₀, p.2 - w₀)) '' (ball (x₀, w₀) δ ∩ chartGoodSet SD sh₀) := by
      ext ⟨u, v⟩; simp only [A, mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq, mem_image, mem_ball,
        Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hcg⟩
        exact ⟨(x₀ + u, w₀ + v), ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hcg⟩, by ext <;> ring⟩
      · rintro ⟨⟨x, w⟩, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hcg⟩, heq⟩
        have hx : x - x₀ = u := congrArg Prod.fst heq
        have hw : w - w₀ = v := congrArg Prod.snd heq
        have hx' : x₀ + u = x := by linarith
        have hw' : w₀ + v = w := by linarith
        rw [hx', hw']; exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hcg⟩
    have hvol_eq : volume A = volume (ball (x₀, w₀) δ ∩ chartGoodSet SD sh₀) := by
      have hpre : (fun q : ℝ × ℝ => q + (x₀, w₀)) ⁻¹' (ball (x₀, w₀) δ ∩ chartGoodSet SD sh₀) = A := by
        ext ⟨u, v⟩; simp only [mem_preimage, mem_inter_iff, mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt,
          Prod.mk_add_mk, A, mem_prod, mem_Ioo, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hcg⟩
          rw [add_comm u x₀, add_comm v w₀] at hcg
          exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hcg⟩
        · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hcg⟩
          rw [add_comm u x₀, add_comm v w₀]
          exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hcg⟩
      rw [← hpre, ← Measure.map_apply (measurable_add_const _) (isOpen_ball.measurableSet.inter hcg_m),
        map_add_right_eq_self]
    rw [hvol_eq]; exact hz.2 δ hδ_pos
  have hA_zero : ∀ p ∈ A, detFn ((p.1 : ℂ), (p.2 : ℂ)) = 0 := fun ⟨u, v⟩ ⟨⟨hu, hv⟩, hcg⟩ => by
    set z' := SD.emb sh₀ (x₀ + u, w₀ + v)
    have hz'g : z' ∈ F.goodCarrier k := hcg.2.2
    have heg' := SD.emb_good z' hz'g
    have hlt2C : ∀ w : ℝ, |w| < C / h_mult k + M₀ → |w| < 2 * C / h_mult k := fun w hw => by
      have h1 : M₀ < C / h_mult k := by
        have := SD.hh_small_chart; have := SD.hh_pos; rw [lt_div_iff₀ SD.hh_pos]; nlinarith [SD.hC_pos, SD.hM₀_nn]
      linarith [show 2 * C / h_mult k = C / h_mult k + C / h_mult k by ring]
    have hinj := SD.emb_inj
      (show ((F.sec k).sheet z', (F.phaseLift k z', (F.sec k).energy z')) ∈
        { q : Bool × ℝ × ℝ | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |q.2.2| < 2 * C / h_mult k } from
        ⟨F.phaseLift_mem k z', hlt2C _ heg'.1⟩)
      (show (sh₀, (x₀ + u, w₀ + v)) ∈ { q : Bool × ℝ × ℝ | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |q.2.2| < 2 * C / h_mult k } from
        ⟨hcg.1, hlt2C _ hcg.2.1⟩)
      heg'.2
    have hsh' : (F.sec k).sheet z' = sh₀ := congrArg Prod.fst hinj
    have hx' : F.phaseLift k z' = x₀ + u := congrArg (Prod.fst ∘ Prod.snd) hinj
    have hw' : (F.sec k).energy z' = w₀ + v := congrArg (Prod.snd ∘ Prod.snd) hinj
    obtain ⟨_, _, _, _, hdet', _, hBz'2, _, _, _, germFwd', _, hdiff', _, hshift', _, _, _, _, _, hder', _⟩ :=
      SD.good_germs z' hz'g
    set r' : ℝ := ((F.sec k).stepBound z')⁻¹
    have hr'_pos : 0 < r' := inv_pos.mpr (by linarith)
    have huv_in : ((u : ℂ), (v : ℂ)) ∈ cBall r := by
      rw [mem_cBall_iff hr_pos]; unfold cNorm cNormSq; rw [Real.sqrt_lt' hr_pos]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hu2 : u ^ 2 < δ ^ 2 := by nlinarith [hu.1, hu.2]
      have hv2 : v ^ 2 < δ ^ 2 := by nlinarith [hv.1, hv.2]
      dsimp only [δ] at hu2 hv2; nlinarith
    have hev : (fun η : ℂ × ℂ => germFwd (((u : ℂ), (v : ℂ)) + η)) =ᶠ[𝓝 (0, 0)]
        fun η : ℂ × ℂ => germFwd' η + (F.sectionLiftStep k sh₀ ((x₀ + u : ℂ), (w₀ + v : ℂ)) -
          F.sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ))) := by
      have hopen : IsOpen ((cBall r') ∩ (fun η => ((u : ℂ), (v : ℂ)) + η) ⁻¹' cBall r) :=
        (isOpen_cBall r').inter ((isOpen_cBall r).preimage (continuous_const.add continuous_id))
      have h0in : ((0 : ℂ), (0 : ℂ)) ∈ cBall r' ∩ (fun η => ((u : ℂ), (v : ℂ)) + η) ⁻¹' cBall r :=
        ⟨(mem_cBall_iff hr'_pos).mpr (by rwa [cNorm_zero]), by simpa using huv_in⟩
      refine Filter.eventually_of_mem (hopen.mem_nhds h0in) fun η ⟨hη', hη⟩ => ?_
      have h1 := hshift (((u : ℂ), (v : ℂ)) + η) hη
      have h2 := hshift' η hη'
      rw [hsh', hx', hw'] at h2
      have hadd1 : (x₀ : ℂ) + ((u : ℂ) + η.1) = ((x₀ + u : ℝ) : ℂ) + η.1 := by push_cast; ring
      have hadd2 : (w₀ : ℂ) + ((v : ℂ) + η.2) = ((w₀ + v : ℝ) : ℂ) + η.2 := by push_cast; ring
      dsimp only [Prod.fst_add, Prod.snd_add] at h1 ⊢
      rw [h1, h2, hadd1, hadd2]
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> push_cast <;> ring
    have hfderiv_eq : fderiv ℂ germFwd ((u : ℂ), (v : ℂ)) = fderiv ℂ germFwd' (0, 0) := by
      have hL : HasFDerivAt (fun η : ℂ × ℂ => germFwd (((u : ℂ), (v : ℂ)) + η))
          (fderiv ℂ germFwd ((u : ℂ), (v : ℂ))) (0, 0) := by
        have hstep_add : HasFDerivAt (fun η : ℂ × ℂ => ((u : ℂ), (v : ℂ)) + η)
            (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (0, 0) :=
          (hasFDerivAt_id ((0 : ℂ), (0 : ℂ))).const_add ((u : ℂ), (v : ℂ))
        have hcomp := (show HasFDerivAt germFwd (fderiv ℂ germFwd ((u : ℂ), (v : ℂ))) (((u : ℂ), (v : ℂ)) + (0, 0)) by
            have h0 : ((u : ℂ), (v : ℂ)) + (0, 0) = ((u : ℂ), (v : ℂ)) := by ext <;> simp
            rw [h0]; exact (hdiff.differentiableAt ((isOpen_cBall r).mem_nhds huv_in)).hasFDerivAt).comp (0, 0) hstep_add
        exact by simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
      have hR : HasFDerivAt (fun η : ℂ × ℂ => germFwd' η +
          (F.sectionLiftStep k sh₀ ((x₀ + u : ℂ), (w₀ + v : ℂ)) - F.sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ))))
          (fderiv ℂ germFwd' (0, 0)) (0, 0) :=
        (hdiff'.differentiableAt ((isOpen_cBall r').mem_nhds
          ((mem_cBall_iff hr'_pos).mpr (by rwa [cNorm_zero])))).hasFDerivAt.add_const _
      exact (hL.congr_of_eventuallyEq hev.symm).unique hR
    have hmat_eq : cLinMat (fderiv ℂ germFwd ((u : ℂ), (v : ℂ))) = cMatOfReal ((F.sec k).returnDeriv z') := by
      rw [hfderiv_eq]
      have h10 := hder' 1 0
      have h01 := hder' 0 1
      simp only [Complex.ofReal_one, Complex.ofReal_zero, matApp, mul_one, mul_zero, add_zero, zero_add] at h10 h01
      ext p q; fin_cases p <;> fin_cases q
      · simp [cLinMat, cMatOfReal, h10]
      · simp [cLinMat, cMatOfReal, h01]
      · simp [cLinMat, cMatOfReal, h10]
      · simp [cLinMat, cMatOfReal, h01]
    have hdetc : (cMatOfReal ((F.sec k).returnDeriv z')).det = 1 := by
      simp only [cMatOfReal, Matrix.det_fin_two, Matrix.map_apply]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Matrix.det_fin_two, hdet', Complex.ofReal_one]
    dsimp only [detFn]; rw [hmat_eq, hdetc, sub_self]
  have hzero := eq_zero_on_cBall_of_pos_volume_real_zeros hδ_pos le_rfl hdet_diff hA_m inter_subset_left hA_pos hA_zero
  intro ζ hζ; exact sub_eq_zero.mp (hzero ζ hζ)

/-- Along any `denseGoodCarrier SD` orbit, every `HasScaleTransferDisks` witness `(Φ, DΦ)` has
`(DΦ i ζ).det = 1` for all `i ∈ [t₁, t₂]` and `ζ ∈ U_disk`. -/
theorem hasScaleTransferDisks_DΦ_det_one {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {orb : ℤ → Torus} {t₁ t₂ a : ℤ} (h₁ : t₁ ≤ a) (h₂ : a ≤ t₂)
    (horb_dense : ∀ i : ℤ, t₁ ≤ i → i ≤ t₂ → orb i ∈ denseGoodCarrier SD)
    {rad : ℝ} (_hrad : 0 < rad)
    {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦa : ∀ ζ ∈ cBall rad, Φ a ζ = ζ)
    (hdiff : ∀ i ∈ Finset.Icc t₁ t₂, DifferentiableOn ℂ (Φ i) (cBall rad))
    (hjac : ∀ i ∈ Finset.Icc t₁ t₂, ∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w = cMatApp (DΦ i ζ) w)
    (hstep : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ cBall rad,
      ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k).sheet (orb i)
      let base := F.sectionLiftStep k sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
      Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) :
    ∀ i ∈ Finset.Icc t₁ t₂, ∀ ζ ∈ cBall rad, (DΦ i ζ).det = 1 := by
  have hstep_det : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ cBall rad, (DΦ (i + 1) ζ).det = (DΦ i ζ).det := by
    intro i hi1 hi2 ζ hζ
    have hzg : orb i ∈ F.goodCarrier k := (horb_dense i hi1 hi2.le).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, germFwd, _, hgd, _, hgs, _⟩ := SD.good_germs (orb i) hzg
    have hdet_g : (cLinMat (fderiv ℂ germFwd (Φ i ζ))).det = 1 :=
      denseGood_germFwd_det_one SD (horb_dense i hi1 hi2.le) hgd hgs (Φ i ζ) (hstep i hi1 hi2 ζ hζ).1
    have hcomp_eq : ∀ η ∈ cBall rad, Φ (i + 1) η = germFwd (Φ i η) := fun η hη => by
      have h1 := hstep i hi1 hi2 η hη
      exact h1.2.trans (hgs (Φ i η) h1.1).symm
    have hΦi_at : DifferentiableAt ℂ (Φ i) ζ :=
      (hdiff i (Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩)).differentiableAt ((isOpen_cBall rad).mem_nhds hζ)
    have hg_at : DifferentiableAt ℂ germFwd (Φ i ζ) :=
      hgd.differentiableAt ((isOpen_cBall _).mem_nhds (hstep i hi1 hi2 ζ hζ).1)
    have hfc := (hg_at.hasFDerivAt.comp ζ hΦi_at.hasFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_cBall rad).mem_nhds hζ) hcomp_eq)
    have hmat_eq : DΦ (i + 1) ζ = cLinMat (fderiv ℂ germFwd (Φ i ζ)) * DΦ i ζ := by
      have hfd := hfc.fderiv
      ext p q
      have hw : ∀ w : ℂ × ℂ, cMatApp (DΦ (i + 1) ζ) w = cMatApp (cLinMat (fderiv ℂ germFwd (Φ i ζ)) * DΦ i ζ) w := fun w => by
        rw [← hjac (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ζ hζ w, hfd,
          ContinuousLinearMap.comp_apply, cMatApp_mul, ← hjac i (Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩) ζ hζ w]
        exact cLinMat_apply (fderiv ℂ germFwd (Φ i ζ)) _
      have h10 := hw (1, 0); have h01 := hw (0, 1)
      fin_cases p <;> fin_cases q
      · simpa [cMatApp] using congrArg Prod.fst h10
      · simpa [cMatApp] using congrArg Prod.fst h01
      · simpa [cMatApp] using congrArg Prod.snd h10
      · simpa [cMatApp] using congrArg Prod.snd h01
    rw [hmat_eq, Matrix.det_mul, hdet_g, one_mul]
  have hDa : ∀ ζ ∈ cBall rad, (DΦ a ζ).det = 1 := fun ζ hζ => by
    have hfd : fderiv ℂ (Φ a) ζ = ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
      ((hasFDerivAt_id ζ).congr_of_eventuallyEq (Filter.eventually_of_mem ((isOpen_cBall rad).mem_nhds hζ) hΦa)).fderiv
    have h10 := hjac a (Finset.mem_Icc.mpr ⟨h₁, h₂⟩) ζ hζ (1, 0)
    have h01 := hjac a (Finset.mem_Icc.mpr ⟨h₁, h₂⟩) ζ hζ (0, 1)
    rw [hfd, ContinuousLinearMap.id_apply] at h10 h01
    have hmat : DΦ a ζ = 1 := by
      ext p q; fin_cases p <;> fin_cases q
      · simpa [cMatApp] using (congrArg Prod.fst h10).symm
      · simpa [cMatApp] using (congrArg Prod.fst h01).symm
      · simpa [cMatApp] using (congrArg Prod.snd h10).symm
      · simpa [cMatApp] using (congrArg Prod.snd h01).symm
    rw [hmat, Matrix.det_one]
  intro i hi ζ hζ
  rw [Finset.mem_Icc] at hi
  rcases le_total a i with hai | hia
  · have hfwd : ∀ n : ℕ, a + (n : ℤ) ≤ t₂ → (DΦ (a + (n : ℤ)) ζ).det = 1 := fun n => by
      induction n with
      | zero => intro _; simpa using hDa ζ hζ
      | succ m ih =>
        intro hm
        have heq : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by omega
        rw [heq, hstep_det (a + (m : ℤ)) (by omega) (by omega) ζ hζ, ih (by omega)]
    have h1 := hfwd (i - a).toNat (by omega)
    rwa [show a + ((i - a).toNat : ℤ) = i by omega] at h1
  · have hbwd : ∀ n : ℕ, t₁ ≤ a - (n : ℤ) → (DΦ (a - (n : ℤ)) ζ).det = 1 := fun n => by
      induction n with
      | zero => intro _; simpa using hDa ζ hζ
      | succ m ih =>
        intro hm
        have hst := hstep_det (a - ((m + 1 : ℕ) : ℤ)) hm (by omega) ζ hζ
        rw [show a - ((m + 1 : ℕ) : ℤ) + 1 = a - (m : ℤ) by omega, ih (by omega)] at hst
        exact hst.symm
    have h1 := hbwd (a - i).toNat (by omega)
    rwa [show a - ((a - i).toNat : ℤ) = i by omega] at h1

/-- On any `SectionStationaryLift SL`, `SL.ν`-a.e. every two-sided orbit stays inside
`denseGoodCarrier SD`. -/
lemma ae_orbit_mem_denseGoodCarrier {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    ∀ᵐ ω ∂SL.ν, ∀ t : ℤ, ω.1 t ∈ denseGoodCarrier SD := by
  obtain ⟨hmeas, hprob1⟩ := measurableSet_and_prob_denseGoodCarrier SD
  have hprob_univ : (F.sec k).prob univ = 1 := (isProbabilityMeasure_sec_prob (F.sec k)).measure_univ
  have hcompl0 : (F.sec k).prob (denseGoodCarrier SD)ᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := (F.sec k).prob) hmeas
    rw [hprob1, hprob_univ] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
  refine ae_all_iff.mpr fun t => ?_
  have hshift_t : Measure.map (fun ω : LiftState Torus => ω.1 t) SL.ν = (F.sec k).prob := by
    have heq : (fun ω : LiftState Torus => ω.1 t) = (fun ω : LiftState Torus => ω.1 0) ∘ liftShiftZ t := by
      funext ω; simp [liftShiftZ]
    have hm0 : Measurable fun ω : LiftState Torus => ω.1 0 :=
      (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
    rw [heq, ← Measure.map_map hm0 (measurable_liftShiftZ t), (liftShiftZ_mp SL t).map_eq, SL.marg_zero]
  rw [ae_iff]
  have hpre : { ω : LiftState Torus | ω.1 t ∉ denseGoodCarrier SD } =
      (fun ω : LiftState Torus => ω.1 t) ⁻¹' (denseGoodCarrier SD)ᶜ := rfl
  have hm_t : Measurable (fun ω : LiftState Torus => ω.1 t) :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst
  rw [hpre, ← Measure.map_apply hm_t hmeas.compl, hshift_t, hcompl0]

end SmallParameterStandardMap.TwoPeak.R18
