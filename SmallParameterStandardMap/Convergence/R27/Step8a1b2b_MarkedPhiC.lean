module

public import SmallParameterStandardMap.Convergence.R27.Step8a1b2a_MarkedChartDefs

@[expose] public section

/-!
# R27 Step 8a1b2b: Marked Holomorphic Box Properties & Measurability

Proves `holomorphic_box_iteratedDeriv_lip`, `real_axis_extend_of_box`,
`markPhiC_single_curve_props`, `markPhiC_two_curve_lip`, and `measurable_markPhiC_all`
for the marked chart objects defined in `Step8a1b2a_MarkedChartDefs`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory Filter Set Metric Topology
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4

/-! ## 1. Cauchy/MVT joint Lipschitz & real-axis identity extension -/

private lemma hasDerivAt_ofReal_pi5 {g : ℂ → (Fin 5 → ℂ)} {s : ℝ}
    (hg : DifferentiableAt ℂ g (s : ℂ)) :
    HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (s : ℂ)) s := by
  refine hasDerivAt_pi.mpr fun m => ?_
  have hm := ((ContinuousLinearMap.proj (R := ℂ) m).hasFDerivAt.comp_hasDerivAt (s : ℂ) hg.hasDerivAt).comp_ofReal
  simpa [Function.comp_def] using hm

/-- Uniform Cauchy + MVT joint Lipschitz bound on `Icc (-R) R` for `0`-th, `1`-st, `2`-nd
derivatives of a holomorphic family on `openComplexBox R r` (`0 < r`). -/
lemma holomorphic_box_iteratedDeriv_lip {R r L : ℝ} (_hR : 0 < R) (hr : 0 < r) (hL : 0 ≤ L)
    {Φ Φ' : ℂ → (Fin 5 → ℂ)} {d_j : ℝ} (_hd_j : 0 ≤ d_j)
    (hhol : DifferentiableOn ℂ Φ (openComplexBox R r))
    (hhol' : DifferentiableOn ℂ Φ' (openComplexBox R r))
    (hbd : ∀ w ∈ openComplexBox R r, ‖Φ w‖ ≤ L)
    (hlip : ∀ w ∈ openComplexBox R r, ‖Φ' w - Φ w‖ ≤ L * d_j)
    {x x' : ℝ} (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    (‖Φ' (x' : ℂ) - Φ (x : ℂ)‖ ≤ (L + L / (r / 4)) * max d_j |x' - x|) ∧
    (‖deriv Φ' (x' : ℂ) - deriv Φ (x : ℂ)‖ ≤
      (L / (r / 4) + L / (r / 4) ^ 2) * max d_j |x' - x|) ∧
    (‖deriv (deriv Φ') (x' : ℂ) - deriv (deriv Φ) (x : ℂ)‖ ≤
      (L / (r / 4) ^ 2 + L / (r / 4) ^ 3) * max d_j |x' - x|) := by
  set δ := r / 4
  have hδ : 0 < δ := by positivity
  have hstep : ∀ {f : ℂ → (Fin 5 → ℂ)} {M r₁ r₂ : ℝ},
      r₁ + δ ≤ r₂ → DifferentiableOn ℂ f (openComplexBox R r₂) →
      (∀ w ∈ openComplexBox R r₂, ‖f w‖ ≤ M) →
      ∀ w ∈ openComplexBox R r₁, ‖deriv f w‖ ≤ M / δ := by
    intro f M r₁ r₂ hrr hf hMbd w hw
    have hcb : closedBall w δ ⊆ openComplexBox R r₂ := closedBall_subset_openComplexBox hw hrr
    rw [← Complex.cderiv_eq_deriv (isOpen_openComplexBox R r₂) hf hδ hcb]
    exact Complex.norm_cderiv_le hδ fun z hz => hMbd z (hcb (sphere_subset_closedBall hz))
  have hmvt : ∀ {g : ℂ → (Fin 5 → ℂ)} {M₁ : ℝ},
      DifferentiableOn ℂ g (openComplexBox R δ) →
      (∀ w ∈ openComplexBox R δ, ‖deriv g w‖ ≤ M₁) →
      ‖g (x' : ℂ) - g (x : ℂ)‖ ≤ M₁ * |x' - x| := by
    intro g M₁ hg hg_bd
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => g (t : ℂ))
      (f' := fun s => deriv g (s : ℂ))
      (fun s hs => (hasDerivAt_ofReal_pi5 (hg.differentiableAt ((isOpen_openComplexBox R δ).mem_nhds
        (ofReal_mem_openComplexBox hδ ⟨by linarith [hs.1], by linarith [hs.2]⟩)))).hasDerivWithinAt)
      (fun s hs => hg_bd (s : ℂ) (ofReal_mem_openComplexBox hδ ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      (convex_Icc (-R) R) hx hx'
    simpa [Real.norm_eq_abs] using hmv
  have hsub : DifferentiableOn ℂ (fun w => Φ' w - Φ w) (openComplexBox R r) := hhol'.sub hhol
  have h1_Φ := hstep (r₁ := 3 * δ) (by dsimp [δ]; linarith) hhol hbd
  have h1_sub := hstep (r₁ := 3 * δ) (by dsimp [δ]; linarith) hsub hlip
  have hhol1 : DifferentiableOn ℂ (deriv Φ) (openComplexBox R (3 * δ)) :=
    (hhol.deriv (isOpen_openComplexBox R r)).mono fun w ⟨h1, h2⟩ => ⟨by dsimp [δ] at h1 ⊢; linarith, by dsimp [δ] at h2 ⊢; linarith⟩
  have hhol1' : DifferentiableOn ℂ (deriv Φ') (openComplexBox R (3 * δ)) :=
    (hhol'.deriv (isOpen_openComplexBox R r)).mono fun w ⟨h1, h2⟩ => ⟨by dsimp [δ] at h1 ⊢; linarith, by dsimp [δ] at h2 ⊢; linarith⟩
  have hsub1 : DifferentiableOn ℂ (deriv (fun z => Φ' z - Φ z)) (openComplexBox R (3 * δ)) :=
    (hsub.deriv (isOpen_openComplexBox R r)).mono fun w ⟨h1, h2⟩ => ⟨by dsimp [δ] at h1 ⊢; linarith, by dsimp [δ] at h2 ⊢; linarith⟩
  have h2_Φ := hstep (r₁ := 2 * δ) (by linarith) hhol1 h1_Φ
  have h2_sub := hstep (r₁ := 2 * δ) (by linarith) hsub1 h1_sub
  have hhol2 : DifferentiableOn ℂ (deriv (deriv Φ)) (openComplexBox R (2 * δ)) :=
    (hhol1.deriv (isOpen_openComplexBox R (3 * δ))).mono fun w ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  have h3_Φ := hstep (r₁ := δ) (by linarith) hhol2 h2_Φ
  have hx'_2δ : (x' : ℂ) ∈ openComplexBox R (2 * δ) :=
    ofReal_mem_openComplexBox (by positivity) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hx'_3δ : (x' : ℂ) ∈ openComplexBox R (3 * δ) :=
    ofReal_mem_openComplexBox (by positivity) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hx'_r : (x' : ℂ) ∈ openComplexBox R r :=
    ofReal_mem_openComplexBox hr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hd1_sub : deriv (fun z => Φ' z - Φ z) (x' : ℂ) = deriv Φ' (x' : ℂ) - deriv Φ (x' : ℂ) :=
    ((hhol'.differentiableAt ((isOpen_openComplexBox R r).mem_nhds hx'_r)).hasDerivAt.fun_sub
      (hhol.differentiableAt ((isOpen_openComplexBox R r).mem_nhds hx'_r)).hasDerivAt).deriv
  have hd2_sub : deriv (deriv (fun z => Φ' z - Φ z)) (x' : ℂ) =
      deriv (deriv Φ') (x' : ℂ) - deriv (deriv Φ) (x' : ℂ) := by
    have heq : deriv (fun z => Φ' z - Φ z) =ᶠ[𝓝 (x' : ℂ)] fun z => deriv Φ' z - deriv Φ z := by
      filter_upwards [(isOpen_openComplexBox R r).mem_nhds hx'_r] with z hz
      exact ((hhol'.differentiableAt ((isOpen_openComplexBox R r).mem_nhds hz)).hasDerivAt.fun_sub
        (hhol.differentiableAt ((isOpen_openComplexBox R r).mem_nhds hz)).hasDerivAt).deriv
    rw [heq.deriv_eq]
    exact ((hhol1'.differentiableAt ((isOpen_openComplexBox R (3 * δ)).mem_nhds hx'_3δ)).hasDerivAt.fun_sub
      (hhol1.differentiableAt ((isOpen_openComplexBox R (3 * δ)).mem_nhds hx'_3δ)).hasDerivAt).deriv
  have hm0 := hmvt (hhol.mono fun w ⟨h1, h2⟩ => ⟨by dsimp [δ] at h1 ⊢; linarith, by dsimp [δ] at h2 ⊢; linarith⟩)
    fun w hw => h1_Φ w ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hm1 := hmvt (hhol1.mono fun w ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩)
    fun w hw => h2_Φ w ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hm2 := hmvt (hhol2.mono fun w ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩) h3_Φ
  refine ⟨?_, ?_, ?_⟩
  · calc ‖Φ' (x' : ℂ) - Φ (x : ℂ)‖
        = ‖(Φ' (x' : ℂ) - Φ (x' : ℂ)) + (Φ (x' : ℂ) - Φ (x : ℂ))‖ := by abel_nf
      _ ≤ L * d_j + (L / δ) * |x' - x| := (norm_add_le _ _).trans (add_le_add (hlip _ hx'_r) hm0)
      _ ≤ (L + L / δ) * max d_j |x' - x| := by
          have := mul_le_mul_of_nonneg_left (le_max_left d_j |x' - x|) hL
          have := mul_le_mul_of_nonneg_left (le_max_right d_j |x' - x|) (show 0 ≤ L / δ by positivity)
          linarith
  · calc ‖deriv Φ' (x' : ℂ) - deriv Φ (x : ℂ)‖
        = ‖(deriv Φ' (x' : ℂ) - deriv Φ (x' : ℂ)) + (deriv Φ (x' : ℂ) - deriv Φ (x : ℂ))‖ := by abel_nf
      _ ≤ (L * d_j) / δ + ((L / δ) / δ) * |x' - x| :=
          (norm_add_le _ _).trans (add_le_add (hd1_sub ▸ h1_sub _ hx'_3δ) hm1)
      _ = (L / δ) * d_j + (L / δ ^ 2) * |x' - x| := by field_simp
      _ ≤ (L / δ + L / δ ^ 2) * max d_j |x' - x| := by
          have := mul_le_mul_of_nonneg_left (le_max_left d_j |x' - x|) (show 0 ≤ L / δ by positivity)
          have := mul_le_mul_of_nonneg_left (le_max_right d_j |x' - x|) (show 0 ≤ L / δ ^ 2 by positivity)
          linarith
  · calc ‖deriv (deriv Φ') (x' : ℂ) - deriv (deriv Φ) (x : ℂ)‖
        = ‖(deriv (deriv Φ') (x' : ℂ) - deriv (deriv Φ) (x' : ℂ)) +
            (deriv (deriv Φ) (x' : ℂ) - deriv (deriv Φ) (x : ℂ))‖ := by abel_nf
      _ ≤ ((L * d_j) / δ) / δ + (((L / δ) / δ) / δ) * |x' - x| :=
          (norm_add_le _ _).trans (add_le_add (hd2_sub ▸ h2_sub _ hx'_2δ) hm2)
      _ = (L / δ ^ 2) * d_j + (L / δ ^ 3) * |x' - x| := by field_simp
      _ ≤ (L / δ ^ 2 + L / δ ^ 3) * max d_j |x' - x| := by
          have := mul_le_mul_of_nonneg_left (le_max_left d_j |x' - x|) (show 0 ≤ L / δ ^ 2 by positivity)
          have := mul_le_mul_of_nonneg_left (le_max_right d_j |x' - x|) (show 0 ≤ L / δ ^ 3 by positivity)
          linarith

/-- Real-analytic identity-theorem extension from `Icc (-R) R` to `Ioo (-R - r) (R + r)`. -/
lemma real_axis_extend_of_box {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {g₁ g₂ : ℝ → ℝ}
    (h1 : AnalyticOnNhd ℝ g₁ (Ioo (-R - r) (R + r)))
    (h2 : AnalyticOnNhd ℝ g₂ (Ioo (-R - r) (R + r)))
    (heq : ∀ x ∈ Icc (-R) R, g₁ x = g₂ x) :
    ∀ x ∈ Ioo (-R - r) (R + r), g₁ x = g₂ x := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-R - r) (R + r) := ⟨by linarith, by linarith⟩
  have hev : g₁ =ᶠ[𝓝 (0 : ℝ)] g₂ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith, hR⟩)] with x hx
    exact heq x ⟨hx.1.le, hx.2.le⟩
  exact fun x hx => h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_Ioo h0_mem hev hx

/-! ## 2. Chart decoding, jet norm comparison, and single/two-curve box properties -/

section MarkedPhiC

variable {γ R : ℝ} {D_24 : Set ℝ}
variable {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
variable (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
variable (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)

lemma decode_markChartIdx {u : MarkCode} (hph : markPhase u < (markSched γ (markIsAlt u)).period) :
    let k := markChartIdx γ R frameFamily hB_ana hB_det u
    decodeChartIsAlt k = markIsAlt u ∧
    decodeChartFIdx k = markFIdx u ∧
    decodeChartCIdx k = chartIdxOf (markSched γ (markIsAlt u)) R
      (hB_ana (markFIdx u)) (hB_det (markFIdx u))
      (markA u, ⟨markPhase u, hph⟩, canonicalRadianLift (markQP u), markE u, markY u) := by
  intro k
  have hk : k = Nat.pair (Nat.pair (if markIsAlt u then 1 else 0) (markPhase u))
      (Nat.pair (markFIdx u) (chartIdxOf (markSched γ (markIsAlt u)) R
        (hB_ana (markFIdx u)) (hB_det (markFIdx u))
        (markA u, ⟨markPhase u, hph⟩, canonicalRadianLift (markQP u), markE u, markY u))) := by
    simp [k, markChartIdx, hph]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [decodeChartIsAlt]; rw [hk, Nat.unpair_pair, Nat.unpair_pair]; cases markIsAlt u <;> simp
  · dsimp [decodeChartFIdx]; rw [hk, Nat.unpair_pair, Nat.unpair_pair]
  · dsimp [decodeChartCIdx]; rw [hk, Nat.unpair_pair, Nat.unpair_pair]

lemma same_markChartIdx_eq {u u' : MarkCode}
    (hph : markPhase u < (markSched γ (markIsAlt u)).period)
    (hph' : markPhase u' < (markSched γ (markIsAlt u')).period)
    (heq : markChartIdx γ R frameFamily hB_ana hB_det u' =
      markChartIdx γ R frameFamily hB_ana hB_det u) :
    markIsAlt u' = markIsAlt u ∧ markPhase u' = markPhase u ∧ markFIdx u' = markFIdx u := by
  simp only [markChartIdx, hph, hph', ↓reduceDIte] at heq
  have h1 := congrArg (fun n => (Nat.unpair n).1) heq
  have h2 := congrArg (fun n => (Nat.unpair n).2) heq
  simp only [Nat.unpair_pair] at h1 h2
  have hb := congrArg (fun n => (Nat.unpair n).1) h1
  have hp := congrArg (fun n => (Nat.unpair n).2) h1
  have hf := congrArg (fun n => (Nat.unpair n).1) h2
  simp only [Nat.unpair_pair] at hb hp hf
  refine ⟨?_, hp, hf⟩
  cases h_u' : markIsAlt u' <;> cases h_u : markIsAlt u <;> simp [h_u', h_u] at hb ⊢

lemma norm2_sub_le_two_norm {p q : ℝ × ℝ} {M : ℝ} (h1 : |p.1 - q.1| ≤ M) (h2 : |p.2 - q.2| ≤ M) :
    norm2 (p - q) ≤ 2 * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) h1
  have hsq : normSq2 (p - q) ≤ (2 * M) ^ 2 := by
    dsimp [normSq2]
    have ha : (p.1 - q.1) ^ 2 ≤ M ^ 2 := by rw [← sq_abs (p.1 - q.1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hb : (p.2 - q.2) ^ 2 ≤ M ^ 2 := by rw [← sq_abs (p.2 - q.2)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg M]
  calc norm2 (p - q) = Real.sqrt (normSq2 (p - q)) := rfl
    _ ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * M := Real.sqrt_sq (by linarith)

lemma d_jet_le_seven_norm_markJet {u u' : MarkCode}
    (hph : markPhase u < (markSched γ (markIsAlt u)).period)
    (hph' : markPhase u' < (markSched γ (markIsAlt u')).period)
    {q₂ q₂' : ℝ × ℝ}
    (hq2 : q₂ = borelGammaDeriv2 (markA u) (markSched γ (markIsAlt u)) (markPhase u : ℤ)
      (canonicalRadianLift (markQP u)) (markY u))
    (hq2' : q₂' = borelGammaDeriv2 (markA u') (markSched γ (markIsAlt u')) (markPhase u' : ℤ)
      (canonicalRadianLift (markQP u')) (markY u')) :
    |markA u' - markA u| +
      norm2 (canonicalRadianLift (markQP u') - canonicalRadianLift (markQP u)) +
      norm2 (markY u' - markY u) + norm2 (q₂' - q₂) ≤
    7 * ‖markJet γ u' - markJet γ u‖ := by
  set M := ‖markJet γ u' - markJet γ u‖
  have hcoord : ∀ i : Fin 7, |markJet γ u' i - markJet γ u i| ≤ M := fun i => by
    simpa [M, Real.norm_eq_abs] using norm_le_pi_norm (markJet γ u' - markJet γ u) i
  have h0 : |markA u' - markA u| ≤ M := by simpa [markJet] using hcoord 0
  have h1 : norm2 (canonicalRadianLift (markQP u') - canonicalRadianLift (markQP u)) ≤ 2 * M :=
    norm2_sub_le_two_norm (by simpa [markJet] using hcoord 1) (by simpa [markJet] using hcoord 2)
  have h2 : norm2 (markY u' - markY u) ≤ 2 * M :=
    norm2_sub_le_two_norm (by simpa [markJet] using hcoord 3) (by simpa [markJet] using hcoord 4)
  have h3 : norm2 (q₂' - q₂) ≤ 2 * M := by
    rw [hq2, hq2']
    exact norm2_sub_le_two_norm (by simpa [markJet, hph, hph'] using hcoord 5)
      (by simpa [markJet, hph, hph'] using hcoord 6)
  linarith

lemma markRChart_eq_of_decode {k : ℕ} {isAlt : Bool} {fIdx cIdx : ℕ}
    (h1 : decodeChartIsAlt k = isAlt) (h2 : decodeChartFIdx k = fIdx) (h3 : decodeChartCIdx k = cIdx) :
    markRChart γ R frameFamily hB_ana hB_det k =
      chartBoxRad (markSched γ isAlt) R (hB_ana fIdx) (hB_det fIdx) cIdx := by
  subst h1; subst h2; subst h3; rfl

lemma markLChart_eq_of_decode {k : ℕ} {isAlt : Bool} {fIdx cIdx : ℕ}
    (h1 : decodeChartIsAlt k = isAlt) (h2 : decodeChartFIdx k = fIdx) (h3 : decodeChartCIdx k = cIdx) :
    markLChart γ R frameFamily hB_ana hB_det k =
      7 * chartBoxLip (markSched γ isAlt) R (hB_ana fIdx) (hB_det fIdx) cIdx := by
  subst h1; subst h2; subst h3; rfl

lemma markRChart_pos (k : ℕ) :
    0 < markRChart γ R frameFamily hB_ana hB_det k :=
  chartBoxRad_pos _ R _ _ _

lemma markLChart_nonneg (hR : 0 < R) (k : ℕ) :
    0 ≤ markLChart γ R frameFamily hB_ana hB_det k :=
  mul_nonneg (by norm_num) (chartBoxLip_nonneg _ hR _ _ _)

lemma markFrameDetLip_nonneg (k : ℕ) : 0 ≤ markFrameDetLip frameFamily hB_ana hB_det k := by
  unfold markFrameDetLip
  cases h : decodeChartCIdx k with
  | zero => norm_num
  | succ idx =>
    dsimp only
    linarith [(binKBOf_spec (hB_ana (decodeChartFIdx k)) (hB_det (decodeChartFIdx k))
      ((Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx).1).1]

lemma markLPast_nonneg (k M : ℕ) : 0 ≤ markLPast γ R frameFamily hB_ana hB_det k M := by
  unfold markLPast; positivity

/-- Real-analyticity of `curveCompSeq B C 0` on all of `ℝ` when `B.det ≠ 0`. -/
lemma analyticOnNhd_curveCompSeq {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ E Y : ℝ × ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (C : CanonicalStableCurve A d i₀ z₀ E Y B.det)
    (hder_ne : ∀ x : ℝ, deriv (C.Γ 0) x ≠ 0) :
    AnalyticOnNhd ℝ (fun x => (curveCompSeq B C 0 x).1) univ ∧
    AnalyticOnNhd ℝ (fun x => (curveCompSeq B C 0 x).2) univ := by
  have hy_ana : AnalyticOnNhd ℝ (deriv (C.Γ 0)) univ := fun x _ => (C.analytic 0 x trivial).deriv
  have hy1 : AnalyticOnNhd ℝ (fun x => (deriv (C.Γ 0) x).1) univ :=
    fun x _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hy_ana x trivial)
  have hy2 : AnalyticOnNhd ℝ (fun x => (deriv (C.Γ 0) x).2) univ :=
    fun x _ => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hy_ana x trivial)
  have hv1 : AnalyticOnNhd ℝ (fun x => (matApp B (deriv (C.Γ 0) x)).1) univ :=
    fun x _ => (analyticAt_const.mul (hy1 x trivial)).add (analyticAt_const.mul (hy2 x trivial))
  have hv2 : AnalyticOnNhd ℝ (fun x => (matApp B (deriv (C.Γ 0) x)).2) univ :=
    fun x _ => (analyticAt_const.mul (hy1 x trivial)).add (analyticAt_const.mul (hy2 x trivial))
  have hnsq : AnalyticOnNhd ℝ (fun x => normSq2 (matApp B (deriv (C.Γ 0) x))) univ :=
    fun x _ => ((hv1 x trivial).pow 2).add ((hv2 x trivial).pow 2)
  have hnsq_ne : ∀ x : ℝ, normSq2 (matApp B (deriv (C.Γ 0) x)) ≠ 0 := fun x h0 => by
    have hBv0 : matApp B (deriv (C.Γ 0) x) = 0 := by
      unfold normSq2 at h0
      exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (matApp B (deriv (C.Γ 0) x)).2]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (matApp B (deriv (C.Γ 0) x)).1]))
    apply hder_ne x
    have hm := congrArg (matApp B⁻¹) hBv0
    rw [← matApp_mul_eq, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), matApp_one_eq] at hm
    exact Prod.ext (by simpa [matApp] using congrArg Prod.fst hm)
      (by simpa [matApp] using congrArg Prod.snd hm)
  have he1 : AnalyticOnNhd ℝ (fun x => (eucComp (matApp B (deriv (C.Γ 0) x))).1) univ :=
    fun x _ => (hv2 x trivial).div (hnsq x trivial) (hnsq_ne x)
  have he2 : AnalyticOnNhd ℝ (fun x => (eucComp (matApp B (deriv (C.Γ 0) x))).2) univ :=
    fun x _ => (hv1 x trivial).neg.div (hnsq x trivial) (hnsq_ne x)
  exact ⟨fun x _ => (analyticAt_const.mul (he1 x trivial)).add (analyticAt_const.mul (he2 x trivial)),
    fun x _ => (analyticAt_const.mul (he1 x trivial)).add (analyticAt_const.mul (he2 x trivial))⟩

/-- Single-mark properties of `markPhiC` for `u ∈ markGoodMark`: holomorphy, reality, uniform
bound, real-axis agreement on `Ioo (-R - r_k) (R + r_k)` (for `Γ, Y, D`) and `Icc (-R) R` (for `G`),
`jet_eq`, and `frame_det_ne`. -/
lemma markPhiC_single_curve_props (hR : 0 < R) (hR23 : RegularProfilesProp)
    {u : MarkCode} (hu : u ∈ markGoodMark γ D_24 frameFamily) :
    let _hA := hu.1
    let hph := hu.2.2.choose
    let d := markSched γ (markIsAlt u)
    let i₀ : Fin d.period := ⟨markPhase u, hph⟩
    let z₀ := canonicalRadianLift (markQP u)
    let B := frameFamily (markFIdx u) (markA u)
    let k := markChartIdx γ R frameFamily hB_ana hB_det u
    let r_k := markRChart γ R frameFamily hB_ana hB_det k
    let Φ := markPhiC γ R D_24 frameFamily hB_ana hB_det u
    ∃ (C : CanonicalStableCurve (markA u) d i₀.val z₀ (markE u) (markY u) B.det),
      DifferentiableOn ℂ Φ (openComplexBox R r_k) ∧
      (∀ x ∈ Ioo (-R - r_k) (R + r_k), ∀ m : Fin 5, (Φ (x : ℂ) m).im = 0) ∧
      (∀ w ∈ openComplexBox R r_k, ‖Φ w‖ ≤ markLChart γ R frameFamily hB_ana hB_det k) ∧
      (markJet γ u 0 = markA u ∧
        markJet γ u 1 = (Φ 0 0).re ∧ markJet γ u 2 = (Φ 0 1).re ∧
        markJet γ u 3 = (deriv Φ 0 0).re ∧ markJet γ u 4 = (deriv Φ 0 1).re ∧
        markJet γ u 5 = (deriv (deriv Φ) 0 0).re ∧ markJet γ u 6 = (deriv (deriv Φ) 0 1).re) ∧
      (∀ x ∈ Icc (-R) R,
        ((Φ (x : ℂ) 0).re, (Φ (x : ℂ) 1).re) = C.Γ 0 x ∧
        ((deriv Φ (x : ℂ) 0).re, (deriv Φ (x : ℂ) 1).re) = deriv (C.Γ 0) x ∧
        ((Φ (x : ℂ) 2).re, (Φ (x : ℂ) 3).re) = curveCompSeq B C 0 x ∧
        (Φ (x : ℂ) 4).re = curveShearSeries B C x) ∧
      (∀ x ∈ Ioo (-R - r_k) (R + r_k),
        ((Φ (x : ℂ) 0).re, (Φ (x : ℂ) 1).re) = C.Γ 0 x ∧
        ((deriv Φ (x : ℂ) 0).re, (deriv Φ (x : ℂ) 1).re) = deriv (C.Γ 0) x ∧
        ((Φ (x : ℂ) 2).re, (Φ (x : ℂ) 3).re) = curveCompSeq B C 0 x) ∧
      (∀ x ∈ Icc (-R) R,
        det2 ((Φ (x : ℂ) 2).re, (Φ (x : ℂ) 3).re) ((deriv Φ (x : ℂ) 0).re, (deriv Φ (x : ℂ) 1).re) ≠ 0) := by
  intro _hA hph d i₀ z₀ B k r_k Φ
  have hA := hu.1
  have hgood := hu.2.2.choose_spec.2.2
  have hE_eq := hu.2.2.choose_spec.2.1
  let χ₀ : ℝ := hgood.1.2.choose
  have hreg : IsScheduleRegular (markA u) d (i₀, radianLiftProj z₀) (markE u) (markY u) χ₀ := by
    rw [radianLiftProj_canonicalRadianLift]
    exact (congrArg (fun e => IsScheduleRegular (markA u) d (i₀, markQP u) e (markY u) χ₀)
      hE_eq).mpr hgood.1.2.choose_spec
  have hbr : B.det * det2 (markE u) (markY u) = 1 :=
    (congrArg (fun e => B.det * det2 e (markY u) = 1) hE_eq).mpr hgood.1.1
  have hBdet : B.det ≠ 0 := hB_det (markFIdx u) (markA u) hA
  obtain ⟨⟨C, hC_sum, _⟩, _, _, _⟩ :=
    (hR23.1 d (markA u) B hA hBdet).1 (i₀, radianLiftProj z₀) z₀ (markE u) (markY u) χ₀ rfl hreg hbr
  let D := SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA hBdet (z := (i₀, radianLiftProj z₀)) rfl hreg hbr
  obtain ⟨hdec_alt, hdec_fIdx, hdec_cIdx⟩ := decode_markChartIdx hB_ana hB_det hph
  have hrk_eq : r_k = chartBoxRad d R (hB_ana (markFIdx u)) (hB_det (markFIdx u))
      (chartIdxOf d R (hB_ana (markFIdx u)) (hB_det (markFIdx u)) (markA u, i₀, z₀, markE u, markY u)) :=
    markRChart_eq_of_decode hB_ana hB_det hdec_alt hdec_fIdx hdec_cIdx
  have hLk_eq : markLChart γ R frameFamily hB_ana hB_det k =
      7 * chartBoxLip d R (hB_ana (markFIdx u)) (hB_det (markFIdx u))
        (chartIdxOf d R (hB_ana (markFIdx u)) (hB_det (markFIdx u)) (markA u, i₀, z₀, markE u, markY u)) :=
    markLChart_eq_of_decode hB_ana hB_det hdec_alt hdec_fIdx hdec_cIdx
  have hbox := chartBin_single_curve_box hR (hB_ana (markFIdx u)) (hB_det (markFIdx u))
    hA (norm2_canonicalRadianLift_le_ten (markQP u)) hreg hbr C rfl
  have hΦ_eq_on : ∀ w ∈ openComplexBox R r_k, Φ w = curvePhiC B D w := fun w hw => by
    dsimp [Φ, markPhiC]; split_ifs; rfl
  have hopen := isOpen_openComplexBox R r_k
  have hder_eq_on : ∀ w ∈ openComplexBox R r_k, deriv Φ w = deriv (curvePhiC B D) w := fun w hw =>
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨openComplexBox R r_k, hopen.mem_nhds hw, hΦ_eq_on⟩).deriv_eq
  have hder2_eq_on : ∀ w ∈ openComplexBox R r_k, deriv (deriv Φ) w = deriv (deriv (curvePhiC B D)) w :=
    fun w hw => (Filter.eventuallyEq_iff_exists_mem.mpr ⟨openComplexBox R r_k, hopen.mem_nhds hw, hder_eq_on⟩).deriv_eq
  have hrk_pos : 0 < r_k := markRChart_pos hB_ana hB_det k
  have h0_mem : (0 : ℂ) ∈ openComplexBox R r_k := zero_mem_openComplexBox hR hrk_pos
  have hΦ_holo : DifferentiableOn ℂ Φ (openComplexBox R r_k) := by
    rw [hrk_eq]; exact hbox.1.congr fun w hw => hΦ_eq_on w (hrk_eq.symm ▸ hw)
  have hΦ_real : ∀ x ∈ Ioo (-R - r_k) (R + r_k), ∀ m : Fin 5, (Φ (x : ℂ) m).im = 0 := fun x hx m => by
    rw [hΦ_eq_on (x : ℂ) (ofReal_mem_openComplexBox hrk_pos hx)]
    exact hbox.2.1 x (hrk_eq ▸ hx) m
  have hΦ_bd : ∀ w ∈ openComplexBox R r_k, ‖Φ w‖ ≤ markLChart γ R frameFamily hB_ana hB_det k := fun w hw => by
    rw [hΦ_eq_on w hw, hLk_eq]
    have hnn := chartBoxLip_nonneg d hR (hB_ana (markFIdx u)) (hB_det (markFIdx u))
      (chartIdxOf d R (hB_ana (markFIdx u)) (hB_det (markFIdx u)) (markA u, i₀, z₀, markE u, markY u))
    exact (hbox.2.2.1 w (hrk_eq ▸ hw)).trans (by linarith)
  have hIcc_eq : ∀ x ∈ Icc (-R) R,
      ((Φ (x : ℂ) 0).re, (Φ (x : ℂ) 1).re) = C.Γ 0 x ∧
      ((deriv Φ (x : ℂ) 0).re, (deriv Φ (x : ℂ) 1).re) = deriv (C.Γ 0) x ∧
      ((Φ (x : ℂ) 2).re, (Φ (x : ℂ) 3).re) = curveCompSeq B C 0 x ∧
      (Φ (x : ℂ) 4).re = curveShearSeries B C x := fun x hx => by
    have hx_mem : (x : ℂ) ∈ openComplexBox R r_k :=
      ofReal_mem_openComplexBox hrk_pos ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hΦ_eq_on _ hx_mem, hder_eq_on _ hx_mem]
    exact hbox.2.2.2.2.1 x hx
  have h0_Icc : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hΓ_eq := (borelGamma_eq_of_regular hR23 hA hBdet hbr hreg).2 C 0
  have hq2_eq : borelGammaDeriv2 (markA u) d (markPhase u : ℤ) z₀ (markY u) =
      (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) := by
    have hfun : borelGamma (markA u) d (markPhase u : ℤ) z₀ (markY u) 0 = C.Γ 0 := funext hΓ_eq
    unfold borelGammaDeriv2; rw [hfun]
    have h1 : AnalyticOnNhd ℝ (fun s => (C.Γ 0 s).1) univ :=
      fun s _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial)
    have h2 : AnalyticOnNhd ℝ (fun s => (C.Γ 0 s).2) univ :=
      fun s _ => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial)
    exact Prod.ext (borelIterDeriv_eq_iteratedDeriv h1 2 0) (borelIterDeriv_eq_iteratedDeriv h2 2 0)
  have hjet : markJet γ u 0 = markA u ∧
      markJet γ u 1 = (Φ 0 0).re ∧ markJet γ u 2 = (Φ 0 1).re ∧
      markJet γ u 3 = (deriv Φ 0 0).re ∧ markJet γ u 4 = (deriv Φ 0 1).re ∧
      markJet γ u 5 = (deriv (deriv Φ) 0 0).re ∧ markJet γ u 6 = (deriv (deriv Φ) 0 1).re := by
    have h0 := hIcc_eq 0 h0_Icc
    have hd2 : ((deriv (deriv Φ) 0 0).re, (deriv (deriv Φ) 0 1).re) =
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) := by
      rw [hder2_eq_on 0 h0_mem]; exact hbox.2.2.2.2.2
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [markJet, C.base] using (congrArg Prod.fst h0.1).symm
    · simpa [markJet, C.base] using (congrArg Prod.snd h0.1).symm
    · simpa [markJet, C.vel0] using (congrArg Prod.fst h0.2.1).symm
    · simpa [markJet, C.vel0] using (congrArg Prod.snd h0.2.1).symm
    · simp only [markJet, hph, ↓reduceIte, Matrix.cons_val]
      exact (congrArg Prod.fst hq2_eq).trans (congrArg Prod.fst hd2).symm
    · simp only [markJet, hph, ↓reduceIte, Matrix.cons_val]
      exact (congrArg Prod.snd hq2_eq).trans (congrArg Prod.snd hd2).symm
  have hder_ne : ∀ x : ℝ, deriv (C.Γ 0) x ≠ 0 := fun x => (hC_sum x).1
  have hIoo_eq : ∀ x ∈ Ioo (-R - r_k) (R + r_k),
      ((Φ (x : ℂ) 0).re, (Φ (x : ℂ) 1).re) = C.Γ 0 x ∧
      ((deriv Φ (x : ℂ) 0).re, (deriv Φ (x : ℂ) 1).re) = deriv (C.Γ 0) x ∧
      ((Φ (x : ℂ) 2).re, (Φ (x : ℂ) 3).re) = curveCompSeq B C 0 x := by
    have hcomp_hol : ∀ m : Fin 5, DifferentiableOn ℂ (fun w => Φ w m) (openComplexBox R r_k) :=
      fun m w hw => differentiableWithinAt_pi.mp (hΦ_holo w hw) m
    have hdΦ_hol : ∀ m : Fin 5, DifferentiableOn ℂ (fun w => deriv Φ w m) (openComplexBox R r_k) :=
      fun m w hw => differentiableWithinAt_pi.mp ((hΦ_holo.deriv hopen) w hw) m
    have hΓ1_ana : AnalyticOnNhd ℝ (fun s => (C.Γ 0 s).1) (Ioo (-R - r_k) (R + r_k)) :=
      fun s _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial)
    have hΓ2_ana : AnalyticOnNhd ℝ (fun s => (C.Γ 0 s).2) (Ioo (-R - r_k) (R + r_k)) :=
      fun s _ => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial)
    have hY1_ana : AnalyticOnNhd ℝ (fun s => (deriv (C.Γ 0) s).1) (Ioo (-R - r_k) (R + r_k)) :=
      fun s _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp ((C.analytic 0 s trivial).deriv)
    have hY2_ana : AnalyticOnNhd ℝ (fun s => (deriv (C.Γ 0) s).2) (Ioo (-R - r_k) (R + r_k)) :=
      fun s _ => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp ((C.analytic 0 s trivial).deriv)
    obtain ⟨hD1_u, hD2_u⟩ := analyticOnNhd_curveCompSeq hBdet C hder_ne
    intro x hx
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · exact real_axis_extend_of_box hR hrk_pos
        (analyticOnNhd_re_of_differentiableOn_box hrk_pos (hcomp_hol 0)).1 hΓ1_ana
        (fun s hs => congrArg Prod.fst (hIcc_eq s hs).1) x hx
    · exact real_axis_extend_of_box hR hrk_pos
        (analyticOnNhd_re_of_differentiableOn_box hrk_pos (hcomp_hol 1)).1 hΓ2_ana
        (fun s hs => congrArg Prod.snd (hIcc_eq s hs).1) x hx
    · exact real_axis_extend_of_box hR hrk_pos
        (analyticOnNhd_re_of_differentiableOn_box hrk_pos (hdΦ_hol 0)).1 hY1_ana
        (fun s hs => congrArg Prod.fst (hIcc_eq s hs).2.1) x hx
    · exact real_axis_extend_of_box hR hrk_pos
        (analyticOnNhd_re_of_differentiableOn_box hrk_pos (hdΦ_hol 1)).1 hY2_ana
        (fun s hs => congrArg Prod.snd (hIcc_eq s hs).2.1) x hx
    · exact real_axis_extend_of_box hR hrk_pos
        (analyticOnNhd_re_of_differentiableOn_box hrk_pos (hcomp_hol 2)).1 (hD1_u.mono (subset_univ _))
        (fun s hs => congrArg Prod.fst (hIcc_eq s hs).2.2.1) x hx
    · exact real_axis_extend_of_box hR hrk_pos
        (analyticOnNhd_re_of_differentiableOn_box hrk_pos (hcomp_hol 3)).1 (hD2_u.mono (subset_univ _))
        (fun s hs => congrArg Prod.snd (hIcc_eq s hs).2.2.1) x hx
  have hdet_ne : ∀ x ∈ Icc (-R) R,
      det2 ((Φ (x : ℂ) 2).re, (Φ (x : ℂ) 3).re) ((deriv Φ (x : ℂ) 0).re, (deriv Φ (x : ℂ) 1).re) ≠ 0 := by
    intro x hx h0
    rw [(hIcc_eq x hx).2.2.1, (hIcc_eq x hx).2.1] at h0
    have h1 := frameComp_bracket_one hBdet (hder_ne x)
    change B.det * det2 (curveCompSeq B C 0 x) (deriv (C.Γ 0) x) = 1 at h1
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact ⟨C, hΦ_holo, hΦ_real, hΦ_bd, hjet, hIcc_eq, hIoo_eq, hdet_ne⟩

/-- Two-mark complex-box Lipschitz bound for `markPhiC`. -/
lemma markPhiC_two_curve_lip (hR : 0 < R) (hR23 : RegularProfilesProp)
    {u u' : MarkCode} (hu : u ∈ markGoodMark γ D_24 frameFamily)
    (hu' : u' ∈ markGoodMark γ D_24 frameFamily)
    (hchart : markChartIdx γ R frameFamily hB_ana hB_det u' =
      markChartIdx γ R frameFamily hB_ana hB_det u) :
    ∀ w ∈ openComplexBox R (markRChart γ R frameFamily hB_ana hB_det
        (markChartIdx γ R frameFamily hB_ana hB_det u)),
      ‖markPhiC γ R D_24 frameFamily hB_ana hB_det u' w -
        markPhiC γ R D_24 frameFamily hB_ana hB_det u w‖ ≤
      markLChart γ R frameFamily hB_ana hB_det (markChartIdx γ R frameFamily hB_ana hB_det u) *
        ‖markJet γ u' - markJet γ u‖ := by
  have hph := hu.2.2.choose
  have hph' := hu'.2.2.choose
  obtain ⟨halt, hph_eq, hfIdx_eq⟩ := same_markChartIdx_eq hB_ana hB_det hph hph' hchart
  obtain ⟨hdec_alt, hdec_fIdx, hdec_cIdx⟩ := decode_markChartIdx hB_ana hB_det hph
  obtain ⟨_, _, hdec_cIdx'⟩ := decode_markChartIdx hB_ana hB_det hph'
  rcases u with ⟨fIdx, isAlt, A, a_m, ph, qp, E, Y⟩
  rcases u' with ⟨fIdx', isAlt', A', a_m', ph', qp', E', Y'⟩
  dsimp only [markFIdx, markIsAlt, markPhase] at halt hph_eq hfIdx_eq
  rcases halt.symm with rfl; rcases hph_eq.symm with rfl; rcases hfIdx_eq.symm with rfl
  let u : MarkCode := (fIdx, isAlt, A, a_m, ph, qp, E, Y)
  let u' : MarkCode := (fIdx, isAlt, A', a_m', ph, qp', E', Y')
  set d := markSched γ isAlt
  set i₀ : Fin d.period := ⟨ph, hph⟩
  set z₀ := canonicalRadianLift qp
  set z₀' := canonicalRadianLift qp'
  have hcIdx_eq : chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A', i₀, z₀', E', Y') =
      chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y) := by
    have h1 := hdec_cIdx'.symm
    rw [hchart] at h1
    exact h1.trans hdec_cIdx
  have hgood := hu.2.2.choose_spec.2.2
  have hE_eq := hu.2.2.choose_spec.2.1
  let χ₀ : ℝ := hgood.1.2.choose
  have hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ₀ := by
    rw [radianLiftProj_canonicalRadianLift]
    exact (congrArg (fun e => IsScheduleRegular A d (i₀, qp) e Y χ₀) hE_eq).mpr hgood.1.2.choose_spec
  have hbr : (frameFamily fIdx A).det * det2 E Y = 1 :=
    (congrArg (fun e => (frameFamily fIdx A).det * det2 e Y = 1) hE_eq).mpr hgood.1.1
  have hgood' := hu'.2.2.choose_spec.2.2
  have hE_eq' := hu'.2.2.choose_spec.2.1
  let χ₀' : ℝ := hgood'.1.2.choose
  have hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z₀') E' Y' χ₀' := by
    rw [radianLiftProj_canonicalRadianLift]
    exact (congrArg (fun e => IsScheduleRegular A' d (i₀, qp') e Y' χ₀') hE_eq').mpr hgood'.1.2.choose_spec
  have hbr' : (frameFamily fIdx A').det * det2 E' Y' = 1 :=
    (congrArg (fun e => (frameFamily fIdx A').det * det2 e Y' = 1) hE_eq').mpr hgood'.1.1
  obtain ⟨⟨C, _, _⟩, _, _, _⟩ :=
    (hR23.1 d A (frameFamily fIdx A) hu.1 (hB_det fIdx A hu.1)).1 (i₀, radianLiftProj z₀) z₀ E Y χ₀ rfl hreg hbr
  obtain ⟨⟨C', _, _⟩, _, _, _⟩ :=
    (hR23.1 d A' (frameFamily fIdx A') hu'.1 (hB_det fIdx A' hu'.1)).1 (i₀, radianLiftProj z₀') z₀' E' Y' χ₀' rfl hreg' hbr'
  have hrk_eq : markRChart γ R frameFamily hB_ana hB_det
      (markChartIdx γ R frameFamily hB_ana hB_det u) =
      chartBoxRad d R (hB_ana fIdx) (hB_det fIdx)
        (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) :=
    markRChart_eq_of_decode hB_ana hB_det hdec_alt hdec_fIdx hdec_cIdx
  have hLk_eq : markLChart γ R frameFamily hB_ana hB_det
      (markChartIdx γ R frameFamily hB_ana hB_det u) =
      7 * chartBoxLip d R (hB_ana fIdx) (hB_det fIdx)
        (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) :=
    markLChart_eq_of_decode hB_ana hB_det hdec_alt hdec_fIdx hdec_cIdx
  have hlip := chartBin_two_curve_box_lip hR (hB_ana fIdx) (hB_det fIdx)
    hu.1 hu'.1 (norm2_canonicalRadianLift_le_ten qp) (norm2_canonicalRadianLift_le_ten qp')
    hreg hreg' hbr hbr' C C' rfl hcIdx_eq
  have hq2 : (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) =
      borelGammaDeriv2 A d (ph : ℤ) z₀ Y := by
    have hfun : borelGamma A d (ph : ℤ) z₀ Y 0 = C.Γ 0 :=
      funext ((borelGamma_eq_of_regular hR23 hu.1 (hB_det fIdx A hu.1) hbr hreg).2 C 0)
    unfold borelGammaDeriv2; rw [hfun]
    exact Prod.ext
      (borelIterDeriv_eq_iteratedDeriv (fun s _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial)) 2 0).symm
      (borelIterDeriv_eq_iteratedDeriv (fun s _ => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial)) 2 0).symm
  have hq2' : (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0) =
      borelGammaDeriv2 A' d (ph : ℤ) z₀' Y' := by
    have hfun : borelGamma A' d (ph : ℤ) z₀' Y' 0 = C'.Γ 0 :=
      funext ((borelGamma_eq_of_regular hR23 hu'.1 (hB_det fIdx A' hu'.1) hbr' hreg').2 C' 0)
    unfold borelGammaDeriv2; rw [hfun]
    exact Prod.ext
      (borelIterDeriv_eq_iteratedDeriv (fun s _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (C'.analytic 0 s trivial)) 2 0).symm
      (borelIterDeriv_eq_iteratedDeriv (fun s _ => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (C'.analytic 0 s trivial)) 2 0).symm
  intro w hw
  have hw' : w ∈ openComplexBox R (markRChart γ R frameFamily hB_ana hB_det
      (markChartIdx γ R frameFamily hB_ana hB_det u')) := by rwa [hchart]
  have hphi_u : markPhiC γ R D_24 frameFamily hB_ana hB_det u w =
      curvePhiC (frameFamily fIdx A)
        (SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hu.1 (hB_det fIdx A hu.1)
          (z := (i₀, radianLiftProj z₀)) rfl hreg hbr) w := by
    dsimp [markPhiC]; split_ifs with h1
    · rfl
    · exact (h1 hu).elim
  have hphi_u' : markPhiC γ R D_24 frameFamily hB_ana hB_det u' w =
      curvePhiC (frameFamily fIdx A')
        (SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hu'.1 (hB_det fIdx A' hu'.1)
          (z := (i₀, radianLiftProj z₀')) rfl hreg' hbr') w := by
    dsimp [markPhiC]; split_ifs with h1
    · rfl
    · exact (h1 hu').elim
  rw [hphi_u, hphi_u', hLk_eq]
  have hlip_w := hlip w (hrk_eq ▸ hw)
  have hdj := d_jet_le_seven_norm_markJet (γ := γ) (u := u) (u' := u') hph hph' hq2 hq2'
  rw [C'.vel0, C.vel0] at hlip_w
  have hLnn := chartBoxLip_nonneg d hR (hB_ana fIdx) (hB_det fIdx)
    (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y))
  calc _ ≤ chartBoxLip d R (hB_ana fIdx) (hB_det fIdx)
          (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) *
          (7 * ‖markJet γ u' - markJet γ u‖) := hlip_w.trans (mul_le_mul_of_nonneg_left hdj hLnn)
    _ = _ := by ring

/-! ## 3. Measurability of `markPhiC` and its derivatives on `Icc (-R) R` -/

lemma measurable_markPhiC_all (hR : 0 < R) (hD24 : D_24.Countable) (hR23 : RegularProfilesProp) :
    (∀ w : ℂ, Measurable (fun u : MarkCode => markPhiC γ R D_24 frameFamily hB_ana hB_det u w)) ∧
    Measurable (fun p : MarkCode × ℝ =>
      if p.1 ∈ markGoodMark γ D_24 frameFamily ∧ p.2 ∈ Icc (-R) R then
        markPhiC γ R D_24 frameFamily hB_ana hB_det p.1 (p.2 : ℂ) else 0) ∧
    Measurable (fun p : MarkCode × ℝ =>
      if p.1 ∈ markGoodMark γ D_24 frameFamily ∧ p.2 ∈ Icc (-R) R then
        deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det p.1) (p.2 : ℂ) else 0) ∧
    Measurable (fun p : MarkCode × ℝ =>
      if p.1 ∈ markGoodMark γ D_24 frameFamily ∧ p.2 ∈ Icc (-R) R then
        deriv (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det p.1)) (p.2 : ℂ) else 0) := by
  have hGM := measurableSet_markGoodMark γ D_24 frameFamily hB_ana hD24
  have hCI := measurable_markChartIdx γ R frameFamily hB_ana hB_det
  have hJet := measurable_markJet γ
  have hEval : ∀ w : ℂ, Measurable (fun u : MarkCode => markPhiC γ R D_24 frameFamily hB_ana hB_det u w) := by
    intro w
    let A : ℕ → Set MarkCode := fun k =>
      { u | u ∈ markGoodMark γ D_24 frameFamily ∧
        markChartIdx γ R frameFamily hB_ana hB_det u = k ∧
        w ∈ openComplexBox R (markRChart γ R frameFamily hB_ana hB_det k) }
    refine measurable_of_piecewise_lipschitz_factor (A := A) (φ := markJet γ)
      (fun k => hGM.inter ((hCI (measurableSet_singleton k)).inter (MeasurableSet.const _)))
      (fun {k₁ k₂} hne => disjoint_left.mpr fun u h1 h2 => hne (h1.2.1.symm.trans h2.2.1))
      hJet ?_ ?_
    · intro u hu_not
      by_cases hu : u ∈ markGoodMark γ D_24 frameFamily
      · by_cases hw : w ∈ openComplexBox R (markRChart γ R frameFamily hB_ana hB_det
            (markChartIdx γ R frameFamily hB_ana hB_det u))
        · exact (hu_not (mem_iUnion.mpr ⟨markChartIdx γ R frameFamily hB_ana hB_det u, hu, rfl, hw⟩)).elim
        · dsimp [markPhiC]; simp [hu, hw]
      · dsimp [markPhiC]; simp [hu]
    · intro k
      refine ⟨markLChart γ R frameFamily hB_ana hB_det k, markLChart_nonneg hB_ana hB_det hR k, ?_⟩
      intro u hu u' hu'
      rw [dist_eq_norm, ← hu.2.1]
      exact markPhiC_two_curve_lip hB_ana hB_det hR hR23 hu.1 hu'.1
        (hu'.2.1.trans hu.2.1.symm) w (hu.2.1 ▸ hu.2.2)
  let Ak : ℕ → Set (MarkCode × ℝ) := fun k =>
    { p : MarkCode × ℝ | p.1 ∈ markGoodMark γ D_24 frameFamily ∧
      markChartIdx γ R frameFamily hB_ana hB_det p.1 = k ∧ p.2 ∈ Icc (-R) R }
  have hAk_meas : ∀ k, MeasurableSet (Ak k) := fun k =>
    (measurable_fst hGM).inter (((hCI.comp measurable_fst) (measurableSet_singleton k)).inter
      (measurable_snd measurableSet_Icc))
  have hAk_disj : ∀ {k₁ k₂}, k₁ ≠ k₂ → Disjoint (Ak k₁) (Ak k₂) := fun hne =>
    disjoint_left.mpr fun p h1 h2 => hne (h1.2.1.symm.trans h2.2.1)
  have hφ : Measurable (fun p : MarkCode × ℝ => (markJet γ p.1, p.2)) :=
    (hJet.comp measurable_fst).prodMk measurable_snd
  have hlip_all : ∀ k, ∀ p ∈ Ak k, ∀ p' ∈ Ak k,
      let r := markRChart γ R frameFamily hB_ana hB_det k
      let L := markLChart γ R frameFamily hB_ana hB_det k
      (‖markPhiC γ R D_24 frameFamily hB_ana hB_det p'.1 (p'.2 : ℂ) -
          markPhiC γ R D_24 frameFamily hB_ana hB_det p.1 (p.2 : ℂ)‖ ≤
        (L + L / (r / 4)) * dist (markJet γ p'.1, p'.2) (markJet γ p.1, p.2)) ∧
      (‖deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det p'.1) (p'.2 : ℂ) -
          deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det p.1) (p.2 : ℂ)‖ ≤
        (L / (r / 4) + L / (r / 4) ^ 2) * dist (markJet γ p'.1, p'.2) (markJet γ p.1, p.2)) ∧
      (‖deriv (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det p'.1)) (p'.2 : ℂ) -
          deriv (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det p.1)) (p.2 : ℂ)‖ ≤
        (L / (r / 4) ^ 2 + L / (r / 4) ^ 3) * dist (markJet γ p'.1, p'.2) (markJet γ p.1, p.2)) := by
    intro k p hp p' hp'
    obtain ⟨_, hhol, _, hbd, _⟩ := markPhiC_single_curve_props hB_ana hB_det hR hR23 hp.1
    obtain ⟨_, hhol', _⟩ := markPhiC_single_curve_props hB_ana hB_det hR hR23 hp'.1
    have hlip := markPhiC_two_curve_lip hB_ana hB_det hR hR23 hp.1 hp'.1 (hp'.2.1.trans hp.2.1.symm)
    rw [hp.2.1] at hhol hbd hlip; rw [hp'.2.1] at hhol'
    have hres := holomorphic_box_iteratedDeriv_lip hR (markRChart_pos (γ := γ) hB_ana hB_det k)
      (markLChart_nonneg (γ := γ) hB_ana hB_det hR k) (norm_nonneg (markJet γ p'.1 - markJet γ p.1))
      hhol hhol' hbd hlip hp.2.2 hp'.2.2
    simpa [Prod.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hres
  have hzero : ∀ (F : MarkCode → ℝ → (Fin 5 → ℂ)),
      ∀ p : MarkCode × ℝ, p ∉ ⋃ k, Ak k →
        (if p.1 ∈ markGoodMark γ D_24 frameFamily ∧ p.2 ∈ Icc (-R) R then F p.1 p.2 else 0) = 0 :=
    fun F p hp => by
      split_ifs with h
      · exact (hp (mem_iUnion.mpr ⟨markChartIdx γ R frameFamily hB_ana hB_det p.1, h.1, rfl, h.2⟩)).elim
      · rfl
  refine ⟨hEval, ?_, ?_, ?_⟩
  · refine measurable_of_piecewise_lipschitz_factor (A := Ak) hAk_meas hAk_disj hφ
      (hzero (fun u x => markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ))) fun k =>
      let r := markRChart γ R frameFamily hB_ana hB_det k
      let L := markLChart γ R frameFamily hB_ana hB_det k
      have hr : 0 < r := markRChart_pos (γ := γ) hB_ana hB_det k
      have hL : 0 ≤ L := markLChart_nonneg (γ := γ) hB_ana hB_det hR k
      ⟨L + L / (r / 4), add_nonneg hL (div_nonneg hL (by linarith)),
       fun p hp p' hp' => by simp only [hp.1, hp.2.2, hp'.1, hp'.2.2, and_self, ↓reduceIte]; exact (hlip_all k p hp p' hp').1⟩
  · refine measurable_of_piecewise_lipschitz_factor (A := Ak) hAk_meas hAk_disj hφ
      (hzero (fun u x => deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ))) fun k =>
      let r := markRChart γ R frameFamily hB_ana hB_det k
      let L := markLChart γ R frameFamily hB_ana hB_det k
      have hr : 0 < r := markRChart_pos (γ := γ) hB_ana hB_det k
      have hL : 0 ≤ L := markLChart_nonneg (γ := γ) hB_ana hB_det hR k
      ⟨L / (r / 4) + L / (r / 4) ^ 2,
       add_nonneg (div_nonneg hL (by linarith)) (div_nonneg hL (sq_nonneg _)),
       fun p hp p' hp' => by simp only [hp.1, hp.2.2, hp'.1, hp'.2.2, and_self, ↓reduceIte]; exact (hlip_all k p hp p' hp').2.1⟩
  · refine measurable_of_piecewise_lipschitz_factor (A := Ak) hAk_meas hAk_disj hφ
      (hzero (fun u x => deriv (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u)) (x : ℂ))) fun k =>
      let r := markRChart γ R frameFamily hB_ana hB_det k
      let L := markLChart γ R frameFamily hB_ana hB_det k
      have hr : 0 < r := markRChart_pos (γ := γ) hB_ana hB_det k
      have hL : 0 ≤ L := markLChart_nonneg (γ := γ) hB_ana hB_det hR k
      ⟨L / (r / 4) ^ 2 + L / (r / 4) ^ 3,
       add_nonneg (div_nonneg hL (sq_nonneg _)) (div_nonneg hL (pow_nonneg (by linarith) 3)),
       fun p hp p' hp' => by simp only [hp.1, hp.2.2, hp'.1, hp'.2.2, and_self, ↓reduceIte]; exact (hlip_all k p hp p' hp').2.2⟩

end MarkedPhiC

end SmallParameterStandardMap.R27.Step8
