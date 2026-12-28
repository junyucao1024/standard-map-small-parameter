module

public import SmallParameterStandardMap.Convergence.R27.Step8a1b2b_MarkedPhiC
public import SmallParameterStandardMap.Convergence.R27.Step4b_ChartCutoffs

@[expose] public section

/-!
# R27 Step 8a1b2c: Full `R25ChartSystem R MarkCode` Assembly

Assembles `mkMarkedChartSystem : R25ChartSystem R MarkCode` from `Step8a1b2b_MarkedPhiC`,
`past_lipschitz_and_secant_part3`, and `variable_scale_rigidity_test`, and exports
`mkMarkedChartSystem_frameDet_lip` and `mkMarkedChartSystem_F_val_eq` for `Step8a_MarkedGridBridge`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory Filter Set Metric Topology
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4

section MarkedChartSystem

variable {γ R : ℝ} {D_24 : Set ℝ}
variable {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
variable (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
variable (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)

lemma markLPast_eq_of_decode {k M : ℕ} {isAlt : Bool} {fIdx cIdx : ℕ}
    (h1 : decodeChartIsAlt k = isAlt) (h2 : decodeChartFIdx k = fIdx) (h3 : decodeChartCIdx k = cIdx) :
    markLPast γ R frameFamily hB_ana hB_det k M =
      7 * max (pastLipOf (markSched γ isAlt) R (hB_ana fIdx) (hB_det fIdx) cIdx M) 0 := by
  subst h1; subst h2; subst h3; rfl

lemma markFrameDetLip_eq_of_decode {k idx : ℕ} {fIdx : ℕ}
    (h2 : decodeChartFIdx k = fIdx) (h3 : decodeChartCIdx k = idx + 1) :
    markFrameDetLip frameFamily hB_ana hB_det k =
      binKBOf (hB_ana fIdx) (hB_det fIdx) ((Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx).1 := by
  unfold markFrameDetLip; rw [h3]; dsimp only; subst h2; rfl

lemma markMCut_eq_of_lt {u : MarkCode} (hph : markPhase u < (markSched γ (markIsAlt u)).period) (x : ℝ) :
    markMCut γ R frameFamily hB_ana hB_det u x =
      mCutOf (markSched γ (markIsAlt u)) R (hB_ana (markFIdx u)) (hB_det (markFIdx u))
        ((markA u, ⟨markPhase u, hph⟩, canonicalRadianLift (markQP u), markE u, markY u), x) := by
  dsimp only [markMCut]; split_ifs; rfl

/-- Helper unpacking `(u, x) ∈ markGoodEval` into `CanonicalStableCurve`, `c_coeff`, `e_x`, and `W_form`. -/
lemma markGoodEval_unpack
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (hR23 : RegularProfilesProp)
    {u : MarkCode} {x : ℝ} (he : (u, x) ∈ markGoodEval γ D_24 frameFamily) :
    let hu := he.1
    let hph := hu.2.2.choose
    let d := markSched γ (markIsAlt u)
    let i₀ : Fin d.period := ⟨markPhase u, hph⟩
    let z₀ := canonicalRadianLift (markQP u)
    let B := frameFamily (markFIdx u) (markA u)
    let e_x := borelCurveE B (markA u) d i₀ z₀ (markY u) x
    ∃ (χ₀ χ_x : ℝ) (C : CanonicalStableCurve (markA u) d i₀.val z₀ (markE u) (markY u) B.det),
      IsScheduleRegular (markA u) d (i₀, radianLiftProj z₀) (markE u) (markY u) χ₀ ∧
      B.det * det2 (markE u) (markY u) = 1 ∧
      IsScheduleRegular (markA u) d (i₀, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x ∧
      B.det * det2 e_x (deriv (C.Γ 0) x) = 1 ∧
      markCCoeff γ frameFamily u x = B.det * det2 (curveCompSeq B C 0 x) e_x ∧
      e_x = curveCompSeq B C 0 x + markCCoeff γ frameFamily u x • deriv (C.Γ 0) x ∧
      (∀ (V : ℝ × ℝ) (a : ℝ), markWForm γ frameFamily u x (V, a) =
        scheduleSignedSecant (markA u) d i₀.val (C.Γ 0 x) e_x V a) := by
  intro hu hph d i₀ z₀ B e_x
  have hA := hu.1
  have hBdet := hB_det (markFIdx u) (markA u) hA
  have hgood := hu.2.2.choose_spec.2.2
  have hE_eq := hu.2.2.choose_spec.2.1
  let χ₀ : ℝ := hgood.1.2.choose
  have hreg : IsScheduleRegular (markA u) d (i₀, radianLiftProj z₀) (markE u) (markY u) χ₀ := by
    rw [radianLiftProj_canonicalRadianLift]
    exact (congrArg (fun e => IsScheduleRegular (markA u) d (i₀, markQP u) e (markY u) χ₀)
      hE_eq).mpr hgood.1.2.choose_spec
  have hbr : B.det * det2 (markE u) (markY u) = 1 :=
    (congrArg (fun e => B.det * det2 e (markY u) = 1) hE_eq).mpr hgood.1.1
  obtain ⟨⟨C, _, _⟩, _, _, _⟩ :=
    (hR23.1 d (markA u) B hA hBdet).1 (i₀, radianLiftProj z₀) z₀ (markE u) (markY u) χ₀ rfl hreg hbr
  have hΓ_eq := (borelGamma_eq_of_regular hR23 hA hBdet hbr hreg).2 C 0 x
  have hy_eq := (borelShearSeries_eq_of_regular hR23 hA hBdet hbr hreg C).1 0 x
  obtain ⟨_, hbr_x0, χ_x, hreg_x0⟩ := he.2
  rw [hΓ_eq, hy_eq] at hreg_x0; rw [hy_eq] at hbr_x0
  have hsf : safeBFam (frameFamily (markFIdx u)) (markA u) = B := by
    dsimp [safeBFam, B]; split_ifs with h
    · rfl
    · exact (h hA).elim
  have hcc_eq : markCCoeff γ frameFamily u x = B.det * det2 (curveCompSeq B C 0 x) e_x := by
    dsimp [markCCoeff]; split_ifs with h
    · rw [hsf]; unfold borelCurveCoeffC; rw [hΓ_eq, hy_eq]
      exact (borelExpandingE_eq_of_regular hBdet hreg_x0 hbr_x0).2.1
    · exact (h hph).elim
  have he_dec : e_x = curveCompSeq B C 0 x + markCCoeff γ frameFamily u x • deriv (C.Γ 0) x := by
    have h1 : e_x = borelExpandingE B (markA u) d (i₀, radianLiftProj (C.Γ 0 x)) (deriv (C.Γ 0) x) := by
      unfold e_x borelCurveE; rw [hΓ_eq, hy_eq]
    rw [h1, borelExpandingE, hcc_eq]
    rw [(borelExpandingE_eq_of_regular hBdet hreg_x0 hbr_x0).2.1]; rfl
  obtain ⟨hW_sum, hW_lin⟩ := scheduleSignedSecant_summable_and_linear hA hBdet hreg_x0 hbr_x0
  have hWb : ∀ (V₀ : ℝ × ℝ) (a₀ : ℝ), markWBasis γ frameFamily u x V₀ a₀ =
      scheduleSignedSecant (markA u) d i₀.val (C.Γ 0 x) e_x V₀ a₀ := fun V₀ a₀ => by
    dsimp [markWBasis]; split_ifs with h
    · rw [hsf, hΓ_eq]; exact (hW_sum V₀ a₀).hasSum.tendsto_sum_nat.limUnder_eq
    · exact (h hph).elim
  refine ⟨χ₀, χ_x, C, hreg, hbr, hreg_x0, hbr_x0, hcc_eq, he_dec, fun V a => ?_⟩
  change V.1 * markWBasis γ frameFamily u x (1, 0) 0 + V.2 * markWBasis γ frameFamily u x (0, 1) 0 +
      a * markWBasis γ frameFamily u x (0, 0) 1 = _
  rw [hWb, hWb, hWb]
  have h1 := hW_lin (1, 0) (0, 1) 0 0 V.1 V.2
  have h2 := hW_lin (V.1 • (1, 0) + V.2 • (0, 1)) (0, 0) (V.1 * 0 + V.2 * 0) 1 1 a
  have hV : (1 : ℝ) • (V.1 • ((1 : ℝ), (0 : ℝ)) + V.2 • (0, 1)) + a • (0, 0) = V := by ext <;> simp
  have ha : (1 : ℝ) * (V.1 * 0 + V.2 * 0) + a * 1 = a := by ring
  rw [hV, ha, one_mul, h1] at h2; exact h2.symm

lemma mark_c_lip (hR : 0 < R) (hR23 : RegularProfilesProp)
    {u u' : MarkCode} {x x' : ℝ} {k M : ℕ}
    (hu : u ∈ markGoodMark γ D_24 frameFamily) (hu' : u' ∈ markGoodMark γ D_24 frameFamily)
    (he : (u, x) ∈ markGoodEval γ D_24 frameFamily) (he' : (u', x') ∈ markGoodEval γ D_24 frameFamily)
    (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R)
    (hk : markChartIdx γ R frameFamily hB_ana hB_det u = k)
    (hk' : markChartIdx γ R frameFamily hB_ana hB_det u' = k)
    (hm : markMCut γ R frameFamily hB_ana hB_det u x ≤ M)
    (hm' : markMCut γ R frameFamily hB_ana hB_det u' x' ≤ M) :
    |markCCoeff γ frameFamily u' x' - markCCoeff γ frameFamily u x| ≤
      markLPast γ R frameFamily hB_ana hB_det k M * (‖markJet γ u' - markJet γ u‖ + |x' - x|) := by
  have hph := hu.2.2.choose; have hph' := hu'.2.2.choose
  obtain ⟨halt, hph_eq, hfIdx_eq⟩ := same_markChartIdx_eq hB_ana hB_det hph hph' (hk'.trans hk.symm)
  obtain ⟨hdec_alt, hdec_fIdx, hdec_cIdx⟩ := decode_markChartIdx hB_ana hB_det hph
  obtain ⟨_, _, hdec_cIdx'⟩ := decode_markChartIdx hB_ana hB_det hph'
  rcases u with ⟨fIdx, isAlt, A, a_m, ph, qp, E, Y⟩
  rcases u' with ⟨fIdx', isAlt', A', a_m', ph', qp', E', Y'⟩
  dsimp only [markFIdx, markIsAlt, markPhase] at halt hph_eq hfIdx_eq
  rcases halt.symm with rfl; rcases hph_eq.symm with rfl; rcases hfIdx_eq.symm with rfl
  let u : MarkCode := (fIdx, isAlt, A, a_m, ph, qp, E, Y)
  let u' : MarkCode := (fIdx, isAlt, A', a_m', ph, qp', E', Y')
  obtain ⟨χ₀, χ_x, C, hreg, hbr, hreg_x, hbr_x, hcc, _, _⟩ := markGoodEval_unpack hB_det hR23 he
  obtain ⟨χ₀', χ_x', C', hreg', hbr', hreg_x', hbr_x', hcc', _, _⟩ := markGoodEval_unpack hB_det hR23 he'
  set d := markSched γ isAlt; set i₀ : Fin d.period := ⟨ph, hph⟩
  set z₀ := canonicalRadianLift qp; set z₀' := canonicalRadianLift qp'
  have hcIdx_eq' : chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A', i₀, z₀', E', Y') =
      chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y) := by
    have h1 := hdec_cIdx'.symm; rw [hk', ← hk] at h1; exact h1.trans hdec_cIdx
  have hm1 : mCutOf d R (hB_ana fIdx) (hB_det fIdx) ((A, i₀, z₀, E, Y), x) ≤ M := by
    rw [markMCut_eq_of_lt (u := u) hB_ana hB_det hph x] at hm; exact hm
  have hm1' : mCutOf d R (hB_ana fIdx) (hB_det fIdx) ((A', i₀, z₀', E', Y'), x') ≤ M := by
    rw [markMCut_eq_of_lt (u := u') hB_ana hB_det hph' x'] at hm'; exact hm'
  have hpart3 := (past_lipschitz_and_secant_part3 hR (hB_ana fIdx) (hB_det fIdx)
    (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) M A i₀ z₀ E Y χ₀ C x _ χ_x
    hu.1 hx hreg hbr rfl hreg_x hbr_x).2.2.1 hm1 A' z₀' E' Y' χ₀' C' x' _ χ_x'
    hu'.1 hx' hreg' hbr' hcIdx_eq' hm1' hreg_x' hbr_x'
  rw [hcc, hcc']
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
  have hdj := d_jet_le_seven_norm_markJet (γ := γ) (u := u) (u' := u') hph hph' hq2 hq2'
  dsimp only [u, u', markA, markQP, markY] at hdj
  have hdarg_le : |A' - A| + norm2 (z₀' - z₀) + norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) +
      norm2 ((iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0) -
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) + |x' - x| ≤
      7 * (‖markJet γ (fIdx, isAlt, A', a_m', ph, qp', E', Y') -
        markJet γ (fIdx, isAlt, A, a_m, ph, qp, E, Y)‖ + |x' - x|) := by
    rw [C'.vel0, C.vel0]; dsimp only [markY] at *; linarith [abs_nonneg (x' - x)]
  have hLp_le : pastLipOf d R (hB_ana fIdx) (hB_det fIdx)
      (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) M ≤
      max (pastLipOf d R (hB_ana fIdx) (hB_det fIdx)
        (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) M) 0 := le_max_left _ _
  have hdarg_nn : 0 ≤ |A' - A| + norm2 (z₀' - z₀) + norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) +
      norm2 ((iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0) -
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) + |x' - x| :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hLp_eq : markLPast γ R frameFamily hB_ana hB_det k M =
      7 * max (pastLipOf d R (hB_ana fIdx) (hB_det fIdx)
        (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) M) 0 :=
    markLPast_eq_of_decode hB_ana hB_det (hk ▸ hdec_alt) (hk ▸ hdec_fIdx) (hk ▸ hdec_cIdx)
  rw [hLp_eq]
  calc _ ≤ max (pastLipOf d R (hB_ana fIdx) (hB_det fIdx)
            (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) M) 0 * _ :=
          hpart3.2.trans (mul_le_mul_of_nonneg_right hLp_le hdarg_nn)
    _ ≤ max (pastLipOf d R (hB_ana fIdx) (hB_det fIdx)
            (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y)) M) 0 *
          (7 * (‖markJet γ (fIdx, isAlt, A', a_m', ph, qp', E', Y') -
            markJet γ (fIdx, isAlt, A, a_m, ph, qp, E, Y)‖ + |x' - x|)) :=
        mul_le_mul_of_nonneg_left hdarg_le (le_max_right _ _)
    _ = _ := by ring

private structure SecantUnpackN {γ R : ℝ} {D_24 : Set ℝ}
    {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (d : SineSchedule) (fIdx : ℕ) (i₀ : Fin d.period) (k_c M : ℕ)
    (u_n : MarkCode) (x_n : ℝ) where
  χ_n : ℝ
  χx_n : ℝ
  C_n : CanonicalStableCurve (markA u_n) d i₀.val
    (canonicalRadianLift (markQP u_n)) (markE u_n) (markY u_n)
    (frameFamily fIdx (markA u_n)).det
  e_n : ℝ × ℝ
  hreg_n : IsScheduleRegular (markA u_n) d
    (i₀, radianLiftProj (canonicalRadianLift (markQP u_n)))
    (markE u_n) (markY u_n) χ_n
  hbr_n : (frameFamily fIdx (markA u_n)).det * det2 (markE u_n) (markY u_n) = 1
  hc_eq : chartIdxOf d R (hB_ana fIdx) (hB_det fIdx)
    (markA u_n, i₀, canonicalRadianLift (markQP u_n), markE u_n, markY u_n) = k_c
  hm_n : mCutOf d R (hB_ana fIdx) (hB_det fIdx)
    ((markA u_n, i₀, canonicalRadianLift (markQP u_n), markE u_n, markY u_n), x_n) ≤ M
  hregx_n : IsScheduleRegular (markA u_n) d
    (i₀, radianLiftProj (C_n.Γ 0 x_n)) e_n (deriv (C_n.Γ 0) x_n) χx_n
  hbrx_n : (frameFamily fIdx (markA u_n)).det * det2 e_n (deriv (C_n.Γ 0) x_n) = 1
  hΓ_n : ((markPhiC γ R D_24 frameFamily hB_ana hB_det u_n (x_n : ℂ) 0).re,
    (markPhiC γ R D_24 frameFamily hB_ana hB_det u_n (x_n : ℂ) 1).re) = C_n.Γ 0 x_n
  he_n : ((markPhiC γ R D_24 frameFamily hB_ana hB_det u_n (x_n : ℂ) 2).re,
    (markPhiC γ R D_24 frameFamily hB_ana hB_det u_n (x_n : ℂ) 3).re) +
    markCCoeff γ frameFamily u_n x_n •
      ((deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u_n) (x_n : ℂ) 0).re,
        (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u_n) (x_n : ℂ) 1).re) = e_n
  hq2_n : (iteratedDeriv 2 (fun s => (C_n.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C_n.Γ 0 s).2) 0) =
    borelGammaDeriv2 (markA u_n) d (i₀.val : ℤ)
      (canonicalRadianLift (markQP u_n)) (markY u_n)

private lemma mark_secant_unpack_n (hR : 0 < R) (hR23 : RegularProfilesProp)
    {u u_n : MarkCode} {x_n : ℝ} {k k_c M : ℕ}
    (hu : u ∈ markGoodMark γ D_24 frameFamily)
    (hk : markChartIdx γ R frameFamily hB_ana hB_det u = k)
    (hk_c : chartIdxOf (markSched γ (markIsAlt u)) R (hB_ana (markFIdx u)) (hB_det (markFIdx u))
      (markA u, ⟨markPhase u, hu.2.2.choose⟩, canonicalRadianLift (markQP u), markE u, markY u) = k_c)
    (hu_n : u_n ∈ markGoodMark γ D_24 frameFamily)
    (he_n : (u_n, x_n) ∈ markGoodEval γ D_24 frameFamily)
    (hx_n : x_n ∈ Icc (-R) R)
    (hk_n : markChartIdx γ R frameFamily hB_ana hB_det u_n = k)
    (hm_n : markMCut γ R frameFamily hB_ana hB_det u_n x_n ≤ M) :
    Nonempty (SecantUnpackN (γ := γ) (R := R) (D_24 := D_24) hB_ana hB_det
      (markSched γ (markIsAlt u)) (markFIdx u) ⟨markPhase u, hu.2.2.choose⟩ k_c M u_n x_n) := by
  have hph := hu.2.2.choose
  set d := markSched γ (markIsAlt u); set i₀ : Fin d.period := ⟨markPhase u, hph⟩
  set fIdx := markFIdx u
  obtain ⟨_, _, hdec_cIdx⟩ := decode_markChartIdx (R := R) hB_ana hB_det hph
  have hsame := same_markChartIdx_eq hB_ana hB_det hph hu_n.2.2.choose (hk_n.trans hk.symm)
  rcases u_n with ⟨fIdx', isAlt', A', a_m', ph', qp', E', Y'⟩
  dsimp only [markFIdx, markIsAlt, markPhase] at hsame
  rcases hsame with ⟨rfl, rfl, rfl⟩
  let u_n : MarkCode := (fIdx, markIsAlt u, A', a_m', markPhase u, qp', E', Y')
  obtain ⟨χ_n, χx_n, C_n, hreg_n, hbr_n, hregx_n, hbrx_n, _, he_dec_n, _⟩ :=
    markGoodEval_unpack hB_det hR23 he_n
  obtain ⟨C_pn, _, _, _, _, hIcc_n, _, _⟩ := markPhiC_single_curve_props hB_ana hB_det hR hR23 hu_n
  have hCn_same : C_pn.Γ 0 = C_n.Γ 0 := funext fun s =>
    ((hR23.1 d A' (frameFamily fIdx A') hu_n.1 (hB_det fIdx A' hu_n.1)).1 _ _ _ _ _ rfl hreg_n hbr_n).2.1 C_pn C_n 0 s
  obtain ⟨_, _, hdec_n⟩ := decode_markChartIdx (R := R) hB_ana hB_det (u := u_n) hph
  have hc_eq : chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A', i₀, canonicalRadianLift qp', E', Y') = k_c := by
    have h1 := hdec_n.symm
    change chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A', i₀, canonicalRadianLift qp', E', Y') =
      decodeChartCIdx (markChartIdx γ R frameFamily hB_ana hB_det (u.1, u.2.1, A', a_m', u.2.2.2.2.1, qp', E', Y')) at h1
    rw [hk_n, ← hk] at h1; exact (h1.trans hdec_cIdx).trans hk_c
  have hq2_n : (iteratedDeriv 2 (fun s => (C_n.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C_n.Γ 0 s).2) 0) =
      borelGammaDeriv2 A' d (i₀.val : ℤ) (canonicalRadianLift qp') Y' := by
    have hfun : borelGamma A' d (i₀.val : ℤ) (canonicalRadianLift qp') Y' 0 = C_n.Γ 0 :=
      funext ((borelGamma_eq_of_regular hR23 hu_n.1 (hB_det fIdx A' hu_n.1) hbr_n hreg_n).2 C_n 0)
    unfold borelGammaDeriv2; rw [hfun]
    exact Prod.ext
      (borelIterDeriv_eq_iteratedDeriv (fun s _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (C_n.analytic 0 s trivial)) 2 0).symm
      (borelIterDeriv_eq_iteratedDeriv (fun s _ => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (C_n.analytic 0 s trivial)) 2 0).symm
  have hIn := hIcc_n x_n hx_n
  have hm_n' : mCutOf d R (hB_ana fIdx) (hB_det fIdx)
      ((A', i₀, canonicalRadianLift qp', E', Y'), x_n) ≤ M := by
    change markMCut γ R frameFamily hB_ana hB_det u_n x_n ≤ M at hm_n
    rw [markMCut_eq_of_lt (u := u_n) hB_ana hB_det hph x_n] at hm_n; exact hm_n
  exact ⟨{
    χ_n := χ_n, χx_n := χx_n, C_n := C_n, e_n := _,
    hreg_n := hreg_n, hbr_n := hbr_n, hc_eq := hc_eq, hm_n := hm_n',
    hregx_n := hregx_n, hbrx_n := hbrx_n,
    hΓ_n := by simpa [hCn_same] using hIn.1,
    he_n := by rw [hIn.2.2.1, hIn.2.1]; unfold curveCompSeq; rw [hCn_same]; exact he_dec_n.symm,
    hq2_n := hq2_n }⟩

/-- Opaque-parameter secant convergence core (keeps `d`, `fIdx`, `i₀`, `k_c`, `e_x`, `dat` atomic in kernel `whnf`). -/
private lemma mark_secant_core (hR : 0 < R)
    {d : SineSchedule} {fIdx : ℕ} {i₀ : Fin d.period} {k_c M : ℕ}
    {A : ℝ} {z₀ E Y : ℝ × ℝ} {χ₀ : ℝ}
    (C : CanonicalStableCurve A d i₀.val z₀ E Y (frameFamily fIdx A).det)
    {x : ℝ} {e_x : ℝ × ℝ} {χ_x : ℝ}
    (hA : 0 < A) (hx : x ∈ Icc (-R) R)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ₀)
    (hbr : (frameFamily fIdx A).det * det2 E Y = 1)
    (hk_c : chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y) = k_c)
    (hreg_x : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x)
    (hbr_x : (frameFamily fIdx A).det * det2 e_x (deriv (C.Γ 0) x) = 1)
    (hm0 : mCutOf d R (hB_ana fIdx) (hB_det fIdx) ((A, i₀, z₀, E, Y), x) ≤ M)
    {u_seq : ℕ → MarkCode} {x_seq ρ_seq : ℕ → ℝ} {V : ℝ × ℝ} {a K_lip : ℝ}
    (dat : ∀ n, SecantUnpackN (γ := γ) (R := R) (D_24 := D_24) hB_ana hB_det d fIdx i₀ k_c M (u_seq n) (x_seq n))
    (hAn : ∀ n, 0 < markA (u_seq n)) (hxn : ∀ n, x_seq n ∈ Icc (-R) R) (hρn : ∀ n, ρ_seq n ≠ 0)
    (hdj_n : ∀ n,
      |markA (u_seq n) - A| + norm2 (canonicalRadianLift (markQP (u_seq n)) - z₀) +
        norm2 (deriv ((dat n).C_n.Γ 0) 0 - deriv (C.Γ 0) 0) +
        norm2 ((iteratedDeriv 2 (fun s => ((dat n).C_n.Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => ((dat n).C_n.Γ 0 s).2) 0) -
          (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) +
        |x_seq n - x| ≤ (7 * max K_lip 0) * |ρ_seq n|)
    (hρ_lim : Tendsto ρ_seq atTop (𝓝 0))
    (hV_p3 : Tendsto (fun n => (ρ_seq n)⁻¹ • ((dat n).C_n.Γ 0 (x_seq n) - C.Γ 0 x)) atTop (𝓝 V))
    (ha_lim : Tendsto (fun n => (markA (u_seq n) - A) / (A * ρ_seq n)) atTop (𝓝 a)) :
    Tendsto (fun n => det2 e_x (dat n).e_n / ρ_seq n) atTop
      (𝓝 (scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x V a)) :=
  (past_lipschitz_and_secant_part3 hR (hB_ana fIdx) (hB_det fIdx) k_c M
    A i₀ z₀ E Y χ₀ C x e_x χ_x hA hx hreg hbr hk_c hreg_x hbr_x).2.2.2
    hm0 (fun n => markA (u_seq n)) (fun n => canonicalRadianLift (markQP (u_seq n)))
    (fun n => markE (u_seq n)) (fun n => markY (u_seq n)) (fun n => (dat n).χ_n)
    (fun n => (dat n).C_n) x_seq ρ_seq (fun n => (dat n).e_n) (fun n => (dat n).χx_n)
    V a (7 * max K_lip 0)
    (fun n => ⟨hAn n, hxn n, hρn n, (dat n).hreg_n, (dat n).hbr_n,
      (dat n).hc_eq, (dat n).hm_n, (dat n).hregx_n, (dat n).hbrx_n, hdj_n n⟩)
    hρ_lim hV_p3 ha_lim

lemma mark_secant_test (hR : 0 < R) (hR23 : RegularProfilesProp)
    {u : MarkCode} {x : ℝ} {k M : ℕ}
    (hu : u ∈ markGoodMark γ D_24 frameFamily) (he : (u, x) ∈ markGoodEval γ D_24 frameFamily)
    (hx : x ∈ Icc (-R) R) (hk : markChartIdx γ R frameFamily hB_ana hB_det u = k)
    (hm : markMCut γ R frameFamily hB_ana hB_det u x ≤ M)
    (u_seq : ℕ → MarkCode) (x_seq ρ_seq : ℕ → ℝ) (V : ℝ × ℝ) (a K_lip : ℝ)
    (hseq : ∀ n, u_seq n ∈ markGoodMark γ D_24 frameFamily ∧
      (u_seq n, x_seq n) ∈ markGoodEval γ D_24 frameFamily ∧ x_seq n ∈ Icc (-R) R ∧
      ρ_seq n ≠ 0 ∧ markChartIdx γ R frameFamily hB_ana hB_det (u_seq n) = k ∧
      markMCut γ R frameFamily hB_ana hB_det (u_seq n) (x_seq n) ≤ M ∧
      ‖markJet γ (u_seq n) - markJet γ u‖ + |x_seq n - x| ≤ K_lip * |ρ_seq n|)
    (hρ_lim : Tendsto ρ_seq atTop (𝓝 0))
    (hV_lim : Tendsto (fun n => (ρ_seq n)⁻¹ •
      (((markPhiC γ R D_24 frameFamily hB_ana hB_det (u_seq n) (x_seq n : ℂ) 0).re,
        (markPhiC γ R D_24 frameFamily hB_ana hB_det (u_seq n) (x_seq n : ℂ) 1).re) -
        ((markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 0).re,
          (markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 1).re))) atTop (𝓝 V))
    (ha_lim : Tendsto (fun n => (markA (u_seq n) - markA u) / (markA u * ρ_seq n)) atTop (𝓝 a)) :
    Tendsto (fun n => Step4.det2R (((markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 2).re,
        (markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 3).re) +
        markCCoeff γ frameFamily u x •
          ((deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 0).re,
            (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 1).re))
      (((markPhiC γ R D_24 frameFamily hB_ana hB_det (u_seq n) (x_seq n : ℂ) 2).re,
        (markPhiC γ R D_24 frameFamily hB_ana hB_det (u_seq n) (x_seq n : ℂ) 3).re) +
        markCCoeff γ frameFamily (u_seq n) (x_seq n) •
          ((deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det (u_seq n)) (x_seq n : ℂ) 0).re,
            (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det (u_seq n)) (x_seq n : ℂ) 1).re)) /
        ρ_seq n) atTop (𝓝 (markWForm γ frameFamily u x (V, a))) := by
  have hph := hu.2.2.choose
  obtain ⟨χ₀, χ_x, C, hreg, hbr, hreg_x, hbr_x, _, he_dec, hW_eq⟩ := markGoodEval_unpack hB_det hR23 he
  obtain ⟨C_phi, _, _, _, _, hIcc_u, _, _⟩ := markPhiC_single_curve_props hB_ana hB_det hR hR23 hu
  have hC_same_fun : C_phi.Γ 0 = C.Γ 0 := funext fun s =>
    ((hR23.1 _ _ _ hu.1 (hB_det _ _ hu.1)).1 _ _ _ _ _ rfl hreg hbr).2.1 C_phi C 0 s
  have hIcc_u_x := hIcc_u x hx
  have hEu : ((markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 2).re,
      (markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 3).re) +
      markCCoeff γ frameFamily u x •
        ((deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 0).re,
          (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 1).re) =
      borelCurveE (frameFamily (markFIdx u) (markA u)) (markA u) (markSched γ (markIsAlt u))
        ⟨markPhase u, hph⟩ (canonicalRadianLift (markQP u)) (markY u) x := by
    rw [hIcc_u_x.2.2.1, hIcc_u_x.2.1]; unfold curveCompSeq; rw [hC_same_fun]; exact he_dec.symm
  have hsame_n : ∀ n, markIsAlt (u_seq n) = markIsAlt u ∧ markPhase (u_seq n) = markPhase u ∧
      markFIdx (u_seq n) = markFIdx u := fun n =>
    same_markChartIdx_eq hB_ana hB_det hph (hseq n).1.2.2.choose ((hseq n).2.2.2.2.1.trans hk.symm)
  obtain ⟨k_c, hk_c⟩ : ∃ k_c, chartIdxOf (markSched γ (markIsAlt u)) R
      (hB_ana (markFIdx u)) (hB_det (markFIdx u))
      (markA u, ⟨markPhase u, hph⟩, canonicalRadianLift (markQP u), markE u, markY u) = k_c := ⟨_, rfl⟩
  obtain ⟨dat⟩ : Nonempty (∀ n, SecantUnpackN (γ := γ) (R := R) (D_24 := D_24) hB_ana hB_det
      (markSched γ (markIsAlt u)) (markFIdx u) ⟨markPhase u, hph⟩ k_c M (u_seq n) (x_seq n)) :=
    ⟨fun n => Classical.choice (mark_secant_unpack_n hB_ana hB_det hR hR23 hu hk hk_c (hseq n).1 (hseq n).2.1
      (hseq n).2.2.1 (hseq n).2.2.2.2.1 (hseq n).2.2.2.2.2.1)⟩
  have hq2 : (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) =
      borelGammaDeriv2 (markA u) (markSched γ (markIsAlt u)) (markPhase u : ℤ)
        (canonicalRadianLift (markQP u)) (markY u) := by
    have hfun : borelGamma (markA u) (markSched γ (markIsAlt u)) (markPhase u : ℤ)
        (canonicalRadianLift (markQP u)) (markY u) 0 = C.Γ 0 :=
      funext ((borelGamma_eq_of_regular hR23 hu.1 (hB_det (markFIdx u) (markA u) hu.1) hbr hreg).2 C 0)
    unfold borelGammaDeriv2; rw [hfun]
    exact Prod.ext
      (borelIterDeriv_eq_iteratedDeriv (fun s _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial)) 2 0).symm
      (borelIterDeriv_eq_iteratedDeriv (fun s _ => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial)) 2 0).symm
  have hm0 : mCutOf (markSched γ (markIsAlt u)) R (hB_ana (markFIdx u)) (hB_det (markFIdx u))
      ((markA u, ⟨markPhase u, hph⟩, canonicalRadianLift (markQP u), markE u, markY u), x) ≤ M := by
    rw [markMCut_eq_of_lt (u := u) hB_ana hB_det hph x] at hm; exact hm
  have hdj_n : ∀ n,
      |markA (u_seq n) - markA u| +
        norm2 (canonicalRadianLift (markQP (u_seq n)) - canonicalRadianLift (markQP u)) +
        norm2 (deriv ((dat n).C_n.Γ 0) 0 - deriv (C.Γ 0) 0) +
        norm2 ((iteratedDeriv 2 (fun s => ((dat n).C_n.Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => ((dat n).C_n.Γ 0 s).2) 0) -
          (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) +
        |x_seq n - x| ≤ (7 * max K_lip 0) * |ρ_seq n| := fun n => by
    have hsn := hseq n; have hsm := hsame_n n
    have hq2_n' : (iteratedDeriv 2 (fun s => ((dat n).C_n.Γ 0 s).1) 0,
        iteratedDeriv 2 (fun s => ((dat n).C_n.Γ 0 s).2) 0) =
        borelGammaDeriv2 (markA (u_seq n)) (markSched γ (markIsAlt (u_seq n)))
          (markPhase (u_seq n) : ℤ) (canonicalRadianLift (markQP (u_seq n))) (markY (u_seq n)) := by
      rw [hsm.1, hsm.2.1]; exact (dat n).hq2_n
    have hdj := d_jet_le_seven_norm_markJet (γ := γ) (u := u) (u' := u_seq n)
      hph hsn.1.2.2.choose hq2 hq2_n'
    rw [(dat n).C_n.vel0, C.vel0]
    have hK : ‖markJet γ (u_seq n) - markJet γ u‖ + |x_seq n - x| ≤ max K_lip 0 * |ρ_seq n| :=
      hsn.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have hxa : 0 ≤ |x_seq n - x| := abs_nonneg _
    linarith only [hdj, hK, hxa]
  have hV_p3 : Tendsto (fun n => (ρ_seq n)⁻¹ • ((dat n).C_n.Γ 0 (x_seq n) - C.Γ 0 x)) atTop (𝓝 V) :=
    hV_lim.congr fun n => by rw [(dat n).hΓ_n, hIcc_u_x.1, hC_same_fun]
  have hpart3 := mark_secant_core hB_ana hB_det hR C hu.1 hx hreg hbr hk_c hreg_x hbr_x hm0 dat
    (fun n => (hseq n).1.1) (fun n => (hseq n).2.2.1) (fun n => (hseq n).2.2.2.1)
    hdj_n hρ_lim hV_p3 ha_lim
  rw [hW_eq V a]
  exact hpart3.congr fun n => by
    change det2 _ (dat n).e_n / ρ_seq n = Step4.det2R _ _ / ρ_seq n
    rw [hEu, (dat n).he_n]; unfold det2 Step4.det2R; rfl

lemma mark_rigidity_test (hR : 0 < R) (hR23 : RegularProfilesProp)
    (hV_star : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ (A : ℝ), 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
            IsScheduleRegular A d w E_w Y_w χ_w →
            V_star (scheduleMap A d w) =
              matApp (scheduleDerivMat A d w) (V_star w) + (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)))
    {u : MarkCode} (hu : u ∈ markGoodMark γ D_24 frameFamily)
    {α₀ β₀ : ℝ} (hαβ : α₀ < β₀)
    (hsub : Ioo α₀ β₀ ⊆ Ioo (-R - markRChart γ R frameFamily hB_ana hB_det
        (markChartIdx γ R frameFamily hB_ana hB_det u) / 2)
      (R + markRChart γ R frameFamily hB_ana hB_det
        (markChartIdx γ R frameFamily hB_ana hB_det u) / 2))
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioo α₀ β₀)
    (hS_ev : ∀ x ∈ S, (u, x) ∈ markGoodEval γ D_24 frameFamily) (hS_pos : 0 < volume S)
    (V : ℝ → ℝ × ℝ) (N : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ)
    (hV_ana : AnalyticOnNhd ℝ V (Ioo α₀ β₀))
    (hN_ana : ∀ i j, AnalyticOnNhd ℝ (fun x => N x i j) (Ioo α₀ β₀))
    (hagree : ∀ x ∈ S, markWForm γ frameFamily u x (V x, a) =
      Step4.det2R (((markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 2).re,
          (markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 3).re) +
          markCCoeff γ frameFamily u x •
            ((deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 0).re,
              (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 1).re))
        (Step4.matAppR (N x) (((markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 2).re,
          (markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 3).re) +
          markCCoeff γ frameFamily u x •
            ((deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 0).re,
              (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 1).re)))) :
    (∀ x ∈ Ioo α₀ β₀, V x = (0, 0)) ∧ a = 0 := by
  have hph := hu.2.2.choose
  set d := markSched γ (markIsAlt u); set i₀ : Fin d.period := ⟨markPhase u, hph⟩
  set z₀ := canonicalRadianLift (markQP u); set B := frameFamily (markFIdx u) (markA u)
  obtain ⟨V_star, hV_rec⟩ := hV_star d (markSched_valid γ (markIsAlt u)) (markA u) hu.1 hu.2.1
  obtain ⟨C, _, _, _, _, _, hIoo_u, _⟩ := markPhiC_single_curve_props hB_ana hB_det hR hR23 hu
  have hgood := hu.2.2.choose_spec.2.2; have hE_eq := hu.2.2.choose_spec.2.1
  let hC_cast : CanonicalStableCurve (markA u) d i₀.val z₀
      (borelExpandingE B (markA u) d (i₀, markQP u) (markY u)) (markY u) B.det :=
    { Γ := C.Γ
      analytic := C.analytic
      base := C.base
      vel0 := C.vel0
      transport := C.transport
      decay := C.decay
      normalization := fun t => by rw [← hE_eq]; exact C.normalization t }
  have hagree_ae : ∀ᵐ x ∂(volume.restrict S),
      scheduleSignedSecant (markA u) d i₀.val (hC_cast.Γ 0 x)
        (borelCurveE B (markA u) d i₀ z₀ (markY u) x) (V x) a =
      det2 (borelCurveE B (markA u) d i₀ z₀ (markY u) x)
        (matApp (N x) (borelCurveE B (markA u) d i₀ z₀ (markY u) x)) := by
    refine (ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun x hx => ?_)
    have hx_in : x ∈ Ioo (-R - markRChart γ R frameFamily hB_ana hB_det
          (markChartIdx γ R frameFamily hB_ana hB_det u))
        (R + markRChart γ R frameFamily hB_ana hB_det
          (markChartIdx γ R frameFamily hB_ana hB_det u)) := by
      have h1 := hsub (hS_sub hx)
      have hrp := markRChart_pos (γ := γ) (R := R) hB_ana hB_det (markChartIdx γ R frameFamily hB_ana hB_det u)
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    obtain ⟨_, _, C_e, hreg_e, hbr_e, _, _, _, he_dec_e, hW_eq_e⟩ := markGoodEval_unpack hB_det hR23 (hS_ev x hx)
    have hCe_eq : C_e.Γ 0 = C.Γ 0 := funext fun s =>
      ((hR23.1 d (markA u) B hu.1 (hB_det _ _ hu.1)).1 _ _ _ _ _ rfl hreg_e hbr_e).2.1 C_e C 0 s
    have hIoo_x := hIoo_u x hx_in
    have he_eq : ((markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 2).re,
        (markPhiC γ R D_24 frameFamily hB_ana hB_det u (x : ℂ) 3).re) +
        markCCoeff γ frameFamily u x •
          ((deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 0).re,
            (deriv (markPhiC γ R D_24 frameFamily hB_ana hB_det u) (x : ℂ) 1).re) =
        borelCurveE B (markA u) d i₀ z₀ (markY u) x := by
      rw [hIoo_x.2.2, hIoo_x.2.1]; unfold curveCompSeq; rw [← hCe_eq]; exact he_dec_e.symm
    have hax := hagree x hx
    rw [hW_eq_e (V x) a, hCe_eq, he_eq] at hax
    exact hax
  have hrig := variable_scale_rigidity_test (markSched_valid γ (markIsAlt u)) hR23
    (hB_ana (markFIdx u)) (hB_det (markFIdx u)) hu.1 hV_rec hgood hC_cast
    hαβ hS_meas hS_sub hS_pos hV_ana analyticOnNhd_const hN_ana hagree_ae
  obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.mpr hαβ
  exact ⟨fun x hx => (hrig x hx).1, (hrig x₀ hx₀).2.1⟩

/-- **Main Construction**: full `R25ChartSystem R MarkCode` for any countable real-analytic
invertible frame family `frameFamily` outside `D_24`. -/
noncomputable def mkMarkedChartSystem
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (hR : 0 < R) (hD24 : D_24.Countable) (hR23 : RegularProfilesProp)
    (hV_star : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ (A : ℝ), 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
            IsScheduleRegular A d w E_w Y_w χ_w →
            V_star (scheduleMap A d w) =
              matApp (scheduleDerivMat A d w) (V_star w) + (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ))) :
    R25ChartSystem R MarkCode where
  GoodMark := markGoodMark γ D_24 frameFamily
  meas_goodMark := measurableSet_markGoodMark γ D_24 frameFamily hB_ana hD24
  GoodEval := markGoodEval γ D_24 frameFamily
  meas_goodEval := measurableSet_markGoodEval γ D_24 frameFamily hB_ana hD24
  ae_goodEval := fun u hu => by
    filter_upwards [hu.2.2.choose_spec.2.2.2.1] with x hx _
    exact ⟨hu, hu.2.2.choose, hx⟩
  chartIdx := markChartIdx γ R frameFamily hB_ana hB_det
  meas_chartIdx := measurable_markChartIdx γ R frameFamily hB_ana hB_det
  k_scale := markA
  meas_k_scale := measurable_markA
  k_scale_pos := fun _ hu => hu.1
  jet := markJet γ
  meas_jet := measurable_markJet γ
  r_chart := markRChart γ R frameFamily hB_ana hB_det
  r_chart_pos := markRChart_pos hB_ana hB_det
  L_chart := markLChart γ R frameFamily hB_ana hB_det
  L_chart_nonneg := markLChart_nonneg hB_ana hB_det hR
  Φ_C := markPhiC γ R D_24 frameFamily hB_ana hB_det
  meas_Φ_C_eval := (measurable_markPhiC_all hB_ana hB_det hR hD24 hR23).1
  meas_Φ_C_Icc := (measurable_markPhiC_all hB_ana hB_det hR hD24 hR23).2.1
  meas_deriv_Φ_C_Icc := (measurable_markPhiC_all hB_ana hB_det hR hD24 hR23).2.2.1
  meas_deriv2_Φ_C_Icc := (measurable_markPhiC_all hB_ana hB_det hR hD24 hR23).2.2.2
  Φ_holo := fun _ hu => (markPhiC_single_curve_props hB_ana hB_det hR hR23 hu).choose_spec.1
  Φ_real := fun _ hu => (markPhiC_single_curve_props hB_ana hB_det hR hR23 hu).choose_spec.2.1
  Φ_bound := fun _ hu => (markPhiC_single_curve_props hB_ana hB_det hR hR23 hu).choose_spec.2.2.1
  jet_eq := fun _ hu => (markPhiC_single_curve_props hB_ana hB_det hR hR23 hu).choose_spec.2.2.2.1
  frame_det_ne := fun _ hu => (markPhiC_single_curve_props hB_ana hB_det hR hR23 hu).choose_spec.2.2.2.2.2.2
  Φ_lip := fun _ hu _ hu' hch => markPhiC_two_curve_lip hB_ana hB_det hR hR23 hu hu' hch
  c_coeff := markCCoeff γ frameFamily
  meas_c_coeff := measurable_markCCoeff γ frameFamily hB_ana
  m_cut := markMCut γ R frameFamily hB_ana hB_det
  meas_m_cut := measurable_markMCut γ R frameFamily hB_ana hB_det
  L_past := markLPast γ R frameFamily hB_ana hB_det
  L_past_nonneg := markLPast_nonneg hB_ana hB_det
  c_lip := mark_c_lip hB_ana hB_det hR hR23
  W_form := markWForm γ frameFamily
  meas_W_form := measurable_markWForm γ frameFamily hB_ana
  secant_test := mark_secant_test hB_ana hB_det hR hR23
  rigidity_test := mark_rigidity_test hB_ana hB_det hR hR23 hV_star

/-! ## Bridge helpers for `Step8a_MarkedGridBridge` -/

lemma mkMarkedChartSystem_frameDet_lip (hR : 0 < R) {u u' : MarkCode}
    (hu : u ∈ markGoodMark γ D_24 frameFamily) (hu' : u' ∈ markGoodMark γ D_24 frameFamily)
    (hchart : markChartIdx γ R frameFamily hB_ana hB_det u' =
      markChartIdx γ R frameFamily hB_ana hB_det u) :
    |markMul u' - markMul u| ≤
      markFrameDetLip frameFamily hB_ana hB_det
        (markChartIdx γ R frameFamily hB_ana hB_det u) * |markA u' - markA u| := by
  have hph := hu.2.2.choose; have hph' := hu'.2.2.choose
  obtain ⟨halt, hph_eq, hfIdx_eq⟩ := same_markChartIdx_eq hB_ana hB_det hph hph' hchart
  obtain ⟨_, hdec_fIdx, hdec_cIdx⟩ := decode_markChartIdx hB_ana hB_det hph
  obtain ⟨_, _, hdec_cIdx'⟩ := decode_markChartIdx hB_ana hB_det hph'
  rcases u with ⟨fIdx, isAlt, A, a_m, ph, qp, E, Y⟩
  rcases u' with ⟨fIdx', isAlt', A', a_m', ph', qp', E', Y'⟩
  dsimp only [markFIdx, markIsAlt, markPhase] at halt hph_eq hfIdx_eq
  rcases halt.symm with rfl; rcases hph_eq.symm with rfl; rcases hfIdx_eq.symm with rfl
  set d := markSched γ isAlt; set i₀ : Fin d.period := ⟨ph, hph⟩
  set z₀ := canonicalRadianLift qp; set z₀' := canonicalRadianLift qp'
  have hgood := hu.2.2.choose_spec.2.2; have hE_eq := hu.2.2.choose_spec.2.1
  let χ₀ : ℝ := hgood.1.2.choose
  have hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ₀ := by
    rw [radianLiftProj_canonicalRadianLift]
    exact (congrArg (fun e => IsScheduleRegular A d (i₀, qp) e Y χ₀) hE_eq).mpr hgood.1.2.choose_spec
  have hbr : (frameFamily fIdx A).det * det2 E Y = 1 :=
    (congrArg (fun e => (frameFamily fIdx A).det * det2 e Y = 1) hE_eq).mpr hgood.1.1
  have hgood' := hu'.2.2.choose_spec.2.2; have hE_eq' := hu'.2.2.choose_spec.2.1
  let χ₀' : ℝ := hgood'.1.2.choose
  have hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z₀') E' Y' χ₀' := by
    rw [radianLiftProj_canonicalRadianLift]
    exact (congrArg (fun e => IsScheduleRegular A' d (i₀, qp') e Y' χ₀') hE_eq').mpr hgood'.1.2.choose_spec
  have hbr' : (frameFamily fIdx A').det * det2 E' Y' = 1 :=
    (congrArg (fun e => (frameFamily fIdx A').det * det2 e Y' = 1) hE_eq').mpr hgood'.1.1
  have hcIdx_eq' : chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A', i₀, z₀', E', Y') =
      chartIdxOf d R (hB_ana fIdx) (hB_det fIdx) (A, i₀, z₀, E, Y) := by
    have h1 := hdec_cIdx'.symm; rw [hchart] at h1; exact h1.trans hdec_cIdx
  obtain ⟨idx, hidx_eq, hbin⟩ := mem_chartBin_of_chartIdx_eq hR (hB_ana fIdx) (hB_det fIdx) hu.1 hreg hbr rfl
  obtain ⟨idx', hidx_eq', hbin'⟩ := mem_chartBin_of_chartIdx_eq hR (hB_ana fIdx) (hB_det fIdx) hu'.1 hreg' hbr' hcIdx_eq'
  have hsame : idx' = idx := Nat.succ.inj (hidx_eq'.symm.trans hidx_eq)
  rw [hsame] at hbin'
  have hmul : a_m = (frameFamily fIdx A).det := hu.2.2.choose_spec.1.symm
  have hmul' : a_m' = (frameFamily fIdx A').det := hu'.2.2.choose_spec.1.symm
  have hLip_eq := markFrameDetLip_eq_of_decode hB_ana hB_det hdec_fIdx (hdec_cIdx.trans hidx_eq)
  rw [hLip_eq]
  change |a_m' - a_m| ≤ _ * |A' - A|
  rw [hmul, hmul']
  exact ((binKBOf_spec (hB_ana fIdx) (hB_det fIdx)
    ((Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx).1).2.2 A hbin.2.1 A' hbin'.2.1).1

/-- On `u ∈ GoodMark` and `x ∈ Icc (-R) R`, `F_val u x` agrees with `borelProfile` (in frame
`frameFamily (markFIdx u) (markA u)`). -/
lemma mkMarkedChartSystem_F_val_eq
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (hR : 0 < R) (hD24 : D_24.Countable) (hR23 : RegularProfilesProp)
    (hV_star : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ (A : ℝ), 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
            IsScheduleRegular A d w E_w Y_w χ_w →
            V_star (scheduleMap A d w) =
              matApp (scheduleDerivMat A d w) (V_star w) + (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)))
    {u : MarkCode} (hu : u ∈ markGoodMark γ D_24 frameFamily) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    let hph := hu.2.2.choose
    let d := markSched γ (markIsAlt u)
    let i₀ : Fin d.period := ⟨markPhase u, hph⟩
    let z₀ := canonicalRadianLift (markQP u)
    let B := frameFamily (markFIdx u) (markA u)
    (mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star).F_val u x =
      borelProfile B (markA u) d i₀ z₀ (markY u) x := by
  intro hph d i₀ z₀ B
  have hA := hu.1
  have hBdet := hB_det (markFIdx u) (markA u) hA
  have hgood := hu.2.2.choose_spec.2.2; have hE_eq := hu.2.2.choose_spec.2.1
  let χ₀ : ℝ := hgood.1.2.choose
  have hreg : IsScheduleRegular (markA u) d (i₀, radianLiftProj z₀) (markE u) (markY u) χ₀ := by
    rw [radianLiftProj_canonicalRadianLift]
    exact (congrArg (fun e => IsScheduleRegular (markA u) d (i₀, markQP u) e (markY u) χ₀)
      hE_eq).mpr hgood.1.2.choose_spec
  have hbr : B.det * det2 (markE u) (markY u) = 1 :=
    (congrArg (fun e => B.det * det2 e (markY u) = 1) hE_eq).mpr hgood.1.1
  obtain ⟨C, _, _, _, _, hIcc, _, _⟩ := markPhiC_single_curve_props hB_ana hB_det hR hR23 hu
  have hsf : safeBFam (frameFamily (markFIdx u)) (markA u) = B := by
    dsimp [safeBFam, B]; split_ifs; rfl
  have hC_G : (mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star).G_R u x =
      borelShearSeries B (markA u) d i₀.val z₀ (markY u) x := by
    rw [R25ChartSystem.G_R_eq _ hu hx]
    exact (hIcc x hx).2.2.2.trans ((borelShearSeries_eq_of_regular hR23 hA hBdet hbr hreg C).2.2 x).symm
  have hC_c : (mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star).c_coeff u x =
      borelCurveCoeffC B (markA u) d i₀ z₀ (markY u) x := by
    change markCCoeff γ frameFamily u x = _
    dsimp [markCCoeff]; split_ifs; rw [hsf]
  unfold R25ChartSystem.F_val borelProfile
  rw [hC_c, hC_G]

end MarkedChartSystem

end SmallParameterStandardMap.R27.Step8
