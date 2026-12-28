module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2b2_ReturnTimeAndFrame

@[expose] public section

/-!
# `R02` Stage 4a2b3b: Uniform Chart-Frame Euclidean Operator Norm Bounds

Builds on `Step4a2b2_ReturnTimeAndFrame` to prove:
1. `eucOpNorm_le_two_mul_max`: `SmallParameterStandardMap.eucOpNorm M ≤ 2 * C` when every entry satisfies `|M r c| ≤ C`.
2. `sectionEmbJacMat_uniform_bounds`: for each fixed small `k > 0` and compact energy band
   `|b_k * w| ≤ r_bd < loc.r_E`, uniform upper bounds
   `eucOpNorm (sectionEmbJacMat i p) ≤ exp M` and `eucOpNorm (sectionEmbJacMat i p)⁻¹ ≤ exp M`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

lemma eucOpNorm_le_two_mul_max (M : Matrix (Fin 2) (Fin 2) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ r c : Fin 2, |M r c| ≤ C) :
    SmallParameterStandardMap.eucOpNorm M ≤ 2 * C := by
  unfold SmallParameterStandardMap.eucOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hmul : ∀ i : Fin 2, ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) v).ofLp i =
      M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1 := fun i => by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsq : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) v‖ ^ 2 ≤ (2 * C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hmul]
    have h00 : M 0 0 ^ 2 ≤ C ^ 2 := by nlinarith [abs_le.mp (hM 0 0), hC]
    have h01 : M 0 1 ^ 2 ≤ C ^ 2 := by nlinarith [abs_le.mp (hM 0 1), hC]
    have h10 : M 1 0 ^ 2 ≤ C ^ 2 := by nlinarith [abs_le.mp (hM 1 0), hC]
    have h11 : M 1 1 ^ 2 ≤ C ^ 2 := by nlinarith [abs_le.mp (hM 1 1), hC]
    have hc0 : (M 0 0 * v.ofLp 0 + M 0 1 * v.ofLp 1) ^ 2 ≤ 2 * C ^ 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) := by
      have : (M 0 0 * v.ofLp 0 + M 0 1 * v.ofLp 1) ^ 2 ≤ (M 0 0 ^ 2 + M 0 1 ^ 2) * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) := by
        nlinarith [sq_nonneg (M 0 0 * v.ofLp 1 - M 0 1 * v.ofLp 0)]
      nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    have hc1 : (M 1 0 * v.ofLp 0 + M 1 1 * v.ofLp 1) ^ 2 ≤ 2 * C ^ 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) := by
      have : (M 1 0 * v.ofLp 0 + M 1 1 * v.ofLp 1) ^ 2 ≤ (M 1 0 ^ 2 + M 1 1 ^ 2) * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) := by
        nlinarith [sq_nonneg (M 1 0 * v.ofLp 1 - M 1 1 * v.ofLp 0)]
      nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hmul_nn : 0 ≤ 2 * C * ‖v‖ := by positivity
  nlinarith [norm_nonneg ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) v)]

private lemma sectionEmbJacMat_entry_bound_sheet {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {K b_k r_bd : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hb0 : 0 < b_k) (i : Bool) (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4)
    (hr_pos : 0 < r_bd) (hr_lt : r_bd < loc.r_E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, p.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2| ≤ r_bd →
      ∀ r c : Fin 2, |sectionEmbJacMat pack ρ₂_s loc K b_k i p r c| ≤ C := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  set sgn := sheetSign i
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases i <;> simp [sgn, sheetSign]
  let E := sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i
  let Z : ℂ × ℂ → ℂ × ℂ := fun q =>
    psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
      (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d
        ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * (q.1 - 1 / 2), (b_k : ℂ) * q.2))
  let U : Set (ℂ × ℂ) :=
    { q | |q.1.re - 1 / 2| < 2 ∧ |q.1.im| < ρ₂_s / h ∧ ‖(b_k : ℂ) * q.2‖ < loc.r_E }
  let W : Set (ℂ × ℂ) := U ∩ { q | |(Z q).1.im| < 4 }
  have hU_open : IsOpen U := by
    simp only [U, Set.ofPred_and]
    refine (isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp continuous_fst).sub continuous_const)) continuous_const).inter ?_
    exact (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_snd)) continuous_const)
  have hZ_cont : ContinuousOn Z U := fun q hq => by
    have htp_re : |((symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * (q.1 - 1 / 2)).re| < 3 := by
      have h1 : ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * (q.1 - 1 / 2)).re =
          symCrossingTime pack ρ₂_s loc K sgn + h * (q.1.re - 1 / 2) := by simp [Complex.mul_re, Complex.sub_re]
      rw [h1]; exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_of_pos hh0]; nlinarith [ht₀, hq.1, hh14])
    have htp_im : |((symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * (q.1 - 1 / 2)).im| < ρ₂_s := by
      have h1 : ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * (q.1 - 1 / 2)).im = h * q.1.im := by
        simp [Complex.mul_im, Complex.sub_im]
      rw [h1, abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀' hh0).mp hq.2.1
    have hloc_q := loc.hloc hK0 hKK' sgn hsgn
      ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * (q.1 - 1 / 2), (b_k : ℂ) * q.2) htp_re htp_im hq.2.2
    have hd_lin : DifferentiableAt ℂ (fun p : ℂ × ℂ =>
        ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * (p.1 - 1 / 2), (b_k : ℂ) * p.2)) q :=
      ((differentiableAt_const _).add ((differentiableAt_const _).mul (differentiableAt_fst.sub (differentiableAt_const _)))).prodMk
        ((differentiableAt_const _).mul differentiableAt_snd)
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h1 | h1 <;> rw [h1] <;> norm_num
    have he_16 : (b_k : ℂ) * q.2 ∈ ball (0 : ℂ) (pack.RA / 16) :=
      mem_ball_zero_iff.mpr (hq.2.2.trans_le (loc.hrE_le.trans (by linarith [pack.hRA])))
    have hI_RA : pack.I_of_E K ((b_k : ℂ) * q.2) ∈ ball (0 : ℂ) pack.RA :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (pack.I_inv hK0 hKK₀ _ (ball_subset_closedBall he_16)).1).trans_lt
        (by linarith [pack.hRA]))
    have hA_ne : pack.A_can K (pack.I_of_E K ((b_k : ℂ) * q.2)) ≠ 0 := by
      have hbd := pack.A_bd hK0 hKK₀ _ hI_RA
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hbd; linarith
    have hd_dep := (depUV_hasFDerivAt_and_det hsgn2 loc.hd_pos.ne'
      ((pack.A_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds hI_RA))
      (pack.I_der hK0 hKK₀ _ he_16) hA_ne
      (t := (symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * (q.1 - 1 / 2))).1
    have hd_psi := (pack.Ψ_diff_det hK0 hKK₀ (depIdx sgn) _
      (ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) hloc_q.1)).1
    exact ((hd_psi.comp _ hd_dep).comp q hd_lin).continuousAt.continuousWithinAt
  have hW_open : IsOpen W :=
    hZ_cont.isOpen_inter_preimage hU_open (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const)
  have hE_diff_W : ∀ q ∈ W, DifferentiableAt ℂ E q := fun q hq =>
    (sectionEmbHoloUnshifted_diff_det_real loc hK0 hKK' hh14 i ht₀ hq.1.1 hq.1.2.1 hq.1.2.2 hq.2).1
  set K_real : Set (ℂ × ℂ) :=
    (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(r_bd / b_k)) (r_bd / b_k))
  have hK_comp : IsCompact K_real :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd))
  have hK_sub_W : K_real ⊆ W := by
    rintro _ ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩
    have hbw : |b_k * w| < loc.r_E := by
      rw [abs_mul, abs_of_pos hb0]
      have : |w| ≤ r_bd / b_k := abs_le.mpr hw
      have h1 : b_k * |w| ≤ r_bd := (le_div_iff₀' hb0).mp this
      linarith
    have h1 : |(x : ℂ).re - 1 / 2| < 2 := by rw [Complex.ofReal_re, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have h2 : |(x : ℂ).im| < ρ₂_s / h := by simp; positivity
    have h3 : ‖(b_k : ℂ) * (w : ℂ)‖ < loc.r_E := by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hbw
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    set t_r : ℝ := symCrossingTime pack ρ₂_s loc K sgn + h * (x - 1 / 2)
    have ht_lt : |t_r| < 1 / 2 := (abs_add_le _ _).trans_lt (by
      rw [abs_mul, abs_of_pos hh0]
      have : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      nlinarith [ht₀, hh14])
    have hloc_p := loc.hloc hK0 hKK' sgn hsgn ((t_r : ℂ), ((b_k * w : ℝ) : ℂ))
      (by simpa using ht_lt.trans (by norm_num)) (by simpa using hρ_pos)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw)
    set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_r : ℂ), ((b_k * w : ℝ) : ℂ))
    have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 := depUV_real_im pack hK0 hKK₀ (hbw.le.trans loc.hrE_le)
    have hn : ‖u_dep‖ < pack.ρ₂ :=
      (mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    rw [Prod.norm_def] at hn
    have him0 : (Z ((x : ℂ), (w : ℂ))).1.im = 0 := by
      have hte : (symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2) = (t_r : ℂ) := by
        dsimp [t_r]; push_cast; ring
      have hwe : (b_k : ℂ) * (w : ℂ) = ((b_k * w : ℝ) : ℂ) := by push_cast; rfl
      change (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d
          ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2), (b_k : ℂ) * (w : ℂ)))).1.im = 0
      rw [hte, hwe]
      change (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep).1.im = 0
      rw [show u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) from Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)]
      exact (pack.Ψ_real hK0 hKK₀ (depIdx sgn) _ _
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))).1
    change |(Z ((x : ℂ), (w : ℂ))).1.im| < 4
    rw [him0, abs_zero]; norm_num
  -- Finite open cover of `K_real` inside `W` where `E` is bounded
  have hlocal : ∀ q ∈ K_real, ∃ r > 0, ∃ M ≥ 0, ball q (2 * r) ⊆ W ∧ ∀ z ∈ ball q (2 * r), ‖E z‖ ≤ M := fun q hq => by
    obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hW_open q (hK_sub_W hq)
    obtain ⟨r₂, hr₂, hcont⟩ := Metric.continuousAt_iff.mp (hE_diff_W q (hK_sub_W hq)).continuousAt 1 one_pos
    refine ⟨min r₁ r₂ / 2, by positivity, ‖E q‖ + 1, by positivity, fun z hz => hsub₁ ?_, fun z hz => ?_⟩
    · rw [mem_ball] at hz ⊢; linarith [min_le_left r₁ r₂]
    · rw [mem_ball] at hz
      have h1 : dist (E z) (E q) < 1 := hcont (by linarith [min_le_right r₁ r₂])
      rw [dist_eq_norm] at h1
      have ht := norm_add_le (E z - E q) (E q); rw [sub_add_cancel] at ht; linarith
  choose rad hrad_pos M_loc hMloc_nn hball_W hball_M using fun q : K_real => hlocal q.1 q.2
  obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover (fun q : K_real => ball q.1 (rad q))
    (fun _ => isOpen_ball) (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hrad_pos ⟨q, hq⟩)⟩)
  have hK_ne : ((0 : ℂ), (0 : ℂ)) ∈ K_real :=
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith [div_pos hr_pos hb0], by linarith [div_pos hr_pos hb0]⟩⟩, by simp⟩
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hs_cov hK_ne; simp [hemp] at this
  set δ : ℝ := s.inf' hs_ne rad / 2
  have hδ : 0 < δ := by
    have : 0 < s.inf' hs_ne rad := (Finset.lt_inf'_iff hs_ne).mpr (fun q _ => hrad_pos q)
    dsimp [δ]; linarith
  set M_E : ℝ := s.sup' hs_ne M_loc
  have hME0 : 0 ≤ M_E := (Finset.le_sup'_iff hs_ne).mpr ⟨hs_ne.choose, hs_ne.choose_spec, hMloc_nn _⟩
  have hcov_ball : ∀ q ∈ K_real, closedBall q δ ⊆ W ∧ ∀ z ∈ closedBall q δ, ‖E z‖ ≤ M_E := fun q hq => by
    obtain ⟨q₀, hq₀s, hq_in⟩ := mem_iUnion₂.mp (hs_cov hq)
    have hδ_le : δ < rad q₀ := by
      have h1 : s.inf' hs_ne rad ≤ rad q₀ := Finset.inf'_le rad hq₀s
      have h2 : 0 < rad q₀ := hrad_pos q₀
      dsimp [δ]; linarith
    have hsub : closedBall q δ ⊆ ball q₀.1 (2 * rad q₀) := fun z hz => by
      rw [mem_ball]; rw [mem_closedBall] at hz; rw [mem_ball] at hq_in
      linarith [dist_triangle z q q₀.1]
    exact ⟨hsub.trans (hball_W q₀), fun z hz => (hball_M q₀ z (hsub hz)).trans (Finset.le_sup' M_loc hq₀s)⟩
  refine ⟨M_E / δ, by positivity, fun p hp1 hp2 r c => ?_⟩
  have hp_rE : |b_k * p.2| < loc.r_E := hp2.trans_lt hr_lt
  have hfl : ⌊p.1⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hp1.1, hp1.2⟩
  have hJ_eq : sectionEmbJacMat pack ρ₂_s loc K b_k i p r c = (jacMat E ((p.1 : ℂ), (p.2 : ℂ)) r c).re := by
    unfold sectionEmbJacMat; simp only [hp_rE, ↓reduceIte, hfl, Int.cast_zero, sub_zero]
    fin_cases r <;> fin_cases c <;> rfl
  rw [hJ_eq]
  have hp_K : ((p.1 : ℂ), (p.2 : ℂ)) ∈ K_real := by
    refine ⟨p, ⟨⟨hp1.1, hp1.2.le⟩, abs_le.mp ?_⟩, rfl⟩
    rw [abs_mul, abs_of_pos hb0] at hp2; exact (le_div_iff₀' hb0).mpr hp2
  obtain ⟨hcb_W, hcb_M⟩ := hcov_ball ((p.1 : ℂ), (p.2 : ℂ)) hp_K
  have hE_p := hE_diff_W _ (hcb_W (mem_closedBall_self hδ.le))
  fin_cases c
  · have h1d : ∀ k' : Fin 2, ‖jacMat E ((p.1 : ℂ), (p.2 : ℂ)) k' 0‖ ≤ M_E / δ := fun k' => by
      let g : ℂ → ℂ := fun z => if k' = 0 then (E (z, (p.2 : ℂ))).1 else (E (z, (p.2 : ℂ))).2
      have hder : deriv g (p.1 : ℂ) = jacMat E ((p.1 : ℂ), (p.2 : ℂ)) k' 0 := by
        have hinj : HasFDerivAt (fun z : ℂ => (z, (p.2 : ℂ)))
            ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) (p.1 : ℂ) :=
          (hasFDerivAt_id (𝕜 := ℂ) (p.1 : ℂ)).prodMk (hasFDerivAt_const (p.2 : ℂ) (p.1 : ℂ))
        have hcomp := hE_p.hasFDerivAt.comp (p.1 : ℂ) hinj
        fin_cases k'
        · have hfd := (hasFDerivAt_fst (𝕜 := ℂ)).comp (p.1 : ℂ) hcomp
          simpa [g, jacMat, Function.comp_def] using hfd.hasDerivAt.deriv
        · have hfd := (hasFDerivAt_snd (𝕜 := ℂ)).comp (p.1 : ℂ) hcomp
          simpa [g, jacMat, Function.comp_def] using hfd.hasDerivAt.deriv
      rw [← hder]
      refine norm_deriv_le_of_closedBall (fun z hz => ?_) hδ Subset.rfl (fun z hz => ?_)
      · have hdz := hE_diff_W (z, (p.2 : ℂ)) (hcb_W (by
          rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz))
        have hcomp := hdz.comp z ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const (p.2 : ℂ)))
        fin_cases k'
        · exact (differentiableAt_fst.comp z hcomp).differentiableWithinAt
        · exact (differentiableAt_snd.comp z hcomp).differentiableWithinAt
      · have hbd := hcb_M (z, (p.2 : ℂ)) (by
          rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz)
        fin_cases k'
        · exact (le_max_left _ _).trans hbd
        · exact (le_max_right _ _).trans hbd
    exact (Complex.abs_re_le_norm _).trans (h1d r)
  · have h1d : ∀ k' : Fin 2, ‖jacMat E ((p.1 : ℂ), (p.2 : ℂ)) k' 1‖ ≤ M_E / δ := fun k' => by
      let g : ℂ → ℂ := fun z => if k' = 0 then (E ((p.1 : ℂ), z)).1 else (E ((p.1 : ℂ), z)).2
      have hder : deriv g (p.2 : ℂ) = jacMat E ((p.1 : ℂ), (p.2 : ℂ)) k' 1 := by
        have hinj : HasFDerivAt (fun z : ℂ => ((p.1 : ℂ), z))
            ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) (p.2 : ℂ) :=
          (hasFDerivAt_const (p.1 : ℂ) (p.2 : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (p.2 : ℂ))
        have hcomp := hE_p.hasFDerivAt.comp (p.2 : ℂ) hinj
        fin_cases k'
        · have hfd := (hasFDerivAt_fst (𝕜 := ℂ)).comp (p.2 : ℂ) hcomp
          simpa [g, jacMat, Function.comp_def] using hfd.hasDerivAt.deriv
        · have hfd := (hasFDerivAt_snd (𝕜 := ℂ)).comp (p.2 : ℂ) hcomp
          simpa [g, jacMat, Function.comp_def] using hfd.hasDerivAt.deriv
      rw [← hder]
      refine norm_deriv_le_of_closedBall (fun z hz => ?_) hδ Subset.rfl (fun z hz => ?_)
      · have hdz := hE_diff_W ((p.1 : ℂ), z) (hcb_W (by
          rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz))
        have hcomp := hdz.comp z ((differentiableAt_const (p.1 : ℂ)).prodMk (differentiableAt_id (𝕜 := ℂ)))
        fin_cases k'
        · exact (differentiableAt_fst.comp z hcomp).differentiableWithinAt
        · exact (differentiableAt_snd.comp z hcomp).differentiableWithinAt
      · have hbd := hcb_M ((p.1 : ℂ), z) (by
          rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz)
        fin_cases k'
        · exact (le_max_left _ _).trans hbd
        · exact (le_max_right _ _).trans hbd
    exact (Complex.abs_re_le_norm _).trans (h1d r)

/-- For each fixed small `k > 0` and compact energy band `|b_k * w| ≤ r_bd < loc.r_E`,
`sectionEmbJacMat` and its inverse have uniform Euclidean operator norm bounds `≤ exp M`. -/
theorem sectionEmbJacMat_uniform_bounds {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {k b_k r_bd : ℝ}
    (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4)
    (hb0 : 0 < b_k) (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4)
    (hr_pos : 0 < r_bd) (hr_lt : r_bd < loc.r_E) :
    let K := SmallParameterStandardMap.K k
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Bool) (p : ℝ × ℝ), p.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2| ≤ r_bd →
      SmallParameterStandardMap.eucOpNorm (sectionEmbJacMat pack ρ₂_s loc K b_k i p) ≤ Real.exp M ∧
      SmallParameterStandardMap.eucOpNorm (sectionEmbJacMat pack ρ₂_s loc K b_k i p)⁻¹ ≤ Real.exp M := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  obtain ⟨C₁, hC₁, hbd1⟩ := sectionEmbJacMat_entry_bound_sheet hρ_pos loc hK0 hKK' hh14 hb0 true (ht₀ true) hr_pos hr_lt
  obtain ⟨C₂, hC₂, hbd2⟩ := sectionEmbJacMat_entry_bound_sheet hρ_pos loc hK0 hKK' hh14 hb0 false (ht₀ false) hr_pos hr_lt
  set C : ℝ := max C₁ C₂
  have hC0 : 0 ≤ C := le_trans hC₁ (le_max_left _ _)
  set detVal : ℝ := aOfK K * h * b_k
  have hdet_pos : 0 < detVal := by have := aOfK_pos hK0; positivity
  set B : ℝ := max 1 (max (2 * C) (2 * C / detVal))
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨Real.log B, Real.log_nonneg hB1, fun i p hp1 hp2 => ?_⟩
  rw [Real.exp_log (by linarith)]
  have hent : ∀ r c : Fin 2, |sectionEmbJacMat pack ρ₂_s loc K b_k i p r c| ≤ C := fun r c => by
    cases i
    · exact (hbd2 p hp1 hp2 r c).trans (le_max_right _ _)
    · exact (hbd1 p hp1 hp2 r c).trans (le_max_left _ _)
  refine ⟨(eucOpNorm_le_two_mul_max _ hC0 hent).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  have hdet_eq : (sectionEmbJacMat pack ρ₂_s loc K b_k i p).det = detVal := by
    have hp_rE : |b_k * p.2| < loc.r_E := hp2.trans_lt hr_lt
    have hfl : ⌊p.1⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hp1.1, hp1.2⟩
    have him := sectionEmbHoloUnshifted_real_diff_det hρ_pos loc hK0 hKK' hh14 i (ht₀ i) (x := p.1) (w := p.2)
      (by rw [abs_lt]; constructor <;> linarith [hp1.1, hp1.2]) hp_rE
    have hreal_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
        (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i ((q.1 : ℂ), (q.2 : ℂ))).1.im = 0 ∧
        (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i ((q.1 : ℂ), (q.2 : ℂ))).2.im = 0 := by
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1 - 1 / 2| < 2 :=
        (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).mem_nhds
          (show |p.1 - 1 / 2| < 2 by rw [abs_lt]; constructor <;> linarith [hp1.1, hp1.2])
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |b_k * q.2| < loc.r_E :=
        (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const).mem_nhds hp_rE
      filter_upwards [h1, h2] with q hq1 hq2
      exact (sectionEmbHoloUnshifted_real_diff_det hρ_pos loc hK0 hKK' hh14 i (ht₀ i) hq1 hq2).2.2
    have hdet_re := (hasFDerivAt_realPart_of_holo him.1 hreal_ev).2.2
    rw [him.2.1, Complex.ofReal_re] at hdet_re
    have hJ : sectionEmbJacMat pack ρ₂_s loc K b_k i p =
        !![(jacMat (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i) ((p.1 : ℂ), (p.2 : ℂ)) 0 0).re,
           (jacMat (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i) ((p.1 : ℂ), (p.2 : ℂ)) 0 1).re;
          (jacMat (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i) ((p.1 : ℂ), (p.2 : ℂ)) 1 0).re,
           (jacMat (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i) ((p.1 : ℂ), (p.2 : ℂ)) 1 1).re] := by
      ext r c; unfold sectionEmbJacMat; simp only [hp_rE, ↓reduceIte, hfl, Int.cast_zero, sub_zero]
    rw [hJ]; exact hdet_re
  have hinv_ent : ∀ r c : Fin 2, |(sectionEmbJacMat pack ρ₂_s loc K b_k i p)⁻¹ r c| ≤ C / detVal := by
    intro r c
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', hdet_eq, smul_eq_mul, abs_mul,
      abs_inv, abs_of_pos hdet_pos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hdet_pos.le
    rw [Matrix.adjugate_fin_two]
    fin_cases r <;> fin_cases c <;> simp [abs_neg, hent]
  exact (eucOpNorm_le_two_mul_max _ (by positivity) hinv_ent).trans
    (by rw [← mul_div_assoc]; exact (le_max_right _ _).trans (le_max_right _ _))

end SmallParameterStandardMap.ReturnGeom.R02
