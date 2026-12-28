module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c2c2_SwapReversibleChart
public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c3a_ActionAngle

@[expose] public section

/-!
# `R02` Stage 2c2c3b: `Period3SaddleProp` and 3-Periodic Canonical Saddle Charts (`R02` Sec 3)

1. Proves the first target interface `period3Saddle_proof : SmallParameterStandardMap.Period3SaddleProp` directly
   from `Splitting.R01.pSaddle`, `radianStep_pSaddle_cycle`, `hSaddle_pos_and_exp_eq_trace`, and
   `tendsto_hSaddle_div_scale`.
2. Establishes `2π`-periodicity and exact 1-step reversibility of `slowStep K` on strips.
3. Constructs the uniform `K`-independent 3-periodic canonical saddle charts `Ψ₀, Ψ₁, Ψ₂` around
   the 3-cycle `(0, 0) ↦ (ω, 0) ↦ (2ω, 0)` with exact unit Jacobian determinant, exact 1-step
   conjugacy `slowStep K (Ψ_j z) = Ψ_{j+1} (sigmaCan (h/3) A_can z)` (mod `2π` at `j = 2`),
   exact `slowRev` / `slowRevPi` reverser equivariance, and realness on `ℝ²`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Direct proof of `SmallParameterStandardMap.Period3SaddleProp` -/

lemma sine_div_two_pi (x : ℝ) :
    SmallParameterStandardMap.sine ((x / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) = Real.sin x := by
  unfold SmallParameterStandardMap.sine
  rw [Function.Periodic.lift_coe, mul_div_cancel₀ _ Real.two_pi_pos.ne']

lemma cosine_div_two_pi (x : ℝ) :
    SmallParameterStandardMap.cosine ((x / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) = Real.cos x := by
  unfold SmallParameterStandardMap.cosine
  rw [Function.Periodic.lift_coe, mul_div_cancel₀ _ Real.two_pi_pos.ne']

lemma standardMap_radianToTorus (k : ℝ) (z : ℝ × ℝ) :
    SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.radianToTorus z) =
      SmallParameterStandardMap.radianToTorus (Splitting.R01.radianStep (SmallParameterStandardMap.K k) z) := by
  rcases z with ⟨X, p⟩
  unfold SmallParameterStandardMap.standardMap SmallParameterStandardMap.radianToTorus Splitting.R01.radianStep SmallParameterStandardMap.K
  dsimp only
  rw [sine_div_two_pi X]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  refine Prod.ext ?_ ?_
  · change (((X / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) +
      ((p / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) +
      ((k * Real.sin X : ℝ) : SmallParameterStandardMap.Circle)) =
      (((X + p + 2 * Real.pi * k * Real.sin X) / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle)
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
    congr 1; field_simp [hpi]
  · change (((p / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) +
      ((k * Real.sin X : ℝ) : SmallParameterStandardMap.Circle)) =
      (((p + 2 * Real.pi * k * Real.sin X) / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle)
    rw [← QuotientAddGroup.mk_add]
    congr 1; field_simp [hpi]

lemma standardDerivMat_radianToTorus (k : ℝ) (z : ℝ × ℝ) :
    SmallParameterStandardMap.standardDerivMat k (SmallParameterStandardMap.radianToTorus z) =
      Splitting.R01.stepMat (SmallParameterStandardMap.K k * Real.cos z.1) := by
  unfold SmallParameterStandardMap.standardDerivMat SmallParameterStandardMap.radianToTorus Splitting.R01.stepMat SmallParameterStandardMap.K
  dsimp only; rw [cosine_div_two_pi z.1]

/-- First target interface of `R02`: existence and sharp asymptotics of the period-3 saddle orbit
and its hyperbolic multiplier `h(k) ~ 3 a(k)` as `k ↓ 0`. -/
theorem period3Saddle_proof : SmallParameterStandardMap.Period3SaddleProp := by
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      have h0 : SmallParameterStandardMap.K 0 = 0 := by unfold SmallParameterStandardMap.K; ring
      simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      change 0 < 2 * Real.pi * k; positivity
  refine ⟨fun k => Splitting.R01.hSaddle (SmallParameterStandardMap.K k), ?_,
    Splitting.R01.tendsto_hSaddle_div_scale.comp hKt, ?_⟩
  · filter_upwards [hKt.eventually Splitting.R01.hSaddle_pos_and_exp_eq_trace] with k hk
    exact hk.1
  · have hK_lt1 : ∀ᶠ k in 𝓝[>] (0 : ℝ), SmallParameterStandardMap.K k < 1 :=
      hKt.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    filter_upwards [self_mem_nhdsWithin, hK_lt1,
      hKt.eventually Splitting.R01.hSaddle_pos_and_exp_eq_trace] with k (hk0 : 0 < k) hK1 htr
    have hK0 : 0 < SmallParameterStandardMap.K k := by unfold SmallParameterStandardMap.K; positivity
    set p := Splitting.R01.pSaddle (SmallParameterStandardMap.K k)
    set p0 := SmallParameterStandardMap.radianToTorus (0, p)
    obtain ⟨hc1, hc2, hc3⟩ := Splitting.R01.radianStep_pSaddle_cycle hK0 hK1
    have hf1 : SmallParameterStandardMap.standardMap k p0 = SmallParameterStandardMap.radianToTorus (p, p) := by
      rw [standardMap_radianToTorus, hc1]
    have hf2 : SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.standardMap k p0) =
        SmallParameterStandardMap.radianToTorus (2 * Real.pi - p, 2 * Real.pi - 2 * p) := by
      rw [hf1, standardMap_radianToTorus, hc2]
    have hf3 : (SmallParameterStandardMap.standardMap k)^[3] p0 = p0 := by
      change SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.standardMap k p0)) = p0
      rw [hf2, standardMap_radianToTorus, hc3]
      refine Prod.ext ?_ rfl
      change (((2 * Real.pi / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle)) =
        (((0 / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle))
      rw [div_self Real.two_pi_pos.ne', zero_div]
      exact AddCircle.coe_period (1 : ℝ)
    refine ⟨p0, hf3, ?_⟩
    have hcoc : SmallParameterStandardMap.cocycleProd (SmallParameterStandardMap.standardMap k) (SmallParameterStandardMap.standardDerivMat k) p0 3 =
        Splitting.R01.saddleMat3 (SmallParameterStandardMap.K k) := by
      change SmallParameterStandardMap.standardDerivMat k (SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.standardMap k p0)) *
          (SmallParameterStandardMap.standardDerivMat k (SmallParameterStandardMap.standardMap k p0) *
            (SmallParameterStandardMap.standardDerivMat k p0 * 1)) = _
      rw [mul_one, hf2, hf1, standardDerivMat_radianToTorus, standardDerivMat_radianToTorus,
        standardDerivMat_radianToTorus]
      dsimp only; rw [Real.cos_zero, mul_one, Real.cos_two_pi_sub]; rfl
    rw [hcoc, htr.2]

/-! ## 2. `2π`-periodicity and exact 1-step reversibility of `slowStep K` -/

/-- Slow-coordinate reverser centered at `q = π`: `(q, Y) ↦ (2π - q, Y)`. -/
noncomputable def slowRevPi (z : ℂ × ℂ) : ℂ × ℂ := (2 * (Real.pi : ℂ) - z.1, z.2)

lemma slowRevPi_invol (z : ℂ × ℂ) : slowRevPi (slowRevPi z) = z := by
  rcases z with ⟨q, Y⟩; unfold slowRevPi; dsimp only; exact Prod.ext (by ring) rfl

lemma slowRevPi_eq_add_two_pi (z : ℂ × ℂ) :
    slowRevPi z = ((slowRev z).1 + 2 * (Real.pi : ℂ), (slowRev z).2) := by
  rcases z with ⟨q, Y⟩; unfold slowRevPi slowRev; dsimp only; exact Prod.ext (by ring) rfl

lemma slowToRad_slowRev {ρ K : ℝ} {z : ℂ × ℂ} (hz : z.1 ∈ strip ρ) (hK : |K| ≤ kMaxSlow ρ) :
    slowToRad K (slowRev z) = radianRevZeroC K (slowToRad K z) :=
  slowToRad_revZero hz hK

lemma φSlowInv_add_two_pi {ρ K : ℝ} {X : ℂ} (hρ : 0 ≤ ρ) (hX : |X.im| ≤ ρ) (hK : |K| ≤ kMaxInv ρ) :
    φSlowInv K (X + 2 * (Real.pi : ℂ)) = φSlowInv K X + 2 * (Real.pi : ℂ) := by
  have hX' : |(X + 2 * (Real.pi : ℂ)).im| ≤ ρ := by simpa using hX
  obtain ⟨hmem, hfix⟩ := φSlowInv_spec hρ hX hK
  have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
  have hq_im : |(φSlowInv K X).im| ≤ ρ + 2 := by
    rw [mem_closedBall, dist_eq_norm] at hmem
    have h1 : |(φSlowInv K X - X).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hmem
    calc |(φSlowInv K X).im| = |(φSlowInv K X - X).im + X.im| := by simp
      _ ≤ |(φSlowInv K X - X).im| + |X.im| := abs_add_le _ _
      _ ≤ ρ + 2 := by linarith
  have hmem' : φSlowInv K X + 2 * (Real.pi : ℂ) ∈ closedBall (X + 2 * (Real.pi : ℂ)) (1 / 2) := by
    rw [mem_closedBall, dist_eq_norm] at hmem ⊢
    simpa [add_sub_add_right_eq_sub] using hmem
  exact (φSlowInv_unique hρ hX' hK hmem' (by rw [φSlow_add_two_pi hq_im hKs, hfix])).symm

lemma slowToRad_add_two_pi {ρ K : ℝ} {z : ℂ × ℂ} (hz : z.1 ∈ strip ρ) (hK : |K| ≤ kMaxSlow ρ) :
    slowToRad K (z.1 + 2 * (Real.pi : ℂ), z.2) = ((slowToRad K z).1 + 2 * (Real.pi : ℂ), (slowToRad K z).2) := by
  unfold slowToRad; dsimp only
  rw [φSlow_add_two_pi (le_of_lt hz) hK, LSlow_add_two_pi (le_of_lt hz) hK, deriv_φSlow_add_two_pi hz hK]

lemma radToSlow_add_two_pi {ρ K : ℝ} {z : ℂ × ℂ} (hρ : 0 ≤ ρ) (hz : |z.1.im| ≤ ρ) (hK : |K| ≤ kMaxInv ρ) :
    radToSlow K (z.1 + 2 * (Real.pi : ℂ), z.2) = ((radToSlow K z).1 + 2 * (Real.pi : ℂ), (radToSlow K z).2) := by
  have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
  have hmem := (φSlowInv_spec hρ hz hK).1
  rw [mem_closedBall, dist_eq_norm] at hmem
  have hq_im : |(φSlowInv K z.1).im| < ρ + 2 := by
    have h1 : |(φSlowInv K z.1 - z.1).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hmem
    calc |(φSlowInv K z.1).im| = |(φSlowInv K z.1 - z.1).im + z.1.im| := by simp
      _ ≤ |(φSlowInv K z.1 - z.1).im| + |z.1.im| := abs_add_le _ _
      _ < ρ + 2 := by linarith
  unfold radToSlow; dsimp only
  rw [φSlowInv_add_two_pi hρ hz hK, deriv_φSlow_add_two_pi (by rw [mem_strip]; exact hq_im) hKs,
    LSlow_add_two_pi hq_im.le hKs]

lemma slowStep_add_two_pi {K : ℝ} (hKinv5 : |K| ≤ kMaxInv 5) {z : ℂ × ℂ}
    (hq : |z.1.im| < 2) (hrad_im : |(radianStepC K (slowToRad K z)).1.im| ≤ 4) :
    slowStep K (z.1 + 2 * (Real.pi : ℂ), z.2) = ((slowStep K z).1 + 2 * (Real.pi : ℂ), (slowStep K z).2) := by
  have hKinv4 : |K| ≤ kMaxInv 4 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKs2 : |K| ≤ kMaxSlow 2 :=
    (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  unfold slowStep
  rw [slowToRad_add_two_pi (ρ := 2) (by rw [mem_strip]; exact hq) hKs2,
    radianStepC_add_two_pi, radToSlow_add_two_pi (ρ := 4) (by norm_num) hrad_im hKinv4]

lemma slowStep_sub_two_pi {K : ℝ} (hKinv5 : |K| ≤ kMaxInv 5) {z : ℂ × ℂ}
    (hq : |z.1.im| < 2) (hrad_im : |(radianStepC K (slowToRad K (z.1 - 2 * (Real.pi : ℂ), z.2))).1.im| ≤ 4) :
    slowStep K (z.1 - 2 * (Real.pi : ℂ), z.2) = ((slowStep K z).1 - 2 * (Real.pi : ℂ), (slowStep K z).2) := by
  have h := slowStep_add_two_pi hKinv5 (z := (z.1 - 2 * (Real.pi : ℂ), z.2)) (by simpa using hq) hrad_im
  dsimp only at h; rw [sub_add_cancel] at h
  exact Prod.ext (by linear_combination -(congrArg Prod.fst h)) (congrArg Prod.snd h).symm

lemma slowStep_rev_invol {K : ℝ} (hK0 : 0 < K) (hKinv5 : |K| ≤ kMaxInv 5) {z : ℂ × ℂ}
    (hq : |z.1.im| < 2) (hq1 : |(slowStep K z).1.im| < 2)
    (hr1 : |(radianStepC K (slowToRad K z)).1.im| ≤ 4)
    (hr2 : |(radianStepC K (slowToRad K (slowRev (slowStep K z)))).1.im| ≤ 4)
    (hq2 : |(slowStep K (slowRev (slowStep K z))).1.im| < 2) :
    slowRev (slowStep K (slowRev (slowStep K z))) = z := by
  have hKinv4 : |K| ≤ kMaxInv 4 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKinv3 : |K| ≤ kMaxInv (2 + 1) := by
    have h : |K| ≤ kMaxInv 3 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
    norm_num; exact h
  have hKs2 : |K| ≤ kMaxSlow 2 :=
    (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hrad1 : slowToRad K (slowStep K z) = radianStepC K (slowToRad K z) :=
    slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hr1 hKinv4
  have hrad2 : slowToRad K (slowStep K (slowRev (slowStep K z))) =
      radianStepC K (slowToRad K (slowRev (slowStep K z))) :=
    slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hr2 hKinv4
  have hfull : slowToRad K (slowRev (slowStep K (slowRev (slowStep K z)))) = slowToRad K z := by
    rw [slowToRad_slowRev (ρ := 2) (by rw [mem_strip]; exact hq2) hKs2,
      hrad2, slowToRad_slowRev (ρ := 2) (by rw [mem_strip]; exact hq1) hKs2,
      hrad1, radianRevZeroC_radianStepC_invol]
  have happly := congrArg (radToSlow K) hfull
  rwa [radToSlow_slowToRad (ρ := 2) (by norm_num) hK0
      (by change |-(slowStep K _).1.im| ≤ 2; rw [abs_neg]; exact hq2.le) hKinv3,
    radToSlow_slowToRad (ρ := 2) (by norm_num) hK0 hq.le hKinv3] at happly

private lemma slowStep_rad_im_lt {K : ℝ} (hK0 : 0 < K) (hKinv5 : |K| ≤ kMaxInv 5)
    (ha_sm : aOfK K ≤ 1 / 12) {z : ℂ × ℂ} (hq : |z.1.im| ≤ 2) (hY : ‖z.2‖ ≤ 3) :
    |(radianStepC K (slowToRad K z)).1.im| < 4 := by
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have hKs2 : |K| ≤ kMaxSlow 2 :=
    (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hKs4 : |K| ≤ kMaxSlow 4 :=
    (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hK_e15 : |K| ≤ (1 / 4 : ℝ) * Real.exp (-15) := by unfold kMaxInv at hKinv5; norm_num at hKinv5; exact hKinv5
  have hK_e7 : |K| ≤ (1 / 48 : ℝ) * Real.exp (-7) := by
    have he8 : (12 : ℝ) ≤ Real.exp 8 := by
      have hp : (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
      rw [← Real.exp_natCast_mul] at hp; norm_num at hp; linarith
    have he_rel : Real.exp (-15) ≤ (1 / 12 : ℝ) * Real.exp (-7) := by
      have hmul : Real.exp (-15) * Real.exp 8 = Real.exp (-7) := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-15)]
    linarith
  have hξ_le : ‖ξSlow K (z.1 + (ω : ℂ))‖ ≤ 1 / 2 := by
    have hξ := norm_ξSlow_le (ρ := 2) (q := z.1 + (ω : ℂ)) (by simpa using hq) hKs2
    have h3 : Real.exp (-7) * Real.exp 2 ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have h4 : |K| * Real.exp 2 ≤ 1 / 48 := by nlinarith [Real.exp_pos 2]
    linarith
  have hφ' : 1 / 2 ≤ ‖deriv (φSlow K) z.1‖ := by
    have hd := norm_deriv_ξSlow_le (ρ := 4) (δ := 1) (q := z.1) (by norm_num) (by rw [mem_strip]; linarith) hKs4
    have hφ_d : deriv (φSlow K) z.1 = 1 + deriv (ξSlow K) z.1 := by
      have hd_ξ := (ξSlow_differentiableOn hKs4).differentiableAt ((isOpen_strip 4).mem_nhds (by rw [mem_strip]; linarith))
      exact ((hasDerivAt_id z.1).add hd_ξ.hasDerivAt).deriv
    have h3 : Real.exp (-7) * Real.exp 4 ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have h4 : |K| * Real.exp 4 ≤ 1 / 48 := by nlinarith [Real.exp_pos 4]
    rw [hφ_d]
    have htri := norm_sub_norm_le (1 : ℂ) (-deriv (ξSlow K) z.1)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
  have hN_le : ‖NSlow K z.1‖ ≤ 1 / 2 := by
    have hK_n : |K| ≤ (1 / 4 : ℝ) * Real.exp (-(2 * 2 + 1)) :=
      hK_e15.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num))
    have hN := norm_NSlow_sub_approx_le (ρ := 2) (q := z.1) (by norm_num) hq hK_n
    have hsin3 : ‖Complex.sin (3 * z.1)‖ ≤ Real.exp 6 := by
      refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have h3 : |(3 * z.1).im| = 3 * |z.1.im| := by simp [abs_mul]
      rw [h3]; linarith
    have htri := norm_add_le (NSlow K z.1 - (K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1))
      ((K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1))
    rw [sub_add_cancel] at htri
    have hterm2 : ‖(K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1)‖ ≤ |K| ^ 3 / 24 * Real.exp 6 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hsin3 (by positivity)
    have hKe6 : |K| * Real.exp 6 ≤ 1 / 48 := by
      have h5 : Real.exp (-7) * Real.exp 6 ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos 6]
    have hKe11 : |K| ^ 2 * Real.exp 11 ≤ 1 / 100 := by
      have h5 : (Real.exp (-7)) ^ 2 * Real.exp 11 ≤ 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
      have h6 : |K| ^ 2 ≤ ((1 / 48 : ℝ) * Real.exp (-7)) ^ 2 := pow_le_pow_left₀ (abs_nonneg K) hK_e7 2
      nlinarith [Real.exp_pos 11]
    have hK1 : |K| ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-7 : ℝ) ≤ 0)]
    have hKsq : |K| ^ 2 ≤ 1 := by nlinarith [abs_nonneg K]
    have h1' : 40 * Real.exp (5 * 2 + 1) * |K| ^ 4 ≤ 40 * (1 / 100) * 1 := by
      rw [show (5 * 2 + 1 : ℝ) = 11 by norm_num,
        show 40 * Real.exp 11 * |K| ^ 4 = 40 * (|K| ^ 2 * Real.exp 11) * |K| ^ 2 by ring]
      nlinarith [sq_nonneg |K|]
    have h2' : |K| ^ 3 / 24 * Real.exp 6 ≤ (1 / 48) * 1 / 24 := by
      rw [show |K| ^ 3 / 24 * Real.exp 6 = (|K| * Real.exp 6) * |K| ^ 2 / 24 by ring]
      nlinarith [sq_nonneg |K|]
    linarith
  have hdiv_le : ‖(aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, div_le_iff₀ (by linarith)]
    have : aOfK K * ‖z.2‖ ≤ 3 * aOfK K := (mul_le_mul_of_nonneg_left hY ha0.le).trans_eq (by ring)
    linarith
  rw [radianStepC_slowToRad_fst (ρ := 2) hq hKs2]
  change |(z.1 + (ω : ℂ) + ξSlow K (z.1 + (ω : ℂ)) + NSlow K z.1 / 2 +
      (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im| < 4
  have hrew : (z.1 + (ω : ℂ) + ξSlow K (z.1 + (ω : ℂ)) + NSlow K z.1 / 2 +
      (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im =
      z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im + (NSlow K z.1).im / 2 +
      ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im := by simp
  rw [hrew]
  have t1 := abs_add_le (z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im + (NSlow K z.1).im / 2)
    ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im
  have t2 := abs_add_le (z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im) ((NSlow K z.1).im / 2)
  have t3 := abs_add_le z.1.im (ξSlow K (z.1 + (ω : ℂ))).im
  have i1 := Complex.abs_im_le_norm (ξSlow K (z.1 + (ω : ℂ)))
  have i2 : |(NSlow K z.1).im / 2| ≤ ‖NSlow K z.1‖ / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Complex.abs_im_le_norm (NSlow K z.1)]
  have i3 := Complex.abs_im_le_norm ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1)
  linarith

/-- Uniform 1-step slow-map properties on `{|Im q| < 2, ‖Y‖ ≤ 3}` for small `K > 0`. -/
lemma slowStep_uniform_strip :
    ∃ K₀ : ℝ, 0 < K₀ ∧ K₀ ≤ kMaxInv 5 ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        ∀ z : ℂ × ℂ, |z.1.im| < 2 → ‖z.2‖ ≤ 3 →
          ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 ∧
          ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 ∧
          |(radianStepC K (slowToRad K z)).1.im| < 4 ∧
          DifferentiableAt ℂ (slowStep K) z ∧
          (jacMat (slowStep K) z).det = 1 := by
  obtain ⟨K₁, C₁, hK₁, hC₁, hstep1⟩ := slowStep_asymp (ρ := 2) (R := 3) (by norm_num) (by norm_num)
  let K₀ : ℝ := min K₁ (min (kMaxInv 5) (min (1 / (2000 * (C₁ + 10))) (1 / 4)))
  have hKinv5_pos : 0 < kMaxInv 5 := kMaxInv_pos 5
  refine ⟨K₀, by dsimp [K₀]; positivity, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro K hK0 hKK₀ z hq hY
  have hKK₁ : K ≤ K₁ := hKK₀.trans (min_le_left _ _)
  have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hK_small : K ≤ 1 / (2000 * (C₁ + 10)) :=
    hKK₀.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hK_le14 : K ≤ 1 / 4 :=
    hKK₀.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have ha_le_K : aOfK K ≤ K := by
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith [sq_nonneg K, hK_le14]
    nlinarith
  have hK_mul_le : 2000 * (C₁ + 10) * K ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2000 * (C₁ + 10))).mp hK_small; linarith
  have ha_sm : aOfK K ≤ 1 / 2000 := by nlinarith
  obtain ⟨h1, h2⟩ := hstep1 hK0 hKK₁ hq.le hY
  have hC1Ka : C₁ * K * aOfK K ≤ 1 / 10 := by
    have hC1K : C₁ * K ≤ 1 / 2000 := by nlinarith
    nlinarith
  have hq_d : ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 := by
    have htri := norm_add_le ((slowStep K z).1 - (z.1 + (ω : ℂ) + (aOfK K : ℂ) * z.2)) ((aOfK K : ℂ) * z.2)
    rw [show (slowStep K z).1 - (z.1 + (ω : ℂ) + (aOfK K : ℂ) * z.2) + (aOfK K : ℂ) * z.2 =
        (slowStep K z).1 - (z.1 + (ω : ℂ)) by ring] at htri
    have haY : ‖(aOfK K : ℂ) * z.2‖ ≤ 3 * aOfK K := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      exact (mul_le_mul_of_nonneg_left hY ha0.le).trans_eq (by ring)
    linarith
  have hY_d : ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 := by
    have htri := norm_add_le ((slowStep K z).2 - (z.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)))
      (((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1))
    rw [show (slowStep K z).2 - (z.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)) +
        ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1) = (slowStep K z).2 - z.2 by ring] at htri
    have hsin3 : ‖Complex.sin (3 * z.1)‖ ≤ 500 := by
      have hle : ‖Complex.sin (3 * z.1)‖ ≤ Real.exp 6 := by
        refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
        have h3 : |(3 * z.1).im| = 3 * |z.1.im| := by simp [abs_mul]
        rw [h3]; linarith
      have h1' : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
      have he6 : Real.exp 6 ≤ 500 := by
        rw [h6]
        have hsq : Real.exp 1 ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
        have h4 : Real.exp 1 ^ 4 < 55 := by nlinarith [sq_nonneg (Real.exp 1 ^ 2)]
        nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
      linarith
    have hsin_bd : ‖((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)‖ ≤ 1 / 10 := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, Complex.norm_ofNat]
      nlinarith
    linarith
  have hrad_im := slowStep_rad_im_lt hK0 hKinv5 (by linarith) hq.le hY
  obtain ⟨hd, hdet⟩ := slowStep_diff_and_det hK0 hKinv5 hq hq_d hrad_im
  exact ⟨hq_d, hY_d, hrad_im, hd, hdet⟩

/-! ## 3. Group action, holomorphy, `det = 1`, and bounds for `sigmaCan` -/

lemma sigmaCan_zero_time (A : ℂ → ℂ) (z : ℂ × ℂ) : sigmaCan 0 A z = z := by
  rcases z with ⟨u, v⟩; simp [sigmaCan]

lemma sigmaCan_zero_pt (τ : ℝ) (A : ℂ → ℂ) : sigmaCan τ A 0 = 0 := by
  simp [sigmaCan, Prod.zero_eq_mk]

lemma sigmaCan_add (τ₁ τ₂ : ℝ) (A : ℂ → ℂ) (z : ℂ × ℂ) :
    sigmaCan τ₁ A (sigmaCan τ₂ A z) = sigmaCan (τ₁ + τ₂) A z := by
  rcases z with ⟨u, v⟩
  have hp := sigmaCan_prod_eq τ₂ A (u, v)
  unfold sigmaCan at hp ⊢; dsimp only at hp ⊢
  rw [hp]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  · rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

lemma sigmaCan_swap (τ : ℝ) (A : ℂ → ℂ) (z : ℂ × ℂ) :
    Prod.swap (sigmaCan τ A z) = sigmaCan (-τ) A (Prod.swap z) := by
  rcases z with ⟨u, v⟩
  unfold sigmaCan; dsimp only [Prod.swap]
  rw [mul_comm v u]
  exact Prod.ext (by push_cast; simp) (by push_cast; simp)

lemma sigmaCan_diff_and_det {RA ρ : ℝ} (hρ : 0 < ρ) (hρ_sq : ρ ^ 2 ≤ RA) (τ : ℝ)
    {A : ℂ → ℂ} (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) RA)) (hA0 : A 0 = 1) :
    DifferentiableOn ℂ (sigmaCan τ A) (ball (0 : ℂ × ℂ) ρ) ∧
    ∀ z ∈ ball (0 : ℂ × ℂ) ρ, (jacMat (sigmaCan τ A) z).det = 1 := by
  let s₀ : ℂ → ℂ := fun I => Complex.exp ((τ : ℂ) * (A I - 1))
  have hs₀_diff : DifferentiableOn ℂ s₀ (ball (0 : ℂ) RA) :=
    Complex.differentiable_exp.comp_differentiableOn ((hA_diff.sub (differentiableOn_const 1)).const_mul (τ : ℂ))
  obtain ⟨hS_diff, _, _, hS_det⟩ := scale_chart_det_one hρ hρ_sq hs₀_diff (by simp [s₀, hA0])
    (fun _ _ => Complex.exp_ne_zero _)
  let S₀ : ℂ × ℂ → ℂ × ℂ := fun z => (s₀ (z.1 * z.2) * z.1, (s₀ (z.1 * z.2))⁻¹ * z.2)
  let D : ℂ × ℂ → ℂ × ℂ := fun w => (Complex.exp (τ : ℂ) * w.1, Complex.exp (-(τ : ℂ)) * w.2)
  have hD_fd : ∀ w : ℂ × ℂ, DifferentiableAt ℂ D w ∧ (jacMat D w).det = 1 := fun w => by
    have hfd : HasFDerivAt D
        ((Complex.exp (τ : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
          (Complex.exp (-(τ : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ)) w :=
      ((hasFDerivAt_fst (𝕜 := ℂ) (p := w)).const_mul (Complex.exp (τ : ℂ))).prodMk
        ((hasFDerivAt_snd (𝕜 := ℂ) (p := w)).const_mul (Complex.exp (-(τ : ℂ))))
    have hjac : jacMat D w = !![Complex.exp (τ : ℂ), 0; 0, Complex.exp (-(τ : ℂ))] :=
      jacMat_eq_of_hasFDerivAt hfd (by simp) (by simp)
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hjac, Matrix.det_fin_two]; simp [← Complex.exp_add]
  have hcomp : sigmaCan τ A = D ∘ S₀ := by
    funext ⟨u, v⟩; unfold sigmaCan; dsimp only [Function.comp_apply, D, S₀, s₀]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    · rw [← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [hcomp]
  refine ⟨fun z hz => ((hD_fd (S₀ z)).1.comp z (hS_diff.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt,
    fun z hz => ?_⟩
  rw [jacMat_comp (hD_fd (S₀ z)).1 (hS_diff.differentiableAt (isOpen_ball.mem_nhds hz)),
    Matrix.det_mul, (hD_fd (S₀ z)).2, hS_det z hz, mul_one]

lemma sigmaCan_maps_ball {RA ρ₀ ρ : ℝ} (hρ_sq : ρ ^ 2 ≤ RA) (h3ρ : 3 * ρ ≤ ρ₀)
    {τ : ℝ} (hτ : |τ| ≤ 1 / 2) {A : ℂ → ℂ} (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A I - 1‖ ≤ 1 / 8)
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) ρ) :
    sigmaCan τ A z ∈ ball (0 : ℂ × ℂ) ρ₀ := by
  have hz_lt := mem_ball_zero_iff.mp hz
  have hz1 : ‖z.1‖ < ρ := (le_max_left ‖z.1‖ ‖z.2‖).trans_lt hz_lt
  have hz2 : ‖z.2‖ < ρ := (le_max_right ‖z.1‖ ‖z.2‖).trans_lt hz_lt
  have huv : z.1 * z.2 ∈ ball (0 : ℂ) RA := by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖z.1‖ * ‖z.2‖ < ρ * ρ := mul_lt_mul'' hz1 hz2 (norm_nonneg _) (norm_nonneg _)
      _ = ρ ^ 2 := (sq ρ).symm
      _ ≤ RA := hρ_sq
  have hAnorm : ‖A (z.1 * z.2)‖ ≤ 9 / 8 := by
    have htri := norm_add_le (A (z.1 * z.2) - 1) 1
    rw [sub_add_cancel, norm_one] at htri; linarith [hA_bd _ huv]
  have hmul_le : ‖(τ : ℂ) * A (z.1 * z.2)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg τ, norm_nonneg (A (z.1 * z.2))]
  have hexp_le : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Complex.exp w‖ ≤ 3 := fun w hw => by
    rw [Complex.norm_exp]
    linarith [Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw), Real.exp_one_lt_d9]
  rw [mem_ball_zero_iff, Prod.norm_def]; unfold sigmaCan; dsimp only
  have he1 : ‖Complex.exp ((τ : ℂ) * A (z.1 * z.2))‖ ≤ 3 := hexp_le _ hmul_le
  have he2 : ‖Complex.exp (-((τ : ℂ) * A (z.1 * z.2)))‖ ≤ 3 := hexp_le _ (by rwa [norm_neg])
  refine max_lt ?_ ?_
  · rw [norm_mul]; nlinarith [norm_nonneg z.1]
  · rw [norm_mul]; nlinarith [norm_nonneg z.2]

lemma sigmaCan_real {RA : ℝ} (τ : ℝ) {A : ℂ → ℂ} (hA_real : ∀ x : ℝ, |x| ≤ RA → (A (x : ℂ)).im = 0)
    {x y : ℝ} (hxy : |x * y| ≤ RA) :
    (sigmaCan τ A (x, y)).1.im = 0 ∧ (sigmaCan τ A (x, y)).2.im = 0 := by
  have hAr : A ((x : ℂ) * (y : ℂ)) = ((A ((x * y : ℝ) : ℂ)).re : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact hA_real (x * y) hxy)
  unfold sigmaCan; dsimp only
  rw [hAr, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

/-! ## 4. Uniform 3-periodic canonical saddle charts `Ψ₀, Ψ₁, Ψ₂` -/

/-- The 3-periodic canonical saddle charts `Ψ_j` (`j : Fin 3`) in slow coordinates `(q, Y)`,
centered at `(0, 0)`, `(ω, 0)`, `(2ω, 0)`. -/
noncomputable def psiChart (K : ℝ) (Φ_sym : ℂ × ℂ → ℂ × ℂ) (A_can : ℂ → ℂ) :
    Fin 3 → ℂ × ℂ → ℂ × ℂ
  | ⟨0, _⟩, z => eigLin K (Φ_sym z)
  | ⟨1, _⟩, z => slowStep K (eigLin K (Φ_sym (sigmaCan (-(Splitting.R01.hSaddle K / 3)) A_can z)))
  | ⟨2, _⟩, z =>
      slowStep K (slowStep K (eigLin K (Φ_sym (sigmaCan (-(2 * Splitting.R01.hSaddle K / 3)) A_can z))))

/-- Uniform `K`-independent 3-periodic canonical saddle charts `Ψ₀, Ψ₁, Ψ₂` around the period-3
saddle `(0, 0) ↦ (ω, 0) ↦ (2ω, 0)` with exact unit Jacobian determinant, exact 1-step conjugacy,
exact `slowRev` / `slowRevPi` reverser symmetry, and realness on `ℝ²` (`R02` Sec 3). -/
theorem exists_saddle_periodic_charts :
    ∃ K₀ ρ₁ RA : ℝ, 0 < K₀ ∧ 0 < ρ₁ ∧ 0 < RA ∧ ρ₁ ^ 2 ≤ RA ∧ K₀ ≤ kMaxInv 5 ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        0 < h ∧ h ≤ 1 / 2 ∧
        ∃ A_can : ℂ → ℂ, ∃ Φ_sym : ℂ × ℂ → ℂ × ℂ,
          let Ψ := psiChart K Φ_sym A_can
          DifferentiableOn ℂ A_can (ball (0 : ℂ) RA) ∧
          A_can 0 = 1 ∧
          (∀ I ∈ ball (0 : ℂ) RA, ‖A_can I - 1‖ ≤ 1 / 8) ∧
          (∀ x : ℝ, |x| ≤ RA → (A_can (x : ℂ)).im = 0) ∧
          Ψ 0 0 = (0, 0) ∧ Ψ 1 0 = ((ω : ℂ), 0) ∧ Ψ 2 0 = (2 * (ω : ℂ), 0) ∧
          (∀ j : Fin 3, DifferentiableOn ℂ (Ψ j) (ball (0 : ℂ × ℂ) ρ₁)) ∧
          (∀ j : Fin 3, ∀ z ∈ ball (0 : ℂ × ℂ) ρ₁, (jacMat (Ψ j) z).det = 1) ∧
          (∀ z ∈ ball (0 : ℂ × ℂ) ρ₁,
            slowStep K (Ψ 0 z) = Ψ 1 (sigmaCan (h / 3) A_can z) ∧
            slowStep K (Ψ 1 z) = Ψ 2 (sigmaCan (h / 3) A_can z) ∧
            slowStep K (Ψ 2 z) =
              ((Ψ 0 (sigmaCan (h / 3) A_can z)).1 + 2 * (Real.pi : ℂ),
               (Ψ 0 (sigmaCan (h / 3) A_can z)).2)) ∧
          (∀ z ∈ ball (0 : ℂ × ℂ) ρ₁,
            slowRev (Ψ 0 z) = Ψ 0 (Prod.swap z) ∧
            slowRevPi (Ψ 1 z) = Ψ 2 (Prod.swap z) ∧
            slowRevPi (Ψ 2 z) = Ψ 1 (Prod.swap z)) ∧
          (∀ j : Fin 3, ∀ x y : ℝ, |x| < ρ₁ → |y| < ρ₁ →
            (Ψ j (x, y)).1.im = 0 ∧ (Ψ j (x, y)).2.im = 0) := by
  obtain ⟨K₁, ρ₀, RA, hK₁, hρ₀, hRA, hρ₀_sq, hsym⟩ := exists_saddle_canonical_sym_chart
  obtain ⟨K₂, hK₂, hK₂_inv5, hstep⟩ := slowStep_uniform_strip
  obtain ⟨K₃, C_s, hK₃, hCs, heig⟩ := saddle_eigenbasis_spec
  set ρ₁ : ℝ := ρ₀ / 12
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; positivity
  have hρ₁_sq : ρ₁ ^ 2 ≤ RA := by dsimp [ρ₁]; nlinarith [hρ₀_sq, hρ₀]
  set K₀ : ℝ := min (min K₁ K₂) (min K₃ (min (kMaxInv 1) (1 / (5 * (C_s + 1)))))
  have hKinv1_pos : 0 < kMaxInv 1 := kMaxInv_pos 1
  have hK₀_inv5 : K₀ ≤ kMaxInv 5 := ((min_le_left _ _).trans (min_le_right _ _)).trans hK₂_inv5
  refine ⟨K₀, ρ₁, RA, by dsimp [K₀]; positivity, hρ₁_pos, hRA, hρ₁_sq, hK₀_inv5, ?_⟩
  intro K hK0 hKK₀
  have hKK₁ : K ≤ K₁ := hKK₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKK₂ : K ≤ K₂ := hKK₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKK₃ : K ≤ K₃ := hKK₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKinv1 : K ≤ kMaxInv 1 := hKK₀.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK₀.trans hK₀_inv5
  have hK_sm : K ≤ 1 / (5 * (C_s + 1)) :=
    hKK₀.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨hh0, hh1, A_can, Φ_sym, hΦ_diff, hA_diff, hA0, hA_bd, hA_real, hΦ0, _, hΦ_props, hΦ_real⟩ :=
    hsym hK0 hKK₁
  obtain ⟨_, _, hs_pos, hs_err, _⟩ := heig hK0 hKK₃
  have hs_bds : 4 / 5 ≤ saddleScale K ∧ saddleScale K ≤ 5 / 4 := by
    have hCK : C_s * K ≤ 1 / 5 := by
      have := (le_div_iff₀ (by positivity : 0 < 5 * (C_s + 1))).mp hK_sm; nlinarith
    rw [abs_le] at hs_err; exact ⟨by linarith, by linarith⟩
  obtain ⟨heig_det, _, _, _, heig_inv, heig_rev⟩ := eigMat_props_of_pos hs_pos
  set h := Splitting.R01.hSaddle K
  set Ψ := psiChart K Φ_sym A_can
  have hsig_in : ∀ (τ : ℝ), |τ| ≤ 1 / 2 → ∀ z ∈ ball (0 : ℂ × ℂ) (ρ₀ / 3),
      sigmaCan τ A_can z ∈ ball (0 : ℂ × ℂ) ρ₀ := fun τ hτ z hz =>
    sigmaCan_maps_ball (by nlinarith [hρ₀_sq, hρ₀]) (by linarith) hτ hA_bd hz
  have hρ₁_sub : ball (0 : ℂ × ℂ) ρ₁ ⊆ ball (0 : ℂ × ℂ) (ρ₀ / 3) := ball_subset_ball (by dsimp [ρ₁]; linarith)
  have hρ₁_sub0 : ball (0 : ℂ × ℂ) ρ₁ ⊆ ball (0 : ℂ × ℂ) ρ₀ := ball_subset_ball (by dsimp [ρ₁]; linarith)
  have hΨ0_bd : ∀ w ∈ ball (0 : ℂ × ℂ) ρ₀, ‖Ψ 0 w‖ ≤ 1 / 6 := fun w hw => by
    have hΦn : ‖Φ_sym w‖ ≤ 1 / 12 := max_le (hΦ_props w hw).1 (hΦ_props w hw).2.1
    calc ‖eigLin K (Φ_sym w)‖ ≤ 2 * ‖Φ_sym w‖ := (eigLin_norm_le hs_bds.1 hs_bds.2 _).1
      _ ≤ 1 / 6 := by linarith
  have hΨ0_diff_det : ∀ w ∈ ball (0 : ℂ × ℂ) ρ₀, DifferentiableAt ℂ (Ψ 0) w ∧ (jacMat (Ψ 0) w).det = 1 := by
    intro w hw
    have h1 := hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    have h2 := eigLin_hasFDerivAt K (Φ_sym w)
    refine ⟨h2.1.comp w h1, ?_⟩
    change (jacMat (eigLin K ∘ Φ_sym) w).det = 1
    rw [jacMat_comp h2.1 h1, Matrix.det_mul, h2.2, (hΦ_props w hw).2.2.1, mul_one,
      show ((eigMat K).map Complex.ofReal).det = ((eigMat K).det : ℂ) by simp [Matrix.det_fin_two], heig_det]; simp
  have hstep_from_0 : ∀ w ∈ ball (0 : ℂ × ℂ) ρ₀,
      let z0 := Ψ 0 w; let z1 := slowStep K z0; let z2 := slowStep K z1
      |z0.1.im| < 1 / 2 ∧ ‖z0.2‖ ≤ 1 / 2 ∧ |z1.1.im| < 1 ∧ ‖z1.2‖ ≤ 1 ∧ |z2.1.im| < 3 / 2 ∧ ‖z2.2‖ ≤ 3 / 2 ∧
      |(radianStepC K (slowToRad K z0)).1.im| < 4 ∧ |(radianStepC K (slowToRad K z1)).1.im| < 4 ∧
      DifferentiableAt ℂ (slowStep K) z0 ∧ (jacMat (slowStep K) z0).det = 1 ∧
      DifferentiableAt ℂ (slowStep K) z1 ∧ (jacMat (slowStep K) z1).det = 1 := by
    intro w hw
    have hn0 := hΨ0_bd w hw
    rw [Prod.norm_def] at hn0
    have hq0 : |(Ψ 0 w).1.im| < 1 / 2 :=
      (Complex.abs_im_le_norm _).trans_lt ((le_max_left ‖(Ψ 0 w).1‖ ‖(Ψ 0 w).2‖).trans_lt (by linarith))
    have hY0 : ‖(Ψ 0 w).2‖ ≤ 1 / 2 := (le_max_right ‖(Ψ 0 w).1‖ ‖(Ψ 0 w).2‖).trans (by linarith)
    obtain ⟨dq1, dY1, hr0, hd0, hdet0⟩ := hstep hK0 hKK₂ (Ψ 0 w) (by linarith) (by linarith)
    set z1 := slowStep K (Ψ 0 w)
    have hq1 : |z1.1.im| < 1 := by
      have hi : |(z1.1 - ((Ψ 0 w).1 + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans dq1
      calc |z1.1.im| = |(z1.1 - ((Ψ 0 w).1 + (ω : ℂ))).im + (Ψ 0 w).1.im| := by simp
        _ ≤ |(z1.1 - ((Ψ 0 w).1 + (ω : ℂ))).im| + |(Ψ 0 w).1.im| := abs_add_le _ _
        _ < 1 := by linarith
    have hY1 : ‖z1.2‖ ≤ 1 := by have h' := norm_add_le (z1.2 - (Ψ 0 w).2) (Ψ 0 w).2; rw [sub_add_cancel] at h'; linarith
    obtain ⟨dq2, dY2, hr1, hd1, hdet1⟩ := hstep hK0 hKK₂ z1 (by linarith) (by linarith)
    set z2 := slowStep K z1
    have hq2 : |z2.1.im| < 3 / 2 := by
      have hi : |(z2.1 - (z1.1 + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans dq2
      calc |z2.1.im| = |(z2.1 - (z1.1 + (ω : ℂ))).im + z1.1.im| := by simp
        _ ≤ |(z2.1 - (z1.1 + (ω : ℂ))).im| + |z1.1.im| := abs_add_le _ _
        _ < 3 / 2 := by linarith
    have hY2 : ‖z2.2‖ ≤ 3 / 2 := by have h' := norm_add_le (z2.2 - z1.2) z1.2; rw [sub_add_cancel] at h'; linarith
    exact ⟨hq0, hY0, hq1, hY1, hq2, hY2, hr0, hr1, hd0, hdet0, hd1, hdet1⟩
  have hcyc := slowStep_zero_cycle hK0 hKinv1
  have hΨ0_0 : Ψ 0 0 = (0, 0) := by change eigLin K (Φ_sym 0) = (0, 0); rw [hΦ0]; simp [eigLin, Prod.zero_eq_mk]
  have hΨ1_0 : Ψ 1 0 = ((ω : ℂ), 0) := by
    change slowStep K (Ψ 0 (sigmaCan (-(h / 3)) A_can 0)) = _; rw [sigmaCan_zero_pt, hΨ0_0, hcyc.1]
  have hΨ2_0 : Ψ 2 0 = (2 * (ω : ℂ), 0) := by
    change slowStep K (slowStep K (Ψ 0 (sigmaCan (-(2 * h / 3)) A_can 0))) = _
    rw [sigmaCan_zero_pt, hΨ0_0, hcyc.1, hcyc.2.1]
  have hdiff_det : ∀ j : Fin 3, ∀ z ∈ ball (0 : ℂ × ℂ) ρ₁, DifferentiableAt ℂ (Ψ j) z ∧ (jacMat (Ψ j) z).det = 1 := by
    intro j z hz; fin_cases j <;> dsimp only
    · exact hΨ0_diff_det z (hρ₁_sub0 hz)
    · obtain ⟨hsd, hsdet⟩ := sigmaCan_diff_and_det hρ₁_pos hρ₁_sq (-(h / 3)) hA_diff hA0
      have hw := hsig_in (-(h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z (hρ₁_sub hz)
      have hds := hsd.differentiableAt (isOpen_ball.mem_nhds hz)
      obtain ⟨hd0, hdet0⟩ := hΨ0_diff_det _ hw
      obtain ⟨_, _, _, _, _, _, _, _, hds1, hdet1, _, _⟩ := hstep_from_0 _ hw
      change DifferentiableAt ℂ (slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(h / 3)) A_can)) z ∧
        (jacMat (slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(h / 3)) A_can)) z).det = 1
      have hc0 := hd0.comp z hds
      refine ⟨hds1.comp z hc0, ?_⟩
      rw [jacMat_comp (g := slowStep K) (f := Ψ 0 ∘ sigmaCan (-(h / 3)) A_can) hds1 hc0,
        jacMat_comp (g := Ψ 0) (f := sigmaCan (-(h / 3)) A_can) hd0 hds, Matrix.det_mul, Matrix.det_mul]
      dsimp only [Function.comp_apply]; rw [hdet1, hdet0, hsdet z hz]; ring
    · obtain ⟨hsd, hsdet⟩ := sigmaCan_diff_and_det hρ₁_pos hρ₁_sq (-(2 * h / 3)) hA_diff hA0
      have hw := hsig_in (-(2 * h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z (hρ₁_sub hz)
      have hds := hsd.differentiableAt (isOpen_ball.mem_nhds hz)
      obtain ⟨hd0, hdet0⟩ := hΨ0_diff_det _ hw
      obtain ⟨_, _, _, _, _, _, _, _, hds1, hdet1, hds2, hdet2⟩ := hstep_from_0 _ hw
      change DifferentiableAt ℂ (slowStep K ∘ (slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(2 * h / 3)) A_can))) z ∧
        (jacMat (slowStep K ∘ (slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(2 * h / 3)) A_can))) z).det = 1
      have hc0 := hd0.comp z hds; have hc1 := hds1.comp z hc0
      refine ⟨hds2.comp z hc1, ?_⟩
      rw [jacMat_comp (g := slowStep K) (f := slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(2 * h / 3)) A_can)) hds2 hc1,
        jacMat_comp (g := slowStep K) (f := Ψ 0 ∘ sigmaCan (-(2 * h / 3)) A_can) hds1 hc0,
        jacMat_comp (g := Ψ 0) (f := sigmaCan (-(2 * h / 3)) A_can) hd0 hds,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      dsimp only [Function.comp_apply]; rw [hdet2, hdet1, hdet0, hsdet z hz]; ring
  have h1step : ∀ z ∈ ball (0 : ℂ × ℂ) ρ₁,
      slowStep K (Ψ 0 z) = Ψ 1 (sigmaCan (h / 3) A_can z) ∧
      slowStep K (Ψ 1 z) = Ψ 2 (sigmaCan (h / 3) A_can z) ∧
      slowStep K (Ψ 2 z) =
        ((Ψ 0 (sigmaCan (h / 3) A_can z)).1 + 2 * (Real.pi : ℂ), (Ψ 0 (sigmaCan (h / 3) A_can z)).2) := by
    intro z hz
    refine ⟨?_, ?_, ?_⟩
    · change slowStep K (Ψ 0 z) = slowStep K (Ψ 0 (sigmaCan (-(h / 3)) A_can (sigmaCan (h / 3) A_can z)))
      rw [sigmaCan_add, neg_add_cancel, sigmaCan_zero_time]
    · change slowStep K (slowStep K (Ψ 0 (sigmaCan (-(h / 3)) A_can z))) =
        slowStep K (slowStep K (Ψ 0 (sigmaCan (-(2 * h / 3)) A_can (sigmaCan (h / 3) A_can z))))
      rw [sigmaCan_add, show -(2 * h / 3) + h / 3 = -(h / 3) by ring]
    · set w := sigmaCan (-(2 * h / 3)) A_can z
      have hw := hsig_in (-(2 * h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z (hρ₁_sub hz)
      have hconj_w : slowStep3 K (Ψ 0 w) = Ψ 0 (sigmaCan (h / 3) A_can z) := by
        have h3 := congrArg (eigLin K) (hΦ_props w hw).2.2.2.2
        change eigLin K (eigLinInv K (slowStep3 K (Ψ 0 w))) = Ψ 0 (sigmaCan h A_can w) at h3
        rw [heig_inv] at h3; rw [h3]; dsimp only [w]; rw [sigmaCan_add, show h + -(2 * h / 3) = h / 3 by ring]
      have h3_eq : slowStep K (Ψ 2 z) = ((slowStep3 K (Ψ 0 w)).1 + 2 * (Real.pi : ℂ), (slowStep3 K (Ψ 0 w)).2) := by
        change slowStep K (slowStep K (slowStep K (Ψ 0 w))) = _; unfold slowStep3; dsimp only; exact Prod.ext (by simp) rfl
      rw [h3_eq, hconj_w]
  have hrev_all : ∀ z ∈ ball (0 : ℂ × ℂ) ρ₁,
      slowRev (Ψ 0 z) = Ψ 0 (Prod.swap z) ∧
      slowRevPi (Ψ 1 z) = Ψ 2 (Prod.swap z) ∧ slowRevPi (Ψ 2 z) = Ψ 1 (Prod.swap z) := by
    have hrev0 : ∀ w ∈ ball (0 : ℂ × ℂ) ρ₀, slowRev (Ψ 0 w) = Ψ 0 (Prod.swap w) := fun w hw => by
      change slowRev (eigLin K (Φ_sym w)) = eigLin K (Φ_sym (Prod.swap w))
      rw [(hΦ_props w hw).2.2.2.1]; exact (heig_rev (Φ_sym w)).symm
    have h12_all : ∀ z ∈ ball (0 : ℂ × ℂ) ρ₁, slowRevPi (Ψ 1 z) = Ψ 2 (Prod.swap z) := by
      intro z hz
      have hswap_z : Prod.swap z ∈ ball (0 : ℂ × ℂ) ρ₁ := by
        rw [mem_ball_zero_iff, Prod.norm_def] at hz ⊢; simpa [Prod.swap, max_comm] using hz
      set w := sigmaCan (-(h / 3)) A_can z
      have hw := hsig_in (-(h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z (hρ₁_sub hz)
      obtain ⟨hq0, hY0, hq1, hY1, _, _, hr0, _, _, _, _, _⟩ := hstep_from_0 w hw
      have hsz1_im : |(slowRev (Ψ 1 z)).1.im| < 1 := by
        change |-(slowStep K (Ψ 0 w)).1.im| < 1; rw [abs_neg]; exact hq1
      obtain ⟨dq', _, hr', _, _⟩ := hstep hK0 hKK₂ (slowRev (Ψ 1 z)) (by linarith) (by exact hY1.trans (by norm_num))
      have hq2' : |(slowStep K (slowRev (Ψ 1 z))).1.im| < 2 := by
        have hi : |((slowStep K (slowRev (Ψ 1 z))).1 - ((slowRev (Ψ 1 z)).1 + (ω : ℂ))).im| ≤ 1 / 4 :=
          (Complex.abs_im_le_norm _).trans dq'
        calc |(slowStep K (slowRev (Ψ 1 z))).1.im|
            = |((slowStep K (slowRev (Ψ 1 z))).1 - ((slowRev (Ψ 1 z)).1 + (ω : ℂ))).im + (slowRev (Ψ 1 z)).1.im| := by simp
          _ ≤ |((slowStep K (slowRev (Ψ 1 z))).1 - ((slowRev (Ψ 1 z)).1 + (ω : ℂ))).im| + |(slowRev (Ψ 1 z)).1.im| := abs_add_le _ _
          _ < 2 := by linarith
      have hinvol := slowStep_rev_invol hK0 hKinv5 (z := Ψ 0 w) (by linarith) (by linarith) hr0.le hr'.le hq2'
      have hstep_rev1 : slowStep K (slowRev (Ψ 1 z)) = Ψ 0 (sigmaCan (h / 3) A_can (Prod.swap z)) := by
        have h1 := congrArg slowRev hinvol; rw [slowRev_invol, hrev0 w hw] at h1
        change slowStep K (slowRev (Ψ 1 z)) = Ψ 0 (Prod.swap w) at h1
        rw [h1]; dsimp only [w]; rw [sigmaCan_swap, neg_neg]
      set w2 := sigmaCan (-(2 * h / 3)) A_can (Prod.swap z)
      have hw2 := hsig_in (-(2 * h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) (Prod.swap z) (hρ₁_sub hswap_z)
      obtain ⟨_, _, _, _, hq2s, hY2s, _, _, _, _, _, _⟩ := hstep_from_0 w2 hw2
      change |(Ψ 2 (Prod.swap z)).1.im| < 3 / 2 at hq2s
      change ‖(Ψ 2 (Prod.swap z)).2‖ ≤ 3 / 2 at hY2s
      have hsh_im : |((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2).1.im| < 2 := by
        dsimp only; simpa using hq2s.trans (by norm_num : (3 / 2 : ℝ) < 2)
      obtain ⟨_, _, hr2_sh, _, _⟩ := hstep hK0 hKK₂ ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2)
        hsh_im (by dsimp only; linarith)
      have hstep_sub : slowStep K ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2) =
          Ψ 0 (sigmaCan (h / 3) A_can (Prod.swap z)) := by
        rw [slowStep_sub_two_pi hKinv5 (by linarith) hr2_sh.le, (h1step (Prod.swap z) hswap_z).2.2]
        exact Prod.ext (by simp) rfl
      have hrad_eq : slowToRad K (slowRev (Ψ 1 z)) =
          slowToRad K ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2) := by
        have hKinv4 : |K| ≤ kMaxInv 4 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
        have h1 : radianStepC K (slowToRad K (slowRev (Ψ 1 z))) =
            radianStepC K (slowToRad K ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2)) := by
          rw [← slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hr'.le hKinv4,
            ← slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hr2_sh.le hKinv4]
          exact congrArg (slowToRad K) (hstep_rev1.trans hstep_sub.symm)
        have hinv_rad : ∀ u v : ℂ × ℂ, radianStepC K u = radianStepC K v → u = v := fun ⟨x1, y1⟩ ⟨x2, y2⟩ huv => by
          unfold radianStepC at huv; dsimp only at huv
          have hx : x1 = x2 := by linear_combination congrArg Prod.fst huv - congrArg Prod.snd huv
          subst hx; exact Prod.ext rfl (by linear_combination congrArg Prod.snd huv)
        exact hinv_rad _ _ h1
      have hKinv3 : |K| ≤ kMaxInv (2 + 1) := by
        have h' : |K| ≤ kMaxInv 3 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
        norm_num; exact h'
      have hrev1_eq : slowRev (Ψ 1 z) = ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2) := by
        have := congrArg (radToSlow K) hrad_eq
        rwa [radToSlow_slowToRad (ρ := 2) (by norm_num) hK0 (by linarith) hKinv3,
          radToSlow_slowToRad (ρ := 2) (by norm_num) hK0 hsh_im.le hKinv3] at this
      rw [slowRevPi_eq_add_two_pi, hrev1_eq]; exact Prod.ext (by simp) rfl
    intro z hz
    have hswap_z : Prod.swap z ∈ ball (0 : ℂ × ℂ) ρ₁ := by
      rw [mem_ball_zero_iff, Prod.norm_def] at hz ⊢; simpa [Prod.swap, max_comm] using hz
    refine ⟨hrev0 z (hρ₁_sub0 hz), h12_all z hz, ?_⟩
    have hsw := h12_all (Prod.swap z) hswap_z; rw [Prod.swap_swap] at hsw; rw [← hsw, slowRevPi_invol]
  refine ⟨hh0, hh1, A_can, Φ_sym, hA_diff, hA0, hA_bd, hA_real, hΨ0_0, hΨ1_0, hΨ2_0,
    fun j z hz => (hdiff_det j z hz).1.differentiableWithinAt, fun j z hz => (hdiff_det j z hz).2,
    h1step, hrev_all, ?_⟩
  intro j x y hx hy
  have hz_in : ((x : ℂ), (y : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ₁ := by
    rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt hx hy
  have hxy_RA : |x * y| ≤ RA := by
    rw [abs_mul]; calc |x| * |y| ≤ ρ₁ * ρ₁ := mul_le_mul hx.le hy.le (abs_nonneg _) hρ₁_pos.le
      _ = ρ₁ ^ 2 := (sq ρ₁).symm
      _ ≤ RA := hρ₁_sq
  have hΨ0_real : ∀ a b : ℝ, |a| < ρ₀ → |b| < ρ₀ → (Ψ 0 (a, b)).1.im = 0 ∧ (Ψ 0 (a, b)).2.im = 0 := by
    intro a b ha hb; obtain ⟨h1, h2⟩ := hΦ_real a b ha hb
    unfold Ψ psiChart eigLin; dsimp only; simp [Complex.add_im, Complex.mul_im, h1, h2]
  have hstep_real : ∀ w : ℂ × ℂ, w.1.im = 0 → w.2.im = 0 →
      (slowStep K w).1.im = 0 ∧ (slowStep K w).2.im = 0 := fun w hw1 hw2 => by
    have hw_eq : w = ((w.1.re : ℂ), (w.2.re : ℂ)) := Prod.ext (Complex.ext rfl hw1) (Complex.ext rfl hw2)
    rw [hw_eq]; exact slowStep_real_im hKinv5 w.1.re w.2.re
  fin_cases j <;> dsimp only
  · exact hΨ0_real x y (hx.trans (by dsimp [ρ₁]; linarith)) (hy.trans (by dsimp [ρ₁]; linarith))
  · have hw := hsig_in (-(h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) _ (hρ₁_sub hz_in)
    obtain ⟨hs1, hs2⟩ := sigmaCan_real (-(h / 3)) hA_real hxy_RA
    set s := sigmaCan (-(h / 3)) A_can ((x : ℂ), (y : ℂ))
    have hs_eq : s = ((s.1.re : ℂ), (s.2.re : ℂ)) := Prod.ext (Complex.ext rfl hs1) (Complex.ext rfl hs2)
    have hs_bd := mem_ball_zero_iff.mp hw
    rw [hs_eq, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hs_bd
    have h0r := hΨ0_real s.1.re s.2.re ((le_max_left _ _).trans_lt hs_bd) ((le_max_right _ _).trans_lt hs_bd)
    change (slowStep K (Ψ 0 s)).1.im = 0 ∧ (slowStep K (Ψ 0 s)).2.im = 0
    rw [hs_eq]; exact hstep_real _ h0r.1 h0r.2
  · have hw := hsig_in (-(2 * h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) _ (hρ₁_sub hz_in)
    obtain ⟨hs1, hs2⟩ := sigmaCan_real (-(2 * h / 3)) hA_real hxy_RA
    set s := sigmaCan (-(2 * h / 3)) A_can ((x : ℂ), (y : ℂ))
    have hs_eq : s = ((s.1.re : ℂ), (s.2.re : ℂ)) := Prod.ext (Complex.ext rfl hs1) (Complex.ext rfl hs2)
    have hs_bd := mem_ball_zero_iff.mp hw
    rw [hs_eq, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hs_bd
    have h0r := hΨ0_real s.1.re s.2.re ((le_max_left _ _).trans_lt hs_bd) ((le_max_right _ _).trans_lt hs_bd)
    have h1r := hstep_real _ h0r.1 h0r.2
    change (slowStep K (slowStep K (Ψ 0 s))).1.im = 0 ∧ (slowStep K (slowStep K (Ψ 0 s))).2.im = 0
    rw [hs_eq]; exact hstep_real _ h1r.1 h1r.2

end SmallParameterStandardMap.ReturnGeom.R02
