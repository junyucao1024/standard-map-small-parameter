module

public import SmallParameterStandardMap.Rigidity.R11.Step2c2b3_StableArcTransport
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3a1a): Euclidean Density-Point Calculus and Lifted Orbit Derivatives

1. Equivalence of `‖·‖` (`max` norm) and `norm2` on `ℝ × ℝ`, and `clmToMat` / `matToCLM`.
2. `IsDensityPoint`, `ae_isDensityPoint`, `exists_mem_closedBall_of_isDensityPoint`,
   `uniqueDiffWithinAt_of_isDensityPoint`, and `fderivWithin_eq_of_eqOn_density`.
3. `radianArea_image_eq_zero_of_volume_zero`: `volume`-null sets in `ℝ × ℝ` project to
   `radianArea`-null sets on `RadianTorus`.
4. Two-sided lifted sine orbit `scheduleLiftZ`, two-sided cocycle matrix `cocycleZMat`, and
   `hasFDerivAt_scheduleLiftZ`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. `norm` vs `norm2` and `clmToMat` / `matToCLM` on `ℝ × ℝ` -/

lemma norm_le_norm2 (v : ℝ × ℝ) : ‖v‖ ≤ norm2 v := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold norm2 normSq2
  refine max_le ?_ ?_
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.2])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.1])

lemma norm2_le_sqrt_two_mul_norm (v : ℝ × ℝ) : norm2 v ≤ Real.sqrt 2 * ‖v‖ := by
  have h1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have h2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have hsq : v.1 ^ 2 + v.2 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    have ha : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg v)])
    have hb : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg v)])
    linarith
  unfold norm2 normSq2
  calc Real.sqrt (v.1 ^ 2 + v.2 ^ 2) ≤ Real.sqrt (2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * Real.sqrt (‖v‖ ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg v)]

lemma norm2_le_two_mul_norm (v : ℝ × ℝ) : norm2 v ≤ 2 * ‖v‖ :=
  (norm2_le_sqrt_two_mul_norm v).trans (mul_le_mul_of_nonneg_right
    (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num))
    (norm_nonneg v))

/-- Matrix representation of a continuous linear map `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
def clmToMat (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2]

/-- Continuous linear map `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` associated with a `2 × 2` real matrix. -/
def matToCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := matApp M
      map_add' := fun u v => by
        ext <;> simp only [matApp, Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun c u => by
        ext <;> simp only [matApp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring }

lemma matToCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : matToCLM M v = matApp M v := rfl

lemma matApp_clmToMat (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) :
    matApp (clmToMat L) v = L v := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  ext <;> simp [matApp, clmToMat, mul_comm]

lemma matToCLM_clmToMat (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : matToCLM (clmToMat L) = L :=
  ContinuousLinearMap.ext fun v => matApp_clmToMat L v

lemma clmToMat_matToCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : clmToMat (matToCLM M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clmToMat, matToCLM_apply, matApp]

lemma clmToMat_comp (L₁ L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    clmToMat (L₁.comp L₂) = clmToMat L₁ * clmToMat L₂ := by
  have h : ∀ v : ℝ × ℝ, matApp (clmToMat (L₁.comp L₂)) v = matApp (clmToMat L₁ * clmToMat L₂) v := fun v => by
    rw [matApp_clmToMat, ContinuousLinearMap.comp_apply, matApp_mul, matApp_clmToMat, matApp_clmToMat]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [matApp] using congrArg Prod.fst (h (1, 0))
  · simpa [matApp] using congrArg Prod.fst (h (0, 1))
  · simpa [matApp] using congrArg Prod.snd (h (1, 0))
  · simpa [matApp] using congrArg Prod.snd (h (0, 1))

lemma clmToMat_id : clmToMat (ContinuousLinearMap.id ℝ (ℝ × ℝ)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clmToMat]

/-! ### 2. Lebesgue density points and `UniqueDiffWithinAt` on `ℝ × ℝ` -/

/-- `z` is a Lebesgue density point of `S ⊆ ℝ × ℝ`. -/
def IsDensityPoint (S : Set (ℝ × ℝ)) (z : ℝ × ℝ) : Prop :=
  Tendsto (fun r : ℝ => (volume : Measure (ℝ × ℝ)) (S ∩ closedBall z r) / volume (closedBall z r))
    (𝓝[>] 0) (𝓝 1)

lemma volume_closedBall_prod (z : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (ℝ × ℝ)) (closedBall z r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  have hcb : closedBall z r = Icc (z.1 - r) (z.1 + r) ×ˢ Icc (z.2 - r) (z.2 + r) := by
    ext ⟨x, y⟩
    simp only [mem_closedBall, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      Real.norm_eq_abs, max_le_iff, abs_le, mem_prod, mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hcb, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma ae_isDensityPoint (S : Set (ℝ × ℝ)) :
    ∀ᵐ z ∂((volume : Measure (ℝ × ℝ)).restrict S), IsDensityPoint S z := by
  have h := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure (ℝ × ℝ))) S 1
  filter_upwards [h] with z hz
  exact hz (fun _ => z) id tendsto_id (eventually_nhdsWithin_of_forall fun r hr => by
    rw [mem_closedBall, dist_self]; exact mul_nonneg zero_le_one (le_of_lt hr))

lemma exists_mem_closedBall_of_isDensityPoint {S : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hd : IsDensityPoint S z) (v : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (S ∩ closedBall (z + r • v) (ε * r)).Nonempty := by
  let K : ℝ := ‖v‖ + ε
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg v) hε
  have hscale : Tendsto (fun r : ℝ => K * r) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (tendsto_const_nhds (x := K)).mul (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))),
      eventually_nhdsWithin_of_forall fun r hr => mul_pos hK_pos hr⟩
  have hratio := hd.comp hscale
  have hq_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / K) ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos (div_pos hε hK_pos))
  have hthresh : (1 : ℝ≥0∞) - ENNReal.ofReal ((ε / K) ^ 2) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq_pos.ne'
  have hev := (hratio.eventually (Ioi_mem_nhds hthresh)).and self_mem_nhdsWithin
  filter_upwards [hev] with r ⟨hrat, hr_pos⟩
  have hsub : closedBall (z + r • v) (ε * r) ⊆ closedBall z (K * r) := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    calc ‖w - z‖ = ‖(w - (z + r • v)) + r • v‖ := by congr 1; abel
      _ ≤ ‖w - (z + r • v)‖ + ‖r • v‖ := norm_add_le _ _
      _ ≤ ε * r + r * ‖v‖ := by
        gcongr; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      _ = K * r := by simp only [K]; ring
  have hvol_big : (volume : Measure (ℝ × ℝ)) (closedBall z (K * r)) = ENNReal.ofReal ((2 * (K * r)) ^ 2) :=
    volume_closedBall_prod z (mul_pos hK_pos hr_pos).le
  have hvol_sm : (volume : Measure (ℝ × ℝ)) (closedBall (z + r • v) (ε * r)) = ENNReal.ofReal ((2 * (ε * r)) ^ 2) :=
    volume_closedBall_prod (z + r • v) (mul_pos hε hr_pos).le
  have hbig_ne0 : (volume : Measure (ℝ × ℝ)) (closedBall z (K * r)) ≠ 0 := by
    rw [hvol_big]; exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by positivity))).ne'
  have hbig_neT : (volume : Measure (ℝ × ℝ)) (closedBall z (K * r)) ≠ ⊤ := by
    rw [hvol_big]; exact ENNReal.ofReal_ne_top
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hdisj : Disjoint (S ∩ closedBall z (K * r)) (closedBall (z + r • v) (ε * r)) :=
    Set.disjoint_left.mpr fun w hw1 hw2 => by
      have : w ∈ S ∩ closedBall (z + r • v) (ε * r) := ⟨hw1.1, hw2⟩
      rw [hempty] at this; exact this
  have hsum_le : volume (S ∩ closedBall z (K * r)) + volume (closedBall (z + r • v) (ε * r)) ≤
      volume (closedBall z (K * r)) := by
    rw [← measure_union hdisj measurableSet_closedBall]
    exact measure_mono (union_subset inter_subset_right hsub)
  have hdiv_le : volume (S ∩ closedBall z (K * r)) / volume (closedBall z (K * r)) +
      volume (closedBall (z + r • v) (ε * r)) / volume (closedBall z (K * r)) ≤ 1 := by
    rw [← ENNReal.add_div, ENNReal.div_le_iff_le_mul (Or.inl hbig_ne0) (Or.inl hbig_neT), one_mul]
    exact hsum_le
  have hsm_ratio : volume (closedBall (z + r • v) (ε * r)) / volume (closedBall z (K * r)) =
      ENNReal.ofReal ((ε / K) ^ 2) := by
    rw [hvol_sm, hvol_big, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (by positivity))]
    congr 1; field_simp
  rw [hsm_ratio] at hdiv_le
  have hle1 : volume (S ∩ closedBall z (K * r)) / volume (closedBall z (K * r)) ≤
      1 - ENNReal.ofReal ((ε / K) ^ 2) :=
    ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hdiv_le
  exact not_lt_of_ge hle1 hrat

lemma uniqueDiffWithinAt_of_isDensityPoint {S : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hd : IsDensityPoint S z) : UniqueDiffWithinAt ℝ S z := by
  have htgt : ∀ v : ℝ × ℝ, v ∈ tangentConeAt ℝ S z := fun v => by
    have hseq : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < ((n : ℝ) + 1)⁻¹ ∧
        (S ∩ closedBall (z + r • v) (((n : ℝ) + 1)⁻¹ * r)).Nonempty := fun n => by
      have hev := (exists_mem_closedBall_of_isDensityPoint hd v (ε := ((n : ℝ) + 1)⁻¹) (by positivity)).and
        ((eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => hr).and
          (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))))
      obtain ⟨r, hne, hr0, hrlt⟩ := hev.exists
      exact ⟨r, hr0, hrlt, hne⟩
    choose r hr0 hrlt hne using hseq
    choose w hwS hwB using hne
    refine mem_tangentConeAt_of_seq atTop (fun n => (r n)⁻¹) (fun n => w n - z) ?_ ?_ ?_
    · rw [Metric.tendsto_atTop]
      intro δ hδ
      have hK_pos : 0 < ‖v‖ + 1 := by positivity
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ hK_pos)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_zero_right]
      have hB := mem_closedBall.mp (hwB n)
      rw [dist_eq_norm] at hB
      have hr_le : r n < ((n : ℝ) + 1)⁻¹ := hrlt n
      have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc ‖w n - z‖ = ‖(w n - (z + r n • v)) + r n • v‖ := by congr 1; abel
        _ ≤ ‖w n - (z + r n • v)‖ + ‖r n • v‖ := norm_add_le _ _
        _ ≤ ((n : ℝ) + 1)⁻¹ * r n + r n * ‖v‖ := by
          gcongr; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 n)]
        _ ≤ 1 * r n + r n * ‖v‖ := by gcongr; exact (hr0 n).le
        _ = (‖v‖ + 1) * r n := by ring
        _ < (‖v‖ + 1) * ((n : ℝ) + 1)⁻¹ := mul_lt_mul_of_pos_left hr_le hK_pos
        _ ≤ (‖v‖ + 1) * ((N : ℝ) + 1)⁻¹ := by gcongr
        _ < (‖v‖ + 1) * (δ / (‖v‖ + 1)) := mul_lt_mul_of_pos_left (by rwa [← one_div]) hK_pos
        _ = δ := mul_div_cancel₀ δ hK_pos.ne'
    · exact Eventually.of_forall fun n => by simpa [add_sub_cancel] using hwS n
    · rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hB := mem_closedBall.mp (hwB n)
      rw [dist_eq_norm] at hB
      have heq : (r n)⁻¹ • (w n - z) - v = (r n)⁻¹ • (w n - (z + r n • v)) := by
        rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hr0 n).ne', one_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr0 n))]
      calc (r n)⁻¹ * ‖w n - (z + r n • v)‖
          ≤ (r n)⁻¹ * (((n : ℝ) + 1)⁻¹ * r n) := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (hr0 n).le)
        _ = ((n : ℝ) + 1)⁻¹ := by field_simp [(hr0 n).ne']
        _ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
        _ < δ := by rwa [← one_div]
  refine ⟨?_, ?_⟩
  · rw [show tangentConeAt ℝ S z = univ from eq_univ_iff_forall.mpr htgt]
    simp [Dense, Submodule.span_univ]
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hev := (exists_mem_closedBall_of_isDensityPoint hd 0 (ε := 1) one_pos).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hε))
    obtain ⟨r, ⟨w, hwS, hwB⟩, hrlt⟩ := hev.exists
    refine ⟨w, hwS, ?_⟩
    rw [mem_closedBall, smul_zero, add_zero, one_mul, dist_comm] at hwB
    exact lt_of_le_of_lt hwB hrlt

lemma fderivWithin_eq_of_eqOn_density {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (ℝ × ℝ) → F} {L₁ L₂ : (ℝ × ℝ) →L[ℝ] F} {S₁ S₂ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hf : HasFDerivWithinAt f L₁ S₁ z) (hg : HasFDerivWithinAt g L₂ S₂ z)
    (heq : EqOn f g (S₁ ∩ S₂)) (hz : z ∈ S₁ ∩ S₂) (hd : IsDensityPoint (S₁ ∩ S₂) z) :
    L₁ = L₂ := by
  have hf' : HasFDerivWithinAt f L₁ (S₁ ∩ S₂) z := hf.mono inter_subset_left
  have hg' : HasFDerivWithinAt f L₂ (S₁ ∩ S₂) z :=
    HasFDerivWithinAt.congr (hg.mono inter_subset_right) heq (heq hz)
  exact (uniqueDiffWithinAt_of_isDensityPoint hd).eq hf' hg'

/-! ### 3. Null-set transfer from `volume` on `ℝ × ℝ` to `radianArea` on `RadianTorus` -/

lemma radianArea_image_eq_zero_of_volume_zero {E : Set (ℝ × ℝ)}
    (hE_vol : (volume : Measure (ℝ × ℝ)) E = 0)
    (himg_m : MeasurableSet (radianLiftProj '' E)) :
    radianArea (radianLiftProj '' E) = 0 := by
  rw [SmallParameterStandardMap.Rigidity.R23.radianArea_eq_zero_iff_volume_lift himg_m]
  have hsub : torusCanonLift '' (radianLiftProj '' E) ⊆
      ⋃ k : ℤ × ℤ, (fun z : ℝ × ℝ => z + (2 * Real.pi * k.1, 2 * Real.pi * k.2)) '' E := by
    rintro w ⟨x, ⟨z, hzE, rfl⟩, rfl⟩
    have hproj : radianLiftProj (torusCanonLift (radianLiftProj z)) = radianLiftProj z :=
      radianLiftProj_torusCanonLift _
    obtain ⟨k₁, k₂, hk⟩ := (radianLiftProj_eq_iff _ _).mp hproj
    refine mem_iUnion.mpr ⟨(k₁, k₂), z, hzE, ?_⟩
    rw [hk]; ext <;> simp <;> ring
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  have htr : ((fun z : ℝ × ℝ => z + (2 * Real.pi * k.1, 2 * Real.pi * k.2)) '' E) =
      (fun z : ℝ × ℝ => z + (-(2 * Real.pi * k.1), -(2 * Real.pi * k.2))) ⁻¹' E := by
    ext w; constructor
    · rintro ⟨z, hzE, rfl⟩
      simp only [mem_preimage]
      convert hzE using 1
      ext <;> simp
    · intro hw
      exact ⟨w + (-(2 * Real.pi * k.1), -(2 * Real.pi * k.2)), hw, by ext <;> simp⟩
  rw [htr, measure_preimage_add_right]
  exact hE_vol

/-! ### 4. Two-sided lifted sine orbit `scheduleLiftZ` and `hasFDerivAt_scheduleLiftZ` -/

/-- Forward schedule index step on `Fin d.period`. -/
def finStepFwd (d : SineSchedule) (j : Fin d.period) : Fin d.period :=
  ⟨(j.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩

/-- Backward schedule index step on `Fin d.period`. -/
def finStepBwd (d : SineSchedule) (j : Fin d.period) : Fin d.period :=
  ⟨(j.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩

lemma finStepFwd_finStepBwd (d : SineSchedule) (j : Fin d.period) :
    finStepFwd d (finStepBwd d j) = j := by
  apply Fin.ext; unfold finStepFwd finStepBwd; dsimp only
  have hlt := j.isLt
  by_cases h0 : j.val = 0
  · simp [h0]
    have hpos := d.period_pos
    rw [show d.period - 1 + 1 = d.period by omega, Nat.mod_self]
  · rw [show j.val + d.period - 1 = (j.val - 1) + d.period by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j.val - 1 < d.period),
      show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hlt]

lemma finStepBwd_finStepFwd (d : SineSchedule) (j : Fin d.period) :
    finStepBwd d (finStepFwd d j) = j := by
  apply Fin.ext; unfold finStepFwd finStepBwd; dsimp only
  have hlt := j.isLt
  by_cases hlast : j.val + 1 = d.period
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d.period - 1 < d.period)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < d.period),
      show j.val + 1 + d.period - 1 = j.val + d.period by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- One-step forward lifted sine map at `Fin d.period` index `j`. -/
def scheduleLiftAt (A : ℝ) (d : SineSchedule) (j : Fin d.period) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * z.1 + A * d.entry j.val * Real.sin z.1 - z.2, z.1)

/-- One-step backward lifted sine map at `Fin d.period` index `j`. -/
def scheduleLiftInvAt (A : ℝ) (d : SineSchedule) (j : Fin d.period) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, 2 * w.2 + A * d.entry (finStepBwd d j).val * Real.sin w.2 - w.1)

lemma scheduleLiftAt_proj (A : ℝ) (d : SineSchedule) (j : Fin d.period) (z : ℝ × ℝ) :
    (finStepFwd d j, radianLiftProj (scheduleLiftAt A d j z)) = scheduleMap A d (j, radianLiftProj z) := by
  unfold scheduleLiftAt scheduleMap finStepFwd radianLiftProj sineRad
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only
  have hadd : ∀ a b : ℝ, ((a + b : ℝ) : RadianCircle) = (a : RadianCircle) + (b : RadianCircle) := fun _ _ => rfl
  have hsub : ∀ a b : ℝ, ((a - b : ℝ) : RadianCircle) = (a : RadianCircle) - (b : RadianCircle) := fun _ _ => rfl
  simp only [two_mul, hadd, hsub, Function.Periodic.lift_coe]
  abel

lemma scheduleLiftInvAt_proj (A : ℝ) (d : SineSchedule) (j : Fin d.period) (w : ℝ × ℝ) :
    (finStepBwd d j, radianLiftProj (scheduleLiftInvAt A d j w)) = scheduleInvMap A d (j, radianLiftProj w) := by
  have hback : scheduleMap A d (finStepBwd d j, radianLiftProj (scheduleLiftInvAt A d j w)) = (j, radianLiftProj w) := by
    rw [← scheduleLiftAt_proj, finStepFwd_finStepBwd]
    refine Prod.ext rfl (congrArg radianLiftProj ?_)
    unfold scheduleLiftAt scheduleLiftInvAt; ext <;> simp
  rw [← hback, R23.scheduleInvMap_scheduleMap]

/-- One-step forward lifted schedule map on `Fin d.period × (ℝ × ℝ)`. -/
def scheduleLiftStepFwd (A : ℝ) (d : SineSchedule) (p : Fin d.period × (ℝ × ℝ)) :
    Fin d.period × (ℝ × ℝ) :=
  (finStepFwd d p.1, scheduleLiftAt A d p.1 p.2)

/-- One-step backward lifted schedule map on `Fin d.period × (ℝ × ℝ)`. -/
def scheduleLiftStepBwd (A : ℝ) (d : SineSchedule) (p : Fin d.period × (ℝ × ℝ)) :
    Fin d.period × (ℝ × ℝ) :=
  (finStepBwd d p.1, scheduleLiftInvAt A d p.1 p.2)

/-- Two-sided lifted sine orbit `(i₀, z) ↦ (j_k, z_k)` on `Fin d.period × (ℝ × ℝ)`. -/
def scheduleLiftStepZ (A : ℝ) (d : SineSchedule) :
    ℤ → (Fin d.period × (ℝ × ℝ)) → (Fin d.period × (ℝ × ℝ))
  | Int.ofNat m, p => (scheduleLiftStepFwd A d)^[m] p
  | Int.negSucc m, p => (scheduleLiftStepBwd A d)^[m + 1] p

/-- Spatial component of `scheduleLiftStepZ`. -/
def scheduleLiftZ (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (k : ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (scheduleLiftStepZ A d k (i₀, z)).2

/-- Two-sided derivative cocycle matrix on `Fin d.period × RadianTorus`. -/
def cocycleZMat (A : ℝ) (d : SineSchedule) (p : Fin d.period × RadianTorus) : ℤ → Matrix (Fin 2) (Fin 2) ℝ
  | Int.ofNat m => cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m
  | Int.negSucc m => cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p (m + 1)

lemma scheduleLiftStepZ_proj (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (k : ℤ) (z : ℝ × ℝ) :
    ((scheduleLiftStepZ A d k (i₀, z)).1, radianLiftProj (scheduleLiftZ A d i₀ k z)) =
      orbitAt A d (i₀, radianLiftProj z) k := by
  cases k with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : scheduleLiftStepZ A d (Int.ofNat (m + 1)) (i₀, z) =
          scheduleLiftStepFwd A d (scheduleLiftStepZ A d (Int.ofNat m) (i₀, z)) :=
        Function.iterate_succ_apply' (scheduleLiftStepFwd A d) m (i₀, z)
      have horb : orbitAt A d (i₀, radianLiftProj z) (Int.ofNat (m + 1)) =
          scheduleMap A d (orbitAt A d (i₀, radianLiftProj z) (Int.ofNat m)) :=
        Function.iterate_succ_apply' (scheduleMap A d) m _
      simp only [scheduleLiftZ, hstep, scheduleLiftStepFwd] at *
      rw [horb, ← ih]
      exact scheduleLiftAt_proj A d _ _
  | negSucc m =>
    induction m with
    | zero => exact scheduleLiftInvAt_proj A d i₀ z
    | succ m ih =>
      have hstep : scheduleLiftStepZ A d (Int.negSucc (m + 1)) (i₀, z) =
          scheduleLiftStepBwd A d (scheduleLiftStepZ A d (Int.negSucc m) (i₀, z)) :=
        Function.iterate_succ_apply' (scheduleLiftStepBwd A d) (m + 1) (i₀, z)
      have horb : orbitAt A d (i₀, radianLiftProj z) (Int.negSucc (m + 1)) =
          scheduleInvMap A d (orbitAt A d (i₀, radianLiftProj z) (Int.negSucc m)) :=
        Function.iterate_succ_apply' (scheduleInvMap A d) (m + 1) _
      simp only [scheduleLiftZ, hstep, scheduleLiftStepBwd] at *
      rw [horb, ← ih]
      exact scheduleLiftInvAt_proj A d _ _

lemma scheduleLiftStepZ_fst_const (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (k : ℤ) (z₁ z₂ : ℝ × ℝ) :
    (scheduleLiftStepZ A d k (i₀, z₁)).1 = (scheduleLiftStepZ A d k (i₀, z₂)).1 := by
  cases k with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [scheduleLiftStepZ, Function.iterate_succ_apply', scheduleLiftStepFwd]
      exact congrArg (finStepFwd d) ih
  | negSucc m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [scheduleLiftStepZ, Function.iterate_succ_apply', scheduleLiftStepBwd] at ih ⊢
      exact congrArg (finStepBwd d) ih

lemma hasFDerivAt_scheduleLiftAt (A : ℝ) (d : SineSchedule) (j : Fin d.period) (z : ℝ × ℝ) :
    HasFDerivAt (scheduleLiftAt A d j)
      (matToCLM (scheduleDerivMat A d (j, radianLiftProj z))) z := by
  have hf1 : HasFDerivAt (fun w : ℝ × ℝ => 2 * w.1 + A * d.entry j.val * Real.sin w.1 - w.2)
      (((2 + A * d.entry j.val * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).const_mul 2
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => A * d.entry j.val * Real.sin w.1)
        ((A * d.entry j.val * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      have hs := (Real.hasDerivAt_sin z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))
      simpa [smul_smul, mul_assoc] using hs.const_mul (A * d.entry j.val)
    have h3 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
    have hlin : (((2 + A * d.entry j.val * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ) =
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (A * d.entry j.val * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
          ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [add_smul]
    rw [hlin]; exact (h1.add h2).sub h3
  have hf2 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have hclm : matToCLM (scheduleDerivMat A d (j, radianLiftProj z)) =
      (((2 + A * d.entry j.val * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    ContinuousLinearMap.ext fun ⟨u, v⟩ => by
      ext <;> (simp [matToCLM_apply, matApp, scheduleDerivMat, radianLiftProj, cosRad]; try ring)
  rw [hclm]
  exact hf1.prodMk hf2

lemma hasFDerivAt_scheduleLiftInvAt (A : ℝ) (d : SineSchedule) (j : Fin d.period) (w : ℝ × ℝ) :
    HasFDerivAt (scheduleLiftInvAt A d j)
      (matToCLM (scheduleInvDerivMat A d (j, radianLiftProj w))) w := by
  have hf1 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)
  have hf2 : HasFDerivAt (fun z : ℝ × ℝ => 2 * z.2 + A * d.entry (finStepBwd d j).val * Real.sin z.2 - z.1)
      (((2 + A * d.entry (finStepBwd d j).val * Real.cos w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) -
        ContinuousLinearMap.fst ℝ ℝ ℝ) w := by
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).const_mul 2
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => A * d.entry (finStepBwd d j).val * Real.sin z.2)
        ((A * d.entry (finStepBwd d j).val * Real.cos w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
      have hs := (Real.hasDerivAt_sin w.2).comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w))
      simpa [smul_smul, mul_assoc] using hs.const_mul (A * d.entry (finStepBwd d j).val)
    have h3 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)
    have hlin : (((2 + A * d.entry (finStepBwd d j).val * Real.cos w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) -
          ContinuousLinearMap.fst ℝ ℝ ℝ) =
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (A * d.entry (finStepBwd d j).val * Real.cos w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) -
          ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [add_smul]
    rw [hlin]; exact (h1.add h2).sub h3
  have hM : scheduleInvDerivMat A d (j, radianLiftProj w) =
      !![0, 1; -1, 2 + A * d.entry (finStepBwd d j).val * Real.cos w.2] := by
    have hdet := scheduleDerivMat_det A d (scheduleInvMap A d (j, radianLiftProj w))
    have hD : scheduleDerivMat A d (scheduleInvMap A d (j, radianLiftProj w)) =
        !![2 + A * d.entry (finStepBwd d j).val * Real.cos w.2, -1; 1, 0] := by
      rw [← scheduleLiftInvAt_proj]
      unfold scheduleDerivMat scheduleLiftInvAt radianLiftProj cosRad
      rfl
    unfold scheduleInvDerivMat
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, hD]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_two]
  have hclm : matToCLM (scheduleInvDerivMat A d (j, radianLiftProj w)) =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (((2 + A * d.entry (finStepBwd d j).val * Real.cos w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) -
          ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    rw [hM]
    exact ContinuousLinearMap.ext fun ⟨u, v⟩ => by ext <;> (simp [matToCLM_apply, matApp]; try ring)
  rw [hclm]
  exact hf1.prodMk hf2

lemma hasFDerivAt_scheduleLiftZ (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (k : ℤ) (z : ℝ × ℝ) :
    HasFDerivAt (scheduleLiftZ A d i₀ k)
      (matToCLM (cocycleZMat A d (i₀, radianLiftProj z) k)) z := by
  have hmat_comp : ∀ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ,
      (matToCLM M₁).comp (matToCLM M₂) = matToCLM (M₁ * M₂) := fun M₁ M₂ =>
    ContinuousLinearMap.ext fun v => by simp [matToCLM_apply, matApp_mul]
  cases k with
  | ofNat m =>
    induction m with
    | zero =>
      have hid : scheduleLiftZ A d i₀ (Int.ofNat 0) = id := funext fun _ => rfl
      rw [hid]
      convert hasFDerivAt_id z using 1
      exact ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [cocycleZMat, cocycleProdGen, matToCLM_apply, matApp]
    | succ m ih =>
      let j_m := (scheduleLiftStepZ A d (Int.ofNat m) (i₀, z)).1
      have hfun : scheduleLiftZ A d i₀ (Int.ofNat (m + 1)) =
          scheduleLiftAt A d j_m ∘ scheduleLiftZ A d i₀ (Int.ofNat m) := funext fun w => by
        have hstep : scheduleLiftStepZ A d (Int.ofNat (m + 1)) (i₀, w) =
            scheduleLiftStepFwd A d (scheduleLiftStepZ A d (Int.ofNat m) (i₀, w)) :=
          Function.iterate_succ_apply' (scheduleLiftStepFwd A d) m (i₀, w)
        simp only [scheduleLiftZ, hstep, scheduleLiftStepFwd, Function.comp_apply, j_m]
        rw [scheduleLiftStepZ_fst_const A d i₀ (Int.ofNat m) w z]
      rw [hfun]
      have hcomp := (hasFDerivAt_scheduleLiftAt A d j_m (scheduleLiftZ A d i₀ (Int.ofNat m) z)).comp z ih
      rw [hmat_comp] at hcomp
      have hproj := scheduleLiftStepZ_proj A d i₀ (Int.ofNat m) z
      change (j_m, radianLiftProj (scheduleLiftZ A d i₀ (Int.ofNat m) z)) =
        (scheduleMap A d)^[m] (i₀, radianLiftProj z) at hproj
      rw [hproj] at hcomp
      exact hcomp
  | negSucc m =>
    induction m with
    | zero =>
      have hfun : scheduleLiftZ A d i₀ (Int.negSucc 0) = scheduleLiftInvAt A d i₀ := funext fun _ => rfl
      rw [hfun]
      have h1 := hasFDerivAt_scheduleLiftInvAt A d i₀ z
      have hmat : cocycleZMat A d (i₀, radianLiftProj z) (Int.negSucc 0) =
          scheduleInvDerivMat A d (i₀, radianLiftProj z) := by
        simp [cocycleZMat, cocycleProdGen]
      rw [hmat]; exact h1
    | succ m ih =>
      let j_m := (scheduleLiftStepZ A d (Int.negSucc m) (i₀, z)).1
      have hfun : scheduleLiftZ A d i₀ (Int.negSucc (m + 1)) =
          scheduleLiftInvAt A d j_m ∘ scheduleLiftZ A d i₀ (Int.negSucc m) := funext fun w => by
        have hstep : scheduleLiftStepZ A d (Int.negSucc (m + 1)) (i₀, w) =
            scheduleLiftStepBwd A d (scheduleLiftStepZ A d (Int.negSucc m) (i₀, w)) :=
          Function.iterate_succ_apply' (scheduleLiftStepBwd A d) (m + 1) (i₀, w)
        simp only [scheduleLiftZ, hstep, scheduleLiftStepBwd, Function.comp_apply, j_m]
        rw [scheduleLiftStepZ_fst_const A d i₀ (Int.negSucc m) w z]
      rw [hfun]
      have hcomp := (hasFDerivAt_scheduleLiftInvAt A d j_m (scheduleLiftZ A d i₀ (Int.negSucc m) z)).comp z ih
      rw [hmat_comp] at hcomp
      have hproj := scheduleLiftStepZ_proj A d i₀ (Int.negSucc m) z
      change (j_m, radianLiftProj (scheduleLiftZ A d i₀ (Int.negSucc m) z)) =
        (scheduleInvMap A d)^[m + 1] (i₀, radianLiftProj z) at hproj
      rw [hproj] at hcomp
      exact hcomp

end SmallParameterStandardMap.Rigidity.R11
