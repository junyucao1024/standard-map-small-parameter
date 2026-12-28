module

public import SmallParameterStandardMap.Rigidity.R11.Step3a2_AnalyticBaseDiff

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3a3a1): Fubini Density Points, 1D Non-Isolated Points, and `stableArcStep` Transfer

1. `isDensityPoint_iff_nat_seq`, `measurableSet_isDensityPoint_section`, and
   `ae_isDensityPoint_section_symm`: sequential characterization of 2D Lebesgue density points
   giving joint measurability and Fubini swap.
2. `ae_not_isolated_of_subset` and `deriv_eq_of_eqOn_nonisolated`: countability of isolated points
   in `ℝ` and 1D derivative agreement at non-isolated points.
3. `ae_stableArcStep_mem_of_ae`: any measurable full-`C.σ_fin`-measure set `Good` holds along
   `stableArcStep γ L₁ u x` for `C.σ_fin`-a.e. `x` and `volume`-a.e. `u : ℝ`.
4. Measurability and joint continuity helpers for `pieceInv`, `z₂_piece`, `b₁_piece`, `liftγ₁`,
   `liftγ₂`, `scheduleLiftZ`, `cocycleZMat_det`, `matApp_inj_of_det_one`, and `ae_projParamR_of_ae`.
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

/-! ### 1. Sequential characterization and Fubini for 2D Lebesgue density points -/

lemma isDensityPoint_iff_nat_seq (A : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    IsDensityPoint A z ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ j ≥ N,
        (1 : ℝ≥0∞) - ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
          (volume : Measure (ℝ × ℝ)) (A ∩ closedBall z (((j : ℝ) + 1)⁻¹)) /
            volume (closedBall z (((j : ℝ) + 1)⁻¹)) := by
  constructor
  · intro hd k
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / ((k : ℝ) + 1)) < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
    have hseq : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun j => mem_Ioi.mpr (by positivity)⟩
    have hev := (hd.comp hseq).eventually (Ioi_mem_nhds hlt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun j hj => (hN j hj).le⟩
  · intro hseq
    unfold IsDensityPoint
    rw [ENNReal.tendsto_nhds ENNReal.one_ne_top]
    intro ε hε
    have hle1 : ∀ r : ℝ, 0 < r →
        (volume : Measure (ℝ × ℝ)) (A ∩ closedBall z r) / volume (closedBall z r) ≤ 1 := fun r hr => by
      have hne0 : (volume : Measure (ℝ × ℝ)) (closedBall z r) ≠ 0 := by
        rw [volume_closedBall_prod z hr.le]
        exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by positivity))).ne'
      have hneT : (volume : Measure (ℝ × ℝ)) (closedBall z r) ≠ ⊤ := by
        rw [volume_closedBall_prod z hr.le]; exact ENNReal.ofReal_ne_top
      rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hneT), one_mul]
      exact measure_mono inter_subset_right
    obtain ⟨η, hη_pos, hη_le16, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 6 ∧ ENNReal.ofReal (3 * η) ≤ ε := by
      by_cases htop : ε = ⊤
      · exact ⟨1 / 6, by norm_num, le_rfl, by rw [htop]; exact le_top⟩
      · have htoReal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
        refine ⟨min (1 / 6) (ε.toReal / 6), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
        calc ENNReal.ofReal (3 * min (1 / 6) (ε.toReal / 6))
            ≤ ENNReal.ofReal (3 * (ε.toReal / 6)) := ENNReal.ofReal_le_ofReal (by gcongr; exact min_le_right _ _)
          _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by linarith)
          _ = ε := ENNReal.ofReal_toReal htop
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη_pos
    obtain ⟨N₁, hN₁⟩ := hseq k
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / η)
    let N := max N₁ N₂ + 2
    have hδ_pos : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := by positivity
    have hev : Ioo (0 : ℝ) ((N : ℝ) + 1)⁻¹ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    filter_upwards [hev] with r ⟨hr0, hrlt⟩
    refine ⟨?_, (hle1 r hr0).trans le_self_add⟩
    let j : ℕ := Nat.floor r⁻¹
    have hr_inv_gt : (N : ℝ) + 1 < r⁻¹ := by
      rw [← inv_lt_inv₀ (by positivity) hr0] at hrlt; simpa using hrlt
    have hj_geN : N + 1 ≤ j := by
      have : ((N + 1 : ℕ) : ℝ) ≤ r⁻¹ := by push_cast; linarith
      exact Nat.le_floor this
    have hj_ge1 : N₁ ≤ j := by omega
    have hj_ge2 : N₂ ≤ j := by omega
    have hr_ge : ((j : ℝ) + 1)⁻¹ ≤ r := by
      have h1 : r⁻¹ < (j : ℝ) + 1 := Nat.lt_floor_add_one r⁻¹
      rw [inv_le_comm₀ (by positivity) hr0]; exact h1.le
    have hr_le : r ≤ (j : ℝ)⁻¹ := by
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have h1 : (j : ℝ) ≤ r⁻¹ := Nat.floor_le (inv_nonneg.mpr hr0.le)
      exact (le_inv_comm₀ hr0 hj_pos).mpr h1
    have hmono : (volume : Measure (ℝ × ℝ)) (A ∩ closedBall z (((j : ℝ) + 1)⁻¹)) ≤
        volume (A ∩ closedBall z r) :=
      measure_mono (inter_subset_inter_right A (closedBall_subset_closedBall hr_ge))
    have hvol_j : (volume : Measure (ℝ × ℝ)) (closedBall z (((j : ℝ) + 1)⁻¹)) =
        ENNReal.ofReal ((2 * ((j : ℝ) + 1)⁻¹) ^ 2) := volume_closedBall_prod z (by positivity)
    have hvol_r : (volume : Measure (ℝ × ℝ)) (closedBall z r) = ENNReal.ofReal ((2 * r) ^ 2) :=
      volume_closedBall_prod z hr0.le
    have hvol_ratio : ENNReal.ofReal (((j : ℝ) / ((j : ℝ) + 1)) ^ 2) ≤
        volume (closedBall z (((j : ℝ) + 1)⁻¹)) / volume (closedBall z r) := by
      rw [hvol_j, hvol_r, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have h1 : (2 * ((j : ℝ) + 1)⁻¹) ^ 2 / (2 * (j : ℝ)⁻¹) ^ 2 ≤
          (2 * ((j : ℝ) + 1)⁻¹) ^ 2 / (2 * r) ^ 2 := by
        gcongr
      have h2 : (2 * ((j : ℝ) + 1)⁻¹) ^ 2 / (2 * (j : ℝ)⁻¹) ^ 2 = ((j : ℝ) / ((j : ℝ) + 1)) ^ 2 := by
        field_simp [hj_pos.ne', (show (j : ℝ) + 1 ≠ 0 by positivity)]
      linarith
    have hsq_ge : 1 - η ≤ ((j : ℝ) / ((j : ℝ) + 1)) ^ 2 := by
      have hj_gt : 2 / η < (j : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hj_ge2)
      have h1 : 2 < (j : ℝ) * η := (div_lt_iff₀ hη_pos).mp hj_gt
      have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hdiff : 1 - ((j : ℝ) / ((j : ℝ) + 1)) ^ 2 = (2 * (j : ℝ) + 1) / ((j : ℝ) + 1) ^ 2 := by
        field_simp [hjp.ne']; ring
      have hle_eta : (2 * (j : ℝ) + 1) / ((j : ℝ) + 1) ^ 2 ≤ η := by
        rw [div_le_iff₀ (sq_pos_of_pos hjp)]
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
        nlinarith
      linarith
    have hprod_ge : ENNReal.ofReal (1 - 3 * η) ≤
        ENNReal.ofReal (((j : ℝ) / ((j : ℝ) + 1)) ^ 2) * (1 - ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
      have hk_le : 1 / ((k : ℝ) + 1) ≤ η := hk.le
      have hsub1 : ENNReal.ofReal (1 - η) ≤ 1 - ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hsub2 : ENNReal.ofReal (1 - η) ≤ ENNReal.ofReal (((j : ℝ) / ((j : ℝ) + 1)) ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq_ge
      calc ENNReal.ofReal (1 - 3 * η)
          ≤ ENNReal.ofReal ((1 - η) * (1 - η)) := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg η])
        _ = ENNReal.ofReal (1 - η) * ENNReal.ofReal (1 - η) := ENNReal.ofReal_mul (by linarith)
        _ ≤ ENNReal.ofReal (((j : ℝ) / ((j : ℝ) + 1)) ^ 2) * (1 - ENNReal.ofReal (1 / ((k : ℝ) + 1))) :=
            mul_le_mul' hsub2 hsub1
    have hmul_div :
        (volume (closedBall z (((j : ℝ) + 1)⁻¹)) / volume (closedBall z r)) *
          (volume (A ∩ closedBall z (((j : ℝ) + 1)⁻¹)) / volume (closedBall z (((j : ℝ) + 1)⁻¹))) ≤
        volume (A ∩ closedBall z r) / volume (closedBall z r) := by
      have hne0 : (volume : Measure (ℝ × ℝ)) (closedBall z (((j : ℝ) + 1)⁻¹)) ≠ 0 := by
        rw [hvol_j]; exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by positivity))).ne'
      have hneT : (volume : Measure (ℝ × ℝ)) (closedBall z (((j : ℝ) + 1)⁻¹)) ≠ ⊤ := by
        rw [hvol_j]; exact ENNReal.ofReal_ne_top
      calc (volume (closedBall z (((j : ℝ) + 1)⁻¹)) / volume (closedBall z r)) *
            (volume (A ∩ closedBall z (((j : ℝ) + 1)⁻¹)) / volume (closedBall z (((j : ℝ) + 1)⁻¹)))
          = volume (A ∩ closedBall z (((j : ℝ) + 1)⁻¹)) *
            (volume (closedBall z (((j : ℝ) + 1)⁻¹)) * (volume (closedBall z (((j : ℝ) + 1)⁻¹)))⁻¹) /
            volume (closedBall z r) := by simp only [div_eq_mul_inv]; ring
        _ = volume (A ∩ closedBall z (((j : ℝ) + 1)⁻¹)) / volume (closedBall z r) := by
            rw [ENNReal.mul_inv_cancel hne0 hneT, mul_one]
        _ ≤ volume (A ∩ closedBall z r) / volume (closedBall z r) := ENNReal.div_le_div_right hmono _
    have h1_sub : 1 - ε ≤ ENNReal.ofReal (1 - 3 * η) := by
      calc 1 - ε ≤ 1 - ENNReal.ofReal (3 * η) := tsub_le_tsub_left hη_le 1
        _ = ENNReal.ofReal (1 - 3 * η) := by rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (by positivity)]
    exact h1_sub.trans (hprod_ge.trans ((mul_le_mul' hvol_ratio (hN₁ j hj_ge1)).trans hmul_div))

/-- Joint measurability of 2D density-point sections `{ (t, z) | IsDensityPoint (S_t) z }`. -/
lemma measurableSet_isDensityPoint_section {S : Set (ℝ × (ℝ × ℝ))} (hSm : MeasurableSet S) :
    MeasurableSet { p : ℝ × (ℝ × ℝ) | IsDensityPoint (Prod.mk p.1 ⁻¹' S) p.2 } := by
  have hvol_meas : ∀ r : ℝ, Measurable (fun p : ℝ × (ℝ × ℝ) =>
      (volume : Measure (ℝ × ℝ)) ((Prod.mk p.1 ⁻¹' S) ∩ closedBall p.2 r)) := fun r => by
    let T : Set ((ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) :=
      { q | (q.1.1, q.2) ∈ S ∧ ‖q.2 - q.1.2‖ ≤ r }
    have hTm : MeasurableSet T :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd hSm).inter
        (measurableSet_le (continuous_norm.measurable.comp
          (measurable_snd.sub (measurable_snd.comp measurable_fst))) measurable_const)
    have heq : (fun p : ℝ × (ℝ × ℝ) => (volume : Measure (ℝ × ℝ)) ((Prod.mk p.1 ⁻¹' S) ∩ closedBall p.2 r)) =
        fun p => (volume : Measure (ℝ × ℝ)) (Prod.mk p ⁻¹' T) := funext fun p =>
      congrArg (volume : Measure (ℝ × ℝ)) (by ext w; simp [T, mem_closedBall, dist_eq_norm])
    rw [heq]
    exact measurable_measure_prodMk_left hTm
  have hset_eq : { p : ℝ × (ℝ × ℝ) | IsDensityPoint (Prod.mk p.1 ⁻¹' S) p.2 } =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j),
        { p : ℝ × (ℝ × ℝ) |
          (1 : ℝ≥0∞) - ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
            (volume : Measure (ℝ × ℝ)) ((Prod.mk p.1 ⁻¹' S) ∩ closedBall p.2 (((j : ℝ) + 1)⁻¹)) /
              ENNReal.ofReal ((2 * ((j : ℝ) + 1)⁻¹) ^ 2) } := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [isDensityPoint_iff_nat_seq]
    refine forall_congr' fun k => exists_congr fun N => forall_congr' fun j => forall_congr' fun _ => ?_
    rw [volume_closedBall_prod p.2 (by positivity)]
  rw [hset_eq]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const ((hvol_meas (((j : ℝ) + 1)⁻¹)).div_const _)

/-- Fubini for 2D density points: for any jointly measurable `S ⊆ ℝ × (ℝ × ℝ)`, for `volume`-a.e.
`z : ℝ × ℝ` and `volume`-a.e. `t : ℝ`, `(t, z) ∈ S → IsDensityPoint (Prod.mk t ⁻¹' S) z`. -/
lemma ae_isDensityPoint_section_symm {S : Set (ℝ × (ℝ × ℝ))} (hSm : MeasurableSet S) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ t ∂(volume : Measure ℝ),
      (t, z) ∈ S → IsDensityPoint (Prod.mk t ⁻¹' S) z := by
  let Bad : Set (ℝ × (ℝ × ℝ)) :=
    S ∩ { p : ℝ × (ℝ × ℝ) | ¬ IsDensityPoint (Prod.mk p.1 ⁻¹' S) p.2 }
  have hBad_m : MeasurableSet Bad := hSm.inter (measurableSet_isDensityPoint_section hSm).compl
  have hprod0 : ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) Bad = 0 := by
    rw [Measure.prod_apply hBad_m]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad_m)).mpr (Eventually.of_forall fun t => ?_)
    have hslice_m : MeasurableSet (Prod.mk t ⁻¹' S) := (measurable_const.prodMk measurable_id) hSm
    have h0 : (volume : Measure (ℝ × ℝ)) ({ z | ¬ IsDensityPoint (Prod.mk t ⁻¹' S) z } ∩ (Prod.mk t ⁻¹' S)) = 0 := by
      have hd := ae_iff.mp (ae_isDensityPoint (Prod.mk t ⁻¹' S))
      rwa [Measure.restrict_apply' hslice_m] at hd
    have hset : Prod.mk t ⁻¹' Bad = { z | ¬ IsDensityPoint (Prod.mk t ⁻¹' S) z } ∩ (Prod.mk t ⁻¹' S) := by
      ext z; simp [Bad, and_comm]
    dsimp only; rw [hset]; exact h0
  rw [Measure.prod_apply_symm hBad_m] at hprod0
  filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hBad_m)).mp hprod0] with z hz
  rw [ae_iff]
  have hset : { t : ℝ | ¬ ((t, z) ∈ S → IsDensityPoint (Prod.mk t ⁻¹' S) z) } = (fun t => (t, z)) ⁻¹' Bad := by
    ext t; simp [Bad]
  rw [hset]; exact hz

/-! ### 2. Countability of isolated points in `ℝ` and 1D derivative agreement -/

lemma ae_not_isolated_of_subset (T : Set ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ T → t ∈ closure (T \ {t}) := by
  let Iso : Set ℝ := { t ∈ T | t ∉ closure (T \ {t}) }
  have hIso_count : Iso.Countable := by
    have hex : ∀ t : Iso, ∃ q : ℚ × ℚ, (q.1 : ℝ) < t.1 ∧ t.1 < (q.2 : ℝ) ∧
        T ∩ Ioo (q.1 : ℝ) (q.2 : ℝ) = {t.1} := fun ⟨t, htT, htnot⟩ => by
      rw [Metric.mem_closure_iff] at htnot; push Not at htnot
      obtain ⟨δ, hδ, hno⟩ := htnot
      obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (show t - δ < t by linarith)
      obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn (show t < t + δ by linarith)
      refine ⟨(q₁, q₂), hq1b, hq2a, ?_⟩
      ext s; simp only [mem_inter_iff, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨hsT, hs1, hs2⟩
        by_contra hne
        have hd : dist t s < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        exact not_le_of_gt hd (hno s ⟨hsT, hne⟩)
      · rintro rfl; exact ⟨htT, hq1b, hq2a⟩
    choose q hq1 hq2 hq_eq using hex
    have hinj : Function.Injective q := fun t₁ t₂ heq => by
      have h1 := hq_eq t₁; rw [heq, hq_eq t₂] at h1
      exact Subtype.ext (singleton_injective h1.symm)
    have : Countable Iso := hinj.countable
    exact Set.countable_coe_iff.mp this
  have hnull : (volume : Measure ℝ) Iso = 0 := hIso_count.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht htT
  by_contra hnot; exact ht ⟨htT, hnot⟩

lemma deriv_eq_of_eqOn_nonisolated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {v₁ v₂ : F} {T : Set ℝ} {t : ℝ}
    (hf : HasDerivAt f v₁ t) (hg : HasDerivAt g v₂ t)
    (heq : EqOn f g T) (htT : t ∈ T) (hacc : t ∈ closure (T \ {t})) : v₁ = v₂ := by
  have hsub : HasDerivAt (fun s => f s - g s) (v₁ - v₂) t := hf.sub hg
  have hslope := hasDerivAt_iff_tendsto_slope.mp hsub
  have hseq : ∀ n : ℕ, ∃ s : ℝ, s ∈ T \ {t} ∧ dist s t < ((n : ℝ) + 1)⁻¹ := fun n => by
    obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.mp hacc (((n : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨b, hb, dist_comm t b ▸ hdb⟩
  choose s hs_mem hs_lt using hseq
  have hs_tend : Tendsto s atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (hs_mem n).2⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hs_lt n).trans_le ?_⟩
    have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    exact hle.trans (by rw [← one_div]; exact hN.le)
  have hcomp : Tendsto (fun n : ℕ => slope (fun u => f u - g u) t (s n)) atTop (𝓝 (v₁ - v₂)) :=
    hslope.comp hs_tend
  have hzero : (fun n : ℕ => slope (fun u => f u - g u) t (s n)) = fun _ => (0 : F) := funext fun n => by
    simp [slope, heq (hs_mem n).1, heq htT]
  rw [hzero] at hcomp
  exact sub_eq_zero.mp (tendsto_nhds_unique hcomp tendsto_const_nhds)

/-! ### 3. Full-measure `Good` set transfer along `stableArcStep` -/

lemma measurable_stableShiftRaw_comp_3a {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {ft : α → ℝ} {fc : α → CrossingCode} (hft : Measurable ft) (hfc : Measurable fc) :
    Measurable (fun x => stableShiftRaw γ (ft x) (fc x)) := by
  change Measurable (Function.uncurry (stableShiftRaw γ) ∘ fun x => (ft x, fc x))
  exact (measurable_stableShiftRaw γ).comp (hft.prodMk hfc)

lemma measurable_stableShiftFund_comp_3a {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {ft : α → ℝ} {fc : α → CrossingCode} (hft : Measurable ft) (hfc : Measurable fc) :
    Measurable (fun x => stableShiftFund γ (ft x) (fc x)) := by
  change Measurable (Function.uncurry (stableShiftFund γ) ∘ fun x => (ft x, fc x))
  exact (measurable_stableShiftFund γ).comp (hft.prodMk hfc)

/-- Any measurable full-`C.σ_fin`-measure set `Good` holds along `stableArcStep γ L₁ u x`
for `C.σ_fin`-a.e. `x` and `volume`-a.e. `u : ℝ`. -/
lemma ae_stableArcStep_mem_of_ae {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F)
    {Good : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hGood_m : MeasurableSet Good) (hGood_ae : ∀ᵐ y ∂C.σ_fin, y ∈ Good) :
    ∀ᵐ x ∂C.σ_fin, ∀ᵐ u ∂(volume : Measure ℝ),
      IsRegCode γ (stableShiftRaw γ u (normCrossingCode L₁ x.1)) ∧
      IsRegCode γ (stableShiftRaw γ u x.2) ∧
      stableArcStep γ L₁ u x ∈ Good := by
  have : IsProbabilityMeasure F.μ := F.isProb
  let GoodZ : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    { y | y.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
          labelCodeOf y.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
          IsRegCode γ y.2 ∧ y.2 ∈ fundDomCode γ ∧
          ∀ k : ℤ, compDateStepZ γ L₁ k y ∈ Good }
  have hGZ_m : MeasurableSet GoodZ := by
    have h1 : MeasurableSet { y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        y.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule } :=
      (measurable_fst.comp measurable_fst) (measurableSet_scheduleRegSet L₁.scale L₁.schedule)
    have h2 : MeasurableSet { y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        labelCodeOf y.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) } :=
      ((measurable_labelCodeOf.comp measurable_snd) (measurableSet_singleton _))
    have h3 : MeasurableSet { y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        IsRegCode γ y.2 } := measurable_snd (measurableSet_isRegCode γ)
    have h4 : MeasurableSet { y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        y.2 ∈ fundDomCode γ } := measurable_snd (measurableSet_fundDomCode γ)
    have h5 : MeasurableSet { y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        ∀ k : ℤ, compDateStepZ γ L₁ k y ∈ Good } := by
      have heq : { y | ∀ k : ℤ, compDateStepZ γ L₁ k y ∈ Good } =
          ⋂ k : ℤ, compDateStepZ γ L₁ k ⁻¹' Good := by ext y; simp
      rw [heq]; exact MeasurableSet.iInter fun k => (measurable_compDateStepZ γ L₁ k) hGood_m
    have heq : GoodZ =
        { y | y.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule } ∩
        { y | labelCodeOf y.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) } ∩
        { y | IsRegCode γ y.2 } ∩
        { y | y.2 ∈ fundDomCode γ } ∩
        { y | ∀ k : ℤ, compDateStepZ γ L₁ k y ∈ Good } := by
      ext y; simp only [GoodZ, mem_ofPred_eq, mem_inter_iff, and_assoc]
    rw [heq]; exact (((h1.inter h2).inter h3).inter h4).inter h5
  have hGZ_ae : ∀ᵐ y ∂C.σ_fin, y ∈ GoodZ := by
    have hZ : ∀ k : ℤ, ∀ᵐ y ∂C.σ_fin, compDateStepZ γ L₁ k y ∈ Good := fun k => by
      have h := hGood_ae; rw [← σ_fin_inv_compDateStepZ C k] at h
      exact ae_of_ae_map (measurable_compDateStepZ γ L₁ k).aemeasurable h
    filter_upwards [C.supp_ae, ae_all_iff.mpr hZ] with y hy hky
    exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, hky⟩
  have hGZ_Z : ∀ {y}, y ∈ GoodZ → ∀ j : ℤ, compDateStepZ γ L₁ j y ∈ GoodZ := fun {y} hy j => by
    have hreg_j : (compDateStepZ γ L₁ j y).1.1 ∈ scheduleRegSet L₁.scale L₁.schedule := by
      cases j with
      | ofNat m =>
        induction m with
        | zero => exact hy.1
        | succ m ih =>
          rw [show compDateStepZ γ L₁ (Int.ofNat (m + 1)) y = compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) y) from
            Function.iterate_succ_apply' (compDateStep γ L₁) m y]
          obtain ⟨E, Y, χ, hr⟩ := ih; exact ⟨_, _, χ, isScheduleRegular_scheduleMap hr⟩
      | negSucc m =>
        induction m with
        | zero => obtain ⟨E, Y, χ, hr⟩ := hy.1; exact ⟨_, _, χ, isScheduleRegular_scheduleInvMap hr⟩
        | succ m ih =>
          rw [show compDateStepZ γ L₁ (Int.negSucc (m + 1)) y = compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) y) from
            Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) y]
          obtain ⟨E, Y, χ, hr⟩ := ih; exact ⟨_, _, χ, isScheduleRegular_scheduleInvMap hr⟩
    have hsupp_j := compDateStepZ_supp L₁ L₂ j hy.2.1 hy.2.2.1 hy.2.2.2.1
    refine ⟨hreg_j, hsupp_j.1, hsupp_j.2.1, hsupp_j.2.2, fun k => ?_⟩
    rw [compDateStepZ_add L₁ L₂ k j hy.2.1 hy.2.2.1 hy.2.2.2.1]
    exact hy.2.2.2.2 (k + j)
  have hnorm_m : Measurable (normCrossingCode L₁) := measurable_normCrossingCode L₁
  let GoodTX : Set (ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)) :=
    { tx | IsRegCode γ (stableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) ∧
           IsRegCode γ (stableShiftRaw γ tx.1 tx.2.2) ∧
           stableArcStep γ L₁ tx.1 tx.2 ∈ GoodZ }
  have hGTX_m : MeasurableSet GoodTX := by
    have h1 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        IsRegCode γ (stableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) } :=
      measurable_stableShiftRaw_comp_3a γ measurable_fst (hnorm_m.comp (measurable_fst.comp measurable_snd))
        (measurableSet_isRegCode γ)
    have h2 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        IsRegCode γ (stableShiftRaw γ tx.1 tx.2.2) } :=
      measurable_stableShiftRaw_comp_3a γ measurable_fst (measurable_snd.comp measurable_snd)
        (measurableSet_isRegCode γ)
    have h3 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        stableArcStep γ L₁ tx.1 tx.2 ∈ GoodZ } := (measurable_stableArcStep γ L₁) hGZ_m
    have heq : GoodTX =
        { tx | IsRegCode γ (stableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) } ∩
        { tx | IsRegCode γ (stableShiftRaw γ tx.1 tx.2.2) } ∩
        { tx | stableArcStep γ L₁ tx.1 tx.2 ∈ GoodZ } := by
      ext tx; simp only [GoodTX, mem_ofPred_eq, mem_inter_iff, and_assoc]
    rw [heq]; exact (h1.inter h2).inter h3
  let P : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    { x | ∀ᵐ u ∂(volume : Measure ℝ), (u, x) ∈ GoodTX }
  have hP_m : MeasurableSet P := by
    have heq : P = (fun x => (volume : Measure ℝ) ((fun u => (u, x)) ⁻¹' GoodTXᶜ)) ⁻¹' {0} := by
      ext x; simp only [P, mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff]; rfl
    rw [heq]; exact (measurable_measure_prodMk_right hGTX_m.compl) (measurableSet_singleton 0)
  have hae_scale : ∀ {c : ℝ} (_hc : c ≠ 0) {Q : Set ℝ}, MeasurableSet Q →
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ Q) → ∀ᵐ t ∂(volume : Measure ℝ), c * t ∈ Q := fun {c} hc {Q} hQ hQ_ae => by
    have h0 : volume Qᶜ = 0 := ae_iff.mp hQ_ae
    have hm : Measurable (fun t : ℝ => c * t) := measurable_const.mul measurable_id
    have h1 := Measure.map_apply hm hQ.compl (μ := (volume : Measure ℝ))
    rw [show (fun x : ℝ => c * x) = (c * ·) from rfl, Real.map_volume_mul_left hc,
      Measure.smul_apply, smul_eq_mul, h0, mul_zero] at h1
    exact ae_iff.mpr h1.symm
  have hP_F : ∀ᵐ p ∂F.μ, compCode γ L₁ p ∈ P := by
    let GoodSP : Set (ℝ × (CrossingCode × CrossingCode)) :=
      { sp | compCode γ L₁ (stableShiftFund γ sp.1 sp.2.1, stableShiftFund γ sp.1 sp.2.2) ∈ GoodZ }
    have hS_joint : Measurable (fun sp : ℝ × (CrossingCode × CrossingCode) =>
        (stableShiftFund γ sp.1 sp.2.1, stableShiftFund γ sp.1 sp.2.2)) :=
      (measurable_stableShiftFund_comp_3a γ measurable_fst (measurable_fst.comp measurable_snd)).prodMk
        (measurable_stableShiftFund_comp_3a γ measurable_fst (measurable_snd.comp measurable_snd))
    have hGSP_m : MeasurableSet GoodSP := ((measurable_compCode γ L₁).comp hS_joint) hGZ_m
    have hprod0 : ((volume : Measure ℝ).prod F.μ) GoodSPᶜ = 0 := by
      rw [Measure.prod_apply hGSP_m.compl]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hGSP_m.compl)).mpr ?_
      filter_upwards [F.stable_inv] with s hinv_s
      have hGZ_F : ∀ᵐ p ∂F.μ, compCode γ L₁ p ∈ GoodZ :=
        ae_iff.mpr (compCode_ac_σ_fin C hGZ_m.compl (ae_iff.mp hGZ_ae))
      have hGZ_s : ∀ᵐ p ∂F.μ, compCode γ L₁ (stableShiftFund γ s p.1, stableShiftFund γ s p.2) ∈ GoodZ := by
        have h := hGZ_F; rw [← hinv_s] at h
        exact ae_of_ae_map ((measurable_stableShiftFund_comp_3a γ measurable_const measurable_fst).prodMk
          (measurable_stableShiftFund_comp_3a γ measurable_const measurable_snd)).aemeasurable h
      change F.μ (Prod.mk s ⁻¹' GoodSPᶜ) = 0
      exact ae_iff.mp hGZ_s
    rw [Measure.prod_apply_symm hGSP_m.compl] at hprod0
    have hF_ae_s : ∀ᵐ p ∂F.μ, ∀ᵐ s ∂(volume : Measure ℝ), (s, p) ∈ GoodSP := by
      filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hGSP_m.compl)).mp hprod0] with p hp
      exact ae_iff.mpr hp
    filter_upwards [ae_iff.mpr F.supp, F.curve_reg, hF_ae_s] with p hp hcreg hsp
    let u := (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1
    let Q_p : Set ℝ :=
      { s | IsRegCode γ (stableShiftRaw γ s p.1) } ∩
      { s | IsRegCode γ (stableShiftRaw γ s p.2) } ∩
      ((fun s => (s, p)) ⁻¹' GoodSP)
    have hQp_m : MeasurableSet Q_p :=
      ((measurable_stableShiftRaw_comp_3a γ measurable_id measurable_const (measurableSet_isRegCode γ)).inter
        (measurable_stableShiftRaw_comp_3a γ measurable_id measurable_const (measurableSet_isRegCode γ))).inter
        ((measurable_id.prodMk measurable_const) hGSP_m)
    have hQp_ae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Q_p := by
      filter_upwards [hcreg, hsp] with s hs1 hs2; exact ⟨⟨hs1.1, hs1.2⟩, hs2⟩
    filter_upwards [hae_scale (Real.exp_ne_zero (-u)) hQp_m hQp_ae] with t ht
    obtain ⟨ht1_norm, ht2_x, hlbl_arc, hreg_arc, hfd_arc, ⟨k, hk⟩⟩ :=
      compCode_stableShiftFund_eq_compDateStepZ_stableArcStep L₁ L₂ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
        ht.1.1 ht.1.2
    have hinv_k : stableArcStep γ L₁ t (compCode γ L₁ p) =
        compDateStepZ γ L₁ (-k) (compCode γ L₁ (stableShiftFund γ (Real.exp (-u) * t) p.1,
          stableShiftFund γ (Real.exp (-u) * t) p.2)) := by
      rw [hk, compDateStepZ_neg_cancel L₁ L₂ k hlbl_arc hreg_arc hfd_arc]
    refine ⟨ht1_norm, ht2_x, ?_⟩
    rw [hinv_k]
    exact hGZ_Z ht.2 (-k)
  have hP_step : ∀ᵐ x ∂C.σ_fin, x ∈ P → compDateStep γ L₁ x ∈ P := by
    filter_upwards [C.supp_ae] with x hxs hxP
    let r := logC1 L₁.scale L₁.schedule x.1
    have hQx_m : MeasurableSet { u : ℝ | (u, x) ∈ GoodTX } := (measurable_id.prodMk measurable_const) hGTX_m
    filter_upwards [hae_scale (Real.exp_ne_zero r) hQx_m hxP] with s hs
    have ht_eq : Real.exp (-r) * (Real.exp r * s) = s := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hcomm := stableArcStep_compDateStep L₁ L₂ hxs.1 hxs.2.1 hxs.2.2.1 hs.1 hs.2.1
    dsimp only at hcomm
    rw [show logC1 L₁.scale L₁.schedule x.1 = r from rfl, ht_eq] at hcomm
    refine ⟨hcomm.1, hcomm.2.1, ?_⟩
    rw [hcomm.2.2]
    exact hGZ_Z hs.2.2 (Int.ofNat 1)
  filter_upwards [ae_of_compCode_ae_of_compDateStep_inv C hP_m hP_F hP_step] with x hx
  filter_upwards [hx] with u hu
  exact ⟨hu.1, hu.2.1, hu.2.2.2.2.2.2 0⟩

/-! ### 4. Measurability, joint continuity, cocycle determinant, and `projParamR` null pullback -/

lemma measurable_scheduleLiftZ (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (m : ℤ) :
    Measurable (scheduleLiftZ A d i₀ m) :=
  (continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_scheduleLiftZ A d i₀ m z).continuousAt).measurable

lemma cocycleZMat_det (A : ℝ) (d : SineSchedule) (p : Fin d.period × RadianTorus) (m : ℤ) :
    (cocycleZMat A d p m).det = 1 := by
  cases m with
  | ofNat k =>
    induction k with
    | zero => simp [cocycleZMat, cocycleProdGen]
    | succ k ih =>
      simp only [cocycleZMat, cocycleProdGen, Matrix.det_mul, scheduleDerivMat_det, one_mul]
      exact ih
  | negSucc k =>
    induction k with
    | zero =>
      simp only [cocycleZMat, cocycleProdGen, mul_one]
      unfold scheduleInvDerivMat; rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]
    | succ k ih =>
      simp only [cocycleZMat, cocycleProdGen, Matrix.det_mul] at ih ⊢
      have hd : (scheduleInvDerivMat A d ((scheduleInvMap A d)^[k + 1] p)).det = 1 := by
        unfold scheduleInvDerivMat; rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]
      rw [hd, one_mul]; exact ih

lemma matApp_inj_of_det_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {u v : ℝ × ℝ} (h : matApp M u = matApp M v) : u = v := by
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (by rw [hdet]; exact isUnit_one)
  have h1 := congrArg (matApp M⁻¹) h
  rw [← matApp_mul, ← matApp_mul, hinv] at h1
  simpa [matApp] using h1

/-- Pullback of a `volume`-null set on `ℝ` along `t ↦ projParamR b t` on `Ioo (-r_1) r_1` is `volume`-null. -/
lemma ae_projParamR_of_ae {b r₁ : ℝ} (_hr₁ : 0 < r₁) (hb : |b| * r₁ ≤ 1 / 2)
    {Q : Set ℝ} (_hQm : MeasurableSet Q) (hQ : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Q) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-r₁) r₁)), projParamR b t ∈ Q := by
  have hden : ∀ t ∈ Ioo (-r₁) r₁, 1 / 2 ≤ 1 - b * t := fun t ht => by
    have habs : |b * t| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (abs_nonneg _)).trans hb
    linarith [(abs_le.mp habs).2]
  have hlow : ∀ t ∈ Ioo (-r₁) r₁, ∀ t' ∈ Ioo (-r₁) r₁,
      (4 / 9 : ℝ) * |t' - t| ≤ |projParamR b t' - projParamR b t| := fun t ht t' ht' => by
    have hd1 : 1 / 2 ≤ 1 - b * t := hden t ht
    have hd2 : 1 / 2 ≤ 1 - b * t' := hden t' ht'
    have hu1 : 1 - b * t ≤ 3 / 2 := by
      have habs : |b * t| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (abs_nonneg _)).trans hb
      linarith [(abs_le.mp habs).1]
    have hu2 : 1 - b * t' ≤ 3 / 2 := by
      have habs : |b * t'| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_lt.mpr ht').le (abs_nonneg _)).trans hb
      linarith [(abs_le.mp habs).1]
    have hdiff : projParamR b t' - projParamR b t = (t' - t) / ((1 - b * t') * (1 - b * t)) := by
      unfold projParamR
      rw [div_sub_div _ _ (show 1 - b * t' ≠ 0 by linarith) (show 1 - b * t ≠ 0 by linarith)]
      congr 1; ring
    have hpos_den : 0 < (1 - b * t') * (1 - b * t) := mul_pos (by linarith) (by linarith)
    rw [hdiff, abs_div, abs_of_pos hpos_den, le_div_iff₀ hpos_den]
    have hprod : (1 - b * t') * (1 - b * t) ≤ 9 / 4 := by nlinarith
    nlinarith [abs_nonneg (t' - t)]
  let S : Set ℝ := { t ∈ Ioo (-r₁) r₁ | projParamR b t ∉ Q }
  let f2 : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (projParamR b p.1, p.2)
  have hf2_low : ∀ p ∈ Ioo (-r₁) r₁ ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ Ioo (-r₁) r₁ ×ˢ Icc (0 : ℝ) 1,
      (4 / 9 : ℝ) * ‖q - p‖ ≤ ‖f2 q - f2 p‖ := fun p hp q hq => by
    rw [Prod.norm_def, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [f2]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 9)]
    exact max_le_max (hlow p.1 hp.1 q.1 hq.1) (by linarith [abs_nonneg (q.2 - p.2)])
  have hQc : (volume : Measure ℝ) Qᶜ = 0 := ae_iff.mp hQ
  have hN2 : (volume : Measure (ℝ × ℝ)) (Qᶜ ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hQc, zero_mul]
  have hpre0 := volume_preimage_eq_zero_of_bilipschitzOn (by norm_num : (0 : ℝ) < 4 / 9) hf2_low hN2
  have hprod_S : (volume : Measure (ℝ × ℝ)) (S ×ˢ Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null (s := S ×ˢ Icc (0 : ℝ) 1)
      (t := { p ∈ Ioo (-r₁) r₁ ×ˢ Icc (0 : ℝ) 1 | f2 p ∈ Qᶜ ×ˢ (univ : Set ℝ) })
      (fun p ⟨⟨hp1, hpQ⟩, hp2⟩ => ⟨⟨hp1, hp2⟩, ⟨hpQ, mem_univ _⟩⟩) hpre0
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at hprod_S
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  exact measure_mono_null (s := { t | projParamR b t ∉ Q } ∩ Ioo (-r₁) r₁) (t := S)
    (fun t ⟨htQ, htI⟩ => ⟨htI, htQ⟩) hprod_S

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Inverse of `(D.P n).z₁` on `D.E_base n` (with measurable fallback outside `D.E_base n`). -/
def pieceInv (n : ℕ) (z : ℝ × ℝ) :
    ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode :=
  if h : z ∈ D.E_base n then Classical.choose h else
    ((((D.P n).i₁, radianLiftProj ((0 : ℝ), (0 : ℝ))), (D.P n).o₁),
      (false, 1, 1, 0, radianLiftProj ((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)))

lemma pieceInv_eq (n : ℕ) {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n).K) : D.pieceInv n ((D.P n).z₁ x) = x := by
  have hmem : (D.P n).z₁ x ∈ D.E_base n := ⟨x, hx, rfl⟩
  simp only [pieceInv, hmem, ↓reduceDIte]
  have hch := Classical.choose_spec hmem
  exact D.z₁_injOn_P_K n hch.1 hx hch.2

private lemma borelSpace_compSpace_3a (d : SineSchedule) :
    BorelSpace (((Fin d.period × RadianTorus) × Bool) × CrossingCode) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : SecondCountableTopology RadianCircle := inferInstance
  have : BorelSpace RadianCircle := inferInstance
  have : BorelSpace RadianTorus := inferInstance
  have : BorelSpace (Fin d.period × RadianTorus) := inferInstance
  have : BorelSpace ((Fin d.period × RadianTorus) × Bool) := inferInstance
  have : BorelSpace ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace CrossingCode := inferInstance
  exact inferInstance

lemma measurable_pieceInv (n : ℕ) : Measurable (D.pieceInv n) := by
  have : PolishSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    polishSpace_compSpace L₁.schedule
  have : BorelSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    borelSpace_compSpace_3a L₁.schedule
  have hEm : MeasurableSet (D.E_base n) := D.measurableSet_E_base n
  refine measurable_of_isClosed fun B hB => ?_
  have hpre_sub : MeasurableSet (D.E_base n ∩ D.pieceInv n ⁻¹' B) := by
    have himg : D.E_base n ∩ D.pieceInv n ⁻¹' B = (D.P n).z₁ '' ((D.P n).K ∩ B) := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨⟨x, hxK, rfl⟩, hxB⟩
        rw [D.pieceInv_eq n hxK] at hxB; exact ⟨x, ⟨hxK, hxB⟩, rfl⟩
      · rintro ⟨x, ⟨hxK, hxB⟩, rfl⟩
        exact ⟨⟨x, hxK, rfl⟩, by rwa [D.pieceInv_eq n hxK]⟩
    rw [himg]
    exact (((D.P n).K_compact.inter_right hB).image_of_continuousOn
      ((D.P n).z₁_cont.mono inter_subset_left)).isClosed.measurableSet
  let d0 : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode :=
    ((((D.P n).i₁, radianLiftProj ((0 : ℝ), (0 : ℝ))), (D.P n).o₁),
      (false, 1, 1, 0, radianLiftProj ((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)))
  have hsplit : D.pieceInv n ⁻¹' B = (D.E_base n ∩ D.pieceInv n ⁻¹' B) ∪
      ((D.E_base n)ᶜ ∩ if d0 ∈ B then univ else ∅) := by
    ext z; by_cases hz : z ∈ D.E_base n
    · simp [hz]
    · simp only [mem_preimage, pieceInv, hz, ↓reduceDIte, mem_union, mem_inter_iff,
        mem_compl_iff, false_and, false_or]
      change d0 ∈ B ↔ _
      by_cases hd0 : d0 ∈ B <;> simp [hd0]
  rw [hsplit]
  refine hpre_sub.union (hEm.compl.inter ?_)
  split_ifs <;> simp

lemma measurable_z₂_piece (n : ℕ) :
    Measurable (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
      if x ∈ (D.P n).K then (D.P n).z₂ x else (0, 0)) := by
  have : PolishSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    polishSpace_compSpace L₁.schedule
  have : BorelSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    borelSpace_compSpace_3a L₁.schedule
  have hKm : MeasurableSet (D.P n).K := D.measurableSet_P_K n
  refine measurable_of_isClosed fun B hB => ?_
  have hpre_sub : MeasurableSet ((D.P n).K ∩ (D.P n).z₂ ⁻¹' B) := by
    have hcl_sub : IsClosed { y : (D.P n).K | (D.P n).z₂ y.1 ∈ B } :=
      hB.preimage (continuousOn_iff_continuous_domRestrict.mp (D.P n).z₂_cont)
    have : CompactSpace (D.P n).K := isCompact_iff_compactSpace.mp (D.P n).K_compact
    have hcomp_img : IsCompact (((↑) : (D.P n).K →
        (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)) ''
          { y : (D.P n).K | (D.P n).z₂ y.1 ∈ B }) :=
      hcl_sub.isCompact.image continuous_subtypeVal
    have himg : ((↑) : (D.P n).K →
        (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)) ''
          { y : (D.P n).K | (D.P n).z₂ y.1 ∈ B } =
        (D.P n).K ∩ (D.P n).z₂ ⁻¹' B := by
      ext y; simp only [mem_image, mem_preimage, mem_inter_iff, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, hyK, hyB, heq⟩ => by subst heq; exact ⟨hyK, hyB⟩,
        fun ⟨hyK, hyB⟩ => ⟨y, hyK, hyB, rfl⟩⟩
    rw [← himg]; exact hcomp_img.isClosed.measurableSet
  have hsplit : (fun x => if x ∈ (D.P n).K then (D.P n).z₂ x else (0, 0)) ⁻¹' B =
      ((D.P n).K ∩ (D.P n).z₂ ⁻¹' B) ∪ ((D.P n).Kᶜ ∩ if (0, 0) ∈ B then univ else ∅) := by
    ext x; by_cases hx : x ∈ (D.P n).K
    · simp [hx]
    · simp only [mem_preimage, hx, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff, false_and, false_or]
      by_cases h0 : ((0 : ℝ), (0 : ℝ)) ∈ B <;> simp [h0]
  rw [hsplit]
  refine hpre_sub.union (hKm.compl.inter ?_)
  split_ifs <;> simp

lemma measurable_b₁_piece (n : ℕ) :
    Measurable (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
      if x ∈ (D.P n).K then (D.P n).b₁ x else 0) := by
  have : PolishSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    polishSpace_compSpace L₁.schedule
  have : BorelSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    borelSpace_compSpace_3a L₁.schedule
  have hKm : MeasurableSet (D.P n).K := D.measurableSet_P_K n
  refine measurable_of_isClosed fun B hB => ?_
  have hpre_sub : MeasurableSet ((D.P n).K ∩ (D.P n).b₁ ⁻¹' B) := by
    have hcl_sub : IsClosed { y : (D.P n).K | (D.P n).b₁ y.1 ∈ B } :=
      hB.preimage (continuousOn_iff_continuous_domRestrict.mp (D.P n).b₁_cont)
    have : CompactSpace (D.P n).K := isCompact_iff_compactSpace.mp (D.P n).K_compact
    have hcomp_img : IsCompact (((↑) : (D.P n).K →
        (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)) ''
          { y : (D.P n).K | (D.P n).b₁ y.1 ∈ B }) :=
      hcl_sub.isCompact.image continuous_subtypeVal
    have himg : ((↑) : (D.P n).K →
        (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)) ''
          { y : (D.P n).K | (D.P n).b₁ y.1 ∈ B } =
        (D.P n).K ∩ (D.P n).b₁ ⁻¹' B := by
      ext y; simp only [mem_image, mem_preimage, mem_inter_iff, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, hyK, hyB, heq⟩ => by subst heq; exact ⟨hyK, hyB⟩,
        fun ⟨hyK, hyB⟩ => ⟨y, hyK, hyB, rfl⟩⟩
    rw [← himg]; exact hcomp_img.isClosed.measurableSet
  have hsplit : (fun x => if x ∈ (D.P n).K then (D.P n).b₁ x else 0) ⁻¹' B =
      ((D.P n).K ∩ (D.P n).b₁ ⁻¹' B) ∪ ((D.P n).Kᶜ ∩ if (0 : ℝ) ∈ B then univ else ∅) := by
    ext x; by_cases hx : x ∈ (D.P n).K
    · simp [hx]
    · simp only [mem_preimage, hx, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff, false_and, false_or]
      by_cases h0 : (0 : ℝ) ∈ B <;> simp [h0]
  rw [hsplit]
  refine hpre_sub.union (hKm.compl.inter ?_)
  split_ifs <;> simp

lemma continuousOn_liftγ₁_joint (n : ℕ) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => D.liftγ₁ n p.2 p.1) (Ioo (-(D.P n).r_0) (D.P n).r_0 ×ˢ D.E_base n) := by
  intro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hholo := D.liftγ₁_C_holo n hz₀
  have ht₀_ball : (t₀ : ℂ) ∈ ball (0 : ℂ) (D.P n).r_0 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ht₀
  have hcont_t : ContinuousAt (fun t : ℝ => D.liftγ₁ n z₀ t) t₀ := by
    have hc := (hholo.continuousOn.continuousAt (isOpen_ball.mem_nhds ht₀_ball)).comp
      Complex.continuous_ofReal.continuousAt
    exact ((Complex.reCLM.continuous.comp continuous_fst).prodMk
      (Complex.reCLM.continuous.comp continuous_snd)).continuousAt.comp hc
  obtain ⟨δ₁, hδ₁, hball_t⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (half_pos hε)
  let L_pos := 2 * (D.P n).L_γ₁ + 1
  have hLp : 0 < L_pos := by dsimp [L_pos]; linarith [(D.P n).hLγ₁]
  refine ⟨min δ₁ (ε / (2 * L_pos)), lt_min hδ₁ (by positivity), fun ⟨t, z⟩ ⟨ht, hz⟩ hdist => ?_⟩
  rw [dist_eq_norm, Prod.norm_def, max_lt_iff] at hdist
  have ht_dist : dist t t₀ < δ₁ := by
    rw [dist_eq_norm]; exact lt_of_lt_of_le hdist.1 (min_le_left _ _)
  have hz_dist : ‖z - z₀‖ < ε / (2 * L_pos) := lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (D.P n).r_0 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ht
  have h1 : dist (D.liftγ₁ n z t) (D.liftγ₁ n z₀ t) < ε / 2 := by
    rw [dist_eq_norm]
    have hre : ‖D.liftγ₁ n z t - D.liftγ₁ n z₀ t‖ ≤ ‖D.liftγ₁_C n z (t : ℂ) - D.liftγ₁_C n z₀ (t : ℂ)‖ := by
      unfold liftγ₁ re2
      rw [Prod.norm_def, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
        Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only
      refine max_le ?_ ?_
      · rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (le_max_left _ _)
      · rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (le_max_right _ _)
    have hlip := D.liftγ₁_C_lip n z₀ hz₀ z hz (t : ℂ) ht_ball
    calc ‖D.liftγ₁ n z t - D.liftγ₁ n z₀ t‖ ≤ (2 * (D.P n).L_γ₁) * ‖z - z₀‖ := hre.trans hlip
      _ ≤ L_pos * ‖z - z₀‖ := mul_le_mul_of_nonneg_right (by dsimp [L_pos]; linarith) (norm_nonneg _)
      _ < L_pos * (ε / (2 * L_pos)) := mul_lt_mul_of_pos_left hz_dist hLp
      _ = ε / 2 := by field_simp [hLp.ne']
  calc dist (D.liftγ₁ n z t) (D.liftγ₁ n z₀ t₀)
      ≤ dist (D.liftγ₁ n z t) (D.liftγ₁ n z₀ t) + dist (D.liftγ₁ n z₀ t) (D.liftγ₁ n z₀ t₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (hball_t ht_dist)
    _ = ε := add_halves ε

lemma continuousOn_liftγ₂_joint (n : ℕ) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => D.liftγ₂ n p.2 p.1) (Ioo (-(D.P n).r_0) (D.P n).r_0 ×ˢ D.E_base n) := by
  intro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hholo := D.liftγ₂_C_holo n hz₀
  have ht₀_ball : (t₀ : ℂ) ∈ ball (0 : ℂ) (D.P n).r_0 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ht₀
  have hcont_t : ContinuousAt (fun t : ℝ => D.liftγ₂ n z₀ t) t₀ := by
    have hc := (hholo.continuousOn.continuousAt (isOpen_ball.mem_nhds ht₀_ball)).comp
      Complex.continuous_ofReal.continuousAt
    exact ((Complex.reCLM.continuous.comp continuous_fst).prodMk
      (Complex.reCLM.continuous.comp continuous_snd)).continuousAt.comp hc
  obtain ⟨δ₁, hδ₁, hball_t⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (half_pos hε)
  let L_pos := 2 * (D.P n).L_γ₂ * D.C_lip n + 1
  have hLp : 0 < L_pos := by
    dsimp [L_pos]; have := mul_nonneg (D.P n).hLγ₂ (D.hClip_nn n); linarith
  refine ⟨min δ₁ (ε / (2 * L_pos)), lt_min hδ₁ (by positivity), fun ⟨t, z⟩ ⟨ht, hz⟩ hdist => ?_⟩
  rw [dist_eq_norm, Prod.norm_def, max_lt_iff] at hdist
  have ht_dist : dist t t₀ < δ₁ := by
    rw [dist_eq_norm]; exact lt_of_lt_of_le hdist.1 (min_le_left _ _)
  have hz_dist : ‖z - z₀‖ < ε / (2 * L_pos) := lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (D.P n).r_0 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ht
  have h1 : dist (D.liftγ₂ n z t) (D.liftγ₂ n z₀ t) < ε / 2 := by
    rw [dist_eq_norm]
    have hre : ‖D.liftγ₂ n z t - D.liftγ₂ n z₀ t‖ ≤ ‖D.liftγ₂_C n z (t : ℂ) - D.liftγ₂_C n z₀ (t : ℂ)‖ := by
      unfold liftγ₂ re2
      rw [Prod.norm_def, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
        Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only
      refine max_le ?_ ?_
      · rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (le_max_left _ _)
      · rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (le_max_right _ _)
    have hlip := D.liftγ₂_C_lip n z₀ hz₀ z hz (t : ℂ) ht_ball
    calc ‖D.liftγ₂ n z t - D.liftγ₂ n z₀ t‖ ≤ (2 * (D.P n).L_γ₂ * D.C_lip n) * ‖z - z₀‖ := hre.trans hlip
      _ ≤ L_pos * ‖z - z₀‖ := mul_le_mul_of_nonneg_right (by dsimp [L_pos]; linarith) (norm_nonneg _)
      _ < L_pos * (ε / (2 * L_pos)) := mul_lt_mul_of_pos_left hz_dist hLp
      _ = ε / 2 := by field_simp [hLp.ne']
  calc dist (D.liftγ₂ n z t) (D.liftγ₂ n z₀ t₀)
      ≤ dist (D.liftγ₂ n z t) (D.liftγ₂ n z₀ t) + dist (D.liftγ₂ n z₀ t) (D.liftγ₂ n z₀ t₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (hball_t ht_dist)
    _ = ε := add_halves ε

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
