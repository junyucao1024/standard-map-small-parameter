module

public import SmallParameterStandardMap.Rigidity.R24.Step1b_PeriodicSaddleSum
public import SmallParameterStandardMap.Rigidity.R24.Step2b1_VStarExpComparison

@[expose] public section

/-!
# Track 5 (`R24`, Stage 2b2): Exponential Response Comparison & Non-Coboundary Theorem (`R24` Part 2)

Proves:
1. `scaleResp_exp_comparison_along_inserted`: uniform exponential comparison of `scaleResp`
   along `UniformInsertedOrbitBounds S`.
2. `periodic_regular_trace_gt_two`: every regular periodic point has `|tr DF^n| > 2`.
3. `scaleResp_not_coboundary` (`R24` Part 2, `R24` L138): `scaleResp A d` is not a measurable
   coboundary `h ∘ F - h` on any positive-area a.e.-invariant measurable regular subset.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R24

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R09

lemma scaleResp_exp_comparison_along_inserted {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} {S : RepeatedClosingSetup A d X N}
    (U : UniformInsertedOrbitBounds S) (hz_reg : S.z ∈ scheduleRegSet A d) :
    ∃ C_R c_R : ℝ, 0 < C_R ∧ 0 < c_R ∧
      ∀ M : ℕ, 1 ≤ M → ∀ j : ℤ,
        let w := (S.P.i₀, radianLiftProj (S.w_lift M))
        |scaleResp A d (orbitAt A d w j) - scaleResp A d (refOrbit S M j)| ≤
          C_R * Real.exp (-c_R * (refDist M S.n j : ℝ)) := by
  set p_tor := (S.P.i₀, radianLiftProj S.p_lift)
  have ⟨hp_per, hp_reg, _⟩ := periodic_saddle_regular S
  have hn_pos : 0 < S.n := Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos
  obtain ⟨C_V, c_V, hCV_pos, hcV_pos, hV_cmp⟩ := scaleVStar_exp_comparison_along_inserted U hz_reg
  set c_base : ℝ := min (min S.β_sh c_V) U.β_line
  have hcbase_pos : 0 < c_base := lt_min (lt_min S.hβ_sh hcV_pos) U.hβ_line
  obtain ⟨hχz_pos, hG_z⟩ := pointwise_greenKernel_bound hz_reg
  set χ_z := Classical.choose (unitU_unitS_spec hz_reg).2.2.2
  have hχz : 0 < χ_z := hχz_pos
  set ε : ℝ := min (min (U.η_G / 4) (χ_z / 4)) (c_base / 8)
  have hε_pos : 0 < ε := lt_min (lt_min (by have := U.hη_G; positivity) (by positivity)) (by positivity)
  obtain ⟨C_ang_w, hCaw_pos, hCaw⟩ := U.hcon ε hε_pos ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨C_Gz, hCGz_pos, hCGz⟩ := hG_z (ε / 2) (half_pos hε_pos) ((half_le_self hε_pos.le).trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨C_zV, hCzV_pos, hCzV⟩ := scaleVStar_subexp_growth hz_reg ε hε_pos
  obtain ⟨B_p, hBp_pos, hBp⟩ := periodic_orbit_uniform_VStar_and_angle hn_pos hp_per
  set K_r := max (max C_Gz C_zV) B_p
  have hKr_pos : 0 < K_r := lt_of_lt_of_le (lt_of_lt_of_le hCGz_pos (le_max_left _ _)) (le_max_left _ _)
  set B_A := |A| * scheduleMaxK d
  have hBA_nn : 0 ≤ B_A := by have := one_le_scheduleMaxK d; positivity
  set c_R : ℝ := c_base / 2
  have hcR_pos : 0 < c_R := half_pos hcbase_pos
  set C_R : ℝ := (B_A * (S.C_sh * (1 + K_r) + C_V) * (C_ang_w * K_r + C_ang_w) +
      B_A * (1 + K_r) * (K_r * C_ang_w * (2 * U.C_line))) + 1
  have hCR_pos : 0 < C_R := by have := S.hC_sh; have := U.hC_line; positivity
  refine ⟨C_R, c_R, hCR_pos, hcR_pos, fun M hM j => ?_⟩
  intro w
  have hw_r := U.hw_reg M hM
  have hwj_reg : orbitAt A d w j ∈ scheduleRegSet A d := scheduleRegSet_orbitAt hw_r j
  have hrj_reg : refOrbit S M j ∈ scheduleRegSet A d := by
    unfold refOrbit; split_ifs
    · exact scheduleRegSet_orbitAt hz_reg _
    · exact scheduleRegSet_orbitAt hp_reg _
    · exact scheduleRegSet_orbitAt hz_reg _
  have hsd_le_rd : segDist M S.n j ≤ refDist M S.n j := by unfold segDist refDist; split_ifs <;> omega
  have hsd_r : (segDist M S.n j : ℝ) ≤ (refDist M S.n j : ℝ) := by exact_mod_cast hsd_le_rd
  -- Bound reference `scaleVStar` and `|det2 u_r s_r|⁻¹` at `refOrbit S M j`
  have href_bd : norm2 (scaleVStar A d (refOrbit S M j)) ≤ K_r * Real.exp (ε * (refDist M S.n j : ℝ)) ∧
      |det2 (unitU A d (refOrbit S M j)) (unitS A d (refOrbit S M j))|⁻¹ ≤ K_r * Real.exp (ε * (refDist M S.n j : ℝ)) := by
    unfold refOrbit refDist; split_ifs with hj0 hjM
    · have h1 := hCzV j
      have h2 : |det2 (unitU A d (orbitAt A d S.z j)) (unitS A d (orbitAt A d S.z j))|⁻¹ ≤
          C_Gz * Real.exp (2 * (ε / 2) * |(j : ℝ)|) := by
        have hG := hCGz j j; simp only [sub_self, Int.cast_zero, abs_zero, mul_zero, zero_add] at hG
        have hgk : greenKernel A d S.z j j = projMatS A d (orbitAt A d S.z j) := by
          simp [greenKernel, cocycleStep_self]
        rw [hgk] at hG
        exact (inv_det2_unit_le_matNorm2_projMatS (scheduleRegSet_orbitAt hz_reg j)).trans hG
      have habs : |(j : ℝ)| = ((-j).toNat : ℝ) := by
        rw [abs_of_neg (by exact_mod_cast hj0 : (j : ℝ) < 0)]
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -j)).symm
      rw [habs] at h1 h2
      have h2' : 2 * (ε / 2) * ((-j).toNat : ℝ) = ε * ((-j).toNat : ℝ) := by ring
      rw [h2'] at h2
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_nonneg _)),
        h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_nonneg _))⟩
    · have hexp : 1 ≤ Real.exp (ε * ((min j.toNat (M * S.n - j.toNat) : ℕ) : ℝ)) :=
        Real.one_le_exp (by positivity)
      exact ⟨(hBp j).1.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hKr_pos.le hexp)),
        (hBp j).2.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hKr_pos.le hexp))⟩
    · set d_j := j - ((M * S.n : ℕ) : ℤ)
      have h1 := hCzV d_j
      have h2 : |det2 (unitU A d (orbitAt A d S.z d_j)) (unitS A d (orbitAt A d S.z d_j))|⁻¹ ≤
          C_Gz * Real.exp (2 * (ε / 2) * |(d_j : ℝ)|) := by
        have hG := hCGz d_j d_j; simp only [sub_self, Int.cast_zero, abs_zero, mul_zero, zero_add] at hG
        have hgk : greenKernel A d S.z d_j d_j = projMatS A d (orbitAt A d S.z d_j) := by
          simp [greenKernel, cocycleStep_self]
        rw [hgk] at hG
        exact (inv_det2_unit_le_matNorm2_projMatS (scheduleRegSet_orbitAt hz_reg d_j)).trans hG
      have habs : |(d_j : ℝ)| = (d_j.toNat : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ d_j by omega) : (0 : ℝ) ≤ (d_j : ℝ))]
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ d_j)).symm
      rw [habs] at h1 h2
      have h2' : 2 * (ε / 2) * (d_j.toNat : ℝ) = ε * (d_j.toNat : ℝ) := by ring
      rw [h2'] at h2
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_nonneg _)),
        h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_nonneg _))⟩
  -- Bound `|projMatS w 0 1 - projMatS r 0 1|`, `|projMatS w 0 1|`, `|α_w - α_r|`, `|α_r|`
  have hang_w : |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))|⁻¹ ≤
      C_ang_w * Real.exp (ε * (refDist M S.n j : ℝ)) :=
    ((hCaw M hM).1 j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hε_pos, hsd_r])) hCaw_pos.le)
  have hPw_bd : |projMatS A d (orbitAt A d w j) 0 1| ≤ C_ang_w * Real.exp (ε * (refDist M S.n j : ℝ)) := by
    have hu1 : |(unitU A d (orbitAt A d w j)).1| ≤ 1 := by
      have h := (unitU_unitS_spec hwj_reg).1; unfold norm2 normSq2 at h
      have hsq : (unitU A d (orbitAt A d w j)).1 ^ 2 + (unitU A d (orbitAt A d w j)).2 ^ 2 = 1 := by
        have := congrArg (· ^ 2) h; rwa [Real.sq_sqrt (by positivity), one_pow] at this
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (unitU A d (orbitAt A d w j)).2])).trans_eq Real.sqrt_one
    have hs1 : |(unitS A d (orbitAt A d w j)).1| ≤ 1 := by
      have h := (unitU_unitS_spec hwj_reg).2.1; unfold norm2 normSq2 at h
      have hsq : (unitS A d (orbitAt A d w j)).1 ^ 2 + (unitS A d (orbitAt A d w j)).2 ^ 2 = 1 := by
        have := congrArg (· ^ 2) h; rwa [Real.sq_sqrt (by positivity), one_pow] at this
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (unitS A d (orbitAt A d w j)).2])).trans_eq Real.sqrt_one
    have heq : |projMatS A d (orbitAt A d w j) 0 1| =
        |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))|⁻¹ *
          (|(unitU A d (orbitAt A d w j)).1| * |(unitS A d (orbitAt A d w j)).1|) := by
      unfold projMatS projMatAlong
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, abs_inv]
    rw [heq]
    have hmul1 : |(unitU A d (orbitAt A d w j)).1| * |(unitS A d (orbitAt A d w j)).1| ≤ 1 :=
      (mul_le_mul hu1 hs1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg _)) hmul1).trans hang_w
  have hP_diff : |projMatS A d (orbitAt A d w j) 0 1 - projMatS A d (refOrbit S M j) 0 1| ≤
      (K_r * C_ang_w * (2 * U.C_line)) * Real.exp ((2 * ε - U.β_line) * (refDist M S.n j : ℝ)) := by
    have h1 := abs_projMatAlong_01_sub_le (unitU_unitS_spec hwj_reg).1 (unitU_unitS_spec hwj_reg).2.1
      (unitU_unitS_spec hrj_reg).1 (unitU_unitS_spec hrj_reg).2.1
      (unitU_unitS_spec hwj_reg).2.2.1 (unitU_unitS_spec hrj_reg).2.2.1
    have hln := U.hline M hM j
    have hsum_ln : |det2 (unitU A d (orbitAt A d w j)) (unitU A d (refOrbit S M j))| +
        |det2 (unitS A d (orbitAt A d w j)) (unitS A d (refOrbit S M j))| ≤
        2 * U.C_line * Real.exp (-U.β_line * (refDist M S.n j : ℝ)) := by linarith only [hln.1, hln.2]
    have hmul_a : |det2 (unitU A d (refOrbit S M j)) (unitS A d (refOrbit S M j))|⁻¹ *
        |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))|⁻¹ ≤
        (K_r * C_ang_w) * Real.exp (2 * ε * (refDist M S.n j : ℝ)) := by
      have hm := mul_le_mul href_bd.2 hang_w (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
      refine hm.trans_eq ?_
      calc K_r * Real.exp (ε * (refDist M S.n j : ℝ)) * (C_ang_w * Real.exp (ε * (refDist M S.n j : ℝ)))
          = (K_r * C_ang_w) * (Real.exp (ε * (refDist M S.n j : ℝ)) * Real.exp (ε * (refDist M S.n j : ℝ))) := by ring
        _ = (K_r * C_ang_w) * Real.exp (2 * ε * (refDist M S.n j : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
    refine h1.trans ((mul_le_mul hmul_a hsum_ln (by positivity) (by positivity)).trans_eq ?_)
    calc (K_r * C_ang_w) * Real.exp (2 * ε * (refDist M S.n j : ℝ)) *
          (2 * U.C_line * Real.exp (-U.β_line * (refDist M S.n j : ℝ)))
        = (K_r * C_ang_w * (2 * U.C_line)) * (Real.exp (2 * ε * (refDist M S.n j : ℝ)) *
            Real.exp (-U.β_line * (refDist M S.n j : ℝ))) := by ring
      _ = (K_r * C_ang_w * (2 * U.C_line)) * Real.exp ((2 * ε - U.β_line) * (refDist M S.n j : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hcos_le1 : ∀ q : RadianCircle, |cosRad q| ≤ 1 := fun q => by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q; rw [← hx, R10.cosRad_coe]; exact Real.abs_cos_le_one x
  have hsin_le1 : ∀ q : RadianCircle, |sineRad q| ≤ 1 := fun q => by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q; rw [← hx]; exact Real.abs_sin_le_one x
  have hfst_le : ∀ v : ℝ × ℝ, |v.1| ≤ norm2 v := fun v => by
    unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.2])
  have hαr_bd : |scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j))| ≤
      B_A * (1 + K_r) * Real.exp (ε * (refDist M S.n j : ℝ)) := by
    unfold scaleAlpha; rw [abs_mul, abs_mul]
    have hA_d : |A| * |d.entry (refOrbit S M j).1.val| ≤ B_A :=
      mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg _)
    have hexp1 : 1 ≤ Real.exp (ε * (refDist M S.n j : ℝ)) := Real.one_le_exp (by positivity)
    have hcs : |cosRad (refOrbit S M j).2.1 - sineRad (refOrbit S M j).2.1 * (scaleVStar A d (refOrbit S M j)).1| ≤
        (1 + K_r) * Real.exp (ε * (refDist M S.n j : ℝ)) := by
      have htri := abs_sub (cosRad (refOrbit S M j).2.1) (sineRad (refOrbit S M j).2.1 * (scaleVStar A d (refOrbit S M j)).1)
      have hmul : |sineRad (refOrbit S M j).2.1 * (scaleVStar A d (refOrbit S M j)).1| ≤
          K_r * Real.exp (ε * (refDist M S.n j : ℝ)) := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hsin_le1 _)).trans ((hfst_le _).trans href_bd.1)
      linarith only [htri, hcos_le1 (refOrbit S M j).2.1, hmul, hexp1]
    exact (mul_le_mul hA_d hcs (abs_nonneg _) hBA_nn).trans_eq (by ring)
  have hα_diff : |scaleAlpha A d (orbitAt A d w j) (scaleVStar A d (orbitAt A d w j)) -
      scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j))| ≤
      B_A * (S.C_sh * (1 + K_r) + C_V) * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) := by
    have hsh := (U.hshad M hM j).1
    have hdist := (U.hshad M hM j).2
    have hq_dist : dist (orbitAt A d w j).2.1 (refOrbit S M j).2.1 ≤
        S.C_sh * Real.exp (-S.β_sh * (refDist M S.n j : ℝ)) := (le_max_left _ _).trans hdist
    unfold scaleAlpha; rw [hsh]
    have hfac : A * d.entry (refOrbit S M j).1.val * (cosRad (orbitAt A d w j).2.1 - sineRad (orbitAt A d w j).2.1 * (scaleVStar A d (orbitAt A d w j)).1) -
        A * d.entry (refOrbit S M j).1.val * (cosRad (refOrbit S M j).2.1 - sineRad (refOrbit S M j).2.1 * (scaleVStar A d (refOrbit S M j)).1) =
        (A * d.entry (refOrbit S M j).1.val) *
          ((cosRad (orbitAt A d w j).2.1 - cosRad (refOrbit S M j).2.1) -
           (sineRad (orbitAt A d w j).2.1 - sineRad (refOrbit S M j).2.1) * (scaleVStar A d (refOrbit S M j)).1 -
           sineRad (orbitAt A d w j).2.1 * ((scaleVStar A d (orbitAt A d w j)).1 - (scaleVStar A d (refOrbit S M j)).1)) := by ring
    rw [hfac, abs_mul, abs_mul]
    have hA_d : |A| * |d.entry (refOrbit S M j).1.val| ≤ B_A :=
      mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg _)
    have hexp1 : 1 ≤ Real.exp (ε * (refDist M S.n j : ℝ)) := Real.one_le_exp (by positivity)
    have hcb_β : c_base ≤ S.β_sh := (min_le_left _ _).trans (min_le_left _ _)
    have hcb_V : c_base ≤ c_V := (min_le_left _ _).trans (min_le_right _ _)
    have h1 : |cosRad (orbitAt A d w j).2.1 - cosRad (refOrbit S M j).2.1| ≤
        S.C_sh * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) := by
      refine (abs_cosRad_sub_le_dist _ _).trans (hq_dist.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) S.hC_sh.le))
      nlinarith only [hε_pos, hcb_β, Nat.cast_nonneg (α := ℝ) (refDist M S.n j)]
    have h2 : |(sineRad (orbitAt A d w j).2.1 - sineRad (refOrbit S M j).2.1) * (scaleVStar A d (refOrbit S M j)).1| ≤
        S.C_sh * K_r * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) := by
      rw [abs_mul]
      have hs_d := (abs_sineRad_sub_le_dist _ _).trans hq_dist
      have hv_d := (hfst_le _).trans href_bd.1
      calc |sineRad (orbitAt A d w j).2.1 - sineRad (refOrbit S M j).2.1| * |(scaleVStar A d (refOrbit S M j)).1|
          ≤ (S.C_sh * Real.exp (-S.β_sh * (refDist M S.n j : ℝ))) * (K_r * Real.exp (ε * (refDist M S.n j : ℝ))) :=
            mul_le_mul hs_d hv_d (abs_nonneg _) (by have := S.hC_sh; positivity)
        _ = S.C_sh * K_r * Real.exp ((ε - S.β_sh) * (refDist M S.n j : ℝ)) := by
            rw [mul_assoc S.C_sh, mul_left_comm (Real.exp _), ← mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ S.C_sh * K_r * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hcb_β, Nat.cast_nonneg (α := ℝ) (refDist M S.n j)]))
              (by have := S.hC_sh; positivity)
    have h3 : |sineRad (orbitAt A d w j).2.1 * ((scaleVStar A d (orbitAt A d w j)).1 - (scaleVStar A d (refOrbit S M j)).1)| ≤
        C_V * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) := by
      rw [abs_mul]
      have hvf : |(scaleVStar A d (orbitAt A d w j)).1 - (scaleVStar A d (refOrbit S M j)).1| ≤
          norm2 (scaleVStar A d (orbitAt A d w j) - scaleVStar A d (refOrbit S M j)) :=
        hfst_le (scaleVStar A d (orbitAt A d w j) - scaleVStar A d (refOrbit S M j))
      refine (mul_le_of_le_one_left (abs_nonneg _) (hsin_le1 _)).trans (hvf.trans ((hV_cmp M hM j).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCV_pos.le)))
      nlinarith only [hε_pos, hcb_V, Nat.cast_nonneg (α := ℝ) (refDist M S.n j)]
    have htri : |(cosRad (orbitAt A d w j).2.1 - cosRad (refOrbit S M j).2.1) -
          (sineRad (orbitAt A d w j).2.1 - sineRad (refOrbit S M j).2.1) * (scaleVStar A d (refOrbit S M j)).1 -
          sineRad (orbitAt A d w j).2.1 * ((scaleVStar A d (orbitAt A d w j)).1 - (scaleVStar A d (refOrbit S M j)).1)| ≤
        (S.C_sh * (1 + K_r) + C_V) * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) := by
      have ha := abs_sub ((cosRad (orbitAt A d w j).2.1 - cosRad (refOrbit S M j).2.1) -
          (sineRad (orbitAt A d w j).2.1 - sineRad (refOrbit S M j).2.1) * (scaleVStar A d (refOrbit S M j)).1)
          (sineRad (orbitAt A d w j).2.1 * ((scaleVStar A d (orbitAt A d w j)).1 - (scaleVStar A d (refOrbit S M j)).1))
      have hb := abs_sub (cosRad (orbitAt A d w j).2.1 - cosRad (refOrbit S M j).2.1)
          ((sineRad (orbitAt A d w j).2.1 - sineRad (refOrbit S M j).2.1) * (scaleVStar A d (refOrbit S M j)).1)
      have hcomb : S.C_sh * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) +
          S.C_sh * K_r * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) +
          C_V * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) =
          (S.C_sh * (1 + K_r) + C_V) * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) := by ring
      linarith only [ha, hb, h1, h2, h3, hcomb]
    exact (mul_le_mul hA_d htri (abs_nonneg _) hBA_nn).trans_eq (by ring)
  -- Final product difference bound on `scaleResp`
  unfold scaleResp; simp only [hwj_reg, hrj_reg, ↓reduceIte]
  have hsplit : -scaleAlpha A d (orbitAt A d w j) (scaleVStar A d (orbitAt A d w j)) * projMatS A d (orbitAt A d w j) 0 1 -
      -scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j)) * projMatS A d (refOrbit S M j) 0 1 =
      -(scaleAlpha A d (orbitAt A d w j) (scaleVStar A d (orbitAt A d w j)) -
        scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j))) * projMatS A d (orbitAt A d w j) 0 1 -
      scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j)) *
        (projMatS A d (orbitAt A d w j) 0 1 - projMatS A d (refOrbit S M j) 0 1) := by ring
  rw [hsplit]
  have hε_cb : ε ≤ c_base / 8 := min_le_right _ _
  have hcb_line : c_base ≤ U.β_line := min_le_right _ _
  have hterm1 : |-(scaleAlpha A d (orbitAt A d w j) (scaleVStar A d (orbitAt A d w j)) -
      scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j))) * projMatS A d (orbitAt A d w j) 0 1| ≤
      B_A * (S.C_sh * (1 + K_r) + C_V) * (C_ang_w * K_r + C_ang_w) * Real.exp (-c_R * (refDist M S.n j : ℝ)) := by
    rw [abs_mul, abs_neg]
    have hca_le : C_ang_w ≤ C_ang_w * K_r + C_ang_w := le_add_of_nonneg_left (by positivity)
    calc _ ≤ (B_A * (S.C_sh * (1 + K_r) + C_V) * Real.exp ((ε - c_base) * (refDist M S.n j : ℝ))) *
            (C_ang_w * Real.exp (ε * (refDist M S.n j : ℝ))) :=
          mul_le_mul hα_diff hPw_bd (abs_nonneg _) (by have := S.hC_sh; positivity)
      _ = B_A * (S.C_sh * (1 + K_r) + C_V) * C_ang_w * Real.exp ((2 * ε - c_base) * (refDist M S.n j : ℝ)) := by
          have : Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) * Real.exp (ε * (refDist M S.n j : ℝ)) =
              Real.exp ((2 * ε - c_base) * (refDist M S.n j : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc _ = B_A * (S.C_sh * (1 + K_r) + C_V) * C_ang_w *
                (Real.exp ((ε - c_base) * (refDist M S.n j : ℝ)) * Real.exp (ε * (refDist M S.n j : ℝ))) := by ring
            _ = _ := by rw [this]
      _ ≤ B_A * (S.C_sh * (1 + K_r) + C_V) * (C_ang_w * K_r + C_ang_w) * Real.exp (-c_R * (refDist M S.n j : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hca_le (by have := S.hC_sh; positivity))
            (Real.exp_le_exp.mpr (by dsimp only [c_R]; nlinarith only [hε_cb, hcbase_pos, Nat.cast_nonneg (α := ℝ) (refDist M S.n j)]))
            (Real.exp_nonneg _) (by have := S.hC_sh; positivity)
  have hterm2 : |scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j)) *
      (projMatS A d (orbitAt A d w j) 0 1 - projMatS A d (refOrbit S M j) 0 1)| ≤
      B_A * (1 + K_r) * (K_r * C_ang_w * (2 * U.C_line)) * Real.exp (-c_R * (refDist M S.n j : ℝ)) := by
    rw [abs_mul]
    calc _ ≤ (B_A * (1 + K_r) * Real.exp (ε * (refDist M S.n j : ℝ))) *
            ((K_r * C_ang_w * (2 * U.C_line)) * Real.exp ((2 * ε - U.β_line) * (refDist M S.n j : ℝ))) :=
          mul_le_mul hαr_bd hP_diff (abs_nonneg _) (by positivity)
      _ = B_A * (1 + K_r) * (K_r * C_ang_w * (2 * U.C_line)) * Real.exp ((3 * ε - U.β_line) * (refDist M S.n j : ℝ)) := by
          have : Real.exp (ε * (refDist M S.n j : ℝ)) * Real.exp ((2 * ε - U.β_line) * (refDist M S.n j : ℝ)) =
              Real.exp ((3 * ε - U.β_line) * (refDist M S.n j : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc _ = B_A * (1 + K_r) * (K_r * C_ang_w * (2 * U.C_line)) *
                (Real.exp (ε * (refDist M S.n j : ℝ)) * Real.exp ((2 * ε - U.β_line) * (refDist M S.n j : ℝ))) := by ring
            _ = _ := by rw [this]
      _ ≤ B_A * (1 + K_r) * (K_r * C_ang_w * (2 * U.C_line)) * Real.exp (-c_R * (refDist M S.n j : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by dsimp only [c_R]; nlinarith only [hε_cb, hcb_line, hcbase_pos, Nat.cast_nonneg (α := ℝ) (refDist M S.n j)]))
            (by have := U.hC_line; positivity)
  have hab := abs_sub
    (-(scaleAlpha A d (orbitAt A d w j) (scaleVStar A d (orbitAt A d w j)) -
        scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j))) * projMatS A d (orbitAt A d w j) 0 1)
    (scaleAlpha A d (refOrbit S M j) (scaleVStar A d (refOrbit S M j)) *
        (projMatS A d (orbitAt A d w j) 0 1 - projMatS A d (refOrbit S M j) 0 1))
  have hle1 : (B_A * (S.C_sh * (1 + K_r) + C_V) * (C_ang_w * K_r + C_ang_w) +
      B_A * (1 + K_r) * (K_r * C_ang_w * (2 * U.C_line))) * Real.exp (-c_R * (refDist M S.n j : ℝ)) ≤
      C_R * Real.exp (-c_R * (refDist M S.n j : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)
  linarith only [hab, hterm1, hterm2, hle1]

/-! ### 3. Periodic regular point has `|tr| > 2`, and main non-coboundary theorem (`R24` Part 2) -/

private lemma periodic_regular_trace_gt_two {A : ℝ} {d : SineSchedule}
    {i₀ : Fin d.period} {p_lift : ℝ × ℝ} {n : ℕ} (hn : 0 < n)
    (hp_per : (scheduleMap A d)^[n] (i₀, radianLiftProj p_lift) = (i₀, radianLiftProj p_lift))
    (hp_reg : (i₀, radianLiftProj p_lift) ∈ scheduleRegSet A d) :
    2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace| := by
  set p_tor := (i₀, radianLiftProj p_lift)
  set M := scheduleLiftDerivIter A d i₀.val n p_lift
  have hM_eq : M = cocycleStep A d p_tor 0 (n : ℤ) := by
    dsimp only [M]; rw [scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ n p_lift]
    simp [cocycleStep, orbitAt_zero, p_tor]
  have hM_det : M.det = 1 := by rw [hM_eq]; exact cocycleStep_det_one A d p_tor 0 (n : ℤ)
  have hu_ne : unitU A d p_tor ≠ 0 := fun h0 => by
    have := (unitU_unitS_spec hp_reg).1; rw [h0] at this; simp [norm2, normSq2] at this
  have hs_ne : unitS A d p_tor ≠ 0 := fun h0 => by
    have := (unitU_unitS_spec hp_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
  have hcol_u : det2 (matApp M (unitU A d p_tor)) (unitU A d p_tor) = 0 := by
    have h := cocycleStep_unitU_collinear hp_reg 0 (n : ℤ)
    simpa [orbitAt, hp_per, hM_eq] using h
  have hcol_s : det2 (matApp M (unitS A d p_tor)) (unitS A d p_tor) = 0 := by
    have h := cocycleStep_unitS_collinear hp_reg 0 (n : ℤ)
    simpa [orbitAt, hp_per, hM_eq] using h
  obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne hcol_u
  obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne hcol_s
  have hprod : cu * cs = 1 := by
    have hdet_us : det2 (unitU A d p_tor) (unitS A d p_tor) ≠ 0 := (unitU_unitS_spec hp_reg).2.2.1
    have h1 : det2 (matApp M (unitU A d p_tor)) (matApp M (unitS A d p_tor)) =
        det2 (unitU A d p_tor) (unitS A d p_tor) := by rw [det2_matApp_eq, hM_det, one_mul]
    rw [hcu, hcs, show det2 (cu • unitU A d p_tor) (cs • unitS A d p_tor) =
        cu * cs * det2 (unitU A d p_tor) (unitS A d p_tor) by unfold det2; simp; ring] at h1
    exact mul_right_cancel₀ hdet_us (by linarith only [h1])
  have htr : M.trace = cu + cs := by
    have hdet_us : det2 (unitU A d p_tor) (unitS A d p_tor) ≠ 0 := (unitU_unitS_spec hp_reg).2.2.1
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(unitU A d p_tor).1, (unitS A d p_tor).1; (unitU A d p_tor).2, (unitS A d p_tor).2]
    have hPdet : P.det = det2 (unitU A d p_tor) (unitS A d p_tor) := by
      simp [P, det2, Matrix.det_fin_two]; ring
    have hMP : M * P = P * !![cu, 0; 0, cs] := by
      have h1 := congrArg Prod.fst hcu; have h2 := congrArg Prod.snd hcu
      have h3 := congrArg Prod.fst hcs; have h4 := congrArg Prod.snd hcs
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, matApp] at h1 h2 h3 h4 ⊢ <;> linarith
    have htr1 : (P * !![cu, 0; 0, cs] * Matrix.adjugate P).trace = P.det * (cu + cs) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul]
      simp [Matrix.trace_fin_two]
    have htr2 : (M * P * Matrix.adjugate P).trace = P.det * M.trace := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
      rfl
    rw [hMP] at htr2
    exact mul_left_cancel₀ (hPdet ▸ hdet_us) (htr2.symm.trans htr1)
  have hcu_ne1 : |cu| ≠ 1 := by
    intro habs1
    have horb : ∀ k : ℕ, orbitAt A d p_tor ((k * n : ℕ) : ℤ) = p_tor := fun k => by
      rw [orbitAt_nat]; induction k with
      | zero => simp
      | succ k ihk => rw [Nat.succ_mul, Function.iterate_add_apply, hp_per, ihk]
    have hpow_u : ∀ k : ℕ, norm2 (matApp (cocycleStep A d p_tor 0 ((k * n : ℕ) : ℤ)) (unitU A d p_tor)) = 1 := fun k => by
      induction k with
      | zero => simpa [cocycleStep_self, matApp_one] using (unitU_unitS_spec hp_reg).1
      | succ k ih =>
        have hstep : cocycleStep A d p_tor ((k * n : ℕ) : ℤ) (((k + 1) * n : ℕ) : ℤ) = M := by
          rw [show (((k + 1) * n : ℕ) : ℤ) = ((k * n : ℕ) : ℤ) + (n : ℤ) by push_cast; ring,
            show cocycleStep A d p_tor ((k * n : ℕ) : ℤ) (((k * n : ℕ) : ℤ) + (n : ℤ)) =
              cocycleStep A d (orbitAt A d p_tor ((k * n : ℕ) : ℤ)) 0 (n : ℤ) by
              rw [cocycleStep_shift, add_zero], horb k, hM_eq]
        have hmul := cocycleStep_unitU_norm_mul hp_reg 0 ((k * n : ℕ) : ℤ) (((k + 1) * n : ℕ) : ℤ)
        rw [orbitAt_zero] at hmul
        rw [hmul, ih, one_mul, hstep, horb k, hcu, norm2_smul', habs1, one_mul, (unitU_unitS_spec hp_reg).1]
    obtain ⟨hχ, K, hK1, hK⟩ := regular_unit_growth_bounds hp_reg
      (show 0 < Classical.choose (unitU_unitS_spec hp_reg).2.2.2 / 2 by
        exact half_pos (Classical.choose_spec (unitU_unitS_spec hp_reg).2.2.2).1)
    set χ := Classical.choose (unitU_unitS_spec hp_reg).2.2.2
    obtain ⟨k, hk⟩ := exists_nat_gt (K / ((χ / 2) * (n : ℝ)))
    have hkn := (hK (k * n)).1
    rw [hpow_u k] at hkn
    have hK_pos : 0 < K := by linarith only [hK1]
    have hexp : (χ / 2) * ((k * n : ℕ) : ℝ) + 1 ≤ Real.exp ((χ - χ / 2) * ((k * n : ℕ) : ℝ)) := by
      have : (χ - χ / 2) * ((k * n : ℕ) : ℝ) = (χ / 2) * ((k * n : ℕ) : ℝ) := by ring
      rw [this]; exact Real.add_one_le_exp _
    have hmulK : Real.exp ((χ - χ / 2) * ((k * n : ℕ) : ℝ)) ≤ K := by
      have := mul_le_mul_of_nonneg_left hkn hK_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul, mul_one] at this
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt := (div_lt_iff₀ (show 0 < (χ / 2) * (n : ℝ) by positivity)).mp hk
    rw [Nat.cast_mul] at hexp hmulK
    nlinarith only [hexp, hmulK, hlt]
  rw [htr]
  have hcs_eq : cs = cu⁻¹ := eq_inv_of_mul_eq_one_right hprod
  rw [hcs_eq]
  have hcu_ne0 : cu ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; norm_num at hprod
  have hsame : |cu + cu⁻¹| = |cu| + |cu|⁻¹ := by
    rcases lt_or_gt_of_ne hcu_ne0 with hneg | hpos
    · have hinv : cu⁻¹ < 0 := inv_lt_zero.mpr hneg
      rw [abs_of_neg (add_neg hneg hinv), abs_of_neg hneg, inv_neg]; ring
    · have hinv : 0 < cu⁻¹ := inv_pos.mpr hpos
      rw [abs_of_pos (add_pos hpos hinv), abs_of_pos hpos]
  rw [hsame]
  have habs_pos : 0 < |cu| := abs_pos.mpr hcu_ne0
  have hsq : 0 < (|cu| - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hcu_ne1)
  have hmul : 2 * |cu| < |cu| * |cu| + 1 := by nlinarith only [hsq]
  have hdiv := (lt_div_iff₀ habs_pos).mpr hmul
  have heq : (|cu| * |cu| + 1) / |cu| = |cu| + |cu|⁻¹ := by field_simp [habs_pos.ne']
  linarith only [hdiv, heq]

/-- **Main Non-Coboundary Theorem (`R24` Part 2, `R24` L138)**:
For `γ > 1`, `d ∈ {.constant, .alternating γ}`, and `A > 0` outside `D_exc_1_R08 γ hγ`,
`scaleResp A d` is not a measurable coboundary `h ∘ F - h` on any positive-area a.e.-invariant
measurable regular subset `S_set`. -/
theorem scaleResp_not_coboundary {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) {A : ℝ} (hA : 0 < A)
    (hnot : A ∉ D_exc_1_R08 γ hγ)
    {S_set : Set (Fin d.period × RadianTorus)} (hS_meas : MeasurableSet S_set)
    (hS_pos : 0 < scheduleArea d S_set)
    (hS_reg : ∀ z ∈ S_set, ∃ E Y : ℝ × ℝ, ∃ χ : ℝ, IsScheduleRegular A d z E Y χ)
    (hS_inv : ∀ᵐ z ∂scheduleArea d, z ∈ S_set ↔ scheduleMap A d z ∈ S_set) :
    ¬ ∃ h : (Fin d.period × RadianTorus) → ℝ, Measurable h ∧
      ∀ᵐ z ∂(scheduleArea d).restrict S_set, scaleResp A d z = h (scheduleMap A d z) - h z := by
  rintro ⟨h, hh_meas, hcob_ae⟩
  -- Package the null failure set for invariance + coboundary equation
  let N_inv : Set (Fin d.period × RadianTorus) := { z | ¬ (z ∈ S_set ↔ scheduleMap A d z ∈ S_set) }
  let N_cob : Set (Fin d.period × RadianTorus) := { z | z ∈ S_set ∧ scaleResp A d z ≠ h (scheduleMap A d z) - h z }
  have hNinv_meas : MeasurableSet N_inv := by
    have heq : N_inv = (S_set ∩ (scheduleMap A d ⁻¹' S_set)ᶜ) ∪ (S_setᶜ ∩ (scheduleMap A d ⁻¹' S_set)) := by
      ext z; simp only [N_inv, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage]; tauto
    rw [heq]; exact (hS_meas.inter ((measurable_scheduleMap A d hS_meas).compl)).union
      (hS_meas.compl.inter (measurable_scheduleMap A d hS_meas))
  have hNinv_null : scheduleArea d N_inv = 0 := ae_iff.mp hS_inv
  have hNcob_meas : MeasurableSet N_cob :=
    hS_meas.inter (measurableSet_eq_fun (measurable_scaleResp A d)
      ((hh_meas.comp (measurable_scheduleMap A d)).sub hh_meas)).compl
  have hNcob_null : scheduleArea d N_cob = 0 := by
    rw [ae_restrict_iff' hS_meas] at hcob_ae
    have hsub : N_cob ⊆ { z | ¬ (z ∈ S_set → scaleResp A d z = h (scheduleMap A d z) - h z) } := by
      intro z ⟨hzS, hne⟩ h_imp; exact hne (h_imp hzS)
    exact measure_mono_null hsub (ae_iff.mp hcob_ae)
  have hN_meas : MeasurableSet (N_inv ∪ N_cob) := hNinv_meas.union hNcob_meas
  have hN_null : scheduleArea d (N_inv ∪ N_cob) = 0 := measure_union_null hNinv_null hNcob_null
  -- Build the strictly invariant asymptotic tail full set `T`
  obtain ⟨r, T, _, hT_meas, hT_null, hT_disj, hT_fwd, hT_bwd, hT_asym_fwd, hT_asym_bwd⟩ :=
    exists_asymptotic_tail_full_set A d hN_meas hN_null (measurable_const.indicator hS_meas) hh_meas
  have hX_meas : MeasurableSet (S_set ∩ T) := hS_meas.inter hT_meas
  have hX_reg : S_set ∩ T ⊆ scheduleRegSet A d := fun z hz => hS_reg z hz.1
  have hX_pos : 0 < scheduleArea d (S_set ∩ T) := by
    have hdiff : scheduleArea d (S_set \ (S_set ∩ T)) = 0 :=
      measure_mono_null (fun z hz => show z ∈ Tᶜ from fun hzT => hz.2 ⟨hz.1, hzT⟩) hT_null
    have heq : scheduleArea d S_set = scheduleArea d (S_set ∩ T) := by
      have hunion : S_set = (S_set ∩ T) ∪ (S_set \ (S_set ∩ T)) :=
        (Set.union_sdiff_cancel Set.inter_subset_left).symm
      conv_lhs => rw [hunion]
      rw [measure_union disjoint_sdiff_self_right (hS_meas.diff hX_meas), hdiff, add_zero]
    rwa [← heq]
  -- Obtain repeated closing setup `S` with small-arc endpoints
  obtain ⟨S, hsm⟩ := exists_repeated_closing_setup_with_small_arcs hA hX_meas hX_reg hX_pos hT_null
  have hT_Xinv : ∀ z ∈ T, z ∈ S_set ↔ scheduleMap A d z ∈ S_set := fun z hzT => by
    by_contra hbad; exact hT_disj z hzT (Or.inl hbad)
  have hT_cob : ∀ z ∈ T, z ∈ S_set → scaleResp A d z = h (scheduleMap A d z) - h z := fun z hzT hzS => by
    by_contra hbad; exact hT_disj z hzT (Or.inr ⟨hzS, hbad⟩)
  have hz_reg : S.z ∈ scheduleRegSet A d := hX_reg S.hz_X
  -- Every inserted orbit `w M` lies in `T`, is past-asymptotic to `S.z ∈ S_set ∩ T`, hence lies in `S_set ⊆ scheduleRegSet`
  have hT_iter_bwd : ∀ {y}, y ∈ T → ∀ k : ℕ, (scheduleInvMap A d)^[k] y ∈ T := fun hy k => by
    induction k with | zero => exact hy | succ k ih => rw [Function.iterate_succ_apply']; exact (hT_bwd _).mpr ih
  have hX_iter_bwd : ∀ {y}, y ∈ T → ∀ k : ℕ, (scheduleInvMap A d)^[k] y ∈ S_set ↔ y ∈ S_set := fun hy k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk := hT_iter_bwd hy (k + 1); rw [Function.iterate_succ_apply'] at hk
      rw [hT_Xinv _ hk, R08.scheduleMap_scheduleInvMap]; exact ih
  have hw_reg : ∀ M : ℕ, 1 ≤ M → (S.P.i₀, radianLiftProj (S.w_lift M)) ∈ scheduleRegSet A d := fun M hM => by
    set w := (S.P.i₀, radianLiftProj (S.w_lift M))
    have hwT : w ∈ T := Classical.not_not.mp (S.hw_not_N M hM)
    have hzT : S.z ∈ T := S.hz_X.2
    have hzS : S.z ∈ S_set := S.hz_X.1
    have hw_sh : w.1 = S.z.1 := (S.P.hsh S.z S.hz_P).symm
    obtain ⟨hX_lim, _⟩ := hT_asym_bwd hwT hzT hw_sh ⟨S.C_sh, S.β_sh, S.hβ_sh, S.hshad_past M hM⟩
    have hconst : (fun l => S_set.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] w) -
        S_set.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] S.z)) =
        fun _ => S_set.indicator (fun _ => (1 : ℝ)) w - 1 := funext fun l => by
      have h1 : S_set.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] w) =
          S_set.indicator (fun _ => (1 : ℝ)) w := by
        by_cases hwin : w ∈ S_set
        · rw [Set.indicator_of_mem ((hX_iter_bwd hwT (r l)).mpr hwin), Set.indicator_of_mem hwin]
        · rw [Set.indicator_of_notMem (mt (hX_iter_bwd hwT (r l)).mp hwin), Set.indicator_of_notMem hwin]
      have h2 : S_set.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] S.z) = 1 :=
        Set.indicator_of_mem ((hX_iter_bwd hzT (r l)).mpr hzS) _
      rw [h1, h2]
    rw [hconst] at hX_lim
    have h0 : S_set.indicator (fun _ => (1 : ℝ)) w - 1 = 0 := tendsto_nhds_unique tendsto_const_nhds hX_lim
    have hwS : w ∈ S_set := by
      by_contra hnw; rw [Set.indicator_of_notMem hnw] at h0; norm_num at h0
    exact hS_reg w hwS
  -- Assemble uniform inserted-orbit bounds and exponential comparison of `scaleResp`
  obtain ⟨U⟩ := exists_uniform_inserted_orbit_bounds hA S hsm hz_reg hw_reg
  obtain ⟨C_R, c_R, hCR_pos, hcR_pos, hR_cmp⟩ := scaleResp_exp_comparison_along_inserted U hz_reg
  have ⟨hp_per, hp_reg, _⟩ := periodic_saddle_regular S
  have hn_pos : 0 < S.n := Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos
  set p_tor := (S.P.i₀, radianLiftProj S.p_lift)
  set C_R' : ℝ := C_R + |scaleResp A d p_tor - scaleResp A d S.z|
  have hCR'_nn : 0 ≤ C_R' := add_nonneg hCR_pos.le (abs_nonneg _)
  have hCR_le : C_R ≤ C_R' := le_add_of_nonneg_right (abs_nonneg _)
  have hp_Mn : ∀ M : ℕ, (scheduleMap A d)^[M * S.n] p_tor = p_tor := fun M => by
    induction M with
    | zero => simp
    | succ M ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp_per, ih]
  -- Telescoping contradiction via `periodic_sum_eq_zero_of_exp_comparison` vs `periodic_sum_scaleResp_ne_zero`
  have hsum_zero : ∑ j ∈ Finset.range S.n,
      scaleResp A d ((scheduleMap A d)^[j] p_tor) = 0 :=
    periodic_sum_eq_zero_of_exp_comparison hT_fwd hT_bwd hT_Xinv hT_cob
      (fun hwT hzT hsh hex => (hT_asym_fwd hwT hzT hsh hex).2)
      (fun hwT hzT hsh hex => hT_asym_bwd hwT hzT hsh hex)
      S hCR'_nn hcR_pos
      (fun M hM k => by
        by_cases hk0 : k = 0
        · subst hk0
          have h0 := hR_cmp M hM 0
          unfold refOrbit refDist at h0
          simp only [lt_irrefl, ↓reduceIte, Int.natCast_nonneg, Int.toNat_zero, Nat.zero_min,
            Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, orbitAt_zero] at h0
          simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          have htri := abs_sub_le (scaleResp A d (S.P.i₀, radianLiftProj (S.w_lift M)))
            (scaleResp A d p_tor) (scaleResp A d S.z)
          dsimp only [C_R']; linarith only [htri, h0]
        · have h1 := hR_cmp M hM (-(k : ℤ))
          have hneg : -(k : ℤ) < 0 := by omega
          unfold refOrbit refDist at h1
          simp only [hneg, ↓reduceIte, neg_neg, Int.toNat_natCast, orbitAt_neg_nat] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hCR_le (Real.exp_nonneg _)))
      (fun M hM j hj => by
        have h1 := hR_cmp M hM (j : ℤ)
        have hge : ¬ (j : ℤ) < 0 := by omega
        have hle : (j : ℤ) ≤ ((M * S.n : ℕ) : ℤ) := by omega
        unfold refOrbit refDist at h1
        simp only [hge, hle, ↓reduceIte, Int.toNat_natCast, orbitAt_nat] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hCR_le (Real.exp_nonneg _)))
      (fun M hM k => by
        by_cases hk0 : k = 0
        · subst hk0
          have h0 := hR_cmp M hM ((M * S.n : ℕ) : ℤ)
          unfold refOrbit refDist at h0
          simp only [show ¬ ((M * S.n : ℕ) : ℤ) < 0 by omega, le_rfl, ↓reduceIte, Int.toNat_natCast,
            Nat.sub_self, Nat.min_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, orbitAt_nat] at h0
          rw [show (S.P.i₀, radianLiftProj S.p_lift) = p_tor from rfl, hp_Mn M] at h0
          simp only [add_zero, Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          have htri := abs_sub_le (scaleResp A d ((scheduleMap A d)^[M * S.n] (S.P.i₀, radianLiftProj (S.w_lift M))))
            (scaleResp A d p_tor) (scaleResp A d S.z)
          dsimp only [C_R']; linarith only [htri, h0]
        · have h1 := hR_cmp M hM ((M * S.n + k : ℕ) : ℤ)
          have hge : ¬ ((M * S.n + k : ℕ) : ℤ) < 0 := by omega
          have hgt : ¬ ((M * S.n + k : ℕ) : ℤ) ≤ ((M * S.n : ℕ) : ℤ) := by omega
          have hsub : ((M * S.n + k : ℕ) : ℤ) - ((M * S.n : ℕ) : ℤ) = (k : ℤ) := by omega
          unfold refOrbit refDist at h1
          simp only [hge, hgt, ↓reduceIte, hsub, Int.toNat_natCast, orbitAt_nat] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hCR_le (Real.exp_nonneg _)))
  have hhyp := periodic_regular_trace_gt_two hn_pos hp_per hp_reg
  exact periodic_sum_scaleResp_ne_zero hγ hd hA hnot hn_pos S.hn_per hp_per hhyp hsum_zero

end SmallParameterStandardMap.Rigidity.R24
