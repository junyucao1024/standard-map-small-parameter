module

public import SmallParameterStandardMap.Rigidity.R09.Step3a3b_ShearJetLip

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a3c1): Uniform `B₀(j)` Jet Bounds & Reference-Orbit Helpers
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24

/-! ### 1. Segment/reference distance & reference-orbit shift lemmas -/

lemma segDist_le_refDist (M n : ℕ) (j : ℤ) : segDist M n j ≤ refDist M n j := by
  unfold segDist refDist; split_ifs <;> omega

lemma segDist_add_nat_le (M n : ℕ) (j : ℤ) (k : ℕ) :
    segDist M n (j + (k : ℤ)) ≤ segDist M n j + k := by
  unfold segDist; split_ifs <;> omega

lemma refOrbit_orbitAt_eq_of_le_half {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N)
    (M : ℕ) (j : ℤ) (k : ℕ) (hk : 2 * k ≤ refDist M S.n j) :
    orbitAt A d (refOrbit S M j) (k : ℤ) = refOrbit S M (j + (k : ℤ)) ∧
    refDist M S.n j ≤ 2 * refDist M S.n (j + (k : ℤ)) := by
  unfold refDist at hk
  by_cases hj0 : j < 0
  · simp only [hj0, ↓reduceIte] at hk
    have hjk0 : j + (k : ℤ) < 0 := by omega
    constructor
    · unfold refOrbit; simp only [hj0, hjk0, ↓reduceIte]; rw [← orbitAt_add]
    · unfold refDist; simp only [hj0, hjk0, ↓reduceIte]; omega
  · by_cases hjM : j ≤ ((M * S.n : ℕ) : ℤ)
    · simp only [hj0, hjM, ↓reduceIte] at hk
      have hjk0 : ¬ j + (k : ℤ) < 0 := by omega
      have hjkM : j + (k : ℤ) ≤ ((M * S.n : ℕ) : ℤ) := by omega
      constructor
      · unfold refOrbit; simp only [hj0, hjM, hjk0, hjkM, ↓reduceIte]; rw [← orbitAt_add]
      · unfold refDist; simp only [hj0, hjM, hjk0, hjkM, ↓reduceIte]; omega
    · simp only [hj0, hjM, ↓reduceIte] at hk
      have hjk0 : ¬ j + (k : ℤ) < 0 := by omega
      have hjkM : ¬ j + (k : ℤ) ≤ ((M * S.n : ℕ) : ℤ) := by omega
      constructor
      · unfold refOrbit; simp only [hj0, hjM, hjk0, hjkM, ↓reduceIte]
        rw [← orbitAt_add]; congr 1; ring
      · unfold refDist; simp only [hj0, hjM, hjk0, hjkM, ↓reduceIte]; omega

lemma greenKernel_contraction_all_int {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {C_G η_G ε_G : ℝ} (hCG : ∀ j l : ℤ, matNorm2 (greenKernel A d z j l) ≤
      C_G * Real.exp (-η_G * |((j - l : ℤ) : ℝ)| + ε_G * |(l : ℝ)|)) :
    (∀ m : ℤ, |det2 (unitU A d (orbitAt A d z m)) (unitS A d (orbitAt A d z m))|⁻¹ ≤
      C_G * Real.exp (ε_G * |(m : ℝ)|)) ∧
    (∀ l k : ℤ, l ≤ k →
      norm2 (matApp (cocycleStep A d z l k) (unitS A d (orbitAt A d z l))) ≤
        C_G * Real.exp (-η_G * ((k - l : ℤ) : ℝ) + ε_G * |(l : ℝ)|)) := by
  constructor
  · intro m
    have h1 := hCG m m
    simp only [sub_self, Int.cast_zero, abs_zero, mul_zero, zero_add] at h1
    have hgk : greenKernel A d z m m = projMatS A d (orbitAt A d z m) := by
      simp [greenKernel, cocycleStep_self]
    rw [hgk] at h1
    exact (inv_det2_unit_le_matNorm2_projMatS (scheduleRegSet_orbitAt hz m)).trans h1
  · intro l k hlk
    have h1 := hCG k l
    have hdiff_nn : (0 : ℝ) ≤ ((k - l : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hlk
    rw [abs_of_nonneg hdiff_nn] at h1
    have hgk : greenKernel A d z k l = cocycleStep A d z l k * projMatS A d (orbitAt A d z l) := by
      unfold greenKernel; simp only [hlk, ↓reduceIte]
    have hreg_l := scheduleRegSet_orbitAt hz l
    have hfix : matApp (greenKernel A d z k l) (unitS A d (orbitAt A d z l)) =
        matApp (cocycleStep A d z l k) (unitS A d (orbitAt A d z l)) := by
      rw [hgk, matApp_mul_eq']
      congr 1; exact projMatAlong_self (unitU_unitS_spec hreg_l).2.2.1
    rw [← hfix]
    have hnorm := norm2_matApp_le (greenKernel A d z k l) (unitS A d (orbitAt A d z l))
    rw [(unitU_unitS_spec hreg_l).2.1, mul_one] at hnorm
    exact hnorm.trans h1

lemma uniform_jet_bounds_along_inserted {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} {S : RepeatedClosingSetup A d X N}
    (U : UniformInsertedOrbitBounds S) (hz_reg : S.z ∈ scheduleRegSet A d) :
    ∃ η : ℝ, 0 < η ∧ η ≤ U.η_G ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ η / 4 →
        ∃ K₀ : ℝ, 1 ≤ K₀ ∧
          ∀ M : ℕ, 1 ≤ M → ∀ j : ℤ,
            let w := (S.P.i₀, radianLiftProj (S.w_lift M))
            let B₀ := K₀ * Real.exp (ε * (refDist M S.n j : ℝ))
            (orbitAt A d w j ∈ scheduleRegSet A d ∧
              (∀ k : ℕ, |det2 (unitU A d (orbitAt A d (orbitAt A d w j) (k : ℤ)))
                  (unitS A d (orbitAt A d (orbitAt A d w j) (k : ℤ)))|⁻¹ ≤ B₀ * Real.exp (ε * (k : ℝ))) ∧
              (∀ l k : ℕ, l ≤ k →
                norm2 (matApp (cocycleStep A d (orbitAt A d w j) (l : ℤ) (k : ℤ))
                  (unitS A d (orbitAt A d (orbitAt A d w j) (l : ℤ)))) ≤
                  B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ)))) ∧
            (refOrbit S M j ∈ scheduleRegSet A d ∧
              (∀ k : ℕ, |det2 (unitU A d (orbitAt A d (refOrbit S M j) (k : ℤ)))
                  (unitS A d (orbitAt A d (refOrbit S M j) (k : ℤ)))|⁻¹ ≤ B₀ * Real.exp (ε * (k : ℝ))) ∧
              (∀ l k : ℕ, l ≤ k →
                norm2 (matApp (cocycleStep A d (refOrbit S M j) (l : ℤ) (k : ℤ))
                  (unitS A d (orbitAt A d (refOrbit S M j) (l : ℤ)))) ≤
                  B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ)))) := by
  set p_tor := (S.P.i₀, radianLiftProj S.p_lift)
  have ⟨hp_per, hp_reg, _⟩ := periodic_saddle_regular S
  have hn_pos : 0 < S.n := Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos
  obtain ⟨hχz_pos, hGz⟩ := pointwise_greenKernel_bound hz_reg
  obtain ⟨hχp_pos, hGp⟩ := pointwise_greenKernel_bound hp_reg
  set χ_z := Classical.choose (unitU_unitS_spec hz_reg).2.2.2
  set χ_p := Classical.choose (unitU_unitS_spec hp_reg).2.2.2
  set η : ℝ := min U.η_G (min (χ_z / 4) (χ_p / 4))
  have hη_pos : 0 < η := lt_min U.hη_G (lt_min (by positivity) (by positivity))
  refine ⟨η, hη_pos, min_le_left _ _, fun ε hε hεη => ?_⟩
  have hε_w : ε ≤ U.η_G / 4 := hεη.trans (by have := min_le_left U.η_G (min (χ_z / 4) (χ_p / 4)); linarith only [this])
  obtain ⟨C_w, hCw_pos, hCw⟩ := U.hcon ε hε hε_w
  have hε_z : ε / 2 ≤ χ_z / 4 := by
    have : η ≤ χ_z / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, hεη, hε]
  have hε_p : ε / 2 ≤ χ_p / 4 := by
    have : η ≤ χ_p / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith only [this, hεη, hε]
  obtain ⟨C_z, hCz_pos, hCz_G⟩ := hGz (ε / 2) (by positivity) hε_z
  obtain ⟨C_p, hCp_pos, hCp_G⟩ := hGp (ε / 2) (by positivity) hε_p
  have hCz := greenKernel_contraction_all_int hz_reg (C_G := C_z) (η_G := χ_z - ε / 2) (ε_G := ε)
    (fun j l => by convert hCz_G j l using 3; ring)
  have hCp := greenKernel_contraction_all_int hp_reg (C_G := C_p) (η_G := χ_p - ε / 2) (ε_G := ε)
    (fun j l => by convert hCp_G j l using 3; ring)
  set K₀ : ℝ := max 1 (max C_w (max C_z (C_p * Real.exp (ε * (S.n : ℝ)))))
  have hK0_ge1 : 1 ≤ K₀ := le_max_left _ _
  have hCw_le : C_w ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hCz_le : C_z ≤ K₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCp_le : C_p * Real.exp (ε * (S.n : ℝ)) ≤ K₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h2η_z : 2 * η ≤ χ_z - ε / 2 := by
    have : η ≤ χ_z / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, hεη, hη_pos]
  have h2η_p : 2 * η ≤ χ_p - ε / 2 := by
    have : η ≤ χ_p / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith only [this, hεη, hη_pos]
  have h2η_w : 2 * η ≤ 2 * U.η_G := by have := min_le_left U.η_G (min (χ_z / 4) (χ_p / 4)); linarith only [this]
  have horb_p_per : ∀ m q : ℤ, orbitAt A d p_tor (m + q * (S.n : ℤ)) = orbitAt A d p_tor m := fun m q => by
    have hper1 : ∀ r : ℤ, orbitAt A d p_tor (r + (S.n : ℤ)) = orbitAt A d p_tor r := fun r => by
      rw [add_comm, orbitAt_add, show orbitAt A d p_tor (S.n : ℤ) = (scheduleMap A d)^[S.n] p_tor by simp [orbitAt], hp_per]
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih => rw [show m + ((q : ℤ) + 1) * (S.n : ℤ) = (m + (q : ℤ) * (S.n : ℤ)) + (S.n : ℤ) by ring, hper1, ih]
    | pred q ih =>
      have h1 := hper1 (m + (-(q : ℤ) - 1) * (S.n : ℤ))
      rw [show m + (-(q : ℤ) - 1) * (S.n : ℤ) + (S.n : ℤ) = m + -(q : ℤ) * (S.n : ℤ) by ring] at h1
      exact h1.symm.trans ih
  refine ⟨K₀, hK0_ge1, fun M hM j => ?_⟩
  set w := (S.P.i₀, radianLiftProj (S.w_lift M))
  set B₀ := K₀ * Real.exp (ε * (refDist M S.n j : ℝ))
  have hw_reg_M := U.hw_reg M hM
  obtain ⟨hang_w, hcon_w, _⟩ := hCw M hM
  constructor
  · refine ⟨scheduleRegSet_orbitAt hw_reg_M j, fun k => ?_, fun l k hlk => ?_⟩
    · rw [← orbitAt_add]
      refine (hang_w (j + (k : ℤ))).trans ?_
      have hsd : (segDist M S.n (j + (k : ℤ)) : ℝ) ≤ (refDist M S.n j : ℝ) + (k : ℝ) := by
        exact_mod_cast (segDist_add_nat_le M S.n j k).trans (Nat.add_le_add_right (segDist_le_refDist M S.n j) k)
      calc C_w * Real.exp (ε * (segDist M S.n (j + (k : ℤ)) : ℝ))
          ≤ K₀ * Real.exp (ε * ((refDist M S.n j : ℝ) + (k : ℝ))) :=
            mul_le_mul hCw_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsd hε.le)) (Real.exp_nonneg _) (by linarith only [hK0_ge1])
        _ = B₀ * Real.exp (ε * (k : ℝ)) := by dsimp only [B₀]; rw [mul_add, Real.exp_add]; ring
    · rw [← orbitAt_add, cocycleStep_shift]
      refine (hcon_w (j + (l : ℤ)) (j + (k : ℤ)) (by omega)).trans ?_
      have hsd : (segDist M S.n (j + (l : ℤ)) : ℝ) ≤ (refDist M S.n j : ℝ) + (l : ℝ) := by
        exact_mod_cast (segDist_add_nat_le M S.n j l).trans (Nat.add_le_add_right (segDist_le_refDist M S.n j) l)
      have hdiff : ((j + (k : ℤ) - (j + (l : ℤ)) : ℤ) : ℝ) = ((k - l : ℕ) : ℝ) := by
        rw [show j + (k : ℤ) - (j + (l : ℤ)) = ((k - l : ℕ) : ℤ) by omega]; norm_cast
      rw [hdiff]
      calc C_w * Real.exp (-(2 * U.η_G) * ((k - l : ℕ) : ℝ) + ε * (segDist M S.n (j + (l : ℤ)) : ℝ))
          ≤ K₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * ((refDist M S.n j : ℝ) + (l : ℝ))) := by
            refine mul_le_mul hCw_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith only [hK0_ge1])
            nlinarith only [h2η_w, hsd, hε, Nat.cast_nonneg (α := ℝ) (k - l)]
        _ = B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ)) := by
            dsimp only [B₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · -- Reference orbit `refOrbit S M j`: 3 cases (`j < 0`, `0 ≤ j ≤ M * S.n`, `j > M * S.n`).
    by_cases hj0 : j < 0
    · have href : refOrbit S M j = orbitAt A d S.z j := by unfold refOrbit; simp only [hj0, ↓reduceIte]
      have hrd : (refDist M S.n j : ℝ) = |(j : ℝ)| := by
        unfold refDist; simp only [hj0, ↓reduceIte]
        rw [abs_of_neg (by exact_mod_cast hj0 : (j : ℝ) < 0)]; exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -j))
      rw [href]
      refine ⟨scheduleRegSet_orbitAt hz_reg j, fun k => ?_, fun l k hlk => ?_⟩
      · rw [← orbitAt_add]
        refine (hCz.1 (j + (k : ℤ))).trans ?_
        have habs : |((j + (k : ℤ) : ℤ) : ℝ)| ≤ (refDist M S.n j : ℝ) + (k : ℝ) := by
          rw [hrd, Int.cast_add, Int.cast_natCast]
          linarith only [abs_add_le (j : ℝ) (k : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        calc C_z * Real.exp (ε * |((j + (k : ℤ) : ℤ) : ℝ)|)
            ≤ K₀ * Real.exp (ε * ((refDist M S.n j : ℝ) + (k : ℝ))) :=
              mul_le_mul hCz_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hε.le)) (Real.exp_nonneg _) (by linarith only [hK0_ge1])
          _ = B₀ * Real.exp (ε * (k : ℝ)) := by dsimp only [B₀]; rw [mul_add, Real.exp_add]; ring
      · rw [← orbitAt_add, cocycleStep_shift]
        refine (hCz.2 (j + (l : ℤ)) (j + (k : ℤ)) (by omega)).trans ?_
        have habs : |((j + (l : ℤ) : ℤ) : ℝ)| ≤ (refDist M S.n j : ℝ) + (l : ℝ) := by
          rw [hrd, Int.cast_add, Int.cast_natCast]
          linarith only [abs_add_le (j : ℝ) (l : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)]
        have hdiff : ((j + (k : ℤ) - (j + (l : ℤ)) : ℤ) : ℝ) = ((k - l : ℕ) : ℝ) := by
          rw [show j + (k : ℤ) - (j + (l : ℤ)) = ((k - l : ℕ) : ℤ) by omega]; norm_cast
        rw [hdiff]
        calc C_z * Real.exp (-(χ_z - ε / 2) * ((k - l : ℕ) : ℝ) + ε * |((j + (l : ℤ) : ℤ) : ℝ)|)
            ≤ K₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * ((refDist M S.n j : ℝ) + (l : ℝ))) := by
              refine mul_le_mul hCz_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith only [hK0_ge1])
              nlinarith only [h2η_z, habs, hε, Nat.cast_nonneg (α := ℝ) (k - l)]
          _ = B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ)) := by
              dsimp only [B₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · by_cases hjM : j ≤ ((M * S.n : ℕ) : ℤ)
      · have href : refOrbit S M j = orbitAt A d p_tor j := by unfold refOrbit; simp only [hj0, hjM, ↓reduceIte]; rfl
        rw [href]
        refine ⟨scheduleRegSet_orbitAt hp_reg j, fun k => ?_, fun l k hlk => ?_⟩
        · rw [← orbitAt_add]
          set m := j + (k : ℤ)
          set r := m % (S.n : ℤ)
          have hm_eq : orbitAt A d p_tor m = orbitAt A d p_tor r := by
            have hdiv : m = r + (m / (S.n : ℤ)) * (S.n : ℤ) := by
              have := Int.emod_add_mul_ediv m (S.n : ℤ); dsimp only [r]; linarith
            conv_lhs => rw [hdiv, horb_p_per]
          have hr_abs : |(r : ℝ)| ≤ (S.n : ℝ) := by
            have h1 : 0 ≤ r := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hn_pos.ne')
            have h2 : r < (S.n : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hn_pos)
            rw [abs_of_nonneg (by exact_mod_cast h1)]; exact_mod_cast h2.le
          rw [hm_eq]
          refine (hCp.1 r).trans ?_
          have hexp : C_p * Real.exp (ε * |(r : ℝ)|) ≤ C_p * Real.exp (ε * (S.n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_abs hε.le)) hCp_pos.le
          have hge1 : 1 ≤ Real.exp (ε * (refDist M S.n j : ℝ)) * Real.exp (ε * (k : ℝ)) :=
            one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity))
          exact (hexp.trans hCp_le).trans ((le_mul_of_one_le_right (by linarith only [hK0_ge1]) hge1).trans_eq
            (by dsimp only [B₀]; ring))
        · rw [← orbitAt_add, cocycleStep_shift]
          set m := j + (l : ℤ)
          set q := m / (S.n : ℤ)
          set r := m % (S.n : ℤ)
          have hshift : orbitAt A d p_tor m = orbitAt A d p_tor r ∧
              cocycleStep A d p_tor m (j + (k : ℤ)) = cocycleStep A d p_tor r (r + ((k - l : ℕ) : ℤ)) := by
            have hdiv : m = r + q * (S.n : ℤ) := by
              have := Int.emod_add_mul_ediv m (S.n : ℤ); dsimp only [r, q]; linarith
            have horb_m : orbitAt A d p_tor m = orbitAt A d p_tor r := by conv_lhs => rw [hdiv, horb_p_per]
            refine ⟨horb_m, ?_⟩
            have hstep_eq : cocycleStep A d (orbitAt A d p_tor m) 0 ((k - l : ℕ) : ℤ) =
                cocycleStep A d (orbitAt A d p_tor r) 0 ((k - l : ℕ) : ℤ) := by rw [horb_m]
            rw [cocycleStep_shift, cocycleStep_shift, add_zero, add_zero] at hstep_eq
            rwa [show m + ((k - l : ℕ) : ℤ) = j + (k : ℤ) by dsimp only [m]; omega] at hstep_eq
          rw [hshift.1, hshift.2]
          refine (hCp.2 r (r + ((k - l : ℕ) : ℤ)) (by omega)).trans ?_
          have hr_abs : |(r : ℝ)| ≤ (S.n : ℝ) := by
            have h1 : 0 ≤ r := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hn_pos.ne')
            have h2 : r < (S.n : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hn_pos)
            rw [abs_of_nonneg (by exact_mod_cast h1)]; exact_mod_cast h2.le
          have hdiff : ((r + ((k - l : ℕ) : ℤ) - r : ℤ) : ℝ) = ((k - l : ℕ) : ℝ) := by rw [add_sub_cancel_left]; norm_cast
          rw [hdiff]
          calc C_p * Real.exp (-(χ_p - ε / 2) * ((k - l : ℕ) : ℝ) + ε * |(r : ℝ)|)
              = (C_p * Real.exp (ε * |(r : ℝ)|)) * Real.exp (-(χ_p - ε / 2) * ((k - l : ℕ) : ℝ)) := by rw [Real.exp_add]; ring
            _ ≤ (C_p * Real.exp (ε * (S.n : ℝ))) * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * ((refDist M S.n j : ℝ) + (l : ℝ))) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_abs hε.le)) hCp_pos.le)
                  (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
                nlinarith only [h2η_p, hε, Nat.cast_nonneg (α := ℝ) (k - l), Nat.cast_nonneg (α := ℝ) (refDist M S.n j), Nat.cast_nonneg (α := ℝ) l]
            _ ≤ K₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * ((refDist M S.n j : ℝ) + (l : ℝ))) :=
                mul_le_mul_of_nonneg_right hCp_le (Real.exp_nonneg _)
            _ = B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ)) := by
                dsimp only [B₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · have href : refOrbit S M j = orbitAt A d S.z (j - ((M * S.n : ℕ) : ℤ)) := by
          unfold refOrbit; simp only [hj0, hjM, ↓reduceIte]
        set j' := j - ((M * S.n : ℕ) : ℤ)
        have hrd : (refDist M S.n j : ℝ) = |(j' : ℝ)| := by
          unfold refDist; simp only [hj0, hjM, ↓reduceIte]
          have hpos : (0 : ℝ) ≤ (j' : ℝ) := by dsimp only [j']; exact_mod_cast (show 0 ≤ j - ((M * S.n : ℕ) : ℤ) by omega)
          rw [abs_of_nonneg hpos]; exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ j - ((M * S.n : ℕ) : ℤ) by omega))
        rw [href]
        refine ⟨scheduleRegSet_orbitAt hz_reg j', fun k => ?_, fun l k hlk => ?_⟩
        · rw [← orbitAt_add]
          refine (hCz.1 (j' + (k : ℤ))).trans ?_
          have habs : |((j' + (k : ℤ) : ℤ) : ℝ)| ≤ (refDist M S.n j : ℝ) + (k : ℝ) := by
            rw [hrd, Int.cast_add, Int.cast_natCast]
            linarith only [abs_add_le (j' : ℝ) (k : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
          calc C_z * Real.exp (ε * |((j' + (k : ℤ) : ℤ) : ℝ)|)
              ≤ K₀ * Real.exp (ε * ((refDist M S.n j : ℝ) + (k : ℝ))) :=
                mul_le_mul hCz_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hε.le)) (Real.exp_nonneg _) (by linarith only [hK0_ge1])
            _ = B₀ * Real.exp (ε * (k : ℝ)) := by dsimp only [B₀]; rw [mul_add, Real.exp_add]; ring
        · rw [← orbitAt_add, cocycleStep_shift]
          refine (hCz.2 (j' + (l : ℤ)) (j' + (k : ℤ)) (by omega)).trans ?_
          have habs : |((j' + (l : ℤ) : ℤ) : ℝ)| ≤ (refDist M S.n j : ℝ) + (l : ℝ) := by
            rw [hrd, Int.cast_add, Int.cast_natCast]
            linarith only [abs_add_le (j' : ℝ) (l : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)]
          have hdiff : ((j' + (k : ℤ) - (j' + (l : ℤ)) : ℤ) : ℝ) = ((k - l : ℕ) : ℝ) := by
            rw [show j' + (k : ℤ) - (j' + (l : ℤ)) = ((k - l : ℕ) : ℤ) by omega]; norm_cast
          rw [hdiff]
          calc C_z * Real.exp (-(χ_z - ε / 2) * ((k - l : ℕ) : ℝ) + ε * |((j' + (l : ℤ) : ℤ) : ℝ)|)
              ≤ K₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * ((refDist M S.n j : ℝ) + (l : ℝ))) := by
                refine mul_le_mul hCz_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith only [hK0_ge1])
                nlinarith only [h2η_z, habs, hε, Nat.cast_nonneg (α := ℝ) (k - l)]
            _ = B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ)) := by
                dsimp only [B₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### 2. Head/tail `tsum` splitting helper for `ℝ × ℝ` -/

lemma norm2_neg_tsum_pair_sub_le {f g : ℕ → ℝ × ℝ}
    (hf : Summable (fun k => norm2 (f k))) (hg : Summable (fun k => norm2 (g k))) (N : ℕ) :
    norm2 ((-(∑' k, (f k).1), -(∑' k, (f k).2)) - (-(∑' k, (g k).1), -(∑' k, (g k).2))) ≤
      2 * (∑ k ∈ Finset.range N, norm2 (f k - g k)) +
      2 * (∑' k : ℕ, (norm2 (f (k + N)) + norm2 (g (k + N)))) := by
  have h1 : Summable (fun k => norm2 (f k - g k)) :=
    (hf.add hg).of_nonneg_of_le (fun _ => norm2_nonneg' _) fun k => by
      simpa only [sub_eq_add_neg, norm2_neg] using norm2_add_le (f k) (-g k)
  have hf1 : Summable (fun k => (f k).1) := Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f k).2]))
  have hf2 : Summable (fun k => (f k).2) := Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f k).1]))
  have hg1 : Summable (fun k => (g k).1) := Summable.of_norm (hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g k).2]))
  have hg2 : Summable (fun k => (g k).2) := Summable.of_norm (hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g k).1]))
  have hsub_eq : (-(∑' k, (f k).1), -(∑' k, (f k).2)) - (-(∑' k, (g k).1), -(∑' k, (g k).2)) =
      -(∑' k, (f k - g k).1, ∑' k, (f k - g k).2) := by
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    · rw [hf1.tsum_sub hg1]; ring
    · rw [hf2.tsum_sub hg2]; ring
  rw [hsub_eq, norm2_neg]
  have htsum_pair : norm2 (∑' k, (f k - g k).1, ∑' k, (f k - g k).2) ≤ 2 * ∑' k, norm2 (f k - g k) := by
    have hs1 : Summable (fun k => (f k - g k).1) := hf1.sub hg1
    have hs2 : Summable (fun k => (f k - g k).2) := hf2.sub hg2
    have hb1 : |∑' k, (f k - g k).1| ≤ ∑' k, norm2 (f k - g k) :=
      (norm_tsum_le_tsum_norm hs1.norm).trans (hs1.norm.tsum_le_tsum (fun k => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f k - g k).2])) h1)
    have hb2 : |∑' k, (f k - g k).2| ≤ ∑' k, norm2 (f k - g k) :=
      (norm_tsum_le_tsum_norm hs2.norm).trans (hs2.norm.tsum_le_tsum (fun k => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f k - g k).1])) h1)
    have hnn : 0 ≤ ∑' k, norm2 (f k - g k) := tsum_nonneg fun _ => norm2_nonneg' _
    conv_rhs => rw [← Real.sqrt_sq (by linarith only [hnn] : 0 ≤ 2 * ∑' k, norm2 (f k - g k))]
    have q1 : (∑' k, (f k - g k).1) ^ 2 ≤ (∑' k, norm2 (f k - g k)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
    have q2 : (∑' k, (f k - g k).2) ^ 2 ≤ (∑' k, norm2 (f k - g k)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb2 2
    exact Real.sqrt_le_sqrt (by unfold normSq2; dsimp only; nlinarith only [q1, q2, hnn])
  refine htsum_pair.trans ?_
  rw [← h1.sum_add_tsum_nat_add N]
  have htail : ∑' k : ℕ, norm2 (f (k + N) - g (k + N)) ≤ ∑' k : ℕ, (norm2 (f (k + N)) + norm2 (g (k + N))) := by
    refine ((summable_nat_add_iff N).mpr h1).tsum_le_tsum (fun k => ?_)
      (((summable_nat_add_iff N).mpr hf).add ((summable_nat_add_iff N).mpr hg))
    simpa only [sub_eq_add_neg, norm2_neg] using norm2_add_le (f (k + N)) (-g (k + N))
  linarith only [htail]

lemma tsum_exp_tail_le {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∑' k : ℕ, Real.exp (-r * ((k + N : ℕ) : ℝ)) = Real.exp (-r * (N : ℝ)) / (1 - Real.exp (-r)) := by
  have heq : (fun k : ℕ => Real.exp (-r * ((k + N : ℕ) : ℝ))) =
      fun k => Real.exp (-r * (N : ℝ)) * (Real.exp (-r)) ^ k := funext fun k => by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith)), div_eq_mul_inv]

/-! ### 3. Exponential comparison of `jetQuadCoeff` and `jetCubCoeff` along inserted orbits -/


end SmallParameterStandardMap.Rigidity.R09
