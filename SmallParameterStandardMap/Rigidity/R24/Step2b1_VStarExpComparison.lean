module

public import SmallParameterStandardMap.Rigidity.R24.Step2a_ResponseComparison

@[expose] public section

/-!
# Track 5 (`R24`, Stage 2b1): Exponential Comparison of `scaleVStar` Along Inserted Orbits

Proves:
1. Distance/reference helpers `segDist_le_refDist_add_abs`, `refDist_same_region_half`,
   `inv_det2_unit_le_matNorm2_projMatS`, and `periodic_orbit_uniform_VStar_and_angle`.
2. `scaleVStar_exp_comparison_along_inserted`: uniform exponential comparison of `scaleVStar`
   along `UniformInsertedOrbitBounds S` via formula `(7)` and `U.hgreen`.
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

/-! ### 1. Segment/reference distance arithmetic & reference-orbit bounds -/

private lemma segDist_le_refDist_add_abs (M n : ℕ) (j m : ℤ) :
    segDist M n m ≤ refDist M n j + (j - m).natAbs := by
  unfold segDist refDist
  split_ifs <;> omega

private lemma refDist_same_region_half {M n : ℕ} {j l : ℤ}
    (h : 2 * (j - l).natAbs ≤ refDist M n j) :
    (j < 0 → l < 0 ∧ refDist M n j ≤ 2 * refDist M n l) ∧
    (0 ≤ j → j ≤ ((M * n : ℕ) : ℤ) → 0 ≤ l ∧ l ≤ ((M * n : ℕ) : ℤ) ∧ refDist M n j ≤ 2 * refDist M n l) ∧
    (((M * n : ℕ) : ℤ) < j → ((M * n : ℕ) : ℤ) < l ∧ refDist M n j ≤ 2 * refDist M n l) := by
  refine ⟨fun hj0 => ?_, fun hj0 hjM => ?_, fun hjM => ?_⟩
  · unfold refDist at h; simp only [hj0, ↓reduceIte] at h
    have hl0 : l < 0 := by omega
    refine ⟨hl0, ?_⟩
    unfold refDist; simp only [hj0, hl0, ↓reduceIte]; omega
  · unfold refDist at h; simp only [show ¬ j < 0 by omega, hjM, ↓reduceIte] at h
    have hl0 : 0 ≤ l := by omega
    have hlM : l ≤ ((M * n : ℕ) : ℤ) := by omega
    refine ⟨hl0, hlM, ?_⟩
    unfold refDist; simp only [show ¬ j < 0 by omega, hjM, show ¬ l < 0 by omega, hlM, ↓reduceIte]; omega
  · unfold refDist at h; simp only [show ¬ j < 0 by omega, show ¬ j ≤ ((M * n : ℕ) : ℤ) by omega, ↓reduceIte] at h
    have hlM : ((M * n : ℕ) : ℤ) < l := by omega
    refine ⟨hlM, ?_⟩
    unfold refDist
    simp only [show ¬ j < 0 by omega, show ¬ j ≤ ((M * n : ℕ) : ℤ) by omega,
      show ¬ l < 0 by omega, show ¬ l ≤ ((M * n : ℕ) : ℤ) by omega, ↓reduceIte]; omega

lemma inv_det2_unit_le_matNorm2_projMatS {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    |det2 (unitU A d z) (unitS A d z)|⁻¹ ≤ matNorm2 (projMatS A d z) := by
  have hu := (unitU_unitS_spec hz).1
  have hs := (unitU_unitS_spec hz).2.1
  have hsum_ge1 : ∀ v : ℝ × ℝ, norm2 v = 1 → 1 ≤ |v.1| + |v.2| := fun v hv => by
    have hsq : v.1 ^ 2 + v.2 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hv; rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this
      simpa [normSq2] using this
    have hge : 1 ≤ (|v.1| + |v.2|) ^ 2 := by
      have : (|v.1| + |v.2|) ^ 2 = v.1 ^ 2 + v.2 ^ 2 + 2 * (|v.1| * |v.2|) := by
        rw [add_sq, sq_abs, sq_abs]; ring
      rw [this, hsq]; nlinarith [mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]
    nlinarith [abs_nonneg v.1, abs_nonneg v.2]
  have hu_ge : 1 ≤ |(unitU A d z).1| + |(unitU A d z).2| := hsum_ge1 _ hu
  have hs_ge : 1 ≤ |(unitS A d z).1| + |(unitS A d z).2| := hsum_ge1 _ hs
  have hmat : matNorm2 (projMatS A d z) =
      |det2 (unitU A d z) (unitS A d z)|⁻¹ *
        ((|(unitU A d z).1| + |(unitU A d z).2|) * (|(unitS A d z).1| + |(unitS A d z).2|)) := by
    unfold matNorm2 projMatS projMatAlong
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      abs_mul, abs_inv, abs_neg]
    ring
  rw [hmat]
  have hprod : 1 ≤ (|(unitU A d z).1| + |(unitU A d z).2|) * (|(unitS A d z).1| + |(unitS A d z).2|) :=
    one_le_mul_of_one_le_of_one_le hu_ge hs_ge
  exact (le_mul_of_one_le_right (inv_nonneg.mpr (abs_nonneg _)) hprod)

lemma periodic_orbit_uniform_VStar_and_angle {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {n : ℕ} (hn : 0 < n) (hp_per : (scheduleMap A d)^[n] p = p) :
    ∃ B_p : ℝ, 0 < B_p ∧ ∀ k : ℤ,
      norm2 (scaleVStar A d (orbitAt A d p k)) ≤ B_p ∧
      |det2 (unitU A d (orbitAt A d p k)) (unitS A d (orbitAt A d p k))|⁻¹ ≤ B_p := by
  have horb_per : ∀ k : ℤ, orbitAt A d p k = (scheduleMap A d)^[(k % (n : ℤ)).toNat] p := fun k => by
    have hper_z : ∀ m : ℤ, orbitAt A d p (m + (n : ℤ)) = orbitAt A d p m := fun m => by
      rw [add_comm, orbitAt_add, show orbitAt A d p (n : ℤ) = (scheduleMap A d)^[n] p by simp [orbitAt], hp_per]
    have hper_mul : ∀ q r : ℤ, orbitAt A d p (r + q * (n : ℤ)) = orbitAt A d p r := fun q r => by
      induction q using Int.induction_on with
      | zero => simp
      | succ q ih =>
        rw [show r + ((q : ℤ) + 1) * (n : ℤ) = (r + (q : ℤ) * (n : ℤ)) + (n : ℤ) by ring, hper_z, ih]
      | pred q ih =>
        have h1 := hper_z (r + (-(q : ℤ) - 1) * (n : ℤ))
        rw [show r + (-(q : ℤ) - 1) * (n : ℤ) + (n : ℤ) = r + -(q : ℤ) * (n : ℤ) by ring] at h1
        exact h1.symm.trans ih
    have hdiv : k = k % (n : ℤ) + (k / (n : ℤ)) * (n : ℤ) := by
      have h1 := Int.emod_add_mul_ediv k (n : ℤ); linarith
    have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
    conv_lhs => rw [hdiv, hper_mul]
    simp only [orbitAt, hnn, ↓reduceIte]
  set B_p : ℝ := (∑ r ∈ Finset.range n,
      (norm2 (scaleVStar A d ((scheduleMap A d)^[r] p)) +
       |det2 (unitU A d ((scheduleMap A d)^[r] p)) (unitS A d ((scheduleMap A d)^[r] p))|⁻¹)) + 1
  have hBp_pos : 0 < B_p := by
    have hnn : 0 ≤ ∑ r ∈ Finset.range n,
        (norm2 (scaleVStar A d ((scheduleMap A d)^[r] p)) +
         |det2 (unitU A d ((scheduleMap A d)^[r] p)) (unitS A d ((scheduleMap A d)^[r] p))|⁻¹) :=
      Finset.sum_nonneg fun r _ => add_nonneg (norm2_nonneg' _) (inv_nonneg.mpr (abs_nonneg _))
    dsimp only [B_p]; linarith only [hnn]
  refine ⟨B_p, hBp_pos, fun k => ?_⟩
  have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
  have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn)
  have hr_lt : (k % (n : ℤ)).toNat < n := by omega
  have hsingle := Finset.single_le_sum
    (f := fun r => norm2 (scaleVStar A d ((scheduleMap A d)^[r] p)) +
      |det2 (unitU A d ((scheduleMap A d)^[r] p)) (unitS A d ((scheduleMap A d)^[r] p))|⁻¹)
    (fun r _ => add_nonneg (norm2_nonneg' _) (inv_nonneg.mpr (abs_nonneg _)))
    (Finset.mem_range.mpr hr_lt)
  rw [horb_per k]
  have h1 : 0 ≤ norm2 (scaleVStar A d ((scheduleMap A d)^[(k % (n : ℤ)).toNat] p)) := norm2_nonneg' _
  have h2 : 0 ≤ |det2 (unitU A d ((scheduleMap A d)^[(k % (n : ℤ)).toNat] p))
      (unitS A d ((scheduleMap A d)^[(k % (n : ℤ)).toNat] p))|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  exact ⟨by dsimp only [B_p]; linarith only [hsingle, h2], by dsimp only [B_p]; linarith only [hsingle, h1]⟩

/-! ### 2. Exponential comparison of `scaleVStar` and `scaleResp` along inserted orbits -/

lemma scaleVStar_exp_comparison_along_inserted {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} {S : RepeatedClosingSetup A d X N}
    (U : UniformInsertedOrbitBounds S) (hz_reg : S.z ∈ scheduleRegSet A d) :
    ∃ C_V c_V : ℝ, 0 < C_V ∧ 0 < c_V ∧
      ∀ M : ℕ, 1 ≤ M → ∀ j : ℤ,
        let w := (S.P.i₀, radianLiftProj (S.w_lift M))
        norm2 (scaleVStar A d (orbitAt A d w j) - scaleVStar A d (refOrbit S M j)) ≤
          C_V * Real.exp (-c_V * (refDist M S.n j : ℝ)) := by
  set p_tor := (S.P.i₀, radianLiftProj S.p_lift)
  have ⟨hp_per, hp_reg, _⟩ := periodic_saddle_regular S
  have hn_pos : 0 < S.n := Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos
  set ε : ℝ := min (U.η_G / 32) (S.β_sh / 16)
  have hε_pos : 0 < ε := lt_min (by have := U.hη_G; positivity) (by have := S.hβ_sh; positivity)
  have hε_le_green : ε ≤ U.η_G / 4 := (min_le_left _ _).trans (by linarith only [U.hη_G])
  obtain ⟨C_G, hCG_pos, hCG⟩ := U.hgreen ε hε_pos hε_le_green
  obtain ⟨C_zV, hCzV_pos, hCzV⟩ := scaleVStar_subexp_growth hz_reg ε hε_pos
  obtain ⟨B_p, hBp_pos, hBp⟩ := periodic_orbit_uniform_VStar_and_angle hn_pos hp_per
  set K_V := max C_zV B_p
  have hKV_pos : 0 < K_V := lt_of_lt_of_le hCzV_pos (le_max_left _ _)
  set B_A := |A| * scheduleMaxK d
  have hBA_nn : 0 ≤ B_A := by have := one_le_scheduleMaxK d; positivity
  set L_lip : ℝ := B_A * S.C_sh * (K_V + 1)
  set L_far : ℝ := 2 * (4 + B_A) * K_V + 2 * B_A
  have hLlip_nn : 0 ≤ L_lip := by have := S.hC_sh; positivity
  have hLfar_nn : 0 ≤ L_far := by positivity
  have hrate_h : 0 < U.η_G / 2 := half_pos U.hη_G
  have hsum_h : Summable (fun h : ℤ => Real.exp (-(U.η_G / 2) * |(h : ℝ)|)) :=
    summable_exp_neg_abs_int hrate_h
  set S_h := ∑' h : ℤ, Real.exp (-(U.η_G / 2) * |(h : ℝ)|)
  have hSh_nn : 0 ≤ S_h := tsum_nonneg fun _ => Real.exp_nonneg _
  set c_V : ℝ := min (U.η_G / 16) (S.β_sh / 4)
  have hcV_pos : 0 < c_V := lt_min (by have := U.hη_G; positivity) (by have := S.hβ_sh; positivity)
  set C_V : ℝ := 2 * C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * S_h + 1
  have hCV_pos : 0 < C_V := by positivity
  refine ⟨C_V, c_V, hCV_pos, hcV_pos, fun M hM j => ?_⟩
  intro w
  have hw_r : w ∈ scheduleRegSet A d := U.hw_reg M hM
  -- Choose the full reference base point `r₀` matching `refOrbit S M` on `j`'s region
  let r₀ : Fin d.period × RadianTorus :=
    if j < 0 then S.z
    else if j ≤ ((M * S.n : ℕ) : ℤ) then p_tor
    else orbitAt A d S.z (-((M * S.n : ℕ) : ℤ))
  have hr0_reg : r₀ ∈ scheduleRegSet A d := by
    dsimp only [r₀]; split_ifs
    · exact hz_reg
    · exact hp_reg
    · exact scheduleRegSet_orbitAt hz_reg _
  have hr_at_j : orbitAt A d r₀ j = refOrbit S M j := by
    dsimp only [r₀]; unfold refOrbit; split_ifs
    · rfl
    · rfl
    · rw [← orbitAt_add]; congr 1; ring
  have hr_V_bd : ∀ l : ℤ,
      norm2 (scaleVStar A d (orbitAt A d r₀ l)) ≤ K_V * Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - l : ℤ) : ℝ)|)) := fun l => by
    dsimp only [r₀]; split_ifs with hj0 hjM
    · have h1 := hCzV l
      have htri : |(l : ℝ)| ≤ (refDist M S.n j : ℝ) + |((j - l : ℤ) : ℝ)| := by
        unfold refDist; simp only [hj0, ↓reduceIte]
        have hjl : (l : ℝ) = (j : ℝ) + -((j - l : ℤ) : ℝ) := by push_cast; ring
        have hab := abs_add_le (j : ℝ) (-((j - l : ℤ) : ℝ))
        rw [← hjl, abs_neg, abs_of_neg (by exact_mod_cast hj0 : (j : ℝ) < 0)] at hab
        have htn : ((-j).toNat : ℝ) = -(j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -j)
        linarith only [hab, htn]
      exact h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by nlinarith only [hε_pos, htri])) (Real.exp_nonneg _) hKV_pos.le)
    · have h1 := (hBp l).1
      have hexp : 1 ≤ Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - l : ℤ) : ℝ)|)) :=
        Real.one_le_exp (mul_nonneg hε_pos.le (add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
      exact h1.trans ((le_max_right C_zV B_p).trans (le_mul_of_one_le_right hKV_pos.le hexp))
    · rw [← orbitAt_add]
      have h1 := hCzV (-((M * S.n : ℕ) : ℤ) + l)
      have htri : |((-((M * S.n : ℕ) : ℤ) + l : ℤ) : ℝ)| ≤ (refDist M S.n j : ℝ) + |((j - l : ℤ) : ℝ)| := by
        unfold refDist; simp only [hj0, hjM, ↓reduceIte]
        have heq : ((-((M * S.n : ℕ) : ℤ) + l : ℤ) : ℝ) = ((j - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ) + -((j - l : ℤ) : ℝ) := by
          push_cast; ring
        have hab := abs_add_le ((j - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ) (-((j - l : ℤ) : ℝ))
        rw [← heq, abs_neg] at hab
        have hpos : (0 : ℝ) ≤ ((j - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ j - ((M * S.n : ℕ) : ℤ) by omega)
        rw [abs_of_nonneg hpos] at hab
        have htn : ((j - ((M * S.n : ℕ) : ℤ)).toNat : ℝ) = ((j - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j - ((M * S.n : ℕ) : ℤ))
        linarith only [hab, htn]
      exact h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by nlinarith only [hε_pos, htri])) (Real.exp_nonneg _) hKV_pos.le)
  -- Define difference `D l` and forcing `f l` along `w`
  let D : ℤ → ℝ × ℝ := fun l => scaleVStar A d (orbitAt A d w l) - scaleVStar A d (orbitAt A d r₀ l)
  let f : ℤ → ℝ × ℝ := fun l =>
    matApp (scheduleDerivMat A d (orbitAt A d w l) - scheduleDerivMat A d (orbitAt A d r₀ l))
      (scaleVStar A d (orbitAt A d r₀ l)) +
    (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l))
  have hD_rec : ∀ l : ℤ, D (l + 1) = matApp (scheduleDerivMat A d (orbitAt A d w l)) (D l) + f l := fun l => by
    dsimp only [D, f]
    have hVw := scaleVStar_recurrence (scheduleRegSet_orbitAt hw_r l)
    have hVr := scaleVStar_recurrence (scheduleRegSet_orbitAt hr0_reg l)
    rw [show scheduleMap A d (orbitAt A d w l) = orbitAt A d w (l + 1) by rw [← orbitAt_add_one]] at hVw
    rw [show scheduleMap A d (orbitAt A d r₀ l) = orbitAt A d r₀ (l + 1) by rw [← orbitAt_add_one]] at hVr
    rw [hVw, hVr]; ext <;> simp [matApp, Matrix.sub_apply] <;> ring
  have hD_sub : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ l : ℤ, norm2 (D l) ≤ C * Real.exp (δ * |(l : ℝ)|) := fun δ hδ => by
    obtain ⟨C1, _, hC1⟩ := scaleVStar_subexp_growth hw_r δ hδ
    obtain ⟨C2, _, hC2⟩ := scaleVStar_subexp_growth hr0_reg δ hδ
    refine ⟨C1 + C2, fun l => ?_⟩
    dsimp only [D]
    have htri : norm2 (scaleVStar A d (orbitAt A d w l) - scaleVStar A d (orbitAt A d r₀ l)) ≤
        norm2 (scaleVStar A d (orbitAt A d w l)) + norm2 (scaleVStar A d (orbitAt A d r₀ l)) := by
      rw [sub_eq_add_neg]; refine (norm2_add_le' _ _).trans_eq ?_
      congr 1; have := norm2_smul' (-1 : ℝ) (scaleVStar A d (orbitAt A d r₀ l)); simpa using this
    linarith only [htri, hC1 l, hC2 l]
  have hf_sub : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ l : ℤ, norm2 (f l) ≤ C * Real.exp (δ * |(l : ℝ)|) := fun δ hδ => by
    obtain ⟨C2, _, hC2⟩ := scaleVStar_subexp_growth hr0_reg δ hδ
    refine ⟨2 * (4 + B_A) * C2 + 2 * B_A, fun l => ?_⟩
    dsimp only [f]
    have hm_bd : matNorm2 (scheduleDerivMat A d (orbitAt A d w l) - scheduleDerivMat A d (orbitAt A d r₀ l)) ≤ 2 * (4 + B_A) := by
      have h1 := matNorm2_sub_le (scheduleDerivMat A d (orbitAt A d w l)) (scheduleDerivMat A d (orbitAt A d r₀ l))
      linarith only [h1, matNorm2_scheduleDerivMat_le A d (orbitAt A d w l), matNorm2_scheduleDerivMat_le A d (orbitAt A d r₀ l)]
    have hb_bd : norm2 (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l)) ≤ 2 * B_A := by
      have htri : norm2 (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l)) ≤
          norm2 (scaleForcing A d (orbitAt A d w l)) + norm2 (scaleForcing A d (orbitAt A d r₀ l)) := by
        rw [sub_eq_add_neg]; refine (norm2_add_le' _ _).trans_eq ?_
        congr 1; have := norm2_smul' (-1 : ℝ) (scaleForcing A d (orbitAt A d r₀ l)); simpa using this
      linarith only [htri, norm2_scaleForcing_le A d (orbitAt A d w l), norm2_scaleForcing_le A d (orbitAt A d r₀ l)]
    have h1 := norm2_add_le'
      (matApp (scheduleDerivMat A d (orbitAt A d w l) - scheduleDerivMat A d (orbitAt A d r₀ l)) (scaleVStar A d (orbitAt A d r₀ l)))
      (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l))
    have h2 := (norm2_matApp_le _ _).trans (mul_le_mul hm_bd (hC2 l) (norm2_nonneg' _) (by positivity))
    have hexp : 1 ≤ Real.exp (δ * |(l : ℝ)|) := Real.one_le_exp (by positivity)
    have h3 : 2 * B_A ≤ 2 * B_A * Real.exp (δ * |(l : ℝ)|) := le_mul_of_one_le_right (by positivity) hexp
    linarith only [h1, h2, hb_bd, h3]
  obtain ⟨hsum_j, hDj_eq⟩ := subexp_forced_eq_tsum_green hw_r hf_sub hD_rec hD_sub j
  -- Bound each term `norm2 (matApp (G^w j (l + 1)) (f l))`
  have hterm : ∀ l : ℤ,
      norm2 (matApp (greenKernel A d w j (l + 1)) (f l)) ≤
        (C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * Real.exp (-c_V * (refDist M S.n j : ℝ))) *
          Real.exp (-(U.η_G / 2) * |((j - (l + 1) : ℤ) : ℝ)|) := fun l => by
    have hsd_l : (segDist M S.n (l + 1) : ℝ) ≤ (refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| := by
      have hnat := segDist_le_refDist_add_abs M S.n j (l + 1)
      have hcast : (segDist M S.n (l + 1) : ℝ) ≤ (refDist M S.n j : ℝ) + (((j - (l + 1)).natAbs : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [show (((j - (l + 1)).natAbs : ℕ) : ℝ) = |((j - (l + 1) : ℤ) : ℝ)| by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]] at hcast
    have hjl_tri : |((j - l : ℤ) : ℝ)| ≤ |((j - (l + 1) : ℤ) : ℝ)| + 1 := by
      have heq : ((j - l : ℤ) : ℝ) = ((j - (l + 1) : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [heq]; exact (abs_add_le _ _).trans_eq (by rw [abs_one])
    have hG_bd : matNorm2 (greenKernel A d w j (l + 1)) ≤
        C_G * Real.exp (-(U.η_G - ε) * |((j - (l + 1) : ℤ) : ℝ)| + ε * (refDist M S.n j : ℝ)) :=
      (hCG M hM j (l + 1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith only [hε_pos, hsd_l])) hCG_pos.le)
    have hfl_bound : norm2 (f l) ≤
        ((if 2 * (j - l).natAbs ≤ refDist M S.n j then L_lip * Real.exp (-(S.β_sh / 2) * (refDist M S.n j : ℝ))
          else L_far) * Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1))) := by
      have hVr_l : norm2 (scaleVStar A d (orbitAt A d r₀ l)) ≤
          K_V * Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1)) :=
        (hr_V_bd l).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hε_pos, hjl_tri])) hKV_pos.le)
      have hexp1 : 1 ≤ Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1)) :=
        Real.one_le_exp (mul_nonneg hε_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (refDist M S.n j), abs_nonneg ((j - (l + 1) : ℤ) : ℝ)]))
      split_ifs with hnear
      · have hreg := refDist_same_region_half hnear
        have hr_l_eq : orbitAt A d r₀ l = refOrbit S M l ∧ refDist M S.n j ≤ 2 * refDist M S.n l := by
          dsimp only [r₀]; unfold refOrbit
          by_cases hj0 : j < 0
          · obtain ⟨hl0, hrl⟩ := hreg.1 hj0; exact ⟨by simp only [hj0, hl0, ↓reduceIte], hrl⟩
          · by_cases hjM : j ≤ ((M * S.n : ℕ) : ℤ)
            · obtain ⟨hl0, hlM, hrl⟩ := hreg.2.1 (by omega) hjM
              exact ⟨by simp only [hj0, hjM, show ¬ l < 0 by omega, hlM, ↓reduceIte]; rfl, hrl⟩
            · obtain ⟨hlM, hrl⟩ := hreg.2.2 (by omega)
              refine ⟨?_, hrl⟩
              simp only [hj0, hjM, show ¬ l < 0 by omega, show ¬ l ≤ ((M * S.n : ℕ) : ℤ) by omega, ↓reduceIte]
              rw [← orbitAt_add]; congr 1; ring
        have hsh_l : (orbitAt A d w l).1 = (orbitAt A d r₀ l).1 := by
          rw [hr_l_eq.1]; exact (U.hshad M hM l).1
        have hdist_l : dist (orbitAt A d w l).2 (orbitAt A d r₀ l).2 ≤
            S.C_sh * Real.exp (-(S.β_sh / 2) * (refDist M S.n j : ℝ)) := by
          rw [hr_l_eq.1]
          refine (U.hshad M hM l).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) S.hC_sh.le)
          have hrl_r : (refDist M S.n j : ℝ) ≤ 2 * (refDist M S.n l : ℝ) := by exact_mod_cast hr_l_eq.2
          nlinarith only [S.hβ_sh, hrl_r]
        have hm_l := (matNorm2_scheduleDerivMat_sub_le A d hsh_l).trans (mul_le_mul_of_nonneg_left hdist_l hBA_nn)
        have hb_l := (norm2_scaleForcing_sub_le A d hsh_l).trans (mul_le_mul_of_nonneg_left hdist_l hBA_nn)
        have h1 := norm2_add_le' (matApp (scheduleDerivMat A d (orbitAt A d w l) - scheduleDerivMat A d (orbitAt A d r₀ l))
            (scaleVStar A d (orbitAt A d r₀ l))) (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l))
        have h2 := (norm2_matApp_le _ _).trans (mul_le_mul hm_l hVr_l (norm2_nonneg' _) (by have := S.hC_sh; positivity))
        have hb_l' : norm2 (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l)) ≤
            B_A * (S.C_sh * Real.exp (-(S.β_sh / 2) * (refDist M S.n j : ℝ))) *
              Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1)) :=
          hb_l.trans (le_mul_of_one_le_right (by have := S.hC_sh; positivity) hexp1)
        dsimp only [L_lip]
        have hcomb : B_A * (S.C_sh * Real.exp (-(S.β_sh / 2) * (refDist M S.n j : ℝ))) *
              (K_V * Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1))) +
            B_A * (S.C_sh * Real.exp (-(S.β_sh / 2) * (refDist M S.n j : ℝ))) *
              Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1)) =
            B_A * S.C_sh * (K_V + 1) * Real.exp (-(S.β_sh / 2) * (refDist M S.n j : ℝ)) *
              Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1)) := by ring
        linarith only [h1, h2, hb_l', hcomb]
      · have hm_bd : matNorm2 (scheduleDerivMat A d (orbitAt A d w l) - scheduleDerivMat A d (orbitAt A d r₀ l)) ≤ 2 * (4 + B_A) := by
          have h1 := matNorm2_sub_le (scheduleDerivMat A d (orbitAt A d w l)) (scheduleDerivMat A d (orbitAt A d r₀ l))
          linarith only [h1, matNorm2_scheduleDerivMat_le A d (orbitAt A d w l), matNorm2_scheduleDerivMat_le A d (orbitAt A d r₀ l)]
        have hb_bd : norm2 (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l)) ≤ 2 * B_A := by
          have htri : norm2 (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l)) ≤
              norm2 (scaleForcing A d (orbitAt A d w l)) + norm2 (scaleForcing A d (orbitAt A d r₀ l)) := by
            rw [sub_eq_add_neg]; refine (norm2_add_le' _ _).trans_eq ?_
            congr 1; have := norm2_smul' (-1 : ℝ) (scaleForcing A d (orbitAt A d r₀ l)); simpa using this
          linarith only [htri, norm2_scaleForcing_le A d (orbitAt A d w l), norm2_scaleForcing_le A d (orbitAt A d r₀ l)]
        have h1 := norm2_add_le'
          (matApp (scheduleDerivMat A d (orbitAt A d w l) - scheduleDerivMat A d (orbitAt A d r₀ l)) (scaleVStar A d (orbitAt A d r₀ l)))
          (scaleForcing A d (orbitAt A d w l) - scaleForcing A d (orbitAt A d r₀ l))
        have h2 := (norm2_matApp_le _ _).trans (mul_le_mul hm_bd hVr_l (norm2_nonneg' _) (by positivity))
        have hb_bd' := hb_bd.trans (le_mul_of_one_le_right (by positivity) hexp1)
        dsimp only [L_far]
        have hcomb : 2 * (4 + B_A) * (K_V * Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1))) +
            2 * B_A * Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1)) =
            (2 * (4 + B_A) * K_V + 2 * B_A) * Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1)) := by ring
        linarith only [h1, h2, hb_bd', hcomb]
    have hprod := (norm2_matApp_le (greenKernel A d w j (l + 1)) (f l)).trans
      (mul_le_mul hG_bd hfl_bound (norm2_nonneg' _) (by positivity))
    have hε_η : ε ≤ U.η_G / 32 := min_le_left _ _
    have hε_β : ε ≤ S.β_sh / 16 := min_le_right _ _
    have hcV_η : c_V ≤ U.η_G / 16 := min_le_left _ _
    have hcV_β : c_V ≤ S.β_sh / 4 := min_le_right _ _
    by_cases hnear : 2 * (j - l).natAbs ≤ refDist M S.n j
    · simp only [hnear, ↓reduceIte] at hprod
      have hL_le : L_lip ≤ L_lip + L_far * Real.exp (U.η_G / 2) := le_add_of_nonneg_right (by positivity)
      calc norm2 (matApp (greenKernel A d w j (l + 1)) (f l))
          ≤ (C_G * L_lip) * (Real.exp (-(U.η_G - ε) * |((j - (l + 1) : ℤ) : ℝ)| + ε * (refDist M S.n j : ℝ)) *
              Real.exp (-(S.β_sh / 2) * (refDist M S.n j : ℝ)) *
              Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1))) := by linarith only [hprod]
        _ = (C_G * L_lip) * Real.exp (-(U.η_G - 2 * ε) * |((j - (l + 1) : ℤ) : ℝ)| +
              (-(S.β_sh / 2) + 2 * ε) * (refDist M S.n j : ℝ) + ε) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ (C_G * (L_lip + L_far * Real.exp (U.η_G / 2))) *
              Real.exp ((2 * ε + -c_V * (refDist M S.n j : ℝ)) + -(U.η_G / 2) * |((j - (l + 1) : ℤ) : ℝ)|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_le hCG_pos.le) (Real.exp_le_exp.mpr
              (by nlinarith only [hε_pos, hε_η, hε_β, hcV_β, U.hη_G, S.hβ_sh,
                    Nat.cast_nonneg (α := ℝ) (refDist M S.n j), abs_nonneg ((j - (l + 1) : ℤ) : ℝ)]))
              (Real.exp_nonneg _) (by positivity)
        _ = (C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * Real.exp (-c_V * (refDist M S.n j : ℝ))) *
              Real.exp (-(U.η_G / 2) * |((j - (l + 1) : ℤ) : ℝ)|) := by rw [Real.exp_add, Real.exp_add]; ring
    · simp only [hnear, ↓reduceIte] at hprod
      have hfar_r : (refDist M S.n j : ℝ) ≤ 2 * |((j - (l + 1) : ℤ) : ℝ)| + 2 := by
        have hnat : refDist M S.n j ≤ 2 * (j - l).natAbs := by omega
        have h1 : (refDist M S.n j : ℝ) ≤ 2 * (((j - l).natAbs : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [show (((j - l).natAbs : ℕ) : ℝ) = |((j - l : ℤ) : ℝ)| by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]] at h1
        linarith only [h1, hjl_tri]
      have hL_le : L_far * Real.exp (U.η_G / 2) ≤ L_lip + L_far * Real.exp (U.η_G / 2) :=
        le_add_of_nonneg_left hLlip_nn
      calc norm2 (matApp (greenKernel A d w j (l + 1)) (f l))
          ≤ (C_G * L_far) * (Real.exp (-(U.η_G - ε) * |((j - (l + 1) : ℤ) : ℝ)| + ε * (refDist M S.n j : ℝ)) *
              Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1))) := by linarith only [hprod]
        _ = (C_G * (L_far * Real.exp (U.η_G / 2))) *
              Real.exp (-(U.η_G - 2 * ε) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * ε * (refDist M S.n j : ℝ) + ε - U.η_G / 2) := by
            have hexp_eq : Real.exp (-(U.η_G - ε) * |((j - (l + 1) : ℤ) : ℝ)| + ε * (refDist M S.n j : ℝ)) *
                Real.exp (ε * ((refDist M S.n j : ℝ) + |((j - (l + 1) : ℤ) : ℝ)| + 1)) =
                Real.exp (U.η_G / 2) * Real.exp (-(U.η_G - 2 * ε) * |((j - (l + 1) : ℤ) : ℝ)| +
                  2 * ε * (refDist M S.n j : ℝ) + ε - U.η_G / 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [hexp_eq]; ring
        _ ≤ (C_G * (L_lip + L_far * Real.exp (U.η_G / 2))) *
              Real.exp ((2 * ε + -c_V * (refDist M S.n j : ℝ)) + -(U.η_G / 2) * |((j - (l + 1) : ℤ) : ℝ)|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_le hCG_pos.le) (Real.exp_le_exp.mpr
              (by nlinarith only [hε_pos, hε_η, hcV_η, U.hη_G, hfar_r,
                    Nat.cast_nonneg (α := ℝ) (refDist M S.n j), abs_nonneg ((j - (l + 1) : ℤ) : ℝ)]))
              (Real.exp_nonneg _) (by positivity)
        _ = (C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * Real.exp (-c_V * (refDist M S.n j : ℝ))) *
              Real.exp (-(U.η_G / 2) * |((j - (l + 1) : ℤ) : ℝ)|) := by rw [Real.exp_add, Real.exp_add]; ring
  let e_sh : ℤ ≃ ℤ :=
    { toFun := fun l => j - (l + 1)
      invFun := fun h => j - h - 1
      left_inv := fun l => by ring
      right_inv := fun h => by ring }
  have hdom : Summable (fun l : ℤ =>
      (C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * Real.exp (-c_V * (refDist M S.n j : ℝ))) *
        Real.exp (-(U.η_G / 2) * |((j - (l + 1) : ℤ) : ℝ)|)) :=
    (e_sh.summable_iff.mpr hsum_h).mul_left _
  have hts_eq : (∑' l : ℤ, Real.exp (-(U.η_G / 2) * |((j - (l + 1) : ℤ) : ℝ)|)) = S_h :=
    e_sh.tsum_eq (fun h => Real.exp (-(U.η_G / 2) * |(h : ℝ)|))
  have hsum_le : ∑' l : ℤ, norm2 (matApp (greenKernel A d w j (l + 1)) (f l)) ≤
      (C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * S_h) * Real.exp (-c_V * (refDist M S.n j : ℝ)) := by
    calc ∑' l : ℤ, norm2 (matApp (greenKernel A d w j (l + 1)) (f l))
        ≤ ∑' l : ℤ, (C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) *
            Real.exp (-c_V * (refDist M S.n j : ℝ))) * Real.exp (-(U.η_G / 2) * |((j - (l + 1) : ℤ) : ℝ)|) :=
          hsum_j.tsum_le_tsum hterm hdom
      _ = (C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * Real.exp (-c_V * (refDist M S.n j : ℝ))) * S_h := by
          rw [tsum_mul_left, hts_eq]
      _ = (C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * S_h) * Real.exp (-c_V * (refDist M S.n j : ℝ)) := by ring
  have hDj' : scaleVStar A d (orbitAt A d w j) - scaleVStar A d (refOrbit S M j) = D j := by
    dsimp only [D]; rw [hr_at_j]
  rw [hDj', hDj_eq]
  have h2l : 2 * ∑' l : ℤ, norm2 (matApp (greenKernel A d w j (l + 1)) (f l)) ≤
      (2 * C_G * (L_lip + L_far * Real.exp (U.η_G / 2)) * Real.exp (2 * ε) * S_h) * Real.exp (-c_V * (refDist M S.n j : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsum_le zero_le_two; linarith only [this]
  exact (norm2_tsum_pair_le hsum_j).trans
    (h2l.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)))


end SmallParameterStandardMap.Rigidity.R24
