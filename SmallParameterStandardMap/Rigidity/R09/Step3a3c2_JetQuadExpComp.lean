module

public import SmallParameterStandardMap.Rigidity.R09.Step3a3c1_UniformJetBounds

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a3c2): Exponential Comparison of `jetQuadCoeff` Along Inserted Orbits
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

lemma jetQuadCoeff_exp_comparison_along_inserted {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} {S : RepeatedClosingSetup A d X N}
    (U : UniformInsertedOrbitBounds S) (hz_reg : S.z ∈ scheduleRegSet A d) :
    ∃ C_Q c_Q : ℝ, 0 < C_Q ∧ 0 < c_Q ∧
      ∀ M : ℕ, 1 ≤ M → ∀ j : ℤ,
        let w := (S.P.i₀, radianLiftProj (S.w_lift M))
        norm2 (jetQuadCoeff A d (orbitAt A d w j) (unitS A d (orbitAt A d w j)) -
          jetQuadCoeff A d (refOrbit S M j) (unitS A d (refOrbit S M j))) ≤
          C_Q * Real.exp (-c_Q * (refDist M S.n j : ℝ)) := by
  obtain ⟨η, hη_pos, _, hunif⟩ := uniform_jet_bounds_along_inserted U hz_reg
  set L : ℝ := 4 + |A| * scheduleMaxK d
  have hL_ge4 : 4 ≤ L := by have := one_le_scheduleMaxK d; dsimp only [L]; nlinarith [abs_nonneg A]
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL_ge4])
  set β₁ : ℝ := min (S.β_sh / 2) U.β_line
  have hβ1_pos : 0 < β₁ := lt_min (by have := S.hβ_sh; positivity) U.hβ_line
  set c_tr : ℝ := min (1 / 4 : ℝ) (β₁ / (10 * Real.log L))
  have hctr_pos : 0 < c_tr := lt_min (by norm_num) (by positivity)
  set ε : ℝ := min (η / 4) (η * c_tr / 16)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨K₀, hK0_ge1, hK0⟩ := hunif ε hε_pos (min_le_left _ _)
  set c_Q : ℝ := min (β₁ / 2) (η * c_tr / 2)
  have hcQ_pos : 0 < c_Q := lt_min (by positivity) (by positivity)
  set D_sh : ℝ := S.C_sh + 2 * U.C_line
  have hDsh_pos : 0 < D_sh := by have := S.hC_sh; have := U.hC_line; positivity
  set C_hd : ℝ := 2 * (128 * L ^ 3 * D_sh)
  set C_tl : ℝ := 4 * (|A| * scheduleMaxK d * L ^ 2 * Real.exp ε * K₀ ^ 4) * Real.exp (2 * η) / (1 - Real.exp (-(2 * η - ε)))
  set C_Q : ℝ := C_hd + C_tl + 1
  have hQ_denom_pos : 0 < 1 - Real.exp (-(2 * η - ε)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := min_le_left (η / 4) (η * c_tr / 16); linarith only [this, hη_pos]))
  refine ⟨C_Q, c_Q, by have := one_le_scheduleMaxK d; dsimp only [C_Q, C_hd, C_tl]; positivity, hcQ_pos, fun M hM j => ?_⟩
  set w := (S.P.i₀, radianLiftProj (S.w_lift M))
  set wj := orbitAt A d w j
  set rj := refOrbit S M j
  set dj := refDist M S.n j
  obtain ⟨⟨hwj_reg, hang_w, hcon_w⟩, ⟨hrj_reg, hang_r, hcon_r⟩⟩ := hK0 M hM j
  set B₀ := K₀ * Real.exp (ε * (dj : ℝ))
  have hB0_ge1 : 1 ≤ B₀ := one_le_mul_of_one_le_of_one_le hK0_ge1 (Real.one_le_exp (by positivity))
  have hεη2 : ε ≤ η / 2 := (min_le_left _ _).trans (by linarith only [hη_pos])
  have hsum_w := (norm2_jetQuadCoeff_le hwj_reg hB0_ge1 hη_pos hε_pos hεη2 hang_w (fun k => by
    simpa [orbitAt_zero] using hcon_w 0 k (Nat.zero_le k))).1
  have hsum_r := (norm2_jetQuadCoeff_le hrj_reg hB0_ge1 hη_pos hε_pos hεη2 hang_r (fun k => by
    simpa [orbitAt_zero] using hcon_r 0 k (Nat.zero_le k))).1
  obtain ⟨sgn, hsgn, hv_diff⟩ := exists_sign_norm2_sub_le_two_mul_det2
    (unitU_unitS_spec hwj_reg).2.1 (unitU_unitS_spec hrj_reg).2.1
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hQr_eq : jetQuadCoeff A d rj (unitS A d rj) = jetQuadCoeff A d rj (sgn • unitS A d rj) := by
    rw [jetQuadCoeff_smul, hsgn2, one_smul]
  have hsum_rs : Summable (fun k => norm2 (jetQuadTerm A d rj (sgn • unitS A d rj) k)) := by
    refine hsum_r.congr fun k => ?_; rw [jetQuadTerm_smul, hsgn2, one_smul]
  rw [hQr_eq]
  set N : ℕ := Nat.floor (c_tr * (dj : ℝ))
  have hN_le_real : (N : ℝ) ≤ c_tr * (dj : ℝ) := Nat.floor_le (by positivity)
  have hN_ge_real : c_tr * (dj : ℝ) - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one (c_tr * (dj : ℝ))]
  have h2N_le : 2 * N ≤ dj := by
    have h1 : (N : ℝ) ≤ (1 / 4 : ℝ) * (dj : ℝ) := hN_le_real.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    have h2 : (2 * N : ℝ) ≤ (dj : ℝ) := by linarith only [h1]
    exact_mod_cast h2
  have hsplit := norm2_neg_tsum_pair_sub_le hsum_w hsum_rs N
  -- 1. Head bound for `k < N`:
  set δ_d : ℝ := S.C_sh * Real.exp (-β₁ * (dj : ℝ))
  set δ_v : ℝ := 2 * U.C_line * Real.exp (-β₁ * (dj : ℝ))
  have hδd_nn : 0 ≤ δ_d := by have := S.hC_sh; positivity
  have hδv_le : norm2 (unitS A d wj - sgn • unitS A d rj) ≤ δ_v := by
    have h1 : |det2 (unitS A d wj) (unitS A d rj)| ≤ U.C_line * Real.exp (-β₁ * (dj : ℝ)) :=
      (U.hline M hM j).1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [min_le_right (S.β_sh / 2) U.β_line, Nat.cast_nonneg (α := ℝ) dj]))
        U.hC_line.le)
    exact hv_diff.trans ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq (by dsimp only [δ_v]; ring))
  have hstep_le : ∀ l : ℕ, l ≤ N → (orbitAt A d wj (l : ℤ)).1 = (orbitAt A d rj (l : ℤ)).1 ∧
      dist (orbitAt A d wj (l : ℤ)).2 (orbitAt A d rj (l : ℤ)).2 ≤ δ_d := fun l hl => by
    have h2l : 2 * l ≤ dj := by omega
    have hr := refOrbit_orbitAt_eq_of_le_half S M j l h2l
    have hsh := U.hshad M hM (j + (l : ℤ))
    rw [show orbitAt A d wj (l : ℤ) = orbitAt A d w (j + (l : ℤ)) by dsimp only [wj]; rw [orbitAt_add], hr.1]
    refine ⟨hsh.1, hsh.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) S.hC_sh.le)⟩
    have h2r : (dj : ℝ) ≤ 2 * (refDist M S.n (j + (l : ℤ)) : ℝ) := by exact_mod_cast hr.2
    have hβ : β₁ ≤ S.β_sh / 2 := min_le_left _ _
    nlinarith only [h2r, hβ, S.hβ_sh, Nat.cast_nonneg (α := ℝ) dj]
  have hterm_hd : ∀ k ∈ Finset.range N,
      norm2 (jetQuadTerm A d wj (unitS A d wj) k - jetQuadTerm A d rj (sgn • unitS A d rj) k) ≤
        128 * L ^ 3 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := fun k hk => by
    have hkN : k < N := Finset.mem_range.mp hk
    have hsh_k := hstep_le k hkN.le
    set Pw := cocycleStep A d wj ((k + 1 : ℕ) : ℤ) 0; set Pr := cocycleStep A d rj ((k + 1 : ℕ) : ℤ) 0
    set Fw := cocycleStep A d wj 0 (k : ℤ); set Fr := cocycleStep A d rj 0 (k : ℤ)
    set uw := matApp Fw (unitS A d wj); set ur := matApp Fr (sgn • unitS A d rj)
    have hvr_n : norm2 (sgn • unitS A d rj) = 1 := by
      rw [norm2_smul', (unitU_unitS_spec hrj_reg).2.1, mul_one]; rcases hsgn with h | h <;> rw [h] <;> norm_num
    have hPw_n : matNorm2 Pw ≤ 2 * L ^ (k + 1) := matNorm2_cocycleStep_back_le A d wj (k + 1)
    have hPr_n : matNorm2 Pr ≤ 2 * L ^ (k + 1) := matNorm2_cocycleStep_back_le A d rj (k + 1)
    have hFw_n : matNorm2 Fw ≤ 2 * L ^ k := matNorm2_cocycleStep_fwd_le A d wj k
    have hFr_n : matNorm2 Fr ≤ 2 * L ^ k := matNorm2_cocycleStep_fwd_le A d rj k
    have hPw_d : matNorm2 (Pw - Pr) ≤ 2 * ((k : ℝ) + 1) * L ^ (k + 1) * δ_d := by
      convert matNorm2_cocycleStep_back_sub_le A d hδd_nn (k + 1) (fun l hl => hstep_le l (by omega)) using 1
      push_cast; rfl
    have hFw_d : matNorm2 (Fw - Fr) ≤ 2 * (k : ℝ) * L ^ k * δ_d :=
      matNorm2_cocycleStep_fwd_sub_le A d hδd_nn k (fun l hl => hstep_le l (by omega))
    have huw_n : norm2 uw ≤ 2 * L ^ k := by
      have h := (norm2_matApp_le Fw (unitS A d wj)).trans (mul_le_mul_of_nonneg_right hFw_n (norm2_nonneg' _))
      rw [(unitU_unitS_spec hwj_reg).2.1, mul_one] at h; exact h
    have hur_n : norm2 ur ≤ 2 * L ^ k := by
      simpa [hvr_n] using (norm2_matApp_le Fr (sgn • unitS A d rj)).trans (mul_le_mul_of_nonneg_right hFr_n (norm2_nonneg' _))
    have hu_d : norm2 (uw - ur) ≤ 2 * ((k : ℝ) + 1) * L ^ k * (δ_d + δ_v) := by
      have hsp : uw - ur = matApp (Fw - Fr) (unitS A d wj) + matApp Fr (unitS A d wj - sgn • unitS A d rj) := by
        ext <;> simp [uw, ur, matApp, Matrix.sub_apply] <;> ring
      rw [hsp]
      have t1 : norm2 (matApp (Fw - Fr) (unitS A d wj)) ≤ 2 * (k : ℝ) * L ^ k * δ_d := by
        have h := (norm2_matApp_le (Fw - Fr) (unitS A d wj)).trans (mul_le_mul_of_nonneg_right hFw_d (norm2_nonneg' _))
        rw [(unitU_unitS_spec hwj_reg).2.1, mul_one] at h; exact h
      have t2 : norm2 (matApp Fr (unitS A d wj - sgn • unitS A d rj)) ≤ 2 * L ^ k * δ_v :=
        (norm2_matApp_le Fr _).trans (mul_le_mul hFr_n hδv_le (norm2_nonneg' _) (by positivity))
      refine (norm2_add_le _ _).trans ?_
      have hLkn : 0 ≤ L ^ k := by positivity
      have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hdv_nn : 0 ≤ δ_v := by have := U.hC_line; positivity
      have hexp : 2 * ((k : ℝ) + 1) * L ^ k * (δ_d + δ_v) - (2 * (k : ℝ) * L ^ k * δ_d + 2 * L ^ k * δ_v) =
          2 * L ^ k * δ_d + 2 * (k : ℝ) * L ^ k * δ_v := by ring
      have hnn : 0 ≤ 2 * L ^ k * δ_d + 2 * (k : ℝ) * L ^ k * δ_v := by positivity
      linarith only [t1, t2, hexp, hnn]
    set cw := -(1 / 2 : ℝ) * A * d.entry (orbitAt A d wj (k : ℤ)).1.val
    have hcw_eq : cw = -(1 / 2 : ℝ) * A * d.entry (orbitAt A d rj (k : ℤ)).1.val := by dsimp only [cw]; rw [hsh_k.1]
    have hcw_b : |cw| ≤ L := by
      dsimp only [cw]; rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d (orbitAt A d wj (k : ℤ)).1.val) (abs_nonneg A)
      have hA_nn : 0 ≤ |A| * scheduleMaxK d := by have := one_le_scheduleMaxK d; positivity
      dsimp only [L]; linarith only [h1, hA_nn]
    set fw := cw * sineRad (orbitAt A d wj (k : ℤ)).2.1 * uw.1 ^ 2
    set fr := cw * sineRad (orbitAt A d rj (k : ℤ)).2.1 * ur.1 ^ 2
    have hsin_w : |sineRad (orbitAt A d wj (k : ℤ)).2.1| ≤ 1 := by
      induction (orbitAt A d wj (k : ℤ)).2.1 using QuotientAddGroup.induction_on with | H x => exact Real.abs_sin_le_one x
    have hsin_r : |sineRad (orbitAt A d rj (k : ℤ)).2.1| ≤ 1 := by
      induction (orbitAt A d rj (k : ℤ)).2.1 using QuotientAddGroup.induction_on with | H x => exact Real.abs_sin_le_one x
    have hcoord : ∀ x : ℝ × ℝ, |x.1| ≤ norm2 x := fun x => by
      unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg x.2])
    have hfw_b : |fw| ≤ 4 * L ^ (2 * k + 1) := by
      dsimp only [fw]; rw [abs_mul, abs_mul, abs_pow]
      have h1 : |uw.1| ≤ 2 * L ^ k := (hcoord uw).trans huw_n
      have hsq : |uw.1| ^ 2 ≤ 4 * L ^ (2 * k) := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; calc |uw.1| ^ 2 ≤ (2 * L ^ k) ^ 2 := this
          _ = 4 * L ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num
      have h2 := mul_le_mul (mul_le_mul hcw_b hsin_w (abs_nonneg _) (by positivity)) hsq (sq_nonneg _) (by positivity)
      exact h2.trans_eq (by rw [pow_succ]; ring)
    have hf_d : |fw - fr| ≤ 20 * ((k : ℝ) + 1) * L ^ (2 * k + 1) * (δ_d + δ_v) := by
      have heq : fw - fr = cw * ((sineRad (orbitAt A d wj (k : ℤ)).2.1 - sineRad (orbitAt A d rj (k : ℤ)).2.1) * uw.1 ^ 2 +
          sineRad (orbitAt A d rj (k : ℤ)).2.1 * ((uw.1 - ur.1) * (uw.1 + ur.1))) := by dsimp only [fw, fr]; ring
      rw [heq, abs_mul]
      have hd_sin : |sineRad (orbitAt A d wj (k : ℤ)).2.1 - sineRad (orbitAt A d rj (k : ℤ)).2.1| ≤ δ_d :=
        (abs_sineRad_sub_le_dist _ _).trans ((le_max_left _ _).trans hsh_k.2)
      have huw1 : |uw.1| ≤ 2 * L ^ k := (hcoord uw).trans huw_n
      have hur1 : |ur.1| ≤ 2 * L ^ k := (hcoord ur).trans hur_n
      have hdu1 : |uw.1 - ur.1| ≤ 2 * ((k : ℝ) + 1) * L ^ k * (δ_d + δ_v) := by
        simpa only [Prod.fst_sub] using (hcoord (uw - ur)).trans hu_d
      have hsq : |uw.1| ^ 2 ≤ 4 * L ^ (2 * k) := by
        have := pow_le_pow_left₀ (abs_nonneg _) huw1 2; calc |uw.1| ^ 2 ≤ (2 * L ^ k) ^ 2 := this
          _ = 4 * L ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num
      have hsum : |uw.1 + ur.1| ≤ 4 * L ^ k := (abs_add_le _ _).trans (by linarith only [huw1, hur1])
      have ht1 : |(sineRad (orbitAt A d wj (k : ℤ)).2.1 - sineRad (orbitAt A d rj (k : ℤ)).2.1) * uw.1 ^ 2| ≤ 4 * L ^ (2 * k) * δ_d := by
        rw [abs_mul, abs_pow]; exact (mul_le_mul hd_sin hsq (sq_nonneg _) hδd_nn).trans_eq (by ring)
      have ht2 : |sineRad (orbitAt A d rj (k : ℤ)).2.1 * ((uw.1 - ur.1) * (uw.1 + ur.1))| ≤
          8 * ((k : ℝ) + 1) * L ^ (2 * k) * (δ_d + δ_v) := by
        rw [abs_mul, abs_mul]
        have hp := mul_le_mul hdu1 hsum (abs_nonneg _) (by have := U.hC_line; positivity)
        have hp2 := mul_le_mul hsin_r hp (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        exact hp2.trans_eq (by rw [show 2 * k = k + k by omega, pow_add]; ring)
      have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      have hdv_nn : 0 ≤ δ_v := by have := U.hC_line; positivity
      have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hL2k : 0 ≤ L ^ (2 * k) := by positivity
      have htri2 : |(sineRad (orbitAt A d wj (k : ℤ)).2.1 - sineRad (orbitAt A d rj (k : ℤ)).2.1) * uw.1 ^ 2 +
          sineRad (orbitAt A d rj (k : ℤ)).2.1 * ((uw.1 - ur.1) * (uw.1 + ur.1))| ≤
          20 * ((k : ℝ) + 1) * L ^ (2 * k) * (δ_d + δ_v) := by
        have hdiff : 20 * ((k : ℝ) + 1) * L ^ (2 * k) * (δ_d + δ_v) -
            (4 * L ^ (2 * k) * δ_d + 8 * ((k : ℝ) + 1) * L ^ (2 * k) * (δ_d + δ_v)) =
            8 * L ^ (2 * k) * δ_d + 12 * (k : ℝ) * L ^ (2 * k) * δ_d + 12 * ((k : ℝ) + 1) * L ^ (2 * k) * δ_v := by ring
        have hnn : 0 ≤ 8 * L ^ (2 * k) * δ_d + 12 * (k : ℝ) * L ^ (2 * k) * δ_d + 12 * ((k : ℝ) + 1) * L ^ (2 * k) * δ_v := by positivity
        linarith only [htri, hdiff, hnn]
      have htot := mul_le_mul hcw_b htri2 (abs_nonneg _) (by positivity)
      exact htot.trans_eq (by rw [pow_succ]; ring)
    have hsp : jetQuadTerm A d wj (unitS A d wj) k - jetQuadTerm A d rj (sgn • unitS A d rj) k =
        matApp (Pw - Pr) (fw, 0) + matApp Pr (fw - fr, 0) := by
      unfold jetQuadTerm
      simp only [Pw, Pr, Fw, Fr, uw, ur, cw, fw, fr, hsh_k.1]
      ext <;> simp [matApp, Matrix.sub_apply] <;> ring
    rw [hsp]
    have hpair : ∀ x : ℝ, norm2 (x, (0 : ℝ)) = |x| := fun x => by
      unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]
    have hp1 : norm2 (matApp (Pw - Pr) (fw, 0)) ≤ 2 * ((k : ℝ) + 1) * L ^ (k + 1) * δ_d * (4 * L ^ (2 * k + 1)) := by
      refine (norm2_matApp_le (Pw - Pr) (fw, 0)).trans ?_
      rw [hpair]; exact mul_le_mul hPw_d hfw_b (abs_nonneg _) (by positivity)
    have hp2 : norm2 (matApp Pr (fw - fr, 0)) ≤ 2 * L ^ (k + 1) * (20 * ((k : ℝ) + 1) * L ^ (2 * k + 1) * (δ_d + δ_v)) := by
      refine (norm2_matApp_le Pr (fw - fr, 0)).trans ?_
      rw [hpair]; exact mul_le_mul hPr_n hf_d (abs_nonneg _) (by positivity)
    have hsum_p := (norm2_add_le _ _).trans (add_le_add hp1 hp2)
    have hpow1 : L ^ (k + 1) * L ^ (2 * k + 1) = L ^ 2 * L ^ (3 * k) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ (by linarith only [hL_ge4]) (by norm_num)
    have hdv_nn : 0 ≤ δ_v := by have := U.hC_line; positivity
    have hfac_nn : 0 ≤ ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by positivity
    calc norm2 (matApp (Pw - Pr) (fw, 0) + matApp Pr (fw - fr, 0))
        ≤ 2 * ((k : ℝ) + 1) * L ^ (k + 1) * δ_d * (4 * L ^ (2 * k + 1)) +
          2 * L ^ (k + 1) * (20 * ((k : ℝ) + 1) * L ^ (2 * k + 1) * (δ_d + δ_v)) := hsum_p
      _ = 8 * L ^ 2 * ((k : ℝ) + 1) * L ^ (3 * k) * δ_d + 40 * L ^ 2 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by
          have ha : 2 * ((k : ℝ) + 1) * L ^ (k + 1) * δ_d * (4 * L ^ (2 * k + 1)) =
              8 * (L ^ (k + 1) * L ^ (2 * k + 1)) * ((k : ℝ) + 1) * δ_d := by ring
          have hb : 2 * L ^ (k + 1) * (20 * ((k : ℝ) + 1) * L ^ (2 * k + 1) * (δ_d + δ_v)) =
              40 * (L ^ (k + 1) * L ^ (2 * k + 1)) * ((k : ℝ) + 1) * (δ_d + δ_v) := by ring
          rw [ha, hb, hpow1]; ring
      _ ≤ 128 * L ^ 3 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by
          have h1 : 8 * L ^ 2 * ((k : ℝ) + 1) * L ^ (3 * k) * δ_d ≤
              8 * L ^ 2 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by
            have : 0 ≤ 8 * L ^ 2 * ((k : ℝ) + 1) * L ^ (3 * k) * δ_v := by positivity
            linarith only [this]
          have h48 : 48 * L ^ 2 ≤ 128 * L ^ 3 := by nlinarith only [hL23, hL_ge4, show (0 : ℝ) ≤ L ^ 2 by positivity]
          have h2 := mul_le_mul_of_nonneg_right h48 hfac_nn
          have heq1 : 48 * L ^ 2 * (((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v)) =
              48 * L ^ 2 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by ring
          have heq2 : 128 * L ^ 3 * (((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v)) =
              128 * L ^ 3 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by ring
          linarith only [h1, h2, heq1, heq2]
  have hhead_bd : 2 * ∑ k ∈ Finset.range N,
      norm2 (jetQuadTerm A d wj (unitS A d wj) k - jetQuadTerm A d rj (sgn • unitS A d rj) k) ≤
      C_hd * Real.exp (-c_Q * (dj : ℝ)) := by
    have hsum_le : ∑ k ∈ Finset.range N,
        norm2 (jetQuadTerm A d wj (unitS A d wj) k - jetQuadTerm A d rj (sgn • unitS A d rj) k) ≤
        128 * L ^ 3 * (δ_d + δ_v) * (L ^ (5 * N)) := by
      have hterm2 : ∀ k ∈ Finset.range N,
          norm2 (jetQuadTerm A d wj (unitS A d wj) k - jetQuadTerm A d rj (sgn • unitS A d rj) k) ≤
            128 * L ^ 3 * (δ_d + δ_v) * ((N : ℝ) * L ^ (3 * N)) := fun k hk => by
        have hkN : k < N := Finset.mem_range.mp hk
        have h1 := hterm_hd k hk
        have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
        have hp : L ^ (3 * k) ≤ L ^ (3 * N) := pow_le_pow_right₀ (by linarith only [hL_ge4]) (by omega)
        refine h1.trans ?_
        have hmul := mul_le_mul hk1 hp (by positivity) (Nat.cast_nonneg N)
        calc 128 * L ^ 3 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v)
            = 128 * L ^ 3 * (δ_d + δ_v) * (((k : ℝ) + 1) * L ^ (3 * k)) := by ring
          _ ≤ 128 * L ^ 3 * (δ_d + δ_v) * ((N : ℝ) * L ^ (3 * N)) :=
              mul_le_mul_of_nonneg_left hmul (by have := U.hC_line; positivity)
      have hsum_const := (Finset.sum_le_sum hterm2).trans (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact le_rfl)
      have hN2 : ((N : ℝ) ^ 2) ≤ L ^ (2 * N) := by
        have hN_le : (N : ℝ) ≤ L ^ N := by
          have : (N : ℝ) ≤ (4 : ℝ) ^ N := by
            clear * -; induction N with
            | zero => norm_num
            | succ n ih => push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n)]
          exact this.trans (pow_le_pow_left₀ (by norm_num) hL_ge4 N)
        exact (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2).trans_eq (by rw [← pow_mul, mul_comm])
      refine hsum_const.trans ?_
      calc (N : ℝ) * (128 * L ^ 3 * (δ_d + δ_v) * ((N : ℝ) * L ^ (3 * N)))
          = 128 * L ^ 3 * (δ_d + δ_v) * ((N : ℝ) ^ 2 * L ^ (3 * N)) := by ring
        _ ≤ 128 * L ^ 3 * (δ_d + δ_v) * (L ^ (2 * N) * L ^ (3 * N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN2 (by positivity)) (by have := U.hC_line; positivity)
        _ = 128 * L ^ 3 * (δ_d + δ_v) * L ^ (5 * N) := by rw [← pow_add]; congr 2; omega
    have hL5N : L ^ (5 * N) ≤ Real.exp (β₁ / 2 * (dj : ℝ)) := by
      have hL_pos : 0 < L := by linarith only [hL_ge4]
      rw [show L ^ (5 * N) = Real.exp (((5 * N : ℕ) : ℝ) * Real.log L) by
        rw [Real.exp_natCast_mul, Real.exp_log hL_pos]]
      refine Real.exp_le_exp.mpr ?_
      have hc2 : c_tr ≤ β₁ / (10 * Real.log L) := min_le_right _ _
      have h1 : (N : ℝ) * Real.log L ≤ (β₁ / 10) * (dj : ℝ) := by
        have := mul_le_mul_of_nonneg_right (hN_le_real.trans (mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg dj))) hlogL_pos.le
        refine this.trans_eq ?_; field_simp [hlogL_pos.ne']
      push_cast; linarith only [h1]
    have hdd_sum : δ_d + δ_v = D_sh * Real.exp (-β₁ * (dj : ℝ)) := by dsimp only [δ_d, δ_v, D_sh]; ring
    calc 2 * ∑ k ∈ Finset.range N, norm2 (jetQuadTerm A d wj (unitS A d wj) k - jetQuadTerm A d rj (sgn • unitS A d rj) k)
        ≤ 2 * (128 * L ^ 3 * (D_sh * Real.exp (-β₁ * (dj : ℝ))) * Real.exp (β₁ / 2 * (dj : ℝ))) := by
          rw [← hdd_sum]
          exact mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hL5N (by have := U.hC_line; positivity))) zero_le_two
      _ = C_hd * Real.exp (-(β₁ / 2) * (dj : ℝ)) := by
          dsimp only [C_hd]; rw [show 2 * (128 * L ^ 3 * (D_sh * Real.exp (-β₁ * (dj : ℝ))) * Real.exp (β₁ / 2 * (dj : ℝ))) =
            2 * (128 * L ^ 3 * D_sh) * (Real.exp (-β₁ * (dj : ℝ)) * Real.exp (β₁ / 2 * (dj : ℝ))) by ring, ← Real.exp_add]; congr 2; ring
      _ ≤ C_hd * Real.exp (-c_Q * (dj : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [min_le_left (β₁ / 2) (η * c_tr / 2), Nat.cast_nonneg (α := ℝ) dj])) (by positivity)
  -- 2. Tail bound for `k ≥ N`:
  have htail_bd : 2 * ∑' k : ℕ, (norm2 (jetQuadTerm A d wj (unitS A d wj) (k + N)) +
      norm2 (jetQuadTerm A d rj (sgn • unitS A d rj) (k + N))) ≤ C_tl * Real.exp (-c_Q * (dj : ℝ)) := by
    set C_qt : ℝ := |A| * scheduleMaxK d * L ^ 2 * Real.exp ε * B₀ ^ 4
    have hCqt_nn : 0 ≤ C_qt := by have := one_le_scheduleMaxK d; positivity
    have hr_pos : 0 < 2 * η - ε := by have := min_le_left (η / 4) (η * c_tr / 16); linarith only [this, hη_pos]
    have hgeom : Summable (fun k : ℕ => (2 * C_qt) * Real.exp (-(2 * η - ε) * ((k + N : ℕ) : ℝ))) := by
      have hg := (summable_geometric_of_lt_one (Real.exp_nonneg (-(2 * η - ε)))
        (Real.exp_lt_one_iff.mpr (by linarith only [hr_pos]))).mul_left
        (2 * C_qt * Real.exp (-(2 * η - ε) * (N : ℝ)))
      exact hg.congr fun k => by rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have hterm_tl : ∀ k : ℕ, norm2 (jetQuadTerm A d wj (unitS A d wj) (k + N)) +
        norm2 (jetQuadTerm A d rj (sgn • unitS A d rj) (k + N)) ≤
        (2 * C_qt) * Real.exp (-(2 * η - ε) * ((k + N : ℕ) : ℝ)) := fun k => by
      have hw := norm2_jetQuadTerm_le hwj_reg hB0_ge1 hη_pos hε_pos hεη2 hang_w (fun m => by
        simpa [orbitAt_zero] using hcon_w 0 m (Nat.zero_le m)) (k + N)
      have hr : norm2 (jetQuadTerm A d rj (sgn • unitS A d rj) (k + N)) ≤ C_qt * Real.exp (-(2 * η - ε) * ((k + N : ℕ) : ℝ)) := by
        rw [jetQuadTerm_smul, hsgn2, one_smul]
        exact norm2_jetQuadTerm_le hrj_reg hB0_ge1 hη_pos hε_pos hεη2 hang_r (fun m => by
          simpa [orbitAt_zero] using hcon_r 0 m (Nat.zero_le m)) (k + N)
      linarith only [hw, hr]
    have hts := (((summable_nat_add_iff N).mpr hsum_w).add ((summable_nat_add_iff N).mpr hsum_rs)).tsum_le_tsum hterm_tl hgeom
    rw [tsum_mul_left, tsum_exp_tail_le hr_pos N] at hts
    have hexp_comb : B₀ ^ 4 * Real.exp (-(2 * η - ε) * (N : ℝ)) ≤
        K₀ ^ 4 * Real.exp (2 * η) * Real.exp (-c_Q * (dj : ℝ)) := by
      have hB4 : B₀ ^ 4 = K₀ ^ 4 * Real.exp (4 * ε * (dj : ℝ)) := by
        dsimp only [B₀]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      rw [hB4, mul_assoc, ← Real.exp_add]
      conv_rhs => rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : 4 * ε ≤ η * c_tr / 4 := by have := min_le_right (η / 4) (η * c_tr / 16); linarith only [this]
      have h2 : c_Q ≤ η * c_tr / 2 := min_le_right _ _
      have h3 : -(2 * η - ε) * (N : ℝ) ≤ -(2 * η - ε) * (c_tr * (dj : ℝ) - 1) :=
        mul_le_mul_of_nonpos_left hN_ge_real (by linarith only [hr_pos])
      have h4 : ε * c_tr ≤ η * c_tr / 4 := by
        have := min_le_left (η / 4) (η * c_tr / 16); nlinarith only [this, hctr_pos]
      nlinarith only [h1, h2, h3, h4, hη_pos, hε_pos, hctr_pos, Nat.cast_nonneg (α := ℝ) dj]
    have hmul := mul_le_mul_of_nonneg_left hts zero_le_two
    calc 2 * ∑' k : ℕ, (norm2 (jetQuadTerm A d wj (unitS A d wj) (k + N)) +
          norm2 (jetQuadTerm A d rj (sgn • unitS A d rj) (k + N)))
        ≤ 2 * (2 * C_qt * (Real.exp (-(2 * η - ε) * (N : ℝ)) / (1 - Real.exp (-(2 * η - ε))))) := hmul
      _ = 4 * (|A| * scheduleMaxK d * L ^ 2 * Real.exp ε) / (1 - Real.exp (-(2 * η - ε))) *
          (B₀ ^ 4 * Real.exp (-(2 * η - ε) * (N : ℝ))) := by dsimp only [C_qt]; ring
      _ ≤ 4 * (|A| * scheduleMaxK d * L ^ 2 * Real.exp ε) / (1 - Real.exp (-(2 * η - ε))) *
          (K₀ ^ 4 * Real.exp (2 * η) * Real.exp (-c_Q * (dj : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_comb (by have := one_le_scheduleMaxK d; positivity)
      _ = C_tl * Real.exp (-c_Q * (dj : ℝ)) := by dsimp only [C_tl]; ring
  exact hsplit.trans (by linarith only [hhead_bd, htail_bd, Real.exp_nonneg (-c_Q * (dj : ℝ))])


end SmallParameterStandardMap.Rigidity.R09
