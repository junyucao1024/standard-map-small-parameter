module

public import SmallParameterStandardMap.Rigidity.R09.Step3a3c2_JetQuadExpComp

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a3c3): Exponential Comparison of `jetCubCoeff` & `shearObs` Along Inserted Orbits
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

private lemma jetCubTerm_head_diff_le {A : ℝ} {d : SineSchedule}
    {wj rj : Fin d.period × RadianTorus} {sgn δ_d δ_v δ_q M_Q : ℝ} {k : ℕ}
    (hwj_reg : wj ∈ scheduleRegSet A d) (hrj_reg : rj ∈ scheduleRegSet A d)
    (hsgn : sgn = 1 ∨ sgn = -1) (hδd_nn : 0 ≤ δ_d) (hδv_nn : 0 ≤ δ_v) (hδq_nn : 0 ≤ δ_q)
    (hMQ_ge1 : 1 ≤ M_Q)
    (hδv_le : norm2 (unitS A d wj - sgn • unitS A d rj) ≤ δ_v)
    (hstep_le : ∀ l : ℕ, l ≤ k + 1 → (orbitAt A d wj (l : ℤ)).1 = (orbitAt A d rj (l : ℤ)).1 ∧
      dist (orbitAt A d wj (l : ℤ)).2 (orbitAt A d rj (l : ℤ)).2 ≤ δ_d)
    (hQw_n : norm2 (jetQuadCoeff A d (orbitAt A d wj (k : ℤ)) (unitS A d (orbitAt A d wj (k : ℤ)))) ≤ M_Q)
    (hQr_d : norm2 (jetQuadCoeff A d (orbitAt A d wj (k : ℤ)) (unitS A d (orbitAt A d wj (k : ℤ))) -
      jetQuadCoeff A d (orbitAt A d rj (k : ℤ)) (unitS A d (orbitAt A d rj (k : ℤ)))) ≤ δ_q)
    (hQw_col : jetQuadCoeff A d (orbitAt A d wj (k : ℤ)) (matApp (cocycleStep A d wj 0 (k : ℤ)) (unitS A d wj)) =
      normSq2 (matApp (cocycleStep A d wj 0 (k : ℤ)) (unitS A d wj)) •
        jetQuadCoeff A d (orbitAt A d wj (k : ℤ)) (unitS A d (orbitAt A d wj (k : ℤ))))
    (hQr_col : jetQuadCoeff A d (orbitAt A d rj (k : ℤ)) (matApp (cocycleStep A d rj 0 (k : ℤ)) (sgn • unitS A d rj)) =
      normSq2 (matApp (cocycleStep A d rj 0 (k : ℤ)) (sgn • unitS A d rj)) •
        jetQuadCoeff A d (orbitAt A d rj (k : ℤ)) (unitS A d (orbitAt A d rj (k : ℤ)))) :
    let L : ℝ := 4 + |A| * scheduleMaxK d
    norm2 (jetCubTerm A d wj (unitS A d wj) k - jetCubTerm A d rj (sgn • unitS A d rj) k) ≤
      2000 * L ^ 3 * M_Q * ((k : ℝ) + 1) * L ^ (4 * k) * (δ_d + δ_v + δ_q) := by
  intro L
  have hL_ge4 : 4 ≤ L := by have := one_le_scheduleMaxK d; dsimp only [L]; nlinarith [abs_nonneg A]
  have hsh_k := hstep_le k (Nat.le_succ k)
  set Pw := cocycleStep A d wj ((k + 1 : ℕ) : ℤ) 0; set Pr := cocycleStep A d rj ((k + 1 : ℕ) : ℤ) 0
  set Fw := cocycleStep A d wj 0 (k : ℤ); set Fr := cocycleStep A d rj 0 (k : ℤ)
  set uw := matApp Fw (unitS A d wj); set ur := matApp Fr (sgn • unitS A d rj)
  set wjk := orbitAt A d wj (k : ℤ); set rjk := orbitAt A d rj (k : ℤ)
  set Qw := jetQuadCoeff A d wjk (unitS A d wjk); set Qr := jetQuadCoeff A d rjk (unitS A d rjk)
  have hvr_n : norm2 (sgn • unitS A d rj) = 1 := by
    rw [norm2_smul', (unitU_unitS_spec hrj_reg).2.1, mul_one]; rcases hsgn with h | h <;> rw [h] <;> norm_num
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
    have hexp : 2 * ((k : ℝ) + 1) * L ^ k * (δ_d + δ_v) - (2 * (k : ℝ) * L ^ k * δ_d + 2 * L ^ k * δ_v) =
        2 * L ^ k * δ_d + 2 * (k : ℝ) * L ^ k * δ_v := by ring
    have hnn : 0 ≤ 2 * L ^ k * δ_d + 2 * (k : ℝ) * L ^ k * δ_v := by positivity
    linarith only [t1, t2, hexp, hnn]
  have hsin_w : |sineRad wjk.2.1| ≤ 1 := by induction wjk.2.1 using QuotientAddGroup.induction_on with | H x => exact Real.abs_sin_le_one x
  have hsin_r : |sineRad rjk.2.1| ≤ 1 := by induction rjk.2.1 using QuotientAddGroup.induction_on with | H x => exact Real.abs_sin_le_one x
  have hcos_w : |cosRad wjk.2.1| ≤ 1 := by induction wjk.2.1 using QuotientAddGroup.induction_on with | H x => exact Real.abs_cos_le_one x
  have hcos_r : |cosRad rjk.2.1| ≤ 1 := by induction rjk.2.1 using QuotientAddGroup.induction_on with | H x => exact Real.abs_cos_le_one x
  have hd_sin : |sineRad wjk.2.1 - sineRad rjk.2.1| ≤ δ_d := (abs_sineRad_sub_le_dist _ _).trans ((le_max_left _ _).trans hsh_k.2)
  have hd_cos : |cosRad wjk.2.1 - cosRad rjk.2.1| ≤ δ_d := (abs_cosRad_sub_le_dist _ _).trans ((le_max_left _ _).trans hsh_k.2)
  set cw := -(A * d.entry wjk.1.val)
  have hcw_b : |cw| ≤ L := by
    dsimp only [cw]; rw [abs_neg, abs_mul]
    have := mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d wjk.1.val) (abs_nonneg A)
    dsimp only [L]; linarith only [this]
  have hcoord : ∀ x : ℝ × ℝ, |x.1| ≤ norm2 x := fun x => by
    unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg x.2])
  have huw1 : |uw.1| ≤ 2 * L ^ k := (hcoord uw).trans huw_n
  have hur1 : |ur.1| ≤ 2 * L ^ k := (hcoord ur).trans hur_n
  have hdu1 : |uw.1 - ur.1| ≤ 2 * ((k : ℝ) + 1) * L ^ k * (δ_d + δ_v) := by
    simpa only [Prod.fst_sub] using (hcoord (uw - ur)).trans hu_d
  have hnsq_w : normSq2 uw ≤ 4 * L ^ (2 * k) := by
    have := pow_le_pow_left₀ (norm2_nonneg' uw) huw_n 2
    rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this
    exact this.trans_eq (by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num)
  have hnsq_r : normSq2 ur ≤ 4 * L ^ (2 * k) := by
    have := pow_le_pow_left₀ (norm2_nonneg' ur) hur_n 2
    rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this
    exact this.trans_eq (by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num)
  have hnsq_d : |normSq2 uw - normSq2 ur| ≤ 8 * ((k : ℝ) + 1) * L ^ (2 * k) * (δ_d + δ_v) := by
    have heq : normSq2 uw - normSq2 ur = (norm2 uw - norm2 ur) * (norm2 uw + norm2 ur) := by
      have s1 : (norm2 uw) ^ 2 = normSq2 uw := Real.sq_sqrt (by unfold normSq2; positivity)
      have s2 : (norm2 ur) ^ 2 = normSq2 ur := Real.sq_sqrt (by unfold normSq2; positivity)
      linarith only [s1, s2, show (norm2 uw - norm2 ur) * (norm2 uw + norm2 ur) = (norm2 uw) ^ 2 - (norm2 ur) ^ 2 by ring]
    rw [heq, abs_mul]
    have h1 : |norm2 uw - norm2 ur| ≤ norm2 (uw - ur) := by
      have a1 : norm2 uw ≤ norm2 (uw - ur) + norm2 ur := by simpa only [sub_add_cancel] using norm2_add_le (uw - ur) ur
      have a2 : norm2 ur ≤ norm2 (uw - ur) + norm2 uw := by
        have : ur = -(uw - ur) + uw := by abel
        conv_lhs => rw [this]
        simpa only [norm2_neg] using norm2_add_le (-(uw - ur)) uw
      exact abs_sub_le_iff.mpr ⟨by linarith only [a1], by linarith only [a2]⟩
    have h2 : |norm2 uw + norm2 ur| ≤ 4 * L ^ k := by
      rw [abs_of_nonneg (add_nonneg (norm2_nonneg' _) (norm2_nonneg' _))]; linarith only [huw_n, hur_n]
    exact (mul_le_mul (h1.trans hu_d) h2 (abs_nonneg _) (by positivity)).trans_eq
      (by rw [show 2 * k = k + k by omega, pow_add]; ring)
  set fw := cw * (sineRad wjk.2.1 * uw.1 * (normSq2 uw * Qw.1) + (1 / 6 : ℝ) * cosRad wjk.2.1 * uw.1 ^ 3)
  set fr := cw * (sineRad rjk.2.1 * ur.1 * (normSq2 ur * Qr.1) + (1 / 6 : ℝ) * cosRad rjk.2.1 * ur.1 ^ 3)
  have hQw1 : |Qw.1| ≤ M_Q := (hcoord Qw).trans hQw_n
  have hdQ1 : |Qw.1 - Qr.1| ≤ δ_q := by simpa only [Prod.fst_sub] using (hcoord (Qw - Qr)).trans hQr_d
  have hnsq_uw_nn : 0 ≤ normSq2 uw := by unfold normSq2; positivity
  have hnsq_ur_nn : 0 ≤ normSq2 ur := by unfold normSq2; positivity
  have hL3k_nn : 0 ≤ L ^ (3 * k) := by positivity
  have hLk_nn : 0 ≤ L ^ k := by positivity
  have hMQ_nn : 0 ≤ M_Q := by linarith only [hMQ_ge1]
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfw_b : |fw| ≤ 16 * M_Q * L ^ (3 * k + 1) := by
    dsimp only [fw]; rw [abs_mul]
    have t1 : |sineRad wjk.2.1 * uw.1 * (normSq2 uw * Qw.1)| ≤ 8 * M_Q * L ^ (3 * k) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hnsq_uw_nn]
      have p1 := mul_le_mul hsin_w huw1 (abs_nonneg _) zero_le_one
      have p2 := mul_le_mul hnsq_w hQw1 (abs_nonneg _) (by positivity)
      exact (mul_le_mul p1 p2 (mul_nonneg hnsq_uw_nn (abs_nonneg _)) (by positivity)).trans_eq
        (by rw [show 3 * k = k + 2 * k by omega, pow_add]; ring)
    have t2 : |(1 / 6 : ℝ) * cosRad wjk.2.1 * uw.1 ^ 3| ≤ 2 * M_Q * L ^ (3 * k) := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have hcb : |uw.1| ^ 3 ≤ 8 * L ^ (3 * k) :=
        (pow_le_pow_left₀ (abs_nonneg _) huw1 3).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm k 3]; norm_num)
      have p1 := mul_le_mul (mul_le_mul_of_nonneg_left hcos_w (by norm_num : (0 : ℝ) ≤ 1 / 6)) hcb (pow_nonneg (abs_nonneg _) 3) (by positivity)
      nlinarith only [p1, hMQ_ge1, hL3k_nn]
    have htri := (abs_add_le _ _).trans (add_le_add t1 t2)
    refine (mul_le_mul hcw_b htri (abs_nonneg _) (by positivity)).trans ?_
    have heq : L * (8 * M_Q * L ^ (3 * k) + 2 * M_Q * L ^ (3 * k)) = 10 * M_Q * L ^ (3 * k + 1) := by rw [pow_succ]; ring
    have hnn : 0 ≤ 6 * M_Q * L ^ (3 * k + 1) := by positivity
    linarith only [heq, hnn]
  have hf_d : |fw - fr| ≤ 200 * M_Q * ((k : ℝ) + 1) * L ^ (3 * k + 1) * (δ_d + δ_v + δ_q) := by
    have heq : fw - fr = cw * ((sineRad wjk.2.1 * uw.1 * normSq2 uw * Qw.1 - sineRad rjk.2.1 * ur.1 * normSq2 ur * Qr.1) +
        (1 / 6 : ℝ) * (cosRad wjk.2.1 * uw.1 ^ 3 - cosRad rjk.2.1 * ur.1 ^ 3)) := by dsimp only [fw, fr]; ring
    rw [heq, abs_mul]
    have hT1 : |sineRad wjk.2.1 * uw.1 * normSq2 uw * Qw.1 - sineRad rjk.2.1 * ur.1 * normSq2 ur * Qr.1| ≤
        100 * M_Q * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v + δ_q) := by
      have hsp : sineRad wjk.2.1 * uw.1 * normSq2 uw * Qw.1 - sineRad rjk.2.1 * ur.1 * normSq2 ur * Qr.1 =
          (sineRad wjk.2.1 - sineRad rjk.2.1) * (uw.1 * normSq2 uw * Qw.1) +
          (uw.1 - ur.1) * (sineRad rjk.2.1 * normSq2 uw * Qw.1) +
          (normSq2 uw - normSq2 ur) * (sineRad rjk.2.1 * ur.1 * Qw.1) +
          (Qw.1 - Qr.1) * (sineRad rjk.2.1 * ur.1 * normSq2 ur) := by ring
      rw [hsp]
      have h1 : |(sineRad wjk.2.1 - sineRad rjk.2.1) * (uw.1 * normSq2 uw * Qw.1)| ≤ 8 * M_Q * L ^ (3 * k) * δ_d := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hnsq_uw_nn]
        have p := mul_le_mul (mul_le_mul huw1 hnsq_w hnsq_uw_nn (by positivity)) hQw1 (abs_nonneg _) (by positivity)
        exact (mul_le_mul hd_sin p (mul_nonneg (mul_nonneg (abs_nonneg _) hnsq_uw_nn) (abs_nonneg _)) hδd_nn).trans_eq
          (by rw [show 3 * k = k + 2 * k by omega, pow_add]; ring)
      have h2 : |(uw.1 - ur.1) * (sineRad rjk.2.1 * normSq2 uw * Qw.1)| ≤ 8 * M_Q * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hnsq_uw_nn]
        have p := mul_le_mul (mul_le_mul hsin_r hnsq_w hnsq_uw_nn zero_le_one) hQw1 (abs_nonneg _) (by positivity)
        exact (mul_le_mul hdu1 p (mul_nonneg (mul_nonneg (abs_nonneg _) hnsq_uw_nn) (abs_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith only [hkn])) hLk_nn) (add_nonneg hδd_nn hδv_nn))).trans_eq
          (by rw [show 3 * k = k + 2 * k by omega, pow_add]; ring)
      have h3 : |(normSq2 uw - normSq2 ur) * (sineRad rjk.2.1 * ur.1 * Qw.1)| ≤ 16 * M_Q * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by
        rw [abs_mul, abs_mul, abs_mul]
        have p := mul_le_mul (mul_le_mul hsin_r hur1 (abs_nonneg _) zero_le_one) hQw1 (abs_nonneg _) (by positivity)
        exact (mul_le_mul hnsq_d p (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (by linarith only [hkn]))
            (pow_nonneg (by linarith only [hL_ge4]) (2 * k))) (add_nonneg hδd_nn hδv_nn))).trans_eq
          (by rw [show 3 * k = 2 * k + k by omega, pow_add]; ring)
      have h4 : |(Qw.1 - Qr.1) * (sineRad rjk.2.1 * ur.1 * normSq2 ur)| ≤ 8 * M_Q * L ^ (3 * k) * δ_q := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hnsq_ur_nn]
        have p := mul_le_mul (mul_le_mul hsin_r hur1 (abs_nonneg _) zero_le_one) hnsq_r hnsq_ur_nn (by positivity)
        have p2 : |Qw.1 - Qr.1| * (|sineRad rjk.2.1| * |ur.1| * normSq2 ur) ≤ 8 * L ^ (3 * k) * δ_q :=
          (mul_le_mul hdQ1 p (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hnsq_ur_nn) hδq_nn).trans_eq
            (by rw [show 3 * k = k + 2 * k by omega, pow_add]; ring)
        have hnn : 0 ≤ 8 * L ^ (3 * k) * δ_q := mul_nonneg (mul_nonneg (by norm_num) hL3k_nn) hδq_nn
        nlinarith only [p2, hMQ_ge1, hnn]
      have htri : |((sineRad wjk.2.1 - sineRad rjk.2.1) * (uw.1 * normSq2 uw * Qw.1) +
            (uw.1 - ur.1) * (sineRad rjk.2.1 * normSq2 uw * Qw.1) +
            (normSq2 uw - normSq2 ur) * (sineRad rjk.2.1 * ur.1 * Qw.1)) +
            (Qw.1 - Qr.1) * (sineRad rjk.2.1 * ur.1 * normSq2 ur)| ≤
          |(sineRad wjk.2.1 - sineRad rjk.2.1) * (uw.1 * normSq2 uw * Qw.1)| +
            |(uw.1 - ur.1) * (sineRad rjk.2.1 * normSq2 uw * Qw.1)| +
            |(normSq2 uw - normSq2 ur) * (sineRad rjk.2.1 * ur.1 * Qw.1)| +
            |(Qw.1 - Qr.1) * (sineRad rjk.2.1 * ur.1 * normSq2 ur)| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have hcomb : ∀ (m kk l3 dd dv dq : ℝ), 0 ≤ m → 0 ≤ kk → 0 ≤ l3 → 0 ≤ dd → 0 ≤ dv → 0 ≤ dq →
          8 * m * l3 * dd + 8 * m * (kk + 1) * l3 * (dd + dv) + 16 * m * (kk + 1) * l3 * (dd + dv) + 8 * m * l3 * dq ≤
            100 * m * (kk + 1) * l3 * (dd + dv + dq) := fun m kk l3 dd dv dq hm hkk hl3 hdd hdv hdq => by
        have hml : 0 ≤ m * l3 := mul_nonneg hm hl3
        have hdiff : 100 * m * (kk + 1) * l3 * (dd + dv + dq) -
            (8 * m * l3 * dd + 8 * m * (kk + 1) * l3 * (dd + dv) + 16 * m * (kk + 1) * l3 * (dd + dv) + 8 * m * l3 * dq) =
            68 * (m * l3) * dd + 76 * (m * l3) * kk * dd + 76 * (m * l3) * (kk + 1) * dv +
              92 * (m * l3) * dq + 100 * (m * l3) * kk * dq := by ring
        have hnn : 0 ≤ 68 * (m * l3) * dd + 76 * (m * l3) * kk * dd + 76 * (m * l3) * (kk + 1) * dv +
            92 * (m * l3) * dq + 100 * (m * l3) * kk * dq :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hml) hdd)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hml) hkk) hdd))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hml) (by linarith only [hkk])) hdv))
            (mul_nonneg (mul_nonneg (by norm_num) hml) hdq))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hml) hkk) hdq)
        linarith only [hdiff, hnn]
      exact (htri.trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)).trans
        (hcomb M_Q (k : ℝ) (L ^ (3 * k)) δ_d δ_v δ_q hMQ_nn hkn hL3k_nn hδd_nn hδv_nn hδq_nn)
    have hT2 : |(1 / 6 : ℝ) * (cosRad wjk.2.1 * uw.1 ^ 3 - cosRad rjk.2.1 * ur.1 ^ 3)| ≤
        100 * M_Q * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v + δ_q) := by
      have hsp : cosRad wjk.2.1 * uw.1 ^ 3 - cosRad rjk.2.1 * ur.1 ^ 3 =
          (cosRad wjk.2.1 - cosRad rjk.2.1) * uw.1 ^ 3 +
          cosRad rjk.2.1 * ((uw.1 - ur.1) * (uw.1 ^ 2 + uw.1 * ur.1 + ur.1 ^ 2)) := by ring
      rw [hsp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have h1 : |(cosRad wjk.2.1 - cosRad rjk.2.1) * uw.1 ^ 3| ≤ 8 * L ^ (3 * k) * δ_d := by
        rw [abs_mul, abs_pow]
        have hcb : |uw.1| ^ 3 ≤ 8 * L ^ (3 * k) :=
          (pow_le_pow_left₀ (abs_nonneg _) huw1 3).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm k 3]; norm_num)
        exact (mul_le_mul hd_cos hcb (pow_nonneg (abs_nonneg _) 3) hδd_nn).trans_eq (by ring)
      have hq : |uw.1 ^ 2 + uw.1 * ur.1 + ur.1 ^ 2| ≤ 12 * L ^ (2 * k) := by
        have htri : |uw.1 ^ 2 + uw.1 * ur.1 + ur.1 ^ 2| ≤ |uw.1 ^ 2| + |uw.1 * ur.1| + |ur.1 ^ 2| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        simp only [abs_pow, abs_mul] at htri
        have s1 : |uw.1| ^ 2 ≤ 4 * L ^ (2 * k) :=
          (pow_le_pow_left₀ (abs_nonneg _) huw1 2).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num)
        have s2 : |ur.1| ^ 2 ≤ 4 * L ^ (2 * k) :=
          (pow_le_pow_left₀ (abs_nonneg _) hur1 2).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num)
        have s3 : |uw.1| * |ur.1| ≤ 4 * L ^ (2 * k) :=
          (mul_le_mul huw1 hur1 (abs_nonneg _) (mul_nonneg zero_le_two hLk_nn)).trans_eq
            (by rw [show 2 * k = k + k by omega, pow_add]; ring)
        linarith only [htri, s1, s2, s3]
      have h2 : |cosRad rjk.2.1 * ((uw.1 - ur.1) * (uw.1 ^ 2 + uw.1 * ur.1 + ur.1 ^ 2))| ≤
          24 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) := by
        rw [abs_mul, abs_mul]
        have p : |uw.1 - ur.1| * |uw.1 ^ 2 + uw.1 * ur.1 + ur.1 ^ 2| ≤ 24 * ((k : ℝ) + 1) * L ^ (3 * k) * (δ_d + δ_v) :=
          (mul_le_mul hdu1 hq (abs_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith only [hkn])) hLk_nn) (add_nonneg hδd_nn hδv_nn))).trans_eq
            (by rw [show 3 * k = k + 2 * k by omega, pow_add]; ring)
        exact (mul_le_mul hcos_r p (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      have hcomb2 : ∀ (m kk l3 dd dv dq : ℝ), 1 ≤ m → 0 ≤ kk → 0 ≤ l3 → 0 ≤ dd → 0 ≤ dv → 0 ≤ dq →
          (1 / 6 : ℝ) * (8 * l3 * dd + 24 * (kk + 1) * l3 * (dd + dv)) ≤
            100 * m * (kk + 1) * l3 * (dd + dv + dq) := fun m kk l3 dd dv dq hm hkk hl3 hdd hdv hdq => by
        have ha : (1 / 6 : ℝ) * (8 * l3 * dd + 24 * (kk + 1) * l3 * (dd + dv)) ≤
            100 * (kk + 1) * l3 * (dd + dv + dq) := by
          have hdiff : 100 * (kk + 1) * l3 * (dd + dv + dq) -
              (1 / 6 : ℝ) * (8 * l3 * dd + 24 * (kk + 1) * l3 * (dd + dv)) =
              (284 / 3 : ℝ) * l3 * dd + 96 * kk * l3 * dd + 96 * (kk + 1) * l3 * dv + 100 * (kk + 1) * l3 * dq := by ring
          have hnn : 0 ≤ (284 / 3 : ℝ) * l3 * dd + 96 * kk * l3 * dd + 96 * (kk + 1) * l3 * dv + 100 * (kk + 1) * l3 * dq :=
            add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl3) hdd)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkk) hl3) hdd))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hkk])) hl3) hdv))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hkk])) hl3) hdq)
          linarith only [hdiff, hnn]
        have hb : 0 ≤ 100 * (kk + 1) * l3 * (dd + dv + dq) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hkk])) hl3) (add_nonneg (add_nonneg hdd hdv) hdq)
        nlinarith only [ha, hb, hm]
      exact (mul_le_mul_of_nonneg_left htri (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans
        (hcomb2 M_Q (k : ℝ) (L ^ (3 * k)) δ_d δ_v δ_q hMQ_ge1 hkn hL3k_nn hδd_nn hδv_nn hδq_nn)
    have htri := (abs_add_le _ _).trans (add_le_add hT1 hT2)
    refine (mul_le_mul hcw_b htri (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ]; ring
  have hsp : jetCubTerm A d wj (unitS A d wj) k - jetCubTerm A d rj (sgn • unitS A d rj) k =
      matApp (Pw - Pr) (fw, 0) + matApp Pr (fw - fr, 0) := by
    unfold jetCubTerm; dsimp only; rw [hQw_col, hQr_col]
    have hent : d.entry (orbitAt A d rj (k : ℤ)).1.val = d.entry wjk.1.val := by
      dsimp only [wjk]; rw [hsh_k.1]
    rw [hent]
    simp only [Prod.smul_fst, smul_eq_mul]
    have hfw_eq : -(A * d.entry wjk.1.val *
        (sineRad wjk.2.1 * uw.1 * (normSq2 uw * Qw.1) + 1 / 6 * cosRad wjk.2.1 * uw.1 ^ 3)) = fw := by
      dsimp only [fw, cw]; ring
    have hfr_eq : -(A * d.entry wjk.1.val *
        (sineRad rjk.2.1 * ur.1 * (normSq2 ur * Qr.1) + 1 / 6 * cosRad rjk.2.1 * ur.1 ^ 3)) = fr := by
      dsimp only [fr, cw]; ring
    change matApp Pw (-(A * d.entry wjk.1.val *
        (sineRad wjk.2.1 * uw.1 * (normSq2 uw * Qw.1) + 1 / 6 * cosRad wjk.2.1 * uw.1 ^ 3)), 0) -
      matApp Pr (-(A * d.entry wjk.1.val *
        (sineRad rjk.2.1 * ur.1 * (normSq2 ur * Qr.1) + 1 / 6 * cosRad rjk.2.1 * ur.1 ^ 3)), 0) = _
    rw [hfw_eq, hfr_eq]
    ext <;> simp [Pw, Pr, matApp, Matrix.sub_apply] <;> ring
  rw [hsp]
  have hpair : ∀ x : ℝ, norm2 (x, (0 : ℝ)) = |x| := fun x => by unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]
  have hp1 : norm2 (matApp (Pw - Pr) (fw, 0)) ≤ 2 * ((k : ℝ) + 1) * L ^ (k + 1) * δ_d * (16 * M_Q * L ^ (3 * k + 1)) := by
    refine (norm2_matApp_le (Pw - Pr) (fw, 0)).trans ?_
    rw [hpair]; exact mul_le_mul hPw_d hfw_b (abs_nonneg _) (by positivity)
  have hp2 : norm2 (matApp Pr (fw - fr, 0)) ≤ 2 * L ^ (k + 1) * (200 * M_Q * ((k : ℝ) + 1) * L ^ (3 * k + 1) * (δ_d + δ_v + δ_q)) := by
    refine (norm2_matApp_le Pr (fw - fr, 0)).trans ?_
    rw [hpair]; exact mul_le_mul hPr_n hf_d (abs_nonneg _) (by positivity)
  have hsum_p := (norm2_add_le _ _).trans (add_le_add hp1 hp2)
  have hpow1 : L ^ (k + 1) * L ^ (3 * k + 1) = L ^ 2 * L ^ (4 * k) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hcomb3 : ∀ (l mq kk l4k dd dv dq : ℝ), 4 ≤ l → 0 ≤ mq → 0 ≤ kk → 0 ≤ l4k → 0 ≤ dd → 0 ≤ dv → 0 ≤ dq →
      32 * l ^ 2 * mq * (kk + 1) * l4k * dd + 400 * l ^ 2 * mq * (kk + 1) * l4k * (dd + dv + dq) ≤
        2000 * l ^ 3 * mq * (kk + 1) * l4k * (dd + dv + dq) := fun l mq kk l4k dd dv dq hl hmq hkk hl4k hdd hdv hdq => by
    have hfac : 0 ≤ mq * (kk + 1) * l4k * (dd + dv + dq) :=
      mul_nonneg (mul_nonneg (mul_nonneg hmq (by linarith only [hkk])) hl4k) (add_nonneg (add_nonneg hdd hdv) hdq)
    have h1 : 32 * l ^ 2 * mq * (kk + 1) * l4k * dd ≤ 32 * l ^ 2 * mq * (kk + 1) * l4k * (dd + dv + dq) := by
      have hdiff : 32 * l ^ 2 * mq * (kk + 1) * l4k * (dd + dv + dq) - 32 * l ^ 2 * mq * (kk + 1) * l4k * dd =
          32 * l ^ 2 * mq * (kk + 1) * l4k * (dv + dq) := by ring
      have hnn : 0 ≤ 32 * l ^ 2 * mq * (kk + 1) * l4k * (dv + dq) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg l)) hmq) (by linarith only [hkk])) hl4k)
          (add_nonneg hdv hdq)
      linarith only [hdiff, hnn]
    have h432 : 432 * l ^ 2 ≤ 2000 * l ^ 3 := by nlinarith only [hl, sq_nonneg l]
    have h2 := mul_le_mul_of_nonneg_right h432 hfac
    linarith only [h1, h2,
      show 432 * l ^ 2 * (mq * (kk + 1) * l4k * (dd + dv + dq)) = 432 * l ^ 2 * mq * (kk + 1) * l4k * (dd + dv + dq) by ring,
      show 2000 * l ^ 3 * (mq * (kk + 1) * l4k * (dd + dv + dq)) = 2000 * l ^ 3 * mq * (kk + 1) * l4k * (dd + dv + dq) by ring]
  have hrew1 : 2 * ((k : ℝ) + 1) * L ^ (k + 1) * δ_d * (16 * M_Q * L ^ (3 * k + 1)) +
      2 * L ^ (k + 1) * (200 * M_Q * ((k : ℝ) + 1) * L ^ (3 * k + 1) * (δ_d + δ_v + δ_q)) =
      32 * L ^ 2 * M_Q * ((k : ℝ) + 1) * L ^ (4 * k) * δ_d +
        400 * L ^ 2 * M_Q * ((k : ℝ) + 1) * L ^ (4 * k) * (δ_d + δ_v + δ_q) := by
    have ha : 2 * ((k : ℝ) + 1) * L ^ (k + 1) * δ_d * (16 * M_Q * L ^ (3 * k + 1)) =
      32 * (L ^ (k + 1) * L ^ (3 * k + 1)) * M_Q * ((k : ℝ) + 1) * δ_d := by ring
    have hb : 2 * L ^ (k + 1) * (200 * M_Q * ((k : ℝ) + 1) * L ^ (3 * k + 1) * (δ_d + δ_v + δ_q)) =
      400 * (L ^ (k + 1) * L ^ (3 * k + 1)) * M_Q * ((k : ℝ) + 1) * (δ_d + δ_v + δ_q) := by ring
    rw [ha, hb, hpow1]; ring
  exact (hsum_p.trans_eq hrew1).trans
    (hcomb3 L M_Q (k : ℝ) (L ^ (4 * k)) δ_d δ_v δ_q hL_ge4 hMQ_nn hkn (by positivity) hδd_nn hδv_nn hδq_nn)

private lemma jetCubCoeff_exp_comparison_along_inserted {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} {S : RepeatedClosingSetup A d X N}
    (U : UniformInsertedOrbitBounds S) (hz_reg : S.z ∈ scheduleRegSet A d) :
    ∃ C_R c_R : ℝ, 0 < C_R ∧ 0 < c_R ∧
      ∀ M : ℕ, 1 ≤ M → ∀ j : ℤ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        let w := (S.P.i₀, radianLiftProj (S.w_lift M))
        norm2 (unitS A d (orbitAt A d w j) - sgn • unitS A d (refOrbit S M j)) ≤
          2 * U.C_line * Real.exp (-U.β_line * (refDist M S.n j : ℝ)) →
        norm2 (jetCubCoeff A d (orbitAt A d w j) (unitS A d (orbitAt A d w j)) -
          jetCubCoeff A d (refOrbit S M j) (sgn • unitS A d (refOrbit S M j))) ≤
          C_R * Real.exp (-c_R * (refDist M S.n j : ℝ)) := by
  obtain ⟨η, hη_pos, _, hunif⟩ := uniform_jet_bounds_along_inserted U hz_reg
  obtain ⟨C_Q, c_Q, hCQ_pos, hcQ_pos, hQ_cmp⟩ := jetQuadCoeff_exp_comparison_along_inserted U hz_reg
  set L : ℝ := 4 + |A| * scheduleMaxK d
  have hL_ge4 : 4 ≤ L := by have := one_le_scheduleMaxK d; dsimp only [L]; nlinarith [abs_nonneg A]
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL_ge4])
  set β₂ : ℝ := min (min (S.β_sh / 2) U.β_line) (c_Q / 2)
  have hβ2_pos : 0 < β₂ := lt_min (lt_min (by have := S.hβ_sh; positivity) U.hβ_line) (by positivity)
  set c_tr : ℝ := min (1 / 4 : ℝ) (β₂ / (14 * Real.log L))
  have hctr_pos : 0 < c_tr := lt_min (by norm_num) (by positivity)
  set ε : ℝ := min (η / 4) (min (η * c_tr / 40) (β₂ / 40))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεη : ε ≤ η / 4 := min_le_left _ _
  have hεη2 : ε ≤ η / 2 := hεη.trans (by linarith only [hη_pos])
  obtain ⟨K₀, hK0_ge1, hK0⟩ := hunif ε hε_pos hεη
  set c_R : ℝ := min (β₂ / 4) (η * c_tr / 2)
  have hcR_pos : 0 < c_R := lt_min (by positivity) (by positivity)
  set K_q : ℝ := 2 * (|A| * scheduleMaxK d) * L ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε))) + 1
  have hQd_pos : 0 < 1 - Real.exp (-(2 * η - ε)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hεη, hη_pos]))
  have hKq_ge1 : 1 ≤ K_q := by
    have h1 : 0 ≤ 2 * (|A| * scheduleMaxK d) * L ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε))) := by
      have := one_le_scheduleMaxK d; positivity
    dsimp only [K_q]; linarith only [h1]
  have hr4_pos : 0 < 4 * η - 5 * ε := by linarith only [hεη, hη_pos]
  have hR_denom_pos : 0 < 1 - Real.exp (-(4 * η - 5 * ε)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hr4_pos]))
  set D_sh : ℝ := S.C_sh + 2 * U.C_line + C_Q
  have hDsh_pos : 0 < D_sh := by have := S.hC_sh; have := U.hC_line; positivity
  set C_hd : ℝ := 2 * (2000 * L ^ 3 * K_q * K₀ ^ 4 * D_sh)
  set C_tl : ℝ := 4 * (4 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε * K₀ ^ 9) * Real.exp (4 * η) /
    (1 - Real.exp (-(4 * η - 5 * ε)))
  set C_R : ℝ := C_hd + C_tl + 1
  refine ⟨C_R, c_R, by have := one_le_scheduleMaxK d; dsimp only [C_R, C_hd, C_tl]; positivity, hcR_pos,
    fun M hM j sgn hsgn hv_diff => ?_⟩
  set w := (S.P.i₀, radianLiftProj (S.w_lift M))
  set wj := orbitAt A d w j
  set rj := refOrbit S M j
  set dj := refDist M S.n j
  obtain ⟨⟨hwj_reg, hang_w, hcon_w⟩, ⟨hrj_reg, hang_r, hcon_r⟩⟩ := hK0 M hM j
  set B₀ := K₀ * Real.exp (ε * (dj : ℝ))
  have hB0_ge1 : 1 ≤ B₀ := one_le_mul_of_one_le_of_one_le hK0_ge1 (Real.one_le_exp (by positivity))
  have hsum_w := (norm2_jetCubCoeff_le hwj_reg hB0_ge1 hη_pos hε_pos hεη hang_w hcon_w).1
  have hsum_r := (norm2_jetCubCoeff_le hrj_reg hB0_ge1 hη_pos hε_pos hεη hang_r hcon_r).1
  have hsgn_abs : |sgn ^ 3| = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hsum_rs : Summable (fun k => norm2 (jetCubTerm A d rj (sgn • unitS A d rj) k)) := by
    refine hsum_r.congr fun k => ?_; rw [jetCubTerm_smul, norm2_smul', hsgn_abs, one_mul]
  set N : ℕ := Nat.floor (c_tr * (dj : ℝ))
  have hN_le_real : (N : ℝ) ≤ c_tr * (dj : ℝ) := Nat.floor_le (by positivity)
  have hN_ge_real : c_tr * (dj : ℝ) - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one (c_tr * (dj : ℝ))]
  have h2N_le : 2 * N ≤ dj := by
    have h1 : (N : ℝ) ≤ (1 / 4 : ℝ) * (dj : ℝ) := hN_le_real.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    exact_mod_cast (by linarith only [h1] : (2 * N : ℝ) ≤ (dj : ℝ))
  have hsplit := norm2_neg_tsum_pair_sub_le hsum_w hsum_rs N
  -- 1. Head bound (`k < N`):
  set δ_d : ℝ := S.C_sh * Real.exp (-β₂ * (dj : ℝ))
  set δ_v : ℝ := 2 * U.C_line * Real.exp (-β₂ * (dj : ℝ))
  set δ_q : ℝ := C_Q * Real.exp (-β₂ * (dj : ℝ))
  have hδd_nn : 0 ≤ δ_d := by have := S.hC_sh; positivity
  have hδv_nn : 0 ≤ δ_v := by have := U.hC_line; positivity
  have hδq_nn : 0 ≤ δ_q := by positivity
  have hδv_le : norm2 (unitS A d wj - sgn • unitS A d rj) ≤ δ_v :=
    hv_diff.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hβ : β₂ ≤ U.β_line := (min_le_left _ _).trans (min_le_right _ _)
      nlinarith only [hβ, Nat.cast_nonneg (α := ℝ) dj])) (by have := U.hC_line; positivity))
  have hstep_le : ∀ l : ℕ, l ≤ N → (orbitAt A d wj (l : ℤ)).1 = (orbitAt A d rj (l : ℤ)).1 ∧
      dist (orbitAt A d wj (l : ℤ)).2 (orbitAt A d rj (l : ℤ)).2 ≤ δ_d := fun l hl => by
    have hr := refOrbit_orbitAt_eq_of_le_half S M j l (by omega)
    have hsh := U.hshad M hM (j + (l : ℤ))
    rw [show orbitAt A d wj (l : ℤ) = orbitAt A d w (j + (l : ℤ)) by dsimp only [wj]; rw [orbitAt_add], hr.1]
    refine ⟨hsh.1, hsh.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) S.hC_sh.le)⟩
    have h2r : (dj : ℝ) ≤ 2 * (refDist M S.n (j + (l : ℤ)) : ℝ) := by exact_mod_cast hr.2
    have hβ : β₂ ≤ S.β_sh / 2 := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith only [h2r, hβ, S.hβ_sh, Nat.cast_nonneg (α := ℝ) dj]
  have hQ_col : ∀ {x : Fin d.period × RadianTorus}, x ∈ scheduleRegSet A d → ∀ (c : ℝ) (k : ℕ),
      jetQuadCoeff A d (orbitAt A d x (k : ℤ)) (matApp (cocycleStep A d x 0 (k : ℤ)) (c • unitS A d x)) =
        normSq2 (matApp (cocycleStep A d x 0 (k : ℤ)) (c • unitS A d x)) •
          jetQuadCoeff A d (orbitAt A d x (k : ℤ)) (unitS A d (orbitAt A d x (k : ℤ))) := fun {x} hx c k => by
    have hxk := scheduleRegSet_orbitAt hx (k : ℤ)
    have hs_ne : unitS A d (orbitAt A d x (k : ℤ)) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hxk).2.1; rw [h0] at this; simp [norm2, normSq2] at this
    have hcol : det2 (matApp (cocycleStep A d x 0 (k : ℤ)) (c • unitS A d x)) (unitS A d (orbitAt A d x (k : ℤ))) = 0 := by
      rw [matApp_smul]; unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h0 := cocycleStep_unitS_collinear hx 0 (k : ℤ); rw [orbitAt_zero] at h0
      unfold det2 at h0; linear_combination c * h0
    obtain ⟨α, hα⟩ := exists_smul_of_det2_zero hs_ne hcol
    have hnsq : normSq2 (matApp (cocycleStep A d x 0 (k : ℤ)) (c • unitS A d x)) = α ^ 2 := by
      rw [hα]; unfold normSq2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hs1 : (unitS A d (orbitAt A d x (k : ℤ))).1 ^ 2 + (unitS A d (orbitAt A d x (k : ℤ))).2 ^ 2 = 1 := by
        have := congrArg (· ^ 2) (unitU_unitS_spec hxk).2.1
        rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this; simpa [normSq2] using this
      calc (α * (unitS A d (orbitAt A d x (k : ℤ))).1) ^ 2 + (α * (unitS A d (orbitAt A d x (k : ℤ))).2) ^ 2
          = α ^ 2 * ((unitS A d (orbitAt A d x (k : ℤ))).1 ^ 2 + (unitS A d (orbitAt A d x (k : ℤ))).2 ^ 2) := by ring
        _ = α ^ 2 := by rw [hs1, mul_one]
    rw [hnsq, hα, jetQuadCoeff_smul]
  have hterm_hd : ∀ k ∈ Finset.range N,
      norm2 (jetCubTerm A d wj (unitS A d wj) k - jetCubTerm A d rj (sgn • unitS A d rj) k) ≤
        2000 * L ^ 3 * K_q * B₀ ^ 4 * Real.exp (4 * ε * (k : ℝ)) * ((k : ℝ) + 1) * L ^ (4 * k) * (δ_d + δ_v + δ_q) := fun k hk => by
    have hkN : k < N := Finset.mem_range.mp hk
    have hr_k := refOrbit_orbitAt_eq_of_le_half S M j k (by omega)
    set wjk := orbitAt A d wj (k : ℤ); set rjk := orbitAt A d rj (k : ℤ)
    set Qw := jetQuadCoeff A d wjk (unitS A d wjk); set Qr := jetQuadCoeff A d rjk (unitS A d rjk)
    have hQw_n : norm2 Qw ≤ K_q * B₀ ^ 4 * Real.exp (4 * ε * (k : ℝ)) := by
      set Bk := B₀ * Real.exp (ε * (k : ℝ))
      have hBk1 : 1 ≤ Bk := one_le_mul_of_one_le_of_one_le hB0_ge1 (Real.one_le_exp (by positivity))
      have hq := (norm2_jetQuadCoeff_le (scheduleRegSet_orbitAt hwj_reg (k : ℤ)) hBk1 hη_pos hε_pos hεη2
        (fun m => by
          rw [show orbitAt A d wjk (m : ℤ) = orbitAt A d wj ((k + m : ℕ) : ℤ) by dsimp only [wjk]; rw [← orbitAt_add]; push_cast; rfl]
          refine (hang_w (k + m)).trans_eq ?_
          conv_rhs => dsimp only [Bk]; rw [mul_assoc, ← Real.exp_add]
          congr 2; push_cast; ring)
        (fun m => by
          rw [show cocycleStep A d wjk 0 (m : ℤ) = cocycleStep A d wj (k : ℤ) ((k + m : ℕ) : ℤ) by
            dsimp only [wjk]; rw [cocycleStep_shift, add_zero]; push_cast; rfl]
          have hc := hcon_w k (k + m) (Nat.le_add_right k m)
          rw [Nat.add_sub_cancel_left] at hc
          refine hc.trans_eq ?_
          conv_rhs => dsimp only [Bk]; rw [mul_assoc, ← Real.exp_add]
          congr 2; ring)).2
      have hBk4 : Bk ^ 4 = B₀ ^ 4 * Real.exp (4 * ε * (k : ℝ)) := by
        dsimp only [Bk]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      have hKq_gt : 2 * (|A| * scheduleMaxK d) * L ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε))) ≤ K_q := by
        dsimp only [K_q]; linarith only []
      refine hq.trans ?_
      calc (2 * |A| * scheduleMaxK d * L ^ 2 * Real.exp ε * Bk ^ 4) / (1 - Real.exp (-(2 * η - ε)))
          = (2 * (|A| * scheduleMaxK d) * L ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε)))) * Bk ^ 4 := by ring
        _ ≤ K_q * Bk ^ 4 := mul_le_mul_of_nonneg_right hKq_gt (by positivity)
        _ = K_q * B₀ ^ 4 * Real.exp (4 * ε * (k : ℝ)) := by rw [hBk4]; ring
    have hQr_d : norm2 (Qw - Qr) ≤ δ_q := by
      have hwjk_eq : wjk = orbitAt A d w (j + (k : ℤ)) := by dsimp only [wjk, wj]; rw [orbitAt_add]
      have hcmp := hQ_cmp M hM (j + (k : ℤ))
      dsimp only [Qw, Qr]; rw [hwjk_eq, hr_k.1]
      refine hcmp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCQ_pos.le)
      have h2r : (dj : ℝ) ≤ 2 * (refDist M S.n (j + (k : ℤ)) : ℝ) := by exact_mod_cast hr_k.2
      have hβ : β₂ ≤ c_Q / 2 := min_le_right _ _
      nlinarith only [h2r, hβ, hcQ_pos, Nat.cast_nonneg (α := ℝ) dj]
    have hQw_col : jetQuadCoeff A d wjk (matApp (cocycleStep A d wj 0 (k : ℤ)) (unitS A d wj)) =
        normSq2 (matApp (cocycleStep A d wj 0 (k : ℤ)) (unitS A d wj)) • Qw := by
      simpa [one_smul] using hQ_col hwj_reg 1 k
    have hQr_col : jetQuadCoeff A d rjk (matApp (cocycleStep A d rj 0 (k : ℤ)) (sgn • unitS A d rj)) =
        normSq2 (matApp (cocycleStep A d rj 0 (k : ℤ)) (sgn • unitS A d rj)) • Qr := hQ_col hrj_reg sgn k
    have hMQ_ge1 : 1 ≤ K_q * B₀ ^ 4 * Real.exp (4 * ε * (k : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKq_ge1 (one_le_pow₀ hB0_ge1)) (Real.one_le_exp (by positivity))
    exact (jetCubTerm_head_diff_le hwj_reg hrj_reg hsgn hδd_nn hδv_nn hδq_nn hMQ_ge1 hδv_le
      (fun l hl => hstep_le l (by omega)) hQw_n hQr_d hQw_col hQr_col).trans_eq (by dsimp only [L]; ring)
  have hhead_bd : 2 * ∑ k ∈ Finset.range N,
      norm2 (jetCubTerm A d wj (unitS A d wj) k - jetCubTerm A d rj (sgn • unitS A d rj) k) ≤
      C_hd * Real.exp (-c_R * (dj : ℝ)) := by
    have hsum_le : ∑ k ∈ Finset.range N,
        norm2 (jetCubTerm A d wj (unitS A d wj) k - jetCubTerm A d rj (sgn • unitS A d rj) k) ≤
        2000 * L ^ 3 * K_q * B₀ ^ 4 * Real.exp (4 * ε * (N : ℝ)) * (δ_d + δ_v + δ_q) * L ^ (6 * N) := by
      have hterm2 : ∀ k ∈ Finset.range N,
          norm2 (jetCubTerm A d wj (unitS A d wj) k - jetCubTerm A d rj (sgn • unitS A d rj) k) ≤
            2000 * L ^ 3 * K_q * B₀ ^ 4 * Real.exp (4 * ε * (N : ℝ)) * (δ_d + δ_v + δ_q) * ((N : ℝ) * L ^ (4 * N)) := fun k hk => by
        have hkN : k < N := Finset.mem_range.mp hk
        have h1 := hterm_hd k hk
        have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
        have hexp : Real.exp (4 * ε * (k : ℝ)) ≤ Real.exp (4 * ε * (N : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkN.le) (by positivity))
        have hp : L ^ (4 * k) ≤ L ^ (4 * N) := pow_le_pow_right₀ (by linarith only [hL_ge4]) (by omega)
        have hmul := mul_le_mul (mul_le_mul hexp hk1 (by positivity) (Real.exp_nonneg _)) hp (by positivity) (by positivity)
        refine h1.trans ?_
        calc 2000 * L ^ 3 * K_q * B₀ ^ 4 * Real.exp (4 * ε * (k : ℝ)) * ((k : ℝ) + 1) * L ^ (4 * k) * (δ_d + δ_v + δ_q)
            = 2000 * L ^ 3 * K_q * B₀ ^ 4 * (δ_d + δ_v + δ_q) * (Real.exp (4 * ε * (k : ℝ)) * ((k : ℝ) + 1) * L ^ (4 * k)) := by ring
          _ ≤ 2000 * L ^ 3 * K_q * B₀ ^ 4 * (δ_d + δ_v + δ_q) * (Real.exp (4 * ε * (N : ℝ)) * (N : ℝ) * L ^ (4 * N)) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = _ := by ring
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
      calc (N : ℝ) * (2000 * L ^ 3 * K_q * B₀ ^ 4 * Real.exp (4 * ε * (N : ℝ)) * (δ_d + δ_v + δ_q) * ((N : ℝ) * L ^ (4 * N)))
          = 2000 * L ^ 3 * K_q * B₀ ^ 4 * Real.exp (4 * ε * (N : ℝ)) * (δ_d + δ_v + δ_q) * ((N : ℝ) ^ 2 * L ^ (4 * N)) := by ring
        _ ≤ 2000 * L ^ 3 * K_q * B₀ ^ 4 * Real.exp (4 * ε * (N : ℝ)) * (δ_d + δ_v + δ_q) * (L ^ (2 * N) * L ^ (4 * N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN2 (by positivity)) (by positivity)
        _ = _ := by rw [← pow_add]; congr 2; omega
    have hL6N : L ^ (6 * N) ≤ Real.exp (β₂ / 2 * (dj : ℝ)) := by
      have hL_pos : 0 < L := by linarith only [hL_ge4]
      rw [show L ^ (6 * N) = Real.exp (((6 * N : ℕ) : ℝ) * Real.log L) by rw [Real.exp_natCast_mul, Real.exp_log hL_pos]]
      refine Real.exp_le_exp.mpr ?_
      have hc2 : c_tr ≤ β₂ / (14 * Real.log L) := min_le_right _ _
      have h1 : (N : ℝ) * Real.log L ≤ (β₂ / 14) * (dj : ℝ) := by
        have := mul_le_mul_of_nonneg_right (hN_le_real.trans (mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg dj))) hlogL_pos.le
        refine this.trans_eq ?_; field_simp [hlogL_pos.ne']
      push_cast; nlinarith only [h1, hβ2_pos, Nat.cast_nonneg (α := ℝ) dj]
    have hB4_eq : B₀ ^ 4 = K₀ ^ 4 * Real.exp (4 * ε * (dj : ℝ)) := by
      dsimp only [B₀]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have hdd_sum : δ_d + δ_v + δ_q = D_sh * Real.exp (-β₂ * (dj : ℝ)) := by dsimp only [δ_d, δ_v, δ_q, D_sh]; ring
    have hexp_all : Real.exp (4 * ε * (dj : ℝ)) * Real.exp (4 * ε * (N : ℝ)) * Real.exp (-β₂ * (dj : ℝ)) * Real.exp (β₂ / 2 * (dj : ℝ)) ≤
        Real.exp (-c_R * (dj : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hN_dj : (N : ℝ) ≤ (dj : ℝ) := by exact_mod_cast (by omega : N ≤ dj)
      have hε_b : ε ≤ β₂ / 40 := (min_le_right _ _).trans (min_le_right _ _)
      have hcR_b : c_R ≤ β₂ / 4 := min_le_left _ _
      nlinarith only [hN_dj, hε_b, hcR_b, hε_pos, Nat.cast_nonneg (α := ℝ) dj]
    calc 2 * ∑ k ∈ Finset.range N, norm2 (jetCubTerm A d wj (unitS A d wj) k - jetCubTerm A d rj (sgn • unitS A d rj) k)
        ≤ 2 * (2000 * L ^ 3 * K_q * B₀ ^ 4 * Real.exp (4 * ε * (N : ℝ)) * (δ_d + δ_v + δ_q) * Real.exp (β₂ / 2 * (dj : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hL6N (by positivity))) zero_le_two
      _ = C_hd * (Real.exp (4 * ε * (dj : ℝ)) * Real.exp (4 * ε * (N : ℝ)) * Real.exp (-β₂ * (dj : ℝ)) * Real.exp (β₂ / 2 * (dj : ℝ))) := by
          dsimp only [C_hd]; rw [hB4_eq, hdd_sum]; ring
      _ ≤ C_hd * Real.exp (-c_R * (dj : ℝ)) := mul_le_mul_of_nonneg_left hexp_all (by positivity)
  -- 2. Tail bound (`k ≥ N`):
  have htail_bd : 2 * ∑' k : ℕ, (norm2 (jetCubTerm A d wj (unitS A d wj) (k + N)) +
      norm2 (jetCubTerm A d rj (sgn • unitS A d rj) (k + N))) ≤ C_tl * Real.exp (-c_R * (dj : ℝ)) := by
    set C_rt : ℝ := 4 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε * B₀ ^ 9
    have hCrt_nn : 0 ≤ C_rt := by have := one_le_scheduleMaxK d; positivity
    have hgeom : Summable (fun k : ℕ => (2 * C_rt) * Real.exp (-(4 * η - 5 * ε) * ((k + N : ℕ) : ℝ))) := by
      have hg := (summable_geometric_of_lt_one (Real.exp_nonneg (-(4 * η - 5 * ε)))
        (Real.exp_lt_one_iff.mpr (by linarith only [hr4_pos]))).mul_left
        (2 * C_rt * Real.exp (-(4 * η - 5 * ε) * (N : ℝ)))
      exact hg.congr fun k => by rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have hterm_tl : ∀ k : ℕ, norm2 (jetCubTerm A d wj (unitS A d wj) (k + N)) +
        norm2 (jetCubTerm A d rj (sgn • unitS A d rj) (k + N)) ≤
        (2 * C_rt) * Real.exp (-(4 * η - 5 * ε) * ((k + N : ℕ) : ℝ)) := fun k => by
      have hw := norm2_jetCubTerm_le hwj_reg hB0_ge1 hη_pos hε_pos hεη hang_w hcon_w (k + N)
      have hr : norm2 (jetCubTerm A d rj (sgn • unitS A d rj) (k + N)) ≤ C_rt * Real.exp (-(4 * η - 5 * ε) * ((k + N : ℕ) : ℝ)) := by
        rw [jetCubTerm_smul, norm2_smul', hsgn_abs, one_mul]
        exact norm2_jetCubTerm_le hrj_reg hB0_ge1 hη_pos hε_pos hεη hang_r hcon_r (k + N)
      linarith only [hw, hr]
    have hts := (((summable_nat_add_iff N).mpr hsum_w).add ((summable_nat_add_iff N).mpr hsum_rs)).tsum_le_tsum hterm_tl hgeom
    rw [tsum_mul_left, tsum_exp_tail_le hr4_pos N] at hts
    have hexp_comb : B₀ ^ 9 * Real.exp (-(4 * η - 5 * ε) * (N : ℝ)) ≤
        K₀ ^ 9 * Real.exp (4 * η) * Real.exp (-c_R * (dj : ℝ)) := by
      have hB9 : B₀ ^ 9 = K₀ ^ 9 * Real.exp (9 * ε * (dj : ℝ)) := by
        dsimp only [B₀]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      rw [hB9, mul_assoc, ← Real.exp_add]
      conv_rhs => rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : 9 * ε ≤ η * c_tr / 4 := by
        have hε2 : ε ≤ η * c_tr / 40 := (min_le_right _ _).trans (min_le_left _ _)
        nlinarith only [hε2, hη_pos, hctr_pos]
      have h2 : c_R ≤ η * c_tr / 2 := min_le_right _ _
      have h3 : -(4 * η - 5 * ε) * (N : ℝ) ≤ -(4 * η - 5 * ε) * (c_tr * (dj : ℝ) - 1) :=
        mul_le_mul_of_nonpos_left hN_ge_real (by linarith only [hr4_pos])
      have h4 : 5 * ε * c_tr ≤ 5 * (η / 4) * c_tr := by nlinarith only [hεη, hctr_pos]
      nlinarith only [h1, h2, h3, h4, hη_pos, hε_pos, hctr_pos, Nat.cast_nonneg (α := ℝ) dj]
    have hmul := mul_le_mul_of_nonneg_left hts zero_le_two
    calc 2 * ∑' k : ℕ, (norm2 (jetCubTerm A d wj (unitS A d wj) (k + N)) +
          norm2 (jetCubTerm A d rj (sgn • unitS A d rj) (k + N)))
        ≤ 2 * (2 * C_rt * (Real.exp (-(4 * η - 5 * ε) * (N : ℝ)) / (1 - Real.exp (-(4 * η - 5 * ε))))) := hmul
      _ = 4 * (4 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε) / (1 - Real.exp (-(4 * η - 5 * ε))) *
          (B₀ ^ 9 * Real.exp (-(4 * η - 5 * ε) * (N : ℝ))) := by dsimp only [C_rt]; ring
      _ ≤ 4 * (4 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε) / (1 - Real.exp (-(4 * η - 5 * ε))) *
          (K₀ ^ 9 * Real.exp (4 * η) * Real.exp (-c_R * (dj : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_comb (by have := one_le_scheduleMaxK d; positivity)
      _ = C_tl * Real.exp (-c_R * (dj : ℝ)) := by dsimp only [C_tl]; ring
  exact hsplit.trans (by linarith only [hhead_bd, htail_bd, Real.exp_nonneg (-c_R * (dj : ℝ))])

/-! ### 4. Main exponential comparison for `shearObs` along inserted orbits -/

lemma shearObs_exp_comparison_along_inserted {A : ℝ} {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {X N : Set (Fin d.period × RadianTorus)} {S : RepeatedClosingSetup A d X N}
    (U : UniformInsertedOrbitBounds S) (hz_reg : S.z ∈ scheduleRegSet A d) :
    ∃ C_o c_o : ℝ, 0 < C_o ∧ 0 < c_o ∧
      ∀ M : ℕ, 1 ≤ M → ∀ j : ℤ,
        let w := (S.P.i₀, radianLiftProj (S.w_lift M))
        |shearObs B A d (orbitAt A d w j) - shearObs B A d (refOrbit S M j)| ≤
          C_o * Real.exp (-c_o * (refDist M S.n j : ℝ)) := by
  obtain ⟨C_sh, hCsh_pos, hsh_lip⟩ := shearJet2_c2_lip hB A d
  obtain ⟨η, hη_pos, _, hunif⟩ := uniform_jet_bounds_along_inserted U hz_reg
  obtain ⟨C_Q, c_Q, hCQ_pos, hcQ_pos, hQ_cmp⟩ := jetQuadCoeff_exp_comparison_along_inserted U hz_reg
  obtain ⟨C_R, c_R, hCR_pos, hcR_pos, hR_cmp⟩ := jetCubCoeff_exp_comparison_along_inserted U hz_reg
  set c_base : ℝ := min (min S.β_sh U.β_line) (min c_Q c_R)
  have hcbase_pos : 0 < c_base := lt_min (lt_min S.hβ_sh U.hβ_line) (lt_min hcQ_pos hcR_pos)
  set ε : ℝ := min (η / 4) (c_base / 700)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hεη : ε ≤ η / 4 := min_le_left _ _
  have hεη2 : ε ≤ η / 2 := hεη.trans (by linarith only [hη_pos])
  obtain ⟨K₀, hK0_ge1, hK0⟩ := hunif ε hε_pos hεη
  set L : ℝ := 4 + |A| * scheduleMaxK d
  set K_q : ℝ := 2 * (|A| * scheduleMaxK d) * L ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε))) + 1
  have hQd_pos : 0 < 1 - Real.exp (-(2 * η - ε)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hεη, hη_pos]))
  have hR_denom_pos : 0 < 1 - Real.exp (-(4 * η - 5 * ε)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hεη, hη_pos]))
  set C_qr : ℝ := max K_q (8 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε / (1 - Real.exp (-(4 * η - 5 * ε)))) * K₀ ^ 9 + 1
  have hCqr_ge1 : 1 ≤ C_qr := by
    have : 0 ≤ max K_q (8 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε / (1 - Real.exp (-(4 * η - 5 * ε)))) * K₀ ^ 9 := by
      have hKq_nn : 0 ≤ K_q := by have := one_le_scheduleMaxK d; dsimp only [K_q]; positivity
      exact mul_nonneg (le_trans hKq_nn (le_max_left _ _)) (by positivity)
    dsimp only [C_qr]; linarith only [this]
  set C_o : ℝ := C_sh * C_qr ^ 36 * (S.C_sh + 2 * U.C_line + C_Q + C_R)
  set c_o : ℝ := c_base / 2
  refine ⟨C_o, c_o, by have := S.hC_sh; have := U.hC_line; dsimp only [C_o]; positivity, by positivity, fun M hM j => ?_⟩
  set w := (S.P.i₀, radianLiftProj (S.w_lift M))
  set wj := orbitAt A d w j
  set rj := refOrbit S M j
  set dj := refDist M S.n j
  obtain ⟨⟨hwj_reg, hang_w, hcon_w⟩, ⟨hrj_reg, hang_r, hcon_r⟩⟩ := hK0 M hM j
  change |shearObs B A d wj - shearObs B A d rj| ≤ C_o * Real.exp (-c_o * (dj : ℝ))
  rw [shearObs_eq_unitS hwj_reg, shearObs_eq_unitS hrj_reg, (U.hshad M hM j).1]
  obtain ⟨sgn, hsgn, hv_diff⟩ := exists_sign_norm2_sub_le_two_mul_det2
    (unitU_unitS_spec hwj_reg).2.1 (unitU_unitS_spec hrj_reg).2.1
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hsgn3 : sgn ^ 3 = sgn := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hsgn_abs : |sgn ^ 3| = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hflip_r : (shearJet2 B (A * d.entry rj.1.val) rj.2.1 (unitS A d rj)
      (jetQuadCoeff A d rj (unitS A d rj)) (jetCubCoeff A d rj (unitS A d rj))).c2 =
      (shearJet2 B (A * d.entry rj.1.val) rj.2.1 (sgn • unitS A d rj)
        (jetQuadCoeff A d rj (sgn • unitS A d rj)) (jetCubCoeff A d rj (sgn • unitS A d rj))).c2 := by
    rw [jetQuadCoeff_smul, jetCubCoeff_smul, hsgn2, hsgn3, one_smul]
    rcases hsgn with rfl | rfl
    · simp
    · simp only [neg_one_smul]; exact (shearJet2_neg_c2 _ _ _ _ _ _).symm
  rw [hflip_r]
  set B₀ := K₀ * Real.exp (ε * (dj : ℝ))
  have hB0_ge1 : 1 ≤ B₀ := one_le_mul_of_one_le_of_one_le hK0_ge1 (Real.one_le_exp (by positivity))
  set M_QR := C_qr * Real.exp (9 * ε * (dj : ℝ))
  have hMQR_ge1 : 1 ≤ M_QR := one_le_mul_of_one_le_of_one_le hCqr_ge1 (Real.one_le_exp (by positivity))
  have hQR_bd : ∀ {x : Fin d.period × RadianTorus}, (hx : x ∈ scheduleRegSet A d) →
      (∀ k : ℕ, |det2 (unitU A d (orbitAt A d x (k : ℤ))) (unitS A d (orbitAt A d x (k : ℤ)))|⁻¹ ≤ B₀ * Real.exp (ε * (k : ℝ))) →
      (∀ l k : ℕ, l ≤ k → norm2 (matApp (cocycleStep A d x (l : ℤ) (k : ℤ)) (unitS A d (orbitAt A d x (l : ℤ)))) ≤
        B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ))) →
      norm2 (jetQuadCoeff A d x (unitS A d x)) ≤ M_QR ∧ norm2 (jetCubCoeff A d x (unitS A d x)) ≤ M_QR := fun {x} hx hang hcon => by
    have hq := (norm2_jetQuadCoeff_le hx hB0_ge1 hη_pos hε_pos hεη2 hang (fun k => by simpa [orbitAt_zero] using hcon 0 k (Nat.zero_le k))).2
    have hr := (norm2_jetCubCoeff_le hx hB0_ge1 hη_pos hε_pos hεη hang hcon).2
    have hB49 : B₀ ^ 4 ≤ B₀ ^ 9 := pow_le_pow_right₀ hB0_ge1 (by norm_num)
    have hB9 : B₀ ^ 9 = K₀ ^ 9 * Real.exp (9 * ε * (dj : ℝ)) := by
      dsimp only [B₀]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have hKq_nn : 0 ≤ K_q := by have := one_le_scheduleMaxK d; dsimp only [K_q]; positivity
    have hle1 : 2 * (|A| * scheduleMaxK d) * L ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε))) ≤ K_q := by
      dsimp only [K_q]; linarith only []
    constructor
    · calc norm2 (jetQuadCoeff A d x (unitS A d x))
          ≤ (2 * (|A| * scheduleMaxK d) * L ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε)))) * B₀ ^ 4 := by
            exact hq.trans_eq (by ring)
        _ ≤ K_q * B₀ ^ 9 := mul_le_mul hle1 hB49 (by positivity) hKq_nn
        _ ≤ C_qr * Real.exp (9 * ε * (dj : ℝ)) := by
            rw [hB9, show K_q * (K₀ ^ 9 * Real.exp (9 * ε * (dj : ℝ))) = (K_q * K₀ ^ 9) * Real.exp (9 * ε * (dj : ℝ)) by ring]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            have hmax := mul_le_mul_of_nonneg_right (le_max_left K_q (8 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε /
              (1 - Real.exp (-(4 * η - 5 * ε))))) (by positivity : 0 ≤ K₀ ^ 9)
            dsimp only [C_qr]; linarith only [hmax]
    · calc norm2 (jetCubCoeff A d x (unitS A d x))
          ≤ (8 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε / (1 - Real.exp (-(4 * η - 5 * ε)))) * B₀ ^ 9 := by
            exact hr.trans_eq (by ring)
        _ ≤ C_qr * Real.exp (9 * ε * (dj : ℝ)) := by
            rw [hB9, show (8 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε / (1 - Real.exp (-(4 * η - 5 * ε)))) *
              (K₀ ^ 9 * Real.exp (9 * ε * (dj : ℝ))) =
              ((8 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε / (1 - Real.exp (-(4 * η - 5 * ε)))) * K₀ ^ 9) *
                Real.exp (9 * ε * (dj : ℝ)) by ring]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            have hmax := mul_le_mul_of_nonneg_right (le_max_right K_q (8 * (|A| * scheduleMaxK d) * L ^ 3 * K_q * Real.exp ε /
              (1 - Real.exp (-(4 * η - 5 * ε))))) (by positivity : 0 ≤ K₀ ^ 9)
            dsimp only [C_qr]; linarith only [hmax]
  have hQRw := hQR_bd hwj_reg hang_w hcon_w
  have hQRr := hQR_bd hrj_reg hang_r hcon_r
  have hvr_n : norm2 (sgn • unitS A d rj) = 1 := by
    rw [norm2_smul', (unitU_unitS_spec hrj_reg).2.1, mul_one]; rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hQr_n : norm2 (jetQuadCoeff A d rj (sgn • unitS A d rj)) ≤ M_QR := by
    rw [jetQuadCoeff_smul, hsgn2, one_smul]; exact hQRr.1
  have hRr_n : norm2 (jetCubCoeff A d rj (sgn • unitS A d rj)) ≤ M_QR := by
    rw [jetCubCoeff_smul, norm2_smul', hsgn_abs, one_mul]; exact hQRr.2
  have hK_le : |A * d.entry rj.1.val| ≤ |A| * scheduleMaxK d := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg A)
  have hlip := hsh_lip hK_le wj.2.1 rj.2.1 (unitS A d wj) (sgn • unitS A d rj)
    (jetQuadCoeff A d wj (unitS A d wj)) (jetQuadCoeff A d rj (sgn • unitS A d rj))
    (jetCubCoeff A d wj (unitS A d wj)) (jetCubCoeff A d rj (sgn • unitS A d rj))
    hMQR_ge1 (unitU_unitS_spec hwj_reg).2.1 hvr_n hQRw.1 hQr_n hQRw.2 hRr_n
  have hd_q : dist wj.2.1 rj.2.1 ≤ S.C_sh * Real.exp (-c_base * (dj : ℝ)) :=
    (le_max_left _ _).trans ((U.hshad M hM j).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have : c_base ≤ S.β_sh := (min_le_left _ _).trans (min_le_left _ _)
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) dj])) S.hC_sh.le))
  have hd_v : norm2 (unitS A d wj - sgn • unitS A d rj) ≤ 2 * U.C_line * Real.exp (-c_base * (dj : ℝ)) := by
    have h1 : |det2 (unitS A d wj) (unitS A d rj)| ≤ U.C_line * Real.exp (-c_base * (dj : ℝ)) :=
      (U.hline M hM j).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have : c_base ≤ U.β_line := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) dj])) U.hC_line.le)
    exact (hv_diff.trans (mul_le_mul_of_nonneg_left h1 zero_le_two)).trans_eq (by ring)
  have hd_Q : norm2 (jetQuadCoeff A d wj (unitS A d wj) - jetQuadCoeff A d rj (sgn • unitS A d rj)) ≤
      C_Q * Real.exp (-c_base * (dj : ℝ)) := by
    rw [jetQuadCoeff_smul, hsgn2, one_smul]
    exact (hQ_cmp M hM j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have : c_base ≤ c_Q := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) dj])) hCQ_pos.le)
  have hd_R : norm2 (jetCubCoeff A d wj (unitS A d wj) - jetCubCoeff A d rj (sgn • unitS A d rj)) ≤
      C_R * Real.exp (-c_base * (dj : ℝ)) :=
    (hR_cmp M hM j sgn hsgn ((hv_diff.trans (mul_le_mul_of_nonneg_left (U.hline M hM j).1 zero_le_two)).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have : c_base ≤ c_R := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) dj])) hCR_pos.le)
  have hsum_d : dist wj.2.1 rj.2.1 + norm2 (unitS A d wj - sgn • unitS A d rj) +
      norm2 (jetQuadCoeff A d wj (unitS A d wj) - jetQuadCoeff A d rj (sgn • unitS A d rj)) +
      norm2 (jetCubCoeff A d wj (unitS A d wj) - jetCubCoeff A d rj (sgn • unitS A d rj)) ≤
      (S.C_sh + 2 * U.C_line + C_Q + C_R) * Real.exp (-c_base * (dj : ℝ)) := by
    have heq : (S.C_sh + 2 * U.C_line + C_Q + C_R) * Real.exp (-c_base * (dj : ℝ)) =
        S.C_sh * Real.exp (-c_base * (dj : ℝ)) + 2 * U.C_line * Real.exp (-c_base * (dj : ℝ)) +
        C_Q * Real.exp (-c_base * (dj : ℝ)) + C_R * Real.exp (-c_base * (dj : ℝ)) := by ring
    linarith only [hd_q, hd_v, hd_Q, hd_R, heq]
  have hM36 : M_QR ^ 36 = C_qr ^ 36 * Real.exp (324 * ε * (dj : ℝ)) := by
    dsimp only [M_QR]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  refine hlip.trans ((mul_le_mul_of_nonneg_left hsum_d (by positivity)).trans ?_)
  rw [hM36, show C_sh * (C_qr ^ 36 * Real.exp (324 * ε * (dj : ℝ))) * ((S.C_sh + 2 * U.C_line + C_Q + C_R) * Real.exp (-c_base * (dj : ℝ))) =
    C_o * (Real.exp (324 * ε * (dj : ℝ)) * Real.exp (-c_base * (dj : ℝ))) by dsimp only [C_o]; ring, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by have := S.hC_sh; have := U.hC_line; dsimp only [C_o]; positivity)
  have hε_cb : ε ≤ c_base / 700 := min_le_right _ _
  dsimp only [c_o]; nlinarith only [hε_cb, hcbase_pos, Nat.cast_nonneg (α := ℝ) dj]

end SmallParameterStandardMap.Rigidity.R09
