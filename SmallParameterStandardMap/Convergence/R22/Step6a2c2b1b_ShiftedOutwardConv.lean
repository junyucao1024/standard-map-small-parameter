module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b1a_OutwardFormsAndD2Lim

@[expose] public section

/-!
# R22 Step 6a2c2b1b: Shifted Fast-State Convergence & Fixed-Window `(A_out, DA_out)` Limits

Second half of `Step6a2c2b1`:
1. `shifted_fast_state_converges`: displacing a fast-state-converging reference sequence
   `z₀ n → (i₀, s₀, q₀, p₀)` by `(du_n, dv_n) → matApp (actionFrame s₀) (dq, dp)` shifts the
   fast-state limit to `(i₀, s₀, q₀ + dq, p₀ + dp)`.
2. `outward_A_DA_converges`: propagates fast-state convergence across arbitrary integer shifts
   `k_sh : ℤ` and proves entrywise convergence of `outwardStepMat` and `outwardStepD2` to
   `B_in * invStepDerivMat(D) * B_in⁻¹`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-- Displacing a fast-state-converging reference sequence `z₀ n → (i₀, s₀, q₀, p₀)` by
`(du_n, dv_n) → matApp (actionFrame s₀) (dq, dp)` shifts the fast-state limit to
`(i₀, s₀, q₀ + dq, p₀ + dp)`. -/
lemma shifted_fast_state_converges {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h_mult (ks n))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    {z₀ z : ℕ → Torus} {i₀ : Bool} {s₀ q₀ p₀ dq dp : ℝ} (hs₀ : s₀ ≠ 0) (hs₀_le : |s₀| ≤ C)
    (hsh₀ : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (z₀ n) = i₀)
    (hsh_eq : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (z n) = (F.sec (ks n)).sheet (z₀ n))
    (hs₀_lim : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)) atTop (𝓝 s₀))
    (hq₀_lim : Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)
      ((2 * Real.pi * (F.phaseLift (ks n) (z₀ n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
      atTop (𝓝 (q₀ : RadianCircle)))
    (hp₀_lim : Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)
      let q_r := 2 * Real.pi * (F.phaseLift (ks n) (z₀ n) + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)) : ℝ) :
        RadianCircle)) atTop (𝓝 (p₀ : RadianCircle)))
    {m_int : ℕ → ℤ}
    (hdisp : Tendsto (fun n =>
      (F.phaseLift (ks n) (z n) + (m_int n : ℝ) - F.phaseLift (ks n) (z₀ n),
       (F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)))
      atTop (𝓝 (matApp (actionFrame s₀) (dq, dp)))) :
    (∀ᶠ n in atTop, (F.sec (ks n)).sheet (z n) = i₀) ∧
    Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (z n)) atTop (𝓝 s₀) ∧
    Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (z n)
      ((2 * Real.pi * (F.phaseLift (ks n) (z n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
      atTop (𝓝 ((q₀ + dq : ℝ) : RadianCircle)) ∧
    Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (z n)
      let q_r := 2 * Real.pi * (F.phaseLift (ks n) (z n) + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet (z n)) ((F.sec (ks n)).energy (z n)) : ℝ) :
        RadianCircle)) atTop (𝓝 ((p₀ + dp : ℝ) : RadianCircle)) := by
  have hsh_z : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (z n) = i₀ := by
    filter_upwards [hsh₀, hsh_eq] with n h1 h2; rw [h2, h1]
  have hdu_lim : Tendsto (fun n => F.phaseLift (ks n) (z n) + (m_int n : ℝ) - F.phaseLift (ks n) (z₀ n))
      atTop (𝓝 (dq / (2 * Real.pi))) := by
    have h1 := (continuous_fst.tendsto _).comp hdisp
    have hval : (matApp (actionFrame s₀) (dq, dp)).1 = dq / (2 * Real.pi) := by
      simp [matApp, actionFrame, div_eq_mul_inv, mul_comm]
    rw [hval] at h1; exact h1
  have hdv_lim : Tendsto (fun n => (F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n))
      atTop (𝓝 (s₀ * (dq - dp) / (2 * Real.pi))) := by
    have h1 := (continuous_snd.tendsto _).comp hdisp
    have heq : (matApp (actionFrame s₀) (dq, dp)).2 = s₀ * (dq - dp) / (2 * Real.pi) := by
      simp [matApp, actionFrame]; ring
    rw [heq] at h1; exact h1
  have hs_z : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (z n)) atTop (𝓝 s₀) := by
    have hdiff : Tendsto (fun n => h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)))
        atTop (𝓝 0) := by
      simpa using hh_lim.mul hdv_lim
    have hsum := hs₀_lim.add hdiff
    simp only [add_zero] at hsum
    exact hsum.congr fun n => by simp only [ReturnSection.action]; ring
  have hsame_sign : ∀ᶠ n in atTop,
      ((F.sec (ks n)).action (h_mult (ks n)) (z n) < 0 ↔ (F.sec (ks n)).action (h_mult (ks n)) (z₀ n) < 0) ∧
      (0 < (F.sec (ks n)).energy (z n) ↔ 0 < (F.sec (ks n)).energy (z₀ n)) ∧
      (F.sec (ks n)).energy (z n) ≠ 0 ∧ (F.sec (ks n)).energy (z₀ n) ≠ 0 ∧
      |h_mult (ks n) * (F.sec (ks n)).energy (z n)| < 2 * C ∧
      |h_mult (ks n) * (F.sec (ks n)).energy (z₀ n)| < 2 * C := by
    have hCpos : 0 < C := lt_of_lt_of_le (abs_pos.mpr hs₀) hs₀_le
    rcases lt_or_gt_of_ne hs₀ with hneg | hpos
    · filter_upwards [hs_z.eventually (Iio_mem_nhds hneg), hs₀_lim.eventually (Iio_mem_nhds hneg),
        hs_z.eventually (Ioi_mem_nhds (show -2 * C < s₀ by linarith [(abs_le.mp hs₀_le).1])),
        hs₀_lim.eventually (Ioi_mem_nhds (show -2 * C < s₀ by linarith [(abs_le.mp hs₀_le).1])),
        hh_pos] with n h1 h2 h3 h4 hh
      dsimp only [ReturnSection.action] at h1 h2 h3 h4
      have hw1 : (F.sec (ks n)).energy (z n) < 0 := by nlinarith
      have hw2 : (F.sec (ks n)).energy (z₀ n) < 0 := by nlinarith
      refine ⟨⟨fun _ => h2, fun _ => h1⟩,
        ⟨fun h => absurd h (not_lt.mpr hw1.le), fun h => absurd h (not_lt.mpr hw2.le)⟩,
        hw1.ne, hw2.ne,
        abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · filter_upwards [hs_z.eventually (Ioi_mem_nhds hpos), hs₀_lim.eventually (Ioi_mem_nhds hpos),
        hs_z.eventually (Iio_mem_nhds (show s₀ < 2 * C by linarith [(abs_le.mp hs₀_le).2])),
        hs₀_lim.eventually (Iio_mem_nhds (show s₀ < 2 * C by linarith [(abs_le.mp hs₀_le).2])),
        hh_pos] with n h1 h2 h3 h4 hh
      dsimp only [ReturnSection.action] at h1 h2 h3 h4
      have hw1 : 0 < (F.sec (ks n)).energy (z n) := by nlinarith
      have hw2 : 0 < (F.sec (ks n)).energy (z₀ n) := by nlinarith
      refine ⟨⟨fun h => absurd h (not_lt.mpr h1.le), fun h => absurd h (not_lt.mpr h2.le)⟩,
        ⟨fun _ => hw2, fun _ => hw1⟩, hw1.ne', hw2.ne',
        abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have h2pi_du : Tendsto (fun n => 2 * Real.pi * (F.phaseLift (ks n) (z n) + (m_int n : ℝ) - F.phaseLift (ks n) (z₀ n)))
      atTop (𝓝 dq) := by
    have h1 := (tendsto_const_nhds (x := 2 * Real.pi)).mul hdu_lim
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  have hmk_cont : Continuous (fun r : ℝ => (r : RadianCircle)) := QuotientAddGroup.continuous_mk
  have hq_z : Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (z n)
      ((2 * Real.pi * (F.phaseLift (ks n) (z n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
      atTop (𝓝 ((q₀ + dq : ℝ) : RadianCircle)) := by
    have hadd := hq₀_lim.add ((hmk_cont.tendsto dq).comp h2pi_du)
    have hlim_eq : (q₀ : RadianCircle) + (dq : RadianCircle) = ((q₀ + dq : ℝ) : RadianCircle) :=
      (QuotientAddGroup.mk_add _ q₀ dq).symm
    rw [hlim_eq] at hadd
    refine hadd.congr' ?_
    filter_upwards [hsame_sign] with n hsn
    change ((_ : ℝ) : RadianCircle) + ((_ : ℝ) : RadianCircle) = ((_ : ℝ) : RadianCircle)
    rw [← QuotientAddGroup.mk_add]
    have hiff : (if (F.sec (ks n)).action (h_mult (ks n)) (z n) < 0 then (1 / 2 : ℝ) else 0) =
        (if (F.sec (ks n)).action (h_mult (ks n)) (z₀ n) < 0 then (1 / 2 : ℝ) else 0) := by
      by_cases h : (F.sec (ks n)).action (h_mult (ks n)) (z₀ n) < 0
      · simp [h, hsn.1.mpr h]
      · simp [h, mt hsn.1.mp h]
    rw [hiff, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-m_int n, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg]; ring
  have hdelay_diff : Tendsto (fun n =>
      2 * Real.pi * (F.delay (ks n) ((F.sec (ks n)).sheet (z n)) ((F.sec (ks n)).energy (z n)) -
        F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n))))
      atTop (𝓝 (dq - dp)) := by
    obtain ⟨c_del, c_exp, M_del, hc_pos, _, hgerm_ev⟩ := F.analytic_germs
    have hks_nhds : Tendsto ks atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_lim (Eventually.of_forall hks_pos)
    have hlog_ratio : Tendsto (fun n => (h_mult (ks n))⁻¹ *
        Real.log (1 + h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
          (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)))
        atTop (𝓝 ((dq - dp) / (2 * Real.pi))) := by
      let u_n : ℕ → ℝ := fun n =>
        h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
          (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)
      have hu_lim : Tendsto u_n atTop (𝓝 0) := by
        have h1 := (hh_lim.mul hdv_lim).div hs₀_lim hs₀
        have h0 : (0 : ℝ) * (s₀ * (dq - dp) / (2 * Real.pi)) / s₀ = 0 := by ring
        rw [h0] at h1; exact h1
      have hratio : Tendsto (fun n => (u_n n) / h_mult (ks n)) atTop (𝓝 ((dq - dp) / (2 * Real.pi))) := by
        have h1 := hdv_lim.div hs₀_lim hs₀
        have hval : s₀ * (dq - dp) / (2 * Real.pi) / s₀ = (dq - dp) / (2 * Real.pi) := by field_simp [hs₀]
        rw [hval] at h1
        refine h1.congr' ?_
        filter_upwards [hh_pos] with n hh
        dsimp [u_n]; field_simp [hh.ne']
      have hlog1 : Tendsto (fun t : ℝ => Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
        have hadd1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
        have hlg : HasDerivAt Real.log (1 : ℝ)⁻¹ ((1 : ℝ) + 0) := by
          rw [add_zero]; exact Real.hasDerivAt_log (by norm_num)
        have hd := hlg.comp 0 hadd1
        rw [hasDerivAt_iff_tendsto_slope, inv_one, mul_one] at hd
        exact hd.congr fun t => by simp [slope_def_field, Function.comp_def]
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, hlog_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlog1 (ε / (2 * (|(dq - dp) / (2 * Real.pi)| + 1))) (by positivity)
      obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hu_lim.eventually (Metric.ball_mem_nhds 0 hδ))
      obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hratio.eventually (Metric.ball_mem_nhds _ (show 0 < min 1 (ε / 2) by positivity)))
      obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp hh_pos
      refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
      have hu_lt : |u_n n| < δ := by simpa [Real.dist_eq] using hN1 n (le_of_max_le_left hn)
      have hr_lt : |u_n n / h_mult (ks n) - (dq - dp) / (2 * Real.pi)| < min 1 (ε / 2) := by
        simpa [Real.dist_eq] using hN2 n (le_of_max_le_left (le_of_max_le_right hn))
      have hr_abs : |u_n n / h_mult (ks n)| ≤ |(dq - dp) / (2 * Real.pi)| + 1 := by
        have := abs_sub_abs_le_abs_sub (u_n n / h_mult (ks n)) ((dq - dp) / (2 * Real.pi))
        linarith [hr_lt.trans_le (min_le_left _ _)]
      rw [Real.dist_eq]
      by_cases hu0 : u_n n = 0
      · have h0 : (h_mult (ks n))⁻¹ * Real.log (1 + u_n n) = u_n n / h_mult (ks n) := by simp [hu0]
        rw [h0]; exact hr_lt.trans_le ((min_le_right _ _).trans (by linarith))
      · have hrew : (h_mult (ks n))⁻¹ * Real.log (1 + u_n n) = (Real.log (1 + u_n n) / u_n n) * (u_n n / h_mult (ks n)) := by
          field_simp [hu0, (hN3 n (le_of_max_le_right (le_of_max_le_right hn))).ne']
        rw [hrew]
        have hlg : |Real.log (1 + u_n n) / u_n n - 1| < ε / (2 * (|(dq - dp) / (2 * Real.pi)| + 1)) := by
          simpa [Real.dist_eq] using hlog_bd (mem_compl_singleton_iff.mpr hu0) (by simpa [Real.dist_eq] using hu_lt)
        have htri : (Real.log (1 + u_n n) / u_n n) * (u_n n / h_mult (ks n)) - (dq - dp) / (2 * Real.pi) =
            (Real.log (1 + u_n n) / u_n n - 1) * (u_n n / h_mult (ks n)) +
            (u_n n / h_mult (ks n) - (dq - dp) / (2 * Real.pi)) := by ring
        rw [htri]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_mul]
        have h1 : |Real.log (1 + u_n n) / u_n n - 1| * |u_n n / h_mult (ks n)| < ε / 2 := by
          have hpos_d : 0 < |(dq - dp) / (2 * Real.pi)| + 1 := by positivity
          calc |Real.log (1 + u_n n) / u_n n - 1| * |u_n n / h_mult (ks n)|
              ≤ |Real.log (1 + u_n n) / u_n n - 1| * (|(dq - dp) / (2 * Real.pi)| + 1) :=
                mul_le_mul_of_nonneg_left hr_abs (abs_nonneg _)
            _ < (ε / (2 * (|(dq - dp) / (2 * Real.pi)| + 1))) * (|(dq - dp) / (2 * Real.pi)| + 1) :=
                mul_lt_mul_of_pos_right hlg hpos_d
            _ = ε / 2 := by field_simp [hpos_d.ne']
        have h2 : |u_n n / h_mult (ks n) - (dq - dp) / (2 * Real.pi)| < ε / 2 :=
          hr_lt.trans_le (min_le_right _ _)
        linarith
    have hexp_zero : Tendsto (fun n => 2 * M_del * Real.exp (-c_exp / h_mult (ks n))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n => c_exp / h_mult (ks n)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun B => by
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hh_pos.and (hh_lim.eventually (Iio_mem_nhds (show 0 < c_exp / max 1 B by positivity))))
          exact ⟨N, fun n hn => by
            have ⟨hp, hlt⟩ := hN n hn
            have h1 := (lt_div_iff₀ (show 0 < max 1 B by positivity)).mp hlt
            exact (le_div_iff₀ hp).mpr (by nlinarith [le_max_right (1 : ℝ) B, h1])⟩
      have h0 : Tendsto (fun n => Real.exp (-(c_exp / h_mult (ks n)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv
      simpa [neg_div] using (tendsto_const_nhds (x := 2 * M_del)).mul h0
    have hdel_raw : Tendsto (fun n =>
        F.delay (ks n) ((F.sec (ks n)).sheet (z n)) ((F.sec (ks n)).energy (z n)) -
          F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)))
        atTop (𝓝 ((dq - dp) / (2 * Real.pi))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hmaj_lim : Tendsto (fun n => ‖(h_mult (ks n))⁻¹ *
          Real.log (1 + h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
            (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)) - (dq - dp) / (2 * Real.pi)‖ +
          2 * M_del * Real.exp (-c_exp / h_mult (ks n))) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hlog_ratio).add hexp_zero
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj_lim
      filter_upwards [hks_nhds.eventually hgerm_ev, hsame_sign, hsh_eq, hh_pos] with n hg hsn hsheq hh
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hsheq]
      have hd1 := hg.2.1 ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z n)) hsn.2.2.1 hsn.2.2.2.2.1
      have hd2 := hg.2.1 ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)) hsn.2.2.2.1 hsn.2.2.2.2.2
      have hj_eq : (if 0 < (F.sec (ks n)).energy (z n) then (F.sec (ks n)).sheet (z₀ n) else !(F.sec (ks n)).sheet (z₀ n)) =
          (if 0 < (F.sec (ks n)).energy (z₀ n) then (F.sec (ks n)).sheet (z₀ n) else !(F.sec (ks n)).sheet (z₀ n)) := by
        by_cases h : 0 < (F.sec (ks n)).energy (z₀ n)
        · simp [h, hsn.2.1.mpr h]
        · simp [h, mt hsn.2.1.mp h]
      rw [hj_eq] at hd1
      have hlog_eq : Real.log |(F.sec (ks n)).energy (z n)| - Real.log |(F.sec (ks n)).energy (z₀ n)| =
          Real.log (1 + h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
            (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)) := by
        rw [← Real.log_div (abs_ne_zero.mpr hsn.2.2.1) (abs_ne_zero.mpr hsn.2.2.2.1)]
        congr 1
        have hpos_r : 0 < (F.sec (ks n)).energy (z n) / (F.sec (ks n)).energy (z₀ n) := by
          by_cases h : 0 < (F.sec (ks n)).energy (z₀ n)
          · exact div_pos (hsn.2.1.mpr h) h
          · have hlt2 : (F.sec (ks n)).energy (z₀ n) < 0 := lt_of_le_of_ne (not_lt.mp h) hsn.2.2.2.1
            have hlt1 : (F.sec (ks n)).energy (z n) < 0 := lt_of_le_of_ne (not_lt.mp (mt hsn.2.1.mp h)) hsn.2.2.1
            exact div_pos_of_neg_of_neg hlt1 hlt2
        rw [← abs_div, abs_of_pos hpos_r]
        simp only [ReturnSection.action]; field_simp [hh.ne', hsn.2.2.2.1]; ring
      have hdiff_d : |F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z n)) -
          F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)) -
          (h_mult (ks n))⁻¹ * Real.log (1 + h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
            (F.sec (ks n)).action (h_mult (ks n)) (z₀ n))| ≤ 2 * M_del * Real.exp (-c_exp / h_mult (ks n)) := by
        rw [← hlog_eq]
        have hrew : F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z n)) -
            F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)) -
            (h_mult (ks n))⁻¹ * (Real.log |(F.sec (ks n)).energy (z n)| - Real.log |(F.sec (ks n)).energy (z₀ n)|) =
            (F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z n)) -
              (c_del (ks n) ((F.sec (ks n)).sheet (z₀ n)) (if 0 < (F.sec (ks n)).energy (z₀ n) then (F.sec (ks n)).sheet (z₀ n) else !(F.sec (ks n)).sheet (z₀ n)) +
                (h_mult (ks n))⁻¹ * Real.log |(F.sec (ks n)).energy (z n)|)) -
            (F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)) -
              (c_del (ks n) ((F.sec (ks n)).sheet (z₀ n)) (if 0 < (F.sec (ks n)).energy (z₀ n) then (F.sec (ks n)).sheet (z₀ n) else !(F.sec (ks n)).sheet (z₀ n)) +
                (h_mult (ks n))⁻¹ * Real.log |(F.sec (ks n)).energy (z₀ n)|)) := by ring
        rw [hrew]; exact (abs_sub _ _).trans (by linarith)
      have htri := abs_add_le
        ((h_mult (ks n))⁻¹ * Real.log (1 + h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
          (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)) - (dq - dp) / (2 * Real.pi))
        (F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z n)) -
          F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)) -
          (h_mult (ks n))⁻¹ * Real.log (1 + h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
            (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)))
      have heq_sub : F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z n)) -
          F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)) - (dq - dp) / (2 * Real.pi) =
          ((h_mult (ks n))⁻¹ * Real.log (1 + h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
            (F.sec (ks n)).action (h_mult (ks n)) (z₀ n)) - (dq - dp) / (2 * Real.pi)) +
          (F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z n)) -
            F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n)) -
            (h_mult (ks n))⁻¹ * Real.log (1 + h_mult (ks n) * ((F.sec (ks n)).energy (z n) - (F.sec (ks n)).energy (z₀ n)) /
              (F.sec (ks n)).action (h_mult (ks n)) (z₀ n))) := by ring
      rw [heq_sub]; linarith
    have h1 := (tendsto_const_nhds (x := 2 * Real.pi)).mul hdel_raw
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  have hp_z : Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (z n)
      let q_r := 2 * Real.pi * (F.phaseLift (ks n) (z n) + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet (z n)) ((F.sec (ks n)).energy (z n)) : ℝ) :
        RadianCircle)) atTop (𝓝 ((p₀ + dp : ℝ) : RadianCircle)) := by
    have hdp_diff : Tendsto (fun n =>
        2 * Real.pi * (F.phaseLift (ks n) (z n) + (m_int n : ℝ) - F.phaseLift (ks n) (z₀ n)) -
        2 * Real.pi * (F.delay (ks n) ((F.sec (ks n)).sheet (z n)) ((F.sec (ks n)).energy (z n)) -
          F.delay (ks n) ((F.sec (ks n)).sheet (z₀ n)) ((F.sec (ks n)).energy (z₀ n))))
        atTop (𝓝 dp) := by
      simpa using h2pi_du.sub hdelay_diff
    have hadd := hp₀_lim.add ((hmk_cont.tendsto dp).comp hdp_diff)
    have hlim_eq : (p₀ : RadianCircle) + (dp : RadianCircle) = ((p₀ + dp : ℝ) : RadianCircle) :=
      (QuotientAddGroup.mk_add _ p₀ dp).symm
    rw [hlim_eq] at hadd
    refine hadd.congr' ?_
    filter_upwards [hsame_sign] with n hsn
    change ((_ : ℝ) : RadianCircle) + ((_ : ℝ) : RadianCircle) = ((_ : ℝ) : RadianCircle)
    rw [← QuotientAddGroup.mk_add]
    have hiff : (if (F.sec (ks n)).action (h_mult (ks n)) (z n) < 0 then (1 / 2 : ℝ) else 0) =
        (if (F.sec (ks n)).action (h_mult (ks n)) (z₀ n) < 0 then (1 / 2 : ℝ) else 0) := by
      by_cases h : (F.sec (ks n)).action (h_mult (ks n)) (z₀ n) < 0
      · simp [h, hsn.1.mpr h]
      · simp [h, mt hsn.1.mp h]
    rw [hiff, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-m_int n, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg]; ring
  exact ⟨hsh_z, hs_z, hq_z, hp_z⟩

/-- **Fixed-window outward `(A_out, DA_out)` convergence (`R22` L123–136):**
for any subsequence `σ` along which an entry orbit `orb_rc n` starts at `o_anchor (σ n)` with
fast-state limit matching `EA.C_canon.Γ 0 t_lim` and fixed integer shift `k_sh : ℤ` to
`o_entry n = if EA.S.inwardFwd then o_anchor (σ n) + k_sh else o_anchor (σ n) - k_sh`, both
`outwardStepMat` and `outwardStepD2` at every fixed outward step `m : ℕ` converge entrywise to the
`B_in`-conjugated canonical `invStepDerivMat` and `invStepDerivMatD`. -/
theorem outward_A_DA_converges {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {t_lim : ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ) (k_sh : ℤ)
    {orb_rc : ℕ → ℤ → Torus}
    (horb_good : ∀ᶠ n in atTop, ∀ t : ℤ, orb_rc n t ∈ F.goodCarrier (EA.S.ks (σ n)))
    (horb_step : ∀ᶠ n in atTop, ∀ t : ℤ, orb_rc n (t + 1) = (F.sec (EA.S.ks (σ n))).returnMap (orb_rc n t))
    (hsh_0 : ∀ᶠ n in atTop, (F.sec (EA.S.ks (σ n))).sheet (orb_rc n (EA.S.o_ext (σ n))) = EA.S.i₀)
    (hs_0 : Tendsto (fun n => (F.sec (EA.S.ks (σ n))).action (h_mult (EA.S.ks (σ n))) (orb_rc n (EA.S.o_ext (σ n))))
      atTop (𝓝 EA.S.s₀))
    (hq_0 : Tendsto (fun n =>
      let z := orb_rc n (EA.S.o_ext (σ n))
      let s := (F.sec (EA.S.ks (σ n))).action (h_mult (EA.S.ks (σ n))) z
      ((2 * Real.pi * (F.phaseLift (EA.S.ks (σ n)) z + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
      atTop (𝓝 ((if EA.S.inwardFwd then (EA.C_canon.Γ 0 t_lim).1 else -(EA.C_canon.Γ 0 t_lim).2 : ℝ) : RadianCircle)))
    (hp_0 : Tendsto (fun n =>
      let z := orb_rc n (EA.S.o_ext (σ n))
      let s := (F.sec (EA.S.ks (σ n))).action (h_mult (EA.S.ks (σ n))) z
      let q_r := 2 * Real.pi * (F.phaseLift (EA.S.ks (σ n)) z + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay (EA.S.ks (σ n)) ((F.sec (EA.S.ks (σ n))).sheet z) ((F.sec (EA.S.ks (σ n))).energy z) : ℝ) :
        RadianCircle))
      atTop (𝓝 ((if EA.S.inwardFwd then (EA.C_canon.Γ 0 t_lim).2 else -(EA.C_canon.Γ 0 t_lim).1 : ℝ) : RadianCircle)))
    (hK_all : ∀ j : ℤ,
      let sh_j : Bool := if 0 < EA.S.s₀ then EA.S.i₀ else if j % 2 = 0 then EA.S.i₀ else !EA.S.i₀
      EA.A * EA.d.entry ((EA.i_sched.val : ℤ) + j).natAbs =
        2 * Real.pi * (sheetD EA.S.D_plus EA.S.D_minus
          (if EA.S.inwardFwd then sh_j else if 0 < EA.S.s₀ then sh_j else !sh_j) / |EA.S.s₀|)) :
    let B := inwardFrame EA.S.s₀ EA.S.inwardFwd
    let o_entry : ℕ → ℤ := fun n => if EA.S.inwardFwd then EA.S.o_ext (σ n) + k_sh else EA.S.o_ext (σ n) - k_sh
    ∀ m : ℕ,
      let z_cur := scheduleTwoSidedOrb EA.A EA.d ((EA.i_sched.val : ℤ) + k_sh) (EA.C_canon.Γ k_sh t_lim) (-(m : ℤ))
      let idx := (EA.i_sched.val : ℤ) + k_sh - ((m + 1 : ℕ) : ℤ)
      (∀ a b : Fin 2,
        Tendsto (fun n => outwardStepMat F (EA.S.ks (σ n)) (orb_rc n) (o_entry n) EA.S.inwardFwd m a b)
          atTop (𝓝 ((B * invStepDerivMat EA.A EA.d idx z_cur * B⁻¹) a b))) ∧
      (∀ v : ℝ × ℝ, ∀ a b : Fin 2,
        Tendsto (fun n => outwardStepD2 F (EA.S.ks (σ n)) (orb_rc n) (o_entry n) EA.S.inwardFwd m v a b)
          atTop (𝓝 ((B * invStepDerivMatD EA.A EA.d idx z_cur (matApp B⁻¹ v) * B⁻¹) a b))) := by
  intro B o_entry
  let ks' : ℕ → ℝ := fun n => EA.S.ks (σ n)
  have hks'_pos : ∀ n, 0 < ks' n := fun n => EA.S.hks_pos (σ n)
  have hks'_lim : Tendsto ks' atTop (𝓝 0) := EA.S.hks_lim.comp hσ.tendsto_atTop
  have hDp' : Tendsto (fun n => normSlope d_plus b (ks' n)) atTop (𝓝 EA.S.D_plus) :=
    EA.S.hDp.comp hσ.tendsto_atTop
  have hDm' : Tendsto (fun n => normSlope d_minus b (ks' n)) atTop (𝓝 EA.S.D_minus) :=
    EA.S.hDm.comp hσ.tendsto_atTop
  have hh_lim' : Tendsto (fun n => h_mult (ks' n)) atTop (𝓝 0) := EA.S.hh_lim.comp hσ.tendsto_atTop
  have hks_nhds : Tendsto ks' atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks'_lim (Eventually.of_forall hks'_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  let sh_at : ℤ → Bool := fun j =>
    if 0 < EA.S.s₀ then EA.S.i₀ else if j % 2 = 0 then EA.S.i₀ else !EA.S.i₀
  let qp_at : ℤ → ℝ × ℝ := fun j =>
    let z := EA.C_canon.Γ j t_lim
    if EA.S.inwardFwd then z else matApp reversalFrame z
  have hsh_step : ∀ j : ℤ, (if 0 < EA.S.s₀ then sh_at j else !(sh_at j)) = sh_at (j + 1) ∧
      (if 0 < EA.S.s₀ then sh_at j else !(sh_at j)) = sh_at (j - 1) := fun j => by
    dsimp only [sh_at]
    by_cases hs : 0 < EA.S.s₀
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      by_cases hj : j % 2 = 0
      · have h1 : (j + 1) % 2 ≠ 0 := by omega
        have h2 : (j - 1) % 2 ≠ 0 := by omega
        simp [hj, h1, h2]
      · have h1 : (j + 1) % 2 = 0 := by omega
        have h2 : (j - 1) % 2 = 0 := by omega
        simp [hj, h1, h2]
  have hΓ_step : ∀ j : ℤ, EA.C_canon.Γ (j + 1) t_lim =
      scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) (EA.C_canon.Γ j t_lim) :=
    fun j => EA.C_canon.transport j t_lim
  have hΓ_prev : ∀ j : ℤ, EA.C_canon.Γ (j - 1) t_lim =
      scheduleLiftInv EA.A EA.d ((EA.i_sched.val : ℤ) + (j - 1)) (EA.C_canon.Γ j t_lim) := fun j => by
    have h1 := hΓ_step (j - 1); rw [sub_add_cancel] at h1
    rw [h1]; unfold scheduleLiftInv scheduleLift; ext <;> simp
  -- Propagate fast-state convergence to every integer inward index `j : ℤ`
  have hfast_all : ∀ j : ℤ,
      let z_n : ℕ → Torus := fun n => orb_rc n (if EA.S.inwardFwd then EA.S.o_ext (σ n) + j else EA.S.o_ext (σ n) - j)
      (∀ᶠ n in atTop, (F.sec (ks' n)).sheet (z_n n) = sh_at j) ∧
      Tendsto (fun n => (F.sec (ks' n)).action (h_mult (ks' n)) (z_n n)) atTop (𝓝 EA.S.s₀) ∧
      Tendsto (fun n =>
        let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_n n)
        ((2 * Real.pi * (F.phaseLift (ks' n) (z_n n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
        atTop (𝓝 ((qp_at j).1 : RadianCircle)) ∧
      Tendsto (fun n =>
        let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_n n)
        let q_r := 2 * Real.pi * (F.phaseLift (ks' n) (z_n n) + if s < 0 then (1 / 2 : ℝ) else 0)
        ((q_r - 2 * Real.pi * F.delay (ks' n) ((F.sec (ks' n)).sheet (z_n n)) ((F.sec (ks' n)).energy (z_n n)) : ℝ) :
          RadianCircle)) atTop (𝓝 ((qp_at j).2 : RadianCircle)) := by
    have hbase : (∀ᶠ n in atTop, (F.sec (ks' n)).sheet (orb_rc n (EA.S.o_ext (σ n))) = sh_at 0) ∧
        Tendsto (fun n => (F.sec (ks' n)).action (h_mult (ks' n)) (orb_rc n (EA.S.o_ext (σ n)))) atTop (𝓝 EA.S.s₀) ∧
        Tendsto (fun n =>
          let z := orb_rc n (EA.S.o_ext (σ n)); let s := (F.sec (ks' n)).action (h_mult (ks' n)) z
          ((2 * Real.pi * (F.phaseLift (ks' n) z + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
          atTop (𝓝 ((qp_at 0).1 : RadianCircle)) ∧
        Tendsto (fun n =>
          let z := orb_rc n (EA.S.o_ext (σ n)); let s := (F.sec (ks' n)).action (h_mult (ks' n)) z
          let q_r := 2 * Real.pi * (F.phaseLift (ks' n) z + if s < 0 then (1 / 2 : ℝ) else 0)
          ((q_r - 2 * Real.pi * F.delay (ks' n) ((F.sec (ks' n)).sheet z) ((F.sec (ks' n)).energy z) : ℝ) :
            RadianCircle)) atTop (𝓝 ((qp_at 0).2 : RadianCircle)) := by
      have hsh0 : sh_at 0 = EA.S.i₀ := by dsimp [sh_at]; split_ifs <;> rfl
      have hq0 : (qp_at 0).1 = if EA.S.inwardFwd then (EA.C_canon.Γ 0 t_lim).1 else -(EA.C_canon.Γ 0 t_lim).2 := by
        dsimp [qp_at]; by_cases hfwd : EA.S.inwardFwd = true
        · simp [hfwd]
        · simp [Bool.eq_false_iff.mpr hfwd, matApp, reversalFrame]
      have hp0 : (qp_at 0).2 = if EA.S.inwardFwd then (EA.C_canon.Γ 0 t_lim).2 else -(EA.C_canon.Γ 0 t_lim).1 := by
        dsimp [qp_at]; by_cases hfwd : EA.S.inwardFwd = true
        · simp [hfwd]
        · simp [Bool.eq_false_iff.mpr hfwd, matApp, reversalFrame]
      rw [hsh0, hq0, hp0]; exact ⟨hsh_0, hs_0, hq_0, hp_0⟩
    have hstep_pos : ∀ j : ℤ,
        let z_j : ℕ → Torus := fun n => orb_rc n (if EA.S.inwardFwd then EA.S.o_ext (σ n) + j else EA.S.o_ext (σ n) - j)
        let z_j1 : ℕ → Torus := fun n => orb_rc n (if EA.S.inwardFwd then EA.S.o_ext (σ n) + (j + 1) else EA.S.o_ext (σ n) - (j + 1))
        ((∀ᶠ n in atTop, (F.sec (ks' n)).sheet (z_j n) = sh_at j) ∧
         Tendsto (fun n => (F.sec (ks' n)).action (h_mult (ks' n)) (z_j n)) atTop (𝓝 EA.S.s₀) ∧
         Tendsto (fun n => let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_j n)
           ((2 * Real.pi * (F.phaseLift (ks' n) (z_j n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
           atTop (𝓝 ((qp_at j).1 : RadianCircle)) ∧
         Tendsto (fun n => let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_j n)
           let q_r := 2 * Real.pi * (F.phaseLift (ks' n) (z_j n) + if s < 0 then (1 / 2 : ℝ) else 0)
           ((q_r - 2 * Real.pi * F.delay (ks' n) ((F.sec (ks' n)).sheet (z_j n)) ((F.sec (ks' n)).energy (z_j n)) : ℝ) :
             RadianCircle)) atTop (𝓝 ((qp_at j).2 : RadianCircle))) →
        ((∀ᶠ n in atTop, (F.sec (ks' n)).sheet (z_j1 n) = sh_at (j + 1)) ∧
         Tendsto (fun n => (F.sec (ks' n)).action (h_mult (ks' n)) (z_j1 n)) atTop (𝓝 EA.S.s₀) ∧
         Tendsto (fun n => let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_j1 n)
           ((2 * Real.pi * (F.phaseLift (ks' n) (z_j1 n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
           atTop (𝓝 ((qp_at (j + 1)).1 : RadianCircle)) ∧
         Tendsto (fun n => let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_j1 n)
           let q_r := 2 * Real.pi * (F.phaseLift (ks' n) (z_j1 n) + if s < 0 then (1 / 2 : ℝ) else 0)
           ((q_r - 2 * Real.pi * F.delay (ks' n) ((F.sec (ks' n)).sheet (z_j1 n)) ((F.sec (ks' n)).energy (z_j1 n)) : ℝ) :
             RadianCircle)) atTop (𝓝 ((qp_at (j + 1)).2 : RadianCircle))) := by
      intro j z_j z_j1 ⟨hsh, hs, hq, hp⟩
      obtain ⟨_, hpr, _⟩ := centered_germ_limit_eventually F hks'_pos hks'_lim hDp' hDm' EA.S.hs₀ EA.S.hs₀_le
        (horb_good.mono fun n hg => hg _) hsh hs hq hp
      have hKj := hK_all j
      by_cases hfwd : EA.S.inwardFwd = true
      · simp only [hfwd, ↓reduceIte] at hKj
        have heq_fwd : ∀ᶠ n in atTop, z_j1 n = (F.sec (ks' n)).returnMap (z_j n) :=
          horb_step.mono fun n hst => by
            dsimp only [z_j, z_j1]; simp only [hfwd, ↓reduceIte]
            have := hst (EA.S.o_ext (σ n) + j); rwa [add_assoc] at this
        have hqp1 : (qp_at (j + 1)).1 = 2 * (qp_at j).1 - (qp_at j).2 +
              2 * Real.pi * (sheetD EA.S.D_plus EA.S.D_minus (sh_at j) / |EA.S.s₀|) * Real.sin (qp_at j).1 ∧
            (qp_at (j + 1)).2 = (qp_at j).1 := by
          dsimp only [qp_at]; simp only [hfwd, ↓reduceIte, hΓ_step j, scheduleLift]
          rw [← hKj]; exact ⟨by ring, trivial⟩
        refine ⟨by filter_upwards [hpr.1, heq_fwd] with n h1 h2; rw [h2, h1, (hsh_step j).1],
          hpr.2.1.congr' (heq_fwd.mono fun n h => by dsimp only; rw [h]),
          by rw [hqp1.1]; exact hpr.2.2.1.congr' (heq_fwd.mono fun n h => by dsimp only; rw [h]),
          by rw [hqp1.2]; exact hpr.2.2.2.1.congr' (heq_fwd.mono fun n h => by dsimp only; rw [h])⟩
      · have hfwd' : EA.S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
        simp only [hfwd', Bool.false_eq_true, ↓reduceIte] at hKj
        have heq_inv : ∀ᶠ n in atTop, z_j1 n = F.returnInv (ks' n) (z_j n) := by
          filter_upwards [horb_good, horb_step, hks_nhds.eventually hgerms] with n hg hst hge
          have h1 := (hge.2.2.2.2.2 (z_j1 n) (hg _)).2.2.1
          have h2 : z_j n = (F.sec (ks' n)).returnMap (z_j1 n) := by
            dsimp only [z_j, z_j1]; simp only [hfwd', Bool.false_eq_true, ↓reduceIte]
            have := hst (EA.S.o_ext (σ n) - (j + 1))
            rwa [show EA.S.o_ext (σ n) - (j + 1) + 1 = EA.S.o_ext (σ n) - j by ring] at this
          rw [h2, h1]
        have hqp1 : (qp_at (j + 1)).1 = (qp_at j).2 ∧
            (qp_at (j + 1)).2 = 2 * (qp_at j).2 - (qp_at j).1 +
              2 * Real.pi * (sheetD EA.S.D_plus EA.S.D_minus (if 0 < EA.S.s₀ then sh_at j else !(sh_at j)) / |EA.S.s₀|) *
                Real.sin (qp_at j).2 := by
          dsimp only [qp_at]; simp only [hfwd', Bool.false_eq_true, ↓reduceIte, hΓ_step j, matApp, reversalFrame, scheduleLift]
          rw [← hKj]
          refine ⟨by simp, ?_⟩
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [show (-1 : ℝ) * (EA.C_canon.Γ j t_lim).1 + 0 * (EA.C_canon.Γ j t_lim).2 = -(EA.C_canon.Γ j t_lim).1 by ring,
            Real.sin_neg]; ring
        refine ⟨by filter_upwards [hpr.2.2.2.2.1, heq_inv] with n h1 h2; rw [h2, h1, (hsh_step j).1],
          hpr.2.2.2.2.2.1.congr' (heq_inv.mono fun n h => by dsimp only; rw [h]),
          by rw [hqp1.1]; exact hpr.2.2.2.2.2.2.1.congr' (heq_inv.mono fun n h => by dsimp only; rw [h]),
          by rw [hqp1.2]; exact hpr.2.2.2.2.2.2.2.congr' (heq_inv.mono fun n h => by dsimp only; rw [h])⟩
    have hstep_neg : ∀ j : ℤ,
        let z_j : ℕ → Torus := fun n => orb_rc n (if EA.S.inwardFwd then EA.S.o_ext (σ n) + j else EA.S.o_ext (σ n) - j)
        let z_jm : ℕ → Torus := fun n => orb_rc n (if EA.S.inwardFwd then EA.S.o_ext (σ n) + (j - 1) else EA.S.o_ext (σ n) - (j - 1))
        ((∀ᶠ n in atTop, (F.sec (ks' n)).sheet (z_j n) = sh_at j) ∧
         Tendsto (fun n => (F.sec (ks' n)).action (h_mult (ks' n)) (z_j n)) atTop (𝓝 EA.S.s₀) ∧
         Tendsto (fun n => let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_j n)
           ((2 * Real.pi * (F.phaseLift (ks' n) (z_j n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
           atTop (𝓝 ((qp_at j).1 : RadianCircle)) ∧
         Tendsto (fun n => let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_j n)
           let q_r := 2 * Real.pi * (F.phaseLift (ks' n) (z_j n) + if s < 0 then (1 / 2 : ℝ) else 0)
           ((q_r - 2 * Real.pi * F.delay (ks' n) ((F.sec (ks' n)).sheet (z_j n)) ((F.sec (ks' n)).energy (z_j n)) : ℝ) :
             RadianCircle)) atTop (𝓝 ((qp_at j).2 : RadianCircle))) →
        ((∀ᶠ n in atTop, (F.sec (ks' n)).sheet (z_jm n) = sh_at (j - 1)) ∧
         Tendsto (fun n => (F.sec (ks' n)).action (h_mult (ks' n)) (z_jm n)) atTop (𝓝 EA.S.s₀) ∧
         Tendsto (fun n => let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_jm n)
           ((2 * Real.pi * (F.phaseLift (ks' n) (z_jm n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
           atTop (𝓝 ((qp_at (j - 1)).1 : RadianCircle)) ∧
         Tendsto (fun n => let s := (F.sec (ks' n)).action (h_mult (ks' n)) (z_jm n)
           let q_r := 2 * Real.pi * (F.phaseLift (ks' n) (z_jm n) + if s < 0 then (1 / 2 : ℝ) else 0)
           ((q_r - 2 * Real.pi * F.delay (ks' n) ((F.sec (ks' n)).sheet (z_jm n)) ((F.sec (ks' n)).energy (z_jm n)) : ℝ) :
             RadianCircle)) atTop (𝓝 ((qp_at (j - 1)).2 : RadianCircle))) := by
      intro j z_j z_jm ⟨hsh, hs, hq, hp⟩
      obtain ⟨_, hpr, _⟩ := centered_germ_limit_eventually F hks'_pos hks'_lim hDp' hDm' EA.S.hs₀ EA.S.hs₀_le
        (horb_good.mono fun n hg => hg _) hsh hs hq hp
      have hKjm := hK_all (j - 1)
      by_cases hfwd : EA.S.inwardFwd = true
      · simp only [hfwd, ↓reduceIte] at hKjm
        have heq_inv : ∀ᶠ n in atTop, z_jm n = F.returnInv (ks' n) (z_j n) := by
          filter_upwards [horb_good, horb_step, hks_nhds.eventually hgerms] with n hg hst hge
          have h1 := (hge.2.2.2.2.2 (z_jm n) (hg _)).2.2.1
          have h2 : z_j n = (F.sec (ks' n)).returnMap (z_jm n) := by
            dsimp only [z_j, z_jm]; simp only [hfwd, ↓reduceIte]
            have := hst (EA.S.o_ext (σ n) + (j - 1))
            rwa [show EA.S.o_ext (σ n) + (j - 1) + 1 = EA.S.o_ext (σ n) + j by ring] at this
          rw [h2, h1]
        have hsh_eq : (if 0 < EA.S.s₀ then sh_at j else !(sh_at j)) = sh_at (j - 1) := (hsh_step j).2
        have hqpm : (qp_at (j - 1)).1 = (qp_at j).2 ∧
            (qp_at (j - 1)).2 = 2 * (qp_at j).2 - (qp_at j).1 +
              2 * Real.pi * (sheetD EA.S.D_plus EA.S.D_minus (if 0 < EA.S.s₀ then sh_at j else !(sh_at j)) / |EA.S.s₀|) *
                Real.sin (qp_at j).2 := by
          dsimp only [qp_at]; simp only [hfwd, ↓reduceIte, hΓ_prev j, scheduleLiftInv, hsh_eq]
          rw [← hKjm]; exact ⟨trivial, by ring⟩
        refine ⟨by filter_upwards [hpr.2.2.2.2.1, heq_inv] with n h1 h2; rw [h2, h1, hsh_eq],
          hpr.2.2.2.2.2.1.congr' (heq_inv.mono fun n h => by dsimp only; rw [h]),
          by rw [hqpm.1]; exact hpr.2.2.2.2.2.2.1.congr' (heq_inv.mono fun n h => by dsimp only; rw [h]),
          by rw [hqpm.2]; exact hpr.2.2.2.2.2.2.2.congr' (heq_inv.mono fun n h => by dsimp only; rw [h])⟩
      · have hfwd' : EA.S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
        simp only [hfwd', Bool.false_eq_true, ↓reduceIte] at hKjm
        have heq_fwd : ∀ᶠ n in atTop, z_jm n = (F.sec (ks' n)).returnMap (z_j n) :=
          horb_step.mono fun n hst => by
            dsimp only [z_j, z_jm]; simp only [hfwd', Bool.false_eq_true, ↓reduceIte]
            have := hst (EA.S.o_ext (σ n) - j)
            rwa [show EA.S.o_ext (σ n) - j + 1 = EA.S.o_ext (σ n) - (j - 1) by ring] at this
        have hsh_eq_j : (if 0 < EA.S.s₀ then sh_at (j - 1) else !(sh_at (j - 1))) = sh_at j := by
          have := (hsh_step (j - 1)).1; rwa [sub_add_cancel] at this
        rw [hsh_eq_j] at hKjm
        have hqpm : (qp_at (j - 1)).1 = 2 * (qp_at j).1 - (qp_at j).2 +
              2 * Real.pi * (sheetD EA.S.D_plus EA.S.D_minus (sh_at j) / |EA.S.s₀|) * Real.sin (qp_at j).1 ∧
            (qp_at (j - 1)).2 = (qp_at j).1 := by
          dsimp only [qp_at]; simp only [hfwd', Bool.false_eq_true, ↓reduceIte, hΓ_prev j, matApp, reversalFrame, scheduleLiftInv]
          rw [← hKjm]
          refine ⟨?_, by simp⟩
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [show (0 : ℝ) * (EA.C_canon.Γ j t_lim).1 + -1 * (EA.C_canon.Γ j t_lim).2 = -(EA.C_canon.Γ j t_lim).2 by ring,
            Real.sin_neg]; ring
        refine ⟨by filter_upwards [hpr.1, heq_fwd] with n h1 h2; rw [h2, h1, (hsh_step j).2],
          hpr.2.1.congr' (heq_fwd.mono fun n h => by dsimp only; rw [h]),
          by rw [hqpm.1]; exact hpr.2.2.1.congr' (heq_fwd.mono fun n h => by dsimp only; rw [h]),
          by rw [hqpm.2]; exact hpr.2.2.2.1.congr' (heq_fwd.mono fun n h => by dsimp only; rw [h])⟩
    intro j
    induction j using Int.induction_on with
    | zero =>
      dsimp only
      have hz0 : ∀ n, (if EA.S.inwardFwd = true then EA.S.o_ext (σ n) + 0 else EA.S.o_ext (σ n) - 0) = EA.S.o_ext (σ n) :=
        fun n => by simp
      simpa only [hz0] using hbase
    | succ m ih => exact hstep_pos (m : ℤ) ih
    | pred m ih => exact hstep_neg (-(m : ℤ)) ih
  intro m
  let z_cur := scheduleTwoSidedOrb EA.A EA.d ((EA.i_sched.val : ℤ) + k_sh) (EA.C_canon.Γ k_sh t_lim) (-(m : ℤ))
  let idx := (EA.i_sched.val : ℤ) + k_sh - ((m + 1 : ℕ) : ℤ)
  have hz_cur_eq : z_cur = EA.C_canon.Γ (k_sh - (m : ℤ)) t_lim := by
    dsimp [z_cur]
    induction m with
    | zero => simp [scheduleTwoSidedOrb, scheduleLiftIter]
    | succ r ih =>
      have h1 : scheduleTwoSidedOrb EA.A EA.d ((EA.i_sched.val : ℤ) + k_sh) (EA.C_canon.Γ k_sh t_lim) (-((r + 1 : ℕ) : ℤ)) =
          scheduleLiftInv EA.A EA.d ((EA.i_sched.val : ℤ) + (k_sh - (r : ℤ) - 1))
            (scheduleTwoSidedOrb EA.A EA.d ((EA.i_sched.val : ℤ) + k_sh) (EA.C_canon.Γ k_sh t_lim) (-(r : ℤ))) := by
        cases r with
        | zero =>
          change scheduleLiftPast EA.A EA.d ((EA.i_sched.val : ℤ) + k_sh) 1 (EA.C_canon.Γ k_sh t_lim) = _
          simp only [scheduleLiftPast, scheduleTwoSidedOrb, scheduleLiftIter, Int.ofNat_zero, neg_zero]
          congr 1; ring
        | succ r' =>
          have heq1 : -((r' + 1 + 1 : ℕ) : ℤ) = Int.negSucc (r' + 1) := by omega
          have heq2 : -((r' + 1 : ℕ) : ℤ) = Int.negSucc r' := by omega
          rw [heq1, heq2]
          simp only [scheduleTwoSidedOrb, scheduleLiftPast]
          congr 1; push_cast; ring
      rw [h1, ih, ← hΓ_prev (k_sh - (r : ℤ))]; congr 1; push_cast; ring
  by_cases hfwd : EA.S.inwardFwd = true
  · have hfast_m1 := hfast_all (k_sh - ((m + 1 : ℕ) : ℤ))
    have hdate_eq : ∀ n, EA.S.o_ext (σ n) + (k_sh - ((m + 1 : ℕ) : ℤ)) = o_entry n - ((m + 1 : ℕ) : ℤ) := fun n => by
      dsimp [o_entry]; simp only [hfwd, ↓reduceIte]; ring
    simp only [hfwd, ↓reduceIte] at hfast_m1 ⊢
    obtain ⟨hsh_m1, hs_m1, hq_m1, hp_m1⟩ := hfast_m1
    have hlim_step := centered_germ_limit_eventually F hks'_pos hks'_lim hDp' hDm' EA.S.hs₀ EA.S.hs₀_le
      (horb_good.mono fun n hg => hg _) hsh_m1 hs_m1 hq_m1 hp_m1
    have hK_idx : EA.A * EA.d.entry idx.natAbs =
        2 * Real.pi * (sheetD EA.S.D_plus EA.S.D_minus (sh_at (k_sh - ((m + 1 : ℕ) : ℤ))) / |EA.S.s₀|) := by
      have h1 := hK_all (k_sh - ((m + 1 : ℕ) : ℤ))
      simp only [hfwd, ↓reduceIte] at h1
      have hidx_eq : (EA.i_sched.val : ℤ) + (k_sh - ((m + 1 : ℕ) : ℤ)) = idx := by dsimp [idx]; ring
      rwa [hidx_eq] at h1
    have hqp_prev_1 : (qp_at (k_sh - ((m + 1 : ℕ) : ℤ))).1 = z_cur.2 := by
      dsimp [qp_at]; simp only [hfwd, ↓reduceIte]
      have h1 := hΓ_prev (k_sh - (m : ℤ))
      rw [show k_sh - (m : ℤ) - 1 = k_sh - ((m + 1 : ℕ) : ℤ) by push_cast; ring, ← hz_cur_eq] at h1
      rw [show (↑m + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, h1]; rfl
    let f_n : ℕ → ℂ × ℂ → ℂ × ℂ := fun n => centeredSectionLiftStep F (ks' n) (orb_rc n (o_entry n - ((m + 1 : ℕ) : ℤ)))
    have hf_real : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ u v : ℝ,
        ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R →
        (f_n n ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (f_n n ((u : ℂ), (v : ℂ))).2.im = 0 := fun R hR => by
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (horb_good.and hsh_m1)
      let ks'' := fun n => ks' (n + N₀)
      let zs'' := fun n => orb_rc (n + N₀) (o_entry (n + N₀) - ((m + 1 : ℕ) : ℤ))
      have hsh' : ∀ n, (F.sec (ks'' n)).sheet (zs'' n) = sh_at (k_sh - ((m + 1 : ℕ) : ℤ)) := fun n => by
        have := (hN₀ (n + N₀) (Nat.le_add_left _ _)).2; rwa [hdate_eq] at this
      have hshift := tendsto_add_atTop_nat N₀
      have hdate_p : ∀ n, EA.S.o_ext (σ n) + (k_sh - ((m : ℤ) + 1)) = o_entry n - ((m : ℤ) + 1) := fun n => by
        dsimp [o_entry]; simp only [hfwd, ↓reduceIte]; ring
      have hre := centeredSectionLiftStep_real_eventually hC (F := F) (fun n => hks'_pos _)
        (hks'_lim.comp hshift) (hh_lim'.comp hshift) (hDp'.comp hshift) (hDm'.comp hshift)
        EA.S.hs₀ EA.S.hs₀_le (fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).1 _) hsh'
        ((hs_m1.comp hshift).congr fun n => by dsimp [ks'', zs'']; rw [hdate_p])
        ((hq_m1.comp hshift).congr fun n => by dsimp [ks'', zs'']; simp only [hdate_p])
        ((hp_m1.comp hshift).congr fun n => by
          dsimp [ks'', zs'']
          have hs_eq : (F.sec (ks' (n + N₀))).sheet (orb_rc (n + N₀) (o_entry (n + N₀) - ((m : ℤ) + 1))) =
              sh_at (k_sh - ((m : ℤ) + 1)) := by
            have := hsh' n; dsimp [ks'', zs''] at this; exact this
          simp only [hdate_p, hs_eq])
        R hR
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hre
      exact Filter.eventually_atTop.mpr ⟨M + N₀, fun n hn u v huv => by
        have h := hM (n - N₀) (by omega) u v huv
        have hsh_n : (F.sec (ks' n)).sheet (orb_rc n (o_entry n - ((m : ℤ) + 1))) =
            sh_at (k_sh - ((m : ℤ) + 1)) := by
          have := hsh' (n - N₀); dsimp [ks'', zs''] at this
          rw [Nat.sub_add_cancel (by omega)] at this; exact this
        dsimp [ks'', zs''] at h; rw [Nat.sub_add_cancel (by omega)] at h
        dsimp [f_n, centeredSectionLiftStep]; rw [hsh_n]; exact h⟩
    have hdate_p : ∀ n, EA.S.o_ext (σ n) + (k_sh - ((m : ℤ) + 1)) = o_entry n - ((m : ℤ) + 1) := fun n => by
      dsimp [o_entry]; simp only [hfwd, ↓reduceIte]; ring
    obtain ⟨cInv, hcInv_diff, hcInv_unif, _, hcInv_left, _, _⟩ := exists_largeBall_centeredInv
      (f := f_n)
      (f_lim := limitingCenteredPhysicalStep EA.S.D_plus EA.S.D_minus EA.S.s₀ (sh_at (k_sh - ((m + 1 : ℕ) : ℤ)))
        (qp_at (k_sh - ((m + 1 : ℕ) : ℤ))).1 (qp_at (k_sh - ((m + 1 : ℕ) : ℤ))).2)
      (g_lim := limitingCenteredPhysicalStepInv EA.S.D_plus EA.S.D_minus EA.S.s₀ (sh_at (k_sh - ((m + 1 : ℕ) : ℤ)))
        (qp_at (k_sh - ((m + 1 : ℕ) : ℤ))).1 (qp_at (k_sh - ((m + 1 : ℕ) : ℤ))).2)
      (differentiable_limitingCenteredPhysicalStepInv _ _ _ _ _ _)
      (limitingCenteredPhysicalStep_left_inv _ _ EA.S.hs₀ _ _ _)
      (limitingCenteredPhysicalStep_right_inv _ _ EA.S.hs₀ _ _ _)
      (limitingCenteredPhysicalStepInv_real _ _ _ _ _ _)
      (fun R hR => (hlim_step.2.2 R hR).mono fun n hn => by dsimp [f_n]; rw [← hdate_p n]; exact hn.1)
      (fun R hR => (hlim_step.2.2 R hR).mono fun n hn => by dsimp [f_n]; rw [← hdate_p n]; exact hn.2)
      (fun R hR => (hlim_step.1 R hR).congr (Eventually.of_forall fun n ζ _ => by dsimp [f_n]; rw [← hdate_p n]))
      hf_real 4 1 (by norm_num)
    have hInv_evEq : ∀ᶠ n in atTop,
        sectionLiftStepInv F (ks' n) (orb_rc n (o_entry n - ((m + 1 : ℕ) : ℤ))) =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] cInv n := by
      filter_upwards [horb_good, hks_nhds.eventually hgerms, hcInv_left] with n hg hge hleft
      let z := orb_rc n (o_entry n - ((m + 1 : ℕ) : ℤ))
      have h1 := hge.2.2.2.2.2 z (hg _)
      obtain ⟨_, _, _, _, _, _, hBz2, _, _, _, gF, gI, hgFd, hgId, hFeq, hgF0, hgI0, hinv, hre, hfd, hdF, hdI⟩ := h1
      have hspec := sectionLiftStepInv_spec hBz2 ⟨gF, gI, hgFd, hgId, fun ζ hζ => hFeq ζ hζ, hgF0, hgI0, hinv, hre, hfd, hdF, hdI⟩
      let r2 := (2 * ((F.sec (ks' n)).stepBound z) ^ 2)⁻¹
      have hr2_pos : 0 < r2 := inv_pos.mpr (by positivity)
      have hU2_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 } := isOpen_eucBallC r2
      have h0_in : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 } := by simp [sq_pos_of_pos hr2_pos]
      refine Filter.eventually_of_mem (hU2_open.mem_nhds h0_in) fun ζ hζ => ?_
      have hinv_ζ := hspec.2.2.1 ζ hζ
      have hgI_cb : sectionLiftStepInv F (ks' n) z ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) 1 := by
        rw [mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
        have hlt : ‖(sectionLiftStepInv F (ks' n) z ζ).1‖ ^ 2 + ‖(sectionLiftStepInv F (ks' n) z ζ).2‖ ^ 2 < 1 :=
          lt_of_lt_of_le hinv_ζ.2.2.1 (by
            have : ((F.sec (ks' n)).stepBound z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            nlinarith [inv_nonneg.mpr (show 0 ≤ (F.sec (ks' n)).stepBound z by linarith)])
        exact max_le (by nlinarith [norm_nonneg (sectionLiftStepInv F (ks' n) z ζ).1, sq_nonneg ‖(sectionLiftStepInv F (ks' n) z ζ).2‖])
          (by nlinarith [norm_nonneg (sectionLiftStepInv F (ks' n) z ζ).2, sq_nonneg ‖(sectionLiftStepInv F (ks' n) z ζ).1‖])
      have hζ_cb : ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) 4 := by
        rw [mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
        have hr2_le : r2 ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hlt : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < 1 := lt_of_lt_of_le hζ (by nlinarith)
        exact max_le (by nlinarith [norm_nonneg ζ.1, sq_nonneg ‖ζ.2‖]) (by nlinarith [norm_nonneg ζ.2, sq_nonneg ‖ζ.1‖])
      have hfeq : f_n n (sectionLiftStepInv F (ks' n) z ζ) = ζ := hinv_ζ.2.2.2
      have hcl := hleft (sectionLiftStepInv F (ks' n) z ζ) hgI_cb (by rw [hfeq]; exact hζ_cb)
      rw [hfeq] at hcl; exact hcl.symm
    have hpd := polydisk_germRealMat_and_D2_tendsto
      (differentiable_limitingCenteredPhysicalStepInv _ _ _ _ _ _).differentiableOn
      hcInv_diff (hcInv_unif.mono (closedBall_subset_closedBall (by norm_num)))
    have hder_lim := limitingCenteredPhysicalStepInv_outward_deriv_D2 (D_plus := EA.S.D_plus) (D_minus := EA.S.D_minus)
      (A := EA.A) (d := EA.d) (sh := sh_at (k_sh - ((m + 1 : ℕ) : ℤ))) (idx := idx) EA.S.hs₀ hK_idx z_cur
      (qp_at (k_sh - ((m + 1 : ℕ) : ℤ))).2
    rw [← hqp_prev_1] at hder_lim
    have hB_eq : B = actionFrame EA.S.s₀ := by dsimp [B, inwardFrame]; simp [hfwd]
    have hmat_cInv : ∀ᶠ n in atTop,
        germRealMat (cInv n) (0, 0) = outwardStepMat F (ks' n) (orb_rc n) (o_entry n) true m := by
      filter_upwards [horb_good, hks_nhds.eventually hgerms, hInv_evEq] with n hg hge hev
      have hdet : ∀ t, ((F.sec (ks' n)).returnDeriv (orb_rc n t)).det = 1 := fun t =>
        (hge.2.2.2.2.2 (orb_rc n t) (hg t)).2.2.2.2.1
      rw [outwardStepMat_eq hdet]; simp only [↓reduceIte]
      let z := orb_rc n (o_entry n - ((m + 1 : ℕ) : ℤ))
      have h1 := hge.2.2.2.2.2 z (hg _)
      obtain ⟨_, _, _, _, _, _, hBz2, _, _, _, gF, gI, hgFd, hgId, hFeq, hgF0, hgI0, hinv, hre, hfd, hdF, hdI⟩ := h1
      have hspec := sectionLiftStepInv_spec hBz2 ⟨gF, gI, hgFd, hgId, fun ζ hζ => hFeq ζ hζ, hgF0, hgI0, hinv, hre, hfd, hdF, hdI⟩
      exact germRealMat_zero fun u v => by rw [← hev.fderiv_eq]; exact hspec.2.2.2.2.2 u v
    have hD2_cInv : ∀ᶠ n in atTop, ∀ v : ℝ × ℝ,
        germRealD2 (cInv n) v = outwardStepD2 F (ks' n) (orb_rc n) (o_entry n) true m v := by
      filter_upwards [hInv_evEq] with n hev v
      ext a b
      simp only [germRealD2, outwardStepD2, outwardStepGerm, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      have hmat_ev : (fun ζ => germMatC (sectionLiftStepInv F (ks' n) (orb_rc n (o_entry n - ((m : ℤ) + 1)))) ζ a b) =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))]
          (fun ζ => germMatC (cInv n) ζ a b) := by
        obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp hev
        refine Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun ζ hζ => ?_
        have hevζ : sectionLiftStepInv F (ks' n) (orb_rc n (o_entry n - ((m : ℤ) + 1))) =ᶠ[𝓝 ζ] cInv n := by
          refine Filter.eventually_of_mem (hU_open.mem_nhds hζ) fun y hy => ?_
          have h1 := hU_sub y hy; push_cast at h1; exact h1
        have hfd : fderiv ℂ (sectionLiftStepInv F (ks' n) (orb_rc n (o_entry n - ((m : ℤ) + 1)))) ζ = fderiv ℂ (cInv n) ζ := hevζ.fderiv_eq
        fin_cases a <;> fin_cases b <;> simp [germMatC, hfd]
      rw [show o_entry n - ((m + 1 : ℕ) : ℤ) = o_entry n - ((m : ℤ) + 1) by push_cast; rfl]
      rw [hmat_ev.fderiv_eq]
    refine ⟨fun a b => ?_, fun v a b => ?_⟩
    · have h1 := hpd.1 a b; rw [hder_lim.1, ← hB_eq] at h1
      exact h1.congr' (hmat_cInv.mono fun n hn => by rw [hn])
    · have h1 := hpd.2 v a b; rw [hder_lim.2 v, ← hB_eq] at h1
      exact h1.congr' (hD2_cInv.mono fun n hn => by rw [hn v])
  · have hfwd' : EA.S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
    have hfast_m := hfast_all (k_sh - (m : ℤ))
    have hdate_eq : ∀ n, EA.S.o_ext (σ n) - (k_sh - (m : ℤ)) = o_entry n + (m : ℤ) := fun n => by
      dsimp [o_entry]; simp only [hfwd', Bool.false_eq_true, ↓reduceIte]; ring
    simp only [hfwd', Bool.false_eq_true, ↓reduceIte] at hfast_m ⊢
    obtain ⟨hsh_m, hs_m, hq_m, hp_m⟩ := hfast_m
    have hlim_step := centered_germ_limit_eventually F hks'_pos hks'_lim hDp' hDm' EA.S.hs₀ EA.S.hs₀_le
      (horb_good.mono fun n hg => hg _) hsh_m hs_m hq_m hp_m
    have hK_idx : EA.A * EA.d.entry idx.natAbs =
        2 * Real.pi * (sheetD EA.S.D_plus EA.S.D_minus (sh_at (k_sh - (m : ℤ))) / |EA.S.s₀|) := by
      have h1 := hK_all (k_sh - ((m + 1 : ℕ) : ℤ))
      simp only [hfwd', Bool.false_eq_true, ↓reduceIte] at h1
      have hidx_eq : (EA.i_sched.val : ℤ) + (k_sh - ((m + 1 : ℕ) : ℤ)) = idx := by dsimp [idx]; ring
      have hsh_eq : (if 0 < EA.S.s₀ then sh_at (k_sh - ((m + 1 : ℕ) : ℤ)) else !(sh_at (k_sh - ((m + 1 : ℕ) : ℤ)))) =
          sh_at (k_sh - (m : ℤ)) := by
        have := (hsh_step (k_sh - ((m + 1 : ℕ) : ℤ))).1
        rwa [show k_sh - ((m + 1 : ℕ) : ℤ) + 1 = k_sh - (m : ℤ) by push_cast; ring] at this
      rw [hidx_eq, hsh_eq] at h1; exact h1
    have hqp_eq : qp_at (k_sh - (m : ℤ)) = matApp reversalFrame z_cur := by
      dsimp [qp_at]; simp only [hfwd', Bool.false_eq_true, ↓reduceIte, hz_cur_eq]
    have hder_lim := limitingCenteredPhysicalStep_outward_deriv_D2 (D_plus := EA.S.D_plus) (D_minus := EA.S.D_minus)
      (A := EA.A) (d := EA.d) (sh := sh_at (k_sh - (m : ℤ))) (idx := idx) EA.S.hs₀ hK_idx z_cur
    have hpd := polydisk_germRealMat_and_D2_tendsto
      (g := fun n => centeredSectionLiftStep F (ks' n) (orb_rc n (o_entry n + (m : ℤ))))
      (g_lim := limitingCenteredPhysicalStep EA.S.D_plus EA.S.D_minus EA.S.s₀ (sh_at (k_sh - (m : ℤ)))
        (matApp reversalFrame z_cur).1 (matApp reversalFrame z_cur).2)
      (differentiable_limitingCenteredPhysicalStep _ _ _ _ _ _).differentiableOn
      ((hlim_step.2.2 4 (by norm_num)).mono fun n hn => by rw [← hdate_eq n]; exact hn.1)
      (by
        have hu := hlim_step.1 3 (by norm_num)
        rw [hqp_eq] at hu
        exact hu.congr (Eventually.of_forall fun n ζ _ => by rw [← hdate_eq n]))
    have hB_eq : B = actionFrame EA.S.s₀ * reversalFrame := by dsimp [B, inwardFrame]; simp [hfwd']
    have hmat_eq : ∀ᶠ n in atTop,
        germRealMat (centeredSectionLiftStep F (ks' n) (orb_rc n (o_entry n + (m : ℤ)))) (0, 0) =
        outwardStepMat F (ks' n) (orb_rc n) (o_entry n) false m := by
      filter_upwards [horb_good, hks_nhds.eventually hgerms] with n hg hge
      have hdet : ∀ t, ((F.sec (ks' n)).returnDeriv (orb_rc n t)).det = 1 := fun t =>
        (hge.2.2.2.2.2 (orb_rc n t) (hg t)).2.2.2.2.1
      rw [outwardStepMat_eq hdet]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := hge.2.2.2.2.2 (orb_rc n (o_entry n + (m : ℤ))) (hg _)
      obtain ⟨_, _, _, _, _, _, hBz2, _, _, _, gF, _, hgFd, _, hFeq, _, _, _, _, _, hdF, _⟩ := h1
      have h0_mem : ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < (((F.sec (ks' n)).stepBound (orb_rc n (o_entry n + (m : ℤ))))⁻¹) ^ 2 := by
        have hpos : 0 < (F.sec (ks' n)).stepBound (orb_rc n (o_entry n + (m : ℤ))) := by linarith
        simp; positivity
      have hev : centeredSectionLiftStep F (ks' n) (orb_rc n (o_entry n + (m : ℤ))) =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] gF :=
        Filter.eventually_of_mem ((isOpen_eucBallC _).mem_nhds h0_mem) fun w hw => (hFeq w hw).symm
      exact germRealMat_zero fun u v => by rw [hev.fderiv_eq]; exact hdF u v
    refine ⟨fun a b => ?_, fun v a b => ?_⟩
    · have h1 := hpd.1 a b; rw [hder_lim.1, ← hB_eq] at h1
      exact h1.congr' (hmat_eq.mono fun n hn => by rw [hn])
    · have h1 := hpd.2 v a b; rw [hder_lim.2 v, ← hB_eq] at h1
      exact h1

end

end SmallParameterStandardMap.R22.Step6
