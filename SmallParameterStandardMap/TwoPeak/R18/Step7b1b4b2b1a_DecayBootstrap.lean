module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2a1_InwardSpeedAndOrbit

@[expose] public section

/-!
# `R18` Step 7b1b4b2b1a: Exponential-Decay Bootstrap, Subsequence Principle & Transfer Continuity

Exports:
1. `scheduleOrbit_det2_limit_of_exp_decay` & `canonicalStableCurve_orbit_unique_of_subseq`:
   any exponentially decaying forward `scheduleLift` orbit at a regular point automatically has a
   convergent asymptotic bracket `d₀ * det2 E_n (Z n - z_n) → L`, so identifying `L = τ` along ANY
   diverging subsequence `r_seq → ∞` identifies `Z = C.Γ · τ` identically.
2. `tendsto_of_subseq_subseq`: metric-space subsequence-of-subsequence convergence principle.
3. `tendsto_transferMat_of_returnDeriv`: finite-step continuity of `transferMat` for `SL(2, ℝ)`
   return derivatives.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Exponential-Decay Bootstrap & Automatic Asymptotic Bracket Limit (`R07` L109, L113) -/

private lemma norm2_nn_b (u : ℝ × ℝ) : 0 ≤ norm2 u := Real.sqrt_nonneg _

private lemma norm2_smul_b (c : ℝ) (u : ℝ × ℝ) : norm2 (c • u) = |c| * norm2 u := by
  unfold norm2 normSq2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm2_add_b (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have hsq : normSq2 (u + v) ≤ (norm2 u + norm2 v) ^ 2 := by
    have hcs : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ normSq2 u * normSq2 v := by
      unfold normSq2; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    have hdot : u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v := by
      have h1 := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1
      exact (le_abs_self _).trans h1
    have hu : norm2 u ^ 2 = normSq2 u := Real.sq_sqrt (by unfold normSq2; positivity)
    have hv : norm2 v ^ 2 = normSq2 v := Real.sq_sqrt (by unfold normSq2; positivity)
    unfold normSq2 at hu hv ⊢; simp only [Prod.fst_add, Prod.snd_add]; nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (norm2_nn_b u) (norm2_nn_b v))] at h1

private lemma abs_det2_le_b (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1

private lemma det2_matApp_b (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  simp only [det2, matApp, Matrix.det_fin_two]; ring

private lemma matApp_mul_b (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    matApp (A * B) u = matApp A (matApp B u) := by
  change sl2MatApp (A * B) u = sl2MatApp A (sl2MatApp B u); exact sl2MatApp_mul A B u

private lemma norm2_le_exp_of_log_tendsto_b {f : ℕ → ℝ} {α η : ℝ} (hη : 0 < η)
    (hf : ∀ n, 0 ≤ f n) (hlim : Tendsto (fun n : ℕ => Real.log (f n) / (n : ℝ)) atTop (𝓝 α)) :
    ∃ C > 0, ∀ n : ℕ, f n ≤ C * Real.exp ((α + η) * (n : ℝ)) := by
  have hev := hlim.eventually (Iio_mem_nhds (by linarith : α < α + η))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let S : Finset ℕ := Finset.range (N + 1)
  let C : ℝ := max 1 (S.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n => f n * Real.exp (-(α + η) * (n : ℝ))))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : n < N + 1
  · have hle : f n * Real.exp (-(α + η) * (n : ℝ)) ≤ C :=
      (Finset.le_sup' (f := fun k => f k * Real.exp (-(α + η) * (k : ℝ)))
        (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    calc f n = (f n * Real.exp (-(α + η) * (n : ℝ))) * Real.exp ((α + η) * (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, show -(α + η) * (n : ℝ) + (α + η) * (n : ℝ) = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ C * Real.exp ((α + η) * (n : ℝ)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  · have hnN : N ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt := hN n hnN
    by_cases hf0 : f n = 0
    · rw [hf0]; positivity
    · have hfpos : 0 < f n := lt_of_le_of_ne (hf n) (Ne.symm hf0)
      have hlog : Real.log (f n) < (α + η) * (n : ℝ) := (div_lt_iff₀ hnpos).mp hlt
      calc f n = Real.exp (Real.log (f n)) := (Real.exp_log hfpos).symm
        _ ≤ Real.exp ((α + η) * (n : ℝ)) := Real.exp_le_exp.mpr hlog.le
        _ = 1 * Real.exp ((α + η) * (n : ℝ)) := (one_mul _).symm
        _ ≤ C * Real.exp ((α + η) * (n : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma tsum_exp_neg_shift_b {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Summable (fun k : ℕ => Real.exp (-α * ((n + k : ℕ) : ℝ))) ∧
    ∑' k : ℕ, Real.exp (-α * ((n + k : ℕ) : ℝ)) = Real.exp (-α * (n : ℝ)) / (1 - Real.exp (-α)) := by
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hge : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hterm : (fun k : ℕ => Real.exp (-α * ((n + k : ℕ) : ℝ))) =
      fun k : ℕ => Real.exp (-α * (n : ℝ)) * (Real.exp (-α)) ^ k := by
    funext k; rw [Nat.cast_add, mul_add, Real.exp_add, ← Real.exp_natCast_mul]; congr 2; ring
  rw [hterm]
  exact ⟨(summable_geometric_of_lt_one hge hlt).mul_left _, by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hge hlt, div_eq_mul_inv]⟩

private lemma abs_le_tsum_of_tendsto_zero_b {a d_inc : ℕ → ℝ}
    (hlim : Tendsto a atTop (𝓝 0)) (hdiff : ∀ j, |a (j + 1) - a j| ≤ d_inc j)
    (hsum : Summable d_inc) (n : ℕ) :
    |a n| ≤ ∑' k : ℕ, d_inc (n + k) := by
  have hsum_sh : Summable (fun k : ℕ => d_inc (n + k)) := hsum.comp_injective (add_right_injective n)
  have hpart : ∀ N : ℕ, |a n - a (n + N)| ≤ ∑' k : ℕ, d_inc (n + k) := fun N => by
    have htel : a (n + N) - a n = ∑ k ∈ Finset.range N, (a (n + k + 1) - a (n + k)) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]; have : n + (m + 1) = n + m + 1 := by omega
        rw [this]; ring
    rw [abs_sub_comm, htel]
    calc |∑ k ∈ Finset.range N, (a (n + k + 1) - a (n + k))|
        ≤ ∑ k ∈ Finset.range N, |a (n + k + 1) - a (n + k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, d_inc (n + k) := Finset.sum_le_sum fun k _ => hdiff (n + k)
      _ ≤ ∑' k : ℕ, d_inc (n + k) := hsum_sh.sum_le_tsum (Finset.range N) (fun k _ =>
          (abs_nonneg _).trans (hdiff (n + k)))
  have hlim_sh : Tendsto (fun N : ℕ => a (n + N)) atTop (𝓝 0) :=
    (hlim.comp (tendsto_add_atTop_nat n)).congr fun N => by simp [Nat.add_comm]
  have hlim_sub : Tendsto (fun N : ℕ => |a n - a (n + N)|) atTop (𝓝 |a n|) := by
    have h1 := (tendsto_const_nhds (x := a n)).sub hlim_sh |>.abs
    simpa only [sub_zero] using h1
  exact le_of_tendsto hlim_sub (Eventually.of_forall hpart)

/-- Any forward exponentially decaying `scheduleLift` orbit `Z` at a regular point automatically
has a convergent asymptotic bracket `d₀ * det2 E_n (Z n - z_n) → L` (`R07` L109, L113). -/
theorem scheduleOrbit_det2_limit_of_exp_decay {A d₀ χ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ}
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    {Z : ℤ → ℝ × ℝ}
    (hZ_orb : ∀ i : ℤ, Z (i + 1) = scheduleLift A d ((z.1.val : ℤ) + i) (Z i))
    (hZ_dec : ∃ β : ℝ, 0 < β ∧ ∃ C₀ : ℝ, ∀ n : ℕ,
      norm2 (Z n - scheduleLiftIter A d z.1.val n z_lift) ≤ C₀ * Real.exp (-β * (n : ℝ))) :
    ∃ L : ℝ, Tendsto (fun n : ℕ =>
      d₀ * det2 (matApp (scheduleLiftDerivIter A d z.1.val n z_lift) E)
        (Z n - scheduleLiftIter A d z.1.val n z_lift)) atTop (𝓝 L) := by
  have hχ : 0 < χ := hreg.1
  have hproj_der := fun n => scheduleLiftIter_proj_and_deriv A d hz n
  obtain ⟨β₀, hβ₀, C₀, hZ_bound⟩ := hZ_dec
  let C_init : ℝ := max 1 C₀
  have hC_init : 0 < C_init := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let z_n (n : ℕ) : ℝ × ℝ := scheduleLiftIter A d z.1.val n z_lift
  let E_n (n : ℕ) : ℝ × ℝ := matApp (scheduleLiftDerivIter A d z.1.val n z_lift) E
  let Y_n (n : ℕ) : ℝ × ℝ := matApp (scheduleLiftDerivIter A d z.1.val n z_lift) Y
  let v_n (n : ℕ) : ℝ × ℝ := Z n - z_n n
  have hv_init : ∀ n : ℕ, norm2 (v_n n) ≤ C_init * Real.exp (-β₀ * (n : ℝ)) := fun n =>
    (hZ_bound n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  let η : ℝ := min (β₀ / 8) (χ / 32)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_β : 8 * η ≤ β₀ := by linarith [min_le_left (β₀ / 8) (χ / 32)]
  have hη_χ : 32 * η ≤ χ := by linarith [min_le_right (β₀ / 8) (χ / 32)]
  have hE_lim : Tendsto (fun n : ℕ => Real.log (norm2 (E_n n)) / (n : ℝ)) atTop (𝓝 χ) :=
    hreg.2.2.1.congr fun n => by dsimp only [E_n]; rw [(hproj_der n).2.2]
  have hY_lim : Tendsto (fun n : ℕ => Real.log (norm2 (Y_n n)) / (n : ℝ)) atTop (𝓝 (-χ)) :=
    hreg.2.2.2.1.congr fun n => by dsimp only [Y_n]; rw [(hproj_der n).2.2]
  obtain ⟨CE, hCE, hE_le⟩ := norm2_le_exp_of_log_tendsto_b hη_pos (fun n => norm2_nn_b _) hE_lim
  obtain ⟨CY, hCY, hY_le⟩ := norm2_le_exp_of_log_tendsto_b hη_pos (fun n => norm2_nn_b _) hY_lim
  have hbr_n : ∀ n : ℕ, d₀ * det2 (E_n n) (Y_n n) = 1 := fun n => by
    dsimp only [E_n, Y_n]; rw [det2_matApp_b, scheduleLiftDerivIter_det_one, one_mul, hbr]
  let a_n (n : ℕ) : ℝ := d₀ * det2 (v_n n) (Y_n n)
  let b_n (n : ℕ) : ℝ := d₀ * det2 (E_n n) (v_n n)
  have hv_decomp : ∀ n : ℕ, v_n n = a_n n • E_n n + b_n n • Y_n n := fun n => by
    have h1 := hbr_n n; dsimp only [det2] at h1
    ext
    · have hmul : (v_n n).1 * (d₀ * ((E_n n).1 * (Y_n n).2 - (E_n n).2 * (Y_n n).1)) = (v_n n).1 := by
        rw [h1, mul_one]
      dsimp only [a_n, b_n, Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]; linarith
    · have hmul : (v_n n).2 * (d₀ * ((E_n n).1 * (Y_n n).2 - (E_n n).2 * (Y_n n).1)) = (v_n n).2 := by
        rw [h1, mul_one]
      dsimp only [a_n, b_n, Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2]; linarith
  let K_ent : ℝ := |A| * max 1 (match d with | .constant => 1 | .alternating γ => |γ|)
  have hK_ent_nn : 0 ≤ K_ent := by positivity
  have hd_entry_le : ∀ j : ℕ, |A * d.entry j| ≤ K_ent := fun j => by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg A)
    cases d with
    | constant => simp [SineSchedule.entry]
    | alternating γ => dsimp only [SineSchedule.entry]; split_ifs <;> simp
  let R_n (j : ℕ) : ℝ × ℝ :=
    v_n (j + 1) - matApp (scheduleLiftDeriv A d ((z.1.val : ℤ) + (j : ℤ)) (z_n j)) (v_n j)
  let K_lip : ℝ := C_init * K_ent
  have hK_lip_nn : 0 ≤ K_lip := by positivity
  have hR_le : ∀ j : ℕ, norm2 (R_n j) ≤ K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (v_n j) := fun j => by
    have hstep : v_n (j + 1) = scheduleLift A d ((z.1.val : ℤ) + (j : ℤ)) (Z j) -
        scheduleLift A d ((z.1.val : ℤ) + (j : ℤ)) (z_n j) := by
      dsimp only [v_n, z_n, scheduleLiftIter]
      rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; rfl, hZ_orb j]
    have h1 : norm2 (R_n j) ≤ |A * d.entry (((z.1.val : ℤ) + (j : ℤ)).natAbs)| *
        (norm2 (Z j - z_n j) + norm2 (z_n j - z_n j)) * norm2 (v_n j) := by
      dsimp only [R_n]; rw [hstep]; exact scheduleLift_diff_remainder_le A d _ (Z j) (z_n j) (z_n j)
    have h0 : norm2 (z_n j - z_n j) = 0 := by simp [norm2, normSq2]
    rw [h0, add_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul (hd_entry_le _) (hv_init j) (norm2_nn_b _) hK_ent_nn).trans_eq (by dsimp [K_lip]; ring))
      (norm2_nn_b _))
  let Ca : ℝ := |d₀| * K_lip * CY * Real.exp (-χ + η)
  let Cb : ℝ := |d₀| * CE * Real.exp (χ + η) * K_lip
  have hCa_nn : 0 ≤ Ca := by positivity
  have hCb_nn : 0 ≤ Cb := by positivity
  have ha_inc : ∀ j, |a_n (j + 1) - a_n j| ≤ Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * norm2 (v_n j) := fun j => by
    let M := scheduleLiftDeriv A d ((z.1.val : ℤ) + (j : ℤ)) (z_n j)
    have hMY : Y_n (j + 1) = matApp M (Y_n j) := by dsimp only [Y_n, scheduleLiftDerivIter]; rw [← matApp_mul_b]
    have hdet_eq : det2 (v_n (j + 1)) (Y_n (j + 1)) - det2 (v_n j) (Y_n j) = det2 (R_n j) (Y_n (j + 1)) := by
      have hlin : det2 (matApp M (v_n j)) (Y_n (j + 1)) = det2 (v_n j) (Y_n j) := by
        rw [hMY, det2_matApp_b, scheduleLiftDeriv_det_one, one_mul]
      rw [← hlin]; dsimp only [R_n, det2, M]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [show a_n (j + 1) - a_n j = d₀ * det2 (R_n j) (Y_n (j + 1)) by dsimp only [a_n]; rw [← mul_sub, hdet_eq], abs_mul]
    calc |d₀| * |det2 (R_n j) (Y_n (j + 1))|
        ≤ |d₀| * (norm2 (R_n j) * norm2 (Y_n (j + 1))) := mul_le_mul_of_nonneg_left (abs_det2_le_b _ _) (abs_nonneg _)
      _ ≤ |d₀| * ((K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (v_n j)) *
            (CY * Real.exp ((-χ + η) * ((j + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hR_le j) (hY_le (j + 1)) (norm2_nn_b _)
            (mul_nonneg (mul_nonneg hK_lip_nn (Real.exp_pos _).le) (norm2_nn_b _))) (abs_nonneg _)
      _ = Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * norm2 (v_n j) := by
          dsimp only [Ca]; push_cast
          have hexp : Real.exp (-β₀ * (j : ℝ)) * Real.exp ((-χ + η) * ((j : ℝ) + 1)) =
              Real.exp (-χ + η) * Real.exp (-(β₀ + χ - η) * (j : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc |d₀| * (K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (v_n j) * (CY * Real.exp ((-χ + η) * ((j : ℝ) + 1))))
              = |d₀| * K_lip * CY * norm2 (v_n j) *
                (Real.exp (-β₀ * (j : ℝ)) * Real.exp ((-χ + η) * ((j : ℝ) + 1))) := by ring
            _ = _ := by rw [hexp]; ring
  have hb_inc : ∀ j, |b_n (j + 1) - b_n j| ≤ Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * norm2 (v_n j) := fun j => by
    let M := scheduleLiftDeriv A d ((z.1.val : ℤ) + (j : ℤ)) (z_n j)
    have hME : E_n (j + 1) = matApp M (E_n j) := by dsimp only [E_n, scheduleLiftDerivIter]; rw [← matApp_mul_b]
    have hdet_eq : det2 (E_n (j + 1)) (v_n (j + 1)) - det2 (E_n j) (v_n j) = det2 (E_n (j + 1)) (R_n j) := by
      have hlin : det2 (E_n (j + 1)) (matApp M (v_n j)) = det2 (E_n j) (v_n j) := by
        rw [hME, det2_matApp_b, scheduleLiftDeriv_det_one, one_mul]
      rw [← hlin]; dsimp only [R_n, det2, M]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [show b_n (j + 1) - b_n j = d₀ * det2 (E_n (j + 1)) (R_n j) by dsimp only [b_n]; rw [← mul_sub, hdet_eq], abs_mul]
    calc |d₀| * |det2 (E_n (j + 1)) (R_n j)|
        ≤ |d₀| * (norm2 (E_n (j + 1)) * norm2 (R_n j)) := mul_le_mul_of_nonneg_left (abs_det2_le_b _ _) (abs_nonneg _)
      _ ≤ |d₀| * ((CE * Real.exp ((χ + η) * ((j + 1 : ℕ) : ℝ))) *
            (K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (v_n j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hE_le (j + 1)) (hR_le j) (norm2_nn_b _) (by positivity)) (abs_nonneg _)
      _ = Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * norm2 (v_n j) := by
          dsimp only [Cb]; push_cast
          have hexp : Real.exp ((χ + η) * ((j : ℝ) + 1)) * Real.exp (-β₀ * (j : ℝ)) =
              Real.exp (χ + η) * Real.exp ((χ + η - β₀) * (j : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc |d₀| * (CE * Real.exp ((χ + η) * ((j : ℝ) + 1)) * (K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (v_n j)))
              = |d₀| * CE * K_lip * norm2 (v_n j) *
                (Real.exp ((χ + η) * ((j : ℝ) + 1)) * Real.exp (-β₀ * (j : ℝ))) := by ring
            _ = _ := by rw [hexp]; ring
  have ha_lim : Tendsto a_n atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ => (|d₀| * C_init * CY) * (Real.exp (-(β₀ + χ - η))) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).const_mul _
    refine squeeze_zero_norm (fun n => ?_) hdom
    rw [Real.norm_eq_abs]; dsimp only [a_n]; rw [abs_mul]
    calc |d₀| * |det2 (v_n n) (Y_n n)|
        ≤ |d₀| * (norm2 (v_n n) * norm2 (Y_n n)) := mul_le_mul_of_nonneg_left (abs_det2_le_b _ _) (abs_nonneg _)
      _ ≤ |d₀| * ((C_init * Real.exp (-β₀ * (n : ℝ))) * (CY * Real.exp ((-χ + η) * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hv_init n) (hY_le n) (norm2_nn_b _) (by positivity)) (abs_nonneg _)
      _ = (|d₀| * C_init * CY) * (Real.exp (-β₀ * (n : ℝ)) * Real.exp ((-χ + η) * (n : ℝ))) := by ring
      _ = (|d₀| * C_init * CY) * (Real.exp (-(β₀ + χ - η))) ^ n := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 2; ring
  let r_star : ℝ := χ - 2 * η
  have hboot : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      norm2 (v_n n) ≤ M * Real.exp (-min r_star (((k + 1 : ℕ) : ℝ) * (β₀ / 2)) * (n : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨C_init, hC_init.le, fun n => (hv_init n).trans ?_⟩
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_init.le
      have hle : min r_star (((0 + 1 : ℕ) : ℝ) * (β₀ / 2)) ≤ β₀ := (min_le_right _ _).trans (by norm_num; linarith)
      nlinarith
    | succ k ih =>
      obtain ⟨M, hM, hvM⟩ := ih
      let r : ℝ := min r_star (((k + 1 : ℕ) : ℝ) * (β₀ / 2))
      let r' : ℝ := min r_star (((k + 2 : ℕ) : ℝ) * (β₀ / 2))
      have hr_nn : 0 ≤ r := le_min (by dsimp [r_star]; linarith) (by positivity)
      have hr'_le1 : r' ≤ r + β₀ / 2 := by
        dsimp only [r, r']
        by_cases h1 : r_star ≤ ((k + 1 : ℕ) : ℝ) * (β₀ / 2)
        · rw [min_eq_left h1]; exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right (le_of_not_ge h1)]; exact (min_le_right _ _).trans (by push_cast; linarith)
      have hr'_le2 : r' ≤ r_star := min_le_left _ _
      let α_a : ℝ := β₀ + r + χ - η
      have hα_a : 0 < α_a := by dsimp only [α_a]; linarith
      have h1a : 0 < 1 - Real.exp (-α_a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have ha_t : ∀ j, |a_n (j + 1) - a_n j| ≤ (Ca * M) * Real.exp (-α_a * (j : ℝ)) := fun j => by
        calc |a_n (j + 1) - a_n j| ≤ Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * (M * Real.exp (-r * (j : ℝ))) :=
              (ha_inc j).trans (mul_le_mul_of_nonneg_left (hvM j) (by positivity))
          _ = (Ca * M) * Real.exp (-α_a * (j : ℝ)) := by
              rw [show Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * (M * Real.exp (-r * (j : ℝ))) =
                (Ca * M) * (Real.exp (-(β₀ + χ - η) * (j : ℝ)) * Real.exp (-r * (j : ℝ))) by ring, ← Real.exp_add]
              congr 2; dsimp only [α_a]; ring
      let M_a : ℝ := CE * (Ca * M) / (1 - Real.exp (-α_a))
      have haE : ∀ n, norm2 (a_n n • E_n n) ≤ M_a * Real.exp (-r' * (n : ℝ)) := fun n => by
        have hsum_a : Summable (fun j : ℕ => (Ca * M) * Real.exp (-α_a * (j : ℝ))) := by
          simpa only [Nat.zero_add] using (tsum_exp_neg_shift_b hα_a 0).1.mul_left (Ca * M)
        have han := abs_le_tsum_of_tendsto_zero_b ha_lim ha_t hsum_a n
        rw [tsum_mul_left, (tsum_exp_neg_shift_b hα_a n).2] at han
        rw [norm2_smul_b]
        calc |a_n n| * norm2 (E_n n)
            ≤ ((Ca * M) * (Real.exp (-α_a * (n : ℝ)) / (1 - Real.exp (-α_a)))) * (CE * Real.exp ((χ + η) * (n : ℝ))) :=
              mul_le_mul han (hE_le n) (norm2_nn_b _) (by positivity)
          _ = M_a * Real.exp (-(β₀ + r - 2 * η) * (n : ℝ)) := by
              dsimp only [M_a, α_a]; rw [div_eq_mul_inv, div_eq_mul_inv]
              have hexp : Real.exp (-(β₀ + r + χ - η) * (n : ℝ)) * Real.exp ((χ + η) * (n : ℝ)) =
                  Real.exp (-(β₀ + r - 2 * η) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
              calc Ca * M * (Real.exp (-(β₀ + r + χ - η) * (n : ℝ)) * (1 - Real.exp (-(β₀ + r + χ - η)))⁻¹) *
                    (CE * Real.exp ((χ + η) * (n : ℝ)))
                  = CE * (Ca * M) * (1 - Real.exp (-(β₀ + r + χ - η)))⁻¹ *
                    (Real.exp (-(β₀ + r + χ - η) * (n : ℝ)) * Real.exp ((χ + η) * (n : ℝ))) := by ring
                _ = _ := by rw [hexp]
          _ ≤ M_a * Real.exp (-r' * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      let γ_b : ℝ := χ + η - β₀ - r
      have hb_t : ∀ j, |b_n (j + 1) - b_n j| ≤ (Cb * M) * Real.exp (γ_b * (j : ℝ)) := fun j => by
        calc |b_n (j + 1) - b_n j| ≤ Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * (M * Real.exp (-r * (j : ℝ))) :=
              (hb_inc j).trans (mul_le_mul_of_nonneg_left (hvM j) (by positivity))
          _ = (Cb * M) * Real.exp (γ_b * (j : ℝ)) := by
              rw [show Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * (M * Real.exp (-r * (j : ℝ))) =
                (Cb * M) * (Real.exp ((χ + η - β₀) * (j : ℝ)) * Real.exp (-r * (j : ℝ))) by ring, ← Real.exp_add]
              congr 2; dsimp only [γ_b]; ring
      have hbn_tel : ∀ n, |b_n n| ≤ |b_n 0| + (Cb * M) * ∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ)) := fun n => by
        have htel : b_n n = b_n 0 + ∑ j ∈ Finset.range n, (b_n (j + 1) - b_n j) := by
          induction n with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
        rw [htel]
        calc |b_n 0 + ∑ j ∈ Finset.range n, (b_n (j + 1) - b_n j)|
            ≤ |b_n 0| + ∑ j ∈ Finset.range n, |b_n (j + 1) - b_n j| :=
              (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
          _ ≤ |b_n 0| + ∑ j ∈ Finset.range n, (Cb * M) * Real.exp (γ_b * (j : ℝ)) :=
              add_le_add le_rfl (Finset.sum_le_sum fun j _ => hb_t j)
          _ = _ := by rw [← Finset.mul_sum]
      have hgeom : ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ n,
          (∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ))) * Real.exp ((-χ + η) * (n : ℝ)) ≤
            Cs * Real.exp (-r' * (n : ℝ)) := by
        by_cases hγ : γ_b ≤ 0
        · refine ⟨η⁻¹, inv_nonneg.mpr hη_pos.le, fun n => ?_⟩
          have hsum_le : ∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ)) ≤ (n : ℝ) :=
            (Finset.sum_le_sum fun j _ => Real.exp_le_one_iff.mpr (by nlinarith)).trans (by simp)
          have hn_exp : (n : ℝ) ≤ η⁻¹ * Real.exp (η * (n : ℝ)) := by
            have h1 := Real.add_one_le_exp (η * (n : ℝ))
            calc (n : ℝ) = η⁻¹ * (η * (n : ℝ)) := by field_simp [hη_pos.ne']
              _ ≤ η⁻¹ * Real.exp (η * (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hη_pos.le)
          calc (∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ))) * Real.exp ((-χ + η) * (n : ℝ))
              ≤ (η⁻¹ * Real.exp (η * (n : ℝ))) * Real.exp ((-χ + η) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (hsum_le.trans hn_exp) (Real.exp_pos _).le
            _ = η⁻¹ * Real.exp (-r_star * (n : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [r_star]; ring
            _ ≤ η⁻¹ * Real.exp (-r' * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hη_pos.le)
        · push Not at hγ
          have hden : 0 < Real.exp γ_b - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
          refine ⟨(Real.exp γ_b - 1)⁻¹, inv_nonneg.mpr hden.le, fun n => ?_⟩
          have hsum_eq : ∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ)) =
              (Real.exp (γ_b * (n : ℝ)) - 1) / (Real.exp γ_b - 1) := by
            have h1 : ∀ j : ℕ, Real.exp (γ_b * (j : ℝ)) = (Real.exp γ_b) ^ j := fun j => by
              rw [← Real.exp_natCast_mul]; congr 1; ring
            simp_rw [h1, geom_sum_eq (ne_of_gt (Real.one_lt_exp_iff.mpr hγ))]
          have hsum_le : ∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ)) ≤
              (Real.exp γ_b - 1)⁻¹ * Real.exp (γ_b * (n : ℝ)) := by
            rw [hsum_eq, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden.le)
          calc (∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ))) * Real.exp ((-χ + η) * (n : ℝ))
              ≤ ((Real.exp γ_b - 1)⁻¹ * Real.exp (γ_b * (n : ℝ))) * Real.exp ((-χ + η) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
            _ = (Real.exp γ_b - 1)⁻¹ * Real.exp (-(β₀ + r - 2 * η) * (n : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [γ_b]; ring
            _ ≤ (Real.exp γ_b - 1)⁻¹ * Real.exp (-r' * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hden.le)
      obtain ⟨Cs, hCs_nn, hCs⟩ := hgeom
      refine ⟨M_a + CY * |b_n 0| + CY * (Cb * M) * Cs, by positivity, fun n => ?_⟩
      rw [hv_decomp n]
      have hbY : norm2 (b_n n • Y_n n) ≤ (CY * |b_n 0| + CY * (Cb * M) * Cs) * Real.exp (-r' * (n : ℝ)) := by
        rw [norm2_smul_b]
        calc |b_n n| * norm2 (Y_n n)
            ≤ (|b_n 0| + (Cb * M) * ∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ))) *
                (CY * Real.exp ((-χ + η) * (n : ℝ))) :=
              mul_le_mul (hbn_tel n) (hY_le n) (norm2_nn_b _)
                (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hCb_nn hM) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)))
          _ = CY * |b_n 0| * Real.exp ((-χ + η) * (n : ℝ)) +
                CY * (Cb * M) * ((∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ))) * Real.exp ((-χ + η) * (n : ℝ))) := by ring
          _ ≤ CY * |b_n 0| * Real.exp (-r' * (n : ℝ)) + CY * (Cb * M) * (Cs * Real.exp (-r' * (n : ℝ))) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [r_star] at hr'_le2; nlinarith)) (by positivity))
                (mul_le_mul_of_nonneg_left (hCs n) (by positivity))
          _ = (CY * |b_n 0| + CY * (Cb * M) * Cs) * Real.exp (-r' * (n : ℝ)) := by ring
      calc norm2 (a_n n • E_n n + b_n n • Y_n n)
          ≤ norm2 (a_n n • E_n n) + norm2 (b_n n • Y_n n) := norm2_add_b _ _
        _ ≤ M_a * Real.exp (-r' * (n : ℝ)) + (CY * |b_n 0| + CY * (Cb * M) * Cs) * Real.exp (-r' * (n : ℝ)) :=
            add_le_add (haE n) hbY
        _ = (M_a + CY * |b_n 0| + CY * (Cb * M) * Cs) * Real.exp (-r' * (n : ℝ)) := by ring
  obtain ⟨k_star, hk_star⟩ := exists_nat_gt (r_star / (β₀ / 2))
  obtain ⟨M_s, hMs_nn, hv_star⟩ := hboot k_star
  have hmin_eq : min r_star (((k_star + 1 : ℕ) : ℝ) * (β₀ / 2)) = r_star := by
    apply min_eq_left
    have h1 : r_star < (k_star : ℝ) * (β₀ / 2) := (div_lt_iff₀ (half_pos hβ₀)).mp hk_star
    push_cast; nlinarith
  simp_rw [hmin_eq] at hv_star
  let δ_b : ℝ := β₀ - 3 * η
  have hδ_pos : 0 < δ_b := by dsimp only [δ_b]; linarith
  have hb_inc_s : ∀ j : ℕ, ‖b_n (j + 1) - b_n j‖ ≤ (Cb * M_s) * (Real.exp (-δ_b)) ^ j := fun j => by
    rw [Real.norm_eq_abs, ← Real.exp_natCast_mul]
    calc |b_n (j + 1) - b_n j|
        ≤ Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * (M_s * Real.exp (-r_star * (j : ℝ))) :=
          (hb_inc j).trans (mul_le_mul_of_nonneg_left (hv_star j) (by positivity))
      _ = (Cb * M_s) * Real.exp ((j : ℝ) * -δ_b) := by
          rw [show Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * (M_s * Real.exp (-r_star * (j : ℝ))) =
            (Cb * M_s) * (Real.exp ((χ + η - β₀) * (j : ℝ)) * Real.exp (-r_star * (j : ℝ))) by ring, ← Real.exp_add]
          congr 2; dsimp only [r_star, δ_b]; ring
  have hsum_b : Summable (fun j : ℕ => b_n (j + 1) - b_n j) :=
    Summable.of_norm_bounded (g := fun j => (Cb * M_s) * (Real.exp (-δ_b)) ^ j)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _)
      hb_inc_s
  refine ⟨b_n 0 + ∑' j : ℕ, (b_n (j + 1) - b_n j), ?_⟩
  have hlim_sum := hsum_b.hasSum.tendsto_sum_nat.const_add (b_n 0)
  refine hlim_sum.congr fun n => ?_
  change b_n 0 + ∑ i ∈ Finset.range n, (b_n (i + 1) - b_n i) = b_n n
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

/-- Subsequence variant of `canonicalStableCurve_orbit_unique`: if the asymptotic bracket converges
to `τ` along ANY diverging sequence `r_seq → ∞`, then `Z i = C.Γ i τ` for all `i : ℤ`. -/
theorem canonicalStableCurve_orbit_unique_of_subseq {A d₀ χ τ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ}
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀)
    {Z : ℤ → ℝ × ℝ}
    (hZ_orb : ∀ i : ℤ, Z (i + 1) = scheduleLift A d ((z.1.val : ℤ) + i) (Z i))
    (hZ_dec : ∃ β : ℝ, 0 < β ∧ ∃ C₀ : ℝ, ∀ n : ℕ,
      norm2 (Z n - scheduleLiftIter A d z.1.val n z_lift) ≤ C₀ * Real.exp (-β * (n : ℝ)))
    {r_seq : ℕ → ℕ} (hr_top : Tendsto r_seq atTop atTop)
    (hZ_sub : Tendsto (fun m : ℕ =>
      d₀ * det2 (matApp (scheduleLiftDerivIter A d z.1.val (r_seq m) z_lift) E)
        (Z (r_seq m) - scheduleLiftIter A d z.1.val (r_seq m) z_lift)) atTop (𝓝 τ)) :
    ∀ i : ℤ, Z i = C.Γ i τ := by
  obtain ⟨L, hL⟩ := scheduleOrbit_det2_limit_of_exp_decay hz hreg hbr hZ_orb hZ_dec
  have hL_eq : L = τ := tendsto_nhds_unique (hL.comp hr_top) hZ_sub
  exact canonicalStableCurve_orbit_unique hz hreg hbr C hZ_orb hZ_dec (hL_eq ▸ hL)

/-! ## 2. Metric Subsequence Principle & Finite-Step `transferMat` Continuity -/

/-- If every strictly increasing subsequence of `a : ℕ → α` (in a metric space) has a further
strictly increasing subsequence converging to `L`, then `a` converges to `L`. -/
lemma tendsto_of_subseq_subseq {α : Type*} [PseudoMetricSpace α] {a : ℕ → α} {L : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => a (φ (ψ n))) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (a n) L := fun N => hnot N
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev => (hex (prev + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    have h1 : φ k + 1 ≤ (hex (φ k + 1)).choose := (hex (φ k + 1)).choose_spec.1
    change φ k < (hex (φ k + 1)).choose; omega
  have hφ_far : ∀ k : ℕ, ε ≤ dist (a (φ k)) L := fun k => by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ m => exact (hex (φ m + 1)).choose_spec.2
  obtain ⟨ψ, _, hψ_lim⟩ := h φ hφ_mono
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hψ_lim) ε hε
  exact not_lt_of_ge (hφ_far (ψ N)) (hN N le_rfl)

private lemma sl2_inv_eq_adj (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det = 1) :
    M⁻¹ = Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]] := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      Fin.zero_eta, Fin.mk_one, ne_eq, Fin.reduceEq, not_false_eq_true]
  · rw [Matrix.det_fin_two] at hdet; linear_combination hdet
  · ring
  · ring
  · rw [Matrix.det_fin_two] at hdet; linear_combination hdet

/-- Finite-step continuity of `transferMat` when every single-step derivative converges and all
limiting derivatives have determinant `1`. -/
lemma tendsto_transferMat_of_returnDeriv {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {orb' : ℕ → ℤ → Torus} {base : ℕ → ℤ} {x' : ℤ → LimitingState}
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n))
    (hdet_lim : ∀ k : ℤ, (limitingPhysDeriv D_plus D_minus (x' k)).det = 1)
    (hder : ∀ k : ℤ, Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n (base n + k))) atTop
      (𝓝 (limitingPhysDeriv D_plus D_minus (x' k))))
    (a c : ℤ) :
    Tendsto (fun n => transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + c)) atTop
      (𝓝 (transferMat (limitingPhysDeriv D_plus D_minus) x' a c)) := by
  have hdet_n : ∀ n (k : ℤ), ((F.sec (ks n)).returnDeriv (orb' n k)).det = 1 :=
    fun n k => ((SD n).good_germs (orb' n k) (horb' n k)).2.2.2.2.1
  have hinv_tend : ∀ k : ℤ,
      Tendsto (fun n => ((F.sec (ks n)).returnDeriv (orb' n (base n + k)))⁻¹) atTop
        (𝓝 (limitingPhysDeriv D_plus D_minus (x' k))⁻¹) := fun k => by
    refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => ?_
    have hent : ∀ i j : Fin 2, Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n (base n + k)) i j) atTop
        (𝓝 (limitingPhysDeriv D_plus D_minus (x' k) i j)) := fun i j =>
      (continuous_apply_apply i j).tendsto _ |>.comp (hder k)
    have hinv_n : ∀ n, ((F.sec (ks n)).returnDeriv (orb' n (base n + k)))⁻¹ p q =
        Matrix.of ![![(F.sec (ks n)).returnDeriv (orb' n (base n + k)) 1 1,
                     -(F.sec (ks n)).returnDeriv (orb' n (base n + k)) 0 1],
                    ![-(F.sec (ks n)).returnDeriv (orb' n (base n + k)) 1 0,
                      (F.sec (ks n)).returnDeriv (orb' n (base n + k)) 0 0]] p q := fun n =>
      congrFun (congrFun (sl2_inv_eq_adj _ (hdet_n n _)) p) q
    have hinv_l : (limitingPhysDeriv D_plus D_minus (x' k))⁻¹ p q =
        Matrix.of ![![limitingPhysDeriv D_plus D_minus (x' k) 1 1,
                     -limitingPhysDeriv D_plus D_minus (x' k) 0 1],
                    ![-limitingPhysDeriv D_plus D_minus (x' k) 1 0,
                      limitingPhysDeriv D_plus D_minus (x' k) 0 0]] p q :=
      congrFun (congrFun (sl2_inv_eq_adj _ (hdet_lim k)) p) q
    simp_rw [hinv_n, hinv_l]
    fin_cases p <;> fin_cases q
    · exact hent 1 1
    · exact (hent 0 1).neg
    · exact (hent 1 0).neg
    · exact hent 0 0
  have hfwd : ∀ m : ℕ,
      Tendsto (fun n => transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + (a + (m : ℤ)))) atTop
        (𝓝 (transferMat (limitingPhysDeriv D_plus D_minus) x' a (a + (m : ℤ)))) := fun m => by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero, transferMat, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, forwardTransfer]
      exact tendsto_const_nhds
    | succ r ih =>
      have h1 : ∀ n, transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + (a + ((r + 1 : ℕ) : ℤ))) =
          (F.sec (ks n)).returnDeriv (orb' n (base n + (a + (r : ℤ)))) *
            transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + (a + (r : ℤ))) := fun n => by
        rw [show base n + (a + ((r + 1 : ℕ) : ℤ)) = (base n + (a + (r : ℤ))) + 1 by push_cast; ring,
          ← transferMat_mul_of_det_one (hdet_n n) (base n + a) (base n + (a + (r : ℤ))) ((base n + (a + (r : ℤ))) + 1)]
        congr 1; simp [transferMat, forwardTransfer]
      have h2 : transferMat (limitingPhysDeriv D_plus D_minus) x' a (a + ((r + 1 : ℕ) : ℤ)) =
          limitingPhysDeriv D_plus D_minus (x' (a + (r : ℤ))) *
            transferMat (limitingPhysDeriv D_plus D_minus) x' a (a + (r : ℤ)) := by
        rw [show a + ((r + 1 : ℕ) : ℤ) = (a + (r : ℤ)) + 1 by push_cast; ring,
          ← transferMat_mul_of_det_one hdet_lim a (a + (r : ℤ)) ((a + (r : ℤ)) + 1)]
        congr 1; simp [transferMat, forwardTransfer]
      simp_rw [h1, h2]; exact (hder (a + (r : ℤ))).mul ih
  have hbwd : ∀ m : ℕ,
      Tendsto (fun n => transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + (a - (m : ℤ)))) atTop
        (𝓝 (transferMat (limitingPhysDeriv D_plus D_minus) x' a (a - (m : ℤ)))) := fun m => by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, transferMat, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, forwardTransfer]
      exact tendsto_const_nhds
    | succ r ih =>
      have h1 : ∀ n, transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + (a - ((r + 1 : ℕ) : ℤ))) =
          ((F.sec (ks n)).returnDeriv (orb' n (base n + (a - ((r + 1 : ℕ) : ℤ)))))⁻¹ *
            transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + (a - (r : ℤ))) := fun n => by
        rw [← transferMat_mul_of_det_one (hdet_n n) (base n + a) (base n + (a - (r : ℤ))) (base n + (a - ((r + 1 : ℕ) : ℤ)))]
        congr 1
        rw [transferMat_inv_eq (hdet_n n) (base n + (a - ((r + 1 : ℕ) : ℤ))) (base n + (a - (r : ℤ))),
          show base n + (a - (r : ℤ)) = (base n + (a - ((r + 1 : ℕ) : ℤ))) + 1 by push_cast; ring]
        simp [transferMat, forwardTransfer]
      have h2 : transferMat (limitingPhysDeriv D_plus D_minus) x' a (a - ((r + 1 : ℕ) : ℤ)) =
          (limitingPhysDeriv D_plus D_minus (x' (a - ((r + 1 : ℕ) : ℤ))))⁻¹ *
            transferMat (limitingPhysDeriv D_plus D_minus) x' a (a - (r : ℤ)) := by
        rw [← transferMat_mul_of_det_one hdet_lim a (a - (r : ℤ)) (a - ((r + 1 : ℕ) : ℤ))]
        congr 1
        rw [transferMat_inv_eq hdet_lim (a - ((r + 1 : ℕ) : ℤ)) (a - (r : ℤ)),
          show a - (r : ℤ) = (a - ((r + 1 : ℕ) : ℤ)) + 1 by push_cast; ring]
        simp [transferMat, forwardTransfer]
      simp_rw [h1, h2]; exact (hinv_tend (a - ((r + 1 : ℕ) : ℤ))).mul ih
  by_cases hac : a ≤ c
  · have := hfwd (c - a).toNat; rwa [show a + ((c - a).toNat : ℤ) = c by omega] at this
  · have := hbwd (a - c).toNat; rwa [show a - ((a - c).toNat : ℤ) = c by omega] at this

end

end SmallParameterStandardMap.TwoPeak.R18
