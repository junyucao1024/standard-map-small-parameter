module

public import SmallParameterStandardMap.Convergence.R22.Step3b_ShortOuterDeriv
public import SmallParameterStandardMap.Convergence.R22.Step6a1a_DegreesAndGoodOmega

@[expose] public section

/-!
# R22 Step 6a2b2b: Column `Q`-Side Perturbation & Short Outer Segment (`e^{10 d}`, `e^{31 d}`) Bounds

Verifies `R22` L117–120 and `R21` L139, L174, L192 for every entry `(r, c)` (`r, c ≤ M_idx`):
1. `qSide_connected_dist_le`: connectedness proof that dates on `[min oQ' b, max oQ' b]` (`b` between
   `oQ'` and `0`) satisfying `min |s - oP'| |s - oQ'| ≤ K` lie within `2 * K + 1` of `oQ'`.
2. `eucOpNorm_transferMat_extend`: extends an interior transfer matrix bound on `[u₁, u₂]` across at
   most `K` bounded steps on each end.
3. `col_shortOuter_and_peak_perturbation`: applies `transferMat_height_bound`, `HasScaleTransferDisks`
   at `oQ'`, `Step3.shortOuter_peak_perturbation_bounds`, and `Step3.shortOuter_deriv_and_d2_bounds` to
   produce:
   - Whole `Q`-side central transfer bound `≤ exp (8 * D)` and peak-ball/correction perturbation bounds
     (`e^{-187 D}`, `e^{-178 D}` for the `e^{-196 D}` axis correction; `e^{-15 D}`, `e^{-7 D}` for a
     `e^{-24 D}` peak ball).
   - Short outer segment `[oQ, aQ]` central transfer bound `≤ exp (3 * d)` and spatial first/second
     derivative bounds `eucOpNorm (Df_{oa}(p_o)) ≤ exp (10 * d)` and
     `eucOpNorm (Df_{oa}(q) - Df_{oa}(p_o)) ≤ exp (31 * d) * norm2 (q - p_o)`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Connectedness Distance Bound & Bounded-Step Transfer Extension -/

/-- Pure-integer connectedness bound: if `oP` and `oQ` lie on opposite sides of `0`, `b` lies
between `oQ` and `0` (inclusive), and every `s ∈ [min oQ b, max oQ b]` satisfies
`min (s - oP).natAbs (s - oQ).natAbs ≤ K`, then every `t ∈ [min oQ b, max oQ b]` satisfies
`(t - oQ).natAbs ≤ 2 * K + 1`. -/
private lemma qSide_connected_dist_le {oP oQ b : ℤ} {K : ℕ}
    (hopp : (oP < 0 ∧ 0 ≤ b ∧ b ≤ oQ) ∨ (oQ ≤ b ∧ b ≤ 0 ∧ 0 < oP))
    (hmin : ∀ s : ℤ, min oQ b ≤ s → s ≤ max oQ b → min (s - oP).natAbs (s - oQ).natAbs ≤ K) :
    ∀ t : ℤ, min oQ b ≤ t → t ≤ max oQ b → (t - oQ).natAbs ≤ 2 * K + 1 := by
  intro t ht1 ht2
  by_contra hgt; push Not at hgt
  let s : ℤ := if oQ < b then oQ + ((K + 1 : ℕ) : ℤ) else oQ - ((K + 1 : ℕ) : ℤ)
  have hs_in : min oQ b ≤ s ∧ s ≤ max oQ b := by
    dsimp [s]; rcases hopp with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> split_ifs <;> omega
  have hs_oQ : (s - oQ).natAbs = K + 1 := by dsimp [s]; split_ifs <;> omega
  have hs_min := hmin s hs_in.1 hs_in.2
  have hs_oP : (s - oP).natAbs ≤ K := by omega
  rcases hopp with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> (dsimp [s] at hs_oP; split_ifs at hs_oP <;> omega)

/-- Euclidean operator norm of the `2 × 2` identity matrix is `1`. -/
private lemma eucOpNorm_one_mat : eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  apply le_antisymm
  · exact eucOpNorm_le_of_norm2_le 1 zero_le_one fun v => by simp [matApp]
  · have h := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0)
    simpa [matApp, norm2, normSq2] using h

/-- Bounding `transferMat DR orb u v` over steps all bounded by `M_step ≥ 1`. -/
private lemma eucOpNorm_transferMat_bounded_steps {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} (hdet : ∀ t : ℤ, (DR (orb t)).det = 1)
    {M_step : ℝ} (hM1 : 1 ≤ M_step) {u v : ℤ}
    (hstep : ∀ t : ℤ, min u v ≤ t → t < max u v → eucOpNorm (DR (orb t)) ≤ M_step) :
    eucOpNorm (transferMat DR orb u v) ≤ 2 * M_step ^ (v - u).natAbs := by
  have hfwd : ∀ (a : ℤ) (N : ℕ),
      (∀ t : ℤ, a ≤ t → t < a + (N : ℤ) → eucOpNorm (DR (orb t)) ≤ M_step) →
      eucOpNorm (transferMat DR orb a (a + (N : ℤ))) ≤ M_step ^ N := by
    intro a N
    induction N with
    | zero => intro _; simp [transferMat_self, eucOpNorm_one_mat]
    | succ m ih =>
      intro hs
      have hprev := ih fun t ht1 ht2 => hs t ht1 (by omega)
      have hlast : eucOpNorm (DR (orb (a + (m : ℤ)))) ≤ M_step := hs (a + (m : ℤ)) (by omega) (by omega)
      have hidx : a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by push_cast; ring
      rw [hidx, ← transferMat_comp hdet a (a + (m : ℤ)) (a + (m : ℤ) + 1), transferMat_step_fwd]
      calc eucOpNorm (DR (orb (a + (m : ℤ))) * transferMat DR orb a (a + (m : ℤ)))
          ≤ eucOpNorm (DR (orb (a + (m : ℤ)))) * eucOpNorm (transferMat DR orb a (a + (m : ℤ))) :=
            eucOpNorm_mul_le _ _
        _ ≤ M_step * M_step ^ m := mul_le_mul hlast hprev (eucOpNorm_nonneg _) (by linarith)
        _ = M_step ^ (m + 1) := by rw [pow_succ']
  rcases le_total u v with huv | hvu
  · have h1 := hfwd u (v - u).toNat fun t ht1 ht2 => hstep t (by omega) (by omega)
    have hnat : (v - u).toNat = (v - u).natAbs := by omega
    rw [show u + ((v - u).toNat : ℤ) = v by omega, hnat] at h1
    have hnn : 0 ≤ M_step ^ (v - u).natAbs := pow_nonneg (by linarith) _
    linarith only [h1, hnn]
  · have h1 := hfwd v (u - v).toNat fun t ht1 ht2 => hstep t (by omega) (by omega)
    have hnat : (u - v).toNat = (v - u).natAbs := by omega
    rw [show v + ((u - v).toNat : ℤ) = u by omega, hnat] at h1
    rw [← transferMat_inv hdet v u]
    have hinv := eucOpNorm_det_one_inv_le (transferMat DR orb v u) (transferMat_det hdet v u)
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    exact hinv.trans (mul_le_mul hsq2 h1 (eucOpNorm_nonneg _) (by norm_num))

/-- Extending a transfer bound on `[u₁, u₂]` across at most `K` bounded steps on either end. -/
private lemma eucOpNorm_transferMat_extend {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} (hdet : ∀ t : ℤ, (DR (orb t)).det = 1)
    {u₁ u₂ v₁ v₂ : ℤ} {K : ℕ} {M_step M_in : ℝ}
    (hu : u₁ ≤ u₂) (_hv1 : v₁ ≤ u₁) (hv2 : u₂ ≤ v₂)
    (hK1 : u₁ - v₁ ≤ (K : ℤ)) (hK2 : v₂ - u₂ ≤ (K : ℤ))
    (hM1 : 1 ≤ M_step) (hMin_nn : 0 ≤ M_in)
    (hstep_out : ∀ t : ℤ, ((v₁ ≤ t ∧ t < u₁) ∨ (u₂ ≤ t ∧ t < v₂)) → eucOpNorm (DR (orb t)) ≤ M_step)
    {i j : ℤ} (hi : v₁ ≤ i ∧ i ≤ v₂) (hj : v₁ ≤ j ∧ j ≤ v₂)
    (hin : eucOpNorm (transferMat DR orb (max u₁ (min u₂ i)) (max u₁ (min u₂ j))) ≤ M_in) :
    eucOpNorm (transferMat DR orb i j) ≤ 4 * M_step ^ (2 * K) * M_in := by
  let i' : ℤ := max u₁ (min u₂ i)
  let j' : ℤ := max u₁ (min u₂ j)
  have hM0 : 0 ≤ M_step := by linarith only [hM1]
  have hi_dist : (i' - i).natAbs ≤ K := by dsimp [i']; omega
  have hj_dist : (j - j').natAbs ≤ K := by dsimp [j']; omega
  have h1 : eucOpNorm (transferMat DR orb i i') ≤ 2 * M_step ^ K := by
    refine (eucOpNorm_transferMat_bounded_steps hdet hM1 fun t ht1 ht2 => hstep_out t (by dsimp [i'] at ht1 ht2; omega)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hi_dist) (by norm_num)
  have h2 : eucOpNorm (transferMat DR orb j' j) ≤ 2 * M_step ^ K := by
    refine (eucOpNorm_transferMat_bounded_steps hdet hM1 fun t ht1 ht2 => hstep_out t (by dsimp [j'] at ht1 ht2; omega)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hj_dist) (by norm_num)
  rw [← transferMat_comp hdet i j' j, ← transferMat_comp hdet i i' j']
  calc eucOpNorm (transferMat DR orb j' j * (transferMat DR orb i' j' * transferMat DR orb i i'))
      ≤ eucOpNorm (transferMat DR orb j' j) *
          (eucOpNorm (transferMat DR orb i' j') * eucOpNorm (transferMat DR orb i i')) :=
        (eucOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _))
    _ ≤ (2 * M_step ^ K) * (M_in * (2 * M_step ^ K)) :=
        mul_le_mul h2 (mul_le_mul hin h1 (eucOpNorm_nonneg _) hMin_nn)
          (mul_nonneg (eucOpNorm_nonneg _) (eucOpNorm_nonneg _)) (by positivity)
    _ = 4 * M_step ^ (2 * K) * M_in := by rw [mul_comm 2 K, pow_mul, sq]; ring

/-- Helper: `rpow` + polynomial decay against exponential, for clean threshold extraction. -/
private lemma subexp_poly_lt_exp_eventually {α β C_p c : ℝ} (hc : 0 < c) (hβ : β < 1) (hCp : 0 < C_p) :
    ∀ᶠ m : ℝ in atTop, C_p * (2 + m) ^ α * Real.exp (m ^ β) < Real.exp (c * m) := by
  have h1 : ∀ᶠ m : ℝ in atTop, m ^ β ≤ (c / 2) * m := by
    have hlim : Tendsto (fun m : ℝ => m ^ (β - 1)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(β - 1)) |>.congr fun m => by congr 1; ring
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < c / 2))] with m hm hlt
    have hmul : m ^ (β - 1) * m = m ^ β := by
      rw [← Real.rpow_add_one (by linarith : m ≠ 0)]; congr 1; ring
    rw [← hmul]; exact (mul_le_mul_of_nonneg_right hlt.le (by linarith)).trans_eq (by ring)
  have h2 : ∀ᶠ m : ℝ in atTop, C_p * (2 + m) ^ α < Real.exp ((c / 2) * m) := by
    let N : ℕ := Nat.ceil (max 0 α)
    have hα_le : α ≤ (N : ℝ) := le_trans (le_max_right 0 α) (Nat.le_ceil _)
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (Tendsto.const_mul_atTop (by linarith : 0 < c / 2) (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hsc := hpow.const_mul (C_p * Real.exp c / (c / 2) ^ N); rw [mul_zero] at hsc
    filter_upwards [eventually_ge_atTop (1 : ℝ), hsc.eventually (Iio_mem_nhds zero_lt_one)] with m hm hlt
    simp only [Function.comp_apply, id_eq] at hlt
    have hrp : (2 + m) ^ α ≤ (m + 2) ^ N := by
      rw [show 2 + m = m + 2 by ring, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le
    have hcn : (c / 2) ^ N ≠ 0 := pow_ne_zero N (by linarith)
    have heq : C_p * Real.exp c / (c / 2) ^ N * (((c / 2) * (m + 2)) ^ N * Real.exp (-((c / 2) * (m + 2)))) =
        C_p * (m + 2) ^ N * Real.exp (-((c / 2) * m)) := by
      have hexp : Real.exp c * Real.exp (-((c / 2) * (m + 2))) = Real.exp (-((c / 2) * m)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc C_p * Real.exp c / (c / 2) ^ N * (((c / 2) * (m + 2)) ^ N * Real.exp (-((c / 2) * (m + 2))))
          = C_p * (m + 2) ^ N * ((c / 2) ^ N / (c / 2) ^ N) * (Real.exp c * Real.exp (-((c / 2) * (m + 2)))) := by
            rw [mul_pow]; ring
        _ = C_p * (m + 2) ^ N * Real.exp (-((c / 2) * m)) := by rw [div_self hcn, mul_one, hexp]
    rw [heq] at hlt
    have hlt2 : C_p * (2 + m) ^ α * Real.exp (-((c / 2) * m)) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hCp.le) (Real.exp_pos _).le) hlt
    have hmul := mul_lt_mul_of_pos_right hlt2 (Real.exp_pos ((c / 2) * m))
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  filter_upwards [h1, h2] with m hm1 hm2
  calc C_p * (2 + m) ^ α * Real.exp (m ^ β)
      < Real.exp ((c / 2) * m) * Real.exp (m ^ β) := mul_lt_mul_of_pos_right hm2 (Real.exp_pos _)
    _ ≤ Real.exp ((c / 2) * m) * Real.exp ((c / 2) * m) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm1) (Real.exp_pos _).le
    _ = Real.exp (c * m) := by rw [← Real.exp_add]; congr 1; ring

/-! ## 2. Factored Thresholds & Disk-Assembly Helpers -/

private lemma col_shortOuter_thresholds {M_idx K_sh : ℕ} {C_B C_ext_Q C_ext_oa : ℝ}
    (hCB1 : 1 ≤ C_B) (hCextQ_pos : 0 < C_ext_Q) (hCextoa_pos : 0 < C_ext_oa) :
    (∀ᶠ D : ℝ in atTop,
      C_B ≤ 5 * D ∧ 6 ≤ D ∧
      (2 * ((C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 2) + 1 + (K_sh : ℝ)) ≤
        ((M_idx + 1 : ℕ) : ℝ) * (5 * D) ^ (4 / 3 : ℝ) ∧
      (5 * D) ^ (9 / 10 : ℝ) ≤ D / 2 ∧
      C_ext_Q ≤ Real.exp ((1 / 16 : ℝ) * D) ∧
      4 * C_B * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) ≤ Real.exp (D / 2) ∧
      4 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) ≤ Real.exp (D / 2)) ∧
    (∀ᶠ x : ℝ in atTop,
      100 * C_B ≤ x ∧ 1 ≤ x ∧
      (2 * ((C_B * (2 * (x / 100) + 4 * C_B)) ^ (5 / 4 : ℝ) + 2) + 1 + (K_sh : ℝ)) ≤
        ((M_idx + 1 : ℕ) : ℝ) * x ^ (4 / 3 : ℝ) ∧
      x ^ (9 / 10 : ℝ) ≤ x / 200 ∧
      C_ext_oa ≤ Real.exp (x / 100) ∧
      64 * Real.exp (x ^ (9 / 10 : ℝ)) ≤ Real.exp (x / 100)) := by
  constructor
  · have h1 : ∀ᶠ D : ℝ in atTop, (5 * D) ^ (9 / 10 : ℝ) ≤ D / 2 := by
      have ht : Tendsto (fun u : ℝ => u ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
      have hc := ht.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5) tendsto_id)
      filter_upwards [eventually_ge_atTop (1 : ℝ), hc.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with D hD hlt
      simp only [Function.comp_apply, id_eq] at hlt
      have h5 : (5 * D) ^ (9 / 10 : ℝ) = (5 * D) ^ (-(1 / 10 : ℝ)) * (5 * D) := by
        rw [← Real.rpow_add_one (by linarith : 5 * D ≠ 0)]; congr 1; norm_num
      rw [h5]; nlinarith only [hlt, hD]
    have h2 : ∀ᶠ D : ℝ in atTop,
        (2 * ((C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 2) + 1 + (K_sh : ℝ)) ≤
          ((M_idx + 1 : ℕ) : ℝ) * (5 * D) ^ (4 / 3 : ℝ) := by
      have ht : Tendsto (fun D : ℝ => D ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
      let K₁ : ℝ := 2 * (6 * C_B ^ 2) ^ (5 / 4 : ℝ) + 6 + (K_sh : ℝ)
      have hsc := ht.const_mul K₁; rw [mul_zero] at hsc
      filter_upwards [eventually_ge_atTop (max 1 C_B), hsc.eventually (Iio_mem_nhds one_pos)] with D hD hlt
      have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
      have hDCB : C_B ≤ D := le_trans (le_max_right _ _) hD
      have hbase : C_B * (4 * D + 2 * C_B) ≤ (6 * C_B ^ 2) * D := by
        have ha : 4 * C_B * D ≤ 4 * C_B ^ 2 * D := mul_le_mul_of_nonneg_right (by nlinarith only [hCB1]) (by linarith only [hD1])
        have hb : 2 * C_B ^ 2 ≤ 2 * C_B ^ 2 * D := by nlinarith only [sq_nonneg C_B, hD1]
        linarith only [ha, hb]
      have hr : (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ (6 * C_B ^ 2) ^ (5 / 4 : ℝ) * D ^ (5 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by linarith only [hD1])]
        exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      have hD54 : (1 : ℝ) ≤ D ^ (5 / 4 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      have hlhs : 2 * ((C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 2) + 1 + (K_sh : ℝ) ≤ K₁ * D ^ (5 / 4 : ℝ) := by
        dsimp [K₁]; nlinarith only [hr, hD54, Nat.cast_nonneg (α := ℝ) K_sh]
      have hmid : K₁ * D ^ (5 / 4 : ℝ) ≤ D ^ (4 / 3 : ℝ) := by
        have hpow : D ^ (-(1 / 12 : ℝ)) * D ^ (4 / 3 : ℝ) = D ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add (by linarith only [hD1])]; congr 1; norm_num
        rw [← hpow, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg (by linarith only [hD1]) _)).trans_eq (one_mul _)
      have hM1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
      have h5D : D ^ (4 / 3 : ℝ) ≤ (5 * D) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (by linarith only [hD1]) (by linarith only [hD1]) (by norm_num)
      exact hlhs.trans (hmid.trans (h5D.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [hD1]) _) hM1)))
    have h3 : ∀ᶠ D : ℝ in atTop, C_ext_Q ≤ Real.exp ((1 / 16 : ℝ) * D) := by
      filter_upwards [eventually_ge_atTop (16 * Real.log C_ext_Q + 1)] with D hD
      rw [← Real.exp_log hCextQ_pos]; exact Real.exp_le_exp.mpr (by linarith only [hD])
    have h4 : ∀ᶠ D : ℝ in atTop, 4 * C_B * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) ≤ Real.exp (D / 2) := by
      have hsub := subexp_poly_lt_exp_eventually (α := 0) (β := 9 / 10) (C_p := 4 * C_B) (c := 1 / 10)
        (by norm_num) (by norm_num) (by linarith only [hCB1])
      have hc := (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5) tendsto_id).eventually hsub
      filter_upwards [hc] with D hD
      simp only [id_eq, Real.rpow_zero, mul_one] at hD
      exact hD.le.trans (Real.exp_le_exp.mpr (by ring_nf; rfl))
    filter_upwards [eventually_ge_atTop (max 6 C_B), h1, h2, h3, h4] with D hD hm1 hm2 hm3 hm4
    have hD6 : 6 ≤ D := le_trans (le_max_left _ _) hD
    have hDCB : C_B ≤ D := le_trans (le_max_right _ _) hD
    exact ⟨by linarith only [hDCB, hD6], hD6, hm2, hm1, hm3, hm4,
      (mul_le_mul_of_nonneg_right (by linarith only [hCB1] : (4 : ℝ) ≤ 4 * C_B) (Real.exp_pos _).le).trans hm4⟩
  · have h1 : ∀ᶠ x : ℝ in atTop, x ^ (9 / 10 : ℝ) ≤ x / 200 := by
      have ht : Tendsto (fun x : ℝ => x ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
      filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200))] with x hx hlt
      have h : x ^ (9 / 10 : ℝ) = x ^ (-(1 / 10 : ℝ)) * x := by rw [← Real.rpow_add_one (by linarith : x ≠ 0)]; congr 1; norm_num
      rw [h]; nlinarith only [hlt, hx]
    have h2 : ∀ᶠ x : ℝ in atTop,
        (2 * ((C_B * (2 * (x / 100) + 4 * C_B)) ^ (5 / 4 : ℝ) + 2) + 1 + (K_sh : ℝ)) ≤
          ((M_idx + 1 : ℕ) : ℝ) * x ^ (4 / 3 : ℝ) := by
      have ht : Tendsto (fun x : ℝ => x ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
      let K₁ : ℝ := 2 * (5 * C_B ^ 2) ^ (5 / 4 : ℝ) + 6 + (K_sh : ℝ)
      have hsc := ht.const_mul K₁; rw [mul_zero] at hsc
      filter_upwards [eventually_ge_atTop (max 1 C_B), hsc.eventually (Iio_mem_nhds one_pos)] with x hx hlt
      have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
      have hxCB : C_B ≤ x := le_trans (le_max_right _ _) hx
      have hbase : C_B * (2 * (x / 100) + 4 * C_B) ≤ (5 * C_B ^ 2) * x := by
        have hCB_sq : C_B * (2 / 100 : ℝ) ≤ C_B ^ 2 := by nlinarith only [hCB1]
        have ha : C_B * (2 * (x / 100)) ≤ C_B ^ 2 * x := by nlinarith only [hCB_sq, hx1]
        have hb : 4 * C_B ^ 2 ≤ 4 * C_B ^ 2 * x := by nlinarith only [sq_nonneg C_B, hx1]
        linarith only [ha, hb]
      have hr : (C_B * (2 * (x / 100) + 4 * C_B)) ^ (5 / 4 : ℝ) ≤ (5 * C_B ^ 2) ^ (5 / 4 : ℝ) * x ^ (5 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by linarith only [hx1])]
        exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      have hx54 : (1 : ℝ) ≤ x ^ (5 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have hlhs : 2 * ((C_B * (2 * (x / 100) + 4 * C_B)) ^ (5 / 4 : ℝ) + 2) + 1 + (K_sh : ℝ) ≤ K₁ * x ^ (5 / 4 : ℝ) := by
        dsimp [K₁]; nlinarith only [hr, hx54, Nat.cast_nonneg (α := ℝ) K_sh]
      have hmid : K₁ * x ^ (5 / 4 : ℝ) ≤ x ^ (4 / 3 : ℝ) := by
        have hpow : x ^ (-(1 / 12 : ℝ)) * x ^ (4 / 3 : ℝ) = x ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add (by linarith only [hx1])]; congr 1; norm_num
        rw [← hpow, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg (by linarith only [hx1]) _)).trans_eq (one_mul _)
      have hM1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
      exact hlhs.trans (hmid.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [hx1]) _) hM1))
    have h3 : ∀ᶠ x : ℝ in atTop, C_ext_oa ≤ Real.exp (x / 100) := by
      filter_upwards [eventually_ge_atTop (100 * Real.log C_ext_oa + 1)] with x hx
      rw [← Real.exp_log hCextoa_pos]; exact Real.exp_le_exp.mpr (by linarith only [hx])
    have h4 : ∀ᶠ x : ℝ in atTop, 64 * Real.exp (x ^ (9 / 10 : ℝ)) ≤ Real.exp (x / 100) := by
      have hsub := subexp_poly_lt_exp_eventually (α := 0) (β := 9 / 10) (C_p := 64) (c := 1 / 100)
        (by norm_num) (by norm_num) (by norm_num)
      filter_upwards [hsub] with x hx
      simp only [Real.rpow_zero, mul_one] at hx
      exact hx.le.trans_eq (by congr 1; ring)
    filter_upwards [eventually_ge_atTop (max 1 (100 * C_B)), h1, h2, h3, h4] with x hx hm1 hm2 hm3 hm4
    exact ⟨le_trans (le_max_right _ _) hx, le_trans (le_max_left _ _) hx, hm2, hm1, hm3, hm4⟩

private lemma qSide_peak_disks_assemble {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k D C_B W_const : ℝ}
    {orb : ℤ → Torus} {t₁ t₂ tQ e_ext : ℤ}
    (hCB1 : 1 ≤ C_B) (hD1 : 1 ≤ D) (hCB_le : C_B ≤ 5 * D)
    (h5D_910 : (5 * D) ^ (9 / 10 : ℝ) ≤ D / 2)
    (h4CB : 4 * C_B * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) ≤ Real.exp (D / 2))
    (h4exp : 4 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) ≤ Real.exp (D / 2))
    (htQ_mem : t₁ ≤ tQ ∧ tQ ≤ t₂)
    (hdist1 : ((t₁ - e_ext).natAbs : ℝ) ≤ W_const * (5 * D) ^ (4 / 3 : ℝ))
    (hdist2 : ((t₂ - e_ext).natAbs : ℝ) ≤ W_const * (5 * D) ^ (4 / 3 : ℝ))
    (hQ_tr : ∀ i ∈ Finset.Icc t₁ t₂, eucOpNorm (transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (8 * D))
    (hdisk : HasScaleTransferDisks F k orb e_ext W_const C_B) :
    let I_Q : Finset ℤ := Finset.Icc t₁ t₂
    let rad_Q := Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)
    let U_Q : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_Q ^ 2 }
    Real.exp (-9 * D) ≤ rad_Q ∧
    ∃ (Φ_Q : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ_Q : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ U_Q, Φ_Q tQ ζ = ζ) ∧
      (∀ i ∈ I_Q, Φ_Q i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_Q i) U_Q ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_Q → (Φ_Q i (u, v)).1.im = 0 ∧ (Φ_Q i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ U_Q, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_Q i) ζ w =
          (DΦ_Q i ζ 0 0 * w.1 + DΦ_Q i ζ 0 1 * w.2, DΦ_Q i ζ 1 0 * w.1 + DΦ_Q i ζ 1 1 * w.2))) ∧
      (∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U_Q,
        ‖(Φ_Q i ζ).1‖ ^ 2 + ‖(Φ_Q i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        Φ_Q (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ_Q i ζ)) ∧
      (∀ p₀ : ℝ × ℝ, norm2 p₀ ≤ C_B * Real.exp (-196 * D) → ∀ i ∈ I_Q,
        norm2 ((Φ_Q i (p₀.1, p₀.2)).1.re, (Φ_Q i (p₀.1, p₀.2)).2.re) ≤ Real.exp (-187 * D) ∧
        eucOpNorm (Matrix.of (fun p q => (DΦ_Q i (p₀.1, p₀.2) p q).re) -
          transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (-178 * D)) ∧
      (∀ p₀ : ℝ × ℝ, norm2 p₀ ≤ Real.exp (-24 * D) → ∀ i ∈ I_Q,
        norm2 ((Φ_Q i (p₀.1, p₀.2)).1.re, (Φ_Q i (p₀.1, p₀.2)).2.re) ≤ Real.exp (-15 * D) ∧
        eucOpNorm (Matrix.of (fun p q => (DΦ_Q i (p₀.1, p₀.2) p q).re) -
          transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (-7 * D)) := by
  let I_Q : Finset ℤ := Finset.Icc t₁ t₂
  let rad_Q := Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)
  let U_Q : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_Q ^ 2 }
  have hrad_ge : Real.exp (-9 * D) ≤ rad_Q := by
    dsimp [rad_Q]; rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith only [h5D_910, hD1])
  have htQ_in : tQ ∈ I_Q := Finset.mem_Icc.mpr htQ_mem
  obtain ⟨Φ_Q, DΦ_Q, hΦ_id, hΦ_reg, hΦ_step, hΦ_err⟩ :=
    hdisk (5 * D) hCB_le t₁ t₂ tQ htQ_mem.1 htQ_mem.2 hdist1 hdist2
  let hne_Q : I_Q.Nonempty := ⟨tQ, htQ_in⟩
  let M_max : ℝ := Finset.sup' I_Q hne_Q (fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb tQ i))
  have hMmax_ge1 : 1 ≤ M_max := by
    have h1 := Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb tQ i)) htQ_in
    rwa [transferMat_self, eucOpNorm_one_mat] at h1
  have hMmax_le : M_max ≤ Real.exp (8 * D) := Finset.sup'_le hne_Q _ hQ_tr
  have hrad_le : rad_Q ≤ Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / M_max :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith only [hMmax_ge1]) hMmax_le
  have hrad_pos : 0 < rad_Q := by dsimp [rad_Q]; positivity
  have hU_sub : U_Q ⊆ { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / M_max) ^ 2 } :=
    fun ζ hζ => lt_of_lt_of_le hζ (pow_le_pow_left₀ hrad_pos.le hrad_le 2)
  have herr_Q : ∀ i ∈ I_Q, ∀ ζ ∈ U_Q, ∀ p q : Fin 2,
      ‖DΦ_Q i ζ p q - ((transferMat (F.sec k).returnDeriv orb tQ i) p q : ℂ)‖ ≤
        eucOpNorm (transferMat (F.sec k).returnDeriv orb tQ i) *
          (Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * Real.exp (8 * D) * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)) :=
    fun i hi ζ hζ p q => (hΦ_err i hi ζ (hU_sub hζ) p q).trans <|
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMmax_le (Real.exp_pos _).le) (Real.sqrt_nonneg _))
        (eucOpNorm_nonneg _)
  refine ⟨hrad_ge, Φ_Q, DΦ_Q, fun ζ hζ => hΦ_id ζ (hU_sub hζ),
    fun i hi => ⟨(hΦ_reg i hi).1, (hΦ_reg i hi).2.1.mono hU_sub,
      fun u v huv => (hΦ_reg i hi).2.2.1 u v (hU_sub huv), fun ζ hζ => (hΦ_reg i hi).2.2.2 ζ (hU_sub hζ)⟩,
    fun i hi1 hi2 ζ hζ => hΦ_step i hi1 hi2 ζ (hU_sub hζ), ?_, ?_⟩
  · intro p₀ hp₀ i hi
    have hp_lt : norm2 p₀ < Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / (4 * Real.exp (8 * D)) := by
      have h1 : 4 * C_B * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * Real.exp (8 * D) * Real.exp (-196 * D) < 1 := by
        calc 4 * C_B * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * Real.exp (8 * D) * Real.exp (-196 * D)
            ≤ Real.exp (D / 2) * Real.exp (8 * D) * Real.exp (-196 * D) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4CB (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp (-(187.5 : ℝ) * D) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [hD1])
          _ = 1 := Real.exp_zero
      have h2 : C_B * Real.exp (-196 * D) < Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / (4 * Real.exp (8 * D)) := by
        rw [lt_div_iff₀ (by positivity), Real.exp_neg,
          ← mul_lt_mul_iff_right₀ (Real.exp_pos ((5 * D) ^ (9 / 10 : ℝ))),
          mul_inv_cancel₀ (Real.exp_pos _).ne']
        linarith only [h1]
      exact hp₀.trans_lt h2
    have hpert := Step3.shortOuter_peak_perturbation_bounds (m_Q := 5 * D) (M_Q := Real.exp (8 * D))
      (by linarith only [hD1]) (Real.one_le_exp (by linarith only [hD1]))
      (hQ_tr i hi) (hΦ_reg i hi).1 ((hΦ_reg i hi).2.1.mono hU_sub)
      (fun u v huv => (hΦ_reg i hi).2.2.1 u v (hU_sub huv))
      (fun ζ hζ => (hΦ_reg i hi).2.2.2 ζ (hU_sub hζ)) (herr_Q i hi) hp_lt
    refine ⟨hpert.1.trans ?_, hpert.2.1.trans ?_⟩
    · have h2CB : 2 * C_B ≤ Real.exp (D / 2) := by
        have hge1 : (1 : ℝ) ≤ Real.exp ((5 * D) ^ (9 / 10 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg (by linarith only [hD1]) _)
        nlinarith only [h4CB, hge1, hCB1]
      calc 2 * Real.exp (8 * D) * norm2 p₀
          ≤ 2 * Real.exp (8 * D) * (C_B * Real.exp (-196 * D)) := mul_le_mul_of_nonneg_left hp₀ (by positivity)
        _ = (2 * C_B) * (Real.exp (8 * D) * Real.exp (-196 * D)) := by ring
        _ ≤ Real.exp (D / 2) * Real.exp (-188 * D) := by
            rw [← Real.exp_add, show 8 * D + -196 * D = -188 * D by ring]
            exact mul_le_mul_of_nonneg_right h2CB (Real.exp_pos _).le
        _ ≤ Real.exp (-187 * D) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hD1])
    · calc 4 * (Real.exp (8 * D)) ^ 2 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * norm2 p₀
          ≤ 4 * (Real.exp (8 * D)) ^ 2 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * (C_B * Real.exp (-196 * D)) :=
            mul_le_mul_of_nonneg_left hp₀ (by positivity)
        _ = (4 * C_B * Real.exp ((5 * D) ^ (9 / 10 : ℝ))) * ((Real.exp (8 * D)) ^ 2 * Real.exp (-196 * D)) := by ring
        _ ≤ Real.exp (D / 2) * Real.exp (-180 * D) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add, show (2 : ℕ) * (8 * D) + -196 * D = -180 * D by push_cast; ring]
            exact mul_le_mul_of_nonneg_right h4CB (Real.exp_pos _).le
        _ ≤ Real.exp (-178 * D) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hD1])
  · intro p₀ hp₀ i hi
    have hp_lt : norm2 p₀ < Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / (4 * Real.exp (8 * D)) := by
      have h1 : 4 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * Real.exp (8 * D) * Real.exp (-24 * D) < 1 := by
        calc 4 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * Real.exp (8 * D) * Real.exp (-24 * D)
            ≤ Real.exp (D / 2) * Real.exp (8 * D) * Real.exp (-24 * D) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4exp (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp (-(15.5 : ℝ) * D) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [hD1])
          _ = 1 := Real.exp_zero
      have h2 : Real.exp (-24 * D) < Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / (4 * Real.exp (8 * D)) := by
        rw [lt_div_iff₀ (by positivity), Real.exp_neg,
          ← mul_lt_mul_iff_right₀ (Real.exp_pos ((5 * D) ^ (9 / 10 : ℝ))),
          mul_inv_cancel₀ (Real.exp_pos _).ne']
        linarith only [h1]
      exact hp₀.trans_lt h2
    have hpert := Step3.shortOuter_peak_perturbation_bounds (m_Q := 5 * D) (M_Q := Real.exp (8 * D))
      (by linarith only [hD1]) (Real.one_le_exp (by linarith only [hD1]))
      (hQ_tr i hi) (hΦ_reg i hi).1 ((hΦ_reg i hi).2.1.mono hU_sub)
      (fun u v huv => (hΦ_reg i hi).2.2.1 u v (hU_sub huv))
      (fun ζ hζ => (hΦ_reg i hi).2.2.2 ζ (hU_sub hζ)) (herr_Q i hi) hp_lt
    refine ⟨hpert.1.trans ?_, hpert.2.1.trans ?_⟩
    · have h2le : (2 : ℝ) ≤ Real.exp (D / 2) := by
        have hge1 : (1 : ℝ) ≤ Real.exp ((5 * D) ^ (9 / 10 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg (by linarith only [hD1]) _)
        nlinarith only [h4exp, hge1]
      calc 2 * Real.exp (8 * D) * norm2 p₀
          ≤ 2 * (Real.exp (8 * D) * Real.exp (-24 * D)) := by
            have := mul_le_mul_of_nonneg_left hp₀ (by positivity : 0 ≤ 2 * Real.exp (8 * D)); linarith only [this]
        _ ≤ Real.exp (D / 2) * Real.exp (-16 * D) := by
            rw [← Real.exp_add, show 8 * D + -24 * D = -16 * D by ring]
            exact mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
        _ ≤ Real.exp (-15 * D) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hD1])
    · calc 4 * (Real.exp (8 * D)) ^ 2 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * norm2 p₀
          ≤ 4 * (Real.exp (8 * D)) ^ 2 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * Real.exp (-24 * D) :=
            mul_le_mul_of_nonneg_left hp₀ (by positivity)
        _ = (4 * Real.exp ((5 * D) ^ (9 / 10 : ℝ))) * ((Real.exp (8 * D)) ^ 2 * Real.exp (-24 * D)) := by ring
        _ ≤ Real.exp (D / 2) * Real.exp (-8 * D) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add, show (2 : ℕ) * (8 * D) + -24 * D = -8 * D by push_cast; ring]
            exact mul_le_mul_of_nonneg_right h4exp (Real.exp_pos _).le
        _ ≤ Real.exp (-7 * D) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hD1])

private lemma shortOuter_oa_disks_assemble {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k x C_B W_const : ℝ}
    {orb : ℤ → Torus} {t₁ t₂ oQ aQ e_ext : ℤ}
    (hx1 : 1 ≤ x) (hCB_le : C_B ≤ x)
    (hx_910 : x ^ (9 / 10 : ℝ) ≤ x / 200)
    (h64 : 64 * Real.exp (x ^ (9 / 10 : ℝ)) ≤ Real.exp (x / 100))
    (hoQ_mem : t₁ ≤ oQ ∧ oQ ≤ t₂) (haQ_mem : aQ ∈ Finset.Icc t₁ t₂)
    (hdist1 : ((t₁ - e_ext).natAbs : ℝ) ≤ W_const * x ^ (4 / 3 : ℝ))
    (hdist2 : ((t₂ - e_ext).natAbs : ℝ) ≤ W_const * x ^ (4 / 3 : ℝ))
    (hoa_tr : ∀ j ∈ Finset.Icc t₁ t₂, eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ j) ≤ Real.exp (3 * (x / 100)))
    (hdisk : HasScaleTransferDisks F k orb e_ext W_const C_B) :
    let d := x / 100; let I_oa : Finset ℤ := Finset.Icc t₁ t₂
    let rad_oa := Real.exp (-(x ^ (9 / 10 : ℝ))) / Real.exp (3 * d)
    let U_oa : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_oa ^ 2 }
    Real.exp (-4 * d) ≤ rad_oa ∧
    ∃ (Φ_oa : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ_oa : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ U_oa, Φ_oa oQ ζ = ζ) ∧
      (∀ i ∈ I_oa, Φ_oa i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_oa i) U_oa ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_oa → (Φ_oa i (u, v)).1.im = 0 ∧ (Φ_oa i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ U_oa, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_oa i) ζ w =
          (DΦ_oa i ζ 0 0 * w.1 + DΦ_oa i ζ 0 1 * w.2, DΦ_oa i ζ 1 0 * w.1 + DΦ_oa i ζ 1 1 * w.2))) ∧
      (∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U_oa,
        ‖(Φ_oa i ζ).1‖ ^ 2 + ‖(Φ_oa i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        Φ_oa (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ_oa i ζ)) ∧
      (∀ p_o : ℝ × ℝ, norm2 p_o < rad_oa / 4 →
        let D_re (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun p q' => (DΦ_oa aQ (q.1, q.2) p q').re)
        eucOpNorm (D_re p_o) ≤ Real.exp (10 * d) ∧
        ∀ q : ℝ × ℝ, norm2 (q - p_o) < rad_oa / 4 →
          eucOpNorm (D_re q - D_re p_o) ≤ Real.exp (31 * d) * norm2 (q - p_o)) := by
  let d := x / 100; let I_oa : Finset ℤ := Finset.Icc t₁ t₂
  let rad_oa := Real.exp (-(x ^ (9 / 10 : ℝ))) / Real.exp (3 * d)
  let U_oa : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_oa ^ 2 }
  have hrad_ge : Real.exp (-4 * d) ≤ rad_oa := by
    dsimp [rad_oa, d]; rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith only [hx_910, hx1])
  have hoQ_in : oQ ∈ I_oa := Finset.mem_Icc.mpr hoQ_mem
  obtain ⟨Φ_oa, DΦ_oa, hΦ_id, hΦ_reg, hΦ_step, hΦ_err⟩ :=
    hdisk x hCB_le t₁ t₂ oQ hoQ_mem.1 hoQ_mem.2 hdist1 hdist2
  let hne_oa : I_oa.Nonempty := ⟨oQ, hoQ_in⟩
  let M_max : ℝ := Finset.sup' I_oa hne_oa (fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ i))
  have hMmax_ge1 : 1 ≤ M_max := by
    have h1 := Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ i)) hoQ_in
    rwa [transferMat_self, eucOpNorm_one_mat] at h1
  have hMmax_le : M_max ≤ Real.exp (3 * d) := Finset.sup'_le hne_oa _ hoa_tr
  have hrad_le : rad_oa ≤ Real.exp (-(x ^ (9 / 10 : ℝ))) / M_max :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith only [hMmax_ge1]) hMmax_le
  have hrad_pos : 0 < rad_oa := by dsimp [rad_oa]; positivity
  have hU_sub : U_oa ⊆ { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(x ^ (9 / 10 : ℝ))) / M_max) ^ 2 } :=
    fun ζ hζ => lt_of_lt_of_le hζ (pow_le_pow_left₀ hrad_pos.le hrad_le 2)
  have herr_oa : ∀ ζ ∈ U_oa, ∀ p q : Fin 2,
      ‖DΦ_oa aQ ζ p q - ((transferMat (F.sec k).returnDeriv orb oQ aQ) p q : ℂ)‖ ≤
        eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ aQ) *
          (Real.exp (x ^ (9 / 10 : ℝ)) * Real.exp (3 * d) * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)) :=
    fun ζ hζ p q => (hΦ_err aQ haQ_mem ζ (hU_sub hζ) p q).trans <|
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMmax_le (Real.exp_pos _).le) (Real.sqrt_nonneg _))
        (eucOpNorm_nonneg _)
  refine ⟨hrad_ge, Φ_oa, DΦ_oa, fun ζ hζ => hΦ_id ζ (hU_sub hζ),
    fun i hi => ⟨(hΦ_reg i hi).1, (hΦ_reg i hi).2.1.mono hU_sub,
      fun u v huv => (hΦ_reg i hi).2.2.1 u v (hU_sub huv), fun ζ hζ => (hΦ_reg i hi).2.2.2 ζ (hU_sub hζ)⟩,
    fun i hi1 hi2 ζ hζ => hΦ_step i hi1 hi2 ζ (hU_sub hζ), fun p_o hp_o => ?_⟩
  have hp_lt : norm2 p_o < Real.exp (-(x ^ (9 / 10 : ℝ))) / (4 * Real.exp (3 * d)) := by
    have heq : rad_oa / 4 = Real.exp (-(x ^ (9 / 10 : ℝ))) / (4 * Real.exp (3 * d)) := by dsimp [rad_oa]; ring
    rwa [← heq]
  have hd_pos : 0 < d := by dsimp [d]; linarith only [hx1]
  have hres := Step3.shortOuter_deriv_and_d2_bounds (m_o := x) (M_oa := Real.exp (3 * d))
    (by linarith only [hx1]) (Real.one_le_exp (by linarith only [hd_pos]))
    (hoa_tr aQ haQ_mem) ((hΦ_reg aQ haQ_mem).2.1.mono hU_sub)
    (fun ζ hζ => (hΦ_reg aQ haQ_mem).2.2.2 ζ (hU_sub hζ)) herr_oa hp_lt
  have h2le : (2 : ℝ) ≤ Real.exp d := by
    have hge1 : (1 : ℝ) ≤ Real.exp (x ^ (9 / 10 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg (by linarith only [hx1]) _)
    dsimp [d]; nlinarith only [h64, hge1]
  refine ⟨hres.1.trans ?_, fun q hq => (hres.2 q hq).trans ?_⟩
  · calc 2 * Real.exp (3 * d) ≤ Real.exp d * Real.exp (3 * d) := mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
      _ = Real.exp (4 * d) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (10 * d) := Real.exp_le_exp.mpr (by linarith only [hd_pos])
  · have hcoef : 64 * Real.exp (3 * d) / rad_oa ≤ Real.exp (31 * d) := by
      have hrew : 64 * Real.exp (3 * d) / rad_oa = (64 * Real.exp (x ^ (9 / 10 : ℝ))) * Real.exp (6 * d) := by
        dsimp [rad_oa]
        rw [div_div_eq_mul_div, Real.exp_neg, div_inv_eq_mul]
        have hsq : Real.exp (3 * d) * Real.exp (3 * d) = Real.exp (6 * d) := by rw [← Real.exp_add]; congr 1; ring
        rw [show 64 * Real.exp (3 * d) * Real.exp (3 * d) * Real.exp (x ^ (9 / 10 : ℝ)) =
          64 * (Real.exp (3 * d) * Real.exp (3 * d)) * Real.exp (x ^ (9 / 10 : ℝ)) by ring, hsq]; ring
      rw [hrew]
      calc (64 * Real.exp (x ^ (9 / 10 : ℝ))) * Real.exp (6 * d)
          ≤ Real.exp d * Real.exp (6 * d) := mul_le_mul_of_nonneg_right h64 (Real.exp_pos _).le
        _ = Real.exp (7 * d) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (31 * d) := Real.exp_le_exp.mpr (by linarith only [hd_pos])
    exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)

private lemma shortOuter_oa_transfer_and_disks {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k x C_B C_tr M_sh lam : ℝ} {M_idx K_sh : ℕ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {oP' oQ' oQ aQ' aQ tQ : ℤ}
    (hCB1 : 1 ≤ C_B) (hCtr1 : 1 ≤ C_tr) (hMsh1 : 1 ≤ M_sh) (hlam : lam < 2)
    (hx1 : 1 ≤ x) (hCB_x : 100 * C_B ≤ x)
    (hx_dist : 2 * ((C_B * (2 * (x / 100) + 4 * C_B)) ^ (5 / 4 : ℝ) + 2) + 1 + (K_sh : ℝ) ≤
      ((M_idx + 1 : ℕ) : ℝ) * x ^ (4 / 3 : ℝ))
    (hx_910 : x ^ (9 / 10 : ℝ) ≤ x / 200)
    (hx_ext : 4 * M_sh ^ (2 * K_sh) * C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B) ≤ Real.exp (x / 100))
    (hx_64 : 64 * Real.exp (x ^ (9 / 10 : ℝ)) ≤ Real.exp (x / 100))
    (hord_oa : (oP' < 0 ∧ 0 < tQ ∧ tQ < aQ' ∧ aQ' < oQ') ∨ (oQ' < aQ' ∧ aQ' < tQ ∧ tQ < 0 ∧ 0 < oP'))
    (hKo : -(K_sh : ℤ) ≤ oQ' - oQ ∧ oQ' - oQ ≤ (K_sh : ℤ))
    (hKa : -(K_sh : ℤ) ≤ aQ' - aQ ∧ aQ' - aQ ≤ (K_sh : ℤ))
    (hhoQ : |h oQ' + x| ≤ C_B) (hhaQ : |h aQ' + (99 / 100 : ℝ) * x| ≤ C_B)
    (hdet_all : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1)
    (hcons_H : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
      matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp ((h (t + 1) + x) - (h t + x)) • e (t + 1))
    (hstep_all : ∀ t : ℤ, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
      (2 * C_B) * (2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ)) ^ (2 * C_B))
    (hstep_near_oQ : ∀ t : ℤ, (t - oQ').natAbs ≤ K_sh → eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ M_sh)
    (hstep_near_aQ : ∀ t : ℤ, (t - aQ').natAbs ≤ K_sh → eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ M_sh)
    (hH_ge_negCB : ∀ t : ℤ, min oQ' 0 ≤ t → t ≤ max oQ' 0 → -C_B ≤ h t + x)
    (hshQ_x : ∀ t : ℤ, min (min 0 tQ) oQ' ≤ t → t ≤ max (max 0 tQ) oQ' →
      h t ≤ h tQ + C_B ∧ ∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t → x + h t ≤ lam * (x + h s) + C_B)
    (hend_x_raw : ∀ t : ℤ, min oP' oQ' ≤ t → t ≤ max oP' oQ' →
      (min ((t - oP').natAbs : ℝ) ((t - oQ').natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h t)
    (htr_bd : ∀ (DR : Torus → Matrix (Fin 2) (Fin 2) ℝ) (orb : ℤ → Torus) (H : ℤ → ℝ) (e : ℤ → ℝ × ℝ)
      (o₁ o₂ a b : ℤ) (m : ℝ), a ≤ b →
      (∀ t ∈ Set.Icc a b, (DR (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
        matApp (DR (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1)) →
      (∀ t ∈ Set.Icc a b, eucOpNorm (DR (orb t)) ≤ (2 * C_B) * (2 + (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)) ^ (2 * C_B)) →
      (∀ t ∈ Set.Icc a b, ((min (t - o₁).natAbs (t - o₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 1 * H t) →
      (∀ t ∈ Set.Icc a b, m ≤ H t) →
      ∀ i ∈ Set.Icc a b, ∀ j ∈ Set.Icc a b,
        eucOpNorm (transferMat DR orb i j) ≤ C_tr * (2 + |m|) ^ C_tr * Real.exp (H i + H j - 2 * m))
    (hdisk_oQ : HasScaleTransferDisks F k orb oQ' ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hoQ_mem : oQ ∈ Finset.Icc (min (min oQ oQ') (min aQ aQ')) (max (max oQ oQ') (max aQ aQ')))
    (haQ_mem : aQ ∈ Finset.Icc (min (min oQ oQ') (min aQ aQ')) (max (max oQ oQ') (max aQ aQ'))) :
    let d := x / 100
    let I_oa : Finset ℤ := Finset.Icc (min (min oQ oQ') (min aQ aQ')) (max (max oQ oQ') (max aQ aQ'))
    (∀ j ∈ I_oa, eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ j) ≤ Real.exp (3 * d)) ∧
    (let rad_oa := Real.exp (-(x ^ (9 / 10 : ℝ))) / Real.exp (3 * d)
     let U_oa : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_oa ^ 2 }
     Real.exp (-4 * d) ≤ rad_oa ∧
     ∃ (Φ_oa : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ_oa : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
       (∀ ζ ∈ U_oa, Φ_oa oQ ζ = ζ) ∧
       (∀ i ∈ I_oa, Φ_oa i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_oa i) U_oa ∧
         (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_oa → (Φ_oa i (u, v)).1.im = 0 ∧ (Φ_oa i (u, v)).2.im = 0) ∧
         (∀ ζ ∈ U_oa, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_oa i) ζ w =
           (DΦ_oa i ζ 0 0 * w.1 + DΦ_oa i ζ 0 1 * w.2, DΦ_oa i ζ 1 0 * w.1 + DΦ_oa i ζ 1 1 * w.2))) ∧
       (∀ i : ℤ, min (min oQ oQ') (min aQ aQ') ≤ i → i < max (max oQ oQ') (max aQ aQ') → ∀ ζ ∈ U_oa,
         ‖(Φ_oa i ζ).1‖ ^ 2 + ‖(Φ_oa i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
         Φ_oa (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ_oa i ζ)) ∧
       (∀ p_o : ℝ × ℝ, norm2 p_o < rad_oa / 4 →
         let D_re (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun p q' => (DΦ_oa aQ (q.1, q.2) p q').re)
         eucOpNorm (D_re p_o) ≤ Real.exp (10 * d) ∧
         ∀ q : ℝ × ℝ, norm2 (q - p_o) < rad_oa / 4 →
           eucOpNorm (D_re q - D_re p_o) ≤ Real.exp (31 * d) * norm2 (q - p_o))) := by
  let d := x / 100
  let I_oa : Finset ℤ := Finset.Icc (min (min oQ oQ') (min aQ aQ')) (max (max oQ oQ') (max aQ aQ'))
  have hd_nn : 0 ≤ d := by dsimp [d]; linarith only [hx1]
  have hCB0 : 0 ≤ C_B := by linarith only [hCB1]
  have hMsh0 : 0 ≤ M_sh := by linarith only [hMsh1]
  have hoa_H_hi : ∀ s : ℤ, min oQ' aQ' ≤ s → s ≤ max oQ' aQ' → h s + x ≤ 2 * d + 3 * C_B := fun s hs1 hs2 => by
    have hsh := (hshQ_x s (by rcases hord_oa with h1 | h2 <;> omega) (by rcases hord_oa with h1 | h2 <;> omega)).2
      aQ' (by rcases hord_oa with h1 | h2 <;> omega) (by rcases hord_oa with h1 | h2 <;> omega)
    have hxa : x + h aQ' ≤ d + C_B := by dsimp [d]; linarith only [(abs_le.mp hhaQ).2]
    have hxa_nn : 0 ≤ x + h aQ' := by
      have h1 := hH_ge_negCB aQ' (by rcases hord_oa with h1 | h2 <;> omega) (by rcases hord_oa with h1 | h2 <;> omega)
      dsimp [d] at *; linarith only [(abs_le.mp hhaQ).1, hCB_x, h1]
    nlinarith only [hsh, hxa, hxa_nn, hlam, hCB1, hx1]
  have hoa_dist_base : ∀ t : ℤ, min oQ' aQ' ≤ t → t ≤ max oQ' aQ' →
      ((t - oQ').natAbs : ℝ) ≤ 2 * ((C_B * (2 * d + 4 * C_B)) ^ (5 / 4 : ℝ) + 2) + 1 := by
    let K_x : ℕ := Nat.ceil ((C_B * (2 * d + 4 * C_B)) ^ (5 / 4 : ℝ)) + 1
    have hmin_K : ∀ s : ℤ, min oQ' aQ' ≤ s → s ≤ max oQ' aQ' → min (s - oP').natAbs (s - oQ').natAbs ≤ K_x := fun s hs1 hs2 => by
      have hxs : h s + x ≤ 2 * d + 3 * C_B := hoa_H_hi s hs1 hs2
      have hend := hend_x_raw s (by rcases hord_oa with h1 | h2 <;> omega) (by rcases hord_oa with h1 | h2 <;> omega)
      set dm : ℕ := min (s - oP').natAbs (s - oQ').natAbs
      have hcast : (dm : ℝ) = min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ) := by exact_mod_cast (Nat.cast_min _ _)
      have hrp : (dm : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (2 * d + 4 * C_B) := by
        rw [hcast]
        have h1 : min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 2 * d + 4 * C_B := by
          linarith only [hend, hxs]
        exact ((div_le_iff₀ (by linarith only [hCB1])).mp h1).trans_eq (by ring)
      have hle : (dm : ℝ) ≤ (C_B * (2 * d + 4 * C_B)) ^ (5 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg dm) _) hrp (by norm_num : (0 : ℝ) ≤ 5 / 4)
        rwa [← Real.rpow_mul (Nat.cast_nonneg dm), show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h1
      exact ((Nat.cast_le (α := ℝ)).mp (hle.trans (Nat.le_ceil _))).trans (Nat.le_succ _)
    intro t ht1 ht2
    have hopp : (oP' < 0 ∧ 0 ≤ aQ' ∧ aQ' ≤ oQ') ∨ (oQ' ≤ aQ' ∧ aQ' ≤ 0 ∧ 0 < oP') := by
      rcases hord_oa with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hd_le := qSide_connected_dist_le hopp hmin_K t ht1 ht2
    have hK_le : (K_x : ℝ) ≤ (C_B * (2 * d + 4 * C_B)) ^ (5 / 4 : ℝ) + 2 := by
      dsimp [K_x]; push_cast
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : 0 ≤ C_B * (2 * d + 4 * C_B)) (5 / 4 : ℝ))]
    have hcast_le : ((t - oQ').natAbs : ℝ) ≤ 2 * (K_x : ℝ) + 1 := by exact_mod_cast hd_le
    linarith only [hcast_le, hK_le]
  have hoa_dist : ∀ t ∈ I_oa, ((t - oQ').natAbs : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) * x ^ (4 / 3 : ℝ) := fun t ht => by
    simp only [I_oa, Finset.mem_Icc] at ht
    let t' : ℤ := max (min oQ' aQ') (min (max oQ' aQ') t)
    have ht'_in : min oQ' aQ' ≤ t' ∧ t' ≤ max oQ' aQ' := ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
    have hnear : (t - t').natAbs ≤ K_sh := by dsimp [t']; omega
    have htri : ((t - oQ').natAbs : ℝ) ≤ ((t' - oQ').natAbs : ℝ) + (K_sh : ℝ) := by
      have h1 : (t - oQ').natAbs ≤ (t' - oQ').natAbs + (t - t').natAbs := by omega
      exact_mod_cast h1.trans (Nat.add_le_add_left hnear _)
    linarith only [htri, hoa_dist_base t' ht'_in.1 ht'_in.2, hx_dist]
  have hoa_tr : ∀ j ∈ I_oa, eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ j) ≤ Real.exp (3 * d) := by
    have htr_in := htr_bd (F.sec k).returnDeriv orb (fun t => h t + x) e oP' oQ' (min oQ' aQ') (max oQ' aQ') (-C_B)
      min_le_max (fun t _ => hcons_H t) (fun t _ => hstep_all t)
      (fun t ⟨ht1, ht2⟩ => by
        have h1 := hend_x_raw t (by rcases hord_oa with h1 | h2 <;> omega) (by rcases hord_oa with h1 | h2 <;> omega)
        simpa [one_mul, add_comm] using h1)
      (fun t ⟨ht1, ht2⟩ => hH_ge_negCB t (by rcases hord_oa with h1 | h2 <;> omega) (by rcases hord_oa with h1 | h2 <;> omega))
    intro j hj
    simp only [I_oa, Finset.mem_Icc] at hj
    let j' : ℤ := max (min oQ' aQ') (min (max oQ' aQ') j)
    have hoQ'_in : oQ' ∈ Set.Icc (min oQ' aQ') (max oQ' aQ') := ⟨min_le_left _ _, le_max_left _ _⟩
    have hj'_in : j' ∈ Set.Icc (min oQ' aQ') (max oQ' aQ') := ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
    have hstep_oo : eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ oQ') ≤ 2 * M_sh ^ K_sh := by
      refine (eucOpNorm_transferMat_bounded_steps hdet_all hMsh1 fun t ht1 ht2 => hstep_near_oQ t (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMsh1 (by omega)) (by norm_num)
    have hstep_jj : eucOpNorm (transferMat (F.sec k).returnDeriv orb j' j) ≤ 2 * M_sh ^ K_sh := by
      refine (eucOpNorm_transferMat_bounded_steps hdet_all hMsh1 fun t ht1 ht2 => ?_).trans ?_
      · by_cases h1 : (t - oQ').natAbs ≤ K_sh
        · exact hstep_near_oQ t h1
        · exact hstep_near_aQ t (by dsimp [j'] at ht1 ht2; omega)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMsh1 (by dsimp [j']; omega)) (by norm_num)
    have hin_oj := htr_in oQ' hoQ'_in j' hj'_in
    have hin_bd : eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ' j') ≤
        C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B) * Real.exp (2 * d) := by
      have habs : |-C_B| = C_B := by rw [abs_neg, abs_of_pos (by linarith only [hCB1])]
      rw [habs] at hin_oj
      have hexp : (h oQ' + x) + (h j' + x) - 2 * (-C_B) ≤ 6 * C_B + 2 * d := by
        linarith only [(abs_le.mp hhoQ).2, hoa_H_hi j' hj'_in.1 hj'_in.2]
      calc eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ' j')
          ≤ C_tr * (2 + C_B) ^ C_tr * Real.exp ((h oQ' + x) + (h j' + x) - 2 * (-C_B)) := hin_oj
        _ ≤ C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B + 2 * d) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
        _ = C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B) * Real.exp (2 * d) := by
            rw [Real.exp_add]; ring
    rw [← transferMat_comp hdet_all oQ j' j, ← transferMat_comp hdet_all oQ oQ' j']
    have hprod : eucOpNorm (transferMat (F.sec k).returnDeriv orb j' j *
        (transferMat (F.sec k).returnDeriv orb oQ' j' * transferMat (F.sec k).returnDeriv orb oQ oQ')) ≤
        4 * M_sh ^ (2 * K_sh) * C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B) * Real.exp (2 * d) := by
      calc eucOpNorm (transferMat (F.sec k).returnDeriv orb j' j *
              (transferMat (F.sec k).returnDeriv orb oQ' j' * transferMat (F.sec k).returnDeriv orb oQ oQ'))
          ≤ eucOpNorm (transferMat (F.sec k).returnDeriv orb j' j) *
              (eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ' j') *
                eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ oQ')) :=
            (eucOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _))
        _ ≤ (2 * M_sh ^ K_sh) * ((C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B) * Real.exp (2 * d)) * (2 * M_sh ^ K_sh)) :=
            mul_le_mul hstep_jj (mul_le_mul hin_bd hstep_oo (eucOpNorm_nonneg _) (by positivity))
              (mul_nonneg (eucOpNorm_nonneg _) (eucOpNorm_nonneg _)) (by positivity)
        _ = 4 * M_sh ^ (2 * K_sh) * C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B) * Real.exp (2 * d) := by
            rw [mul_comm 2 K_sh, pow_mul, sq]; ring
    calc eucOpNorm (transferMat (F.sec k).returnDeriv orb j' j *
            (transferMat (F.sec k).returnDeriv orb oQ' j' * transferMat (F.sec k).returnDeriv orb oQ oQ'))
        ≤ 4 * M_sh ^ (2 * K_sh) * C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B) * Real.exp (2 * d) := hprod
      _ ≤ Real.exp d * Real.exp (2 * d) := mul_le_mul_of_nonneg_right hx_ext (Real.exp_pos _).le
      _ = Real.exp (3 * d) := by rw [← Real.exp_add]; congr 1; ring
  have hoa_disks := shortOuter_oa_disks_assemble hx1 (by linarith only [hCB_x, hCB1]) hx_910 hx_64
    (Finset.mem_Icc.mp hoQ_mem) haQ_mem
    (hoa_dist _ (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hoQ_mem).1.trans (Finset.mem_Icc.mp hoQ_mem).2⟩))
    (hoa_dist _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hoQ_mem).1.trans (Finset.mem_Icc.mp hoQ_mem).2, le_rfl⟩))
    hoa_tr hdisk_oQ
  exact ⟨hoa_tr, hoa_disks⟩

/-! ## 3. Main `Q`-Side & Short Outer Segment Theorem (`R22` L117–120) -/

/-- **Column `Q`-side perturbation & short outer segment derivative bounds (`R22` L117–120,
`R21` L139, L174, L192):**
For every entry `(r, c)` (`r, c ≤ M_idx`), eventually along the full sequence `n → ∞`:
1. On the whole `Q`-side `I_Q` covering `{oQ, oQ', tQ, aQ, aQ', 0}`, every central transfer has
   `eucOpNorm ≤ exp (8 * D)`, and `HasScaleTransferDisks` centered at `tQ` gives:
   - for `norm2 p₀ ≤ C_B * exp (-196 * D)`: position shift `≤ exp (-187 * D)` and matrix shift `≤ exp (-178 * D)`;
   - for `norm2 p₀ ≤ exp (-24 * D)`: position shift `≤ exp (-15 * D)` and matrix shift `≤ exp (-7 * D)`.
2. On the short outer segment `I_oa` covering `{oQ, oQ', aQ, aQ'}`, every central transfer from `oQ` has
   `eucOpNorm ≤ exp (3 * d)`, and `HasScaleTransferDisks` centered at `oQ` gives `rad_oa ≥ exp (-4 * d)`
   such that for every `p_o` with `norm2 p_o < rad_oa / 4`:
   - `eucOpNorm (Df_{oa}(p_o)) ≤ exp (10 * d)`,
   - `∀ q, norm2 (q - p_o) < rad_oa / 4 → eucOpNorm (Df_{oa}(q) - Df_{oa}(p_o)) ≤ exp (31 * d) * norm2 (q - p_o)`. -/
theorem col_shortOuter_and_peak_perturbation {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    ∃ C_B : ℝ, 1 ≤ C_B ∧ ∀ᶠ n in atTop,
      let k := ks (T.sub n); let x := T.x_off n ω; let d := x / 100; let D := T.D_band n ω
      let orb := T.mainOrb n r c ω
      let tQ := T.dateQ n r c ω
      let aQ := T.extQ_X n 0 c ω; let aQ' := T.extQ_X n r c ω
      let oQ := T.extQ_x n 0 c ω; let oQ' := T.extQ_x n r c ω
      let I_Q : Finset ℤ := Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0)
      let I_oa : Finset ℤ := Finset.Icc (min (min oQ oQ') (min aQ aQ')) (max (max oQ oQ') (max aQ aQ'))
      tQ ∈ I_Q ∧ aQ ∈ I_Q ∧ aQ' ∈ I_Q ∧ oQ ∈ I_Q ∧ oQ' ∈ I_Q ∧ (0 : ℤ) ∈ I_Q ∧
      oQ ∈ I_oa ∧ oQ' ∈ I_oa ∧ aQ ∈ I_oa ∧ aQ' ∈ I_oa ∧
      (∀ i ∈ I_Q, ∀ j ∈ I_Q, eucOpNorm (transferMat (F.sec k).returnDeriv orb i j) ≤ Real.exp (8 * D)) ∧
      (let rad_Q := Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)
       let U_Q : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_Q ^ 2 }
       Real.exp (-9 * D) ≤ rad_Q ∧
       ∃ (Φ_Q : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ_Q : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
         (∀ ζ ∈ U_Q, Φ_Q tQ ζ = ζ) ∧
         (∀ i ∈ I_Q, Φ_Q i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_Q i) U_Q ∧
           (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_Q → (Φ_Q i (u, v)).1.im = 0 ∧ (Φ_Q i (u, v)).2.im = 0) ∧
           (∀ ζ ∈ U_Q, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_Q i) ζ w =
             (DΦ_Q i ζ 0 0 * w.1 + DΦ_Q i ζ 0 1 * w.2, DΦ_Q i ζ 1 0 * w.1 + DΦ_Q i ζ 1 1 * w.2))) ∧
         (∀ i : ℤ, min (min oQ oQ') 0 ≤ i → i < max (max oQ oQ') 0 → ∀ ζ ∈ U_Q,
           ‖(Φ_Q i ζ).1‖ ^ 2 + ‖(Φ_Q i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
           Φ_Q (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ_Q i ζ)) ∧
         (∀ p₀ : ℝ × ℝ, norm2 p₀ ≤ C_B * Real.exp (-196 * D) → ∀ i ∈ I_Q,
           norm2 ((Φ_Q i (p₀.1, p₀.2)).1.re, (Φ_Q i (p₀.1, p₀.2)).2.re) ≤ Real.exp (-187 * D) ∧
           eucOpNorm (Matrix.of (fun p q => (DΦ_Q i (p₀.1, p₀.2) p q).re) -
             transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (-178 * D)) ∧
         (∀ p₀ : ℝ × ℝ, norm2 p₀ ≤ Real.exp (-24 * D) → ∀ i ∈ I_Q,
           norm2 ((Φ_Q i (p₀.1, p₀.2)).1.re, (Φ_Q i (p₀.1, p₀.2)).2.re) ≤ Real.exp (-15 * D) ∧
           eucOpNorm (Matrix.of (fun p q => (DΦ_Q i (p₀.1, p₀.2) p q).re) -
             transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (-7 * D))) ∧
      (∀ j ∈ I_oa, eucOpNorm (transferMat (F.sec k).returnDeriv orb oQ j) ≤ Real.exp (3 * d)) ∧
      (let rad_oa := Real.exp (-(x ^ (9 / 10 : ℝ))) / Real.exp (3 * d)
       let U_oa : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_oa ^ 2 }
       Real.exp (-4 * d) ≤ rad_oa ∧
       ∃ (Φ_oa : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ_oa : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
         (∀ ζ ∈ U_oa, Φ_oa oQ ζ = ζ) ∧
         (∀ i ∈ I_oa, Φ_oa i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_oa i) U_oa ∧
           (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_oa → (Φ_oa i (u, v)).1.im = 0 ∧ (Φ_oa i (u, v)).2.im = 0) ∧
           (∀ ζ ∈ U_oa, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_oa i) ζ w =
             (DΦ_oa i ζ 0 0 * w.1 + DΦ_oa i ζ 0 1 * w.2, DΦ_oa i ζ 1 0 * w.1 + DΦ_oa i ζ 1 1 * w.2))) ∧
         (∀ i : ℤ, min (min oQ oQ') (min aQ aQ') ≤ i → i < max (max oQ oQ') (max aQ aQ') → ∀ ζ ∈ U_oa,
           ‖(Φ_oa i ζ).1‖ ^ 2 + ‖(Φ_oa i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
           Φ_oa (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ_oa i ζ)) ∧
         (∀ p_o : ℝ × ℝ, norm2 p_o < rad_oa / 4 →
           let D_re (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun p q' => (DΦ_oa aQ (q.1, q.2) p q').re)
           eucOpNorm (D_re p_o) ≤ Real.exp (10 * d) ∧
           ∀ q : ℝ × ℝ, norm2 (q - p_o) < rad_oa / 4 →
             eucOpNorm (D_re q - D_re p_o) ≤ Real.exp (31 * d) * norm2 (q - p_o))) := by
  obtain ⟨C_B, _, n₀, hCB1, _, hlaw⟩ := hω.array_laws
  obtain ⟨C_tr, hCtr1, htr_bd⟩ := transferMat_height_bound (C_s := 2 * C_B) (C_e := C_B) (K_end := 1)
    (by linarith only [hCB1]) hCB1 le_rfl
  let K_sh : ℕ := ⌈C_B⌉₊
  let M_sh : ℝ := 2 * C_B * (2 + (K_sh : ℝ)) ^ C_B
  have hMsh1 : 1 ≤ M_sh := by
    have h1 : (1 : ℝ) ≤ (2 + (K_sh : ℝ)) ^ C_B :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K_sh]) (by linarith only [hCB1])
    dsimp [M_sh]; nlinarith only [hCB1, h1]
  let C_ext_Q : ℝ := 4 * M_sh ^ (2 * K_sh) * C_tr * (2 + C_B) ^ C_tr * Real.exp (4 * C_B + 2)
  let C_ext_oa : ℝ := 4 * M_sh ^ (2 * K_sh) * C_tr * (2 + C_B) ^ C_tr * Real.exp (6 * C_B)
  have hMsh0 : 0 ≤ M_sh := by linarith only [hMsh1]
  have hCextQ_pos : 0 < C_ext_Q := by dsimp [C_ext_Q]; positivity
  have hCextoa_pos : 0 < C_ext_oa := by dsimp [C_ext_oa]; positivity
  have hD_top : Tendsto (fun n => T.D_band n ω) atTop atTop := hω.D_top
  have hx_top : Tendsto (fun n => T.x_off n ω) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 32) hD_top)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (hlaw n hn).2.2.2.2.1.trans (min_le_left _ _)
  obtain ⟨hD_ev, hx_ev⟩ := col_shortOuter_thresholds (M_idx := M_idx) (K_sh := K_sh) hCB1 hCextQ_pos hCextoa_pos
  refine ⟨C_B, hCB1, ?_⟩
  filter_upwards [eventually_ge_atTop n₀, hD_top.eventually hD_ev, hx_top.eventually hx_ev] with n hn hD_b hx_b
  let k := ks (T.sub n); let x := T.x_off n ω; let d := x / 100; let D := T.D_band n ω
  let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
  let tQ := T.dateQ n r c ω
  let aQ := T.extQ_X n 0 c ω; let aQ' := T.extQ_X n r c ω
  let oQ := T.extQ_x n 0 c ω; let oQ' := T.extQ_x n r c ω
  let oP' := T.extP_x n r c ω; let aP' := T.extP_X n r c ω
  have hL := hlaw n hn
  have hrc := hL.2.2.2.2.2.2.2.2.2 r hr c hc
  have h0c := hL.2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) c hc
  have hb_lt_2D : T.b_edge n ω < 2 * D := hL.2.2.2.1
  have hmin_x : (1 / 32 : ℝ) * D ≤ min x (T.b_edge n ω - x) := hL.2.2.2.2.1
  rcases hrc with ⟨hcons, _, hord, hhtQ, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hhoQ, _, hhaQ, _, hmin_oQ, _, _, _, hoQ_diff, _, haQ_diff, hsb_all, _, hshQ_x, _, _, _,
    hinnerQ, hend_x_raw, _, _, hdisk_oQ, _, _, _, _, _, _, _, _⟩
  have hord0c := h0c.2.2.1
  have hdet_all : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1 := fun t => (hcons.2 t).2.2.2.1
  have hord_cases : (oP' < aP' ∧ aP' < T.dateP n r c ω ∧ T.dateP n r c ω < 0 ∧ 0 < tQ ∧ tQ < aQ' ∧ aQ' < oQ' ∧
      0 < T.dateQ n 0 c ω ∧ T.dateQ n 0 c ω < aQ ∧ aQ < oQ) ∨
      (oQ' < aQ' ∧ aQ' < tQ ∧ tQ < 0 ∧ 0 < T.dateP n r c ω ∧ T.dateP n r c ω < aP' ∧ aP' < oP' ∧
      oQ < aQ ∧ aQ < T.dateQ n 0 c ω ∧ T.dateQ n 0 c ω < 0) := by
    by_cases hp : T.pOnLeft = true
    · simp only [hp, ↓reduceIte] at hord hord0c; left
      exact ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2,
        hord0c.2.2.2.1, hord0c.2.2.2.2.1, hord0c.2.2.2.2.2⟩
    · simp only [hp] at hord hord0c; right
      exact ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2,
        hord0c.1, hord0c.2.1, hord0c.2.2.1⟩
  let I_Q : Finset ℤ := Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0)
  let I_oa : Finset ℤ := Finset.Icc (min (min oQ oQ') (min aQ aQ')) (max (max oQ oQ') (max aQ aQ'))
  have hI_mem : tQ ∈ I_Q ∧ aQ ∈ I_Q ∧ aQ' ∈ I_Q ∧ oQ ∈ I_Q ∧ oQ' ∈ I_Q ∧ (0 : ℤ) ∈ I_Q ∧
      oQ ∈ I_oa ∧ oQ' ∈ I_oa ∧ aQ ∈ I_oa ∧ aQ' ∈ I_oa := by
    simp only [I_Q, I_oa, Finset.mem_Icc]
    rcases hord_cases with h1 | h2 <;> omega
  have hstep_all : ∀ t : ℤ, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
      (2 * C_B) * (2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ)) ^ (2 * C_B) := fun t => by
    have h1 := eucOpNorm_returnDeriv_le_stepBound hcons t
    have h2 := (hsb_all t).1
    have hsb_nn : 0 ≤ (F.sec k).stepBound (orb t) := by
      have hge := (hcons.2 t).2.2.2.2.2.2.1; linarith only [hge]
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have hbase : 1 ≤ 2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ) := by
      have hnn : (0 : ℝ) ≤ (min (t - oP').natAbs (t - oQ').natAbs : ℝ) := by positivity
      linarith only [hnn]
    have hpow : (2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ)) ^ C_B ≤
        (2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ)) ^ (2 * C_B) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith only [hCB1])
    calc eucOpNorm ((F.sec k).returnDeriv (orb t))
        ≤ 2 * (C_B * (2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ)) ^ C_B) :=
          h1.trans (mul_le_mul hsq2 h2 hsb_nn (by norm_num))
      _ ≤ (2 * C_B) * (2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ)) ^ (2 * C_B) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by linarith only [hCB1])
  have hstep_near_oQ : ∀ t : ℤ, (t - oQ').natAbs ≤ K_sh → eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ M_sh := fun t ht => by
    have h1 := eucOpNorm_returnDeriv_le_stepBound hcons t
    have h2 := (hsb_all t).1
    have hsb_nn : 0 ≤ (F.sec k).stepBound (orb t) := by
      have hge := (hcons.2 t).2.2.2.2.2.2.1; linarith only [hge]
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have hmin_le : (min (t - oP').natAbs (t - oQ').natAbs : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (min_le_right _ _).trans ht
    have hpow : (2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ)) ^ C_B ≤ (2 + (K_sh : ℝ)) ^ C_B :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hmin_le]) (by linarith only [hCB1])
    calc eucOpNorm ((F.sec k).returnDeriv (orb t))
        ≤ 2 * (C_B * (2 + (min (t - oP').natAbs (t - oQ').natAbs : ℝ)) ^ C_B) :=
          h1.trans (mul_le_mul hsq2 h2 hsb_nn (by norm_num))
      _ ≤ M_sh := by dsimp [M_sh]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by linarith only [hCB1])
  have hstep_near_aQ : ∀ t : ℤ, (t - aQ').natAbs ≤ K_sh → eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ M_sh := fun t ht => by
    have h1 := eucOpNorm_returnDeriv_le_stepBound hcons t
    have h2 := (hsb_all t).2
    have hsb_nn : 0 ≤ (F.sec k).stepBound (orb t) := by
      have hge := (hcons.2 t).2.2.2.2.2.2.1; linarith only [hge]
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have hmin_le : (min (t - aP').natAbs (t - aQ').natAbs : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (min_le_right _ _).trans ht
    have hpow : (2 + (min (t - aP').natAbs (t - aQ').natAbs : ℝ)) ^ C_B ≤ (2 + (K_sh : ℝ)) ^ C_B :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hmin_le]) (by linarith only [hCB1])
    calc eucOpNorm ((F.sec k).returnDeriv (orb t))
        ≤ 2 * (C_B * (2 + (min (t - aP').natAbs (t - aQ').natAbs : ℝ)) ^ C_B) :=
          h1.trans (mul_le_mul hsq2 h2 hsb_nn (by norm_num))
      _ ≤ M_sh := by dsimp [M_sh]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by linarith only [hCB1])
  have hH_ge_negCB : ∀ t : ℤ, min oQ' 0 ≤ t → t ≤ max oQ' 0 → -C_B ≤ h t + x := fun t ht1 ht2 => by
    by_cases hside : min tQ oQ' ≤ t ∧ t ≤ max tQ oQ'
    · have h1 := hmin_oQ t hside.1 hside.2; linarith only [h1, (abs_le.mp hhoQ).1]
    · have h1 := (hinnerQ t (by rcases hord_cases with h1 | h2 <;> omega) (by rcases hord_cases with h1 | h2 <;> omega)).1
      linarith only [h1, hx_b.2.1, hCB1]
  have hcons_H : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
      matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp ((h (t + 1) + x) - (h t + x)) • e (t + 1) := fun t => by
    refine ⟨hdet_all t, (hcons.2 t).2.2.2.2.1, ?_⟩
    rw [show (h (t + 1) + x) - (h t + x) = h (t + 1) - h t by ring]; exact (hcons.2 t).2.2.2.2.2.1
  -- 1. Whole `Q`-side distance bound & transfer bound `≤ exp (8 * D)`
  have hCB0 : 0 ≤ C_B := by linarith only [hCB1]
  have hD0 : 0 ≤ D := by linarith only [hD_b.2.1]
  have hQ_dist : ∀ t ∈ I_Q, ((t - oQ').natAbs : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) * (5 * D) ^ (4 / 3 : ℝ) := fun t ht => by
    simp only [I_Q, Finset.mem_Icc] at ht
    by_cases hbase : min oQ' 0 ≤ t ∧ t ≤ max oQ' 0
    · let K_D : ℕ := Nat.ceil ((C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ)) + 1
      have hmin_K : ∀ s : ℤ, min oQ' 0 ≤ s → s ≤ max oQ' 0 → min (s - oP').natAbs (s - oQ').natAbs ≤ K_D := fun s hs1 hs2 => by
        have hhs : h s ≤ h tQ + C_B :=
          (hshQ_x s (by rcases hord_cases with h1 | h2 <;> omega) (by rcases hord_cases with h1 | h2 <;> omega)).1
        have hxs : x + h s ≤ 4 * D + C_B := by
          have hDinv : D⁻¹ ≤ D / 32 := by
            have hD6 : 6 ≤ D := hD_b.2.1
            have hinv_eq : D * D⁻¹ = 1 := mul_inv_cancel₀ (by linarith only [hD6])
            nlinarith only [hD6, hinv_eq]
          have hx_le : x ≤ T.b_edge n ω - (1 / 32 : ℝ) * D := by linarith only [min_le_right x (T.b_edge n ω - x), hmin_x]
          linarith only [hhs, (abs_le.mp hhtQ).2, hb_lt_2D, hDinv, hx_le]
        have hend := hend_x_raw s (by rcases hord_cases with h1 | h2 <;> omega) (by rcases hord_cases with h1 | h2 <;> omega)
        set dm : ℕ := min (s - oP').natAbs (s - oQ').natAbs
        have hcast : (dm : ℝ) = min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ) := by exact_mod_cast (Nat.cast_min _ _)
        have hrp : (dm : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (4 * D + 2 * C_B) := by
          rw [hcast]
          have h1 : min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 4 * D + 2 * C_B := by
            linarith only [hend, hxs]
          exact ((div_le_iff₀ (by linarith only [hCB1])).mp h1).trans_eq (by ring)
        have hle : (dm : ℝ) ≤ (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg dm) _) hrp (by norm_num : (0 : ℝ) ≤ 5 / 4)
          rwa [← Real.rpow_mul (Nat.cast_nonneg dm), show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h1
        exact ((Nat.cast_le (α := ℝ)).mp (hle.trans (Nat.le_ceil _))).trans (Nat.le_succ _)
      have hd_le := qSide_connected_dist_le
        (by rcases hord_cases with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega)) hmin_K t hbase.1 hbase.2
      have hK_le : (K_D : ℝ) ≤ (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 2 := by
        dsimp [K_D]; push_cast
        linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : 0 ≤ C_B * (4 * D + 2 * C_B)) (5 / 4 : ℝ))]
      have hcast_le : ((t - oQ').natAbs : ℝ) ≤ 2 * (K_D : ℝ) + 1 := by exact_mod_cast hd_le
      linarith only [hcast_le, hK_le, hD_b.2.2.1, Nat.cast_nonneg (α := ℝ) K_sh]
    · have ht_near : (t - oQ').natAbs ≤ K_sh := by
        have h1 : -(K_sh : ℤ) ≤ oQ' - oQ ∧ oQ' - oQ ≤ (K_sh : ℤ) := abs_le.mp hoQ_diff; omega
      have hcast : ((t - oQ').natAbs : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast ht_near
      have hnn : 0 ≤ (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
      linarith only [hcast, hnn, hD_b.2.2.1]
  have hQ_tr : ∀ i ∈ I_Q, ∀ j ∈ I_Q, eucOpNorm (transferMat (F.sec k).returnDeriv orb i j) ≤ Real.exp (8 * D) := by
    have hH_hi : ∀ t : ℤ, min oQ' 0 ≤ t → t ≤ max oQ' 0 → h t + x ≤ 4 * D - (1 / 32 : ℝ) * D + 1 + C_B := fun t ht1 ht2 => by
      have hhs : h t ≤ h tQ + C_B :=
        (hshQ_x t (by rcases hord_cases with h1 | h2 <;> omega) (by rcases hord_cases with h1 | h2 <;> omega)).1
      have hDinv : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hD_b.2.1])
      have hx_le : x ≤ T.b_edge n ω - (1 / 32 : ℝ) * D := by linarith only [min_le_right x (T.b_edge n ω - x), hmin_x]
      linarith only [hhs, (abs_le.mp hhtQ).2, hb_lt_2D, hDinv, hx_le]
    have htr_in := htr_bd (F.sec k).returnDeriv orb (fun t => h t + x) e oP' oQ' (min oQ' 0) (max oQ' 0) (-C_B)
      min_le_max (fun t _ => hcons_H t) (fun t _ => hstep_all t)
      (fun t ⟨ht1, ht2⟩ => by
        have h1 := hend_x_raw t (by rcases hord_cases with h1 | h2 <;> omega) (by rcases hord_cases with h1 | h2 <;> omega)
        simpa [one_mul, add_comm] using h1)
      (fun t ht => hH_ge_negCB t ht.1 ht.2)
    intro i hi j hj
    simp only [I_Q, Finset.mem_Icc] at hi hj
    have hK_le : -(K_sh : ℤ) ≤ oQ' - oQ ∧ oQ' - oQ ≤ (K_sh : ℤ) := abs_le.mp hoQ_diff
    let i' : ℤ := max (min oQ' 0) (min (max oQ' 0) i)
    let j' : ℤ := max (min oQ' 0) (min (max oQ' 0) j)
    have hi'_in : i' ∈ Set.Icc (min oQ' 0) (max oQ' 0) := ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
    have hj'_in : j' ∈ Set.Icc (min oQ' 0) (max oQ' 0) := ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
    have hin_ij := htr_in i' hi'_in j' hj'_in
    have hin_bd : eucOpNorm (transferMat (F.sec k).returnDeriv orb i' j') ≤
        C_tr * (2 + C_B) ^ C_tr * Real.exp (4 * C_B + 2) * Real.exp (8 * D - (1 / 16 : ℝ) * D) := by
      have habs : |-C_B| = C_B := by rw [abs_neg, abs_of_pos (by linarith only [hCB1])]
      rw [habs] at hin_ij
      have hexp : (h i' + x) + (h j' + x) - 2 * (-C_B) ≤ (4 * C_B + 2) + (8 * D - (1 / 16 : ℝ) * D) := by
        linarith only [hH_hi i' hi'_in.1 hi'_in.2, hH_hi j' hj'_in.1 hj'_in.2]
      calc eucOpNorm (transferMat (F.sec k).returnDeriv orb i' j')
          ≤ C_tr * (2 + C_B) ^ C_tr * Real.exp ((h i' + x) + (h j' + x) - 2 * (-C_B)) := hin_ij
        _ ≤ C_tr * (2 + C_B) ^ C_tr * Real.exp ((4 * C_B + 2) + (8 * D - (1 / 16 : ℝ) * D)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
        _ = C_tr * (2 + C_B) ^ C_tr * Real.exp (4 * C_B + 2) * Real.exp (8 * D - (1 / 16 : ℝ) * D) := by
            rw [Real.exp_add]; ring
    have hext := eucOpNorm_transferMat_extend hdet_all (u₁ := min oQ' 0) (u₂ := max oQ' 0)
      (v₁ := min (min oQ oQ') 0) (v₂ := max (max oQ oQ') 0) (K := K_sh) (M_step := M_sh)
      min_le_max (by omega) (by omega) (by omega) (by omega) hMsh1 (by positivity)
      (fun t ht => hstep_near_oQ t (by omega)) hi hj hin_bd
    calc eucOpNorm (transferMat (F.sec k).returnDeriv orb i j)
        ≤ C_ext_Q * Real.exp (8 * D - (1 / 16 : ℝ) * D) := by
          dsimp [C_ext_Q]; linarith only [hext]
      _ ≤ Real.exp ((1 / 16 : ℝ) * D) * Real.exp (8 * D - (1 / 16 : ℝ) * D) :=
          mul_le_mul_of_nonneg_right hD_b.2.2.2.2.1 (Real.exp_pos _).le
      _ = Real.exp (8 * D) := by rw [← Real.exp_add]; congr 1; ring
  have hQ_disks := qSide_peak_disks_assemble hCB1 (by linarith only [hD_b.2.1]) hD_b.1 hD_b.2.2.2.1
    hD_b.2.2.2.2.2.1 hD_b.2.2.2.2.2.2 (Finset.mem_Icc.mp hI_mem.1)
    (hQ_dist _ (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hI_mem.1).1.trans (Finset.mem_Icc.mp hI_mem.1).2⟩))
    (hQ_dist _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI_mem.1).1.trans (Finset.mem_Icc.mp hI_mem.1).2, le_rfl⟩))
    (fun i hi => hQ_tr tQ hI_mem.1 i hi) hdisk_oQ
  have hord_oa : (oP' < 0 ∧ 0 < tQ ∧ tQ < aQ' ∧ aQ' < oQ') ∨ (oQ' < aQ' ∧ aQ' < tQ ∧ tQ < 0 ∧ 0 < oP') := by
    rcases hord_cases with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨hoa_tr, hoa_disks⟩ := shortOuter_oa_transfer_and_disks hCB1 hCtr1 hMsh1 T.lam_lt_two
    hx_b.2.1 hx_b.1 hx_b.2.2.1 hx_b.2.2.2.1 hx_b.2.2.2.2.1 hx_b.2.2.2.2.2 hord_oa
    (abs_le.mp hoQ_diff) (abs_le.mp haQ_diff) hhoQ hhaQ hdet_all hcons_H hstep_all hstep_near_oQ hstep_near_aQ
    hH_ge_negCB hshQ_x hend_x_raw (fun DR orb H e o₁ o₂ a b m hab => htr_bd DR orb H e o₁ o₂ a b m hab)
    hdisk_oQ hI_mem.2.2.2.2.2.2.1 hI_mem.2.2.2.2.2.2.2.2.1
  exact ⟨hI_mem.1, hI_mem.2.1, hI_mem.2.2.1, hI_mem.2.2.2.1, hI_mem.2.2.2.2.1, hI_mem.2.2.2.2.2.1,
    hI_mem.2.2.2.2.2.2.1, hI_mem.2.2.2.2.2.2.2.1, hI_mem.2.2.2.2.2.2.2.2.1, hI_mem.2.2.2.2.2.2.2.2.2,
    hQ_tr, hQ_disks, hoa_tr, hoa_disks⟩

end

end SmallParameterStandardMap.R22.Step6
