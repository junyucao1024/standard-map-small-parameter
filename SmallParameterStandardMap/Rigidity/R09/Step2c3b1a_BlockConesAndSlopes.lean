module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3a2_PeriodicSaddle
public import SmallParameterStandardMap.Rigidity.R09.Step2c3a3_InitialCones
public import SmallParameterStandardMap.Rigidity.R09.Step2c3b2a_TailGronwall

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3b1a): Block Cones, Expansion & Exponential Slope Convergence

Provides the block-level hyperbolic analysis along the middle segment `[0, M * S.n]` of a
`RepeatedClosingSetup`:
1. Pure algebraic helpers: `cocycleStep_nat_eq_liftDeriv`, `block_matrix_diff_le`,
   `frame_entry_diff_le`, `slope_frac_diff_le`, `exp_contraction_recursion`, `cone_angle_lower_bound`.
2. `block_cones_and_slopes`: uniform block cone trapping (`|sCoord U_k| ≤ (1/2) |uCoord U_k|`,
   `|uCoord S_k| ≤ (1/2) |sCoord S_k|`), `≥ 7` block expansion/contraction, uniform block-endpoint
   angle `(3 * S.C)⁻¹`, and exponential convergence of block unstable/stable slopes `(mu k, ms k)`
   to the periodic saddle's fixed slopes `(m_u_star, m_s_star)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10

/-! ### 1. Pure algebraic helpers -/

lemma cocycleStep_nat_eq_liftDeriv (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (x : ℝ × ℝ) (r : ℕ) :
    cocycleStep A d (i₀, radianLiftProj x) 0 r = scheduleLiftDerivIter A d i₀.val r x := by
  simp only [cocycleStep, Int.natCast_nonneg, ↓reduceIte, sub_zero, Int.toNat_natCast, orbitAt_zero]
  exact (scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ r x).symm

lemma block_matrix_diff_le {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N) :
    let L₁ : ℝ := 4 + |A| * scheduleMaxK d
    let C_B : ℝ := 2 * (S.n : ℝ) * L₁ ^ S.n * (|A| * scheduleMaxK d * S.C_sh) + 1
    0 < C_B ∧
    ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ, k < M → ∀ r : ℕ, r ≤ S.n →
      matNorm2 (cocycleStep A d (S.P.i₀, radianLiftProj (S.w_lift M)) ((k * S.n : ℕ) : ℤ) (((k * S.n + r : ℕ) : ℤ)) -
        cocycleStep A d (S.P.i₀, radianLiftProj S.p_lift) 0 r) ≤
        C_B * Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ)) := by
  set L₁ : ℝ := 4 + |A| * scheduleMaxK d
  have hL1_ge1 : 1 ≤ L₁ := by have := one_le_scheduleMaxK d; dsimp only [L₁]; nlinarith [abs_nonneg A]
  set C_step : ℝ := |A| * scheduleMaxK d * S.C_sh
  have hCstep_nn : 0 ≤ C_step := by have := one_le_scheduleMaxK d; have := S.hC_sh; positivity
  set C_B : ℝ := 2 * (S.n : ℝ) * L₁ ^ S.n * C_step + 1
  refine ⟨by positivity, fun M hM k hk r hr => ?_⟩
  set w := (S.P.i₀, radianLiftProj (S.w_lift M))
  set p := (S.P.i₀, radianLiftProj S.p_lift)
  set d_blk : ℕ := min (k * S.n) ((M - 1 - k) * S.n)
  have hmat_bd : ∀ (z : Fin d.period × RadianTorus) (s : ℤ) (m : ℕ),
      matNorm2 (cocycleStep A d z s (s + m)) ≤ 2 * L₁ ^ m := fun z s m => by
    induction m with
    | zero => simp [cocycleStep_self, matNorm2_one]
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, cocycleStep_add_one_right]
      calc matNorm2 _ ≤ matNorm2 (scheduleDerivMat A d _) * matNorm2 _ := matNorm2_mul_le _ _
        _ ≤ L₁ * (2 * L₁ ^ m) := mul_le_mul (matNorm2_scheduleDerivMat_le A d _) ih (matNorm2_nonneg _) (by positivity)
        _ = 2 * L₁ ^ (m + 1) := by ring
  have hstep_diff : ∀ t : ℕ, t < S.n →
      matNorm2 (scheduleDerivMat A d (orbitAt A d w ((k * S.n + t : ℕ) : ℤ)) -
        scheduleDerivMat A d (orbitAt A d p t)) ≤
        C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := fun t ht => by
    have hper_p : orbitAt A d p ((k * S.n + t : ℕ) : ℤ) = orbitAt A d p t := by
      have hp_per : (scheduleMap A d)^[S.n] p = p := (periodic_saddle_regular S).1
      have hkn : ∀ m : ℕ, (scheduleMap A d)^[m * S.n] p = p := fun m => by
        induction m with
        | zero => simp
        | succ m' ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hp_per]
      rw [orbitAt_nat, orbitAt_nat, add_comm (k * S.n), Function.iterate_add_apply, hkn k]
    rw [← hper_p]
    have hks : (k + 1) * S.n = k * S.n + S.n := by ring
    have hj_le : k * S.n + t ≤ M * S.n := by
      have : (k + 1) * S.n ≤ M * S.n := Nat.mul_le_mul_right S.n hk
      omega
    have hsh : (orbitAt A d w ((k * S.n + t : ℕ) : ℤ)).1 = (orbitAt A d p ((k * S.n + t : ℕ) : ℤ)).1 :=
      orbitAt_nat_fst_eq A d (show w.1 = p.1 from rfl) (k * S.n + t)
    have h1 := matNorm2_scheduleDerivMat_sub_le A d hsh
    rw [orbitAt_nat, orbitAt_nat] at h1
    have h2 : dist ((scheduleMap A d)^[k * S.n + t] w).2 ((scheduleMap A d)^[k * S.n + t] p).2 ≤
        S.C_sh * Real.exp (-S.β_sh * min ((k * S.n + t : ℕ) : ℝ) ((M * S.n - (k * S.n + t) : ℕ) : ℝ)) := by
      have h := S.hshad_mid M hM (k * S.n + t) hj_le
      rwa [Nat.cast_sub hj_le, Nat.cast_mul]
    have hmin_ge : (d_blk : ℝ) ≤ min ((k * S.n + t : ℕ) : ℝ) ((M * S.n - (k * S.n + t) : ℕ) : ℝ) := by
      refine le_min ?_ ?_
      · exact_mod_cast (min_le_left (k * S.n) ((M - 1 - k) * S.n)).trans (Nat.le_add_right _ _)
      · have hsub : (M - 1 - k) * S.n ≤ M * S.n - (k * S.n + t) := by
          have hmul : (M - 1 - k) * S.n + (k + 1) * S.n = M * S.n := by
            rw [← add_mul, show M - 1 - k + (k + 1) = M by omega]
          omega
        exact_mod_cast (min_le_right (k * S.n) ((M - 1 - k) * S.n)).trans hsub
    have hexp : Real.exp (-S.β_sh * min ((k * S.n + t : ℕ) : ℝ) ((M * S.n - (k * S.n + t) : ℕ) : ℝ)) ≤
        Real.exp (-S.β_sh * (d_blk : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [S.hβ_sh, hmin_ge])
    calc _ ≤ |A| * scheduleMaxK d * (S.C_sh * Real.exp (-S.β_sh * min ((k * S.n + t : ℕ) : ℝ) ((M * S.n - (k * S.n + t) : ℕ) : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by have := one_le_scheduleMaxK d; positivity))
      _ = C_step * Real.exp (-S.β_sh * min ((k * S.n + t : ℕ) : ℝ) ((M * S.n - (k * S.n + t) : ℕ) : ℝ)) := by
          dsimp only [C_step]; ring
      _ ≤ C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := mul_le_mul_of_nonneg_left hexp hCstep_nn
  have hind : ∀ t : ℕ, t ≤ S.n →
      matNorm2 (cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + t : ℕ) : ℤ) - cocycleStep A d p 0 t) ≤
        2 * (t : ℝ) * L₁ ^ t * C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := fun t => by
    induction t with
    | zero => intro _; simp [cocycleStep_self, matNorm2]
    | succ t ih =>
      intro ht
      rw [show ((k * S.n + (t + 1) : ℕ) : ℤ) = ((k * S.n + t : ℕ) : ℤ) + 1 by push_cast; ring,
        show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by push_cast; ring,
        cocycleStep_add_one_right, cocycleStep_add_one_right]
      set Mw := scheduleDerivMat A d (orbitAt A d w ((k * S.n + t : ℕ) : ℤ))
      set Mp := scheduleDerivMat A d (orbitAt A d p t)
      set Cw := cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + t : ℕ) : ℤ)
      set Cp := cocycleStep A d p 0 t
      have hsp : Mw * Cw - Mp * Cp = (Mw - Mp) * Cw + Mp * (Cw - Cp) := by noncomm_ring
      rw [hsp]
      have h1 : matNorm2 ((Mw - Mp) * Cw) ≤ 2 * L₁ ^ t * C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := by
        have hCw : matNorm2 Cw ≤ 2 * L₁ ^ t := by
          dsimp only [Cw]; rw [Nat.cast_add]; exact hmat_bd w ((k * S.n : ℕ) : ℤ) t
        calc matNorm2 ((Mw - Mp) * Cw) ≤ matNorm2 (Mw - Mp) * matNorm2 Cw := matNorm2_mul_le _ _
          _ ≤ (C_step * Real.exp (-S.β_sh * (d_blk : ℝ))) * (2 * L₁ ^ t) :=
              mul_le_mul (hstep_diff t (by omega)) hCw (matNorm2_nonneg _) (by positivity)
          _ = 2 * L₁ ^ t * C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := by ring
      have h2 : matNorm2 (Mp * (Cw - Cp)) ≤ 2 * (t : ℝ) * L₁ ^ (t + 1) * C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := by
        calc matNorm2 (Mp * (Cw - Cp)) ≤ matNorm2 Mp * matNorm2 (Cw - Cp) := matNorm2_mul_le _ _
          _ ≤ L₁ * (2 * (t : ℝ) * L₁ ^ t * C_step * Real.exp (-S.β_sh * (d_blk : ℝ))) :=
              mul_le_mul (matNorm2_scheduleDerivMat_le A d _) (ih (by omega)) (matNorm2_nonneg _) (by positivity)
          _ = 2 * (t : ℝ) * L₁ ^ (t + 1) * C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := by ring
      have hpow : L₁ ^ t ≤ L₁ ^ (t + 1) := pow_le_pow_right₀ hL1_ge1 (Nat.le_succ t)
      have h1' : 2 * L₁ ^ t * C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) ≤
          2 * L₁ ^ (t + 1) * C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := by
        have hnn : 0 ≤ C_step * Real.exp (-S.β_sh * (d_blk : ℝ)) := by positivity
        calc _ = (2 * L₁ ^ t) * (C_step * Real.exp (-S.β_sh * (d_blk : ℝ))) := by ring
          _ ≤ (2 * L₁ ^ (t + 1)) * (C_step * Real.exp (-S.β_sh * (d_blk : ℝ))) :=
              mul_le_mul_of_nonneg_right (by linarith only [hpow]) hnn
          _ = _ := by ring
      refine (matNorm2_add_le _ _).trans ((add_le_add (h1.trans h1') h2).trans_eq ?_)
      push_cast; ring
  have h1 := hind r hr
  have hfac : 2 * (r : ℝ) * L₁ ^ r * C_step ≤ C_B := by
    have hr_le : (r : ℝ) ≤ (S.n : ℝ) := by exact_mod_cast hr
    have hpow : L₁ ^ r ≤ L₁ ^ S.n := pow_le_pow_right₀ hL1_ge1 hr
    have hprod : 2 * (r : ℝ) * L₁ ^ r ≤ 2 * (S.n : ℝ) * L₁ ^ S.n :=
      mul_le_mul (by linarith only [hr_le]) hpow (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hprod hCstep_nn
    dsimp only [C_B]; linarith only [hmul]
  exact h1.trans (mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _))

lemma frame_entry_diff_le {E₀ Y₀ : ℝ × ℝ} {C : ℝ} (hC : 0 < C)
    (hE1 : norm2 E₀ = 1) (hY1 : norm2 Y₀ = 1) (hdet : C⁻¹ ≤ |det2 E₀ Y₀|)
    (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    |uCoord E₀ Y₀ (matApp M E₀) - uCoord E₀ Y₀ (matApp N E₀)| ≤ C * matNorm2 (M - N) ∧
    |uCoord E₀ Y₀ (matApp M Y₀) - uCoord E₀ Y₀ (matApp N Y₀)| ≤ C * matNorm2 (M - N) ∧
    |sCoord E₀ Y₀ (matApp M E₀) - sCoord E₀ Y₀ (matApp N E₀)| ≤ C * matNorm2 (M - N) ∧
    |sCoord E₀ Y₀ (matApp M Y₀) - sCoord E₀ Y₀ (matApp N Y₀)| ≤ C * matNorm2 (M - N) := by
  have hinv : |det2 E₀ Y₀|⁻¹ ≤ C := by
    have := inv_anti₀ (inv_pos.mpr hC) hdet; rwa [inv_inv] at this
  have hsub : ∀ v : ℝ × ℝ, matApp M v - matApp N v = matApp (M - N) v := fun v => by
    ext <;> simp [matApp, Matrix.sub_apply] <;> ring
  have hu : ∀ v : ℝ × ℝ, norm2 v = 1 → |uCoord E₀ Y₀ (matApp M v) - uCoord E₀ Y₀ (matApp N v)| ≤
      C * matNorm2 (M - N) := fun v hv => by
    rw [← uCoord_sub, hsub]; unfold uCoord; rw [abs_div, div_eq_inv_mul]
    calc |det2 E₀ Y₀|⁻¹ * |det2 (matApp (M - N) v) Y₀|
        ≤ C * (norm2 (matApp (M - N) v) * norm2 Y₀) :=
          mul_le_mul hinv (det2_le_norm2_mul _ _) (abs_nonneg _) hC.le
      _ ≤ C * (matNorm2 (M - N) * 1 * 1) := by
          rw [hY1]; refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ zero_le_one) hC.le
          exact (norm2_matApp_le _ _).trans_eq (by rw [hv])
      _ = C * matNorm2 (M - N) := by ring
  have hs : ∀ v : ℝ × ℝ, norm2 v = 1 → |sCoord E₀ Y₀ (matApp M v) - sCoord E₀ Y₀ (matApp N v)| ≤
      C * matNorm2 (M - N) := fun v hv => by
    rw [← sCoord_sub, hsub]; unfold sCoord; rw [abs_div, div_eq_inv_mul]
    calc |det2 E₀ Y₀|⁻¹ * |det2 E₀ (matApp (M - N) v)|
        ≤ C * (norm2 E₀ * norm2 (matApp (M - N) v)) :=
          mul_le_mul hinv (det2_le_norm2_mul _ _) (abs_nonneg _) hC.le
      _ ≤ C * (1 * (matNorm2 (M - N) * 1)) := by
          rw [hE1]; refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_one) hC.le
          exact (norm2_matApp_le _ _).trans_eq (by rw [hv])
      _ = C * matNorm2 (M - N) := by ring
  exact ⟨hu E₀ hE1, hu Y₀ hY1, hs E₀ hE1, hs Y₀ hY1⟩

lemma slope_frac_diff_le {n₁ d₁ n₂ d₂ B δ : ℝ}
    (hd₁ : 7 ≤ |d₁|) (hd₂ : 7 ≤ |d₂|) (hn₂ : |n₂| ≤ B) (hd₂_ub : |d₂| ≤ B)
    (hnd : |n₁ - n₂| ≤ δ) (hdd : |d₁ - d₂| ≤ δ) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    |n₁ / d₁ - n₂ / d₂| ≤ (2 * B / 49) * δ := by
  have hd1_ne : d₁ ≠ 0 := abs_pos.mp (by linarith only [hd₁])
  have hd2_ne : d₂ ≠ 0 := abs_pos.mp (by linarith only [hd₂])
  have hrew : n₁ / d₁ - n₂ / d₂ = ((n₁ - n₂) * d₂ - n₂ * (d₁ - d₂)) / (d₁ * d₂) := by
    field_simp [hd1_ne, hd2_ne]; ring
  rw [hrew, abs_div, abs_mul]
  have hnum : |(n₁ - n₂) * d₂ - n₂ * (d₁ - d₂)| ≤ 2 * B * δ := by
    calc _ ≤ |(n₁ - n₂) * d₂| + |n₂ * (d₁ - d₂)| := abs_sub _ _
      _ = |n₁ - n₂| * |d₂| + |n₂| * |d₁ - d₂| := by rw [abs_mul, abs_mul]
      _ ≤ δ * B + B * δ := add_le_add (mul_le_mul hnd hd₂_ub (abs_nonneg _) hδ)
            (mul_le_mul hn₂ hdd (abs_nonneg _) hB)
      _ = 2 * B * δ := by ring
  have hden : (49 : ℝ) ≤ |d₁| * |d₂| := by nlinarith only [hd₁, hd₂]
  calc _ ≤ (2 * B * δ) / 49 := div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = (2 * B / 49) * δ := by ring

lemma exp_contraction_recursion {β A : ℝ} (hβ : 0 < β) (hA : 0 ≤ A)
    {M : ℕ} {d : ℕ → ℝ} (hd0 : d 0 ≤ 1)
    (hstep : ∀ k : ℕ, k < M →
      d (k + 1) ≤ A * Real.exp (-2 * β * ((min k (M - 1 - k) : ℕ) : ℝ)) + Real.exp (-2 * β) * d k) :
    let C := max 1 (A * Real.exp β / (1 - Real.exp (-β)))
    ∀ k : ℕ, k ≤ M → d k ≤ C * Real.exp (-β * ((min k (M - k) : ℕ) : ℝ)) := by
  intro C
  have hden_pos : 0 < 1 - Real.exp (-β) := by
    have : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ); linarith
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_A : A * Real.exp β ≤ (1 - Real.exp (-β)) * C := by
    have h1 : A * Real.exp β / (1 - Real.exp (-β)) ≤ C := le_max_right _ _
    have h2 := (div_le_iff₀ hden_pos).mp h1; linarith only [h2]
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.zero_min, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact hd0.trans hC_ge1
  | succ k ih =>
    have hk_lt : k < M := by omega
    have hih := ih hk_lt.le
    set m1 : ℕ := min (k + 1) (M - (k + 1))
    set m0 : ℕ := min k (M - k)
    set mb : ℕ := min k (M - 1 - k)
    have h1_le : m1 ≤ m0 + 1 := by dsimp only [m1, m0]; omega
    have h2_le : m1 ≤ mb + 1 := by dsimp only [m1, mb]; omega
    have hterm1 : A * Real.exp (-2 * β * (mb : ℝ)) ≤ (A * Real.exp β) * Real.exp (-β * (m1 : ℝ)) := by
      rw [mul_assoc A, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
      have hm : (m1 : ℝ) ≤ (mb : ℝ) + 1 := by exact_mod_cast h2_le
      nlinarith only [hβ, hm, Nat.cast_nonneg (α := ℝ) mb]
    have hterm2 : Real.exp (-2 * β) * (C * Real.exp (-β * (m0 : ℝ))) ≤
        (Real.exp (-β) * C) * Real.exp (-β * (m1 : ℝ)) := by
      calc Real.exp (-2 * β) * (C * Real.exp (-β * (m0 : ℝ)))
          = C * Real.exp (-2 * β + -β * (m0 : ℝ)) := by rw [mul_left_comm, ← Real.exp_add]
        _ ≤ C * Real.exp (-β + -β * (m1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have hm : (m1 : ℝ) ≤ (m0 : ℝ) + 1 := by exact_mod_cast h1_le
              nlinarith only [hβ, hm])) (by linarith only [hC_ge1])
        _ = (Real.exp (-β) * C) * Real.exp (-β * (m1 : ℝ)) := by rw [Real.exp_add]; ring
    calc d (k + 1)
        ≤ A * Real.exp (-2 * β * (mb : ℝ)) + Real.exp (-2 * β) * d k := hstep k hk_lt
      _ ≤ A * Real.exp (-2 * β * (mb : ℝ)) + Real.exp (-2 * β) * (C * Real.exp (-β * (m0 : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hih (Real.exp_nonneg _))
      _ ≤ (A * Real.exp β) * Real.exp (-β * (m1 : ℝ)) + (Real.exp (-β) * C) * Real.exp (-β * (m1 : ℝ)) :=
          add_le_add hterm1 hterm2
      _ = (A * Real.exp β + Real.exp (-β) * C) * Real.exp (-β * (m1 : ℝ)) := by ring
      _ ≤ C * Real.exp (-β * (m1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hC_A]) (Real.exp_nonneg _)

lemma cone_angle_lower_bound {E₀ Y₀ u s : ℝ × ℝ} {C : ℝ} (hC : 0 < C)
    (hE1 : norm2 E₀ = 1) (hY1 : norm2 Y₀ = 1) (hdet : C⁻¹ ≤ |det2 E₀ Y₀|)
    (hu1 : norm2 u = 1) (hs1 : norm2 s = 1)
    (hu_c : |sCoord E₀ Y₀ u| ≤ (1 / 2 : ℝ) * |uCoord E₀ Y₀ u|)
    (hs_c : |uCoord E₀ Y₀ s| ≤ (1 / 2 : ℝ) * |sCoord E₀ Y₀ s|) :
    (3 * C)⁻¹ ≤ |det2 u s| := by
  have hdet_ne : det2 E₀ Y₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hC) hdet)
  have hu_ge : 2 / 3 ≤ |uCoord E₀ Y₀ u| := by
    have h1 : 1 ≤ |uCoord E₀ Y₀ u| + |sCoord E₀ Y₀ u| := by
      calc (1 : ℝ) = norm2 u := hu1.symm
        _ = norm2 (uCoord E₀ Y₀ u • E₀ + sCoord E₀ Y₀ u • Y₀) := by rw [← frame_decomp hdet_ne u]
        _ ≤ norm2 (uCoord E₀ Y₀ u • E₀) + norm2 (sCoord E₀ Y₀ u • Y₀) := norm2_add_le' _ _
        _ = |uCoord E₀ Y₀ u| + |sCoord E₀ Y₀ u| := by rw [norm2_smul', norm2_smul', hE1, hY1, mul_one, mul_one]
    linarith only [h1, hu_c]
  have hs_ge : 2 / 3 ≤ |sCoord E₀ Y₀ s| := by
    have h1 : 1 ≤ |uCoord E₀ Y₀ s| + |sCoord E₀ Y₀ s| := by
      calc (1 : ℝ) = norm2 s := hs1.symm
        _ = norm2 (uCoord E₀ Y₀ s • E₀ + sCoord E₀ Y₀ s • Y₀) := by rw [← frame_decomp hdet_ne s]
        _ ≤ norm2 (uCoord E₀ Y₀ s • E₀) + norm2 (sCoord E₀ Y₀ s • Y₀) := norm2_add_le' _ _
        _ = |uCoord E₀ Y₀ s| + |sCoord E₀ Y₀ s| := by rw [norm2_smul', norm2_smul', hE1, hY1, mul_one, mul_one]
    linarith only [h1, hs_c]
  have hdet_us : det2 u s = (uCoord E₀ Y₀ u * sCoord E₀ Y₀ s - sCoord E₀ Y₀ u * uCoord E₀ Y₀ s) * det2 E₀ Y₀ := by
    conv_lhs => rw [frame_decomp hdet_ne u, frame_decomp hdet_ne s]
    unfold det2; simp; ring
  have hprod : (3 / 4 : ℝ) * (|uCoord E₀ Y₀ u| * |sCoord E₀ Y₀ s|) ≤
      |uCoord E₀ Y₀ u * sCoord E₀ Y₀ s - sCoord E₀ Y₀ u * uCoord E₀ Y₀ s| := by
    have h1 : |sCoord E₀ Y₀ u * uCoord E₀ Y₀ s| ≤ (1 / 4 : ℝ) * (|uCoord E₀ Y₀ u| * |sCoord E₀ Y₀ s|) := by
      rw [abs_mul]
      calc |sCoord E₀ Y₀ u| * |uCoord E₀ Y₀ s|
          ≤ ((1 / 2 : ℝ) * |uCoord E₀ Y₀ u|) * ((1 / 2 : ℝ) * |sCoord E₀ Y₀ s|) :=
            mul_le_mul hu_c hs_c (abs_nonneg _) (by positivity)
        _ = (1 / 4 : ℝ) * (|uCoord E₀ Y₀ u| * |sCoord E₀ Y₀ s|) := by ring
    have htri := abs_sub_abs_le_abs_sub (uCoord E₀ Y₀ u * sCoord E₀ Y₀ s) (sCoord E₀ Y₀ u * uCoord E₀ Y₀ s)
    rw [abs_mul] at htri; linarith only [htri, h1]
  rw [hdet_us, abs_mul]
  have hnum : (1 / 3 : ℝ) ≤ |uCoord E₀ Y₀ u * sCoord E₀ Y₀ s - sCoord E₀ Y₀ u * uCoord E₀ Y₀ s| := by
    nlinarith only [hprod, hu_ge, hs_ge]
  calc (3 * C)⁻¹ = (1 / 3 : ℝ) * C⁻¹ := by field_simp [hC.ne']
    _ ≤ |uCoord E₀ Y₀ u * sCoord E₀ Y₀ s - sCoord E₀ Y₀ u * uCoord E₀ Y₀ s| * |det2 E₀ Y₀| :=
        mul_le_mul hnum hdet (inv_nonneg.mpr hC.le) (by linarith only [hnum])

/-! ### 2. Block-level cone trapping, expansion, angle, and slope convergence -/

theorem block_cones_and_slopes {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N)
    (hsm : HasSmallArcEndpoints S)
    (hw_reg : ∀ M : ℕ, 1 ≤ M → (S.P.i₀, radianLiftProj (S.w_lift M)) ∈ scheduleRegSet A d) :
    let p_tor : Fin d.period × RadianTorus := (S.P.i₀, radianLiftProj S.p_lift)
    ∃ (m_u_star m_s_star C_slope β_blk : ℝ),
      |m_u_star| ≤ 1 / 2 ∧ |m_s_star| ≤ 1 / 2 ∧ 0 < C_slope ∧ 0 < β_blk ∧
      det2 (unitU A d p_tor) (S.E₀ + m_u_star • S.Y₀) = 0 ∧
      det2 (unitS A d p_tor) (m_s_star • S.E₀ + S.Y₀) = 0 ∧
      ∀ M : ℕ, 1 ≤ M →
        let w : Fin d.period × RadianTorus := (S.P.i₀, radianLiftProj (S.w_lift M))
        let U_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d w 0 ((k * S.n : ℕ) : ℤ)) (unitU A d w)
        let S_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d w ((M * S.n : ℕ) : ℤ) ((k * S.n : ℕ) : ℤ))
          (unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ)))
        (∀ k : ℕ, k ≤ M →
          |sCoord S.E₀ S.Y₀ (U_k k)| ≤ (1 / 2 : ℝ) * |uCoord S.E₀ S.Y₀ (U_k k)| ∧
          0 < |uCoord S.E₀ S.Y₀ (U_k k)| ∧
          |uCoord S.E₀ S.Y₀ (S_k k)| ≤ (1 / 2 : ℝ) * |sCoord S.E₀ S.Y₀ (S_k k)| ∧
          0 < |sCoord S.E₀ S.Y₀ (S_k k)| ∧
          (3 * S.C)⁻¹ ≤ |det2 (unitU A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)))
            (unitS A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)))| ∧
          |sCoord S.E₀ S.Y₀ (U_k k) / uCoord S.E₀ S.Y₀ (U_k k) - m_u_star| ≤
            C_slope * Real.exp (-β_blk * ((min k (M - k) : ℕ) : ℝ)) ∧
          |uCoord S.E₀ S.Y₀ (S_k k) / sCoord S.E₀ S.Y₀ (S_k k) - m_s_star| ≤
            C_slope * Real.exp (-β_blk * ((min k (M - k) : ℕ) : ℝ))) ∧
        (∀ k : ℕ, k < M →
          7 * |uCoord S.E₀ S.Y₀ (U_k k)| ≤ |uCoord S.E₀ S.Y₀ (U_k (k + 1))| ∧
          7 * |sCoord S.E₀ S.Y₀ (S_k (k + 1))| ≤ |sCoord S.E₀ S.Y₀ (S_k k)|) := by
  intro p_tor
  have hC_pos : 0 < S.C := lt_of_lt_of_le zero_lt_one S.hC
  have hE1 : norm2 S.E₀ = 1 := S.hTup0.1
  have hY1 : norm2 S.Y₀ = 1 := S.hTup0.2.1
  have hdet0_lo : S.C⁻¹ ≤ |det2 S.E₀ S.Y₀| := S.hTup0.2.2.1
  have hdet0_ne : det2 S.E₀ S.Y₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hC_pos) hdet0_lo)
  obtain ⟨hp_per, hp_reg, m_u_star, m_s_star, hmu_st_bd, hms_st_bd, hcol_u_st, hcol_s_st⟩ :=
    periodic_saddle_regular S
  have hinit_cones := initial_cones_of_small_arcs hA S hsm hw_reg
  obtain ⟨hCB_pos, hblk_diff⟩ := block_matrix_diff_le S
  set L₁ : ℝ := 4 + |A| * scheduleMaxK d
  have hL1_ge1 : 1 ≤ L₁ := by have := one_le_scheduleMaxK d; dsimp only [L₁]; nlinarith [abs_nonneg A]
  set K_n : ℝ := 2 * (4 * L₁) ^ S.n
  have hKn_pos : 0 < K_n := by positivity
  set B_st := cocycleStep A d p_tor 0 S.n
  have hBst_eq : B_st = scheduleLiftDerivIter A d S.P.i₀.val S.n S.p_lift :=
    cocycleStep_nat_eq_liftDeriv A d S.P.i₀ S.p_lift S.n
  have hBst_bounds := block_cone_matrix_bounds S S.hp_star_box.1 S.hp_star_box.2
  dsimp only at hBst_bounds
  rw [← S.hp_lift_def, ← hBst_eq] at hBst_bounds
  set a11s := uCoord S.E₀ S.Y₀ (matApp B_st S.E₀)
  set a12s := uCoord S.E₀ S.Y₀ (matApp B_st S.Y₀)
  set a21s := sCoord S.E₀ S.Y₀ (matApp B_st S.E₀)
  set a22s := sCoord S.E₀ S.Y₀ (matApp B_st S.Y₀)
  have hcone_st := cone_step_expansion_and_slope hBst_bounds.2.1 hBst_bounds.2.2.1
    hBst_bounds.2.2.2.1 hBst_bounds.2.2.2.2.1
  have hmu_fix : (a21s + a22s * m_u_star) / (a11s + a12s * m_u_star) = m_u_star := by
    have hup_ne : unitU A d p_tor ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hp_reg).1; rw [h0] at this; simp [norm2, normSq2] at this
    have h1 : det2 (matApp B_st (unitU A d p_tor)) (unitU A d p_tor) = 0 := by
      have hc := cocycleStep_unitU_collinear hp_reg 0 S.n; rw [orbitAt_nat, hp_per] at hc; exact hc
    obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hup_ne (by
      rw [show det2 (S.E₀ + m_u_star • S.Y₀) (unitU A d p_tor) = -det2 (unitU A d p_tor) (S.E₀ + m_u_star • S.Y₀) by unfold det2; ring,
        hcol_u_st, neg_zero])
    have hcol_img : det2 (matApp B_st (S.E₀ + m_u_star • S.Y₀)) (S.E₀ + m_u_star • S.Y₀) = 0 := by
      rw [hc, matApp_smul, show det2 (c • matApp B_st (unitU A d p_tor)) (c • unitU A d p_tor) =
        (c * c) * det2 (matApp B_st (unitU A d p_tor)) (unitU A d p_tor) by unfold det2; simp; ring, h1, mul_zero]
    have hu_img : uCoord S.E₀ S.Y₀ (matApp B_st (S.E₀ + m_u_star • S.Y₀)) = a11s + a12s * m_u_star := by
      rw [matApp_add, matApp_smul, uCoord_add, uCoord_smul]; dsimp only [a11s, a12s]; ring
    have hs_img : sCoord S.E₀ S.Y₀ (matApp B_st (S.E₀ + m_u_star • S.Y₀)) = a21s + a22s * m_u_star := by
      rw [matApp_add, matApp_smul, sCoord_add, sCoord_smul]; dsimp only [a21s, a22s]; ring
    have hden_ge : 7 ≤ |a11s + a12s * m_u_star| := by
      have := (hcone_st.1 1 m_u_star (by simpa using hmu_st_bd.trans (by norm_num))).1; simpa using this
    have hden_ne : a11s + a12s * m_u_star ≠ 0 := abs_pos.mp (by linarith only [hden_ge])
    have hdet_eq : det2 (matApp B_st (S.E₀ + m_u_star • S.Y₀)) (S.E₀ + m_u_star • S.Y₀) =
        ((a11s + a12s * m_u_star) * m_u_star - (a21s + a22s * m_u_star)) * det2 S.E₀ S.Y₀ := by
      conv_lhs => rw [frame_decomp hdet0_ne (matApp B_st (S.E₀ + m_u_star • S.Y₀)), hu_img, hs_img]
      unfold det2; simp; ring
    rw [hdet_eq] at hcol_img
    exact div_eq_of_eq_mul hden_ne (by linarith only [(mul_eq_zero.mp hcol_img).resolve_right hdet0_ne])
  have hms_fix : (-a12s + a22s * m_s_star) / (a11s - a21s * m_s_star) = m_s_star := by
    have hsp_ne : unitS A d p_tor ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hp_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
    have h1 : det2 (matApp B_st (unitS A d p_tor)) (unitS A d p_tor) = 0 := by
      have hc := cocycleStep_unitS_collinear hp_reg 0 S.n; rw [orbitAt_nat, hp_per] at hc; exact hc
    obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hsp_ne (by
      rw [show det2 (m_s_star • S.E₀ + S.Y₀) (unitS A d p_tor) = -det2 (unitS A d p_tor) (m_s_star • S.E₀ + S.Y₀) by unfold det2; ring,
        hcol_s_st, neg_zero])
    have hcol_img : det2 (matApp B_st (m_s_star • S.E₀ + S.Y₀)) (m_s_star • S.E₀ + S.Y₀) = 0 := by
      rw [hc, matApp_smul, show det2 (c • matApp B_st (unitS A d p_tor)) (c • unitS A d p_tor) =
        (c * c) * det2 (matApp B_st (unitS A d p_tor)) (unitS A d p_tor) by unfold det2; simp; ring, h1, mul_zero]
    have hu_img : uCoord S.E₀ S.Y₀ (matApp B_st (m_s_star • S.E₀ + S.Y₀)) = a11s * m_s_star + a12s := by
      rw [matApp_add, matApp_smul, uCoord_add, uCoord_smul]; dsimp only [a11s, a12s]; ring
    have hs_img : sCoord S.E₀ S.Y₀ (matApp B_st (m_s_star • S.E₀ + S.Y₀)) = a21s * m_s_star + a22s := by
      rw [matApp_add, matApp_smul, sCoord_add, sCoord_smul]; dsimp only [a21s, a22s]; ring
    have hden_ge : 7 ≤ |a11s - a21s * m_s_star| := by
      have := (hcone_st.2.2.1 m_s_star 1 (by simpa using hms_st_bd.trans (by norm_num))).1; simpa using this
    have hden_ne : a11s - a21s * m_s_star ≠ 0 := abs_pos.mp (by linarith only [hden_ge])
    have hdet_eq : det2 (matApp B_st (m_s_star • S.E₀ + S.Y₀)) (m_s_star • S.E₀ + S.Y₀) =
        ((a11s * m_s_star + a12s) - m_s_star * (a21s * m_s_star + a22s)) * det2 S.E₀ S.Y₀ := by
      conv_lhs => rw [frame_decomp hdet0_ne (matApp B_st (m_s_star • S.E₀ + S.Y₀)), hu_img, hs_img]
      unfold det2; simp; ring
    rw [hdet_eq] at hcol_img
    exact div_eq_of_eq_mul hden_ne (by linarith only [(mul_eq_zero.mp hcol_img).resolve_right hdet0_ne])
  set B_ent : ℝ := 2 * S.C * K_n
  have hBent_nn : 0 ≤ B_ent := by positivity
  set C_B : ℝ := 2 * (S.n : ℝ) * L₁ ^ S.n * (|A| * scheduleMaxK d * S.C_sh) + 1
  set C_sl : ℝ := (2 * B_ent / 49) * (2 * S.C)
  have hCsl_nn : 0 ≤ C_sl := by positivity
  set β_blk : ℝ := min (Real.log 49 / 2) (S.β_sh * (S.n : ℝ) / 2)
  have hβblk_pos : 0 < β_blk := lt_min
    (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 49)) two_pos)
    (by have : (0 : ℝ) < (S.n : ℝ) := Nat.cast_pos.mpr (by have := S.hn_pos; omega); have := S.hβ_sh; positivity)
  set C_slope : ℝ := max 1 ((C_sl * C_B) * Real.exp β_blk / (1 - Real.exp (-β_blk)))
  have hCsl_pos : 0 < C_slope := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_ent_ub : |a11s| ≤ S.C * K_n ∧ |a12s| ≤ S.C * K_n ∧ |a21s| ≤ S.C * K_n ∧ |a22s| ≤ S.C * K_n := by
    have h := frame_entry_diff_le hC_pos hE1 hY1 hdet0_lo B_st 0
    have hK : matNorm2 B_st ≤ K_n := matNorm2_cocycleStep_le_pow A d p_tor (by simp)
    have h0 : ∀ v : ℝ × ℝ, matApp (0 : Matrix (Fin 2) (Fin 2) ℝ) v = 0 := fun _ => by simp [matApp]
    have hu0 : uCoord S.E₀ S.Y₀ 0 = 0 := by unfold uCoord det2; simp
    have hs0 : sCoord S.E₀ S.Y₀ 0 = 0 := by unfold sCoord det2; simp
    simp only [h0, hu0, hs0, sub_zero] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hK hC_pos.le),
      h.2.1.trans (mul_le_mul_of_nonneg_left hK hC_pos.le),
      h.2.2.1.trans (mul_le_mul_of_nonneg_left hK hC_pos.le),
      h.2.2.2.trans (mul_le_mul_of_nonneg_left hK hC_pos.le)⟩
  refine ⟨m_u_star, m_s_star, C_slope, β_blk, hmu_st_bd, hms_st_bd, hCsl_pos, hβblk_pos, hcol_u_st, hcol_s_st, ?_⟩
  intro M hM w U_k S_k
  have hw_r := hw_reg M hM
  have hcone0 := hinit_cones M hM
  dsimp only at hcone0
  have hMn_cast : ((M * S.n : ℕ) : ℤ) = (M : ℤ) * (S.n : ℤ) := Nat.cast_mul M S.n
  set B_k : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k => cocycleStep A d w ((k * S.n : ℕ) : ℤ) (((k + 1) * S.n : ℕ) : ℤ)
  have hBk_bounds : ∀ k : ℕ, k < M →
      let a11 := uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)
      let a12 := uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀)
      let a21 := sCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)
      let a22 := sCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀)
      a11 * a22 - a12 * a21 = 1 ∧ 8 ≤ |a11| ∧ |a21| ≤ (1 / 8 : ℝ) * |a11| ∧ |a12| ≤ (1 / 8 : ℝ) * |a11| := fun k hk => by
    have hshift : B_k k = cocycleStep A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)) 0 S.n := by
      dsimp only [B_k]
      have h := cocycleStep_shift A d w ((k * S.n : ℕ) : ℤ) 0 S.n
      rw [add_zero] at h
      rw [show (((k + 1) * S.n : ℕ) : ℤ) = ((k * S.n : ℕ) : ℤ) + (S.n : ℤ) by push_cast; ring]
      exact h.symm
    have hbl := S.hw_block_lift M hM ⟨k, hk⟩ ⟨0, Nat.zero_lt_succ S.n⟩
    simp only [add_zero, Nat.mod_eq_of_lt S.P.i₀.isLt, scheduleLiftIter] at hbl
    have horb : orbitAt A d w ((k * S.n : ℕ) : ℤ) =
        (S.P.i₀, radianLiftProj (torusCanonLift S.z.2 +
          S.branch ((S.x_chain M ⟨k, Nat.lt_succ_of_lt hk⟩).1,
            (S.x_chain M ⟨k + 1, Nat.succ_lt_succ hk⟩).2) ⟨0, Nat.zero_lt_succ S.n⟩)) := by
      rw [orbitAt_nat]; exact hbl
    rw [hshift, horb, cocycleStep_nat_eq_liftDeriv]
    have hb := block_cone_matrix_bounds S
      (p := ((S.x_chain M ⟨k, Nat.lt_succ_of_lt hk⟩).1,
        (S.x_chain M ⟨k + 1, Nat.succ_lt_succ hk⟩).2))
      (S.hx_chain_box M hM ⟨k, Nat.lt_succ_of_lt hk⟩).1
      (S.hx_chain_box M hM ⟨k + 1, Nat.succ_lt_succ hk⟩).2
    dsimp only at hb
    exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩
  have hU_rec : ∀ k : ℕ, U_k (k + 1) = matApp (B_k k) (U_k k) := fun k => by
    dsimp only [U_k, B_k]; rw [← matApp_mul_eq', cocycleStep_comp]
  have hS_rec : ∀ k : ℕ, S_k (k + 1) = matApp (B_k k) (S_k k) := fun k => by
    dsimp only [S_k, B_k]; rw [← matApp_mul_eq', cocycleStep_comp]
  have hU_cone : ∀ k : ℕ, k ≤ M →
      |sCoord S.E₀ S.Y₀ (U_k k)| ≤ (1 / 2 : ℝ) * |uCoord S.E₀ S.Y₀ (U_k k)| ∧
      0 < |uCoord S.E₀ S.Y₀ (U_k k)| := fun k hk => by
    induction k with
    | zero =>
      have hU0 : U_k 0 = unitU A d w := by dsimp only [U_k]; simp [cocycleStep_self, matApp_one]
      rw [hU0]; refine ⟨hcone0.1, ?_⟩
      by_contra h0; push Not at h0
      have hu0 : uCoord S.E₀ S.Y₀ (unitU A d w) = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      have hs0 : sCoord S.E₀ S.Y₀ (unitU A d w) = 0 := by
        have h1 := hcone0.1; rw [hu0, abs_zero, mul_zero] at h1
        exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      have hvec0 : unitU A d w = 0 := by rw [frame_decomp hdet0_ne (unitU A d w), hu0, hs0, zero_smul, zero_smul, add_zero]
      have h1 := (unitU_unitS_spec hw_r).1; rw [hvec0] at h1; simp [norm2, normSq2] at h1
    | succ k ih =>
      have hk_lt : k < M := by omega
      obtain ⟨hck, hposk⟩ := ih hk_lt.le
      have hbk := hBk_bounds k hk_lt
      have hstep := (cone_step_expansion_and_slope hbk.1 hbk.2.1 hbk.2.2.1 hbk.2.2.2).1
        (uCoord S.E₀ S.Y₀ (U_k k)) (sCoord S.E₀ S.Y₀ (U_k k)) (hck.trans (by linarith only [hposk]))
      have hu_eq : uCoord S.E₀ S.Y₀ (U_k (k + 1)) =
          uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀) * uCoord S.E₀ S.Y₀ (U_k k) +
          uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) * sCoord S.E₀ S.Y₀ (U_k k) := by
        rw [hU_rec k]; conv_lhs => rw [frame_decomp hdet0_ne (U_k k)]
        rw [matApp_add, matApp_smul, matApp_smul, uCoord_add, uCoord_smul, uCoord_smul]; ring
      have hs_eq : sCoord S.E₀ S.Y₀ (U_k (k + 1)) =
          sCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀) * uCoord S.E₀ S.Y₀ (U_k k) +
          sCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) * sCoord S.E₀ S.Y₀ (U_k k) := by
        rw [hU_rec k]; conv_lhs => rw [frame_decomp hdet0_ne (U_k k)]
        rw [matApp_add, matApp_smul, matApp_smul, sCoord_add, sCoord_smul, sCoord_smul]; ring
      rw [hu_eq, hs_eq]
      exact ⟨hstep.2, lt_of_lt_of_le (by linarith only [hposk]) hstep.1⟩
  have hU_exp : ∀ k : ℕ, k < M →
      7 * |uCoord S.E₀ S.Y₀ (U_k k)| ≤ |uCoord S.E₀ S.Y₀ (U_k (k + 1))| := fun k hk => by
    have hck := hU_cone k hk.le
    have hbk := hBk_bounds k hk
    have hstep := (cone_step_expansion_and_slope hbk.1 hbk.2.1 hbk.2.2.1 hbk.2.2.2).1
      (uCoord S.E₀ S.Y₀ (U_k k)) (sCoord S.E₀ S.Y₀ (U_k k)) (hck.1.trans (by linarith only [hck.2]))
    have hu_eq : uCoord S.E₀ S.Y₀ (U_k (k + 1)) =
        uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀) * uCoord S.E₀ S.Y₀ (U_k k) +
        uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) * sCoord S.E₀ S.Y₀ (U_k k) := by
      rw [hU_rec k]; conv_lhs => rw [frame_decomp hdet0_ne (U_k k)]
      rw [matApp_add, matApp_smul, matApp_smul, uCoord_add, uCoord_smul, uCoord_smul]; ring
    rw [hu_eq]; exact hstep.1
  have hS_step_inv : ∀ k : ℕ, k < M →
      let a11 := uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)
      let a12 := uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀)
      let a21 := sCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)
      let a22 := sCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀)
      uCoord S.E₀ S.Y₀ (S_k k) = a22 * uCoord S.E₀ S.Y₀ (S_k (k + 1)) - a12 * sCoord S.E₀ S.Y₀ (S_k (k + 1)) ∧
      sCoord S.E₀ S.Y₀ (S_k k) = a11 * sCoord S.E₀ S.Y₀ (S_k (k + 1)) - a21 * uCoord S.E₀ S.Y₀ (S_k (k + 1)) := fun k hk => by
    have hdet1 := (hBk_bounds k hk).1
    have hu1 : uCoord S.E₀ S.Y₀ (S_k (k + 1)) =
        uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀) * uCoord S.E₀ S.Y₀ (S_k k) +
        uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) * sCoord S.E₀ S.Y₀ (S_k k) := by
      rw [hS_rec k]; conv_lhs => rw [frame_decomp hdet0_ne (S_k k)]
      rw [matApp_add, matApp_smul, matApp_smul, uCoord_add, uCoord_smul, uCoord_smul]; ring
    have hs1 : sCoord S.E₀ S.Y₀ (S_k (k + 1)) =
        sCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀) * uCoord S.E₀ S.Y₀ (S_k k) +
        sCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) * sCoord S.E₀ S.Y₀ (S_k k) := by
      rw [hS_rec k]; conv_lhs => rw [frame_decomp hdet0_ne (S_k k)]
      rw [matApp_add, matApp_smul, matApp_smul, sCoord_add, sCoord_smul, sCoord_smul]; ring
    constructor
    · rw [hu1, hs1]
      calc uCoord S.E₀ S.Y₀ (S_k k) = (uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀) * sCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) -
            uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) * sCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)) * uCoord S.E₀ S.Y₀ (S_k k) := by
            rw [hdet1, one_mul]
        _ = _ := by ring
    · rw [hu1, hs1]
      calc sCoord S.E₀ S.Y₀ (S_k k) = (uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀) * sCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) -
            uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀) * sCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)) * sCoord S.E₀ S.Y₀ (S_k k) := by
            rw [hdet1, one_mul]
        _ = _ := by ring
  have hS_cone_rev : ∀ j : ℕ, j ≤ M →
      |uCoord S.E₀ S.Y₀ (S_k (M - j))| ≤ (1 / 2 : ℝ) * |sCoord S.E₀ S.Y₀ (S_k (M - j))| ∧
      0 < |sCoord S.E₀ S.Y₀ (S_k (M - j))| := fun j hj => by
    induction j with
    | zero =>
      have hSM : S_k (M - 0) = unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ)) := by
        dsimp only [S_k]; simp [cocycleStep_self, matApp_one]
      have hc2 : |uCoord S.E₀ S.Y₀ (unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ)))| ≤
          (1 / 2 : ℝ) * |sCoord S.E₀ S.Y₀ (unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ)))| := by
        rw [hMn_cast]; exact hcone0.2
      rw [hSM]; refine ⟨hc2, ?_⟩
      by_contra h0; push Not at h0
      have hs0 : sCoord S.E₀ S.Y₀ (unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ))) = 0 :=
        abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      have hu0 : uCoord S.E₀ S.Y₀ (unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ))) = 0 := by
        rw [hs0, abs_zero, mul_zero] at hc2; exact abs_eq_zero.mp (le_antisymm hc2 (abs_nonneg _))
      have hvec0 : unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ)) = 0 := by
        rw [frame_decomp hdet0_ne (unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ))), hu0, hs0, zero_smul, zero_smul, add_zero]
      have h1 := (unitU_unitS_spec (scheduleRegSet_orbitAt hw_r ((M * S.n : ℕ) : ℤ))).2.1
      rw [hvec0] at h1; simp [norm2, normSq2] at h1
    | succ j ih =>
      have hj_le : j ≤ M := by omega
      obtain ⟨hcj, hposj⟩ := ih hj_le
      set k := M - (j + 1)
      have hk_lt : k < M := by dsimp only [k]; omega
      have hkj : k + 1 = M - j := by dsimp only [k]; omega
      have hbk := hBk_bounds k hk_lt
      have hstep := (cone_step_expansion_and_slope hbk.1 hbk.2.1 hbk.2.2.1 hbk.2.2.2).2.2.1
        (uCoord S.E₀ S.Y₀ (S_k (k + 1))) (sCoord S.E₀ S.Y₀ (S_k (k + 1)))
        (by rw [hkj]; exact hcj.trans (by linarith only [hposj]))
      have hinv := hS_step_inv k hk_lt
      rw [hinv.1, hinv.2]
      exact ⟨hstep.2, lt_of_lt_of_le (by rw [hkj]; linarith only [hposj]) hstep.1⟩
  have hS_cone : ∀ k : ℕ, k ≤ M →
      |uCoord S.E₀ S.Y₀ (S_k k)| ≤ (1 / 2 : ℝ) * |sCoord S.E₀ S.Y₀ (S_k k)| ∧
      0 < |sCoord S.E₀ S.Y₀ (S_k k)| := fun k hk => by
    simpa only [Nat.sub_sub_self hk] using hS_cone_rev (M - k) (Nat.sub_le M k)
  have hS_exp : ∀ k : ℕ, k < M →
      7 * |sCoord S.E₀ S.Y₀ (S_k (k + 1))| ≤ |sCoord S.E₀ S.Y₀ (S_k k)| := fun k hk => by
    have hck := hS_cone (k + 1) hk
    have hbk := hBk_bounds k hk
    have hstep := (cone_step_expansion_and_slope hbk.1 hbk.2.1 hbk.2.2.1 hbk.2.2.2).2.2.1
      (uCoord S.E₀ S.Y₀ (S_k (k + 1))) (sCoord S.E₀ S.Y₀ (S_k (k + 1))) (hck.1.trans (by linarith only [hck.2]))
    rw [(hS_step_inv k hk).2]; exact hstep.1
  have hang_blk : ∀ k : ℕ, k ≤ M →
      (3 * S.C)⁻¹ ≤ |det2 (unitU A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)))
        (unitS A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)))| := fun k hk => by
    have hwk := scheduleRegSet_orbitAt hw_r ((k * S.n : ℕ) : ℤ)
    have hu_col := cocycleStep_unitU_collinear hw_r 0 ((k * S.n : ℕ) : ℤ)
    have hs_col := cocycleStep_unitS_collinear hw_r ((M * S.n : ℕ) : ℤ) ((k * S.n : ℕ) : ℤ)
    have hu_ne : unitU A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hwk).1; rw [h0] at this; simp [norm2, normSq2] at this
    have hs_ne : unitS A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hwk).2.1; rw [h0] at this; simp [norm2, normSq2] at this
    obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne hu_col
    obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne hs_col
    rw [orbitAt_zero] at hcu
    have hcu_ne : cu ≠ 0 := fun h0 => by
      have hpos := (hU_cone k hk).2; dsimp only [U_k] at hpos
      rw [hcu, h0, zero_smul] at hpos; unfold uCoord det2 at hpos; simp at hpos
    have hcs_ne : cs ≠ 0 := fun h0 => by
      have hpos := (hS_cone k hk).2; dsimp only [S_k] at hpos
      rw [hcs, h0, zero_smul] at hpos; unfold sCoord det2 at hpos; simp at hpos
    have huc : |sCoord S.E₀ S.Y₀ (unitU A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)))| ≤
        (1 / 2 : ℝ) * |uCoord S.E₀ S.Y₀ (unitU A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)))| := by
      have h := (hU_cone k hk).1; dsimp only [U_k] at h
      rw [hcu, sCoord_smul, uCoord_smul, abs_mul, abs_mul] at h
      exact le_of_mul_le_mul_left (by linarith only [h]) (abs_pos.mpr hcu_ne)
    have hsc : |uCoord S.E₀ S.Y₀ (unitS A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)))| ≤
        (1 / 2 : ℝ) * |sCoord S.E₀ S.Y₀ (unitS A d (orbitAt A d w ((k * S.n : ℕ) : ℤ)))| := by
      have h := (hS_cone k hk).1; dsimp only [S_k] at h
      rw [hcs, uCoord_smul, sCoord_smul, abs_mul, abs_mul] at h
      exact le_of_mul_le_mul_left (by linarith only [h]) (abs_pos.mpr hcs_ne)
    exact cone_angle_lower_bound hC_pos hE1 hY1 hdet0_lo (unitU_unitS_spec hwk).1 (unitU_unitS_spec hwk).2.1 huc hsc
  set mu : ℕ → ℝ := fun k => sCoord S.E₀ S.Y₀ (U_k k) / uCoord S.E₀ S.Y₀ (U_k k)
  set ms : ℕ → ℝ := fun k => uCoord S.E₀ S.Y₀ (S_k k) / sCoord S.E₀ S.Y₀ (S_k k)
  have hmu_bd : ∀ k : ℕ, k ≤ M → |mu k| ≤ 1 / 2 := fun k hk => by
    dsimp only [mu]; rw [abs_div, div_le_iff₀ (hU_cone k hk).2]; exact (hU_cone k hk).1
  have hms_bd : ∀ k : ℕ, k ≤ M → |ms k| ≤ 1 / 2 := fun k hk => by
    dsimp only [ms]; rw [abs_div, div_le_iff₀ (hS_cone k hk).2]; exact (hS_cone k hk).1
  have h49_le : (1 / 49 : ℝ) ≤ Real.exp (-2 * β_blk) := by
    have hle : 2 * β_blk ≤ Real.log 49 := by have : β_blk ≤ Real.log 49 / 2 := min_le_left _ _; linarith only [this]
    rw [show (1 / 49 : ℝ) = Real.exp (-Real.log 49) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
    exact Real.exp_le_exp.mpr (by linarith only [hle])
  have hmu_step : ∀ k : ℕ, k < M →
      |mu (k + 1) - m_u_star| ≤
        (C_sl * C_B) * Real.exp (-2 * β_blk * ((min k (M - 1 - k) : ℕ) : ℝ)) +
        Real.exp (-2 * β_blk) * |mu k - m_u_star| := fun k hk => by
    have hbk := hBk_bounds k hk
    set a11 := uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)
    set a12 := uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀)
    set a21 := sCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)
    set a22 := sCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀)
    have hu_ne : uCoord S.E₀ S.Y₀ (U_k k) ≠ 0 := abs_pos.mp (hU_cone k hk.le).2
    have hmu_next : mu (k + 1) = (a21 + a22 * mu k) / (a11 + a12 * mu k) := by
      have hu_eq : uCoord S.E₀ S.Y₀ (U_k (k + 1)) = (a11 + a12 * mu k) * uCoord S.E₀ S.Y₀ (U_k k) := by
        rw [hU_rec k]; conv_lhs => rw [frame_decomp hdet0_ne (U_k k)]
        rw [matApp_add, matApp_smul, matApp_smul, uCoord_add, uCoord_smul, uCoord_smul]
        dsimp only [mu, a11, a12]; field_simp [hu_ne]
      have hs_eq : sCoord S.E₀ S.Y₀ (U_k (k + 1)) = (a21 + a22 * mu k) * uCoord S.E₀ S.Y₀ (U_k k) := by
        rw [hU_rec k]; conv_lhs => rw [frame_decomp hdet0_ne (U_k k)]
        rw [matApp_add, matApp_smul, matApp_smul, sCoord_add, sCoord_smul, sCoord_smul]
        dsimp only [mu, a21, a22]; field_simp [hu_ne]
      dsimp only [mu]; rw [hs_eq, hu_eq, mul_div_mul_right _ _ hu_ne]
    conv_lhs => rw [hmu_next, ← hmu_fix]
    have hdiff_mat : matNorm2 (B_k k - B_st) ≤ C_B * Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ)) := by
      have h := hblk_diff M hM k hk S.n le_rfl
      rwa [show k * S.n + S.n = (k + 1) * S.n by ring] at h
    have hent := frame_entry_diff_le hC_pos hE1 hY1 hdet0_lo (B_k k) B_st
    have hm := hmu_bd k hk.le
    have hd1 : 7 ≤ |a11 + a12 * mu k| := by
      have := (cone_step_expansion_and_slope hbk.1 hbk.2.1 hbk.2.2.1 hbk.2.2.2).1 1 (mu k) (by simpa using hm.trans (by norm_num))
      simpa using this.1
    have hd2 : 7 ≤ |a11s + a12s * mu k| := by
      have := hcone_st.1 1 (mu k) (by simpa using hm.trans (by norm_num)); simpa using this.1
    have hnum_diff : |(a21 + a22 * mu k) - (a21s + a22s * mu k)| ≤ 2 * S.C * matNorm2 (B_k k - B_st) := by
      rw [show (a21 + a22 * mu k) - (a21s + a22s * mu k) = (a21 - a21s) + (a22 - a22s) * mu k by ring]
      calc _ ≤ |a21 - a21s| + |a22 - a22s| * |mu k| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ S.C * matNorm2 (B_k k - B_st) + (S.C * matNorm2 (B_k k - B_st)) * (1 / 2 : ℝ) :=
            add_le_add hent.2.2.1 (mul_le_mul hent.2.2.2 hm (abs_nonneg _) (mul_nonneg hC_pos.le (matNorm2_nonneg _)))
        _ ≤ 2 * S.C * matNorm2 (B_k k - B_st) := by have := matNorm2_nonneg (B_k k - B_st); nlinarith only [this, hC_pos]
    have hden_diff : |(a11 + a12 * mu k) - (a11s + a12s * mu k)| ≤ 2 * S.C * matNorm2 (B_k k - B_st) := by
      rw [show (a11 + a12 * mu k) - (a11s + a12s * mu k) = (a11 - a11s) + (a12 - a12s) * mu k by ring]
      calc _ ≤ |a11 - a11s| + |a12 - a12s| * |mu k| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ S.C * matNorm2 (B_k k - B_st) + (S.C * matNorm2 (B_k k - B_st)) * (1 / 2 : ℝ) :=
            add_le_add hent.1 (mul_le_mul hent.2.1 hm (abs_nonneg _) (mul_nonneg hC_pos.le (matNorm2_nonneg _)))
        _ ≤ 2 * S.C * matNorm2 (B_k k - B_st) := by have := matNorm2_nonneg (B_k k - B_st); nlinarith only [this, hC_pos]
    have hn2 : |a21s + a22s * mu k| ≤ B_ent := by
      calc _ ≤ |a21s| + |a22s| * |mu k| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ S.C * K_n + S.C * K_n * (1 / 2 : ℝ) := add_le_add hB_ent_ub.2.2.1
            (mul_le_mul hB_ent_ub.2.2.2 hm (abs_nonneg _) (by positivity))
        _ ≤ B_ent := by dsimp only [B_ent]; nlinarith only [hC_pos, hKn_pos]
    have hd2_ub : |a11s + a12s * mu k| ≤ B_ent := by
      calc _ ≤ |a11s| + |a12s| * |mu k| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ S.C * K_n + S.C * K_n * (1 / 2 : ℝ) := add_le_add hB_ent_ub.1
            (mul_le_mul hB_ent_ub.2.1 hm (abs_nonneg _) (by positivity))
        _ ≤ B_ent := by dsimp only [B_ent]; nlinarith only [hC_pos, hKn_pos]
    have hpart1 : |(a21 + a22 * mu k) / (a11 + a12 * mu k) - (a21s + a22s * mu k) / (a11s + a12s * mu k)| ≤
        (C_sl * C_B) * Real.exp (-2 * β_blk * ((min k (M - 1 - k) : ℕ) : ℝ)) := by
      have h1 := slope_frac_diff_le hd1 hd2 hn2 hd2_ub hnum_diff hden_diff hBent_nn
        (mul_nonneg (by positivity) (matNorm2_nonneg _))
      have hexp : Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ)) ≤
          Real.exp (-2 * β_blk * ((min k (M - 1 - k) : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmin_eq : min (k * S.n) ((M - 1 - k) * S.n) = min k (M - 1 - k) * S.n := by
          rcases le_total k (M - 1 - k) with h | h
          · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_right S.n h)]
          · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_right S.n h)]
        rw [hmin_eq, Nat.cast_mul]
        have hβle : 2 * β_blk ≤ S.β_sh * (S.n : ℝ) := by
          have : β_blk ≤ S.β_sh * (S.n : ℝ) / 2 := min_le_right _ _; linarith only [this]
        nlinarith only [hβle, Nat.cast_nonneg (α := ℝ) (min k (M - 1 - k))]
      calc _ ≤ C_sl * matNorm2 (B_k k - B_st) := by dsimp only [C_sl]; linarith only [h1]
        _ ≤ C_sl * (C_B * Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiff_mat hCsl_nn
        _ ≤ (C_sl * C_B) * Real.exp (-2 * β_blk * ((min k (M - 1 - k) : ℕ) : ℝ)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hCsl_nn (show 0 ≤ C_B from hCB_pos.le))
    have hpart2 : |(a21s + a22s * mu k) / (a11s + a12s * mu k) - (a21s + a22s * m_u_star) / (a11s + a12s * m_u_star)| ≤
        Real.exp (-2 * β_blk) * |mu k - m_u_star| :=
      (hcone_st.2.1 (mu k) m_u_star hm hmu_st_bd).trans (mul_le_mul_of_nonneg_right h49_le (abs_nonneg _))
    have htr : (a21 + a22 * mu k) / (a11 + a12 * mu k) - (a21s + a22s * m_u_star) / (a11s + a12s * m_u_star) =
        ((a21 + a22 * mu k) / (a11 + a12 * mu k) - (a21s + a22s * mu k) / (a11s + a12s * mu k)) +
        ((a21s + a22s * mu k) / (a11s + a12s * mu k) - (a21s + a22s * m_u_star) / (a11s + a12s * m_u_star)) := by ring
    rw [htr]; exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
  have hmu_conv : ∀ k : ℕ, k ≤ M → |mu k - m_u_star| ≤ C_slope * Real.exp (-β_blk * ((min k (M - k) : ℕ) : ℝ)) :=
    exp_contraction_recursion hβblk_pos (mul_nonneg hCsl_nn (show 0 ≤ C_B from hCB_pos.le))
      ((abs_sub _ _).trans (by linarith only [hmu_bd 0 (Nat.zero_le M), hmu_st_bd])) hmu_step
  have hms_step : ∀ j : ℕ, j < M →
      |ms (M - (j + 1)) - m_s_star| ≤
        (C_sl * C_B) * Real.exp (-2 * β_blk * ((min j (M - 1 - j) : ℕ) : ℝ)) +
        Real.exp (-2 * β_blk) * |ms (M - j) - m_s_star| := fun j hj => by
    set k := M - (j + 1)
    have hk_lt : k < M := by dsimp only [k]; omega
    have hkj : k + 1 = M - j := by dsimp only [k]; omega
    have hbk := hBk_bounds k hk_lt
    set a11 := uCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)
    set a12 := uCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀)
    set a21 := sCoord S.E₀ S.Y₀ (matApp (B_k k) S.E₀)
    set a22 := sCoord S.E₀ S.Y₀ (matApp (B_k k) S.Y₀)
    have hs_ne : sCoord S.E₀ S.Y₀ (S_k (k + 1)) ≠ 0 := abs_pos.mp (hS_cone (k + 1) hk_lt).2
    have hms_prev : ms k = (-a12 + a22 * ms (k + 1)) / (a11 - a21 * ms (k + 1)) := by
      have hinv := hS_step_inv k hk_lt
      have hu_eq : uCoord S.E₀ S.Y₀ (S_k k) = (-a12 + a22 * ms (k + 1)) * sCoord S.E₀ S.Y₀ (S_k (k + 1)) := by
        rw [hinv.1]; dsimp only [ms, a12, a22]; field_simp [hs_ne]; ring
      have hs_eq : sCoord S.E₀ S.Y₀ (S_k k) = (a11 - a21 * ms (k + 1)) * sCoord S.E₀ S.Y₀ (S_k (k + 1)) := by
        rw [hinv.2]; dsimp only [ms, a11, a21]; field_simp [hs_ne]
      dsimp only [ms]; rw [hu_eq, hs_eq, mul_div_mul_right _ _ hs_ne]
    rw [← hkj]; conv_lhs => rw [hms_prev, ← hms_fix]
    have hdiff_mat : matNorm2 (B_k k - B_st) ≤ C_B * Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ)) := by
      have h := hblk_diff M hM k hk_lt S.n le_rfl
      rwa [show k * S.n + S.n = (k + 1) * S.n by ring] at h
    have hent := frame_entry_diff_le hC_pos hE1 hY1 hdet0_lo (B_k k) B_st
    have hm := hms_bd (k + 1) hk_lt
    have hd1 : 7 ≤ |a11 - a21 * ms (k + 1)| := by
      have := (cone_step_expansion_and_slope hbk.1 hbk.2.1 hbk.2.2.1 hbk.2.2.2).2.2.1 (ms (k + 1)) 1
        (by simpa using hm.trans (by norm_num))
      simpa using this.1
    have hd2 : 7 ≤ |a11s - a21s * ms (k + 1)| := by
      have := hcone_st.2.2.1 (ms (k + 1)) 1 (by simpa using hm.trans (by norm_num)); simpa using this.1
    have hnum_diff : |(-a12 + a22 * ms (k + 1)) - (-a12s + a22s * ms (k + 1))| ≤ 2 * S.C * matNorm2 (B_k k - B_st) := by
      rw [show (-a12 + a22 * ms (k + 1)) - (-a12s + a22s * ms (k + 1)) = -(a12 - a12s) + (a22 - a22s) * ms (k + 1) by ring]
      calc _ ≤ |-(a12 - a12s)| + |a22 - a22s| * |ms (k + 1)| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ S.C * matNorm2 (B_k k - B_st) + (S.C * matNorm2 (B_k k - B_st)) * (1 / 2 : ℝ) := by
            rw [abs_neg]; exact add_le_add hent.2.1 (mul_le_mul hent.2.2.2 hm (abs_nonneg _) (mul_nonneg hC_pos.le (matNorm2_nonneg _)))
        _ ≤ 2 * S.C * matNorm2 (B_k k - B_st) := by have := matNorm2_nonneg (B_k k - B_st); nlinarith only [this, hC_pos]
    have hden_diff : |(a11 - a21 * ms (k + 1)) - (a11s - a21s * ms (k + 1))| ≤ 2 * S.C * matNorm2 (B_k k - B_st) := by
      rw [show (a11 - a21 * ms (k + 1)) - (a11s - a21s * ms (k + 1)) = (a11 - a11s) - (a21 - a21s) * ms (k + 1) by ring]
      calc _ ≤ |a11 - a11s| + |a21 - a21s| * |ms (k + 1)| := (abs_sub _ _).trans_eq (by rw [abs_mul])
        _ ≤ S.C * matNorm2 (B_k k - B_st) + (S.C * matNorm2 (B_k k - B_st)) * (1 / 2 : ℝ) :=
            add_le_add hent.1 (mul_le_mul hent.2.2.1 hm (abs_nonneg _) (mul_nonneg hC_pos.le (matNorm2_nonneg _)))
        _ ≤ 2 * S.C * matNorm2 (B_k k - B_st) := by have := matNorm2_nonneg (B_k k - B_st); nlinarith only [this, hC_pos]
    have hn2 : |-a12s + a22s * ms (k + 1)| ≤ B_ent := by
      calc _ ≤ |-a12s| + |a22s| * |ms (k + 1)| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ S.C * K_n + S.C * K_n * (1 / 2 : ℝ) := by
            rw [abs_neg]; exact add_le_add hB_ent_ub.2.1 (mul_le_mul hB_ent_ub.2.2.2 hm (abs_nonneg _) (by positivity))
        _ ≤ B_ent := by dsimp only [B_ent]; nlinarith only [hC_pos, hKn_pos]
    have hd2_ub : |a11s - a21s * ms (k + 1)| ≤ B_ent := by
      calc _ ≤ |a11s| + |a21s| * |ms (k + 1)| := (abs_sub _ _).trans_eq (by rw [abs_mul])
        _ ≤ S.C * K_n + S.C * K_n * (1 / 2 : ℝ) := add_le_add hB_ent_ub.1
            (mul_le_mul hB_ent_ub.2.2.1 hm (abs_nonneg _) (by positivity))
        _ ≤ B_ent := by dsimp only [B_ent]; nlinarith only [hC_pos, hKn_pos]
    have hmin_sym : min k (M - 1 - k) = min j (M - 1 - j) := by dsimp only [k]; rw [min_comm]; congr 1 <;> omega
    have hpart1 : |(-a12 + a22 * ms (k + 1)) / (a11 - a21 * ms (k + 1)) -
        (-a12s + a22s * ms (k + 1)) / (a11s - a21s * ms (k + 1))| ≤
        (C_sl * C_B) * Real.exp (-2 * β_blk * ((min j (M - 1 - j) : ℕ) : ℝ)) := by
      have h1 := slope_frac_diff_le hd1 hd2 hn2 hd2_ub hnum_diff hden_diff hBent_nn
        (mul_nonneg (by positivity) (matNorm2_nonneg _))
      have hexp : Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ)) ≤
          Real.exp (-2 * β_blk * ((min j (M - 1 - j) : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmin_eq : min (k * S.n) ((M - 1 - k) * S.n) = min j (M - 1 - j) * S.n := by
          have h1 : min (k * S.n) ((M - 1 - k) * S.n) = min k (M - 1 - k) * S.n := by
            rcases le_total k (M - 1 - k) with h | h
            · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_right S.n h)]
            · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_right S.n h)]
          rw [h1, hmin_sym]
        rw [hmin_eq, Nat.cast_mul]
        have hβle : 2 * β_blk ≤ S.β_sh * (S.n : ℝ) := by
          have : β_blk ≤ S.β_sh * (S.n : ℝ) / 2 := min_le_right _ _; linarith only [this]
        nlinarith only [hβle, Nat.cast_nonneg (α := ℝ) (min j (M - 1 - j))]
      calc _ ≤ C_sl * matNorm2 (B_k k - B_st) := by dsimp only [C_sl]; linarith only [h1]
        _ ≤ C_sl * (C_B * Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiff_mat hCsl_nn
        _ ≤ (C_sl * C_B) * Real.exp (-2 * β_blk * ((min j (M - 1 - j) : ℕ) : ℝ)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hCsl_nn (show 0 ≤ C_B from hCB_pos.le))
    have hpart2 : |(-a12s + a22s * ms (k + 1)) / (a11s - a21s * ms (k + 1)) -
        (-a12s + a22s * m_s_star) / (a11s - a21s * m_s_star)| ≤
        Real.exp (-2 * β_blk) * |ms (k + 1) - m_s_star| :=
      (hcone_st.2.2.2 (ms (k + 1)) m_s_star hm hms_st_bd).trans (mul_le_mul_of_nonneg_right h49_le (abs_nonneg _))
    have htr : (-a12 + a22 * ms (k + 1)) / (a11 - a21 * ms (k + 1)) - (-a12s + a22s * m_s_star) / (a11s - a21s * m_s_star) =
        ((-a12 + a22 * ms (k + 1)) / (a11 - a21 * ms (k + 1)) - (-a12s + a22s * ms (k + 1)) / (a11s - a21s * ms (k + 1))) +
        ((-a12s + a22s * ms (k + 1)) / (a11s - a21s * ms (k + 1)) - (-a12s + a22s * m_s_star) / (a11s - a21s * m_s_star)) := by ring
    rw [htr]; exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
  have hms_conv : ∀ k : ℕ, k ≤ M → |ms k - m_s_star| ≤ C_slope * Real.exp (-β_blk * ((min k (M - k) : ℕ) : ℝ)) := fun k hk => by
    have h := exp_contraction_recursion (d := fun j => |ms (M - j) - m_s_star|) hβblk_pos
      (mul_nonneg hCsl_nn (show 0 ≤ C_B from hCB_pos.le))
      ((abs_sub _ _).trans (by linarith only [hms_bd (M - 0) (Nat.sub_le M 0), hms_st_bd])) hms_step (M - k) (Nat.sub_le M k)
    simpa only [Nat.sub_sub_self hk, min_comm] using h
  exact ⟨fun k hk => ⟨(hU_cone k hk).1, (hU_cone k hk).2, (hS_cone k hk).1, (hS_cone k hk).2,
      hang_blk k hk, hmu_conv k hk, hms_conv k hk⟩,
    fun k hk => ⟨hU_exp k hk, hS_exp k hk⟩⟩

end SmallParameterStandardMap.Rigidity.R09
