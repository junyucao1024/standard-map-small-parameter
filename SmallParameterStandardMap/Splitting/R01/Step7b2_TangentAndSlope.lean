module

public import SmallParameterStandardMap.Splitting.R01.Step6c2b2b_MelnikovLimit
public import SmallParameterStandardMap.Splitting.R01.Step7b1b_OrbitProfileAndTail

@[expose] public section

/-!
# `R01` Stage 7b2: Exact Tangent Orbits, Quadratic Form `(13)`, and Exponential Slope Limit

Constructs the decaying linearized tangent solutions `v_pos, v_neg : ℤ → ℝ × ℝ` along
`exactOrb eps heps a` (`R01` L245–266), proves `R01` eq. `(13)`:
```
-d_slope * (V 0)^2 = melnikovJ eps heps a + O(a^{-4} * exp (-2 * T_r01 * η)),
```
and deduces the exact normalized splitting slope limit
```
Tendsto (fun a => (a ^ 2 / (9 * Real.pi * ω ^ 3)) * Real.exp ((Real.pi / (2 * a)) * ω) * exactSlope eps heps a)
  (𝓝[>] 0) (𝓝 C.endpointD).
```
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric
open scoped Topology RealInnerProductSpace

private lemma cos_taylor1_abs_le (α x : ℝ) :
    |Real.cos (α + x) - Real.cos α + Real.sin α * x| ≤ x ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.cos (α + t) - Real.cos α + Real.sin α * t
  have hgd : ∀ t : ℝ, HasDerivAt g (Real.sin α - Real.sin (α + t)) t := fun t =>
    (((by simpa using ((hasDerivAt_id t).const_add α).cos : HasDerivAt (fun s => Real.cos (α + s)) (-Real.sin (α + t)) t).sub_const
      (Real.cos α)).add (by simpa using (hasDerivAt_id t).const_mul (Real.sin α))).congr_deriv (by ring)
  let s : Set ℝ := Icc (min 0 x) (max 0 x)
  have hgb : ∀ t ∈ s, ‖Real.sin α - Real.sin (α + t)‖ ≤ |x| := fun t ht => by
    rw [Real.norm_eq_abs]
    have ht_le : |t| ≤ |x| := by
      rw [abs_le]; rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; constructor <;> linarith [show 0 ≤ t by simpa [s, min_eq_left hx] using ht.1, show t ≤ x by simpa [s, max_eq_right hx] using ht.2]
      · rw [abs_of_nonpos hx]; constructor <;> linarith [show x ≤ t by simpa [s, min_eq_right hx] using ht.1, show t ≤ 0 by simpa [s, max_eq_left hx] using ht.2]
    exact (Real.abs_sin_sub_sin_le α (α + t)).trans (by simpa [sub_add_cancel_left, abs_neg] using ht_le)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun t => Real.sin α - Real.sin (α + t))
    (s := s) (fun t _ => (hgd t).hasDerivWithinAt) hgb (convex_Icc _ _)
    ⟨min_le_left 0 x, le_max_left 0 x⟩ ⟨min_le_right 0 x, le_max_right 0 x⟩
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← sq, sq_abs] at h; exact h

/-- Even reflection `(evenFlip u) n = u (-n)` on `L2Z0`. -/
noncomputable def evenFlip (u : L2Z0) : L2Z0 :=
  ⟨mkL2Z (fun n => u.1 (-n)) <|
    (summable_sq_L2Z u.1).comp_injective (i := fun n : ℤ => -n) fun _ _ h => by dsimp at h; omega,
    by change u.1 (-0) = 0; rw [neg_zero]; exact u.2⟩

/-- Backward propagation of a tangent vector from index `1` down to `1 - m`. -/
noncomputable def bwdTangent (K_a : ℝ) (orb : ℤ → ℝ × ℝ) (v1 : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => v1
  | m + 1 => matApp2 (stepMatInv (K_a * Real.cos (orb (1 - ((m + 1 : ℕ) : ℤ))).1)) (bwdTangent K_a orb v1 m)

/-- Exact perturbed potential `q'(n) = -K_a cos(eps n ω + Y_n + d_n)`. -/
noncomputable def exactPot (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  -(2 * a ^ ((2 : ℝ) / 3)) * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n)

private lemma exactPot_eq_K_cos_orb {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) :
    exactPot eps heps a n = (2 * a ^ ((2 : ℝ) / 3)) * Real.cos (exactOrb eps heps a n).1 := by
  have heps_sq : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  have hcos_eps : ∀ u : ℝ, Real.cos (eps * u) = Real.cos u := fun u => by
    rcases heps with rfl | rfl
    · simp
    · simp [Real.cos_neg]
  unfold exactPot exactOrb exactOrbX
  dsimp only
  have harg : eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n =
      eps * ((n : ℝ) * ω + eps * (Yseq eps heps a n + (exactCorrSeq eps heps a).1 n)) := by
    linear_combination -(Yseq eps heps a n + (exactCorrSeq eps heps a).1 n) * heps_sq
  rw [harg, hcos_eps, show (n : ℝ) * ω + Real.pi + eps * (Yseq eps heps a n + (exactCorrSeq eps heps a).1 n) =
    ((n : ℝ) * ω + eps * (Yseq eps heps a n + (exactCorrSeq eps heps a).1 n)) + Real.pi by ring,
    Real.cos_add_pi]; ring

private lemma schrodOp_symm_tsum {q : ℤ → ℝ} {M : ℝ} (hq : ∀ n, |q n| ≤ M) (u v : L2Z) :
    (∑' n : ℤ, u n * schrodOp q v n) = ∑' n : ℤ, v n * schrodOp q u n := by
  have hs_uv : Summable (fun n : ℤ => u n * v n) := by
    have := lp.summable_inner (𝕜 := ℝ) u v; simpa [RCLike.inner_apply, mul_comm] using this
  have hs_q : Summable (fun n : ℤ => q n * (u n * v n)) :=
    Summable.of_norm_bounded (hs_uv.abs.mul_left M) fun n => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hq n) (abs_nonneg _)
  have hs_shift : ∀ (x y : L2Z) (k : ℤ), Summable (fun n : ℤ => x n * y (n + k)) := fun x y k => by
    have h := (summable_sq_L2Z x).add ((summable_sq_L2Z y).comp_injective (i := fun n : ℤ => n + k) fun _ _ h => by dsimp at h; omega)
    refine Summable.of_norm_bounded h fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]; dsimp; nlinarith [sq_nonneg (|x n| - |y (n + k)|), sq_abs (x n), sq_abs (y (n + k))]
  have hs_p := hs_shift u v 1; have hs_m : Summable (fun n : ℤ => u n * v (n - 1)) := by simpa [sub_eq_add_neg] using hs_shift u v (-1)
  have hs_p' := hs_shift v u 1; have hs_m' : Summable (fun n : ℤ => v n * u (n - 1)) := by simpa [sub_eq_add_neg] using hs_shift v u (-1)
  have hsh1 : (∑' n : ℤ, u n * v (n + 1)) = ∑' n : ℤ, v n * u (n - 1) := by
    simpa [sub_add_cancel, mul_comm] using (Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun n => u n * v (n + 1))).symm
  have hsh2 : (∑' n : ℤ, u n * v (n - 1)) = ∑' n : ℤ, v n * u (n + 1) := by
    simpa [add_sub_cancel_right, mul_comm] using (Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n => u n * v (n - 1))).symm
  have hrew : ∀ (x y : L2Z) (hxy : Summable fun n : ℤ => x n * y n) (hxp : Summable fun n : ℤ => x n * y (n + 1))
      (hxm : Summable fun n : ℤ => x n * y (n - 1)) (hxq : Summable fun n : ℤ => q n * (x n * y n)),
      (∑' n : ℤ, x n * schrodOp q y n) =
        2 * (∑' n : ℤ, x n * y n) - (∑' n : ℤ, x n * y (n + 1)) - (∑' n : ℤ, x n * y (n - 1)) + ∑' n : ℤ, q n * (x n * y n) :=
    fun x y hxy hxp hxm hxq => by
      have heq : (fun n => x n * schrodOp q y n) = fun n => ((2 * (x n * y n) - x n * y (n + 1)) - x n * y (n - 1)) + q n * (x n * y n) :=
        funext fun n => by unfold schrodOp Δseq; ring
      rw [heq, Summable.tsum_add (((hxy.mul_left 2).sub hxp).sub hxm) hxq, Summable.tsum_sub ((hxy.mul_left 2).sub hxp) hxm,
        Summable.tsum_sub (hxy.mul_left 2) hxp, tsum_mul_left]
  have hs_vu : Summable (fun n : ℤ => v n * u n) := hs_uv.congr fun n => mul_comm _ _
  have hs_qv : Summable (fun n : ℤ => q n * (v n * u n)) := hs_q.congr fun n => by ring
  rw [hrew u v hs_uv hs_p hs_m hs_q, hrew v u hs_vu hs_p' hs_m' hs_qv, hsh1, hsh2]
  have h1 : (∑' n : ℤ, v n * u n) = ∑' n : ℤ, u n * v n := tsum_congr fun n => mul_comm _ _
  have h2 : (∑' n : ℤ, q n * (v n * u n)) = ∑' n : ℤ, q n * (u n * v n) := tsum_congr fun n => by ring
  rw [h1, h2]; ring

private lemma build_exact_tangents_aux {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {a : ℝ} (ha0 : 0 < a) (W : L2Z0)
    (hY0 : Yseq eps heps a 0 = 0)
    (hY'_even : ∀ n : ℤ, Y'seq eps heps a (-n) = Y'seq eps heps a n)
    (hY'_sum : Summable fun n : ℤ => Y'seq eps heps a n ^ 2)
    (hY'0_pos : 0 < Y'seq eps heps a 0)
    (hW_even : ∀ n : ℤ, W.1 (-n) = W.1 n)
    (hV_eq : ∀ n : ℤ, n ≠ 0 → schrodOp (exactPot eps heps a) (fun m => Y'seq eps heps a m + W.1 m) n = 0)
    (hstep : ∀ n : ℤ, exactOrb eps heps a (n + 1) = radianStep (2 * a ^ ((2 : ℝ) / 3)) (exactOrb eps heps a n))
    (hX0 : (exactOrb eps heps a 0).1 = Real.pi) :
    let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
    let V : ℤ → ℝ := fun n => Y'seq eps heps a n + W.1 n
    ∃ v_pos v_neg : ℤ → ℝ × ℝ,
      (∀ n : ℤ, v_pos (n + 1) = matApp2 (radianDerivMat K_a (exactOrb eps heps a n)) (v_pos n)) ∧
      (∀ n : ℤ, v_neg (n + 1) = matApp2 (radianDerivMat K_a (exactOrb eps heps a n)) (v_neg n)) ∧
      (v_pos 0).1 = Y'seq eps heps a 0 ∧
      (v_pos 0).1 ≠ 0 ∧ (v_neg 0).1 ≠ 0 ∧
      Tendsto (fun n : ℕ => norm2 (v_pos (n : ℤ))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => norm2 (v_neg (-(n : ℤ)))) atTop (𝓝 0) ∧
      -((v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1) * (Y'seq eps heps a 0) ^ 2 =
        V 0 * schrodOp (exactPot eps heps a) V 0 := by
  intro K_a V
  have hKa_pos : 0 < K_a := by dsimp [K_a]; positivity
  let q' := exactPot eps heps a
  let Y'_vec : L2Z := mkL2Z (Y'seq eps heps a) hY'_sum
  have hV0 : V 0 = Y'seq eps heps a 0 := by dsimp [V]; rw [W.2, add_zero]
  have hV_even : ∀ n : ℤ, V (-n) = V n := fun n => by dsimp [V]; rw [hY'_even n, hW_even n]
  let v_pos : ℤ → ℝ × ℝ := fun n =>
    if 1 ≤ n then (V n, V n - V (n - 1)) else bwdTangent K_a (exactOrb eps heps a) (V 1, V 1 - V 0) (1 - n).toNat
  have hv_pos_step : ∀ n : ℤ, v_pos (n + 1) = matApp2 (radianDerivMat K_a (exactOrb eps heps a n)) (v_pos n) := fun n => by
    by_cases hn : 1 ≤ n
    · have hnp : 1 ≤ n + 1 := by omega
      dsimp only [v_pos]; simp only [hn, hnp, ↓reduceIte]
      have hVΔ : Δseq V n = K_a * Real.cos (exactOrb eps heps a n).1 * V n := by
        have h0 := hV_eq n (by omega); unfold schrodOp at h0
        have hqp : q' n = K_a * Real.cos (exactOrb eps heps a n).1 := exactPot_eq_K_cos_orb heps a n
        dsimp only [V, q', K_a] at h0 hqp ⊢; rw [hqp] at h0; linarith
      unfold radianDerivMat stepMat matApp2; unfold Δseq at hVΔ
      ext
      · dsimp; linarith
      · dsimp; simp only [add_sub_cancel_right]; linarith
    · have hle : n ≤ 0 := by omega
      have htoNat : (1 - n).toNat = (1 - (n + 1)).toNat + 1 := by omega
      have hv_prev : v_pos n = matApp2 (stepMatInv (K_a * Real.cos (exactOrb eps heps a n).1)) (v_pos (n + 1)) := by
        have hcast : 1 - (((1 - (n + 1)).toNat + 1 : ℕ) : ℤ) = n := by omega
        dsimp only [v_pos]; simp only [hn, ↓reduceIte, htoNat, bwdTangent, hcast]
        by_cases hnp : 1 ≤ n + 1
        · have hn0 : n = 0 := by omega
          subst hn0; simp [bwdTangent]
        · simp only [hnp, ↓reduceIte]
      rw [hv_prev, matApp2_mul]; unfold radianDerivMat; rw [stepMat_mul_stepMatInv, matApp2_one]
  have hv_pos_0 : v_pos 0 = (V 0, V 1 - V 0 + K_a * V 0) := by
    dsimp only [v_pos]; simp only [show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte, show (1 - (0 : ℤ)).toNat = 1 by decide, bwdTangent]
    rw [show 1 - ((1 : ℕ) : ℤ) = 0 by norm_num, hX0, Real.cos_pi]
    unfold stepMatInv matApp2; ext <;> dsimp <;> ring
  obtain ⟨hv_neg_step, hv_neg_fst, hslope_eq⟩ :=
    reflectedTangent_is_solution_and_slope K_a (exactOrb eps heps a) v_pos hstep hX0 hv_pos_step
  let v_neg : ℤ → ℝ × ℝ := fun n => matApp2 (revDerivMat K_a (exactOrb eps heps a (-n))) (v_pos (-n))
  have hv_pos_fst0 : (v_pos 0).1 = Y'seq eps heps a 0 := by rw [hv_pos_0, hV0]
  have hv_pos_ne0 : (v_pos 0).1 ≠ 0 := by rw [hv_pos_fst0]; exact hY'0_pos.ne'
  have hv_neg_ne0 : (v_neg 0).1 ≠ 0 := by rw [hv_neg_fst]; exact neg_ne_zero.mpr hv_pos_ne0
  have hV_to0 : Tendsto (fun n : ℕ => V (n : ℤ)) atTop (𝓝 0) := by
    have hV_sum : Summable (fun n : ℤ => (V n) ^ 2) := (summable_sq_L2Z (Y'_vec + W.1)).congr fun _ => rfl
    have hnat : Summable (fun n : ℕ => (V (n : ℤ)) ^ 2) :=
      hV_sum.comp_injective (i := fun n : ℕ => (n : ℤ)) fun _ _ h => Int.ofNat.inj h
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hnat.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hrt
    exact squeeze_zero_norm (fun n => by dsimp; rw [Real.sqrt_sq_eq_abs]) hrt
  have hv_pos_to0 : Tendsto (fun n : ℕ => norm2 (v_pos (n : ℤ))) atTop (𝓝 0) := by
    have hprev : Tendsto (fun n : ℕ => V ((n : ℤ) - 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hV_to0 ⊢; intro δ hδ
      obtain ⟨N, hN⟩ := hV_to0 δ hδ
      refine ⟨N + 1, fun n hn => ?_⟩
      have heq : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
      rw [heq]; exact hN (n - 1) (by omega)
    have hbd := (hV_to0.abs.add (hV_to0.sub hprev).abs)
    rw [abs_zero, sub_self, abs_zero, add_zero] at hbd
    refine squeeze_zero' (Eventually.of_forall fun n => by unfold norm2; positivity) ?_ hbd
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℤ) ≤ (n : ℤ) := by omega
    dsimp only [v_pos]; simp only [h1, ↓reduceIte]
    unfold norm2
    have hsq : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ (|x| + |y|) ^ 2 := fun x y => by
      rw [add_sq, sq_abs, sq_abs]; nlinarith [abs_nonneg x, abs_nonneg y]
    exact (Real.sqrt_le_sqrt (hsq _ _)).trans_eq (Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hv_neg_to0 : Tendsto (fun n : ℕ => norm2 (v_neg (-(n : ℤ)))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by unfold norm2; positivity)
      (Eventually.of_forall fun n => ?_) (by simpa [mul_zero] using hv_pos_to0.const_mul (2 + 2 * K_a))
    dsimp only [v_neg]; rw [neg_neg]; unfold revDerivMat matApp2 norm2
    set u := v_pos (n : ℤ); set c := K_a * Real.cos (exactOrb eps heps a (n : ℤ)).1
    have hc_le : |c| ≤ K_a := by dsimp [c]; rw [abs_mul, abs_of_pos hKa_pos]; exact mul_le_of_le_one_right hKa_pos.le (Real.abs_cos_le_one _)
    have hsq : (-1 * u.1 + 0 * u.2) ^ 2 + (c * u.1 + 1 * u.2) ^ 2 ≤ (2 + 2 * K_a) ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by
      have h1 : (c * u.1 + u.2) ^ 2 ≤ 2 * (c ^ 2 * u.1 ^ 2 + u.2 ^ 2) := by nlinarith [sq_nonneg (c * u.1 - u.2)]
      have hc2 : c ^ 2 ≤ K_a ^ 2 := by rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hc_le 2
      have hc2u : c ^ 2 * u.1 ^ 2 ≤ K_a ^ 2 * u.1 ^ 2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg u.1)
      nlinarith [sq_nonneg u.1, sq_nonneg u.2, hKa_pos, h1, hc2u]
    calc Real.sqrt ((-1 * u.1 + 0 * u.2) ^ 2 + (c * u.1 + 1 * u.2) ^ 2)
        ≤ Real.sqrt ((2 + 2 * K_a) ^ 2 * (u.1 ^ 2 + u.2 ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = (2 + 2 * K_a) * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hquad_sl : -((v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1) * (Y'seq eps heps a 0) ^ 2 =
      V 0 * schrodOp q' V 0 := by
    have h1 := hslope_eq hv_pos_ne0
    rw [h1, hv_pos_0, ← hV0]
    have hq'0 : q' 0 = -K_a := by
      dsimp [q', exactPot]; rw [Int.cast_zero, mul_zero, zero_mul, hY0, (exactCorrSeq eps heps a).2, add_zero, add_zero, Real.cos_zero]; ring
    have hV_m1 : V (-1) = V 1 := hV_even 1
    have hV0_ne : V 0 ≠ 0 := by rw [hV0]; exact hY'0_pos.ne'
    unfold schrodOp Δseq; rw [hq'0, zero_add, zero_sub, hV_m1]
    field_simp [hV0_ne]; ring
  exact ⟨v_pos, v_neg, hv_pos_step, hv_neg_step, hv_pos_fst0, hv_pos_ne0, hv_neg_ne0, hv_pos_to0, hv_neg_to0, hquad_sl⟩

private lemma eq13_quad_error_aux {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {a C_10 C_orb C_f' : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hC10_1 : 1 ≤ C_10) (hCorb1 : 1 ≤ C_orb)
    (hCf'_nn : 0 ≤ C_f')
    (W f' : L2Z0)
    (hf'_apply : ∀ n : ℤ, f'.1 n = if n = 0 then 0 else -schrodOp (exactPot eps heps a) (Y'seq eps heps a) n)
    (hf'_norm : ‖f'‖ ≤ C_f' / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * (Real.pi / (2 * a))))
    (hW_norm : ‖W‖ ≤ 4 * C_f' / a ^ ((7 : ℝ) / 3) * Real.exp (-T_r01 * (Real.pi / (2 * a))))
    (hV_eq : ∀ n : ℤ, n ≠ 0 → schrodOp (exactPot eps heps a) (fun m => Y'seq eps heps a m + W.1 m) n = 0)
    (hd_norm : ‖exactCorrSeq eps heps a‖ ≤ C_orb / a ^ 2 * Real.exp (-T_r01 * (Real.pi / (2 * a))))
    (hd_eq : ∀ n : ℤ, Δseq (fun m => Yseq eps heps a m + (exactCorrSeq eps heps a).1 m) n =
      -(2 * a ^ ((2 : ℝ) / 3)) * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n))
    (hE_sum : Summable fun n : ℤ => Eseq eps heps a n ^ 2)
    (hE'_sum : Summable fun n : ℤ => E'seq eps heps a n ^ 2)
    (hE''_sum : Summable fun n : ℤ => E''seq eps heps a n ^ 2)
    (hE''_sq : ∑' n : ℤ, E''seq eps heps a n ^ 2 ≤ C_10 * Real.exp (-2 * T_r01 * (Real.pi / (2 * a))))
    (hY'_sum : Summable fun n : ℤ => Y'seq eps heps a n ^ 2)
    (hY''_sum : Summable fun n : ℤ => Y''seq eps heps a n ^ 2)
    (hY''_sq : ∑' n : ℤ, Y''seq eps heps a n ^ 2 ≤ C_10)
    (hY'_inf : ∀ n : ℤ, |Y'seq eps heps a n| ≤ C_10 * a)
    (hY''0 : Y''seq eps heps a 0 = 0) (hE0 : Eseq eps heps a 0 = 0) (hE''0 : E''seq eps heps a 0 = 0)
    (hE_eq : ∀ n : ℤ, Eseq eps heps a n = -(2 * a ^ ((2 : ℝ) / 3)) * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) - Δseq (Yseq eps heps a) n)
    (hE'_eq : ∀ n : ℤ, E'seq eps heps a n = -(2 * a ^ ((2 : ℝ) / 3)) * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Y'seq eps heps a n - Δseq (Y'seq eps heps a) n)
    (hE''_eq : ∀ n : ℤ, E''seq eps heps a n = -(2 * a ^ ((2 : ℝ) / 3)) * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Y''seq eps heps a n +
      (2 * a ^ ((2 : ℝ) / 3)) * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) * (Y'seq eps heps a n) ^ 2 - Δseq (Y''seq eps heps a) n) :
    let V : ℤ → ℝ := fun n => Y'seq eps heps a n + W.1 n
    let η : ℝ := Real.pi / (2 * a)
    |V 0 * schrodOp (exactPot eps heps a) V 0 - melnikovJ eps heps a| ≤
      (4 * C_f' ^ 2 + 2 * C_10 ^ 2 * C_orb ^ 2 + Real.sqrt C_10 * C_orb + 2 * Real.sqrt C_10 * C_orb ^ 2) /
        a ^ 4 * Real.exp (-2 * T_r01 * η) := by
  intro V η
  let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  let q' := exactPot eps heps a
  have hKa_pos : 0 < K_a := by dsimp [K_a]; positivity
  have hKa_le2 : K_a ≤ 2 := by
    have := Real.rpow_le_one ha0.le ha1 (by norm_num : (0 : ℝ) ≤ 2 / 3); dsimp [K_a]; linarith
  have hq'_bd : ∀ n : ℤ, |q' n| ≤ K_a := fun n => by
    dsimp [q', exactPot]; rw [abs_mul, abs_neg, abs_of_pos hKa_pos]
    exact mul_le_of_le_one_right hKa_pos.le (Real.abs_cos_le_one _)
  let Y'_vec : L2Z := mkL2Z (Y'seq eps heps a) hY'_sum
  have hLY'_eq : ∀ n : ℤ, schrodOp q' (Y'seq eps heps a) n =
      E'seq eps heps a n + (q' n - LYPct eps heps a n) * Y'seq eps heps a n := fun n => by
    have hE'n := hE'_eq n; unfold schrodOp LYPct; linarith
  have hsum_V : V 0 * schrodOp q' V 0 = ∑' n : ℤ, V n * schrodOp q' V n :=
    (tsum_eq_single (0 : ℤ) (f := fun n => V n * schrodOp q' V n) fun n hn => by rw [hV_eq n hn, mul_zero]).symm
  have hV_split : (∑' n : ℤ, V n * schrodOp q' V n) =
      (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' (Y'seq eps heps a) n) +
      (∑' n : ℤ, W.1 n * schrodOp q' (Y'seq eps heps a) n) := by
    have hWV0 : (∑' n : ℤ, W.1 n * schrodOp q' V n) = 0 := by
      have hz : ∀ n : ℤ, W.1 n * schrodOp q' V n = 0 := fun n => by
        by_cases h0 : n = 0
        · subst h0; rw [W.2, zero_mul]
        · rw [hV_eq n h0, mul_zero]
      rw [tsum_congr hz, tsum_zero]
    have hY'W : (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' W.1 n) =
        ∑' n : ℤ, W.1 n * schrodOp q' (Y'seq eps heps a) n :=
      schrodOp_symm_tsum hq'_bd Y'_vec W.1
    have hs_Y'V : Summable (fun n : ℤ => Y'seq eps heps a n * schrodOp q' V n) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by rw [hV_eq n (Finset.notMem_singleton.mp hn), mul_zero]
    have hs_WV : Summable (fun n : ℤ => W.1 n * schrodOp q' V n) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by rw [hV_eq n (Finset.notMem_singleton.mp hn), mul_zero]
    have hs_Y'Y' : Summable (fun n : ℤ => Y'seq eps heps a n * schrodOp q' (Y'seq eps heps a) n) :=
      (lp.summable_inner (𝕜 := ℝ) Y'_vec (mkL2Z (schrodOp q' (Y'seq eps heps a)) (summable_schrodOp_sq hq'_bd Y'_vec))).congr
        fun n => by simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _
    have hs_Y'W : Summable (fun n : ℤ => Y'seq eps heps a n * schrodOp q' W.1 n) :=
      (lp.summable_inner (𝕜 := ℝ) Y'_vec (mkL2Z (schrodOp q' W.1) (summable_schrodOp_sq hq'_bd W.1))).congr
        fun n => by simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _
    have hsplit1 : (∑' n : ℤ, V n * schrodOp q' V n) =
        (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' V n) + (∑' n : ℤ, W.1 n * schrodOp q' V n) := by
      rw [← hs_Y'V.tsum_add hs_WV]; refine tsum_congr fun n => by dsimp [V]; ring
    have hsplit2 : (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' V n) =
        (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' (Y'seq eps heps a) n) +
        (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' W.1 n) := by
      rw [← hs_Y'Y'.tsum_add hs_Y'W]; refine tsum_congr fun n => ?_; unfold schrodOp Δseq; dsimp [V]; ring
    rw [hsplit1, hWV0, add_zero, hsplit2, hY'W]
  have hterm_W : |∑' n : ℤ, W.1 n * schrodOp q' (Y'seq eps heps a) n| ≤
      (4 * C_f' ^ 2) / a ^ 4 * Real.exp (-2 * T_r01 * η) := by
    have heq : (∑' n : ℤ, W.1 n * schrodOp q' (Y'seq eps heps a) n) = -⟪W, f'⟫ := by
      change _ = -⟪W.1, f'.1⟫; rw [inner_L2Z, ← tsum_neg]
      refine tsum_congr fun n => ?_
      rw [hf'_apply n]
      by_cases h0 : n = 0
      · subst h0; simp only [↓reduceIte, mul_zero, neg_zero]; rw [W.2, zero_mul]
      · simp only [h0, ↓reduceIte, mul_neg, neg_neg]; rfl
    rw [heq, abs_neg]
    have hcs : |⟪W, f'⟫| ≤ ‖W‖ * ‖f'‖ := abs_real_inner_le_norm W f'
    have hmul : ‖W‖ * ‖f'‖ ≤ (4 * C_f' ^ 2) / a ^ ((8 : ℝ) / 3) * Real.exp (-2 * T_r01 * η) := by
      have ha83 : a ^ ((7 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) = a ^ ((8 : ℝ) / 3) := by rw [← Real.rpow_add ha0]; norm_num
      have hexp2 : Real.exp (-T_r01 * η) * Real.exp (-T_r01 * η) = Real.exp (-2 * T_r01 * η) := by rw [← Real.exp_add]; congr 1; ring
      calc ‖W‖ * ‖f'‖ ≤ (4 * C_f' / a ^ ((7 : ℝ) / 3) * Real.exp (-T_r01 * η)) * (C_f' / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η)) :=
            mul_le_mul hW_norm hf'_norm (norm_nonneg _) (by positivity)
        _ = (4 * C_f' ^ 2) / (a ^ ((7 : ℝ) / 3) * a ^ ((1 : ℝ) / 3)) * (Real.exp (-T_r01 * η) * Real.exp (-T_r01 * η)) := by ring
        _ = (4 * C_f' ^ 2) / a ^ ((8 : ℝ) / 3) * Real.exp (-2 * T_r01 * η) := by rw [ha83, hexp2]
    have ha4_83 : a ^ 4 ≤ a ^ ((8 : ℝ) / 3) := by rw [← Real.rpow_natCast a 4]; exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
    exact (hcs.trans hmul).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ha4_83) (Real.exp_pos _).le)
  let R_cos : ℤ → ℝ := fun n =>
    (-K_a * (Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n) -
      Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) +
      Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) * (exactCorrSeq eps heps a).1 n)) * (Y'seq eps heps a n) ^ 2
  have hRcos_sum_bd : Summable R_cos ∧ |∑' n : ℤ, R_cos n| ≤ (2 * C_10 ^ 2 * C_orb ^ 2) / a ^ 4 * Real.exp (-2 * T_r01 * η) := by
    have hpt : ∀ n : ℤ, ‖R_cos n‖ ≤ (K_a * (C_10 * a) ^ 2) * ((exactCorrSeq eps heps a).1 n) ^ 2 := fun n => by
      rw [Real.norm_eq_abs]; dsimp [R_cos]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hKa_pos, abs_of_nonneg (sq_nonneg (Y'seq eps heps a n))]
      have h1 := cos_taylor1_abs_le (eps * (n : ℝ) * ω + Yseq eps heps a n) ((exactCorrSeq eps heps a).1 n)
      have h2 : (Y'seq eps heps a n) ^ 2 ≤ (C_10 * a) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY'_inf n) 2
      calc K_a * |Real.cos _ - Real.cos _ + Real.sin _ * _| * (Y'seq eps heps a n) ^ 2
          ≤ K_a * ((exactCorrSeq eps heps a).1 n) ^ 2 * (C_10 * a) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hKa_pos.le) h2 (sq_nonneg _) (by positivity)
        _ = (K_a * (C_10 * a) ^ 2) * ((exactCorrSeq eps heps a).1 n) ^ 2 := by ring
    have hrhs := (summable_sq_L2Z (exactCorrSeq eps heps a).1).mul_left (K_a * (C_10 * a) ^ 2)
    have hs := Summable.of_norm_bounded hrhs hpt
    refine ⟨hs, ?_⟩
    have hbd : |∑' n : ℤ, R_cos n| ≤ (K_a * (C_10 * a) ^ 2) * ‖exactCorrSeq eps heps a‖ ^ 2 := by
      change _ ≤ (K_a * (C_10 * a) ^ 2) * ‖(exactCorrSeq eps heps a).1‖ ^ 2
      rw [norm_sq_L2Z, ← tsum_mul_left, ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hpt hrhs)
    have hdn2 : ‖exactCorrSeq eps heps a‖ ^ 2 ≤ C_orb ^ 2 / a ^ 4 * Real.exp (-2 * T_r01 * η) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hd_norm 2
      rw [mul_pow, div_pow, ← Real.exp_natCast_mul, show (2 : ℕ) * (-T_r01 * η) = -2 * T_r01 * η by ring] at h1
      simpa [show (a ^ 2) ^ 2 = a ^ 4 by ring] using h1
    have hKa_a2 : K_a * (C_10 * a) ^ 2 ≤ 2 * C_10 ^ 2 := by
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      calc K_a * (C_10 * a) ^ 2 = K_a * a ^ 2 * C_10 ^ 2 := by ring
        _ ≤ 2 * 1 * C_10 ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul hKa_le2 ha2 (sq_nonneg a) (by norm_num)) (sq_nonneg C_10)
        _ = 2 * C_10 ^ 2 := by ring
    calc |∑' n : ℤ, R_cos n| ≤ (K_a * (C_10 * a) ^ 2) * (C_orb ^ 2 / a ^ 4 * Real.exp (-2 * T_r01 * η)) :=
          hbd.trans (mul_le_mul_of_nonneg_left hdn2 (by positivity))
      _ ≤ (2 * C_10 ^ 2) * (C_orb ^ 2 / a ^ 4 * Real.exp (-2 * T_r01 * η)) :=
          mul_le_mul_of_nonneg_right hKa_a2 (by positivity)
      _ = (2 * C_10 ^ 2 * C_orb ^ 2) / a ^ 4 * Real.exp (-2 * T_r01 * η) := by ring
  let Y''_0 : L2Z0 := ⟨mkL2Z (Y''seq eps heps a) hY''_sum, hY''0⟩
  let E''_0 : L2Z0 := ⟨mkL2Z (E''seq eps heps a) hE''_sum, hE''0⟩
  let E_0 : L2Z0 := ⟨mkL2Z (Eseq eps heps a) hE_sum, hE0⟩
  have hY''_n : ‖Y''_0‖ ≤ Real.sqrt C_10 := by
    have hsq : ‖Y''_0‖ ^ 2 ≤ (Real.sqrt C_10) ^ 2 := by
      change ‖Y''_0.1‖ ^ 2 ≤ _; rw [norm_sq_L2Z, Real.sq_sqrt (by linarith)]; exact hY''_sq
    nlinarith [norm_nonneg Y''_0, Real.sqrt_nonneg C_10]
  have hE''_n : ‖E''_0‖ ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) := by
    have hsq : ‖E''_0‖ ^ 2 ≤ (Real.sqrt C_10 * Real.exp (-T_r01 * η)) ^ 2 := by
      change ‖E''_0.1‖ ^ 2 ≤ _; rw [norm_sq_L2Z, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_natCast_mul]
      rw [show (2 : ℕ) * (-T_r01 * η) = -2 * T_r01 * (Real.pi / (2 * a)) by dsimp [η]; ring]
      exact hE''_sq
    nlinarith [norm_nonneg E''_0, show 0 ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) by positivity]
  have hLY_d_eq : ∀ n : ℤ, n ≠ 0 →
      schrodOp (LYPct eps heps a) (exactCorrSeq eps heps a).1 n =
        -Eseq eps heps a n + (sinRemVec eps heps a (exactCorrSeq eps heps a)).1 n := fun n hn => by
    have hEn := hE_eq n
    have hdn := hd_eq n
    change _ = -Eseq eps heps a n + (if n = 0 then (0 : ℝ) else
      (2 * a ^ ((2 : ℝ) / 3)) * (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n) -
        Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
        Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * (exactCorrSeq eps heps a).1 n))
    simp only [hn, ↓reduceIte]
    unfold schrodOp LYPct; unfold Δseq at hEn hdn ⊢; dsimp only at hEn hdn ⊢; linear_combination hEn - hdn
  have hT_LY_symm : ⟪Y''_0, schrodDirichlet (LYPct eps heps a) hKa_pos.le (LYPct_bound heps ha0) (exactCorrSeq eps heps a)⟫ =
      ⟪schrodDirichlet (LYPct eps heps a) hKa_pos.le (LYPct_bound heps ha0) Y''_0, exactCorrSeq eps heps a⟫ :=
    schrodDirichlet_symm _ hKa_pos.le (LYPct_bound heps ha0) Y''_0 (exactCorrSeq eps heps a)
  have hY'_J_eq : (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' (Y'seq eps heps a) n) - melnikovJ eps heps a =
      (∑' n : ℤ, R_cos n) + ⟪E''_0, exactCorrSeq eps heps a⟫ - ⟪Y''_0, sinRemVec eps heps a (exactCorrSeq eps heps a)⟫ := by
    have hL1 : ⟪Y''_0, schrodDirichlet (LYPct eps heps a) hKa_pos.le (LYPct_bound heps ha0) (exactCorrSeq eps heps a)⟫ =
        -⟪Y''_0, E_0⟫ + ⟪Y''_0, sinRemVec eps heps a (exactCorrSeq eps heps a)⟫ := by
      have hvec : schrodDirichlet (LYPct eps heps a) hKa_pos.le (LYPct_bound heps ha0) (exactCorrSeq eps heps a) =
          -E_0 + sinRemVec eps heps a (exactCorrSeq eps heps a) := by
        apply Subtype.ext; ext n
        rw [schrodDirichlet_apply]
        change (if n = 0 then (0 : ℝ) else schrodOp (LYPct eps heps a) (exactCorrSeq eps heps a).1 n) =
          -(E_0.1 n) + (sinRemVec eps heps a (exactCorrSeq eps heps a)).1 n
        by_cases h0 : n = 0
        · subst h0; simp [E_0, hE0, sinRemVec]
        · simp only [h0, ↓reduceIte]; exact hLY_d_eq n h0
      rw [hvec, inner_add_right, inner_neg_right]
    have hR1 : ⟪schrodDirichlet (LYPct eps heps a) hKa_pos.le (LYPct_bound heps ha0) Y''_0, exactCorrSeq eps heps a⟫ =
        ∑' n : ℤ, schrodOp (LYPct eps heps a) (Y''seq eps heps a) n * (exactCorrSeq eps heps a).1 n := by
      rw [real_inner_comm, schrodDirichlet_inner]
      refine tsum_congr fun n => mul_comm _ _
    have hs_Y'E' : Summable (fun n : ℤ => Y'seq eps heps a n * E'seq eps heps a n) := by
      have := lp.summable_inner (𝕜 := ℝ) Y'_vec (mkL2Z (E'seq eps heps a) hE'_sum)
      simpa [Y'_vec, RCLike.inner_apply, mul_comm] using this
    have hs_Y''E : Summable (fun n : ℤ => Y''seq eps heps a n * Eseq eps heps a n) := by
      have := lp.summable_inner (𝕜 := ℝ) Y''_0.1 E_0.1
      simpa [Y''_0, E_0, RCLike.inner_apply, mul_comm] using this
    have hs_E''d : Summable (fun n : ℤ => E''seq eps heps a n * (exactCorrSeq eps heps a).1 n) := by
      have := lp.summable_inner (𝕜 := ℝ) E''_0.1 (exactCorrSeq eps heps a).1
      simpa [E''_0, RCLike.inner_apply, mul_comm] using this
    have hs_LY''d : Summable (fun n : ℤ => schrodOp (LYPct eps heps a) (Y''seq eps heps a) n * (exactCorrSeq eps heps a).1 n) :=
      (lp.summable_inner (𝕜 := ℝ) (mkL2Z (schrodOp (LYPct eps heps a) (Y''seq eps heps a)) (summable_schrodOp_sq (LYPct_bound heps ha0) Y''_0.1)) (exactCorrSeq eps heps a).1).congr
        fun n => by simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _
    have hpt_id : ∀ n : ℤ, Y'seq eps heps a n * schrodOp q' (Y'seq eps heps a) n =
        Y'seq eps heps a n * E'seq eps heps a n + R_cos n +
        E''seq eps heps a n * (exactCorrSeq eps heps a).1 n -
        schrodOp (LYPct eps heps a) (Y''seq eps heps a) n * (exactCorrSeq eps heps a).1 n := fun n => by
      have hE''n := hE''_eq n
      rw [hLY'_eq n]; dsimp [R_cos, q', exactPot, LYPct, schrodOp, Δseq, K_a] at hE''n ⊢
      linear_combination -(exactCorrSeq eps heps a).1 n * hE''n
    have htsum_eq : (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' (Y'seq eps heps a) n) =
        (∑' n : ℤ, Y'seq eps heps a n * E'seq eps heps a n) + (∑' n : ℤ, R_cos n) +
        (∑' n : ℤ, E''seq eps heps a n * (exactCorrSeq eps heps a).1 n) -
        (∑' n : ℤ, schrodOp (LYPct eps heps a) (Y''seq eps heps a) n * (exactCorrSeq eps heps a).1 n) := by
      simp_rw [hpt_id]
      rw [Summable.tsum_sub ((hs_Y'E'.add hRcos_sum_bd.1).add hs_E''d) hs_LY''d,
        Summable.tsum_add (hs_Y'E'.add hRcos_sum_bd.1) hs_E''d,
        Summable.tsum_add hs_Y'E' hRcos_sum_bd.1]
    have hJ_split : melnikovJ eps heps a =
        (∑' n : ℤ, Y'seq eps heps a n * E'seq eps heps a n) + ⟪Y''_0, E_0⟫ := by
      unfold melnikovJ; rw [hs_Y'E'.tsum_add hs_Y''E]; congr 1
      change _ = ⟪Y''_0.1, E_0.1⟫; rw [inner_L2Z]; rfl
    have hE''_in : ⟪E''_0, exactCorrSeq eps heps a⟫ = ∑' n : ℤ, E''seq eps heps a n * (exactCorrSeq eps heps a).1 n := by
      change ⟪E''_0.1, (exactCorrSeq eps heps a).1⟫ = _; rw [inner_L2Z]; rfl
    linarith [htsum_eq, hJ_split, hE''_in, hT_LY_symm, hL1, hR1]
  have hE''d_bd : |⟪E''_0, exactCorrSeq eps heps a⟫| ≤ (Real.sqrt C_10 * C_orb) / a ^ 4 * Real.exp (-2 * T_r01 * η) := by
    have h1 := (abs_real_inner_le_norm E''_0 (exactCorrSeq eps heps a)).trans
      (mul_le_mul hE''_n hd_norm (norm_nonneg _) (by positivity))
    have hexp2 : Real.exp (-T_r01 * η) * Real.exp (-T_r01 * η) = Real.exp (-2 * T_r01 * η) := by rw [← Real.exp_add]; congr 1; ring
    have ha42 : a ^ 4 ≤ a ^ 2 := by
      have h2 : a ^ 2 ≤ 1 := by nlinarith
      calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
        _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg a)
        _ = a ^ 2 := one_mul _
    have h1' : |⟪E''_0, exactCorrSeq eps heps a⟫| ≤ (Real.sqrt C_10 * C_orb) / a ^ 2 * Real.exp (-2 * T_r01 * η) := by
      calc _ ≤ (Real.sqrt C_10 * Real.exp (-T_r01 * η)) * (C_orb / a ^ 2 * Real.exp (-T_r01 * η)) := h1
        _ = (Real.sqrt C_10 * C_orb) / a ^ 2 * (Real.exp (-T_r01 * η) * Real.exp (-T_r01 * η)) := by ring
        _ = (Real.sqrt C_10 * C_orb) / a ^ 2 * Real.exp (-2 * T_r01 * η) := by rw [hexp2]
    exact h1'.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ha42) (Real.exp_pos _).le)
  have hY''sr_bd : |⟪Y''_0, sinRemVec eps heps a (exactCorrSeq eps heps a)⟫| ≤
      (2 * Real.sqrt C_10 * C_orb ^ 2) / a ^ 4 * Real.exp (-2 * T_r01 * η) := by
    have hsr := (sinRemVec_bounds heps ha0 (exactCorrSeq eps heps a) (exactCorrSeq eps heps a) (exactCorrSeq eps heps a)).1
    have hdn2 : ‖exactCorrSeq eps heps a‖ ^ 2 ≤ C_orb ^ 2 / a ^ 4 * Real.exp (-2 * T_r01 * η) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hd_norm 2
      rw [mul_pow, div_pow, ← Real.exp_natCast_mul, show (2 : ℕ) * (-T_r01 * η) = -2 * T_r01 * η by ring] at h1
      simpa [show (a ^ 2) ^ 2 = a ^ 4 by ring] using h1
    have h1 := (abs_real_inner_le_norm Y''_0 _).trans
      (mul_le_mul hY''_n (hsr.trans (mul_le_mul hKa_le2 hdn2 (sq_nonneg _) (by norm_num))) (norm_nonneg _) (Real.sqrt_nonneg _))
    exact h1.trans_eq (by ring)
  rw [hsum_V, hV_split]
  have hdecomp : (∑' n : ℤ, Y'seq eps heps a n * schrodOp q' (Y'seq eps heps a) n) +
      (∑' n : ℤ, W.1 n * schrodOp q' (Y'seq eps heps a) n) - melnikovJ eps heps a =
      ((∑' n : ℤ, R_cos n) + ⟪E''_0, exactCorrSeq eps heps a⟫ - ⟪Y''_0, sinRemVec eps heps a (exactCorrSeq eps heps a)⟫) +
      (∑' n : ℤ, W.1 n * schrodOp q' (Y'seq eps heps a) n) := by linarith [hY'_J_eq]
  rw [hdecomp]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
  calc _ ≤ (2 * C_10 ^ 2 * C_orb ^ 2) / a ^ 4 * Real.exp (-2 * T_r01 * η) +
        (Real.sqrt C_10 * C_orb) / a ^ 4 * Real.exp (-2 * T_r01 * η) +
        (2 * Real.sqrt C_10 * C_orb ^ 2) / a ^ 4 * Real.exp (-2 * T_r01 * η) +
        (4 * C_f' ^ 2) / a ^ 4 * Real.exp (-2 * T_r01 * η) := by linarith [hRcos_sum_bd.2, hE''d_bd, hY''sr_bd, hterm_W]
    _ = _ := by ring

private lemma exact_tangent_and_eq13 {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ a_t C_13 : ℝ, 0 < a_t ∧ a_t ≤ 1 ∧ 1 ≤ C_13 ∧ ∀ {a : ℝ}, 0 < a → a ≤ a_t →
      let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
      let η : ℝ := Real.pi / (2 * a)
      ∃ v_pos v_neg : ℤ → ℝ × ℝ,
        (∀ n : ℤ, v_pos (n + 1) = matApp2 (radianDerivMat K_a (exactOrb eps heps a n)) (v_pos n)) ∧
        (∀ n : ℤ, v_neg (n + 1) = matApp2 (radianDerivMat K_a (exactOrb eps heps a n)) (v_neg n)) ∧
        (v_pos 0).1 = Y'seq eps heps a 0 ∧
        (v_pos 0).1 ≠ 0 ∧ (v_neg 0).1 ≠ 0 ∧
        Tendsto (fun n : ℕ => norm2 (v_pos (n : ℤ))) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => norm2 (v_neg (-(n : ℤ)))) atTop (𝓝 0) ∧
        let d_sl : ℝ := (v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1
        |-d_sl * (Y'seq eps heps a 0) ^ 2 - melnikovJ eps heps a| ≤ C_13 / a ^ 4 * Real.exp (-2 * T_r01 * η) := by
  obtain ⟨a_c, hac_pos, hac_le1, hLY_all⟩ := LYOp_coercive_and_invertible heps
  obtain ⟨a_0, C_10, ha0_pos, hC10_1, h10_all, hY'0_lim⟩ := sampled_eq10_bounds heps
  obtain ⟨a_orb, C_orb, haorb_pos, haorb_le1, hCorb1, horb_all⟩ := exactOrb_step_profile_and_tail heps
  obtain ⟨b_inv, hbinv_1026, hinv_all⟩ := sampled_real_inv_and_identities heps
  -- Choose `a_1` so `2 * C_orb / a^2 * exp(-T η) ≤ a^2 / 4` and `Y'seq 0 > 0`
  have hY'0_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 1 / 2 < Y'seq eps heps a 0 / (2 * a / 3) :=
    hY'0_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨δ_Y, hδY_pos, hδY⟩ := Metric.mem_nhdsWithin_iff.mp hY'0_ev
  have hpert_ev : ∃ a_p : ℝ, 0 < a_p ∧ ∀ {a : ℝ}, 0 < a → a ≤ a_p →
      2 * C_orb / a ^ 2 * Real.exp (-T_r01 * (Real.pi / (2 * a))) ≤ a ^ 2 / 4 := by
    let c := T_r01 * (Real.pi / 2)
    have hc_pos : 0 < c := mul_pos T_r01_pos (by positivity)
    let a_p := c ^ 5 / (3125 * (8 * C_orb))
    refine ⟨a_p, by dsimp [a_p]; positivity, fun {a} ha0 ha_le => ?_⟩
    have hexp5 : (c / (5 * a)) ^ 5 ≤ Real.exp (c / a) := by
      have h1 : (c / (5 * a)) ^ 5 ≤ (Real.exp (c / (5 * a))) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c / (5 * a))]) 5
      rwa [← Real.exp_natCast_mul, show (5 : ℕ) * (c / (5 * a)) = c / a by push_cast; field_simp [ha0.ne']] at h1
    have hca : a * (3125 * (8 * C_orb)) ≤ c ^ 5 := (le_div_iff₀ (by positivity)).mp ha_le
    have hle : 8 * C_orb ≤ a ^ 4 * Real.exp (c / a) := by
      have h1 : 8 * C_orb ≤ a ^ 4 * (c / (5 * a)) ^ 5 := by
        rw [show a ^ 4 * (c / (5 * a)) ^ 5 = c ^ 5 / (3125 * a) by field_simp [ha0.ne']; ring,
          le_div_iff₀ (by positivity : 0 < 3125 * a)]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp5 (by positivity))
    have heq_e : Real.exp (-T_r01 * (Real.pi / (2 * a))) = (Real.exp (c / a))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp [c]; ring
    rw [heq_e, show 2 * C_orb / a ^ 2 * (Real.exp (c / a))⁻¹ = 2 * C_orb / (a ^ 2 * Real.exp (c / a)) by
        field_simp [ha0.ne', (Real.exp_pos _).ne'], div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨a_p, hap_pos, hap_bd⟩ := hpert_ev
  let a_inv : ℝ := 1 / (2 * (b_inv + 3))
  let a_t : ℝ := min (min (min a_c a_0) (min a_orb a_p)) (min (δ_Y / 2) a_inv)
  have hat_pos : 0 < a_t := lt_min (lt_min (lt_min hac_pos ha0_pos) (lt_min haorb_pos hap_pos))
    (lt_min (by positivity) (by dsimp [a_inv]; positivity))
  have hat_le1 : a_t ≤ 1 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans hac_le1
  let C_f' : ℝ := Real.sqrt C_10 + 2 * C_10 * C_orb
  let C_13 : ℝ := max 1 (4 * C_f' ^ 2 + 2 * C_10 ^ 2 * C_orb ^ 2 + Real.sqrt C_10 * C_orb + 2 * Real.sqrt C_10 * C_orb ^ 2)
  refine ⟨a_t, C_13, hat_pos, hat_le1, le_max_left _ _, fun {a} ha0 ha_le => ?_⟩
  have ha_c : a ≤ a_c := ha_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have ha_0 : a ≤ a_0 := ha_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have ha_orb : a ≤ a_orb := ha_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have ha_p : a ≤ a_p := ha_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have ha_δY : a < δ_Y := lt_of_le_of_lt (ha_le.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
  have ha_inv : a * (b_inv + 3) ≤ 1 / 2 := by
    have h1 : a ≤ 1 / (2 * (b_inv + 3)) := ha_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith : 0 < 2 * (b_inv + 3))] at h1; linarith
  have ha1 : a ≤ 1 := ha_le.trans hat_le1
  let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  let η : ℝ := Real.pi / (2 * a)
  have hKa_pos : 0 < K_a := by dsimp [K_a]; positivity
  have hKa_le2 : K_a ≤ 2 := by
    have := Real.rpow_le_one ha0.le ha1 (by norm_num : (0 : ℝ) ≤ 2 / 3); dsimp [K_a]; linarith
  obtain ⟨hd_norm, hd_odd, _, hstep, hX0, _, _, _, _⟩ := horb_all ha0 ha_orb
  obtain ⟨hE_sum, hE_sq, hE'_sum, hE'_sq, hE''_sum, hE''_sq, hY'_sum, hY'_sq, hY''_sum, hY''_sq, hY'_inf⟩ := h10_all ha0 ha_0
  have hinv_id := (hinv_all ha0 ha_inv).2.2.2
  have hY'0_pos : 0 < Y'seq eps heps a 0 := by
    have hq : 1 / 2 < Y'seq eps heps a 0 / (2 * a / 3) :=
      hδY ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha0]; exact ha_δY, ha0⟩
    have hden : 0 < 2 * a / 3 := by positivity
    have := (lt_div_iff₀ hden).mp hq; linarith
  -- Potential `q'` and perturbed Dirichlet operator `T'`
  let q' := exactPot eps heps a
  have hq'_bd : ∀ n : ℤ, |q' n| ≤ K_a := fun n => by
    dsimp [q', exactPot]; rw [abs_mul, abs_neg, abs_of_pos hKa_pos]
    exact mul_le_of_le_one_right hKa_pos.le (Real.abs_cos_le_one _)
  have hq'_diff : ∀ n : ℤ, |q' n - LYPct eps heps a n| ≤ K_a * |(exactCorrSeq eps heps a).1 n| := fun n => by
    set α := eps * (n : ℝ) * ω + Yseq eps heps a n
    set dn := (exactCorrSeq eps heps a).1 n
    have heq : q' n - LYPct eps heps a n = -K_a * (Real.cos (α + dn) - Real.cos α) := by
      dsimp [q', exactPot, LYPct, α, dn, K_a]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hKa_pos]
    exact mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le (α + dn) α).trans (by rw [add_sub_cancel_left])) hKa_pos.le
  have hq'_small : ∀ n : ℤ, |q' n - LYPct eps heps a n| ≤ a ^ 2 / 4 := fun n => by
    have h1 := (hq'_diff n).trans (mul_le_mul_of_nonneg_left ((abs_apply_le_norm_L2Z _ n).trans hd_norm) hKa_pos.le)
    have h2 : K_a * (C_orb / a ^ 2 * Real.exp (-T_r01 * η)) ≤ 2 * C_orb / a ^ 2 * Real.exp (-T_r01 * η) := by
      calc _ ≤ 2 * (C_orb / a ^ 2 * Real.exp (-T_r01 * η)) :=
            mul_le_mul_of_nonneg_right hKa_le2 (by positivity)
        _ = 2 * C_orb / a ^ 2 * Real.exp (-T_r01 * η) := by ring
    exact (h1.trans h2).trans (hap_bd ha0 ha_p)
  let T' := schrodDirichlet q' hKa_pos.le hq'_bd
  obtain ⟨_, _, hT'_inv_all⟩ := hLY_all ha0 ha_c
  have hT'_inv := hT'_inv_all q' K_a hKa_pos.le hq'_bd hq'_small
  -- Build RHS `f' = -(L' Y')` in `L2Z0` and solve `T' W = f'`
  let Y'_vec : L2Z := mkL2Z (Y'seq eps heps a) hY'_sum
  have hLY'_eq : ∀ n : ℤ, schrodOp q' (Y'seq eps heps a) n =
      E'seq eps heps a n + (q' n - LYPct eps heps a n) * Y'seq eps heps a n := fun n => by
    have hE'n := (hinv_id n).2.2.2.2.2.2.2.1; unfold schrodOp LYPct; linarith
  have hf'_sum : Summable (fun n : ℤ => (if n = 0 then (0 : ℝ) else -schrodOp q' (Y'seq eps heps a) n) ^ 2) := by
    have hdom : Summable (fun n : ℤ => (schrodOp q' (Y'seq eps heps a) n) ^ 2) :=
      (summable_schrodOp_sq hq'_bd Y'_vec).congr fun _ => rfl
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hdom
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte, zero_pow two_ne_zero]; exact sq_nonneg _
    · simp only [h0, ↓reduceIte, neg_sq]; exact le_rfl
  let f'_fn : ℤ → ℝ := fun n => if n = 0 then 0 else -schrodOp q' (Y'seq eps heps a) n
  let f' : L2Z0 := ⟨mkL2Z f'_fn hf'_sum, show f'_fn 0 = 0 by simp [f'_fn]⟩
  have hf'_norm : ‖f'‖ ≤ C_f' / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η) := by
    let E'_v : L2Z := mkL2Z (E'seq eps heps a) hE'_sum
    have hpert_sum : Summable (fun n : ℤ => ((q' n - LYPct eps heps a n) * Y'seq eps heps a n) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        ((summable_sq_L2Z (exactCorrSeq eps heps a).1).mul_left ((K_a * (C_10 * a)) ^ 2))
      have h1 : |(q' n - LYPct eps heps a n) * Y'seq eps heps a n| ≤ (K_a * (C_10 * a)) * |(exactCorrSeq eps heps a).1 n| := by
        rw [abs_mul]
        calc _ ≤ (K_a * |(exactCorrSeq eps heps a).1 n|) * (C_10 * a) :=
              mul_le_mul (hq'_diff n) (hY'_inf n) (abs_nonneg _) (by positivity)
          _ = (K_a * (C_10 * a)) * |(exactCorrSeq eps heps a).1 n| := by ring
      rw [← sq_abs ((q' n - _) * _)]
      calc _ ≤ ((K_a * (C_10 * a)) * |(exactCorrSeq eps heps a).1 n|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (K_a * (C_10 * a)) ^ 2 * ((exactCorrSeq eps heps a).1 n) ^ 2 := by rw [mul_pow, sq_abs]
    let P'_v : L2Z := mkL2Z (fun n => (q' n - LYPct eps heps a n) * Y'seq eps heps a n) hpert_sum
    have hE'_n : ‖E'_v‖ ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) := by
      have hsq : ‖E'_v‖ ^ 2 ≤ (Real.sqrt C_10 * Real.exp (-T_r01 * η)) ^ 2 := by
        rw [norm_sq_L2Z, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_natCast_mul]
        rw [show (2 : ℕ) * (-T_r01 * η) = -2 * T_r01 * (Real.pi / (2 * a)) by dsimp [η]; ring]
        exact hE'_sq
      nlinarith [norm_nonneg E'_v, show 0 ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) by positivity]
    have hP'_n : ‖P'_v‖ ≤ (2 * C_10 * C_orb) / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η) := by
      have hsq : ‖P'_v‖ ^ 2 ≤ ((K_a * (C_10 * a)) * ‖exactCorrSeq eps heps a‖) ^ 2 := by
        rw [norm_sq_L2Z, mul_pow, show ‖exactCorrSeq eps heps a‖ ^ 2 = ‖(exactCorrSeq eps heps a).1‖ ^ 2 from rfl,
          norm_sq_L2Z, ← tsum_mul_left]
        refine (summable_sq_L2Z P'_v).tsum_le_tsum (fun n => ?_) ((summable_sq_L2Z (exactCorrSeq eps heps a).1).mul_left _)
        change ((q' n - LYPct eps heps a n) * Y'seq eps heps a n) ^ 2 ≤ _
        have h1 : |(q' n - LYPct eps heps a n) * Y'seq eps heps a n| ≤ (K_a * (C_10 * a)) * |(exactCorrSeq eps heps a).1 n| := by
          rw [abs_mul]
          calc _ ≤ (K_a * |(exactCorrSeq eps heps a).1 n|) * (C_10 * a) :=
                mul_le_mul (hq'_diff n) (hY'_inf n) (abs_nonneg _) (by positivity)
            _ = (K_a * (C_10 * a)) * |(exactCorrSeq eps heps a).1 n| := by ring
        rw [← sq_abs ((q' n - _) * _)]
        calc _ ≤ ((K_a * (C_10 * a)) * |(exactCorrSeq eps heps a).1 n|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (K_a * (C_10 * a)) ^ 2 * ((exactCorrSeq eps heps a).1 n) ^ 2 := by rw [mul_pow, sq_abs]
      have h1 : ‖P'_v‖ ≤ (K_a * (C_10 * a)) * ‖exactCorrSeq eps heps a‖ := by
        nlinarith [norm_nonneg P'_v, show 0 ≤ (K_a * (C_10 * a)) * ‖exactCorrSeq eps heps a‖ by positivity]
      have hapow : a ^ ((2 : ℝ) / 3) * a / a ^ 2 = (a ^ ((1 : ℝ) / 3))⁻¹ := by
        have hnum : a ^ ((2 : ℝ) / 3) * a = a ^ ((5 : ℝ) / 3) := by
          rw [show a ^ ((2 : ℝ) / 3) * a = a ^ ((2 : ℝ) / 3) * a ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add ha0]; norm_num
        have hden : a ^ 2 = a ^ ((5 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add ha0, show (5 : ℝ) / 3 + 1 / 3 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hnum, hden, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos ha0 _).ne', one_div]
      calc ‖P'_v‖ ≤ (K_a * (C_10 * a)) * (C_orb / a ^ 2 * Real.exp (-T_r01 * η)) :=
            h1.trans (mul_le_mul_of_nonneg_left hd_norm (by positivity))
        _ = (2 * C_10 * C_orb) * (a ^ ((2 : ℝ) / 3) * a / a ^ 2) * Real.exp (-T_r01 * η) := by dsimp [K_a]; ring
        _ = (2 * C_10 * C_orb) / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η) := by rw [hapow, ← div_eq_mul_inv]
    have hf'_le : ‖f'‖ ≤ ‖E'_v + P'_v‖ := by
      have hsq : ‖f'‖ ^ 2 ≤ ‖E'_v + P'_v‖ ^ 2 := by
        change ‖f'.1‖ ^ 2 ≤ _; rw [norm_sq_L2Z, norm_sq_L2Z]
        refine (summable_sq_L2Z f'.1).tsum_le_tsum (fun n => ?_) (summable_sq_L2Z (E'_v + P'_v))
        change (if n = 0 then (0 : ℝ) else -schrodOp q' (Y'seq eps heps a) n) ^ 2 ≤ (E'_v n + P'_v n) ^ 2
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceIte, zero_pow two_ne_zero]; exact sq_nonneg _
        · simp only [h0, ↓reduceIte, neg_sq]; rw [hLY'_eq n]; rfl
      nlinarith [norm_nonneg f', norm_nonneg (E'_v + P'_v)]
    have ha13_le1 : a ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one ha0.le ha1 (by norm_num)
    have hE'_div : Real.sqrt C_10 * Real.exp (-T_r01 * η) ≤ Real.sqrt C_10 / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η) := by
      have h1 : Real.sqrt C_10 ≤ Real.sqrt C_10 / a ^ ((1 : ℝ) / 3) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos ha0 _)).mpr (mul_le_of_le_one_right (Real.sqrt_nonneg _) ha13_le1)
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc ‖f'‖ ≤ ‖E'_v + P'_v‖ := hf'_le
      _ ≤ ‖E'_v‖ + ‖P'_v‖ := norm_add_le _ _
      _ ≤ Real.sqrt C_10 / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η) +
            (2 * C_10 * C_orb) / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η) := add_le_add (hE'_n.trans hE'_div) hP'_n
      _ = C_f' / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η) := by dsimp [C_f']; ring
  obtain ⟨W, ⟨hTW, hW_norm_f⟩, hW_uniq⟩ := hT'_inv f'
  have hW_norm : ‖W‖ ≤ 4 * C_f' / a ^ ((7 : ℝ) / 3) * Real.exp (-T_r01 * η) := by
    have ha73 : a ^ 2 * a ^ ((1 : ℝ) / 3) = a ^ ((7 : ℝ) / 3) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]; norm_num
    calc ‖W‖ ≤ (4 / a ^ 2) * ‖f'‖ := hW_norm_f
      _ ≤ (4 / a ^ 2) * (C_f' / a ^ ((1 : ℝ) / 3) * Real.exp (-T_r01 * η)) :=
          mul_le_mul_of_nonneg_left hf'_norm (by positivity)
      _ = 4 * C_f' / (a ^ 2 * a ^ ((1 : ℝ) / 3)) * Real.exp (-T_r01 * η) := by ring
      _ = 4 * C_f' / a ^ ((7 : ℝ) / 3) * Real.exp (-T_r01 * η) := by rw [ha73]
  -- Evenness of `W`
  have hq'_even : ∀ n : ℤ, q' (-n) = q' n := fun n => by
    dsimp [q', exactPot]
    rw [(hinv_id n).1, hd_odd n, show eps * ((-n : ℤ) : ℝ) * ω + -Yseq eps heps a n + -(exactCorrSeq eps heps a).1 n =
      -(eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n) by push_cast; ring, Real.cos_neg]
  have hW_even : ∀ n : ℤ, W.1 (-n) = W.1 n := by
    have hT_ev : T' (evenFlip W) = f' := by
      apply Subtype.ext; ext n
      dsimp only [T']; rw [schrodDirichlet_apply]
      change (if n = 0 then (0 : ℝ) else schrodOp q' (evenFlip W).1 n) = (if n = 0 then (0 : ℝ) else -schrodOp q' (Y'seq eps heps a) n)
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hneg_ne : -n ≠ 0 := neg_ne_zero.mpr h0
        have hAt := congrArg (fun u : L2Z0 => u.1 (-n)) hTW
        simp only [T', schrodDirichlet_apply] at hAt
        change (if -n = 0 then (0 : ℝ) else schrodOp q' W.1 (-n)) = (if -n = 0 then (0 : ℝ) else -schrodOp q' (Y'seq eps heps a) (-n)) at hAt
        simp only [hneg_ne, ↓reduceIte] at hAt
        have hsch_W : schrodOp q' (evenFlip W).1 n = schrodOp q' W.1 (-n) := by
          unfold schrodOp Δseq; change -(W.1 (-(n + 1)) - 2 * W.1 (-n) + W.1 (-(n - 1))) + q' n * W.1 (-n) = _
          rw [← hq'_even n, show -(n + 1) = -n - 1 by ring, show -(n - 1) = -n + 1 by ring]; ring
        have hsch_Y' : schrodOp q' (Y'seq eps heps a) (-n) = schrodOp q' (Y'seq eps heps a) n := by
          unfold schrodOp Δseq
          rw [hq'_even n, show -n + 1 = -(n - 1) by ring, show -n - 1 = -(n + 1) by ring,
            (hinv_id (n - 1)).2.1, (hinv_id n).2.1, (hinv_id (n + 1)).2.1]; ring
        rw [hsch_W, hAt, hsch_Y']
    have hev_norm : ‖evenFlip W‖ = ‖W‖ := by
      have hsq : ‖evenFlip W‖ ^ 2 = ‖W‖ ^ 2 := by
        change ‖(evenFlip W).1‖ ^ 2 = ‖W.1‖ ^ 2; rw [norm_sq_L2Z, norm_sq_L2Z]
        exact Equiv.tsum_eq (Equiv.neg ℤ) (fun n => (W.1 n) ^ 2)
      nlinarith only [hsq, norm_nonneg (evenFlip W), norm_nonneg W]
    have heq := hW_uniq (evenFlip W) ⟨hT_ev, by rw [hev_norm]; exact hW_norm_f⟩
    intro n; exact congrArg (fun u : L2Z0 => u.1 n) heq
  have hV_eq : ∀ n : ℤ, n ≠ 0 → schrodOp q' (fun m => Y'seq eps heps a m + W.1 m) n = 0 := fun n hn => by
    have hAt := congrArg (fun u : L2Z0 => u.1 n) hTW
    simp only [T', schrodDirichlet_apply] at hAt
    change (if n = 0 then (0 : ℝ) else schrodOp q' W.1 n) = (if n = 0 then (0 : ℝ) else -schrodOp q' (Y'seq eps heps a) n) at hAt
    simp only [hn, ↓reduceIte] at hAt
    have hlin : schrodOp q' (fun m => Y'seq eps heps a m + W.1 m) n = schrodOp q' (Y'seq eps heps a) n + schrodOp q' W.1 n := by
      unfold schrodOp Δseq; dsimp only; ring
    linarith only [hAt, hlin]
  have hY0 : Yseq eps heps a 0 = 0 := by have h := (hinv_id 0).1; rw [neg_zero] at h; linarith
  have hY''0 : Y''seq eps heps a 0 = 0 := by have h := (hinv_id 0).2.2.1; rw [neg_zero] at h; linarith
  have hE0 : Eseq eps heps a 0 = 0 := by have h := (hinv_id 0).2.2.2.1; rw [neg_zero] at h; linarith
  have hE''0 : E''seq eps heps a 0 = 0 := by have h := (hinv_id 0).2.2.2.2.2.1; rw [neg_zero] at h; linarith
  obtain ⟨v_pos, v_neg, hv_pos_step, hv_neg_step, hv_pos_fst0, hv_pos_ne0, hv_neg_ne0, hv_pos_to0, hv_neg_to0, hquad_sl⟩ :=
    build_exact_tangents_aux heps ha0 W hY0 (fun n => (hinv_id n).2.1) hY'_sum hY'0_pos hW_even hV_eq hstep hX0
  have hquad_bd := eq13_quad_error_aux heps ha0 ha1 hC10_1 hCorb1 (by dsimp [C_f']; positivity) W f'
    (fun _ => rfl) hf'_norm hW_norm hV_eq hd_norm (horb_all ha0 ha_orb).2.2.1
    hE_sum hE'_sum hE''_sum hE''_sq hY'_sum hY''_sum hY''_sq hY'_inf hY''0 hE0 hE''0
    (fun n => (hinv_id n).2.2.2.2.2.2.1) (fun n => (hinv_id n).2.2.2.2.2.2.2.1) (fun n => (hinv_id n).2.2.2.2.2.2.2.2)
  refine ⟨v_pos, v_neg, hv_pos_step, hv_neg_step, hv_pos_fst0, hv_pos_ne0, hv_neg_ne0, hv_pos_to0, hv_neg_to0, ?_⟩
  change |-((v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1) * (Y'seq eps heps a 0) ^ 2 - melnikovJ eps heps a| ≤
    C_13 / a ^ 4 * Real.exp (-2 * T_r01 * η)
  rw [hquad_sl]
  exact hquad_bd.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le)

/-- Main Stage 7b2 theorem: existence of exact decaying tangent orbits `v_pos, v_neg` along
`exactOrb eps heps a` and exact normalized splitting slope limit `→ C.endpointD` (`R01` eq. `(13)`). -/
theorem exactTangent_and_normSlope_tendsto {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ (b_sl : ℝ), 1026 ≤ b_sl ∧ ∀ {b : ℝ}, b_sl ≤ b →
      ∀ (C : CutoffVolterraData eps), (∀ l ξ, C.R l ξ = R_r01 eps heps b l ξ) →
        ∃ (slope : ℝ → ℝ),
          (∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
            let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
            ∃ v_pos v_neg : ℤ → ℝ × ℝ,
              (∀ n : ℤ, v_pos (n + 1) = matApp2 (radianDerivMat K_a (exactOrb eps heps a n)) (v_pos n)) ∧
              (∀ n : ℤ, v_neg (n + 1) = matApp2 (radianDerivMat K_a (exactOrb eps heps a n)) (v_neg n)) ∧
              (v_pos 0).1 ≠ 0 ∧ (v_neg 0).1 ≠ 0 ∧
              Tendsto (fun n : ℕ => norm2 (v_pos (n : ℤ))) atTop (𝓝 0) ∧
              Tendsto (fun n : ℕ => norm2 (v_neg (-(n : ℤ)))) atTop (𝓝 0) ∧
              slope a = (v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1) ∧
          Tendsto (fun a : ℝ => (a ^ 2 / (9 * Real.pi * ω ^ 3)) * Real.exp ((Real.pi / (2 * a)) * ω) * slope a)
            (𝓝[>] (0 : ℝ)) (𝓝 C.endpointD) := by
  obtain ⟨b_mel, hbmel_1026, hmel_all⟩ := tendsto_exp_melnikovJ heps
  obtain ⟨a_t, C_13, hat_pos, _, hC13_1, ht_all⟩ := exact_tangent_and_eq13 heps
  obtain ⟨_, _, _, _, _, hY'0_lim⟩ := sampled_eq10_bounds heps
  refine ⟨b_mel, hbmel_1026, fun {b} hb C hCR => ?_⟩
  let slope : ℝ → ℝ := fun a =>
    if ha : 0 < a ∧ a ≤ a_t then
      let v_pos := (ht_all ha.1 ha.2).choose
      let v_neg := (ht_all ha.1 ha.2).choose_spec.choose
      (v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1
    else 0
  have hω_pos : 0 < ω := by unfold ω; positivity
  refine ⟨slope, ?_, ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hat_pos] with a ⟨ha0, ha_le⟩
    have hcond : 0 < a ∧ a ≤ a_t := ⟨ha0, ha_le⟩
    have hspec := (ht_all ha0 ha_le).choose_spec.choose_spec
    refine ⟨(ht_all ha0 ha_le).choose, (ht_all ha0 ha_le).choose_spec.choose,
      hspec.1, hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, ?_⟩
    dsimp only [slope]; rw [dite_eq_left hcond]
  · -- Show `e^{η ω} * (-slope a * (Y' 0)^2) → -4 π ω^3 * C.endpointD`
    have hrem_to0 : Tendsto (fun a : ℝ => C_13 / a ^ 4 * Real.exp (-(Real.pi * ω / 10) / a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc_pos : 0 < Real.pi * ω / 10 := by positivity
      have h1 : Tendsto (fun a : ℝ => (C_13 * (5 / (Real.pi * ω / 10)) ^ 5) * a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [mul_zero] using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul (C_13 * (5 / (Real.pi * ω / 10)) ^ 5)
      refine squeeze_zero' (Eventually.of_forall fun a => by positivity) ?_ h1
      filter_upwards [self_mem_nhdsWithin] with a (ha0 : 0 < a)
      let c := Real.pi * ω / 10; have hc_ne : c ≠ 0 := hc_pos.ne'
      have hexp5 : (c / (5 * a)) ^ 5 ≤ Real.exp (c / a) := by
        have h' : (c / (5 * a)) ^ 5 ≤ (Real.exp (c / (5 * a))) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c / (5 * a))]) 5
        rwa [← Real.exp_natCast_mul, show (5 : ℕ) * (c / (5 * a)) = c / a by push_cast; field_simp [ha0.ne']] at h'
      rw [neg_div, Real.exp_neg, show C_13 / a ^ 4 * (Real.exp (c / a))⁻¹ = C_13 / (a ^ 4 * Real.exp (c / a)) by
        field_simp [ha0.ne', (Real.exp_pos _).ne'], div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hexp5 (by positivity : 0 ≤ C_13 * (5 / c) ^ 5 * a * a ^ 4)
      have heq : C_13 * (5 / c) ^ 5 * a * a ^ 4 * (c / (5 * a)) ^ 5 = C_13 := by field_simp [ha0.ne', hc_ne]
      change C_13 ≤ C_13 * (5 / c) ^ 5 * a * (a ^ 4 * Real.exp (c / a)); linarith
    have hdiff_to0 : Tendsto (fun a : ℝ => Real.exp ((Real.pi / (2 * a)) * ω) *
        (-slope a * (Y'seq eps heps a 0) ^ 2 - melnikovJ eps heps a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hrem_to0
      filter_upwards [Ioc_mem_nhdsGT hat_pos] with a ⟨ha0, ha_le⟩
      have hcond : 0 < a ∧ a ≤ a_t := ⟨ha0, ha_le⟩
      have hspec := (ht_all ha0 ha_le).choose_spec.choose_spec
      have hsl : slope a = ((ht_all ha0 ha_le).choose 0).2 / ((ht_all ha0 ha_le).choose 0).1 -
          ((ht_all ha0 ha_le).choose_spec.choose 0).2 / ((ht_all ha0 ha_le).choose_spec.choose 0).1 := by
        dsimp only [slope]; rw [dite_eq_left hcond]
      rw [hsl, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_comb : Real.exp ((Real.pi / (2 * a)) * ω) * Real.exp (-2 * T_r01 * (Real.pi / (2 * a))) =
          Real.exp (-(Real.pi * ω / 10) / a) := by rw [← Real.exp_add]; congr 1; unfold T_r01; ring
      calc _ ≤ Real.exp ((Real.pi / (2 * a)) * ω) * (C_13 / a ^ 4 * Real.exp (-2 * T_r01 * (Real.pi / (2 * a)))) :=
            mul_le_mul_of_nonneg_left hspec.2.2.2.2.2.2.2 (Real.exp_pos _).le
        _ = C_13 / a ^ 4 * (Real.exp ((Real.pi / (2 * a)) * ω) * Real.exp (-2 * T_r01 * (Real.pi / (2 * a)))) := by ring
        _ = C_13 / a ^ 4 * Real.exp (-(Real.pi * ω / 10) / a) := by rw [hexp_comb]
    have hprod_lim : Tendsto (fun a : ℝ => Real.exp ((Real.pi / (2 * a)) * ω) * (-slope a * (Y'seq eps heps a 0) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (-4 * Real.pi * ω ^ 3 * C.endpointD)) := by
      have hsum := hdiff_to0.add (hmel_all hb C hCR); rw [zero_add] at hsum; exact hsum.congr fun a => by ring
    have hquot_lim : Tendsto (fun a : ℝ => (Real.exp ((Real.pi / (2 * a)) * ω) * (-slope a * (Y'seq eps heps a 0) ^ 2)) /
        ((-4 * Real.pi * ω ^ 3) * (Y'seq eps heps a 0 / (2 * a / 3)) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 ((-4 * Real.pi * ω ^ 3 * C.endpointD) / ((-4 * Real.pi * ω ^ 3) * 1 ^ 2))) :=
      hprod_lim.div ((hY'0_lim.pow 2).const_mul (-4 * Real.pi * ω ^ 3)) (by
        have hpos : 0 < 4 * Real.pi * ω ^ 3 := by positivity
        linarith)
    have hlim_val : (-4 * Real.pi * ω ^ 3 * C.endpointD) / ((-4 * Real.pi * ω ^ 3) * 1 ^ 2) = C.endpointD := by
      have hne : -4 * Real.pi * ω ^ 3 ≠ 0 := by
        have hpos : 0 < 4 * Real.pi * ω ^ 3 := by positivity
        linarith
      field_simp [hne]
    rw [hlim_val] at hquot_lim; refine hquot_lim.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hat_pos, hY'0_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with a ⟨ha0, _⟩ hY'pos
    have hY0_ne : Y'seq eps heps a 0 ≠ 0 := by have := (lt_div_iff₀ (by positivity : 0 < 2 * a / 3)).mp hY'pos; linarith
    field_simp [ha0.ne', hY0_ne, Real.pi_pos.ne', hω_pos.ne']; ring

end R01
end Splitting
end SmallParameterStandardMap
