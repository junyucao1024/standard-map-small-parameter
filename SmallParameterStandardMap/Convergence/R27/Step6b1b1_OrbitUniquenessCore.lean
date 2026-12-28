module

public import SmallParameterStandardMap.Convergence.R27.Step6b1a_BackwardBounds

@[expose] public section

/-!
# R27 Step 6b1b (`R26` Limiting Orbit-Uniqueness & Recentering Identification)

Deterministic limiting identification for `R26` (`R26` L165–170):
1. `exists_exp_bounds_of_regular`: converts `IsScheduleRegular` into explicit forward exponential
   bounds `‖E_k‖ ≤ C exp((χ + η) k)`, `‖Y_k‖ ≤ C exp(-(χ - η) k)` for any `η > 0`.
2. `forward_orbit_diff_rem_le`: one-step quadratic/bilinear remainder for lifted forward orbits.
3. `orbit_exp_decay_bootstrap`: bootstraps any exponentially decaying lifted orbit with bounded
   `E`-pairing up to rate `exp(-(χ - η) k)`.
4. `orbit_eq_of_exp_decay_and_same_pairing`: Banach-contraction uniqueness (`(1/2)^m` induction):
   two exponentially decaying lifted orbits with the same asymptotic `E`-pairing coincide identically.
5. `canonicalCurve_eq_recenter_of_asymptotic_match`: identifies the limiting shifted crossing
   `X_lim` with `borelRecenter X_bar τ_*` from the `(6)` asymptotic match `z_lim j - z_bar j =
   τ_* • Y_bar j + O(L^{-1.697 j})` and `Y_lim j = Y_bar j + O(L^{-1.697 j})`.
-/

namespace SmallParameterStandardMap.R27.Step6

open Filter Set Metric Topology Finset
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-! ## 1. Forward cocycle identity, exponential bounds, and geometric tail sums -/

lemma cocycleProdGen_eq_scheduleLiftDerivIter (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z₀ : ℝ × ℝ) : ∀ k : ℕ,
    cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj z₀) k =
      scheduleLiftDerivIter A d i₀.val k z₀
  | 0 => rfl
  | k + 1 => by
      change scheduleDerivMat A d ((scheduleMap A d)^[k] (i₀, radianLiftProj z₀)) *
          cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj z₀) k =
        scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ)) (scheduleLiftIter A d i₀.val k z₀) *
          scheduleLiftDerivIter A d i₀.val k z₀
      rw [cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ z₀ k,
        scheduleMap_iterate_lift A d i₀ z₀ k]
      congr 1
      have hentry : d.entry ((i₀.val + k) % d.period) = d.entry ((i₀.val : ℤ) + (k : ℤ)).natAbs := by
        cases d with
        | constant => rfl
        | alternating γ =>
            have hpar : ((i₀.val + k) % 2) % 2 = ((i₀.val : ℤ) + (k : ℤ)).natAbs % 2 := by omega
            simp only [SineSchedule.entry, SineSchedule.period, hpar]
      simp only [scheduleDerivMat, scheduleLiftDeriv, radianLiftProj, cosRad,
        Real.cos_periodic.lift_coe, hentry]

lemma exists_exp_bounds_of_regular {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E Y : ℝ × ℝ} {χ η : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ k : ℕ, norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E) ≤
        C * Real.exp ((χ + η) * (k : ℝ))) ∧
      (∀ k : ℕ, norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y) ≤
        C * Real.exp (-(χ - η) * (k : ℝ))) := by
  rcases hreg with ⟨hχ, _, hEf, hYf, _, _⟩
  simp_rw [cocycleProdGen_eq_scheduleLiftDerivIter] at hEf hYf
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hEf η hη).and (eventually_ge_atTop 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hYf η hη).and (eventually_ge_atTop 1))
  let N := max N₁ N₂
  let C : ℝ := 1 + ∑ k ∈ Finset.range N,
    (norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E) * Real.exp (-((χ + η) * (k : ℝ))) +
     norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y) * Real.exp ((χ - η) * (k : ℝ)))
  have hterm_nn : ∀ k : ℕ, 0 ≤
      norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E) * Real.exp (-((χ + η) * (k : ℝ))) +
      norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y) * Real.exp ((χ - η) * (k : ℝ)) :=
    fun k => add_nonneg (mul_nonneg (norm2_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (norm2_nonneg _) (Real.exp_pos _).le)
  have hC1 : 1 ≤ C := by
    have hsum_nn := Finset.sum_nonneg (s := Finset.range N) fun k _ => hterm_nn k
    dsimp only [C]; linarith
  refine ⟨C, hC1, fun k => ?_, fun k => ?_⟩
  · by_cases hk : N ≤ k
    · obtain ⟨hdist, hk1⟩ := hN₁ k ((le_max_left N₁ N₂).trans hk)
      rw [Real.dist_eq] at hdist
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hlog : Real.log (norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E)) ≤
          (χ + η) * (k : ℝ) := by
        have hlt := (abs_lt.mp hdist).2
        have hdiv : Real.log (norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E)) / (k : ℝ) ≤ χ + η := by linarith
        exact (div_le_iff₀ hkpos).mp hdiv
      have hle1 : norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E) ≤
          Real.exp ((χ + η) * (k : ℝ)) := by
        by_cases h0 : norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E) = 0
        · rw [h0]; exact (Real.exp_pos _).le
        · have hpos : 0 < norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E) :=
            lt_of_le_of_ne (norm2_nonneg _) (Ne.symm h0)
          calc norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E)
              = Real.exp (Real.log (norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E))) :=
                (Real.exp_log hpos).symm
            _ ≤ Real.exp ((χ + η) * (k : ℝ)) := Real.exp_le_exp.mpr hlog
      calc norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E)
          ≤ 1 * Real.exp ((χ + η) * (k : ℝ)) := by simpa using hle1
        _ ≤ C * Real.exp ((χ + η) * (k : ℝ)) := mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
    · push Not at hk
      have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
      have hleC : norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E) * Real.exp (-((χ + η) * (k : ℝ))) ≤ C := by
        have h1 := Finset.single_le_sum (fun m _ => hterm_nn m) hmem
        have h2 : 0 ≤ norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y) * Real.exp ((χ - η) * (k : ℝ)) :=
          mul_nonneg (norm2_nonneg _) (Real.exp_pos _).le
        dsimp only [C]; linarith
      have hmul := mul_le_mul_of_nonneg_right hleC (Real.exp_pos ((χ + η) * (k : ℝ))).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  · by_cases hk : N ≤ k
    · obtain ⟨hdist, hk1⟩ := hN₂ k ((le_max_right N₁ N₂).trans hk)
      rw [Real.dist_eq] at hdist
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hlog : Real.log (norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y)) ≤
          -(χ - η) * (k : ℝ) := by
        have hlt := (abs_lt.mp hdist).2
        have hdiv : Real.log (norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y)) / (k : ℝ) ≤ -(χ - η) := by linarith
        exact (div_le_iff₀ hkpos).mp hdiv
      have hle1 : norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y) ≤
          Real.exp (-(χ - η) * (k : ℝ)) := by
        by_cases h0 : norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y) = 0
        · rw [h0]; exact (Real.exp_pos _).le
        · have hpos : 0 < norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y) :=
            lt_of_le_of_ne (norm2_nonneg _) (Ne.symm h0)
          calc norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y)
              = Real.exp (Real.log (norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y))) :=
                (Real.exp_log hpos).symm
            _ ≤ Real.exp (-(χ - η) * (k : ℝ)) := Real.exp_le_exp.mpr hlog
      calc norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y)
          ≤ 1 * Real.exp (-(χ - η) * (k : ℝ)) := by simpa using hle1
        _ ≤ C * Real.exp (-(χ - η) * (k : ℝ)) := mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
    · push Not at hk
      have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
      have hleC : norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y) * Real.exp ((χ - η) * (k : ℝ)) ≤ C := by
        have h1 := Finset.single_le_sum (fun m _ => hterm_nn m) hmem
        have h2 : 0 ≤ norm2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E) * Real.exp (-((χ + η) * (k : ℝ))) :=
          mul_nonneg (norm2_nonneg _) (Real.exp_pos _).le
        dsimp only [C]; linarith
      have hmul := mul_le_mul_of_nonneg_right hleC (Real.exp_pos (-(χ - η) * (k : ℝ))).le
      rwa [mul_assoc, ← Real.exp_add, show (χ - η) * (k : ℝ) + -(χ - η) * (k : ℝ) = 0 by ring,
        Real.exp_zero, mul_one] at hmul

/-- Finite geometric sum bound `∑_{k ∈ Ico j n} exp(-c k) ≤ exp(-c j) / (1 - exp(-c))` for `c > 0`. -/
lemma sum_exp_Ico_le {c : ℝ} (hc : 0 < c) (j n : ℕ) :
    ∑ k ∈ Finset.Ico j n, Real.exp (-c * (k : ℝ)) ≤
      Real.exp (-c * (j : ℝ)) / (1 - Real.exp (-c)) := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have h1 := sum_rpow_Ico_le he hc j n
  simpa only [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul] using h1

/-- Telescoping tail bound: if `a k → 0` and `∀ k, |a (k + 1) - a k| ≤ B * exp (-c * k)` (`c > 0`),
then `|a j| ≤ B * exp (-c * j) / (1 - exp (-c))` for every `j : ℕ`. -/
lemma abs_le_of_tendsto_zero_of_step_exp {a : ℕ → ℝ} {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hstep : ∀ k : ℕ, |a (k + 1) - a k| ≤ B * Real.exp (-c * (k : ℝ))) (j : ℕ) :
    |a j| ≤ B * Real.exp (-c * (j : ℝ)) / (1 - Real.exp (-c)) := by
  have htel : ∀ n : ℕ, j ≤ n → |a j - a n| ≤ B * Real.exp (-c * (j : ℝ)) / (1 - Real.exp (-c)) := by
    intro n hjn
    have heq : a j - a n = -∑ k ∈ Finset.Ico j n, (a (k + 1) - a k) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have h1 : ∀ m : ℕ, ∑ k ∈ Finset.range m, (a (j + k + 1) - a (j + k)) = a (j + m) - a j := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [h1 (n - j), Nat.add_sub_of_le hjn]; ring
    rw [heq, abs_neg]
    calc |∑ k ∈ Finset.Ico j n, (a (k + 1) - a k)|
        ≤ ∑ k ∈ Finset.Ico j n, |a (k + 1) - a k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico j n, B * Real.exp (-c * (k : ℝ)) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = B * ∑ k ∈ Finset.Ico j n, Real.exp (-c * (k : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ B * (Real.exp (-c * (j : ℝ)) / (1 - Real.exp (-c))) :=
          mul_le_mul_of_nonneg_left (sum_exp_Ico_le hc j n) hB
      _ = _ := by ring
  have htend : Tendsto (fun n : ℕ => |a j - a n|) atTop (𝓝 |a j|) := by
    simpa [sub_zero] using ((tendsto_const_nhds.sub ha0).abs)
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨j, htel⟩)

/-! ## 2. Forward orbit remainder, exponent bootstrap, and point uniqueness -/

/-- One-step forward nonlinear remainder for lifted orbits around `z`:
`‖(f_i(u) - f_i(v)) - Df_i(z)(u - v)‖ ≤ |A| * D_d * (‖u - z‖ + ‖v - z‖) * ‖u - v‖`. -/
lemma forward_orbit_diff_rem_le (A : ℝ) (d : SineSchedule) (i : ℤ) (u v z : ℝ × ℝ) :
    norm2 ((scheduleLift A d i u - scheduleLift A d i v) -
      matApp (scheduleLiftDeriv A d i z) (u - v)) ≤
      |A| * scheduleEntryBound d * (norm2 (u - z) + norm2 (v - z)) * norm2 (u - v) := by
  set w := (scheduleLift A d i u - scheduleLift A d i v) - matApp (scheduleLiftDeriv A d i z) (u - v)
  have hw2 : w.2 = 0 := by simp [w, scheduleLift, scheduleLiftDeriv, matApp]
  have hw1 : w.1 = A * d.entry i.natAbs * (Real.sin u.1 - Real.sin v.1 - Real.cos z.1 * (u.1 - v.1)) := by
    simp only [w, scheduleLift, scheduleLiftDeriv, matApp, Prod.fst_sub, Prod.snd_sub,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hnorm : norm2 w = |w.1| := by
    have hp : w = (w.1, 0) := Prod.ext rfl hw2
    rw [hp, norm2_mk_zero_right]
  rw [hnorm, hw1]
  let g : ℝ → ℝ := fun t => Real.sin t - Real.cos z.1 * t
  have hg_deriv : ∀ t, HasDerivAt g (Real.cos t - Real.cos z.1) t := fun t =>
    (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).const_mul (Real.cos z.1) |>.congr_deriv (by ring))
  have hg_eq : Real.sin u.1 - Real.sin v.1 - Real.cos z.1 * (u.1 - v.1) = g u.1 - g v.1 := by
    simp only [g]; ring
  have hM : |g u.1 - g v.1| ≤ (norm2 (u - z) + norm2 (v - z)) * |u.1 - v.1| := by
    have hbound : ∀ t ∈ Set.Icc (min u.1 v.1) (max u.1 v.1),
        ‖Real.cos t - Real.cos z.1‖ ≤ norm2 (u - z) + norm2 (v - z) := fun t ht => by
      rw [Real.norm_eq_abs]
      refine (abs_cos_sub_cos_le z.1 t).trans ?_
      have hu : |u.1 - z.1| ≤ norm2 (u - z) := abs_fst_le_norm2 (u - z)
      have hv : |v.1 - z.1| ≤ norm2 (v - z) := abs_fst_le_norm2 (v - z)
      rw [abs_le] at hu hv ⊢
      have hmin : min u.1 v.1 - z.1 ≤ t - z.1 := by linarith [ht.1]
      have hmax : t - z.1 ≤ max u.1 v.1 - z.1 := by linarith [ht.2]
      have hmin_ge : -(norm2 (u - z) + norm2 (v - z)) ≤ min u.1 v.1 - z.1 := by
        rcases min_cases u.1 v.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [norm2_nonneg (u - z), norm2_nonneg (v - z)]
      have hmax_le : max u.1 v.1 - z.1 ≤ norm2 (u - z) + norm2 (v - z) := by
        rcases max_cases u.1 v.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [norm2_nonneg (u - z), norm2_nonneg (v - z)]
      exact ⟨by linarith, by linarith⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg_deriv t).hasDerivWithinAt) hbound (convex_Icc _ _)
      (Set.mem_Icc.mpr ⟨min_le_right u.1 v.1, le_max_right u.1 v.1⟩)
      (Set.mem_Icc.mpr ⟨min_le_left u.1 v.1, le_max_left u.1 v.1⟩)
    simpa [Real.norm_eq_abs] using hmvt
  rw [hg_eq, abs_mul, abs_mul]
  have hd_le : |d.entry i.natAbs| ≤ scheduleEntryBound d := sineSchedule_entry_abs_le d _
  have hduv : |u.1 - v.1| ≤ norm2 (u - v) := abs_fst_le_norm2 (u - v)
  have h1 : |A| * |d.entry i.natAbs| ≤ |A| * scheduleEntryBound d :=
    mul_le_mul_of_nonneg_left hd_le (abs_nonneg A)
  have h2 : |g u.1 - g v.1| ≤ (norm2 (u - z) + norm2 (v - z)) * norm2 (u - v) :=
    hM.trans (mul_le_mul_of_nonneg_left hduv (add_nonneg (norm2_nonneg _) (norm2_nonneg _)))
  exact (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (abs_nonneg A) (scheduleEntryBound_nonneg d))).trans_eq (by ring)

/-- Exponent bootstrap lemma: any forward lifted orbit decaying exponentially to `z_bar` with
bounded `E_bar`-pairing decays at rate `exp(-(χ - η) k)` for every `0 < η < χ`. -/
lemma orbit_exp_decay_bootstrap {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E Y : ℝ × ℝ} {χ : ℝ} {u : ℕ → ℝ × ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ) (hdet : det2 E Y = 1)
    (hu_orb : ∀ k : ℕ, u (k + 1) = scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (u k))
    {c K B : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hu_dec : ∀ k : ℕ, norm2 (u k - scheduleLiftIter A d i₀.val k z₀) ≤ K * Real.exp (-c * (k : ℝ)))
    (hu_pair : ∀ k : ℕ,
      |det2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E)
        (u k - scheduleLiftIter A d i₀.val k z₀)| ≤ B)
    {η : ℝ} (hη : 0 < η) (hηχ : η < χ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ k : ℕ,
      norm2 (u k - scheduleLiftIter A d i₀.val k z₀) ≤ K' * Real.exp (-(χ - η) * (k : ℝ)) := by
  let z_bar : ℕ → ℝ × ℝ := fun k => scheduleLiftIter A d i₀.val k z₀
  let E_bar : ℕ → ℝ × ℝ := fun k => matApp (scheduleLiftDerivIter A d i₀.val k z₀) E
  let Y_bar : ℕ → ℝ × ℝ := fun k => matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y
  have hdet_k : ∀ k : ℕ, det2 (E_bar k) (Y_bar k) = 1 := fun k => by
    induction k with
    | zero => simpa [E_bar, Y_bar, scheduleLiftDerivIter, matApp_one_eq] using hdet
    | succ m ih =>
        change det2 (matApp (scheduleLiftDeriv A d _ _ * _) E) (matApp (scheduleLiftDeriv A d _ _ * _) Y) = 1
        rw [matApp_mul_eq, matApp_mul_eq, det2_matApp_sl2 _ (scheduleLiftDeriv_det _ _ _ _)]; exact ih
  let η₀ : ℝ := min (c / 4) η
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) hη
  have hη₀_le_η : η₀ ≤ η := min_le_right _ _
  have hη₀_le_c4 : η₀ ≤ c / 4 := min_le_left _ _
  have hχ_η₀ : 0 < χ - η₀ := by linarith
  obtain ⟨C, hC1, hE_bd, hY_bd⟩ := exists_exp_bounds_of_regular hreg hη₀_pos
  -- One bootstrap step: rate `γ ≥ c` improves to `min ((3/2) * γ) (χ - η₀)`
  have hstep : ∀ (γ K₁ : ℝ), c ≤ γ → 0 ≤ K₁ →
      (∀ k : ℕ, norm2 (u k - z_bar k) ≤ K₁ * Real.exp (-γ * (k : ℝ))) →
      ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ k : ℕ,
        norm2 (u k - z_bar k) ≤ K₂ * Real.exp (-(min ((3 / 2 : ℝ) * γ) (χ - η₀)) * (k : ℝ)) := by
    intro γ K₁ hγc hK₁ huγ
    have hγ_pos : 0 < γ := lt_of_lt_of_le hc hγc
    let α : ℕ → ℝ := fun k => det2 (u k - z_bar k) (Y_bar k)
    have hα0 : Tendsto α atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (g := fun k : ℕ => (K₁ * C) * Real.exp (-(γ + (χ - η₀)) * (k : ℝ)))
          (fun _ => norm_nonneg _) (fun k => ?_) ?_)
      · rw [Real.norm_eq_abs]
        calc |det2 (u k - z_bar k) (Y_bar k)|
            ≤ norm2 (u k - z_bar k) * norm2 (Y_bar k) := abs_det2_le _ _
          _ ≤ (K₁ * Real.exp (-γ * (k : ℝ))) * (C * Real.exp (-(χ - η₀) * (k : ℝ))) :=
              mul_le_mul (huγ k) (hY_bd k) (norm2_nonneg _) (by positivity)
          _ = (K₁ * C) * Real.exp (-(γ + (χ - η₀)) * (k : ℝ)) := by
              rw [show -(γ + (χ - η₀)) * (k : ℝ) = -γ * (k : ℝ) + -(χ - η₀) * (k : ℝ) by ring,
                Real.exp_add]; ring
      · have hpos : 0 < γ + (χ - η₀) := by linarith
        have ht : Tendsto (fun k : ℕ => Real.exp (-(γ + (χ - η₀)) * (k : ℝ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
            tendsto_natCast_atTop_atTop)
        simpa using ht.const_mul (K₁ * C)
    let B_rem : ℝ := 2 * |A| * scheduleEntryBound d * K₁ ^ 2 * C
    have hBrem_nn : 0 ≤ B_rem := by dsimp [B_rem]; have := scheduleEntryBound_nonneg d; positivity
    have hα_step : ∀ k : ℕ, |α (k + 1) - α k| ≤ B_rem * Real.exp (-(2 * γ + (χ - η₀)) * (k : ℝ)) := fun k => by
      let M := scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ)) (z_bar k)
      let rem := (u (k + 1) - z_bar (k + 1)) - matApp M (u k - z_bar k)
      have hdiff : α (k + 1) - α k = det2 rem (Y_bar (k + 1)) := by
        have hY1 : Y_bar (k + 1) = matApp M (Y_bar k) := by
          change matApp (M * scheduleLiftDerivIter A d i₀.val k z₀) Y = _; rw [matApp_mul_eq]
        have hlin : det2 (matApp M (u k - z_bar k)) (Y_bar (k + 1)) = α k := by
          rw [hY1, det2_matApp_sl2 M (scheduleLiftDeriv_det _ _ _ _)]
        have hsub : det2 rem (Y_bar (k + 1)) = det2 (u (k + 1) - z_bar (k + 1)) (Y_bar (k + 1)) -
            det2 (matApp M (u k - z_bar k)) (Y_bar (k + 1)) := by
          unfold det2 rem; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [hsub, hlin]
      rw [hdiff]
      have hrem : norm2 rem ≤ |A| * scheduleEntryBound d * (norm2 (u k - z_bar k) + 0) * norm2 (u k - z_bar k) := by
        have h0 : norm2 (z_bar k - z_bar k) = 0 := by rw [sub_self]; simp [norm2, normSq2]
        rw [← h0]; dsimp only [rem]; rw [hu_orb k]
        exact forward_orbit_diff_rem_le A d _ (u k) (z_bar k) (z_bar k)
      have hrem2 : norm2 rem ≤ |A| * scheduleEntryBound d * K₁ ^ 2 * Real.exp (-2 * γ * (k : ℝ)) := by
        rw [add_zero] at hrem
        have hsq : norm2 (u k - z_bar k) * norm2 (u k - z_bar k) ≤
            K₁ ^ 2 * Real.exp (-2 * γ * (k : ℝ)) := by
          calc _ ≤ (K₁ * Real.exp (-γ * (k : ℝ))) * (K₁ * Real.exp (-γ * (k : ℝ))) :=
                mul_le_mul (huγ k) (huγ k) (norm2_nonneg _) (by positivity)
            _ = K₁ ^ 2 * Real.exp (-2 * γ * (k : ℝ)) := by
                rw [show -2 * γ * (k : ℝ) = -γ * (k : ℝ) + -γ * (k : ℝ) by ring, Real.exp_add]; ring
        have hrem' : norm2 rem ≤ (|A| * scheduleEntryBound d) * (norm2 (u k - z_bar k) * norm2 (u k - z_bar k)) :=
          hrem.trans_eq (by ring)
        exact hrem'.trans ((mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (abs_nonneg A) (scheduleEntryBound_nonneg d))).trans_eq (by ring))
      have hY1_le : norm2 (Y_bar (k + 1)) ≤ C * Real.exp (-(χ - η₀) * (k : ℝ)) := by
        refine (hY_bd (k + 1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
        push_cast; nlinarith
      calc |det2 rem (Y_bar (k + 1))| ≤ norm2 rem * norm2 (Y_bar (k + 1)) := abs_det2_le _ _
        _ ≤ (|A| * scheduleEntryBound d * K₁ ^ 2 * Real.exp (-2 * γ * (k : ℝ))) *
            (C * Real.exp (-(χ - η₀) * (k : ℝ))) :=
            mul_le_mul hrem2 hY1_le (norm2_nonneg _) (by have := scheduleEntryBound_nonneg d; positivity)
        _ = (|A| * scheduleEntryBound d * K₁ ^ 2 * C) * Real.exp (-(2 * γ + (χ - η₀)) * (k : ℝ)) := by
            rw [show -(2 * γ + (χ - η₀)) * (k : ℝ) = -2 * γ * (k : ℝ) + -(χ - η₀) * (k : ℝ) by ring,
              Real.exp_add]; ring
        _ ≤ B_rem * Real.exp (-(2 * γ + (χ - η₀)) * (k : ℝ)) := by
            have hnn : 0 ≤ |A| * scheduleEntryBound d * K₁ ^ 2 * C := by
              have := scheduleEntryBound_nonneg d; positivity
            exact mul_le_mul_of_nonneg_right (by dsimp [B_rem]; linarith) (Real.exp_pos _).le
    have hα_bd : ∀ j : ℕ, |α j| ≤
        B_rem * Real.exp (-(2 * γ + (χ - η₀)) * (j : ℝ)) / (1 - Real.exp (-(2 * γ + (χ - η₀)))) :=
      abs_le_of_tendsto_zero_of_step_exp hBrem_nn (by linarith) hα0 hα_step
    let K₂ : ℝ := B_rem * C / (1 - Real.exp (-(2 * γ + (χ - η₀)))) + B * C
    have h1m_pos : 0 < 1 - Real.exp (-(2 * γ + (χ - η₀))) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    refine ⟨K₂, by dsimp [K₂]; positivity, fun j => ?_⟩
    have hexp : u j - z_bar j = α j • E_bar j + det2 (E_bar j) (u j - z_bar j) • Y_bar j :=
      basis_expand_of_det2_eq_one (hdet_k j) (u j - z_bar j)
    have hE_term : |α j| * norm2 (E_bar j) ≤
        (B_rem * C / (1 - Real.exp (-(2 * γ + (χ - η₀))))) *
          Real.exp (-(min ((3 / 2 : ℝ) * γ) (χ - η₀)) * (j : ℝ)) := by
      calc |α j| * norm2 (E_bar j)
          ≤ (B_rem * Real.exp (-(2 * γ + (χ - η₀)) * (j : ℝ)) / (1 - Real.exp (-(2 * γ + (χ - η₀))))) *
            (C * Real.exp ((χ + η₀) * (j : ℝ))) :=
            mul_le_mul (hα_bd j) (hE_bd j) (norm2_nonneg _) (by positivity)
        _ = (B_rem * C / (1 - Real.exp (-(2 * γ + (χ - η₀))))) *
            Real.exp (-(2 * γ - 2 * η₀) * (j : ℝ)) := by
            rw [show -(2 * γ - 2 * η₀) * (j : ℝ) = -(2 * γ + (χ - η₀)) * (j : ℝ) + (χ + η₀) * (j : ℝ) by ring,
              Real.exp_add]; ring
        _ ≤ (B_rem * C / (1 - Real.exp (-(2 * γ + (χ - η₀))))) *
            Real.exp (-(min ((3 / 2 : ℝ) * γ) (χ - η₀)) * (j : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hmin_le : min ((3 / 2 : ℝ) * γ) (χ - η₀) ≤ 2 * γ - 2 * η₀ :=
              (min_le_left _ _).trans (by linarith)
            nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hY_term : |det2 (E_bar j) (u j - z_bar j)| * norm2 (Y_bar j) ≤
        (B * C) * Real.exp (-(min ((3 / 2 : ℝ) * γ) (χ - η₀)) * (j : ℝ)) := by
      calc |det2 (E_bar j) (u j - z_bar j)| * norm2 (Y_bar j)
          ≤ B * (C * Real.exp (-(χ - η₀) * (j : ℝ))) :=
            mul_le_mul (hu_pair j) (hY_bd j) (norm2_nonneg _) hB
        _ = (B * C) * Real.exp (-(χ - η₀) * (j : ℝ)) := by ring
        _ ≤ (B * C) * Real.exp (-(min ((3 / 2 : ℝ) * γ) (χ - η₀)) * (j : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hmin_le : min ((3 / 2 : ℝ) * γ) (χ - η₀) ≤ χ - η₀ := min_le_right _ _
            nlinarith [Nat.cast_nonneg (α := ℝ) j]
    calc norm2 (u j - z_bar j)
        ≤ norm2 (α j • E_bar j) + norm2 (det2 (E_bar j) (u j - z_bar j) • Y_bar j) := by
          conv_lhs => rw [hexp]
          exact norm2_add_le _ _
      _ = |α j| * norm2 (E_bar j) + |det2 (E_bar j) (u j - z_bar j)| * norm2 (Y_bar j) := by
          rw [norm2_smul, norm2_smul]
      _ ≤ K₂ * Real.exp (-(min ((3 / 2 : ℝ) * γ) (χ - η₀)) * (j : ℝ)) := by dsimp [K₂]; linarith
  -- Iterate `m` times so `(3/2)^m * c ≥ χ - η₀`
  have hiter : ∀ m : ℕ, ∃ K_m : ℝ, 0 ≤ K_m ∧ ∀ k : ℕ,
      norm2 (u k - z_bar k) ≤ K_m * Real.exp (-(min (((3 / 2 : ℝ) ^ m) * c) (χ - η₀)) * (k : ℝ)) := by
    intro m; induction m with
    | zero =>
        refine ⟨K, hK, fun k => (hu_dec k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)⟩
        have h1 : min (((3 / 2 : ℝ) ^ 0) * c) (χ - η₀) ≤ c := by simp
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
    | succ m ih =>
        obtain ⟨K_m, hKm, hbd⟩ := ih
        by_cases hreach : χ - η₀ ≤ ((3 / 2 : ℝ) ^ m) * c
        · refine ⟨K_m, hKm, fun k => (hbd k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKm)⟩
          have hpow_ge : ((3 / 2 : ℝ) ^ m) * c ≤ ((3 / 2 : ℝ) ^ (m + 1)) * c := by
            rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) m]
          rw [min_eq_right hreach, min_eq_right (hreach.trans hpow_ge)]
        · push Not at hreach
          have hge_c : c ≤ min (((3 / 2 : ℝ) ^ m) * c) (χ - η₀) := by
            rw [min_eq_left hreach.le]
            have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            nlinarith
          obtain ⟨K_next, hKnext, hbd_next⟩ := hstep _ K_m hge_c hKm hbd
          refine ⟨K_next, hKnext, fun k => ?_⟩
          have heq : min ((3 / 2 : ℝ) * min (((3 / 2 : ℝ) ^ m) * c) (χ - η₀)) (χ - η₀) =
              min (((3 / 2 : ℝ) ^ (m + 1)) * c) (χ - η₀) := by
            rw [min_eq_left hreach.le]; congr 1; rw [pow_succ]; ring
          rw [← heq]; exact hbd_next k
  obtain ⟨m, hm⟩ : ∃ m : ℕ, χ - η₀ ≤ ((3 / 2 : ℝ) ^ m) * c := by
    have ht : Tendsto (fun m : ℕ => ((3 / 2 : ℝ) ^ m) * c) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hc
    exact (eventually_atTop.mp (ht.eventually_ge_atTop (χ - η₀))).imp fun m h => h m le_rfl
  obtain ⟨K', hK', hbd'⟩ := hiter m
  refine ⟨K', hK', fun k => (hbd' k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK')⟩
  rw [min_eq_right hm]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- **Point-Uniqueness Theorem (`R26` L170):**
Two forward lifted orbits `u, v` decaying exponentially to a regular orbit `z_bar` with the same
asymptotic `E_bar`-pairing coincide at every date `k : ℕ`. -/
theorem orbit_eq_of_exp_decay_and_same_pairing {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E Y : ℝ × ℝ} {χ τ : ℝ} {u v : ℕ → ℝ × ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ) (hdet : det2 E Y = 1)
    (hu_orb : ∀ k : ℕ, u (k + 1) = scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (u k))
    (hv_orb : ∀ k : ℕ, v (k + 1) = scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (v k))
    (hu_dec : ∃ c > 0, ∃ K ≥ 0, ∀ k : ℕ, norm2 (u k - scheduleLiftIter A d i₀.val k z₀) ≤ K * Real.exp (-c * (k : ℝ)))
    (hv_dec : ∃ c > 0, ∃ K ≥ 0, ∀ k : ℕ, norm2 (v k - scheduleLiftIter A d i₀.val k z₀) ≤ K * Real.exp (-c * (k : ℝ)))
    (hu_pair : Tendsto (fun k : ℕ =>
      det2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E)
        (u k - scheduleLiftIter A d i₀.val k z₀)) atTop (𝓝 τ))
    (hv_pair : Tendsto (fun k : ℕ =>
      det2 (matApp (scheduleLiftDerivIter A d i₀.val k z₀) E)
        (v k - scheduleLiftIter A d i₀.val k z₀)) atTop (𝓝 τ)) :
    ∀ k : ℕ, u k = v k := by
  have hχ : 0 < χ := hreg.1
  let z_bar : ℕ → ℝ × ℝ := fun k => scheduleLiftIter A d i₀.val k z₀
  let E_bar : ℕ → ℝ × ℝ := fun k => matApp (scheduleLiftDerivIter A d i₀.val k z₀) E
  let Y_bar : ℕ → ℝ × ℝ := fun k => matApp (scheduleLiftDerivIter A d i₀.val k z₀) Y
  have hdet_k : ∀ k : ℕ, det2 (E_bar k) (Y_bar k) = 1 := fun k => by
    induction k with
    | zero => simpa [E_bar, Y_bar, scheduleLiftDerivIter, matApp_one_eq] using hdet
    | succ m ih =>
        change det2 (matApp (scheduleLiftDeriv A d _ _ * _) E) (matApp (scheduleLiftDeriv A d _ _ * _) Y) = 1
        rw [matApp_mul_eq, matApp_mul_eq, det2_matApp_sl2 _ (scheduleLiftDeriv_det _ _ _ _)]; exact ih
  let η : ℝ := χ / 10
  have hη : 0 < η := by dsimp [η]; linarith
  have hηχ : η < χ := by dsimp [η]; linarith
  obtain ⟨B_u, hBu_nn, hBu⟩ : ∃ B ≥ 0, ∀ k, |det2 (E_bar k) (u k - z_bar k)| ≤ B := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu_pair 1 zero_lt_one)
    refine ⟨(|τ| + 1) + ∑ k ∈ Finset.range N, |det2 (E_bar k) (u k - z_bar k)|, by positivity, fun k => ?_⟩
    by_cases hk : N ≤ k
    · have h1 := hN k hk; rw [Real.dist_eq] at h1
      have h2 : |det2 (E_bar k) (u k - z_bar k)| ≤ |τ| + 1 := by
        have := abs_sub_abs_le_abs_sub (det2 (E_bar k) (u k - z_bar k)) τ; linarith
      linarith [Finset.sum_nonneg (s := Finset.range N) (f := fun m => |det2 (E_bar m) (u m - z_bar m)|) (fun _ _ => abs_nonneg _)]
    · push Not at hk
      have h1 := Finset.single_le_sum (f := fun m => |det2 (E_bar m) (u m - z_bar m)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)
      linarith [abs_nonneg τ]
  obtain ⟨B_v, hBv_nn, hBv⟩ : ∃ B ≥ 0, ∀ k, |det2 (E_bar k) (v k - z_bar k)| ≤ B := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hv_pair 1 zero_lt_one)
    refine ⟨(|τ| + 1) + ∑ k ∈ Finset.range N, |det2 (E_bar k) (v k - z_bar k)|, by positivity, fun k => ?_⟩
    by_cases hk : N ≤ k
    · have h1 := hN k hk; rw [Real.dist_eq] at h1
      have h2 : |det2 (E_bar k) (v k - z_bar k)| ≤ |τ| + 1 := by
        have := abs_sub_abs_le_abs_sub (det2 (E_bar k) (v k - z_bar k)) τ; linarith
      linarith [Finset.sum_nonneg (s := Finset.range N) (f := fun m => |det2 (E_bar m) (v m - z_bar m)|) (fun _ _ => abs_nonneg _)]
    · push Not at hk
      have h1 := Finset.single_le_sum (f := fun m => |det2 (E_bar m) (v m - z_bar m)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)
      linarith [abs_nonneg τ]
  obtain ⟨cu, hcu, Ku, hKu, hdu⟩ := hu_dec
  obtain ⟨cv, hcv, Kv, hKv, hdv⟩ := hv_dec
  obtain ⟨K_u', hKu', hu_boot⟩ := orbit_exp_decay_bootstrap hreg hdet hu_orb hcu hKu hBu_nn hdu hBu hη hηχ
  obtain ⟨K_v', hKv', hv_boot⟩ := orbit_exp_decay_bootstrap hreg hdet hv_orb hcv hKv hBv_nn hdv hBv hη hηχ
  obtain ⟨C, hC1, hE_bd, hY_bd⟩ := exists_exp_bounds_of_regular hreg hη
  let Δ : ℕ → ℝ × ℝ := fun k => u k - v k
  let K₀ : ℝ := K_u' + K_v'
  have hK₀_nn : 0 ≤ K₀ := add_nonneg hKu' hKv'
  have hΔ_base : ∀ k : ℕ, norm2 (Δ k) ≤ K₀ * Real.exp (-(χ - η) * (k : ℝ)) := fun k => by
    have hsplit : Δ k = (u k - z_bar k) - (v k - z_bar k) := by dsimp [Δ]; ext <;> simp
    rw [hsplit]
    calc norm2 ((u k - z_bar k) - (v k - z_bar k))
        ≤ norm2 (u k - z_bar k) + norm2 (v k - z_bar k) := norm2_sub_le _ _
      _ ≤ K_u' * Real.exp (-(χ - η) * (k : ℝ)) + K_v' * Real.exp (-(χ - η) * (k : ℝ)) :=
          add_le_add (hu_boot k) (hv_boot k)
      _ = K₀ * Real.exp (-(χ - η) * (k : ℝ)) := by dsimp [K₀]; ring
  let α : ℕ → ℝ := fun k => det2 (Δ k) (Y_bar k)
  let β : ℕ → ℝ := fun k => det2 (E_bar k) (Δ k)
  have hα0 : Tendsto α atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun k : ℕ => (K₀ * C) * Real.exp (-2 * (χ - η) * (k : ℝ)))
        (fun _ => norm_nonneg _) (fun k => ?_) ?_)
    · rw [Real.norm_eq_abs]
      calc |det2 (Δ k) (Y_bar k)| ≤ norm2 (Δ k) * norm2 (Y_bar k) := abs_det2_le _ _
        _ ≤ (K₀ * Real.exp (-(χ - η) * (k : ℝ))) * (C * Real.exp (-(χ - η) * (k : ℝ))) :=
            mul_le_mul (hΔ_base k) (hY_bd k) (norm2_nonneg _) (by positivity)
        _ = (K₀ * C) * Real.exp (-2 * (χ - η) * (k : ℝ)) := by
            rw [show -2 * (χ - η) * (k : ℝ) = -(χ - η) * (k : ℝ) + -(χ - η) * (k : ℝ) by ring,
              Real.exp_add]; ring
    · have hpos : 0 < 2 * (χ - η) := by dsimp [η]; linarith
      have ht := Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos) tendsto_natCast_atTop_atTop)
      simpa using ht.const_mul (K₀ * C)
  have hβ0 : Tendsto β atTop (𝓝 0) := by
    have heq : β = fun k => det2 (E_bar k) (u k - z_bar k) - det2 (E_bar k) (v k - z_bar k) :=
      funext fun k => by unfold β Δ det2; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [heq]; simpa using hu_pair.sub hv_pair
  -- Contraction constant for tail `j ≥ J`
  let c₁ : ℝ := 3 * (χ - η)
  let c₂ : ℝ := χ - 3 * η
  have hc₁ : 0 < c₁ := by dsimp [c₁, η]; linarith
  have hc₂ : 0 < c₂ := by dsimp [c₂, η]; linarith
  let C_con : ℝ := |A| * scheduleEntryBound d * K₀ * C ^ 2 *
    (1 / (1 - Real.exp (-c₁)) + Real.exp (χ + η) / (1 - Real.exp (-c₂)))
  have hCcon_nn : 0 ≤ C_con := by
    have h1 : 0 < 1 - Real.exp (-c₁) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h2 : 0 < 1 - Real.exp (-c₂) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have := scheduleEntryBound_nonneg d; dsimp [C_con]; positivity
  -- Choose `J` so `C_con * exp (-c₂ * J) ≤ 1 / 2`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, C_con * Real.exp (-c₂ * (J : ℝ)) ≤ 1 / 2 := by
    have ht : Tendsto (fun J : ℕ => C_con * Real.exp (-c₂ * (J : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₂) tendsto_natCast_atTop_atTop)).const_mul C_con
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨J, (hJ J le_rfl).le⟩
  -- Contraction step: if `∀ k ≥ J, norm2 (Δ k) ≤ M * exp (-(χ - η) k)`, then `≤ (M / 2) * exp (-(χ - η) k)`
  have hcontract : ∀ M : ℝ, 0 ≤ M →
      (∀ k : ℕ, J ≤ k → norm2 (Δ k) ≤ M * Real.exp (-(χ - η) * (k : ℝ))) →
      ∀ j : ℕ, J ≤ j → norm2 (Δ j) ≤ (M / 2) * Real.exp (-(χ - η) * (j : ℝ)) := by
    intro M hM hMbd j hjJ
    have hrem_step : ∀ k : ℕ, J ≤ k →
        let rem := Δ (k + 1) - matApp (scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ)) (z_bar k)) (Δ k)
        norm2 rem ≤ |A| * scheduleEntryBound d * K₀ * M * Real.exp (-2 * (χ - η) * (k : ℝ)) := fun k hkJ => by
      have h1 := forward_orbit_diff_rem_le A d ((i₀.val : ℤ) + (k : ℤ)) (u k) (v k) (z_bar k)
      have h2 : norm2 (u k - z_bar k) + norm2 (v k - z_bar k) ≤ K₀ * Real.exp (-(χ - η) * (k : ℝ)) := by
        dsimp [K₀]; linarith [hu_boot k, hv_boot k]
      have h3 := hMbd k hkJ
      have hprod : (norm2 (u k - z_bar k) + norm2 (v k - z_bar k)) * norm2 (Δ k) ≤
          K₀ * M * Real.exp (-2 * (χ - η) * (k : ℝ)) := by
        calc _ ≤ (K₀ * Real.exp (-(χ - η) * (k : ℝ))) * (M * Real.exp (-(χ - η) * (k : ℝ))) :=
              mul_le_mul h2 h3 (norm2_nonneg _) (by positivity)
          _ = K₀ * M * Real.exp (-2 * (χ - η) * (k : ℝ)) := by
              rw [show -2 * (χ - η) * (k : ℝ) = -(χ - η) * (k : ℝ) + -(χ - η) * (k : ℝ) by ring,
                Real.exp_add]; ring
      have hEq : Δ (k + 1) = scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (u k) -
          scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (v k) := by dsimp [Δ]; rw [hu_orb k, hv_orb k]
      dsimp only; rw [hEq]
      have h1' : norm2 ((scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (u k) -
            scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (v k)) -
            matApp (scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ)) (z_bar k)) (u k - v k)) ≤
          (|A| * scheduleEntryBound d) * ((norm2 (u k - z_bar k) + norm2 (v k - z_bar k)) * norm2 (Δ k)) :=
        h1.trans_eq (by dsimp [Δ]; ring)
      exact h1'.trans ((mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (abs_nonneg A) (scheduleEntryBound_nonneg d))).trans_eq (by ring))
    have hα_j : |α j| ≤ (|A| * scheduleEntryBound d * K₀ * M * C) *
        Real.exp (-c₁ * (j : ℝ)) / (1 - Real.exp (-c₁)) := by
      -- Apply `abs_le_of_tendsto_zero_of_step_exp` to the shifted sequence `k ↦ α (J + k)`
      have hsh := abs_le_of_tendsto_zero_of_step_exp (a := fun r => α (J + r))
        (B := |A| * scheduleEntryBound d * K₀ * M * C * Real.exp (-c₁ * (J : ℝ)))
        (c := c₁) (by have := scheduleEntryBound_nonneg d; positivity) hc₁
        (hα0.comp ((tendsto_add_atTop_nat J).congr fun r => add_comm r J)) (fun r => ?_) (j - J)
      · rw [Nat.add_sub_of_le hjJ] at hsh
        refine hsh.trans_eq ?_
        rw [Nat.cast_sub hjJ, show -c₁ * (j : ℝ) = -c₁ * (J : ℝ) + -c₁ * ((j : ℝ) - (J : ℝ)) by ring,
          Real.exp_add]; ring
      · let k := J + r
        let M_k := scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ)) (z_bar k)
        let rem := Δ (k + 1) - matApp M_k (Δ k)
        have hdiff : α (k + 1) - α k = det2 rem (Y_bar (k + 1)) := by
          have hY1 : Y_bar (k + 1) = matApp M_k (Y_bar k) := by
            change matApp (M_k * scheduleLiftDerivIter A d i₀.val k z₀) Y = _; rw [matApp_mul_eq]
          have hlin : det2 (matApp M_k (Δ k)) (Y_bar (k + 1)) = α k := by
            rw [hY1, det2_matApp_sl2 M_k (scheduleLiftDeriv_det _ _ _ _)]
          have hsub : det2 rem (Y_bar (k + 1)) = det2 (Δ (k + 1)) (Y_bar (k + 1)) -
              det2 (matApp M_k (Δ k)) (Y_bar (k + 1)) := by
            unfold det2 rem; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
          rw [hsub, hlin]
        change |α (k + 1) - α k| ≤ _; rw [hdiff]
        have hY1_le : norm2 (Y_bar (k + 1)) ≤ C * Real.exp (-(χ - η) * (k : ℝ)) :=
          (hY_bd (k + 1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith)) (by linarith))
        calc |det2 rem (Y_bar (k + 1))| ≤ norm2 rem * norm2 (Y_bar (k + 1)) := abs_det2_le _ _
          _ ≤ (|A| * scheduleEntryBound d * K₀ * M * Real.exp (-2 * (χ - η) * (k : ℝ))) *
              (C * Real.exp (-(χ - η) * (k : ℝ))) :=
              mul_le_mul (hrem_step k (Nat.le_add_right J r)) hY1_le (norm2_nonneg _)
                (by have := scheduleEntryBound_nonneg d; positivity)
          _ = _ := by
              dsimp only [k, c₁]; push_cast
              have h1 : -2 * (χ - η) * ((J : ℝ) + (r : ℝ)) + -(χ - η) * ((J : ℝ) + (r : ℝ)) =
                  -(3 * (χ - η)) * (J : ℝ) + -(3 * (χ - η)) * (r : ℝ) := by ring
              calc (|A| * scheduleEntryBound d * K₀ * M * Real.exp (-2 * (χ - η) * ((J : ℝ) + (r : ℝ)))) *
                    (C * Real.exp (-(χ - η) * ((J : ℝ) + (r : ℝ))))
                  = (|A| * scheduleEntryBound d * K₀ * M * C) *
                      (Real.exp (-2 * (χ - η) * ((J : ℝ) + (r : ℝ))) *
                       Real.exp (-(χ - η) * ((J : ℝ) + (r : ℝ)))) := by ring
                _ = (|A| * scheduleEntryBound d * K₀ * M * C) *
                      Real.exp (-(3 * (χ - η)) * (J : ℝ) + -(3 * (χ - η)) * (r : ℝ)) := by
                    rw [← Real.exp_add, h1]
                _ = _ := by rw [Real.exp_add (-(3 * (χ - η)) * (J : ℝ)) (-(3 * (χ - η)) * (r : ℝ))]; ring
    have hβ_j : |β j| ≤ (|A| * scheduleEntryBound d * K₀ * M * C * Real.exp (χ + η)) *
        Real.exp (-c₂ * (j : ℝ)) / (1 - Real.exp (-c₂)) := by
      have hsh := abs_le_of_tendsto_zero_of_step_exp (a := fun r => β (J + r))
        (B := |A| * scheduleEntryBound d * K₀ * M * C * Real.exp (χ + η) * Real.exp (-c₂ * (J : ℝ)))
        (c := c₂) (by have := scheduleEntryBound_nonneg d; positivity) hc₂
        (hβ0.comp ((tendsto_add_atTop_nat J).congr fun r => add_comm r J)) (fun r => ?_) (j - J)
      · rw [Nat.add_sub_of_le hjJ] at hsh
        refine hsh.trans_eq ?_
        have hexp1 : Real.exp (-c₂ * (J : ℝ)) * Real.exp (-c₂ * ((j - J : ℕ) : ℝ)) = Real.exp (-c₂ * (j : ℝ)) := by
          rw [← Real.exp_add, Nat.cast_sub hjJ]; congr 1; ring
        calc (|A| * scheduleEntryBound d * K₀ * M * C * Real.exp (χ + η) * Real.exp (-c₂ * (J : ℝ))) *
              Real.exp (-c₂ * ((j - J : ℕ) : ℝ)) / (1 - Real.exp (-c₂))
            = (|A| * scheduleEntryBound d * K₀ * M * C * Real.exp (χ + η)) *
              (Real.exp (-c₂ * (J : ℝ)) * Real.exp (-c₂ * ((j - J : ℕ) : ℝ))) / (1 - Real.exp (-c₂)) := by ring
          _ = _ := by rw [hexp1]
      · let k := J + r
        let M_k := scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ)) (z_bar k)
        let rem := Δ (k + 1) - matApp M_k (Δ k)
        have hdiff : β (k + 1) - β k = det2 (E_bar (k + 1)) rem := by
          have hE1 : E_bar (k + 1) = matApp M_k (E_bar k) := by
            change matApp (M_k * scheduleLiftDerivIter A d i₀.val k z₀) E = _; rw [matApp_mul_eq]
          have hlin : det2 (E_bar (k + 1)) (matApp M_k (Δ k)) = β k := by
            rw [hE1, det2_matApp_sl2 M_k (scheduleLiftDeriv_det _ _ _ _)]
          have hsub : det2 (E_bar (k + 1)) rem = det2 (E_bar (k + 1)) (Δ (k + 1)) -
              det2 (E_bar (k + 1)) (matApp M_k (Δ k)) := by
            unfold det2 rem; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
          rw [hsub, hlin]
        change |β (k + 1) - β k| ≤ _; rw [hdiff]
        have hE1_le : norm2 (E_bar (k + 1)) ≤ C * Real.exp (χ + η) * Real.exp ((χ + η) * (k : ℝ)) := by
          refine (hE_bd (k + 1)).trans_eq ?_
          push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        calc |det2 (E_bar (k + 1)) rem| ≤ norm2 (E_bar (k + 1)) * norm2 rem := abs_det2_le _ _
          _ ≤ (C * Real.exp (χ + η) * Real.exp ((χ + η) * (k : ℝ))) *
              (|A| * scheduleEntryBound d * K₀ * M * Real.exp (-2 * (χ - η) * (k : ℝ))) :=
              mul_le_mul hE1_le (hrem_step k (Nat.le_add_right J r)) (norm2_nonneg _) (by positivity)
          _ = _ := by
              dsimp only [k, c₂]; push_cast
              have h1 : (χ + η) * ((J : ℝ) + (r : ℝ)) + -2 * (χ - η) * ((J : ℝ) + (r : ℝ)) =
                  -(χ - 3 * η) * (J : ℝ) + -(χ - 3 * η) * (r : ℝ) := by ring
              calc (C * Real.exp (χ + η) * Real.exp ((χ + η) * ((J : ℝ) + (r : ℝ)))) *
                    (|A| * scheduleEntryBound d * K₀ * M * Real.exp (-2 * (χ - η) * ((J : ℝ) + (r : ℝ))))
                  = (|A| * scheduleEntryBound d * K₀ * M * C * Real.exp (χ + η)) *
                      (Real.exp ((χ + η) * ((J : ℝ) + (r : ℝ))) *
                       Real.exp (-2 * (χ - η) * ((J : ℝ) + (r : ℝ)))) := by ring
                _ = (|A| * scheduleEntryBound d * K₀ * M * C * Real.exp (χ + η)) *
                      Real.exp (-(χ - 3 * η) * (J : ℝ) + -(χ - 3 * η) * (r : ℝ)) := by
                    rw [← Real.exp_add, h1]
                _ = _ := by rw [Real.exp_add (-(χ - 3 * η) * (J : ℝ)) (-(χ - 3 * η) * (r : ℝ))]; ring
    have hexp : Δ j = α j • E_bar j + β j • Y_bar j := basis_expand_of_det2_eq_one (hdet_k j) (Δ j)
    have hEj : Real.exp (-c₁ * (j : ℝ)) * Real.exp ((χ + η) * (j : ℝ)) =
        Real.exp (-c₂ * (j : ℝ)) * Real.exp (-(χ - η) * (j : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c₁, c₂]; ring
    have hYj : Real.exp (-c₂ * (j : ℝ)) * Real.exp (-(χ - η) * (j : ℝ)) =
        Real.exp (-c₂ * (j : ℝ)) * Real.exp (-(χ - η) * (j : ℝ)) := rfl
    have h1 : |α j| * norm2 (E_bar j) ≤
        (|A| * scheduleEntryBound d * K₀ * C ^ 2 * (1 / (1 - Real.exp (-c₁)))) *
          M * Real.exp (-c₂ * (j : ℝ)) * Real.exp (-(χ - η) * (j : ℝ)) := by
      calc |α j| * norm2 (E_bar j)
          ≤ ((|A| * scheduleEntryBound d * K₀ * M * C) * Real.exp (-c₁ * (j : ℝ)) / (1 - Real.exp (-c₁))) *
            (C * Real.exp ((χ + η) * (j : ℝ))) :=
            mul_le_mul hα_j (hE_bd j) (norm2_nonneg _)
              (by have : 0 < 1 - Real.exp (-c₁) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
                  have := scheduleEntryBound_nonneg d; positivity)
        _ = (|A| * scheduleEntryBound d * K₀ * C ^ 2 * (1 / (1 - Real.exp (-c₁)))) * M *
            (Real.exp (-c₁ * (j : ℝ)) * Real.exp ((χ + η) * (j : ℝ))) := by ring
        _ = _ := by rw [hEj]; ring
    have h2 : |β j| * norm2 (Y_bar j) ≤
        (|A| * scheduleEntryBound d * K₀ * C ^ 2 * (Real.exp (χ + η) / (1 - Real.exp (-c₂)))) *
          M * Real.exp (-c₂ * (j : ℝ)) * Real.exp (-(χ - η) * (j : ℝ)) := by
      calc |β j| * norm2 (Y_bar j)
          ≤ ((|A| * scheduleEntryBound d * K₀ * M * C * Real.exp (χ + η)) * Real.exp (-c₂ * (j : ℝ)) / (1 - Real.exp (-c₂))) *
            (C * Real.exp (-(χ - η) * (j : ℝ))) :=
            mul_le_mul hβ_j (hY_bd j) (norm2_nonneg _)
              (by have : 0 < 1 - Real.exp (-c₂) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
                  have := scheduleEntryBound_nonneg d; positivity)
        _ = _ := by ring
    have hJ_le : C_con * Real.exp (-c₂ * (j : ℝ)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjJ
        nlinarith [hc₂])) hCcon_nn).trans hJ
    calc norm2 (Δ j) ≤ norm2 (α j • E_bar j) + norm2 (β j • Y_bar j) := by
          conv_lhs => rw [hexp]
          exact norm2_add_le _ _
      _ = |α j| * norm2 (E_bar j) + |β j| * norm2 (Y_bar j) := by rw [norm2_smul, norm2_smul]
      _ ≤ (C_con * Real.exp (-c₂ * (j : ℝ))) * M * Real.exp (-(χ - η) * (j : ℝ)) := by
          dsimp [C_con]; linarith
      _ ≤ (1 / 2) * M * Real.exp (-(χ - η) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ_le hM) (Real.exp_pos _).le
      _ = (M / 2) * Real.exp (-(χ - η) * (j : ℝ)) := by ring
  -- Induction on `m`: `norm2 (Δ J) ≤ (K₀ / 2^m) * exp (-(χ - η) J)`
  have hpow : ∀ m : ℕ, ∀ k : ℕ, J ≤ k →
      norm2 (Δ k) ≤ (K₀ * (1 / 2 : ℝ) ^ m) * Real.exp (-(χ - η) * (k : ℝ)) := by
    intro m; induction m with
    | zero => intro k _; simpa using hΔ_base k
    | succ m ih =>
        intro k hk
        have h := hcontract (K₀ * (1 / 2 : ℝ) ^ m) (by positivity) ih k hk
        refine h.trans_eq ?_; rw [pow_succ]; ring
  have hΔJ0 : norm2 (Δ J) = 0 := by
    have ht : Tendsto (fun m : ℕ => (K₀ * (1 / 2 : ℝ) ^ m) * Real.exp (-(χ - η) * (J : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h1.const_mul K₀).mul_const (Real.exp (-(χ - η) * (J : ℝ)))
    exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun m => hpow m J le_rfl)) (norm2_nonneg _)
  have huJvJ : u J = v J := by
    have hsq : (Δ J).1 ^ 2 + (Δ J).2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hΔJ0
    have h1 : (Δ J).1 = 0 := by nlinarith [sq_nonneg (Δ J).1, sq_nonneg (Δ J).2]
    have h2 : (Δ J).2 = 0 := by nlinarith [sq_nonneg (Δ J).1, sq_nonneg (Δ J).2]
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  have hu0v0 : u 0 = v 0 := by
    have hback : ∀ m : ℕ, u m = v m → u 0 = v 0 := by
      intro m; induction m with
      | zero => exact id
      | succ m ih =>
          intro h
          have h1 := congrArg (scheduleLiftInv A d ((i₀.val : ℤ) + (m : ℤ))) h
          rw [hu_orb m, hv_orb m, scheduleLiftInv_scheduleLift, scheduleLiftInv_scheduleLift] at h1
          exact ih h1
    exact hback J huJvJ
  intro k; induction k with
  | zero => exact hu0v0
  | succ k ih => rw [hu_orb k, hv_orb k, ih]


end SmallParameterStandardMap.R27.Step6
