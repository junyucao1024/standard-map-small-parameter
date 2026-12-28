module

public import SmallParameterStandardMap.Excursions.R07
public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c2a1_InwardShift

@[expose] public section

/-!
# `R18` Step 7b1b2a: Canonical Stable Curve Decaying-Orbit Uniqueness (`R07` L109)

1. Proves `scheduleLift` injectivity, determinant-1 cocycle identity `scheduleLiftIter_proj_and_deriv`,
   and the quadratic MVT difference estimate `scheduleLift_diff_remainder_le`.
2. Proves `canonicalStableCurve_orbit_unique` (`R07` L109): at a regular point
   `IsScheduleRegular A d z E Y χ` with `d₀ * det2 E Y = 1` and `C : CanonicalStableCurve`, any
   real two-sided `scheduleLift` orbit `Z` decaying exponentially forward to `z_n` with
   `d₀ * det2 E_n (Z n - z_n) → τ` satisfies `Z i = C.Γ i τ` for all `i : ℤ`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. `scheduleLift` Injectivity, Cocycle Identity & Quadratic Remainder Bound -/

private lemma normSq2_nn (u : ℝ × ℝ) : 0 ≤ normSq2 u := by unfold normSq2; positivity

private lemma norm2_nn (u : ℝ × ℝ) : 0 ≤ norm2 u := Real.sqrt_nonneg _

private lemma norm2_smul_eq (c : ℝ) (u : ℝ × ℝ) : norm2 (c • u) = |c| * norm2 u := by
  unfold norm2 normSq2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm2_add_le' (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have hu := norm2_nn u; have hv := norm2_nn v
  rw [← Real.sqrt_sq (add_nonneg hu hv)]; apply Real.sqrt_le_sqrt
  have hcs : u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v := by
    have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ normSq2 u * normSq2 v := by
      unfold normSq2; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (normSq2_nn u)] at h1
    exact (le_abs_self _).trans h1
  have hsu : norm2 u ^ 2 = normSq2 u := Real.sq_sqrt (normSq2_nn u)
  have hsv : norm2 v ^ 2 = normSq2 v := Real.sq_sqrt (normSq2_nn v)
  unfold normSq2 at hsu hsv ⊢; dsimp only [Prod.fst_add, Prod.snd_add]; nlinarith

private lemma norm2_sub_le' (u v : ℝ × ℝ) : norm2 (u - v) ≤ norm2 u + norm2 v := by
  have hneg : norm2 (-v) = norm2 v := by unfold norm2 normSq2; simp
  rw [sub_eq_add_neg]; exact (norm2_add_le' u (-v)).trans_eq (by rw [hneg])

private lemma matApp_mul' (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    matApp (A * B) u = matApp A (matApp B u) := by
  ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma det2_matApp' (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp A u) (matApp A v) = A.det * det2 u v := by
  simp [det2, matApp, Matrix.det_fin_two]; ring

private lemma det2_sub_left' (u₁ u₂ v : ℝ × ℝ) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp [det2]; ring

private lemma det2_sub_right' (u v₁ v₂ : ℝ × ℝ) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp [det2]; ring

private lemma abs_det2_le_mul_norm2' (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (normSq2_nn u)] at h1

lemma scheduleLift_left_inv (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    scheduleLiftInv A d i (scheduleLift A d i z) = z := by
  ext <;> simp [scheduleLiftInv, scheduleLift]

lemma scheduleLift_right_inv (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    scheduleLift A d i (scheduleLiftInv A d i z) = z := by
  ext <;> simp [scheduleLift, scheduleLiftInv]

lemma scheduleLift_injective (A : ℝ) (d : SineSchedule) (i : ℤ) :
    Function.Injective (scheduleLift A d i) :=
  Function.LeftInverse.injective (scheduleLift_left_inv A d i)

lemma scheduleLiftDeriv_det_one (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d i z).det = 1 := by
  simp [scheduleLiftDeriv, Matrix.det_fin_two]

lemma scheduleLiftDerivIter_det_one (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℝ × ℝ) :
    (scheduleLiftDerivIter A d i₀ n z).det = 1 := by
  induction n with
  | zero => simp [scheduleLiftDerivIter]
  | succ k ih =>
    simp only [scheduleLiftDerivIter, Matrix.det_mul, scheduleLiftDeriv_det_one, ih, mul_one]

lemma sineSchedule_entry_mod (d : SineSchedule) (k : ℕ) :
    d.entry (k % d.period) = d.entry k := by
  cases d with
  | constant => rfl
  | alternating γ =>
    simp only [SineSchedule.entry, SineSchedule.period, Nat.mod_mod]

lemma radianLiftProj_scheduleLift (A : ℝ) (d : SineSchedule) (i : ℕ) (z : ℝ × ℝ) :
    radianLiftProj (scheduleLift A d (i : ℤ) z) =
      (scheduleMap A d (⟨i % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj z)).2 := by
  dsimp only [radianLiftProj, scheduleLift, scheduleMap]
  refine Prod.ext ?_ rfl
  dsimp only
  have hnat : ((i : ℤ)).natAbs = i := Int.natAbs_natCast i
  rw [hnat, sineSchedule_entry_mod, sineRad_coe,
    show 2 * z.1 + A * d.entry i * Real.sin z.1 - z.2 =
      z.1 + z.1 - z.2 + A * d.entry i * Real.sin z.1 by ring,
    QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]

lemma scheduleLiftIter_proj_and_deriv (A : ℝ) (d : SineSchedule)
    {z : Fin d.period × RadianTorus} {z_lift : ℝ × ℝ} (hz : radianLiftProj z_lift = z.2) (n : ℕ) :
    ((scheduleMap A d)^[n] z).1.val = (z.1.val + n) % d.period ∧
    radianLiftProj (scheduleLiftIter A d z.1.val n z_lift) = ((scheduleMap A d)^[n] z).2 ∧
    scheduleLiftDerivIter A d z.1.val n z_lift =
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n := by
  induction n with
  | zero =>
    refine ⟨by simp [Nat.mod_eq_of_lt z.1.isLt], hz, rfl⟩
  | succ k ih =>
    obtain ⟨hidx, hproj, hder⟩ := ih
    rw [Function.iterate_succ_apply', scheduleLiftIter, scheduleLiftDerivIter]
    change (scheduleMap A d ((scheduleMap A d)^[k] z)).1.val = _ ∧ _ ∧
      _ = scheduleDerivMat A d ((scheduleMap A d)^[k] z) *
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z k
    have hidx_eq : ((scheduleMap A d)^[k] z).1 = ⟨(z.1.val + k) % d.period, Nat.mod_lt _ d.period_pos⟩ :=
      Fin.ext hidx
    have hnext_idx : (scheduleMap A d ((scheduleMap A d)^[k] z)).1.val = (z.1.val + (k + 1)) % d.period := by
      dsimp only [scheduleMap]; rw [hidx, Nat.mod_add_mod, Nat.add_assoc]
    have hcast : (z.1.val : ℤ) + (k : ℤ) = ((z.1.val + k : ℕ) : ℤ) := by push_cast; rfl
    have hnext_proj : radianLiftProj (scheduleLift A d ((z.1.val : ℤ) + (k : ℤ)) (scheduleLiftIter A d z.1.val k z_lift)) =
        (scheduleMap A d ((scheduleMap A d)^[k] z)).2 := by
      rw [hcast, radianLiftProj_scheduleLift, hproj, ← hidx_eq]
    have hstep_der : scheduleLiftDeriv A d ((z.1.val : ℤ) + (k : ℤ)) (scheduleLiftIter A d z.1.val k z_lift) =
        scheduleDerivMat A d ((scheduleMap A d)^[k] z) := by
      dsimp only [scheduleLiftDeriv, scheduleDerivMat]
      have hq : cosRad (((scheduleMap A d)^[k] z).2).1 = Real.cos (scheduleLiftIter A d z.1.val k z_lift).1 := by
        rw [← hproj]; dsimp only [radianLiftProj]; exact cosRad_coe _
      have he : d.entry (((z.1.val : ℤ) + (k : ℤ)).natAbs) = d.entry ((scheduleMap A d)^[k] z).1.val := by
        rw [hcast, Int.natAbs_natCast, hidx, sineSchedule_entry_mod]
      rw [hq, he]
    exact ⟨hnext_idx, hnext_proj, by rw [hstep_der, hder]⟩

/-- Elementary MVT quadratic remainder estimate for `sin`:
`|sin a - sin b - cos c * (a - b)| ≤ (|a - c| + |b - c|) * |a - b|`. -/
lemma sin_sub_sin_sub_cos_mul_le (a b c : ℝ) :
    |Real.sin a - Real.sin b - Real.cos c * (a - b)| ≤ (|a - c| + |b - c|) * |a - b| := by
  have hcos_lip : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ |x - y| := fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul x y
  rcases eq_or_ne a b with rfl | hne
  · simp
  · have haux : ∀ x y : ℝ, x < y →
        |Real.sin y - Real.sin x - Real.cos c * (y - x)| ≤ (|x - c| + |y - c|) * |y - x| := fun x y hxy => by
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hxy
        (Real.continuous_sin.continuousOn) (fun t _ => Real.hasDerivAt_sin t)
      have hsub : Real.sin y - Real.sin x = Real.cos ξ * (y - x) := by
        have hne' : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
        field_simp [hne'] at hξ_eq; linarith
      rw [hsub, ← sub_mul, abs_mul]
      have hξ_dist : |ξ - c| ≤ |x - c| + |y - c| := by
        rw [abs_le]
        exact ⟨by linarith [hξ_mem.1, neg_abs_le (x - c), abs_nonneg (y - c)],
          by linarith [hξ_mem.2, le_abs_self (y - c), abs_nonneg (x - c)]⟩
      exact mul_le_mul_of_nonneg_right ((hcos_lip ξ c).trans hξ_dist) (abs_nonneg _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := haux a b hlt
      have hrew1 : |Real.sin a - Real.sin b - Real.cos c * (a - b)| =
          |Real.sin b - Real.sin a - Real.cos c * (b - a)| := by
        rw [← abs_neg]; congr 1; ring
      rw [hrew1, abs_sub_comm a b]; exact h
    · have h := haux b a hgt
      rwa [add_comm |b - c| |a - c|] at h

/-- Difference of `scheduleLift` linearized at a third reference point `z`. -/
lemma scheduleLift_diff_remainder_le (A : ℝ) (d : SineSchedule) (i : ℤ) (x y z : ℝ × ℝ) :
    norm2 (scheduleLift A d i x - scheduleLift A d i y -
        matApp (scheduleLiftDeriv A d i z) (x - y)) ≤
      |A * d.entry i.natAbs| * (norm2 (x - z) + norm2 (y - z)) * norm2 (x - y) := by
  have heq : scheduleLift A d i x - scheduleLift A d i y -
      matApp (scheduleLiftDeriv A d i z) (x - y) =
      (A * d.entry i.natAbs * (Real.sin x.1 - Real.sin y.1 - Real.cos z.1 * (x.1 - y.1)), 0) := by
    ext
    · simp [scheduleLift, scheduleLiftDeriv, matApp]; ring
    · simp [scheduleLift, scheduleLiftDeriv, matApp]
  rw [heq]
  have hnorm_fst : ∀ r : ℝ, norm2 (r, (0 : ℝ)) = |r| := fun r => by
    unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]
  rw [hnorm_fst, abs_mul]
  have hfst_le : ∀ u : ℝ × ℝ, |u.1| ≤ norm2 u := fun u => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg u.2])
  have h1 := sin_sub_sin_sub_cos_mul_le x.1 y.1 z.1
  calc |A * d.entry i.natAbs| * |Real.sin x.1 - Real.sin y.1 - Real.cos z.1 * (x.1 - y.1)|
      ≤ |A * d.entry i.natAbs| * ((|x.1 - z.1| + |y.1 - z.1|) * |x.1 - y.1|) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |A * d.entry i.natAbs| * ((norm2 (x - z) + norm2 (y - z)) * norm2 (x - y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (add_le_add (hfst_le (x - z)) (hfst_le (y - z))) (hfst_le (x - y))
            (abs_nonneg _) (add_nonneg (norm2_nn _) (norm2_nn _)))
          (abs_nonneg _)
    _ = |A * d.entry i.natAbs| * (norm2 (x - z) + norm2 (y - z)) * norm2 (x - y) := by ring

/-! ## 2. Exponential-Decay Bootstrap & Tail-Contraction Helpers -/

private lemma norm2_le_exp_of_log_tendsto {f : ℕ → ℝ} {L η : ℝ} (hη : 0 < η)
    (hf_pos : ∀ n, 0 ≤ f n) (hlim : Tendsto (fun n : ℕ => Real.log (f n) / (n : ℝ)) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, f n ≤ C * Real.exp ((L + η) * (n : ℝ)) := by
  have hev := hlim.eventually (Iio_mem_nhds (by linarith : L < L + η))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let C : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), f k * Real.exp (-(L + η) * (k : ℝ))
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), f k * Real.exp (-(L + η) * (k : ℝ)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hf_pos k) (Real.exp_pos _).le
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun n => ?_⟩
  by_cases hn : N + 1 ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlt := hN n (by omega)
    by_cases hf0 : f n = 0
    · rw [hf0]; positivity
    · have hfp : 0 < f n := lt_of_le_of_ne (hf_pos n) (Ne.symm hf0)
      have hlog : Real.log (f n) < (L + η) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlt
      calc f n = Real.exp (Real.log (f n)) := (Real.exp_log hfp).symm
        _ ≤ Real.exp ((L + η) * (n : ℝ)) := Real.exp_le_exp.mpr hlog.le
        _ ≤ C * Real.exp ((L + η) * (n : ℝ)) := le_mul_of_one_le_left (Real.exp_pos _).le (by dsimp only [C]; linarith)
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle_sum : f n * Real.exp (-(L + η) * (n : ℝ)) ≤ C := by
      have h1 : f n * Real.exp (-(L + η) * (n : ℝ)) ≤
          ∑ k ∈ Finset.range (N + 1), f k * Real.exp (-(L + η) * (k : ℝ)) :=
        Finset.single_le_sum (f := fun k => f k * Real.exp (-(L + η) * (k : ℝ)))
          (fun k _ => mul_nonneg (hf_pos k) (Real.exp_pos _).le) hmem
      dsimp only [C]; linarith
    calc f n = (f n * Real.exp (-(L + η) * (n : ℝ))) * Real.exp ((L + η) * (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, show -(L + η) * (n : ℝ) + (L + η) * (n : ℝ) = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ C * Real.exp ((L + η) * (n : ℝ)) := mul_le_mul_of_nonneg_right hle_sum (Real.exp_pos _).le

private lemma tsum_exp_neg_shift {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Summable (fun k : ℕ => Real.exp (-α * ((n + k : ℕ) : ℝ))) ∧
    ∑' k : ℕ, Real.exp (-α * ((n + k : ℕ) : ℝ)) = Real.exp (-α * (n : ℝ)) / (1 - Real.exp (-α)) := by
  let r : ℝ := Real.exp (-α)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew : (fun k : ℕ => Real.exp (-α * ((n + k : ℕ) : ℝ))) =
      fun k => Real.exp (-α * (n : ℝ)) * r ^ k := funext fun k => by
    dsimp only [r]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hrew]
  refine ⟨(summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, div_eq_mul_inv]

private lemma abs_le_tsum_of_tendsto_zero {a d_inc : ℕ → ℝ}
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
    have h1 : Tendsto (fun N : ℕ => |a n - a (n + N)|) atTop (𝓝 |a n - 0|) :=
      (tendsto_const_nhds.sub hlim_sh).abs
    simpa only [sub_zero] using h1
  exact le_of_tendsto hlim_sub (Eventually.of_forall hpart)

/-- Abstract decay-bootstrap + tail-contraction engine for `w_n = a_n E_n + b_n Y_n`:
if `|a_{j+1} - a_j| ≤ Ca * e^{-(β₀ + χ - η) j} * ‖w_j‖` and `|b_{j+1} - b_j| ≤ Cb * e^{(χ + η - β₀) j} * ‖w_j‖`,
with `‖E_n‖ ≤ CE e^{(χ+η) n}`, `‖Y_n‖ ≤ CY e^{(-χ+η) n}`, `a_n → 0`, `b_n → 0`, and initial decay `e^{-β₀ n}`,
then `w_n = 0` for all sufficiently large `n`. -/
private lemma vanishing_of_hyperbolic_coord_contraction
    {β₀ χ η CE CY Ca Cb C0 : ℝ} {w_n E_n Y_n : ℕ → ℝ × ℝ} {a_n b_n : ℕ → ℝ}
    (hβ₀ : 0 < β₀) (_hχ : 0 < χ) (hη : 0 < η) (hη_β : 8 * η ≤ β₀) (hη_χ : 32 * η ≤ χ)
    (hCE : 0 < CE) (hCY : 0 < CY) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hC0 : 0 ≤ C0)
    (hw_dec : ∀ n, w_n n = a_n n • E_n n + b_n n • Y_n n)
    (hE_le : ∀ n, norm2 (E_n n) ≤ CE * Real.exp ((χ + η) * (n : ℝ)))
    (hY_le : ∀ n, norm2 (Y_n n) ≤ CY * Real.exp ((-χ + η) * (n : ℝ)))
    (ha_inc : ∀ j, |a_n (j + 1) - a_n j| ≤ Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * norm2 (w_n j))
    (hb_inc : ∀ j, |b_n (j + 1) - b_n j| ≤ Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * norm2 (w_n j))
    (ha_lim : Tendsto a_n atTop (𝓝 0)) (hb_lim : Tendsto b_n atTop (𝓝 0))
    (hw_init : ∀ n, norm2 (w_n n) ≤ C0 * Real.exp (-β₀ * (n : ℝ))) :
    ∃ N₀ : ℕ, norm2 (w_n N₀) = 0 := by
  let r_star : ℝ := χ - 2 * η
  -- Step A: Bootstrap decay rate up to `r_star = χ - 2 * η`
  have hboot : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      norm2 (w_n n) ≤ M * Real.exp (-min r_star (((k + 1 : ℕ) : ℝ) * (β₀ / 2)) * (n : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨C0, hC0, fun n => (hw_init n).trans ?_⟩
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
      have hle : min r_star (((0 + 1 : ℕ) : ℝ) * (β₀ / 2)) ≤ β₀ := (min_le_right _ _).trans (by norm_num; linarith)
      nlinarith
    | succ k ih =>
      obtain ⟨M, hM, hwM⟩ := ih
      let r : ℝ := min r_star (((k + 1 : ℕ) : ℝ) * (β₀ / 2))
      let r' : ℝ := min r_star (((k + 2 : ℕ) : ℝ) * (β₀ / 2))
      have hr_nn : 0 ≤ r := le_min (by dsimp [r_star]; linarith) (by positivity)
      have hr'_le1 : r' ≤ r + β₀ / 2 := by
        dsimp only [r, r']
        by_cases h1 : r_star ≤ ((k + 1 : ℕ) : ℝ) * (β₀ / 2)
        · rw [min_eq_left h1]; exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right (le_of_not_ge h1)]
          exact (min_le_right _ _).trans (by push_cast; linarith)
      have hr'_le2 : r' ≤ r_star := min_le_left _ _
      let α_a : ℝ := β₀ + r + χ - η
      have hα_a : 0 < α_a := by dsimp only [α_a]; linarith
      have h1a : 0 < 1 - Real.exp (-α_a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have ha_t : ∀ j, |a_n (j + 1) - a_n j| ≤ (Ca * M) * Real.exp (-α_a * (j : ℝ)) := fun j => by
        calc |a_n (j + 1) - a_n j| ≤ Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * (M * Real.exp (-r * (j : ℝ))) :=
              (ha_inc j).trans (mul_le_mul_of_nonneg_left (hwM j) (by positivity))
          _ = (Ca * M) * Real.exp (-α_a * (j : ℝ)) := by
              rw [show Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * (M * Real.exp (-r * (j : ℝ))) =
                (Ca * M) * (Real.exp (-(β₀ + χ - η) * (j : ℝ)) * Real.exp (-r * (j : ℝ))) by ring, ← Real.exp_add]
              congr 2; dsimp only [α_a]; ring
      let M_a : ℝ := CE * (Ca * M) / (1 - Real.exp (-α_a))
      have hMa_nn : 0 ≤ M_a := div_nonneg (by positivity) h1a.le
      have haE : ∀ n, norm2 (a_n n • E_n n) ≤ M_a * Real.exp (-r' * (n : ℝ)) := fun n => by
        have hsum_a : Summable (fun j : ℕ => (Ca * M) * Real.exp (-α_a * (j : ℝ))) := by
          simpa only [Nat.zero_add] using (tsum_exp_neg_shift hα_a 0).1.mul_left (Ca * M)
        have han := abs_le_tsum_of_tendsto_zero ha_lim ha_t hsum_a n
        rw [tsum_mul_left, (tsum_exp_neg_shift hα_a n).2] at han
        rw [norm2_smul_eq]
        calc |a_n n| * norm2 (E_n n)
            ≤ ((Ca * M) * (Real.exp (-α_a * (n : ℝ)) / (1 - Real.exp (-α_a)))) * (CE * Real.exp ((χ + η) * (n : ℝ))) :=
              mul_le_mul han (hE_le n) (norm2_nn _) (mul_nonneg (mul_nonneg hCa hM) (div_nonneg (Real.exp_pos _).le h1a.le))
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
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hMa_nn
      let γ_b : ℝ := χ + η - β₀ - r
      have hb_t : ∀ j, |b_n (j + 1) - b_n j| ≤ (Cb * M) * Real.exp (γ_b * (j : ℝ)) := fun j => by
        calc |b_n (j + 1) - b_n j| ≤ Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * (M * Real.exp (-r * (j : ℝ))) :=
              (hb_inc j).trans (mul_le_mul_of_nonneg_left (hwM j) (by positivity))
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
        · refine ⟨η⁻¹, inv_nonneg.mpr hη.le, fun n => ?_⟩
          have hsum_le : ∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ)) ≤ (n : ℝ) :=
            (Finset.sum_le_sum fun j _ => Real.exp_le_one_iff.mpr (by nlinarith)).trans (by simp)
          have hn_exp : (n : ℝ) ≤ η⁻¹ * Real.exp (η * (n : ℝ)) := by
            have h1 := Real.add_one_le_exp (η * (n : ℝ))
            calc (n : ℝ) = η⁻¹ * (η * (n : ℝ)) := by field_simp [hη.ne']
              _ ≤ η⁻¹ * Real.exp (η * (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hη.le)
          calc (∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ))) * Real.exp ((-χ + η) * (n : ℝ))
              ≤ (η⁻¹ * Real.exp (η * (n : ℝ))) * Real.exp ((-χ + η) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (hsum_le.trans hn_exp) (Real.exp_pos _).le
            _ = η⁻¹ * Real.exp (-r_star * (n : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [r_star]; ring
            _ ≤ η⁻¹ * Real.exp (-r' * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hη.le)
        · push Not at hγ
          have hgt1 : 1 < Real.exp γ_b := Real.one_lt_exp_iff.mpr hγ
          refine ⟨(Real.exp γ_b - 1)⁻¹, inv_nonneg.mpr (by linarith), fun n => ?_⟩
          have hsum_eq : ∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ)) =
              (Real.exp (γ_b * (n : ℝ)) - 1) / (Real.exp γ_b - 1) := by
            have hrw : (fun j : ℕ => Real.exp (γ_b * (j : ℝ))) = fun j => (Real.exp γ_b) ^ j :=
              funext fun j => by rw [← Real.exp_natCast_mul]; congr 1; ring
            rw [hrw, geom_sum_eq hgt1.ne', ← Real.exp_natCast_mul]; congr 2; ring
          rw [hsum_eq, div_eq_mul_inv]
          calc (Real.exp (γ_b * (n : ℝ)) - 1) * (Real.exp γ_b - 1)⁻¹ * Real.exp ((-χ + η) * (n : ℝ))
              ≤ Real.exp (γ_b * (n : ℝ)) * (Real.exp γ_b - 1)⁻¹ * Real.exp ((-χ + η) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by linarith)))
                  (Real.exp_pos _).le
            _ = (Real.exp γ_b - 1)⁻¹ * Real.exp (-(β₀ + r - 2 * η) * (n : ℝ)) := by
                rw [mul_comm (Real.exp (γ_b * (n : ℝ))), mul_assoc, ← Real.exp_add]
                congr 2; dsimp only [γ_b]; ring
            _ ≤ (Real.exp γ_b - 1)⁻¹ * Real.exp (-r' * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr (by linarith))
      obtain ⟨Cs, hCs_nn, hCs⟩ := hgeom
      let M_b : ℝ := CY * (|b_n 0| + Cb * M * Cs)
      have hbY : ∀ n, norm2 (b_n n • Y_n n) ≤ M_b * Real.exp (-r' * (n : ℝ)) := fun n => by
        rw [norm2_smul_eq]
        have h0_exp : Real.exp ((-χ + η) * (n : ℝ)) ≤ Real.exp (-r' * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by dsimp only [r_star] at hr'_le2; nlinarith)
        calc |b_n n| * norm2 (Y_n n)
            ≤ (|b_n 0| + Cb * M * ∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ))) *
              (CY * Real.exp ((-χ + η) * (n : ℝ))) :=
              mul_le_mul (hbn_tel n) (hY_le n) (norm2_nn _) (add_nonneg (abs_nonneg _)
                (mul_nonneg (mul_nonneg hCb hM) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)))
          _ = CY * |b_n 0| * Real.exp ((-χ + η) * (n : ℝ)) +
              CY * (Cb * M) * ((∑ j ∈ Finset.range n, Real.exp (γ_b * (j : ℝ))) * Real.exp ((-χ + η) * (n : ℝ))) := by ring
          _ ≤ CY * |b_n 0| * Real.exp (-r' * (n : ℝ)) + CY * (Cb * M) * (Cs * Real.exp (-r' * (n : ℝ))) :=
              add_le_add (mul_le_mul_of_nonneg_left h0_exp (by positivity))
                (mul_le_mul_of_nonneg_left (hCs n) (by positivity))
          _ = M_b * Real.exp (-r' * (n : ℝ)) := by dsimp only [M_b]; ring
      refine ⟨M_a + M_b, add_nonneg hMa_nn (by positivity), fun n => ?_⟩
      rw [hw_dec n]
      calc norm2 (a_n n • E_n n + b_n n • Y_n n)
          ≤ norm2 (a_n n • E_n n) + norm2 (b_n n • Y_n n) := norm2_add_le' _ _
        _ ≤ M_a * Real.exp (-r' * (n : ℝ)) + M_b * Real.exp (-r' * (n : ℝ)) := add_le_add (haE n) (hbY n)
        _ = (M_a + M_b) * Real.exp (-r' * (n : ℝ)) := by ring
  -- Extract decay at `r_star = χ - 2 * η`
  obtain ⟨M_star, hM_star, hw_star⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, norm2 (w_n n) ≤ M * Real.exp (-r_star * (n : ℝ)) := by
    let k₀ : ℕ := Nat.ceil (r_star / (β₀ / 2))
    obtain ⟨M, hM, hM_le⟩ := hboot k₀
    have hmin_eq : min r_star (((k₀ + 1 : ℕ) : ℝ) * (β₀ / 2)) = r_star :=
      min_eq_left (by
        have h1 : r_star ≤ (k₀ : ℝ) * (β₀ / 2) := (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
        push_cast; linarith)
    rw [hmin_eq] at hM_le; exact ⟨M, hM, hM_le⟩
  -- Step B: Tail contraction at rate `r_star` gives `S ≤ S / 2`, hence `S = 0`
  let α_a : ℝ := β₀ + r_star + χ - η
  let α_b : ℝ := β₀ + r_star - χ - η
  have hα_a : 0 < α_a := by dsimp only [α_a, r_star]; linarith
  have hα_b : 0 < α_b := by dsimp only [α_b, r_star]; linarith
  have h1a : 0 < 1 - Real.exp (-α_a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1b : 0 < 1 - Real.exp (-α_b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C_con : ℝ := CE * Ca / (1 - Real.exp (-α_a)) + CY * Cb / (1 - Real.exp (-α_b))
  have hC_con_nn : 0 ≤ C_con := add_nonneg (div_nonneg (mul_nonneg hCE.le hCa) h1a.le)
    (div_nonneg (mul_nonneg hCY.le hCb) h1b.le)
  have hdecay_con : Tendsto (fun N : ℕ => C_con * (Real.exp (-(β₀ - 2 * η))) ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).const_mul C_con
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hdecay_con.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hcon_half : C_con * Real.exp (-(β₀ - 2 * η) * (N₀ : ℝ)) ≤ 1 / 2 := by
    have h := (hN₀ N₀ le_rfl).le
    rwa [← Real.exp_natCast_mul, show (N₀ : ℝ) * -(β₀ - 2 * η) = -(β₀ - 2 * η) * (N₀ : ℝ) by ring] at h
  let s_val (n : ℕ) : ℝ := Real.exp (r_star * (n : ℝ)) * norm2 (w_n n)
  have hs_le_M : ∀ n, s_val n ≤ M_star := fun n => by
    dsimp only [s_val]
    calc Real.exp (r_star * (n : ℝ)) * norm2 (w_n n)
        ≤ Real.exp (r_star * (n : ℝ)) * (M_star * Real.exp (-r_star * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hw_star n) (Real.exp_pos _).le
      _ = M_star := by rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
  let S : ℝ := ⨆ n : ℕ, s_val (N₀ + n)
  have hbdd : BddAbove (range fun n : ℕ => s_val (N₀ + n)) := ⟨M_star, by rintro _ ⟨n, rfl⟩; exact hs_le_M _⟩
  have hS_nn : 0 ≤ S := le_trans (mul_nonneg (Real.exp_pos _).le (norm2_nn _)) (le_ciSup hbdd 0)
  have hs_le_S : ∀ n, N₀ ≤ n → norm2 (w_n n) ≤ S * Real.exp (-r_star * (n : ℝ)) := fun n hn => by
    have h1 : s_val n ≤ S := by rw [show n = N₀ + (n - N₀) by omega]; exact le_ciSup hbdd (n - N₀)
    dsimp only [s_val] at h1
    calc norm2 (w_n n) = (Real.exp (r_star * (n : ℝ)) * norm2 (w_n n)) * Real.exp (-r_star * (n : ℝ)) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
      _ ≤ S * Real.exp (-r_star * (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hS_half : S ≤ (1 / 2) * S := by
    refine ciSup_le fun m => ?_
    let n := N₀ + m
    have ha_t : ∀ j, |a_n (N₀ + j + 1) - a_n (N₀ + j)| ≤ (Ca * S) * Real.exp (-α_a * ((N₀ + j : ℕ) : ℝ)) := fun j => by
      calc |a_n (N₀ + j + 1) - a_n (N₀ + j)|
          ≤ Ca * Real.exp (-(β₀ + χ - η) * ((N₀ + j : ℕ) : ℝ)) * (S * Real.exp (-r_star * ((N₀ + j : ℕ) : ℝ))) :=
            (ha_inc _).trans (mul_le_mul_of_nonneg_left (hs_le_S _ (Nat.le_add_right N₀ j)) (by positivity))
        _ = (Ca * S) * Real.exp (-α_a * ((N₀ + j : ℕ) : ℝ)) := by
            rw [show Ca * Real.exp (-(β₀ + χ - η) * ((N₀ + j : ℕ) : ℝ)) * (S * Real.exp (-r_star * ((N₀ + j : ℕ) : ℝ))) =
              (Ca * S) * (Real.exp (-(β₀ + χ - η) * ((N₀ + j : ℕ) : ℝ)) * Real.exp (-r_star * ((N₀ + j : ℕ) : ℝ))) by ring,
              ← Real.exp_add]; congr 2; dsimp only [α_a]; ring
    have hb_t : ∀ j, |b_n (N₀ + j + 1) - b_n (N₀ + j)| ≤ (Cb * S) * Real.exp (-α_b * ((N₀ + j : ℕ) : ℝ)) := fun j => by
      calc |b_n (N₀ + j + 1) - b_n (N₀ + j)|
          ≤ Cb * Real.exp ((χ + η - β₀) * ((N₀ + j : ℕ) : ℝ)) * (S * Real.exp (-r_star * ((N₀ + j : ℕ) : ℝ))) :=
            (hb_inc _).trans (mul_le_mul_of_nonneg_left (hs_le_S _ (Nat.le_add_right N₀ j)) (by positivity))
        _ = (Cb * S) * Real.exp (-α_b * ((N₀ + j : ℕ) : ℝ)) := by
            rw [show Cb * Real.exp ((χ + η - β₀) * ((N₀ + j : ℕ) : ℝ)) * (S * Real.exp (-r_star * ((N₀ + j : ℕ) : ℝ))) =
              (Cb * S) * (Real.exp ((χ + η - β₀) * ((N₀ + j : ℕ) : ℝ)) * Real.exp (-r_star * ((N₀ + j : ℕ) : ℝ))) by ring,
              ← Real.exp_add]; congr 2; dsimp only [α_b]; ring
    have ha_lim_sh : Tendsto (fun j => a_n (N₀ + j)) atTop (𝓝 0) :=
      (ha_lim.comp (tendsto_add_atTop_nat N₀)).congr fun j => by simp [Nat.add_comm]
    have hb_lim_sh : Tendsto (fun j => b_n (N₀ + j)) atTop (𝓝 0) :=
      (hb_lim.comp (tendsto_add_atTop_nat N₀)).congr fun j => by simp [Nat.add_comm]
    have han := abs_le_tsum_of_tendsto_zero ha_lim_sh (fun j => by simpa only [Nat.add_assoc] using ha_t j)
      ((tsum_exp_neg_shift hα_a N₀).1.mul_left _) m
    have hbn := abs_le_tsum_of_tendsto_zero hb_lim_sh (fun j => by simpa only [Nat.add_assoc] using hb_t j)
      ((tsum_exp_neg_shift hα_b N₀).1.mul_left _) m
    simp_rw [← Nat.add_assoc] at han hbn
    rw [tsum_mul_left, (tsum_exp_neg_shift hα_a n).2] at han
    rw [tsum_mul_left, (tsum_exp_neg_shift hα_b n).2] at hbn
    have haE : Real.exp (r_star * (n : ℝ)) * norm2 (a_n n • E_n n) ≤
        (CE * Ca / (1 - Real.exp (-α_a))) * Real.exp (-(β₀ - 2 * η) * (n : ℝ)) * S := by
      rw [norm2_smul_eq]
      calc Real.exp (r_star * (n : ℝ)) * (|a_n n| * norm2 (E_n n))
          ≤ Real.exp (r_star * (n : ℝ)) *
            ((Ca * S * (Real.exp (-α_a * (n : ℝ)) / (1 - Real.exp (-α_a)))) * (CE * Real.exp ((χ + η) * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul han (hE_le n) (norm2_nn _)
              (mul_nonneg (mul_nonneg hCa hS_nn) (div_nonneg (Real.exp_pos _).le h1a.le))) (Real.exp_pos _).le
        _ = _ := by
            dsimp only [α_a]; rw [div_eq_mul_inv, div_eq_mul_inv]
            have hexp : Real.exp (r_star * (n : ℝ)) * Real.exp (-(β₀ + r_star + χ - η) * (n : ℝ)) *
                Real.exp ((χ + η) * (n : ℝ)) = Real.exp (-(β₀ - 2 * η) * (n : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc Real.exp (r_star * (n : ℝ)) * (Ca * S * (Real.exp (-(β₀ + r_star + χ - η) * (n : ℝ)) *
                    (1 - Real.exp (-(β₀ + r_star + χ - η)))⁻¹) * (CE * Real.exp ((χ + η) * (n : ℝ))))
                = CE * Ca * (1 - Real.exp (-(β₀ + r_star + χ - η)))⁻¹ * S *
                  (Real.exp (r_star * (n : ℝ)) * Real.exp (-(β₀ + r_star + χ - η) * (n : ℝ)) *
                    Real.exp ((χ + η) * (n : ℝ))) := by ring
              _ = _ := by rw [hexp]; ring
    have hbY : Real.exp (r_star * (n : ℝ)) * norm2 (b_n n • Y_n n) ≤
        (CY * Cb / (1 - Real.exp (-α_b))) * Real.exp (-(β₀ - 2 * η) * (n : ℝ)) * S := by
      rw [norm2_smul_eq]
      calc Real.exp (r_star * (n : ℝ)) * (|b_n n| * norm2 (Y_n n))
          ≤ Real.exp (r_star * (n : ℝ)) *
            ((Cb * S * (Real.exp (-α_b * (n : ℝ)) / (1 - Real.exp (-α_b)))) * (CY * Real.exp ((-χ + η) * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hbn (hY_le n) (norm2_nn _)
              (mul_nonneg (mul_nonneg hCb hS_nn) (div_nonneg (Real.exp_pos _).le h1b.le))) (Real.exp_pos _).le
        _ = _ := by
            dsimp only [α_b]; rw [div_eq_mul_inv, div_eq_mul_inv]
            have hexp : Real.exp (r_star * (n : ℝ)) * Real.exp (-(β₀ + r_star - χ - η) * (n : ℝ)) *
                Real.exp ((-χ + η) * (n : ℝ)) = Real.exp (-(β₀ - 2 * η) * (n : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc Real.exp (r_star * (n : ℝ)) * (Cb * S * (Real.exp (-(β₀ + r_star - χ - η) * (n : ℝ)) *
                    (1 - Real.exp (-(β₀ + r_star - χ - η)))⁻¹) * (CY * Real.exp ((-χ + η) * (n : ℝ))))
                = CY * Cb * (1 - Real.exp (-(β₀ + r_star - χ - η)))⁻¹ * S *
                  (Real.exp (r_star * (n : ℝ)) * Real.exp (-(β₀ + r_star - χ - η) * (n : ℝ)) *
                    Real.exp ((-χ + η) * (n : ℝ))) := by ring
              _ = _ := by rw [hexp]; ring
    have hexp_n : Real.exp (-(β₀ - 2 * η) * (n : ℝ)) ≤ Real.exp (-(β₀ - 2 * η) * (N₀ : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hNn : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_right N₀ m
      nlinarith [hη_β]
    dsimp only [s_val]; change Real.exp (r_star * (n : ℝ)) * norm2 (w_n n) ≤ _
    rw [hw_dec n]
    calc Real.exp (r_star * (n : ℝ)) * norm2 (a_n n • E_n n + b_n n • Y_n n)
        ≤ Real.exp (r_star * (n : ℝ)) * norm2 (a_n n • E_n n) +
          Real.exp (r_star * (n : ℝ)) * norm2 (b_n n • Y_n n) := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm2_add_le' _ _) (Real.exp_pos _).le
      _ ≤ C_con * Real.exp (-(β₀ - 2 * η) * (n : ℝ)) * S := by have := add_le_add haE hbY; dsimp only [C_con]; linarith
      _ ≤ (C_con * Real.exp (-(β₀ - 2 * η) * (N₀ : ℝ))) * S :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_n hC_con_nn) hS_nn
      _ ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hcon_half hS_nn
  have hS0 : S = 0 := by linarith
  exact ⟨N₀, le_antisymm (by have := hs_le_S N₀ le_rfl; rwa [hS0, zero_mul] at this) (norm2_nn _)⟩

/-! ## 3. Main Theorem: Pointwise Decaying-Orbit Uniqueness (`R07` L109) -/

/-- Pointwise decaying-orbit uniqueness for `CanonicalStableCurve` (`R07` L109):
at a regular point `(A, d, z, E, Y, χ)` with `d₀ * det2 E Y = 1`, any real two-sided `scheduleLift`
orbit `Z : ℤ → ℝ × ℝ` with forward exponential decay to `scheduleLiftIter A d z.1.val n z_lift`
and asymptotic bracket `d₀ * det2 E_n (Z n - z_n) → τ` agrees identically with `C.Γ · τ`. -/
theorem canonicalStableCurve_orbit_unique {A d₀ χ τ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ}
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀)
    {Z : ℤ → ℝ × ℝ}
    (hZ_orb : ∀ i : ℤ, Z (i + 1) = scheduleLift A d ((z.1.val : ℤ) + i) (Z i))
    (hZ_dec : ∃ β : ℝ, 0 < β ∧ ∃ C₀ : ℝ, ∀ n : ℕ,
      norm2 (Z n - scheduleLiftIter A d z.1.val n z_lift) ≤ C₀ * Real.exp (-β * (n : ℝ)))
    (hZ_norm : Tendsto (fun n : ℕ =>
      d₀ * det2 (matApp (scheduleLiftDerivIter A d z.1.val n z_lift) E)
        (Z n - scheduleLiftIter A d z.1.val n z_lift)) atTop (𝓝 τ)) :
    ∀ i : ℤ, Z i = C.Γ i τ := by
  have hχ : 0 < χ := hreg.1
  have hproj_der := fun n => scheduleLiftIter_proj_and_deriv A d hz n
  obtain ⟨β₁, hβ₁, C₁, hZ_bound⟩ := hZ_dec
  obtain ⟨β₂, hβ₂, C₂, hΓ_bound⟩ := C.decay τ
  let β₀ : ℝ := min β₁ β₂
  have hβ₀ : 0 < β₀ := lt_min hβ₁ hβ₂
  let C_init : ℝ := max 1 (max C₁ C₂)
  have hC_init : 0 < C_init := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let z_n (n : ℕ) : ℝ × ℝ := scheduleLiftIter A d z.1.val n z_lift
  let E_n (n : ℕ) : ℝ × ℝ := matApp (scheduleLiftDerivIter A d z.1.val n z_lift) E
  let Y_n (n : ℕ) : ℝ × ℝ := matApp (scheduleLiftDerivIter A d z.1.val n z_lift) Y
  let w_n (n : ℕ) : ℝ × ℝ := Z n - C.Γ n τ
  have hu_le : ∀ n : ℕ, norm2 (Z n - z_n n) ≤ C_init * Real.exp (-β₀ * (n : ℝ)) := fun n =>
    (hZ_bound n).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left β₁ β₂])) (Real.exp_pos _).le hC_init.le)
  have hv_le : ∀ n : ℕ, norm2 (C.Γ n τ - z_n n) ≤ C_init * Real.exp (-β₀ * (n : ℝ)) := fun n =>
    (hΓ_bound n).trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      (Real.exp_le_exp.mpr (by nlinarith [min_le_right β₁ β₂])) (Real.exp_pos _).le hC_init.le)
  have hw_init : ∀ n : ℕ, norm2 (w_n n) ≤ 2 * C_init * Real.exp (-β₀ * (n : ℝ)) := fun n => by
    have hsp : w_n n = (Z n - z_n n) - (C.Γ n τ - z_n n) := by ext <;> dsimp [w_n] <;> ring
    rw [hsp]; linarith [norm2_sub_le' (Z n - z_n n) (C.Γ n τ - z_n n), hu_le n, hv_le n]
  let η : ℝ := min (β₀ / 8) (χ / 32)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_β : 8 * η ≤ β₀ := by linarith [min_le_left (β₀ / 8) (χ / 32)]
  have hη_χ : 32 * η ≤ χ := by linarith [min_le_right (β₀ / 8) (χ / 32)]
  have hE_lim : Tendsto (fun n : ℕ => Real.log (norm2 (E_n n)) / (n : ℝ)) atTop (𝓝 χ) :=
    hreg.2.2.1.congr fun n => by dsimp only [E_n]; rw [(hproj_der n).2.2]
  have hY_lim : Tendsto (fun n : ℕ => Real.log (norm2 (Y_n n)) / (n : ℝ)) atTop (𝓝 (-χ)) :=
    hreg.2.2.2.1.congr fun n => by dsimp only [Y_n]; rw [(hproj_der n).2.2]
  obtain ⟨CE, hCE, hE_le⟩ := norm2_le_exp_of_log_tendsto hη_pos (fun n => norm2_nn _) hE_lim
  obtain ⟨CY, hCY, hY_le⟩ := norm2_le_exp_of_log_tendsto hη_pos (fun n => norm2_nn _) hY_lim
  have hbr_n : ∀ n : ℕ, d₀ * det2 (E_n n) (Y_n n) = 1 := fun n => by
    dsimp only [E_n, Y_n]; rw [det2_matApp', scheduleLiftDerivIter_det_one, one_mul, hbr]
  let a_n (n : ℕ) : ℝ := d₀ * det2 (w_n n) (Y_n n)
  let b_n (n : ℕ) : ℝ := d₀ * det2 (E_n n) (w_n n)
  have hw_decomp : ∀ n : ℕ, w_n n = a_n n • E_n n + b_n n • Y_n n := fun n => by
    have h1 := hbr_n n; dsimp only [det2] at h1
    ext
    · have hmul : (w_n n).1 * (d₀ * ((E_n n).1 * (Y_n n).2 - (E_n n).2 * (Y_n n).1)) = (w_n n).1 := by
        rw [h1, mul_one]
      dsimp only [a_n, b_n, Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]; linarith
    · have hmul : (w_n n).2 * (d₀ * ((E_n n).1 * (Y_n n).2 - (E_n n).2 * (Y_n n).1)) = (w_n n).2 := by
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
    w_n (j + 1) - matApp (scheduleLiftDeriv A d ((z.1.val : ℤ) + (j : ℤ)) (z_n j)) (w_n j)
  let K_lip : ℝ := 2 * C_init * K_ent
  have hK_lip_nn : 0 ≤ K_lip := by positivity
  have hR_le : ∀ j : ℕ, norm2 (R_n j) ≤ K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (w_n j) := fun j => by
    have hstep : w_n (j + 1) = scheduleLift A d ((z.1.val : ℤ) + (j : ℤ)) (Z j) -
        scheduleLift A d ((z.1.val : ℤ) + (j : ℤ)) (C.Γ j τ) := by
      dsimp only [w_n]; rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; rfl, hZ_orb j, C.transport j τ]
    have h1 : norm2 (R_n j) ≤ |A * d.entry (((z.1.val : ℤ) + (j : ℤ)).natAbs)| *
        (norm2 (Z j - z_n j) + norm2 (C.Γ j τ - z_n j)) * norm2 (w_n j) := by
      dsimp only [R_n]; rw [hstep]; exact scheduleLift_diff_remainder_le A d _ (Z j) (C.Γ j τ) (z_n j)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm2_nn _))
    calc |A * d.entry (((z.1.val : ℤ) + (j : ℤ)).natAbs)| * (norm2 (Z j - z_n j) + norm2 (C.Γ j τ - z_n j))
        ≤ K_ent * (C_init * Real.exp (-β₀ * (j : ℝ)) + C_init * Real.exp (-β₀ * (j : ℝ))) :=
          mul_le_mul (hd_entry_le _) (add_le_add (hu_le j) (hv_le j))
            (add_nonneg (norm2_nn _) (norm2_nn _)) hK_ent_nn
      _ = K_lip * Real.exp (-β₀ * (j : ℝ)) := by dsimp only [K_lip]; ring
  let Ca : ℝ := |d₀| * K_lip * CY * Real.exp (-χ + η)
  let Cb : ℝ := |d₀| * CE * Real.exp (χ + η) * K_lip
  have ha_inc : ∀ j, |a_n (j + 1) - a_n j| ≤ Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * norm2 (w_n j) := fun j => by
    let M := scheduleLiftDeriv A d ((z.1.val : ℤ) + (j : ℤ)) (z_n j)
    have hMY : Y_n (j + 1) = matApp M (Y_n j) := by dsimp only [Y_n, scheduleLiftDerivIter]; rw [← matApp_mul']
    have hdet_eq : det2 (w_n (j + 1)) (Y_n (j + 1)) - det2 (w_n j) (Y_n j) = det2 (R_n j) (Y_n (j + 1)) := by
      have hlin : det2 (matApp M (w_n j)) (Y_n (j + 1)) = det2 (w_n j) (Y_n j) := by
        rw [hMY, det2_matApp', scheduleLiftDeriv_det_one, one_mul]
      rw [← hlin]; dsimp only [R_n]; exact (det2_sub_left' _ _ _).symm
    have hsub : a_n (j + 1) - a_n j = d₀ * det2 (R_n j) (Y_n (j + 1)) := by dsimp only [a_n]; rw [← mul_sub, hdet_eq]
    rw [hsub, abs_mul]
    calc |d₀| * |det2 (R_n j) (Y_n (j + 1))|
        ≤ |d₀| * (norm2 (R_n j) * norm2 (Y_n (j + 1))) :=
          mul_le_mul_of_nonneg_left (abs_det2_le_mul_norm2' _ _) (abs_nonneg _)
      _ ≤ |d₀| * ((K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (w_n j)) *
            (CY * Real.exp ((-χ + η) * ((j + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hR_le j) (hY_le (j + 1)) (norm2_nn _)
            (mul_nonneg (by positivity) (norm2_nn _))) (abs_nonneg _)
      _ = Ca * Real.exp (-(β₀ + χ - η) * (j : ℝ)) * norm2 (w_n j) := by
          dsimp only [Ca]; push_cast
          have hexp : Real.exp (-β₀ * (j : ℝ)) * Real.exp ((-χ + η) * ((j : ℝ) + 1)) =
              Real.exp (-χ + η) * Real.exp (-(β₀ + χ - η) * (j : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc |d₀| * (K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (w_n j) * (CY * Real.exp ((-χ + η) * ((j : ℝ) + 1))))
              = |d₀| * K_lip * CY * norm2 (w_n j) *
                (Real.exp (-β₀ * (j : ℝ)) * Real.exp ((-χ + η) * ((j : ℝ) + 1))) := by ring
            _ = _ := by rw [hexp]; ring
  have hb_inc : ∀ j, |b_n (j + 1) - b_n j| ≤ Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * norm2 (w_n j) := fun j => by
    let M := scheduleLiftDeriv A d ((z.1.val : ℤ) + (j : ℤ)) (z_n j)
    have hME : E_n (j + 1) = matApp M (E_n j) := by dsimp only [E_n, scheduleLiftDerivIter]; rw [← matApp_mul']
    have hdet_eq : det2 (E_n (j + 1)) (w_n (j + 1)) - det2 (E_n j) (w_n j) = det2 (E_n (j + 1)) (R_n j) := by
      have hlin : det2 (E_n (j + 1)) (matApp M (w_n j)) = det2 (E_n j) (w_n j) := by
        rw [hME, det2_matApp', scheduleLiftDeriv_det_one, one_mul]
      rw [← hlin]; dsimp only [R_n]; exact (det2_sub_right' _ _ _).symm
    have hsub : b_n (j + 1) - b_n j = d₀ * det2 (E_n (j + 1)) (R_n j) := by dsimp only [b_n]; rw [← mul_sub, hdet_eq]
    rw [hsub, abs_mul]
    calc |d₀| * |det2 (E_n (j + 1)) (R_n j)|
        ≤ |d₀| * (norm2 (E_n (j + 1)) * norm2 (R_n j)) :=
          mul_le_mul_of_nonneg_left (abs_det2_le_mul_norm2' _ _) (abs_nonneg _)
      _ ≤ |d₀| * ((CE * Real.exp ((χ + η) * ((j + 1 : ℕ) : ℝ))) *
            (K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (w_n j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hE_le (j + 1)) (hR_le j) (norm2_nn _) (by positivity)) (abs_nonneg _)
      _ = Cb * Real.exp ((χ + η - β₀) * (j : ℝ)) * norm2 (w_n j) := by
          dsimp only [Cb]; push_cast
          have hexp : Real.exp ((χ + η) * ((j : ℝ) + 1)) * Real.exp (-β₀ * (j : ℝ)) =
              Real.exp (χ + η) * Real.exp ((χ + η - β₀) * (j : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc |d₀| * (CE * Real.exp ((χ + η) * ((j : ℝ) + 1)) * (K_lip * Real.exp (-β₀ * (j : ℝ)) * norm2 (w_n j)))
              = |d₀| * CE * K_lip * norm2 (w_n j) *
                (Real.exp ((χ + η) * ((j : ℝ) + 1)) * Real.exp (-β₀ * (j : ℝ))) := by ring
            _ = _ := by rw [hexp]; ring
  have ha_lim : Tendsto a_n atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ => (|d₀| * (2 * C_init) * CY) *
        (Real.exp (-(β₀ + χ - η))) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).const_mul _
    refine squeeze_zero_norm (fun n => ?_) hdom
    rw [Real.norm_eq_abs]; dsimp only [a_n]; rw [abs_mul]
    calc |d₀| * |det2 (w_n n) (Y_n n)|
        ≤ |d₀| * (norm2 (w_n n) * norm2 (Y_n n)) := mul_le_mul_of_nonneg_left (abs_det2_le_mul_norm2' _ _) (abs_nonneg _)
      _ ≤ |d₀| * ((2 * C_init * Real.exp (-β₀ * (n : ℝ))) * (CY * Real.exp ((-χ + η) * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hw_init n) (hY_le n) (norm2_nn _) (by positivity)) (abs_nonneg _)
      _ = (|d₀| * (2 * C_init) * CY) * (Real.exp (-β₀ * (n : ℝ)) * Real.exp ((-χ + η) * (n : ℝ))) := by ring
      _ = (|d₀| * (2 * C_init) * CY) * (Real.exp (-(β₀ + χ - η))) ^ n := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 2; ring
  have hb_lim : Tendsto b_n atTop (𝓝 0) := by
    have hsub := hZ_norm.sub (C.normalization τ)
    rw [sub_self] at hsub
    refine hsub.congr fun n => ?_
    dsimp only [b_n, w_n, E_n, z_n]
    have hdiff_eq : Z n - C.Γ n τ = (Z n - scheduleLiftIter A d z.1.val n z_lift) -
        (C.Γ n τ - scheduleLiftIter A d z.1.val n z_lift) := by ext <;> simp
    conv_rhs => rw [hdiff_eq, det2_sub_right', mul_sub]
  obtain ⟨N₀, hN₀_zero⟩ := vanishing_of_hyperbolic_coord_contraction hβ₀ hχ hη_pos hη_β hη_χ
    hCE hCY (by positivity) (by positivity) (by positivity) hw_decomp hE_le hY_le ha_inc hb_inc ha_lim hb_lim hw_init
  have hZN0 : Z N₀ = C.Γ N₀ τ := by
    have hsq : normSq2 (w_n N₀) = 0 := by
      have := congrArg (· ^ 2) hN₀_zero
      rwa [norm2, Real.sq_sqrt (normSq2_nn _), zero_pow two_ne_zero] at this
    dsimp only [normSq2] at hsq
    have h1 : (w_n N₀).1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w_n N₀).1, sq_nonneg (w_n N₀).2])
    have h2 : (w_n N₀).2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w_n N₀).1, sq_nonneg (w_n N₀).2])
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  have hfwd : ∀ k : ℕ, Z ((N₀ : ℤ) + (k : ℤ)) = C.Γ ((N₀ : ℤ) + (k : ℤ)) τ := fun k => by
    induction k with
    | zero => simpa using hZN0
    | succ m ih =>
      rw [show (N₀ : ℤ) + ((m + 1 : ℕ) : ℤ) = ((N₀ : ℤ) + (m : ℤ)) + 1 by push_cast; ring,
        hZ_orb _, C.transport _ τ, ih]
  have hbwd : ∀ k : ℕ, Z ((N₀ : ℤ) - (k : ℤ)) = C.Γ ((N₀ : ℤ) - (k : ℤ)) τ := fun k => by
    induction k with
    | zero => simpa using hZN0
    | succ m ih =>
      have hstep : Z (((N₀ : ℤ) - ((m + 1 : ℕ) : ℤ)) + 1) = C.Γ (((N₀ : ℤ) - ((m + 1 : ℕ) : ℤ)) + 1) τ := by
        simpa only [show ((N₀ : ℤ) - ((m + 1 : ℕ) : ℤ)) + 1 = (N₀ : ℤ) - (m : ℤ) by push_cast; ring] using ih
      rw [hZ_orb _, C.transport _ τ] at hstep
      exact scheduleLift_injective A d _ hstep
  intro i
  by_cases hi : (N₀ : ℤ) ≤ i
  · simpa only [show (N₀ : ℤ) + ((i - (N₀ : ℤ)).toNat : ℤ) = i by omega] using hfwd (i - (N₀ : ℤ)).toNat
  · simpa only [show (N₀ : ℤ) - (((N₀ : ℤ) - i).toNat : ℤ) = i by omega] using hbwd ((N₀ : ℤ) - i).toNat

end

end SmallParameterStandardMap.TwoPeak.R18
