module

public import SmallParameterStandardMap.Splitting.R01.Step7a2b_DiscreteCoercive

@[expose] public section

/-!
# `R01` Stage 7b1a: Exact Odd Homoclinic Correction `d ∈ L2Z0` by Banach Contraction

Constructs the unique small odd solution `d ∈ L2Z0` (`d 0 = 0`, `d (-n) = -d n`,
`‖d‖ ≤ C_d / a^2 * exp (-T_r01 * π / (2 a))`) of the exact homoclinic recurrence
```
Δseq (Y + d) n = -K * sin (eps * n * ω + Y_n + d_n)   (∀ n : ℤ)
```
by Banach contraction on a closed ball in `L2Z0` using `LYOp_coercive_and_invertible` and
`sampled_eq10_bounds` (`R01` L239–243).
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric
open scoped Topology

private lemma sin_taylor1_abs_le (α x : ℝ) :
    |Real.sin (α + x) - Real.sin α - Real.cos α * x| ≤ x ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.sin (α + t) - Real.sin α - Real.cos α * t
  have hgd : ∀ t : ℝ, HasDerivAt g (Real.cos (α + t) - Real.cos α) t := fun t => by
    have h1 : HasDerivAt (fun s => Real.sin (α + s)) (Real.cos (α + t)) t := by
      simpa using ((hasDerivAt_id t).const_add α).sin
    have h2 : HasDerivAt (fun s => Real.cos α * s) (Real.cos α) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.cos α)
    exact (h1.sub_const (Real.sin α)).sub h2
  let s : Set ℝ := Icc (min 0 x) (max 0 x)
  have hgb : ∀ t ∈ s, ‖Real.cos (α + t) - Real.cos α‖ ≤ |x| := fun t ht => by
    rw [Real.norm_eq_abs]
    have ht_le : |t| ≤ |x| := by
      rw [abs_le]
      rcases le_total 0 x with hx | hx
      · have h1 : 0 ≤ t := by simpa [s, min_eq_left hx] using ht.1
        have h2 : t ≤ x := by simpa [s, max_eq_right hx] using ht.2
        rw [abs_of_nonneg hx]; constructor <;> linarith
      · have h1 : x ≤ t := by simpa [s, min_eq_right hx] using ht.1
        have h2 : t ≤ 0 := by simpa [s, max_eq_left hx] using ht.2
        rw [abs_of_nonpos hx]; constructor <;> linarith
    exact (Real.abs_cos_sub_cos_le (α + t) α).trans (by simpa using ht_le)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun t => Real.cos (α + t) - Real.cos α)
    (s := s) (fun t _ => (hgd t).hasDerivWithinAt) hgb (convex_Icc _ _)
    ⟨min_le_left 0 x, le_max_left 0 x⟩ ⟨min_le_right 0 x, le_max_right 0 x⟩
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← sq, sq_abs] at h
  exact h

private lemma sin_rem_lip_le (α x y : ℝ) :
    |(Real.sin (α + x) - Real.cos α * x) - (Real.sin (α + y) - Real.cos α * y)| ≤ (|x| + |y|) * |x - y| := by
  let g : ℝ → ℝ := fun t => Real.sin (α + t) - Real.cos α * t
  have hgd : ∀ t : ℝ, HasDerivAt g (Real.cos (α + t) - Real.cos α) t := fun t => by
    have h1 : HasDerivAt (fun s => Real.sin (α + s)) (Real.cos (α + t)) t := by
      simpa using ((hasDerivAt_id t).const_add α).sin
    have h2 : HasDerivAt (fun s => Real.cos α * s) (Real.cos α) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.cos α)
    exact h1.sub h2
  let s : Set ℝ := Icc (min x y) (max x y)
  have hgb : ∀ t ∈ s, ‖Real.cos (α + t) - Real.cos α‖ ≤ |x| + |y| := fun t ht => by
    rw [Real.norm_eq_abs]
    have ht_le : |t| ≤ |x| + |y| := by
      have h1 : min x y ≤ t := ht.1
      have h2 : t ≤ max x y := ht.2
      rw [abs_le]; constructor
      · rcases min_le_iff.mp h1 with h' | h' <;> linarith [neg_abs_le x, neg_abs_le y, abs_nonneg x, abs_nonneg y]
      · rcases le_max_iff.mp h2 with h' | h' <;> linarith [le_abs_self x, le_abs_self y, abs_nonneg x, abs_nonneg y]
    exact (Real.abs_cos_sub_cos_le (α + t) α).trans (by simpa using ht_le)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun t => Real.cos (α + t) - Real.cos α)
    (s := s) (fun t _ => (hgd t).hasDerivWithinAt) hgb (convex_Icc _ _)
    ⟨min_le_right x y, le_max_right x y⟩ ⟨min_le_left x y, le_max_left x y⟩
  simpa [g, Real.norm_eq_abs] using h

private lemma exp_neg_div_dominates_inv_rpow {c : ℝ} (hc : 0 < c) :
    ∀ M : ℝ, ∃ a_1 : ℝ, 0 < a_1 ∧ ∀ {a : ℝ}, 0 < a → a ≤ a_1 →
      M * a ^ (-(4 : ℝ)) * Real.exp (-c / a) ≤ 1 := by
  intro M
  let B : ℝ := max 1 M
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a_1 : ℝ := c ^ 5 / (3125 * B)
  have ha1_pos : 0 < a_1 := by dsimp [a_1]; positivity
  refine ⟨a_1, ha1_pos, fun {a} ha0 ha_le => ?_⟩
  have hexp5 : (c / (5 * a)) ^ 5 ≤ Real.exp (c / a) := by
    have h1 : 1 + c / (5 * a) ≤ Real.exp (c / (5 * a)) := by linarith [Real.add_one_le_exp (c / (5 * a))]
    have h2 : (c / (5 * a)) ^ 5 ≤ (Real.exp (c / (5 * a))) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    rwa [← Real.exp_natCast_mul, show (5 : ℕ) * (c / (5 * a)) = c / a by push_cast; field_simp [ha0.ne']] at h2
  have hM_le_prod : M ≤ a ^ 4 * Real.exp (c / a) := by
    have hca : a * (3125 * B) ≤ c ^ 5 := (le_div_iff₀ (by positivity)).mp ha_le
    have hB_le : B ≤ a ^ 4 * (c / (5 * a)) ^ 5 := by
      have heq : a ^ 4 * (c / (5 * a)) ^ 5 = c ^ 5 / (3125 * a) := by field_simp [ha0.ne']; ring
      rw [heq, le_div_iff₀ (by positivity : 0 < 3125 * a)]; linarith
    exact (le_max_right 1 M).trans (hB_le.trans (mul_le_mul_of_nonneg_left hexp5 (by positivity)))
  have hrpow : a ^ (-(4 : ℝ)) = (a ^ 4)⁻¹ := by
    rw [Real.rpow_neg ha0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow, neg_div, Real.exp_neg]
  have hden_pos : 0 < a ^ 4 * Real.exp (c / a) := by positivity
  calc M * (a ^ 4)⁻¹ * (Real.exp (c / a))⁻¹ = M / (a ^ 4 * Real.exp (c / a)) := by field_simp [ha0.ne', (Real.exp_pos _).ne']
    _ ≤ 1 := (div_le_one hden_pos).mpr hM_le_prod

/-- Odd reflection `(oddFlip u) n = -u (-n)` on `L2Z0`. -/
noncomputable def oddFlip (u : L2Z0) : L2Z0 :=
  ⟨mkL2Z (fun n => -u.1 (-n)) <| by
    have hs := (summable_sq_L2Z u.1).comp_injective (i := fun n : ℤ => -n) fun _ _ h => by dsimp at h; omega
    exact hs.congr fun n => by dsimp; ring,
    by change -u.1 (-0) = 0; rw [neg_zero, show u.1 0 = 0 from u.2, neg_zero]⟩

lemma oddFlip_norm (u : L2Z0) : ‖oddFlip u‖ = ‖u‖ := by
  have hsq : ‖oddFlip u‖ ^ 2 = ‖u‖ ^ 2 := by
    change ‖(oddFlip u).1‖ ^ 2 = ‖u.1‖ ^ 2
    rw [norm_sq_L2Z, norm_sq_L2Z]
    have heq : (fun n : ℤ => ((oddFlip u).1 n) ^ 2) = fun n => (u.1 (-n)) ^ 2 := funext fun n => by
      change (-u.1 (-n)) ^ 2 = _; ring
    rw [heq]; exact Equiv.tsum_eq (Equiv.neg ℤ) (fun n => (u.1 n) ^ 2)
  nlinarith [norm_nonneg (oddFlip u), norm_nonneg u]

/-- Nonlinear sine Taylor remainder `R(d)_n = K (sin(α_n + d_n) - sin α_n - cos α_n d_n)` in `L2Z0`. -/
noncomputable def sinRemVec (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (d : L2Z0) : L2Z0 :=
  let K : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  let f : ℤ → ℝ := fun n => if n = 0 then 0 else
    K * (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d.1 n) -
      Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
      Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * d.1 n)
  ⟨mkL2Z f <| by
    have hrhs : Summable (fun n : ℤ => (K * ‖d‖) ^ 2 * (d.1 n) ^ 2) := (summable_sq_L2Z d.1).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hrhs
    dsimp only [f]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte, zero_pow two_ne_zero]; positivity
    · simp only [h0, ↓reduceIte]
      have h1 := sin_taylor1_abs_le (eps * (n : ℝ) * ω + Yseq eps heps a n) (d.1 n)
      have hdn : |d.1 n| ≤ ‖d‖ := abs_apply_le_norm_L2Z d.1 n
      have hmul : |K * (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d.1 n) -
          Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
          Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * d.1 n)| ≤ |K| * ‖d‖ * |d.1 n| := by
        rw [abs_mul]
        calc |K| * |Real.sin _ - Real.sin _ - Real.cos _ * d.1 n|
            ≤ |K| * (d.1 n) ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)
          _ = |K| * |d.1 n| * |d.1 n| := by rw [← sq_abs (d.1 n)]; ring
          _ ≤ |K| * ‖d‖ * |d.1 n| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdn (abs_nonneg K)) (abs_nonneg _)
      rw [← sq_abs (K * _)]
      calc _ ≤ (|K| * ‖d‖ * |d.1 n|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmul 2
        _ = (K * ‖d‖) ^ 2 * (d.1 n) ^ 2 := by rw [mul_pow, mul_pow, sq_abs K, sq_abs (d.1 n)]; ring,
    show f 0 = 0 by simp [f]⟩

lemma sinRemVec_bounds {eps : ℝ} (heps : eps = 1 ∨ eps = -1) {a : ℝ} (ha : 0 < a) (d d₁ d₂ : L2Z0) :
    let K : ℝ := 2 * a ^ ((2 : ℝ) / 3)
    ‖sinRemVec eps heps a d‖ ≤ K * ‖d‖ ^ 2 ∧
    ‖sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂‖ ≤ K * (‖d₁‖ + ‖d₂‖) * ‖d₁ - d₂‖ := by
  intro K
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨?_, ?_⟩
  · have hsq : ‖sinRemVec eps heps a d‖ ^ 2 ≤ (K * ‖d‖ ^ 2) ^ 2 := by
      change ‖(sinRemVec eps heps a d).1‖ ^ 2 ≤ _
      rw [norm_sq_L2Z, show (K * ‖d‖ ^ 2) ^ 2 = (K * ‖d‖) ^ 2 * ‖d.1‖ ^ 2 by
          change (K * ‖d.1‖ ^ 2) ^ 2 = (K * ‖d.1‖) ^ 2 * ‖d.1‖ ^ 2; ring,
        norm_sq_L2Z, ← tsum_mul_left]
      refine (summable_sq_L2Z (sinRemVec eps heps a d).1).tsum_le_tsum (fun n => ?_) ((summable_sq_L2Z d.1).mul_left _)
      change (if n = 0 then (0 : ℝ) else _) ^ 2 ≤ _
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceIte, zero_pow two_ne_zero]; positivity
      · simp only [h0, ↓reduceIte]
        have h1 := sin_taylor1_abs_le (eps * (n : ℝ) * ω + Yseq eps heps a n) (d.1 n)
        have hdn : |d.1 n| ≤ ‖d‖ := abs_apply_le_norm_L2Z d.1 n
        have hmul : |K * (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d.1 n) -
            Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
            Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * d.1 n)| ≤ K * ‖d‖ * |d.1 n| := by
          rw [abs_mul, abs_of_nonneg hK_nn]
          calc K * |Real.sin _ - Real.sin _ - Real.cos _ * d.1 n|
              ≤ K * (d.1 n) ^ 2 := mul_le_mul_of_nonneg_left h1 hK_nn
            _ = K * |d.1 n| * |d.1 n| := by rw [← sq_abs (d.1 n)]; ring
            _ ≤ K * ‖d‖ * |d.1 n| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdn hK_nn) (abs_nonneg _)
        rw [← sq_abs (K * _)]
        calc _ ≤ (K * ‖d‖ * |d.1 n|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmul 2
          _ = (K * ‖d‖) ^ 2 * (d.1 n) ^ 2 := by rw [mul_pow, sq_abs (d.1 n)]
    have hnn : 0 ≤ K * ‖d‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (sinRemVec eps heps a d), hnn]
  · have hsq : ‖sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂‖ ^ 2 ≤ (K * (‖d₁‖ + ‖d₂‖) * ‖d₁ - d₂‖) ^ 2 := by
      change ‖(sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂).1‖ ^ 2 ≤ _
      rw [norm_sq_L2Z, mul_pow, show ‖d₁ - d₂‖ ^ 2 = ‖(d₁ - d₂).1‖ ^ 2 from rfl, norm_sq_L2Z, ← tsum_mul_left]
      refine (summable_sq_L2Z (sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂).1).tsum_le_tsum (fun n => ?_)
        ((summable_sq_L2Z (d₁ - d₂).1).mul_left _)
      change ((if n = 0 then (0 : ℝ) else _) - (if n = 0 then (0 : ℝ) else _)) ^ 2 ≤ _
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceIte, sub_self, zero_pow two_ne_zero]; positivity
      · simp only [h0, ↓reduceIte]
        have h1 := sin_rem_lip_le (eps * (n : ℝ) * ω + Yseq eps heps a n) (d₁.1 n) (d₂.1 n)
        have hd1 : |d₁.1 n| ≤ ‖d₁‖ := abs_apply_le_norm_L2Z d₁.1 n
        have hd2 : |d₂.1 n| ≤ ‖d₂‖ := abs_apply_le_norm_L2Z d₂.1 n
        let r1 : ℝ := K * (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d₁.1 n) -
          Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
          Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * d₁.1 n)
        let r2 : ℝ := K * (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d₂.1 n) -
          Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
          Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * d₂.1 n)
        have hfac : r1 - r2 =
            K * ((Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d₁.1 n) -
              Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * d₁.1 n) -
              (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d₂.1 n) -
              Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * d₂.1 n)) := by dsimp [r1, r2]; ring
        have hmul : |r1 - r2| ≤ K * (‖d₁‖ + ‖d₂‖) * |(d₁ - d₂).1 n| := by
          rw [hfac, abs_mul, abs_of_nonneg hK_nn]
          have hsub : d₁.1 n - d₂.1 n = (d₁ - d₂).1 n := rfl
          calc K * |_ - _| ≤ K * ((|d₁.1 n| + |d₂.1 n|) * |d₁.1 n - d₂.1 n|) := mul_le_mul_of_nonneg_left h1 hK_nn
            _ ≤ K * ((‖d₁‖ + ‖d₂‖) * |(d₁ - d₂).1 n|) := by rw [hsub]; gcongr
            _ = K * (‖d₁‖ + ‖d₂‖) * |(d₁ - d₂).1 n| := by ring
        change (r1 - r2) ^ 2 ≤ _
        rw [← sq_abs (r1 - r2)]
        calc _ ≤ (K * (‖d₁‖ + ‖d₂‖) * |(d₁ - d₂).1 n|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmul 2
          _ = (K * (‖d₁‖ + ‖d₂‖)) ^ 2 * ((d₁ - d₂).1 n) ^ 2 := by rw [mul_pow, sq_abs]
    have hnn : 0 ≤ K * (‖d₁‖ + ‖d₂‖) * ‖d₁ - d₂‖ := mul_nonneg (mul_nonneg hK_nn (add_nonneg (norm_nonneg d₁) (norm_nonneg d₂))) (norm_nonneg _)
    nlinarith [norm_nonneg (sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂), hnn]

private lemma odd_flip_eq_of_schrod {eps : ℝ} (heps : eps = 1 ∨ eps = -1) {a : ℝ} (ha0 : 0 < a)
    (hE_sum : Summable fun n : ℤ => Eseq eps heps a n ^ 2)
    (hY_odd : ∀ n : ℤ, Yseq eps heps a (-n) = -Yseq eps heps a n)
    (hE_odd : ∀ n : ℤ, Eseq eps heps a (-n) = -Eseq eps heps a n)
    (hE0 : Eseq eps heps a 0 = 0)
    (d : L2Z0)
    (hTd : schrodDirichlet (LYPct eps heps a) (by positivity : 0 ≤ 2 * a ^ ((2 : ℝ) / 3)) (LYPct_bound heps ha0) d =
      -⟨mkL2Z (Eseq eps heps a) hE_sum, hE0⟩ + sinRemVec eps heps a d) :
    schrodDirichlet (LYPct eps heps a) (by positivity : 0 ≤ 2 * a ^ ((2 : ℝ) / 3)) (LYPct_bound heps ha0) (oddFlip d) =
      -⟨mkL2Z (Eseq eps heps a) hE_sum, hE0⟩ + sinRemVec eps heps a (oddFlip d) := by
  let E_vec : L2Z0 := ⟨mkL2Z (Eseq eps heps a) hE_sum, hE0⟩
  apply Subtype.ext; ext n
  change (if n = 0 then (0 : ℝ) else schrodOp (LYPct eps heps a) (oddFlip d).1 n) =
    -(E_vec.1 n) + (if n = 0 then (0 : ℝ) else
      (2 * a ^ ((2 : ℝ) / 3)) * (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + (oddFlip d).1 n) -
        Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
        Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * (oddFlip d).1 n))
  by_cases h0 : n = 0
  · subst h0; simp [hE0, E_vec]
  · simp only [h0, ↓reduceIte]
    have hneg_ne : -n ≠ 0 := neg_ne_zero.mpr h0
    have hAtNeg := congrArg (fun u : L2Z0 => u.1 (-n)) hTd
    change (if -n = 0 then (0 : ℝ) else schrodOp (LYPct eps heps a) d.1 (-n)) =
      -(E_vec.1 (-n)) + (if -n = 0 then (0 : ℝ) else
        (2 * a ^ ((2 : ℝ) / 3)) * (Real.sin (eps * ((-n : ℤ) : ℝ) * ω + Yseq eps heps a (-n) + d.1 (-n)) -
          Real.sin (eps * ((-n : ℤ) : ℝ) * ω + Yseq eps heps a (-n)) -
          Real.cos (eps * ((-n : ℤ) : ℝ) * ω + Yseq eps heps a (-n)) * d.1 (-n))) at hAtNeg
    simp only [hneg_ne, ↓reduceIte] at hAtNeg
    have hYn : Yseq eps heps a (-n) = -Yseq eps heps a n := hY_odd n
    have hEn : Eseq eps heps a (-n) = -Eseq eps heps a n := hE_odd n
    have hcos_eq : Real.cos (eps * ((-n : ℤ) : ℝ) * ω + Yseq eps heps a (-n)) =
        Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) := by
      rw [hYn, show eps * ((-n : ℤ) : ℝ) * ω + -Yseq eps heps a n = -(eps * (n : ℝ) * ω + Yseq eps heps a n) by push_cast; ring,
        Real.cos_neg]
    have hsin_eq : Real.sin (eps * ((-n : ℤ) : ℝ) * ω + Yseq eps heps a (-n)) =
        -Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) := by
      rw [hYn, show eps * ((-n : ℤ) : ℝ) * ω + -Yseq eps heps a n = -(eps * (n : ℝ) * ω + Yseq eps heps a n) by push_cast; ring,
        Real.sin_neg]
    have hsin_d_eq : Real.sin (eps * ((-n : ℤ) : ℝ) * ω + Yseq eps heps a (-n) + d.1 (-n)) =
        -Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + (oddFlip d).1 n) := by
      change _ = -Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + (-d.1 (-n)))
      rw [hYn, show eps * ((-n : ℤ) : ℝ) * ω + -Yseq eps heps a n + d.1 (-n) =
        -(eps * (n : ℝ) * ω + Yseq eps heps a n + -d.1 (-n)) by push_cast; ring, Real.sin_neg]
    have hsch_neg : schrodOp (LYPct eps heps a) (oddFlip d).1 n = -schrodOp (LYPct eps heps a) d.1 (-n) := by
      unfold schrodOp Δseq LYPct
      change -(-d.1 (-(n + 1)) - 2 * (-d.1 (-n)) + (-d.1 (-(n - 1)))) +
        -(2 * a ^ ((2 : ℝ) / 3)) * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * (-d.1 (-n)) = _
      rw [← hcos_eq, show -(n + 1) = -n - 1 by ring, show -(n - 1) = -n + 1 by ring]; ring
    rw [hsch_neg, hAtNeg, hsin_d_eq, hsin_eq, hcos_eq]
    have hod : (oddFlip d).1 n = -d.1 (-n) := rfl
    have hEv1 : E_vec.1 (-n) = Eseq eps heps a (-n) := rfl
    have hEv2 : E_vec.1 n = Eseq eps heps a n := rfl
    rw [hEv1, hEv2, hEn, hod]; ring

private lemma exact_corr_recurrence_of_schrod {eps : ℝ} (heps : eps = 1 ∨ eps = -1) {a : ℝ} (ha0 : 0 < a)
    (hE_sum : Summable fun n : ℤ => Eseq eps heps a n ^ 2)
    (hY_odd : ∀ n : ℤ, Yseq eps heps a (-n) = -Yseq eps heps a n)
    (hE_eq : ∀ n : ℤ, Eseq eps heps a n = -(2 * a ^ ((2 : ℝ) / 3)) * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
      Δseq (Yseq eps heps a) n)
    (hY0 : Yseq eps heps a 0 = 0) (hE0 : Eseq eps heps a 0 = 0)
    (d : L2Z0) (hodd_d : ∀ n : ℤ, d.1 (-n) = -d.1 n)
    (hTd : schrodDirichlet (LYPct eps heps a) (by positivity : 0 ≤ 2 * a ^ ((2 : ℝ) / 3)) (LYPct_bound heps ha0) d =
      -⟨mkL2Z (Eseq eps heps a) hE_sum, hE0⟩ + sinRemVec eps heps a d) :
    ∀ n : ℤ, Δseq (fun m => Yseq eps heps a m + d.1 m) n =
      -(2 * a ^ ((2 : ℝ) / 3)) * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d.1 n) := fun n => by
  by_cases h0 : n = 0
  · subst h0
    have hY1 : Yseq eps heps a (-1) = -Yseq eps heps a 1 := hY_odd 1
    have hd1 : d.1 (-1) = -d.1 1 := hodd_d 1
    have hd0 : d.1 0 = 0 := d.2
    unfold Δseq; simp only [zero_add, zero_sub, Int.cast_zero, mul_zero, zero_mul, hY0, hd0, add_zero, Real.sin_zero]
    rw [hY1, hd1]; ring
  · have hAt := congrArg (fun u : L2Z0 => u.1 n) hTd
    change (if n = 0 then (0 : ℝ) else schrodOp (LYPct eps heps a) d.1 n) =
      -(Eseq eps heps a n) + (if n = 0 then (0 : ℝ) else
        (2 * a ^ ((2 : ℝ) / 3)) * (Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d.1 n) -
          Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) -
          Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * d.1 n)) at hAt
    simp only [h0, ↓reduceIte] at hAt
    have hEn := hE_eq n
    unfold schrodOp LYPct at hAt; unfold Δseq at hAt hEn ⊢; dsimp only; linear_combination -hAt + hEn

/-- Existence and uniqueness of the small odd exact homoclinic correction `d ∈ L2Z0` (`R01` L239–243). -/
theorem exists_exact_odd_homoclinic_corr {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ a_d C_d : ℝ, 0 < a_d ∧ a_d ≤ 1 ∧ 1 ≤ C_d ∧ ∀ {a : ℝ}, 0 < a → a ≤ a_d →
      let K : ℝ := 2 * a ^ ((2 : ℝ) / 3)
      let η : ℝ := Real.pi / (2 * a)
      ∃ d : L2Z0,
        ‖d‖ ≤ C_d / a ^ 2 * Real.exp (-T_r01 * η) ∧
        (∀ n : ℤ, d.1 (-n) = -d.1 n) ∧
        (∀ n : ℤ, Δseq (fun m => Yseq eps heps a m + d.1 m) n =
          -K * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + d.1 n)) := by
  obtain ⟨a_c, hac_pos, hac_le1, hLY_all⟩ := LYOp_coercive_and_invertible heps
  obtain ⟨a_0, C_10, ha0_pos, hC10_1, h10_all, -⟩ := sampled_eq10_bounds heps
  obtain ⟨b_inv, hbinv_1026, hinv_all⟩ := sampled_real_inv_and_identities heps
  let C_d : ℝ := 4 * Real.sqrt C_10
  have hCd1 : 1 ≤ C_d := by
    have : 1 ≤ Real.sqrt C_10 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hC10_1
    dsimp [C_d]; linarith
  have hc_pos : 0 < T_r01 * (Real.pi / 2) := mul_pos T_r01_pos (by positivity)
  obtain ⟨a_1, ha1_pos, ha1_bd⟩ := exp_neg_div_dominates_inv_rpow hc_pos (16 * C_d)
  let a_inv : ℝ := 1 / (2 * (b_inv + 3))
  let a_d : ℝ := min (min a_c a_0) (min a_1 a_inv)
  have had_pos : 0 < a_d := lt_min (lt_min hac_pos ha0_pos) (lt_min ha1_pos (by dsimp [a_inv]; positivity))
  have had_le1 : a_d ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hac_le1
  refine ⟨a_d, C_d, had_pos, had_le1, hCd1, fun {a} ha0 ha_le => ?_⟩
  have ha_c : a ≤ a_c := ha_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha_0 : a ≤ a_0 := ha_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha_1 : a ≤ a_1 := ha_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha_inv : a * (b_inv + 3) ≤ 1 / 2 := by
    have h1 : a ≤ 1 / (2 * (b_inv + 3)) := ha_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith : 0 < 2 * (b_inv + 3))] at h1; linarith
  have ha_le1 : a ≤ 1 := ha_le.trans had_le1
  let K : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  let η : ℝ := Real.pi / (2 * a)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ K := hK_nn
  have hLY : ∀ n, |LYPct eps heps a n| ≤ K := LYPct_bound heps ha0
  let T := schrodDirichlet (LYPct eps heps a) hM hLY
  obtain ⟨_, hT_inv, _⟩ := hLY_all ha0 ha_c
  obtain ⟨hE_sum, hE_sq, _, _, _, _, _, _, _, _, _⟩ := h10_all ha0 ha_0
  have hinv_id := (hinv_all ha0 ha_inv).2.2.2
  have hE0 : Eseq eps heps a 0 = 0 := by
    have h := (hinv_id 0).2.2.2.1; rw [neg_zero] at h; linarith
  have hY0 : Yseq eps heps a 0 = 0 := by
    have h := (hinv_id 0).1; rw [neg_zero] at h; linarith
  let E_vec : L2Z0 := ⟨mkL2Z (Eseq eps heps a) hE_sum, hE0⟩
  have hE_norm : ‖E_vec‖ ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) := by
    have hsq : ‖E_vec‖ ^ 2 ≤ (Real.sqrt C_10 * Real.exp (-T_r01 * η)) ^ 2 := by
      change ‖E_vec.1‖ ^ 2 ≤ _; rw [norm_sq_L2Z, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_natCast_mul]
      rw [show (2 : ℕ) * (-T_r01 * η) = -2 * T_r01 * (Real.pi / (2 * a)) by dsimp [η]; ring]
      exact hE_sq
    have hnn : 0 ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) := by positivity
    nlinarith [norm_nonneg E_vec, hnn]
  let Tinv : L2Z0 → L2Z0 := fun f => (hT_inv f).choose
  have hTinv_spec : ∀ f : L2Z0, T (Tinv f) = f ∧ ‖Tinv f‖ ≤ (2 / a ^ 2) * ‖f‖ := fun f => (hT_inv f).choose_spec.1
  have hTinv_uniq : ∀ (f u : L2Z0), T u = f → u = Tinv f := fun f u hu => by
    have h1 := (hT_inv f).choose_spec.2 u ⟨hu, by
      have h2 := (hT_inv (T u)).choose_spec.1.2
      have h3 := (hT_inv f).choose_spec.2 (Tinv f) (hTinv_spec f)
      -- use injectivity via coercivity directly:
      have hsub : T (u - Tinv f) = 0 := by rw [map_sub, hu, (hTinv_spec f).1, sub_self]
      have h0 := (hT_inv 0).choose_spec.2 (u - Tinv f) ⟨hsub, by
        have hco := (hLY_all ha0 ha_c).1 (u - Tinv f)
        rw [hsub, inner_zero_right] at hco
        have hsq0 : ‖u - Tinv f‖ ^ 2 ≤ 0 := by nlinarith [sq_pos_of_pos ha0]
        have hn0 : ‖u - Tinv f‖ = 0 := by nlinarith [norm_nonneg (u - Tinv f)]
        rw [hn0, norm_zero, mul_zero]⟩
      have h0' := (hT_inv 0).choose_spec.2 0 ⟨map_zero T, by simp⟩
      have heq0 : u - Tinv f = 0 := h0.trans h0'.symm
      rw [sub_eq_zero.mp heq0]; exact (hTinv_spec f).2⟩
    exact h1
  let r : ℝ := C_d / a ^ 2 * Real.exp (-T_r01 * η)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hKr_small : K * r ≤ a ^ 2 / 8 := by
    have h1 := ha1_bd ha0 ha_1
    have hexp_eq : Real.exp (-(T_r01 * (Real.pi / 2)) / a) = Real.exp (-T_r01 * η) := by
      congr 1; dsimp [η]; ring
    rw [hexp_eq] at h1
    have h2 : a ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one ha0.le ha_le1 (by norm_num)
    have hrpow4 : a ^ (-(4 : ℝ)) = 1 / a ^ 4 := by
      rw [Real.rpow_neg ha0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [hrpow4] at h1
    have h3 : 16 * C_d / a ^ 4 * Real.exp (-T_r01 * η) ≤ 1 := by
      simpa [div_eq_mul_inv] using h1
    have h4 : 2 * C_d / a ^ 2 * Real.exp (-T_r01 * η) ≤ a ^ 2 / 8 := by
      have ha4 : 0 < a ^ 4 := by positivity
      have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ a ^ 2 / 8 by positivity)
      calc 2 * C_d / a ^ 2 * Real.exp (-T_r01 * η)
          = (16 * C_d / a ^ 4 * Real.exp (-T_r01 * η)) * (a ^ 2 / 8) := by field_simp [ha0.ne']; ring
        _ ≤ 1 * (a ^ 2 / 8) := h5
        _ = a ^ 2 / 8 := one_mul _
    dsimp [K, r]
    calc 2 * a ^ ((2 : ℝ) / 3) * (C_d / a ^ 2 * Real.exp (-T_r01 * η))
        ≤ 2 * 1 * (C_d / a ^ 2 * Real.exp (-T_r01 * η)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
      _ = 2 * C_d / a ^ 2 * Real.exp (-T_r01 * η) := by ring
      _ ≤ a ^ 2 / 8 := h4
  let Φ : L2Z0 → L2Z0 := fun d => Tinv (-E_vec + sinRemVec eps heps a d)
  have hmaps : MapsTo Φ (closedBall 0 r) (closedBall 0 r) := fun d hd => by
    rw [mem_closedBall, dist_zero_right] at hd ⊢
    have hsr := (sinRemVec_bounds heps ha0 d d d).1
    have h1 := (hTinv_spec (-E_vec + sinRemVec eps heps a d)).2
    have htri : ‖-E_vec + sinRemVec eps heps a d‖ ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) + K * r ^ 2 := by
      calc _ ≤ ‖-E_vec‖ + ‖sinRemVec eps heps a d‖ := norm_add_le _ _
        _ = ‖E_vec‖ + ‖sinRemVec eps heps a d‖ := by rw [norm_neg]
        _ ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) + K * ‖d‖ ^ 2 := add_le_add hE_norm hsr
        _ ≤ Real.sqrt C_10 * Real.exp (-T_r01 * η) + K * r ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg d) hd 2; nlinarith
    have h2 : (2 / a ^ 2) * (Real.sqrt C_10 * Real.exp (-T_r01 * η)) = r / 2 := by dsimp [r, C_d]; ring
    have h3 : (2 / a ^ 2) * (K * r ^ 2) ≤ r / 4 := by
      have := mul_le_mul_of_nonneg_right hKr_small hr_pos.le
      calc (2 / a ^ 2) * (K * r ^ 2) = (2 / a ^ 2) * ((K * r) * r) := by ring
        _ ≤ (2 / a ^ 2) * ((a ^ 2 / 8) * r) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = r / 4 := by field_simp [ha0.ne']; ring
    calc ‖Φ d‖ ≤ (2 / a ^ 2) * ‖-E_vec + sinRemVec eps heps a d‖ := h1
      _ ≤ (2 / a ^ 2) * (Real.sqrt C_10 * Real.exp (-T_r01 * η) + K * r ^ 2) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (2 / a ^ 2) * (Real.sqrt C_10 * Real.exp (-T_r01 * η)) + (2 / a ^ 2) * (K * r ^ 2) := mul_add _ _ _
      _ ≤ r / 2 + r / 4 := add_le_add h2.le h3
      _ ≤ r := by linarith
  have hlip : ∀ d₁ ∈ closedBall (0 : L2Z0) r, ∀ d₂ ∈ closedBall (0 : L2Z0) r,
      ‖Φ d₁ - Φ d₂‖ ≤ (1 / 2 : ℝ) * ‖d₁ - d₂‖ := fun d₁ hd₁ d₂ hd₂ => by
    rw [mem_closedBall, dist_zero_right] at hd₁ hd₂
    have hTdiff : T (Φ d₁ - Φ d₂) = sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂ := by
      rw [map_sub, (hTinv_spec _).1, (hTinv_spec _).1]; abel
    have hinv_eq : Φ d₁ - Φ d₂ = Tinv (sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂) :=
      hTinv_uniq _ _ hTdiff
    rw [hinv_eq]
    have h1 := (hTinv_spec (sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂)).2
    have h2 := (sinRemVec_bounds heps ha0 d₁ d₁ d₂).2
    have hcoeff : (2 / a ^ 2) * (K * (‖d₁‖ + ‖d₂‖)) ≤ 1 / 2 := by
      have hsum : K * (‖d₁‖ + ‖d₂‖) ≤ 2 * (K * r) := by nlinarith only [hd₁, hd₂, hK_nn]
      calc (2 / a ^ 2) * (K * (‖d₁‖ + ‖d₂‖)) ≤ (2 / a ^ 2) * (2 * (a ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hsum.trans (by linarith only [hKr_small])) (by positivity)
        _ = 1 / 2 := by field_simp [ha0.ne']; ring
    calc ‖Tinv (sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂)‖
        ≤ (2 / a ^ 2) * ‖sinRemVec eps heps a d₁ - sinRemVec eps heps a d₂‖ := h1
      _ ≤ (2 / a ^ 2) * (K * (‖d₁‖ + ‖d₂‖) * ‖d₁ - d₂‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((2 / a ^ 2) * (K * (‖d₁‖ + ‖d₂‖))) * ‖d₁ - d₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖d₁ - d₂‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  have hcontr : ContractingWith ⟨1 / 2, by norm_num⟩ (hmaps.restrict Φ _ _) := by
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (Φ u.1) (Φ v.1) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]; exact hlip u.1 u.2 v.1 v.2
  obtain ⟨d, hd_mem, hd_fix, -, -⟩ := hcontr.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps (mem_closedBall_self hr_pos.le) (edist_ne_top _ _)
  have hd_norm : ‖d‖ ≤ r := by rwa [mem_closedBall, dist_zero_right] at hd_mem
  have hTd : T d = -E_vec + sinRemVec eps heps a d := by
    conv_lhs => rw [← hd_fix]
    exact (hTinv_spec _).1
  -- Prove oddness of `d` via uniqueness of the fixed point in `closedBall 0 r`
  have hodd_d : ∀ n : ℤ, d.1 (-n) = -d.1 n := by
    have hflip_mem : oddFlip d ∈ closedBall 0 r := by rw [mem_closedBall, dist_zero_right, oddFlip_norm]; exact hd_norm
    have hT_flip : T (oddFlip d) = -E_vec + sinRemVec eps heps a (oddFlip d) :=
      odd_flip_eq_of_schrod heps ha0 hE_sum (fun n => (hinv_id n).1) (fun n => (hinv_id n).2.2.2.1) hE0 d hTd
    have hflip_fix : Φ (oddFlip d) = oddFlip d := (hTinv_uniq _ _ hT_flip).symm
    have hdist0 : ‖oddFlip d - d‖ ≤ (1 / 2 : ℝ) * ‖oddFlip d - d‖ := by
      calc ‖oddFlip d - d‖ = ‖Φ (oddFlip d) - Φ d‖ := by rw [hflip_fix, hd_fix]
        _ ≤ (1 / 2 : ℝ) * ‖oddFlip d - d‖ := hlip _ hflip_mem _ hd_mem
    have hfeq : oddFlip d = d := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (oddFlip d - d)]) (norm_nonneg _)))
    intro n
    have hn := congrArg (fun u : L2Z0 => u.1 n) hfeq
    change -d.1 (-n) = d.1 n at hn; linarith
  exact ⟨d, hd_norm, hodd_d, exact_corr_recurrence_of_schrod heps ha0 hE_sum
    (fun n => (hinv_id n).1) (fun n => (hinv_id n).2.2.2.2.2.2.1) hY0 hE0 d hodd_d hTd⟩

end R01
end Splitting
end SmallParameterStandardMap
