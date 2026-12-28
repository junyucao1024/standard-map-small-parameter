module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

/-!
# Track 4 Helper (`SmallParameterStandardMap/Splitting/BernsteinTables.lean`): Rational Bernstein & Gamma Certificates for `R03`

Self-contained exact rational Bernstein polynomial certificates, alternating Taylor remainder bounds
for `exp(-u)`, `sin θ`, `cos θ`, explicit `Γ(1/3)` and `Γ(2/3)` rational enclosures (`xm = 2, M = 26`),
the 18 degree-10 residual inequalities of `R03`, the `17 × 3 × 6` degree-16 Bernstein vertex
interpolations, and the `125` vertex-triple product inequality `1000 A ≤ 991 B` yielding
`product_bound_991`.

-/

set_option autoImplicit false

namespace SmallParameterStandardMap
namespace Splitting

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ## 1. General Bernstein Polynomial Identity and Convexity Bounds -/

/-- `k`-th degree-`n` Bernstein coefficient `B_n(f)_k = ∑_{i=0}^k f_i C(k, i) / C(n, i)`. -/
noncomputable def bernsteinCoeff (f : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), f i * ((Nat.choose k i : ℝ) / (Nat.choose n i : ℝ))

/-- Exact Bernstein polynomial representation on `ℝ` (`R03` L131–133). -/
lemma bernstein_identity (f : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range (n + 1), f i * y ^ i =
      ∑ k ∈ Finset.range (n + 1),
        bernsteinCoeff f n k * ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k)) := by
  unfold bernsteinCoeff
  simp_rw [Finset.sum_mul]
  -- Swap `∑_{k=0}^n ∑_{i=0}^k` to `∑_{i=0}^n ∑_{k=i}^n`.
  have hswap :
      (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          f i * ((Nat.choose k i : ℝ) / (Nat.choose n i : ℝ)) *
            ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k))) =
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ico i (n + 1),
          f i * ((Nat.choose k i : ℝ) / (Nat.choose n i : ℝ)) *
            ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k)) := by
    let term : ℕ → ℕ → ℝ := fun k i =>
      if i ≤ k then
        f i * ((Nat.choose k i : ℝ) / (Nat.choose n i : ℝ)) *
          ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k))
      else 0
    calc
      _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), term k i := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
            Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp [term, hik]
          · intro i _ hnot
            have hik : ¬ i ≤ k := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
            simp [term, hik]
      _ = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), term k i := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hsub : Finset.Ico i (n + 1) ⊆ Finset.range (n + 1) := fun k hk =>
            Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hik : i ≤ k := (Finset.mem_Ico.mp hk).1
            simp [term, hik]
          · intro k hk hnot
            have hk_lt : k < n + 1 := Finset.mem_range.mp hk
            have hik : ¬ i ≤ k := fun h => hnot (Finset.mem_Ico.mpr ⟨h, hk_lt⟩)
            simp [term, hik]
  rw [hswap]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hci_pos : (0 : ℝ) < (Nat.choose n i : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hin)
  have hinner :
      (∑ k ∈ Finset.Ico i (n + 1),
          f i * ((Nat.choose k i : ℝ) / (Nat.choose n i : ℝ)) *
            ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k))) =
        f i * y ^ i *
          ∑ m ∈ Finset.range (n - i + 1),
            y ^ m * (1 - y) ^ (n - i - m) * (Nat.choose (n - i) m : ℝ) := by
    have hbij :
        (∑ k ∈ Finset.Ico i (n + 1),
            f i * ((Nat.choose k i : ℝ) / (Nat.choose n i : ℝ)) *
              ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k))) =
          ∑ m ∈ Finset.range (n - i + 1),
            f i * ((Nat.choose (i + m) i : ℝ) / (Nat.choose n i : ℝ)) *
              ((Nat.choose n (i + m) : ℝ) * y ^ (i + m) * (1 - y) ^ (n - (i + m))) := by
      refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hik, hkn⟩
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_Ico.mp hk₁).1
        have h2 := (Finset.mem_Ico.mp hk₂).1
        omega
      · intro m hm
        have hmn : m < n - i + 1 := Finset.mem_range.mp hm
        refine ⟨i + m, Finset.mem_Ico.mpr ⟨Nat.le_add_right i m, by omega⟩, by omega⟩
      · intro k hk
        have hik : i ≤ k := (Finset.mem_Ico.mp hk).1
        rw [Nat.add_sub_of_le hik]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hcmul : Nat.choose n (i + m) * Nat.choose (i + m) i =
        Nat.choose n i * Nat.choose (n - i) m := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right i m)
    have hcmul_r :
        (Nat.choose (i + m) i : ℝ) / (Nat.choose n i : ℝ) * (Nat.choose n (i + m) : ℝ) =
          (Nat.choose (n - i) m : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hci_pos.ne']
      exact_mod_cast (mul_comm (Nat.choose (i + m) i) (Nat.choose n (i + m))).trans
        (hcmul.trans (mul_comm _ _))
    have hsub_exp : n - (i + m) = n - i - m := by omega
    rw [pow_add, hsub_exp]
    calc
      f i * ((Nat.choose (i + m) i : ℝ) / (Nat.choose n i : ℝ)) *
          ((Nat.choose n (i + m) : ℝ) * (y ^ i * y ^ m) * (1 - y) ^ (n - i - m))
        = f i * ((Nat.choose (i + m) i : ℝ) / (Nat.choose n i : ℝ) * (Nat.choose n (i + m) : ℝ)) *
            (y ^ i * y ^ m * (1 - y) ^ (n - i - m)) := by ring
      _ = f i * (Nat.choose (n - i) m : ℝ) * (y ^ i * y ^ m * (1 - y) ^ (n - i - m)) := by
          rw [hcmul_r]
      _ = f i * y ^ i * (y ^ m * (1 - y) ^ (n - i - m) * (Nat.choose (n - i) m : ℝ)) := by ring
  rw [hinner]
  have hbinom :
      (∑ m ∈ Finset.range (n - i + 1),
          y ^ m * (1 - y) ^ (n - i - m) * (Nat.choose (n - i) m : ℝ)) = 1 := by
    have h1 := (add_pow y (1 - y) (n - i)).symm
    rw [add_sub_cancel, one_pow] at h1
    exact h1
  rw [hbinom, mul_one]

lemma bernstein_weights_nonneg (n k : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ (Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k) := by
  have h1 : 0 ≤ y := hy.1
  have h2 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  positivity

lemma bernstein_weights_sum_one (n : ℕ) (y : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k) = 1 := by
  have h := (add_pow y (1 - y) n).symm
  rw [add_sub_cancel, one_pow] at h
  convert h using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma bernstein_bounds_Icc (f : ℕ → ℝ) (n : ℕ) {lo hi y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hlo : ∀ k ∈ Finset.range (n + 1), lo ≤ bernsteinCoeff f n k)
    (hhi : ∀ k ∈ Finset.range (n + 1), bernsteinCoeff f n k ≤ hi) :
    lo ≤ ∑ i ∈ Finset.range (n + 1), f i * y ^ i ∧
      ∑ i ∈ Finset.range (n + 1), f i * y ^ i ≤ hi := by
  rw [bernstein_identity f n y]
  constructor
  · calc
      lo = lo * ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k)) := by
          rw [bernstein_weights_sum_one, mul_one]
      _ = ∑ k ∈ Finset.range (n + 1),
            lo * ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            bernsteinCoeff f n k * ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k)) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right (hlo k hk) (bernstein_weights_nonneg n k hy)
  · calc
      ∑ k ∈ Finset.range (n + 1),
          bernsteinCoeff f n k * ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k))
        ≤ ∑ k ∈ Finset.range (n + 1),
            hi * ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k)) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right (hhi k hk) (bernstein_weights_nonneg n k hy)
      _ = hi * ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose n k : ℝ) * y ^ k * (1 - y) ^ (n - k)) := (Finset.mul_sum _ _ _).symm
      _ = hi := by rw [bernstein_weights_sum_one, mul_one]

lemma bernstein_strict_bounds_Icc (f : ℕ → ℝ) (n : ℕ) {lo hi y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hlo : ∀ k ∈ Finset.range (n + 1), lo < bernsteinCoeff f n k)
    (hhi : ∀ k ∈ Finset.range (n + 1), bernsteinCoeff f n k < hi) :
    lo < ∑ i ∈ Finset.range (n + 1), f i * y ^ i ∧
      ∑ i ∈ Finset.range (n + 1), f i * y ^ i < hi := by
  -- Use compactness/finiteness of `Finset.range (n + 1)` via `Finset.min'` and `Finset.max'`.
  let S := Finset.range (n + 1)
  have hne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let lo' := S.inf' hne (bernsteinCoeff f n)
  let hi' := S.sup' hne (bernsteinCoeff f n)
  have hlo' : lo < lo' := (Finset.lt_inf'_iff hne).mpr fun k hk => hlo k hk
  have hhi' : hi' < hi := (Finset.sup'_lt_iff hne).mpr fun k hk => hhi k hk
  have hb := bernstein_bounds_Icc (lo := lo') (hi := hi') f n hy
    (fun k hk => Finset.inf'_le (bernsteinCoeff f n) hk)
    (fun k hk => Finset.le_sup' (bernsteinCoeff f n) hk)
  exact ⟨lt_of_lt_of_le hlo' hb.1, lt_of_le_of_lt hb.2 hhi'⟩

/-! ## 2. Alternating Taylor Remainder Bounds for `exp(-u)`, `cos θ`, and `sin θ` -/

/-- `k`-term Taylor polynomial `∑_{n=0}^{k-1} (-u)^n / n!` of `exp(-u)`. -/
noncomputable def expNegTaylor (k : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.range k, (-u) ^ n / (Nat.factorial n : ℝ)

lemma hasDerivAt_expNegTaylor_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (expNegTaylor (k + 1)) (-expNegTaylor k u) u := by
  induction k with
  | zero =>
    have h1 : expNegTaylor 1 = fun _ : ℝ => (1 : ℝ) := by
      ext x
      simp [expNegTaylor]
    have h0 : -expNegTaylor 0 u = (0 : ℝ) := by
      simp [expNegTaylor]
    rw [h1, h0]
    exact hasDerivAt_const u (1 : ℝ)
  | succ m ihm =>
    have hfn : expNegTaylor (m + 1 + 1) =
        fun x => expNegTaylor (m + 1) x + (-x) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      ext x
      simp [expNegTaylor, Finset.sum_range_succ]
    rw [hfn]
    have hterm : HasDerivAt (fun x : ℝ => (-x) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
        (-((-u) ^ m / (Nat.factorial m : ℝ))) u := by
      have h1 : HasDerivAt (fun x : ℝ => (-x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (-u) ^ m * (-1)) u :=
        (hasDerivAt_id u).neg.pow (m + 1)
      convert h1.div_const (Nat.factorial (m + 1) : ℝ) using 1
      have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hm_ne, hm1_ne]
    convert ihm.add hterm using 1
    simp [expNegTaylor, Finset.sum_range_succ]
    ring

/-- Alternating sign property `0 ≤ (-1)^k (exp(-u) - expNegTaylor k u)` for all `u ≥ 0`. -/
lemma exp_neg_alternating_bound (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ k * (Real.exp (-u) - expNegTaylor k u) := by
  induction k generalizing u with
  | zero =>
    simp [expNegTaylor, (Real.exp_pos (-u)).le]
  | succ m ihm =>
    let F : ℝ → ℝ := fun x => (-1 : ℝ) ^ (m + 1) * (Real.exp (-x) - expNegTaylor (m + 1) x)
    have hF0 : F 0 = 0 := by
      simp [F, expNegTaylor, Finset.sum_range_succ']
    have hderiv : ∀ x : ℝ, HasDerivAt F
        ((-1 : ℝ) ^ m * (Real.exp (-x) - expNegTaylor m x)) x := by
      intro x
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      have hsub := (hexp.sub (hasDerivAt_expNegTaylor_succ m x)).const_mul ((-1 : ℝ) ^ (m + 1))
      convert hsub using 1
      rw [pow_succ]
      ring
    have hmono : MonotoneOn F (Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hderiv x).deriv]
        exact ihm (interior_subset hx)
    have h0_le : F 0 ≤ F u := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
    rwa [hF0] at h0_le

lemma exp_eight_ge : ((8 / 3 : ℝ) ^ 8) ≤ Real.exp 8 := by
  have h1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    -- By `exp_neg_alternating_bound` or `Real.sum_le_exp_of_nonneg`:
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    have hval : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ]
      norm_num
    linarith
  calc
    (8 / 3 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
    _ = Real.exp 8 := by rw [← Real.exp_natCast_mul]; norm_num

/-- Even-degree cosine Taylor polynomial `∑_{m=0}^k (-1)^m θ^{2m} / (2m)!`. -/
noncomputable def cosTaylor (k : ℕ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (-1 : ℝ) ^ m * θ ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)

/-- Odd-degree sine Taylor polynomial `∑_{m=0}^k (-1)^m θ^{2m+1} / (2m+1)!`. -/
noncomputable def sinTaylor (k : ℕ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (-1 : ℝ) ^ m * θ ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)

private lemma hasDerivAt_sinTaylor (k : ℕ) (θ : ℝ) :
    HasDerivAt (sinTaylor k) (cosTaylor k θ) θ := by
  unfold sinTaylor cosTaylor
  have hterm : ∀ m ∈ Finset.range (k + 1),
      HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ m * x ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))
        ((-1 : ℝ) ^ m * θ ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) θ := by
    intro m _
    have hp : HasDerivAt (fun x : ℝ => x ^ (2 * m + 1))
        (((2 * m + 1 : ℕ) : ℝ) * θ ^ (2 * m)) θ := by
      simpa using (hasDerivAt_pow (2 * m + 1) θ)
    have hmul := (hp.const_mul ((-1 : ℝ) ^ m)).div_const (Nat.factorial (2 * m + 1) : ℝ)
    convert hmul using 1
    have hf_ne : (Nat.factorial (2 * m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hf_ne, hm_ne]
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_cosTaylor_succ (k : ℕ) (θ : ℝ) :
    HasDerivAt (cosTaylor (k + 1)) (-sinTaylor k θ) θ := by
  have hfn : cosTaylor (k + 1) = fun x => 1 +
      ∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) := by
    ext x
    unfold cosTaylor
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [add_comm]
    apply congrArg ((1 : ℝ) + ·)
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (2 * (m + 1) : ℕ) = 2 * m + 2 by omega]
  rw [hfn]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      HasDerivAt
        (fun x : ℝ => (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ))
        (-((-1 : ℝ) ^ m * θ ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))) θ := by
    intro m _
    have hp : HasDerivAt (fun x : ℝ => x ^ (2 * m + 2))
        (((2 * m + 2 : ℕ) : ℝ) * θ ^ (2 * m + 1)) θ := by
      simpa using (hasDerivAt_pow (2 * m + 2) θ)
    have hmul := (hp.const_mul ((-1 : ℝ) ^ (m + 1))).div_const (Nat.factorial (2 * m + 2) : ℝ)
    convert hmul using 1
    have hf_ne : (Nat.factorial (2 * m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (Nat.factorial (2 * m + 2) : ℝ) =
        ((2 * m + 2 : ℕ) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ) := by
      have hs : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [hs, Nat.factorial_succ, Nat.cast_mul, ← hs]
    rw [hfac, pow_succ]
    field_simp [hf_ne, hm_ne]
    ring
  have hsum := (hasDerivAt_const θ (1 : ℝ)).add (HasDerivAt.fun_sum hterm)
  convert hsum using 1
  unfold sinTaylor
  rw [zero_add, ← Finset.sum_neg_distrib]

/-- Simultaneous alternating bounds for `cos θ` and `sin θ` on `θ ≥ 0`. -/
lemma cos_sin_alternating_bound (k : ℕ) :
    (∀ θ : ℝ, 0 ≤ θ → 0 ≤ (-1 : ℝ) ^ (k + 1) * (Real.cos θ - cosTaylor k θ)) ∧
    (∀ θ : ℝ, 0 ≤ θ → 0 ≤ (-1 : ℝ) ^ (k + 1) * (Real.sin θ - sinTaylor k θ)) := by
  induction k with
  | zero =>
    have hcos : ∀ θ : ℝ, 0 ≤ θ → 0 ≤ (-1 : ℝ) ^ 1 * (Real.cos θ - cosTaylor 0 θ) := by
      intro θ _
      have hc0 : cosTaylor 0 θ = 1 := by simp [cosTaylor]
      rw [hc0]
      linarith [Real.cos_le_one θ]
    refine ⟨hcos, ?_⟩
    intro θ hθ
    let F : ℝ → ℝ := fun x => (-1 : ℝ) ^ 1 * (Real.sin x - sinTaylor 0 x)
    have hF0 : F 0 = 0 := by simp [F, sinTaylor]
    have hderiv : ∀ x : ℝ, HasDerivAt F ((-1 : ℝ) ^ 1 * (Real.cos x - cosTaylor 0 x)) x :=
      fun x => ((Real.hasDerivAt_sin x).sub (hasDerivAt_sinTaylor 0 x)).const_mul _
    have hmono : MonotoneOn F (Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hderiv x).deriv]
        exact hcos x (interior_subset hx)
    have h0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hθ) hθ
    rwa [hF0] at h0
  | succ m ihm =>
    have hcos_m1 : ∀ θ : ℝ, 0 ≤ θ →
        0 ≤ (-1 : ℝ) ^ (m + 1 + 1) * (Real.cos θ - cosTaylor (m + 1) θ) := by
      intro θ hθ
      let F : ℝ → ℝ := fun x => (-1 : ℝ) ^ (m + 1 + 1) * (Real.cos x - cosTaylor (m + 1) x)
      have hF0 : F 0 = 0 := by
        simp [F, cosTaylor, Finset.sum_range_succ']
      have hderiv : ∀ x : ℝ, HasDerivAt F
          ((-1 : ℝ) ^ (m + 1) * (Real.sin x - sinTaylor m x)) x := by
        intro x
        have h1 := ((Real.hasDerivAt_cos x).sub (hasDerivAt_cosTaylor_succ m x)).const_mul
          ((-1 : ℝ) ^ (m + 1 + 1))
        convert h1 using 1
        rw [pow_succ ((-1 : ℝ)) (m + 1)]
        ring
      have hmono : MonotoneOn F (Ici (0 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn
        · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hderiv x).deriv]
          exact ihm.2 x (interior_subset hx)
      have h0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hθ) hθ
      rwa [hF0] at h0
    refine ⟨hcos_m1, ?_⟩
    intro θ hθ
    let G : ℝ → ℝ := fun x => (-1 : ℝ) ^ (m + 1 + 1) * (Real.sin x - sinTaylor (m + 1) x)
    have hG0 : G 0 = 0 := by
      unfold G sinTaylor
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hderivG : ∀ x : ℝ, HasDerivAt G
        ((-1 : ℝ) ^ (m + 1 + 1) * (Real.cos x - cosTaylor (m + 1) x)) x :=
      fun x => ((Real.hasDerivAt_sin x).sub (hasDerivAt_sinTaylor (m + 1) x)).const_mul _
    have hmonoG : MonotoneOn G (Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun x => (hderivG x).continuousAt).continuousOn
      · exact fun x _ => (hderivG x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hderivG x).deriv]
        exact hcos_m1 x (interior_subset hx)
    have h0 := hmonoG (mem_Ici.mpr le_rfl) (mem_Ici.mpr hθ) hθ
    rwa [hG0] at h0

/-! ## 3. Computable `ℚ` Arithmetic Mirror for Kernel `decide` Verification -/

/-- Structural finite rational sum `∑_{i=0}^{n-1} f i` avoiding `Multiset`/`Quot` in kernel WHNF. -/
def qSum : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => qSum n f + f n

lemma qSum_cast_eq_finset_sum (n : ℕ) (f : ℕ → ℚ) :
    ((qSum n f : ℚ) : ℝ) = ∑ i ∈ Finset.range n, ((f i : ℚ) : ℝ) := by
  induction n with
  | zero => simp [qSum]
  | succ m ihm =>
    simp only [qSum, Rat.cast_add, Finset.sum_range_succ, ihm]

def L_q : ℚ := 605 / 1000

def p_q (pos : Bool) : ℚ := if pos then 501 / 1000 else 500 / 1000

def eps_q (pos : Bool) : ℚ := if pos then 1 else -1

def beta_q : Fin 3 → ℚ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 5 / 3
  | _ => 7 / 3

def alpha_q : Fin 3 → ℚ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2 / 3
  | _ => 4 / 3

def cMat_q : Fin 3 → Fin 3 → ℚ
  | ⟨0, _⟩, ⟨0, _⟩ => 1 / 3
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, _ => 1 / 2
  | ⟨1, _⟩, ⟨0, _⟩ => 3 / 20
  | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2
  | ⟨1, _⟩, _ => 2 / 9
  | _, ⟨0, _⟩ => 3 / 35
  | _, ⟨1, _⟩ => 4 / 9
  | _, _ => 1 / 5

def cpMat_q : Fin 3 → Fin 3 → ℚ
  | ⟨0, _⟩, ⟨0, _⟩ => 2 / 3
  | ⟨0, _⟩, ⟨1, _⟩ => 2 / 5
  | ⟨0, _⟩, _ => 2 / 7
  | ⟨1, _⟩, ⟨0, _⟩ => 2 / 5
  | ⟨1, _⟩, ⟨1, _⟩ => 1 / 7
  | ⟨1, _⟩, _ => 8 / 81
  | _, ⟨0, _⟩ => 2 / 7
  | _, ⟨1, _⟩ => 8 / 81
  | _, _ => 4 / 55

def poch_q (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => poch_q x n * (x + (n : ℚ))

def bernstein_q (f : ℕ → ℚ) (n k : ℕ) : ℚ :=
  qSum (k + 1) fun i => f i * ((Nat.choose k i : ℚ) / (Nat.choose n i : ℚ))

def barX_q (pos : Bool) (j : Fin 3) : ℕ → ℚ
  | 0 => 1
  | 1 =>
    let p := p_q pos
    let e := eps_q pos
    match j.val with
    | 0 => (5 / 3) * p
    | 1 => (9 / 5) * p - e * L_q
    | _ => (12 / 7) * p + e * L_q / 2
  | 2 =>
    if pos then
      match j.val with | 0 => 23 / 10 | 1 => 24 / 10 | _ => 52 / 10
    else
      match j.val with | 0 => 11 / 10 | 1 => 21 / 10 | _ => 13 / 10
  | 3 =>
    if pos then
      match j.val with | 0 => -32 / 10 | 1 => -34 / 10 | _ => -103 / 10
    else
      match j.val with | 0 => -8 / 10 | 1 => -42 / 10 | _ => -29 / 10
  | 4 =>
    if pos then
      match j.val with | 0 => 58 / 10 | 1 => 46 / 10 | _ => 139 / 10
    else
      match j.val with | 0 => 35 / 10 | 1 => 124 / 10 | _ => 59 / 10
  | _ => 0

def barP_q (pos : Bool) (j : Fin 3) : ℕ → ℚ
  | 0 => 1
  | 1 =>
    let e := eps_q pos
    match j.val with
    | 0 => 0
    | 1 => -e * L_q
    | _ => e * L_q / 2
  | 2 =>
    if pos then
      match j.val with | 0 => 74 / 100 | 1 => 118 / 100 | _ => 110 / 100
    else
      match j.val with | 0 => 63 / 100 | 1 => 108 / 100 | _ => 92 / 100
  | 3 =>
    if pos then
      match j.val with | 0 => -22 / 100 | 1 => -72 / 100 | _ => -30 / 100
    else
      match j.val with | 0 => -12 / 100 | 1 => 9 / 100 | _ => -37 / 100
  | 4 =>
    if pos then
      match j.val with | 0 => 72 / 100 | 1 => 59 / 100 | _ => 195 / 100
    else
      match j.val with | 0 => 40 / 100 | 1 => 198 / 100 | _ => 59 / 100
  | _ => 0

def barV_q (pos : Bool) (j : Fin 3) : ℕ → ℚ
  | 0 => 1
  | 1 =>
    let e := eps_q pos
    match j.val with
    | 0 => 0
    | 1 => 0
    | _ => -e * L_q / 2
  | 2 =>
    if pos then
      match j.val with | 0 => 64 / 100 | 1 => 62 / 100 | _ => 64 / 100
    else
      match j.val with | 0 => 54 / 100 | 1 => 54 / 100 | _ => 57 / 100
  | 3 =>
    if pos then
      match j.val with | 0 => -20 / 100 | 1 => -13 / 100 | _ => -26 / 100
    else
      match j.val with | 0 => -10 / 100 | 1 => -4 / 100 | _ => 3 / 100
  | 4 =>
    if pos then
      match j.val with | 0 => 60 / 100 | 1 => 43 / 100 | _ => 27 / 100
    else
      match j.val with | 0 => 31 / 100 | 1 => 25 / 100 | _ => 55 / 100
  | _ => 0

def dPoly_q (pos : Bool) (j : Fin 3) (n : ℕ) : ℚ :=
  if n = 0 then 1
  else if n ≤ 8 then
    let base : ℚ := ((-3 : ℚ) ^ (n / 2)) * (L_q ^ n) / (Nat.factorial n : ℚ)
    let factor : ℚ :=
      if j.val = 0 then
        if n % 2 = 1 then 0 else 2 / (((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ))
      else
        if n % 2 = 1 then eps_q pos * (3 - 2 * (j.val : ℚ)) else 1 / 3
    base * factor
  else 0

/-- Degree shift `d_{jk} ∈ {0, 2}` for `a = β` (`isAlpha = false`) or `a = α` (`isAlpha = true`). -/
def dShift (isAlpha : Bool) (j k : Fin 3) : ℕ :=
  if isAlpha then
    -- `β_j + α_k - 1 - α_{(j+k) mod 3}`: equals `2` iff `j.val + k.val ≥ 3`? Let's check all 9 pairs!
    -- `β = (1, 5/3, 7/3)`, `α = (2, 2/3, 4/3)`.
    match j.val, k.val with
    | 1, 0 => 2
    | 2, 0 => 2
    | 2, 2 => 2
    | _, _ => 0
  else
    -- `β_j + β_k - 1 - β_{(j+k) mod 3}`: `β = (1, 5/3, 7/3)`.
    match j.val, k.val with
    | 1, 2 => 2
    | 2, 1 => 2
    | 2, 2 => 2
    | _, _ => 0

lemma dShift_spec_alpha :
    ∀ j k : Fin 3,
      beta_q j + alpha_q k - 1 - alpha_q ⟨(j.val + k.val) % 3, Nat.mod_lt _ (by decide)⟩ =
        (dShift true j k : ℚ) := by
  decide +kernel

lemma dShift_spec_beta :
    ∀ j k : Fin 3,
      beta_q j + beta_q k - 1 - beta_q ⟨(j.val + k.val) % 3, Nat.mod_lt _ (by decide)⟩ =
        (dShift false j k : ℚ) := by
  decide +kernel

/-- Polynomial coefficients of `B_{a, C}(P, F)_l(y)` in degree `deg ∈ 0..12`. -/
def betaOpCoeff_q (isAlpha : Bool) (P F : Fin 3 → ℕ → ℚ) (l : Fin 3) (deg : ℕ) : ℚ :=
  let a_fn := if isAlpha then alpha_q else beta_q
  let C_fn := if isAlpha then cMat_q else cpMat_q
  qSum 3 fun jv =>
    qSum 3 fun kv =>
      if (jv + kv) % 3 = l.val then
        let j : Fin 3 := ⟨jv % 3, Nat.mod_lt _ (by decide)⟩
        let k : Fin 3 := ⟨kv % 3, Nat.mod_lt _ (by decide)⟩
        let djk := dShift isAlpha j k
        qSum 5 fun m =>
          qSum 5 fun n =>
            if djk + m + n = deg then
              C_fn j k * (L_q ^ djk) * P j m * F k n *
                poch_q (beta_q j) m * poch_q (a_fn k) n /
                poch_q (beta_q j + a_fn k) (m + n)
            else 0
      else 0

/-- First residual triple `R^{(1)}_l = barX_l - barP_l - p y (barX_l + B_{β, c'}(barP, barX)_l)`. -/
def res1_q (pos : Bool) (l : Fin 3) (deg : ℕ) : ℚ :=
  barX_q pos l deg - barP_q pos l deg -
    (if 1 ≤ deg then
      p_q pos * (barX_q pos l (deg - 1) +
        betaOpCoeff_q false (barP_q pos) (barX_q pos) l (deg - 1))
     else 0)

/-- Second residual triple `R^{(2)}_l = d_l * barP_l - barV_l`. -/
def res2_q (pos : Bool) (l : Fin 3) (deg : ℕ) : ℚ :=
  (qSum (deg + 1) fun i => dPoly_q pos l i * barP_q pos l (deg - i)) - barV_q pos l deg

/-- Third residual triple `R^{(3)}_l = barV_l - B_{α, c}(barP, barV)_l`. -/
def res3_q (pos : Bool) (l : Fin 3) (deg : ℕ) : ℚ :=
  barV_q pos l deg - betaOpCoeff_q true (barP_q pos) (barV_q pos) l deg

/-! ## 4. Kernel-Verified Rational Certificates (`decide`) -/

lemma barXPV_bernstein4_bounds :
    ∀ (pos : Bool) (j : Fin 3) (k : Fin 5),
      0 < bernstein_q (barX_q pos j) 4 k.val ∧ bernstein_q (barX_q pos j) 4 k.val < 13 ∧
      0 < bernstein_q (barP_q pos j) 4 k.val ∧ bernstein_q (barP_q pos j) 4 k.val < 13 ∧
      0 < bernstein_q (barV_q pos j) 4 k.val ∧ bernstein_q (barV_q pos j) 4 k.val < 13 := by
  decide +kernel

lemma res_zero_one_vanish :
    ∀ (pos : Bool) (l : Fin 3),
      res1_q pos l 0 = 0 ∧ res1_q pos l 1 = 0 ∧
      res2_q pos l 0 = 0 ∧ res2_q pos l 1 = 0 ∧
      res3_q pos l 0 = 0 ∧ res3_q pos l 1 = 0 := by
  decide +kernel

lemma res1_bernstein10_pos :
    ∀ (pos : Bool) (l : Fin 3) (k : Fin 11),
      (110 / 100000 : ℚ) ≤
        bernstein_q (fun i => eps_q pos * res1_q pos l (i + 2)) 10 k.val := by
  decide +kernel

lemma res2_bernstein10_pos :
    ∀ (pos : Bool) (l : Fin 3) (k : Fin 11),
      (132 / 100000 : ℚ) ≤
        bernstein_q (fun i => eps_q pos * res2_q pos l (i + 2)) 10 k.val := by
  decide +kernel

lemma res3_bernstein10_pos :
    ∀ (pos : Bool) (l : Fin 3) (k : Fin 11),
      (122 / 100000 : ℚ) ≤
        bernstein_q (fun i => eps_q pos * res3_q pos l (i + 2)) 10 k.val := by
  decide +kernel

/-! ### Gamma(`1/3`), Gamma(`2/3`), and `L^{1/3}` rational certificates (`xm = 2, M = 26`) -/

def gammaLo_q (l : ℕ) : ℚ :=
  3 * qSum 26 fun n =>
    ((-1 : ℚ) ^ n) * ((2 : ℚ) ^ (3 * n + l)) /
      ((Nat.factorial n : ℚ) * ((3 * n + l : ℕ) : ℚ))

def gammaHi_q (l : ℕ) : ℚ :=
  gammaLo_q l +
    3 * ((2 : ℚ) ^ (3 * 26 + l)) / ((Nat.factorial 26 : ℚ) * ((3 * 26 + l : ℕ) : ℚ)) +
    1 / (((2 : ℚ) ^ (3 - l)) * ((8 / 3 : ℚ) ^ 8))

lemma gamma_two_thirds_rat_check :
    ((563 / 1000 : ℚ) * gammaHi_q 2) ^ 3 < 4 / 9 ∧
    (4 / 9 : ℚ) < ((564 / 1000 : ℚ) * gammaLo_q 2) ^ 3 ∧
    0 < gammaLo_q 2 := by
  decide +kernel

lemma gamma_one_third_rat_check :
    ((652 / 1000 : ℚ) * gammaHi_q 1) ^ 3 < 16 / 3 ∧
    (16 / 3 : ℚ) < ((653 / 1000 : ℚ) * gammaLo_q 1) ^ 3 ∧
    0 < gammaLo_q 1 := by
  decide +kernel

lemma L_cbrt_rat_check :
    (845 / 1000 : ℚ) ^ 3 < L_q ∧ L_q < (846 / 1000 : ℚ) ^ 3 := by
  decide +kernel

/-! ### Degree-16 Bernstein vertex interpolation (`17 × 3 × 6`) and `125` vertex triples -/

def bEnd_q (pos : Bool) (j : Fin 3) : ℚ :=
  match j.val with
  | 0 => 2 / 3
  | 1 => if pos then 564 / 1000 else 563 / 1000
  | _ => if pos then 653 / 1000 else 652 / 1000

def lEnd_q (pos : Bool) : ℚ := if pos then 846 / 1000 else 845 / 1000

def qExpX (j : Fin 3) : ℕ := match j.val with | 0 => 0 | 1 => 2 | _ => 4
def qExpV (j : Fin 3) : ℕ := match j.val with | 0 => 4 | 1 => 0 | _ => 2

def vertX : Fin 5 → Fin 6 → ℕ
  | ⟨0, _⟩ => ![1000, 0, 0, 1000, 0, 0]
  | ⟨1, _⟩ => ![1012, 185, 33, 1000, 183, 0]
  | ⟨2, _⟩ => ![1068, 299, 139, 1000, 373, 101]
  | ⟨3, _⟩ => ![1096, 379, 326, 1000, 512, 173]
  | _ => ![1196, 527, 977, 1000, 1370, 518]

def vertP : Fin 5 → Fin 6 → ℕ
  | ⟨0, _⟩ => ![1000, 0, 0, 1000, 0, 0]
  | ⟨1, _⟩ => ![1002, 192, 36, 1000, 190, 0]
  | ⟨2, _⟩ => ![1011, 301, 142, 1000, 395, 113]
  | ⟨3, _⟩ => ![1073, 438, 482, 1000, 881, 296]
  | _ => ![1173, 459, 1065, 1000, 1501, 479]

def vertV : Fin 5 → Fin 6 → ℕ
  | ⟨0, _⟩ => ![0, 1002, 0, 0, 1000, 0]
  | ⟨1, _⟩ => ![42, 1003, 256, 0, 1000, 254]
  | ⟨2, _⟩ => ![159, 1009, 428, 135, 1000, 488]
  | ⟨3, _⟩ => ![423, 1043, 612, 399, 1000, 864]
  | _ => ![708, 1100, 640, 603, 1000, 1158]

def hTabX : Fin 17 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 274 | ⟨3, _⟩ => 822 | ⟨4, _⟩ => 1637
  | ⟨5, _⟩ => 2716 | ⟨6, _⟩ => 4065 | ⟨7, _⟩ => 5702 | ⟨8, _⟩ => 7661 | ⟨9, _⟩ => 9999
  | ⟨10, _⟩ => 12707 | ⟨11, _⟩ => 16015 | ⟨12, _⟩ => 20000 | ⟨13, _⟩ => 25733
  | ⟨14, _⟩ => 30000 | ⟨15, _⟩ => 30000 | _ => 40000

def hTabP : Fin 17 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 264 | ⟨3, _⟩ => 793 | ⟨4, _⟩ => 1586
  | ⟨5, _⟩ => 2649 | ⟨6, _⟩ => 3993 | ⟨7, _⟩ => 5643 | ⟨8, _⟩ => 7637 | ⟨9, _⟩ => 10000
  | ⟨10, _⟩ => 12703 | ⟨11, _⟩ => 15958 | ⟨12, _⟩ => 20000 | ⟨13, _⟩ => 22166
  | ⟨14, _⟩ => 25046 | ⟨15, _⟩ => 29997 | _ => 40000

def hTabV : Fin 17 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 271 | ⟨3, _⟩ => 813 | ⟨4, _⟩ => 1627
  | ⟨5, _⟩ => 2715 | ⟨6, _⟩ => 4082 | ⟨7, _⟩ => 5741 | ⟨8, _⟩ => 7709 | ⟨9, _⟩ => 10000
  | ⟨10, _⟩ => 12889 | ⟨11, _⟩ => 16202 | ⟨12, _⟩ => 20000 | ⟨13, _⟩ => 22734
  | ⟨14, _⟩ => 25901 | ⟨15, _⟩ => 30000 | _ => 40000

/-- Degree-16 Bernstein entry `B_{δ, j}` of `(B)` (`R03` L232–235). -/
def interpBEntry_q (F : Bool → Fin 3 → ℕ → ℚ) (qExp : Fin 3 → ℕ) (k : Fin 17)
    (idx : Fin 6) : ℚ :=
  let pos : Bool := idx.val < 3
  let j : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  let s : ℚ :=
    qSum 5 fun m =>
      let deg := 3 * m + qExp j
      if deg ≤ k.val then
        F pos j m * ((Nat.choose k.val deg : ℚ) / (Nat.choose 16 deg : ℚ))
      else 0
  bEnd_q pos j * (lEnd_q pos ^ qExp j) * s

abbrev interpCheck (F : Bool → Fin 3 → ℕ → ℚ) (qExp : Fin 3 → ℕ) (dIdx : Fin 6)
    (M_vert : Fin 5 → Fin 6 → ℕ) (hTab : Fin 17 → ℕ) (k : Fin 17) (j : Fin 6) : Prop :=
  let Bd := interpBEntry_q F qExp k dIdx
  let Bj := interpBEntry_q F qExp k j
  let h := hTab k
  let n : ℕ := min 3 (h / 10000)
  let tp : ℕ := h - 10000 * n
  let n0 : Fin 5 := ⟨n, by omega⟩
  let n1 : Fin 5 := ⟨n + 1, by omega⟩
  let interpVal : ℚ :=
    (((10000 - tp : ℕ) : ℚ) * (M_vert n0 j : ℚ) + (tp : ℚ) * (M_vert n1 j : ℚ))
  let sig : ℚ := if j.val < 3 then 1 else -1
  0 ≤ Bj ∧ 0 < Bd ∧ 0 ≤ sig * (Bd * interpVal - (10000000 : ℚ) * Bj)

lemma interpCheck_X :
    ∀ (k : Fin 17) (j : Fin 6),
      interpCheck barX_q qExpX ⟨3, by decide⟩ vertX hTabX k j := by
  decide +kernel

lemma interpCheck_P :
    ∀ (k : Fin 17) (j : Fin 6),
      interpCheck barP_q qExpX ⟨3, by decide⟩ vertP hTabP k j := by
  decide +kernel

lemma interpCheck_V :
    ∀ (k : Fin 17) (j : Fin 6),
      interpCheck barV_q qExpV ⟨4, by decide⟩ vertV hTabV k j := by
  decide +kernel

def vertexA_nat (ix iy iz : Fin 5) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    vertX ix ⟨i.val, by omega⟩ *
      vertP iy ⟨j.val, by omega⟩ *
      vertV iz ⟨(2 + 3 - i.val + 3 - j.val) % 3, by omega⟩

def vertexB_nat (ix iy iz : Fin 5) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    vertX ix ⟨3 + i.val, by omega⟩ *
      vertP iy ⟨3 + j.val, by omega⟩ *
      vertV iz ⟨3 + (1 + 3 - i.val + 3 - j.val) % 3, by omega⟩

lemma vertex_triples_991 :
    ∀ (ix iy iz : Fin 5),
      0 < vertexB_nat ix iy iz ∧
      1000 * vertexA_nat ix iy iz ≤ 991 * vertexB_nat ix iy iz := by
  decide

/-! ## 5. Analytic Real Consequences: `Γ(1/3)`, `Γ(2/3)`, `L/r`, `1/m_j`, and `product_bound_991` -/

/-- Exact `R03` frequency scale `r = ω / √3 = 2π / (3 √3)`. -/
noncomputable def r_r03 : ℝ := ω / Real.sqrt 3

/-- Exact `R03` half-interval rescaling constant `L = 0.605`. -/
noncomputable def L_r03 : ℝ := 605 / 1000

lemma r_r03_pos : 0 < r_r03 := by
  unfold r_r03 ω
  positivity

lemma L_div_r_bounds : 1 / 2 < L_r03 / r_r03 ∧ L_r03 / r_r03 < 501 / 1000 := by
  unfold L_r03 r_r03 ω
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_pos : (0 : ℝ) < 2 * Real.pi / 3 / Real.sqrt 3 := by positivity
  constructor
  · rw [lt_div_iff₀ hr_pos]
    have hlt_sq : (1 / 2 * (2 * Real.pi / 3 / Real.sqrt 3)) ^ 2 < (605 / 1000 : ℝ) ^ 2 := by
      have h1 : (1 / 2 * (2 * Real.pi / 3 / Real.sqrt 3)) ^ 2 = Real.pi ^ 2 / 27 := by
        field_simp [hs3_pos.ne']
        rw [hs3_sq]
        ring
      rw [h1]
      have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 :=
        sq_lt_sq' (by linarith [Real.pi_pos]) hpi_lt
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt_sq
  · rw [div_lt_iff₀ hr_pos]
    have hlt_sq : (605 / 1000 : ℝ) ^ 2 < (501 / 1000 * (2 * Real.pi / 3 / Real.sqrt 3)) ^ 2 := by
      have h1 : (501 / 1000 * (2 * Real.pi / 3 / Real.sqrt 3)) ^ 2 =
          (501 / 1000) ^ 2 * 4 * Real.pi ^ 2 / 27 := by
        field_simp [hs3_pos.ne']
        rw [hs3_sq]
        ring
      rw [h1]
      have hpi2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 :=
        sq_lt_sq' (by linarith) hpi_gt
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq

lemma L_cbrt_bounds :
    (845 / 1000 : ℝ) < L_r03 ^ ((1 : ℝ) / 3) ∧ L_r03 ^ ((1 : ℝ) / 3) < (846 / 1000 : ℝ) := by
  have hcheck := L_cbrt_rat_check
  have hL_pos : (0 : ℝ) ≤ L_r03 := by unfold L_r03; norm_num
  have hcube : (L_r03 ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = L_r03 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos]
    norm_num
  have hL_eq : L_r03 = ((L_q : ℚ) : ℝ) := by unfold L_r03 L_q; norm_num
  have h1 : ((845 / 1000 : ℝ) ^ (3 : ℕ)) < (L_r03 ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [hcube, hL_eq]
    have hq : ((((845 / 1000 : ℚ) ^ 3 : ℚ)) : ℝ) < (L_q : ℝ) := Rat.cast_lt.mpr hcheck.1
    simpa using hq
  have h2 : (L_r03 ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < ((846 / 1000 : ℝ) ^ (3 : ℕ)) := by
    rw [hcube, hL_eq]
    have hq : (L_q : ℝ) < ((((846 / 1000 : ℚ) ^ 3 : ℚ)) : ℝ) := Rat.cast_lt.mpr hcheck.2
    simpa using hq
  exact ⟨lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg hL_pos _) h1,
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) h2⟩

/-- Non-singular cubic Gamma integral `Γ(l/3) = 3 ∫_0^∞ x^{l-1} exp(-x³) dx` (`l ∈ {1, 2}`). -/
private lemma gamma_third_cubic_integral (l : ℕ) (hl : l = 1 ∨ l = 2) :
    Real.Gamma ((l : ℝ) / 3) =
      3 * ∫ x in Ioi (0 : ℝ), x ^ (l - 1) * Real.exp (-(x ^ (3 : ℕ))) := by
  have hq : (-1 : ℝ) < ((l - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)
  have hint := integral_rpow_mul_exp_neg_rpow (p := 3) (q := ((l - 1 : ℕ) : ℝ)) (by norm_num) hq
  have hl_ge : 1 ≤ l := by rcases hl with rfl | rfl <;> omega
  have harg : (((l - 1 : ℕ) : ℝ) + 1) / 3 = (l : ℝ) / 3 := by
    rw [Nat.cast_sub hl_ge, Nat.cast_one, sub_add_cancel]
  rw [harg] at hint
  have hcongr :
      (∫ x in Ioi (0 : ℝ), x ^ (l - 1) * Real.exp (-(x ^ (3 : ℕ)))) =
        ∫ x in Ioi (0 : ℝ), x ^ ((l - 1 : ℕ) : ℝ) * Real.exp (-x ^ (3 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hcongr, hint]
  ring

private lemma gamma_cubic_enclosure (l : ℕ) (hl : l = 1 ∨ l = 2) :
    ((gammaLo_q l : ℚ) : ℝ) ≤ Real.Gamma ((l : ℝ) / 3) ∧
      Real.Gamma ((l : ℝ) / 3) ≤ ((gammaHi_q l : ℚ) : ℝ) := by
  have hl_ge : 1 ≤ l := by rcases hl with rfl | rfl <;> omega
  have hl_le : l ≤ 2 := by rcases hl with rfl | rfl <;> omega
  let f : ℝ → ℝ := fun x => x ^ (l - 1) * Real.exp (-(x ^ (3 : ℕ)))
  have hGamma_eq : Real.Gamma ((l : ℝ) / 3) = 3 * ∫ x in Ioi (0 : ℝ), f x :=
    gamma_third_cubic_integral l hl
  have hGamma_pos : 0 < Real.Gamma ((l : ℝ) / 3) :=
    Real.Gamma_pos_of_pos (by rcases hl with rfl | rfl <;> norm_num)
  have hf_int_Ioi0 : IntegrableOn f (Ioi (0 : ℝ)) volume := by
    by_contra hnot
    have hzero : ∫ x in Ioi (0 : ℝ), f x = 0 := integral_undef hnot
    rw [hzero, mul_zero] at hGamma_eq
    linarith
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 2 ∪ Ioi (2 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 2) (Ioi (2 : ℝ)) := Ioc_disjoint_Ioi_same
  have hf_int_Ioc : IntegrableOn f (Ioc (0 : ℝ) 2) volume :=
    hf_int_Ioi0.mono_set (by rw [hunion]; exact subset_union_left)
  have hf_int_Ioi2 : IntegrableOn f (Ioi (2 : ℝ)) volume :=
    hf_int_Ioi0.mono_set (by rw [hunion]; exact subset_union_right)
  have hsplit : ∫ x in Ioi (0 : ℝ), f x =
      (∫ x in Ioc (0 : ℝ) 2, f x) + ∫ x in Ioi (2 : ℝ), f x := by
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ioi hf_int_Ioc hf_int_Ioi2
  -- Evaluate polynomial integral on `Ioc 0 2` for `expNegTaylor k (x^3)` (`k = 26, 27`).
  have hpoly_int : ∀ k : ℕ,
      3 * (∫ x in Ioc (0 : ℝ) 2, x ^ (l - 1) * expNegTaylor k (x ^ (3 : ℕ))) =
        3 * ∑ n ∈ Finset.range k,
          ((-1 : ℝ) ^ n) * ((2 : ℝ) ^ (3 * n + l)) /
            ((Nat.factorial n : ℝ) * ((3 * n + l : ℕ) : ℝ)) := by
    intro k
    have hfn : (fun x : ℝ => x ^ (l - 1) * expNegTaylor k (x ^ (3 : ℕ))) =
        fun x => ∑ n ∈ Finset.range k,
          ((-1 : ℝ) ^ n / (Nat.factorial n : ℝ)) * x ^ (3 * n + l - 1) := by
      ext x
      unfold expNegTaylor
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hneg : (-(x ^ (3 : ℕ))) ^ n = (-1 : ℝ) ^ n * x ^ (3 * n) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      have hexp_eq : (l - 1) + 3 * n = 3 * n + l - 1 := by omega
      rw [hneg]
      calc
        x ^ (l - 1) * ((-1 : ℝ) ^ n * x ^ (3 * n) / (Nat.factorial n : ℝ))
          = ((-1 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (x ^ (l - 1) * x ^ (3 * n)) := by ring
        _ = ((-1 : ℝ) ^ n / (Nat.factorial n : ℝ)) * x ^ (3 * n + l - 1) := by
            rw [← pow_add, hexp_eq]
    rw [hfn, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    rw [intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have hm_pos : 1 ≤ 3 * n + l := by omega
      have hexp_succ : (3 * n + l - 1) + 1 = 3 * n + l := by omega
      have hden : ((3 * n + l - 1 : ℕ) : ℝ) + 1 = ((3 * n + l : ℕ) : ℝ) := by
        exact_mod_cast hexp_succ
      rw [intervalIntegral.integral_const_mul, integral_pow, hexp_succ,
        zero_pow (by omega : 3 * n + l ≠ 0), sub_zero, hden]
      have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h3nl_ne : ((3 * n + l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hfac_ne, h3nl_ne]
    · intro n _
      exact ((continuous_pow (3 * n + l - 1)).const_mul _).intervalIntegrable 0 2
  have hIoc_lo :
      ((gammaLo_q l : ℚ) : ℝ) ≤ 3 * ∫ x in Ioc (0 : ℝ) 2, f x := by
    have hlo_eq : ((gammaLo_q l : ℚ) : ℝ) =
        3 * (∫ x in Ioc (0 : ℝ) 2, x ^ (l - 1) * expNegTaylor 26 (x ^ (3 : ℕ))) := by
      rw [hpoly_int 26]
      unfold gammaLo_q
      rw [Rat.cast_mul, Rat.cast_ofNat, qSum_cast_eq_finset_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      rfl
    rw [hlo_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hpoly_integrable :
        IntegrableOn (fun x : ℝ => x ^ (l - 1) * expNegTaylor 26 (x ^ (3 : ℕ)))
          (Ioc (0 : ℝ) 2) volume := by
      have hcont : Continuous (fun x : ℝ => x ^ (l - 1) * expNegTaylor 26 (x ^ (3 : ℕ))) := by
        unfold expNegTaylor
        exact (continuous_pow _).mul
          (continuous_finsetSum _ fun n _ => ((continuous_pow 3).neg.pow n).div_const _)
      exact hcont.integrableOn_Ioc
    refine setIntegral_mono_on hpoly_integrable hf_int_Ioc measurableSet_Ioc fun x hx => ?_
    have hexp_ge := exp_neg_alternating_bound 26 (pow_nonneg hx.1.le 3)
    have h1 : (-1 : ℝ) ^ 26 = 1 := by norm_num
    rw [h1, one_mul, sub_nonneg] at hexp_ge
    exact mul_le_mul_of_nonneg_left hexp_ge (pow_nonneg hx.1.le _)
  have hIoc_hi :
      3 * ∫ x in Ioc (0 : ℝ) 2, f x ≤
        ((gammaLo_q l : ℚ) : ℝ) +
          3 * ((2 : ℝ) ^ (3 * 26 + l)) /
            ((Nat.factorial 26 : ℝ) * ((3 * 26 + l : ℕ) : ℝ)) := by
    have hhi_eq :
        ((gammaLo_q l : ℚ) : ℝ) +
            3 * ((2 : ℝ) ^ (3 * 26 + l)) /
              ((Nat.factorial 26 : ℝ) * ((3 * 26 + l : ℕ) : ℝ)) =
          3 * (∫ x in Ioc (0 : ℝ) 2, x ^ (l - 1) * expNegTaylor 27 (x ^ (3 : ℕ))) := by
      rw [hpoly_int 27, Finset.sum_range_succ, mul_add]
      congr 1
      · unfold gammaLo_q
        rw [Rat.cast_mul, Rat.cast_ofNat, qSum_cast_eq_finset_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ => by push_cast; rfl
      · have h1 : (-1 : ℝ) ^ 26 = 1 := by norm_num
        rw [h1, one_mul]
        ring
    rw [hhi_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hpoly_integrable :
        IntegrableOn (fun x : ℝ => x ^ (l - 1) * expNegTaylor 27 (x ^ (3 : ℕ)))
          (Ioc (0 : ℝ) 2) volume := by
      have hcont : Continuous (fun x : ℝ => x ^ (l - 1) * expNegTaylor 27 (x ^ (3 : ℕ))) := by
        unfold expNegTaylor
        exact (continuous_pow _).mul
          (continuous_finsetSum _ fun n _ => ((continuous_pow 3).neg.pow n).div_const _)
      exact hcont.integrableOn_Ioc
    refine setIntegral_mono_on hf_int_Ioc hpoly_integrable measurableSet_Ioc fun x hx => ?_
    have hexp_le := exp_neg_alternating_bound 27 (pow_nonneg hx.1.le 3)
    have h1 : (-1 : ℝ) ^ 27 = -1 := by norm_num
    rw [h1, neg_one_mul, neg_nonneg, sub_nonpos] at hexp_le
    exact mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hx.1.le _)
  -- Tail integral on `(2, ∞)`: `0 ≤ 3 * ∫_{Ioi 2} f ≤ exp(-8) / 2^{3-l} ≤ 1 / (2^{3-l} * (8/3)^8)`.
  have hIoi2_nonneg : 0 ≤ 3 * ∫ x in Ioi (2 : ℝ), f x :=
    mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Ioi fun x hx =>
        mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) _) (Real.exp_pos _).le)
  have hderiv_cubic : ∀ x ∈ Ici (2 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ (3 : ℕ))))
        (3 * x ^ 2 * Real.exp (-(x ^ (3 : ℕ)))) x := by
    intro x _
    have hp : HasDerivAt (fun t : ℝ => -(t ^ (3 : ℕ))) (-(((3 : ℕ) : ℝ) * x ^ (3 - 1))) x :=
      (hasDerivAt_pow 3 x).fun_neg
    convert hp.exp.fun_neg using 1
    norm_num
    ring
  have htendsto_cubic :
      Tendsto (fun t : ℝ => -Real.exp (-(t ^ (3 : ℕ)))) atTop (𝓝 (0 : ℝ)) := by
    have hpow : Tendsto (fun t : ℝ => t ^ (3 : ℕ)) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow).neg
  have htail_exact :
      ∫ x in Ioi (2 : ℝ), 3 * x ^ 2 * Real.exp (-(x ^ (3 : ℕ))) = Real.exp (-8) := by
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_cubic
      (fun x hx => by
        have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
        positivity)
      htendsto_cubic
    rw [hftc]
    norm_num
  have htail_int :
      IntegrableOn (fun x : ℝ => 3 * x ^ 2 * Real.exp (-(x ^ (3 : ℕ)))) (Ioi (2 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv_cubic
      (fun x hx => by
        have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
        positivity)
      htendsto_cubic
  have hIoi2_hi :
      3 * ∫ x in Ioi (2 : ℝ), f x ≤
        1 / (((2 : ℝ) ^ (3 - l)) * ((8 / 3 : ℝ) ^ 8)) := by
    have hpw : ∀ x ∈ Ioi (2 : ℝ),
        3 * f x ≤ (1 / ((2 : ℝ) ^ (3 - l))) * (3 * x ^ 2 * Real.exp (-(x ^ (3 : ℕ)))) := by
      intro x hx
      have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
      dsimp [f]
      have hpow_le : (2 : ℝ) ^ (3 - l) * x ^ (l - 1) ≤ x ^ 2 := by
        rcases hl with rfl | rfl
        · norm_num
          nlinarith
        · norm_num
          nlinarith
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (3 - l) := by positivity
      have hdiv : x ^ (l - 1) ≤ (1 / ((2 : ℝ) ^ (3 - l))) * x ^ 2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' h2_pos]
        exact hpow_le
      have hexp_pos : 0 ≤ 3 * Real.exp (-(x ^ (3 : ℕ))) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hdiv hexp_pos]
    calc
      3 * ∫ x in Ioi (2 : ℝ), f x
        = ∫ x in Ioi (2 : ℝ), 3 * f x := (integral_const_mul 3 _).symm
      _ ≤ ∫ x in Ioi (2 : ℝ),
            (1 / ((2 : ℝ) ^ (3 - l))) * (3 * x ^ 2 * Real.exp (-(x ^ (3 : ℕ)))) :=
          setIntegral_mono_on (hf_int_Ioi2.const_mul 3) (htail_int.const_mul _)
            measurableSet_Ioi hpw
      _ = (1 / ((2 : ℝ) ^ (3 - l))) * Real.exp (-8) := by
          rw [integral_const_mul, htail_exact]
      _ ≤ 1 / (((2 : ℝ) ^ (3 - l)) * ((8 / 3 : ℝ) ^ 8)) := by
          have hexp_inv : Real.exp (-8) ≤ 1 / ((8 / 3 : ℝ) ^ 8) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by positivity) exp_eight_ge
          calc
            (1 / ((2 : ℝ) ^ (3 - l))) * Real.exp (-8)
              ≤ (1 / ((2 : ℝ) ^ (3 - l))) * (1 / ((8 / 3 : ℝ) ^ 8)) :=
                mul_le_mul_of_nonneg_left hexp_inv (by positivity)
            _ = 1 / (((2 : ℝ) ^ (3 - l)) * ((8 / 3 : ℝ) ^ 8)) := by ring
  rw [hGamma_eq, hsplit, mul_add]
  refine ⟨by linarith, ?_⟩
  have hcast_hi : ((gammaHi_q l : ℚ) : ℝ) =
      ((gammaLo_q l : ℚ) : ℝ) +
        3 * ((2 : ℝ) ^ (3 * 26 + l)) /
          ((Nat.factorial 26 : ℝ) * ((3 * 26 + l : ℕ) : ℝ)) +
        1 / (((2 : ℝ) ^ (3 - l)) * ((8 / 3 : ℝ) ^ 8)) := by
    unfold gammaHi_q
    push_cast
    rfl
  rw [hcast_hi]
  linarith

/-- Exact `R03` normalization vector `b = (2/3, (4/9)^{1/3}/Γ(2/3), (16/3)^{1/3}/Γ(1/3))`. -/
noncomputable def bVec_r03 (j : Fin 3) : ℝ :=
  match j.val with
  | 0 => 2 / 3
  | 1 => (4 / 9 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3)
  | _ => (16 / 3 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (1 / 3)

lemma bVec_r03_pos (j : Fin 3) : 0 < bVec_r03 j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl | rfl | rfl
  · dsimp [bVec_r03]; norm_num
  · dsimp [bVec_r03]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  · dsimp [bVec_r03]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))

lemma bVec_r03_bounds :
    (563 / 1000 : ℝ) < bVec_r03 1 ∧ bVec_r03 1 < (564 / 1000 : ℝ) ∧
    (652 / 1000 : ℝ) < bVec_r03 2 ∧ bVec_r03 2 < (653 / 1000 : ℝ) := by
  have hg2 := gamma_cubic_enclosure 2 (Or.inr rfl)
  have hg1 := gamma_cubic_enclosure 1 (Or.inl rfl)
  have hc2 := gamma_two_thirds_rat_check
  have hc1 := gamma_one_third_rat_check
  have hG2_pos : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG1_pos : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hcube49 : ((4 / 9 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 / 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hcube163 : ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 16 / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hb1 : bVec_r03 1 = (4 / 9 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) := rfl
  have hb2 : bVec_r03 2 = (16 / 3 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (1 / 3) := rfl
  rw [hb1, hb2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hG2_pos]
    have hpow : (563 / 1000 * Real.Gamma (2 / 3)) ^ (3 : ℕ) <
        ((4 / 9 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [hcube49]
      calc
        (563 / 1000 * Real.Gamma (2 / 3)) ^ 3
          ≤ (563 / 1000 * ((gammaHi_q 2 : ℚ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by simpa using hg2.2) (by norm_num)) 3
        _ < 4 / 9 := by
            have hq := Rat.cast_lt (K := ℝ).mpr hc2.1
            push_cast at hq
            exact hq
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow
  · rw [div_lt_iff₀ hG2_pos]
    have hlo2_pos : (0 : ℝ) < ((gammaLo_q 2 : ℚ) : ℝ) := by exact_mod_cast hc2.2.2
    have hpow : ((4 / 9 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) <
        (564 / 1000 * Real.Gamma (2 / 3)) ^ (3 : ℕ) := by
      rw [hcube49]
      calc
        (4 / 9 : ℝ) < (564 / 1000 * ((gammaLo_q 2 : ℚ) : ℝ)) ^ 3 := by
            have hq := Rat.cast_lt (K := ℝ).mpr hc2.2.1
            push_cast at hq
            exact hq
        _ ≤ (564 / 1000 * Real.Gamma (2 / 3)) ^ 3 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by simpa using hg2.1) (by norm_num)) 3
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow
  · rw [lt_div_iff₀ hG1_pos]
    have hpow : (652 / 1000 * Real.Gamma (1 / 3)) ^ (3 : ℕ) <
        ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [hcube163]
      calc
        (652 / 1000 * Real.Gamma (1 / 3)) ^ 3
          ≤ (652 / 1000 * ((gammaHi_q 1 : ℚ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by simpa using hg1.2) (by norm_num)) 3
        _ < 16 / 3 := by
            have hq := Rat.cast_lt (K := ℝ).mpr hc1.1
            push_cast at hq
            exact hq
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow
  · rw [div_lt_iff₀ hG1_pos]
    have hlo1_pos : (0 : ℝ) < ((gammaLo_q 1 : ℚ) : ℝ) := by exact_mod_cast hc1.2.2
    have hpow : ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) <
        (653 / 1000 * Real.Gamma (1 / 3)) ^ (3 : ℕ) := by
      rw [hcube163]
      calc
        (16 / 3 : ℝ) < (653 / 1000 * ((gammaLo_q 1 : ℚ) : ℝ)) ^ 3 := by
            have hq := Rat.cast_lt (K := ℝ).mpr hc1.2.1
            push_cast at hq
            exact hq
        _ ≤ (653 / 1000 * Real.Gamma (1 / 3)) ^ 3 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by simpa using hg1.1) (by norm_num)) 3
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow

/-! ## 6. Real Polynomials `barX`, `barP`, `barV`, `invM`, and Signed Residual Inequalities -/

noncomputable def barX_eval (pos : Bool) (j : Fin 3) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 5, ((barX_q pos j i : ℚ) : ℝ) * y ^ i

noncomputable def barP_eval (pos : Bool) (j : Fin 3) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 5, ((barP_q pos j i : ℚ) : ℝ) * y ^ i

noncomputable def barV_eval (pos : Bool) (j : Fin 3) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 5, ((barV_q pos j i : ℚ) : ℝ) * y ^ i

noncomputable def dPoly_eval (pos : Bool) (j : Fin 3) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 9, ((dPoly_q pos j i : ℚ) : ℝ) * y ^ i

lemma bernsteinCoeff_cast_eq (f : ℕ → ℚ) (n k : ℕ) :
    bernsteinCoeff (fun i => ((f i : ℚ) : ℝ)) n k = ((bernstein_q f n k : ℚ) : ℝ) := by
  unfold bernsteinCoeff bernstein_q
  rw [qSum_cast_eq_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rfl

lemma barXPV_eval_bounds (pos : Bool) (j : Fin 3) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (0 < barX_eval pos j y ∧ barX_eval pos j y < 13) ∧
    (0 < barP_eval pos j y ∧ barP_eval pos j y < 13) ∧
    (0 < barV_eval pos j y ∧ barV_eval pos j y < 13) := by
  refine ⟨?_, ?_, ?_⟩
  · apply bernstein_strict_bounds_Icc _ 4 hy
    · intro k hk
      rw [bernsteinCoeff_cast_eq]
      exact_mod_cast (barXPV_bernstein4_bounds pos j ⟨k, Finset.mem_range.mp hk⟩).1
    · intro k hk
      rw [bernsteinCoeff_cast_eq]
      exact_mod_cast (barXPV_bernstein4_bounds pos j ⟨k, Finset.mem_range.mp hk⟩).2.1
  · apply bernstein_strict_bounds_Icc _ 4 hy
    · intro k hk
      rw [bernsteinCoeff_cast_eq]
      exact_mod_cast (barXPV_bernstein4_bounds pos j ⟨k, Finset.mem_range.mp hk⟩).2.2.1
    · intro k hk
      rw [bernsteinCoeff_cast_eq]
      exact_mod_cast (barXPV_bernstein4_bounds pos j ⟨k, Finset.mem_range.mp hk⟩).2.2.2.1
  · apply bernstein_strict_bounds_Icc _ 4 hy
    · intro k hk
      rw [bernsteinCoeff_cast_eq]
      exact_mod_cast (barXPV_bernstein4_bounds pos j ⟨k, Finset.mem_range.mp hk⟩).2.2.2.2.1
    · intro k hk
      rw [bernsteinCoeff_cast_eq]
      exact_mod_cast (barXPV_bernstein4_bounds pos j ⟨k, Finset.mem_range.mp hk⟩).2.2.2.2.2

/-- Exact reciprocal multiplier `1 / m_j(u)` (`R03` L85–87). -/
noncomputable def invM (pos : Bool) (j : Fin 3) (u : ℝ) : ℝ :=
  if j.val = 0 then
    if u = 0 then 1 else 2 * (1 - Real.cos (Real.sqrt 3 * u)) / (3 * u ^ 2)
  else
    let eps : ℝ := if pos then 1 else -1
    (2 + Real.cos (Real.sqrt 3 * u) +
      (3 - 2 * (j.val : ℝ)) * eps * Real.sqrt 3 * Real.sin (Real.sqrt 3 * u)) / 3

lemma invM_sub_dPoly_le (pos : Bool) (j : Fin 3) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |invM pos j (L_r03 * y) - dPoly_eval pos j y| ≤ (1 / 100000 : ℝ) * y ^ 2 := by
  let u : ℝ := L_r03 * y
  have hu_nonneg : 0 ≤ u := by dsimp [u, L_r03]; linarith [hy.1]
  let θ : ℝ := Real.sqrt 3 * u
  have hθ_nonneg : 0 ≤ θ := mul_nonneg (Real.sqrt_nonneg 3) hu_nonneg
  have hθ_le : θ ≤ (105 / 100 : ℝ) * y := by
    dsimp [θ, u, L_r03]
    have hs3 : Real.sqrt 3 ≤ 105 / 60.5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 105 / 60.5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [hy.1]
  have hy_pow9 : y ^ 9 ≤ y ^ 2 := pow_le_pow_of_le_one hy.1 hy.2 (by omega)
  have hy_pow10 : y ^ 10 ≤ y ^ 2 := pow_le_pow_of_le_one hy.1 hy.2 (by omega)
  have hθ2 : θ ^ 2 = 3 * u ^ 2 := by
    dsimp [θ]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl | rfl | rfl
  · -- Component `j = 0`: `2 * (1 - cos θ) / θ^2` vs `dPoly_eval pos 0 y`
    by_cases hy0 : y = 0
    · subst hy0
      simp [invM, dPoly_eval, dPoly_q, Finset.sum_range_succ]
    · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have hu_ne : u ≠ 0 := mul_ne_zero (by unfold L_r03; norm_num) hy0
      have hθ_pos : 0 < θ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by dsimp [u, L_r03]; positivity)
      have hcos5 := (cos_sin_alternating_bound 5).1 θ hθ_nonneg
      have hcos4 := (cos_sin_alternating_bound 4).1 θ hθ_nonneg
      have h1 : (-1 : ℝ) ^ 6 = 1 := by norm_num
      have h2 : (-1 : ℝ) ^ 5 = -1 := by norm_num
      rw [h1, one_mul, sub_nonneg] at hcos5
      rw [h2, neg_one_mul, neg_nonneg, sub_nonpos] at hcos4
      have hd0_eq :
          2 * (1 - cosTaylor 5 θ) / (3 * u ^ 2) = dPoly_eval pos 0 y := by
        unfold cosTaylor dPoly_eval dPoly_q L_q
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hu2_ne : 3 * u ^ 2 ≠ 0 := by positivity
        have hθ4 : θ ^ 4 = 3 ^ 2 * u ^ 4 := by
          calc θ ^ 4 = (θ ^ 2) ^ 2 := by ring
            _ = (3 * u ^ 2) ^ 2 := by rw [hθ2]
            _ = 3 ^ 2 * u ^ 4 := by ring
        have hθ6 : θ ^ 6 = 3 ^ 3 * u ^ 6 := by
          calc θ ^ 6 = (θ ^ 2) ^ 3 := by ring
            _ = (3 * u ^ 2) ^ 3 := by rw [hθ2]
            _ = 3 ^ 3 * u ^ 6 := by ring
        have hθ8 : θ ^ 8 = 3 ^ 4 * u ^ 8 := by
          calc θ ^ 8 = (θ ^ 2) ^ 4 := by ring
            _ = (3 * u ^ 2) ^ 4 := by rw [hθ2]
            _ = 3 ^ 4 * u ^ 8 := by ring
        have hθ10 : θ ^ 10 = 3 ^ 5 * u ^ 10 := by
          calc θ ^ 10 = (θ ^ 2) ^ 5 := by ring
            _ = (3 * u ^ 2) ^ 5 := by rw [hθ2]
            _ = 3 ^ 5 * u ^ 10 := by ring
        rw [hθ2, hθ4, hθ6, hθ8, hθ10]
        dsimp [u, L_r03]
        field_simp [hu2_ne]
        norm_num
        ring
      have hinv_eq : invM pos 0 u = 2 * (1 - Real.cos θ) / (3 * u ^ 2) := by
        simp [invM, hu_ne, θ]
      change |invM pos 0 u - dPoly_eval pos 0 y| ≤ (1 / 100000 : ℝ) * y ^ 2
      rw [hinv_eq, ← hd0_eq]
      have hdiff_nonpos :
          2 * (1 - Real.cos θ) / (3 * u ^ 2) - 2 * (1 - cosTaylor 5 θ) / (3 * u ^ 2) ≤ 0 := by
        have hnum : 2 * (1 - Real.cos θ) ≤ 2 * (1 - cosTaylor 5 θ) := by linarith
        exact sub_nonpos.mpr (div_le_div_of_nonneg_right hnum (by positivity))
      have hcos6 := (cos_sin_alternating_bound 6).1 θ hθ_nonneg
      have h3 : (-1 : ℝ) ^ 7 = -1 := by norm_num
      rw [h3, neg_one_mul, neg_nonneg, sub_nonpos] at hcos6
      have hstep6 : cosTaylor 6 θ = cosTaylor 5 θ + θ ^ 12 / (Nat.factorial 12 : ℝ) := by
        unfold cosTaylor
        rw [Finset.sum_range_succ]
        norm_num
      rw [hstep6] at hcos6
      have hdiff_ge :
          -(2 * θ ^ 10 / (Nat.factorial 12 : ℝ)) ≤
            2 * (1 - Real.cos θ) / (3 * u ^ 2) - 2 * (1 - cosTaylor 5 θ) / (3 * u ^ 2) := by
        rw [← sub_div, ← hθ2]
        have hθ2_pos : 0 < θ ^ 2 := by positivity
        rw [le_div_iff₀ hθ2_pos]
        have h12 : (-(2 * θ ^ 10 / (Nat.factorial 12 : ℝ))) * θ ^ 2 =
            -(2 * (θ ^ 12 / (Nat.factorial 12 : ℝ))) := by ring
        rw [h12]
        linarith
      rw [abs_le]
      refine ⟨?_, by linarith [show (0 : ℝ) ≤ (1 / 100000 : ℝ) * y ^ 2 by positivity]⟩
      have hθ10_le : 2 * θ ^ 10 / (Nat.factorial 12 : ℝ) ≤ (1 / 100000 : ℝ) * y ^ 2 := by
        calc
          2 * θ ^ 10 / (Nat.factorial 12 : ℝ)
            ≤ 2 * ((105 / 100 : ℝ) * y) ^ 10 / (Nat.factorial 12 : ℝ) := by
              gcongr
          _ = (2 * (105 / 100 : ℝ) ^ 10 / (Nat.factorial 12 : ℝ)) * y ^ 10 := by ring
          _ ≤ (2 * (105 / 100 : ℝ) ^ 10 / (Nat.factorial 12 : ℝ)) * y ^ 2 :=
              mul_le_mul_of_nonneg_left hy_pow10 (by positivity)
          _ ≤ (1 / 100000 : ℝ) * y ^ 2 :=
              mul_le_mul_of_nonneg_right (by norm_num [Nat.factorial]) (sq_nonneg y)
      linarith
  · -- Component `j = 1`
    have hcos4 := (cos_sin_alternating_bound 4).1 θ hθ_nonneg
    have hcos5 := (cos_sin_alternating_bound 5).1 θ hθ_nonneg
    have hsin3 := (cos_sin_alternating_bound 3).2 θ hθ_nonneg
    have hsin4 := (cos_sin_alternating_bound 4).2 θ hθ_nonneg
    rw [show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul, neg_nonneg, sub_nonpos] at hcos4
    rw [show (-1 : ℝ) ^ 6 = 1 by norm_num, one_mul, sub_nonneg] at hcos5
    rw [show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul, sub_nonneg] at hsin3
    rw [show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul, neg_nonneg, sub_nonpos] at hsin4
    have hcos_abs : |Real.cos θ - cosTaylor 4 θ| ≤ θ ^ 10 / (Nat.factorial 10 : ℝ) := by
      have hstep : cosTaylor 5 θ = cosTaylor 4 θ - θ ^ 10 / (Nat.factorial 10 : ℝ) := by
        unfold cosTaylor; rw [Finset.sum_range_succ]; norm_num; ring
      rw [hstep] at hcos5
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsin_abs : |Real.sin θ - sinTaylor 3 θ| ≤ θ ^ 9 / (Nat.factorial 9 : ℝ) := by
      have hstep : sinTaylor 4 θ = sinTaylor 3 θ + θ ^ 9 / (Nat.factorial 9 : ℝ) := by
        unfold sinTaylor; rw [Finset.sum_range_succ]; norm_num
      rw [hstep] at hsin4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd1_eq :
        (2 + cosTaylor 4 θ +
            (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * sinTaylor 3 θ) / 3 =
          dPoly_eval pos 1 y := by
      have hθ4 : θ ^ 4 = 3 ^ 2 * u ^ 4 := by
        calc θ ^ 4 = (θ ^ 2) ^ 2 := by ring
          _ = (3 * u ^ 2) ^ 2 := by rw [hθ2]
          _ = 3 ^ 2 * u ^ 4 := by ring
      have hθ6 : θ ^ 6 = 3 ^ 3 * u ^ 6 := by
        calc θ ^ 6 = (θ ^ 2) ^ 3 := by ring
          _ = (3 * u ^ 2) ^ 3 := by rw [hθ2]
          _ = 3 ^ 3 * u ^ 6 := by ring
      have hθ8 : θ ^ 8 = 3 ^ 4 * u ^ 8 := by
        calc θ ^ 8 = (θ ^ 2) ^ 4 := by ring
          _ = (3 * u ^ 2) ^ 4 := by rw [hθ2]
          _ = 3 ^ 4 * u ^ 8 := by ring
      have hs1 : Real.sqrt 3 * θ = 3 * u := by
        dsimp [θ]; rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
      have hs3 : Real.sqrt 3 * θ ^ 3 = 3 ^ 2 * u ^ 3 := by
        calc Real.sqrt 3 * θ ^ 3 = (Real.sqrt 3 * θ) * θ ^ 2 := by ring
          _ = (3 * u) * (3 * u ^ 2) := by rw [hs1, hθ2]
          _ = 3 ^ 2 * u ^ 3 := by ring
      have hs5 : Real.sqrt 3 * θ ^ 5 = 3 ^ 3 * u ^ 5 := by
        calc Real.sqrt 3 * θ ^ 5 = (Real.sqrt 3 * θ) * θ ^ 4 := by ring
          _ = (3 * u) * (3 ^ 2 * u ^ 4) := by rw [hs1, hθ4]
          _ = 3 ^ 3 * u ^ 5 := by ring
      have hs7 : Real.sqrt 3 * θ ^ 7 = 3 ^ 4 * u ^ 7 := by
        calc Real.sqrt 3 * θ ^ 7 = (Real.sqrt 3 * θ) * θ ^ 6 := by ring
          _ = (3 * u) * (3 ^ 3 * u ^ 6) := by rw [hs1, hθ6]
          _ = 3 ^ 4 * u ^ 7 := by ring
      have hsin_mul : Real.sqrt 3 * sinTaylor 3 θ =
          3 * u - 9 * u ^ 3 / 6 + 27 * u ^ 5 / 120 - 81 * u ^ 7 / 5040 := by
        unfold sinTaylor
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        norm_num [Nat.factorial]
        linear_combination 1 * hs1 - (1 / 6 : ℝ) * hs3 + (1 / 120 : ℝ) * hs5 -
          (1 / 5040 : ℝ) * hs7
      rw [mul_assoc _ (Real.sqrt 3), hsin_mul]
      cases pos <;>
        · unfold cosTaylor dPoly_eval dPoly_q eps_q L_q
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          rw [hθ2, hθ4, hθ6, hθ8]
          dsimp [u, L_r03]
          norm_num
          ring
    have hinv_eq :
        invM pos 1 u =
          (2 + Real.cos θ +
            (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * Real.sin θ) / 3 := by
      unfold invM
      dsimp [θ]
      norm_num
    change |invM pos 1 u - dPoly_eval pos 1 y| ≤ (1 / 100000 : ℝ) * y ^ 2
    rw [hinv_eq, ← hd1_eq]
    have heps_abs : |(if pos then (1 : ℝ) else -1)| = 1 := by cases pos <;> norm_num
    have hs3_le : Real.sqrt 3 ≤ 9 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc
      |((2 + Real.cos θ + (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * Real.sin θ) / 3) -
          ((2 + cosTaylor 4 θ +
            (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * sinTaylor 3 θ) / 3)|
        = |(Real.cos θ - cosTaylor 4 θ) +
            (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * (Real.sin θ - sinTaylor 3 θ)| / 3 := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          congr 2
          ring
      _ ≤ (|Real.cos θ - cosTaylor 4 θ| +
            Real.sqrt 3 * |Real.sin θ - sinTaylor 3 θ|) / 3 := by
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, heps_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
      _ ≤ (θ ^ 10 / (Nat.factorial 10 : ℝ) + (9 / 5 : ℝ) * (θ ^ 9 / (Nat.factorial 9 : ℝ))) / 3 := by
          gcongr
      _ ≤ (((105 / 100 : ℝ) * y) ^ 10 / (Nat.factorial 10 : ℝ) +
            (9 / 5 : ℝ) * (((105 / 100 : ℝ) * y) ^ 9 / (Nat.factorial 9 : ℝ))) / 3 := by
          gcongr
      _ = ((105 / 100 : ℝ) ^ 10 / (3 * (Nat.factorial 10 : ℝ))) * y ^ 10 +
            ((9 / 5 : ℝ) * (105 / 100 : ℝ) ^ 9 / (3 * (Nat.factorial 9 : ℝ))) * y ^ 9 := by
          ring
      _ ≤ ((105 / 100 : ℝ) ^ 10 / (3 * (Nat.factorial 10 : ℝ))) * y ^ 2 +
            ((9 / 5 : ℝ) * (105 / 100 : ℝ) ^ 9 / (3 * (Nat.factorial 9 : ℝ))) * y ^ 2 := by
          gcongr
      _ ≤ (1 / 100000 : ℝ) * y ^ 2 := by
          rw [← add_mul]
          gcongr
          norm_num [Nat.factorial]
  · -- Component `j = 2` (identical to `j = 1` with opposite sign `3 - 2*2 = -1`!)
    have hsym : invM pos 2 u = invM (!pos) 1 u := by
      cases pos <;> (unfold invM; norm_num)
    have hdsym : dPoly_eval pos 2 y = dPoly_eval (!pos) 1 y := by
      unfold dPoly_eval
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      cases pos <;> (unfold dPoly_q eps_q; dsimp; split_ifs <;> norm_num)
    -- Simply repeat the `j = 1` bound cleanly:
    have hcos4 := (cos_sin_alternating_bound 4).1 θ hθ_nonneg
    have hcos5 := (cos_sin_alternating_bound 5).1 θ hθ_nonneg
    have hsin3 := (cos_sin_alternating_bound 3).2 θ hθ_nonneg
    have hsin4 := (cos_sin_alternating_bound 4).2 θ hθ_nonneg
    rw [show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul, neg_nonneg, sub_nonpos] at hcos4
    rw [show (-1 : ℝ) ^ 6 = 1 by norm_num, one_mul, sub_nonneg] at hcos5
    rw [show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul, sub_nonneg] at hsin3
    rw [show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul, neg_nonneg, sub_nonpos] at hsin4
    have hcos_abs : |Real.cos θ - cosTaylor 4 θ| ≤ θ ^ 10 / (Nat.factorial 10 : ℝ) := by
      have hstep : cosTaylor 5 θ = cosTaylor 4 θ - θ ^ 10 / (Nat.factorial 10 : ℝ) := by
        unfold cosTaylor; rw [Finset.sum_range_succ]; norm_num; ring
      rw [hstep] at hcos5
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsin_abs : |Real.sin θ - sinTaylor 3 θ| ≤ θ ^ 9 / (Nat.factorial 9 : ℝ) := by
      have hstep : sinTaylor 4 θ = sinTaylor 3 θ + θ ^ 9 / (Nat.factorial 9 : ℝ) := by
        unfold sinTaylor; rw [Finset.sum_range_succ]; norm_num
      rw [hstep] at hsin4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd2_eq :
        (2 + cosTaylor 4 θ -
            (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * sinTaylor 3 θ) / 3 =
          dPoly_eval pos 2 y := by
      have hθ4 : θ ^ 4 = 3 ^ 2 * u ^ 4 := by
        calc θ ^ 4 = (θ ^ 2) ^ 2 := by ring
          _ = (3 * u ^ 2) ^ 2 := by rw [hθ2]
          _ = 3 ^ 2 * u ^ 4 := by ring
      have hθ6 : θ ^ 6 = 3 ^ 3 * u ^ 6 := by
        calc θ ^ 6 = (θ ^ 2) ^ 3 := by ring
          _ = (3 * u ^ 2) ^ 3 := by rw [hθ2]
          _ = 3 ^ 3 * u ^ 6 := by ring
      have hθ8 : θ ^ 8 = 3 ^ 4 * u ^ 8 := by
        calc θ ^ 8 = (θ ^ 2) ^ 4 := by ring
          _ = (3 * u ^ 2) ^ 4 := by rw [hθ2]
          _ = 3 ^ 4 * u ^ 8 := by ring
      have hs1 : Real.sqrt 3 * θ = 3 * u := by
        dsimp [θ]; rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
      have hs3 : Real.sqrt 3 * θ ^ 3 = 3 ^ 2 * u ^ 3 := by
        calc Real.sqrt 3 * θ ^ 3 = (Real.sqrt 3 * θ) * θ ^ 2 := by ring
          _ = (3 * u) * (3 * u ^ 2) := by rw [hs1, hθ2]
          _ = 3 ^ 2 * u ^ 3 := by ring
      have hs5 : Real.sqrt 3 * θ ^ 5 = 3 ^ 3 * u ^ 5 := by
        calc Real.sqrt 3 * θ ^ 5 = (Real.sqrt 3 * θ) * θ ^ 4 := by ring
          _ = (3 * u) * (3 ^ 2 * u ^ 4) := by rw [hs1, hθ4]
          _ = 3 ^ 3 * u ^ 5 := by ring
      have hs7 : Real.sqrt 3 * θ ^ 7 = 3 ^ 4 * u ^ 7 := by
        calc Real.sqrt 3 * θ ^ 7 = (Real.sqrt 3 * θ) * θ ^ 6 := by ring
          _ = (3 * u) * (3 ^ 3 * u ^ 6) := by rw [hs1, hθ6]
          _ = 3 ^ 4 * u ^ 7 := by ring
      have hsin_mul : Real.sqrt 3 * sinTaylor 3 θ =
          3 * u - 9 * u ^ 3 / 6 + 27 * u ^ 5 / 120 - 81 * u ^ 7 / 5040 := by
        unfold sinTaylor
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        norm_num [Nat.factorial]
        linear_combination 1 * hs1 - (1 / 6 : ℝ) * hs3 + (1 / 120 : ℝ) * hs5 -
          (1 / 5040 : ℝ) * hs7
      rw [mul_assoc _ (Real.sqrt 3), hsin_mul]
      cases pos <;>
        · unfold cosTaylor dPoly_eval dPoly_q eps_q L_q
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          rw [hθ2, hθ4, hθ6, hθ8]
          dsimp [u, L_r03]
          norm_num
          ring
    have hinv_eq :
        invM pos 2 u =
          (2 + Real.cos θ -
            (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * Real.sin θ) / 3 := by
      cases pos <;> (unfold invM; dsimp [θ]; norm_num; try ring)
    change |invM pos 2 u - dPoly_eval pos 2 y| ≤ (1 / 100000 : ℝ) * y ^ 2
    rw [hinv_eq, ← hd2_eq]
    have heps_abs : |(if pos then (1 : ℝ) else -1)| = 1 := by cases pos <;> norm_num
    have hs3_le : Real.sqrt 3 ≤ 9 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc
      |((2 + Real.cos θ - (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * Real.sin θ) / 3) -
          ((2 + cosTaylor 4 θ -
            (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * sinTaylor 3 θ) / 3)|
        = |(Real.cos θ - cosTaylor 4 θ) -
            (if pos then (1 : ℝ) else -1) * Real.sqrt 3 * (Real.sin θ - sinTaylor 3 θ)| / 3 := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          congr 2
          ring
      _ ≤ (|Real.cos θ - cosTaylor 4 θ| +
            Real.sqrt 3 * |Real.sin θ - sinTaylor 3 θ|) / 3 := by
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, heps_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
      _ ≤ (θ ^ 10 / (Nat.factorial 10 : ℝ) + (9 / 5 : ℝ) * (θ ^ 9 / (Nat.factorial 9 : ℝ))) / 3 := by
          gcongr
      _ ≤ (((105 / 100 : ℝ) * y) ^ 10 / (Nat.factorial 10 : ℝ) +
            (9 / 5 : ℝ) * (((105 / 100 : ℝ) * y) ^ 9 / (Nat.factorial 9 : ℝ))) / 3 := by
          gcongr
      _ = ((105 / 100 : ℝ) ^ 10 / (3 * (Nat.factorial 10 : ℝ))) * y ^ 10 +
            ((9 / 5 : ℝ) * (105 / 100 : ℝ) ^ 9 / (3 * (Nat.factorial 9 : ℝ))) * y ^ 9 := by
          ring
      _ ≤ ((105 / 100 : ℝ) ^ 10 / (3 * (Nat.factorial 10 : ℝ))) * y ^ 2 +
            ((9 / 5 : ℝ) * (105 / 100 : ℝ) ^ 9 / (3 * (Nat.factorial 9 : ℝ))) * y ^ 2 := by
          gcongr
      _ ≤ (1 / 100000 : ℝ) * y ^ 2 := by
          rw [← add_mul]
          gcongr
          norm_num [Nat.factorial]

lemma invM_pos (pos : Bool) (j : Fin 3) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < invM pos j (L_r03 * y) := by
  let θ := Real.sqrt 3 * (L_r03 * y)
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ, L_r03]; positivity [hy.1]
  have hθ_lt : θ < Real.pi / 2 := by
    have hs3 : Real.sqrt 3 < 9 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp [θ, L_r03]
    nlinarith [hy.1, hy.2]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl | rfl | rfl
  · dsimp [invM]
    split_ifs with h0
    · norm_num
    · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 fun h => h0 (by rw [← h, mul_zero])
      have hθ_pos : 0 < θ := by dsimp [θ, L_r03]; positivity
      have hcos_lt : Real.cos θ < 1 := by
        have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          (by linarith [Real.pi_pos] : θ ≤ Real.pi) hθ_pos
        simpa using h
      have hu2_pos : 0 < 3 * (L_r03 * y) ^ 2 := by unfold L_r03; positivity
      exact div_pos (by linarith) hu2_pos
  · have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    have hsin_le : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hs3 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hprod_lt : Real.sqrt 3 * |Real.sin θ| < 2 :=
      calc
        Real.sqrt 3 * |Real.sin θ| ≤ Real.sqrt 3 * 1 :=
          mul_le_mul_of_nonneg_left hsin_le (Real.sqrt_nonneg 3)
        _ < 2 := by linarith
    have hneg_sin := abs_lt.mp
      (by rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)] : |Real.sqrt 3 * Real.sin θ| < 2)
    cases pos <;> (unfold invM; dsimp [θ] at hcos_pos hneg_sin ⊢; norm_num; linarith)
  · have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    have hsin_le : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hs3 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hprod_lt : Real.sqrt 3 * |Real.sin θ| < 2 :=
      calc
        Real.sqrt 3 * |Real.sin θ| ≤ Real.sqrt 3 * 1 :=
          mul_le_mul_of_nonneg_left hsin_le (Real.sqrt_nonneg 3)
        _ < 2 := by linarith
    have hneg_sin := abs_lt.mp
      (by rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)] : |Real.sqrt 3 * Real.sin θ| < 2)
    cases pos <;> (unfold invM; dsimp [θ] at hcos_pos hneg_sin ⊢; norm_num; linarith)

/-- Real evaluation of `B_{a, C}(P, F)_l(y)` on polynomial families `P, F : Fin 3 → ℕ → ℚ`. -/
noncomputable def betaOp_eval (isAlpha : Bool) (P F : Fin 3 → ℕ → ℚ) (l : Fin 3) (y : ℝ) : ℝ :=
  ∑ deg ∈ Finset.range 13, ((betaOpCoeff_q isAlpha P F l deg : ℚ) : ℝ) * y ^ deg

lemma res1_eval_strict (pos : Bool) (l : Fin 3) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((110 / 100000 : ℝ) * y ^ 2) ≤
      ((eps_q pos : ℚ) : ℝ) *
        (barX_eval pos l y - barP_eval pos l y -
          ((p_q pos : ℚ) : ℝ) * y *
            (barX_eval pos l y + betaOp_eval false (barP_q pos) (barX_q pos) l y)) := by
  have hlo : (110 / 100000 : ℝ) ≤
      ∑ i ∈ Finset.range 11, (((eps_q pos * res1_q pos l (i + 2)) : ℚ) : ℝ) * y ^ i := by
    rw [bernstein_identity _ 10 y]
    calc
      (110 / 100000 : ℝ)
        = (110 / 100000 : ℝ) * ∑ k ∈ Finset.range 11,
            ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) := by
          rw [bernstein_weights_sum_one, mul_one]
      _ = ∑ k ∈ Finset.range 11,
            (110 / 100000 : ℝ) * ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range 11,
            bernsteinCoeff (fun i => (((eps_q pos * res1_q pos l (i + 2)) : ℚ) : ℝ)) 10 k *
              ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) := by
          refine Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right ?_ (bernstein_weights_nonneg 10 k hy)
          rw [bernsteinCoeff_cast_eq]
          have hq := res1_bernstein10_pos pos l ⟨k, Finset.mem_range.mp hk⟩
          exact (show ((110 / 100000 : ℚ) : ℝ) ≤ _ by exact_mod_cast hq).trans_eq' (by norm_num)
  have hmul_y2 := mul_le_mul_of_nonneg_right hlo (sq_nonneg y)
  refine hmul_y2.trans_eq ?_
  have hv := res_zero_one_vanish pos l
  have hvan12_all : ∀ (p : Bool) (m : Fin 3),
      betaOpCoeff_q false (barP_q p) (barX_q p) m 11 = 0 ∧
      betaOpCoeff_q false (barP_q p) (barX_q p) m 12 = 0 := by
    decide +kernel
  have hvan12 := hvan12_all pos l
  rw [Finset.sum_mul]
  unfold barX_eval barP_eval betaOp_eval res1_q
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 := hv.1
  have h1 := hv.2.1
  unfold res1_q at h0 h1
  have h0_r : (((barX_q pos l 0 - barP_q pos l 0 - 0 : ℚ)) : ℝ) = 0 := by exact_mod_cast h0
  have h1_r :
      (((barX_q pos l 1 - barP_q pos l 1 -
          p_q pos * (barX_q pos l 0 +
            betaOpCoeff_q false (barP_q pos) (barX_q pos) l 0) : ℚ)) : ℝ) = 0 := by
    exact_mod_cast h1
  rw [hvan12.1, hvan12.2]
  have hx_z : ∀ d ≥ 5, barX_q pos l d = 0 := fun d hd => by
    cases d with | zero => omega | succ d1 =>
    cases d1 with | zero => omega | succ d2 =>
    cases d2 with | zero => omega | succ d3 =>
    cases d3 with | zero => omega | succ d4 =>
    cases d4 with | zero => omega | succ _ => rfl
  have hp_z : ∀ d ≥ 5, barP_q pos l d = 0 := fun d hd => by
    cases d with | zero => omega | succ d1 =>
    cases d1 with | zero => omega | succ d2 =>
    cases d2 with | zero => omega | succ d3 =>
    cases d3 with | zero => omega | succ d4 =>
    cases d4 with | zero => omega | succ _ => rfl
  simp only [hx_z 5 (by omega), hx_z 6 (by omega), hx_z 7 (by omega), hx_z 8 (by omega),
    hx_z 9 (by omega), hx_z 10 (by omega), hx_z 11 (by omega), hx_z 12 (by omega),
    hp_z 5 (by omega), hp_z 6 (by omega), hp_z 7 (by omega), hp_z 8 (by omega),
    hp_z 9 (by omega), hp_z 10 (by omega), hp_z 11 (by omega), hp_z 12 (by omega)]
  push_cast at h0_r h1_r ⊢
  linear_combination (-(eps_q pos : ℝ)) * h0_r - ((eps_q pos : ℝ) * y) * h1_r

lemma res2_invM_eval_strict (pos : Bool) (l : Fin 3) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((2 / 100000 : ℝ) * y ^ 2) ≤
      ((eps_q pos : ℚ) : ℝ) *
        (invM pos l (L_r03 * y) * barP_eval pos l y - barV_eval pos l y) := by
  -- Step A: Polynomial `dPoly_eval * barP_eval - barV_eval` has signed value `≥ (132 / 100000) * y^2`.
  have hlo : (132 / 100000 : ℝ) ≤
      ∑ i ∈ Finset.range 11, (((eps_q pos * res2_q pos l (i + 2)) : ℚ) : ℝ) * y ^ i := by
    rw [bernstein_identity _ 10 y]
    calc
      (132 / 100000 : ℝ)
        = (132 / 100000 : ℝ) * ∑ k ∈ Finset.range 11,
            ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) := by
          rw [bernstein_weights_sum_one, mul_one]
      _ = ∑ k ∈ Finset.range 11,
            (132 / 100000 : ℝ) * ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range 11,
            bernsteinCoeff (fun i => (((eps_q pos * res2_q pos l (i + 2)) : ℚ) : ℝ)) 10 k *
              ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) := by
          refine Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right ?_ (bernstein_weights_nonneg 10 k hy)
          rw [bernsteinCoeff_cast_eq]
          have hq := res2_bernstein10_pos pos l ⟨k, Finset.mem_range.mp hk⟩
          exact (show ((132 / 100000 : ℚ) : ℝ) ≤ _ by exact_mod_cast hq).trans_eq' (by norm_num)
  have hpoly_ge :
      (132 / 100000 : ℝ) * y ^ 2 ≤
        ((eps_q pos : ℚ) : ℝ) * (dPoly_eval pos l y * barP_eval pos l y - barV_eval pos l y) := by
    refine (mul_le_mul_of_nonneg_right hlo (sq_nonneg y)).trans_eq ?_
    have hv := res_zero_one_vanish pos l
    have h0 : (((res2_q pos l 0 : ℚ)) : ℝ) = 0 := by exact_mod_cast hv.2.2.1
    have h1 : (((res2_q pos l 1 : ℚ)) : ℝ) = 0 := by exact_mod_cast hv.2.2.2.1
    rw [Finset.sum_mul]
    unfold res2_q at h0 h1
    unfold dPoly_eval barP_eval barV_eval res2_q
    have hp_z : ∀ d ≥ 5, barP_q pos l d = 0 := fun d hd => by
      cases d with | zero => omega | succ d1 =>
      cases d1 with | zero => omega | succ d2 =>
      cases d2 with | zero => omega | succ d3 =>
      cases d3 with | zero => omega | succ d4 =>
      cases d4 with | zero => omega | succ _ => rfl
    have hv_z : ∀ d ≥ 5, barV_q pos l d = 0 := fun d hd => by
      cases d with | zero => omega | succ d1 =>
      cases d1 with | zero => omega | succ d2 =>
      cases d2 with | zero => omega | succ d3 =>
      cases d3 with | zero => omega | succ d4 =>
      cases d4 with | zero => omega | succ _ => rfl
    have hd_z : ∀ d ≥ 9, dPoly_q pos l d = 0 := fun d hd => by
      unfold dPoly_q
      have hne : d ≠ 0 := by omega
      have hgt : ¬ d ≤ 8 := by omega
      simp [hne, hgt]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [qSum] at h0 h1 ⊢
    simp only [hp_z 5 (by omega), hp_z 6 (by omega), hp_z 7 (by omega), hp_z 8 (by omega),
      hp_z 9 (by omega), hp_z 10 (by omega), hp_z 11 (by omega), hp_z 12 (by omega),
      hv_z 5 (by omega), hv_z 6 (by omega), hv_z 7 (by omega), hv_z 8 (by omega),
      hv_z 9 (by omega), hv_z 10 (by omega), hv_z 11 (by omega), hv_z 12 (by omega),
      hd_z 9 (by omega), hd_z 10 (by omega), hd_z 11 (by omega), hd_z 12 (by omega)]
    push_cast at h0 h1 ⊢
    linear_combination (-(eps_q pos : ℝ)) * h0 - ((eps_q pos : ℝ) * y) * h1
  -- Step B: Subtract Taylor remainder `|invM - dPoly| * barP < 13 * 10^{-5} * y^2`, leaving `(2 / 100000) * y^2`.
  have herr := invM_sub_dPoly_le pos l hy
  have hP := (barXPV_eval_bounds pos l hy).2.1
  have heps_abs : |((eps_q pos : ℚ) : ℝ)| = 1 := by cases pos <;> (unfold eps_q; norm_num)
  have hpert :
      |((eps_q pos : ℚ) : ℝ) * ((invM pos l (L_r03 * y) - dPoly_eval pos l y) * barP_eval pos l y)| ≤
        (13 / 100000 : ℝ) * y ^ 2 := by
    rw [abs_mul, abs_mul, heps_abs, one_mul, abs_of_pos hP.1]
    calc
      |invM pos l (L_r03 * y) - dPoly_eval pos l y| * barP_eval pos l y
        ≤ ((1 / 100000 : ℝ) * y ^ 2) * 13 :=
          mul_le_mul herr hP.2.le (barXPV_eval_bounds pos l hy).2.1.1.le (by positivity)
      _ = (13 / 100000 : ℝ) * y ^ 2 := by ring
  have hpert_lo := (abs_le.mp hpert).1
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hlin_id :
      ((eps_q pos : ℚ) : ℝ) * (invM pos l (L_r03 * y) * barP_eval pos l y - barV_eval pos l y) =
        ((eps_q pos : ℚ) : ℝ) * (dPoly_eval pos l y * barP_eval pos l y - barV_eval pos l y) +
        ((eps_q pos : ℚ) : ℝ) * ((invM pos l (L_r03 * y) - dPoly_eval pos l y) * barP_eval pos l y) := by
    ring
  linarith

lemma res3_eval_strict (pos : Bool) (l : Fin 3) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((122 / 100000 : ℝ) * y ^ 2) ≤
      ((eps_q pos : ℚ) : ℝ) *
        (barV_eval pos l y - betaOp_eval true (barP_q pos) (barV_q pos) l y) := by
  have hlo : (122 / 100000 : ℝ) ≤
      ∑ i ∈ Finset.range 11, (((eps_q pos * res3_q pos l (i + 2)) : ℚ) : ℝ) * y ^ i := by
    rw [bernstein_identity _ 10 y]
    calc
      (122 / 100000 : ℝ)
        = (122 / 100000 : ℝ) * ∑ k ∈ Finset.range 11,
            ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) := by
          rw [bernstein_weights_sum_one, mul_one]
      _ = ∑ k ∈ Finset.range 11,
            (122 / 100000 : ℝ) * ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range 11,
            bernsteinCoeff (fun i => (((eps_q pos * res3_q pos l (i + 2)) : ℚ) : ℝ)) 10 k *
              ((Nat.choose 10 k : ℝ) * y ^ k * (1 - y) ^ (10 - k)) := by
          refine Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right ?_ (bernstein_weights_nonneg 10 k hy)
          rw [bernsteinCoeff_cast_eq]
          have hq := res3_bernstein10_pos pos l ⟨k, Finset.mem_range.mp hk⟩
          exact (show ((122 / 100000 : ℚ) : ℝ) ≤ _ by exact_mod_cast hq).trans_eq' (by norm_num)
  refine (mul_le_mul_of_nonneg_right hlo (sq_nonneg y)).trans_eq ?_
  have hv := res_zero_one_vanish pos l
  have h0 : (((res3_q pos l 0 : ℚ)) : ℝ) = 0 := by exact_mod_cast hv.2.2.2.2.1
  have h1 : (((res3_q pos l 1 : ℚ)) : ℝ) = 0 := by exact_mod_cast hv.2.2.2.2.2
  rw [Finset.sum_mul]
  unfold res3_q at h0 h1
  unfold barV_eval betaOp_eval res3_q
  have hv_z : ∀ d ≥ 5, barV_q pos l d = 0 := fun d hd => by
    cases d with | zero => omega | succ d1 =>
    cases d1 with | zero => omega | succ d2 =>
    cases d2 with | zero => omega | succ d3 =>
    cases d3 with | zero => omega | succ d4 =>
    cases d4 with | zero => omega | succ _ => rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hv_z 5 (by omega), hv_z 6 (by omega), hv_z 7 (by omega), hv_z 8 (by omega),
    hv_z 9 (by omega), hv_z 10 (by omega), hv_z 11 (by omega), hv_z 12 (by omega)]
  push_cast at h0 h1 ⊢
  linear_combination (-(eps_q pos : ℝ)) * h0 - ((eps_q pos : ℝ) * y) * h1

/-! ## 7. Trilinear Product Bound `product_bound_991` via Degree-16 Bernstein Interpolation -/

/-- The polynomial vector `(B)` of `R03` (`b_j (L^{1/3} z)^{q_j} barF_j(z^3)`). -/
noncomputable def polyVecX (pos : Bool) (j : Fin 3) (z : ℝ) : ℝ :=
  bVec_r03 j * (L_r03 ^ ((1 : ℝ) / 3) * z) ^ qExpX j * barX_eval pos j (z ^ 3)

noncomputable def polyVecP (pos : Bool) (j : Fin 3) (z : ℝ) : ℝ :=
  bVec_r03 j * (L_r03 ^ ((1 : ℝ) / 3) * z) ^ qExpX j * barP_eval pos j (z ^ 3)

noncomputable def polyVecV (pos : Bool) (j : Fin 3) (z : ℝ) : ℝ :=
  bVec_r03 j * (L_r03 ^ ((1 : ℝ) / 3) * z) ^ qExpV j * barV_eval pos j (z ^ 3)

/-- Endpoint-replaced polynomial vector `(B)` used in `R03` L186–200. -/
noncomputable def endVec (F : Bool → Fin 3 → ℕ → ℚ) (qExp : Fin 3 → ℕ)
    (pos : Bool) (j : Fin 3) (z : ℝ) : ℝ :=
  ((bEnd_q pos j : ℚ) : ℝ) * (((lEnd_q pos : ℚ) : ℝ) * z) ^ qExp j *
    (∑ m ∈ Finset.range 5, ((F pos j m : ℚ) : ℝ) * (z ^ 3) ^ m)

/-- Side-indexed 6-coordinate index `0 + j` (`pos = true`) or `3 + j` (`pos = false`). -/
def fin6OfSide (pos : Bool) (j : Fin 3) : Fin 6 :=
  ⟨(if pos then 0 else 3) + j.val, by have := j.isLt; cases pos <;> dsimp <;> omega⟩

private lemma endVec_eq_bernstein16 (F : Bool → Fin 3 → ℕ → ℚ) (qExp : Fin 3 → ℕ)
    (hq : ∀ j, qExp j ≤ 4) (pos : Bool) (j : Fin 3) (z : ℝ) :
    endVec F qExp pos j z =
      ∑ k : Fin 17,
        ((interpBEntry_q F qExp k (fin6OfSide pos j) : ℚ) : ℝ) *
          ((Nat.choose 16 k.val : ℝ) * z ^ k.val * (1 - z) ^ (16 - k.val)) := by
  let coeff : ℕ → ℝ := fun deg =>
    ∑ m ∈ Finset.range 5,
      if 3 * m + qExp j = deg then
        ((bEnd_q pos j : ℚ) : ℝ) * (((lEnd_q pos : ℚ) : ℝ) ^ qExp j) * ((F pos j m : ℚ) : ℝ)
      else 0
  have hpoly : endVec F qExp pos j z = ∑ deg ∈ Finset.range 17, coeff deg * z ^ deg := by
    unfold endVec
    rw [mul_pow, ← mul_assoc, Finset.mul_sum]
    dsimp [coeff]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm5 : m < 5 := Finset.mem_range.mp hm
    have hdeg_lt : 3 * m + qExp j < 17 := by have := hq j; omega
    rw [Finset.sum_eq_single (3 * m + qExp j)]
    · simp only [↓reduceIte]
      rw [← pow_mul, pow_add]
      ring
    · intro deg _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hdeg_lt) hnot
  rw [hpoly, bernstein_identity coeff 16 z, Fin.sum_univ_eq_sum_range
    (fun k => bernsteinCoeff coeff 16 k * ((Nat.choose 16 k : ℝ) * z ^ k * (1 - z) ^ (16 - k))) 17
    |>.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold bernsteinCoeff interpBEntry_q fin6OfSide
  have hpos_idx : decide (((if pos then 0 else 3) + j.val) < 3) = pos := by
    cases pos <;> simp [j.isLt]
  have hj_idx : (⟨((if pos then 0 else 3) + j.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j := by
    ext
    cases pos <;> simp [Nat.mod_eq_of_lt j.isLt]
  dsimp only
  rw [hpos_idx, hj_idx]
  push_cast
  rw [qSum_cast_eq_finset_sum, Finset.mul_sum]
  dsimp [coeff]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hle : 3 * m + qExp j ≤ k.val
  · rw [Finset.sum_eq_single (3 * m + qExp j)]
    · simp only [hle, ↓reduceIte]
      push_cast
      ring
    · intro deg _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · simp only [hle, ↓reduceIte, Rat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun deg hdeg => ?_
    have hdk : deg ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdeg)
    have hne : 3 * m + qExp j ≠ deg := by omega
    simp [hne]

/-- Monotonicity of the endpoint replacement `(B)` on `z ∈ [0, 1]`:
`0 ≤ polyVec true ≤ endVec true` and `0 ≤ endVec false ≤ polyVec false`. -/
private lemma polyVec_vs_endVec {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (∀ j : Fin 3, 0 ≤ endVec barX_q qExpX false j z ∧
      endVec barX_q qExpX false j z ≤ polyVecX false j z ∧
      polyVecX true j z ≤ endVec barX_q qExpX true j z) ∧
    (∀ j : Fin 3, 0 ≤ endVec barP_q qExpX false j z ∧
      endVec barP_q qExpX false j z ≤ polyVecP false j z ∧
      polyVecP true j z ≤ endVec barP_q qExpX true j z) ∧
    (∀ j : Fin 3, 0 ≤ endVec barV_q qExpV false j z ∧
      endVec barV_q qExpV false j z ≤ polyVecV false j z ∧
      polyVecV true j z ≤ endVec barV_q qExpV true j z) := by
  have hz3 : z ^ 3 ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hz.1 3, pow_le_one₀ hz.1 hz.2⟩
  have hb := bVec_r03_bounds
  have hl := L_cbrt_bounds
  have hb_end : ∀ j : Fin 3,
      0 < ((bEnd_q false j : ℚ) : ℝ) ∧
      ((bEnd_q false j : ℚ) : ℝ) ≤ bVec_r03 j ∧
      bVec_r03 j ≤ ((bEnd_q true j : ℚ) : ℝ) := by
    intro j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl | rfl | rfl
    · have h0f : bEnd_q false 0 = 2 / 3 := rfl
      have h0t : bEnd_q true 0 = 2 / 3 := rfl
      have hb0 : bVec_r03 0 = 2 / 3 := rfl
      rw [h0f, h0t, hb0]; norm_num
    · have h1f : bEnd_q false 1 = 563 / 1000 := rfl
      have h1t : bEnd_q true 1 = 564 / 1000 := rfl
      rw [h1f, h1t]
      exact ⟨by norm_num, by push_cast; linarith [hb.1], by push_cast; linarith [hb.2.1]⟩
    · have h2f : bEnd_q false 2 = 652 / 1000 := rfl
      have h2t : bEnd_q true 2 = 653 / 1000 := rfl
      rw [h2f, h2t]
      exact ⟨by norm_num, by push_cast; linarith [hb.2.2.1], by push_cast; linarith [hb.2.2.2]⟩
  have hl_lo : ((lEnd_q false : ℚ) : ℝ) ≤ L_r03 ^ ((1 : ℝ) / 3) := by
    simpa [lEnd_q] using hl.1.le
  have hl_hi : L_r03 ^ ((1 : ℝ) / 3) ≤ ((lEnd_q true : ℚ) : ℝ) := by
    simpa [lEnd_q] using hl.2.le
  have hl0 : (0 : ℝ) ≤ ((lEnd_q false : ℚ) : ℝ) := by simp [lEnd_q]; norm_num
  have hL0 : (0 : ℝ) ≤ L_r03 ^ ((1 : ℝ) / 3) := by unfold L_r03; positivity
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have hF_pos_t := (barXPV_eval_bounds true j hz3).1.1
    have hF_pos_f := (barXPV_eval_bounds false j hz3).1.1
    unfold endVec polyVecX barX_eval
    refine ⟨mul_nonneg (mul_nonneg (hb_end j).1.le (pow_nonneg (mul_nonneg hl0 hz.1) _)) hF_pos_f.le,
      ?_, ?_⟩
    · refine mul_le_mul ?_ le_rfl hF_pos_f.le
        (mul_nonneg ((hb_end j).1.le.trans (hb_end j).2.1) (pow_nonneg (mul_nonneg hL0 hz.1) _))
      exact mul_le_mul (hb_end j).2.1
        (pow_le_pow_left₀ (mul_nonneg hl0 hz.1) (mul_le_mul_of_nonneg_right hl_lo hz.1) _)
        (pow_nonneg (mul_nonneg hl0 hz.1) _)
        ((hb_end j).1.le.trans (hb_end j).2.1)
    · refine mul_le_mul ?_ le_rfl hF_pos_t.le
        (mul_nonneg ((hb_end j).1.le.trans ((hb_end j).2.1.trans (hb_end j).2.2))
          (pow_nonneg (mul_nonneg (hL0.trans hl_hi) hz.1) _))
      exact mul_le_mul (hb_end j).2.2
        (pow_le_pow_left₀ (mul_nonneg hL0 hz.1)
          (mul_le_mul_of_nonneg_right hl_hi hz.1) _)
        (pow_nonneg (mul_nonneg hL0 hz.1) _)
        ((hb_end j).1.le.trans ((hb_end j).2.1.trans (hb_end j).2.2))
  · have hF_pos_t := (barXPV_eval_bounds true j hz3).2.1.1
    have hF_pos_f := (barXPV_eval_bounds false j hz3).2.1.1
    unfold endVec polyVecP barP_eval
    refine ⟨mul_nonneg (mul_nonneg (hb_end j).1.le (pow_nonneg (mul_nonneg hl0 hz.1) _)) hF_pos_f.le,
      ?_, ?_⟩
    · refine mul_le_mul ?_ le_rfl hF_pos_f.le
        (mul_nonneg ((hb_end j).1.le.trans (hb_end j).2.1) (pow_nonneg (mul_nonneg hL0 hz.1) _))
      exact mul_le_mul (hb_end j).2.1
        (pow_le_pow_left₀ (mul_nonneg hl0 hz.1) (mul_le_mul_of_nonneg_right hl_lo hz.1) _)
        (pow_nonneg (mul_nonneg hl0 hz.1) _)
        ((hb_end j).1.le.trans (hb_end j).2.1)
    · refine mul_le_mul ?_ le_rfl hF_pos_t.le
        (mul_nonneg ((hb_end j).1.le.trans ((hb_end j).2.1.trans (hb_end j).2.2))
          (pow_nonneg (mul_nonneg (hL0.trans hl_hi) hz.1) _))
      exact mul_le_mul (hb_end j).2.2
        (pow_le_pow_left₀ (mul_nonneg hL0 hz.1)
          (mul_le_mul_of_nonneg_right hl_hi hz.1) _)
        (pow_nonneg (mul_nonneg hL0 hz.1) _)
        ((hb_end j).1.le.trans ((hb_end j).2.1.trans (hb_end j).2.2))
  · have hF_pos_t := (barXPV_eval_bounds true j hz3).2.2.1
    have hF_pos_f := (barXPV_eval_bounds false j hz3).2.2.1
    unfold endVec polyVecV barV_eval
    refine ⟨mul_nonneg (mul_nonneg (hb_end j).1.le (pow_nonneg (mul_nonneg hl0 hz.1) _)) hF_pos_f.le,
      ?_, ?_⟩
    · refine mul_le_mul ?_ le_rfl hF_pos_f.le
        (mul_nonneg ((hb_end j).1.le.trans (hb_end j).2.1) (pow_nonneg (mul_nonneg hL0 hz.1) _))
      exact mul_le_mul (hb_end j).2.1
        (pow_le_pow_left₀ (mul_nonneg hl0 hz.1) (mul_le_mul_of_nonneg_right hl_lo hz.1) _)
        (pow_nonneg (mul_nonneg hl0 hz.1) _)
        ((hb_end j).1.le.trans (hb_end j).2.1)
    · refine mul_le_mul ?_ le_rfl hF_pos_t.le
        (mul_nonneg ((hb_end j).1.le.trans ((hb_end j).2.1.trans (hb_end j).2.2))
          (pow_nonneg (mul_nonneg (hL0.trans hl_hi) hz.1) _))
      exact mul_le_mul (hb_end j).2.2
        (pow_le_pow_left₀ (mul_nonneg hL0 hz.1)
          (mul_le_mul_of_nonneg_right hl_hi hz.1) _)
        (pow_nonneg (mul_nonneg hL0 hz.1) _)
        ((hb_end j).1.le.trans ((hb_end j).2.1.trans (hb_end j).2.2))

private lemma sum_mul_three {κ : Type*} (t : Finset κ) (f g h : κ → ℝ) :
    (∑ k₁ ∈ t, f k₁) * (∑ k₂ ∈ t, g k₂) * (∑ k₃ ∈ t, h k₃) =
      ∑ k₁ ∈ t, ∑ k₂ ∈ t, ∑ k₃ ∈ t, f k₁ * g k₂ * h k₃ := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum t g (f k₁), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  exact Finset.mul_sum t h (f k₁ * g k₂)

private lemma sum_swap_2_1 {ι κ : Type*} (s : Finset ι) (t : Finset κ) (F : ι → ι → κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, F i j k) = ∑ k ∈ t, ∑ i ∈ s, ∑ j ∈ s, F i j k := by
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

private lemma trilinear_sum_swap {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (A B C : ι → κ → ℝ) (w₁ w₂ w₃ : κ → ℝ) (idx : ι → ι → ι) :
    (∑ i ∈ s, ∑ j ∈ s,
      (∑ k₁ ∈ t, A i k₁ * w₁ k₁) * (∑ k₂ ∈ t, B j k₂ * w₂ k₂) *
        (∑ k₃ ∈ t, C (idx i j) k₃ * w₃ k₃)) =
    ∑ k₁ ∈ t, ∑ k₂ ∈ t, ∑ k₃ ∈ t,
      (w₁ k₁ * w₂ k₂ * w₃ k₃) *
        (∑ i ∈ s, ∑ j ∈ s, A i k₁ * B j k₂ * C (idx i j) k₃) := by
  simp_rw [sum_mul_three]
  rw [sum_swap_2_1]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [sum_swap_2_1]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [sum_swap_2_1]
  refine Finset.sum_congr rfl fun k₃ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Main trilinear polynomial bound of `R03`:
for all `(z₁, z₂, z₃) ∈ [0, 1]³`, the `+` cyclic product in residue `2` (`= -(+1) mod 3`) is at
most `0.991` times the `-` cyclic product in residue `1` (`= -(-1) mod 3`). -/
theorem product_bound_991 {z₁ z₂ z₃ : ℝ}
    (hz₁ : z₁ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) (hz₃ : z₃ ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      polyVecX true i z₁ * polyVecP true j z₂ *
        polyVecV true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃) ≤
      (991 / 1000 : ℝ) *
        (∑ i : Fin 3, ∑ j : Fin 3,
          polyVecX false i z₁ * polyVecP false j z₂ *
            polyVecV false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃) := by
  -- Step 1: Pass from `polyVec` to `endVec` by `polyVec_vs_endVec`.
  have h1 := polyVec_vs_endVec hz₁
  have h2 := polyVec_vs_endVec hz₂
  have h3 := polyVec_vs_endVec hz₃
  have h_to_end_plus :
      (∑ i : Fin 3, ∑ j : Fin 3,
        polyVecX true i z₁ * polyVecP true j z₂ *
          polyVecV true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃) ≤
      ∑ i : Fin 3, ∑ j : Fin 3,
        endVec barX_q qExpX true i z₁ * endVec barP_q qExpX true j z₂ *
          endVec barV_q qExpV true
            ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃ := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    let l : Fin 3 := ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hx0 : 0 ≤ polyVecX true i z₁ := by
      unfold polyVecX
      exact mul_nonneg (mul_nonneg (bVec_r03_pos i).le
        (pow_nonneg (mul_nonneg (by unfold L_r03; positivity) hz₁.1) _))
        (barXPV_eval_bounds true i ⟨pow_nonneg hz₁.1 3, pow_le_one₀ hz₁.1 hz₁.2⟩).1.1.le
    have hp0 : 0 ≤ polyVecP true j z₂ := by
      unfold polyVecP
      exact mul_nonneg (mul_nonneg (bVec_r03_pos j).le
        (pow_nonneg (mul_nonneg (by unfold L_r03; positivity) hz₂.1) _))
        (barXPV_eval_bounds true j ⟨pow_nonneg hz₂.1 3, pow_le_one₀ hz₂.1 hz₂.2⟩).2.1.1.le
    have hv0 : 0 ≤ polyVecV true l z₃ := by
      unfold polyVecV
      exact mul_nonneg (mul_nonneg (bVec_r03_pos l).le
        (pow_nonneg (mul_nonneg (by unfold L_r03; positivity) hz₃.1) _))
        (barXPV_eval_bounds true l ⟨pow_nonneg hz₃.1 3, pow_le_one₀ hz₃.1 hz₃.2⟩).2.2.1.le
    exact mul_le_mul
      (mul_le_mul (h1.1 i).2.2 (h2.2.1 j).2.2 hp0 (hx0.trans (h1.1 i).2.2))
      (h3.2.2 l).2.2 hv0
      (mul_nonneg (hx0.trans (h1.1 i).2.2) (hp0.trans (h2.2.1 j).2.2))
  have h_from_end_minus :
      (∑ i : Fin 3, ∑ j : Fin 3,
        endVec barX_q qExpX false i z₁ * endVec barP_q qExpX false j z₂ *
          endVec barV_q qExpV false
            ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃) ≤
      ∑ i : Fin 3, ∑ j : Fin 3,
        polyVecX false i z₁ * polyVecP false j z₂ *
          polyVecV false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃ := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    let l : Fin 3 := ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩
    exact mul_le_mul
      (mul_le_mul (h1.1 i).2.1 (h2.2.1 j).2.1 (h2.2.1 j).1
        ((h1.1 i).1.trans (h1.1 i).2.1))
      (h3.2.2 l).2.1 (h3.2.2 l).1
      (mul_nonneg ((h1.1 i).1.trans (h1.1 i).2.1) ((h2.2.1 j).1.trans (h2.2.1 j).2.1))
  -- Step 2: For every `(k₁, k₂, k₃) : Fin 17 × Fin 17 × Fin 17`, prove the 6-vector inequality on
  -- `interpBEntry_q` by interpolating the 125 vertex inequalities `vertex_triples_991`!
  have hB_triple : ∀ (k₁ k₂ k₃ : Fin 17),
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((interpBEntry_q barX_q qExpX k₁ (fin6OfSide true i) : ℚ) : ℝ) *
          ((interpBEntry_q barP_q qExpX k₂ (fin6OfSide true j) : ℚ) : ℝ) *
          ((interpBEntry_q barV_q qExpV k₃
            (fin6OfSide true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩) : ℚ) : ℝ)) ≤
      (991 / 1000 : ℝ) *
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((interpBEntry_q barX_q qExpX k₁ (fin6OfSide false i) : ℚ) : ℝ) *
            ((interpBEntry_q barP_q qExpX k₂ (fin6OfSide false j) : ℚ) : ℝ) *
            ((interpBEntry_q barV_q qExpV k₃
              (fin6OfSide false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩) : ℚ) : ℝ)) := by
    intro k₁ k₂ k₃
    let BdX : ℝ := ((interpBEntry_q barX_q qExpX k₁ ⟨3, by decide⟩ : ℚ) : ℝ)
    let BdP : ℝ := ((interpBEntry_q barP_q qExpX k₂ ⟨3, by decide⟩ : ℚ) : ℝ)
    let BdV : ℝ := ((interpBEntry_q barV_q qExpV k₃ ⟨4, by decide⟩ : ℚ) : ℝ)
    have hBdX_pos : 0 < BdX := by
      dsimp [BdX]; exact_mod_cast (interpCheck_X k₁ ⟨0, by decide⟩).2.1
    have hBdP_pos : 0 < BdP := by
      dsimp [BdP]; exact_mod_cast (interpCheck_P k₂ ⟨0, by decide⟩).2.1
    have hBdV_pos : 0 < BdV := by
      dsimp [BdV]; exact_mod_cast (interpCheck_V k₃ ⟨0, by decide⟩).2.1
    -- Interpolated vertex vectors `WX, WP, WV : Fin 6 → ℝ`:
    let hX := hTabX k₁; let nX := min 3 (hX / 10000); let tX := hX - 10000 * nX
    let hP := hTabP k₂; let nP := min 3 (hP / 10000); let tP := hP - 10000 * nP
    let hV := hTabV k₃; let nV := min 3 (hV / 10000); let tV := hV - 10000 * nV
    have htX_le : tX ≤ 10000 := by
      have : hX ≤ 40000 := by fin_cases k₁ <;> simp [hX, hTabX]
      dsimp [tX, nX]; omega
    have htP_le : tP ≤ 10000 := by
      have : hP ≤ 40000 := by fin_cases k₂ <;> simp [hP, hTabP]
      dsimp [tP, nP]; omega
    have htV_le : tV ≤ 10000 := by
      have : hV ≤ 40000 := by fin_cases k₃ <;> simp [hV, hTabV]
      dsimp [tV, nV]; omega
    let WX : Fin 6 → ℝ := fun j =>
      BdX * (((10000 - tX : ℕ) : ℝ) * (vertX ⟨nX, by omega⟩ j : ℝ) +
        (tX : ℝ) * (vertX ⟨nX + 1, by omega⟩ j : ℝ)) / (10000000 : ℝ)
    let WP : Fin 6 → ℝ := fun j =>
      BdP * (((10000 - tP : ℕ) : ℝ) * (vertP ⟨nP, by omega⟩ j : ℝ) +
        (tP : ℝ) * (vertP ⟨nP + 1, by omega⟩ j : ℝ)) / (10000000 : ℝ)
    let WV : Fin 6 → ℝ := fun j =>
      BdV * (((10000 - tV : ℕ) : ℝ) * (vertV ⟨nV, by omega⟩ j : ℝ) +
        (tV : ℝ) * (vertV ⟨nV + 1, by omega⟩ j : ℝ)) / (10000000 : ℝ)
    have hX_ord : ∀ j : Fin 6,
        0 ≤ ((interpBEntry_q barX_q qExpX k₁ j : ℚ) : ℝ) ∧
        0 ≤ WX j ∧
        (j.val < 3 → ((interpBEntry_q barX_q qExpX k₁ j : ℚ) : ℝ) ≤ WX j) ∧
        (¬ j.val < 3 → WX j ≤ ((interpBEntry_q barX_q qExpX k₁ j : ℚ) : ℝ)) := by
      intro j
      have hchk := interpCheck_X k₁ j
      have hBj0 : (0 : ℝ) ≤ ((interpBEntry_q barX_q qExpX k₁ j : ℚ) : ℝ) := by
        exact_mod_cast hchk.1
      have hWX0 : 0 ≤ WX j := by dsimp [WX]; positivity
      have hineq : (0 : ℝ) ≤
          (if j.val < 3 then (1 : ℝ) else -1) *
            (BdX * (((10000 - tX : ℕ) : ℝ) * (vertX ⟨nX, by omega⟩ j : ℝ) +
              (tX : ℝ) * (vertX ⟨nX + 1, by omega⟩ j : ℝ)) -
              (10000000 : ℝ) * ((interpBEntry_q barX_q qExpX k₁ j : ℚ) : ℝ)) := by
        have hq := hchk.2.2
        dsimp [interpCheck] at hq
        have hcast : (((if j.val < 3 then (1 : ℚ) else -1) *
            (interpBEntry_q barX_q qExpX k₁ ⟨3, by decide⟩ *
              (((10000 - tX : ℕ) : ℚ) * (vertX ⟨nX, by omega⟩ j : ℚ) +
                (tX : ℚ) * (vertX ⟨nX + 1, by omega⟩ j : ℚ)) -
              (10000000 : ℚ) * interpBEntry_q barX_q qExpX k₁ j) : ℚ) : ℝ) ≥ 0 := by
          exact_mod_cast hq
        push_cast at hcast
        split_ifs at hcast ⊢ <;> simpa [BdX] using hcast
      refine ⟨hBj0, hWX0, fun hlt => ?_, fun hge => ?_⟩
      · simp only [hlt, ↓reduceIte, one_mul] at hineq
        dsimp [WX]; linarith
      · simp only [hge, ↓reduceIte, neg_one_mul, neg_nonneg] at hineq
        dsimp [WX]; linarith
    have hP_ord : ∀ j : Fin 6,
        0 ≤ ((interpBEntry_q barP_q qExpX k₂ j : ℚ) : ℝ) ∧
        0 ≤ WP j ∧
        (j.val < 3 → ((interpBEntry_q barP_q qExpX k₂ j : ℚ) : ℝ) ≤ WP j) ∧
        (¬ j.val < 3 → WP j ≤ ((interpBEntry_q barP_q qExpX k₂ j : ℚ) : ℝ)) := by
      intro j
      have hchk := interpCheck_P k₂ j
      have hBj0 : (0 : ℝ) ≤ ((interpBEntry_q barP_q qExpX k₂ j : ℚ) : ℝ) := by
        exact_mod_cast hchk.1
      have hWP0 : 0 ≤ WP j := by dsimp [WP]; positivity
      have hineq : (0 : ℝ) ≤
          (if j.val < 3 then (1 : ℝ) else -1) *
            (BdP * (((10000 - tP : ℕ) : ℝ) * (vertP ⟨nP, by omega⟩ j : ℝ) +
              (tP : ℝ) * (vertP ⟨nP + 1, by omega⟩ j : ℝ)) -
              (10000000 : ℝ) * ((interpBEntry_q barP_q qExpX k₂ j : ℚ) : ℝ)) := by
        have hq := hchk.2.2
        dsimp [interpCheck] at hq
        have hcast : (((if j.val < 3 then (1 : ℚ) else -1) *
            (interpBEntry_q barP_q qExpX k₂ ⟨3, by decide⟩ *
              (((10000 - tP : ℕ) : ℚ) * (vertP ⟨nP, by omega⟩ j : ℚ) +
                (tP : ℚ) * (vertP ⟨nP + 1, by omega⟩ j : ℚ)) -
              (10000000 : ℚ) * interpBEntry_q barP_q qExpX k₂ j) : ℚ) : ℝ) ≥ 0 := by
          exact_mod_cast hq
        push_cast at hcast
        split_ifs at hcast ⊢ <;> simpa [BdP] using hcast
      refine ⟨hBj0, hWP0, fun hlt => ?_, fun hge => ?_⟩
      · simp only [hlt, ↓reduceIte, one_mul] at hineq
        dsimp [WP]; linarith
      · simp only [hge, ↓reduceIte, neg_one_mul, neg_nonneg] at hineq
        dsimp [WP]; linarith
    have hV_ord : ∀ j : Fin 6,
        0 ≤ ((interpBEntry_q barV_q qExpV k₃ j : ℚ) : ℝ) ∧
        0 ≤ WV j ∧
        (j.val < 3 → ((interpBEntry_q barV_q qExpV k₃ j : ℚ) : ℝ) ≤ WV j) ∧
        (¬ j.val < 3 → WV j ≤ ((interpBEntry_q barV_q qExpV k₃ j : ℚ) : ℝ)) := by
      intro j
      have hchk := interpCheck_V k₃ j
      have hBj0 : (0 : ℝ) ≤ ((interpBEntry_q barV_q qExpV k₃ j : ℚ) : ℝ) := by
        exact_mod_cast hchk.1
      have hWV0 : 0 ≤ WV j := by dsimp [WV]; positivity
      have hineq : (0 : ℝ) ≤
          (if j.val < 3 then (1 : ℝ) else -1) *
            (BdV * (((10000 - tV : ℕ) : ℝ) * (vertV ⟨nV, by omega⟩ j : ℝ) +
              (tV : ℝ) * (vertV ⟨nV + 1, by omega⟩ j : ℝ)) -
              (10000000 : ℝ) * ((interpBEntry_q barV_q qExpV k₃ j : ℚ) : ℝ)) := by
        have hq := hchk.2.2
        dsimp [interpCheck] at hq
        have hcast : (((if j.val < 3 then (1 : ℚ) else -1) *
            (interpBEntry_q barV_q qExpV k₃ ⟨4, by decide⟩ *
              (((10000 - tV : ℕ) : ℚ) * (vertV ⟨nV, by omega⟩ j : ℚ) +
                (tV : ℚ) * (vertV ⟨nV + 1, by omega⟩ j : ℚ)) -
              (10000000 : ℚ) * interpBEntry_q barV_q qExpV k₃ j) : ℚ) : ℝ) ≥ 0 := by
          exact_mod_cast hq
        push_cast at hcast
        split_ifs at hcast ⊢ <;> simpa [BdV] using hcast
      refine ⟨hBj0, hWV0, fun hlt => ?_, fun hge => ?_⟩
      · simp only [hlt, ↓reduceIte, one_mul] at hineq
        dsimp [WV]; linarith
      · simp only [hge, ↓reduceIte, neg_one_mul, neg_nonneg] at hineq
        dsimp [WV]; linarith
    -- Compare `interpBEntry_q` triple to `W` triple, then expand `W` into 8 vertex triples!
    have hW_plus :
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((interpBEntry_q barX_q qExpX k₁ (fin6OfSide true i) : ℚ) : ℝ) *
            ((interpBEntry_q barP_q qExpX k₂ (fin6OfSide true j) : ℚ) : ℝ) *
            ((interpBEntry_q barV_q qExpV k₃
              (fin6OfSide true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩) : ℚ) : ℝ)) ≤
        ∑ i : Fin 3, ∑ j : Fin 3,
          WX (fin6OfSide true i) * WP (fin6OfSide true j) *
            WV (fin6OfSide true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      let i6 : Fin 6 := fin6OfSide true i
      let j6 : Fin 6 := fin6OfSide true j
      let l6 : Fin 6 := fin6OfSide true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hi_lt : i6.val < 3 := by dsimp [i6, fin6OfSide]; have := i.isLt; omega
      have hj_lt : j6.val < 3 := by dsimp [j6, fin6OfSide]; have := j.isLt; omega
      have hl_lt : l6.val < 3 := by
        dsimp [l6, fin6OfSide]
        have := Nat.mod_lt (2 + 3 - i.val + 3 - j.val) (by decide : 0 < 3)
        omega
      exact mul_le_mul
        (mul_le_mul ((hX_ord i6).2.2.1 hi_lt) ((hP_ord j6).2.2.1 hj_lt)
          (hP_ord j6).1 (hX_ord i6).2.1)
        ((hV_ord l6).2.2.1 hl_lt) (hV_ord l6).1
        (mul_nonneg (hX_ord i6).2.1 (hP_ord j6).2.1)
    have hW_minus :
        (∑ i : Fin 3, ∑ j : Fin 3,
          WX (fin6OfSide false i) * WP (fin6OfSide false j) *
            WV (fin6OfSide false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩)) ≤
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((interpBEntry_q barX_q qExpX k₁ (fin6OfSide false i) : ℚ) : ℝ) *
            ((interpBEntry_q barP_q qExpX k₂ (fin6OfSide false j) : ℚ) : ℝ) *
            ((interpBEntry_q barV_q qExpV k₃
              (fin6OfSide false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩) : ℚ) : ℝ) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      let i6 : Fin 6 := fin6OfSide false i
      let j6 : Fin 6 := fin6OfSide false j
      let l6 : Fin 6 := fin6OfSide false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hi_ge : ¬ i6.val < 3 := by dsimp [i6, fin6OfSide]; omega
      have hj_ge : ¬ j6.val < 3 := by dsimp [j6, fin6OfSide]; omega
      have hl_ge : ¬ l6.val < 3 := by dsimp [l6, fin6OfSide]; omega
      exact mul_le_mul
        (mul_le_mul ((hX_ord i6).2.2.2 hi_ge) ((hP_ord j6).2.2.2 hj_ge)
          (hP_ord j6).2.1 (hX_ord i6).1)
        ((hV_ord l6).2.2.2 hl_ge) (hV_ord l6).2.1
        (mul_nonneg (hX_ord i6).1 (hP_ord j6).1)
    -- Expand `WX * WP * WV` bilinearly/trilinearly into 8 vertex combinations `(a, b, c) ∈ Fin 2³`:
    have hW_991 :
        (∑ i : Fin 3, ∑ j : Fin 3,
          WX (fin6OfSide true i) * WP (fin6OfSide true j) *
            WV (fin6OfSide true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩)) ≤
        (991 / 1000 : ℝ) *
          (∑ i : Fin 3, ∑ j : Fin 3,
            WX (fin6OfSide false i) * WP (fin6OfSide false j) *
              WV (fin6OfSide false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩)) := by
      let cX : Fin 2 → ℝ := ![((10000 - tX : ℕ) : ℝ), (tX : ℝ)]
      let cP : Fin 2 → ℝ := ![((10000 - tP : ℕ) : ℝ), (tP : ℝ)]
      let cV : Fin 2 → ℝ := ![((10000 - tV : ℕ) : ℝ), (tV : ℝ)]
      let iX : Fin 2 → Fin 5 := ![⟨nX, by omega⟩, ⟨nX + 1, by omega⟩]
      let iP : Fin 2 → Fin 5 := ![⟨nP, by omega⟩, ⟨nP + 1, by omega⟩]
      let iV : Fin 2 → Fin 5 := ![⟨nV, by omega⟩, ⟨nV + 1, by omega⟩]
      let scale : ℝ := (BdX * BdP * BdV) / ((10000000 : ℝ) ^ 3)
      have hscale_pos : 0 ≤ scale := by dsimp [scale]; positivity
      have hexp_A :
          (∑ i : Fin 3, ∑ j : Fin 3,
            WX (fin6OfSide true i) * WP (fin6OfSide true j) *
              WV (fin6OfSide true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩)) =
          scale * ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
            cX a * cP b * cV c * (vertexA_nat (iX a) (iP b) (iV c) : ℝ) := by
        dsimp [WX, WP, WV, fin6OfSide, scale, cX, cP, cV, iX, iP, iV, vertexA_nat]
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, Nat.cast_add, Nat.cast_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
        ring
      have hexp_B :
          (∑ i : Fin 3, ∑ j : Fin 3,
            WX (fin6OfSide false i) * WP (fin6OfSide false j) *
              WV (fin6OfSide false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩)) =
          scale * ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
            cX a * cP b * cV c * (vertexB_nat (iX a) (iP b) (iV c) : ℝ) := by
        dsimp [WX, WP, WV, fin6OfSide, scale, cX, cP, cV, iX, iP, iV, vertexB_nat]
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, Nat.cast_add, Nat.cast_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hexp_A, hexp_B, mul_left_comm (991 / 1000 : ℝ) scale]
      refine mul_le_mul_of_nonneg_left ?_ hscale_pos
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have hc_nonneg : 0 ≤ cX a * cP b * cV c := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          (dsimp [cX, cP, cV]; positivity)
      have hv_le : (vertexA_nat (iX a) (iP b) (iV c) : ℝ) ≤
          (991 / 1000 : ℝ) * (vertexB_nat (iX a) (iP b) (iV c) : ℝ) := by
        have hnat := (vertex_triples_991 (iX a) (iP b) (iV c)).2
        have hreal : (1000 : ℝ) * (vertexA_nat (iX a) (iP b) (iV c) : ℝ) ≤
            (991 : ℝ) * (vertexB_nat (iX a) (iP b) (iV c) : ℝ) := by exact_mod_cast hnat
        linarith
      nlinarith
    exact hW_plus.trans (hW_991.trans (mul_le_mul_of_nonneg_left hW_minus (by norm_num)))
  -- Step 3: Sum `hB_triple k₁ k₂ k₃` against the nonnegative degree-16 Bernstein weights!
  have hqX : ∀ j, qExpX j ≤ 4 := fun j => by fin_cases j <;> decide
  have hqV : ∀ j, qExpV j ≤ 4 := fun j => by fin_cases j <;> decide
  let wB (z : ℝ) (k : ℕ) : ℝ := (Nat.choose 16 k : ℝ) * z ^ k * (1 - z) ^ (16 - k)
  have hexp_end (pos : Bool) (r_target : ℕ) :
      (∑ i : Fin 3, ∑ j : Fin 3,
        endVec barX_q qExpX pos i z₁ * endVec barP_q qExpX pos j z₂ *
          endVec barV_q qExpV pos
            ⟨(r_target + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃) =
      ∑ k₁ : Fin 17, ∑ k₂ : Fin 17, ∑ k₃ : Fin 17,
        (wB z₁ k₁.val * wB z₂ k₂.val * wB z₃ k₃.val) *
          (∑ i : Fin 3, ∑ j : Fin 3,
            ((interpBEntry_q barX_q qExpX k₁ (fin6OfSide pos i) : ℚ) : ℝ) *
            ((interpBEntry_q barP_q qExpX k₂ (fin6OfSide pos j) : ℚ) : ℝ) *
            ((interpBEntry_q barV_q qExpV k₃
              (fin6OfSide pos ⟨(r_target + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩) : ℚ) : ℝ)) := by
    simp_rw [endVec_eq_bernstein16 barX_q qExpX hqX pos _ z₁,
      endVec_eq_bernstein16 barP_q qExpX hqX pos _ z₂,
      endVec_eq_bernstein16 barV_q qExpV hqV pos _ z₃]
    exact trilinear_sum_swap Finset.univ Finset.univ
      (fun i k₁ => ((interpBEntry_q barX_q qExpX k₁ (fin6OfSide pos i) : ℚ) : ℝ))
      (fun j k₂ => ((interpBEntry_q barP_q qExpX k₂ (fin6OfSide pos j) : ℚ) : ℝ))
      (fun l k₃ => ((interpBEntry_q barV_q qExpV k₃ (fin6OfSide pos l) : ℚ) : ℝ))
      (fun k₁ => wB z₁ k₁.val) (fun k₂ => wB z₂ k₂.val) (fun k₃ => wB z₃ k₃.val)
      (fun i j => ⟨(r_target + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩)
  refine h_to_end_plus.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h_from_end_minus (by norm_num))
  rw [hexp_end true 2, hexp_end false 1, Finset.mul_sum]
  refine Finset.sum_le_sum fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k₃ _ => ?_
  have hw_nonneg : 0 ≤ wB z₁ k₁.val * wB z₂ k₂.val * wB z₃ k₃.val :=
    mul_nonneg (mul_nonneg (bernstein_weights_nonneg 16 k₁.val hz₁)
      (bernstein_weights_nonneg 16 k₂.val hz₂))
      (bernstein_weights_nonneg 16 k₃.val hz₃)
  rw [mul_left_comm (991 / 1000 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hB_triple k₁ k₂ k₃) hw_nonneg

end Splitting
end SmallParameterStandardMap
