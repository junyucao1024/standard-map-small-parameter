module

public import SmallParameterStandardMap.Convergence.R20
public import SmallParameterStandardMap.Convergence.R22.Step2a1_ComplexDiskTools

@[expose] public section

/-!
# R22 Step 5a1b: Complexified Bivariate Polynomials, Box Lipschitz & Curved-Arc Bounds

Provides the bivariate polynomial geometry estimates used by `Step5a2` and `Step5b`:
1. Complexification `bivariateEvalC` and real gradient `gradBivariate` of `bivariateEval`,
   holomorphy along complex arcs, and real chain-rule identity `deriv_bivariateEvalC_comp_real`.
2. Box Lipschitz bounds for `bivariateEval` and `gradBivariate` in terms of `max |S_{kl}|`
   (`bivariateEval_and_grad_sub_le_on_box`, `R20` L114).
3. Straight-vs-curved arc comparison `sup_{‖t‖ ≤ R} ‖S_C(Y(t)) - S_C(t, ŝ)‖ = o(1) M` and
   `‖S_C(Y(t))‖ = O(M)` for both rows and columns (`R20` L116–120).
-/

namespace SmallParameterStandardMap.R22.Step5

open Set Metric Real Filter
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2

/-- Complexification of a real bivariate polynomial `S(z₁, z₂) = ∑_{k, l ≤ n} S_{kl} z₁^k z₂^l`. -/
def bivariateEvalC (n : ℕ) (S : Fin (n + 1) → Fin (n + 1) → ℝ) (z : ℂ × ℂ) : ℂ :=
  ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), (S k l : ℂ) * z.1 ^ k.val * z.2 ^ l.val

/-- Real gradient `(∂₁ S(y), ∂₂ S(y))` of `bivariateEval n S` at `y : ℝ × ℝ`. -/
def gradBivariate (n : ℕ) (S : Fin (n + 1) → Fin (n + 1) → ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      (k.val : ℝ) * S k l * y.1 ^ (k.val - 1) * y.2 ^ l.val,
   ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      (l.val : ℝ) * S k l * y.1 ^ k.val * y.2 ^ (l.val - 1))

lemma bivariateEvalC_ofReal2 (n : ℕ) (S : Fin (n + 1) → Fin (n + 1) → ℝ) (y : ℝ × ℝ) :
    bivariateEvalC n S (ofReal2 y) = (bivariateEval n S y : ℂ) := by
  simp [bivariateEvalC, bivariateEval, ofReal2]

lemma differentiableOn_bivariateEvalC_comp {n : ℕ} (S : Fin (n + 1) → Fin (n + 1) → ℝ)
    {γ : ℂ → ℂ × ℂ} {Ω : Set ℂ} (hγ : DifferentiableOn ℂ γ Ω) :
    DifferentiableOn ℂ (fun z => bivariateEvalC n S (γ z)) Ω := by
  have h1 : DifferentiableOn ℂ (fun z => (γ z).1) Ω := differentiableOn_fst.comp hγ (mapsTo_image _ _)
  have h2 : DifferentiableOn ℂ (fun z => (γ z).2) Ω := differentiableOn_snd.comp hγ (mapsTo_image _ _)
  change DifferentiableOn ℂ
    (fun z => ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), (S k l : ℂ) * (γ z).1 ^ k.val * (γ z).2 ^ l.val) Ω
  refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.fun_sum fun l _ => ?_
  exact ((differentiableOn_const _).mul (h1.pow k.val)).mul (h2.pow l.val)

lemma deriv_bivariateEvalC_comp_real {n : ℕ} (S : Fin (n + 1) → Fin (n + 1) → ℝ)
    {γ : ℂ → ℂ × ℂ} {x : ℝ} (hγ : DifferentiableAt ℂ γ (x : ℂ))
    (hre : (γ x).1.im = 0 ∧ (γ x).2.im = 0)
    (hdre : (deriv γ x).1.im = 0 ∧ (deriv γ x).2.im = 0) :
    (deriv (fun z => bivariateEvalC n S (γ z)) (x : ℂ)).re =
      dot2 (gradBivariate n S ((γ x).1.re, (γ x).2.re))
        ((deriv γ x).1.re, (deriv γ x).2.re) := by
  have h1 : HasDerivAt (fun z => (γ z).1) (deriv γ x).1 (x : ℂ) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (x : ℂ) hγ.hasDerivAt
  have h2 : HasDerivAt (fun z => (γ z).2) (deriv γ x).2 (x : ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (x : ℂ) hγ.hasDerivAt
  have hterm : ∀ (k l : Fin (n + 1)),
      HasDerivAt (fun z => (S k l : ℂ) * (γ z).1 ^ k.val * (γ z).2 ^ l.val)
        ((S k l : ℂ) * ((k.val : ℂ) * (γ x).1 ^ (k.val - 1) * (deriv γ x).1) * (γ x).2 ^ l.val +
         (S k l : ℂ) * (γ x).1 ^ k.val * ((l.val : ℂ) * (γ x).2 ^ (l.val - 1) * (deriv γ x).2))
        (x : ℂ) := fun k l => by
    have hp1 := h1.pow k.val
    have hp2 := h2.pow l.val
    have hmul := (hp1.const_mul (S k l : ℂ)).mul hp2
    convert hmul using 1
  have hsum : HasDerivAt (fun z => bivariateEvalC n S (γ z))
      (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        ((S k l : ℂ) * ((k.val : ℂ) * (γ x).1 ^ (k.val - 1) * (deriv γ x).1) * (γ x).2 ^ l.val +
         (S k l : ℂ) * (γ x).1 ^ k.val * ((l.val : ℂ) * (γ x).2 ^ (l.val - 1) * (deriv γ x).2)))
      (x : ℂ) := by
    unfold bivariateEvalC
    exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => hterm k l
  rw [hsum.deriv]
  have hg1 : (γ x).1 = ((γ x).1.re : ℂ) := Complex.ext rfl hre.1
  have hg2 : (γ x).2 = ((γ x).2.re : ℂ) := Complex.ext rfl hre.2
  have hd1 : (deriv γ x).1 = ((deriv γ x).1.re : ℂ) := Complex.ext rfl hdre.1
  have hd2 : (deriv γ x).2 = ((deriv γ x).2.re : ℂ) := Complex.ext rfl hdre.2
  rw [hg1, hg2, hd1, hd2]
  simp only [Complex.re_sum, Complex.add_re, dot2, gradBivariate, Finset.sum_mul, Complex.ofReal_re]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hcast : ∀ (a b : ℝ), ((a : ℂ) * (b : ℂ)) = ((a * b : ℝ) : ℂ) := fun a b => (Complex.ofReal_mul a b).symm
  have hpow : ∀ (a : ℝ) (m : ℕ), ((a : ℂ) ^ m) = ((a ^ m : ℝ) : ℂ) := fun a m => (Complex.ofReal_pow a m).symm
  have hnat : ∀ (m : ℕ), (m : ℂ) = (((m : ℝ) : ℂ)) := fun m => (Complex.ofReal_natCast m).symm
  simp only [hpow, hnat, hcast, Complex.ofReal_re]
  ring

/-- Algebraic difference bound `‖a^k - b^k‖ ≤ k * B^(k-1) * ‖a - b‖` when `‖a‖, ‖b‖ ≤ B`. -/
lemma norm_pow_sub_pow_le {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ∀ k : ℕ, ‖a ^ k - b ^ k‖ ≤ (k : ℝ) * B ^ (k - 1) * ‖a - b‖
  | 0 => by simp
  | k + 1 => by
    have hB : 0 ≤ B := le_trans (norm_nonneg a) ha
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by
      rw [pow_succ, pow_succ]; ring
    rw [hsplit]
    calc ‖(a - b) * a ^ k + b * (a ^ k - b ^ k)‖
        ≤ ‖(a - b) * a ^ k‖ + ‖b * (a ^ k - b ^ k)‖ := norm_add_le _ _
      _ = ‖a - b‖ * ‖a‖ ^ k + ‖b‖ * ‖a ^ k - b ^ k‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖a - b‖ * B ^ k + B * ((k : ℝ) * B ^ (k - 1) * ‖a - b‖) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha k) (norm_nonneg _))
            (mul_le_mul hb (norm_pow_sub_pow_le ha hb k) (norm_nonneg _) hB)
      _ = ((k + 1 : ℕ) : ℝ) * B ^ k * ‖a - b‖ := by
          cases k with
          | zero => simp
          | succ m =>
            push_cast
            have hpow : B * B ^ m = B ^ (m + 1) := by rw [pow_succ]; ring
            rw [show B * ((m + 1 : ℝ) * B ^ m * ‖a - b‖) = (m + 1 : ℝ) * (B * B ^ m) * ‖a - b‖ by ring, hpow]
            ring

/-- Box Lipschitz bounds for `bivariateEval` and `gradBivariate` in terms of `A = max |S_{kl}|`. -/
lemma bivariateEval_and_grad_sub_le_on_box {n : ℕ} (S : Fin (n + 1) → Fin (n + 1) → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hS : ∀ k l, |S k l| ≤ A)
    {y₁ y₂ : ℝ × ℝ} (hy₁ : norm2 y₁ ≤ B) (hy₂ : norm2 y₂ ≤ B) :
    |bivariateEval n S y₁ - bivariateEval n S y₂| ≤
      2 * ((n + 1 : ℝ) ^ 3 * B ^ (2 * n)) * A * norm2 (y₁ - y₂) ∧
    norm2 (gradBivariate n S y₁ - gradBivariate n S y₂) ≤
      4 * ((n + 1 : ℝ) ^ 4 * B ^ (2 * n)) * A * norm2 (y₁ - y₂) := by
  have hcomp : ∀ u : ℝ × ℝ, |u.1| ≤ norm2 u ∧ |u.2| ≤ norm2 u := fun u => by
    constructor
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg u.2])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg u.1])
  have hpow_diff : ∀ (u v : ℝ) (k : ℕ), |u| ≤ B → |v| ≤ B → k ≤ n →
      |u ^ k - v ^ k| ≤ (n : ℝ) * B ^ n * |u - v| := by
    intro u v k hu hv hkn
    have h1 := norm_pow_sub_pow_le (a := (u : ℂ)) (b := (v : ℂ)) (B := B)
      (by simpa using hu) (by simpa using hv) k
    have hrew : ‖(u : ℂ) ^ k - (v : ℂ) ^ k‖ = |u ^ k - v ^ k| := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hrew2 : ‖(u : ℂ) - (v : ℂ)‖ = |u - v| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hrew, hrew2] at h1
    calc |u ^ k - v ^ k| ≤ (k : ℝ) * B ^ (k - 1) * |u - v| := h1
      _ ≤ (n : ℝ) * B ^ n * |u - v| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact mul_le_mul (Nat.cast_le.mpr hkn) (pow_le_pow_right₀ hB (by omega))
            (by positivity) (by positivity)
  have hmono_diff : ∀ (k l : ℕ), k ≤ n → l ≤ n →
      |y₁.1 ^ k * y₁.2 ^ l - y₂.1 ^ k * y₂.2 ^ l| ≤
        2 * (n : ℝ) * B ^ (2 * n) * norm2 (y₁ - y₂) := by
    intro k l hkn hln
    have hsplit : y₁.1 ^ k * y₁.2 ^ l - y₂.1 ^ k * y₂.2 ^ l =
        (y₁.1 ^ k - y₂.1 ^ k) * y₁.2 ^ l + y₂.1 ^ k * (y₁.2 ^ l - y₂.2 ^ l) := by ring
    rw [hsplit]
    have hd1 : |y₁.1 - y₂.1| ≤ norm2 (y₁ - y₂) := (hcomp (y₁ - y₂)).1
    have hd2 : |y₁.2 - y₂.2| ≤ norm2 (y₁ - y₂) := (hcomp (y₁ - y₂)).2
    have hb1 : |y₁.2 ^ l| ≤ B ^ n := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) ((hcomp y₁).2.trans hy₁) l).trans
        (pow_le_pow_right₀ hB hln)
    have hb2 : |y₂.1 ^ k| ≤ B ^ n := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) ((hcomp y₂).1.trans hy₂) k).trans
        (pow_le_pow_right₀ hB hkn)
    have hB2 : B ^ n * B ^ n = B ^ (2 * n) := by rw [← pow_add, two_mul]
    calc |(y₁.1 ^ k - y₂.1 ^ k) * y₁.2 ^ l + y₂.1 ^ k * (y₁.2 ^ l - y₂.2 ^ l)|
        ≤ |y₁.1 ^ k - y₂.1 ^ k| * |y₁.2 ^ l| + |y₂.1 ^ k| * |y₁.2 ^ l - y₂.2 ^ l| := by
          have h := abs_add_le ((y₁.1 ^ k - y₂.1 ^ k) * y₁.2 ^ l) (y₂.1 ^ k * (y₁.2 ^ l - y₂.2 ^ l))
          rwa [abs_mul, abs_mul] at h
      _ ≤ ((n : ℝ) * B ^ n * norm2 (y₁ - y₂)) * B ^ n + B ^ n * ((n : ℝ) * B ^ n * norm2 (y₁ - y₂)) := by
          have hnn : 0 ≤ (n : ℝ) * B ^ n * norm2 (y₁ - y₂) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
          refine add_le_add ?_ ?_
          · exact mul_le_mul ((hpow_diff y₁.1 y₂.1 k ((hcomp y₁).1.trans hy₁) ((hcomp y₂).1.trans hy₂) hkn).trans
              (mul_le_mul_of_nonneg_left hd1 (by positivity))) hb1 (abs_nonneg _) hnn
          · exact mul_le_mul hb2 ((hpow_diff y₁.2 y₂.2 l ((hcomp y₁).2.trans hy₁) ((hcomp y₂).2.trans hy₂) hln).trans
              (mul_le_mul_of_nonneg_left hd2 (by positivity))) (abs_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) * (B ^ n * B ^ n) * norm2 (y₁ - y₂) := by ring
      _ = 2 * (n : ℝ) * B ^ (2 * n) * norm2 (y₁ - y₂) := by rw [hB2]
  constructor
  · unfold bivariateEval
    rw [← Finset.sum_sub_distrib]
    calc |∑ k : Fin (n + 1), (∑ l : Fin (n + 1), S k l * y₁.1 ^ k.val * y₁.2 ^ l.val -
            ∑ l : Fin (n + 1), S k l * y₂.1 ^ k.val * y₂.2 ^ l.val)|
        ≤ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), |S k l| * |y₁.1 ^ k.val * y₁.2 ^ l.val - y₂.1 ^ k.val * y₂.2 ^ l.val| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [show S k l * y₁.1 ^ k.val * y₁.2 ^ l.val - S k l * y₂.1 ^ k.val * y₂.2 ^ l.val =
            S k l * (y₁.1 ^ k.val * y₁.2 ^ l.val - y₂.1 ^ k.val * y₂.2 ^ l.val) by ring, abs_mul]
      _ ≤ ∑ _k : Fin (n + 1), ∑ _l : Fin (n + 1), A * (2 * (n + 1 : ℝ) * B ^ (2 * n) * norm2 (y₁ - y₂)) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          refine mul_le_mul (hS k l) ((hmono_diff k.val l.val (by omega) (by omega)).trans ?_)
            (abs_nonneg _) hA
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = 2 * ((n + 1 : ℝ) ^ 3 * B ^ (2 * n)) * A * norm2 (y₁ - y₂) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
  · have hcoord : ∀ (sel : Fin (n + 1) → Fin (n + 1) → ℝ)
        (p1 p2 : Fin (n + 1) → ℕ),
        (∀ k l, |sel k l| ≤ (n + 1 : ℝ) * A) →
        (∀ k, p1 k ≤ n) → (∀ l, p2 l ≤ n) →
        |∑ k : Fin (n + 1), ∑ l : Fin (n + 1), sel k l * y₁.1 ^ p1 k * y₁.2 ^ p2 l -
         ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), sel k l * y₂.1 ^ p1 k * y₂.2 ^ p2 l| ≤
          2 * ((n + 1 : ℝ) ^ 4 * B ^ (2 * n)) * A * norm2 (y₁ - y₂) := by
      intro sel p1 p2 hsel hp1 hp2
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
              |sel k l| * |y₁.1 ^ p1 k * y₁.2 ^ p2 l - y₂.1 ^ p1 k * y₂.2 ^ p2 l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            rw [show sel k l * y₁.1 ^ p1 k * y₁.2 ^ p2 l - sel k l * y₂.1 ^ p1 k * y₂.2 ^ p2 l =
              sel k l * (y₁.1 ^ p1 k * y₁.2 ^ p2 l - y₂.1 ^ p1 k * y₂.2 ^ p2 l) by ring, abs_mul]
        _ ≤ ∑ _k : Fin (n + 1), ∑ _l : Fin (n + 1),
              ((n + 1 : ℝ) * A) * (2 * (n + 1 : ℝ) * B ^ (2 * n) * norm2 (y₁ - y₂)) := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
            refine mul_le_mul (hsel k l) ((hmono_diff (p1 k) (p2 l) (hp1 k) (hp2 l)).trans ?_)
              (abs_nonneg _) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
        _ = 2 * ((n + 1 : ℝ) ^ 4 * B ^ (2 * n)) * A * norm2 (y₁ - y₂) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    have hc1 := hcoord (fun k l => (k.val : ℝ) * S k l) (fun k => k.val - 1) (fun l => l.val)
      (fun k l => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact mul_le_mul (by exact_mod_cast (by omega : k.val ≤ n + 1)) (hS k l) (abs_nonneg _) (by positivity))
      (fun k => by omega) (fun l => by omega)
    have hc2 := hcoord (fun k l => (l.val : ℝ) * S k l) (fun k => k.val) (fun l => l.val - 1)
      (fun k l => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact mul_le_mul (by exact_mod_cast (by omega : l.val ≤ n + 1)) (hS k l) (abs_nonneg _) (by positivity))
      (fun k => by omega) (fun l => by omega)
    have htri : ∀ u : ℝ × ℝ, norm2 u ≤ |u.1| + |u.2| := fun u => by
      have hsq : (norm2 u) ^ 2 ≤ (|u.1| + |u.2|) ^ 2 := by
        rw [norm2, Real.sq_sqrt (normSq2_nonneg u)]; unfold normSq2
        nlinarith [sq_abs u.1, sq_abs u.2, abs_nonneg u.1, abs_nonneg u.2]
      exact le_of_sq_le_sq hsq (by positivity)
    exact (htri _).trans (by dsimp [gradBivariate]; linarith)

/-- **Straight-vs-curved arc comparison (`R20` L116–120):**
On `closedBall 0 R` (`R ≥ 1`), if `|S k l| * R^(max k l) ≤ M`, `‖(Y t).1 - t‖ ≤ ε * R` (`ε ≤ 1`),
and `‖(Y t).2 - s_hat‖ ≤ δ` with `|s_hat| + δ ≤ B_s` (`1 ≤ B_s`), then:
1. `‖S_C(Y t) - S_C(t, s_hat)‖ ≤ ((n + 1)^3 * (2 * B_s)^n * (ε + δ)) * M`,
2. `‖S_C(Y t)‖ ≤ ((n + 1)^2 * (2 * B_s)^n) * M`. -/
lemma bivariateEvalC_row_arc_bounds {n : ℕ} (S : Fin (n + 1) → Fin (n + 1) → ℝ)
    {R M ε δ B_s s_hat : ℝ} (hR : 1 ≤ R) (_hM : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 ≤ δ) (hBs : 1 ≤ B_s) (hs_bd : |s_hat| + δ ≤ B_s)
    (hS : ∀ k l : Fin (n + 1), |S k l| * R ^ (max k.val l.val) ≤ M)
    {Y : ℂ → ℂ × ℂ} {t : ℂ} (ht : ‖t‖ ≤ R)
    (hY1 : ‖(Y t).1 - t‖ ≤ ε * R) (hY2 : ‖(Y t).2 - (s_hat : ℂ)‖ ≤ δ) :
    ‖bivariateEvalC n S (Y t) - bivariateEvalC n S (t, (s_hat : ℂ))‖ ≤
      ((n + 1 : ℝ) ^ 3 * (2 * B_s) ^ n * (ε + δ)) * M ∧
    ‖bivariateEvalC n S (Y t)‖ ≤ ((n + 1 : ℝ) ^ 2 * (2 * B_s) ^ n) * M := by
  have hY1_norm : ‖(Y t).1‖ ≤ 2 * R := by
    calc ‖(Y t).1‖ = ‖((Y t).1 - t) + t‖ := by ring_nf
      _ ≤ ‖(Y t).1 - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ ε * R + R := add_le_add hY1 ht
      _ ≤ 2 * R := by nlinarith
  have ht_2R : ‖t‖ ≤ 2 * R := by linarith
  have hY2_norm : ‖(Y t).2‖ ≤ B_s := by
    calc ‖(Y t).2‖ = ‖((Y t).2 - (s_hat : ℂ)) + (s_hat : ℂ)‖ := by ring_nf
      _ ≤ ‖(Y t).2 - (s_hat : ℂ)‖ + ‖(s_hat : ℂ)‖ := norm_add_le _ _
      _ ≤ δ + |s_hat| := by rw [Complex.norm_real, Real.norm_eq_abs]; exact add_le_add hY2 le_rfl
      _ ≤ B_s := by linarith
  have hs_norm : ‖(s_hat : ℂ)‖ ≤ B_s := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hSRk : ∀ k l : Fin (n + 1), |S k l| * R ^ k.val ≤ M := fun k l => by
    calc |S k l| * R ^ k.val ≤ |S k l| * R ^ (max k.val l.val) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) (abs_nonneg _)
      _ ≤ M := hS k l
  have hpow2Bs : (2 : ℝ) ^ n * B_s ^ n = (2 * B_s) ^ n := by rw [mul_pow]
  constructor
  · unfold bivariateEvalC
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin (n + 1), ‖∑ l : Fin (n + 1), (S k l : ℂ) * (Y t).1 ^ k.val * (Y t).2 ^ l.val -
            ∑ l : Fin (n + 1), (S k l : ℂ) * t ^ k.val * (s_hat : ℂ) ^ l.val‖
        ≤ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            |S k l| * ‖(Y t).1 ^ k.val * (Y t).2 ^ l.val - t ^ k.val * (s_hat : ℂ) ^ l.val‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [show (S k l : ℂ) * (Y t).1 ^ k.val * (Y t).2 ^ l.val -
              (S k l : ℂ) * t ^ k.val * (s_hat : ℂ) ^ l.val =
              (S k l : ℂ) * ((Y t).1 ^ k.val * (Y t).2 ^ l.val - t ^ k.val * (s_hat : ℂ) ^ l.val) by ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _k : Fin (n + 1), ∑ _l : Fin (n + 1), ((n + 1 : ℝ) * (2 * B_s) ^ n * (ε + δ)) * M := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          have hsplit : (Y t).1 ^ k.val * (Y t).2 ^ l.val - t ^ k.val * (s_hat : ℂ) ^ l.val =
              ((Y t).1 ^ k.val - t ^ k.val) * (Y t).2 ^ l.val +
              t ^ k.val * ((Y t).2 ^ l.val - (s_hat : ℂ) ^ l.val) := by ring
          have hd1 : ‖(Y t).1 ^ k.val - t ^ k.val‖ ≤ (n + 1 : ℝ) * (2 : ℝ) ^ n * ε * R ^ k.val := by
            cases hk : k.val with
            | zero => simp; positivity
            | succ m =>
              have h1 := norm_pow_sub_pow_le hY1_norm ht_2R (m + 1)
              have hm_le : m ≤ n := by omega
              have hpow : (2 * R) ^ m * R = (2 : ℝ) ^ m * R ^ (m + 1) := by
                rw [mul_pow, pow_succ]; ring
              calc ‖(Y t).1 ^ (m + 1) - t ^ (m + 1)‖
                  ≤ ((m + 1 : ℕ) : ℝ) * (2 * R) ^ m * ‖(Y t).1 - t‖ := by simpa using h1
                _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * R) ^ m * (ε * R) :=
                    mul_le_mul_of_nonneg_left hY1 (by positivity)
                _ = ((m + 1 : ℕ) : ℝ) * ((2 * R) ^ m * R) * ε := by ring
                _ = ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * R ^ (m + 1)) * ε := by rw [hpow]
                _ ≤ (n + 1 : ℝ) * ((2 : ℝ) ^ n * R ^ (m + 1)) * ε := by
                    refine mul_le_mul_of_nonneg_right ?_ hε0
                    refine mul_le_mul (by exact_mod_cast (by omega : m + 1 ≤ n + 1))
                      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm_le) (by positivity))
                      (by positivity) (by positivity)
                _ = (n + 1 : ℝ) * (2 : ℝ) ^ n * ε * R ^ (m + 1) := by ring
          have hd2 : ‖(Y t).2 ^ l.val - (s_hat : ℂ) ^ l.val‖ ≤ (n + 1 : ℝ) * B_s ^ n * δ := by
            have h1 := norm_pow_sub_pow_le hY2_norm hs_norm l.val
            calc ‖(Y t).2 ^ l.val - (s_hat : ℂ) ^ l.val‖
                ≤ (l.val : ℝ) * B_s ^ (l.val - 1) * ‖(Y t).2 - (s_hat : ℂ)‖ := h1
              _ ≤ (n + 1 : ℝ) * B_s ^ n * δ := by
                  refine mul_le_mul ?_ hY2 (norm_nonneg _) (by positivity)
                  exact mul_le_mul (by exact_mod_cast (by omega : l.val ≤ n + 1))
                    (pow_le_pow_right₀ hBs (by omega)) (by positivity) (by positivity)
          have hY2p : ‖(Y t).2 ^ l.val‖ ≤ B_s ^ n := by
            rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hY2_norm _).trans
              (pow_le_pow_right₀ hBs (by omega))
          have htp : ‖t ^ k.val‖ ≤ R ^ k.val := by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht _
          have hterm : ‖(Y t).1 ^ k.val * (Y t).2 ^ l.val - t ^ k.val * (s_hat : ℂ) ^ l.val‖ ≤
              (n + 1 : ℝ) * (2 * B_s) ^ n * (ε + δ) * R ^ k.val := by
            rw [hsplit]
            calc ‖((Y t).1 ^ k.val - t ^ k.val) * (Y t).2 ^ l.val +
                    t ^ k.val * ((Y t).2 ^ l.val - (s_hat : ℂ) ^ l.val)‖
                ≤ ‖(Y t).1 ^ k.val - t ^ k.val‖ * ‖(Y t).2 ^ l.val‖ +
                  ‖t ^ k.val‖ * ‖(Y t).2 ^ l.val - (s_hat : ℂ) ^ l.val‖ := by
                  have h := norm_add_le (((Y t).1 ^ k.val - t ^ k.val) * (Y t).2 ^ l.val)
                    (t ^ k.val * ((Y t).2 ^ l.val - (s_hat : ℂ) ^ l.val))
                  rwa [norm_mul, norm_mul] at h
              _ ≤ ((n + 1 : ℝ) * (2 : ℝ) ^ n * ε * R ^ k.val) * B_s ^ n +
                  R ^ k.val * ((n + 1 : ℝ) * B_s ^ n * δ) := by
                  exact add_le_add (mul_le_mul hd1 hY2p (norm_nonneg _) (by positivity))
                    (mul_le_mul htp hd2 (norm_nonneg _) (by positivity))
              _ ≤ ((n + 1 : ℝ) * (2 * B_s) ^ n * ε * R ^ k.val) +
                  ((n + 1 : ℝ) * (2 * B_s) ^ n * δ * R ^ k.val) := by
                  refine add_le_add ?_ ?_
                  · rw [← hpow2Bs]; linarith
                  · have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
                    rw [← hpow2Bs]
                    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) * B_s ^ n) hδ0)
                      (by positivity : (0 : ℝ) ≤ R ^ k.val)]
              _ = (n + 1 : ℝ) * (2 * B_s) ^ n * (ε + δ) * R ^ k.val := by ring
          calc |S k l| * ‖(Y t).1 ^ k.val * (Y t).2 ^ l.val - t ^ k.val * (s_hat : ℂ) ^ l.val‖
              ≤ |S k l| * ((n + 1 : ℝ) * (2 * B_s) ^ n * (ε + δ) * R ^ k.val) :=
                mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
            _ = ((n + 1 : ℝ) * (2 * B_s) ^ n * (ε + δ)) * (|S k l| * R ^ k.val) := by ring
            _ ≤ ((n + 1 : ℝ) * (2 * B_s) ^ n * (ε + δ)) * M :=
                mul_le_mul_of_nonneg_left (hSRk k l) (by positivity)
      _ = ((n + 1 : ℝ) ^ 3 * (2 * B_s) ^ n * (ε + δ)) * M := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
  · unfold bivariateEvalC
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin (n + 1), ‖∑ l : Fin (n + 1), (S k l : ℂ) * (Y t).1 ^ k.val * (Y t).2 ^ l.val‖
        ≤ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), |S k l| * (2 * R) ^ k.val * B_s ^ l.val := by
          refine Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow]
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (Y t).1) hY1_norm _) (abs_nonneg _))
            (pow_le_pow_left₀ (norm_nonneg (Y t).2) hY2_norm _) (by positivity) (by positivity)
      _ ≤ ∑ _k : Fin (n + 1), ∑ _l : Fin (n + 1), (2 * B_s) ^ n * M := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          have h1 : (2 * R) ^ k.val * B_s ^ l.val ≤ (2 * B_s) ^ n * R ^ k.val := by
            rw [mul_pow, ← hpow2Bs]
            calc (2 : ℝ) ^ k.val * R ^ k.val * B_s ^ l.val
                = ((2 : ℝ) ^ k.val * B_s ^ l.val) * R ^ k.val := by ring
              _ ≤ ((2 : ℝ) ^ n * B_s ^ n) * R ^ k.val :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
                      (pow_le_pow_right₀ hBs (by omega)) (by positivity) (by positivity)) (by positivity)
          calc |S k l| * (2 * R) ^ k.val * B_s ^ l.val
              = |S k l| * ((2 * R) ^ k.val * B_s ^ l.val) := by ring
            _ ≤ |S k l| * ((2 * B_s) ^ n * R ^ k.val) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = (2 * B_s) ^ n * (|S k l| * R ^ k.val) := by ring
            _ ≤ (2 * B_s) ^ n * M := mul_le_mul_of_nonneg_left (hSRk k l) (by positivity)
      _ = ((n + 1 : ℝ) ^ 2 * (2 * B_s) ^ n) * M := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Transposed column version of `bivariateEvalC_row_arc_bounds` (`R20` L120). -/
lemma bivariateEvalC_col_arc_bounds {n : ℕ} (S : Fin (n + 1) → Fin (n + 1) → ℝ)
    {R M ε δ B_t t_hat : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 ≤ δ) (hBt : 1 ≤ B_t) (ht_bd : |t_hat| + δ ≤ B_t)
    (hS : ∀ k l : Fin (n + 1), |S k l| * R ^ (max k.val l.val) ≤ M)
    {C_arc : ℂ → ℂ × ℂ} {s : ℂ} (hs : ‖s‖ ≤ R)
    (hC1 : ‖(C_arc s).1 - (t_hat : ℂ)‖ ≤ δ) (hC2 : ‖(C_arc s).2 - s‖ ≤ ε * R) :
    ‖bivariateEvalC n S (C_arc s) - bivariateEvalC n S ((t_hat : ℂ), s)‖ ≤
      ((n + 1 : ℝ) ^ 3 * (2 * B_t) ^ n * (ε + δ)) * M ∧
    ‖bivariateEvalC n S (C_arc s)‖ ≤ ((n + 1 : ℝ) ^ 2 * (2 * B_t) ^ n) * M := by
  let S_T : Fin (n + 1) → Fin (n + 1) → ℝ := fun l k => S k l
  let Y_T : ℂ → ℂ × ℂ := fun w => ((C_arc w).2, (C_arc w).1)
  have hST : ∀ l k : Fin (n + 1), |S_T l k| * R ^ (max l.val k.val) ≤ M := fun l k => by
    dsimp [S_T]; rw [max_comm]; exact hS k l
  have heq : ∀ z : ℂ × ℂ, bivariateEvalC n S_T (z.2, z.1) = bivariateEvalC n S z := fun z => by
    unfold bivariateEvalC; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by dsimp [S_T]; ring
  have h1 := bivariateEvalC_row_arc_bounds S_T hR hM hε0 hε1 hδ0 hBt ht_bd hST (Y := Y_T) hs hC2 hC1
  simpa only [Y_T, heq (C_arc s), heq ((t_hat : ℂ), s)] using h1

end SmallParameterStandardMap.R22.Step5
