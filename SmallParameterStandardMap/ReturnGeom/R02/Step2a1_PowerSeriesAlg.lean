module

public import SmallParameterStandardMap.KAM.Strip
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# `R02` Stage 2a1: Weighted `ℓ¹_r` Convergent 2-Variable Power Series Banach Algebra (`R02` Sec 3)

Provides the weighted absolute-coefficient Banach algebra `s2Norm r c = ∑' (m, n), ‖c (m, n)‖ * r^(m+n)`
of convergent 2-variable power series used in Moser's uniform analytic saddle normal form (`R02` Sec 3):
- Cauchy product `s2Mul` and submultiplicativity `s2Norm r (s2Mul a b) ≤ s2Norm r a * s2Norm r b`,
- evaluation `s2Eval c u v` on the bidisk `‖u‖ ≤ r, ‖v‖ ≤ r` and homomorphism properties,
- completeness under summable increments,
- exponent-difference grouping `s2Group l c` (`l = m - n`), exact norm additivity over `l : ℤ`,
  and division by `u` (`s2DivU`) on group `l = 1`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric
open scoped Topology BigOperators

/-! ## 1. Weighted norm, algebraic operations, and evaluation -/

/-- Weighted absolute-coefficient summability on `ℕ × ℕ` with radius `r`. -/
def HasS2Norm (r : ℝ) (c : ℕ × ℕ → ℂ) : Prop :=
  Summable (fun p : ℕ × ℕ => ‖c p‖ * r ^ (p.1 + p.2))

/-- Weighted `ℓ¹_r` norm `‖c‖_r = ∑' (m, n), ‖c (m, n)‖ * r^(m + n)`. -/
noncomputable def s2Norm (r : ℝ) (c : ℕ × ℕ → ℂ) : ℝ :=
  ∑' p : ℕ × ℕ, ‖c p‖ * r ^ (p.1 + p.2)

/-- Zero, unit, coordinate monomials, and `I = u v`. -/
def s2One : ℕ × ℕ → ℂ := fun p => if p = (0, 0) then 1 else 0
def s2U : ℕ × ℕ → ℂ := fun p => if p = (1, 0) then 1 else 0
def s2V : ℕ × ℕ → ℂ := fun p => if p = (0, 1) then 1 else 0
def s2I : ℕ × ℕ → ℂ := fun p => if p = (1, 1) then 1 else 0

/-- Cauchy product of 2-variable formal power series. -/
def s2Mul (a b : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1), a (i, j) * b (p.1 - i, p.2 - j)

/-- Powers of a 2-variable formal power series. -/
def s2Pow (a : ℕ × ℕ → ℂ) : ℕ → (ℕ × ℕ → ℂ)
  | 0 => s2One
  | k + 1 => s2Mul (s2Pow a k) a

/-- Evaluation `∑' (m, n), c (m, n) * u^m * v^n` on `ℂ × ℂ`. -/
noncomputable def s2Eval (c : ℕ × ℕ → ℂ) (u v : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, c p * u ^ p.1 * v ^ p.2

/-- Real-coefficient predicate on 2-variable series. -/
def IsRealS2 (c : ℕ × ℕ → ℂ) : Prop := ∀ p : ℕ × ℕ, (c p).im = 0

/-- Order `≥ d` predicate: all monomials with `m + n < d` vanish. -/
def HasOrderGe (d : ℕ) (c : ℕ × ℕ → ℂ) : Prop :=
  ∀ p : ℕ × ℕ, p.1 + p.2 < d → c p = 0

/-- Projection onto the exponent-difference group `l = (m : ℤ) - (n : ℤ)`. -/
def s2Group (l : ℤ) (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  if (p.1 : ℤ) - (p.2 : ℤ) = l then c p else 0

/-- Pure `I`-series predicate (`m = n`, i.e., `l = 0`). -/
def IsISeries (c : ℕ × ℕ → ℂ) : Prop := ∀ p : ℕ × ℕ, p.1 ≠ p.2 → c p = 0

/-- Division by `u` of the `l = 1` group (`m = n + 1`), producing an `I`-series. -/
def s2DivU (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then c (p.1 + 1, p.2) else 0

/-! ## 2. Basic norm properties and monotonicity -/

lemma s2Norm_nonneg {r : ℝ} (hr : 0 ≤ r) (c : ℕ × ℕ → ℂ) : 0 ≤ s2Norm r c :=
  tsum_nonneg fun _ => by positivity

lemma hasS2Norm_zero (r : ℝ) : HasS2Norm r 0 := by
  unfold HasS2Norm; simp [summable_zero]

lemma s2Norm_zero (r : ℝ) : s2Norm r 0 = 0 := by
  unfold s2Norm; simp

lemma hasS2Norm_one (r : ℝ) : HasS2Norm r s2One := by
  refine summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp => ?_
  have hne : p ≠ (0, 0) := by simpa using hp
  simp [s2One, hne]

lemma s2Norm_one (r : ℝ) : s2Norm r s2One = 1 := by
  unfold s2Norm
  rw [tsum_eq_single ((0, 0) : ℕ × ℕ)]
  · simp [s2One]
  · intro p hp; simp [s2One, hp]

lemma hasS2Norm_u (r : ℝ) : HasS2Norm r s2U := by
  refine summable_of_ne_finset_zero (s := {(1, 0)}) fun p hp => ?_
  have hne : p ≠ (1, 0) := by simpa using hp
  simp [s2U, hne]

lemma s2Norm_u (r : ℝ) : s2Norm r s2U = r := by
  unfold s2Norm
  rw [tsum_eq_single ((1, 0) : ℕ × ℕ)]
  · simp [s2U]
  · intro p hp; simp [s2U, hp]

lemma hasS2Norm_v (r : ℝ) : HasS2Norm r s2V := by
  refine summable_of_ne_finset_zero (s := {(0, 1)}) fun p hp => ?_
  have hne : p ≠ (0, 1) := by simpa using hp
  simp [s2V, hne]

lemma s2Norm_v (r : ℝ) : s2Norm r s2V = r := by
  unfold s2Norm
  rw [tsum_eq_single ((0, 1) : ℕ × ℕ)]
  · simp [s2V]
  · intro p hp; simp [s2V, hp]

lemma norm_coeff_mul_pow_le {r : ℝ} {c : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (hc : HasS2Norm r c) (p : ℕ × ℕ) :
    ‖c p‖ * r ^ (p.1 + p.2) ≤ s2Norm r c :=
  hc.le_tsum p fun _ _ => by positivity

lemma hasS2Norm_mono {r₁ r₂ : ℝ} {c : ℕ × ℕ → ℂ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hc : HasS2Norm r₂ c) : HasS2Norm r₁ c :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle _) (norm_nonneg _)) hc

lemma s2Norm_mono {r₁ r₂ : ℝ} {c : ℕ × ℕ → ℂ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hc : HasS2Norm r₂ c) : s2Norm r₁ c ≤ s2Norm r₂ c :=
  (hasS2Norm_mono hr₁ hle hc).tsum_le_tsum
    (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle _) (norm_nonneg _)) hc

lemma s2Norm_le_of_order {r₁ r₂ : ℝ} {d : ℕ} {c : ℕ × ℕ → ℂ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (hle : r₁ ≤ r₂) (hc : HasS2Norm r₂ c)
    (hord : HasOrderGe d c) :
    s2Norm r₁ c ≤ (r₁ / r₂) ^ d * s2Norm r₂ c := by
  have hq : r₁ / r₂ ≤ 1 := (div_le_one hr₂).mpr hle
  have hq0 : 0 ≤ r₁ / r₂ := div_nonneg hr₁ hr₂.le
  have hpt : ∀ p : ℕ × ℕ, ‖c p‖ * r₁ ^ (p.1 + p.2) ≤ (r₁ / r₂) ^ d * (‖c p‖ * r₂ ^ (p.1 + p.2)) := by
    intro p
    by_cases hlt : p.1 + p.2 < d
    · rw [hord p hlt, norm_zero, zero_mul, zero_mul, mul_zero]
    · push Not at hlt
      have hpow : (r₁ / r₂) ^ (p.1 + p.2) ≤ (r₁ / r₂) ^ d := pow_le_pow_of_le_one hq0 hq hlt
      have heq : r₁ ^ (p.1 + p.2) = (r₁ / r₂) ^ (p.1 + p.2) * r₂ ^ (p.1 + p.2) := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr₂.ne')]
      rw [heq]
      have hm := mul_le_mul_of_nonneg_right hpow (pow_nonneg hr₂.le (p.1 + p.2))
      have hm2 := mul_le_mul_of_nonneg_left hm (norm_nonneg (c p))
      linarith
  have hs := hc.mul_left ((r₁ / r₂) ^ d)
  simpa only [s2Norm, tsum_mul_left] using (hasS2Norm_mono hr₁ hle hc).tsum_le_tsum hpt hs

lemma hasS2Norm_add {r : ℝ} {a b : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (ha : HasS2Norm r a) (hb : HasS2Norm r b) :
    HasS2Norm r (a + b) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun p => by
      calc ‖(a + b) p‖ * r ^ (p.1 + p.2) ≤ (‖a p‖ + ‖b p‖) * r ^ (p.1 + p.2) :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
        _ = ‖a p‖ * r ^ (p.1 + p.2) + ‖b p‖ * r ^ (p.1 + p.2) := by ring)
    (ha.add hb)

lemma s2Norm_add_le {r : ℝ} {a b : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (ha : HasS2Norm r a) (hb : HasS2Norm r b) :
    s2Norm r (a + b) ≤ s2Norm r a + s2Norm r b := by
  unfold s2Norm
  rw [← ha.tsum_add hb]
  exact (hasS2Norm_add hr ha hb).tsum_le_tsum (fun p => by
    calc ‖(a + b) p‖ * r ^ (p.1 + p.2) ≤ (‖a p‖ + ‖b p‖) * r ^ (p.1 + p.2) :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
      _ = ‖a p‖ * r ^ (p.1 + p.2) + ‖b p‖ * r ^ (p.1 + p.2) := by ring) (ha.add hb)

lemma hasS2Norm_neg {r : ℝ} {a : ℕ × ℕ → ℂ} (ha : HasS2Norm r a) : HasS2Norm r (-a) := by
  simpa [HasS2Norm] using ha

lemma s2Norm_neg {r : ℝ} (a : ℕ × ℕ → ℂ) : s2Norm r (-a) = s2Norm r a := by
  simp [s2Norm]

lemma hasS2Norm_sub {r : ℝ} {a b : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (ha : HasS2Norm r a) (hb : HasS2Norm r b) :
    HasS2Norm r (a - b) := by
  rw [sub_eq_add_neg]; exact hasS2Norm_add hr ha (hasS2Norm_neg hb)

lemma s2Norm_sub_le {r : ℝ} {a b : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (ha : HasS2Norm r a) (hb : HasS2Norm r b) :
    s2Norm r (a - b) ≤ s2Norm r a + s2Norm r b := by
  rw [sub_eq_add_neg]; simpa [s2Norm_neg] using s2Norm_add_le hr ha (hasS2Norm_neg hb)

lemma hasS2Norm_smul {r : ℝ} (z : ℂ) {a : ℕ × ℕ → ℂ} (ha : HasS2Norm r a) :
    HasS2Norm r (z • a) := by
  have : (fun p : ℕ × ℕ => ‖(z • a) p‖ * r ^ (p.1 + p.2)) =
      fun p => ‖z‖ * (‖a p‖ * r ^ (p.1 + p.2)) := by
    funext p; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  unfold HasS2Norm; rw [this]; exact ha.mul_left ‖z‖

lemma s2Norm_smul {r : ℝ} (z : ℂ) (a : ℕ × ℕ → ℂ) : s2Norm r (z • a) = ‖z‖ * s2Norm r a := by
  unfold s2Norm
  rw [← tsum_mul_left]
  congr 1; funext p; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ## 3. Cauchy product Banach algebra inequality and evaluation homomorphism -/

lemma s2Mul_comm (a b : ℕ × ℕ → ℂ) : s2Mul a b = s2Mul b a := by
  funext ⟨m, n⟩; unfold s2Mul; dsimp only
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range (n + 1), a (i, j) * b (m - i, n - j)) (m + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm1 : m + 1 - 1 - i = m - i := by omega
  simp_rw [hm1]
  rw [← Finset.sum_range_reflect (fun j => a (m - i, j) * b (m - (m - i), n - j)) (n + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h2 : n + 1 - 1 - j = n - j := by omega
  have h3 : m - (m - i) = i := by omega
  have h4 : n - (n - j) = j := by omega
  rw [h2, h3, h4, mul_comm]

lemma s2Mul_one_left (a : ℕ × ℕ → ℂ) : s2Mul s2One a = a := by
  funext ⟨m, n⟩; unfold s2Mul s2One; dsimp only
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

lemma s2Mul_one_right (a : ℕ × ℕ → ℂ) : s2Mul a s2One = a := by
  rw [s2Mul_comm, s2Mul_one_left]

lemma s2Mul_add_left (a b c : ℕ × ℕ → ℂ) : s2Mul (a + b) c = s2Mul a c + s2Mul b c := by
  funext ⟨m, n⟩; unfold s2Mul; dsimp only [Pi.add_apply]
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma s2Mul_add_right (a b c : ℕ × ℕ → ℂ) : s2Mul a (b + c) = s2Mul a b + s2Mul a c := by
  rw [s2Mul_comm, s2Mul_add_left, s2Mul_comm b a, s2Mul_comm c a]

lemma s2Mul_sub_left (a b c : ℕ × ℕ → ℂ) : s2Mul (a - b) c = s2Mul a c - s2Mul b c := by
  funext ⟨m, n⟩; unfold s2Mul; dsimp only [Pi.sub_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma s2Mul_sub_right (a b c : ℕ × ℕ → ℂ) : s2Mul a (b - c) = s2Mul a b - s2Mul a c := by
  rw [s2Mul_comm, s2Mul_sub_left, s2Mul_comm b a, s2Mul_comm c a]

lemma s2Mul_smul_left (z : ℂ) (a b : ℕ × ℕ → ℂ) : s2Mul (z • a) b = z • s2Mul a b := by
  funext ⟨m, n⟩; unfold s2Mul; dsimp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Banach algebra submultiplicativity: `‖a * b‖_r ≤ ‖a‖_r * ‖b‖_r`. -/
theorem hasS2Norm_mul_and_le {r : ℝ} {a b : ℕ × ℕ → ℂ} (hr : 0 ≤ r)
    (ha : HasS2Norm r a) (hb : HasS2Norm r b) :
    HasS2Norm r (s2Mul a b) ∧ s2Norm r (s2Mul a b) ≤ s2Norm r a * s2Norm r b := by
  have hfin : ∀ s : Finset (ℕ × ℕ),
      ∑ p ∈ s, ‖s2Mul a b p‖ * r ^ (p.1 + p.2) ≤ s2Norm r a * s2Norm r b := by
    intro s
    let M : ℕ := s.sup (fun p => max p.1 p.2)
    let box : Finset (ℕ × ℕ) := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
    have hsub : ∀ p ∈ s, ∀ i ∈ Finset.range (p.1 + 1), ∀ j ∈ Finset.range (p.2 + 1),
        ((i, j), (p.1 - i, p.2 - j)) ∈ box ×ˢ box := by
      intro p hp i hi j hj
      have h1 : p.1 ≤ M := (le_max_left _ _).trans (Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp)
      have h2 : p.2 ≤ M := (le_max_right _ _).trans (Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp)
      have hi' : i ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [box, Finset.mem_product, Finset.mem_range]
      omega
    have hterm : ∀ p ∈ s, ‖s2Mul a b p‖ * r ^ (p.1 + p.2) ≤
        ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
          (‖a (i, j)‖ * r ^ (i + j)) * (‖b (p.1 - i, p.2 - j)‖ * r ^ ((p.1 - i) + (p.2 - j))) := by
      intro p _
      unfold s2Mul
      calc ‖∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1), a (i, j) * b (p.1 - i, p.2 - j)‖ *
              r ^ (p.1 + p.2)
          ≤ (∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
              ‖a (i, j) * b (p.1 - i, p.2 - j)‖) * r ^ (p.1 + p.2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ = ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
              (‖a (i, j)‖ * r ^ (i + j)) * (‖b (p.1 - i, p.2 - j)‖ * r ^ ((p.1 - i) + (p.2 - j))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hi' : i ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hj' : j ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hexp : i + j + ((p.1 - i) + (p.2 - j)) = p.1 + p.2 := by omega
            rw [norm_mul, ← hexp, pow_add]; ring
    have hsum1 : ∑ p ∈ s, ‖s2Mul a b p‖ * r ^ (p.1 + p.2) ≤
        ∑ p ∈ s, ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
          (‖a (i, j)‖ * r ^ (i + j)) * (‖b (p.1 - i, p.2 - j)‖ * r ^ ((p.1 - i) + (p.2 - j))) :=
      Finset.sum_le_sum hterm
    -- Embed the triple sum injectively into `box ×ˢ box`
    let f : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun pq =>
      (‖a pq.1‖ * r ^ (pq.1.1 + pq.1.2)) * (‖b pq.2‖ * r ^ (pq.2.1 + pq.2.2))
    let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      s.biUnion fun p => (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)).image
        fun ij => (ij, (p.1 - ij.1, p.2 - ij.2))
    have hT_sub : T ⊆ box ×ˢ box := by
      intro pq hpq
      simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product] at hpq
      rcases hpq with ⟨p, hp, ij, ⟨hi, hj⟩, rfl⟩
      exact hsub p hp ij.1 hi ij.2 hj
    have hdisj : Set.PairwiseDisjoint (s : Set (ℕ × ℕ))
        (fun p => (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)).image
          fun ij => (ij, (p.1 - ij.1, p.2 - ij.2))) := by
      intro p1 _ p2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq h1 h2
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at h1 h2
      rcases h1 with ⟨ij1, ⟨hi1, hj1⟩, rfl⟩
      rcases h2 with ⟨ij2, ⟨hi2, hj2⟩, heq⟩
      have hfst : ij2 = ij1 := congrArg Prod.fst heq
      have hsnd : (p2.1 - ij2.1, p2.2 - ij2.2) = (p1.1 - ij1.1, p1.2 - ij1.2) := congrArg Prod.snd heq
      subst hfst
      have hp1 : p2.1 = p1.1 := by have := congrArg Prod.fst hsnd; omega
      have hp2 : p2.2 = p1.2 := by have := congrArg Prod.snd hsnd; omega
      exact hne (Prod.ext hp1.symm hp2.symm)
    have hsumT : ∑ pq ∈ T, f pq = ∑ p ∈ s, ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
        f ((i, j), (p.1 - i, p.2 - j)) := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_image (by
        intro x _ y _ hxy; exact congrArg Prod.fst hxy), Finset.sum_product]
    have hle_box : ∑ pq ∈ T, f pq ≤ ∑ pq ∈ box ×ˢ box, f pq :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ => by dsimp [f]; positivity
    have hle_tsum : ∑ pq ∈ box ×ˢ box, f pq ≤ s2Norm r a * s2Norm r b := by
      have hfac : ∑ pq ∈ box ×ˢ box, f pq =
          (∑ p ∈ box, ‖a p‖ * r ^ (p.1 + p.2)) * (∑ q ∈ box, ‖b q‖ * r ^ (q.1 + q.2)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
      rw [hfac]
      exact mul_le_mul
        (ha.sum_le_tsum box fun _ _ => by positivity)
        (hb.sum_le_tsum box fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
        (s2Norm_nonneg hr a)
    linarith
  have hsum_ab : HasS2Norm r (s2Mul a b) :=
    summable_of_sum_le (fun _ => by positivity) hfin
  exact ⟨hsum_ab, hsum_ab.tsum_le_of_sum_le hfin⟩

lemma hasS2Norm_pow_and_le {r : ℝ} {a : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (ha : HasS2Norm r a) (k : ℕ) :
    HasS2Norm r (s2Pow a k) ∧ s2Norm r (s2Pow a k) ≤ s2Norm r a ^ k := by
  induction k with
  | zero => exact ⟨hasS2Norm_one r, by simp [s2Pow, s2Norm_one]⟩
  | succ k ih =>
    obtain ⟨hm, hle⟩ := hasS2Norm_mul_and_le hr ih.1 ha
    refine ⟨hm, hle.trans ?_⟩
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih.2 (s2Norm_nonneg hr a)

lemma summable_s2Eval {r : ℝ} {c : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (hc : HasS2Norm r c)
    {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    Summable (fun p : ℕ × ℕ => c p * u ^ p.1 * v ^ p.2) := by
  refine Summable.of_norm_bounded hc fun p => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add, ← mul_assoc]
  have h1 : ‖u‖ ^ p.1 ≤ r ^ p.1 := pow_le_pow_left₀ (norm_nonneg _) hu _
  have h2 : ‖v‖ ^ p.2 ≤ r ^ p.2 := pow_le_pow_left₀ (norm_nonneg _) hv _
  have h3 : ‖u‖ ^ p.1 * ‖v‖ ^ p.2 ≤ r ^ p.1 * r ^ p.2 := mul_le_mul h1 h2 (by positivity) (by positivity)
  calc ‖c p‖ * ‖u‖ ^ p.1 * ‖v‖ ^ p.2 = ‖c p‖ * (‖u‖ ^ p.1 * ‖v‖ ^ p.2) := by ring
    _ ≤ ‖c p‖ * (r ^ p.1 * r ^ p.2) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ‖c p‖ * r ^ p.1 * r ^ p.2 := by ring

lemma norm_s2Eval_le {r : ℝ} {c : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (hc : HasS2Norm r c)
    {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖s2Eval c u v‖ ≤ s2Norm r c :=
  norm_tsum_le_tsum_norm (summable_s2Eval hr hc hu hv).norm |>.trans <|
    (summable_s2Eval hr hc hu hv).norm.tsum_le_tsum (fun p => by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add]
      have h1 : ‖u‖ ^ p.1 * ‖v‖ ^ p.2 ≤ r ^ p.1 * r ^ p.2 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) (pow_le_pow_left₀ (norm_nonneg _) hv _)
          (by positivity) (by positivity)
      calc ‖c p‖ * ‖u‖ ^ p.1 * ‖v‖ ^ p.2 = ‖c p‖ * (‖u‖ ^ p.1 * ‖v‖ ^ p.2) := by ring
        _ ≤ ‖c p‖ * (r ^ p.1 * r ^ p.2) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) hc

lemma s2Eval_one (u v : ℂ) : s2Eval s2One u v = 1 := by
  unfold s2Eval; rw [tsum_eq_single ((0, 0) : ℕ × ℕ)]
  · simp [s2One]
  · intro p hp; simp [s2One, hp]

lemma s2Eval_u (u v : ℂ) : s2Eval s2U u v = u := by
  unfold s2Eval; rw [tsum_eq_single ((1, 0) : ℕ × ℕ)]
  · simp [s2U]
  · intro p hp; simp [s2U, hp]

lemma s2Eval_v (u v : ℂ) : s2Eval s2V u v = v := by
  unfold s2Eval; rw [tsum_eq_single ((0, 1) : ℕ × ℕ)]
  · simp [s2V]
  · intro p hp; simp [s2V, hp]

lemma s2Eval_add {r : ℝ} {a b : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (ha : HasS2Norm r a) (hb : HasS2Norm r b)
    {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    s2Eval (a + b) u v = s2Eval a u v + s2Eval b u v := by
  unfold s2Eval
  rw [← (summable_s2Eval hr ha hu hv).tsum_add (summable_s2Eval hr hb hu hv)]
  congr 1; funext p; simp [Pi.add_apply]; ring

lemma s2Eval_smul (z : ℂ) (a : ℕ × ℕ → ℂ) (u v : ℂ) :
    s2Eval (z • a) u v = z * s2Eval a u v := by
  unfold s2Eval; rw [← tsum_mul_left]
  congr 1; funext p; simp [Pi.smul_apply, smul_eq_mul]; ring

/-! ## 4. Exponent-difference grouping `s2Group l` and `s2DivU` -/

lemma hasS2Norm_group {r : ℝ} {c : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (hc : HasS2Norm r c) (l : ℤ) :
    HasS2Norm r (s2Group l c) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun p => by
      unfold s2Group; split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_mul]; positivity) hc

lemma s2Norm_group_le {r : ℝ} {c : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (hc : HasS2Norm r c) (l : ℤ) :
    s2Norm r (s2Group l c) ≤ s2Norm r c :=
  (hasS2Norm_group hr hc l).tsum_le_tsum (fun p => by
    unfold s2Group; split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_mul]; positivity) hc

lemma s2Norm_tsum_groups {r : ℝ} {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c) :
    Summable (fun l : ℤ => s2Norm r (s2Group l c)) ∧
    ∑' l : ℤ, s2Norm r (s2Group l c) = s2Norm r c := by
  have hfiber : ∀ l : ℤ, s2Norm r (s2Group l c) =
      ∑' p : { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l }, ‖c p.1‖ * r ^ (p.1.1 + p.1.2) := by
    intro l
    unfold s2Norm s2Group
    rw [← tsum_subtype_eq_of_support_subset (s := { p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = l })]
    · congr 1; funext ⟨p, hp⟩
      have hp' : (p.1 : ℤ) - (p.2 : ℤ) = l := hp
      simp [hp']
    · intro p hp
      simp only [Function.mem_support, ne_eq] at hp
      change (p.1 : ℤ) - (p.2 : ℤ) = l
      by_contra hne; simp [hne] at hp
  simp_rw [hfiber]
  let e : (Σ l : ℤ, { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l }) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
  have hsig : Summable (fun x : Σ l : ℤ, { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l } =>
      ‖c x.2.1‖ * r ^ (x.2.1.1 + x.2.1.2)) :=
    (e.summable_iff (f := fun p : ℕ × ℕ => ‖c p‖ * r ^ (p.1 + p.2))).mpr hc
  have hfac : ∀ l : ℤ, Summable (fun p : { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l } =>
      ‖c p.1‖ * r ^ (p.1.1 + p.1.2)) := fun l => hsig.sigma_factor l
  refine ⟨hsig.sigma, ?_⟩
  rw [← hsig.tsum_sigma' hfac]
  exact e.tsum_eq (fun p : ℕ × ℕ => ‖c p‖ * r ^ (p.1 + p.2))

lemma isISeries_s2DivU (c : ℕ × ℕ → ℂ) : IsISeries (s2DivU c) := by
  intro p hne; simp [s2DivU, hne]

lemma s2Mul_u_s2DivU (c : ℕ × ℕ → ℂ) : s2Mul s2U (s2DivU c) = s2Group 1 c := by
  funext ⟨m, n⟩; unfold s2Mul s2U s2DivU s2Group; dsimp only
  cases m with
  | zero =>
    simp; omega
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
        by_cases h : m = n
        · subst h; simp
        · simp [h]; omega
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_; simp [hi]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega : 1 < m + 1 + 1)) h1

lemma hasS2Norm_divU_and_eq {r : ℝ} {c : ℕ × ℕ → ℂ} (hr : 0 < r) (hc : HasS2Norm r c) :
    HasS2Norm r (s2DivU c) ∧ s2Norm r (s2DivU c) = r⁻¹ * s2Norm r (s2Group 1 c) := by
  let emb : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p => (p.1 + 1, p.2), by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.succ.inj h.1) h.2⟩
  have hrel : ∀ p : ℕ × ℕ, ‖s2DivU c p‖ * r ^ (p.1 + p.2) =
      r⁻¹ * (‖s2Group 1 c (emb p)‖ * r ^ ((emb p).1 + (emb p).2)) := by
    rintro ⟨m, n⟩; unfold s2DivU s2Group
    have he : emb (m, n) = (m + 1, n) := rfl
    rw [he]
    by_cases h : m = n
    · subst h
      have h1 : ((m + 1 : ℕ) : ℤ) - (m : ℤ) = 1 := by omega
      simp only [↓reduceIte, h1]
      have hexp : m + 1 + m = (m + m) + 1 := by omega
      rw [hexp, pow_succ]
      field_simp [hr.ne']
    · have h1 : ((m + 1 : ℕ) : ℤ) - (n : ℤ) ≠ 1 := by omega
      simp only [h, ↓reduceIte, h1, norm_zero, zero_mul, mul_zero]
  have hcomp : HasS2Norm r (s2DivU c) := by
    unfold HasS2Norm; simp_rw [hrel]
    exact ((hasS2Norm_group hr.le hc 1).comp_injective emb.injective).mul_left r⁻¹
  refine ⟨hcomp, ?_⟩
  unfold s2Norm; simp_rw [hrel, tsum_mul_left]
  congr 1
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun p => emb p.1) ?_ ?_ ?_
  · intro x y hxy; exact Subtype.ext (emb.injective hxy)
  · intro p hp
    simp only [Function.mem_support, ne_eq, s2Group] at hp
    have h1 : (p.1 : ℤ) - (p.2 : ℤ) = 1 := by
      by_contra hne; simp [hne] at hp
    have hm : 1 ≤ p.1 := by omega
    refine ⟨⟨(p.1 - 1, p.2), ?_⟩, ?_⟩
    · have heq : emb (p.1 - 1, p.2) = p := by
        change (p.1 - 1 + 1, p.2) = p; exact Prod.ext (by omega) rfl
      simp only [Function.mem_support, ne_eq] at hp ⊢
      rwa [heq]
    · change (p.1 - 1 + 1, p.2) = p; exact Prod.ext (by omega) rfl
  · intro _; rfl

end SmallParameterStandardMap.ReturnGeom.R02
