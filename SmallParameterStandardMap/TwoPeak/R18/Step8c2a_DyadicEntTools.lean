module

public import SmallParameterStandardMap.TwoPeak.R13
public import SmallParameterStandardMap.TwoPeak.R18.Step8c1a_KLBasics
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# `R18` Step 8c2a: Dyadic Cell Coding, Conditional Finite Entropy & Fano Inequality

Discrete dyadic-cell and conditional-entropy primitives backing `R13` Part 2 and `R14`:
1. `dyadicCell`, `dyadicRescale`, `dyadicSq`, `dyadicSubDigits`, `dyadicCellAddEquiv`, and
   `dyadicCell_add_eq`.
2. `finEnt_map_equiv`, `finEnt_deficiency_eq_finKL`, `finEnt_le_log_card`.
3. `condFinEnt` (`H(A | X) = H(A) - I(X; A)` for arbitrary Standard Borel `X`),
   `condFinEnt_nonneg`, `condFinEnt_le_finEnt`, `condFinEnt_le_map_fst`,
   `condFinEnt_eq_sum_condAtom`, and `condFinEnt_le_fano` (`H(A | X) ≤ h₂(e) + e * log |γ|`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### 1. Dyadic cells on `[0, 1]` and sub-digit refinement -/

/-- Dyadic cell index at depth `n` of `x ∈ [0, 1]` (`[k/2^n, (k+1)/2^n)`, with right endpoint `1`
included in the final cell `2^n - 1`). -/
def dyadicCell (n : ℕ) (x : ℝ) : Fin (2 ^ n) :=
  ⟨min (2 ^ n - 1) (Int.toNat ⌊(2 : ℝ) ^ n * x⌋), by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega⟩

lemma measurable_dyadicCell (n : ℕ) : Measurable (dyadicCell n) := by
  refine Measurable.of_discrete (f := fun k : ℕ =>
    (⟨min (2 ^ n - 1) k, by have := Nat.two_pow_pos n; omega⟩ : Fin (2 ^ n))) |>.comp ?_
  exact (measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))

/-- Rescaled unit coordinate inside the depth-`n` dyadic cell of `x ∈ [0, 1]`. -/
def dyadicRescale (n : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ n * x - ((dyadicCell n x).val : ℝ)

lemma measurable_dyadicRescale (n : ℕ) : Measurable (dyadicRescale n) :=
  (measurable_const.mul measurable_id).sub
    ((measurable_of_countable (fun k : Fin (2 ^ n) => (k.val : ℝ))).comp (measurable_dyadicCell n))

lemma dyadicRescale_mem_Icc {n : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dyadicRescale n x ∈ Icc (0 : ℝ) 1 := by
  unfold dyadicRescale dyadicCell
  dsimp only
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hprod_nn : 0 ≤ (2 : ℝ) ^ n * x := mul_nonneg h2pos.le hx.1
  have hprod_le : (2 : ℝ) ^ n * x ≤ (2 : ℝ) ^ n := by nlinarith [hx.2]
  have hfl_nn : 0 ≤ ⌊(2 : ℝ) ^ n * x⌋ := Int.floor_nonneg.mpr hprod_nn
  have htoNat_eq : ((Int.toNat ⌊(2 : ℝ) ^ n * x⌋ : ℕ) : ℝ) = (⌊(2 : ℝ) ^ n * x⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  by_cases hlt : Int.toNat ⌊(2 : ℝ) ^ n * x⌋ ≤ 2 ^ n - 1
  · rw [min_eq_right hlt, htoNat_eq]
    constructor
    · linarith [Int.floor_le ((2 : ℝ) ^ n * x)]
    · linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * x)]
  · push Not at hlt
    rw [min_eq_left hlt.le]
    have hge : 2 ^ n ≤ Int.toNat ⌊(2 : ℝ) ^ n * x⌋ := by omega
    have hgeR : ((2 ^ n : ℕ) : ℝ) ≤ (⌊(2 : ℝ) ^ n * x⌋ : ℝ) := by
      rw [← htoNat_eq]; exact_mod_cast hge
    have hfl_le : (⌊(2 : ℝ) ^ n * x⌋ : ℝ) ≤ (2 : ℝ) ^ n * x := Int.floor_le _
    have hsubR : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub hpow]; push_cast; rfl
    rw [hsubR]
    have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    rw [hcast] at hgeR
    constructor <;> linarith

/-- Depth-`n` dyadic square of a point `(u, v) ∈ [0, 1]²`. -/
def dyadicSq (n : ℕ) (p : ℝ × ℝ) : Fin (2 ^ n) × Fin (2 ^ n) :=
  (dyadicCell n p.1, dyadicCell n p.2)

lemma measurable_dyadicSq (n : ℕ) : Measurable (dyadicSq n) :=
  ((measurable_dyadicCell n).comp measurable_fst).prodMk ((measurable_dyadicCell n).comp measurable_snd)

/-- Next `r` binary digits inside the depth-`n` cell. -/
def dyadicSubDigits (n r : ℕ) (x : ℝ) : Fin (2 ^ r) :=
  dyadicCell r (dyadicRescale n x)

lemma measurable_dyadicSubDigits (n r : ℕ) : Measurable (dyadicSubDigits n r) :=
  (measurable_dyadicCell r).comp (measurable_dyadicRescale n)

/-- Canonical bijection `Fin (2 ^ n) × Fin (2 ^ r) ≃ Fin (2 ^ (n + r))` (`(c, d) ↦ c * 2^r + d`). -/
def dyadicCellAddEquiv (n r : ℕ) : Fin (2 ^ n) × Fin (2 ^ r) ≃ Fin (2 ^ (n + r)) where
  toFun p := ⟨p.1.val * 2 ^ r + p.2.val, by
    rw [pow_add]
    have h1 : p.1.val + 1 ≤ 2 ^ n := p.1.isLt
    have h2 : p.2.val < 2 ^ r := p.2.isLt
    have h3 : (p.1.val + 1) * 2 ^ r ≤ 2 ^ n * 2 ^ r := Nat.mul_le_mul_right _ h1
    linarith⟩
  invFun k := (⟨k.val / 2 ^ r, by
    have hk : k.val < 2 ^ n * 2 ^ r := (pow_add 2 n r) ▸ k.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
    ⟨k.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (Nat.two_pow_pos r),
        Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod k.val (2 ^ r)

lemma dyadicCell_add_eq {n r : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dyadicCellAddEquiv n r (dyadicCell n x, dyadicSubDigits n r x) = dyadicCell (n + r) x := by
  ext
  simp only [dyadicCellAddEquiv, Equiv.coe_fn_mk, dyadicSubDigits, dyadicRescale, dyadicCell]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hpow_n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpow_r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hpow_nr : 1 ≤ 2 ^ (n + r) := Nat.one_le_two_pow
  by_cases hx1 : x = 1
  · subst hx1
    have hfl : ∀ k : ℕ, Int.toNat ⌊(2 : ℝ) ^ k * 1⌋ = 2 ^ k := fun k => by
      rw [mul_one, show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by push_cast; rfl, Int.floor_natCast, Int.toNat_natCast]
    rw [hfl n, hfl (n + r), min_eq_left (by omega : 2 ^ n - 1 ≤ 2 ^ n),
      min_eq_left (by omega : 2 ^ (n + r) - 1 ≤ 2 ^ (n + r))]
    have hsub : (2 : ℝ) ^ n * 1 - ((2 ^ n - 1 : ℕ) : ℝ) = 1 := by
      rw [mul_one, Nat.cast_sub hpow_n]; push_cast; ring
    rw [hsub, hfl r, min_eq_left (by omega : 2 ^ r - 1 ≤ 2 ^ r), pow_add]
    have h1 : 1 ≤ 2 ^ n * 2 ^ r := Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos r)
    zify [hpow_n, hpow_r, h1]; ring
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hlt_k : ∀ k : ℕ, Int.toNat ⌊(2 : ℝ) ^ k * x⌋ ≤ 2 ^ k - 1 := fun k => by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h1 : (2 : ℝ) ^ k * x < ((2 ^ k : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ k * x < (2 : ℝ) ^ k * 1 := mul_lt_mul_of_pos_left hx_lt hpos
          _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
      have h2 : ⌊(2 : ℝ) ^ k * x⌋ < (2 ^ k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h1)
      have h3 : 0 ≤ ⌊(2 : ℝ) ^ k * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hpos.le hx.1)
      have h4 : (Int.toNat ⌊(2 : ℝ) ^ k * x⌋ : ℤ) = ⌊(2 : ℝ) ^ k * x⌋ := Int.toNat_of_nonneg h3
      have h5 : Int.toNat ⌊(2 : ℝ) ^ k * x⌋ < 2 ^ k := by exact_mod_cast (h4.symm ▸ h2)
      omega
    have h3n : 0 ≤ ⌊(2 : ℝ) ^ n * x⌋ := Int.floor_nonneg.mpr (mul_nonneg h2n.le hx.1)
    set k_n := Int.toNat ⌊(2 : ℝ) ^ n * x⌋
    have hres_lt : (2 : ℝ) ^ n * x - (k_n : ℝ) < 1 := by
      have hcast : (k_n : ℝ) = (⌊(2 : ℝ) ^ n * x⌋ : ℝ) := by dsimp only [k_n]; exact_mod_cast Int.toNat_of_nonneg h3n
      rw [hcast]; linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * x)]
    have hres_nn : 0 ≤ (2 : ℝ) ^ n * x - (k_n : ℝ) := by
      have hcast : (k_n : ℝ) = (⌊(2 : ℝ) ^ n * x⌋ : ℝ) := by dsimp only [k_n]; exact_mod_cast Int.toNat_of_nonneg h3n
      rw [hcast]; linarith [Int.floor_le ((2 : ℝ) ^ n * x)]
    have hlt_r : Int.toNat ⌊(2 : ℝ) ^ r * ((2 : ℝ) ^ n * x - (k_n : ℝ))⌋ ≤ 2 ^ r - 1 := by
      have h1 : (2 : ℝ) ^ r * ((2 : ℝ) ^ n * x - (k_n : ℝ)) < ((2 ^ r : ℕ) : ℝ) := by
        calc _ < (2 : ℝ) ^ r * 1 := mul_lt_mul_of_pos_left hres_lt h2r
          _ = ((2 ^ r : ℕ) : ℝ) := by push_cast; ring
      have h2 : ⌊(2 : ℝ) ^ r * ((2 : ℝ) ^ n * x - (k_n : ℝ))⌋ < (2 ^ r : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast h1)
      have h3 : 0 ≤ ⌊(2 : ℝ) ^ r * ((2 : ℝ) ^ n * x - (k_n : ℝ))⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg h2r.le hres_nn)
      have h4 : (Int.toNat ⌊(2 : ℝ) ^ r * ((2 : ℝ) ^ n * x - (k_n : ℝ))⌋ : ℤ) =
          ⌊(2 : ℝ) ^ r * ((2 : ℝ) ^ n * x - (k_n : ℝ))⌋ := Int.toNat_of_nonneg h3
      have h5 : Int.toNat ⌊(2 : ℝ) ^ r * ((2 : ℝ) ^ n * x - (k_n : ℝ))⌋ < 2 ^ r := by exact_mod_cast (h4.symm ▸ h2)
      omega
    rw [min_eq_right (hlt_k n), min_eq_right (hlt_k (n + r)), min_eq_right hlt_r]
    have hrew : (2 : ℝ) ^ r * ((2 : ℝ) ^ n * x - (k_n : ℝ)) = (2 : ℝ) ^ (n + r) * x - ((k_n * 2 ^ r : ℕ) : ℝ) := by
      rw [pow_add]; push_cast; ring
    rw [hrew, Int.floor_sub_natCast]
    have hfl_ge : ((k_n * 2 ^ r : ℕ) : ℤ) ≤ ⌊(2 : ℝ) ^ (n + r) * x⌋ := by
      rw [Int.le_floor]
      have h1 : (k_n : ℝ) ≤ (2 : ℝ) ^ n * x := by linarith
      have h2 : ((k_n * 2 ^ r : ℕ) : ℝ) = (k_n : ℝ) * (2 : ℝ) ^ r := by push_cast; rfl
      rw [Int.cast_natCast, h2, pow_add]; nlinarith
    have hfl_eq : Int.toNat (⌊(2 : ℝ) ^ (n + r) * x⌋ - ((k_n * 2 ^ r : ℕ) : ℤ)) =
        Int.toNat ⌊(2 : ℝ) ^ (n + r) * x⌋ - k_n * 2 ^ r := by omega
    rw [hfl_eq]
    have hle_nat : k_n * 2 ^ r ≤ Int.toNat ⌊(2 : ℝ) ^ (n + r) * x⌋ := by omega
    exact Nat.add_sub_of_le hle_nat

/-! ### 2. `finEnt` properties, conditional entropy, and Fano inequality -/

lemma finEnt_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (ν : Measure α) (e : α ≃ β) :
    finEnt (ν.map e) = finEnt ν := by
  unfold finEnt
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  have h1 : (ν.map e) {b} = ν {e.symm b} := by
    rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton b)]
    congr 1; ext a; simp [Equiv.eq_symm_apply]
  rw [h1]

/-- Finite-alphabet uniform deficiency equals `finKL` against uniform. -/
lemma finEnt_deficiency_eq_finKL {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    Real.log (Fintype.card α : ℝ) - finEnt ν =
      finKL (fun a => (ν {a}).toReal) (fun _ => (Fintype.card α : ℝ)⁻¹) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum1 : ∑ a : α, (ν {a}).toReal = 1 := by
    have h1 : ∑ a : α, ν {a} = 1 := by
      rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun a _ => measurableSet_singleton a)]
      have hu : (⋃ a ∈ (Finset.univ : Finset α), ({a} : Set α)) = univ := by ext x; simp
      rw [hu, measure_univ]
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
  unfold finEnt finKL
  have hterm : ∀ a : α, (ν {a}).toReal * Real.log ((ν {a}).toReal / (Fintype.card α : ℝ)⁻¹) =
      (ν {a}).toReal * Real.log (Fintype.card α : ℝ) - (-(ν {a}).toReal * Real.log (ν {a}).toReal) := fun a => by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ν {a})) with h0 | hp
    · simp [← h0]
    · rw [div_inv_eq_mul, Real.log_mul hp.ne' hcard_pos.ne']; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]

lemma finEnt_le_log_card {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    finEnt ν ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum1 : ∑ a : α, (ν {a}).toReal = 1 := by
    have h1 : ∑ a : α, ν {a} = 1 := by
      rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun a _ => measurableSet_singleton a)]
      have hu : (⋃ a ∈ (Finset.univ : Finset α), ({a} : Set α)) = univ := by ext x; simp
      rw [hu, measure_univ]
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
  have hkl_nn := finKL_nonneg (fun a => (ν {a}).toReal) (fun _ => (Fintype.card α : ℝ)⁻¹)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => inv_pos.mpr hcard_pos) hsum1
    (by simp [hcard_pos.ne'])
  rw [← finEnt_deficiency_eq_finKL] at hkl_nn
  linarith

/-- Conditional finite entropy `H(A | X) = H(A) - I(X; A)` for any measurable space `X` and finite `γ`. -/
def condFinEnt {α γ : Type*} [Fintype γ] [MeasurableSpace α] [MeasurableSpace γ]
    (ρ : Measure (α × γ)) : ℝ :=
  finEnt ρ.snd - (mutInfo ρ).toReal

lemma condFinEnt_nonneg {α γ : Type*} [Fintype γ] [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ] :
    0 ≤ condFinEnt ρ := by
  unfold condFinEnt
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mutInfo_le_finEnt ρ)
  rw [ENNReal.toReal_ofReal (finEnt_nonneg ρ.snd)] at h1
  linarith

lemma condFinEnt_le_finEnt {α γ : Type*} [Fintype γ] [MeasurableSpace α] [MeasurableSpace γ]
    (ρ : Measure (α × γ)) : condFinEnt ρ ≤ finEnt ρ.snd := by
  unfold condFinEnt; linarith [ENNReal.toReal_nonneg (a := mutInfo ρ)]

/-- Data processing for conditional finite entropy: `H(A | X) ≤ H(A | g(X))`. -/
lemma condFinEnt_le_map_fst {α β γ : Type*} [Fintype γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ] {g : α → β} (hg : Measurable g) :
    condFinEnt ρ ≤ condFinEnt (ρ.map (fun p => (g p.1, p.2))) := by
  unfold condFinEnt
  have hmg : Measurable fun p : α × γ => (g p.1, p.2) := (hg.comp measurable_fst).prodMk measurable_snd
  have hsnd : (ρ.map (fun p => (g p.1, p.2))).snd = ρ.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hmg]; rfl
  have hfst : (ρ.map (fun p => (g p.1, p.2))).fst = ρ.fst.map g := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst hmg, Measure.map_map hg measurable_fst]; rfl
  have hprod : (ρ.fst.prod ρ.snd).map (fun p => (g p.1, p.2)) =
      (ρ.map (fun p => (g p.1, p.2))).fst.prod (ρ.map (fun p => (g p.1, p.2))).snd := by
    rw [hsnd, hfst]
    have h1 := Measure.map_prod_map ρ.fst ρ.snd hg measurable_id
    rw [Measure.map_id] at h1
    exact h1.symm
  have hle : mutInfo (ρ.map (fun p => (g p.1, p.2))) ≤ mutInfo ρ := by
    unfold mutInfo; rw [← hprod]
    exact klDiv_map_le ρ (ρ.fst.prod ρ.snd) hmg
  have hne : mutInfo ρ ≠ ⊤ := (lt_of_le_of_lt (mutInfo_le_finEnt ρ) ENNReal.ofReal_lt_top).ne
  rw [hsnd]
  linarith [ENNReal.toReal_mono hne hle]

/-- Explicit discrete formula: for finite `α, γ`, `condFinEnt ρ = ∑_x P(X=x) H(A | X=x)`. -/
lemma condFinEnt_eq_sum_condAtom {α γ : Type*} [Fintype α] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass γ]
    (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ] :
    condFinEnt ρ = ∑ x : α, (ρ.fst {x}).toReal * finEnt (condAtom (measSwap ρ) x) := by
  classical
  have _hCA_all : ∀ x : α, IsProbabilityMeasure (condAtom (measSwap ρ) x) :=
    isProbabilityMeasure_condAtom (measSwap ρ)
  have h1 := klDiv_condAtom_sum (measSwap ρ) ρ.snd
  rw [fst_measSwap, snd_measSwap, klDiv_self, zero_add, mutInfo_measSwap] at h1
  have hmut_ne : mutInfo ρ ≠ ⊤ := (lt_of_le_of_lt (mutInfo_le_finEnt ρ) ENNReal.ofReal_lt_top).ne
  have hterm_kl : ∀ x : α, ρ.fst {x} ≠ 0 →
      (InformationTheory.klDiv (condAtom (measSwap ρ) x) ρ.snd).toReal =
        ∑ a : γ, (condAtom (measSwap ρ) x {a}).toReal *
          Real.log ((condAtom (measSwap ρ) x {a}).toReal / (ρ.snd {a}).toReal) := by
    intro x hx
    have hfin_term : InformationTheory.klDiv (condAtom (measSwap ρ) x) ρ.snd ≠ ⊤ := by
      intro htop
      have hbad : ρ.fst {x} * InformationTheory.klDiv (condAtom (measSwap ρ) x) ρ.snd = ⊤ := by
        rw [htop, ENNReal.mul_top hx]
      have hle : ρ.fst {x} * InformationTheory.klDiv (condAtom (measSwap ρ) x) ρ.snd ≤ mutInfo ρ := by
        rw [← h1]
        exact Finset.single_le_sum
          (f := fun y => ρ.fst {y} * InformationTheory.klDiv (condAtom (measSwap ρ) y) ρ.snd)
          (fun _ _ => zero_le) (Finset.mem_univ x)
      exact hmut_ne (top_le_iff.mp (hbad ▸ hle))
    obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin_term
    rw [toReal_klDiv hac hint]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    have hsum_int : ∫ a, llr (condAtom (measSwap ρ) x) ρ.snd a ∂(condAtom (measSwap ρ) x) =
        ∑ a : γ, (condAtom (measSwap ρ) x {a}).toReal * llr (condAtom (measSwap ρ) x) ρ.snd a := by
      have hdecomp : condAtom (measSwap ρ) x =
          ∑ a : γ, (condAtom (measSwap ρ) x {a}) • Measure.dirac a := by
        ext s hs
        simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hs]
        have hsum : condAtom (measSwap ρ) x s =
            ∑ a ∈ Finset.univ.filter (· ∈ s), condAtom (measSwap ρ) x {a} := by
          rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
            (fun a _ => measurableSet_singleton a)]
          congr 1; ext y; simp
        rw [hsum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
      have hsum_int : ∀ (f : γ → ℝ), ∫ a, f a ∂(condAtom (measSwap ρ) x) =
          ∑ a : γ, (condAtom (measSwap ρ) x {a}).toReal * f a := fun f => by
        conv_lhs => rw [hdecomp]
        rw [integral_finsetSum_measure (fun a _ => by
          have hd : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
          exact Integrable.smul_measure hd (measure_ne_top _ _))]
        refine Finset.sum_congr rfl fun a _ => by rw [integral_smul_measure, integral_dirac, smul_eq_mul]
      exact hsum_int (llr (condAtom (measSwap ρ) x) ρ.snd)
    rw [hsum_int]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha0 : condAtom (measSwap ρ) x {a} = 0
    · simp [ha0]
    · have hρa : ρ.snd {a} ≠ 0 := fun h0 => ha0 (hac h0)
      have hrn_a : (condAtom (measSwap ρ) x).rnDeriv ρ.snd a = condAtom (measSwap ρ) x {a} / ρ.snd {a} := by
        have hset := Measure.setLIntegral_rnDeriv hac {a}
        rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at hset
        rw [ENNReal.eq_div_iff hρa (measure_ne_top _ _)]; simpa [mul_comm] using hset
      rw [llr, hrn_a, ENNReal.toReal_div]
  have hmut_real : (mutInfo ρ).toReal =
      ∑ x : α, (ρ.fst {x}).toReal * (InformationTheory.klDiv (condAtom (measSwap ρ) x) ρ.snd).toReal := by
    rw [← h1, ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top hmut_ne (by
      rw [← h1]; exact Finset.single_le_sum
        (f := fun y => ρ.fst {y} * InformationTheory.klDiv (condAtom (measSwap ρ) y) ρ.snd)
        (fun _ _ => zero_le) (Finset.mem_univ x)))]
    refine Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul
  have hmarg : ∀ a : γ, ∑ x : α, (ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {a}).toReal = (ρ.snd {a}).toReal := by
    intro a
    have hsum_enn : ∑ x : α, ρ.fst {x} * condAtom (measSwap ρ) x {a} = ρ.snd {a} := by
      have hterm : ∀ x : α, ρ.fst {x} * condAtom (measSwap ρ) x {a} = ρ ({x} ×ˢ {a}) := fun x => by
        unfold condAtom
        rw [snd_measSwap]
        split_ifs with h0
        · rw [h0, zero_mul]
          exact (measure_mono_null (s := {x} ×ˢ {a}) (μ := ρ) (t := Prod.fst ⁻¹' {x}) (fun p hp => hp.1)
            (by rwa [← Measure.fst_apply (measurableSet_singleton x)])).symm
        · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
            Measure.fst_apply (measurableSet_singleton a),
            Measure.restrict_apply (measurable_fst (measurableSet_singleton a)),
            measSwap, Measure.map_apply measurable_swap
              ((measurable_fst (measurableSet_singleton a)).inter (MeasurableSet.univ.prod (measurableSet_singleton x)))]
          congr 1; ext ⟨u, v⟩; simp [and_comm]
      simp_rw [hterm]
      rw [← measure_biUnion_finset (f := fun x : α => ({x} : Set α) ×ˢ ({a} : Set γ)) (fun x _ y _ hxy => Set.disjoint_left.mpr fun p h1 h2 => hxy (h1.1.symm.trans h2.1))
        (fun x _ => (measurableSet_singleton x).prod (measurableSet_singleton a)),
        Measure.snd_apply (measurableSet_singleton a)]
      congr 1; ext ⟨u, v⟩; simp [eq_comm]
    rw [← hsum_enn, ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul.symm
  unfold condFinEnt
  rw [hmut_real]
  have hsum_split : ∑ x : α, (ρ.fst {x}).toReal * (InformationTheory.klDiv (condAtom (measSwap ρ) x) ρ.snd).toReal =
      finEnt ρ.snd - ∑ x : α, (ρ.fst {x}).toReal * finEnt (condAtom (measSwap ρ) x) := by
    have hterm_eq : ∀ x : α,
        (ρ.fst {x}).toReal * (InformationTheory.klDiv (condAtom (measSwap ρ) x) ρ.snd).toReal =
          (∑ a : γ, -(ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {a}).toReal * Real.log (ρ.snd {a}).toReal) -
            (ρ.fst {x}).toReal * finEnt (condAtom (measSwap ρ) x) := fun x => by
      by_cases hx : ρ.fst {x} = 0
      · simp [hx]
      · rw [hterm_kl x hx, Finset.mul_sum]
        unfold finEnt
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha0 : condAtom (measSwap ρ) x {a} = 0
        · simp [ha0]
        · have hρa : (ρ.snd {a}).toReal ≠ 0 := by
            have hle : (ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {a}).toReal ≤ (ρ.snd {a}).toReal := by
              rw [← hmarg a]
              exact Finset.single_le_sum (f := fun y => (ρ.fst {y}).toReal * (condAtom (measSwap ρ) y {a}).toReal)
                (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
            have hpos : 0 < (ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {a}).toReal :=
              mul_pos (ENNReal.toReal_pos hx (measure_ne_top _ _))
                (ENNReal.toReal_pos ha0 (measure_ne_top _ _))
            linarith
          have hca_ne : (condAtom (measSwap ρ) x {a}).toReal ≠ 0 :=
            (ENNReal.toReal_pos ha0 (measure_ne_top _ _)).ne'
          rw [Real.log_div hca_ne hρa]; ring
    simp_rw [hterm_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    unfold finEnt
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfact : ∑ x : α, -(ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {a}).toReal * Real.log (ρ.snd {a}).toReal =
        -(∑ x : α, (ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {a}).toReal) * Real.log (ρ.snd {a}).toReal := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfact, hmarg a]
  linarith

/-- Binary entropy `h₂(e) = -e log e - (1 - e) log (1 - e)`. -/
def binEnt (e : ℝ) : ℝ :=
  -e * Real.log e - (1 - e) * Real.log (1 - e)

lemma binEnt_nonneg {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ binEnt e := by
  unfold binEnt
  have h1 : 0 ≤ -e * Real.log e := by
    rcases eq_or_lt_of_le he0 with rfl | hp; simp
    nlinarith [Real.log_nonpos hp.le he1]
  have h2 : 0 ≤ -(1 - e) * Real.log (1 - e) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr he1) with h0 | hp
    · rw [← h0]; simp
    · nlinarith [Real.log_nonpos hp.le (by linarith)]
  linarith

/-- **Fano / predictor conditional entropy inequality (`R13` L85)**:
If a measurable predictor `f : α → γ` has error probability `e = P(f X ≠ A)`, then
`H(A | X) ≤ h₂(e) + e * log |γ|`. -/
lemma condFinEnt_le_fano {α γ : Type*} [Fintype γ] [Nonempty γ] [DecidableEq γ]
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ] {f : α → γ} (hf : Measurable f) :
    let e : ℝ := (ρ { p | f p.1 ≠ p.2 }).toReal
    condFinEnt ρ ≤ binEnt e + e * Real.log (Fintype.card γ : ℝ) := by
  intro e
  have hmf : Measurable fun p : α × γ => (f p.1, p.2) := (hf.comp measurable_fst).prodMk measurable_snd
  have hdp := condFinEnt_le_map_fst ρ hf
  let ρf : Measure (γ × γ) := ρ.map (fun p => (f p.1, p.2))
  have _hρfP : IsProbabilityMeasure ρf :=
    ⟨by rw [Measure.map_apply hmf MeasurableSet.univ]; exact measure_univ⟩
  have _hCA_all : ∀ x : γ, IsProbabilityMeasure (condAtom (measSwap ρf) x) :=
    isProbabilityMeasure_condAtom (measSwap ρf)
  refine hdp.trans ?_
  rw [condFinEnt_eq_sum_condAtom ρf]
  have hsplit_x : ∀ x : γ,
      let ex : ℝ := 1 - (condAtom (measSwap ρf) x {x}).toReal
      finEnt (condAtom (measSwap ρf) x) ≤ binEnt ex + ex * Real.log (Fintype.card γ : ℝ) := fun x => by
    intro ex
    set px := (condAtom (measSwap ρf) x {x}).toReal
    have hsum_all : ∑ a : γ, (condAtom (measSwap ρf) x {a}).toReal = 1 := by
      have h1 : ∑ a : γ, condAtom (measSwap ρf) x {a} = 1 := by
        rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
          (fun a _ => measurableSet_singleton a)]
        have hu : (⋃ a ∈ (Finset.univ : Finset γ), ({a} : Set γ)) = univ := by ext y; simp
        rw [hu, measure_univ]
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
    have hsum_ne : ∑ a ∈ Finset.univ.erase x, (condAtom (measSwap ρf) x {a}).toReal = ex := by
      have h1 := Finset.add_sum_erase Finset.univ (fun a => (condAtom (measSwap ρf) x {a}).toReal) (Finset.mem_univ x)
      linarith
    have hfin_split : finEnt (condAtom (measSwap ρf) x) =
        -px * Real.log px + ∑ a ∈ Finset.univ.erase x,
          -(condAtom (measSwap ρf) x {a}).toReal * Real.log (condAtom (measSwap ρf) x {a}).toReal := by
      unfold finEnt
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)).symm
    rw [hfin_split]
    have hex_nn : 0 ≤ ex := by
      have hle : px ≤ 1 := by simpa [px] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := condAtom (measSwap ρf) x) (s := {x}))
      linarith
    rcases eq_or_lt_of_le hex_nn with hex0 | hex_pos
    · have hzero : ∀ a ∈ Finset.univ.erase x, (condAtom (measSwap ρf) x {a}).toReal = 0 := fun a ha => by
        have hle := Finset.single_le_sum (f := fun b => (condAtom (measSwap ρf) x {b}).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) ha
        linarith [ENNReal.toReal_nonneg (a := condAtom (measSwap ρf) x {a})]
      have hsum0 : ∑ a ∈ Finset.univ.erase x,
          -(condAtom (measSwap ρf) x {a}).toReal * Real.log (condAtom (measSwap ρf) x {a}).toReal = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hzero a ha]; simp
      rw [hsum0, add_zero, ← hex0]; unfold binEnt; simp [show px = 1 by linarith]
    · have hcard_pos : (0 : ℝ) < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hls := finset_log_sum_ineq (Finset.univ.erase x)
        (fun a => (condAtom (measSwap ρf) x {a}).toReal) (fun _ => (1 : ℝ))
        (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => zero_lt_one)
      rw [hsum_ne, Finset.sum_const, nsmul_eq_mul, mul_one] at hls
      have hcard_le : ((Finset.univ.erase x).card : ℝ) ≤ (Fintype.card γ : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset x Finset.univ))
      have hcard_er_pos : (0 : ℝ) < ((Finset.univ.erase x).card : ℝ) := by
        by_contra h0; push Not at h0
        have hemp : Finset.univ.erase x = ∅ := Finset.card_eq_zero.mp (by
          have : (Finset.univ.erase x).card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
          exact this)
        rw [hemp, Finset.sum_empty] at hsum_ne; linarith
      have hdiv_ge : ex * Real.log (ex / (Fintype.card γ : ℝ)) ≤ ex * Real.log (ex / ((Finset.univ.erase x).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hex_pos hcard_pos)
          (div_le_div_of_nonneg_left hex_pos.le hcard_er_pos hcard_le)) hex_pos.le
      have hneg : ∑ a ∈ Finset.univ.erase x,
            -(condAtom (measSwap ρf) x {a}).toReal * Real.log (condAtom (measSwap ρf) x {a}).toReal =
          -(∑ a ∈ Finset.univ.erase x, (condAtom (measSwap ρf) x {a}).toReal * Real.log ((condAtom (measSwap ρf) x {a}).toReal / 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by rw [div_one]; ring
      rw [Real.log_div hex_pos.ne' hcard_pos.ne'] at hdiv_ge
      rw [hneg]
      unfold binEnt
      have h1sub : 1 - ex = px := by dsimp [ex]; ring
      rw [h1sub]; linarith
  have he_eq : ∑ x : γ, (ρf.fst {x}).toReal * (1 - (condAtom (measSwap ρf) x {x}).toReal) = e := by
    have hdiag : ∑ x : γ, (ρf.fst {x}).toReal * (condAtom (measSwap ρf) x {x}).toReal =
        (ρ { p | f p.1 = p.2 }).toReal := by
      have hsum_enn : ∑ x : γ, ρf.fst {x} * condAtom (measSwap ρf) x {x} = ρ { p | f p.1 = p.2 } := by
        have hterm : ∀ x : γ, ρf.fst {x} * condAtom (measSwap ρf) x {x} = ρf ({x} ×ˢ {x}) := fun x => by
          unfold condAtom; rw [snd_measSwap]; split_ifs with h0
          · rw [h0, zero_mul]
            exact (measure_mono_null (s := {x} ×ˢ {x}) (μ := ρf) (t := Prod.fst ⁻¹' {x}) (fun p hp => hp.1)
              (by rwa [← Measure.fst_apply (measurableSet_singleton x)])).symm
          · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
              ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
              Measure.fst_apply (measurableSet_singleton x),
              Measure.restrict_apply (measurable_fst (measurableSet_singleton x)),
              measSwap, Measure.map_apply measurable_swap
                ((measurable_fst (measurableSet_singleton x)).inter (MeasurableSet.univ.prod (measurableSet_singleton x)))]
            congr 1; ext ⟨u, v⟩; simp [and_comm]
        simp_rw [hterm]
        rw [← measure_biUnion_finset (f := fun x : γ => ({x} : Set γ) ×ˢ ({x} : Set γ)) (fun x _ y _ hxy => Set.disjoint_left.mpr fun p h1 h2 => hxy (h1.1.symm.trans h2.1))
          (fun x _ => (measurableSet_singleton x).prod (measurableSet_singleton x))]
        dsimp only [ρf]
        rw [Measure.map_apply hmf
          (Finset.measurableSet_biUnion _ fun x _ => (measurableSet_singleton x).prod (measurableSet_singleton x))]
        congr 1; ext ⟨u, v⟩; simp [eq_comm]
      rw [← hsum_enn, ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
      refine Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul.symm
    have hsum1 : ∑ x : γ, (ρf.fst {x}).toReal = 1 := by
      have h1 : ∑ x : γ, ρf.fst {x} = 1 := by
        rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
          (fun a _ => measurableSet_singleton a)]
        have hu : (⋃ a ∈ (Finset.univ : Finset γ), ({a} : Set γ)) = univ := by ext y; simp
        rw [hu, measure_univ]
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
    have hcompl : (ρ { p | f p.1 = p.2 }).toReal + e = 1 := by
      have hm_eq : MeasurableSet { p : α × γ | f p.1 = p.2 } :=
        measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
      have hadd : ρ { p | f p.1 = p.2 } + ρ { p | f p.1 ≠ p.2 } = 1 := by
        have hdisj : Disjoint { p : α × γ | f p.1 = p.2 } { p : α × γ | f p.1 ≠ p.2 } :=
          Set.disjoint_left.mpr fun p h1 h2 => h2 h1
        rw [← measure_union hdisj hm_eq.compl]
        have hu : { p : α × γ | f p.1 = p.2 } ∪ { p | f p.1 ≠ p.2 } = univ := by
          ext p; simp [em]
        rw [hu, measure_univ]
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd, ENNReal.toReal_one]
    calc ∑ x : γ, (ρf.fst {x}).toReal * (1 - (condAtom (measSwap ρf) x {x}).toReal)
        = (∑ x : γ, (ρf.fst {x}).toReal) - ∑ x : γ, (ρf.fst {x}).toReal * (condAtom (measSwap ρf) x {x}).toReal := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = 1 - (ρ { p | f p.1 = p.2 }).toReal := by rw [hsum1, hdiag]
      _ = e := by linarith
  have hsum_bin : ∑ x : γ, (ρf.fst {x}).toReal * binEnt (1 - (condAtom (measSwap ρf) x {x}).toReal) ≤ binEnt e := by
    let w : γ → ℝ := fun x => (ρf.fst {x}).toReal
    let ex : γ → ℝ := fun x => 1 - (condAtom (measSwap ρf) x {x}).toReal
    have hw_nn : ∀ x : γ, 0 ≤ w x := fun _ => ENNReal.toReal_nonneg
    have hsum_w : ∑ x : γ, w x = 1 := by
      have h1 : ∑ x : γ, ρf.fst {x} = 1 := by
        rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
          (fun a _ => measurableSet_singleton a)]
        have hu : (⋃ a ∈ (Finset.univ : Finset γ), ({a} : Set γ)) = univ := by ext y; simp
        rw [hu, measure_univ]
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
    have hlog_conc : ∀ (t : γ → ℝ), (∀ x, 0 ≤ t x) →
        ∑ x : γ, w x * (-t x * Real.log (t x)) ≤ -(∑ x : γ, w x * t x) * Real.log (∑ x : γ, w x * t x) := by
      intro t ht
      let S := Finset.univ.filter (fun x : γ => 0 < w x)
      have hsum_wS : ∑ x ∈ S, w x = 1 := by
        rw [← hsum_w]; refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
        rw [Finset.mem_filter] at hx; push Not at hx; exact le_antisymm (hx (Finset.mem_univ x)) (hw_nn x)
      have hsum_wtS : ∑ x ∈ S, w x * t x = ∑ x : γ, w x * t x := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
        rw [Finset.mem_filter] at hx; push Not at hx
        rw [le_antisymm (hx (Finset.mem_univ x)) (hw_nn x), zero_mul]
      have hls := finset_log_sum_ineq S (fun x => w x * t x) w
        (fun x _ => mul_nonneg (hw_nn x) (ht x)) (fun x hx => (Finset.mem_filter.mp hx).2)
      rw [hsum_wS, div_one, hsum_wtS] at hls
      have hrew : ∑ x : γ, w x * (-t x * Real.log (t x)) =
          -(∑ x ∈ S, (w x * t x) * Real.log (w x * t x / w x)) := by
        have hsub : ∑ x ∈ S, (w x * t x) * Real.log (w x * t x / w x) =
            ∑ x ∈ S, w x * (t x * Real.log (t x)) :=
          Finset.sum_congr rfl fun x hx => by
            have hwx := (Finset.mem_filter.mp hx).2
            rw [mul_div_cancel_left₀ _ hwx.ne']; ring
        rw [hsub, ← Finset.sum_neg_distrib]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_) |>.trans ?_
        · rw [Finset.mem_filter] at hx; push Not at hx
          rw [le_antisymm (hx (Finset.mem_univ x)) (hw_nn x)]; simp
        · refine Finset.sum_congr rfl fun x _ => by ring
      rw [hrew]; linarith
    have h1 := hlog_conc ex (fun x => by
      have hle : (condAtom (measSwap ρf) x {x}).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := condAtom (measSwap ρf) x) (s := {x}))
      linarith)
    have h2 := hlog_conc (fun x => 1 - ex x) (fun x => by dsimp [ex]; ring_nf; exact ENNReal.toReal_nonneg)
    have hsum_1ex : ∑ x : γ, w x * (1 - ex x) = 1 - e := by
      have : ∑ x : γ, w x * (1 - ex x) = (∑ x : γ, w x) - ∑ x : γ, w x * ex x := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, hsum_w, he_eq]
    rw [he_eq] at h1
    rw [hsum_1ex] at h2
    have hcomb : ∑ x : γ, w x * binEnt (ex x) =
        (∑ x : γ, w x * (-ex x * Real.log (ex x))) + ∑ x : γ, w x * (-(1 - ex x) * Real.log (1 - ex x)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by unfold binEnt; ring
    rw [hcomb]; unfold binEnt; linarith
  calc ∑ x : γ, (ρf.fst {x}).toReal * finEnt (condAtom (measSwap ρf) x)
      ≤ ∑ x : γ, (ρf.fst {x}).toReal * (binEnt (1 - (condAtom (measSwap ρf) x {x}).toReal) +
          (1 - (condAtom (measSwap ρf) x {x}).toReal) * Real.log (Fintype.card γ : ℝ)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsplit_x x) ENNReal.toReal_nonneg
    _ = (∑ x : γ, (ρf.fst {x}).toReal * binEnt (1 - (condAtom (measSwap ρf) x {x}).toReal)) +
        (∑ x : γ, (ρf.fst {x}).toReal * (1 - (condAtom (measSwap ρf) x {x}).toReal)) * Real.log (Fintype.card γ : ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ binEnt e + e * Real.log (Fintype.card γ : ℝ) := by rw [he_eq]; linarith

end

end SmallParameterStandardMap.TwoPeak.R18
