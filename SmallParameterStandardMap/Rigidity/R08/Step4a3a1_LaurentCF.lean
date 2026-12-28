module

public import SmallParameterStandardMap.Rigidity.R08.Step4a1_CyclicJetScalar
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4a3a1, `≤ 600` lines): Laurent Order Helpers & Continued-Fraction Series

1. `HasOrderGe` API for formal Laurent series `F⸨X⸩` (products, inverses, leading/subleading
   coefficients, minimum-order extraction).
2. `exists_continued_fraction_series`: solves `r_i * (M_i - r_{π i}) = 1` in `F⸨X⸩` with
   `r_i = α_i⁻¹ X - 2 α_i⁻² X² + O(X³)` for any permutation `π : Equiv.Perm (Fin n)` and
   `M_i = α_i X⁻¹ + 2 + O(X)`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open HahnSeries
open scoped BigOperators LaurentSeries

/-! ### 1. Basic Laurent order and coefficient helpers -/

section LaurentOrderHelpers

/-- A Laurent series `f : F⸨X⸩` has valuation/order `≥ k` if all coefficients below `k` vanish. -/
def HasOrderGe {F : Type*} [Field F] (f : F⸨X⸩) (k : ℤ) : Prop :=
  ∀ d : ℤ, d < k → f.coeff d = 0

lemma hasOrderGe_mono {F : Type*} [Field F] {f : F⸨X⸩} {k₁ k₂ : ℤ}
    (h : HasOrderGe f k₂) (hle : k₁ ≤ k₂) : HasOrderGe f k₁ :=
  fun d hd => h d (lt_of_lt_of_le hd hle)

lemma hasOrderGe_zero {F : Type*} [Field F] (k : ℤ) : HasOrderGe (0 : F⸨X⸩) k :=
  fun _ _ => by simp

lemma hasOrderGe_add {F : Type*} [Field F] {f g : F⸨X⸩} {k : ℤ}
    (hf : HasOrderGe f k) (hg : HasOrderGe g k) : HasOrderGe (f + g) k :=
  fun d hd => by simp [hf d hd, hg d hd]

lemma hasOrderGe_sub {F : Type*} [Field F] {f g : F⸨X⸩} {k : ℤ}
    (hf : HasOrderGe f k) (hg : HasOrderGe g k) : HasOrderGe (f - g) k :=
  fun d hd => by simp [hf d hd, hg d hd]

lemma hasOrderGe_neg {F : Type*} [Field F] {f : F⸨X⸩} {k : ℤ}
    (hf : HasOrderGe f k) : HasOrderGe (-f) k :=
  fun d hd => by simp [hf d hd]

lemma hasOrderGe_C {F : Type*} [Field F] (c : F) : HasOrderGe (HahnSeries.C c : F⸨X⸩) 0 :=
  fun d hd => by simp [HahnSeries.C_apply, ne_of_lt hd]

lemma hasOrderGe_one {F : Type*} [Field F] : HasOrderGe (1 : F⸨X⸩) 0 :=
  fun d hd => by simp [HahnSeries.coeff_one, ne_of_lt hd]

lemma hasOrderGe_ofPowerSeries {F : Type*} [Field F] (p : PowerSeries F) :
    HasOrderGe (p : F⸨X⸩) 0 := fun d hd => by
  rw [PowerSeries.coeff_coe, ite_eq_left hd]

lemma laurent_coeff_mul_eq_sum {F : Type*} [Field F] {f g : F⸨X⸩} {a b : ℤ}
    (hf : HasOrderGe f a) (hg : HasOrderGe g b) (d : ℤ) :
    (f * g).coeff d =
      ∑ k ∈ Finset.Icc a (d - b), f.coeff k * g.coeff (d - k) := by
  rw [HahnSeries.coeff_mul]
  rw [Finset.sum_subset (s₂ := (Finset.Icc a (d - b)).image (fun k => (k, d - k)))]
  · rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
  · intro p hp
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, Finset.mem_image,
      Finset.mem_Icc] at hp ⊢
    refine ⟨p.1, ⟨?_, ?_⟩, Prod.ext rfl (by omega)⟩
    · by_contra hlt; push Not at hlt; exact hp.1 (hf p.1 hlt)
    · by_contra hlt; push Not at hlt; exact hp.2.1 (hg p.2 (by omega))
  · intro p hp hnot
    simp only [Finset.mem_image, Finset.mem_Icc] at hp
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hnot
    rcases hp with ⟨k, _, rfl⟩
    by_cases h1 : f.coeff k = 0
    · simp [h1]
    · by_cases h2 : g.coeff (d - k) = 0
      · simp [h2]
      · exfalso; exact hnot ⟨h1, h2, by omega⟩

lemma hasOrderGe_mul {F : Type*} [Field F] {f g : F⸨X⸩} {a b : ℤ}
    (hf : HasOrderGe f a) (hg : HasOrderGe g b) : HasOrderGe (f * g) (a + b) := by
  intro d hd
  rw [laurent_coeff_mul_eq_sum hf hg]
  have hempty : Finset.Icc a (d - b) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.sum_empty]

lemma laurent_coeff_mul_leading {F : Type*} [Field F] {f g : F⸨X⸩} {a b : ℤ}
    (hf : HasOrderGe f a) (hg : HasOrderGe g b) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [laurent_coeff_mul_eq_sum hf hg, show a + b - b = a by omega, Finset.Icc_self,
    Finset.sum_singleton, show a + b - a = b by omega]

lemma laurent_coeff_mul_subleading {F : Type*} [Field F] {f g : F⸨X⸩} {a b : ℤ}
    (hf : HasOrderGe f a) (hg : HasOrderGe g b) :
    (f * g).coeff (a + b + 1) = f.coeff a * g.coeff (b + 1) + f.coeff (a + 1) * g.coeff b := by
  rw [laurent_coeff_mul_eq_sum hf hg, show a + b + 1 - b = a + 1 by omega]
  have hIcc : Finset.Icc a (a + 1) = {a, a + 1} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_pair (by omega : a ≠ a + 1)]
  rw [show a + b + 1 - a = b + 1 by omega, show a + b + 1 - (a + 1) = b by omega]

lemma hasOrderGe_finset_prod {ι F : Type*} [Field F] (s : Finset ι)
    (f : ι → F⸨X⸩) (k : ι → ℤ) (hf : ∀ i ∈ s, HasOrderGe (f i) (k i)) :
    HasOrderGe (∏ i ∈ s, f i) (∑ i ∈ s, k i) ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, k i) = ∏ i ∈ s, (f i).coeff (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun d hd => by simp only [Finset.sum_empty] at hd; exact hasOrderGe_one d hd,
      by simp [HahnSeries.coeff_one]⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨hasOrderGe_mul hfa hfs.1, by rw [laurent_coeff_mul_leading hfa hfs.1, hfs.2]⟩

lemma hasOrderGe_ne_zero_of_coeff_ne {F : Type*} [Field F] {f : F⸨X⸩} {k : ℤ}
    (hc : f.coeff k ≠ 0) : f ≠ 0 :=
  fun h => hc (by simp [h])

lemma coeff_order_ne_zero_of_ne_zero {F : Type*} [Field F] {f : F⸨X⸩} (hf : f ≠ 0) :
    f.coeff f.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.mpr hf

/-- If `f` has order `≥ a` and `f.coeff a ≠ 0`, then `f⁻¹` has order `≥ -a` and
`(f⁻¹).coeff (-a) = (f.coeff a)⁻¹`. -/
lemma hasOrderGe_inv {F : Type*} [Field F] {f : F⸨X⸩} {a : ℤ}
    (hf : HasOrderGe f a) (ha : f.coeff a ≠ 0) :
    HasOrderGe f⁻¹ (-a) ∧ f⁻¹.coeff (-a) = (f.coeff a)⁻¹ := by
  have hf0 : f ≠ 0 := hasOrderGe_ne_zero_of_coeff_ne ha
  have hfinv0 : f⁻¹ ≠ 0 := inv_ne_zero hf0
  have hord_f : f.order = a := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero ha
    · by_contra hlt; push Not at hlt
      exact coeff_order_ne_zero_of_ne_zero hf0 (hf f.order hlt)
  have hord_inv : f⁻¹.order = -a := by
    have h1 : (f * f⁻¹).order = f.order + f⁻¹.order :=
      HahnSeries.order_mul hf0 hfinv0
    rw [mul_inv_cancel₀ hf0, HahnSeries.order_one, hord_f] at h1
    omega
  have hge : HasOrderGe f⁻¹ (-a) := fun d hd =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hlead : f⁻¹.coeff (-a) = (f.coeff a)⁻¹ := by
    have h1 := laurent_coeff_mul_leading hf hge
    rw [add_neg_cancel, mul_inv_cancel₀ hf0, HahnSeries.coeff_one, ite_eq_left rfl] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  exact ⟨hge, hlead⟩

/-- If `f` has order `≥ 0`, `f.coeff 0 = 1`, and `f.coeff 1 = 0`, then `f⁻¹` has
`coeff 0 = 1`, `coeff 1 = 0`. -/
lemma hasOrderGe_inv_unit_one_zero {F : Type*} [Field F] {f : F⸨X⸩}
    (hf : HasOrderGe f 0) (h0 : f.coeff 0 = 1) (h1 : f.coeff 1 = 0) :
    HasOrderGe f⁻¹ 0 ∧ f⁻¹.coeff 0 = 1 ∧ f⁻¹.coeff 1 = 0 := by
  have hinv := hasOrderGe_inv hf (by rw [h0]; exact one_ne_zero)
  simp only [neg_zero, h0, inv_one] at hinv
  have hsub := laurent_coeff_mul_subleading hf hinv.1
  rw [mul_inv_cancel₀ (hasOrderGe_ne_zero_of_coeff_ne (by rw [h0]; exact one_ne_zero)),
    zero_add, zero_add, HahnSeries.coeff_one, ite_eq_right (by omega : (1 : ℤ) ≠ 0),
    h0, h1, one_mul, zero_mul, add_zero] at hsub
  exact ⟨hinv.1, hinv.2, hsub.symm⟩

/-- Minimum-order extraction for a finite family of Laurent series not all having order `≥ N`. -/
lemma exists_min_order_lt {n : ℕ} {F : Type*} [Field F] (u : Fin n → F⸨X⸩) (N : ℤ)
    (hnot : ¬ ∀ i : Fin n, HasOrderGe (u i) N) :
    ∃ k : ℤ, k < N ∧ (∀ i : Fin n, HasOrderGe (u i) k) ∧ ∃ i₀ : Fin n, (u i₀).coeff k ≠ 0 := by
  classical
  have hne_any : ∃ i : Fin n, u i ≠ 0 ∧ (u i).order < N := by
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    unfold HasOrderGe at hi; push Not at hi
    obtain ⟨d, hdN, hdc⟩ := hi
    have hui : u i ≠ 0 := hasOrderGe_ne_zero_of_coeff_ne hdc
    exact ⟨i, hui, lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hdc) hdN⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun i => u i ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi, _⟩ := hne_any
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image (fun i => (u i).order) hS_ne
  let k : ℤ := (u i₀).order
  refine ⟨k, ?_, ?_, i₀, coeff_order_ne_zero_of_ne_zero (Finset.mem_filter.mp hi₀S).2⟩
  · obtain ⟨i, hi, hiN⟩ := hne_any
    exact lt_of_le_of_lt (hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) hiN
  · intro i d hd
    by_cases hui : u i = 0
    · simp [hui]
    · have hle : k ≤ (u i).order := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩)
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hd hle)

end LaurentOrderHelpers

/-! ### 2. Formal continued-fraction solutions `r_i * (M_i - r_{π i}) = 1` -/

section ContinuedFractionSeries

/-- Recursive coefficient sequence `c : ℕ → Fin n → F` for `r_i = ∑_{k ≥ 1} c k i X^k` solving
`r_i * (M_i - r_{π i}) = 1` when `M_i = α_i X⁻¹ + 2 + O(X)`. -/
private def cfCoeff {n : ℕ} {F : Type*} [Field F] (π : Equiv.Perm (Fin n))
    (M : Fin n → F⸨X⸩) (α : Fin n → F) : ℕ → Fin n → F
  | 0, _ => 0
  | 1, i => (α i)⁻¹
  | k + 2, i =>
    -(α i)⁻¹ * ∑ a ∈ (Finset.Ico 1 (k + 2)).attach,
      cfCoeff π M α a.1 i * ((M i).coeff (((k + 2 - a.1 : ℕ) : ℤ) - 1) -
        cfCoeff π M α (k + 1 - a.1) (π i))
termination_by k _ => k
decreasing_by
  · exact (Finset.mem_Ico.mp a.2).2
  · have h1 := (Finset.mem_Ico.mp a.2).1; omega

private lemma cfCoeff_succ_succ {n : ℕ} {F : Type*} [Field F] (π : Equiv.Perm (Fin n))
    (M : Fin n → F⸨X⸩) (α : Fin n → F) (k : ℕ) (i : Fin n) :
    cfCoeff π M α (k + 2) i =
      -(α i)⁻¹ * ∑ a ∈ Finset.Ico 1 (k + 2),
        cfCoeff π M α a i * ((M i).coeff (((k + 2 - a : ℕ) : ℤ) - 1) -
          cfCoeff π M α (k + 1 - a) (π i)) := by
  conv_lhs => unfold cfCoeff
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (k + 2)) (fun a =>
    cfCoeff π M α a i * ((M i).coeff (((k + 2 - a : ℕ) : ℤ) - 1) -
      cfCoeff π M α (k + 1 - a) (π i)))

/-- Existence of formal power series `r_i ∈ F⸨X⸩` solving `r_i * (M_i - r_{π i}) = 1` with
`r_i = α_i⁻¹ X - 2 α_i⁻² X² + O(X³)`. -/
theorem exists_continued_fraction_series {n : ℕ} {F : Type*} [Field F]
    (π : Equiv.Perm (Fin n)) (M : Fin n → F⸨X⸩) (α : Fin n → F)
    (hα : ∀ i, α i ≠ 0)
    (hM_ord : ∀ i, HasOrderGe (M i) (-1))
    (hM_m1 : ∀ i, (M i).coeff (-1) = α i)
    (hM_0 : ∀ i, (M i).coeff 0 = 2) :
    ∃ r : Fin n → F⸨X⸩,
      (∀ i, HasOrderGe (r i) 1) ∧
      (∀ i, (r i).coeff 1 = (α i)⁻¹) ∧
      (∀ i, (r i).coeff 2 = -2 * (α i)⁻¹ ^ 2) ∧
      (∀ i, r i * (M i - r (π i)) = 1) := by
  let rPS : Fin n → PowerSeries F := fun i => PowerSeries.mk (fun k => cfCoeff π M α k i)
  let r : Fin n → F⸨X⸩ := fun i => (rPS i : F⸨X⸩)
  have hr_coeff_nat : ∀ i (k : ℕ), (r i).coeff (k : ℤ) = cfCoeff π M α k i := fun i k => by
    simp [r, rPS, PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  have hr_ord0 : ∀ i, HasOrderGe (r i) 0 := fun i => hasOrderGe_ofPowerSeries (rPS i)
  have hr_c0 : ∀ i, (r i).coeff 0 = 0 := fun i => by
    simpa [cfCoeff] using hr_coeff_nat i 0
  have hr_ord1 : ∀ i, HasOrderGe (r i) 1 := fun i d hd => by
    by_cases hd0 : d = 0
    · rw [hd0]; exact hr_c0 i
    · exact hr_ord0 i d (by omega)
  have hr_c1 : ∀ i, (r i).coeff 1 = (α i)⁻¹ := fun i => by
    simpa [cfCoeff] using hr_coeff_nat i 1
  have hr_c2 : ∀ i, (r i).coeff 2 = -2 * (α i)⁻¹ ^ 2 := fun i => by
    have h := hr_coeff_nat i 2
    rw [Nat.cast_ofNat] at h; rw [h, cfCoeff_succ_succ]
    rw [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
    have h1 : cfCoeff π M α 1 i = (α i)⁻¹ := by unfold cfCoeff; rfl
    have h0 : cfCoeff π M α 0 (π i) = 0 := by unfold cfCoeff; rfl
    rw [h1, h0, show (((0 + 2 - 1 : ℕ) : ℤ) - 1) = 0 by omega, hM_0 i, sub_zero]; ring
  refine ⟨r, hr_ord1, hr_c1, hr_c2, fun i => ?_⟩
  ext d
  have hQ_ord : HasOrderGe (M i - r (π i)) (-1) :=
    hasOrderGe_sub (hM_ord i) (hasOrderGe_mono (hr_ord1 (π i)) (by omega))
  by_cases hd_lt : d < 0
  · rw [hasOrderGe_mul (hr_ord1 i) hQ_ord d (by omega), HahnSeries.coeff_one,
      ite_eq_right (ne_of_lt hd_lt)]
  · by_cases hd0 : d = 0
    · subst hd0
      rw [HahnSeries.coeff_one, ite_eq_left rfl]
      have h := laurent_coeff_mul_leading (hr_ord1 i) hQ_ord
      rw [show (1 : ℤ) + (-1 : ℤ) = 0 by omega] at h
      rw [h, hr_c1 i, HahnSeries.coeff_sub, hM_m1 i, hr_ord1 (π i) (-1) (by omega), sub_zero,
        inv_mul_cancel₀ (hα i)]
    · have hd_pos : 0 < d := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = (m + 1 : ℕ) := ⟨(d - 1).toNat, by omega⟩
      rw [HahnSeries.coeff_one, ite_eq_right (by omega : ((m + 1 : ℕ) : ℤ) ≠ 0)]
      rw [laurent_coeff_mul_eq_sum (hr_ord1 i) hQ_ord]
      rw [show ((m + 1 : ℕ) : ℤ) - (-1 : ℤ) = ((m + 2 : ℕ) : ℤ) by omega]
      have hIcc : Finset.Icc (1 : ℤ) ((m + 2 : ℕ) : ℤ) =
          (Finset.Icc 1 (m + 2)).map ⟨Nat.cast, Nat.cast_injective⟩ := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Ico 1 (m + 2)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htop : (r i).coeff ((m + 2 : ℕ) : ℤ) *
          (M i - r (π i)).coeff (((m + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)) =
          cfCoeff π M α (m + 2) i * α i := by
        rw [hr_coeff_nat i (m + 2), show (((m + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)) = -1 by omega,
          HahnSeries.coeff_sub, hM_m1 i, hr_ord1 (π i) (-1) (by omega), sub_zero]
      rw [htop]
      have hrest : ∑ a ∈ Finset.Ico 1 (m + 2),
          (r i).coeff (a : ℤ) * (M i - r (π i)).coeff (((m + 1 : ℕ) : ℤ) - (a : ℤ)) =
          ∑ a ∈ Finset.Ico 1 (m + 2),
            cfCoeff π M α a i * ((M i).coeff (((m + 2 - a : ℕ) : ℤ) - 1) -
              cfCoeff π M α (m + 1 - a) (π i)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha1 := (Finset.mem_Ico.mp ha).1
        have ha2 := (Finset.mem_Ico.mp ha).2
        rw [hr_coeff_nat i a, HahnSeries.coeff_sub,
          show (((m + 1 : ℕ) : ℤ) - (a : ℤ)) = (((m + 2 - a : ℕ) : ℤ) - 1) by omega]
        congr 2
        rw [show (((m + 2 - a : ℕ) : ℤ) - 1) = ((m + 1 - a : ℕ) : ℤ) by omega, hr_coeff_nat (π i)]
      rw [hrest, cfCoeff_succ_succ]
      have hαi := hα i
      field_simp [hαi]; ring

end ContinuedFractionSeries
end SmallParameterStandardMap.Rigidity.R08
