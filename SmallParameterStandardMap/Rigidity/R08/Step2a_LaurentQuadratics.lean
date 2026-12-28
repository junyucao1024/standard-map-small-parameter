module

public import SmallParameterStandardMap.Rigidity.R08.Step1c_HoloGermAx
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# Track 5 (`R08`, Stage 2a, `≤ 600` lines): Formal Laurent Square Roots, Quadratic Embeddings & Trace Order

1. Recursive formal square root `psSqrtOneAdd` in `F⟦X⟧` and `laurentSqrt_exists` in `F⸨X⸩`
   for series `a^2 X^{2k} + O(X^{2k+1})`.
2. Iterative field-homomorphism extension `exists_extend_quadratics_hom` for adjunction of
   finitely many square roots into any field `Ω` where their squares split.
3. Chronological matrix product trace order theorem (`R08` L91): replacing any `j` of the `n`
   standard-map Jacobian factors `M_i = !![2 + C_i, -1; 1, 0]` by `U = !![1, 0; 0, 0]` produces a
   trace of exact Laurent order `-(n - j)` with nonzero leading coefficient.
4. Single-scale Laurent embedding at `A = ∞` (`R08` L87–92).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Polynomial
open scoped BigOperators LaurentSeries PowerSeries

/-! ### 1. Formal square roots in `F⟦X⟧` and `F⸨X⸩` -/

section FormalSqrt

private lemma coeff_C_eq {E : Type*} [Field E] (c : E) (m : ℤ) :
    (HahnSeries.C c : E⸨X⸩).coeff m = if m = 0 then c else 0 := by
  simp [HahnSeries.C_apply, HahnSeries.coeff_single]

variable {F : Type*} [Field F]

def psSqrtCoeff (h : F⟦X⟧) : ℕ → F
  | 0 => 1
  | n + 1 =>
    (2 : F)⁻¹ *
      (PowerSeries.coeff (n + 1) h -
        ∑ k ∈ (Finset.Ico 1 (n + 1)).attach,
          psSqrtCoeff h k.1 * psSqrtCoeff h (n + 1 - k.1))
decreasing_by
  · exact (Finset.mem_Ico.mp k.2).2
  · have hk := (Finset.mem_Ico.mp k.2).1; omega

private lemma psSqrtCoeff_zero (h : F⟦X⟧) : psSqrtCoeff h 0 = 1 := by simp [psSqrtCoeff]

private lemma psSqrtCoeff_succ (h : F⟦X⟧) (n : ℕ) :
    psSqrtCoeff h (n + 1) =
      (2 : F)⁻¹ * (PowerSeries.coeff (n + 1) h -
        ∑ k ∈ Finset.Ico 1 (n + 1), psSqrtCoeff h k * psSqrtCoeff h (n + 1 - k)) := by
  rw [psSqrtCoeff, Finset.sum_attach (Finset.Ico 1 (n + 1))
    (fun k => psSqrtCoeff h k * psSqrtCoeff h (n + 1 - k))]

/-- Formal power-series square root of `1 + h` when `constantCoeff h = 0`. -/
def psSqrtOneAdd (h : F⟦X⟧) : F⟦X⟧ := PowerSeries.mk (psSqrtCoeff h)

@[simp]
lemma psSqrtOneAdd_coeff_zero (h : F⟦X⟧) : PowerSeries.coeff 0 (psSqrtOneAdd h) = 1 := by
  rw [psSqrtOneAdd, PowerSeries.coeff_mk, psSqrtCoeff_zero]

variable [CharZero F]

lemma psSqrtOneAdd_sq {h : F⟦X⟧} (hh : PowerSeries.constantCoeff h = 0) :
    (psSqrtOneAdd h) ^ 2 = 1 + h := by
  ext n
  rw [sq, PowerSeries.coeff_mul, map_add]
  cases n with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, psSqrtOneAdd_coeff_zero, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_one, hh, add_zero]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (psSqrtOneAdd h) * PowerSeries.coeff j (psSqrtOneAdd h)) (m + 1)]
    have hsplit : (∑ k ∈ Finset.range (m + 2),
        PowerSeries.coeff k (psSqrtOneAdd h) * PowerSeries.coeff (m + 1 - k) (psSqrtOneAdd h)) =
        2 * psSqrtCoeff h (m + 1) +
          ∑ k ∈ Finset.Ico 1 (m + 1), psSqrtCoeff h k * psSqrtCoeff h (m + 1 - k) := by
      rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
      have hico : (∑ k ∈ Finset.range m,
          PowerSeries.coeff (k + 1) (psSqrtOneAdd h) *
            PowerSeries.coeff (m + 1 - (k + 1)) (psSqrtOneAdd h)) =
          ∑ k ∈ Finset.Ico 1 (m + 1), psSqrtCoeff h k * psSqrtCoeff h (m + 1 - k) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun k _ => by simp [psSqrtOneAdd, add_comm]
      rw [hico]
      simp only [psSqrtOneAdd, PowerSeries.coeff_mk, psSqrtCoeff_zero]
      ring
    rw [hsplit]
    have hdef : 2 * psSqrtCoeff h (m + 1) =
        PowerSeries.coeff (m + 1) h -
          ∑ k ∈ Finset.Ico 1 (m + 1), psSqrtCoeff h k * psSqrtCoeff h (m + 1 - k) := by
      rw [psSqrtCoeff_succ]; field_simp [two_ne_zero (α := F)]
    rw [hdef, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add]; ring

/-- Every Laurent series `g = (single k a)^2 + r` with `a ≠ 0` and `∀ m ≤ 2*k, r.coeff m = 0`
admits a square root `s ∈ F⸨X⸩` with `s.coeff m = 0` for `m < k` and `s.coeff k = a`. -/
theorem laurentSqrt_exists {k : ℤ} {a : F} (ha : a ≠ 0) {r : F⸨X⸩}
    (hr : ∀ m : ℤ, m ≤ 2 * k → r.coeff m = 0) :
    ∃ s : F⸨X⸩, s ^ 2 = (HahnSeries.single k a) ^ 2 + r ∧
      (∀ m : ℤ, m < k → s.coeff m = 0) ∧ s.coeff k = a := by
  let h : F⟦X⟧ := PowerSeries.mk fun n => a⁻¹ ^ 2 * r.coeff (2 * k + n)
  have hh0 : PowerSeries.constantCoeff h = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [h, hr (2 * k) le_rfl]
  let u : F⟦X⟧ := psSqrtOneAdd h
  let s : F⸨X⸩ := HahnSeries.single k a * (u : F⸨X⸩)
  have hsq_single : (HahnSeries.single k a : F⸨X⸩) ^ 2 = HahnSeries.single (2 * k) (a ^ 2) := by
    rw [sq, HahnSeries.single_mul_single, two_mul, sq]
  have h1h : (HahnSeries.single (2 * k) (a ^ 2) : F⸨X⸩) * ((1 + h : F⟦X⟧) : F⸨X⸩) =
      (HahnSeries.single k a) ^ 2 + r := by
    rw [hsq_single]
    ext m
    rw [← sub_add_cancel m (2 * k), HahnSeries.coeff_single_mul_add, sub_add_cancel,
      HahnSeries.coeff_add, HahnSeries.coeff_single]
    by_cases hm : m < 2 * k
    · rw [PowerSeries.coeff_coe, ite_eq_left (by omega), mul_zero,
        ite_eq_right (by omega), hr m hm.le, add_zero]
    · by_cases heq : m = 2 * k
      · subst heq
        rw [sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
          map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_one, hh0, add_zero, mul_one,
          ite_eq_left rfl, hr (2 * k) le_rfl, add_zero]
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, m - 2 * k = ((d + 1 : ℕ) : ℤ) := ⟨(m - 2 * k - 1).toNat, by omega⟩
        rw [hd, LaurentSeries.coeff_coe_powerSeries, map_add, PowerSeries.coeff_one,
          ite_eq_right (Nat.succ_ne_zero d), zero_add, PowerSeries.coeff_mk,
          ite_eq_right heq, zero_add, show 2 * k + ((d + 1 : ℕ) : ℤ) = m by omega]
        field_simp [ha]
  refine ⟨s, ?_, ?_, ?_⟩
  · calc s ^ 2 = (HahnSeries.single k a) ^ 2 * ((u ^ 2 : F⟦X⟧) : F⸨X⸩) := by
          dsimp only [s]; rw [sq, sq, sq, PowerSeries.coe_mul]; ring
      _ = (HahnSeries.single (2 * k) (a ^ 2)) * ((1 + h : F⟦X⟧) : F⸨X⸩) := by
          rw [hsq_single, psSqrtOneAdd_sq hh0]
      _ = (HahnSeries.single k a) ^ 2 + r := h1h
  · intro m hm
    dsimp only [s]
    rw [← sub_add_cancel m k, HahnSeries.coeff_single_mul_add,
      PowerSeries.coeff_coe, ite_eq_left (by omega), mul_zero]
  · dsimp only [s]
    have h0 := HahnSeries.coeff_single_mul_add (a := 0) (b := k) (r := a) (x := (u : F⸨X⸩))
    rw [zero_add, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      psSqrtOneAdd_coeff_zero, mul_one] at h0
    exact h0

/-- Specialized square root for `C^2 = a^2 q^{-2} - L^2` (`R08` eq. (4)):
gives `s = a q^{-1} + O(q)` (zero constant term!). -/
theorem laurentSqrt_neg_one_even {a L : F} (ha : a ≠ 0) :
    ∃ s : F⸨X⸩, s ^ 2 = (HahnSeries.single (-1) a) ^ 2 - (HahnSeries.C L) ^ 2 ∧
      (∀ m : ℤ, m < -1 → s.coeff m = 0) ∧ s.coeff (-1) = a ∧ s.coeff 0 = 0 := by
  have hr : ∀ m : ℤ, m ≤ 2 * (-1 : ℤ) → (-(HahnSeries.C L) ^ 2).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_neg, ← map_pow, coeff_C_eq, ite_eq_right (by omega), neg_zero]
  obtain ⟨s, hsq, hlt, hlead⟩ := laurentSqrt_exists (k := -1) ha hr
  have hs0 : s.coeff 0 = 0 := by
    have hcoeff := congrArg (fun z : F⸨X⸩ => z.coeff (-1)) hsq
    have hrhs : ((HahnSeries.single (-1) a : F⸨X⸩) ^ 2 - (HahnSeries.C L) ^ 2).coeff (-1) = 0 := by
      rw [sq, HahnSeries.single_mul_single, HahnSeries.coeff_sub, HahnSeries.coeff_single,
        ite_eq_right (by omega), ← map_pow, coeff_C_eq, ite_eq_right (by omega), sub_zero]
    have hmul : (s ^ 2).coeff (-1) = 2 * a * s.coeff 0 := by
      rw [sq, HahnSeries.coeff_mul]
      have hsub : Finset.antidiagonal s.isPWO_support s.isPWO_support (-1 : ℤ) ⊆
          ({(-1, 0), (0, -1)} : Finset (ℤ × ℤ)) := fun ij hij => by
        obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
        have hi : -1 ≤ ij.1 := by by_contra h; exact h1 (hlt ij.1 (by omega))
        have hj : -1 ≤ ij.2 := by by_contra h; exact h2 (hlt ij.2 (by omega))
        rcases eq_or_lt_of_le hi with h1' | h1'
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1'.symm (by omega)))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))))
      rw [Finset.sum_subset hsub]
      · simp [Finset.sum_pair (by decide : ((-1 : ℤ), (0 : ℤ)) ≠ (0, -1)), hlead]; ring
      · intro ij hij hnot
        rcases (by simpa using hij : ij = (-1, 0) ∨ ij = (0, -1)) with rfl | rfl <;>
        · by_contra hne
          exact hnot (Finset.mem_antidiagonal.mpr
            ⟨fun h0 => hne (by simp [h0]), fun h0 => hne (by simp [h0]), by omega⟩)
    rw [hmul, show (HahnSeries.single (-1) a) ^ 2 + -(HahnSeries.C L) ^ 2 =
      (HahnSeries.single (-1) a) ^ 2 - (HahnSeries.C L) ^ 2 by ring, hrhs] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (mul_ne_zero two_ne_zero ha)
  exact ⟨s, by simpa [sub_eq_add_neg] using hsq, hlt, hlead, hs0⟩

end FormalSqrt

/-! ### 2. Iterative extension of field homomorphisms across square roots -/

section QuadraticExtension

private lemma exists_extend_single_sqrt {E L Ω : Type*} [Field E] [Field L] [Field Ω] [Algebra E L]
    (φ : E →+* Ω) (y : L) (a : E) (hy2 : y ^ 2 = algebraMap E L a)
    (s : Ω) (hs2 : s ^ 2 = φ a) :
    ∃ ψ : IntermediateField.adjoin E ({y} : Set L) →+* Ω,
      ∀ x : E, ψ (algebraMap E _ x) = φ x := by
  by_cases hyE : y ∈ (⊥ : IntermediateField E L)
  · have htop : IntermediateField.adjoin E ({y} : Set L) = ⊥ :=
      le_antisymm (IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hyE)) bot_le
    let iso : IntermediateField.adjoin E ({y} : Set L) ≃ₐ[E] E :=
      (IntermediateField.equivOfEq htop).trans (IntermediateField.botEquiv E L)
    refine ⟨φ.comp iso.toRingHom, fun x => ?_⟩
    change φ (iso (algebraMap E _ x)) = φ x
    rw [AlgEquiv.commutes]; rfl
  · let P : E[X] := Polynomial.X ^ 2 - Polynomial.C a
    have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C a (by norm_num : 2 ≠ 0)
    have hP_eval : Polynomial.aeval y P = 0 := by simp [P, hy2]
    have hP_irred : Irreducible P := by
      have hdeg : P.natDegree = 2 := by simp [P]
      refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
        fun f g hfg => ?_⟩
      have hf0 : f ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfg; exact hP_mon.ne_zero hfg
      have hg0 : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfg; exact hP_mon.ne_zero hfg
      have hdeg_sum : f.natDegree + g.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
      by_cases hf_deg : f.natDegree = 0
      · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hf0, hf_deg]; rfl))
      · by_cases hg_deg : g.natDegree = 0
        · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by rw [Polynomial.degree_eq_natDegree hg0, hg_deg]; rfl))
        · have hf1 : f.natDegree = 1 := by omega
          have hlc : f.coeff 1 ≠ 0 := by rw [← hf1]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
          let r : E := -(f.coeff 0) / f.coeff 1
          have hfr : f.eval r = 0 := by
            rw [Polynomial.eval_eq_sum_range, hf1, Finset.sum_range_succ, Finset.sum_range_one]
            simp only [pow_zero, mul_one, pow_one, r]; field_simp [hlc]; ring
          have hr2 : r ^ 2 = a :=
            sub_eq_zero.mp (by simpa [P] using (by rw [hfg, Polynomial.eval_mul, hfr, zero_mul] : P.eval r = 0))
          have hdiff : (y - algebraMap E L r) * (y + algebraMap E L r) = 0 := by
            calc (y - algebraMap E L r) * (y + algebraMap E L r)
                = y ^ 2 - (algebraMap E L r) ^ 2 := by ring
              _ = algebraMap E L a - algebraMap E L (r ^ 2) := by rw [hy2, map_pow]
              _ = 0 := by rw [hr2, sub_self]
          exfalso
          rcases mul_eq_zero.mp hdiff with h1 | h2
          · exact hyE (IntermediateField.mem_bot.mpr ⟨r, (sub_eq_zero.mp h1).symm⟩)
          · exact hyE (IntermediateField.mem_bot.mpr ⟨-r, by rw [map_neg]; linear_combination -h2⟩)
    have hmin : minpoly E y = P := (minpoly.eq_of_irreducible_of_monic hP_irred hP_eval hP_mon).symm
    let iso : AdjoinRoot (minpoly E y) ≃ₐ[E] IntermediateField.adjoin E ({y} : Set L) :=
      IntermediateField.adjoinRootEquivAdjoin E ⟨P, hP_mon, hP_eval⟩
    have hlift0 : Polynomial.eval₂ φ s (minpoly E y) = 0 := by rw [hmin]; simp [P, hs2]
    let lift_hom : AdjoinRoot (minpoly E y) →+* Ω := AdjoinRoot.lift φ s hlift0
    refine ⟨lift_hom.comp iso.symm.toRingHom, fun x => ?_⟩
    change AdjoinRoot.lift φ s hlift0 (iso.symm (algebraMap E _ x)) = φ x
    rw [AlgEquiv.commutes]; exact AdjoinRoot.lift_of hlift0

private lemma exists_extend_quadratics_finset {R_base L Ω : Type*} [Field R_base] [Field L]
    [Field Ω] [Algebra R_base L] (φ₀ : R_base →+* Ω) (S : Finset L)
    (hspec : ∀ y ∈ S, ∃ a : R_base, y ^ 2 = algebraMap R_base L a ∧ ∃ s : Ω, s ^ 2 = φ₀ a) :
    ∃ φ : IntermediateField.adjoin R_base (S : Set L) →+* Ω,
      ∀ x : R_base, φ (algebraMap R_base _ x) = φ₀ x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot : IntermediateField.adjoin R_base ((∅ : Finset L) : Set L) = ⊥ := by simp
    let iso : IntermediateField.adjoin R_base ((∅ : Finset L) : Set L) ≃ₐ[R_base] R_base :=
      (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv R_base L)
    refine ⟨φ₀.comp iso.toRingHom, fun x => ?_⟩
    change φ₀ (iso (algebraMap R_base _ x)) = φ₀ x
    rw [AlgEquiv.commutes]; rfl
  | insert y S hyS ih =>
    obtain ⟨φE, hφE⟩ := ih fun z hz => hspec z (Finset.mem_insert_of_mem hz)
    obtain ⟨a, hy2, s, hs2⟩ := hspec y (Finset.mem_insert_self y S)
    let E := IntermediateField.adjoin R_base (S : Set L)
    have hya : y ^ 2 = algebraMap E L (algebraMap R_base E a) := by
      rw [← IsScalarTower.algebraMap_apply R_base E L]; exact hy2
    have hsa : s ^ 2 = φE (algebraMap R_base E a) := by rw [hφE a]; exact hs2
    obtain ⟨ψ, hψ⟩ := exists_extend_single_sqrt φE y (algebraMap R_base E a) hya s hsa
    have hle : IntermediateField.adjoin R_base ((insert y S : Finset L) : Set L) ≤
        (IntermediateField.adjoin E ({y} : Set L)).restrictScalars R_base := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with hzy | hzS
      · rw [hzy]; exact IntermediateField.subset_adjoin E ({y} : Set L) rfl
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin E ({y} : Set L))
          ⟨z, IntermediateField.subset_adjoin R_base (S : Set L) (Finset.mem_coe.mpr hzS)⟩
    let emb : IntermediateField.adjoin R_base ((insert y S : Finset L) : Set L) →ₐ[R_base]
        (IntermediateField.adjoin E ({y} : Set L)).restrictScalars R_base :=
      IntermediateField.inclusion hle
    refine ⟨ψ.comp emb.toRingHom, fun x => ?_⟩
    have h1 : (emb (algebraMap R_base _ x) : IntermediateField.adjoin E ({y} : Set L)) =
        algebraMap E (IntermediateField.adjoin E ({y} : Set L)) (algebraMap R_base E x) :=
      Subtype.ext rfl
    change ψ (emb (algebraMap R_base _ x)) = φ₀ x
    rw [h1, hψ, hφE]

/-- Extending a field homomorphism `φ₀ : R_base →+* Ω` across finitely many square-root elements
`c : Fin N → L` whose squares lie in `R_base` and split in `Ω` (`R08` L87, L95). -/
theorem exists_extend_quadratics_hom {R_base L Ω : Type*} [Field R_base] [Field L] [Field Ω]
    [Algebra R_base L] (φ₀ : R_base →+* Ω)
    {N : ℕ} (c : Fin N → L) (a : Fin N → R_base) (hc : ∀ i, (c i) ^ 2 = algebraMap R_base L (a i))
    (hsplit : ∀ i, ∃ s : Ω, s ^ 2 = φ₀ (a i)) :
    ∃ φ : IntermediateField.adjoin R_base (Set.range c) →+* Ω,
      ∀ x : R_base, φ (algebraMap R_base _ x) = φ₀ x := by
  classical
  let S : Finset L := Finset.univ.image c
  have hS_eq : Set.range c = (S : Set L) := by ext w; simp [S]
  obtain ⟨φ, hφ⟩ := exists_extend_quadratics_finset φ₀ S fun y hy => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨a i, hc i, hsplit i⟩
  let iso : IntermediateField.adjoin R_base (Set.range c) ≃ₐ[R_base]
      IntermediateField.adjoin R_base (S : Set L) :=
    IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin R_base) hS_eq)
  refine ⟨φ.comp iso.toRingHom, fun x => ?_⟩
  change φ (iso (algebraMap R_base _ x)) = φ₀ x
  rw [AlgEquiv.commutes, hφ]

end QuadraticExtension

/-! ### 3. Chronological matrix product trace order (`R08` L91) -/

section MatrixTraceOrder

variable {F : Type*} [Field F]

/-- Standard-map Jacobian factor `M(c) = !![2 + c, -1; 1, 0]` over `F⸨X⸩`. -/
def stdMatL (c : F⸨X⸩) : Matrix (Fin 2) (Fin 2) F⸨X⸩ := !![2 + c, -1; 1, 0]

/-- Rank-one replacement matrix `U = !![1, 0; 0, 0]` over `F⸨X⸩` (`R08` L91). -/
def unitTopMatL (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F⸨X⸩ := !![1, 0; 0, 0]

/-- Chronological left-product `M_{n-1} * ... * M_0` of `n` matrices in `M₂(F⸨X⸩)`. -/
def matListProd : List (Matrix (Fin 2) (Fin 2) F⸨X⸩) → Matrix (Fin 2) (Fin 2) F⸨X⸩
  | [] => 1
  | M :: Ms => M * matListProd Ms

private lemma coeff_mul_lt_zero {x y : F⸨X⸩} {a b : ℤ}
    (hx : ∀ m : ℤ, m < a → x.coeff m = 0) (hy : ∀ m : ℤ, m < b → y.coeff m = 0) :
    (∀ m : ℤ, m < a + b → (x * y).coeff m = 0) ∧
      (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hsum : ij.1 + ij.2 = m := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h1 : ij.1 < a
    · rw [hx ij.1 h1, zero_mul]
    · rw [hy ij.2 (by omega), mul_zero]
  · rw [HahnSeries.coeff_mul]
    have hsub : Finset.antidiagonal x.isPWO_support y.isPWO_support (a + b) ⊆ {(a, b)} := by
      intro ij hij
      obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
      have hge1 : a ≤ ij.1 := by by_contra h; exact h1 (hx ij.1 (by omega))
      have hge2 : b ≤ ij.2 := by by_contra h; exact h2 (hy ij.2 (by omega))
      exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))
    rw [Finset.sum_subset hsub]
    · simp
    · intro ij hij hnot
      rw [Finset.mem_singleton.mp hij] at hnot ⊢
      by_contra hne
      exact hnot (Finset.mem_antidiagonal.mpr
        ⟨fun h0 => hne (by simp [h0]), fun h0 => hne (by simp [h0]), rfl⟩)

private lemma two_add_leading {c : F⸨X⸩} {α : F}
    (hc_lt : ∀ m : ℤ, m < -1 → c.coeff m = 0) (hc_lead : c.coeff (-1) = α) :
    (∀ m : ℤ, m < -1 → (2 + c).coeff m = 0) ∧ (2 + c).coeff (-1) = α := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_add, show (2 : F⸨X⸩) = HahnSeries.C 2 from rfl,
      coeff_C_eq, ite_eq_right (by omega), zero_add, hc_lt m hm]
  · rw [HahnSeries.coeff_add, show (2 : F⸨X⸩) = HahnSeries.C 2 from rfl,
      coeff_C_eq, ite_eq_right (by omega), zero_add, hc_lead]

/-- Entrywise Laurent leading-term invariant for any nonempty product of `stdMatL (c_i)` and
`unitTopMatL` (`R08` L91). -/
lemma matListProd_leading_entries :
    ∀ (L : List (Option (F⸨X⸩ × F))), L ≠ [] →
      (∀ p ∈ L, ∀ c α, p = some (c, α) → (∀ m : ℤ, m < -1 → c.coeff m = 0) ∧ c.coeff (-1) = α) →
      let P := matListProd (L.map fun p => match p with | none => unitTopMatL F | some (c, _) => stdMatL c)
      let k : ℤ := ((L.filterMap id).length : ℤ)
      let β : F := ((L.filterMap id).map Prod.snd).prod
      (∀ m : ℤ, m < -k → (P 0 0).coeff m = 0) ∧ (P 0 0).coeff (-k) = β ∧
      (∀ m : ℤ, m ≤ -k → (P 0 1).coeff m = 0) ∧
      (∀ m : ℤ, m ≤ -k → (P 1 0).coeff m = 0) ∧
      (∀ m : ℤ, m ≤ -k → (P 1 1).coeff m = 0) := by
  intro L
  induction L with
  | nil => intro h; exact False.elim (h rfl)
  | cons hd tl ih =>
    intro _ hspec
    cases tl with
    | nil =>
      cases hd with
      | none =>
        refine ⟨fun m hm => ?_, ?_, fun m _ => ?_, fun m _ => ?_, fun m _ => ?_⟩
        · have hm0 : m < 0 := by simpa using hm
          simp [matListProd, unitTopMatL, HahnSeries.coeff_one, ne_of_lt hm0]
        · simp [matListProd, unitTopMatL]
        · simp [matListProd, unitTopMatL]
        · simp [matListProd, unitTopMatL]
        · simp [matListProd, unitTopMatL]
      | some p =>
        rcases p with ⟨c, α⟩
        obtain ⟨hc_lt, hc_lead⟩ := hspec (some (c, α)) List.mem_cons_self c α rfl
        have h2c := two_add_leading hc_lt hc_lead
        refine ⟨fun m hm => ?_, ?_, fun m hm => ?_, fun m hm => ?_, fun m _ => ?_⟩
        · simpa [matListProd, stdMatL] using h2c.1 m (by simpa using hm)
        · simpa [matListProd, stdMatL] using h2c.2
        · have hm0 : m ≤ -1 := by simpa using hm
          simp [matListProd, stdMatL, HahnSeries.coeff_one, show m ≠ 0 by omega]
        · have hm0 : m ≤ -1 := by simpa using hm
          simp [matListProd, stdMatL, HahnSeries.coeff_one, show m ≠ 0 by omega]
        · simp [matListProd, stdMatL]
    | cons hd2 tl2 =>
      obtain ⟨h00_lt, h00_eq, h01_le, h10_le, h11_le⟩ :=
        ih (List.cons_ne_nil _ _) fun p hp => hspec p (List.mem_cons_of_mem hd hp)
      set P := matListProd ((hd2 :: tl2).map fun p => match p with | none => unitTopMatL F | some (c, _) => stdMatL c)
      set k : ℤ := (((hd2 :: tl2).filterMap id).length : ℤ)
      set β : F := (((hd2 :: tl2).filterMap id).map Prod.snd).prod
      cases hd with
      | none =>
        have hmul_entries :
            (unitTopMatL F * P) 0 0 = P 0 0 ∧ (unitTopMatL F * P) 0 1 = P 0 1 ∧
            (unitTopMatL F * P) 1 0 = 0 ∧ (unitTopMatL F * P) 1 1 = 0 := by
          simp [Matrix.mul_apply, unitTopMatL, Fin.sum_univ_two]
        have hfk : ((none :: hd2 :: tl2).filterMap id) = (hd2 :: tl2).filterMap id := rfl
        refine ⟨fun m hm => ?_, ?_, fun m hm => ?_, fun m _ => ?_, fun m _ => ?_⟩
        · change ((unitTopMatL F * P) 0 0).coeff m = 0
          rw [hmul_entries.1]; exact h00_lt m (by simpa [hfk, k] using hm)
        · change ((unitTopMatL F * P) 0 0).coeff (-(((none :: hd2 :: tl2).filterMap id).length : ℤ)) = _
          rw [hmul_entries.1]; simpa [hfk, k, β] using h00_eq
        · change ((unitTopMatL F * P) 0 1).coeff m = 0
          rw [hmul_entries.2.1]; exact h01_le m (by simpa [hfk, k] using hm)
        · change ((unitTopMatL F * P) 1 0).coeff m = 0; rw [hmul_entries.2.2.1, HahnSeries.coeff_zero]
        · change ((unitTopMatL F * P) 1 1).coeff m = 0; rw [hmul_entries.2.2.2, HahnSeries.coeff_zero]
      | some p =>
        rcases p with ⟨c, α⟩
        obtain ⟨hc_lt, hc_lead⟩ := hspec (some (c, α)) List.mem_cons_self c α rfl
        have h2c := two_add_leading hc_lt hc_lead
        have hmul_entries :
            (stdMatL c * P) 0 0 = (2 + c) * P 0 0 - P 1 0 ∧
            (stdMatL c * P) 0 1 = (2 + c) * P 0 1 - P 1 1 ∧
            (stdMatL c * P) 1 0 = P 0 0 ∧ (stdMatL c * P) 1 1 = P 0 1 := by
          simp [Matrix.mul_apply, stdMatL, Fin.sum_univ_two, sub_eq_add_neg]
        have hm00 := coeff_mul_lt_zero h2c.1 h00_lt
        have hm01 := coeff_mul_lt_zero h2c.1 (fun m hm => h01_le m (by omega) : ∀ m < -k + 1, (P 0 1).coeff m = 0)
        have hk' : -(((some (c, α) :: hd2 :: tl2).filterMap id).length : ℤ) = -1 + -k := by simp [k]
        refine ⟨fun m hm => ?_, ?_, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
        · change ((stdMatL c * P) 0 0).coeff m = 0
          rw [hmul_entries.1, HahnSeries.coeff_sub, hm00.1 m (by omega), h10_le m (by omega), sub_zero]
        · change ((stdMatL c * P) 0 0).coeff _ = α * β
          rw [hk', hmul_entries.1, HahnSeries.coeff_sub, hm00.2, h2c.2, h00_eq,
            h10_le (-1 + -k) (by omega), sub_zero]
        · change ((stdMatL c * P) 0 1).coeff m = 0
          rw [hmul_entries.2.1, HahnSeries.coeff_sub, hm01.1 m (by omega), h11_le m (by omega), sub_zero]
        · change ((stdMatL c * P) 1 0).coeff m = 0
          rw [hmul_entries.2.2.1]; exact h00_lt m (by omega)
        · change ((stdMatL c * P) 1 1).coeff m = 0
          rw [hmul_entries.2.2.2]; exact h01_le m (by omega)

/-- **Trace Order Theorem (`R08` L91)**: Any nonempty chronological product of `stdMatL (c_i)`
and `unitTopMatL` with `k` non-`U` factors and nonzero leading coefficients `α_i` has trace of
exact Laurent order `-k` and leading coefficient `∏ α_i ≠ 0`. -/
theorem matListProd_trace_order (L : List (Option (F⸨X⸩ × F))) (hL : L ≠ [])
    (hspec : ∀ p ∈ L, ∀ c α, p = some (c, α) →
      (∀ m : ℤ, m < -1 → c.coeff m = 0) ∧ c.coeff (-1) = α ∧ α ≠ 0) :
    let P := matListProd (L.map fun p => match p with | none => unitTopMatL F | some (c, _) => stdMatL c)
    let k : ℤ := ((L.filterMap id).length : ℤ)
    let β : F := ((L.filterMap id).map Prod.snd).prod
    P.trace ≠ 0 ∧ P.trace.order = -k ∧ P.trace.coeff (-k) = β ∧ β ≠ 0 := by
  obtain ⟨h00_lt, h00_eq, _, _, h11_le⟩ :=
    matListProd_leading_entries L hL (fun p hp c α heq =>
      let h := hspec p hp c α heq; ⟨h.1, h.2.1⟩)
  set P := matListProd (L.map fun p => match p with | none => unitTopMatL F | some (c, _) => stdMatL c)
  set k : ℤ := ((L.filterMap id).length : ℤ)
  set β : F := ((L.filterMap id).map Prod.snd).prod
  have hβ_ne : β ≠ 0 := by
    apply List.prod_ne_zero
    intro hx
    obtain ⟨⟨c, α⟩, hmem, h0⟩ := List.mem_map.mp hx
    obtain ⟨p, hpL, hpid⟩ := List.mem_filterMap.mp hmem
    simp only [id_eq] at hpid
    exact (hspec p hpL c α hpid).2.2 h0
  have htr_lt : ∀ m : ℤ, m < -k → P.trace.coeff m = 0 := fun m hm => by
    rw [Matrix.trace_fin_two, HahnSeries.coeff_add, h00_lt m hm, h11_le m hm.le, add_zero]
  have htr_lead : P.trace.coeff (-k) = β := by
    rw [Matrix.trace_fin_two, HahnSeries.coeff_add, h00_eq, h11_le (-k) le_rfl, add_zero]
  have htr_ne : P.trace ≠ 0 := fun h0 => hβ_ne (by rw [← htr_lead, h0, HahnSeries.coeff_zero])
  have htr_ord : P.trace.order = -k :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [htr_lead]; exact hβ_ne))
      (by by_contra hlt
          exact HahnSeries.leadingCoeff_ne_zero.mpr htr_ne
            (by rw [HahnSeries.leadingCoeff_eq]; exact htr_lt _ (not_le.mp hlt)))
  exact ⟨htr_ne, htr_ord, htr_lead, hβ_ne⟩

end MatrixTraceOrder

/-! ### 4. Single-scale Laurent embedding at `A = ∞` (`R08` L87–92) -/

section SingleScaleLaurent

/-- Embedding `F_u(A)` into `F_u⸨q⸩` (`q = A⁻¹`) whenever `A` is transcendental over `F_u`. -/
def embedTranscendentalInvLaurent {F_u M : Type*} [Field F_u] [Field M] [Algebra F_u M]
    {A : M} (hA_tr : Transcendental F_u A) :
    { φ : IntermediateField.adjoin F_u ({A} : Set M) →+* F_u⸨X⸩ //
      (∀ x : F_u, φ (algebraMap F_u _ x) = HahnSeries.C x) ∧
      φ ⟨A, IntermediateField.subset_adjoin F_u {A} rfl⟩ = HahnSeries.single (-1) (1 : F_u) } := by
  let K := IntermediateField.adjoin F_u ({A} : Set M)
  let A_inv : K := (⟨A, IntermediateField.subset_adjoin F_u {A} rfl⟩ : K)⁻¹
  have hAinv_tr : Transcendental F_u A_inv := fun halg => by
    have hA_algK : IsAlgebraic F_u (⟨A, IntermediateField.subset_adjoin F_u {A} rfl⟩ : K) := by
      rw [show (⟨A, IntermediateField.subset_adjoin F_u {A} rfl⟩ : K) = A_inv⁻¹ from (inv_inv _).symm]
      exact halg.inv
    obtain ⟨P, hP_ne, hP0⟩ := hA_algK
    have h1 := congrArg (algebraMap K M) hP0
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at h1
    exact hA_tr ⟨P, hP_ne, h1⟩
  have hK_gen : ∀ x : K, x ∈ IntermediateField.adjoin F_u ({A_inv} : Set K) := fun x => by
    let T : IntermediateField F_u M := (IntermediateField.adjoin F_u ({A_inv} : Set K)).map K.val
    have hle : K ≤ T := IntermediateField.adjoin_le_iff.mpr fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨A_inv⁻¹, (IntermediateField.adjoin F_u ({A_inv} : Set K)).inv_mem
        (IntermediateField.subset_adjoin F_u {A_inv} rfl), by change (A_inv⁻¹ : K).1 = A; simp [A_inv]⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    exact Subtype.ext hyx ▸ hy
  have hpoly_inj : Function.Injective (Polynomial.aeval (R := F_u) A_inv) := fun P Q hPQ => by
    apply sub_eq_zero.mp; by_contra hne
    exact hAinv_tr ⟨P - Q, hne, by rw [map_sub, hPQ, sub_self]⟩
  let φ_rf : RatFunc F_u →ₐ[F_u] K := IsFractionRing.liftAlgHom (K := RatFunc F_u)
    (g := Polynomial.aeval (R := F_u) A_inv) hpoly_inj
  have hφ_X : φ_rf RatFunc.X = A_inv := by
    rw [← RatFunc.algebraMap_X]
    change IsFractionRing.lift hpoly_inj (algebraMap F_u[X] (RatFunc F_u) Polynomial.X) = A_inv
    rw [IsFractionRing.lift_algebraMap]; simp
  have hsurj : Function.Surjective φ_rf := fun x =>
    ((IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact ⟨RatFunc.X, hφ_X⟩)) :
      IntermediateField.adjoin F_u ({A_inv} : Set K) ≤ φ_rf.fieldRange) (hK_gen x)
  let e : RatFunc F_u ≃ₐ[F_u] K := AlgEquiv.ofBijective φ_rf ⟨φ_rf.injective, hsurj⟩
  let φ : K →+* F_u⸨X⸩ := (ratFuncToLaurent F_u).comp e.symm.toRingHom
  refine ⟨φ, fun x => ?_, ?_⟩
  · change ratFuncToLaurent F_u (e.symm (algebraMap F_u K x)) = HahnSeries.C x
    rw [AlgEquiv.commutes]
    have hrf : algebraMap F_u (RatFunc F_u) x = algebraMap F_u[X] (RatFunc F_u) (Polynomial.C x) := rfl
    rw [hrf, ratFuncToLaurent_algebraMap, Polynomial.coe_C, PowerSeries.coe_C]
  · have hA_eq : (⟨A, IntermediateField.subset_adjoin F_u {A} rfl⟩ : K) = (e RatFunc.X)⁻¹ := by
      have heX : e RatFunc.X = A_inv := hφ_X
      rw [heX]; exact (inv_inv _).symm
    rw [hA_eq, map_inv₀]
    change (ratFuncToLaurent F_u (e.symm (e RatFunc.X)))⁻¹ = HahnSeries.single (-1) (1 : F_u)
    rw [AlgEquiv.symm_apply_apply, ratFuncToLaurent_X]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl

/-- Given a transcendental scale `A` over `F_u`, nonzero schedule entries `d : Fin N → ℂ`,
elements `L : Fin N → F_u`, and roots `C : Fin N → M` solving `C_i^2 = (d_i A)^2 - L_i^2`,
there exists a field embedding of `K_AC` (containing `F_u`, `A`, `C_i`) into `F_u⸨q⸩` with
`A ↦ q⁻¹` and `C_i ↦ σ_i d_i q⁻¹ + O(q)` (`σ_i = ±1`) (`R08` eq. (4)). -/
theorem singleScale_laurent_embed {M : Type*} [Field M] [Algebra ℂ M]
    (F_u : IntermediateField ℂ M) {A : M} (hA_tr : Transcendental F_u A)
    {N : ℕ} (d : Fin N → ℂ) (hd : ∀ i, d i ≠ 0) (L : Fin N → F_u) (C : Fin N → M)
    (hC_sq : ∀ i, (C i) ^ 2 = (algebraMap ℂ M (d i) * A) ^ 2 - (L i : M) ^ 2) :
    ∃ (K_AC : IntermediateField ℂ M) (φ : K_AC →+* F_u⸨X⸩),
      (A ∈ K_AC) ∧ (∀ i, C i ∈ K_AC) ∧
      (∀ hA : A ∈ K_AC, φ ⟨A, hA⟩ = HahnSeries.single (-1) (1 : F_u)) ∧
      (∀ i, ∀ hCi : C i ∈ K_AC, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        (∀ m : ℤ, m < -1 → (φ ⟨C i, hCi⟩).coeff m = 0) ∧
        (φ ⟨C i, hCi⟩).coeff (-1) = (σ : F_u) * algebraMap ℂ F_u (d i) ∧
        (φ ⟨C i, hCi⟩).coeff 0 = 0) := by
  have : CharZero F_u := charZero_of_injective_algebraMap (algebraMap ℂ F_u).injective
  obtain ⟨φ₀, hφ₀_Fu, hφ₀_A⟩ := embedTranscendentalInvLaurent hA_tr
  let K_A := IntermediateField.adjoin F_u ({A} : Set M)
  let AF : K_A := ⟨A, IntermediateField.subset_adjoin F_u {A} rfl⟩
  let a : Fin N → K_A := fun i =>
    (algebraMap F_u K_A (algebraMap ℂ F_u (d i)) * AF) ^ 2 - (algebraMap F_u K_A (L i)) ^ 2
  have hC_alg : ∀ i, (C i) ^ 2 = algebraMap K_A M (a i) := fun i => by
    change (C i) ^ 2 = (algebraMap ℂ M (d i) * A) ^ 2 - (L i : M) ^ 2; exact hC_sq i
  have hsplit : ∀ i, ∃ s : F_u⸨X⸩, s ^ 2 = φ₀ (a i) ∧
      (∀ m : ℤ, m < -1 → s.coeff m = 0) ∧ s.coeff (-1) = algebraMap ℂ F_u (d i) ∧
      s.coeff 0 = 0 := fun i => by
    have hdi : algebraMap ℂ F_u (d i) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ F_u).injective).mpr (hd i)
    obtain ⟨s, hsq, hlt, hlead, hs0⟩ := laurentSqrt_neg_one_even (a := algebraMap ℂ F_u (d i)) (L := L i) hdi
    have hφa : φ₀ (a i) = (HahnSeries.single (-1) (algebraMap ℂ F_u (d i))) ^ 2 - (HahnSeries.C (L i)) ^ 2 := by
      dsimp only [a, AF]
      rw [map_sub, map_pow, map_pow, map_mul, hφ₀_Fu, hφ₀_Fu, hφ₀_A]
      congr 1; congr 1
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    exact ⟨s, hφa ▸ hsq, hlt, hlead, hs0⟩
  obtain ⟨φ_rel, hφ_rel⟩ := exists_extend_quadratics_hom φ₀ C a hC_alg (fun i =>
    let ⟨s, hs, _⟩ := hsplit i; ⟨s, hs⟩)
  let K_rel := IntermediateField.adjoin K_A (Set.range C)
  let K_AC : IntermediateField ℂ M :=
    K_rel.toSubfield.toIntermediateField fun c =>
      IntermediateField.algebraMap_mem K_rel (algebraMap F_u K_A (algebraMap ℂ F_u c))
  let emb : K_AC →+* K_rel :=
    { toFun := fun z => ⟨z.1, z.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hA_mem : A ∈ K_AC := IntermediateField.algebraMap_mem K_rel AF
  have hC_mem : ∀ i, C i ∈ K_AC := fun i => IntermediateField.subset_adjoin K_A (Set.range C) ⟨i, rfl⟩
  refine ⟨K_AC, φ_rel.comp emb, hA_mem, hC_mem, fun hA => ?_, fun i hCi => ?_⟩
  · change φ_rel (algebraMap K_A K_rel AF) = _; rw [hφ_rel AF, hφ₀_A]
  · obtain ⟨s, hs_sq, hs_lt, hs_lead, hs0⟩ := hsplit i
    have hφC_sq : (φ_rel (emb ⟨C i, hCi⟩)) ^ 2 = s ^ 2 := by
      have h1 : (emb ⟨C i, hCi⟩) ^ 2 = algebraMap K_A K_rel (a i) := Subtype.ext (hC_alg i)
      rw [← map_pow, h1, hφ_rel, hs_sq]
    have hdiff : (φ_rel (emb ⟨C i, hCi⟩) - s) * (φ_rel (emb ⟨C i, hCi⟩) + s) = 0 := by
      linear_combination hφC_sq
    rcases mul_eq_zero.mp hdiff with hpos | hneg
    · have heq : (φ_rel.comp emb) ⟨C i, hCi⟩ = s := sub_eq_zero.mp hpos
      exact ⟨1, Or.inl rfl, fun m hm => by rw [heq]; exact hs_lt m hm,
        by rw [heq, hs_lead]; simp, by rw [heq]; exact hs0⟩
    · have heq : (φ_rel.comp emb) ⟨C i, hCi⟩ = -s := eq_neg_of_add_eq_zero_left hneg
      exact ⟨-1, Or.inr rfl, fun m hm => by rw [heq, HahnSeries.coeff_neg, hs_lt m hm, neg_zero],
        by rw [heq, HahnSeries.coeff_neg, hs_lead]; simp,
        by rw [heq, HahnSeries.coeff_neg, hs0, neg_zero]⟩

end SingleScaleLaurent

end SmallParameterStandardMap.Rigidity.R08
