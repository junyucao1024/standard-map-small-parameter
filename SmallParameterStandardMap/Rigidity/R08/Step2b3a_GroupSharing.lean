module

public import SmallParameterStandardMap.Rigidity.R08.Step2b2_LaplacianGroups

@[expose] public section

/-!
# Track 5 (`R08`, Stage 2b3a, `≤ 600` lines): Formal Taylor Translation & Group Sharing

1. Formal exponential Taylor homomorphism `expTaylor D : L →ₐ[k] L⟦X⟧` (`R08` L95).
2. Top-coefficient lemma `movStat_matListProd_top_coeff` for products of moving (`O(s⁻¹)`) and
   stationary (`O(1)`) Jacobian matrices in `M₂(F⸨s⸩)`.
3. **Group Sharing Theorem** (`group_sharing_of_trace_eq`, `R08` L95): every active group
   meeting the source block must also meet the trace-matched target block.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField
open scoped BigOperators PowerSeries LaurentSeries Polynomial

/-! ### 1. Formal exponential Taylor homomorphism `expTaylor` (`R08` L95) -/

section ExpTaylor

private lemma deriv_iter_zero {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (D : Derivation k L L) (n : ℕ) : D^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma deriv_iter_mul {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (D : Derivation k L L) (n : ℕ) (x y : L) :
    D^[n] (x * y) = ∑ j ∈ Finset.range (n + 1), (n.choose j : L) * D^[j] x * D^[n - j] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        D ((n.choose j : L) * D^[j] x * D^[n - j] y) =
          (n.choose j : L) * D^[j + 1] x * D^[n - j] y +
          (n.choose j : L) * D^[j] x * D^[n - j + 1] y := fun j _ => by
      have hcast : (n.choose j : L) = algebraMap k L (n.choose j : k) := by rw [map_natCast]
      rw [mul_assoc, hcast, ← Algebra.smul_def, D.map_smul, D.leibniz, Algebra.smul_def, ← hcast,
        smul_eq_mul, smul_eq_mul, Function.iterate_succ_apply', Function.iterate_succ_apply']
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range (n + 1), (n.choose j : L) * D^[j + 1] x * D^[n - j] y =
        (∑ j ∈ Finset.range n, (n.choose j : L) * D^[j + 1] x * D^[n - j] y) +
          1 * D^[n + 1] x * D^[0] y := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one]
    have hsum2 : ∑ j ∈ Finset.range (n + 1), (n.choose j : L) * D^[j] x * D^[n - j + 1] y =
        (∑ j ∈ Finset.range n, (n.choose (j + 1) : L) * D^[j + 1] x * D^[n - j] y) +
          1 * D^[0] x * D^[n + 1] y := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < n := Finset.mem_range.mp hj
      rw [show n - (j + 1) + 1 = n - j by omega]
    have hcomb : (∑ j ∈ Finset.range n, (n.choose j : L) * D^[j + 1] x * D^[n - j] y) +
        (∑ j ∈ Finset.range n, (n.choose (j + 1) : L) * D^[j + 1] x * D^[n - j] y) =
        ∑ j ∈ Finset.range n, (((n + 1).choose (j + 1) : ℕ) : L) * D^[j + 1] x * D^[n - j] y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    have hrhs : ∑ j ∈ Finset.range (n + 1 + 1), (((n + 1).choose j : ℕ) : L) *
        D^[j] x * D^[n + 1 - j] y =
        (∑ j ∈ Finset.range n, (((n + 1).choose (j + 1) : ℕ) : L) * D^[j + 1] x * D^[n - j] y) +
          1 * D^[n + 1] x * D^[0] y + 1 * D^[0] x * D^[n + 1] y := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
        Nat.sub_self, Nat.cast_one]
    rw [hsum1, hsum2, hrhs]; linear_combination hcomb

/-- Formal exponential Taylor algebra homomorphism `x ↦ ∑_{n ≥ 0} (D^[n] x / n!) X^n` (`R08` L95). -/
def expTaylor {k L : Type*} [Field k] [Field L] [CharZero L] [Algebra k L]
    (D : Derivation k L L) : L →ₐ[k] L⟦X⟧ where
  toFun x := PowerSeries.mk fun n => ((n.factorial : ℕ) : L)⁻¹ * D^[n] x
  map_one' := by
    ext n; cases n with
    | zero => simp
    | succ d => rw [PowerSeries.coeff_mk, Function.iterate_succ_apply, D.map_one_eq_zero,
        deriv_iter_zero, mul_zero, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero d)]
  map_mul' x y := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.mk fun m => ((m.factorial : ℕ) : L)⁻¹ * D^[m] x) *
        PowerSeries.coeff j (PowerSeries.mk fun m => ((m.factorial : ℕ) : L)⁻¹ * D^[m] y)) n,
      deriv_iter_mul D n x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfac : ((n.choose j : ℕ) : L) * ((j.factorial : ℕ) : L) * (((n - j).factorial : ℕ) : L) =
        ((n.factorial : ℕ) : L) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hnf : ((n.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hjf : ((j.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : (((n - j).factorial : ℕ) : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    field_simp [hnf, hjf, hnjf]
    linear_combination D^[j] x * D^[n - j] y * hfac
  map_zero' := by ext n; rw [PowerSeries.coeff_mk, map_zero, deriv_iter_zero, mul_zero]
  map_add' x y := by
    ext n; simp only [PowerSeries.coeff_mk, map_add]
    have hadd : D^[n] (x + y) = D^[n] x + D^[n] y := by
      induction n with
      | zero => rfl
      | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    rw [hadd, mul_add]
  commutes' c := by
    ext n; cases n with
    | zero => simp [Algebra.algebraMap_eq_smul_one]
    | succ d =>
      rw [PowerSeries.coeff_mk, Function.iterate_succ_apply, D.map_algebraMap, deriv_iter_zero,
        mul_zero, Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_smul, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero d), smul_zero]

lemma expTaylor_of_deriv_eq_zero {k L : Type*} [Field k] [Field L] [CharZero L] [Algebra k L]
    (D : Derivation k L L) {x : L} (hx : D x = 0) :
    expTaylor D x = PowerSeries.C x := by
  ext n; cases n with
  | zero => simp [expTaylor]
  | succ d =>
    rw [expTaylor, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, Function.iterate_succ_apply, hx, deriv_iter_zero, mul_zero,
      PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero d)]

lemma expTaylor_of_deriv_const {k L : Type*} [Field k] [Field L] [CharZero L] [Algebra k L]
    (D : Derivation k L L) {x : L} (hx : D (D x) = 0) :
    expTaylor D x = PowerSeries.C x + PowerSeries.C (D x) * PowerSeries.X := by
  ext n; rcases n with _ | _ | d
  · simp [expTaylor]
  · simp [expTaylor]
  · rw [expTaylor, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, Function.iterate_succ_apply, Function.iterate_succ_apply, hx,
      deriv_iter_zero, mul_zero, map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero _),
      zero_add, mul_comm (PowerSeries.C (D x)), PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero d)]

end ExpTaylor

/-! ### 2. Moving vs. stationary matrix product top coefficient at `t = ∞` (`R08` L95) -/

section MovingStationaryProduct

private lemma hahn_coeff_mul_vanish {F : Type*} [Field F] {a b : F⸨X⸩} {p q : ℤ}
    (ha : ∀ m : ℤ, m < p → a.coeff m = 0) (hb : ∀ m : ℤ, m < q → b.coeff m = 0) :
    (∀ m : ℤ, m < p + q → (a * b).coeff m = 0) ∧
    (a * b).coeff (p + q) = a.coeff p * b.coeff q := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hsum : ij.1 + ij.2 = m := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h1 : ij.1 < p
    · rw [ha ij.1 h1, zero_mul]
    · rw [hb ij.2 (by omega), mul_zero]
  · rw [HahnSeries.coeff_mul]
    have hsub : Finset.antidiagonal a.isPWO_support b.isPWO_support (p + q) ⊆ {(p, q)} := by
      intro ij hij
      obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
      have hge1 : p ≤ ij.1 := by by_contra h; exact h1 (ha ij.1 (by omega))
      have hge2 : q ≤ ij.2 := by by_contra h; exact h2 (hb ij.2 (by omega))
      exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))
    rw [Finset.sum_subset hsub]
    · simp
    · intro ij hij hnot
      rw [Finset.mem_singleton.mp hij] at hnot ⊢
      by_contra hne
      exact hnot (Finset.mem_antidiagonal.mpr
        ⟨fun h0 => hne (by simp [h0]), fun h0 => hne (by simp [h0]), rfl⟩)

/-- Matrix product over a base field `F`. -/
def matListProdF {F : Type*} [Field F] : List (Matrix (Fin 2) (Fin 2) F) → Matrix (Fin 2) (Fin 2) F
  | [] => 1
  | M :: Ms => M * matListProdF Ms

/-- Moving (`Sum.inl (c, α)`) or stationary (`Sum.inr c₀`) Jacobian factor in `M₂(F⸨X⸩)`. -/
def movStatMat {F : Type*} [Field F] : Sum (F⸨X⸩ × F) F → Matrix (Fin 2) (Fin 2) F⸨X⸩
  | Sum.inl (c, _) => stdMatL c
  | Sum.inr c₀ => stdMatL (HahnSeries.C c₀)

/-- Corresponding base-field factor: rank-1 `!![1,0;0,0]` at moving slots, `!![2+c₀,-1;1,0]` at stationary. -/
def movStatBaseMat {F : Type*} [Field F] : Sum (F⸨X⸩ × F) F → Matrix (Fin 2) (Fin 2) F
  | Sum.inl _ => !![1, 0; 0, 0]
  | Sum.inr c₀ => !![2 + c₀, -1; 1, 0]

/-- **Top-Coefficient Formula at `t = ∞` (`R08` L95)**:
For any list of `j` moving slots (order `≥ -1`, `coeff (-1) = α_i`) and stationary slots (`C c₀`),
the chronological product `P` has `coeff m = 0` for `m < -j` and `coeff (-j) = (∏ α_i) • B`. -/
theorem movStat_matListProd_top_coeff {F : Type*} [Field F] :
    ∀ (L : List (Sum (F⸨X⸩ × F) F)),
      (∀ p ∈ L, ∀ c α, p = Sum.inl (c, α) → (∀ m : ℤ, m < -1 → c.coeff m = 0) ∧ c.coeff (-1) = α) →
      ∀ r s : Fin 2,
        (∀ m : ℤ, m < -((L.filter Sum.isLeft).length : ℤ) →
          (matListProd (L.map movStatMat) r s).coeff m = 0) ∧
        (matListProd (L.map movStatMat) r s).coeff (-((L.filter Sum.isLeft).length : ℤ)) =
          (L.filterMap fun p => match p with | Sum.inl (_, α) => some α | Sum.inr _ => none).prod *
            matListProdF (L.map movStatBaseMat) r s := by
  intro L
  induction L with
  | nil =>
    intro _ r s; refine ⟨fun m hm => ?_, ?_⟩
    · fin_cases r <;> fin_cases s <;> simp [matListProd, HahnSeries.coeff_one] <;> omega
    · fin_cases r <;> fin_cases s <;> simp [matListProd, matListProdF]
  | cons hd tl ih =>
    intro hspec
    have ihtl := ih fun p hp c α heq => hspec p (List.mem_cons_of_mem hd hp) c α heq
    cases hd with
    | inr c₀ =>
      intro r s
      set P_tl := matListProd (tl.map movStatMat)
      set B_tl := matListProdF (tl.map movStatBaseMat)
      set j : ℤ := ((tl.filter Sum.isLeft).length : ℤ)
      set β : F := (tl.filterMap fun p => match p with | Sum.inl (_, α) => some α | Sum.inr _ => none).prod
      have hM : ∀ u v : Fin 2, movStatMat (Sum.inr c₀) u v = HahnSeries.C (movStatBaseMat (Sum.inr c₀) u v) := by
        intro u v; fin_cases u <;> fin_cases v <;>
          simp [movStatMat, movStatBaseMat, stdMatL, map_add, map_neg, map_one, map_ofNat]
      have hentry : ∀ m : ℤ, ((movStatMat (Sum.inr c₀) * P_tl) r s).coeff m =
          ∑ t : Fin 2, movStatBaseMat (Sum.inr c₀) r t * (P_tl t s).coeff m := fun m => by
        rw [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, HahnSeries.coeff_add,
          hM r 0, hM r 1, HahnSeries.C_apply, HahnSeries.C_apply,
          ← add_zero m, HahnSeries.coeff_single_mul_add, HahnSeries.coeff_single_mul_add, add_zero]
      refine ⟨fun m hm => ?_, ?_⟩
      · change ((movStatMat (Sum.inr c₀) * P_tl) r s).coeff m = 0
        rw [hentry m]
        exact Finset.sum_eq_zero fun t _ => by rw [(ihtl t s).1 m hm, mul_zero]
      · change ((movStatMat (Sum.inr c₀) * P_tl) r s).coeff (-j) = β * (movStatBaseMat (Sum.inr c₀) * B_tl) r s
        rw [hentry (-j), Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [(ihtl t s).2]; ring
    | inl ca =>
      rcases ca with ⟨c, α⟩
      obtain ⟨hc_lt, hc_eq⟩ := hspec (Sum.inl (c, α)) List.mem_cons_self c α rfl
      intro r s
      set P_tl := matListProd (tl.map movStatMat)
      set B_tl := matListProdF (tl.map movStatBaseMat)
      set j : ℤ := ((tl.filter Sum.isLeft).length : ℤ)
      set β : F := (tl.filterMap fun p => match p with | Sum.inl (_, a) => some a | Sum.inr _ => none).prod
      have hj_eq : -(((Sum.inl (c, α) :: tl).filter Sum.isLeft).length : ℤ) = -1 + -j := by
        simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons, Nat.cast_add,
          Nat.cast_one, j]; ring
      have hM_lt : ∀ u v : Fin 2, ∀ m : ℤ, m < -1 → (movStatMat (Sum.inl (c, α)) u v).coeff m = 0 := by
        intro u v m hm; fin_cases u <;> fin_cases v
        · show ((2 : F⸨X⸩) + c).coeff m = 0
          rw [HahnSeries.coeff_add, hc_lt m hm, add_zero,
            show (2 : F⸨X⸩) = HahnSeries.C 2 from (map_ofNat _ 2).symm,
            HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_right (by omega)]
        · show (-1 : F⸨X⸩).coeff m = 0
          rw [HahnSeries.coeff_neg, HahnSeries.coeff_one, ite_eq_right (by omega), neg_zero]
        · show (1 : F⸨X⸩).coeff m = 0
          rw [HahnSeries.coeff_one, ite_eq_right (by omega)]
        · show (0 : F⸨X⸩).coeff m = 0; exact HahnSeries.coeff_zero
      have hM_eq : ∀ u v : Fin 2, (movStatMat (Sum.inl (c, α)) u v).coeff (-1) =
          α * movStatBaseMat (Sum.inl (c, α)) u v := by
        intro u v; fin_cases u <;> fin_cases v
        · show ((2 : F⸨X⸩) + c).coeff (-1) = α * 1
          rw [HahnSeries.coeff_add, hc_eq, mul_one,
            show (2 : F⸨X⸩) = HahnSeries.C 2 from (map_ofNat _ 2).symm,
            HahnSeries.C_apply, HahnSeries.coeff_single]; simp
        · show (-1 : F⸨X⸩).coeff (-1) = α * 0
          rw [HahnSeries.coeff_neg, HahnSeries.coeff_one]; simp
        · show (1 : F⸨X⸩).coeff (-1) = α * 0
          rw [HahnSeries.coeff_one]; simp
        · show (0 : F⸨X⸩).coeff (-1) = α * 0; simp
      refine ⟨fun m hm => ?_, ?_⟩
      · rw [hj_eq] at hm
        change ((movStatMat (Sum.inl (c, α)) * P_tl) r s).coeff m = 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, HahnSeries.coeff_add,
          (hahn_coeff_mul_vanish (hM_lt r 0) (ihtl 0 s).1).1 m hm,
          (hahn_coeff_mul_vanish (hM_lt r 1) (ihtl 1 s).1).1 m hm, add_zero]
      · rw [hj_eq]
        change ((movStatMat (Sum.inl (c, α)) * P_tl) r s).coeff (-1 + -j) =
          (α * β) * (movStatBaseMat (Sum.inl (c, α)) * B_tl) r s
        rw [Matrix.mul_apply, Fin.sum_univ_two, HahnSeries.coeff_add,
          (hahn_coeff_mul_vanish (hM_lt r 0) (ihtl 0 s).1).2,
          (hahn_coeff_mul_vanish (hM_lt r 1) (ihtl 1 s).1).2,
          hM_eq r 0, hM_eq r 1, (ihtl 0 s).2, (ihtl 1 s).2, Matrix.mul_apply, Fin.sum_univ_two]
        ring

end MovingStationaryProduct

/-! ### 3. Group Sharing Theorem (`R08` L95) -/

section GroupSharing

private lemma matListProdF_map_ringHom {R S : Type*} [Field R] [Field S] (φ : R →+* S)
    (L : List (Matrix (Fin 2) (Fin 2) R)) :
    (matListProdF L).map φ = matListProdF (L.map (Matrix.map · φ)) := by
  induction L with
  | nil => ext r s; fin_cases r <;> fin_cases s <;> simp [matListProdF]
  | cons M Ms ih =>
    simp only [matListProdF, List.map_cons, ← ih]
    ext r s; simp [Matrix.mul_apply, map_mul]

private lemma matListProd_eq_matListProdF {F : Type*} [Field F] (L : List (Matrix (Fin 2) (Fin 2) F⸨X⸩)) :
    matListProd L = matListProdF L := by
  induction L with
  | nil => rfl
  | cons M Ms ih => simp [matListProd, matListProdF, ih]

private lemma matListProdF_std_map {R S : Type*} [Field R] [Field S] (φ : R →+* S)
    {n : ℕ} (c : Fin n → R) :
    φ (matListProdF (List.ofFn fun i : Fin n => !![2 + c i, -1; 1, 0])).trace =
    (matListProdF (List.ofFn fun i : Fin n => !![2 + φ (c i), -1; 1, 0])).trace := by
  have hmap : (matListProdF (List.ofFn fun i : Fin n => !![2 + c i, -1; 1, 0])).map φ =
      matListProdF (List.ofFn fun i : Fin n => !![2 + φ (c i), -1; 1, 0]) := by
    rw [matListProdF_map_ringHom]; congr 1
    simp only [List.map_ofFn]; congr 1; funext i
    apply Matrix.ext; intro r s; dsimp only [Function.comp_apply]; rw [Matrix.map_apply]
    fin_cases r <;> fin_cases s <;> simp [map_add, map_neg, map_one, map_zero, map_ofNat]
  rw [Matrix.trace_fin_two, map_add, Matrix.trace_fin_two]
  simpa [Matrix.map_apply] using congrArg (fun M => M 0 0 + M 1 1) hmap

private lemma ofPowerSeries_X_transcendental (L_alg : Type*) [Field L_alg] :
    Transcendental L_alg (HahnSeries.ofPowerSeries ℤ L_alg (PowerSeries.X : L_alg⟦X⟧)) := by
  let toL : L_alg⟦X⟧ →+* L_alg⸨X⸩ := HahnSeries.ofPowerSeries ℤ L_alg
  have htoL_C : ∀ x : L_alg, toL (PowerSeries.C x) = HahnSeries.C x := fun x => by
    ext l; change ((PowerSeries.C x : L_alg⟦X⟧) : L_alg⸨X⸩).coeff l = _; cases l with
    | ofNat d =>
      change ((PowerSeries.C x : L_alg⟦X⟧) : L_alg⸨X⸩).coeff (d : ℤ) = (HahnSeries.C x).coeff (d : ℤ)
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_C, HahnSeries.C_apply,
        HahnSeries.coeff_single]
      cases d with | zero => simp | succ d => simp; omega
    | negSucc d =>
      rw [PowerSeries.coeff_coe, ite_eq_left (Int.negSucc_lt_zero d), HahnSeries.C_apply,
        HahnSeries.coeff_single]; simp
  have halg_C : ∀ x : L_alg, algebraMap L_alg L_alg⸨X⸩ x = HahnSeries.C x := fun x => htoL_C x
  rintro ⟨P, hP_ne, hP0⟩
  have haev : ∀ Q : L_alg[X],
      Polynomial.aeval (toL PowerSeries.X) Q = toL (Polynomial.aeval (PowerSeries.X : L_alg⟦X⟧) Q) := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial e c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
        show algebraMap L_alg L_alg⟦X⟧ c = PowerSeries.C c from rfl, htoL_C, halg_C]
  have hps : ∀ (d : ℕ) (Q : L_alg[X]),
      PowerSeries.coeff d (Polynomial.aeval (PowerSeries.X : L_alg⟦X⟧) Q) = Q.coeff d := fun d Q => by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq]
    | monomial e c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, map_smul, PowerSeries.coeff_X_pow, Polynomial.coeff_monomial, smul_eq_mul]
      by_cases h : d = e
      · subst h; simp
      · simp [h, Ne.symm h]
  have hcoeff : ∀ d : ℕ, P.coeff d = 0 := fun d => by
    have hc := congrArg (fun f : L_alg⸨X⸩ => f.coeff (d : ℤ)) hP0
    rw [HahnSeries.coeff_zero, haev P] at hc
    change ((Polynomial.aeval (PowerSeries.X : L_alg⟦X⟧) P : L_alg⟦X⟧) : L_alg⸨X⸩).coeff (d : ℤ) = 0 at hc
    rwa [LaurentSeries.coeff_coe_powerSeries, hps d P] at hc
  exact hP_ne (Polynomial.ext fun d => by rw [hcoeff d, Polynomial.coeff_zero])

/-- **Group Sharing Theorem (`R08` L95)**:
If a source block and a target block have equal traces over an algebraic extension `L_alg` of
`F = k(u)`, a derivation `D_L` translates each `L_src i` by a constant `δ_src i ∈ k` (with at
least one `δ_src i ≠ 0`) while keeping every `L_tgt j` constant (`D_L (L_tgt j) = 0`), all
`C_src i ≠ 0` and `C_tgt j ≠ 0`, and the modified source trace (replacing moving slots by
`!![1, 0; 0, 0]`) is nonzero, then we reach a contradiction. -/
theorem group_sharing_of_trace_eq
    {k L_alg : Type*} [Field k] [DecidableEq k] [Field L_alg] [CharZero L_alg] [Algebra k L_alg]
    {I_k : k} (hI : I_k ^ 2 = -1)
    (D_L : Derivation k L_alg L_alg)
    {n m : ℕ}
    (K_src : Fin n → k) (L_src C_src : Fin n → L_alg) (δ_src : Fin n → k)
    (hC_src_ne : ∀ i, C_src i ≠ 0)
    (hC_src_sq : ∀ i, (C_src i) ^ 2 = (algebraMap k L_alg (K_src i)) ^ 2 - (L_src i) ^ 2)
    (hDL_src : ∀ i, D_L (L_src i) = algebraMap k L_alg (δ_src i))
    (K_tgt : Fin m → k) (L_tgt C_tgt : Fin m → L_alg)
    (hC_tgt_ne : ∀ j, C_tgt j ≠ 0)
    (hC_tgt_sq : ∀ j, (C_tgt j) ^ 2 = (algebraMap k L_alg (K_tgt j)) ^ 2 - (L_tgt j) ^ 2)
    (hDL_tgt : ∀ j, D_L (L_tgt j) = 0)
    (htr_eq : (matListProdF (List.ofFn fun i : Fin n => !![2 + C_src i, -1; 1, 0])).trace =
              (matListProdF (List.ofFn fun j : Fin m => !![2 + C_tgt j, -1; 1, 0])).trace)
    (hmov_ex : ∃ i : Fin n, δ_src i ≠ 0)
    (hmod_tr_ne : (matListProdF (List.ofFn fun i : Fin n =>
      if δ_src i = 0 then !![2 + C_src i, -1; 1, 0] else !![1, 0; 0, 0])).trace ≠ 0) :
    False := by
  have hIk_ne : I_k ≠ 0 := fun h0 => by
    have h1 := congrArg (algebraMap k L_alg) hI
    rw [h0, zero_pow two_ne_zero, map_zero, map_neg, map_one] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  let toL : L_alg⟦X⟧ →+* L_alg⸨X⸩ := HahnSeries.ofPowerSeries ℤ L_alg
  let τ : L_alg →+* L_alg⸨X⸩ := toL.comp (expTaylor D_L).toRingHom
  have htoL_coe : ∀ f : L_alg⟦X⟧, toL f = (f : L_alg⸨X⸩) := fun _ => rfl
  have htoL_C : ∀ x : L_alg, toL (PowerSeries.C x) = HahnSeries.C x := fun x => by
    ext l; rw [htoL_coe]; cases l with
    | ofNat d =>
      change ((PowerSeries.C x : L_alg⟦X⟧) : L_alg⸨X⸩).coeff (d : ℤ) = (HahnSeries.C x).coeff (d : ℤ)
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_C, HahnSeries.C_apply,
        HahnSeries.coeff_single]
      cases d with
      | zero => simp
      | succ d => simp; omega
    | negSucc d =>
      rw [PowerSeries.coeff_coe, ite_eq_left (Int.negSucc_lt_zero d), HahnSeries.C_apply,
        HahnSeries.coeff_single]; simp
  have halg_C : ∀ x : L_alg, algebraMap L_alg L_alg⸨X⸩ x = HahnSeries.C x := fun x => by
    change HahnSeries.ofPowerSeries ℤ L_alg (PowerSeries.C x) = HahnSeries.C x
    exact htoL_C x
  have hD_const_C : ∀ (K₀ : k) (L₀ C₀ : L_alg), C₀ ≠ 0 →
      C₀ ^ 2 = (algebraMap k L_alg K₀) ^ 2 - L₀ ^ 2 → D_L L₀ = 0 → D_L C₀ = 0 := fun K₀ L₀ C₀ hC hsq hDL0 => by
    have hd := congrArg D_L hsq
    rw [D_L.leibniz_pow, map_sub, D_L.leibniz_pow, D_L.leibniz_pow, D_L.map_algebraMap, hDL0] at hd
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hd
    simp only [mul_zero, smul_zero, sub_self, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at hd
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left two_ne_zero)).resolve_left hC
  have hτ_const : ∀ x : L_alg, D_L x = 0 → τ x = HahnSeries.C x := fun x hx => by
    change toL (expTaylor D_L x) = HahnSeries.C x
    rw [expTaylor_of_deriv_eq_zero D_L hx, htoL_C]
  have hτ_tgt : ∀ j : Fin m, τ (C_tgt j) = HahnSeries.C (C_tgt j) := fun j =>
    hτ_const _ (hD_const_C _ _ _ (hC_tgt_ne j) (hC_tgt_sq j) (hDL_tgt j))
  have hτ_src_stat : ∀ i : Fin n, δ_src i = 0 → τ (C_src i) = HahnSeries.C (C_src i) := fun i h0 =>
    hτ_const _ (hD_const_C _ _ _ (hC_src_ne i) (hC_src_sq i) (by rw [hDL_src i, h0, map_zero]))
  -- Step 2: `tL = toL X` is transcendental over `L_alg`; embed `L_alg(tL) →+* L_alg⸨s⸩` via `tL ↦ s⁻¹`
  let tL : L_alg⸨X⸩ := toL PowerSeries.X
  have htL_tr : Transcendental L_alg tL := ofPowerSeries_X_transcendental L_alg
  let Kt := IntermediateField.adjoin L_alg ({tL} : Set L_alg⸨X⸩)
  obtain ⟨φ₀, hφ₀_base, hφ₀_t⟩ := embedTranscendentalInvLaurent htL_tr
  have hτ_Lsrc : ∀ i : Fin n, τ (L_src i) =
      HahnSeries.C (L_src i) + HahnSeries.C (algebraMap k L_alg (δ_src i)) * tL := fun i => by
    change toL (expTaylor D_L (L_src i)) = _
    rw [expTaylor_of_deriv_const D_L (by rw [hDL_src i, D_L.map_algebraMap]), hDL_src i,
      map_add, map_mul, htoL_C, htoL_C]
  let a_sq : Fin n → Kt := fun i =>
    (algebraMap L_alg Kt (algebraMap k L_alg (K_src i))) ^ 2 -
      (algebraMap L_alg Kt (L_src i) +
        algebraMap L_alg Kt (algebraMap k L_alg (δ_src i)) *
          ⟨tL, IntermediateField.subset_adjoin L_alg {tL} rfl⟩) ^ 2
  have hKt_val : ∀ x : L_alg, Kt.val (algebraMap L_alg Kt x) = HahnSeries.C x := fun x => halg_C x
  have hsq_eq : ∀ i : Fin n, (τ (C_src i)) ^ 2 = algebraMap Kt L_alg⸨X⸩ (a_sq i) := fun i => by
    have h1 := congrArg τ (hC_src_sq i)
    rw [map_pow, map_sub, map_pow, map_pow, hτ_Lsrc i,
      hτ_const _ (D_L.map_algebraMap (K_src i))] at h1
    rw [h1]; change _ = Kt.val (a_sq i)
    simp only [a_sq, map_sub, map_pow, map_add, map_mul, hKt_val]; rfl
  have hφ₀_sq : ∀ i : Fin n, φ₀ (a_sq i) =
      HahnSeries.C ((algebraMap k L_alg (K_src i)) ^ 2) -
        (HahnSeries.C (L_src i) + HahnSeries.C (algebraMap k L_alg (δ_src i)) * HahnSeries.single (-1) 1) ^ 2 := fun i => by
    dsimp only [a_sq]
    rw [map_sub, map_pow, map_pow, map_add, map_mul, hφ₀_t, hφ₀_base, hφ₀_base, hφ₀_base, map_pow]
  have hsplit : ∀ i : Fin n, ∃ s : L_alg⸨X⸩, s ^ 2 = φ₀ (a_sq i) := fun i => by
    by_cases hδ : δ_src i = 0
    · refine ⟨HahnSeries.C (C_src i), ?_⟩
      rw [hφ₀_sq i, hδ, map_zero, map_zero, zero_mul, add_zero,
        ← map_pow (HahnSeries.C : L_alg →+* L_alg⸨X⸩),
        ← map_pow (HahnSeries.C : L_alg →+* L_alg⸨X⸩),
        ← map_sub (HahnSeries.C : L_alg →+* L_alg⸨X⸩), ← hC_src_sq i]
    · let α : L_alg := algebraMap k L_alg (I_k * δ_src i)
      have hα_ne : α ≠ 0 := (map_ne_zero_iff _ (algebraMap k L_alg).injective).mpr (mul_ne_zero hIk_ne hδ)
      let r_rem : L_alg⸨X⸩ :=
        HahnSeries.C ((algebraMap k L_alg (K_src i)) ^ 2 - (L_src i) ^ 2) -
          HahnSeries.single (-1) (2 * L_src i * algebraMap k L_alg (δ_src i))
      have hr_van : ∀ l : ℤ, l ≤ 2 * (-1) → r_rem.coeff l = 0 := fun l hl => by
        simp only [r_rem, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single,
          ite_eq_right (show l ≠ 0 by omega), ite_eq_right (show l ≠ -1 by omega), sub_zero]
      obtain ⟨s, hs_sq, _, _⟩ := laurentSqrt_exists hα_ne hr_van
      refine ⟨s, hs_sq.trans ?_⟩
      rw [hφ₀_sq i]
      have hI_sq : (algebraMap k L_alg I_k) ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
      have hα_sq : (HahnSeries.single (-1) α : L_alg⸨X⸩) ^ 2 =
          -(HahnSeries.C (algebraMap k L_alg (δ_src i)) * HahnSeries.single (-1) 1) ^ 2 := by
        rw [sq, HahnSeries.single_mul_single, HahnSeries.C_apply, HahnSeries.single_mul_single,
          sq, HahnSeries.single_mul_single, ← HahnSeries.single_neg]
        congr 1; simp only [α, map_mul, mul_one]; linear_combination (algebraMap k L_alg (δ_src i)) ^ 2 * hI_sq
      have hcross : 2 * HahnSeries.C (L_src i) *
          (HahnSeries.C (algebraMap k L_alg (δ_src i)) * HahnSeries.single (-1) 1) =
          HahnSeries.single (-1) (2 * L_src i * algebraMap k L_alg (δ_src i)) := by
        rw [show (2 : L_alg⸨X⸩) = HahnSeries.C 2 from (map_ofNat _ 2).symm,
          HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.C_apply,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
        simp [mul_assoc]
      rw [add_sq, sub_add_eq_sub_sub, sub_add_eq_sub_sub,
        ← map_pow (HahnSeries.C : L_alg →+* L_alg⸨X⸩), hcross,
        ← map_sub (HahnSeries.C : L_alg →+* L_alg⸨X⸩)]
      dsimp only [r_rem]; linear_combination hα_sq
  -- Step 3: Extend `φ₀` to `K_ext = Kt(τ (C_src)) →+* L_alg⸨s⸩`
  let K_ext := IntermediateField.adjoin Kt (Set.range fun i : Fin n => τ (C_src i))
  obtain ⟨φ, hφ_Kt⟩ := exists_extend_quadratics_hom φ₀ (fun i => τ (C_src i)) a_sq hsq_eq hsplit
  let c_ext : Fin n → L_alg⸨X⸩ := fun i => φ ⟨τ (C_src i), IntermediateField.subset_adjoin Kt _ ⟨i, rfl⟩⟩
  have hc_stat : ∀ i : Fin n, δ_src i = 0 → c_ext i = HahnSeries.C (C_src i) := fun i hδ => by
    have hval : ((algebraMap Kt K_ext (algebraMap L_alg Kt (C_src i)) : K_ext) : L_alg⸨X⸩) =
        HahnSeries.C (C_src i) := halg_C (C_src i)
    have heq : (⟨τ (C_src i), IntermediateField.subset_adjoin Kt _ ⟨i, rfl⟩⟩ : K_ext) =
        algebraMap Kt K_ext (algebraMap L_alg Kt (C_src i)) :=
      Subtype.ext ((hτ_src_stat i hδ).trans hval.symm)
    dsimp only [c_ext]; rw [heq, hφ_Kt, hφ₀_base]
  have hc_mov : ∀ i : Fin n, δ_src i ≠ 0 →
      (∀ l : ℤ, l < -1 → (c_ext i).coeff l = 0) ∧
      ((c_ext i).coeff (-1)) ^ 2 = -(algebraMap k L_alg (δ_src i)) ^ 2 := fun i hδ => by
    have hcsq : (c_ext i) ^ 2 = φ₀ (a_sq i) := by
      dsimp only [c_ext]; rw [← map_pow, ← hφ_Kt]; congr 1; exact Subtype.ext (hsq_eq i)
    have hφ_expand : φ₀ (a_sq i) =
        HahnSeries.single 0 ((algebraMap k L_alg (K_src i)) ^ 2 - (L_src i) ^ 2) -
        HahnSeries.single (-1) (2 * L_src i * algebraMap k L_alg (δ_src i)) -
        HahnSeries.single (-2) ((algebraMap k L_alg (δ_src i)) ^ 2) := by
      rw [hφ₀_sq i, add_sq, sub_add_eq_sub_sub, sub_add_eq_sub_sub,
        ← map_pow (HahnSeries.C : L_alg →+* L_alg⸨X⸩),
        ← map_sub (HahnSeries.C : L_alg →+* L_alg⸨X⸩),
        HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.C_apply,
        show (2 : L_alg⸨X⸩) = HahnSeries.single 0 2 from by rw [← HahnSeries.C_apply, map_ofNat],
        HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      have hsq_term : (HahnSeries.single (0 + -1) (algebraMap k L_alg (δ_src i) * 1) : L_alg⸨X⸩) ^ 2 =
          HahnSeries.single (-2) ((algebraMap k L_alg (δ_src i)) ^ 2) := by
        rw [sq, HahnSeries.single_mul_single]; simp [sq]
      rw [hsq_term]; simp [mul_assoc]
    have hvan : ∀ l : ℤ, l < -1 → (c_ext i).coeff l = 0 := fun l hl => by
      by_contra hne
      have hord : (c_ext i).order ≤ l := HahnSeries.order_le_of_coeff_ne_zero hne
      have hne0 : c_ext i ≠ 0 := fun h0 => hne (by rw [h0, HahnSeries.coeff_zero])
      have hsq_ord : ((c_ext i) ^ 2).order = 2 * (c_ext i).order := by
        rw [sq, HahnSeries.order_mul hne0 hne0, two_mul]
      set ord2 := ((c_ext i) ^ 2).order
      have h2l : ord2 < -2 := by omega
      have hlc : ((c_ext i) ^ 2).coeff ord2 ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero 2 hne0)
      rw [hcsq, hφ_expand, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
        HahnSeries.coeff_single, HahnSeries.coeff_single, HahnSeries.coeff_single,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        sub_zero, sub_zero] at hlc
      exact hlc rfl
    refine ⟨hvan, ?_⟩
    have hcoeff2 := (hahn_coeff_mul_vanish hvan hvan).2
    rw [← sq, show (-1 : ℤ) + -1 = -2 by norm_num, hcsq, hφ_expand, HahnSeries.coeff_sub,
      HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single,
      HahnSeries.coeff_single, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left rfl, sub_zero, zero_sub] at hcoeff2
    rw [sq]; exact hcoeff2.symm
  -- Step 4: Compare `coeff (-j_mov)` of `φ(τ(tr_src))` and `φ(τ(tr_tgt))`
  let L_slots : List (Sum (L_alg⸨X⸩ × L_alg) L_alg) :=
    List.ofFn fun i : Fin n =>
      if δ_src i = 0 then Sum.inr (C_src i) else Sum.inl (c_ext i, (c_ext i).coeff (-1))
  have hspec : ∀ p ∈ L_slots, ∀ c α, p = Sum.inl (c, α) →
      (∀ l : ℤ, l < -1 → c.coeff l = 0) ∧ c.coeff (-1) = α := by
    intro p hp c α heq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    by_cases hδ : δ_src i = 0
    · simp [hδ] at heq
    · simp only [hδ, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; exact ⟨(hc_mov i hδ).1, rfl⟩
  have htop := movStat_matListProd_top_coeff L_slots hspec
  set j_mov : ℤ := ((L_slots.filter Sum.isLeft).length : ℤ)
  set β : L_alg := (L_slots.filterMap fun p => match p with | Sum.inl (_, α) => some α | Sum.inr _ => none).prod
  have hj_pos : 0 < j_mov := by
    obtain ⟨i₀, hi₀⟩ := hmov_ex
    have hmem : Sum.inl (c_ext i₀, (c_ext i₀).coeff (-1)) ∈ L_slots.filter Sum.isLeft := by
      rw [List.mem_filter]; refine ⟨List.mem_ofFn.mpr ⟨i₀, by simp [hi₀]⟩, rfl⟩
    exact Nat.cast_pos.mpr (List.length_pos_of_mem hmem)
  have hβ_ne : β ≠ 0 := by
    apply List.prod_ne_zero; intro h0
    obtain ⟨p, hp, hmap⟩ := List.mem_filterMap.mp h0
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    by_cases hδ : δ_src i = 0
    · simp [hδ] at hmap
    · simp only [hδ, ↓reduceIte, Option.some.injEq] at hmap
      have hsq0 := (hc_mov i hδ).2; rw [hmap, zero_pow two_ne_zero] at hsq0
      have hδL : algebraMap k L_alg (δ_src i) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap k L_alg).injective).mpr hδ
      exact pow_ne_zero 2 hδL (neg_eq_zero.mp hsq0.symm)
  have hbase_eq : L_slots.map movStatBaseMat =
      List.ofFn fun i : Fin n => if δ_src i = 0 then !![2 + C_src i, -1; 1, 0] else !![1, 0; 0, 0] := by
    simp only [L_slots, List.map_ofFn]; congr 1; funext i
    by_cases hδ : δ_src i = 0 <;> simp [hδ, movStatBaseMat]
  let tr_src_K : K_ext := (matListProdF (List.ofFn fun i : Fin n =>
    !![2 + (⟨τ (C_src i), IntermediateField.subset_adjoin Kt _ ⟨i, rfl⟩⟩ : K_ext), -1; 1, 0])).trace
  have hφ_tr_src : φ tr_src_K = (matListProd (L_slots.map movStatMat)).trace := by
    rw [matListProd_eq_matListProdF]
    change φ (matListProdF (List.ofFn fun i : Fin n =>
      !![2 + (⟨τ (C_src i), IntermediateField.subset_adjoin Kt _ ⟨i, rfl⟩⟩ : K_ext), -1; 1, 0])).trace = _
    rw [matListProdF_std_map φ]
    congr 1; congr 1
    simp only [L_slots, List.map_ofFn]; congr 1; funext i
    dsimp only [Function.comp_apply]
    by_cases hδ : δ_src i = 0
    · simp only [hδ, ↓reduceIte, movStatMat, stdMatL, ← hc_stat i hδ]; rfl
    · simp only [hδ, ↓reduceIte, movStatMat, stdMatL]; rfl
  have htr_const : tr_src_K = algebraMap Kt K_ext (algebraMap L_alg Kt
      (matListProdF (List.ofFn fun j : Fin m => !![2 + C_tgt j, -1; 1, 0])).trace) := by
    apply Subtype.ext
    have hsrc_val : (tr_src_K : L_alg⸨X⸩) = τ (matListProdF (List.ofFn fun i : Fin n =>
        !![2 + C_src i, -1; 1, 0])).trace := by
      change K_ext.val.toRingHom tr_src_K = _
      rw [matListProdF_std_map K_ext.val.toRingHom, matListProdF_std_map τ]; rfl
    have htgt_val : τ (matListProdF (List.ofFn fun j : Fin m => !![2 + C_tgt j, -1; 1, 0])).trace =
        HahnSeries.C (matListProdF (List.ofFn fun j : Fin m => !![2 + C_tgt j, -1; 1, 0])).trace := by
      rw [matListProdF_std_map τ, matListProdF_std_map (HahnSeries.C : L_alg →+* L_alg⸨X⸩)]
      congr 1; congr 1; congr 1; funext j; rw [hτ_tgt j]
    exact hsrc_val.trans ((congrArg τ htr_eq).trans (htgt_val.trans (halg_C _).symm))
  have hcoeff_zero : ((matListProd (L_slots.map movStatMat)).trace).coeff (-j_mov) = 0 := by
    rw [← hφ_tr_src, htr_const, hφ_Kt, hφ₀_base, HahnSeries.C_apply, HahnSeries.coeff_single,
      ite_eq_right (by omega)]
  have hcoeff_top : ((matListProd (L_slots.map movStatMat)).trace).coeff (-j_mov) =
      β * (matListProdF (L_slots.map movStatBaseMat)).trace := by
    rw [Matrix.trace_fin_two, HahnSeries.coeff_add, (htop 0 0).2, (htop 1 1).2,
      Matrix.trace_fin_two, mul_add]
  rw [hcoeff_top, hbase_eq] at hcoeff_zero
  exact hmod_tr_ne ((mul_eq_zero.mp hcoeff_zero).resolve_left hβ_ne)

end GroupSharing

end SmallParameterStandardMap.Rigidity.R08
