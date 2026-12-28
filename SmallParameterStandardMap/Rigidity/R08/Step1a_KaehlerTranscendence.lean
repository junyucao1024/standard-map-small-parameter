module

public import Mathlib.Algebra.Notation.Bracket
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

/-!
# Track 5 (`R08`, Stage 1a, `≤ 600` lines): Kähler Differentials, Trace/Norm & Laurent Residues
-/
set_option autoImplicit false
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra Polynomial TensorProduct
open scoped BigOperators LaurentSeries PowerSeries TensorProduct

/-! ### 1. Formally étale derivation extension and commuting partial derivations -/

noncomputable def extendDerivationOfFormallyEtale
    {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup M] [Module R M] [Module S M] [Module T M]
    [IsScalarTower R S M] [IsScalarTower R T M] [IsScalarTower S T M]
    (D₀ : Derivation R S M) : Derivation R T M :=
  ((D₀.liftKaehlerDifferential.liftBaseChange T).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap).compDer
      (KaehlerDifferential.D R T)

@[simp]
lemma extendDerivationOfFormallyEtale_algebraMap
    {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup M] [Module R M] [Module S M] [Module T M]
    [IsScalarTower R S M] [IsScalarTower R T M] [IsScalarTower S T M]
    (D₀ : Derivation R S M) (s : S) :
    extendDerivationOfFormallyEtale D₀ (algebraMap S T s) = D₀ s := by
  change (D₀.liftKaehlerDifferential.liftBaseChange T)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm
      (KaehlerDifferential.D R T (algebraMap S T s))) = D₀ s
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

lemma derivation_ext_of_formallyEtale
    {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup M] [Module R M] [Module S M] [Module T M]
    [IsScalarTower R S M] [IsScalarTower R T M] [IsScalarTower S T M]
    {D₁ D₂ : Derivation R T M}
    (h : ∀ s : S, D₁ (algebraMap S T s) = D₂ (algebraMap S T s)) : D₁ = D₂ := by
  apply (KaehlerDifferential.linearMapEquivDerivation R T).symm.injective
  have hcomp : D₁.liftKaehlerDifferential.comp (KaehlerDifferential.mapBaseChange R S T) =
      D₂.liftKaehlerDifferential.comp (KaehlerDifferential.mapBaseChange R S T) := by
    apply LinearMap.restrictScalars_injective S
    apply TensorProduct.ext'
    intro t ω
    have hω : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨a, rfl⟩
      simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply,
        KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
        map_smul, Derivation.liftKaehlerDifferential_comp_D, h a]
    | zero => simp
    | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
    | smul b x _ hx =>
      simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply,
        KaehlerDifferential.mapBaseChange_tmul, map_smul,
        ← IsScalarTower.algebraMap_smul T b] at hx ⊢
      rw [smul_comm t, smul_comm t, hx]
  apply LinearMap.ext; intro ω
  obtain ⟨y, hy⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).surjective ω
  change D₁.liftKaehlerDifferential ω = D₂.liftKaehlerDifferential ω
  rw [← hy]; exact LinearMap.congr_fun hcomp y

section TranscendenceBasisDerivations

variable {k K ι : Type*} [Field k] [Field K] [CharZero k] [Algebra k K]

lemma formallyEtale_adjoin_of_isTranscendenceBasis {t : ι → K} (ht : IsTranscendenceBasis k t) :
    Algebra.FormallyEtale (Algebra.adjoin k (Set.range t)) K := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let R₀ := Algebra.adjoin k (Set.range t)
  let F₀ := IntermediateField.adjoin k (Set.range t)
  have : Algebra.FormallyEtale R₀ F₀ := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R₀)
  have : Algebra.IsAlgebraic F₀ K := ht.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap k F₀).injective
  have : Algebra.FormallyEtale F₀ K := Algebra.FormallyEtale.of_isSeparable F₀ K
  exact Algebra.FormallyEtale.comp R₀ F₀ K

noncomputable def adjoinPDeriv [DecidableEq ι] {t : ι → K}
    (ht : IsTranscendenceBasis k t) (l : ι) :
    Derivation k (Algebra.adjoin k (Set.range t)) K :=
  let e : MvPolynomial ι k ≃ₐ[k] Algebra.adjoin k (Set.range t) := ht.1.aevalEquiv
  { toFun := fun x => (e (MvPolynomial.pderiv l (e.symm x)) : K)
    map_add' := fun x y => by simp only [map_add, Subalgebra.coe_add]
    map_smul' := fun c x => by
      change (e (MvPolynomial.pderiv l (e.symm (c • x))) : K) =
        c • (e (MvPolynomial.pderiv l (e.symm x)) : K)
      rw [_root_.map_smul e.symm c x, (MvPolynomial.pderiv l).map_smul, _root_.map_smul e c]; rfl
    map_one_eq_zero' := by
      change (e (MvPolynomial.pderiv l (e.symm 1)) : K) = 0; simp
    leibniz' := fun x y => by
      change (e (MvPolynomial.pderiv l (e.symm (x * y))) : K) =
        (x : K) * (e (MvPolynomial.pderiv l (e.symm y)) : K) +
          (y : K) * (e (MvPolynomial.pderiv l (e.symm x)) : K)
      rw [map_mul, (MvPolynomial.pderiv l).leibniz]; simp [smul_eq_mul] }

/-- The `l`-th partial `k`-derivation on `K` for transcendence basis `t : ι → K` (`CharZero k`). -/
noncomputable def partialDer [DecidableEq ι] {t : ι → K}
    (ht : IsTranscendenceBasis k t) (l : ι) : Derivation k K K :=
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range t)) K :=
    formallyEtale_adjoin_of_isTranscendenceBasis ht
  extendDerivationOfFormallyEtale (adjoinPDeriv ht l)

lemma partialDer_apply_basis [DecidableEq ι] {t : ι → K}
    (ht : IsTranscendenceBasis k t) (l m : ι) :
    partialDer ht l (t m) = if m = l then 1 else 0 := by
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range t)) K :=
    formallyEtale_adjoin_of_isTranscendenceBasis ht
  let R₀ := Algebra.adjoin k (Set.range t)
  let tm : R₀ := ⟨t m, subset_adjoin ⟨m, rfl⟩⟩
  have htm : t m = algebraMap R₀ K tm := rfl
  rw [htm, partialDer, extendDerivationOfFormallyEtale_algebraMap]
  let e : MvPolynomial ι k ≃ₐ[k] R₀ := ht.1.aevalEquiv
  have heX : e (MvPolynomial.X m) = tm := by
    ext; change MvPolynomial.aeval t (MvPolynomial.X m) = t m; simp
  have hsymm : e.symm tm = MvPolynomial.X m := (AlgEquiv.symm_apply_eq e).mpr heX.symm
  change (e (MvPolynomial.pderiv l (e.symm tm)) : K) = _
  rw [hsymm, MvPolynomial.pderiv_X]
  split_ifs with hml
  · subst hml; simp
  · simp [Pi.single_eq_of_ne' (fun h => hml h.symm)]

/-- Every `k`-derivation `D : Derivation k K M` expands as `D x = ∑ l, (partialDer ht l x) • D (t l)`. -/
lemma derivation_eq_sum_partialDer [Fintype ι] [DecidableEq ι] {t : ι → K}
    (ht : IsTranscendenceBasis k t)
    {M : Type*} [AddCommGroup M] [Module k M] [Module K M] [IsScalarTower k K M]
    (D : Derivation k K M) (x : K) :
    D x = ∑ l : ι, (partialDer ht l x) • D (t l) := by
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range t)) K :=
    formallyEtale_adjoin_of_isTranscendenceBasis ht
  let R₀ := Algebra.adjoin k (Set.range t)
  let D_sum : Derivation k K M :=
    { toFun := fun y => ∑ l : ι, (partialDer ht l y) • D (t l)
      map_add' := fun y z => by simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        change (∑ l : ι, (partialDer ht l (c • y)) • D (t l)) =
          c • ∑ l : ι, (partialDer ht l y) • D (t l)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [(partialDer ht l).map_smul, smul_assoc]
      map_one_eq_zero' := by
        change (∑ l : ι, (partialDer ht l 1) • D (t l)) = 0
        simp only [Derivation.map_one_eq_zero, zero_smul, Finset.sum_const_zero]
      leibniz' := fun y z => by
        change (∑ l : ι, (partialDer ht l (y * z)) • D (t l)) =
          y • (∑ l : ι, (partialDer ht l z) • D (t l)) +
            z • (∑ l : ι, (partialDer ht l y) • D (t l))
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [(partialDer ht l).leibniz, add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul] }
  suffices hEq : D = D_sum by exact Derivation.congr_fun hEq x
  have hOnRange : Set.EqOn D D_sum (Set.range t) := by
    rintro _ ⟨m, rfl⟩
    change D (t m) = ∑ l : ι, (partialDer ht l (t m)) • D (t l)
    simp [partialDer_apply_basis]
  have hOnR₀ := Derivation.eqOn_adjoin (R := k) hOnRange
  exact derivation_ext_of_formallyEtale (S := R₀) fun s => hOnR₀ s.2

/-- The dual partial derivations `partialDer ht l` and `partialDer ht l'` commute on `K`. -/
lemma partialDer_comm [DecidableEq ι] {t : ι → K}
    (ht : IsTranscendenceBasis k t) (l l' : ι) (x : K) :
    partialDer ht l (partialDer ht l' x) = partialDer ht l' (partialDer ht l x) := by
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range t)) K :=
    formallyEtale_adjoin_of_isTranscendenceBasis ht
  let R₀ := Algebra.adjoin k (Set.range t)
  let C : Derivation k K K := ⁅partialDer ht l, partialDer ht l'⁆
  have hOnRange : Set.EqOn C (0 : Derivation k K K) (Set.range t) := by
    rintro _ ⟨m, rfl⟩
    change partialDer ht l (partialDer ht l' (t m)) - partialDer ht l' (partialDer ht l (t m)) = 0
    simp only [partialDer_apply_basis]; split_ifs <;> simp
  have hC0 : C = 0 := derivation_ext_of_formallyEtale (S := R₀)
    fun s => Derivation.eqOn_adjoin (R := k) hOnRange s.2
  have hx : C x = 0 := by rw [hC0]; rfl
  exact sub_eq_zero.mp hx

end TranscendenceBasisDerivations

/-! ### 2. Field derivations on `x ^ m`, `a / b`, `Algebra.trace`, and `Algebra.norm` -/

section FieldAndTraceDerivations

lemma derivation_div {k₀ F : Type*} [CommRing k₀] [Field F] [Algebra k₀ F]
    (D : Derivation k₀ F F) (a : F) {b : F} (hb : b ≠ 0) :
    D (a / b) = (b * D a - a * D b) / (b ^ 2) := by
  have hleib := congrArg D (div_mul_cancel₀ a hb).symm
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hleib
  have h2 : b * D a = (a / b * b) * D b + b ^ 2 * D (a / b) := by linear_combination b * hleib
  rw [div_mul_cancel₀ a hb] at h2
  rw [eq_div_iff (pow_ne_zero 2 hb)]; linear_combination -h2

lemma derivation_zpow {k₀ F : Type*} [CommRing k₀] [Field F] [Algebra k₀ F]
    (D : Derivation k₀ F F) {x : F} (hx : x ≠ 0) (m : ℤ) :
    D (x ^ m) = (m : F) * x ^ (m - 1) * D x := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel,
        show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega, zpow_natCast]; push_cast; ring
  | negSucc n =>
    rw [zpow_negSucc, ← one_div, derivation_div D 1 (pow_ne_zero (n + 1) hx),
      D.map_one_eq_zero, mul_zero, zero_sub, one_mul, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.add_sub_cancel, show Int.negSucc n - 1 = -((n + 2 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, Int.negSucc_eq]; push_cast
    have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
    have hx1 : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx
    rw [show x ^ (n + 2) = x ^ (n + 1) * x by rw [pow_succ]]; field_simp [hx, hxn, hx1]; ring

lemma derivation_prod_div {k₀ Ω α : Type*} [CommRing k₀] [Field Ω] [Algebra k₀ Ω]
    (D : Derivation k₀ Ω Ω) (s : Finset α) (f : α → Ω) (hf : ∀ a ∈ s, f a ≠ 0) :
    D (∏ a ∈ s, f a) / (∏ a ∈ s, f a) = ∑ a ∈ s, D (f a) / f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, f b ≠ 0 := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hprod_s : (∏ b ∈ s, f b) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert has, Finset.sum_insert has, D.leibniz, smul_eq_mul, smul_eq_mul, ← ih hfs]
    field_simp [hfa, hprod_s]; ring

private lemma algHom_intertwine_extended_deriv
    {k₀ F L Ω : Type*} [CommRing k₀] [Field F] [Field L] [Field Ω] [CharZero F]
    [Algebra k₀ F] [Algebra k₀ L] [Algebra F L] [IsScalarTower k₀ F L]
    [Algebra k₀ Ω] [Algebra F Ω] [IsScalarTower k₀ F Ω]
    [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic F Ω]
    (D_F : Derivation k₀ F F) (D_L : Derivation k₀ L L) (D_Ω : Derivation k₀ Ω Ω)
    (hDL : ∀ a : F, D_L (algebraMap F L a) = algebraMap F L (D_F a))
    (hDΩ : ∀ a : F, D_Ω (algebraMap F Ω a) = algebraMap F Ω (D_F a))
    (σ : L →ₐ[F] Ω) (x : L) :
    σ (D_L x) = D_Ω (σ x) := by
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let _ : Algebra L Ω := σ.toRingHom.toAlgebra
  have hcomm_k : ∀ c : k₀, algebraMap k₀ Ω c = σ (algebraMap k₀ L c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k₀ F L, σ.commutes,
      ← IsScalarTower.algebraMap_apply k₀ F Ω]
  have : IsScalarTower k₀ L Ω := IsScalarTower.of_algebraMap_eq hcomm_k
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  let d₁ : Derivation k₀ L Ω :=
    { toFun := fun y => σ (D_L y)
      map_add' := fun y z => by simp only [map_add]
      map_smul' := fun c y => by
        change σ (D_L (c • y)) = c • σ (D_L y)
        rw [D_L.map_smul, Algebra.smul_def, Algebra.smul_def, map_mul, ← hcomm_k c]
      map_one_eq_zero' := by simp
      leibniz' := fun y z => by
        change σ (D_L (y * z)) = σ y * σ (D_L z) + σ z * σ (D_L y)
        rw [D_L.leibniz]; simp [smul_eq_mul] }
  let d₂ : Derivation k₀ L Ω :=
    { toFun := fun y => D_Ω (σ y)
      map_add' := fun y z => by simp only [map_add]
      map_smul' := fun c y => by
        change D_Ω (σ (c • y)) = c • D_Ω (σ y)
        rw [Algebra.smul_def, map_mul, ← hcomm_k c, ← Algebra.smul_def, D_Ω.map_smul]
      map_one_eq_zero' := by simp
      leibniz' := fun y z => by
        change D_Ω (σ (y * z)) = σ y * D_Ω (σ z) + σ z * D_Ω (σ y)
        rw [map_mul, D_Ω.leibniz]; simp [smul_eq_mul] }
  have heq : d₁ = d₂ := derivation_ext_of_formallyEtale (S := F) fun a => by
    change σ (D_L (algebraMap F L a)) = D_Ω (σ (algebraMap F L a))
    rw [hDL, AlgHom.commutes, AlgHom.commutes, hDΩ]
  exact Derivation.congr_fun heq x

theorem trace_derivation_comm
    {k₀ F L : Type*} [CommRing k₀] [Field F] [Field L] [CharZero F]
    [Algebra k₀ F] [Algebra k₀ L] [Algebra F L] [IsScalarTower k₀ F L] [FiniteDimensional F L]
    (D_F : Derivation k₀ F F) (D_L : Derivation k₀ L L)
    (hDL : ∀ a : F, D_L (algebraMap F L a) = algebraMap F L (D_F a)) (x : L) :
    Algebra.trace F L (D_L x) = D_F (Algebra.trace F L x) := by
  let Ω := AlgebraicClosure L
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  have : Algebra.FormallyEtale F Ω := Algebra.FormallyEtale.of_isSeparable F Ω
  let D_Ω : Derivation k₀ Ω Ω := extendDerivationOfFormallyEtale (S := F) ((Algebra.linearMap F Ω).compDer D_F)
  have hDΩ : ∀ a : F, D_Ω (algebraMap F Ω a) = algebraMap F Ω (D_F a) := fun a => by simp [D_Ω]
  apply (algebraMap F Ω).injective
  rw [_root_.trace_eq_sum_embeddings (E := Ω), ← hDΩ, _root_.trace_eq_sum_embeddings (E := Ω), map_sum]
  exact Finset.sum_congr rfl fun σ _ => algHom_intertwine_extended_deriv D_F D_L D_Ω hDL hDΩ σ x

theorem trace_logDeriv_eq_norm_logDeriv
    {k₀ F L : Type*} [CommRing k₀] [Field F] [Field L] [CharZero F]
    [Algebra k₀ F] [Algebra k₀ L] [Algebra F L] [IsScalarTower k₀ F L] [FiniteDimensional F L]
    (D_F : Derivation k₀ F F) (D_L : Derivation k₀ L L)
    (hDL : ∀ a : F, D_L (algebraMap F L a) = algebraMap F L (D_F a))
    {x : L} (hx : x ≠ 0) :
    Algebra.trace F L (D_L x / x) = D_F (Algebra.norm F x) / Algebra.norm F x := by
  let Ω := AlgebraicClosure L
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  have : Algebra.FormallyEtale F Ω := Algebra.FormallyEtale.of_isSeparable F Ω
  let D_Ω : Derivation k₀ Ω Ω := extendDerivationOfFormallyEtale (S := F) ((Algebra.linearMap F Ω).compDer D_F)
  have hDΩ : ∀ a : F, D_Ω (algebraMap F Ω a) = algebraMap F Ω (D_F a) := fun a => by simp [D_Ω]
  apply (algebraMap F Ω).injective
  rw [_root_.trace_eq_sum_embeddings (E := Ω), map_div₀, ← hDΩ,
    Algebra.norm_eq_prod_embeddings (K := F) (L := L) (E := Ω),
    derivation_prod_div D_Ω Finset.univ (fun σ : L →ₐ[F] Ω => σ x)
      (fun σ _ => (map_ne_zero_iff σ σ.injective).mpr hx)]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [map_div₀, algHom_intertwine_extended_deriv D_F D_L D_Ω hDL hDΩ σ x]

end FieldAndTraceDerivations

/-! ### 3. Formal Laurent & `RatFunc` derivations and exact/logarithmic residues at `X = 0` -/

section LaurentResidue

private lemma smul_eq_C_mul {E : Type*} [Field E] (c : E) (f : E⸨X⸩) :
    c • f = HahnSeries.C c * f := by ext n; simp

variable (E : Type*) [Field E]

private lemma intCast_mul_eq_smul (k : ℤ) (z : E⸨X⸩) : (k : E⸨X⸩) * z = (k : E) • z := by
  rw [smul_eq_C_mul, map_intCast]

private lemma coeff_single_one_mul (k m : ℤ) (z : E⸨X⸩) :
    (HahnSeries.single k (1 : E) * z).coeff m = z.coeff (m - k) := by
  rw [← sub_add_cancel m k, HahnSeries.coeff_single_mul_add, sub_add_cancel, one_mul]

private lemma derivative_single_mul_coe (k : ℤ) (p : E⟦X⟧) :
    LaurentSeries.derivative E (HahnSeries.single k (1 : E) * (p : E⸨X⸩)) =
      HahnSeries.single k (1 : E) * ((PowerSeries.derivative p : E⟦X⟧) : E⸨X⸩) +
        (k : E) • (HahnSeries.single (k - 1) (1 : E) * (p : E⸨X⸩)) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_single_one_mul, coeff_single_one_mul, coeff_single_one_mul,
    show n - (k - 1) = n + 1 - k by omega]
  by_cases h1 : n + 1 < k
  · have hlt1 : n + 1 - k < 0 := by omega
    have hlt2 : n - k < 0 := by omega
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]; simp [hlt1, hlt2]
  · by_cases h2 : n + 1 = k
    · have h0 : n + 1 - k = 0 := by omega
      have hneg : n - k < 0 := by omega
      rw [PowerSeries.coeff_coe (PowerSeries.derivative p)]
      simp only [hneg, ↓reduceIte, zero_add]
      rw [h0, show (n + 1 : ℤ) = k by omega]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n - k = (m : ℤ) := ⟨(n - k).toNat, by omega⟩
      have hm1 : n + 1 - k = ((m + 1 : ℕ) : ℤ) := by omega
      have hn1 : (n + 1 : ℤ) = k + ((m + 1 : ℕ) : ℤ) := by omega
      rw [hm, hm1, hn1, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_derivative]; push_cast; ring

private lemma single_one_mul_single_one (u v : ℤ) :
    (HahnSeries.single u (1 : E) : E⸨X⸩) * HahnSeries.single v (1 : E) =
      HahnSeries.single (u + v) (1 : E) := by
  rw [HahnSeries.single_mul_single, mul_one]

lemma laurent_derivative_mul (a b : E⸨X⸩) :
    LaurentSeries.derivative E (a * b) =
      a * LaurentSeries.derivative E b + b * LaurentSeries.derivative E a := by
  set j : ℤ := a.order; set p : E⟦X⟧ := a.powerSeriesPart
  set k : ℤ := b.order; set q : E⟦X⟧ := b.powerSeriesPart
  have ha : HahnSeries.single j (1 : E) * (p : E⸨X⸩) = a := a.single_order_mul_powerSeriesPart
  have hb : HahnSeries.single k (1 : E) * (q : E⸨X⸩) = b := b.single_order_mul_powerSeriesPart
  have hab : a * b = HahnSeries.single (j + k) (1 : E) * ((p * q : E⟦X⟧) : E⸨X⸩) := by
    rw [← ha, ← hb, PowerSeries.coe_mul, ← single_one_mul_single_one E j k]; ring
  conv_rhs => rw [← ha, ← hb, derivative_single_mul_coe E k q, derivative_single_mul_coe E j p]
  rw [hab, derivative_single_mul_coe E (j + k) (p * q), PowerSeries.derivative.leibniz]
  simp only [smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul, ← intCast_mul_eq_smul]
  have hs1 := single_one_mul_single_one E j k
  have hs2 : (HahnSeries.single j (1 : E) : E⸨X⸩) * HahnSeries.single (k - 1) (1 : E) =
      HahnSeries.single (j + k - 1) (1 : E) := by
    rw [single_one_mul_single_one, show j + (k - 1) = j + k - 1 by omega]
  have hs4 : (HahnSeries.single k (1 : E) : E⸨X⸩) * HahnSeries.single (j - 1) (1 : E) =
      HahnSeries.single (j + k - 1) (1 : E) := by
    rw [single_one_mul_single_one, show k + (j - 1) = j + k - 1 by omega]
  push_cast
  linear_combination
    ((p : E⸨X⸩) * ((PowerSeries.derivative q : E⟦X⟧) : E⸨X⸩) +
      (q : E⸨X⸩) * ((PowerSeries.derivative p : E⟦X⟧) : E⸨X⸩)) * hs1.symm +
    (k : E⸨X⸩) * ((p : E⸨X⸩) * (q : E⸨X⸩)) * hs2.symm +
    (j : E⸨X⸩) * ((p : E⸨X⸩) * (q : E⸨X⸩)) * hs4.symm

lemma laurent_derivative_div (a : E⸨X⸩) {b : E⸨X⸩} (hb : b ≠ 0) :
    LaurentSeries.derivative E (a / b) =
      (b * LaurentSeries.derivative E a - a * LaurentSeries.derivative E b) / b ^ 2 := by
  have h := congrArg (LaurentSeries.derivative E) (div_mul_cancel₀ a hb).symm
  rw [laurent_derivative_mul] at h
  have h2 : b * LaurentSeries.derivative E a =
      (a / b * b) * LaurentSeries.derivative E b + b ^ 2 * LaurentSeries.derivative E (a / b) := by
    linear_combination b * h
  rw [div_mul_cancel₀ a hb] at h2
  rw [eq_div_iff (pow_ne_zero 2 hb)]; linear_combination -h2

noncomputable def ratFuncDeriv : Derivation E (RatFunc E) (RatFunc E) :=
  have : Algebra.FormallyEtale E[X] (RatFunc E) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors E[X])
  extendDerivationOfFormallyEtale ((Algebra.linearMap E[X] (RatFunc E)).compDer Polynomial.derivative')

noncomputable def ratFuncToLaurent : RatFunc E →+* E⸨X⸩ :=
  IsFractionRing.lift (K := RatFunc E)
    (g := (HahnSeries.ofPowerSeries ℤ E).comp Polynomial.coeToPowerSeries.ringHom)
    (fun _ _ h => Polynomial.coe_injective E (HahnSeries.ofPowerSeries_injective h))

@[simp]
lemma ratFuncToLaurent_algebraMap (P : E[X]) :
    ratFuncToLaurent E (algebraMap E[X] (RatFunc E) P) = ((P : E⟦X⟧) : E⸨X⸩) :=
  IsFractionRing.lift_algebraMap
    (fun _ _ h => Polynomial.coe_injective E (HahnSeries.ofPowerSeries_injective h)) P

@[simp]
lemma ratFuncToLaurent_X : ratFuncToLaurent E RatFunc.X = HahnSeries.single 1 (1 : E) := by
  rw [← RatFunc.algebraMap_X, ratFuncToLaurent_algebraMap, Polynomial.coe_X, PowerSeries.coe_X]

@[simp]
lemma laurent_derivative_coe_powerSeries (p : E⟦X⟧) :
    LaurentSeries.derivative E (p : E⸨X⸩) = ((PowerSeries.derivative p : E⟦X⟧) : E⸨X⸩) := by
  have h1 : ∀ z : E⸨X⸩, HahnSeries.single 0 (1 : E) * z = z := fun z => by
    change (1 : E⸨X⸩) * z = z; rw [one_mul]
  rw [← h1 (p : E⸨X⸩), derivative_single_mul_coe, h1]; simp

lemma ratFuncDeriv_algebraMap (P : E[X]) :
    ratFuncDeriv E (algebraMap E[X] (RatFunc E) P) =
      algebraMap E[X] (RatFunc E) (Polynomial.derivative P) := by
  have : Algebra.FormallyEtale E[X] (RatFunc E) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors E[X])
  exact extendDerivationOfFormallyEtale_algebraMap
    ((Algebra.linearMap E[X] (RatFunc E)).compDer Polynomial.derivative') P

@[simp]
lemma ratFuncDeriv_X : ratFuncDeriv E RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one]

lemma map_ratFuncDeriv (f : RatFunc E) :
    ratFuncToLaurent E (ratFuncDeriv E f) =
      LaurentSeries.derivative E (ratFuncToLaurent E f) := by
  refine RatFunc.induction_on' f fun P Q hQ => ?_
  rw [RatFunc.mk_eq_div]
  have hQ_rf : (algebraMap E[X] (RatFunc E) Q) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective E)).mpr hQ
  have hQ_ls : ratFuncToLaurent E (algebraMap E[X] (RatFunc E) Q) ≠ 0 :=
    (map_ne_zero_iff _ (ratFuncToLaurent E).injective).mpr hQ_rf
  have h_alg : ∀ R : E[X], ratFuncToLaurent E (ratFuncDeriv E (algebraMap E[X] (RatFunc E) R)) =
      LaurentSeries.derivative E (ratFuncToLaurent E (algebraMap E[X] (RatFunc E) R)) := fun R => by
    rw [ratFuncDeriv_algebraMap, ratFuncToLaurent_algebraMap, ratFuncToLaurent_algebraMap,
      laurent_derivative_coe_powerSeries, PowerSeries.derivative_coe]
  rw [derivation_div (ratFuncDeriv E) _ hQ_rf, map_div₀, map_div₀,
    laurent_derivative_div E _ hQ_ls]
  simp only [map_sub, map_mul, map_pow, h_alg]

/-- Every exact derivative in `E⸨X⸩` has zero residue (`coeff (-1) = 0`) (`R08` L44). -/
theorem laurentDeriv_coeff_neg_one (f : E⸨X⸩) :
    (LaurentSeries.derivative E f).coeff (-1) = 0 := by
  simp [LaurentSeries.derivative_apply]

/-- The logarithmic residue `((derivative E g) / g).coeff (-1)` equals `(g.order : E)` (`R08` L44). -/
theorem laurentDeriv_div_coeff_neg_one {g : E⸨X⸩} (hg : g ≠ 0) :
    ((LaurentSeries.derivative E g) / g).coeff (-1) = (g.order : E) := by
  set k : ℤ := g.order; set u : E⟦X⟧ := g.powerSeriesPart
  have hg_eq : HahnSeries.single k (1 : E) * (u : E⸨X⸩) = g := g.single_order_mul_powerSeriesPart
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hg
  have hu_unit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hu0)
  let u_inv : E⟦X⟧ := ↑(hu_unit.unit⁻¹)
  have hu_coe_mul : (u : E⸨X⸩) * (u_inv : E⸨X⸩) = 1 := by
    rw [← PowerSeries.coe_mul, hu_unit.mul_val_inv, PowerSeries.coe_one]
  have hs0 : (HahnSeries.single k (1 : E) : E⸨X⸩) * HahnSeries.single (-k) (1 : E) = 1 := by
    rw [single_one_mul_single_one, add_neg_cancel]; rfl
  have hsm1 : (HahnSeries.single (k - 1) (1 : E) : E⸨X⸩) * HahnSeries.single (-k) (1 : E) =
      HahnSeries.single (-1) (1 : E) := by
    rw [single_one_mul_single_one, show k - 1 + -k = -1 by omega]
  have hginv : g⁻¹ = HahnSeries.single (-k) (1 : E) * (u_inv : E⸨X⸩) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hg_eq]
    linear_combination ((u : E⸨X⸩) * (u_inv : E⸨X⸩)) * hs0 + hu_coe_mul
  have hder := hg_eq.symm ▸ derivative_single_mul_coe E k u
  have hdiv : (LaurentSeries.derivative E g) / g =
      ((PowerSeries.derivative u * u_inv : E⟦X⟧) : E⸨X⸩) +
        (k : E) • HahnSeries.single (-1) (1 : E) := by
    rw [div_eq_mul_inv, hder, hginv, PowerSeries.coe_mul, ← intCast_mul_eq_smul, ← intCast_mul_eq_smul]
    linear_combination
      (((PowerSeries.derivative u : E⟦X⟧) : E⸨X⸩) * (u_inv : E⸨X⸩)) * hs0 +
      (k : E⸨X⸩) * ((u : E⸨X⸩) * (u_inv : E⸨X⸩)) * hsm1 +
      (k : E⸨X⸩) * HahnSeries.single (-1) (1 : E) * hu_coe_mul
  have hneg1 : (-1 : ℤ) < 0 := by omega
  rw [hdiv, HahnSeries.coeff_add, PowerSeries.coeff_coe]
  simp only [hneg1, ↓reduceIte, zero_add, HahnSeries.coeff_smul, HahnSeries.coeff_single_same,
    smul_eq_mul, mul_one]

lemma order_zpow_of_ne_zero {x : E⸨X⸩} (hx : x ≠ 0) (m : ℤ) :
    (x ^ m).order = m * x.order := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.order_pow, nsmul_eq_mul]
  | negSucc n =>
    rw [zpow_negSucc, Int.negSucc_eq]
    have hxn : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx
    have hord := congrArg HahnSeries.order (mul_inv_cancel₀ hxn)
    rw [HahnSeries.order_mul hxn (inv_ne_zero hxn), HahnSeries.order_pow, nsmul_eq_mul,
      HahnSeries.order_one] at hord
    rw [show ((x ^ (n + 1))⁻¹).order = -(((n + 1 : ℕ) : ℤ) * x.order) by omega]
    push_cast; ring

lemma order_finset_prod_zpow {α : Type*} (s : Finset α) (g : α → E⸨X⸩) (m : α → ℤ)
    (hg : ∀ j ∈ s, g j ≠ 0) :
    (∏ j ∈ s, (g j) ^ (m j)).order = ∑ j ∈ s, m j * (g j).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hga : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ b ∈ s, g b ≠ 0 := fun b hb => hg b (Finset.mem_insert_of_mem hb)
    have hprod_ne : (∏ b ∈ s, (g b) ^ (m b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => zpow_ne_zero (m b) (hgs b hb)
    rw [Finset.prod_insert has, Finset.sum_insert has,
      HahnSeries.order_mul (zpow_ne_zero (m a) hga) hprod_ne,
      order_zpow_of_ne_zero E hga, ih hgs]

end LaurentResidue

/-! ### 4. Rational hyperplane spanning test for Ax's residue step -/

theorem eq_zero_of_forall_int_vec_exists_orthog {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (c : Fin r → K)
    (h_span : ∀ m : Fin r → ℤ, m ≠ 0 →
      ∃ h : Fin r → ℤ, (∑ j : Fin r, c j * (h j : K)) = 0 ∧ (∑ j : Fin r, m j * h j) ≠ 0) :
    ∀ j : Fin r, c j = 0 := by
  let W : Submodule ℚ (Fin r → ℚ) :=
    { carrier := { q : Fin r → ℚ | ∑ j : Fin r, c j * ((q j : ℚ) : K) = 0 }
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq => by
        change ∑ j : Fin r, c j * (((p j + q j : ℚ)) : K) = 0
        simp_rw [Rat.cast_add, mul_add, Finset.sum_add_distrib]; rw [hp, hq, add_zero]
      smul_mem' := fun a {q} hq => by
        change ∑ j : Fin r, c j * (((a * q j : ℚ)) : K) = 0
        have hpull : (∑ j : Fin r, c j * (((a * q j : ℚ)) : K)) =
            (a : K) * ∑ j : Fin r, c j * ((q j : ℚ) : K) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Rat.cast_mul]; ring
        rw [hpull, hq, mul_zero] }
  have hW_top : W = ⊤ := by
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v : Fin r → ℚ, v ∉ W := by
      by_contra hall; push Not at hall; exact hne (top_unique fun v _ => hall v)
    have hmk_ne : W.mkQ v ≠ 0 := fun h0 => hv ((Submodule.Quotient.mk_eq_zero W).mp h0)
    let B_quot := Module.Basis.ofVectorSpace ℚ ((Fin r → ℚ) ⧸ W)
    obtain ⟨idx, hidx_ne⟩ : ∃ idx, B_quot.repr (W.mkQ v) idx ≠ 0 := by
      by_contra hall0; push Not at hall0
      have h0 : B_quot.repr (W.mkQ v) = 0 := Finsupp.ext hall0
      exact hmk_ne (B_quot.repr.injective (by simpa using h0))
    let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ := (B_quot.coord idx).comp W.mkQ
    have hφ_ker : ∀ w ∈ W, φ w = 0 := fun w hw => by
      have h0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
      change B_quot.coord idx (W.mkQ w) = 0; rw [h0, map_zero]
    let q_vec : Fin r → ℚ := fun j => φ (Pi.single j 1)
    have hφ_apply : ∀ u : Fin r → ℚ, φ u = ∑ j : Fin r, u j * q_vec j := fun u => by
      conv_lhs => rw [show u = ∑ j : Fin r, u j • Pi.single j (1 : ℚ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul, q_vec]
    let D_den : ℕ := ∏ j : Fin r, (q_vec j).den
    have hD_ne : (D_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ => (q_vec j).pos).ne'
    let m : Fin r → ℤ := fun j => (q_vec j).num * Int.ofNat (Nat.div D_den (q_vec j).den)
    have hm_eq : ∀ j : Fin r, (m j : ℚ) = (D_den : ℚ) * q_vec j := fun j => by
      have hmul_div : ((Nat.div D_den (q_vec j).den : ℕ) : ℚ) * ((q_vec j).den : ℚ) = (D_den : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      have hm_cast : (m j : ℚ) = ((q_vec j).num : ℚ) * ((Nat.div D_den (q_vec j).den : ℕ) : ℚ) := by
        dsimp [m]; rw [Int.cast_mul, Int.cast_natCast]
      rw [hm_cast, ← hmul_div]
      linear_combination ((Nat.div D_den (q_vec j).den : ℕ) : ℚ) * (Rat.mul_den_eq_num (q_vec j)).symm
    have hm_ne : m ≠ 0 := fun hm0 => hidx_ne (by
      change φ v = 0; rw [hφ_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hmj : (D_den : ℚ) * q_vec j = 0 := by rw [← hm_eq, hm0]; simp
      rw [(mul_eq_zero.mp hmj).resolve_left hD_ne, mul_zero])
    obtain ⟨h, hh_orth, hh_dot⟩ := h_span m hm_ne
    have hh_W : (fun j : Fin r => (h j : ℚ)) ∈ W := by
      change ∑ j : Fin r, c j * (((h j : ℚ) : ℚ) : K) = 0
      simpa only [Rat.cast_intCast] using hh_orth
    have hdot0 : ((∑ j : Fin r, m j * h j : ℤ) : ℚ) = 0 := by
      have h1 : (D_den : ℚ) * ∑ j : Fin r, (h j : ℚ) * q_vec j = 0 := by
        rw [← hφ_apply, hφ_ker _ hh_W, mul_zero]
      rw [← h1, Finset.mul_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul, hm_eq]; ring
    exact hh_dot (Int.cast_eq_zero.mp hdot0)
  intro j₀
  have hj₀ : (Pi.single j₀ (1 : ℚ) : Fin r → ℚ) ∈ W := by rw [hW_top]; trivial
  change ∑ j : Fin r, c j * (((Pi.single j₀ (1 : ℚ) : Fin r → ℚ) j : ℚ) : K) = 0 at hj₀
  simpa [Pi.single_apply, apply_ite] using hj₀

end SmallParameterStandardMap.Rigidity.R08
