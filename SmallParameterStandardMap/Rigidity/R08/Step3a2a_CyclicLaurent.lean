module

public import SmallParameterStandardMap.Rigidity.R08.Step3a1_HolomorphicBranches
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3a2a, `≤ 600` lines): Cyclic Sine Systems & Single-Scale `A = ∞` Embedding

1. `holoGermDeriv_eq_zero_iff` and `exists_ratBasis_mod_const`: extracts a `ℚ`-basis modulo `ℂ`
   from any finite family of `HoloGerm z₀` phase germs.
2. `holoGermVar_transcendental` and `transcendental_head_of_algIndep_cons`: clean direct proofs
   without `IntermediateField` tower timeouts.
3. `singleScale_laurent_of_cyclic_system` (`R08` L61, L87–91): builds `F_u ≤ K_AC ≤ MeroGerm z₀`
   and `φ : K_AC →+* F_u⸨X⸩` fixing `F_u` (`x ↦ HahnSeries.C x`), sending `A ↦ q⁻¹`, and sending
   `C_i ↦ σ_i d_i q⁻¹ + O(q)` (`σ_i = ±1`, `coeff 0 = 0`).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter
open scoped BigOperators LaurentSeries Polynomial Topology Cardinal

section RatBasisModConst

lemma holoGermDeriv_eq_zero_iff {z₀ : ℂ} (g : HoloGerm z₀) :
    holoGermDeriv z₀ g = 0 ↔ ∃ c : ℂ, g = algebraMap ℂ (HoloGerm z₀) c := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have hinj : Function.Injective ι := IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
  constructor
  · intro h0
    have hm0 : meroGermDeriv z₀ (ι g) = 0 := by
      have h1 := meroGermDeriv_algebraMap z₀ g; rw [h0, map_zero] at h1; exact h1
    obtain ⟨c, hc⟩ := meroGermDeriv_eq_zero_iff z₀ (ι g) hm0
    exact ⟨c, hinj (by rw [hc, IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)])⟩
  · rintro ⟨c, rfl⟩; exact (holoGermDeriv z₀).map_algebraMap c

/-- From any finite family `x : Fin N → HoloGerm z₀`, extract a subset `idx : Fin r → Fin N`
forming a `ℚ`-basis of `span_ℚ {x_i mod ℂ}`. -/
lemma exists_ratBasis_mod_const {z₀ : ℂ} {N : ℕ} (x : Fin N → HoloGerm z₀) :
    ∃ (r : ℕ) (idx : Fin r → Fin N),
      (∀ m : Fin r → ℤ, m ≠ 0 → holoGermDeriv z₀ (∑ l : Fin r, m l • x (idx l)) ≠ 0) ∧
      (∀ i : Fin N, ∃ (q : Fin r → ℚ) (c : ℂ),
        algebraMap (HoloGerm z₀) (MeroGerm z₀) (x i) =
          (∑ l : Fin r, algebraMap ℂ (MeroGerm z₀) (q l : ℂ) *
            algebraMap (HoloGerm z₀) (MeroGerm z₀) (x (idx l))) +
          algebraMap ℂ (MeroGerm z₀) c) := by
  classical
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let _ : Algebra ℚ (MeroGerm z₀) :=
    RingHom.toAlgebra ((algebraMap ℂ (MeroGerm z₀)).comp (algebraMap ℚ ℂ))
  have : IsScalarTower ℚ ℂ (MeroGerm z₀) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let W_C : Submodule ℚ (MeroGerm z₀) :=
    ((Algebra.linearMap ℂ (MeroGerm z₀)).restrictScalars ℚ).range
  let q : MeroGerm z₀ →ₗ[ℚ] (MeroGerm z₀ ⧸ W_C) := W_C.mkQ
  have hq_zero : ∀ g : HoloGerm z₀, q (ι g) = 0 ↔ holoGermDeriv z₀ g = 0 := fun g => by
    change W_C.mkQ (ι g) = 0 ↔ holoGermDeriv z₀ g = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, holoGermDeriv_eq_zero_iff]
    constructor
    · rintro ⟨c, hc⟩
      have hinj := IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
      refine ⟨c, hinj ?_⟩
      rw [← hc, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]; rfl
    · rintro ⟨c, rfl⟩
      exact ⟨c, (IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀) c).symm⟩
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent ℚ (Set.range (fun i : Fin N => q (ι (x i))))
  have hI_fin : I.Finite := (Set.finite_range _).subset hI_sub
  let r := hI_fin.toFinset.card
  let e : Fin r ≃ hI_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [r])).symm
  have hchoose : ∀ l : Fin r, ∃ i : Fin N, q (ι (x i)) = (e l).1 := fun l =>
    hI_sub (hI_fin.mem_toFinset.mp (e l).2)
  choose idx hidx using hchoose
  refine ⟨r, idx, ?_, ?_⟩
  · intro m hm hder0
    have hq0 : q (ι (∑ l : Fin r, m l • x (idx l))) = 0 := (hq_zero _).mpr hder0
    rw [map_sum, map_sum] at hq0
    have hq0' : ∑ l : Fin r, (m l : ℚ) • ((e l).1 : MeroGerm z₀ ⧸ W_C) = 0 := by
      simpa only [← hidx, map_zsmul, Int.cast_smul_eq_zsmul] using hq0
    have hli_e : LinearIndependent ℚ (fun l : Fin r => ((e l).1 : MeroGerm z₀ ⧸ W_C)) := by
      have hcomp : (fun l : Fin r => ((e l).1 : MeroGerm z₀ ⧸ W_C)) =
          Subtype.val ∘ (fun l : Fin r => (⟨(e l).1, hI_fin.mem_toFinset.mp (e l).2⟩ : I)) := rfl
      rw [hcomp]
      exact hI_li.comp _ fun l₁ l₂ h =>
        e.injective (Subtype.ext (congrArg (Subtype.val : I → MeroGerm z₀ ⧸ W_C) h))
    have hall := Fintype.linearIndependent_iff.mp hli_e (fun l => (m l : ℚ)) hq0'
    exact hm (funext fun l => Int.cast_injective (hall l))
  · intro i
    have hmem : q (ι (x i)) ∈ Submodule.span ℚ I := by
      rw [hI_span]; exact Submodule.subset_span ⟨i, rfl⟩
    have hI_range : I = Set.range (fun l : Fin r => q (ι (x (idx l)))) := by
      ext y; constructor
      · intro hy
        let y' : hI_fin.toFinset := ⟨y, hI_fin.mem_toFinset.mpr hy⟩
        exact ⟨e.symm y', by dsimp only; rw [hidx]; simp [y']⟩
      · rintro ⟨l, rfl⟩; dsimp only; rw [hidx l]; exact hI_fin.mem_toFinset.mp (e l).2
    rw [hI_range, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c_rat, hc_rat⟩ := hmem
    have hdiff0 : q (ι (x i) - ∑ l : Fin r, c_rat l • ι (x (idx l))) = 0 := by
      rw [map_sub, map_sum]; simp_rw [map_smul]; rw [hc_rat, sub_self]
    change W_C.mkQ (ι (x i) - ∑ l : Fin r, c_rat l • ι (x (idx l))) = 0 at hdiff0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hdiff0
    obtain ⟨c, hc⟩ := hdiff0
    refine ⟨c_rat, c, ?_⟩
    have hsub : ι (x i) = (∑ l : Fin r, c_rat l • ι (x (idx l))) + algebraMap ℂ (MeroGerm z₀) c :=
      eq_add_of_sub_eq' hc.symm
    exact hsub

lemma holoGermVar_transcendental (z₀ : ℂ) :
    Transcendental ℂ (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermVar z₀)) := by
  rintro ⟨P, hP_ne, hP0⟩
  let A_m := algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermVar z₀)
  have halg : IsAlgebraic ℂ A_m := ⟨P, hP_ne, hP0⟩
  have hmin_ne : Polynomial.aeval A_m (minpoly ℂ A_m).derivative ≠ 0 := fun h0 => by
    have hcop : IsCoprime (minpoly ℂ A_m) (minpoly ℂ A_m).derivative :=
      (minpoly.irreducible halg.isIntegral).separable
    have hder0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt (minpoly.dvd ℂ _ h0)
      (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos halg.isIntegral).ne')
    rw [hder0, isCoprime_zero_right] at hcop
    exact (minpoly.irreducible halg.isIntegral).not_isUnit hcop
  let D := meroGermDeriv z₀
  have haev : ∀ Q : ℂ[X], D (Polynomial.aeval A_m Q) = Polynomial.aeval A_m Q.derivative * D A_m := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]; ring
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        ← Algebra.smul_def, D.map_smul, D.leibniz_pow]
      cases n with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel, smul_eq_mul, Algebra.smul_def, map_mul, map_natCast,
          nsmul_eq_mul]
        ring
  have h0 : D (Polynomial.aeval A_m (minpoly ℂ A_m)) = 0 := by rw [minpoly.aeval, map_zero]
  rw [haev] at h0
  have hD0 := (mul_eq_zero.mp h0).resolve_left hmin_ne
  change meroGermDeriv z₀ (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermVar z₀)) = 0 at hD0
  rw [meroGermDeriv_algebraMap, holoGermDeriv_var, map_one] at hD0
  exact one_ne_zero hD0

private lemma isAlgebraic_of_adjoin_eq_top' {F K : Type*} [Field F] [Field K] [Algebra F K]
    (S : Set K) (hS : ∀ y ∈ S, IsIntegral F y) (htop : IntermediateField.adjoin F S = ⊤) :
    Algebra.IsAlgebraic F K := by
  have hadj : Algebra.IsAlgebraic F (IntermediateField.adjoin F S) :=
    IntermediateField.isAlgebraic_adjoin hS
  refine ⟨fun x => ?_⟩
  obtain ⟨P, hP_ne, hP0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F)
    (⟨x, htop.symm ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin F S)
  refine ⟨P, hP_ne, ?_⟩
  have h1 := congrArg (IntermediateField.adjoin F S).val hP0
  rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1
  exact h1

private lemma isIntegral_of_isAlgebraic_val {k M : Type*} [Field k] [Field M] [Algebra k M]
    {K L : IntermediateField k M} (hKL : K ≤ L) {y : L} (hy : IsAlgebraic K (y : M)) :
    let _ : Algebra K L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
    IsIntegral K y := by
  let _ : Algebra K L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  let ιL : L →ₐ[K] M := { toRingHom := L.val.toRingHom, commutes' := fun _ => rfl }
  obtain ⟨P, hP_ne, hP0⟩ := hy
  refine IsAlgebraic.isIntegral ⟨P, hP_ne, ?_⟩
  apply Subtype.val_injective
  change ιL (Polynomial.aeval y P) = 0
  rw [← Polynomial.aeval_algHom_apply]
  exact hP0

lemma trdeg_le_of_adjoin_algebraic {k M : Type*} [Field k] [Field M] [Algebra k M]
    (S : Set M) (K_uA : IntermediateField k M)
    (hS : ∀ y ∈ S, IsAlgebraic K_uA y) :
    Algebra.trdeg k (IntermediateField.adjoin k S) ≤ Algebra.trdeg k K_uA := by
  let K_x := IntermediateField.adjoin k S
  let K_all : IntermediateField k M := K_x ⊔ K_uA
  let _ : Algebra K_x K_all := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  let _ : Algebra K_uA K_all := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
  have : IsScalarTower k K_x K_all := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K_uA K_all := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul K_x K_all :=
    (faithfulSMul_iff_algebraMap_injective K_x K_all).mpr (algebraMap K_x K_all).injective
  have : FaithfulSMul K_uA K_all :=
    (faithfulSMul_iff_algebraMap_injective K_uA K_all).mpr (algebraMap K_uA K_all).injective
  let S_all : Set K_all := { y : K_all | (y : M) ∈ S }
  have hS_int : ∀ y ∈ S_all, IsIntegral K_uA y := fun y hy =>
    isIntegral_of_isAlgebraic_val (le_sup_right : K_uA ≤ K_all) (hS y.1 hy)
  have htop : IntermediateField.adjoin K_uA S_all = ⊤ := eq_top_iff.mpr fun y _ => by
    let T : IntermediateField k M :=
      ((IntermediateField.adjoin K_uA S_all).restrictScalars k).map K_all.val
    have hle : K_all ≤ T := sup_le
      (IntermediateField.adjoin_le_iff.mpr fun s hs =>
        ⟨⟨s, (le_sup_left : K_x ≤ K_all) (IntermediateField.subset_adjoin k S hs)⟩,
          IntermediateField.subset_adjoin K_uA S_all hs, rfl⟩)
      (fun a ha => ⟨algebraMap K_uA K_all ⟨a, ha⟩,
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K_uA S_all) ⟨a, ha⟩, rfl⟩)
    obtain ⟨z, hz, hzy⟩ := hle y.2; exact Subtype.ext hzy ▸ hz
  have hKuA_alg : Algebra.IsAlgebraic K_uA K_all := isAlgebraic_of_adjoin_eq_top' S_all hS_int htop
  have h1 : Algebra.trdeg k K_uA = Algebra.trdeg k K_all := by
    have h := trdeg_add_eq (A := K_all) k K_uA
    rw [trdeg_eq_zero_iff.mpr hKuA_alg, add_zero] at h; exact h
  have h2 : Algebra.trdeg k K_x ≤ Algebra.trdeg k K_all := by
    rw [← trdeg_add_eq (A := K_all) k K_x]; exact le_self_add
  exact h2.trans_eq h1.symm

private lemma transcendental_of_eq_bot {k M : Type*} [Field k] [Field M] [Algebra k M]
    {F : IntermediateField k M} (hbot : F = ⊥) {a : M} (ha : Transcendental k a) :
    Transcendental F a := by
  rintro ⟨P, hP_ne, hP0⟩
  let iso : F ≃ₐ[k] k := (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv k M)
  refine ha ⟨P.map iso.toRingHom, (Polynomial.map_ne_zero_iff iso.injective).mpr hP_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap k M).comp iso.toRingHom = algebraMap F M := by
    ext y
    have hy : algebraMap k F (iso y) = y := iso.injective (by simp)
    change algebraMap k M (iso y) = (y : M)
    rw [IsScalarTower.algebraMap_apply k F M, hy]; rfl
  rw [hcomp]; exact (Polynomial.aeval_def a P).symm.trans hP0

/-- Direct denominator-clearing proof of `Transcendental (adjoin ℂ (range u)) A_m` from
`AlgebraicIndependent ℂ (Fin.cons A_m u)`. -/
lemma transcendental_head_of_algIndep_cons {M : Type*} [Field M] [Algebra ℂ M]
    {r : ℕ} {A_m : M} {u : Fin r → M}
    (hind : AlgebraicIndependent ℂ (Fin.cons A_m u)) :
    Transcendental (IntermediateField.adjoin ℂ (Set.range u)) A_m := by
  classical
  let F_u := IntermediateField.adjoin ℂ (Set.range u)
  let R₀ := Algebra.adjoin ℂ (Set.range u)
  have hu_ind : AlgebraicIndependent ℂ u := hind.comp Fin.succ (Fin.succ_injective r)
  rintro ⟨P, hP_ne, hP0⟩
  -- Express every `P.coeff d` (`d ≤ P.natDegree`) as `num d / den d` with `num d, den d ∈ MvPolynomial (Fin r) ℂ`
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have hfrac : ∀ x : F_u, ∃ num den : MvPolynomial (Fin r) ℂ,
      MvPolynomial.aeval u den ≠ 0 ∧ (x : M) * MvPolynomial.aeval u den = MvPolynomial.aeval u num := fun x => by
    obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.surj (nonZeroDivisors R₀) x
    obtain ⟨num, hnum⟩ := hu_ind.aevalEquiv.surjective a
    obtain ⟨den, hden⟩ := hu_ind.aevalEquiv.surjective s.1
    refine ⟨num, den, fun h0 => ?_, ?_⟩
    · have hs0 : s.1 = 0 := Subtype.ext (by
        have h1 : (s.1 : M) = MvPolynomial.aeval u den := by rw [← hden]; rfl
        rw [h1, h0]; rfl)
      exact nonZeroDivisors.ne_zero s.2 hs0
    · have h1 := congrArg F_u.val hax
      rw [map_mul] at h1
      change (x : M) * (s.1 : M) = (a : M) at h1
      have hnum_m : (a : M) = MvPolynomial.aeval u num := by rw [← hnum]; rfl
      have hden_m : (s.1 : M) = MvPolynomial.aeval u den := by rw [← hden]; rfl
      rw [hnum_m, hden_m] at h1; exact h1
  choose num den hden_ne hfrac_eq using fun d : Fin (P.natDegree + 1) => hfrac (P.coeff d.val)
  let liftTail : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin (r + 1)) ℂ :=
    MvPolynomial.rename Fin.succ
  have hlift_eval : ∀ q : MvPolynomial (Fin r) ℂ,
      MvPolynomial.aeval (Fin.cons A_m u) (liftTail q) = MvPolynomial.aeval u q := fun q => by
    simp [liftTail, MvPolynomial.aeval_rename]
  let Q_mv : MvPolynomial (Fin (r + 1)) ℂ :=
    ∑ d : Fin (P.natDegree + 1),
      liftTail (num d * ∏ e ∈ Finset.univ.erase d, den e) * (MvPolynomial.X 0) ^ d.val
  have hQ_eval : MvPolynomial.aeval (Fin.cons A_m u) Q_mv = 0 := by
    let D_all : M := ∏ e : Fin (P.natDegree + 1), MvPolynomial.aeval u (den e)
    have hterm : ∀ d : Fin (P.natDegree + 1),
        MvPolynomial.aeval (Fin.cons A_m u)
          (liftTail (num d * ∏ e ∈ Finset.univ.erase d, den e) * (MvPolynomial.X 0) ^ d.val) =
        D_all * ((P.coeff d.val : M) * A_m ^ d.val) := fun d => by
      rw [map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero, hlift_eval, map_mul, map_prod]
      have hsplit : D_all = MvPolynomial.aeval u (den d) *
          ∏ e ∈ Finset.univ.erase d, MvPolynomial.aeval u (den e) :=
        (Finset.mul_prod_erase Finset.univ (fun e => MvPolynomial.aeval u (den e)) (Finset.mem_univ d)).symm
      rw [hsplit, ← hfrac_eq d]; ring
    rw [map_sum, Finset.sum_congr rfl fun d _ => hterm d, ← Finset.mul_sum]
    have hP0_sum : ∑ d : Fin (P.natDegree + 1), (P.coeff d.val : M) * A_m ^ d.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun d => (P.coeff d : M) * A_m ^ d) (P.natDegree + 1)]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hP0
    rw [hP0_sum, mul_zero]
  have hQ_ne : Q_mv ≠ 0 := by
    let d₀ : Fin (P.natDegree + 1) := ⟨P.natDegree, Nat.lt_succ_self _⟩
    have hnum_ne : num d₀ ≠ 0 := fun h0 => by
      have h1 := hfrac_eq d₀; rw [h0, map_zero] at h1
      have hcoeff0 : (P.coeff P.natDegree : M) = 0 := (mul_eq_zero.mp h1).resolve_right (hden_ne d₀)
      exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne (Subtype.ext hcoeff0)
    have hprod_ne : num d₀ * ∏ e ∈ Finset.univ.erase d₀, den e ≠ 0 :=
      mul_ne_zero hnum_ne (Finset.prod_ne_zero_iff.mpr fun e _ he0 => hden_ne e (by rw [he0, map_zero]))
    let φ_poly : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin r) ℂ)[X] :=
      MvPolynomial.aeval (Fin.cons Polynomial.X (fun i : Fin r => Polynomial.C (MvPolynomial.X i)))
    have hφ_lift : ∀ q : MvPolynomial (Fin r) ℂ, φ_poly (liftTail q) = Polynomial.C q := fun q => by
      have hcomp : φ_poly.comp liftTail = (Polynomial.CAlgHom (R := ℂ) (A := MvPolynomial (Fin r) ℂ)) := by
        apply MvPolynomial.algHom_ext; intro i; simp [φ_poly, liftTail]
      exact AlgHom.congr_fun hcomp q
    have hφ_Q : φ_poly Q_mv = ∑ d : Fin (P.natDegree + 1),
        Polynomial.C (num d * ∏ e ∈ Finset.univ.erase d, den e) * Polynomial.X ^ d.val := by
      simp only [Q_mv, map_sum, map_mul, map_pow, hφ_lift]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [φ_poly]
    have hcoeff_ne : (φ_poly Q_mv).coeff P.natDegree ≠ 0 := by
      rw [hφ_Q, Polynomial.finsetSum_coeff]
      have hterm : ∀ d : Fin (P.natDegree + 1),
          (Polynomial.C (num d * ∏ e ∈ Finset.univ.erase d, den e) * Polynomial.X ^ d.val).coeff P.natDegree =
          if d = d₀ then num d₀ * ∏ e ∈ Finset.univ.erase d₀, den e else 0 := fun d => by
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hd : d = d₀
        · subst hd; simp [d₀]
        · have hne : P.natDegree ≠ d.val := fun h => hd (Fin.ext h.symm)
          rw [ite_eq_right hne, ite_eq_right hd]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hprod_ne
    intro hQ0; rw [hQ0, map_zero, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  exact hQ_ne (algebraicIndependent_iff.mp hind Q_mv hQ_eval)

/-- Variant of `singleScale_laurent_embed` also preserving `F_u` (`x ↦ HahnSeries.C x`). -/
lemma singleScale_laurent_embed_with_base {M : Type*} [Field M] [Algebra ℂ M]
    (F_u : IntermediateField ℂ M) {A : M} (hA_tr : Transcendental F_u A)
    {N : ℕ} (d : Fin N → ℂ) (hd : ∀ i, d i ≠ 0) (L : Fin N → F_u) (C : Fin N → M)
    (hC_sq : ∀ i, (C i) ^ 2 = (algebraMap ℂ M (d i) * A) ^ 2 - (L i : M) ^ 2) :
    ∃ (K_AC : IntermediateField ℂ M) (φ : K_AC →+* F_u⸨X⸩),
      (F_u ≤ K_AC) ∧ (A ∈ K_AC) ∧ (∀ i, C i ∈ K_AC) ∧
      (∀ (x : F_u) (hx : (x : M) ∈ K_AC), φ ⟨x, hx⟩ = HahnSeries.C x) ∧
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
  have hC_alg : ∀ i, (C i) ^ 2 = algebraMap K_A M (a i) := fun i => hC_sq i
  have hsplit : ∀ i, ∃ s : F_u⸨X⸩, s ^ 2 = φ₀ (a i) ∧
      (∀ m : ℤ, m < -1 → s.coeff m = 0) ∧ s.coeff (-1) = algebraMap ℂ F_u (d i) ∧
      s.coeff 0 = 0 := fun i => by
    have hdi : algebraMap ℂ F_u (d i) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ F_u).injective).mpr (hd i)
    obtain ⟨s, hsq, hlt, hlead, hs0⟩ := laurentSqrt_neg_one_even (a := algebraMap ℂ F_u (d i)) (L := L i) hdi
    have hφa : φ₀ (a i) = (HahnSeries.single (-1) (algebraMap ℂ F_u (d i))) ^ 2 - (HahnSeries.C (L i)) ^ 2 := by
      dsimp only [a, AF]; rw [map_sub, map_pow, map_pow, map_mul, hφ₀_Fu, hφ₀_Fu, hφ₀_A]
      congr 1; congr 1; rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    exact ⟨s, hφa ▸ hsq, hlt, hlead, hs0⟩
  obtain ⟨φ_rel, hφ_rel⟩ := exists_extend_quadratics_hom φ₀ C a hC_alg (fun i =>
    let ⟨s, hs, _⟩ := hsplit i; ⟨s, hs⟩)
  let K_rel := IntermediateField.adjoin K_A (Set.range C)
  let K_AC : IntermediateField ℂ M :=
    K_rel.toSubfield.toIntermediateField fun c =>
      IntermediateField.algebraMap_mem K_rel (algebraMap F_u K_A (algebraMap ℂ F_u c))
  let emb : K_AC →+* K_rel :=
    { toFun := fun z => ⟨z.1, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hFu_le : F_u ≤ K_AC := fun x hx =>
    IntermediateField.algebraMap_mem K_rel (algebraMap F_u K_A ⟨x, hx⟩)
  have hA_mem : A ∈ K_AC := IntermediateField.algebraMap_mem K_rel AF
  have hC_mem : ∀ i, C i ∈ K_AC := fun i => IntermediateField.subset_adjoin K_A (Set.range C) ⟨i, rfl⟩
  refine ⟨K_AC, φ_rel.comp emb, hFu_le, hA_mem, hC_mem, fun x hx => ?_, fun hA => ?_, fun i hCi => ?_⟩
  · change φ_rel (algebraMap K_A K_rel (algebraMap F_u K_A x)) = _; rw [hφ_rel, hφ₀_Fu]
  · change φ_rel (algebraMap K_A K_rel AF) = _; rw [hφ_rel AF, hφ₀_A]
  · obtain ⟨s, hs_sq, hs_lt, hs_lead, hs0⟩ := hsplit i
    have hφC_sq : (φ_rel (emb ⟨C i, hCi⟩)) ^ 2 = s ^ 2 := by
      have h1 : (emb ⟨C i, hCi⟩) ^ 2 = algebraMap K_A K_rel (a i) := Subtype.ext (hC_alg i)
      rw [← map_pow, h1, hφ_rel, hs_sq]
    rcases mul_eq_zero.mp (show (φ_rel (emb ⟨C i, hCi⟩) - s) * (φ_rel (emb ⟨C i, hCi⟩) + s) = 0 by
      linear_combination hφC_sq) with hpos | hneg
    · have heq : (φ_rel.comp emb) ⟨C i, hCi⟩ = s := sub_eq_zero.mp hpos
      exact ⟨1, Or.inl rfl, fun m hm => by rw [heq]; exact hs_lt m hm,
        by rw [heq, hs_lead]; simp, by rw [heq]; exact hs0⟩
    · have heq : (φ_rel.comp emb) ⟨C i, hCi⟩ = -s := eq_neg_of_add_eq_zero_left hneg
      exact ⟨-1, Or.inr rfl, fun m hm => by rw [heq, HahnSeries.coeff_neg, hs_lt m hm, neg_zero],
        by rw [heq, HahnSeries.coeff_neg, hs_lead]; simp,
        by rw [heq, HahnSeries.coeff_neg, hs0, neg_zero]⟩

lemma holoGermSin_sq_add_cos_sq {z₀ : ℂ} (u : HoloGerm z₀) :
    (holoGermSin u) ^ 2 + (holoGermCos u) ^ 2 = 1 := by
  have hprod : holoGermExpI u * holoGermExpI (-u) = 1 := by
    rw [mul_comm, holoGermExpI_neg_mul]
  have hc1 : (algebraMap ℂ (HoloGerm z₀) (2 * Complex.I)⁻¹) ^ 2 =
      algebraMap ℂ (HoloGerm z₀) (-(4 : ℂ)⁻¹) := by
    rw [← map_pow]; congr 1
    rw [inv_pow, mul_pow, Complex.I_sq]; norm_num
  have hc2 : (algebraMap ℂ (HoloGerm z₀) (2 : ℂ)⁻¹) ^ 2 =
      algebraMap ℂ (HoloGerm z₀) (4 : ℂ)⁻¹ := by
    rw [← map_pow]; congr 1; norm_num
  have h4 : algebraMap ℂ (HoloGerm z₀) (4 : ℂ)⁻¹ * 4 = 1 := by
    rw [show (4 : HoloGerm z₀) = algebraMap ℂ (HoloGerm z₀) 4 from (map_ofNat _ 4).symm,
      ← map_mul]; norm_num
  simp only [holoGermSin, holoGermCos, mul_pow, hc1, hc2, map_neg]
  linear_combination 4 * algebraMap ℂ (HoloGerm z₀) (4 : ℂ)⁻¹ * hprod + h4

/-- **Single-Scale `A = ∞` Laurent Embedding for Any Cyclic Sine System (`R08` L61, L87–91)**. -/
theorem singleScale_laurent_of_cyclic_system {z₀ : ℂ} {N : ℕ}
    (x : Fin N → HoloGerm z₀) (d_val : Fin N → ℂ) (hd : ∀ i, d_val i ≠ 0)
    (hrec : ∀ i : Fin N, ∃ (w : Fin N → ℤ) (c : ℂ),
      holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val i) * holoGermSin (x i) =
        (∑ j : Fin N, w j • x j) + algebraMap ℂ (HoloGerm z₀) c) :
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    let A_m := ι (holoGermVar z₀)
    let C_m : Fin N → MeroGerm z₀ := fun i =>
      A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) * ι (holoGermCos (x i))
    ∃ (F_u K_AC : IntermediateField ℂ (MeroGerm z₀)) (φ : K_AC →+* F_u⸨X⸩),
      (F_u ≤ K_AC) ∧ (A_m ∈ K_AC) ∧ (∀ i, C_m i ∈ K_AC) ∧
      (∀ i, ι (x i) ∈ F_u) ∧
      (∀ i, A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) * ι (holoGermSin (x i)) ∈ F_u) ∧
      (∀ (y : F_u) (hy : (y : MeroGerm z₀) ∈ K_AC), φ ⟨y, hy⟩ = HahnSeries.C y) ∧
      (∀ hA : A_m ∈ K_AC, φ ⟨A_m, hA⟩ = HahnSeries.single (-1) (1 : F_u)) ∧
      (∀ i, ∀ hCi : C_m i ∈ K_AC, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        (∀ m : ℤ, m < -1 → (φ ⟨C_m i, hCi⟩).coeff m = 0) ∧
        (φ ⟨C_m i, hCi⟩).coeff (-1) = (σ : F_u) * algebraMap ℂ F_u (d_val i) ∧
        (φ ⟨C_m i, hCi⟩).coeff 0 = 0) := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let A_m := ι (holoGermVar z₀)
  let C_m : Fin N → MeroGerm z₀ := fun i =>
    A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) * ι (holoGermCos (x i))
  obtain ⟨r, idx, hind, hspan_m⟩ := exists_ratBasis_mod_const x
  let u : Fin r → HoloGerm z₀ := fun l => x (idx l)
  let F_u : IntermediateField ℂ (MeroGerm z₀) :=
    IntermediateField.adjoin ℂ (Set.range fun l : Fin r => ι (u l))
  have hx_Fu : ∀ i : Fin N, ι (x i) ∈ F_u := fun i => by
    obtain ⟨q, c, hq⟩ := hspan_m i; rw [hq]
    exact F_u.add_mem (F_u.sum_mem fun l _ => F_u.mul_mem (F_u.algebraMap_mem _)
      (IntermediateField.subset_adjoin ℂ _ ⟨l, rfl⟩)) (F_u.algebraMap_mem _)
  have hL_Fu : ∀ i : Fin N, A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) * ι (holoGermSin (x i)) ∈ F_u := fun i => by
    obtain ⟨w, c, hw⟩ := hrec i
    have h1 := congrArg ι hw
    simp only [ι, map_mul, map_add, map_sum, map_zsmul,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at h1
    rw [h1]
    refine F_u.add_mem (F_u.sum_mem fun j _ => ?_) (F_u.algebraMap_mem _)
    rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm z₀))]
    exact F_u.mul_mem (F_u.algebraMap_mem _) (hx_Fu j)
  have hA_ne : A_m ≠ 0 := fun h0 => by
    have h1 := congrArg (meroGermDeriv z₀) h0
    rw [meroGermDeriv_algebraMap, holoGermDeriv_var, map_one, map_zero] at h1; exact one_ne_zero h1
  have hA_tr : Transcendental F_u A_m := by
    by_cases hr0 : r = 0
    · subst hr0
      have hFu_bot : F_u = ⊥ := le_antisymm
        (IntermediateField.adjoin_le_iff.mpr <| by rintro _ ⟨l, _⟩; exact Fin.elim0 l) bot_le
      exact transcendental_of_eq_bot hFu_bot (holoGermVar_transcendental z₀)
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have htr_ge : ((r + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (IntermediateField.adjoin ℂ
          (Set.range (fun i => ι (x i)) ∪ Set.range (fun i => ι (holoGermExpI (x i))))) := by
        refine single_scale_trdeg_ge hr_pos x u hind ⟨1, Nat.one_pos, fun l => ⟨Pi.single (idx l) 1, 0, ?_⟩⟩
        rw [Finset.sum_eq_single (idx l)]
        · simp [u]
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      let K_uA := IntermediateField.adjoin ℂ (Set.range (Fin.cons A_m (fun l : Fin r => ι (u l))))
      have hA_mem_KuA : A_m ∈ K_uA := IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩
      have hFu_le : F_u ≤ K_uA := IntermediateField.adjoin_le_iff.mpr <| by
        rintro _ ⟨l, rfl⟩; exact IntermediateField.subset_adjoin ℂ _ ⟨l.succ, rfl⟩
      have hsin_mem : ∀ i : Fin N, ι (holoGermSin (x i)) ∈ K_uA := fun i => by
        have hAd_ne : A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) ≠ 0 :=
          mul_ne_zero hA_ne ((map_ne_zero_iff _ (algebraMap ℂ _).injective).mpr (hd i))
        rw [← mul_div_cancel_left₀ (ι (holoGermSin (x i))) hAd_ne]
        exact K_uA.div_mem (hFu_le (hL_Fu i)) (K_uA.mul_mem hA_mem_KuA (K_uA.algebraMap_mem _))
      have htr_KuA : ((r + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ K_uA := by
        refine htr_ge.trans (trdeg_le_of_adjoin_algebraic _ K_uA ?_)
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact isAlgebraic_algebraMap (R := K_uA) (⟨ι (x i), hFu_le (hx_Fu i)⟩ : K_uA)
        · exact isAlgebraic_expI_of_sin_mem K_uA (x i) (hsin_mem i)
      have hind_uA : AlgebraicIndependent ℂ (Fin.cons A_m (fun l : Fin r => ι (u l))) :=
        algebraicIndependent_of_trdeg_ge_of_algebraic
          (Fin.cons A_m (fun l : Fin r => ι (u l))) K_uA (fun i => IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)
          (fun x hx => isAlgebraic_algebraMap (R := K_uA) (⟨x, hx⟩ : K_uA)) htr_KuA
      exact transcendental_head_of_algIndep_cons hind_uA
  let L_Fu : Fin N → F_u := fun i =>
    ⟨A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) * ι (holoGermSin (x i)), hL_Fu i⟩
  have hC_sq : ∀ i : Fin N,
      (C_m i) ^ 2 = (algebraMap ℂ (MeroGerm z₀) (d_val i) * A_m) ^ 2 - (L_Fu i : MeroGerm z₀) ^ 2 := fun i => by
    have hpyth : (ι (holoGermSin (x i))) ^ 2 + (ι (holoGermCos (x i))) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, holoGermSin_sq_add_cos_sq, map_one]
    dsimp only [C_m, L_Fu]
    linear_combination (A_m * algebraMap ℂ (MeroGerm z₀) (d_val i)) ^ 2 * hpyth
  obtain ⟨K_AC, φ, hFu_le, hA_mem, hC_mem, hφFu, hφA, hφC⟩ :=
    singleScale_laurent_embed_with_base F_u hA_tr d_val hd L_Fu C_m hC_sq
  exact ⟨F_u, K_AC, φ, hFu_le, hA_mem, hC_mem, hx_Fu, hL_Fu, hφFu, hφA, hφC⟩

end RatBasisModConst

end SmallParameterStandardMap.Rigidity.R08
