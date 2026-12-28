module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b1c2_FourPhaseRigidity
public import SmallParameterStandardMap.Rigidity.R08.Step3b1b_ExclusionD1
public import Mathlib.RingTheory.LocalProperties.Reduced

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b2a, `≤ 600` lines): Integer `ℚ`-Basis & Single-Scale CRS Data

1. `isAlgebraic_of_pow_isAlgebraic`: algebraic descent from `a ^ D` (`D > 0`) to `a`.
2. `exists_int_ratBasis_mod_const`: extracts an integer-cleared `ℚ`-basis modulo `ℂ` from any
   finite family `x : Fin N → HoloGerm z₀`.
3. `trdeg_adjoin_singleton_le_one` & `algIndep_over_singleton_of_trdeg_ge`: generic field-tower
   helpers yielding `AlgebraicIndependent ℂ(A) (ι ∘ u)`.
4. `singleScale_crs_data`: builds the single-scale relative representation over `k_A = ℂ(A)`
   together with constant-germ sine vanishing.
5. `sin_diff_zero_of_const_L_and_diff` & `real_sin_zero_imp_zero_or_pi`: `A²`-coefficient
   criterion forcing constant-`L` differences to lie in `πℤ`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators Topology Cardinal Polynomial

section IntRatBasis

/-- If `a ^ D` (`0 < D`) is algebraic over `F`, then `a` is algebraic over `F`. -/
lemma isAlgebraic_of_pow_isAlgebraic {F M : Type*} [Field F] [Field M] [Algebra F M]
    {a : M} {D : ℕ} (hD : 0 < D) (halg : IsAlgebraic F (a ^ D)) : IsAlgebraic F a := by
  have hcomp_coeff : ∀ (P : F[X]) (k : ℕ), (P.comp (Polynomial.X ^ D)).coeff (k * D) = P.coeff k := by
    intro P k
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
    | monomial e c =>
      rw [Polynomial.monomial_comp, ← pow_mul, mul_comm D e, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases h : e = k
      · subst h; simp
      · have hmul : e * D ≠ k * D := fun hm => h (Nat.eq_of_mul_eq_mul_right hD hm)
        simp [h, hmul]
  obtain ⟨P, hP_ne, hP0⟩ := halg
  let Q : F[X] := P.comp (Polynomial.X ^ D)
  have hQ_ne : Q ≠ 0 := fun h0 => hP_ne (Polynomial.ext fun k => by
    have h1 : Q.coeff (k * D) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hcomp_coeff P k] at h1; rw [h1, Polynomial.coeff_zero])
  refine ⟨Q, hQ_ne, ?_⟩
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]; exact hP0

/-- Extract an integer-cleared `ℚ`-basis modulo `ℂ` from any `x : Fin N → HoloGerm z₀`. -/
lemma exists_int_ratBasis_mod_const {z₀ : ℂ} {N : ℕ} (x : Fin N → HoloGerm z₀) :
    ∃ (r : ℕ) (idx : Fin r → Fin N) (D : ℕ) (_ : 0 < D)
      (u : Fin r → HoloGerm z₀) (P : Fin N → Fin r → ℤ) (c : Fin N → ℂ),
      (∀ l : Fin r, (D : ℤ) • u l = x (idx l)) ∧
      (∀ m : Fin r → ℤ, m ≠ 0 → holoGermDeriv z₀ (∑ l : Fin r, m l • u l) ≠ 0) ∧
      (∀ i : Fin N, x i = (∑ l : Fin r, P i l • u l) + algebraMap ℂ (HoloGerm z₀) (c i)) := by
  obtain ⟨r, idx, hind, hspan⟩ := exists_ratBasis_mod_const x
  choose q c hqc using hspan
  let D : ℕ := ∏ i : Fin N, ∏ l : Fin r, (q i l).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun l _ => (q i l).pos
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let u : Fin r → HoloGerm z₀ := fun l => algebraMap ℂ (HoloGerm z₀) (D : ℂ)⁻¹ * x (idx l)
  have hu_def : ∀ l : Fin r, (D : ℤ) • u l = x (idx l) := fun l => by
    dsimp only [u]
    rw [zsmul_eq_mul, Int.cast_natCast,
      show (D : HoloGerm z₀) = algebraMap ℂ (HoloGerm z₀) (D : ℂ) from (map_natCast _ D).symm,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ hD_ne, map_one, one_mul]
  let P : Fin N → Fin r → ℤ := fun i l =>
    (q i l).num * ((D / (q i l).den : ℕ) : ℤ)
  have hP_cast : ∀ (i : Fin N) (l : Fin r), ((P i l : ℤ) : ℚ) = (D : ℚ) * q i l := fun i l => by
    have hdvd : (q i l).den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun l' => (q i l').den) (Finset.mem_univ l))
        (Finset.dvd_prod_of_mem (fun i' => ∏ l' : Fin r, (q i' l').den) (Finset.mem_univ i))
    have hmul : ((D / (q i l).den : ℕ) : ℚ) * ((q i l).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hPc : ((P i l : ℤ) : ℚ) = ((q i l).num : ℚ) * ((D / (q i l).den : ℕ) : ℚ) := by
      dsimp only [P]; rw [Int.cast_mul, Int.cast_natCast]
    rw [hPc, ← hmul]; linear_combination ((D / (q i l).den : ℕ) : ℚ) * (Rat.mul_den_eq_num (q i l)).symm
  refine ⟨r, idx, D, hD_pos, u, P, c, hu_def, ?_, ?_⟩
  · intro m hm hder0
    have hD_sum : (D : ℤ) • (∑ l : Fin r, m l • u l) = ∑ l : Fin r, m l • x (idx l) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_comm, hu_def l]
    have h0 := congrArg (fun g => (D : ℤ) • g) hder0
    rw [smul_zero, ← map_zsmul, hD_sum] at h0
    exact hind m hm h0
  · intro i
    apply IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
    rw [hqc i, map_add, map_sum, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, zsmul_eq_mul, map_mul,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
      show (P i l : MeroGerm z₀) = algebraMap ℂ (MeroGerm z₀) (P i l : ℂ) from (map_intCast _ _).symm,
      ← mul_assoc, ← map_mul]
    congr 2
    have hC : (P i l : ℂ) = (D : ℂ) * (q i l : ℂ) := by exact_mod_cast hP_cast i l
    rw [hC, mul_comm (D : ℂ), mul_assoc, mul_inv_cancel₀ hD_ne, mul_one]

/-- A single transcendental element forms an `AlgebraicIndependent k` family over any `Unique ι`. -/
lemma algIndep_unique_of_transcendental {k M ι : Type*} [Field k] [Field M] [Algebra k M]
    [Unique ι] {a : M} (ha : Transcendental k a) :
    AlgebraicIndependent k (fun _ : ι => a) := by
  let e : MvPolynomial ι k ≃ₐ[k] k[X] := MvPolynomial.uniqueAlgEquiv k ι
  have h1 : ∀ Q : MvPolynomial ι k, Polynomial.aeval a (e Q) = MvPolynomial.aeval (fun _ : ι => a) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      have hi : i = default := Subsingleton.elim i default; subst hi
      rw [map_mul, map_mul, map_mul, hp]; simp [e]
  rw [algebraicIndependent_iff]
  intro P hP
  have h0 : Polynomial.aeval a (e P) = 0 := (h1 P).trans hP
  have heP0 : e P = 0 := by by_contra hne; exact ha ⟨e P, hne, h0⟩
  exact e.injective (heP0.trans (map_zero e).symm)

/-- Transcendence degree of a field generated by a single element is `≤ 1`. -/
lemma trdeg_adjoin_singleton_le_one {k M : Type*} [Field k] [Field M] [Algebra k M] (a : M) :
    Algebra.trdeg k (IntermediateField.adjoin k ({a} : Set M)) ≤ 1 := by
  let K := IntermediateField.adjoin k ({a} : Set M)
  by_cases halg : IsAlgebraic k a
  · have hK_alg : Algebra.IsAlgebraic k K :=
      IntermediateField.isAlgebraic_adjoin (by rintro _ rfl; exact halg.isIntegral)
    rw [trdeg_eq_zero_iff.mpr hK_alg]; exact zero_le
  · let aK : K := ⟨a, IntermediateField.subset_adjoin k _ rfl⟩
    have haK_tr : Transcendental k aK := fun ⟨P, hP_ne, hP0⟩ => halg ⟨P, hP_ne, by
      have := congrArg K.val hP0
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at this; exact this⟩
    have htb : IsTranscendenceBasis k (fun _ : ULift (Fin 1) => aK) := by
      open scoped IntermediateField.algebraAdjoinAdjoin in
      refine (algIndep_unique_of_transcendental haK_tr).isTranscendenceBasis_iff_isAlgebraic.mpr ?_
      let F₀ := IntermediateField.adjoin k (Set.range fun _ : ULift (Fin 1) => aK)
      have htop : F₀ = ⊤ := eq_top_iff.mpr fun y _ => by
        let T : IntermediateField k M := F₀.map K.val
        have hle : K ≤ T := IntermediateField.adjoin_le_iff.mpr <| by
          rintro _ rfl
          exact ⟨aK, IntermediateField.subset_adjoin k _ ⟨ULift.up 0, rfl⟩, rfl⟩
        obtain ⟨z, hz, hzy⟩ := hle y.2
        exact Subtype.ext hzy ▸ hz
      have hR₀F : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : ULift (Fin 1) => aK)) F₀ :=
        IsLocalization.isAlgebraic _
          (nonZeroDivisors (Algebra.adjoin k (Set.range fun _ : ULift (Fin 1) => aK)))
      let f₀ : F₀ →ₐ[Algebra.adjoin k (Set.range fun _ : ULift (Fin 1) => aK)] K :=
        { toRingHom := F₀.val.toRingHom, commutes' := fun _ => rfl }
      refine ⟨fun x => ?_⟩
      obtain ⟨P, hP_ne, hP0⟩ := Algebra.IsAlgebraic.isAlgebraic
        (R := Algebra.adjoin k (Set.range fun _ : ULift (Fin 1) => aK))
        (⟨x, htop.symm ▸ IntermediateField.mem_top⟩ : F₀)
      refine ⟨P, hP_ne, ?_⟩
      have h1 := congrArg f₀ hP0
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1; exact h1
    rw [← htb.cardinalMk_eq_trdeg]; simp

lemma trdeg_eq_of_algEquiv.{u, v} {k : Type u} {A B : Type v} [Field k] [Field A] [Field B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    Algebra.trdeg k A = Algebra.trdeg k B := by
  have haev : ∀ {ι : Type v} (f : A →ₐ[k] B) (b : ι → A) (P : MvPolynomial ι k),
      MvPolynomial.aeval (f ∘ b) P = f (MvPolynomial.aeval b P) := fun f b P => by
    rw [← AlgHom.comp_apply]; exact AlgHom.congr_fun (by ext i; simp) P
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' k A
  have hli : AlgebraicIndependent k (e ∘ b) :=
    algebraicIndependent_iff.mpr fun P hP =>
      algebraicIndependent_iff.mp hb.1 P (e.injective (by
        rw [map_zero]; exact (haev e.toAlgHom b P).symm.trans hP))
  have htb' : IsTranscendenceBasis k (e ∘ b) := by
    refine ⟨hli, fun t ht hsub => ?_⟩
    have hli_t : AlgebraicIndepOn k id (e.symm '' t) := by
      have hcomp := ht.comp (fun x : e.symm '' t => (⟨e x.1, by
        rcases x.2 with ⟨y, hy, hxy⟩; rw [← hxy, e.apply_symm_apply]; exact hy⟩ : t))
        (fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy)))
      refine algebraicIndependent_iff.mpr fun P hP =>
        algebraicIndependent_iff.mp hcomp P (e.symm.injective (by
          rw [map_zero]
          have h1 : (e.symm : B →ₐ[k] A) (MvPolynomial.aeval (fun x : e.symm '' t => e x.1) P) =
              MvPolynomial.aeval (fun x : e.symm '' t => x.1) P := by
            rw [← AlgHom.comp_apply]; exact AlgHom.congr_fun (by ext x; simp) P
          exact h1.trans hP))
    have hsub' : Set.range b ⊆ e.symm '' t := by
      rintro _ ⟨i, rfl⟩; exact ⟨e (b i), hsub ⟨i, rfl⟩, e.symm_apply_apply (b i)⟩
    have heq := hb.2 (e.symm '' t) hli_t hsub'
    ext y; constructor
    · exact fun hy => hsub hy
    · intro hy
      obtain ⟨i, hi⟩ : e.symm y ∈ Set.range b := heq.symm ▸ ⟨y, hy, rfl⟩
      exact ⟨i, by change e (b i) = y; rw [hi, e.apply_symm_apply]⟩
  rw [← hb.cardinalMk_eq_trdeg, ← htb'.cardinalMk_eq_trdeg]

/-- If `K_A = ℂ(a)` and `trdeg ℂ (ℂ(a, u)) ≥ r + 1` with `u : Fin r → M`, then `u` is
algebraically independent over `K_A`. -/
lemma algIndep_over_singleton_of_trdeg_ge {M : Type*} [Field M] [Algebra ℂ M]
    (a : M) {r : ℕ} (u : Fin r → M)
    (htr : ((r + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range (Fin.cons a u)))) :
    AlgebraicIndependent (IntermediateField.adjoin ℂ ({a} : Set M)) u := by
  let K_A := IntermediateField.adjoin ℂ ({a} : Set M)
  let K_uA := IntermediateField.adjoin ℂ (Set.range (Fin.cons a u))
  have hKA_le : K_A ≤ K_uA := IntermediateField.adjoin_le_iff.mpr <| by
    rintro _ rfl; exact IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩
  have hfin : FinTrdeg ℂ K_A := by
    let aK : K_A := ⟨a, IntermediateField.subset_adjoin ℂ _ rfl⟩
    let E : IntermediateField ℂ K_A := IntermediateField.adjoin ℂ ({aK} : Set K_A)
    have hE_top : E = ⊤ := eq_top_iff.mpr fun y _ => by
      let T : IntermediateField ℂ M := E.map K_A.val
      have hle : K_A ≤ T := IntermediateField.adjoin_le_iff.mpr <| by
        rintro _ rfl; exact ⟨aK, IntermediateField.subset_adjoin ℂ _ rfl, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hle y.2; exact Subtype.ext hzy ▸ hz
    refine ⟨⟨E, ⟨{aK}, by simp [E]⟩, ⟨fun x =>
      isAlgebraic_algebraMap (R := E) (⟨x, hE_top.symm ▸ IntermediateField.mem_top⟩ : E)⟩⟩⟩
  have hadd : Algebra.trdeg ℂ K_A + (r : Cardinal) ≤ Algebra.trdeg ℂ K_uA := by
    calc Algebra.trdeg ℂ K_A + (r : Cardinal)
        ≤ 1 + (r : Cardinal) := by gcongr; exact trdeg_adjoin_singleton_le_one a
      _ = ((r + 1 : ℕ) : Cardinal) := by push_cast; rw [add_comm]
      _ ≤ Algebra.trdeg ℂ K_uA := htr
  have hrel := relative_trdeg_ge_of_add_le K_A K_uA hKA_le hadd
  let _ : Algebra K_A K_uA := (IntermediateField.inclusion hKA_le).toRingHom.toAlgebra
  let K_uA_over : IntermediateField K_A M := IntermediateField.adjoin K_A (Set.range u)
  have hset_eq : (K_uA_over.restrictScalars ℂ : IntermediateField ℂ M) = K_uA := by
    apply le_antisymm
    · intro x hx
      let T : IntermediateField K_A M :=
        K_uA.toSubfield.toIntermediateField fun c => hKA_le c.2
      have hle : K_uA_over ≤ T := IntermediateField.adjoin_le_iff.mpr <| by
        rintro _ ⟨l, rfl⟩; exact IntermediateField.subset_adjoin ℂ _ ⟨l.succ, rfl⟩
      exact hle hx
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ ?_ i
      · exact K_uA_over.algebraMap_mem ⟨a, IntermediateField.subset_adjoin ℂ _ rfl⟩
      · intro l; exact IntermediateField.subset_adjoin K_A _ ⟨l, rfl⟩
  let eqv : K_uA ≃ₐ[K_A] K_uA_over :=
    { toFun := fun x => ⟨x.1, (SetLike.ext_iff.mp hset_eq x.1).mpr x.2⟩
      invFun := fun x => ⟨x.1, (SetLike.ext_iff.mp hset_eq x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrel' : (r : Cardinal) ≤ Algebra.trdeg K_A K_uA_over := by
    rwa [← trdeg_eq_of_algEquiv eqv]
  exact algebraicIndependent_of_trdeg_ge_of_algebraic u K_uA_over
    (fun l => IntermediateField.subset_adjoin K_A _ ⟨l, rfl⟩)
    (fun x hx => isAlgebraic_algebraMap (R := K_uA_over) (⟨x, hx⟩ : K_uA_over)) hrel'

end IntRatBasis

section SingleScaleCRS

/-- Core single-scale relative representation over `k_A = ℂ(A)`: given any cyclic sine system at
scale `z₀`, extracts `(r, u, P, c)` with `AlgebraicIndependent k_A (ι ∘ u)`, `expI(u)` algebraic
over `k_A(u)`, and the constant-site sine vanishing lemma. -/
lemma singleScale_crs_data {z₀ : ℂ} {N : ℕ} (next : Equiv.Perm (Fin N))
    (x : Fin N → HoloGerm z₀) (d_val : Fin N → ℂ) (hd : ∀ i, d_val i ≠ 0) (c_shift : Fin N → ℂ)
    (hrec : ∀ i : Fin N,
      x (next i) + x (next.symm i) - (2 : ℤ) • x i + algebraMap ℂ (HoloGerm z₀) (c_shift i) =
        holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val i) * holoGermSin (x i)) :
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    let A_m := ι (holoGermVar z₀)
    let k_A := IntermediateField.adjoin ℂ ({A_m} : Set (MeroGerm z₀))
    ∃ (r : ℕ) (u : Fin r → HoloGerm z₀) (P : Fin N → Fin r → ℤ) (c : Fin N → ℂ),
      (∀ m : Fin r → ℤ, m ≠ 0 → holoGermDeriv z₀ (∑ l : Fin r, m l • u l) ≠ 0) ∧
      AlgebraicIndependent k_A (fun l : Fin r => ι (u l)) ∧
      (∀ l : Fin r, IsAlgebraic (IntermediateField.adjoin k_A (Set.range fun j => ι (u j)))
        (ι (holoGermExpI (u l)))) ∧
      (∀ i : Fin N, x i = (∑ l : Fin r, P i l • u l) + algebraMap ℂ (HoloGerm z₀) (c i)) ∧
      (∀ i : Fin N, (∀ l, P i l = 0) → Complex.sin (evalHoloGerm z₀ (x i)) = 0) := by
  intro ι A_m k_A
  obtain ⟨r, idx, D, hD_pos, u, P, c, hu_def, hu_ind_mod, hx_eq⟩ := exists_int_ratBasis_mod_const x
  have hA_ne : A_m ≠ 0 := fun h0 => by
    have h1 := congrArg (meroGermDeriv z₀) h0
    rw [meroGermDeriv_algebraMap, holoGermDeriv_var, map_one, map_zero] at h1; exact one_ne_zero h1
  let K_uA := IntermediateField.adjoin ℂ (Set.range (Fin.cons A_m (fun l : Fin r => ι (u l))))
  have hA_KuA : A_m ∈ K_uA := IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩
  have hu_KuA : ∀ l : Fin r, ι (u l) ∈ K_uA := fun l =>
    IntermediateField.subset_adjoin ℂ _ ⟨l.succ, rfl⟩
  have hx_KuA : ∀ i : Fin N, ι (x i) ∈ K_uA := fun i => by
    rw [hx_eq i, map_add, map_sum, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
    refine K_uA.add_mem (K_uA.sum_mem fun l _ => ?_) (K_uA.algebraMap_mem _)
    rw [map_zsmul, zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm z₀))]
    exact K_uA.mul_mem (K_uA.algebraMap_mem _) (hu_KuA l)
  have hsin_KuA : ∀ i : Fin N, ι (holoGermSin (x i)) ∈ K_uA := fun i => by
    have hAd_ne : A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) ≠ 0 :=
      mul_ne_zero hA_ne ((map_ne_zero_iff _ (algebraMap ℂ _).injective).mpr (hd i))
    have hrec_m := congrArg ι (hrec i)
    simp only [ι, map_add, map_sub, map_zsmul, map_mul,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at hrec_m
    have hL_KuA : A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) * ι (holoGermSin (x i)) ∈ K_uA := by
      rw [← hrec_m]
      refine K_uA.add_mem (K_uA.sub_mem (K_uA.add_mem (hx_KuA _) (hx_KuA _)) ?_) (K_uA.algebraMap_mem _)
      rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm z₀))]
      exact K_uA.mul_mem (K_uA.algebraMap_mem _) (hx_KuA i)
    rw [← mul_div_cancel_left₀ (ι (holoGermSin (x i))) hAd_ne]
    exact K_uA.div_mem hL_KuA (K_uA.mul_mem hA_KuA (K_uA.algebraMap_mem _))
  have hind_both : AlgebraicIndependent ℂ (Fin.cons A_m (fun l : Fin r => ι (u l))) ∧
      AlgebraicIndependent k_A (fun l : Fin r => ι (u l)) := by
    by_cases hr0 : r = 0
    · subst hr0
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      have h1 : (Fin.cons A_m (fun l : Fin 0 => ι (u l))) = fun _ : Fin (0 + 1) => A_m :=
        funext fun i => by fin_cases i; rfl
      rw [h1]
      exact ⟨algIndep_unique_of_transcendental (holoGermVar_transcendental z₀),
        algebraicIndependent_empty_type⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have htr_ge : ((r + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (IntermediateField.adjoin ℂ
          (Set.range (fun i => ι (x i)) ∪ Set.range (fun i => ι (holoGermExpI (x i))))) := by
        refine single_scale_trdeg_ge hr_pos x u hu_ind_mod ⟨D, hD_pos, fun l => ⟨Pi.single (idx l) 1, 0, ?_⟩⟩
        rw [Finset.sum_eq_single (idx l)]
        · rw [← natCast_zsmul, hu_def l]; simp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have htr_KuA : ((r + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ K_uA := by
        refine htr_ge.trans (trdeg_le_of_adjoin_algebraic _ K_uA ?_)
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact isAlgebraic_algebraMap (R := K_uA) (⟨ι (x i), hx_KuA i⟩ : K_uA)
        · exact isAlgebraic_expI_of_sin_mem K_uA (x i) (hsin_KuA i)
      exact ⟨algebraicIndependent_of_trdeg_ge_of_algebraic
          (Fin.cons A_m (fun l : Fin r => ι (u l))) K_uA
          (fun i => IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)
          (fun y hy => isAlgebraic_algebraMap (R := K_uA) (⟨y, hy⟩ : K_uA)) htr_KuA,
        algIndep_over_singleton_of_trdeg_ge A_m (fun l => ι (u l)) htr_KuA⟩
  obtain ⟨hcons_ind, hu_algInd⟩ := hind_both
  let F_k := IntermediateField.adjoin k_A (Set.range fun l : Fin r => ι (u l))
  have hKuA_le_Fk : K_uA ≤ F_k.restrictScalars ℂ := IntermediateField.adjoin_le_iff.mpr <| by
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ ?_ i
    · exact F_k.algebraMap_mem ⟨A_m, IntermediateField.subset_adjoin ℂ _ rfl⟩
    · intro l; exact IntermediateField.subset_adjoin k_A _ ⟨l, rfl⟩
  have hEu_alg : ∀ l : Fin r, IsAlgebraic F_k (ι (holoGermExpI (u l))) := fun l => by
    have hpow : (ι (holoGermExpI (u l))) ^ D = ι (holoGermExpI (x (idx l))) := by
      rw [← hu_def l, holoGermExpI_zsmul, zpow_natCast]
    apply isAlgebraic_of_pow_isAlgebraic hD_pos
    rw [hpow]
    exact isAlgebraic_expI_of_sin_mem (F_k.restrictScalars ℂ) (x (idx l)) (hKuA_le_Fk (hsin_KuA (idx l)))
  refine ⟨r, u, P, c, hu_ind_mod, hu_algInd, hEu_alg, hx_eq, fun i hPi => ?_⟩
  have hx_const : x i = algebraMap ℂ (HoloGerm z₀) (c i) := by
    rw [hx_eq i, Finset.sum_eq_zero fun l _ => by rw [hPi l, zero_zsmul], zero_add]
  have hsin_c : holoGermSin (x i) = algebraMap ℂ (HoloGerm z₀) (Complex.sin (c i)) := by
    rw [hx_const]
    exact holoGermSin_mk (z₀ := z₀) (f := fun _ => c i) analyticAt_const
  have hrec_m := congrArg ι (hrec i)
  rw [hsin_c] at hrec_m
  let F_u := IntermediateField.adjoin ℂ (Set.range fun l : Fin r => ι (u l))
  have hA_tr : Transcendental F_u A_m := transcendental_head_of_algIndep_cons hcons_ind
  have hlhs_Fu : ι (x (next i) + x (next.symm i) - (2 : ℤ) • x i +
      algebraMap ℂ (HoloGerm z₀) (c_shift i)) ∈ F_u := by
    have hx_Fu : ∀ j : Fin N, ι (x j) ∈ F_u := fun j => by
      rw [hx_eq j, map_add, map_sum, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
      refine F_u.add_mem (F_u.sum_mem fun l _ => ?_) (F_u.algebraMap_mem _)
      rw [map_zsmul, zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm z₀))]
      exact F_u.mul_mem (F_u.algebraMap_mem _) (IntermediateField.subset_adjoin ℂ _ ⟨l, rfl⟩)
    simp only [ι, map_add, map_sub, map_zsmul,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
    refine F_u.add_mem (F_u.sub_mem (F_u.add_mem (hx_Fu _) (hx_Fu _)) ?_) (F_u.algebraMap_mem _)
    rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm z₀))]
    exact F_u.mul_mem (F_u.algebraMap_mem _) (hx_Fu i)
  have hcoeff0 : d_val i * Complex.sin (c i) = 0 := by
    by_contra hne
    have hmul_eq : A_m * algebraMap ℂ (MeroGerm z₀) (d_val i * Complex.sin (c i)) ∈ F_u := by
      rw [map_mul, ← mul_assoc]
      have h2 : ι (holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val i) *
          algebraMap ℂ (HoloGerm z₀) (Complex.sin (c i))) =
          A_m * algebraMap ℂ (MeroGerm z₀) (d_val i) * algebraMap ℂ (MeroGerm z₀) (Complex.sin (c i)) := by
        simp only [ι, A_m, map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
      rw [← h2, ← hrec_m]; exact hlhs_Fu
    have hA_Fu : A_m ∈ F_u := by
      have h1 := F_u.mul_mem hmul_eq (F_u.algebraMap_mem (d_val i * Complex.sin (c i))⁻¹)
      rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, mul_one] at h1; exact h1
    exact hA_tr (isAlgebraic_algebraMap (R := F_u) (⟨A_m, hA_Fu⟩ : F_u))
  have hsin0 : Complex.sin (c i) = 0 := (mul_eq_zero.mp hcoeff0).resolve_left (hd i)
  rw [hx_const]; exact hsin0

/-- If `x₁ - x₂ = const` as germs and both `A d₁ sin x₁` and `A d₂ sin x₂` are constant germs,
then `Complex.sin (x₁(z₀) - x₂(z₀)) = 0` (`A²` coefficient argument). -/
lemma sin_diff_zero_of_const_L_and_diff {z₀ : ℂ} {x₁ x₂ : HoloGerm z₀} {d₁ d₂ L₁ L₂ c : ℂ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hdiff : x₁ - x₂ = algebraMap ℂ (HoloGerm z₀) c)
    (hL₁ : holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) d₁ * holoGermSin x₁ =
      algebraMap ℂ (HoloGerm z₀) L₁)
    (hL₂ : holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) d₂ * holoGermSin x₂ =
      algebraMap ℂ (HoloGerm z₀) L₂) :
    Complex.sin (evalHoloGerm z₀ x₁ - evalHoloGerm z₀ x₂) = 0 := by
  have hev_diff : evalHoloGerm z₀ x₁ - evalHoloGerm z₀ x₂ = c := by
    have h := congrArg (evalHoloGerm z₀) hdiff; rw [map_sub] at h; exact h
  rw [hev_diff]
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let A_m := ι (holoGermVar z₀)
  have hA_tr : Transcendental ℂ A_m := holoGermVar_transcendental z₀
  have hA_ne : A_m ≠ 0 := fun h0 => hA_tr (by rw [h0]; exact isAlgebraic_zero)
  have hsin_add : holoGermSin x₁ =
      holoGermSin x₂ * algebraMap ℂ (HoloGerm z₀) (Complex.cos c) +
      holoGermCos x₂ * algebraMap ℂ (HoloGerm z₀) (Complex.sin c) := by
    have hx₁ : x₁ = x₂ + algebraMap ℂ (HoloGerm z₀) c := eq_add_of_sub_eq' hdiff
    rw [hx₁]
    obtain ⟨f, hf, rfl⟩ : ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀), x₂ = mkHoloGerm f hf := by
      rcases x₂ with ⟨_, f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
    have hadd_mk : mkHoloGerm f hf + algebraMap ℂ (HoloGerm z₀) c =
        mkHoloGerm (fun z => f z + c) (hf.add analyticAt_const) := Subtype.ext rfl
    rw [hadd_mk, holoGermSin_mk, holoGermSin_mk, holoGermCos_mk]
    apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z => Complex.sin_add (f z) c
  have hs1 : ι (holoGermSin x₁) = algebraMap ℂ (MeroGerm z₀) (L₁ / d₁) / A_m := by
    have h1 := congrArg ι hL₁
    simp only [ι, map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at h1
    rw [eq_div_iff hA_ne, map_div₀]
    field_simp [hA_ne, (map_ne_zero_iff _ (algebraMap ℂ _).injective).mpr hd₁]
    linear_combination h1
  have hs2 : ι (holoGermSin x₂) = algebraMap ℂ (MeroGerm z₀) (L₂ / d₂) / A_m := by
    have h2 := congrArg ι hL₂
    simp only [ι, map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at h2
    rw [eq_div_iff hA_ne, map_div₀]
    field_simp [hA_ne, (map_ne_zero_iff _ (algebraMap ℂ _).injective).mpr hd₂]
    linear_combination h2
  have hcos_eq : ι (holoGermCos x₂) * algebraMap ℂ (MeroGerm z₀) (Complex.sin c) =
      algebraMap ℂ (MeroGerm z₀) (L₁ / d₁ - (L₂ / d₂) * Complex.cos c) / A_m := by
    have h := congrArg ι hsin_add
    simp only [ι, map_add, map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at h
    rw [hs1, hs2] at h; rw [map_sub, map_mul, sub_div]; linear_combination -h
  have hpyth : (ι (holoGermSin x₂)) ^ 2 + (ι (holoGermCos x₂)) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, holoGermSin_sq_add_cos_sq, map_one]
  set α : ℂ := L₁ / d₁ - (L₂ / d₂) * Complex.cos c
  set β : ℂ := L₂ / d₂
  have hpoly : algebraMap ℂ (MeroGerm z₀) ((Complex.sin c) ^ 2) * A_m ^ 2 -
      algebraMap ℂ (MeroGerm z₀) (α ^ 2 + β ^ 2 * (Complex.sin c) ^ 2) = 0 := by
    have hsq := congrArg (· ^ 2) hcos_eq
    rw [mul_pow, div_pow] at hsq
    have h2 : (1 - (algebraMap ℂ (MeroGerm z₀) β / A_m) ^ 2) *
        (algebraMap ℂ (MeroGerm z₀) (Complex.sin c)) ^ 2 =
        (algebraMap ℂ (MeroGerm z₀) α) ^ 2 / A_m ^ 2 := by
      rw [← hsq, ← hs2]
      linear_combination -(algebraMap ℂ (MeroGerm z₀) (Complex.sin c)) ^ 2 * hpyth
    have hA2 : A_m ^ 2 ≠ 0 := pow_ne_zero 2 hA_ne
    rw [div_pow] at h2; field_simp [hA2] at h2
    simp only [map_add, map_mul, map_pow] at h2 ⊢
    linear_combination h2
  by_contra hsin_ne
  let P : ℂ[X] := Polynomial.C ((Complex.sin c) ^ 2) * Polynomial.X ^ 2 -
    Polynomial.C (α ^ 2 + β ^ 2 * (Complex.sin c) ^ 2)
  have hP_ne : P ≠ 0 := fun h0 => by
    have hc : P.coeff 2 = (Complex.sin c) ^ 2 := by
      dsimp only [P]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.coeff_C,
        ite_eq_right (by norm_num), sub_zero]
    rw [h0, Polynomial.coeff_zero] at hc
    exact pow_ne_zero 2 hsin_ne hc.symm
  exact hA_tr ⟨P, hP_ne, by
    simpa only [P, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] using hpoly⟩

lemma real_sin_zero_imp_zero_or_pi {r : ℝ} (h : Complex.sin (r : ℂ) = 0) :
    (r : RadianCircle) = 0 ∨ (r : RadianCircle) = (Real.pi : RadianCircle) := by
  have hr : Real.sin r = 0 := Complex.ofReal_eq_zero.mp (by rw [Complex.ofReal_sin r]; exact h)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hr
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    have : ((r : ℝ) : RadianCircle) = ((0 : ℝ) : RadianCircle) := by
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨m, by simp only [zsmul_eq_mul]; rw [← hk, hm]; push_cast; ring⟩
    simpa using this
  · right
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨m, by simp only [zsmul_eq_mul]; rw [← hk, hm]; push_cast; ring⟩

end SingleScaleCRS

end SmallParameterStandardMap.Rigidity.R08
