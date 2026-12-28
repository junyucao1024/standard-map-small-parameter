module

public import SmallParameterStandardMap.Rigidity.R08.Step2b1_SquareClassIndep

@[expose] public section

/-!
# Track 5 (`R08`, Stage 2b2, `≤ 600` lines): Signed Group Indicators `e_g ∈ W_0` & Cyclic Laplacian

1. Proves `signedIndicator_mem_range_P` (`R08` L71): for active sine-groups detected by the
   Laplacian under algebraic independence of `u`, every signed group indicator `e_g` lies in `im_ℚ P`.
2. Proves the cyclic-block discrete Laplacian identities (`R08` L73–82): summation by parts,
   strict negativity of `ε_i (Δ e_g)_i`, even shifts and eq. `(3)` (`ε_i z_i / K_i = z_j / K_j`),
   and vanishing of inactive rows of `P` on every active block (`R08` L81).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField MvPolynomial
open scoped BigOperators Polynomial

/-! ### 1. Signed group indicator membership `e_g ∈ W_0` (`R08` L71) -/

section SignedIndicatorMembership

private lemma exists_direction_nonzero {k : Type*} [Field k] [CharZero k] {r g : ℕ}
    (a : Fin g → Fin r → k) (ha : ∀ j, a j ≠ 0) :
    ∃ v : Fin r → k, ∀ j : Fin g, ∑ l : Fin r, a j l * v l ≠ 0 := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  let lin (j : Fin g) : MvPolynomial (Fin r) k :=
    ∑ l : Fin r, MvPolynomial.C (a j l) * MvPolynomial.X l
  have hlin_ne : ∀ j : Fin g, lin j ≠ 0 := fun j h0 => by
    apply ha j; ext l
    have hev := congrArg (MvPolynomial.eval (Pi.single l (1 : k))) h0
    simp only [lin, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero] at hev
    simpa [Pi.single_apply] using hev
  let P : MvPolynomial (Fin r) k := ∏ j : Fin g, lin j
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hlin_ne j
  obtain ⟨v, hv⟩ : ∃ v : Fin r → k, MvPolynomial.eval v P ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP_ne (MvPolynomial.funext_iff.mpr fun v => by simpa using hall v)
  exact ⟨v, fun j h0 => hv (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [lin] using h0))⟩

private lemma mem_colSpan_of_forall_orthog {k : Type*} [Field k] {N r : ℕ}
    (P : Fin N → Fin r → k) (e : Fin N → k)
    (horth : ∀ lam : Fin N → k, (∀ l : Fin r, ∑ i : Fin N, lam i * P i l = 0) →
      ∑ i : Fin N, lam i * e i = 0) :
    ∃ y : Fin r → k, ∀ i : Fin N, e i = ∑ l : Fin r, P i l * y l := by
  let W : Submodule k (Fin N → k) := Submodule.span k (Set.range fun l i => P i l)
  have heW : e ∈ W := by
    by_contra hnot
    have hmk_ne : W.mkQ e ≠ 0 := fun h0 => hnot ((Submodule.Quotient.mk_eq_zero W).mp h0)
    let B := Module.Basis.ofVectorSpace k ((Fin N → k) ⧸ W)
    obtain ⟨idx, hidx_ne⟩ : ∃ idx, B.repr (W.mkQ e) idx ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : B.repr (W.mkQ e) = 0 := Finsupp.ext hall
      exact hmk_ne (B.repr.injective (by simpa using h0))
    let φ : (Fin N → k) →ₗ[k] k := (B.coord idx).comp W.mkQ
    let lam : Fin N → k := fun i => φ (Pi.single i 1)
    have hφ_apply : ∀ u : Fin N → k, φ u = ∑ i : Fin N, lam i * u i := fun u => by
      conv_lhs => rw [show u = ∑ i, u i • Pi.single i (1 : k) by ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hφ_W : ∀ w ∈ W, φ w = 0 := fun w hw => by
      have h0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
      change B.coord idx (W.mkQ w) = 0; rw [h0, map_zero]
    exact hidx_ne (by
      change φ e = 0; rw [hφ_apply, horth lam fun l => by rw [← hφ_apply]; exact hφ_W _ (Submodule.subset_span ⟨l, rfl⟩)])
  rw [Submodule.mem_span_range_iff_exists_fun] at heW; obtain ⟨y, hy⟩ := heW
  exact ⟨y, fun i => by simpa [Finset.sum_apply, smul_eq_mul, mul_comm] using (congrFun hy i).symm⟩

/-- Rational descent of column-space membership for integer matrices over `CharZero k`. -/
lemma rat_colSpan_of_field_colSpan {k : Type*} [Field k] [CharZero k] {N r : ℕ}
    (P : Fin N → Fin r → ℤ) (e : Fin N → ℤ)
    (hmem : ∃ y : Fin r → k, ∀ i : Fin N, (e i : k) = ∑ l : Fin r, (P i l : k) * y l) :
    ∃ y : Fin r → ℚ, ∀ i : Fin N, (e i : ℚ) = ∑ l : Fin r, (P i l : ℚ) * y l := by
  obtain ⟨y_k, hy_k⟩ := hmem
  refine mem_colSpan_of_forall_orthog (fun i l => (P i l : ℚ)) (fun i => (e i : ℚ)) fun lam hlam => ?_
  have hsum_k : ((∑ i : Fin N, lam i * (e i : ℚ) : ℚ) : k) = 0 := by
    rw [Rat.cast_sum]
    calc (∑ i : Fin N, ((lam i * (e i : ℚ) : ℚ) : k))
        = ∑ i : Fin N, (lam i : k) * ∑ l : Fin r, (P i l : k) * y_k l :=
            Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul, Rat.cast_intCast, hy_k i]
      _ = ∑ l : Fin r, (∑ i : Fin N, (lam i : k) * (P i l : k)) * y_k l := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun l _ => by
            have h0 : ((∑ i : Fin N, lam i * (P i l : ℚ) : ℚ) : k) = 0 := by
              rw [hlam l, Rat.cast_zero]
            have hcast : (∑ i : Fin N, (lam i : k) * (P i l : k)) =
                ((∑ i : Fin N, lam i * (P i l : ℚ) : ℚ) : k) := by
              rw [Rat.cast_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul, Rat.cast_intCast]
            rw [hcast, h0, zero_mul]
  exact Rat.cast_injective (hsum_k.trans (Rat.cast_zero (α := k)).symm)

private lemma derivation_eq_zero_of_isAlgebraic_base
    {k L : Type*} [Field k] [Field L] [CharZero k] [Algebra k L]
    (D : Derivation k L L) {x : L} (hx : IsAlgebraic k x) : D x = 0 := by
  have hmin_ne : Polynomial.aeval x (minpoly k x).derivative ≠ 0 := fun h0 => by
    have hcop : IsCoprime (minpoly k x) (minpoly k x).derivative :=
      (minpoly.irreducible hx.isIntegral).separable
    have hder0 : (minpoly k x).derivative = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt
      (minpoly.dvd k x h0)
      (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hx.isIntegral).ne')
    rw [hder0, isCoprime_zero_right] at hcop
    exact (minpoly.irreducible hx.isIntegral).not_isUnit hcop
  have h0 : D (Polynomial.aeval x (minpoly k x)) = 0 := by rw [minpoly.aeval, map_zero]
  have haeval : ∀ Q : k[X], D (Polynomial.aeval x Q) = Polynomial.aeval x Q.derivative * D x := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]; ring
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        ← Algebra.smul_def, D.map_smul, D.leibniz_pow]
      cases n with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel, smul_eq_mul, Algebra.smul_def, map_mul, map_natCast]
        have hnat : (algebraMap ℕ L) (d + 1) = ((d + 1 : ℕ) : L) := rfl
        rw [hnat]; ring
  rw [haeval (minpoly k x)] at h0
  exact (mul_eq_zero.mp h0).resolve_left hmin_ne

private lemma exists_dirDeriv_adjoin {k M : Type*} [Field k] [Field M] [CharZero k] [Algebra k M]
    {r : ℕ} {u : Fin r → M} (hu : AlgebraicIndependent k u) (v : Fin r → k) :
    let F := IntermediateField.adjoin k (Set.range u)
    let uF : Fin r → F := fun l => ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩
    ∃ D_F : Derivation k F F, ∀ l : Fin r, D_F (uF l) = algebraMap k F (v l) := by
  intro F uF
  have huF_ind : AlgebraicIndependent k uF := AlgebraicIndependent.of_comp F.val hu
  have huF_tb : IsTranscendenceBasis k uF := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    refine huF_ind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    have hR₀F : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) F :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (Algebra.adjoin k (Set.range u)))
    refine ⟨fun x => ?_⟩
    obtain ⟨P, hP_ne, hP0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range u)) x
    let iso : Algebra.adjoin k (Set.range u) ≃ₐ[k] Algebra.adjoin k (Set.range uF) :=
      hu.aevalEquiv.symm.trans huF_ind.aevalEquiv
    refine ⟨P.map iso.toRingHom, (Polynomial.map_ne_zero_iff iso.injective).mpr hP_ne, ?_⟩
    have hcomm : ∀ y : Algebra.adjoin k (Set.range u),
        ((algebraMap (Algebra.adjoin k (Set.range uF)) F (iso y) : F) : M) = (y : M) := fun y => by
      obtain ⟨Q, rfl⟩ := hu.aevalEquiv.surjective y
      have h1 : iso (hu.aevalEquiv Q) = huF_ind.aevalEquiv Q := by simp [iso]
      rw [h1]; change F.val (MvPolynomial.aeval uF Q) = MvPolynomial.aeval u Q
      rw [← AlgHom.comp_apply]; exact AlgHom.congr_fun (by ext l; simp [uF]) Q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hmap : (algebraMap (Algebra.adjoin k (Set.range uF)) F).comp iso.toRingHom =
        algebraMap (Algebra.adjoin k (Set.range u)) F := by
      apply RingHom.ext; intro y; exact Subtype.ext (hcomm y)
    rw [hmap]; exact hP0
  refine ⟨{
    toFun := fun x => ∑ l : Fin r, v l • partialDer huF_tb l x
    map_add' := fun x y => by simp only [map_add, smul_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      change (∑ l : Fin r, v l • partialDer huF_tb l (c • x)) =
        c • ∑ l : Fin r, v l • partialDer huF_tb l x
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [(partialDer huF_tb l).map_smul, smul_comm]
    map_one_eq_zero' := by simp
    leibniz' := fun x y => by
      change (∑ l : Fin r, v l • partialDer huF_tb l (x * y)) =
        x • (∑ l : Fin r, v l • partialDer huF_tb l y) +
          y • (∑ l : Fin r, v l • partialDer huF_tb l x)
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by
        rw [(partialDer huF_tb l).leibniz, smul_add, smul_comm x, smul_comm y] }, fun l => ?_⟩
  change ∑ m : Fin r, v m • partialDer huF_tb m (uF l) = _
  rw [Finset.sum_eq_single l]
  · rw [partialDer_apply_basis huF_tb l l]; simp [Algebra.smul_def]
  · intro m _ hml; rw [partialDer_apply_basis huF_tb m l, ite_eq_right (Ne.symm hml), smul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ l))

private lemma directional_logDeriv_eval
    {k M : Type*} [Field k] [Field M] [CharZero k] [Algebra k M]
    {I_k : k} (hIk_ne : I_k ≠ 0)
    {N r g : ℕ} {u : Fin r → M} (hu : AlgebraicIndependent k u)
    (P : Fin N → Fin r → ℤ) (K_val : Fin N → k) (hK : ∀ i, K_val i ≠ 0)
    (c₀ : Fin N → k) (a : Fin N → Fin r → k) (C : Fin N → M)
    (hC_sq : ∀ i, (C i) ^ 2 = (algebraMap k M (K_val i)) ^ 2 *
      (1 - (algebraMap k M (c₀ i) + ∑ l : Fin r, algebraMap k M (a i l) * u l) ^ 2))
    (E_x : Fin N → M) (hEx_ne : ∀ i, E_x i ≠ 0)
    (E_u : Fin r → M) (hEu_ne : ∀ l, E_u l ≠ 0)
    (hEu_alg : ∀ l, IsAlgebraic (IntermediateField.adjoin k (Set.range u)) (E_u l))
    (E_x0 : Fin N → k) (hEx0_ne : ∀ i, E_x0 i ≠ 0)
    (hEx_monom : ∀ i, E_x i = algebraMap k M (E_x0 i) * ∏ l : Fin r, (E_u l) ^ (P i l))
    (hsin : ∀ i, E_x i - (E_x i)⁻¹ =
      algebraMap k M (2 * I_k) *
        (algebraMap k M (c₀ i) + ∑ l : Fin r, algebraMap k M (a i l) * u l))
    (hcos : ∀ i, E_x i + (E_x i)⁻¹ = algebraMap k M 2 * (C i / algebraMap k M (K_val i)))
    (rep : Fin g → Fin N) (grp : Fin N → Option (Fin g)) (ε : Fin N → ℤ)
    (hgrp_none : ∀ i, grp i = none ↔ a i = 0)
    (hC_rep_ne : ∀ j, C (rep j) ≠ 0)
    (hgrp_Ex : ∀ i j, grp i = some j →
      (ε i = 1 ∨ ε i = -1) ∧ ∃ σ : k, σ ≠ 0 ∧ E_x i = algebraMap k M σ * (E_x (rep j)) ^ (ε i))
    (v : Fin r → k) :
    ∃ (q_u : Fin r → M) (q_x : Fin N → M),
      (∀ i, q_x i = ∑ l : Fin r, algebraMap k M (P i l : k) * q_u l) ∧
      (∀ i, grp i = none → q_x i = 0) ∧
      (∀ i j, grp i = some j →
        q_x i = algebraMap k M ((ε i : k) * (K_val (rep j) * ∑ l : Fin r, a (rep j) l * v l)) *
          (C (rep j))⁻¹) := by
  let F := IntermediateField.adjoin k (Set.range u)
  let uF : Fin r → F := fun l => ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hF_k : ∀ c : k, algebraMap F M (algebraMap k F c) = algebraMap k M c := fun _ => rfl
  have hF_u : ∀ l, algebraMap F M (uF l) = u l := fun _ => rfl
  obtain ⟨D_F, hDF_u⟩ := exists_dirDeriv_adjoin hu v
  let S_alg : Set M := Set.range E_u ∪ Set.range E_x ∪ Set.range C
  let L_alg := IntermediateField.adjoin F S_alg
  have hEx_alg : ∀ i, IsAlgebraic F (E_x i) := fun i => by
    let ellF : F := algebraMap k F (c₀ i) + ∑ l : Fin r, algebraMap k F (a i l) * uF l
    let P2 : F[X] := Polynomial.X ^ 2 - Polynomial.C (algebraMap k F (2 * I_k) * ellF) * Polynomial.X - 1
    refine ⟨P2, fun h0 => by
      simpa [P2, Polynomial.coeff_one] using congrArg (fun q : F[X] => q.coeff 2) h0, ?_⟩
    have h1 := congrArg (fun z => z * E_x i) (hsin i)
    rw [sub_mul, inv_mul_cancel₀ (hEx_ne i)] at h1
    simp only [P2, ellF, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_add, map_sum, hF_k, hF_u]
    rw [map_mul] at h1; linear_combination h1
  have hC_alg : ∀ i, IsAlgebraic F (C i) := fun i => by
    let ellF : F := algebraMap k F (c₀ i) + ∑ l : Fin r, algebraMap k F (a i l) * uF l
    let cF : F := (algebraMap k F (K_val i)) ^ 2 * (1 - ellF ^ 2)
    let P2 : F[X] := Polynomial.X ^ 2 - Polynomial.C cF
    refine ⟨P2, fun h0 => by
      simpa [P2, Polynomial.coeff_C] using congrArg (fun q : F[X] => q.coeff 2) h0, ?_⟩
    simp only [P2, cF, ellF, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_add, map_sum, hF_k, hF_u]; linear_combination hC_sq i
  have : Algebra.IsAlgebraic F L_alg := IntermediateField.isAlgebraic_adjoin (by
    rintro y ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hEu_alg l).isIntegral
    · exact (hEx_alg i).isIntegral
    · exact (hC_alg i).isIntegral)
  have : Algebra.FormallyEtale F L_alg := Algebra.FormallyEtale.of_isSeparable F L_alg
  let D_L : Derivation k L_alg L_alg :=
    extendDerivationOfFormallyEtale (S := F) (T := L_alg) ((Algebra.linearMap F L_alg).compDer D_F)
  have hDL_F : ∀ x : F, D_L (algebraMap F L_alg x) = algebraMap F L_alg (D_F x) := fun x =>
    extendDerivationOfFormallyEtale_algebraMap ((Algebra.linearMap F L_alg).compDer D_F) x
  let ExL : Fin N → L_alg := fun i => ⟨E_x i, IntermediateField.subset_adjoin F S_alg (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  let EuL : Fin r → L_alg := fun l => ⟨E_u l, IntermediateField.subset_adjoin F S_alg (Or.inl (Or.inl ⟨l, rfl⟩))⟩
  let CL : Fin N → L_alg := fun i => ⟨C i, IntermediateField.subset_adjoin F S_alg (Or.inr ⟨i, rfl⟩)⟩
  have hExL_ne : ∀ i, ExL i ≠ 0 := fun i h0 => hEx_ne i (congrArg Subtype.val h0)
  have hEuL_ne : ∀ l, EuL l ≠ 0 := fun l h0 => hEu_ne l (congrArg Subtype.val h0)
  have hIkL : algebraMap k L_alg I_k ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k L_alg).injective).mpr hIk_ne
  have hval_k : ∀ c : k, L_alg.val (algebraMap k L_alg c) = algebraMap k M c := fun _ => rfl
  let q_uL : Fin r → L_alg := fun l => D_L (EuL l) / (algebraMap k L_alg I_k * EuL l)
  let q_xL : Fin N → L_alg := fun i => D_L (ExL i) / (algebraMap k L_alg I_k * ExL i)
  refine ⟨fun l => L_alg.val (q_uL l), fun i => L_alg.val (q_xL i), ?_, ?_, ?_⟩
  · intro i
    have hEq : ExL i = algebraMap k L_alg (E_x0 i) * ∏ l : Fin r, (EuL l) ^ (P i l) := by
      apply Subtype.ext
      change E_x i = L_alg.val (algebraMap k L_alg (E_x0 i) * ∏ l : Fin r, (EuL l) ^ (P i l))
      rw [map_mul, hval_k, map_prod]; simp_rw [map_zpow₀]; exact hEx_monom i
    have hEx0L : algebraMap k L_alg (E_x0 i) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap k L_alg).injective).mpr (hEx0_ne i)
    have hlog : D_L (ExL i) / ExL i = ∑ l : Fin r, (P i l : L_alg) * (D_L (EuL l) / EuL l) := by
      rw [hEq, show D_L (algebraMap k L_alg (E_x0 i) * ∏ l, (EuL l) ^ (P i l)) =
          algebraMap k L_alg (E_x0 i) * D_L (∏ l, (EuL l) ^ (P i l)) by
        rw [← Algebra.smul_def, D_L.map_smul, Algebra.smul_def]]
      rw [mul_div_mul_left _ _ hEx0L,
        derivation_prod_div D_L Finset.univ (fun l => (EuL l) ^ (P i l))
          (fun l _ => zpow_ne_zero (P i l) (hEuL_ne l))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [derivation_zpow D_L (hEuL_ne l) (P i l)]
      have hpow : (EuL l) ^ (P i l - 1) * EuL l = (EuL l) ^ (P i l) := by
        rw [← zpow_add_one₀ (hEuL_ne l), sub_add_cancel]
      have hne1 : (EuL l) ^ (P i l) ≠ 0 := zpow_ne_zero (P i l) (hEuL_ne l)
      field_simp [hne1, hEuL_ne l]
      linear_combination (P i l : L_alg) * D_L (EuL l) * hpow
    have hqxL : q_xL i = ∑ l : Fin r, (P i l : L_alg) * q_uL l := by
      calc q_xL i = (D_L (ExL i) / ExL i) / algebraMap k L_alg I_k := by
              dsimp only [q_xL]; rw [mul_comm, div_mul_eq_div_div]
        _ = (∑ l : Fin r, (P i l : L_alg) * (D_L (EuL l) / EuL l)) / algebraMap k L_alg I_k := by
              rw [hlog]
        _ = ∑ l : Fin r, (P i l : L_alg) * q_uL l := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              exact Finset.sum_congr rfl fun l _ => by dsimp only [q_uL]; field_simp [hIkL, hEuL_ne l]
    simpa [map_sum, map_mul, map_intCast] using congrArg L_alg.val hqxL
  · intro i hi
    have ha0 : a i = 0 := (hgrp_none i).mp hi
    have halg_k : IsAlgebraic k (ExL i) := by
      let P2 : k[X] := Polynomial.X ^ 2 - Polynomial.C (2 * I_k * c₀ i) * Polynomial.X - 1
      refine ⟨P2, fun h0 => by
        simpa [P2, Polynomial.coeff_one] using congrArg (fun q : k[X] => q.coeff 2) h0, ?_⟩
      apply Subtype.ext
      have h1 := congrArg (fun z => z * E_x i) (hsin i)
      rw [sub_mul, inv_mul_cancel₀ (hEx_ne i)] at h1
      simp only [ha0, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero] at h1
      change L_alg.val (Polynomial.aeval (ExL i) P2) = 0
      simp only [P2, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_one, hval_k]
      change (E_x i) ^ 2 - algebraMap k M 2 * algebraMap k M I_k * algebraMap k M (c₀ i) * E_x i - 1 = 0
      rw [map_mul] at h1; linear_combination h1
    have h0 : q_xL i = 0 := by dsimp only [q_xL]; rw [derivation_eq_zero_of_isAlgebraic_base D_L halg_k, zero_div]
    dsimp only; rw [h0, map_zero]
  · intro i j hij
    let ellF : F := algebraMap k F (c₀ (rep j)) + ∑ l : Fin r, algebraMap k F (a (rep j) l) * uF l
    have hDF_ell : D_F ellF = algebraMap k F (∑ l : Fin r, a (rep j) l * v l) := by
      dsimp only [ellF]; rw [map_add, D_F.map_algebraMap, zero_add, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [← Algebra.smul_def, D_F.map_smul, hDF_u, Algebra.smul_def, map_mul]
    have hval_ell : L_alg.val (algebraMap F L_alg ellF) =
        algebraMap k M (c₀ (rep j)) + ∑ l : Fin r, algebraMap k M (a (rep j) l) * u l := by
      change algebraMap F M ellF = _
      simp only [ellF, map_add, map_sum, map_mul, hF_k, hF_u]
    have hsinL : ExL (rep j) - (ExL (rep j))⁻¹ =
        algebraMap k L_alg (2 * I_k) * algebraMap F L_alg ellF := by
      apply Subtype.ext
      change E_x (rep j) - (E_x (rep j))⁻¹ =
        L_alg.val (algebraMap k L_alg (2 * I_k)) * L_alg.val (algebraMap F L_alg ellF)
      rw [hval_k, hval_ell]; exact hsin (rep j)
    have hcosL : ExL (rep j) + (ExL (rep j))⁻¹ =
        algebraMap k L_alg 2 * (CL (rep j) / algebraMap k L_alg (K_val (rep j))) := by
      apply Subtype.ext
      change E_x (rep j) + (E_x (rep j))⁻¹ =
        L_alg.val (algebraMap k L_alg 2) * (C (rep j) / L_alg.val (algebraMap k L_alg (K_val (rep j))))
      rw [hval_k, hval_k]; exact hcos (rep j)
    have hder := congrArg D_L hsinL
    have hinv_der : D_L ((ExL (rep j))⁻¹) = -(D_L (ExL (rep j)) / (ExL (rep j)) ^ 2) := by
      rw [← one_div, derivation_div D_L 1 (hExL_ne (rep j)), D_L.map_one_eq_zero]; ring
    rw [map_sub, hinv_der, ← Algebra.smul_def, D_L.map_smul, hDL_F, hDF_ell] at hder
    have hlhs : D_L (ExL (rep j)) - -(D_L (ExL (rep j)) / (ExL (rep j)) ^ 2) =
        (ExL (rep j) + (ExL (rep j))⁻¹) * (D_L (ExL (rep j)) / ExL (rep j)) := by
      field_simp [hExL_ne (rep j)]; ring
    rw [hlhs, hcosL] at hder
    have hKiL : algebraMap k L_alg (K_val (rep j)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap k L_alg).injective).mpr (hK (rep j))
    have hCL_ne : CL (rep j) ≠ 0 := fun h0 => hC_rep_ne j (congrArg Subtype.val h0)
    have hrepL : q_xL (rep j) =
        algebraMap k L_alg (K_val (rep j) * ∑ l : Fin r, a (rep j) l * v l) * (CL (rep j))⁻¹ := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply k F L_alg, map_mul, map_ofNat] at hder
      have hdiv2 : CL (rep j) / algebraMap k L_alg (K_val (rep j)) * (D_L (ExL (rep j)) / ExL (rep j)) =
          algebraMap k L_alg I_k * algebraMap k L_alg (∑ l : Fin r, a (rep j) l * v l) := by
        have hmul2 : (2 : L_alg) * (CL (rep j) / algebraMap k L_alg (K_val (rep j)) *
            (D_L (ExL (rep j)) / ExL (rep j)) -
            algebraMap k L_alg I_k * algebraMap k L_alg (∑ l : Fin r, a (rep j) l * v l)) = 0 := by
          linear_combination hder
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_left two_ne_zero)
      dsimp only [q_xL]; rw [map_mul]
      field_simp [hIkL, hKiL, hCL_ne, hExL_ne (rep j)] at hdiv2 ⊢
      linear_combination hdiv2
    obtain ⟨_, σ, hσ, hEx_eq⟩ := hgrp_Ex i j hij
    have hExL_eq : ExL i = algebraMap k L_alg σ * (ExL (rep j)) ^ (ε i) := by
      apply Subtype.ext
      change E_x i = L_alg.val (algebraMap k L_alg σ * (ExL (rep j)) ^ (ε i))
      rw [map_mul, hval_k, map_zpow₀]; exact hEx_eq
    have hσL : algebraMap k L_alg σ ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap k L_alg).injective).mpr hσ
    have hratio : q_xL i = (ε i : L_alg) * q_xL (rep j) := by
      dsimp only [q_xL]
      rw [hExL_eq, show D_L (algebraMap k L_alg σ * (ExL (rep j)) ^ (ε i)) =
          algebraMap k L_alg σ * D_L ((ExL (rep j)) ^ (ε i)) by
        rw [← Algebra.smul_def, D_L.map_smul, Algebra.smul_def]]
      rw [mul_left_comm (algebraMap k L_alg I_k), mul_div_mul_left _ _ hσL,
        derivation_zpow D_L (hExL_ne (rep j)) (ε i)]
      have hpow : (ExL (rep j)) ^ (ε i - 1) * ExL (rep j) = (ExL (rep j)) ^ (ε i) := by
        rw [← zpow_add_one₀ (hExL_ne (rep j)), sub_add_cancel]
      have hne1 : (ExL (rep j)) ^ (ε i) ≠ 0 := zpow_ne_zero (ε i) (hExL_ne (rep j))
      field_simp [hne1, hIkL, hExL_ne (rep j)]
      linear_combination (ε i : L_alg) * D_L (ExL (rep j)) * hpow
    have hval := congrArg L_alg.val (hratio.trans (by rw [hrepL]))
    rw [map_mul, map_intCast, map_mul, hval_k, map_inv₀] at hval
    change L_alg.val (q_xL i) = _; rw [hval]
    change (ε i : M) * (algebraMap k M (K_val (rep j) * ∑ l : Fin r, a (rep j) l * v l) *
      (C (rep j))⁻¹) = _
    rw [map_mul, map_mul, map_mul, map_intCast]; ring

/-- **Signed Indicator Membership (`R08` L71)**: Every active group's signed indicator `e_{j₀}`
lies in the rational column space `W_0 = im_ℚ P`. -/
theorem signedIndicator_mem_range_P
    {k M : Type*} [Field k] [Field M] [CharZero k] [Algebra k M]
    {I_k : k} (hI : I_k ^ 2 = -1)
    {N r g : ℕ} {u : Fin r → M} (hu : AlgebraicIndependent k u)
    (P : Fin N → Fin r → ℤ) (K_val : Fin N → k) (hK : ∀ i, K_val i ≠ 0)
    (c₀ : Fin N → k) (a : Fin N → Fin r → k) (C : Fin N → M)
    (E_x : Fin N → M) (hEx_ne : ∀ i, E_x i ≠ 0)
    (E_u : Fin r → M) (hEu_ne : ∀ l, E_u l ≠ 0)
    (hEu_alg : ∀ l, IsAlgebraic (IntermediateField.adjoin k (Set.range u)) (E_u l))
    (E_x0 : Fin N → k) (hEx0_ne : ∀ i, E_x0 i ≠ 0)
    (hEx_monom : ∀ i, E_x i = algebraMap k M (E_x0 i) * ∏ l : Fin r, (E_u l) ^ (P i l))
    (hsin : ∀ i, E_x i - (E_x i)⁻¹ =
      algebraMap k M (2 * I_k) *
        (algebraMap k M (c₀ i) + ∑ l : Fin r, algebraMap k M (a i l) * u l))
    (hcos : ∀ i, E_x i + (E_x i)⁻¹ = algebraMap k M 2 * (C i / algebraMap k M (K_val i)))
    (rep : Fin g → Fin N) (grp : Fin N → Option (Fin g)) (ε : Fin N → ℤ)
    (hgrp_none : ∀ i, grp i = none ↔ a i = 0)
    (hrep_grp : ∀ j, grp (rep j) = some j)
    (hrep_dist : ∀ j₁ j₂, j₁ ≠ j₂ →
      (c₀ (rep j₁), a (rep j₁)) ≠ (c₀ (rep j₂), a (rep j₂)) ∧
      (c₀ (rep j₁), a (rep j₁)) ≠ (-c₀ (rep j₂), -a (rep j₂)))
    (hgrp_Ex : ∀ i j, grp i = some j →
      (ε i = 1 ∨ ε i = -1) ∧ ∃ σ : k, σ ≠ 0 ∧ E_x i = algebraMap k M σ * (E_x (rep j)) ^ (ε i)) :
    ∀ j₀ : Fin g, ∃ y : Fin r → ℚ, ∀ i : Fin N,
      ((if grp i = some j₀ then ε i else 0 : ℤ) : ℚ) = ∑ l : Fin r, (P i l : ℚ) * y l := by
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have hIk_ne : I_k ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hI; norm_num at hI
  let F := IntermediateField.adjoin k (Set.range u)
  have ha_rep : ∀ j : Fin g, a (rep j) ≠ 0 := fun j h0 => by
    have hnone := (hgrp_none (rep j)).mpr h0; rw [hrep_grp j] at hnone; cases hnone
  have hC_sq : ∀ i : Fin N, (C i) ^ 2 = (algebraMap k M (K_val i)) ^ 2 *
      (1 - (algebraMap k M (c₀ i) + ∑ l : Fin r, algebraMap k M (a i l) * u l) ^ 2) := fun i => by
    have hKi : algebraMap k M (K_val i) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap k M).injective).mpr (hK i)
    have hid : (E_x i + (E_x i)⁻¹) ^ 2 - (E_x i - (E_x i)⁻¹) ^ 2 = 4 := by
      have hmul : E_x i * (E_x i)⁻¹ = 1 := mul_inv_cancel₀ (hEx_ne i)
      linear_combination 4 * hmul
    rw [hcos i, hsin i] at hid
    have hI_M : (algebraMap k M I_k) ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
    have h2 : (algebraMap k M (2 * I_k)) ^ 2 = -4 := by
      rw [map_mul, mul_pow, hI_M, map_ofNat]; ring
    rw [mul_pow, mul_pow, h2, map_ofNat] at hid
    have h4 : (4 : M) * ((C i / algebraMap k M (K_val i)) ^ 2 +
        (algebraMap k M (c₀ i) + ∑ l : Fin r, algebraMap k M (a i l) * u l) ^ 2 - 1) = 0 := by linear_combination hid
    have hunit := (mul_eq_zero.mp h4).resolve_left (by norm_num : (4 : M) ≠ 0)
    rw [div_pow] at hunit; field_simp [hKi] at hunit; linear_combination hunit
  have hC_rep_ne : ∀ j : Fin g, C (rep j) ≠ 0 := fun j h0 => by
    have hsq := hC_sq (rep j); rw [h0, zero_pow two_ne_zero] at hsq
    have hKi : algebraMap k M (K_val (rep j)) ≠ 0 := (map_ne_zero_iff _ (algebraMap k M).injective).mpr (hK (rep j))
    have h1 := (mul_eq_zero.mp hsq.symm).resolve_left (pow_ne_zero 2 hKi)
    exact (not_isSquare_affine_in_adjoin hu).1 (c₀ (rep j)) (a (rep j)) (ha_rep j) ⟨0, by apply Subtype.ext; simp [h1]⟩
  obtain ⟨v, hv⟩ := exists_direction_nonzero (fun j => a (rep j)) ha_rep
  obtain ⟨q_u, q_x, hqx_monom, hqx_inact, hqx_act⟩ :=
    directional_logDeriv_eval hIk_ne hu P K_val hK c₀ a C hC_sq E_x hEx_ne E_u hEu_ne hEu_alg
      E_x0 hEx0_ne hEx_monom hsin hcos rep grp ε hgrp_none hC_rep_ne hgrp_Ex v
  have hli := linearIndependent_inv_affine_roots hu (fun j => c₀ (rep j)) (fun j => a (rep j))
    (fun j => K_val (rep j)) (fun j => C (rep j)) (fun j => hK (rep j)) ha_rep hrep_dist (fun j => hC_sq (rep j))
  intro j₀
  refine rat_colSpan_of_field_colSpan (k := k) P (fun i => if grp i = some j₀ then ε i else 0) ?_
  refine mem_colSpan_of_forall_orthog (fun i l => (P i l : k))
    (fun i => ((if grp i = some j₀ then ε i else 0 : ℤ) : k)) fun lam hlam => ?_
  have hsum_zero : ∑ i : Fin N, algebraMap k M (lam i) * q_x i = 0 := by
    simp_rw [hqx_monom, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hcol : (∑ i : Fin N, algebraMap k M (lam i) * (algebraMap k M (P i l : k) * q_u l)) =
        algebraMap k M (∑ i : Fin N, lam i * (P i l : k)) * q_u l := by
      rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    rw [hcol, hlam l, map_zero, zero_mul]
  let coeff_grp (j : Fin g) : k :=
    (∑ i : Fin N, lam i * ((if grp i = some j then ε i else 0 : ℤ) : k)) *
      (K_val (rep j) * ∑ l : Fin r, a (rep j) l * v l)
  have hgroup : ∑ j : Fin g, (algebraMap k F (coeff_grp j)) • (C (rep j))⁻¹ = 0 := by
    rw [← hsum_zero]
    have hsplit : ∀ i : Fin N, algebraMap k M (lam i) * q_x i =
        ∑ j : Fin g, algebraMap k M (lam i * ((if grp i = some j then ε i else 0 : ℤ) : k) *
          (K_val (rep j) * ∑ l : Fin r, a (rep j) l * v l)) * (C (rep j))⁻¹ := fun i => by
      cases hgi : grp i with
      | none => rw [hqx_inact i hgi, mul_zero]; exact (Finset.sum_eq_zero fun j _ => by simp).symm
      | some j =>
        rw [hqx_act i j hgi, Finset.sum_eq_single j]
        · simp only [↓reduceIte, map_mul]; ring
        · intro j' _ hj'; simp [hj'.symm]
        · intro h; exact False.elim (h (Finset.mem_univ j))
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply k F M]
    simp only [coeff_grp, Finset.sum_mul, map_sum]
  have hcoeff0 := Fintype.linearIndependent_iff.mp hli (fun j => algebraMap k F (coeff_grp j)) hgroup j₀
  have hcoeff_k : coeff_grp j₀ = 0 := (algebraMap k F).injective (hcoeff0.trans (map_zero _).symm)
  exact (mul_eq_zero.mp hcoeff_k).resolve_right (mul_ne_zero (hK (rep j₀)) (hv j₀))

end SignedIndicatorMembership

/-! ### 2. Discrete cyclic-block Laplacian: even shifts, eq. (3), and zero inactive rows -/

section DiscreteLaplacian

/-- Discrete second difference `(Δ v)_i = v_{next i} + v_{prev i} - 2 v_i` on cyclic blocks. -/
def cyclicLap {R : Type*} [Ring R] {N : ℕ} (next : Equiv.Perm (Fin N)) (v : Fin N → R) :
    Fin N → R :=
  fun i => v (next i) + v (next.symm i) - 2 * v i

/-- Summation by parts (`R08` L81): `∑ a_i (Δ a)_i = - ∑ (a_{next i} - a_i)²`. -/
lemma sum_mul_cyclicLap {R : Type*} [CommRing R] {N : ℕ} (next : Equiv.Perm (Fin N)) (a : Fin N → R) :
    ∑ i : Fin N, a i * cyclicLap next a i = - ∑ i : Fin N, (a (next i) - a i) ^ 2 := by
  have hsq : ∑ i : Fin N, (a (next i)) ^ 2 = ∑ i : Fin N, (a i) ^ 2 := Equiv.sum_comp next fun i => (a i) ^ 2
  have hcross : ∑ i : Fin N, a i * a (next.symm i) = ∑ i : Fin N, a (next i) * a i := by
    simpa [Equiv.symm_apply_apply] using (Equiv.sum_comp next fun i => a i * a (next.symm i)).symm
  have hexp1 : ∑ i : Fin N, a i * cyclicLap next a i =
      (∑ i : Fin N, a i * a (next i)) + (∑ i : Fin N, a i * a (next.symm i)) - 2 * ∑ i : Fin N, (a i) ^ 2 := by
    have ht : ∀ i, a i * cyclicLap next a i = a i * a (next i) + a i * a (next.symm i) - 2 * (a i) ^ 2 :=
      fun i => by dsimp only [cyclicLap]; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp2 : ∑ i : Fin N, (a (next i) - a i) ^ 2 =
      (∑ i : Fin N, (a (next i)) ^ 2) - 2 * (∑ i : Fin N, a (next i) * a i) + ∑ i : Fin N, (a i) ^ 2 := by
    have ht : ∀ i, (a (next i) - a i) ^ 2 = (a (next i)) ^ 2 - 2 * (a (next i) * a i) + (a i) ^ 2 := fun i => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcomm : ∑ i : Fin N, a i * a (next i) = ∑ i : Fin N, a (next i) * a i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hexp1, hexp2, hsq, hcross, hcomm]; ring

lemma eq_next_of_mul_cyclicLap_eq_zero {N : ℕ} (next : Equiv.Perm (Fin N)) (a : Fin N → ℚ)
    (h0 : ∀ i : Fin N, a i * cyclicLap next a i = 0) : ∀ i : Fin N, a (next i) = a i := by
  have hsum0 : ∑ i : Fin N, (a (next i) - a i) ^ 2 = 0 := by
    have h := sum_mul_cyclicLap next a; simp only [h0, Finset.sum_const_zero] at h; linarith
  intro i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (a (next j) - a j))).mp hsum0 i (Finset.mem_univ i)))

lemma signedIndicator_lap_nonpos_and_neg {N : ℕ} (next : Equiv.Perm (Fin N)) (e : Fin N → ℚ)
    (he_vals : ∀ i, e i = 0 ∨ e i = 1 ∨ e i = -1) (hnonconst : ∃ i, e (next i) ≠ e i) :
    (∀ i : Fin N, e i * cyclicLap next e i ≤ 0) ∧
    (∃ i : Fin N, e i ≠ 0 ∧ e i * cyclicLap next e i < 0) := by
  have hle : ∀ i : Fin N, e i * cyclicLap next e i ≤ 0 := fun i => by
    have hbd : ∀ j, e j ≤ 1 ∧ -1 ≤ e j := fun j => by rcases he_vals j with h | h | h <;> rw [h] <;> norm_num
    rcases he_vals i with hi | hi | hi
    · rw [hi, zero_mul]
    · simp only [cyclicLap, hi, one_mul, mul_one]; linarith [(hbd (next i)).1, (hbd (next.symm i)).1]
    · simp only [cyclicLap, hi]; linarith [(hbd (next i)).2, (hbd (next.symm i)).2]
  refine ⟨hle, ?_⟩
  by_contra hall; push Not at hall
  obtain ⟨i, hi⟩ := hnonconst
  exact hi (eq_next_of_mul_cyclicLap_eq_zero next e (fun j => if hj : e j = 0 then by rw [hj, zero_mul]
    else le_antisymm (hle j) (hall j hj)) i)

/-- **Even Shifts & Eq. `(3)` (`R08` L73–80)**. -/
theorem even_shifts_and_eq3 {N : ℕ} (next : Equiv.Perm (Fin N))
    (K : Fin N → ℝ) (hK : ∀ i, 0 < K i)
    (S : Finset (Fin N)) (j : Fin N)
    (ε : Fin N → ℚ) (hε_S : ∀ i ∈ S, ε i = 1 ∨ ε i = -1) (hε_j : ε j = 1)
    (hε_off : ∀ i, i ∉ S → ε i = 0) (hnonconst : ∃ i, ε (next i) ≠ ε i)
    (s : Fin N → ℤ) (hs : ∀ i ∈ S, s i = 1 ∨ s i = -1)
    (V : Set (Fin N → ℚ)) (hΔe_V : cyclicLap next ε ∈ V)
    (hprop : ∀ z ∈ V, ∀ i ∈ S,
      ((ε i : ℝ) * (z i : ℝ)) / K i = (s i : ℝ) * ((z j : ℝ) / K j)) :
    (∀ i ∈ S, s i = 1) ∧
    (∀ z ∈ V, ∀ i ∈ S, ((ε i : ℝ) * (z i : ℝ)) / K i = (z j : ℝ) / K j) := by
  have he_vals : ∀ i, ε i = 0 ∨ ε i = 1 ∨ ε i = -1 := fun i =>
    if hi : i ∈ S then Or.inr (hε_S i hi) else Or.inl (hε_off i hi)
  obtain ⟨hle, ⟨i₀, hi₀_ne, hi₀_lt⟩⟩ := signedIndicator_lap_nonpos_and_neg next ε he_vals hnonconst
  have hi₀S : i₀ ∈ S := by by_contra hnot; exact hi₀_ne (hε_off i₀ hnot)
  set z₀ := cyclicLap next ε
  have hz₀_j_le : (z₀ j : ℝ) ≤ 0 := by
    have h1 := hle j; rw [hε_j, one_mul] at h1; exact_mod_cast h1
  have hz₀_j_ne : (z₀ j : ℝ) ≠ 0 := fun h0 => by
    have hp := hprop z₀ hΔe_V i₀ hi₀S; rw [h0, zero_div, mul_zero] at hp
    have hnum0 : (ε i₀ : ℝ) * (z₀ i₀ : ℝ) = 0 := (div_eq_zero_iff.mp hp).resolve_right (hK i₀).ne'
    have hltR : (ε i₀ : ℝ) * (z₀ i₀ : ℝ) < 0 := by exact_mod_cast hi₀_lt
    linarith
  have hz₀_j_lt : (z₀ j : ℝ) < 0 := lt_of_le_of_ne hz₀_j_le hz₀_j_ne
  have hs_one : ∀ i ∈ S, s i = 1 := fun i hi => by
    rcases hs i hi with h1 | hm1
    · exact h1
    · exfalso
      have hp := hprop z₀ hΔe_V i hi; rw [hm1, Int.cast_neg, Int.cast_one] at hp
      have hlhs : ((ε i : ℝ) * (z₀ i : ℝ)) / K i ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle i) (hK i).le
      have hneg : (z₀ j : ℝ) / K j < 0 := div_neg_of_neg_of_pos hz₀_j_lt (hK j)
      linarith
  exact ⟨hs_one, fun z hz i hi => by simpa [hs_one i hi] using hprop z hz i hi⟩

/-- **Zero Inactive Rows on Active Blocks (`R08` L81)**. -/
theorem inactive_rows_zero_on_active_block {N r g : ℕ} (next : Equiv.Perm (Fin N))
    (P : Fin N → Fin r → ℚ) (rep : Fin g → Fin N) (grp : Fin N → Option (Fin g)) (ε : Fin N → ℚ)
    (hactive_row : ∀ i j, grp i = some j → ∀ l, P i l = ε i * P (rep j) l)
    (hinactive_lap : ∀ i, grp i = none → ∀ l, cyclicLap next (fun k => P k l) i = 0)
    (he_mem : ∀ j₀ : Fin g, ∃ y : Fin r → ℚ, ∀ i : Fin N,
      (if grp i = some j₀ then ε i else 0) = ∑ l : Fin r, P i l * y l)
    {i_act i_inact : Fin N} (h_act : grp i_act ≠ none) (h_inact : grp i_inact = none)
    (h_same_orbit : ∃ m : ℕ, next^[m] i_act = i_inact) :
    ∀ l : Fin r, P i_inact l = 0 := by
  intro l₀; choose y_g hy_g using he_mem
  let a : Fin N → ℚ := fun i =>
    P i l₀ - ∑ j : Fin g, P (rep j) l₀ * (if grp i = some j then ε i else 0)
  have ha_active : ∀ i : Fin N, grp i ≠ none → a i = 0 := fun i hi => by
    cases hgi : grp i with
    | none => exact False.elim (hi hgi)
    | some j =>
      dsimp only [a]; rw [Finset.sum_eq_single j]
      · simp only [hgi, ↓reduceIte, hactive_row i j hgi l₀]; ring
      · intro j' _ hj'; simp [hgi, hj'.symm]
      · intro h; exact False.elim (h (Finset.mem_univ j))
  have ha_in_W0 : ∃ c : Fin r → ℚ, ∀ i : Fin N, a i = ∑ l : Fin r, P i l * c l := by
    let c : Fin r → ℚ := fun l => (if l = l₀ then 1 else 0) - ∑ j : Fin g, P (rep j) l₀ * y_g j l
    refine ⟨c, fun i => ?_⟩
    dsimp only [a, c]
    have h1 : (∑ l : Fin r, P i l * (if l = l₀ then 1 else 0)) = P i l₀ := by simp
    have h2 : (∑ l : Fin r, P i l * ∑ j : Fin g, P (rep j) l₀ * y_g j l) =
        ∑ j : Fin g, P (rep j) l₀ * (if grp i = some j then ε i else 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy_g j i, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]
  obtain ⟨c, hc⟩ := ha_in_W0
  have ha_lap_inactive : ∀ i : Fin N, grp i = none → cyclicLap next a i = 0 := fun i hi => by
    have hlin : cyclicLap next a i = ∑ l : Fin r, cyclicLap next (fun k => P k l) i * c l := by
      simp only [cyclicLap, hc]; rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hlin]; exact Finset.sum_eq_zero fun l _ => by rw [hinactive_lap i hi l, zero_mul]
  have ha_const := eq_next_of_mul_cyclicLap_eq_zero next a fun i =>
    if hi : grp i = none then by rw [ha_lap_inactive i hi, mul_zero] else by rw [ha_active i hi, zero_mul]
  obtain ⟨m, hm⟩ := h_same_orbit
  have ha_iter : ∀ k : ℕ, a (next^[k] i_act) = a i_act := fun k => by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ha_const, ih]
  simpa [a, h_inact] using (show a i_inact = 0 by rw [← hm, ha_iter m, ha_active i_act h_act])

end DiscreteLaplacian

end SmallParameterStandardMap.Rigidity.R08
