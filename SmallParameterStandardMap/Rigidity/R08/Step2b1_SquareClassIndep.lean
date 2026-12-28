module

public import SmallParameterStandardMap.Rigidity.R08.Step2a_LaurentQuadratics
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic

@[expose] public section

/-!
# Track 5 (`R08`, Stage 2b1, `≤ 600` lines): Square-Class Independence, Galois Averaging & `e_g ∈ W_0`

1. Univariate specialization + `Polynomial.rootMultiplicity` proof (`R08` L69) that for
   nonconstant affine forms `ℓ, ℓ₁, ℓ₂` (`ℓ₁ ≠ ± ℓ₂`) in algebraically independent variables `u`,
   neither `1 - ℓ²` nor `(1 - ℓ₁²)(1 - ℓ₂²)` is a square in `k(u)`.
2. Galois sign-character averaging (`R08` L69): square roots of pairwise non-equivalent
   non-squares over `F` (`CharZero F`) have linearly independent reciprocals over `F`.
3. Signed group indicator membership `e_g ∈ W_0 = im P` (`R08` L71) via directional
   étale derivations on the phase exponentials.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField MvPolynomial Polynomial
open scoped BigOperators Polynomial

/-! ### 1. Non-squareness of `1 - ℓ²` and `(1 - ℓ₁²)(1 - ℓ₂²)` in `k(u)` -/

section AffineSquareClasses

variable {k : Type*} [Field k]

/-- Specialization `X j₀ ↦ T`, `X l ↦ C (v l)` (`l ≠ j₀`) from `k[X_0, ..., X_{r-1}]` to `k[T]`. -/
private def specOneVar {r : ℕ} (j₀ : Fin r) (v : Fin r → k) :
    MvPolynomial (Fin r) k →ₐ[k] k[X] :=
  MvPolynomial.aeval fun l => if l = j₀ then Polynomial.X else Polynomial.C (v l)

private lemma specOneVar_eval {r : ℕ} (j₀ : Fin r) (v : Fin r → k)
    (P : MvPolynomial (Fin r) k) (t : k) :
    (specOneVar j₀ v P).eval t = MvPolynomial.eval (Function.update v j₀ t) P := by
  have h1 : (Polynomial.aeval t).comp (specOneVar j₀ v) =
      MvPolynomial.aeval (Function.update v j₀ t) := by
    apply MvPolynomial.algHom_ext; intro l
    by_cases hl : l = j₀
    · subst hl; simp [specOneVar]
    · simp [specOneVar, hl]
  simpa [Polynomial.aeval_def] using AlgHom.congr_fun h1 P

def affineMvPoly {r : ℕ} (c₀ : k) (a : Fin r → k) : MvPolynomial (Fin r) k :=
  MvPolynomial.C c₀ + ∑ l : Fin r, MvPolynomial.C (a l) * MvPolynomial.X l

private lemma specOneVar_affine {r : ℕ} (j₀ : Fin r) (v : Fin r → k) (c₀ : k) (a : Fin r → k) :
    specOneVar j₀ v (affineMvPoly c₀ a) =
      Polynomial.C (a j₀) * Polynomial.X +
        Polynomial.C (c₀ + ∑ l ∈ Finset.univ.erase j₀, a l * v l) := by
  simp only [affineMvPoly, specOneVar, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  simp only [↓reduceIte]
  have herase : (∑ l ∈ Finset.univ.erase j₀,
      Polynomial.C (a l) * (if l = j₀ then Polynomial.X else Polynomial.C (v l))) =
      ∑ l ∈ Finset.univ.erase j₀, Polynomial.C (a l) * Polynomial.C (v l) :=
    Finset.sum_congr rfl fun l hl => by rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
  rw [herase]; ring

variable [CharZero k]

private lemma exists_eval_ne_zero {r : ℕ} {P : MvPolynomial (Fin r) k} (hP : P ≠ 0) :
    ∃ v : Fin r → k, MvPolynomial.eval v P ≠ 0 := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  by_contra hall; push Not at hall
  exact hP (MvPolynomial.funext_iff.mpr fun v => by simpa using hall v)

omit [CharZero k] in
/-- Simple-root parity contradiction: if `p, q, R, P ∈ k[X]` with `q ≠ 0`, `R ≠ 0`, `P ≠ 0`,
`p = C b * (X - C t₀) * (X - C t₁)` (`b ≠ 0`, `t₀ ≠ t₁`), `R.eval t₀ ≠ 0`, then `p * R * q² ≠ P²`. -/
private lemma not_sq_of_simple_root {b t₀ t₁ : k} (hb : b ≠ 0) (ht : t₀ ≠ t₁)
    {R Q P : k[X]} (hR0 : R.eval t₀ ≠ 0) (hQ : Q ≠ 0) :
    (Polynomial.C b * (Polynomial.X - Polynomial.C t₀) * (Polynomial.X - Polynomial.C t₁)) *
      R * Q ^ 2 ≠ P ^ 2 := by
  intro heq
  have hR_ne : R ≠ 0 := fun h0 => hR0 (by simp [h0])
  have hX0 : Polynomial.X - Polynomial.C t₀ ≠ 0 := Polynomial.X_sub_C_ne_zero t₀
  have hX1 : Polynomial.X - Polynomial.C t₁ ≠ 0 := Polynomial.X_sub_C_ne_zero t₁
  have hCb : Polynomial.C b ≠ 0 := Polynomial.C_ne_zero.mpr hb
  have hp_ne : Polynomial.C b * (Polynomial.X - Polynomial.C t₀) * (Polynomial.X - Polynomial.C t₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hCb hX0) hX1
  have hlhs_ne : (Polynomial.C b * (Polynomial.X - Polynomial.C t₀) * (Polynomial.X - Polynomial.C t₁)) *
      R * Q ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hp_ne hR_ne) (pow_ne_zero 2 hQ)
  have hP_ne : P ≠ 0 := fun h0 => hlhs_ne (by rw [heq, h0]; simp)
  have hmult := congrArg (Polynomial.rootMultiplicity t₀) heq
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hp_ne hR_ne) (pow_ne_zero 2 hQ)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp_ne hR_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hCb hX0) hX1),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hCb hX0),
    sq, sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hQ hQ),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hP_ne hP_ne)] at hmult
  have hmCb : Polynomial.rootMultiplicity t₀ (Polynomial.C b) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa using hb)
  have hmX0 : Polynomial.rootMultiplicity t₀ (Polynomial.X - Polynomial.C t₀) = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := t₀)
  have hmX1 : Polynomial.rootMultiplicity t₀ (Polynomial.X - Polynomial.C t₁) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [sub_eq_zero, ht])
  have hmR : Polynomial.rootMultiplicity t₀ R = 0 := Polynomial.rootMultiplicity_eq_zero hR0
  rw [hmCb, hmX0, hmX1, hmR] at hmult
  omega

/-- For a nonconstant affine form `ℓ = c₀ + ∑ a_l X_l` (`a ≠ 0`), `1 - ℓ²` is not a square in
the fraction field of `MvPolynomial (Fin r) k` (`R08` L69). -/
lemma mvPoly_not_sq_one_sub_sq {r : ℕ} {c₀ : k} {a : Fin r → k} (ha : a ≠ 0)
    {P Q : MvPolynomial (Fin r) k} (hQ : Q ≠ 0) :
    (1 - (affineMvPoly c₀ a) ^ 2) * Q ^ 2 ≠ P ^ 2 := by
  intro heq
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, a j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact ha (funext hall)
  obtain ⟨v, hvQ⟩ := exists_eval_ne_zero hQ
  have hQ_spec : specOneVar j₀ v Q ≠ 0 := fun h0 => hvQ (by
    have h1 := congrArg (fun f : k[X] => f.eval (v j₀)) h0
    rw [specOneVar_eval, Function.update_eq_self] at h1; simpa using h1)
  let c_rest : k := c₀ + ∑ l ∈ Finset.univ.erase j₀, a l * v l
  let t₀ : k := (1 - c_rest) / a j₀
  let t₁ : k := (-1 - c_rest) / a j₀
  have ht_ne : t₀ ≠ t₁ := fun h => by
    have h2 : (2 : k) / a j₀ = 0 := by
      have : t₀ - t₁ = 0 := sub_eq_zero.mpr h
      dsimp only [t₀, t₁] at this; linear_combination this
    exact div_ne_zero two_ne_zero hj₀ h2
  have hfac : specOneVar j₀ v (1 - (affineMvPoly c₀ a) ^ 2) =
      Polynomial.C (-(a j₀ ^ 2)) * (Polynomial.X - Polynomial.C t₀) * (Polynomial.X - Polynomial.C t₁) := by
    rw [map_sub, map_one, map_pow, specOneVar_affine]
    have h1 : Polynomial.C (a j₀) * Polynomial.X + Polynomial.C c_rest - 1 =
        Polynomial.C (a j₀) * (Polynomial.X - Polynomial.C t₀) := by
      simp only [t₀, mul_sub, ← map_mul, mul_div_cancel₀ _ hj₀, map_sub, map_one]; ring
    have h2 : Polynomial.C (a j₀) * Polynomial.X + Polynomial.C c_rest + 1 =
        Polynomial.C (a j₀) * (Polynomial.X - Polynomial.C t₁) := by
      simp only [t₁, mul_sub, ← map_mul, mul_div_cancel₀ _ hj₀, map_sub, map_neg, map_one]; ring
    calc (1 : k[X]) - (Polynomial.C (a j₀) * Polynomial.X + Polynomial.C c_rest) ^ 2
        = -((Polynomial.C (a j₀) * Polynomial.X + Polynomial.C c_rest - 1) *
            (Polynomial.C (a j₀) * Polynomial.X + Polynomial.C c_rest + 1)) := by ring
      _ = -(Polynomial.C (a j₀) * (Polynomial.X - Polynomial.C t₀) *
            (Polynomial.C (a j₀) * (Polynomial.X - Polynomial.C t₁))) := by rw [h1, h2]
      _ = Polynomial.C (-(a j₀ ^ 2)) * (Polynomial.X - Polynomial.C t₀) *
            (Polynomial.X - Polynomial.C t₁) := by
          simp only [map_neg, map_pow]; ring
  have hspec := congrArg (specOneVar j₀ v) heq
  rw [map_mul, map_pow, map_pow, hfac] at hspec
  have hspec' : (Polynomial.C (-(a j₀ ^ 2)) * (Polynomial.X - Polynomial.C t₀) *
      (Polynomial.X - Polynomial.C t₁)) * 1 * (specOneVar j₀ v Q) ^ 2 = (specOneVar j₀ v P) ^ 2 := by
    simpa only [mul_one] using hspec
  exact not_sq_of_simple_root (neg_ne_zero.mpr (pow_ne_zero 2 hj₀)) ht_ne
    (by simp : (1 : k[X]).eval t₀ ≠ 0) hQ_spec hspec'

/-- For two nonconstant affine forms `ℓ₁, ℓ₂` with `ℓ₁ ≠ ± ℓ₂`, `(1 - ℓ₁²)(1 - ℓ₂²)` is not a
square in the fraction field of `MvPolynomial (Fin r) k` (`R08` L69). -/
lemma mvPoly_not_sq_prod_one_sub_sq {r : ℕ} {c₁ c₂ : k} {a₁ a₂ : Fin r → k}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hne_pos : (c₁, a₁) ≠ (c₂, a₂)) (hne_neg : (c₁, a₁) ≠ (-c₂, -a₂))
    {P Q : MvPolynomial (Fin r) k} (hQ : Q ≠ 0) :
    (1 - (affineMvPoly c₁ a₁) ^ 2) * (1 - (affineMvPoly c₂ a₂) ^ 2) * Q ^ 2 ≠ P ^ 2 := by
  intro heq
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, a₁ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact ha₁ (funext hall)
  -- Express `ℓ₂` evaluated on `{ℓ₁ = s}` (`s = ±1`) as an affine polynomial in all variables (independent of `X j₀`)
  let subPoly (s : k) : MvPolynomial (Fin r) k :=
    MvPolynomial.C (c₂ + a₂ j₀ * ((s - c₁) / a₁ j₀)) +
      ∑ l ∈ Finset.univ.erase j₀,
        MvPolynomial.C (a₂ l - a₂ j₀ * (a₁ l / a₁ j₀)) * MvPolynomial.X l
  have hsub_eval : ∀ (s : k) (v : Fin r → k),
      let c_rest := c₁ + ∑ l ∈ Finset.univ.erase j₀, a₁ l * v l
      (specOneVar j₀ v (affineMvPoly c₂ a₂)).eval ((s - c_rest) / a₁ j₀) =
        MvPolynomial.eval v (subPoly s) := fun s v => by
    dsimp only
    rw [specOneVar_affine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_C]
    simp only [subPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hsum : (∑ l ∈ Finset.univ.erase j₀, (a₂ l - a₂ j₀ * (a₁ l / a₁ j₀)) * v l) =
        (∑ l ∈ Finset.univ.erase j₀, a₂ l * v l) -
          a₂ j₀ * ((∑ l ∈ Finset.univ.erase j₀, a₁ l * v l) / a₁ j₀) := by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [div_eq_mul_inv]; ring
    rw [hsum]; field_simp [hj₀]; ring
  -- At least one of `1 - (subPoly 1)^2` or `1 - (subPoly (-1))^2` is nonzero
  have hnz_sign : ∃ s : k, (s = 1 ∨ s = -1) ∧ 1 - (subPoly s) ^ 2 ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := hall 1 (Or.inl rfl)
    have hm1 := hall (-1) (Or.inr rfl)
    have hconst : ∀ (s : k), 1 - (subPoly s) ^ 2 = 0 →
        (∀ l ∈ Finset.univ.erase j₀, a₂ l - a₂ j₀ * (a₁ l / a₁ j₀) = 0) ∧
        (c₂ + a₂ j₀ * ((s - c₁) / a₁ j₀) = 1 ∨ c₂ + a₂ j₀ * ((s - c₁) / a₁ j₀) = -1) := by
      intro s hs0
      have hfac : (1 - subPoly s) * (1 + subPoly s) = 0 := by linear_combination hs0
      rcases mul_eq_zero.mp hfac with hp | hm
      · have hseq : subPoly s = 1 := sub_eq_zero.mp hp |>.symm
        refine ⟨fun l hl => ?_, Or.inl ?_⟩
        · have h0 := congrArg (MvPolynomial.eval (Pi.single l (1 : k))) hseq
          have h00 := congrArg (MvPolynomial.eval (0 : Fin r → k)) hseq
          simp only [subPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            map_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0 h00
          have hsingle : (∑ m ∈ Finset.univ.erase j₀,
              (a₂ m - a₂ j₀ * (a₁ m / a₁ j₀)) * (Pi.single l (1 : k) : Fin r → k) m) =
              a₂ l - a₂ j₀ * (a₁ l / a₁ j₀) := by
            rw [Finset.sum_eq_single l]
            · simp
            · intro m _ hml; simp [Pi.single_eq_of_ne hml]
            · intro hnot; exact False.elim (hnot hl)
          rw [hsingle, h00] at h0; linear_combination h0
        · have h00 := congrArg (MvPolynomial.eval (0 : Fin r → k)) hseq
          simpa [subPoly] using h00
      · have hseq : subPoly s = -1 := eq_neg_of_add_eq_zero_right hm
        refine ⟨fun l hl => ?_, Or.inr ?_⟩
        · have h0 := congrArg (MvPolynomial.eval (Pi.single l (1 : k))) hseq
          have h00 := congrArg (MvPolynomial.eval (0 : Fin r → k)) hseq
          simp only [subPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            map_neg, map_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0 h00
          have hsingle : (∑ m ∈ Finset.univ.erase j₀,
              (a₂ m - a₂ j₀ * (a₁ m / a₁ j₀)) * (Pi.single l (1 : k) : Fin r → k) m) =
              a₂ l - a₂ j₀ * (a₁ l / a₁ j₀) := by
            rw [Finset.sum_eq_single l]
            · simp
            · intro m _ hml; simp [Pi.single_eq_of_ne hml]
            · intro hnot; exact False.elim (hnot hl)
          rw [hsingle, h00] at h0; linear_combination h0
        · have h00 := congrArg (MvPolynomial.eval (0 : Fin r → k)) hseq
          simpa [subPoly] using h00
    obtain ⟨hlin, hval1⟩ := hconst 1 h1
    obtain ⟨_, hvalm1⟩ := hconst (-1) hm1
    have hcol : ∀ l : Fin r, a₂ l = (a₂ j₀ / a₁ j₀) * a₁ l := fun l => by
      by_cases hlj : l = j₀
      · subst hlj; field_simp [hj₀]
      · have h0 := hlin l (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩)
        linear_combination h0
    rcases hval1 with hp1 | hm1' <;> rcases hvalm1 with hp2 | hm2
    · have hratio0 : a₂ j₀ / a₁ j₀ = 0 := by
        have hdiff : a₂ j₀ * ((1 - c₁) / a₁ j₀) - a₂ j₀ * ((-1 - c₁) / a₁ j₀) = 0 := by
          linear_combination hp1 - hp2
        have h2 : (2 : k) * (a₂ j₀ / a₁ j₀) = 0 := by
          field_simp [hj₀] at hdiff ⊢; linear_combination hdiff
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      exact ha₂ (funext fun l => by rw [hcol l, hratio0, zero_mul]; rfl)
    · have hratio1 : a₂ j₀ / a₁ j₀ = 1 := by
        have hdiff : a₂ j₀ * ((1 - c₁) / a₁ j₀) - a₂ j₀ * ((-1 - c₁) / a₁ j₀) = 2 := by
          linear_combination hp1 - hm2
        field_simp [hj₀] at hdiff ⊢; linear_combination hdiff / 2
      have ha_eq : a₁ = a₂ := funext fun l => by rw [hcol l, hratio1, one_mul]
      have hc_eq : c₁ = c₂ := by
        have hsum : 2 * c₂ + a₂ j₀ * ((-2 * c₁) / a₁ j₀) = 0 := by linear_combination hp1 + hm2
        have ha2j : a₂ j₀ = a₁ j₀ := by rw [ha_eq]
        rw [ha2j] at hsum; field_simp [hj₀] at hsum; linear_combination -hsum / 2
      exact hne_pos (Prod.ext hc_eq ha_eq)
    · have hratiom1 : a₂ j₀ / a₁ j₀ = -1 := by
        have hdiff : a₂ j₀ * ((1 - c₁) / a₁ j₀) - a₂ j₀ * ((-1 - c₁) / a₁ j₀) = -2 := by
          linear_combination hm1' - hp2
        field_simp [hj₀] at hdiff ⊢; linear_combination hdiff / 2
      have ha_eq : a₁ = -a₂ := funext fun l => by
        change a₁ l = -(a₂ l); rw [hcol l, hratiom1]; ring
      have hc_eq : c₁ = -c₂ := by
        have hsum : 2 * c₂ + a₂ j₀ * ((-2 * c₁) / a₁ j₀) = 0 := by linear_combination hm1' + hp2
        have ha2j : a₂ j₀ = -a₁ j₀ := by
          have := congrFun ha_eq j₀; change a₁ j₀ = -(a₂ j₀) at this; linear_combination this
        rw [ha2j] at hsum; field_simp [hj₀] at hsum; linear_combination hsum / 2
      exact hne_neg (Prod.ext hc_eq ha_eq)
    · have hratio0 : a₂ j₀ / a₁ j₀ = 0 := by
        have hdiff : a₂ j₀ * ((1 - c₁) / a₁ j₀) - a₂ j₀ * ((-1 - c₁) / a₁ j₀) = 0 := by
          linear_combination hm1' - hm2
        have h2 : (2 : k) * (a₂ j₀ / a₁ j₀) = 0 := by
          field_simp [hj₀] at hdiff ⊢; linear_combination hdiff
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      exact ha₂ (funext fun l => by rw [hcol l, hratio0, zero_mul]; rfl)
  obtain ⟨s, hs_pm, hsub_ne⟩ := hnz_sign
  obtain ⟨v, hv_prod⟩ := exists_eval_ne_zero (mul_ne_zero hQ hsub_ne)
  rw [map_mul] at hv_prod
  have hvQ : MvPolynomial.eval v Q ≠ 0 := left_ne_zero_of_mul hv_prod
  have hvSub : MvPolynomial.eval v (1 - (subPoly s) ^ 2) ≠ 0 := right_ne_zero_of_mul hv_prod
  have hQ_spec : specOneVar j₀ v Q ≠ 0 := fun h0 => hvQ (by
    have h1 := congrArg (fun f : k[X] => f.eval (v j₀)) h0
    rw [specOneVar_eval, Function.update_eq_self] at h1; simpa using h1)
  let c_rest : k := c₁ + ∑ l ∈ Finset.univ.erase j₀, a₁ l * v l
  let t₀ : k := (s - c_rest) / a₁ j₀
  let t₁ : k := (-s - c_rest) / a₁ j₀
  have hs_ne : s ≠ 0 := by rcases hs_pm with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
  have ht_ne : t₀ ≠ t₁ := fun h => by
    have h2 : (2 * s) / a₁ j₀ = 0 := by
      have : t₀ - t₁ = 0 := sub_eq_zero.mpr h
      dsimp only [t₀, t₁] at this; linear_combination this
    exact div_ne_zero (mul_ne_zero two_ne_zero hs_ne) hj₀ h2
  have hfac : specOneVar j₀ v (1 - (affineMvPoly c₁ a₁) ^ 2) =
      Polynomial.C (-(a₁ j₀ ^ 2)) * (Polynomial.X - Polynomial.C t₀) * (Polynomial.X - Polynomial.C t₁) := by
    rw [map_sub, map_one, map_pow, specOneVar_affine]
    have h1 : Polynomial.C (a₁ j₀) * Polynomial.X + Polynomial.C c_rest - Polynomial.C s =
        Polynomial.C (a₁ j₀) * (Polynomial.X - Polynomial.C t₀) := by
      simp only [t₀, mul_sub, ← map_mul, mul_div_cancel₀ _ hj₀, map_sub]; ring
    have h2 : Polynomial.C (a₁ j₀) * Polynomial.X + Polynomial.C c_rest + Polynomial.C s =
        Polynomial.C (a₁ j₀) * (Polynomial.X - Polynomial.C t₁) := by
      simp only [t₁, mul_sub, ← map_mul, mul_div_cancel₀ _ hj₀, map_sub, map_neg]; ring
    calc (1 : k[X]) - (Polynomial.C (a₁ j₀) * Polynomial.X + Polynomial.C c_rest) ^ 2
        = Polynomial.C (s ^ 2) - (Polynomial.C (a₁ j₀) * Polynomial.X + Polynomial.C c_rest) ^ 2 := by
            rw [hs_sq, map_one]
      _ = -((Polynomial.C (a₁ j₀) * Polynomial.X + Polynomial.C c_rest - Polynomial.C s) *
            (Polynomial.C (a₁ j₀) * Polynomial.X + Polynomial.C c_rest + Polynomial.C s)) := by
            rw [map_pow]; ring
      _ = Polynomial.C (-(a₁ j₀ ^ 2)) * (Polynomial.X - Polynomial.C t₀) *
            (Polynomial.X - Polynomial.C t₁) := by
            rw [h1, h2, map_neg, map_pow]; ring
  have hR_eval : (specOneVar j₀ v (1 - (affineMvPoly c₂ a₂) ^ 2)).eval t₀ ≠ 0 := by
    rw [map_sub, map_one, map_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      hsub_eval s v]
    simpa [map_sub, map_one, map_pow] using hvSub
  have hspec := congrArg (specOneVar j₀ v) heq
  rw [map_mul, map_mul, map_pow, map_pow, hfac] at hspec
  exact not_sq_of_simple_root (neg_ne_zero.mpr (pow_ne_zero 2 hj₀)) ht_ne hR_eval hQ_spec hspec

/-- Transporting non-squareness of `1 - ℓ²` and `(1 - ℓ₁²)(1 - ℓ₂²)` to `F = k(u)` when `u` is
algebraically independent over `k` (`R08` L69). -/
theorem not_isSquare_affine_in_adjoin {M : Type*} [Field M] [Algebra k M] {r : ℕ}
    {u : Fin r → M} (hu : AlgebraicIndependent k u) :
    let F := IntermediateField.adjoin k (Set.range u)
    let aff (c₀ : k) (a : Fin r → k) : F :=
      algebraMap k F c₀ + ∑ l : Fin r, algebraMap k F (a l) * ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩
    (∀ c₀ a, a ≠ 0 → ¬ IsSquare (1 - (aff c₀ a) ^ 2)) ∧
    (∀ c₁ c₂ a₁ a₂, a₁ ≠ 0 → a₂ ≠ 0 → (c₁, a₁) ≠ (c₂, a₂) → (c₁, a₁) ≠ (-c₂, -a₂) →
      ¬ IsSquare ((1 - (aff c₁ a₁) ^ 2) * (1 - (aff c₂ a₂) ^ 2))) := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let F := IntermediateField.adjoin k (Set.range u)
  let R₀ := Algebra.adjoin k (Set.range u)
  let e : MvPolynomial (Fin r) k ≃ₐ[k] R₀ := hu.aevalEquiv
  have he_aff : ∀ (c₀ : k) (a : Fin r → k),
      algebraMap R₀ F (e (affineMvPoly c₀ a)) =
        algebraMap k F c₀ + ∑ l : Fin r, algebraMap k F (a l) *
          ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩ := fun c₀ a => by
    apply Subtype.ext
    change MvPolynomial.aeval u (affineMvPoly c₀ a) = _
    simp [affineMvPoly, map_add, map_sum, map_mul]
  have hsq_lift : ∀ (G : MvPolynomial (Fin r) k),
      IsSquare (algebraMap R₀ F (e G)) →
      ∃ P Q : MvPolynomial (Fin r) k, Q ≠ 0 ∧ G * Q ^ 2 = P ^ 2 := fun G ⟨y, hy⟩ => by
    obtain ⟨pR, qR, hq_mem, hy_eq⟩ := IsFractionRing.div_surjective (A := R₀) y
    have hq_ne : qR ≠ 0 := nonZeroDivisors.ne_zero hq_mem
    have hqF_ne : algebraMap R₀ F qR ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R₀ F)).mpr hq_ne
    have hmul : algebraMap R₀ F (e G * qR ^ 2) = algebraMap R₀ F (pR ^ 2) := by
      rw [map_mul, map_pow, map_pow, hy, ← sq, ← hy_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hqF_ne)]
    have hR : e G * qR ^ 2 = pR ^ 2 := IsFractionRing.injective R₀ F hmul
    refine ⟨e.symm pR, e.symm qR, (map_ne_zero_iff e.symm e.symm.injective).mpr hq_ne, ?_⟩
    apply e.injective
    simp only [map_mul, map_pow, AlgEquiv.apply_symm_apply, hR]
  refine ⟨fun c₀ a ha hsq => ?_, fun c₁ c₂ a₁ a₂ ha₁ ha₂ hne1 hne2 hsq => ?_⟩
  · have hG : algebraMap R₀ F (e (1 - (affineMvPoly c₀ a) ^ 2)) =
        1 - (algebraMap k F c₀ + ∑ l : Fin r, algebraMap k F (a l) *
          ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩) ^ 2 := by
      rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow, he_aff]
    obtain ⟨P, Q, hQ, hPQ⟩ := hsq_lift _ (hG.symm ▸ hsq)
    exact mvPoly_not_sq_one_sub_sq ha hQ hPQ
  · have hG : algebraMap R₀ F (e ((1 - (affineMvPoly c₁ a₁) ^ 2) * (1 - (affineMvPoly c₂ a₂) ^ 2))) =
        (1 - (algebraMap k F c₁ + ∑ l : Fin r, algebraMap k F (a₁ l) *
            ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩) ^ 2) *
          (1 - (algebraMap k F c₂ + ∑ l : Fin r, algebraMap k F (a₂ l) *
            ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩) ^ 2) := by
      simp only [map_mul, map_sub, map_one, map_pow, he_aff]
    obtain ⟨P, Q, hQ, hPQ⟩ := hsq_lift _ (hG.symm ▸ hsq)
    exact mvPoly_not_sq_prod_one_sub_sq ha₁ ha₂ hne1 hne2 hQ hPQ

end AffineSquareClasses

/-! ### 2. Galois sign-character linear independence (`R08` L69) -/

section GaloisSignCharacters

/-- **Galois Sign-Character Linear Independence (`R08` L69)**:
Over a field `F` of characteristic zero, if `C_1, ..., C_g ∈ L` satisfy `C_i² = a_i ∈ Fˣ` where
no `a_i` and no product `a_i a_j` (`i ≠ j`) is a square in `F`, then `{C_i⁻¹}` is linearly
independent over `F`. -/
theorem linearIndependent_inv_of_distinct_square_classes
    {F L : Type*} [Field F] [Field L] [CharZero F] [Algebra F L]
    {g : ℕ} (C : Fin g → L) (a : Fin g → F) (ha : ∀ i, a i ≠ 0)
    (hC_sq : ∀ i, (C i) ^ 2 = algebraMap F L (a i))
    (h_nsq2 : ∀ i j, i ≠ j → ¬ IsSquare (a i * a j)) :
    LinearIndependent F (fun i : Fin g => (C i)⁻¹) := by
  classical
  have hC_ne : ∀ i, C i ≠ 0 := fun i h0 => ha i ((algebraMap F L).injective (by
    rw [← hC_sq i, h0, zero_pow two_ne_zero, map_zero]))
  let K := IntermediateField.adjoin F (Set.range C)
  let CK : Fin g → K := fun i => ⟨C i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have hCK_sq : ∀ i, (CK i) ^ 2 = algebraMap F K (a i) := fun i => Subtype.ext (hC_sq i)
  have hCK_ne : ∀ i, CK i ≠ 0 := fun i h0 => hC_ne i (congrArg Subtype.val h0)
  have hC_int : ∀ x ∈ Set.range C, IsIntegral F x := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Polynomial.X ^ 2 - Polynomial.C (a i),
      Polynomial.monic_X_pow_sub_C (a i) two_ne_zero, by simp [hC_sq i]⟩
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hC_int
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsSeparable F K := inferInstance
  -- `K` is the splitting field of `P = ∏ i, (X² - a_i)` over `F`, hence normal and Galois
  let P : F[X] := ∏ i : Fin g, (Polynomial.X ^ 2 - Polynomial.C (a i))
  have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ =>
    Polynomial.monic_X_pow_sub_C (a i) two_ne_zero
  have hP_split : Polynomial.Splits (P.map (algebraMap F K)) := by
    rw [Polynomial.map_prod]
    refine Polynomial.Splits.prod fun i _ => ?_
    have hfac : (Polynomial.X ^ 2 - Polynomial.C (a i)).map (algebraMap F K) =
        (Polynomial.X - Polynomial.C (CK i)) * (Polynomial.X - Polynomial.C (-CK i)) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        ← hCK_sq i, map_neg, map_pow]; ring
    rw [hfac]
    exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
  have hCK_root : ∀ i : Fin g, CK i ∈ P.rootSet K := fun i => by
    rw [Polynomial.mem_rootSet_of_ne hP_mon.ne_zero, Polynomial.aeval_def, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hCK_sq i])
  have hP_adjoin : Algebra.adjoin F (P.rootSet K) = ⊤ := _root_.eq_top_iff.mpr fun x _ => by
    let S_alg := Algebra.adjoin F (P.rootSet K)
    have hinv_S : ∀ z : K, z ∈ S_alg → z⁻¹ ∈ S_alg := fun z hz => by
      by_cases hz0 : z = 0
      · rw [hz0, inv_zero]; exact S_alg.zero_mem
      · have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
        have hmin0 : (minpoly F z).coeff 0 ≠ 0 :=
          minpoly.coeff_zero_ne_zero hint hz0
        have hdiv : minpoly F z = Polynomial.C ((minpoly F z).coeff 0) +
            Polynomial.X * Polynomial.divX (minpoly F z) := by
          conv_lhs => rw [← Polynomial.X_mul_divX_add (minpoly F z)]
          ring
        have heval := congrArg (Polynomial.aeval z) hdiv
        rw [minpoly.aeval F z, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at heval
        have hinv_eq : z⁻¹ = algebraMap F K (-((minpoly F z).coeff 0)⁻¹) *
            Polynomial.aeval z (Polynomial.divX (minpoly F z)) := by
          have hc0 : algebraMap F K ((minpoly F z).coeff 0) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap F K).injective).mpr hmin0
          apply inv_eq_of_mul_eq_one_right
          rw [map_neg, map_inv₀]
          have h1 : z * Polynomial.aeval z (Polynomial.divX (minpoly F z)) =
              -algebraMap F K ((minpoly F z).coeff 0) := by linear_combination -heval
          calc z * (-(algebraMap F K ((minpoly F z).coeff 0))⁻¹ *
                Polynomial.aeval z (Polynomial.divX (minpoly F z)))
              = -(algebraMap F K ((minpoly F z).coeff 0))⁻¹ *
                  (z * Polynomial.aeval z (Polynomial.divX (minpoly F z))) := by ring
            _ = 1 := by rw [h1, mul_neg, neg_mul, neg_neg, inv_mul_cancel₀ hc0]
        rw [hinv_eq]
        refine S_alg.mul_mem (S_alg.algebraMap_mem _) ?_
        rw [Polynomial.aeval_eq_sum_range]
        exact S_alg.sum_mem fun k _ => S_alg.smul_mem (S_alg.pow_mem hz k) _
    let T : IntermediateField F L :=
      { carrier := { y : L | ∃ z : K, z ∈ S_alg ∧ (z : L) = y }
        zero_mem' := ⟨0, S_alg.zero_mem, rfl⟩
        one_mem' := ⟨1, S_alg.one_mem, rfl⟩
        add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, S_alg.add_mem ha hb, rfl⟩
        mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, S_alg.mul_mem ha hb, rfl⟩
        inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, hinv_S a ha, rfl⟩
        algebraMap_mem' := fun r => ⟨algebraMap F K r, S_alg.algebraMap_mem r, rfl⟩ }
    have hK_le : K ≤ T := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩; exact ⟨CK i, Algebra.subset_adjoin (hCK_root i), rfl⟩)
    obtain ⟨z, hz, hzx⟩ := hK_le x.2
    exact Subtype.ext hzx ▸ hz
  have : Polynomial.IsSplittingField F K P := ⟨hP_split, hP_adjoin⟩
  have : Normal F K := Normal.of_isSplittingField P
  have : IsGalois F K := IsGalois.mk
  -- Sign characters `χ i σ ∈ {1, -1}` of `Gal(K/F)` acting on `CK i`
  have hsign : ∀ (i : Fin g) (σ : K ≃ₐ[F] K), σ (CK i) = CK i ∨ σ (CK i) = -CK i := fun i σ => by
    have hsq : (σ (CK i)) ^ 2 = (CK i) ^ 2 := by rw [← map_pow, hCK_sq i, AlgEquiv.commutes]
    have hdiff : (σ (CK i) - CK i) * (σ (CK i) + CK i) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  let χ : Fin g → (K ≃ₐ[F] K) → ℤ := fun i σ => if σ (CK i) = CK i then 1 else -1
  have hχ_act : ∀ (i : Fin g) (σ : K ≃ₐ[F] K), σ (CK i) = (χ i σ : K) * CK i := fun i σ => by
    dsimp only [χ]; split_ifs with h
    · simp [h]
    · simp [(hsign i σ).resolve_left h]
  have hχ_mul : ∀ (i : Fin g) (τ σ : K ≃ₐ[F] K), χ i (τ * σ) = χ i τ * χ i σ := fun i τ σ => by
    have h1 : (τ * σ) (CK i) = ((χ i τ * χ i σ : ℤ) : K) * CK i := by
      change τ (σ (CK i)) = _
      rw [hχ_act i σ, map_mul, map_intCast, hχ_act i τ, Int.cast_mul]; ring
    rw [hχ_act i (τ * σ)] at h1
    exact Int.cast_injective ((mul_right_cancel₀ (hCK_ne i) h1))
  have hχ_sq : ∀ (i : Fin g) (σ : K ≃ₐ[F] K), χ i σ * χ i σ = 1 := fun i σ => by
    dsimp only [χ]; split_ifs <;> norm_num
  have hχ_ne : ∀ i j : Fin g, i ≠ j → ∃ τ : K ≃ₐ[F] K, χ i τ ≠ χ j τ := fun i j hij => by
    by_contra hall; push Not at hall
    have hfix : ∀ σ : K ≃ₐ[F] K, σ (CK i * CK j) = CK i * CK j := fun σ => by
      rw [map_mul, hχ_act i σ, hχ_act j σ, ← hall σ]
      have h1 : ((χ i σ : K) * (χ i σ : K)) = 1 := by exact_mod_cast hχ_sq i σ
      calc (χ i σ : K) * CK i * ((χ i σ : K) * CK j)
          = ((χ i σ : K) * (χ i σ : K)) * (CK i * CK j) := by ring
        _ = CK i * CK j := by rw [h1, one_mul]
    obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (CK i * CK j)).mpr hfix
    have hsq_eq : a i * a j = r ^ 2 := (algebraMap F K).injective (by
      rw [map_mul, map_pow, hr, ← hCK_sq i, ← hCK_sq j]; ring)
    exact h_nsq2 i j hij ⟨r, by rw [hsq_eq, sq]⟩
  -- Prove linear independence of `CK` over `F` via character averaging
  have hli_CK : LinearIndependent F CK := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i₀
    have hsum_avg : ∑ σ : K ≃ₐ[F] K, (χ i₀ σ : K) * σ (∑ i : Fin g, f i • CK i) = 0 := by
      simp [hf]
    have hswap : (∑ σ : K ≃ₐ[F] K, (χ i₀ σ : K) * σ (∑ i : Fin g, f i • CK i)) =
        ∑ i : Fin g, (∑ σ : K ≃ₐ[F] K, (χ i₀ σ * χ i σ : ℤ) : K) * (f i • CK i) := by
      have hinner : ∀ σ : K ≃ₐ[F] K,
          (χ i₀ σ : K) * σ (∑ i : Fin g, f i • CK i) =
            ∑ i : Fin g, ((χ i₀ σ * χ i σ : ℤ) : K) * (f i • CK i) := fun σ => by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hχ_act i σ, Int.cast_mul]; ring
      simp_rw [hinner, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hswap] at hsum_avg
    have horth : ∀ i : Fin g, i ≠ i₀ → (∑ σ : K ≃ₐ[F] K, χ i₀ σ * χ i σ) = 0 := fun i hi => by
      obtain ⟨τ, hτ⟩ := hχ_ne i₀ i hi.symm
      have hprod_m1 : χ i₀ τ * χ i τ = -1 := by
        dsimp only [χ] at hτ ⊢; split_ifs at hτ ⊢ <;> omega
      have hreindex : (∑ σ : K ≃ₐ[F] K, χ i₀ σ * χ i σ) =
          ∑ σ : K ≃ₐ[F] K, χ i₀ (τ * σ) * χ i (τ * σ) :=
        (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => χ i₀ σ * χ i σ)).symm
      have hneg : (∑ σ : K ≃ₐ[F] K, χ i₀ (τ * σ) * χ i (τ * σ)) =
          -(∑ σ : K ≃ₐ[F] K, χ i₀ σ * χ i σ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hχ_mul i₀ τ σ, hχ_mul i τ σ]
        calc χ i₀ τ * χ i₀ σ * (χ i τ * χ i σ) = (χ i₀ τ * χ i τ) * (χ i₀ σ * χ i σ) := by ring
          _ = -(χ i₀ σ * χ i σ) := by rw [hprod_m1]; ring
      omega
    rw [Finset.sum_eq_single i₀] at hsum_avg
    · have hdiag : (∑ σ : K ≃ₐ[F] K, χ i₀ σ * χ i₀ σ) = (Fintype.card (K ≃ₐ[F] K) : ℤ) := by
        simp [hχ_sq]
      rw [← Int.cast_sum, hdiag, Int.cast_natCast, Algebra.smul_def] at hsum_avg
      have hcard_ne : (Fintype.card (K ≃ₐ[F] K) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hf_ne0 : algebraMap F K (f i₀) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_assoc]; exact hsum_avg)).resolve_right (hCK_ne i₀))).resolve_left hcard_ne
      exact (algebraMap F K).injective (by simpa using hf_ne0)
    · intro i _ hi; rw [← Int.cast_sum, horth i hi, Int.cast_zero, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
  -- Deduce linear independence of `(C i)⁻¹ = (a i)⁻¹ • C i` over `F` in `L`
  rw [Fintype.linearIndependent_iff]
  intro f hf i₀
  have hcomb : ∑ i : Fin g, (f i * (a i)⁻¹) • CK i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    have hterm : ∀ i : Fin g, (((f i * (a i)⁻¹) • CK i : K) : L) = f i • (C i)⁻¹ := fun i => by
      have hinv : (C i)⁻¹ = (algebraMap F L (a i))⁻¹ * C i := by
        apply inv_eq_of_mul_eq_one_right
        rw [← mul_assoc, mul_comm (C i), mul_assoc, ← sq, hC_sq i,
          inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha i))]
      rw [Algebra.smul_def, Algebra.smul_def, MulMemClass.coe_mul, hinv, map_mul, map_inv₀]
      change algebraMap F L (f i) * (algebraMap F L (a i))⁻¹ * C i = _
      ring
    simpa [hterm] using hf
  have h0 := Fintype.linearIndependent_iff.mp hli_CK (fun i => f i * (a i)⁻¹) hcomb i₀
  exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (ha i₀))

/-- Combined corollary (`R08` L69): for distinct nonconstant affine forms `ℓ_1, ..., ℓ_g`
(pairwise distinct up to sign) in `k`-algebraically independent variables `u`, roots `C_i`
solving `C_i² = K_i² (1 - ℓ_i²)` (`K_i ∈ kˣ`) have `k(u)`-linearly independent reciprocals. -/
theorem linearIndependent_inv_affine_roots
    {k M : Type*} [Field k] [Field M] [CharZero k] [Algebra k M]
    {r g : ℕ} {u : Fin r → M} (hu : AlgebraicIndependent k u)
    (c₀ : Fin g → k) (a : Fin g → Fin r → k) (K_val : Fin g → k) (C : Fin g → M)
    (hK : ∀ i, K_val i ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hdist : ∀ i j, i ≠ j → (c₀ i, a i) ≠ (c₀ j, a j) ∧ (c₀ i, a i) ≠ (-c₀ j, -a j))
    (hC_sq : ∀ i, (C i) ^ 2 = (algebraMap k M (K_val i)) ^ 2 *
      (1 - (algebraMap k M (c₀ i) + ∑ l : Fin r, algebraMap k M (a i l) * u l) ^ 2)) :
    LinearIndependent (IntermediateField.adjoin k (Set.range u)) (fun i : Fin g => (C i)⁻¹) := by
  let F := IntermediateField.adjoin k (Set.range u)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let aff (i : Fin g) : F :=
    algebraMap k F (c₀ i) + ∑ l : Fin r, algebraMap k F (a i l) *
      ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩
  let sqF : Fin g → F := fun i => (algebraMap k F (K_val i)) ^ 2 * (1 - (aff i) ^ 2)
  obtain ⟨hnsq1, hnsq2⟩ := not_isSquare_affine_in_adjoin hu
  have hK_F : ∀ i, algebraMap k F (K_val i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (algebraMap k F).injective).mpr (hK i)
  have hsq_ne : ∀ i, sqF i ≠ 0 := fun i h0 => by
    have h1 : 1 - (aff i) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (hK_F i))
    exact hnsq1 (c₀ i) (a i) (ha i) ⟨0, by rw [h1, mul_zero]⟩
  have hnsq2' : ∀ i j, i ≠ j → ¬ IsSquare (sqF i * sqF j) := fun i j hij ⟨w, hw⟩ =>
    hnsq2 (c₀ i) (c₀ j) (a i) (a j) (ha i) (ha j) (hdist i j hij).1 (hdist i j hij).2
      ⟨w / (algebraMap k F (K_val i) * algebraMap k F (K_val j)), by
        have h1 : (1 - (aff i) ^ 2) * (1 - (aff j) ^ 2) =
            w * w / (algebraMap k F (K_val i) * algebraMap k F (K_val j)) ^ 2 := by
          rw [eq_div_iff (pow_ne_zero 2 (mul_ne_zero (hK_F i) (hK_F j)))]
          dsimp only [sqF] at hw; linear_combination hw
        rw [h1]; field_simp [hK_F i, hK_F j]⟩
  have hC_sq' : ∀ i, (C i) ^ 2 = algebraMap F M (sqF i) := fun i => by
    rw [hC_sq i]; simp only [sqF, aff, map_mul, map_pow, map_sub, map_one, map_add, map_sum]; rfl
  exact linearIndependent_inv_of_distinct_square_classes C sqF hsq_ne hC_sq' hnsq2'

end GaloisSignCharacters

end SmallParameterStandardMap.Rigidity.R08
