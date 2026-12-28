module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b1a_ModTraceAndPullback
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b1b, `≤ 600` lines): Active Group Classification for Cyclic Sine Systems

For any `CyclicRelativeSystem z₀` (single-scale list of branches or two-scale matched pair
`(b₁, b₂ ∘ φ)`), we construct the active-group partition `(g, rep, grp, ε)` and prove:
1. `signedIndicator_mem_range_P`: every active group's signed indicator `e_{j₀}` lies in the
   `ℚ`-column span of `P`.
2. `hactive_row`: for every active site `i` in group `j`, `P i l = ε i * P (rep j) l`.
3. `heq3` & `hphase_sync` (`R08` L73–80): no odd `π`-shifts (`σ_cos = 1`), the `heq3`
   identity for `triple_neighbor_test`, and exact `RadianCircle` phase synchronization.
4. `hreps_indep`: `LinearIndependent ℚ` of the active group representative rows of `P`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators Topology

section CyclicRelativeSystem

/-- Abstract relative cyclic sine system over `HoloGerm z₀` / `MeroGerm z₀`. -/
structure CyclicRelativeSystem (z₀ : ℂ) where
  N : ℕ
  next : Equiv.Perm (Fin N)
  x : Fin N → HoloGerm z₀
  hx_real : ∀ i : Fin N, (evalHoloGerm z₀ (x i)).im = 0
  K_holo : Fin N → HoloGerm z₀
  K_real : Fin N → ℝ
  hK_pos : ∀ i : Fin N, 0 < K_real i
  hK_eval : ∀ i : Fin N, evalHoloGerm z₀ (K_holo i) = (K_real i : ℂ)
  c_shift : Fin N → ℂ
  hrec : ∀ i : Fin N,
    x (next i) + x (next.symm i) - (2 : ℤ) • x i + algebraMap ℂ (HoloGerm z₀) (c_shift i) =
      K_holo i * holoGermSin (x i)
  k : IntermediateField ℂ (MeroGerm z₀)
  hK_mem : ∀ i : Fin N, algebraMap (HoloGerm z₀) (MeroGerm z₀) (K_holo i) ∈ k
  r : ℕ
  u : Fin r → HoloGerm z₀
  hu_ind : AlgebraicIndependent k (fun l : Fin r => algebraMap (HoloGerm z₀) (MeroGerm z₀) (u l))
  hEu_alg : ∀ l : Fin r,
    IsAlgebraic (IntermediateField.adjoin k (Set.range fun j : Fin r =>
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (u j)))
      (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (u l)))
  P : Fin N → Fin r → ℤ
  x₀ : Fin N → HoloGerm z₀
  hx₀_mem : ∀ i : Fin N, algebraMap (HoloGerm z₀) (MeroGerm z₀) (x₀ i) ∈ k
  hEx₀_mem : ∀ i : Fin N, algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (x₀ i)) ∈ k
  hx_decomp : ∀ i : Fin N, x i = (∑ l : Fin r, P i l • u l) + x₀ i

def CyclicRelativeSystem.Kval {z₀ : ℂ} (S : CyclicRelativeSystem z₀) (i : Fin S.N) : S.k :=
  ⟨algebraMap (HoloGerm z₀) (MeroGerm z₀) (S.K_holo i), S.hK_mem i⟩

lemma CyclicRelativeSystem.Kval_ne_zero {z₀ : ℂ} (S : CyclicRelativeSystem z₀) (i : Fin S.N) :
    S.Kval i ≠ 0 := by
  intro h0
  have h1 : S.K_holo i = 0 := IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
    ((congrArg Subtype.val h0).trans (map_zero _).symm)
  have h2 := congrArg (evalHoloGerm z₀) h1
  rw [S.hK_eval i, map_zero] at h2; exact (S.hK_pos i).ne' (Complex.ofReal_eq_zero.mp h2)

def CyclicRelativeSystem.aCoeff {z₀ : ℂ} (S : CyclicRelativeSystem z₀) (i : Fin S.N) (l : Fin S.r) : S.k :=
  ((cyclicLap S.next (fun j => (S.P j l : ℚ)) i : ℚ) : S.k) / S.Kval i

def CyclicRelativeSystem.c0Coeff {z₀ : ℂ} (S : CyclicRelativeSystem z₀) (i : Fin S.N) : S.k :=
  (⟨algebraMap (HoloGerm z₀) (MeroGerm z₀) (S.x₀ (S.next i)), S.hx₀_mem _⟩ +
    ⟨algebraMap (HoloGerm z₀) (MeroGerm z₀) (S.x₀ (S.next.symm i)), S.hx₀_mem _⟩ -
    2 * ⟨algebraMap (HoloGerm z₀) (MeroGerm z₀) (S.x₀ i), S.hx₀_mem _⟩ +
    algebraMap ℂ S.k (S.c_shift i)) / S.Kval i

lemma evalHoloGerm_expI {z₀ : ℂ} (u : HoloGerm z₀) :
    evalHoloGerm z₀ (holoGermExpI u) = Complex.exp (Complex.I * evalHoloGerm z₀ u) := by
  rcases u with ⟨_, f, hf, rfl⟩; rfl
lemma meroGerm_expI_ne_zero {z₀ : ℂ} (u : HoloGerm z₀) :
    algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI u) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀))).mpr (holoGermExpI_ne_zero u)
lemma meroGerm_expI_inv {z₀ : ℂ} (u : HoloGerm z₀) :
    (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI u))⁻¹ =
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (-u)) :=
  (eq_inv_of_mul_eq_one_left (by rw [← map_mul, holoGermExpI_neg_mul, map_one])).symm

lemma meroGerm_expI_euler {z₀ : ℂ} (u : HoloGerm z₀) :
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    ι (holoGermExpI u) = ι (holoGermCos u) + algebraMap ℂ (MeroGerm z₀) Complex.I * ι (holoGermSin u) ∧
    (ι (holoGermExpI u))⁻¹ = ι (holoGermCos u) - algebraMap ℂ (MeroGerm z₀) Complex.I * ι (holoGermSin u) := by
  intro ι
  have : CharZero (MeroGerm z₀) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (MeroGerm z₀)).injective
  have hsin_u : algebraMap ℂ (MeroGerm z₀) (2 * Complex.I) * ι (holoGermSin u) =
      ι (holoGermExpI u) - ι (holoGermExpI (-u)) := by
    rw [holoGermSin, ι.map_mul, ι.map_sub, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), map_one, one_mul]
  have hcos_u : algebraMap ℂ (MeroGerm z₀) 2 * ι (holoGermCos u) =
      ι (holoGermExpI u) + ι (holoGermExpI (-u)) := by
    rw [holoGermCos, ι.map_mul, ι.map_add, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_mul]
  rw [map_mul, map_ofNat] at hsin_u; rw [map_ofNat] at hcos_u
  rw [meroGerm_expI_inv]; constructor
  · apply mul_left_cancel₀ (show (2 : MeroGerm z₀) ≠ 0 by norm_num); linear_combination -hcos_u - hsin_u
  · apply mul_left_cancel₀ (show (2 : MeroGerm z₀) ≠ 0 by norm_num); linear_combination -hcos_u + hsin_u

lemma holoGermExpI_sum_zsmul {z₀ : ℂ} {r : ℕ} (c : Fin r → ℤ) (u : Fin r → HoloGerm z₀) :
    algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (∑ l : Fin r, c l • u l)) =
      ∏ l : Fin r, (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (u l))) ^ (c l) := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have hfin : ∀ s : Finset (Fin r),
      ι (holoGermExpI (∑ l ∈ s, c l • u l)) = ∏ l ∈ s, (ι (holoGermExpI (u l))) ^ (c l) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [holoGermExpI_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, holoGermExpI_add, map_mul, holoGermExpI_zsmul, ih, Finset.prod_insert ha]
  exact hfin Finset.univ

lemma coeff_eq_zero_of_affine_eq_zero_of_algIndep {k M : Type*} [Field k] [Field M] [Algebra k M]
    {r : ℕ} {u : Fin r → M} (hu : AlgebraicIndependent k u) (c : Fin r → k) (d : k)
    (heq : (∑ l : Fin r, algebraMap k M (c l) * u l) + algebraMap k M d = 0) :
    ∀ l : Fin r, c l = 0 := by
  let Q : MvPolynomial (Fin r) k :=
    (∑ l : Fin r, MvPolynomial.C (c l) * MvPolynomial.X l) + MvPolynomial.C d
  have hQ0 : Q = 0 := algebraicIndependent_iff.mp hu Q (by
    simp only [Q, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]; exact heq)
  intro l
  have hc0 : Q.coeff (Finsupp.single l 1) = 0 := by rw [hQ0]; rfl
  have hsum_c : Q.coeff (Finsupp.single l 1) = c l := by
    dsimp only [Q]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), add_zero, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single l]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
    · intro j _ hj
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right (fun h => hj (by
          have := congrArg (fun f : Fin r →₀ ℕ => f j) h; simp [hj] at this)), mul_zero]
    · intro h; exact (h (Finset.mem_univ l)).elim
  rwa [hsum_c] at hc0

lemma row_eq_eps_mul_of_expI_rel {z₀ : ℂ} (S : CyclicRelativeSystem z₀)
    {i j : Fin S.N} {ε σ : ℤ}
    (hEx : algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x i)) =
      algebraMap ℂ (MeroGerm z₀) (σ : ℂ) *
        (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x j))) ^ ε) :
    ∀ l : Fin S.r, S.P i l = ε * S.P j l := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have hdiff_exp : holoGermExpI (S.x i - ε • S.x j) = algebraMap ℂ (HoloGerm z₀) (σ : ℂ) := by
    apply IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
    have h1 : ι (holoGermExpI (S.x i - ε • S.x j)) =
        ι (holoGermExpI (S.x i)) * (ι (holoGermExpI (S.x j))) ^ (-ε) := by
      rw [sub_eq_add_neg, holoGermExpI_add, map_mul, ← neg_smul, holoGermExpI_zsmul]
    rw [h1, hEx, mul_assoc, ← zpow_add₀ (meroGerm_expI_ne_zero (S.x j)),
      add_neg_cancel, zpow_zero, mul_one, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
  have hder0 : holoGermDeriv z₀ (S.x i - ε • S.x j) = 0 := by
    have h0 := congrArg (holoGermDeriv z₀) hdiff_exp
    rw [holoGermDeriv_expI, (holoGermDeriv z₀).map_algebraMap] at h0
    have hI_ne : algebraMap ℂ (HoloGerm z₀) Complex.I ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ (HoloGerm z₀)).injective).mpr Complex.I_ne_zero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (holoGermExpI_ne_zero _))).resolve_left hI_ne
  obtain ⟨c, hc⟩ := (holoGermDeriv_eq_zero_iff _).mp hder0
  have hlin : (∑ l : Fin S.r, algebraMap S.k (MeroGerm z₀) ((S.P i l - ε * S.P j l : ℤ) : S.k) *
        ι (S.u l)) +
      algebraMap S.k (MeroGerm z₀)
        (⟨ι (S.x₀ i), S.hx₀_mem i⟩ - (ε : S.k) * ⟨ι (S.x₀ j), S.hx₀_mem j⟩ - algebraMap ℂ S.k c) = 0 := by
    have hsub := congrArg ι hc
    rw [S.hx_decomp i, S.hx_decomp j] at hsub
    simp only [ι, map_sub, map_add, map_sum, map_zsmul, smul_add, Finset.smul_sum, smul_smul,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at hsub
    have hsum_sub : ∑ l : Fin S.r,
        algebraMap S.k (MeroGerm z₀) ((S.P i l - ε * S.P j l : ℤ) : S.k) * ι (S.u l) =
        (∑ l : Fin S.r, S.P i l • ι (S.u l)) - ∑ l : Fin S.r, (ε * S.P j l) • ι (S.u l) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_intCast, Int.cast_sub, Int.cast_mul, sub_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
    rw [hsum_sub]
    change _ + (ι (S.x₀ i) - (ε : MeroGerm z₀) * ι (S.x₀ j) - algebraMap ℂ (MeroGerm z₀) c) = 0
    rw [zsmul_eq_mul] at hsub; linear_combination hsub
  have hall := coeff_eq_zero_of_affine_eq_zero_of_algIndep S.hu_ind _ _ hlin
  have : CharZero S.k := charZero_of_injective_algebraMap (algebraMap ℂ S.k).injective
  intro l; exact sub_eq_zero.mp (Int.cast_eq_zero.mp (hall l))

private lemma crs_sin_eq_affine {z₀ : ℂ} (S : CyclicRelativeSystem z₀) (i : Fin S.N) :
    algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermSin (S.x i)) =
      algebraMap S.k (MeroGerm z₀) (S.c0Coeff i) +
        ∑ l : Fin S.r, algebraMap S.k (MeroGerm z₀) (S.aCoeff i l) *
          algebraMap (HoloGerm z₀) (MeroGerm z₀) (S.u l) := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have : CharZero (MeroGerm z₀) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (MeroGerm z₀)).injective
  have hK_ne : ι (S.K_holo i) ≠ 0 := fun h0 => S.Kval_ne_zero i (Subtype.ext h0)
  have hrec_m := congrArg ι (S.hrec i)
  have hlhs : ι (S.x (S.next i) + S.x (S.next.symm i) - (2 : ℤ) • S.x i +
      algebraMap ℂ (HoloGerm z₀) (S.c_shift i)) =
      ι (S.K_holo i) * (algebraMap S.k (MeroGerm z₀) (S.c0Coeff i) +
        ∑ l : Fin S.r, algebraMap S.k (MeroGerm z₀) (S.aCoeff i l) * ι (S.u l)) := by
    rw [S.hx_decomp (S.next i), S.hx_decomp (S.next.symm i), S.hx_decomp i]
    simp only [ι, map_add, map_sub, map_sum, map_zsmul, smul_add, Finset.smul_sum,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
    have hc0 : ι (S.K_holo i) * algebraMap S.k (MeroGerm z₀) (S.c0Coeff i) =
        ι (S.x₀ (S.next i)) + ι (S.x₀ (S.next.symm i)) - 2 * ι (S.x₀ i) +
          algebraMap ℂ (MeroGerm z₀) (S.c_shift i) := by
      change (S.Kval i : MeroGerm z₀) * ((S.c0Coeff i : S.k) : MeroGerm z₀) = _
      dsimp only [CyclicRelativeSystem.c0Coeff]
      rw [S.k.coe_div]; change ι (S.K_holo i) * (_ / ι (S.K_holo i)) = _
      rw [mul_div_cancel₀ _ hK_ne]; rfl
    have ha_sum : ι (S.K_holo i) * (∑ l : Fin S.r, algebraMap S.k (MeroGerm z₀) (S.aCoeff i l) * ι (S.u l)) =
        ∑ l : Fin S.r, (S.P (S.next i) l • ι (S.u l) + S.P (S.next.symm i) l • ι (S.u l) -
          (2 : ℤ) • S.P i l • ι (S.u l)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc]
      have hal : ι (S.K_holo i) * algebraMap S.k (MeroGerm z₀) (S.aCoeff i l) =
          ((cyclicLap S.next (fun j => (S.P j l : ℚ)) i : ℚ) : MeroGerm z₀) := by
        dsimp only [CyclicRelativeSystem.aCoeff]
        change (S.Kval i : MeroGerm z₀) * (((_ / S.Kval i : S.k) : MeroGerm z₀)) = _
        rw [S.k.coe_div]; change ι (S.K_holo i) * (_ / ι (S.K_holo i)) = _
        rw [mul_div_cancel₀ _ hK_ne]; exact map_ratCast S.k.val _
      rw [hal]; dsimp only [cyclicLap]
      rw [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast,
        Rat.cast_intCast, Rat.cast_intCast]
      simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    rw [mul_add, hc0, ha_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  rw [hlhs, map_mul] at hrec_m
  exact (mul_left_cancel₀ hK_ne hrec_m).symm

private lemma crs_expI_rel_of_sin_sign {z₀ : ℂ} (S : CyclicRelativeSystem z₀)
    {i r₀ : Fin S.N} {s_sin : ℤ} (hs_sin : s_sin = 1 ∨ s_sin = -1)
    (hc0_eq : S.c0Coeff i = (s_sin : S.k) * S.c0Coeff r₀)
    (ha_eq : ∀ l : Fin S.r, S.aCoeff i l = (s_sin : S.k) * S.aCoeff r₀ l) :
    ∃ σ_cos : ℤ, (σ_cos = 1 ∨ σ_cos = -1) ∧ (i = r₀ → σ_cos = 1) ∧
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x i)) =
        algebraMap S.k (MeroGerm z₀) (σ_cos : S.k) *
          (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x r₀))) ^ (σ_cos * s_sin) := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have hsin_rel : ι (holoGermSin (S.x i)) = (s_sin : MeroGerm z₀) * ι (holoGermSin (S.x r₀)) := by
    rw [crs_sin_eq_affine S i, crs_sin_eq_affine S r₀, hc0_eq, mul_add, Finset.mul_sum, map_mul, map_intCast]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => by rw [ha_eq l, map_mul, map_intCast, mul_assoc])
  have hcos_sq : (ι (holoGermCos (S.x i))) ^ 2 = (ι (holoGermCos (S.x r₀))) ^ 2 := by
    have hp1 : (ι (holoGermSin (S.x i))) ^ 2 + (ι (holoGermCos (S.x i))) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, holoGermSin_sq_add_cos_sq, map_one]
    have hp2 : (ι (holoGermSin (S.x r₀))) ^ 2 + (ι (holoGermCos (S.x r₀))) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, holoGermSin_sq_add_cos_sq, map_one]
    have hs2 : (s_sin : MeroGerm z₀) ^ 2 = 1 := by rcases hs_sin with rfl | rfl <;> simp
    rw [hsin_rel, mul_pow, hs2, one_mul] at hp1; linear_combination hp1 - hp2
  have hcos_rel : ∃ σ_cos : ℤ, (σ_cos = 1 ∨ σ_cos = -1) ∧ (i = r₀ → σ_cos = 1) ∧
      ι (holoGermCos (S.x i)) = (σ_cos : MeroGerm z₀) * ι (holoGermCos (S.x r₀)) := by
    by_cases hpos : ι (holoGermCos (S.x i)) = ι (holoGermCos (S.x r₀))
    · exact ⟨1, Or.inl rfl, fun _ => rfl, by simpa using hpos⟩
    · have hneg : ι (holoGermCos (S.x i)) = -ι (holoGermCos (S.x r₀)) :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (show
          (ι (holoGermCos (S.x i)) - ι (holoGermCos (S.x r₀))) *
          (ι (holoGermCos (S.x i)) + ι (holoGermCos (S.x r₀))) = 0 by
          linear_combination hcos_sq)).resolve_left (sub_ne_zero.mpr hpos))
      exact ⟨-1, Or.inr rfl, fun heq => (hpos (by rw [heq])).elim, by simpa using hneg⟩
  obtain ⟨σ_cos, hσ_cos, hσ_rep, hcos_eq⟩ := hcos_rel
  refine ⟨σ_cos, hσ_cos, hσ_rep, ?_⟩
  have h1 := (meroGerm_expI_euler (S.x i)).1; have h2 := meroGerm_expI_euler (S.x r₀)
  change ι (holoGermExpI (S.x i)) = _
  rw [h1, hcos_eq, hsin_rel, map_intCast]
  rcases hσ_cos with rfl | rfl <;> rcases hs_sin with rfl | rfl
  · simp only [Int.cast_one, one_mul, mul_one, zpow_one]; exact h2.1.symm
  · simp only [Int.cast_one, Int.cast_neg, one_mul, mul_neg, mul_one, zpow_neg_one]; rw [h2.2]; ring
  · simp only [Int.cast_one, Int.cast_neg, neg_mul, one_mul, mul_one, zpow_neg_one]; rw [h2.2]; ring
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, mul_neg, neg_neg, one_mul, zpow_one]; rw [h2.1]; ring

private lemma crs_V_prop {z₀ : ℂ} (S : CyclicRelativeSystem z₀) {i r₀ : Fin S.N}
    {s_sin σ_cos : ℤ} (hs_sin : s_sin = 1 ∨ s_sin = -1) (hσ_cos : σ_cos = 1 ∨ σ_cos = -1)
    (ha_i : ∀ l : Fin S.r, S.aCoeff i l = (s_sin : S.k) * S.aCoeff r₀ l)
    (y : Fin S.r → ℚ) :
    let z := cyclicLap S.next (fun k => ∑ l : Fin S.r, (S.P k l : ℚ) * y l)
    (((σ_cos * s_sin : ℤ) : ℝ) * (z i : ℝ)) / S.K_real i =
      (σ_cos : ℝ) * ((z r₀ : ℝ) / S.K_real r₀) := by
  intro z
  have hz_k : ∀ m : Fin S.N,
      ((z m : ℚ) : S.k) / S.Kval m = ∑ l : Fin S.r, S.aCoeff m l * (y l : S.k) := fun m => by
    have hlap : z m = ∑ l : Fin S.r, cyclicLap S.next (fun k => (S.P k l : ℚ)) m * y l := by
      dsimp only [z, cyclicLap]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlap, Rat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [CyclicRelativeSystem.aCoeff]; rw [Rat.cast_mul, mul_div_right_comm]
  have hdiv_eq : ((z i : ℚ) : S.k) / S.Kval i = (s_sin : S.k) * (((z r₀ : ℚ) : S.k) / S.Kval r₀) := by
    rw [hz_k i, hz_k r₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [ha_i l, mul_assoc]
  have hclear : ((z i : ℚ) : S.k) * S.Kval r₀ = (s_sin : S.k) * ((z r₀ : ℚ) : S.k) * S.Kval i := by
    have h1 := S.Kval_ne_zero i; have h2 := S.Kval_ne_zero r₀
    field_simp [h1, h2] at hdiv_eq; linear_combination hdiv_eq
  have hholo : algebraMap ℂ (HoloGerm z₀) ((z i : ℚ) : ℂ) * S.K_holo r₀ =
      algebraMap ℂ (HoloGerm z₀) ((s_sin : ℂ) * ((z r₀ : ℚ) : ℂ)) * S.K_holo i := by
    apply IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
    have hval := congrArg S.k.val hclear; simp only [map_mul, map_ratCast, map_intCast] at hval
    have hq_c : ∀ q : ℚ, algebraMap ℂ (MeroGerm z₀) (q : ℂ) = (q : MeroGerm z₀) := map_ratCast _
    have hi_c : algebraMap ℂ (MeroGerm z₀) (s_sin : ℂ) = (s_sin : MeroGerm z₀) := map_intCast _ _
    simp only [map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀), hq_c, hi_c]
    exact hval
  have hev := congrArg (evalHoloGerm z₀) hholo
  have heval_c : ∀ c : ℂ, evalHoloGerm z₀ (algebraMap ℂ (HoloGerm z₀) c) = c := fun _ => rfl
  simp only [map_mul, heval_c, S.hK_eval] at hev
  have hreal : (z i : ℝ) * S.K_real r₀ = (s_sin : ℝ) * (z r₀ : ℝ) * S.K_real i :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.ofReal_intCast] using hev)
  have hεs : ((σ_cos * s_sin : ℤ) : ℝ) * (s_sin : ℝ) = (σ_cos : ℝ) := by
    rcases hσ_cos with rfl | rfl <;> rcases hs_sin with rfl | rfl <;> simp
  field_simp [(S.hK_pos i).ne', (S.hK_pos r₀).ne']
  calc ((σ_cos * s_sin : ℤ) : ℝ) * (z i : ℝ) * S.K_real r₀
      = ((σ_cos * s_sin : ℤ) : ℝ) * ((z i : ℝ) * S.K_real r₀) := by ring
    _ = ((σ_cos * s_sin : ℤ) : ℝ) * ((s_sin : ℝ) * (z r₀ : ℝ) * S.K_real i) := by rw [hreal]
    _ = (σ_cos : ℝ) * (z r₀ : ℝ) * S.K_real i := by rw [← mul_assoc, ← mul_assoc, hεs]
    _ = S.K_real i * (σ_cos : ℝ) * (z r₀ : ℝ) := by ring

private lemma crs_phase_sync_of_expI {z₀ : ℂ} (S : CyclicRelativeSystem z₀) {i r₀ : Fin S.N}
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hEx : algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x i)) =
      (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x r₀))) ^ ε) :
    ((evalHoloGerm z₀ (S.x i)).re : RadianCircle) =
      ε • ((evalHoloGerm z₀ (S.x r₀)).re : RadianCircle) := by
  have hexp_eq : Complex.exp (Complex.I * evalHoloGerm z₀ (S.x i)) =
      Complex.exp (Complex.I * ((ε : ℂ) * evalHoloGerm z₀ (S.x r₀))) := by
    rcases hε with rfl | rfl
    · have hholo : holoGermExpI (S.x i) = holoGermExpI (S.x r₀) :=
        IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀) (by simpa using hEx)
      have hv := congrArg (evalHoloGerm z₀) hholo
      rw [evalHoloGerm_expI, evalHoloGerm_expI] at hv; simpa using hv
    · have hholo : holoGermExpI (S.x i) = holoGermExpI (-(S.x r₀)) :=
        IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
          (by simpa [meroGerm_expI_inv] using hEx)
      have hv := congrArg (evalHoloGerm z₀) hholo
      rw [evalHoloGerm_expI, evalHoloGerm_expI, map_neg] at hv; simpa using hv
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hxi_r : evalHoloGerm z₀ (S.x i) = ((evalHoloGerm z₀ (S.x i)).re : ℂ) :=
    Complex.ext rfl (by simp [S.hx_real i])
  have hxr_r : evalHoloGerm z₀ (S.x r₀) = ((evalHoloGerm z₀ (S.x r₀)).re : ℂ) :=
    Complex.ext rfl (by simp [S.hx_real r₀])
  rw [hxi_r, hxr_r] at hm
  have hm_real : (evalHoloGerm z₀ (S.x i)).re =
      (ε : ℝ) * (evalHoloGerm z₀ (S.x r₀)).re + (m : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hm))
  have hrc : ((evalHoloGerm z₀ (S.x i)).re : RadianCircle) =
      (((ε : ℝ) * (evalHoloGerm z₀ (S.x r₀)).re : ℝ) : RadianCircle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]; exact ⟨m, by simp only [zsmul_eq_mul]; linarith⟩
  rw [hrc]; rcases hε with rfl | rfl <;> simp [QuotientAddGroup.mk_neg]

private lemma crs_even_shifts_of_mem {z₀ : ℂ} (S : CyclicRelativeSystem z₀)
    {g : ℕ} (rep : Fin g → Fin S.N) (grp : Fin S.N → Option (Fin g))
    (s_sin σ_cos : Fin S.N → ℤ)
    (hs_sin : ∀ i, s_sin i = 1 ∨ s_sin i = -1) (hσ_cos : ∀ i, σ_cos i = 1 ∨ σ_cos i = -1)
    (hrep_act : ∀ j, S.aCoeff (rep j) ≠ 0) (hrep_grp : ∀ j, grp (rep j) = some j)
    (hε_rep : ∀ j, σ_cos (rep j) * s_sin (rep j) = 1)
    (ha_spec : ∀ i j, grp i = some j → ∀ l, S.aCoeff i l = (s_sin i : S.k) * S.aCoeff (rep j) l)
    (he_mem : ∀ j₀ : Fin g, ∃ y : Fin S.r → ℚ, ∀ i : Fin S.N,
      ((if grp i = some j₀ then σ_cos i * s_sin i else 0 : ℤ) : ℚ) =
        ∑ l : Fin S.r, (S.P i l : ℚ) * y l)
    (hactive_row : ∀ i j, grp i = some j → ∀ l : Fin S.r, S.P i l = (σ_cos i * s_sin i) * S.P (rep j) l) :
    let ε : Fin S.N → ℤ := fun i => σ_cos i * s_sin i
    (∀ j₀ : Fin g, ∀ i : Fin S.N, grp i = some j₀ → σ_cos i = 1) ∧
    (∀ (j₀ j₁ : Fin g) (a b : Fin S.N), grp a = some j₀ → grp b = some j₀ →
      ((ε a : ℝ) * ((cyclicLap S.next (fun i => if grp i = some j₁ then (ε i : ℚ) else 0) a : ℚ) : ℝ)) /
          S.K_real a =
        ((ε b : ℝ) * ((cyclicLap S.next (fun i => if grp i = some j₁ then (ε i : ℚ) else 0) b : ℚ) : ℝ)) /
          S.K_real b) := by
  intro ε
  have hε_act : ∀ i j, grp i = some j → ε i = 1 ∨ ε i = -1 := fun i _ _ => by
    dsimp only [ε]; rcases hσ_cos i with h1 | h1 <;> rcases hs_sin i with h2 | h2 <;> simp [h1, h2]
  have he_nonconst : ∀ j₀ : Fin g, ∃ i : Fin S.N,
      (if grp (S.next i) = some j₀ then (ε (S.next i) : ℚ) else 0) ≠
      (if grp i = some j₀ then (ε i : ℚ) else 0) := fun j₀ => by
    by_contra hconst; push Not at hconst; let r₀ := rep j₀
    have hnext_eq : ∀ m : ℕ, (if grp (S.next^[m] r₀) = some j₀ then (ε (S.next^[m] r₀) : ℚ) else 0) = 1 := fun m => by
      induction m with
      | zero => simp [r₀, hrep_grp j₀, ε, hε_rep j₀]
      | succ m ih => rw [Function.iterate_succ_apply', hconst, ih]
    have hall_grp : ∀ m : ℕ, grp (S.next^[m] r₀) = some j₀ ∧ ε (S.next^[m] r₀) = 1 := fun m => by
      have h1 := hnext_eq m
      by_cases hg : grp (S.next^[m] r₀) = some j₀
      · rw [ite_eq_left hg] at h1; exact ⟨hg, by exact_mod_cast h1⟩
      · rw [ite_eq_right hg] at h1; norm_num at h1
    have hP_next : ∀ l : Fin S.r, S.P (S.next r₀) l = S.P r₀ l := fun l => by
      have ⟨hg, hε1⟩ := hall_grp 1
      simpa [show σ_cos (S.next r₀) * s_sin (S.next r₀) = 1 from hε1] using hactive_row (S.next r₀) j₀ hg l
    have hP_prev : ∀ l : Fin S.r, S.P (S.next.symm r₀) l = S.P r₀ l := fun l => by
      obtain ⟨m, hm, hper⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite S.next)
      have hper' : S.next^[m] r₀ = r₀ := by rw [← Equiv.Perm.coe_pow, hper]; rfl
      have hsymm : S.next.symm r₀ = S.next^[m - 1] r₀ := S.next.injective (by
        rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' S.next (m - 1) r₀,
          show (m - 1).succ = m by omega, hper'])
      have ⟨hg, hε1⟩ := hall_grp (m - 1); rw [← hsymm] at hg hε1
      simpa [show σ_cos (S.next.symm r₀) * s_sin (S.next.symm r₀) = 1 from hε1] using hactive_row (S.next.symm r₀) j₀ hg l
    exact hrep_act j₀ (funext fun l => by
      have hlap : cyclicLap S.next (fun j => (S.P j l : ℚ)) r₀ = 0 := by
        dsimp only [cyclicLap]; rw [hP_next l, hP_prev l]; ring
      change ((cyclicLap S.next (fun j => (S.P j l : ℚ)) r₀ : ℚ) : S.k) / S.Kval r₀ = 0
      rw [hlap, Rat.cast_zero, zero_div])
  let V : Set (Fin S.N → ℚ) :=
    { z | ∃ y : Fin S.r → ℚ, z = cyclicLap S.next (fun i => ∑ l : Fin S.r, (S.P i l : ℚ) * y l) }
  have heven : ∀ j₀ : Fin g,
      (∀ i : Fin S.N, grp i = some j₀ → σ_cos i = 1) ∧
      (∀ z ∈ V, ∀ i : Fin S.N, grp i = some j₀ →
        ((ε i : ℝ) * (z i : ℝ)) / S.K_real i = (z (rep j₀) : ℝ) / S.K_real (rep j₀)) := fun j₀ => by
    let Sg : Finset (Fin S.N) := Finset.univ.filter fun i => grp i = some j₀
    let e_vec : Fin S.N → ℚ := fun i => if grp i = some j₀ then (ε i : ℚ) else 0
    obtain ⟨y, hy⟩ := he_mem j₀
    have hΔe_V : cyclicLap S.next e_vec ∈ V :=
      ⟨y, congrArg (cyclicLap S.next) (funext fun i => by
        dsimp only [e_vec]; split_ifs with h <;> simpa [h, ε] using hy i)⟩
    have hres := even_shifts_and_eq3 S.next S.K_real S.hK_pos Sg (rep j₀) e_vec
      (fun i hi => by
        have hg := (Finset.mem_filter.mp hi).2; dsimp only [e_vec]; rw [ite_eq_left hg]
        rcases hε_act i j₀ hg with h | h <;> [left; right] <;> simp [h])
      (by dsimp only [e_vec]; rw [ite_eq_left (hrep_grp j₀)]; exact_mod_cast hε_rep j₀)
      (fun i hi => by
        have hg : grp i ≠ some j₀ := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp [e_vec, hg])
      (he_nonconst j₀) σ_cos (fun i _ => hσ_cos i) V hΔe_V
      (fun z ⟨yz, hyz⟩ i hi => by
        have hg := (Finset.mem_filter.mp hi).2; subst hyz
        simpa [e_vec, hg, ε] using crs_V_prop S (hs_sin i) (hσ_cos i) (ha_spec i j₀ hg) yz)
    exact ⟨fun i hi => hres.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
      fun z hz i hi => by simpa [e_vec, hi] using hres.2 z hz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  refine ⟨fun j₀ => (heven j₀).1, fun j₀ j₁ a b ha hb => ?_⟩
  obtain ⟨y₁, hy₁⟩ := he_mem j₁
  have hz_V : cyclicLap S.next (fun i => if grp i = some j₁ then (ε i : ℚ) else 0) ∈ V :=
    ⟨y₁, congrArg (cyclicLap S.next) (funext fun i => by split_ifs with h <;> simpa [h, ε] using hy₁ i)⟩
  rw [(heven j₀).2 _ hz_V a ha, (heven j₀).2 _ hz_V b hb]

/-- Package of classified active groups for a `CyclicRelativeSystem z₀` (`R08` L65–85). -/
structure ActiveGroupData {z₀ : ℂ} (S : CyclicRelativeSystem z₀) where
  g : ℕ
  rep : Fin g → Fin S.N
  grp : Fin S.N → Option (Fin g)
  ε : Fin S.N → ℤ
  hgrp_none : ∀ i : Fin S.N, grp i = none ↔ S.aCoeff i = 0
  hrep_grp : ∀ j : Fin g, grp (rep j) = some j
  hε_rep : ∀ j : Fin g, ε (rep j) = 1
  hε_act : ∀ i j, grp i = some j → ε i = 1 ∨ ε i = -1
  he_mem : ∀ j₀ : Fin g, ∃ y : Fin S.r → ℚ, ∀ i : Fin S.N,
    ((if grp i = some j₀ then ε i else 0 : ℤ) : ℚ) = ∑ l : Fin S.r, (S.P i l : ℚ) * y l
  hactive_row : ∀ i j, grp i = some j → ∀ l : Fin S.r, S.P i l = ε i * S.P (rep j) l
  heq3 : ∀ (j₀ j₁ : Fin g) (a b : Fin S.N), grp a = some j₀ → grp b = some j₀ →
    ((ε a : ℝ) * ((cyclicLap S.next (fun i => if grp i = some j₁ then (ε i : ℚ) else 0) a : ℚ) : ℝ)) /
        S.K_real a =
      ((ε b : ℝ) * ((cyclicLap S.next (fun i => if grp i = some j₁ then (ε i : ℚ) else 0) b : ℚ) : ℝ)) /
        S.K_real b
  hphase_sync : ∀ i j, grp i = some j →
    ((evalHoloGerm z₀ (S.x i)).re : RadianCircle) =
      (ε i) • ((evalHoloGerm z₀ (S.x (rep j))).re : RadianCircle)
  hreps_indep : LinearIndependent ℚ (fun j : Fin g => fun l : Fin S.r => (S.P (rep j) l : ℚ))

private lemma map_intCast_sub {k M : Type*} [Field k] [Field M] [Algebra k M]
    (K : IntermediateField k M) (n : ℤ) : algebraMap K M (n : K) = algebraMap k M (n : k) := by
  rw [map_intCast, map_intCast]
private lemma intCast_ne_zero_of_pm_one {K : Type*} [Field K] [CharZero K] {s : ℤ}
    (hs : s = 1 ∨ s = -1) : (s : K) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num

private lemma crs_signedIndicator_mem {z₀ : ℂ} (S : CyclicRelativeSystem z₀) {g : ℕ}
    (rep : Fin g → Fin S.N) (grp : Fin S.N → Option (Fin g)) (ε σ_cos : Fin S.N → ℤ)
    (hgrp_none : ∀ i, grp i = none ↔ S.aCoeff i = 0) (hrep_grp : ∀ j, grp (rep j) = some j)
    (hrep_dist : ∀ j₁ j₂, j₁ ≠ j₂ →
      (S.c0Coeff (rep j₁), S.aCoeff (rep j₁)) ≠ (S.c0Coeff (rep j₂), S.aCoeff (rep j₂)) ∧
      (S.c0Coeff (rep j₁), S.aCoeff (rep j₁)) ≠ (-S.c0Coeff (rep j₂), -S.aCoeff (rep j₂)))
    (hε_act : ∀ i j, grp i = some j → ε i = 1 ∨ ε i = -1)
    (hσ_cos : ∀ i, σ_cos i = 1 ∨ σ_cos i = -1)
    (hEx_rel : ∀ i j, grp i = some j →
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x i)) =
        algebraMap S.k (MeroGerm z₀) (σ_cos i : S.k) *
          (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x (rep j)))) ^ (ε i)) :
    ∀ j₀ : Fin g, ∃ y : Fin S.r → ℚ, ∀ i : Fin S.N,
      ((if grp i = some j₀ then ε i else 0 : ℤ) : ℚ) = ∑ l : Fin S.r, (S.P i l : ℚ) * y l := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have : CharZero S.k := charZero_of_injective_algebraMap (algebraMap ℂ S.k).injective
  let E_x : Fin S.N → MeroGerm z₀ := fun i => ι (holoGermExpI (S.x i))
  let E_u : Fin S.r → MeroGerm z₀ := fun l => ι (holoGermExpI (S.u l))
  let C_m : Fin S.N → MeroGerm z₀ := fun i => ι (S.K_holo i) * ι (holoGermCos (S.x i))
  let I_k : S.k := algebraMap ℂ S.k Complex.I
  have hI_k : I_k ^ 2 = -1 := by dsimp only [I_k]; rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hEx_monom : ∀ i, E_x i =
      algebraMap S.k (MeroGerm z₀) ⟨ι (holoGermExpI (S.x₀ i)), S.hEx₀_mem i⟩ *
        ∏ l : Fin S.r, (E_u l) ^ (S.P i l) := fun i => by
    dsimp only [E_x, E_u]; rw [S.hx_decomp i, holoGermExpI_add, map_mul, holoGermExpI_sum_zsmul, mul_comm]; rfl
  have hsin : ∀ i, E_x i - (E_x i)⁻¹ =
      algebraMap S.k (MeroGerm z₀) (2 * I_k) *
        (algebraMap S.k (MeroGerm z₀) (S.c0Coeff i) +
          ∑ l : Fin S.r, algebraMap S.k (MeroGerm z₀) (S.aCoeff i l) * ι (S.u l)) := fun i => by
    have h2I : algebraMap S.k (MeroGerm z₀) (2 * I_k) = algebraMap ℂ (MeroGerm z₀) (2 * Complex.I) := by
      rw [map_mul, map_ofNat, map_mul, map_ofNat]; rfl
    rw [← crs_sin_eq_affine S i, meroGerm_expI_inv, holoGermSin, ι.map_mul, ι.map_sub,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀), h2I,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), map_one, one_mul]
  have hcos : ∀ i, E_x i + (E_x i)⁻¹ =
      algebraMap S.k (MeroGerm z₀) 2 * (C_m i / algebraMap S.k (MeroGerm z₀) (S.Kval i)) := fun i => by
    have hdiv : C_m i / algebraMap S.k (MeroGerm z₀) (S.Kval i) = ι (holoGermCos (S.x i)) :=
      mul_div_cancel_left₀ _ fun h0 => S.Kval_ne_zero i (Subtype.ext h0)
    have h2 : algebraMap S.k (MeroGerm z₀) 2 = algebraMap ℂ (MeroGerm z₀) 2 := by rw [map_ofNat, map_ofNat]
    rw [hdiv, meroGerm_expI_inv, holoGermCos, ι.map_mul, ι.map_add,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀), h2,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_mul]
  exact signedIndicator_mem_range_P (k := S.k) (M := MeroGerm z₀) hI_k S.hu_ind S.P S.Kval
    S.Kval_ne_zero S.c0Coeff S.aCoeff C_m E_x (fun i => meroGerm_expI_ne_zero (S.x i))
    E_u (fun l => meroGerm_expI_ne_zero (S.u l)) S.hEu_alg
    (fun i => ⟨ι (holoGermExpI (S.x₀ i)), S.hEx₀_mem i⟩)
    (fun i h0 => meroGerm_expI_ne_zero (S.x₀ i) (congrArg Subtype.val h0))
    hEx_monom hsin hcos rep grp ε hgrp_none hrep_grp hrep_dist
    (fun i j hij => ⟨hε_act i j hij, (σ_cos i : S.k),
      intCast_ne_zero_of_pm_one (hσ_cos i), hEx_rel i j hij⟩)

/-- **Master Active Group Classification Theorem (`R08` L71–85)**:
Every `CyclicRelativeSystem z₀` admits an `ActiveGroupData S`. -/
theorem classify_active_groups {z₀ : ℂ} (S : CyclicRelativeSystem z₀) :
    Nonempty (ActiveGroupData S) := by
  classical
  let key : Fin S.N → S.k × (Fin S.r → S.k) := fun i => (S.c0Coeff i, S.aCoeff i)
  let negKey : S.k × (Fin S.r → S.k) → S.k × (Fin S.r → S.k) := fun p => (-p.1, -p.2)
  let keySet : Fin S.N → Finset (S.k × (Fin S.r → S.k)) := fun i => {key i, negKey (key i)}
  let actFinset : Finset (Fin S.N) := Finset.univ.filter fun i => S.aCoeff i ≠ 0
  let grpSet : Finset (Finset (S.k × (Fin S.r → S.k))) := actFinset.image keySet
  let g := grpSet.card
  let eGrp : Fin g ≃ grpSet := (Fintype.equivFinOfCardEq (by simp [g])).symm
  have hrep_ex : ∀ j : Fin g, ∃ i : Fin S.N, S.aCoeff i ≠ 0 ∧ keySet i = (eGrp j).1 := fun j => by
    obtain ⟨i, hi, hki⟩ := Finset.mem_image.mp (eGrp j).2
    exact ⟨i, (Finset.mem_filter.mp hi).2, hki⟩
  choose rep hrep_act hrep_key using hrep_ex
  let grp : Fin S.N → Option (Fin g) := fun i =>
    if h : S.aCoeff i ≠ 0 then
      some (eGrp.symm ⟨keySet i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩⟩)
    else none
  have hgrp_none : ∀ i : Fin S.N, grp i = none ↔ S.aCoeff i = 0 := fun i => by
    dsimp only [grp]; split_ifs with h
    · exact Iff.intro (fun hc => nomatch hc) (fun h0 => (h h0).elim)
    · push Not at h; exact Iff.intro (fun _ => h) (fun _ => rfl)
  have hrep_grp : ∀ j : Fin g, grp (rep j) = some j := fun j => by
    dsimp only [grp]; rw [dite_eq_left (hrep_act j)]; congr 1
    apply eGrp.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext (hrep_key j)
  have hgrp_key : ∀ i j, grp i = some j → key i = key (rep j) ∨ key i = negKey (key (rep j)) :=
    fun i j hij => by
      dsimp only [grp] at hij; split_ifs at hij with ha
      have heq : keySet i = keySet (rep j) := by
        simpa [hrep_key j] using congrArg (fun x => (eGrp x).1) (Option.some.inj hij)
      simpa [keySet] using (heq ▸ Finset.mem_insert_self (key i) _ : key i ∈ keySet (rep j))
  have hrep_dist : ∀ j₁ j₂ : Fin g, j₁ ≠ j₂ →
      key (rep j₁) ≠ key (rep j₂) ∧ key (rep j₁) ≠ negKey (key (rep j₂)) := fun j₁ j₂ hne => by
    have hks_ne : keySet (rep j₁) ≠ keySet (rep j₂) := fun h => hne (eGrp.injective (Subtype.ext (by
      rw [← hrep_key j₁, ← hrep_key j₂, h])))
    refine ⟨fun h => hks_ne (by simp [keySet, h]), fun h => hks_ne ?_⟩
    ext p; simp only [keySet, Finset.mem_insert, Finset.mem_singleton, h, negKey, neg_neg]; tauto
  have hsign_ex : ∀ i : Fin S.N, ∃ (s_sin σ_cos : ℤ),
      (s_sin = 1 ∨ s_sin = -1) ∧ (σ_cos = 1 ∨ σ_cos = -1) ∧
      (∀ j : Fin g, grp i = some j →
        (i = rep j → s_sin = 1 ∧ σ_cos = 1) ∧
        S.c0Coeff i = (s_sin : S.k) * S.c0Coeff (rep j) ∧
        (∀ l, S.aCoeff i l = (s_sin : S.k) * S.aCoeff (rep j) l) ∧
        algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x i)) =
          algebraMap S.k (MeroGerm z₀) (σ_cos : S.k) *
            (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (S.x (rep j)))) ^ (σ_cos * s_sin)) :=
    fun i => by
      cases hgi : grp i with
      | none => exact ⟨1, 1, Or.inl rfl, Or.inl rfl, fun _ h => nomatch h⟩
      | some j =>
        have hsin_s : ∃ s_sin : ℤ, (s_sin = 1 ∨ s_sin = -1) ∧ (i = rep j → s_sin = 1) ∧
            S.c0Coeff i = (s_sin : S.k) * S.c0Coeff (rep j) ∧
            (∀ l, S.aCoeff i l = (s_sin : S.k) * S.aCoeff (rep j) l) := by
          by_cases hsame : key i = key (rep j)
          · exact ⟨1, Or.inl rfl, fun _ => rfl, by simpa using congrArg Prod.fst hsame,
              fun l => by simpa using congrFun (congrArg Prod.snd hsame) l⟩
          · have hneg := (hgrp_key i j hgi).resolve_left hsame
            exact ⟨-1, Or.inr rfl, fun heq => (hsame (by rw [heq])).elim,
              by simpa [negKey] using congrArg Prod.fst hneg,
              fun l => by simpa [negKey] using congrFun (congrArg Prod.snd hneg) l⟩
        obtain ⟨s_sin, hs_sin, hs_rep, hc0_eq, ha_eq⟩ := hsin_s
        obtain ⟨σ_cos, hσ_cos, hσ_rep, hEx_eq⟩ := crs_expI_rel_of_sin_sign S hs_sin hc0_eq ha_eq
        refine ⟨s_sin, σ_cos, hs_sin, hσ_cos, fun j' hj' => ?_⟩
        obtain rfl : j = j' := Option.some.inj hj'
        exact ⟨fun heq => ⟨hs_rep heq, hσ_rep heq⟩, hc0_eq, ha_eq, hEx_eq⟩
  choose s_sin σ_cos hs_sin hσ_cos hsign_spec using hsign_ex
  let ε : Fin S.N → ℤ := fun i => σ_cos i * s_sin i
  have hε_act : ∀ i j, grp i = some j → ε i = 1 ∨ ε i = -1 := fun i _ _ => by
    dsimp only [ε]; rcases hσ_cos i with h1 | h1 <;> rcases hs_sin i with h2 | h2 <;> simp [h1, h2]
  have hε_rep : ∀ j : Fin g, ε (rep j) = 1 := fun j => by
    have ⟨h1, h2⟩ := (hsign_spec (rep j) j (hrep_grp j)).1 rfl; simp [ε, h1, h2]
  have he_mem := crs_signedIndicator_mem S rep grp ε σ_cos hgrp_none hrep_grp hrep_dist hε_act
    hσ_cos (fun i j hij => (hsign_spec i j hij).2.2.2)
  have hactive_row : ∀ i j, grp i = some j → ∀ l : Fin S.r, S.P i l = ε i * S.P (rep j) l :=
    fun i j hij => by
      have hEx := (hsign_spec i j hij).2.2.2
      rw [map_intCast_sub S.k (σ_cos i)] at hEx; exact row_eq_eps_mul_of_expI_rel S hEx
  obtain ⟨hσ_one, heq3⟩ := crs_even_shifts_of_mem S rep grp s_sin σ_cos hs_sin hσ_cos hrep_act
    hrep_grp hε_rep (fun i j hij => (hsign_spec i j hij).2.2.1) he_mem hactive_row
  refine ⟨⟨g, rep, grp, ε, hgrp_none, hrep_grp, hε_rep, hε_act, he_mem, hactive_row, heq3,
    fun i j hij => ?_, ?_⟩⟩
  · have hσ1 : σ_cos i = 1 := hσ_one j i hij
    have hEx := (hsign_spec i j hij).2.2.2
    rw [map_intCast_sub S.k (σ_cos i), hσ1, Int.cast_one, map_one, one_mul, one_mul] at hEx
    have hεi : ε i = s_sin i := by dsimp only [ε]; rw [hσ1, one_mul]
    rw [hεi]; exact crs_phase_sync_of_expI S (hεi ▸ hε_act i j hij) hEx
  · exact distinct_active_reps_ratIndep (fun i l => (S.P i l : ℚ)) rep grp (fun i => (ε i : ℚ))
      hrep_grp (fun j => by rw [hε_rep j]; norm_num) (fun j₀ => by
        obtain ⟨y, hy⟩ := he_mem j₀
        exact ⟨y, fun i => by have := hy i; split_ifs at this ⊢ <;> simpa using this⟩)

end CyclicRelativeSystem

end SmallParameterStandardMap.Rigidity.R08
