module

public import SmallParameterStandardMap.Rigidity.R08.Step1a_KaehlerTranscendence
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Track 5 (`R08`, Stage 1b, `≤ 600` lines): Abstract Differential-Field Ax Exponential Inequality

Proves the one-variable Ax exponential transcendence lower bound (`R08` L32–44) in an abstract
differential field `(M, δ)` with constant field `k = ker δ` of characteristic zero:
if `u_1, ..., u_r ∈ M` (`r > 0`) satisfy `δ (∑ m_j u_j) ≠ 0` for all `m ∈ ℤ^r \ {0}` and
`v_j ∈ Mˣ` satisfy `δ v_j = α • δ u_j * v_j` (`α ∈ kˣ`), then `r + 1 ≤ trdeg k k(u, v)`.
-/
set_option autoImplicit false
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Polynomial
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin LaurentSeries

section LinearHelpers

private lemma eq_zero_of_sum_mul_eq_zero_of_linearIndependent
    {K M ι : Type*} [Field K] [Field M] [Algebra K M] [Fintype ι] [DecidableEq ι] {h : ℕ}
    {R : ι → Fin h → K} (hli : LinearIndependent K R)
    {d : ι → M} (hd : ∀ l : Fin h, ∑ j : ι, d j * algebraMap K M (R j l) = 0) :
    ∀ j : ι, d j = 0 := by
  let f : (ι → K) →ₗ[K] (Fin h → K) :=
    { toFun := fun c l => ∑ j : ι, c j * R j l
      map_add' := fun a b => by ext l; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro c hc
    exact funext (Fintype.linearIndependent_iff.mp hli c (by
      ext l; simpa [f, Finset.sum_apply, smul_eq_mul] using congrFun hc l))
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  let A : ι → Fin h → K := fun i l => g (Pi.single l (1 : K)) i
  have hRA : ∀ i j : ι, ∑ l : Fin h, R j l * A i l = if i = j then 1 else 0 := fun i j => by
    have hfj : f (Pi.single j (1 : K)) = R j := by ext l; simp [f, Pi.single_apply]
    have hgi : g (R j) i = (Pi.single j (1 : K) : ι → K) i := by
      rw [← hfj]; exact congrFun (LinearMap.congr_fun hg (Pi.single j (1 : K))) i
    have hdecomp : R j = ∑ l : Fin h, R j l • Pi.single l (1 : K) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum, Finset.sum_apply] at hgi
    simpa [A, Pi.single_apply, smul_eq_mul] using hgi
  intro i
  calc d i = ∑ j : ι, d j * algebraMap K M (if i = j then 1 else 0) := by simp [apply_ite]
    _ = ∑ j : ι, d j * ∑ l : Fin h, algebraMap K M (R j l) * algebraMap K M (A i l) :=
        Finset.sum_congr rfl fun j _ => by rw [← hRA i j, map_sum]; simp only [map_mul]
    _ = ∑ l : Fin h, (∑ j : ι, d j * algebraMap K M (R j l)) * algebraMap K M (A i l) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = 0 := by simp [hd]

private lemma exists_nonzero_left_kernel_of_le
    {K M : Type*} [Field K] [Field M] [Algebra K M] {r h : ℕ} (hle : h ≤ r)
    (R : Fin r → Fin h → K) (δt : Fin h → M) (hδt : δt ≠ 0)
    (hkill : ∀ j : Fin r, ∑ l : Fin h, algebraMap K M (R j l) * δt l = 0) :
    ∃ b : Fin r → K, b ≠ 0 ∧ ∀ l : Fin h, ∑ j : Fin r, b j * R j l = 0 := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · let T : (Fin r → K) →ₗ[K] (Fin h → K) :=
      { toFun := fun b l => ∑ j : Fin r, b j * R j l
        map_add' := fun a b => by ext l; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s a => by
          ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    have hnot_inj : ¬ Function.Injective T := fun hinj => by
      have hcard := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fin_fun] at hcard; omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
    obtain ⟨b, hb_ker, hb_ne⟩ := hnot_inj
    exact ⟨b, hb_ne, fun l => congrFun hb_ker l⟩
  · let RM : Matrix (Fin h) (Fin h) M := Matrix.of fun j l => algebraMap K M (R j l)
    have hdetM : RM.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨δt, hδt, by
      ext j; simpa [RM, Matrix.mulVec, dotProduct] using hkill j⟩
    have hdet : (Matrix.of R).det = 0 := (algebraMap K M).injective (by
      have hm : algebraMap K M (Matrix.of R).det = RM.det := by
        rw [RingHom.map_det (algebraMap K M) (Matrix.of R)]; rfl
      rw [hm, hdetM, map_zero])
    obtain ⟨b, hb_ne, hb_kill⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := (Matrix.of R).transpose)).mpr
        (by rw [Matrix.det_transpose, hdet])
    exact ⟨b, hb_ne, fun l => by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hb_kill l⟩

end LinearHelpers

section DifferentialRelation

variable {k M : Type*} [Field k] [Field M] [CharZero k] [Algebra k M]

private def restrictDeriv (K : IntermediateField k M) (δ : Derivation k M M) :
    Derivation k K M where
  toFun x := δ (x : M)
  map_add' x y := δ.map_add x y
  map_smul' c x := δ.map_smul c (x : M)
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' x y := δ.leibniz (x : M) (y : M)

private lemma derivation_aeval_eq_zero_mul {K : Type*} [Field K] [Algebra k K] [Algebra K M]
    [IsScalarTower k K M] (D : Derivation k K M) (P : k[X]) (x : K) :
    D (Polynomial.aeval x P) = algebraMap K M (Polynomial.aeval x P.derivative) * D x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      ← Algebra.smul_def, D.map_smul, D.leibniz_pow]
    cases n with
    | zero => simp
    | succ d =>
      simp only [Nat.add_sub_cancel, Algebra.smul_def, map_mul, map_natCast, map_pow,
        ← IsScalarTower.algebraMap_apply k K M]
      rw [show algebraMap ℕ M (d + 1) = ((d + 1 : ℕ) : M) from rfl]; ring

private lemma partialDer_logDeriv_symm {K : Type*} [Field K] [Algebra k K] {h : ℕ}
    {t : Fin h → K} (ht : IsTranscendenceBasis k t) (α : k)
    (u v : K) (hv : v ≠ 0) (l l' : Fin h) :
    partialDer ht l' (partialDer ht l v / v - algebraMap k K α * partialDer ht l u) =
      partialDer ht l (partialDer ht l' v / v - algebraMap k K α * partialDer ht l' u) := by
  have h1 : partialDer ht l' (partialDer ht l v / v) = partialDer ht l (partialDer ht l' v / v) := by
    rw [derivation_div _ _ hv, derivation_div _ _ hv, partialDer_comm ht l' l v,
      mul_comm (partialDer ht l v)]
  have h2 : partialDer ht l' (algebraMap k K α * partialDer ht l u) =
      partialDer ht l (algebraMap k K α * partialDer ht l' u) := by
    rw [← Algebra.smul_def, ← Algebra.smul_def, (partialDer ht l').map_smul,
      (partialDer ht l).map_smul, partialDer_comm ht l' l u]
  rw [map_sub, map_sub, h1, h2]

private lemma exists_const_relation_of_trdeg_le
    (δ : Derivation k M M) (hker : ∀ x : M, δ x = 0 → ∃ c : k, x = algebraMap k M c)
    {α : k} {r h : ℕ} (hr : 0 < r) (hle : h ≤ r)
    (u v : Fin r → M) (hv : ∀ j, v j ≠ 0)
    (hdiff : ∀ j, δ (v j) = algebraMap k M α * δ (u j) * v j)
    (hind : ∀ m : Fin r → ℤ, m ≠ 0 → δ (∑ j : Fin r, (m j : M) * u j) ≠ 0)
    (K : IntermediateField k M) (huK : ∀ j, u j ∈ K) (hvK : ∀ j, v j ∈ K)
    {t : Fin h → K} (ht : IsTranscendenceBasis k t) :
    ∃ c : Fin r → k, c ≠ 0 ∧ ∀ D : Derivation k K K,
      ∑ j : Fin r, c j • (D ⟨v j, hvK j⟩ / ⟨v j, hvK j⟩ -
        algebraMap k K α * D ⟨u j, huK j⟩) = 0 := by
  classical
  let uK : Fin r → K := fun j => ⟨u j, huK j⟩
  let vK : Fin r → K := fun j => ⟨v j, hvK j⟩
  have hvK_ne : ∀ j, vK j ≠ 0 := fun j h0 => hv j (congrArg Subtype.val h0)
  let δK : Derivation k K M := restrictDeriv K δ
  let δt : Fin h → M := fun l => δ (t l : M)
  have hδK_eq : ∀ x : K, δ (x : M) = ∑ l : Fin h, (partialDer ht l x : M) * δt l := fun x => by
    simpa [δK, restrictDeriv, δt, Algebra.smul_def] using derivation_eq_sum_partialDer ht δK x
  have hδt_ne : δt ≠ 0 := by
    intro h0
    let j₀ : Fin r := ⟨0, hr⟩
    have hu0 : δ (u j₀) = 0 := by
      have hx := hδK_eq (uK j₀); simp [uK, h0] at hx; exact hx
    exact hind (Pi.single j₀ (1 : ℤ))
      (fun hz => (one_ne_zero (α := ℤ)) (by simpa using congrFun hz j₀))
      (by simpa [Pi.single_apply, apply_ite] using hu0)
  let R : Fin r → Fin h → K :=
    fun j l => partialDer ht l (vK j) / vK j - algebraMap k K α * partialDer ht l (uK j)
  have hkill : ∀ j : Fin r, ∑ l : Fin h, (R j l : M) * δt l = 0 := fun j => by
    have hsum : (∑ l : Fin h, (R j l : M) * δt l) =
        (∑ l : Fin h, (partialDer ht l (vK j) : M) * δt l) / v j -
          algebraMap k M α * ∑ l : Fin h, (partialDer ht l (uK j) : M) * δt l := by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      change ((partialDer ht l (vK j) : M) / v j -
        algebraMap k M α * (partialDer ht l (uK j) : M)) * δt l = _
      rw [div_eq_mul_inv]; ring
    rw [hsum, ← hδK_eq (vK j), ← hδK_eq (uK j)]
    change δ (v j) / v j - algebraMap k M α * δ (u j) = 0
    rw [hdiff j, mul_div_cancel_right₀ _ (hv j), sub_self]
  let P_dep : ℕ → Prop := fun s =>
    ∃ b : Fin r → K, b ≠ 0 ∧ (Finset.univ.filter fun j => b j ≠ 0).card = s ∧
      ∀ l : Fin h, ∑ j : Fin r, b j * R j l = 0
  have hex : ∃ s, P_dep s := by
    obtain ⟨b, hb_ne, hb_rel⟩ := exists_nonzero_left_kernel_of_le hle R δt hδt_ne hkill
    exact ⟨_, b, hb_ne, rfl, hb_rel⟩
  let s_min := Nat.find hex
  obtain ⟨b₀, hb₀_ne, hb₀_card, hb₀_rel⟩ := Nat.find_spec hex
  have hmin : ∀ b : Fin r → K, b ≠ 0 → (∀ l : Fin h, ∑ j : Fin r, b j * R j l = 0) →
      s_min ≤ (Finset.univ.filter fun j => b j ≠ 0).card :=
    fun b hb hrel => Nat.find_min' hex ⟨b, hb, rfl, hrel⟩
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin r, b₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hb₀_ne (funext hall)
  let b : Fin r → K := fun j => b₀ j / b₀ j₀
  have hb_j₀ : b j₀ = 1 := div_self hj₀_ne
  have hb_rel : ∀ l : Fin h, ∑ j : Fin r, b j * R j l = 0 := fun l => by
    have h1 : (∑ j : Fin r, (b₀ j / b₀ j₀) * R j l) = (∑ j : Fin r, b₀ j * R j l) * (b₀ j₀)⁻¹ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]; ring
    rw [h1, hb₀_rel l, zero_mul]
  have hb_supp : (Finset.univ.filter fun j => b j ≠ 0) = (Finset.univ.filter fun j => b₀ j ≠ 0) := by
    ext j; simp [b, div_eq_zero_iff, hj₀_ne]
  have hδR_sum : ∀ l' : Fin h, ∑ j : Fin r, (b j : M) * δ (R j l' : M) = 0 := fun l' => by
    have h0 : ∑ l : Fin h, (partialDer ht l' (∑ j : Fin r, b j * R j l) : M) * δt l = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hb_rel l, map_zero]; simp
    have hterm : ∀ l : Fin h, (partialDer ht l' (∑ j : Fin r, b j * R j l) : M) * δt l =
        (∑ j : Fin r, (partialDer ht l' (b j) : M) * ((R j l : M) * δt l)) +
          ∑ j : Fin r, (b j : M) * ((partialDer ht l (R j l') : M) * δt l) := fun l => by
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(partialDer ht l').leibniz, smul_eq_mul, smul_eq_mul,
        partialDer_logDeriv_symm ht α (uK j) (vK j) (hvK_ne j) l l']
      simp only [AddMemClass.coe_add, MulMemClass.coe_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib] at h0
    have hsw1 : (∑ l : Fin h, ∑ j : Fin r, (partialDer ht l' (b j) : M) * ((R j l : M) * δt l)) = 0 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hkill, mul_zero, Finset.sum_const_zero]
    have hsw2 : (∑ l : Fin h, ∑ j : Fin r, (b j : M) * ((partialDer ht l (R j l') : M) * δt l)) =
        ∑ j : Fin r, (b j : M) * δ (R j l' : M) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← hδK_eq]
    rw [hsw1, zero_add, hsw2] at h0; exact h0
  have hδb_rel : ∀ l' : Fin h, ∑ j : Fin r, δ (b j : M) * (R j l' : M) = 0 := fun l' => by
    have h0 := congrArg δ (show (∑ j : Fin r, (b j : M) * (R j l' : M)) = 0 by
      simpa [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] using congrArg Subtype.val (hb_rel l'))
    rw [map_zero, map_sum] at h0
    have hleib : (∑ j : Fin r, δ ((b j : M) * (R j l' : M))) =
        (∑ j : Fin r, δ (b j : M) * (R j l' : M)) + ∑ j : Fin r, (b j : M) * δ (R j l' : M) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [hleib, hδR_sum l', add_zero] at h0; exact h0
  let s' : Finset (Fin r) := (Finset.univ.filter fun j => b j ≠ 0).erase j₀
  have hli_s' : LinearIndependent K (fun j : s' => R j.1) := by
    rw [Fintype.linearIndependent_iff]; intro g hg; by_contra hne
    let g_ext : Fin r → K := fun j => if hj : j ∈ s' then g ⟨j, hj⟩ else 0
    have hg_ne : g_ext ≠ 0 := fun hz => hne fun j => by
      simpa [g_ext, j.2] using congrFun hz j.1
    have hg_rel : ∀ l : Fin h, ∑ j : Fin r, g_ext j * R j l = 0 := fun l => by
      have h1 : (∑ j : Fin r, g_ext j * R j l) = ∑ j : s', g j * R j.1 l := by
        rw [← Finset.sum_subset (Finset.subset_univ s') (fun j _ hjs => by simp [g_ext, hjs]),
          ← Finset.sum_coe_sort s' (fun j => g_ext j * R j l)]
        exact Finset.sum_congr rfl fun j _ => by simp [g_ext, j.2]
      rw [h1]; simpa [Finset.sum_apply, smul_eq_mul] using congrFun hg l
    have hsub : (Finset.univ.filter fun j => g_ext j ≠ 0) ⊆ s' := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g_ext] at hj
      by_contra hnot; exact hj (by simp [hnot])
    have hcard_lt : (Finset.univ.filter fun j => g_ext j ≠ 0).card < s_min :=
      (Finset.card_le_card hsub).trans_lt <|
        (Finset.card_erase_lt_of_mem (by simp [hb_j₀])).trans_eq (by rw [hb_supp, hb₀_card])
    exact absurd (hmin g_ext hg_ne hg_rel) (not_le_of_gt hcard_lt)
  have hδb_zero_off : ∀ j : Fin r, j ∉ s' → δ (b j : M) = 0 := fun j hj => by
    by_cases hjj₀ : j = j₀
    · rw [hjj₀, hb_j₀]; exact δ.map_one_eq_zero
    · have hbj0 : b j = 0 := by by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hjj₀, by simp [hne]⟩)
      rw [hbj0]; exact map_zero δ
  have hδb_s' : ∀ l : Fin h, ∑ j : s', δ (b j.1 : M) * algebraMap K M (R j.1 l) = 0 := fun l => by
    have h1 : (∑ j : s', δ (b j.1 : M) * (R j.1 l : M)) = ∑ j : Fin r, δ (b j : M) * (R j l : M) := by
      rw [Finset.sum_coe_sort s' (fun j => δ (b j : M) * (R j l : M))]
      exact Finset.sum_subset (Finset.subset_univ s') fun j _ hjs => by
        rw [hδb_zero_off j hjs, zero_mul]
    exact h1.trans (hδb_rel l)
  have hδb_all : ∀ j : Fin r, δ (b j : M) = 0 := fun j =>
    if hj : j ∈ s' then eq_zero_of_sum_mul_eq_zero_of_linearIndependent hli_s' hδb_s' ⟨j, hj⟩
    else hδb_zero_off j hj
  choose c hc using fun j => hker (b j : M) (hδb_all j)
  have hc_K : ∀ j, b j = algebraMap k K (c j) := fun j => Subtype.ext (hc j)
  have hc_ne : c ≠ 0 := fun hc0 => one_ne_zero (hb_j₀.symm.trans (by rw [hc_K j₀, hc0]; simp))
  refine ⟨c, hc_ne, fun D => ?_⟩
  have hD_term : ∀ j, D (vK j) / vK j - algebraMap k K α * D (uK j) =
      ∑ l : Fin h, R j l * D (t l) := fun j => by
    rw [derivation_eq_sum_partialDer ht D (vK j), derivation_eq_sum_partialDer ht D (uK j),
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [R, smul_eq_mul, div_eq_mul_inv]; ring
  calc (∑ j : Fin r, c j • (D (vK j) / vK j - algebraMap k K α * D (uK j)))
      = ∑ j : Fin r, b j * ∑ l : Fin h, R j l * D (t l) :=
          Finset.sum_congr rfl fun j _ => by rw [hD_term j, Algebra.smul_def, hc_K j]
    _ = ∑ l : Fin h, (∑ j : Fin r, b j * R j l) * D (t l) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = 0 := by simp [hb_rel]

end DifferentialRelation

section ResidueContradiction

variable {k M : Type*} [Field k] [Field M] [CharZero k] [Algebra k M]

private noncomputable def ratFuncEquivSimple {E F : Type*} [Field E] [Field F] [Algebra E F]
    {w : F} (hw_tr : Transcendental E w)
    (hF_eq : ∀ x : F, x ∈ IntermediateField.adjoin E ({w} : Set F)) :
    { e : RatFunc E ≃ₐ[E] F // e RatFunc.X = w } := by
  have hpoly_inj : Function.Injective (Polynomial.aeval (R := E) w) := fun P Q hPQ => by
    apply sub_eq_zero.mp; by_contra hne
    exact hw_tr ⟨P - Q, hne, by rw [map_sub, hPQ, sub_self]⟩
  let φ : RatFunc E →ₐ[E] F := IsFractionRing.liftAlgHom (K := RatFunc E)
    (g := Polynomial.aeval (R := E) w) hpoly_inj
  have hφ_X : φ RatFunc.X = w := by
    rw [← RatFunc.algebraMap_X]
    change IsFractionRing.lift hpoly_inj (algebraMap E[X] (RatFunc E) Polynomial.X) = w
    rw [IsFractionRing.lift_algebraMap]; simp
  have hsurj : Function.Surjective φ := fun x =>
    ((IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact ⟨RatFunc.X, hφ_X⟩)) :
      IntermediateField.adjoin E ({w} : Set F) ≤ φ.fieldRange) (hF_eq x)
  exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩, hφ_X⟩

private noncomputable def transportDeriv {E A B : Type*} [Field E] [Field A] [Field B]
    [Algebra E A] [Algebra E B] (e : A ≃ₐ[E] B) (D : Derivation E A A) : Derivation E B B where
  toFun x := e (D (e.symm x))
  map_add' x y := by simp
  map_smul' a x := by
    change e (D (e.symm (a • x))) = a • e (D (e.symm x))
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def, D.map_smul,
      Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
    rw [map_mul, D.leibniz]; simp [smul_eq_mul]

/-- Abstract trace/norm/residue step on a finite extension `K / F` with `e : RatFunc E ≃ₐ[E] F`. -/
private lemma ax_residue_of_equiv_ratFunc
    {k E F K : Type*} [Field k] [Field E] [Field F] [Field K] [CharZero k]
    [Algebra k E] [Algebra k F] [Algebra k K] [Algebra E F] [Algebra E K] [Algebra F K]
    [IsScalarTower k E F] [IsScalarTower k E K] [IsScalarTower k F K] [IsScalarTower E F K]
    [FiniteDimensional F K] {r : ℕ} {α : k} (c : Fin r → k) (m : Fin r → ℤ)
    (uK vK : Fin r → K) (hvK_ne : ∀ j, vK j ≠ 0)
    (e : RatFunc E ≃ₐ[E] F) (wF : F) (heX : e RatFunc.X = wF)
    (hw_eq : algebraMap F K wF = ∏ j : Fin r, (vK j) ^ (m j))
    (dw_E : Derivation E K K) (hdw_X : dw_E (algebraMap F K wF) = 1)
    (hrel : ∑ j : Fin r, c j • (dw_E (vK j) / vK j - algebraMap k K α * dw_E (uK j)) = 0) :
    ∃ h : Fin r → ℤ, (∑ j : Fin r, c j * (h j : k)) = 0 ∧ (∑ j : Fin r, m j * h j) ≠ 0 := by
  let D_F : Derivation E F F := transportDeriv e (ratFuncDeriv E)
  have hDF_comm : ∀ x : F, dw_E (algebraMap F K x) = algebraMap F K (D_F x) := fun x => by
    have hX : dw_E (algebraMap F K (e RatFunc.X)) = algebraMap F K (D_F (e RatFunc.X)) := by
      have h2 : D_F wF = 1 := by
        change e (ratFuncDeriv E (e.symm wF)) = 1
        rw [← heX, AlgEquiv.symm_apply_apply, ratFuncDeriv_X, map_one]
      rw [heX, hdw_X, h2, map_one]
    have hOnP : ∀ P : E[X],
        dw_E (algebraMap F K (e (algebraMap E[X] (RatFunc E) P))) =
          algebraMap F K (D_F (e (algebraMap E[X] (RatFunc E) P))) := fun P => by
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n a =>
        have ha : (algebraMap E[X] (RatFunc E) (Polynomial.monomial n a)) =
            algebraMap E (RatFunc E) a * (RatFunc.X ^ n) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X]; rfl
        rw [ha, map_mul, map_mul, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply E F K,
          ← Algebra.smul_def, ← Algebra.smul_def, dw_E.map_smul, D_F.map_smul,
          Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E F K]
        congr 1
        rw [map_pow, map_pow, dw_E.leibniz_pow, D_F.leibniz_pow, smul_eq_mul, smul_eq_mul,
          map_nsmul, map_mul, map_pow, hX]
    obtain ⟨f, rfl⟩ := e.surjective x
    refine RatFunc.induction_on' f fun P Q hQ => ?_
    rw [RatFunc.mk_eq_div]
    have hQ_rf : algebraMap E[X] (RatFunc E) Q ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective E)).mpr hQ
    have hQ_F : e (algebraMap E[X] (RatFunc E) Q) ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hQ_rf
    have hQ_K : algebraMap F K (e (algebraMap E[X] (RatFunc E) Q)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F K).injective).mpr hQ_F
    rw [map_div₀, map_div₀, derivation_div dw_E _ hQ_K, derivation_div D_F _ hQ_F,
      map_div₀, map_sub, map_mul, map_mul, map_pow, hOnP P, hOnP Q]
  have htr0 := congrArg (Algebra.trace F K) hrel
  rw [map_zero, map_sum] at htr0
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have htr_eq : (∑ j : Fin r, c j • (D_F (Algebra.norm F (vK j)) / Algebra.norm F (vK j) -
      algebraMap k F α * D_F (Algebra.trace F K (uK j)))) = 0 := by
    have hstep : ∀ j : Fin r,
        Algebra.trace F K (c j • (dw_E (vK j) / vK j - algebraMap k K α * dw_E (uK j))) =
          c j • (D_F (Algebra.norm F (vK j)) / Algebra.norm F (vK j) -
            algebraMap k F α * D_F (Algebra.trace F K (uK j))) := fun j => by
      have hcF : algebraMap k K (c j) = algebraMap F K (algebraMap k F (c j)) :=
        IsScalarTower.algebraMap_apply k F K (c j)
      have hαF : algebraMap k K α = algebraMap F K (algebraMap k F α) :=
        IsScalarTower.algebraMap_apply k F K α
      rw [Algebra.smul_def, hcF, ← Algebra.smul_def, map_smul, map_sub,
        trace_logDeriv_eq_norm_logDeriv D_F dw_E hDF_comm (hvK_ne j),
        hαF, ← Algebra.smul_def, map_smul, trace_derivation_comm D_F dw_E hDF_comm (uK j)]
      simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    simpa [hstep] using htr0
  let ι_L : F →+* E⸨X⸩ := (ratFuncToLaurent E).comp e.symm.toRingHom
  have hι_DF : ∀ y : F, ι_L (D_F y) = LaurentSeries.derivative E (ι_L y) := fun y => by
    change ratFuncToLaurent E (e.symm (e (ratFuncDeriv E (e.symm y)))) = _
    rw [AlgEquiv.symm_apply_apply, map_ratFuncDeriv]; rfl
  have hι_norm_ne : ∀ j, ι_L (Algebra.norm F (vK j)) ≠ 0 := fun j =>
    (map_ne_zero_iff _ ι_L.injective).mpr ((Algebra.norm_eq_zero_iff (R := F)).not.mpr (hvK_ne j))
  let h : Fin r → ℤ := fun j => (ι_L (Algebra.norm F (vK j))).order
  have hres0 := congrArg (fun z : E⸨X⸩ => z.coeff (-1)) (congrArg ι_L htr_eq)
  rw [map_zero, HahnSeries.coeff_zero, map_sum, HahnSeries.coeff_sum] at hres0
  have hC_coeff : ∀ (a : E) (z : E⸨X⸩), (HahnSeries.C a * z).coeff (-1) = a * z.coeff (-1) :=
    fun a z => by
      have hsm : HahnSeries.C a * z = a • z := by ext n; simp
      rw [hsm, HahnSeries.coeff_smul, smul_eq_mul]
  have hres_term : ∀ j : Fin r,
      (ι_L (c j • (D_F (Algebra.norm F (vK j)) / Algebra.norm F (vK j) -
        algebraMap k F α * D_F (Algebra.trace F K (uK j))))).coeff (-1) =
        algebraMap k E (c j) * (h j : E) := fun j => by
    have hι_c : ∀ a : k, ι_L (algebraMap k F a) = HahnSeries.C (algebraMap k E a) := fun a => by
      change ratFuncToLaurent E (e.symm (algebraMap k F a)) = _
      rw [IsScalarTower.algebraMap_apply k E F a, AlgEquiv.commutes]
      have hrf : algebraMap E (RatFunc E) (algebraMap k E a) =
          algebraMap E[X] (RatFunc E) (Polynomial.C (algebraMap k E a)) := rfl
      rw [hrf, ratFuncToLaurent_algebraMap, Polynomial.coe_C, PowerSeries.coe_C]
    rw [Algebra.smul_def, map_mul, map_sub, map_div₀, map_mul, hι_c (c j), hι_c α,
      hι_DF, hι_DF, hC_coeff, HahnSeries.coeff_sub, hC_coeff,
      laurentDeriv_coeff_neg_one E, mul_zero, sub_zero,
      laurentDeriv_div_coeff_neg_one E (hι_norm_ne j)]
  simp_rw [hres_term] at hres0
  have h_orth : (∑ j : Fin r, c j * (h j : k)) = 0 := (algebraMap k E).injective (by
    simpa [map_sum, map_mul, map_intCast] using hres0)
  have h_dot : (∑ j : Fin r, m j * h j) = (Module.finrank F K : ℤ) := by
    have hprod_norm : (∏ j : Fin r, (ι_L (Algebra.norm F (vK j))) ^ (m j)) =
        (HahnSeries.single 1 (1 : E)) ^ (Module.finrank F K) := by
      have h1 : (∏ j : Fin r, (Algebra.norm F (vK j)) ^ (m j)) =
          Algebra.norm F (algebraMap F K wF) := by
        rw [hw_eq, map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        cases m j with
        | ofNat n => simp [map_pow]
        | negSucc n =>
          simp only [zpow_negSucc]
          exact inv_eq_of_mul_eq_one_right (by
            rw [← map_pow, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ (hvK_ne j)), map_one])
      have h2 : Algebra.norm F (algebraMap F K wF) = wF ^ (Module.finrank F K) :=
        Algebra.norm_algebraMap (R := F) (S := K) wF
      have h3 : ι_L wF = HahnSeries.single 1 (1 : E) := by
        change ratFuncToLaurent E (e.symm wF) = _
        rw [← heX, AlgEquiv.symm_apply_apply, ratFuncToLaurent_X]
      calc (∏ j : Fin r, (ι_L (Algebra.norm F (vK j))) ^ (m j))
          = ι_L (∏ j : Fin r, (Algebra.norm F (vK j)) ^ (m j)) := by
              rw [map_prod]; exact Finset.prod_congr rfl fun j _ => (map_zpow₀ ι_L _ _).symm
        _ = ι_L (wF ^ (Module.finrank F K)) := by rw [h1, h2]
        _ = (HahnSeries.single 1 (1 : E)) ^ (Module.finrank F K) := by rw [map_pow, h3]
    rw [← order_finset_prod_zpow E Finset.univ (fun j => ι_L (Algebra.norm F (vK j))) m
      (fun j _ => hι_norm_ne j), hprod_norm, HahnSeries.order_pow,
      HahnSeries.order_single one_ne_zero, nsmul_eq_mul, mul_one]
  exact ⟨h, h_orth, by rw [h_dot]; exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := F) (M := K)).ne'⟩

private lemma ax_residue_vector_of_int_vec
    (δ : Derivation k M M) {α : k} (hα : α ≠ 0) {r : ℕ}
    (u v : Fin r → M) (hv : ∀ j, v j ≠ 0)
    (hdiff : ∀ j, δ (v j) = algebraMap k M α * δ (u j) * v j)
    (hind : ∀ m : Fin r → ℤ, m ≠ 0 → δ (∑ j : Fin r, (m j : M) * u j) ≠ 0)
    (c : Fin r → k)
    (hrel : ∀ D : Derivation k (IntermediateField.adjoin k (Set.range u ∪ Set.range v))
        (IntermediateField.adjoin k (Set.range u ∪ Set.range v)),
      ∑ j : Fin r, c j • (D ⟨v j, subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩ /
          ⟨v j, subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩ -
        algebraMap k _ α * D ⟨u j, subset_adjoin k _ (Or.inl ⟨j, rfl⟩)⟩) = 0)
    (m : Fin r → ℤ) (hm : m ≠ 0) :
    ∃ h : Fin r → ℤ, (∑ j : Fin r, c j * (h j : k)) = 0 ∧ (∑ j : Fin r, m j * h j) ≠ 0 := by
  classical
  let K := IntermediateField.adjoin k (Set.range u ∪ Set.range v)
  let uK : Fin r → K := fun j => ⟨u j, subset_adjoin k _ (Or.inl ⟨j, rfl⟩)⟩
  let vK : Fin r → K := fun j => ⟨v j, subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩
  have hvK_ne : ∀ j, vK j ≠ 0 := fun j h0 => hv j (congrArg Subtype.val h0)
  let w : K := ∏ j : Fin r, (vK j) ^ (m j)
  have hw_val : (w : M) = ∏ j : Fin r, (v j) ^ (m j) := by
    change K.val (∏ j : Fin r, (vK j) ^ (m j)) = _
    rw [map_prod]; exact Finset.prod_congr rfl fun j _ => map_zpow₀ K.val (vK j) (m j)
  have hδw_ne : δ (w : M) ≠ 0 := by
    have hlog : δ (w : M) / (w : M) = algebraMap k M α * δ (∑ j : Fin r, (m j : M) * u j) := by
      rw [hw_val, derivation_prod_div δ Finset.univ (fun j => (v j) ^ (m j))
        (fun j _ => zpow_ne_zero (m j) (hv j)), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hδm : δ (m j : M) = 0 := by rw [← map_intCast (algebraMap k M), δ.map_algebraMap]
      rw [derivation_zpow δ (hv j) (m j), hdiff j, δ.leibniz, hδm, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero]
      have hvm : (v j) ^ (m j) ≠ 0 := zpow_ne_zero (m j) (hv j)
      have hpow : (v j) ^ (m j - 1) * v j = (v j) ^ (m j) := by
        rw [← zpow_add_one₀ (hv j), sub_add_cancel]
      field_simp [hvm]
      linear_combination (m j : M) * algebraMap k M α * δ (u j) * hpow
    intro h0; rw [h0, zero_div] at hlog
    exact hind m hm ((mul_eq_zero.mp hlog.symm).resolve_left
      ((map_ne_zero_iff _ (algebraMap k M).injective).mpr hα))
  have hw_tr_k : Transcendental k w := by
    intro halg
    have hmin_ne : Polynomial.aeval w (minpoly k w).derivative ≠ 0 := fun h0 => by
      have hcop : IsCoprime (minpoly k w) (minpoly k w).derivative :=
        (minpoly.irreducible halg.isIntegral).separable
      have hder0 : (minpoly k w).derivative = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt
        (minpoly.dvd k w h0) (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos halg.isIntegral).ne')
      rw [hder0, isCoprime_zero_right] at hcop
      exact (minpoly.irreducible halg.isIntegral).not_isUnit hcop
    let δK : Derivation k K M := restrictDeriv K δ
    have h0 := congrArg δK (minpoly.aeval k w)
    rw [map_zero, derivation_aeval_eq_zero_mul δK (minpoly k w) w] at h0
    exact hδw_ne ((mul_eq_zero.mp h0).resolve_left fun h => hmin_ne (Subtype.ext h))
  have hw_indep : AlgebraicIndepOn k id ({w} : Set K) := by
    simpa [AlgebraicIndepOn, algebraicIndependent_singleton_iff] using hw_tr_k
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.univ : Set K)) K :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin (Set.mem_univ x)⟩ :
      Algebra.adjoin k (Set.univ : Set K))⟩
  obtain ⟨B, hwB_sub, _, hB⟩ :=
    exists_isTranscendenceBasis_between ({w} : Set K) Set.univ (Set.subset_univ _) hw_indep
  have hwB : w ∈ B := hwB_sub rfl
  let B' : Set K := B \ {w}
  have hw_not_B' : w ∉ B' := fun h => h.2 rfl
  have hB_eq : insert w B' = B := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hwB]
  let E : IntermediateField k K := IntermediateField.adjoin k B'
  let F : IntermediateField k K := IntermediateField.adjoin k B
  have hEF : E ≤ F := IntermediateField.adjoin.mono k _ _ Set.sdiff_subset
  let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let wF : F := ⟨w, IntermediateField.subset_adjoin k B hwB⟩
  have hw_tr_E : Transcendental E wF := by
    intro halg
    have hB'_ind : AlgebraicIndepOn k id B := hB.1
    rw [← hB_eq, AlgebraicIndepOn.insert_iff hw_not_B'] at hB'_ind
    apply hB'_ind.2
    have halgK : IsAlgebraic E w := by
      obtain ⟨P, hP_ne, hP0⟩ := halg
      have hP0' := congrArg (algebraMap F K) hP0
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at hP0'
      exact ⟨P, hP_ne, hP0'⟩
    have : Algebra.IsAlgebraic (Algebra.adjoin k B') E :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (Algebra.adjoin k B'))
    rw [Set.image_id]; exact halgK.restrictScalars (Algebra.adjoin k B')
  have hF_gen : ∀ x : F, x ∈ IntermediateField.adjoin E ({wF} : Set F) := fun x => by
    let S_K : IntermediateField k K :=
      ((IntermediateField.adjoin E ({wF} : Set F)).restrictScalars k).map F.val
    have hB_le : F ≤ S_K := IntermediateField.adjoin_le_iff.mpr fun b hb => by
      by_cases hbw : b = w
      · subst hbw; exact ⟨wF, IntermediateField.subset_adjoin E {wF} rfl, rfl⟩
      · let bE : E := ⟨b, IntermediateField.subset_adjoin k B' ⟨hb, hbw⟩⟩
        exact ⟨algebraMap E F bE, IntermediateField.algebraMap_mem _ bE, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hB_le x.2
    exact Subtype.ext hyx ▸ hy
  obtain ⟨e, heX⟩ := ratFuncEquivSimple hw_tr_E hF_gen
  have : Algebra.IsAlgebraic F K := by
    have hr : Set.range ((↑) : B → K) = B := Subtype.range_coe
    rw [show F = IntermediateField.adjoin k (Set.range ((↑) : B → K)) by rw [hr]]
    exact hB.isAlgebraic_field
  have : FiniteDimensional F K := by
    let S_gen : Set K := Set.range uK ∪ Set.range vK
    have : Finite S_gen := ((Set.finite_range uK).union (Set.finite_range vK)).to_subtype
    have : FiniteDimensional F (IntermediateField.adjoin F S_gen) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have htop : IntermediateField.adjoin F S_gen = ⊤ := eq_top_iff.mpr fun x _ => by
      have hsub : K ≤ ((IntermediateField.adjoin F S_gen).restrictScalars k).map K.val :=
        IntermediateField.adjoin_le_iff.mpr <| by
          rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨uK j, IntermediateField.subset_adjoin F S_gen (Or.inl ⟨j, rfl⟩), rfl⟩
          · exact ⟨vK j, IntermediateField.subset_adjoin F S_gen (Or.inr ⟨j, rfl⟩), rfl⟩
      obtain ⟨y, hy, hyx⟩ := hsub x.2
      exact Subtype.ext hyx ▸ hy
    exact Module.Finite.equiv (IntermediateField.topEquiv.symm.trans
      (IntermediateField.equivOfEq htop.symm)).toLinearEquiv.symm
  let dw : Derivation k K K := partialDer hB ⟨w, hwB⟩
  have hdw_E : ∀ a : E, dw (algebraMap E K a) = 0 := by
    have hOnB' : Set.EqOn dw (0 : Derivation k K K) B' := fun b hb => by
      have hne : (⟨b, hb.1⟩ : B) ≠ ⟨w, hwB⟩ := fun heq => hb.2 (congrArg Subtype.val heq)
      simpa [dw, hne] using partialDer_apply_basis hB ⟨w, hwB⟩ ⟨b, hb.1⟩
    have : Algebra.FormallyEtale (Algebra.adjoin k B') E :=
      Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Algebra.adjoin k B'))
    let dE : Derivation k E K := restrictDeriv E dw
    have hEq : dE = 0 := derivation_ext_of_formallyEtale (S := Algebra.adjoin k B') (T := E)
      fun s => Derivation.eqOn_adjoin (R := k) hOnB' s.2
    intro a; exact Derivation.congr_fun hEq a
  let dw_E : Derivation E K K :=
    { toFun := dw, map_add' := dw.map_add, map_one_eq_zero' := dw.map_one_eq_zero,
      leibniz' := dw.leibniz,
      map_smul' := fun a x => by
        change dw (algebraMap E K a * x) = algebraMap E K a * dw x
        rw [dw.leibniz, hdw_E a]; simp [smul_eq_mul] }
  have hdw_X : dw_E (algebraMap F K wF) = 1 := by
    simpa [dw_E, dw, wF] using partialDer_apply_basis hB ⟨w, hwB⟩ ⟨w, hwB⟩
  exact ax_residue_of_equiv_ratFunc (k := k) (E := E) (F := F) (K := K) c m uK vK hvK_ne
    e wF heX rfl dw_E hdw_X (hrel dw)

/-- **Abstract One-Variable Ax Exponential Inequality** (`R08` L32–44). -/
theorem ax_exponential_trdeg_ge
    (δ : Derivation k M M) (hker : ∀ x : M, δ x = 0 → ∃ c : k, x = algebraMap k M c)
    {α : k} (hα : α ≠ 0) {r : ℕ} (hr : 0 < r)
    (u v : Fin r → M) (hv : ∀ j, v j ≠ 0)
    (hdiff : ∀ j, δ (v j) = algebraMap k M α * δ (u j) * v j)
    (hind : ∀ m : Fin r → ℤ, m ≠ 0 → δ (∑ j : Fin r, (m j : M) * u j) ≠ 0) :
    ((r + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range u ∪ Set.range v)) := by
  let K := IntermediateField.adjoin k (Set.range u ∪ Set.range v)
  have hFG : K.FG := IntermediateField.fg_adjoin_of_finite ((Set.finite_range u).union (Set.finite_range v))
  have : FinTrdeg k K :=
    ⟨⊤, IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hFG), inferInstance⟩
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k K
  let h := s.card
  let e_fin : Fin h ≃ s := s.equivFin.symm
  let t : Fin h → K := fun l => (e_fin l : K)
  have ht : IsTranscendenceBasis k t := hs.comp_equiv e_fin
  have htrdeg : Algebra.trdeg k K = (h : Cardinal) := by
    have hlift := ht.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_id'] at hlift
    exact hlift.symm
  rw [htrdeg]
  by_contra hlt
  have hle : h ≤ r := by
    have : h < r + 1 := by exact_mod_cast not_le.mp hlt
    omega
  obtain ⟨c, hc_ne, hrel⟩ := exists_const_relation_of_trdeg_le δ hker hr hle u v hv hdiff hind
    K (fun j => subset_adjoin k _ (Or.inl ⟨j, rfl⟩))
      (fun j => subset_adjoin k _ (Or.inr ⟨j, rfl⟩)) ht
  exact hc_ne (funext (eq_zero_of_forall_int_vec_exists_orthog c
    fun m hm => ax_residue_vector_of_int_vec δ hα u v hv hdiff hind c hrel m hm))

end ResidueContradiction

end SmallParameterStandardMap.Rigidity.R08
