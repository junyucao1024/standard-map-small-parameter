module

public import SmallParameterStandardMap.Rigidity.R08.Step3b1b_ExclusionD1

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b1a, `≤ 600` lines): Modified Trace Nonvanishing, Biholomorphic Pullback & Directional Derivations

Three reusable building blocks for `Step3b2b1b_MatchedBlockRigidity`:
1. `matListProdF_modified_trace_order`, `saddleBranch_modified_trace_ne_zero`, and
   `saddleBranch_cos_germ_ne_zero` (`R08` L91, L95): the `A = ∞` Laurent order of a saddle
   branch Jacobian product with any subset of factors replaced by `!![1, 0; 0, 0]` is `n - j` with
   nonzero leading coefficient, so every modified trace and every cosine germ `C_i` is nonzero.
2. `holoGermComp` and `meroGermComp`: injective pullback ring homs along any local biholomorphism
   `φ` (`AnalyticAt ℂ φ z₀`, `deriv φ z₀ ≠ 0`), commuting with `holoGermExpI`, `holoGermSin`,
   `holoGermCos`, `algebraMap ℂ`, and `evalHoloGerm`.
3. `exists_dirDeriv_adjoin_alg`: lifts a directional derivation `u_l ↦ v_l` from `F = k(u)` to any
   algebraic extension `L_alg = F(S_alg)` via `extendDerivationOfFormallyEtale`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators LaurentSeries Polynomial Topology

section ModifiedTraceOrder

/-- Matrix factor for the `A = ∞` modified trace: `stdMatL c` for `some (c, α)`, `!![1, 0; 0, 0]` for `none`. -/
def modRankOneMat {F : Type*} [Field F] : Option (F⸨X⸩ × F) → Matrix (Fin 2) (Fin 2) F⸨X⸩
  | some (c, _) => stdMatL c
  | none => !![(1 : F⸨X⸩), 0; 0, 0]

/-- Generic trace-mapping helper for masked standard matrices (avoids `MeroGerm` `isDefEq` unfolding). -/
lemma matListProdF_modMask_map {R S : Type*} [Field R] [Field S] (φ : R →+* S)
    {n : ℕ} (keep : Fin n → Bool) (c : Fin n → R) :
    φ (matListProdF (List.ofFn fun j : Fin n =>
      if keep j then !![2 + c j, -1; 1, 0] else !![1, 0; 0, 0])).trace =
    (matListProdF (List.ofFn fun j : Fin n =>
      if keep j then !![2 + φ (c j), -1; 1, 0] else !![1, 0; 0, 0])).trace := by
  have htr : φ (matListProdF (List.ofFn fun j : Fin n =>
      if keep j then !![2 + c j, -1; 1, 0] else !![1, 0; 0, 0])).trace =
      ((matListProdF (List.ofFn fun j : Fin n =>
        if keep j then !![2 + c j, -1; 1, 0] else !![1, 0; 0, 0])).map φ).trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, φ.map_add]; rfl
  rw [htr, matListProdF_map_ringHom, List.map_ofFn]
  congr 3; funext j; dsimp only [Function.comp_apply]
  cases keep j <;> (apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
    simp [map_add, map_neg, map_one, map_zero, map_ofNat])

private lemma hahn_coeff_mul_vanish' {F : Type*} [Field F] {a b : F⸨X⸩} {p q : ℤ}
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

/-- Inductive leading-term formula for a product of `stdMatL c` (order `-1`, leading `α • E`) and
`!![1, 0; 0, 0]` (order `0`, leading `1 • E`), where `E = !![1, 0; 0, 0]`. -/
lemma matListProdF_modRankOne_order {F : Type*} [Field F] :
    ∀ (L : List (Option (F⸨X⸩ × F))), L ≠ [] →
      (∀ p ∈ L, ∀ c α, p = some (c, α) → (∀ m : ℤ, m < -1 → c.coeff m = 0) ∧ c.coeff (-1) = α) →
      ∀ r s : Fin 2,
        (∀ m : ℤ, m < -((L.filter Option.isSome).length : ℤ) →
          (matListProdF (L.map modRankOneMat) r s).coeff m = 0) ∧
        (matListProdF (L.map modRankOneMat) r s).coeff (-((L.filter Option.isSome).length : ℤ)) =
          (L.filterMap fun p => p.map Prod.snd).prod * (!![(1 : F), 0; 0, 0] r s) := by
  intro L
  induction L with
  | nil => intro h; exact (h rfl).elim
  | cons hd tl ih =>
    intro _ hspec
    have hE_ord : ∀ (r s : Fin 2),
        (∀ m : ℤ, m < 0 → ((!![(1 : F⸨X⸩), 0; 0, 0] : Matrix (Fin 2) (Fin 2) F⸨X⸩) r s).coeff m = 0) ∧
        ((!![(1 : F⸨X⸩), 0; 0, 0] : Matrix (Fin 2) (Fin 2) F⸨X⸩) r s).coeff 0 =
          !![(1 : F), 0; 0, 0] r s := fun r s => by
      fin_cases r <;> fin_cases s
      · exact ⟨fun m hm => by simp [HahnSeries.coeff_one, hm.ne], by simp [HahnSeries.coeff_one]⟩
      · exact ⟨fun _ _ => by simp, by simp⟩
      · exact ⟨fun _ _ => by simp, by simp⟩
      · exact ⟨fun _ _ => by simp, by simp⟩
    have hM_ord : ∀ (c : F⸨X⸩) (α : F),
        (∀ m : ℤ, m < -1 → c.coeff m = 0) → c.coeff (-1) = α →
        ∀ (r s : Fin 2),
          (∀ m : ℤ, m < -1 → (stdMatL c r s).coeff m = 0) ∧
          (stdMatL c r s).coeff (-1) = α * !![(1 : F), 0; 0, 0] r s := fun c α hlt heq r s => by
      fin_cases r <;> fin_cases s
      · refine ⟨fun m hm => ?_, ?_⟩
        · change ((HahnSeries.C 2 + c : F⸨X⸩)).coeff m = 0
          rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
            hlt m hm, add_zero]
        · change ((HahnSeries.C 2 + c : F⸨X⸩)).coeff (-1) = α * 1
          rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
            heq, zero_add, mul_one]
      · refine ⟨fun m hm => ?_, ?_⟩
        · change (-1 : F⸨X⸩).coeff m = 0; rw [HahnSeries.coeff_neg, HahnSeries.coeff_one]; simp [show m ≠ 0 by omega]
        · change (-1 : F⸨X⸩).coeff (-1) = α * 0; rw [HahnSeries.coeff_neg, HahnSeries.coeff_one]; simp
      · refine ⟨fun m hm => ?_, ?_⟩
        · change (1 : F⸨X⸩).coeff m = 0; rw [HahnSeries.coeff_one]; simp [show m ≠ 0 by omega]
        · change (1 : F⸨X⸩).coeff (-1) = α * 0; rw [HahnSeries.coeff_one]; simp
      · refine ⟨fun _ _ => by simp [stdMatL], by simp [stdMatL]⟩
    cases tl with
    | nil =>
      cases hd with
      | none =>
        intro r s
        simpa [matListProdF, modRankOneMat] using hE_ord r s
      | some p =>
        rcases p with ⟨c, α⟩
        obtain ⟨hlt, heq⟩ := hspec _ (List.mem_cons_self ..) c α rfl
        intro r s
        simpa [matListProdF, modRankOneMat] using hM_ord c α hlt heq r s
    | cons hd2 tl2 =>
      have ihtl := ih (List.cons_ne_nil hd2 tl2) fun p hp => hspec p (List.mem_cons_of_mem hd hp)
      set k_tl : ℤ := (((hd2 :: tl2).filter Option.isSome).length : ℤ)
      set β_tl : F := ((hd2 :: tl2).filterMap fun p => p.map Prod.snd).prod
      set P_tl := matListProdF ((hd2 :: tl2).map modRankOneMat)
      cases hd with
      | none =>
        intro r s
        have hk_eq : -(((none :: hd2 :: tl2).filter Option.isSome).length : ℤ) = 0 + -k_tl := by
          simp [k_tl]
        have hβ_eq : ((none :: hd2 :: tl2).filterMap fun p => p.map Prod.snd).prod = β_tl := rfl
        rw [hk_eq, hβ_eq]
        change (∀ m < 0 + -k_tl, ((!![(1 : F⸨X⸩), 0; 0, 0] * P_tl) r s).coeff m = 0) ∧
          ((!![(1 : F⸨X⸩), 0; 0, 0] * P_tl) r s).coeff (0 + -k_tl) = β_tl * !![(1 : F), 0; 0, 0] r s
        refine ⟨fun m hm => ?_, ?_⟩
        · rw [Matrix.mul_apply, Fin.sum_univ_two, HahnSeries.coeff_add,
            (hahn_coeff_mul_vanish' (hE_ord r 0).1 (ihtl 0 s).1).1 m hm,
            (hahn_coeff_mul_vanish' (hE_ord r 1).1 (ihtl 1 s).1).1 m hm, add_zero]
        · rw [Matrix.mul_apply, Fin.sum_univ_two, HahnSeries.coeff_add,
            (hahn_coeff_mul_vanish' (hE_ord r 0).1 (ihtl 0 s).1).2,
            (hahn_coeff_mul_vanish' (hE_ord r 1).1 (ihtl 1 s).1).2,
            (hE_ord r 0).2, (hE_ord r 1).2, (ihtl 0 s).2, (ihtl 1 s).2]
          fin_cases r <;> fin_cases s <;> simp
      | some p =>
        rcases p with ⟨c, α⟩
        obtain ⟨hlt, heq⟩ := hspec _ (List.mem_cons_self ..) c α rfl
        have hM := hM_ord c α hlt heq
        intro r s
        have hk_eq : -(((some (c, α) :: hd2 :: tl2).filter Option.isSome).length : ℤ) = -1 + -k_tl := by
          simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons,
            Nat.cast_add, Nat.cast_one, k_tl]; ring
        have hβ_eq : ((some (c, α) :: hd2 :: tl2).filterMap fun p => p.map Prod.snd).prod = α * β_tl := by
          simp [β_tl]
        rw [hk_eq, hβ_eq]
        change (∀ m < -1 + -k_tl, ((stdMatL c * P_tl) r s).coeff m = 0) ∧
          ((stdMatL c * P_tl) r s).coeff (-1 + -k_tl) = (α * β_tl) * !![(1 : F), 0; 0, 0] r s
        refine ⟨fun m hm => ?_, ?_⟩
        · rw [Matrix.mul_apply, Fin.sum_univ_two, HahnSeries.coeff_add,
            (hahn_coeff_mul_vanish' (hM r 0).1 (ihtl 0 s).1).1 m hm,
            (hahn_coeff_mul_vanish' (hM r 1).1 (ihtl 1 s).1).1 m hm, add_zero]
        · rw [Matrix.mul_apply, Fin.sum_univ_two, HahnSeries.coeff_add,
            (hahn_coeff_mul_vanish' (hM r 0).1 (ihtl 0 s).1).2,
            (hahn_coeff_mul_vanish' (hM r 1).1 (ihtl 1 s).1).2,
            (hM r 0).2, (hM r 1).2, (ihtl 0 s).2, (ihtl 1 s).2]
          fin_cases r <;> fin_cases s <;> simp

/-- Generic nonvanishing of a masked standard-matrix product trace given an order `-1` Laurent embedding. -/
lemma matListProdF_modMask_ne_zero_of_embed {F K : Type*} [Field F] [Field K]
    (φ : K →+* F⸨X⸩) {n : ℕ} (hn : 0 < n) (keep : Fin n → Bool) (c : Fin n → K) (α : Fin n → F)
    (hα_ne : ∀ j, α j ≠ 0)
    (hφ : ∀ j, (∀ m : ℤ, m < -1 → (φ (c j)).coeff m = 0) ∧ (φ (c j)).coeff (-1) = α j) :
    (matListProdF (List.ofFn fun j : Fin n =>
      if keep j then !![2 + c j, -1; 1, 0] else !![1, 0; 0, 0])).trace ≠ 0 := by
  intro htr0
  let L : List (Option (F⸨X⸩ × F)) :=
    List.ofFn fun j : Fin n => if keep j then some (φ (c j), α j) else none
  have hL_ne : L ≠ [] := by
    intro h; have hl := congrArg List.length h; simp [L] at hl; omega
  have hL_spec : ∀ p ∈ L, ∀ s a, p = some (s, a) →
      (∀ m : ℤ, m < -1 → s.coeff m = 0) ∧ s.coeff (-1) = a := by
    intro p hp s a hpeq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    cases hk : keep j <;> simp only [hk, Bool.false_eq_true, ↓reduceIte] at hpeq
    · cases hpeq
    · injection hpeq with hpair; injection hpair with hs ha
      rw [← hs, ← ha]; exact hφ j
  have hφ_tr : φ (matListProdF (List.ofFn fun j : Fin n =>
      if keep j then !![2 + c j, -1; 1, 0] else !![1, 0; 0, 0])).trace =
      (matListProdF (L.map modRankOneMat)).trace := by
    rw [matListProdF_modMask_map φ keep c]
    congr 2; dsimp only [L]; rw [List.map_ofFn]; congr 1; funext j
    dsimp only [Function.comp_apply]
    have h2eq : (2 : F⸨X⸩) = HahnSeries.C 2 := (map_ofNat HahnSeries.C 2).symm
    cases keep j
    · simp only [Bool.false_eq_true, ↓reduceIte, modRankOneMat]
    · simp only [↓reduceIte, modRankOneMat, stdMatL, h2eq]
  have h00 := matListProdF_modRankOne_order L hL_ne hL_spec 0 0
  have h11 := matListProdF_modRankOne_order L hL_ne hL_spec 1 1
  have hcoeff0 : ((matListProdF (L.map modRankOneMat)).trace).coeff
      (-((L.filter Option.isSome).length : ℤ)) = 0 := by
    rw [← hφ_tr, htr0, map_zero, HahnSeries.coeff_zero]
  rw [Matrix.trace_fin_two, HahnSeries.coeff_add, h00.2, h11.2] at hcoeff0
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_zero, add_zero] at hcoeff0
  have hprod_ne : (L.filterMap fun p => p.map Prod.snd).prod ≠ 0 := by
    apply List.prod_ne_zero; intro h0
    obtain ⟨p, hp, hmap⟩ := List.mem_filterMap.mp h0
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    cases hk : keep j <;> simp only [hk, Bool.false_eq_true, ↓reduceIte] at hmap
    · cases hmap
    · simp only [Option.map_some, Option.some.injEq] at hmap
      exact hα_ne j hmap
  exact hprod_ne hcoeff0

/-- **Modified Trace & Cosine Germ Nonvanishing (`R08` L91, L95)**:
For any `SaddleBranch d` with nonzero schedule entries:
1. Every cosine germ `C_m j` is nonzero in `MeroGerm (b.A₀ : ℂ)`.
2. For any mask `keep : Fin b.n → Bool`, replacing the `keep j = false` factors of the Jacobian
   product by `!![1, 0; 0, 0]` yields a nonzero trace in `MeroGerm (b.A₀ : ℂ)`. -/
theorem saddleBranch_cos_and_modified_trace_ne_zero {d : SineSchedule} (b : SaddleBranch d)
    (hd : ∀ k : ℕ, d.entry k ≠ 0) :
    let z₀ : ℂ := (b.A₀ : ℂ)
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    let A_m := ι (holoGermVar z₀)
    let x : Fin b.n → HoloGerm z₀ :=
      fun j => mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (Metric.mem_ball_self b.hr))
    let C_m : Fin b.n → MeroGerm z₀ := fun j =>
      A_m * algebraMap ℂ (MeroGerm z₀) (d.entry (b.i₀.val + j.val) : ℂ) * ι (holoGermCos (x j))
    (∀ j : Fin b.n, C_m j ≠ 0) ∧
    (∀ keep : Fin b.n → Bool,
      (matListProdF (List.ofFn fun j : Fin b.n =>
        if keep j then !![2 + C_m j, -1; 1, 0] else !![1, 0; 0, 0])).trace ≠ 0) := by
  intro z₀ ι A_m x C_m
  let d_val : Fin b.n → ℂ := fun j => (d.entry (b.i₀.val + j.val) : ℂ)
  have hd_val : ∀ j : Fin b.n, d_val j ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hd _)
  obtain ⟨F_u, K_AC, φ, _, _, hC_mem, _, _, _, _, hφC⟩ :=
    singleScale_laurent_of_cyclic_system x d_val hd_val (saddleBranch_holoGerm_rec b)
  choose σ hσ hlt hlead _ using fun j => hφC j (hC_mem j)
  let α : Fin b.n → F_u := fun j => (σ j : F_u) * algebraMap ℂ F_u (d_val j)
  have hα_ne : ∀ j : Fin b.n, α j ≠ 0 := fun j =>
    mul_ne_zero (by rcases hσ j with h1 | h1 <;> rw [h1] <;> norm_num)
      ((map_ne_zero_iff _ (algebraMap ℂ F_u).injective).mpr (hd_val j))
  refine ⟨fun j h0 => ?_, fun keep htr0 => ?_⟩
  · have hK0 : (⟨C_m j, hC_mem j⟩ : K_AC) = 0 := Subtype.ext h0
    have hl := hlead j
    rw [hK0, map_zero, HahnSeries.coeff_zero] at hl
    exact hα_ne j hl.symm
  · let c_K : Fin b.n → K_AC := fun j => ⟨C_m j, hC_mem j⟩
    have htrK0 : (matListProdF (List.ofFn fun j : Fin b.n =>
        if keep j then !![2 + c_K j, -1; 1, 0] else !![1, 0; 0, 0])).trace = 0 := by
      apply Subtype.ext
      change K_AC.val.toRingHom (matListProdF (List.ofFn fun j : Fin b.n =>
        if keep j then !![2 + c_K j, -1; 1, 0] else !![1, 0; 0, 0])).trace = 0
      rw [matListProdF_modMask_map K_AC.val.toRingHom keep c_K]; exact htr0
    exact matListProdF_modMask_ne_zero_of_embed φ b.hn keep c_K α hα_ne
      (fun j => ⟨hlt j, hlead j⟩) htrK0

end ModifiedTraceOrder

section BiholomorphicPullback

/-- Pullback of holomorphic germs `g ↦ g ∘ φ` along any `AnalyticAt ℂ φ z₀`. -/
def holoGermComp {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) :
    HoloGerm (φ z₀) →+* HoloGerm z₀ where
  toFun g :=
    ⟨g.1.compTendsto φ hφ.continuousAt, by
      rcases g with ⟨_, f, hf, rfl⟩
      exact ⟨fun z => f (φ z), hf.comp hφ, rfl⟩⟩
  map_one' := rfl
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨_, f₁, hf₁, rfl⟩; rcases g₂ with ⟨_, f₂, hf₂, rfl⟩; rfl
  map_zero' := rfl
  map_add' g₁ g₂ := by
    rcases g₁ with ⟨_, f₁, hf₁, rfl⟩; rcases g₂ with ⟨_, f₂, hf₂, rfl⟩; rfl

lemma holoGermComp_mk {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (φ z₀)) :
    holoGermComp hφ (mkHoloGerm f hf) = mkHoloGerm (fun z => f (φ z)) (hf.comp hφ) := rfl

lemma holoGermComp_algebraMap {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (c : ℂ) :
    holoGermComp hφ (algebraMap ℂ (HoloGerm (φ z₀)) c) = algebraMap ℂ (HoloGerm z₀) c := rfl

lemma holoGermComp_var {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) :
    holoGermComp hφ (holoGermVar (φ z₀)) = mkHoloGerm φ hφ := rfl

lemma holoGermComp_eval {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (g : HoloGerm (φ z₀)) :
    evalHoloGerm z₀ (holoGermComp hφ g) = evalHoloGerm (φ z₀) g := by
  rcases g with ⟨_, f, hf, rfl⟩; rfl

lemma holoGermComp_expI {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (g : HoloGerm (φ z₀)) :
    holoGermComp hφ (holoGermExpI g) = holoGermExpI (holoGermComp hφ g) := by
  rcases g with ⟨_, f, hf, rfl⟩; rfl

lemma holoGermComp_sin {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (g : HoloGerm (φ z₀)) :
    holoGermComp hφ (holoGermSin g) = holoGermSin (holoGermComp hφ g) := by
  simp only [holoGermSin, map_mul, map_sub, holoGermComp_algebraMap, holoGermComp_expI, map_neg]

lemma holoGermComp_cos {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (g : HoloGerm (φ z₀)) :
    holoGermComp hφ (holoGermCos g) = holoGermCos (holoGermComp hφ g) := by
  simp only [holoGermCos, map_mul, map_add, holoGermComp_algebraMap, holoGermComp_expI, map_neg]

lemma holoGermComp_injective {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀)
    (hdφ : deriv φ z₀ ≠ 0) : Function.Injective (holoGermComp hφ) := by
  have hstrict : HasStrictDerivAt φ (deriv φ z₀) z₀ :=
    (hφ.contDiffAt (n := (1 : ℕ))).hasStrictDerivAt_deriv one_ne_zero
  let cCL : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z₀))
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z₀)⁻¹)
    (fun x => by simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; field_simp [hdφ])
    (fun x => by simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; field_simp [hdφ])
  have hsf : HasStrictFDerivAt φ (cCL : ℂ →L[ℂ] ℂ) z₀ := hstrict
  let e := hsf.toOpenPartialHomeomorph φ
  have hz₀_src : z₀ ∈ e.source := hsf.mem_toOpenPartialHomeomorph_source
  have hw₀_tgt : φ z₀ ∈ e.target := e.map_source hz₀_src
  have hsymm_cont : ContinuousAt e.symm (φ z₀) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw₀_tgt)
  intro g₁ g₂ hcomp
  rcases g₁ with ⟨_, f₁, hf₁, rfl⟩; rcases g₂ with ⟨_, f₂, hf₂, rfl⟩
  have hev : (fun z => f₁ (φ z)) =ᶠ[𝓝 z₀] (fun z => f₂ (φ z)) :=
    Filter.Germ.coe_eq.mp (congrArg Subtype.val hcomp)
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  have hleft : e.symm (φ z₀) = z₀ := e.left_inv hz₀_src
  have hpre : e.symm ⁻¹' { z | f₁ (φ z) = f₂ (φ z) } ∈ 𝓝 (φ z₀) :=
    hsymm_cont.preimage_mem_nhds (hleft.symm ▸ hev)
  filter_upwards [e.open_target.mem_nhds hw₀_tgt, hpre] with w hw_tgt hfw
  have hri : φ (e.symm w) = w := e.right_inv hw_tgt
  have hfw' : f₁ (φ (e.symm w)) = f₂ (φ (e.symm w)) := hfw
  rwa [hri] at hfw'

/-- Pullback field embedding `MeroGerm (φ z₀) →+* MeroGerm z₀` along a local biholomorphism `φ`. -/
def meroGermComp {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (hdφ : deriv φ z₀ ≠ 0) :
    MeroGerm (φ z₀) →+* MeroGerm z₀ :=
  IsFractionRing.lift (g := (algebraMap (HoloGerm z₀) (MeroGerm z₀)).comp (holoGermComp hφ))
    ((IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)).comp (holoGermComp_injective hφ hdφ))

lemma meroGermComp_algebraMap {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (hdφ : deriv φ z₀ ≠ 0)
    (g : HoloGerm (φ z₀)) :
    meroGermComp hφ hdφ (algebraMap (HoloGerm (φ z₀)) (MeroGerm (φ z₀)) g) =
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermComp hφ g) := by
  dsimp only [meroGermComp]
  exact IsFractionRing.lift_algebraMap _ g

lemma meroGermComp_complex {z₀ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (hdφ : deriv φ z₀ ≠ 0)
    (c : ℂ) :
    meroGermComp hφ hdφ (algebraMap ℂ (MeroGerm (φ z₀)) c) = algebraMap ℂ (MeroGerm z₀) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (HoloGerm (φ z₀)) (MeroGerm (φ z₀)),
    meroGermComp_algebraMap, holoGermComp_algebraMap,
    ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]

end BiholomorphicPullback

section DirectionalDerivationLift

/-- Lift a directional derivation `u l ↦ v l` from `F = k(u)` to `L_alg = F(S_alg)` for any
set `S_alg` of elements algebraic over `F`. -/
lemma exists_dirDeriv_adjoin_alg {k M : Type*} [Field k] [Field M] [CharZero k] [Algebra k M]
    {r : ℕ} {u : Fin r → M} (hu : AlgebraicIndependent k u) (v : Fin r → k)
    (S_alg : Set M) (hS_alg : ∀ y ∈ S_alg, IsAlgebraic (IntermediateField.adjoin k (Set.range u)) y) :
    let F := IntermediateField.adjoin k (Set.range u)
    let L_alg := IntermediateField.adjoin F S_alg
    ∃ D_L : Derivation k L_alg L_alg,
      ∀ l : Fin r,
        D_L (algebraMap F L_alg ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩) =
          algebraMap k L_alg (v l) := by
  intro F L_alg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let uF : Fin r → F := fun l => ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩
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
  let D_F : Derivation k F F :=
    { toFun := fun x => ∑ l : Fin r, v l • partialDer huF_tb l x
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
          rw [(partialDer huF_tb l).leibniz, smul_add, smul_comm (v l) x, smul_comm (v l) y] }
  have hDF_u : ∀ l : Fin r, D_F (uF l) = algebraMap k F (v l) := fun l => by
    change (∑ j : Fin r, v j • partialDer huF_tb j (uF l)) = algebraMap k F (v l)
    rw [Finset.sum_eq_single l]
    · rw [partialDer_apply_basis huF_tb l l]; simp [Algebra.smul_def]
    · intro j _ hj; rw [partialDer_apply_basis huF_tb j l, ite_eq_right (Ne.symm hj), smul_zero]
    · intro h; exact (h (Finset.mem_univ l)).elim
  have : Algebra.IsAlgebraic F L_alg :=
    IntermediateField.isAlgebraic_adjoin fun y hy => (hS_alg y hy).isIntegral
  have : Algebra.FormallyEtale F L_alg := Algebra.FormallyEtale.of_isSeparable F L_alg
  let D_L : Derivation k L_alg L_alg :=
    extendDerivationOfFormallyEtale (S := F) (T := L_alg) ((Algebra.linearMap F L_alg).compDer D_F)
  refine ⟨D_L, fun l => ?_⟩
  have h1 := extendDerivationOfFormallyEtale_algebraMap (R := k) (S := F) (T := L_alg)
    ((Algebra.linearMap F L_alg).compDer D_F) (uF l)
  change D_L (algebraMap F L_alg (uF l)) = algebraMap k L_alg (v l)
  rw [h1]
  change algebraMap F L_alg (D_F (uF l)) = algebraMap k L_alg (v l)
  rw [hDF_u l, ← IsScalarTower.algebraMap_apply k F L_alg]

end DirectionalDerivationLift

end SmallParameterStandardMap.Rigidity.R08
