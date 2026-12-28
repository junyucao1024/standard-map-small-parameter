module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b2b_SingleScaleIndepAndSelfMatch

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b2c1a, `≤ 600` lines): Mod-Constant Quotient & Active Single-Scale Sites

1. `W_const`, `qModConst`: the `ℚ`-quotient `MeroGerm z₀ ⧸ ℂ` of meromorphic germs modulo constants.
2. `ActiveSite`: an active single-scale periodic site `(b, site)` at `A₀ > 0` with `holoGermDeriv L ≠ 0`.
3. `ActiveSite.sameSin_imp_cls_and_phase`: `sin(x₁) = ± sin(x₂)` forces both mod-`ℂ` classes and
   real phases to agree up to a common sign `ε ∈ {±1}`.
4. `ActiveSite.linearIndependent_of_not_sameSin`: any finite family of active sites with pairwise
   `¬ sameSin` has `ℚ`-linearly independent mod-`ℂ` classes (`R08` L85).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators Topology

section ModConstQuotient

instance meroGermCharZero (z₀ : ℂ) : CharZero (MeroGerm z₀) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (MeroGerm z₀)).injective

/-- Submodule of `ℂ`-constants inside `MeroGerm z₀` viewed as a `ℚ`-vector space. -/
def W_const (z₀ : ℂ) : Submodule ℚ (MeroGerm z₀) :=
  ((Algebra.linearMap ℂ (MeroGerm z₀)).restrictScalars ℚ).range

/-- Quotient map `MeroGerm z₀ →ₗ[ℚ] MeroGerm z₀ ⧸ W_const z₀`. -/
def qModConst (z₀ : ℂ) : MeroGerm z₀ →ₗ[ℚ] (MeroGerm z₀ ⧸ W_const z₀) :=
  (W_const z₀).mkQ

lemma qModConst_eq_zero_iff {z₀ : ℂ} (g : HoloGerm z₀) :
    qModConst z₀ (algebraMap (HoloGerm z₀) (MeroGerm z₀) g) = 0 ↔ holoGermDeriv z₀ g = 0 := by
  change (W_const z₀).mkQ (algebraMap (HoloGerm z₀) (MeroGerm z₀) g) = 0 ↔ holoGermDeriv z₀ g = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, holoGermDeriv_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀) ?_⟩
    rw [← hc, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]; rfl
  · rintro ⟨c, rfl⟩
    exact ⟨c, (IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀) c).symm⟩

lemma qModConst_mem_iff_exists_const {z₀ : ℂ} (y : MeroGerm z₀) :
    qModConst z₀ y = 0 ↔ ∃ c : ℂ, y = algebraMap ℂ (MeroGerm z₀) c := by
  change (W_const z₀).mkQ y = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

end ModConstQuotient

section SinEquivIndependence

private lemma holoGermSin_zsmul_add_int_mul_two_pi {z₀ : ℂ} (x : HoloGerm z₀)
    {σ k : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    holoGermSin (σ • x + algebraMap ℂ (HoloGerm z₀) ((k : ℂ) * (2 * Real.pi))) =
      σ • holoGermSin x := by
  obtain ⟨f, hf, rfl⟩ : ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀), x = mkHoloGerm f hf := by
    rcases x with ⟨_, f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
  rcases hσ with rfl | rfl
  · rw [one_zsmul, one_zsmul]
    have hmk : mkHoloGerm f hf + algebraMap ℂ (HoloGerm z₀) ((k : ℂ) * (2 * Real.pi)) =
        mkHoloGerm (fun z => f z + (k : ℂ) * (2 * Real.pi)) (hf.add analyticAt_const) :=
      Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl))
    rw [hmk, holoGermSin_mk, holoGermSin_mk]
    refine Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => ?_))
    exact Complex.sin_add_int_mul_two_pi (f z) k
  · rw [neg_one_zsmul, neg_one_zsmul]
    have hmk : -mkHoloGerm f hf + algebraMap ℂ (HoloGerm z₀) ((k : ℂ) * (2 * Real.pi)) =
        mkHoloGerm (fun z => -f z + (k : ℂ) * (2 * Real.pi)) (hf.neg.add analyticAt_const) :=
      Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl))
    rw [hmk, holoGermSin_mk, holoGermSin_mk]
    refine Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => ?_))
    change Complex.sin (-f z + (k : ℂ) * (2 * Real.pi)) = -Complex.sin (f z)
    rw [Complex.sin_add_int_mul_two_pi, Complex.sin_neg]

private lemma saddleBranch_cyclic_holoGerm_at' {d : SineSchedule} (b : SaddleBranch d)
    {A₀ : ℝ} (hA : b.A₀ = A₀) :
    ∃ c_shift : Fin b.n → ℂ,
      let z₀ : ℂ := (A₀ : ℂ)
      let x : Fin b.n → HoloGerm z₀ :=
        fun j => mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (hA ▸ Metric.mem_ball_self b.hr))
      ∀ j : Fin b.n,
        x (finNext b.hn j) + x ((finNext b.hn).symm j) - (2 : ℤ) • x j +
          algebraMap ℂ (HoloGerm z₀) (c_shift j) =
          (holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d.entry (b.i₀.val + j.val) : ℂ)) *
            holoGermSin (x j) := by
  subst hA; exact saddleBranch_cyclic_holoGerm b

/-- Construct the combined single-scale `CyclicRelativeSystem (A₀ : ℂ)` on a finite family
`b : Fin M → SaddleBranch d` at `A₀ > 0`, and obtain its `ActiveGroupData`. -/
private lemma singleScale_family_crs_and_AG {d : SineSchedule} (hd : ∀ k, 0 < d.entry k)
    {A₀ : ℝ} (hA₀ : 0 < A₀) {M : ℕ}
    (b : Fin M → SaddleBranch d) (hA : ∀ m : Fin M, (b m).A₀ = A₀)
    (site : ∀ m : Fin M, Fin (b m).n)
    (hL_nc : ∀ m : Fin M,
      holoGermDeriv (A₀ : ℂ)
        (holoGermVar (A₀ : ℂ) * algebraMap ℂ (HoloGerm (A₀ : ℂ)) (d.entry ((b m).i₀.val + (site m).val) : ℂ) *
          holoGermSin (mkHoloGerm ((b m).cPhase (site m))
            ((b m).cPhase_analyticAt (site m) (by rw [hA m]; exact Metric.mem_ball_self (b m).hr)))) ≠ 0) :
    let z₀ : ℂ := (A₀ : ℂ)
    let x_m : Fin M → HoloGerm z₀ := fun m =>
      mkHoloGerm ((b m).cPhase (site m))
        ((b m).cPhase_analyticAt (site m) (by rw [hA m]; exact Metric.mem_ball_self (b m).hr))
    ∃ (r g : ℕ) (u : Fin r → HoloGerm z₀) (P_m : Fin M → Fin r → ℤ) (c_m : Fin M → ℂ)
      (g_m : Fin M → Fin g) (ε_m : Fin M → ℤ) (P_rep : Fin g → Fin r → ℤ)
      (ph_rep : Fin g → RadianCircle),
      (∀ w : Fin r → ℤ, w ≠ 0 → holoGermDeriv z₀ (∑ l : Fin r, w l • u l) ≠ 0) ∧
      (∀ m : Fin M, x_m m = (∑ l : Fin r, P_m m l • u l) + algebraMap ℂ (HoloGerm z₀) (c_m m)) ∧
      (∀ m : Fin M, ε_m m = 1 ∨ ε_m m = -1) ∧
      (∀ m : Fin M, ∀ l : Fin r, P_m m l = ε_m m * P_rep (g_m m) l) ∧
      (∀ m : Fin M, (((b m).cPhase (site m) z₀).re : RadianCircle) = (ε_m m) • ph_rep (g_m m)) ∧
      LinearIndependent ℚ (fun j : Fin g => fun l : Fin r => (P_rep j l : ℚ)) ∧
      (∀ m₁ m₂ : Fin M, g_m m₁ = g_m m₂ →
        holoGermSin (x_m m₁) = holoGermSin (x_m m₂) ∨ holoGermSin (x_m m₁) = -holoGermSin (x_m m₂)) ∧
      (∀ m₁ m₂ : Fin M,
        (holoGermSin (x_m m₁) = holoGermSin (x_m m₂) ∨ holoGermSin (x_m m₁) = -holoGermSin (x_m m₂)) →
        g_m m₁ = g_m m₂) := by
  intro z₀ x_m
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let N := Fintype.card ((m : Fin M) × Fin (b m).n)
  let e : ((m : Fin M) × Fin (b m).n) ≃ Fin N := Fintype.equivFin _
  let next : Equiv.Perm (Fin N) :=
    e.symm.trans ((Equiv.sigmaCongrRight fun m => finNext (b m).hn).trans e)
  have hnext_apply : ∀ (m : Fin M) (j : Fin (b m).n), next (e ⟨m, j⟩) = e ⟨m, finNext (b m).hn j⟩ :=
    fun m j => by simp [next]
  have hnext_symm : ∀ (m : Fin M) (j : Fin (b m).n),
      next.symm (e ⟨m, j⟩) = e ⟨m, (finNext (b m).hn).symm j⟩ := fun m j => by simp [next]
  let x : Fin N → HoloGerm z₀ := fun s =>
    let p := e.symm s
    mkHoloGerm ((b p.1).cPhase p.2)
      ((b p.1).cPhase_analyticAt p.2 (by rw [hA p.1]; exact Metric.mem_ball_self (b p.1).hr))
  let d_val : Fin N → ℂ := fun s => let p := e.symm s; (d.entry ((b p.1).i₀.val + p.2.val) : ℂ)
  have hd_ne : ∀ s, d_val s ≠ 0 := fun s => Complex.ofReal_ne_zero.mpr (hd _).ne'
  choose c_b hc_b using fun m : Fin M => saddleBranch_cyclic_holoGerm_at' (b m) (hA m)
  let c_shift : Fin N → ℂ := fun s => let p := e.symm s; c_b p.1 p.2
  have hrec : ∀ s : Fin N,
      x (next s) + x (next.symm s) - (2 : ℤ) • x s + algebraMap ℂ (HoloGerm z₀) (c_shift s) =
        holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val s) * holoGermSin (x s) := fun s => by
    obtain ⟨⟨m, j⟩, rfl⟩ := e.surjective s
    rw [hnext_apply, hnext_symm]
    have hx_ev : ∀ j' : Fin (b m).n, x (e ⟨m, j'⟩) = mkHoloGerm ((b m).cPhase j')
        ((b m).cPhase_analyticAt j' (by rw [hA m]; exact Metric.mem_ball_self (b m).hr)) :=
      fun j' => by dsimp only [x]; rw [Equiv.symm_apply_apply]
    have hd_ev : d_val (e ⟨m, j⟩) = (d.entry ((b m).i₀.val + j.val) : ℂ) := by
      dsimp only [d_val]; rw [Equiv.symm_apply_apply]
    have hc_ev : c_shift (e ⟨m, j⟩) = c_b m j := by dsimp only [c_shift]; rw [Equiv.symm_apply_apply]
    rw [hx_ev, hx_ev, hx_ev, hd_ev, hc_ev]; exact hc_b m j
  obtain ⟨r, u, P, c, hu_ind_mod, hu_algInd, hEu_alg, hx_eq, _⟩ :=
    singleScale_crs_data next x d_val hd_ne c_shift hrec
  let S : CyclicRelativeSystem z₀ :=
    { N := N, next := next, x := x
      hx_real := fun s => by
        obtain ⟨⟨m, j⟩, rfl⟩ := e.surjective s
        have hx_ev : x (e ⟨m, j⟩) = mkHoloGerm ((b m).cPhase j)
            ((b m).cPhase_analyticAt j (by rw [hA m]; exact Metric.mem_ball_self (b m).hr)) := by
          dsimp only [x]; rw [Equiv.symm_apply_apply]
        rw [hx_ev]; change ((b m).cPhase j (A₀ : ℂ)).im = 0
        rw [← hA m, saddleBranch_cPhase_real_at_A0 (b m) j, Complex.ofReal_im]
      K_holo := fun s => holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val s)
      K_real := fun s => let p := e.symm s; A₀ * d.entry ((b p.1).i₀.val + p.2.val)
      hK_pos := fun s => mul_pos hA₀ (hd _)
      hK_eval := fun s => by
        simp only [map_mul]; change (A₀ : ℂ) * d_val s = _; dsimp only [d_val]; rw [Complex.ofReal_mul]
      c_shift := c_shift, hrec := hrec
      k := IntermediateField.adjoin ℂ ({ι (holoGermVar z₀)} : Set _)
      hK_mem := fun s => by
        simp only [map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.mul_mem _ (IntermediateField.subset_adjoin ℂ _ rfl)
          (IntermediateField.algebraMap_mem _ _)
      r := r, u := u, hu_ind := hu_algInd, hEu_alg := hEu_alg
      P := P, x₀ := fun s => algebraMap ℂ (HoloGerm z₀) (c s)
      hx₀_mem := fun s => by
        rw [← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.algebraMap_mem _ _
      hEx₀_mem := fun s => by
        rw [holoGermExpI_const, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.algebraMap_mem _ _
      hx_decomp := hx_eq }
  obtain ⟨AG⟩ := classify_active_groups S
  have : CharZero S.k := charZero_of_injective_algebraMap (algebraMap ℂ S.k).injective
  let sm : Fin M → Fin N := fun m => e ⟨m, site m⟩
  have hsm_x : ∀ m : Fin M, x (sm m) = x_m m := fun m => by dsimp only [x, sm]; rw [Equiv.symm_apply_apply]
  have hsm_d : ∀ m : Fin M, d_val (sm m) = (d.entry ((b m).i₀.val + (site m).val) : ℂ) :=
    fun m => by dsimp only [d_val, sm]; rw [Equiv.symm_apply_apply]
  have hact : ∀ m : Fin M, ∃ g_m : Fin AG.g, AG.grp (sm m) = some g_m := fun m => by
    cases hg : AG.grp (sm m) with
    | some g_m => exact ⟨g_m, rfl⟩
    | none =>
      exfalso
      have ha0 := (AG.hgrp_none (sm m)).mp hg
      have hlap0 : ∀ l : Fin r, P (next (sm m)) l + P (next.symm (sm m)) l - 2 * P (sm m) l = 0 := fun l => by
        have hl := congrFun ha0 l
        have hq : cyclicLap next (fun j => (P j l : ℚ)) (sm m) = 0 :=
          Rat.cast_eq_zero.mp ((div_eq_zero_iff.mp hl).resolve_right (S.Kval_ne_zero (sm m)))
        dsimp only [cyclicLap] at hq; exact_mod_cast hq
      have hL_const : holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val (sm m)) * holoGermSin (x (sm m)) =
          algebraMap ℂ (HoloGerm z₀) (c (next (sm m)) + c (next.symm (sm m)) - 2 * c (sm m) + c_shift (sm m)) := by
        rw [← hrec (sm m), hx_eq _, hx_eq _, hx_eq _, map_add, map_sub, map_add, map_mul, map_ofNat]
        have hsum0 : (∑ l, P (next (sm m)) l • u l) + (∑ l, P (next.symm (sm m)) l • u l) -
            (2 : ℤ) • (∑ l, P (sm m) l • u l) = 0 := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun l _ => ?_
          have := hlap0 l
          calc P (next (sm m)) l • u l + P (next.symm (sm m)) l • u l - (2 : ℤ) • P (sm m) l • u l
              = (P (next (sm m)) l + P (next.symm (sm m)) l - 2 * P (sm m) l) • u l := by
                simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
            _ = 0 := by rw [this, zero_zsmul]
        linear_combination hsum0
      have hder := congrArg (holoGermDeriv z₀) hL_const
      rw [(holoGermDeriv z₀).map_algebraMap, hsm_x m, hsm_d m] at hder
      exact hL_nc m hder
  choose g_m hg_m using hact
  have hsin_eq_iff : ∀ m₁ m₂ : Fin M,
      (holoGermSin (x_m m₁) = holoGermSin (x_m m₂) ∨ holoGermSin (x_m m₁) = -holoGermSin (x_m m₂)) ↔
      g_m m₁ = g_m m₂ := by
    intro m₁ m₂
    constructor
    · intro hsin
      have hcos_sq : (holoGermCos (x_m m₁)) ^ 2 = (holoGermCos (x_m m₂)) ^ 2 := by
        have h1 := holoGermSin_sq_add_cos_sq (x_m m₁)
        have h2 := holoGermSin_sq_add_cos_sq (x_m m₂)
        rcases hsin with h | h <;> rw [h] at h1
        · linear_combination h1 - h2
        · linear_combination h1 - h2
      have hcos : holoGermCos (x_m m₁) = holoGermCos (x_m m₂) ∨
          holoGermCos (x_m m₁) = -holoGermCos (x_m m₂) := by
        have hmul : (holoGermCos (x_m m₁) - holoGermCos (x_m m₂)) *
            (holoGermCos (x_m m₁) + holoGermCos (x_m m₂)) = 0 := by linear_combination hcos_sq
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      have hEx_rel : ∃ (ε σ : ℤ), (ε = 1 ∨ ε = -1) ∧
          ι (holoGermExpI (x (sm m₁))) = algebraMap ℂ (MeroGerm z₀) (σ : ℂ) *
            (ι (holoGermExpI (x (sm m₂)))) ^ ε := by
        rw [hsm_x m₁, hsm_x m₂]
        have he1 := (meroGerm_expI_euler (x_m m₁)).1
        have he2 := meroGerm_expI_euler (x_m m₂)
        rcases hcos with hc | hc <;> rcases hsin with hs | hs
        · refine ⟨1, 1, Or.inl rfl, ?_⟩; simp only [Int.cast_one, map_one, one_mul, zpow_one]
          rw [he1, hc, hs, ← he2.1]
        · refine ⟨-1, 1, Or.inr rfl, ?_⟩; simp only [Int.cast_one, map_one, one_mul, zpow_neg_one]
          rw [he1, hc, hs, map_neg, mul_neg, ← sub_eq_add_neg, ← he2.2]
        · refine ⟨-1, -1, Or.inr rfl, ?_⟩
          simp only [Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul, zpow_neg_one]
          rw [he1, hc, hs, map_neg, he2.2]; ring
        · refine ⟨1, -1, Or.inl rfl, ?_⟩
          simp only [Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul, zpow_one]
          rw [he1, hc, hs, map_neg, map_neg, he2.1]; ring
      obtain ⟨ε, σ, _, hEx⟩ := hEx_rel
      have hP_rel : ∀ l : Fin r, P (sm m₁) l = ε * P (sm m₂) l := row_eq_eps_mul_of_expI_rel S hEx
      by_contra hne
      have hli := AG.hreps_indep
      have hcomb : ((AG.ε (sm m₁) : ℚ)) • (fun l : Fin r => (P (AG.rep (g_m m₁)) l : ℚ)) +
          (-(ε * AG.ε (sm m₂) : ℚ)) • (fun l : Fin r => (P (AG.rep (g_m m₂)) l : ℚ)) = 0 := by
        ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have h1 : (P (sm m₁) l : ℚ) = (AG.ε (sm m₁) : ℚ) * (P (AG.rep (g_m m₁)) l : ℚ) := by
          exact_mod_cast AG.hactive_row (sm m₁) (g_m m₁) (hg_m m₁) l
        have h2 : (P (sm m₂) l : ℚ) = (AG.ε (sm m₂) : ℚ) * (P (AG.rep (g_m m₂)) l : ℚ) := by
          exact_mod_cast AG.hactive_row (sm m₂) (g_m m₂) (hg_m m₂) l
        have h12 : (P (sm m₁) l : ℚ) = (ε : ℚ) * (P (sm m₂) l : ℚ) := by exact_mod_cast hP_rel l
        linear_combination h12 - h1 + (ε : ℚ) * h2
      have hlin := Fintype.linearIndependent_iff.mp hli
        (fun j => (if j = g_m m₁ then (AG.ε (sm m₁) : ℚ) else 0) +
          (if j = g_m m₂ then -(ε * AG.ε (sm m₂) : ℚ) else 0)) (by
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]; exact hcomb) (g_m m₁)
      simp only [↓reduceIte, ite_eq_right hne, add_zero] at hlin
      rcases AG.hε_act (sm m₁) (g_m m₁) (hg_m m₁) with h | h <;> rw [h] at hlin <;> norm_num at hlin
    · intro hgeq
      have hp1 := AG.hphase_sync (sm m₁) (g_m m₁) (hg_m m₁)
      have hp2 := AG.hphase_sync (sm m₂) (g_m m₁) (hgeq ▸ hg_m m₂)
      have hP1 : ∀ l : Fin r, P (sm m₁) l = AG.ε (sm m₁) * P (AG.rep (g_m m₁)) l :=
        AG.hactive_row (sm m₁) (g_m m₁) (hg_m m₁)
      have hP2 : ∀ l : Fin r, P (sm m₂) l = AG.ε (sm m₂) * P (AG.rep (g_m m₁)) l :=
        AG.hactive_row (sm m₂) (g_m m₁) (hgeq ▸ hg_m m₂)
      have hε1 := AG.hε_act (sm m₁) (g_m m₁) (hg_m m₁)
      have hε2 := AG.hε_act (sm m₂) (g_m m₁) (hgeq ▸ hg_m m₂)
      let σ : ℤ := AG.ε (sm m₁) * AG.ε (sm m₂)
      have hσ_pm : σ = 1 ∨ σ = -1 := by
        rcases hε1 with h1 | h1 <;> rcases hε2 with h2 | h2 <;> simp [σ, h1, h2]
      have hP12 : ∀ l : Fin r, P (sm m₁) l = σ * P (sm m₂) l := fun l => by
        rw [hP1 l, hP2 l]; rcases hε2 with h2 | h2 <;> simp [σ, h2]
      have hdiff_c : x_m m₁ - σ • x_m m₂ = algebraMap ℂ (HoloGerm z₀) (c (sm m₁) - (σ : ℂ) * c (sm m₂)) := by
        rw [← hsm_x m₁, ← hsm_x m₂, hx_eq (sm m₁), hx_eq (sm m₂), smul_add, Finset.smul_sum,
          map_sub, map_mul, map_intCast (algebraMap ℂ (HoloGerm z₀)) σ]
        have hs : (∑ l, P (sm m₁) l • u l) = ∑ l, σ • P (sm m₂) l • u l :=
          Finset.sum_congr rfl fun l _ => by rw [hP12 l, mul_smul]
        rw [hs]; simp only [zsmul_eq_mul]; ring
      have hphase12 : ((evalHoloGerm z₀ (x_m m₁)).re : RadianCircle) =
          σ • ((evalHoloGerm z₀ (x_m m₂)).re : RadianCircle) := by
        have hr1 : ((evalHoloGerm z₀ (x_m m₁)).re : RadianCircle) =
            ((evalHoloGerm z₀ (S.x (sm m₁))).re : RadianCircle) := by rw [← hsm_x m₁]
        have hr2 : ((evalHoloGerm z₀ (x_m m₂)).re : RadianCircle) =
            ((evalHoloGerm z₀ (S.x (sm m₂))).re : RadianCircle) := by rw [← hsm_x m₂]
        rw [hr1, hr2, hp1, hp2, mul_zsmul]
        rcases hε2 with h2 | h2 <;> simp [h2]
      have hre1 : evalHoloGerm z₀ (x_m m₁) = ((evalHoloGerm z₀ (x_m m₁)).re : ℂ) :=
        Complex.ext rfl (by rw [← hsm_x m₁]; exact S.hx_real (sm m₁))
      have hre2 : evalHoloGerm z₀ (x_m m₂) = ((evalHoloGerm z₀ (x_m m₂)).re : ℂ) :=
        Complex.ext rfl (by rw [← hsm_x m₂]; exact S.hx_real (sm m₂))
      have hdiff_ev : evalHoloGerm z₀ (x_m m₁) - (σ : ℂ) * evalHoloGerm z₀ (x_m m₂) =
          c (sm m₁) - (σ : ℂ) * c (sm m₂) := by
        have h := congrArg (evalHoloGerm z₀) hdiff_c
        rw [map_sub, map_zsmul, zsmul_eq_mul] at h; exact h
      have hsub_2pi : ∃ k : ℤ, (evalHoloGerm z₀ (x_m m₁)).re - (σ : ℝ) * (evalHoloGerm z₀ (x_m m₂)).re =
          (k : ℝ) * (2 * Real.pi) := by
        have hq : (((evalHoloGerm z₀ (x_m m₁)).re : ℝ) : RadianCircle) =
            (((σ : ℝ) * (evalHoloGerm z₀ (x_m m₂)).re : ℝ) : RadianCircle) := by
          rw [hphase12]; rcases hσ_pm with h | h <;> simp [h, QuotientAddGroup.mk_neg]
        obtain ⟨k, hk⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq
        exact ⟨k, by simp only [zsmul_eq_mul] at hk; linarith⟩
      obtain ⟨k, hk⟩ := hsub_2pi
      have hc_2pi : c (sm m₁) - (σ : ℂ) * c (sm m₂) = (k : ℂ) * (2 * Real.pi) := by
        rw [← hdiff_ev, hre1, hre2]; exact_mod_cast hk
      have hx12 : x_m m₁ = σ • x_m m₂ + algebraMap ℂ (HoloGerm z₀) ((k : ℂ) * (2 * Real.pi)) := by
        rw [← hc_2pi]; exact eq_add_of_sub_eq' hdiff_c
      have hsin_eq : holoGermSin (x_m m₁) = (σ : ℤ) • holoGermSin (x_m m₂) := by
        rw [hx12]; exact holoGermSin_zsmul_add_int_mul_two_pi (x_m m₂) hσ_pm
      rcases hσ_pm with h | h
      · left; rw [h, one_zsmul] at hsin_eq; exact hsin_eq
      · right; rw [h, neg_one_zsmul] at hsin_eq; exact hsin_eq
  refine ⟨r, AG.g, u, fun m => P (sm m), fun m => c (sm m), g_m, fun m => AG.ε (sm m),
    fun j => P (AG.rep j), fun j => ((evalHoloGerm z₀ (S.x (AG.rep j))).re : RadianCircle),
    hu_ind_mod, fun m => by rw [← hsm_x m]; exact hx_eq (sm m),
    fun m => AG.hε_act (sm m) (g_m m) (hg_m m),
    fun m l => AG.hactive_row (sm m) (g_m m) (hg_m m) l,
    fun m => by
      have hp := AG.hphase_sync (sm m) (g_m m) (hg_m m)
      have hr : ((evalHoloGerm z₀ (S.x (sm m))).re : RadianCircle) =
          (((b m).cPhase (site m) z₀).re : RadianCircle) := by
        change ((evalHoloGerm z₀ (x (sm m))).re : RadianCircle) = _; rw [hsm_x m]; rfl
      rwa [hr] at hp,
    AG.hreps_indep, fun m₁ m₂ h => (hsin_eq_iff m₁ m₂).mpr h,
    fun m₁ m₂ h => (hsin_eq_iff m₁ m₂).mp h⟩

/-- Active single-scale site at `(A₀, d)` (`holoGermDeriv L ≠ 0`). -/
structure ActiveSite (d : SineSchedule) (A₀ : ℝ) where
  branch : SaddleBranch d
  hA : branch.A₀ = A₀
  site : Fin branch.n
  hL_nc : holoGermDeriv (A₀ : ℂ)
    (holoGermVar (A₀ : ℂ) * algebraMap ℂ (HoloGerm (A₀ : ℂ)) (d.entry (branch.i₀.val + site.val) : ℂ) *
      holoGermSin (mkHoloGerm (branch.cPhase site)
        (branch.cPhase_analyticAt site (by rw [hA]; exact Metric.mem_ball_self branch.hr)))) ≠ 0

def ActiveSite.germ {d : SineSchedule} {A₀ : ℝ} (p : ActiveSite d A₀) : HoloGerm (A₀ : ℂ) :=
  mkHoloGerm (p.branch.cPhase p.site)
    (p.branch.cPhase_analyticAt p.site (by rw [p.hA]; exact Metric.mem_ball_self p.branch.hr))

def ActiveSite.phase {d : SineSchedule} {A₀ : ℝ} (p : ActiveSite d A₀) : RadianCircle :=
  ((p.branch.cPhase p.site (A₀ : ℂ)).re : RadianCircle)

def ActiveSite.cls {d : SineSchedule} {A₀ : ℝ} (p : ActiveSite d A₀) :
    MeroGerm (A₀ : ℂ) ⧸ W_const (A₀ : ℂ) :=
  qModConst (A₀ : ℂ) (algebraMap (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ)) p.germ)

def ActiveSite.sameSin {d : SineSchedule} {A₀ : ℝ} (p₁ p₂ : ActiveSite d A₀) : Prop :=
  holoGermSin p₁.germ = holoGermSin p₂.germ ∨ holoGermSin p₁.germ = -holoGermSin p₂.germ

/-- If `p₁, p₂ : ActiveSite d A₀` have `p₁.sameSin p₂`, then their mod-`ℂ` classes and real phases
agree up to a common sign `ε ∈ {±1}`. -/
lemma ActiveSite.sameSin_imp_cls_and_phase {d : SineSchedule} (hd : ∀ k, 0 < d.entry k)
    {A₀ : ℝ} (hA₀ : 0 < A₀) {p₁ p₂ : ActiveSite d A₀} (hs : p₁.sameSin p₂) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ p₁.cls = (ε : ℚ) • p₂.cls ∧ p₁.phase = ε • p₂.phase := by
  let arr : Fin 2 → ActiveSite d A₀ := ![p₁, p₂]
  obtain ⟨r, g, u, P_m, c_m, g_m, ε_m, P_rep, ph_rep, _, hx, hε, hP, hph, _, _, hsin_g⟩ :=
    singleScale_family_crs_and_AG hd hA₀ (fun m => (arr m).branch) (fun m => (arr m).hA)
      (fun m => (arr m).site) (fun m => (arr m).hL_nc)
  have hg01 : g_m 0 = g_m 1 := hsin_g 0 1 hs
  let ε : ℤ := ε_m 0 * ε_m 1
  have hε_pm : ε = 1 ∨ ε = -1 := by
    rcases hε 0 with h1 | h1 <;> rcases hε 1 with h2 | h2 <;> simp [ε, h1, h2]
  have hP01 : ∀ l, P_m 0 l = ε * P_m 1 l := fun l => by
    rw [hP 0 l, hP 1 l, hg01]; rcases hε 1 with h2 | h2 <;> simp [ε, h2]
  refine ⟨ε, hε_pm, ?_, ?_⟩
  · have hdiff : p₁.germ - ε • p₂.germ = algebraMap ℂ (HoloGerm (A₀ : ℂ)) (c_m 0 - (ε : ℂ) * c_m 1) := by
      have hx0 : p₁.germ = (∑ l, P_m 0 l • u l) + algebraMap ℂ (HoloGerm (A₀ : ℂ)) (c_m 0) := hx 0
      have hx1 : p₂.germ = (∑ l, P_m 1 l • u l) + algebraMap ℂ (HoloGerm (A₀ : ℂ)) (c_m 1) := hx 1
      rw [hx0, hx1, smul_add, Finset.smul_sum, map_sub, map_mul,
        map_intCast (algebraMap ℂ (HoloGerm (A₀ : ℂ))) ε]
      have hsum : (∑ l, P_m 0 l • u l) = ∑ l, ε • P_m 1 l • u l :=
        Finset.sum_congr rfl fun l _ => by rw [hP01 l, mul_smul]
      rw [hsum]; simp only [zsmul_eq_mul]; ring
    have hq0 : qModConst (A₀ : ℂ) (algebraMap (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ)) (p₁.germ - ε • p₂.germ)) = 0 :=
      (qModConst_eq_zero_iff _).mpr (by rw [hdiff, (holoGermDeriv (A₀ : ℂ)).map_algebraMap])
    rw [map_sub, map_zsmul, map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at hq0
    exact sub_eq_zero.mp hq0
  · change (arr 0).phase = ε • (arr 1).phase
    have h0 := hph 0; have h1 := hph 1; rw [hg01] at h0
    change (arr 0).phase = ε_m 0 • ph_rep (g_m 1) at h0
    change (arr 1).phase = ε_m 1 • ph_rep (g_m 1) at h1
    rw [h0, h1, mul_zsmul]; rcases hε 1 with h2 | h2 <;> simp [h2]

/-- Any finite family of `ActiveSite d A₀` with pairwise `¬ sameSin` has `ℚ`-linearly independent
mod-`ℂ` classes. -/
lemma ActiveSite.linearIndependent_of_not_sameSin {d : SineSchedule} (hd : ∀ k, 0 < d.entry k)
    {A₀ : ℝ} (hA₀ : 0 < A₀) {M : ℕ} (p : Fin M → ActiveSite d A₀)
    (hne : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ¬ (p m₁).sameSin (p m₂)) :
    LinearIndependent ℚ (fun m : Fin M => (p m).cls) := by
  obtain ⟨r, g, u, P_m, c_m, g_m, ε_m, P_rep, _, hu_ind_mod, hx, hε, hP, _, hreps_ind, hg_sin, _⟩ :=
    singleScale_family_crs_and_AG hd hA₀ (fun m => (p m).branch) (fun m => (p m).hA)
      (fun m => (p m).site) (fun m => (p m).hL_nc)
  have hg_inj : Function.Injective g_m := fun m₁ m₂ heq => by
    by_contra h; exact hne m₁ m₂ h (hg_sin m₁ m₂ heq)
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hsum_q0 : qModConst (A₀ : ℂ) (∑ m : Fin M, q m •
      algebraMap (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ)) (p m).germ) = 0 := by
    rw [map_sum]; simpa only [map_smul, ActiveSite.cls] using hq
  obtain ⟨c₀, hc₀⟩ := (qModConst_mem_iff_exists_const _).mp hsum_q0
  let Dq : ℕ := ∏ m : Fin M, (q m).den
  have hDq_pos : 0 < Dq := Finset.prod_pos fun m _ => (q m).pos
  have hDq_ne : (Dq : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDq_pos.ne'
  let qi : Fin M → ℤ := fun m => (q m).num * ((Dq / (q m).den : ℕ) : ℤ)
  have hqi_eq : ∀ m : Fin M, (qi m : ℚ) = (Dq : ℚ) * q m := fun m => by
    have hdvd : (q m).den ∣ Dq := Finset.dvd_prod_of_mem (fun m' => (q m').den) (Finset.mem_univ m)
    have hmul : ((Dq / (q m).den : ℕ) : ℚ) * ((q m).den : ℚ) = (Dq : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hqc : (qi m : ℚ) = ((q m).num : ℚ) * ((Dq / (q m).den : ℕ) : ℚ) := by
      dsimp only [qi]; rw [Int.cast_mul, Int.cast_natCast]
    rw [hqc, ← hmul]; linear_combination ((Dq / (q m).den : ℕ) : ℚ) * (Rat.mul_den_eq_num (q m)).symm
  have hrow_rel : ∀ l : Fin r, ∑ m : Fin M, q m * (P_m m l : ℚ) = 0 := by
    have hholo_const : ∑ l : Fin r, (∑ m : Fin M, qi m * P_m m l) • u l =
        algebraMap ℂ (HoloGerm (A₀ : ℂ)) ((Dq : ℂ) * c₀ - ∑ m : Fin M, (qi m : ℂ) * c_m m) := by
      apply IsFractionRing.injective (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ))
      have hscaled := congrArg (fun w => algebraMap ℂ (MeroGerm (A₀ : ℂ)) (Dq : ℂ) * w) hc₀
      rw [Finset.mul_sum, ← map_mul] at hscaled
      have hstep : ∀ m : Fin M, algebraMap ℂ (MeroGerm (A₀ : ℂ)) (Dq : ℂ) *
          (q m • algebraMap (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ)) (p m).germ) =
          (∑ l : Fin r, (qi m * P_m m l : ℤ) • algebraMap (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ)) (u l)) +
            algebraMap ℂ (MeroGerm (A₀ : ℂ)) ((qi m : ℂ) * c_m m) := fun m => by
        rw [Rat.smul_def, ← map_ratCast (algebraMap ℂ (MeroGerm (A₀ : ℂ))) (q m),
          ← mul_assoc, ← map_mul, show (Dq : ℂ) * (q m : ℂ) = (qi m : ℂ) by exact_mod_cast (hqi_eq m).symm,
          show (p m).germ = (∑ l, P_m m l • u l) + algebraMap ℂ (HoloGerm (A₀ : ℂ)) (c_m m) from hx m,
          map_add, map_sum, mul_add, Finset.mul_sum,
          ← IsScalarTower.algebraMap_apply ℂ (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ)), ← map_mul]
        congr 1; refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, map_intCast]; push_cast; ring
      rw [Finset.sum_congr rfl fun m _ => hstep m, Finset.sum_add_distrib, Finset.sum_comm] at hscaled
      have hlhs : ∑ l : Fin r, ∑ m : Fin M,
          (qi m * P_m m l : ℤ) • algebraMap (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ)) (u l) =
          algebraMap (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ))
            (∑ l : Fin r, (∑ m : Fin M, qi m * P_m m l) • u l) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_zsmul, zsmul_eq_mul, Int.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by rw [zsmul_eq_mul]
      rw [hlhs, ← map_sum] at hscaled
      rw [← IsScalarTower.algebraMap_apply ℂ (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ)), map_sub]
      linear_combination hscaled
    have hder0 : holoGermDeriv (A₀ : ℂ) (∑ l : Fin r, (∑ m : Fin M, qi m * P_m m l) • u l) = 0 := by
      rw [hholo_const, (holoGermDeriv (A₀ : ℂ)).map_algebraMap]
    have hall0 : (fun l : Fin r => ∑ m : Fin M, qi m * P_m m l) = 0 := by
      by_contra hne0; exact hu_ind_mod _ hne0 hder0
    intro l
    have hl := congrFun hall0 l; simp only [Pi.zero_apply] at hl
    have hl0 : ((∑ m : Fin M, qi m * P_m m l : ℤ) : ℚ) = 0 := by rw [hl, Int.cast_zero]
    have hmul0 : (Dq : ℚ) * ∑ m : Fin M, q m * (P_m m l : ℚ) = 0 := by
      rw [Finset.mul_sum]; rw [Int.cast_sum] at hl0
      rw [← hl0]; exact Finset.sum_congr rfl fun m _ => by rw [Int.cast_mul, hqi_eq m]; ring
    exact (mul_eq_zero.mp hmul0).resolve_left hDq_ne
  have hli := hreps_ind.comp g_m hg_inj
  have hcomb : ∑ m : Fin M, (q m * (ε_m m : ℚ)) • (fun l : Fin r => (P_rep (g_m m) l : ℚ)) = 0 := by
    ext l; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hrow_rel l]; refine Finset.sum_congr rfl fun m _ => ?_
    have hPq : (P_m m l : ℚ) = (ε_m m : ℚ) * (P_rep (g_m m) l : ℚ) := by exact_mod_cast hP m l
    rw [hPq]; ring
  intro m
  have h0 := Fintype.linearIndependent_iff.mp hli (fun m => q m * (ε_m m : ℚ)) hcomb m
  have hε_ne : (ε_m m : ℚ) ≠ 0 := by rcases hε m with h | h <;> rw [h] <;> norm_num
  exact (mul_eq_zero.mp h0).resolve_right hε_ne

end SinEquivIndependence

end SmallParameterStandardMap.Rigidity.R08
