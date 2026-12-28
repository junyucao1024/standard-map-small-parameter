module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b2c1a_ModConstAndActiveSite

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b2c1b, `≤ 600` lines): Active-Site Avoidance & Relative `ℚ`-Basis

1. `exists_finset_avoid_for_subspace` (`R08` L108): for any finite-dimensional `ℚ`-subspace
   `S_old ≤ MeroGerm (A : ℂ) ⧸ ℂ`, constructs a `Finset RadianCircle` capturing all active
   single-scale phases in `S_old` and all active pairs whose difference lies in `S_old`.
2. `exists_relative_int_ratBasis` (`R08` L106): given old and new finite germ lists, extracts
   an integer-cleared relative `ℚ`-basis `u_new : Fin r_new → HoloGerm z₀` with
   `finrank ℚ S_all = finrank ℚ S_old + r_new`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators Topology

section FiniteAvoidanceSet

/-- **Finite Avoidance Set for a Finite-Dimensional Subspace (`R08` L108)**:
For any finite-dimensional `ℚ`-subspace `S_old ≤ MeroGerm (A₀ : ℂ) ⧸ ℂ`, there exists a
`Finset RadianCircle` `F_avoid` containing:
1. Every active phase `p.phase` with `p.cls ∈ S_old`, and
2. Every active phase `p₁.phase` belonging to any pair `(p₁, p₂)` with `p₁.phase ≠ ± p₂.phase`
   and `p₁.cls - p₂.cls ∈ S_old`. -/
theorem exists_finset_avoid_for_subspace {d : SineSchedule} (hd : ∀ k, 0 < d.entry k)
    {A₀ : ℝ} (hA₀ : 0 < A₀)
    (S_old : Submodule ℚ (MeroGerm (A₀ : ℂ) ⧸ W_const (A₀ : ℂ)))
    [FiniteDimensional ℚ S_old] :
    ∃ F_avoid : Finset RadianCircle,
      (∀ p : ActiveSite d A₀, p.cls ∈ S_old → p.phase ∈ F_avoid) ∧
      (∀ p₁ p₂ : ActiveSite d A₀, p₁.phase ≠ p₂.phase → p₁.phase ≠ -p₂.phase →
        p₁.cls - p₂.cls ∈ S_old → p₁.phase ∈ F_avoid) := by
  classical
  let sinKey : ActiveSite d A₀ → Finset (HoloGerm (A₀ : ℂ)) := fun p =>
    {holoGermSin p.germ, -holoGermSin p.germ}
  have hsinKey_eq : ∀ p₁ p₂ : ActiveSite d A₀, sinKey p₁ = sinKey p₂ ↔ p₁.sameSin p₂ := fun p₁ p₂ => by
    constructor
    · intro h
      have hmem : holoGermSin p₁.germ ∈ sinKey p₂ := h ▸ Finset.mem_insert_self _ _
      simpa [sinKey, ActiveSite.sameSin] using hmem
    · intro hs; ext g
      rcases hs with h | h
      · simp only [sinKey, Finset.mem_insert, Finset.mem_singleton, h]
      · simp only [sinKey, Finset.mem_insert, Finset.mem_singleton, h, neg_neg]; tauto
  -- Part 1: finiteness of `{ sinKey p | p.cls ∈ S_old }`
  let T₁ : Set (Finset (HoloGerm (A₀ : ℂ))) := { s | ∃ p : ActiveSite d A₀, p.cls ∈ S_old ∧ sinKey p = s }
  have hT₁_fin : T₁.Finite := by
    by_contra hinf
    have : Infinite T₁ := Set.infinite_coe_iff.mpr hinf
    let f := Infinite.natEmbedding T₁
    let M := Module.finrank ℚ S_old + 1
    have hch : ∀ m : Fin M, ∃ p : ActiveSite d A₀, p.cls ∈ S_old ∧ sinKey p = (f m.val).1 :=
      fun m => (f m.val).2
    choose p hp_mem hp_key using hch
    have hnot : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ¬ (p m₁).sameSin (p m₂) := fun m₁ m₂ hne hs =>
      hne (Fin.ext (f.injective (Subtype.ext (by rw [← hp_key m₁, ← hp_key m₂, (hsinKey_eq _ _).mpr hs]))))
    have hli : LinearIndependent ℚ (fun m : Fin M => (⟨(p m).cls, hp_mem m⟩ : S_old)) := by
      have h := ActiveSite.linearIndependent_of_not_sameSin hd hA₀ p hnot
      exact h.of_comp S_old.subtype
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, M] at hcard; omega
  let F₁ : Finset RadianCircle := hT₁_fin.toFinset.biUnion fun s =>
    if h : s ∈ T₁ then
      let p := h.choose
      {p.phase, -p.phase}
    else ∅
  have hF₁ : ∀ p : ActiveSite d A₀, p.cls ∈ S_old → p.phase ∈ F₁ := fun p hp => by
    have hsT : sinKey p ∈ T₁ := ⟨p, hp, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨sinKey p, hT₁_fin.mem_toFinset.mpr hsT, ?_⟩
    rw [dite_eq_left hsT]
    have hsame : p.sameSin hsT.choose := (hsinKey_eq _ _).mp hsT.choose_spec.2.symm
    obtain ⟨ε, hε_pm, _, hph⟩ := ActiveSite.sameSin_imp_cls_and_phase hd hA₀ hsame
    rw [hph]; rcases hε_pm with rfl | rfl <;> simp
  -- Part 2: finite basis of difference subspace `W_diff ≤ S_old`
  let Gen : Set S_old := { v : S_old | ∃ p₁ p₂ : ActiveSite d A₀,
    p₁.phase ≠ p₂.phase ∧ p₁.phase ≠ -p₂.phase ∧ (v : _) = p₁.cls - p₂.cls }
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent ℚ Gen
  have hB_fin : B.Finite := by
    by_contra hinf
    have : Infinite B := Set.infinite_coe_iff.mpr hinf
    let f := Infinite.natEmbedding B
    let M := Module.finrank ℚ S_old + 1
    have hli : LinearIndependent ℚ (fun m : Fin M => (f m.val).1) :=
      hB_li.comp (fun m : Fin M => f m.val) fun m₁ m₂ h => Fin.ext (f.injective h)
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, M] at hcard; omega
  let F₂ : Finset RadianCircle := hB_fin.toFinset.biUnion fun v =>
    if h : v ∈ Gen then
      let p₁ := h.choose
      let p₂ := h.choose_spec.choose
      {p₁.phase, -p₁.phase, p₂.phase, -p₂.phase}
    else ∅
  refine ⟨F₁ ∪ F₂, fun p hp => Finset.mem_union_left _ (hF₁ p hp), fun p₁ p₂ hne1 hne2 hdiff => ?_⟩
  refine Finset.mem_union_right _ ?_
  by_contra hnot_F₂
  have hv_mem : (⟨p₁.cls - p₂.cls, hdiff⟩ : S_old) ∈ Submodule.span ℚ B := by
    rw [hB_span]; exact Submodule.subset_span ⟨p₁, p₂, hne1, hne2, rfl⟩
  let K_B := hB_fin.toFinset.card
  let eB : Fin K_B ≃ hB_fin.toFinset := hB_fin.toFinset.equivFin.symm
  have hB_range : B = Set.range (fun i : Fin K_B => (eB i).1) := by
    ext v; constructor
    · intro hv; exact ⟨eB.symm ⟨v, hB_fin.mem_toFinset.mpr hv⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact hB_fin.mem_toFinset.mp (eB i).2
  rw [hB_range, Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c_B, hc_B⟩ := hv_mem
  have hv_gen : ∀ i : Fin K_B, (eB i).1 ∈ Gen := fun i => hB_sub (hB_fin.mem_toFinset.mp (eB i).2)
  let q₁ : Fin K_B → ActiveSite d A₀ := fun i => (hv_gen i).choose
  let q₂ : Fin K_B → ActiveSite d A₀ := fun i => (hv_gen i).choose_spec.choose
  have hq_eq : ∀ i : Fin K_B, ((eB i).1 : MeroGerm (A₀ : ℂ) ⧸ W_const (A₀ : ℂ)) = (q₁ i).cls - (q₂ i).cls :=
    fun i => (hv_gen i).choose_spec.choose_spec.2.2
  have hp₁_not_same_p₂ : ¬ p₁.sameSin p₂ := fun hs => by
    obtain ⟨ε, hε, _, hph⟩ := ActiveSite.sameSin_imp_cls_and_phase hd hA₀ hs
    rcases hε with rfl | rfl
    · exact hne1 (by simpa using hph)
    · exact hne2 (by simpa using hph)
  have hp₁_not_same_q : ∀ i : Fin K_B, ¬ p₁.sameSin (q₁ i) ∧ ¬ p₁.sameSin (q₂ i) := fun i => by
    have hmem_F₂ : ∀ θ ∈ ({(q₁ i).phase, -(q₁ i).phase, (q₂ i).phase, -(q₂ i).phase} : Finset RadianCircle),
        θ ∈ F₂ := fun θ hθ =>
      Finset.mem_biUnion.mpr ⟨(eB i).1, (eB i).2, by rw [dite_eq_left (hv_gen i)]; exact hθ⟩
    constructor <;> intro hs
    · obtain ⟨ε, hε, _, hph⟩ := ActiveSite.sameSin_imp_cls_and_phase hd hA₀ hs
      exact hnot_F₂ (hmem_F₂ p₁.phase (by rw [hph]; rcases hε with rfl | rfl <;> simp))
    · obtain ⟨ε, hε, _, hph⟩ := ActiveSite.sameSin_imp_cls_and_phase hd hA₀ hs
      exact hnot_F₂ (hmem_F₂ p₁.phase (by rw [hph]; rcases hε with rfl | rfl <;> simp))
  -- Deduplicate `{p₁, p₂} ∪ {q₁ i, q₂ i}` by `sinKey`
  let allSites : Finset (ActiveSite d A₀) :=
    {p₁, p₂} ∪ (Finset.univ.image q₁) ∪ (Finset.univ.image q₂)
  let keySet : Finset (Finset (HoloGerm (A₀ : ℂ))) := allSites.image sinKey
  let L := keySet.card
  let eK : Fin L ≃ keySet := (Fintype.equivFinOfCardEq (by simp [L])).symm
  have hrep_ex : ∀ j : Fin L, ∃ p ∈ allSites, sinKey p = (eK j).1 := fun j =>
    Finset.mem_image.mp (eK j).2
  choose rep hrep_mem hrep_key using hrep_ex
  have hrep_not : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → ¬ (rep j₁).sameSin (rep j₂) := fun j₁ j₂ hne hs =>
    hne (eK.injective (Subtype.ext (by rw [← hrep_key j₁, ← hrep_key j₂, (hsinKey_eq _ _).mpr hs])))
  have hrep_li := ActiveSite.linearIndependent_of_not_sameSin hd hA₀ rep hrep_not
  let idxOf : ∀ p ∈ allSites, Fin L := fun p hp =>
    eK.symm ⟨sinKey p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  have hcls_rep : ∀ p (hp : p ∈ allSites), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      p.cls = (ε : ℚ) • (rep (idxOf p hp)).cls := fun p hp => by
    have hsame : p.sameSin (rep (idxOf p hp)) := (hsinKey_eq _ _).mp (by
      rw [hrep_key]; simp [idxOf])
    obtain ⟨ε, hε, hcls, _⟩ := ActiveSite.sameSin_imp_cls_and_phase hd hA₀ hsame
    exact ⟨ε, hε, hcls⟩
  have hp₁_all : p₁ ∈ allSites := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hp₂_all : p₂ ∈ allSites := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hq₁_all : ∀ i, q₁ i ∈ allSites := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hq₂_all : ∀ i, q₂ i ∈ allSites := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  let j₁ := idxOf p₁ hp₁_all
  have hj₁_ne_p₂ : idxOf p₂ hp₂_all ≠ j₁ := fun h =>
    hp₁_not_same_p₂ ((hsinKey_eq p₁ p₂).mp (by
      have := congrArg (fun j => (eK j).1) h; simpa [j₁, idxOf] using this.symm))
  have hj₁_ne_q₁ : ∀ i, idxOf (q₁ i) (hq₁_all i) ≠ j₁ := fun i h =>
    (hp₁_not_same_q i).1 ((hsinKey_eq p₁ (q₁ i)).mp (by
      have := congrArg (fun j => (eK j).1) h; simpa [j₁, idxOf] using this.symm))
  have hj₁_ne_q₂ : ∀ i, idxOf (q₂ i) (hq₂_all i) ≠ j₁ := fun i h =>
    (hp₁_not_same_q i).2 ((hsinKey_eq p₁ (q₂ i)).mp (by
      have := congrArg (fun j => (eK j).1) h; simpa [j₁, idxOf] using this.symm))
  obtain ⟨ε₁, hε₁, hcl₁⟩ := hcls_rep p₁ hp₁_all
  obtain ⟨ε₂, _, hcl₂⟩ := hcls_rep p₂ hp₂_all
  choose εq₁ _ hclq₁ using fun i => hcls_rep (q₁ i) (hq₁_all i)
  choose εq₂ _ hclq₂ using fun i => hcls_rep (q₂ i) (hq₂_all i)
  let coeff : Fin L → ℚ := fun j =>
    (if j = j₁ then (ε₁ : ℚ) else 0) -
    (if j = idxOf p₂ hp₂_all then (ε₂ : ℚ) else 0) -
    ∑ i : Fin K_B, c_B i *
      ((if j = idxOf (q₁ i) (hq₁_all i) then (εq₁ i : ℚ) else 0) -
       (if j = idxOf (q₂ i) (hq₂_all i) then (εq₂ i : ℚ) else 0))
  have hsum_zero : ∑ j : Fin L, coeff j • (rep j).cls = 0 := by
    have hrel_cls : p₁.cls - p₂.cls - ∑ i : Fin K_B, c_B i • ((q₁ i).cls - (q₂ i).cls) = 0 := by
      have h1 := congrArg Subtype.val hc_B
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hq_eq] at h1
      exact sub_eq_zero.mpr h1.symm
    have hcl₁' : (ε₁ : ℚ) • (rep j₁).cls = p₁.cls := hcl₁.symm
    have hexp : ∑ j : Fin L, coeff j • (rep j).cls =
        p₁.cls - p₂.cls - ∑ i : Fin K_B, c_B i • ((q₁ i).cls - (q₂ i).cls) := by
      simp only [coeff, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hcl₁', ← hcl₂]
      congr 1
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_smul, ← hclq₁ i, ← hclq₂ i, smul_sub]
    rw [hexp, hrel_cls]
  have hcoeff_j₁ := Fintype.linearIndependent_iff.mp hrep_li coeff hsum_zero j₁
  have hcoeff_val : coeff j₁ = (ε₁ : ℚ) := by
    dsimp only [coeff]
    rw [ite_eq_left rfl, ite_eq_right hj₁_ne_p₂.symm, sub_zero]
    rw [Finset.sum_eq_zero fun i _ => by
      rw [ite_eq_right (hj₁_ne_q₁ i).symm, ite_eq_right (hj₁_ne_q₂ i).symm, sub_self, mul_zero],
      sub_zero]
  rw [hcoeff_val] at hcoeff_j₁
  rcases hε₁ with rfl | rfl <;> norm_num at hcoeff_j₁

end FiniteAvoidanceSet

section RelativeIntRatBasis

private lemma rat_clear_denom_mul (q : ℚ) (D : ℕ) (hdvd : q.den ∣ D) :
    ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * q := by
  have hmul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Int.cast_mul, Int.cast_natCast, ← hmul]
  linear_combination ((D / q.den : ℕ) : ℚ) * (Rat.mul_den_eq_num q).symm

private lemma relative_span_finrank {V : Type*} [AddCommGroup V] [Module ℚ V]
    {N_old N_new r_new : ℕ} (v_old : Fin N_old → V) (v_new : Fin N_new → V)
    (idx : Fin r_new → Fin N_new)
    (hli : LinearIndependent ℚ (fun l : Fin r_new =>
      (Submodule.span ℚ (Set.range v_old)).mkQ (v_new (idx l))))
    (hspan : Submodule.span ℚ (Set.range fun l : Fin r_new =>
        (Submodule.span ℚ (Set.range v_old)).mkQ (v_new (idx l))) =
      Submodule.span ℚ (Set.range fun j : Fin N_new =>
        (Submodule.span ℚ (Set.range v_old)).mkQ (v_new j))) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range v_old ∪ Set.range v_new)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range v_old)) + r_new := by
  classical
  let S_old : Submodule ℚ V := Submodule.span ℚ (Set.range v_old)
  let S_all : Submodule ℚ V := Submodule.span ℚ (Set.range v_old ∪ Set.range v_new)
  have : FiniteDimensional ℚ S_old := Module.Finite.iff_fg.mpr
    ⟨Finset.univ.image v_old, by simp [S_old, Finset.coe_image]⟩
  have : FiniteDimensional ℚ S_all := Module.Finite.iff_fg.mpr
    ⟨Finset.univ.image v_old ∪ Finset.univ.image v_new, by
      simp [S_all, Finset.coe_union, Finset.coe_image]⟩
  have hle : S_old ≤ S_all := Submodule.span_mono Set.subset_union_left
  let φ_quot : S_all →ₗ[ℚ] (V ⧸ S_old) := S_old.mkQ.comp S_all.subtype
  have hker : LinearMap.ker φ_quot = S_old.comap S_all.subtype := by
    ext ⟨v, hv⟩; simp [φ_quot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range φ_quot = Submodule.span ℚ (Set.range fun l => S_old.mkQ (v_new (idx l))) := by
    rw [hspan]; apply le_antisymm
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      refine Submodule.span_induction (p := fun w _ => S_old.mkQ w ∈ Submodule.span ℚ _)
        (fun w hw => ?_) (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
      rcases hw with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have h0 : S_old.mkQ (v_old i) = 0 :=
          (Submodule.Quotient.mk_eq_zero S_old).mpr (Submodule.subset_span ⟨i, rfl⟩)
        rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨j, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨v_new j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ_quot
  have hker_eq : Module.finrank ℚ (LinearMap.ker φ_quot) = Module.finrank ℚ S_old := by
    rw [hker]; exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hrng_eq : Module.finrank ℚ (LinearMap.range φ_quot) = r_new := by
    rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]
  change Module.finrank ℚ S_all = Module.finrank ℚ S_old + r_new
  omega

private lemma linearIndependent_const_smul {W : Type*} [AddCommGroup W] [Module ℚ W]
    {r : ℕ} {v : Fin r → W} {c : ℚ} (hc : c ≠ 0) (hv : LinearIndependent ℚ v) :
    LinearIndependent ℚ (fun l : Fin r => c • v l) := by
  rw [Fintype.linearIndependent_iff]; intro a ha l
  have ha' : ∑ i : Fin r, (a i * c) • v i = 0 := by
    rw [← ha]; exact Finset.sum_congr rfl fun i _ => mul_smul (a i) c (v i)
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ ha' l)).resolve_right hc

private lemma rel_basis_ker_iff {G W : Type*} [AddCommGroup G] [AddCommGroup W] [Module ℚ W]
    (F : G →+ W) {N r : ℕ} (x : Fin N → G) (u : Fin r → G) (P : Fin N → Fin r → ℤ) (x₀ : Fin N → G)
    (hx : ∀ j, x j = (∑ l : Fin r, P j l • u l) + x₀ j) (hx₀ : ∀ j, F (x₀ j) = 0)
    (hli : LinearIndependent ℚ (fun l : Fin r => F (u l))) :
    (∀ j : Fin N, F (x j) = 0 ↔ ∀ l : Fin r, P j l = 0) ∧
    (∀ j₁ j₂ : Fin N, F (x j₁) - F (x j₂) = 0 ↔ ∀ l : Fin r, P j₁ l = P j₂ l) := by
  have hFx : ∀ j : Fin N, F (x j) = ∑ l : Fin r, (P j l : ℚ) • F (u l) := fun j => by
    rw [hx j, map_add, hx₀ j, add_zero, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
  refine ⟨fun j => ?_, fun j₁ j₂ => ?_⟩
  · rw [hFx j]; constructor
    · intro h0 l; exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 l)
    · intro hall; exact Finset.sum_eq_zero fun l _ => by rw [hall l, Int.cast_zero, zero_smul]
  · rw [hFx j₁, hFx j₂, ← Finset.sum_sub_distrib]
    have hsub : ∑ l : Fin r, ((P j₁ l : ℚ) • F (u l) - (P j₂ l : ℚ) • F (u l)) =
        ∑ l : Fin r, ((P j₁ l - P j₂ l : ℤ) : ℚ) • F (u l) :=
      Finset.sum_congr rfl fun l _ => by rw [Int.cast_sub, sub_smul]
    rw [hsub]; constructor
    · intro h0 l; exact sub_eq_zero.mp (Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 l))
    · intro hall; exact Finset.sum_eq_zero fun l _ => by rw [hall l, sub_self, Int.cast_zero, zero_smul]

private lemma rel_basis_quot_props {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
    (q : G →+ V) {N_old N_new r_new : ℕ}
    (x_old : Fin N_old → G) (x_new : Fin N_new → G) (idx : Fin r_new → Fin N_new)
    {D D₀ : ℕ} (hD_pos : 0 < D) (hD₀_pos : 0 < D₀)
    (u_new : Fin r_new → G) (P : Fin N_new → Fin r_new → ℤ)
    (x₀ : Fin N_new → G) (Q₀ : Fin N_new → Fin N_old → ℤ)
    (hli_idx : LinearIndependent ℚ (fun l : Fin r_new =>
      (Submodule.span ℚ (Set.range fun i : Fin N_old => q (x_old i))).mkQ (q (x_new (idx l)))))
    (hu_def : ∀ l : Fin r_new, (D : ℤ) • u_new l = x_new (idx l))
    (hx_eq : ∀ j : Fin N_new, x_new j = (∑ l : Fin r_new, P j l • u_new l) + x₀ j)
    (hx₀_q : ∀ j : Fin N_new, (D₀ : ℤ) • q (x₀ j) = ∑ i : Fin N_old, Q₀ j i • q (x_old i)) :
    let S_old : Submodule ℚ V := Submodule.span ℚ (Set.range fun i : Fin N_old => q (x_old i))
    (∀ j : Fin N_new, q (x_new j) ∈ S_old ↔ ∀ l : Fin r_new, P j l = 0) ∧
    (∀ j₁ j₂ : Fin N_new, q (x_new j₁) - q (x_new j₂) ∈ S_old ↔ ∀ l : Fin r_new, P j₁ l = P j₂ l) := by
  intro S_old
  let π : V →ₗ[ℚ] (V ⧸ S_old) := S_old.mkQ
  let F : G →+ (V ⧸ S_old) := π.toAddMonoidHom.comp q
  have hx₀_old : ∀ j : Fin N_new, q (x₀ j) ∈ S_old := fun j => by
    have hmem : (D₀ : ℚ) • q (x₀ j) ∈ S_old := by
      rw [show (D₀ : ℚ) • q (x₀ j) = (D₀ : ℤ) • q (x₀ j) by
        rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast], hx₀_q j]
      exact S_old.sum_mem fun i _ => by
        rw [← Int.cast_smul_eq_zsmul ℚ]
        exact S_old.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hinv := S_old.smul_mem (D₀ : ℚ)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD₀_pos.ne'), one_smul] at hinv
  have hpi_u : ∀ l : Fin r_new, F (u_new l) = (D : ℚ)⁻¹ • F (x_new (idx l)) := fun l => by
    have h1 := congrArg F (hu_def l)
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast] at h1
    have h2 := congrArg ((D : ℚ)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne'), one_smul] at h2
    exact h2
  have hli_u : LinearIndependent ℚ (fun l : Fin r_new => F (u_new l)) := by
    have hfun : (fun l : Fin r_new => F (u_new l)) = fun l => (D : ℚ)⁻¹ • F (x_new (idx l)) := funext hpi_u
    rw [hfun]
    exact linearIndependent_const_smul (inv_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne')) hli_idx
  have hker := rel_basis_ker_iff F x_new u_new P x₀ hx_eq
    (fun j => (Submodule.Quotient.mk_eq_zero S_old).mpr (hx₀_old j)) hli_u
  refine ⟨fun j => (Submodule.Quotient.mk_eq_zero S_old).symm.trans (hker.1 j), fun j₁ j₂ => ?_⟩
  refine (Submodule.Quotient.mk_eq_zero S_old).symm.trans ?_
  change π (q (x_new j₁) - q (x_new j₂)) = 0 ↔ _
  rw [π.map_sub]; exact hker.2 j₁ j₂

private lemma relative_int_ratBasis_of_decomp {z₀ : ℂ} {N_old N_new r_new : ℕ}
    (x_old : Fin N_old → HoloGerm z₀) (x_new : Fin N_new → HoloGerm z₀)
    (idx : Fin r_new → Fin N_new)
    (hli_idx : LinearIndependent ℚ (fun l : Fin r_new =>
      (Submodule.span ℚ (Set.range fun i : Fin N_old =>
        qModConst z₀ (algebraMap (HoloGerm z₀) (MeroGerm z₀) (x_old i)))).mkQ
        (qModConst z₀ (algebraMap (HoloGerm z₀) (MeroGerm z₀) (x_new (idx l))))))
    (qP : Fin N_new → Fin r_new → ℚ) (qO : Fin N_new → Fin N_old → ℚ) (c_raw : Fin N_new → ℂ)
    (hdecomp_eq : ∀ j : Fin N_new,
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (x_new j) =
        (∑ l : Fin r_new, qP j l • algebraMap (HoloGerm z₀) (MeroGerm z₀) (x_new (idx l))) +
        (∑ i : Fin N_old, qO j i • algebraMap (HoloGerm z₀) (MeroGerm z₀) (x_old i)) +
        algebraMap ℂ (MeroGerm z₀) (c_raw j)) :
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    let S_old : Submodule ℚ (MeroGerm z₀ ⧸ W_const z₀) :=
      Submodule.span ℚ (Set.range fun i : Fin N_old => qModConst z₀ (ι (x_old i)))
    ∃ (D D₀ : ℕ) (_ : 0 < D) (_ : 0 < D₀)
      (u_new : Fin r_new → HoloGerm z₀) (P : Fin N_new → Fin r_new → ℤ)
      (x₀ : Fin N_new → HoloGerm z₀) (Q₀ : Fin N_new → Fin N_old → ℤ) (c₀ : Fin N_new → ℂ),
      (∀ l : Fin r_new, (D : ℤ) • u_new l = x_new (idx l)) ∧
      (∀ j : Fin N_new, x_new j = (∑ l : Fin r_new, P j l • u_new l) + x₀ j) ∧
      (∀ j : Fin N_new, (D₀ : ℤ) • x₀ j =
        (∑ i : Fin N_old, Q₀ j i • x_old i) + algebraMap ℂ (HoloGerm z₀) (c₀ j)) ∧
      (∀ j : Fin N_new, qModConst z₀ (ι (x_new j)) ∈ S_old ↔ ∀ l : Fin r_new, P j l = 0) ∧
      (∀ j₁ j₂ : Fin N_new,
        qModConst z₀ (ι (x_new j₁)) - qModConst z₀ (ι (x_new j₂)) ∈ S_old ↔
          ∀ l : Fin r_new, P j₁ l = P j₂ l) := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let q : HoloGerm z₀ →+ (MeroGerm z₀ ⧸ W_const z₀) :=
    (qModConst z₀).toAddMonoidHom.comp ι.toAddMonoidHom
  let D : ℕ := ∏ j : Fin N_new, ∏ l : Fin r_new, (qP j l).den
  let D₀ : ℕ := ∏ j : Fin N_new, ∏ i : Fin N_old, (qO j i).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => Finset.prod_pos fun l _ => (qP j l).pos
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (qO j i).pos
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let u_new : Fin r_new → HoloGerm z₀ := fun l => algebraMap ℂ (HoloGerm z₀) (D : ℂ)⁻¹ * x_new (idx l)
  let P : Fin N_new → Fin r_new → ℤ := fun j l => (qP j l).num * ((D / (qP j l).den : ℕ) : ℤ)
  let Q₀ : Fin N_new → Fin N_old → ℤ := fun j i => (qO j i).num * ((D₀ / (qO j i).den : ℕ) : ℤ)
  let x₀ : Fin N_new → HoloGerm z₀ := fun j => x_new j - ∑ l : Fin r_new, P j l • u_new l
  let c₀ : Fin N_new → ℂ := fun j => (D₀ : ℂ) * c_raw j
  have hP_cast : ∀ j l, (P j l : ℚ) = (D : ℚ) * qP j l := fun j l =>
    rat_clear_denom_mul (qP j l) D
      (dvd_trans (Finset.dvd_prod_of_mem (fun l' => (qP j l').den) (Finset.mem_univ l))
        (Finset.dvd_prod_of_mem (fun j' => ∏ l', (qP j' l').den) (Finset.mem_univ j)))
  have hQ₀_cast : ∀ j i, (Q₀ j i : ℚ) = (D₀ : ℚ) * qO j i := fun j i =>
    rat_clear_denom_mul (qO j i) D₀
      (dvd_trans (Finset.dvd_prod_of_mem (fun i' => (qO j i').den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun j' => ∏ i', (qO j' i').den) (Finset.mem_univ j)))
  have hu_def : ∀ l : Fin r_new, (D : ℤ) • u_new l = x_new (idx l) := fun l => by
    dsimp only [u_new]
    rw [zsmul_eq_mul, Int.cast_natCast,
      show (D : HoloGerm z₀) = algebraMap ℂ (HoloGerm z₀) (D : ℂ) from (map_natCast _ D).symm,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ hD_ne, map_one, one_mul]
  have hsum_P_eq : ∀ j : Fin N_new,
      ι (∑ l : Fin r_new, P j l • u_new l) = ∑ l : Fin r_new, qP j l • ι (x_new (idx l)) := fun j => by
    rw [map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [u_new]
    rw [Rat.smul_def, ← map_ratCast (algebraMap ℂ (MeroGerm z₀)) (qP j l),
      map_zsmul, zsmul_eq_mul, map_mul,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
      show (P j l : MeroGerm z₀) = algebraMap ℂ (MeroGerm z₀) (P j l : ℂ) from (map_intCast _ _).symm,
      ← mul_assoc, ← map_mul]
    congr 2
    have hC : (P j l : ℂ) = (D : ℂ) * (qP j l : ℂ) := by
      simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
        congrArg (Rat.cast : ℚ → ℂ) (hP_cast j l)
    rw [hC, mul_comm (D : ℂ), mul_assoc, mul_inv_cancel₀ hD_ne, mul_one]
  have hx₀_eq : ∀ j : Fin N_new, (D₀ : ℤ) • x₀ j =
      (∑ i : Fin N_old, Q₀ j i • x_old i) + algebraMap ℂ (HoloGerm z₀) (c₀ j) := fun j => by
    apply IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
    have h1 : ι (x₀ j) = (∑ i : Fin N_old, qO j i • ι (x_old i)) + algebraMap ℂ (MeroGerm z₀) (c_raw j) := by
      dsimp only [x₀]; rw [map_sub, hsum_P_eq j, hdecomp_eq j]; ring
    rw [map_zsmul, h1, map_add, map_sum,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
      zsmul_eq_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
    have hD₀m : (D₀ : MeroGerm z₀) = algebraMap ℂ (MeroGerm z₀) (D₀ : ℂ) := (map_natCast _ D₀).symm
    rw [hD₀m, ← map_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hC : (D₀ : ℂ) * (qO j i : ℂ) = (Q₀ j i : ℂ) := by
      simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
        congrArg (Rat.cast : ℚ → ℂ) (hQ₀_cast j i).symm
    rw [Rat.smul_def, ← map_ratCast (algebraMap ℂ (MeroGerm z₀)) (qO j i),
      ← mul_assoc, ← map_mul, map_zsmul, zsmul_eq_mul, hC, map_intCast]
  have hx₀_q : ∀ j : Fin N_new, (D₀ : ℤ) • q (x₀ j) = ∑ i : Fin N_old, Q₀ j i • q (x_old i) := fun j => by
    have h1 := congrArg q (hx₀_eq j)
    rw [map_zsmul, map_add, map_sum] at h1
    have hc : q (algebraMap ℂ (HoloGerm z₀) (c₀ j)) = 0 :=
      (qModConst_eq_zero_iff _).mpr ((holoGermDeriv z₀).map_algebraMap _)
    rw [hc, add_zero] at h1
    rw [h1]; exact Finset.sum_congr rfl fun i _ => map_zsmul q _ _
  have hprops := rel_basis_quot_props q x_old x_new idx hD_pos hD₀_pos u_new P x₀ Q₀
    hli_idx hu_def (fun j => by dsimp only [x₀]; abel) hx₀_q
  exact ⟨D, D₀, hD_pos, hD₀_pos, u_new, P, x₀, Q₀, c₀, hu_def,
    fun j => by dsimp only [x₀]; abel, hx₀_eq, hprops.1, hprops.2⟩

/-- **Relative Integer-Cleared `ℚ`-Basis (`R08` L106)**:
Given old germs `x_old : Fin N_old → HoloGerm z₀` and new germs `x_new : Fin N_new → HoloGerm z₀`,
extracts an integer-cleared relative `ℚ`-basis `u_new : Fin r_new → HoloGerm z₀` over
`S_old = span_ℚ(x_old mod ℂ)` such that:
1. `finrank ℚ S_all = finrank ℚ S_old + r_new`,
2. `(D : ℤ) • u_new l = x_new (idx l)` (`D > 0`),
3. `x_new j = ∑ l, P j l • u_new l + x₀ j`, where each `x₀ j` is a `ℚ`-linear combination of
   `x_old` plus a constant in `ℂ` (cleared by a common `D₀ > 0`),
4. `qModConst (ι (x_new j)) ∈ S_old ↔ ∀ l, P j l = 0`, and
   `qModConst (ι (x_new j₁)) - qModConst (ι (x_new j₂)) ∈ S_old ↔ ∀ l, P j₁ l = P j₂ l`. -/
theorem exists_relative_int_ratBasis {z₀ : ℂ} {N_old N_new : ℕ}
    (x_old : Fin N_old → HoloGerm z₀) (x_new : Fin N_new → HoloGerm z₀) :
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    let S_old : Submodule ℚ (MeroGerm z₀ ⧸ W_const z₀) :=
      Submodule.span ℚ (Set.range fun i : Fin N_old => qModConst z₀ (ι (x_old i)))
    let S_all : Submodule ℚ (MeroGerm z₀ ⧸ W_const z₀) :=
      Submodule.span ℚ (Set.range (fun i : Fin N_old => qModConst z₀ (ι (x_old i))) ∪
        Set.range (fun j : Fin N_new => qModConst z₀ (ι (x_new j))))
    ∃ (r_new : ℕ) (idx : Fin r_new → Fin N_new) (D D₀ : ℕ) (_ : 0 < D) (_ : 0 < D₀)
      (u_new : Fin r_new → HoloGerm z₀) (P : Fin N_new → Fin r_new → ℤ)
      (x₀ : Fin N_new → HoloGerm z₀) (Q₀ : Fin N_new → Fin N_old → ℤ) (c₀ : Fin N_new → ℂ),
      Module.finrank ℚ S_all = Module.finrank ℚ S_old + r_new ∧
      (∀ l : Fin r_new, (D : ℤ) • u_new l = x_new (idx l)) ∧
      (∀ j : Fin N_new, x_new j = (∑ l : Fin r_new, P j l • u_new l) + x₀ j) ∧
      (∀ j : Fin N_new, (D₀ : ℤ) • x₀ j =
        (∑ i : Fin N_old, Q₀ j i • x_old i) + algebraMap ℂ (HoloGerm z₀) (c₀ j)) ∧
      (∀ j : Fin N_new, qModConst z₀ (ι (x_new j)) ∈ S_old ↔ ∀ l : Fin r_new, P j l = 0) ∧
      (∀ j₁ j₂ : Fin N_new,
        qModConst z₀ (ι (x_new j₁)) - qModConst z₀ (ι (x_new j₂)) ∈ S_old ↔
          ∀ l : Fin r_new, P j₁ l = P j₂ l) := by
  classical
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let V := MeroGerm z₀ ⧸ W_const z₀
  let S_old : Submodule ℚ V := Submodule.span ℚ (Set.range fun i => qModConst z₀ (ι (x_old i)))
  let S_all : Submodule ℚ V := Submodule.span ℚ
    (Set.range (fun i => qModConst z₀ (ι (x_old i))) ∪ Set.range (fun j => qModConst z₀ (ι (x_new j))))
  let π : V →ₗ[ℚ] (V ⧸ S_old) := S_old.mkQ
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent ℚ (Set.range fun j : Fin N_new => π (qModConst z₀ (ι (x_new j))))
  have hI_fin : I.Finite := (Set.finite_range _).subset hI_sub
  let r_new := hI_fin.toFinset.card
  let eI : Fin r_new ≃ hI_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [r_new])).symm
  have hch : ∀ l : Fin r_new, ∃ j : Fin N_new, π (qModConst z₀ (ι (x_new j))) = (eI l).1 :=
    fun l => hI_sub (hI_fin.mem_toFinset.mp (eI l).2)
  choose idx hidx using hch
  have hli_idx : LinearIndependent ℚ (fun l : Fin r_new => π (qModConst z₀ (ι (x_new (idx l))))) := by
    have hcomp : (fun l : Fin r_new => π (qModConst z₀ (ι (x_new (idx l))))) =
        Subtype.val ∘ (fun l : Fin r_new => (⟨(eI l).1, hI_fin.mem_toFinset.mp (eI l).2⟩ : I)) :=
      funext fun l => hidx l
    rw [hcomp]
    exact hI_li.comp _ fun l₁ l₂ h =>
      eI.injective (Subtype.ext (congrArg (Subtype.val : I → V ⧸ S_old) h))
  have hI_rng : I = Set.range (fun l : Fin r_new => π (qModConst z₀ (ι (x_new (idx l))))) := by
    ext v; constructor
    · intro hv; exact ⟨eI.symm ⟨v, hI_fin.mem_toFinset.mpr hv⟩, by dsimp only; rw [hidx]; simp⟩
    · rintro ⟨l, rfl⟩; dsimp only; rw [hidx l]; exact hI_fin.mem_toFinset.mp (eI l).2
  have hfinrank : Module.finrank ℚ S_all = Module.finrank ℚ S_old + r_new :=
    relative_span_finrank (fun i => qModConst z₀ (ι (x_old i)))
      (fun j => qModConst z₀ (ι (x_new j))) idx hli_idx (hI_rng ▸ hI_span)
  -- Express each `x_new j` in terms of `x_new (idx l)`, `x_old i`, and constants
  have hdecomp : ∀ j : Fin N_new, ∃ (qP : Fin r_new → ℚ) (qO : Fin N_old → ℚ) (c : ℂ),
      ι (x_new j) = (∑ l : Fin r_new, qP l • ι (x_new (idx l))) +
        (∑ i : Fin N_old, qO i • ι (x_old i)) + algebraMap ℂ (MeroGerm z₀) c := fun j => by
    have hmem : π (qModConst z₀ (ι (x_new j))) ∈ Submodule.span ℚ I := by
      rw [hI_span]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [hI_rng, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨qP, hqP⟩ := hmem
    have hrem_old : qModConst z₀ (ι (x_new j)) - ∑ l : Fin r_new, qP l • qModConst z₀ (ι (x_new (idx l))) ∈ S_old := by
      rw [← Submodule.Quotient.mk_eq_zero S_old]
      change π (qModConst z₀ (ι (x_new j)) - ∑ l, qP l • qModConst z₀ (ι (x_new (idx l)))) = 0
      rw [map_sub, map_sum]; simp_rw [map_smul]; rw [hqP, sub_self]
    rw [Submodule.mem_span_range_iff_exists_fun] at hrem_old
    obtain ⟨qO, hqO⟩ := hrem_old
    have hdiff0 : qModConst z₀ (ι (x_new j) - (∑ l, qP l • ι (x_new (idx l))) -
        ∑ i, qO i • ι (x_old i)) = 0 := by
      rw [map_sub, map_sub, map_sum, map_sum]; simp_rw [map_smul]; rw [hqO, sub_self]
    obtain ⟨c, hc⟩ := (qModConst_mem_iff_exists_const _).mp hdiff0
    exact ⟨qP, qO, c, by linear_combination hc⟩
  choose qP qO c_raw hdecomp_eq using hdecomp
  obtain ⟨D, D₀, hD_pos, hD₀_pos, u_new, P, x₀, Q₀, c₀, hrest⟩ :=
    relative_int_ratBasis_of_decomp x_old x_new idx hli_idx qP qO c_raw hdecomp_eq
  exact ⟨r_new, idx, D, D₀, hD_pos, hD₀_pos, u_new, P, x₀, Q₀, c₀, hfinrank, hrest⟩

end RelativeIntRatBasis

end SmallParameterStandardMap.Rigidity.R08
