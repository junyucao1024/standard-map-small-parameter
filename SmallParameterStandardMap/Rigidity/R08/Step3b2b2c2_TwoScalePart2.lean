module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b2c1b_AvoidanceAndRelBasis
public import SmallParameterStandardMap.Rigidity.R08.Step3b2a_ZeroSetNullity

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b2c2, `≤ 600` lines): Two-Scale Rigidity (`UniformSaddleDataProp` Part 2)

Completes the two-scale relative Ax-Schanuel rigidity argument (`R08` L101–110):
for `A ∈ (0, ∞) \ D_exc_1_R08 γ hγ`, `B > 0`, and `d, d' ∈ {.constant, .alternating γ}`,
if `S ⊆ Fin d.period × RadianTorus` has `0 < scheduleArea d (closure S)` and every `z ∈ S`
has a saddle periodic return trace-matched with some periodic return of `(B, d')`, then
`d' = d ∧ B = A`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators Topology

section TwoScaleHelpers

private structure MatchedPair (d d' : SineSchedule) {A B : ℝ} {φ : ℂ → ℂ}
    (hφ_an : AnalyticAt ℂ φ (A : ℂ)) (hφ_val : φ (A : ℂ) = (B : ℂ)) where
  b₁ : SaddleBranch d
  b₂ : SaddleBranch d'
  hA₁ : b₁.A₀ = A
  hA₂ : b₂.A₀ = B
  htr : (fun z => b₂.cTrace (φ z)) =ᶠ[𝓝 (A : ℂ)] b₁.cTrace

private def MatchedPair.germs {d d' : SineSchedule} {A B : ℝ} {φ : ℂ → ℂ}
    {hφ_an : AnalyticAt ℂ φ (A : ℂ)} {hφ_val : φ (A : ℂ) = (B : ℂ)}
    (p : MatchedPair d d' hφ_an hφ_val) : Fin (p.b₁.n + p.b₂.n) → HoloGerm (A : ℂ) := fun s =>
  match finSumFinEquiv.symm s with
  | Sum.inl i => mkHoloGerm (p.b₁.cPhase i)
      (p.b₁.cPhase_analyticAt i (by rw [p.hA₁]; exact Metric.mem_ball_self p.b₁.hr))
  | Sum.inr j => holoGermCompAt hφ_an hφ_val
      (mkHoloGerm (p.b₂.cPhase j)
        (p.b₂.cPhase_analyticAt j (by rw [p.hA₂]; exact Metric.mem_ball_self p.b₂.hr)))

private lemma saddleBranch_cyclic_holoGerm_eq {d : SineSchedule} (b : SaddleBranch d)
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

/-- Every exponential germ `exp(i x)` of a matched pair is algebraic over any intermediate field
`K` containing `A_m`, `B_m`, and all phase germs `p.germs s`. -/
private lemma MatchedPair.expI_isAlgebraic_over {d d' : SineSchedule}
    (hd : ∀ k, 0 < d.entry k) (hd' : ∀ k, 0 < d'.entry k)
    {A B : ℝ} {φ : ℂ → ℂ} {hφ_an : AnalyticAt ℂ φ (A : ℂ)} {hφ_val : φ (A : ℂ) = (B : ℂ)}
    (hdφ : deriv φ (A : ℂ) ≠ 0) (p : MatchedPair d d' hφ_an hφ_val)
    (K : IntermediateField ℂ (MeroGerm (A : ℂ)))
    (hA_mem : algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (holoGermVar (A : ℂ)) ∈ K)
    (hB_mem : algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (mkHoloGerm φ hφ_an) ∈ K)
    (hx_mem : ∀ s, algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (p.germs s) ∈ K) :
    ∀ s, IsAlgebraic K (algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (holoGermExpI (p.germs s))) := by
  let ι := algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ))
  have hA_ne : ι (holoGermVar (A : ℂ)) ≠ 0 := fun h0 => by
    have h1 := congrArg (meroGermDeriv (A : ℂ)) h0
    rw [meroGermDeriv_algebraMap, holoGermDeriv_var, map_one, map_zero] at h1; exact one_ne_zero h1
  have hB_ne : ι (mkHoloGerm φ hφ_an) ≠ 0 := fun h0 => by
    have h1 := congrArg (meroGermDeriv (A : ℂ)) h0
    rw [meroGermDeriv_algebraMap, map_zero] at h1
    have h2 : holoGermDeriv (A : ℂ) (mkHoloGerm φ hφ_an) = 0 :=
      IsFractionRing.injective (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (by rw [h1, map_zero])
    exact hdφ (congrArg (evalHoloGerm (A : ℂ)) h2)
  obtain ⟨c₁, hc₁⟩ := saddleBranch_cyclic_holoGerm_eq p.b₁ p.hA₁
  obtain ⟨c₂, hc₂⟩ := saddleBranch_cyclic_holoGerm_eq p.b₂ p.hA₂
  intro s
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s
  · refine isAlgebraic_expI_of_sin_mem K _ ?_
    have hrec := congrArg ι (hc₁ i)
    have hgi : ∀ i' : Fin p.b₁.n,
        p.germs (finSumFinEquiv (Sum.inl i')) =
          mkHoloGerm (p.b₁.cPhase i') (p.b₁.cPhase_analyticAt i' (by rw [p.hA₁]; exact Metric.mem_ball_self p.b₁.hr)) :=
      fun i' => by simp only [MatchedPair.germs, Equiv.symm_apply_apply]
    simp only [ι, map_add, map_sub, map_zsmul, map_mul,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ))] at hrec
    have hd_ne : (d.entry (p.b₁.i₀.val + i.val) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd _).ne'
    have hKd_ne : ι (holoGermVar (A : ℂ)) * algebraMap ℂ (MeroGerm (A : ℂ)) (d.entry (p.b₁.i₀.val + i.val) : ℂ) ≠ 0 :=
      mul_ne_zero hA_ne ((map_ne_zero_iff _ (algebraMap ℂ _).injective).mpr hd_ne)
    have hL_mem : ι (holoGermVar (A : ℂ)) * algebraMap ℂ (MeroGerm (A : ℂ)) (d.entry (p.b₁.i₀.val + i.val) : ℂ) *
        ι (holoGermSin (p.germs (finSumFinEquiv (Sum.inl i)))) ∈ K := by
      rw [hgi i]; dsimp only [ι]
      rw [← hrec, ← hgi _, ← hgi _, ← hgi _]
      refine K.add_mem (K.sub_mem (K.add_mem (hx_mem _) (hx_mem _)) ?_) (K.algebraMap_mem _)
      rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm (A : ℂ)))]
      exact K.mul_mem (K.algebraMap_mem _) (hx_mem _)
    rw [← mul_div_cancel_left₀ (ι (holoGermSin _)) hKd_ne]
    exact K.div_mem hL_mem (K.mul_mem hA_mem (K.algebraMap_mem _))
  · refine isAlgebraic_expI_of_sin_mem K _ ?_
    have hpull := congrArg (fun g => ι (holoGermCompAt hφ_an hφ_val g)) (hc₂ j)
    simp only [ι, map_add, map_sub, map_zsmul, map_mul, holoGermCompAt_algebraMap,
      holoGermCompAt_var, holoGermCompAt_sin,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ))] at hpull
    have hgj : ∀ j' : Fin p.b₂.n,
        p.germs (finSumFinEquiv (Sum.inr j')) =
          holoGermCompAt hφ_an hφ_val
            (mkHoloGerm (p.b₂.cPhase j') (p.b₂.cPhase_analyticAt j' (by rw [p.hA₂]; exact Metric.mem_ball_self p.b₂.hr))) :=
      fun j' => by simp only [MatchedPair.germs, Equiv.symm_apply_apply]
    have hd_ne : (d'.entry (p.b₂.i₀.val + j.val) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd' _).ne'
    have hKd_ne : ι (mkHoloGerm φ hφ_an) * algebraMap ℂ (MeroGerm (A : ℂ)) (d'.entry (p.b₂.i₀.val + j.val) : ℂ) ≠ 0 :=
      mul_ne_zero hB_ne ((map_ne_zero_iff _ (algebraMap ℂ _).injective).mpr hd_ne)
    have hL_mem : ι (mkHoloGerm φ hφ_an) * algebraMap ℂ (MeroGerm (A : ℂ)) (d'.entry (p.b₂.i₀.val + j.val) : ℂ) *
        ι (holoGermSin (p.germs (finSumFinEquiv (Sum.inr j)))) ∈ K := by
      rw [hgj j]; dsimp only [ι]
      rw [← hpull, ← hgj _, ← hgj _, ← hgj _]
      refine K.add_mem (K.sub_mem (K.add_mem (hx_mem _) (hx_mem _)) ?_) (K.algebraMap_mem _)
      rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm (A : ℂ)))]
      exact K.mul_mem (K.algebraMap_mem _) (hx_mem _)
    rw [← mul_div_cancel_left₀ (ι (holoGermSin _)) hKd_ne]
    exact K.div_mem hL_mem (K.mul_mem hB_mem (K.algebraMap_mem _))

private lemma finTrdeg_adjoin_of_finite {k M : Type*} [Field k] [Field M] [Algebra k M]
    {T : Set M} (hT : T.Finite) : FinTrdeg k (IntermediateField.adjoin k T) :=
  ⟨⊤, IntermediateField.fg_top_iff.mpr
    (IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite hT)), inferInstance⟩

private lemma trdeg_mono_of_le {k M : Type} [Field k] [Field M] [Algebra k M]
    {K₁ K₂ : IntermediateField k M} (hle : K₁ ≤ K₂) :
    Algebra.trdeg k K₁ ≤ Algebra.trdeg k K₂ := by
  let _ : Algebra K₁ K₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k K₁ K₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul K₁ K₂ :=
    (faithfulSMul_iff_algebraMap_injective K₁ K₂).mpr (algebraMap K₁ K₂).injective
  have : FaithfulSMul k K₁ :=
    (faithfulSMul_iff_algebraMap_injective k K₁).mpr (algebraMap k K₁).injective
  rw [← trdeg_add_eq (A := K₂) k K₁]; exact le_self_add

private lemma trdeg_ge_one_of_transcendental_mem {k M : Type} [Field k] [Field M] [Algebra k M]
    (K : IntermediateField k M) {x : M} (hxK : x ∈ K) (htr : Transcendental k x) :
    (1 : Cardinal) ≤ Algebra.trdeg k K := by
  let w : K := ⟨x, hxK⟩
  have hw_ind : AlgebraicIndependent k ((↑) : ({w} : Set K) → K) := by
    have hfun : (K.val ∘ ((↑) : ({w} : Set K) → K)) = fun _ : ({w} : Set K) => x :=
      funext fun ⟨y, hy⟩ => by simp only [Function.comp_apply, Set.mem_singleton_iff.mp hy, w]; rfl
    have h0 : AlgebraicIndependent k (K.val ∘ ((↑) : ({w} : Set K) → K)) := by
      rw [hfun]; exact algIndep_unique_of_transcendental htr
    exact h0.of_comp K.val
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.univ : Set K)) K :=
    ⟨fun y => isAlgebraic_algebraMap (⟨y, Algebra.subset_adjoin (Set.mem_univ y)⟩ :
      Algebra.adjoin k (Set.univ : Set K))⟩
  obtain ⟨B, hB_ge, _, hB_tb⟩ := exists_isTranscendenceBasis_between ({w} : Set K) Set.univ
    (Set.subset_univ _) hw_ind
  rw [← hB_tb.cardinalMk_eq_trdeg]
  calc (1 : Cardinal) = Cardinal.mk ({w} : Set K) := by simp
    _ ≤ Cardinal.mk B := Cardinal.mk_le_mk_of_subset hB_ge

/-- Ax-Schanuel lower bound: for any finite germ array `x : Fin N → HoloGerm z₀`,
`finrank ℚ (span_ℚ(x mod ℂ)) + 1 ≤ trdeg ℂ (adjoin ℂ ({A_m, B_m} ∪ x ∪ expI x))`. -/
private lemma rank_add_one_le_trdeg {z₀ : ℂ} {N : ℕ} (x : Fin N → HoloGerm z₀)
    (B_m : MeroGerm z₀) :
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    let A_m := ι (holoGermVar z₀)
    let S_sub : Submodule ℚ (MeroGerm z₀ ⧸ W_const z₀) :=
      Submodule.span ℚ (Set.range fun i : Fin N => qModConst z₀ (ι (x i)))
    let K : IntermediateField ℂ (MeroGerm z₀) :=
      IntermediateField.adjoin ℂ
        ({A_m, B_m} ∪ Set.range (fun i => ι (x i)) ∪ Set.range (fun i => ι (holoGermExpI (x i))))
    ((Module.finrank ℚ S_sub + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ K := by
  classical
  intro ι A_m S_sub K
  obtain ⟨r, idx, D, hD_pos, u, P, c, hu_def, hu_ind_mod, hx_eq⟩ := exists_int_ratBasis_mod_const x
  have hrank_le : Module.finrank ℚ S_sub ≤ r := by
    let Ru : Set (MeroGerm z₀ ⧸ W_const z₀) := Set.range fun l : Fin r => qModConst z₀ (ι (u l))
    have hsub : S_sub ≤ Submodule.span ℚ Ru := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩; dsimp only
      rw [hx_eq i, map_add, map_add, (qModConst_eq_zero_iff _).mpr ((holoGermDeriv z₀).map_algebraMap _),
        add_zero, map_sum, map_sum]
      exact Submodule.sum_mem _ fun l _ => by
        rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hRu_fin : Ru.Finite := Set.finite_range _
    have : FiniteDimensional ℚ (Submodule.span ℚ Ru) :=
      Module.Finite.iff_fg.mpr ⟨hRu_fin.toFinset, by simp⟩
    have hcard_le : hRu_fin.toFinset.card ≤ r := by
      have heq : hRu_fin.toFinset = Finset.univ.image (fun l : Fin r => qModConst z₀ (ι (u l))) := by
        ext v; simp [Ru]
      rw [heq]; exact Finset.card_image_le.trans (by simp)
    calc Module.finrank ℚ S_sub ≤ Module.finrank ℚ (Submodule.span ℚ Ru) := Submodule.finrank_mono hsub
      _ ≤ hRu_fin.toFinset.card := by
        simpa [Set.toFinset_eq_empty] using finrank_span_le_card (R := ℚ) (s := Ru)
      _ ≤ r := hcard_le
  by_cases hr0 : r = 0
  · have hS0 : Module.finrank ℚ S_sub = 0 := by omega
    rw [hS0, zero_add, Nat.cast_one]
    exact trdeg_ge_one_of_transcendental_mem K
      (IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inl (Or.inl rfl))))
      (holoGermVar_transcendental z₀)
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have htr_ge : ((r + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (IntermediateField.adjoin ℂ
        (Set.range (fun i => ι (x i)) ∪ Set.range (fun i => ι (holoGermExpI (x i))))) := by
      refine single_scale_trdeg_ge hr_pos x u hu_ind_mod ⟨D, hD_pos, fun l => ⟨Pi.single (idx l) 1, 0, ?_⟩⟩
      rw [Finset.sum_eq_single (idx l)]
      · rw [← natCast_zsmul, hu_def l]; simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hle : IntermediateField.adjoin ℂ
        (Set.range (fun i => ι (x i)) ∪ Set.range (fun i => ι (holoGermExpI (x i)))) ≤ K :=
      IntermediateField.adjoin_le_iff.mpr <| by
        rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inr ⟨i, rfl⟩))
        · exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)
    have hmono : ((Module.finrank ℚ S_sub + 1 : ℕ) : Cardinal) ≤ ((r + 1 : ℕ) : Cardinal) := by
      exact_mod_cast Nat.add_le_add_right hrank_le 1
    exact hmono.trans (htr_ge.trans (trdeg_mono_of_le hle))

/-- Core algebraic extension step (`R08` L106–107): constructs `k_alg ≥ K_old` with
`AlgebraicIndependent k_alg (ι ∘ u_new)` and `IsAlgebraic F_ku (ι (expI (u_new l)))`. -/
private lemma relative_algIndep_extension {z₀ : ℂ} {N_old N_new r_new : ℕ}
    (x_old : Fin N_old → HoloGerm z₀) (x_new : Fin N_new → HoloGerm z₀)
    (idx : Fin r_new → Fin N_new) {D D₀ : ℕ} (hD_pos : 0 < D) (hD₀_pos : 0 < D₀)
    (u_new : Fin r_new → HoloGerm z₀) (P : Fin N_new → Fin r_new → ℤ)
    (x₀ : Fin N_new → HoloGerm z₀) (Q₀ : Fin N_new → Fin N_old → ℤ) (c₀ : Fin N_new → ℂ)
    (hu_def : ∀ l : Fin r_new, (D : ℤ) • u_new l = x_new (idx l))
    (hx_eq : ∀ j : Fin N_new, x_new j = (∑ l : Fin r_new, P j l • u_new l) + x₀ j)
    (hx₀_eq : ∀ j : Fin N_new, (D₀ : ℤ) • x₀ j =
      (∑ i : Fin N_old, Q₀ j i • x_old i) + algebraMap ℂ (HoloGerm z₀) (c₀ j))
    (K_old K_all : IntermediateField ℂ (MeroGerm z₀)) [FinTrdeg ℂ K_old]
    (hK_le : K_old ≤ K_all)
    (hx_old_mem : ∀ i, algebraMap (HoloGerm z₀) (MeroGerm z₀) (x_old i) ∈ K_old)
    (hEx_old_mem : ∀ i, algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (x_old i)) ∈ K_old)
    (hK_all_eq : K_all = IntermediateField.adjoin ℂ
      ((K_old : Set (MeroGerm z₀)) ∪
        Set.range (fun j => algebraMap (HoloGerm z₀) (MeroGerm z₀) (x_new j)) ∪
        Set.range (fun j => algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (x_new j)))))
    (hEx_new_alg : ∀ K : IntermediateField ℂ (MeroGerm z₀), K_old ≤ K →
      (∀ j, algebraMap (HoloGerm z₀) (MeroGerm z₀) (x_new j) ∈ K) →
      ∀ j, IsAlgebraic K (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (x_new j))))
    (htr_add : Algebra.trdeg ℂ K_old + (r_new : Cardinal) ≤ Algebra.trdeg ℂ K_all) :
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    ∃ k_alg : IntermediateField ℂ (MeroGerm z₀),
      K_old ≤ k_alg ∧
      (∀ j, ι (x₀ j) ∈ k_alg) ∧
      (∀ j, ι (holoGermExpI (x₀ j)) ∈ k_alg) ∧
      AlgebraicIndependent k_alg (fun l : Fin r_new => ι (u_new l)) ∧
      (∀ l : Fin r_new,
        IsAlgebraic (IntermediateField.adjoin k_alg (Set.range fun j : Fin r_new => ι (u_new j)))
          (ι (holoGermExpI (u_new l)))) := by
  intro ι
  have hx₀_Kold : ∀ j : Fin N_new, ι (x₀ j) ∈ K_old := fun j => by
    have h1 := congrArg ι (hx₀_eq j)
    rw [map_zsmul, map_add, map_sum,
      ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
      zsmul_eq_mul, Int.cast_natCast] at h1
    have hD₀_ne : (D₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀_pos.ne'
    have hD₀m : (D₀ : MeroGerm z₀) = algebraMap ℂ (MeroGerm z₀) (D₀ : ℂ) := (map_natCast _ D₀).symm
    have hmul_mem : algebraMap ℂ (MeroGerm z₀) (D₀ : ℂ) * ι (x₀ j) ∈ K_old := by
      rw [← hD₀m, h1]
      refine K_old.add_mem (K_old.sum_mem fun i _ => ?_) (K_old.algebraMap_mem _)
      rw [map_zsmul, zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm z₀))]
      exact K_old.mul_mem (K_old.algebraMap_mem _) (hx_old_mem i)
    have hinv := K_old.mul_mem (K_old.algebraMap_mem (D₀ : ℂ)⁻¹) hmul_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD₀_ne, map_one, one_mul] at hinv
  have hEx₀_pow : ∀ j : Fin N_new, (ι (holoGermExpI (x₀ j))) ^ D₀ ∈ K_old := fun j => by
    have hpow : (ι (holoGermExpI (x₀ j))) ^ D₀ =
        algebraMap ℂ (MeroGerm z₀) (Complex.exp (Complex.I * c₀ j)) *
          ∏ i : Fin N_old, (ι (holoGermExpI (x_old i))) ^ (Q₀ j i) := by
      have hexp_sum : ∀ s : Finset (Fin N_old),
          holoGermExpI (∑ i ∈ s, Q₀ j i • x_old i) = ∏ i ∈ s, holoGermExpI (Q₀ j i • x_old i) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [holoGermExpI_zero]
        | insert a s has ih => rw [Finset.sum_insert has, Finset.prod_insert has, holoGermExpI_add, ih]
      have h1 : ι (holoGermExpI ((D₀ : ℤ) • x₀ j)) = (ι (holoGermExpI (x₀ j))) ^ D₀ := by
        simpa only [zpow_natCast] using holoGermExpI_zsmul (x₀ j) (D₀ : ℤ)
      rw [← h1, hx₀_eq j, holoGermExpI_add, holoGermExpI_const, hexp_sum, map_mul, map_prod,
        ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀), mul_comm]
      congr 1; exact Finset.prod_congr rfl fun i _ => holoGermExpI_zsmul (x_old i) (Q₀ j i)
    rw [hpow]
    exact K_old.mul_mem (K_old.algebraMap_mem _)
      (K_old.prod_mem fun i _ => K_old.toSubfield.zpow_mem (hEx_old_mem i) (Q₀ j i))
  let k_over : IntermediateField K_old (MeroGerm z₀) :=
    IntermediateField.adjoin K_old (Set.range fun j : Fin N_new => ι (holoGermExpI (x₀ j)))
  let k_alg : IntermediateField ℂ (MeroGerm z₀) := k_over.restrictScalars ℂ
  have hKold_le_k : K_old ≤ k_alg := fun x hx => IntermediateField.algebraMap_mem k_over ⟨x, hx⟩
  have hEx₀_k : ∀ j, ι (holoGermExpI (x₀ j)) ∈ k_alg := fun j =>
    IntermediateField.subset_adjoin K_old _ ⟨j, rfl⟩
  have : Algebra.IsAlgebraic K_old k_over := IntermediateField.isAlgebraic_adjoin <| by
    rintro _ ⟨j, rfl⟩
    exact (isAlgebraic_of_pow_isAlgebraic hD₀_pos
      (isAlgebraic_algebraMap (R := K_old) (⟨_, hEx₀_pow j⟩ : K_old))).isIntegral
  let K_all_over : IntermediateField K_old (MeroGerm z₀) :=
    K_all.toSubfield.toIntermediateField fun a => hK_le a.2
  have htr_rel : (r_new : Cardinal) ≤ Algebra.trdeg K_old K_all_over := by
    have hrel0 := relative_trdeg_ge_of_add_le K_old K_all hK_le htr_add
    let _ : Algebra K_old K_all := (IntermediateField.inclusion hK_le).toRingHom.toAlgebra
    let e_all : K_all ≃ₐ[K_old] K_all_over :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [← trdeg_eq_of_algEquiv e_all]; exact hrel0
  let F_over : IntermediateField k_over (MeroGerm z₀) :=
    IntermediateField.adjoin k_over (Set.range fun l : Fin r_new => ι (u_new l))
  let F_ku_C : IntermediateField ℂ (MeroGerm z₀) := (F_over.restrictScalars K_old).restrictScalars ℂ
  have hKold_le_Fku : K_old ≤ F_ku_C := fun a ha => F_over.algebraMap_mem ⟨a, hKold_le_k ha⟩
  have hx_new_Fku : ∀ j : Fin N_new, ι (x_new j) ∈ F_ku_C := fun j => by
    change ι (x_new j) ∈ F_over
    rw [hx_eq j, map_add, map_sum]
    refine F_over.add_mem (F_over.sum_mem fun l _ => ?_)
      (F_over.algebraMap_mem ⟨ι (x₀ j), hKold_le_k (hx₀_Kold j)⟩)
    rw [map_zsmul, zsmul_eq_mul, ← map_intCast (algebraMap ℂ (MeroGerm z₀))]
    exact F_over.mul_mem
      (F_over.algebraMap_mem ⟨algebraMap ℂ (MeroGerm z₀) (P j l : ℂ), k_alg.algebraMap_mem _⟩)
      (IntermediateField.subset_adjoin k_over _ ⟨l, rfl⟩)
  have hEx_new_Fku : ∀ j : Fin N_new, IsAlgebraic F_ku_C (ι (holoGermExpI (x_new j))) :=
    hEx_new_alg F_ku_C hKold_le_Fku hx_new_Fku
  have hKall_alg_Fover : ∀ y ∈ (K_all_over : Set (MeroGerm z₀)), IsAlgebraic F_over y := by
    let F_ext : IntermediateField F_ku_C (MeroGerm z₀) :=
      IntermediateField.adjoin F_ku_C (Set.range fun j : Fin N_new => ι (holoGermExpI (x_new j)))
    have : Algebra.IsAlgebraic F_ku_C F_ext :=
      IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨j, rfl⟩; exact (hEx_new_Fku j).isIntegral)
    have hle_ext : K_all ≤ F_ext.restrictScalars ℂ := by
      rw [hK_all_eq]; refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro y ((hy | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact F_ext.algebraMap_mem ⟨y, hKold_le_Fku hy⟩
      · exact F_ext.algebraMap_mem ⟨_, hx_new_Fku j⟩
      · exact IntermediateField.subset_adjoin F_ku_C _ ⟨j, rfl⟩
    intro y hy
    obtain ⟨Q, hQ_ne, hQ0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F_ku_C) (⟨y, hle_ext hy⟩ : F_ext)
    refine ⟨Q, hQ_ne, ?_⟩
    have h1 := congrArg (algebraMap F_ext (MeroGerm z₀)) hQ0
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at h1; exact h1
  have htr_Fover : (r_new : Cardinal) ≤ Algebra.trdeg k_over F_over := by
    have hbase := trdeg_adjoin_eq_of_isAlgebraic_base K_all_over k_over
    exact (hbase ▸ htr_rel).trans (trdeg_le_of_adjoin_algebraic _ F_over hKall_alg_Fover)
  have hu_ind_over : AlgebraicIndependent k_over (fun l : Fin r_new => ι (u_new l)) :=
    algebraicIndependent_of_trdeg_ge_of_algebraic (fun l => ι (u_new l)) F_over
      (fun l => IntermediateField.subset_adjoin k_over _ ⟨l, rfl⟩)
      (fun y hy => isAlgebraic_algebraMap (R := F_over) (⟨y, hy⟩ : F_over)) htr_Fover
  have hEu_alg_over : ∀ l : Fin r_new, IsAlgebraic F_over (ι (holoGermExpI (u_new l))) := fun l => by
    have hpow : (ι (holoGermExpI (u_new l))) ^ D = ι (holoGermExpI (x_new (idx l))) := by
      rw [← hu_def l, holoGermExpI_zsmul, zpow_natCast]
    exact isAlgebraic_of_pow_isAlgebraic hD_pos (hpow ▸ hEx_new_Fku (idx l))
  exact ⟨k_alg, hKold_le_k, fun j => hKold_le_k (hx₀_Kold j), hEx₀_k, hu_ind_over, hEu_alg_over⟩

private lemma lift_matched_branches {d d' : SineSchedule} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {z : Fin d.period × RadianTorus} {w : Fin d'.period × RadianTorus} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hz_per : (scheduleMap A d)^[n] z = z) (hw_per : (scheduleMap B d')^[m] w = w)
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace|)
    (htr : (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
      (cocycleProdGen (scheduleMap B d') (scheduleDerivMat B d') w m).trace) :
    ∃ (b₁ : SaddleBranch d) (b₂ : SaddleBranch d'),
      b₁.A₀ = A ∧ b₂.A₀ = B ∧ b₁.n = n ∧
      (b₁.i₀, radianLiftProj (b₁.zR b₁.A₀)) = z ∧
      A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) ∧
      B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) ∧
      b₁.rTrace A = b₂.rTrace B := by
  obtain ⟨q₁, hq₁⟩ := Quotient.exists_rep z.2.1; obtain ⟨p₁, hp₁⟩ := Quotient.exists_rep z.2.2
  obtain ⟨q₂, hq₂⟩ := Quotient.exists_rep w.2.1; obtain ⟨p₂, hp₂⟩ := Quotient.exists_rep w.2.2
  have hzl₁ : radianLiftProj (q₁, p₁) = z.2 := Prod.ext hq₁ hp₁
  have hzl₂ : radianLiftProj (q₂, p₂) = w.2 := Prod.ext hq₂ hp₂
  obtain ⟨hdvd₁, kq₁, kp₁, hper₁, hder₁⟩ := exists_saddleLift_of_periodic A d z (q₁, p₁) hzl₁ n hz_per
  obtain ⟨hdvd₂, kq₂, kp₂, hper₂, hder₂⟩ := exists_saddleLift_of_periodic B d' w (q₂, p₂) hzl₂ m hw_per
  obtain ⟨b₁, hb₁_A, hb₁_i, hb₁_n, _, _, hb₁_z⟩ :=
    exists_holomorphic_saddle_branch d A hA z.1 (q₁, p₁) n hn hdvd₁ kq₁ kp₁ hper₁ (hder₁ ▸ hhyp)
  obtain ⟨b₂, hb₂_A, hb₂_i, hb₂_n, _, _, hb₂_z⟩ :=
    exists_holomorphic_saddle_branch d' B hB w.1 (q₂, p₂) m hm hdvd₂ kq₂ kp₂ hper₂ (hder₂ ▸ htr ▸ hhyp)
  refine ⟨b₁, b₂, hb₁_A, hb₂_A, hb₁_n, Prod.ext hb₁_i (by rw [hb₁_A, hb₁_z, hzl₁]),
    by rw [hb₁_A]; exact ⟨by linarith [b₁.hr], by linarith [b₁.hr]⟩,
    by rw [hb₂_A]; exact ⟨by linarith [b₂.hr], by linarith [b₂.hr]⟩, ?_⟩
  simp only [SaddleBranch.rTrace, hb₁_i, hb₁_n, hb₁_z, hb₂_i, hb₂_n, hb₂_z, hder₁, hder₂]; exact htr

private lemma matched_block_rigidity_at {γ A B : ℝ} (hγ : 1 < γ)
    {d d' : SineSchedule} (hd : d = .constant ∨ d = .alternating γ)
    (hd' : d' = .constant ∨ d' = .alternating γ)
    {φ : ℂ → ℂ} {hφ_an : AnalyticAt ℂ φ (A : ℂ)} {hφ_val : φ (A : ℂ) = (B : ℂ)}
    (hdφ : deriv φ (A : ℂ) ≠ 0) (p : MatchedPair d d' hφ_an hφ_val)
    (h4 : 4 ≤ p.b₁.n)
    {k_alg : IntermediateField ℂ (MeroGerm (A : ℂ))}
    (hA_k : algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (holoGermVar (A : ℂ)) ∈ k_alg)
    (hB_k : algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (mkHoloGerm φ hφ_an) ∈ k_alg)
    {r : ℕ} (u : Fin r → HoloGerm (A : ℂ))
    (hu_ind : AlgebraicIndependent k_alg
      (fun l : Fin r => algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (u l)))
    (hEu_alg : ∀ l : Fin r,
      IsAlgebraic (IntermediateField.adjoin k_alg (Set.range fun j : Fin r =>
        algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (u j)))
        (algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (holoGermExpI (u l))))
    (P : Fin (p.b₁.n + p.b₂.n) → Fin r → ℤ) (x₀ : Fin (p.b₁.n + p.b₂.n) → HoloGerm (A : ℂ))
    (hx₀_k : ∀ s, algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (x₀ s) ∈ k_alg)
    (hEx₀_k : ∀ s, algebraMap (HoloGerm (A : ℂ)) (MeroGerm (A : ℂ)) (holoGermExpI (x₀ s)) ∈ k_alg)
    (hx_eq : ∀ s : Fin (p.b₁.n + p.b₂.n), p.germs s = (∑ l : Fin r, P s l • u l) + x₀ s)
    (hrow_ne : ∀ m : Fin 4, ∃ l : Fin r, P (finSumFinEquiv (Sum.inl ⟨m.val, by omega⟩)) l ≠ 0)
    (hrow_01 : ∃ l : Fin r,
      P (finSumFinEquiv (Sum.inl ⟨1, by omega⟩)) l ≠ P (finSumFinEquiv (Sum.inl ⟨0, by omega⟩)) l)
    (hphase_dist : ∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ →
      ((p.b₁.cPhase ⟨m₁.val, by omega⟩ (p.b₁.A₀ : ℂ)).re : RadianCircle) ≠
        ((p.b₁.cPhase ⟨m₂.val, by omega⟩ (p.b₁.A₀ : ℂ)).re : RadianCircle) ∧
      ((p.b₁.cPhase ⟨m₁.val, by omega⟩ (p.b₁.A₀ : ℂ)).re : RadianCircle) ≠
        -((p.b₁.cPhase ⟨m₂.val, by omega⟩ (p.b₁.A₀ : ℂ)).re : RadianCircle)) :
    d' = d ∧ B = A := by
  rcases p with ⟨b₁, b₂, hA₁, hA₂, htr⟩
  subst hA₁
  subst hA₂
  have hrig := matched_block_rigidity hγ hd hd' b₁ b₂ h4 hφ_an hφ_val hdφ htr
    hA_k hB_k u hu_ind hEu_alg P x₀ hx₀_k hEx₀_k
    (fun i => by
      simpa only [MatchedPair.germs, Equiv.symm_apply_apply] using hx_eq (finSumFinEquiv (Sum.inl i)))
    (fun j => by
      simpa only [MatchedPair.germs, Equiv.symm_apply_apply] using hx_eq (finSumFinEquiv (Sum.inr j)))
    hrow_ne hrow_01 hphase_dist
  exact ⟨hrig.1, hrig.2.1⟩

end TwoScaleHelpers

section TwoScaleMain

private lemma uniformSaddleData_part2_of_common_germ {γ : ℝ} (hγ : 1 < γ)
    {d d' : SineSchedule} (hd : d = .constant ∨ d = .alternating γ)
    (hd' : d' = .constant ∨ d' = .alternating γ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {φ : ℂ → ℂ} (hφ_an : AnalyticAt ℂ φ (A : ℂ)) (hφ_val : φ (A : ℂ) = (B : ℂ))
    (hdφ : deriv φ (A : ℂ) ≠ 0)
    (hφ_all : ∀ (b₁ : SaddleBranch d) (b₂ : SaddleBranch d'),
      A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) → B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) →
      b₁.rTrace A = b₂.rTrace B → (fun z => b₂.cTrace (φ z)) =ᶠ[𝓝 (A : ℂ)] b₁.cTrace)
    {S : Set (Fin d.period × RadianTorus)} (hpos : 0 < scheduleArea d (closure S))
    (hmatch : ∀ z ∈ S, ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      (scheduleMap A d)^[n] z = z ∧
      2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace| ∧
      ∃ w : Fin d'.period × RadianTorus,
        (scheduleMap B d')^[m] w = w ∧
        (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
        (cocycleProdGen (scheduleMap B d') (scheduleDerivMat B d') w m).trace) :
    d' = d ∧ B = A := by
  classical
  have hd_pos : ∀ k, 0 < d.entry k := schedule_entry_pos_of_mem hγ hd
  have hd'_pos : ∀ k, 0 < d'.entry k := schedule_entry_pos_of_mem hγ hd'
  let z₀ : ℂ := (A : ℂ)
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let A_m : MeroGerm z₀ := ι (holoGermVar z₀)
  let B_m : MeroGerm z₀ := ι (mkHoloGerm φ hφ_an)
  let germsOfList : List (MatchedPair d d' hφ_an hφ_val) → List (HoloGerm z₀) :=
    fun L => L.flatMap fun p => List.ofFn p.germs
  let xArr : ∀ L : List (MatchedPair d d' hφ_an hφ_val), Fin (germsOfList L).length → HoloGerm z₀ :=
    fun L => (germsOfList L).get
  let S_sub : List (MatchedPair d d' hφ_an hφ_val) → Submodule ℚ (MeroGerm z₀ ⧸ W_const z₀) :=
    fun L => Submodule.span ℚ (Set.range fun i => qModConst z₀ (ι (xArr L i)))
  let K_field : List (MatchedPair d d' hφ_an hφ_val) → IntermediateField ℂ (MeroGerm z₀) :=
    fun L => IntermediateField.adjoin ℂ
      ({A_m, B_m} ∪ Set.range (fun i => ι (xArr L i)) ∪
        Set.range (fun i => ι (holoGermExpI (xArr L i))))
  have hK_finTrdeg : ∀ L, FinTrdeg ℂ (K_field L) := fun L =>
    finTrdeg_adjoin_of_finite
      ((((Set.finite_singleton A_m).union (Set.finite_singleton B_m)).union
        (Set.finite_range _)).union (Set.finite_range _))
  let natTrdeg : List (MatchedPair d d' hφ_an hφ_val) → ℕ := fun L =>
    Cardinal.toNat (Algebra.trdeg ℂ (K_field L))
  have hnatTrdeg_cast : ∀ L, (natTrdeg L : Cardinal) = Algebra.trdeg ℂ (K_field L) := fun L => by
    have := hK_finTrdeg L
    exact Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 ℂ (K_field L))
  have hrank_le : ∀ L, Module.finrank ℚ (S_sub L) + 1 ≤ natTrdeg L := fun L => by
    have h : ((Module.finrank ℚ (S_sub L) + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (K_field L) :=
      rank_add_one_le_trdeg (xArr L) B_m
    rw [← hnatTrdeg_cast L] at h; exact_mod_cast h
  let gap : List (MatchedPair d d' hφ_an hφ_val) → ℕ := fun L => natTrdeg L - Module.finrank ℚ (S_sub L)
  have hex_gap : ∃ g : ℕ, ∃ L : List (MatchedPair d d' hφ_an hφ_val), gap L = g := ⟨gap [], [], rfl⟩
  obtain ⟨L_star, hL_star⟩ := Nat.find_spec hex_gap
  have hL_min : ∀ L : List (MatchedPair d d' hφ_an hφ_val), gap L_star ≤ gap L := fun L => by
    rw [hL_star]; exact Nat.find_min' hex_gap ⟨L, rfl⟩
  have : FiniteDimensional ℚ (S_sub L_star) := Module.Finite.iff_fg.mpr
    ⟨Finset.univ.image (fun i => qModConst z₀ (ι (xArr L_star i))), by simp [S_sub, Finset.coe_image]⟩
  obtain ⟨F_avoid, hF_mem, hF_diff⟩ := exists_finset_avoid_for_subspace hd_pos hA (S_sub L_star)
  obtain ⟨z, hz_S, havoid_z, hdist_z⟩ := exists_point_avoiding_four_phases hA hd_pos F_avoid hpos
  obtain ⟨n, m, hn, hm, hz_per, hhyp, w, hw_per, htr_eq⟩ := hmatch z hz_S
  have h4 : 4 ≤ n := by
    by_contra hlt; push Not at hlt
    have hne : (⟨n, hlt⟩ : Fin 4) ≠ 0 := fun h => hn.ne' (congrArg Fin.val h)
    exact (hdist_z ⟨n, hlt⟩ 0 hne).1 (by simp [hz_per])
  obtain ⟨b₁, b₂, hb₁_A, hb₂_A, hb₁_n, hb₁_zT, hA_b₁, hB_b₂, hrtr⟩ :=
    lift_matched_branches hA hB hn hm hz_per hw_per hhyp htr_eq
  let p_new : MatchedPair d d' hφ_an hφ_val :=
    { b₁ := b₁, b₂ := b₂, hA₁ := hb₁_A, hA₂ := hb₂_A, htr := hφ_all b₁ b₂ hA_b₁ hB_b₂ hrtr }
  let L_all := p_new :: L_star
  obtain ⟨r_new, idx, D, D₀, hD_pos, hD₀_pos, u_new, P, x₀, Q₀, c₀, hrank_add, hu_def, hx_eq, hx₀_eq,
      hmem_iff, hdiff_iff⟩ := exists_relative_int_ratBasis (xArr L_star) p_new.germs
  have hx_star_in : ∀ i, ∃ k, xArr L_all k = xArr L_star i := fun i =>
    List.mem_iff_get.mp (List.mem_append_right (List.ofFn p_new.germs) (List.get_mem _ i))
  have hx_new_in : ∀ s, ∃ k, xArr L_all k = p_new.germs s := fun s =>
    List.mem_iff_get.mp (List.mem_append_left (germsOfList L_star) (List.mem_ofFn.mpr ⟨s, rfl⟩))
  have hx_all_cases : ∀ i, (∃ k, xArr L_all i = xArr L_star k) ∨ (∃ s, xArr L_all i = p_new.germs s) := fun i => by
    rcases List.mem_append.mp (List.get_mem (germsOfList L_all) i) with h1 | h2
    · right; obtain ⟨s, hs⟩ := List.mem_ofFn.mp h1; exact ⟨s, hs.symm⟩
    · left; obtain ⟨k, hk⟩ := List.mem_iff_get.mp h2; exact ⟨k, hk.symm⟩
  have hS_all_eq : S_sub L_all = Submodule.span ℚ
      (Set.range (fun i => qModConst z₀ (ι (xArr L_star i))) ∪
        Set.range (fun s => qModConst z₀ (ι (p_new.germs s)))) := by
    dsimp only [S_sub]; congr 1; ext v; constructor
    · rintro ⟨i, rfl⟩
      rcases hx_all_cases i with ⟨k, hk⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨k, by dsimp only; rw [hk]⟩
      · exact Or.inr ⟨s, by dsimp only; rw [hs]⟩
    · rintro (⟨k, rfl⟩ | ⟨s, rfl⟩)
      · obtain ⟨i, hi⟩ := hx_star_in k; exact ⟨i, by dsimp only; rw [hi]⟩
      · obtain ⟨i, hi⟩ := hx_new_in s; exact ⟨i, by dsimp only; rw [hi]⟩
  have hrank_Lall : Module.finrank ℚ (S_sub L_all) = Module.finrank ℚ (S_sub L_star) + r_new := by
    rw [hS_all_eq]; exact hrank_add
  have htr_add_nat : natTrdeg L_star + r_new ≤ natTrdeg L_all := by
    have h1 := hL_min L_all; have h2 := hrank_le L_star; have h3 := hrank_le L_all
    dsimp only [gap] at h1; omega
  have htr_add : Algebra.trdeg ℂ (K_field L_star) + (r_new : Cardinal) ≤ Algebra.trdeg ℂ (K_field L_all) := by
    rw [← hnatTrdeg_cast L_star, ← hnatTrdeg_cast L_all]; exact_mod_cast htr_add_nat
  have hK_le : K_field L_star ≤ K_field L_all := IntermediateField.adjoin_le_iff.mpr <| by
    rintro y ((hy | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inl hy))
    · obtain ⟨k, hk⟩ := hx_star_in i
      exact IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inr ⟨k, by dsimp only; rw [hk]⟩))
    · obtain ⟨k, hk⟩ := hx_star_in i
      exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨k, by dsimp only; rw [hk]⟩)
  have hK_all_eq : K_field L_all = IntermediateField.adjoin ℂ
      ((K_field L_star : Set (MeroGerm z₀)) ∪
        Set.range (fun s => ι (p_new.germs s)) ∪
        Set.range (fun s => ι (holoGermExpI (p_new.germs s)))) := by
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro y ((hy | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact IntermediateField.subset_adjoin ℂ _
          (Or.inl (Or.inl (IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inl hy)))))
      · rcases hx_all_cases i with ⟨k, hk⟩ | ⟨s, hs⟩
        · exact IntermediateField.subset_adjoin ℂ _
            (Or.inl (Or.inl (IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inr ⟨k, by dsimp only; rw [hk]⟩)))))
        · exact IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inr ⟨s, by dsimp only; rw [hs]⟩))
      · rcases hx_all_cases i with ⟨k, hk⟩ | ⟨s, hs⟩
        · exact IntermediateField.subset_adjoin ℂ _
            (Or.inl (Or.inl (IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨k, by dsimp only; rw [hk]⟩))))
        · exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨s, by dsimp only; rw [hs]⟩)
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro y ((hy | ⟨s, rfl⟩) | ⟨s, rfl⟩)
      · exact hK_le hy
      · obtain ⟨k, hk⟩ := hx_new_in s
        exact IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inr ⟨k, by dsimp only; rw [hk]⟩))
      · obtain ⟨k, hk⟩ := hx_new_in s
        exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨k, by dsimp only; rw [hk]⟩)
  have : FinTrdeg ℂ (K_field L_star) := hK_finTrdeg L_star
  obtain ⟨k_alg, hKold_le_k, hx₀_k, hEx₀_k, hu_ind, hEu_alg⟩ :=
    relative_algIndep_extension (xArr L_star) p_new.germs idx hD_pos hD₀_pos u_new P x₀ Q₀ c₀
      hu_def hx_eq hx₀_eq (K_field L_star) (K_field L_all) hK_le
      (fun i => IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
      (fun i => IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩))
      hK_all_eq
      (fun K hK_sub hx_K => p_new.expI_isAlgebraic_over hd_pos hd'_pos hdφ K
        (hK_sub (IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inl (Or.inl rfl)))))
        (hK_sub (IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inl (Or.inr rfl))))) hx_K)
      htr_add
  have h4_b₁ : 4 ≤ b₁.n := hb₁_n ▸ h4
  have hphase_eq : ∀ j : Fin 4,
      ((b₁.cPhase ⟨j.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) =
        ((scheduleMap A d)^[j.val] z).2.1 := fun j => by
    rw [← saddleBranch_iter_phase_eq b₁ ⟨j.val, by omega⟩, hb₁_zT, hb₁_A]
  have havoid_b : ∀ j : Fin 4,
      ((b₁.cPhase ⟨j.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠ 0 ∧
      ((b₁.cPhase ⟨j.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠ (Real.pi : RadianCircle) :=
    fun j => by rw [hphase_eq j]; exact ⟨(havoid_z j).2.2.1, (havoid_z j).2.2.2⟩
  have hdist_b : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      ((b₁.cPhase ⟨j₁.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠
        ((b₁.cPhase ⟨j₂.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ∧
      ((b₁.cPhase ⟨j₁.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠
        -((b₁.cPhase ⟨j₂.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) :=
    fun j₁ j₂ hne => by rw [hphase_eq j₁, hphase_eq j₂]; exact hdist_z j₁ j₂ hne
  have hact_L := singleScale_four_phase_all_active hd_pos b₁ h4_b₁ havoid_b hdist_b
  let act : Fin 4 → ActiveSite d A := fun j =>
    { branch := b₁, hA := hb₁_A, site := ⟨j.val, by omega⟩
      hL_nc := by subst hb₁_A; exact hact_L j }
  have hact_phase : ∀ j : Fin 4, (act j).phase = ((scheduleMap A d)^[j.val] z).2.1 := fun j => by
    have h := hphase_eq j; rw [hb₁_A] at h; exact h
  have h4_p : 4 ≤ p_new.b₁.n := h4_b₁
  have hact_cls : ∀ j : Fin 4,
      (act j).cls = qModConst z₀ (ι (p_new.germs (finSumFinEquiv (Sum.inl ⟨j.val, by omega⟩)))) :=
    fun j => by
      dsimp only [act, ActiveSite.cls, ActiveSite.germ, p_new, MatchedPair.germs, z₀, ι]
      rw [Equiv.symm_apply_apply]
  have hrow_ne : ∀ j : Fin 4, ∃ l : Fin r_new,
      P (finSumFinEquiv (Sum.inl ⟨j.val, by omega⟩)) l ≠ 0 := fun j => by
    by_contra hall; push Not at hall
    have hmem : (act j).cls ∈ S_sub L_star := by rw [hact_cls j]; exact (hmem_iff _).mpr hall
    exact (havoid_z j).1 (hact_phase j ▸ hF_mem (act j) hmem)
  have hrow_01 : ∃ l : Fin r_new,
      P (finSumFinEquiv (Sum.inl ⟨1, by omega⟩)) l ≠
      P (finSumFinEquiv (Sum.inl ⟨0, by omega⟩)) l := by
    by_contra hall; push Not at hall
    have hmem : (act 1).cls - (act 0).cls ∈ S_sub L_star := by
      rw [hact_cls 1, hact_cls 0]; exact (hdiff_iff _ _).mpr hall
    have hne01 : (act 1).phase ≠ (act 0).phase ∧ (act 1).phase ≠ -(act 0).phase := by
      rw [hact_phase 1, hact_phase 0]; exact hdist_z 1 0 (by decide)
    exact (havoid_z 1).1 (hact_phase 1 ▸ hF_diff (act 1) (act 0) hne01.1 hne01.2 hmem)
  have hA_k : ι (holoGermVar z₀) ∈ k_alg :=
    hKold_le_k (IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inl (Or.inl rfl))))
  have hB_k : ι (mkHoloGerm φ hφ_an) ∈ k_alg :=
    hKold_le_k (IntermediateField.subset_adjoin ℂ _ (Or.inl (Or.inl (Or.inr rfl))))
  exact matched_block_rigidity_at hγ hd hd' hdφ p_new h4_p hA_k hB_k
    u_new hu_ind hEu_alg P x₀ hx₀_k hEx₀_k hx_eq hrow_ne hrow_01 hdist_b

/-- **Two-Scale Positive-Area Trace-Matching Rigidity (`R08` Part 2, `R08` L101–110)**:
Outside `D_exc_1_R08 γ hγ`, positive-area trace matching between `(A, d)` and `(B, d')`
forces `d' = d ∧ B = A`. -/
theorem uniformSaddleData_part2_of_not_mem_D_exc_1 {γ : ℝ} (hγ : 1 < γ)
    {d d' : SineSchedule} (hd : d = .constant ∨ d = .alternating γ)
    (hd' : d' = .constant ∨ d' = .alternating γ)
    {A B : ℝ} (hA : 0 < A) (hnot : A ∉ D_exc_1_R08 γ hγ) (hB : 0 < B)
    {S : Set (Fin d.period × RadianTorus)} (hpos : 0 < scheduleArea d (closure S))
    (hmatch : ∀ z ∈ S, ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      (scheduleMap A d)^[n] z = z ∧
      2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace| ∧
      ∃ w : Fin d'.period × RadianTorus,
        (scheduleMap B d')^[m] w = w ∧
        (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
        (cocycleProdGen (scheduleMap B d') (scheduleDerivMat B d') w m).trace) :
    d' = d ∧ B = A := by
  have hd_pos : ∀ k, 0 < d.entry k := schedule_entry_pos_of_mem hγ hd
  obtain ⟨z_init, hz_init, _, _⟩ := exists_point_avoiding_four_phases hA hd_pos ∅ hpos
  obtain ⟨n₀, m₀, hn₀, hm₀, hz₀_per, hhyp₀, w₀, hw₀_per, htr₀⟩ := hmatch z_init hz_init
  obtain ⟨b₁₀, b₂₀, _, _, _, _, hA_b₁₀, hB_b₂₀, hrtr₀⟩ :=
    lift_matched_branches hA hB hn₀ hm₀ hz₀_per hw₀_per hhyp₀ htr₀
  obtain ⟨φ, hφ_an, hφ_val, hdφ, _, hφ_all⟩ := D_exc_1_R08_common_germ hγ hA hnot hB
    ⟨d, d', hd, hd', b₁₀, b₂₀, hA_b₁₀, hB_b₂₀, hrtr₀⟩
  exact uniformSaddleData_part2_of_common_germ hγ hd hd' hA hB hφ_an hφ_val hdφ
    (fun b₁ b₂ h1 h2 h3 => hφ_all d d' hd hd' b₁ b₂ h1 h2 h3) hpos hmatch

end TwoScaleMain

end SmallParameterStandardMap.Rigidity.R08
