module

public import SmallParameterStandardMap.Rigidity.R11.Step3a3a1_FubiniDensityAndArcTransfer

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3a3a2): Differentiating Eq. (5) Along Stable Arcs in Both `z` and `t`

Exports `GraphDecomp.ae_baseDiff_stableArc_identities`:
for every piece `n : ℕ` (with normalized source velocities on `(D.P n).K`) and `C.σ_fin`-a.e.
`x ∈ D.G n`, the real-analytic base differential matrices `D₁_mat, D₂_mat` from `Step3a2` satisfy
on `Ioo (-(D.P n).r_1) ((D.P n).r_1)`:
for `volume`-a.e. `t ∈ Ioo (-(D.P n).r_1) ((D.P n).r_1)` with `(D₁_mat t).det ≠ 0`, setting
`M := D₂_mat t * (D₁_mat t)⁻¹`,
1. `matApp M (deriv (D.liftγ₁ n ((D.P n).z₁ x)) t) = deriv (D.liftγ₂ n ((D.P n).z₁ x)) t`,
2. for all regular expanding vectors `e₁, e₂` at `γ(t), η(t)`, `det2 (matApp M e₁) e₂ = 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

private lemma measurable_stableArcStep_comp_3a {α : Type*} [MeasurableSpace α]
    {γ : ℝ} (L₁ : RigidityLabel γ) {ft : α → ℝ}
    {fx : α → (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hft : Measurable ft) (hfx : Measurable fx) :
    Measurable (fun a => stableArcStep γ L₁ (ft a) (fx a)) := by
  change Measurable (Function.uncurry (stableArcStep γ L₁) ∘ fun a => (ft a, fx a))
  exact (measurable_stableArcStep γ L₁).comp (hft.prodMk hfx)

/-- Main Stage 3a3a theorem: differentiating Eq. (5) (`η_z(t) = H^m Θ(γ_z(t))`) in both `z`
(at 2D density points via Fubini) and `t` (at 1D non-isolated points). -/
theorem ae_baseDiff_stableArc_identities (n : ℕ)
    (hnorm : ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1) :
    ∀ᵐ x ∂C.σ_fin, x ∈ D.G n →
      ∃ D₁_mat D₂_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D₁_mat t i j) (Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2))) ∧
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D₂_mat t i j) (Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2))) ∧
        D₁_mat 0 = 1 ∧
        D₂_mat 0 = D.L_mat x ∧
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-(D.P n).r_1) ((D.P n).r_1))),
          (D₁_mat t).det ≠ 0 →
            let M := D₂_mat t * (D₁_mat t)⁻¹
            matApp M (deriv (D.liftγ₁ n ((D.P n).z₁ x)) t) = deriv (D.liftγ₂ n ((D.P n).z₁ x)) t ∧
            ∀ (e₁ e₂ : ℝ × ℝ) (χ₁ χ₂ : ℝ),
              IsScheduleRegular L₁.scale L₁.schedule ((D.P n).i₁, radianLiftProj (D.liftγ₁ n ((D.P n).z₁ x) t))
                e₁ (deriv (D.liftγ₁ n ((D.P n).z₁ x)) t) χ₁ →
              IsScheduleRegular L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n ((D.P n).z₁ x) t))
                e₂ (deriv (D.liftγ₂ n ((D.P n).z₁ x)) t) χ₂ →
              det2 (matApp M e₁) e₂ = 0 := by
  -- 1. Build the full-`C.σ_fin`-measure measurable output set `GoodOut`
  let GoodOut : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    { y | y ∈ (⋃ k : ℕ, D.G k) ∧
          (∀ k : ℕ, y ∈ D.G k → DifferentiableAt ℝ (D.liftPosExt k) ((D.P k).z₁ y)) ∧
          det2 (matApp (D.L_mat y) (normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1))
            y.2.2.2.2.2.2.1 = 0 }
  have hGoodOut_m : MeasurableSet GoodOut := by
    have h1 : MeasurableSet (⋃ k : ℕ, D.G k) := MeasurableSet.iUnion D.measurableSet_G
    have h2 : MeasurableSet { y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        ∀ k : ℕ, y ∈ D.G k → DifferentiableAt ℝ (D.liftPosExt k) ((D.P k).z₁ y) } := by
      have heq : { y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
          ∀ k : ℕ, y ∈ D.G k → DifferentiableAt ℝ (D.liftPosExt k) ((D.P k).z₁ y) } =
          ⋂ k : ℕ, ((D.G k)ᶜ ∪ (D.z₁_piece k ⁻¹' { z | DifferentiableAt ℝ (D.liftPosExt k) z })) := by
        ext y; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
        refine forall_congr' fun k => ?_
        by_cases hy : y ∈ D.G k
        · have hyK : y ∈ (D.P k).K := by rw [D.G_eq_diff k] at hy; exact hy.1
          simp [hy, z₁_piece, hyK]
        · simp [hy]
      rw [heq]
      exact MeasurableSet.iInter fun k =>
        (D.measurableSet_G k).compl.union
          ((D.measurable_z₁_piece k) (measurableSet_of_differentiableAt ℝ (D.liftPosExt k)))
    have h3 : MeasurableSet { y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        det2 (matApp (D.L_mat y) (normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1))
          y.2.2.2.2.2.2.1 = 0 } := by
      have hm_E1 : Measurable (fun y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
          normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1) :=
        (measurable_normExpandVel L₁.scale L₁.schedule L₁.multiplier).comp measurable_fst
      have hm_E2 : Measurable (fun y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
          y.2.2.2.2.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
      have hm_v1 : Measurable (fun y => (matApp (D.L_mat y) (normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1)).1) :=
        ((D.measurable_L_mat_entry 0 0).mul (measurable_fst.comp hm_E1)).add
          ((D.measurable_L_mat_entry 0 1).mul (measurable_snd.comp hm_E1))
      have hm_v2 : Measurable (fun y => (matApp (D.L_mat y) (normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1)).2) :=
        ((D.measurable_L_mat_entry 1 0).mul (measurable_fst.comp hm_E1)).add
          ((D.measurable_L_mat_entry 1 1).mul (measurable_snd.comp hm_E1))
      have hm_det : Measurable (fun y =>
          det2 (matApp (D.L_mat y) (normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1))
            y.2.2.2.2.2.2.1) :=
        (hm_v1.mul (measurable_snd.comp hm_E2)).sub (hm_v2.mul (measurable_fst.comp hm_E2))
      exact hm_det (measurableSet_singleton 0)
    have heq : GoodOut = (⋃ k : ℕ, D.G k) ∩
        { y | ∀ k : ℕ, y ∈ D.G k → DifferentiableAt ℝ (D.liftPosExt k) ((D.P k).z₁ y) } ∩
        { y | det2 (matApp (D.L_mat y) (normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1))
          y.2.2.2.2.2.2.1 = 0 } := by
      ext y; simp only [GoodOut, mem_ofPred_eq, mem_inter_iff, and_assoc]
    rw [heq]; exact (h1.inter h2).inter h3
  have hGoodOut_ae : ∀ᵐ y ∂C.σ_fin, y ∈ GoodOut := by
    have hcov : ∀ᵐ y ∂C.σ_fin, y ∈ ⋃ k : ℕ, D.G k := ae_iff.mpr D.iUnion_G_compl_null
    have hdiff : ∀ᵐ y ∂C.σ_fin, ∀ k : ℕ, y ∈ D.G k → DifferentiableAt ℝ (D.liftPosExt k) ((D.P k).z₁ y) :=
      ae_all_iff.mpr fun k => (D.hasFDerivAt_liftPosExt_ae k).mono fun y hy hyG => (hy hyG).differentiableAt
    filter_upwards [hcov, hdiff, D.L_mat_preserves_expanding_line_ae] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have harc_ae := ae_stableArcStep_mem_of_ae C hGoodOut_m hGoodOut_ae
  -- 2. Jointly measurable agreement sets `Agr k m l₁ l₂ ⊆ ℝ × (ℝ × ℝ)` on `Ioo (-r_1) r_1 × E_base n`
  let r₁ := (D.P n).r_1
  have hr₁_lt_r0 : r₁ < (D.P n).r_0 := lt_trans (D.P n).hr1_lt (by linarith [(D.P n).hr0_pos])
  let stepOf : ℝ × (ℝ × ℝ) → (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) := fun p =>
    let x := D.pieceInv n p.2
    let b := if x ∈ (D.P n).K then (D.P n).b₁ x else 0
    stableArcStep γ L₁ (projParamR b p.1) x
  have hstepOf_m : Measurable stepOf := by
    have hx_m : Measurable (fun p : ℝ × (ℝ × ℝ) => D.pieceInv n p.2) :=
      (D.measurable_pieceInv n).comp measurable_snd
    have hb_m : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        if D.pieceInv n p.2 ∈ (D.P n).K then (D.P n).b₁ (D.pieceInv n p.2) else 0) :=
      (D.measurable_b₁_piece n).comp hx_m
    have hu_m : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        projParamR (if D.pieceInv n p.2 ∈ (D.P n).K then (D.P n).b₁ (D.pieceInv n p.2) else 0) p.1) :=
      measurable_fst.div (measurable_const.sub (hb_m.mul measurable_fst))
    exact measurable_stableArcStep_comp_3a L₁ hu_m hx_m
  let dom : Set (ℝ × (ℝ × ℝ)) := Ioo (-r₁) r₁ ×ˢ D.E_base n
  have hdom_m : MeasurableSet dom := measurableSet_Ioo.prod (D.measurableSet_E_base n)
  have hdom_sub : dom ⊆ Ioo (-(D.P n).r_0) (D.P n).r_0 ×ˢ D.E_base n :=
    Set.prod_mono (Ioo_subset_Ioo (by linarith) hr₁_lt_r0.le) subset_rfl
  let γ₁_j : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => if p ∈ dom then D.liftγ₁ n p.2 p.1 else (0, 0)
  let γ₂_j : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => if p ∈ dom then D.liftγ₂ n p.2 p.1 else (0, 0)
  have hγ1j_m : Measurable γ₁_j := by
    have hc : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => D.liftγ₁ n p.2 p.1) dom :=
      (D.continuousOn_liftγ₁_joint n).mono hdom_sub
    exact measurable_of_isClosed fun B hB => by
      have h1 : MeasurableSet (dom ∩ (fun p : ℝ × (ℝ × ℝ) => D.liftγ₁ n p.2 p.1) ⁻¹' B) := by
        have hsub : Continuous (fun p : dom => D.liftγ₁ n p.1.2 p.1.1) :=
          continuousOn_iff_continuous_domRestrict.mp hc
        have hm1 : MeasurableSet ((fun p : dom => D.liftγ₁ n p.1.2 p.1.1) ⁻¹' B) := hsub.measurable hB.measurableSet
        have himg : ((↑) : dom → ℝ × (ℝ × ℝ)) '' ((fun p : dom => D.liftγ₁ n p.1.2 p.1.1) ⁻¹' B) =
            dom ∩ (fun p : ℝ × (ℝ × ℝ) => D.liftγ₁ n p.2 p.1) ⁻¹' B := by
          ext p; simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists]
          exact ⟨fun ⟨_, hpD, hpB, heq⟩ => by subst heq; exact ⟨hpD, hpB⟩, fun ⟨hpD, hpB⟩ => ⟨p, hpD, hpB, rfl⟩⟩
        rw [← himg]; exact hdom_m.subtype_image hm1
      have hsplit : γ₁_j ⁻¹' B =
          (dom ∩ (fun p : ℝ × (ℝ × ℝ) => D.liftγ₁ n p.2 p.1) ⁻¹' B) ∪
          (domᶜ ∩ if ((0 : ℝ), (0 : ℝ)) ∈ B then univ else ∅) := by
        ext p; by_cases hp : p ∈ dom
        · simp [γ₁_j, hp]
        · simp only [mem_preimage, γ₁_j, hp, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff, false_and, false_or]
          by_cases h0 : ((0 : ℝ), (0 : ℝ)) ∈ B <;> simp [h0]
      rw [hsplit]; refine h1.union (hdom_m.compl.inter ?_); split_ifs <;> simp
  have hγ2j_m : Measurable γ₂_j := by
    have hc : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => D.liftγ₂ n p.2 p.1) dom :=
      (D.continuousOn_liftγ₂_joint n).mono hdom_sub
    exact measurable_of_isClosed fun B hB => by
      have h1 : MeasurableSet (dom ∩ (fun p : ℝ × (ℝ × ℝ) => D.liftγ₂ n p.2 p.1) ⁻¹' B) := by
        have hsub : Continuous (fun p : dom => D.liftγ₂ n p.1.2 p.1.1) :=
          continuousOn_iff_continuous_domRestrict.mp hc
        have hm1 : MeasurableSet ((fun p : dom => D.liftγ₂ n p.1.2 p.1.1) ⁻¹' B) := hsub.measurable hB.measurableSet
        have himg : ((↑) : dom → ℝ × (ℝ × ℝ)) '' ((fun p : dom => D.liftγ₂ n p.1.2 p.1.1) ⁻¹' B) =
            dom ∩ (fun p : ℝ × (ℝ × ℝ) => D.liftγ₂ n p.2 p.1) ⁻¹' B := by
          ext p; simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists]
          exact ⟨fun ⟨_, hpD, hpB, heq⟩ => by subst heq; exact ⟨hpD, hpB⟩, fun ⟨hpD, hpB⟩ => ⟨p, hpD, hpB, rfl⟩⟩
        rw [← himg]; exact hdom_m.subtype_image hm1
      have hsplit : γ₂_j ⁻¹' B =
          (dom ∩ (fun p : ℝ × (ℝ × ℝ) => D.liftγ₂ n p.2 p.1) ⁻¹' B) ∪
          (domᶜ ∩ if ((0 : ℝ), (0 : ℝ)) ∈ B then univ else ∅) := by
        ext p; by_cases hp : p ∈ dom
        · simp [γ₂_j, hp]
        · simp only [mem_preimage, γ₂_j, hp, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff, false_and, false_or]
          by_cases h0 : ((0 : ℝ), (0 : ℝ)) ∈ B <;> simp [h0]
      rw [hsplit]; refine h1.union (hdom_m.compl.inter ?_); split_ifs <;> simp
  let Agr (k : ℕ) (m : ℤ) (l₁ l₂ : ℤ × ℤ) : Set (ℝ × (ℝ × ℝ)) :=
    { p | p ∈ dom ∧ stepOf p ∈ D.G k ∧
          D.z₁_piece k (stepOf p) = γ₁_j p + (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi)) ∧
          (if stepOf p ∈ (D.P k).K then (D.P k).z₂ (stepOf p) else (0, 0)) =
            scheduleLiftZ L₂.scale L₂.schedule (D.P n).i₂ m (γ₂_j p) +
              (l₂.1 * (2 * Real.pi), l₂.2 * (2 * Real.pi)) }
  have hAgr_m : ∀ k m l₁ l₂, MeasurableSet (Agr k m l₁ l₂) := fun k m l₁ l₂ => by
    have h1 := hdom_m
    have h2 := hstepOf_m (D.measurableSet_G k)
    have h3 : MeasurableSet { p : ℝ × (ℝ × ℝ) |
        D.z₁_piece k (stepOf p) = γ₁_j p + (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi)) } :=
      measurableSet_eq_fun ((D.measurable_z₁_piece k).comp hstepOf_m)
        (hγ1j_m.add (measurable_const (a := ((l₁.1 : ℝ) * (2 * Real.pi), (l₁.2 : ℝ) * (2 * Real.pi)))))
    have h4 : MeasurableSet { p : ℝ × (ℝ × ℝ) |
        (if stepOf p ∈ (D.P k).K then (D.P k).z₂ (stepOf p) else (0, 0)) =
          scheduleLiftZ L₂.scale L₂.schedule (D.P n).i₂ m (γ₂_j p) +
            (l₂.1 * (2 * Real.pi), l₂.2 * (2 * Real.pi)) } :=
      measurableSet_eq_fun ((D.measurable_z₂_piece k).comp hstepOf_m)
        (((measurable_scheduleLiftZ L₂.scale L₂.schedule (D.P n).i₂ m).comp hγ2j_m).add
          (measurable_const (a := ((l₂.1 : ℝ) * (2 * Real.pi), (l₂.2 : ℝ) * (2 * Real.pi)))))
    have heq : Agr k m l₁ l₂ = dom ∩ (stepOf ⁻¹' D.G k) ∩
        { p | D.z₁_piece k (stepOf p) = γ₁_j p + (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi)) } ∩
        { p | (if stepOf p ∈ (D.P k).K then (D.P k).z₂ (stepOf p) else (0, 0)) =
          scheduleLiftZ L₂.scale L₂.schedule (D.P n).i₂ m (γ₂_j p) +
            (l₂.1 * (2 * Real.pi), l₂.2 * (2 * Real.pi)) } := by
      ext p; simp only [Agr, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
    rw [heq]; exact ((h1.inter h2).inter h3).inter h4
  have hdens_all : ∀ᵐ x ∂C.σ_fin, x ∈ D.G n →
      ∀ (k : ℕ) (m : ℤ) (l₁ l₂ : ℤ × ℤ),
        ∀ᵐ t ∂(volume : Measure ℝ),
          (t, (D.P n).z₁ x) ∈ Agr k m l₁ l₂ →
            IsDensityPoint (Prod.mk t ⁻¹' Agr k m l₁ l₂) ((D.P n).z₁ x) := by
    have hvol_all : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
        ∀ (k : ℕ) (m : ℤ) (l₁ l₂ : ℤ × ℤ),
          ∀ᵐ t ∂(volume : Measure ℝ),
            (t, z) ∈ Agr k m l₁ l₂ → IsDensityPoint (Prod.mk t ⁻¹' Agr k m l₁ l₂) z :=
      ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => ae_all_iff.mpr fun l₁ =>
        ae_all_iff.mpr fun l₂ => ae_isDensityPoint_section_symm (hAgr_m k m l₁ l₂)
    have hσ := D.σ_fin_null_of_z₁_mem_null n (ae_iff.mp hvol_all)
    filter_upwards [compl_mem_ae_iff.mpr hσ] with x hx hxG
    by_contra hnot; exact hx ⟨hxG, hnot⟩
  -- 3. Combine everything at a.e. `x ∈ D.G n`
  filter_upwards [C.supp_ae, D.ae_analytic_baseDiff_curves n, harc_ae, hdens_all] with
      x hx_supp hcurves harc hdens hxG
  have hxK : x ∈ (D.P n).K := by rw [D.G_eq_diff n] at hxG; exact hxG.1
  have hm := (D.P n).mem_spec x hxK
  have hvel_eq := hnorm x hxK
  obtain ⟨D₁_mat, D₂_mat, hD1_an, hD2_an, hD1_fd, hD2_fd, hD1_0, hD2_0, _⟩ := hcurves hxG
  refine ⟨D₁_mat, D₂_mat, hD1_an, hD2_an, hD1_0, hD2_0, ?_⟩
  let z₀ := (D.P n).z₁ x
  have hz₀E : z₀ ∈ D.E_base n := ⟨x, hxK, rfl⟩
  have hb_bound : |(D.P n).b₁ x| * r₁ ≤ 1 / 2 := by
    have h1 : |(D.P n).b₁ x| * r₁ ≤ (D.P n).B_max * ((D.P n).r_0 / 4) :=
      mul_le_mul hm.2.2.2.2.2.2.1 (D.P n).hr1_lt.le (D.P n).hr1_pos.le (D.P n).hBmax
    nlinarith [(D.P n).h4Br0, (D.P n).hr0_pos, (D.P n).hBmax]
  let GoodU : Set ℝ :=
    { u | IsRegCode γ (stableShiftRaw γ u (normCrossingCode L₁ x.1)) ∧
          IsRegCode γ (stableShiftRaw γ u x.2) ∧
          stableArcStep γ L₁ u x ∈ GoodOut }
  have hGoodU_m : MeasurableSet GoodU := by
    have h1 : MeasurableSet { u : ℝ | IsRegCode γ (stableShiftRaw γ u (normCrossingCode L₁ x.1)) } :=
      measurable_stableShiftRaw_comp_3a γ measurable_id measurable_const (measurableSet_isRegCode γ)
    have h2 : MeasurableSet { u : ℝ | IsRegCode γ (stableShiftRaw γ u x.2) } :=
      measurable_stableShiftRaw_comp_3a γ measurable_id measurable_const (measurableSet_isRegCode γ)
    have h3 : MeasurableSet { u : ℝ | stableArcStep γ L₁ u x ∈ GoodOut } :=
      measurable_stableArcStep_comp_3a L₁ measurable_id measurable_const hGoodOut_m
    have heq : GoodU =
        { u | IsRegCode γ (stableShiftRaw γ u (normCrossingCode L₁ x.1)) } ∩
        { u | IsRegCode γ (stableShiftRaw γ u x.2) } ∩
        { u | stableArcStep γ L₁ u x ∈ GoodOut } := by
      ext u; simp only [GoodU, mem_ofPred_eq, mem_inter_iff, and_assoc]
    rw [heq]; exact (h1.inter h2).inter h3
  have harc_t : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-r₁) r₁)), projParamR ((D.P n).b₁ x) t ∈ GoodU :=
    ae_projParamR_of_ae (D.P n).hr1_pos hb_bound hGoodU_m harc
  have hdens_t : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-r₁) r₁)),
      ∀ (k : ℕ) (m : ℤ) (l₁ l₂ : ℤ × ℤ),
        (t, z₀) ∈ Agr k m l₁ l₂ → IsDensityPoint (Prod.mk t ⁻¹' Agr k m l₁ l₂) z₀ :=
    ae_restrict_of_ae (ae_all_iff.mpr fun k => ae_all_iff.mpr fun m =>
      ae_all_iff.mpr fun l₁ => ae_all_iff.mpr fun l₂ => hdens hxG k m l₁ l₂)
  have hiso_t : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-r₁) r₁)),
      ∀ (k : ℕ) (m : ℤ) (l₁ l₂ : ℤ × ℤ),
        (t, z₀) ∈ Agr k m l₁ l₂ →
          t ∈ closure ({ s : ℝ | (s, z₀) ∈ Agr k m l₁ l₂ } \ {t}) :=
    ae_restrict_of_ae (ae_all_iff.mpr fun k => ae_all_iff.mpr fun m =>
      ae_all_iff.mpr fun l₁ => ae_all_iff.mpr fun l₂ =>
        ae_not_isolated_of_subset { s : ℝ | (s, z₀) ∈ Agr k m l₁ l₂ })
  -- Build canonical curves `C₁, C₂` at `x` to identify `D.liftγ₁ n z₀` and `D.liftγ₂ n z₀`
  obtain ⟨χ₁_x, hreg₁_x⟩ := hm.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨χ₂_x, hreg₂_x⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
  let C₁ : CanonicalStableCurve L₁.scale L₁.schedule (D.P n).i₁.val z₀ ((D.P n).E₁ x)
      ((D.P n).Y₁ x) (B_orth L₁.multiplier).det :=
    mkCanonicalCurve (z := ((D.P n).i₁, x.1.1.2)) L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero)
      hm.2.2.2.2.1 hreg₁_x hm.2.2.2.2.2.2.2.2.1
  let C₂ : CanonicalStableCurve L₂.scale L₂.schedule (D.P n).i₂.val ((D.P n).z₂ x)
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det :=
    mkCanonicalCurve (z := ((D.P n).i₂, x.2.2.2.2.2.1)) L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero)
      hm.2.2.2.2.2.1 hreg₂_x hm.2.2.2.2.2.2.2.2.2.1
  have hspec := (D.P n).curve_spec x hxK C₁ C₂
  have hγ₁_eq_on : ∀ s ∈ Ioo (-r₁) r₁, D.liftγ₁ n z₀ s = C₁.Γ 0 (projParamR ((D.P n).b₁ x) s) := fun s hs => by
    unfold liftγ₁; rw [D.liftγ₁_C_eq n hxK (s : ℂ),
      (hspec.2.2.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1]; simp [re2, toC2]
  have hγ₂_eq_on : ∀ s ∈ Ioo (-r₁) r₁, D.liftγ₂ n z₀ s = C₂.Γ 0 (projParamR ((D.P n).b₁ x) s) := fun s hs => by
    unfold liftγ₂; rw [D.liftγ₂_C_eq n hxK (s : ℂ),
      (hspec.2.2.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.1]; simp [re2, toC2]
  have h1_lbl : labelCodeOf (normCrossingCode L₁ x.1) = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) := rfl
  have h1_reg : IsRegCode γ (normCrossingCode L₁ x.1) := isRegCode_coordToCode L₁ hx_supp.1
  obtain ⟨X₁, χ₁_X, hX₁L, hX₁_enc, hX₁_reg⟩ := crossing_of_isRegCode_label_2b L₁ h1_lbl h1_reg
  obtain ⟨X₂, χ₂_X, hX₂L, hX₂_enc, hX₂_reg⟩ := crossing_of_isRegCode_label_2b L₂ hx_supp.2.1 hx_supp.2.2.1
  have hC1_proj : ∀ u : ℝ, radianLiftProj ((mkCurveB X₁ hX₁_reg).Γ 0 u) = radianLiftProj (C₁.Γ 0 u) := by
    subst hX₁L
    have hi1 : X₁.point.1 = (D.P n).i₁ := Fin.ext (by
      have := congrArg (fun c : CrossingCode => c.2.2.2.1) hX₁_enc
      dsimp only [LabeledCrossing.encode, normCrossingCode, coordToCode] at this
      exact this.trans (congrArg Fin.val hm.1))
    have hpt1 : X₁.point = ((D.P n).i₁, x.1.1.2) := Prod.ext hi1 (by
      have := congrArg (fun c : CrossingCode => c.2.2.2.2.1) hX₁_enc
      dsimp only [LabeledCrossing.encode, normCrossingCode, coordToCode] at this
      exact this)
    have hY1 : X₁.Y = (D.P n).Y₁ x :=
      (congrArg (fun c : CrossingCode => c.2.2.2.2.2.2) hX₁_enc).trans hvel_eq.2.symm
    have hE1 : X₁.E = (D.P n).E₁ x :=
      (congrArg (fun c : CrossingCode => c.2.2.2.2.2.1) hX₁_enc).trans hvel_eq.1.symm
    let C₁_X : CanonicalStableCurve X₁.label.scale X₁.label.schedule X₁.point.1.val
        (torusCanonLift X₁.point.2) X₁.E X₁.Y X₁.label.multiplier :=
      { Γ := (mkCurveB X₁ hX₁_reg).Γ, analytic := (mkCurveB X₁ hX₁_reg).analytic,
        base := (mkCurveB X₁ hX₁_reg).base, vel0 := (mkCurveB X₁ hX₁_reg).vel0,
        transport := (mkCurveB X₁ hX₁_reg).transport, decay := (mkCurveB X₁ hX₁_reg).decay,
        normalization := fun s => by simpa [det_B_orth] using (mkCurveB X₁ hX₁_reg).normalization s }
    let C₁' : CanonicalStableCurve X₁.label.scale X₁.label.schedule X₁.point.1.val
        z₀ X₁.E X₁.Y X₁.label.multiplier :=
      { Γ := C₁.Γ, analytic := C₁.analytic, base := C₁.base,
        vel0 := C₁.vel0.trans hY1.symm,
        transport := fun i s => by rw [hi1]; exact C₁.transport i s,
        decay := by rw [hi1]; exact C₁.decay,
        normalization := fun s => by rw [hi1, hE1]; simpa [det_B_orth] using C₁.normalization s }
    have hz_lift : radianLiftProj z₀ = X₁.point.2 := by rw [hpt1]; exact hm.2.2.2.2.1
    have hreg1' : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁_x := by
      rw [hpt1, hE1, hY1]; exact hreg₁_x
    obtain ⟨b, _, hYb, _, hproj⟩ := radianLiftProj_canonicalCurve_eq_scale X₁.label.scale_pos
      X₁.label.multiplier_ne_zero (radianLiftProj_torusCanonLift X₁.point.2) hX₁_reg X₁.bracket_one C₁_X
      X₁.label.multiplier_ne_zero hz_lift hreg1' X₁.bracket_one C₁'
    have hb1 : b = 1 := by
      have hY_ne : X₁.Y ≠ 0 := fun h0 => by have := X₁.bracket_one; rw [h0] at this; simp [det2] at this
      have h1 : (b - 1) • X₁.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hY_ne)
    subst hb1; intro u; simpa using (hproj u).symm
  have hC2_proj : ∀ u : ℝ, radianLiftProj ((mkCurveB X₂ hX₂_reg).Γ 0 u) = radianLiftProj (C₂.Γ 0 u) := by
    subst hX₂L
    have hi2 : X₂.point.1 = (D.P n).i₂ := Fin.ext ((congrArg (fun c : CrossingCode => c.2.2.2.1) hX₂_enc).trans hm.2.2.2.1)
    have hpt2 : X₂.point = ((D.P n).i₂, x.2.2.2.2.2.1) := Prod.ext hi2 (congrArg (fun c : CrossingCode => c.2.2.2.2.1) hX₂_enc)
    have hY2 : X₂.Y = x.2.2.2.2.2.2.2 := congrArg (fun c : CrossingCode => c.2.2.2.2.2.2) hX₂_enc
    have hE2 : X₂.E = x.2.2.2.2.2.2.1 := congrArg (fun c : CrossingCode => c.2.2.2.2.2.1) hX₂_enc
    let C₂_X : CanonicalStableCurve X₂.label.scale X₂.label.schedule X₂.point.1.val
        (torusCanonLift X₂.point.2) X₂.E X₂.Y X₂.label.multiplier :=
      { Γ := (mkCurveB X₂ hX₂_reg).Γ, analytic := (mkCurveB X₂ hX₂_reg).analytic,
        base := (mkCurveB X₂ hX₂_reg).base, vel0 := (mkCurveB X₂ hX₂_reg).vel0,
        transport := (mkCurveB X₂ hX₂_reg).transport, decay := (mkCurveB X₂ hX₂_reg).decay,
        normalization := fun s => by simpa [det_B_orth] using (mkCurveB X₂ hX₂_reg).normalization s }
    let C₂' : CanonicalStableCurve X₂.label.scale X₂.label.schedule X₂.point.1.val
        ((D.P n).z₂ x) X₂.E X₂.Y X₂.label.multiplier :=
      { Γ := C₂.Γ, analytic := C₂.analytic, base := C₂.base,
        vel0 := C₂.vel0.trans hY2.symm,
        transport := fun i s => by rw [hi2]; exact C₂.transport i s,
        decay := by rw [hi2]; exact C₂.decay,
        normalization := fun s => by rw [hi2, hE2]; simpa [det_B_orth] using C₂.normalization s }
    have hz_lift : radianLiftProj ((D.P n).z₂ x) = X₂.point.2 := by rw [hpt2]; exact hm.2.2.2.2.2.1
    have hreg2' : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂_x := by
      rw [hpt2, hE2, hY2]; exact hreg₂_x
    obtain ⟨b, _, hYb, _, hproj⟩ := radianLiftProj_canonicalCurve_eq_scale X₂.label.scale_pos
      X₂.label.multiplier_ne_zero (radianLiftProj_torusCanonLift X₂.point.2) hX₂_reg X₂.bracket_one C₂_X
      X₂.label.multiplier_ne_zero hz_lift hreg2' X₂.bracket_one C₂'
    have hb1 : b = 1 := by
      have hY_ne : X₂.Y ≠ 0 := fun h0 => by have := X₂.bracket_one; rw [h0] at this; simp [det2] at this
      have h1 : (b - 1) • X₂.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hY_ne)
    subst hb1; intro u; simpa using (hproj u).symm
  -- Now work pointwise for a.e. `t ∈ Ioo (-r₁) r₁`
  filter_upwards [ae_restrict_mem measurableSet_Ioo, harc_t, hdens_t, hiso_t] with t htI htGood hdt hisot hdet1
  let u := projParamR ((D.P n).b₁ x) t
  let y := stableArcStep γ L₁ u x
  have hy_out : y ∈ GoodOut := htGood.2.2
  obtain ⟨k, hyGk⟩ := mem_iUnion.mp hy_out.1
  have hyKk : y ∈ (D.P k).K := by rw [D.G_eq_diff k] at hyGk; exact hyGk.1
  have hmk := (D.P k).mem_spec y hyKk
  obtain ⟨hbr1_u, χ₁_u, hreg1_u, henc1_u⟩ := stableShiftRaw_eq_of_regular hX₁_reg (by rw [hX₁_enc]; exact htGood.1)
  obtain ⟨hbr2_u, χ₂_u, hreg2_u, henc2_u⟩ := stableShiftRaw_eq_of_regular hX₂_reg (by rw [hX₂_enc]; exact htGood.2.1)
  let W₂ : LabeledCrossing γ :=
    { label := X₂.label, point := (X₂.point.1, radianLiftProj ((mkCurveB X₂ hX₂_reg).Γ 0 u)),
      E := (stableShiftRaw γ u X₂.encode).2.2.2.2.2.1,
      Y := deriv ((mkCurveB X₂ hX₂_reg).Γ 0) u, bracket_one := hbr2_u }
  have hW2_enc : W₂.encode = stableShiftRaw γ u x.2 := by rw [← hX₂_enc]; exact henc2_u.symm
  let r_comp := -((codeToCoord L₁ (stableShiftRaw γ u (normCrossingCode L₁ x.1))).2 -
    logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ (stableShiftRaw γ u (normCrossingCode L₁ x.1))).1)
  let W₂_h := W₂.heightShift r_comp
  have hW2h_reg : IsScheduleRegular W₂_h.label.scale W₂_h.label.schedule W₂_h.point W₂_h.E W₂_h.Y χ₂_u :=
    isScheduleRegular_heightShift hreg2_u r_comp
  obtain ⟨m, hm_date⟩ := exists_shiftDate_eq_codeToFund W₂_h hW2h_reg
  have hy2_eq : y.2 = (W₂_h.shiftDate m).encode := by
    change codeToFund γ (codeHeightShift r_comp (stableShiftRaw γ u x.2)) = _
    rw [← hW2_enc, codeHeightShift_encode, hm_date]
  have htI' : t ∈ Ioo (-r₁) r₁ := htI
  have hy1_tor : y.1.1.2 = radianLiftProj (D.liftγ₁ n z₀ t) := by
    have h1_lbl_u : labelCodeOf (stableShiftRaw γ u (normCrossingCode L₁ x.1)) =
        (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) := by
      rw [← hX₁_enc, henc1_u]; simp [labelCodeOf, LabeledCrossing.encode, hX₁L]
    obtain ⟨_, _, hp1_enc, _, _⟩ := regular_of_isRegCode_label h1_lbl_u htGood.1
    have h2 : (codeToCoord L₁ (stableShiftRaw γ u (normCrossingCode L₁ x.1))).1.1.2 =
        (stableShiftRaw γ u (normCrossingCode L₁ x.1)).2.2.2.2.1 := by rw [← hp1_enc]; rfl
    change (codeToCoord L₁ (stableShiftRaw γ u (normCrossingCode L₁ x.1))).1.1.2 = _
    rw [h2, ← hX₁_enc, henc1_u]; dsimp only [LabeledCrossing.encode]; rw [hC1_proj u, hγ₁_eq_on t htI']
  have hy2_tor : y.2.2.2.2.2.1 = (orbitAt L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n z₀ t)) m).2 := by
    have hsh := shiftDate_encode_fields W₂_h m
    have hi2_X : X₂.point.1.val = (D.P n).i₂.val :=
      (congrArg (fun c : CrossingCode => c.2.2.2.1) hX₂_enc).trans hm.2.2.2.1
    rw [hy2_eq]; change (W₂_h.shiftDate m).point.2 = _; rw [hsh.2.2.1]
    subst hX₂L
    have hi2_eq : X₂.point.1 = (D.P n).i₂ := Fin.ext hi2_X
    dsimp only [W₂_h, LabeledCrossing.heightShift, W₂]
    rw [hC2_proj u, hγ₂_eq_on t htI', hi2_eq]
  obtain ⟨k1a, k1b, hl1⟩ := (radianLiftProj_eq_iff ((D.P k).z₁ y) (D.liftγ₁ n z₀ t)).mp
    (hmk.2.2.2.2.1.trans hy1_tor)
  have hproj2 : radianLiftProj ((D.P k).z₂ y) =
      radianLiftProj (scheduleLiftZ L₂.scale L₂.schedule (D.P n).i₂ m (D.liftγ₂ n z₀ t)) := by
    rw [hmk.2.2.2.2.2.1, hy2_tor, ← congrArg Prod.snd
      (scheduleLiftStepZ_proj L₂.scale L₂.schedule (D.P n).i₂ m (D.liftγ₂ n z₀ t))]
  obtain ⟨k2a, k2b, hl2⟩ := (radianLiftProj_eq_iff _ _).mp hproj2
  let l₁ : ℤ × ℤ := (k1a, k1b)
  let l₂ : ℤ × ℤ := (k2a, k2b)
  have hl1' : (D.P k).z₁ y = D.liftγ₁ n z₀ t + (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi)) := by
    ext <;> simp [l₁, hl1]
  have hl2' : (D.P k).z₂ y =
      scheduleLiftZ L₂.scale L₂.schedule (D.P n).i₂ m (D.liftγ₂ n z₀ t) +
        (l₂.1 * (2 * Real.pi), l₂.2 * (2 * Real.pi)) := by
    ext <;> simp [l₂, hl2]
  have hstep_z0 : stepOf (t, z₀) = y := by
    dsimp only [stepOf, y, u]; rw [D.pieceInv_eq n hxK]; simp [hxK]
  have htz_mem : (t, z₀) ∈ Agr k m l₁ l₂ := by
    have hdom_tz : (t, z₀) ∈ dom := ⟨htI', hz₀E⟩
    refine ⟨hdom_tz, by rwa [hstep_z0], ?_, ?_⟩
    · rw [hstep_z0]; simp only [z₁_piece, hyKk, ↓reduceIte, γ₁_j, hdom_tz, hl1']
    · rw [hstep_z0]; simp only [hyKk, ↓reduceIte, γ₂_j, hdom_tz, hl2']
  -- Step A: Differentiate in `z` at density point `z₀` of `Prod.mk t ⁻¹' Agr k m l₁ l₂`
  let Φ₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun z => D.liftγ₁ n z t + (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi))
  let Φ₂ : (ℝ × ℝ) → (ℝ × ℝ) := fun w =>
    scheduleLiftZ L₂.scale L₂.schedule (D.P n).i₂ m w + (l₂.1 * (2 * Real.pi), l₂.2 * (2 * Real.pi))
  have hEqOn_z : EqOn (D.liftPosExt k ∘ Φ₁) (Φ₂ ∘ fun z => D.liftγ₂ n z t) (Prod.mk t ⁻¹' Agr k m l₁ l₂) := by
    rintro z ⟨hdom_z, hyG', hz1', hz2'⟩
    have hyK' : stepOf (t, z) ∈ (D.P k).K := by rw [D.G_eq_diff k] at hyG'; exact hyG'.1
    simp only [Function.comp_apply, Φ₁, Φ₂]
    simp only [z₁_piece, hyK', ↓reduceIte, γ₁_j, hdom_z] at hz1'
    simp only [hyK', ↓reduceIte, γ₂_j, hdom_z] at hz2'
    rw [← hz1', D.liftPosExt_eq k hyK', hz2']
  have hsub_E : Prod.mk t ⁻¹' Agr k m l₁ l₂ ⊆ D.E_base n := fun z hz => hz.1.2
  have ht_half : t ∈ Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2) :=
    ⟨by linarith [htI.1, (D.P n).hr1_lt, (D.P n).hr0_pos], by linarith [htI.2, (D.P n).hr1_lt, (D.P n).hr0_pos]⟩
  have hLy_fd : HasFDerivAt (D.liftPosExt k) (matToCLM (D.L_mat y)) ((D.P k).z₁ y) := by
    rw [D.L_mat_eq_on_G hyGk, baseDiffMat, matToCLM_clmToMat]
    exact (hy_out.2.1 k hyGk).hasFDerivAt
  have hΦ₁_fd : HasFDerivWithinAt Φ₁ (matToCLM (D₁_mat t)) (D.E_base n) z₀ := (hD1_fd t ht_half).add_const _
  have hL_comp : HasFDerivWithinAt (D.liftPosExt k ∘ Φ₁)
      ((matToCLM (D.L_mat y)).comp (matToCLM (D₁_mat t))) (D.E_base n) z₀ := by
    have h2 := hLy_fd; rw [hl1'] at h2; exact h2.comp_hasFDerivWithinAt z₀ hΦ₁_fd
  let H_mat := cocycleZMat L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n z₀ t)) m
  have hΦ₂_fd : HasFDerivAt Φ₂ (matToCLM H_mat) (D.liftγ₂ n z₀ t) :=
    (hasFDerivAt_scheduleLiftZ L₂.scale L₂.schedule (D.P n).i₂ m (D.liftγ₂ n z₀ t)).add_const _
  have hR_comp : HasFDerivWithinAt (Φ₂ ∘ fun z => D.liftγ₂ n z t)
      ((matToCLM H_mat).comp (matToCLM (D₂_mat t))) (D.E_base n) z₀ :=
    hΦ₂_fd.comp_hasFDerivWithinAt z₀ (hD2_fd t ht_half)
  have hclm_z := fderivWithin_eq_of_eqOn_density (hL_comp.mono hsub_E) (hR_comp.mono hsub_E)
    (fun z hz => hEqOn_z hz.1) ⟨htz_mem, htz_mem⟩ (by simpa only [inter_self] using hdt k m l₁ l₂ htz_mem)
  have hmat_z : D.L_mat y * D₁_mat t = H_mat * D₂_mat t := by
    have := congrArg clmToMat hclm_z; simpa only [clmToMat_comp, clmToMat_matToCLM] using this
  let M := D₂_mat t * (D₁_mat t)⁻¹
  have hLy_eq_HM : D.L_mat y = H_mat * M := by
    have hinv : D₁_mat t * (D₁_mat t)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (D₁_mat t) (isUnit_iff_ne_zero.mpr hdet1)
    calc D.L_mat y = D.L_mat y * (D₁_mat t * (D₁_mat t)⁻¹) := by rw [hinv, mul_one]
      _ = (D.L_mat y * D₁_mat t) * (D₁_mat t)⁻¹ := by rw [Matrix.mul_assoc]
      _ = (H_mat * D₂_mat t) * (D₁_mat t)⁻¹ := by rw [hmat_z]
      _ = H_mat * M := by rw [Matrix.mul_assoc]
  -- Step B: Differentiate in `t` at non-isolated point `t` of `{ s | (s, z₀) ∈ Agr k m l₁ l₂ }`
  have hγ1_diff : DifferentiableAt ℝ (D.liftγ₁ n z₀) t := by
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (D.P n).r_0 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith [htI.1], by linarith [htI.2]⟩
    have hc := ((D.liftγ₁_C_holo n hz₀E).differentiableAt (isOpen_ball.mem_nhds ht_ball)).restrictScalars ℝ
    have hcomp := hc.comp t Complex.ofRealCLM.differentiableAt
    exact (Complex.reCLM.differentiableAt.comp t (DifferentiableAt.fst hcomp)).prodMk
      (Complex.reCLM.differentiableAt.comp t (DifferentiableAt.snd hcomp))
  have hγ2_diff : DifferentiableAt ℝ (D.liftγ₂ n z₀) t := by
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (D.P n).r_0 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith [htI.1], by linarith [htI.2]⟩
    have hc := ((D.liftγ₂_C_holo n hz₀E).differentiableAt (isOpen_ball.mem_nhds ht_ball)).restrictScalars ℝ
    have hcomp := hc.comp t Complex.ofRealCLM.differentiableAt
    exact (Complex.reCLM.differentiableAt.comp t (DifferentiableAt.fst hcomp)).prodMk
      (Complex.reCLM.differentiableAt.comp t (DifferentiableAt.snd hcomp))
  have hEqOn_t : EqOn (fun s => D.liftPosExt k (D.liftγ₁ n z₀ s + (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi))))
      (fun s => Φ₂ (D.liftγ₂ n z₀ s)) { s : ℝ | (s, z₀) ∈ Agr k m l₁ l₂ } := by
    rintro s ⟨⟨hsI, _⟩, hyG', hz1', hz2'⟩
    have hyK' : stepOf (s, z₀) ∈ (D.P k).K := by rw [D.G_eq_diff k] at hyG'; exact hyG'.1
    simp only [z₁_piece, hyK', ↓reduceIte, γ₁_j, dom, hsI, hz₀E, mem_prod, and_self] at hz1'
    simp only [hyK', ↓reduceIte, γ₂_j, dom, hsI, hz₀E, mem_prod, and_self] at hz2'
    dsimp only [Φ₂]; rw [← hz1', D.liftPosExt_eq k hyK', hz2']
  have hL_td : HasDerivAt (fun s => D.liftPosExt k (D.liftγ₁ n z₀ s + (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi))))
      (matApp (D.L_mat y) (deriv (D.liftγ₁ n z₀) t)) t := by
    have h2 := hLy_fd; rw [hl1'] at h2; exact h2.comp_hasDerivAt t (hγ1_diff.hasDerivAt.add_const _)
  have hR_td : HasDerivAt (fun s => Φ₂ (D.liftγ₂ n z₀ s)) (matApp H_mat (deriv (D.liftγ₂ n z₀) t)) t :=
    hΦ₂_fd.comp_hasDerivAt t hγ2_diff.hasDerivAt
  have hvel_eq_t : matApp (D.L_mat y) (deriv (D.liftγ₁ n z₀) t) = matApp H_mat (deriv (D.liftγ₂ n z₀) t) :=
    deriv_eq_of_eqOn_nonisolated hL_td hR_td hEqOn_t htz_mem (hisot k m l₁ l₂ htz_mem)
  have hH_det : H_mat.det = 1 := cocycleZMat_det L₂.scale L₂.schedule _ m
  refine ⟨?_, ?_⟩
  · apply matApp_inj_of_det_one hH_det; rw [← matApp_mul, ← hLy_eq_HM]; exact hvel_eq_t
  · -- Step C: `det2 (matApp M e₁) e₂ = 0` from `hy_out.2.2`
    intro e₁ e₂ χ₁ χ₂ hreg₁_t hreg₂_t
    have hy1_i : y.1.1.1 = (D.P n).i₁ := by
      have h1_lbl_u : labelCodeOf (stableShiftRaw γ u (normCrossingCode L₁ x.1)) =
          (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) := by
        rw [← hX₁_enc, henc1_u]; simp [labelCodeOf, LabeledCrossing.encode, hX₁L]
      obtain ⟨_, _, hp1_enc, _, _⟩ := regular_of_isRegCode_label h1_lbl_u htGood.1
      have h2 : (codeToCoord L₁ (stableShiftRaw γ u (normCrossingCode L₁ x.1))).1.1.1.val =
          (stableShiftRaw γ u (normCrossingCode L₁ x.1)).2.2.2.1 :=
        congrArg (fun d : CrossingCode => d.2.2.2.1) hp1_enc
      apply Fin.ext
      change (codeToCoord L₁ (stableShiftRaw γ u (normCrossingCode L₁ x.1))).1.1.1.val = _
      rw [h2, ← hX₁_enc, henc1_u]; dsimp only [LabeledCrossing.encode]
      have hi1_X : X₁.point.1.val = (D.P n).i₁.val := by
        have := congrArg (fun c : CrossingCode => c.2.2.2.1) hX₁_enc
        dsimp only [LabeledCrossing.encode, normCrossingCode, coordToCode] at this
        exact this.trans (congrArg Fin.val hm.1)
      exact hi1_X
    have hy1_pt : y.1.1 = ((D.P n).i₁, radianLiftProj (D.liftγ₁ n z₀ t)) := Prod.ext hy1_i hy1_tor
    have hsel₁ := scheduleSel_spec_of_regular hreg₁_t
    have he1_par : ∃ c₁ : ℝ, c₁ ≠ 0 ∧ normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1 = c₁ • e₁ := by
      have hE1_sel : normExpandVel L₁.scale L₁.schedule L₁.multiplier y.1 =
          (orientSign y.1.2 * Real.exp (-logNormStableVel L₁.scale L₁.schedule y.1)) •
            scheduleESel L₁.scale L₁.schedule L₁.multiplier y.1.1 :=
        coordE_eq_smul_scheduleESel (y.1, logNormStableVel L₁.scale L₁.schedule y.1)
      have he1_ne : e₁ ≠ 0 := fun h0 => by have := hreg₁_t.2.1; rw [h0] at this; simp [det2] at this
      obtain ⟨s₀, hs₀⟩ := exists_smul_of_det2_zero he1_ne hsel₁.2.2.1
      obtain ⟨_, hreg_s, _⟩ := hsel₁.2.2.2.2.2.2 L₁.multiplier L₁.multiplier_ne_zero
      have hsel_s := scheduleSel_spec_of_regular hreg_s
      have hdet_s : det2 (scheduleESel L₁.scale L₁.schedule L₁.multiplier ((D.P n).i₁, radianLiftProj (D.liftγ₁ n z₀ t))) e₁ = 0 := by
        obtain ⟨a, ha⟩ := exists_smul_of_det2_zero (fun h0 => by
          have := hsel₁.2.2.2.1; rw [h0] at this; simp [det2] at this)
          (show det2 (scheduleESel L₁.scale L₁.schedule L₁.multiplier ((D.P n).i₁, radianLiftProj (D.liftγ₁ n z₀ t)))
            (scheduleERaw L₁.scale L₁.schedule ((D.P n).i₁, radianLiftProj (D.liftγ₁ n z₀ t))) = 0 by
              unfold det2 at hsel_s ⊢; linarith only [hsel_s.2.2.1])
        rw [ha, hs₀, smul_smul]; simp [det2]; ring
      obtain ⟨s₁, hs₁⟩ := exists_smul_of_det2_zero he1_ne hdet_s
      have hs₁_ne : s₁ ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hs₁; have := hreg_s.2.1; rw [hs₁] at this; simp [det2] at this
      refine ⟨(orientSign y.1.2 * Real.exp (-logNormStableVel L₁.scale L₁.schedule y.1)) * s₁,
        mul_ne_zero (mul_ne_zero (by cases y.1.2 <;> simp [orientSign]) (Real.exp_ne_zero _)) hs₁_ne, ?_⟩
      rw [hE1_sel, hy1_pt, hs₁, smul_smul]
    have he2_par : ∃ c₂ : ℝ, c₂ ≠ 0 ∧ y.2.2.2.2.2.2.1 = c₂ • matApp H_mat e₂ := by
      have hsh := shiftDate_encode_fields W₂_h m
      have hyE2 : y.2.2.2.2.2.2.1 = Real.exp (-r_comp) • matApp H_mat W₂.E := by
        rw [hy2_eq]; change (W₂_h.shiftDate m).E = _; rw [hsh.2.2.2.1]
        subst hX₂L
        have hi2_eq : X₂.point.1 = (D.P n).i₂ := Fin.ext ((congrArg (fun c : CrossingCode => c.2.2.2.1) hX₂_enc).trans hm.2.2.2.1)
        dsimp only [W₂_h, LabeledCrossing.heightShift, W₂]
        rw [hC2_proj u, ← hγ₂_eq_on t htI', hi2_eq, matApp_smul]
      have hW2_reg_pt : IsScheduleRegular L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n z₀ t))
          W₂.E W₂.Y χ₂_u := by
        subst hX₂L
        have hi2_eq : X₂.point.1 = (D.P n).i₂ := Fin.ext ((congrArg (fun c : CrossingCode => c.2.2.2.1) hX₂_enc).trans hm.2.2.2.1)
        have hpt : W₂.point = ((D.P n).i₂, radianLiftProj (D.liftγ₂ n z₀ t)) := by
          dsimp only [W₂]; rw [hC2_proj u, ← hγ₂_eq_on t htI', hi2_eq]
        rwa [← hpt]
      have hsel₂ := scheduleSel_spec_of_regular hreg₂_t
      have hsel₂_W := scheduleSel_spec_of_regular hW2_reg_pt
      have he2_ne : e₂ ≠ 0 := fun h0 => by have := hreg₂_t.2.1; rw [h0] at this; simp [det2] at this
      have hraw2_ne : scheduleERaw L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n z₀ t)) ≠ 0 := fun h0 => by
        have := hsel₂.2.2.2.1; rw [h0] at this; simp [det2] at this
      obtain ⟨s_w, hs_w⟩ := exists_smul_of_det2_zero hraw2_ne
        (show det2 W₂.E (scheduleERaw L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n z₀ t))) = 0 by
          unfold det2 at hsel₂_W ⊢; linarith only [hsel₂_W.2.2.1])
      obtain ⟨s_e, hs_e⟩ := exists_smul_of_det2_zero he2_ne hsel₂.2.2.1
      have hs_w_ne : s_w ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hs_w; have := hW2_reg_pt.2.1; rw [hs_w] at this; simp [det2] at this
      have hs_e_ne : s_e ≠ 0 := fun h0 => by rw [h0, zero_smul] at hs_e; exact hraw2_ne hs_e
      refine ⟨Real.exp (-r_comp) * (s_w * s_e),
        mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero hs_w_ne hs_e_ne), ?_⟩
      rw [hyE2, hs_w, hs_e, smul_smul, matApp_smul, smul_smul]
    obtain ⟨c₁, hc₁_ne, hc₁⟩ := he1_par
    obtain ⟨c₂, hc₂_ne, hc₂⟩ := he2_par
    have hdet_y := hy_out.2.2
    rw [hc₁, hc₂, hLy_eq_HM, matApp_smul, matApp_mul] at hdet_y
    have h1 : (c₁ * c₂) * det2 (matApp H_mat (matApp M e₁)) (matApp H_mat e₂) = 0 := by
      have hsc : det2 (c₁ • matApp H_mat (matApp M e₁)) (c₂ • matApp H_mat e₂) =
          (c₁ * c₂) * det2 (matApp H_mat (matApp M e₁)) (matApp H_mat e₂) := by
        unfold det2; simp; ring
      rwa [← hsc]
    have h2 : det2 (matApp H_mat (matApp M e₁)) (matApp H_mat e₂) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hc₁_ne hc₂_ne)
    rwa [det2_matApp, hH_det, one_mul] at h2

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
