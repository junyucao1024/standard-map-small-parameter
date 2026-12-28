module

public import SmallParameterStandardMap.Rigidity.R08
public import SmallParameterStandardMap.Rigidity.R09.Step1b2_HopfCountability
public import SmallParameterStandardMap.Rigidity.R09.Step4c2b_LinearAnalyticTest

@[expose] public section

/-!
# Track 5 (`R09`, Aggregator): Fixed-Schedule Stable-Curve Test (`FixedScheduleCurveTestProp`)

Combines the four stages of `R09`:
- Stage 1 (`Step1b2_HopfCountability`): essential countability of `scheduleMap`-invariant Borel
  functions on `scheduleRegSet A d`.
- Stages 2–3 (`Step3b2_ShearNotCoboundary`): non-coboundary theorem for the quadratic shear
  observable `shearObs B A d` outside `D_exc_2_R08`.
- Stage 4a–4b (`Step4a_ApproxDerivAndExpCalc`, `Step4b1_CurveCAndApproxDeriv`,
  `Step4b2_CDagNoLinExp`): approximate continuity of `curveC` at `0`, a.e. approximate
  differentiability with `curveCDag`, non-existence of first-order approximate linear expansions
  for `curveCDag`, and degree-`≤ 2` real-analytic polynomial non-relation.
- Stage 4c (`Step4c1_PastOrbitLip`, `Step4c2a_SecantDerivWithin`, `Step4c2b_LinearAnalyticTest`):
  fixed-scale linear analytic test `W_t(V(t)) = det2 E_t (J(t) E_t) ⇒ V = 0 ∧ J scalar`.

Exports `SmallParameterStandardMap.fixedScheduleCurveTest_proof : FixedScheduleCurveTestProp`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap

open MeasureTheory Filter Topology Set
open scoped Matrix
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R24

private lemma hasApproxContAt_congr_ae_at {f g : ℝ → ℝ} {x : ℝ}
    (hfx : f x = g x) (hae : f =ᵐ[volume] g) (hf : HasApproxContAt f x) :
    HasApproxContAt g x := fun ε hε => by
  refine (hf ε hε).congr fun r => ?_
  congr 2; refine measure_congr ?_
  filter_upwards [hae] with t ht
  change (t ∈ { s ∈ Icc (x - r) (x + r) | ε < |f s - f x| }) ↔
    (t ∈ { s ∈ Icc (x - r) (x + r) | ε < |g s - g x| })
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [← ht, ← hfx]⟩,
    fun ⟨h1, h2⟩ => ⟨h1, by rwa [ht, hfx]⟩⟩

/-- **Theorem `R09` (`FixedScheduleCurveTestProp`, `8b691ab427585dc6`)**. -/
theorem fixedScheduleCurveTest_proof : FixedScheduleCurveTestProp := by
  intro γ hγ
  refine ⟨D_exc_R08 γ hγ, D_exc_R08_countable hγ, D_exc_R08_subset_Ioi hγ, ?_⟩
  intro d hd A hA hnot
  have hnot2 : A ∉ D_exc_2_R08 γ hγ := not_mem_D_exc_2_of_not_mem_D_exc_R08 hγ hA hnot
  refine ⟨fun g hg hinv => essential_countability_of_invariant hA hg hinv, ?_⟩
  intro B hB
  filter_upwards [curveCDag_no_approxLinExp_ae hγ hd hA hnot2 hB] with z hz_dag
  intro z_lift E Y χ hz_proj hreg hbr
  refine ⟨⟨mkCanonicalCurve hA hB hz_proj hreg hbr⟩, fun C => ?_⟩
  obtain ⟨hcont_C, hdag_ae⟩ := hz_dag z_lift E Y χ hz_proj hreg hbr C
  refine ⟨?_, ?_⟩
  · intro c hc_meas hc0 hc_ae
    have hc0_eq : curveC B C 0 = c 0 := by
      have h0 := (curveC_eq_of_regular hB C (by rw [C.vel0]; exact hbr)
        (by rw [C.base, C.vel0, hz_proj]; exact hreg)).2
      rw [h0, hc0]
    have hc_eq_ae : curveC B C =ᵐ[volume] c :=
      hc_ae.mono fun t ⟨E_t, χ_t, hbr_t, hreg_t, hct⟩ => by
        rw [(curveC_eq_of_regular hB C hbr_t hreg_t).2, hct]
    have hc_cont : HasApproxContAt c 0 := hasApproxContAt_congr_ae_at hc0_eq hc_eq_ae hcont_C
    have hc_dag_ae : ∀ᵐ t ∂(volume : Measure ℝ),
        HasApproxDerivAt c (curveCDag B C t) t ∧ ¬ HasApproxLinearExpAt (curveCDag B C) t := by
      filter_upwards [hc_eq_ae, hdag_ae] with t ht_eq ⟨ht_diff, ht_nolin, _⟩
      exact ⟨HasApproxDerivAt.congr_ae_at ht_eq hc_eq_ae ht_diff, ht_nolin⟩
    refine ⟨hc_cont, ⟨curveCDag B C, measurable_curveCDag B C, hc_dag_ae⟩, ?_⟩
    intro a b S a₀ a₁ a₂ _hab hS_meas hS_sub hS_pos ha0 ha1 ha2 hrel
    exact poly2_nonrelation_of_no_approxLinExp hc_meas hc_dag_ae hS_meas hS_sub hS_pos
      ha0 ha1 ha2 hrel
  · intro a b S V J hab hS_meas hS_sub hS_pos hV_ana hJ_ana heq_S
    exact fixed_scale_linear_analytic_test hA hB hz_proj hreg hbr C hdag_ae
      hab hS_meas hS_sub hS_pos hV_ana hJ_ana heq_S

end SmallParameterStandardMap
