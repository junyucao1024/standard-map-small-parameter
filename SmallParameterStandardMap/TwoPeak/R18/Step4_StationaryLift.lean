module

public import SmallParameterStandardMap.TwoPeak.R18.Step4c_TieAndHeight
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

/-! # `R18` Step 4: Nonnegative-Speed Stationary `SL(2, ℝ)` Lift (`R04` L17–18, `R18` L31, L85–89) -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators Matrix

abbrev VecPath (X : Type*) := (ℤ → X) × (ℤ → ℝ × ℝ)
def shVec {X : Type*} (w : VecPath X) : VecPath X := (fun t => w.1 (t + 1), fun t => w.2 (t + 1))
def ngVec {X : Type*} (w : VecPath X) : VecPath X := (w.1, fun t => -w.2 t)

lemma measurable_shVec {X : Type*} [MeasurableSpace X] : Measurable (shVec (X := X)) :=
  (measurable_pi_iff.mpr fun t => (measurable_pi_apply (X := fun _ : ℤ => X) (t + 1)).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun t => (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) (t + 1)).comp measurable_snd)

lemma measurable_ngVec {X : Type*} [MeasurableSpace X] : Measurable (ngVec (X := X)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun t =>
    ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp measurable_snd).neg)

private lemma measurePreserving_bool_not :
    MeasurePreserving Bool.not ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool))
      ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  refine ⟨measurable_of_countable _, Measure.ext fun A _ => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (.of_discrete)]
  simp only [Measure.smul_apply, smul_eq_mul]; congr 1
  rw [Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]; congr 1
  exact Finset.card_bij (fun b _ => !b) (fun b hb => by simpa using hb)
    (fun _ _ _ _ h => by simpa using congr_arg Bool.not h)
    (fun b hb => ⟨!b, by simpa using hb, Bool.not_not b⟩)

namespace InvertibleSL2System
variable {X : Type*} [MeasurableSpace X] (S : InvertibleSL2System X)

def GoodVec : Set (VecPath X) :=
  {w | w.1 0 ∈ S.oseledetsSet ∧ (∀ t : ℤ, w.1 t = S.orb (w.1 0) t) ∧
    (∀ t : ℤ, sl2NormSq2 (w.2 t) = 1) ∧
    (0 < S.chi (w.1 0) → (w.2 0 = S.E_dir (w.1 0) ∨ w.2 0 = -S.E_dir (w.1 0))) ∧
    (∀ t : ℤ, sl2MatApp (S.M (w.1 t)) (w.2 t) = sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1))}

private lemma measurableSet_goodVec [MeasurableEq X] : MeasurableSet S.GoodVec := by
  have hm0 : Measurable fun w : VecPath X => w.1 0 := (measurable_pi_apply (X := fun _ : ℤ => X) 0).comp measurable_fst
  have he0 : Measurable fun w : VecPath X => w.2 0 := (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp measurable_snd
  have hP : MeasurableSet {x : X | 0 < S.chi x} := measurableSet_lt measurable_const S.measurable_chi
  have hm1 : MeasurableSet {w : VecPath X | w.1 0 ∈ S.oseledetsSet} := S.measurableSet_oseledetsSet.preimage hm0
  have hm2 : MeasurableSet {w : VecPath X | ∀ t : ℤ, w.1 t = S.orb (w.1 0) t} := by
    rw [show {w : VecPath X | ∀ t : ℤ, w.1 t = S.orb (w.1 0) t} = ⋂ t : ℤ, {w | w.1 t = S.orb (w.1 0) t} by ext; simp]
    exact MeasurableSet.iInter fun t => measurableSet_eq_fun
      ((measurable_pi_apply (X := fun _ : ℤ => X) t).comp measurable_fst) ((S.measurable_orb t).comp hm0)
  have hm3 : MeasurableSet {w : VecPath X | ∀ t : ℤ, sl2NormSq2 (w.2 t) = 1} := by
    rw [show {w : VecPath X | ∀ t : ℤ, sl2NormSq2 (w.2 t) = 1} = ⋂ t : ℤ, {w | sl2NormSq2 (w.2 t) = 1} by ext; simp]
    exact MeasurableSet.iInter fun t => measurableSet_eq_fun
      ((by unfold sl2NormSq2; fun_prop : Continuous sl2NormSq2).measurable.comp
        ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp measurable_snd)) measurable_const
  have hm4 : MeasurableSet {w : VecPath X |
      0 < S.chi (w.1 0) → (w.2 0 = S.E_dir (w.1 0) ∨ w.2 0 = -S.E_dir (w.1 0))} := by
    rw [show {w : VecPath X | 0 < S.chi (w.1 0) → (w.2 0 = S.E_dir (w.1 0) ∨ w.2 0 = -S.E_dir (w.1 0))} =
        ((fun w : VecPath X => w.1 0) ⁻¹' {x : X | 0 < S.chi x}ᶜ) ∪
        ({w | w.2 0 = S.E_dir (w.1 0)} ∪ {w | w.2 0 = -S.E_dir (w.1 0)}) by
      ext w; simp only [mem_union, mem_preimage, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]]
    exact (hP.compl.preimage hm0).union ((measurableSet_eq_fun he0 (S.measurable_E_dir.comp hm0)).union
      (measurableSet_eq_fun he0 (S.measurable_E_dir.comp hm0).neg))
  have hm5 : MeasurableSet {w : VecPath X | ∀ t : ℤ, sl2MatApp (S.M (w.1 t)) (w.2 t) =
      sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)} := by
    have : {w : VecPath X | ∀ t : ℤ, sl2MatApp (S.M (w.1 t)) (w.2 t) =
        sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)} =
        ⋂ t : ℤ, {w | sl2MatApp (S.M (w.1 t)) (w.2 t) =
          sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)} := by ext w; simp
    rw [this]
    have hM := S.measurable_M; rw [measurable_matrix_iff] at hM
    have hnorm : Measurable sl2Norm2 :=
      (by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable
    refine MeasurableSet.iInter fun t => ?_
    have hxt : Measurable fun w : VecPath X => w.1 t := (measurable_pi_apply (X := fun _ : ℤ => X) t).comp measurable_fst
    have het : Measurable fun w : VecPath X => w.2 t := (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp measurable_snd
    have het1 : Measurable fun w : VecPath X => w.2 (t + 1) := (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) (t + 1)).comp measurable_snd
    have happ : Measurable fun w : VecPath X => sl2MatApp (S.M (w.1 t)) (w.2 t) :=
      ((((hM 0 0).comp hxt).mul het.fst).add (((hM 0 1).comp hxt).mul het.snd)).prodMk
        ((((hM 1 0).comp hxt).mul het.fst).add (((hM 1 1).comp hxt).mul het.snd))
    exact measurableSet_eq_fun happ (((hnorm.comp happ).mul het1.fst).prodMk ((hnorm.comp happ).mul het1.snd))
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter hm5)))

/-- Equivariant `± E_dir` skew-product lift over `{x | 0 < S.chi x}`. -/
private lemma exists_pos_vec_lift [MeasurableEq X] :
    ∃ ν_pos : Measure (VecPath X),
      Measure.map (fun w : VecPath X => w.1 0) ν_pos = S.μ.restrict {x | 0 < S.chi x} ∧
      MeasurePreserving shVec ν_pos ν_pos ∧
      MeasurePreserving ngVec ν_pos ν_pos ∧
      ν_pos S.GoodVecᶜ = 0 := by
  classical
  let P_set : Set X := {x | 0 < S.chi x}
  have hP_meas : MeasurableSet P_set := measurableSet_lt measurable_const S.measurable_chi
  let μ_P : Measure X := S.μ.restrict P_set
  have hT_P : MeasurePreserving S.T μ_P μ_P := by
    refine ⟨S.measurable_T, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply S.measurable_T hA, Measure.restrict_apply (hA.preimage S.measurable_T),
      Measure.restrict_apply hA, ← S.hT.measure_preimage (hA.inter hP_meas).nullMeasurableSet]
    refine measure_congr (S.ae_oseledetsSet.mono fun x hx => ?_)
    simp only [mem_inter_iff, mem_preimage, P_set, mem_ofPred_eq, S.chi_T_of_oseledetsSet hx]
  let μ_bool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
  have : IsProbabilityMeasure μ_bool := isProb_unif_bool
  let sameSign (x : X) : Bool :=
    decide (0 ≤ sl2Inner2 (S.E_dir (S.T x)) (sl2UnitStep (S.M_clean x) (S.E_dir x)))
  have hsameSign_meas : Measurable sameSign := by
    have hu := measurable_sl2UnitStep_comp S.measurable_M_clean S.measurable_E_dir
    have hET := S.measurable_E_dir.comp S.measurable_T
    have heq : sameSign = fun x =>
        if 0 ≤ sl2Inner2 (S.E_dir (S.T x)) (sl2UnitStep (S.M_clean x) (S.E_dir x)) then true else false := by
      funext x; dsimp only [sameSign]
      by_cases h : 0 ≤ sl2Inner2 (S.E_dir (S.T x)) (sl2UnitStep (S.M_clean x) (S.E_dir x)) <;> simp [h]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const ((hET.fst.mul hu.fst).add (hET.snd.mul hu.snd)))
      measurable_const measurable_const
  let skewT (p : Bool × X) : Bool × X := (if sameSign p.2 then p.1 else !p.1, S.T p.2)
  have hskewT_meas : Measurable skewT :=
    (Measurable.ite (measurableSet_eq_fun (hsameSign_meas.comp measurable_snd) measurable_const)
      measurable_fst ((measurable_of_countable Bool.not).comp measurable_fst)).prodMk
      (S.measurable_T.comp measurable_snd)
  have hskewT_mp : MeasurePreserving skewT (μ_bool.prod μ_P) (μ_bool.prod μ_P) := by
    refine ⟨hskewT_meas, ?_⟩
    symm; refine Measure.prod_eq fun A B hA hB => ?_
    rw [Measure.map_apply hskewT_meas (hA.prod hB),
      Measure.prod_apply_symm ((hA.prod hB).preimage hskewT_meas)]
    have hslice : ∀ x : X, μ_bool ((fun b : Bool => (b, x)) ⁻¹' (skewT ⁻¹' (A ×ˢ B))) =
        (S.T ⁻¹' B).indicator (fun _ => μ_bool A) x := fun x => by
      by_cases hxB : S.T x ∈ B
      · rw [Set.indicator_of_mem (show x ∈ S.T ⁻¹' B from hxB)]
        by_cases hs : sameSign x
        · rw [show (fun b : Bool => (b, x)) ⁻¹' (skewT ⁻¹' (A ×ˢ B)) = A by ext b; simp [skewT, hs, hxB]]
        · rw [show (fun b : Bool => (b, x)) ⁻¹' (skewT ⁻¹' (A ×ˢ B)) = Bool.not ⁻¹' A by
              ext b; simp [skewT, hs, hxB],
            ← Measure.map_apply (measurable_of_countable _) (.of_discrete),
            measurePreserving_bool_not.map_eq]
      · rw [Set.indicator_of_notMem (show x ∉ S.T ⁻¹' B from hxB),
          show (fun b : Bool => (b, x)) ⁻¹' (skewT ⁻¹' (A ×ˢ B)) = ∅ by ext b; simp [skewT, hxB],
          measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator_const (hB.preimage S.measurable_T),
      ← Measure.map_apply S.measurable_T hB, hT_P.map_eq]
  let signedE (b : Bool) (x : X) : ℝ × ℝ := if b then S.E_dir x else -S.E_dir x
  have hsignedE_unit : ∀ b x, sl2NormSq2 (signedE b x) = 1 := fun b x => by
    cases b <;> dsimp only [signedE]
    · dsimp only [sl2NormSq2, Prod.fst_neg, Prod.snd_neg]; simpa [sl2NormSq2] using S.normSq2_E_dir x
    · exact S.normSq2_E_dir x
  let posLiftMap (p : Bool × X) : VecPath X :=
    (fun t => S.orb p.2 t, fun t => S.twoSidedUnitChain p.2 0 (signedE p.1 p.2) t)
  have hposLift_meas : Measurable posLiftMap :=
    (measurable_pi_iff.mpr fun t => (S.measurable_orb t).comp measurable_snd).prodMk
      (measurable_pi_iff.mpr fun t A hA => by
        have hpre : (fun p : Bool × X => S.twoSidedUnitChain p.2 0 (signedE p.1 p.2) t) ⁻¹' A =
            ({p : Bool × X | p.1 = true} ∩
              (Prod.snd ⁻¹' ((fun x => S.twoSidedUnitChain x 0 (S.E_dir x) t) ⁻¹' A))) ∪
            ({p : Bool × X | p.1 = false} ∩
              (Prod.snd ⁻¹' ((fun x => S.twoSidedUnitChain x 0 (-S.E_dir x) t) ⁻¹' A))) := by
          ext ⟨b, x⟩; cases b <;> simp [signedE]
        rw [hpre]
        exact ((measurableSet_eq_fun measurable_fst measurable_const).inter
            ((hA.preimage (S.measurable_twoSidedUnitChain 0 S.measurable_E_dir t)).preimage measurable_snd)).union
          ((measurableSet_eq_fun measurable_fst measurable_const).inter
            ((hA.preimage (S.measurable_twoSidedUnitChain 0 S.measurable_E_dir.neg t)).preimage measurable_snd)))
  let ν_pos : Measure (VecPath X) := Measure.map posLiftMap (μ_bool.prod μ_P)
  have hm0_vec : Measurable fun w : VecPath X => w.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => X) 0).comp measurable_fst
  have haeP_prod : ∀ᵐ p : Bool × X ∂(μ_bool.prod μ_P), p.2 ∈ S.oseledetsSet ∧ 0 < S.chi p.2 :=
    (measurePreserving_snd (μ := μ_bool) (ν := μ_P)).quasiMeasurePreserving.tendsto_ae.eventually
      ((ae_restrict_of_ae S.ae_oseledetsSet).and (ae_restrict_mem hP_meas))
  refine ⟨ν_pos, ?_, ⟨measurable_shVec, ?_⟩, ⟨measurable_ngVec, ?_⟩, ?_⟩
  · dsimp only [ν_pos]
    rw [Measure.map_map hm0_vec hposLift_meas,
      show ((fun w : VecPath X => w.1 0) ∘ posLiftMap) = Prod.snd from rfl]
    change (μ_bool.prod μ_P).snd = μ_P; exact Measure.snd_prod
  · dsimp only [ν_pos]
    rw [Measure.map_map measurable_shVec hposLift_meas]
    nth_rw 2 [← hskewT_mp.map_eq]
    rw [Measure.map_map hposLift_meas hskewT_meas]
    refine Measure.map_congr ?_
    filter_upwards [haeP_prod] with ⟨b, x⟩ ⟨hx_os, hχ⟩
    have hxG : x ∈ S.G₀ := S.oseledetsSet_subset_G₀ hx_os
    have hMc : S.M_clean x = S.M x := by dsimp only [M_clean]; split_ifs; rfl
    dsimp only [Function.comp_apply, shVec, posLiftMap, skewT]
    congr 1
    · funext t; exact (S.orb_T hxG t).symm
    · have hcol : sl2Det2 (S.E_dir (S.T x)) (sl2UnitStep (S.M_clean x) (S.E_dir x)) = 0 := by
        have hsp := (S.pos_chi_splitting hx_os hχ).2.2.1; rw [← hMc] at hsp
        have hsc : sl2Det2 (S.E_dir (S.T x)) (sl2UnitStep (S.M_clean x) (S.E_dir x)) =
            (sl2Norm2 (sl2MatApp (S.M_clean x) (S.E_dir x)))⁻¹ *
              sl2Det2 (S.E_dir (S.T x)) (sl2MatApp (S.M_clean x) (S.E_dir x)) := by
          dsimp only [sl2UnitStep, sl2Det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hsc, hsp, mul_zero]
      obtain ⟨hw_eq, hw_abs⟩ := collinear_unit_eq (S.normSq2_E_dir (S.T x)) hcol
      have hw_norm1 : sl2Norm2 (sl2UnitStep (S.M_clean x) (S.E_dir x)) = 1 := by
        simp [sl2Norm2, sl2NormSq2_unitStep (S.det_sq_M_clean x) (S.normSq2_E_dir x)]
      rw [hw_norm1] at hw_abs
      have hstep_E : sl2UnitStep (S.M_clean x) (signedE b x) =
          signedE (if sameSign x then b else !b) (S.T x) := by
        have hbase : sl2UnitStep (S.M_clean x) (S.E_dir x) =
            if sameSign x then S.E_dir (S.T x) else -S.E_dir (S.T x) := by
          dsimp only [sameSign]
          by_cases hnn : 0 ≤ sl2Inner2 (S.E_dir (S.T x)) (sl2UnitStep (S.M_clean x) (S.E_dir x))
          · simp only [hnn, decide_true, ↓reduceIte]
            rw [abs_of_nonneg hnn] at hw_abs; rw [hw_eq, hw_abs, one_smul]
          · simp only [hnn, decide_false, Bool.false_eq_true, ↓reduceIte]
            push Not at hnn; rw [abs_of_neg hnn] at hw_abs
            have : sl2Inner2 (S.E_dir (S.T x)) (sl2UnitStep (S.M_clean x) (S.E_dir x)) = -1 := by linarith
            rw [hw_eq, this, neg_one_smul]
        cases b <;> by_cases hs : sameSign x <;> simp [signedE, hs, hbase, sl2UnitStep_neg]
      funext t
      exact twoSided_unit_chain_unique (A := fun s => S.M_clean (S.orb (S.T x) s))
        (fun _ => S.det_sq_M_clean _)
        (fun s => S.normSq2_twoSidedUnitChain x 0 (hsignedE_unit b x) (s + 1))
        (fun s => S.normSq2_twoSidedUnitChain _ 0 (hsignedE_unit _ _) s)
        (fun s => by rw [S.orb_T hxG s]; exact S.twoSidedUnitChain_step x 0 (hsignedE_unit b x) (s + 1))
        (fun s => S.twoSidedUnitChain_step _ 0 (hsignedE_unit _ _) s)
        (by
          rw [zero_add, show (1 : ℤ) = 0 + 1 by ring,
            S.twoSidedUnitChain_step x 0 (hsignedE_unit b x) 0]
          have h0u : ∀ (y : X) (v : ℝ × ℝ), S.twoSidedUnitChain y 0 v 0 = v := fun _ _ => rfl
          rw [h0u, h0u, orb_zero, hstep_E])
        t
  · let fl (p : Bool × X) : Bool × X := (!p.1, p.2)
    have hfl_mp : MeasurePreserving fl (μ_bool.prod μ_P) (μ_bool.prod μ_P) :=
      measurePreserving_bool_not.prod (MeasurePreserving.id μ_P)
    have hcomm : ngVec ∘ posLiftMap = posLiftMap ∘ fl := by
      funext ⟨b, x⟩; dsimp only [Function.comp_apply, ngVec, posLiftMap, fl]
      congr 1; funext t
      have hse : signedE (!b) x = -signedE b x := by cases b <;> simp [signedE]
      rw [hse, S.twoSidedUnitChain_neg]
    dsimp only [ν_pos]
    rw [Measure.map_map measurable_ngVec hposLift_meas, hcomm,
      ← Measure.map_map hposLift_meas hfl_mp.measurable, hfl_mp.map_eq]
  · rw [Measure.map_apply hposLift_meas S.measurableSet_goodVec.compl]
    refine ae_iff.mp (haeP_prod.mono fun ⟨b, x⟩ ⟨hx_os, _⟩ => ?_)
    dsimp only [GoodVec, mem_ofPred_eq, posLiftMap]
    refine ⟨hx_os, fun _ => rfl,
      fun t => S.normSq2_twoSidedUnitChain x 0 (hsignedE_unit b x) t,
      fun _ => by
        have h0u : ∀ v : ℝ × ℝ, S.twoSidedUnitChain x 0 v 0 = v := fun _ => rfl
        rw [h0u]; cases b <;> simp [signedE], fun t => ?_⟩
    have hzt : S.orb x t ∈ S.G₀ := S.oseledetsSet_subset_G₀ (S.orb_mem_oseledetsSet hx_os t)
    have hMc : S.M_clean (S.orb x t) = S.M (S.orb x t) := by dsimp only [M_clean]; split_ifs; rfl
    rw [← hMc, S.twoSidedUnitChain_step x 0 (hsignedE_unit b x) t]
    exact sl2MatApp_eq_norm_smul_unitStep (S.det_sq_M_clean _)
      (S.normSq2_twoSidedUnitChain x 0 (hsignedE_unit b x) t)

/-- Deterministic transport and forward/backward asymptotic speed deduction on `GoodVec`. -/
private lemma lift_rates_of_goodVec {ω : LiftState X} (hg : (ω.1, ω.2.1) ∈ S.GoodVec) :
    ω.1 0 ∈ S.oseledetsSet ∧
    (∀ t : ℤ, ω.1 t = S.orb (ω.1 0) t) ∧
    (∀ t : ℤ, sl2NormSq2 (ω.2.1 t) = 1) ∧
    (0 < S.chi (ω.1 0) → (ω.2.1 0 = S.E_dir (ω.1 0) ∨ ω.2.1 0 = -S.E_dir (ω.1 0))) ∧
    (∀ t : ℤ, sl2MatApp (S.M (ω.1 t)) (ω.2.1 t) =
      Real.exp (S.liftH ω (t + 1) - S.liftH ω t) • ω.2.1 (t + 1)) ∧
    Tendsto (fun n : ℕ => S.liftH ω (n : ℤ) / (n : ℝ)) atTop (𝓝 (S.chi (ω.1 0))) ∧
    Tendsto (fun n : ℕ => S.liftH ω (-(n : ℤ)) / (-(n : ℝ))) atTop (𝓝 (S.chi (ω.1 0))) := by
  obtain ⟨h0_os, horb, hunit, hE0, hstep⟩ := hg
  dsimp only at h0_os horb hunit hE0 hstep
  have hexp_step : ∀ t : ℤ,
      sl2Norm2 (sl2MatApp (S.M (ω.1 t)) (ω.2.1 t)) = Real.exp (S.liftH ω (t + 1) - S.liftH ω t) := fun t => by
    have hzt : ω.1 t ∈ S.G₀ := by
      rw [horb t]; exact S.oseledetsSet_subset_G₀ (S.orb_mem_oseledetsSet h0_os t)
    have hMc : S.M_clean (ω.1 t) = S.M (ω.1 t) := by dsimp only [M_clean]; split_ifs; rfl
    have hpos : 0 < sl2Norm2 (sl2MatApp (S.M_clean (ω.1 t)) (ω.2.1 t)) :=
      lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
        (sl2OpNorm_ge_one_of_det_sq_one (S.det_sq_M_clean _))))
        (sl2Norm2_matApp_ge_inv_of_unit (S.det_sq_M_clean _) (hunit t))
    rw [S.liftH_step, liftStepLog, unitizeFallback_of_unit (hunit t), Real.exp_log hpos, hMc]
  have hfwd_coc : ∀ n : ℕ,
      sl2MatApp (cocycleFwd S.T S.M (ω.1 0) n) (ω.2.1 0) =
        Real.exp (S.liftH ω (n : ℤ)) • ω.2.1 (n : ℤ) := fun n => by
    induction n with
    | zero => simp [cocycleFwd, liftH_zero, sl2MatApp_one]
    | succ k ih =>
      rw [cocycleFwd, sl2MatApp_mul, ih, sl2MatApp_smul]
      have horb_k : S.T^[k] (ω.1 0) = ω.1 (k : ℤ) := by rw [horb (k : ℤ)]; rfl
      rw [horb_k, hstep (k : ℤ), hexp_step (k : ℤ), smul_smul, ← Real.exp_add]
      push_cast; rw [add_sub_cancel]
  have hbwd_coc : ∀ n : ℕ,
      sl2MatApp (cocycleFwd S.T_inv S.M_bwd (ω.1 0) n) (ω.2.1 0) =
        Real.exp (S.liftH ω (-(n : ℤ))) • ω.2.1 (-(n : ℤ)) := fun n => by
    induction n with
    | zero => simp [cocycleFwd, liftH_zero, sl2MatApp_one]
    | succ k ih =>
      rw [cocycleFwd, sl2MatApp_mul, ih, sl2MatApp_smul]
      have hneg_succ : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
      have horb_neg : S.T_inv (S.T_inv^[k] (ω.1 0)) = ω.1 (-((k + 1 : ℕ) : ℤ)) := by
        rw [horb (-((k + 1 : ℕ) : ℤ)), hneg_succ]
        exact (Function.iterate_succ_apply' S.T_inv k (ω.1 0)).symm
      have hMc : S.M_clean (ω.1 (-((k + 1 : ℕ) : ℤ))) = S.M (ω.1 (-((k + 1 : ℕ) : ℤ))) := by
        have : ω.1 (-((k + 1 : ℕ) : ℤ)) ∈ S.G₀ := by
          rw [horb]; exact S.oseledetsSet_subset_G₀ (S.orb_mem_oseledetsSet h0_os _)
        dsimp only [M_clean]; split_ifs; rfl
      have hst := hstep (-((k + 1 : ℕ) : ℤ))
      rw [hexp_step, show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega] at hst
      have happ_inv := congr_arg (sl2MatApp (S.M_bwd (S.T_inv^[k] (ω.1 0)))) hst
      dsimp only [M_bwd] at happ_inv
      rw [horb_neg, hMc, sl2MatApp_detInv_cancel
        (by rw [← hMc]; exact S.det_sq_M_clean _), sl2MatApp_smul] at happ_inv
      have hsolve : sl2MatApp (S.M_bwd (S.T_inv^[k] (ω.1 0))) (ω.2.1 (-(k : ℤ))) =
          Real.exp (-(S.liftH ω (-(k : ℤ)) - S.liftH ω (-((k + 1 : ℕ) : ℤ)))) •
            ω.2.1 (-((k + 1 : ℕ) : ℤ)) := by
        dsimp only [M_bwd]; rw [horb_neg, hMc, happ_inv, smul_smul, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_smul]
      rw [hsolve, smul_smul, ← Real.exp_add]; congr 2; ring
  have hHfwd_eq : ∀ n : ℕ, S.liftH ω (n : ℤ) =
      Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M (ω.1 0) n) (ω.2.1 0))) := fun n => by
    rw [hfwd_coc n, sl2Norm2_smul, abs_of_pos (Real.exp_pos _),
      show sl2Norm2 (ω.2.1 (n : ℤ)) = 1 by simp [sl2Norm2, hunit (n : ℤ)], mul_one, Real.log_exp]
  have hHbwd_eq : ∀ n : ℕ, S.liftH ω (-(n : ℤ)) =
      Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd (ω.1 0) n) (ω.2.1 0))) := fun n => by
    rw [hbwd_coc n, sl2Norm2_smul, abs_of_pos (Real.exp_pos _),
      show sl2Norm2 (ω.2.1 (-(n : ℤ))) = 1 by simp [sl2Norm2, hunit (-(n : ℤ))], mul_one, Real.log_exp]
  refine ⟨h0_os, horb, hunit, hE0, fun t => by rw [← hexp_step t]; exact hstep t, ?_, ?_⟩
  · rcases eq_or_lt_of_le (S.chi_nonneg (ω.1 0)) with hχ0 | hχpos
    · have h0eq : S.chi (ω.1 0) = 0 := hχ0.symm
      rw [h0eq]; simp_rw [hHfwd_eq]
      exact (S.zero_chi_unit_rates h0_os h0eq (hunit 0)).1
    · simp_rw [hHfwd_eq]
      rcases hE0 hχpos with he | he
      · rw [he]; exact (S.pos_chi_splitting h0_os hχpos).2.2.2.2.1
      · have hnm : ∀ n, sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M (ω.1 0) n) (ω.2.1 0)) =
            sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M (ω.1 0) n) (S.E_dir (ω.1 0))) := fun n => by
          let v := sl2MatApp (cocycleFwd S.T S.M (ω.1 0) n) (S.E_dir (ω.1 0))
          rw [he, sl2MatApp_neg, show -v = (-1 : ℝ) • v by simp,
            sl2Norm2_smul, abs_neg, abs_one, one_mul]
        simp_rw [hnm]; exact (S.pos_chi_splitting h0_os hχpos).2.2.2.2.1
  · have hneg_div : ∀ n : ℕ, S.liftH ω (-(n : ℤ)) / (-(n : ℝ)) =
        -(S.liftH ω (-(n : ℤ)) / (n : ℝ)) := fun n => div_neg _
    simp_rw [hneg_div, hHbwd_eq]
    rcases eq_or_lt_of_le (S.chi_nonneg (ω.1 0)) with hχ0 | hχpos
    · have h0eq : S.chi (ω.1 0) = 0 := hχ0.symm
      simpa only [h0eq, neg_zero] using (S.zero_chi_unit_rates h0_os h0eq (hunit 0)).2.neg
    · rw [← neg_neg (S.chi (ω.1 0))]
      refine Tendsto.neg ?_
      rcases hE0 hχpos with he | he
      · rw [he]; exact (S.pos_chi_splitting h0_os hχpos).2.2.2.2.2.1
      · have hnm : ∀ n, sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd (ω.1 0) n) (ω.2.1 0)) =
            sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd (ω.1 0) n) (S.E_dir (ω.1 0))) := fun n => by
          let v := sl2MatApp (cocycleFwd S.T_inv S.M_bwd (ω.1 0) n) (S.E_dir (ω.1 0))
          rw [he, sl2MatApp_neg, show -v = (-1 : ℝ) • v by simp,
            sl2Norm2_smul, abs_neg, abs_one, one_mul]
        simp_rw [hnm]; exact (S.pos_chi_splitting h0_os hχpos).2.2.2.2.2.1

/-- Nonnegative-speed stationary, antipodally symmetric `SL(2, ℝ)` lift with independent `(0, 1)`
tie marks (`R04` L17–18, `R18` L31, L85–89). -/
theorem exists_nonneg_stationary_lift [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [Nonempty X] [BorelSpace X] [IsProbabilityMeasure S.μ] :
    ∃ ν : Measure (LiftState X),
      IsProbabilityMeasure ν ∧
      Measure.map (fun ω => ω.1 0) ν = S.μ ∧
      MeasurePreserving liftShift ν ν ∧
      MeasurePreserving liftNeg ν ν ∧
      Measure.map (fun ω : LiftState X => ((ω.1, ω.2.1), ω.2.2)) ν =
        (Measure.map (fun ω : LiftState X => (ω.1, ω.2.1)) ν).prod tiePathMeasure ∧
      (∀ᵐ ω ∂ν,
        ((∀ t : ℤ, ω.2.2 t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective ω.2.2) ∧
        ω.1 0 ∈ S.oseledetsSet ∧
        (∀ t : ℤ, ω.1 t = S.orb (ω.1 0) t) ∧
        (∀ t : ℤ, sl2NormSq2 (ω.2.1 t) = 1) ∧
        (0 < S.chi (ω.1 0) → (ω.2.1 0 = S.E_dir (ω.1 0) ∨ ω.2.1 0 = -S.E_dir (ω.1 0))) ∧
        (∀ t : ℤ, sl2MatApp (S.M (ω.1 t)) (ω.2.1 t) =
          Real.exp (S.liftH ω (t + 1) - S.liftH ω t) • ω.2.1 (t + 1)) ∧
        Tendsto (fun n : ℕ => S.liftH ω (n : ℤ) / (n : ℝ)) atTop (𝓝 (S.chi (ω.1 0))) ∧
        Tendsto (fun n : ℕ => S.liftH ω (-(n : ℤ)) / (-(n : ℝ))) atTop (𝓝 (S.chi (ω.1 0)))) ∧
      Integrable (fun ω => S.liftH ω 1) ν ∧
      Integrable (fun ω => S.chi (ω.1 0)) ν ∧
      (∀ (ψ : LiftState X → ℝ), Measurable ψ → (∃ B : ℝ, ∀ ω, |ψ ω| ≤ B) →
        ψ ∘ liftShift =ᵐ[ν] ψ →
        ∫ ω, ψ ω * S.liftH ω 1 ∂ν = ∫ ω, ψ ω * S.chi (ω.1 0) ∂ν) := by
  classical
  have : IsProbabilityMeasure tiePathMeasure := by unfold tiePathMeasure; infer_instance
  have hm0_vec : Measurable fun w : VecPath X => w.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => X) 0).comp measurable_fst
  let P_set : Set X := {x | 0 < S.chi x}
  let Z_set : Set X := {x | S.chi x = 0}
  have hP_meas : MeasurableSet P_set := measurableSet_lt measurable_const S.measurable_chi
  have hZ_meas : MeasurableSet Z_set := measurableSet_eq_fun S.measurable_chi measurable_const
  have hZP_disj : Disjoint Z_set P_set := Set.disjoint_left.mpr fun _ h1 h2 => by
    change S.chi _ = 0 at h1; change 0 < S.chi _ at h2; linarith
  have hZP_univ : Z_set ∪ P_set = Set.univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, Z_set, P_set, mem_ofPred_eq]
    exact (eq_or_lt_of_le (S.chi_nonneg x)).imp Eq.symm id
  obtain ⟨ν_pos, hpos_marg, hpos_shift, hpos_neg, hpos_good⟩ := S.exists_pos_vec_lift
  have hex_zero : ∃ ν_zero : Measure (VecPath X),
      Measure.map (fun w : VecPath X => w.1 0) ν_zero = S.μ.restrict Z_set ∧
      MeasurePreserving shVec ν_zero ν_zero ∧
      MeasurePreserving ngVec ν_zero ν_zero ∧
      ν_zero S.GoodVecᶜ = 0 := by
    by_cases hZ0 : S.μ Z_set = 0
    · refine ⟨0, ?_, ⟨measurable_shVec, Measure.map_zero _⟩, ⟨measurable_ngVec, Measure.map_zero _⟩, by simp⟩
      rw [Measure.map_zero, Measure.restrict_eq_zero.mpr hZ0]
    · set cZ := S.μ Z_set
      have hcZ_top : cZ ≠ ⊤ := measure_ne_top S.μ Z_set
      let μ₀ : Measure X := cZ⁻¹ • S.μ.restrict Z_set
      have hμ₀_prob : IsProbabilityMeasure μ₀ :=
        ⟨by simp [μ₀, cZ, ENNReal.inv_mul_cancel hZ0 hcZ_top]⟩
      have hT₀ : MeasurePreserving S.T μ₀ μ₀ := by
        refine ⟨S.measurable_T, Measure.ext fun A hA => ?_⟩
        rw [Measure.map_apply S.measurable_T hA]
        simp only [μ₀, Measure.smul_apply, smul_eq_mul]; congr 1
        rw [Measure.restrict_apply (hA.preimage S.measurable_T), Measure.restrict_apply hA,
          ← S.hT.measure_preimage (hA.inter hZ_meas).nullMeasurableSet]
        refine measure_congr (S.ae_oseledetsSet.mono fun x hx => ?_)
        simp only [mem_inter_iff, mem_preimage, Z_set, mem_ofPred_eq, S.chi_T_of_oseledetsSet hx]
      have hG₀ : ∀ᵐ x ∂μ₀, x ∈ S.oseledetsSet := by
        change μ₀ S.oseledetsSetᶜ = 0
        simp only [μ₀, Measure.smul_apply, smul_eq_mul, mul_eq_zero]; right
        rw [Measure.restrict_apply S.measurableSet_oseledetsSet.compl]
        exact measure_mono_null Set.inter_subset_left (ae_iff.mp S.ae_oseledetsSet)
      obtain ⟨ν₀, hν₀_prob, hν₀_marg, hν₀_sh, hν₀_ng, hν₀_ae⟩ :=
        S.exists_stationary_unit_lift μ₀ hT₀ hG₀
      refine ⟨cZ • ν₀, ?_,
        ⟨measurable_shVec, by rw [Measure.map_smul]; exact congr_arg (cZ • ·) hν₀_sh.map_eq; exact measurable_shVec.aemeasurable⟩,
        ⟨measurable_ngVec, by rw [Measure.map_smul]; exact congr_arg (cZ • ·) hν₀_ng.map_eq; exact measurable_ngVec.aemeasurable⟩, ?_⟩
      · rw [Measure.map_smul]
        · rw [hν₀_marg]; dsimp only [μ₀]; rw [smul_smul, ENNReal.mul_inv_cancel hZ0 hcZ_top, one_smul]
        · exact hm0_vec.aemeasurable
      · simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero]; right
        have haeZ : ∀ᵐ w ∂ν₀, S.chi (w.1 0) = 0 := by
          have hz_null : μ₀ Z_setᶜ = 0 := by simp [μ₀, Measure.restrict_apply hZ_meas.compl]
          rw [← hν₀_marg, Measure.map_apply hm0_vec hZ_meas.compl] at hz_null
          exact ae_iff.mpr hz_null
        refine ae_iff.mp ((hν₀_ae.and haeZ).mono fun w ⟨⟨h1, h2, h3, h4⟩, hχ0⟩ => ?_)
        dsimp only [GoodVec, mem_ofPred_eq]
        exact ⟨h1, h2, h3, fun hpos => absurd hpos (by linarith), h4⟩
  obtain ⟨ν_zero, hzero_marg, hzero_sh, hzero_ng, hzero_good⟩ := hex_zero
  let ν_vec : Measure (VecPath X) := ν_zero + ν_pos
  have hvec_marg : Measure.map (fun w : VecPath X => w.1 0) ν_vec = S.μ := by
    rw [Measure.map_add _ _ hm0_vec, hzero_marg, hpos_marg,
      ← Measure.restrict_union hZP_disj hP_meas, hZP_univ, Measure.restrict_univ]
  have hvec_prob : IsProbabilityMeasure ν_vec := ⟨by
    have h := congr_arg (fun m : Measure X => m Set.univ) hvec_marg
    rw [Measure.map_apply hm0_vec .univ, Set.preimage_univ, measure_univ (μ := S.μ)] at h; exact h⟩
  have hvec_sh : MeasurePreserving shVec ν_vec ν_vec :=
    ⟨measurable_shVec, by rw [Measure.map_add _ _ measurable_shVec, hzero_sh.map_eq, hpos_shift.map_eq]⟩
  have hvec_ng : MeasurePreserving ngVec ν_vec ν_vec :=
    ⟨measurable_ngVec, by rw [Measure.map_add _ _ measurable_ngVec, hzero_ng.map_eq, hpos_neg.map_eq]⟩
  have hvec_good : ∀ᵐ w ∂ν_vec, w ∈ S.GoodVec := by
    change ν_vec S.GoodVecᶜ = 0; rw [Measure.add_apply, hzero_good, hpos_good, add_zero]
  let unassoc (p : VecPath X × (ℤ → ℝ)) : LiftState X := (p.1.1, p.1.2, p.2)
  let assoc (ω : LiftState X) : VecPath X × (ℤ → ℝ) := ((ω.1, ω.2.1), ω.2.2)
  have hunassoc_meas : Measurable unassoc :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hassoc_meas : Measurable assoc :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  let ν : Measure (LiftState X) := Measure.map unassoc (ν_vec.prod tiePathMeasure)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hunassoc_meas .univ, Set.preimage_univ, measure_univ]⟩
  have hfst_prod : Measure.map Prod.fst (ν_vec.prod tiePathMeasure) = ν_vec := by
    change (ν_vec.prod tiePathMeasure).fst = ν_vec; exact Measure.fst_prod
  have hm0 : Measurable fun ω : LiftState X => ω.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => X) 0).comp measurable_fst
  have hν_marg : Measure.map (fun ω : LiftState X => ω.1 0) ν = S.μ := by
    dsimp only [ν]; rw [Measure.map_map hm0 hunassoc_meas,
      show ((fun ω : LiftState X => ω.1 0) ∘ unassoc) = ((fun w : VecPath X => w.1 0) ∘ Prod.fst) from rfl,
      ← Measure.map_map hm0_vec measurable_fst, hfst_prod, hvec_marg]
  have hν_sh : MeasurePreserving liftShift ν ν := by
    let shProd := Prod.map (shVec (X := X)) (fun (r : ℤ → ℝ) (t : ℤ) => r (t + 1))
    have hsp_mp := hvec_sh.prod measurePreserving_shift_tiePathMeasure
    refine ⟨measurable_liftShift, ?_⟩; dsimp only [ν]
    rw [Measure.map_map measurable_liftShift hunassoc_meas, show liftShift ∘ unassoc = unassoc ∘ shProd from rfl,
      ← Measure.map_map hunassoc_meas hsp_mp.measurable, hsp_mp.map_eq]
  have hν_ng : MeasurePreserving liftNeg ν ν := by
    let ngProd := Prod.map (ngVec (X := X)) (id : (ℤ → ℝ) → (ℤ → ℝ))
    have hnp_mp := hvec_ng.prod (MeasurePreserving.id tiePathMeasure)
    refine ⟨measurable_liftNeg, ?_⟩; dsimp only [ν]
    rw [Measure.map_map measurable_liftNeg hunassoc_meas, show liftNeg ∘ unassoc = unassoc ∘ ngProd from rfl,
      ← Measure.map_map hunassoc_meas hnp_mp.measurable, hnp_mp.map_eq]
  have hν_indep : Measure.map assoc ν =
      (Measure.map (fun ω : LiftState X => (ω.1, ω.2.1)) ν).prod tiePathMeasure := by
    have hfst_m : Measurable fun ω : LiftState X => (ω.1, ω.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    dsimp only [ν]; rw [Measure.map_map hassoc_meas hunassoc_meas, show assoc ∘ unassoc = id from rfl,
      Measure.map_id, Measure.map_map hfst_m hunassoc_meas,
      show ((fun ω : LiftState X => (ω.1, ω.2.1)) ∘ unassoc) = Prod.fst from rfl, hfst_prod]
  have hae_prod : ∀ᵐ p ∂(ν_vec.prod tiePathMeasure),
      p.1 ∈ S.GoodVec ∧ ((∀ t : ℤ, p.2 t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective p.2) :=
    ((measurePreserving_fst (μ := ν_vec) (ν := tiePathMeasure)).quasiMeasurePreserving.tendsto_ae.eventually
      hvec_good).and
    ((measurePreserving_snd (μ := ν_vec) (ν := tiePathMeasure)).quasiMeasurePreserving.tendsto_ae.eventually
      ae_tiePathMeasure_mem_and_injective)
  have hae_ν_raw : ∀ᵐ ω ∂ν,
      (ω.1, ω.2.1) ∈ S.GoodVec ∧ ((∀ t : ℤ, ω.2.2 t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective ω.2.2) := by
    have hm_tie1 : MeasurableSet {r : ℤ → ℝ | ∀ t : ℤ, r t ∈ Ioo (0 : ℝ) 1} := by
      have : {r : ℤ → ℝ | ∀ t : ℤ, r t ∈ Ioo (0 : ℝ) 1} = ⋂ t : ℤ, {r | r t ∈ Ioo (0 : ℝ) 1} := by
        ext r; simp
      rw [this]; exact MeasurableSet.iInter fun t =>
        measurableSet_Ioo.preimage (measurable_pi_apply (X := fun _ : ℤ => ℝ) t)
    have hm_tie2 : MeasurableSet {r : ℤ → ℝ | Function.Injective r} := by
      have : {r : ℤ → ℝ | Function.Injective r} = ⋂ p : ℤ × ℤ, ({r | p.1 = p.2} ∪ {r | r p.1 ≠ r p.2}) := by
        ext r; simp only [mem_iInter, mem_union, mem_ofPred_eq, Function.Injective]
        exact ⟨fun h ⟨a, b⟩ => by by_cases he : r a = r b; exact Or.inl (h he); exact Or.inr he,
          fun h a b he => (h (a, b)).resolve_right (not_not.mpr he)⟩
      rw [this]; exact MeasurableSet.iInter fun ⟨t₁, t₂⟩ =>
        (by by_cases h : t₁ = t₂ <;> simp [h] : MeasurableSet {r : ℤ → ℝ | t₁ = t₂}).union
          (measurableSet_eq_fun (measurable_pi_apply (X := fun _ : ℤ => ℝ) t₁)
            (measurable_pi_apply (X := fun _ : ℤ => ℝ) t₂)).compl
    exact (ae_map_iff hunassoc_meas.aemeasurable
      ((S.measurableSet_goodVec.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
        ((hm_tie1.inter hm_tie2).preimage (measurable_snd.comp measurable_snd)))).mpr hae_prod
  have hae_full : ∀ᵐ ω ∂ν,
      ((∀ t : ℤ, ω.2.2 t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective ω.2.2) ∧
      ω.1 0 ∈ S.oseledetsSet ∧ (∀ t : ℤ, ω.1 t = S.orb (ω.1 0) t) ∧
      (∀ t : ℤ, sl2NormSq2 (ω.2.1 t) = 1) ∧
      (0 < S.chi (ω.1 0) → (ω.2.1 0 = S.E_dir (ω.1 0) ∨ ω.2.1 0 = -S.E_dir (ω.1 0))) ∧
      (∀ t : ℤ, sl2MatApp (S.M (ω.1 t)) (ω.2.1 t) =
        Real.exp (S.liftH ω (t + 1) - S.liftH ω t) • ω.2.1 (t + 1)) ∧
      Tendsto (fun n : ℕ => S.liftH ω (n : ℤ) / (n : ℝ)) atTop (𝓝 (S.chi (ω.1 0))) ∧
      Tendsto (fun n : ℕ => S.liftH ω (-(n : ℤ)) / (-(n : ℝ))) atTop (𝓝 (S.chi (ω.1 0))) :=
    hae_ν_raw.mono fun _ ⟨hg, htie⟩ => ⟨htie, S.lift_rates_of_goodVec hg⟩
  let logBound (ω : LiftState X) : ℝ := Real.log (sl2OpNorm (S.M_clean (ω.1 0)))
  have hlogBound_nn : ∀ ω, 0 ≤ logBound ω := fun _ =>
    Real.log_nonneg (sl2OpNorm_ge_one_of_det_sq_one (S.det_sq_M_clean _))
  have hlogBound_int : Integrable logBound ν := by
    have hbase : Integrable (fun x : X => Real.log (sl2OpNorm (S.M_clean x))) S.μ :=
      S.integrable_log_norm.congr (Eventually.of_forall fun x => by
        dsimp only [M_clean]; split_ifs with hx
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, sl2OpNorm_one])
    rw [← hν_marg] at hbase; exact hbase.comp_measurable hm0
  have hH1_int : Integrable (fun ω => S.liftH ω 1) ν :=
    hlogBound_int.mono' (S.measurable_liftH 1).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; simpa [liftH_zero] using S.abs_liftH_step_le ω 0)
  have hchi_int : Integrable (fun ω : LiftState X => S.chi (ω.1 0)) ν := by
    have hbase : Integrable S.chi S.μ := S.integrable_chi
    rw [← hν_marg] at hbase; exact hbase.comp_measurable hm0
  refine ⟨ν, hν_prob, hν_marg, hν_sh, hν_ng, hν_indep, hae_full, hH1_int, hchi_int, ?_⟩
  intro ψ hψ_meas ⟨B_ψ, hB_ψ⟩ hψ_inv
  let B₀ := max B_ψ 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hψ_le : ∀ ω, |ψ ω| ≤ B₀ := fun ω => (hB_ψ ω).trans (le_max_left _ _)
  have hψ_iter : ∀ j : ℕ, (fun ω => ψ (liftShift^[j] ω)) =ᵐ[ν] ψ := fun j => by
    induction j with
    | zero => rfl
    | succ k ih =>
      have hk : (fun ω => ψ (liftShift (liftShift^[k] ω))) =ᵐ[ν] fun ω => ψ (liftShift^[k] ω) :=
        (hν_sh.iterate k).quasiMeasurePreserving.tendsto_ae.eventually hψ_inv
      simp_rw [Function.iterate_succ_apply']
      exact Filter.EventuallyEq.trans hk ih
  let gseq (K : ℕ) (ω : LiftState X) : ℝ := ψ ω * (S.liftH ω (K : ℤ) / (K : ℝ))
  let glim (ω : LiftState X) : ℝ := ψ ω * S.chi (ω.1 0)
  have hglim_int : Integrable glim ν :=
    (hchi_int.const_mul B₀).mono' (hψ_meas.mul (S.measurable_chi.comp hm0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        dsimp only [glim]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.chi_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hψ_le ω) (S.chi_nonneg _))
  have hconst_int : ∀ K : ℕ, 1 ≤ K →
      (∫ ω, gseq K ω ∂ν) = ∫ ω, ψ ω * S.liftH ω 1 ∂ν := fun K hK => by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hH_sum : ∀ ω : LiftState X, S.liftH ω (K : ℤ) =
        ∑ j ∈ Finset.range K, S.liftH (liftShift^[j] ω) 1 := fun ω => by
      conv_lhs => dsimp only [liftH]
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := S.liftH_step (liftShift^[j] ω) 0
      rw [S.liftH_zero, sub_zero, zero_add] at h1
      rw [h1, liftShift_iterate]; dsimp only [liftStepLog]; rw [zero_add]
    have hterm_int : ∀ j : ℕ, Integrable (fun ω => ψ ω * S.liftH (liftShift^[j] ω) 1) ν := fun j =>
      (((hν_sh.iterate j).integrable_comp_of_integrable hH1_int).norm.const_mul B₀).mono'
        (hψ_meas.mul ((S.measurable_liftH 1).comp (measurable_liftShift.iterate j))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hψ_le ω) (abs_nonneg _))
    have hterm_eq : ∀ j : ℕ,
        (∫ ω, ψ ω * S.liftH (liftShift^[j] ω) 1 ∂ν) = ∫ ω, ψ ω * S.liftH ω 1 ∂ν := fun j => by
      have h1 : (∫ ω, ψ ω * S.liftH (liftShift^[j] ω) 1 ∂ν) =
          ∫ ω, ψ (liftShift^[j] ω) * S.liftH (liftShift^[j] ω) 1 ∂ν :=
        integral_congr_ae ((hψ_iter j).mono fun ω hω => by dsimp only at hω ⊢; rw [← hω])
      rw [h1]
      exact integral_comp_measurePreserving (g := fun ω => ψ ω * S.liftH ω 1) (hν_sh.iterate j)
        (hψ_meas.mul (S.measurable_liftH 1)).aestronglyMeasurable
    simp_rw [show ∀ ω, gseq K ω =
        (∑ j ∈ Finset.range K, (ψ ω * S.liftH (liftShift^[j] ω) 1)) / (K : ℝ) from fun ω => by
      dsimp only [gseq]; rw [hH_sum ω, ← mul_div_assoc, Finset.mul_sum]]
    rw [integral_div, integral_finsetSum _ (fun j _ => hterm_int j),
      Finset.sum_congr rfl (fun j _ => hterm_eq j), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hKpos.ne']
  have hdom : ∀ K : ℕ, 1 ≤ K → ∀ ω,
      |gseq K ω| ≤ (∑ j ∈ Finset.range K, (B₀ * logBound (liftShift^[j] ω))) / (K : ℝ) := by
    intro K hK ω
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    dsimp only [gseq]
    rw [abs_mul, abs_div, abs_of_pos hKpos, ← mul_div_assoc, ← Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ hKpos.le
    have hHK : |S.liftH ω (K : ℤ)| ≤ ∑ j ∈ Finset.range K, logBound (liftShift^[j] ω) := by
      dsimp only [liftH]; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← S.liftH_step ω (j : ℤ)]
      simpa only [logBound, liftShift_iterate, zero_add] using S.abs_liftH_step_le ω (j : ℤ)
    exact mul_le_mul (hψ_le ω) hHK (abs_nonneg _) hB₀_nn
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with K hK; exact (hconst_int K hK).symm))
    (tendsto_integral_of_birkhoff_dom hν_sh
      (fun ω => mul_nonneg hB₀_nn (hlogBound_nn ω)) (hlogBound_int.const_mul B₀)
      (fun K _ => (hψ_meas.mul ((S.measurable_liftH (K : ℤ)).div_const _)).aestronglyMeasurable)
      hglim_int hdom (hae_full.mono fun ω hω => tendsto_const_nhds.mul hω.2.2.2.2.2.2.1))

end InvertibleSL2System

end SmallParameterStandardMap.TwoPeak.R18
