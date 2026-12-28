module

public import SmallParameterStandardMap.Rigidity.R09.Step4c2a_SecantDerivWithin

@[expose] public section

/-!
# Track 5 (`R09`, Stage 4c2b): Fixed-Scale Linear Analytic Test

Proves `fixed_scale_linear_analytic_test` (the final clause of `FixedScheduleCurveTestProp`):
if real-analytic `V : ℝ → ℝ × ℝ` and `J : ℝ → Matrix (Fin 2) (Fin 2) ℝ` on `Ioo a b`
satisfy `scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (V t) 0 = det2 E_t (matApp (J t) E_t)`
a.e. on a positive-measure measurable subset `S ⊆ Ioo a b`, then `V t = (0, 0)` and `J t`
is scalar (`J t 0 1 = 0 ∧ J t 1 0 = 0 ∧ J t 0 0 = J t 1 1`) for all `t ∈ Ioo a b`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24

private lemma analyticAt_prodMk {f g : ℝ → ℝ} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (hg : AnalyticAt ℝ g t) :
    AnalyticAt ℝ (fun τ => (f τ, g τ)) t := by
  have h1 : AnalyticAt ℝ (fun τ => (f τ, (0 : ℝ))) t :=
    ((ContinuousLinearMap.inl ℝ ℝ ℝ).analyticAt _).comp hf
  have h2 : AnalyticAt ℝ (fun τ => ((0 : ℝ), g τ)) t :=
    ((ContinuousLinearMap.inr ℝ ℝ ℝ).analyticAt _).comp hg
  exact (h1.add h2).congr (Eventually.of_forall fun τ => by simp)

private lemma abs_det2_le_norm2_4c (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((det2 u v) ^ 2)
      ≤ Real.sqrt (normSq2 u * normSq2 v) := Real.sqrt_le_sqrt hsq
    _ = norm2 u * norm2 v := Real.sqrt_mul (by unfold normSq2; positivity) _

theorem fixed_scale_linear_analytic_test {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz_proj : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : B.det * det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det)
    (hae_dag : ∀ᵐ t ∂(volume : Measure ℝ),
      HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
      ¬ HasApproxLinearExpAt (curveCDag B C) t ∧
      (∀ (E_t : ℝ × ℝ) (χ_t : ℝ),
        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
        scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
          det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
            (B.det)⁻¹ * curveCDag B C t))
    {a b : ℝ} {S : Set ℝ} {V : ℝ → ℝ × ℝ} {J : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (_hab : a < b) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioo a b) (hS_pos : 0 < volume S)
    (hV_ana : AnalyticOnNhd ℝ V (Ioo a b))
    (hJ_ana : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => J t i j) (Ioo a b))
    (heq_S : ∀ᵐ t ∂(volume.restrict S),
      ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t ∧
        scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (V t) 0 =
          det2 E_t (matApp (J t) E_t)) :
    ∀ t ∈ Ioo a b, V t = (0, 0) ∧ J t 0 1 = 0 ∧ J t 1 0 = 0 ∧ J t 0 0 = J t 1 1 := by
  have hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun _ : ℝ => B u v) (Ioi 0) := fun _ _ _ _ => analyticAt_const
  have hB_det : ∀ A' : ℝ, 0 < A' → B.det ≠ 0 := fun _ _ => hB
  set E_fn : ℝ → ℝ × ℝ := fun s => scheduleUniqueE A d B.det (z.1, radianLiftProj (C.Γ 0 s)) (deriv (C.Γ 0) s)
  have hΓ_cont : Continuous (C.Γ 0) := continuous_iff_continuousAt.mpr fun s => (C.analytic 0 s trivial).continuousAt
  have hY_cont : Continuous (deriv (C.Γ 0)) := continuous_iff_continuousAt.mpr fun s => (C.analytic 0 s trivial).deriv.continuousAt
  have hE_meas : Measurable E_fn := by
    have hq : Continuous (QuotientAddGroup.mk : ℝ → RadianCircle) := continuous_quotient_mk'
    have hr : Measurable radianLiftProj := ((hq.comp continuous_fst).prodMk (hq.comp continuous_snd)).measurable
    exact measurable_scheduleUniqueE_comp A d B.det (measurable_const.prodMk (hr.comp hΓ_cont.measurable)) hY_cont.measurable
  -- Step 1: Prove `det2 (E_fn t) (V t) = 0` a.e. on `S`
  have hdet_zero_ae : ∀ᵐ t ∂(volume.restrict S), det2 (E_fn t) (V t) = 0 := by
    have hae_dag_S : ∀ᵐ t ∂(volume.restrict S),
        HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
        ¬ HasApproxLinearExpAt (curveCDag B C) t ∧
        (∀ (E_t : ℝ × ℝ) (χ_t : ℝ),
          B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
          scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
            det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
              (B.det)⁻¹ * curveCDag B C t) := ae_restrict_of_ae hae_dag
    have hV_meas_S : Measurable (Set.indicator (Ioo a b) V) := by
      have hV_c : ContinuousOn V (Ioo a b) := fun s hs => (hV_ana s hs).continuousAt.continuousWithinAt
      exact measurable_of_isOpen fun U hU => by
        have heq : Set.indicator (Ioo a b) V ⁻¹' U =
            (Ioo a b ∩ V ⁻¹' U) ∪ (if (0 : ℝ × ℝ) ∈ U then (Ioo a b)ᶜ else ∅) := by
          ext s; by_cases hs : s ∈ Ioo a b
          · simp [hs]
          · by_cases h0 : (0 : ℝ × ℝ) ∈ U <;> simp [hs, h0]
        rw [heq]
        refine (hV_c.isOpen_inter_preimage isOpen_Ioo hU).measurableSet.union ?_
        split_ifs
        · exact measurableSet_Ioo.compl
        · exact MeasurableSet.empty
    let S_nz : Set ℝ := S ∩ { t | det2 (E_fn t) (Set.indicator (Ioo a b) V t) ≠ 0 }
    have hSnz_meas : MeasurableSet S_nz := by
      have hm : Measurable (fun t => det2 (E_fn t) (Set.indicator (Ioo a b) V t)) :=
        (hE_meas.fst.mul (measurable_snd.comp hV_meas_S)).sub (hE_meas.snd.mul (measurable_fst.comp hV_meas_S))
      exact hS_meas.inter (hm (MeasurableSet.singleton 0)).compl
    suffices hnull : volume S_nz = 0 by
      rw [ae_restrict_iff' hS_meas]
      have hae0 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ S_nz := ae_iff.mpr (by simpa using hnull)
      refine hae0.mono fun t ht htS => ?_
      by_contra hne
      exact ht ⟨htS, by dsimp only [mem_ofPred_eq]; rwa [Set.indicator_of_mem (hS_sub htS)]⟩
    by_contra hSnz_ne
    have hSnz_pos : 0 < volume S_nz := pos_iff_ne_zero.mpr hSnz_ne
    have hcomb_S : ∀ᵐ t ∂(volume.restrict S_nz),
        (∃ E_t χ_t, B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t ∧
          scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (V t) 0 = det2 E_t (matApp (J t) E_t)) ∧
        HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
        ¬ HasApproxLinearExpAt (curveCDag B C) t ∧
        (∀ E_t χ_t, B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
          scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
            det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
              (B.det)⁻¹ * curveCDag B C t) :=
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left heq_S).and
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_dag_S)
    obtain ⟨N_bad, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hcomb_S)
    let S_good : Set ℝ := S_nz \ N_bad
    have hSgood_meas : MeasurableSet S_good := hSnz_meas.diff hN_meas
    have hSgood_pos : 0 < volume S_good := by
      have h1 : volume S_nz ≤ volume S_good + volume (S_nz ∩ N_bad) :=
        (measure_mono (fun x hx => by by_cases h : x ∈ N_bad; exact Or.inr ⟨hx, h⟩; exact Or.inl ⟨hx, h⟩)).trans
          (measure_union_le _ _)
      have h2 : volume (S_nz ∩ N_bad) = 0 := by
        have h := hN_null; rwa [Measure.restrict_apply hN_meas, inter_comm] at h
      rw [h2, add_zero] at h1; exact lt_of_lt_of_le hSnz_pos h1
    have hSgood_spec : ∀ t ∈ S_good,
        t ∈ Ioo a b ∧ det2 (E_fn t) (V t) ≠ 0 ∧
        (∃ E_t χ_t, B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t ∧
          scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (V t) 0 = det2 E_t (matApp (J t) E_t)) ∧
        HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
        ¬ HasApproxLinearExpAt (curveCDag B C) t ∧
        (∀ E_t χ_t, B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
          scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
            det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
              (B.det)⁻¹ * curveCDag B C t) := fun t ⟨ht_nz, ht_nN⟩ => by
      have ht_all : ¬ (¬ _) := fun h => ht_nN (hN_sub h)
      push Not at ht_all
      have hdet_nz : det2 (E_fn t) (V t) ≠ 0 := by
        have h := ht_nz.2; dsimp only [mem_ofPred_eq] at h
        rwa [Set.indicator_of_mem (hS_sub ht_nz.1)] at h
      exact ⟨hS_sub ht_nz.1, hdet_nz, ht_all⟩
    set R : ℝ := max |a| |b| + 1
    have hR : 0 < R := by positivity
    have hIoo_Icc : ∀ s ∈ Ioo a b, s ∈ Icc (-R) R := fun s hs => by
      have ha : -R ≤ a := by dsimp only [R]; linarith [neg_abs_le a, le_max_left |a| |b|]
      have hb : b ≤ R := by dsimp only [R]; linarith [le_abs_self b, le_max_right |a| |b|]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    -- Stratify `S_good` by uniform past-frame bin `(i, M)`
    let Q_bin : ℕ → Set ℝ := fun i =>
      let code := (Denumerable.eqv (ℚ × ℕ)).symm i
      let χ_p : ℝ := (code.1 : ℝ)
      let K_p : ℝ := (code.2 + 1 : ℝ)
      { τ | 0 < χ_p ∧
        (∀ l : ℕ, norm2 (scheduleVecPast A d z.1.val (C.Γ 0 τ) (deriv (C.Γ 0) τ) l) ≤
          K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ))) ∧
        (∀ l : ℕ, norm2 (scheduleVecPast A d z.1.val (C.Γ 0 τ) (E_fn τ) l) ≤
          K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) }
    have hQ_meas : ∀ i : ℕ, MeasurableSet (Q_bin i) := fun i => by
      set code := (Denumerable.eqv (ℚ × ℕ)).symm i
      set χ_p : ℝ := (code.1 : ℝ)
      set K_p : ℝ := (code.2 + 1 : ℝ)
      have hnorm_m : Measurable norm2 :=
        (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
      have hvp_m : ∀ (u_fn : ℝ → ℝ × ℝ), Measurable u_fn → ∀ l : ℕ,
          Measurable (fun τ => norm2 (scheduleVecPast A d z.1.val (C.Γ 0 τ) (u_fn τ) l)) := fun u_fn hu l =>
        hnorm_m.comp ((continuous_scheduleVecPast_joint d z.1.val l).measurable.comp
          (measurable_const.prodMk (hΓ_cont.measurable.prodMk hu)))
      have heq : Q_bin i =
          { τ : ℝ | 0 < χ_p } ∩
          (⋂ l : ℕ, { τ | norm2 (scheduleVecPast A d z.1.val (C.Γ 0 τ) (deriv (C.Γ 0) τ) l) ≤
            K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) }) ∩
          (⋂ l : ℕ, { τ | norm2 (scheduleVecPast A d z.1.val (C.Γ 0 τ) (E_fn τ) l) ≤
            K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) }) := by
        ext τ; simp [Q_bin, code, χ_p, K_p, and_assoc]
      rw [heq]
      refine ((MeasurableSet.const _).inter
        (MeasurableSet.iInter fun l => (hvp_m _ hY_cont.measurable l) measurableSet_Iic)).inter
        (MeasurableSet.iInter fun l => (hvp_m _ hE_meas l) measurableSet_Iic)
    let S_im : ℕ → ℕ → Set ℝ := fun i M =>
      S_good ∩ Q_bin i ∩ { τ | mCutOf d R hB_ana hB_det ((A, z.1, z_lift, E, Y), τ) ≤ M }
    have hSim_meas : ∀ i M, MeasurableSet (S_im i M) := fun i M =>
      (hSgood_meas.inter (hQ_meas i)).inter
        (((measurable_mCutOf d R hB_ana hB_det).comp (measurable_const.prodMk measurable_id))
          (MeasurableSet.of_discrete (s := Iic M)))
    have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj z_lift) E Y χ := by
      rwa [show (z.1, radianLiftProj z_lift) = z from Prod.ext rfl hz_proj]
    have hcov : S_good ⊆ ⋃ p : ℕ × ℕ, S_im p.1 p.2 := fun τ hτ => by
      obtain ⟨hτI, _, ⟨E_τ, χ_τ, hbr_τ, hreg_τ, _⟩, _, _, _⟩ := hSgood_spec τ hτ
      set M_τ := mCutOf d R hB_ana hB_det ((A, z.1, z_lift, E, Y), τ)
      obtain ⟨i_τ, _, hχp, _, _, _, hy_bd, he_bd⟩ :=
        pastBin_regular_bounds hR hB_ana hB_det hA hreg_l hbr C rfl (hIoo_Icc τ hτI) hreg_τ hbr_τ (le_refl M_τ)
      have hE_eq : E_fn τ = E_τ := (curveC_eq_of_regular hB C hbr_τ hreg_τ).1
      exact mem_iUnion.mpr ⟨(i_τ, M_τ), ⟨⟨hτ, hχp, hy_bd, fun l => by rw [hE_eq]; exact he_bd l⟩,
        show mCutOf d R hB_ana hB_det ((A, z.1, z_lift, E, Y), τ) ≤ M_τ from le_rfl⟩⟩
    have hex_im : ∃ p : ℕ × ℕ, 0 < volume (S_im p.1 p.2) := by
      by_contra hall; push Not at hall
      have h0 : volume (⋃ p : ℕ × ℕ, S_im p.1 p.2) = 0 :=
        measure_iUnion_null fun p => le_antisymm (hall p) bot_le
      exact hSgood_pos.ne' (measure_mono_null hcov h0)
    obtain ⟨⟨i₀, M₀⟩, hSim_pos⟩ := hex_im
    -- Pick a Lebesgue density-1 point `t ∈ S_im i₀ M₀`
    have hne : (volume.restrict (S_im i₀ M₀)) univ ≠ 0 := by rw [Measure.restrict_apply_univ]; exact hSim_pos.ne'
    have : NeZero (volume.restrict (S_im i₀ M₀)) := ⟨fun h0 => hne (by simp [h0])⟩
    obtain ⟨t, ht_im, ht_dens⟩ := ((ae_restrict_mem (hSim_meas i₀ M₀)).and (ae_hasDensityOneAt (hSim_meas i₀ M₀))).exists
    obtain ⟨htI, hdet_ne, ⟨E_t, χ_t, hbr_t, hreg_t, _⟩, ht_diff, ht_nolin, _⟩ := hSgood_spec t ht_im.1.1
    have hEt_eq : E_fn t = E_t := (curveC_eq_of_regular hB C hbr_t hreg_t).1
    have hY_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
    set δ : ℝ := min (t - a) (b - t) / 2
    have hδ_pos : 0 < δ := by
      have : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr htI.1) (sub_pos.mpr htI.2)
      positivity
    have hIcc_sub : Icc (t - δ) (t + δ) ⊆ Ioo a b := fun s hs => by
      have h1 : δ ≤ (t - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have h2 : δ ≤ (b - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [hs.1, htI.1], by linarith [hs.2, htI.2]⟩
    let S_loc : Set ℝ := S_im i₀ M₀ ∩ Icc (t - δ) (t + δ)
    have hSloc_dens : HasDensityOneAt S_loc t :=
      ht_dens.inter (by
        rw [HasDensityOneAt]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨_, hrδ⟩
        have hsub_I : Icc (t - r) (t + r) ⊆ Icc (t - δ) (t + δ) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [sdiff_eq_empty.mpr hsub_I, measure_empty, ENNReal.toReal_zero, zero_div])
    have ht_loc : t ∈ S_loc := ⟨ht_im, by linarith, by linarith⟩
    -- Decompose `V(τ) = V̄(τ) + e • deriv (C.Γ 0) τ` with `e = B.det * det2 E_t (V t) ≠ 0`
    set e_val : ℝ := B.det * det2 E_t (V t)
    have he_ne : e_val ≠ 0 := mul_ne_zero hB (by rwa [← hEt_eq])
    let Vbar : ℝ → ℝ × ℝ := fun τ => V τ - e_val • deriv (C.Γ 0) τ
    have hVbar_ana : AnalyticOnNhd ℝ Vbar (Ioo a b) := fun s hs => by
      have h1 : AnalyticAt ℝ (fun τ => (V τ).1 - e_val * (deriv (C.Γ 0) τ).1) s :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hV_ana s hs)).sub
          (analyticAt_const.mul (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial).deriv))
      have h2 : AnalyticAt ℝ (fun τ => (V τ).2 - e_val * (deriv (C.Γ 0) τ).2) s :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hV_ana s hs)).sub
          (analyticAt_const.mul (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 s trivial).deriv))
      exact analyticAt_prodMk h1 h2
    have hdet_Vbar_t : det2 E_t (Vbar t) = 0 := by
      dsimp only [Vbar, e_val]; unfold det2 at hbr_t ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination -(E_t.1 * (V t).2 - E_t.2 * (V t).1) * hbr_t
    have hEt_ne : E_t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
    obtain ⟨α, hVbar_t_eq⟩ := exists_smul_of_det2_zero hEt_ne
      (show det2 (Vbar t) E_t = 0 by unfold det2 at hdet_Vbar_t ⊢; linarith only [hdet_Vbar_t])
    -- Uniform Lipschitz bounds on `S_loc` for `C.Γ 0`, `Vbar`, `E_fn`, and `α(τ), β(τ)`
    set k₀ := chartIdxOf d R hB_ana hB_det (A, z.1, z_lift, E, Y)
    set L_lip := max (pastLipOf d R hB_ana hB_det k₀ M₀) 0
    have hE_lip : ∀ τ ∈ S_loc, norm2 (E_fn τ - E_t) ≤ L_lip * |τ - t| := fun τ hτ => by
      obtain ⟨hτI, _, ⟨E_τ, χ_τ, hbr_τ, hreg_τ, _⟩, _, _, _⟩ := hSgood_spec τ hτ.1.1.1
      have hEτ_eq : E_fn τ = E_τ := (curveC_eq_of_regular hB C hbr_τ hreg_τ).1
      have hpair := (past_lipschitz_and_secant_part3 hR hB_ana hB_det k₀ M₀ A z.1 z_lift E Y χ C t E_t χ_t
        hA (hIoo_Icc t htI) hreg_l hbr rfl hreg_t hbr_t).2.2.1 ht_im.2
        A z_lift E Y χ C τ E_τ χ_τ hA (hIoo_Icc τ hτI) hreg_l hbr rfl hτ.1.2 hreg_τ hbr_τ
      have h1 := hpair.1
      simp only [sub_self, abs_zero, zero_add, norm2, normSq2, Prod.fst_zero, Prod.snd_zero,
        zero_pow two_ne_zero, add_zero, Real.sqrt_zero] at h1
      rw [hEτ_eq]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    obtain ⟨C_Γ, hCΓ_nn, hΓ_lip⟩ := smooth_lipschitz_on_Icc (fun s _ => C.analytic 0 s trivial) hIcc_sub
    obtain ⟨C_V, hCV_nn, hV_lip⟩ := smooth_lipschitz_on_Icc hVbar_ana hIcc_sub
    have hVbar_bd : ∃ M_V : ℝ, 0 ≤ M_V ∧ ∀ τ ∈ Icc (t - δ) (t + δ), norm2 (Vbar τ) ≤ M_V := by
      have hc : ContinuousOn (fun s => norm2 (Vbar s)) (Icc (t - δ) (t + δ)) :=
        (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousOn.comp
          (fun s hs => (hVbar_ana s (hIcc_sub hs)).continuousAt.continuousWithinAt) (mapsTo_univ _ _)
      obtain ⟨M_V, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact ⟨max M_V 0, le_max_right _ _, fun s hs => (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMV s hs).trans (le_max_left _ _))⟩
    obtain ⟨M_V, hMV_nn, hMV⟩ := hVbar_bd
    have hY_bd_loc : ∃ M_Y : ℝ, 0 ≤ M_Y ∧ ∀ τ ∈ Icc (t - δ) (t + δ), norm2 (deriv (C.Γ 0) τ) ≤ M_Y := by
      have hc : ContinuousOn (fun s => norm2 (deriv (C.Γ 0) s)) (Icc (t - δ) (t + δ)) :=
        (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousOn.comp
          hY_cont.continuousOn (mapsTo_univ _ _)
      obtain ⟨M_Y, hMY⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact ⟨max M_Y 0, le_max_right _ _, fun s hs => (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMY s hs).trans (le_max_left _ _))⟩
    obtain ⟨M_Y, _, hMY⟩ := hY_bd_loc
    set code := (Denumerable.eqv (ℚ × ℕ)).symm i₀
    set χ_p : ℝ := (code.1 : ℝ)
    set K_p : ℝ := (code.2 + 1 : ℝ)
    have hχp_pos : 0 < χ_p := ht_im.1.2.1
    have hKp_nn : 0 ≤ K_p := by dsimp only [K_p]; positivity
    -- `HasDerivWithinAt` of `curveC B C`, hence `E_fn`, on `S_loc` at `t`
    have hc_deriv : HasDerivWithinAt (curveC B C) (curveCDag B C t) S_loc t :=
      hasDerivWithinAt_curveC_on_mCut hA hB hz_proj hreg hbr C hR ht_loc hB_ana hB_det
        (fun τ hτ => by
          obtain ⟨hτI, _, ⟨E_τ, χ_τ, hbr_τ, hreg_τ, _⟩, _, _, _⟩ := hSgood_spec τ hτ.1.1.1
          exact ⟨hIoo_Icc τ hτI, hτ.1.2, E_τ, χ_τ, hbr_τ, hreg_τ⟩) hSloc_dens
    have hE_deriv : ∃ dE : ℝ × ℝ, HasDerivWithinAt E_fn dE S_loc t := by
      have hD_d := (analyticAt_curveCompSeq hB C hY_ne).differentiableAt.hasDerivAt.hasDerivWithinAt (s := S_loc)
      have hY_d := (C.analytic 0 t trivial).deriv.differentiableAt.hasDerivAt.hasDerivWithinAt (s := S_loc)
      have hcomb := hD_d.add (hc_deriv.smul hY_d)
      refine ⟨_, hcomb.congr (fun τ hτ => ?_) ?_⟩
      · obtain ⟨_, _, ⟨E_τ, χ_τ, hbr_τ, hreg_τ, _⟩, _, _, _⟩ := hSgood_spec τ hτ.1.1.1
        have hYτ_ne : deriv (C.Γ 0) τ ≠ 0 := fun h0 => by rw [h0] at hbr_τ; simp [det2] at hbr_τ
        change E_fn τ = curveCompSeq B C 0 τ + curveC B C τ • deriv (C.Γ 0) τ
        dsimp only [E_fn]
        rw [(curveC_eq_of_regular hB C hbr_τ hreg_τ).1, (curveC_eq_of_regular hB C hbr_τ hreg_τ).2]
        exact (frameComp_det2_and_cramer hB hYτ_ne hbr_τ).2
      · change E_fn t = curveCompSeq B C 0 t + curveC B C t • deriv (C.Γ 0) t
        rw [hEt_eq, (curveC_eq_of_regular hB C hbr_t hreg_t).2]
        exact (frameComp_det2_and_cramer hB hY_ne hbr_t).2
    obtain ⟨dE, hE_d⟩ := hE_deriv
    have hΓ_d := (C.analytic 0 t trivial).differentiableAt.hasDerivAt.hasDerivWithinAt (s := S_loc)
    have hVbar_d := (hVbar_ana t htI).differentiableAt.hasDerivAt.hasDerivWithinAt (s := S_loc)
    -- Dominated convergence for `(W_τ(Vbar τ) - W_t(Vbar t)) / (τ - t)` as `τ → t` in `S_loc \ {t}`
    set C_α : ℝ := |B.det| * M_V * M_Y
    set C_β : ℝ := |B.det| * (norm2 E_t * C_V + L_lip * M_V)
    set C_dom : ℝ := pastSecantDomConst A d B.det χ_p K_p C_Γ C_V L_lip |α| C_α C_β
    set r_dom : ℝ := Real.exp (-(997 / 1000) * χ_p)
    have hterm_d : ∀ l : ℕ, ∃ dTl : ℝ,
        HasDerivWithinAt (fun τ => scheduleSecantTerm A d z.1.val (C.Γ 0 τ) (E_fn τ) (Vbar τ) 0 l) dTl S_loc t :=
      fun l => hasDerivWithinAt_scheduleSecantTerm A d z.1.val hΓ_d hE_d hVbar_d l
    choose dT hdT using hterm_d
    have hWbar_tend : Tendsto (fun τ =>
        (scheduleSignedSecant A d z.1.val (C.Γ 0 τ) (E_fn τ) (Vbar τ) 0 -
          scheduleSignedSecant A d z.1.val (C.Γ 0 t) (E_fn t) (Vbar t) 0) / (τ - t))
        (𝓝[S_loc \ {t}] t) (𝓝 (∑' l : ℕ, dT l)) := by
      have hlim_l : ∀ l : ℕ, Tendsto (fun τ =>
          (scheduleSecantTerm A d z.1.val (C.Γ 0 τ) (E_fn τ) (Vbar τ) 0 l -
            scheduleSecantTerm A d z.1.val (C.Γ 0 t) (E_fn t) (Vbar t) 0 l) / (τ - t))
          (𝓝[S_loc \ {t}] t) (𝓝 (dT l)) := fun l =>
        (hasDerivWithinAt_iff_tendsto_slope.mp (hdT l)).congr fun τ => by simp [slope_def_field]
      have hdom_sum : Summable (fun l : ℕ => C_dom * r_dom ^ l) :=
        (summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith only [hχp_pos]))).mul_left C_dom
      have hdom_ev : ∀ᶠ τ in 𝓝[S_loc \ {t}] t, ∀ l : ℕ,
          ‖(scheduleSecantTerm A d z.1.val (C.Γ 0 τ) (E_fn τ) (Vbar τ) 0 l -
            scheduleSecantTerm A d z.1.val (C.Γ 0 t) (E_fn t) (Vbar t) 0 l) / (τ - t)‖ ≤
          C_dom * r_dom ^ l := by
        filter_upwards [self_mem_nhdsWithin] with τ ⟨hτ_loc, hτ_ne⟩ l
        rw [Real.norm_eq_abs, abs_div]
        have hρ_pos : 0 < |τ - t| := abs_pos.mpr (sub_ne_zero.mpr hτ_ne)
        obtain ⟨_, _, ⟨E_τ, χ_τ, hbr_τ, hreg_τ, _⟩, _, _, _⟩ := hSgood_spec τ hτ_loc.1.1.1
        have hEτ_eq : E_fn τ = E_τ := (curveC_eq_of_regular hB C hbr_τ hreg_τ).1
        set α_τ := B.det * det2 (Vbar τ) (deriv (C.Γ 0) τ)
        set β_τ := B.det * det2 (E_fn τ) (Vbar τ)
        have hVτ_eq : Vbar τ = α_τ • E_fn τ + β_τ • deriv (C.Γ 0) τ := by
          have hbr' : B.det * det2 (E_fn τ) (deriv (C.Γ 0) τ) = 1 := by rwa [hEτ_eq]
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α_τ, β_τ, det2] at hbr' ⊢
            linear_combination -(Vbar τ).1 * hbr'
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, α_τ, β_τ, det2] at hbr' ⊢
            linear_combination -(Vbar τ).2 * hbr'
        have hατ_bd : |α_τ| ≤ C_α := by
          dsimp only [α_τ, C_α]; rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left ((abs_det2_le_norm2_4c _ _).trans
            (mul_le_mul (hMV τ hτ_loc.2) (hMY τ hτ_loc.2) (Real.sqrt_nonneg _) hMV_nn)) (abs_nonneg _)).trans_eq (by ring)
        have hβτ_bd : |β_τ| ≤ C_β * |τ - t| := by
          dsimp only [β_τ, C_β]; rw [abs_mul]
          have hsub : det2 (E_fn τ) (Vbar τ) = det2 E_t (Vbar τ - Vbar t) + det2 (E_fn τ - E_t) (Vbar τ) := by
            unfold det2 at hdet_Vbar_t ⊢; simp; linear_combination hdet_Vbar_t
          have h1 : |det2 (E_fn τ) (Vbar τ)| ≤ norm2 E_t * (C_V * |τ - t|) + (L_lip * |τ - t|) * M_V := by
            rw [hsub]
            exact (abs_add_le _ _).trans (add_le_add
              ((abs_det2_le_norm2_4c _ _).trans (mul_le_mul_of_nonneg_left (hV_lip τ hτ_loc.2) (Real.sqrt_nonneg _)))
              ((abs_det2_le_norm2_4c _ _).trans (mul_le_mul (hE_lip τ hτ_loc) (hMV τ hτ_loc.2) (Real.sqrt_nonneg _) (by positivity))))
          exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
        have hCβ_nn : 0 ≤ C_β :=
          mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCV_nn)
            (mul_nonneg (le_max_right _ _) hMV_nn))
        exact past_secantTerm_diff_bound hA hχp_pos hKp_nn hCΓ_nn hCV_nn (le_max_right _ _)
          (by positivity : 0 ≤ C_α) hCβ_nn hρ_pos
          (by rwa [hEt_eq]) ht_im.1.2.2.2 ht_im.1.2.2.1 hτ_loc.1.1.2.2.2 hτ_loc.1.1.2.2.1
          (by rw [hEt_eq]; exact hVbar_t_eq) hVτ_eq hατ_bd hβτ_bd
          (hΓ_lip τ hτ_loc.2) (by rw [hEt_eq]; exact hE_lip τ hτ_loc) (hV_lip τ hτ_loc.2) l
      have htsum := tendsto_tsum_of_dominated_convergence hdom_sum hlim_l hdom_ev
      refine htsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ ⟨hτ_loc, _⟩
      obtain ⟨_, _, ⟨E_τ, χ_τ, hbr_τ, hreg_τ, _⟩, _, _, _⟩ := hSgood_spec τ hτ_loc.1.1.1
      have hsum_τ := (scheduleSignedSecant_summable_and_linear hA hB hreg_τ hbr_τ).1 (Vbar τ) 0
      have hsum_t := (scheduleSignedSecant_summable_and_linear hA hB hreg_t hbr_t).1 (Vbar t) 0
      rw [← (curveC_eq_of_regular hB C hbr_τ hreg_τ).1] at hsum_τ
      rw [← hEt_eq] at hsum_t
      unfold scheduleSignedSecant
      rw [← hsum_τ.tsum_sub hsum_t, ← tsum_div_const]
    have hWbar_lin : HasApproxLinearExpAt
        (fun τ => scheduleSignedSecant A d z.1.val (C.Γ 0 τ) (E_fn τ) (Vbar τ) 0) t :=
      HasApproxDerivAt.hasApproxLinearExpAt (hSloc_dens.hasApproxDerivAt_of_tendsto_within hWbar_tend)
    -- Express `curveCDag B C τ` on `S_loc` in terms of `W_τ(Vbar τ)` and quadratic polynomials in `curveC B C τ`
    have hD_ana_t : AnalyticAt ℝ (curveCompSeq B C 0) t := analyticAt_curveCompSeq hB C hY_ne
    have hD'_d : HasDerivAt (deriv (curveCompSeq B C 0)) (deriv (deriv (curveCompSeq B C 0)) t) t :=
      hD_ana_t.deriv.differentiableAt.hasDerivAt
    have hY_d' : HasDerivAt (deriv (C.Γ 0)) (deriv (deriv (C.Γ 0)) t) t :=
      (C.analytic 0 t trivial).deriv.differentiableAt.hasDerivAt
    have hY'_d : HasDerivAt (deriv (deriv (C.Γ 0))) (deriv (deriv (deriv (C.Γ 0))) t) t :=
      (C.analytic 0 t trivial).deriv.deriv.differentiableAt.hasDerivAt
    have hD_d' : HasDerivAt (curveCompSeq B C 0) (deriv (curveCompSeq B C 0) t) t :=
      hD_ana_t.differentiableAt.hasDerivAt
    have hJ_d : ∀ i j : Fin 2, HasDerivAt (fun τ => J τ i j) (deriv (fun τ => J τ i j) t) t := fun i j =>
      (hJ_ana i j t htI).differentiableAt.hasDerivAt
    have hdet_d : ∀ {f g : ℝ → ℝ × ℝ} {df dg : ℝ × ℝ}, HasDerivAt f df t → HasDerivAt g dg t →
        HasDerivAt (fun τ => det2 (f τ) (g τ)) (det2 df (g t) + det2 (f t) dg) t := fun {f g df dg} hf hg => by
      have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
      have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
      have hg1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
      have hg2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
      have hc := (hf1.mul hg2).sub (hf2.mul hg1)
      convert hc using 1
      · funext τ; simp [det2]
      · simp [det2]; ring
    have hJ_app_d : ∀ {f : ℝ → ℝ × ℝ} {df : ℝ × ℝ}, HasDerivAt f df t →
        ∃ dJf : ℝ × ℝ, HasDerivAt (fun τ => matApp (J τ) (f τ)) dJf t := fun {f df} hf => by
      have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
      have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
      exact ⟨_, (((hJ_d 0 0).mul hf1).add ((hJ_d 0 1).mul hf2)).prodMk (((hJ_d 1 0).mul hf1).add ((hJ_d 1 1).mul hf2))⟩
    obtain ⟨_, hJD_d⟩ := hJ_app_d hD_d'
    obtain ⟨_, hJY_d⟩ := hJ_app_d hY_d'
    have hP_J : HasApproxLinearExpAt (fun τ =>
        det2 (deriv (C.Γ 0) τ) (matApp (J τ) (deriv (C.Γ 0) τ)) * (curveC B C τ) ^ 2 +
        (det2 (curveCompSeq B C 0 τ) (matApp (J τ) (deriv (C.Γ 0) τ)) +
          det2 (deriv (C.Γ 0) τ) (matApp (J τ) (curveCompSeq B C 0 τ))) * curveC B C τ +
        det2 (curveCompSeq B C 0 τ) (matApp (J τ) (curveCompSeq B C 0 τ))) t :=
      HasApproxLinearExpAt.of_poly2_hasApproxDerivAt ht_diff (hdet_d hD_d' hJD_d)
        ((hdet_d hD_d' hJY_d).add (hdet_d hY_d' hJD_d)) (hdet_d hY_d' hJY_d)
    have hP_Y : HasApproxLinearExpAt (fun τ =>
        det2 (deriv (C.Γ 0) τ) (deriv (deriv (C.Γ 0)) τ) * (curveC B C τ) ^ 2 +
        (det2 (curveCompSeq B C 0 τ) (deriv (deriv (C.Γ 0)) τ) +
          det2 (deriv (C.Γ 0) τ) (deriv (curveCompSeq B C 0) τ)) * curveC B C τ +
        det2 (curveCompSeq B C 0 τ) (deriv (curveCompSeq B C 0) τ)) t :=
      HasApproxLinearExpAt.of_poly2_hasApproxDerivAt ht_diff (hdet_d hD_d' hD'_d)
        ((hdet_d hD_d' hY'_d).add (hdet_d hY_d' hD'_d)) (hdet_d hY_d' hY'_d)
    obtain ⟨_, _, hpJ⟩ := hP_J
    obtain ⟨_, _, hqY⟩ := hP_Y
    obtain ⟨_, _, hwB⟩ := hWbar_lin
    have hrhs_lin := HasApproxLinExpAt.const_mul (B.det / e_val)
      (HasApproxLinExpAt.sub (HasApproxLinExpAt.sub hpJ hwB) (HasApproxLinExpAt.const_mul e_val hqY))
    have hdag_lin : HasApproxLinearExpAt (curveCDag B C) t := by
      refine hSloc_dens.hasApproxLinearExpAt_congr (fun τ hτ => ?_) ⟨_, _, hrhs_lin⟩
      obtain ⟨_, _, ⟨E_τ, χ_τ, hbr_τ, hreg_τ, hW_Vτ⟩, _, _, hW_Yτ⟩ := hSgood_spec τ hτ.1.1.1
      have hEτ_eq : E_fn τ = E_τ := (curveC_eq_of_regular hB C hbr_τ hreg_τ).1
      have hYτ_ne : deriv (C.Γ 0) τ ≠ 0 := fun h0 => by rw [h0] at hbr_τ; simp [det2] at hbr_τ
      have hEτ_cram : E_τ = curveCompSeq B C 0 τ + curveC B C τ • deriv (C.Γ 0) τ := by
        rw [(curveC_eq_of_regular hB C hbr_τ hreg_τ).2]
        exact (frameComp_det2_and_cramer hB hYτ_ne hbr_τ).2
      have hW_lin := (scheduleSignedSecant_summable_and_linear hA hB hreg_τ hbr_τ).2
      have hV_split : V τ = (1 : ℝ) • Vbar τ + e_val • deriv (C.Γ 0) τ := by
        dsimp only [Vbar]; rw [one_smul, sub_add_cancel]
      have hsec_split : scheduleSignedSecant A d z.1.val (C.Γ 0 τ) E_τ (V τ) 0 =
          scheduleSignedSecant A d z.1.val (C.Γ 0 τ) (E_fn τ) (Vbar τ) 0 +
            e_val * scheduleSignedSecant A d z.1.val (C.Γ 0 τ) E_τ (deriv (C.Γ 0) τ) 0 := by
        rw [hEτ_eq]
        have h := hW_lin (Vbar τ) (deriv (C.Γ 0) τ) 0 0 1 e_val
        simp only [mul_zero, add_zero, one_mul, ← hV_split] at h; exact h
      have hJ_exp : det2 E_τ (matApp (J τ) E_τ) =
          det2 (deriv (C.Γ 0) τ) (matApp (J τ) (deriv (C.Γ 0) τ)) * (curveC B C τ) ^ 2 +
          (det2 (curveCompSeq B C 0 τ) (matApp (J τ) (deriv (C.Γ 0) τ)) +
            det2 (deriv (C.Γ 0) τ) (matApp (J τ) (curveCompSeq B C 0 τ))) * curveC B C τ +
          det2 (curveCompSeq B C 0 τ) (matApp (J τ) (curveCompSeq B C 0 τ)) := by
        rw [hEτ_cram]; unfold det2 matApp; simp; ring
      have hY_exp : det2 E_τ (deriv (curveCompSeq B C 0) τ + curveC B C τ • deriv (deriv (C.Γ 0)) τ) =
          det2 (deriv (C.Γ 0) τ) (deriv (deriv (C.Γ 0)) τ) * (curveC B C τ) ^ 2 +
          (det2 (curveCompSeq B C 0 τ) (deriv (deriv (C.Γ 0)) τ) +
            det2 (deriv (C.Γ 0) τ) (deriv (curveCompSeq B C 0) τ)) * curveC B C τ +
          det2 (curveCompSeq B C 0 τ) (deriv (curveCompSeq B C 0) τ) := by
        rw [hEτ_cram]; unfold det2; simp; ring
      have hWY := hW_Yτ E_τ χ_τ hbr_τ hreg_τ
      rw [hW_Vτ, hJ_exp, hWY, hY_exp] at hsec_split
      have hmul := congrArg (B.det * ·) hsec_split
      field_simp [he_ne, hB] at hmul ⊢
      linarith only [hmul]
    exact ht_nolin hdag_lin
  -- Step 2: Deduce `V = 0` on `Ioo a b`, then `J` scalar on `Ioo a b`, via `poly2_nonrelation_of_no_approxLinExp`
  have hS1_ae : ∀ᵐ t ∂(volume.restrict S),
      det2 (E_fn t) (V t) = 0 ∧
      ∃ E_t χ_t, B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t ∧
        scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (V t) 0 = det2 E_t (matApp (J t) E_t) :=
    hdet_zero_ae.and heq_S
  obtain ⟨N₁, hN1_sub, hN1_meas, hN1_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hS1_ae)
  let S₁ : Set ℝ := S \ N₁
  have hS1_meas : MeasurableSet S₁ := hS_meas.diff hN1_meas
  have hS1_sub : S₁ ⊆ Ioo a b := fun t ht => hS_sub ht.1
  have hS1_pos : 0 < volume S₁ := by
    have h1 : volume S ≤ volume S₁ + volume (S ∩ N₁) :=
      (measure_mono (fun x hx => by by_cases h : x ∈ N₁; exact Or.inr ⟨hx, h⟩; exact Or.inl ⟨hx, h⟩)).trans
        (measure_union_le _ _)
    have h2 : volume (S ∩ N₁) = 0 := by
      have : (volume.restrict S) N₁ = 0 := hN1_null
      rwa [Measure.restrict_apply hN1_meas, inter_comm] at this
    rw [h2, add_zero] at h1; exact lt_of_lt_of_le hS_pos h1
  have hS1_spec : ∀ t ∈ S₁,
      det2 (E_fn t) (V t) = 0 ∧
      ∃ E_t χ_t, B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t ∧
        scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (V t) 0 = det2 E_t (matApp (J t) E_t) := fun t ⟨htS, htn⟩ => by
    have h : ¬ (¬ _) := fun hn => htn (hN1_sub hn); push Not at h; exact h
  -- Denominator-free analytic `D_num` and `N_sq` on all of `Ioo a b`
  let D_num : ℝ → ℝ × ℝ := fun t => matApp B⁻¹ ((matApp B (deriv (C.Γ 0) t)).2, -(matApp B (deriv (C.Γ 0) t)).1)
  let N_sq : ℝ → ℝ := fun t => normSq2 (matApp B (deriv (C.Γ 0) t))
  have hY_ana : AnalyticOnNhd ℝ (deriv (C.Γ 0)) (Ioo a b) := fun s _ => (C.analytic 0 s trivial).deriv
  have hmat_ana : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) {f : ℝ → ℝ × ℝ}, AnalyticOnNhd ℝ f (Ioo a b) →
      AnalyticOnNhd ℝ (fun t => matApp M (f t)) (Ioo a b) := fun M {f} hf s hs => by
    have hf1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hf s hs)
    have hf2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hf s hs)
    exact analyticAt_prodMk
      ((analyticAt_const.mul hf1).add (analyticAt_const.mul hf2))
      ((analyticAt_const.mul hf1).add (analyticAt_const.mul hf2))
  have hBY_ana := hmat_ana B hY_ana
  have hDnum_ana : AnalyticOnNhd ℝ D_num (Ioo a b) := by
    have hsw : AnalyticOnNhd ℝ (fun t => ((matApp B (deriv (C.Γ 0) t)).2, -(matApp B (deriv (C.Γ 0) t)).1)) (Ioo a b) :=
      fun s hs => analyticAt_prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hBY_ana s hs))
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hBY_ana s hs)).neg)
    exact hmat_ana B⁻¹ hsw
  have hNsq_ana : AnalyticOnNhd ℝ N_sq (Ioo a b) := fun s hs =>
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hBY_ana s hs)).pow 2).add
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hBY_ana s hs)).pow 2)
  have hdet_ana : ∀ {f g : ℝ → ℝ × ℝ}, AnalyticOnNhd ℝ f (Ioo a b) → AnalyticOnNhd ℝ g (Ioo a b) →
      AnalyticOnNhd ℝ (fun t => det2 (f t) (g t)) (Ioo a b) := fun {f g} hf hg s hs =>
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hf s hs)).mul
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hg s hs))).sub
    ((((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hf s hs)).mul
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hg s hs)))
  have hD0_eq_num : ∀ t : ℝ, deriv (C.Γ 0) t ≠ 0 →
      N_sq t ≠ 0 ∧ curveCompSeq B C 0 t = (N_sq t)⁻¹ • D_num t := fun t hYne => by
    have hBY_ne : matApp B (deriv (C.Γ 0) t) ≠ 0 := fun h0 => hYne (by
      have hinv := matApp_inv_matApp hB (deriv (C.Γ 0) t); rw [h0] at hinv
      exact (by simpa [matApp] using hinv : (0, 0) = deriv (C.Γ 0) t).symm)
    have hnsq_ne : N_sq t ≠ 0 := (normSq2_pos_of_ne_zero hBY_ne).ne'
    refine ⟨hnsq_ne, ?_⟩
    unfold curveCompSeq frameComp eucComp; dsimp only [D_num, N_sq]
    rw [← matApp_smul]; congr 1; apply Prod.ext <;> simp [div_eq_inv_mul]
  have hpoly : ∀ {a₀ a₁ a₂ : ℝ → ℝ},
      AnalyticOnNhd ℝ a₀ (Ioo a b) → AnalyticOnNhd ℝ a₁ (Ioo a b) → AnalyticOnNhd ℝ a₂ (Ioo a b) →
      (∀ t ∈ S₁, a₂ t * (curveC B C t) ^ 2 + a₁ t * curveC B C t + a₀ t = 0) →
      ∀ t ∈ Ioo a b, a₂ t = 0 ∧ a₁ t = 0 ∧ a₀ t = 0 := fun ha₀ ha₁ ha₂ hrel =>
    poly2_nonrelation_of_no_approxLinExp (c := curveC B C) (c_dag := curveCDag B C)
      (measurable_curveC B C) (hae_dag.mono fun _ h => ⟨h.1, h.2.1⟩) hS1_meas hS1_sub hS1_pos ha₀ ha₁ ha₂ hrel
  -- (2a) `V t = (0, 0)` on `Ioo a b`
  have hV_poly := hpoly (a₀ := fun t => det2 (D_num t) (V t))
    (a₁ := fun t => N_sq t * det2 (deriv (C.Γ 0) t) (V t)) (a₂ := fun _ => 0)
    (hdet_ana hDnum_ana hV_ana) (hNsq_ana.mul (hdet_ana hY_ana hV_ana))
    (fun _ _ => analyticAt_const) (fun t ht => by
      obtain ⟨hdet0, E_t, χ_t, hbr_t, hreg_t, _⟩ := hS1_spec t ht
      have hYt_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
      obtain ⟨hnsq_ne, hD0_num⟩ := hD0_eq_num t hYt_ne
      have hEt_cram : E_fn t = curveCompSeq B C 0 t + curveC B C t • deriv (C.Γ 0) t := by
        dsimp only [E_fn]
        rw [(curveC_eq_of_regular hB C hbr_t hreg_t).1, (curveC_eq_of_regular hB C hbr_t hreg_t).2]
        exact (frameComp_det2_and_cramer hB hYt_ne hbr_t).2
      rw [hEt_cram, hD0_num] at hdet0
      unfold det2 at hdet0 ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul, zero_add] at hdet0 ⊢
      field_simp [hnsq_ne] at hdet0 ⊢
      linear_combination hdet0)
  have hV_zero_S1 : ∀ t ∈ S₁, V t = (0, 0) := fun t ht => by
    obtain ⟨_, E_t, χ_t, hbr_t, _, _⟩ := hS1_spec t ht
    have hYt_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
    obtain ⟨hnsq_ne, hD0_num⟩ := hD0_eq_num t hYt_ne
    have h0 := hV_poly t (hS1_sub ht)
    have hdetY : det2 (deriv (C.Γ 0) t) (V t) = 0 := (mul_eq_zero.mp h0.2.1).resolve_left hnsq_ne
    have hdetD : det2 (curveCompSeq B C 0 t) (V t) = 0 := by
      rw [hD0_num]; unfold det2 at h0 ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (N_sq t)⁻¹ * h0.2.2
    have hbasis : det2 (curveCompSeq B C 0 t) (deriv (C.Γ 0) t) ≠ 0 := by
      have h1 : B.det * det2 (curveCompSeq B C 0 t) (deriv (C.Γ 0) t) = 1 :=
        (frameComp_det2_and_cramer hB hYt_ne hbr_t).1
      intro h0'; rw [h0', mul_zero] at h1; norm_num at h1
    exact vec_eq_zero_of_det2_basis hbasis hdetD hdetY
  have hV_zero : ∀ t ∈ Ioo a b, V t = (0, 0) := fun t ht =>
    Prod.ext
      (analyticOnNhd_eq_zero_of_pos_measure
        (fun s hs => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hV_ana s hs))
        hS1_meas hS1_sub hS1_pos (fun s hs => congrArg Prod.fst (hV_zero_S1 s hs)) t ht)
      (analyticOnNhd_eq_zero_of_pos_measure
        (fun s hs => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hV_ana s hs))
        hS1_meas hS1_sub hS1_pos (fun s hs => congrArg Prod.snd (hV_zero_S1 s hs)) t ht)
  -- (2b) `J` is scalar on `Ioo a b`
  have hJ_app_ana : ∀ {f : ℝ → ℝ × ℝ}, AnalyticOnNhd ℝ f (Ioo a b) →
      AnalyticOnNhd ℝ (fun t => matApp (J t) (f t)) (Ioo a b) := fun {f} hf s hs => by
    have hf1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hf s hs)
    have hf2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hf s hs)
    exact analyticAt_prodMk
      (((hJ_ana 0 0 s hs).mul hf1).add ((hJ_ana 0 1 s hs).mul hf2))
      (((hJ_ana 1 0 s hs).mul hf1).add ((hJ_ana 1 1 s hs).mul hf2))
  have hJ_poly := hpoly
    (a₀ := fun t => det2 (D_num t) (matApp (J t) (D_num t)))
    (a₁ := fun t => N_sq t * (det2 (D_num t) (matApp (J t) (deriv (C.Γ 0) t)) +
      det2 (deriv (C.Γ 0) t) (matApp (J t) (D_num t))))
    (a₂ := fun t => (N_sq t) ^ 2 * det2 (deriv (C.Γ 0) t) (matApp (J t) (deriv (C.Γ 0) t)))
    (hdet_ana hDnum_ana (hJ_app_ana hDnum_ana))
    (hNsq_ana.mul ((hdet_ana hDnum_ana (hJ_app_ana hY_ana)).add (hdet_ana hY_ana (hJ_app_ana hDnum_ana))))
    ((hNsq_ana.pow 2).mul (hdet_ana hY_ana (hJ_app_ana hY_ana)))
    (fun t ht => by
      obtain ⟨_, E_t, χ_t, hbr_t, hreg_t, hW_eq⟩ := hS1_spec t ht
      have hYt_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
      obtain ⟨hnsq_ne, hD0_num⟩ := hD0_eq_num t hYt_ne
      have hW0 : scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (0, 0) 0 = 0 := by
        have h := (scheduleSignedSecant_summable_and_linear hA hB hreg_t hbr_t).2 (0, 0) (0, 0) 0 0 0 0
        simp only [zero_smul, add_zero, zero_mul] at h
        exact h
      rw [hV_zero_S1 t ht, hW0] at hW_eq
      have hEt_cram : E_t = (N_sq t)⁻¹ • D_num t + curveC B C t • deriv (C.Γ 0) t := by
        rw [← hD0_num, (curveC_eq_of_regular hB C hbr_t hreg_t).2]
        exact (frameComp_det2_and_cramer hB hYt_ne hbr_t).2
      rw [hEt_cram] at hW_eq
      have hW_eq' := hW_eq.symm
      unfold det2 matApp at hW_eq' ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hW_eq' ⊢
      field_simp [hnsq_ne] at hW_eq' ⊢
      linear_combination hW_eq')
  have hJ_S1 : ∀ t ∈ S₁, J t 0 1 = 0 ∧ J t 1 0 = 0 ∧ J t 0 0 - J t 1 1 = 0 := fun t ht => by
    obtain ⟨_, E_t, χ_t, hbr_t, _, _⟩ := hS1_spec t ht
    have hYt_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
    obtain ⟨hnsq_ne, hD0_num⟩ := hD0_eq_num t hYt_ne
    have h0 := hJ_poly t (hS1_sub ht)
    have hYY : det2 (deriv (C.Γ 0) t) (matApp (J t) (deriv (C.Γ 0) t)) = 0 :=
      (mul_eq_zero.mp h0.1).resolve_left (pow_ne_zero 2 hnsq_ne)
    have hcross : det2 (D_num t) (matApp (J t) (deriv (C.Γ 0) t)) +
        det2 (deriv (C.Γ 0) t) (matApp (J t) (D_num t)) = 0 :=
      (mul_eq_zero.mp h0.2.1).resolve_left hnsq_ne
    have hbasis : det2 (D_num t) (deriv (C.Γ 0) t) ≠ 0 := by
      have h1 : B.det * det2 (curveCompSeq B C 0 t) (deriv (C.Γ 0) t) = 1 :=
        (frameComp_det2_and_cramer hB hYt_ne hbr_t).1
      rw [hD0_num] at h1
      intro h0'; unfold det2 at h0' h1; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
      have : (N_sq t)⁻¹ * ((D_num t).1 * (deriv (C.Γ 0) t).2 - (D_num t).2 * (deriv (C.Γ 0) t).1) = 0 := by
        rw [h0', mul_zero]
      have h2 : B.det * ((N_sq t)⁻¹ * ((D_num t).1 * (deriv (C.Γ 0) t).2 - (D_num t).2 * (deriv (C.Γ 0) t).1)) = 1 := by
        linarith only [h1]
      rw [this, mul_zero] at h2; norm_num at h2
    obtain ⟨h01, h10, hdiag⟩ := mat_scalar_of_quad_basis hbasis h0.2.2 hYY hcross
    exact ⟨h01, h10, sub_eq_zero.mpr hdiag⟩
  have h01 := analyticOnNhd_eq_zero_of_pos_measure (hJ_ana 0 1) hS1_meas hS1_sub hS1_pos (fun s hs => (hJ_S1 s hs).1)
  have h10 := analyticOnNhd_eq_zero_of_pos_measure (hJ_ana 1 0) hS1_meas hS1_sub hS1_pos (fun s hs => (hJ_S1 s hs).2.1)
  have hdg := analyticOnNhd_eq_zero_of_pos_measure ((hJ_ana 0 0).sub (hJ_ana 1 1)) hS1_meas hS1_sub hS1_pos (fun s hs => (hJ_S1 s hs).2.2)
  exact fun t ht => ⟨hV_zero t ht, h01 t ht, h10 t ht, sub_eq_zero.mp (hdg t ht)⟩

end SmallParameterStandardMap.Rigidity.R09
