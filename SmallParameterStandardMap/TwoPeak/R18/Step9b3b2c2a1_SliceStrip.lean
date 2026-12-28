module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2c1_ProbeSliceDecomp

@[expose] public section

/-!
# `R18` Step 9b3b2c2a1. Pair collision bounds and the higher peak band estimate
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

/-! ## 1. Exact `condFinEnt` Swap to `axisSubLaw` & Generic `k = 1` Slice-Mixture Strip Bound -/

/-- Exact identification of `(w, dyadicFloor m y)` sub-cell conditional entropy with
`condFinEnt (axisSubLaw SL τ s m d S)` (explicitly rewriting `(liftShiftZ (τ x) x).1 0 = x.1 (τ x)`). -/
lemma condFinEnt_swap_eq_axisSubLaw {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {τ : LiftState Torus → ℤ} (hτ : Measurable τ) (s : Fin 4) (m d : ℕ)
    {S : Set (LiftState Torus)} (hS_pos : 0 < SL.ν S) (hS_lt : SL.ν S < ⊤) :
    let μ : Measure (LiftState Torus) := (SL.ν S)⁻¹ • SL.ν.restrict S
    let y_fn : LiftState Torus → ℝ := fun x => (signedAxisCoord F k_s s (x.1 (τ x))).1
    let w_fn : LiftState Torus → ℝ := fun x => sheetTransCoord F k_s s (x.1 (τ x))
    condFinEnt (μ.map (fun x => ((w_fn x, dyadicFloor m (y_fn x)), dyadicFloorSub m d (y_fn x)))) =
      condFinEnt (axisSubLaw SL τ s m d S) := by
  intro μ y_fn w_fn
  have _hPμ : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hS_pos.ne' hS_lt.ne⟩
  have hm_ev : Measurable fun x : LiftState Torus => x.1 (τ x) := by
    intro A hA
    have heq : (fun x : LiftState Torus => x.1 (τ x)) ⁻¹' A =
        ⋃ t : ℤ, τ ⁻¹' {t} ∩ (fun x : LiftState Torus => x.1 t) ⁻¹' A := by ext x; simp
    rw [heq]; exact MeasurableSet.iUnion fun t =>
      (hτ (measurableSet_singleton t)).inter (((measurable_pi_apply t).comp measurable_fst) hA)
  have hm_y : Measurable y_fn := measurable_fst.comp ((measurable_signedAxisCoord F k_s s).comp hm_ev)
  have hm_w : Measurable w_fn := (measurable_sheetTransCoord F k_s s).comp hm_ev
  have hm1 : Measurable fun x : LiftState Torus => (dyadicFloor m (y_fn x), w_fn x) :=
    ((measurable_dyadicFloor m).comp hm_y).prodMk hm_w
  have hm2 : Measurable fun x : LiftState Torus => dyadicFloorSub m d (y_fn x) :=
    (measurable_dyadicFloorSub m d).comp hm_y
  have hswap := condFinEnt_map_fst_inj_ae μ hm1 hm2 measurable_swap measurable_swap (ae_of_all _ fun _ => rfl)
  have hmap_eq : μ.map (fun x => ((dyadicFloor m (y_fn x), w_fn x), dyadicFloorSub m d (y_fn x))) =
      axisSubLaw SL τ s m d S := by
    unfold axisSubLaw; congr 1; funext x
    have hsh : (liftShiftZ (τ x) x).1 0 = x.1 (τ x) := by simp [liftShiftZ]
    simp only [y_fn, w_fn, signedAxisCoord, hsh]
  rw [← hmap_eq]; exact hswap

/-- Generic `2`-copy (`k = 1`) strip-collision probability bound for a finite disjoint slice-product
mixture with linear-ceiling depth `n_of a t = ⌈(a_lin a + c * t) / log 2⌉`. -/
lemma sliceMixture_pair_strip_le_of_window_deficiency {X α : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [Countable α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν_ref : Measure X) [SFinite ν_ref]
    (F : Finset α)
    (S : α → Set X) (I : α → Set ℝ)
    (hS_m : ∀ a ∈ F, MeasurableSet (S a))
    (hI_m : ∀ a ∈ F, MeasurableSet (I a))
    (hS_disj : ∀ a₁ ∈ F, ∀ a₂ ∈ F, a₁ ≠ a₂ → Disjoint (S a₁) (S a₂))
    (hS_pos : ∀ a ∈ F, 0 < ν_ref (S a)) (hS_lt : ∀ a ∈ F, ν_ref (S a) < ⊤)
    (hI_lt : ∀ a ∈ F, volume (I a) < ⊤)
    (hZ_pos : 0 < ∑ a ∈ F, ν_ref (S a) * volume (I a))
    (idxOf : X → α) (hidx_m : Measurable idxOf)
    (hidx_eq : ∀ a ∈ F, ∀ x ∈ S a, idxOf x = a)
    (w_of y_of : α → X → ℝ) (hw_m : ∀ a, Measurable (w_of a)) (hy_m : ∀ a, Measurable (y_of a))
    (n_of : α → ℝ → ℕ) (hn_m : ∀ a, Measurable (n_of a))
    (n_lo n_hi : α → ℕ) (r : ℕ) {c_slope : ℝ} (hc_pos : 0 < c_slope)
    {c : ℝ} (hc : |c| = c_slope) (a_lin : α → ℝ)
    (hn_spec : ∀ a ∈ F, ∀ t ∈ I a,
      0 < a_lin a + c * t ∧
      n_of a t = Nat.ceil ((a_lin a + c * t) / Real.log 2) ∧
      n_lo a ≤ n_of a t ∧ n_of a t ≤ n_hi a - r)
    {η δ_s E_tot : ℝ} (hη : 0 < η) (hδ : 0 < δ_s) (_hE_nn : 0 ≤ E_tot)
    (hE_bd : let Z_tot := ∑ a ∈ F, ν_ref (S a) * volume (I a)
      (Z_tot.toReal)⁻¹ * ∑ a ∈ F, (ν_ref (S a)).toReal *
        (∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
          ((r : ℝ) * Real.log 2 - condFinEnt
            (((ν_ref (S a))⁻¹ • ν_ref.restrict (S a)).map
              (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r (y_of a x)))))) ≤ E_tot) :
    let Dom : Set (X × ℝ) := ⋃ a ∈ F, S a ×ˢ I a
    let Z_tot : ℝ≥0∞ := ∑ a ∈ F, ν_ref (S a) * volume (I a)
    let P_law : Measure (X × ℝ) := Z_tot⁻¹ • (ν_ref.prod volume).restrict Dom
    let Φ : X × ℝ → α × ℝ × ℝ × ℤ := fun q =>
      (idxOf q.1, q.2, w_of (idxOf q.1) q.1, dyadicFloor (n_of (idxOf q.1) q.2) (y_of (idxOf q.1) q.1))
    let _ : IsProbabilityMeasure P_law := ⟨by
      dsimp only [P_law, Dom, Z_tot]
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        measure_biUnion_finset (f := fun a => S a ×ˢ I a) (fun a₁ ha₁ a₂ ha₂ hne =>
          disjoint_left.mpr fun q h1 h2 => (hS_disj a₁ ha₁ a₂ ha₂ hne).le_bot ⟨h1.1, h2.1⟩)
          (fun a ha => (hS_m a ha).prod (hI_m a ha))]
      simp_rw [Measure.prod_prod]
      have hZ_lt : (∑ a ∈ F, ν_ref (S a) * volume (I a)) < ⊤ :=
        ENNReal.sum_lt_top.mpr fun a ha => ENNReal.mul_lt_top (hS_lt a ha) (hI_lt a ha)
      exact ENNReal.inv_mul_cancel hZ_pos.ne' hZ_lt.ne⟩
    (((P_law.map Φ) ⊗ₘ condCopyListKernel P_law Φ 2)
      { p | |dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 0).1) -
        dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 1).1)| ≤ 4 * η }).toReal ≤
      8 * η + 2 * δ_s +
        (4 * (2 : ℝ) ^ (-(r : ℤ)) + 2 * Real.sqrt ((Real.log 2 / c_slope) * E_tot)) / min 1 δ_s := by
  intro Dom Z_tot P_law Φ _hP_law
  have hZ_lt : Z_tot < ⊤ :=
    ENNReal.sum_lt_top.mpr fun a ha => ENNReal.mul_lt_top (hS_lt a ha) (hI_lt a ha)
  have hZ_toR_pos : 0 < Z_tot.toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_lt.ne
  let Λ_2 : Measure ((α × ℝ × ℝ × ℤ) × (Fin 2 → X × ℝ)) := (P_law.map Φ) ⊗ₘ condCopyListKernel P_law Φ 2
  let E_st : Set ((α × ℝ × ℝ × ℤ) × (Fin 2 → X × ℝ)) :=
    { p | |dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 0).1) -
      dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 1).1)| ≤ 4 * η }
  have hE_m : MeasurableSet E_st := by
    have hm_coord : ∀ l : Fin 2, Measurable fun p : (α × ℝ × ℝ × ℤ) × (Fin 2 → X × ℝ) =>
        dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 l).1) := fun l => by
      intro s hs
      have heq : (fun p : (α × ℝ × ℝ × ℤ) × (Fin 2 → X × ℝ) =>
            dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 l).1)) ⁻¹' s =
          ⋃ a : α, ⋃ m : ℕ, ((fun p : (α × ℝ × ℝ × ℤ) × (Fin 2 → X × ℝ) => p.1.1) ⁻¹' {a}) ∩
            ((fun p : (α × ℝ × ℝ × ℤ) × (Fin 2 → X × ℝ) => n_of a p.1.2.1) ⁻¹' {m}) ∩
            ((fun p : (α × ℝ × ℝ × ℤ) × (Fin 2 → X × ℝ) => dyadicFloorRescale m (y_of a (p.2 l).1)) ⁻¹' s) := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
        (((measurable_fst.comp measurable_fst) (measurableSet_singleton a)).inter
          (((hn_m a).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))) (measurableSet_singleton m))).inter
          (((measurable_dyadicFloorRescale m).comp ((hy_m a).comp
            (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)))) hs)
    exact measurableSet_le (continuous_abs.measurable.comp ((hm_coord 0).sub (hm_coord 1))) measurable_const
  have hdis := sliceMixture_condCopyList_lintegral ν_ref F S I hS_m hI_m hS_disj hS_pos hS_lt
    hI_lt idxOf hidx_m hidx_eq w_of y_of hw_m hy_m n_of hn_m hZ_pos 1 (f := E_st.indicator 1)
    (measurable_const.indicator hE_m)
  dsimp only at hdis
  rw [lintegral_indicator_one hE_m] at hdis
  let D_am : α → ℕ → ℝ := fun a m =>
    (r : ℝ) * Real.log 2 - condFinEnt
      (((ν_ref (S a))⁻¹ • ν_ref.restrict (S a)).map
        (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r (y_of a x))))
  have hD_nn : ∀ a ∈ F, ∀ m, 0 ≤ D_am a m := fun a ha m => by
    have _hPa : IsProbabilityMeasure ((ν_ref (S a))⁻¹ • ν_ref.restrict (S a)) := ⟨by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel (hS_pos a ha).ne' (hS_lt a ha).ne⟩
    have hm_map : Measurable fun x : X => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r (y_of a x)) :=
      ((hw_m a).prodMk ((measurable_dyadicFloor m).comp (hy_m a))).prodMk ((measurable_dyadicFloorSub m r).comp (hy_m a))
    have _hPρ : IsProbabilityMeasure (((ν_ref (S a))⁻¹ • ν_ref.restrict (S a)).map
        (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r (y_of a x)))) :=
      ⟨by rw [Measure.map_apply hm_map MeasurableSet.univ]; exact measure_univ⟩
    have hle := (condFinEnt_le_finEnt (((ν_ref (S a))⁻¹ • ν_ref.restrict (S a)).map
        (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r (y_of a x))))).trans (finEnt_le_log_card _)
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle
    exact sub_nonneg.mpr hle
  let B_am : α → ℕ → ℝ := fun a m =>
    8 * η + 2 * δ_s + (4 * (2 : ℝ) ^ (-(r : ℤ)) + 2 * Real.sqrt (D_am a m)) / min 1 δ_s
  have hB_nn : ∀ a ∈ F, ∀ m, 0 ≤ B_am a m := fun a ha m => by
    have hmin_pos : 0 < min 1 δ_s := lt_min zero_lt_one hδ
    have : 0 ≤ D_am a m := hD_nn a ha m; dsimp only [B_am]; positivity
  have hslice_pt : ∀ a, ∀ ha : a ∈ F, ∀ t ∈ I a,
      (let μ_a : Measure X := (ν_ref (S a))⁻¹ • ν_ref.restrict (S a)
       let _ : IsProbabilityMeasure μ_a := ⟨by
         dsimp only [μ_a]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
         exact ENNReal.inv_mul_cancel (hS_pos a ha).ne' (hS_lt a ha).ne⟩
       let ψ : X → ℝ × ℤ := fun x => (w_of a x, dyadicFloor (n_of a t) (y_of a x))
       ∫⁻ φ, ∫⁻ v, E_st.indicator 1 ((a, t, φ), fun i => (v i, t))
         ∂(condCopyListKernel μ_a ψ 2 φ) ∂(μ_a.map ψ)) ≤ ENNReal.ofReal (B_am a (n_of a t)) := fun a ha t _ => by
    dsimp only
    set m := n_of a t
    set μ_a : Measure X := (ν_ref (S a))⁻¹ • ν_ref.restrict (S a)
    have _hPa : IsProbabilityMeasure μ_a := ⟨by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel (hS_pos a ha).ne' (hS_lt a ha).ne⟩
    let ψ_m : X → ℝ × ℤ := fun x => (w_of a x, dyadicFloor m (y_of a x))
    let E_am : Set ((ℝ × ℤ) × (Fin 2 → X)) :=
      { p | |dyadicFloorRescale m (y_of a (p.2 0)) - dyadicFloorRescale m (y_of a (p.2 1))| ≤ 4 * η }
    have hEam_m : MeasurableSet E_am :=
      measurableSet_le (continuous_abs.measurable.comp
        (((measurable_dyadicFloorRescale m).comp ((hy_m a).comp ((measurable_pi_apply 0).comp measurable_snd))).sub
         ((measurable_dyadicFloorRescale m).comp ((hy_m a).comp ((measurable_pi_apply 1).comp measurable_snd)))))
        measurable_const
    have hcomp_eq : (∫⁻ φ, ∫⁻ v, E_st.indicator 1 ((a, t, φ), fun i => (v i, t))
          ∂(condCopyListKernel μ_a ψ_m 2 φ) ∂(μ_a.map ψ_m)) =
        ((μ_a.map ψ_m) ⊗ₘ condCopyListKernel μ_a ψ_m 2) E_am := by
      have hind_eq : ∀ (φ : ℝ × ℤ) (v : Fin 2 → X), E_st.indicator (fun _ => (1 : ℝ≥0∞)) ((a, t, φ), fun i : Fin 2 => (v i, t)) = E_am.indicator (fun _ => (1 : ℝ≥0∞)) (φ, v) :=
        fun φ v => by
          by_cases hp : (φ, v) ∈ E_am
          · have hp' : ((a, t, φ), fun i : Fin 2 => (v i, t)) ∈ E_st := hp; simp [hp, hp']
          · have hp' : ((a, t, φ), fun i : Fin 2 => (v i, t)) ∉ E_st := hp; simp [hp, hp']
      rw [← lintegral_indicator_one (μ := ((μ_a.map ψ_m) ⊗ₘ condCopyListKernel μ_a ψ_m 2)) hEam_m,
        Measure.lintegral_compProd (f := E_am.indicator 1) (measurable_const.indicator hEam_m)]
      exact lintegral_congr fun φ => lintegral_congr fun v => hind_eq φ v
    rw [hcomp_eq]
    have hbd := slice_strip_prob_le_of_condFinEnt μ_a (hw_m a) (hy_m a) m r 1 (by decide : (0 : Fin 2) ≠ 1) hη hδ
    dsimp only at hbd
    have hbd' : (((μ_a.map ψ_m) ⊗ₘ condCopyListKernel μ_a ψ_m 2) E_am).toReal ≤ B_am a m := by
      have hrw1 : (2 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) = 4 * (2 : ℝ) ^ (-(r : ℤ)) := by norm_num
      have hrw2 : ((1 + 1 : ℕ) : ℝ) * D_am a m / 2 = D_am a m := by norm_num
      dsimp only [B_am]; rw [← hrw1, ← hrw2]; exact hbd
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hbd'
  have hinner_le : ∀ a, ∀ ha : a ∈ F,
      ∫⁻ t in I a,
        (let μ_a : Measure X := (ν_ref (S a))⁻¹ • ν_ref.restrict (S a)
         let _ : IsProbabilityMeasure μ_a := ⟨by
           dsimp only [μ_a]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
           exact ENNReal.inv_mul_cancel (hS_pos a ha).ne' (hS_lt a ha).ne⟩
         let ψ : X → ℝ × ℤ := fun x => (w_of a x, dyadicFloor (n_of a t) (y_of a x))
         ∫⁻ φ, ∫⁻ v, E_st.indicator 1 ((a, t, φ), fun i => (v i, t))
           ∂(condCopyListKernel μ_a ψ 2 φ) ∂(μ_a.map ψ)) ∂volume ≤
        ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
          volume (I a ∩ { t : ℝ | n_of a t = m }) * ENNReal.ofReal (B_am a m) := fun a ha => by
    have hpart : I a = ⋃ m ∈ Finset.Icc (n_lo a) (n_hi a - r), (I a ∩ { t : ℝ | n_of a t = m }) := by
      ext t; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_Icc]
      exact ⟨fun ht => ⟨n_of a t, ⟨(hn_spec a ha t ht).2.2.1, (hn_spec a ha t ht).2.2.2⟩, ht, rfl⟩,
        fun ⟨_, _, ht, _⟩ => ht⟩
    calc ∫⁻ t in I a, _ ∂volume
        ≤ ∫⁻ t in I a, ENNReal.ofReal (B_am a (n_of a t)) ∂volume :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (hI_m a ha) (hslice_pt a ha))
      _ = ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
            ∫⁻ t in (I a ∩ { t : ℝ | n_of a t = m }), ENNReal.ofReal (B_am a (n_of a t)) ∂volume := by
          conv_lhs => rw [hpart]
          exact lintegral_biUnion_finset (t := fun m => I a ∩ { t : ℝ | n_of a t = m })
            (fun m₁ _ m₂ _ hne => disjoint_left.mpr fun t h1 h2 => hne (h1.2.symm.trans h2.2))
            (fun m _ => (hI_m a ha).inter ((hn_m a) (measurableSet_singleton m))) _
      _ = ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
            volume (I a ∩ { t : ℝ | n_of a t = m }) * ENNReal.ofReal (B_am a m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hcongr : ∀ t ∈ I a ∩ { t : ℝ | n_of a t = m },
              ENNReal.ofReal (B_am a (n_of a t)) = ENNReal.ofReal (B_am a m) := fun t ht => by rw [ht.2]
          have hm₁ : MeasurableSet (I a ∩ { t : ℝ | n_of a t = m }) := (hI_m a ha).inter ((hn_m a) (measurableSet_singleton m))
          rw [setLIntegral_congr_fun hm₁ hcongr,
            setLIntegral_const, mul_comm]
  have hΛ_le_e : Λ_2 E_st ≤ Z_tot⁻¹ * ∑ a ∈ F, ν_ref (S a) *
      ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
        volume (I a ∩ { t : ℝ | n_of a t = m }) * ENNReal.ofReal (B_am a m) := by
    rw [show Λ_2 E_st = _ from hdis]
    exact mul_le_mul_right (Finset.sum_le_sum fun a ha => by
      simp only [ha, dite_true]; exact mul_le_mul_right (hinner_le a ha) _) _
  have hrhs_ne_top : Z_tot⁻¹ * ∑ a ∈ F, ν_ref (S a) *
      ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
        volume (I a ∩ { t : ℝ | n_of a t = m }) * ENNReal.ofReal (B_am a m) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ_pos.ne') (ENNReal.sum_ne_top.mpr fun a ha => ?_)
    refine ENNReal.mul_ne_top (hS_lt a ha).ne (ENNReal.sum_ne_top.mpr fun m _ => ?_)
    exact ENNReal.mul_ne_top (lt_of_le_of_lt (measure_mono inter_subset_left) (hI_lt a ha)).ne ENNReal.ofReal_ne_top
  have htoR := ENNReal.toReal_mono hrhs_ne_top hΛ_le_e
  let Sig : Finset (Σ a : α, ℕ) := F.sigma fun a => Finset.Icc (n_lo a) (n_hi a - r)
  let w_sig : (Σ a : α, ℕ) → ℝ := fun p =>
    Z_tot.toReal⁻¹ * (ν_ref (S p.1)).toReal * (volume (I p.1 ∩ { t : ℝ | n_of p.1 t = p.2 })).toReal
  have hw_nn : ∀ p ∈ Sig, 0 ≤ w_sig p := fun p _ => by dsimp only [w_sig]; positivity
  have hsum_w : ∑ p ∈ Sig, w_sig p = 1 := by
    rw [Finset.sum_sigma]
    have hvol_sum : ∀ a ∈ F, ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
        (volume (I a ∩ { t : ℝ | n_of a t = m })).toReal = (volume (I a)).toReal := fun a ha => by
      have hpart : I a = ⋃ m ∈ Finset.Icc (n_lo a) (n_hi a - r), (I a ∩ { t : ℝ | n_of a t = m }) := by
        ext t; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_Icc]
        exact ⟨fun ht => ⟨n_of a t, ⟨(hn_spec a ha t ht).2.2.1, (hn_spec a ha t ht).2.2.2⟩, ht, rfl⟩,
          fun ⟨_, _, ht, _⟩ => ht⟩
      have hmeas_sum : volume (I a) = ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
          volume (I a ∩ { t : ℝ | n_of a t = m }) := by
        conv_lhs => rw [hpart]
        exact measure_biUnion_finset (f := fun m => I a ∩ { t : ℝ | n_of a t = m })
          (fun m₁ _ m₂ _ hne => disjoint_left.mpr fun t h1 h2 => hne (h1.2.symm.trans h2.2))
          (fun m _ => (hI_m a ha).inter ((hn_m a) (measurableSet_singleton m)))
      rw [hmeas_sum, ENNReal.toReal_sum fun m _ =>
        (lt_of_le_of_lt (measure_mono inter_subset_left) (hI_lt a ha)).ne]
    calc ∑ a ∈ F, ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r), w_sig ⟨a, m⟩
        = Z_tot.toReal⁻¹ * ∑ a ∈ F, (ν_ref (S a)).toReal *
            ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r), (volume (I a ∩ { t : ℝ | n_of a t = m })).toReal := by
          simp_rw [w_sig, mul_assoc, ← Finset.mul_sum]
      _ = Z_tot.toReal⁻¹ * ∑ a ∈ F, (ν_ref (S a)).toReal * (volume (I a)).toReal := by
          congr 1; exact Finset.sum_congr rfl fun a ha => by rw [hvol_sum a ha]
      _ = Z_tot.toReal⁻¹ * Z_tot.toReal := by
          congr 1; dsimp only [Z_tot]
          rw [ENNReal.toReal_sum fun a ha => (ENNReal.mul_lt_top (hS_lt a ha) (hI_lt a ha)).ne]
          exact Finset.sum_congr rfl fun a _ => (ENNReal.toReal_mul).symm
      _ = 1 := inv_mul_cancel₀ hZ_toR_pos.ne'
  have hrhs_eq : (Z_tot⁻¹ * ∑ a ∈ F, ν_ref (S a) *
      ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
        volume (I a ∩ { t : ℝ | n_of a t = m }) * ENNReal.ofReal (B_am a m)).toReal =
      ∑ p ∈ Sig, w_sig p * B_am p.1 p.2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_sum fun a ha => ENNReal.mul_ne_top (hS_lt a ha).ne
        (ENNReal.sum_ne_top.mpr fun m _ => ENNReal.mul_ne_top
          (lt_of_le_of_lt (measure_mono inter_subset_left) (hI_lt a ha)).ne ENNReal.ofReal_ne_top),
      Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun m _ => ENNReal.mul_ne_top
        (lt_of_le_of_lt (measure_mono inter_subset_left) (hI_lt a ha)).ne ENNReal.ofReal_ne_top,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hB_nn a ha m)]
    dsimp only [w_sig]; ring
  rw [hrhs_eq] at htoR
  have hsqrt_bd : ∑ p ∈ Sig, w_sig p * Real.sqrt (D_am p.1 p.2) ≤
      Real.sqrt ((Real.log 2 / c_slope) * E_tot) := by
    refine (sum_weighted_sqrt_le Sig hw_nn (fun p hp => hD_nn p.1 (Finset.mem_sigma.mp hp).1 p.2) hsum_w.le).trans ?_
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_sigma]
    have hvol_le : ∀ a ∈ F, ∀ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
        (volume (I a ∩ { t : ℝ | n_of a t = m })).toReal ≤ Real.log 2 / c_slope := fun a ha m _ => by
      have hset : I a ∩ { t : ℝ | n_of a t = m } =
          I a ∩ { t : ℝ | Nat.ceil ((a_lin a + c * t) / Real.log 2) = m } := by
        ext t; simp only [mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨ht, hn⟩ => ⟨ht, (hn_spec a ha t ht).2.1 ▸ hn⟩,
          fun ⟨ht, hn⟩ => ⟨ht, (hn_spec a ha t ht).2.1.trans hn⟩⟩
      rw [hset]
      rcases le_or_gt 0 c with h | h
      · rw [abs_of_nonneg h] at hc
        rw [← hc]
        exact volume_preimage_ceil_linear_le (hc_pos.trans_eq hc.symm) (fun t ht => (hn_spec a ha t ht).1) m
      rw [abs_of_neg h] at hc
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsub : I a ∩ { t : ℝ | Nat.ceil ((a_lin a + c * t) / Real.log 2) = m } ⊆
          Ico ((a_lin a - m * Real.log 2) / c_slope) ((a_lin a - (m - 1 : ℝ) * Real.log 2) / c_slope) := by
        rintro t ⟨ht, hceil⟩
        have hpos := (hn_spec a ha t ht).1
        have hl := Nat.le_ceil ((a_lin a + c * t) / Real.log 2)
        have hu := Nat.ceil_lt_add_one (div_pos hpos hlog).le
        rw [hceil] at hl hu
        have hl' := (div_le_iff₀ hlog).mp hl
        have hu' : (m - 1 : ℝ) * Real.log 2 < a_lin a + c * t :=
          (lt_div_iff₀ hlog).mp (by linarith)
        exact ⟨(div_le_iff₀ hc_pos).mpr (by rw [← hc]; linarith),
          (lt_div_iff₀ hc_pos).mpr (by rw [← hc]; linarith)⟩
      have hv := ENNReal.toReal_mono (measure_Ico_lt_top (μ := (volume : Measure ℝ))).ne (measure_mono hsub)
      rw [Real.volume_Ico, ← sub_div, show a_lin a - (m - 1 : ℝ) * Real.log 2 -
        (a_lin a - m * Real.log 2) = Real.log 2 by ring, ENNReal.toReal_ofReal (div_pos hlog hc_pos).le] at hv
      exact hv
    calc ∑ a ∈ F, ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r), w_sig ⟨a, m⟩ * D_am a m
        ≤ ∑ a ∈ F, ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r),
            Z_tot.toReal⁻¹ * (ν_ref (S a)).toReal * (Real.log 2 / c_slope) * D_am a m :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hvol_le a ha m hm) (mul_nonneg (inv_nonneg.mpr hZ_toR_pos.le) ENNReal.toReal_nonneg))
              (hD_nn a ha m)
      _ = (Real.log 2 / c_slope) * (Z_tot.toReal⁻¹ * ∑ a ∈ F, (ν_ref (S a)).toReal *
            ∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r), D_am a m) := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (Real.log 2 / c_slope) * E_tot :=
          mul_le_mul_of_nonneg_left hE_bd (div_nonneg (Real.log_pos (by norm_num)).le hc_pos.le)
  have hsum_B : ∑ p ∈ Sig, w_sig p * B_am p.1 p.2 =
      8 * η + 2 * δ_s + (4 * (2 : ℝ) ^ (-(r : ℤ)) + 2 * ∑ p ∈ Sig, w_sig p * Real.sqrt (D_am p.1 p.2)) / min 1 δ_s := by
    have hsplit : ∀ p ∈ Sig, w_sig p * B_am p.1 p.2 =
        w_sig p * (8 * η + 2 * δ_s + 4 * (2 : ℝ) ^ (-(r : ℤ)) / min 1 δ_s) +
          (2 / min 1 δ_s) * (w_sig p * Real.sqrt (D_am p.1 p.2)) := fun p _ => by
      dsimp only [B_am]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_w, one_mul]
    ring
  rw [hsum_B] at htoR
  have hmin_pos : 0 < min 1 δ_s := lt_min zero_lt_one hδ
  have hdiv_mono : (4 * (2 : ℝ) ^ (-(r : ℤ)) + 2 * ∑ p ∈ Sig, w_sig p * Real.sqrt (D_am p.1 p.2)) / min 1 δ_s ≤
      (4 * (2 : ℝ) ^ (-(r : ℤ)) + 2 * Real.sqrt ((Real.log 2 / c_slope) * E_tot)) / min 1 δ_s :=
    div_le_div_of_nonneg_right (by linarith) hmin_pos.le
  linarith

/-! ## 2. Shared Higher-Peak Band Entropy Bound & `BHatP` Bin Bounds -/

/-- For every active `(b, j, θ) ∈ r15ActBJTheta A n`, `j * (D_b / 8) ≤ θ.BHatP D_b j ≤ (j + 1) * (D_b / 8)`. -/
lemma r15ActBJTheta_BHatP_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) {a : ℕ × ℕ × R15Tag} (ha : a ∈ r15ActBJTheta A n) :
    let D_b : ℝ := (2 : ℝ) ^ a.1
    (a.2.1 : ℝ) * (D_b / 8) ≤ a.2.2.BHatP D_b a.2.1 ∧
    a.2.2.BHatP D_b a.2.1 ≤ ((a.2.1 : ℝ) + 1) * (D_b / 8) := by
  intro D_b
  set SL := L.SL (S.sub' (A.sub₀ n)); set β := A.β_seq (A.sub₀ n)
  have hap := (r15_domAct_bjθ_decomp A n).1 a ha
  have hne : (r15SliceBJTheta A n a).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := hap.2.1; rw [hemp, measure_empty] at h0; exact lt_irrefl 0 h0
  rcases hne with ⟨x, hx⟩
  have hxp := hap.2.2.2.2.2 x hx
  have hB_nn : 0 ≤ SL.H x (valleyPDate (SL.H x) x.2.2) :=
    (valley_H_Q_eq_and_nonneg_H_P SL hxp.1.1.1 (lt_of_le_of_lt bot_le hxp.1.1.2.1) hxp.1.1.2.2.1).2
  have hDb_pos : 0 < D_b := by positivity
  have hj_fl : Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_b / 8)) = a.2.1 := by
    have := hxp.2.2.2.1; unfold r15JOf at this; rwa [hxp.2.2.1] at this
  have hfl : (a.2.1 : ℝ) * (D_b / 8) ≤ SL.H x (valleyPDate (SL.H x) x.2.2) := by
    have := Nat.floor_le (div_nonneg hB_nn (by positivity : (0 : ℝ) ≤ D_b / 8))
    rw [hj_fl] at this; exact (le_div_iff₀ (by positivity)).mp this
  have hfl_lt : SL.H x (valleyPDate (SL.H x) x.2.2) < ((a.2.1 : ℝ) + 1) * (D_b / 8) := by
    have := Nat.lt_floor_add_one (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_b / 8))
    rw [hj_fl] at this; exact (div_lt_iff₀ (by positivity)).mp this
  have ha_eq : Int.floor ((SL.H x (valleyPDate (SL.H x) x.2.2) - (a.2.1 : ℝ) * (D_b / 8)) * D_b) = a.2.2.a_bin := by
    have := congrArg R15Tag.a_bin hxp.2.2.2.2; dsimp only [r15TagOf] at this
    rwa [hxp.2.1, hj_fl] at this
  have ha_lo : 0 ≤ a.2.2.aHat D_b := by
    unfold R15Tag.aHat
    exact div_nonneg (by exact_mod_cast (ha_eq ▸ Int.floor_nonneg.mpr (mul_nonneg (by linarith) hDb_pos.le))) hDb_pos.le
  have ha_hi : a.2.2.aHat D_b ≤ D_b / 8 := by
    unfold R15Tag.aHat; rw [div_le_iff₀ hDb_pos]
    have h1 := Int.floor_le ((SL.H x (valleyPDate (SL.H x) x.2.2) - (a.2.1 : ℝ) * (D_b / 8)) * D_b)
    rw [ha_eq] at h1; nlinarith
  unfold R15Tag.BHatP; constructor <;> linarith

/-- Shared band-`k_b` `r14_higherPeak_entropy_bound` wrapper: for any sub-collection `G ⊆ F_kb`
and depth pair `(n1, n2)` sitting inside `[a_env j, c_env j]` on `G`, bounds the `SL.ν`-weighted
higher-peak conditional entropy deficiency over `G` by `Z_kb * O((2 + b_min)/2^{b_min} + 1/√(2^{b_min}) + β)
+ (160000 * C_tot0) * ((1 + k_b) / 2^{k_b})`. -/
lemma r15_higherPeak_band_def_bound {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) {k_b : ℕ}
    (hk_b : k_b ∈ Finset.Ico (A.b_min n) (A.B_max n))
    (G : Finset (ℕ × ℕ × R15Tag))
    (hG_sub : G ⊆ (r15ActBJTheta A n).filter (fun a => a.1 = k_b))
    (n₁ n₂ : ℕ × ℕ × R15Tag → ℕ)
    (hn_env : ∀ a ∈ G,
      let D_b : ℝ := (2 : ℝ) ^ k_b
      Nat.floor ((a.2.1 : ℝ) * (D_b / 8) / Real.log 2) ≤ n₁ a ∧
      n₁ a ≤ n₂ a ∧
      n₂ a ≤ Nat.ceil ((((a.2.1 : ℝ) + 1) * (D_b / 8) + 200 * D_b) / Real.log 2)) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let β := A.β_seq (A.sub₀ n)
    let D_b : ℝ := (2 : ℝ) ^ k_b
    let C_tag : ℝ := (42 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + 2)
    let C_tot0 : ℝ := max 2 (5 + 24 * L.C₂)
    let F_kb := (r15ActBJTheta A n).filter (fun a => a.1 = k_b)
    let Z_kb : ℝ := ∑ a ∈ F_kb, (SL.ν (r15SliceBJTheta A n a)).toReal * (volume (r15TagTrimIoo D_b a.2.2)).toReal
    ∑ a ∈ G, (SL.ν (r15SliceBJTheta A n a)).toReal *
      (((n₂ a - n₁ a : ℕ) : ℝ) * Real.log 2 -
        condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) a.2.2.s_P
          (n₁ a) (n₂ a - n₁ a) (r15SliceBJTheta A n a))) ≤
      Z_kb * (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
        6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β))) + (160000 * C_tot0) * ((1 + (k_b : ℝ)) / D_b) := by
  intro SL β D_b C_tag C_tot0 F_kb Z_kb
  have _hSL := SL.isProb
  have hd := r15_domAct_bjθ_decomp A n
  have htag := r15_band_tag_log_card_div_le A n hk_b
  set Θ := r15TagFinset A.C_T0 D_b β
  have hDb_ge_bmin : (2 : ℝ) ^ A.b_min n ≤ D_b :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Ico.mp hk_b).1
  have hDb16 : (16 : ℝ) ≤ D_b := by
    have h1 : (2 : ℝ) ^ (n + 40) ≤ D_b := (A.hb_grow n).trans hDb_ge_bmin
    have h2 : (16 : ℝ) ≤ (2 : ℝ) ^ (n + 40) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (n + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
  let a_env : ℕ → ℕ := fun j => Nat.floor ((j : ℝ) * (D_b / 8) / Real.log 2)
  let c_env : ℕ → ℕ := fun j => Nat.ceil ((((j : ℝ) + 1) * (D_b / 8) + 200 * D_b) / Real.log 2)
  have ha_le_c : ∀ j, a_env j ≤ c_env j := fun j =>
    (Nat.floor_le_ceil _).trans (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) < D_b by positivity]) hlog2.le))
  have hc_sep : ∀ j, c_env j ≤ a_env (j + 2000) := fun j => by
    have h1 : (c_env j : ℝ) < (((j : ℝ) + 1) * (D_b / 8) + 200 * D_b) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by positivity) hlog2.le)
    have h2 : (((j + 2000 : ℕ) : ℝ) * (D_b / 8)) / Real.log 2 - 1 < (a_env (j + 2000) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hdiv_ge : (2 : ℝ) ≤ (399 / 8 : ℝ) * D_b / Real.log 2 := by rw [le_div_iff₀ hlog2]; nlinarith
    have hrew : (((j + 2000 : ℕ) : ℝ) * (D_b / 8)) / Real.log 2 - 1 -
        ((((j : ℝ) + 1) * (D_b / 8) + 200 * D_b) / Real.log 2 + 1) = (399 / 8 : ℝ) * D_b / Real.log 2 - 2 := by
      push_cast; ring
    exact_mod_cast (show (c_env j : ℝ) ≤ (a_env (j + 2000) : ℝ) by linarith)
  let n1_cl : ℕ → R15Tag → ℕ := fun j θ => max (a_env j) (min (c_env j) (n₁ (k_b, j, θ)))
  let n2_cl : ℕ → R15Tag → ℕ := fun j θ => max (n1_cl j θ) (min (c_env j) (n₂ (k_b, j, θ)))
  have hn_in : ∀ j θ, a_env j ≤ n1_cl j θ ∧ n1_cl j θ ≤ n2_cl j θ ∧ n2_cl j θ ≤ c_env j := fun j θ =>
    ⟨le_max_left _ _, le_max_left _ _, max_le (max_le (ha_le_c j) (min_le_left _ _)) (min_le_left _ _)⟩
  let Sel_j : ℕ → Set (LiftState Torus) := fun j =>
    ⋃ a ∈ F_kb.filter (fun a => a.2.1 = j), r15SliceBJTheta A n a
  have hSel_j_R14 : ∀ j ∈ Finset.Ico 8 (A.J n), IsR14BandSelection SL (S.D_seq (A.sub₀ n)) D_b j (Sel_j j) :=
    fun j _ => r15_band_sel_isR14 A n k_b j
      (Finset.measurableSet_biUnion _ fun a ha => (hd.1 a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1)
      fun x hx => by
        rcases mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
        have hfj := Finset.mem_filter.mp ha; have hfk := Finset.mem_filter.mp hfj.1
        have hxp := (hd.1 a hfk.1).2.2.2.2.2 x hxa
        exact ⟨hxp.1, by rw [hxp.2.1, hfk.2], hxp.2.2.2.1.trans hfj.2⟩
  have hsh_eq : ∀ j ∈ Finset.Ico 8 (A.J n), ∀ θ ∈ Θ, ∀ x ∈ Sel_j j ∩ r15TagOf SL β ⁻¹' {θ},
      (F.sec _).sheet ((liftShiftZ (valleyPDate (SL.H x) x.2.2) x).1 0) = θ.sh_P := fun _ _ θ _ x hx => by
    have hsh := congrArg R15Tag.sh_P hx.2; simpa [r15TagOf, liftShiftZ] using hsh
  have hr14 := r14_higherPeak_entropy_bound (SD_all (S.sub' (A.sub₀ n))) SL (by linarith [A.hD1 n]) hDb16
    Θ htag.2.1 le_rfl (A.J n) a_env c_env ha_le_c hc_sep n1_cl n2_cl hn_in Sel_j hSel_j_R14
    (r15TagOf SL β) (fun θ _ => (measurable_r15TagOf SL β) (measurableSet_singleton θ))
    R15Tag.sh_P R15Tag.s_P hsh_eq
  dsimp only at hr14
  have hslice_eq : ∀ a ∈ F_kb, Sel_j a.2.1 ∩ r15TagOf SL β ⁻¹' {a.2.2} = r15SliceBJTheta A n a := fun a ha => by
    ext x; simp only [Sel_j, mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨a', ha', hxa'⟩, hθx⟩
      have hfj' := Finset.mem_filter.mp ha'; have hfk' := Finset.mem_filter.mp hfj'.1
      have hfk := Finset.mem_filter.mp ha
      have hθ' := (hd.1 a' hfk'.1).2.2.2.2.2 x hxa' |>.2.2.2.2
      have heq : a' = a := Prod.ext (hfk'.2.trans hfk.2.symm) (Prod.ext hfj'.2 (hθ'.symm.trans hθx))
      rwa [← heq]
    · intro hxa
      exact ⟨⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, hxa⟩,
        (hd.1 a (Finset.mem_filter.mp ha).1).2.2.2.2.2 x hxa |>.2.2.2.2⟩
  have hsum_le_r14 : ∑ a ∈ G, (SL.ν (r15SliceBJTheta A n a)).toReal *
        (((n₂ a - n₁ a : ℕ) : ℝ) * Real.log 2 -
          condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) a.2.2.s_P
            (n₁ a) (n₂ a - n₁ a) (r15SliceBJTheta A n a))) ≤
      ∑ j ∈ Finset.Ico 8 (A.J n), ∑ θ ∈ Θ, (if 0 < (SL.ν (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})).toReal then
          (SL.ν (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})).toReal *
            (((n2_cl j θ - n1_cl j θ : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
                (n1_cl j θ) (n2_cl j θ - n1_cl j θ) (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})))
        else 0) := by
    have hmaps : ∀ a ∈ G, a.2 ∈ Finset.Ico 8 (A.J n) ×ˢ Θ := fun a ha => by
      have hfk := Finset.mem_filter.mp (hG_sub ha)
      refine Finset.mem_product.mpr ⟨(hd.1 a hfk.1).2.2.2.2.1, ?_⟩
      have hne : (r15SliceBJTheta A n a).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have h0 := (hd.1 a hfk.1).2.1; rw [hemp, measure_empty] at h0; exact lt_irrefl 0 h0
      rcases hne with ⟨x, hx⟩
      have hxp := (hd.1 a hfk.1).2.2.2.2.2 x hx
      rw [← hxp.2.2.2.2]; exact htag.1 x hxp.1 (by rw [hxp.2.1, hfk.2])
    have hinj : Set.InjOn Prod.snd (G : Set (ℕ × ℕ × R15Tag)) := fun a₁ h₁ a₂ h₂ heq =>
      Prod.ext ((Finset.mem_filter.mp (hG_sub h₁)).2.trans (Finset.mem_filter.mp (hG_sub h₂)).2.symm) heq
    rw [← Finset.sum_product']
    calc ∑ a ∈ G, _
        = ∑ a ∈ G, (if 0 < (SL.ν (Sel_j a.2.1 ∩ r15TagOf SL β ⁻¹' {a.2.2})).toReal then
            (SL.ν (Sel_j a.2.1 ∩ r15TagOf SL β ⁻¹' {a.2.2})).toReal *
              (((n2_cl a.2.1 a.2.2 - n1_cl a.2.1 a.2.2 : ℕ) : ℝ) * Real.log 2 -
                condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) a.2.2.s_P
                  (n1_cl a.2.1 a.2.2) (n2_cl a.2.1 a.2.2 - n1_cl a.2.1 a.2.2)
                  (Sel_j a.2.1 ∩ r15TagOf SL β ⁻¹' {a.2.2})))
          else 0) := Finset.sum_congr rfl fun a ha => by
            have hfk := Finset.mem_filter.mp (hG_sub ha)
            have hpos := ENNReal.toReal_pos (hd.1 a hfk.1).2.1.ne' (hd.1 a hfk.1).2.2.1.ne
            have henv := hn_env a ha
            have ha_eq : (k_b, a.2.1, a.2.2) = a := Prod.ext hfk.2.symm rfl
            have hc1 : n1_cl a.2.1 a.2.2 = n₁ a := by
              dsimp only [n1_cl]; rw [ha_eq, min_eq_right (henv.2.1.trans henv.2.2), max_eq_right henv.1]
            have hc2 : n2_cl a.2.1 a.2.2 = n₂ a := by
              dsimp only [n2_cl]; rw [hc1, ha_eq, min_eq_right henv.2.2, max_eq_right henv.2.1]
            rw [hslice_eq a (hG_sub ha), ite_eq_left hpos, hc1, hc2]
      _ = ∑ q ∈ G.image Prod.snd, _ := by rw [Finset.sum_image hinj]
      _ ≤ ∑ q ∈ Finset.Ico 8 (A.J n) ×ˢ Θ, _ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun q _ _ => by
            split_ifs with hp
            · refine mul_nonneg hp.le (sub_nonneg.mpr ?_)
              have hne0 : SL.ν (Sel_j q.1 ∩ r15TagOf SL β ⁻¹' {q.2}) ≠ 0 := by
                intro h0; rw [h0, ENNReal.toReal_zero] at hp; exact lt_irrefl 0 hp
              have _hPsub : IsProbabilityMeasure (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) q.2.s_P
                  (n1_cl q.1 q.2) (n2_cl q.1 q.2 - n1_cl q.1 q.2) (Sel_j q.1 ∩ r15TagOf SL β ⁻¹' {q.2})) := by
                have hm_sh : Measurable fun x : LiftState Torus => liftShiftZ (valleyPDate (SL.H x) x.2.2) x := by
                  intro U hU
                  have heq : (fun x : LiftState Torus => liftShiftZ (valleyPDate (SL.H x) x.2.2) x) ⁻¹' U =
                      ⋃ z : ℤ, (fun x => valleyPDate (SL.H x) x.2.2) ⁻¹' {z} ∩ liftShiftZ z ⁻¹' U := by
                    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
                    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨z, hz, h⟩ => hz ▸ h⟩
                  rw [heq]; exact MeasurableSet.iUnion fun z =>
                    (measurable_valleyPDate SL (measurableSet_singleton z)).inter (hU.preimage (measurable_liftShiftZ z))
                have hm_c : Measurable fun x : LiftState Torus =>
                    signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) q.2.s_P ((liftShiftZ (valleyPDate (SL.H x) x.2.2) x).1 0) :=
                  (measurable_signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) q.2.s_P).comp
                    (((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst).comp hm_sh)
                have hm_ax : Measurable fun x : LiftState Torus =>
                    let p := signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) q.2.s_P ((liftShiftZ (valleyPDate (SL.H x) x.2.2) x).1 0)
                    ((dyadicFloor (n1_cl q.1 q.2) p.1, p.2), dyadicFloorSub (n1_cl q.1 q.2) (n2_cl q.1 q.2 - n1_cl q.1 q.2) p.1) :=
                  (((measurable_dyadicFloor _).comp (measurable_fst.comp hm_c)).prodMk (measurable_snd.comp hm_c)).prodMk
                    ((measurable_dyadicFloorSub _ _).comp (measurable_fst.comp hm_c))
                exact ⟨by
                  unfold axisSubLaw
                  rw [Measure.map_apply hm_ax MeasurableSet.univ, preimage_univ,
                    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
                  exact ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)⟩
              have hle1 := (condFinEnt_le_finEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) q.2.s_P
                  (n1_cl q.1 q.2) (n2_cl q.1 q.2 - n1_cl q.1 q.2) (Sel_j q.1 ∩ r15TagOf SL β ⁻¹' {q.2}))).trans
                (finEnt_le_log_card _)
              simpa [Fintype.card_fin, Real.log_pow] using hle1
            · exact le_rfl
  have hM_le : (∑ j ∈ Finset.Ico 8 (A.J n), ∑ θ ∈ Θ, (SL.ν (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})).toReal) ≤
      (8 / 7 : ℝ) * D_b⁻¹ * Z_kb := by
    have hM_eq : ∑ j ∈ Finset.Ico 8 (A.J n), ∑ θ ∈ Θ, (SL.ν (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})).toReal =
        ∑ a ∈ F_kb, (SL.ν (r15SliceBJTheta A n a)).toReal := by
      have hsum_j : ∀ j ∈ Finset.Ico 8 (A.J n),
          ∑ θ ∈ Θ, (SL.ν (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})).toReal =
            ∑ a ∈ F_kb.filter (fun a => a.2.1 = j), (SL.ν (r15SliceBJTheta A n a)).toReal := fun j _ => by
        have h1 : (SL.ν (Sel_j j)).toReal = ∑ θ ∈ Θ, (SL.ν (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})).toReal := by
          have hu : Sel_j j = ⋃ θ ∈ Θ, (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ}) := by
            ext x; simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
            refine ⟨fun hx => ⟨r15TagOf SL β x, ?_, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
            rcases mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
            have hfk := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
            have hxp := (hd.1 a hfk.1).2.2.2.2.2 x hxa
            exact htag.1 x hxp.1 (by rw [hxp.2.1, hfk.2])
          conv_lhs => rw [hu]
          rw [measure_biUnion_finset (f := fun θ => Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})
            (fun θ₁ _ θ₂ _ hne => disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2))
            (fun θ _ => (hSel_j_R14 j ‹_›).1.inter ((measurable_r15TagOf SL β) (measurableSet_singleton θ))),
            ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
        have h2 : (SL.ν (Sel_j j)).toReal = ∑ a ∈ F_kb.filter (fun a => a.2.1 = j), (SL.ν (r15SliceBJTheta A n a)).toReal := by
          rw [measure_biUnion_finset (fun a₁ h₁ a₂ h₂ hne => hd.2.1 a₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
              a₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 hne)
            (fun a ha => (hd.1 a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1),
            ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
        rw [← h1, h2]
      rw [Finset.sum_congr rfl hsum_j]
      exact Finset.sum_fiberwise_of_maps_to (fun a ha => (hd.1 a (Finset.mem_filter.mp ha).1).2.2.2.2.1) _
    rw [hM_eq]
    have hterm : ∀ a ∈ F_kb, (SL.ν (r15SliceBJTheta A n a)).toReal ≤
        (8 / 7 : ℝ) * D_b⁻¹ * ((SL.ν (r15SliceBJTheta A n a)).toReal * (volume (r15TagTrimIoo D_b a.2.2)).toReal) := by
      intro a ha
      have hfa := Finset.mem_filter.mp ha
      have hvb := r15TagTrimIoo_vol_bounds A n (hd.1 a hfa.1).2.2.2.1
      rw [hfa.2] at hvb
      have hDb_pos : 0 < D_b := by positivity
      have h1 : 1 ≤ (8 / 7 : ℝ) * D_b⁻¹ * (volume (r15TagTrimIoo D_b a.2.2)).toReal := by
        have := mul_le_mul_of_nonneg_left hvb.1 (by positivity : (0 : ℝ) ≤ (8 / 7 : ℝ) * D_b⁻¹)
        have hsimp : (8 / 7 : ℝ) * D_b⁻¹ * ((7 / 8 : ℝ) * D_b) = 1 := by field_simp [hDb_pos.ne']
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := SL.ν (r15SliceBJTheta A n a)))
      linarith [show (SL.ν (r15SliceBJTheta A n a)).toReal * ((8 / 7 : ℝ) * D_b⁻¹ * (volume (r15TagTrimIoo D_b a.2.2)).toReal) =
        (8 / 7 : ℝ) * D_b⁻¹ * ((SL.ν (r15SliceBJTheta A n a)).toReal * (volume (r15TagTrimIoo D_b a.2.2)).toReal) by ring]
    exact (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum])
  have hCtot_le : max 2 (pairMeas SL univ).toReal ≤ C_tot0 := by
    dsimp only [C_tot0]; refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (pairMeas_univ_le_five_add SL)
    rwa [ENNReal.toReal_ofReal (by linarith [L.hC₂_pos])] at h1
  have hconst_bd : 8 * (2000 * ((8 * max 2 (pairMeas SL univ).toReal / D_b) * (1 + Real.log D_b) +
        max 2 (pairMeas SL univ).toReal / (Real.exp 1 * D_b)) +
        8 * max 2 (pairMeas SL univ).toReal / (Real.exp 1 * D_b)) ≤
      (160000 * C_tot0) * ((1 + (k_b : ℝ)) / D_b) := by
    have hDb_pos : 0 < D_b := by positivity
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hlogD : Real.log D_b ≤ (k_b : ℝ) := by
      dsimp only [D_b]; rw [Real.log_pow]; nlinarith [Nat.cast_nonneg (α := ℝ) k_b, hlog2_lt1]
    have h1 : max 2 (pairMeas SL univ).toReal / (Real.exp 1 * D_b) ≤ C_tot0 / D_b := by
      calc max 2 (pairMeas SL univ).toReal / (Real.exp 1 * D_b)
          ≤ C_tot0 / (1 * D_b) := div_le_div₀ (by linarith [le_max_left 2 (5 + 24 * L.C₂)]) hCtot_le (by positivity) (by nlinarith)
        _ = C_tot0 / D_b := by ring
    have h2 : (8 * max 2 (pairMeas SL univ).toReal / D_b) * (1 + Real.log D_b) ≤
        (8 * C_tot0) * ((1 + (k_b : ℝ)) / D_b) := by
      rw [div_mul_eq_mul_div, mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ hDb_pos.le
      have hlog_nn : 0 ≤ 1 + Real.log D_b := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ D_b)]
      have h3 := mul_le_mul (by linarith : 8 * max 2 (pairMeas SL univ).toReal ≤ 8 * C_tot0)
        (by linarith : 1 + Real.log D_b ≤ 1 + (k_b : ℝ)) hlog_nn (by linarith [le_max_left 2 (5 + 24 * L.C₂)])
      linarith
    have h3 : C_tot0 / D_b ≤ C_tot0 * ((1 + (k_b : ℝ)) / D_b) := by
      rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ hDb_pos.le
      have : 0 ≤ C_tot0 := le_trans (by norm_num) (le_max_left _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) k_b]
    have h8 : 8 * max 2 (pairMeas SL univ).toReal / (Real.exp 1 * D_b) =
        8 * (max 2 (pairMeas SL univ).toReal / (Real.exp 1 * D_b)) := by ring
    have hn : 0 ≤ C_tot0 * ((1 + (k_b : ℝ)) / D_b) := by dsimp only [C_tot0]; positivity
    rw [h8]; linarith only [h1, h2, h3, hn]
  have hrate_mono : (1 + (k_b : ℝ)) / D_b ≤ (2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n := by
    have hkb_ge : A.b_min n ≤ k_b := (Finset.mem_Ico.mp hk_b).1
    have hmono_k : ∀ m : ℕ, 1 ≤ m → (1 + ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (m + 1) ≤ (1 + (m : ℝ)) / (2 : ℝ) ^ m := fun m hm => by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [pow_succ, div_le_div_iff₀ (by positivity) h2p]; push_cast
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hle_bmin : (1 + (k_b : ℝ)) / D_b ≤ (1 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n := by
      dsimp only [D_b]
      have hb_pos : 1 ≤ A.b_min n := by
        by_contra h0; push Not at h0
        have h1 := A.hb_grow n; have h2 : (2 : ℝ) ^ (n + 40) ≥ 2 := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ (n + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : A.b_min n = 0 := by omega
        rw [h3, pow_zero] at h1; linarith
      clear * - hkb_ge hb_pos hmono_k
      induction k_b, hkb_ge using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (hmono_k m (hb_pos.trans hm)).trans ih
    exact hle_bmin.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hrt_mono : 1 / Real.sqrt D_b ≤ 1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hDb_ge_bmin)
  have hlog_nn : 0 ≤ 1 + Real.log (Θ.card : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ Θ.card from htag.2.1) : (1 : ℝ) ≤ (Θ.card : ℝ))]
  have hlog_div : (1 + Real.log (Θ.card : ℝ)) / D_b ≤
      C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
        6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β) := by
    have h1 : (1 + Real.log (Θ.card : ℝ)) / D_b ≤ (1 + Real.log (Θ.card : ℝ) + Real.log D_b) / D_b :=
      div_le_div_of_nonneg_right (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ D_b)]) (by positivity)
    have hC_nn : 0 ≤ C_tag := by
      dsimp only [C_tag]; have := A.hCT2; have : 0 ≤ Real.log (2 + A.C_T0) := Real.log_nonneg (by linarith); positivity
    calc (1 + Real.log (Θ.card : ℝ)) / D_b
        ≤ (1 + Real.log (Θ.card : ℝ) + Real.log D_b) / D_b := h1
      _ ≤ C_tag * ((1 + (k_b : ℝ)) / D_b) + 6 * (1 / Real.sqrt D_b + β) := htag.2.2
      _ ≤ C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
            6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β) := by gcongr
  have hZkb_nn : 0 ≤ Z_kb := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc ∑ a ∈ G, _
      ≤ 8 * (2000 * ((8 * max 2 (pairMeas SL univ).toReal / D_b) * (1 + Real.log D_b) +
          max 2 (pairMeas SL univ).toReal / (Real.exp 1 * D_b)) +
          8 * max 2 (pairMeas SL univ).toReal / (Real.exp 1 * D_b)) +
        (∑ j ∈ Finset.Ico 8 (A.J n), ∑ θ ∈ Θ, (SL.ν (Sel_j j ∩ r15TagOf SL β ⁻¹' {θ})).toReal) *
          (1 + Real.log (Θ.card : ℝ)) := hsum_le_r14.trans hr14
    _ ≤ (160000 * C_tot0) * ((1 + (k_b : ℝ)) / D_b) + ((8 / 7 : ℝ) * D_b⁻¹ * Z_kb) * (1 + Real.log (Θ.card : ℝ)) :=
        add_le_add hconst_bd (mul_le_mul_of_nonneg_right hM_le hlog_nn)
    _ = Z_kb * ((8 / 7 : ℝ) * ((1 + Real.log (Θ.card : ℝ)) / D_b)) + (160000 * C_tot0) * ((1 + (k_b : ℝ)) / D_b) := by
        ring
    _ ≤ Z_kb * (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
          6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β))) + (160000 * C_tot0) * ((1 + (k_b : ℝ)) / D_b) := by
        gcongr

end

end SmallParameterStandardMap.TwoPeak.R18
