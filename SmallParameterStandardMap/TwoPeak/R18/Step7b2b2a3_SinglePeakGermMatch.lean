module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b2a2_SinglePeakProps

@[expose] public section

/-!
# `R18` Step 7b2b2a3: Fixed-`τ` Single-Peak Analytic Germ Matching on Indicator Strata (`R07` L147–159)

Exports `singlePeak_fixed_tau_germ_match`: on each indicator stratum
`Ω_good k = { ω | ((CS.z_aux ω).2 k : ℝ) = 1 }` and for every `τ : ℝ` with `|τ| < r_k`,
uses the `(armShearDeg κ + 2)`-copy peak-displacement coupling (`Step7b2b1b`) and
`pair_germ_eval_match_of_nodes` (`Step7b2b1a3`) with `k' → ∞` to prove `CS.ℙ_s`-a.s. on `Ω_good k`:
`0 < g.1`, two-sided `CanonRecenterValid`, and `(|τ| < g.1 → (evalGerm g τ).det = 1 ∧ L(τ) E_L = E_R ∧ L(τ) Y_L = Y_R)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Borel set of full records in `FullRecSpace` satisfying positive germ radius, two-sided
`CanonRecenterValid`, and exact `SL(2, ℝ)` matching of both `E` and `Y` at `τ`. -/
private def GoodMatchAt {D_plus D_minus C : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hC : 0 < C) (τ : ℝ) : Set FullRecSpace :=
  { z : FullRecSpace |
    let e : EndRecSpace := (z.1, z.2.1)
    let X_L := endCrossing hDp hDm hC true e
    let X_R := endCrossing hDp hDm hC false e
    0 < (z.2.2.1.1 : ℝ) ∧
    CanonRecenterValid X_L τ ∧ CanonRecenterValid X_R τ ∧
    (|τ| < (z.2.2.1.1 : ℝ) →
      let L_mat := limInwardFrameInv false (limX e.2.1 0).1 *
        evalGerm z.2.2.1 τ * limInwardFrame true (limX e.1.1 0).1
      (evalGerm z.2.2.1 τ).det = 1 ∧
      matApp L_mat (canonRecenter τ X_L).E = (canonRecenter τ X_R).E ∧
      matApp L_mat (canonRecenter τ X_L).Y = (canonRecenter τ X_R).Y) }

private lemma measurable_matMul2_rv {Ω : Type*} [MeasurableSpace Ω]
    {A B : Ω → Matrix (Fin 2) (Fin 2) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun z => A z * B z) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => by
    have : (fun z => (A z * B z) i j) = fun z => A z i 0 * B z 0 j + A z i 1 * B z 1 j := funext fun z => by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]
    exact (((measurable_pi_apply 0 |>.comp (measurable_pi_apply i |>.comp hA)).mul
      (measurable_pi_apply j |>.comp (measurable_pi_apply 0 |>.comp hB))).add
      ((measurable_pi_apply 1 |>.comp (measurable_pi_apply i |>.comp hA)).mul
      (measurable_pi_apply j |>.comp (measurable_pi_apply 1 |>.comp hB))))

private lemma measurable_fullRec_L_mat (τ : ℝ) :
    Measurable (fun z : FullRecSpace => limInwardFrameInv false (limX z.2.1.1 0).1 *
      evalGerm z.2.2.1 τ * limInwardFrame true (limX z.1.1 0).1) := by
  have hg_m : Measurable (fun z : FullRecSpace => z.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hev_m : Measurable (fun z : FullRecSpace => evalGerm z.2.2.1 τ) :=
    measurable_evalGerm.comp (hg_m.prodMk measurable_const)
  have hFR_m : Measurable (fun z : FullRecSpace => limInwardFrameInv false (limX z.2.1.1 0).1) := by
    have hsR : Measurable (fun z : FullRecSpace => (limX z.2.1.1 0).1) :=
      measurable_fst.comp ((measurable_limX 0).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [limInwardFrameInv, reversalFrame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte]
    · exact measurable_const.add (measurable_const.mul measurable_const)
    · exact (measurable_const.mul measurable_const).add (measurable_const.mul (measurable_const.div hsR))
    · exact (measurable_const.mul measurable_const).add (measurable_const.mul measurable_const)
    · exact (measurable_const.mul measurable_const).add (measurable_const.mul (measurable_const.div hsR))
  have hFL_m : Measurable (fun z : FullRecSpace => limInwardFrame true (limX z.1.1 0).1) := by
    have hsL : Measurable (fun z : FullRecSpace => (limX z.1.1 0).1) :=
      measurable_fst.comp ((measurable_limX 0).comp (measurable_fst.comp measurable_fst))
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [limInwardFrame, actionFrame, ↓reduceIte, Matrix.of_apply]
    · exact measurable_const
    · exact measurable_const
    · exact hsL.div measurable_const
    · exact (hsL.neg).div measurable_const
  exact measurable_matMul2_rv (measurable_matMul2_rv hFR_m hev_m) hFL_m

private lemma measurableSet_GoodMatchAt {D_plus D_minus C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C) (τ : ℝ) :
    MeasurableSet (GoodMatchAt hDp hDm hC τ) := by
  let proj : FullRecSpace → EndRecSpace := fun z => (z.1, z.2.1)
  have hproj_m : Measurable proj := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hg_m : Measurable (fun z : FullRecSpace => z.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hg1_m : Measurable (fun z : FullRecSpace => (z.2.2.1.1 : ℝ)) := measurable_subtypeVal.comp (measurable_fst.comp hg_m)
  have hXL_m : MeasurableCrossingRV (fun z : FullRecSpace => endCrossing hDp hDm hC true (proj z)) :=
    (measurableCrossingRV_endCrossing hDp hDm hC true).comp hproj_m
  have hXR_m : MeasurableCrossingRV (fun z : FullRecSpace => endCrossing hDp hDm hC false (proj z)) :=
    (measurableCrossingRV_endCrossing hDp hDm hC false).comp hproj_m
  have hrecL_m := measurableCrossingRV_canonRecenter_fixed hXL_m τ
  have hrecR_m := measurableCrossingRV_canonRecenter_fixed hXR_m τ
  have hev_m : Measurable (fun z : FullRecSpace => evalGerm z.2.2.1 τ) :=
    measurable_evalGerm.comp (hg_m.prodMk measurable_const)
  have hdet_m : Measurable (fun z : FullRecSpace => (evalGerm z.2.2.1 τ).det) := by
    have heq : (fun z : FullRecSpace => (evalGerm z.2.2.1 τ).det) =
        fun z => evalGerm z.2.2.1 τ 0 0 * evalGerm z.2.2.1 τ 1 1 - evalGerm z.2.2.1 τ 0 1 * evalGerm z.2.2.1 τ 1 0 :=
      funext fun z => Matrix.det_fin_two _
    rw [heq]
    exact (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hev_m)).mul
      (measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hev_m))).sub
      ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hev_m)).mul
      (measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hev_m))))
  have hL_m := measurable_fullRec_L_mat τ
  have hEq : GoodMatchAt hDp hDm hC τ =
      { z : FullRecSpace | 0 < (z.2.2.1.1 : ℝ) } ∩
      { z : FullRecSpace | CanonRecenterValid (endCrossing hDp hDm hC true (proj z)) τ } ∩
      { z : FullRecSpace | CanonRecenterValid (endCrossing hDp hDm hC false (proj z)) τ } ∩
      ({ z : FullRecSpace | |τ| < (z.2.2.1.1 : ℝ) }ᶜ ∪
        ({ z : FullRecSpace | (evalGerm z.2.2.1 τ).det = 1 } ∩
          { z : FullRecSpace | matApp (limInwardFrameInv false (limX z.2.1.1 0).1 * evalGerm z.2.2.1 τ * limInwardFrame true (limX z.1.1 0).1)
            (canonRecenter τ (endCrossing hDp hDm hC true (proj z))).E = (canonRecenter τ (endCrossing hDp hDm hC false (proj z))).E } ∩
          { z : FullRecSpace | matApp (limInwardFrameInv false (limX z.2.1.1 0).1 * evalGerm z.2.2.1 τ * limInwardFrame true (limX z.1.1 0).1)
            (canonRecenter τ (endCrossing hDp hDm hC true (proj z))).Y = (canonRecenter τ (endCrossing hDp hDm hC false (proj z))).Y })) := by
    ext z; simp only [GoodMatchAt, mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq, proj, imp_iff_not_or]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
      rcases h4 with h | ⟨a, b, c⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨a, b⟩, c⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with h | ⟨⟨a, b⟩, c⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, c⟩
  rw [hEq]
  exact (((measurableSet_lt measurable_const hg1_m).inter
    (measurableSet_canonRecenterValid_fixed hXL_m τ)).inter
    (measurableSet_canonRecenterValid_fixed hXR_m τ)).inter
    ((measurableSet_lt measurable_const hg1_m).compl.union
      (((hdet_m (measurableSet_singleton 1)).inter
        (measurableSet_eq_fun (measurable_matApp_rv hL_m (measurable_crossing_E hrecL_m)) (measurable_crossing_E hrecR_m))).inter
        (measurableSet_eq_fun (measurable_matApp_rv hL_m (measurable_crossing_Y hrecL_m)) (measurable_crossing_Y hrecR_m))))

private lemma singlePeak_germ_match_pointwise {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hRP : RegularProfilesProp)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel)
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel H.δ₀
      GermIndSpace (germIndAuxRec H.toHighGoodFamily))
    (k : ℕ) {τ : ℝ} {τ_node : Fin (armShearDeg H.κ + 1) → ℝ} {δ_sep : ℝ}
    (hδ_sep : 0 < δ_sep)
    (hτ_lt : |τ| < endTransferRadius (H.toHighGoodFamily.C_T k) (1 / 2)
      (H.toHighGoodFamily.B_term k) (H.toHighGoodFamily.L_max k) (H.toHighGoodFamily.M_end k))
    (hτ_ball : ∀ a, |τ_node a| < endTransferRadius (H.toHighGoodFamily.C_T k) (1 / 2)
      (H.toHighGoodFamily.B_term k) (H.toHighGoodFamily.L_max k) (H.toHighGoodFamily.M_end k))
    (hτ_sep : ∀ a b, a ≠ b → 2 * δ_sep ≤ |τ_node a - τ_node b|)
    {ψ : ℕ → ℕ} {δ_seq : ℕ → ℝ}
    (hψ_mono : StrictMono ψ) (hδ_bds : ∀ m, 0 < δ_seq m ∧ δ_seq m ≤ 1 / 4)
    (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    {stg : ℕ → (LiftState Torus × ℝ) × (Fin (armShearDeg H.κ + 2) → LiftState Torus × ℝ)}
    {z0 : FullRecSpace} {eN : Fin (armShearDeg H.κ + 2) → EndRecSpace}
    (ht0 : Tendsto (fun m => stageFullRec H.toHighGoodFamily (CS.sub_s (ψ m)) (stg m).1) atTop (𝓝 z0))
    (htN : ∀ a, Tendsto (fun m => stageEndRec L sub' (CS.sub_s (ψ m)) ((stg m).2 a)) atTop (𝓝 (eN a)))
    (hg0 : (z0.1, z0.2.1) ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (hgN : ∀ a, eN a ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    {k' : ℕ} (hfreq : ∃ᶠ m in atTop, ∀ a : Fin (armShearDeg H.κ + 2),
      (stg m).2 a ∈ H.toHighGoodFamily.G k' (CS.sub_s (ψ m)) ∧
      PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) ((Fin.snoc τ_node τ : Fin (armShearDeg H.κ + 2) → ℝ) a)
        (δ_seq m) (δ_seq m) (stg m).1 ((stg m).2 a))
    (hk1 : (z0.2.2.2 (k : ℤ) : ℝ) = 1) :
    z0 ∈ GoodMatchAt hDp hDm hC τ := by
  let GF := H.toHighGoodFamily
  let q : ℕ := armShearDeg H.κ
  have hind_lim : Tendsto (fun m => ((germIndAuxRec GF (CS.sub_s (ψ m)) (stg m).1).2 (k : ℤ) : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m => ((germIndAuxRec GF (CS.sub_s (ψ m)) (stg m).1).2 (k : ℤ) : ℝ)) atTop
        (𝓝 ((z0.2.2.2 (k : ℤ) : ℝ))) :=
      (continuous_subtypeVal.comp ((continuous_apply (k : ℤ) : Continuous fun s : ℤ → I1 => s (k : ℤ)).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousAt.tendsto.comp ht0
    rwa [hk1] at h0
  have hev_k : ∀ᶠ m in atTop, (stg m).1 ∈ GF.G k (CS.sub_s (ψ m)) := by
    filter_upwards [hind_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with m hm
    dsimp only [germIndAuxRec] at hm
    simp only [Int.natCast_nonneg, ↓reduceDIte, Int.toNat_natCast, indI1] at hm
    by_contra hnot; simp only [hnot, ↓reduceIte] at hm; norm_num at hm
  obtain ⟨σ, hσ_mono, hσ_mem⟩ := exists_subseq_of_frequently (hfreq.and_eventually hev_k)
  let idx (n : ℕ) : ℕ := CS.sub_s (ψ (σ n))
  have hidx_mono : StrictMono idx := CS.strictMono_sub_s.comp (hψ_mono.comp hσ_mono)
  have hcomp_mono : StrictMono (L.sub ∘ sub' ∘ idx) := L.sub_mono.comp (H.strictMono_sub'.comp hidx_mono)
  have hp0 : ∀ n, SinglePeakGoodPair (H.SD (idx n)) (L.SL (sub' (idx n))) (H.B_torus (idx n))
      (GF.C_B k) (GF.C_T k) H.κ (GF.W_const k) (GF.m_cut k) (GF.L_max k) (GF.B_term k) (GF.M_end k)
      (stg (σ n)).1 := fun n => GF.hG_good k _ _ (hσ_mem n).2
  have hp_all : ∀ (a : Fin (q + 2)) (n : ℕ), SinglePeakGoodPair (H.SD (idx n)) (L.SL (sub' (idx n))) (H.B_torus (idx n))
      (GF.C_B k') (GF.C_T k') H.κ (GF.W_const k') (GF.m_cut k') (GF.L_max k') (GF.B_term k') (GF.M_end k')
      ((stg (σ n)).2 a) := fun a n => GF.hG_good k' _ _ ((hσ_mem n).1 a).1
  have hg_lim : Tendsto (fun n => stageGerm (H.SD (idx n)) (L.SL (sub' (idx n))) (stg (σ n)).1) atTop (𝓝 z0.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp ht0).comp hσ_mono.tendsto_atTop
  have ht0_end : Tendsto (fun n => stageEndRec L sub' (idx n) (stg (σ n)).1) atTop (𝓝 (z0.1, z0.2.1)) :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp ht0).comp hσ_mono.tendsto_atTop
  obtain ⟨hfL0, hHL0, heL0, _, hfR0, hHR0, heR0, _, hp0_top, hjp0_top, hΔp0_top⟩ :=
    stage_end_tendsto_of_goodEndRec hks_pos hks_lim hDp_lim hDm_lim L H.strictMono_sub' H.hJ_top hidx_mono
      (fun n => (hp0 n).hcons) (fun n => mem_toHighGoodFamily_height H (hσ_mem n).2) hg0 ht0_end
  have hcopy := fun a : Fin (q + 2) =>
    stage_end_tendsto_of_goodEndRec hks_pos hks_lim hDp_lim hDm_lim L H.strictMono_sub' H.hJ_top hidx_mono
      (fun n => (hp_all a n).hcons) (fun n => mem_toHighGoodFamily_height H ((hσ_mem n).1 a).1) (hgN a)
      ((htN a).comp hσ_mono.tendsto_atTop)
  let lastIdx : Fin (q + 2) := Fin.last (q + 1)
  obtain ⟨⟨χL0, hregL0⟩, hXEL0, ⟨χR0, hregR0⟩, hXER0, ⟨CL0⟩, ⟨CR0⟩⟩ := goodEndRec_crossing_props hDp hDm hC hRP hg0
  obtain ⟨⟨χL', hregL'⟩, hXEL', ⟨χR', hregR'⟩, hXER', _, _⟩ := goodEndRec_crossing_props hDp hDm hC hRP (hgN lastIdx)
  obtain ⟨hg_pos, hrecL, hrecR, hmatch_ev⟩ := pair_germ_eval_match_of_nodes hDp hDm hC
    (fun n => hks_pos _) (hks_lim.comp hcomp_mono.tendsto_atTop) (hh_lim.comp hcomp_mono.tendsto_atTop)
    (hDp_lim.comp hcomp_mono.tendsto_atTop) (hDm_lim.comp hcomp_mono.tendsto_atTop)
    (fun n => H.SD (idx n)) (fun n => L.SL (sub' (idx n)))
    (fun n => H.hB0 (idx n)) (fun n => H.hB_step (idx n)) (fun n => H.hB_avoid (idx n))
    (GF.hCB k) (GF.hCT k) H.hκ_pos H.hκ_lt1 (GF.hW1 k) (GF.hB2 k) (GF.hM_nn k) (GF.hL_ge k) (GF.hM_ge k)
    (GF.hCB k') (GF.hCT k') (GF.hW1 k') (GF.hM_nn k')
    hp0 (hp_all lastIdx) (fun a => hp_all a.castSucc) hg_lim hδ_sep hτ_lt hτ_ball hτ_sep
    (fun n => (hδ_bds (σ n)).2) (hδ_lim.comp hσ_mono.tendsto_atTop)
    (fun n => by
      have hm := ((hσ_mem n).1 lastIdx).2
      rwa [show (Fin.snoc τ_node τ : Fin (q + 2) → ℝ) lastIdx = τ from @Fin.snoc_last (q + 1) (fun _ => ℝ) τ τ_node] at hm)
    (fun a n => by
      have hm := ((hσ_mem n).1 a.castSucc).2
      rwa [show (Fin.snoc τ_node τ : Fin (q + 2) → ℝ) a.castSucc = τ_node a from @Fin.snoc_castSucc (q + 1) (fun _ => ℝ) τ τ_node a] at hm)
    hp0_top hjp0_top hΔp0_top (hcopy lastIdx).2.2.2.2.2.2.2.2.1 (hcopy lastIdx).2.2.2.2.2.2.2.2.2.1
    (fun a => (hcopy a.castSucc).2.2.2.2.2.2.2.2.1) (fun a => (hcopy a.castSucc).2.2.2.2.2.2.2.2.2.1)
    hg0.2.2.1 hg0.2.2.2.2.2.2.1 (hgN lastIdx).2.2.1 (hgN lastIdx).2.2.2.2.2.2.1
    (fun a => (hgN a.castSucc).2.2.1) (fun a => (hgN a.castSucc).2.2.2.2.2.2.1)
    hfL0 hHL0 heL0 hfR0 hHR0 heR0
    (hcopy lastIdx).1 (hcopy lastIdx).2.1 ((hcopy lastIdx).2.2.1 0) (hcopy lastIdx).2.2.2.1
    (hcopy lastIdx).2.2.2.2.1 (hcopy lastIdx).2.2.2.2.2.1
    (((hcopy lastIdx).2.2.2.2.2.2.1 0).congr fun n => by simp only [add_zero]) (hcopy lastIdx).2.2.2.2.2.2.2.1
    (fun a => (hcopy a.castSucc).1) (fun a => (hcopy a.castSucc).2.1)
    (fun a => (hcopy a.castSucc).2.2.2.2.1) (fun a => (hcopy a.castSucc).2.2.2.2.2.1)
    (radianLiftProj_radianTorusLift _) (radianLiftProj_radianTorusLift _)
    hregL0 hXEL0 hregR0 hXER0 hregL' hXEL' hregR' hXER' CL0 CR0
  exact ⟨hg_pos, canonRecenterValid_of_recentering hregL0 CL0 hrecL,
    canonRecenterValid_of_recentering hregR0 CR0 hrecR, hmatch_ev⟩

/-- On each indicator stratum `Ω_good k = { ω | ((CS.z_aux ω).2 k : ℝ) = 1 }` and for every
`|τ| < endTransferRadius (GF.C_T k) (1 / 2) (GF.B_term k) (GF.L_max k) (GF.M_end k)`, the limiting
germ `g = (CS.z_aux ω).1` has positive radius `0 < g.1`, two-sided `CanonRecenterValid`, and
exact `SL(2, ℝ)` matching of both `(canonRecenter τ X_L).E` and `(canonRecenter τ X_L).Y` whenever
`|τ| < g.1`. -/
theorem singlePeak_fixed_tau_germ_match {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (hRP : RegularProfilesProp)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel)
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel H.δ₀
      GermIndSpace (germIndAuxRec H.toHighGoodFamily))
    (k : ℕ) {τ : ℝ}
    (hτ_lt : |τ| < endTransferRadius (H.toHighGoodFamily.C_T k) (1 / 2)
      (H.toHighGoodFamily.B_term k) (H.toHighGoodFamily.L_max k) (H.toHighGoodFamily.M_end k)) :
    let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
    let X_L : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω => limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω)
    let X_R : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω => limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω)
    ∀ᵐ ω ∂(CS.ℙ_s.restrict { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 }),
      0 < ((CS.z_aux ω).1.1 : ℝ) ∧
      CanonRecenterValid (X_L ω) τ ∧ CanonRecenterValid (X_R ω) τ ∧
      (|τ| < ((CS.z_aux ω).1.1 : ℝ) →
        let L_mat := limInwardFrameInv false (limX (CS.w_R ω) 0).1 *
          evalGerm (CS.z_aux ω).1 τ * limInwardFrame true (limX (CS.w_L ω) 0).1
        (evalGerm (CS.z_aux ω).1 τ).det = 1 ∧
        matApp L_mat (canonRecenter τ (X_L ω)).E = (canonRecenter τ (X_R ω)).E ∧
        matApp L_mat (canonRecenter τ (X_L ω)).Y = (canonRecenter τ (X_R ω)).Y) := by
  let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
  have _ : IsProbabilityMeasure CS.ℙ_s := CS.isProb_s
  let GF := H.toHighGoodFamily
  let r_k : ℝ := endTransferRadius (GF.C_T k) (1 / 2) (GF.B_term k) (GF.L_max k) (GF.M_end k)
  have hrk_pos : 0 < r_k := endTransferRadius_pos (GF.hCT k) (GF.hB2 k) (GF.hM_nn k)
  let q : ℕ := armShearDeg H.κ
  let τ_node : Fin (q + 1) → ℝ := fun a => ((a.val : ℝ) / ((q + 2 : ℕ) : ℝ)) * (r_k / 2)
  let δ_sep : ℝ := r_k / (4 * ((q + 2 : ℕ) : ℝ))
  have hδ_sep : 0 < δ_sep := by dsimp only [δ_sep]; positivity
  have hτ_ball : ∀ a : Fin (q + 1), |τ_node a| < r_k := fun a => by
    dsimp only [τ_node]
    have hnn : 0 ≤ ((a.val : ℝ) / ((q + 2 : ℕ) : ℝ)) * (r_k / 2) := by positivity
    rw [abs_of_nonneg hnn]
    have hlt1 : (a.val : ℝ) / ((q + 2 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_of_lt a.isLt)
    nlinarith
  have hτ_sep : ∀ a b : Fin (q + 1), a ≠ b → 2 * δ_sep ≤ |τ_node a - τ_node b| := fun a b hab => by
    dsimp only [τ_node, δ_sep]
    have hdiff : ((a.val : ℝ) / ((q + 2 : ℕ) : ℝ)) * (r_k / 2) - ((b.val : ℝ) / ((q + 2 : ℕ) : ℝ)) * (r_k / 2) =
        (((a.val : ℝ) - (b.val : ℝ)) * (r_k / (2 * ((q + 2 : ℕ) : ℝ)))) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r_k / (2 * ((q + 2 : ℕ) : ℝ)))]
    have hge1 : (1 : ℝ) ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_of_neg (by linarith [show (a.val : ℝ) < (b.val : ℝ) by exact_mod_cast h])]
        have : (a.val + 1 : ℕ) ≤ b.val := h
        have : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast this
        linarith
      · rw [abs_of_pos (by linarith [show (b.val : ℝ) < (a.val : ℝ) by exact_mod_cast h])]
        have : (b.val + 1 : ℕ) ≤ a.val := h
        have : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast this
        linarith
    have h2 : 2 * (r_k / (4 * ((q + 2 : ℕ) : ℝ))) = 1 * (r_k / (2 * ((q + 2 : ℕ) : ℝ))) := by ring
    rw [h2]; exact mul_le_mul_of_nonneg_right hge1 (by positivity)
  let τ_all : Fin (q + 2) → ℝ := Fin.snoc τ_node τ
  obtain ⟨ψ, δ_seq, Ω_c, mΩ_c, ℙ_c, stg_c, lim0, limN, hψ_mono, hδ_bds, hδ_lim, hℙ_c_prob,
    _, hlim0_m, hlimN_m, hlaw0, hlawN, hae_c, hio_copies, _⟩ :=
    exists_coupled_multi_peak_limit L H GF CS (N := q + 2) τ_all
  let _ : MeasurableSpace Ω_c := mΩ_c
  let CS_full : CS.Ω_s → FullRecSpace := fun ω =>
    ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)), CS.z_aux ω)
  have hCS_full_m : Measurable CS_full :=
    (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
      ((CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R)).prodMk CS.measurable_z_aux)
  let CS_end : CS.Ω_s → EndRecSpace := fun ω => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))
  have hCS_end_m : Measurable CS_end :=
    (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
      (CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R))
  have hae_CS_good := ae_mem_GoodEndRecSet hDp hDm L hℓ_nn hℓ_lt CS
  have hGood_m := measurableSet_GoodEndRecSet D_plus D_minus L.C₁ hC
  have hae_c0_good : ∀ᵐ ω ∂ℙ_c, ((lim0 ω).1, (lim0 ω).2.1) ∈ GoodEndRecSet D_plus D_minus L.C₁ hC := by
    let proj : FullRecSpace → EndRecSpace := fun z => (z.1, z.2.1)
    have hproj_m : Measurable proj := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [ae_iff, show { a | ((lim0 a).1, (lim0 a).2.1) ∉ GoodEndRecSet D_plus D_minus L.C₁ hC } =
        (proj ∘ lim0) ⁻¹' (GoodEndRecSet D_plus D_minus L.C₁ hC)ᶜ from rfl,
      ← Measure.map_apply (hproj_m.comp hlim0_m) hGood_m.compl, ← Measure.map_map hproj_m hlim0_m, hlaw0,
      Measure.map_map hproj_m hCS_full_m, Measure.map_apply (hproj_m.comp hCS_full_m) hGood_m.compl]
    exact ae_iff.mp hae_CS_good
  have hae_cN_good : ∀ᵐ ω ∂ℙ_c, ∀ a : Fin (q + 2), limN ω a ∈ GoodEndRecSet D_plus D_minus L.C₁ hC := by
    refine ae_all_iff.mpr fun a => ?_
    have hma : Measurable (fun ω => limN ω a) :=
      (@measurable_pi_apply (Fin (q + 2)) (fun _ => EndRecSpace) (fun _ => inferInstance) a).comp hlimN_m
    rw [ae_iff, show { ω | limN ω a ∉ GoodEndRecSet D_plus D_minus L.C₁ hC } =
        (fun ω => limN ω a) ⁻¹' (GoodEndRecSet D_plus D_minus L.C₁ hC)ᶜ from rfl,
      ← Measure.map_apply hma hGood_m.compl, hlawN a, Measure.map_apply hCS_end_m hGood_m.compl]
    exact ae_iff.mp hae_CS_good
  have hio_ae : ∀ᵐ ω ∂ℙ_c, ∃ k' : ℕ, ∃ᶠ m in atTop, ∀ a : Fin (q + 2),
      (stg_c m ω).2 a ∈ GF.G k' (CS.sub_s (ψ m)) ∧
      PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ_all a) (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 a) := by
    rw [ae_iff]; refine le_antisymm ?_ zero_le
    have hle : ∀ k' : ℕ, ℙ_c { ω : Ω_c | ¬ ∃ k' : ℕ, ∃ᶠ m in atTop, ∀ a : Fin (q + 2),
        (stg_c m ω).2 a ∈ GF.G k' (CS.sub_s (ψ m)) ∧
        PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ_all a) (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 a) } ≤
        ENNReal.ofReal (((q + 2 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) := fun k' =>
      (measure_mono fun ω hω => by intro hfreq; exact hω ⟨k', hfreq⟩).trans (hio_copies k')
    have hlim0 : Tendsto (fun k' : ℕ => ENNReal.ofReal (((q + 2 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    exact ge_of_tendsto hlim0 (Eventually.of_forall hle)
  have hGM_m := measurableSet_GoodMatchAt hDp hDm hC τ
  have hae_match_c : ∀ᵐ ω ∂ℙ_c, ((lim0 ω).2.2.2 (k : ℤ) : ℝ) = 1 → lim0 ω ∈ GoodMatchAt hDp hDm hC τ := by
    filter_upwards [hae_c, hae_c0_good, hae_cN_good, hio_ae] with ω htc hg0 hgN ⟨k', hfreq⟩ hk1
    exact singlePeak_germ_match_pointwise hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim L hRP H CS k
      hδ_sep hτ_lt hτ_ball hτ_sep hψ_mono hδ_bds hδ_lim htc.1 htc.2 hg0 hgN hfreq hk1
  have hk_m : MeasurableSet { z : FullRecSpace | (z.2.2.2 (k : ℤ) : ℝ) = 1 } :=
    (measurable_subtypeVal.comp ((measurable_pi_apply (k : ℤ)).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))) (measurableSet_singleton 1)
  have hbad_zero : CS.ℙ_s (CS_full ⁻¹' ({ z : FullRecSpace | (z.2.2.2 (k : ℤ) : ℝ) = 1 } ∩ (GoodMatchAt hDp hDm hC τ)ᶜ)) = 0 := by
    rw [← Measure.map_apply hCS_full_m (hk_m.inter hGM_m.compl), ← hlaw0,
      Measure.map_apply hlim0_m (hk_m.inter hGM_m.compl)]
    have hset : lim0 ⁻¹' ({ z : FullRecSpace | (z.2.2.2 (k : ℤ) : ℝ) = 1 } ∩ (GoodMatchAt hDp hDm hC τ)ᶜ) =
        { ω : Ω_c | ¬ (((lim0 ω).2.2.2 (k : ℤ) : ℝ) = 1 → lim0 ω ∈ GoodMatchAt hDp hDm hC τ) } := by
      ext ω; simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_imp]
    rw [hset]; exact ae_iff.mp hae_match_c
  have hk_s : MeasurableSet { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 } :=
    (measurable_subtypeVal.comp ((measurable_pi_apply (k : ℤ)).comp
      (measurable_snd.comp CS.measurable_z_aux))) (measurableSet_singleton 1)
  dsimp only
  rw [ae_restrict_iff' hk_s, ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hbad_zero
  simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, CS_full, GoodMatchAt,
    endCrossing, ↓reduceIte, Bool.false_eq_true, unsquashReal_squashToI1] at hω ⊢
  exact not_imp.mp hω

end

end SmallParameterStandardMap.TwoPeak.R18
