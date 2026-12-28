module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b2b1a_SectionCutHelpers
public import Mathlib.Topology.Separation.CountableSeparatingOn

@[expose] public section

/-!
# `R02` Stage 5b2b1b: Pointwise Pushforward `mkPointwiseReturnSection`

Builds on `Step5b2b1a_SectionCutHelpers` to construct `mkPointwiseReturnSection` in three lean steps:
1. `EmbInvData` / `mkEmbInvData`: constructs the Borel inverse `invEmb : Torus → Bool × ℝ × ℝ`
   via Lusin–Souslin (`MeasurableSet.image_of_measurable_injOn`) and proves the exact two-sheet
   area pullback `area (embPair '' S) = c_area * coordMeas S`.
2. `mkPushforwardMeasures`: lifts `MeasurePreserving` of `coordReturn` and `coordRev` on
   `coordMeas.restrict A_coord` to `sec.returnMap` and `revInv` on `sec.prob`.
3. `mkPointwiseReturnSection`: assembles the genuine physical `ReturnSection k` and full
   `PointwiseReturnBundle`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Borel inverse embedding `invEmb` and exact two-sheet area pullback -/

structure EmbInvData (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (k b_k r_emb : ℝ) where
  invEmb : SmallParameterStandardMap.Torus → Bool × ℝ × ℝ
  hemb_sheet_m : ∀ i : Bool, Measurable (sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i) ∧
    Measurable (sectionEmbJacMat pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i)
  hemb_meas : Measurable (fun p : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k p.1 p.2)
  hinv_meas : Measurable invEmb
  hinv_mem : ∀ z : SmallParameterStandardMap.Torus, (invEmb z).2.1 ∈ Ico (0 : ℝ) 1
  hinv_emb : ∀ {p : Bool × ℝ × ℝ}, p.2.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2.2| < r_emb →
    invEmb (sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k p.1 p.2) = p
  himg_meas : ∀ {S : Set (Bool × ℝ × ℝ)}, MeasurableSet S →
    S ⊆ { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2.2| < r_emb } →
    MeasurableSet ((fun p : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k p.1 p.2) '' S)
  harea_emb : ∀ {S : Set (Bool × ℝ × ℝ)}, MeasurableSet S →
    S ⊆ { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2.2| < r_emb } →
    SmallParameterStandardMap.area ((fun p : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k p.1 p.2) '' S) =
      ENNReal.ofReal (SmallParameterStandardMap.aScale k * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * b_k / (4 * Real.pi ^ 2)) *
        coordMeas S

noncomputable def mkEmbInvData {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {k b_k r_emb : ℝ}
    (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀')
    (hh14 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4) (hb0 : 0 < b_k)
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4)
    (hr_emb_le : r_emb ≤ loc.r_E)
    (hsq : ∀ (i : Bool) (p : ℝ × ℝ), p.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2| < r_emb →
      sectionEmbTurn pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
    (hinj : InjOn (fun q : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k q.1 q.2)
      { q | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * q.2.2| < r_emb }) :
    EmbInvData pack ρ₂_s loc k b_k r_emb := by
  classical
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  let embPair : Bool × ℝ × ℝ → SmallParameterStandardMap.Torus := fun p => sectionEmb pack ρ₂_s loc K b_k p.1 p.2
  have hemb_sheet_m : ∀ i : Bool, Measurable (sectionEmb pack ρ₂_s loc K b_k i) ∧
      Measurable (sectionEmbJacMat pack ρ₂_s loc K b_k i) := fun i =>
    sectionEmb_and_jacMat_measurable hρ_pos loc hK0 hKK' hh14 i (ht₀ i)
  have hemb_meas : Measurable embPair :=
    measurable_bool_prod (hemb_sheet_m true).1 (hemb_sheet_m false).1
  let D : Set (Bool × ℝ × ℝ) := { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2.2| < r_emb }
  have hD_meas : MeasurableSet D :=
    (measurableSet_Ico.preimage (measurable_fst.comp measurable_snd)).inter
      (isOpen_lt (continuous_abs.comp (continuous_const.mul (continuous_snd.comp continuous_snd)))
        continuous_const).measurableSet
  have himg_meas : ∀ {S : Set (Bool × ℝ × ℝ)}, MeasurableSet S → S ⊆ D → MeasurableSet (embPair '' S) :=
    fun hS hSD => hS.image_of_measurable_injOn hemb_meas (hinj.mono hSD)
  let invEmb : SmallParameterStandardMap.Torus → Bool × ℝ × ℝ := fun z =>
    if hz : ∃ p ∈ D, embPair p = z then Classical.choose hz else (true, 0, 0)
  have hinv_emb : ∀ {p : Bool × ℝ × ℝ}, p.2.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2.2| < r_emb →
      invEmb (embPair p) = p := fun {p} hp1 hp2 => by
    have hp : p ∈ D := ⟨hp1, hp2⟩
    have hex : ∃ q ∈ D, embPair q = embPair p := ⟨p, hp, rfl⟩
    simp only [invEmb, hex, ↓reduceDIte]
    exact hinj (Classical.choose_spec hex).1 hp (Classical.choose_spec hex).2
  have hinv_mem : ∀ z : SmallParameterStandardMap.Torus, (invEmb z).2.1 ∈ Ico (0 : ℝ) 1 := fun z => by
    dsimp [invEmb]; split_ifs with hz
    · exact (Classical.choose_spec hz).1.1
    · exact ⟨le_rfl, zero_lt_one⟩
  have hinv_meas : Measurable invEmb := fun S hS => by
    have hpre : invEmb ⁻¹' S = embPair '' (S ∩ D) ∪ (if (true, 0, 0) ∈ S then (embPair '' D)ᶜ else ∅) := by
      ext z; simp only [mem_preimage, mem_union]
      by_cases hz : ∃ p ∈ D, embPair p = z
      · have hmemD : z ∈ embPair '' D := hz
        have hnotc : z ∉ (if (true, 0, 0) ∈ S then (embPair '' D)ᶜ else ∅) := by
          split_ifs <;> simp [hmemD]
        simp only [hnotc, or_false, invEmb, hz, ↓reduceDIte]
        constructor
        · intro h1; exact ⟨Classical.choose hz, ⟨h1, (Classical.choose_spec hz).1⟩, (Classical.choose_spec hz).2⟩
        · rintro ⟨q, ⟨hqS, hqD⟩, rfl⟩
          rwa [hinj (Classical.choose_spec hz).1 hqD (Classical.choose_spec hz).2]
      · have hnot1 : z ∉ embPair '' (S ∩ D) := by rintro ⟨q, ⟨_, hqD⟩, rfl⟩; exact hz ⟨q, hqD, rfl⟩
        have hnotD : z ∉ embPair '' D := by rintro ⟨q, hqD, rfl⟩; exact hz ⟨q, hqD, rfl⟩
        simp only [hnot1, false_or, invEmb, hz, ↓reduceDIte]
        split_ifs with h0 <;> simp [h0, hnotD]
    rw [hpre]
    refine (himg_meas (hS.inter hD_meas) inter_subset_right).union ?_
    split_ifs
    · exact (himg_meas hD_meas Subset.rfl).compl
    · exact MeasurableSet.empty
  have harea_emb : ∀ {S : Set (Bool × ℝ × ℝ)}, MeasurableSet S → S ⊆ D →
      SmallParameterStandardMap.area (embPair '' S) =
        ENNReal.ofReal (SmallParameterStandardMap.aScale k * Splitting.R01.hSaddle K * b_k / (4 * Real.pi ^ 2)) *
          coordMeas S := fun {S} hS hSD => by
    let St : Set (ℝ × ℝ) := Prod.mk true ⁻¹' S
    let Sf : Set (ℝ × ℝ) := Prod.mk false ⁻¹' S
    have hSt_m : MeasurableSet St := hS.preimage measurable_prodMk_left
    have hSf_m : MeasurableSet Sf := hS.preimage measurable_prodMk_left
    have hSt_sub : St ⊆ { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2| < r_emb } := fun p hp => hSD hp
    have hSf_sub : Sf ⊆ { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2| < r_emb } := fun p hp => hSD hp
    have hinj_i : ∀ i : Bool, InjOn (sectionEmb pack ρ₂_s loc K b_k i)
        { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2| < r_emb } := fun i a ha b hb hab =>
      congrArg Prod.snd (hinj (x₁ := (i, a)) (x₂ := (i, b)) ha hb hab)
    have hunion : embPair '' S = (sectionEmb pack ρ₂_s loc K b_k true '' St) ∪
        (sectionEmb pack ρ₂_s loc K b_k false '' Sf) := by
      ext z; constructor
      · rintro ⟨⟨i, q⟩, hq, rfl⟩; cases i
        · exact Or.inr ⟨q, hq, rfl⟩
        · exact Or.inl ⟨q, hq, rfl⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ⟨(true, q), hq, rfl⟩
        · exact ⟨(false, q), hq, rfl⟩
    have hdisj : Disjoint (sectionEmb pack ρ₂_s loc K b_k true '' St)
        (sectionEmb pack ρ₂_s loc K b_k false '' Sf) := Set.disjoint_left.mpr fun z ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩ => by
      have heq := hinj (x₁ := (true, a)) (x₂ := (false, b)) (hSt_sub ha) (hSf_sub hb) (haz.trans hbz.symm)
      exact Bool.noConfusion (congrArg Prod.fst heq)
    have hSf_img_m : MeasurableSet (sectionEmb pack ρ₂_s loc K b_k false '' Sf) := by
      have heq : sectionEmb pack ρ₂_s loc K b_k false '' Sf = embPair '' (S ∩ { p | p.1 = false }) := by
        ext z; constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨(false, q), ⟨hq, rfl⟩, rfl⟩
        · rintro ⟨⟨i, q⟩, ⟨hq, hi⟩, rfl⟩; cases hi; exact ⟨q, hq, rfl⟩
      rw [heq]
      exact himg_meas (hS.inter ((measurableSet_singleton false).preimage measurable_fst))
        (inter_subset_left.trans hSD)
    rw [hunion, measure_union hdisj hSf_img_m,
      sectionEmb_area_pullback hρ_pos loc hK0 hKK' hh14 hb0 hr_emb_le true (ht₀ true)
        (hsq true) (hinj_i true) hSt_m hSt_sub,
      sectionEmb_area_pullback hρ_pos loc hK0 hKK' hh14 hb0 hr_emb_le false (ht₀ false)
        (hsq false) (hinj_i false) hSf_m hSf_sub,
      coordMeas_apply hS, mul_add]
    rfl
  exact ⟨invEmb, hemb_sheet_m, hemb_meas, hinv_meas, hinv_mem, hinv_emb, himg_meas, harea_emb⟩

/-! ## 2. Pushforward measure preservation for `returnMap` and `revInv` -/

lemma pushforward_measure_props {k : ℝ} (sec : SmallParameterStandardMap.ReturnSection k)
    {embPair : Bool × ℝ × ℝ → SmallParameterStandardMap.Torus} {invEmb : SmallParameterStandardMap.Torus → Bool × ℝ × ℝ}
    {A_coord G_coord : Set (Bool × ℝ × ℝ)} {R_c J_c : Bool × ℝ × ℝ → Bool × ℝ × ℝ}
    {c_area : ℝ≥0∞}
    (hc_ne0 : c_area ≠ 0) (hc_neTop : c_area ≠ ⊤)
    (hemb_meas : Measurable embPair) (hinv_meas : Measurable invEmb)
    (hA_meas : MeasurableSet A_coord) (hG_sub : G_coord ⊆ A_coord)
    (hA_pos : 0 < coordMeas A_coord) (hA_fin : coordMeas A_coord < ⊤)
    (hcar_eq : sec.carrier = embPair '' A_coord)
    (hgood_meas : MeasurableSet (embPair '' G_coord))
    (hcar_diff_null : SmallParameterStandardMap.area (sec.carrier \ (embPair '' G_coord)) = 0)
    (hinv_emb : ∀ p ∈ A_coord, invEmb (embPair p) = p)
    (harea_emb : ∀ {S : Set (Bool × ℝ × ℝ)}, MeasurableSet S → S ⊆ A_coord →
      SmallParameterStandardMap.area (embPair '' S) = c_area * coordMeas S)
    (hR_mp : MeasurePreserving R_c (coordMeas.restrict A_coord) (coordMeas.restrict A_coord))
    (hJ_mp : MeasurePreserving J_c (coordMeas.restrict A_coord) (coordMeas.restrict A_coord))
    (hret_eq : ∀ p ∈ G_coord, sec.returnMap (embPair p) = embPair (R_c p)) :
    sec.prob (embPair '' G_coord) = 1 ∧
    MeasurePreserving sec.returnMap sec.prob sec.prob ∧
    MeasurePreserving (fun z => embPair (J_c (invEmb z))) sec.prob sec.prob := by
  have harea_car : SmallParameterStandardMap.area sec.carrier = c_area * coordMeas A_coord := by
    rw [hcar_eq]; exact harea_emb hA_meas Subset.rfl
  have harea_pos : 0 < SmallParameterStandardMap.area sec.carrier := by
    rw [harea_car]; exact ENNReal.mul_pos hc_ne0 hA_pos.ne'
  have harea_fin : SmallParameterStandardMap.area sec.carrier ≠ ⊤ := by
    rw [harea_car]; exact ENNReal.mul_ne_top hc_neTop hA_fin.ne
  let μ_coord : Measure (Bool × ℝ × ℝ) := (coordMeas A_coord)⁻¹ • coordMeas.restrict A_coord
  have hemb_mp : MeasurePreserving embPair μ_coord sec.prob := by
    refine ⟨hemb_meas, Measure.ext fun E hE => ?_⟩
    rw [Measure.map_apply hemb_meas hE]; symm
    dsimp only [SmallParameterStandardMap.ReturnSection.prob, μ_coord]
    rw [Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hE,
      Measure.restrict_apply (hemb_meas hE), smul_eq_mul, smul_eq_mul]
    have himg : E ∩ sec.carrier = embPair '' (embPair ⁻¹' E ∩ A_coord) := by
      rw [hcar_eq]; ext z; constructor
      · rintro ⟨hzE, ⟨p, hpA, rfl⟩⟩; exact ⟨p, ⟨hzE, hpA⟩, rfl⟩
      · rintro ⟨p, ⟨hpE, hpA⟩, rfl⟩; exact ⟨hpE, ⟨p, hpA, rfl⟩⟩
    rw [himg, harea_emb ((hemb_meas hE).inter hA_meas) inter_subset_right, harea_car,
      ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_neTop), mul_assoc,
      mul_left_comm (coordMeas A_coord)⁻¹ c_area, ← mul_assoc c_area⁻¹ c_area,
      ENNReal.inv_mul_cancel hc_ne0 hc_neTop, one_mul]
  have hinv_mp : MeasurePreserving invEmb sec.prob μ_coord := by
    refine ⟨hinv_meas, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply hinv_meas hS, ← hemb_mp.measure_preimage (hinv_meas hS).nullMeasurableSet]
    dsimp only [μ_coord]
    rw [Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply (hemb_meas (hinv_meas hS)),
      Measure.restrict_apply hS]
    congr 2; ext p; simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h1, hpA⟩ => ⟨by rwa [hinv_emb p hpA] at h1, hpA⟩,
      fun ⟨h1, hpA⟩ => ⟨by rwa [hinv_emb p hpA], hpA⟩⟩
  have hgood_sub : embPair '' G_coord ⊆ sec.carrier := by rw [hcar_eq]; exact image_mono hG_sub
  have hgood_prob : sec.prob (embPair '' G_coord) = 1 := by
    dsimp only [SmallParameterStandardMap.ReturnSection.prob]
    rw [Measure.smul_apply, Measure.restrict_apply hgood_meas, inter_eq_left.mpr hgood_sub, smul_eq_mul]
    have heq : SmallParameterStandardMap.area (embPair '' G_coord) = SmallParameterStandardMap.area sec.carrier := by
      have h1 : sec.carrier = (embPair '' G_coord) ∪ (sec.carrier \ (embPair '' G_coord)) :=
        (Set.union_sdiff_cancel hgood_sub).symm
      calc SmallParameterStandardMap.area (embPair '' G_coord)
          = SmallParameterStandardMap.area (embPair '' G_coord) + 0 := (add_zero _).symm
        _ = SmallParameterStandardMap.area (embPair '' G_coord) + SmallParameterStandardMap.area (sec.carrier \ (embPair '' G_coord)) := by
            rw [hcar_diff_null]
        _ = SmallParameterStandardMap.area sec.carrier := by
            rw [← measure_union disjoint_sdiff_self_right (sec.measurable_carrier.diff hgood_meas), ← h1]
    rw [heq, ENNReal.inv_mul_cancel harea_pos.ne' harea_fin]
  have hR_mp_prob : MeasurePreserving sec.returnMap sec.prob sec.prob := by
    have hR_mu : MeasurePreserving R_c μ_coord μ_coord := hR_mp.smul_measure (coordMeas A_coord)⁻¹
    have hconj : MeasurePreserving (embPair ∘ R_c ∘ invEmb) sec.prob sec.prob :=
      (hemb_mp.comp hR_mu).comp hinv_mp
    have hret_meas : Measurable sec.returnMap := by
      have hstd_c : Continuous (SmallParameterStandardMap.standardMap k) := by
        unfold SmallParameterStandardMap.standardMap
        have h1 : Continuous (fun z : SmallParameterStandardMap.Torus => ((k * SmallParameterStandardMap.sine z.1 : ℝ) : SmallParameterStandardMap.Circle)) :=
          QuotientAddGroup.continuous_mk.comp (continuous_const.mul (continuous_sine.comp continuous_fst))
        exact ((continuous_fst.add continuous_snd).add h1).prodMk (continuous_snd.add h1)
      intro S hS
      have hpre : sec.returnMap ⁻¹' S =
          ⋃ n : ℕ, (sec.returnTime ⁻¹' {n}) ∩ ((SmallParameterStandardMap.standardMap k)^[n] ⁻¹' S) := by
        ext z; simp [SmallParameterStandardMap.ReturnSection.returnMap]
      rw [hpre]
      exact MeasurableSet.iUnion fun n =>
        (sec.measurable_returnTime (measurableSet_singleton n)).inter ((hstd_c.iterate n).measurable hS)
    refine ⟨hret_meas, ?_⟩
    conv_rhs => rw [← hconj.map_eq]
    refine Measure.map_congr ?_
    have hprob_good : ∀ᵐ z ∂sec.prob, z ∈ embPair '' G_coord := by
      rw [ae_iff, show { z | z ∉ embPair '' G_coord } = (embPair '' G_coord)ᶜ from rfl]
      dsimp only [SmallParameterStandardMap.ReturnSection.prob]
      rw [Measure.smul_apply, Measure.restrict_apply hgood_meas.compl, smul_eq_mul,
        show (embPair '' G_coord)ᶜ ∩ sec.carrier = sec.carrier \ (embPair '' G_coord) by ext z; simp [and_comm],
        hcar_diff_null, mul_zero]
    filter_upwards [hprob_good] with z hz
    rcases hz with ⟨p, hpG, rfl⟩
    simp only [Function.comp_apply, hinv_emb p (hG_sub hpG)]
    exact hret_eq p hpG
  have hJ_mp_prob : MeasurePreserving (fun z => embPair (J_c (invEmb z))) sec.prob sec.prob := by
    have hJ_mu : MeasurePreserving J_c μ_coord μ_coord := hJ_mp.smul_measure (coordMeas A_coord)⁻¹
    exact (hemb_mp.comp hJ_mu).comp hinv_mp
  exact ⟨hgood_prob, hR_mp_prob, hJ_mp_prob⟩

/-! ## 3. Main pointwise pushforward builder `mkPointwiseReturnSection` -/

/-- Pointwise pushforward construction of the physical `ReturnSection k` and all its
flat-chart, area, measure-preservation, involution, and good-carrier dynamical properties. -/
noncomputable def mkPointwiseReturnSection {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {k b_k C C₁ M_log M_ret r_emb r_min : ℝ}
    (hd : PointwiseSectionData pack ρ₂_s loc k b_k C C₁ M_log M_ret r_emb r_min) :
    PointwiseReturnBundle pack ρ₂_s loc k b_k C C₁ M_log M_ret := by
  classical
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; have := hd.hk0; positivity
  have hKK₀ : K ≤ pack.K₀ := hd.hKK'.trans loc.hK₀'_le
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  have ha0 : 0 < SmallParameterStandardMap.aScale k := by
    have : SmallParameterStandardMap.aScale k = aOfK K := rfl
    rw [this]; exact aOfK_pos hK0
  -- Extract collar confinement witnesses `(γ_pos, γ_neg, W_inv)`
  set γ_pos : Bool → ℝ → ℝ := Classical.choose hd.conf
  have hconf1 := Classical.choose_spec hd.conf
  set γ_neg : Bool → ℝ → ℝ := Classical.choose hconf1
  have hconf2 := Classical.choose_spec hconf1
  set W_inv : Bool → ℂ × ℂ → ℂ × ℂ := Classical.choose hconf2
  have hconfData : CollarConfData pack ρ₂_s loc K b_k C γ_pos γ_neg W_inv := Classical.choose_spec hconf2
  -- Coordinate confinement, measure preservation, and good set `G_coord`
  set R_c := coordReturn pack ρ₂_s loc K b_k C
  set R_inv := coordReturnInv pack ρ₂_s loc K b_k C W_inv
  set J_c := coordRev pack ρ₂_s loc K b_k C
  let Ω_trap : Set (Bool × ℝ × ℝ) := { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ γ_neg p.1 p.2.1 < p.2.2 ∧ p.2.2 < γ_pos p.1 p.2.1 }
  let A_coord : Set (Bool × ℝ × ℝ) := { p | p ∈ Ω_trap ∧ p.2.2 ≠ 0 ∧ J_c p ∈ Ω_trap }
  have hconf :
      (∀ i : Bool, ∀ x ∈ Ico (0 : ℝ) 1, ∀ w : ℝ, w ≠ 0 → |w| < C / h - 3 * C → (i, x, w) ∈ A_coord) ∧
      (∀ p ∈ A_coord, p.2.1 ∈ Ico (0 : ℝ) 1 ∧ p.2.2 ≠ 0 ∧ |p.2.2| < C / h + 3 * C ∧ |h * p.2.2| < (3 / 2 : ℝ) * C) ∧
      (∀ p ∈ A_coord, J_c p ∈ A_coord ∧ J_c (J_c p) = p) ∧
      (∀ p ∈ A_coord,
        let w' := (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re
        |h * w'| < (3 / 2 : ℝ) * C ∧
        (w' ≠ 0 → R_c p ∈ A_coord ∧ R_inv (R_c p) = p ∧ J_c (R_c p) = R_inv (J_c p) ∧ R_c (J_c (R_c p)) = J_c p)) ∧
      (∀ q ∈ A_coord,
        let w_b := (R_inv q).2.2
        |h * w_b| < (3 / 2 : ℝ) * C ∧
        (w_b ≠ 0 → R_inv q ∈ A_coord ∧ R_c (R_inv q) = q ∧ J_c (R_inv q) = R_c (J_c q))) :=
    collar_trapped_region_pointwise hconfData
  obtain ⟨hA_in, hA_out, _, hR_A, _⟩ := hconf
  have hgm :
      MeasurableSet A_coord ∧
      Measurable R_c ∧ Measurable R_inv ∧ Measurable J_c ∧
      0 < coordMeas A_coord ∧ coordMeas A_coord < ⊤ ∧
      |(coordMeas A_coord).toReal - 4 * C / h| ≤ 12 * C ∧
      (∃ G_coord : Set (Bool × ℝ × ℝ),
        MeasurableSet G_coord ∧ G_coord ⊆ A_coord ∧ coordMeas (A_coord \ G_coord) = 0 ∧
        (∀ p ∈ G_coord,
          p.2.2 ≠ 0 ∧ (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re ≠ 0 ∧
          R_c p ∈ G_coord ∧ R_inv p ∈ G_coord ∧ J_c p ∈ G_coord ∧
          R_inv (R_c p) = p ∧ R_c (R_inv p) = p ∧ J_c (J_c p) = p ∧ R_c (J_c (R_c p)) = J_c p)) ∧
      MeasurePreserving R_c (coordMeas.restrict A_coord) (coordMeas.restrict A_coord) ∧
      MeasurePreserving J_c (coordMeas.restrict A_coord) (coordMeas.restrict A_coord) :=
    collar_goodSet_and_measure_pointwise hconfData hd.hW_det
  obtain ⟨hA_meas, hR_meas, hRinv_meas, hJ_meas, hA_pos, hA_fin, hA_law, hG_ex, hR_mp, hJ_mp⟩ := hgm
  set G_coord : Set (Bool × ℝ × ℝ) := Classical.choose hG_ex
  have hG_spec : MeasurableSet G_coord ∧ G_coord ⊆ A_coord ∧ coordMeas (A_coord \ G_coord) = 0 ∧
      ∀ p ∈ G_coord,
        p.2.2 ≠ 0 ∧ (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re ≠ 0 ∧
        R_c p ∈ G_coord ∧ R_inv p ∈ G_coord ∧ J_c p ∈ G_coord ∧
        R_inv (R_c p) = p ∧ R_c (R_inv p) = p ∧ J_c (J_c p) = p ∧ R_c (J_c (R_c p)) = J_c p :=
    Classical.choose_spec hG_ex
  obtain ⟨hG_meas, hG_sub, hG_null, hG_inv⟩ := hG_spec
  -- Embedding inverse and area pullback
  let ei := mkEmbInvData hρ_pos loc hd.hk0 hd.hKK' hd.hh14 hd.hb0 hd.ht₀ hd.hr_emb_le hd.hsq hd.hinj
  let embPair : Bool × ℝ × ℝ → SmallParameterStandardMap.Torus := fun p => sectionEmb pack ρ₂_s loc K b_k p.1 p.2
  let D : Set (Bool × ℝ × ℝ) := { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2.2| < r_emb }
  have hbw_lt_min : ∀ w : ℝ, |h * w| < 2 * C → |b_k * w| < min r_min (pack.RA / 32) := fun w hw => by
    rw [abs_mul, abs_of_pos hh0] at hw; rw [abs_mul, abs_of_pos hd.hb0]
    exact (mul_lt_mul_of_pos_left ((lt_div_iff₀' hh0).mpr hw) hd.hb0).trans hd.hbr_lt
  have hbw_lt_rmin : ∀ w : ℝ, |h * w| < 2 * C → |b_k * w| < r_min := fun w hw =>
    (hbw_lt_min w hw).trans_le (min_le_left _ _)
  have hbw_lt_remb : ∀ w : ℝ, |h * w| < 2 * C → |b_k * w| < r_emb := fun w hw =>
    (hbw_lt_rmin w hw).trans_le hd.hr_min_le
  have hbw_lt_rE : ∀ w : ℝ, |h * w| < 2 * C → |b_k * w| < loc.r_E := fun w hw =>
    (hbw_lt_remb w hw).trans_le hd.hr_emb_le
  have hbw_lt_32 : ∀ w : ℝ, |h * w| < 2 * C → |b_k * w| < pack.RA / 32 := fun w hw =>
    (hbw_lt_min w hw).trans_le (min_le_right _ _)
  have hA_sub_D : A_coord ⊆ D := fun p hp =>
    ⟨(hA_out p hp).1, hbw_lt_remb p.2.2 (by linarith [(hA_out p hp).2.2.2, hd.hC])⟩
  have hinv_emb : ∀ {p : Bool × ℝ × ℝ}, p ∈ D → ei.invEmb (embPair p) = p := fun hp => ei.hinv_emb hp.1 hp.2
  set c_area_r : ℝ := SmallParameterStandardMap.aScale k * h * b_k / (4 * Real.pi ^ 2)
  have hc_area_pos : 0 < c_area_r := by have := hd.hb0; positivity
  set c_area : ℝ≥0∞ := ENNReal.ofReal c_area_r
  -- Carrier, goodCarrier, and section functions
  let carrier : Set SmallParameterStandardMap.Torus := embPair '' A_coord
  let goodCarrier : Set SmallParameterStandardMap.Torus := embPair '' G_coord
  have hcar_meas : MeasurableSet carrier := ei.himg_meas hA_meas hA_sub_D
  have hgood_meas : MeasurableSet goodCarrier := ei.himg_meas hG_meas (hG_sub.trans hA_sub_D)
  have harea_car : SmallParameterStandardMap.area carrier = c_area * coordMeas A_coord := ei.harea_emb hA_meas hA_sub_D
  have hcar_diff_null : SmallParameterStandardMap.area (carrier \ goodCarrier) = 0 := by
    have heq : carrier \ goodCarrier = embPair '' (A_coord \ G_coord) := by
      ext z; constructor
      · rintro ⟨⟨p, hpA, rfl⟩, hnot⟩; exact ⟨p, ⟨hpA, fun hpG => hnot ⟨p, hpG, rfl⟩⟩, rfl⟩
      · rintro ⟨p, ⟨hpA, hpnot⟩, rfl⟩
        refine ⟨⟨p, hpA, rfl⟩, fun ⟨q, hqG, hqz⟩ => hpnot ?_⟩
        rwa [← hd.hinj (hA_sub_D (hG_sub hqG)) (hA_sub_D hpA) hqz]
    rw [heq, ei.harea_emb (hA_meas.diff hG_meas) (sdiff_subset.trans hA_sub_D), hG_null, mul_zero]
  have hkick_ret_m := measurable_kickMapCut_and_returnTimeCut
    (fun i p h1 h2 => ((hconfData.hW i).1 p h1 h2).1) hconfData.hP_cont
  have hretDeriv_m : Measurable (returnDerivCut pack ρ₂_s loc K b_k C) :=
    measurable_returnDerivCut (fun i p h1 h2 => ((hconfData.hW i).1 p h1 h2).1)
      (fun i x w hw => ((hconfData.hW i).2.1 x w hw.le).2.1) hd.hdel_diff
  let returnTime : SmallParameterStandardMap.Torus → ℕ := fun z => physReturnTimeCut pack ρ₂_s loc K b_k C (ei.invEmb z)
  let sheet : SmallParameterStandardMap.Torus → Bool := fun z => (ei.invEmb z).1
  let phaseLift : SmallParameterStandardMap.Torus → ℝ := fun z => (ei.invEmb z).2.1
  let phase : SmallParameterStandardMap.Torus → SmallParameterStandardMap.Circle := fun z => ((phaseLift z : ℝ) : SmallParameterStandardMap.Circle)
  let energy : SmallParameterStandardMap.Torus → ℝ := fun z => (ei.invEmb z).2.2
  let returnDeriv : SmallParameterStandardMap.Torus → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
    returnDerivCut pack ρ₂_s loc K b_k C (ei.invEmb z)
  let chartFrame : SmallParameterStandardMap.Torus → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
    (sectionEmbJacMat pack ρ₂_s loc K b_k (ei.invEmb z).1 (ei.invEmb z).2)⁻¹
  let stepBound : SmallParameterStandardMap.Torus → ℝ := fun z =>
    C₁ * (1 + |h * (ei.invEmb z).2.2|⁻¹ + |h * (R_c (ei.invEmb z)).2.2|⁻¹)
  let returnInv : SmallParameterStandardMap.Torus → SmallParameterStandardMap.Torus := fun z => embPair (R_inv (ei.invEmb z))
  let revInv : SmallParameterStandardMap.Torus → SmallParameterStandardMap.Torus := fun z => embPair (J_c (ei.invEmb z))
  -- Exact return identity on `G_coord`
  have hG_ret_eq : ∀ p ∈ G_coord,
      let w_out := kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))
      let X_out := w_out.1.re + delayReal pack ρ₂_s loc K b_k p.1 w_out.2.re
      R_c p = (if 0 < w_out.2.re then p.1 else !p.1, X_out - (⌊X_out⌋ : ℝ), w_out.2.re) ∧
      returnTime (embPair p) = physReturnTime pack ρ₂_s loc K b_k p.1 p.2 ∧
      0 < physWaitSteps pack ρ₂_s loc K b_k p.1 p.2 ∧
      (SmallParameterStandardMap.standardMap k)^[returnTime (embPair p)] (embPair p) = embPair (R_c p) ∧
      |(physReturnTime pack ρ₂_s loc K b_k p.1 p.2 : ℝ) -
        (3 / h) * (Real.log (h / b_k) - Real.log |h * (R_c p).2.2|)| ≤ M_ret / h := fun p hpG => by
    have hpA := hG_sub hpG; have hpD := hA_sub_D hpA; have hp_out := hA_out p hpA
    have hw'_ne := (hG_inv p hpG).2.1
    have hhw_2C : |h * p.2.2| < 2 * C := by linarith [hp_out.2.2.2, hd.hC]
    have hhw'_2C : |h * (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re| < 2 * C := by
      linarith [(hR_A p hpA).1, hd.hC]
    have hret_a := hd.hret_asymp p.1 p.2.1 p.2.2 hp_out.1 hhw_2C.le hw'_ne hhw'_2C.le
    have htau_eq : returnTime (embPair p) = physReturnTime pack ρ₂_s loc K b_k p.1 p.2 := by
      have h1 : |Splitting.R01.hSaddle K * p.2.2| < 2 * C := hhw_2C
      simp only [returnTime, physReturnTimeCut, physReturnTime, physWaitSteps, kickMapCut,
        hinv_emb hpD, h1, ↓reduceIte, delayCut_of_ne_lt hw'_ne hhw'_2C]
    have hRc_eq : R_c p =
        (if 0 < (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re then p.1 else !p.1,
         ((kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).1.re +
           delayReal pack ρ₂_s loc K b_k p.1
             (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re) -
           (⌊(kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).1.re +
             delayReal pack ρ₂_s loc K b_k p.1
               (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re⌋ : ℝ),
         (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re) := by
      dsimp only [R_c, coordReturn]; rw [coordKick_of_lt hhw_2C]; dsimp only [coordDelay]
      rw [delayCut_of_ne_lt hw'_ne hhw'_2C]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      set a := (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).1.re
      set d_r := delayReal pack ρ₂_s loc K b_k p.1
        (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re
      rw [show Int.fract a + d_r = (a + d_r) + ((-⌊a⌋ : ℤ) : ℝ) by unfold Int.fract; push_cast; ring,
        Int.fract_add_intCast]; rfl
    have horb := physOrbit_return_eq hρ_pos loc hd.hk0 hd.hKK' hd.hh14 hd.hb0 hd.hKinv1 hd.ht₀ p.1
      hp_out.1 (hbw_lt_rE _ hhw_2C) hw'_ne (hbw_lt_rE _ hhw'_2C) hret_a.1
    have hstep_eq : (SmallParameterStandardMap.standardMap k)^[returnTime (embPair p)] (embPair p) = embPair (R_c p) := by
      rw [htau_eq, hRc_eq]; exact horb
    exact ⟨hRc_eq, htau_eq, hret_a.1, hstep_eq, by rw [hRc_eq]; exact hret_a.2⟩
  -- Non-seam full-measure subset `G_noseam` and factored chart-frame lemma
  let G_noseam : Set (Bool × ℝ × ℝ) := { p ∈ G_coord | 0 < p.2.1 ∧ 0 < (R_c p).2.1 }
  have hGns_meas : MeasurableSet G_noseam :=
    hG_meas.inter ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet.inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet.preimage hR_meas))
  have hGns_null : coordMeas (A_coord \ G_noseam) = 0 := by
    let S0 : Set (Bool × ℝ × ℝ) := { p | p.2.1 = 0 }
    have hS0_m : MeasurableSet S0 := (measurableSet_singleton 0).preimage (measurable_fst.comp measurable_snd)
    have hseam_null : coordMeas S0 = 0 := by
      have h0 : volume ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      have hsh : ∀ i : Bool, volume (Prod.mk i ⁻¹' S0) = 0 := fun i =>
        measure_mono_null (fun q (hq : q.1 = 0) => show q ∈ ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) from ⟨hq, trivial⟩) h0
      rw [coordMeas_apply hS0_m, hsh true, hsh false, add_zero]
    have hpre_null : coordMeas (R_c ⁻¹' S0 ∩ A_coord) = 0 := by
      have hm := hR_mp.measure_preimage hS0_m.nullMeasurableSet
      rw [Measure.restrict_apply (hR_meas hS0_m), Measure.restrict_apply hS0_m] at hm
      rw [hm]; exact measure_mono_null inter_subset_left hseam_null
    have hsub : A_coord \ G_noseam ⊆ (A_coord \ G_coord) ∪ S0 ∪ (R_c ⁻¹' S0 ∩ A_coord) := by
      intro p ⟨hpA, hnot⟩
      by_cases hpG : p ∈ G_coord
      · by_cases h1 : 0 < p.2.1
        · right; refine ⟨?_, hpA⟩
          have hRc_in := (hA_out (R_c p) (hG_sub (hG_inv p hpG).2.2.1)).1.1
          change (R_c p).2.1 = 0
          by_contra hne; exact hnot ⟨hpG, h1, lt_of_le_of_ne hRc_in (Ne.symm hne)⟩
        · left; right; exact le_antisymm (not_lt.mp h1) (hA_out p hpA).1.1
      · left; left; exact ⟨hpA, hpG⟩
    exact measure_mono_null hsub (measure_union_null (measure_union_null hG_null hseam_null) hpre_null)
  have hcar_Gns_ae : ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict carrier), z ∈ embPair '' G_noseam := by
    rw [ae_iff, Measure.restrict_apply' hcar_meas]
    have hsub : { z | z ∉ embPair '' G_noseam } ∩ carrier ⊆ embPair '' (A_coord \ G_noseam) := by
      rintro z ⟨hnot, ⟨p, hpA, rfl⟩⟩; exact ⟨p, ⟨hpA, fun hp => hnot ⟨p, hp, rfl⟩⟩, rfl⟩
    refine measure_mono_null hsub ?_
    rw [ei.harea_emb (hA_meas.diff hGns_meas) (sdiff_subset.trans hA_sub_D), hGns_null, mul_zero]
  have hcar_good_ae : ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict carrier), z ∈ goodCarrier := by
    filter_upwards [hcar_Gns_ae] with z hz; rcases hz with ⟨p, hp, rfl⟩; exact ⟨p, hp.1, rfl⟩
  have hGns_frame : ∀ p ∈ G_noseam,
      (returnDeriv (embPair p)).det = 1 ∧
      (sectionEmbJacMat pack ρ₂_s loc K b_k p.1 p.2).det ≠ 0 ∧
      returnDeriv (embPair p) * chartFrame (embPair p) =
        chartFrame ((SmallParameterStandardMap.standardMap k)^[returnTime (embPair p)] (embPair p)) *
          SmallParameterStandardMap.cocycleProd (SmallParameterStandardMap.standardMap k) (SmallParameterStandardMap.standardDerivMat k)
            (embPair p) (returnTime (embPair p)) := fun p ⟨hpG, hx_pos, hxn_pos⟩ => by
    have hpA := hG_sub hpG; have hp_out := hA_out p hpA
    have hhw_2C : |h * p.2.2| < 2 * C := by linarith [hp_out.2.2.2, hd.hC]
    have hw'_ne := (hG_inv p hpG).2.1
    have hhw'_2C : |h * (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re| < 2 * C := by
      linarith [(hR_A p hpA).1, hd.hC]
    have hret := hG_ret_eq p hpG
    have hxn_pos' : 0 < ((kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).1.re +
        delayReal pack ρ₂_s loc K b_k p.1
          (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re) -
        (⌊(kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).1.re +
          delayReal pack ρ₂_s loc K b_k p.1
            (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re⌋ : ℝ) := by
      simpa [hret.1] using hxn_pos
    have hint := physOrbit_chartFrame_intertwines hρ_pos loc hd.hk0 hd.hKK' hd.hh14 hd.hb0 hd.hKinv1 hd.ht₀
      p.1 ⟨hx_pos, hp_out.1.2⟩ (hbw_lt_rE _ hhw_2C) hw'_ne (hbw_lt_rE _ hhw'_2C) (hbw_lt_32 _ hhw'_2C)
      hret.2.2.1 hxn_pos'
    have hD_eq : returnDeriv (embPair p) =
        !![(jacMat (sectionLiftStep pack ρ₂_s loc K b_k p.1) ((p.2.1 : ℂ), (p.2.2 : ℂ)) 0 0).re,
           (jacMat (sectionLiftStep pack ρ₂_s loc K b_k p.1) ((p.2.1 : ℂ), (p.2.2 : ℂ)) 0 1).re;
           (jacMat (sectionLiftStep pack ρ₂_s loc K b_k p.1) ((p.2.1 : ℂ), (p.2.2 : ℂ)) 1 0).re,
           (jacMat (sectionLiftStep pack ρ₂_s loc K b_k p.1) ((p.2.1 : ℂ), (p.2.2 : ℂ)) 1 1).re] := by
      dsimp only [returnDeriv, returnDerivCut]
      rw [hinv_emb (hA_sub_D hpA), ite_eq_left_iff.mpr (fun hno => absurd ⟨hhw_2C, hw'_ne, hhw'_2C⟩ hno)]
      ext r c; fin_cases r <;> fin_cases c <;> rfl
    refine ⟨by rw [hD_eq]; exact hint.1, hint.2.1, ?_⟩
    rw [hret.2.2.2.1, hret.2.1, hD_eq]
    dsimp only [chartFrame]
    rw [hinv_emb (hA_sub_D hpA), hinv_emb (hA_sub_D (hG_sub (hG_inv p hpG).2.2.1)), hret.1]
    exact hint.2.2.2
  -- Build `ReturnSection k`
  have hcf_bounds := sectionEmbJacMat_uniform_bounds hρ_pos loc hd.hk0 hd.hKK' hd.hh14 hd.hb0 hd.ht₀
    (r_bd := b_k * (2 * C / h)) (by have := hd.hb0; have := hd.hC; positivity)
    (hd.hbr_lt.trans_le ((min_le_left _ _).trans (hd.hr_min_le.trans hd.hr_emb_le)))
  have hcf_meas : Measurable chartFrame := by
    have hmat_m : Measurable (fun p : Bool × ℝ × ℝ => sectionEmbJacMat pack ρ₂_s loc K b_k p.1 p.2) :=
      measurable_bool_prod (ei.hemb_sheet_m true).2 (ei.hemb_sheet_m false).2
    exact measurable_matrix_inv2.comp (hmat_m.comp ei.hinv_meas)
  have hstep_meas : Measurable stepBound :=
    measurable_const.mul ((measurable_const.add
      (measurable_inv.comp (continuous_abs.measurable.comp
        (measurable_const.mul ((measurable_snd.comp measurable_snd).comp ei.hinv_meas))))).add
      (measurable_inv.comp (continuous_abs.measurable.comp
        (measurable_const.mul ((measurable_snd.comp measurable_snd).comp (hR_meas.comp ei.hinv_meas))))))
  let sec : SmallParameterStandardMap.ReturnSection k :=
    { carrier := carrier
      measurable_carrier := hcar_meas
      area_pos := by rw [harea_car]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_area_pos).ne' hA_pos.ne'
      returnTime := returnTime
      measurable_returnTime := hkick_ret_m.2.comp ei.hinv_meas
      isFirstReturn := by
        filter_upwards [hcar_good_ae] with z hz; rcases hz with ⟨p, hpG, rfl⟩
        have hret := hG_ret_eq p hpG; have hpA := hG_sub hpG; have hp_out := hA_out p hpA
        have hhw_2C : |h * p.2.2| < 2 * C := by linarith [hp_out.2.2.2, hd.hC]
        have hw'_ne := (hG_inv p hpG).2.1
        have hhw'_2C : |h * (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re| < 2 * C := by
          linarith [(hR_A p hpA).1, hd.hC]
        refine ⟨by rw [hret.2.1]; unfold physReturnTime; omega,
          by rw [hret.2.2.2.1]; exact ⟨R_c p, hG_sub (hG_inv p hpG).2.2.1, rfl⟩,
          fun j hj1 hjlt hmem => ?_⟩
        rcases hmem with ⟨q, hqA, hqz⟩; have hq_out := hA_out q hqA; rw [hret.2.1] at hjlt
        exact hd.hfirst_min p.1 p.2.1 p.2.2 hp_out.1 (hbw_lt_rmin _ hhw_2C) hw'_ne (hbw_lt_rmin _ hhw'_2C)
          hret.2.2.1 j hj1 hjlt q.1 q.2.1 q.2.2 hq_out.1
          (hbw_lt_rmin _ (by linarith [hq_out.2.2.2, hd.hC])) hqz.symm
      sheet := sheet
      measurable_sheet := measurable_fst.comp ei.hinv_meas
      phase := phase
      measurable_phase := QuotientAddGroup.continuous_mk.measurable.comp
        ((measurable_fst.comp measurable_snd).comp ei.hinv_meas)
      energy := energy
      measurable_energy := (measurable_snd.comp measurable_snd).comp ei.hinv_meas
      returnDeriv := returnDeriv
      measurable_returnDeriv := hretDeriv_m.comp ei.hinv_meas
      det_returnDeriv := by
        filter_upwards [hcar_Gns_ae] with z hz; rcases hz with ⟨p, hp, rfl⟩; exact (hGns_frame p hp).1
      chartFrame := chartFrame
      measurable_chartFrame := hcf_meas
      chartFrame_det_ne_zero := by
        filter_upwards [hcar_Gns_ae] with z hz; rcases hz with ⟨p, hp, rfl⟩
        dsimp only [chartFrame]
        rw [hinv_emb (hA_sub_D (hG_sub hp.1)), Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_ne_zero (hGns_frame p hp).2.1
      chartFrame_intertwines := by
        filter_upwards [hcar_Gns_ae] with z hz; rcases hz with ⟨p, hp, rfl⟩; exact (hGns_frame p hp).2.2
      chartFrame_bounded := by
        obtain ⟨M_cf, hM_cf, hbd_cf⟩ := hcf_bounds
        refine ⟨M_cf, hM_cf, ?_⟩
        filter_upwards [hcar_Gns_ae] with z hz; rcases hz with ⟨p, hp, rfl⟩
        have hpA := hG_sub hp.1; have hp_out := hA_out p hpA
        have hhw_2C : |h * p.2.2| < 2 * C := by linarith [hp_out.2.2.2, hd.hC]
        have hbw_le : |b_k * p.2.2| ≤ b_k * (2 * C / h) := by
          rw [abs_mul, abs_of_pos hd.hb0]; rw [abs_mul, abs_of_pos hh0] at hhw_2C
          exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hh0).mpr hhw_2C.le) hd.hb0.le
        have hbd := hbd_cf p.1 p.2 hp_out.1 hbw_le
        dsimp only [chartFrame]; rw [hinv_emb (hA_sub_D hpA),
          Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hGns_frame p hp).2.1)]
        exact ⟨hbd.2, hbd.1⟩
      stepBound := stepBound
      measurable_stepBound := hstep_meas
      meanExponent := ⨅ n : ℕ, ENNReal.ofReal
        ((∫ z in carrier,
            Real.log (SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd
              (fun w => (SmallParameterStandardMap.standardMap k)^[returnTime w] w)
              returnDeriv z (n + 1))) ∂SmallParameterStandardMap.area) /
          ((SmallParameterStandardMap.area carrier).toReal * (n + 1 : ℝ)))
      meanExponent_eq := rfl }
  -- Lift measure preservation via `pushforward_measure_props`
  obtain ⟨hgood_prob, hR_mp_prob, hJ_mp_prob⟩ := pushforward_measure_props sec
    (ENNReal.ofReal_pos.mpr hc_area_pos).ne' ENNReal.ofReal_ne_top
    ei.hemb_meas ei.hinv_meas hA_meas hG_sub hA_pos hA_fin rfl hgood_meas hcar_diff_null
    (fun p hp => hinv_emb (hA_sub_D hp))
    (fun hS hSA => ei.harea_emb hS (hSA.trans hA_sub_D))
    hR_mp hJ_mp (fun p hpG => (hG_ret_eq p hpG).2.2.2.1)
  -- Assemble the full output bundle
  refine
    { sec := sec
      phaseLift := phaseLift
      measurable_phaseLift := (measurable_fst.comp measurable_snd).comp ei.hinv_meas
      phaseLift_coe := fun _ => rfl
      phaseLift_mem := ei.hinv_mem
      goodCarrier := goodCarrier
      measurable_goodCarrier := hgood_meas
      goodCarrier_subset := image_mono hG_sub
      returnInv := returnInv
      measurable_returnInv := ei.hemb_meas.comp (hRinv_meas.comp ei.hinv_meas)
      revInv := revInv
      measurable_revInv := ei.hemb_meas.comp (hJ_meas.comp ei.hinv_meas)
      returnMap_mp := hR_mp_prob
      revInv_mp := hJ_mp_prob
      goodCarrier_prob := hgood_prob
      emb_injOn := hd.hinj.mono fun p ⟨hx, hw⟩ =>
        show p ∈ D from ⟨hx, hbw_lt_remb p.2.2 (by rw [abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀' hh0).mp hw)⟩
      goodCarrier_chart := by
        rintro z ⟨p, hpG, rfl⟩; have hpA := hG_sub hpG
        dsimp only [sec, energy, sheet, phaseLift]
        rw [hinv_emb (hA_sub_D hpA)]; exact ⟨(hA_out p hpA).2.2.1, rfl⟩
      ae_carrier_chart := by
        filter_upwards [hcar_good_ae] with z hz; rcases hz with ⟨p, hpG, rfl⟩; have hpA := hG_sub hpG
        dsimp only [sec, energy, sheet, phaseLift]
        rw [hinv_emb (hA_sub_D hpA)]; exact ⟨(hA_out p hpA).2.2.1, rfl⟩
      inner_chart := fun i => by
        let R_in : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h - 3 * C)) (C / h - 3 * C)
        have hzero : volume ({ p : ℝ × ℝ | p.2 = 0 } ∩ R_in) = 0 :=
          measure_mono_null (fun p (hp : p.2 = 0 ∧ p ∈ R_in) => show p ∈ ((univ : Set ℝ) ×ˢ {(0 : ℝ)}) from ⟨trivial, hp.1⟩)
            (show volume ((univ : Set ℝ) ×ˢ {(0 : ℝ)}) = 0 by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero])
        have hae_ne : ∀ᵐ p ∂(volume.restrict R_in), p.2 ≠ 0 ∧ p ∈ R_in := by
          refine (ae_iff.mpr ?_).and (ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo))
          rw [Measure.restrict_apply' (measurableSet_Ico.prod measurableSet_Ioo)]
          have : { a : ℝ × ℝ | ¬a.2 ≠ 0 } ∩ R_in = { p : ℝ × ℝ | p.2 = 0 } ∩ R_in := by ext p; simp
          rw [this]; exact hzero
        filter_upwards [hae_ne] with p ⟨hp2_ne, hp_in⟩
        have hpA : (i, p) ∈ A_coord := hA_in i p.1 hp_in.1 p.2 hp2_ne (abs_lt.mpr hp_in.2)
        have hinv := hinv_emb (hA_sub_D hpA)
        refine ⟨⟨(i, p), hpA, rfl⟩, ?_, ?_, ?_⟩
        · change (ei.invEmb (embPair (i, p))).1 = i; rw [hinv]
        · change (ei.invEmb (embPair (i, p))).2.1 = p.1; rw [hinv]
        · change (ei.invEmb (embPair (i, p))).2.2 = p.2; rw [hinv]
      sheet_area := fun E hE hE_sub i => by
        let Si : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h + 3 * C ∧
          sectionEmb pack ρ₂_s loc K b_k i p ∈ E }
        have hSi_m : MeasurableSet Si :=
          (measurableSet_Ico.preimage measurable_fst).inter
            ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).measurableSet.inter
              ((ei.hemb_sheet_m i).1 hE))
        have hSi_sub : Si ⊆ { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2| < r_emb } := fun p hp => by
          refine ⟨hp.1, hbw_lt_remb p.2 ?_⟩
          rw [abs_mul, abs_of_pos hh0]
          have h1 := mul_lt_mul_of_pos_left hp.2.1 hh0
          rw [mul_add, mul_div_cancel₀ _ hh0.ne'] at h1
          nlinarith [hconfData.hh64, hd.hC, hh0]
        have himg_eq : E ∩ { z | sec.sheet z = i } = sectionEmb pack ρ₂_s loc K b_k i '' Si := by
          ext z; constructor
          · rintro ⟨hzE, hzsh⟩
            rcases hE_sub hzE with ⟨p, hpA, rfl⟩
            have hsh : p.1 = i := by simpa [sec, sheet, hinv_emb (hA_sub_D hpA)] using hzsh
            refine ⟨p.2, ⟨(hA_out p hpA).1, (hA_out p hpA).2.2.1, ?_⟩, ?_⟩
            · rw [← hsh]; exact hzE
            · rw [← hsh]
          · rintro ⟨p, hp, rfl⟩
            refine ⟨hp.2.2, ?_⟩
            change (ei.invEmb (embPair (i, p))).1 = i
            rw [hinv_emb (hSi_sub hp)]
        rw [himg_eq]
        exact sectionEmb_area_pullback hρ_pos loc hK0 hd.hKK' hd.hh14 hd.hb0 hd.hr_emb_le i (hd.ht₀ i)
          (hd.hsq i) (fun a ha b hb hab => congrArg Prod.snd (hd.hinj (x₁ := (i, a)) (x₂ := (i, b)) ha hb hab)) hSi_m hSi_sub
      area_law := by
        dsimp only [sec]
        rw [harea_car, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_area_pos.le,
          mul_div_cancel_left₀ _ hc_area_pos.ne']
        exact hA_law
      good_dyn := by
        rintro z ⟨p, hpG, rfl⟩
        have hpA := hG_sub hpG; have hpD := hA_sub_D hpA; have hp_out := hA_out p hpA
        have hinvp := hinv_emb hpD; have hG := hG_inv p hpG; have hret := hG_ret_eq p hpG
        have hhw_2C : |h * p.2.2| < 2 * C := by linarith [hp_out.2.2.2, hd.hC]
        have hhw'_2C : |h * (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re| < 2 * C := by
          linarith [(hR_A p hpA).1, hd.hC]
        have hRz : sec.returnMap (embPair p) = embPair (R_c p) := hret.2.2.2.1
        have hRinvz : returnInv (embPair p) = embPair (R_inv p) := by dsimp only [returnInv]; rw [hinvp]
        have hJz : revInv (embPair p) = embPair (J_c p) := by dsimp only [revInv]; rw [hinvp]
        have hRc_D : R_c p ∈ D := hA_sub_D (hG_sub hG.2.2.1)
        have hJc_D : J_c p ∈ D := hA_sub_D (hG_sub hG.2.2.2.2.1)
        have hRc_w : (R_c p).2.2 = (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re := by
          rw [hret.1]
        have hRc_sh : (R_c p).1 = if 0 < (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re
            then p.1 else !p.1 := by rw [hret.1]
        dsimp only
        refine ⟨by rw [hRz]; exact ⟨R_c p, hG.2.2.1, rfl⟩,
          by rw [hRinvz]; exact ⟨R_inv p, hG.2.2.2.1, rfl⟩,
          by rw [hRz]; dsimp only [returnInv]; rw [hinv_emb hRc_D, hG.2.2.2.2.2.1],
          by rw [hRinvz]; dsimp only [SmallParameterStandardMap.ReturnSection.returnMap, sec]; rw [(hG_ret_eq (R_inv p) hG.2.2.2.1).2.2.2.1, hG.2.2.2.2.2.2.1],
          by rw [hJz]; dsimp only [revInv]; rw [hinv_emb hJc_D, hG.2.2.2.2.2.2.2.1],
          by rw [hRz]; dsimp only [revInv, SmallParameterStandardMap.ReturnSection.returnMap, sec]; rw [hinv_emb hRc_D, (hG_ret_eq (J_c (R_c p)) (hG_inv (R_c p) hG.2.2.1).2.2.2.2.1).2.2.2.1, hG.2.2.2.2.2.2.2.2, hinvp],
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change h * (ei.invEmb (embPair p)).2.2 ≠ 0; rw [hinvp]; exact mul_ne_zero hh0.ne' hG.1
        · change h * (ei.invEmb (sec.returnMap (embPair p))).2.2 ≠ 0
          rw [hRz, hinv_emb hRc_D, hRc_w]; exact mul_ne_zero hh0.ne' hG.2.1
        · change |h * (ei.invEmb (embPair p)).2.2| < (3 / 2 : ℝ) * C; rw [hinvp]; exact hp_out.2.2.2
        · change (kickMap pack ρ₂_s loc K (sheetSign (ei.invEmb (embPair p)).1) b_k
            (((ei.invEmb (embPair p)).2.1 : ℂ), ((ei.invEmb (embPair p)).2.2 : ℂ))).2.re =
            (ei.invEmb (sec.returnMap (embPair p))).2.2
          rw [hinvp, hRz, hinv_emb hRc_D, hRc_w]
        · change (ei.invEmb (sec.returnMap (embPair p))).1 =
            if 0 < (kickMap pack ρ₂_s loc K (sheetSign (ei.invEmb (embPair p)).1) b_k
              (((ei.invEmb (embPair p)).2.1 : ℂ), ((ei.invEmb (embPair p)).2.2 : ℂ))).2.re
            then (ei.invEmb (embPair p)).1 else !(ei.invEmb (embPair p)).1
          rw [hinvp, hRz, hinv_emb hRc_D, hRc_sh]
        · change ∃ m_step : ℤ, sectionLiftStep pack ρ₂_s loc K b_k (ei.invEmb (embPair p)).1
            (((ei.invEmb (embPair p)).2.1 : ℂ), ((ei.invEmb (embPair p)).2.2 : ℂ)) =
            ((((ei.invEmb (sec.returnMap (embPair p))).2.1 + (m_step : ℝ) : ℝ) : ℂ),
             (((ei.invEmb (sec.returnMap (embPair p))).2.2 : ℝ) : ℂ))
          rw [hinvp, hRz, hinv_emb hRc_D]
          set w_out := kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))
          have hw_im := (hconfData.hW p.1).2.1 p.2.1 p.2.2 hhw_2C.le
          have hw1_c : w_out.1 = (w_out.1.re : ℂ) := Complex.ext rfl hw_im.1
          have hw2_c : w_out.2 = (w_out.2.re : ℂ) := Complex.ext rfl hw_im.2.1
          have hdel_im : (delayHolo pack ρ₂_s loc K b_k p.1 (w_out.2.re : ℂ)).im = 0 :=
            delayHolo_real loc hK0 hKK₀ hd.hb0 hG.2.1 (hbw_lt_32 _ hhw'_2C).le p.1
          set X_out : ℝ := w_out.1.re + delayReal pack ρ₂_s loc K b_k p.1 w_out.2.re
          refine ⟨⌊X_out⌋, ?_⟩
          have hRc_x : (R_c p).2.1 = X_out - (⌊X_out⌋ : ℝ) := by rw [hret.1]
          rw [hRc_x, hRc_w]
          unfold sectionLiftStep delayMap
          change (w_out.1 + delayHolo pack ρ₂_s loc K b_k p.1 w_out.2, w_out.2) = _
          rw [hw1_c, hw2_c]
          refine Prod.ext (Complex.ext ?_ ?_) rfl
          · simp only [Complex.add_re, Complex.ofReal_re]
            change X_out = Int.fract X_out + (⌊X_out⌋ : ℝ)
            exact (Int.fract_add_floor X_out).symm
          · simp [hdel_im]
        · dsimp only [sec, stepBound, SmallParameterStandardMap.ReturnSection.action, energy]
          rw [hRz, hinvp, hinv_emb hRc_D]
        · dsimp only [sec, returnDeriv, returnDerivCut, sheet, phaseLift, energy]
          rw [hinvp, ite_eq_left_iff.mpr (fun hno => absurd ⟨hhw_2C, hG.2.1, hhw'_2C⟩ hno)]
        · change |(returnTime (embPair p) : ℝ) -
            (3 / h) * (Real.log (h / b_k) - Real.log |h * (ei.invEmb (sec.returnMap (embPair p))).2.2|)| ≤ M_ret / h
          rw [hret.2.1, hRz, hinv_emb hRc_D]
          exact hret.2.2.2.2 }

end SmallParameterStandardMap.ReturnGeom.R02
