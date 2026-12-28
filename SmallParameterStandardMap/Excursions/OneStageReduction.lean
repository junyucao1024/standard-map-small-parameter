module

public import SmallParameterStandardMap.Excursions.StageGerms

@[expose] public section

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter Metric
open scoped ENNReal BigOperators Topology Matrix

/-! ### 4. One-stage radius reduction in a full complex ball (`R06` eq. `(1)`, L38–56) -/

section OneStageReduction

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
variable {F : ReturnGeomFamily d_plus d_minus h_mult b C}

/-- Every entry of a real `2 × 2` matrix is bounded in absolute value by its Euclidean operator norm. -/
lemma abs_entry_le_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2) :
    |M p q| ≤ eucOpNorm M := by
  have h10 := norm2_matApp_le_eucOpNorm M (1, 0)
  have h01 := norm2_matApp_le_eucOpNorm M (0, 1)
  have hn10 : norm2 (1, 0) = 1 := by unfold norm2 normSq2; norm_num
  have hn01 : norm2 (0, 1) = 1 := by unfold norm2 normSq2; norm_num
  rw [hn10, mul_one] at h10
  rw [hn01, mul_one] at h01
  fin_cases p <;> fin_cases q
  · refine le_trans ?_ h10
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold normSq2 matApp; simp [sq_nonneg])
  · refine le_trans ?_ h01
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold normSq2 matApp; simp [sq_nonneg])
  · refine le_trans ?_ h10
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold normSq2 matApp; simp [sq_nonneg])
  · refine le_trans ?_ h01
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold normSq2 matApp; simp [sq_nonneg])

/-- If every step matrix along `orb` has determinant `1`, then `transferMat M orb a i` has
determinant `1` for all `a, i : ℤ`. -/
lemma transferMat_det_eq_one {M : Torus → Matrix (Fin 2) (Fin 2) ℝ} {orb : ℤ → Torus}
    (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (a i : ℤ) :
    (transferMat M orb a i).det = 1 := by
  have hfwd : ∀ (j : ℤ) (n : ℕ), (forwardTransfer M orb j n).det = 1 := by
    intro j n
    induction n with
    | zero => dsimp only [forwardTransfer]; exact Matrix.det_one
    | succ n ih =>
      dsimp only [forwardTransfer]
      rw [Matrix.det_mul, hdet _, ih, mul_one]
  dsimp only [transferMat]
  by_cases hai : a ≤ i
  · simp only [hai, ↓reduceIte]
    exact hfwd a (i - a).toNat
  · simp only [hai, ↓reduceIte]
    rw [Matrix.det_nonsing_inv, hfwd i (a - i).toNat, Ring.inverse_one]

/-- Orthogonal reflection-rotation `(x, w) ↦ (τ, s) = (-sin θ · x + cos θ · w, cos θ · x + sin θ · w)`
placing the transverse coordinate `τ` first and the line coordinate `s` along `(cos θ, sin θ)` second. -/
noncomputable def rotTSLin (θ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-Real.sin θ * p.1 + Real.cos θ * p.2, Real.cos θ * p.1 + Real.sin θ * p.2)
  map_add' p q := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    RingHom.id_apply] <;> ring

lemma rotTSLin_invol (θ : ℝ) (p : ℝ × ℝ) : rotTSLin θ (rotTSLin θ p) = p := by
  have hcs := Real.sin_sq_add_cos_sq θ
  ext
  · dsimp only [rotTSLin, LinearMap.coe_mk, AddHom.coe_mk]
    calc -Real.sin θ * (-Real.sin θ * p.1 + Real.cos θ * p.2) +
          Real.cos θ * (Real.cos θ * p.1 + Real.sin θ * p.2)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * p.1 := by ring
      _ = p.1 := by rw [hcs, one_mul]
  · dsimp only [rotTSLin, LinearMap.coe_mk, AddHom.coe_mk]
    calc Real.cos θ * (-Real.sin θ * p.1 + Real.cos θ * p.2) +
          Real.sin θ * (Real.cos θ * p.1 + Real.sin θ * p.2)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * p.2 := by ring
      _ = p.2 := by rw [hcs, one_mul]

lemma rotTSLin_sq (θ : ℝ) (p : ℝ × ℝ) :
    (rotTSLin θ p).1 ^ 2 + (rotTSLin θ p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have hcs := Real.sin_sq_add_cos_sq θ
  dsimp only [rotTSLin, LinearMap.coe_mk, AddHom.coe_mk]
  calc (-Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2 + (Real.cos θ * p.1 + Real.sin θ * p.2) ^ 2
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
    _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hcs, one_mul]

lemma rotTSLin_continuous (θ : ℝ) : Continuous (rotTSLin θ) :=
  ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))

lemma volume_rotTSLin_image (θ : ℝ) (s : Set (ℝ × ℝ)) :
    volume (rotTSLin θ '' s) = volume s := by
  have hdet_sq : LinearMap.det (rotTSLin θ) * LinearMap.det (rotTSLin θ) = 1 := by
    rw [← map_mul]
    have hmul : rotTSLin θ * rotTSLin θ = 1 := LinearMap.ext (rotTSLin_invol θ)
    rw [hmul, map_one]
  have habs_det : |LinearMap.det (rotTSLin θ)| = 1 := by
    have hsq : |LinearMap.det (rotTSLin θ)| ^ 2 = 1 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (LinearMap.det (rotTSLin θ))]
  rw [Measure.addHaar_image_linearMap (μ := volume) (rotTSLin θ) s, habs_det,
    ENNReal.ofReal_one, one_mul]

lemma rotTSLin_preimage_eq_image (θ : ℝ) (s : Set (ℝ × ℝ)) :
    rotTSLin θ ⁻¹' s = rotTSLin θ '' s := by
  ext p
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hp
    exact ⟨rotTSLin θ p, hp, rotTSLin_invol θ p⟩
  · rintro ⟨q, hq, rfl⟩
    rwa [rotTSLin_invol θ q]

lemma volume_rotTSLin_preimage (θ : ℝ) (s : Set (ℝ × ℝ)) :
    volume (rotTSLin θ ⁻¹' s) = volume s := by
  rw [rotTSLin_preimage_eq_image, volume_rotTSLin_image]

/-- Flat-chart density + `goodOrb` shift upper bound: any measurable event `E ⊆ F.goodCarrier k`
whose shifted orbit at date `a` lies on sheet `sh` with `(phaseLift, energy) ∈ B_set` (`volume B_set < ⊤`)
has `(F.sec k).prob E ≤ (h_mult k / (2 * C)) * volume B_set`. -/
lemma SectionStageData.prob_goodOrb_coord_le
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (a : ℤ) (sh : Bool) {E : Set Torus} (_hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ F.goodCarrier k)
    {B_set : Set (ℝ × ℝ)} (hB_fin : volume B_set < ⊤)
    (hcoord : ∀ z ∈ E,
      (F.sec k).sheet (goodOrb F k z a) = sh ∧
      (F.phaseLift k (goodOrb F k z a), (F.sec k).energy (goodOrb F k z a)) ∈ B_set) :
    ((F.sec k).prob E).toReal ≤ (h_mult k / (2 * C)) * (volume B_set).toReal := by
  let B_m : Set (ℝ × ℝ) := toMeasurable volume B_set
  have hBm_meas : MeasurableSet B_m := measurableSet_toMeasurable volume B_set
  have hBm_vol : volume B_m = volume B_set := measure_toMeasurable B_set
  let E_a : Set Torus :=
    F.goodCarrier k ∩ ({ w | (F.sec k).sheet w = sh } ∩
      (fun w => (F.phaseLift k w, (F.sec k).energy w)) ⁻¹' B_m)
  have hEa_meas : MeasurableSet E_a :=
    (F.measurable_goodCarrier k).inter
      (((F.sec k).measurable_sheet (MeasurableSingletonClass.measurableSet_singleton sh)).inter
        (((F.measurable_phaseLift k).prodMk (F.sec k).measurable_energy) hBm_meas))
  have hE_pre : E ⊆ (fun z => goodOrb F k z a) ⁻¹' E_a := by
    intro z hz
    obtain ⟨hsh, hmem⟩ := hcoord z hz
    exact ⟨S.orb_mem (hE_sub hz) a, hsh, subset_toMeasurable volume B_set hmem⟩
  have hmp_a : MeasurePreserving (fun z => goodOrb F k z a) (F.sec k).prob (F.sec k).prob :=
    measurePreserving_goodOrb F S.returnMap_mp S.prob_goodCarrier
      (fun w hw => (S.good_germs w hw).1)
      (fun w hw => (S.good_germs w hw).2.1)
      (fun w hw => (S.good_germs w hw).2.2.1) a
  have hlt_top_carr : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by
    unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
  have hprob_fin : ∀ X : Set Torus, (F.sec k).prob X ≠ ⊤ := by
    intro X
    dsimp only [ReturnSection.prob]
    rw [Measure.smul_apply, smul_eq_mul]
    have hrest_le : (SmallParameterStandardMap.area.restrict (F.sec k).carrier) X ≤
        SmallParameterStandardMap.area (F.sec k).carrier := by
      calc (SmallParameterStandardMap.area.restrict (F.sec k).carrier) X
          ≤ (SmallParameterStandardMap.area.restrict (F.sec k).carrier) Set.univ :=
            measure_mono (Set.subset_univ X)
        _ = SmallParameterStandardMap.area (F.sec k).carrier := Measure.restrict_apply_univ _
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (F.sec k).area_pos.ne')
      (lt_of_le_of_lt hrest_le hlt_top_carr).ne
  have hprob_le_Ea : ((F.sec k).prob E).toReal ≤ ((F.sec k).prob E_a).toReal := by
    calc ((F.sec k).prob E).toReal
        ≤ ((F.sec k).prob ((fun z => goodOrb F k z a) ⁻¹' E_a)).toReal :=
          ENNReal.toReal_mono (hprob_fin _) (measure_mono hE_pre)
      _ = ((F.sec k).prob E_a).toReal := by
          rw [hmp_a.measure_preimage hEa_meas.nullMeasurableSet]
  refine hprob_le_Ea.trans ?_
  let scaleV : ℝ := aScale k * h_mult k * b k / (4 * Real.pi ^ 2)
  have hscaleV_pos : 0 < scaleV := by
    have := S.ha_pos; have := S.hh_pos; have := S.hb_pos; positivity
  have hEa_carr : E_a ⊆ (F.sec k).carrier :=
    Set.inter_subset_left.trans (F.goodCarrier_subset k)
  have hEa_sh : E_a ∩ { w | (F.sec k).sheet w = sh } = E_a :=
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans Set.inter_subset_left)
  have harea_Ea : SmallParameterStandardMap.area E_a ≤ ENNReal.ofReal scaleV * volume B_set := by
    have hch := S.area_chart E_a hEa_meas hEa_carr sh
    rw [hEa_sh] at hch
    rw [hch, ← hBm_vol]
    refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
    rintro p ⟨hp1, hp2, hp_in⟩
    obtain ⟨hw_good, hw_sh, hw_bm⟩ := hp_in
    obtain ⟨hw_en, hw_emb⟩ := S.emb_good (S.emb sh p) hw_good
    change (F.sec k).sheet (S.emb sh p) = sh at hw_sh
    rw [hw_sh] at hw_emb
    have hlt2C : C / h_mult k + M₀ < 2 * C / h_mult k := by
      have hh_pos := S.hh_pos
      have hch_sm := S.hh_small_chart
      have hC_pos := S.hC_pos
      rw [← lt_sub_iff_add_lt', show 2 * C / h_mult k - C / h_mult k = C / h_mult k by ring,
        lt_div_iff₀ hh_pos]
      nlinarith [S.hM₀_nn]
    have hinj_eq := S.emb_inj
      (x₁ := (sh, (F.phaseLift k (S.emb sh p), (F.sec k).energy (S.emb sh p))))
      (x₂ := (sh, p))
      ⟨F.phaseLift_mem k _, lt_trans hw_en hlt2C⟩
      ⟨hp1, lt_trans hp2 hlt2C⟩
      hw_emb
    have hp_eq : (F.phaseLift k (S.emb sh p), (F.sec k).energy (S.emb sh p)) = p :=
      (Prod.mk.inj hinj_eq).2
    rwa [← hp_eq]
  have harea_Ea_real : (SmallParameterStandardMap.area E_a).toReal ≤ scaleV * (volume B_set).toReal := by
    have hfin_rhs : ENNReal.ofReal scaleV * volume B_set ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin.ne
    calc (SmallParameterStandardMap.area E_a).toReal
        ≤ (ENNReal.ofReal scaleV * volume B_set).toReal :=
          ENNReal.toReal_mono hfin_rhs harea_Ea
      _ = scaleV * (volume B_set).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hscaleV_pos.le]
  have hcarr_lower : scaleV * (2 * C / h_mult k) ≤ (SmallParameterStandardMap.area (F.sec k).carrier).toReal := by
    have htot := S.area_total
    change |((SmallParameterStandardMap.area (F.sec k).carrier).toReal / scaleV) - 4 * C / h_mult k| ≤ M_area at htot
    have hlo : 4 * C / h_mult k - M_area ≤ (SmallParameterStandardMap.area (F.sec k).carrier).toReal / scaleV :=
      by linarith [(abs_le.mp htot).1]
    have hM_le : M_area ≤ 2 * C / h_mult k :=
      (le_div_iff₀ S.hh_pos).mpr (by linarith [S.hh_small_area])
    have h2 : 2 * C / h_mult k ≤ (SmallParameterStandardMap.area (F.sec k).carrier).toReal / scaleV := by
      have h42 : 4 * C / h_mult k = 2 * (2 * C / h_mult k) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 hscaleV_pos.le
    rwa [mul_div_cancel₀ _ hscaleV_pos.ne'] at hmul
  have hprob_eq : ((F.sec k).prob E_a).toReal =
      (SmallParameterStandardMap.area E_a).toReal / (SmallParameterStandardMap.area (F.sec k).carrier).toReal := by
    dsimp only [ReturnSection.prob]
    rw [Measure.smul_apply, Measure.restrict_apply hEa_meas,
      Set.inter_eq_self_of_subset_left hEa_carr, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  have hcarr_pos : 0 < scaleV * (2 * C / h_mult k) :=
    mul_pos hscaleV_pos (div_pos (by linarith [S.hC_pos]) S.hh_pos)
  rw [hprob_eq]
  calc (SmallParameterStandardMap.area E_a).toReal / (SmallParameterStandardMap.area (F.sec k).carrier).toReal
      ≤ (scaleV * (volume B_set).toReal) / (scaleV * (2 * C / h_mult k)) := by
        exact div_le_div₀ (mul_nonneg hscaleV_pos.le ENNReal.toReal_nonneg)
          harea_Ea_real hcarr_pos hcarr_lower
    _ = (h_mult k / (2 * C)) * (volume B_set).toReal := by
        have hC_ne : C ≠ 0 := S.hC_pos.ne'
        have hh_ne : h_mult k ≠ 0 := S.hh_pos.ne'
        have hV_ne : scaleV ≠ 0 := hscaleV_pos.ne'
        field_simp [hC_ne, hh_ne, hV_ne]

/-- Axis-aligned `ℓ × ℓ` grid box `[q_idx · ℓ, (q_idx + 1) · ℓ) × [p_idx · ℓ, (p_idx + 1) · ℓ)`
in `(τ, s)` coordinates. -/
def tsBox (ℓ : ℝ) (q_idx p_idx : ℤ) : Set (ℝ × ℝ) :=
  Ico ((q_idx : ℝ) * ℓ) (((q_idx + 1 : ℤ) : ℝ) * ℓ) ×ˢ
    Ico ((p_idx : ℝ) * ℓ) (((p_idx + 1 : ℤ) : ℝ) * ℓ)

lemma measurableSet_tsBox (ℓ : ℝ) (q_idx p_idx : ℤ) : MeasurableSet (tsBox ℓ q_idx p_idx) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma volume_tsBox {ℓ : ℝ} (hℓ : 0 < ℓ) (q_idx p_idx : ℤ) :
    volume (tsBox ℓ q_idx p_idx) = ENNReal.ofReal (ℓ ^ 2) := by
  unfold tsBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have h1 : ((q_idx + 1 : ℤ) : ℝ) * ℓ - (q_idx : ℝ) * ℓ = ℓ := by push_cast; ring
  have h2 : ((p_idx + 1 : ℤ) : ℝ) * ℓ - (p_idx : ℝ) * ℓ = ℓ := by push_cast; ring
  rw [h1, h2, ← ENNReal.ofReal_mul hℓ.le, sq]

lemma disjoint_tsBox {ℓ : ℝ} (hℓ : 0 < ℓ) {qp₁ qp₂ : ℤ × ℤ} (hne : qp₁ ≠ qp₂) :
    Disjoint (tsBox ℓ qp₁.1 qp₁.2) (tsBox ℓ qp₂.1 qp₂.2) := by
  rw [Set.disjoint_left]
  rintro ⟨τ, s⟩ ⟨⟨hτ1_lo, hτ1_hi⟩, ⟨hs1_lo, hs1_hi⟩⟩ ⟨⟨hτ2_lo, hτ2_hi⟩, ⟨hs2_lo, hs2_hi⟩⟩
  apply hne
  have hq : qp₁.1 = qp₂.1 := by
    by_contra hq_ne
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · have hle : ((qp₁.1 + 1 : ℤ) : ℝ) ≤ (qp₂.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have := mul_le_mul_of_nonneg_right hle hℓ.le
      linarith
    · have hle : ((qp₂.1 + 1 : ℤ) : ℝ) ≤ (qp₁.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have := mul_le_mul_of_nonneg_right hle hℓ.le
      linarith
  have hp : qp₁.2 = qp₂.2 := by
    by_contra hp_ne
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · have hle : ((qp₁.2 + 1 : ℤ) : ℝ) ≤ (qp₂.2 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have := mul_le_mul_of_nonneg_right hle hℓ.le
      linarith
    · have hle : ((qp₂.2 + 1 : ℤ) : ℝ) ≤ (qp₁.2 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have := mul_le_mul_of_nonneg_right hle hℓ.le
      linarith
  exact Prod.ext hq hp

/-- Finite family of `ℓ × ℓ` `(τ, s)`-boxes (`0 < ℓ ≤ 1 / 2`) covering `rotTSLin θ '' ([0, 1) × (-H_w, H_w))`
with total area `activeBoxes.card * ℓ² ≤ 6 * H_w + 6`. -/
lemma activeTSBoxes_bound {ℓ H_w : ℝ} (hℓ_pos : 0 < ℓ) (hℓ_half : ℓ ≤ 1 / 2)
    (hHw : 0 ≤ H_w) (θ : ℝ) :
    ∃ activeBoxes : Finset (ℤ × ℤ),
      (∀ p : ℝ × ℝ, p.1 ∈ Ico (0 : ℝ) 1 → |p.2| < H_w →
        ∃ qp ∈ activeBoxes, rotTSLin θ p ∈ tsBox ℓ qp.1 qp.2) ∧
      (activeBoxes.card : ℝ) * ℓ ^ 2 ≤ 6 * H_w + 6 := by
  classical
  let K_box : ℕ := Nat.ceil ((H_w + 2) / ℓ) + 1
  let baseRect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-H_w) H_w
  let gridWindow : Finset (ℤ × ℤ) :=
    Finset.Icc (-(K_box : ℤ)) (K_box : ℤ) ×ˢ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ)
  let activeBoxes : Finset (ℤ × ℤ) :=
    gridWindow.filter (fun qp => (tsBox ℓ qp.1 qp.2 ∩ (rotTSLin θ '' baseRect)).Nonempty)
  refine ⟨activeBoxes, ?_, ?_⟩
  · intro p hp1 hp2
    let ts := rotTSLin θ p
    let q_idx : ℤ := ⌊ts.1 / ℓ⌋
    let p_idx : ℤ := ⌊ts.2 / ℓ⌋
    have hts_box : ts ∈ tsBox ℓ q_idx p_idx := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact (le_div_iff₀ hℓ_pos).mp (Int.floor_le (ts.1 / ℓ))
      · push_cast; exact (div_lt_iff₀ hℓ_pos).mp (Int.lt_floor_add_one (ts.1 / ℓ))
      · exact (le_div_iff₀ hℓ_pos).mp (Int.floor_le (ts.2 / ℓ))
      · push_cast; exact (div_lt_iff₀ hℓ_pos).mp (Int.lt_floor_add_one (ts.2 / ℓ))
    have hp_base : p ∈ baseRect := by
      rw [Set.mem_Ico] at hp1
      rw [abs_lt] at hp2
      exact ⟨⟨hp1.1, hp1.2.le⟩, ⟨hp2.1.le, hp2.2.le⟩⟩
    have hts_sq : ts.1 ^ 2 + ts.2 ^ 2 ≤ (H_w + 1) ^ 2 := by
      rw [rotTSLin_sq]
      rw [Set.mem_Ico] at hp1
      have hp1_sq : p.1 ^ 2 ≤ 1 := by nlinarith
      have hp2_sq : p.2 ^ 2 ≤ H_w ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp2.le 2
      nlinarith
    have hK_gt : (H_w + 1) / ℓ + 1 ≤ (K_box : ℝ) := by
      dsimp only [K_box]
      push_cast
      have hceil : (H_w + 2) / ℓ ≤ (Nat.ceil ((H_w + 2) / ℓ) : ℝ) :=
        Nat.le_ceil ((H_w + 2) / ℓ)
      have h1 : (H_w + 1) / ℓ ≤ (H_w + 2) / ℓ :=
        div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
      linarith
    have hq_mem : q_idx ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ) := by
      have habs : |ts.1| ≤ H_w + 1 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ H_w + 1), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ts.2])
      rw [abs_le] at habs
      have hlo_r : -(K_box : ℝ) ≤ (q_idx : ℝ) := by
        have hfl : ts.1 / ℓ - 1 ≤ (q_idx : ℝ) := (Int.sub_one_lt_floor _).le
        have hdiv : -(H_w + 1) / ℓ ≤ ts.1 / ℓ :=
          div_le_div_of_nonneg_right habs.1 hℓ_pos.le
        rw [neg_div] at hdiv
        linarith
      have hhi_r : (q_idx : ℝ) ≤ (K_box : ℝ) := by
        have hfl : (q_idx : ℝ) ≤ ts.1 / ℓ := Int.floor_le _
        have hdiv : ts.1 / ℓ ≤ (H_w + 1) / ℓ :=
          div_le_div_of_nonneg_right habs.2 hℓ_pos.le
        linarith
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩
    have hp_mem : p_idx ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ) := by
      have habs : |ts.2| ≤ H_w + 1 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ H_w + 1), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ts.1])
      rw [abs_le] at habs
      have hlo_r : -(K_box : ℝ) ≤ (p_idx : ℝ) := by
        have hfl : ts.2 / ℓ - 1 ≤ (p_idx : ℝ) := (Int.sub_one_lt_floor _).le
        have hdiv : -(H_w + 1) / ℓ ≤ ts.2 / ℓ :=
          div_le_div_of_nonneg_right habs.1 hℓ_pos.le
        rw [neg_div] at hdiv
        linarith
      have hhi_r : (p_idx : ℝ) ≤ (K_box : ℝ) := by
        have hfl : (p_idx : ℝ) ≤ ts.2 / ℓ := Int.floor_le _
        have hdiv : ts.2 / ℓ ≤ (H_w + 1) / ℓ :=
          div_le_div_of_nonneg_right habs.2 hℓ_pos.le
        linarith
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩
    refine ⟨(q_idx, p_idx), ?_, hts_box⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨hq_mem, hp_mem⟩, ⟨ts, hts_box, ⟨p, hp_base, rfl⟩⟩⟩
  · -- Disjoint active boxes lie inside `rotTSLin θ '' ([-1, 2] × [-(H_w + 1), H_w + 1])`
    let bigRect : Set (ℝ × ℝ) := Icc (-1 : ℝ) 2 ×ˢ Icc (-(H_w + 1)) (H_w + 1)
    have hsub_big : (⋃ qp ∈ activeBoxes, tsBox ℓ qp.1 qp.2) ⊆ rotTSLin θ '' bigRect := by
      intro ts hts
      rw [Set.mem_iUnion₂] at hts
      obtain ⟨qp, hqp, hts_in⟩ := hts
      obtain ⟨_, ⟨ts₀, hts₀_box, ⟨p₀, hp₀_base, rfl⟩⟩⟩ := Finset.mem_filter.mp hqp
      refine ⟨rotTSLin θ ts, ?_, rotTSLin_invol θ ts⟩
      have hd_τ : |ts.1 - (rotTSLin θ p₀).1| ≤ ℓ := by
        have h1 := hts_in.1; have h2 := hts₀_box.1
        rw [Set.mem_Ico] at h1 h2
        have hstep : ((qp.1 + 1 : ℤ) : ℝ) * ℓ = (qp.1 : ℝ) * ℓ + ℓ := by push_cast; ring
        rw [hstep] at h1 h2
        rw [abs_le]; constructor <;> linarith
      have hd_s : |ts.2 - (rotTSLin θ p₀).2| ≤ ℓ := by
        have h1 := hts_in.2; have h2 := hts₀_box.2
        rw [Set.mem_Ico] at h1 h2
        have hstep : ((qp.2 + 1 : ℤ) : ℝ) * ℓ = (qp.2 : ℝ) * ℓ + ℓ := by push_cast; ring
        rw [hstep] at h1 h2
        rw [abs_le]; constructor <;> linarith
      have hdiff_lin : rotTSLin θ ts - p₀ = rotTSLin θ (ts - rotTSLin θ p₀) := by
        rw [map_sub, rotTSLin_invol]
      have hsq_le : (rotTSLin θ ts - p₀).1 ^ 2 + (rotTSLin θ ts - p₀).2 ^ 2 ≤ 1 := by
        rw [hdiff_lin, rotTSLin_sq]
        have h1 : (ts - rotTSLin θ p₀).1 ^ 2 ≤ ℓ ^ 2 := by
          change (ts.1 - (rotTSLin θ p₀).1) ^ 2 ≤ ℓ ^ 2
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_τ 2
        have h2 : (ts - rotTSLin θ p₀).2 ^ 2 ≤ ℓ ^ 2 := by
          change (ts.2 - (rotTSLin θ p₀).2) ^ 2 ≤ ℓ ^ 2
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_s 2
        nlinarith [hℓ_pos, hℓ_half]
      have hx_diff : |(rotTSLin θ ts).1 - p₀.1| ≤ 1 := by
        rw [← Real.sqrt_one, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by
          have : ((rotTSLin θ ts).1 - p₀.1) ^ 2 = (rotTSLin θ ts - p₀).1 ^ 2 := rfl
          nlinarith [sq_nonneg (rotTSLin θ ts - p₀).2])
      have hy_diff : |(rotTSLin θ ts).2 - p₀.2| ≤ 1 := by
        rw [← Real.sqrt_one, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by
          have : ((rotTSLin θ ts).2 - p₀.2) ^ 2 = (rotTSLin θ ts - p₀).2 ^ 2 := rfl
          nlinarith [sq_nonneg (rotTSLin θ ts - p₀).1])
      rw [abs_le] at hx_diff hy_diff
      obtain ⟨⟨hx0_lo, hx0_hi⟩, ⟨hy0_lo, hy0_hi⟩⟩ := hp₀_base
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hdisj : Set.Pairwise (activeBoxes : Set (ℤ × ℤ))
        (fun qp₁ qp₂ => Disjoint (tsBox ℓ qp₁.1 qp₁.2) (tsBox ℓ qp₂.1 qp₂.2)) :=
      fun _ _ _ _ hne => disjoint_tsBox hℓ_pos hne
    have hvol_union : volume (⋃ qp ∈ activeBoxes, tsBox ℓ qp.1 qp.2) =
        ENNReal.ofReal ((activeBoxes.card : ℝ) * ℓ ^ 2) := by
      rw [measure_biUnion_finset hdisj (fun qp _ => measurableSet_tsBox ℓ qp.1 qp.2)]
      simp_rw [volume_tsBox hℓ_pos]
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hvol_big : volume (rotTSLin θ '' bigRect) = ENNReal.ofReal (6 * H_w + 6) := by
      rw [volume_rotTSLin_image]
      dsimp only [bigRect]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      have h1 : (2 : ℝ) - (-1) = 3 := by norm_num
      have h2 : (H_w + 1) - (-(H_w + 1)) = 2 * H_w + 2 := by ring
      rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1; ring
    have hle_enn : ENNReal.ofReal ((activeBoxes.card : ℝ) * ℓ ^ 2) ≤
        ENNReal.ofReal (6 * H_w + 6) := by
      rw [← hvol_union, ← hvol_big]
      exact measure_mono hsub_big
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn

/-- Fiberwise Taylor root-avoidance + Tonelli volume bound inside a single `(τ, s)` grid box
`tsBox ℓ q_idx p_idx` (`ℓ = d / 2`, `d = R_rad / 16`). -/
lemma single_box_slice_bad_volume
    {H : ℂ × ℂ → ℂ} {R_rad M_big δ ρ θ : ℝ} {D : ℕ} {q_idx p_idx : ℤ}
    {ts_ref : ℝ × ℝ}
    (hR_pos : 0 < R_rad) (hM_nn : 0 ≤ M_big) (hδ_pos : 0 < δ)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ (R_rad / 16) / 4)
    (htail2 : M_big * ((2 : ℝ)⁻¹) ^ D ≤ (200 : ℝ)⁻¹)
    (hratio : (D : ℝ) * (ρ / δ) ≤ 1 / 4)
    (hH_diff : DifferentiableOn ℂ H (cBall R_rad))
    (hH_bnd : ∀ ζ ∈ cBall R_rad, ‖H ζ‖ ≤ M_big)
    (href_box : ts_ref ∈ tsBox ((R_rad / 16) / 2) q_idx p_idx) :
    let d : ℝ := R_rad / 16
    let ℓ : ℝ := d / 2
    let u_dir : ℂ × ℂ := ((Real.cos θ : ℂ), (Real.sin θ : ℂ))
    let xy_ref : ℝ × ℝ := rotTSLin θ ts_ref
    let Δ_of : ℝ × ℝ → ℂ × ℂ := fun ts =>
      ((((rotTSLin θ ts).1 - xy_ref.1 : ℝ) : ℂ), (((rotTSLin θ ts).2 - xy_ref.2 : ℝ) : ℂ))
    let BadTS : Set (ℝ × ℝ) :=
      { ts ∈ tsBox ℓ q_idx p_idx |
        ∃ t ∈ closedBall (0 : ℂ) ρ,
          3 * max 1 ‖H (Δ_of ts)‖ < ‖H (Δ_of ts + t • u_dir)‖ }
    MeasurableSet BadTS ∧
    volume BadTS ≤ ENNReal.ofReal (2 * (D : ℝ) * δ * ℓ) := by
  intro d ℓ u_dir xy_ref Δ_of BadTS
  change ts_ref ∈ tsBox ℓ q_idx p_idx at href_box
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hℓ_pos : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hu_cNorm : cNorm u_dir = 1 := by
    dsimp only [u_dir, cNorm, cNormSq]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  -- Helper: `cNorm (Δ_of ts) ^ 2 = (ts.1 - ts_ref.1)^2 + (ts.2 - ts_ref.2)^2`
  have hΔ_cNormSq : ∀ ts : ℝ × ℝ,
      cNormSq (Δ_of ts) = (ts.1 - ts_ref.1) ^ 2 + (ts.2 - ts_ref.2) ^ 2 := by
    intro ts
    dsimp only [Δ_of, xy_ref, cNormSq]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hlin : ((rotTSLin θ ts).1 - (rotTSLin θ ts_ref).1,
        (rotTSLin θ ts).2 - (rotTSLin θ ts_ref).2) = rotTSLin θ (ts - ts_ref) := by
      rw [map_sub]; rfl
    have h1 : ((rotTSLin θ ts).1 - (rotTSLin θ ts_ref).1) ^ 2 +
        ((rotTSLin θ ts).2 - (rotTSLin θ ts_ref).2) ^ 2 =
        (rotTSLin θ (ts - ts_ref)).1 ^ 2 + (rotTSLin θ (ts - ts_ref)).2 ^ 2 := by
      rw [← hlin]
    rw [h1, rotTSLin_sq]
    rfl
  -- Step 1: `MeasurableSet BadTS` by expressing `BadTS` as `tsBox ∩ (open union over t)`
  let BoxOpen : Set (ℝ × ℝ) :=
    Ioo ((q_idx : ℝ) * ℓ - ℓ) (((q_idx + 1 : ℤ) : ℝ) * ℓ + ℓ) ×ˢ
      Ioo ((p_idx : ℝ) * ℓ - ℓ) (((p_idx + 1 : ℤ) : ℝ) * ℓ + ℓ)
  have hBox_open : IsOpen BoxOpen := isOpen_Ioo.prod isOpen_Ioo
  have hBox_sub : tsBox ℓ q_idx p_idx ⊆ BoxOpen := by
    rintro ⟨τ, s⟩ ⟨⟨hτ1, hτ2⟩, ⟨hs1, hs2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hΔ_cont : Continuous Δ_of := by
    dsimp only [Δ_of]
    exact (Complex.continuous_ofReal.comp ((continuous_fst.comp (rotTSLin_continuous θ)).sub
      continuous_const)).prodMk
      (Complex.continuous_ofReal.comp ((continuous_snd.comp (rotTSLin_continuous θ)).sub
        continuous_const))
  have hBoxOpen_in_ball : ∀ ts ∈ BoxOpen, ∀ t ∈ closedBall (0 : ℂ) ρ,
      Δ_of ts ∈ cBall R_rad ∧ Δ_of ts + t • u_dir ∈ cBall R_rad := by
    intro ts hts t ht
    obtain ⟨⟨hτ1, hτ2⟩, ⟨hs1, hs2⟩⟩ := hts
    obtain ⟨⟨hτr1, hτr2⟩, ⟨hsr1, hsr2⟩⟩ := href_box
    have hstep_q : ((q_idx + 1 : ℤ) : ℝ) * ℓ = (q_idx : ℝ) * ℓ + ℓ := by push_cast; ring
    have hstep_p : ((p_idx + 1 : ℤ) : ℝ) * ℓ = (p_idx : ℝ) * ℓ + ℓ := by push_cast; ring
    have hdτ : |ts.1 - ts_ref.1| < 2 * ℓ := by
      rw [abs_lt]; constructor <;> linarith
    have hds : |ts.2 - ts_ref.2| < 2 * ℓ := by
      rw [abs_lt]; constructor <;> linarith
    have hcN_Δ : cNorm (Δ_of ts) < 2 * d := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * d)]
      unfold cNorm
      apply Real.sqrt_lt_sqrt (cNormSq_nonneg _)
      rw [hΔ_cNormSq]
      have h1 : (ts.1 - ts_ref.1) ^ 2 < (2 * ℓ) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hdτ (abs_nonneg _) (by norm_num)
      have h2 : (ts.2 - ts_ref.2) ^ 2 < (2 * ℓ) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hds (abs_nonneg _) (by norm_num)
      have hℓd : 2 * ℓ = d := by dsimp only [ℓ]; ring
      nlinarith
    have hR16 : R_rad = 16 * d := by dsimp only [d]; ring
    have h1_mem : Δ_of ts ∈ cBall R_rad := by
      rw [mem_cBall_iff hR_pos]; linarith
    refine ⟨h1_mem, ?_⟩
    rw [mem_cBall_iff hR_pos]
    rw [mem_closedBall, dist_zero_right] at ht
    calc cNorm (Δ_of ts + t • u_dir)
        ≤ cNorm (Δ_of ts) + cNorm (t • u_dir) := cNorm_triangle _ _
      _ = cNorm (Δ_of ts) + ‖t‖ := by rw [cNorm_smul, hu_cNorm, mul_one]
      _ < 2 * d + d / 4 := add_lt_add_of_lt_of_le hcN_Δ (ht.trans hρ_le)
      _ < R_rad := by linarith
  let U_of (t : ℂ) : Set (ℝ × ℝ) :=
    { ts ∈ BoxOpen | 3 * max 1 ‖H (Δ_of ts)‖ < ‖H (Δ_of ts + t • u_dir)‖ }
  have hU_open : ∀ t ∈ closedBall (0 : ℂ) ρ, IsOpen (U_of t) := by
    intro t ht
    rw [isOpen_iff_mem_nhds]
    rintro ts ⟨hts_open, hlt_ts⟩
    have hmem := hBoxOpen_in_ball ts hts_open t ht
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => 3 * max 1 ‖H (Δ_of q)‖) ts := by
      have hHc : ContinuousAt H (Δ_of ts) :=
        (hH_diff.differentiableAt ((isOpen_cBall R_rad).mem_nhds hmem.1)).continuousAt
      exact continuousAt_const.mul (continuousAt_const.max (hHc.comp hΔ_cont.continuousAt).norm)
    have hc2 : ContinuousAt (fun q : ℝ × ℝ => ‖H (Δ_of q + t • u_dir)‖) ts := by
      have hHc : ContinuousAt H (Δ_of ts + t • u_dir) :=
        (hH_diff.differentiableAt ((isOpen_cBall R_rad).mem_nhds hmem.2)).continuousAt
      exact (ContinuousAt.comp (f := fun q => Δ_of q + t • u_dir) hHc
        (hΔ_cont.add_const (t • u_dir)).continuousAt).norm
    filter_upwards [hBox_open.mem_nhds hts_open,
      (isOpen_lt continuous_fst continuous_snd).mem_nhds (show (3 * max 1 ‖H (Δ_of ts)‖,
        ‖H (Δ_of ts + t • u_dir)‖) ∈ { ab : ℝ × ℝ | ab.1 < ab.2 } from hlt_ts) |>
        (hc1.prodMk hc2)] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  have hBad_eq : BadTS = tsBox ℓ q_idx p_idx ∩ ⋃ t ∈ closedBall (0 : ℂ) ρ, U_of t := by
    ext ts
    simp only [BadTS, U_of, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hbox, t, ht, hlt⟩
      exact ⟨hbox, t, ht, hBox_sub hbox, hlt⟩
    · rintro ⟨hbox, t, ht, _, hlt⟩
      exact ⟨hbox, t, ht, hlt⟩
  have hBad_meas : MeasurableSet BadTS := by
    rw [hBad_eq]
    exact (measurableSet_tsBox ℓ q_idx p_idx).inter
      (isOpen_biUnion hU_open).measurableSet
  refine ⟨hBad_meas, ?_⟩
  -- Step 2: Bound `volume (Prod.mk τ ⁻¹' BadTS)` for every horizontal slice `τ : ℝ`
  have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have hslice_le : ∀ τ : ℝ,
      volume (Prod.mk τ ⁻¹' BadTS) ≤
        (Ico ((q_idx : ℝ) * ℓ) (((q_idx + 1 : ℤ) : ℝ) * ℓ)).indicator
          (fun _ => ENNReal.ofReal (2 * (D : ℝ) * δ)) τ := by
    intro τ
    by_cases hτ_in : τ ∈ Ico ((q_idx : ℝ) * ℓ) (((q_idx + 1 : ℤ) : ℝ) * ℓ)
    · rw [Set.indicator_of_mem hτ_in]
      -- Horizontal slice holomorphic function `g_τ(w) = H(Δ_of(τ, ts_ref.2) + (w - ts_ref.2) • u_dir)`
      let c_ref : ℂ := (ts_ref.2 : ℂ)
      let g_τ : ℂ → ℂ := fun w => H (Δ_of (τ, ts_ref.2) + (w - c_ref) • u_dir)
      have hΔ_decomp : ∀ s : ℝ,
          Δ_of (τ, s) = Δ_of (τ, ts_ref.2) + ((s : ℂ) - c_ref) • u_dir := by
        intro s
        dsimp only [Δ_of, u_dir, c_ref, rotTSLin, LinearMap.coe_mk, AddHom.coe_mk]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> push_cast <;> ring
      have hτ_diff : |τ - ts_ref.1| ≤ ℓ := by
        have h1 := hτ_in; have h2 := href_box.1
        rw [Set.mem_Ico] at h1 h2
        have hstep : ((q_idx + 1 : ℤ) : ℝ) * ℓ = (q_idx : ℝ) * ℓ + ℓ := by push_cast; ring
        rw [hstep] at h1 h2
        rw [abs_le]; constructor <;> linarith
      have hcN_base : cNorm (Δ_of (τ, ts_ref.2)) ≤ d / 2 := by
        have hℓ_eq : ℓ = d / 2 := rfl
        rw [← hℓ_eq, ← Real.sqrt_sq hℓ_pos.le]
        unfold cNorm
        apply Real.sqrt_le_sqrt
        rw [hΔ_cNormSq (τ, ts_ref.2), sub_self]
        have : (τ - ts_ref.1) ^ 2 ≤ ℓ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ_diff 2
        linarith
      have hR16 : R_rad = 16 * d := by dsimp only [d]; ring
      have h5d_in : ∀ w ∈ ball c_ref (5 * d),
          Δ_of (τ, ts_ref.2) + (w - c_ref) • u_dir ∈ cBall R_rad := by
        intro w hw
        rw [mem_ball, dist_eq_norm] at hw
        rw [mem_cBall_iff hR_pos]
        calc cNorm (Δ_of (τ, ts_ref.2) + (w - c_ref) • u_dir)
            ≤ cNorm (Δ_of (τ, ts_ref.2)) + cNorm ((w - c_ref) • u_dir) := cNorm_triangle _ _
          _ = cNorm (Δ_of (τ, ts_ref.2)) + ‖w - c_ref‖ := by rw [cNorm_smul, hu_cNorm, mul_one]
          _ < d / 2 + 5 * d := add_lt_add_of_le_of_lt hcN_base hw
          _ < R_rad := by linarith
      have hg_diff : DifferentiableOn ℂ g_τ (ball c_ref (5 * d)) := by
        refine hH_diff.comp (fun w _ => ?_) h5d_in
        exact (((hasDerivAt_id' w).sub_const c_ref).smul_const u_dir).differentiableAt.differentiableWithinAt.const_add _
      have hg_bnd : ∀ w ∈ closedBall c_ref (4 * d), ‖g_τ w‖ ≤ M_big :=
        fun w hw => hH_bnd _ (h5d_in w (closedBall_subset_ball (by linarith) hw))
      obtain ⟨p_poly, hdeg, hp_approx⟩ :=
        taylor_poly_approx_on_closedBall hd_pos hM_nn hg_diff hg_bnd D
      obtain ⟨badSet_τ, _, hbad_vol, hroot_avoid⟩ :=
        poly_root_avoidance_ratio_bound p_poly hdeg hδ_pos hρ_pos.le
      refine (measure_mono ?_).trans hbad_vol
      intro s hs_bad
      change (τ, s) ∈ BadTS at hs_bad
      obtain ⟨⟨_, hs_in⟩, t, ht_mem, hstrict⟩ := hs_bad
      by_contra hs_not_bad
      have hs_diff : |s - ts_ref.2| ≤ ℓ := by
        have h1 := hs_in; have h2 := href_box.2
        rw [Set.mem_Ico] at h1 h2
        have hstep : ((p_idx + 1 : ℤ) : ℝ) * ℓ = (p_idx : ℝ) * ℓ + ℓ := by push_cast; ring
        rw [hstep] at h1 h2
        rw [abs_le]; constructor <;> linarith
      have hs_2d : (s : ℂ) ∈ closedBall c_ref (2 * d) := by
        rw [mem_closedBall, dist_eq_norm]
        have : (s : ℂ) - c_ref = ((s - ts_ref.2 : ℝ) : ℂ) := by dsimp only [c_ref]; push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        have hℓ_eq : ℓ = d / 2 := rfl
        linarith
      rw [mem_closedBall, dist_zero_right] at ht_mem
      have hst_2d : (s : ℂ) + t ∈ closedBall c_ref (2 * d) := by
        rw [mem_closedBall, dist_eq_norm]
        have : ((s : ℂ) + t) - c_ref = (((s - ts_ref.2 : ℝ) : ℂ)) + t := by
          dsimp only [c_ref]; push_cast; ring
        rw [this]
        have hℓ_eq : ℓ = d / 2 := rfl
        calc ‖(((s - ts_ref.2 : ℝ) : ℂ)) + t‖
            ≤ ‖(((s - ts_ref.2 : ℝ) : ℂ))‖ + ‖t‖ := norm_add_le _ _
          _ = |s - ts_ref.2| + ‖t‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ℓ + (d / 4) := add_le_add hs_diff (ht_mem.trans hρ_le)
          _ ≤ 2 * d := by linarith
      have hg_s : g_τ (s : ℂ) = H (Δ_of (τ, s)) := by
        dsimp only [g_τ]; rw [← hΔ_decomp s]
      have hg_st : g_τ ((s : ℂ) + t) = H (Δ_of (τ, s) + t • u_dir) := by
        dsimp only [g_τ]
        have h1 : (((s : ℂ) + t) - c_ref) • u_dir = ((s : ℂ) - c_ref) • u_dir + t • u_dir := by
          rw [← add_smul]; congr 1; ring
        rw [h1, ← add_assoc, ← hΔ_decomp s]
      let T_s : ℝ := max 1 ‖H (Δ_of (τ, s))‖
      have hTs_ge1 : 1 ≤ T_s := le_max_left _ _
      have hap1 : ‖g_τ (s : ℂ) - p_poly.eval (s : ℂ)‖ ≤ (200 : ℝ)⁻¹ :=
        (hp_approx _ hs_2d).trans htail2
      have hap2 : ‖g_τ ((s : ℂ) + t) - p_poly.eval ((s : ℂ) + t)‖ ≤ (200 : ℝ)⁻¹ :=
        (hp_approx _ hst_2d).trans htail2
      have hps_le : ‖p_poly.eval (s : ℂ)‖ ≤ T_s + (200 : ℝ)⁻¹ := by
        have htri : ‖p_poly.eval (s : ℂ)‖ ≤ ‖g_τ (s : ℂ)‖ + ‖g_τ (s : ℂ) - p_poly.eval (s : ℂ)‖ := by
          calc ‖p_poly.eval (s : ℂ)‖ = ‖g_τ (s : ℂ) - (g_τ (s : ℂ) - p_poly.eval (s : ℂ))‖ := by
                congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        have hgs_le : ‖g_τ (s : ℂ)‖ ≤ T_s := by rw [hg_s]; exact le_max_right _ _
        linarith
      have hpst_le : ‖p_poly.eval ((s : ℂ) + t)‖ ≤ (4 / 3 : ℝ) * (T_s + (200 : ℝ)⁻¹) := by
        calc ‖p_poly.eval ((s : ℂ) + t)‖
            ≤ Real.exp ((D : ℝ) * (ρ / δ)) * ‖p_poly.eval (s : ℂ)‖ :=
              hroot_avoid s hs_not_bad t ht_mem
          _ ≤ Real.exp (1 / 4 : ℝ) * (T_s + (200 : ℝ)⁻¹) :=
              mul_le_mul (Real.exp_le_exp.mpr hratio) hps_le (norm_nonneg _) (Real.exp_nonneg _)
          _ ≤ (4 / 3 : ℝ) * (T_s + (200 : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right hexp14 (by positivity)
      have hgst_le : ‖H (Δ_of (τ, s) + t • u_dir)‖ ≤ 3 * T_s := by
        rw [← hg_st]
        have htri : ‖g_τ ((s : ℂ) + t)‖ ≤
            ‖p_poly.eval ((s : ℂ) + t)‖ + ‖g_τ ((s : ℂ) + t) - p_poly.eval ((s : ℂ) + t)‖ := by
          calc ‖g_τ ((s : ℂ) + t)‖ =
                ‖p_poly.eval ((s : ℂ) + t) + (g_τ ((s : ℂ) + t) - p_poly.eval ((s : ℂ) + t))‖ := by
                congr 1; ring
            _ ≤ _ := norm_add_le _ _
        linarith
      exact not_lt_of_ge hgst_le hstrict
    · rw [Set.indicator_of_notMem hτ_in]
      have hemp : Prod.mk τ ⁻¹' BadTS = ∅ := by
        ext s
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem
        exact hτ_in hmem.1.1
      rw [hemp, measure_empty]
  -- Step 3: Tonelli integration over `τ` (`Measure.volume_eq_prod` + `Measure.prod_apply`)
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hBad_meas]
  calc ∫⁻ τ, volume (Prod.mk τ ⁻¹' BadTS) ∂volume
      ≤ ∫⁻ τ, (Ico ((q_idx : ℝ) * ℓ) (((q_idx + 1 : ℤ) : ℝ) * ℓ)).indicator
          (fun _ => ENNReal.ofReal (2 * (D : ℝ) * δ)) τ ∂volume :=
        lintegral_mono hslice_le
    _ = ENNReal.ofReal (2 * (D : ℝ) * δ) *
          volume (Ico ((q_idx : ℝ) * ℓ) (((q_idx + 1 : ℤ) : ℝ) * ℓ)) :=
        lintegral_indicator_const measurableSet_Ico _
    _ = ENNReal.ofReal (2 * (D : ℝ) * δ * ℓ) := by
        rw [Real.volume_Ico]
        have hlen : ((q_idx + 1 : ℤ) : ℝ) * ℓ - (q_idx : ℝ) * ℓ = ℓ := by push_cast; ring
        rw [hlen, ← ENNReal.ofReal_mul (by positivity)]

/-- Measurable 2D coordinate bad set inside a single `(τ, s)` box `tsBox ((R_rad / 16) / 2) qp.1 qp.2`
at sheet `sh` and direction angle `θ`, combining the backward-chart null set `MeasNull` and the
fiberwise directional failure sets `BadTS` across `i ∈ [L, R_idx]` and `p, q : Fin 2`. -/
private noncomputable def SectionStageData.cellBad2D
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (a L R_idx : ℤ) (R_rad ρ θ : ℝ)
    (Adm : Torus → Prop)
    (hAdm_valid : ∀ z, Adm z → S.HasValidContinuation z a L R_idx R_rad)
    (sh : Bool) (qp : ℤ × ℤ) : Set (ℝ × ℝ) := by
  classical
  let ℓ : ℝ := (R_rad / 16) / 2
  let u_dir : ℂ × ℂ := ((Real.cos θ : ℂ), (Real.sin θ : ℂ))
  exact if hne : ∃ z : Torus, Adm z ∧
      (F.sec k).sheet (goodOrb F k z a) = sh ∧
      rotTSLin θ (F.phaseLift k (goodOrb F k z a), (F.sec k).energy (goodOrb F k z a)) ∈
        tsBox ℓ qp.1 qp.2 then
    let z_ref : Torus := Classical.choose hne
    let hv_ref : S.HasValidContinuation z_ref a L R_idx R_rad :=
      hAdm_valid z_ref (Classical.choose_spec hne).1
    let MeasNull : Set (ℝ × ℝ) :=
      Classical.choose (S.exists_measurable_null_germ_shift hv_ref)
    let ts_ref : ℝ × ℝ :=
      rotTSLin θ (F.phaseLift k (goodOrb F k z_ref a), (F.sec k).energy (goodOrb F k z_ref a))
    let xy_ref : ℝ × ℝ := rotTSLin θ ts_ref
    let Δ_of : ℝ × ℝ → ℂ × ℂ := fun ts =>
      ((((rotTSLin θ ts).1 - xy_ref.1 : ℝ) : ℂ),
       (((rotTSLin θ ts).2 - xy_ref.2 : ℝ) : ℂ))
    let BadTS (i : ℤ) (p q : Fin 2) : Set (ℝ × ℝ) :=
      { ts ∈ tsBox ℓ qp.1 qp.2 |
        ∃ t ∈ closedBall (0 : ℂ) ρ,
          3 * max 1 ‖S.orbitDPhi z_ref a i (Δ_of ts) p q‖ <
            ‖S.orbitDPhi z_ref a i (Δ_of ts + t • u_dir) p q‖ }
    (((fun xy : ℝ × ℝ =>
        (xy.1 - F.phaseLift k (goodOrb F k z_ref a),
         xy.2 - (F.sec k).energy (goodOrb F k z_ref a))) ⁻¹' MeasNull) ∩
      (rotTSLin θ ⁻¹' tsBox ℓ qp.1 qp.2)) ∪
    (rotTSLin θ ⁻¹' (⋃ i ∈ Finset.Icc L R_idx, ⋃ p : Fin 2, ⋃ q : Fin 2, BadTS i p q))
  else ∅

private lemma SectionStageData.cellBad2D_meas_and_vol
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {N : ℕ} {a L R_idx : ℤ} (hseg_len : (R_idx - L).toNat ≤ N)
    {R_rad B_max δ ρ θ : ℝ} {D F_exp : ℕ}
    (hR_pos : 0 < R_rad) (hB2 : 2 ≤ B_max)
    (hδ_pos : 0 < δ) (hδ_eq : δ = (R_rad / 16) / (N : ℝ) ^ F_exp)
    (hρ_pos : 0 < ρ) (hρ_le_d4 : ρ ≤ (R_rad / 16) / 4)
    (htail2 : (2 * B_max) ^ N * ((2 : ℝ)⁻¹) ^ D ≤ (200 : ℝ)⁻¹)
    (hratio : (D : ℝ) * (ρ / δ) ≤ 1 / 4)
    (Adm : Torus → Prop)
    (hAdm_valid : ∀ z, Adm z → S.HasValidContinuation z a L R_idx R_rad)
    (hAdm_step : ∀ z, Adm z →
      ∀ j : ℤ, L ≤ j → j < R_idx → (F.sec k).stepBound (goodOrb F k z j) ≤ B_max)
    (sh : Bool) (qp : ℤ × ℤ) :
    let ℓ : ℝ := (R_rad / 16) / 2
    let C_cell : ℝ := 16 * ((N + 1 : ℕ) : ℝ) * (D : ℝ) / (N : ℝ) ^ F_exp
    MeasurableSet (S.cellBad2D a L R_idx R_rad ρ θ Adm hAdm_valid sh qp) ∧
    volume (S.cellBad2D a L R_idx R_rad ρ θ Adm hAdm_valid sh qp) ≤
      ENNReal.ofReal (C_cell * ℓ ^ 2) := by
  classical
  intro ℓ C_cell
  let I_seg : Finset ℤ := Finset.Icc L R_idx
  let M_big : ℝ := (2 * B_max) ^ N
  have hM_nn : 0 ≤ M_big := by dsimp only [M_big]; positivity
  have hI_card : (I_seg.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    dsimp only [I_seg]
    rw [Int.card_Icc]
    have h1 : (R_idx + 1 - L).toNat ≤ N + 1 := by omega
    exact_mod_cast h1
  unfold SectionStageData.cellBad2D
  dsimp only
  split_ifs with hne
  · let z_ref : Torus := Classical.choose hne
    have hz_adm := (Classical.choose_spec hne).1
    have hv_ref : S.HasValidContinuation z_ref a L R_idx R_rad := hAdm_valid z_ref hz_adm
    have href_box := (Classical.choose_spec hne).2.2
    have href_props := (S.validContinuation_props hv_ref).1
    have href_ebnd : ∀ i ∈ I_seg, ∀ ζ ∈ cBall R_rad, ∀ p q : Fin 2,
        ‖S.orbitDPhi z_ref a i ζ p q‖ ≤ M_big := by
      intro i hi ζ hζ p q
      exact (S.orbitDPhi_entry_le_pow hv_ref hB2 (hAdm_step z_ref hz_adm) i hi ζ hζ p q).trans
        (pow_le_pow_right₀ (by linarith) hseg_len)
    have hNull_spec := Classical.choose_spec (S.exists_measurable_null_germ_shift hv_ref)
    let MeasNull := Classical.choose (S.exists_measurable_null_germ_shift hv_ref)
    let ts_ref := rotTSLin θ
      (F.phaseLift k (goodOrb F k z_ref a), (F.sec k).energy (goodOrb F k z_ref a))
    let xy_ref := rotTSLin θ ts_ref
    let Δ_of : ℝ × ℝ → ℂ × ℂ := fun ts =>
      ((((rotTSLin θ ts).1 - xy_ref.1 : ℝ) : ℂ),
       (((rotTSLin θ ts).2 - xy_ref.2 : ℝ) : ℂ))
    let u_dir : ℂ × ℂ := ((Real.cos θ : ℂ), (Real.sin θ : ℂ))
    let BadTS (i : ℤ) (p q : Fin 2) : Set (ℝ × ℝ) :=
      { ts ∈ tsBox ℓ qp.1 qp.2 |
        ∃ t ∈ closedBall (0 : ℂ) ρ,
          3 * max 1 ‖S.orbitDPhi z_ref a i (Δ_of ts) p q‖ <
            ‖S.orbitDPhi z_ref a i (Δ_of ts + t • u_dir) p q‖ }
    have hBadTS_pq : ∀ i ∈ I_seg, ∀ p q : Fin 2,
        MeasurableSet (BadTS i p q) ∧
        volume (BadTS i p q) ≤ ENNReal.ofReal (2 * (D : ℝ) * δ * ℓ) := by
      intro i hi p q
      exact single_box_slice_bad_volume hR_pos hM_nn hδ_pos hρ_pos hρ_le_d4 htail2 hratio
        ((href_props i hi).2.2.1 p q) (fun ζ hζ => href_ebnd i hi ζ hζ p q) href_box
    have hmeas1 : MeasurableSet
        (((fun xy : ℝ × ℝ =>
            (xy.1 - F.phaseLift k (goodOrb F k z_ref a),
             xy.2 - (F.sec k).energy (goodOrb F k z_ref a))) ⁻¹' MeasNull) ∩
          (rotTSLin θ ⁻¹' tsBox ℓ qp.1 qp.2)) :=
      (((measurable_fst.sub measurable_const).prodMk
        (measurable_snd.sub measurable_const)) hNull_spec.1).inter
        ((rotTSLin_continuous θ).measurable (measurableSet_tsBox ℓ qp.1 qp.2))
    have hmeas_u : MeasurableSet (⋃ i ∈ I_seg, ⋃ p : Fin 2, ⋃ q : Fin 2, BadTS i p q) :=
      Finset.measurableSet_biUnion I_seg (fun i hi =>
        MeasurableSet.iUnion (fun p => MeasurableSet.iUnion (fun q => (hBadTS_pq i hi p q).1)))
    have hmeas2 : MeasurableSet
        (rotTSLin θ ⁻¹' (⋃ i ∈ I_seg, ⋃ p : Fin 2, ⋃ q : Fin 2, BadTS i p q)) :=
      (rotTSLin_continuous θ).measurable hmeas_u
    refine ⟨hmeas1.union hmeas2, ?_⟩
    have hvol1 : volume (((fun xy : ℝ × ℝ =>
          (xy.1 - F.phaseLift k (goodOrb F k z_ref a),
           xy.2 - (F.sec k).energy (goodOrb F k z_ref a))) ⁻¹' MeasNull) ∩
        (rotTSLin θ ⁻¹' tsBox ℓ qp.1 qp.2)) = 0 := by
      refine measure_mono_null Set.inter_subset_left ?_
      have hpre : (fun xy : ℝ × ℝ =>
          (xy.1 - F.phaseLift k (goodOrb F k z_ref a),
           xy.2 - (F.sec k).energy (goodOrb F k z_ref a))) ⁻¹' MeasNull =
          (fun xy : ℝ × ℝ => xy + (F.phaseLift k (goodOrb F k z_ref a),
            (F.sec k).energy (goodOrb F k z_ref a))) '' MeasNull := by
        ext xy
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · intro h
          refine ⟨(xy.1 - F.phaseLift k (goodOrb F k z_ref a),
            xy.2 - (F.sec k).energy (goodOrb F k z_ref a)), h, ?_⟩
          ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
        · rintro ⟨u, hu, rfl⟩
          have : ((u + (F.phaseLift k (goodOrb F k z_ref a),
                (F.sec k).energy (goodOrb F k z_ref a))).1 -
              F.phaseLift k (goodOrb F k z_ref a),
            (u + (F.phaseLift k (goodOrb F k z_ref a),
                (F.sec k).energy (goodOrb F k z_ref a))).2 -
              (F.sec k).energy (goodOrb F k z_ref a)) = u := by
            ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
          rwa [this]
      rw [hpre]
      exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        (μ := volume) (differentiable_id.add_const _).differentiableOn hNull_spec.2.1
    have hvol2 : volume (rotTSLin θ ⁻¹'
        (⋃ i ∈ I_seg, ⋃ p : Fin 2, ⋃ q : Fin 2, BadTS i p q)) ≤
        ENNReal.ofReal (C_cell * ℓ ^ 2) := by
      rw [volume_rotTSLin_preimage]
      have h2δℓ : 2 * (D : ℝ) * δ * ℓ = (4 * (D : ℝ) / (N : ℝ) ^ F_exp) * ℓ ^ 2 := by
        rw [hδ_eq]; dsimp only [ℓ]; ring
      calc volume (⋃ i ∈ I_seg, ⋃ p : Fin 2, ⋃ q : Fin 2, BadTS i p q)
          ≤ ∑ i ∈ I_seg, volume (⋃ p : Fin 2, ⋃ q : Fin 2, BadTS i p q) :=
            measure_biUnion_finset_le I_seg _
        _ ≤ ∑ i ∈ I_seg, ∑ p : Fin 2, ∑ q : Fin 2, volume (BadTS i p q) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            refine (measure_iUnion_fintype_le volume _).trans ?_
            exact Finset.sum_le_sum (fun p _ => measure_iUnion_fintype_le volume _)
        _ ≤ ∑ _i ∈ I_seg, ∑ _p : Fin 2, ∑ _q : Fin 2,
              ENNReal.ofReal ((4 * (D : ℝ) / (N : ℝ) ^ F_exp) * ℓ ^ 2) := by
            refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun p _ =>
              Finset.sum_le_sum (fun q _ => ?_)))
            rw [← h2δℓ]; exact (hBadTS_pq i hi p q).2
        _ = ENNReal.ofReal ((I_seg.card : ℝ) * 4 *
              ((4 * (D : ℝ) / (N : ℝ) ^ F_exp) * ℓ ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast 2, ← ENNReal.ofReal_natCast I_seg.card,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
        _ ≤ ENNReal.ofReal (C_cell * ℓ ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            dsimp only [C_cell]
            have hfac_nn : 0 ≤ (4 * (D : ℝ) / (N : ℝ) ^ F_exp) * ℓ ^ 2 := by positivity
            calc (I_seg.card : ℝ) * 4 * ((4 * (D : ℝ) / (N : ℝ) ^ F_exp) * ℓ ^ 2)
                = 4 * (I_seg.card : ℝ) * ((4 * (D : ℝ) / (N : ℝ) ^ F_exp) * ℓ ^ 2) := by ring
              _ ≤ 4 * ((N + 1 : ℕ) : ℝ) * ((4 * (D : ℝ) / (N : ℝ) ^ F_exp) * ℓ ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith) hfac_nn
              _ = (16 * ((N + 1 : ℕ) : ℝ) * (D : ℝ) / (N : ℝ) ^ F_exp) * ℓ ^ 2 := by ring
    calc volume (_ ∪ _) ≤ volume _ + volume _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C_cell * ℓ ^ 2) := by rw [hvol1, zero_add]; exact hvol2
  · exact ⟨MeasurableSet.empty, by simp⟩

private lemma SectionStageData.notMem_cellBad2D_dir_bound
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {a L R_idx : ℤ} {R_rad ρ θ : ℝ}
    (hR_pos : 0 < R_rad) (hρ_le_d4 : ρ ≤ (R_rad / 16) / 4)
    (Adm : Torus → Prop)
    (hAdm_valid : ∀ z, Adm z → S.HasValidContinuation z a L R_idx R_rad)
    {sh : Bool} {qp : ℤ × ℤ} {z : Torus}
    (hz_adm : Adm z)
    (hsh_z : (F.sec k).sheet (goodOrb F k z a) = sh)
    (hts_z_box : rotTSLin θ
      (F.phaseLift k (goodOrb F k z a), (F.sec k).energy (goodOrb F k z a)) ∈
        tsBox ((R_rad / 16) / 2) qp.1 qp.2)
    (hxy_not_bad : (F.phaseLift k (goodOrb F k z a), (F.sec k).energy (goodOrb F k z a)) ∉
      S.cellBad2D a L R_idx R_rad ρ θ Adm hAdm_valid sh qp) :
    ∀ i ∈ Finset.Icc L R_idx, ∀ p q : Fin 2, ∀ t ∈ closedBall (0 : ℂ) ρ,
      ‖S.orbitDPhi z a i (t • ((Real.cos θ : ℂ), (Real.sin θ : ℂ))) p q‖ ≤
        3 * eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) := by
  classical
  let ℓ : ℝ := (R_rad / 16) / 2
  let u_dir : ℂ × ℂ := ((Real.cos θ : ℂ), (Real.sin θ : ℂ))
  have hℓ_pos : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hne_wit : ∃ w : Torus, Adm w ∧
      (F.sec k).sheet (goodOrb F k w a) = sh ∧
      rotTSLin θ (F.phaseLift k (goodOrb F k w a), (F.sec k).energy (goodOrb F k w a)) ∈
        tsBox ℓ qp.1 qp.2 := ⟨z, hz_adm, hsh_z, hts_z_box⟩
  unfold SectionStageData.cellBad2D at hxy_not_bad
  dsimp only at hxy_not_bad
  split_ifs at hxy_not_bad with hne
  swap
  · exact (hne hne_wit).elim
  let z_ref : Torus := Classical.choose hne
  have hz_ref_adm := (Classical.choose_spec hne).1
  have hv_ref : S.HasValidContinuation z_ref a L R_idx R_rad := hAdm_valid z_ref hz_ref_adm
  have hsh_ref : (F.sec k).sheet (goodOrb F k z_ref a) = sh :=
    (Classical.choose_spec hne).2.1
  have hts_ref_box : rotTSLin θ
      (F.phaseLift k (goodOrb F k z_ref a), (F.sec k).energy (goodOrb F k z_ref a)) ∈
      tsBox ℓ qp.1 qp.2 := (Classical.choose_spec hne).2.2
  have hv_z : S.HasValidContinuation z a L R_idx R_rad := hAdm_valid z hz_adm
  have hz_good : z ∈ F.goodCarrier k := hv_z.1
  have hz_props := (S.validContinuation_props hv_z).1
  have hNull_spec := Classical.choose_spec (S.exists_measurable_null_germ_shift hv_ref)
  let Δ_a : ℝ × ℝ :=
    (F.phaseLift k (goodOrb F k z a) - F.phaseLift k (goodOrb F k z_ref a),
     (F.sec k).energy (goodOrb F k z a) - (F.sec k).energy (goodOrb F k z_ref a))
  have hΔ_not_null : Δ_a ∉ Classical.choose (S.exists_measurable_null_germ_shift hv_ref) := by
    intro hnull
    apply hxy_not_bad
    left
    exact ⟨hnull, hts_z_box⟩
  let ts_z := rotTSLin θ (F.phaseLift k (goodOrb F k z a), (F.sec k).energy (goodOrb F k z a))
  let ts_ref := rotTSLin θ
    (F.phaseLift k (goodOrb F k z_ref a), (F.sec k).energy (goodOrb F k z_ref a))
  have hΔ_sq : Δ_a.1 ^ 2 + Δ_a.2 ^ 2 < (R_rad / 4) ^ 2 := by
    have hlin : rotTSLin θ Δ_a = ts_z - ts_ref := by
      dsimp only [Δ_a, ts_z, ts_ref]
      rw [← map_sub]; rfl
    rw [← rotTSLin_sq θ Δ_a, hlin]
    change ts_z ∈ tsBox ℓ qp.1 qp.2 at hts_z_box
    change ts_ref ∈ tsBox ℓ qp.1 qp.2 at hts_ref_box
    obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hts_z_box
    obtain ⟨⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩ := hts_ref_box
    have hsq1 : (ts_z.1 - ts_ref.1) ^ 2 < ℓ ^ 2 := by
      have hstep : ((qp.1 + 1 : ℤ) : ℝ) * ℓ = (qp.1 : ℝ) * ℓ + ℓ := by push_cast; ring
      have habs : |ts_z.1 - ts_ref.1| < ℓ := by
        rw [abs_lt]; constructor <;> linarith
      rw [← sq_abs]; exact pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
    have hsq2 : (ts_z.2 - ts_ref.2) ^ 2 < ℓ ^ 2 := by
      have hstep : ((qp.2 + 1 : ℤ) : ℝ) * ℓ = (qp.2 : ℝ) * ℓ + ℓ := by push_cast; ring
      have habs : |ts_z.2 - ts_ref.2| < ℓ := by
        rw [abs_lt]; constructor <;> linarith
      rw [← sq_abs]; exact pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
    have hℓ_R : 2 * ℓ ^ 2 < (R_rad / 4) ^ 2 := by
      dsimp only [ℓ]; nlinarith [sq_pos_of_pos hR_pos]
    change (ts_z.1 - ts_ref.1) ^ 2 + (ts_z.2 - ts_ref.2) ^ 2 < (R_rad / 4) ^ 2
    linarith
  have hshift_eq := hNull_spec.2.2 hv_z (hsh_z.trans hsh_ref.symm) hΔ_sq hΔ_not_null
  have hΔ_of_eq : (((Δ_a.1 : ℂ), (Δ_a.2 : ℂ))) =
      ((((rotTSLin θ ts_z).1 - (rotTSLin θ ts_ref).1 : ℝ) : ℂ),
       (((rotTSLin θ ts_z).2 - (rotTSLin θ ts_ref).2 : ℝ) : ℂ)) := by
    dsimp only [ts_z, ts_ref, Δ_a]
    rw [rotTSLin_invol, rotTSLin_invol]
  intro i hi p q t ht
  have ht_R2 : t • u_dir ∈ cBall (R_rad / 2) := by
    rw [mem_cBall_iff (half_pos hR_pos), cNorm_smul]
    have hu1 : cNorm u_dir = 1 := by
      dsimp only [u_dir, cNorm, cNormSq]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    rw [hu1, mul_one]
    rw [mem_closedBall, dist_zero_right] at ht
    have hd4 : (R_rad / 16) / 4 < R_rad / 2 := by linarith
    exact lt_of_le_of_lt (ht.trans hρ_le_d4) hd4
  have h0_R2 : ((0 : ℂ), (0 : ℂ)) ∈ cBall (R_rad / 2) := zero_mem_cBall (half_pos hR_pos)
  have hval_t := hshift_eq i hi (t • u_dir) ht_R2 p q
  have hval_0 := hshift_eq i hi (0, 0) h0_R2 p q
  have hadd0 : ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) + (0, 0) = ((Δ_a.1 : ℂ), (Δ_a.2 : ℂ)) := by
    ext <;> simp
  rw [hadd0] at hval_0
  have hle_max : ‖S.orbitDPhi z a i (t • u_dir) p q‖ ≤
      3 * max 1 ‖S.orbitDPhi z a i (0, 0) p q‖ := by
    rw [hval_t, hval_0, hΔ_of_eq]
    by_contra hgt
    push Not at hgt
    apply hxy_not_bad
    right
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q,
      ⟨hts_z_box, t, ht, hgt⟩⟩⟩⟩
  have h0_mat : S.orbitDPhi z a i (0, 0) p q =
      ((transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) p q : ℂ) := by
    rw [(hz_props i hi).2.2.2.2.2]; rfl
  have hT_ge1 : 1 ≤ eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) := by
    apply one_le_eucOpNorm_of_det_abs_ge_one
    rw [transferMat_det_eq_one (fun s => (S.good_germs _ (S.orb_mem hz_good s)).2.2.2.2.1),
      abs_one]
  have hmax_le : max 1 ‖S.orbitDPhi z a i (0, 0) p q‖ ≤
      eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) := by
    rw [h0_mat, Complex.norm_real, Real.norm_eq_abs]
    exact max_le hT_ge1 (abs_entry_le_eucOpNorm _ p q)
  exact hle_max.trans (by linarith)

/-- **One-Stage Radius Reduction in a Full Complex Ball (`R06` eq. `(1)`, L38–56)**:
Given `2 ≤ N`, `2 ≤ K_c`, `Q_nat : ℕ`, `L ≤ a ≤ R_idx` with `(R_idx - L).toNat ≤ N`,
`0 < R_rad ≤ 1`, and any class `Adm : Torus → Prop` of centers satisfying
`S.HasValidContinuation z a L R_idx R_rad` and `stepBound ≤ N^{K_c}` across `[L, R_idx)`,
there is a measurable set `Removed ⊆ F.goodCarrier k` with
`((F.sec k).prob Removed).toReal ≤ 7680 * (K_c + 1)² * N^{-Q_nat}` outside which every `z` with
`Adm z` satisfies on `R_next = R_rad / (1000 * N^{Q_nat + K_c + 15})`:
1. `‖S.orbitDPhi z a i ζ p q - T_{a, i} p q‖ ≤ (1 / 25) * eucOpNorm T_{a, i}` for `cNorm ζ ≤ R_next`,
2. `cNorm (S.orbitPhi z a i ζ) ≤ 2 * eucOpNorm T_{a, i} * cNorm ζ` on `cBall R_next`. -/
theorem SectionStageData.one_stage_radius_reduction
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {N K_c : ℕ} (hN : 2 ≤ N) (hKc : 2 ≤ K_c) (Q_nat : ℕ)
    {a L R_idx : ℤ} (_hLa : L ≤ a) (_haR : a ≤ R_idx) (hseg_len : (R_idx - L).toNat ≤ N)
    {R_rad : ℝ} (hR_pos : 0 < R_rad) (hR_le1 : R_rad ≤ 1)
    (Adm : Torus → Prop)
    (hAdm_valid : ∀ z, Adm z → S.HasValidContinuation z a L R_idx R_rad)
    (hAdm_step : ∀ z, Adm z →
      ∀ j : ℤ, L ≤ j → j < R_idx → (F.sec k).stepBound (goodOrb F k z j) ≤ (N : ℝ) ^ K_c) :
    let A_exp : ℕ := Q_nat + K_c + 15
    let R_next : ℝ := R_rad / (1000 * (N : ℝ) ^ A_exp)
    ∃ Removed : Set Torus,
      MeasurableSet Removed ∧
      Removed ⊆ F.goodCarrier k ∧
      ((F.sec k).prob Removed).toReal ≤
        7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹ ∧
      ∀ {z : Torus}, Adm z → z ∉ Removed →
        (∀ i ∈ Finset.Icc L R_idx, ∀ ζ : ℂ × ℂ, cNorm ζ ≤ R_next → ∀ p q : Fin 2,
          let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
          ‖S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ)‖ ≤ (1 / 25 : ℝ) * eucOpNorm T_ai) ∧
        (∀ i ∈ Finset.Icc L R_idx, ∀ ζ ∈ cBall R_next,
          let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
          cNorm (S.orbitPhi z a i ζ) ≤ 2 * eucOpNorm T_ai * cNorm ζ) := by
  classical
  intro A_exp R_next
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let B_max : ℝ := (N : ℝ) ^ K_c
  have hB2 : 2 ≤ B_max := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ K_c := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (N : ℝ) ^ K_c := pow_le_pow_left₀ (by norm_num) hN_ge2 K_c
  let M_big : ℝ := (2 * B_max) ^ N
  have hM_nn : 0 ≤ M_big := by dsimp only [M_big]; positivity
  let D : ℕ := (K_c + 1) * N ^ 2 + 8
  have hD_ge1 : 1 ≤ D := by dsimp only [D]; omega
  let F_exp : ℕ := Q_nat + 6
  let d : ℝ := R_rad / 16
  let ℓ : ℝ := d / 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hℓ_pos : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hℓ_half : ℓ ≤ 1 / 2 := by dsimp only [ℓ, d]; linarith
  let δ : ℝ := d / (N : ℝ) ^ F_exp
  let ρ : ℝ := R_rad / (N : ℝ) ^ A_exp
  have hδ_pos : 0 < δ := div_pos hd_pos (pow_pos hN_pos _)
  have hρ_pos : 0 < ρ := div_pos hR_pos (pow_pos hN_pos _)
  have hρ_le_R : ρ ≤ R_rad :=
    div_le_self hR_pos.le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (N : ℝ)))
  have hρ_le_d4 : ρ ≤ d / 4 := by
    dsimp only [ρ, d]
    have h64 : (64 : ℝ) ≤ (N : ℝ) ^ A_exp := by
      have h6 : 6 ≤ A_exp := by dsimp only [A_exp]; omega
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (2 : ℝ) ^ A_exp := pow_le_pow_right₀ (by norm_num) h6
        _ ≤ (N : ℝ) ^ A_exp := pow_le_pow_left₀ (by norm_num) hN_ge2 A_exp
    rw [div_div, show (16 : ℝ) * 4 = 64 by norm_num]
    exact div_le_div_of_nonneg_left hR_pos.le (by norm_num) h64
  have htail2 : M_big * ((2 : ℝ)⁻¹) ^ D ≤ (200 : ℝ)⁻¹ := by
    have h2B : 2 * B_max ≤ (N : ℝ) ^ (K_c + 1) := by
      dsimp only [B_max]
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hN_ge2 (pow_nonneg hN_pos.le _)
    have hN_le_2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2) (n := N)).le
    have hM_le : M_big ≤ (2 : ℝ) ^ ((K_c + 1) * N ^ 2) := by
      calc M_big ≤ ((N : ℝ) ^ (K_c + 1)) ^ N :=
            pow_le_pow_left₀ (by positivity) h2B N
        _ = (N : ℝ) ^ ((K_c + 1) * N) := (pow_mul _ _ _).symm
        _ ≤ ((2 : ℝ) ^ N) ^ ((K_c + 1) * N) :=
            pow_le_pow_left₀ hN_pos.le hN_le_2N _
        _ = (2 : ℝ) ^ ((K_c + 1) * N ^ 2) := by
            rw [← pow_mul]; congr 1; ring
    calc M_big * ((2 : ℝ)⁻¹) ^ D
        ≤ (2 : ℝ) ^ ((K_c + 1) * N ^ 2) * ((2 : ℝ)⁻¹) ^ ((K_c + 1) * N ^ 2 + 8) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ ((K_c + 1) * N ^ 2) * ((2 : ℝ)⁻¹) ^ 8 := by
          rw [pow_add, ← mul_assoc, ← mul_pow]
      _ = ((2 : ℝ)⁻¹) ^ 8 := by norm_num
      _ ≤ (200 : ℝ)⁻¹ := by norm_num
  have htail900 : M_big * ((900 : ℝ)⁻¹) ^ D ≤ (200 : ℝ)⁻¹ := by
    refine le_trans ?_ htail2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) D) hM_nn
  have hD_le : D ≤ 2 * (K_c + 1) * N ^ 2 := by
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    have h3 : 3 ≤ K_c + 1 := by omega
    dsimp only [D]; nlinarith
  have hratio : (D : ℝ) * (ρ / δ) ≤ 1 / 4 := by
    have hAF : A_exp = F_exp + (K_c + 9) := by dsimp only [A_exp, F_exp]; omega
    have hρδ : ρ / δ = 16 / (N : ℝ) ^ (K_c + 9) := by
      dsimp only [ρ, δ, d]
      rw [hAF, pow_add]
      have hd_ne : R_rad ≠ 0 := hR_pos.ne'
      have hNF_ne : (N : ℝ) ^ F_exp ≠ 0 := (pow_pos hN_pos _).ne'
      have hNK_ne : (N : ℝ) ^ (K_c + 9) ≠ 0 := (pow_pos hN_pos _).ne'
      field_simp [hd_ne, hNF_ne, hNK_ne]
    rw [hρδ]
    have hKc_pow : ((K_c + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ K_c := by
      have h1 : K_c + 1 ≤ 2 ^ K_c := Nat.lt_pow_self (by norm_num : 1 < 2)
      calc ((K_c + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K_c := by exact_mod_cast h1
        _ ≤ (N : ℝ) ^ K_c := pow_le_pow_left₀ (by norm_num) hN_ge2 K_c
    have h16D : 16 * (D : ℝ) ≤ (N : ℝ) ^ (K_c + 7) := by
      have hD_r : (D : ℝ) ≤ 2 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 := by exact_mod_cast hD_le
      have h32 : (32 : ℝ) ≤ (N : ℝ) ^ 5 := by
        calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          _ ≤ (N : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hN_ge2 5
      calc 16 * (D : ℝ)
          ≤ 32 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 := by linarith
        _ ≤ (N : ℝ) ^ 5 * (N : ℝ) ^ K_c * (N : ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul h32 hKc_pow (by positivity) (by positivity)
            · positivity
        _ = (N : ℝ) ^ (K_c + 7) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
    calc (D : ℝ) * (16 / (N : ℝ) ^ (K_c + 9))
        = (16 * (D : ℝ)) / (N : ℝ) ^ (K_c + 9) := by ring
      _ ≤ (N : ℝ) ^ (K_c + 7) / (N : ℝ) ^ (K_c + 9) :=
          div_le_div_of_nonneg_right h16D (by positivity)
      _ = 1 / (N : ℝ) ^ 2 := by
          have hsplit : (N : ℝ) ^ (K_c + 9) = (N : ℝ) ^ (K_c + 7) * (N : ℝ) ^ 2 := by
            rw [← pow_add]
          rw [hsplit]
          have hne : (N : ℝ) ^ (K_c + 7) ≠ 0 := (pow_pos hN_pos _).ne'
          field_simp [hne]
      _ ≤ 1 / 4 := by
          apply one_div_le_one_div_of_le (by norm_num)
          nlinarith
  let K_dirs : ℕ := 4 * D + 1
  let θ_of (k_dir : Fin K_dirs) : ℝ := 2 * Real.pi * (k_dir.val : ℝ) / (K_dirs : ℝ)
  let u_of (k_dir : Fin K_dirs) : ℂ × ℂ :=
    ((Real.cos (θ_of k_dir) : ℂ), (Real.sin (θ_of k_dir) : ℂ))
  let H_w : ℝ := C / h_mult k + M₀
  have hHw_nn : 0 ≤ H_w := by
    have := S.hC_pos; have := S.hh_pos; have := S.hM₀_nn; positivity
  let boxesOf (k_dir : Fin K_dirs) : Finset (ℤ × ℤ) :=
    Classical.choose (activeTSBoxes_bound hℓ_pos hℓ_half hHw_nn (θ_of k_dir))
  have hboxes_spec : ∀ k_dir : Fin K_dirs,
      (∀ p : ℝ × ℝ, p.1 ∈ Ico (0 : ℝ) 1 → |p.2| < H_w →
        ∃ qp ∈ boxesOf k_dir, rotTSLin (θ_of k_dir) p ∈ tsBox ℓ qp.1 qp.2) ∧
      ((boxesOf k_dir).card : ℝ) * ℓ ^ 2 ≤ 6 * H_w + 6 :=
    fun k_dir => Classical.choose_spec (activeTSBoxes_bound hℓ_pos hℓ_half hHw_nn (θ_of k_dir))
  let I_seg : Finset ℤ := Finset.Icc L R_idx
  let C_cell : ℝ := 16 * ((N + 1 : ℕ) : ℝ) * (D : ℝ) / (N : ℝ) ^ F_exp
  have hC_cell_nn : 0 ≤ C_cell := by dsimp only [C_cell]; positivity
  let BoxBad2D (sh : Bool) (k_dir : Fin K_dirs) (qp : ℤ × ℤ) : Set (ℝ × ℝ) :=
    S.cellBad2D a L R_idx R_rad ρ (θ_of k_dir) Adm hAdm_valid sh qp
  have hBoxBad_props : ∀ (sh : Bool) (k_dir : Fin K_dirs) (qp : ℤ × ℤ),
      MeasurableSet (BoxBad2D sh k_dir qp) ∧
      volume (BoxBad2D sh k_dir qp) ≤ ENNReal.ofReal (C_cell * ℓ ^ 2) :=
    fun sh k_dir qp => S.cellBad2D_meas_and_vol hseg_len hR_pos hB2 hδ_pos rfl hρ_pos
      hρ_le_d4 htail2 hratio Adm hAdm_valid hAdm_step sh qp
  let RemovedPiece (sh : Bool) (k_dir : Fin K_dirs) : Set Torus :=
    F.goodCarrier k ∩ ({ z | (F.sec k).sheet (goodOrb F k z a) = sh } ∩
      (fun z => (F.phaseLift k (goodOrb F k z a), (F.sec k).energy (goodOrb F k z a))) ⁻¹'
        (⋃ qp ∈ boxesOf k_dir, BoxBad2D sh k_dir qp))
  have hPiece_meas : ∀ (sh : Bool) (k_dir : Fin K_dirs),
      MeasurableSet (RemovedPiece sh k_dir) := by
    intro sh k_dir
    have hgor_m : Measurable (fun z => goodOrb F k z a) :=
      measurable_goodOrb F S.returnMap_mp.measurable a
    have hbu_m : MeasurableSet (⋃ qp ∈ boxesOf k_dir, BoxBad2D sh k_dir qp) :=
      Finset.measurableSet_biUnion _ (fun qp _ => (hBoxBad_props sh k_dir qp).1)
    exact (F.measurable_goodCarrier k).inter
      ((((F.sec k).measurable_sheet.comp hgor_m)
          (MeasurableSingletonClass.measurableSet_singleton sh)).inter
        ((((F.measurable_phaseLift k).comp hgor_m).prodMk
          ((F.sec k).measurable_energy.comp hgor_m)) hbu_m))
  have hPiece_prob : ∀ (sh : Bool) (k_dir : Fin K_dirs),
      ((F.sec k).prob (RemovedPiece sh k_dir)).toReal ≤ 6 * C_cell := by
    intro sh k_dir
    let B_u : Set (ℝ × ℝ) := ⋃ qp ∈ boxesOf k_dir, BoxBad2D sh k_dir qp
    have hBu_vol : volume B_u ≤ ENNReal.ofReal (C_cell * (6 * H_w + 6)) := by
      calc volume B_u
          ≤ ∑ qp ∈ boxesOf k_dir, volume (BoxBad2D sh k_dir qp) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _qp ∈ boxesOf k_dir, ENNReal.ofReal (C_cell * ℓ ^ 2) :=
            Finset.sum_le_sum (fun qp _ => (hBoxBad_props sh k_dir qp).2)
        _ = ENNReal.ofReal (C_cell * (((boxesOf k_dir).card : ℝ) * ℓ ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (C_cell * (6 * H_w + 6)) :=
            ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hboxes_spec k_dir).2 hC_cell_nn)
    have hBu_fin : volume B_u < ⊤ := lt_of_le_of_lt hBu_vol ENNReal.ofReal_lt_top
    have hBu_real : (volume B_u).toReal ≤ C_cell * (6 * H_w + 6) := by
      calc (volume B_u).toReal ≤ (ENNReal.ofReal (C_cell * (6 * H_w + 6))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hBu_vol
        _ = C_cell * (6 * H_w + 6) := ENNReal.toReal_ofReal (by positivity)
    have hprob := S.prob_goodOrb_coord_le a sh (hPiece_meas sh k_dir) Set.inter_subset_left
      hBu_fin (fun z hz => hz.2)
    have hfac6 : (h_mult k / (2 * C)) * (6 * H_w + 6) ≤ 6 := by
      have hh_pos := S.hh_pos
      have hC_pos := S.hC_pos
      have hch := S.hh_small_chart
      dsimp only [H_w]
      have h1 : h_mult k * (6 * (C / h_mult k + M₀) + 6) =
          6 * C + 6 * (h_mult k * (M₀ + 1)) := by
        field_simp [hh_pos.ne']; ring
      rw [div_mul_eq_mul_div, h1, div_le_iff₀ (by positivity : 0 < 2 * C)]
      nlinarith [S.hM₀_nn, hh_pos]
    calc ((F.sec k).prob (RemovedPiece sh k_dir)).toReal
        ≤ (h_mult k / (2 * C)) * (volume B_u).toReal := hprob
      _ ≤ (h_mult k / (2 * C)) * (C_cell * (6 * H_w + 6)) :=
          mul_le_mul_of_nonneg_left hBu_real (by have := S.hh_pos; have := S.hC_pos; positivity)
      _ = ((h_mult k / (2 * C)) * (6 * H_w + 6)) * C_cell := by ring
      _ ≤ 6 * C_cell := mul_le_mul_of_nonneg_right hfac6 hC_cell_nn
  let Removed : Set Torus := ⋃ sh : Bool, ⋃ k_dir : Fin K_dirs, RemovedPiece sh k_dir
  have hRem_meas : MeasurableSet Removed :=
    MeasurableSet.iUnion (fun sh => MeasurableSet.iUnion (fun k_dir => hPiece_meas sh k_dir))
  have hRem_sub : Removed ⊆ F.goodCarrier k :=
    Set.iUnion_subset (fun _ => Set.iUnion_subset (fun _ => Set.inter_subset_left))
  have hRem_prob : ((F.sec k).prob Removed).toReal ≤
      7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹ := by
    have hlt_top_carr : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by
      unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
    have hprob_fin : ∀ X : Set Torus, (F.sec k).prob X ≠ ⊤ := by
      intro X
      dsimp only [ReturnSection.prob]
      rw [Measure.smul_apply, smul_eq_mul]
      have hrest_le : (SmallParameterStandardMap.area.restrict (F.sec k).carrier) X ≤
          SmallParameterStandardMap.area (F.sec k).carrier := by
        calc (SmallParameterStandardMap.area.restrict (F.sec k).carrier) X
            ≤ (SmallParameterStandardMap.area.restrict (F.sec k).carrier) Set.univ :=
              measure_mono (Set.subset_univ X)
          _ = SmallParameterStandardMap.area (F.sec k).carrier := Measure.restrict_apply_univ _
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (F.sec k).area_pos.ne')
        (lt_of_le_of_lt hrest_le hlt_top_carr).ne
    have hsum_enn : (F.sec k).prob Removed ≤
        ∑ sh : Bool, ∑ k_dir : Fin K_dirs, (F.sec k).prob (RemovedPiece sh k_dir) :=
      (measure_iUnion_fintype_le (F.sec k).prob _).trans
        (Finset.sum_le_sum (fun sh _ => measure_iUnion_fintype_le (F.sec k).prob _))
    have hfin_sum : (∑ sh : Bool, ∑ k_dir : Fin K_dirs,
        (F.sec k).prob (RemovedPiece sh k_dir)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun sh _ => ENNReal.sum_ne_top.mpr (fun k_dir _ => hprob_fin _))
    have htoReal_le : ((F.sec k).prob Removed).toReal ≤ 2 * (K_dirs : ℝ) * (6 * C_cell) := by
      calc ((F.sec k).prob Removed).toReal
          ≤ (∑ sh : Bool, ∑ k_dir : Fin K_dirs,
              (F.sec k).prob (RemovedPiece sh k_dir)).toReal :=
            ENNReal.toReal_mono hfin_sum hsum_enn
        _ = ∑ sh : Bool, ∑ k_dir : Fin K_dirs,
              ((F.sec k).prob (RemovedPiece sh k_dir)).toReal := by
            rw [ENNReal.toReal_sum (fun sh _ =>
              ENNReal.sum_ne_top.mpr (fun k_dir _ => hprob_fin _))]
            exact Finset.sum_congr rfl (fun sh _ =>
              ENNReal.toReal_sum (fun k_dir _ => hprob_fin _))
        _ ≤ ∑ _sh : Bool, ∑ _k_dir : Fin K_dirs, (6 * C_cell) :=
            Finset.sum_le_sum (fun sh _ =>
              Finset.sum_le_sum (fun k_dir _ => hPiece_prob sh k_dir))
        _ = 2 * (K_dirs : ℝ) * (6 * C_cell) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    refine htoReal_le.trans ?_
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hD_r : (D : ℝ) ≤ 2 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 := by exact_mod_cast hD_le
    have hKd_le : (K_dirs : ℝ) ≤ 10 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
      have h1 : (K_dirs : ℝ) ≤ 5 * (D : ℝ) := by
        dsimp only [K_dirs]; push_cast; linarith [show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD_ge1]
      linarith
    have hnum_le : 192 * (K_dirs : ℝ) * ((N + 1 : ℕ) : ℝ) * (D : ℝ) ≤
        7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 5 := by
      have hprod1 : (K_dirs : ℝ) * ((N + 1 : ℕ) : ℝ) ≤
          20 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 3 := by
        calc (K_dirs : ℝ) * ((N + 1 : ℕ) : ℝ)
            ≤ (10 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2) * (2 * (N : ℝ)) :=
              mul_le_mul hKd_le hN1_le (by positivity) (by positivity)
          _ = 20 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 3 := by ring
      calc 192 * (K_dirs : ℝ) * ((N + 1 : ℕ) : ℝ) * (D : ℝ)
          = 192 * ((K_dirs : ℝ) * ((N + 1 : ℕ) : ℝ)) * (D : ℝ) := by ring
        _ ≤ 192 * (20 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 3) *
              (2 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hprod1 (by norm_num)
            · exact hD_r
            · positivity
            · positivity
        _ = 7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 5 := by ring
    dsimp only [C_cell, F_exp]
    calc 2 * (K_dirs : ℝ) * (6 * (16 * ((N + 1 : ℕ) : ℝ) * (D : ℝ) / (N : ℝ) ^ (Q_nat + 6)))
        = (192 * (K_dirs : ℝ) * ((N + 1 : ℕ) : ℝ) * (D : ℝ)) / (N : ℝ) ^ (Q_nat + 6) := by ring
      _ ≤ (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 5) / (N : ℝ) ^ (Q_nat + 6) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹ * (N : ℝ)⁻¹ := by
          have hpow_split : (N : ℝ) ^ (Q_nat + 6) = (N : ℝ) ^ Q_nat * (N : ℝ) ^ 5 * (N : ℝ) := by
            rw [show Q_nat + 6 = (Q_nat + 5) + 1 from rfl, pow_succ, pow_add]
          rw [hpow_split]
          have hN5_ne : (N : ℝ) ^ 5 ≠ 0 := (pow_pos hN_pos _).ne'
          have hNQ_ne : (N : ℝ) ^ Q_nat ≠ 0 := (pow_pos hN_pos _).ne'
          field_simp [hN5_ne, hNQ_ne, hN_pos.ne']
      _ ≤ 7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact inv_le_one_of_one_le₀ (by linarith)
      _ = 7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹ := mul_one _
  refine ⟨Removed, hRem_meas, hRem_sub, hRem_prob, ?_⟩
  intro z hz_adm hz_not_rem
  have hv_z : S.HasValidContinuation z a L R_idx R_rad := hAdm_valid z hz_adm
  have hz_good : z ∈ F.goodCarrier k := hv_z.1
  have hz_props := (S.validContinuation_props hv_z).1
  have hz_ebnd : ∀ i ∈ I_seg, ∀ ζ ∈ cBall R_rad, ∀ p q : Fin 2,
      ‖S.orbitDPhi z a i ζ p q‖ ≤ M_big := by
    intro i hi ζ hζ p q
    exact (S.orbitDPhi_entry_le_pow hv_z hB2 (hAdm_step z hz_adm) i hi ζ hζ p q).trans
      (pow_le_pow_right₀ (by linarith) hseg_len)
  have hT_ge1 : ∀ i : ℤ,
      1 ≤ eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) := by
    intro i
    apply one_le_eucOpNorm_of_det_abs_ge_one
    rw [transferMat_det_eq_one (fun t => (S.good_germs _ (S.orb_mem hz_good t)).2.2.2.2.1),
      abs_one]
  have hdir_all : ∀ i ∈ I_seg, ∀ p q : Fin 2, ∀ k_dir : Fin K_dirs,
      ∀ t ∈ closedBall (0 : ℂ) ρ,
        ‖S.orbitDPhi z a i (t • u_of k_dir) p q‖ ≤
          3 * eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) := by
    intro i hi p q k_dir t ht
    let za := goodOrb F k z a
    have hza_good : za ∈ F.goodCarrier k := S.orb_mem hz_good a
    let sh : Bool := (F.sec k).sheet za
    obtain ⟨qp, hqp_in, hts_z_box⟩ :=
      (hboxes_spec k_dir).1 (F.phaseLift k za, (F.sec k).energy za)
        (F.phaseLift_mem k za) (S.emb_good za hza_good).1
    have hz_not_piece : z ∉ RemovedPiece sh k_dir := fun hmem =>
      hz_not_rem (Set.mem_iUnion.mpr ⟨sh, Set.mem_iUnion.mpr ⟨k_dir, hmem⟩⟩)
    have hxy_not_bad : (F.phaseLift k za, (F.sec k).energy za) ∉ BoxBad2D sh k_dir qp := by
      intro hbad
      apply hz_not_piece
      exact ⟨hz_good, rfl, Set.mem_iUnion₂.mpr ⟨qp, hqp_in, hbad⟩⟩
    exact S.notMem_cellBad2D_dir_bound hR_pos hρ_le_d4 Adm hAdm_valid hz_adm rfl
      hts_z_box hxy_not_bad i hi p q t ht
  have hR_next_eq : R_next = ρ / 1000 := by
    dsimp only [R_next, ρ]; ring
  have hder_var : ∀ i ∈ I_seg, ∀ ζ : ℂ × ℂ, cNorm ζ ≤ R_next → ∀ p q : Fin 2,
      let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
      ‖S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ)‖ ≤ (1 / 25 : ℝ) * eucOpNorm T_ai := by
    intro i hi ζ hζ p q T_ai
    have h0_mat : S.orbitDPhi z a i (0, 0) p q = (T_ai p q : ℂ) := by
      rw [(hz_props i hi).2.2.2.2.2]; rfl
    rw [← h0_mat]
    rw [hR_next_eq] at hζ
    exact dft_isotropic_variation_bound hρ_pos hρ_le_R hM_nn (hT_ge1 i) hD_ge1 htail900
      ((hz_props i hi).2.2.1 p q) (fun u hu => hz_ebnd i hi u hu p q)
      (fun k_dir t ht => hdir_all i hi p q k_dir t ht) ζ hζ
  refine ⟨hder_var, fun i hi ζ hζ => ?_⟩
  let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
  have hR_next_pos : 0 < R_next := by dsimp only [R_next]; positivity
  have hR_next_le : R_next ≤ R_rad := by
    rw [hR_next_eq]
    exact (div_le_self hρ_pos.le (by norm_num)).trans hρ_le_R
  have hT_nn : 0 ≤ eucOpNorm T_ai := le_trans zero_le_one (hT_ge1 i)
  refine cNorm_le_of_fderiv_cNorm_le hR_next_pos (by positivity)
    ((hz_props i hi).2.1.mono (cBall_mono hR_next_pos.le hR_next_le))
    (hz_props i hi).1 ?_ ζ hζ
  intro u hu w
  have hu_le : cNorm u ≤ R_next := ((mem_cBall_iff hR_next_pos).mp hu).le
  have happ : fderiv ℂ (S.orbitPhi z a i) u w = cMatApp (S.orbitDPhi z a i u) w :=
    (hz_props i hi).2.2.2.2.1 u (cBall_mono hR_next_pos.le hR_next_le hu) w
  let E_mat : Matrix (Fin 2) (Fin 2) ℂ := S.orbitDPhi z a i u - T_ai.map Complex.ofReal
  have hsplit_app : cMatApp (S.orbitDPhi z a i u) w =
      matAppComplex T_ai w + cMatApp E_mat w := by
    dsimp only [cMatApp, matAppComplex, E_mat, Matrix.sub_apply, Matrix.map_apply]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hE_cN : cNorm (cMatApp E_mat w) ≤ (2 / 25 : ℝ) * eucOpNorm T_ai * cNorm w := by
    have h1 := cNorm_cMatApp_le (A := E_mat) (K := (1 / 25 : ℝ) * eucOpNorm T_ai)
      (by positivity) (fun p q => hder_var i hi u hu_le p q) w
    linarith
  have hT_cN : cNorm (matAppComplex T_ai w) ≤ eucOpNorm T_ai * cNorm w :=
    cNorm_matAppComplex_le T_ai w
  rw [happ, hsplit_app]
  calc cNorm (matAppComplex T_ai w + cMatApp E_mat w)
      ≤ cNorm (matAppComplex T_ai w) + cNorm (cMatApp E_mat w) := cNorm_triangle _ _
    _ ≤ eucOpNorm T_ai * cNorm w + (2 / 25 : ℝ) * eucOpNorm T_ai * cNorm w :=
        add_le_add hT_cN hE_cN
    _ ≤ 2 * eucOpNorm T_ai * cNorm w := by nlinarith [cNorm_nonneg w, hT_nn]

end OneStageReduction

end SmallParameterStandardMap.Excursions
