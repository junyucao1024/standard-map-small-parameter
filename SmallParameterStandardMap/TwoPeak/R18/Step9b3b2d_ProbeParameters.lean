module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2c2a_SliceStripAndQProbe
public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2c2b_HigherProbe

@[expose] public section

/-!
# R18. Separation of the physical probe parameters

We keep an additional real coordinate for each tiny probe. Multiplication by the
exponential of its chosen exponent times the remaining depth places it on the
same bounded scale as the ordinary probes. A nonzero limit of this coordinate
gives both sides of the desired exponential estimate.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxRecDepth 4000
set_option maxHeartbeats 1400000


variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)

namespace AsymptoticMainArraySeq

/-- The lift on the retained subsequence. -/
abbrev stageLift (n : ℕ) := L.SL (S.sub' (A.sub₀ n))

/-- Rounding coefficient of the stage. -/
abbrev stageBeta (n : ℕ) := A.β_seq (A.sub₀ n)

/-- Shared lower edge of the smaller peak bin, read at the origin of the array. -/
def stageEdge {n : ℕ} (ω : StageOmega n) : ℝ :=
  (r15TagOf (A.stageLift n) (A.stageBeta n) (ω.1.2.2 0 0)).bHat ω.1.1

lemma measurable_stageEdge (n : ℕ) : Measurable (A.stageEdge (n := n)) := by
  have hθ : Measurable fun ω : StageOmega n =>
      r15TagOf (A.stageLift n) (A.stageBeta n) (ω.1.2.2 0 0) :=
    (measurable_r15TagOf _ _).comp (show Measurable fun ω : StageOmega n => ω.1.2.2 0 0 by fun_prop)
  unfold stageEdge R15Tag.bHat
  exact ((show Measurable fun θ : R15Tag => (θ.b_bin : ℝ) from measurable_from_top).comp hθ).div
    (measurable_fst.comp measurable_fst)

/-- Rescaled probe at the interior exponent of a tiny band. -/
def stageTinyScaled {n : ℕ} (r c : Fin (n + 2)) (l : Fin 216) (ω : StageOmega n) : ℝ :=
  Real.exp (tinyBandP1 l * (A.stageEdge ω - ω.1.2.1)) *
    stageTinyParam (A.stageLift n) (A.stageBeta n) r c l ω

lemma measurable_stageTinyScaled {n : ℕ} (r c : Fin (n + 2)) (l : Fin 216) :
    Measurable (A.stageTinyScaled r c l) :=
  (Real.measurable_exp.comp (measurable_const.mul ((A.measurable_stageEdge n).sub
    (measurable_fst.comp (measurable_snd.comp measurable_fst))))).mul
    (measurable_stageTinyParam _ _ r c l)

lemma band_tag_of_tile {n : ℕ} {idx : R15BandTileIdx} {x : LiftState Torus}
    (hx : x ∈ r15BandTileSlice (A.stageLift n) (A.stageBeta n) (A.valSel n) (A.J n) idx) :
    r15BandOf (A.stageLift n) x = idx.1 ∧ r15TagOf (A.stageLift n) (A.stageBeta n) x = idx.2.1 := by
  refine ⟨?_, hx.1.2⟩
  have hs : x ∈ A.valSel n := hx.1.1.1
  have hb1 : 1 ≤ (valleySmallerRise ((A.stageLift n).H x) x.2.2).toReal := by
    have h1 := ENNReal.toReal_strict_mono hs.1.2.2.1.ne
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left _ 100)) hs.1.2.1)
    rw [ENNReal.toReal_ofReal (by linarith [A.hD1 n])] at h1
    exact le_trans (A.hD1 n) h1.le
  exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1))
    ((dyadicBand_spec hb1).2.2.2.symm.trans hx.1.1.2.1)

include hℓ_nn hℓ_lt

/-- The rescaled tiny parameters have bounded size and their small values are detected
by a strip in the rescaled dyadic coordinates. -/
theorem stageLaw_ae_tiny_scaled (n : ℕ) :
    let SL := A.stageLift n
    let β := A.stageBeta n
    ∀ᵐ ω ∂A.stageLaw hℓ_nn hℓ_lt n, ∀ (r c : Fin (n + 2)) (l : Fin 216),
      let x := ω.1.2.2 r c
      let θ := r15TagOf SL β x
      let m := r15DepthTiny1 l (r15BandOf SL x) (r15JOf SL x) θ ω.1.2.1
      |A.stageTinyScaled r c l ω| ≤ 2 ∧
      ∀ η : ℝ, |A.stageTinyScaled r c l ω| ≤ η →
        |dyadicFloorRescale m (r15YCoordP SL θ x) -
          dyadicFloorRescale m (r15YCoordP SL θ (ω.2.2.2 (r,c,l)))| ≤ 4 * η := by
  intro SL β
  filter_upwards [A.stageLaw_ae_probe_geometry hℓ_nn hℓ_lt n] with ω hω
  obtain ⟨idx, hi, hD, htrim, hmem, hgeom⟩ := hω
  intro r c l x θ m
  let D : ℝ := 2 ^ idx.1
  let t := ω.1.2.1
  let H := SL.H x (valleyPDate (SL.H x) x.2.2)
  let B := θ.BHatP D (r15JOf SL x)
  have hD128 : 128 ≤ D := (A.hI_spec n idx hi).2.2.1
  have hDp : 0 < D := by positivity
  have hbθ := A.band_tag_of_tile (hmem r c)
  have hθ : θ = idx.2.1 := hbθ.2
  have he : A.stageEdge ω = θ.bHat D := by
    unfold stageEdge
    rw [hD, (A.band_tag_of_tile (hmem 0 0)).2, hθ]
  have hm : m = r15DepthTiny1 l idx.1 (r15JOf SL x) idx.2.1 t := by
    unfold m; rw [show r15BandOf SL x = idx.1 from hbθ.1, hθ]
  have hB : B ≤ H ∧ H < B + 1 / D := by
    unfold B; rw [hθ]
    exact ⟨(hgeom r c).1.1, (hgeom r c).1.2.1⟩
  have ht : D / 32 < t := by linarith only [htrim.1]
  have hepos : 0 < θ.bHat D - t := by rw [hθ]; linarith only [htrim.2, hDp]
  let ext := tinyBandP1 l * (θ.bHat D - t)
  have hext : 0 < ext :=
    mul_pos (lt_trans (by norm_num : (0 : ℝ) < 1) ((tinyBand_params_spec l).1.trans
      (tinyBand_params_spec l).2.1)) hepos
  have hH : 0 ≤ H := by
    have hs : x ∈ A.valSel n := (hmem r c).1.1.1
    exact (valley_H_Q_eq_and_nonneg_H_P SL hs.1.1 (lt_of_le_of_lt bot_le hs.1.2.1) hs.1.2.2.1).2
  have hHX : 0 ≤ B + (t + ext) := by
    have h1 : 1 / D ≤ 1 := div_le_one_of_le₀ (by linarith only [hD128]) hDp.le
    linarith only [hB.2, h1, hext, hH, ht, hD128]
  let d := det2 (x.2.1 (valleyPDate (SL.H x) x.2.2)) (unitSectorAxis θ.s_P)
  have hd : 1 / Real.sqrt 2 ≤ d ∧ d ≤ 1 := by
    unfold d; rw [hθ]
    exact ⟨(hgeom r c).1.2.2.2.2.1, (hgeom r c).1.2.2.2.2.2.1⟩
  have hfloor : dyadicFloor m (r15YCoordP SL θ (ω.2.2.2 (r,c,l))) =
      dyadicFloor m (r15YCoordP SL θ x) := by
    rw [hm, hθ]
    exact ((hgeom r c).2.2.2 l).2.2.2.2.2.2.2.2.2.2
  have hdepth : m = Nat.ceil ((B + (t + ext)) / Real.log 2) := by
    rw [hm]; unfold B ext; rw [hθ]; unfold r15DepthTiny1
    rw [add_assoc]
  have hpar : A.stageTinyScaled r c l ω =
      d * Real.exp (H + (t + ext)) * (r15YCoordP SL θ (ω.2.2.2 (r,c,l)) - r15YCoordP SL θ x) := by
    unfold stageTinyScaled
    rw [he]
    change Real.exp ext * (d * Real.exp (H + t) * _) = _
    rw [← add_assoc, Real.exp_add (H + t)]; ring
  have hbd := xProbe_param_bounds_and_rescale (by linarith only [hD128] : 100 ≤ D)
    hd.1 hd.2 hB.1 hB.2 hHX hdepth hfloor
  rw [hpar, abs_sub_comm]
  exact hbd

/-- The ordinary probes have uniformly bounded physical parameters. -/
theorem stageLaw_ae_bounded_probes (n : ℕ) :
    let SL := A.stageLift n
    let β := A.stageBeta n
    ∀ᵐ ω ∂A.stageLaw hℓ_nn hℓ_lt n,
      ∀ r c u : Fin (n + 2), |stageProbeParamP_X SL β r c u ω| ≤ 2 ∧
        |stageProbeParamQ_X SL β r c u ω| ≤ 2 := by
  intro SL β
  filter_upwards [A.stageLaw_ae_probe_geometry hℓ_nn hℓ_lt n] with ω hω
  obtain ⟨_, _, _, _, _, hgeom⟩ := hω
  intro r c u
  have h := ((hgeom r c).2.1 u).2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨h.1, h.2.1⟩

/-- Separation of both signed lists, including the fixed zero parameter. -/
theorem stageLaw_X_separated {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop,
      let SL := A.stageLift n
      let β := A.stageBeta n
      let Λ := A.stageLaw hℓ_nn hℓ_lt n
      ∀ r c u : Fin (n + 2),
        (Λ {ω | |stageProbeParamP_X SL β r c u ω| ≤ η}).toReal ≤ 12 * η ∧
        (Λ {ω | |stageProbeParamQ_X SL β r c u ω| ≤ η}).toReal ≤ 12 * η ∧
        ∀ v : Fin (n + 2), u ≠ v →
          (Λ {ω | |stageProbeParamP_X SL β r c u ω - stageProbeParamP_X SL β r c v ω| ≤ η}).toReal ≤
            12 * η ∧
          (Λ {ω | |stageProbeParamQ_X SL β r c u ω - stageProbeParamQ_X SL β r c v ω| ≤ η}).toReal ≤
            12 * η := by
  filter_upwards [eventually_atTop.mpr (stageLaw_X_probe_P_pair_strip_le hℓ_nn hℓ_lt A hη),
    eventually_atTop.mpr (stageLaw_X_probe_Q_pair_strip_le hℓ_nn hℓ_lt A hη)] with n hP hQ
  intro SL β Λ r c u
  have _ : IsProbabilityMeasure Λ := (A.stageLaw_basic_props hℓ_nn hℓ_lt n).1
  have hgeom := A.stageLaw_ae_probe_geometry hℓ_nn hℓ_lt n
  refine ⟨?_, ?_, fun v hne => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (hP r c u.succ 0 (Fin.succ_ne_zero u))
    refine ENNReal.toReal_mono (measure_ne_top Λ _) (measure_mono_ae ?_)
    filter_upwards [hgeom] with ω hg
    obtain ⟨idx, _, _, _, hmem, hg⟩ := hg
    obtain ⟨hb, ht⟩ := A.band_tag_of_tile (hmem r c)
    intro h
    dsimp only [mem_ofPred_eq, Fin.cons_succ, Fin.cons_zero]
    rw [hb, ht]
    exact (((hg r c).2.1 u).2.2.2.2.2.2.2.2.2.2.2.2.2.2).1 η h
  · refine le_trans ?_ (hQ r c u.succ 0 (Fin.succ_ne_zero u))
    refine ENNReal.toReal_mono (measure_ne_top Λ _) (measure_mono_ae ?_)
    filter_upwards [hgeom] with ω hg
    obtain ⟨idx, _, _, _, hmem, hg⟩ := hg
    obtain ⟨hb, ht⟩ := A.band_tag_of_tile (hmem r c)
    intro h
    dsimp only [mem_ofPred_eq, Fin.cons_succ, Fin.cons_zero]
    rw [hb, ht]
    exact (((hg r c).2.1 u).2.2.2.2.2.2.2.2.2.2.2.2.2.2).2 η h
  · refine le_trans ?_ (hP r c u.succ v.succ (Fin.succ_injective _ |>.ne hne))
    refine ENNReal.toReal_mono (measure_ne_top Λ _) (measure_mono_ae ?_)
    filter_upwards [hgeom] with ω hg
    obtain ⟨idx, _, _, _, hmem, hg⟩ := hg
    obtain ⟨hb, ht⟩ := A.band_tag_of_tile (hmem r c)
    intro h
    dsimp only [mem_ofPred_eq, Fin.cons_succ]
    rw [hb, ht]
    exact ((hg r c).2.2.1 u v η).1 h
  · refine le_trans ?_ (hQ r c u.succ v.succ (Fin.succ_injective _ |>.ne hne))
    refine ENNReal.toReal_mono (measure_ne_top Λ _) (measure_mono_ae ?_)
    filter_upwards [hgeom] with ω hg
    obtain ⟨idx, _, _, _, hmem, hg⟩ := hg
    obtain ⟨hb, ht⟩ := A.band_tag_of_tile (hmem r c)
    intro h
    dsimp only [mem_ofPred_eq, Fin.cons_succ]
    rw [hb, ht]
    exact ((hg r c).2.2.1 u v η).2 h

/-- Small-ball bound for the tiny probe after changing its scale. -/
theorem stageLaw_tiny_separated (l : Fin 216) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ r c : Fin (n + 2),
      ((A.stageLaw hℓ_nn hℓ_lt n) {ω | |A.stageTinyScaled r c l ω| ≤ η}).toReal ≤ 12 * η := by
  filter_upwards [eventually_atTop.mpr (stageLaw_tiny_pair_strip_le hℓ_nn hℓ_lt A l hη)]
    with n h
  have _ := (A.stageLaw_basic_props hℓ_nn hℓ_lt n).1
  intro r c
  refine le_trans ?_ (h r c)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [A.stageLaw_ae_tiny_scaled hℓ_nn hℓ_lt n] with ω hω
  exact (hω r c l).2 η

end AsymptoticMainArraySeq

/-- A probability bound on events that eventually contain a given limiting event.
The ambient probability spaces may vary and the events need not be measurable. -/
lemma measure_le_of_ae_eventually_mem
    {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {E : Set Ω}
    {U : ℕ → Set Ω} {δ : ℝ≥0∞}
    (hmem : ∀ᵐ ω ∂π, ω ∈ E → ∀ᶠ n in atTop, ω ∈ U n)
    (hbd : ∀ᶠ n in atTop, π (U n) ≤ δ) : π E ≤ δ := by
  let G : ℕ → Set Ω := fun n => {ω | ∀ m ≥ n, ω ∈ U m}
  have hG : Monotone G := fun i j hij _ hi m hm => hi m (hij.trans hm)
  have hsub : E ≤ᵐ[π] ⋃ n, G n := by
    filter_upwards [hmem] with ω h hω
    exact mem_iUnion.mpr (eventually_atTop.mp (h hω))
  refine (measure_mono_ae hsub).trans ?_
  rw [hG.measure_iUnion]
  refine iSup_le fun n => ?_
  obtain ⟨m, hnm, hm⟩ := ((eventually_ge_atTop n).and hbd).exists
  exact (measure_mono (show G n ⊆ U m from fun _ h => h m hnm)).trans hm

/-- A limiting parameter is nonzero if its approximants obey the strip estimates. -/
theorem ae_ne_zero_of_stage_strip
    {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsFiniteMeasure π]
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (μ n)]
    {stage : ∀ n, Ω → X n} (hmp : ∀ n, MeasurePreserving (stage n) π (μ n))
    (p : ∀ n, X n → ℝ) {p₀ : Ω → ℝ}
    (hlim : ∀ᵐ ω ∂π, Tendsto (fun n => p n (stage n ω)) atTop (𝓝 (p₀ ω)))
    (hstrip : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      (μ n {w | |p n w| ≤ η}).toReal ≤ 12 * η) :
    ∀ᵐ ω ∂π, p₀ ω ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  let E : Set Ω := {ω | p₀ ω = 0}
  change π E = 0
  by_contra h0
  have hp := ENNReal.toReal_pos h0 (measure_ne_top π E)
  let η := (π E).toReal / 24
  have hη : 0 < η := by unfold η; positivity
  let U : ℕ → Set Ω := fun n => stage n ⁻¹' {w | |p n w| ≤ η}
  have hmem : ∀ᵐ ω ∂π, ω ∈ E → ∀ᶠ n in atTop, ω ∈ U n := by
    filter_upwards [hlim] with ω h hω
    rw [show p₀ ω = 0 from hω] at h
    exact (h.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < η by rwa [abs_zero]))).mono
      fun _ hn => le_of_lt hn
  have hle : π E ≤ ENNReal.ofReal (12 * η) := by
    refine measure_le_of_ae_eventually_mem hmem ?_
    filter_upwards [hstrip η hη] with n hn
    have hu := Measure.le_map_apply (μ := π) (hmp n).measurable.aemeasurable {w | |p n w| ≤ η}
    rw [(hmp n).map_eq] at hu
    exact hu.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hn)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  unfold η at this
  linarith

/-- Nonvanishing of the scaled limit places a probe inside its assigned exponent band. -/
theorem eventually_tinyBand_of_scaled_limit (l : Fin 216)
    {d τ : ℕ → ℝ} {z : ℝ} (hd : Tendsto d atTop atTop)
    (hz : z ≠ 0) (hlim : Tendsto (fun n => Real.exp (tinyBandP1 l * d n) * τ n) atTop (𝓝 z)) :
    ∀ᶠ n in atTop,
      Real.exp (-tinyBandHi l * d n) ≤ |τ n| ∧ |τ n| ≤ Real.exp (-tinyBandLo l * d n) := by
  obtain ⟨_, h₁, h₂, h₃, _⟩ := tinyBand_params_spec l
  have hlo : Tendsto (fun n => Real.exp ((tinyBandP1 l - tinyBandHi l) * d n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hd.const_mul_atTop_of_neg (by linarith))
  have hhi : Tendsto (fun n => Real.exp ((tinyBandP1 l - tinyBandLo l) * d n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hd.const_mul_atTop (sub_pos.mpr h₁))
  filter_upwards [hlo.eventually_lt hlim.abs (abs_pos.mpr hz),
    hlim.abs.eventually_lt_const (lt_add_one |z|), hhi.eventually_ge_atTop (|z| + 1)] with n h1 h2 h3
  have h4 := h2.le.trans h3
  rw [abs_mul, Real.abs_exp, sub_mul, sub_eq_add_neg, ← neg_mul, Real.exp_add] at h1 h4
  exact ⟨le_of_lt ((mul_lt_mul_iff_right₀ (Real.exp_pos _)).mp h1),
    (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp h4⟩

/-- The ordered exponent bands give both the uniform tiny interval and successive
ratio divergence, allowing finitely many initial indices outside the bands. -/
theorem tiny_interval_and_divergence {d : ℕ → ℝ} {τ : ℕ → Fin 216 → ℝ}
    (hd : Tendsto d atTop atTop)
    (h : ∀ l : Fin 216, ∀ᶠ n in atTop,
      Real.exp (-tinyBandHi l * d n) ≤ |τ n l| ∧ |τ n l| ≤ Real.exp (-tinyBandLo l * d n)) :
    (∀ᶠ n in atTop, ∀ l : Fin 216,
      Real.exp (-1.8 * d n) ≤ |τ n l| ∧ |τ n l| ≤ Real.exp (-1.6 * d n)) ∧
    (∀ l : Fin 215, Tendsto (fun n =>
      |τ n ⟨l.val, Nat.lt_trans l.isLt (by omega)⟩| /
        |τ n ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩|) atTop atTop) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hd.eventually_ge_atTop 0).and
    (eventually_all.mpr h))
  obtain ⟨hb, hdiv⟩ := tiny_probe_bands_and_ratio_divergence.2.2.2
    (fun n => d (n + N)) (fun n => τ (n + N)) (hd.comp (tendsto_add_atTop_nat N))
    (fun n => (hN _ (Nat.le_add_left N n)).1) (fun n => (hN _ (Nat.le_add_left N n)).2)
  constructor
  · filter_upwards [eventually_ge_atTop N] with m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    intro l
    convert hb n l using 5 <;> norm_num
  · intro l
    exact (tendsto_add_atTop_iff_nat N).mp (hdiv l)

/-- Use the origin of the stage as a default for entries outside the current square. -/
def stageIndex (n i : ℕ) : Fin (n + 2) := if h : i < n + 2 then ⟨i,h⟩ else 0

@[simp] lemma stageIndex_zero (n : ℕ) : stageIndex n 0 = 0 := by
  simp [stageIndex]

lemma stageIndex_val {n i : ℕ} (h : i < n + 2) : (stageIndex n i).val = i := by
  simp [stageIndex, h]

lemma stageIndex_ne {n i j : ℕ} (hi : i < n + 2) (hj : j < n + 2) (hne : i ≠ j) :
    stageIndex n i ≠ stageIndex n j := by
  intro h
  apply hne
  exact (stageIndex_val hi).symm.trans ((congrArg Fin.val h).trans (stageIndex_val hj))

/-- The four kinds of path in a cell of an array. -/
inductive StageSample where
  | main
  | xp (u : ℕ)
  | xq (u : ℕ)
  | tiny (l : Fin 216)
  deriving Countable

/-- The whole path and shared offset at a fixed index, padded outside the stage. -/
def sampleAt {n : ℕ} (r c : ℕ) (s : StageSample) (ω : StageOmega n) : LiftState Torus × ℝ :=
  let i := stageIndex n r
  let j := stageIndex n c
  (match s with
  | .main => ω.1.2.2 i j
  | .xp u => ω.2.1 (i,j) (stageIndex n u)
  | .xq u => ω.2.2.1 (i,j) (stageIndex n u)
  | .tiny l => ω.2.2.2 (i,j,l), ω.1.2.1)

lemma measurable_sampleAt (n r c : ℕ) (s : StageSample) :
    Measurable (sampleAt (n := n) r c s) := by
  cases s <;> unfold sampleAt <;> fun_prop

include hℓ_nn hℓ_lt in
theorem AsymptoticMainArraySeq.stageLaw_sampleAt (n r c : ℕ) (s : StageSample) :
    MeasurePreserving (sampleAt r c s) (A.stageLaw hℓ_nn hℓ_lt n) (A.trimLaw n) := by
  have h := A.stageLaw_basic_props hℓ_nn hℓ_lt n
  let i := stageIndex n r
  let j := stageIndex n c
  refine ⟨measurable_sampleAt n r c s, ?_⟩
  cases s with
  | main =>
    let f : MainOmega n → LiftState Torus × ℝ := fun m => (m.2.2 i j, m.2.1)
    have hm : Measurable f := by unfold f; fun_prop
    change (A.stageLaw hℓ_nn hℓ_lt n).map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hm measurable_fst, h.2.1]
    exact (A.mainLaw_props hℓ_nn hℓ_lt n).2.2.1 i j
  | xp u => exact (h.2.2.1 i j (stageIndex n u)).1
  | xq u => exact (h.2.2.1 i j (stageIndex n u)).2
  | tiny l => exact h.2.2.2.1 i j l

end

end SmallParameterStandardMap.TwoPeak.R18
