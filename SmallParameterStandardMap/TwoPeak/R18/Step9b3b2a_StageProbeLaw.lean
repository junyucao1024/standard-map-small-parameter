module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b1_SliceProbeTools

@[expose] public section

/-!
# `R18` Step 9b3b2a: Prelimit Stage Space `StageOmega n`, Probe Attachment & Exact Probe Geometry

Builds the stage-`n` augmented coupling `A.stageLaw n` on `StageOmega n` carrying the `(n + 2) × (n + 2)`
main array together with:
- `(n + 2)` `X`-probes at `P` per cell `(r, c)`,
- `(n + 2)` `X`-probes at `Q` per cell `(r, c)`, and
- `216` tiny `P`-probes per cell `(r, c)`,

all attached via `attachGridCopies` (`Step9b3b1`) with exact single-entry marginal `A.trimLaw n`
(hence exact `x_off` & `(99 / 100) * x_off` domination by `valleyMeas`), exact `r15_row_P_date_lock`
for all `P`-probes and `tinyP`-probes, exact `Q`-date lock for all probes, exact signed-axis
displacements, compact `X`-probe parameters in `[-2, 2]`, and the `4 * η` rescaled-coordinate
comparison ready for `Step9b3b2b`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## 1. Stage Ambient Spaces & Conditioning Maps -/

/-- Cached `MeasurableSpace (LiftState Torus)` definitionally equal to `Prod.instMeasurableSpace`,
keeping `synthInstance` term size small on multi-array product spaces like `StageOmega n`. -/
instance instMeasurableSpace_liftStateTorus : MeasurableSpace (LiftState Torus) :=
  Prod.instMeasurableSpace

/-- Stage-`n` main-array sample space `(D_band, x_off, M)`. -/
abbrev MainOmega (n : ℕ) := ℝ × ℝ × (Fin (n + 2) → Fin (n + 2) → LiftState Torus)

/-- Stage-`n` full sample space carrying the `(n + 2) × (n + 2)` main array, `(n + 2)` `X`-probes
at `P`, `(n + 2)` `X`-probes at `Q`, and `216` tiny `P`-probes for every cell `(r, c)`. -/
abbrev StageOmega (n : ℕ) :=
  MainOmega n ×
    (Fin (n + 2) × Fin (n + 2) → Fin (n + 2) → LiftState Torus) ×
    (Fin (n + 2) × Fin (n + 2) → Fin (n + 2) → LiftState Torus) ×
    (Fin (n + 2) × Fin (n + 2) × Fin 216 → LiftState Torus)

/-- Dyadic band exponent `b = ⌊log b₀ / log 2⌋₊` of a valley state. -/
def r15BandOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (x : LiftState Torus) : ℕ :=
  Nat.floor (Real.log (valleySmallerRise (SL.H x) x.2.2).toReal / Real.log 2)

/-- Higher-peak height bin `j = ⌊H(P) / (2^b / 8)⌋₊`. -/
def r15JOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (x : LiftState Torus) : ℕ :=
  Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / ((2 : ℝ) ^ (r15BandOf SL x) / 8))

lemma measurable_r15BandOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) :
    Measurable (r15BandOf SL) :=
  Nat.measurable_floor.comp ((Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (measurable_valleySmallerRise SL))).div_const _)

lemma measurable_r15JOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) :
    Measurable (r15JOf SL) := by
  have hm_HP : Measurable fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2) := by
    intro s hs
    have heq : (fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2)) ⁻¹' s =
        ⋃ t : ℤ, (fun x => valleyPDate (SL.H x) x.2.2) ⁻¹' {t} ∩ (fun x => SL.H x t) ⁻¹' s := by
      ext x; simp
    rw [heq]; exact MeasurableSet.iUnion fun t =>
      (measurable_valleyPDate SL (measurableSet_singleton t)).inter (SL.measurable_H t hs)
  have hm_den : Measurable fun x : LiftState Torus => (2 : ℝ) ^ (r15BandOf SL x) / 8 :=
    (measurable_from_top.comp (measurable_r15BandOf SL)).div_const 8
  exact Nat.measurable_floor.comp (hm_HP.div hm_den)

/-- `X`-probe dyadic depth at `P` for `(b, j, θ, t)` at offset `X = (99 / 100) * t`. -/
def r15DepthXP (b j : ℕ) (θ : R15Tag) (t : ℝ) : ℕ :=
  Nat.ceil ((θ.BHatP ((2 : ℝ) ^ b) j + (99 / 100 : ℝ) * t) / Real.log 2)

/-- `X`-probe dyadic depth at `Q` for `(b, θ, t)` at offset `X = (99 / 100) * t`. -/
def r15DepthXQ (b : ℕ) (θ : R15Tag) (t : ℝ) : ℕ :=
  Nat.ceil ((θ.bHat ((2 : ℝ) ^ b) + (99 / 100 : ℝ) * t) / Real.log 2)

/-- Lower tiny-`P`-probe dyadic depth `n₁(l)` for band `l : Fin 216`. -/
def r15DepthTiny1 (l : Fin 216) (b j : ℕ) (θ : R15Tag) (t : ℝ) : ℕ :=
  Nat.ceil ((θ.BHatP ((2 : ℝ) ^ b) j + t + tinyBandP1 l * (θ.bHat ((2 : ℝ) ^ b) - t)) / Real.log 2)

/-- Upper tiny-`P`-probe dyadic depth `n₂(l)` for band `l : Fin 216`. -/
def r15DepthTiny2 (l : Fin 216) (b j : ℕ) (θ : R15Tag) (t : ℝ) : ℕ :=
  Nat.ceil ((θ.BHatP ((2 : ℝ) ^ b) j + t + tinyBandP2 l * (θ.bHat ((2 : ℝ) ^ b) - t)) / Real.log 2)

lemma measurable_r15DepthXP (b j : ℕ) (θ : R15Tag) : Measurable (r15DepthXP b j θ) :=
  Nat.measurable_ceil.comp ((measurable_const.add (measurable_const.mul measurable_id)).div_const _)

lemma measurable_r15DepthXQ (b : ℕ) (θ : R15Tag) : Measurable (r15DepthXQ b θ) :=
  Nat.measurable_ceil.comp ((measurable_const.add (measurable_const.mul measurable_id)).div_const _)

lemma measurable_r15DepthTiny1 (l : Fin 216) (b j : ℕ) (θ : R15Tag) : Measurable (r15DepthTiny1 l b j θ) :=
  Nat.measurable_ceil.comp (((measurable_const.add measurable_id).add
    (measurable_const.mul (measurable_const.sub measurable_id))).div_const _)

/-- Signed active coordinate at `P` along sector `θ.s_P`. -/
def r15YCoordP {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) (x : LiftState Torus) : ℝ :=
  (signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))).1

/-- Transverse coordinate at `P` along sector `θ.s_P`. -/
def r15WCoordP {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) (x : LiftState Torus) : ℝ :=
  sheetTransCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))

/-- Signed active coordinate at `Q` along sector `θ.s_Q`. -/
def r15YCoordQ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) (x : LiftState Torus) : ℝ :=
  (signedAxisCoord F k_s θ.s_Q (x.1 (valleyQDate (SL.H x) x.2.2))).1

/-- Transverse coordinate at `Q` along sector `θ.s_Q`. -/
def r15WCoordQ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) (x : LiftState Torus) : ℝ :=
  sheetTransCoord F k_s θ.s_Q (x.1 (valleyQDate (SL.H x) x.2.2))

private lemma measurable_eval_orb_at {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (_SL : SectionStationaryLift h_mult b C F C₂ k_s) {τ : LiftState Torus → ℤ} (hτ : Measurable τ) :
    Measurable fun x : LiftState Torus => x.1 (τ x) := by
  intro s hs
  have heq : (fun x : LiftState Torus => x.1 (τ x)) ⁻¹' s =
      ⋃ t : ℤ, τ ⁻¹' {t} ∩ (fun x : LiftState Torus => x.1 t) ⁻¹' s := by ext x; simp
  rw [heq]; exact MeasurableSet.iUnion fun t =>
    (hτ (measurableSet_singleton t)).inter (((measurable_pi_apply t).comp measurable_fst) hs)

lemma measurable_r15YCoordP {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) : Measurable (r15YCoordP SL θ) :=
  measurable_fst.comp ((measurable_signedAxisCoord F k_s θ.s_P).comp
    (measurable_eval_orb_at SL (measurable_valleyPDate SL)))

lemma measurable_r15WCoordP {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) : Measurable (r15WCoordP SL θ) :=
  (measurable_sheetTransCoord F k_s θ.s_P).comp (measurable_eval_orb_at SL (measurable_valleyPDate SL))

lemma measurable_r15YCoordQ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) : Measurable (r15YCoordQ SL θ) :=
  measurable_fst.comp ((measurable_signedAxisCoord F k_s θ.s_Q).comp
    (measurable_eval_orb_at SL (measurable_valleyQDate SL)))

lemma measurable_r15WCoordQ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) : Measurable (r15WCoordQ SL θ) :=
  (measurable_sheetTransCoord F k_s θ.s_Q).comp (measurable_eval_orb_at SL (measurable_valleyQDate SL))

/-- Conditioning map for `X`-probes at `P`. -/
def r15PhiXP {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) (q : LiftState Torus × ℝ) :
    (ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ :=
  let b := r15BandOf SL q.1
  let j := r15JOf SL q.1
  let θ := r15TagOf SL β q.1
  ((b, j, θ), q.2, r15WCoordP SL θ q.1, dyadicFloor (r15DepthXP b j θ q.2) (r15YCoordP SL θ q.1))

/-- Conditioning map for `X`-probes at `Q`. -/
def r15PhiXQ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) (q : LiftState Torus × ℝ) :
    (ℕ × R15Tag) × ℝ × ℝ × ℤ :=
  let b := r15BandOf SL q.1
  let θ := r15TagOf SL β q.1
  ((b, θ), q.2, r15WCoordQ SL θ q.1, dyadicFloor (r15DepthXQ b θ q.2) (r15YCoordQ SL θ q.1))

/-- Conditioning map for tiny `P`-probe `l : Fin 216`. -/
def r15PhiTiny {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) (l : Fin 216) (q : LiftState Torus × ℝ) :
    (ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ :=
  let b := r15BandOf SL q.1
  let j := r15JOf SL q.1
  let θ := r15TagOf SL β q.1
  ((b, j, θ), q.2, r15WCoordP SL θ q.1, dyadicFloor (r15DepthTiny1 l b j θ q.2) (r15YCoordP SL θ q.1))

private lemma measurable_indexed_phi {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (idxOf : LiftState Torus → α) (hidx : Measurable idxOf)
    (w_of y_of : α → LiftState Torus → ℝ) (hw : ∀ a, Measurable (w_of a)) (hy : ∀ a, Measurable (y_of a))
    (n_of : α → ℝ → ℕ) (hn : ∀ a, Measurable (n_of a)) :
    Measurable fun q : LiftState Torus × ℝ =>
      (idxOf q.1, q.2, w_of (idxOf q.1) q.1, dyadicFloor (n_of (idxOf q.1) q.2) (y_of (idxOf q.1) q.1)) := by
  have hm_w : Measurable fun q : LiftState Torus × ℝ => w_of (idxOf q.1) q.1 := by
    intro s hs
    have heq : (fun q : LiftState Torus × ℝ => w_of (idxOf q.1) q.1) ⁻¹' s =
        ⋃ a : α, (idxOf ∘ Prod.fst) ⁻¹' {a} ∩ (fun q : LiftState Torus × ℝ => w_of a q.1) ⁻¹' s := by ext q; simp
    rw [heq]; exact MeasurableSet.iUnion fun a =>
      ((hidx.comp measurable_fst) (measurableSet_singleton a)).inter (((hw a).comp measurable_fst) hs)
  have hm_c : Measurable fun q : LiftState Torus × ℝ => dyadicFloor (n_of (idxOf q.1) q.2) (y_of (idxOf q.1) q.1) := by
    intro s hs
    have heq : (fun q : LiftState Torus × ℝ => dyadicFloor (n_of (idxOf q.1) q.2) (y_of (idxOf q.1) q.1)) ⁻¹' s =
        ⋃ a : α, ⋃ m : ℕ, (idxOf ∘ Prod.fst) ⁻¹' {a} ∩
          ((fun q : LiftState Torus × ℝ => n_of a q.2) ⁻¹' {m}) ∩
          ((fun q : LiftState Torus × ℝ => dyadicFloor m (y_of a q.1)) ⁻¹' s) := by ext q; simp
    rw [heq]; exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
      (((hidx.comp measurable_fst) (measurableSet_singleton a)).inter
        (((hn a).comp measurable_snd) (measurableSet_singleton m))).inter
        ((((measurable_dyadicFloor m).comp (hy a)).comp measurable_fst) hs)
  exact (hidx.comp measurable_fst).prodMk (measurable_snd.prodMk (hm_w.prodMk hm_c))

lemma measurable_r15PhiXP {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) : Measurable (r15PhiXP SL β) :=
  measurable_indexed_phi
    (fun x => (r15BandOf SL x, r15JOf SL x, r15TagOf SL β x))
    ((measurable_r15BandOf SL).prodMk ((measurable_r15JOf SL).prodMk (measurable_r15TagOf SL β)))
    (fun a => r15WCoordP SL a.2.2) (fun a => r15YCoordP SL a.2.2)
    (fun a => measurable_r15WCoordP SL a.2.2) (fun a => measurable_r15YCoordP SL a.2.2)
    (fun a => r15DepthXP a.1 a.2.1 a.2.2) (fun a => measurable_r15DepthXP a.1 a.2.1 a.2.2)

lemma measurable_r15PhiXQ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) : Measurable (r15PhiXQ SL β) :=
  measurable_indexed_phi
    (fun x => (r15BandOf SL x, r15TagOf SL β x))
    ((measurable_r15BandOf SL).prodMk (measurable_r15TagOf SL β))
    (fun a => r15WCoordQ SL a.2) (fun a => r15YCoordQ SL a.2)
    (fun a => measurable_r15WCoordQ SL a.2) (fun a => measurable_r15YCoordQ SL a.2)
    (fun a => r15DepthXQ a.1 a.2) (fun a => measurable_r15DepthXQ a.1 a.2)

lemma measurable_r15PhiTiny {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) (l : Fin 216) : Measurable (r15PhiTiny SL β l) :=
  measurable_indexed_phi
    (fun x => (r15BandOf SL x, r15JOf SL x, r15TagOf SL β x))
    ((measurable_r15BandOf SL).prodMk ((measurable_r15JOf SL).prodMk (measurable_r15TagOf SL β)))
    (fun a => r15WCoordP SL a.2.2) (fun a => r15YCoordP SL a.2.2)
    (fun a => measurable_r15WCoordP SL a.2.2) (fun a => measurable_r15YCoordP SL a.2.2)
    (fun a => r15DepthTiny1 l a.1 a.2.1 a.2.2) (fun a => measurable_r15DepthTiny1 l a.1 a.2.1 a.2.2)

/-! ## 2. Stage Trimmed Marginal `trimLaw` & Augmented Probe Law `stageLaw` -/

/-- Stage-`n` single-entry trimmed marginal `(A.Zact n)⁻¹ • (SL.ν.prod volume).restrict (A.domAct n)`. -/
def AsymptoticMainArraySeq.trimLaw {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) : Measure (LiftState Torus × ℝ) :=
  (A.Zact n)⁻¹ • ((L.SL (S.sub' (A.sub₀ n))).ν.prod volume).restrict (A.domAct n)

lemma AsymptoticMainArraySeq.isProb_trimLaw {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    IsProbabilityMeasure (A.trimLaw n) := by
  have hm := A.mainLaw_props hℓ_nn hℓ_lt n
  have _ : IsProbabilityMeasure (A.mainLaw n) := hm.1
  have hmarg := hm.2.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩
  have hm_eval : Measurable fun ω : MainOmega n => (ω.2.2 ⟨0, by omega⟩ ⟨0, by omega⟩, ω.2.1) :=
    (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_fst.comp measurable_snd)
  exact ⟨by
    change ((A.Zact n)⁻¹ • ((L.SL (S.sub' (A.sub₀ n))).ν.prod volume).restrict (A.domAct n)) univ = 1
    rw [← hmarg, Measure.map_apply hm_eval MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Stage-`n` augmented probability measure `A.stageLaw n` on `StageOmega n`, attaching all
`X`-probes at `P`, `X`-probes at `Q`, and `216` tiny `P`-probes via `attachGridCopies`. -/
def AsymptoticMainArraySeq.stageLaw {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) : Measure (StageOmega n) :=
  let _ : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
  let _ : Nonempty (LiftState Torus) := ⟨(fun _ => 0, fun _ => (1, 0), fun _ => 0)⟩
  let _ : IsProbabilityMeasure (A.trimLaw n) := A.isProb_trimLaw hℓ_nn hℓ_lt n
  let SL := L.SL (S.sub' (A.sub₀ n))
  let β := A.β_seq (A.sub₀ n)
  let X_main : Fin (n + 2) × Fin (n + 2) → MainOmega n → LiftState Torus × ℝ :=
    fun rc ω => (ω.2.2 rc.1 rc.2, ω.2.1)
  have hX_main : ∀ rc, Measurable (X_main rc) := fun rc =>
    ((measurable_pi_apply rc.2).comp ((measurable_pi_apply rc.1).comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd)
  let Λ₁ := attachGridCopies (A.mainLaw n) (A.trimLaw n) hX_main (fun _ => measurable_r15PhiXP SL β) (n + 2)
  let Λ₂ := attachGridCopies Λ₁ (A.trimLaw n)
    (X₀ := fun rc p => X_main rc p.1) (fun rc => (hX_main rc).comp measurable_fst)
    (fun _ => measurable_r15PhiXQ SL β) (n + 2)
  let Λ₃ := attachGridCopies Λ₂ (A.trimLaw n)
    (X₀ := fun (rcl : Fin (n + 2) × Fin (n + 2) × Fin 216) p => X_main (rcl.1, rcl.2.1) p.1.1)
    (fun rcl => (hX_main (rcl.1, rcl.2.1)).comp (measurable_fst.comp measurable_fst))
    (fun rcl => measurable_r15PhiTiny SL β rcl.2.2) 1
  Λ₃.map fun p =>
    (p.1.1.1,
     fun rc u => (p.1.1.2 rc u).1,
     fun rc u => (p.1.2 rc u).1,
     fun rcl => (p.2 rcl 0).1)

/-! ## 3. Measurable Probe Displacement Parameters -/

/-- Exact signed-axis displacement parameter for `X`-probe `u` at `P` in cell `(r, c)`. -/
def stageProbeParamP_X {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) {n : ℕ}
    (r c u : Fin (n + 2)) (ω : StageOmega n) : ℝ :=
  let x := ω.1.2.2 r c
  let x' := ω.2.1 (r, c) u
  let θ := r15TagOf SL β x
  let tP := valleyPDate (SL.H x) x.2.2
  let dP := det2 (x.2.1 tP) (unitSectorAxis θ.s_P)
  dP * Real.exp (SL.H x tP + (99 / 100 : ℝ) * ω.1.2.1) * (r15YCoordP SL θ x' - r15YCoordP SL θ x)

/-- Exact signed-axis displacement parameter for `X`-probe `u` at `Q` in cell `(r, c)`. -/
def stageProbeParamQ_X {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) {n : ℕ}
    (r c u : Fin (n + 2)) (ω : StageOmega n) : ℝ :=
  let x := ω.1.2.2 r c
  let x' := ω.2.2.1 (r, c) u
  let θ := r15TagOf SL β x
  let tQ := valleyQDate (SL.H x) x.2.2
  let dQ := det2 (x.2.1 tQ) (unitSectorAxis θ.s_Q)
  dQ * Real.exp (SL.H x tQ + (99 / 100 : ℝ) * ω.1.2.1) * (r15YCoordQ SL θ x' - r15YCoordQ SL θ x)

/-- Exact signed-axis displacement parameter for tiny `P`-probe `l : Fin 216` in cell `(r, c)`. -/
def stageTinyParam {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) {n : ℕ}
    (r c : Fin (n + 2)) (l : Fin 216) (ω : StageOmega n) : ℝ :=
  let x := ω.1.2.2 r c
  let x' := ω.2.2.2 (r, c, l)
  let θ := r15TagOf SL β x
  let tP := valleyPDate (SL.H x) x.2.2
  let dP := det2 (x.2.1 tP) (unitSectorAxis θ.s_P)
  dP * Real.exp (SL.H x tP + ω.1.2.1) * (r15YCoordP SL θ x' - r15YCoordP SL θ x)

private lemma measurable_det2_peak_axis {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (_SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {τ : LiftState Torus → ℤ} (hτ : Measurable τ)
    {s_of : LiftState Torus → Fin 4} (hs : Measurable s_of) :
    Measurable fun x : LiftState Torus => det2 (x.2.1 (τ x)) (unitSectorAxis (s_of x)) := by
  have hm_e : Measurable fun x : LiftState Torus => x.2.1 (τ x) := by
    intro A hA
    have heq : (fun x : LiftState Torus => x.2.1 (τ x)) ⁻¹' A =
        ⋃ t : ℤ, τ ⁻¹' {t} ∩ (fun x : LiftState Torus => x.2.1 t) ⁻¹' A := by ext x; simp
    rw [heq]; exact MeasurableSet.iUnion fun t =>
      (hτ (measurableSet_singleton t)).inter (((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)) hA)
  have hm_v : Measurable fun x : LiftState Torus => unitSectorAxis (s_of x) :=
    (measurable_from_top (f := unitSectorAxis)).comp hs
  unfold det2
  exact ((measurable_fst.comp hm_e).mul (measurable_snd.comp hm_v)).sub
    ((measurable_snd.comp hm_e).mul (measurable_fst.comp hm_v))

lemma measurable_stageProbeParamP_X {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) {n : ℕ} (r c u : Fin (n + 2)) :
    Measurable (stageProbeParamP_X SL β r c u) := by
  have hm_x : Measurable fun ω : StageOmega n => ω.1.2.2 r c :=
    (measurable_pi_apply c).comp ((measurable_pi_apply r).comp
      ((measurable_snd.comp measurable_snd).comp measurable_fst))
  have hm_x' : Measurable fun ω : StageOmega n => ω.2.1 (r, c) u :=
    (measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp (measurable_fst.comp measurable_snd))
  have hm_t : Measurable fun ω : StageOmega n => ω.1.2.1 :=
    (measurable_fst.comp measurable_snd).comp measurable_fst
  have hm_HP : Measurable fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2) := by
    intro s hs
    have heq : (fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2)) ⁻¹' s =
        ⋃ t : ℤ, (fun x => valleyPDate (SL.H x) x.2.2) ⁻¹' {t} ∩ (fun x => SL.H x t) ⁻¹' s := by ext x; simp
    rw [heq]; exact MeasurableSet.iUnion fun t =>
      (measurable_valleyPDate SL (measurableSet_singleton t)).inter (SL.measurable_H t hs)
  have hm_θ : Measurable fun ω : StageOmega n => r15TagOf SL β (ω.1.2.2 r c) :=
    (measurable_r15TagOf SL β).comp hm_x
  have hm_dP : Measurable fun ω : StageOmega n =>
      det2 ((ω.1.2.2 r c).2.1 (valleyPDate (SL.H (ω.1.2.2 r c)) (ω.1.2.2 r c).2.2))
        (unitSectorAxis (r15TagOf SL β (ω.1.2.2 r c)).s_P) :=
    (measurable_det2_peak_axis SL (measurable_valleyPDate SL)
      (measurable_from_top.comp (measurable_r15TagOf SL β))).comp hm_x
  have hm_y_pair : ∀ (f : StageOmega n → LiftState Torus), Measurable f →
      Measurable fun ω : StageOmega n => r15YCoordP SL (r15TagOf SL β (ω.1.2.2 r c)) (f ω) := fun f hf => by
    intro s hs
    have heq : (fun ω : StageOmega n => r15YCoordP SL (r15TagOf SL β (ω.1.2.2 r c)) (f ω)) ⁻¹' s =
        ⋃ θ : R15Tag, (fun ω => r15TagOf SL β (ω.1.2.2 r c)) ⁻¹' {θ} ∩
          (fun ω => r15YCoordP SL θ (f ω)) ⁻¹' s := by ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion fun θ =>
      (hm_θ (measurableSet_singleton θ)).inter (((measurable_r15YCoordP SL θ).comp hf) hs)
  exact (hm_dP.mul (Real.measurable_exp.comp ((hm_HP.comp hm_x).add (measurable_const.mul hm_t)))).mul
    ((hm_y_pair _ hm_x').sub (hm_y_pair _ hm_x))

lemma measurable_stageProbeParamQ_X {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) {n : ℕ} (r c u : Fin (n + 2)) :
    Measurable (stageProbeParamQ_X SL β r c u) := by
  have hm_x : Measurable fun ω : StageOmega n => ω.1.2.2 r c :=
    (measurable_pi_apply c).comp ((measurable_pi_apply r).comp
      ((measurable_snd.comp measurable_snd).comp measurable_fst))
  have hm_x' : Measurable fun ω : StageOmega n => ω.2.2.1 (r, c) u :=
    (measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hm_t : Measurable fun ω : StageOmega n => ω.1.2.1 :=
    (measurable_fst.comp measurable_snd).comp measurable_fst
  have hm_HQ : Measurable fun x : LiftState Torus => SL.H x (valleyQDate (SL.H x) x.2.2) := by
    intro s hs
    have heq : (fun x : LiftState Torus => SL.H x (valleyQDate (SL.H x) x.2.2)) ⁻¹' s =
        ⋃ t : ℤ, (fun x => valleyQDate (SL.H x) x.2.2) ⁻¹' {t} ∩ (fun x => SL.H x t) ⁻¹' s := by ext x; simp
    rw [heq]; exact MeasurableSet.iUnion fun t =>
      (measurable_valleyQDate SL (measurableSet_singleton t)).inter (SL.measurable_H t hs)
  have hm_θ : Measurable fun ω : StageOmega n => r15TagOf SL β (ω.1.2.2 r c) :=
    (measurable_r15TagOf SL β).comp hm_x
  have hm_dQ : Measurable fun ω : StageOmega n =>
      det2 ((ω.1.2.2 r c).2.1 (valleyQDate (SL.H (ω.1.2.2 r c)) (ω.1.2.2 r c).2.2))
        (unitSectorAxis (r15TagOf SL β (ω.1.2.2 r c)).s_Q) :=
    (measurable_det2_peak_axis SL (measurable_valleyQDate SL)
      (measurable_from_top.comp (measurable_r15TagOf SL β))).comp hm_x
  have hm_y_pair : ∀ (f : StageOmega n → LiftState Torus), Measurable f →
      Measurable fun ω : StageOmega n => r15YCoordQ SL (r15TagOf SL β (ω.1.2.2 r c)) (f ω) := fun f hf => by
    intro s hs
    have heq : (fun ω : StageOmega n => r15YCoordQ SL (r15TagOf SL β (ω.1.2.2 r c)) (f ω)) ⁻¹' s =
        ⋃ θ : R15Tag, (fun ω => r15TagOf SL β (ω.1.2.2 r c)) ⁻¹' {θ} ∩
          (fun ω => r15YCoordQ SL θ (f ω)) ⁻¹' s := by ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion fun θ =>
      (hm_θ (measurableSet_singleton θ)).inter (((measurable_r15YCoordQ SL θ).comp hf) hs)
  exact (hm_dQ.mul (Real.measurable_exp.comp ((hm_HQ.comp hm_x).add (measurable_const.mul hm_t)))).mul
    ((hm_y_pair _ hm_x').sub (hm_y_pair _ hm_x))

lemma measurable_stageTinyParam {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) {n : ℕ} (r c : Fin (n + 2)) (l : Fin 216) :
    Measurable (stageTinyParam SL β r c l) := by
  have hm_x : Measurable fun ω : StageOmega n => ω.1.2.2 r c :=
    (measurable_pi_apply c).comp ((measurable_pi_apply r).comp
      ((measurable_snd.comp measurable_snd).comp measurable_fst))
  have hm_x' : Measurable fun ω : StageOmega n => ω.2.2.2 (r, c, l) :=
    (measurable_pi_apply (r, c, l)).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hm_t : Measurable fun ω : StageOmega n => ω.1.2.1 :=
    (measurable_fst.comp measurable_snd).comp measurable_fst
  have hm_HP : Measurable fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2) := by
    intro s hs
    have heq : (fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2)) ⁻¹' s =
        ⋃ t : ℤ, (fun x => valleyPDate (SL.H x) x.2.2) ⁻¹' {t} ∩ (fun x => SL.H x t) ⁻¹' s := by ext x; simp
    rw [heq]; exact MeasurableSet.iUnion fun t =>
      (measurable_valleyPDate SL (measurableSet_singleton t)).inter (SL.measurable_H t hs)
  have hm_θ : Measurable fun ω : StageOmega n => r15TagOf SL β (ω.1.2.2 r c) :=
    (measurable_r15TagOf SL β).comp hm_x
  have hm_dP : Measurable fun ω : StageOmega n =>
      det2 ((ω.1.2.2 r c).2.1 (valleyPDate (SL.H (ω.1.2.2 r c)) (ω.1.2.2 r c).2.2))
        (unitSectorAxis (r15TagOf SL β (ω.1.2.2 r c)).s_P) :=
    (measurable_det2_peak_axis SL (measurable_valleyPDate SL)
      (measurable_from_top.comp (measurable_r15TagOf SL β))).comp hm_x
  have hm_y_pair : ∀ (f : StageOmega n → LiftState Torus), Measurable f →
      Measurable fun ω : StageOmega n => r15YCoordP SL (r15TagOf SL β (ω.1.2.2 r c)) (f ω) := fun f hf => by
    intro s hs
    have heq : (fun ω : StageOmega n => r15YCoordP SL (r15TagOf SL β (ω.1.2.2 r c)) (f ω)) ⁻¹' s =
        ⋃ θ : R15Tag, (fun ω => r15TagOf SL β (ω.1.2.2 r c)) ⁻¹' {θ} ∩
          (fun ω => r15YCoordP SL θ (f ω)) ⁻¹' s := by ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion fun θ =>
      (hm_θ (measurableSet_singleton θ)).inter (((measurable_r15YCoordP SL θ).comp hf) hs)
  exact (hm_dP.mul (Real.measurable_exp.comp ((hm_HP.comp hm_x).add hm_t))).mul
    ((hm_y_pair _ hm_x').sub (hm_y_pair _ hm_x))

/-! ## 4. Basic Probabilistic & Joint-Law Properties of `A.stageLaw n` -/

/-- Entry domination helper: any `(x, x_off)` with marginal `A.trimLaw n` is dominated by
`valleyMeas SL D` at both `x_off` and `(99 / 100) * x_off`. -/
lemma AsymptoticMainArraySeq.trimLaw_dom {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ)
    {E : Set (LiftState Torus × ℝ)} (hE : MeasurableSet E) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let D := S.D_seq (A.sub₀ n)
    A.trimLaw n E ≤ (A.Zact n)⁻¹ * valleyMeas SL D E ∧
    A.trimLaw n { q | (q.1, (99 / 100 : ℝ) * q.2) ∈ E } ≤
      ENNReal.ofReal (100 / 99) * (A.Zact n)⁻¹ * valleyMeas SL D E := by
  intro SL D
  have hdom_sub := A.hDom_sub n
  have h1 : A.trimLaw n E ≤ (A.Zact n)⁻¹ * valleyMeas SL D E := by
    dsimp only [AsymptoticMainArraySeq.trimLaw, valleyMeas]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE, Measure.restrict_apply hE]
    exact mul_le_mul_of_nonneg_left (measure_mono (inter_subset_inter_right E hdom_sub)) bot_le
  have h2 : A.trimLaw n { q | (q.1, (99 / 100 : ℝ) * q.2) ∈ E } ≤
      ENNReal.ofReal (100 / 99) * (A.Zact n)⁻¹ * valleyMeas SL D E := by
    have hm_sc : Measurable fun q : LiftState Torus × ℝ => (q.1, (99 / 100 : ℝ) * q.2) :=
      measurable_fst.prodMk (measurable_const.mul measurable_snd)
    have hpre_m : MeasurableSet { q : LiftState Torus × ℝ | (q.1, (99 / 100 : ℝ) * q.2) ∈ E } := hm_sc hE
    have hsub_dom : { q : LiftState Torus × ℝ | (q.1, (99 / 100 : ℝ) * q.2) ∈ E } ∩ A.domAct n ⊆
        (fun q : LiftState Torus × ℝ => (q.1, (99 / 100 : ℝ) * q.2)) ⁻¹' (E ∩ valleyDom SL D) := by
      rintro ⟨x, t⟩ ⟨hmem, hdom⟩
      have hv := hdom_sub hdom
      refine ⟨hmem, hv.1, by linarith [hv.2.1], ?_⟩
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hv.2.1])) hv.2.2
    dsimp only [AsymptoticMainArraySeq.trimLaw]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hpre_m]
    have hsc_vol : ((SL.ν.prod volume).map (fun q : LiftState Torus × ℝ => (q.1, (99 / 100 : ℝ) * q.2))) =
        ENNReal.ofReal (100 / 99) • (SL.ν.prod volume) := by
      have hm_r : Measurable fun t : ℝ => (99 / 100 : ℝ) * t := measurable_const.mul measurable_id
      have hvol_sc : volume.map (fun t : ℝ => (99 / 100 : ℝ) * t) = ENNReal.ofReal (100 / 99) • volume := by
        rw [Real.map_volume_mul_left (by norm_num : (99 / 100 : ℝ) ≠ 0)]
        congr 1; rw [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 99 / 100), inv_div]
      have _ := SL.isProb
      have hprod : (SL.ν.prod volume).map (Prod.map id (fun t : ℝ => (99 / 100 : ℝ) * t)) =
          (SL.ν.map id).prod (volume.map (fun t : ℝ => (99 / 100 : ℝ) * t)) :=
        (Measure.map_prod_map SL.ν volume measurable_id hm_r).symm
      rw [show (fun q : LiftState Torus × ℝ => (q.1, (99 / 100 : ℝ) * q.2)) =
          Prod.map id (fun t : ℝ => (99 / 100 : ℝ) * t) from rfl, hprod, Measure.map_id, hvol_sc,
          Measure.prod_smul_right]
    have hle_map : (SL.ν.prod volume) ({ q | (q.1, (99 / 100 : ℝ) * q.2) ∈ E } ∩ A.domAct n) ≤
        ((SL.ν.prod volume).map (fun q : LiftState Torus × ℝ => (q.1, (99 / 100 : ℝ) * q.2))) (E ∩ valleyDom SL D) := by
      rw [Measure.map_apply hm_sc (hE.inter (measurableSet_valleyDom SL D))]
      exact measure_mono hsub_dom
    calc (A.Zact n)⁻¹ * (SL.ν.prod volume) ({ q | (q.1, (99 / 100 : ℝ) * q.2) ∈ E } ∩ A.domAct n)
        ≤ (A.Zact n)⁻¹ * ((ENNReal.ofReal (100 / 99) • (SL.ν.prod volume)) (E ∩ valleyDom SL D)) := by
          rw [← hsc_vol]; exact mul_le_mul_of_nonneg_left hle_map bot_le
      _ = ENNReal.ofReal (100 / 99) * (A.Zact n)⁻¹ * valleyMeas SL D E := by
          rw [Measure.smul_apply, smul_eq_mul, valleyMeas, Measure.restrict_apply hE]; ring
  exact ⟨h1, h2⟩

/-- **Exact probabilistic & joint-law properties of `A.stageLaw n`**:
1. `IsProbabilityMeasure (A.stageLaw n)` and `(A.stageLaw n).map Prod.fst = A.mainLaw n`.
2. Every probe entry `(probe, ω.1.2.1)` has exact marginal `A.trimLaw n` (hence exact domination by
   `valleyMeas SL D` at `x_off` and `(99 / 100) * x_off`).
3. Every probe fixes its conditioning map `Φ` almost surely.
4. For every `(r, c)` (resp. `(r, c, l)`), the `(k + 1)`-tuple `(main, probes)` has the exact
   `(A.trimLaw n).map Φ ⊗ₘ condCopyListKernel (A.trimLaw n) Φ (k + 1)` law. -/
theorem AsymptoticMainArraySeq.stageLaw_basic_props {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    let _ : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
    let _ : Nonempty (LiftState Torus) := ⟨(fun _ => 0, fun _ => (1, 0), fun _ => 0)⟩
    let _ : IsProbabilityMeasure (A.trimLaw n) := A.isProb_trimLaw hℓ_nn hℓ_lt n
    let SL := L.SL (S.sub' (A.sub₀ n))
    let β := A.β_seq (A.sub₀ n)
    let Λ := A.stageLaw hℓ_nn hℓ_lt n
    IsProbabilityMeasure Λ ∧
    Λ.map Prod.fst = A.mainLaw n ∧
    (∀ r c u : Fin (n + 2),
      Λ.map (fun ω => (ω.2.1 (r, c) u, ω.1.2.1)) = A.trimLaw n ∧
      Λ.map (fun ω => (ω.2.2.1 (r, c) u, ω.1.2.1)) = A.trimLaw n) ∧
    (∀ (r c : Fin (n + 2)) (l : Fin 216),
      Λ.map (fun ω => (ω.2.2.2 (r, c, l), ω.1.2.1)) = A.trimLaw n) ∧
    (∀ r c u : Fin (n + 2),
      (∀ᵐ ω ∂Λ, r15PhiXP SL β (ω.2.1 (r, c) u, ω.1.2.1) = r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1)) ∧
      (∀ᵐ ω ∂Λ, r15PhiXQ SL β (ω.2.2.1 (r, c) u, ω.1.2.1) = r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1))) ∧
    (∀ (r c : Fin (n + 2)) (l : Fin 216),
      ∀ᵐ ω ∂Λ, r15PhiTiny SL β l (ω.2.2.2 (r, c, l), ω.1.2.1) = r15PhiTiny SL β l (ω.1.2.2 r c, ω.1.2.1)) ∧
    (∀ r c : Fin (n + 2),
      Λ.map (fun ω => (r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1),
        Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.1 (r, c) u, ω.1.2.1)))) =
        ((A.trimLaw n).map (r15PhiXP SL β)) ⊗ₘ condCopyListKernel (A.trimLaw n) (r15PhiXP SL β) (n + 3) ∧
      Λ.map (fun ω => (r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1),
        Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.2.1 (r, c) u, ω.1.2.1)))) =
        ((A.trimLaw n).map (r15PhiXQ SL β)) ⊗ₘ condCopyListKernel (A.trimLaw n) (r15PhiXQ SL β) (n + 3)) ∧
    (∀ (r c : Fin (n + 2)) (l : Fin 216),
      Λ.map (fun ω => (r15PhiTiny SL β l (ω.1.2.2 r c, ω.1.2.1),
        Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1)
          (fun _ : Fin 1 => (ω.2.2.2 (r, c, l), ω.1.2.1)))) =
        ((A.trimLaw n).map (r15PhiTiny SL β l)) ⊗ₘ condCopyListKernel (A.trimLaw n) (r15PhiTiny SL β l) 2) := by
  intro _ _ _ SL β Λ
  have hmain := A.mainLaw_props hℓ_nn hℓ_lt n
  have _ : IsProbabilityMeasure (A.mainLaw n) := hmain.1
  let X_main : Fin (n + 2) × Fin (n + 2) → MainOmega n → LiftState Torus × ℝ :=
    fun rc ω => (ω.2.2 rc.1 rc.2, ω.2.1)
  have hX_main : ∀ rc, Measurable (X_main rc) := fun rc =>
    ((measurable_pi_apply rc.2).comp ((measurable_pi_apply rc.1).comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd)
  have hmarg0 : ∀ rc, (A.mainLaw n).map (X_main rc) = A.trimLaw n := fun rc => hmain.2.2.1 rc.1 rc.2
  let Λ₁ := attachGridCopies (A.mainLaw n) (A.trimLaw n) hX_main (fun _ => measurable_r15PhiXP SL β) (n + 2)
  have hp1 := attachGridCopies_props (A.mainLaw n) (A.trimLaw n) hX_main (fun _ => measurable_r15PhiXP SL β) hmarg0 (n + 2)
  have _ : IsProbabilityMeasure Λ₁ := hp1.1
  have hmarg1 : ∀ rc, Λ₁.map (fun p => X_main rc p.1) = A.trimLaw n := fun rc => by
    change Λ₁.map (X_main rc ∘ Prod.fst) = A.trimLaw n
    rw [← Measure.map_map (hX_main rc) measurable_fst, show Λ₁.map Prod.fst = Λ₁.fst from rfl, hp1.2.1, hmarg0 rc]
  let Λ₂ := attachGridCopies Λ₁ (A.trimLaw n)
    (X₀ := fun rc p => X_main rc p.1) (fun rc => (hX_main rc).comp measurable_fst)
    (fun _ => measurable_r15PhiXQ SL β) (n + 2)
  have hp2 := attachGridCopies_props Λ₁ (A.trimLaw n)
    (X₀ := fun rc p => X_main rc p.1) (fun rc => (hX_main rc).comp measurable_fst)
    (fun _ => measurable_r15PhiXQ SL β) hmarg1 (n + 2)
  have _ : IsProbabilityMeasure Λ₂ := hp2.1
  have hmarg2 : ∀ rcl : Fin (n + 2) × Fin (n + 2) × Fin 216,
      Λ₂.map (fun p => X_main (rcl.1, rcl.2.1) p.1.1) = A.trimLaw n := fun rcl => by
    have hm1 : Measurable fun p : MainOmega n × (Fin (n + 2) × Fin (n + 2) → Fin (n + 2) → LiftState Torus × ℝ) =>
        X_main (rcl.1, rcl.2.1) p.1 := (hX_main (rcl.1, rcl.2.1)).comp measurable_fst
    change Λ₂.map ((fun p => X_main (rcl.1, rcl.2.1) p.1) ∘ Prod.fst) = A.trimLaw n
    rw [← Measure.map_map hm1 measurable_fst, show Λ₂.map Prod.fst = Λ₂.fst from rfl, hp2.2.1, hmarg1 (rcl.1, rcl.2.1)]
  let Λ₃ := attachGridCopies Λ₂ (A.trimLaw n)
    (X₀ := fun (rcl : Fin (n + 2) × Fin (n + 2) × Fin 216) p => X_main (rcl.1, rcl.2.1) p.1.1)
    (fun rcl => (hX_main (rcl.1, rcl.2.1)).comp (measurable_fst.comp measurable_fst))
    (fun rcl => measurable_r15PhiTiny SL β rcl.2.2) 1
  have hp3 := attachGridCopies_props Λ₂ (A.trimLaw n)
    (X₀ := fun (rcl : Fin (n + 2) × Fin (n + 2) × Fin 216) p => X_main (rcl.1, rcl.2.1) p.1.1)
    (fun rcl => (hX_main (rcl.1, rcl.2.1)).comp (measurable_fst.comp measurable_fst))
    (fun rcl => measurable_r15PhiTiny SL β rcl.2.2) hmarg2 1
  have _ : IsProbabilityMeasure Λ₃ := hp3.1
  let Ω₁ := MainOmega n × (Fin (n + 2) × Fin (n + 2) → Fin (n + 2) → LiftState Torus × ℝ)
  let Ω₂ := Ω₁ × (Fin (n + 2) × Fin (n + 2) → Fin (n + 2) → LiftState Torus × ℝ)
  let Ω₃ := Ω₂ × (Fin (n + 2) × Fin (n + 2) × Fin 216 → Fin 1 → LiftState Torus × ℝ)
  let proj : Ω₃ → StageOmega n := fun p =>
    (p.1.1.1, fun rc u => (p.1.1.2 rc u).1, fun rc u => (p.1.2 rc u).1, fun rcl => (p.2 rcl 0).1)
  have hm_proj : Measurable proj :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_iff.mpr fun rc => measurable_pi_iff.mpr fun u =>
        measurable_fst.comp ((measurable_pi_apply u).comp ((measurable_pi_apply rc).comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst))))).prodMk
      ((measurable_pi_iff.mpr fun rc => measurable_pi_iff.mpr fun u =>
        measurable_fst.comp ((measurable_pi_apply u).comp ((measurable_pi_apply rc).comp
          (measurable_snd.comp measurable_fst)))).prodMk
      (measurable_pi_iff.mpr fun rcl => measurable_fst.comp ((measurable_pi_apply 0).comp
        ((measurable_pi_apply rcl).comp measurable_snd)))))
  have hΛ_eq : Λ = Λ₃.map proj := rfl
  have _ : IsProbabilityMeasure Λ :=
    ⟨by rw [hΛ_eq, Measure.map_apply hm_proj MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hfst_32 : Λ₃.map Prod.fst = Λ₂ := hp3.2.1
  have hfst_21 : Λ₂.map Prod.fst = Λ₁ := hp2.2.1
  have hfst_10 : Λ₁.map Prod.fst = A.mainLaw n := hp1.2.1
  have hmap_main : Λ.map Prod.fst = A.mainLaw n := by
    rw [hΛ_eq, Measure.map_map measurable_fst hm_proj]
    have hcomp : (Prod.fst ∘ proj) = (Prod.fst ∘ Prod.fst ∘ Prod.fst) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, hfst_32, hfst_21, hfst_10]
  -- A.e. agreement of `Φ` on `Λ₃` (which in particular locks `.2 = ω.1.2.1`!)
  have hae_P3 : ∀ rc u, ∀ᵐ p ∂Λ₃, r15PhiXP SL β (p.1.1.2 rc u) = r15PhiXP SL β (X_main rc p.1.1.1) := fun rc u => by
    have h1 := hp1.2.2.2.2.1 inferInstance rc u
    have hm_eq : MeasurableSet { q : MainOmega n × (Fin (n + 2) × Fin (n + 2) → Fin (n + 2) → LiftState Torus × ℝ) |
        r15PhiXP SL β (q.2 rc u) = r15PhiXP SL β (X_main rc q.1) } :=
      measurableSet_eq_fun ((measurable_r15PhiXP SL β).comp ((measurable_pi_apply u).comp
        ((measurable_pi_apply rc).comp measurable_snd)))
        ((measurable_r15PhiXP SL β).comp ((hX_main rc).comp measurable_fst))
    have h2 : Λ₃.map (Prod.fst ∘ Prod.fst) = Λ₁ := by
      rw [← Measure.map_map measurable_fst measurable_fst, hfst_32, hfst_21]
    change ∀ᵐ p ∂Λ₁, _ at h1
    rw [← h2] at h1
    exact (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable hm_eq).mp h1
  have hae_Q3 : ∀ rc u, ∀ᵐ p ∂Λ₃, r15PhiXQ SL β (p.1.2 rc u) = r15PhiXQ SL β (X_main rc p.1.1.1) := fun rc u => by
    have h1 := hp2.2.2.2.2.1 inferInstance rc u
    have hm_eq : MeasurableSet { q : (MainOmega n × (Fin (n + 2) × Fin (n + 2) → Fin (n + 2) → LiftState Torus × ℝ)) ×
          (Fin (n + 2) × Fin (n + 2) → Fin (n + 2) → LiftState Torus × ℝ) |
        r15PhiXQ SL β (q.2 rc u) = r15PhiXQ SL β (X_main rc q.1.1) } :=
      measurableSet_eq_fun ((measurable_r15PhiXQ SL β).comp ((measurable_pi_apply u).comp
        ((measurable_pi_apply rc).comp measurable_snd)))
        ((measurable_r15PhiXQ SL β).comp ((hX_main rc).comp (measurable_fst.comp measurable_fst)))
    change ∀ᵐ p ∂Λ₂, _ at h1
    rw [← hfst_32] at h1
    exact (ae_map_iff measurable_fst.aemeasurable hm_eq).mp h1
  have hae_T3 : ∀ rcl, ∀ᵐ p ∂Λ₃, r15PhiTiny SL β rcl.2.2 (p.2 rcl 0) = r15PhiTiny SL β rcl.2.2 (X_main (rcl.1, rcl.2.1) p.1.1.1) :=
    fun rcl => hp3.2.2.2.2.1 inferInstance rcl 0
  have hae_eqP : ∀ rc u, ∀ᵐ p ∂Λ₃, ((p.1.1.2 rc u).1, p.1.1.1.2.1) = p.1.1.2 rc u := fun rc u =>
    (hae_P3 rc u).mono fun p hp => Prod.ext rfl (congrArg (fun v => v.2.1) hp).symm
  have hae_eqQ : ∀ rc u, ∀ᵐ p ∂Λ₃, ((p.1.2 rc u).1, p.1.1.1.2.1) = p.1.2 rc u := fun rc u =>
    (hae_Q3 rc u).mono fun p hp => Prod.ext rfl (congrArg (fun v => v.2.1) hp).symm
  have hae_eqT : ∀ rcl, ∀ᵐ p ∂Λ₃, ((p.2 rcl 0).1, p.1.1.1.2.1) = p.2 rcl 0 := fun rcl =>
    (hae_T3 rcl).mono fun p hp => Prod.ext rfl (congrArg (fun v => v.2.1) hp).symm
  refine ⟨inferInstance, hmap_main, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c u
    have hm_pP : Measurable fun ω : StageOmega n => (ω.2.1 (r, c) u, ω.1.2.1) :=
      ((measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    have hm_pQ : Measurable fun ω : StageOmega n => (ω.2.2.1 (r, c) u, ω.1.2.1) :=
      ((measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    refine ⟨?_, ?_⟩
    · rw [hΛ_eq, Measure.map_map hm_pP hm_proj]
      have hcongr : ((fun ω : StageOmega n => (ω.2.1 (r, c) u, ω.1.2.1)) ∘ proj) =ᵐ[Λ₃]
          fun p => p.1.1.2 (r, c) u := hae_eqP (r, c) u
      rw [Measure.map_congr hcongr]
      have hm_q1 : Measurable fun q : Ω₁ => q.2 (r, c) u :=
        (measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp measurable_snd)
      have hcomp : (fun p : Ω₃ => p.1.1.2 (r, c) u) = (fun q : Ω₁ => q.2 (r, c) u) ∘ (Prod.fst ∘ Prod.fst) := rfl
      rw [hcomp, ← Measure.map_map hm_q1 (measurable_fst.comp measurable_fst),
        ← Measure.map_map measurable_fst measurable_fst, hfst_32, hfst_21]
      exact hp1.2.2.2.1 (r, c) u
    · rw [hΛ_eq, Measure.map_map hm_pQ hm_proj]
      have hcongr : ((fun ω : StageOmega n => (ω.2.2.1 (r, c) u, ω.1.2.1)) ∘ proj) =ᵐ[Λ₃]
          fun p => p.1.2 (r, c) u := hae_eqQ (r, c) u
      rw [Measure.map_congr hcongr]
      have hm_q2 : Measurable fun q : Ω₂ => q.2 (r, c) u :=
        (measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp measurable_snd)
      have hcomp : (fun p : Ω₃ => p.1.2 (r, c) u) = (fun q : Ω₂ => q.2 (r, c) u) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hm_q2 measurable_fst, hfst_32]
      exact hp2.2.2.2.1 (r, c) u
  · intro r c l
    have hm_pT : Measurable fun ω : StageOmega n => (ω.2.2.2 (r, c, l), ω.1.2.1) :=
      ((measurable_pi_apply (r, c, l)).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    rw [hΛ_eq, Measure.map_map hm_pT hm_proj]
    have hcongr : ((fun ω : StageOmega n => (ω.2.2.2 (r, c, l), ω.1.2.1)) ∘ proj) =ᵐ[Λ₃]
        fun p => p.2 (r, c, l) 0 := hae_eqT (r, c, l)
    rw [Measure.map_congr hcongr]
    exact hp3.2.2.2.1 (r, c, l) 0
  · intro r c u
    have hm_pP : Measurable fun ω : StageOmega n => (ω.2.1 (r, c) u, ω.1.2.1) :=
      ((measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    have hm_pQ : Measurable fun ω : StageOmega n => (ω.2.2.1 (r, c) u, ω.1.2.1) :=
      ((measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    have hm_m : Measurable fun ω : StageOmega n => (ω.1.2.2 r c, ω.1.2.1) := (hX_main (r, c)).comp measurable_fst
    refine ⟨?_, ?_⟩
    · rw [hΛ_eq]
      refine (ae_map_iff hm_proj.aemeasurable
        (measurableSet_eq_fun ((measurable_r15PhiXP SL β).comp hm_pP) ((measurable_r15PhiXP SL β).comp hm_m))).mpr ?_
      filter_upwards [hae_P3 (r, c) u, hae_eqP (r, c) u] with p hp heq
      dsimp only [Function.comp_def, proj]; rw [heq]; exact hp
    · rw [hΛ_eq]
      refine (ae_map_iff hm_proj.aemeasurable
        (measurableSet_eq_fun ((measurable_r15PhiXQ SL β).comp hm_pQ) ((measurable_r15PhiXQ SL β).comp hm_m))).mpr ?_
      filter_upwards [hae_Q3 (r, c) u, hae_eqQ (r, c) u] with p hp heq
      dsimp only [Function.comp_def, proj]; rw [heq]; exact hp
  · intro r c l
    have hm_pT : Measurable fun ω : StageOmega n => (ω.2.2.2 (r, c, l), ω.1.2.1) :=
      ((measurable_pi_apply (r, c, l)).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    have hm_m : Measurable fun ω : StageOmega n => (ω.1.2.2 r c, ω.1.2.1) := (hX_main (r, c)).comp measurable_fst
    rw [hΛ_eq]
    refine (ae_map_iff hm_proj.aemeasurable
      (measurableSet_eq_fun ((measurable_r15PhiTiny SL β l).comp hm_pT) ((measurable_r15PhiTiny SL β l).comp hm_m))).mpr ?_
    filter_upwards [hae_T3 (r, c, l), hae_eqT (r, c, l)] with p hp heq
    dsimp only [Function.comp_def, proj]; rw [heq]; exact hp
  · intro r c
    have hm_m : Measurable fun ω : StageOmega n => (ω.1.2.2 r c, ω.1.2.1) := (hX_main (r, c)).comp measurable_fst
    have hm_jP : Measurable fun ω : StageOmega n => (r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1),
        Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.1 (r, c) u, ω.1.2.1))) :=
      ((measurable_r15PhiXP SL β).comp hm_m).prodMk (measurable_pi_iff.mpr fun j => by
        refine Fin.cases ?_ ?_ j
        · simpa only [Fin.cons_zero] using hm_m
        · intro u
          simpa only [Fin.cons_succ, Function.comp_def] using
            (((measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp
              (measurable_fst.comp measurable_snd))).prodMk ((measurable_fst.comp measurable_snd).comp measurable_fst)))
    have hm_jQ : Measurable fun ω : StageOmega n => (r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1),
        Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.2.1 (r, c) u, ω.1.2.1))) :=
      ((measurable_r15PhiXQ SL β).comp hm_m).prodMk (measurable_pi_iff.mpr fun j => by
        refine Fin.cases ?_ ?_ j
        · simpa only [Fin.cons_zero] using hm_m
        · intro u
          simpa only [Fin.cons_succ, Function.comp_def] using
            (((measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
              ((measurable_fst.comp measurable_snd).comp measurable_fst)))
    refine ⟨?_, ?_⟩
    · rw [hΛ_eq, Measure.map_map hm_jP hm_proj]
      have hae_all : ∀ᵐ p ∂Λ₃, ∀ u : Fin (n + 2), ((p.1.1.2 (r, c) u).1, p.1.1.1.2.1) = p.1.1.2 (r, c) u :=
        ae_all_iff.mpr (fun u => hae_eqP (r, c) u)
      have hae_fn : ((fun ω : StageOmega n => (r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.1 (r, c) u, ω.1.2.1)))) ∘ proj) =ᵐ[Λ₃]
          (fun p => (r15PhiXP SL β (X_main (r, c) p.1.1.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) p.1.1.1) (p.1.1.2 (r, c)))) :=
        hae_all.mono fun p hp => Prod.ext rfl (funext fun j => Fin.cases rfl (fun u => by simpa using hp u) j)
      rw [Measure.map_congr hae_fn]
      have hm_1 : Measurable fun q : Ω₁ =>
          (r15PhiXP SL β (X_main (r, c) q.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) q.1) (q.2 (r, c))) :=
        ((measurable_r15PhiXP SL β).comp ((hX_main (r, c)).comp measurable_fst)).prodMk
          (measurable_pi_iff.mpr fun j => by
            refine Fin.cases ?_ ?_ j
            · simpa only [Fin.cons_zero, Function.comp_def] using (hX_main (r, c)).comp measurable_fst
            · intro u; simpa only [Fin.cons_succ, Function.comp_def] using
                (measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp measurable_snd))
      have hcomp : (fun p : Ω₃ => (r15PhiXP SL β (X_main (r, c) p.1.1.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) p.1.1.1) (p.1.1.2 (r, c)))) =
          (fun q : Ω₁ => (r15PhiXP SL β (X_main (r, c) q.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) q.1) (q.2 (r, c)))) ∘
            (Prod.fst ∘ Prod.fst) := rfl
      rw [hcomp, ← Measure.map_map hm_1 (measurable_fst.comp measurable_fst),
        ← Measure.map_map measurable_fst measurable_fst, hfst_32, hfst_21]
      exact hp1.2.2.2.2.2 (r, c)
    · rw [hΛ_eq, Measure.map_map hm_jQ hm_proj]
      have hae_all : ∀ᵐ p ∂Λ₃, ∀ u : Fin (n + 2), ((p.1.2 (r, c) u).1, p.1.1.1.2.1) = p.1.2 (r, c) u :=
        ae_all_iff.mpr (fun u => hae_eqQ (r, c) u)
      have hae_fn : ((fun ω : StageOmega n => (r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.2.1 (r, c) u, ω.1.2.1)))) ∘ proj) =ᵐ[Λ₃]
          (fun p : Ω₃ => (r15PhiXQ SL β (X_main (r, c) p.1.1.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) p.1.1.1) (p.1.2 (r, c)))) :=
        hae_all.mono fun p hp => Prod.ext rfl (funext fun j => Fin.cases rfl (fun u => by simpa using hp u) j)
      rw [Measure.map_congr hae_fn]
      have hm_2 : Measurable fun q : Ω₂ => (r15PhiXQ SL β (X_main (r, c) q.1.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) q.1.1) (q.2 (r, c))) :=
        ((measurable_r15PhiXQ SL β).comp ((hX_main (r, c)).comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_pi_iff.mpr fun j => by
            refine Fin.cases ?_ ?_ j
            · simpa only [Fin.cons_zero, Function.comp_def] using (hX_main (r, c)).comp (measurable_fst.comp measurable_fst)
            · intro u; simpa only [Fin.cons_succ, Function.comp_def] using
                (measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp measurable_snd))
      have hcomp : (fun p : Ω₃ => (r15PhiXQ SL β (X_main (r, c) p.1.1.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) p.1.1.1) (p.1.2 (r, c)))) =
          (fun q : Ω₂ => (r15PhiXQ SL β (X_main (r, c) q.1.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) q.1.1) (q.2 (r, c)))) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hm_2 measurable_fst, hfst_32]
      exact hp2.2.2.2.2.2 (r, c)
  · intro r c l
    have hm_m : Measurable fun ω : StageOmega n => (ω.1.2.2 r c, ω.1.2.1) := (hX_main (r, c)).comp measurable_fst
    have hm_jT : Measurable fun ω : StageOmega n => (r15PhiTiny SL β l (ω.1.2.2 r c, ω.1.2.1),
        Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1)
          (fun _ : Fin 1 => (ω.2.2.2 (r, c, l), ω.1.2.1))) :=
      ((measurable_r15PhiTiny SL β l).comp hm_m).prodMk (measurable_pi_iff.mpr fun j => by
        refine Fin.cases ?_ ?_ j
        · simpa only [Fin.cons_zero] using hm_m
        · intro _
          simpa only [Fin.cons_succ, Function.comp_def] using
            (((measurable_pi_apply (r, c, l)).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
              ((measurable_fst.comp measurable_snd).comp measurable_fst)))
    rw [hΛ_eq, Measure.map_map hm_jT hm_proj]
    have hae_fn : ((fun ω : StageOmega n => (r15PhiTiny SL β l (ω.1.2.2 r c, ω.1.2.1),
          Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1)
            (fun _ : Fin 1 => (ω.2.2.2 (r, c, l), ω.1.2.1)))) ∘ proj) =ᵐ[Λ₃]
        (fun p => (r15PhiTiny SL β l (X_main (r, c) p.1.1.1),
          Fin.cons (α := fun _ => LiftState Torus × ℝ) (X_main (r, c) p.1.1.1) (p.2 (r, c, l)))) :=
      (hae_eqT (r, c, l)).mono fun p hp =>
        Prod.ext rfl (funext fun j => Fin.cases rfl (fun u => by fin_cases u; simpa using hp) j)
    rw [Measure.map_congr hae_fn]
    exact hp3.2.2.2.2.2 (r, c, l)


end

end SmallParameterStandardMap.TwoPeak.R18
