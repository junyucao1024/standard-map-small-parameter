module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2a_StageProbeLaw

@[expose] public section

/-!
# R18 Step 10. Limits of the rescaled array coordinates

The first half of the coordinate average is indexed by columns, the second by rows.
The zeroth column and row are retained as anchors. The finite-dimensional limit law
of both lists is the product uniform law, independent of the limiting offset scale.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}

/-! ## Measurability with a random dyadic band -/

private lemma meas_tileScale : Measurable (r15TileScale (1 / 128)) :=
  (measurable_of_countable fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))).comp
    (Nat.measurable_ceil.comp ((measurable_const.mul measurable_id).div_const _))

private lemma meas_offsetDepth : Measurable fun z : ℝ × ℝ => r15OffsetDepth z.1 z.2 :=
  (measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp
    (((Real.measurable_log.comp (meas_tileScale.comp measurable_fst)).add measurable_snd).div_const _))

/-- The common rescaling factor in the main array. -/
def r15MainC {n : ℕ} (w : MainOmega n) : ℝ := r15OffsetC w.1 w.2.1

lemma measurable_r15MainC (n : ℕ) : Measurable (r15MainC (n := n)) := by
  have hd := meas_offsetDepth.comp
    (show Measurable fun w : MainOmega n => (w.1, w.2.1) from measurable_fst.prodMk measurable_snd.fst)
  exact ((meas_tileScale.comp measurable_fst).mul
    ((measurable_of_countable fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))).comp hd)).mul
      (Real.measurable_exp.comp measurable_snd.fst)

private lemma meas_tileCoord (k β : ℝ) (θ : R15Tag) :
    Measurable fun p : ℝ × LiftState Torus => r15TileUnitCoord F k β (1 / 128) p.1 θ p.2 := by
  have hinv : ∀ i j, Measurable fun D => r15TagUInv β D θ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [r15TagUInv, Matrix.det_fin_two, adj2, r15TagU, r15TagWP, r15TagWQ, r15LD] <;>
      fun_prop
  have hx : Measurable fun p : ℝ × LiftState Torus => r15ValleyPhysCoord F k p.2 :=
    (measurable_r15ValleyPhysCoord F k).comp measurable_snd
  have hu (i : Fin 2) : Measurable fun p : ℝ × LiftState Torus =>
      (r15TagUInv β p.1 θ i 0 * (r15ValleyPhysCoord F k p.2).1 +
        r15TagUInv β p.1 θ i 1 * (r15ValleyPhysCoord F k p.2).2) / r15TileScale (1 / 128) p.1 :=
    (((hinv i 0).comp measurable_fst |>.mul hx.fst).add
      ((hinv i 1).comp measurable_fst |>.mul hx.snd)).div (meas_tileScale.comp measurable_fst)
  have ht (i : Fin 2) := (hu i).sub
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (hu i)))
  exact (ht 0).prodMk (ht 1)

set_option maxHeartbeats 400000 in
lemma measurable_r15MainArrayZ {C₂ k : ℝ} (SL : SectionStationaryLift h_mult b C F C₂ k)
    (β : ℝ) {m : ℕ} (hm : 0 < m) : Measurable (r15MainArrayZ SL β hm) := by
  let W := ℝ × ℝ × (Fin m → Fin m → LiftState Torus)
  have hh (i j : Fin m) : Measurable fun w : W => w.2.2 i j :=
    measurable_snd.snd.eval.eval
  have hθ := (measurable_r15TagOf SL β).comp (hh ⟨0, hm⟩ ⟨0, hm⟩)
  have ht : Measurable fun z : (ℝ × LiftState Torus) × R15Tag =>
      r15TileUnitCoord F k β (1 / 128) z.1.1 z.2 z.1.2 :=
    measurable_from_prod_countable_left fun θ => meas_tileCoord k β θ
  have ht' (i j : Fin m) := ht.comp ((measurable_fst.prodMk (hh i j)).prodMk hθ)
  have hr : Measurable fun z : ℝ × ℕ => dyadicRescale z.2 z.1 :=
    measurable_from_prod_countable_left measurable_dyadicRescale
  have hd := meas_offsetDepth.comp
    (show Measurable fun w : W => (w.1, w.2.1) from measurable_fst.prodMk measurable_snd.fst)
  refine measurable_pi_iff.mpr fun l => ?_
  dsimp only [r15MainArrayZ, arrayCoordAvg]
  split_ifs with hl
  · refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
    exact hr.comp ((ht' i ⟨l.val, hl⟩).fst.prodMk hd)
  · refine (Finset.measurable_sum _ fun j _ => ?_).div_const _
    exact hr.comp ((ht' ⟨l.val - m, by omega⟩ j).snd.prodMk hd)

/-! ## Stage coordinates and the coupling interface -/

namespace AsymptoticMainArraySeq

variable (A : AsymptoticMainArraySeq L SD_all S)

/-- Full vector of column and row averages. -/
def posZ (n : ℕ) (w : MainOmega n) : Fin (2 * (n + 2)) → ℝ :=
  r15MainArrayZ (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n)) (Nat.succ_pos (n + 1)) w

/-- Column averages padded by zero outside the stage array. -/
def posU (n i : ℕ) (w : MainOmega n) : ℝ :=
  if h : i < n + 2 then A.posZ n w ⟨i, by omega⟩ else 0

/-- Row averages padded by zero outside the stage array. -/
def posV (n i : ℕ) (w : MainOmega n) : ℝ :=
  if h : i < n + 2 then A.posZ n w ⟨n + 2 + i, by omega⟩ else 0

lemma measurable_posZ (n : ℕ) : Measurable (A.posZ n) :=
  measurable_r15MainArrayZ _ _ _

lemma measurable_posU (n i : ℕ) : Measurable (A.posU n i) := by
  unfold posU
  split_ifs <;> first | exact (A.measurable_posZ n).eval | exact measurable_const

lemma measurable_posV (n i : ℕ) : Measurable (A.posV n i) := by
  unfold posV
  split_ifs <;> first | exact (A.measurable_posZ n).eval | exact measurable_const

end AsymptoticMainArraySeq

/-- A main cell and its offset, using the anchor for out-of-range indices. -/
def r15AnchorCell {n : ℕ} (i j : ℕ) (w : MainOmega n) : LiftState Torus × ℝ :=
  (w.2.2 (if h : i < n + 2 then ⟨i, h⟩ else 0) (if h : j < n + 2 then ⟨j, h⟩ else 0), w.2.1)

lemma measurable_r15AnchorCell (n i j : ℕ) : Measurable (r15AnchorCell (n := n) i j) :=
  measurable_snd.snd.eval.eval.prodMk measurable_snd.fst

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The coordinatewise almost-sure convergence data needed from the joint coupling. -/
structure AnchorPosLimit (A : AsymptoticMainArraySeq L SD_all S) (π : Measure Ω)
    (sub : ℕ → ℕ) (M : ∀ n, Ω → MainOmega (sub n)) (c : Ω → ℝ) (u v : ℕ → Ω → ℝ) : Prop where
  mono : StrictMono sub
  law : ∀ n, MeasurePreserving (M n) π (A.mainLaw (sub n))
  meas_c : Measurable c
  meas_u : ∀ i, Measurable (u i)
  meas_v : ∀ i, Measurable (v i)
  lim_c : ∀ᵐ ω ∂π, Tendsto (fun n => r15MainC (M n ω)) atTop (𝓝 (c ω))
  lim_u : ∀ i, ∀ᵐ ω ∂π, Tendsto (fun n => A.posU (sub n) i (M n ω)) atTop (𝓝 (u i ω))
  lim_v : ∀ i, ∀ᵐ ω ∂π, Tendsto (fun n => A.posV (sub n) i (M n ω)) atTop (𝓝 (v i ω))

end

end SmallParameterStandardMap.TwoPeak.R18
