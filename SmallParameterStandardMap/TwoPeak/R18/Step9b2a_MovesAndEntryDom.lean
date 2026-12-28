module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b1_PrelimitMainArray

@[expose] public section

/-!
# `R18` Step 9b2: Explicit Move Parameters & Multi-Band Asymptotic Main Array (`R15` L197, `R16` Part 1 & Part 3)

1. `r15RowTMove`, `r15ColSMove`, `r15RowTMove_spec`, `r15ColSMove_spec`: explicit measurable
   row `P`-move and rounded column `Q`-move parameters satisfying exact `P`-displacement,
   `≤ exp (-196 * D_band)` rounded `Q`-displacement (by orthogonal projection optimality onto
   unit axis `unitSectorAxis θ.s_Q`), and uniform `≤ 32 * r15SlopeBound` proximity to the
   rescaled cell averages `c_x * (Z_c - Z_0)` and `c_x * (Z_{m + r} - Z_m)`.
2. `r15_multiband_dyadicLaw_family`: sums `r15_band_dyadicLaw_family_bound` over `b ∈ Ico b_min B_max`
   with `∑_b 2^b * m_{2^b} ≤ (valleyMeas SL D univ).toReal`, yielding uniform `W_K ≤ 5 * vol_tot`
   and `W_def → 0` bounds for `r13_shared_label_dyadic_rectangles`.
3. `r15MainArray_entry_dom` & `r15MainArray_scaled_entry_dom`: exact entry marginal domination
   by `Z_act⁻¹ • valleyMeas SL D` at both `x_off` and `(99 / 100) * x_off`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Explicit Measurable Row `P`-Move & Column `Q`-Move Parameters -/

/-- Explicit measurable row `P`-move parameter `t_move` (`R15`, `R16`, `TwoPeakArrayRealization` L2163–2168). -/
def r15RowTMove {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag)
    (x₀ x' : LiftState Torus) (x_off : ℝ) : ℝ :=
  let P := valleyPDate (SL.H x₀) x₀.2.2
  let d_P := det2 (x₀.2.1 P) (unitSectorAxis θ.s_P)
  Real.exp x_off * (d_P * Real.exp (SL.H x₀ P) *
    ((signedAxisCoord F k_s θ.s_P (x'.1 P)).1 - (signedAxisCoord F k_s θ.s_P (x₀.1 P)).1))

/-- Explicit measurable rounded column `Q`-move parameter `s_move` (`R15`, `R16`, `TwoPeakArrayRealization` L2172–2178),
defined by exact orthogonal projection of the wrapped chart difference onto `unitSectorAxis θ.s_Q`. -/
def r15ColSMove {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag)
    (x₀ x' : LiftState Torus) (x_off : ℝ) : ℝ :=
  let Q := θ.tQ
  let d_Q := det2 (x₀.2.1 Q) (unitSectorAxis θ.s_Q)
  let δ := (signedAxisCoord F k_s θ.s_Q (x'.1 Q)).1 - (signedAxisCoord F k_s θ.s_Q (x₀.1 Q)).1
  let δ_wrap := δ - (Int.floor (δ + 1 / 2) : ℝ)
  Real.exp x_off * (d_Q * Real.exp (SL.H x₀ Q) * δ_wrap)

lemma r15RowTMove_self {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag)
    (x₀ : LiftState Torus) (x_off : ℝ) :
    r15RowTMove SL θ x₀ x₀ x_off = 0 := by
  simp [r15RowTMove]

lemma r15ColSMove_self {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag)
    (x₀ : LiftState Torus) (x_off : ℝ) :
    r15ColSMove SL θ x₀ x₀ x_off = 0 := by
  unfold r15ColSMove; dsimp only
  rw [sub_self, zero_add, Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩]
  simp

lemma measurable_r15RowTMove {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) :
    Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ =>
      r15RowTMove SL θ p.1.1 p.1.2 p.2 := by
  have hm_P : Measurable fun x : LiftState Torus => valleyPDate (SL.H x) x.2.2 := measurable_valleyPDate SL
  have hm_eval : ∀ (g : ℤ → LiftState Torus × LiftState Torus → ℝ),
      (∀ t : ℤ, Measurable (g t)) →
      Measurable fun q : LiftState Torus × LiftState Torus => g (valleyPDate (SL.H q.1) q.1.2.2) q := by
    intro g hg s hs
    have heq : (fun q : LiftState Torus × LiftState Torus => g (valleyPDate (SL.H q.1) q.1.2.2) q) ⁻¹' s =
        ⋃ t : ℤ, (fun q : LiftState Torus × LiftState Torus => valleyPDate (SL.H q.1) q.1.2.2) ⁻¹' {t} ∩ g t ⁻¹' s := by
      ext q; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun t =>
      ((hm_P.comp measurable_fst) (measurableSet_singleton t)).inter (hg t hs)
  have hm_dP : Measurable fun q : LiftState Torus × LiftState Torus =>
      det2 (q.1.2.1 (valleyPDate (SL.H q.1) q.1.2.2)) (unitSectorAxis θ.s_P) :=
    hm_eval (fun t q => det2 (q.1.2.1 t) (unitSectorAxis θ.s_P)) fun t => by
      have he : Measurable fun q : LiftState Torus × LiftState Torus => q.1.2.1 t :=
        (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
      unfold det2; exact (he.fst.mul measurable_const).sub (he.snd.mul measurable_const)
  have hm_HP : Measurable fun q : LiftState Torus × LiftState Torus =>
      SL.H q.1 (valleyPDate (SL.H q.1) q.1.2.2) :=
    hm_eval (fun t q => SL.H q.1 t) fun t => (SL.measurable_H t).comp measurable_fst
  have hm_y1 : Measurable fun q : LiftState Torus × LiftState Torus =>
      (signedAxisCoord F k_s θ.s_P (q.2.1 (valleyPDate (SL.H q.1) q.1.2.2))).1 :=
    hm_eval (fun t q => (signedAxisCoord F k_s θ.s_P (q.2.1 t)).1) fun t =>
      (measurable_signedAxisCoord F k_s θ.s_P).fst.comp
        ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp (measurable_fst.comp measurable_snd))
  have hm_y0 : Measurable fun q : LiftState Torus × LiftState Torus =>
      (signedAxisCoord F k_s θ.s_P (q.1.1 (valleyPDate (SL.H q.1) q.1.2.2))).1 :=
    hm_eval (fun t q => (signedAxisCoord F k_s θ.s_P (q.1.1 t)).1) fun t =>
      (measurable_signedAxisCoord F k_s θ.s_P).fst.comp
        ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp (measurable_fst.comp measurable_fst))
  unfold r15RowTMove
  exact (Real.measurable_exp.comp measurable_snd).mul
    (((hm_dP.comp measurable_fst).mul (Real.measurable_exp.comp (hm_HP.comp measurable_fst))).mul
      ((hm_y1.comp measurable_fst).sub (hm_y0.comp measurable_fst)))

lemma measurable_r15ColSMove {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) :
    Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ =>
      r15ColSMove SL θ p.1.1 p.1.2 p.2 := by
  have hm_e : Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ => p.1.1.2.1 θ.tQ :=
    (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) θ.tQ).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hm_dQ : Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ =>
      det2 (p.1.1.2.1 θ.tQ) (unitSectorAxis θ.s_Q) := by
    unfold det2; exact (hm_e.fst.mul measurable_const).sub (hm_e.snd.mul measurable_const)
  have hm_HQ : Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ => SL.H p.1.1 θ.tQ :=
    (SL.measurable_H θ.tQ).comp (measurable_fst.comp measurable_fst)
  have hm_y1 : Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ =>
      (signedAxisCoord F k_s θ.s_Q (p.1.2.1 θ.tQ)).1 :=
    (measurable_signedAxisCoord F k_s θ.s_Q).fst.comp
      ((measurable_pi_apply (X := fun _ : ℤ => Torus) θ.tQ).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hm_y0 : Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ =>
      (signedAxisCoord F k_s θ.s_Q (p.1.1.1 θ.tQ)).1 :=
    (measurable_signedAxisCoord F k_s θ.s_Q).fst.comp
      ((measurable_pi_apply (X := fun _ : ℤ => Torus) θ.tQ).comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have hm_δ : Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ =>
      (signedAxisCoord F k_s θ.s_Q (p.1.2.1 θ.tQ)).1 - (signedAxisCoord F k_s θ.s_Q (p.1.1.1 θ.tQ)).1 :=
    hm_y1.sub hm_y0
  have hm_wrap : Measurable fun p : (LiftState Torus × LiftState Torus) × ℝ =>
      ((signedAxisCoord F k_s θ.s_Q (p.1.2.1 θ.tQ)).1 - (signedAxisCoord F k_s θ.s_Q (p.1.1.1 θ.tQ)).1) -
        (Int.floor (((signedAxisCoord F k_s θ.s_Q (p.1.2.1 θ.tQ)).1 -
          (signedAxisCoord F k_s θ.s_Q (p.1.1.1 θ.tQ)).1) + 1 / 2) : ℝ) :=
    hm_δ.sub ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (hm_δ.add measurable_const)))
  unfold r15ColSMove
  exact (Real.measurable_exp.comp measurable_snd).mul ((hm_dQ.mul (Real.measurable_exp.comp hm_HQ)).mul hm_wrap)

/-- Exact row `P`-move displacement identity and `≤ 20 * ζ_D` proximity to `c_x * (Z_c - Z_0)`. -/
theorem r15RowTMove_spec {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β D_band x_off : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    (hx_lo : (1 / 32 : ℝ) * D_band < x_off) (hx_hi : x_off < 2 * D_band)
    {θ : R15Tag} {x₀ x' : LiftState Torus}
    (hx₀ : x₀ ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hx' : x' ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDb₀ : dyadicBand (valleySmallerRise (SL.H x₀) x₀.2.2).toReal = D_band)
    (hDb' : dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_band)
    (hθ₀ : r15TagOf SL β x₀ = θ) (hθ' : r15TagOf SL β x' = θ)
    (hR_eq : r15RowLabelOf SL (1 / 128) D_band θ x₀ = r15RowLabelOf SL (1 / 128) D_band θ x')
    (hT_eq : r15TileIdx F k_s β (1 / 128) D_band θ x' = r15TileIdx F k_s β (1 / 128) D_band θ x₀)
    (hsq_eq : dyadicCell (r15OffsetDepth D_band x_off) (r15TileUnitCoord F k_s β (1 / 128) D_band θ x').1 =
      dyadicCell (r15OffsetDepth D_band x_off) (r15TileUnitCoord F k_s β (1 / 128) D_band θ x₀).1)
    {Z_0 Z_c : ℝ}
    (hZ0 : |dyadicRescale (r15OffsetDepth D_band x_off) (r15TileUnitCoord F k_s β (1 / 128) D_band θ x₀).1 - Z_0| ≤
      4 * r15SlopeBound β a_ref D_band)
    (hZc : |dyadicRescale (r15OffsetDepth D_band x_off) (r15TileUnitCoord F k_s β (1 / 128) D_band θ x').1 - Z_c| ≤
      4 * r15SlopeBound β a_ref D_band) :
    let P := valleyPDate (SL.H x₀) x₀.2.2
    let t_mv := r15RowTMove SL θ x₀ x' x_off
    valleyPDate (SL.H x') x'.2.2 = P ∧
    (F.sec k_s).sheet (x'.1 P) = (F.sec k_s).sheet (x₀.1 P) ∧
    (∃ m_turn : ℤ,
      let dP := det2 (x₀.2.1 P) (unitSectorAxis θ.s_P)
      let disp := (Real.exp (-(SL.H x₀ P) - x_off) * t_mv / dP) • unitSectorAxis θ.s_P
      (F.phaseLift k_s (x'.1 P) + (m_turn : ℝ) - F.phaseLift k_s (x₀.1 P),
       (F.sec k_s).energy (x'.1 P) - (F.sec k_s).energy (x₀.1 P)) = disp) ∧
    |t_mv - r15OffsetC D_band x_off * (Z_c - Z_0)| ≤ 20 * r15SlopeBound β a_ref D_band := by
  intro P t_mv
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hrow := r15_row_fiber_tile_count_and_slope hD hB0 hB_step hB_avoid hCB6 hCT2 hL2 ha hd_nn hd_le hρ
    hβ_pos hβ_small hβ_arm (le_rfl : (1 / 128 : ℝ) ≤ 1 / 128) hW1 hGD htri_all hDb_row
    hx₀ hx' hDb₀ hDb' hθ₀ hθ' hR_eq
  dsimp only at hrow
  have hP_eq : valleyPDate (SL.H x') x'.2.2 = P := hrow.1
  have hsh_eq : (F.sec k_s).sheet (x'.1 P) = (F.sec k_s).sheet (x₀.1 P) := by
    have h1 : (F.sec k_s).sheet (x'.1 (valleyPDate (SL.H x') x'.2.2)) = θ.sh_P := congrArg R15Tag.sh_P hθ'
    have h0 : (F.sec k_s).sheet (x₀.1 P) = θ.sh_P := congrArg R15Tag.sh_P hθ₀
    rw [hP_eq] at h1; exact h1.trans h0.symm
  have hdP_pos : 0 < det2 (x₀.2.1 P) (unitSectorAxis θ.s_P) := by
    have hsP_eq : signedPeakSector (x₀.2.1 P) = θ.s_P := congrArg R15Tag.s_P hθ₀
    have hcons_x₀ : IsConsistentSectionOrbit F k_s x₀.1 (SL.H x₀) x₀.2.1 :=
      isConsistentSectionOrbit_of_lowerPair SL hx₀.1.2.2.2.2.2.2.1.2.2.2.2.1
    have he1 : normSq2 (x₀.2.1 P) = 1 := by
      have hn1 := (hcons_x₀.2 P).2.2.2.2.1
      have hsq := congrArg (· ^ 2) hn1
      rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
    rw [← hsP_eq]
    have hrt_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    linarith [(signedPeakSector_spec he1).2.1, hrt_pos]
  have htrans_eq : (signedAxisCoord F k_s θ.s_P (x'.1 P)).2 = (signedAxisCoord F k_s θ.s_P (x₀.1 P)).2 := by
    have h := congrArg (Prod.snd ∘ Prod.snd) hR_eq
    dsimp only [r15RowLabelOf] at h; rw [hP_eq] at h; exact h.symm
  have hdisp : ∃ m_turn : ℤ,
      let dP := det2 (x₀.2.1 P) (unitSectorAxis θ.s_P)
      let disp := (Real.exp (-(SL.H x₀ P) - x_off) * t_mv / dP) • unitSectorAxis θ.s_P
      (F.phaseLift k_s (x'.1 P) + (m_turn : ℝ) - F.phaseLift k_s (x₀.1 P),
       (F.sec k_s).energy (x'.1 P) - (F.sec k_s).energy (x₀.1 P)) = disp := by
    refine ⟨0, ?_⟩
    dsimp only
    have hcoeff : Real.exp (-(SL.H x₀ P) - x_off) * t_mv / det2 (x₀.2.1 P) (unitSectorAxis θ.s_P) =
        (signedAxisCoord F k_s θ.s_P (x'.1 P)).1 - (signedAxisCoord F k_s θ.s_P (x₀.1 P)).1 := by
      dsimp only [t_mv, r15RowTMove]
      change Real.exp (-(SL.H x₀ P) - x_off) *
          (Real.exp x_off * (det2 (x₀.2.1 P) (unitSectorAxis θ.s_P) * Real.exp (SL.H x₀ P) *
            ((signedAxisCoord F k_s θ.s_P (x'.1 P)).1 - (signedAxisCoord F k_s θ.s_P (x₀.1 P)).1))) /
          det2 (x₀.2.1 P) (unitSectorAxis θ.s_P) =
        (signedAxisCoord F k_s θ.s_P (x'.1 P)).1 - (signedAxisCoord F k_s θ.s_P (x₀.1 P)).1
      have hexp : Real.exp (-(SL.H x₀ P) - x_off) * Real.exp x_off * Real.exp (SL.H x₀ P) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
      have hdne := hdP_pos.ne'
      field_simp [hdne]
      rw [hexp, one_mul]
    rw [hcoeff]
    have hsd := signedAxisCoord_displacement (F := F) (k := k_s) θ.s_P htrans_eq
    simpa only [Int.cast_zero, add_zero] using hsd
  refine ⟨hP_eq, hsh_eq, hdisp, ?_⟩
  -- Proximity `|t_mv - c_x * (Z_c - Z_0)| ≤ 20 * ζ_D`
  set n_x := r15OffsetDepth D_band x_off
  set c_x := r15OffsetC D_band x_off
  set d_tile := r15TileScale (1 / 128) D_band
  set ζ_D := r15SlopeBound β a_ref D_band
  have hd_pos : 0 < d_tile := r15TileScale_pos _ _
  have hc_sp := r15OffsetDepth_spec (by linarith only [hDb12]) hx_lo hx_hi
  have hc_lo : 1 ≤ c_x := hc_sp.2.1
  have hc_hi : c_x < 2 := hc_sp.2.2.1
  have hsl := (hrow.2.2.2.2 hT_eq).1
  set u0 := r15ValleyUCoord F k_s β D_band θ x₀
  set u1 := r15ValleyUCoord F k_s β D_band θ x'
  set w0 := (r15TileUnitCoord F k_s β (1 / 128) D_band θ x₀).1
  set w1 := (r15TileUnitCoord F k_s β (1 / 128) D_band θ x').1
  have hu_diff : u1.1 - u0.1 = d_tile * (w1 - w0) := by
    dsimp only [w1, w0, r15TileUnitCoord]
    rw [hT_eq, sub_sub_sub_cancel_right, ← sub_div, mul_div_cancel₀ _ hd_pos.ne']
  have hresc_diff : w1 - w0 = (2 : ℝ) ^ (-(n_x : ℤ)) * (dyadicRescale n_x w1 - dyadicRescale n_x w0) := by
    have hm0 := (r15TileUnitCoord_mem F k_s β (1 / 128) D_band θ x₀).1
    have hm1 := (r15TileUnitCoord_mem F k_s β (1 / 128) D_band θ x').1
    unfold dyadicRescale
    rw [hsq_eq, sub_sub_sub_cancel_right, ← mul_sub, ← mul_assoc, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n_x ≠ 0), one_mul]
  have hdu_eq : Real.exp x_off * (u1.1 - u0.1) = c_x * (dyadicRescale n_x w1 - dyadicRescale n_x w0) := by
    rw [hu_diff, hresc_diff]; dsimp only [c_x, r15OffsetC]; ring
  set s_raw := det2 (x₀.2.1 P) (unitSectorAxis θ.s_P) * Real.exp (SL.H x₀ P) *
    ((signedAxisCoord F k_s θ.s_P (x'.1 P)).1 - (signedAxisCoord F k_s θ.s_P (x₀.1 P)).1)
  have hdu_bd : |dyadicRescale n_x w1 - dyadicRescale n_x w0| ≤ 1 := by
    have h0 := dyadicRescale_mem_Icc (n := n_x) (x := w0) (by
      have := (r15TileUnitCoord_mem F k_s β (1 / 128) D_band θ x₀).1; exact ⟨this.1, this.2.le⟩)
    have h1 := dyadicRescale_mem_Icc (n := n_x) (x := w1) (by
      have := (r15TileUnitCoord_mem F k_s β (1 / 128) D_band θ x').1; exact ⟨this.1, this.2.le⟩)
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hs_le_du : |s_raw| ≤ (4 / 3 : ℝ) * |u1.1 - u0.1| := by
    have hζ4 : ζ_D ≤ 1 / 4 := hrow.2.2.1
    have htri := abs_sub_abs_le_abs_sub s_raw (u1.1 - u0.1)
    rw [abs_sub_comm s_raw (u1.1 - u0.1)] at htri
    nlinarith [hsl, hζ4, abs_nonneg s_raw]
  have herr1 : |t_mv - c_x * (dyadicRescale n_x w1 - dyadicRescale n_x w0)| ≤ (8 / 3 : ℝ) * ζ_D := by
    rw [← hdu_eq]
    change |Real.exp x_off * s_raw - Real.exp x_off * (u1.1 - u0.1)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    have hmul := mul_le_mul_of_nonneg_left (hsl.trans (mul_le_mul_of_nonneg_left hs_le_du (r15SlopeBound_pos _ _ _).le))
      (Real.exp_pos x_off).le
    have hdu_exp : Real.exp x_off * |u1.1 - u0.1| ≤ 2 := by
      rw [← abs_of_pos (Real.exp_pos x_off), ← abs_mul, hdu_eq, abs_mul, abs_of_pos (by linarith only [hc_lo])]
      nlinarith only [hc_hi, hdu_bd, abs_nonneg (dyadicRescale n_x w1 - dyadicRescale n_x w0)]
    have hζ0 : 0 ≤ ζ_D := (r15SlopeBound_pos _ _ _).le
    calc Real.exp x_off * |(u1.1 - u0.1) - s_raw|
        ≤ Real.exp x_off * (ζ_D * ((4 / 3 : ℝ) * |u1.1 - u0.1|)) := hmul
      _ = (4 / 3 : ℝ) * ζ_D * (Real.exp x_off * |u1.1 - u0.1|) := by ring
      _ ≤ (4 / 3 : ℝ) * ζ_D * 2 := mul_le_mul_of_nonneg_left hdu_exp (by positivity)
      _ = (8 / 3 : ℝ) * ζ_D := by ring
  have herr2 : |c_x * (dyadicRescale n_x w1 - dyadicRescale n_x w0) - c_x * (Z_c - Z_0)| ≤ 16 * ζ_D := by
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith only [hc_lo])]
    have hsub : |(dyadicRescale n_x w1 - dyadicRescale n_x w0) - (Z_c - Z_0)| ≤ 8 * ζ_D := by
      have heq : (dyadicRescale n_x w1 - dyadicRescale n_x w0) - (Z_c - Z_0) =
          (dyadicRescale n_x w1 - Z_c) - (dyadicRescale n_x w0 - Z_0) := by ring
      rw [heq]
      linarith [abs_sub (dyadicRescale n_x w1 - Z_c) (dyadicRescale n_x w0 - Z_0), hZc, hZ0]
    nlinarith only [hc_lo, hc_hi, hsub, r15SlopeBound_pos β a_ref D_band]
  have htri := abs_add_le (t_mv - c_x * (dyadicRescale n_x w1 - dyadicRescale n_x w0))
    (c_x * (dyadicRescale n_x w1 - dyadicRescale n_x w0) - c_x * (Z_c - Z_0))
  rw [sub_add_sub_cancel] at htri
  linarith [htri, herr1, herr2, r15SlopeBound_pos β a_ref D_band]

/-- Orthogonal projection optimality onto unit axis `unitSectorAxis s`: for any `Δ : ℝ × ℝ` and
any `a : ℝ`, projecting onto `unitSectorAxis s` achieves distance `≤ norm2 (Δ - a • unitSectorAxis s)`. -/
private lemma norm2_sub_axis_proj_le (s : Fin 4) (Δ : ℝ × ℝ) (a : ℝ) :
    let v := unitSectorAxis s
    let t := Δ.1 * v.1 + Δ.2 * v.2
    norm2 (Δ - t • v) ≤ norm2 (Δ - a • v) := by
  intro v t
  have hsq : normSq2 (Δ - t • v) ≤ normSq2 (Δ - a • v) := by
    fin_cases s <;> simp only [v, t, unitSectorAxis, normSq2, Prod.smul_mk, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, mul_one, mul_zero, mul_neg, add_zero, zero_add, sub_zero, sub_self, neg_neg] <;>
      nlinarith [sq_nonneg (Δ.1 - a), sq_nonneg (Δ.1 + a), sq_nonneg (Δ.2 - a), sq_nonneg (Δ.2 + a)]
  exact Real.sqrt_le_sqrt hsq

/-- Cauchy-Schwarz projection error along a cardinal unit sector axis. -/
private lemma dot_unitSectorAxis_sub_le (s : Fin 4) (Δ : ℝ × ℝ) (a : ℝ) :
    |(Δ.1 * (unitSectorAxis s).1 + Δ.2 * (unitSectorAxis s).2) - a| ≤ norm2 (Δ - a • unitSectorAxis s) := by
  have hsq : ((Δ.1 * (unitSectorAxis s).1 + Δ.2 * (unitSectorAxis s).2) - a) ^ 2 ≤
      normSq2 (Δ - a • unitSectorAxis s) := by
    fin_cases s <;> simp only [unitSectorAxis, normSq2, Prod.smul_mk, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, mul_one, mul_zero, mul_neg, add_zero, zero_add, sub_zero] <;>
      nlinarith [sq_nonneg Δ.1, sq_nonneg Δ.2, sq_nonneg (Δ.1 - a), sq_nonneg (Δ.1 + a),
        sq_nonneg (Δ.2 - a), sq_nonneg (Δ.2 + a)]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at hrt

/-- Integer shift identity between `(Δ.1 * v.1 + Δ.2 * v.2)` and active `signedAxisCoord` difference. -/
private lemma signedAxisCoord_dot_int_shift {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (s : Fin 4) (z₀ z' : Torus) (m_Q : ℤ) :
    ∃ k_int : ℤ,
      (F.phaseLift k_s z' + (m_Q : ℝ) - F.phaseLift k_s z₀) * (unitSectorAxis s).1 +
        ((F.sec k_s).energy z' - (F.sec k_s).energy z₀) * (unitSectorAxis s).2 =
      ((signedAxisCoord F k_s s z').1 - (signedAxisCoord F k_s s z₀).1) + (k_int : ℝ) := by
  fin_cases s
  · refine ⟨0, ?_⟩; simp [unitSectorAxis, signedAxisCoord, sheetActiveCoord, unitSectorSign]
  · refine ⟨0, ?_⟩; simp [unitSectorAxis, signedAxisCoord, sheetActiveCoord, unitSectorSign]; ring
  · refine ⟨-m_Q, ?_⟩; simp [unitSectorAxis, signedAxisCoord, sheetActiveCoord, unitSectorSign]; ring
  · refine ⟨m_Q, ?_⟩; simp [unitSectorAxis, signedAxisCoord, sheetActiveCoord, unitSectorSign]; ring

/-- Wrapping `δ - ⌊δ + 1/2⌋` recovers `y` whenever `y = δ + k` and `|y| < 1/2`. -/
private lemma wrap_half_eq_of_int_shift {δ y : ℝ} {k_int : ℤ}
    (hk : y = δ + (k_int : ℝ)) (hy : |y| < 1 / 2) :
    δ - (Int.floor (δ + 1 / 2) : ℝ) = y := by
  have hfl : Int.floor (δ + 1 / 2) = -k_int := by
    rw [Int.floor_eq_iff]; push_cast
    have habs := abs_lt.mp hy
    constructor <;> linarith only [hk, habs.1, habs.2]
  rw [hfl, Int.cast_neg, sub_neg_eq_add, hk]

/-- Pure arithmetic cancellation for `exp (-h - x) * (exp x * (d * exp h * y)) / d = y`. -/
private lemma exp_cancel_div {h x d y : ℝ} (hd : d ≠ 0) :
    Real.exp (-h - x) * (Real.exp x * (d * Real.exp h * y)) / d = y := by
  have hexp : Real.exp (-h - x) * Real.exp x * Real.exp h = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
  calc Real.exp (-h - x) * (Real.exp x * (d * Real.exp h * y)) / d
      = (Real.exp (-h - x) * Real.exp x * Real.exp h) * (y * d) / d := by ring
    _ = y * d / d := by rw [hexp, one_mul]
    _ = y := mul_div_cancel_right₀ y hd

/-- Pure arithmetic rewrite for `exp x * (d * exp h * y) - exp x * s`. -/
private lemma exp_sub_scaled_eq {h x d y s : ℝ} (hd : d ≠ 0) :
    Real.exp x * (d * Real.exp h * y) - Real.exp x * s =
      Real.exp x * d * Real.exp h * (y - s * (Real.exp (-h) / d)) := by
  have hexp : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp x * (d * Real.exp h * y) - Real.exp x * s
      = Real.exp x * d * Real.exp h * y - Real.exp x * s * (Real.exp h * Real.exp (-h)) * (d / d) := by
          rw [hexp, mul_one, div_self hd, mul_one]; ring
    _ = Real.exp x * d * Real.exp h * (y - s * (Real.exp (-h) / d)) := by ring

/-- Pure arithmetic proximity bound for `r15ColSMove_spec`. -/
private lemma r15ColSMove_prox_arith {s_mv s_Q x_off c_x du rw0 rw1 Z_m Z_mr ζ_D : ℝ}
    (hc_lo : 1 ≤ c_x) (hc_hi : c_x < 2) (hζ_pos : 0 < ζ_D) (hζ4 : ζ_D ≤ 1 / 4)
    (hs_diff : |s_mv - Real.exp x_off * s_Q| ≤ ζ_D)
    (hdu_eq : Real.exp x_off * du = c_x * (rw1 - rw0))
    (hdu_bd : |rw1 - rw0| ≤ 1)
    (hsQ_u : |du - s_Q| ≤ ζ_D * |s_Q|)
    (hZm : |rw0 - Z_m| ≤ 4 * ζ_D) (hZmr : |rw1 - Z_mr| ≤ 4 * ζ_D) :
    |s_mv - c_x * (Z_mr - Z_m)| ≤ 20 * ζ_D := by
  have hs_le_du : |s_Q| ≤ (4 / 3 : ℝ) * |du| := by
    have htri := abs_sub_abs_le_abs_sub s_Q du
    rw [abs_sub_comm s_Q du] at htri
    nlinarith only [htri, hsQ_u, hζ4, abs_nonneg s_Q]
  have herr1 : |Real.exp x_off * s_Q - c_x * (rw1 - rw0)| ≤ (8 / 3 : ℝ) * ζ_D := by
    rw [← hdu_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    have hmul := mul_le_mul_of_nonneg_left (hsQ_u.trans (mul_le_mul_of_nonneg_left hs_le_du hζ_pos.le))
      (Real.exp_pos x_off).le
    have hdu_exp : Real.exp x_off * |du| ≤ 2 := by
      rw [← abs_of_pos (Real.exp_pos x_off), ← abs_mul, hdu_eq, abs_mul, abs_of_pos (by linarith only [hc_lo])]
      nlinarith only [hc_hi, hdu_bd, abs_nonneg (rw1 - rw0)]
    calc Real.exp x_off * |du - s_Q|
        ≤ Real.exp x_off * (ζ_D * ((4 / 3 : ℝ) * |du|)) := hmul
      _ = (4 / 3 : ℝ) * ζ_D * (Real.exp x_off * |du|) := by ring
      _ ≤ (4 / 3 : ℝ) * ζ_D * 2 := mul_le_mul_of_nonneg_left hdu_exp (by positivity)
      _ = (8 / 3 : ℝ) * ζ_D := by ring
  have herr2 : |c_x * (rw1 - rw0) - c_x * (Z_mr - Z_m)| ≤ 16 * ζ_D := by
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith only [hc_lo])]
    have hsub : |(rw1 - rw0) - (Z_mr - Z_m)| ≤ 8 * ζ_D := by
      have heq : (rw1 - rw0) - (Z_mr - Z_m) = (rw1 - Z_mr) - (rw0 - Z_m) := by ring
      rw [heq]
      linarith only [abs_sub (rw1 - Z_mr) (rw0 - Z_m), hZmr, hZm]
    nlinarith only [hc_lo, hc_hi, hsub, hζ_pos]
  have htri1 := abs_add_le (s_mv - Real.exp x_off * s_Q)
    (Real.exp x_off * s_Q - c_x * (Z_mr - Z_m))
  rw [sub_add_sub_cancel] at htri1
  have htri2 := abs_add_le (Real.exp x_off * s_Q - c_x * (rw1 - rw0))
    (c_x * (rw1 - rw0) - c_x * (Z_mr - Z_m))
  rw [sub_add_sub_cancel] at htri2
  linarith only [htri1, htri2, hs_diff, herr1, herr2, hζ_pos]

/-- Pure real bound `r15SlopeBound β a_ref D_band ≤ 1 / 4` whenever `r15RowDepthThresh ≤ D_band`. -/
private lemma r15SlopeBound_le_quarter {C_B C_T d_shape a_ref β D_band : ℝ} {L_cut : ℕ}
    (ha : 1 < a_ref) (hβ_pos : 0 < β)
    (hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band) :
    r15SlopeBound β a_ref D_band ≤ 1 / 4 := by
  let ε : ℝ := armPropEps ((2 - (1 + 1 / a_ref)) / 4)
  have hε_pos : 0 < ε := by
    dsimp only [ε, armPropEps]
    have h1 : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha
    linarith
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_eps : 10240 / ε ≤ D_band := ((le_max_right _ _).trans (le_max_right _ _)).trans hDb_row
  have hεD : 20 ≤ ε * (D_band / 512) := by
    have h1 : 10240 ≤ D_band * ε := (div_le_iff₀ hε_pos).mp hDb_eps
    linarith
  have hexp_inv : ∀ t : ℝ, 12 ≤ t → Real.exp (-t) ≤ 1 / 12 := fun t ht => by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp t]
  have h1 : Real.exp (-(1 / 2 : ℝ) * r15LD β D_band) ≤ 1 / 12 := by
    rw [show -(1 / 2 : ℝ) * r15LD β D_band = -((1 / 2 : ℝ) * r15LD β D_band) by ring]
    apply hexp_inv
    unfold r15LD
    have hrt : (1000 : ℝ) ≤ Real.sqrt D_band := by
      rw [Real.le_sqrt (by norm_num) (by linarith only [hDb12])]; linarith only [hDb12]
    have hβD : 0 ≤ β * D_band := by positivity
    linarith
  have h2 : Real.exp (-ε * (D_band / 512)) ≤ 1 / 12 := by
    rw [show -ε * (D_band / 512) = -(ε * (D_band / 512)) by ring]
    exact hexp_inv _ (by linarith)
  have h3 : Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ 1 / 12 := by
    rw [show -(1 / 2000 : ℝ) * D_band = -((1 / 2000 : ℝ) * D_band) by ring]
    exact hexp_inv _ (by linarith only [hDb12])
  unfold r15SlopeBound
  linarith

/-- Pure displacement and `exp (-190 * D_band)` comparison for the wrapped `Q`-move projection. -/
private lemma r15ColSMove_disp_and_diff {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (s : Fin 4) (z₀ z' : Torus)
    {dQ hQ x_off D_band s_Q : ℝ} {m_Q : ℤ}
    (hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band) (hx_hi : x_off < 2 * D_band)
    (hdQ_lo : 1 / Real.sqrt 2 ≤ dQ) (hdQ_le1 : dQ ≤ 1)
    (hb₀_ge : D_band ≤ hQ) (hb₀_lt : hQ < 2 * D_band)
    (hsQ_bd : |s_Q| ≤ 4 * r15TileScale (1 / 128) D_band)
    (hm_Q : norm2 ((F.phaseLift k_s z' + (m_Q : ℝ) - F.phaseLift k_s z₀,
        (F.sec k_s).energy z' - (F.sec k_s).energy z₀) -
      (s_Q * (Real.exp (-hQ) / dQ)) • unitSectorAxis s) ≤ Real.exp (-196 * D_band)) :
    let δ := (signedAxisCoord F k_s s z').1 - (signedAxisCoord F k_s s z₀).1
    let s_mv := Real.exp x_off * (dQ * Real.exp hQ * (δ - (Int.floor (δ + 1 / 2) : ℝ)))
    (∃ m_turn : ℤ,
      norm2 ((F.phaseLift k_s z' + (m_turn : ℝ) - F.phaseLift k_s z₀,
        (F.sec k_s).energy z' - (F.sec k_s).energy z₀) -
        (Real.exp (-hQ - x_off) * s_mv / dQ) • unitSectorAxis s) ≤ Real.exp (-196 * D_band)) ∧
    |s_mv - Real.exp x_off * s_Q| ≤ Real.exp (-190 * D_band) := by
  intro δ s_mv
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hdQ_pos : 0 < dQ := by
    have hrt_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    linarith [hdQ_lo, hrt_pos]
  let Δ : ℝ × ℝ := (F.phaseLift k_s z' + (m_Q : ℝ) - F.phaseLift k_s z₀,
    (F.sec k_s).energy z' - (F.sec k_s).energy z₀)
  let v_Q := unitSectorAxis s
  let a_Q : ℝ := s_Q * (Real.exp (-hQ) / dQ)
  have haQ_small : |a_Q| ≤ 1 / 8 := by
    have hd_le1 : r15TileScale (1 / 128) D_band ≤ Real.exp (-(1 / 128 : ℝ) * D_band) :=
      (r15TileScale_bounds (by norm_num) hDb_pos.le).2
    have h1 : |s_Q| ≤ 4 * Real.exp (-(1 / 128 : ℝ) * D_band) := hsQ_bd.trans (by linarith)
    have h2 : Real.exp (-hQ) / dQ ≤ 2 * Real.exp (-D_band) := by
      rw [div_le_iff₀ hdQ_pos]
      have hrt2 : (1 : ℝ) ≤ 2 * (1 / Real.sqrt 2) := by
        have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        rw [mul_one_div, one_le_div (Real.sqrt_pos.mpr (by norm_num))]; exact hsq2.le
      calc Real.exp (-hQ) ≤ Real.exp (-D_band) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 2 * (1 / Real.sqrt 2) * Real.exp (-D_band) := by nlinarith [Real.exp_pos (-D_band)]
        _ ≤ 2 * Real.exp (-D_band) * dQ := by nlinarith [hdQ_lo, Real.exp_pos (-D_band)]
    rw [show a_Q = s_Q * (Real.exp (-hQ) / dQ) from rfl, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hdQ_pos)]
    calc |s_Q| * (Real.exp (-hQ) / dQ)
        ≤ (4 * Real.exp (-(1 / 128 : ℝ) * D_band)) * (2 * Real.exp (-D_band)) :=
          mul_le_mul h1 h2 (div_pos (Real.exp_pos _) hdQ_pos).le (by positivity)
      _ = 8 * Real.exp (-(129 / 128 : ℝ) * D_band) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          have h42 : (4 : ℝ) * 2 = 8 := by norm_num
          rw [h42]; congr 2; ring
      _ ≤ 1 / 8 := by
          have hexp : Real.exp ((129 / 128 : ℝ) * D_band) ≥ 64 := by
            have := Real.add_one_le_exp ((129 / 128 : ℝ) * D_band); linarith only [this, hDb12]
          rw [show -(129 / 128 : ℝ) * D_band = -((129 / 128 : ℝ) * D_band) by ring, Real.exp_neg,
            show 8 * (Real.exp ((129 / 128 : ℝ) * D_band))⁻¹ = 8 / Real.exp ((129 / 128 : ℝ) * D_band) from by ring,
            div_le_iff₀ (Real.exp_pos _)]
          linarith only [hexp]
  have hproj_close : |(Δ.1 * v_Q.1 + Δ.2 * v_Q.2) - a_Q| ≤ Real.exp (-196 * D_band) :=
    (dot_unitSectorAxis_sub_le s Δ a_Q).trans hm_Q
  have hdot_small : |Δ.1 * v_Q.1 + Δ.2 * v_Q.2| < 1 / 2 := by
    have he196 : Real.exp (-196 * D_band) ≤ 1 / 8 := by
      have := Real.add_one_le_exp (196 * D_band)
      rw [show -196 * D_band = -(196 * D_band) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith only [this, hDb12]
    have htri := abs_sub_abs_le_abs_sub (Δ.1 * v_Q.1 + Δ.2 * v_Q.2) a_Q
    linarith only [htri, hproj_close, haQ_small, he196]
  have hwrap_eq : δ - (Int.floor (δ + 1 / 2) : ℝ) = Δ.1 * v_Q.1 + Δ.2 * v_Q.2 := by
    obtain ⟨k_int, hk⟩ := signedAxisCoord_dot_int_shift F s z₀ z' m_Q
    exact wrap_half_eq_of_int_shift hk hdot_small
  refine ⟨⟨m_Q, ?_⟩, ?_⟩
  · have hcoeff : Real.exp (-hQ - x_off) * s_mv / dQ = Δ.1 * v_Q.1 + Δ.2 * v_Q.2 := by
      dsimp only [s_mv]; rw [hwrap_eq]; exact exp_cancel_div hdQ_pos.ne'
    rw [hcoeff]
    exact (norm2_sub_axis_proj_le s Δ a_Q).trans hm_Q
  · have hsmv_eq : s_mv - Real.exp x_off * s_Q =
        Real.exp x_off * dQ * Real.exp hQ * ((Δ.1 * v_Q.1 + Δ.2 * v_Q.2) - a_Q) := by
      dsimp only [s_mv, a_Q]; rw [hwrap_eq]; exact exp_sub_scaled_eq hdQ_pos.ne'
    rw [hsmv_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hdQ_pos, abs_of_pos (Real.exp_pos _)]
    calc Real.exp x_off * dQ * Real.exp hQ * |(Δ.1 * v_Q.1 + Δ.2 * v_Q.2) - a_Q|
        ≤ Real.exp (2 * D_band) * 1 * Real.exp (2 * D_band) * Real.exp (-196 * D_band) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hx_hi.le) hdQ_le1 hdQ_pos.le (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr hb₀_lt.le) (Real.exp_pos _).le (by positivity)) hproj_close (abs_nonneg _) (by positivity)
      _ = Real.exp (-192 * D_band) := by rw [mul_one, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-190 * D_band) := Real.exp_le_exp.mpr (by linarith only [hDb12])

/-- Rounded column `Q`-move displacement bound (`≤ exp (-196 * D_band)`) and `≤ 20 * ζ_D` proximity
to `c_x * (Z_{m + r} - Z_m)`. -/
theorem r15ColSMove_spec {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β D_band x_off : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (_hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_col : r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    (hx_lo : (1 / 32 : ℝ) * D_band < x_off) (hx_hi : x_off < 2 * D_band)
    {θ : R15Tag} {x₀ x' : LiftState Torus}
    (hx₀ : x₀ ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hx' : x' ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDb₀ : dyadicBand (valleySmallerRise (SL.H x₀) x₀.2.2).toReal = D_band)
    (hDb' : dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_band)
    (hθ₀ : r15TagOf SL β x₀ = θ) (hθ' : r15TagOf SL β x' = θ)
    (hT_eq : r15TileIdx F k_s β (1 / 128) D_band θ x' = r15TileIdx F k_s β (1 / 128) D_band θ x₀)
    (hC_eq : r15ColLabelOf SD SL β (1 / 128) D_band θ x' = r15ColLabelOf SD SL β (1 / 128) D_band θ x₀)
    (hsq_eq : dyadicCell (r15OffsetDepth D_band x_off) (r15TileUnitCoord F k_s β (1 / 128) D_band θ x').2 =
      dyadicCell (r15OffsetDepth D_band x_off) (r15TileUnitCoord F k_s β (1 / 128) D_band θ x₀).2)
    {Z_m Z_mr : ℝ}
    (hZm : |dyadicRescale (r15OffsetDepth D_band x_off) (r15TileUnitCoord F k_s β (1 / 128) D_band θ x₀).2 - Z_m| ≤
      4 * r15SlopeBound β a_ref D_band)
    (hZmr : |dyadicRescale (r15OffsetDepth D_band x_off) (r15TileUnitCoord F k_s β (1 / 128) D_band θ x').2 - Z_mr| ≤
      4 * r15SlopeBound β a_ref D_band) :
    let Q := θ.tQ
    let s_mv := r15ColSMove SL θ x₀ x' x_off
    valleyQDate (SL.H x') x'.2.2 = Q ∧
    (F.sec k_s).sheet (x'.1 Q) = (F.sec k_s).sheet (x₀.1 Q) ∧
    (∃ m_turn : ℤ,
      let dQ := det2 (x₀.2.1 Q) (unitSectorAxis θ.s_Q)
      let disp := (Real.exp (-(SL.H x₀ Q) - x_off) * s_mv / dQ) • unitSectorAxis θ.s_Q
      norm2 ((F.phaseLift k_s (x'.1 Q) + (m_turn : ℝ) - F.phaseLift k_s (x₀.1 Q),
       (F.sec k_s).energy (x'.1 Q) - (F.sec k_s).energy (x₀.1 Q)) - disp) ≤
        Real.exp (-196 * D_band)) ∧
    |s_mv - r15OffsetC D_band x_off * (Z_mr - Z_m)| ≤ 20 * r15SlopeBound β a_ref D_band := by
  intro Q s_mv
  have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (le_max_left _ _).trans hDb_col
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hcol := r15_col_fiber_slope_and_Q_lift hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ
    hβ_pos hβ_small (le_rfl : (1 / 128 : ℝ) ≤ 1 / 128) (by norm_num) hW1 hGD htri_all hDb_col
    hx₀ hx' hDb₀ hDb' hθ₀ hθ' hT_eq hC_eq
  dsimp only at hcol
  have hQ₀ : valleyQDate (SL.H x₀) x₀.2.2 = Q := congrArg R15Tag.tQ hθ₀
  have hQ' : valleyQDate (SL.H x') x'.2.2 = Q := hcol.1
  have hsh_eq : (F.sec k_s).sheet (x'.1 Q) = (F.sec k_s).sheet (x₀.1 Q) := by
    have h1 : (F.sec k_s).sheet (x'.1 (valleyQDate (SL.H x') x'.2.2)) = θ.sh_Q := congrArg R15Tag.sh_Q hθ'
    have h0 : (F.sec k_s).sheet (x₀.1 (valleyQDate (SL.H x₀) x₀.2.2)) = θ.sh_Q := congrArg R15Tag.sh_Q hθ₀
    rw [hQ'] at h1; rw [hQ₀] at h0; exact h1.trans h0.symm
  have hcons_x₀ : IsConsistentSectionOrbit F k_s x₀.1 (SL.H x₀) x₀.2.1 :=
    isConsistentSectionOrbit_of_lowerPair SL hx₀.1.2.2.2.2.2.2.1.2.2.2.2.1
  have he1_Q_norm : norm2 (x₀.2.1 Q) = 1 := (hcons_x₀.2 Q).2.2.2.2.1
  have he1_Q : normSq2 (x₀.2.1 Q) = 1 := by
    have hsq := congrArg (· ^ 2) he1_Q_norm
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
  have hdQ_lo : 1 / Real.sqrt 2 ≤ det2 (x₀.2.1 Q) (unitSectorAxis θ.s_Q) := by
    have hsQ_eq : signedPeakSector (x₀.2.1 Q) = θ.s_Q := by
      have := congrArg R15Tag.s_Q hθ₀; dsimp only [r15TagOf] at this; rwa [hQ₀] at this
    rw [← hsQ_eq]; exact (signedPeakSector_spec he1_Q).2.1
  have hdQ_pos : 0 < det2 (x₀.2.1 Q) (unitSectorAxis θ.s_Q) := by
    have hrt_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    linarith [hdQ_lo, hrt_pos]
  have hdQ_le1 : det2 (x₀.2.1 Q) (unitSectorAxis θ.s_Q) ≤ 1 := by
    have hv1 : normSq2 (unitSectorAxis θ.s_Q) = 1 := by
      have hsq := congrArg (· ^ 2) (norm2_unitSectorAxis θ.s_Q)
      rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
    have hsq : (det2 (x₀.2.1 Q) (unitSectorAxis θ.s_Q)) ^ 2 ≤ normSq2 (x₀.2.1 Q) * normSq2 (unitSectorAxis θ.s_Q) := by
      unfold det2 normSq2; nlinarith [sq_nonneg ((x₀.2.1 Q).1 * (unitSectorAxis θ.s_Q).1 + (x₀.2.1 Q).2 * (unitSectorAxis θ.s_Q).2)]
    rw [he1_Q, hv1, mul_one] at hsq
    nlinarith [hdQ_pos]
  obtain ⟨s_Q, hsQ_bd, hsQ_u, m_Q, hm_Q⟩ := hcol.2.2
  have hHQ_eq : SL.H x₀ Q = (valleySmallerRise (SL.H x₀) x₀.2.2).toReal := by
    rw [← hQ₀]
    exact (valley_H_Q_eq_and_nonneg_H_P SL hx₀.1.1 (lt_of_le_of_lt bot_le hx₀.1.2.1) hx₀.1.2.2.1).1
  have hb₀_ge : D_band ≤ SL.H x₀ Q := by
    rw [hHQ_eq]
    have hb1 : 1 ≤ (valleySmallerRise (SL.H x₀) x₀.2.2).toReal := by
      have h1 := ENNReal.toReal_mono hx₀.1.2.2.1.ne hx₀.1.2.1.le
      rw [ENNReal.toReal_ofReal (by linarith [le_max_right D 100])] at h1
      linarith [le_max_right D 100]
    have hsp := dyadicBand_spec hb1; rw [hDb₀] at hsp; exact hsp.2.1
  have hb₀_lt : SL.H x₀ Q < 2 * D_band := by
    rw [hHQ_eq]
    have hb1 : 1 ≤ (valleySmallerRise (SL.H x₀) x₀.2.2).toReal := by
      have h1 := ENNReal.toReal_mono hx₀.1.2.2.1.ne hx₀.1.2.1.le
      rw [ENNReal.toReal_ofReal (by linarith [le_max_right D 100])] at h1
      linarith [le_max_right D 100]
    have hsp := dyadicBand_spec hb1; rw [hDb₀] at hsp; exact hsp.2.2.1
  have hswQ : s_Q • r15QWVec SL θ x₀ = (s_Q * (Real.exp (-(SL.H x₀ Q)) / det2 (x₀.2.1 Q) (unitSectorAxis θ.s_Q))) • unitSectorAxis θ.s_Q := by
    unfold r15QWVec; dsimp only; rw [smul_smul]
  rw [hswQ] at hm_Q
  have hdd := r15ColSMove_disp_and_diff F θ.s_Q (x₀.1 Q) (x'.1 Q) hDb12 hx_hi hdQ_lo hdQ_le1 hb₀_ge hb₀_lt hsQ_bd hm_Q
  refine ⟨hQ', hsh_eq, hdd.1, ?_⟩
  -- Proximity `|s_mv - c_x * (Z_mr - Z_m)| ≤ 20 * ζ_D`
  set n_x := r15OffsetDepth D_band x_off
  set c_x := r15OffsetC D_band x_off
  set d_tile := r15TileScale (1 / 128) D_band
  set ζ_D := r15SlopeBound β a_ref D_band
  have hd_pos : 0 < d_tile := r15TileScale_pos _ _
  have hc_sp := r15OffsetDepth_spec (by linarith only [hDb12]) hx_lo hx_hi
  have hc_lo : 1 ≤ c_x := hc_sp.2.1
  have hc_hi : c_x < 2 := hc_sp.2.2.1
  have hs_diff : |s_mv - Real.exp x_off * s_Q| ≤ Real.exp (-190 * D_band) := hdd.2
  have he190_le : Real.exp (-190 * D_band) ≤ ζ_D := by
    have hlo : Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ ζ_D := by
      unfold ζ_D r15SlopeBound
      linarith [Real.exp_pos (-(1 / 2 : ℝ) * r15LD β D_band),
        Real.exp_pos (-armPropEps ((2 - (1 + 1 / a_ref)) / 4) * (D_band / 512))]
    exact (Real.exp_le_exp.mpr (by linarith only [hDb12])).trans hlo
  set u0 := r15ValleyUCoord F k_s β D_band θ x₀
  set u1 := r15ValleyUCoord F k_s β D_band θ x'
  set w0 := (r15TileUnitCoord F k_s β (1 / 128) D_band θ x₀).2
  set w1 := (r15TileUnitCoord F k_s β (1 / 128) D_band θ x').2
  have hu_diff : u1.2 - u0.2 = d_tile * (w1 - w0) := by
    dsimp only [w1, w0, r15TileUnitCoord]
    rw [hT_eq, sub_sub_sub_cancel_right, ← sub_div, mul_div_cancel₀ _ hd_pos.ne']
  have hresc_diff : w1 - w0 = (2 : ℝ) ^ (-(n_x : ℤ)) * (dyadicRescale n_x w1 - dyadicRescale n_x w0) := by
    unfold dyadicRescale
    rw [hsq_eq, sub_sub_sub_cancel_right, ← mul_sub, ← mul_assoc, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n_x ≠ 0), one_mul]
  have hdu_eq : Real.exp x_off * (u1.2 - u0.2) = c_x * (dyadicRescale n_x w1 - dyadicRescale n_x w0) := by
    rw [hu_diff, hresc_diff]; dsimp only [c_x, r15OffsetC]; ring
  have hdu_bd : |dyadicRescale n_x w1 - dyadicRescale n_x w0| ≤ 1 := by
    have h0 := dyadicRescale_mem_Icc (n := n_x) (x := w0) (by
      have := (r15TileUnitCoord_mem F k_s β (1 / 128) D_band θ x₀).2; exact ⟨this.1, this.2.le⟩)
    have h1 := dyadicRescale_mem_Icc (n := n_x) (x := w1) (by
      have := (r15TileUnitCoord_mem F k_s β (1 / 128) D_band θ x').2; exact ⟨this.1, this.2.le⟩)
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hζ4 : ζ_D ≤ 1 / 4 := r15SlopeBound_le_quarter ha hβ_pos hDb_row
  exact r15ColSMove_prox_arith hc_lo hc_hi (r15SlopeBound_pos _ _ _) hζ4
    (hs_diff.trans he190_le) hdu_eq hdu_bd hsQ_u hZm hZmr

/-! ## 2. Entry Marginal Domination at `x_off` & `(99/100) * x_off` and Multi-Band `R13` Family -/

/-- Exact entry marginal domination of `r15StageMainArrayLaw` by `valleyMeas SL D` at both
`x_off` and `X_off = (99 / 100) * x_off` (by linear scaling of Lebesgue measure). -/
lemma r15StageMainArray_entry_dom {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {D β : ℝ}
    {Sel : Set (LiftState Torus)} {J m : ℕ}
    {I_act : Finset R15BandTileIdx}
    {L_fam : R15BandTileIdx → DyadicLawData (LiftState Torus) R15RowLabel ℤ}
    (hdom_sub : (⋃ idx ∈ I_act, r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) ⊆
      { q : LiftState Torus × ℝ | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧
        0 < q.2 ∧ ENNReal.ofReal q.2 < valleySmallerRise (SL.H q.1) q.1.2.2 })
    (hmarg : ∀ i j : Fin m,
      (r15StageMainArrayLaw SL β Sel J m I_act L_fam).map (fun ω => (ω.2.2 i j, ω.2.1)) =
        (∑ idx ∈ I_act, SL.ν (r15BandTileSlice SL β Sel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1))⁻¹ •
          (SL.ν.prod volume).restrict
            (⋃ idx ∈ I_act, r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1))
    (i j : Fin m) {E : Set (LiftState Torus × ℝ)} (hE : MeasurableSet E) :
    let Z_act : ℝ≥0∞ := ∑ idx ∈ I_act,
      SL.ν (r15BandTileSlice SL β Sel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)
    let Λ := r15StageMainArrayLaw SL β Sel J m I_act L_fam
    Λ { ω | (ω.2.2 i j, ω.2.1) ∈ E } ≤ Z_act⁻¹ * valleyMeas SL D E ∧
    Λ { ω | (ω.2.2 i j, (99 / 100 : ℝ) * ω.2.1) ∈ E } ≤
      ENNReal.ofReal (100 / 99) * Z_act⁻¹ * valleyMeas SL D E := by
  intro Z_act Λ
  have := SL.isProb
  let Dom := ⋃ idx ∈ I_act, r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1
  have hm_ev : Measurable fun ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus) => (ω.2.2 i j, ω.2.1) := by fun_prop
  have h1 : Λ { ω | (ω.2.2 i j, ω.2.1) ∈ E } ≤ Z_act⁻¹ * valleyMeas SL D E := by
    have hpre : Λ { ω | (ω.2.2 i j, ω.2.1) ∈ E } = (Λ.map (fun ω => (ω.2.2 i j, ω.2.1))) E :=
      (Measure.map_apply hm_ev hE).symm
    rw [hpre, hmarg i j, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [valleyMeas, Measure.restrict_apply hE]
    exact measure_mono (inter_subset_inter_right E hdom_sub)
  refine ⟨h1, ?_⟩
  let sc : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => (q.1, (99 / 100 : ℝ) * q.2)
  have hsc_m : Measurable sc := measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hpre2 : Λ { ω | (ω.2.2 i j, (99 / 100 : ℝ) * ω.2.1) ∈ E } =
      (Λ.map (fun ω => (ω.2.2 i j, ω.2.1))) (sc ⁻¹' E) := by
    rw [Measure.map_apply hm_ev (hsc_m hE)]; rfl
  rw [hpre2, hmarg i j, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hsc_m hE)]
  have hvol_sc : (SL.ν.prod volume).map sc = ENNReal.ofReal (100 / 99) • (SL.ν.prod volume) := by
    have hm99 : Measurable (fun t : ℝ => (99 / 100 : ℝ) * t) := measurable_const.mul measurable_id
    have h1d : (volume : Measure ℝ).map (fun t : ℝ => (99 / 100 : ℝ) * t) =
        ENNReal.ofReal (100 / 99) • (volume : Measure ℝ) := by
      rw [Real.map_volume_mul_left (by norm_num : (99 / 100 : ℝ) ≠ 0)]
      have h100 : |(99 / 100 : ℝ)⁻¹| = 100 / 99 := by norm_num
      rw [h100]
    ext s hs
    rw [Measure.map_apply hsc_m hs, Measure.smul_apply, smul_eq_mul,
      Measure.prod_apply (hsc_m hs), Measure.prod_apply hs,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hs)]
    refine lintegral_congr fun x => ?_
    have hsec : Prod.mk x ⁻¹' (sc ⁻¹' s) = (fun t : ℝ => (99 / 100 : ℝ) * t) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    rw [hsec]
    have hma := Measure.map_apply hm99 (hs.preimage (measurable_prodMk_left (x := x))) (μ := (volume : Measure ℝ))
    rw [← hma, h1d, Measure.smul_apply, smul_eq_mul]
  have hsub_sc : sc ⁻¹' E ∩ Dom ⊆ sc ⁻¹' (E ∩ valleyDom SL D) := by
    intro q ⟨hqE, hqDom⟩
    have hq := hdom_sub hqDom
    refine ⟨hqE, hq.1, by dsimp only [sc]; linarith [hq.2.1], ?_⟩
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by dsimp only [sc]; linarith [hq.2.1])) hq.2.2
  calc Z_act⁻¹ * (SL.ν.prod volume) (sc ⁻¹' E ∩ Dom)
      ≤ Z_act⁻¹ * (SL.ν.prod volume) (sc ⁻¹' (E ∩ valleyDom SL D)) :=
        mul_le_mul_of_nonneg_left (measure_mono hsub_sc) zero_le
    _ = Z_act⁻¹ * ((SL.ν.prod volume).map sc) (E ∩ valleyDom SL D) := by
        rw [Measure.map_apply hsc_m (hE.inter (measurableSet_valleyDom SL D))]
    _ = ENNReal.ofReal (100 / 99) * Z_act⁻¹ * valleyMeas SL D E := by
        rw [hvol_sc, Measure.smul_apply, smul_eq_mul, valleyMeas, Measure.restrict_apply hE]; ring

end

end SmallParameterStandardMap.TwoPeak.R18
