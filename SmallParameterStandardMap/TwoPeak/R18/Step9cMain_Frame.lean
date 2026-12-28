module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3a_AsymptoticMainArrays

@[expose] public section

/-!
# R18 Step 9c. Common tags and valley frames

The higher peak height is matched along a row. The lower peak height and both
signed determinants are matched throughout the tile. At the valley the common
tag controls the two transported columns, while the common tile controls the
physical displacement after undoing its rounded frame.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C}

section Frame

variable {C₂ k : ℝ} (SL : SectionStationaryLift h_mult b C F C₂ k)

abbrev r15DateP (x : LiftState Torus) : ℤ := valleyPDate (SL.H x) x.2.2
abbrev r15DateQ (x : LiftState Torus) : ℤ := valleyQDate (SL.H x) x.2.2

/-- Valley column transported from a peak in the specified signed axis. -/
def r15PeakColumn (x : LiftState Torus) (t : ℤ) (s : Fin 4) : ℝ × ℝ :=
  let v := unitSectorAxis s
  matApp (transferMat (F.sec k).returnDeriv x.1 t 0)
    ((Real.exp (-SL.H x t) / det2 (x.2.1 t) v) • v)

abbrev r15MainWP (θ : R15Tag) (x : LiftState Torus) :=
  r15PeakColumn SL x (r15DateP SL x) θ.s_P

abbrev r15MainWQ (θ : R15Tag) (x : LiftState Torus) :=
  r15PeakColumn SL x (r15DateQ SL x) θ.s_Q

/-- Data compared with the row anchor `xr`, column anchor `xc` and origin `z`. -/
structure MainCellGeometry (β D : ℝ) (θ : R15Tag) (x xr xc z : LiftState Torus) : Prop where
  consistent : IsConsistentSectionOrbit F k x.1 (SL.H x) x.2.1
  dateQ : r15DateQ SL x = r15DateQ SL z
  level : |SL.H x (r15DateQ SL x) - θ.bHat D| ≤ D⁻¹
  heights : SL.H x (r15DateQ SL x) ≤ SL.H x (r15DateP SL x)
  detP : 1 / Real.sqrt 2 ≤ det2 (x.2.1 (r15DateP SL x)) (unitSectorAxis θ.s_P)
  detQ : 1 / Real.sqrt 2 ≤ det2 (x.2.1 (r15DateQ SL x)) (unitSectorAxis θ.s_Q)
  detP_diff : |det2 (x.2.1 (r15DateP SL x)) (unitSectorAxis θ.s_P) -
    det2 (xr.2.1 (r15DateP SL xr)) (unitSectorAxis θ.s_P)| ≤ D⁻¹
  heightP_diff : |SL.H x (r15DateP SL x) - SL.H xr (r15DateP SL xr)| ≤ D⁻¹
  detQ_diff : |det2 (x.2.1 (r15DateQ SL x)) (unitSectorAxis θ.s_Q) -
    det2 (xc.2.1 (r15DateQ SL x)) (unitSectorAxis θ.s_Q)| ≤ D⁻¹
  heightQ_diff : |SL.H x (r15DateQ SL x) - SL.H xc (r15DateQ SL x)| ≤ D⁻¹
  sheet : (F.sec k).sheet (x.1 0) = (F.sec k).sheet (z.1 0)
  valley : ∃ m : ℤ, norm2 (F.phaseLift k (x.1 0) + (m : ℝ) - F.phaseLift k (z.1 0),
      (F.sec k).energy (x.1 0) - (F.sec k).energy (z.1 0)) ≤ D⁻¹
  vec : norm2 (x.2.1 0 - z.2.1 0) ≤ 2 * Real.exp (-Real.sqrt D)
  WP : norm2 (r15MainWP SL θ x - r15MainWP SL θ z) ≤ 2 * Real.exp (-Real.sqrt D)
  WQ : norm2 (r15MainWQ SL θ x - r15MainWQ SL θ z) ≤ 2 * Real.exp (-Real.sqrt D)
  angle_ne : det2 (r15MainWP SL θ x) (r15MainWQ SL θ x) ≠ 0
  angle : |Real.log (|det2 (r15MainWP SL θ x) (r15MainWQ SL θ x)|)| ≤ r15LD β D / 10

private lemma main_bin_diff {s u v : ℝ} (hs : 0 < s)
    (h : ⌊u * s⌋ = ⌊v * s⌋) : |u - v| ≤ s⁻¹ := by
  have h₁ := (Int.abs_sub_lt_one_of_floor_eq_floor h).le
  rw [← sub_mul, abs_mul, abs_of_pos hs] at h₁
  rwa [← one_div, le_div_iff₀ hs]

private lemma main_norm_diff {u v : ℝ × ℝ} {d : ℝ}
    (h₁ : |u.1 - v.1| ≤ d) (h₂ : |u.2 - v.2| ≤ d) : norm2 (u - v) ≤ 2 * d := by
  refine (norm2_le_sqrt_two_mul_norm' _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by norm_num))
  · rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using max_le h₁ h₂

/-- Two component bins at precision `s⁻¹` used by the common tag. -/
def main_bin_pair (s : ℝ) (u : ℝ × ℝ) : ℤ × ℤ := (⌊u.1 * s⌋, ⌊u.2 * s⌋)

/-- Consequence of equal vector bins for the valley direction or either transported column. -/
lemma main_vector_diff {β D : ℝ} (hβ : 0 < β) (hD : 0 < D) {u v : ℝ × ℝ}
    (h : main_bin_pair (Real.exp (r15LD β D)) u = main_bin_pair (Real.exp (r15LD β D)) v) :
    norm2 (u - v) ≤ 2 * Real.exp (-Real.sqrt D) := by
  have h₁ : (Real.exp (r15LD β D))⁻¹ ≤ Real.exp (-Real.sqrt D) := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (mul_pos hβ hD).le))
  exact main_norm_diff
    ((main_bin_diff (Real.exp_pos _) (congrArg Prod.fst h)).trans h₁)
    ((main_bin_diff (Real.exp_pos _) (congrArg Prod.snd h)).trans h₁)

/-- The polynomial frame norm times twice the tile width is already below `D⁻¹`. -/
private lemma main_tile_bound {C_B C_T d_shape D : ℝ} (hCT : 2 ≤ C_T)
    (hD : r15FrameDepthThresh C_B C_T d_shape ≤ D) :
    6 * C_T * (2 + D) ^ C_T * (2 * r15TileScale (1 / 128) D) ≤ D⁻¹ := by
  have hbig : (10 : ℝ) ^ (12 : ℕ) ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hp : 0 < D := by linarith only [hbig]
  have ht : polyExpThresh (48 * C_T) (2 * C_T) (1 / 10) ≤ Real.sqrt D :=
    (Real.sqrt_sq (le_trans (by norm_num) (le_max_left _ _))).symm.trans_le
      (Real.sqrt_le_sqrt ((le_max_right _ _).trans hD))
  have hpow : (2 + D) ^ C_T ≤ (2 + Real.sqrt D) ^ (2 * C_T) := by
    rw [Real.rpow_mul (by positivity), Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith only [Real.sq_sqrt hp.le, Real.sqrt_nonneg D]) (by linarith only [hCT])
  have hpoly : 2 * (6 * C_T * (2 + D) ^ C_T) ≤ Real.exp (D / 256) := by
    have hrt : Real.sqrt D ≤ D / 256 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [hbig]
    calc
      _ ≤ 48 * C_T * (2 + Real.sqrt D) ^ (2 * C_T) := by
        rw [← mul_assoc]
        exact mul_le_mul (by linarith only [hCT]) hpow (by positivity) (by positivity)
      _ ≤ Real.exp ((1 / 10 : ℝ) * Real.sqrt D) :=
        poly_le_exp_of_ge (by positivity) (by positivity) (by norm_num) ht
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hp, hrt])
  have he : D ≤ Real.exp (D / 256) := by
    rw [show D / 256 = D / 512 + D / 512 by ring, Real.exp_add]
    have hsq := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (D / 512)) 2
    nlinarith only [hbig, hsq]
  rw [← mul_assoc, mul_comm _ (2 : ℝ)]
  calc
    _ ≤ Real.exp (D / 256) * Real.exp (-(1 / 128) * D) :=
      mul_le_mul hpoly (r15TileScale_bounds (by norm_num) hp.le).2
        (r15TileScale_pos _ _).le (Real.exp_pos _).le
    _ = (Real.exp (D / 256))⁻¹ := by rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    _ ≤ D⁻¹ := inv_anti₀ hp he

private lemma main_phys {C_B C_T d_shape β D : ℝ} {θ : R15Tag}
    (hCT : 2 ≤ C_T) (hD : r15FrameDepthThresh C_B C_T d_shape ≤ D)
    {x z : LiftState Torus}
    (ht : r15TileIdx F k β (1 / 128) D θ x = r15TileIdx F k β (1 / 128) D θ z)
    (hinv : r15TagU β D θ * r15TagUInv β D θ = 1)
    (hop : eucOpNorm (r15TagU β D θ) ≤ 6 * C_T * (2 + D) ^ C_T) :
    norm2 (r15ValleyPhysCoord F k x - r15ValleyPhysCoord F k z) ≤ D⁻¹ := by
  let d := r15TileScale (1 / 128) D
  have hd : 0 < d := r15TileScale_pos _ _
  have hcoord {a b : ℝ} (h : ⌊a / d⌋ = ⌊b / d⌋) : |a - b| ≤ d := by
    have h₁ := (Int.abs_sub_lt_one_of_floor_eq_floor h).le
    rwa [← sub_div, abs_div, abs_of_pos hd, div_le_one hd] at h₁
  let u := r15ValleyUCoord F k β D θ
  have hnorm : norm2 (u x - u z) ≤ 2 * d :=
    main_norm_diff (hcoord (congrArg Prod.fst ht)) (hcoord (congrArg Prod.snd ht))
  have heq : r15ValleyPhysCoord F k x - r15ValleyPhysCoord F k z =
      matApp (r15TagU β D θ) (u x - u z) := by
    have hu : u x - u z =
        matApp (r15TagUInv β D θ) (r15ValleyPhysCoord F k x - r15ValleyPhysCoord F k z) := by
      dsimp only [u, r15ValleyUCoord]
      ext <;> simp [matApp] <;> ring
    rw [hu, show matApp (r15TagU β D θ) (matApp (r15TagUInv β D θ) _) =
      matApp (r15TagU β D θ * r15TagUInv β D θ) _ from (sl2MatApp_mul _ _ _).symm, hinv]
    ext <;> simp [matApp]
  have hp : (10 : ℝ) ^ (12 : ℕ) ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  rw [heq]
  exact (norm2_matApp_le_eucOpNorm _ _).trans
    ((mul_le_mul hop hnorm (norm2_nonneg' _) (by positivity)).trans (main_tile_bound hCT hD))

/-- A band `D = 2^j` is itself a grid point of mesh `D⁻¹`. -/
private lemma main_level {j : ℕ} {D b : ℝ} {θ : R15Tag} (hD : D = (2 : ℝ) ^ j)
    (hb : 1 ≤ b) (hDb : dyadicBand b = D) (hθ : ⌊b * D⌋ = θ.b_bin) :
    D ≤ θ.bHat D ∧ θ.bHat D < 2 * D ∧ |b - θ.bHat D| ≤ D⁻¹ := by
  have hp : 0 < D := hD.symm ▸ (by positivity : 0 < (2 : ℝ) ^ j)
  have hs := dyadicBand_spec hb
  have he := lowerBinEdge_spec hb
  unfold lowerBinEdge at he
  rw [hDb] at hs he
  unfold R15Tag.bHat
  rw [← hθ]
  refine ⟨?_, he.2.trans_lt hs.2.2.1, ?_⟩
  · rw [le_div_iff₀ hp]
    have hi : D * D = (((2 : ℤ) ^ j * 2 ^ j : ℤ) : ℝ) := by rw [hD]; push_cast; rfl
    rw [hi, Int.cast_le, Int.le_floor, ← hi]
    exact mul_le_mul_of_nonneg_right hs.2.1 hp.le
  · rw [abs_of_nonneg (sub_nonneg.mpr he.2)]
    linarith only [he.1]

private lemma main_frame_at {x : LiftState Torus} {t : ℤ} {s : Fin 4}
    (hc : IsConsistentSectionOrbit F k x.1 (SL.H x) x.2.1)
    (hs : signedPeakSector (x.2.1 t) = s) :
    1 / Real.sqrt 2 ≤ det2 (x.2.1 t) (unitSectorAxis s) ∧
    heightFrameVec SL x t 0 = r15PeakColumn SL x t s := by
  have he : normSq2 (x.2.1 t) = 1 := by
    have h := congrArg (· ^ 2) (hc.2 t).2.2.2.2.1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at h
  rw [← hs]
  exact ⟨(signedPeakSector_spec he).2.1, heightFrameVec_eq_signedPeakSector SL he⟩

end Frame

namespace AsymptoticMainArraySeq

variable {M₀ M_area : ℝ} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  (A : AsymptoticMainArraySeq L SD_all S)

/-- The depth guard for every occupied tile gives both the growth rate and the
threshold used by the two displacement estimates. -/
lemma main_depth {n : ℕ} {idx : R15BandTileIdx} (hi : idx ∈ A.I_act n) :
    (2 : ℝ) ^ (n + 40) ≤ (2 : ℝ) ^ idx.1 ∧
    r15ColDepthThresh A.C_B0 A.C_T0 A.d_shape A.a_ref A.L_cut0 ≤ (2 : ℝ) ^ idx.1 := by
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Finset.mem_Ico.mp (A.hI_spec n idx hi).1).1
  exact ⟨(A.hb_grow n).trans h, (A.hb_thresh n).trans h⟩

private structure MainBins {C₂ k : ℝ} (SL : SectionStationaryLift h_mult b C F C₂ k)
    (β D : ℝ) (θ : R15Tag) (x : LiftState Torus) : Prop where
  consistent : IsConsistentSectionOrbit F k x.1 (SL.H x) x.2.1
  date : r15DateQ SL x = θ.tQ
  heights : SL.H x (r15DateQ SL x) ≤ SL.H x (r15DateP SL x)
  edge : D ≤ θ.bHat D ∧ θ.bHat D < 2 * D ∧ |SL.H x (r15DateQ SL x) - θ.bHat D| ≤ D⁻¹
  detP : 1 / Real.sqrt 2 ≤ det2 (x.2.1 (r15DateP SL x)) (unitSectorAxis θ.s_P)
  detQ : 1 / Real.sqrt 2 ≤ det2 (x.2.1 (r15DateQ SL x)) (unitSectorAxis θ.s_Q)
  dP : ⌊det2 (x.2.1 (r15DateP SL x)) (unitSectorAxis θ.s_P) * D⌋ = θ.dP_bin
  dQ : ⌊det2 (x.2.1 (r15DateQ SL x)) (unitSectorAxis θ.s_Q) * D⌋ = θ.dQ_bin
  b : ⌊SL.H x (r15DateQ SL x) * D⌋ = θ.b_bin
  a : let B := SL.H x (r15DateP SL x)
      ⌊(B - (⌊B / (D / 8)⌋₊ : ℝ) * (D / 8)) * D⌋ = θ.a_bin
  e : main_bin_pair (Real.exp (r15LD β D)) (x.2.1 0) = θ.ez_bin
  P : main_bin_pair (Real.exp (r15LD β D)) (r15MainWP SL θ x) = θ.WP_bin
  Q : main_bin_pair (Real.exp (r15LD β D)) (r15MainWQ SL θ x) = θ.WQ_bin
  angle_ne : det2 (r15MainWP SL θ x) (r15MainWQ SL θ x) ≠ 0
  angle : |Real.log (|det2 (r15MainWP SL θ x) (r15MainWQ SL θ x)|)| ≤ r15LD β D / 10

private lemma mainBins {n : ℕ} {idx : R15BandTileIdx} {x : LiftState Torus}
    (hx : x ∈ r15BandTileSlice (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n))
      (A.valSel n) (A.J n) idx) :
    MainBins (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n)) ((2 : ℝ) ^ idx.1) idx.2.1 x := by
  let SL := L.SL (S.sub' (A.sub₀ n))
  let β := A.β_seq (A.sub₀ n)
  let D := (2 : ℝ) ^ idx.1
  let θ := idx.2.1
  have hsel : x ∈ A.valSel n := hx.1.1.1
  have hDb : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D := hx.1.1.2.1
  have hθ : r15TagOf SL β x = θ := hx.1.2
  have hg := hsel.1
  have hgo := hg.2.2.2.2.2.2.1
  have hc : IsConsistentSectionOrbit F _ x.1 (SL.H x) x.2.1 :=
    isConsistentSectionOrbit_of_lowerPair SL hgo.2.2.2.2.1
  have hQ : SL.H x (r15DateQ SL x) = (valleySmallerRise (SL.H x) x.2.2).toReal :=
    (valley_H_Q_eq_and_nonneg_H_P SL hg.1 (lt_of_le_of_lt bot_le hg.2.1) hg.2.2.1).1
  have hb : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
    have h := ENNReal.toReal_strict_mono hg.2.2.1.ne hg.2.1
    rw [ENNReal.toReal_ofReal (le_trans zero_le_one ((A.hD1 n).trans (le_max_left _ _)))] at h
    exact ((A.hD1 n).trans (le_max_left _ _)).trans h.le
  have hP : SL.H x (r15DateQ SL x) ≤ SL.H x (r15DateP SL x) := by
    have hr := r15Valley_ref_shape (A.hD1 n) A.ha (Nat.cast_nonneg _) (A.hds_le n) (A.hρ n) hsel
    have hpk := lowerPair_peaks_and_piece_shape SL (le_trans zero_le_one (A.hD1 n))
      hr.1 hg.1 hgo.1 hgo.2.2.1 hgo.2.1
    have hd := valleyPDir_eq_neg_one_or_one (SL.H x) x.2.2
    have hd₂ : 2 ≤ firstLowerDist (SL.H x) x.2.2 (valleyPDir (SL.H x) x.2.2) := by
      rcases hd with h | h <;> rw [h]
      · exact hpk.1.1
      · exact hpk.2.1.1
    have hside := sidePeakDate_spec hd hg.1 (SL.H_zero x) hd₂
    have hle : valleySmallerRise (SL.H x) x.2.2 ≤ ENNReal.ofReal (SL.H x (r15DateP SL x)) := by
      change _ ≤ ENNReal.ofReal (SL.H x (sidePeakDate _ _ _))
      rw [hside.2.1]
      rcases hd with h | h <;> rw [h]
      · exact min_le_left _ _
      · exact min_le_right _ _
    rw [hQ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hside.2.2.1)
  have hsP : signedPeakSector (x.2.1 (r15DateP SL x)) = θ.s_P := congrArg R15Tag.s_P hθ
  have hsQ : signedPeakSector (x.2.1 (r15DateQ SL x)) = θ.s_Q := congrArg R15Tag.s_Q hθ
  obtain ⟨hdP, hWP⟩ := main_frame_at SL hc hsP
  obtain ⟨hdQ, hWQ⟩ := main_frame_at SL hc hsQ
  have hbfl : ⌊(valleySmallerRise (SL.H x) x.2.2).toReal * D⌋ = θ.b_bin := by
    rw [← hDb]
    exact congrArg R15Tag.b_bin hθ
  have hσ : det2 (r15MainWP SL θ x) (r15MainWQ SL θ x) = valleyTransverseDet SL x := by
    unfold r15MainWP r15MainWQ
    rw [← hWP, ← hWQ]
    rfl
  change MainBins SL β D θ x
  refine ⟨hc, congrArg R15Tag.tQ hθ, hP, ?_, hdP, hdQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ]
    exact main_level rfl hb hDb hbfl
  · rw [← hDb, ← hsP]
    exact congrArg R15Tag.dP_bin hθ
  · rw [← hDb, ← hsQ]
    exact congrArg R15Tag.dQ_bin hθ
  · rwa [hQ]
  · dsimp only
    rw [← hDb]
    exact congrArg R15Tag.a_bin hθ
  · rw [← hDb]
    exact congrArg R15Tag.ez_bin hθ
  · unfold r15MainWP
    rw [← hDb, ← hWP]
    exact congrArg R15Tag.WP_bin hθ
  · unfold r15MainWQ
    rw [← hDb, ← hWQ]
    exact congrArg R15Tag.WQ_bin hθ
  · rw [hσ]
    exact hg.2.2.2.2.1
  · rw [hσ, ← hDb]
    exact hg.2.2.2.2.2.1

/-- Simultaneous comparisons for a single cell against its three anchors. -/
theorem mainCellGeometry_of_slice {n : ℕ} {idx : R15BandTileIdx} (hi : idx ∈ A.I_act n) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let β := A.β_seq (A.sub₀ n)
    let D := (2 : ℝ) ^ idx.1
    let θ := idx.2.1
    let T := r15BandTileSlice SL β (A.valSel n) (A.J n) idx
    ∀ {x xr xc z : LiftState Torus}, x ∈ T → xr ∈ T → xc ∈ T → z ∈ T →
      r15RowLabelOf SL (1 / 128) D θ x = r15RowLabelOf SL (1 / 128) D θ xr →
      D ≤ θ.bHat D ∧ θ.bHat D < 2 * D ∧ MainCellGeometry SL β D θ x xr xc z := by
  intro SL β D θ T x xr xc z hx hr hcol hz hrow
  have h₁ := A.mainBins hx
  have h₂ := A.mainBins hr
  have h₃ := A.mainBins hcol
  have h₄ := A.mainBins hz
  have hD : 0 < D := by unfold D; positivity
  have hβ : 0 < β := A.hβ_pos _
  have hQ := h₃.date.trans h₁.date.symm
  refine ⟨h₁.edge.1, h₁.edge.2.1, h₁.consistent, h₁.date.trans h₄.date.symm, h₁.edge.2.2,
    h₁.heights, h₁.detP, h₁.detQ, main_bin_diff hD (h₁.dP.trans h₂.dP.symm), ?_, ?_, ?_, ?_, ?_,
    main_vector_diff hβ hD (h₁.e.trans h₄.e.symm), main_vector_diff hβ hD (h₁.P.trans h₄.P.symm),
    main_vector_diff hβ hD (h₁.Q.trans h₄.Q.symm), h₁.angle_ne, h₁.angle⟩
  · have hj : ⌊SL.H x (r15DateP SL x) / (D / 8)⌋₊ = ⌊SL.H xr (r15DateP SL xr) / (D / 8)⌋₊ :=
      congrArg Prod.fst hrow
    have h := h₁.a.trans h₂.a.symm
    rw [hj] at h
    have ha := main_bin_diff hD h
    rwa [sub_sub_sub_cancel_right] at ha
  · have h := h₁.dQ.trans h₃.dQ.symm
    rw [hQ] at h
    exact main_bin_diff hD h
  · have h := h₁.b.trans h₃.b.symm
    rw [hQ] at h
    exact main_bin_diff hD h
  · exact congrArg R15Tag.sh_z ((show r15TagOf SL β x = θ from hx.1.2).trans
      (show r15TagOf SL β z = θ from hz.1.2).symm)
  · have hDb : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D := hx.1.1.2.1
    have hθ : r15TagOf SL β x = θ := hx.1.2
    have hfr : r15FrameDepthThresh A.C_B0 A.C_T0 (A.d_shape : ℝ) ≤ D :=
      (le_max_left _ _).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (A.main_depth hi).2)))
    have hframe := r15Tag_frame_U_spec (A.hD1 n) A.hCB6 A.hCT2 A.hL2 A.ha (Nat.cast_nonneg _)
      (A.hds_le n) (A.hρ n) hβ (A.hβ_sm n) le_rfl (A.hGD n) (A.htri_all n) hx.1.1.1
      (hfr.trans_eq hDb.symm)
    dsimp only at hframe
    rw [hDb, hθ] at hframe
    have ht : r15TileIdx F _ β (1 / 128) D θ x = r15TileIdx F _ β (1 / 128) D θ z :=
      Eq.trans hx.2 (Eq.symm hz.2)
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, add_zero]
    exact main_phys A.hCT2 hfr ht hframe.2.2.1 hframe.2.2.2.2.2.1

end AsymptoticMainArraySeq

end

end SmallParameterStandardMap.TwoPeak.R18
