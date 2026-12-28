module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2a_StageProbeLaw
public import SmallParameterStandardMap.TwoPeak.R18.Step9cMain_Frame

@[expose] public section

/-!
# R18. Valley displacement under a tiny exact P move

The reference P motion controls the valley displacement in a consistent lift.
After the polynomial velocity loss the displacement is still at most
`exp (-E - D/64)`, where `E` is the common lower edge of the smaller peak bin.
The Q column and Q date use only the common tag and band.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}

namespace TinyShift

variable {k C₂ : ℝ} (SL : SectionStationaryLift h_mult b C F C₂ k)

abbrev rise (x : LiftState Torus) := (valleySmallerRise (SL.H x) x.2.2).toReal

abbrev column (x : LiftState Torus) := heightFrameVec SL x (r15DateQ SL x) 0

/-- Data at a single valley used when comparing the transfers from both valleys. -/
structure Valley (B_torus : Set Torus) (x : LiftState Torus) (D E : ℝ) : Prop where
  avoid : x.1 0 ∉ B_torus
  peak : rise SL x ≤ E + 1
  size : norm2 (column SL x) ≤ Real.exp (D / 1000)

/-- The displacement is measured with a free integer shift of the phase. -/
structure Paired (x y : LiftState Torus) (D E : ℝ) : Prop where
  date : r15DateQ SL y = r15DateQ SL x
  sheet : (F.sec k).sheet (y.1 0) = (F.sec k).sheet (x.1 0)
  pos : ∃ m : ℤ, norm2 (F.phaseLift k (y.1 0) + (m : ℝ) - F.phaseLift k (x.1 0),
    (F.sec k).energy (y.1 0) - (F.sec k).energy (x.1 0)) ≤ Real.exp (-E - D / 64)
  vec : norm2 (column SL y - column SL x) ≤ 2 * Real.exp (-Real.sqrt D)

lemma Paired.symm {SL : SectionStationaryLift h_mult b C F C₂ k}
    {x y : LiftState Torus} {D E : ℝ} (p : Paired SL x y D E) : Paired SL y x D E := by
  refine ⟨p.date.symm, p.sheet.symm, ?_, (norm2_sub_comm' _ _).trans_le p.vec⟩
  obtain ⟨m, hm⟩ := p.pos
  refine ⟨-m, ?_⟩
  rw [← norm2_neg']
  convert hm using 2
  ext <;> simp
  ring

/-- A vector-valued mean value estimate in the Euclidean norm. -/
private lemma displacement {f : ℝ → ℝ × ℝ} {s u : ℝ} {W : ℝ × ℝ} (hf : f 0 = 0)
    (hs : |s| ≤ u)
    (hd : ∀ t, |t| ≤ u → HasDerivAt f (deriv f t) t ∧ norm2 (deriv f t - W) ≤ 1) :
    norm2 (f s) ≤ 2 * (1 + norm2 W) * |s| := by
  have hseg : ∀ t ∈ Icc (-u) u, |t| ≤ u := fun _ ht => abs_le.mpr ht
  have h0 : 0 ≤ u := (abs_nonneg _).trans hs
  have hb : ∀ t ∈ Icc (-u) u, ‖deriv f t‖ ≤ 1 + norm2 W := by
    intro t ht
    refine (norm_le_norm2' _).trans ?_
    have h := norm2_add_le (deriv f t - W) W
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_left (hd t (hseg t ht)).2 _)
  have hm := (convex_Icc (-u) u).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t (hseg t ht)).1.differentiableAt) hb
    ⟨neg_nonpos.mpr h0, h0⟩ (abs_le.mp hs)
  rw [hf, sub_zero, sub_zero, Real.norm_eq_abs] at hm
  rw [mul_assoc]
  exact (norm2_le_sqrt_two_mul_norm' _).trans
    (mul_le_mul (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) hm (norm_nonneg _) zero_le_two)

end TinyShift

open TinyShift

namespace AsymptoticMainArraySeq

variable {M₀ M_area : ℝ} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S)

local notation "liftAt" n:max => L.SL (S.sub' (A.sub₀ n))
local notation "betaAt" n:max => A.β_seq (A.sub₀ n)

private lemma tiny_rise_ge {n : ℕ} {x : LiftState Torus} (hx : x ∈ A.valSel n) :
    1 ≤ rise (liftAt n) x := by
  have h := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hx.1.2.1
  rw [ENNReal.toReal_ofReal (by linarith [A.hD1 n, le_max_right (S.D_seq (A.sub₀ n)) 100])] at h
  exact (A.hD1 n).trans ((le_max_left _ _).trans h.le)

lemma tiny_active_band {n : ℕ} {x : LiftState Torus} {off : ℝ}
    (hx : (x, off) ∈ A.domAct n) :
    (2 : ℝ) ^ A.b_min n ≤ dyadicBand (rise (liftAt n) x) := by
  obtain ⟨idx, hi, hs, _⟩ := mem_iUnion₂.mp hx
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Finset.mem_Ico.mp (A.hI_spec n idx hi).1).1).trans_eq hs.1.1.2.1.symm

private lemma tiny_velocity_bounds {n : ℕ} {x : LiftState Torus} {D : ℝ}
    (hx : x ∈ A.valSel n) (hband : dyadicBand (rise (liftAt n) x) = D)
    (hwin : max (blockWinThreshold A.C_B0) ((A.d_shape : ℝ) + 10) ≤ D)
    (hpoly : polyExpThresh (8 * A.C_T0) A.C_T0 (1 / 1000) ≤ D) :
    let SL := liftAt n
    2 * (1 + norm2 (heightFrameVec SL x (r15DateP SL x) 0)) ≤ Real.exp (D / 1000) ∧
    norm2 (column SL x) ≤ Real.exp (D / 1000) := by
  intro SL
  have hw := r15Tag_W_and_Q_bounds (A.hD1 n) A.hCB6 A.hCT2 A.hL2 A.ha (Nat.cast_nonneg _)
    (A.hds_le n) (A.hρ n) le_rfl (A.hGD n) (A.htri_all n) hx (hwin.trans_eq hband.symm)
  dsimp only at hw
  have hD : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D := hband
  rw [hD] at hw
  have hCT := A.hCT2
  have hp := poly_le_exp_of_ge (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 1 / 1000) hpoly
  rw [show (1 / 1000 : ℝ) * D = D / 1000 by ring] at hp
  change 2 * (1 + norm2 (heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0)) ≤ _ ∧
    norm2 (heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0) ≤ _
  constructor <;> linarith only [hp, hw.1.1, hw.1.2, hw.2.1.2]

/-- Convert the exact P move to a displacement at the valley, including the lift integer. -/
private lemma tiny_displacement {n : ℕ} {x y : LiftState Torus} {off τ D E : ℝ}
    (hx : x ∈ A.valSel n) (hy : y ∈ A.valSel n)
    (hb : dyadicBand (rise (liftAt n) x) = D)
    (hD : 1 ≤ D)
    (href : 512 * refArmDepthThresh A.C_B0 A.C_T0 A.d_shape A.a_ref A.L_cut0 ≤ D)
    (hoff : D / 32 ≤ off) (hgap : D / 32 ≤ E - off)
    (hvel : 2 * (1 + norm2 (heightFrameVec (liftAt n) x (r15DateP (liftAt n) x) 0)) ≤
      Real.exp (D / 1000))
    (hsh : (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet (y.1 (r15DateP (liftAt n) x)) =
      (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet (x.1 (r15DateP (liftAt n) x)))
    (hmove :
      let SL := liftAt n
      let k := ks (L.sub (S.sub' (A.sub₀ n)))
      let P := r15DateP SL x
      let v := unitSectorAxis (r15TagOf SL (betaAt n) x).s_P
      (F.phaseLift k (y.1 P) - F.phaseLift k (x.1 P),
       (F.sec k).energy (y.1 P) - (F.sec k).energy (x.1 P)) =
        (Real.exp (-SL.H x P - off) * τ / det2 (x.2.1 P) v) • v)
    (hτ : |τ| ≤ Real.exp (-(8 / 5 : ℝ) * (E - off))) :
    let k := ks (L.sub (S.sub' (A.sub₀ n)))
    ∃ m : ℤ, norm2 (F.phaseLift k (y.1 0) + (m : ℝ) - F.phaseLift k (x.1 0),
        (F.sec k).energy (y.1 0) - (F.sec k).energy (x.1 0)) ≤ Real.exp (-E - D / 64) := by
  intro k
  let SL := liftAt n
  let P := r15DateP SL x
  let v := unitSectorAxis (signedPeakSector (x.2.1 P))
  let d := det2 (x.2.1 P) v
  let u := A.ρ_n n * D
  let s := Real.exp (-off) * τ
  have hu_lo := mul_le_mul_of_nonneg_right (A.hρ n).1 (by linarith : 0 ≤ D)
  have hu_hi := mul_le_mul_of_nonneg_right (A.hρ n).2 (by linarith : 0 ≤ D)
  have hsmall : |s| ≤ Real.exp (-E - 3 / 160 * D) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hgap]
  have hs : |s| ≤ Real.exp (-u) :=
    hsmall.trans (Real.exp_le_exp.mpr (by unfold u; linarith only [hu_hi, hgap, hoff, hD]))
  have hc := isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hc' := isConsistentSectionOrbit_of_lowerPair SL hy.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hunit : normSq2 (x.2.1 P) = 1 := by
    have h := congrArg (· ^ 2) (hc.2 P).2.2.2.2.1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at h
  have hd := signedPeakSector_spec hunit
  have hr := r15_ref_arm_curve_and_vel_bound (A.hD1 n) (A.hB0 n) (A.hB_step n) (A.hB_avoid n)
    A.hCB6 A.hCT2 A.hL2 A.ha (Nat.cast_nonneg _) (A.hds_le n) (A.hρ n) le_rfl
    (A.hGD n) (A.htri_all n) hx (valleyPDir_eq_neg_one_or_one (SL.H x) x.2.2)
    (v_J := v) hd.1.le hd.2.1 (by
      change _ ≤ A.ρ_n n * dyadicBand (rise SL x)
      rw [hb]; linarith only [hu_lo, href])
  dsimp only at hr
  rw [show dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D from hb] at hr
  obtain ⟨Φ, _, hz, _, _, hv, hm⟩ := hr
  let Z : ℝ → ℝ × ℝ := fun t =>
    ((Φ 0 ((Real.exp u * t : ℝ) : ℂ)).1.re, (Φ 0 ((Real.exp u * t : ℝ) : ℂ)).2.re)
  have hz0 : Z 0 = 0 := by
    simp only [Z, mul_zero, Complex.ofReal_zero, hz 0 (min_le_right _ _) (le_max_right _ _),
      Complex.zero_re]; rfl
  have ha : 1 / A.a_ref < 1 := (div_lt_one (by linarith [A.ha])).mpr A.ha
  have he : 0 ≤ armPropEps ((2 - (1 + 1 / A.a_ref)) / 4) := by unfold armPropEps; linarith
  have hW := heightFrameVec_eq_signedPeakSector SL (i := 0) (x := x) (J := P) hunit
  rw [hW] at hvel
  have hlip := TinyShift.displacement (W := matApp (transferMat (F.sec k).returnDeriv x.1 P 0)
      ((Real.exp (-SL.H x P) / d) • v)) hz0 hs fun t ht =>
    ⟨(hv t ht).1, (hv t ht).2.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) he)
        (by linarith only [hu_lo, hD])))⟩
  have hm' : (F.phaseLift k (y.1 P) - F.phaseLift k (x.1 P),
      (F.sec k).energy (y.1 P) - (F.sec k).energy (x.1 P)) =
      s • ((Real.exp (-SL.H x P) / d) • v) := by
    rw [show (F.phaseLift k (y.1 P) - F.phaseLift k (x.1 P),
          (F.sec k).energy (y.1 P) - (F.sec k).energy (x.1 P)) =
          (Real.exp (-SL.H x P - off) * τ / d) • v from hmove, smul_smul]
    congr 1
    rw [sub_eq_add_neg, Real.exp_add]; unfold s; ring
  obtain ⟨_, hen, m, hph⟩ := (hm (orb' := y.1) hs
    (fun i => ⟨(hc'.2 i).1, (hc'.2 i).2.2.1⟩) (hy.2.1 _) hsh (congrArg Prod.snd hm')
    ⟨0, by rw [Int.cast_zero, add_zero]; exact congrArg Prod.fst hm'⟩).1 0 (min_le_right _ _) (le_max_right _ _)
  refine ⟨m, ?_⟩
  rw [hen, hph]
  refine hlip.trans ((mul_le_mul hvel hsmall (abs_nonneg _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hD]

/-- Geometry at the two valleys before applying the Q transfer disk. -/
theorem tiny_valley_pair {n : ℕ} {x y : LiftState Torus} {off τ : ℝ}
    (hx : (x, off) ∈ A.domAct n) (hy : y ∈ A.valSel n)
    (hband : r15BandOf (liftAt n) y = r15BandOf (liftAt n) x)
    (htag : r15TagOf (liftAt n) (betaAt n) y = r15TagOf (liftAt n) (betaAt n) x)
    (hP : r15DateP (liftAt n) y = r15DateP (liftAt n) x)
    (hmove :
      let SL := liftAt n
      let k := ks (L.sub (S.sub' (A.sub₀ n)))
      let P := r15DateP SL x
      let v := unitSectorAxis (r15TagOf SL (betaAt n) x).s_P
      (F.phaseLift k (y.1 P) - F.phaseLift k (x.1 P),
       (F.sec k).energy (y.1 P) - (F.sec k).energy (x.1 P)) =
        (Real.exp (-SL.H x P - off) * τ / det2 (x.2.1 P) v) • v)
    (hτ : |τ| ≤ Real.exp (-(8 / 5 : ℝ) * (lowerBinEdge (rise (liftAt n) x) - off)))
    (hpoly : polyExpThresh (8 * A.C_T0) A.C_T0 (1 / 1000) ≤ dyadicBand (rise (liftAt n) x)) :
    let SL := liftAt n
    let D := dyadicBand (rise SL x)
    let E := lowerBinEdge (rise SL x)
    0 ≤ off ∧ off ≤ E ∧ E ≤ 2 * D ∧ Valley SL (A.B_torus n) x D E ∧
      Valley SL (A.B_torus n) y D E ∧ Paired SL x y D E := by
  intro SL D E
  have hDb := A.tiny_active_band hx
  obtain ⟨idx, _, hs, ht⟩ := mem_iUnion₂.mp hx
  have hx' : x ∈ A.valSel n := hs.1.1.1
  have hbx := A.tiny_rise_ge hx'
  have hby := A.tiny_rise_ge hy
  have hD : 1 ≤ D := (dyadicBand_spec hbx).1
  have hDy : dyadicBand (rise SL y) = D := by
    change dyadicBand (rise SL y) = dyadicBand (rise SL x)
    rw [(dyadicBand_spec hby).2.2.2, (dyadicBand_spec hbx).2.2.2]
    exact congrArg (fun j : ℕ => (2 : ℝ) ^ j) hband
  have hEy : lowerBinEdge (rise SL y) = E := by
    have h := congrArg R15Tag.b_bin htag
    change ⌊rise SL y * dyadicBand (rise SL y)⌋ = ⌊rise SL x * D⌋ at h
    unfold lowerBinEdge
    rw [hDy] at h ⊢
    rw [h]; rfl
  have hrow : r15RowDepthThresh A.C_B0 A.C_T0 A.d_shape A.a_ref A.L_cut0 ≤ D :=
    (le_max_left _ _).trans ((A.hb_thresh n).trans hDb)
  have hfr : r15FrameDepthThresh A.C_B0 A.C_T0 A.d_shape ≤ D :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hrow))
  have hwin : max (blockWinThreshold A.C_B0) ((A.d_shape : ℝ) + 10) ≤ D :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hfr)
  have href : 512 * refArmDepthThresh A.C_B0 A.C_T0 A.d_shape A.a_ref A.L_cut0 ≤ D :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hrow))
  have hxw := A.tiny_velocity_bounds hx' (D := D) rfl hwin hpoly
  have hyw := A.tiny_velocity_bounds hy hDy hwin hpoly
  have htrim : (x, off) ∈ TrimmedOffsetDom SL :=
    (r15TagTrimIoo_iff_trimmedOffsetDom SL hs.1.1.2.1 hs.1.2 off).mpr ht
  have hlo : 1 / 32 * D < off := htrim.1
  have hhi : off < E - 1 / 32 * D := htrim.2
  have hb₁ : E ≤ rise SL x := (lowerBinEdge_spec hbx).2
  have hb₂ : rise SL x - D⁻¹ < E := (lowerBinEdge_spec hbx).1
  have hb₃ : rise SL y - D⁻¹ < E := by rw [← hDy, ← hEy]; exact (lowerBinEdge_spec hby).1
  have hi : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
  refine ⟨by linarith only [hlo, hD], by linarith only [hhi, hD],
    hb₁.trans (dyadicBand_spec hbx).2.2.1.le,
    ⟨hx'.2.1 _, by linarith only [hb₂, hi], hxw.2⟩,
    ⟨hy.2.1 _, by linarith only [hb₃, hi], hyw.2⟩,
    congrArg R15Tag.tQ htag, congrArg R15Tag.sh_z htag, ?_, ?_⟩
  · have hsh := congrArg R15Tag.sh_P htag
    change (F.sec _).sheet (y.1 (r15DateP SL y)) = (F.sec _).sheet (x.1 (r15DateP SL x)) at hsh
    rw [hP] at hsh
    exact A.tiny_displacement hx' hy rfl hD href (by linarith only [hlo])
      (by linarith only [hhi]) hxw.1 hsh hmove hτ
  · have h := congrArg R15Tag.WQ_bin htag
    change main_bin_pair (Real.exp (r15LD (betaAt n) (dyadicBand (rise SL y)))) (column SL y) =
      main_bin_pair (Real.exp (r15LD (betaAt n) D)) (column SL x) at h
    rw [hDy] at h
    exact main_vector_diff (A.hβ_pos _) (zero_lt_one.trans_le hD) h

end AsymptoticMainArraySeq

end

end SmallParameterStandardMap.TwoPeak.R18
