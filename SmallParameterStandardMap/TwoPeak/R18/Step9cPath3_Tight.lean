module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cPath2_Shape
public import SmallParameterStandardMap.TwoPeak.R18.Step9cOut_Record
public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2a_StageProbeLaw

@[expose] public section

/-!
# R18 Step 9c. Simultaneous path estimates under the trimmed law

The shape ratio is fixed by the reference selection. It gives a strictly positive
velocity decay rate on each arm. The estimates at both offsets and the shifted
outward records then hold on one measurable set of arbitrarily large probability.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
variable {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s} {q : LiftState Torus × ℝ}
    {lam C_B C_T d_shape W_const L_cut : ℝ}

/-- A quarter of the gap in the shape ratio is available for velocity decay. -/
def pathRate (lam : ℝ) : ℝ := (2 - lam) / 4

private def velBound (lam C_B C_T d : ℝ) : ℝ :=
  let T := polyExpThresh (2 * C_T) C_T (pathRate lam)
  2 * C_T * (2 + T) ^ C_T * Real.exp (8 * C_B + 10 * d)

/-- Absorb the polynomial triangle factor. The lower level `m` can be negative
at the final endpoint, with the overshoot controlled by `C_B`. -/
private lemma vel_arith {d Δ m : ℝ} (hl : 1 ≤ lam) (hl' : lam < 2)
    (hB : 6 ≤ C_B) (hT : 2 ≤ C_T) (hd : 0 ≤ d)
    (hΔ : -C_B ≤ Δ) (hm : m * lam = Δ - d) :
    2 * C_T * (2 + |m|) ^ C_T * Real.exp (Δ - 2 * m) ≤
      velBound lam C_B C_T d * Real.exp (-pathRate lam * Δ) := by
  let c := pathRate lam
  let T := polyExpThresh (2 * C_T) C_T c
  let A := 2 * C_T * (2 + T) ^ C_T
  have hc : 0 < c := by unfold c pathRate; linarith
  have hc' : c ≤ 1 := by unfold c pathRate; linarith
  have hct : 0 < C_T := by linarith
  have hT₂ : 2 ≤ T := le_max_left _ _
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by linarith)
    (Real.one_le_rpow (by linarith) hct.le)
  have hpoly : 2 * C_T * (2 + |m|) ^ C_T ≤ A * Real.exp (c * |m|) := by
    rcases le_total |m| T with h | h
    · refine le_trans (b := A) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hct.le) (by positivity)) ?_
      exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
    exact (poly_le_exp_of_ge (by positivity : 0 ≤ 2 * C_T) hct.le hc h).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hA)
  have hm₀ : -(C_B + d) ≤ m := by nlinarith
  have hm₁ : Δ ≤ 2 * |m| + d := by nlinarith [le_abs_self m, abs_nonneg m]
  have hm₂ : |m| - m ≤ 2 * (C_B + d) := by cases le_total 0 m with
    | inl h => rw [abs_of_nonneg h]; linarith
    | inr h => rw [abs_of_nonpos h]; linarith
  have hlin : |m| - 4 * m + Δ ≤ 8 * C_B + 9 * d := by linarith [abs_nonneg m]
  have heq : Δ - 2 * m = d - 4 * c * m := by unfold c pathRate; linarith
  have he : c * |m| + (Δ - 2 * m) ≤ 8 * C_B + 10 * d + -c * Δ := by
    linarith [mul_le_mul_of_nonneg_left hlin hc.le,
      mul_le_mul_of_nonneg_right hc' (show 0 ≤ 8 * C_B + 9 * d by linarith)]
  refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans ?_
  change A * _ * _ ≤ A * Real.exp (8 * C_B + 10 * d) * Real.exp (-c * Δ)
  rw [mul_assoc, mul_assoc A (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by linarith)

namespace PathOffset

variable (p : PathOffset SD SL q lam C_B C_T d_shape W_const L_cut)

include p

lemma peak_dates (dir : ℤ) (hd : dir = -1 ∨ dir = 1) :
    let J := sidePeakDate (SL.H q.1) q.1.2.2 dir
    lowerEndDate SL true q < J ∧ J < lowerEndDate SL false q ∧
      (if dir = -1 then J < 0 else 0 < J) := by
  obtain ⟨h, h₁, h₂, h₃, _⟩ := p.hpk dir hd
  rw [p.hlag] at h₂
  simp only [lowerEndDate, Bool.false_eq_true, ↓reduceIte]
  split_ifs at h₃ ⊢ <;> omega

private lemma arm {B : ℝ} (hB : C_B ≤ B) (hdB : d_shape ≤ B) (hLB : L_cut ≤ B)
    (hvB : velBound lam C_B C_T d_shape ≤ B)
    (dir : ℤ) (hd : dir = -1 ∨ dir = 1) (goNeg : Bool) (ho : decide (dir = -1) = goNeg) :
    PathArm SL q (sidePeakDate (SL.H q.1) q.1.2.2 dir) goNeg lam W_const (pathRate lam) B := by
  subst goNeg
  let g := decide (dir = -1)
  let o := lowerEndDate SL g q
  let J := sidePeakDate (SL.H q.1) q.1.2.2 dir
  have hB₀ : 0 ≤ B := by linarith [p.hCB6]
  have hheight : -q.2 - SL.H q.1 o ∈ Icc 0 C_B := p.hheight g
  obtain ⟨hJ₁, hJ₂, _⟩ := p.peak_dates dir hd
  change lowerEndDate SL true q < J at hJ₁
  change J < lowerEndDate SL false q at hJ₂
  have ho' : o = lowerEndDate SL true q ∨ o = lowerEndDate SL false q := by
    unfold o; cases g <;> simp
  have hmin (s : ℤ) (hs : min J o ≤ s) (hs' : s ≤ max J o) : SL.H q.1 o ≤ SL.H q.1 s := by
    by_cases h : s = o
    · exact h ▸ le_rfl
    have hpos := p.hpos s (by omega) (by omega)
    linarith [hheight.1]
  refine ⟨abs_le.mpr ⟨by linarith [hheight.2], by linarith [hheight.1]⟩, hmin, ?_,
    (fun m hm => p.hdisk g m (hLB.trans hm)), ?_⟩
  · intro o' t ht ht'
    obtain ⟨h₁, h₂⟩ := p.hshape dir hd t ht ht'
    exact ⟨h₁.trans (le_add_of_nonneg_right hB₀), fun s hs hs' =>
      (h₂ s hs hs').trans (add_le_add_right hdB _)⟩
  intro v hv hdet o' t ht ht'
  change min J o ≤ t at ht
  change t ≤ max J o at ht'
  let Δ := q.2 + SL.H q.1 t
  let m := (Δ - d_shape) / lam
  have hlam : 0 < lam := zero_lt_one.trans_le p.hlam1
  have hm : m * lam = Δ - d_shape := div_mul_cancel₀ _ hlam.ne'
  have hshape := (p.hshape dir hd t (by change min (min 0 J) o ≤ t; omega)
    (by change t ≤ max (max 0 J) o; omega)).2
  have htri := p.triangle hJ₁.le hJ₂.le (a := J) (b' := t) (m := m) (by omega) (by omega)
    (fun i hi hi' => (div_le_iff₀ hlam).mpr (by dsimp only [Δ]; linarith [hshape i hi hi']))
  let d := det2 (q.1.2.1 J) v
  let U := Real.exp (-SL.H q.1 J - q.2)
  have hU : 0 < U := Real.exp_pos _
  have hdet' : 1 / 2 ≤ d := hdet
  have hdpos : 0 < d := by linarith
  have hnorm : norm2 ((U / d) • v) ≤ 2 * U := by
    rw [norm2_smul_eq, abs_of_pos (div_pos hU hdpos)]
    exact (mul_le_of_le_one_right (by positivity) hv).trans ((div_le_iff₀ hdpos).mpr (by nlinarith))
  have hΔ : -C_B ≤ Δ := by unfold Δ; linarith [hheight.2, hmin t ht ht']
  refine (norm2_matApp_le_eucOpNorm _ _).trans ((mul_le_mul htri hnorm
    (Real.sqrt_nonneg _) (by have := p.hCT2; positivity)).trans ?_)
  refine le_trans ?_ ((vel_arith p.hlam1 p.hlam2 p.hCB6 p.hCT2 p.hd_nn hΔ hm).trans
    (mul_le_mul_of_nonneg_right hvB (Real.exp_pos _).le))
  have hexp : Real.exp ((q.2 + SL.H q.1 J) + Δ - 2 * m) * U = Real.exp (Δ - 2 * m) := by
    unfold U; rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]
  unfold Δ
  exact le_of_eq (by ring)

end PathOffset

private def pathBound (lam C_B C_T d L : ℝ) : ℝ :=
  max (max C_B d) (max L (velBound lam C_B C_T d))

private lemma path_nested {y : ℝ}
    (px : PathOffset SD SL q lam C_B C_T d_shape W_const L_cut)
    (pX : PathOffset SD SL (q.1, y) lam C_B C_T d_shape W_const L_cut)
    (hgap : C_B < q.2 - y) :
    lowerEndDate SL true q < lowerEndDate SL true (q.1, y) ∧
    lowerEndDate SL false (q.1, y) < lowerEndDate SL false q := by
  let X := (q.1, y)
  have hne (g : Bool) : lowerEndDate SL g q ≠ lowerEndDate SL g X := by
    intro he
    have h₁ := (px.hheight g).1
    have h₂ := (pX.hheight g).2
    rw [he] at h₁
    change -y - SL.H q.1 (lowerEndDate SL g X) ≤ C_B at h₂
    linarith
  have hout (g : Bool) : ¬(lowerEndDate SL true X < lowerEndDate SL g q ∧
      lowerEndDate SL g q < lowerEndDate SL false X) := by
    rintro ⟨h₁, h₂⟩
    have h : 0 < y + SL.H q.1 (lowerEndDate SL g q) := pX.hpos _ h₁ h₂
    linarith [px.hCB6, (px.hheight g).1]
  obtain ⟨hl, _, hs⟩ := px.peak_dates (-1) (Or.inl rfl)
  obtain ⟨_, hr, hs'⟩ := px.peak_dates 1 (Or.inr rfl)
  have hl' : lowerEndDate SL true X ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
  have hr' : 0 ≤ lowerEndDate SL false X := Nat.cast_nonneg _
  have hn := hne true
  have hn' := hne false
  have ho := hout true
  have ho' := hout false
  simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hs hs'
  change lowerEndDate SL true q < lowerEndDate SL true X ∧
    lowerEndDate SL false X < lowerEndDate SL false q
  omega

variable {B₀ G₀ : Set Torus} {C₀ C₃₀ C₄₀ a d ρ β : ℝ} {m₀₀ : ℕ}
variable {GoodDisk : Set Torus} {C₃ C₄ D : ℝ} {m₀ : ℕ}

/-- Deterministic assembly of all path conclusions for one sample. -/
private lemma path_pair (hD : 1 ≤ D) (hC₀ : 6 ≤ C₀)
    (ha : 1 < a) (hd : 0 ≤ d) (hdD : d ≤ D) (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hx : q.1 ∈ R15ValleySelection SD SL D B₀ G₀ C₀ C₃₀ C₄₀ m₀₀ a d ρ β)
    (hq : q ∈ valleyDom SL D) (ht : q ∈ TrimmedOffsetDom SL)
    {pOnLeft : Bool} (hp : decide (valleyPDir (SL.H q.1) q.1.2.2 = -1) = pOnLeft)
    (hg : q ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀)
    (hg' : (q.1, (99 / 100 : ℝ) * q.2) ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀)
    (hCB : 6 ≤ C_B) (hC₃ : 0 ≤ C₃) (hL : 2 ≤ L_cut) (hW : 1 ≤ W_const)
    (hGD : ∀ z ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z) 0 W_const L_cut)
    (hbig : 3200 * C_B ≤ dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) :
    let T := unifTriConst F M₀ M_area C₁ C₂ C_B
    let A := pathShapeAdd d C₃ C_B
    let r := pathRatio a
    PathFacts SD SL q pOnLeft r C_B T A W_const L_cut (pathRate r) (pathBound r C_B T A L_cut)
      (outwardRecordCut C_B C₃ C₀ m₀) (outwardRecordConst C_B C₃ C₀ m₀) := by
  intro T A r
  let B := pathBound r C_B T A L_cut
  let b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
  let D' := dyadicBand b₀
  let X := (99 / 100 : ℝ) * q.2
  let dP := valleyPDir (SL.H q.1) q.1.2.2
  let dQ := valleyQDir (SL.H q.1) q.1.2.2
  have hb₀ : D < b₀ := by
    have h := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hq.1
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have ht₁ : 1 / 32 * D' < q.2 := ht.1
  have ht₂ : q.2 < lowerBinEdge b₀ - 1 / 32 * D' := ht.2
  have ht₃ : lowerBinEdge b₀ ≤ b₀ := (lowerBinEdge_spec (hD.trans hb₀.le)).2
  change 3200 * C_B ≤ D' at hbig
  have hB : C_B ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hAB : A ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hdB : d ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hAB
  have hLB : L_cut ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hvB : velBound r C_B T A ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have px : PathOffset SD SL q r C_B T A W_const L_cut :=
    pathOffset_of_good hD ha hd hdD hρ hx hg hCB hC₃ hL hW hGD
      (show D' / 64 ≤ q.2 by linarith) (show q.2 ≤ b₀ - D' / 64 by linarith)
  have pX : PathOffset SD SL (q.1, X) r C_B T A W_const L_cut :=
    pathOffset_of_good hD ha hd hdD hρ hx hg' hCB hC₃ hL hW hGD
      (show D' / 64 ≤ X by unfold X; linarith) (show X ≤ b₀ - D' / 64 by unfold X; linarith)
  have hP : dP = -1 ∨ dP = 1 := valleyPDir_eq_neg_one_or_one _ _
  have hQ : dQ = -1 ∨ dQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  have hpQ : decide (dQ = -1) = !pOnLeft := by
    rw [← hp]; change _ = !decide (-dQ = -1)
    rcases hQ with h | h <;> simp [h]
  have hinner (dir : ℤ) (hdr : dir = -1 ∨ dir = 1) :
      PathInner SL q (sidePeakDate (SL.H q.1) q.1.2.2 dir) B :=
    (path_reference_side hD ha hd hdD hρ hx dir hdr).2.2.2 q.2 B
      (show ρ * D' ≤ q.2 / 12 by nlinarith [hρ.2]) hdB
  refine ⟨hB, hAB, hLB, by unfold pathRate; linarith [px.hlam2], ht, hp, px.hcons,
    (valley_H_Q_eq_and_nonneg_H_P SL hx.1.1 (bot_le.trans_lt hq.1) hx.1.2.2.1).1,
    ?_, px, pX, ?_, px.arm hB hAB hLB hvB dP hP _ hp, px.arm hB hAB hLB hvB dQ hQ _ hpQ,
    pX.arm hB hAB hLB hvB dP hP _ hp, pX.arm hB hAB hLB hvB dQ hQ _ hpQ,
    hinner dP hP, hinner dQ hQ, ?_⟩
  · obtain ⟨h₁, h₂, _⟩ := px.peak_dates dQ hQ
    by_cases he : valleyQDate (SL.H q.1) q.1.2.2 = valleyPDate (SL.H q.1) q.1.2.2
    · rw [he]
    have h := (lowerPair_valleyPDate_lexMax SL (by linarith : 0 ≤ D) hq
      hx.1.1 hg.1 hg.2.2.1 hg.2.1).2 _ h₁ h₂ he
    exact h.elim (fun h => h.le) (fun h => h.1.le)
  · obtain ⟨h₁, h₂⟩ := path_nested px pX (by unfold X; linarith)
    have hp' := pX.peak_dates dP hP
    have hq' := pX.peak_dates dQ hQ
    subst pOnLeft
    rcases hQ with h | h <;> unfold dQ at h <;>
      simp [dP, dQ, valleyPDate, valleyQDate, valleyPDir, h] at hp' hq' ⊢
    · exact ⟨h₁, hq'.1, hq'.2.2, hp'.2.2, hp'.2.1, h₂⟩
    · exact ⟨h₁, hp'.1, hp'.2.2, hq'.2.2, hq'.2.1, h₂⟩
  · intro K hcut g o hshift C_out hout
    exact isOutwardRecordAt_of_goodOffsetSet SD SL hD (by linarith) hC₃ (by linarith)
      hx.1 hg ht px.hcons g (px.hstep_single g) (px.hheight g) hshift hcut hout

/-! ## Tightness on the two offsets -/

private lemma path_loss {z ε : ℝ} {Z m : ℝ≥0∞} (hz : 0 < z) (hZ : z ≤ Z.toReal)
    (hε : 0 < ε) (hfin : m ≠ ⊤) (hm : m.toReal < z * ε / 4) :
    Z⁻¹ * m + ENNReal.ofReal (100 / 99) * Z⁻¹ * m < ENNReal.ofReal ε := by
  have hp := hz.trans_le hZ
  have hi := ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have h₁ := ENNReal.mul_ne_top hi hfin
  have h₂ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 100 / 99)) h₁
  rw [mul_assoc, ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩),
    ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv, inv_mul_eq_div]
  have hdiv : m.toReal / Z.toReal < ε / 4 := (div_lt_iff₀ hp).mpr (by nlinarith)
  linarith

variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}

/-- The active domain is measurable, so its complement costs zero under the trimmed law. -/
private lemma path_dom_meas (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    MeasurableSet (A.domAct n) := by
  let SL := L.SL (S.sub' (A.sub₀ n))
  let β := A.β_seq (A.sub₀ n)
  have hsel : MeasurableSet (A.valSel n) :=
    measurableSet_r15ValleySelection (SD_all _) SL (A.hBm n) (A.hGDm n) _ _ _ _ _ _ _ _
  exact Finset.measurableSet_biUnion (A.I_act n) fun idx _ =>
    ((measurableSet_r15TagSlice SL β hsel _ (A.J n) idx.2.1).inter
      ((measurable_r15TileIdx F _ β (1 / 128) _ idx.2.1) (measurableSet_singleton idx.2.2))).prod
      (measurableSet_r15TagTrimIoo _ _)

/-- Simultaneous tight path event for each trimmed entry. All constants and both functions of
the shift bound are fixed before the stage. The ratio only depends on the original selection. -/
theorem AsymptoticMainArraySeq.trimLaw_path_tight (A : AsymptoticMainArraySeq L SD_all S)
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hC₂ : 0 < L.C₂) (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp)
    (M_idx : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_B C_T d_shape L_cut c_vel B : ℝ) (outwardThreshold outwardBound : ℕ → ℝ),
      1 ≤ B ∧ 0 < c_vel ∧ ∀ᶠ n in atTop, ∃ G : Set (LiftState Torus × ℝ),
        MeasurableSet G ∧ A.trimLaw n Gᶜ < ENNReal.ofReal ε ∧
        ∀ q ∈ G, q ∈ A.domAct n ∧
          PathFacts (SD_all (S.sub' (A.sub₀ n))) (L.SL (S.sub' (A.sub₀ n))) q A.pOnLeft
            (pathRatio A.a_ref) C_B C_T d_shape ((M_idx + 1 : ℕ) : ℝ) L_cut c_vel B
            outwardThreshold outwardBound := by
  let z := (25 / 64 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2)
  have hz : 0 < z := by
    have h := ENNReal.toReal_strict_mono (limitingMeanExponent_lt_top D_plus D_minus hC).ne hℓ_lt
    rw [ENNReal.toReal_ofReal hℓ_nn] at h
    unfold z; linarith
  obtain ⟨C_B, _, C₃, C₄, L_cut, m₀, hCB, _, hL, hC₃, _, _, _, hev⟩ :=
    exists_goodOffsetSet_tight hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR M_idx (show 0 < z * ε / 4 by positivity)
  let T := unifTriConst F M₀ M_area L.C₁ L.C₂ C_B
  let d := pathShapeAdd A.d_shape C₃ C_B
  let r := pathRatio A.a_ref
  have hB : 1 ≤ pathBound r C_B T d L_cut :=
    (show 1 ≤ C_B by linarith).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hc : 0 < pathRate r := by unfold pathRate r; linarith [(pathRatio_bounds A.ha).2]
  refine ⟨C_B, T, d, L_cut, pathRate r, pathBound r C_B T d L_cut,
    outwardRecordCut C_B C₃ A.C_B0 m₀, outwardRecordConst C_B C₃ A.C_B0 m₀, hB, hc, ?_⟩
  filter_upwards [A.hsub₀_mono.tendsto_atTop.eventually hev,
    A.hsub₀_mono.tendsto_atTop.eventually (S.tendsto_D.eventually_ge_atTop (6400 * C_B))]
    with n ⟨GoodDisk, hGDm, _, hGD, hbad⟩ hbig
  let SL := L.SL (S.sub' (A.sub₀ n))
  let SD := SD_all (S.sub' (A.sub₀ n))
  let D := S.D_seq (A.sub₀ n)
  let E := GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀
  let scale : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => (q.1, (99 / 100 : ℝ) * q.2)
  have hE : MeasurableSet E := measurableSet_goodOffsetSet SD SL hGDm _ _ _ _
  have hscale : Measurable scale := measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hdom := path_dom_meas A n
  have hD : 1 ≤ D := A.hD1 n
  refine ⟨A.domAct n ∩ (E ∩ scale ⁻¹' E), hdom.inter (hE.inter (hE.preimage hscale)), ?_, ?_⟩
  · have hfin : valleyMeas SL D Eᶜ ≠ ⊤ := by
      have h₁ := (map_upperPairMap_le_and_total_mass_le SL hC₂ zero_lt_one
        (zero_lt_one.trans_le hD)).2.2
      have h₂ : highPairMeas SL 1 univ < ⊤ := by
        exact (highPairMeas_le_pairMeas SL 1 univ).trans_lt (pairMeas_univ_lt_top SL)
      exact ((measure_mono (subset_univ _)).trans_lt
        (h₁.trans_lt (ENNReal.add_lt_top.mpr ⟨h₂, ENNReal.ofReal_lt_top⟩))).ne
    have hzero : A.trimLaw n (A.domAct n)ᶜ = 0 := by
      rw [trimLaw, Measure.smul_apply, Measure.restrict_apply hdom.compl, compl_inter_self,
        measure_empty, smul_zero]
    have h₁ := A.trimLaw_dom n hE.compl
    rw [compl_inter, compl_inter, ← preimage_compl]
    refine (measure_union_le _ _).trans_lt ?_
    rw [hzero, zero_add]
    exact ((measure_union_le _ _).trans (add_le_add h₁.1 h₁.2)).trans_lt
      (path_loss hz (A.hZ_ge n) hε hfin hbad)
  · rintro q ⟨ha, hg, hg'⟩
    obtain ⟨idx, hi, hs, ht⟩ := mem_iUnion₂.mp ha
    have hq : q ∈ valleyDom SL D := A.hDom_sub n ha
    have hx : q.1 ∈ A.valSel n := hs.1.1.1
    have htrim := (r15TagTrimIoo_iff_trimmedOffsetDom SL hs.1.1.2.1 hs.1.2 q.2).mpr ht
    have hp : decide (valleyPDir (SL.H q.1) q.1.2.2 = -1) = A.pOnLeft :=
      (congrArg R15Tag.pOnLeft hs.1.2).trans (A.hI_spec n idx hi).2.1
    have hb : D < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by
      have h := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hq.1
      rwa [ENNReal.toReal_ofReal (by linarith)] at h
    have hDb := (dyadicBand_spec (hD.trans hb.le)).2.2.1
    refine ⟨ha, path_pair hD A.hCB6 A.ha (Nat.cast_nonneg _) (A.hds_le n) (A.hρ n)
      hx hq htrim hp hg hg' hCB hC₃ hL (by exact_mod_cast Nat.succ_pos M_idx) hGD ?_⟩
    change 6400 * C_B ≤ D at hbig
    linarith

end

end SmallParameterStandardMap.TwoPeak.R18
