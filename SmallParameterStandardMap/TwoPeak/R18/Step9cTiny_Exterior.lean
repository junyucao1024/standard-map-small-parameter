module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cTiny1_Valley
public import SmallParameterStandardMap.TwoPeak.R18.Step9cPath1_Defs
public import SmallParameterStandardMap.TwoPeak.R18.Step9cPert_Transfer

@[expose] public section

/-!
# R18. Bounded Q exterior shifts for tiny P samples

At the nearer exterior the Q velocity on the first path is bounded below by its
unit determinant. The relative transfer estimate and common tag preserve at
least half this bound on the other path. Its velocity decay bounds the depth
at the same date. The shape estimate then bounds the depth all the way to the
other exterior, so the midpoint of that interval controls its length.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}

namespace TinyShift

/-- Length bound obtained by applying the two-ended depth estimate at the midpoint. -/
private def width (C_B U : ℝ) := 2 * ((U + C_B) * C_B) ^ (5 / 4 : ℝ) + 1

private def endFactor (C_B C_T : ℝ) :=
  C_T * (2 + C_B) ^ C_T * Real.exp (2 * C_B)

/-- All thresholds are independent of the higher peak height. -/
private structure Large (C_B C_T B D : ℝ) : Prop where
  pow : (1000 : ℝ) ^ (10 : ℕ) ≤ D
  base : 1000 * (1 + 2 * B) ≤ D
  win : (2 * ((6 + C_B) * C_B) ^ (5 / 4 : ℝ) + 1) ^ (12 : ℕ) ≤ D
  step : polyExpThresh C_B (2 * C_B) (1 / 1000) ≤ D
  tri : polyExpThresh C_T C_T (1 / 2000) ≤ D
  close : (8 * endFactor C_B C_T) ^ 2 ≤ D

private lemma large_eventually (C_B C_T B : ℝ) : ∀ᶠ D : ℝ in atTop, Large C_B C_T B D := by
  filter_upwards [eventually_ge_atTop ((1000 : ℝ) ^ (10 : ℕ)),
    eventually_ge_atTop (1000 * (1 + 2 * B)),
    eventually_ge_atTop ((2 * ((6 + C_B) * C_B) ^ (5 / 4 : ℝ) + 1) ^ (12 : ℕ)),
    eventually_ge_atTop (polyExpThresh C_B (2 * C_B) (1 / 1000)),
    eventually_ge_atTop (polyExpThresh C_T C_T (1 / 2000)),
    eventually_ge_atTop ((8 * endFactor C_B C_T) ^ 2)] with D h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

variable {C_B C_T B D E : ℝ}

private lemma Large.window (h : Large C_B C_T B D) (hCB : 6 ≤ C_B) :
    width C_B (6 * D) ≤ D ^ (4 / 3 : ℝ) := by
  have hd : 1 ≤ D := by linarith only [h.pow]
  let A := (6 + C_B) * C_B
  have hA : 0 ≤ A := by unfold A; positivity
  have hpow : 2 * A ^ (5 / 4 : ℝ) + 1 ≤ D ^ (1 / 12 : ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity) h.win (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((12 : ℕ) : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one] at hh
    exact hh
  have hmul : (6 * D + C_B) * C_B ≤ A * D := by
    unfold A; rw [mul_right_comm (6 + C_B)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  calc
    _ ≤ 2 * (A * D) ^ (5 / 4 : ℝ) + 1 := by unfold width; gcongr
    _ ≤ (2 * A ^ (5 / 4 : ℝ) + 1) * D ^ (5 / 4 : ℝ) := by
      rw [Real.mul_rpow hA (by linarith)]
      linarith only [Real.one_le_rpow hd (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    _ ≤ D ^ (1 / 12 : ℝ) * D ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < D)]; congr 1; norm_num

private lemma Large.small (h : Large C_B C_T B D) : Real.exp (-D / 200) < 1 / 100 := by
  rw [neg_div, Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  linarith only [Real.add_one_le_exp (D / 200), h.pow]

section Arm

variable {C₁ C₂ k : ℝ} {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k}
    {SL : SectionStationaryLift h_mult b C F C₂ k}
    {p : Bool} {x : LiftState Torus} {off lam d_shape W L_cut c : ℝ} {th bd : ℕ → ℝ}
    (path : PathFacts SD SL (x, off) p lam C_B C_T d_shape W L_cut c B th bd)

local notation "oQ" => lowerEndDate SL (!p) (x, off)
local notation "Q" => r15DateQ SL x

include path

private lemma q_order : min 0 oQ ≤ Q ∧ Q ≤ max 0 oQ := by
  have h := path.horder
  cases p <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    r15DateQ] at h ⊢ <;> omega

private lemma date_bounds {i : ℤ} (hl : min 0 oQ ≤ i) (hr : i ≤ max 0 oQ) :
    lowerEndDate SL true (x, off) ≤ i ∧ i ≤ lowerEndDate SL false (x, off) := by
  have h := path.horder
  cases p <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h hl hr <;> omega

private lemma depth_lb {i : ℤ} (hl : min 0 oQ ≤ i) (hr : i ≤ max 0 oQ) :
    -B ≤ off + SL.H x i := by
  have hd := date_bounds path hl hr
  have h := path.hx.hend true i ((min_le_left _ _).trans hd.1) (hd.2.trans (le_max_right _ _))
  have hp : 0 ≤ C_B := by linarith only [path.hx.hCB6]
  rw [← Nat.cast_min] at h
  refine le_trans ?_ h
  rw [← zero_sub B]
  exact sub_le_sub (by positivity) path.hCB

private lemma width_le {i : ℤ} (hl : min 0 oQ ≤ i) (hr : i ≤ max 0 oQ) {U : ℝ}
    (hU : ∀ j : ℤ, min i oQ ≤ j → j ≤ max i oQ → off + SL.H x j ≤ U) :
    ((i - oQ).natAbs : ℝ) ≤ width C_B U := by
  let z := (i + oQ) / 2
  have hz := date_bounds path (i := z) (by unfold z; omega) (by unfold z; omega)
  have he := path.hx.hend true z ((min_le_left _ _).trans hz.1) (hz.2.trans (le_max_right _ _))
  rw [← Nat.cast_min] at he
  let d := min (z - lowerEndDate SL true (x, off)).natAbs (z - lowerEndDate SL false (x, off)).natAbs
  have hd : (i - oQ).natAbs ≤ 2 * d + 1 := by
    have hi := date_bounds path hl hr
    dsimp only [d, z]
    cases p <;> simp only [Bool.not_true, Bool.not_false] <;> omega
  have hb : (d : ℝ) ^ (4 / 5 : ℝ) ≤ (U + C_B) * C_B := by
    apply (div_le_iff₀ (by linarith only [path.hx.hCB6] : 0 < C_B)).mp
    exact (sub_le_iff_le_add.mp (he.trans (hU z (by unfold z; omega) (by unfold z; omega))))
  have hp := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [← Real.rpow_mul (Nat.cast_nonneg d), show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num,
    Real.rpow_one] at hp
  have hd' : ((i - oQ).natAbs : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast hd
  unfold width; linarith only [hd', hp]

/-- The terminal transfer has a constant loss after multiplication by `exp (-off)`. -/
private lemma endpoint_transfer :
    eucOpNorm (transferMat (F.sec k).returnDeriv x.1 0 oQ) ≤
      endFactor C_B C_T * Real.exp off := by
  have h0 := date_bounds path (min_le_left _ _) (le_max_left _ _)
  have ho := date_bounds path (min_le_right _ _) (le_max_right _ _)
  have ht := path.hx.triangle h0.1 h0.2 ho.1 ho.2 (m := -C_B) fun i hl hr => by
    have hd := date_bounds path hl hr
    have hh := path.hx.hend true i ((min_le_left _ _).trans hd.1) (hd.2.trans (le_max_right _ _))
    rw [← Nat.cast_min] at hh
    have hp := path.hx.hCB6
    refine le_trans ?_ hh
    rw [← zero_sub C_B]
    exact sub_le_sub (by positivity) le_rfl
  have hCB := path.hx.hCB6
  have hCT := path.hx.hCT2
  dsimp only at ht
  rw [SL.H_zero, abs_neg, abs_of_pos (by linarith : 0 < C_B)] at ht
  unfold endFactor
  rw [mul_assoc, ← Real.exp_add]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [(path.hx.hheight (!p)).1])) (by positivity))

/-- The minimum needed in the triangle bound can be chosen directly from the depth
at the target. This works on either side of the peak. -/
private lemma arm_transfer (h : Large C_B C_T B D)
    (hoff : 0 ≤ off) (hE : off ≤ E) (hE' : E ≤ 2 * D) (hb : rise SL x ≤ E + 1)
    (i : ℤ) (hl : min 0 oQ ≤ i) (hr : i ≤ max 0 oQ) :
    eucOpNorm (transferMat (F.sec k).returnDeriv x.1 0 i) ≤ Real.exp (E + D / 500) := by
  have h0 := date_bounds path (min_le_left _ _) (le_max_left _ _)
  have hi := date_bounds path hl hr
  have hB : 0 ≤ B := by linarith only [path.hCB, path.hx.hCB6]
  have hD : 1 ≤ D := by linarith only [h.pow]
  have hQ := q_order path
  have hsh := path.hQ.hshape i (by omega) (by omega)
  let m := min off ((off + SL.H x i - 2 * B) / 2)
  have hm : ∀ s : ℤ, min 0 i ≤ s → s ≤ max 0 i → m ≤ off + SL.H x s := by
    intro s hs hs'
    by_cases hin : min 0 Q ≤ s ∧ s ≤ max 0 Q
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (path.hinnerQ _ hin.1 hin.2).1)
    have hss : off + SL.H x i ≤ lam * (off + SL.H x s) + B :=
      hsh.2 s (by change min Q i ≤ s; omega) (by change s ≤ max Q i; omega)
    have hds := depth_lb path (i := s) (by omega) (by omega)
    refine (min_le_right _ _).trans ?_
    nlinarith only [hss, hds, hB, path.hx.hlam1, path.hx.hlam2]
  have hm_abs : |m| ≤ 2 * D := by
    rw [abs_le]
    exact ⟨le_min (by linarith) (by linarith only [depth_lb path hl hr, h.base, hD]),
      (min_le_left _ _).trans (hE.trans hE')⟩
  have he : off + (off + SL.H x i) - 2 * m ≤ E + (1 + 2 * B) := by
    have hpk : SL.H x Q ≤ E + 1 := path.hHQeq.trans_le hb
    have htop : SL.H x i ≤ SL.H x Q + B := hsh.1
    unfold m
    rcases min_choice off ((off + SL.H x i - 2 * B) / 2) with hh | hh <;>
      rw [hh] <;> linarith only [hpk, htop, hE, hB]
  have hCT := path.hx.hCT2
  have hp : C_T * (2 + |m|) ^ C_T ≤ Real.exp (D / 1000) := by
    calc
      _ ≤ C_T * (2 + 2 * D) ^ C_T := by gcongr
      _ ≤ Real.exp ((1 / 2000 : ℝ) * (2 * D)) :=
        poly_le_exp_of_ge (by positivity) (by positivity) (by norm_num)
          (h.tri.trans (by linarith))
      _ = _ := by congr 1; ring
  have ht := path.hx.triangle h0.1 h0.2 hi.1 hi.2 hm
  dsimp only at ht
  rw [SL.H_zero, add_zero] at ht
  refine ht.trans ((mul_le_mul hp (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [h.base]

private lemma arm_window (h : Large C_B C_T B D) (hE : off ≤ E) (hE' : E ≤ 2 * D)
    (hb : rise SL x ≤ E + 1) (i : ℤ) (hl : min 0 oQ ≤ i) (hr : i ≤ max 0 oQ) :
    ((i - oQ).natAbs : ℝ) ≤ D ^ (4 / 3 : ℝ) := by
  refine (width_le path hl hr (U := 6 * D) ?_).trans (h.window path.hx.hCB6)
  intro j hj hj'
  have hpk : SL.H x Q ≤ E + 1 := path.hHQeq.trans_le hb
  have htop : SL.H x j ≤ SL.H x Q + B := (path.hQ.hshape j (by omega) (by omega)).1
  linarith only [htop, hpk, hE, hE', h.base, h.pow]

private lemma arm_step (h : Large C_B C_T B D) (hE : off ≤ E) (hE' : E ≤ 2 * D)
    (hb : rise SL x ≤ E + 1) (i : ℤ) (hl : min 0 oQ ≤ i) (hr : i ≤ max 0 oQ) :
    (F.sec k).stepBound (x.1 i) * Real.exp (-D / 128) ≤ 1 / 100 := by
  have hd : 1 ≤ D := by linarith only [h.pow]
  have hCB := path.hx.hCB6
  have hlen := arm_window path h hE hE' hb i hl hr
  have hbase : 2 + ((i - oQ).natAbs : ℝ) ≤ (2 + D) ^ (2 : ℝ) := by
    have hs := Real.rpow_le_rpow_of_exponent_le hd (show (4 / 3 : ℝ) ≤ 2 by norm_num)
    rw [Real.rpow_two] at hs ⊢
    nlinarith
  have hpoly : (F.sec k).stepBound (x.1 i) ≤ Real.exp ((1 / 1000 : ℝ) * D) := by
    calc
      _ ≤ C_B * (2 + ((i - oQ).natAbs : ℝ)) ^ C_B := path.hx.hstep_single (!p) i
      _ ≤ C_B * ((2 + D) ^ (2 : ℝ)) ^ C_B := by gcongr
      _ = C_B * (2 + D) ^ (2 * C_B) := by rw [Real.rpow_mul (by positivity)]
      _ ≤ _ := poly_le_exp_of_ge (by positivity) (by positivity) (by norm_num) h.step
  refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith : 1 / 1000 * D + -D / 128 ≤ -D / 200)).trans h.small.le

/-- A lower velocity at any date past Q forces a bounded distance from this path's
own exterior. By shape, every subsequent depth is bounded by the same constant. -/
private lemma near_of_velocity {i : ℤ} (hl : min Q oQ ≤ i) (hr : i ≤ max Q oQ)
    (hv : Real.exp off / 2 ≤ norm2 (heightFrameVec SL x Q i)) :
    ((i - oQ).natAbs : ℝ) ≤ width C_B (2 * (2 * B / c) + B) := by
  have hQ := q_order path
  have hB : 0 ≤ B := by linarith only [path.hCB, path.hx.hCB6]
  have hunit : normSq2 (x.2.1 Q) = 1 := by
    have hh := congrArg (· ^ 2) (path.hcons.2 Q).2.2.2.2.1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hh
  let v := unitSectorAxis (signedPeakSector (x.2.1 Q))
  have hdet : 1 / 2 ≤ det2 (x.2.1 Q) v := by
    refine le_trans ?_ (signedPeakSector_spec hunit).2.1
    exact one_div_le_one_div_of_le (by positivity) (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  have hvel := path.hQ.hvel v (norm2_unitSectorAxis _).le hdet i hl hr
  have hlo : 1 / 2 ≤ norm2 (Real.exp (-off) • heightFrameVec SL x Q i) := by
    rw [norm2_smul_eq, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_eq_div,
      le_div_iff₀ (Real.exp_pos _)]
    linarith only [hv]
  have hup : 1 / 2 ≤ B * Real.exp (-c * (off + SL.H x i)) := by
    refine hlo.trans ?_
    rw [heightFrameVec_eq_signedPeakSector SL (J := Q) (i := i) (x := x) hunit]
    change norm2 (_ • sl2MatApp _ _) ≤ _
    rw [← sl2MatApp_smul, smul_smul, ← mul_div_assoc, ← Real.exp_add,
      show -off + -SL.H x Q = -SL.H x Q - off by ring]
    exact hvel
  have hdep : off + SL.H x i ≤ 2 * B / c := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at hup
    rw [le_div_iff₀ path.hvel_pos]
    linarith only [hup, Real.add_one_le_exp (c * (off + SL.H x i))]
  refine width_le path (by omega) (by omega) ?_
  intro j hj hj'
  have hsh := (path.hQ.hshape j (by omega) (by omega)).2 i
    (by change min Q j ≤ i; omega) (by change i ≤ max Q j; omega)
  have hlam := mul_le_mul_of_nonneg_left hdep (show 0 ≤ lam by linarith only [path.hx.hlam1])
  have hnn := div_nonneg (mul_nonneg zero_le_two hB) path.hvel_pos.le
  have ht := mul_le_mul_of_nonneg_right path.hx.hlam2.le hnn
  exact hsh.trans (add_le_add_left (hlam.trans ht) _)

end Arm

/-- The two errors are the relative change of transfer times the second column,
and the first transfer applied to the difference of the tagged columns. -/
private lemma velocity_error (h : Large C_B C_T B D) {off : ℝ}
    {M N : Matrix (Fin 2) (Fin 2) ℝ} {v w : ℝ × ℝ}
    (ht : eucOpNorm M ≤ endFactor C_B C_T * Real.exp off)
    (hd : eucOpNorm (N - M) ≤ eucOpNorm M * (2 * Real.exp (-D / 128)))
    (hw : norm2 w ≤ Real.exp (D / 1000))
    (hdw : norm2 (w - v) ≤ 2 * Real.exp (-Real.sqrt D)) :
    norm2 (matApp N w - matApp M v) ≤ Real.exp off / 2 := by
  have hD : 1000000 ≤ D := by linarith only [h.pow]
  have hs : Real.sqrt D ≤ D / 1000 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hD]
  have he : Real.exp (-D / 128) * Real.exp (D / 1000) ≤ Real.exp (-Real.sqrt D) := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have hm : 0 ≤ eucOpNorm M := norm_nonneg _
  have h1 : norm2 (matApp (N - M) w) ≤ eucOpNorm M * (2 * Real.exp (-Real.sqrt D)) := by
    refine (norm2_matApp_le_eucOpNorm _ _).trans
      ((mul_le_mul hd hw (norm2_nonneg' _) (by positivity)).trans ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he zero_le_two) hm
  have h2 := (norm2_matApp_le_eucOpNorm M (w - v)).trans (mul_le_mul_of_nonneg_left hdw hm)
  have h3 : 8 * endFactor C_B C_T * Real.exp (-Real.sqrt D) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    have h4 := Real.sqrt_le_sqrt h.close
    rw [Real.sqrt_sq_eq_abs] at h4
    linarith only [le_abs_self (8 * endFactor C_B C_T), h4, Real.add_one_le_exp (Real.sqrt D)]
  rw [show matApp N w - matApp M v = matApp (N - M) w + matApp M (w - v) by
    ext <;> simp [matApp] <;> ring]
  refine (norm2_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right ht (Real.exp_pos (-Real.sqrt D)).le,
    mul_le_mul_of_nonneg_right h3 (Real.exp_pos off).le]

private lemma transport {k C₂ : ℝ} {SL : SectionStationaryLift h_mult b C F C₂ k}
    {x : LiftState Torus} (hc : IsConsistentSectionOrbit F k x.1 (SL.H x) x.2.1) (i : ℤ) :
    matApp (transferMat (F.sec k).returnDeriv x.1 0 i) (column SL x) =
      heightFrameVec SL x (r15DateQ SL x) i := by
  unfold column heightFrameVec
  dsimp only
  change sl2MatApp _ (sl2MatApp _ _) = _
  rw [← sl2MatApp_mul, transferMat_mul_of_det_one (fun t => (hc.2 t).2.2.2.1)]
  rfl

end TinyShift

open TinyShift

namespace AsymptoticMainArraySeq

variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S)
    {lam C_B C_T d_shape W L_cut c B : ℝ} {th bd : ℕ → ℝ}

local notation "liftAt" n:max => L.SL (S.sub' (A.sub₀ n))
local notation "dataAt" n:max => SD_all (S.sub' (A.sub₀ n))
local notation "betaAt" n:max => A.β_seq (A.sub₀ n)

/-- The scaled comparison velocity stays above `1/2` at the original Q exterior.
Only the original path supplies the estimates for the disk. -/
private lemma tiny_velocity_lower {n : ℕ} {x y : LiftState Torus} {off D E : ℝ}
    (path : PathFacts (dataAt n) (liftAt n) (x, off) A.pOnLeft lam C_B C_T d_shape W L_cut c B th bd)
    (hc : IsConsistentSectionOrbit F (ks (L.sub (S.sub' (A.sub₀ n)))) y.1 ((liftAt n).H y) y.2.1)
    (h : Large C_B C_T B D) (hoff : 0 ≤ off) (hE : off ≤ E) (hE' : E ≤ 2 * D)
    (hx : Valley (liftAt n) (A.B_torus n) x D E) (hy : Valley (liftAt n) (A.B_torus n) y D E)
    (hp : Paired (liftAt n) x y D E) :
    let SL := liftAt n
    Real.exp off / 2 ≤ norm2 (heightFrameVec SL y (r15DateQ SL y)
      (lowerEndDate SL (!A.pOnLeft) (x, off))) := by
  intro SL
  let o := lowerEndDate SL (!A.pOnLeft) (x, off)
  let k := ks (L.sub (S.sub' (A.sub₀ n)))
  have hD : 1 ≤ D := by linarith only [h.pow]
  have hBD : B ≤ D := by linarith only [h.base, hD]
  have hwin : ∀ i, min 0 o ≤ i → i ≤ max 0 o →
      ((i - o).natAbs : ℝ) ≤ W * D ^ (4 / 3 : ℝ) := fun i hi hj =>
    (arm_window path h hE hE' hx.peak i hi hj).trans
      (le_mul_of_one_le_left (by positivity) path.hx.hW1)
  obtain ⟨m, hm⟩ := hp.pos
  let ζ := (F.phaseLift k (y.1 0) + (m : ℝ) - F.phaseLift k (x.1 0),
    (F.sec k).energy (y.1 0) - (F.sec k).energy (x.1 0))
  have hsmall : Real.exp (D ^ (9 / 10 : ℝ)) * Real.exp (E + D / 500) * norm2 ζ ≤
      Real.exp (-D / 128) := by
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have ht := rpow_nine_tenths_le_mul (by norm_num : (0 : ℝ) < 1 / 1000) hD
      (by rw [one_div, inv_inv]; exact h.pow)
    linarith only [hD, ht]
  have hd := real_transfer_change_le (dataAt n) (A.hB0 n) (A.hB_step n) (A.hB_avoid n)
    (orb := x.1) (orb' := y.1) (ζ := ζ)
    (fun i => ⟨(path.hcons.2 i).1, (path.hcons.2 i).2.2.1⟩)
    (fun i => ⟨(hc.2 i).1, (hc.2 i).2.2.1⟩) hy.avoid path.hQ.hdisk hBD (by linarith)
    (min_le_left 0 o) (le_max_left 0 o) (hwin _ le_rfl min_le_max) (hwin _ min_le_max le_rfl)
    (arm_transfer path h hoff hE hE' hx.peak) (arm_step path h hE hE' hx.peak) hsmall
    ((Real.exp_le_exp.mpr (by linarith only [hD])).trans_lt h.small)
    hp.sheet rfl ⟨m, rfl⟩ o (min_le_right _ _) (le_max_right _ _)
  have herr := velocity_error h (endpoint_transfer path) hd hy.size hp.vec
  rw [transport path.hcons, transport hc] at herr
  have hlo : Real.exp off ≤ norm2 (heightFrameVec SL x (r15DateQ SL x) o) := by
    have hdet := (heightFrameVec_det_and_diff SL path.hcons).1 (r15DateQ SL x) o
    have hle := abs_det2_le_norm2_mul (x.2.1 o)
      (Real.exp (SL.H x o) • heightFrameVec SL x (r15DateQ SL x) o)
    rw [hdet, abs_one, (path.hcons.2 o).2.2.2.2.1, one_mul, norm2_smul_eq,
      abs_of_pos (Real.exp_pos _)] at hle
    have hlevel : off ≤ -SL.H x o := by linarith only [(path.hx.hheight (!A.pOnLeft)).1]
    refine (Real.exp_le_exp.mpr hlevel).trans ?_
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]; exact hle
  have ht := norm2_sub_le' (heightFrameVec SL y (r15DateQ SL y) o)
    (heightFrameVec SL y (r15DateQ SL y) o - heightFrameVec SL x (r15DateQ SL x) o)
  rw [sub_sub_cancel] at ht
  linarith only [ht, hlo, herr]

/-- Tiny exact P samples change the Q exterior date by a bounded amount.
The two paths may use different constants in all deterministic estimates.
No lower bound on the tiny parameter or upper bound on the P height is needed. -/
theorem tiny_Q_exterior_shift {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {x y : ℕ → LiftState Torus} {off τ : ℕ → ℝ}
    {lam' C_B' C_T' d_shape' W' L_cut' c' B' : ℝ} {th' bd' : ℕ → ℝ}
    (h : ∀ᶠ n in atTop,
      let SL := liftAt (φ n)
      let SD := dataAt (φ n)
      let β := betaAt (φ n)
      let k := ks (L.sub (S.sub' (A.sub₀ (φ n))))
      let P := r15DateP SL (x n)
      let v := unitSectorAxis (r15TagOf SL β (x n)).s_P
      (x n, off n) ∈ A.domAct (φ n) ∧ y n ∈ A.valSel (φ n) ∧
      PathFacts SD SL (x n, off n) A.pOnLeft lam C_B C_T d_shape W L_cut c B th bd ∧
      PathFacts SD SL (y n, off n) A.pOnLeft lam' C_B' C_T' d_shape' W' L_cut' c' B' th' bd' ∧
      r15BandOf SL (y n) = r15BandOf SL (x n) ∧
      r15TagOf SL β (y n) = r15TagOf SL β (x n) ∧
      r15DateP SL (y n) = P ∧
      (F.phaseLift k ((y n).1 P) - F.phaseLift k ((x n).1 P),
       (F.sec k).energy ((y n).1 P) - (F.sec k).energy ((x n).1 P)) =
        (Real.exp (-SL.H (x n) P - off n) * τ n / det2 ((x n).2.1 P) v) • v ∧
      |τ n| ≤ Real.exp (-(8 / 5 : ℝ) * (lowerBinEdge (rise SL (x n)) - off n))) :
    ∃ K : ℕ, ∀ᶠ n in atTop,
      let SL := liftAt (φ n)
      |lowerEndDate SL (!A.pOnLeft) (y n, off n) -
        lowerEndDate SL (!A.pOnLeft) (x n, off n)| ≤ (K : ℤ) := by
  let D := fun n => dyadicBand (rise (liftAt (φ n)) (x n))
  have hD : Tendsto D atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).comp hφ)
    exact h.mono fun n hn => (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_add_right (φ n) 40)).trans ((A.hb_grow _).trans (A.tiny_active_band hn.1))
  let U := width C_B (2 * (2 * B / c) + B)
  let V := width C_B' (2 * (2 * B' / c') + B')
  let K := Nat.ceil (max U V)
  have hK : max U V ≤ (K : ℝ) := Nat.le_ceil _
  refine ⟨K, ?_⟩
  filter_upwards [h, hD.eventually (large_eventually C_B C_T B),
    hD.eventually (large_eventually C_B' C_T' B'),
    hD.eventually_ge_atTop (polyExpThresh (8 * A.C_T0) A.C_T0 (1 / 1000))] with
    n ⟨hx, hy, px, py, hband, htag, hP, hmove, hτ⟩ hlarge hlarge' hpoly
  intro SL
  obtain ⟨hoff, hE, hE', vx, vy, hp⟩ :=
    A.tiny_valley_pair hx hy hband htag hP hmove hτ hpoly
  let ox := lowerEndDate SL (!A.pOnLeft) (x n, off n)
  let oy := lowerEndDate SL (!A.pOnLeft) (y n, off n)
  have hside : (0 ≤ ox ∧ 0 ≤ oy) ∨ (ox ≤ 0 ∧ oy ≤ 0) := by
    unfold ox oy lowerEndDate
    cases A.pOnLeft <;> simp
  have horder : (min (r15DateQ SL (y n)) oy ≤ ox ∧ ox ≤ max (r15DateQ SL (y n)) oy) ∨
      (min (r15DateQ SL (x n)) ox ≤ oy ∧ oy ≤ max (r15DateQ SL (x n)) ox) := by
    have h₁ : min 0 ox ≤ r15DateQ SL (x n) ∧ r15DateQ SL (x n) ≤ max 0 ox := q_order px
    have h₂ : min 0 oy ≤ r15DateQ SL (y n) ∧ r15DateQ SL (y n) ≤ max 0 oy := q_order py
    have h₃ : r15DateQ SL (y n) = r15DateQ SL (x n) := hp.date
    omega
  change |oy - ox| ≤ (K : ℤ)
  rcases horder with hxy | hyx
  · have hv := A.tiny_velocity_lower px py.hcons hlarge hoff hE hE' vx vy hp
    have hw : ((ox - oy).natAbs : ℝ) ≤ V := near_of_velocity py hxy.1 hxy.2 hv
    have hu : (ox - oy).natAbs ≤ K := Nat.cast_le.mp (hw.trans ((le_max_right _ _).trans hK))
    rw [abs_le]; omega
  · have hv := A.tiny_velocity_lower py px.hcons hlarge' hoff hE hE' vy vx hp.symm
    have hw : ((oy - ox).natAbs : ℝ) ≤ U := near_of_velocity px hyx.1 hyx.2 hv
    have hu : (oy - ox).natAbs ≤ K := Nat.cast_le.mp (hw.trans ((le_max_left _ _).trans hK))
    rw [abs_le]; omega

end AsymptoticMainArraySeq

end

end SmallParameterStandardMap.TwoPeak.R18
