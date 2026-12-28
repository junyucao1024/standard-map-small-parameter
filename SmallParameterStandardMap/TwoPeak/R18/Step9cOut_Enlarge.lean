module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cPath1_Defs

@[expose] public section

/-!
# R18 Step 9c. A common constant for path estimates

Enlarge the path constant and decrease the velocity exponent. Near the exterior the
relative height can be negative, so the velocity bound needs a factor `exp (c_vel * B)`.
The two-ended step and depth estimates below use the same enlarged constant.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s} {q : LiftState Torus × ℝ}
    {lam C_B C_T d_shape W_const L_cut c_vel B c' B' : ℝ}
    {outwardThreshold outwardBound : ℕ → ℝ} {pOnLeft : Bool} {J : ℤ}

lemma PathInner.enlarge (h : PathInner SL q J B) (hB' : B ≤ B') : PathInner SL q J B' := by
  intro t hl hr
  obtain ⟨ht, hs⟩ := h t hl hr
  exact ⟨ht, fun s hsl hsr => (hs s hsl hsr).trans (add_le_add_right hB' _)⟩

lemma PathArm.enlarge (h : PathArm SL q J pOnLeft lam W_const c_vel B)
    (hB : 1 ≤ B) (hB' : B ≤ B') (hBexp : B * Real.exp (c_vel * B) ≤ B')
    (hc : 0 < c') (hc' : c' ≤ c_vel) :
    PathArm SL q J pOnLeft lam W_const c' B' := by
  refine ⟨h.hheight.trans hB', h.hmin, ?_, fun m hm => h.hdisk m (hB'.trans hm), ?_⟩
  · intro o t hl hr
    obtain ⟨ht, hs⟩ := h.hshape t hl hr
    exact ⟨ht.trans (add_le_add_right hB' _),
      fun s hsl hsr => (hs s hsl hsr).trans (add_le_add_right hB' _)⟩
  · intro v hv hdet o t hl hr
    let y := q.2 + SL.H q.1 t
    have hy : -B ≤ y := by
      unfold y
      linarith only [(abs_le.mp h.hheight).1, h.hmin t hl hr]
    have hB0 := zero_le_one.trans hB
    have he : -c_vel * y ≤ c_vel * B + -c' * y := by
      have hprod := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hc')
      linarith only [hprod, mul_nonneg hc.le hB0]
    refine (h.hvel v hv hdet t hl hr).trans ?_
    calc
      B * Real.exp (-c_vel * y) ≤ B * Real.exp (c_vel * B + -c' * y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hB0
      _ = B * Real.exp (c_vel * B) * Real.exp (-c' * y) := by rw [Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hBexp (Real.exp_pos _).le

namespace PathFacts

variable (h : PathFacts SD SL q pOnLeft lam C_B C_T d_shape W_const L_cut c_vel B
  outwardThreshold outwardBound)

include h

/-- Use one common path constant and a possibly smaller positive velocity exponent. -/
lemma enlarge (hB : 1 ≤ B) (hB' : B ≤ B') (hBexp : B * Real.exp (c_vel * B) ≤ B')
    (hc : 0 < c') (hc' : c' ≤ c_vel) :
    PathFacts SD SL q pOnLeft lam C_B C_T d_shape W_const L_cut c' B'
      outwardThreshold outwardBound :=
  ⟨h.hCB.trans hB', h.hd.trans hB', h.hL.trans hB', hc, h.htrim, h.hleft, h.hcons,
    h.hHQeq, h.hHQP, h.hx, h.hX, h.horder,
    h.hP.enlarge hB hB' hBexp hc hc', h.hQ.enlarge hB hB' hBexp hc hc',
    h.hPX.enlarge hB hB' hBexp hc hc', h.hQX.enlarge hB hB' hBexp hc hc',
    h.hinnerP.enlarge hB', h.hinnerQ.enlarge hB', h.hout⟩

private lemma step_mono {d : ℝ} (hd : 0 ≤ d) :
    C_B * (2 + d) ^ C_B ≤ B * (2 + d) ^ B :=
  mul_le_mul h.hCB (Real.rpow_le_rpow_of_exponent_le (by linarith) h.hCB)
    (by positivity) (by linarith [h.hx.hCB6, h.hCB])

private lemma depth_anti {d : ℝ} (hd : 0 ≤ d) :
    d ^ (4 / 5 : ℝ) / B - B ≤ d ^ (4 / 5 : ℝ) / C_B - C_B :=
  sub_le_sub (div_le_div_of_nonneg_left (by positivity) (by linarith [h.hx.hCB6]) h.hCB) h.hCB

lemma hstep (t : ℤ) :
    (F.sec k_s).stepBound (q.1.1 t) ≤ B *
      (2 + (min (t - lowerEndDate SL pOnLeft q).natAbs
        (t - lowerEndDate SL (!pOnLeft) q).natAbs : ℝ)) ^ B :=
  (h.hx.hstep pOnLeft t).trans (h.step_mono (by positivity))

lemma hstepX (t : ℤ) :
    (F.sec k_s).stepBound (q.1.1 t) ≤ B *
      (2 + (min (t - lowerEndDate SL pOnLeft (q.1, (99 / 100 : ℝ) * q.2)).natAbs
        (t - lowerEndDate SL (!pOnLeft) (q.1, (99 / 100 : ℝ) * q.2)).natAbs : ℝ)) ^ B :=
  (h.hX.hstep pOnLeft t).trans (h.step_mono (by positivity))

lemma hend (t : ℤ)
    (hl : min (lowerEndDate SL pOnLeft q) (lowerEndDate SL (!pOnLeft) q) ≤ t)
    (hr : t ≤ max (lowerEndDate SL pOnLeft q) (lowerEndDate SL (!pOnLeft) q)) :
    ((min (t - lowerEndDate SL pOnLeft q).natAbs
      (t - lowerEndDate SL (!pOnLeft) q).natAbs : ℝ) ^ (4 / 5 : ℝ)) / B - B ≤
        q.2 + SL.H q.1 t :=
  (h.depth_anti (by positivity)).trans (h.hx.hend pOnLeft t hl hr)

lemma hendX (t : ℤ)
    (hl : min (lowerEndDate SL pOnLeft (q.1, (99 / 100 : ℝ) * q.2))
      (lowerEndDate SL (!pOnLeft) (q.1, (99 / 100 : ℝ) * q.2)) ≤ t)
    (hr : t ≤ max (lowerEndDate SL pOnLeft (q.1, (99 / 100 : ℝ) * q.2))
      (lowerEndDate SL (!pOnLeft) (q.1, (99 / 100 : ℝ) * q.2))) :
    ((min (t - lowerEndDate SL pOnLeft (q.1, (99 / 100 : ℝ) * q.2)).natAbs
      (t - lowerEndDate SL (!pOnLeft) (q.1, (99 / 100 : ℝ) * q.2)).natAbs : ℝ) ^
        (4 / 5 : ℝ)) / B - B ≤ (99 / 100 : ℝ) * q.2 + SL.H q.1 t :=
  (h.depth_anti (by positivity)).trans (h.hX.hend pOnLeft t hl hr)

end PathFacts

end

end SmallParameterStandardMap.TwoPeak.R18
