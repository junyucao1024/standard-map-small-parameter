module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3a1_HeightFrameDefs

@[expose] public section

/-!
# Exact peak axes for rounded moves in R16

The exterior shift and recentering theorems use an exact real displacement at the peak.
For the main column moves the rounding error can be absorbed into the axis. The original
and displaced paths then remain genuine section orbits. The same axis is transverse at
both peaks and the change in the parameter tends to zero.

At any observation date the bracket on the displaced path is exactly its value at the
peak. This gives a common correction factor for the bracket and the reverse parameter.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped Topology

noncomputable section

/-! ## Bracket and reverse parameter -/

/-- Transport the bracket from a primed peak to an arbitrary primed observation date.
The common level offset `Y` cancels. The denominator `d` is the unprimed determinant. -/
theorem hbr_exact {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb' : ℤ → Torus} {H' : ℤ → ℝ} {e' : ℤ → ℝ × ℝ}
    (hcons' : IsConsistentSectionOrbit F k_s orb' H' e')
    (J O' : ℤ) (v : ℝ × ℝ) (H Y d : ℝ) :
    det2 (Real.exp (H' O' + Y) • e' O')
      (matApp (transferMat (F.sec k_s).returnDeriv orb' J O')
        ((Real.exp (-H - Y) / d) • v)) =
      Real.exp (H' J - H) * (det2 (e' J) v / d) := by
  let T := transferMat (F.sec k_s).returnDeriv orb' J O'
  have hdet : T.det = 1 := transferMat_det_one (fun i => (hcons'.2 i).2.2.2.1) J O'
  have hE : matApp T (Real.exp (H' J + Y) • e' J) = Real.exp (H' O' + Y) • e' O' := by
    rw [show matApp T (Real.exp (H' J + Y) • e' J) =
          Real.exp (H' J + Y) • matApp T (e' J) from sl2MatApp_smul _ _ _,
      show matApp T (e' J) = _ from transferMat_app_e hcons' J O', smul_smul,
      ← Real.exp_add, show H' J + Y + (H' O' - H' J) = H' O' + Y by ring]
  rw [← hE, det2_matApp_of_det_one hdet, det2_smul_left, det2_smul_right,
    show H' J - H = H' J + Y + (-H - Y) by ring, Real.exp_add (H' J + Y) (-H - Y)]
  ring

/-- Two uniformly transverse axes whose determinants differ by a vanishing error
have determinant ratio tending to one. No convergence of the axes is required. -/
lemma peak_axis_ratio_tendsto_one {d d' : ℕ → ℝ}
    (hd : ∀ᶠ n in atTop, 1 / 4 ≤ d n)
    (hdiff : Tendsto (fun n => d' n - d n) atTop (𝓝 0)) :
    Tendsto (fun n => d' n / d n) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n => (d' n - d n) / d n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 4 * |d' n - d n|) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using hdiff.abs.const_mul 4
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hd] with n hn
    have hp : 0 < d n := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hn (abs_nonneg (d' n - d n))]
  have hlim := hzero.add_const 1
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [hd] with n hn
  have hp : d n ≠ 0 := by linarith
  rw [sub_div, div_self hp, sub_add_cancel]

/-- The bracket factor tends to one, and the reverse move has the opposite limiting
parameter. The two peaks may both escape to unbounded heights. -/
theorem peak_shift_parameter_limits {d d' H H' t : ℕ → ℝ} {τ : ℝ}
    (hd : ∀ᶠ n in atTop, 1 / 4 ≤ d n)
    (hdiff : Tendsto (fun n => d' n - d n) atTop (𝓝 0))
    (hH : Tendsto (fun n => H' n - H n) atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 τ)) :
    Tendsto (fun n => Real.exp (H' n - H n) * (d' n / d n)) atTop (𝓝 1) ∧
    Tendsto (fun n => -t n * (Real.exp (H' n - H n) * (d' n / d n))) atTop (𝓝 (-τ)) := by
  have hratio := (Real.continuous_exp.tendsto _ |>.comp hH).mul
    (peak_axis_ratio_tendsto_one hd hdiff)
  rw [Real.exp_zero, one_mul] at hratio
  exact ⟨hratio, by simpa only [mul_one, Function.comp_apply] using ht.neg.mul hratio⟩

/-! ## The scale of a nonzero main move -/

/-- A nonzero limiting parameter stays above the threshold for a rounded move,
even after moving down by an offset of at most `2D`. -/
theorem rescaled_peak_parameter_lower_bound {D δ t : ℕ → ℝ} {τ : ℝ}
    (hD : Tendsto D atTop atTop) (ht : Tendsto t atTop (𝓝 τ)) (hτ : τ ≠ 0)
    (hδ : ∀ᶠ n in atTop, δ n ≤ 2 * D n) :
    ∀ᶠ n in atTop, Real.exp (-50 * D n) ≤ |Real.exp (-δ n) * t n| := by
  have hsmall : Tendsto (fun n => Real.exp (-48 * D n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hD.const_mul_atTop_of_neg (by norm_num : (-48 : ℝ) < 0))
  have hpos := half_pos (abs_pos.mpr hτ)
  filter_upwards [hδ, hsmall.eventually (gt_mem_nhds hpos),
    ht.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hτ)))] with n hδn hs ht'
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-50 * D n)
      ≤ Real.exp (-δ n) * Real.exp (-48 * D n) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    _ ≤ Real.exp (-δ n) * |t n| :=
        mul_le_mul_of_nonneg_left (hs.le.trans ht'.le) (Real.exp_pos _).le

/-- Specialization to the original offset. -/
theorem peak_parameter_lower_bound {D t : ℕ → ℝ} {τ : ℝ}
    (hD : Tendsto D atTop atTop) (ht : Tendsto t atTop (𝓝 τ)) (hτ : τ ≠ 0) :
    ∀ᶠ n in atTop, Real.exp (-50 * D n) ≤ |t n| := by
  have hδ : ∀ᶠ n in atTop, 0 ≤ 2 * D n :=
    (hD.eventually_ge_atTop 0).mono fun _ h => mul_nonneg (by norm_num) h
  simpa only [neg_zero, Real.exp_zero, one_mul] using
    rescaled_peak_parameter_lower_bound (δ := fun _ => 0) hD ht hτ hδ

/-! ## Absorbing the rounding error into the axis -/

/-- Pull the residual back through the displacement scale. Its size is bounded by
`exp ((4 + 50 - 196) D)`. The first alternative also includes the exact zero move. -/
private lemma peak_axis_adjustment {D Δ t : ℝ} {e v disp : ℝ × ℝ}
    (he : norm2 e = 1) (hv : norm2 v ≤ 1) (hd : 1 / 2 ≤ det2 e v)
    (hmove : let base := (Real.exp (-Δ) * t / det2 e v) • v
             disp = base ∨ Δ ≤ 4 * D ∧ Real.exp (-50 * D) ≤ |t| ∧
               norm2 (disp - base) ≤ Real.exp (-196 * D)) :
    ∃ r : ℝ × ℝ, norm2 r ≤ Real.exp (-142 * D) ∧
      disp = (Real.exp (-Δ) * t / det2 e v) • (v + r) := by
  let c := Real.exp (-Δ) * t / det2 e v
  rcases hmove with hmove | ⟨hΔ, ht, hres⟩
  · refine ⟨0, ?_, by rw [add_zero]; exact hmove⟩
    rw [show norm2 (0 : ℝ × ℝ) = 0 by simp [norm2, normSq2]]
    exact (Real.exp_pos _).le
  have htpos : 0 < |t| := (Real.exp_pos _).trans_le ht
  have hdpos : 0 < det2 e v := by linarith
  have hdle : |det2 e v| ≤ 1 := by
    have h := abs_det2_le_norm2_mul e v
    rw [he, one_mul] at h
    exact h.trans hv
  let η := disp - c • v
  let a := Real.exp Δ * det2 e v / t
  refine ⟨a • η, ?_, ?_⟩
  · rw [norm2_smul_eq, show |a| = Real.exp Δ * |det2 e v| / |t| by
        dsimp only [a]
        rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _)],
      div_mul_eq_mul_div, div_le_iff₀ htpos]
    have hη : norm2 η ≤ Real.exp (-196 * D) := hres
    calc Real.exp Δ * |det2 e v| * norm2 η
        ≤ Real.exp (4 * D) * 1 * Real.exp (-196 * D) := by
          have hη₀ : 0 ≤ norm2 η := Real.sqrt_nonneg _
          gcongr
      _ = Real.exp (-142 * D) * Real.exp (-50 * D) := by
          rw [mul_one, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-142 * D) * |t| := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
  · have hca : c * a = 1 := by
      dsimp only [c, a]
      rw [Real.exp_neg]
      field_simp [hdpos.ne', abs_pos.mp htpos]
    change disp = c • (v + a • η)
    rw [smul_add, smul_smul, hca, one_smul]
    dsimp only [η]
    abel

private lemma det2_add_axis (e v r : ℝ × ℝ) :
    det2 e (v + r) = det2 e v + det2 e r := by
  simp only [det2, Prod.fst_add, Prod.snd_add]
  ring

/-- Scaling the adjusted axis by `2/3` leaves room for a small error on either of
the two paths. -/
private lemma adjusted_axis_bounds {e v r : ℝ × ℝ}
    (he : norm2 e = 1) (hv : norm2 v ≤ 1) (hd : 1 / 2 ≤ det2 e v)
    (hr : norm2 r ≤ 1 / 8) :
    norm2 ((2 / 3 : ℝ) • (v + r)) ≤ 1 ∧
    1 / 4 ≤ det2 e ((2 / 3 : ℝ) • (v + r)) := by
  have hdr := abs_det2_le_norm2_mul e r
  rw [he, one_mul] at hdr
  constructor
  · rw [norm2_smul_eq, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith [norm2_add_le v r]
  · rw [det2_smul_right, det2_add_axis]
    linarith [(abs_le.mp (hdr.trans hr)).1]

/-- Replace a rounded peak displacement by an exact displacement along a common
slightly tilted axis, keeping the limiting parameter and transversality on both
paths. The exact case has no size or depth restriction, so this also applies to
the higher peak and to moves with zero parameter. -/
theorem exists_exact_axis_of_rounded_move {D Δ t : ℕ → ℝ}
    {e e' v disp : ℕ → ℝ × ℝ} {τ : ℝ}
    (hD : Tendsto D atTop atTop) (ht : Tendsto t atTop (𝓝 τ))
    (he : ∀ᶠ n in atTop, norm2 (e n) = 1 ∧ norm2 (e' n) = 1 ∧ norm2 (v n) ≤ 1 ∧
      1 / 2 ≤ det2 (e n) (v n) ∧ 1 / 2 ≤ det2 (e' n) (v n))
    (hd : Tendsto (fun n => det2 (e' n) (v n) - det2 (e n) (v n)) atTop (𝓝 0))
    (hmove : ∀ᶠ n in atTop,
      let base := (Real.exp (-(Δ n)) * t n / det2 (e n) (v n)) • v n
      disp n = base ∨ Δ n ≤ 4 * D n ∧ Real.exp (-50 * D n) ≤ |t n| ∧
        norm2 (disp n - base) ≤ Real.exp (-196 * D n)) :
    ∃ (w : ℕ → ℝ × ℝ) (s : ℕ → ℝ), Tendsto s atTop (𝓝 τ) ∧
      Tendsto (fun n => det2 (e' n) (w n) - det2 (e n) (w n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, norm2 (w n) ≤ 1 ∧ 1 / 4 ≤ det2 (e n) (w n) ∧
        1 / 4 ≤ det2 (e' n) (w n) ∧
        disp n = (Real.exp (-(Δ n)) * s n / det2 (e n) (w n)) • w n := by
  have hcorr : ∀ᶠ n in atTop, ∃ r : ℝ × ℝ, norm2 r ≤ Real.exp (-142 * D n) ∧
      disp n = (Real.exp (-(Δ n)) * t n / det2 (e n) (v n)) • (v n + r) := by
    filter_upwards [he, hmove] with n hn hm
    exact peak_axis_adjustment hn.1 hn.2.2.1 hn.2.2.2.1 hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcorr
  choose! r hr hdisp using hN
  have herr : Tendsto (fun n => Real.exp (-142 * D n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hD.const_mul_atTop_of_neg (by norm_num : (-142 : ℝ) < 0))
  have hdet_r (u : ℕ → ℝ × ℝ) (hu : ∀ᶠ n in atTop, norm2 (u n) = 1) :
      Tendsto (fun n => det2 (u n) (r n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hu, eventually_ge_atTop N] with n hun hn
    rw [Real.norm_eq_abs]
    have h := abs_det2_le_norm2_mul (u n) (r n)
    rw [hun, one_mul] at h
    exact h.trans (hr n hn)
  have hdet := hdet_r e (he.mono fun _ h => h.1)
  have hdet' := hdet_r e' (he.mono fun _ h => h.2.1)
  let w : ℕ → ℝ × ℝ := fun n => (2 / 3 : ℝ) • (v n + r n)
  let s : ℕ → ℝ := fun n => t n * (det2 (e n) (v n + r n) / det2 (e n) (v n))
  refine ⟨w, s, ?_, ?_, ?_⟩
  · have hratio : Tendsto (fun n => det2 (e n) (v n + r n) / det2 (e n) (v n))
        atTop (𝓝 1) := by
      refine peak_axis_ratio_tendsto_one (he.mono fun _ h => ?_) (hdet.congr fun n => ?_)
      · exact (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans h.2.2.2.1
      · rw [det2_add_axis, add_sub_cancel_left]
    simpa only [s, mul_one] using ht.mul hratio
  · have hlim := (hd.add (hdet'.sub hdet)).const_mul (2 / 3 : ℝ)
    rw [sub_zero, add_zero, mul_zero] at hlim
    refine hlim.congr fun n => ?_
    dsimp only [w]
    rw [det2_smul_right, det2_smul_right, det2_add_axis, det2_add_axis]
    ring
  · filter_upwards [he, eventually_ge_atTop N,
      herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hnN hsmall
    obtain ⟨hen, he'n, hvn, hdv, hdv'⟩ := hn
    have hrn := (hr n hnN).trans hsmall.le
    have hw := adjusted_axis_bounds hen hvn hdv hrn
    have hw' := adjusted_axis_bounds he'n hvn hdv' hrn
    refine ⟨hw.1, hw.2, hw'.2, ?_⟩
    have hd0 : det2 (e n) (v n + r n) ≠ 0 := by
      have h := hw.2
      rw [det2_smul_right] at h
      linarith
    dsimp only [w, s]
    rw [hdisp n hnN, det2_smul_right, smul_smul]
    congr 1
    field_simp [hd0]

end

end SmallParameterStandardMap.TwoPeak.R18
