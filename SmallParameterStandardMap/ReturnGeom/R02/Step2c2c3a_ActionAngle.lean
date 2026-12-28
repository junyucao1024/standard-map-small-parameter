module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c2b_CanonicalArea

@[expose] public section

/-!
# `R02` Stage 2c2c3a: Action-Angle Coordinates `(E, t, T, L(E))` and Exact Symplectic Charts

Implements the action-angle coordinate half of `R02` Sec 3 (lines 161–166):
1. `exists_energy_coord`: given any holomorphic `A_can` on `ball 0 RA` with `A_can 0 = 1`,
   `‖A_can I - 1‖ ≤ 1 / 8`, and real on `ℝ`, constructs `E(I) = ∫₀^I A_can(z) dz` and its
   uniform holomorphic inverse `I_of_E` on `ball 0 (RA / 16)` with `HasDerivAt E (A_can I) I`,
   `HasDerivAt I_of_E (A_can (I_of_E e))⁻¹ e`, and realness on `ℝ`.
2. `depUV` and `arrUV`: holomorphic departure and arrival parametrizations
   - `depUV A I_of_E sgn d (t, e) = (sgn * d * exp(t * A (I_of_E e)), sgn * (I_of_E e / d) * exp(-t * A (I_of_E e)))`
   - `arrUV A I_of_E sgn d (T, e) = (sgn * (I_of_E e / d) * exp(T * A (I_of_E e)), sgn * d * exp(-T * A (I_of_E e)))`
   Proves exact unit Jacobian determinant (`det D(depUV) ≡ 1`, `det D(arrUV) ≡ 1`, i.e.,
   `du ∧ dv = dt ∧ dE = dT ∧ dE`, valid even across `e = 0`), product invariance `u * v = I_of_E e`,
   exact time-shift under `sigmaCan τ A`, exact swap-reversal `swap ∘ depUV (t, e) = arrUV (-t, e)`,
   and the exact real logarithmic delay `T - t = log(d² / I_of_E(e)) / A(I_of_E(e))`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Energy coordinate `E(I) = ∫₀^I A_can(z) dz` and holomorphic inverse `I_of_E` -/

/-- Constructs the holomorphic energy coordinate `E(I) = ∫₀^I A_can(z) dz` and its
holomorphic inverse `I_of_E` on `ball 0 (RA / 16)`. -/
theorem exists_energy_coord {RA : ℝ} (hRA : 0 < RA) {A_can : ℂ → ℂ}
    (hA_diff : DifferentiableOn ℂ A_can (ball (0 : ℂ) RA))
    (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A_can I - 1‖ ≤ 1 / 8)
    (hA_real : ∀ x : ℝ, |x| < RA → (A_can (x : ℂ)).im = 0) :
    ∃ E I_of_E : ℂ → ℂ,
      DifferentiableOn ℂ E (ball (0 : ℂ) (RA / 4)) ∧
      E 0 = 0 ∧
      (∀ I ∈ ball (0 : ℂ) (RA / 4), HasDerivAt E (A_can I) I) ∧
      (∀ x : ℝ, |x| < RA / 4 → (E (x : ℂ)).im = 0) ∧
      DifferentiableOn ℂ I_of_E (ball (0 : ℂ) (RA / 16)) ∧
      I_of_E 0 = 0 ∧
      (∀ e ∈ closedBall (0 : ℂ) (RA / 16),
        I_of_E e ∈ closedBall (0 : ℂ) (RA / 8) ∧ ‖I_of_E e‖ ≤ 2 * ‖e‖ ∧ E (I_of_E e) = e) ∧
      (∀ I ∈ closedBall (0 : ℂ) (RA / 32), I_of_E (E I) = I) ∧
      (∀ e ∈ ball (0 : ℂ) (RA / 16), HasDerivAt I_of_E (A_can (I_of_E e))⁻¹ e) ∧
      (∀ x : ℝ, |x| ≤ RA / 16 → (I_of_E (x : ℂ)).im = 0) ∧
      (∀ x : ℝ, 0 < x → x ≤ RA / 16 → 0 < (I_of_E (x : ℂ)).re) := by
  have hA_norm : ∀ I ∈ ball (0 : ℂ) RA, ‖A_can I‖ ≤ 2 := fun I hI => by
    have htri := norm_add_le (A_can I - 1) 1; rw [sub_add_cancel, norm_one] at htri
    linarith [hA_bd I hI]
  let A2 : ℂ × ℂ → ℂ := fun z => A_can z.1
  have ht := taylor2_spec (f := A2) (R₀ := RA) (R₁ := RA / 2) (R := RA / 4) (M := 2)
    (by positivity) (by linarith) (by linarith) (by norm_num)
    (fun _ _ => hA_diff) (fun u _ => differentiableOn_const (A_can u))
    (fun u hu _ _ => hA_norm u hu)
  have hA2_real : IsRealS2 (taylor2 A2) :=
    taylor2_isReal hRA (by norm_num) (fun _ _ => hA_diff) (fun u _ => differentiableOn_const (A_can u))
      (fun u hu _ _ => hA_norm u hu) (fun x _ hx _ => hA_real x hx)
  let cE : ℕ × ℕ → ℂ := fun p => if p.2 = 0 ∧ 1 ≤ p.1 then taylor2 A2 (p.1 - 1, 0) / (p.1 : ℂ) else 0
  have hcE_norm : HasS2Norm (RA / 4) cE := by
    have hsum_n : Summable (fun n : ℕ => ‖taylor2 A2 (n, 0)‖ * (RA / 4) ^ (n + 0)) :=
      ht.2.1.comp_injective (fun a b (h : (a, 0) = (b, 0)) => (Prod.mk.inj h).1)
    let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.2 = 0 ∧ 1 ≤ p.1}
    let e : ℕ ≃ S :=
      { toFun := fun n => ⟨(n + 1, 0), ⟨rfl, Nat.succ_pos n⟩⟩,
        invFun := fun x => x.1.1 - 1,
        left_inv := fun n => Nat.add_sub_cancel n 1,
        right_inv := fun ⟨⟨a, b⟩, ⟨hb, ha⟩⟩ => Subtype.ext (Prod.ext (Nat.sub_add_cancel ha) hb.symm) }
    have hind : (fun p : ℕ × ℕ => ‖cE p‖ * (RA / 4) ^ (p.1 + p.2)) =
        S.indicator (fun p : ℕ × ℕ => ‖cE p‖ * (RA / 4) ^ (p.1 + p.2)) := by
      funext p; by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; simp only [S, Set.mem_ofPred_eq] at hp; dsimp [cE]; simp [hp]
    rw [HasS2Norm, hind, ← summable_subtype_iff_indicator, ← e.summable_iff]
    refine Summable.of_nonneg_of_le (fun n => by change 0 ≤ ‖cE (n + 1, 0)‖ * (RA / 4) ^ (n + 1 + 0); positivity)
      (fun n => ?_) (hsum_n.mul_left (RA / 4))
    change ‖cE (n + 1, 0)‖ * (RA / 4) ^ (n + 1 + 0) ≤ RA / 4 * (‖taylor2 A2 (n, 0)‖ * (RA / 4) ^ (n + 0))
    have hle1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    dsimp only [cE]; simp only [true_and, hle1, ↓reduceIte, Nat.add_sub_cancel, norm_div]
    have hge1 : (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n
    have hdiv : ‖taylor2 A2 (n, 0)‖ / ‖((n + 1 : ℕ) : ℂ)‖ ≤ ‖taylor2 A2 (n, 0)‖ :=
      div_le_self (norm_nonneg _) hge1
    simp only [add_zero, pow_succ]
    calc ‖taylor2 A2 (n, 0)‖ / ‖((n + 1 : ℕ) : ℂ)‖ * ((RA / 4) ^ n * (RA / 4))
        ≤ ‖taylor2 A2 (n, 0)‖ * ((RA / 4) ^ n * (RA / 4)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = RA / 4 * (‖taylor2 A2 (n, 0)‖ * (RA / 4) ^ n) := by ring
  let E : ℂ → ℂ := fun I => s2Eval cE I 0
  have hE_diff : DifferentiableOn ℂ E (ball (0 : ℂ) (RA / 4)) := fun I hI => by
    have hpt : (I, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (RA / 4) := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]
      exact max_lt (mem_ball_zero_iff.mp hI) (by positivity)
    have hpair : DifferentiableAt ℂ (fun w : ℂ => (w, (0 : ℂ))) I :=
      differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))
    exact ((s2Eval_hasFDerivAt (by positivity : 0 < RA / 4) hcE_norm hpt).differentiableAt.comp I
      hpair).differentiableWithinAt
  have hE0 : E 0 = 0 := by dsimp [E]; rw [s2Eval_zero_zero]; simp [cE]
  have hE_deriv : ∀ I ∈ ball (0 : ℂ) (RA / 4), HasDerivAt E (A_can I) I := by
    intro I hI
    have hpt : (I, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (RA / 4) := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]
      exact max_lt (mem_ball_zero_iff.mp hI) (by positivity)
    have hfd := s2Eval_hasFDerivAt (by positivity : 0 < RA / 4) hcE_norm hpt
    have hp := (s2Eval_partials_spec (by positivity : 0 < RA / 4) hcE_norm).1 (I, 0) hpt
    have hline : HasDerivAt E (s2Eval (s2DerivU cE) I 0) I := by
      have hc := hfd.comp I ((hasDerivAt_id' I).prodMk (hasDerivAt_const I (0 : ℂ)) |>.hasFDerivAt)
      rw [hfd.fderiv] at hp
      refine hc.hasDerivAt.congr_deriv ?_
      rw [← hp]; simp [ContinuousLinearMap.comp_apply]
    have hval : s2Eval (s2DerivU cE) I 0 = A_can I := by
      have h1 := ht.2.2.2 (u := I) (v := 0) (mem_ball_zero_iff.mp hI).le (by simp; positivity)
      dsimp only [A2] at h1; rw [← h1]
      unfold s2Eval; congr 1; funext ⟨m, n⟩
      by_cases hn : n = 0
      · subst hn; dsimp only [s2DerivU, cE]
        have hle1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
        simp only [true_and, hle1, ↓reduceIte, Nat.add_sub_cancel]
        rw [mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero m)]
      · simp [zero_pow hn]
    rwa [hval] at hline
  have hE_real : ∀ x : ℝ, |x| < RA / 4 → (E (x : ℂ)).im = 0 := by
    intro x hx
    have hrcE : IsRealS2 cE := fun ⟨m, n⟩ => by
      dsimp only [cE]; split_ifs with h
      · have hne : (m : ℂ) = ((m : ℝ) : ℂ) := rfl
        rw [hne, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im,
          mul_zero, hA2_real _, zero_mul, add_zero]
      · simp
    have hs := summable_s2Eval (by positivity : 0 ≤ RA / 4) hcE_norm (u := (x : ℂ)) (v := 0)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.le) (by simp; positivity)
    have him := Complex.imCLM.map_tsum hs
    change (∑' p : ℕ × ℕ, cE p * (x : ℂ) ^ p.1 * (0 : ℂ) ^ p.2).im = 0
    rw [← Complex.imCLM_apply, him]
    have h0 : ∀ p : ℕ × ℕ, Complex.imCLM (cE p * (x : ℂ) ^ p.1 * (0 : ℂ) ^ p.2) = 0 := fun p => by
      change (cE p * (x : ℂ) ^ p.1 * (0 : ℂ) ^ p.2).im = 0
      have hxy : (x : ℂ) ^ p.1 * (0 : ℂ) ^ p.2 = ((x ^ p.1 * (0 : ℝ) ^ p.2 : ℝ) : ℂ) := by push_cast; rfl
      rw [mul_assoc, hxy, Complex.mul_im, Complex.ofReal_im, mul_zero, hrcE p, zero_mul, add_zero]
    simp_rw [h0, tsum_zero]
  obtain ⟨I_of_E, hI_spec, hI_left, _, hI_diff, hI_deriv, hI0, hI_real_imp⟩ :=
    holo_inv_1d (R := RA / 4) (by positivity) hE_diff hE0 fun z hz => by
      rw [(hE_deriv z hz).deriv]
      exact (hA_bd z (ball_subset_ball (by linarith) hz)).trans (by norm_num)
  have hI_real : ∀ x : ℝ, |x| ≤ RA / 16 → (I_of_E (x : ℂ)).im = 0 := by
    simpa [show RA / 4 / 4 = RA / 16 by ring] using hI_real_imp hE_real
  have hI_deriv' : ∀ e ∈ ball (0 : ℂ) (RA / 16), HasDerivAt I_of_E (A_can (I_of_E e))⁻¹ e := by
    intro e he
    have he4 : e ∈ ball (0 : ℂ) (RA / 4 / 4) := by simpa [show RA / 4 / 4 = RA / 16 by ring] using he
    have hd := (hI_diff.differentiableAt (isOpen_ball.mem_nhds he4)).hasDerivAt
    have hIe_b : I_of_E e ∈ ball (0 : ℂ) (RA / 4) :=
      closedBall_subset_ball (by linarith) (hI_spec e (ball_subset_closedBall he4)).1
    rw [hI_deriv e he4, (hE_deriv _ hIe_b).deriv] at hd
    exact hd
  have hI_pos : ∀ x : ℝ, 0 < x → x ≤ RA / 16 → 0 < (I_of_E (x : ℂ)).re := by
    intro x hx0 hx_le
    set y : ℝ := (I_of_E (x : ℂ)).re
    have hxc : (x : ℂ) ∈ closedBall (0 : ℂ) (RA / 4 / 4) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; linarith
    have hy_eq : I_of_E (x : ℂ) = (y : ℂ) := Complex.ext rfl (by simp [y, hI_real x (by rw [abs_of_pos hx0]; exact hx_le)])
    have hy_abs : |y| < RA / 4 := by
      have h1 := mem_closedBall_zero_iff.mp (hI_spec _ hxc).1
      rw [hy_eq, Complex.norm_real, Real.norm_eq_abs] at h1; linarith
    have hEy : E (y : ℂ) = (x : ℂ) := by rw [← hy_eq]; exact (hI_spec _ hxc).2.2
    have hfd_bd : ∀ z ∈ ball (0 : ℂ) (RA / 4),
        ‖fderivWithin ℂ (fun w => E w - w) (ball 0 (RA / 4)) z‖ ≤ 1 / 8 := fun z hz => by
      have h1 : HasFDerivAt (fun w => E w - w) (ContinuousLinearMap.toSpanSingleton ℂ (A_can z - 1)) z :=
        ((hE_deriv z hz).sub (hasDerivAt_id z)).hasFDerivAt
      rw [h1.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn z hz),
        ContinuousLinearMap.norm_toSpanSingleton]
      exact hA_bd z (ball_subset_ball (by linarith) hz)
    have hy_b : (y : ℂ) ∈ ball (0 : ℂ) (RA / 4) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hy_abs
    have hmvt := (convex_ball (0 : ℂ) (RA / 4)).norm_image_sub_le_of_norm_fderivWithin_le
      (hE_diff.sub differentiableOn_id) hfd_bd (Metric.mem_ball_self (by positivity)) hy_b
    simp only [Pi.sub_apply, id_eq, hE0, sub_zero, hEy] at hmvt
    rw [← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have h1 := (abs_le.mp hmvt).2
    have h2 : |y| ≥ -y := neg_le_abs y
    by_cases hy_nn : 0 ≤ y
    · rw [abs_of_nonneg hy_nn] at hmvt; linarith [(abs_le.mp hmvt).2]
    · push Not at hy_nn; rw [abs_of_neg hy_nn] at hmvt; linarith [(abs_le.mp hmvt).2]
  exact ⟨E, I_of_E, hE_diff, hE0, hE_deriv, hE_real,
    by simpa [show RA / 4 / 4 = RA / 16 by ring] using hI_diff, hI0,
    by simpa [show RA / 4 / 4 = RA / 16 by ring, show RA / 4 / 2 = RA / 8 by ring] using hI_spec,
    by simpa [show RA / 4 / 8 = RA / 32 by ring] using hI_left,
    hI_deriv', hI_real, hI_pos⟩

/-! ## 2. Exact symplectic departure & arrival charts `(t, E) ↦ (u, v)`, `(T, E) ↦ (u, v)` -/

/-- Departure chart `(t, e) ↦ (sgn * d * exp(t * A(I(e))), sgn * (I(e) / d) * exp(-t * A(I(e))))`. -/
noncomputable def depUV (A I_of_E : ℂ → ℂ) (sgn d : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((sgn : ℂ) * (d : ℂ) * Complex.exp (z.1 * A (I_of_E z.2)),
    (sgn : ℂ) * (I_of_E z.2 / (d : ℂ)) * Complex.exp (-(z.1 * A (I_of_E z.2))))

/-- Arrival chart `(T, e) ↦ (sgn * (I(e) / d) * exp(T * A(I(e))), sgn * d * exp(-T * A(I(e))))`. -/
noncomputable def arrUV (A I_of_E : ℂ → ℂ) (sgn d : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((sgn : ℂ) * (I_of_E z.2 / (d : ℂ)) * Complex.exp (z.1 * A (I_of_E z.2)),
    (sgn : ℂ) * (d : ℂ) * Complex.exp (-(z.1 * A (I_of_E z.2))))

lemma depUV_prod_eq (A I_of_E : ℂ → ℂ) {sgn d : ℝ} (hsgn : sgn ^ 2 = 1) (hd : d ≠ 0) (z : ℂ × ℂ) :
    (depUV A I_of_E sgn d z).1 * (depUV A I_of_E sgn d z).2 = I_of_E z.2 := by
  dsimp only [depUV]
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hs' : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  have hexp : Complex.exp (z.1 * A (I_of_E z.2)) * Complex.exp (-(z.1 * A (I_of_E z.2))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (sgn : ℂ) * (d : ℂ) * Complex.exp (z.1 * A (I_of_E z.2)) *
        ((sgn : ℂ) * (I_of_E z.2 / (d : ℂ)) * Complex.exp (-(z.1 * A (I_of_E z.2))))
      = (sgn : ℂ) ^ 2 * ((d : ℂ) * (I_of_E z.2 / (d : ℂ))) *
        (Complex.exp (z.1 * A (I_of_E z.2)) * Complex.exp (-(z.1 * A (I_of_E z.2)))) := by ring
    _ = 1 * I_of_E z.2 * 1 := by rw [hs', mul_div_cancel₀ _ hd', hexp]
    _ = I_of_E z.2 := by ring

lemma arrUV_prod_eq (A I_of_E : ℂ → ℂ) {sgn d : ℝ} (hsgn : sgn ^ 2 = 1) (hd : d ≠ 0) (z : ℂ × ℂ) :
    (arrUV A I_of_E sgn d z).1 * (arrUV A I_of_E sgn d z).2 = I_of_E z.2 := by
  dsimp only [arrUV]
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hs' : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  have hexp : Complex.exp (z.1 * A (I_of_E z.2)) * Complex.exp (-(z.1 * A (I_of_E z.2))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (sgn : ℂ) * (I_of_E z.2 / (d : ℂ)) * Complex.exp (z.1 * A (I_of_E z.2)) *
        ((sgn : ℂ) * (d : ℂ) * Complex.exp (-(z.1 * A (I_of_E z.2))))
      = (sgn : ℂ) ^ 2 * ((d : ℂ) * (I_of_E z.2 / (d : ℂ))) *
        (Complex.exp (z.1 * A (I_of_E z.2)) * Complex.exp (-(z.1 * A (I_of_E z.2)))) := by ring
    _ = 1 * I_of_E z.2 * 1 := by rw [hs', mul_div_cancel₀ _ hd', hexp]
    _ = I_of_E z.2 := by ring

lemma swap_depUV (A I_of_E : ℂ → ℂ) (sgn d : ℝ) (t e : ℂ) :
    Prod.swap (depUV A I_of_E sgn d (t, e)) = arrUV A I_of_E sgn d (-t, e) := by
  dsimp only [Prod.swap, depUV, arrUV]; ext <;> simp

lemma swap_arrUV (A I_of_E : ℂ → ℂ) (sgn d : ℝ) (T e : ℂ) :
    Prod.swap (arrUV A I_of_E sgn d (T, e)) = depUV A I_of_E sgn d (-T, e) := by
  dsimp only [Prod.swap, depUV, arrUV]; ext <;> simp

lemma sigmaCan_depUV (τ : ℝ) (A I_of_E : ℂ → ℂ) {sgn d : ℝ} (hsgn : sgn ^ 2 = 1) (hd : d ≠ 0) (t e : ℂ) :
    sigmaCan τ A (depUV A I_of_E sgn d (t, e)) = depUV A I_of_E sgn d (t + (τ : ℂ), e) := by
  have hpr := depUV_prod_eq A I_of_E hsgn hd (t, e)
  apply Prod.ext
  · change Complex.exp ((τ : ℂ) * A ((depUV A I_of_E sgn d (t, e)).1 * (depUV A I_of_E sgn d (t, e)).2)) *
        (depUV A I_of_E sgn d (t, e)).1 = (depUV A I_of_E sgn d (t + (τ : ℂ), e)).1
    rw [hpr]; dsimp only [depUV]
    rw [show Complex.exp ((τ : ℂ) * A (I_of_E e)) * ((sgn : ℂ) * (d : ℂ) * Complex.exp (t * A (I_of_E e))) =
        (sgn : ℂ) * (d : ℂ) * (Complex.exp ((τ : ℂ) * A (I_of_E e)) * Complex.exp (t * A (I_of_E e))) by ring,
      ← Complex.exp_add, show (τ : ℂ) * A (I_of_E e) + t * A (I_of_E e) = (t + (τ : ℂ)) * A (I_of_E e) by ring]
  · change Complex.exp (-((τ : ℂ) * A ((depUV A I_of_E sgn d (t, e)).1 * (depUV A I_of_E sgn d (t, e)).2))) *
        (depUV A I_of_E sgn d (t, e)).2 = (depUV A I_of_E sgn d (t + (τ : ℂ), e)).2
    rw [hpr]; dsimp only [depUV]
    rw [show Complex.exp (-((τ : ℂ) * A (I_of_E e))) * ((sgn : ℂ) * (I_of_E e / (d : ℂ)) * Complex.exp (-(t * A (I_of_E e)))) =
        (sgn : ℂ) * (I_of_E e / (d : ℂ)) * (Complex.exp (-((τ : ℂ) * A (I_of_E e))) * Complex.exp (-(t * A (I_of_E e)))) by ring,
      ← Complex.exp_add, show -((τ : ℂ) * A (I_of_E e)) + -(t * A (I_of_E e)) = -((t + (τ : ℂ)) * A (I_of_E e)) by ring]

lemma sigmaCan_arrUV (τ : ℝ) (A I_of_E : ℂ → ℂ) {sgn d : ℝ} (hsgn : sgn ^ 2 = 1) (hd : d ≠ 0) (T e : ℂ) :
    sigmaCan τ A (arrUV A I_of_E sgn d (T, e)) = arrUV A I_of_E sgn d (T + (τ : ℂ), e) := by
  have hpr := arrUV_prod_eq A I_of_E hsgn hd (T, e)
  apply Prod.ext
  · change Complex.exp ((τ : ℂ) * A ((arrUV A I_of_E sgn d (T, e)).1 * (arrUV A I_of_E sgn d (T, e)).2)) *
        (arrUV A I_of_E sgn d (T, e)).1 = (arrUV A I_of_E sgn d (T + (τ : ℂ), e)).1
    rw [hpr]; dsimp only [arrUV]
    rw [show Complex.exp ((τ : ℂ) * A (I_of_E e)) * ((sgn : ℂ) * (I_of_E e / (d : ℂ)) * Complex.exp (T * A (I_of_E e))) =
        (sgn : ℂ) * (I_of_E e / (d : ℂ)) * (Complex.exp ((τ : ℂ) * A (I_of_E e)) * Complex.exp (T * A (I_of_E e))) by ring,
      ← Complex.exp_add, show (τ : ℂ) * A (I_of_E e) + T * A (I_of_E e) = (T + (τ : ℂ)) * A (I_of_E e) by ring]
  · change Complex.exp (-((τ : ℂ) * A ((arrUV A I_of_E sgn d (T, e)).1 * (arrUV A I_of_E sgn d (T, e)).2))) *
        (arrUV A I_of_E sgn d (T, e)).2 = (arrUV A I_of_E sgn d (T + (τ : ℂ), e)).2
    rw [hpr]; dsimp only [arrUV]
    rw [show Complex.exp (-((τ : ℂ) * A (I_of_E e))) * ((sgn : ℂ) * (d : ℂ) * Complex.exp (-(T * A (I_of_E e)))) =
        (sgn : ℂ) * (d : ℂ) * (Complex.exp (-((τ : ℂ) * A (I_of_E e))) * Complex.exp (-(T * A (I_of_E e)))) by ring,
      ← Complex.exp_add, show -((τ : ℂ) * A (I_of_E e)) + -(T * A (I_of_E e)) = -((T + (τ : ℂ)) * A (I_of_E e)) by ring]

/-- Exact symplectic Jacobian identity `det D(depUV)(t, e) = 1` (`du ∧ dv = dt ∧ dE`),
valid across `e = 0` without division by `I`. -/
lemma depUV_hasFDerivAt_and_det {A I_of_E : ℂ → ℂ} {sgn d : ℝ} (hsgn : sgn ^ 2 = 1) (hd : d ≠ 0)
    {t e : ℂ} (hA_at : DifferentiableAt ℂ A (I_of_E e))
    (hI_at : HasDerivAt I_of_E (A (I_of_E e))⁻¹ e) (hA_ne : A (I_of_E e) ≠ 0) :
    DifferentiableAt ℂ (depUV A I_of_E sgn d) (t, e) ∧
    (jacMat (depUV A I_of_E sgn d) (t, e)).det = 1 := by
  set I := I_of_E e; set Av := A I; set Ad : ℂ := deriv A I * Av⁻¹
  set E1 := Complex.exp (t * Av); set E2 := Complex.exp (-(t * Av))
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hs' : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  have hAI : HasDerivAt (fun w : ℂ => A (I_of_E w)) Ad e :=
    hA_at.hasDerivAt.comp e hI_at
  have hθ : HasFDerivAt (fun z : ℂ × ℂ => z.1 * A (I_of_E z.2))
      (Av • ContinuousLinearMap.fst ℂ ℂ ℂ + (t * Ad) • ContinuousLinearMap.snd ℂ ℂ ℂ) (t, e) := by
    have h2 : HasFDerivAt (fun z : ℂ × ℂ => A (I_of_E z.2)) (Ad • ContinuousLinearMap.snd ℂ ℂ ℂ) (t, e) := by
      have hc := hAI.hasFDerivAt.comp (t, e) (hasFDerivAt_snd (𝕜 := ℂ) (p := (t, e)))
      refine hc.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [mul_comm]
    have hm := (hasFDerivAt_fst (𝕜 := ℂ) (p := (t, e))).mul h2
    refine hm.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [Av]; ring
  have hE1 : HasFDerivAt (fun z : ℂ × ℂ => Complex.exp (z.1 * A (I_of_E z.2)))
      ((E1 * Av) • ContinuousLinearMap.fst ℂ ℂ ℂ + (E1 * t * Ad) • ContinuousLinearMap.snd ℂ ℂ ℂ) (t, e) := by
    have hc := (Complex.hasDerivAt_exp (t * Av)).hasFDerivAt.comp (t, e) hθ
    refine hc.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [E1]; ring
  have hE2 : HasFDerivAt (fun z : ℂ × ℂ => Complex.exp (-(z.1 * A (I_of_E z.2))))
      ((-(E2 * Av)) • ContinuousLinearMap.fst ℂ ℂ ℂ + (-(E2 * t * Ad)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (t, e) := by
    have hc := (Complex.hasDerivAt_exp (-(t * Av))).hasFDerivAt.comp (t, e) hθ.neg
    refine hc.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [E2]; ring
  have hI2 : HasFDerivAt (fun z : ℂ × ℂ => I_of_E z.2 / (d : ℂ))
      ((Av⁻¹ / (d : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (t, e) := by
    have hc := (hI_at.div_const (d : ℂ)).hasFDerivAt.comp (t, e) (hasFDerivAt_snd (𝕜 := ℂ) (p := (t, e)))
    refine hc.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [Av]; ring
  have h1 : HasFDerivAt (fun z : ℂ × ℂ => (depUV A I_of_E sgn d z).1)
      (((sgn : ℂ) * (d : ℂ) * E1 * Av) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ((sgn : ℂ) * (d : ℂ) * E1 * t * Ad) • ContinuousLinearMap.snd ℂ ℂ ℂ) (t, e) := by
    have hm := hE1.const_mul ((sgn : ℂ) * (d : ℂ))
    refine hm.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
  have h2 : HasFDerivAt (fun z : ℂ × ℂ => (depUV A I_of_E sgn d z).2)
      ((-(sgn : ℂ) * (I / (d : ℂ)) * E2 * Av) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ((sgn : ℂ) * (Av⁻¹ / (d : ℂ)) * E2 - (sgn : ℂ) * (I / (d : ℂ)) * E2 * t * Ad) •
          ContinuousLinearMap.snd ℂ ℂ ℂ) (t, e) := by
    have hm := (hI2.mul hE2).const_mul (sgn : ℂ)
    have hmeq : (fun z : ℂ × ℂ => (depUV A I_of_E sgn d z).2) =
        fun z : ℂ × ℂ => (sgn : ℂ) * ((I_of_E z.2 / (d : ℂ)) * Complex.exp (-(z.1 * A (I_of_E z.2)))) := by
      funext z; dsimp only [depUV]; ring
    rw [hmeq]
    refine hm.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [I, E2]; ring
  have hfd : HasFDerivAt (depUV A I_of_E sgn d) _ (t, e) :=
    (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine ⟨hfd.differentiableAt, ?_⟩
  have hjac : jacMat (depUV A I_of_E sgn d) (t, e) =
      !![(sgn : ℂ) * (d : ℂ) * E1 * Av, (sgn : ℂ) * (d : ℂ) * E1 * t * Ad;
        -(sgn : ℂ) * (I / (d : ℂ)) * E2 * Av,
        (sgn : ℂ) * (Av⁻¹ / (d : ℂ)) * E2 - (sgn : ℂ) * (I / (d : ℂ)) * E2 * t * Ad] := by
    refine jacMat_eq_of_hasFDerivAt hfd ?_ ?_ <;> (ext <;> simp)
  rw [hjac, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have hE12 : E1 * E2 = 1 := by dsimp [E1, E2]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (sgn : ℂ) * (d : ℂ) * E1 * Av *
          ((sgn : ℂ) * (Av⁻¹ / (d : ℂ)) * E2 - (sgn : ℂ) * (I / (d : ℂ)) * E2 * t * Ad) -
        (sgn : ℂ) * (d : ℂ) * E1 * t * Ad * (-(sgn : ℂ) * (I / (d : ℂ)) * E2 * Av)
      = (sgn : ℂ) ^ 2 * (E1 * E2) * ((d : ℂ) * (Av * (Av⁻¹ / (d : ℂ)))) := by ring
    _ = 1 * 1 * 1 := by rw [hs', hE12]; congr 1; field_simp [hd', hA_ne]
    _ = 1 := by ring

private lemma det_jacMat_swap (w : ℂ × ℂ) :
    (jacMat (Prod.swap : ℂ × ℂ → ℂ × ℂ) w).det = -1 := by
  have h1 : jacMat (Prod.swap : ℂ × ℂ → ℂ × ℂ) w = !![0, 1; 1, 0] :=
    jacMat_eq_of_hasFDerivAt ((hasFDerivAt_snd (𝕜 := ℂ)).prodMk (hasFDerivAt_fst (𝕜 := ℂ)))
      (by ext <;> simp) (by ext <;> simp)
  rw [h1, Matrix.det_fin_two]; simp

private lemma det_jacMat_flipFst (w : ℂ × ℂ) :
    (jacMat (fun z : ℂ × ℂ => (-z.1, z.2)) w).det = -1 := by
  have hfd : HasFDerivAt (fun z : ℂ × ℂ => (-z.1, z.2))
      ((-ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) w :=
    ((hasFDerivAt_fst (𝕜 := ℂ) (p := w)).neg.prodMk (hasFDerivAt_snd (𝕜 := ℂ) (p := w))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have h1 : jacMat (fun z : ℂ × ℂ => (-z.1, z.2)) w = !![(-1 : ℂ), 0; 0, 1] :=
    jacMat_eq_of_hasFDerivAt hfd (by ext <;> simp) (by ext <;> simp)
  rw [h1, Matrix.det_fin_two]; simp

private lemma det_jacMat_swap_flip {f : ℂ × ℂ → ℂ × ℂ} {T e : ℂ}
    (hf : DifferentiableAt ℂ f (-T, e)) (hdet : (jacMat f (-T, e)).det = 1) :
    DifferentiableAt ℂ (fun z : ℂ × ℂ => Prod.swap (f (-z.1, z.2))) (T, e) ∧
    (jacMat (fun z : ℂ × ℂ => Prod.swap (f (-z.1, z.2))) (T, e)).det = 1 := by
  let g1 : ℂ × ℂ → ℂ × ℂ := fun z => (-z.1, z.2)
  let g2 : ℂ × ℂ → ℂ × ℂ := fun z => f (g1 z)
  have hg1 : DifferentiableAt ℂ g1 (T, e) := differentiableAt_fst.neg.prodMk differentiableAt_snd
  have hg2 : DifferentiableAt ℂ g2 (T, e) := DifferentiableAt.comp (g := f) (f := g1) (T, e) hf hg1
  have hsw : DifferentiableAt ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) (g2 (T, e)) :=
    differentiableAt_snd.prodMk differentiableAt_fst
  refine ⟨DifferentiableAt.comp (g := Prod.swap) (f := g2) (T, e) hsw hg2, ?_⟩
  change (jacMat (Prod.swap ∘ g2) (T, e)).det = 1
  rw [jacMat_comp (g := Prod.swap) (f := g2) hsw hg2,
    show g2 = f ∘ g1 from rfl,
    jacMat_comp (g := f) (f := g1) hf hg1,
    Matrix.det_mul, Matrix.det_mul, det_jacMat_swap, det_jacMat_flipFst]
  change (-1 : ℂ) * ((jacMat f (-T, e)).det * (-1)) = 1
  rw [hdet]; ring

/-- Exact symplectic Jacobian identity `det D(arrUV)(T, e) = 1` (`du ∧ dv = dT ∧ dE`). -/
lemma arrUV_hasFDerivAt_and_det {A I_of_E : ℂ → ℂ} {sgn d : ℝ} (hsgn : sgn ^ 2 = 1) (hd : d ≠ 0)
    {T e : ℂ} (hA_at : DifferentiableAt ℂ A (I_of_E e))
    (hI_at : HasDerivAt I_of_E (A (I_of_E e))⁻¹ e) (hA_ne : A (I_of_E e) ≠ 0) :
    DifferentiableAt ℂ (arrUV A I_of_E sgn d) (T, e) ∧
    (jacMat (arrUV A I_of_E sgn d) (T, e)).det = 1 := by
  have hdep := depUV_hasFDerivAt_and_det (A := A) (I_of_E := I_of_E) hsgn hd (t := -T) (e := e) hA_at hI_at hA_ne
  have hsf := det_jacMat_swap_flip hdep.1 hdep.2
  have heq : arrUV A I_of_E sgn d = fun z : ℂ × ℂ => Prod.swap (depUV A I_of_E sgn d (-z.1, z.2)) := by
    funext ⟨t', e'⟩; rw [swap_depUV, neg_neg]
  rw [heq]; exact hsf

/-- Exact logarithmic delay law (`R02` Sec 3 line 163): if real `(t, e)` and `(T, e)` map to the
same point in `(u, v)` with `I_of_E(e) > 0` and `A(I_of_E(e)) > 0`, then
`T - t = log(d² / I_of_E(e)) / A(I_of_E(e))`. -/
lemma actionAngle_delay_eq {A I_of_E : ℂ → ℂ} {sgn d t T e : ℝ}
    (hsgn : sgn ≠ 0) (hd : 0 < d)
    (hI_im : (I_of_E (e : ℂ)).im = 0) (hI_pos : 0 < (I_of_E (e : ℂ)).re)
    (hA_im : (A (I_of_E (e : ℂ))).im = 0) (hA_pos : 0 < (A (I_of_E (e : ℂ))).re)
    (heq : depUV A I_of_E sgn d ((t : ℂ), (e : ℂ)) = arrUV A I_of_E sgn d ((T : ℂ), (e : ℂ))) :
    T - t = Real.log (d ^ 2 / (I_of_E (e : ℂ)).re) / (A (I_of_E (e : ℂ))).re := by
  set Ir : ℝ := (I_of_E (e : ℂ)).re
  set Ar : ℝ := (A (I_of_E (e : ℂ))).re
  have hIc : I_of_E (e : ℂ) = (Ir : ℂ) := Complex.ext rfl (by simp [Ir, hI_im])
  have hAc : A (I_of_E (e : ℂ)) = (Ar : ℂ) := Complex.ext rfl (by simp [Ar, hA_im])
  have h1 := congrArg Prod.fst heq
  dsimp only [depUV, arrUV] at h1
  rw [hAc, hIc, show (t : ℂ) * (Ar : ℂ) = ((t * Ar : ℝ) : ℂ) by push_cast; rfl,
    show (T : ℂ) * (Ar : ℂ) = ((T * Ar : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h1
  have hre : sgn * d * Real.exp (t * Ar) = sgn * (Ir / d) * Real.exp (T * Ar) := by
    have := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.ofReal_re] at this; exact this
  have hre2 : d * Real.exp (t * Ar) = (Ir / d) * Real.exp (T * Ar) := by
    have hmul : sgn * (d * Real.exp (t * Ar)) = sgn * ((Ir / d) * Real.exp (T * Ar)) := by linarith
    exact mul_left_cancel₀ hsgn hmul
  have hexp_eq : Real.exp ((T - t) * Ar) = d ^ 2 / Ir := by
    have h1' : Real.exp ((T - t) * Ar) = Real.exp (T * Ar) / Real.exp (t * Ar) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1', div_eq_div_iff (Real.exp_pos _).ne' hI_pos.ne']
    have hmul : d * (d * Real.exp (t * Ar)) = d * ((Ir / d) * Real.exp (T * Ar)) := congrArg (d * ·) hre2
    rw [show d * ((Ir / d) * Real.exp (T * Ar)) = Ir * Real.exp (T * Ar) by field_simp [hd.ne']] at hmul
    linarith [show d * (d * Real.exp (t * Ar)) = Real.exp (t * Ar) * d ^ 2 by ring]
  have hlog : (T - t) * Ar = Real.log (d ^ 2 / Ir) := by rw [← hexp_eq, Real.log_exp]
  exact (eq_div_iff hA_pos.ne').mpr hlog

end SmallParameterStandardMap.ReturnGeom.R02
