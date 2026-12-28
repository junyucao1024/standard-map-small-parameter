module

public import SmallParameterStandardMap.Rigidity.R11.Step1d1_CodeFundDomAndStableShift
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d2): Jointly Measurable Canonical Stable Shift on `CrossingCode`

Constructs `stableShiftFund γ : ℝ → CrossingCode → CrossingCode`, jointly measurable in `(t, c)`,
which agrees identically with `codeToFund γ X_t.encode` whenever `IsCanonicalRecentering X X_t t`:
1. `expandVecLim A d a z Y`: jointly measurable backward-cocycle limit `(a * det2 v_n Y)⁻¹ • v_n → E`,
   recovering `E` at every regular `(A, d, a, z, Y)` with `a * det2 E Y = 1`.
2. `picardRaw`, `zLimRaw`, `curve0Raw`, `vel0Raw`: jointly measurable reconstructions of
   `CanonicalCurve.picard`, `Z_lim`, `Γ 0 t`, and `deriv (Γ 0) t` depending only on `(A, d, i₀, z₀, Y, t)`.
3. `stableShiftFund γ`: jointly measurable in `(t, c)` and exact on all `IsCanonicalRecentering` pairs.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Jointly measurable backward-cocycle recovery of `E` (`expandVecLim`) -/

/-- `n`-th backward-cocycle approximation to the normalized expanding vector `E`. -/
def expandVecApprox (A : ℝ) (d : SineSchedule) (a : ℝ) (z : Fin d.period × RadianTorus)
    (Y : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  let M := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n
  let w := matApp M Y
  let v := if |w.1| ≤ |w.2| then matApp M.adjugate (1, 0) else matApp M.adjugate (0, 1)
  (a * det2 v Y)⁻¹ • v

/-- Jointly measurable recovery of `E` from `(A, d, a, z, Y)` via `limMetric`. -/
def expandVecLim (A : ℝ) (d : SineSchedule) (a : ℝ) (z : Fin d.period × RadianTorus)
    (Y : ℝ × ℝ) : ℝ × ℝ :=
  limMetric (expandVecApprox A d a z Y)

private lemma cocycleProdGen_inv_det (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (n : ℕ) :
    (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n).det = 1 := by
  induction n with
  | zero => simp [cocycleProdGen]
  | succ n ih => simp [cocycleProdGen, Matrix.det_mul, scheduleInvDerivMat_det, ih]

lemma expandVecLim_eq_of_regular {A : ℝ} {d : SineSchedule} {a χ : ℝ}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : a * det2 E Y = 1) :
    expandVecLim A d a z Y = E := by
  have ha_ne : a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hbr; norm_num at hbr
  refine limMetric_eq_of_tendsto ?_
  have hχ_pos : 0 < χ := hreg.1
  -- Ratio `norm2 (M_n E) / norm2 (M_n Y) → 0`
  have hratio : Tendsto (fun n : ℕ =>
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E) /
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) Y)) atTop (𝓝 0) := by
    have hE_ev := hreg.2.2.2.2.1.eventually (gt_mem_nhds (show -χ < -(χ / 2) by linarith))
    have hY_ev := hreg.2.2.2.2.2.eventually (lt_mem_nhds (half_lt_self hχ_pos))
    rw [Filter.eventually_atTop] at hE_ev hY_ev
    obtain ⟨N₁, hN₁⟩ := hE_ev
    obtain ⟨N₂, hN₂⟩ := hY_ev
    have hbound : ∀ n ≥ max (max N₁ N₂) 1,
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E) /
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) Y) ≤
        Real.exp (-χ * (n : ℝ)) := fun n hn => by
      have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
      set nE := norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E)
      set nY := norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) Y)
      have hdetM := cocycleProdGen_inv_det A d z n
      have hEY_ne : det2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E)
          (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) Y) ≠ 0 := by
        rw [det2_matApp, hdetM, one_mul]; exact hreg.2.1
      have hnE_pos : 0 < nE := norm2_pos_of_ne_zero fun h0 => by rw [h0] at hEY_ne; simp [det2] at hEY_ne
      have hnY_pos : 0 < nY := norm2_pos_of_ne_zero fun h0 => by rw [h0] at hEY_ne; simp [det2] at hEY_ne
      have hlogE : Real.log nE < -(χ / 2) * n := (div_lt_iff₀ hn_pos).mp (hN₁ n hn1)
      have hlogY : χ / 2 * n < Real.log nY := (lt_div_iff₀ hn_pos).mp (hN₂ n hn2)
      have hlog_div : Real.log (nE / nY) ≤ -χ * n := by
        rw [Real.log_div hnE_pos.ne' hnY_pos.ne']; linarith
      rw [← Real.exp_log (div_pos hnE_pos hnY_pos)]
      exact Real.exp_le_exp.mpr hlog_div
    have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-χ * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_nat hχ_pos
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Filter.eventually_atTop.mpr ⟨max (max N₁ N₂) 1, hbound⟩) hexp_lim
  -- Algebraic identity: `expandVecApprox n = E + (β_n / α_n) • Y` with `|β_n / α_n| ≤ √2 * (nE / nY)`
  have hdiff : ∀ n : ℕ, ‖expandVecApprox A d a z Y n - E‖ ≤
      (Real.sqrt 2 * ‖Y‖) *
        (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E) /
         norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) Y)) := fun n => by
    set M := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n
    have hdetM : M.det = 1 := cocycleProdGen_inv_det A d z n
    have hdetAdj : M.adjugate.det = 1 := by rw [Matrix.det_adjugate, hdetM]; norm_num
    have hM_adj : M * M.adjugate = 1 := by rw [Matrix.mul_adjugate, hdetM, one_smul]
    set w := matApp M Y
    set u := matApp M E
    have hEY_ne : det2 u w ≠ 0 := by rw [det2_matApp, hdetM, one_mul]; exact hreg.2.1
    have hw_pos : 0 < norm2 w := norm2_pos_of_ne_zero fun h0 => by rw [h0] at hEY_ne; simp [det2] at hEY_ne
    set e_i : ℝ × ℝ := if |w.1| ≤ |w.2| then (1, 0) else (0, 1)
    have hv_eq : (if |w.1| ≤ |w.2| then matApp M.adjugate (1, 0) else matApp M.adjugate (0, 1)) =
        matApp M.adjugate e_i := by dsimp only [e_i]; split_ifs <;> rfl
    set v := matApp M.adjugate e_i
    have hMv : matApp M v = e_i := by dsimp only [v]; rw [← matApp_mul, hM_adj]; simp [matApp]
    -- Cramer decomposition `v = α • E + β • Y`
    set α : ℝ := a * det2 v Y
    set β : ℝ := a * det2 E v
    have hα_eq : α = a * det2 e_i w := by
      have h := det2_matApp M v Y
      rw [hdetM, one_mul, hMv] at h
      dsimp only [α, w]; rw [← h]
    have hβ_eq : β = a * det2 u e_i := by
      have h := det2_matApp M E v
      rw [hdetM, one_mul, hMv] at h
      dsimp only [β, u]; rw [← h]
    have hv_cramer : v = α • E + β • Y := by
      apply Prod.ext
      · dsimp only [α, β, det2] at hbr ⊢
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination -v.1 * hbr
      · dsimp only [α, β, det2] at hbr ⊢
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination -v.2 * hbr
    have hα_lb : |a| * (norm2 w / Real.sqrt 2) ≤ |α| := by
      rw [hα_eq, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
      have hdet_e : |det2 e_i w| = max |w.1| |w.2| := by
        dsimp only [e_i]; split_ifs with hle
        · simp [det2, max_eq_right hle]
        · simp [det2, max_eq_left (le_of_not_ge hle)]
      rw [hdet_e, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      have hm_nn : 0 ≤ max |w.1| |w.2| := le_trans (abs_nonneg _) (le_max_left _ _)
      rw [← Real.sqrt_sq (mul_nonneg hm_nn (Real.sqrt_nonneg 2))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : w.1 ^ 2 ≤ (max |w.1| |w.2|) ^ 2 := by rw [← sq_abs w.1]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h2 : w.2 ^ 2 ≤ (max |w.1| |w.2|) ^ 2 := by rw [← sq_abs w.2]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      unfold normSq2; linarith
    have hβ_ub : |β| ≤ |a| * norm2 u := by
      rw [hβ_eq, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
      have hdet_u : |det2 u e_i| ≤ max |u.1| |u.2| := by
        dsimp only [e_i]; split_ifs <;> simp [det2]
      refine hdet_u.trans (max_le ?_ ?_)
      · unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.2])
      · unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.1])
    have hα_ne : α ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hα_lb
      have hpos : 0 < |a| * (norm2 w / Real.sqrt 2) :=
        mul_pos (abs_pos.mpr ha_ne) (div_pos hw_pos (Real.sqrt_pos.mpr (by norm_num)))
      linarith
    have hstep_eq : expandVecApprox A d a z Y n - E = (β / α) • Y := by
      change (a * det2 (if |w.1| ≤ |w.2| then matApp M.adjugate (1, 0) else matApp M.adjugate (0, 1)) Y)⁻¹ •
        (if |w.1| ≤ |w.2| then matApp M.adjugate (1, 0) else matApp M.adjugate (0, 1)) - E = (β / α) • Y
      rw [hv_eq]
      change α⁻¹ • v - E = (β / α) • Y
      rw [hv_cramer, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα_ne, one_smul, add_sub_cancel_left,
        div_eq_inv_mul]
    rw [hstep_eq, norm_smul, Real.norm_eq_abs, abs_div]
    have hdiv_le : |β| / |α| ≤ Real.sqrt 2 * (norm2 u / norm2 w) := by
      rw [div_le_iff₀ (abs_pos.mpr hα_ne)]
      have h1 : |a| * norm2 u ≤ (Real.sqrt 2 * (norm2 u / norm2 w)) * (|a| * (norm2 w / Real.sqrt 2)) := by
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hne_w : norm2 w ≠ 0 := hw_pos.ne'
        field_simp [hsq2, hne_w]; rfl
      exact hβ_ub.trans (h1.trans (mul_le_mul_of_nonneg_left hα_lb (mul_nonneg (Real.sqrt_nonneg 2) (div_nonneg (Real.sqrt_nonneg _) hw_pos.le))))
    calc |β| / |α| * ‖Y‖ ≤ (Real.sqrt 2 * (norm2 u / norm2 w)) * ‖Y‖ := mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg Y)
      _ = Real.sqrt 2 * ‖Y‖ * (norm2 u / norm2 w) := by ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun n : ℕ => (Real.sqrt 2 * ‖Y‖) *
      (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E) /
       norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) Y))) atTop (𝓝 0) := by
    simpa using hratio.const_mul (Real.sqrt 2 * ‖Y‖)
  exact squeeze_zero (fun _ => norm_nonneg _) hdiff hlim

/-! ### 2. Jointly measurable Picard reconstruction of `Γ 0 t` and `deriv (Γ 0) t` -/

/-- Elementary `k`-th Picard iterate depending only on `(K_seq, z₀, Y, t)`. -/
def picardRaw (K_seq : ℤ → ℝ) (z₀ Y : ℝ × ℝ) : ℕ → ℕ → ℂ → ℂ × ℂ
  | 0, _, _ => 0
  | k + 1, i, t =>
    t • toC2 (matAppR (sineDerivProd K_seq z₀ i) Y) -
      limMetric (fun M : ℕ => ∑ m ∈ Finset.range M,
        matAppC (sineDerivProd K_seq z₀ i * sl2Inv (sineDerivProd K_seq z₀ (i + m + 1)))
          (sineNonlin K_seq z₀ (i + m) (picardRaw K_seq z₀ Y k (i + m) t)))

/-- Elementary limit `Z_lim` depending only on `(K_seq, z₀, Y, t)`. -/
def zLimRaw (K_seq : ℤ → ℝ) (z₀ Y : ℝ × ℝ) (i : ℕ) (t : ℂ) : ℂ × ℂ :=
  limMetric (fun k : ℕ => picardRaw K_seq z₀ Y k i t)

/-- Elementary real canonical stable curve point `Γ 0 t` depending only on `(K_seq, z₀, Y, t)`. -/
def curve0Raw (K_seq : ℤ → ℝ) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  re2 (limMetric (fun N : ℕ =>
    RegularOrbitData.propagateFromC K_seq N 0 (toC2 (sineOrbit K_seq z₀ N) + zLimRaw K_seq z₀ Y N (t : ℂ))))

/-- Elementary velocity `deriv (Γ 0) t` via right difference quotients. -/
def vel0Raw (K_seq : ℤ → ℝ) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  limMetric (fun n : ℕ =>
    ((n + 1 : ℝ)) • (curve0Raw K_seq z₀ Y (t + ((n + 1 : ℝ))⁻¹) - curve0Raw K_seq z₀ Y t))

lemma picardRaw_eq_picard (D : RegularOrbitData) {R : ℝ} (hR : 1 ≤ R) :
    ∀ k : ℕ, ∀ i ≥ D.cutoff R hR, ∀ t ∈ ball (0 : ℂ) R,
      picardRaw D.K_seq D.z₀ D.Y k i t = D.picard k i t := by
  intro k
  induction k with
  | zero => intro i _ t _; rfl
  | succ k ih =>
    intro i hi t ht
    unfold picardRaw RegularOrbitData.picard
    congr 1
    have heq_term : ∀ m : ℕ,
        matAppC (sineDerivProd D.K_seq D.z₀ i * sl2Inv (sineDerivProd D.K_seq D.z₀ (i + m + 1)))
          (sineNonlin D.K_seq D.z₀ (i + m) (picardRaw D.K_seq D.z₀ D.Y k (i + m) t)) =
        matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t)) := fun m => by
      rw [ih (i + m) (le_trans hi (Nat.le_add_right i m)) t ht]; rfl
    simp_rw [heq_term]
    have hsum : Summable (fun m : ℕ =>
        matAppC (D.T_back (i + m + 1) i) (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ =>
          (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
            Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))) * D.geomRatio ^ m)
        (D.summable_geomRatio.mul_left _) fun m => ?_
      have hbd := (D.picard_properties hR k).1 (i + m) (le_trans hi (Nat.le_add_right i m)) t ht
      exact D.norm_tail_term_le i m (hbd.trans (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left _ _)))
    exact limMetric_eq_of_tendsto hsum.hasSum.tendsto_sum_nat

lemma curve0Raw_eq_Γ (D : RegularOrbitData) (t : ℝ) :
    curve0Raw D.K_seq D.z₀ D.Y t = D.Γ 0 t := by
  set m := ⌈‖(t : ℂ)‖⌉₊
  have hR : (1 : ℝ) ≤ (m : ℝ) + 2 := RegularOrbitData.one_le_nat_add_two m
  have ht : (t : ℂ) ∈ ball (0 : ℂ) ((m : ℝ) + 2) := by
    rw [mem_ball, dist_zero_right]; linarith [Nat.le_ceil ‖(t : ℂ)‖]
  have hev : ∀ N ≥ D.radAnchor m,
      RegularOrbitData.propagateFromC D.K_seq N 0 (toC2 (sineOrbit D.K_seq D.z₀ N) + zLimRaw D.K_seq D.z₀ D.Y N (t : ℂ)) =
      D.Γ_C 0 (t : ℂ) := fun N hN => by
    have hcut : D.cutoff ((m : ℝ) + 2) hR ≤ N := le_trans (D.cutoff_le_radAnchor m) hN
    have hzlim : zLimRaw D.K_seq D.z₀ D.Y N (t : ℂ) = D.Z_lim N (t : ℂ) := by
      unfold zLimRaw
      have hseq : (fun k => picardRaw D.K_seq D.z₀ D.Y k N (t : ℂ)) = fun k => D.picard k N (t : ℂ) :=
        funext fun k => picardRaw_eq_picard D hR k N hcut (t : ℂ) ht
      rw [hseq]
      exact limMetric_eq_of_tendsto (D.tendsto_picard_Z_lim hR hcut ht)
    rw [hzlim, D.Γ_C_eq_anchorCurve m 0 ht]
    exact D.anchorCurve_eq_of_ge hR (D.cutoff_le_radAnchor m) hN 0 ht
  unfold curve0Raw
  rw [limMetric_eq_of_tendsto (tendsto_atTop_of_eventually_const hev)]
  rfl

lemma vel0Raw_eq_deriv_Γ (D : RegularOrbitData) (t : ℝ) :
    vel0Raw D.K_seq D.z₀ D.Y t = deriv (D.Γ 0) t := by
  have hfun : curve0Raw D.K_seq D.z₀ D.Y = D.Γ 0 := funext (curve0Raw_eq_Γ D)
  unfold vel0Raw; rw [hfun]
  have hdiff : HasDerivAt (D.Γ 0) (deriv (D.Γ 0) t) t :=
    ((D.analytic_Γ 0 t (mem_univ t)).differentiableAt).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff
  have hinv_t : Tendsto (fun n : ℕ => t + ((n + 1 : ℝ))⁻¹) atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, inv_eq_zero]
        positivity⟩
  have hcomp := hslope.comp hinv_t
  refine limMetric_eq_of_tendsto ?_
  refine hcomp.congr fun n => ?_
  simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, inv_inv]

/-! ### 3. Jointly measurable `stableShiftFund γ` and exactness on `IsCanonicalRecentering` -/

/-- Fixed-schedule raw stable recentering helper. -/
def stableShiftRawAt (d : SineSchedule) (A a : ℝ) (i₀ : Fin d.period) (z_tor : RadianTorus)
    (Y : ℝ × ℝ) (t : ℝ) : CrossingCode :=
  let z₀ := torusCanonLift z_tor
  let K_seq := scheduleKickSeq A d i₀.val
  let z_t : Fin d.period × RadianTorus := (i₀, radianLiftProj (curve0Raw K_seq z₀ Y t))
  let Y_t := vel0Raw K_seq z₀ Y t
  let E_t := expandVecLim A d a z_t Y_t
  (d.isAlternating, A, a, i₀.val, z_t.2, E_t, Y_t)

/-- Raw (un-date-reduced) stable recentering at time `t` on `CrossingCode`. -/
def stableShiftRaw (γ : ℝ) (t : ℝ) (c : CrossingCode) : CrossingCode :=
  if c.1 then
    stableShiftRawAt (.alternating γ) c.2.1 c.2.2.1
      ⟨c.2.2.2.1 % (SineSchedule.alternating γ).period, Nat.mod_lt _ (SineSchedule.alternating γ).period_pos⟩
      c.2.2.2.2.1 c.2.2.2.2.2.2 t
  else
    stableShiftRawAt .constant c.2.1 c.2.2.1
      ⟨c.2.2.2.1 % SineSchedule.constant.period, Nat.mod_lt _ SineSchedule.constant.period_pos⟩
      c.2.2.2.2.1 c.2.2.2.2.2.2 t

/-- Canonical fundamental-domain stable shift `S_t` on `CrossingCode`. -/
def stableShiftFund (γ : ℝ) (t : ℝ) (c : CrossingCode) : CrossingCode :=
  codeToFund γ (stableShiftRaw γ t c)

/-- Exactness: whenever `IsCanonicalRecentering X X_t t`, `stableShiftFund γ t X.encode = codeToFund γ X_t.encode`. -/
lemma stableShiftFund_eq_of_isCanonicalRecentering {γ : ℝ} {X X_t : LabeledCrossing γ} {t : ℝ}
    (hrec : IsCanonicalRecentering X X_t t) :
    stableShiftFund γ t X.encode = codeToFund γ X_t.encode := by
  obtain ⟨z_lift, E_raw, χ, χ_t, C, hbr, hz_lift, hreg, hreg_t, ⟨n_shift, hshift⟩⟩ := hrec
  let L := X.label
  let z₀ := torusCanonLift X.point.2
  have hz₀ : radianLiftProj z₀ = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  let D := mkRegularOrbitData L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  let C₀ := mkCanonicalCurve L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  have hC₀_Γ : ∀ s : ℝ, C₀.Γ 0 s = D.Γ 0 s := fun _ => rfl
  obtain ⟨b, hb_ne, hYb, hΓ_eq, hproj_eq⟩ :=
    radianLiftProj_canonicalCurve_eq_scale L.scale_pos L.multiplier_ne_zero hz_lift hreg X.bracket_one C
      L.multiplier_ne_zero hz₀ hreg X.bracket_one C₀
  have hb1 : b = 1 := by
    have hY_ne : X.Y ≠ 0 := fun h0 => by have := X.bracket_one; rw [h0] at this; simp [det2] at this
    have h1 : (b - 1) • X.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hproj_t : radianLiftProj (D.Γ 0 t) = radianLiftProj (C.Γ 0 t) := by
    rw [← hC₀_Γ t, hproj_eq t, one_mul]
  have hvel_t : deriv (D.Γ 0) t = deriv (C.Γ 0) t := by
    have hfun : D.Γ 0 = fun s => z₀ + (C.Γ 0 s - z_lift) := funext fun s => by
      rw [← hC₀_Γ s, hΓ_eq s, one_mul]
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (C.Γ 0) t := (C.analytic 0 t (mem_univ t)).differentiableAt
    have hd1 : HasDerivAt (fun s => z₀ + (C.Γ 0 s - z_lift)) (0 + deriv (C.Γ 0) t) t :=
      (hasDerivAt_const t z₀).add (hdiff.hasDerivAt.sub_const z_lift)
    rw [zero_add] at hd1
    exact hd1.deriv
  have hAt_eq : stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y t =
      (L.schedule.isAlternating, L.scale, L.multiplier, X.point.1.val,
        radianLiftProj (C.Γ 0 t), E_raw, deriv (C.Γ 0) t) := by
    have hE_lim : expandVecLim L.scale L.schedule L.multiplier (X.point.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t) =
        E_raw := expandVecLim_eq_of_regular hreg_t hbr
    have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = D.Γ 0 t :=
      curve0Raw_eq_Γ D t
    have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = deriv (D.Γ 0) t :=
      vel0Raw_eq_deriv_Γ D t
    unfold stableShiftRawAt; dsimp only
    rw [hcurv, hvel, hproj_t, hvel_t, hE_lim]
  have hraw_eq : stableShiftRaw γ t X.encode =
      stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y t := by
    unfold stableShiftRaw LabeledCrossing.encode
    cases X with | mk L' pt E' Y' hbr' =>
    rcases L'.valid_schedule with hs | hs <;> cases L' <;> dsimp only [L] at hs ⊢ <;> subst hs
    · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
    · simp only [SineSchedule.isAlternating, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
  let W : LabeledCrossing γ :=
    { label := L, point := (X.point.1, radianLiftProj (C.Γ 0 t)),
      E := E_raw, Y := deriv (C.Γ 0) t, bracket_one := hbr }
  unfold stableShiftFund
  rw [hraw_eq, hAt_eq]
  change codeToFund γ W.encode = codeToFund γ X_t.encode
  rw [hshift, codeToFund_shiftDate]

/-! ### 4. Joint measurability of `expandVecLim`, `curve0Raw`, `vel0Raw`, and `stableShiftFund` -/

private lemma measurable_matApp_1d2 {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {v : α → ℝ × ℝ}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x => matApp (M x) (v x)) :=
  ((((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)).mul hv.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).mul hv.snd)).prodMk
  ((((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).mul hv.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)).mul hv.snd))

private lemma measurable_matAppC_1d2 {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {w : α → ℂ × ℂ}
    (hM : Measurable M) (hw : Measurable w) :
    Measurable (fun x => matAppC (M x) (w x)) := by
  have hc : ∀ i j : Fin 2, Measurable (fun x => ((M x i j : ℝ) : ℂ)) := fun i j =>
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM))
  exact (((hc 0 0).mul hw.fst).add ((hc 0 1).mul hw.snd)).prodMk
    (((hc 1 0).mul hw.fst).add ((hc 1 1).mul hw.snd))

private lemma measurable_matMul_1d2 {α : Type*} [MeasurableSpace α]
    {M₁ M₂ : α → Matrix (Fin 2) (Fin 2) ℝ} (h₁ : Measurable M₁) (h₂ : Measurable M₂) :
    Measurable (fun x => M₁ x * M₂ x) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  change Measurable (fun x => ∑ k : Fin 2, M₁ x i k * M₂ x k j)
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp h₁)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp h₂))

private lemma measurable_scheduleInvMap_1d2 (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap p.1 d p.2) := by
  have hmap : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleMap p.1 d p.2) := by
    have hi : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
        (⟨(p.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
      (measurable_of_countable (fun k : Fin d.period =>
        (⟨(k.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp (measurable_fst.comp measurable_snd)
    have hsin_c : Continuous sineRad := Real.continuous_sin.quotient_liftOn' _
    have hsin : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => sineRad p.2.2.1) :=
      hsin_c.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hent : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
      (measurable_of_countable (fun k : Fin d.period => d.entry k.val)).comp (measurable_fst.comp measurable_snd)
    have hq : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => p.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hp : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => p.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact hi.prodMk ((((hq.add hq).sub hp).add
      (QuotientAddGroup.continuous_mk.measurable.comp ((measurable_fst.mul hent).mul hsin))).prodMk hq)
  have hrev : Measurable (scheduleRev d) :=
    ((measurable_of_countable (fun k : Fin d.period =>
      (⟨(k.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  exact hrev.comp (hmap.comp (measurable_fst.prodMk (hrev.comp measurable_snd)))

private lemma measurable_scheduleInvDerivMat_1d2 (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvDerivMat p.1 d p.2) := by
  have hderiv : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleDerivMat p.1 d p.2) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · have hcos_c : Continuous cosRad := Real.continuous_cos.quotient_liftOn' _
      have hcos : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => cosRad p.2.2.1) :=
        hcos_c.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have hent : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
        (measurable_of_countable (fun k : Fin d.period => d.entry k.val)).comp (measurable_fst.comp measurable_snd)
      exact measurable_const.add ((measurable_fst.mul hent).mul hcos)
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
  have hM := hderiv.comp (measurable_fst.prodMk (measurable_scheduleInvMap_1d2 d))
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have hent : ∀ p : ℝ × (Fin d.period × RadianTorus),
      scheduleInvDerivMat p.1 d p.2 i j = (scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2)).adjugate i j := fun p => by
    unfold scheduleInvDerivMat; rw [Matrix.inv_def, scheduleDerivMat_det, Ring.inverse_one, one_smul]
  simp_rw [hent]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact (measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)
  · exact ((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).neg
  · exact ((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).neg
  · exact (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)

private lemma measurable_invCocycle_1d2 (d : SineSchedule) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      cocycleProdGen (scheduleInvMap p.1 d) (scheduleInvDerivMat p.1 d) p.2 n) := by
  have hinv_map := measurable_scheduleInvMap_1d2 d
  have hinv_deriv := measurable_scheduleInvDerivMat_1d2 d
  have hiter_z : ∀ k : ℕ, Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => (scheduleInvMap p.1 d)^[k] p.2) := fun k => by
    induction k with
    | zero => exact measurable_snd
    | succ k ih =>
      have heq : (fun p : ℝ × (Fin d.period × RadianTorus) => (scheduleInvMap p.1 d)^[k + 1] p.2) =
          (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap q.1 d q.2) ∘
            (fun p : ℝ × (Fin d.period × RadianTorus) => (p.1, (scheduleInvMap p.1 d)^[k] p.2)) :=
        funext fun p => Function.iterate_succ_apply' (scheduleInvMap p.1 d) k p.2
      rw [heq]
      exact hinv_map.comp (measurable_fst.prodMk ih)
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hstep := hinv_deriv.comp (measurable_fst.prodMk (hiter_z n))
    exact measurable_matMul_1d2 hstep ih

private lemma measurable_expandVecAlg_1d2 :
    Measurable (fun q : ℝ × Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) =>
      let w := matApp q.2.1 q.2.2
      let v := if |w.1| ≤ |w.2| then matApp q.2.1.adjugate (1, 0) else matApp q.2.1.adjugate (0, 1)
      (q.1 * det2 v q.2.2)⁻¹ • v) := by
  have ha : Measurable (fun q : ℝ × Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => q.1) := measurable_fst
  have hM : Measurable (fun q : ℝ × Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => q.2.1) := measurable_fst.comp measurable_snd
  have hY : Measurable (fun q : ℝ × Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => q.2.2) := measurable_snd.comp measurable_snd
  have hAdj : Measurable (fun q : ℝ × Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => q.2.1.adjugate) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact (measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)
    · exact ((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).neg
    · exact ((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).neg
    · exact (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)
  have hw := measurable_matApp_1d2 hM hY
  have hv1 : Measurable (fun q : ℝ × Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => matApp q.2.1.adjugate (1, 0)) :=
    measurable_matApp_1d2 hAdj measurable_const
  have hv2 : Measurable (fun q : ℝ × Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => matApp q.2.1.adjugate (0, 1)) :=
    measurable_matApp_1d2 hAdj measurable_const
  have hv : Measurable (fun q : ℝ × Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) =>
      if |(matApp q.2.1 q.2.2).1| ≤ |(matApp q.2.1 q.2.2).2| then matApp q.2.1.adjugate (1, 0) else matApp q.2.1.adjugate (0, 1)) :=
    Measurable.ite (measurableSet_le hw.fst.abs hw.snd.abs) hv1 hv2
  have hdet := (hv.fst.mul hY.snd).sub (hv.snd.mul hY.fst)
  exact ((ha.mul hdet).inv).smul hv

lemma measurable_expandVecLim (d : SineSchedule) :
    Measurable (fun p : ℝ × ℝ × (Fin d.period × RadianTorus) × (ℝ × ℝ) =>
      expandVecLim p.1 d p.2.1 p.2.2.1 p.2.2.2) := by
  unfold expandVecLim expandVecApprox
  refine measurable_limMetric fun n => ?_
  have hA : Measurable (fun p : ℝ × ℝ × (Fin d.period × RadianTorus) × (ℝ × ℝ) => p.1) := measurable_fst
  have ha : Measurable (fun p : ℝ × ℝ × (Fin d.period × RadianTorus) × (ℝ × ℝ) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hz : Measurable (fun p : ℝ × ℝ × (Fin d.period × RadianTorus) × (ℝ × ℝ) => p.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hY : Measurable (fun p : ℝ × ℝ × (Fin d.period × RadianTorus) × (ℝ × ℝ) => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hMn : Measurable (fun p : ℝ × ℝ × (Fin d.period × RadianTorus) × (ℝ × ℝ) =>
      cocycleProdGen (scheduleInvMap p.1 d) (scheduleInvDerivMat p.1 d) p.2.2.1 n) :=
    (measurable_invCocycle_1d2 d n).comp (hA.prodMk hz)
  exact measurable_expandVecAlg_1d2.comp (ha.prodMk (hMn.prodMk hY))

private lemma measurable_sineOrbit_1d2 (d : SineSchedule) (i₀ : Fin d.period) (n : ℕ) :
    Measurable (fun p : ℝ × (ℝ × ℝ) => sineOrbit (scheduleKickSeq p.1 d i₀.val) p.2 n) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    unfold sineOrbit sineStepR scheduleKickSeq
    exact (((measurable_const.mul ih.fst).add
      ((measurable_fst.mul measurable_const).mul (Real.continuous_sin.measurable.comp ih.fst))).sub ih.snd).prodMk ih.fst

private lemma measurable_sineDerivProd_1d2 (d : SineSchedule) (i₀ : Fin d.period) (n : ℕ) :
    Measurable (fun p : ℝ × (ℝ × ℝ) => sineDerivProd (scheduleKickSeq p.1 d i₀.val) p.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hstep : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        sineDerivMat (scheduleKickSeq p.1 d i₀.val) n (sineOrbit (scheduleKickSeq p.1 d i₀.val) p.2 n)) := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      fin_cases i <;> fin_cases j
      · unfold sineDerivMat scheduleKickSeq
        simp only [Matrix.of_apply]
        exact measurable_const.add ((measurable_fst.mul measurable_const).mul
          (Real.continuous_cos.measurable.comp (measurable_sineOrbit_1d2 d i₀ n).fst))
      · exact measurable_const
      · exact measurable_const
      · exact measurable_const
    exact measurable_matMul_1d2 hstep ih

private lemma measurable_sl2Inv_sineDerivProd_1d2 (d : SineSchedule) (i₀ : Fin d.period) (n : ℕ) :
    Measurable (fun p : ℝ × (ℝ × ℝ) => sl2Inv (sineDerivProd (scheduleKickSeq p.1 d i₀.val) p.2 n)) := by
  have hd := measurable_sineDerivProd_1d2 d i₀ n
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [sl2Inv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact (measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hd)
  · exact ((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hd)).neg
  · exact ((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hd)).neg
  · exact (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hd)

private lemma measurable_picardRaw_1d2 (d : SineSchedule) (i₀ : Fin d.period) (k i : ℕ) :
    Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
      picardRaw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 k i (p.2.2.2 : ℂ)) := by
  have hA : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.1) := measurable_fst
  have hz : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have hY : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have ht : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
  induction k generalizing i with
  | zero => exact measurable_const
  | succ k ih =>
    unfold picardRaw
    have hY_i : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
        (p.2.2.2 : ℂ) • toC2 (matAppR (sineDerivProd (scheduleKickSeq p.1 d i₀.val) p.2.1 i) p.2.2.1)) := by
      have hv := measurable_matApp_1d2 ((measurable_sineDerivProd_1d2 d i₀ i).comp (hA.prodMk hz)) hY
      have hvC : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
          toC2 (matAppR (sineDerivProd (scheduleKickSeq p.1 d i₀.val) p.2.1 i) p.2.2.1)) :=
        (Complex.continuous_ofReal.measurable.comp hv.fst).prodMk (Complex.continuous_ofReal.measurable.comp hv.snd)
      exact (Complex.continuous_ofReal.measurable.comp ht).smul hvC
    have hterm : ∀ m : ℕ, Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
        matAppC (sineDerivProd (scheduleKickSeq p.1 d i₀.val) p.2.1 i *
            sl2Inv (sineDerivProd (scheduleKickSeq p.1 d i₀.val) p.2.1 (i + m + 1)))
          (sineNonlin (scheduleKickSeq p.1 d i₀.val) p.2.1 (i + m)
            (picardRaw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 k (i + m) (p.2.2.2 : ℂ)))) := fun m => by
      have hM := measurable_matMul_1d2 ((measurable_sineDerivProd_1d2 d i₀ i).comp (hA.prodMk hz))
        ((measurable_sl2Inv_sineDerivProd_1d2 d i₀ (i + m + 1)).comp (hA.prodMk hz))
      have hq := ((measurable_sineOrbit_1d2 d i₀ (i + m)).comp (hA.prodMk hz)).fst
      have hu := (ih (i + m)).fst
      have hrem : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
          sinRem (sineOrbit (scheduleKickSeq p.1 d i₀.val) p.2.1 (i + m)).1
            (picardRaw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 k (i + m) (p.2.2.2 : ℂ)).1) := by
        unfold sinRem
        have hqC := Complex.continuous_ofReal.measurable.comp hq
        exact ((Complex.continuous_sin.measurable.comp (hqC.add hu)).sub
          (Complex.continuous_sin.measurable.comp hqC)).sub
          ((Complex.continuous_cos.measurable.comp hqC).mul hu)
      have hnl : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
          sineNonlin (scheduleKickSeq p.1 d i₀.val) p.2.1 (i + m)
            (picardRaw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 k (i + m) (p.2.2.2 : ℂ))) :=
        ((Complex.continuous_ofReal.measurable.comp (hA.mul measurable_const)).mul hrem).prodMk measurable_const
      exact measurable_matAppC_1d2 hM hnl
    exact hY_i.sub (measurable_limMetric fun M => Finset.measurable_sum _ fun m _ => hterm m)

private lemma measurable_backwardStepsC_1d2 (d : SineSchedule) (i₀ : Fin d.period) (a : ℤ) (k : ℕ) :
    Measurable (fun p : ℝ × (ℂ × ℂ) =>
      RegularOrbitData.backwardStepsC (scheduleKickSeq p.1 d i₀.val) a k p.2) := by
  induction k with
  | zero => exact measurable_snd
  | succ k ih =>
    unfold RegularOrbitData.backwardStepsC
    have hstep : Measurable (fun p : ℝ × (ℂ × ℂ) =>
        sineStepInvC (scheduleKickSeq p.1 d i₀.val) (a - ((k + 1 : ℕ) : ℤ)) p.2) := by
      unfold sineStepInvC scheduleKickSeq
      have hw1 : Measurable (fun p : ℝ × (ℂ × ℂ) => p.2.1) := measurable_fst.comp measurable_snd
      have hw2 : Measurable (fun p : ℝ × (ℂ × ℂ) => p.2.2) := measurable_snd.comp measurable_snd
      exact hw2.prodMk (((measurable_const.mul hw2).add
        ((Complex.continuous_ofReal.measurable.comp (measurable_fst.mul measurable_const)).mul
          (Complex.continuous_sin.measurable.comp hw2))).sub hw1)
    exact hstep.comp (measurable_fst.prodMk ih)

lemma measurable_curve0Raw_1d2 (d : SineSchedule) (i₀ : Fin d.period) :
    Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
      curve0Raw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 p.2.2.2) := by
  have hA : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.1) := measurable_fst
  have hz : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have hzlim : ∀ N : ℕ, Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
      zLimRaw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 N (p.2.2.2 : ℂ)) := fun N =>
    measurable_limMetric fun k => measurable_picardRaw_1d2 d i₀ k N
  have hre : Measurable re2 :=
    (Complex.continuous_re.measurable.comp measurable_fst).prodMk (Complex.continuous_re.measurable.comp measurable_snd)
  unfold curve0Raw
  refine hre.comp (measurable_limMetric fun N => ?_)
  have hN_eq : ∀ p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ,
      RegularOrbitData.propagateFromC (scheduleKickSeq p.1 d i₀.val) N 0
        (toC2 (sineOrbit (scheduleKickSeq p.1 d i₀.val) p.2.1 N) + zLimRaw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 N (p.2.2.2 : ℂ)) =
      RegularOrbitData.backwardStepsC (scheduleKickSeq p.1 d i₀.val) (N : ℤ) N
        (toC2 (sineOrbit (scheduleKickSeq p.1 d i₀.val) p.2.1 N) + zLimRaw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 N (p.2.2.2 : ℂ)) := fun p => by
    unfold RegularOrbitData.propagateFromC
    by_cases hle : (N : ℤ) ≤ 0
    · have h0 : N = 0 := by omega
      subst h0; rfl
    · simp only [hle, ↓reduceIte, sub_zero, Int.toNat_natCast]
  simp_rw [hN_eq]
  have horb_N : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
      sineOrbit (scheduleKickSeq p.1 d i₀.val) p.2.1 N) :=
    (measurable_sineOrbit_1d2 d i₀ N).comp (hA.prodMk hz)
  have horbC : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
      toC2 (sineOrbit (scheduleKickSeq p.1 d i₀.val) p.2.1 N)) :=
    (Complex.continuous_ofReal.measurable.comp horb_N.fst).prodMk
      (Complex.continuous_ofReal.measurable.comp horb_N.snd)
  exact (measurable_backwardStepsC_1d2 d i₀ (N : ℤ) N).comp (hA.prodMk (horbC.add (hzlim N)))

lemma measurable_vel0Raw_1d2 (d : SineSchedule) (i₀ : Fin d.period) :
    Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
      vel0Raw (scheduleKickSeq p.1 d i₀.val) p.2.1 p.2.2.1 p.2.2.2) := by
  have hcurve := measurable_curve0Raw_1d2 d i₀
  have hA : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.1) := measurable_fst
  have hz : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have hY : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have ht : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ => p.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
  unfold vel0Raw
  refine measurable_limMetric fun n => ?_
  have hshift_in : Measurable (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
      (p.1, p.2.1, p.2.2.1, p.2.2.2 + ((n + 1 : ℝ))⁻¹)) :=
    hA.prodMk (hz.prodMk (hY.prodMk (ht.add measurable_const)))
  exact (measurable_const (a := ((n + 1 : ℝ)))).smul ((hcurve.comp hshift_in).sub hcurve)

private lemma measurable_stableShiftRawAt (d : SineSchedule) (i₀ : Fin d.period) :
    Measurable (fun x : ℝ × CrossingCode =>
      stableShiftRawAt d x.2.2.1 x.2.2.2.1 i₀ x.2.2.2.2.2.1 x.2.2.2.2.2.2.2 x.1) := by
  have ht : Measurable (fun x : ℝ × CrossingCode => x.1) := measurable_fst
  have hc : Measurable (fun x : ℝ × CrossingCode => x.2) := measurable_snd
  have hc2 : Measurable (fun x : ℝ × CrossingCode => x.2.2) := measurable_snd.comp hc
  have hA : Measurable (fun x : ℝ × CrossingCode => x.2.2.1) := measurable_fst.comp hc2
  have hc3 : Measurable (fun x : ℝ × CrossingCode => x.2.2.2) := measurable_snd.comp hc2
  have ha : Measurable (fun x : ℝ × CrossingCode => x.2.2.2.1) := measurable_fst.comp hc3
  have hc4 : Measurable (fun x : ℝ × CrossingCode => x.2.2.2.2) := measurable_snd.comp hc3
  have hc5 : Measurable (fun x : ℝ × CrossingCode => x.2.2.2.2.2) := measurable_snd.comp hc4
  have hz0 := measurable_torusCanonLift.comp (measurable_fst.comp hc5)
  have hY : Measurable (fun x : ℝ × CrossingCode => x.2.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp hc5)
  have hpack := hA.prodMk (hz0.prodMk (hY.prodMk ht))
  have hproj_c : Continuous radianLiftProj :=
    (QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd)
  have hzt_tor := hproj_c.measurable.comp ((measurable_curve0Raw_1d2 d i₀).comp hpack)
  have hconst_i0 : Measurable (fun _ : ℝ × CrossingCode => i₀) := measurable_const
  have hzt := hconst_i0.prodMk hzt_tor
  have hYt := (measurable_vel0Raw_1d2 d i₀).comp hpack
  have hEt := (measurable_expandVecLim d).comp (hA.prodMk (ha.prodMk (hzt.prodMk hYt)))
  have hconst_alt : Measurable (fun _ : ℝ × CrossingCode => d.isAlternating) := measurable_const
  have hconst_iv : Measurable (fun _ : ℝ × CrossingCode => i₀.val) := measurable_const
  have hres := hconst_alt.prodMk (hA.prodMk (ha.prodMk
    (hconst_iv.prodMk (hzt_tor.prodMk (hEt.prodMk hYt)))))
  convert hres using 1
  funext x; rfl

lemma measurable_stableShiftRaw (γ : ℝ) : Measurable (Function.uncurry (stableShiftRaw γ)) := by
  intro S hS
  have heq : Function.uncurry (stableShiftRaw γ) ⁻¹' S =
      (⋃ i₀ : Fin (SineSchedule.alternating γ).period,
        { x : ℝ × CrossingCode | x.2.1 = true ∧ x.2.2.2.2.1 % (SineSchedule.alternating γ).period = i₀.val } ∩
        (fun x : ℝ × CrossingCode =>
          stableShiftRawAt (.alternating γ) x.2.2.1 x.2.2.2.1 i₀ x.2.2.2.2.2.1 x.2.2.2.2.2.2.2 x.1) ⁻¹' S) ∪
      (⋃ i₀ : Fin SineSchedule.constant.period,
        { x : ℝ × CrossingCode | x.2.1 = false ∧ x.2.2.2.2.1 % SineSchedule.constant.period = i₀.val } ∩
        (fun x : ℝ × CrossingCode =>
          stableShiftRawAt .constant x.2.2.1 x.2.2.2.1 i₀ x.2.2.2.2.2.1 x.2.2.2.2.2.2.2 x.1) ⁻¹' S) := by
    ext ⟨t, c⟩
    simp only [mem_preimage, Function.uncurry, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    rcases c with ⟨cb, A, a, idx, ztor, E, Y⟩
    cases cb
    · constructor
      · intro h
        right
        refine ⟨⟨idx % SineSchedule.constant.period, Nat.mod_lt _ SineSchedule.constant.period_pos⟩,
          ⟨rfl, rfl⟩, by simpa [stableShiftRaw] using h⟩
      · rintro (⟨_, ⟨hfalse, _⟩, _⟩ | ⟨i₀, ⟨_, hi⟩, h⟩)
        · exact Bool.noConfusion hfalse
        · have hi_fin : (⟨idx % SineSchedule.constant.period, Nat.mod_lt _ SineSchedule.constant.period_pos⟩ :
              Fin SineSchedule.constant.period) = i₀ := Fin.ext hi
          simpa [stableShiftRaw, hi_fin] using h
    · constructor
      · intro h
        left
        refine ⟨⟨idx % (SineSchedule.alternating γ).period, Nat.mod_lt _ (SineSchedule.alternating γ).period_pos⟩,
          ⟨rfl, rfl⟩, by simpa [stableShiftRaw] using h⟩
      · rintro (⟨i₀, ⟨_, hi⟩, h⟩ | ⟨_, ⟨htrue, _⟩, _⟩)
        · have hi_fin : (⟨idx % (SineSchedule.alternating γ).period, Nat.mod_lt _ (SineSchedule.alternating γ).period_pos⟩ :
              Fin (SineSchedule.alternating γ).period) = i₀ := Fin.ext hi
          simpa [stableShiftRaw, hi_fin] using h
        · exact Bool.noConfusion htrue
  rw [heq]
  refine (MeasurableSet.iUnion fun i₀ => ?_).union (MeasurableSet.iUnion fun i₀ => ?_)
  · have hsel_m : MeasurableSet { x : ℝ × CrossingCode | x.2.1 = true ∧ x.2.2.2.2.1 % (SineSchedule.alternating γ).period = i₀.val } :=
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton true)).inter
        (((measurable_of_countable (fun k : ℕ => k % (SineSchedule.alternating γ).period)).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
          (measurableSet_singleton i₀.val))
    exact hsel_m.inter ((measurable_stableShiftRawAt (.alternating γ) i₀) hS)
  · have hsel_m : MeasurableSet { x : ℝ × CrossingCode | x.2.1 = false ∧ x.2.2.2.2.1 % SineSchedule.constant.period = i₀.val } :=
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton false)).inter
        (((measurable_of_countable (fun k : ℕ => k % SineSchedule.constant.period)).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
          (measurableSet_singleton i₀.val))
    exact hsel_m.inter ((measurable_stableShiftRawAt .constant i₀) hS)

lemma measurable_stableShiftFund (γ : ℝ) : Measurable (Function.uncurry (stableShiftFund γ)) :=
  (measurable_codeToFund γ).comp (measurable_stableShiftRaw γ)

end SmallParameterStandardMap.Rigidity.R11
