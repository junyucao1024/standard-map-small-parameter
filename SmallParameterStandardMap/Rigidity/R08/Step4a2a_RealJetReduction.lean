module

public import SmallParameterStandardMap.Rigidity.R08.Step4a1_CyclicJetScalar
public import SmallParameterStandardMap.Rigidity.R08.Step3b1a_BranchAndGraphCover

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4a2a, `≤ 600` lines): Real Taylor Jet Reduction

1. `taylor2_coeffs_of_O_t3`: extracts `f 0 = c0`, `deriv f 0 = c1`, and `deriv (deriv f) 0 = 2 * c2`
   from a `C^2` function satisfying `|f t - (c0 + c1 t + c2 t^2)| ≤ C |t|^3` near `0`.
2. `scheduleLiftDerivIter_eq_cyclicMonoPrefix`: identifies the real lifted derivative product
   with `cyclicMonoPrefix`.
3. `jetScalar_eq_zero_of_real_jets` (`R08` L119–128): deduces `jetScalar = 0` from the
   two `O(|t|^3)` jet hypotheses in `UniformSaddleDataProp` Part (1).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Matrix Filter Set Topology
open scoped BigOperators Matrix

section RealJetTaylorReduction

private lemma diff_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) :=
  ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf).2.2.differentiable (by norm_num)

/-- From `ContDiff ℝ 2 f` and `|f t - (c0 + c1 * t + c2 * t^2)| ≤ C * |t|^3` near `0`,
extract `f 0 = c0`, `deriv f 0 = c1`, and `deriv (deriv f) 0 = 2 * c2`. -/
lemma taylor2_coeffs_of_O_t3 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {c0 c1 c2 C : ℝ}
    (hO : ∀ᶠ t in 𝓝 (0 : ℝ), |f t - (c0 + c1 * t + c2 * t ^ 2)| ≤ C * |t| ^ 3) :
    f 0 = c0 ∧ deriv f 0 = c1 ∧ deriv (deriv f) 0 = 2 * c2 := by
  let g : ℝ → ℝ := fun t => f t - (c0 + c1 * t + c2 * t ^ 2)
  have hpoly : ContDiff ℝ 2 (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2))
  have hg_c2 : ContDiff ℝ 2 g := hf.sub hpoly
  have hg_diff : Differentiable ℝ g := hg_c2.differentiable (by norm_num)
  have hg'_diff : Differentiable ℝ (deriv g) := diff_deriv_of_contDiff2 hg_c2
  have hg0 : g 0 = 0 := by
    have h0 := hO.self_of_nhds
    simp only [abs_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero] at h0
    exact abs_nonpos_iff.mp (by simpa [g] using h0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hO
  have hδ_bound : ∀ t : ℝ, |t| < δ → |g t| ≤ C * |t| ^ 3 := fun t ht =>
    hδ (by simpa [Real.dist_eq] using ht)
  have hdg0 : deriv g 0 = 0 := by
    have htend : Tendsto (fun t : ℝ => (g t - g 0) / t) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (hg_diff 0).hasDerivAt
      simpa [smul_eq_mul, div_eq_inv_mul] using h1
    have hzero : Tendsto (fun t : ℝ => (g t - g 0) / t) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => |C| * |t| ^ 2) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
          self_mem_nhdsWithin] with t ht hne
        have htb : |t| < δ := by simpa [Real.dist_eq] using ht
        have htabs : 0 < |t| := abs_pos.mpr hne
        rw [hg0, sub_zero, Real.norm_eq_abs, abs_div]
        have h1 : |g t| ≤ |C| * |t| ^ 3 :=
          (hδ_bound t htb).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        calc |g t| / |t| ≤ (|C| * |t| ^ 3) / |t| := div_le_div_of_nonneg_right h1 htabs.le
          _ = |C| * |t| ^ 2 := by field_simp [htabs.ne']
      · have hc : Continuous (fun t : ℝ => |C| * |t| ^ 2) :=
          continuous_const.mul (continuous_abs.pow 2)
        have h0 : Tendsto (fun t : ℝ => |C| * |t| ^ 2) (𝓝 0) (𝓝 (|C| * |0| ^ 2)) := hc.continuousAt
        simp only [abs_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique htend hzero
  have hddg0 : deriv (deriv g) 0 = 0 := by
    have hseq : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ c < min (δ / 2) (1 / ((k : ℝ) + 1)) ∧
        |deriv g c / c| ≤ 2 * |C| * (1 / ((k : ℝ) + 1)) := fun k => by
      let t : ℝ := min (δ / 2) (1 / ((k : ℝ) + 1))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by positivity)
      have ht_lt_δ : |t| < δ := by
        rw [abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (by linarith)
      have ht_le : t ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (f := fun x : ℝ => x ^ 2)
        (f' := fun x : ℝ => 2 * x) (g := g) (g' := deriv g) ht_pos
        (continuous_pow 2).continuousOn
        (fun x _ => by simpa [pow_one] using hasDerivAt_pow 2 x)
        hg_diff.continuous.continuousOn
        (fun x _ => (hg_diff x).hasDerivAt)
      have hc_pos : 0 < c := hc_mem.1
      have hratio : deriv g c / c = 2 * g t / t ^ 2 := by
        rw [hg0, sub_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hc_eq
        field_simp [hc_pos.ne', ht_pos.ne']; linarith
      refine ⟨c, hc_pos, hc_mem.2, ?_⟩
      rw [hratio, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_pos ht_pos]
      have hgt : |g t| ≤ |C| * t ^ 3 := by
        have h1 := hδ_bound t ht_lt_δ; rw [abs_of_pos ht_pos] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      calc 2 * |g t| / t ^ 2 ≤ 2 * (|C| * t ^ 3) / t ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgt (by norm_num)) (by positivity)
        _ = 2 * |C| * t := by field_simp [ht_pos.ne']
        _ ≤ 2 * |C| * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left ht_le (by positivity)
    choose c hc_pos hc_lt hc_bd using hseq
    have hc_tend : Tendsto c atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨squeeze_zero (fun k => (hc_pos k).le)
        (fun k => (hc_lt k).le.trans (min_le_right _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => (hc_pos k).ne'⟩
    have hslope : Tendsto (fun t : ℝ => deriv g t / t) (𝓝[≠] 0) (𝓝 (deriv (deriv g) 0)) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (hg'_diff 0).hasDerivAt
      simpa [hdg0, sub_zero, smul_eq_mul, div_eq_inv_mul] using h1
    have hlim1 : Tendsto (fun k => deriv g (c k) / c k) atTop (𝓝 (deriv (deriv g) 0)) :=
      hslope.comp hc_tend
    have hlim2 : Tendsto (fun k => deriv g (c k) / c k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k : ℕ => 2 * |C| * (1 / ((k : ℝ) + 1)))
        (fun k => by rw [Real.norm_eq_abs]; exact hc_bd k) ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * |C|)
    exact tendsto_nhds_unique hlim1 hlim2
  have hdp : ∀ t : ℝ, HasDerivAt (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2) (c1 + 2 * c2 * t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => c0 + c1 * x) (0 + c1 * 1) t :=
      (hasDerivAt_const t c0).fun_add ((hasDerivAt_id t).const_mul c1)
    have h2 : HasDerivAt (fun x : ℝ => c2 * x ^ 2) (c2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul c2
    have h3 := h1.fun_add h2
    have hval : 0 + c1 * 1 + c2 * ((2 : ℕ) * t ^ (2 - 1)) = c1 + 2 * c2 * t := by norm_num; ring
    rwa [hval] at h3
  have hddp : HasDerivAt (fun x : ℝ => c1 + 2 * c2 * x) (2 * c2) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => c1 + 2 * c2 * x) (0 + 2 * c2 * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) c1).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c2))
    have hval : 0 + 2 * c2 * 1 = 2 * c2 := by ring
    rwa [hval] at h1
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_diff : Differentiable ℝ (deriv f) := diff_deriv_of_contDiff2 hf
  have hdg_eq : deriv g = fun t => deriv f t - (c1 + 2 * c2 * t) := funext fun t =>
    ((hf_diff t).hasDerivAt.fun_sub (hdp t)).deriv
  refine ⟨by linarith [show g 0 = f 0 - c0 by simp [g]], ?_, ?_⟩
  · have h := congrFun hdg_eq 0; simp only [mul_zero, add_zero, hdg0] at h; linarith
  · have h := ((hf'_diff 0).hasDerivAt.fun_sub hddp).deriv
    change deriv (fun x => deriv f x - (c1 + 2 * c2 * x)) 0 = _ at h
    rw [← hdg_eq, hddg0] at h; linarith

lemma scheduleLiftDerivIter_eq_cyclicMonoPrefix (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z_lift : ℝ × ℝ) {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    scheduleLiftDerivIter A d i₀.val k z_lift =
      cyclicMonoPrefix (fun j : Fin n =>
        2 + A * d.entry (i₀.val + j.val) * Real.cos (scheduleLiftIter A d i₀.val j.val z_lift).1)
        k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnat : ((i₀.val : ℤ) + (k : ℤ)).natAbs = i₀.val + k := by omega
    simp only [scheduleLiftDerivIter, cyclicMonoPrefix, ih (by omega),
      scheduleLiftDeriv, stepMat, hnat]

private lemma contDiff_scheduleLiftIter_real (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (k : ℕ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => scheduleLiftIter A d i₀ k z) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih =>
    simp only [scheduleLiftIter, scheduleLift]
    exact (((contDiff_const.mul ih.fst).add
      (contDiff_const.mul (Real.contDiff_sin.comp ih.fst))).sub ih.snd).prodMk ih.fst

private lemma contDiff_scheduleLiftDerivIter_real (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (k : ℕ)
    (r s : Fin 2) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => scheduleLiftDerivIter A d i₀ k z r s) := by
  induction k generalizing r s with
  | zero => exact contDiff_const
  | succ k ih =>
    have hstep : ∀ u v : Fin 2, ContDiff ℝ ⊤
        (fun z : ℝ × ℝ => scheduleLiftDeriv A d (i₀ + k) (scheduleLiftIter A d i₀ k z) u v) := by
      intro u v; fin_cases u <;> fin_cases v
      · exact contDiff_const.add
          (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_scheduleLiftIter_real A d i₀ k).fst))
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
    simp only [scheduleLiftDerivIter, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hstep r 0).mul (ih 0 s)).add ((hstep r 1).mul (ih 1 s))

private lemma hasDerivAt_sin_comp_2 {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) :
    deriv (fun t => Real.sin (q t)) 0 = Real.cos (q 0) * deriv q 0 ∧
    deriv (deriv (fun t => Real.sin (q t))) 0 =
      Real.cos (q 0) * deriv (deriv q) 0 - Real.sin (q 0) * (deriv q 0) ^ 2 := by
  have hqd : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hq'd : Differentiable ℝ (deriv q) := diff_deriv_of_contDiff2 hq
  have h1 : ∀ t, HasDerivAt (fun x => Real.sin (q x)) (Real.cos (q t) * deriv q t) t :=
    fun t => (Real.hasDerivAt_sin (q t)).comp t (hqd t).hasDerivAt
  have h1_eq : deriv (fun x => Real.sin (q x)) = fun t => Real.cos (q t) * deriv q t :=
    funext fun t => (h1 t).deriv
  have h2 := (((Real.hasDerivAt_cos (q 0)).comp 0 (hqd 0).hasDerivAt).fun_mul (hq'd 0).hasDerivAt).deriv
  refine ⟨(h1 0).deriv, ?_⟩
  rw [h1_eq]
  change deriv (fun i => (Real.cos ∘ q) i * deriv q i) 0 = _
  rw [h2]; simp only [Function.comp_apply]; ring

private lemma hasDerivAt_cos_mul_2 {q w : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hw : ContDiff ℝ 2 w) :
    deriv (fun t => Real.cos (q t) * w t) 0 =
      Real.cos (q 0) * deriv w 0 - Real.sin (q 0) * deriv q 0 * w 0 ∧
    deriv (deriv (fun t => Real.cos (q t) * w t)) 0 =
      Real.cos (q 0) * deriv (deriv w) 0 -
      2 * Real.sin (q 0) * deriv q 0 * deriv w 0 -
      Real.sin (q 0) * deriv (deriv q) 0 * w 0 -
      Real.cos (q 0) * (deriv q 0) ^ 2 * w 0 := by
  have hqd : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hq'd : Differentiable ℝ (deriv q) := diff_deriv_of_contDiff2 hq
  have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hw'd : Differentiable ℝ (deriv w) := diff_deriv_of_contDiff2 hw
  have h1 : ∀ t, HasDerivAt (fun x => Real.cos (q x) * w x)
      ((-Real.sin (q t) * deriv q t) * w t + Real.cos (q t) * deriv w t) t := fun t =>
    ((Real.hasDerivAt_cos (q t)).comp t (hqd t).hasDerivAt).fun_mul (hwd t).hasDerivAt
  have h1_eq : deriv (fun x => Real.cos (q x) * w x) =
      fun t => (-Real.sin (q t) * deriv q t) * w t + Real.cos (q t) * deriv w t :=
    funext fun t => (h1 t).deriv
  have hd_term1 : HasDerivAt (fun t => (-Real.sin (q t) * deriv q t) * w t)
      (((-(Real.cos (q 0) * deriv q 0)) * deriv q 0 + (-Real.sin (q 0)) * deriv (deriv q) 0) * w 0 +
        (-Real.sin (q 0) * deriv q 0) * deriv w 0) 0 :=
    ((((Real.hasDerivAt_sin (q 0)).comp 0 (hqd 0).hasDerivAt).neg.fun_mul (hq'd 0).hasDerivAt).fun_mul
      (hwd 0).hasDerivAt)
  have hd_term2 : HasDerivAt (fun t => Real.cos (q t) * deriv w t)
      ((-Real.sin (q 0) * deriv q 0) * deriv w 0 + Real.cos (q 0) * deriv (deriv w) 0) 0 :=
    ((Real.hasDerivAt_cos (q 0)).comp 0 (hqd 0).hasDerivAt).fun_mul (hw'd 0).hasDerivAt
  have h2 := (hd_term1.fun_add hd_term2).deriv
  refine ⟨by linarith [(h1 0).deriv], ?_⟩
  rw [h1_eq, h2]; ring

/-- **Real Jet Obstruction Reduction (`R08` L119–128)**:
If a saddle periodic point `(z, z_lift, n)` admits order-2 jets `(Γ, W)` satisfying the two
`O(|t|^3)` conditions in `UniformSaddleDataProp` Part (1), then its real `jetScalar` vanishes. -/
theorem jetScalar_eq_zero_of_real_jets {A : ℝ} {d : SineSchedule}
    (z : Fin d.period × RadianTorus) (z_lift : ℝ × ℝ) {n : ℕ} (hn : 0 < n)
    (hzl : radianLiftProj z_lift = z.2)
    (hz_per : (scheduleMap A d)^[n] z = z)
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace|)
    {lam : ℝ} (hlam_lt : |lam| < 1)
    (hlam_tr : lam + lam⁻¹ = (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace)
    (y a W0 W1 W2 : ℝ × ℝ) (hdet : det2 W0 y = 1)
    (hΓ : ∃ C₁ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (scheduleLiftIter A d z.1.val n (z_lift + t • y + (t ^ 2) • a) -
        (scheduleLiftIter A d z.1.val n z_lift + (lam * t) • y + ((lam * t) ^ 2) • a)) ≤ C₁ * |t| ^ 3)
    (hW : ∃ C₂ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (matApp (scheduleLiftDerivIter A d z.1.val n (z_lift + t • y + (t ^ 2) • a))
          (W0 + t • W1 + (t ^ 2) • W2) -
        lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)) ≤ C₂ * |t| ^ 3) :
    let x : Fin n → ℝ := fun k => (scheduleLiftIter A d z.1.val k.val z_lift).1
    let m : Fin n → ℝ := fun k => 2 + A * d.entry (z.1.val + k.val) * Real.cos (x k)
    let g : Fin n → ℝ := fun k => -(A * d.entry (z.1.val + k.val) * Real.sin (x k))
    let jv : Fin n → ℝ := fun k => -(A * d.entry (z.1.val + k.val) * Real.cos (x k))
    ∃ (y_fin w_fin : Fin n → ℝ),
      lam ≠ 0 ∧ lam ≠ lam⁻¹ ∧
      cyclicOp hn m lam *ᵥ y_fin = 0 ∧
      cyclicOp hn m lam⁻¹ *ᵥ w_fin = 0 ∧
      cyclicState hn lam⁻¹ w_fin ⟨0, hn⟩ 0 * cyclicState hn lam y_fin ⟨0, hn⟩ 1 -
        cyclicState hn lam⁻¹ w_fin ⟨0, hn⟩ 1 * cyclicState hn lam y_fin ⟨0, hn⟩ 0 = 1 ∧
      jetScalar hn m g jv lam y_fin w_fin = 0 := by
  intro x m g jv
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [h0, _root_.inv_zero, add_zero] at hlam_tr
    rw [← hlam_tr, abs_zero] at hhyp; linarith
  have hlam_ne_inv : lam ≠ lam⁻¹ := fun h => by
    have h1 : |lam| ^ 2 = 1 := by
      calc |lam| ^ 2 = |lam| * |lam| := sq _
        _ = |lam| * |lam⁻¹| := by rw [← h]
        _ = |lam * lam⁻¹| := (abs_mul _ _).symm
        _ = 1 := by rw [mul_inv_cancel₀ hlam_ne, abs_one]
    have h2 : |lam| ^ 2 < 1 := by nlinarith [abs_nonneg lam]
    linarith
  obtain ⟨_, _, _, _, hder_eq⟩ := exists_saddleLift_of_periodic A d z z_lift hzl n hz_per
  have hM_eq : cyclicMonodromy m = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n := by
    rw [← hder_eq, scheduleLiftDerivIter_eq_cyclicMonoPrefix A d z.1 z_lift n le_rfl]; rfl
  have hlam_ne1 : lam ≠ 1 := fun h => by rw [h, abs_one] at hlam_lt; linarith
  have hlam_sq : lam ^ 2 + lam + 1 ≠ 0 := by nlinarith [sq_nonneg (lam + 1 / 2)]
  have ⟨hd1, hd2⟩ := cyclicOp_one_and_sq_det_ne_zero hn m hlam_ne
    (by rw [hM_eq]; exact hlam_tr.symm) hlam_ne1 hlam_sq
  let Γ : ℝ → ℝ × ℝ := fun t => z_lift + t • y + (t ^ 2) • a
  let W : ℝ → ℝ × ℝ := fun t => W0 + t • W1 + (t ^ 2) • W2
  have hΓ_c : ContDiff ℝ ⊤ Γ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add ((contDiff_id.pow 2).smul contDiff_const)
  have hW_c : ContDiff ℝ ⊤ W :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add ((contDiff_id.pow 2).smul contDiff_const)
  let Q : ℕ → ℝ → ℝ := fun k t => (scheduleLiftIter A d z.1.val k (Γ t)).1
  let V : ℕ → ℝ → ℝ := fun k t => (matApp (scheduleLiftDerivIter A d z.1.val k (Γ t)) (W t)).1
  have hQ_c : ∀ k, ContDiff ℝ 2 (Q k) := fun k =>
    (((contDiff_scheduleLiftIter_real A d z.1.val k).comp hΓ_c).fst).of_le le_top
  have hV_c : ∀ k, ContDiff ℝ 2 (V k) := fun k => by
    have h00 : ContDiff ℝ 2 (fun t => scheduleLiftDerivIter A d z.1.val k (Γ t) 0 0) :=
      ((contDiff_scheduleLiftDerivIter_real A d z.1.val k 0 0).comp hΓ_c).of_le le_top
    have h01 : ContDiff ℝ 2 (fun t => scheduleLiftDerivIter A d z.1.val k (Γ t) 0 1) :=
      ((contDiff_scheduleLiftDerivIter_real A d z.1.val k 0 1).comp hΓ_c).of_le le_top
    exact (h00.mul (hW_c.fst.of_le le_top)).add (h01.mul (hW_c.snd.of_le le_top))
  have hQ_snd : ∀ k t, (scheduleLiftIter A d z.1.val (k + 1) (Γ t)).2 = Q k t := fun _ _ => rfl
  have hV_snd : ∀ k t, (matApp (scheduleLiftDerivIter A d z.1.val (k + 1) (Γ t)) (W t)).2 = V k t :=
    fun k t => by
      simp only [matApp, scheduleLiftDerivIter, Matrix.mul_apply, Fin.sum_univ_two, scheduleLiftDeriv,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, V]
  have hQ_rec : ∀ k t, Q (k + 1) t + (scheduleLiftIter A d z.1.val k (Γ t)).2 - 2 * Q k t =
      A * d.entry (z.1.val + k) * Real.sin (Q k t) := fun k t => by
    have hnat : ((z.1.val : ℤ) + (k : ℤ)).natAbs = z.1.val + k := by omega
    simp only [Q, scheduleLiftIter, scheduleLift, hnat]; ring
  have hV_rec : ∀ k t, V (k + 1) t + (matApp (scheduleLiftDerivIter A d z.1.val k (Γ t)) (W t)).2 -
      2 * V k t = A * d.entry (z.1.val + k) * Real.cos (Q k t) * V k t := fun k t => by
    have hnat : ((z.1.val : ℤ) + (k : ℤ)).natAbs = z.1.val + k := by omega
    simp only [V, Q, matApp, scheduleLiftDerivIter, Matrix.mul_apply, Fin.sum_univ_two,
      scheduleLiftDeriv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hnat]
    ring
  have habs_le_norm2 : ∀ u : ℝ × ℝ, |u.1| ≤ norm2 u ∧ |u.2| ≤ norm2 u := fun u =>
    ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by simp [normSq2]; positivity),
     by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by simp [normSq2]; positivity)⟩
  obtain ⟨C₁, hC₁⟩ := hΓ
  obtain ⟨C₂, hC₂⟩ := hW
  have hQn_O : ∀ᶠ t in 𝓝 (0 : ℝ),
      |Q n t - ((scheduleLiftIter A d z.1.val n z_lift).1 + (lam * y.1) * t + (lam ^ 2 * a.1) * t ^ 2)| ≤
        C₁ * |t| ^ 3 :=
    hC₁.mono fun t ht => by
      have heq : (scheduleLiftIter A d z.1.val n (Γ t) -
          (scheduleLiftIter A d z.1.val n z_lift + (lam * t) • y + ((lam * t) ^ 2) • a)).1 =
          Q n t - ((scheduleLiftIter A d z.1.val n z_lift).1 + (lam * y.1) * t + (lam ^ 2 * a.1) * t ^ 2) := by
        simp only [Q, Γ, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      rw [← heq]; exact (habs_le_norm2 _).1.trans ht
  have hQn1_O : ∀ᶠ t in 𝓝 (0 : ℝ),
      |Q (n - 1) t - ((scheduleLiftIter A d z.1.val n z_lift).2 + (lam * y.2) * t + (lam ^ 2 * a.2) * t ^ 2)| ≤
        C₁ * |t| ^ 3 :=
    hC₁.mono fun t ht => by
      have hnn : n - 1 + 1 = n := by omega
      have hq2 : (scheduleLiftIter A d z.1.val n (Γ t)).2 = Q (n - 1) t := by
        conv_lhs => rw [← hnn]
        exact hQ_snd (n - 1) t
      have heq : (scheduleLiftIter A d z.1.val n (Γ t) -
          (scheduleLiftIter A d z.1.val n z_lift + (lam * t) • y + ((lam * t) ^ 2) • a)).2 =
          Q (n - 1) t - ((scheduleLiftIter A d z.1.val n z_lift).2 + (lam * y.2) * t + (lam ^ 2 * a.2) * t ^ 2) := by
        simp only [Γ, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq2]; ring
      rw [← heq]; exact (habs_le_norm2 _).2.trans ht
  have hVn_O : ∀ᶠ t in 𝓝 (0 : ℝ),
      |V n t - ((lam⁻¹ * W0.1) + W1.1 * t + (lam * W2.1) * t ^ 2)| ≤ C₂ * |t| ^ 3 :=
    hC₂.mono fun t ht => by
      have heq : (matApp (scheduleLiftDerivIter A d z.1.val n (Γ t)) (W t) -
          lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)).1 =
          V n t - ((lam⁻¹ * W0.1) + W1.1 * t + (lam * W2.1) * t ^ 2) := by
        simp only [V, Γ, W, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hlam_ne]
      rw [← heq]; exact (habs_le_norm2 _).1.trans ht
  have hVn1_O : ∀ᶠ t in 𝓝 (0 : ℝ),
      |V (n - 1) t - ((lam⁻¹ * W0.2) + W1.2 * t + (lam * W2.2) * t ^ 2)| ≤ C₂ * |t| ^ 3 :=
    hC₂.mono fun t ht => by
      have hnn : n - 1 + 1 = n := by omega
      have hv2 : (matApp (scheduleLiftDerivIter A d z.1.val n (Γ t)) (W t)).2 = V (n - 1) t := by
        conv_lhs => rw [← hnn]
        exact hV_snd (n - 1) t
      have heq : (matApp (scheduleLiftDerivIter A d z.1.val n (Γ t)) (W t) -
          lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)).2 =
          V (n - 1) t - ((lam⁻¹ * W0.2) + W1.2 * t + (lam * W2.2) * t ^ 2) := by
        simp only [Γ, W, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hv2]
        field_simp [hlam_ne]
      rw [← heq]; exact (habs_le_norm2 _).2.trans ht
  have ⟨_, hdy_n, hda_n⟩ := taylor2_coeffs_of_O_t3 (hQ_c n) hQn_O
  have ⟨_, hdy_n1, hda_n1⟩ := taylor2_coeffs_of_O_t3 (hQ_c (n - 1)) hQn1_O
  have ⟨hw_n, hdu_n, hdv_n⟩ := taylor2_coeffs_of_O_t3 (hV_c n) hVn_O
  have ⟨hw_n1, hdu_n1, hdv_n1⟩ := taylor2_coeffs_of_O_t3 (hV_c (n - 1)) hVn1_O
  have hQ0_0 : Q 0 = fun t => z_lift.1 + t * y.1 + t ^ 2 * a.1 := funext fun t => by
    simp [Q, Γ, scheduleLiftIter]
  have hV0_0 : V 0 = fun t => W0.1 + t * W1.1 + t ^ 2 * W2.1 := funext fun t => by
    simp [V, W, scheduleLiftDerivIter, matApp]
  have ⟨_, hdy_0, hda_0⟩ := taylor2_coeffs_of_O_t3 (hQ_c 0)
    (c0 := z_lift.1) (c1 := y.1) (c2 := a.1) (C := 0) (Eventually.of_forall fun t => by
      rw [hQ0_0]; simp [mul_comm])
  have ⟨hw_0, hdu_0, hdv_0⟩ := taylor2_coeffs_of_O_t3 (hV_c 0)
    (c0 := W0.1) (c1 := W1.1) (c2 := W2.1) (C := 0) (Eventually.of_forall fun t => by
      rw [hV0_0]; simp [mul_comm])
  let y_fin : Fin n → ℝ := fun k => deriv (Q k.val) 0
  let a_fin : Fin n → ℝ := fun k => deriv (deriv (Q k.val)) 0 / 2
  let w_fin : Fin n → ℝ := fun k => V k.val 0
  let u_fin : Fin n → ℝ := fun k => deriv (V k.val) 0
  let v_fin : Fin n → ℝ := fun k => deriv (deriv (V k.val)) 0 / 2
  have hQ_at0 : ∀ k : Fin n, Q k.val 0 = x k := fun k => by simp [Q, Γ, x]
  have hprev_Q : ∀ k : Fin n,
      deriv (fun t => (scheduleLiftIter A d z.1.val k.val (Γ t)).2) 0 =
        (if k.val = 0 then lam⁻¹ else 1) * y_fin ((finNext hn).symm k) ∧
      deriv (deriv (fun t => (scheduleLiftIter A d z.1.val k.val (Γ t)).2)) 0 / 2 =
        (if k.val = 0 then (lam ^ 2)⁻¹ else 1) * a_fin ((finNext hn).symm k) := fun k => by
    by_cases hk0 : k.val = 0
    · have hsym : (finNext hn).symm k = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simp [finNext, hk0, Nat.mod_eq_of_lt (by omega : n - 1 < n)])
      have hf2 : (fun t => (scheduleLiftIter A d z.1.val k.val (Γ t)).2) =
          fun t => z_lift.2 + t * y.2 + t ^ 2 * a.2 := funext fun t => by
        simp [hk0, scheduleLiftIter, Γ]
      have ⟨_, hd1', hd2'⟩ := taylor2_coeffs_of_O_t3 (f := fun t => z_lift.2 + t * y.2 + t ^ 2 * a.2)
        ((contDiff_const.add (contDiff_id.mul contDiff_const)).add ((contDiff_id.pow 2).mul contDiff_const))
        (c0 := z_lift.2) (c1 := y.2) (c2 := a.2) (C := 0) (Eventually.of_forall fun t => by simp [mul_comm])
      rw [hf2, ite_eq_left hk0, ite_eq_left hk0, hsym]
      refine ⟨?_, ?_⟩
      · dsimp only [y_fin]; rw [hd1', hdy_n1]; field_simp [hlam_ne]
      · dsimp only [a_fin]; rw [hd2', hda_n1]; field_simp [hlam_ne]
    · have hsym : (finNext hn).symm k = ⟨k.val - 1, by omega⟩ := by
        apply Fin.ext; simp only [finNext, Equiv.coe_fn_symm_mk]
        rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hkk : k.val - 1 + 1 = k.val := by omega
      have hf2 : (fun t => (scheduleLiftIter A d z.1.val k.val (Γ t)).2) = Q (k.val - 1) :=
        funext fun t => by simpa [hkk] using hQ_snd (k.val - 1) t
      rw [hf2, ite_eq_right hk0, ite_eq_right hk0, one_mul, one_mul, hsym]; exact ⟨rfl, rfl⟩
  have hprev_V : ∀ k : Fin n,
      (matApp (scheduleLiftDerivIter A d z.1.val k.val (Γ 0)) (W 0)).2 =
        (if k.val = 0 then (lam⁻¹)⁻¹ else 1) * w_fin ((finNext hn).symm k) ∧
      deriv (fun t => (matApp (scheduleLiftDerivIter A d z.1.val k.val (Γ t)) (W t)).2) 0 =
        (if k.val = 0 then (1 : ℝ)⁻¹ else 1) * u_fin ((finNext hn).symm k) ∧
      deriv (deriv (fun t => (matApp (scheduleLiftDerivIter A d z.1.val k.val (Γ t)) (W t)).2)) 0 / 2 =
        (if k.val = 0 then lam⁻¹ else 1) * v_fin ((finNext hn).symm k) := fun k => by
    by_cases hk0 : k.val = 0
    · have hsym : (finNext hn).symm k = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simp [finNext, hk0, Nat.mod_eq_of_lt (by omega : n - 1 < n)])
      have hf2 : (fun t => (matApp (scheduleLiftDerivIter A d z.1.val k.val (Γ t)) (W t)).2) =
          fun t => W0.2 + t * W1.2 + t ^ 2 * W2.2 := funext fun t => by
        simp [hk0, scheduleLiftDerivIter, matApp, W]
      have ⟨_, hd1', hd2'⟩ := taylor2_coeffs_of_O_t3 (f := fun t => W0.2 + t * W1.2 + t ^ 2 * W2.2)
        ((contDiff_const.add (contDiff_id.mul contDiff_const)).add ((contDiff_id.pow 2).mul contDiff_const))
        (c0 := W0.2) (c1 := W1.2) (c2 := W2.2) (C := 0) (Eventually.of_forall fun t => by simp [mul_comm])
      rw [ite_eq_left hk0, ite_eq_left hk0, ite_eq_left hk0, hsym]
      refine ⟨?_, ?_, ?_⟩
      · have h00 := congrFun hf2 0; rw [h00, inv_inv]
        dsimp only [w_fin]; rw [hw_n1]; field_simp [hlam_ne]; ring
      · rw [hf2, inv_one, one_mul, hd1']; dsimp only [u_fin]; rw [hdu_n1]
      · rw [hf2, hd2']; dsimp only [v_fin]; rw [hdv_n1]; field_simp [hlam_ne]
    · have hsym : (finNext hn).symm k = ⟨k.val - 1, by omega⟩ := by
        apply Fin.ext; simp only [finNext, Equiv.coe_fn_symm_mk]
        rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hkk : k.val - 1 + 1 = k.val := by omega
      have hf2 : (fun t => (matApp (scheduleLiftDerivIter A d z.1.val k.val (Γ t)) (W t)).2) = V (k.val - 1) :=
        funext fun t => by simpa [hkk] using hV_snd (k.val - 1) t
      rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hk0, one_mul, one_mul, one_mul, hsym]
      exact ⟨by have := congrFun hf2 0; exact this, by rw [hf2], by rw [hf2]⟩
  have hnext_Q : ∀ k : Fin n,
      deriv (Q (k.val + 1)) 0 = (if k.val + 1 = n then lam else 1) * y_fin (finNext hn k) ∧
      deriv (deriv (Q (k.val + 1))) 0 / 2 =
        (if k.val + 1 = n then lam ^ 2 else 1) * a_fin (finNext hn k) := fun k => by
    by_cases hlast : k.val + 1 = n
    · have hfn : finNext hn k = ⟨0, hn⟩ := Fin.ext (by simp [finNext, hlast])
      rw [ite_eq_left hlast, ite_eq_left hlast, hfn, hlast]
      refine ⟨by dsimp only [y_fin]; rw [hdy_n, hdy_0], by dsimp only [a_fin]; rw [hda_n, hda_0]; ring⟩
    · have hfn : finNext hn k = ⟨k.val + 1, by omega⟩ :=
        Fin.ext (by simp [finNext, Nat.mod_eq_of_lt (by omega : k.val + 1 < n)])
      rw [ite_eq_right hlast, ite_eq_right hlast, one_mul, one_mul, hfn]; exact ⟨rfl, rfl⟩
  have hnext_V : ∀ k : Fin n,
      V (k.val + 1) 0 = (if k.val + 1 = n then lam⁻¹ else 1) * w_fin (finNext hn k) ∧
      deriv (V (k.val + 1)) 0 = (if k.val + 1 = n then (1 : ℝ) else 1) * u_fin (finNext hn k) ∧
      deriv (deriv (V (k.val + 1))) 0 / 2 =
        (if k.val + 1 = n then lam else 1) * v_fin (finNext hn k) := fun k => by
    by_cases hlast : k.val + 1 = n
    · have hfn : finNext hn k = ⟨0, hn⟩ := Fin.ext (by simp [finNext, hlast])
      rw [ite_eq_left hlast, ite_eq_left hlast, ite_eq_left hlast, hfn, hlast]
      refine ⟨by dsimp only [w_fin]; rw [hw_n, hw_0],
        by dsimp only [u_fin]; rw [hdu_n, hdu_0, one_mul],
        by dsimp only [v_fin]; rw [hdv_n, hdv_0]; ring⟩
    · have hfn : finNext hn k = ⟨k.val + 1, by omega⟩ :=
        Fin.ext (by simp [finNext, Nat.mod_eq_of_lt (by omega : k.val + 1 < n)])
      rw [ite_eq_right hlast, ite_eq_right hlast, ite_eq_right hlast, one_mul, one_mul, one_mul, hfn]
      exact ⟨rfl, rfl, rfl⟩
  have hdiff_lin2 : ∀ (f₁ f₂ f₃ : ℝ → ℝ), ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ → ContDiff ℝ 2 f₃ →
      deriv (fun t => f₁ t + f₂ t - 2 * f₃ t) 0 = deriv f₁ 0 + deriv f₂ 0 - 2 * deriv f₃ 0 ∧
      deriv (deriv (fun t => f₁ t + f₂ t - 2 * f₃ t)) 0 =
        deriv (deriv f₁) 0 + deriv (deriv f₂) 0 - 2 * deriv (deriv f₃) 0 := fun f₁ f₂ f₃ h₁ h₂ h₃ => by
    have d₁ := h₁.differentiable (by norm_num)
    have d₂ := h₂.differentiable (by norm_num)
    have d₃ := h₃.differentiable (by norm_num)
    have d₁' := diff_deriv_of_contDiff2 h₁
    have d₂' := diff_deriv_of_contDiff2 h₂
    have d₃' := diff_deriv_of_contDiff2 h₃
    have h1 : deriv (fun t => f₁ t + f₂ t - 2 * f₃ t) = fun t => deriv f₁ t + deriv f₂ t - 2 * deriv f₃ t :=
      funext fun t => (((d₁ t).hasDerivAt.fun_add (d₂ t).hasDerivAt).fun_sub
        ((d₃ t).hasDerivAt.const_mul 2)).deriv
    have h2 := (((d₁' 0).hasDerivAt.fun_add (d₂' 0).hasDerivAt).fun_sub
      ((d₃' 0).hasDerivAt.const_mul 2)).deriv
    rw [h1]; exact ⟨rfl, h2⟩
  have hQ_snd_c : ∀ k : Fin n, ContDiff ℝ 2 (fun t => (scheduleLiftIter A d z.1.val k.val (Γ t)).2) :=
    fun k => (((contDiff_scheduleLiftIter_real A d z.1.val k.val).comp hΓ_c).snd).of_le le_top
  have hV_snd_c : ∀ k : Fin n, ContDiff ℝ 2
      (fun t => (matApp (scheduleLiftDerivIter A d z.1.val k.val (Γ t)) (W t)).2) := fun k => by
    have h10 : ContDiff ℝ 2 (fun t => scheduleLiftDerivIter A d z.1.val k.val (Γ t) 1 0) :=
      ((contDiff_scheduleLiftDerivIter_real A d z.1.val k.val 1 0).comp hΓ_c).of_le le_top
    have h11 : ContDiff ℝ 2 (fun t => scheduleLiftDerivIter A d z.1.val k.val (Γ t) 1 1) :=
      ((contDiff_scheduleLiftDerivIter_real A d z.1.val k.val 1 1).comp hΓ_c).of_le le_top
    exact (h10.mul (hW_c.fst.of_le le_top)).add (h11.mul (hW_c.snd.of_le le_top))
  have hy_ker : cyclicOp hn m lam *ᵥ y_fin = 0 := funext fun k => by
    rw [cyclicOp_mulVec]; simp only [Pi.zero_apply]
    have h1 := congrArg (fun f => deriv f 0) (funext (hQ_rec k.val))
    have hsin_d0 : DifferentiableAt ℝ (fun t => Real.sin (Q k.val t)) 0 :=
      (Real.differentiable_sin.comp ((hQ_c k.val).differentiable (by norm_num))) 0
    rw [(hdiff_lin2 _ _ _ (hQ_c (k.val + 1)) (hQ_snd_c k) (hQ_c k.val)).1,
      deriv_const_mul _ hsin_d0,
      (hasDerivAt_sin_comp_2 (hQ_c k.val)).1, (hnext_Q k).1, (hprev_Q k).1, hQ_at0 k] at h1
    dsimp only [m, y_fin] at h1 ⊢; linarith
  have ha_eq : cyclicOp hn m (lam ^ 2) *ᵥ a_fin = fun k => g k * (y_fin k) ^ 2 / 2 := funext fun k => by
    rw [cyclicOp_mulVec]
    have h1 : deriv (fun t => A * d.entry (z.1.val + k.val) * Real.sin (Q k.val t)) =
        fun t => A * d.entry (z.1.val + k.val) * deriv (fun s => Real.sin (Q k.val s)) t :=
      funext fun t => deriv_const_mul _ ((Real.differentiable_sin.comp ((hQ_c k.val).differentiable (by norm_num))) t)
    have h2 := congrArg (fun f => deriv (deriv f) 0) (funext (hQ_rec k.val))
    have hsin_c2 : ContDiff ℝ 2 (fun t => Real.sin (Q k.val t)) :=
      (Real.contDiff_sin.of_le le_top).comp (hQ_c k.val)
    rw [(hdiff_lin2 _ _ _ (hQ_c (k.val + 1)) (hQ_snd_c k) (hQ_c k.val)).2, h1,
      deriv_const_mul _ (diff_deriv_of_contDiff2 hsin_c2 0),
      (hasDerivAt_sin_comp_2 (hQ_c k.val)).2, hQ_at0 k] at h2
    have hn2 := (hnext_Q k).2; have hp2 := (hprev_Q k).2
    dsimp only [m, g, y_fin, a_fin] at hn2 hp2 h2 ⊢; linarith
  have hw_ker : cyclicOp hn m lam⁻¹ *ᵥ w_fin = 0 := funext fun k => by
    rw [cyclicOp_mulVec]; simp only [Pi.zero_apply]
    have h0 := hV_rec k.val 0
    rw [(hnext_V k).1, (hprev_V k).1, hQ_at0 k] at h0
    dsimp only [m, w_fin] at h0 ⊢; linarith
  have hu_eq : cyclicOp hn m 1 *ᵥ u_fin = fun k => g k * (y_fin k * w_fin k) := funext fun k => by
    rw [cyclicOp_mulVec]
    have h1 := congrArg (fun f => deriv f 0) (funext (hV_rec k.val))
    have hcw : Differentiable ℝ (fun t => Real.cos (Q k.val t) * V k.val t) :=
      (Real.differentiable_cos.comp ((hQ_c k.val).differentiable (by norm_num))).mul
        ((hV_c k.val).differentiable (by norm_num))
    rw [show (fun t => A * d.entry (z.1.val + k.val) * Real.cos (Q k.val t) * V k.val t) =
        fun t => A * d.entry (z.1.val + k.val) * (Real.cos (Q k.val t) * V k.val t) from
        funext fun t => by ring] at h1
    rw [(hdiff_lin2 _ _ _ (hV_c (k.val + 1)) (hV_snd_c k) (hV_c k.val)).1,
      deriv_const_mul _ (hcw 0), (hasDerivAt_cos_mul_2 (hQ_c k.val) (hV_c k.val)).1,
      (hnext_V k).2.1, (hprev_V k).2.1, hQ_at0 k] at h1
    dsimp only [m, g, y_fin, w_fin, u_fin] at h1 ⊢; linarith
  have hv_eq : cyclicOp hn m lam *ᵥ v_fin =
      fun k => g k * (y_fin k * u_fin k + w_fin k * a_fin k) + jv k * (y_fin k) ^ 2 * w_fin k / 2 :=
    funext fun k => by
      rw [cyclicOp_mulVec]
      have hcw_c : ContDiff ℝ 2 (fun t => Real.cos (Q k.val t) * V k.val t) :=
        ((Real.contDiff_cos.of_le le_top).comp (hQ_c k.val)).mul (hV_c k.val)
      have h1 : deriv (fun t => A * d.entry (z.1.val + k.val) * Real.cos (Q k.val t) * V k.val t) =
          fun t => A * d.entry (z.1.val + k.val) * deriv (fun s => Real.cos (Q k.val s) * V k.val s) t :=
        funext fun t => by
          rw [show (fun s => A * d.entry (z.1.val + k.val) * Real.cos (Q k.val s) * V k.val s) =
            fun s => A * d.entry (z.1.val + k.val) * (Real.cos (Q k.val s) * V k.val s) from
            funext fun s => by ring]
          exact deriv_const_mul _ (hcw_c.differentiable (by norm_num) t)
      have h2 := congrArg (fun f => deriv (deriv f) 0) (funext (hV_rec k.val))
      rw [(hdiff_lin2 _ _ _ (hV_c (k.val + 1)) (hV_snd_c k) (hV_c k.val)).2, h1,
        deriv_const_mul _ (diff_deriv_of_contDiff2 hcw_c 0),
        (hasDerivAt_cos_mul_2 (hQ_c k.val) (hV_c k.val)).2, hQ_at0 k] at h2
      have hn2 := (hnext_V k).2.2; have hp2 := (hprev_V k).2.2
      dsimp only [m, g, jv, y_fin, a_fin, w_fin, u_fin, v_fin] at hn2 hp2 h2 ⊢; linarith
  have hdet_state : cyclicState hn lam⁻¹ w_fin ⟨0, hn⟩ 0 * cyclicState hn lam y_fin ⟨0, hn⟩ 1 -
      cyclicState hn lam⁻¹ w_fin ⟨0, hn⟩ 1 * cyclicState hn lam y_fin ⟨0, hn⟩ 0 = 1 := by
    have hst_y1 : cyclicState hn lam y_fin ⟨0, hn⟩ 1 = y.2 := by
      have hp := (hprev_Q ⟨0, hn⟩).1
      simp only [↓reduceIte] at hp
      simp only [cyclicState, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
      rw [← hp]
      have hf2 : (fun t => (scheduleLiftIter A d z.1.val 0 (Γ t)).2) =
          fun t => z_lift.2 + t * y.2 + t ^ 2 * a.2 := funext fun t => by simp [scheduleLiftIter, Γ]
      rw [hf2]
      exact (taylor2_coeffs_of_O_t3 (f := fun t => z_lift.2 + t * y.2 + t ^ 2 * a.2)
        ((contDiff_const.add (contDiff_id.mul contDiff_const)).add ((contDiff_id.pow 2).mul contDiff_const))
        (c0 := z_lift.2) (c1 := y.2) (c2 := a.2) (C := 0) (Eventually.of_forall fun t => by simp [mul_comm])).2.1
    have hst_w1 : cyclicState hn lam⁻¹ w_fin ⟨0, hn⟩ 1 = W0.2 := by
      have hp := (hprev_V ⟨0, hn⟩).1
      simp only [↓reduceIte] at hp
      simp only [cyclicState, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
      rw [← hp]; simp [scheduleLiftDerivIter, matApp, W]
    have hst_y0 : cyclicState hn lam y_fin ⟨0, hn⟩ 0 = y.1 := hdy_0
    have hst_w0 : cyclicState hn lam⁻¹ w_fin ⟨0, hn⟩ 0 = W0.1 := hw_0
    rw [hst_w0, hst_y1, hst_w1, hst_y0]; exact hdet
  exact ⟨y_fin, w_fin, hlam_ne, hlam_ne_inv, hy_ker, hw_ker, hdet_state,
    jetScalar_eq_zero_of_eqs hn m g jv y_fin w_fin a_fin u_fin v_fin hd1 hd2 hw_ker ha_eq hu_eq hv_eq⟩

end RealJetTaylorReduction

end SmallParameterStandardMap.Rigidity.R08
