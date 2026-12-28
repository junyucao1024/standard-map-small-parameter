module

public import SmallParameterStandardMap.Convergence.R22.Step3a2a3_TerminalShear
public import SmallParameterStandardMap.Convergence.R22.Step3a2b1_DeepArmShear

@[expose] public section

/-!
# R22 Step 3a2b2: Full-Sequence Shear Convergence `[U_o]_q → [G]_q` with Derivative (`R22` L115)

Completes `R22` L115 by combining `Step3a2a3` (`terminal_inward_shear_convergence`), `Step3a2b1`
(`deep_block_chain_shear_sum`), `R27.Step4.holomorphic_box_subseq_limit`, and Vandermonde
polynomial identification:
1. `holo_scalar_openBox_subseq_limit`: scalar Montel extraction on `openBox R r` for eventually
   holomorphic uniformly bounded `f : ℕ → ℂ → ℂ`.
2. `real_taylorRem_eq_of_subseq_sum`: identifies any real-valued holomorphic limit `g_hol`
   vanishing to order `q + 1` at `0` whose real part is approximated by degree-`q` subtractions
   of partial sums of `G = ∑' j, (u_step j - tay4 (u_step j))` as literally `G - tay_q G` (both
   in value and first derivative on `[-R, R]`).
3. `exterior_shear_full_convergence`: full-sequence uniform convergence on `Icc (-R) R` of both
   `(f n t).re → [G]_q t` and `(deriv (f n) t).re → deriv [G]_q t` from fixed-strip boundedness
   and arbitrary-depth cutoff-plus-tail approximation with vanishing deep tail `tailErr L → 0`.
-/

namespace SmallParameterStandardMap.R22.Step3

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-- Real degree-`q` Taylor polynomial at `0`: `T_q G (t) = ∑_{k=0}^q (G^{(k)}(0) / k!) t^k`. -/
def tayQ (G : ℝ → ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (q + 1), (iteratedDeriv k G 0 / (Nat.factorial k : ℝ)) * t ^ k

/-! ## 1. Scalar Montel Extraction on `openBox R r` -/

/-- Scalar wrapper around `R27.Step4.holomorphic_box_subseq_limit` for eventually holomorphic,
uniformly bounded `f : ℕ → ℂ → ℂ` on `openBox R r`. -/
lemma holo_scalar_openBox_subseq_limit {R r M : ℝ} (hR : 0 < R) (hr : 0 < r) (hM : 0 ≤ M)
    {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (openBox R r))
    (hbd : ∀ᶠ n in atTop, ∀ w ∈ openBox R r, ‖f n w‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g_lim : ℂ → ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ g_lim (openBox R (r / 2)) ∧
      TendstoUniformlyOn (fun n => f (φ n)) g_lim atTop (complexBox R (r / 2)) ∧
      TendstoUniformlyOn (fun n => deriv (f (φ n))) (deriv g_lim) atTop (complexBox R (r / 3)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hdiff.and hbd)
  let Φ : ℕ → ℂ → (Fin 1 → ℂ) := fun n w _ => f (n + N₀) w
  have hΦ_diff : ∀ n, DifferentiableOn ℂ (Φ n) (openComplexBox R r) := fun n =>
    differentiableOn_pi.mpr fun _ => (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
  have hΦ_bd : ∀ n, ∀ w ∈ openComplexBox R r, ‖Φ n w‖ ≤ M := fun n w hw => by
    rw [pi_norm_le_iff_of_nonneg hM]; intro _; exact (hN₀ (n + N₀) (Nat.le_add_left _ _)).2 w hw
  obtain ⟨φ₀, Ψ, hφ₀, hΨ_diff, _, hΨ_unif, hΨ_der, _⟩ :=
    holomorphic_box_subseq_limit hR hr hM hΦ_diff hΦ_bd
  let φ : ℕ → ℕ := fun n => φ₀ n + N₀
  let g_lim : ℂ → ℂ := fun w => Ψ w 0
  have hφ_mono : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hφ₀ hab) N₀
  have hg_diff : DifferentiableOn ℂ g_lim (openBox R (r / 2)) :=
    (differentiableOn_pi.mp hΨ_diff) 0
  have hder_eq : ∀ (h : ℂ → Fin 1 → ℂ) (w : ℂ), DifferentiableAt ℂ h w →
      deriv (fun z => h z 0) w = deriv h w 0 := fun h w hh => by
    have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt
      w hh.hasDerivAt).deriv
    simpa [Function.comp_def] using h1
  refine ⟨φ, g_lim, hφ_mono, hg_diff, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff] at hΨ_unif ⊢
    intro ε hε
    exact (hΨ_unif ε hε).mono fun n hn w hw => by
      have h := hn w hw
      rw [dist_eq_norm] at h ⊢
      exact lt_of_le_of_lt (norm_le_pi_norm (Ψ w - Φ (φ₀ n) w) 0) h
  · rw [Metric.tendstoUniformlyOn_iff] at hΨ_der ⊢
    intro ε hε
    exact (hΨ_der ε hε).mono fun n hn w hw => by
      have h := hn w hw
      have hw_open : w ∈ openComplexBox R (r / 2) := complexBox_subset_openComplexBox (by linarith) hw
      have hda_lim : DifferentiableAt ℂ Ψ w := hΨ_diff.differentiableAt ((isOpen_openComplexBox R (r / 2)).mem_nhds hw_open)
      have hda_n : DifferentiableAt ℂ (Φ (φ₀ n)) w :=
        (hΦ_diff (φ₀ n)).differentiableAt ((isOpen_openComplexBox R r).mem_nhds
          (complexBox_subset_openComplexBox (by linarith) hw))
      rw [hder_eq Ψ w hda_lim, show deriv (f (φ n)) w = deriv (fun z => Φ (φ₀ n) z 0) w from rfl,
        hder_eq (Φ (φ₀ n)) w hda_n, dist_eq_norm]
      rw [dist_eq_norm] at h
      exact lt_of_le_of_lt (norm_le_pi_norm (deriv Ψ w - deriv (Φ (φ₀ n)) w) 0) h

/-! ## 2. Real-Analytic Taylor Remainder Identification via Vandermonde -/

/-- If `g_hol` is holomorphic on `openBox R r₀`, real on `(-R - r₀, R + r₀)`, vanishes to order
`q + 1` at `0`, `G : ℝ → ℝ` is real-analytic on `ℝ` with `HasSum (fun j => u_step j t - tay4 (u_step j) t) (G t)`
for `t ∈ [-R, R]`, and degree-`q` polynomials `c L` satisfy
`(∑ j ∈ range (K L), (u_step j t - tay4 (u_step j) t)) - ∑ k : Fin (q + 1), c L k * t ^ k.val → (g_hol t).re`
with `K L → ∞`, then for every `t ∈ [-R, R]`:
`(g_hol t).re = G t - tayQ G q t` and `(deriv g_hol t).re = deriv (fun s => G s - tayQ G q s) t`. -/
lemma real_taylorRem_eq_of_subseq_sum {R r₀ : ℝ} {q : ℕ} (hR : 0 < R) (hr₀ : 0 < r₀)
    {G : ℝ → ℝ} {u_step : ℕ → ℝ → ℝ} {g_hol : ℂ → ℂ} {K : ℕ → ℕ} {c : ℕ → Fin (q + 1) → ℝ}
    (hG_an : AnalyticOnNhd ℝ G univ)
    (hG_sum : ∀ t ∈ Icc (-R) R, HasSum (fun j : ℕ => u_step j t - tay4 (u_step j) t) (G t))
    (hg_diff : DifferentiableOn ℂ g_hol (openBox R r₀))
    (hg_real : ∀ x : ℝ, |x| < R + r₀ → (g_hol x).im = 0)
    (hg_van : ∀ k ≤ q, iteratedDslope g_hol k 0 = 0)
    (hK_top : Tendsto K atTop atTop)
    (hlim : ∀ t ∈ Icc (-R) R,
      Tendsto (fun L => (∑ j ∈ Finset.range (K L), (u_step j t - tay4 (u_step j) t)) -
        ∑ k : Fin (q + 1), c L k * t ^ k.val) atTop (𝓝 (g_hol (t : ℂ)).re)) :
    ∀ t ∈ Icc (-R) R,
      (g_hol (t : ℂ)).re = G t - tayQ G q t ∧
      (deriv g_hol (t : ℂ)).re = deriv (fun s => G s - tayQ G q s) t := by
  -- Step 1: pointwise convergence of polynomials `p_L(t) → G t - (g_hol t).re` on `[-R, R]`
  have hp_lim : ∀ t ∈ Icc (-R) R,
      Tendsto (fun L => ∑ k : Fin (q + 1), c L k * t ^ k.val) atTop (𝓝 (G t - (g_hol (t : ℂ)).re)) := by
    intro t ht
    have hsum_lim : Tendsto (fun L => ∑ j ∈ Finset.range (K L), (u_step j t - tay4 (u_step j) t))
        atTop (𝓝 (G t)) := (hG_sum t ht).tendsto_sum_nat.comp hK_top
    have hsub := hsum_lim.sub (hlim t ht)
    refine hsub.congr fun L => by ring
  -- Step 2: invert the Vandermonde matrix at `q + 1` distinct nodes in `[0, R] ⊆ [-R, R]`
  let nodes : Fin (q + 1) → ℝ := fun i => (i.val : ℝ) * (R / ((q + 1 : ℕ) : ℝ))
  have hnodes_in : ∀ i : Fin (q + 1), nodes i ∈ Icc (-R) R := fun i => by
    have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have hile : (i.val : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := Nat.cast_le.mpr i.isLt.le
    refine ⟨by
      dsimp [nodes]
      have hnn : 0 ≤ (i.val : ℝ) * (R / ((q + 1 : ℕ) : ℝ)) := by positivity
      linarith, ?_⟩
    dsimp [nodes]
    calc (i.val : ℝ) * (R / ((q + 1 : ℕ) : ℝ))
        ≤ ((q + 1 : ℕ) : ℝ) * (R / ((q + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hile (by positivity)
      _ = R := mul_div_cancel₀ R hqpos.ne'
  have hnodes_inj : Function.Injective nodes := fun i j hij => by
    have hstep : 0 < R / ((q + 1 : ℕ) : ℝ) := by positivity
    have hval : (i.val : ℝ) = (j.val : ℝ) := mul_right_cancel₀ hstep.ne' hij
    exact Fin.ext (Nat.cast_injective hval)
  set V := Matrix.vandermonde nodes
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun heq => (Finset.mem_Ioi.mp hj).ne' (hnodes_inj heq)
  have hVL : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
  have hc_vec : ∀ L (k : Fin (q + 1)),
      c L k = ∑ i : Fin (q + 1), V⁻¹ k i * (∑ m : Fin (q + 1), c L m * (nodes i) ^ m.val) := by
    intro L k
    have hmul : (V⁻¹ * V).mulVec (c L) = c L := by rw [hVL, Matrix.one_mulVec]
    have hk := congrFun hmul k
    rw [← Matrix.mulVec_mulVec] at hk
    simpa [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, mul_comm] using hk.symm
  let c_star : Fin (q + 1) → ℝ := fun k =>
    ∑ i : Fin (q + 1), V⁻¹ k i * (G (nodes i) - (g_hol (nodes i : ℂ)).re)
  have hc_lim : ∀ k : Fin (q + 1), Tendsto (fun L => c L k) atTop (𝓝 (c_star k)) := fun k => by
    have h1 : Tendsto (fun L => ∑ i : Fin (q + 1), V⁻¹ k i * (∑ m : Fin (q + 1), c L m * (nodes i) ^ m.val))
        atTop (𝓝 (c_star k)) :=
      tendsto_finsetSum Finset.univ fun i _ => (hp_lim (nodes i) (hnodes_in i)).const_mul (V⁻¹ k i)
    exact h1.congr fun L => (hc_vec L k).symm
  have hpoly_eq : ∀ t ∈ Icc (-R) R, G t - (g_hol (t : ℂ)).re = ∑ k : Fin (q + 1), c_star k * t ^ k.val := by
    intro t ht
    have h1 : Tendsto (fun L => ∑ k : Fin (q + 1), c L k * t ^ k.val) atTop
        (𝓝 (∑ k : Fin (q + 1), c_star k * t ^ k.val)) :=
      tendsto_finsetSum Finset.univ fun k _ => (hc_lim k).mul_const (t ^ k.val)
    exact tendsto_nhds_unique (hp_lim t ht) h1
  -- Step 3: match derivatives at `0` through order `q` to identify `c_star k = iteratedDeriv k G 0 / k!`
  have hpow_derR : ∀ (n m : ℕ), iteratedDeriv n (fun s : ℝ => s ^ m) 0 =
      if m = n then (Nat.factorial n : ℝ) else 0 := by
    intro n; induction n with
    | zero => intro m; cases m <;> simp
    | succ n ih =>
      intro m; rw [iteratedDeriv_succ']
      cases m with
      | zero => simp
      | succ m =>
        have hd : deriv (fun s : ℝ => s ^ (m + 1)) = fun s : ℝ => ((m + 1 : ℕ) : ℝ) * s ^ m :=
          funext fun s => by simp [(hasDerivAt_pow (m + 1) s).deriv]
        rw [hd, iteratedDeriv_const_mul_field, ih m]
        by_cases hmn : m = n
        · subst hmn; simp [Nat.factorial_succ]
        · simp [hmn]
  have hdiff_iter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k g_hol) (openBox R r₀) := fun k => by
    induction k with
    | zero => simpa using hg_diff
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv (isOpen_openBox R r₀)
  have hg_der0 : ∀ k ≤ q, iteratedDeriv k (fun s : ℝ => (g_hol (s : ℂ)).re) 0 = 0 := by
    have hind : ∀ k : ℕ, ∀ᶠ s : ℝ in 𝓝 0,
        ((iteratedDeriv k (fun r : ℝ => (g_hol (r : ℂ)).re) s : ℝ) : ℂ) = iteratedDeriv k g_hol (s : ℂ) := by
      intro k; induction k with
      | zero =>
        have hev : ∀ᶠ s : ℝ in 𝓝 0, |s| < R + r₀ :=
          continuous_abs.continuousAt.eventually (Iio_mem_nhds (by rw [abs_zero]; linarith))
        filter_upwards [hev] with s hs
        simp only [iteratedDeriv_zero]; exact Complex.ext rfl (by simp [hg_real s hs])
      | succ k ih =>
        have hopen_ev : ∀ᶠ s : ℝ in 𝓝 0, (s : ℂ) ∈ openBox R r₀ :=
          Complex.ofRealCLM.continuous.continuousAt.eventually
            ((isOpen_openBox R r₀).mem_nhds (zero_mem_openBox hR hr₀))
        filter_upwards [ih.eventually_nhds, hopen_ev] with s hs_ev hsΩ
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hdC := ((hdiff_iter k).differentiableAt ((isOpen_openBox R r₀).mem_nhds hsΩ)).hasDerivAt
        have hdR : HasDerivAt (fun r : ℝ => iteratedDeriv k g_hol (r : ℂ)) (deriv (iteratedDeriv k g_hol) (s : ℂ)) s := by
          rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
          have hcomp := hdC.comp_tendsto (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp))
          refine hcomp.congr' (Eventually.of_forall fun h => by simp)
            (Eventually.of_forall fun _ => rfl) |>.trans_isBigO ?_
          rw [Asymptotics.isBigO_iff]; exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
        have hdR' := hdR.congr_of_eventuallyEq hs_ev
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdR'
        have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdR'
        have hre_eq : (Complex.reCLM ∘ fun r : ℝ => ((iteratedDeriv k (fun u : ℝ => (g_hol (u : ℂ)).re) r : ℝ) : ℂ)) =
            iteratedDeriv k (fun u : ℝ => (g_hol (u : ℂ)).re) :=
          funext fun r => Complex.ofReal_re (iteratedDeriv k (fun u : ℝ => (g_hol (u : ℂ)).re) r)
        have him_eq : (Complex.imCLM ∘ fun r : ℝ => ((iteratedDeriv k (fun u : ℝ => (g_hol (u : ℂ)).re) r : ℝ) : ℂ)) =
            fun _ => (0 : ℝ) :=
          funext fun r => Complex.ofReal_im (iteratedDeriv k (fun u : ℝ => (g_hol (u : ℂ)).re) r)
        rw [hre_eq] at hre; rw [him_eq] at him
        exact Complex.ext (by simpa using hre.deriv) (by simpa using (him.unique (hasDerivAt_const s (0 : ℝ))).symm)
    intro k hk
    have h0 := (hind k).self_of_nhds
    have hds := iteratedDslope_zero_eq_iteratedDeriv (isOpen_openBox R r₀) (zero_mem_openBox hR hr₀) hg_diff k
    rw [hg_van k hk] at hds
    have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hiter0 : iteratedDeriv k g_hol 0 = 0 := by
      have := (div_eq_zero_iff.mp hds.symm).resolve_right hfac_ne; exact this
    simp only [Complex.ofReal_zero] at h0
    rw [hiter0] at h0
    exact Complex.ofReal_eq_zero.mp h0
  have hc_star_eq : ∀ k : Fin (q + 1), c_star k = iteratedDeriv k.val G 0 / (Nat.factorial k.val : ℝ) := by
    intro k
    have hev_eq : (fun s : ℝ => G s - (g_hol (s : ℂ)).re) =ᶠ[𝓝 0] (fun s : ℝ => ∑ m : Fin (q + 1), c_star m * s ^ m.val) :=
      Filter.eventually_of_mem (Icc_mem_nhds (by linarith : -R < 0) hR) fun s hs => hpoly_eq s hs
    have hder_eq := hev_eq.iteratedDeriv_eq k.val
    have hG_sm : ContDiffAt ℝ k.val G 0 := (hG_an 0 (mem_univ _)).contDiffAt.of_le le_top
    have hg_sm : ContDiffAt ℝ k.val (fun s : ℝ => (g_hol (s : ℂ)).re) 0 := by
      have hg_an : AnalyticAt ℂ g_hol 0 := hg_diff.analyticAt ((isOpen_openBox R r₀).mem_nhds (zero_mem_openBox hR hr₀))
      have hg_anR : AnalyticAt ℝ g_hol (Complex.ofRealCLM (0 : ℝ)) := by
        simpa using hg_an.restrictScalars
      have hr_an : AnalyticAt ℝ (fun s : ℝ => (g_hol (s : ℂ)).re) 0 :=
        (Complex.reCLM.analyticAt _).comp (hg_anR.comp (Complex.ofRealCLM.analyticAt 0))
      exact hr_an.contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_sub hG_sm hg_sm, hg_der0 k.val (Nat.le_of_lt_succ k.isLt), sub_zero] at hder_eq
    have hsum_der : iteratedDeriv k.val (fun s : ℝ => ∑ m : Fin (q + 1), c_star m * s ^ m.val) 0 =
        c_star k * (Nat.factorial k.val : ℝ) := by
      rw [iteratedDeriv_fun_sum (I := Finset.univ)
        (f := fun (m : Fin (q + 1)) (s : ℝ) => c_star m * s ^ m.val)
        (fun m _ => ((contDiff_const.mul (contDiff_id.pow m.val)).contDiffAt :
          ContDiffAt ℝ k.val (fun s : ℝ => c_star m * s ^ m.val) 0))]
      have hterm : ∀ m : Fin (q + 1), iteratedDeriv k.val (fun s : ℝ => c_star m * s ^ m.val) 0 =
          if m = k then c_star k * (Nat.factorial k.val : ℝ) else 0 := fun m => by
        rw [iteratedDeriv_const_mul_field, hpow_derR k.val m.val]
        by_cases hmk : m = k
        · subst hmk; simp
        · have hne : m.val ≠ k.val := fun h => hmk (Fin.ext h)
          simp [hmk, hne]
      simp_rw [hterm]
      simp
    rw [hsum_der] at hder_eq
    have hfac_ne : (Nat.factorial k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.val)
    rw [hder_eq, mul_div_cancel_right₀ _ hfac_ne]
  have hval_all : ∀ t ∈ Icc (-R) R, (g_hol (t : ℂ)).re = G t - tayQ G q t := fun t ht => by
    have hp := hpoly_eq t ht
    have hsum_eq : ∑ k : Fin (q + 1), c_star k * t ^ k.val = tayQ G q t := by
      unfold tayQ
      rw [← Fin.sum_univ_eq_sum_range (fun k => (iteratedDeriv k G 0 / (Nat.factorial k : ℝ)) * t ^ k) (q + 1)]
      exact Finset.sum_congr rfl fun k _ => by rw [hc_star_eq k]
    linarith
  -- Step 4: identity of derivatives on `[-R, R]` via analytic continuation from `(-R, R)` (and endpoints by continuity!)
  have hder_re_all : ∀ t ∈ Icc (-R) R, deriv (fun s : ℝ => (g_hol (s : ℂ)).re) t = (deriv g_hol (t : ℂ)).re := by
    intro t ht
    have ht_open : (t : ℂ) ∈ openBox R r₀ :=
      complexBox_subset_openBox (show r₀ / 2 < r₀ by linarith) (Icc_ofReal_subset_complexBox (by positivity : (0 : ℝ) ≤ r₀ / 2) ht)
    have hdC := (hg_diff.differentiableAt ((isOpen_openBox R r₀).mem_nhds ht_open)).hasDerivAt
    have hdR : HasDerivAt (fun s : ℝ => g_hol (s : ℂ)) (deriv g_hol (t : ℂ)) t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      have hcomp := hdC.comp_tendsto (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp))
      refine hcomp.congr' (Eventually.of_forall fun h => by simp)
        (Eventually.of_forall fun _ => rfl) |>.trans_isBigO ?_
      rw [Asymptotics.isBigO_iff]; exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdR).deriv
  have hder_Ioo : ∀ t ∈ Ioo (-R) R, (deriv g_hol (t : ℂ)).re = deriv (fun s => G s - tayQ G q s) t := by
    intro t ht
    rw [← hder_re_all t (Ioo_subset_Icc_self ht)]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hval_all)
  -- Extend from `Ioo (-R) R` to `Icc (-R) R` by continuity of both sides
  have hcont_lhs : ContinuousOn (fun t : ℝ => (deriv g_hol (t : ℂ)).re) (Icc (-R) R) := by
    have hdiff_d : DifferentiableOn ℂ (deriv g_hol) (openBox R r₀) := hg_diff.deriv (isOpen_openBox R r₀)
    have hc1 : ContinuousOn (fun t : ℝ => deriv g_hol (t : ℂ)) (Icc (-R) R) :=
      hdiff_d.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun t ht => complexBox_subset_openBox (show r₀ / 2 < r₀ by linarith)
          (Icc_ofReal_subset_complexBox (by positivity : (0 : ℝ) ≤ r₀ / 2) ht)
    exact Complex.continuous_re.comp_continuousOn hc1
  have hcont_rhs : ContinuousOn (fun t : ℝ => deriv (fun s => G s - tayQ G q s) t) (Icc (-R) R) := by
    have hsmG : ContDiff ℝ 2 G :=
      contDiff_iff_contDiffAt.mpr fun x => (hG_an x (mem_univ x)).contDiffAt.of_le le_top
    have hsmT : ContDiff ℝ 2 (fun s : ℝ => tayQ G q s) :=
      ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)
    exact ((hsmG.sub hsmT).continuous_deriv (by norm_num)).continuousOn
  intro t ht
  refine ⟨hval_all t ht, ?_⟩
  have hcl : t ∈ closure (Ioo (-R) R) := by rw [closure_Ioo (by linarith)]; exact ht
  have hseq : ∃ x : ℕ → ℝ, (∀ n, x n ∈ Ioo (-R) R) ∧ Tendsto x atTop (𝓝 t) := mem_closure_iff_seq_limit.mp hcl
  obtain ⟨x, hx_in, hx_lim⟩ := hseq
  have h1 : Tendsto (fun n => (deriv g_hol (x n : ℂ)).re) atTop (𝓝 (deriv g_hol (t : ℂ)).re) :=
    (hcont_lhs t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Eventually.of_forall fun n => Ioo_subset_Icc_self (hx_in n)))
  have h2 : Tendsto (fun n => deriv (fun s => G s - tayQ G q s) (x n)) atTop
      (𝓝 (deriv (fun s => G s - tayQ G q s) t)) :=
    (hcont_rhs t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Eventually.of_forall fun n => Ioo_subset_Icc_self (hx_in n)))
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hder_Ioo (x n) (hx_in n)).symm)

/-! ## 3. Full-Sequence Uniform Convergence `[U_o]_q → [G]_q` with First Derivative (`R22` L115) -/

/-- **Full-sequence shear convergence (`R22` L115):**
if `f n` is eventually holomorphic, real-valued, uniformly bounded by `M_bd` on a fixed strip
`openBox R r₀`, vanishes to order `q + 1` at `0` (`q ≥ 4`), and at every cutoff depth `L : ℕ`
differs on `Icc (-R) R` (in value and derivative) from a finite prefix `∑ j < K_n(L), [U_step n j]_q`
with `K_n(L) ∈ [K_min L, K_max L]` (`K_min L → ∞`) by at most `tailErr L → 0`, then on `Icc (-R) R`:
`(f n t).re → G t - tayQ G q t` and `(deriv (f n) t).re → deriv (G - tayQ G q) t` uniformly. -/
theorem exterior_shear_full_convergence {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {u_ext : ℕ → ℕ → ℂ → ℂ × ℂ} {u_canon : ℕ → ℂ → ℂ × ℂ}
    (hcanon_diff : ∀ j, Differentiable ℂ (u_canon j))
    (hcanon_real : ∀ j (t : ℝ),
      let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
      let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
      u_canon j (t : ℂ) =
        ofReal2 (matApp B_in (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)))
    (hunif : ∀ (j : ℕ) (R : ℝ), 0 < R →
      TendstoUniformlyOn (fun n => u_ext n j) (u_canon j) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (u_ext n j)) (deriv (u_canon j)) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (u_ext n j))) (deriv (deriv (u_canon j))) atTop (closedBall (0 : ℂ) R))
    (harm : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      (∀ j ≤ EA.armLen n, DifferentiableOn ℂ (u_ext n j) (ball (0 : ℂ) R) ∧ u_ext n j 0 = (0, 0) ∧
        (∀ x : ℝ, |x| < R → (u_ext n j x).1.im = 0 ∧ (u_ext n j x).2.im = 0)) ∧
      (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R,
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (u_ext n j w) =
            u_ext n (j + 1) w
        else
          u_ext n j w = centeredSectionLiftStep F (EA.S.ks n)
            (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1))) (u_ext n (j + 1) w)))
    {q : ℕ} (hq4 : 4 ≤ q) {R r₀ M_bd : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) (hM_bd : 0 ≤ M_bd)
    (hG_sum : ∀ t : ℝ, Summable (fun j : ℕ =>
      curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j t -
        tay4 (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) t))
    (hG_an : AnalyticOnNhd ℝ (curveShearSeries (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon) univ)
    {f : ℕ → ℂ → ℂ}
    (hf_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (openBox R r₀))
    (hf_real : ∀ᶠ n in atTop, ∀ x : ℝ, |x| < R + r₀ → (f n x).im = 0)
    (hf_van : ∀ᶠ n in atTop, ∀ k ≤ q, iteratedDslope (f n) k 0 = 0)
    (hf_bd : ∀ᶠ n in atTop, ∀ w ∈ openBox R r₀, ‖f n w‖ ≤ M_bd)
    {K_min K_max : ℕ → ℕ} {tailErr : ℕ → ℝ}
    (hK_top : Tendsto K_min atTop atTop)
    (htail_zero : Tendsto tailErr atTop (𝓝 0))
    (happrox : ∀ L : ℕ, ∃ (r_L : ℝ) (U_step : ℕ → ℕ → ℂ → ℂ) (U_lim : ℕ → ℂ → ℂ) (K_n : ℕ → ℕ),
      0 < r_L ∧
      (∀ j < K_max L, DifferentiableOn ℂ (U_lim j) (openBox R r_L) ∧
        (∀ t ∈ Icc (-R) R,
          U_lim j (t : ℂ) = (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j t : ℂ))) ∧
      (∀ᶠ n in atTop, ∀ j < K_max L, DifferentiableOn ℂ (U_step n j) (openBox R r_L) ∧
        (∀ x : ℝ, |x| < R + r_L → (U_step n j x).im = 0)) ∧
      (∀ j < K_max L,
        TendstoUniformlyOn (fun n => U_step n j) (U_lim j) atTop (complexBox R (r_L / 2))) ∧
      (∀ᶠ n in atTop, K_min L ≤ K_n n ∧ K_n n ≤ K_max L ∧
        ∀ t ∈ Icc (-R) R,
          ‖f n (t : ℂ) - ∑ j ∈ Finset.range (K_n n), taylorRemZero (U_step n j) q (t : ℂ)‖ ≤ tailErr L)) :
    let G := curveShearSeries (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon
    TendstoUniformlyOn (fun n (t : ℝ) => (f n (t : ℂ)).re) (fun t => G t - tayQ G q t) atTop (Icc (-R) R) ∧
    TendstoUniformlyOn (fun n (t : ℝ) => (deriv (f n) (t : ℂ)).re)
      (fun t => deriv (fun s => G s - tayQ G q s) t) atTop (Icc (-R) R) := by
  intro G
  let _ := hC; let _ := hcanon_diff; let _ := hcanon_real; let _ := hunif; let _ := harm; let _ := hq4
  -- Core subsequential identification: ANY subsequence `ψ` has a further subsequence `ψ ∘ φ`
  -- where `(f (ψ (φ n)) t).re → G t - tayQ G q t` and `(deriv (f (ψ (φ n))) t).re → deriv (G - tayQ G q) t`
  -- uniformly on `Icc (-R) R`.
  have hsubseq_id : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoUniformlyOn (fun n (t : ℝ) => (f (ψ (φ n)) (t : ℂ)).re) (fun t => G t - tayQ G q t) atTop (Icc (-R) R) ∧
        TendstoUniformlyOn (fun n (t : ℝ) => (deriv (f (ψ (φ n))) (t : ℂ)).re)
          (fun t => deriv (fun s => G s - tayQ G q s) t) atTop (Icc (-R) R) := by
    intro ψ hψ
    obtain ⟨φ, g_lim, hφ, hg_diff, hg_unif, hg_der⟩ :=
      holo_scalar_openBox_subseq_limit hR hr₀ hM_bd
        (hψ.tendsto_atTop.eventually hf_diff) (hψ.tendsto_atTop.eventually hf_bd)
    set σ : ℕ → ℕ := ψ ∘ φ
    have hσ : StrictMono σ := hψ.comp hφ
    have hg_real : ∀ x : ℝ, |x| < R + r₀ / 2 → (g_lim x).im = 0 := fun x hx => by
      have hx_in : (x : ℂ) ∈ complexBox R (r₀ / 2) := ⟨by simpa using hx.le, by simp; positivity⟩
      have htend : Tendsto (fun n => (f (σ n) (x : ℂ)).im) atTop (𝓝 (g_lim (x : ℂ)).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp (hg_unif.tendsto_at hx_in)
      have h0 : ∀ᶠ n in atTop, (f (σ n) (x : ℂ)).im = 0 :=
        (hσ.tendsto_atTop.eventually hf_real).mono fun n hn => hn x (by linarith)
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm))
    have hg_van : ∀ k ≤ q, iteratedDslope g_lim k 0 = 0 := by
      intro k hk
      have hball_sub : closedBall (0 : ℂ) (r₀ / 4) ⊆ complexBox R (r₀ / 2) := fun w hw => by
        have hle : ‖w‖ ≤ r₀ / 4 := by simpa [mem_closedBall, dist_zero_right] using hw
        exact ⟨(Complex.abs_re_le_norm w).trans (by linarith), (Complex.abs_im_le_norm w).trans (by linarith)⟩
      have hball_open : closedBall (0 : ℂ) (r₀ / 4) ⊆ openBox R (r₀ / 2) := fun w hw => by
        have hle : ‖w‖ ≤ r₀ / 4 := by simpa [mem_closedBall, dist_zero_right] using hw
        exact ⟨lt_of_le_of_lt (Complex.abs_re_le_norm w) (by linarith),
          lt_of_le_of_lt (Complex.abs_im_le_norm w) (by linarith)⟩
      have hnorm0 : ‖iteratedDslope g_lim k 0‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        have hpos : 0 < (2 / (r₀ / 4)) ^ k := by positivity
        have hev := ((Metric.tendstoUniformlyOn_iff.mp hg_unif) (ε / (2 / (r₀ / 4)) ^ k) (by positivity)).and
          ((hσ.tendsto_atTop.eventually hf_diff).and (hσ.tendsto_atTop.eventually hf_van))
        obtain ⟨n, hn, hd, hv⟩ := hev.exists
        have hd_sub : DifferentiableOn ℂ (fun w => g_lim w - f (σ n) w) (openBox R (r₀ / 2)) :=
          hg_diff.sub (hd.mono fun _ hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
        have hM : ∀ w ∈ closedBall (0 : ℂ) (r₀ / 4), ‖g_lim w - f (σ n) w‖ ≤ ε / (2 / (r₀ / 4)) ^ k := fun w hw => by
          have h := hn w (hball_sub hw); rw [dist_eq_norm] at h; exact h.le
        have hbd := norm_iteratedDslope_le_of_closedBall (isOpen_openBox R (r₀ / 2)) (by positivity) hball_open
          hd_sub hM k 0 (mem_closedBall_self (by positivity))
        have hlin_sub : iteratedDslope (fun w => g_lim w - f (σ n) w) k 0 =
            iteratedDslope g_lim k 0 - iteratedDslope (f (σ n)) k 0 :=
          iteratedDslope_sub (isOpen_openBox R (r₀ / 2)) (zero_mem_openBox hR (half_pos hr₀))
            hg_diff (hd.mono fun _ hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩) k 0
        rw [hlin_sub, hv k hk, sub_zero] at hbd
        calc ‖iteratedDslope g_lim k 0‖ ≤ (2 / (r₀ / 4)) ^ k * (ε / (2 / (r₀ / 4)) ^ k) := hbd
          _ = ε := mul_div_cancel₀ ε hpos.ne'
      exact norm_eq_zero.mp hnorm0
    -- For each `L : ℕ`, pigeonhole `K_n (σ m) ∈ [K_min L, K_max L]` to get a constant `K_L` with
    -- `‖g_lim t - ∑ j < K_L, taylorRemZero (U_lim L j) q t‖ ≤ tailErr L` on `[-R, R]`.
    have hKL_ex : ∀ L : ℕ, ∃ (K_L : ℕ) (c_L : Fin (q + 1) → ℝ), K_min L ≤ K_L ∧
        ∀ t ∈ Icc (-R) R,
          |((∑ j ∈ Finset.range K_L,
            (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j t -
              tay4 (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) t)) -
            ∑ k : Fin (q + 1), c_L k * t ^ k.val) - (g_lim (t : ℂ)).re| ≤ tailErr L := by
      intro L
      obtain ⟨r_L, U_step, U_lim, K_n, hrL, hUlim, hUstep, hUunif, hKn_ev⟩ := happrox L
      have hev_L := (hσ.tendsto_atTop.eventually hKn_ev).and (hσ.tendsto_atTop.eventually hUstep)
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_L
      -- Pigeonhole: `m ↦ K_n (σ (m + M₀))` maps `ℕ` into finite `Finset.Icc (K_min L) (K_max L)`
      have hfin_set : (Finset.Icc (K_min L) (K_max L) : Set ℕ).Finite := Finset.finite_toSet _
      have hmaps : ∀ m : ℕ, K_n (σ (m + M₀)) ∈ (Finset.Icc (K_min L) (K_max L) : Set ℕ) := fun m =>
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(hM₀ (m + M₀) (Nat.le_add_left _ _)).1.1,
          (hM₀ (m + M₀) (Nat.le_add_left _ _)).1.2.1⟩)
      obtain ⟨K_L, hKL_inf⟩ :=
        Finite.exists_infinite_fiber (fun m : ℕ => (⟨K_n (σ (m + M₀)), hmaps m⟩ : ↥(Finset.Icc (K_min L) (K_max L) : Set ℕ)))
      have hKL_ge : K_min L ≤ K_L.val := (Finset.mem_Icc.mp (Finset.mem_coe.mp K_L.2)).1
      have hKL_le : K_L.val ≤ K_max L := (Finset.mem_Icc.mp (Finset.mem_coe.mp K_L.2)).2
      have hinf_m : { m : ℕ | K_n (σ (m + M₀)) = K_L.val }.Infinite :=
        (Set.infinite_coe_iff.mp hKL_inf).mono fun m hm => by
          have hhm : (⟨K_n (σ (m + M₀)), hmaps m⟩ : ↥(Finset.Icc (K_min L) (K_max L) : Set ℕ)) = K_L := hm
          exact congrArg Subtype.val hhm
      -- Extract strictly increasing subsequence `τ` along which `K_n (σ (τ r + M₀)) = K_L.val`
      have hex_gt : ∀ a : ℕ, ∃ b > a, K_n (σ (b + M₀)) = K_L.val := fun a => by
        obtain ⟨b, hb1, hb2⟩ := hinf_m.exists_gt a; exact ⟨b, hb2, hb1⟩
      let τ : ℕ → ℕ := Nat.rec (hex_gt 0).choose fun _ prev => (hex_gt prev).choose
      have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun r => (hex_gt (τ r)).choose_spec.1
      have hτ_eq : ∀ r, K_n (σ (τ r + M₀)) = K_L.val := fun r => by
        cases r with
        | zero => exact (hex_gt 0).choose_spec.2
        | succ r => exact (hex_gt (τ r)).choose_spec.2
      -- Define `c_L` so `∑ j < K_L, (U_lim j - T_4 U_lim j) - ∑ c_L k t^k = ∑ j < K_L, taylorRemZero (U_lim j) q`
      let c_L : Fin (q + 1) → ℝ := fun k =>
        ∑ j ∈ Finset.range K_L.val,
          ((iteratedDslope (U_lim j) k.val 0).re -
            if k.val < 5 then
              iteratedDeriv k.val (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) 0 /
                (Nat.factorial k.val : ℝ)
            else 0)
      refine ⟨K_L.val, c_L, hKL_ge, fun t ht => ?_⟩
      -- Show `‖g_lim t - ∑ j < K_L, taylorRemZero (U_lim j) q t‖ ≤ tailErr L` by taking `r → ∞`
      have hsub_u : ∀ j < K_L.val,
          Tendsto (fun r => taylorRemZero (U_step (σ (τ r + M₀)) j) q (t : ℂ)) atTop
            (𝓝 (taylorRemZero (U_lim j) q (t : ℂ))) := fun j hj => by
        have hrem := (tendstoUniformlyOn_taylorRemZero_of_openBox hR hrL (hUlim j (lt_of_lt_of_le hj hKL_le)).1
          (hUstep.mono fun _ h => (h j (lt_of_lt_of_le hj hKL_le)).1)
          (hUunif j (lt_of_lt_of_le hj hKL_le)) q).1
        have ht_box : (t : ℂ) ∈ complexBox R (r_L / 2) := Icc_ofReal_subset_complexBox (by positivity) ht
        have hidx_top : Tendsto (fun r => σ (τ r + M₀)) atTop atTop :=
          hσ.tendsto_atTop.comp ((tendsto_add_atTop_nat M₀).comp hτ_mono.tendsto_atTop)
        exact (hrem.tendsto_at ht_box).comp hidx_top
      have hsum_t : Tendsto (fun r => ∑ j ∈ Finset.range K_L.val, taylorRemZero (U_step (σ (τ r + M₀)) j) q (t : ℂ))
          atTop (𝓝 (∑ j ∈ Finset.range K_L.val, taylorRemZero (U_lim j) q (t : ℂ))) :=
        tendsto_finsetSum (Finset.range K_L.val) fun j hj => hsub_u j (Finset.mem_range.mp hj)
      have hf_t : Tendsto (fun r => f (σ (τ r + M₀)) (t : ℂ)) atTop (𝓝 (g_lim (t : ℂ))) :=
        (hg_unif.tendsto_at (Icc_ofReal_subset_complexBox (by positivity) ht)).comp
          ((tendsto_add_atTop_nat M₀).comp hτ_mono.tendsto_atTop)
      have hdist_le : ‖g_lim (t : ℂ) - ∑ j ∈ Finset.range K_L.val, taylorRemZero (U_lim j) q (t : ℂ)‖ ≤ tailErr L :=
        le_of_tendsto' (hf_t.sub hsum_t).norm fun r => by
          rw [← hτ_eq r]
          exact (hM₀ (τ r + M₀) (Nat.le_add_left _ _)).1.2.2 t ht
      -- Match real part of `∑ j < K_L, taylorRemZero (U_lim j) q (t : ℂ)` with `∑ (u - tay4 u) - ∑ c_L k t^k`
      have hre_id : (∑ j ∈ Finset.range K_L.val, taylorRemZero (U_lim j) q (t : ℂ)).re =
          (∑ j ∈ Finset.range K_L.val,
            (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j t -
              tay4 (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) t)) -
          ∑ k : Fin (q + 1), c_L k * t ^ k.val := by
        rw [Complex.re_sum]
        have hj_id : ∀ j ∈ Finset.range K_L.val,
            (taylorRemZero (U_lim j) q (t : ℂ)).re =
              (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j t -
                tay4 (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) t) -
              ∑ k : Fin (q + 1),
                ((iteratedDslope (U_lim j) k.val 0).re -
                  if k.val < 5 then
                    iteratedDeriv k.val (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) 0 /
                      (Nat.factorial k.val : ℝ)
                  else 0) * t ^ k.val := by
          intro j hj
          have hj_lt : j < K_max L := lt_of_lt_of_le (Finset.mem_range.mp hj) hKL_le
          unfold taylorRemZero taylorPolyZero
          rw [Complex.sub_re, (hUlim j hj_lt).2 t ht, Complex.ofReal_re, Complex.re_sum]
          have hterm_re : ∀ k ∈ Finset.range (q + 1),
              (iteratedDslope (U_lim j) k 0 * (t : ℂ) ^ k).re = (iteratedDslope (U_lim j) k 0).re * t ^ k := fun k _ => by
            rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [Finset.sum_congr rfl hterm_re]
          rw [← Fin.sum_univ_eq_sum_range (fun k => (iteratedDslope (U_lim j) k 0).re * t ^ k) (q + 1)]
          have htay4_eq : tay4 (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) t =
              ∑ k : Fin (q + 1),
                (if k.val < 5 then
                  iteratedDeriv k.val (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) 0 /
                    (Nat.factorial k.val : ℝ)
                else 0) * t ^ k.val := by
            unfold tay4
            rw [Fin.sum_univ_eq_sum_range (fun k =>
              (if k < 5 then
                iteratedDeriv k (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) 0 /
                  (Nat.factorial k : ℝ)
              else 0) * t ^ k) (q + 1)]
            simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [htay4_eq]
          simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
        rw [Finset.sum_congr rfl hj_id, Finset.sum_sub_distrib]
        congr 1
        dsimp only [c_L]
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [← hre_id, abs_sub_comm]
      have hre_le : |(g_lim (t : ℂ)).re - (∑ j ∈ Finset.range K_L.val, taylorRemZero (U_lim j) q (t : ℂ)).re| ≤
          ‖g_lim (t : ℂ) - ∑ j ∈ Finset.range K_L.val, taylorRemZero (U_lim j) q (t : ℂ)‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      exact hre_le.trans hdist_le
    let K_seq : ℕ → ℕ := fun L => (hKL_ex L).choose
    let c_seq : ℕ → Fin (q + 1) → ℝ := fun L => (hKL_ex L).choose_spec.choose
    have hK_ge : ∀ L, K_min L ≤ K_seq L := fun L => (hKL_ex L).choose_spec.choose_spec.1
    have hK_bd : ∀ L, ∀ t ∈ Icc (-R) R, _ := fun L => (hKL_ex L).choose_spec.choose_spec.2
    have hident := real_taylorRem_eq_of_subseq_sum hR (half_pos hr₀) hG_an
      (fun t _ => (hG_sum t).hasSum) hg_diff hg_real hg_van
      (tendsto_atTop_mono hK_ge hK_top)
      (fun t ht => by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp htail_zero ε hε
        refine ⟨L₀, fun L hL => ?_⟩
        rw [Real.dist_eq]
        have htL := hL₀ L hL; rw [Real.dist_eq, sub_zero] at htL
        exact (hK_bd L t ht).trans_lt ((le_abs_self _).trans_lt htL))
    refine ⟨φ, hφ, ?_, ?_⟩
    · rw [Metric.tendstoUniformlyOn_iff] at hg_unif ⊢
      intro ε hε
      exact (hg_unif ε hε).mono fun n hn t ht => by
        rw [← (hident t ht).1, Real.dist_eq, ← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hn (t : ℂ) (Icc_ofReal_subset_complexBox (by positivity) ht))
    · rw [Metric.tendstoUniformlyOn_iff] at hg_der ⊢
      intro ε hε
      exact (hg_der ε hε).mono fun n hn t ht => by
        rw [← (hident t ht).2, Real.dist_eq, ← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hn (t : ℂ) (Icc_ofReal_subset_complexBox (by positivity) ht))
  -- Upgrade subsequential uniform convergence to full-sequence uniform convergence
  have hfull_of_subseq : ∀ (F_seq : ℕ → ℝ → ℝ) (F_lim : ℝ → ℝ),
      (∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoUniformlyOn (fun n => F_seq (ψ (φ n))) F_lim atTop (Icc (-R) R)) →
      TendstoUniformlyOn F_seq F_lim atTop (Icc (-R) R) := by
    intro F_seq F_lim hsub
    by_contra hnot
    rw [Metric.tendstoUniformlyOn_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hex_bad : ∀ N : ℕ, ∃ n ≥ N, ∃ t ∈ Icc (-R) R, ε ≤ dist (F_lim t) (F_seq n t) := fun N => by
      obtain ⟨n, hn, t, ht, hdist⟩ := Filter.frequently_atTop.mp hbad N
      exact ⟨n, hn, t, ht, hdist⟩
    let ψ : ℕ → ℕ := Nat.rec (hex_bad 0).choose fun _ prev => (hex_bad (prev + 1)).choose
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m => by
      have h1 : ψ m + 1 ≤ ψ (m + 1) := (hex_bad (ψ m + 1)).choose_spec.1
      omega
    have hψ_bad : ∀ m, ∃ t ∈ Icc (-R) R, ε ≤ dist (F_lim t) (F_seq (ψ m) t) := fun m => by
      cases m with
      | zero => exact (hex_bad 0).choose_spec.2
      | succ m => exact (hex_bad (ψ m + 1)).choose_spec.2
    obtain ⟨φ, _, hconv⟩ := hsub ψ hψ_mono
    obtain ⟨m, hm⟩ := ((Metric.tendstoUniformlyOn_iff.mp hconv) ε hε).exists
    obtain ⟨t, ht, hge⟩ := hψ_bad (φ m)
    exact absurd (hm t ht) (not_lt_of_ge hge)
  exact ⟨hfull_of_subseq _ _ fun ψ hψ => let ⟨φ, hφ, h1, _⟩ := hsubseq_id ψ hψ; ⟨φ, hφ, h1⟩,
    hfull_of_subseq _ _ fun ψ hψ => let ⟨φ, hφ, _, h2⟩ := hsubseq_id ψ hψ; ⟨φ, hφ, h2⟩⟩

end

end SmallParameterStandardMap.R22.Step3
