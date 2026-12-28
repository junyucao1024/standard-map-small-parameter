module

public import SmallParameterStandardMap.Convergence.R22.Step3a1_DeepBlockShear
public import SmallParameterStandardMap.Convergence.R22.Step2b2b2b2_ExteriorConvergence
public import SmallParameterStandardMap.Excursions.AnalyticDiskTools

@[expose] public section

/-!
# R22 Step 3a2a1: Complex Strip `openBox`, Holomorphic `eucCompC`, and Cauchy `fderiv` (`R22` L111)
-/

namespace SmallParameterStandardMap.R22.Step3

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Open Complex Strip `openBox` & Holomorphic `eucCompC` Convergence -/

/-- Open complex strip `{ w : ℂ | |w.re| < R + r ∧ |w.im| < r }` around `[-R, R]`. -/
def openBox (R r : ℝ) : Set ℂ :=
  { w : ℂ | |w.re| < R + r ∧ |w.im| < r }

lemma isOpen_openBox (R r : ℝ) : IsOpen (openBox R r) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

lemma zero_mem_openBox {R r : ℝ} (hR : 0 < R) (hr : 0 < r) : (0 : ℂ) ∈ openBox R r := by
  simp only [openBox, mem_ofPred_eq, Complex.zero_re, Complex.zero_im, abs_zero]
  exact ⟨by linarith, hr⟩

lemma complexBox_subset_openBox {R r₁ r₂ : ℝ} (h : r₁ < r₂) :
    complexBox R r₁ ⊆ openBox R r₂ := fun _ hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩

lemma openBox_subset_complexBox {R r : ℝ} : openBox R r ⊆ complexBox R r :=
  fun _ hw => ⟨hw.1.le, hw.2.le⟩

lemma openBox_subset_ball {R r : ℝ} (hr : r ≤ 1 / 2) : openBox R r ⊆ ball (0 : ℂ) (R + 1) := by
  intro w hw
  rw [mem_ball, dist_zero_right]
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ < (R + r) + r := add_lt_add hw.1 hw.2
    _ ≤ R + 1 := by linarith

lemma closedBall_subset_openBox_of_mem {R r₁ r₂ : ℝ} (h : r₁ < r₂) {z : ℂ}
    (hz : z ∈ complexBox R r₁) : closedBall z ((r₂ - r₁) / 2) ⊆ openBox R r₂ := by
  intro w hw
  have hnorm : ‖w - z‖ ≤ (r₂ - r₁) / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hre : |w.re - z.re| ≤ (r₂ - r₁) / 2 :=
    (Complex.abs_re_le_norm (w - z)).trans hnorm
  have him : |w.im - z.im| ≤ (r₂ - r₁) / 2 :=
    (Complex.abs_im_le_norm (w - z)).trans hnorm
  have h1 : |w.re| ≤ |z.re| + |w.re - z.re| := by
    have := abs_add_le z.re (w.re - z.re); simpa [add_sub_cancel] using this
  have h2 : |w.im| ≤ |z.im| + |w.im - z.im| := by
    have := abs_add_le z.im (w.im - z.im); simpa [add_sub_cancel] using this
  exact ⟨by linarith [hz.1, hre, h1], by linarith [hz.2, him, h2]⟩

lemma Icc_ofReal_subset_complexBox {R r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc (-R) R) :
    (t : ℂ) ∈ complexBox R r := by
  refine ⟨?_, by simp [hr]⟩
  rw [Complex.ofReal_re, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Uniform derivative convergence on `complexBox R r₁` from uniform convergence of holomorphic
functions on `openBox R r₂` (`0 < r₁ < r₂`). -/
lemma tendstoUniformlyOn_deriv_of_openBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℕ → ℂ → E} {f_lim : ℂ → E} {R r₁ r₂ : ℝ} (hr : r₁ < r₂)
    (hdiff_lim : DifferentiableOn ℂ f_lim (openBox R r₂))
    (hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (openBox R r₂))
    (hunif : TendstoUniformlyOn f f_lim atTop (complexBox R ((r₁ + r₂) / 2))) :
    TendstoUniformlyOn (fun n => deriv (f n)) (deriv f_lim) atTop (complexBox R r₁) := by
  let ρ := (r₂ - r₁) / 4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif (ε * ρ / 2) (by positivity), hdiff] with n hn hd z hz
  have hball_sub : closedBall z ρ ⊆ complexBox R ((r₁ + r₂) / 2) := fun w hw => by
    have hnorm : ‖w - z‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hre : |w.re - z.re| ≤ (r₂ - r₁) / 4 := (Complex.abs_re_le_norm (w - z)).trans hnorm
    have him : |w.im - z.im| ≤ (r₂ - r₁) / 4 := (Complex.abs_im_le_norm (w - z)).trans hnorm
    have h1 : |w.re| ≤ |z.re| + |w.re - z.re| := by
      have := abs_add_le z.re (w.re - z.re); simpa [add_sub_cancel] using this
    have h2 : |w.im| ≤ |z.im| + |w.im - z.im| := by
      have := abs_add_le z.im (w.im - z.im); simpa [add_sub_cancel] using this
    exact ⟨by linarith [hz.1, hre, h1, hr], by linarith [hz.2, him, h2, hr]⟩
  have hball_open : closedBall z ρ ⊆ openBox R r₂ :=
    hball_sub.trans (complexBox_subset_openBox (by linarith))
  have hsub_diff : DifferentiableOn ℂ (fun w => f_lim w - f n w) (openBox R r₂) :=
    hdiff_lim.sub hd
  have hder_eq : deriv (fun w => f_lim w - f n w) z = deriv f_lim z - deriv (f n) z := by
    have hmem : z ∈ openBox R r₂ := complexBox_subset_openBox hr hz
    exact deriv_sub (hdiff_lim.differentiableAt ((isOpen_openBox R r₂).mem_nhds hmem))
      (hd.differentiableAt ((isOpen_openBox R r₂).mem_nhds hmem))
  have hM : ∀ w ∈ sphere z ρ, ‖f_lim w - f n w‖ ≤ ε * ρ / 2 := fun w hw => by
    have h := hn w (hball_sub (sphere_subset_closedBall hw))
    rw [dist_eq_norm] at h; exact h.le
  have hbd : ‖deriv (fun w => f_lim w - f n w) z‖ ≤ (ε * ρ / 2) / ρ := by
    rw [← Complex.cderiv_eq_deriv (isOpen_openBox R r₂) hsub_diff hρ hball_open]
    exact Complex.norm_cderiv_le hρ hM
  rw [dist_eq_norm, ← hder_eq]
  calc ‖deriv (fun w => f_lim w - f n w) z‖ ≤ (ε * ρ / 2) / ρ := hbd
    _ = ε / 2 := by field_simp [hρ.ne']
    _ < ε := half_lt_self hε

/-- **Holomorphic `eucCompC` on a complex strip around `[-R, R]` (`R22` L111):**
if `V_n → V_lim` uniformly on `closedBall 0 (R + 1)` with `V_lim` holomorphic on `ball 0 (R + 1)`,
real-valued and nonzero on `[-R, R]`, then on a strip `openBox R r_box` (`0 < r_box ≤ 1 / 2`):
`eucCompC (V_n w)` and `eucCompC (V_lim w)` are holomorphic, bounded by a constant `C_D`,
real-valued on `(-R - r_box, R + r_box)`, satisfy `det2C (eucCompC _) _ = 1`, and converge
uniformly on `complexBox R (r_box / 2)` (with `deriv` converging on `complexBox R (r_box / 4)`). -/
theorem eucCompC_box_convergence {V : ℕ → ℂ → ℂ × ℂ} {V_lim : ℂ → ℂ × ℂ} {R : ℝ} (hR : 0 < R)
    (hdiff_lim : DifferentiableOn ℂ V_lim (ball (0 : ℂ) (R + 1)))
    (hreal_lim : ∀ t : ℝ, t ∈ Icc (-R) R → (V_lim t).1.im = 0 ∧ (V_lim t).2.im = 0)
    (hnonz_lim : ∀ t : ℝ, t ∈ Icc (-R) R → V_lim t ≠ (0, 0))
    (hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (V n) (ball (0 : ℂ) (R + 1)))
    (hreal : ∀ᶠ n in atTop, ∀ x : ℝ, |x| < R + 1 → (V n x).1.im = 0 ∧ (V n x).2.im = 0)
    (hunif : TendstoUniformlyOn V V_lim atTop (closedBall (0 : ℂ) (R + 1))) :
    ∃ r_box C_D : ℝ, 0 < r_box ∧ r_box ≤ 1 / 2 ∧ 0 < C_D ∧
      DifferentiableOn ℂ (fun w => eucCompC (V_lim w)) (openBox R r_box) ∧
      (∀ w ∈ openBox R r_box, (V_lim w).1 ^ 2 + (V_lim w).2 ^ 2 ≠ 0 ∧
        det2C (eucCompC (V_lim w)) (V_lim w) = 1 ∧ norm2C (eucCompC (V_lim w)) ≤ C_D) ∧
      (∀ᶠ n in atTop,
        DifferentiableOn ℂ (fun w => eucCompC (V n w)) (openBox R r_box) ∧
        (∀ x : ℝ, |x| < R + r_box →
          (eucCompC (V n x)).1.im = 0 ∧ (eucCompC (V n x)).2.im = 0) ∧
        (∀ w ∈ openBox R r_box, (V n w).1 ^ 2 + (V n w).2 ^ 2 ≠ 0 ∧
          det2C (eucCompC (V n w)) (V n w) = 1 ∧ norm2C (eucCompC (V n w)) ≤ C_D)) ∧
      TendstoUniformlyOn (fun n w => eucCompC (V n w)) (fun w => eucCompC (V_lim w))
        atTop (complexBox R (r_box / 2)) ∧
      TendstoUniformlyOn (fun n => deriv (fun w => eucCompC (V n w)))
        (deriv (fun w => eucCompC (V_lim w))) atTop (complexBox R (r_box / 4)) := by
  let den : (ℂ → ℂ × ℂ) → ℂ → ℂ := fun f w => (f w).1 ^ 2 + (f w).2 ^ 2
  have hcont_lim : ContinuousOn V_lim (closedBall (0 : ℂ) (R + 1 / 2)) :=
    (hdiff_lim.mono (closedBall_subset_ball (by linarith))).continuousOn
  have hden_cont : ContinuousOn (fun w => ‖den V_lim w‖) (closedBall (0 : ℂ) (R + 1 / 2)) :=
    continuous_norm.comp_continuousOn
      (((continuous_fst.comp_continuousOn hcont_lim).pow 2).add
        ((continuous_snd.comp_continuousOn hcont_lim).pow 2))
  have hIcc_compact : IsCompact (Complex.ofReal '' Icc (-R) R) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hIcc_sub : Complex.ofReal '' Icc (-R) R ⊆ closedBall (0 : ℂ) (R + 1 / 2) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_le.mpr ht]
  have hIcc_ne : (Complex.ofReal '' Icc (-R) R).Nonempty := ⟨0, 0, ⟨by linarith, by linarith⟩, by simp⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hIcc_compact.exists_isMinOn hIcc_ne (hden_cont.mono hIcc_sub)
  obtain ⟨t₀, ht₀, rfl⟩ := hw₀_mem
  have hm_pos : 0 < ‖den V_lim (t₀ : ℂ)‖ := by
    have hr := hreal_lim t₀ ht₀
    set a := (V_lim (t₀ : ℂ)).1.re; set b := (V_lim (t₀ : ℂ)).2.re
    have hv1 : (V_lim (t₀ : ℂ)).1 = (a : ℂ) := Complex.ext rfl hr.1
    have hv2 : (V_lim (t₀ : ℂ)).2 = (b : ℂ) := Complex.ext rfl hr.2
    have hd_eq : den V_lim (t₀ : ℂ) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
      dsimp [den]; rw [hv1, hv2]; push_cast; ring
    rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_contra hle; push Not at hle
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hnonz_lim t₀ ht₀ (Prod.ext (by rw [hv1, ha]; simp) (by rw [hv2, hb]; simp))
  set m := ‖den V_lim (t₀ : ℂ)‖
  have huc : UniformContinuousOn (fun w => ‖den V_lim w‖) (closedBall (0 : ℂ) (R + 1 / 2)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hden_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (m / 3) (by positivity)
  let r_box : ℝ := min (1 / 4) (δ / 3)
  have hr_pos : 0 < r_box := lt_min (by norm_num) (by positivity)
  have hr_le4 : r_box ≤ 1 / 4 := min_le_left _ _
  have hr_le2 : r_box ≤ 1 / 2 := hr_le4.trans (by norm_num)
  have hbox_sub : complexBox R r_box ⊆ closedBall (0 : ℂ) (R + 1 / 2) := fun w hw => by
    rw [mem_closedBall, dist_zero_right]
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ (R + r_box) + r_box := add_le_add hw.1 hw.2
      _ ≤ R + 1 / 2 := by linarith
  have hlim_den_lb : ∀ w ∈ complexBox R r_box, (2 * m / 3) ≤ ‖den V_lim w‖ := by
    intro w hw
    let t_cl : ℝ := max (-R) (min R w.re)
    have ht_cl : t_cl ∈ Icc (-R) R := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hre_dist : |w.re - t_cl| ≤ r_box := by
      have h1 := abs_le.mp hw.1
      dsimp only [t_cl]
      by_cases hhi : R ≤ w.re
      · rw [min_eq_left hhi, max_eq_right (by linarith : -R ≤ R), abs_of_nonneg (by linarith)]; linarith
      · push Not at hhi; rw [min_eq_right hhi.le]
        by_cases hlo : w.re ≤ -R
        · rw [max_eq_left hlo, abs_of_nonpos (by linarith)]; linarith
        · push Not at hlo; rw [max_eq_right hlo.le, sub_self, abs_zero]; exact hr_pos.le
    have hdist_w : dist w (t_cl : ℂ) < δ := by
      rw [dist_eq_norm]
      calc ‖w - (t_cl : ℂ)‖ ≤ |(w - (t_cl : ℂ)).re| + |(w - (t_cl : ℂ)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |w.re - t_cl| + |w.im| := by simp
        _ ≤ r_box + r_box := add_le_add hre_dist hw.2
        _ < δ := by linarith [min_le_right (1 / 4 : ℝ) (δ / 3)]
    have hmin_cl : m ≤ ‖den V_lim (t_cl : ℂ)‖ := hw₀_min ⟨t_cl, ht_cl, rfl⟩
    have hnd := hδ w (hbox_sub hw) (t_cl : ℂ) (hIcc_sub ⟨t_cl, ht_cl, rfl⟩) hdist_w
    rw [Real.dist_eq] at hnd; linarith [(abs_sub_le_iff.mp hnd.le).2]
  obtain ⟨B_V, hBV⟩ := (isCompact_closedBall (0 : ℂ) (R + 1 / 2)).exists_bound_of_continuousOn hcont_lim
  set M_V : ℝ := max B_V 0 + 1
  have hMV_pos : 0 < M_V := by dsimp [M_V]; linarith [le_max_right B_V 0]
  have hlim_bd : ∀ w ∈ complexBox R r_box, ‖V_lim w‖ ≤ M_V - 1 := fun w hw => by
    dsimp [M_V]; linarith [hBV w (hbox_sub hw), le_max_left B_V 0]
  have hbox_in_ball : complexBox R r_box ⊆ closedBall (0 : ℂ) (R + 1) :=
    hbox_sub.trans (closedBall_subset_closedBall (by norm_num))
  have hunif_den : TendstoUniformlyOn (fun n w => den (V n) w) (den V_lim) atTop (complexBox R r_box) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    set η := min 1 (ε / (4 * (2 * M_V + 1)))
    filter_upwards [hunif η (by positivity)] with n hn w hw
    have hdw : ‖V n w - V_lim w‖ < η := by
      have := hn w (hbox_in_ball hw); rwa [dist_comm, dist_eq_norm] at this
    have h1 : ‖(V n w).1 - (V_lim w).1‖ ≤ η :=
      ((le_max_left _ _).trans ((Prod.norm_def (V n w - V_lim w)).symm ▸ hdw.le))
    have h2 : ‖(V n w).2 - (V_lim w).2‖ ≤ η :=
      ((le_max_right _ _).trans ((Prod.norm_def (V n w - V_lim w)).symm ▸ hdw.le))
    have hlim1 : ‖(V_lim w).1‖ ≤ M_V :=
      ((le_max_left _ _).trans ((Prod.norm_def (V_lim w)).symm ▸ hlim_bd w hw)).trans (by linarith)
    have hlim2 : ‖(V_lim w).2‖ ≤ M_V :=
      ((le_max_right _ _).trans ((Prod.norm_def (V_lim w)).symm ▸ hlim_bd w hw)).trans (by linarith)
    have hn1 : ‖(V n w).1 + (V_lim w).1‖ ≤ 2 * M_V + 1 := by
      have htri := norm_add_le ((V n w).1 - (V_lim w).1) (2 * (V_lim w).1)
      have heq : (V n w).1 - (V_lim w).1 + 2 * (V_lim w).1 = (V n w).1 + (V_lim w).1 := by ring
      rw [heq, norm_mul] at htri; norm_num at htri; linarith [min_le_left (1 : ℝ) (ε / (4 * (2 * M_V + 1)))]
    have hn2 : ‖(V n w).2 + (V_lim w).2‖ ≤ 2 * M_V + 1 := by
      have htri := norm_add_le ((V n w).2 - (V_lim w).2) (2 * (V_lim w).2)
      have heq : (V n w).2 - (V_lim w).2 + 2 * (V_lim w).2 = (V n w).2 + (V_lim w).2 := by ring
      rw [heq, norm_mul] at htri; norm_num at htri; linarith [min_le_left (1 : ℝ) (ε / (4 * (2 * M_V + 1)))]
    rw [dist_comm, dist_eq_norm]; dsimp only [den]
    have hfac : (V n w).1 ^ 2 + (V n w).2 ^ 2 - ((V_lim w).1 ^ 2 + (V_lim w).2 ^ 2) =
        ((V n w).1 - (V_lim w).1) * ((V n w).1 + (V_lim w).1) +
        ((V n w).2 - (V_lim w).2) * ((V n w).2 + (V_lim w).2) := by ring
    rw [hfac]
    have hle : ‖((V n w).1 - (V_lim w).1) * ((V n w).1 + (V_lim w).1) +
        ((V n w).2 - (V_lim w).2) * ((V n w).2 + (V_lim w).2)‖ ≤ 2 * (2 * M_V + 1) * η := by
      calc _ ≤ ‖(V n w).1 - (V_lim w).1‖ * ‖(V n w).1 + (V_lim w).1‖ +
              ‖(V n w).2 - (V_lim w).2‖ * ‖(V n w).2 + (V_lim w).2‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ η * (2 * M_V + 1) + η * (2 * M_V + 1) :=
            add_le_add (mul_le_mul h1 hn1 (norm_nonneg _) (by positivity))
              (mul_le_mul h2 hn2 (norm_nonneg _) (by positivity))
        _ = 2 * (2 * M_V + 1) * η := by ring
    refine hle.trans_lt ?_
    have hη_le : η ≤ ε / (4 * (2 * M_V + 1)) := min_le_right _ _
    have hpos : 0 < 2 * M_V + 1 := by linarith
    have hmul : 2 * (2 * M_V + 1) * η ≤ 2 * (2 * M_V + 1) * (ε / (4 * (2 * M_V + 1))) :=
      mul_le_mul_of_nonneg_left hη_le (by positivity)
    have hsimp : 2 * (2 * M_V + 1) * (ε / (4 * (2 * M_V + 1))) = ε / 2 := by field_simp [hpos.ne']; ring
    linarith
  set C_D : ℝ := 6 * M_V / m
  have hCD_pos : 0 < C_D := by positivity
  have hopen_sub_ball : openBox R r_box ⊆ ball (0 : ℂ) (R + 1) := openBox_subset_ball hr_le2
  have hlim_diff_open : DifferentiableOn ℂ V_lim (openBox R r_box) := hdiff_lim.mono hopen_sub_ball
  have hlim_den_ne : ∀ w ∈ openBox R r_box, den V_lim w ≠ 0 := fun w hw h0 => by
    have := hlim_den_lb w (openBox_subset_complexBox hw); rw [h0, norm_zero] at this; linarith
  have heuc_diff : ∀ {f : ℂ → ℂ × ℂ}, DifferentiableOn ℂ f (openBox R r_box) →
      (∀ w ∈ openBox R r_box, den f w ≠ 0) →
      DifferentiableOn ℂ (fun w => eucCompC (f w)) (openBox R r_box) := fun hf hne => by
    have h1 := differentiable_fst.comp_differentiableOn hf
    have h2 := differentiable_snd.comp_differentiableOn hf
    have hd := (h1.pow 2).add (h2.pow 2)
    exact (h2.div hd hne).prodMk (h1.neg.div hd hne)
  have hnorm_euc : ∀ {v : ℂ × ℂ}, v.1 ^ 2 + v.2 ^ 2 ≠ 0 → ‖v‖ ≤ M_V → m / 3 ≤ ‖v.1 ^ 2 + v.2 ^ 2‖ →
      norm2C (eucCompC v) ≤ C_D := fun {v} hne hv hden => by
    have hd_pos : 0 < ‖v.1 ^ 2 + v.2 ^ 2‖ := norm_pos_iff.mpr hne
    have hv2 : norm2C v ≤ 2 * M_V := by
      have h1 : ‖v.1‖ ≤ M_V := (le_max_left _ _).trans ((Prod.norm_def v).symm ▸ hv)
      have h2 : ‖v.2‖ ≤ M_V := (le_max_right _ _).trans ((Prod.norm_def v).symm ▸ hv)
      unfold norm2C
      calc Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) ≤ Real.sqrt (M_V ^ 2 + M_V ^ 2) :=
            Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
              (pow_le_pow_left₀ (norm_nonneg _) h2 2))
        _ = Real.sqrt 2 * M_V := by
            rw [show M_V ^ 2 + M_V ^ 2 = 2 * M_V ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hMV_pos.le]
        _ ≤ 2 * M_V := mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) hMV_pos.le
    have heq : norm2C (eucCompC v) = norm2C v / ‖v.1 ^ 2 + v.2 ^ 2‖ := by
      unfold norm2C eucCompC; simp only [norm_div, norm_neg]
      calc Real.sqrt ((‖v.2‖ / ‖v.1 ^ 2 + v.2 ^ 2‖) ^ 2 + (‖v.1‖ / ‖v.1 ^ 2 + v.2 ^ 2‖) ^ 2)
          = Real.sqrt ((‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / ‖v.1 ^ 2 + v.2 ^ 2‖ ^ 2) := by
            congr 1; field_simp [hd_pos.ne']; ring
        _ = Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / ‖v.1 ^ 2 + v.2 ^ 2‖ := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]
    rw [heq]
    calc norm2C v / ‖v.1 ^ 2 + v.2 ^ 2‖ ≤ (2 * M_V) / (m / 3) :=
          div_le_div₀ (by positivity) hv2 (by positivity) hden
      _ = C_D := by dsimp [C_D]; field_simp [hm_pos.ne']; ring
  have hev_n : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun w => eucCompC (V n w)) (openBox R r_box) ∧
      (∀ x : ℝ, |x| < R + r_box → (eucCompC (V n x)).1.im = 0 ∧ (eucCompC (V n x)).2.im = 0) ∧
      (∀ w ∈ openBox R r_box, (V n w).1 ^ 2 + (V n w).2 ^ 2 ≠ 0 ∧
        det2C (eucCompC (V n w)) (V n w) = 1 ∧ norm2C (eucCompC (V n w)) ≤ C_D) := by
    filter_upwards [hdiff, hreal, (Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one,
      (Metric.tendstoUniformlyOn_iff.mp hunif_den) (m / 3) (by positivity)] with n hd hre hv hden
    have hden_lb : ∀ w ∈ complexBox R r_box, m / 3 ≤ ‖den (V n) w‖ := fun w hw => by
      have h1 := hden w hw; rw [dist_comm, dist_eq_norm] at h1
      have htri := norm_sub_norm_le (den V_lim w) (den (V n) w)
      rw [norm_sub_rev] at htri; linarith [hlim_den_lb w hw]
    have hne : ∀ w ∈ openBox R r_box, den (V n) w ≠ 0 := fun w hw h0 => by
      have := hden_lb w (openBox_subset_complexBox hw); rw [h0, norm_zero] at this; linarith
    refine ⟨heuc_diff (hd.mono hopen_sub_ball) hne, fun x hx => ?_, fun w hw => ?_⟩
    · have hxr := hre x (by linarith)
      set a := (V n (x : ℂ)).1.re; set b := (V n (x : ℂ)).2.re
      have hv1 : (V n (x : ℂ)).1 = (a : ℂ) := Complex.ext rfl hxr.1
      have hv2 : (V n (x : ℂ)).2 = (b : ℂ) := Complex.ext rfl hxr.2
      unfold eucCompC; rw [hv1, hv2]
      have hd_eq : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hd_eq, ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_div]
      exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩
    · have hvw : ‖V n w‖ ≤ M_V := by
        have h1 := hv w (hbox_in_ball (openBox_subset_complexBox hw)); rw [dist_comm, dist_eq_norm] at h1
        have htri := norm_add_le (V n w - V_lim w) (V_lim w)
        simp only [sub_add_cancel] at htri; linarith [hlim_bd w (openBox_subset_complexBox hw)]
      exact ⟨hne w hw, det2C_eucCompC_self (hne w hw),
        hnorm_euc (hne w hw) hvw (hden_lb w (openBox_subset_complexBox hw))⟩
  have hunif_euc : TendstoUniformlyOn (fun n w => eucCompC (V n w)) (fun w => eucCompC (V_lim w))
      atTop (complexBox R (3 * r_box / 4)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set c_err := (m / 3) ^ 2 / (2 * (2 * M_V + 2 * m + 1))
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (min 1 (ε * c_err)) (by positivity),
      (Metric.tendstoUniformlyOn_iff.mp hunif_den) (min (m / 3) (ε * c_err)) (by positivity)] with n hv hden w hw
    have hw_big : w ∈ complexBox R r_box := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hdv : ‖V n w - V_lim w‖ < min 1 (ε * c_err) := by
      have := hv w (hbox_in_ball hw_big); rwa [dist_comm, dist_eq_norm] at this
    have hdd : ‖den (V n) w - den V_lim w‖ < min (m / 3) (ε * c_err) := by
      have := hden w hw_big; rwa [dist_comm, dist_eq_norm] at this
    have hdl : m / 3 ≤ ‖den V_lim w‖ := by linarith [hlim_den_lb w hw_big]
    have hdn : m / 3 ≤ ‖den (V n) w‖ := by
      have htri := norm_sub_norm_le (den V_lim w) (den (V n) w)
      rw [norm_sub_rev] at htri; linarith [hlim_den_lb w hw_big, min_le_left (m / 3) (ε * c_err)]
    have hdl_ne : den V_lim w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdl; linarith
    have hdn_ne : den (V n) w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdn; linarith
    have hcoord_div : ∀ a b c d : ℂ, c ≠ 0 → d ≠ 0 → m / 3 ≤ ‖c‖ → m / 3 ≤ ‖d‖ →
        ‖a‖ ≤ M_V → ‖a - b‖ ≤ ε * c_err → ‖c - d‖ ≤ ε * c_err →
        ‖a / c - b / d‖ < ε := fun a b c d hc hd hcm hdm ha hab hcd => by
      have heq : a / c - b / d = ((a - b) * c + a * (d - c)) / (c * d) := by field_simp [hc, hd]; ring
      rw [heq, norm_div, norm_mul]
      have hnum : ‖(a - b) * c + a * (d - c)‖ ≤ (‖c‖ + M_V) * (ε * c_err) := by
        calc ‖(a - b) * c + a * (d - c)‖ ≤ ‖a - b‖ * ‖c‖ + ‖a‖ * ‖d - c‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ (ε * c_err) * ‖c‖ + M_V * (ε * c_err) := by
              rw [norm_sub_rev d c]
              exact add_le_add (mul_le_mul_of_nonneg_right hab (norm_nonneg _))
                (mul_le_mul ha hcd (norm_nonneg _) hMV_pos.le)
          _ = (‖c‖ + M_V) * (ε * c_err) := by ring
      have hcd_lb : (m / 3) ^ 2 ≤ ‖c‖ * ‖d‖ := by nlinarith
      have h1 : ‖(a - b) * c + a * (d - c)‖ / (‖c‖ * ‖d‖) ≤ ((‖c‖ + M_V) * (ε * c_err)) / (‖c‖ * ‖d‖) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have h2 : (‖c‖ + M_V) / (‖c‖ * ‖d‖) ≤ 1 / (m / 3) + M_V / (m / 3) ^ 2 := by
        have hpos_c : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hcm
        rw [add_div, ← div_div, div_self hpos_c.ne']
        exact add_le_add (div_le_div_of_nonneg_left zero_le_one (by positivity) hdm)
          (div_le_div_of_nonneg_left hMV_pos.le (by positivity) hcd_lb)
      have h3 : (1 / (m / 3) + M_V / (m / 3) ^ 2) * c_err ≤ 1 / 2 := by
        dsimp [c_err]; field_simp [hm_pos.ne']
        have hpos_d : 0 < 2 * M_V + 2 * m + 1 := by linarith
        nlinarith [sq_pos_of_pos hm_pos]
      have hrew : ((‖c‖ + M_V) * (ε * c_err)) / (‖c‖ * ‖d‖) =
          ε * ((‖c‖ + M_V) / (‖c‖ * ‖d‖) * c_err) := by ring
      rw [hrew] at h1
      calc ‖(a - b) * c + a * (d - c)‖ / (‖c‖ * ‖d‖)
          ≤ ε * ((1 / (m / 3) + M_V / (m / 3) ^ 2) * c_err) :=
            h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hε.le)
        _ ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left h3 hε.le
        _ < ε := by linarith
    have hv1_bd : ‖(V_lim w).1‖ ≤ M_V :=
      ((le_max_left _ _).trans ((Prod.norm_def (V_lim w)).symm ▸ hlim_bd w hw_big)).trans (by linarith)
    have hv2_bd : ‖(V_lim w).2‖ ≤ M_V :=
      ((le_max_right _ _).trans ((Prod.norm_def (V_lim w)).symm ▸ hlim_bd w hw_big)).trans (by linarith)
    have hd1 : ‖(V_lim w).1 - (V n w).1‖ ≤ ε * c_err := by
      rw [norm_sub_rev]
      exact ((le_max_left _ _).trans ((Prod.norm_def (V n w - V_lim w)).symm ▸ hdv.le)).trans (min_le_right _ _)
    have hd2 : ‖(V_lim w).2 - (V n w).2‖ ≤ ε * c_err := by
      rw [norm_sub_rev]
      exact ((le_max_right _ _).trans ((Prod.norm_def (V n w - V_lim w)).symm ▸ hdv.le)).trans (min_le_right _ _)
    have hdd' : ‖den V_lim w - den (V n) w‖ ≤ ε * c_err := by
      rw [norm_sub_rev]; exact hdd.le.trans (min_le_right _ _)
    rw [dist_eq_norm, Prod.norm_def]
    refine max_lt ?_ ?_
    · exact hcoord_div _ _ _ _ hdl_ne hdn_ne hdl hdn hv2_bd hd2 hdd'
    · exact hcoord_div _ _ _ _ hdl_ne hdn_ne hdl hdn (by simpa using hv1_bd)
        (by rw [show -(V_lim w).1 - -(V n w).1 = -((V_lim w).1 - (V n w).1) by ring, norm_neg]; exact hd1) hdd'
  refine ⟨r_box, C_D, hr_pos, hr_le2, hCD_pos, heuc_diff hlim_diff_open hlim_den_ne,
    fun w hw => ⟨hlim_den_ne w hw, det2C_eucCompC_self (hlim_den_ne w hw),
      hnorm_euc (hlim_den_ne w hw) ((hlim_bd w (openBox_subset_complexBox hw)).trans (by linarith))
        (by linarith [hlim_den_lb w (openBox_subset_complexBox hw)])⟩,
    hev_n, hunif_euc.mono fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
  exact tendstoUniformlyOn_deriv_of_openBox (r₁ := r_box / 4) (r₂ := r_box) (by linarith)
    (heuc_diff hlim_diff_open hlim_den_ne) (hev_n.mono fun _ h => h.1)
    (hunif_euc.mono fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)

/-! ## 2. Cauchy Partial-Derivative Convergence on `ℂ × ℂ` -/

/-- If `f_n → f_lim : ℂ × ℂ → ℂ × ℂ` uniformly on `closedBall (0, 0) (R + 1)` with `f_n`
holomorphic on `ball (0, 0) (R + 1)` and `f_lim` entire, then for any fixed direction `v : ℂ × ℂ`,
`ζ ↦ fderiv ℂ (f_n) ζ v` is holomorphic on `ball (0, 0) R` and converges uniformly on
`closedBall (0, 0) R` to `ζ ↦ fderiv ℂ f_lim ζ v`. -/
lemma fderiv_unif_of_holo_unif_prod {f : ℕ → ℂ × ℂ → ℂ × ℂ} {f_lim : ℂ × ℂ → ℂ × ℂ}
    {R : ℝ} (_hR : 0 < R) (hlim : Differentiable ℂ f_lim)
    (hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball ((0 : ℂ), (0 : ℂ)) (R + 1)))
    (hunif : TendstoUniformlyOn f f_lim atTop (closedBall ((0 : ℂ), (0 : ℂ)) (R + 1)))
    (v : ℂ × ℂ) :
    DifferentiableOn ℂ (fun ζ => fderiv ℂ f_lim ζ v) (ball ((0 : ℂ), (0 : ℂ)) R) ∧
    (∀ᶠ n in atTop, DifferentiableOn ℂ (fun ζ => fderiv ℂ (f n) ζ v) (ball ((0 : ℂ), (0 : ℂ)) R)) ∧
    TendstoUniformlyOn (fun n ζ => fderiv ℂ (f n) ζ v) (fun ζ => fderiv ℂ f_lim ζ v)
      atTop (closedBall ((0 : ℂ), (0 : ℂ)) R) := by
  have hdiff_ev : ∀ {g : ℂ × ℂ → ℂ × ℂ}, DifferentiableOn ℂ g (ball ((0 : ℂ), (0 : ℂ)) (R + 1)) →
      DifferentiableOn ℂ (fun ζ => fderiv ℂ g ζ v) (ball ((0 : ℂ), (0 : ℂ)) R) := fun {g} hg => by
    have h1 := SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod isOpen_ball
      (differentiable_fst.comp_differentiableOn hg) v
    have h2 := SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod isOpen_ball
      (differentiable_snd.comp_differentiableOn hg) v
    refine ((h1.prodMk h2).mono (ball_subset_ball (by linarith))).congr fun ζ hζ => ?_
    have ha := hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hζ))
    have hf1 : fderiv ℂ (Prod.fst ∘ g) ζ = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ g ζ) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    have hf2 : fderiv ℂ (Prod.snd ∘ g) ζ = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ g ζ) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    exact Prod.ext (by simp [hf1]) (by simp [hf2])
  refine ⟨hdiff_ev hlim.differentiableOn, hdiff.mono fun _ hd => hdiff_ev hd, ?_⟩
  by_cases hv : v = (0, 0)
  · subst hv
    have hz : ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) := rfl
    rw [hz]; simp only [map_zero]
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ρ := (2 * ‖v‖)⁻¹
  have hρ : 0 < ρ := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif (ε * ρ / 2) (by positivity), hdiff] with n hn hd ζ hζ
  let g : ℂ → ℂ × ℂ := fun z => f_lim (ζ + z • v) - f n (ζ + z • v)
  have hmap : ∀ z ∈ ball (0 : ℂ) (3 * ρ / 2), ζ + z • v ∈ ball ((0 : ℂ), (0 : ℂ)) (R + 1) := fun z hz => by
    have hz_le : ‖z‖ < 3 * ρ / 2 := by simpa [mem_ball, dist_zero_right] using hz
    have hζ_le : ‖ζ‖ ≤ R := by
      have : dist ζ (0 : ℂ × ℂ) ≤ R := hζ
      rwa [dist_zero_right] at this
    show dist (ζ + z • v) (0 : ℂ × ℂ) < R + 1
    rw [dist_zero_right]
    calc ‖ζ + z • v‖ ≤ ‖ζ‖ + ‖z • v‖ := norm_add_le _ _
      _ = ‖ζ‖ + ‖z‖ * ‖v‖ := by rw [norm_smul]
      _ ≤ R + (3 * ρ / 2) * ‖v‖ := add_le_add hζ_le (mul_le_mul_of_nonneg_right hz_le.le hv_pos.le)
      _ = R + 3 / 4 := by dsimp [ρ]; field_simp [hv_pos.ne']; ring
      _ < R + 1 := by linarith
  have hda_lin : HasDerivAt (fun z : ℂ => ζ + z • v) v 0 := by
    have h1 : HasDerivAt (fun z : ℂ => ζ.1 + z * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v.1).const_add ζ.1
    have h2 : HasDerivAt (fun z : ℂ => ζ.2 + z * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v.2).const_add ζ.2
    exact h1.prodMk h2
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (3 * ρ / 2)) := by
    intro z hz
    have hmem : ζ + z • v ∈ ball ((0 : ℂ), (0 : ℂ)) (R + 1) := hmap z hz
    have h1 : DifferentiableAt ℂ (fun w => f_lim w - f n w) (ζ + z • v) :=
      (hlim (ζ + z • v)).sub (hd.differentiableAt (isOpen_ball.mem_nhds hmem))
    have h2 : DifferentiableAt ℂ (fun w : ℂ => ζ + w • v) z :=
      (differentiableAt_const ζ).add (differentiableAt_id.smul_const v)
    exact (h1.comp z h2).differentiableWithinAt
  have hζ_in : ζ ∈ ball ((0 : ℂ), (0 : ℂ)) (R + 1) := by
    have h := hmap 0 (mem_ball_self (by positivity)); simpa using h
  have hg_der : deriv g 0 = fderiv ℂ f_lim ζ v - fderiv ℂ (f n) ζ v := by
    have h1 : HasFDerivAt (fun w => f_lim w - f n w) (fderiv ℂ f_lim ζ - fderiv ℂ (f n) ζ) ζ :=
      (hlim ζ).hasFDerivAt.sub (hd.differentiableAt (isOpen_ball.mem_nhds hζ_in)).hasFDerivAt
    have h0 : ζ + (0 : ℂ) • v = ζ := by simp
    have hc := (h0 ▸ h1).comp_hasDerivAt 0 hda_lin
    simpa [g, Function.comp_def] using hc.deriv
  have hM : ∀ w ∈ sphere (0 : ℂ) ρ, ‖g w‖ ≤ ε * ρ / 2 := fun w hw => by
    have hw_b : w ∈ ball (0 : ℂ) (3 * ρ / 2) :=
      closedBall_subset_ball (by linarith) (sphere_subset_closedBall hw)
    have h := hn (ζ + w • v) (ball_subset_closedBall (hmap w hw_b))
    rw [dist_eq_norm] at h; exact h.le
  have hbd : ‖deriv g 0‖ ≤ (ε * ρ / 2) / ρ := by
    rw [← Complex.cderiv_eq_deriv isOpen_ball hg_diff hρ (closedBall_subset_ball (by linarith))]
    exact Complex.norm_cderiv_le hρ hM
  rw [dist_eq_norm, ← hg_der]
  calc ‖deriv g 0‖ ≤ (ε * ρ / 2) / ρ := hbd
    _ = ε / 2 := by field_simp [hρ.ne']
    _ < ε := half_lt_self hε


end

end SmallParameterStandardMap.R22.Step3
