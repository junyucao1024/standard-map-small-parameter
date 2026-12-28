module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5a1c_KAMNewtonStep

@[expose] public section

/-!
# `R02` Stage 5a2: Local Real-Analytic KAM Invariant Graph Theorem

Builds on `Step5a1c_KAMNewtonStep` (`kam_newton_step`) and `SmallParameterStandardMap.KAM.Twist` (`rSeq`,
`deltaSeq`, `tsum_div_deltaSeq_le`) to prove `kam_invariant_graph` (`R02` Sec 6, L239–256):
any real-analytic degree-1 `det = 1` zero-flux lift `G` sufficiently close on a fixed complex strip
neighborhood to `(x + √2 + m₀ z, z)` (`1 ≤ m₀ ≤ 2`) admits a `C¹` 1-periodic real invariant graph
`γ : ℝ → ℝ` with `|γ x|, |deriv γ x| ≤ C_graph * ε` and exact invariance
`(G (x, γ x)).2.re = γ ((G (x, γ x)).1.re)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Cauchy derivative bounds on the interior strip neighborhood -/

private lemma kam_cauchy_deriv_bds {m₀ r₀ R_z ε : ℝ}
    (hm₀1 : 1 ≤ m₀) (hm₀2 : m₀ ≤ 2) (hr₀ : 0 < r₀) (hRz : 0 < R_z)
    (hε_sm : ε / min r₀ (R_z / 2) ≤ 1 / 16)
    {G : ℂ × ℂ → ℂ × ℂ}
    (hG_diff : DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 4 * r₀ ∧ ‖p.2‖ < 2 * R_z })
    (hG_close : ∀ p : ℂ × ℂ, |p.1.im| < 4 * r₀ → ‖p.2‖ < 2 * R_z →
      ‖G p - (p.1 + (Real.sqrt 2 : ℂ) + (m₀ : ℂ) * p.2, p.2)‖ ≤ ε) :
    ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z →
      ‖jacMat G p 0 1 - (m₀ : ℂ)‖ ≤ 1 / 16 ∧ ‖fderiv ℂ G p‖ ≤ 8 := by
  set ρ : ℝ := min r₀ (R_z / 2)
  have hρ_pos : 0 < ρ := lt_min hr₀ (by positivity)
  let G0 : ℂ × ℂ → ℂ × ℂ := fun q => (q.1 + (Real.sqrt 2 : ℂ) + (m₀ : ℂ) * q.2, q.2)
  let R : ℂ × ℂ → ℂ × ℂ := fun q => G q - G0 q
  have hG0_fd : ∀ q : ℂ × ℂ, HasFDerivAt G0
      ((ContinuousLinearMap.fst ℂ ℂ ℂ + (m₀ : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℂ ℂ ℂ)) q := fun q =>
    (((hasFDerivAt_fst (𝕜 := ℂ)).add_const (Real.sqrt 2 : ℂ)).add
      ((hasFDerivAt_snd (𝕜 := ℂ)).const_smul (m₀ : ℂ))).prodMk (hasFDerivAt_snd (𝕜 := ℂ))
  intro p hp1 hp2
  have hcb_sub : ∀ q ∈ closedBall p ρ, |q.1.im| < 4 * r₀ ∧ ‖q.2‖ < 2 * R_z := fun q hq => by
    rw [mem_closedBall, dist_eq_norm] at hq
    have h1 : |q.1.im - p.1.im| ≤ ρ := (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hq)
    have h2 : ‖q.2 - p.2‖ ≤ ρ := (le_max_right _ _).trans hq
    refine ⟨by have := abs_add_le (q.1.im - p.1.im) p.1.im; rw [sub_add_cancel] at this
               linarith [min_le_left r₀ (R_z / 2)],
            by have := norm_add_le (q.2 - p.2) p.2; rw [sub_add_cancel] at this
               linarith [min_le_right r₀ (R_z / 2)]⟩
  have hΩbig_open : IsOpen { q : ℂ × ℂ | |q.1.im| < 4 * r₀ ∧ ‖q.2‖ < 2 * R_z } :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hR_diff : ∀ q ∈ closedBall p ρ, DifferentiableAt ℂ R q := fun q hq =>
    (hG_diff.differentiableAt (hΩbig_open.mem_nhds (hcb_sub q hq))).sub (hG0_fd q).differentiableAt
  have hJ_R : ∀ row col : Fin 2, ‖jacMat R p row col‖ ≤ ε / ρ := by
    have hRp := hR_diff p (mem_closedBall_self hρ_pos.le)
    intro row col
    fin_cases col
    · dsimp only
      let g : ℂ → ℂ := fun z => if row = 0 then (R (z, p.2)).1 else (R (z, p.2)).2
      have hder : deriv g p.1 = jacMat R p row 0 := by
        have hinj : HasFDerivAt (fun z : ℂ => (z, p.2))
            ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) p.1 :=
          (hasFDerivAt_id (𝕜 := ℂ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
        have hcomp := hRp.hasFDerivAt.comp p.1 hinj
        fin_cases row
        · simpa [g, jacMat, Function.comp_def] using ((hasFDerivAt_fst (𝕜 := ℂ)).comp p.1 hcomp).hasDerivAt.deriv
        · simpa [g, jacMat, Function.comp_def] using ((hasFDerivAt_snd (𝕜 := ℂ)).comp p.1 hcomp).hasDerivAt.deriv
      change ‖jacMat R p row 0‖ ≤ ε / ρ; rw [← hder]
      refine norm_deriv_le_of_closedBall (fun z hz => ?_) hρ_pos Subset.rfl (fun z hz => ?_)
      · have hdz := hR_diff (z, p.2) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz)
        have hcomp := hdz.comp z ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const p.2))
        fin_cases row
        · exact (differentiableAt_fst.comp z hcomp).differentiableWithinAt
        · exact (differentiableAt_snd.comp z hcomp).differentiableWithinAt
      · have hqz := hcb_sub (z, p.2) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz)
        have hb := hG_close (z, p.2) hqz.1 hqz.2
        fin_cases row
        · exact (le_max_left _ _).trans hb
        · exact (le_max_right _ _).trans hb
    · dsimp only
      let g : ℂ → ℂ := fun z => if row = 0 then (R (p.1, z)).1 else (R (p.1, z)).2
      have hder : deriv g p.2 = jacMat R p row 1 := by
        have hinj : HasFDerivAt (fun z : ℂ => (p.1, z))
            ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) p.2)
        have hcomp := hRp.hasFDerivAt.comp p.2 hinj
        fin_cases row
        · simpa [g, jacMat, Function.comp_def] using ((hasFDerivAt_fst (𝕜 := ℂ)).comp p.2 hcomp).hasDerivAt.deriv
        · simpa [g, jacMat, Function.comp_def] using ((hasFDerivAt_snd (𝕜 := ℂ)).comp p.2 hcomp).hasDerivAt.deriv
      change ‖jacMat R p row 1‖ ≤ ε / ρ; rw [← hder]
      refine norm_deriv_le_of_closedBall (fun z hz => ?_) hρ_pos Subset.rfl (fun z hz => ?_)
      · have hdz := hR_diff (p.1, z) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz)
        have hcomp := hdz.comp z ((differentiableAt_const p.1).prodMk (differentiableAt_id (𝕜 := ℂ)))
        fin_cases row
        · exact (differentiableAt_fst.comp z hcomp).differentiableWithinAt
        · exact (differentiableAt_snd.comp z hcomp).differentiableWithinAt
      · have hqz := hcb_sub (p.1, z) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz)
        have hb := hG_close (p.1, z) hqz.1 hqz.2
        fin_cases row
        · exact (le_max_left _ _).trans hb
        · exact (le_max_right _ _).trans hb
  have hG_at : DifferentiableAt ℂ G p := hG_diff.differentiableAt (hΩbig_open.mem_nhds (hcb_sub p (mem_closedBall_self hρ_pos.le)))
  have hfd_sub : fderiv ℂ R p = fderiv ℂ G p - fderiv ℂ G0 p := by
    rw [(hG0_fd p).fderiv]; exact (hG_at.hasFDerivAt.sub (hG0_fd p)).fderiv
  have hJ_eq : ∀ row col : Fin 2, jacMat R p row col = jacMat G p row col - (!![1, (m₀ : ℂ); 0, 1] row col) := fun row col => by
    unfold jacMat; rw [hfd_sub, (hG0_fd p).fderiv]
    fin_cases row <;> fin_cases col <;> simp
  refine ⟨by have h := hJ_R 0 1; rw [hJ_eq 0 1] at h; simpa using h.trans hε_sm, ?_⟩
  have hG_ent : ∀ row col : Fin 2, ‖jacMat G p row col‖ ≤ 4 := fun row col => by
    have h1 := (hJ_R row col).trans hε_sm
    rw [hJ_eq row col] at h1
    have h0 : ‖(!![1, (m₀ : ℂ); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) row col‖ ≤ 2 := by
      fin_cases row <;> fin_cases col <;> simp
      rw [abs_of_pos (by linarith)]; exact hm₀2
    have ht := norm_add_le (jacMat G p row col - !![1, (m₀ : ℂ); 0, 1] row col) (!![1, (m₀ : ℂ); 0, 1] row col)
    rw [sub_add_cancel] at ht; linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [← matAppC_jacMat]
  exact (norm_matAppC_le (by norm_num) hG_ent v).trans (by linarith)

/-! ## 2. Inductive KAM Newton sequence and telescoping limit -/

private structure KAMIterState (r₀ : ℝ) (G : ℂ × ℂ → ℂ × ℂ) (e : ℝ) (n : ℕ) where
  K : ℂ → ℂ × ℂ
  lam : ℝ
  hu₁ : StripHolomorphic (fun t => (K t).1 - t) (rSeq r₀ n)
  hu₂ : StripHolomorphic (fun t => (K t).2) (rSeq r₀ n)
  hreal : IsRealOnReals (fun t => (K t).1) ∧ IsRealOnReals (fun t => (K t).2)
  hK_dist : ∀ t ∈ strip (rSeq r₀ n),
    ‖K t - (t, 0)‖ ≤ 1120 * ∑ j ∈ Finset.range n, (e * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 4
  hK_d1 : ∀ t ∈ strip (rSeq r₀ n),
    ‖deriv (fun z => (K z).1 - z) t‖ ≤ 1120 * ∑ j ∈ Finset.range n, (e * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 5 ∧
    ‖deriv (fun z => (K z).2) t‖ ≤ 1120 * ∑ j ∈ Finset.range n, (e * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 5
  hE : ∀ t ∈ strip (rSeq r₀ n),
    ‖G (K t) - K (t + (Real.sqrt 2 : ℂ)) - (0, (lam : ℂ))‖ ≤ e * (2 : ℝ)⁻¹ ^ (10 * n)

private lemma kam_step_from_state {m₀ r₀ R_z e : ℝ}
    (hm₀1 : 1 ≤ m₀) (hm₀2 : m₀ ≤ 2) (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hRz : 0 < R_z) (he : 0 ≤ e)
    {G : ℂ × ℂ → ℂ × ℂ}
    (hG_diff : DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 2 * r₀ ∧ ‖p.2‖ < R_z })
    (hG_det : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → (jacMat G p).det = 1)
    (hG_per : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → G (p.1 + 1, p.2) = ((G p).1 + 1, (G p).2))
    (hG_real : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → p.1.im = 0 → p.2.im = 0 →
      (G p).1.im = 0 ∧ (G p).2.im = 0)
    (hG_fd : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → ‖fderiv ℂ G p‖ ≤ 8)
    (hG_b' : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → ‖jacMat G p 0 1 - (m₀ : ℂ)‖ ≤ 1 / 16)
    (hsmall_C3 : (2 : ℝ) ^ 10 * (80000 + (64 / min (r₀ / 2) (R_z / 2)) * 1120 ^ 2) * (16 / r₀) ^ 8 * e ≤ 1)
    (hsmall_C0 : 2240 * e * (16 / r₀) ^ 4 ≤ min (r₀ / 2) (R_z / 2) / 4)
    (hsmall_C1 : 2240 * e * (16 / r₀) ^ 5 ≤ 1 / 16)
    {n : ℕ} (S : KAMIterState r₀ G e n) :
    ∃ S' : KAMIterState r₀ G e (n + 1),
      |S'.lam - S.lam| ≤ 4 * (e * (2 : ℝ)⁻¹ ^ (10 * n)) ∧
      (∀ t ∈ strip (rSeq r₀ (n + 1)), ‖S'.K t - S.K t‖ ≤ 1120 * (e * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 4) ∧
      (∀ t ∈ strip (rSeq r₀ (n + 1)),
        ‖deriv (fun z => (S'.K z).1 - (S.K z).1) t‖ ≤ 1120 * (e * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 5 ∧
        ‖deriv (fun z => (S'.K z).2 - (S.K z).2) t‖ ≤ 1120 * (e * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 5) := by
  set r := rSeq r₀ n
  set δ := deltaSeq r₀ n
  set en := e * (2 : ℝ)⁻¹ ^ (10 * n)
  set ρ_G := min (r₀ / 2) (R_z / 2)
  set C₃ := 80000 + (64 / ρ_G) * 1120 ^ 2
  have hδ_pos : 0 < δ := deltaSeq_pos hr₀ n
  have h4δ : 4 * δ < r := four_mul_deltaSeq_lt_rSeq hr₀ n
  have hr_le : r ≤ r₀ := by
    dsimp [r, rSeq]
    have h1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hsum4 : ∑ j ∈ Finset.range n, (e * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 4 ≤ 2 * e * (16 / r₀) ^ 4 := by
    have hsm : Summable (fun j => (e * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 4) :=
      summable_div_deltaSeq hr₀ he (by norm_num) (fun _ => by positivity) (fun _ => le_rfl)
    exact (hsm.sum_le_tsum (Finset.range n) (fun j _ => div_nonneg (by positivity) (pow_nonneg (deltaSeq_pos hr₀ j).le 4))).trans
      (tsum_div_deltaSeq_le hr₀ he (by norm_num) (fun _ => by positivity) (fun _ => le_rfl))
  have hsum5 : ∑ j ∈ Finset.range n, (e * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 5 ≤ 2 * e * (16 / r₀) ^ 5 := by
    have hsm : Summable (fun j => (e * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 5) :=
      summable_div_deltaSeq hr₀ he (by norm_num) (fun _ => by positivity) (fun _ => le_rfl)
    exact (hsm.sum_le_tsum (Finset.range n) (fun j _ => div_nonneg (by positivity) (pow_nonneg (deltaSeq_pos hr₀ j).le 5))).trans
      (tsum_div_deltaSeq_le hr₀ he (by norm_num) (fun _ => by positivity) (fun _ => le_rfl))
  have hK_in : ∀ t ∈ strip r, |(S.K t).1.im| ≤ (3 / 2 : ℝ) * r₀ ∧ ‖(S.K t).2‖ ≤ R_z / 2 := fun t ht => by
    have hd : ‖S.K t - (t, 0)‖ ≤ ρ_G / 4 := (S.hK_dist t ht).trans (by linarith [hsum4, hsmall_C0])
    have h1 : |(S.K t).1.im - t.im| ≤ ρ_G / 4 := (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hd)
    have h2 : ‖(S.K t).2‖ ≤ ρ_G / 4 := by simpa using (le_max_right _ _).trans hd
    refine ⟨?_, h2.trans (by linarith [min_le_right (r₀ / 2) (R_z / 2)])⟩
    have := abs_add_le ((S.K t).1.im - t.im) t.im; rw [sub_add_cancel] at this
    linarith [mem_strip.mp ht, hr_le, min_le_left (r₀ / 2) (R_z / 2)]
  have hK_d1' : ∀ t ∈ strip r, ‖deriv (fun z => (S.K z).1 - z) t‖ ≤ 1 / 16 ∧ ‖deriv (fun z => (S.K z).2) t‖ ≤ 1 / 16 :=
    fun t ht => ⟨(S.hK_d1 t ht).1.trans (by linarith [hsum5, hsmall_C1]),
      (S.hK_d1 t ht).2.trans (by linarith [hsum5, hsmall_C1])⟩
  have hstep_sm : 1120 * en / δ ^ 4 ≤ min (ρ_G / 4) (1 / 16) := by
    have h1 : en / δ ^ 4 ≤ e * (16 / r₀) ^ 4 * (2 : ℝ)⁻¹ ^ n :=
      div_deltaSeq_le_geometric hr₀ he (by norm_num) (fun _ => le_rfl) n
    have h2 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : 1120 * en / δ ^ 4 ≤ 1120 * (e * (16 / r₀) ^ 4) := by
      rw [mul_div_assoc]; nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ e * (16 / r₀) ^ 4)]
    have h16_r0 : 1 ≤ 16 / r₀ := by rw [one_le_div hr₀]; linarith
    have hpow45 : (16 / r₀) ^ 4 ≤ (16 / r₀) ^ 5 := pow_le_pow_right₀ h16_r0 (by norm_num)
    refine le_min (h3.trans (by nlinarith [hsmall_C0, show 0 ≤ e * (16 / r₀) ^ 4 by positivity])) ?_
    exact h3.trans (by nlinarith [hsmall_C1, mul_le_mul_of_nonneg_left hpow45 he])
  obtain ⟨K_new, lam_new, hu1', hu2', hreal1', hreal2', hlam_inc, hK_inc, hKd_inc, hE'⟩ :=
    kam_newton_step hm₀1 hm₀2 hr₀ hr₀_le hRz (by norm_num : (0 : ℝ) < 8) hδ_pos h4δ hr_le (by positivity)
      hG_diff hG_det hG_per hG_real hG_fd hG_b' S.hu₁ S.hu₂ S.hreal hK_in hK_d1' S.hE hstep_sm
  have hr_succ : r - 4 * δ = rSeq r₀ (n + 1) := (rSeq_succ r₀ n).symm
  rw [hr_succ] at hu1' hu2' hKd_inc hE'
  have hE_next : ∀ t ∈ strip (rSeq r₀ (n + 1)),
      ‖G (K_new t) - K_new (t + (Real.sqrt 2 : ℂ)) - (0, (lam_new : ℂ))‖ ≤ e * (2 : ℝ)⁻¹ ^ (10 * (n + 1)) := by
    intro t ht
    refine (hE' t ht).trans ?_
    have hinv : (δ ^ 8)⁻¹ = (16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n) := deltaSeq_pow_inv r₀ n 8
    have hC3_eq : (80000 + (8 * 8 / ρ_G) * 1120 ^ 2) = C₃ := by dsimp [C₃]; norm_num
    rw [hC3_eq, div_eq_mul_inv, hinv]
    have hpow_le : (2 : ℝ) ^ (8 * n) * ((2 : ℝ)⁻¹ ^ (10 * n)) ^ 2 ≤ (2 : ℝ)⁻¹ ^ (10 * n) := by
      rw [sq, ← mul_assoc]
      have h1 : (2 : ℝ) ^ (8 * n) * (2 : ℝ)⁻¹ ^ (10 * n) ≤ 1 := by
        rw [inv_pow]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity))
      exact mul_le_of_le_one_left (by positivity) h1
    have hq : C₃ * (16 / r₀) ^ 8 * e ≤ (2 : ℝ)⁻¹ ^ 10 := by
      rw [inv_pow]; exact le_of_mul_le_mul_left (by nlinarith [hsmall_C3]) (by positivity : (0 : ℝ) < (2 : ℝ) ^ 10)
    have hpow_succ : (2 : ℝ)⁻¹ ^ (10 * (n + 1)) = (2 : ℝ)⁻¹ ^ 10 * (2 : ℝ)⁻¹ ^ (10 * n) := by
      rw [← pow_add]; congr 1; omega
    calc C₃ * en ^ 2 * ((16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n))
        = (C₃ * (16 / r₀) ^ 8 * e) * e * ((2 : ℝ) ^ (8 * n) * ((2 : ℝ)⁻¹ ^ (10 * n)) ^ 2) := by dsimp [en]; ring
      _ ≤ ((2 : ℝ)⁻¹ ^ 10) * e * (2 : ℝ)⁻¹ ^ (10 * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hq he) hpow_le (by positivity) (by positivity)
      _ = e * (2 : ℝ)⁻¹ ^ (10 * (n + 1)) := by rw [hpow_succ]; ring
  have hsub_3 : strip (rSeq r₀ (n + 1)) ⊆ strip (r - 3 * δ) := strip_mono (by linarith [hr_succ])
  have hsub_0 : strip (rSeq r₀ (n + 1)) ⊆ strip r := strip_mono (by linarith [hr_succ])
  refine ⟨⟨K_new, lam_new, hu1', hu2', ⟨hreal1', hreal2'⟩, fun t ht => ?_, fun t ht => ⟨?_, ?_⟩, hE_next⟩,
    hlam_inc, fun t ht => hK_inc t (hsub_3 ht), hKd_inc⟩
  · have htri := norm_add_le (K_new t - S.K t) (S.K t - (t, 0))
    rw [sub_add_sub_cancel] at htri
    have h1 := hK_inc t (hsub_3 ht)
    have h2 := S.hK_dist t (hsub_0 ht)
    rw [Finset.sum_range_succ, mul_add]
    linarith [show 1120 * (e * (2 : ℝ)⁻¹ ^ (10 * n)) / δ ^ 4 = 1120 * ((e * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 4) by dsimp [δ]; ring]
  · have hdiff1 : DifferentiableAt ℂ (fun z => (S.K z).1 - z) t :=
      S.hu₁.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds (hsub_0 ht))
    have hdiff2 : DifferentiableAt ℂ (fun z => (K_new z).1 - (S.K z).1) t := by
      have heq : (fun z => (K_new z).1 - (S.K z).1) = fun z => ((K_new z).1 - z) - ((S.K z).1 - z) := by funext z; ring
      rw [heq]; exact (hu1'.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds ht)).sub hdiff1
    have hsum_d : deriv (fun z => (K_new z).1 - z) t =
        deriv (fun z => (K_new z).1 - (S.K z).1) t + deriv (fun z => (S.K z).1 - z) t := by
      have h1 : HasDerivAt (fun z => (K_new z).1 - z)
          (deriv (fun z => (K_new z).1 - (S.K z).1) t + deriv (fun z => (S.K z).1 - z) t) t :=
        (hdiff2.hasDerivAt.add hdiff1.hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun z => by dsimp; ring)
      exact h1.deriv
    rw [hsum_d]
    have htri := norm_add_le (deriv (fun z => (K_new z).1 - (S.K z).1) t) (deriv (fun z => (S.K z).1 - z) t)
    have h1 := (hKd_inc t ht).1
    have h2 := (S.hK_d1 t (hsub_0 ht)).1
    rw [Finset.sum_range_succ, mul_add]
    linarith [show 1120 * (e * (2 : ℝ)⁻¹ ^ (10 * n)) / δ ^ 5 = 1120 * ((e * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 5) by dsimp [δ]; ring]
  · have hdiff1 : DifferentiableAt ℂ (fun z => (S.K z).2) t :=
      S.hu₂.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds (hsub_0 ht))
    have hdiff2 : DifferentiableAt ℂ (fun z => (K_new z).2 - (S.K z).2) t :=
      (hu2'.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds ht)).sub hdiff1
    have hsum_d : deriv (fun z => (K_new z).2) t =
        deriv (fun z => (K_new z).2 - (S.K z).2) t + deriv (fun z => (S.K z).2) t := by
      have h1 : HasDerivAt (fun z => (K_new z).2)
          (deriv (fun z => (K_new z).2 - (S.K z).2) t + deriv (fun z => (S.K z).2) t) t :=
        (hdiff2.hasDerivAt.add hdiff1.hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun z => by dsimp; ring)
      exact h1.deriv
    rw [hsum_d]
    have htri := norm_add_le (deriv (fun z => (K_new z).2 - (S.K z).2) t) (deriv (fun z => (S.K z).2) t)
    have h1 := (hKd_inc t ht).2
    have h2 := (S.hK_d1 t (hsub_0 ht)).2
    rw [Finset.sum_range_succ, mul_add]
    linarith [show 1120 * (e * (2 : ℝ)⁻¹ ^ (10 * n)) / δ ^ 5 = 1120 * ((e * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 5) by dsimp [δ]; ring]

/-! ## 3. Main local KAM invariant graph theorem (`R02` Sec 6, L239–256) -/

/-- Local real-analytic KAM invariant graph theorem for exact `det = 1` degree-1 twist lifts
(`R02` Sec 6, L239–256). -/
theorem kam_invariant_graph {m₀ r₀ R_z : ℝ}
    (hm₀1 : 1 ≤ m₀) (hm₀2 : m₀ ≤ 2) (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hRz : 0 < R_z) :
    ∃ (ε₀ C_graph : ℝ), 0 < ε₀ ∧ 0 < C_graph ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      ∀ (G : ℂ × ℂ → ℂ × ℂ),
        DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 4 * r₀ ∧ ‖p.2‖ < 2 * R_z } →
        (∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → (jacMat G p).det = 1) →
        (∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → G (p.1 + 1, p.2) = ((G p).1 + 1, (G p).2)) →
        (∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → p.1.im = 0 → p.2.im = 0 →
          (G p).1.im = 0 ∧ (G p).2.im = 0) →
        (∀ p : ℂ × ℂ, |p.1.im| < 4 * r₀ → ‖p.2‖ < 2 * R_z →
          ‖G p - (p.1 + (Real.sqrt 2 : ℂ) + (m₀ : ℂ) * p.2, p.2)‖ ≤ ε) →
        -- Zero-flux hypothesis for `z dx` on `C¹` degree-1 horizontal loops inside `|z| < R_z`
        (∀ x z : ℝ → ℝ, Differentiable ℝ x → Differentiable ℝ z →
          Continuous (deriv x) → Continuous (deriv z) →
          (∀ t, x (t + 1) = x t + 1) → (∀ t, z (t + 1) = z t) → (∀ t, |z t| < R_z) →
          (∫ t in (0 : ℝ)..(1 : ℝ), (G ((x t : ℂ), (z t : ℂ))).2.re *
              deriv (fun s => (G ((x s : ℂ), (z s : ℂ))).1.re) t) =
            ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t) →
        ∃ γ : ℝ → ℝ,
          Differentiable ℝ γ ∧ Continuous (deriv γ) ∧
          (∀ x : ℝ, γ (x + 1) = γ x) ∧
          (∀ x : ℝ, |γ x| ≤ C_graph * ε ∧ |deriv γ x| ≤ C_graph * ε ∧ |γ x| < R_z / 2) ∧
          (∀ x : ℝ, (G ((x : ℂ), (γ x : ℂ))).2.re = γ ((G ((x : ℂ), (γ x : ℂ))).1.re)) := by
  set ρ : ℝ := min r₀ (R_z / 2)
  set ρ_G : ℝ := min (r₀ / 2) (R_z / 2)
  set C₃ : ℝ := 80000 + (64 / ρ_G) * 1120 ^ 2
  have hρ_pos : 0 < ρ := lt_min hr₀ (by positivity)
  have hρG_pos : 0 < ρ_G := lt_min (by positivity) (by positivity)
  have hC3_pos : 0 < C₃ := by dsimp [C₃]; positivity
  set C_graph : ℝ := 4480 * (16 / r₀) ^ 5
  have hCg_pos : 0 < C_graph := by dsimp [C_graph]; positivity
  set ε₀ : ℝ := min (ρ / 16) (min ((2 ^ 10 * C₃ * (16 / r₀) ^ 8)⁻¹)
    (min (ρ_G / (4 * 2240 * (16 / r₀) ^ 4)) ((16 * 2240 * (16 / r₀) ^ 5)⁻¹)))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ε₀, C_graph, hε₀_pos, hCg_pos, fun ε hε hε_le G hG_diff_big hG_det hG_per hG_real hG_close hflux => ?_⟩
  have hε_ρ : ε / ρ ≤ 1 / 16 := by
    have h1 : ε ≤ ρ / 16 := hε_le.trans (min_le_left _ _)
    rw [div_le_iff₀ hρ_pos]; linarith
  have hε_C3 : (2 : ℝ) ^ 10 * C₃ * (16 / r₀) ^ 8 * ε ≤ 1 := by
    have h1 : ε ≤ (2 ^ 10 * C₃ * (16 / r₀) ^ 8)⁻¹ := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpos : 0 < (2 : ℝ) ^ 10 * C₃ * (16 / r₀) ^ 8 := by positivity
    calc (2 : ℝ) ^ 10 * C₃ * (16 / r₀) ^ 8 * ε ≤ (2 : ℝ) ^ 10 * C₃ * (16 / r₀) ^ 8 * (2 ^ 10 * C₃ * (16 / r₀) ^ 8)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hε_C0 : 2240 * ε * (16 / r₀) ^ 4 ≤ ρ_G / 4 := by
    have h1 : ε ≤ ρ_G / (4 * 2240 * (16 / r₀) ^ 4) :=
      hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hpos : 0 < 2240 * (16 / r₀) ^ 4 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    calc 2240 * ε * (16 / r₀) ^ 4 = (2240 * (16 / r₀) ^ 4) * ε := by ring
      _ ≤ (2240 * (16 / r₀) ^ 4) * (ρ_G / (4 * 2240 * (16 / r₀) ^ 4)) := h2
      _ = ρ_G / 4 := by field_simp [hr₀.ne']
  have hε_C1 : 2240 * ε * (16 / r₀) ^ 5 ≤ 1 / 16 := by
    have h1 : ε ≤ (16 * 2240 * (16 / r₀) ^ 5)⁻¹ :=
      hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpos : 0 < 16 * 2240 * (16 / r₀) ^ 5 := by positivity
    have h2 : (16 * 2240 * (16 / r₀) ^ 5) * ε ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')
    linarith
  have hG_bds := kam_cauchy_deriv_bds hm₀1 hm₀2 hr₀ hRz hε_ρ hG_diff_big hG_close
  have hG_diff : DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 2 * r₀ ∧ ‖p.2‖ < R_z } :=
    hG_diff_big.mono fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  -- Initial iterate `S₀`: `K₀(t) = (t, 0)`, `lam₀ = 0`
  let S0 : KAMIterState r₀ G ε 0 :=
    { K := fun t => (t, 0)
      lam := 0
      hu₁ := by rw [rSeq_zero]; simpa using stripHolomorphic_const_val 0 r₀
      hu₂ := by rw [rSeq_zero]; exact stripHolomorphic_const_val 0 r₀
      hreal := ⟨fun x => by simp, fun _ => by simp⟩
      hK_dist := fun _ _ => by simp
      hK_d1 := fun _ _ => by simp
      hE := fun t ht => by
        rw [rSeq_zero] at ht
        have h1 := hG_close (t, 0) (by linarith [mem_strip.mp ht]) (by simp [hRz])
        rw [show ((0 : ℂ), ((0 : ℝ) : ℂ)) = (0 : ℂ × ℂ) by simp, sub_zero]
        simpa using h1 }
  -- Build the sequence `S : (n : ℕ) → KAMIterState r₀ G ε n` by recursion + `Classical.choose`
  let stepFn : ∀ n, KAMIterState r₀ G ε n → KAMIterState r₀ G ε (n + 1) := fun _ S =>
    (kam_step_from_state hm₀1 hm₀2 hr₀ hr₀_le hRz hε hG_diff hG_det hG_per hG_real
      (fun p h1 h2 => (hG_bds p h1 h2).2) (fun p h1 h2 => (hG_bds p h1 h2).1)
      hε_C3 hε_C0 hε_C1 S).choose
  let S : ∀ n, KAMIterState r₀ G ε n := fun n => Nat.rec S0 stepFn n
  have hstep_spec : ∀ n,
      |(S (n + 1)).lam - (S n).lam| ≤ 4 * (ε * (2 : ℝ)⁻¹ ^ (10 * n)) ∧
      (∀ t ∈ strip (rSeq r₀ (n + 1)), ‖(S (n + 1)).K t - (S n).K t‖ ≤ 1120 * (ε * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 4) ∧
      (∀ t ∈ strip (rSeq r₀ (n + 1)),
        ‖deriv (fun z => ((S (n + 1)).K z).1 - ((S n).K z).1) t‖ ≤ 1120 * (ε * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 5 ∧
        ‖deriv (fun z => ((S (n + 1)).K z).2 - ((S n).K z).2) t‖ ≤ 1120 * (ε * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 5) :=
    fun n => (kam_step_from_state hm₀1 hm₀2 hr₀ hr₀_le hRz hε hG_diff hG_det hG_per hG_real
      (fun p h1 h2 => (hG_bds p h1 h2).2) (fun p h1 h2 => (hG_bds p h1 h2).1)
      hε_C3 hε_C0 hε_C1 (S n)).choose_spec
  -- Telescoping uniform convergence on `strip (r₀ / 2)`
  have hhalf_sub : ∀ n, strip (r₀ / 2) ⊆ strip (rSeq r₀ n) := fun n => strip_mono (half_r0_lt_rSeq hr₀ n).le
  have hu4_sum : Summable (fun n => 1120 * ((ε * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 4)) :=
    (summable_div_deltaSeq hr₀ hε (by norm_num) (fun _ => by positivity) (fun _ => le_rfl)).mul_left 1120
  have hu5_sum : Summable (fun n => 1120 * ((ε * (2 : ℝ)⁻¹ ^ (10 * n)) / deltaSeq r₀ n ^ 5)) :=
    (summable_div_deltaSeq hr₀ hε (by norm_num) (fun _ => by positivity) (fun _ => le_rfl)).mul_left 1120
  have hlam_sum : Summable (fun n => 4 * (ε * (2 : ℝ)⁻¹ ^ (10 * n))) := by
    have h1 : Summable (fun n : ℕ => ((2 : ℝ)⁻¹ ^ 10) ^ n) := summable_geometric_of_lt_one (by positivity) (by norm_num)
    exact (h1.mul_left (4 * ε)).congr fun n => by rw [← pow_mul]; ring
  let u1_seq : ℕ → ℂ → ℂ := fun n t => ((S n).K t).1 - t
  let u2_seq : ℕ → ℂ → ℂ := fun n t => ((S n).K t).2
  have hu1_unif := tendstoUniformlyOn_telescope (f := u1_seq) (S := strip (r₀ / 2)) hu4_sum (fun n t ht => by
    have h := (hstep_spec n).2.1 t (hhalf_sub (n + 1) ht)
    have heq : u1_seq (n + 1) t - u1_seq n t = ((S (n + 1)).K t - (S n).K t).1 := by dsimp [u1_seq]; ring
    rw [heq]; exact ((le_max_left _ _).trans h).trans_eq (by ring))
  have hu2_unif := tendstoUniformlyOn_telescope (f := u2_seq) (S := strip (r₀ / 2)) hu4_sum (fun n t ht => by
    have h := (hstep_spec n).2.1 t (hhalf_sub (n + 1) ht)
    exact ((le_max_right _ _).trans h).trans_eq (by ring))
  have hdu1_unif := tendstoUniformlyOn_telescope (f := fun n => deriv (u1_seq n)) (S := strip (r₀ / 2)) hu5_sum (fun n t ht => by
    have h1 := ((hstep_spec n).2.2 t (hhalf_sub (n + 1) ht)).1
    have hd1 := ((S (n + 1)).hu₁.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds (hhalf_sub (n + 1) ht))).hasDerivAt
    have hd0 := ((S n).hu₁.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds (hhalf_sub n ht))).hasDerivAt
    have hsub : HasDerivAt (fun z => ((S (n + 1)).K z).1 - ((S n).K z).1)
        (deriv (u1_seq (n + 1)) t - deriv (u1_seq n) t) t :=
      (hd1.sub hd0).congr_of_eventuallyEq (Eventually.of_forall fun z => by dsimp [u1_seq]; ring)
    rw [← hsub.deriv]; exact h1.trans_eq (by ring))
  have hdu2_unif := tendstoUniformlyOn_telescope (f := fun n => deriv (u2_seq n)) (S := strip (r₀ / 2)) hu5_sum (fun n t ht => by
    have h1 := ((hstep_spec n).2.2 t (hhalf_sub (n + 1) ht)).2
    have hd1 := ((S (n + 1)).hu₂.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds (hhalf_sub (n + 1) ht))).hasDerivAt
    have hd0 := ((S n).hu₂.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds (hhalf_sub n ht))).hasDerivAt
    rw [← (hd1.sub hd0).deriv]; exact h1.trans_eq (by ring))
  let u1_lim : ℂ → ℂ := fun t => u1_seq 0 t + ∑' j, (u1_seq (j + 1) t - u1_seq j t)
  let u2_lim : ℂ → ℂ := fun t => u2_seq 0 t + ∑' j, (u2_seq (j + 1) t - u2_seq j t)
  let K_lim : ℂ → ℂ × ℂ := fun t => (t + u1_lim t, u2_lim t)
  let lam_lim : ℝ := (S 0).lam + ∑' j, ((S (j + 1)).lam - (S j).lam)
  have hlam_tend : Tendsto (fun n => (S n).lam) atTop (𝓝 lam_lim) := by
    have h := tendstoUniformlyOn_telescope (f := fun n (_ : Unit) => (S n).lam) (S := Set.univ) hlam_sum
      (fun n _ _ => by simpa [Real.norm_eq_abs] using (hstep_spec n).1)
    exact h.tendsto_at (mem_univ ())
  have hu1_holo := differentiableOn_of_tendstoUniformlyOn_deriv (isOpen_strip (r₀ / 2))
    (fun n => (S n).hu₁.differentiableOn.mono (hhalf_sub n)) (fun t ht => hu1_unif.tendsto_at ht) hdu1_unif
  have hu2_holo := differentiableOn_of_tendstoUniformlyOn_deriv (isOpen_strip (r₀ / 2))
    (fun n => (S n).hu₂.differentiableOn.mono (hhalf_sub n)) (fun t ht => hu2_unif.tendsto_at ht) hdu2_unif
  have hK_tend : ∀ t ∈ strip (r₀ / 2), Tendsto (fun n => (S n).K t) atTop (𝓝 (K_lim t)) := fun t ht => by
    have h1 : Tendsto (fun n => t + u1_seq n t) atTop (𝓝 (t + u1_lim t)) := tendsto_const_nhds.add (hu1_unif.tendsto_at ht)
    have h1' : (fun n => ((S n).K t).1) = fun n => t + u1_seq n t := by funext n; dsimp [u1_seq]; ring
    rw [← h1'] at h1
    exact h1.prodMk_nhds (hu2_unif.tendsto_at ht)
  -- Bounds and periodicity of `K_lim` on `strip (r₀ / 2)`
  have hu_tsum4 : (∑' j, 1120 * ((ε * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 4)) ≤ 2240 * ε * (16 / r₀) ^ 4 := by
    rw [tsum_mul_left]
    have h : (∑' j, (ε * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 4) ≤ 2 * ε * (16 / r₀) ^ 4 :=
      tsum_div_deltaSeq_le hr₀ hε (by norm_num) (fun _ => by positivity) (fun _ => le_rfl)
    linarith [show 1120 * (2 * ε * (16 / r₀) ^ 4) = 2240 * ε * (16 / r₀) ^ 4 by ring]
  have hu_tsum5 : (∑' j, 1120 * ((ε * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 5)) ≤ 2240 * ε * (16 / r₀) ^ 5 := by
    rw [tsum_mul_left]
    have h : (∑' j, (ε * (2 : ℝ)⁻¹ ^ (10 * j)) / deltaSeq r₀ j ^ 5) ≤ 2 * ε * (16 / r₀) ^ 5 :=
      tsum_div_deltaSeq_le hr₀ hε (by norm_num) (fun _ => by positivity) (fun _ => le_rfl)
    linarith [show 1120 * (2 * ε * (16 / r₀) ^ 5) = 2240 * ε * (16 / r₀) ^ 5 by ring]
  have hu2_bd : ∀ t ∈ strip (r₀ / 2), ‖u2_lim t‖ ≤ 2240 * ε * (16 / r₀) ^ 4 := fun t ht => by
    have h0 : u2_seq 0 t = 0 := rfl
    dsimp [u2_lim]; rw [h0, zero_add]
    exact (norm_telescope_le (f := u2_seq) hu4_sum (fun n z hz => ((le_max_right _ _).trans ((hstep_spec n).2.1 z (hhalf_sub (n + 1) hz))).trans_eq (by ring)) ht).trans hu_tsum4
  have hdu1_bd : ∀ t ∈ strip (r₀ / 2), ‖deriv u1_lim t‖ ≤ 2240 * ε * (16 / r₀) ^ 5 := fun t ht => by
    rw [hu1_holo.2 t ht]
    have h0 : deriv (u1_seq 0) t = 0 := by
      have : u1_seq 0 = fun _ => (0 : ℂ) := by funext z; change z - z = 0; ring
      rw [this, deriv_const]
    rw [h0, zero_add]
    refine (norm_telescope_le (f := fun n => deriv (u1_seq n)) hu5_sum (fun n z hz => ?_) ht).trans hu_tsum5
    have h1 := ((hstep_spec n).2.2 z (hhalf_sub (n + 1) hz)).1
    have hd1 := ((S (n + 1)).hu₁.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds (hhalf_sub (n + 1) hz))).hasDerivAt
    have hd0 := ((S n).hu₁.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds (hhalf_sub n hz))).hasDerivAt
    have hsub : HasDerivAt (fun w => ((S (n + 1)).K w).1 - ((S n).K w).1)
        (deriv (u1_seq (n + 1)) z - deriv (u1_seq n) z) z :=
      (hd1.sub hd0).congr_of_eventuallyEq (Eventually.of_forall fun w => by dsimp [u1_seq]; ring)
    rw [← hsub.deriv]; exact h1.trans_eq (by ring)
  have hdu2_bd : ∀ t ∈ strip (r₀ / 2), ‖deriv u2_lim t‖ ≤ 2240 * ε * (16 / r₀) ^ 5 := fun t ht => by
    rw [hu2_holo.2 t ht]
    have h0 : deriv (u2_seq 0) t = 0 := by change deriv (fun _ => (0 : ℂ)) t = 0; rw [deriv_const]
    rw [h0, zero_add]
    refine (norm_telescope_le (f := fun n => deriv (u2_seq n)) hu5_sum (fun n z hz => ?_) ht).trans hu_tsum5
    have h1 := ((hstep_spec n).2.2 z (hhalf_sub (n + 1) hz)).2
    have hd1 := ((S (n + 1)).hu₂.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds (hhalf_sub (n + 1) hz))).hasDerivAt
    have hd0 := ((S n).hu₂.differentiableOn.differentiableAt ((isOpen_strip _).mem_nhds (hhalf_sub n hz))).hasDerivAt
    rw [← (hd1.sub hd0).deriv]; exact h1.trans_eq (by ring)
  have hu1_per : ∀ t ∈ strip (r₀ / 2), u1_lim (t + 1) = u1_lim t := fun t ht => by
    have h1 := hu1_unif.tendsto_at (by simpa using add_ofReal_mem_strip ht 1)
    have h2 := hu1_unif.tendsto_at ht
    have heq : (fun n => u1_seq n (t + 1)) = fun n => u1_seq n t := funext fun n => (S n).hu₁.periodic t (hhalf_sub n ht)
    rw [heq] at h1; exact tendsto_nhds_unique h1 h2
  have hu2_per : ∀ t ∈ strip (r₀ / 2), u2_lim (t + 1) = u2_lim t := fun t ht => by
    have h1 := hu2_unif.tendsto_at (by simpa using add_ofReal_mem_strip ht 1)
    have h2 := hu2_unif.tendsto_at ht
    have heq : (fun n => u2_seq n (t + 1)) = fun n => u2_seq n t := funext fun n => (S n).hu₂.periodic t (hhalf_sub n ht)
    rw [heq] at h1; exact tendsto_nhds_unique h1 h2
  have hKlim_real : IsRealOnReals (fun t => (K_lim t).1) ∧ IsRealOnReals (fun t => (K_lim t).2) :=
    ⟨IsRealOnReals.of_tendsto (fun n => (S n).hreal.1) (fun x => continuous_fst.continuousAt.tendsto.comp (hK_tend (x : ℂ) (ofReal_mem_strip (by positivity) x))),
     IsRealOnReals.of_tendsto (fun n => (S n).hreal.2) (fun x => continuous_snd.continuousAt.tendsto.comp (hK_tend (x : ℂ) (ofReal_mem_strip (by positivity) x)))⟩
  -- Exact conjugacy `G (K_lim t) = K_lim (t + √2) + (0, lam_lim)` on `ℝ`
  have hconj : ∀ x : ℝ, G (K_lim (x : ℂ)) = K_lim ((x + Real.sqrt 2 : ℝ) : ℂ) + (0, (lam_lim : ℂ)) := fun x => by
    have hx : (x : ℂ) ∈ strip (r₀ / 2) := ofReal_mem_strip (by positivity) x
    have hxα : (x : ℂ) + (Real.sqrt 2 : ℂ) ∈ strip (r₀ / 2) := add_ofReal_mem_strip hx (Real.sqrt 2)
    have hK_in : |(K_lim (x : ℂ)).1.im| < 2 * r₀ ∧ ‖(K_lim (x : ℂ)).2‖ < R_z := by
      refine ⟨by rw [hKlim_real.1 x, abs_zero]; positivity, ?_⟩
      have h1 := (hu2_bd (x : ℂ) hx).trans hε_C0
      linarith [min_le_right (r₀ / 2) (R_z / 2)]
    have hΩ_open : IsOpen { p : ℂ × ℂ | |p.1.im| < 2 * r₀ ∧ ‖p.2‖ < R_z } :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    have hG_cont : ContinuousAt G (K_lim (x : ℂ)) := (hG_diff.differentiableAt (hΩ_open.mem_nhds hK_in)).continuousAt
    have hE_lim : Tendsto (fun n => G ((S n).K (x : ℂ)) - (S n).K ((x : ℂ) + (Real.sqrt 2 : ℂ)) - (0, ((S n).lam : ℂ)))
        atTop (𝓝 (G (K_lim (x : ℂ)) - K_lim ((x : ℂ) + (Real.sqrt 2 : ℂ)) - (0, (lam_lim : ℂ)))) :=
      ((hG_cont.tendsto.comp (hK_tend (x : ℂ) hx)).sub (hK_tend _ hxα)).sub
        (tendsto_const_nhds.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp hlam_tend))
    have hE_zero : Tendsto (fun n => G ((S n).K (x : ℂ)) - (S n).K ((x : ℂ) + (Real.sqrt 2 : ℂ)) - (0, ((S n).lam : ℂ)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hgeo : Tendsto (fun n : ℕ => ε * ((2 : ℝ)⁻¹ ^ 10) ^ n) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹ ^ 10) (by positivity) (by norm_num)).const_mul ε
        rwa [mul_zero] at h
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hgeo
      simpa [← pow_mul] using (S n).hE (x : ℂ) (hhalf_sub n hx)
    have h0 := tendsto_nhds_unique hE_lim hE_zero
    rw [Complex.ofReal_add]
    exact eq_of_sub_eq_zero (by linear_combination h0)
  -- Real coordinates `x_map`, `z_map`, zero-flux `lam_lim = 0`, and graph `γ = z_map ∘ x_map⁻¹`
  let x_map : ℝ → ℝ := fun t => (K_lim (t : ℂ)).1.re
  let z_map : ℝ → ℝ := fun t => (K_lim (t : ℂ)).2.re
  have hx_hd : ∀ t : ℝ, HasDerivAt x_map (1 + (deriv u1_lim (t : ℂ)).re) t := fun t => by
    have h1 := (hu1_holo.1.differentiableAt ((isOpen_strip (r₀ / 2)).mem_nhds (ofReal_mem_strip (by positivity) t))).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => s + (u1_lim (s : ℂ)).re) (1 + (deriv u1_lim (t : ℂ)).re) t :=
      (hasDerivAt_id t).add (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [x_map, K_lim])
  have hz_hd : ∀ t : ℝ, HasDerivAt z_map (deriv u2_lim (t : ℂ)).re t := fun t => by
    have h1 := (hu2_holo.1.differentiableAt ((isOpen_strip (r₀ / 2)).mem_nhds (ofReal_mem_strip (by positivity) t))).hasDerivAt.comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hx_der_cont : Continuous (deriv x_map) := by
    have heq : deriv x_map = fun t : ℝ => 1 + (deriv u1_lim (t : ℂ)).re := funext fun t => (hx_hd t).deriv
    rw [heq]
    have hd_cont : ContinuousOn (deriv u1_lim) (strip (r₀ / 2)) :=
      (hu1_holo.1.deriv (isOpen_strip (r₀ / 2))).continuousOn
    exact continuous_const.add (Complex.continuous_re.comp (hd_cont.comp_continuous Complex.continuous_ofReal (ofReal_mem_strip (by positivity))))
  have hz_der_cont : Continuous (deriv z_map) := by
    have heq : deriv z_map = fun t : ℝ => (deriv u2_lim (t : ℂ)).re := funext fun t => (hz_hd t).deriv
    rw [heq]
    have hd_cont : ContinuousOn (deriv u2_lim) (strip (r₀ / 2)) :=
      (hu2_holo.1.deriv (isOpen_strip (r₀ / 2))).continuousOn
    exact Complex.continuous_re.comp (hd_cont.comp_continuous Complex.continuous_ofReal (ofReal_mem_strip (by positivity)))
  have hx_per : ∀ t : ℝ, x_map (t + 1) = x_map t + 1 := fun t => by
    have h1 := hu1_per (t : ℂ) (ofReal_mem_strip (by positivity) t)
    show (((t + 1 : ℝ) : ℂ) + u1_lim ((t + 1 : ℝ) : ℂ)).re = ((t : ℂ) + u1_lim (t : ℂ)).re + 1
    rw [Complex.ofReal_add, Complex.ofReal_one, h1]; simp; ring
  have hz_per : ∀ t : ℝ, z_map (t + 1) = z_map t := fun t => by
    have h1 := hu2_per (t : ℂ) (ofReal_mem_strip (by positivity) t)
    dsimp [z_map, K_lim]; rw [Complex.ofReal_add, Complex.ofReal_one, h1]
  have hz_bd : ∀ t : ℝ, |z_map t| ≤ 2240 * ε * (16 / r₀) ^ 4 := fun t =>
    (Complex.abs_re_le_norm _).trans (hu2_bd (t : ℂ) (ofReal_mem_strip (by positivity) t))
  have hx_der_ge : ∀ t : ℝ, 15 / 16 ≤ deriv x_map t := fun t => by
    rw [(hx_hd t).deriv]
    have h1 := (Complex.abs_re_le_norm _).trans ((hdu1_bd (t : ℂ) (ofReal_mem_strip (by positivity) t)).trans hε_C1)
    linarith [(abs_le.mp h1).1]
  have hK_eq_real : ∀ t : ℝ, K_lim (t : ℂ) = ((x_map t : ℂ), (z_map t : ℂ)) := fun t =>
    Prod.ext (Complex.ext rfl (by simpa using hKlim_real.1 t)) (Complex.ext rfl (by simpa using hKlim_real.2 t))
  -- Zero-flux eliminates `lam_lim = 0`
  have hlam_zero : lam_lim = 0 := by
    have hfl := hflux x_map z_map (fun t => (hx_hd t).differentiableAt) (fun t => (hz_hd t).differentiableAt)
      hx_der_cont hz_der_cont hx_per hz_per (fun t => by linarith [hz_bd t, hε_C0, min_le_right (r₀ / 2) (R_z / 2)])
    have hG1 : ∀ t : ℝ, (G ((x_map t : ℂ), (z_map t : ℂ))).1.re = x_map (t + Real.sqrt 2) := fun t => by
      rw [← hK_eq_real t, hconj t]; simp [x_map]
    have hG2 : ∀ t : ℝ, (G ((x_map t : ℂ), (z_map t : ℂ))).2.re = z_map (t + Real.sqrt 2) + lam_lim := fun t => by
      rw [← hK_eq_real t, hconj t]; simp [z_map]
    have hG1_der : ∀ t : ℝ, deriv (fun s => (G ((x_map s : ℂ), (z_map s : ℂ))).1.re) t = deriv x_map (t + Real.sqrt 2) := fun t => by
      have heq : (fun s => (G ((x_map s : ℂ), (z_map s : ℂ))).1.re) = fun s => x_map (s + Real.sqrt 2) := funext hG1
      rw [heq]; exact (((hx_hd (t + Real.sqrt 2)).comp t ((hasDerivAt_id t).add_const (Real.sqrt 2))).congr_deriv (by rw [mul_one, ← (hx_hd _).deriv])).deriv
    simp_rw [hG2, hG1_der] at hfl
    have hper_dx : Function.Periodic (deriv x_map) 1 := fun t => by
      have heq : (fun s => x_map (s + 1)) = fun s => x_map s + 1 := funext hx_per
      have h1 : HasDerivAt (fun s => x_map (s + 1)) (deriv x_map (t + 1)) t := by
        simpa [Function.comp_def] using
          ((hx_hd (t + 1)).comp t ((hasDerivAt_id t).add_const 1)).congr_deriv (by rw [mul_one, ← (hx_hd _).deriv])
      have h2 : HasDerivAt (fun s => x_map s + 1) (deriv x_map t) t := by
        simpa [(hx_hd t).deriv] using (hx_hd t).add_const 1
      rw [heq] at h1; exact h1.unique h2
    have hper_prod : Function.Periodic (fun t => z_map t * deriv x_map t) 1 := fun t => by
      dsimp only; rw [hz_per t, hper_dx t]
    have hi1 : IntervalIntegrable (fun t => z_map (t + Real.sqrt 2) * deriv x_map (t + Real.sqrt 2)) MeasureTheory.volume 0 1 :=
      (((continuous_iff_continuousAt.mpr fun t => (hz_hd t).continuousAt).comp (continuous_id.add continuous_const)).mul
        (hx_der_cont.comp (continuous_id.add continuous_const))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => lam_lim * deriv x_map (t + Real.sqrt 2)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hx_der_cont.comp (continuous_id.add continuous_const))).intervalIntegrable 0 1
    have hsplit : (∫ t in (0 : ℝ)..(1 : ℝ), (z_map (t + Real.sqrt 2) + lam_lim) * deriv x_map (t + Real.sqrt 2)) =
        (∫ t in (0 : ℝ)..(1 : ℝ), z_map (t + Real.sqrt 2) * deriv x_map (t + Real.sqrt 2)) +
          lam_lim * ∫ t in (0 : ℝ)..(1 : ℝ), deriv x_map (t + Real.sqrt 2) := by
      simp_rw [add_mul]
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    rw [hsplit] at hfl
    have hshift_eq : (∫ t in (0 : ℝ)..(1 : ℝ), z_map (t + Real.sqrt 2) * deriv x_map (t + Real.sqrt 2)) =
        ∫ t in (0 : ℝ)..(1 : ℝ), z_map t * deriv x_map t := by
      rw [intervalIntegral.integral_comp_add_right (f := fun t => z_map t * deriv x_map t)]
      simpa [add_comm (1 : ℝ) (Real.sqrt 2)] using hper_prod.intervalIntegral_add_eq (Real.sqrt 2) 0
    have hdx_int : (∫ t in (0 : ℝ)..(1 : ℝ), deriv x_map (t + Real.sqrt 2)) = 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => x_map (t + Real.sqrt 2)) (f' := fun t => deriv x_map (t + Real.sqrt 2))
        (fun t _ => by
          simpa [Function.comp_def] using
            ((hx_hd (t + Real.sqrt 2)).comp t ((hasDerivAt_id t).add_const (Real.sqrt 2))).congr_deriv
              (by rw [mul_one, ← (hx_hd _).deriv]))
        ((hx_der_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1)
      rw [hftc, zero_add, add_comm (1 : ℝ), hx_per]; ring
    rw [hshift_eq, hdx_int, mul_one] at hfl
    linarith
  -- Invert `x_map` to obtain the `C¹` 1-periodic invariant graph `γ`
  have hx_strict : StrictMono x_map :=
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (hx_der_ge t)
  have hx_cont : Continuous x_map := continuous_iff_continuousAt.mpr fun t => (hx_hd t).continuousAt
  have hx_surj : Function.Surjective x_map := by
    intro y
    have h_int : ∀ n : ℤ, x_map (n : ℝ) = x_map 0 + (n : ℝ) := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih => push_cast at ih ⊢; rw [hx_per, ih]; ring
      | pred k ih =>
        have h1 := hx_per (-(k : ℝ) - 1)
        rw [show -(k : ℝ) - 1 + 1 = -(k : ℝ) by ring] at h1
        push_cast at ih ⊢; linarith
    obtain ⟨n_lo, hn_lo⟩ : ∃ n : ℤ, x_map (n : ℝ) ≤ y := ⟨⌊y - x_map 0⌋, by rw [h_int]; linarith [Int.floor_le (y - x_map 0)]⟩
    obtain ⟨n_hi, hn_hi⟩ : ∃ n : ℤ, y ≤ x_map (n : ℝ) := ⟨⌈y - x_map 0⌉, by rw [h_int]; linarith [Int.le_ceil (y - x_map 0)]⟩
    have hle : (n_lo : ℝ) ≤ (n_hi : ℝ) := by
      by_contra hlt; push Not at hlt; linarith [hx_strict hlt]
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc hle hx_cont.continuousOn ⟨hn_lo, hn_hi⟩
    exact ⟨a, ha⟩
  have hx_bij : Function.Bijective x_map := ⟨hx_strict.injective, hx_surj⟩
  let Θ : ℝ → ℝ := Function.surjInv hx_surj
  have hx_Θ : ∀ u : ℝ, x_map (Θ u) = u := Function.surjInv_eq hx_surj
  have hΘ_x : ∀ t : ℝ, Θ (x_map t) = t := fun t => hx_strict.injective (hx_Θ (x_map t))
  have hΘ_cont : Continuous Θ := by
    have heq : Θ = (hx_strict.orderIsoOfSurjective x_map hx_surj).toHomeomorph.symm := by
      funext u; exact hx_strict.injective (by rw [hx_Θ]; exact ((hx_strict.orderIsoOfSurjective x_map hx_surj).apply_symm_apply u).symm)
    rw [heq]; exact (hx_strict.orderIsoOfSurjective x_map hx_surj).toHomeomorph.symm.continuous
  have hΘ_hd : ∀ u : ℝ, HasDerivAt Θ (deriv x_map (Θ u))⁻¹ u := fun u => by
    have hdx_ne : deriv x_map (Θ u) ≠ 0 := by linarith [hx_der_ge (Θ u)]
    have hx_d : HasDerivAt x_map (deriv x_map (Θ u)) (Θ u) := by
      have h := hx_hd (Θ u); rwa [← h.deriv] at h
    exact hx_d.of_local_left_inverse hΘ_cont.continuousAt hdx_ne (Eventually.of_forall hx_Θ)
  let γ : ℝ → ℝ := fun u => z_map (Θ u)
  have hγ_hd : ∀ u : ℝ, HasDerivAt γ (deriv z_map (Θ u) * (deriv x_map (Θ u))⁻¹) u := fun u => by
    have hz_d : HasDerivAt z_map (deriv z_map (Θ u)) (Θ u) := by
      have h := hz_hd (Θ u); rwa [← h.deriv] at h
    exact hz_d.comp u (hΘ_hd u)
  refine ⟨γ, fun u => (hγ_hd u).differentiableAt, ?_, fun u => ?_, fun u => ⟨?_, ?_, ?_⟩, fun u => ?_⟩
  · have heq : deriv γ = fun u => deriv z_map (Θ u) * (deriv x_map (Θ u))⁻¹ := funext fun u => (hγ_hd u).deriv
    rw [heq]
    exact (hz_der_cont.comp hΘ_cont).mul ((hx_der_cont.comp hΘ_cont).inv₀ fun u =>
      (by linarith [hx_der_ge (Θ u)] : (0 : ℝ) < deriv x_map (Θ u)).ne')
  · have hΘ_per : Θ (u + 1) = Θ u + 1 := hx_strict.injective (by rw [hx_Θ, hx_per, hx_Θ])
    dsimp [γ]; rw [hΘ_per, hz_per]
  · have h16_r0 : 1 ≤ 16 / r₀ := by rw [one_le_div hr₀]; linarith
    have hpow45 : (16 / r₀) ^ 4 ≤ (16 / r₀) ^ 5 := pow_le_pow_right₀ h16_r0 (by norm_num)
    have h1 := hz_bd (Θ u)
    dsimp [γ, C_graph]; nlinarith [mul_le_mul_of_nonneg_left hpow45 hε]
  · rw [(hγ_hd u).deriv, abs_mul, abs_inv]
    have hdz : |deriv z_map (Θ u)| ≤ 2240 * ε * (16 / r₀) ^ 5 := by
      rw [(hz_hd (Θ u)).deriv]
      exact (Complex.abs_re_le_norm _).trans (hdu2_bd (Θ u : ℂ) (ofReal_mem_strip (by positivity) (Θ u)))
    have hdx_inv : |deriv x_map (Θ u)|⁻¹ ≤ 16 / 15 := by
      have h1 := hx_der_ge (Θ u)
      have hpos : 0 < deriv x_map (Θ u) := by linarith
      rw [abs_of_pos hpos, inv_le_iff_one_le_mul₀' hpos]; linarith
    calc |deriv z_map (Θ u)| * |deriv x_map (Θ u)|⁻¹
        ≤ (2240 * ε * (16 / r₀) ^ 5) * (16 / 15) := mul_le_mul hdz hdx_inv (by positivity) (by positivity)
      _ ≤ C_graph * ε := by dsimp [C_graph]; nlinarith [show 0 ≤ ε * (16 / r₀) ^ 5 by positivity]
  · linarith [hz_bd (Θ u), hε_C0, min_le_right (r₀ / 2) (R_z / 2)]
  · have hpt : ((u : ℂ), (γ u : ℂ)) = K_lim (Θ u : ℂ) := by
      rw [hK_eq_real (Θ u), hx_Θ u]
    rw [hpt, hconj (Θ u), hlam_zero]
    simp only [Complex.ofReal_zero, Prod.fst_add, Prod.snd_add, add_zero]
    have hre1 : (K_lim ((Θ u + Real.sqrt 2 : ℝ) : ℂ)).1.re = x_map (Θ u + Real.sqrt 2) := rfl
    have hre2 : (K_lim ((Θ u + Real.sqrt 2 : ℝ) : ℂ)).2.re = z_map (Θ u + Real.sqrt 2) := rfl
    rw [hre1, hre2]; dsimp [γ]; rw [hΘ_x]

end SmallParameterStandardMap.ReturnGeom.R02
