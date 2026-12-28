module

public import SmallParameterStandardMap.Rigidity.R09.Step2b_RepeatedSetup

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c1): Block Cone Contraction, Saddle Hyperbolicity & Coboundary Telescoping

Builds on `Step2b_RepeatedSetup`:
1. **`block_cone_matrix_bounds`**: At every `p` in `[-S.r_eff/2, S.r_eff/2]²` (including `S.p_star`
   and every block of `S.x_chain M`), the `n`-step derivative `M = DF^n(z_l + branch p 0)` written
   in the `(S.E₀, S.Y₀)` frame satisfies `a11 * a22 - a12 * a21 = 1`, `8 ≤ |a11|`,
   `|a21| ≤ (1/8) * |a11|`, `|a12| ≤ (1/8) * |a11|`, and `2 < |M.trace|`.
2. **`saddle_trace_gt_two`**: `2 < |(scheduleLiftDerivIter A d S.P.i₀.val S.n S.p_lift).trace|`.
3. **`block_unstable_cone_step` & `block_stable_cone_bwd_step`**: forward unstable cone and
   backward stable cone invariance (`[-1/2, 1/2] ↦ [-1/2, 1/2]`), expansion `≥ 7` per block, and
   slope contraction `≤ 1/49` per block.
4. **`periodic_sum_eq_zero_of_exp_comparison`**: Universal telescoping theorem (reused verbatim by
   BOTH `R09` and `R24`): if `obs = H ∘ F - H` a.e. on an invariant positive-area regular set `X`
   and `obs` satisfies uniform exponential comparison along `S : RepeatedClosingSetup A d (X ∩ T) Tᶜ`,
   then `∑ j ∈ Finset.range S.n, obs ((scheduleMap A d)^[j] p) = 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10

/-! ### 1. Matrix entries in the `(E₀, Y₀)` frame and block cone bounds -/

private lemma norm_le_norm2' (w : ℝ × ℝ) : ‖w‖ ≤ norm2 w := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  constructor <;> rw [norm2, ← Real.sqrt_sq_eq_abs] <;>
    exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg w.1, sq_nonneg w.2])

private lemma norm2_le_two_norm' (w : ℝ × ℝ) : norm2 w ≤ 2 * ‖w‖ := by
  have h1 : |w.1| ≤ ‖w‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have h2 : |w.2| ≤ ‖w‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have hs1 : w.1 ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : w.2 ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold norm2 normSq2
  exact (Real.sqrt_le_sqrt (by nlinarith only [hs1, hs2, norm_nonneg w])).trans_eq
    (Real.sqrt_sq (by linarith only [norm_nonneg w]))

lemma frame_matrix_trace_det' {E₀ Y₀ : ℝ × ℝ} (hdet : det2 E₀ Y₀ ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let a11 := uCoord E₀ Y₀ (matApp M E₀)
    let a12 := uCoord E₀ Y₀ (matApp M Y₀)
    let a21 := sCoord E₀ Y₀ (matApp M E₀)
    let a22 := sCoord E₀ Y₀ (matApp M Y₀)
    a11 + a22 = M.trace ∧ a11 * a22 - a12 * a21 = M.det := by
  intro a11 a12 a21 a22
  have h1 : a11 + a22 = M 0 0 + M 1 1 := by
    dsimp only [a11, a22, uCoord, sCoord, det2, matApp]
    field_simp [show E₀.1 * Y₀.2 - E₀.2 * Y₀.1 ≠ 0 from hdet]; ring
  have h2 : a11 * a22 - a12 * a21 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    dsimp only [a11, a12, a21, a22, uCoord, sCoord, det2, matApp]
    field_simp [show E₀.1 * Y₀.2 - E₀.2 * Y₀.1 ≠ 0 from hdet]; ring
  exact ⟨by simpa [Matrix.trace, Fin.sum_univ_two] using h1,
    by simpa [Matrix.det_fin_two] using h2⟩

/-- **Block Cone Matrix Bounds (`R09` L127, `R24` L85 & L104)**:
At ANY `p` in `[-S.r_eff / 2, S.r_eff / 2]²`, the `n`-step derivative `M` at `z_l + branch p 0`
has frame entries `(a11, a12, a21, a22)` satisfying `a11 * a22 - a12 * a21 = 1`, `8 ≤ |a11|`,
`|a21| ≤ (1/8) * |a11|`, `|a12| ≤ (1/8) * |a11|`, and `2 < |M.trace|`. -/
theorem block_cone_matrix_bounds {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N)
    {p : ℝ × ℝ} (hp1 : |p.1| ≤ S.r_eff / 2) (hp2 : |p.2| ≤ S.r_eff / 2) :
    let x₀ := torusCanonLift S.z.2 + S.branch p ⟨0, Nat.zero_lt_succ S.n⟩
    let M := scheduleLiftDerivIter A d S.P.i₀.val S.n x₀
    let a11 := uCoord S.E₀ S.Y₀ (matApp M S.E₀)
    let a12 := uCoord S.E₀ S.Y₀ (matApp M S.Y₀)
    let a21 := sCoord S.E₀ S.Y₀ (matApp M S.E₀)
    let a22 := sCoord S.E₀ S.Y₀ (matApp M S.Y₀)
    a11 + a22 = M.trace ∧ a11 * a22 - a12 * a21 = 1 ∧
    8 ≤ |a11| ∧ |a21| ≤ (1 / 8 : ℝ) * |a11| ∧ |a12| ≤ (1 / 8 : ℝ) * |a11| ∧
    2 < |M.trace| := by
  intro x₀ M a11 a12 a21 a22
  have hC_pos : 0 < S.C := lt_of_lt_of_le zero_lt_one S.hC
  have hE₀1 : norm2 S.E₀ = 1 := S.hTup0.1
  have hY₀1 : norm2 S.Y₀ = 1 := S.hTup0.2.1
  have hdet0_lo : S.C⁻¹ ≤ |det2 S.E₀ S.Y₀| := S.hTup0.2.2.1
  have hdet0_ne : det2 S.E₀ S.Y₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hC_pos) hdet0_lo)
  have hMdet : M.det = 1 := scheduleLiftDerivIter_det_one' A d S.P.i₀.val S.n x₀
  obtain ⟨hMtr, hMdet'⟩ := frame_matrix_trace_det' hdet0_ne M
  rw [hMdet] at hMdet'
  have hp1_r : |p.1| ≤ S.r_eff := by linarith only [hp1, S.hr_eff]
  have hp2_r : |p.2| ≤ S.r_eff := by linarith only [hp2, S.hr_eff]
  let z_lift := torusCanonLift S.z.2
  let Δ := scheduleLiftIter A d S.P.i₀.val S.n z_lift - (2 * Real.pi * S.k_q, 2 * Real.pi * S.k_p) - z_lift
  have hp_orb := S.hbranch_orb p hp1_r hp2_r
  obtain ⟨hp_s0, hp_un⟩ := S.hbranch_coords p hp1_r hp2_r
  have hfd := scheduleLiftIter_hasFDerivAt A d S.P.i₀.val S.n x₀
  have hlittle := hfd.isLittleO
  -- Part 1: Perturb `p.2 ↦ p.2 + t` to prove `8 ≤ |a11|` and `|a21| ≤ (1/8) * |a11|`
  have hcurve1 : 8 ≤ |a11| ∧ |a21| ≤ (1 / 8 : ℝ) * |a11| := by
    have hε_bound : ∀ ε : ℝ, 0 < ε → 8 ≤ |a11| + ε ∧ |a21| ≤ (1 / 8 : ℝ) * |a11| + 2 * ε := by
      intro ε hε
      have hlo := Asymptotics.isLittleO_iff.mp hlittle (show 0 < ε / (4 * S.C + 1) by positivity)
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp hlo
      let t : ℝ := min (S.r_eff / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (div_pos S.hr_eff two_pos) (div_pos hδ two_pos)
      have ht_r : |p.2 + t| ≤ S.r_eff :=
        (abs_add_le _ _).trans (by rw [abs_of_pos ht_pos]; linarith only [hp2, min_le_left (S.r_eff / 2) (δ / 2)])
      let q : ℝ × ℝ := (p.1, p.2 + t)
      have hq_orb := S.hbranch_orb q hp1_r ht_r
      obtain ⟨hq_s0, hq_un⟩ := S.hbranch_coords q hp1_r ht_r
      let dp := S.branch q ⟨0, Nat.zero_lt_succ S.n⟩ - S.branch p ⟨0, Nat.zero_lt_succ S.n⟩
      let df := scheduleLiftIter A d S.P.i₀.val S.n (x₀ + dp) - scheduleLiftIter A d S.P.i₀.val S.n x₀
      have hdp_s : sCoord S.E₀ S.Y₀ dp = 0 := by rw [sCoord_sub, hq_s0, hp_s0, sub_self]
      have hdp_eq : dp = uCoord S.E₀ S.Y₀ dp • S.E₀ := by
        conv_lhs => rw [frame_decomp hdet0_ne dp]
        rw [hdp_s, zero_smul, add_zero]
      have hQL := S.hQ_lip q p hp1_r ht_r hp1_r hp2_r
      have hmax_q : max |q.1 - p.1| |q.2 - p.2| = t := by
        simp [q, abs_of_pos ht_pos, max_eq_right ht_pos.le]
      rw [hmax_q] at hQL
      have hdu_le : |uCoord S.E₀ S.Y₀ dp| ≤ (1 / 8 : ℝ) * t := by
        rw [uCoord_sub]; exact (le_max_left _ _).trans hQL
      have hdf_eq : df = S.branch q ⟨S.n, Nat.lt_succ_self S.n⟩ - S.branch p ⟨S.n, Nat.lt_succ_self S.n⟩ := by
        dsimp only [df, x₀]
        rw [show z_lift + S.branch p ⟨0, Nat.zero_lt_succ S.n⟩ + dp = z_lift + S.branch q ⟨0, Nat.zero_lt_succ S.n⟩ by
          dsimp only [dp]; abel, hq_orb ⟨S.n, Nat.lt_succ_self S.n⟩, hp_orb ⟨S.n, Nat.lt_succ_self S.n⟩]
        abel
      have hdf_u : uCoord S.E₀ S.Y₀ df = t := by
        rw [hdf_eq, show S.branch q ⟨S.n, Nat.lt_succ_self S.n⟩ - S.branch p ⟨S.n, Nat.lt_succ_self S.n⟩ =
          (S.branch q ⟨S.n, Nat.lt_succ_self S.n⟩ + Δ) - (S.branch p ⟨S.n, Nat.lt_succ_self S.n⟩ + Δ) by abel,
          uCoord_sub, hq_un, hp_un]; dsimp [q]; ring
      have hdf_s : |sCoord S.E₀ S.Y₀ df| ≤ (1 / 8 : ℝ) * t := by
        rw [hdf_eq, show S.branch q ⟨S.n, Nat.lt_succ_self S.n⟩ - S.branch p ⟨S.n, Nat.lt_succ_self S.n⟩ =
          (S.branch q ⟨S.n, Nat.lt_succ_self S.n⟩ + Δ) - (S.branch p ⟨S.n, Nat.lt_succ_self S.n⟩ + Δ) by abel,
          sCoord_sub]
        exact (le_max_right _ _).trans hQL
      have hdp_n2 : norm2 dp = |uCoord S.E₀ S.Y₀ dp| := by
        conv_lhs => rw [hdp_eq]
        rw [norm2_smul', hE₀1, mul_one]
      have hdp_norm : ‖dp‖ < δ := by
        have ht_d : t ≤ δ / 2 := min_le_right _ _
        calc ‖dp‖ ≤ norm2 dp := norm_le_norm2' dp
          _ = |uCoord S.E₀ S.Y₀ dp| := hdp_n2
          _ ≤ (1 / 8 : ℝ) * t := hdu_le
          _ < δ := by linarith only [ht_d, hδ]
      have hrem : ‖df - matApp M dp‖ ≤ ε / (4 * S.C + 1) * ‖dp‖ := by
        have h := hδ_prop (show x₀ + dp ∈ Metric.ball x₀ δ by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hdp_norm)
        simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at h; exact h
      have hrem2 : norm2 (df - matApp M dp) ≤ 2 * (ε / (4 * S.C + 1)) * norm2 dp := by
        calc norm2 (df - matApp M dp) ≤ 2 * ‖df - matApp M dp‖ := norm2_le_two_norm' _
          _ ≤ 2 * (ε / (4 * S.C + 1) * ‖dp‖) := mul_le_mul_of_nonneg_left hrem zero_le_two
          _ ≤ 2 * (ε / (4 * S.C + 1) * norm2 dp) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_norm2' dp) (by positivity)) zero_le_two
          _ = _ := by ring
      have hdu_pos : 0 < |uCoord S.E₀ S.Y₀ dp| := by
        by_contra hle
        have h0' : uCoord S.E₀ S.Y₀ dp = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp hle) (abs_nonneg _))
        have hdp0 : dp = 0 := by rw [hdp_eq, h0', zero_smul]
        have hdf0 : df = 0 := by dsimp only [df]; rw [hdp0, add_zero, sub_self]
        rw [hdf0] at hdf_u; unfold uCoord det2 at hdf_u; simp at hdf_u; linarith only [hdf_u, ht_pos]
      have hfac : 2 * S.C * (2 * (ε / (4 * S.C + 1))) ≤ ε := by
        have : 4 * S.C / (4 * S.C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
        calc 2 * S.C * (2 * (ε / (4 * S.C + 1))) = ε * (4 * S.C / (4 * S.C + 1)) := by ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left this hε.le
          _ = ε := mul_one ε
      have hu_err : |t - uCoord S.E₀ S.Y₀ dp * a11| ≤ ε * |uCoord S.E₀ S.Y₀ dp| := by
        have heq : t - uCoord S.E₀ S.Y₀ dp * a11 = uCoord S.E₀ S.Y₀ (df - matApp M dp) := by
          rw [uCoord_sub S.E₀ S.Y₀ df (matApp M dp), hdf_u]
          conv_rhs => rw [hdp_eq]
          rw [matApp_smul, uCoord_smul]
        rw [heq]
        have hb := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hrem2 (by positivity))
        rw [hdp_n2] at hb
        calc |uCoord S.E₀ S.Y₀ (df - matApp M dp)| ≤ 2 * S.C * (2 * (ε / (4 * S.C + 1))) * |uCoord S.E₀ S.Y₀ dp| := by linarith only [hb]
          _ ≤ ε * |uCoord S.E₀ S.Y₀ dp| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      have hs_err : |sCoord S.E₀ S.Y₀ df - uCoord S.E₀ S.Y₀ dp * a21| ≤ ε * |uCoord S.E₀ S.Y₀ dp| := by
        have heq : sCoord S.E₀ S.Y₀ df - uCoord S.E₀ S.Y₀ dp * a21 = sCoord S.E₀ S.Y₀ (df - matApp M dp) := by
          rw [sCoord_sub S.E₀ S.Y₀ df (matApp M dp)]
          conv_rhs => rw [hdp_eq]
          rw [matApp_smul, sCoord_smul]
        rw [heq]
        have hb := (abs_sCoord_le hC_pos hE₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hrem2 (by positivity))
        rw [hdp_n2] at hb
        calc |sCoord S.E₀ S.Y₀ (df - matApp M dp)| ≤ 2 * S.C * (2 * (ε / (4 * S.C + 1))) * |uCoord S.E₀ S.Y₀ dp| := by linarith only [hb]
          _ ≤ ε * |uCoord S.E₀ S.Y₀ dp| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      constructor
      · have ht_le : t ≤ (|a11| + ε) * |uCoord S.E₀ S.Y₀ dp| := by
          have h1 : |t| ≤ |t - uCoord S.E₀ S.Y₀ dp * a11| + |uCoord S.E₀ S.Y₀ dp * a11| := by
            simpa [sub_add_cancel] using abs_add_le (t - uCoord S.E₀ S.Y₀ dp * a11) (uCoord S.E₀ S.Y₀ dp * a11)
          rw [abs_of_pos ht_pos, abs_mul] at h1; linarith only [h1, hu_err]
        have h8 : 8 * |uCoord S.E₀ S.Y₀ dp| ≤ t := by linarith only [hdu_le]
        nlinarith only [h8, ht_le, hdu_pos]
      · have h1 : |uCoord S.E₀ S.Y₀ dp| * |a21| ≤ (1 / 8 : ℝ) * t + ε * |uCoord S.E₀ S.Y₀ dp| := by
          have htr : |uCoord S.E₀ S.Y₀ dp * a21| ≤ |sCoord S.E₀ S.Y₀ df| + |sCoord S.E₀ S.Y₀ df - uCoord S.E₀ S.Y₀ dp * a21| := by
            simpa [sub_sub_cancel] using abs_sub (sCoord S.E₀ S.Y₀ df) (sCoord S.E₀ S.Y₀ df - uCoord S.E₀ S.Y₀ dp * a21)
          rw [abs_mul] at htr; linarith only [htr, hdf_s, hs_err]
        have h2 : t ≤ (|a11| + ε) * |uCoord S.E₀ S.Y₀ dp| := by
          have htr : |t| ≤ |t - uCoord S.E₀ S.Y₀ dp * a11| + |uCoord S.E₀ S.Y₀ dp * a11| := by
            simpa [sub_add_cancel] using abs_add_le (t - uCoord S.E₀ S.Y₀ dp * a11) (uCoord S.E₀ S.Y₀ dp * a11)
          rw [abs_of_pos ht_pos, abs_mul] at htr; linarith only [htr, hu_err]
        have h3 : |a21| ≤ (1 / 8 : ℝ) * (|a11| + ε) + ε := by nlinarith only [h1, h2, hdu_pos]
        linarith only [h3, hε]
    constructor
    · by_contra hlt; push Not at hlt
      have := (hε_bound ((8 - |a11|) / 2) (by linarith only [hlt])).1; linarith only [this, hlt]
    · by_contra hlt; push Not at hlt
      have := (hε_bound ((|a21| - (1 / 8 : ℝ) * |a11|) / 4) (by linarith only [hlt])).2; linarith only [this, hlt]
  -- Part 2: Perturb `p.1 ↦ p.1 + t` to prove `|a12| ≤ (1/8) * |a11|`
  have ha12_le : |a12| ≤ (1 / 8 : ℝ) * |a11| := by
    have hε2 : ∀ ε : ℝ, 0 < ε → |a12| ≤ (1 / 8 : ℝ) * |a11| + ε := by
      intro ε hε
      have hlo := Asymptotics.isLittleO_iff.mp hlittle (show 0 < ε / (16 * S.C + 1) by positivity)
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp hlo
      let t : ℝ := min (S.r_eff / 2) (δ / 4)
      have ht_pos : 0 < t := lt_min (div_pos S.hr_eff two_pos) (div_pos hδ (by norm_num))
      have ht_r : |p.1 + t| ≤ S.r_eff :=
        (abs_add_le _ _).trans (by rw [abs_of_pos ht_pos]; linarith only [hp1, min_le_left (S.r_eff / 2) (δ / 4)])
      let q : ℝ × ℝ := (p.1 + t, p.2)
      have hq_orb := S.hbranch_orb q ht_r hp2_r
      obtain ⟨hq_s0, hq_un⟩ := S.hbranch_coords q ht_r hp2_r
      let dp := S.branch q ⟨0, Nat.zero_lt_succ S.n⟩ - S.branch p ⟨0, Nat.zero_lt_succ S.n⟩
      let df := scheduleLiftIter A d S.P.i₀.val S.n (x₀ + dp) - scheduleLiftIter A d S.P.i₀.val S.n x₀
      have hdp_s : sCoord S.E₀ S.Y₀ dp = t := by rw [sCoord_sub, hq_s0, hp_s0]; dsimp [q]; ring
      have hQL := S.hQ_lip q p ht_r hp2_r hp1_r hp2_r
      have hmax_q : max |q.1 - p.1| |q.2 - p.2| = t := by
        simp [q, abs_of_pos ht_pos, max_eq_left ht_pos.le]
      rw [hmax_q] at hQL
      have hdu_le : |uCoord S.E₀ S.Y₀ dp| ≤ (1 / 8 : ℝ) * t := by
        rw [uCoord_sub]; exact (le_max_left _ _).trans hQL
      have hdp_eq : dp = uCoord S.E₀ S.Y₀ dp • S.E₀ + t • S.Y₀ := by
        conv_lhs => rw [frame_decomp hdet0_ne dp]; rw [hdp_s]
      have hdp_n2 : norm2 dp ≤ 2 * t := by
        rw [hdp_eq]
        refine (norm2_add_le' _ _).trans ?_
        rw [norm2_smul', norm2_smul', hE₀1, hY₀1, mul_one, mul_one, abs_of_pos ht_pos]
        linarith only [hdu_le, ht_pos]
      have hdp_norm : ‖dp‖ < δ := by
        have ht_d : t ≤ δ / 4 := min_le_right _ _
        calc ‖dp‖ ≤ norm2 dp := norm_le_norm2' dp
          _ ≤ 2 * t := hdp_n2
          _ < δ := by linarith only [ht_d, hδ]
      have hrem : ‖df - matApp M dp‖ ≤ ε / (16 * S.C + 1) * ‖dp‖ := by
        have h := hδ_prop (show x₀ + dp ∈ Metric.ball x₀ δ by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hdp_norm)
        simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at h; exact h
      have hrem_u : |uCoord S.E₀ S.Y₀ (df - matApp M dp)| ≤ ε * t := by
        have h1 : norm2 (df - matApp M dp) ≤ 2 * (ε / (16 * S.C + 1)) * (2 * t) := by
          calc norm2 (df - matApp M dp) ≤ 2 * ‖df - matApp M dp‖ := norm2_le_two_norm' _
            _ ≤ 2 * (ε / (16 * S.C + 1) * ‖dp‖) := mul_le_mul_of_nonneg_left hrem zero_le_two
            _ ≤ 2 * (ε / (16 * S.C + 1) * norm2 dp) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_norm2' dp) (by positivity)) zero_le_two
            _ ≤ 2 * (ε / (16 * S.C + 1) * (2 * t)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdp_n2 (by positivity)) zero_le_two
            _ = _ := by ring
        have h2 := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        have hfac : 8 * S.C / (16 * S.C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hC_pos])
        calc _ ≤ 2 * S.C * (2 * (ε / (16 * S.C + 1)) * (2 * t)) := h2
          _ = (8 * S.C / (16 * S.C + 1)) * (ε * t) := by ring
          _ ≤ 1 * (ε * t) := mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = ε * t := one_mul _
      have hdf_eq : df = S.branch q ⟨S.n, Nat.lt_succ_self S.n⟩ - S.branch p ⟨S.n, Nat.lt_succ_self S.n⟩ := by
        dsimp only [df, x₀]
        rw [show z_lift + S.branch p ⟨0, Nat.zero_lt_succ S.n⟩ + dp = z_lift + S.branch q ⟨0, Nat.zero_lt_succ S.n⟩ by
          dsimp only [dp]; abel, hq_orb ⟨S.n, Nat.lt_succ_self S.n⟩, hp_orb ⟨S.n, Nat.lt_succ_self S.n⟩]
        abel
      have hdf_u : uCoord S.E₀ S.Y₀ df = 0 := by
        rw [hdf_eq, show S.branch q ⟨S.n, Nat.lt_succ_self S.n⟩ - S.branch p ⟨S.n, Nat.lt_succ_self S.n⟩ =
          (S.branch q ⟨S.n, Nat.lt_succ_self S.n⟩ + Δ) - (S.branch p ⟨S.n, Nat.lt_succ_self S.n⟩ + Δ) by abel,
          uCoord_sub, hq_un, hp_un]; simp [q]
      have hlin_u : uCoord S.E₀ S.Y₀ (df - matApp M dp) = -(uCoord S.E₀ S.Y₀ dp * a11 + t * a12) := by
        rw [uCoord_sub S.E₀ S.Y₀ df (matApp M dp), hdf_u]
        have hMdp : matApp M dp = uCoord S.E₀ S.Y₀ dp • matApp M S.E₀ + t • matApp M S.Y₀ := by
          conv_lhs => rw [hdp_eq]
          rw [matApp_add, matApp_smul, matApp_smul]
        rw [hMdp, uCoord_add, uCoord_smul, uCoord_smul]
        dsimp only [a11, a12]; ring
      rw [hlin_u, abs_neg] at hrem_u
      have htri : |t * a12| ≤ |uCoord S.E₀ S.Y₀ dp * a11| + |uCoord S.E₀ S.Y₀ dp * a11 + t * a12| := by
        have h := abs_add_le (uCoord S.E₀ S.Y₀ dp * a11 + t * a12) (-(uCoord S.E₀ S.Y₀ dp * a11))
        rw [show (uCoord S.E₀ S.Y₀ dp * a11 + t * a12) + -(uCoord S.E₀ S.Y₀ dp * a11) = t * a12 by ring,
          abs_neg] at h
        linarith only [h]
      rw [abs_mul, abs_mul, abs_of_pos ht_pos] at htri
      have h1 : |uCoord S.E₀ S.Y₀ dp| * |a11| ≤ (1 / 8 : ℝ) * t * |a11| :=
        mul_le_mul_of_nonneg_right hdu_le (abs_nonneg _)
      have h2 : t * |a12| ≤ t * ((1 / 8 : ℝ) * |a11| + ε) := by linarith only [htri, h1, hrem_u]
      exact le_of_mul_le_mul_left h2 ht_pos
    by_contra hlt; push Not at hlt
    have := hε2 ((|a12| - (1 / 8 : ℝ) * |a11|) / 2) (by linarith only [hlt])
    linarith only [this, hlt]
  -- Part 3: Deduce `2 < |M.trace| = |a11 + a22|`
  have htr_gt2 : 2 < |M.trace| := by
    rw [← hMtr]
    have ha11_pos : 0 < |a11| := by linarith only [hcurve1.1]
    have ha11_ne : a11 ≠ 0 := abs_pos.mp ha11_pos
    have ha22_eq : a22 = a11⁻¹ + (a12 * a21) * a11⁻¹ := by
      have h1 : a11 * a22 = 1 + a12 * a21 := by linarith only [hMdet']
      calc a22 = a11⁻¹ * (a11 * a22) := by rw [← mul_assoc, inv_mul_cancel₀ ha11_ne, one_mul]
        _ = a11⁻¹ * (1 + a12 * a21) := by rw [h1]
        _ = a11⁻¹ + (a12 * a21) * a11⁻¹ := by ring
    have ha22_le : |a22| ≤ (1 / 8 : ℝ) + (1 / 64 : ℝ) * |a11| := by
      rw [ha22_eq]
      have hinv : |a11|⁻¹ ≤ 1 / 8 := by
        rw [one_div, inv_le_inv₀ ha11_pos (by norm_num)]; exact hcurve1.1
      have hprod : |a12 * a21| * |a11|⁻¹ ≤ (1 / 64 : ℝ) * |a11| := by
        rw [abs_mul]
        calc |a12| * |a21| * |a11|⁻¹
            ≤ ((1 / 8 : ℝ) * |a11|) * ((1 / 8 : ℝ) * |a11|) * |a11|⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul ha12_le hcurve1.2 (abs_nonneg _) (by positivity))
                (inv_nonneg.mpr ha11_pos.le)
          _ = (1 / 64 : ℝ) * |a11| := by field_simp [ha11_pos.ne']; ring
      calc |a11⁻¹ + a12 * a21 * a11⁻¹| ≤ |a11⁻¹| + |a12 * a21 * a11⁻¹| := abs_add_le _ _
        _ = |a11|⁻¹ + |a12 * a21| * |a11|⁻¹ := by rw [abs_inv, abs_mul, abs_inv]
        _ ≤ (1 / 8 : ℝ) + (1 / 64 : ℝ) * |a11| := add_le_add hinv hprod
    have htri : |a11| - |a22| ≤ |a11 + a22| := by
      have := abs_add_le (a11 + a22) (-a22)
      rw [add_neg_cancel_right, abs_neg] at this; linarith only [this]
    linarith only [htri, ha22_le, hcurve1.1]
  exact ⟨hMtr, hMdet', hcurve1.1, hcurve1.2, ha12_le, htr_gt2⟩

/-- **Hyperbolic Saddle Corollary**: the periodic orbit `S.p_lift` has `2 < |tr DF^n(p_lift)|`. -/
theorem saddle_trace_gt_two {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N) :
    2 < |(scheduleLiftDerivIter A d S.P.i₀.val S.n S.p_lift).trace| := by
  rw [S.hp_lift_def]
  exact (block_cone_matrix_bounds S S.hp_star_box.1 S.hp_star_box.2).2.2.2.2.2

/-! ### 2. Forward unstable & backward stable cone invariance and `1/49`-slope contraction -/

lemma cone_step_expansion_and_slope {a11 a12 a21 a22 : ℝ}
    (hdet : a11 * a22 - a12 * a21 = 1) (ha11 : 8 ≤ |a11|)
    (ha21 : |a21| ≤ (1 / 8 : ℝ) * |a11|) (ha12 : |a12| ≤ (1 / 8 : ℝ) * |a11|) :
    -- (1) Forward unstable cone `|s| ≤ |u|` expands `|u'| ≥ 7 * |u|` and contracts slope into `[-1/2, 1/2]`
    (∀ u s : ℝ, |s| ≤ |u| →
      7 * |u| ≤ |a11 * u + a12 * s| ∧ |a21 * u + a22 * s| ≤ (1 / 2 : ℝ) * |a11 * u + a12 * s|) ∧
    -- (2) Forward slope map `m ↦ (a21 + a22 * m) / (a11 + a12 * m)` is `(1/49)`-Lipschitz on `[-1/2, 1/2]`
    (∀ m₁ m₂ : ℝ, |m₁| ≤ 1 / 2 → |m₂| ≤ 1 / 2 →
      |(a21 + a22 * m₁) / (a11 + a12 * m₁) - (a21 + a22 * m₂) / (a11 + a12 * m₂)| ≤
        (1 / 49 : ℝ) * |m₁ - m₂|) ∧
    -- (3) Backward stable cone `|u'| ≤ |s'|` expands `|s| ≥ 7 * |s'|` and contracts slope into `[-1/2, 1/2]`
    (∀ u' s' : ℝ, |u'| ≤ |s'| →
      7 * |s'| ≤ |a11 * s' - a21 * u'| ∧ |a22 * u' - a12 * s'| ≤ (1 / 2 : ℝ) * |a11 * s' - a21 * u'|) ∧
    -- (4) Backward slope map `m' ↦ (-a12 + a22 * m') / (a11 - a21 * m')` is `(1/49)`-Lipschitz on `[-1/2, 1/2]`
    (∀ m₁ m₂ : ℝ, |m₁| ≤ 1 / 2 → |m₂| ≤ 1 / 2 →
      |(-a12 + a22 * m₁) / (a11 - a21 * m₁) - (-a12 + a22 * m₂) / (a11 - a21 * m₂)| ≤
        (1 / 49 : ℝ) * |m₁ - m₂|) := by
  have ha11_pos : 0 < |a11| := by linarith only [ha11]
  have ha11_ne : a11 ≠ 0 := abs_pos.mp ha11_pos
  have ha22_le : |a22| ≤ (1 / 8 : ℝ) + (1 / 64 : ℝ) * |a11| := by
    have h1 : a11 * a22 = 1 + a12 * a21 := by linarith only [hdet]
    have ha22_eq : a22 = a11⁻¹ + (a12 * a21) * a11⁻¹ := by
      calc a22 = a11⁻¹ * (a11 * a22) := by rw [← mul_assoc, inv_mul_cancel₀ ha11_ne, one_mul]
        _ = a11⁻¹ * (1 + a12 * a21) := by rw [h1]
        _ = a11⁻¹ + (a12 * a21) * a11⁻¹ := by ring
    rw [ha22_eq]
    have hinv : |a11|⁻¹ ≤ 1 / 8 := by
      rw [one_div, inv_le_inv₀ ha11_pos (by norm_num)]; exact ha11
    have hprod : |a12 * a21| * |a11|⁻¹ ≤ (1 / 64 : ℝ) * |a11| := by
      rw [abs_mul]
      calc |a12| * |a21| * |a11|⁻¹
          ≤ ((1 / 8 : ℝ) * |a11|) * ((1 / 8 : ℝ) * |a11|) * |a11|⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul ha12 ha21 (abs_nonneg _) (by positivity))
              (inv_nonneg.mpr ha11_pos.le)
        _ = (1 / 64 : ℝ) * |a11| := by field_simp [ha11_pos.ne']; ring
    calc |a11⁻¹ + a12 * a21 * a11⁻¹| ≤ |a11⁻¹| + |a12 * a21 * a11⁻¹| := abs_add_le _ _
      _ = |a11|⁻¹ + |a12 * a21| * |a11|⁻¹ := by rw [abs_inv, abs_mul, abs_inv]
      _ ≤ (1 / 8 : ℝ) + (1 / 64 : ℝ) * |a11| := add_le_add hinv hprod
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u s hsu
    have h1 : |a12 * s| ≤ (1 / 8 : ℝ) * |a11| * |u| := by
      rw [abs_mul]; exact mul_le_mul ha12 hsu (abs_nonneg _) (by positivity)
    have hlo : (7 / 8 : ℝ) * |a11| * |u| ≤ |a11 * u + a12 * s| := by
      have htr : |a11 * u| - |a12 * s| ≤ |a11 * u + a12 * s| := by
        have := abs_add_le (a11 * u + a12 * s) (-(a12 * s))
        rw [add_neg_cancel_right, abs_neg] at this; linarith only [this]
      rw [abs_mul] at htr; linarith only [htr, h1]
    have hhi : |a21 * u + a22 * s| ≤ (1 / 4 : ℝ) * |a11| * |u| := by
      have h21 : |a21 * u| ≤ (1 / 8 : ℝ) * |a11| * |u| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha21 (abs_nonneg _)
      have h22 : |a22 * s| ≤ (1 / 8 : ℝ) * |u| + (1 / 64 : ℝ) * |a11| * |u| := by
        rw [abs_mul]
        exact (mul_le_mul ha22_le hsu (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htr := abs_add_le (a21 * u) (a22 * s)
      have h8u : (1 / 8 : ℝ) * |u| ≤ (1 / 64 : ℝ) * |a11| * |u| := by nlinarith only [ha11, abs_nonneg u]
      have hpos : 0 ≤ |a11| * |u| := by positivity
      linarith only [htr, h21, h22, h8u, hpos]
    exact ⟨by nlinarith only [hlo, ha11, abs_nonneg u], by nlinarith only [hlo, hhi, ha11, abs_nonneg u]⟩
  · intro m₁ m₂ hm₁ hm₂
    have hd1 : 7 ≤ |a11 + a12 * m₁| := by
      have h1 : |a12 * m₁| ≤ (1 / 16 : ℝ) * |a11| := by
        rw [abs_mul]; exact (mul_le_mul ha12 hm₁ (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htr : |a11| - |a12 * m₁| ≤ |a11 + a12 * m₁| := by
        have := abs_add_le (a11 + a12 * m₁) (-(a12 * m₁))
        rw [add_neg_cancel_right, abs_neg] at this; linarith only [this]
      linarith only [htr, h1, ha11]
    have hd2 : 7 ≤ |a11 + a12 * m₂| := by
      have h1 : |a12 * m₂| ≤ (1 / 16 : ℝ) * |a11| := by
        rw [abs_mul]; exact (mul_le_mul ha12 hm₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htr : |a11| - |a12 * m₂| ≤ |a11 + a12 * m₂| := by
        have := abs_add_le (a11 + a12 * m₂) (-(a12 * m₂))
        rw [add_neg_cancel_right, abs_neg] at this; linarith only [this]
      linarith only [htr, h1, ha11]
    have hne1 : a11 + a12 * m₁ ≠ 0 := abs_pos.mp (by linarith only [hd1])
    have hne2 : a11 + a12 * m₂ ≠ 0 := abs_pos.mp (by linarith only [hd2])
    have heq : (a21 + a22 * m₁) / (a11 + a12 * m₁) - (a21 + a22 * m₂) / (a11 + a12 * m₂) =
        (m₁ - m₂) / ((a11 + a12 * m₁) * (a11 + a12 * m₂)) := by
      rw [div_sub_div _ _ hne1 hne2]; congr 1
      calc (a21 + a22 * m₁) * (a11 + a12 * m₂) - (a11 + a12 * m₁) * (a21 + a22 * m₂)
          = (a11 * a22 - a12 * a21) * (m₁ - m₂) := by ring
        _ = m₁ - m₂ := by rw [hdet, one_mul]
    rw [heq, abs_div, abs_mul, div_eq_inv_mul]
    have h49 : (|a11 + a12 * m₁| * |a11 + a12 * m₂|)⁻¹ ≤ 1 / 49 := by
      rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; nlinarith only [hd1, hd2]
    exact mul_le_mul_of_nonneg_right h49 (abs_nonneg _)
  · intro u' s' hus
    have h1 : |a21 * u'| ≤ (1 / 8 : ℝ) * |a11| * |s'| := by
      rw [abs_mul]; exact mul_le_mul ha21 hus (abs_nonneg _) (by positivity)
    have hlo : (7 / 8 : ℝ) * |a11| * |s'| ≤ |a11 * s' - a21 * u'| := by
      have htr : |a11 * s'| - |a21 * u'| ≤ |a11 * s' - a21 * u'| := by
        have := abs_add_le (a11 * s' - a21 * u') (a21 * u')
        rw [sub_add_cancel] at this; linarith only [this]
      rw [abs_mul] at htr; linarith only [htr, h1]
    have hhi : |a22 * u' - a12 * s'| ≤ (1 / 4 : ℝ) * |a11| * |s'| := by
      have h12 : |a12 * s'| ≤ (1 / 8 : ℝ) * |a11| * |s'| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha12 (abs_nonneg _)
      have h22 : |a22 * u'| ≤ (1 / 8 : ℝ) * |s'| + (1 / 64 : ℝ) * |a11| * |s'| := by
        rw [abs_mul]
        exact (mul_le_mul ha22_le hus (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htr := abs_sub (a22 * u') (a12 * s')
      have h8s : (1 / 8 : ℝ) * |s'| ≤ (1 / 64 : ℝ) * |a11| * |s'| := by nlinarith only [ha11, abs_nonneg s']
      have hpos : 0 ≤ |a11| * |s'| := by positivity
      linarith only [htr, h12, h22, h8s, hpos]
    exact ⟨by nlinarith only [hlo, ha11, abs_nonneg s'], by nlinarith only [hlo, hhi, ha11, abs_nonneg s']⟩
  · intro m₁ m₂ hm₁ hm₂
    have hd1 : 7 ≤ |a11 - a21 * m₁| := by
      have h1 : |a21 * m₁| ≤ (1 / 16 : ℝ) * |a11| := by
        rw [abs_mul]; exact (mul_le_mul ha21 hm₁ (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htr : |a11| - |a21 * m₁| ≤ |a11 - a21 * m₁| := by
        have := abs_add_le (a11 - a21 * m₁) (a21 * m₁)
        rw [sub_add_cancel] at this; linarith only [this]
      linarith only [htr, h1, ha11]
    have hd2 : 7 ≤ |a11 - a21 * m₂| := by
      have h1 : |a21 * m₂| ≤ (1 / 16 : ℝ) * |a11| := by
        rw [abs_mul]; exact (mul_le_mul ha21 hm₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htr : |a11| - |a21 * m₂| ≤ |a11 - a21 * m₂| := by
        have := abs_add_le (a11 - a21 * m₂) (a21 * m₂)
        rw [sub_add_cancel] at this; linarith only [this]
      linarith only [htr, h1, ha11]
    have hne1 : a11 - a21 * m₁ ≠ 0 := abs_pos.mp (by linarith only [hd1])
    have hne2 : a11 - a21 * m₂ ≠ 0 := abs_pos.mp (by linarith only [hd2])
    have heq : (-a12 + a22 * m₁) / (a11 - a21 * m₁) - (-a12 + a22 * m₂) / (a11 - a21 * m₂) =
        (m₁ - m₂) / ((a11 - a21 * m₁) * (a11 - a21 * m₂)) := by
      rw [div_sub_div _ _ hne1 hne2]; congr 1
      calc (-a12 + a22 * m₁) * (a11 - a21 * m₂) - (a11 - a21 * m₁) * (-a12 + a22 * m₂)
          = (a11 * a22 - a12 * a21) * (m₁ - m₂) := by ring
        _ = m₁ - m₂ := by rw [hdet, one_mul]
    rw [heq, abs_div, abs_mul, div_eq_inv_mul]
    have h49 : (|a11 - a21 * m₁| * |a11 - a21 * m₂|)⁻¹ ≤ 1 / 49 := by
      rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; nlinarith only [hd1, hd2]
    exact mul_le_mul_of_nonneg_right h49 (abs_nonneg _)

/-! ### 3. Universal coboundary telescoping theorem (`R09` & `R24`) -/

private lemma geom_sum_tail_le {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (N : ℕ) :
    ∑ j ∈ Finset.range N, C * Real.exp (-c * (j : ℝ)) ≤ C / (1 - Real.exp (-c)) := by
  have hr_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hden : 0 < 1 - Real.exp (-c) := by linarith only [hr_lt1]
  have hrew : ∀ j : ℕ, C * Real.exp (-c * (j : ℝ)) = C * (Real.exp (-c)) ^ j := fun j => by
    rw [← Real.exp_natCast_mul]; congr 2; ring
  simp_rw [hrew, ← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range N, (Real.exp (-c)) ^ j ≤ (1 - Real.exp (-c))⁻¹ := by
    rw [geom_sum_eq hr_lt1.ne, show ((Real.exp (-c)) ^ N - 1) / (Real.exp (-c) - 1) =
        (1 - (Real.exp (-c)) ^ N) / (1 - Real.exp (-c)) by
      have h1 : Real.exp (-c) - 1 = -(1 - Real.exp (-c)) := by ring
      rw [h1, div_neg, ← neg_div, neg_sub]]
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (by linarith [pow_nonneg (Real.exp_nonneg (-c)) N])
  exact (mul_le_mul_of_nonneg_left hgeom hC).trans_eq (div_eq_mul_inv C _).symm

/-- **Universal Non-Coboundary Telescoping Theorem (`R09` L154 & `R24` L138)**:
Suppose `obs = H ∘ F - H` a.e. on an a.e.-invariant measurable regular set `X` (`0 < area X`),
and let `T` be the strictly invariant asymptotic full set for `(1_X, H)` avoiding the coboundary
and invariance failure sets. If `obs` satisfies uniform exponential comparison along
`S : RepeatedClosingSetup A d (X ∩ T) Tᶜ`, then the periodic saddle sum vanishes:
`∑ j ∈ Finset.range S.n, obs ((scheduleMap A d)^[j] p) = 0`. -/
theorem periodic_sum_eq_zero_of_exp_comparison {A : ℝ} {d : SineSchedule}
    {X T : Set (Fin d.period × RadianTorus)}
    {obs H : (Fin d.period × RadianTorus) → ℝ} {r : ℕ → ℕ}
    (hT_fwd : ∀ z, scheduleMap A d z ∈ T ↔ z ∈ T)
    (hT_bwd : ∀ z, scheduleInvMap A d z ∈ T ↔ z ∈ T)
    (hT_Xinv : ∀ z ∈ T, z ∈ X ↔ scheduleMap A d z ∈ X)
    (hT_cob : ∀ z ∈ T, z ∈ X → obs z = H (scheduleMap A d z) - H z)
    (hT_asym_fwd : ∀ {w z}, w ∈ T → z ∈ T → w.1 = z.1 →
      (∃ C β : ℝ, 0 < β ∧ ∀ k : ℕ, dist ((scheduleMap A d)^[k] w).2 ((scheduleMap A d)^[k] z).2 ≤ C * Real.exp (-β * (k : ℝ))) →
      Tendsto (fun l => H ((scheduleMap A d)^[r l] w) - H ((scheduleMap A d)^[r l] z)) atTop (𝓝 0))
    (hT_asym_bwd : ∀ {w z}, w ∈ T → z ∈ T → w.1 = z.1 →
      (∃ C β : ℝ, 0 < β ∧ ∀ k : ℕ, dist ((scheduleInvMap A d)^[k] w).2 ((scheduleInvMap A d)^[k] z).2 ≤ C * Real.exp (-β * (k : ℝ))) →
      Tendsto (fun l => X.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] w) -
        X.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] z)) atTop (𝓝 0) ∧
      Tendsto (fun l => H ((scheduleInvMap A d)^[r l] w) - H ((scheduleInvMap A d)^[r l] z)) atTop (𝓝 0))
    (S : RepeatedClosingSetup A d (X ∩ T) Tᶜ)
    {C_o c_o : ℝ} (hCo : 0 ≤ C_o) (hco : 0 < c_o)
    (hpast : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ,
      |obs ((scheduleInvMap A d)^[k] (S.P.i₀, radianLiftProj (S.w_lift M))) -
        obs ((scheduleInvMap A d)^[k] S.z)| ≤ C_o * Real.exp (-c_o * (k : ℝ)))
    (hmid : ∀ M : ℕ, 1 ≤ M → ∀ j : ℕ, j < M * S.n →
      |obs ((scheduleMap A d)^[j] (S.P.i₀, radianLiftProj (S.w_lift M))) -
        obs ((scheduleMap A d)^[j] (S.P.i₀, radianLiftProj S.p_lift))| ≤
        C_o * Real.exp (-c_o * ((min j (M * S.n - j) : ℕ) : ℝ)))
    (hfut : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ,
      |obs ((scheduleMap A d)^[M * S.n + k] (S.P.i₀, radianLiftProj (S.w_lift M))) -
        obs ((scheduleMap A d)^[k] S.z)| ≤ C_o * Real.exp (-c_o * (k : ℝ))) :
    ∑ j ∈ Finset.range S.n, obs ((scheduleMap A d)^[j] (S.P.i₀, radianLiftProj S.p_lift)) = 0 := by
  have hT_iter_fwd : ∀ {y}, y ∈ T → ∀ k : ℕ, (scheduleMap A d)^[k] y ∈ T := fun hy k => by
    induction k with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hT_fwd _).mpr ih
  have hT_iter_bwd : ∀ {y}, y ∈ T → ∀ k : ℕ, (scheduleInvMap A d)^[k] y ∈ T := fun hy k => by
    induction k with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hT_bwd _).mpr ih
  have hX_iter_fwd : ∀ {y}, y ∈ T → ∀ k : ℕ, (scheduleMap A d)^[k] y ∈ X ↔ y ∈ X := fun hy k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hT_Xinv _ (hT_iter_fwd hy k)]; exact ih
  have hX_iter_bwd : ∀ {y}, y ∈ T → ∀ k : ℕ, (scheduleInvMap A d)^[k] y ∈ X ↔ y ∈ X := fun hy k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk := hT_iter_bwd hy (k + 1)
      rw [Function.iterate_succ_apply'] at hk
      rw [hT_Xinv _ hk, R08.scheduleMap_scheduleInvMap]; exact ih
  have hcob_fwd : ∀ {y}, y ∈ T → y ∈ X → ∀ N : ℕ,
      H ((scheduleMap A d)^[N] y) - H y = ∑ j ∈ Finset.range N, obs ((scheduleMap A d)^[j] y) := fun {y} hyT hyX N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply']
      have hstep := hT_cob ((scheduleMap A d)^[N] y) (hT_iter_fwd hyT N) ((hX_iter_fwd hyT N).mpr hyX)
      linarith only [hstep]
  have hcob_bwd : ∀ {y}, y ∈ T → y ∈ X → ∀ N : ℕ,
      H y - H ((scheduleInvMap A d)^[N] y) = ∑ j ∈ Finset.range N, obs ((scheduleInvMap A d)^[j + 1] y) := fun {y} hyT hyX N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply']
      have h1 := hT_cob ((scheduleInvMap A d)^[N + 1] y) (hT_iter_bwd hyT (N + 1)) ((hX_iter_bwd hyT (N + 1)).mpr hyX)
      rw [Function.iterate_succ_apply', R08.scheduleMap_scheduleInvMap] at h1
      linarith only [h1]
  set p_tor := (S.P.i₀, radianLiftProj S.p_lift)
  have hp_per_map : (scheduleMap A d)^[S.n] p_tor = p_tor := by
    dsimp only [p_tor]
    rw [scheduleLiftIter_proj A d S.P.i₀ S.n S.p_lift, S.hp_per]
    refine Prod.ext (Fin.ext ?_) ?_
    · dsimp only
      obtain ⟨q, hq⟩ := S.hn_per
      rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt S.P.i₀.isLt]
    · ext
      · dsimp only [radianLiftProj, Prod.fst_add]
        rw [QuotientAddGroup.eq]; refine ⟨-S.k_q, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
      · dsimp only [radianLiftProj, Prod.snd_add]
        rw [QuotientAddGroup.eq]; refine ⟨-S.k_p, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
  set B_tail : ℝ := C_o / (1 - Real.exp (-c_o))
  have hden_pos : 0 < 1 - Real.exp (-c_o) := by
    have : Real.exp (-c_o) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hco); linarith
  have hBt_nn : 0 ≤ B_tail := div_nonneg hCo hden_pos.le
  set S_per : ℝ := ∑ j ∈ Finset.range S.n, obs ((scheduleMap A d)^[j] p_tor)
  -- For EVERY `M ≥ 1`, `M * |S_per| ≤ 4 * B_tail`
  have hM_bd : ∀ M : ℕ, 1 ≤ M → (M : ℝ) * |S_per| ≤ 4 * B_tail := by
    intro M hM
    set w := (S.P.i₀, radianLiftProj (S.w_lift M))
    have hwT : w ∈ T := Classical.not_not.mp (S.hw_not_N M hM)
    have hzT : S.z ∈ T := S.hz_X.2
    have hzX : S.z ∈ X := S.hz_X.1
    have hw_sh : w.1 = S.z.1 := (S.P.hsh S.z S.hz_P).symm
    -- Past asymptoticity gives `w ∈ X` and `|H w - H S.z| ≤ B_tail`
    obtain ⟨hX_lim, hH_past_lim⟩ := hT_asym_bwd hwT hzT hw_sh ⟨S.C_sh, S.β_sh, S.hβ_sh, S.hshad_past M hM⟩
    have hwX : w ∈ X := by
      have hconst : (fun l => X.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] w) -
          X.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] S.z)) =
          fun _ => X.indicator (fun _ => (1 : ℝ)) w - 1 := funext fun l => by
        have h1 : X.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] w) =
            X.indicator (fun _ => (1 : ℝ)) w := by
          by_cases hw_in : w ∈ X
          · rw [Set.indicator_of_mem ((hX_iter_bwd hwT (r l)).mpr hw_in), Set.indicator_of_mem hw_in]
          · rw [Set.indicator_of_notMem (mt (hX_iter_bwd hwT (r l)).mp hw_in), Set.indicator_of_notMem hw_in]
        have h2 : X.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] S.z) = 1 :=
          Set.indicator_of_mem ((hX_iter_bwd hzT (r l)).mpr hzX) _
        rw [h1, h2]
      rw [hconst] at hX_lim
      have h0 : X.indicator (fun _ => (1 : ℝ)) w - 1 = 0 := tendsto_nhds_unique tendsto_const_nhds hX_lim
      by_contra hnw; rw [Set.indicator_of_notMem hnw] at h0; norm_num at h0
    have hHw_past : |H w - H S.z| ≤ B_tail := by
      have hlim_sub : Tendsto (fun l => (H w - H S.z) - (H ((scheduleInvMap A d)^[r l] w) - H ((scheduleInvMap A d)^[r l] S.z)))
          atTop (𝓝 (H w - H S.z)) := by
        simpa using tendsto_const_nhds.sub hH_past_lim
      refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim_sub) (Eventually.of_forall fun l => ?_)
      have htel : (H w - H S.z) - (H ((scheduleInvMap A d)^[r l] w) - H ((scheduleInvMap A d)^[r l] S.z)) =
          ∑ j ∈ Finset.range (r l), (obs ((scheduleInvMap A d)^[j + 1] w) - obs ((scheduleInvMap A d)^[j + 1] S.z)) := by
        rw [Finset.sum_sub_distrib, ← hcob_bwd hwT hwX (r l), ← hcob_bwd hzT hzX (r l)]; ring
      dsimp only [Function.comp_apply]
      rw [htel]
      calc |∑ j ∈ Finset.range (r l), _| ≤ ∑ j ∈ Finset.range (r l), |obs ((scheduleInvMap A d)^[j + 1] w) - obs ((scheduleInvMap A d)^[j + 1] S.z)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (r l), C_o * Real.exp (-c_o * ((j + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun j _ => hpast M hM (j + 1)
        _ ≤ ∑ j ∈ Finset.range (r l), C_o * Real.exp (-c_o * (j : ℝ)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by push_cast; linarith only [hco])) hCo
        _ ≤ B_tail := geom_sum_tail_le hCo hco (r l)
    -- Future asymptoticity at `w_N = F^{M*n} w` gives `|H w_N - H S.z| ≤ B_tail`
    set w_N := (scheduleMap A d)^[M * S.n] w
    have hwN_T : w_N ∈ T := hT_iter_fwd hwT (M * S.n)
    have hwN_X : w_N ∈ X := (hX_iter_fwd hwT (M * S.n)).mpr hwX
    have hwN_sh : w_N.1 = S.z.1 := by
      obtain ⟨s_M, _, hS_eq⟩ := S.hw_end_on_S M hM
      rw [show w_N = (S.P.i₀, radianLiftProj (borelProjGamma A d S.P.m S.z s_M)) from hS_eq]
      exact (S.P.hsh S.z S.hz_P).symm
    have hfut_sh : ∀ k : ℕ, dist ((scheduleMap A d)^[k] w_N).2 ((scheduleMap A d)^[k] S.z).2 ≤
        S.C_sh * Real.exp (-S.β_sh * (k : ℝ)) := fun k => by
      dsimp only [w_N]; rw [← Function.iterate_add_apply, add_comm]; exact S.hshad_fut M hM k
    have hH_fut_lim := hT_asym_fwd hwN_T hzT hwN_sh ⟨S.C_sh, S.β_sh, S.hβ_sh, hfut_sh⟩
    have hHw_fut : |H w_N - H S.z| ≤ B_tail := by
      have hlim_sub : Tendsto (fun l => (H ((scheduleMap A d)^[r l] w_N) - H ((scheduleMap A d)^[r l] S.z)) - (H w_N - H S.z))
          atTop (𝓝 (0 - (H w_N - H S.z))) := hH_fut_lim.sub tendsto_const_nhds
      have hlim_abs : Tendsto (fun l => |(H ((scheduleMap A d)^[r l] w_N) - H ((scheduleMap A d)^[r l] S.z)) - (H w_N - H S.z)|)
          atTop (𝓝 |H w_N - H S.z|) := by
        have h := continuous_abs.continuousAt.tendsto.comp hlim_sub
        rw [zero_sub, abs_neg] at h
        exact h
      refine le_of_tendsto hlim_abs (Eventually.of_forall fun l => ?_)
      have htel : (H ((scheduleMap A d)^[r l] w_N) - H ((scheduleMap A d)^[r l] S.z)) - (H w_N - H S.z) =
          ∑ j ∈ Finset.range (r l), (obs ((scheduleMap A d)^[j] w_N) - obs ((scheduleMap A d)^[j] S.z)) := by
        rw [Finset.sum_sub_distrib, ← hcob_fwd hwN_T hwN_X (r l), ← hcob_fwd hzT hzX (r l)]; ring
      rw [htel]
      calc |∑ j ∈ Finset.range (r l), _| ≤ ∑ j ∈ Finset.range (r l), |obs ((scheduleMap A d)^[j] w_N) - obs ((scheduleMap A d)^[j] S.z)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (r l), C_o * Real.exp (-c_o * (j : ℝ)) := Finset.sum_le_sum fun j _ => by
            dsimp only [w_N]; rw [← Function.iterate_add_apply, add_comm]; exact hfut M hM j
        _ ≤ B_tail := geom_sum_tail_le hCo hco (r l)
    -- Middle sum equals `M * S_per` up to `2 * B_tail`
    have hper_sum : ∀ k : ℕ, ∑ j ∈ Finset.range (k * S.n), obs ((scheduleMap A d)^[j] p_tor) = (k : ℝ) * S_per := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show (k + 1) * S.n = k * S.n + S.n by ring, Finset.sum_range_add, ih]
        have hblk : ∑ x ∈ Finset.range S.n, obs ((scheduleMap A d)^[k * S.n + x] p_tor) = S_per := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_comm, Function.iterate_add_apply, mul_comm k S.n, Function.iterate_mul,
            Function.IsFixedPt.iterate hp_per_map k]
        rw [hblk]; push_cast; ring
    have hmid_err : |∑ j ∈ Finset.range (M * S.n), (obs ((scheduleMap A d)^[j] w) - obs ((scheduleMap A d)^[j] p_tor))| ≤
        2 * B_tail := by
      calc |∑ j ∈ Finset.range (M * S.n), _|
          ≤ ∑ j ∈ Finset.range (M * S.n), |obs ((scheduleMap A d)^[j] w) - obs ((scheduleMap A d)^[j] p_tor)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (M * S.n), C_o * Real.exp (-c_o * ((min j (M * S.n - j) : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun j hj => hmid M hM j (Finset.mem_range.mp hj)
        _ ≤ ∑ j ∈ Finset.range (M * S.n), (C_o * Real.exp (-c_o * (j : ℝ)) + C_o * Real.exp (-c_o * ((M * S.n - j : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun j _ => by
              rcases le_total j (M * S.n - j) with hle | hge
              · rw [Nat.min_eq_left hle]; linarith [mul_nonneg hCo (Real.exp_nonneg (-c_o * ((M * S.n - j : ℕ) : ℝ)))]
              · rw [Nat.min_eq_right hge]; linarith [mul_nonneg hCo (Real.exp_nonneg (-c_o * (j : ℝ)))]
        _ = (∑ j ∈ Finset.range (M * S.n), C_o * Real.exp (-c_o * (j : ℝ))) +
            (∑ j ∈ Finset.range (M * S.n), C_o * Real.exp (-c_o * ((M * S.n - j : ℕ) : ℝ))) := Finset.sum_add_distrib
        _ ≤ B_tail + B_tail := by
            refine add_le_add (geom_sum_tail_le hCo hco (M * S.n)) ?_
            have hrev : ∑ j ∈ Finset.range (M * S.n), C_o * Real.exp (-c_o * ((M * S.n - j : ℕ) : ℝ)) ≤
                ∑ j ∈ Finset.range (M * S.n), C_o * Real.exp (-c_o * ((M * S.n - 1 - j : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by
                  have hlt : j < M * S.n := Finset.mem_range.mp hj
                  have hle : (M * S.n - 1 - j : ℕ) ≤ M * S.n - j := by omega
                  have hle' : ((M * S.n - 1 - j : ℕ) : ℝ) ≤ ((M * S.n - j : ℕ) : ℝ) := by exact_mod_cast hle
                  nlinarith only [hco, hle'])) hCo
            have hflip : ∑ j ∈ Finset.range (M * S.n), C_o * Real.exp (-c_o * ((M * S.n - 1 - j : ℕ) : ℝ)) =
                ∑ j ∈ Finset.range (M * S.n), C_o * Real.exp (-c_o * (j : ℝ)) :=
              Finset.sum_range_reflect (fun k => C_o * Real.exp (-c_o * (k : ℝ))) (M * S.n)
            exact (hrev.trans_eq hflip).trans (geom_sum_tail_le hCo hco (M * S.n))
        _ = 2 * B_tail := by ring
    have hdiff_H : |H w_N - H w| ≤ 2 * B_tail := by
      have hsp : H w_N - H w = (H w_N - H S.z) - (H w - H S.z) := by ring
      rw [hsp]; exact (abs_sub _ _).trans (by linarith only [hHw_fut, hHw_past])
    have hmid_eq : (M : ℝ) * S_per = (H w_N - H w) -
        ∑ j ∈ Finset.range (M * S.n), (obs ((scheduleMap A d)^[j] w) - obs ((scheduleMap A d)^[j] p_tor)) := by
      rw [Finset.sum_sub_distrib, hper_sum M, ← hcob_fwd hwT hwX (M * S.n)]; ring
    have habs_M : |(M : ℝ) * S_per| ≤ 4 * B_tail := by
      rw [hmid_eq]; exact (abs_sub _ _).trans (by linarith only [hdiff_H, hmid_err])
    rwa [abs_mul, Nat.abs_cast] at habs_M
  by_contra hne
  have hS_pos : 0 < |S_per| := abs_pos.mpr hne
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * B_tail / |S_per|)
  have hM1 : 1 ≤ max M 1 := le_max_right _ _
  have hbd := hM_bd (max M 1) hM1
  have hgt : 4 * B_tail < ((max M 1 : ℕ) : ℝ) * |S_per| := by
    have hle : (M : ℝ) ≤ ((max M 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left M 1
    have h1 := (div_lt_iff₀ hS_pos).mp hM
    nlinarith only [h1, hle, hS_pos]
  linarith only [hbd, hgt]

end SmallParameterStandardMap.Rigidity.R09
