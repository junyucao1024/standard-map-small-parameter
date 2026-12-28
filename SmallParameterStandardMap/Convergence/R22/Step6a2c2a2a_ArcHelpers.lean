module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2a1_ValleyFrame

@[expose] public section

/-!
# R22 Step 6a2c2a2a: Analytic Helpers for Row/Column Valley Arcs & Scalar Germs

Exports five modular lemmas consumed by `Step6a2c2a2b_RowColArcs.lean`:
1. `norm_F_C_ratio_and_diff`: holomorphicity & `≤ 2 * exp (2 * x)` bound for `exp (2 * x) * F_C_ratio e₀ (N t)`.
2. `scaled_N_close_to_e0`: `norm2C (exp (-x) • N t - ofReal2 e₀) ≤ exp (-0.008 * x)` on `Ω_R`.
3. `integrate_Z_in_to_valley_arc`: integrates `U_*⁻¹ B_z` into `Y_arc` approximation bounds.
4. `arc_thresholds`: eventual `x`-thresholds for `Step6a2c2a2b`.
5. `exact_row_speed_at_param`: exact row derivative identity `deriv Y_arc (param) = α • v`
   from `shifted_real_orbit_match` + `deriv_chain_blockCompCLM`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

lemma norm_F_C_ratio_and_diff {e₀ : ℝ × ℝ} {N_vec : ℂ → ℂ × ℂ} {Ω : Set ℂ} {x : ℝ}
    (he0 : norm2 e₀ = 1) (hx : 1000 ≤ x)
    (hN_diff : DifferentiableOn ℂ N_vec Ω)
    (hN_close : ∀ t ∈ Ω, norm2C ((Real.exp (-x) : ℂ) • N_vec t - ofReal2 e₀) ≤ Real.exp (-(8 / 1000 : ℝ) * x)) :
    DifferentiableOn ℂ (fun t => (Real.exp (2 * x) : ℂ) * F_C_ratio e₀ (N_vec t)) Ω ∧
    (∀ t ∈ Ω, ‖(Real.exp (2 * x) : ℂ) * F_C_ratio e₀ (N_vec t)‖ ≤ 2 * Real.exp (2 * x)) := by
  have he2 : e₀.1 ^ 2 + e₀.2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he0
    rwa [norm2, Real.sq_sqrt (normSq2_nonneg e₀), one_pow] at h
  have h12 : Real.exp (-(8 / 1000 : ℝ) * x) ≤ 1 / 2 := by
    have h := Real.add_one_le_exp ((8 / 1000 : ℝ) * x)
    rw [show -(8 / 1000 : ℝ) * x = -((8 / 1000 : ℝ) * x) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]
    linarith only [h, hx]
  have hcs : ∀ u : ℂ × ℂ,
      ‖(e₀.1 : ℂ) * u.1 + (e₀.2 : ℂ) * u.2‖ ≤ norm2C u ∧
      ‖Step3.det2C (ofReal2 e₀) u‖ ≤ norm2C u := fun u => by
    have hdot_sq : (‖(e₀.1 : ℂ) * u.1 + (e₀.2 : ℂ) * u.2‖) ^ 2 ≤ norm2C u ^ 2 := by
      have h1 : ‖(e₀.1 : ℂ) * u.1 + (e₀.2 : ℂ) * u.2‖ ≤ |e₀.1| * ‖u.1‖ + |e₀.2| * ‖u.2‖ := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact le_rfl
      have h2 : (|e₀.1| * ‖u.1‖ + |e₀.2| * ‖u.2‖) ^ 2 ≤ norm2C u ^ 2 := by
        rw [norm2C_sq]
        have hsq1 : |e₀.1| ^ 2 = e₀.1 ^ 2 := sq_abs _; have hsq2 : |e₀.2| ^ 2 = e₀.2 ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|e₀.1| * ‖u.2‖ - |e₀.2| * ‖u.1‖), he2, hsq1, hsq2]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hdet_sq : (‖Step3.det2C (ofReal2 e₀) u‖) ^ 2 ≤ norm2C u ^ 2 := by
      have h1 : ‖Step3.det2C (ofReal2 e₀) u‖ ≤ |e₀.1| * ‖u.2‖ + |e₀.2| * ‖u.1‖ := by
        unfold Step3.det2C ofReal2
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact le_rfl
      have h2 : (|e₀.1| * ‖u.2‖ + |e₀.2| * ‖u.1‖) ^ 2 ≤ norm2C u ^ 2 := by
        rw [norm2C_sq]
        have hsq1 : |e₀.1| ^ 2 = e₀.1 ^ 2 := sq_abs _; have hsq2 : |e₀.2| ^ 2 = e₀.2 ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|e₀.1| * ‖u.1‖ - |e₀.2| * ‖u.2‖), he2, hsq1, hsq2]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    exact ⟨le_of_sq_le_sq hdot_sq (norm2C_nonneg u), le_of_sq_le_sq hdet_sq (norm2C_nonneg u)⟩
  have hden_ge : ∀ t ∈ Ω, (1 / 2 : ℝ) ≤ ‖(e₀.1 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).1 +
      (e₀.2 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).2‖ := fun t ht => by
    let δ := (Real.exp (-x) : ℂ) • N_vec t - ofReal2 e₀
    have h1 : (e₀.1 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).1 +
        (e₀.2 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).2 - 1 =
        (e₀.1 : ℂ) * δ.1 + (e₀.2 : ℂ) * δ.2 := by
      have h1c : ((e₀.1 : ℂ) * (e₀.1 : ℂ) + (e₀.2 : ℂ) * (e₀.2 : ℂ)) = 1 := by
        have : ((e₀.1 ^ 2 + e₀.2 ^ 2 : ℝ) : ℂ) = 1 := by rw [he2]; simp
        simpa [sq] using this
      dsimp only [δ]; simp only [ofReal2, Prod.fst_sub, Prod.snd_sub]; linear_combination h1c
    have hbd := (hcs δ).1.trans (hN_close t ht)
    have hrev := norm_sub_norm_le 1 ((e₀.1 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).1 +
      (e₀.2 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).2)
    rw [norm_one, norm_sub_rev, h1] at hrev
    linarith only [hrev, hbd, h12]
  have hnum_le : ∀ t ∈ Ω, ‖Step3.det2C (ofReal2 e₀) ((Real.exp (-x) : ℂ) • N_vec t)‖ ≤ 1 := fun t ht => by
    let δ := (Real.exp (-x) : ℂ) • N_vec t - ofReal2 e₀
    have heq : Step3.det2C (ofReal2 e₀) ((Real.exp (-x) : ℂ) • N_vec t) = Step3.det2C (ofReal2 e₀) δ := by
      unfold Step3.det2C; simp only [δ, ofReal2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [heq]; exact ((hcs δ).2.trans (hN_close t ht)).trans (by linarith only [h12])
  have hex_ne : (Real.exp (-x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hden_ne : ∀ t ∈ Ω, (e₀.1 : ℂ) * (N_vec t).1 + (e₀.2 : ℂ) * (N_vec t).2 ≠ 0 := fun t ht h0 => by
    have h1 := hden_ge t ht
    have h2 : (e₀.1 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).1 +
        (e₀.2 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).2 =
        (Real.exp (-x) : ℂ) * ((e₀.1 : ℂ) * (N_vec t).1 + (e₀.2 : ℂ) * (N_vec t).2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [h2, h0, mul_zero, norm_zero] at h1; linarith only [h1]
  refine ⟨?_, fun t ht => ?_⟩
  · have h1 : DifferentiableOn ℂ (fun t => (N_vec t).1) Ω := differentiableOn_fst.comp hN_diff (mapsTo_image _ _)
    have h2 : DifferentiableOn ℂ (fun t => (N_vec t).2) Ω := differentiableOn_snd.comp hN_diff (mapsTo_image _ _)
    unfold F_C_ratio Step3.det2C ofReal2
    exact (differentiableOn_const _).mul
      ((((differentiableOn_const _).mul h2).sub ((differentiableOn_const _).mul h1)).div
        (((differentiableOn_const _).mul h1).add ((differentiableOn_const _).mul h2)) hden_ne)
  · rw [← F_C_ratio_smul hex_ne (N_vec t), norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold F_C_ratio; rw [norm_div]
    have hdiv : ‖Step3.det2C (ofReal2 e₀) ((Real.exp (-x) : ℂ) • N_vec t)‖ /
        ‖(e₀.1 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).1 + (e₀.2 : ℂ) * ((Real.exp (-x) : ℂ) • N_vec t).2‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [hden_ge t ht])]
      linarith only [hnum_le t ht, hden_ge t ht]
    have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (2 * x)).le
    linarith only [hmul]

lemma scaled_N_close_to_e0 {e_anc e₀ W_anc : ℝ × ℝ} {B_z N_v : ℂ × ℂ} {U_az u_poly : ℂ}
    {x C_Win : ℝ} (_hCWin : 1 ≤ C_Win) (hx1000 : 1000 ≤ x)
    (he_anc : norm2 e_anc = 1) (hdet_anc : det2 e_anc W_anc = 1)
    (he_diff : norm2 (e_anc - e₀) ≤ Real.exp (-(92 / 10000 : ℝ) * x))
    (hN_eq : (Real.exp (-x) : ℂ) • N_v =
      ((Step3.det2C (ofReal2 e_anc) B_z)⁻¹ • ofReal2 e_anc) +
      (((Real.exp (-2 * x) : ℂ) * (U_az + u_poly)) • B_z))
    (hU_bd : ‖(Real.exp (-2 * x) : ℂ) * U_az‖ ≤ Real.exp (-(85 / 10000 : ℝ) * x))
    (hup_bd : ‖(Real.exp (-2 * x) : ℂ) * u_poly‖ ≤ Real.exp (-(1 / 2 : ℝ) * x))
    (hBz_lip : norm2C (B_z - ofReal2 W_anc) ≤ Real.exp (-(1 / 2 : ℝ) * x))
    (hBz_bd : norm2C B_z ≤ C_Win * (2 + x) ^ C_Win + 1)
    (hx_poly : (C_Win * (2 + x) ^ C_Win + 1) * (Real.exp (-(85 / 10000 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x)) +
      2 * Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-(92 / 10000 : ℝ) * x) ≤ Real.exp (-(8 / 1000 : ℝ) * x)) :
    norm2C ((Real.exp (-x) : ℂ) • N_v - ofReal2 e₀) ≤ Real.exp (-(8 / 1000 : ℝ) * x) := by
  have he2 : e_anc.1 ^ 2 + e_anc.2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he_anc; rwa [norm2, Real.sq_sqrt (normSq2_nonneg e_anc), one_pow] at h
  have hdet_diff : ‖Step3.det2C (ofReal2 e_anc) B_z - 1‖ ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
    have h1 : Step3.det2C (ofReal2 e_anc) B_z - 1 = Step3.det2C (ofReal2 e_anc) (B_z - ofReal2 W_anc) := by
      have hdetc : Step3.det2C (ofReal2 e_anc) (ofReal2 W_anc) = 1 := by
        unfold Step3.det2C ofReal2; have : ((det2 e_anc W_anc : ℝ) : ℂ) = 1 := by rw [hdet_anc]; simp
        simpa [det2] using this
      unfold Step3.det2C ofReal2 at hdetc ⊢; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination hdetc
    rw [h1]
    have hcs : ‖Step3.det2C (ofReal2 e_anc) (B_z - ofReal2 W_anc)‖ ≤ norm2C (B_z - ofReal2 W_anc) := by
      have ha : ‖Step3.det2C (ofReal2 e_anc) (B_z - ofReal2 W_anc)‖ ≤
          |e_anc.1| * ‖(B_z - ofReal2 W_anc).2‖ + |e_anc.2| * ‖(B_z - ofReal2 W_anc).1‖ := by
        unfold Step3.det2C ofReal2; refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact le_rfl
      have hsq : (|e_anc.1| * ‖(B_z - ofReal2 W_anc).2‖ + |e_anc.2| * ‖(B_z - ofReal2 W_anc).1‖) ^ 2 ≤
          norm2C (B_z - ofReal2 W_anc) ^ 2 := by
        rw [norm2C_sq]
        have hs1 : |e_anc.1| ^ 2 = e_anc.1 ^ 2 := sq_abs _; have hs2 : |e_anc.2| ^ 2 = e_anc.2 ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|e_anc.1| * ‖(B_z - ofReal2 W_anc).1‖ - |e_anc.2| * ‖(B_z - ofReal2 W_anc).2‖), he2, hs1, hs2]
      exact le_of_sq_le_sq ((pow_le_pow_left₀ (norm_nonneg _) ha 2).trans hsq) (norm2C_nonneg _)
    exact hcs.trans hBz_lip
  have he_half : Real.exp (-(1 / 2 : ℝ) * x) ≤ 1 / 2 := by
    have h := Real.add_one_le_exp ((1 / 2 : ℝ) * x)
    rw [show -(1 / 2 : ℝ) * x = -((1 / 2 : ℝ) * x) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]
    linarith only [h, hx1000]
  have hdet_ge : (1 / 2 : ℝ) ≤ ‖Step3.det2C (ofReal2 e_anc) B_z‖ := by
    have hrev := norm_sub_norm_le 1 (Step3.det2C (ofReal2 e_anc) B_z)
    rw [norm_one, norm_sub_rev] at hrev; linarith only [hrev, hdet_diff, he_half]
  have hinv_diff : ‖(Step3.det2C (ofReal2 e_anc) B_z)⁻¹ - 1‖ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * x) := by
    have hne : Step3.det2C (ofReal2 e_anc) B_z ≠ 0 := by intro h0; rw [h0, norm_zero] at hdet_ge; linarith
    rw [show (Step3.det2C (ofReal2 e_anc) B_z)⁻¹ - 1 = (1 - Step3.det2C (ofReal2 e_anc) B_z) / Step3.det2C (ofReal2 e_anc) B_z by
      field_simp [hne], norm_div, norm_sub_rev, div_le_iff₀ (by linarith only [hdet_ge])]
    nlinarith only [hdet_diff, hdet_ge, Real.exp_pos (-(1 / 2 : ℝ) * x)]
  have hsplit : (Real.exp (-x) : ℂ) • N_v - ofReal2 e₀ =
      (((Step3.det2C (ofReal2 e_anc) B_z)⁻¹ - 1) • ofReal2 e_anc + (ofReal2 e_anc - ofReal2 e₀)) +
      (((Real.exp (-2 * x) : ℂ) * (U_az + u_poly)) • B_z) := by
    rw [hN_eq]; ext <;> simp [ofReal2] <;> ring
  rw [hsplit]
  have ht1 : norm2C (((Step3.det2C (ofReal2 e_anc) B_z)⁻¹ - 1) • ofReal2 e_anc) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * x) := by
    rw [norm2C_smul, norm2C_ofReal2, he_anc, mul_one]; exact hinv_diff
  have ht2 : norm2C (ofReal2 e_anc - ofReal2 e₀) ≤ Real.exp (-(92 / 10000 : ℝ) * x) := by
    rw [show ofReal2 e_anc - ofReal2 e₀ = ofReal2 (e_anc - e₀) by ext <;> simp [ofReal2], norm2C_ofReal2]; exact he_diff
  have ht3 : norm2C (((Real.exp (-2 * x) : ℂ) * (U_az + u_poly)) • B_z) ≤
      (C_Win * (2 + x) ^ C_Win + 1) * (Real.exp (-(85 / 10000 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x)) := by
    rw [norm2C_smul, mul_add]
    have hnorm : ‖(Real.exp (-2 * x) : ℂ) * U_az + (Real.exp (-2 * x) : ℂ) * u_poly‖ ≤
        Real.exp (-(85 / 10000 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x) :=
      (norm_add_le _ _).trans (add_le_add hU_bd hup_bd)
    exact (mul_le_mul hnorm hBz_bd (norm2C_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have htri : norm2C ((((Step3.det2C (ofReal2 e_anc) B_z)⁻¹ - 1) • ofReal2 e_anc + (ofReal2 e_anc - ofReal2 e₀)) +
      (((Real.exp (-2 * x) : ℂ) * (U_az + u_poly)) • B_z)) ≤
      norm2C (((Step3.det2C (ofReal2 e_anc) B_z)⁻¹ - 1) • ofReal2 e_anc) +
      norm2C (ofReal2 e_anc - ofReal2 e₀) +
      norm2C (((Real.exp (-2 * x) : ℂ) * (U_az + u_poly)) • B_z) :=
    (norm2C_add_le _ _).trans (add_le_add (norm2C_add_le _ _) le_rfl)
  linarith only [htri, ht1, ht2, ht3, hx_poly]

lemma integrate_Z_in_to_valley_arc {U_inv : Matrix (Fin 2) (Fin 2) ℝ}
    {Z_in : ℂ → ℂ × ℂ} {W00 y_anchor e_dir : ℝ × ℝ} {x R R_big err_v : ℝ}
    (hR : 0 ≤ R) (hRlt : R < R_big) (herr_nn : 0 ≤ err_v)
    (hZ0 : Z_in 0 = (0, 0))
    (hZd : DifferentiableOn ℂ Z_in (ball (0 : ℂ) R_big))
    (hU_e : matApp U_inv W00 = e_dir)
    (hB_close : ∀ w ∈ closedBall (0 : ℂ) R,
      norm2C (matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w - ofReal2 W00)) ≤ err_v) :
    let Y_arc : ℂ → ℂ × ℂ := fun t => ofReal2 y_anchor + (Real.exp x : ℂ) • matAppComplex U_inv (Z_in t)
    ∀ t ∈ closedBall (0 : ℂ) R,
      ‖(Y_arc t).1 - (y_anchor.1 : ℂ) - (e_dir.1 : ℂ) * t‖ ≤ err_v * ‖t‖ ∧
      ‖(Y_arc t).2 - (y_anchor.2 : ℂ) - (e_dir.2 : ℂ) * t‖ ≤ err_v * ‖t‖ := by
  intro Y_arc t ht
  have hZ1 : DifferentiableOn ℂ (fun w => (Z_in w).1) (ball (0 : ℂ) R_big) :=
    differentiableOn_fst.comp hZd (mapsTo_image _ _)
  have hZ2 : DifferentiableOn ℂ (fun w => (Z_in w).2) (ball (0 : ℂ) R_big) :=
    differentiableOn_snd.comp hZd (mapsTo_image _ _)
  have hY1_d : DifferentiableOn ℂ (fun w => (Y_arc w).1) (ball (0 : ℂ) R_big) := by
    refine (differentiableOn_const _).add ((differentiableOn_const _).mul ?_)
    exact ((differentiableOn_const _).mul hZ1).add ((differentiableOn_const _).mul hZ2)
  have hY2_d : DifferentiableOn ℂ (fun w => (Y_arc w).2) (ball (0 : ℂ) R_big) := by
    refine (differentiableOn_const _).add ((differentiableOn_const _).mul ?_)
    exact ((differentiableOn_const _).mul hZ1).add ((differentiableOn_const _).mul hZ2)
  have hY0 : Y_arc 0 = ofReal2 y_anchor := by dsimp only [Y_arc]; rw [hZ0]; simp [matAppComplex]
  have hder : ∀ w ∈ closedBall (0 : ℂ) R,
      ‖deriv (fun z => (Y_arc z).1) w - (e_dir.1 : ℂ)‖ ≤ err_v ∧
      ‖deriv (fun z => (Y_arc z).2) w - (e_dir.2 : ℂ)‖ ≤ err_v := fun w hw => by
    have hmem : w ∈ ball (0 : ℂ) R_big := closedBall_subset_ball hRlt hw
    have hda := (hZd.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have hda1 : HasDerivAt (fun z => (Z_in z).1) (deriv Z_in w).1 w :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w hda
    have hda2 : HasDerivAt (fun z => (Z_in z).2) (deriv Z_in w).2 w :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w hda
    have hd1 : deriv (fun z => (Y_arc z).1) w = (matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w)).1 := by
      have hhd := (hasDerivAt_const w (y_anchor.1 : ℂ)).fun_add
        ((((hda1.const_mul (U_inv 0 0 : ℂ)).fun_add (hda2.const_mul (U_inv 0 1 : ℂ)))).const_mul (Real.exp x : ℂ))
      have heq : (fun z => (y_anchor.1 : ℂ) + (Real.exp x : ℂ) * ((U_inv 0 0 : ℂ) * (Z_in z).1 + (U_inv 0 1 : ℂ) * (Z_in z).2)) =
          (fun z => (Y_arc z).1) := funext fun z => by simp [Y_arc, ofReal2, matAppComplex]
      rw [heq] at hhd; rw [hhd.deriv]; simp [matAppComplex]; ring
    have hd2 : deriv (fun z => (Y_arc z).2) w = (matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w)).2 := by
      have hhd := (hasDerivAt_const w (y_anchor.2 : ℂ)).fun_add
        ((((hda1.const_mul (U_inv 1 0 : ℂ)).fun_add (hda2.const_mul (U_inv 1 1 : ℂ)))).const_mul (Real.exp x : ℂ))
      have heq : (fun z => (y_anchor.2 : ℂ) + (Real.exp x : ℂ) * ((U_inv 1 0 : ℂ) * (Z_in z).1 + (U_inv 1 1 : ℂ) * (Z_in z).2)) =
          (fun z => (Y_arc z).2) := funext fun z => by simp [Y_arc, ofReal2, matAppComplex]
      rw [heq] at hhd; rw [hhd.deriv]; simp [matAppComplex]; ring
    have hsub : matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir =
        matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w - ofReal2 W00) := by
      rw [matAppComplex_sub, matAppComplex_ofReal2, hU_e]
    have hbd := hB_close w hw; rw [← hsub] at hbd
    have hc1 : ‖(matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir).1‖ ≤
        norm2C (matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir) := by
      calc ‖(matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir).1‖
          = Real.sqrt (‖(matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir).1‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ norm2C (matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir).2‖])
    have hc2 : ‖(matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir).2‖ ≤
        norm2C (matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir) := by
      calc ‖(matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir).2‖
          = Real.sqrt (‖(matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir).2‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ norm2C (matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in w) - ofReal2 e_dir).1‖])
    exact ⟨by rw [hd1]; exact hc1.trans hbd, by rw [hd2]; exact hc2.trans hbd⟩
  have h1 := norm_sub_linear_le_of_deriv_le hR hRlt herr_nn hY1_d (fun w hw => (hder w hw).1) t ht
  have h2 := norm_sub_linear_le_of_deriv_le hR hRlt herr_nn hY2_d (fun w hw => (hder w hw).2) t ht
  rw [hY0] at h1 h2; exact ⟨h1, h2⟩

lemma arc_thresholds {C_Win c_disk : ℝ} {q : ℕ}
    (hCWin : 1 ≤ C_Win) (hc_pos : 0 < c_disk) (hc_lt : c_disk < 1 / 1000) (hqc_lt : (q : ℝ) * c_disk < 5 / 1000) :
    ∀ᶠ x : ℝ in atTop,
      1000 ≤ x ∧
      (4 : ℝ) ≤ Real.exp (c_disk * x) / 2 ∧
      ((q + 1 : ℕ) : ℝ) * Real.exp (4 * (x / 100)) * (Real.exp (c_disk * x)) ^ q * Real.exp (-2 * x) ≤
        Real.exp (-(1 / 2 : ℝ) * x) ∧
      4 * Real.exp (c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x) ≤ Real.exp (-(1 / 2 : ℝ) * x) ∧
      (C_Win * (2 + x) ^ C_Win + 1) * (Real.exp (-(85 / 10000 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x)) +
        2 * Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-(92 / 10000 : ℝ) * x) ≤ Real.exp (-(8 / 1000 : ℝ) * x) ∧
      Real.sqrt 2 * Real.exp (x / 400) * (Real.exp (-(85 / 10000 : ℝ) * x) + 4 * Real.exp (c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x)) ≤
        Real.exp (-(55 / 10000 : ℝ) * x) ∧
      Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-(55 / 10000 : ℝ) * x) * (Real.exp (c_disk * x) / 2) ≤
        Real.exp (-(5 / 1000 : ℝ) * x) * (Real.exp (c_disk * x) / 2) ∧
      Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-(55 / 10000 : ℝ) * x) * (Real.exp (c_disk * x) / 2) ≤
        Real.exp (-(4 / 1000 : ℝ) * x) ∧
      Real.sqrt 2 * Real.exp (x / 400) * (16 * Real.exp (-(5 / 6 : ℝ) * x)) * 4 * Real.sqrt 2 +
        Real.exp x * Real.exp (x / 400) * Real.exp (-187 * (x / 2)) ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
  have hpoly : Tendsto (fun m : ℝ => (2 + m) ^ C_Win * Real.exp (-(2 / 10000 : ℝ) * m)) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C_Win (2 / 10000) (by norm_num)).comp
      (tendsto_atTop_add_const_left atTop 2 tendsto_id)).const_mul (Real.exp (2 * (2 / 10000)))
    rw [mul_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨0, fun m _ => ?_⟩)
    simp only [Function.comp_def, id]; rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
  have ht := hpoly.const_mul (4 * C_Win)
  have hR4 := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc_pos)).eventually (eventually_ge_atTop (8 : ℝ))
  filter_upwards [eventually_ge_atTop (max 10000 (100 * ((q + 1 : ℕ) : ℝ) + 1000)), hR4,
    ht.eventually (gt_mem_nhds (by simp : 4 * C_Win * (0 : ℝ) < 1))] with x hx h8 hlt
  simp only [Function.comp_def, id] at h8
  have hx1 : 10000 ≤ x := le_trans (le_max_left _ _) hx
  have hxq : 100 * ((q + 1 : ℕ) : ℝ) + 1000 ≤ x := le_trans (le_max_right _ _) hx
  have hq_exp : ((q + 1 : ℕ) : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * x) := by
    have := Real.add_one_le_exp ((1 / 100 : ℝ) * x); linarith only [this, hxq]
  have h4_exp : (4 : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * x) := by
    have := Real.add_one_le_exp ((1 / 100 : ℝ) * x); linarith only [this, hx1]
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  have hpow_q : (Real.exp (c_disk * x)) ^ q = Real.exp ((q : ℝ) * c_disk * x) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  refine ⟨by linarith only [hx1], by linarith only [h8], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpow_q]
    calc ((q + 1 : ℕ) : ℝ) * Real.exp (4 * (x / 100)) * Real.exp ((q : ℝ) * c_disk * x) * Real.exp (-2 * x)
        ≤ Real.exp ((1 / 100 : ℝ) * x) * Real.exp (4 * (x / 100)) * Real.exp ((q : ℝ) * c_disk * x) * Real.exp (-2 * x) := by gcongr
      _ = Real.exp (((1 / 100 : ℝ) + 4 / 100 + (q : ℝ) * c_disk - 2) * x) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 2 : ℝ) * x) := Real.exp_le_exp.mpr (by nlinarith only [hqc_lt, hx1])
  · calc 4 * Real.exp (c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x)
        ≤ Real.exp ((1 / 100 : ℝ) * x) * Real.exp (c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x) := by gcongr
      _ = Real.exp (((1 / 100 : ℝ) + c_disk - 5 / 6) * x) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 2 : ℝ) * x) := Real.exp_le_exp.mpr (by nlinarith only [hc_lt, hx1])
  · have hCW_bd : C_Win * (2 + x) ^ C_Win + 1 ≤ 2 * C_Win * (2 + x) ^ C_Win := by
      have h1 : (1 : ℝ) ≤ (2 + x) ^ C_Win := Real.one_le_rpow (by linarith only [hx1]) (by linarith only [hCWin])
      nlinarith only [hCWin, h1]
    have hsum_e : Real.exp (-(85 / 10000 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x) ≤ 2 * Real.exp (-(85 / 10000 : ℝ) * x) := by
      have := Real.exp_le_exp.mpr (by linarith only [hx1] : -(1 / 2 : ℝ) * x ≤ -(85 / 10000 : ℝ) * x)
      linarith only [this]
    have hlt' : 4 * C_Win * (2 + x) ^ C_Win * Real.exp (-(2 / 10000 : ℝ) * x) ≤ 1 := by
      have : 4 * C_Win * ((2 + x) ^ C_Win * Real.exp (-(2 / 10000 : ℝ) * x)) ≤ 1 := hlt.le
      linarith only [this]
    have ht1 : (C_Win * (2 + x) ^ C_Win + 1) * (Real.exp (-(85 / 10000 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x)) ≤
        Real.exp (-(83 / 10000 : ℝ) * x) := by
      calc (C_Win * (2 + x) ^ C_Win + 1) * (Real.exp (-(85 / 10000 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x))
          ≤ (2 * C_Win * (2 + x) ^ C_Win) * (2 * Real.exp (-(85 / 10000 : ℝ) * x)) :=
            mul_le_mul hCW_bd hsum_e (by positivity) (by positivity)
        _ = (4 * C_Win * (2 + x) ^ C_Win * Real.exp (-(2 / 10000 : ℝ) * x)) * Real.exp (-(83 / 10000 : ℝ) * x) := by
            rw [show (2 * C_Win * (2 + x) ^ C_Win) * (2 * Real.exp (-(85 / 10000 : ℝ) * x)) =
              (4 * C_Win * (2 + x) ^ C_Win) * Real.exp (-(85 / 10000 : ℝ) * x) by ring,
              show -(85 / 10000 : ℝ) * x = -(2 / 10000 : ℝ) * x + -(83 / 10000 : ℝ) * x by ring,
              Real.exp_add]; ring
        _ ≤ 1 * Real.exp (-(83 / 10000 : ℝ) * x) := mul_le_mul_of_nonneg_right hlt' (Real.exp_pos _).le
        _ = Real.exp (-(83 / 10000 : ℝ) * x) := one_mul _
    have h3 : (4 : ℝ) * Real.exp (-(83 / 10000 : ℝ) * x) ≤ Real.exp (-(8 / 1000 : ℝ) * x) := by
      have h4' : (4 : ℝ) ≤ Real.exp ((3 / 10000 : ℝ) * x) := by
        have := Real.add_one_le_exp ((3 / 10000 : ℝ) * x); linarith only [this, hx1]
      calc (4 : ℝ) * Real.exp (-(83 / 10000 : ℝ) * x)
          ≤ Real.exp ((3 / 10000 : ℝ) * x) * Real.exp (-(83 / 10000 : ℝ) * x) := mul_le_mul_of_nonneg_right h4' (Real.exp_pos _).le
        _ = Real.exp (-(8 / 1000 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-(1 / 2 : ℝ) * x) ≤ Real.exp (-(83 / 10000 : ℝ) * x) := Real.exp_le_exp.mpr (by linarith only [hx1])
    have he2 : Real.exp (-(92 / 10000 : ℝ) * x) ≤ Real.exp (-(83 / 10000 : ℝ) * x) := Real.exp_le_exp.mpr (by linarith only [hx1])
    linarith only [ht1, h3, he1, he2]
  · have h4c : 4 * Real.exp (c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x) ≤ Real.exp (-(85 / 10000 : ℝ) * x) := by
      calc 4 * Real.exp (c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x)
          ≤ Real.exp ((1 / 100 : ℝ) * x) * Real.exp (c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x) := by gcongr
        _ = Real.exp (((1 / 100 : ℝ) + c_disk - 5 / 6) * x) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(85 / 10000 : ℝ) * x) := Real.exp_le_exp.mpr (by nlinarith only [hc_lt, hx1])
    have h4' : (4 : ℝ) ≤ Real.exp ((5 / 10000 : ℝ) * x) := by
      have := Real.add_one_le_exp ((5 / 10000 : ℝ) * x); linarith only [this, hx1]
    calc Real.sqrt 2 * Real.exp (x / 400) * (Real.exp (-(85 / 10000 : ℝ) * x) + 4 * Real.exp (c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x))
        ≤ 2 * Real.exp (x / 400) * (2 * Real.exp (-(85 / 10000 : ℝ) * x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsq2_le2 (Real.exp_pos _).le) (by linarith only [h4c]) (by positivity) (by positivity)
      _ = 4 * Real.exp (-(6 / 1000 : ℝ) * x) := by
          rw [show 2 * Real.exp (x / 400) * (2 * Real.exp (-(85 / 10000 : ℝ) * x)) =
            4 * (Real.exp (x / 400) * Real.exp (-(85 / 10000 : ℝ) * x)) by ring, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp ((5 / 10000 : ℝ) * x) * Real.exp (-(6 / 1000 : ℝ) * x) := mul_le_mul_of_nonneg_right h4' (Real.exp_pos _).le
      _ = Real.exp (-(55 / 10000 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring
  · have h1 : Real.exp (-(1 / 2 : ℝ) * x) ≤ Real.exp (-(55 / 10000 : ℝ) * x) * (Real.exp (c_disk * x) / 2) := by
      have he : Real.exp (-(1 / 2 : ℝ) * x) ≤ Real.exp (-(55 / 10000 : ℝ) * x) := Real.exp_le_exp.mpr (by linarith only [hx1])
      nlinarith only [he, h8, Real.exp_pos (-(55 / 10000 : ℝ) * x)]
    have h2 : (2 : ℝ) * Real.exp (-(55 / 10000 : ℝ) * x) ≤ Real.exp (-(5 / 1000 : ℝ) * x) := by
      have h2' : (2 : ℝ) ≤ Real.exp ((5 / 10000 : ℝ) * x) := by have := Real.add_one_le_exp ((5 / 10000 : ℝ) * x); linarith only [this, hx1]
      calc (2 : ℝ) * Real.exp (-(55 / 10000 : ℝ) * x)
          ≤ Real.exp ((5 / 10000 : ℝ) * x) * Real.exp (-(55 / 10000 : ℝ) * x) := mul_le_mul_of_nonneg_right h2' (Real.exp_pos _).le
        _ = Real.exp (-(5 / 1000 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring
    have hRnn : 0 ≤ Real.exp (c_disk * x) / 2 := by positivity
    nlinarith only [h1, h2, hRnn]
  · have h1 : Real.exp (-(1 / 2 : ℝ) * x) ≤ (1 / 2 : ℝ) * Real.exp (-(4 / 1000 : ℝ) * x) := by
      have h2' : (2 : ℝ) ≤ Real.exp ((496 / 1000 : ℝ) * x) := by have := Real.add_one_le_exp ((496 / 1000 : ℝ) * x); linarith only [this, hx1]
      have := mul_le_mul_of_nonneg_right h2' (Real.exp_pos (-(1 / 2 : ℝ) * x)).le
      rw [← Real.exp_add, show (496 / 1000 : ℝ) * x + -(1 / 2 : ℝ) * x = -(4 / 1000 : ℝ) * x by ring] at this
      linarith only [this]
    have h2 : Real.exp (-(55 / 10000 : ℝ) * x) * (Real.exp (c_disk * x) / 2) ≤ (1 / 2 : ℝ) * Real.exp (-(4 / 1000 : ℝ) * x) := by
      rw [show Real.exp (-(55 / 10000 : ℝ) * x) * (Real.exp (c_disk * x) / 2) =
        (1 / 2 : ℝ) * (Real.exp (-(55 / 10000 : ℝ) * x) * Real.exp (c_disk * x)) by ring, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hc_lt, hx1])) (by norm_num)
    linarith only [h1, h2]
  · have ht1 : Real.sqrt 2 * Real.exp (x / 400) * (16 * Real.exp (-(5 / 6 : ℝ) * x)) * 4 * Real.sqrt 2 ≤
        (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x) := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have h256 : (256 : ℝ) ≤ Real.exp ((3 / 10 : ℝ) * x) := by have := Real.add_one_le_exp ((3 / 10 : ℝ) * x); linarith only [this, hx1]
      have hrew : Real.sqrt 2 * Real.exp (x / 400) * (16 * Real.exp (-(5 / 6 : ℝ) * x)) * 4 * Real.sqrt 2 =
          128 * Real.exp ((1 / 400 - 5 / 6 : ℝ) * x) := by
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * 64 * (Real.exp (x / 400) * Real.exp (-(5 / 6 : ℝ) * x)) := by ring
          _ = 128 * Real.exp ((1 / 400 - 5 / 6 : ℝ) * x) := by
              rw [hsq, ← Real.exp_add, show x / 400 + -(5 / 6 : ℝ) * x = (1 / 400 - 5 / 6 : ℝ) * x by ring]; ring
      rw [hrew]
      calc 128 * Real.exp ((1 / 400 - 5 / 6 : ℝ) * x)
          = (1 / 2 : ℝ) * (256 * Real.exp ((1 / 400 - 5 / 6 : ℝ) * x)) := by ring
        _ ≤ (1 / 2 : ℝ) * (Real.exp ((3 / 10 : ℝ) * x) * Real.exp ((1 / 400 - 5 / 6 : ℝ) * x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h256 (Real.exp_pos _).le) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x) := by
            rw [← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hx1])) (by norm_num)
    have ht2 : Real.exp x * Real.exp (x / 400) * Real.exp (-187 * (x / 2)) ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x) := by
      have h2' : (2 : ℝ) ≤ Real.exp (90 * x) := by have := Real.add_one_le_exp (90 * x); linarith only [this, hx1]
      have := mul_le_mul_of_nonneg_right h2' (Real.exp_pos (x + x / 400 + -187 * (x / 2))).le
      rw [← Real.exp_add] at this
      have he : Real.exp (90 * x + (x + x / 400 + -187 * (x / 2))) ≤ Real.exp (-(1 / 2 : ℝ) * x) :=
        Real.exp_le_exp.mpr (by linarith only [hx1])
      rw [← Real.exp_add, ← Real.exp_add]; linarith only [this, he]
    linarith only [ht1, ht2]

/-- Exact row speed identity: along an exact `P`-axis move `param` at `J`, the valley derivative
`deriv Y_arc param` equals `α • matApp U_inv W_P'`. -/
lemma exact_row_speed_at_param {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    {k x lam C_B M₀ C₁ C_tr_in C_adj_in M_cut_in param : ℝ}
    {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ} {e e' : ℤ → ℝ × ℝ}
    {J oP oQ : ℤ} {v y_anchor : ℝ × ℝ} {U_inv : Matrix (Fin 2) (Fin 2) ℝ} {pOnLeft : Bool}
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J (!pOnLeft)
      J.natAbs 0 v (det2 (e J) v) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    (L_Jz : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
    (hC : 0 < C) (hh1 : 0 < h_mult k) (hh2 : h_mult k < 1) (hh3 : (M₀ + 2) * h_mult k < C / 4)
    (hC₁ : 2 ≤ C₁) (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hCtr_i : 0 ≤ C_tr_in) (hCB1 : 1 ≤ C_B)
    (hx1000 : 1000 ≤ x) (hpar4 : |param| ≤ 4) (h4_exp : (4 : ℝ) ≤ Real.exp ((5 / 6 : ℝ) * x))
    (hcons : IsConsistentSectionOrbit F k orb h e) (hcons' : IsConsistentSectionOrbit F k orb' h' e')
    (hord : if pOnLeft then oP < J ∧ J < 0 ∧ 0 < oQ else oQ < 0 ∧ 0 < J ∧ J < oP)
    (hlast : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    (hd0_ge : 1 / Real.sqrt 2 ≤ det2 (e J) v) (hd'_ge : 1 / Real.sqrt 2 ≤ det2 (e' J) v)
    (hsb : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ C_B * (2 + min ((t - oP).natAbs : ℝ) ((t - oQ).natAbs : ℝ)) ^ C_B)
    (hend : ∀ t : ℤ, min oP oQ ≤ t → t ≤ max oP oQ →
      (min ((t - oP).natAbs : ℝ) ((t - oQ).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h t)
    (hshP : ∀ t : ℤ, min (min 0 J) oP ≤ t → t ≤ max (max 0 J) oP →
      ∀ s : ℤ, min J t ≤ s → s ≤ max J t → x + h t ≤ lam * (x + h s) + C_B)
    (hq_th : ∀ m : ℝ, x / 6 ≤ m →
      (1 : ℝ) ≤ Real.exp (2 * ((2 - lam) / 1000) * m) ∧
      32 * 1 * (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 <
        Real.exp (4 * ((2 - lam) / 1000) * m) ∧
      (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
        Real.exp (-(m / 2)) ≤ 1 ∧
      2 + C_adj_in * Real.log (2 + m) ≤ m / 2)
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x0 w0 : ℝ, |h_mult k * w0| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x0 + 1 : ℝ) : ℂ), (w0 : ℂ)) =
          ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1 + 1, (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2)))
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    (hsb_gc : ∀ z ∈ F.goodCarrier k,
      let s := (F.sec k).action (h_mult k) z; let s' := (F.sec k).action (h_mult k) ((F.sec k).returnMap z)
      s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹))
    (hback_deep : ∀ z₀ ∈ F.goodCarrier k, ∀ z₀' ∈ F.goodCarrier k,
      let z₁ := (F.sec k).returnMap z₀; let z₁' := (F.sec k).returnMap z₀'; let Bz := (F.sec k).stepBound z₀
      (F.sec k).sheet z₁' = (F.sec k).sheet z₁ → ∀ (m₁ : ℤ) (du' dv' : ℝ),
        F.phaseLift k z₁' + (m₁ : ℝ) = F.phaseLift k z₁ + du' → (F.sec k).energy z₁' = (F.sec k).energy z₁ + dv' →
        du' ^ 2 + dv' ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 →
        ∃ ζ : ℂ × ℂ, ζ.1.im = 0 ∧ ζ.2.im = 0 ∧ ζ.1.re ^ 2 + ζ.2.re ^ 2 < Bz⁻¹ ^ 2 ∧
          centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) ∧ (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
          (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧ ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re)
    (hgerm_gc : ∀ z ∈ F.goodCarrier k,
      let Bz := (F.sec k).stepBound z; let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ, F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ, let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z; let dv := (F.sec k).energy z' - (F.sec k).energy z
        du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
        ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r)
    (hfd_zero_rc : ∀ t : ℤ, ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F k (orb' t)) (0, 0) w = matAppComplex ((F.sec k).returnDeriv (orb' t)) w)
    (hsh_J : (F.sec k).sheet (orb' J) = (F.sec k).sheet (orb J))
    (hdisp_P : ∃ m_turn : ℤ,
      (F.phaseLift k (orb' J) + (m_turn : ℝ) - F.phaseLift k (orb J),
        (F.sec k).energy (orb' J) - (F.sec k).energy (orb J)) =
        (Real.exp (-(h J) - x) * param / det2 (e J) v) • v)
    (hZin_da : DifferentiableAt ℂ (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) (param : ℂ))
    (hz_im : (out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).1.im = 0 ∧
      (out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).2.im = 0)
    (hLJz_blk : if !pOnLeft then
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
        (out_in.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)))) J.toNat).comp L_Jz =
          ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      L_Jz = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
        (out_in.u_arm (J + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)))) (-J).toNat) :
    let Z_in : ℂ → ℂ × ℂ := fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
    let Y_arc : ℂ → ℂ × ℂ := fun t => ofReal2 y_anchor + (Real.exp x : ℂ) • matAppComplex U_inv (Z_in t)
    let α : ℝ := Real.exp (h' J - h J) * (det2 (e' J) v / det2 (e J) v)
    let WP' : ℝ × ℝ := matApp (transferMat (F.sec k).returnDeriv orb' J 0) ((Real.exp (-(h' J)) / det2 (e' J) v) • v)
    ((deriv Y_arc (param : ℂ)).1.re, (deriv Y_arc (param : ℂ)).2.re) = α • matApp U_inv WP' := by
  intro Z_in Y_arc α WP'
  have h0_eq : (if !pOnLeft then J - (J.natAbs : ℤ) else J + (J.natAbs : ℤ)) = 0 := by
    rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
      simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hord_in : if !pOnLeft then 0 < J else J < 0 := by
    rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
      simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hw_abs : |Real.exp (-(5 / 6 : ℝ) * x) * param| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(5 / 6 : ℝ) * x) * |param| ≤ Real.exp (-(5 / 6 : ℝ) * x) * Real.exp ((5 / 6 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left (hpar4.trans h4_exp) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show -(5 / 6 : ℝ) * x + (5 / 6 : ℝ) * x = 0 by ring, Real.exp_zero]
  have hw_eq : (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ) = ((Real.exp (-(5 / 6 : ℝ) * x) * param : ℝ) : ℂ) := by push_cast; rfl
  have hin_q := deep_arm_u_small_quarter (o₁ := oP) (o₂ := oQ) (x := x) (m_min := x / 6) (K_m := 12) (R_z := 1) (C_B := C_B)
    (z := ((Real.exp (-(5 / 6 : ℝ) * x) * param : ℝ) : ℂ))
    out_in (Fin.last out_in.numBlocks) hlam1 hlam2 hCtr_i hCB1 (by linarith only [hx1000]) (by norm_num) le_rfl
    (by rw [hlast, h0_eq, hcons.1, zero_add])
    (by rw [hlast, h0_eq]; rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord <;> omega)
    hsb hend
    (fun r' _ t ht => by
      simp only [Finset.mem_Icc] at ht
      have hle1 := out_in.idx_strictMono.monotone (Fin.castSucc_le_succ r')
      have hle2 := out_in.idx_le r'.succ
      have h1 : x + h t ≤ lam * (x + h (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))) + C_B := by
        rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
          simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ht hlast ⊢
        · exact hshP t (by omega) (by omega) _ (by omega) (by omega)
        · exact hshP t (by omega) (by omega) _ (by omega) (by omega)
      have hmin := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx r'.castSucc) (out_in.idx_strictMono.monotone (Fin.le_last _))
      rw [hlast, h0_eq, hcons.1, zero_add] at hmin
      nlinarith only [h1, hlam2, hmin, hx1000])
    (fun t => (hgerm_gc (orb t) (hcons.2 t).1).2.1) hq_th (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw_abs)
  have hu_in_real : ∀ i ∈ Set.Icc (min J 0) (max J 0),
      (out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).1.im = 0 ∧
      (out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).2.im = 0 := fun i hi => by
    simp only [Set.mem_Icc] at hi; rw [hw_eq]
    by_cases heq : i = 0
    · rw [heq, ← hw_eq]; exact hz_im
    · have hm_lt : (if !pOnLeft then (J - i).toNat else (i - J).toNat) < out_in.idx (Fin.last out_in.numBlocks) := by
        rw [hlast]; rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
          simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_in hi ⊢ <;> omega
      obtain ⟨r', _, hr'1, hr'2⟩ := exists_block_covering_idx out_in.idx_zero out_in.idx_strictMono (Fin.last out_in.numBlocks) hm_lt
      have hmin := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx r'.castSucc) (out_in.idx_strictMono.monotone (Fin.le_last _))
      rw [hlast, h0_eq, hcons.1, zero_add] at hmin
      have hi_blk : i ∈ Finset.Icc (min (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))
          (if !pOnLeft then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ)))
          (max (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))
          (if !pOnLeft then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ))) := by
        rw [Finset.mem_Icc]
        rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
          simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hi hord_in hr'1 hr'2 ⊢ <;> omega
      exact ((out_in.block_bounds r').1 i hi_blk).2.2.1 _ (hw_abs.trans_lt (Real.one_lt_exp_iff.mpr (by nlinarith only [hlam2, hmin, hx1000])))
  have hu_in_J : out_in.u_arm J ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)) =
      ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v) := by
    rw [out_in.u_arm_peak]; unfold centralVel; rw [transferMat_self, matApp_one]
    have hex : Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6)) = Real.exp (-(h J) - x) := by rw [← Real.exp_add]; congr 1; ring
    ext
    · simp only [ofReal2, Prod.smul_fst, smul_eq_mul]
      rw [show ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)) * (((Real.exp (-(h J + x / 6)) / det2 (e J) v * v.1 : ℝ) : ℂ)) =
        (((Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6))) * param / det2 (e J) v * v.1 : ℝ) : ℂ) by push_cast; ring, hex]
    · simp only [ofReal2, Prod.smul_snd, smul_eq_mul]
      rw [show ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)) * (((Real.exp (-(h J + x / 6)) / det2 (e J) v * v.2 : ℝ) : ℂ)) =
        (((Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6))) * param / det2 (e J) v * v.2 : ℝ) : ℂ) by push_cast; ring, hex]
  obtain ⟨m_turn, hdisp⟩ := hdisp_P
  have hpos_J : ∃ m₀ : ℤ,
      F.phaseLift k (orb J) + (out_in.u_arm J ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).1.re =
        F.phaseLift k (orb' J) + (m₀ : ℝ) + ((0 : ℂ), (0 : ℂ)).1.re ∧
      (F.sec k).energy (orb J) + (out_in.u_arm J ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).2.re =
        (F.sec k).energy (orb' J) + ((0 : ℂ), (0 : ℂ)).2.re := by
    rw [hu_in_J]; have h1 := congrArg Prod.fst hdisp; have h2 := congrArg Prod.snd hdisp
    refine ⟨m_turn, ?_, ?_⟩ <;> simp only [ofReal2, Complex.ofReal_re, Complex.zero_re, add_zero] <;> linarith only [h1, h2]
  have hm_in := shifted_real_orbit_match F (t₁ := min J 0) (t₂ := max J 0) (t₀ := J)
    (u₁ := fun i => out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))) (u₂ := fun _ => (0, 0))
    (min_le_left _ _) (le_max_left _ _) hC hh1 hh2 hh3 hC₁ hgc_emb hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
    (fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩) (fun i => ⟨(hcons'.2 i).1, (hcons'.2 i).2.2.1⟩)
    hu_in_real (fun _ _ => ⟨rfl, rfl⟩)
    (fun i hi1 hi2 => by
      have hr1 := hu_in_real i (Set.mem_Icc.mpr ⟨hi1, le_of_lt hi2⟩)
      have hr2 := hu_in_real (i + 1) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hw_eq] at hr1 hr2 ⊢
      exact (hin_q i (by rw [hlast, h0_eq]; exact hi1) (by rw [hlast, h0_eq]; exact hi2) hr1 hr2).2.2)
    (fun i _ _ => by simp [centeredSectionLiftStep])
    (fun i hi1 hi2 => by
      have hr1 := hu_in_real i (Set.mem_Icc.mpr ⟨hi1, le_of_lt hi2⟩)
      have hr2 := hu_in_real (i + 1) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hw_eq] at hr1 hr2
      have hq := hin_q i (by rw [hlast, h0_eq]; exact hi1) (by rw [hlast, h0_eq]; exact hi2) hr1 hr2
      have h0 : norm2C ((0 : ℂ), (0 : ℂ)) = 0 := by simp [norm2C]
      have hB1 : 0 < (F.sec k).stepBound (orb i) := by linarith [(hgerm_gc _ (hcons.2 i).1).2.1]
      have hB2 : 0 < (F.sec k).stepBound (orb' i) := by linarith [(hgerm_gc _ (hcons'.2 i).1).2.1]
      have h24 : (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]; nlinarith only [hB1]
      simp only [h0, add_zero, hw_eq]; exact ⟨hq.1.trans h24, hq.2.1.trans h24, by positivity, by positivity⟩)
    hsh_J.symm hpos_J
  have hLJz : ∀ w : ℂ × ℂ, L_Jz w = matAppComplex (transferMat (F.sec k).returnDeriv orb' J 0) w := by
    have heq_m := hm_in.2.2
    rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
      simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_in hLJz_blk
    · rw [min_eq_left hord_in.le, max_eq_right hord_in.le] at heq_m
      intro w; rw [hLJz_blk, show (-J).toNat = (0 - J).toNat by omega, heq_m]
      exact blockCompCLM_eq_transferMat hord_in.le (fun s _ => hfd_zero_rc (J + (s : ℤ))) w
    · rw [min_eq_right hord_in.le, max_eq_left hord_in.le] at heq_m
      have h0s : (fun s : ℕ => (0 : ℤ) + (s : ℤ)) = (fun s : ℕ => (s : ℤ)) := funext fun _ => zero_add _
      have hL : ∀ w, blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)))) J.toNat w =
          matAppComplex (transferMat (F.sec k).returnDeriv orb' 0 J) w := fun w => by
        rw [show J.toNat = (J - 0).toNat by omega]
        simpa [h0s] using (congrArg (fun f : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => f w) heq_m).trans
          (blockCompCLM_eq_transferMat hord_in.le (fun s _ => hfd_zero_rc (0 + (s : ℤ))) w)
      intro w
      rw [clm_eq_matAppComplex_of_comp_inv (by rw [transferMat_det (fun t => (hcons'.2 t).2.2.2.1)]; exact one_ne_zero) hL hLJz_blk w,
        ← transferMat_inv (fun t => (hcons'.2 t).2.2.2.1) 0 J]
  let g_in : ℤ → ℂ → ℂ × ℂ := fun i t => out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
  have hderiv_J : deriv (g_in J) (param : ℂ) = ofReal2 ((Real.exp (-(h J) - x) / det2 (e J) v) • v) := by
    have hlin : g_in J = fun t : ℂ => t • ofReal2 ((Real.exp (-(h J) - x) / det2 (e J) v) • v) := by
      funext t; dsimp only [g_in]; rw [out_in.u_arm_peak]; unfold centralVel; rw [transferMat_self, matApp_one]
      have hex : Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6)) = Real.exp (-(h J) - x) := by rw [← Real.exp_add]; congr 1; ring
      ext
      · simp only [ofReal2, Prod.smul_fst, smul_eq_mul]
        rw [show ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t) * (((Real.exp (-(h J + x / 6)) / det2 (e J) v * v.1 : ℝ) : ℂ)) =
          t * (((Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6))) / det2 (e J) v * v.1 : ℝ) : ℂ) by push_cast; ring, hex]
      · simp only [ofReal2, Prod.smul_snd, smul_eq_mul]
        rw [show ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t) * (((Real.exp (-(h J + x / 6)) / det2 (e J) v * v.2 : ℝ) : ℂ)) =
          t * (((Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6))) / det2 (e J) v * v.2 : ℝ) : ℂ) by push_cast; ring, hex]
    rw [hlin]; simpa using ((hasDerivAt_id (param : ℂ)).smul_const (ofReal2 ((Real.exp (-(h J) - x) / det2 (e J) v) • v))).deriv
  have hg_in_diff : ∀ i ∈ Set.Icc (min J 0) (max J 0), DifferentiableAt ℂ (g_in i) (param : ℂ) := fun i hi => by
    simp only [Set.mem_Icc] at hi
    by_cases heq : i = 0
    · rw [heq]; exact hZin_da
    · have hm_lt : (if !pOnLeft then (J - i).toNat else (i - J).toNat) < out_in.idx (Fin.last out_in.numBlocks) := by
        rw [hlast]; rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
          simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_in hi ⊢ <;> omega
      obtain ⟨r', _, hr'1, hr'2⟩ := exists_block_covering_idx out_in.idx_zero out_in.idx_strictMono (Fin.last out_in.numBlocks) hm_lt
      have hmin := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx r'.castSucc) (out_in.idx_strictMono.monotone (Fin.le_last _))
      rw [hlast, h0_eq, hcons.1, zero_add] at hmin
      have hi_blk : i ∈ Finset.Icc (min (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))
          (if !pOnLeft then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ)))
          (max (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))
          (if !pOnLeft then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ))) := by
        rw [Finset.mem_Icc]
        rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
          simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hi hord_in hr'1 hr'2 ⊢ <;> omega
      have hmem_b : (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) *
          (h (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ)) + x / 6))) := by
        rw [mem_ball_zero_iff, hw_eq, Complex.norm_real, Real.norm_eq_abs]
        exact hw_abs.trans_lt (Real.one_lt_exp_iff.mpr (by nlinarith only [hlam2, hmin, hx1000]))
      exact (((out_in.block_bounds r').1 i hi_blk).2.1.differentiableAt (isOpen_ball.mem_nhds hmem_b)).comp
        (param : ℂ) ((differentiableAt_const _).mul differentiableAt_id)
  have hg_in_step : ∀ i : ℤ, min J 0 ≤ i → i < max J 0 →
      g_in (i + 1) =ᶠ[𝓝 (param : ℂ)] centeredSectionLiftStep F k (orb i) ∘ g_in i ∧
      DifferentiableAt ℂ (centeredSectionLiftStep F k (orb i)) (g_in i (param : ℂ)) := fun i hi1 hi2 => by
    have hm_lt : (if !pOnLeft then (J - (i + 1)).toNat else (i - J).toNat) < out_in.idx (Fin.last out_in.numBlocks) := by
      rw [hlast]; rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
        simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_in hi1 hi2 ⊢ <;> omega
    obtain ⟨r', _, hr'1, hr'2⟩ := exists_block_covering_idx out_in.idx_zero out_in.idx_strictMono (Fin.last out_in.numBlocks) hm_lt
    have hmin := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx r'.castSucc) (out_in.idx_strictMono.monotone (Fin.le_last _))
    rw [hlast, h0_eq, hcons.1, zero_add] at hmin
    have hmem_b : (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) *
        (h (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ)) + x / 6))) := by
      rw [mem_ball_zero_iff, hw_eq, Complex.norm_real, Real.norm_eq_abs]
      exact hw_abs.trans_lt (Real.one_lt_exp_iff.mpr (by nlinarith only [hlam2, hmin, hx1000]))
    have hi_in : min (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))
        (if !pOnLeft then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ)) ≤ i ∧
        i < max (if !pOnLeft then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))
        (if !pOnLeft then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ)) := by
      rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
        simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_in hi1 hi2 hr'1 hr'2 ⊢ <;> omega
    have hcont : ContinuousAt (fun t : ℂ => (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t) (param : ℂ) :=
      continuousAt_const.mul continuousAt_id
    have hU_r_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    refine ⟨Filter.eventually_of_mem (hcont.preimage_mem_nhds (isOpen_ball.mem_nhds hmem_b)) fun t ht =>
      ((out_in.block_bounds r').2 i hi_in.1 hi_in.2 _ ht).2,
      (hgerm_gc (orb i) (hcons.2 i).1).2.2.2.2.2.differentiableAt
        (hU_r_open.mem_nhds ((out_in.block_bounds r').2 i hi_in.1 hi_in.2 _ hmem_b).1)⟩
  have hderiv_Z_eq : deriv Z_in (param : ℂ) = L_Jz (deriv (g_in J) (param : ℂ)) := by
    rcases Bool.eq_false_or_eq_true pOnLeft with hpo | hpo <;>
      simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_in hLJz_blk
    · have hch := deriv_chain_blockCompCLM (f := fun s => centeredSectionLiftStep F k (orb (J + (s : ℤ))))
        (g := g_in) (u₁ := J) (t₀ := (param : ℂ)) (-J).toNat
        (fun s hs => hg_in_diff (J + (s : ℤ)) (Set.mem_Icc.mpr (by omega)))
        (fun s hs => by
          have h1 := (hg_in_step (J + (s : ℤ)) (by omega) (by omega)).1
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h1)
        (fun s hs => (hg_in_step (J + (s : ℤ)) (by omega) (by omega)).2)
      rw [show J + ((-J).toNat : ℤ) = 0 by omega] at hch
      dsimp only [g_in, Z_in] at hch ⊢; rw [hLJz_blk]; exact hch
    · have hch := deriv_chain_blockCompCLM (f := fun s => centeredSectionLiftStep F k (orb (s : ℤ)))
        (g := g_in) (u₁ := 0) (t₀ := (param : ℂ)) J.toNat
        (fun s hs => hg_in_diff (0 + (s : ℤ)) (Set.mem_Icc.mpr (by omega)))
        (fun s hs => by
          have h1 := (hg_in_step (0 + (s : ℤ)) (by omega) (by omega)).1
          simpa only [zero_add, Nat.cast_add, Nat.cast_one] using h1)
        (fun s hs => by simpa only [zero_add] using (hg_in_step (0 + (s : ℤ)) (by omega) (by omega)).2)
      rw [show (0 : ℤ) + (J.toNat : ℤ) = J by omega] at hch; simp only [zero_add] at hch
      have hblk_mat : ∀ w, blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (g_in (s : ℤ) (param : ℂ))) J.toNat w = matAppComplex (transferMat (F.sec k).returnDeriv orb' 0 J) w := fun w => by
        have heq_m := hm_in.2.2; rw [min_eq_right hord_in.le, max_eq_left hord_in.le] at heq_m
        have h0s : (fun s : ℕ => (0 : ℤ) + (s : ℤ)) = (fun s : ℕ => (s : ℤ)) := funext fun _ => zero_add _
        rw [show J.toNat = (J - 0).toNat by omega]
        simpa [h0s, g_in] using (congrArg (fun f : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => f w) heq_m).trans
          (blockCompCLM_eq_transferMat hord_in.le (fun s _ => hfd_zero_rc (0 + (s : ℤ))) w)
      have h1 := congrArg L_Jz hch
      rw [hblk_mat] at h1
      simp only [hLJz] at h1
      rw [← matAppComplex_mul, transferMat_comp (fun t => (hcons'.2 t).2.2.2.1) 0 J 0,
        transferMat_self, matAppComplex_one] at h1
      rw [hLJz]; exact h1.symm
  have hBz_val : (Real.exp x : ℂ) • deriv Z_in (param : ℂ) = ofReal2 (α • WP') := by
    rw [hderiv_Z_eq, hLJz, hderiv_J, matAppComplex_ofReal2,
      show (Real.exp x : ℂ) • ofReal2 (matApp (transferMat (F.sec k).returnDeriv orb' J 0)
        ((Real.exp (-(h J) - x) / det2 (e J) v) • v)) =
        ofReal2 (Real.exp x • matApp (transferMat (F.sec k).returnDeriv orb' J 0)
        ((Real.exp (-(h J) - x) / det2 (e J) v) • v)) by ext <;> simp [ofReal2]]
    congr 1; dsimp only [α, WP']
    rw [matApp_smul, matApp_smul, smul_smul, smul_smul]; congr 1
    have hd0_ne : det2 (e J) v ≠ 0 := (lt_of_lt_of_le (by positivity) hd0_ge).ne'
    have hdc_ne : det2 (e' J) v ≠ 0 := (lt_of_lt_of_le (by positivity) hd'_ge).ne'
    have hex1 : Real.exp x * Real.exp (-(h J) - x) = Real.exp (-(h J)) := by rw [← Real.exp_add]; congr 1; ring
    have hex2 : Real.exp (h' J - h J) * Real.exp (-(h' J)) = Real.exp (-(h J)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp x * (Real.exp (-(h J) - x) / det2 (e J) v)
        = (Real.exp x * Real.exp (-(h J) - x)) / det2 (e J) v := by ring
      _ = Real.exp (-(h J)) / det2 (e J) v := by rw [hex1]
      _ = (Real.exp (h' J - h J) * Real.exp (-(h' J))) / det2 (e J) v := by rw [hex2]
      _ = Real.exp (h' J - h J) * (det2 (e' J) v / det2 (e J) v) * (Real.exp (-(h' J)) / det2 (e' J) v) := by
          field_simp [hd0_ne, hdc_ne]
  have hY_der : deriv Y_arc (param : ℂ) = matAppComplex U_inv ((Real.exp x : ℂ) • deriv Z_in (param : ℂ)) := by
    have hda := hZin_da.hasDerivAt
    have hda1 : HasDerivAt (fun z => (Z_in z).1) (deriv Z_in (param : ℂ)).1 (param : ℂ) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (param : ℂ) hda
    have hda2 : HasDerivAt (fun z => (Z_in z).2) (deriv Z_in (param : ℂ)).2 (param : ℂ) :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (param : ℂ) hda
    have hd1 := (hasDerivAt_const (param : ℂ) (y_anchor.1 : ℂ)).fun_add
      ((((hda1.const_mul (U_inv 0 0 : ℂ)).fun_add (hda2.const_mul (U_inv 0 1 : ℂ)))).const_mul (Real.exp x : ℂ))
    have hd2 := (hasDerivAt_const (param : ℂ) (y_anchor.2 : ℂ)).fun_add
      ((((hda1.const_mul (U_inv 1 0 : ℂ)).fun_add (hda2.const_mul (U_inv 1 1 : ℂ)))).const_mul (Real.exp x : ℂ))
    have hhd := hd1.prodMk hd2
    have heq_f : (fun z => ((y_anchor.1 : ℂ) + (Real.exp x : ℂ) * ((U_inv 0 0 : ℂ) * (Z_in z).1 + (U_inv 0 1 : ℂ) * (Z_in z).2),
        (y_anchor.2 : ℂ) + (Real.exp x : ℂ) * ((U_inv 1 0 : ℂ) * (Z_in z).1 + (U_inv 1 1 : ℂ) * (Z_in z).2))) = Y_arc := by
      funext z; ext <;> simp [Y_arc, ofReal2, matAppComplex]
    rw [heq_f] at hhd
    rw [hhd.deriv]; ext <;> simp [matAppComplex] <;> ring
  rw [hY_der, hBz_val, matAppComplex_ofReal2, matApp_smul]; rfl

end

end SmallParameterStandardMap.R22.Step6
