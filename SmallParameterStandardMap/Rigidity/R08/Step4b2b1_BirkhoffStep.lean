module

public import SmallParameterStandardMap.Rigidity.R08.Step4b1c_BirkhoffDetTest
public import SmallParameterStandardMap.Rigidity.R08.Step4b2a_LiftedSymmetries

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4b2b1, `≤ 600` lines): Birkhoff Jet-3 Step for 4-Phase Orientation

Extracts the diagonalized Birkhoff normal-form determinant test (`fourPhase_birkhoff_det_step`)
for a local analytic germ `Φ` fixing `0` that intertwines a centered lifted hyperbolic saddle
return `H₀(x) = F_lift^n(z_lift + x) - z_lift - (2π k_q, 2π k_p)` either forward (`f = 0`:
`Φ ∘ H₀ = H₀ ∘ Φ`) or backward (`f = 1`: `H₀ ∘ Φ ∘ H₀ = Φ`). At `A ∉ D_exc_2_R08`, this forces
`(fderiv ℝ Φ 0).det = (-1 : ℝ) ^ f.val`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology

section BirkhoffDetStep

/-- Composition of two analytic maps fixing `0` has `Jet3` equal to `JF.comp3 JG`. -/
lemma comp_jet3_O4 {F G : ℝ × ℝ → ℝ × ℝ} {JF JG : Jet3}
    (hGan : AnalyticAt ℝ G 0) (hG0 : G 0 = 0)
    (hF : ∃ C, ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ‖F x - JF.eval x‖ ≤ C * ‖x‖ ^ 4)
    (hG : ∃ C, ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ‖G x - JG.eval x‖ ≤ C * ‖x‖ ^ 4) :
    ∃ C, ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ‖F (G x) - (JF.comp3 JG).eval x‖ ≤ C * ‖x‖ ^ 4 := by
  obtain ⟨CF, hCF⟩ := hF; obtain ⟨CG, hCG⟩ := hG
  obtain ⟨LJF, sJF, hsJF, hLJF_lip⟩ := ((JF.analyticAt_eval 0).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨rJF, hrJF, hsubJF⟩ := Metric.mem_nhds_iff.mp hsJF
  obtain ⟨LG, sG, hsG, hLG_lip⟩ := (hGan.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨rG, hrG, hsubG⟩ := Metric.mem_nhds_iff.mp hsG
  obtain ⟨Cc, hCc⟩ := JF.comp3_eval_O4 JG
  have hGt : Tendsto G (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by simpa [hG0] using hGan.continuousAt.tendsto
  have hJGt : Tendsto JG.eval (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    simpa [Prod.zero_eq_mk] using (JG.analyticAt_eval 0).continuousAt.tendsto
  refine ⟨|CF| * (LG : ℝ) ^ 4 + (LJF : ℝ) * |CG| + |Cc|, ?_⟩
  filter_upwards [hCG, hCc, hGt.eventually hCF,
    Metric.ball_mem_nhds (0 : ℝ × ℝ) hrG,
    hGt.eventually (Metric.ball_mem_nhds (0 : ℝ × ℝ) hrJF),
    hJGt.eventually (Metric.ball_mem_nhds (0 : ℝ × ℝ) hrJF)]
    with x hgx hcc hfx hxG hGxJF hJGxJF
  have hn4 : 0 ≤ ‖x‖ ^ 4 := pow_nonneg (norm_nonneg x) 4
  have hGbd : ‖G x‖ ≤ (LG : ℝ) * ‖x‖ := by
    simpa [dist_eq_norm, hG0] using hLG_lip.dist_le_mul x (hsubG hxG) 0 (hsubG (Metric.mem_ball_self hrG))
  have h1 : ‖F (G x) - JF.eval (G x)‖ ≤ |CF| * (LG : ℝ) ^ 4 * ‖x‖ ^ 4 := by
    calc _ ≤ CF * ‖G x‖ ^ 4 := hfx
      _ ≤ |CF| * ((LG : ℝ) * ‖x‖) ^ 4 :=
          (mul_le_mul_of_nonneg_right (le_abs_self CF) (pow_nonneg (norm_nonneg _) 4)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGbd 4) (abs_nonneg CF))
      _ = _ := by ring
  have h2 : ‖JF.eval (G x) - JF.eval (JG.eval x)‖ ≤ (LJF : ℝ) * |CG| * ‖x‖ ^ 4 := by
    have hlip : ‖JF.eval (G x) - JF.eval (JG.eval x)‖ ≤ (LJF : ℝ) * ‖G x - JG.eval x‖ := by
      simpa [dist_eq_norm] using hLJF_lip.dist_le_mul _ (hsubJF hGxJF) _ (hsubJF hJGxJF)
    exact (hlip.trans (mul_le_mul_of_nonneg_left
      (hgx.trans (mul_le_mul_of_nonneg_right (le_abs_self CG) hn4)) LJF.coe_nonneg)).trans_eq (by ring)
  have h3 : ‖JF.eval (JG.eval x) - (JF.comp3 JG).eval x‖ ≤ |Cc| * ‖x‖ ^ 4 := by
    rw [norm_sub_rev]; exact hcc.trans (mul_le_mul_of_nonneg_right (le_abs_self Cc) hn4)
  calc ‖F (G x) - (JF.comp3 JG).eval x‖
      = ‖(F (G x) - JF.eval (G x)) + (JF.eval (G x) - JF.eval (JG.eval x)) +
          (JF.eval (JG.eval x) - (JF.comp3 JG).eval x)‖ := by congr 1; abel
    _ ≤ ‖F (G x) - JF.eval (G x)‖ + ‖JF.eval (G x) - JF.eval (JG.eval x)‖ +
        ‖JF.eval (JG.eval x) - (JF.comp3 JG).eval x‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by linarith

private lemma norm2_le_two_norm (v : ℝ × ℝ) : norm2 v ≤ 2 * ‖v‖ := by
  have h1 : |v.1| ≤ ‖v‖ := Real.norm_eq_abs v.1 ▸ norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := Real.norm_eq_abs v.2 ▸ norm_snd_le v
  have hs1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold norm2 normSq2
  have hsq : v.1 ^ 2 + v.2 ^ 2 ≤ (2 * ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Helper closing the flat Birkhoff branch against `uniformSaddleData_part1_of_not_mem_D_exc_2`. -/
private lemma birkhoff_flat_contradiction {γ : ℝ} (hγ : 1 < γ)
    {d : SineSchedule} (hd : d = .constant ∨ d = .alternating γ)
    {A : ℝ} (hA : 0 < A) (hnot2 : A ∉ D_exc_2_R08 γ hγ)
    {i₀ : Fin d.period} {z_lift : ℝ × ℝ} {n : ℕ} (hn : 0 < n)
    {k_q k_p : ℤ}
    (hper_z : scheduleLiftIter A d i₀.val n z_lift =
      (z_lift.1 + 2 * Real.pi * k_q, z_lift.2 + 2 * Real.pi * k_p))
    (hz_per : (scheduleMap A d)^[n] (i₀, radianLiftProj z_lift) = (i₀, radianLiftProj z_lift))
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
      (i₀, radianLiftProj z_lift) n).trace|)
    {S : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    (hSdet : S.det = 1) (hlam_lt : |lam| < 1)
    (hlam_tr : lam + lam⁻¹ = (scheduleLiftDerivIter A d i₀.val n z_lift).trace)
    {H_d : ℝ × ℝ → ℝ × ℝ} {JH : Jet3} {CH CH' : ℝ}
    (hHd_eq : ∀ x, matApp S (H_d x) =
      scheduleLiftIter A d i₀.val n (z_lift + matApp S x) - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift)
    (hHd_fd : ∀ x v, fderiv ℝ H_d x v =
      matApp (S⁻¹ * scheduleLiftDerivIter A d i₀.val n (z_lift + matApp S x) * S) v)
    (hCH : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖H_d z - JH.eval z‖ ≤ CH * ‖z‖ ^ 4)
    (hCH' : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ v, ‖fderiv ℝ H_d z v - matApp (JH.jac z) v‖ ≤ CH' * ‖z‖ ^ 3 * ‖v‖)
    {y a W0 W1 W2 : ℝ × ℝ} (hdet_wy : det2 W0 y ≠ 0)
    {C1 C2 : ℝ}
    (hC1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖JH.eval (t • y + (t ^ 2) • a) - ((lam * t) • y + ((lam * t) ^ 2) • a)‖ ≤ C1 * |t| ^ 3)
    (hC2 : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖matApp (JH.jac (t • y + (t ^ 2) • a)) (W0 + t • W1 + (t ^ 2) • W2) -
        lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)‖ ≤ C2 * |t| ^ 3) :
    False := by
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (by rw [hSdet]; exact isUnit_one)
  let y' := matApp S y; let a' := matApp S a
  let W0' := matApp S W0; let W1' := matApp S W1; let W2' := matApp S W2
  have hdet' : det2 W0' y' ≠ 0 := by
    have h : det2 (matApp S W0) (matApp S y) = S.det * det2 W0 y := by
      simp only [det2, matApp, Matrix.det_fin_two]; ring
    rw [h, hSdet, one_mul]; exact hdet_wy
  set cW : ℝ := (det2 W0' y')⁻¹
  have hdet1 : det2 (cW • W0') y' = 1 := by
    have h : det2 (cW • W0') y' = cW * det2 W0' y' := by simp [det2]; ring
    rw [h]; exact inv_mul_cancel₀ hdet'
  let Γ : ℝ → ℝ × ℝ := fun t => t • y + (t ^ 2) • a
  have hΓ_lin : ∀ t, matApp S (Γ t) = t • y' + (t ^ 2) • a' := fun t => by
    dsimp only [Γ, y', a']; ext <;> simp [matApp] <;> ring
  let KS := ‖matAppCLM S‖
  have hKS : ∀ v : ℝ × ℝ, ‖matApp S v‖ ≤ KS * ‖v‖ := fun v => (matAppCLM S).le_opNorm v
  have hΓ_t : Tendsto Γ (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    simpa [Γ, Prod.zero_eq_mk] using (show ContinuousAt Γ 0 by dsimp only [Γ]; fun_prop).tendsto
  have hO1 : ∃ C₁ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (scheduleLiftIter A d i₀.val n (z_lift + t • y' + (t ^ 2) • a') -
        (scheduleLiftIter A d i₀.val n z_lift + (lam * t) • y' + ((lam * t) ^ 2) • a')) ≤ C₁ * |t| ^ 3 := by
    let MΓ := ‖y‖ + ‖a‖
    refine ⟨2 * (KS * (|CH| * MΓ ^ 4 + |C1|)), ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one, hC1, hΓ_t.eventually hCH]
      with t ht h1t hHt
    have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
    have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have hΓ_bd : ‖Γ t‖ ≤ MΓ * |t| := by
      calc ‖t • y + (t ^ 2) • a‖ ≤ ‖t • y‖ + ‖(t ^ 2) • a‖ := norm_add_le _ _
        _ = |t| * ‖y‖ + |t| ^ 2 * ‖a‖ := by simp [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * ‖y‖ + |t| * ‖a‖ := by nlinarith [norm_nonneg a]
        _ = MΓ * |t| := by ring
    have heq_vec : scheduleLiftIter A d i₀.val n (z_lift + t • y' + (t ^ 2) • a') -
        (scheduleLiftIter A d i₀.val n z_lift + (lam * t) • y' + ((lam * t) ^ 2) • a') =
        matApp S (H_d (Γ t) - Γ (lam * t)) := by
      have harg : z_lift + t • y' + (t ^ 2) • a' = z_lift + matApp S (Γ t) := by rw [hΓ_lin t, add_assoc]
      have hsub : matApp S (H_d (Γ t) - Γ (lam * t)) = matApp S (H_d (Γ t)) - matApp S (Γ (lam * t)) := by
        ext <;> simp [matApp] <;> ring
      rw [hsub, hHd_eq (Γ t), hΓ_lin (lam * t), harg, hper_z]
      ext <;> simp <;> ring
    rw [heq_vec]
    have ht4 : |t| ^ 4 ≤ |t| ^ 3 := pow_le_pow_of_le_one (abs_nonneg t) ht1 (by omega)
    have hMΓ_nn : 0 ≤ MΓ := add_nonneg (norm_nonneg y) (norm_nonneg a)
    have hH_le : ‖H_d (Γ t) - JH.eval (Γ t)‖ ≤ |CH| * MΓ ^ 4 * |t| ^ 3 := by
      calc _ ≤ CH * ‖Γ t‖ ^ 4 := hHt
        _ ≤ |CH| * (MΓ * |t|) ^ 4 :=
            (mul_le_mul_of_nonneg_right (le_abs_self CH) (pow_nonneg (norm_nonneg _) 4)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΓ_bd 4) (abs_nonneg CH))
        _ = |CH| * MΓ ^ 4 * |t| ^ 4 := by ring
        _ ≤ |CH| * MΓ ^ 4 * |t| ^ 3 :=
            mul_le_mul_of_nonneg_left ht4 (mul_nonneg (abs_nonneg CH) (pow_nonneg hMΓ_nn 4))
    have h1_le : ‖JH.eval (Γ t) - Γ (lam * t)‖ ≤ |C1| * |t| ^ 3 :=
      h1t.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) (pow_nonneg (abs_nonneg t) 3))
    have htot : ‖H_d (Γ t) - Γ (lam * t)‖ ≤ (|CH| * MΓ ^ 4 + |C1|) * |t| ^ 3 := by
      calc ‖H_d (Γ t) - Γ (lam * t)‖
          = ‖(H_d (Γ t) - JH.eval (Γ t)) + (JH.eval (Γ t) - Γ (lam * t))‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    calc norm2 (matApp S (H_d (Γ t) - Γ (lam * t)))
        ≤ 2 * ‖matApp S (H_d (Γ t) - Γ (lam * t))‖ := norm2_le_two_norm _
      _ ≤ 2 * (KS * ‖H_d (Γ t) - Γ (lam * t)‖) := mul_le_mul_of_nonneg_left (hKS _) two_pos.le
      _ ≤ 2 * (KS * ((|CH| * MΓ ^ 4 + |C1|) * |t| ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot (norm_nonneg _)) two_pos.le
      _ = _ := by ring
  have hO2 : ∃ C₂ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (matApp (scheduleLiftDerivIter A d i₀.val n (z_lift + t • y' + (t ^ 2) • a'))
          (W0' + t • W1' + (t ^ 2) • W2') -
        lam⁻¹ • (W0' + (lam * t) • W1' + ((lam * t) ^ 2) • W2')) ≤ C₂ * |t| ^ 3 := by
    let W : ℝ → ℝ × ℝ := fun t => W0 + t • W1 + (t ^ 2) • W2
    have hW_lin : ∀ t, matApp S (W t) = W0' + t • W1' + (t ^ 2) • W2' := fun t => by
      dsimp only [W, W0', W1', W2']; ext <;> simp [matApp] <;> ring
    let MΓ := ‖y‖ + ‖a‖; let MW := ‖W0‖ + ‖W1‖ + ‖W2‖
    have hMΓ_nn : 0 ≤ MΓ := add_nonneg (norm_nonneg y) (norm_nonneg a)
    refine ⟨2 * (KS * (|CH'| * MΓ ^ 3 * MW + |C2|)), ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one, hC2, hΓ_t.eventually hCH']
      with t ht h2t hH't
    have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
    have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    have ht2' : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have hΓ_bd : ‖Γ t‖ ≤ MΓ * |t| := by
      calc ‖t • y + (t ^ 2) • a‖ ≤ ‖t • y‖ + ‖(t ^ 2) • a‖ := norm_add_le _ _
        _ = |t| * ‖y‖ + |t| ^ 2 * ‖a‖ := by simp [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * ‖y‖ + |t| * ‖a‖ := by nlinarith [norm_nonneg a]
        _ = MΓ * |t| := by ring
    have hW_bd : ‖W t‖ ≤ MW := by
      calc ‖W0 + t • W1 + (t ^ 2) • W2‖
          ≤ ‖W0‖ + ‖t • W1‖ + ‖(t ^ 2) • W2‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ = ‖W0‖ + |t| * ‖W1‖ + |t| ^ 2 * ‖W2‖ := by simp [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖W0‖ + 1 * ‖W1‖ + 1 * ‖W2‖ := by nlinarith [norm_nonneg W1, norm_nonneg W2]
        _ = MW := by ring
    have heq_vec : matApp (scheduleLiftDerivIter A d i₀.val n (z_lift + t • y' + (t ^ 2) • a'))
          (W0' + t • W1' + (t ^ 2) • W2') -
        lam⁻¹ • (W0' + (lam * t) • W1' + ((lam * t) ^ 2) • W2') =
        matApp S (fderiv ℝ H_d (Γ t) (W t) - lam⁻¹ • W (lam * t)) := by
      rw [hHd_fd (Γ t) (W t)]
      have hsub : matApp S (matApp (S⁻¹ * scheduleLiftDerivIter A d i₀.val n (z_lift + matApp S (Γ t)) * S) (W t) -
          lam⁻¹ • W (lam * t)) =
          matApp S (matApp (S⁻¹ * scheduleLiftDerivIter A d i₀.val n (z_lift + matApp S (Γ t)) * S) (W t)) -
          lam⁻¹ • matApp S (W (lam * t)) := by ext <;> simp [matApp] <;> ring
      rw [hsub, ← matApp_mul_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS_mul_inv, Matrix.one_mul,
        matApp_mul_eq, hW_lin t, hW_lin (lam * t), hΓ_lin t, add_assoc]
    rw [heq_vec]
    have h1_le : ‖fderiv ℝ H_d (Γ t) (W t) - matApp (JH.jac (Γ t)) (W t)‖ ≤
        |CH'| * MΓ ^ 3 * MW * |t| ^ 3 := by
      have hA' : CH' * ‖Γ t‖ ^ 3 ≤ |CH'| * ‖Γ t‖ ^ 3 :=
        mul_le_mul_of_nonneg_right (le_abs_self CH') (pow_nonneg (norm_nonneg _) 3)
      have hB' : |CH'| * ‖Γ t‖ ^ 3 ≤ |CH'| * (MΓ * |t|) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΓ_bd 3) (abs_nonneg CH')
      have hAB_nn : 0 ≤ |CH'| * (MΓ * |t|) ^ 3 :=
        mul_nonneg (abs_nonneg CH') (pow_nonneg (mul_nonneg hMΓ_nn (abs_nonneg t)) 3)
      calc _ ≤ CH' * ‖Γ t‖ ^ 3 * ‖W t‖ := hH't (W t)
        _ ≤ |CH'| * (MΓ * |t|) ^ 3 * MW := mul_le_mul (hA'.trans hB') hW_bd (norm_nonneg _) hAB_nn
        _ = _ := by ring
    have h2_le : ‖matApp (JH.jac (Γ t)) (W t) - lam⁻¹ • W (lam * t)‖ ≤ |C2| * |t| ^ 3 :=
      h2t.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) (pow_nonneg (abs_nonneg t) 3))
    have htot : ‖fderiv ℝ H_d (Γ t) (W t) - lam⁻¹ • W (lam * t)‖ ≤
        (|CH'| * MΓ ^ 3 * MW + |C2|) * |t| ^ 3 := by
      calc _ = ‖(fderiv ℝ H_d (Γ t) (W t) - matApp (JH.jac (Γ t)) (W t)) +
          (matApp (JH.jac (Γ t)) (W t) - lam⁻¹ • W (lam * t))‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    calc norm2 (matApp S (fderiv ℝ H_d (Γ t) (W t) - lam⁻¹ • W (lam * t)))
        ≤ 2 * ‖matApp S (fderiv ℝ H_d (Γ t) (W t) - lam⁻¹ • W (lam * t))‖ := norm2_le_two_norm _
      _ ≤ 2 * (KS * ‖fderiv ℝ H_d (Γ t) (W t) - lam⁻¹ • W (lam * t)‖) :=
          mul_le_mul_of_nonneg_left (hKS _) two_pos.le
      _ ≤ 2 * (KS * ((|CH'| * MΓ ^ 3 * MW + |C2|) * |t| ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot (norm_nonneg _)) two_pos.le
      _ = _ := by ring
  have hO2_scaled : ∃ C₂ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (matApp (scheduleLiftDerivIter A d i₀.val n (z_lift + t • y' + (t ^ 2) • a'))
          (cW • W0' + t • (cW • W1') + (t ^ 2) • (cW • W2')) -
        lam⁻¹ • (cW • W0' + (lam * t) • (cW • W1') + ((lam * t) ^ 2) • (cW • W2'))) ≤ C₂ * |t| ^ 3 := by
    obtain ⟨C₂, hC₂⟩ := hO2
    refine ⟨|cW| * C₂, ?_⟩
    filter_upwards [hC₂] with t ht
    have hfac : matApp (scheduleLiftDerivIter A d i₀.val n (z_lift + t • y' + (t ^ 2) • a'))
          (cW • W0' + t • (cW • W1') + (t ^ 2) • (cW • W2')) -
        lam⁻¹ • (cW • W0' + (lam * t) • (cW • W1') + ((lam * t) ^ 2) • (cW • W2')) =
        cW • (matApp (scheduleLiftDerivIter A d i₀.val n (z_lift + t • y' + (t ^ 2) • a'))
          (W0' + t • W1' + (t ^ 2) • W2') -
        lam⁻¹ • (W0' + (lam * t) • W1' + ((lam * t) ^ 2) • W2')) := by
      ext <;> simp [matApp] <;> ring
    rw [hfac]
    have hns : ∀ v : ℝ × ℝ, norm2 (cW • v) = |cW| * norm2 v := fun v => by
      unfold norm2 normSq2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (cW * v.1) ^ 2 + (cW * v.2) ^ 2 = cW ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg cW), Real.sqrt_sq_eq_abs]
    rw [hns]
    calc |cW| * norm2 _ ≤ |cW| * (C₂ * |t| ^ 3) := mul_le_mul_of_nonneg_left ht (abs_nonneg cW)
      _ = |cW| * C₂ * |t| ^ 3 := by ring
  exact uniformSaddleData_part1_of_not_mem_D_exc_2 hγ hA hnot2 hd (i₀, radianLiftProj z_lift)
    z_lift n hn rfl hz_per hhyp lam hlam_lt
    (by rw [hlam_tr]; exact congrArg Matrix.trace (cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ z_lift n).symm)
    y' a' (cW • W0') (cW • W1') (cW • W2') hdet1 hO1 hO2_scaled

/-- Diagonalized Birkhoff jet-3 determinant step: if a centered analytic germ `Φ` fixing `0`
with `(fderiv ℝ Φ 0).det ≠ 0` intertwines the centered lifted saddle return `H₀` at a
non-exceptional periodic saddle `z_lift` (`A ∉ D_exc_2_R08 γ hγ`) either forward (`f = 0`) or
backward (`f = 1`), then `(fderiv ℝ Φ 0).det = (-1 : ℝ) ^ f.val`. -/
theorem fourPhase_birkhoff_det_step {γ : ℝ} (hγ : 1 < γ)
    {d : SineSchedule} (hd : d = .constant ∨ d = .alternating γ)
    {A : ℝ} (hA : 0 < A) (hnot2 : A ∉ D_exc_2_R08 γ hγ)
    {i₀ : Fin d.period} {z_lift : ℝ × ℝ} {n : ℕ} (hn : 0 < n)
    {k_q k_p : ℤ}
    (hper_z : scheduleLiftIter A d i₀.val n z_lift =
      (z_lift.1 + 2 * Real.pi * k_q, z_lift.2 + 2 * Real.pi * k_p))
    (hz_per : (scheduleMap A d)^[n] (i₀, radianLiftProj z_lift) = (i₀, radianLiftProj z_lift))
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
      (i₀, radianLiftProj z_lift) n).trace|)
    {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ_an : AnalyticAt ℝ Φ 0) (hΦ0 : Φ 0 = 0)
    (hΦ_det_ne : (fderiv ℝ Φ 0).det ≠ 0)
    (f : Fin 2)
    (hΦ_inter :
      let H₀ : ℝ × ℝ → ℝ × ℝ := fun x =>
        scheduleLiftIter A d i₀.val n (z_lift + x) - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift
      (f = 0 → ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), Φ (H₀ x) = H₀ (Φ x)) ∧
      (f = 1 → ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), H₀ (Φ (H₀ x)) = Φ x)) :
    (fderiv ℝ Φ 0).det = (-1 : ℝ) ^ f.val := by
  let H₀ : ℝ × ℝ → ℝ × ℝ := fun x =>
    scheduleLiftIter A d i₀.val n (z_lift + x) - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift
  have hH₀0 : H₀ 0 = 0 := by
    dsimp only [H₀]; rw [add_zero, hper_z]; ext <;> simp
  have hH₀_an : AnalyticAt ℝ H₀ 0 := by
    have hshift : AnalyticAt ℝ (fun x => z_lift + x) 0 := analyticAt_const.add analyticAt_id
    have hcomp : AnalyticAt ℝ (fun x => scheduleLiftIter A d i₀.val n (z_lift + x)) 0 :=
      (show AnalyticAt ℝ (scheduleLiftIter A d i₀.val n) (z_lift + 0) by
        rw [add_zero]; exact scheduleLiftIter_analyticAt_all A d i₀.val n z_lift).comp hshift
    exact (hcomp.sub analyticAt_const).sub analyticAt_const
  set M0 := scheduleLiftDerivIter A d i₀.val n z_lift
  have hM0_det : M0.det = 1 := scheduleLiftDerivIter_det_one A d i₀.val n z_lift
  have hM0_hyp : 2 < |M0.trace| := by
    rw [show M0 = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
      (i₀, radianLiftProj z_lift) n from (cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ z_lift n).symm]
    exact hhyp
  obtain ⟨S, lam, hSdet, hlam0, hlam_lt, hlam_tr, hS_diag⟩ :=
    exists_sl2_diag_of_hyperbolic M0 hM0_det hM0_hyp
  have hSu : IsUnit S.det := by rw [hSdet]; exact isUnit_one
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSu
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSu
  have hSSinv : ∀ v : ℝ × ℝ, matApp S (matApp S⁻¹ v) = v := fun v => by
    rw [← matApp_mul_eq, hS_mul_inv]; ext <;> simp [matApp]
  have hSinv_det : S⁻¹.det = 1 := by
    have := congrArg Matrix.det hS_inv_mul
    rw [Matrix.det_mul, hSdet, mul_one, Matrix.det_one] at this; exact this
  let H_d : ℝ × ℝ → ℝ × ℝ := fun x => matApp S⁻¹ (H₀ (matApp S x))
  let Φ_d : ℝ × ℝ → ℝ × ℝ := fun x => matApp S⁻¹ (Φ (matApp S x))
  have hS_an : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ), AnalyticAt ℝ (fun w => matApp M w) x :=
    fun M x => (matAppCLM M).analyticAt x
  have hS0 : matApp S 0 = 0 := by ext <;> simp [matApp]
  have hH_comp : AnalyticAt ℝ (fun x => H₀ (matApp S x)) 0 :=
    (show AnalyticAt ℝ H₀ (matApp S 0) by rw [hS0]; exact hH₀_an).comp (hS_an S 0)
  have hΦ_comp : AnalyticAt ℝ (fun x => Φ (matApp S x)) 0 :=
    (show AnalyticAt ℝ Φ (matApp S 0) by rw [hS0]; exact hΦ_an).comp (hS_an S 0)
  have hHd_an : AnalyticAt ℝ H_d 0 := (hS_an S⁻¹ _).comp hH_comp
  have hΦd_an : AnalyticAt ℝ Φ_d 0 := (hS_an S⁻¹ _).comp hΦ_comp
  have hHd0 : H_d 0 = 0 := by dsimp only [H_d]; rw [hS0, hH₀0]; ext <;> simp [matApp]
  have hΦd0 : Φ_d 0 = 0 := by dsimp only [Φ_d]; rw [hS0, hΦ0]; ext <;> simp [matApp]
  obtain ⟨JH, ⟨CH, hCH⟩, ⟨CH', hCH'⟩⟩ := exists_jet3_of_analyticAt hHd_an hHd0
  obtain ⟨JΦ, ⟨CΦ, hCΦ⟩, ⟨CΦ', hCΦ'⟩⟩ := exists_jet3_of_analyticAt hΦd_an hΦd0
  have hHd_fd : ∀ x v : ℝ × ℝ,
      fderiv ℝ H_d x v = matApp (S⁻¹ * scheduleLiftDerivIter A d i₀.val n (z_lift + matApp S x) * S) v := by
    intro x v
    have h1 : HasFDerivAt (fun w => z_lift + matApp S w) (matAppCLM S) x :=
      (matAppCLM S).hasFDerivAt.const_add z_lift
    have h2 : HasFDerivAt (fun w => H₀ (matApp S w))
        ((matAppCLM (scheduleLiftDerivIter A d i₀.val n (z_lift + matApp S x))).comp (matAppCLM S)) x :=
      (((scheduleLiftIter_hasFDerivAt A d i₀.val n (z_lift + matApp S x)).sub_const _).sub_const _).comp x h1
    have h3 : HasFDerivAt H_d
        ((matAppCLM S⁻¹).comp ((matAppCLM (scheduleLiftDerivIter A d i₀.val n (z_lift + matApp S x))).comp (matAppCLM S))) x :=
      (matAppCLM S⁻¹).hasFDerivAt.comp x h2
    rw [h3.fderiv]; simp [matApp_mul_eq, Matrix.mul_assoc]
  have hJH_jac0 : JH.jac 0 = !![lam, 0; 0, lam⁻¹] := by
    have h0 := hCH'.self_of_nhds
    have hv : ∀ v : ℝ × ℝ, matApp (JH.jac 0) v = matApp !![lam, 0; 0, lam⁻¹] v := fun v => by
      have h := h0 v; simp only [norm_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul] at h
      have heq : fderiv ℝ H_d 0 v = matApp (JH.jac 0) v := sub_eq_zero.mp (norm_le_zero_iff.mp h)
      rw [← heq, hHd_fd 0 v, hS0, add_zero, hS_diag]
    ext i j; have h1 := hv (1, 0); have h2 := hv (0, 1)
    fin_cases i <;> fin_cases j
    · simpa [matApp] using congrArg Prod.fst h1
    · simpa [matApp] using congrArg Prod.fst h2
    · simpa [matApp] using congrArg Prod.snd h1
    · simpa [matApp] using congrArg Prod.snd h2
  have hJH_lin : JH.p1.c10 = lam ∧ JH.p1.c01 = 0 ∧ JH.p2.c10 = 0 ∧ JH.p2.c01 = lam⁻¹ :=
    ⟨by simpa [Jet3.jac, Poly3.dx] using congrFun (congrFun hJH_jac0 0) 0,
     by simpa [Jet3.jac, Poly3.dy] using congrFun (congrFun hJH_jac0 0) 1,
     by simpa [Jet3.jac, Poly3.dx] using congrFun (congrFun hJH_jac0 1) 0,
     by simpa [Jet3.jac, Poly3.dy] using congrFun (congrFun hJH_jac0 1) 1⟩
  have hJH_det : ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), |(JH.jac x).det - 1| ≤ C * ‖x‖ ^ 3 := by
    let M : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
      S⁻¹ * scheduleLiftDerivIter A d i₀.val n (z_lift + matApp S x) * S
    have hMdet : ∀ x, (M x).det = 1 := fun x => by
      simp [M, Matrix.det_mul, scheduleLiftDerivIter_det_one, hSinv_det, hSdet]
    have hMcont : Continuous M := by
      have hsc : Continuous (fun x : ℝ × ℝ => scheduleLiftDerivIter A d i₀.val n (z_lift + matApp S x)) :=
        (scheduleLiftDerivIter_continuous A d i₀.val n).comp
          ((continuous_const_add z_lift).comp (matAppCLM S).continuous)
      exact (continuous_const.matrix_mul hsc).matrix_mul continuous_const
    have hJcont : Continuous (fun x => JH.jac x) := by
      unfold Jet3.jac Poly3.dx Poly3.dy
      apply continuous_pi; intro i; apply continuous_pi; intro j
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    let B := |M 0 0 0| + |M 0 0 1| + |(JH.jac 0) 1 1| + |(JH.jac 0) 1 0| + 1
    have hB : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ),
        |M x 0 0| ≤ B ∧ |M x 0 1| ≤ B ∧ |(JH.jac x) 1 1| ≤ B ∧ |(JH.jac x) 1 0| ≤ B := by
      have c1 : ContinuousAt (fun x => |M x 0 0|) 0 := ((continuous_apply 0).comp ((continuous_apply 0).comp hMcont)).abs.continuousAt
      have c2 : ContinuousAt (fun x => |M x 0 1|) 0 := ((continuous_apply 1).comp ((continuous_apply 0).comp hMcont)).abs.continuousAt
      have c3 : ContinuousAt (fun x => |(JH.jac x) 1 1|) 0 := ((continuous_apply 1).comp ((continuous_apply 1).comp hJcont)).abs.continuousAt
      have c4 : ContinuousAt (fun x => |(JH.jac x) 1 0|) 0 := ((continuous_apply 0).comp ((continuous_apply 1).comp hJcont)).abs.continuousAt
      have hB1 : |M 0 0 0| < B := by dsimp only [B]; linarith [abs_nonneg (M 0 0 1), abs_nonneg ((JH.jac 0) 1 1), abs_nonneg ((JH.jac 0) 1 0)]
      have hB2 : |M 0 0 1| < B := by dsimp only [B]; linarith [abs_nonneg (M 0 0 0), abs_nonneg ((JH.jac 0) 1 1), abs_nonneg ((JH.jac 0) 1 0)]
      have hB3 : |(JH.jac 0) 1 1| < B := by dsimp only [B]; linarith [abs_nonneg (M 0 0 0), abs_nonneg (M 0 0 1), abs_nonneg ((JH.jac 0) 1 0)]
      have hB4 : |(JH.jac 0) 1 0| < B := by dsimp only [B]; linarith [abs_nonneg (M 0 0 0), abs_nonneg (M 0 0 1), abs_nonneg ((JH.jac 0) 1 1)]
      filter_upwards [c1.eventually (gt_mem_nhds hB1), c2.eventually (gt_mem_nhds hB2),
        c3.eventually (gt_mem_nhds hB3), c4.eventually (gt_mem_nhds hB4)] with x h1 h2 h3 h4
      exact ⟨h1.le, h2.le, h3.le, h4.le⟩
    refine ⟨4 * B * |CH'|, ?_⟩
    filter_upwards [hCH', hB] with x hx ⟨b1, b2, b3, b4⟩
    have hn3 : 0 ≤ ‖x‖ ^ 3 := pow_nonneg (norm_nonneg x) 3
    have he : |M x 0 0 - JH.jac x 0 0| ≤ |CH'| * ‖x‖ ^ 3 ∧ |M x 1 0 - JH.jac x 1 0| ≤ |CH'| * ‖x‖ ^ 3 ∧
        |M x 0 1 - JH.jac x 0 1| ≤ |CH'| * ‖x‖ ^ 3 ∧ |M x 1 1 - JH.jac x 1 1| ≤ |CH'| * ‖x‖ ^ 3 := by
      have h1 := hx (1, 0); have h2 := hx (0, 1)
      rw [hHd_fd x (1, 0), show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one] at h1
      rw [hHd_fd x (0, 1), show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one] at h2
      have hC_le : CH' * ‖x‖ ^ 3 ≤ |CH'| * ‖x‖ ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) hn3
      have h1' := h1.trans hC_le; have h2' := h2.trans hC_le
      have he1 : matApp (M x) (1, 0) - matApp (JH.jac x) (1, 0) = (M x 0 0 - JH.jac x 0 0, M x 1 0 - JH.jac x 1 0) := by
        ext <;> simp [matApp]
      have he2 : matApp (M x) (0, 1) - matApp (JH.jac x) (0, 1) = (M x 0 1 - JH.jac x 0 1, M x 1 1 - JH.jac x 1 1) := by
        ext <;> simp [matApp]
      rw [he1, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1'
      rw [he2, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h2'
      exact ⟨(le_max_left _ _).trans h1', (le_max_right _ _).trans h1',
        (le_max_left _ _).trans h2', (le_max_right _ _).trans h2'⟩
    rw [← hMdet x, abs_sub_comm]
    have hid : (M x).det - (JH.jac x).det =
        (M x 0 0 - JH.jac x 0 0) * JH.jac x 1 1 + M x 0 0 * (M x 1 1 - JH.jac x 1 1) -
        (M x 0 1 - JH.jac x 0 1) * JH.jac x 1 0 - M x 0 1 * (M x 1 0 - JH.jac x 1 0) := by
      simp only [Matrix.det_fin_two]; ring
    rw [hid]
    calc _ ≤ |(M x 0 0 - JH.jac x 0 0) * JH.jac x 1 1 + M x 0 0 * (M x 1 1 - JH.jac x 1 1) -
            (M x 0 1 - JH.jac x 0 1) * JH.jac x 1 0| + |M x 0 1 * (M x 1 0 - JH.jac x 1 0)| := abs_sub _ _
      _ ≤ |(M x 0 0 - JH.jac x 0 0) * JH.jac x 1 1 + M x 0 0 * (M x 1 1 - JH.jac x 1 1)| +
          |(M x 0 1 - JH.jac x 0 1) * JH.jac x 1 0| + |M x 0 1 * (M x 1 0 - JH.jac x 1 0)| := by
            gcongr; exact abs_sub _ _
      _ ≤ |(M x 0 0 - JH.jac x 0 0) * JH.jac x 1 1| + |M x 0 0 * (M x 1 1 - JH.jac x 1 1)| +
          |(M x 0 1 - JH.jac x 0 1) * JH.jac x 1 0| + |M x 0 1 * (M x 1 0 - JH.jac x 1 0)| := by
            gcongr; exact abs_add_le _ _
      _ = |M x 0 0 - JH.jac x 0 0| * |JH.jac x 1 1| + |M x 0 0| * |M x 1 1 - JH.jac x 1 1| +
          |M x 0 1 - JH.jac x 0 1| * |JH.jac x 1 0| + |M x 0 1| * |M x 1 0 - JH.jac x 1 0| := by
            simp only [abs_mul]
      _ ≤ (|CH'| * ‖x‖ ^ 3) * B + B * (|CH'| * ‖x‖ ^ 3) + (|CH'| * ‖x‖ ^ 3) * B + B * (|CH'| * ‖x‖ ^ 3) := by
            gcongr <;> [exact he.1; exact he.2.2.2; exact he.2.2.1; exact he.2.1]
      _ = 4 * B * |CH'| * ‖x‖ ^ 3 := by ring
  have hJΦ_det : (JΦ.jac 0).det = (fderiv ℝ Φ 0).det := by
    have h0 := hCΦ'.self_of_nhds
    have hfd_Φd : fderiv ℝ Φ_d 0 = ((matAppCLM S⁻¹).comp (fderiv ℝ Φ 0)).comp (matAppCLM S) := by
      have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ 0) (matApp S 0) := by
        rw [hS0]; exact hΦ_an.differentiableAt.hasFDerivAt
      have h1 : HasFDerivAt Φ_d ((matAppCLM S⁻¹).comp ((fderiv ℝ Φ 0).comp (matAppCLM S))) 0 :=
        (matAppCLM S⁻¹).hasFDerivAt.comp 0 (hΦ_at.comp 0 (matAppCLM S).hasFDerivAt)
      rw [h1.fderiv]; rfl
    have hJΦ_eq : ∀ v : ℝ × ℝ, fderiv ℝ Φ_d 0 v = matApp (JΦ.jac 0) v := fun v => by
      have h := h0 v; simp only [norm_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul] at h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    have hdet1 : (fderiv ℝ Φ_d 0).det = (JΦ.jac 0).det :=
      linearMap_det_eq_matrix_det (fderiv ℝ Φ_d 0).toLinearMap (JΦ.jac 0) hJΦ_eq
    have hdet2 : (fderiv ℝ Φ_d 0).det = (fderiv ℝ Φ 0).det := by
      rw [hfd_Φd]
      change LinearMap.det (((matAppCLM S⁻¹).toLinearMap.comp (fderiv ℝ Φ 0).toLinearMap).comp
        (matAppCLM S).toLinearMap) = _
      have hd1 : LinearMap.det (matAppCLM S⁻¹).toLinearMap = 1 :=
        (linearMap_det_eq_matrix_det (matAppCLM S⁻¹).toLinearMap S⁻¹ (fun _ => rfl)).trans hSinv_det
      have hd2 : LinearMap.det (matAppCLM S).toLinearMap = 1 :=
        (linearMap_det_eq_matrix_det (matAppCLM S).toLinearMap S (fun _ => rfl)).trans hSdet
      rw [LinearMap.det_comp, LinearMap.det_comp, hd1, hd2, mul_one, one_mul]
    exact hdet1.symm.trans hdet2
  have hJΦ_det_ne : (JΦ.jac 0).det ≠ 0 := hJΦ_det.symm ▸ hΦ_det_ne
  have hjet_inter : (f = 0 → JΦ.comp3 JH = JH.comp3 JΦ) ∧ (f = 1 → JH.comp3 (JΦ.comp3 JH) = JΦ) := by
    have hSt : Tendsto (fun x => matApp S x) (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
      have h := ((matAppCLM S).continuous.continuousAt (x := 0)).tendsto
      change Tendsto (fun x => matApp S x) (𝓝 0) (𝓝 (matApp S 0)) at h
      rwa [hS0] at h
    refine ⟨fun hf0 => ?_, fun hf1 => ?_⟩
    · obtain ⟨C1, hC1⟩ := comp_jet3_O4 hHd_an hHd0 ⟨CΦ, hCΦ⟩ ⟨CH, hCH⟩
      obtain ⟨C2, hC2⟩ := comp_jet3_O4 hΦd_an hΦd0 ⟨CH, hCH⟩ ⟨CΦ, hCΦ⟩
      apply Jet3.eq_of_O4; refine ⟨C1 + C2, ?_⟩
      filter_upwards [hC1, hC2, hSt.eventually (hΦ_inter.1 hf0)] with x hx1 hx2 hxeq
      change Φ (H₀ (matApp S x)) = H₀ (Φ (matApp S x)) at hxeq
      have heq : Φ_d (H_d x) = H_d (Φ_d x) := by
        dsimp only [Φ_d, H_d]; rw [hSSinv, hSSinv, hxeq]
      calc ‖(JΦ.comp3 JH).eval x - (JH.comp3 JΦ).eval x‖
          = ‖-(Φ_d (H_d x) - (JΦ.comp3 JH).eval x) + (H_d (Φ_d x) - (JH.comp3 JΦ).eval x)‖ := by
              rw [heq]; congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
    · have h1 := comp_jet3_O4 hHd_an hHd0 ⟨CΦ, hCΦ⟩ ⟨CH, hCH⟩
      obtain ⟨C2, hC2⟩ := comp_jet3_O4
        (show AnalyticAt ℝ (fun x => Φ_d (H_d x)) 0 from
          (show AnalyticAt ℝ Φ_d (H_d 0) by rw [hHd0]; exact hΦd_an).comp hHd_an)
        (by simp [hHd0, hΦd0]) ⟨CH, hCH⟩ h1
      apply Jet3.eq_of_O4; refine ⟨C2 + CΦ, ?_⟩
      filter_upwards [hC2, hCΦ, hSt.eventually (hΦ_inter.2 hf1)] with x hx2 hxΦ hxeq
      change H₀ (Φ (H₀ (matApp S x))) = Φ (matApp S x) at hxeq
      have heq : H_d (Φ_d (H_d x)) = Φ_d x := by
        dsimp only [Φ_d, H_d]; rw [hSSinv, hSSinv, hxeq]
      calc ‖(JH.comp3 (JΦ.comp3 JH)).eval x - JΦ.eval x‖
          = ‖-(H_d (Φ_d (H_d x)) - (JH.comp3 (JΦ.comp3 JH)).eval x) + (Φ_d x - JΦ.eval x)‖ := by
              rw [heq]; congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  rcases birkhoff_jet3_det_eq_or_flat JH JΦ hlam0 hlam_lt hJH_lin hJH_det hJΦ_det_ne f hjet_inter with
    hdet_ok | ⟨y, a, W0, W1, W2, hdet_wy, ⟨C1, hC1⟩, ⟨C2, hC2⟩⟩
  · rwa [hJΦ_det] at hdet_ok
  · exfalso
    exact birkhoff_flat_contradiction hγ hd hA hnot2 hn hper_z hz_per hhyp hSdet hlam_lt hlam_tr
      (fun x => hSSinv (H₀ (matApp S x))) hHd_fd hCH hCH' hdet_wy hC1 hC2

end BirkhoffDetStep

end SmallParameterStandardMap.Rigidity.R08
