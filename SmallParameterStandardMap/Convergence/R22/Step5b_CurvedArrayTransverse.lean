module

public import SmallParameterStandardMap.Convergence.R22.Step5a2b2_ArcJetsAndGradBound

@[expose] public section

/-!
# R22 Step 5b: Curved-Array Covector Bounds & Transverse Derivative Polynomial (`R20` eq. (3)–(7))

Completes the full main theorem of `R20` (`R20` L135–172):
1. `gradBivariateC` and `norm2C_gradBivariateC_col_le`: complexified gradient of `S` along column
   arcs `C_j(s)` satisfies `norm2C (gradBivariateC n S (C_j s)) = O(M)` on `closedBall 0 R`.
2. `transverse_quotSlope_limit`: applies `R20.transverse_det_expansion` and `(5)–(6)` to reduce
   the spatial transverse derivative `dot2 dQ_bar V` to `𝒦(s_{ij}) + o(1)`.
3. `curvedArray_full_jet_and_transverse`: combines `curvedArray_shared_polynomial_absorption` with
   the row speed & sparse-derivative hypothesis `dot2 (dP - dQ) v → 0` and column transverse data
   `(3)–(6)` to produce bounded polynomials `p N i`, `q N j` (degree `≤ n`) and `L N j` (degree `≤ m`)
   satisfying all four lines of `R20` eq. (7) and the simultaneous compatibility identity
   `(p_i'(t_{ij}) + (H^P_{ij})') - (q_j'(s_{ij}) + (H^Q_{ij})' + L_j(s_{ij})) → 0`.
-/

namespace SmallParameterStandardMap.R22.Step5

open Set Metric Real Filter
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2

private lemma norm2_nonneg (u : ℝ × ℝ) : 0 ≤ norm2 u := Real.sqrt_nonneg _

private lemma abs_dot2_le_norm2_mul (a b : ℝ × ℝ) : |dot2 a b| ≤ norm2 a * norm2 b := by
  have hsq : |dot2 a b| ^ 2 ≤ (norm2 a * norm2 b) ^ 2 := by
    rw [sq_abs, mul_pow, norm2, norm2, Real.sq_sqrt (normSq2_nonneg a), Real.sq_sqrt (normSq2_nonneg b)]
    unfold dot2 normSq2; nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma norm2_le_abs_add_abs (u : ℝ × ℝ) : norm2 u ≤ |u.1| + |u.2| := by
  have hsq : (norm2 u) ^ 2 ≤ (|u.1| + |u.2|) ^ 2 := by
    rw [norm2, Real.sq_sqrt (normSq2_nonneg u)]; unfold normSq2
    nlinarith [sq_abs u.1, sq_abs u.2, abs_nonneg u.1, abs_nonneg u.2]
  exact le_of_sq_le_sq hsq (by positivity)

/-! ## 1. Complexified Gradient of `S` Along Column Arcs (`R20` L172) -/

/-- Complexification of `gradBivariate n S` on `ℂ × ℂ`. -/
def gradBivariateC (n : ℕ) (S : Fin (n + 1) → Fin (n + 1) → ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      ((k.val : ℝ) * S k l : ℂ) * z.1 ^ (k.val - 1) * z.2 ^ l.val,
   ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      ((l.val : ℝ) * S k l : ℂ) * z.1 ^ k.val * z.2 ^ (l.val - 1))

lemma gradBivariateC_ofReal2 (n : ℕ) (S : Fin (n + 1) → Fin (n + 1) → ℝ) (y : ℝ × ℝ) :
    gradBivariateC n S (ofReal2 y) = ofReal2 (gradBivariate n S y) := by
  ext <;> simp [gradBivariateC, gradBivariate, ofReal2]

lemma differentiableOn_gradBivariateC_comp {n : ℕ} (S : Fin (n + 1) → Fin (n + 1) → ℝ)
    {γ : ℂ → ℂ × ℂ} {Ω : Set ℂ} (hγ : DifferentiableOn ℂ γ Ω) :
    DifferentiableOn ℂ (fun z => gradBivariateC n S (γ z)) Ω := by
  have h1 : DifferentiableOn ℂ (fun z => (γ z).1) Ω := differentiableOn_fst.comp hγ (mapsTo_image _ _)
  have h2 : DifferentiableOn ℂ (fun z => (γ z).2) Ω := differentiableOn_snd.comp hγ (mapsTo_image _ _)
  refine DifferentiableOn.prodMk ?_ ?_
  · refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.fun_sum fun l _ => ?_
    exact ((differentiableOn_const _).mul (h1.pow (k.val - 1))).mul (h2.pow l.val)
  · refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.fun_sum fun l _ => ?_
    exact ((differentiableOn_const _).mul (h1.pow k.val)).mul (h2.pow (l.val - 1))

/-- Complex bilinear inner product `u₁ v₁ + u₂ v₂` on `ℂ × ℂ`. -/
def dot2C (u v : ℂ × ℂ) : ℂ := u.1 * v.1 + u.2 * v.2

lemma dot2C_ofReal2 (u v : ℝ × ℝ) : dot2C (ofReal2 u) (ofReal2 v) = (dot2 u v : ℂ) := by
  simp [dot2C, dot2, ofReal2]

lemma norm_dot2C_le (u v : ℂ × ℂ) : ‖dot2C u v‖ ≤ norm2C u * norm2C v := by
  have h1 : ‖dot2C u v‖ ≤ ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ :=
    (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
  have h2 : (‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖) ^ 2 ≤ (norm2C u * norm2C v) ^ 2 := by
    rw [mul_pow, norm2C_sq, norm2C_sq]
    nlinarith [sq_nonneg (‖u.1‖ * ‖v.2‖ - ‖u.2‖ * ‖v.1‖)]
  exact h1.trans (le_of_sq_le_sq h2 (mul_nonneg (norm2C_nonneg u) (norm2C_nonneg v)))

/-- On a column disk `‖s‖ ≤ R`, `norm2C (gradBivariateC n S (C_arc s)) ≤ 2 * (n + 1)^3 * (2 * B_t)^n * M`
whenever `|S k l| * R^{max k l} ≤ M` (`R20` L172). -/
lemma norm2C_gradBivariateC_col_le {n : ℕ} (S : Fin (n + 1) → Fin (n + 1) → ℝ)
    {R M ε δ B_t t_hat : ℝ} (hR : 1 ≤ R) (_hM : 0 ≤ M) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (_hδ0 : 0 ≤ δ) (hBt : 1 ≤ B_t) (ht_bd : |t_hat| + δ ≤ B_t)
    (hS : ∀ k l : Fin (n + 1), |S k l| * R ^ (max k.val l.val) ≤ M)
    {C_arc : ℂ → ℂ × ℂ} {s : ℂ} (hs : ‖s‖ ≤ R)
    (hC1 : ‖(C_arc s).1 - (t_hat : ℂ)‖ ≤ δ) (hC2 : ‖(C_arc s).2 - s‖ ≤ ε * R) :
    norm2C (gradBivariateC n S (C_arc s)) ≤ (2 * (n + 1 : ℝ) ^ 3 * (2 * B_t) ^ n) * M := by
  have hC1_norm : ‖(C_arc s).1‖ ≤ B_t := by
    calc ‖(C_arc s).1‖ = ‖((C_arc s).1 - (t_hat : ℂ)) + (t_hat : ℂ)‖ := by ring_nf
      _ ≤ ‖(C_arc s).1 - (t_hat : ℂ)‖ + ‖(t_hat : ℂ)‖ := norm_add_le _ _
      _ ≤ δ + |t_hat| := by rw [Complex.norm_real, Real.norm_eq_abs]; exact add_le_add hC1 le_rfl
      _ ≤ B_t := by linarith
  have hC2_norm : ‖(C_arc s).2‖ ≤ 2 * R := by
    calc ‖(C_arc s).2‖ = ‖((C_arc s).2 - s) + s‖ := by ring_nf
      _ ≤ ‖(C_arc s).2 - s‖ + ‖s‖ := norm_add_le _ _
      _ ≤ ε * R + R := add_le_add hC2 hs
      _ ≤ 2 * R := by nlinarith
  have hSRl : ∀ k l : Fin (n + 1), |S k l| * R ^ l.val ≤ M := fun k l =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) (abs_nonneg _)).trans (hS k l)
  have hpow2Bt : (2 : ℝ) ^ n * B_t ^ n = (2 * B_t) ^ n := by rw [mul_pow]
  have hcoord : ∀ (p1 p2 : Fin (n + 1) → ℕ) (w : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∀ k, p1 k ≤ n) → (∀ l, p2 l ≤ l.val) → (∀ k l, |w k l| ≤ (n + 1 : ℝ) * |S k l|) →
      ‖∑ k : Fin (n + 1), ∑ l : Fin (n + 1), (w k l : ℂ) * (C_arc s).1 ^ p1 k * (C_arc s).2 ^ p2 l‖ ≤
        ((n + 1 : ℝ) ^ 3 * (2 * B_t) ^ n) * M := by
    intro p1 p2 w hp1 hp2 hw
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin (n + 1), ‖∑ l : Fin (n + 1), (w k l : ℂ) * (C_arc s).1 ^ p1 k * (C_arc s).2 ^ p2 l‖
        ≤ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            ((n + 1 : ℝ) * |S k l|) * B_t ^ n * ((2 : ℝ) ^ n * R ^ l.val) := by
          refine Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow]
          have h1 : ‖(C_arc s).1‖ ^ p1 k ≤ B_t ^ n :=
            (pow_le_pow_left₀ (norm_nonneg _) hC1_norm _).trans (pow_le_pow_right₀ hBt (hp1 k))
          have h2 : ‖(C_arc s).2‖ ^ p2 l ≤ (2 : ℝ) ^ n * R ^ l.val := by
            calc ‖(C_arc s).2‖ ^ p2 l ≤ (2 * R) ^ p2 l := pow_le_pow_left₀ (norm_nonneg _) hC2_norm _
              _ = (2 : ℝ) ^ p2 l * R ^ p2 l := mul_pow 2 R _
              _ ≤ (2 : ℝ) ^ n * R ^ l.val :=
                  mul_le_mul (pow_le_pow_right₀ (by norm_num) ((hp2 l).trans (by omega)))
                    (pow_le_pow_right₀ hR (hp2 l)) (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul (hw k l) h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
      _ ≤ ∑ _k : Fin (n + 1), ∑ _l : Fin (n + 1), ((n + 1 : ℝ) * (2 * B_t) ^ n) * M := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          calc ((n + 1 : ℝ) * |S k l|) * B_t ^ n * ((2 : ℝ) ^ n * R ^ l.val)
              = ((n + 1 : ℝ) * ((2 : ℝ) ^ n * B_t ^ n)) * (|S k l| * R ^ l.val) := by ring
            _ = ((n + 1 : ℝ) * (2 * B_t) ^ n) * (|S k l| * R ^ l.val) := by rw [hpow2Bt]
            _ ≤ ((n + 1 : ℝ) * (2 * B_t) ^ n) * M := mul_le_mul_of_nonneg_left (hSRl k l) (by positivity)
      _ = ((n + 1 : ℝ) ^ 3 * (2 * B_t) ^ n) * M := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
  have hc1 := hcoord (fun k => k.val - 1) (fun l => l.val) (fun k l => (k.val : ℝ) * S k l)
    (fun k => by omega) (fun _ => le_rfl)
    (fun k l => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k.val ≤ n + 1)) (abs_nonneg _))
  have hc2 := hcoord (fun k => k.val) (fun l => l.val - 1) (fun k l => (l.val : ℝ) * S k l)
    (fun k => by omega) (fun l => by omega)
    (fun k l => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : l.val ≤ n + 1)) (abs_nonneg _))
  have htri : ∀ z : ℂ × ℂ, norm2C z ≤ ‖z.1‖ + ‖z.2‖ := fun z => by
    have hsq : (norm2C z) ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2 := by
      rw [norm2C_sq]; nlinarith [norm_nonneg z.1, norm_nonneg z.2]
    exact le_of_sq_le_sq hsq (by positivity)
  push_cast at hc1 hc2
  exact (htri _).trans (by dsimp [gradBivariateC]; linarith)

/-! ## 2. Spatial Transverse Derivative Reduction (`R20` eq. (4)–(6), L149–166) -/

/-- **Spatial transverse derivative reduction (`R20` L152–166):**
Applies `R20.transverse_det_expansion` and tests `(5)` and `(6)` to deduce
`dot2 dQ_bar V - σ * det2 N J / (dot2 e N)^2 → 0`. -/
theorem transverse_quotSlope_limit
    {G R : ℕ → ℝ} (hGR_nn : ∀ N, 0 ≤ G N / R N)
    {dQ_bar V e : ℕ → ℝ × ℝ} {C_dQ : ℝ} (hCdQ : 0 ≤ C_dQ)
    (hdQ_bd : ∀ᶠ N in atTop, norm2 (dQ_bar N) ≤ C_dQ * (1 + G N / R N))
    (hV_bd : ∃ C_V > 0, ∀ᶠ N in atTop, norm2 (V N) ≤ C_V)
    {T : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {D_v D' Y N_v N' X J M₁ B_a dB : ℕ → ℝ × ℝ} {σ h_sc : ℕ → ℝ}
    (hT_det : ∀ᶠ N in atTop, (T N).det = 1)
    (hN_eq : ∀ᶠ N in atTop, N_v N = matApp (T N) (D_v N))
    (hX_eq : ∀ᶠ N in atTop, X N = matApp (T N) (Y N))
    (hXJ : ∀ᶠ N in atTop, det2 (X N) (J N) = det2 (N_v N) (M₁ N))
    (hM₁ : ∀ᶠ N in atTop, M₁ N = N' N - matApp (T N) (D' N))
    (hAN_ne : ∀ᶠ N in atTop, dot2 (e N) (N_v N) ≠ 0)
    (hAU_ne : ∀ᶠ N in atTop, dot2 (e N) (N_v N + h_sc N • X N) ≠ 0)
    (hdQ_formula : ∀ᶠ N in atTop,
      dot2 (dQ_bar N) (V N) =
        (σ N / (dot2 (e N) (N_v N + h_sc N • X N)) ^ 2) *
          (det2 (N_v N + h_sc N • X N) (J N + h_sc N • M₁ N) + det2 (B_a N) (dB N)))
    (htest5 : Tendsto (fun N => (1 + G N / R N) * |h_sc N * dot2 (e N) (X N) / dot2 (e N) (N_v N)|) atTop (𝓝 0))
    (htest6 : Tendsto (fun N => (|σ N| / (dot2 (e N) (N_v N)) ^ 2) *
      (|h_sc N| * |det2 (N_v N) (N' N) - det2 (D_v N) (D' N)| +
       (h_sc N) ^ 2 * |det2 (X N) (N' N) - det2 (Y N) (D' N)| +
       |det2 (B_a N) (dB N)|)) atTop (𝓝 0)) :
    Tendsto (fun N => dot2 (dQ_bar N) (V N) - σ N * det2 (N_v N) (J N) / (dot2 (e N) (N_v N)) ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C_V, hCV_pos, hV_ev⟩ := hV_bd
  let ε₁ : ℕ → ℝ := fun N => h_sc N * dot2 (e N) (X N) / dot2 (e N) (N_v N)
  have hε₁_zero : Tendsto (fun N => |ε₁ N|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_) htest5
    have h1 : 1 ≤ 1 + G N / R N := by linarith [hGR_nn N]
    nlinarith [abs_nonneg (ε₁ N)]
  have hε₁_le1 : ∀ᶠ N in atTop, |ε₁ N| ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hε₁_zero 1 zero_lt_one] with N h
    rw [Real.dist_eq, sub_zero, abs_abs] at h; exact h.le
  have hdot_le : ∀ᶠ N in atTop, |dot2 (dQ_bar N) (V N)| ≤ C_dQ * C_V * (1 + G N / R N) := by
    filter_upwards [hdQ_bd, hV_ev] with N hdQ hV
    calc |dot2 (dQ_bar N) (V N)| ≤ norm2 (dQ_bar N) * norm2 (V N) := abs_dot2_le_norm2_mul _ _
      _ ≤ (C_dQ * (1 + G N / R N)) * C_V :=
          mul_le_mul hdQ hV (Real.sqrt_nonneg _) (mul_nonneg hCdQ (by linarith [hGR_nn N]))
      _ = C_dQ * C_V * (1 + G N / R N) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using (htest5.const_mul (3 * C_dQ * C_V)).add (htest6.const_mul 2))
  filter_upwards [hT_det, hN_eq, hX_eq, hXJ, hM₁, hAN_ne, hAU_ne, hdQ_formula, hε₁_le1, hdot_le] with
    N hTd hN hX hXJ' hM₁' hAN hAU hform hε1 hdle
  have hAU_eq : dot2 (e N) (N_v N + h_sc N • X N) = dot2 (e N) (N_v N) * (1 + ε₁ N) := by
    have hlin : dot2 (e N) (N_v N + h_sc N • X N) = dot2 (e N) (N_v N) + h_sc N * dot2 (e N) (X N) := by
      unfold dot2; dsimp; ring
    rw [hlin]; dsimp only [ε₁]; field_simp [hAN]
  have hmult : (1 + ε₁ N) ^ 2 * dot2 (dQ_bar N) (V N) =
      (σ N / (dot2 (e N) (N_v N)) ^ 2) *
        (det2 (N_v N + h_sc N • X N) (J N + h_sc N • M₁ N) + det2 (B_a N) (dB N)) := by
    rw [hform, hAU_eq, mul_pow]
    have h1ne : 1 + ε₁ N ≠ 0 := by
      intro h0; rw [hAU_eq, h0, mul_zero] at hAU; exact hAU rfl
    field_simp [hAN, h1ne]
  have hexp := transverse_det_expansion hTd hN hX hXJ' hM₁' (h := h_sc N)
  rw [hexp] at hmult
  have hdiff_id : dot2 (dQ_bar N) (V N) - σ N * det2 (N_v N) (J N) / (dot2 (e N) (N_v N)) ^ 2 =
      -(ε₁ N * (2 + ε₁ N)) * dot2 (dQ_bar N) (V N) +
        (σ N / (dot2 (e N) (N_v N)) ^ 2) *
          (2 * h_sc N * (det2 (N_v N) (N' N) - det2 (D_v N) (D' N)) +
           (h_sc N) ^ 2 * (det2 (X N) (N' N) - det2 (Y N) (D' N)) +
           det2 (B_a N) (dB N)) := by
    have : (1 + ε₁ N) ^ 2 * dot2 (dQ_bar N) (V N) - dot2 (dQ_bar N) (V N) =
        ε₁ N * (2 + ε₁ N) * dot2 (dQ_bar N) (V N) := by ring
    linarith [show (σ N / (dot2 (e N) (N_v N)) ^ 2) *
        (det2 (N_v N) (J N) + 2 * h_sc N * (det2 (N_v N) (N' N) - det2 (D_v N) (D' N)) +
         (h_sc N) ^ 2 * (det2 (X N) (N' N) - det2 (Y N) (D' N)) + det2 (B_a N) (dB N)) =
        σ N * det2 (N_v N) (J N) / (dot2 (e N) (N_v N)) ^ 2 +
        (σ N / (dot2 (e N) (N_v N)) ^ 2) *
          (2 * h_sc N * (det2 (N_v N) (N' N) - det2 (D_v N) (D' N)) +
           (h_sc N) ^ 2 * (det2 (X N) (N' N) - det2 (Y N) (D' N)) + det2 (B_a N) (dB N)) by ring]
  rw [Real.norm_eq_abs, hdiff_id]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg, abs_mul]
    have h2e : |2 + ε₁ N| ≤ 3 := by
      have := abs_add_le (2 : ℝ) (ε₁ N); rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this; linarith
    calc |ε₁ N| * |2 + ε₁ N| * |dot2 (dQ_bar N) (V N)|
        ≤ |ε₁ N| * 3 * (C_dQ * C_V * (1 + G N / R N)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2e (abs_nonneg _)) hdle (abs_nonneg _) (by positivity)
      _ = 3 * C_dQ * C_V * ((1 + G N / R N) * |ε₁ N|) := by ring
  · rw [abs_mul, abs_div, abs_pow, sq_abs]
    have hinner : |2 * h_sc N * (det2 (N_v N) (N' N) - det2 (D_v N) (D' N)) +
        (h_sc N) ^ 2 * (det2 (X N) (N' N) - det2 (Y N) (D' N)) + det2 (B_a N) (dB N)| ≤
        2 * (|h_sc N| * |det2 (N_v N) (N' N) - det2 (D_v N) (D' N)| +
          (h_sc N) ^ 2 * |det2 (X N) (N' N) - det2 (Y N) (D' N)| + |det2 (B_a N) (dB N)|) := by
      have h1 := abs_add_le (2 * h_sc N * (det2 (N_v N) (N' N) - det2 (D_v N) (D' N)) +
        (h_sc N) ^ 2 * (det2 (X N) (N' N) - det2 (Y N) (D' N))) (det2 (B_a N) (dB N))
      have h2 := abs_add_le (2 * h_sc N * (det2 (N_v N) (N' N) - det2 (D_v N) (D' N)))
        ((h_sc N) ^ 2 * (det2 (X N) (N' N) - det2 (Y N) (D' N)))
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_pow, sq_abs] at h2
      nlinarith [abs_nonneg (det2 (B_a N) (dB N)), sq_nonneg (h_sc N),
        abs_nonneg (det2 (X N) (N' N) - det2 (Y N) (D' N))]
    calc |σ N| / (dot2 (e N) (N_v N)) ^ 2 * _
        ≤ |σ N| / (dot2 (e N) (N_v N)) ^ 2 * (2 * _) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 2 * _ := by ring

/-! ## 3. Full Curved-Array Simultaneous Subtraction & Transverse Polynomial (`R20` eq. (7)) -/

/-- **Full `R20` Curved-Array Theorem (`R20` eq. (7), L81–94, L135–172):**
Combines `curvedArray_shared_polynomial_absorption` with sample covectors `dP, dQ, dQ_bar`,
row speed `Y_i'(t_{ij}) = α_{ij} v_{ij}`, sparse-test outcome `dot2 (dP - dQ) v → 0`, and
column transverse analytic data `(K_col, V_col)` on disks of radius `R₁ → ∞` (`R₁ ≤ R`) satisfying
`(3)` and `dot2 dQ_bar V_col - K_col → 0`, producing bounded degree-`n` polynomials `p N i, q N j`
and bounded degree-`m` polynomials `L N j` satisfying all four lines of `R20` eq. (7) and the
compatibility relation `(p_i'(t_{ij}) + H_P') - (q_j'(s_{ij}) + H_Q' + L_j(s_{ij})) → 0`. -/
theorem curvedArray_full_jet_and_transverse {n m I J : ℕ} (D : CurvedArrayScalarData n I J)
    (hmI : m + 1 ≤ I)
    -- Covector & first-jet data (`R20` L25–42)
    (dP dQ dQ_bar v w : ℕ → Fin I → Fin J → ℝ × ℝ)
    (α H_P' H_Q' : ℕ → Fin I → Fin J → ℝ)
    (C_H' : ℝ) (hCH'_pos : 0 < C_H')
    (hHP'_bd : ∀ᶠ N in atTop, ∀ i j, |H_P' N i j| ≤ C_H')
    (hHQ'_bd : ∀ᶠ N in atTop, ∀ i j, |H_Q' N i j| ≤ C_H')
    (hv_lim : ∀ i j, Tendsto (fun N => v N i j) atTop (𝓝 (1, 0)))
    (hw_lim : ∀ i j, Tendsto (fun N => w N i j) atTop (𝓝 (0, 1)))
    (hα_lim : ∀ i j, Tendsto (fun N => α N i j) atTop (𝓝 1))
    (hY_speed : ∀ᶠ N in atTop, ∀ i j,
      ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) =
        α N i j • v N i j)
    (hdP_arc : ∀ i j, Tendsto (fun N =>
      dot2 (dP N i j) ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) -
        ((deriv (D.g N i) (D.t_par N i j)).re + H_P' N i j)) atTop (𝓝 0))
    (hdQ_arc : ∀ i j, Tendsto (fun N =>
      dot2 (dQ_bar N i j) ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) -
        ((deriv (D.k N j) (D.s_par N i j)).re + H_Q' N i j)) atTop (𝓝 0))
    (hdQ_shift : ∀ i j, Tendsto (fun N => dQ_bar N i j - dQ N i j) atTop (𝓝 (0, 0)))
    (hsparse_v : ∀ i j, Tendsto (fun N => dot2 (dP N i j - dQ N i j) (v N i j)) atTop (𝓝 0))
    -- Column transverse analytic data (`R20` L44–59)
    (R₁ : ℕ → ℝ) (hR₁_top : Tendsto R₁ atTop atTop) (hR₁_le : ∀ᶠ N in atTop, R₁ N ≤ D.R N)
    (Ω₁ : ℕ → Set ℂ) (hΩ₁_open : ∀ N, IsOpen (Ω₁ N))
    (hΩ₁_sub : ∀ᶠ N in atTop, closedBall (0 : ℂ) (R₁ N) ⊆ Ω₁ N)
    (hΩ₁_in_R : ∀ᶠ N in atTop, Ω₁ N ⊆ D.Ω_R N)
    (V_col : ℕ → Fin J → ℂ → ℂ × ℂ) (K_col : ℕ → Fin J → ℂ → ℂ)
    (hV_diff : ∀ᶠ N in atTop, ∀ j, DifferentiableOn ℂ (V_col N j) (Ω₁ N))
    (hK_diff : ∀ᶠ N in atTop, ∀ j, DifferentiableOn ℂ (K_col N j) (Ω₁ N))
    (hV_real : ∀ᶠ N in atTop, ∀ j (x : ℝ), |x| ≤ R₁ N → (V_col N j x).1.im = 0 ∧ (V_col N j x).2.im = 0)
    (hK_real : ∀ᶠ N in atTop, ∀ j (x : ℝ), |x| ≤ R₁ N → (K_col N j x).im = 0)
    (hV_sample : ∀ i j, Tendsto (fun N =>
      ((V_col N j (D.s_par N i j)).1.re, (V_col N j (D.s_par N i j)).2.re) - (v N i j - w N i j))
      atTop (𝓝 (0, 0)))
    (B_tr : ℕ → ℝ) (hBtr_nn : ∀ N, 0 ≤ B_tr N)
    (hBtr_zero : Tendsto (fun N => B_tr N / (R₁ N) ^ (m + 1)) atTop (𝓝 0))
    (hcond3 : ∀ᶠ N in atTop, ∀ j (s : ℂ), s ∈ closedBall (0 : ℂ) (R₁ N) →
      ‖K_col N j s‖ + (D.G N + (D.R N) ^ n) * norm2C (V_col N j s) ≤ B_tr N)
    (hdQ_trans : ∀ i j, Tendsto (fun N =>
      dot2 (dQ_bar N i j) ((V_col N j (D.s_par N i j)).1.re, (V_col N j (D.s_par N i j)).2.re) -
        (K_col N j (D.s_par N i j)).re) atTop (𝓝 0)) :
    ∃ (S : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ)
      (p : ℕ → Fin I → Fin (n + 1) → ℝ)
      (q : ℕ → Fin J → Fin (n + 1) → ℝ)
      (L : ℕ → Fin J → Fin (m + 1) → ℝ)
      (C_poly C_dQS : ℝ),
      0 < C_poly ∧ 0 < C_dQS ∧
      (∀ᶠ N in atTop,
        (∀ i k, |p N i k| ≤ C_poly) ∧
        (∀ j l, |q N j l| ≤ C_poly) ∧
        (∀ j r, |L N j r| ≤ C_poly) ∧
        (∀ i j, norm2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) +
          norm2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) ≤ C_dQS)) ∧
      (∀ i j,
        Tendsto (fun N => (D.f_val N i j - bivariateEval n (S N) (D.yPos N i j)) -
          (polyEvalReal n (p N i) (D.t_par N i j) + D.H_P N i j)) atTop (𝓝 0) ∧
        Tendsto (fun N => (D.f_val N i j - bivariateEval n (S N) (D.yPos N i j)) -
          (polyEvalReal n (q N j) (D.s_par N i j) + D.H_Q N i j)) atTop (𝓝 0) ∧
        Tendsto (fun N => dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) -
          (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) atTop (𝓝 0) ∧
        Tendsto (fun N => dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (w N i j) -
          (polyDerivEvalReal n (q N j) (D.s_par N i j) + H_Q' N i j)) atTop (𝓝 0) ∧
        Tendsto (fun N => dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j) -
          polyEvalReal m (L N j) (D.s_par N i j)) atTop (𝓝 0) ∧
        Tendsto (fun N => (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j) -
          ((polyDerivEvalReal n (q N j) (D.s_par N i j) + H_Q' N i j) +
            polyEvalReal m (L N j) (D.s_par N i j))) atTop (𝓝 0)) := by
  have : Nonempty (Fin I) := ⟨⟨0, lt_of_lt_of_le (Nat.succ_pos n) D.hI⟩⟩
  have : Nonempty (Fin J) := ⟨⟨0, lt_of_lt_of_le (Nat.succ_pos n) D.hJ⟩⟩
  obtain ⟨S, p, q, C_S, C_pq, _C_dS, hCS_pos, hCpq_pos, _hCdS_pos, habs_ev, hlim_all⟩ :=
    curvedArray_shared_polynomial_absorption D
  -- Step 1: Line 2 of (7), boundedness of `d(Q - S)` at `y, ȳ`, and Line 3 of (7) (`R20` L141)
  have hline2 : ∀ i j, Tendsto (fun N =>
      dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) -
        (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) atTop (𝓝 0) := by
    intro i j
    have hrow_diff : Tendsto (fun N =>
        dot2 (dP N i j - gradBivariate n (S N) (D.yPos N i j))
          ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) -
        (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun N => (dot2 (dP N i j) ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) -
          ((deriv (D.g N i) (D.t_par N i j)).re + H_P' N i j)) +
          (((deriv (D.g N i) (D.t_par N i j)).re - dot2 (gradBivariate n (S N) (D.yPos N i j))
            ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re)) -
          polyDerivEvalReal n (p N i) (D.t_par N i j))) atTop (𝓝 0) := by
        simpa using (hdP_arc i j).add (hlim_all i j).2.2.2.2.2.2.1
      refine hsum.congr fun N => ?_; unfold dot2; dsimp; ring
    have hrow_v : Tendsto (fun N =>
        α N i j * dot2 (dP N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) -
        (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) atTop (𝓝 0) := by
      refine hrow_diff.congr' ?_
      filter_upwards [hY_speed] with N hsp
      rw [hsp i j]; unfold dot2; dsimp; ring
    have hp_term_bd : ∃ B > 0, ∀ᶠ N in atTop,
        |polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j| ≤ B := by
      set T_ij : ℝ := |D.t_lim j| + 2
      refine ⟨(n + 1 : ℝ) ^ 2 * C_pq * T_ij ^ n + C_H' + 1, by positivity, ?_⟩
      filter_upwards [habs_ev, hHP'_bd, Metric.tendsto_nhds.mp (D.ht_par i j) 1 zero_lt_one] with N hN hHP' ht
      rw [Real.dist_eq] at ht
      have ht_le : |D.t_par N i j| ≤ T_ij := by
        have := abs_sub_abs_le_abs_sub (D.t_par N i j) (D.t_lim j); dsimp [T_ij]; linarith
      have hp' := polyDerivEvalReal_abs_le hCpq_pos.le (by dsimp [T_ij]; linarith [abs_nonneg (D.t_lim j)])
        (p N i) (D.t_par N i j) (hN.2.2.2.1 i) ht_le
      exact (abs_add_le _ _).trans (by linarith [hHP' i j])
    obtain ⟨B_p, hBp_pos, hBp_ev⟩ := hp_term_bd
    have hα_err : Tendsto (fun N =>
        (1 - α N i j) / α N i j * (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) atTop (𝓝 0) := by
      have hfrac : Tendsto (fun N => (1 - α N i j) / α N i j) atTop (𝓝 0) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hα_lim i j)).div (hα_lim i j) (one_ne_zero : (1 : ℝ) ≠ 0)
        simp only [sub_self, zero_div] at h1; exact h1
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using hfrac.norm.mul_const B_p)
      filter_upwards [hBp_ev] with N hB
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
      exact mul_le_mul_of_nonneg_left hB (div_nonneg (abs_nonneg _) (abs_nonneg _))
    have hdiv : Tendsto (fun N =>
        (α N i j * dot2 (dP N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) -
          (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) / α N i j) atTop (𝓝 0) := by
      have h1 := hrow_v.div (hα_lim i j) (one_ne_zero : (1 : ℝ) ≠ 0)
      simp only [zero_div] at h1; exact h1
    have hdP_v : Tendsto (fun N =>
        dot2 (dP N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) -
          (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun N =>
          (α N i j * dot2 (dP N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) -
            (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) / α N i j +
          (1 - α N i j) / α N i j * (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) atTop (𝓝 0) := by
        simpa using hdiv.add hα_err
      refine hsum.congr' ?_
      filter_upwards [Metric.tendsto_nhds.mp (hα_lim i j) (1 / 2) (by norm_num)] with N hα
      rw [Real.dist_eq] at hα
      have hα_ne : α N i j ≠ 0 := by
        intro h0; rw [h0, zero_sub, abs_neg, abs_one] at hα; linarith
      field_simp [hα_ne]; ring
    have hsub : Tendsto (fun N =>
        (dot2 (dP N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) -
          (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j)) -
        dot2 (dP N i j - dQ N i j) (v N i j)) atTop (𝓝 0) := by
      simpa using hdP_v.sub (hsparse_v i j)
    refine hsub.congr fun N => ?_; unfold dot2; dsimp; ring
  have hcol_C : ∀ i j, Tendsto (fun N =>
      dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))
        ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) -
      (polyDerivEvalReal n (q N j) (D.s_par N i j) + H_Q' N i j)) atTop (𝓝 0) := by
    intro i j
    have hsum : Tendsto (fun N =>
        (dot2 (dQ_bar N i j) ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) -
          ((deriv (D.k N j) (D.s_par N i j)).re + H_Q' N i j)) +
        (((deriv (D.k N j) (D.s_par N i j)).re - dot2 (gradBivariate n (S N) (D.yBar N i j))
          ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re)) -
        polyDerivEvalReal n (q N j) (D.s_par N i j))) atTop (𝓝 0) := by
      simpa using (hdQ_arc i j).add (hlim_all i j).2.2.2.2.2.2.2
    refine hsum.congr fun N => ?_; unfold dot2; dsimp; ring
  -- Boundedness of `d(Q - S)` at `y` and `ȳ`
  set T_box : ℝ := 2 + max (Finset.univ.sup' Finset.univ_nonempty fun i : Fin I => |D.s_lim i|)
    (Finset.univ.sup' Finset.univ_nonempty fun j : Fin J => |D.t_lim j|)
  have hT_ge2 : 2 ≤ T_box := by
    have := Finset.le_sup' (f := fun i : Fin I => |D.s_lim i|) (Finset.mem_univ (Classical.arbitrary (Fin I)))
    linarith [abs_nonneg (D.s_lim (Classical.arbitrary (Fin I))),
      le_max_left (Finset.univ.sup' Finset.univ_nonempty fun i : Fin I => |D.s_lim i|)
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin J => |D.t_lim j|)]
  set B_pq' : ℝ := (n + 1 : ℝ) ^ 2 * C_pq * (T_box + 1) ^ n + C_H' + 2
  set C_dQS : ℝ := 8 * (2 * B_pq' + 2) + 2
  have hCdQS_pos : 0 < C_dQS := by positivity
  have hdQS_shift_zero : ∀ i j, Tendsto (fun N =>
      (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) -
      (dQ N i j - gradBivariate n (S N) (D.yPos N i j))) atTop (𝓝 (0, 0)) := by
    intro i j
    have hsub : Tendsto (fun N => (dQ_bar N i j - dQ N i j) -
        (gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j))) atTop (𝓝 (0, 0)) := by
      have h0 : ((0 : ℝ), (0 : ℝ)) - (0, 0) = (0, 0) := by ext <;> norm_num
      rw [← h0]; exact (hdQ_shift i j).sub (hlim_all i j).2.1
    refine hsub.congr fun N => ?_; ext <;> dsimp <;> ring
  have hdQS_bd_ev : ∀ᶠ N in atTop, ∀ i j,
      norm2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) +
      norm2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) ≤ C_dQS := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    filter_upwards [habs_ev, hHP'_bd, hHQ'_bd,
      covector_norm_le_of_basis_tendsto (hv_lim i j) (hlim_all i j).2.2.2.1,
      Metric.tendsto_nhds.mp (hline2 i j) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (hcol_C i j) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (hdQS_shift_zero i j) (1 / 4) (by norm_num),
      Metric.tendsto_nhds.mp (hv_lim i j) (1 / 2) (by norm_num),
      Metric.tendsto_nhds.mp (D.ht_par i j) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (D.hs_par i j) 1 zero_lt_one] with
        N hN hHP' hHQ' hcov hl2 hcC hsh hv ht hs
    rw [Real.dist_eq, sub_zero] at hl2 hcC; rw [Real.dist_eq] at ht hs
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hsh
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hv
    have hsh_norm : norm2 ((dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) -
        (dQ N i j - gradBivariate n (S N) (D.yPos N i j))) ≤ 1 / 2 := by
      have h1 := lt_of_le_of_lt (le_max_left _ _) hsh
      have h2 := lt_of_le_of_lt (le_max_right _ _) hsh
      exact (norm2_le_abs_add_abs _).trans (by linarith)
    have hv_norm : norm2 (v N i j) ≤ 2 := by
      have hv1 := abs_sub_abs_le_abs_sub (v N i j).1 1
      rw [abs_one] at hv1
      have h1 := lt_of_le_of_lt (le_max_left _ _) hv
      have h2 := lt_of_le_of_lt (le_max_right _ _) hv
      exact (norm2_le_abs_add_abs _).trans (by linarith)
    have ht_le : |D.t_par N i j| ≤ T_box + 1 := by
      have hsup := Finset.le_sup' (f := fun j' : Fin J => |D.t_lim j'|) (Finset.mem_univ j)
      have := abs_sub_abs_le_abs_sub (D.t_par N i j) (D.t_lim j)
      linarith [le_max_right (Finset.univ.sup' Finset.univ_nonempty fun i' : Fin I => |D.s_lim i'|)
        (Finset.univ.sup' Finset.univ_nonempty fun j' : Fin J => |D.t_lim j'|)]
    have hs_le : |D.s_par N i j| ≤ T_box + 1 := by
      have hsup := Finset.le_sup' (f := fun i' : Fin I => |D.s_lim i'|) (Finset.mem_univ i)
      have := abs_sub_abs_le_abs_sub (D.s_par N i j) (D.s_lim i)
      linarith [le_max_left (Finset.univ.sup' Finset.univ_nonempty fun i' : Fin I => |D.s_lim i'|)
        (Finset.univ.sup' Finset.univ_nonempty fun j' : Fin J => |D.t_lim j'|)]
    have hdot1 : |dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j)| ≤ B_pq' := by
      have h1 := polyDerivEvalReal_abs_le hCpq_pos.le (by linarith) (p N i) (D.t_par N i j) (hN.2.2.2.1 i) ht_le
      have h2 := abs_sub_le (dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j))
        (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j) 0
      rw [sub_zero, sub_zero] at h2
      have h3 := abs_add_le (polyDerivEvalReal n (p N i) (D.t_par N i j)) (H_P' N i j)
      dsimp only [B_pq']; linarith [hHP' i j]
    have hdot2 : |dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))
        ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re)| ≤ B_pq' := by
      have h1 := polyDerivEvalReal_abs_le hCpq_pos.le (by linarith) (q N j) (D.s_par N i j) (hN.2.2.2.2.1 j) hs_le
      have h2 := abs_sub_le (dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))
        ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re))
        (polyDerivEvalReal n (q N j) (D.s_par N i j) + H_Q' N i j) 0
      rw [sub_zero, sub_zero] at h2
      have h3 := abs_add_le (polyDerivEvalReal n (q N j) (D.s_par N i j)) (H_Q' N i j)
      dsimp only [B_pq']; linarith [hHQ' i j]
    have hdot1_bar : |dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) (v N i j)| ≤ B_pq' + 1 := by
      rw [show dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) (v N i j) =
        dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) +
        dot2 ((dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) -
          (dQ N i j - gradBivariate n (S N) (D.yPos N i j))) (v N i j) by unfold dot2; dsimp; ring]
      have hd := (abs_dot2_le_norm2_mul _ _).trans (mul_le_mul hsh_norm hv_norm (Real.sqrt_nonneg _) (by norm_num))
      exact (abs_add_le _ _).trans (by linarith)
    have hbar_le := (hcov (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))).trans (by linarith : 4 * _ ≤ 4 * (2 * B_pq' + 1))
    have hpos_le : norm2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) ≤
        norm2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) + 1 / 2 := by
      have h1 := norm2C_add_le (ofReal2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)))
        (ofReal2 ((dQ N i j - gradBivariate n (S N) (D.yPos N i j)) -
          (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))))
      have heq1 : ofReal2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) +
          ofReal2 ((dQ N i j - gradBivariate n (S N) (D.yPos N i j)) -
            (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))) =
          ofReal2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) := by ext <;> simp [ofReal2]
      have hneg : norm2 ((dQ N i j - gradBivariate n (S N) (D.yPos N i j)) -
            (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))) =
          norm2 ((dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) -
            (dQ N i j - gradBivariate n (S N) (D.yPos N i j))) := by
        unfold norm2 normSq2; congr 1; dsimp; ring
      rw [heq1, norm2C_ofReal2, norm2C_ofReal2, norm2C_ofReal2, hneg] at h1; linarith
    dsimp only [C_dQS]; linarith
  -- Line 3 of (7)
  have hline3 : ∀ i j, Tendsto (fun N =>
      dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (w N i j) -
        (polyDerivEvalReal n (q N j) (D.s_par N i j) + H_Q' N i j)) atTop (𝓝 0) := by
    intro i j
    have hdir_diff : Tendsto (fun N =>
        dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))
          (((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) - w N i j))
        atTop (𝓝 0) := by
      have hC_sub_w : Tendsto (fun N =>
          norm2 (((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) - w N i j))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun N =>
            ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) - w N i j)
            atTop (𝓝 (0, 0)) := by
          have h00 : ((0 : ℝ), (1 : ℝ)) - (0, 1) = (0, 0) := by ext <;> norm_num
          rw [← h00]; exact (hlim_all i j).2.2.2.1.sub (hw_lim i j)
        have hcont : Continuous (fun u : ℝ × ℝ => norm2 u) :=
          Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
        simpa [Function.comp_def, norm2, normSq2] using hcont.continuousAt.tendsto.comp h0
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using hC_sub_w.const_mul C_dQS)
      filter_upwards [hdQS_bd_ev] with N hbd
      rw [Real.norm_eq_abs]
      exact (abs_dot2_le_norm2_mul _ _).trans (mul_le_mul_of_nonneg_right
        (by linarith [hbd i j, norm2_nonneg (dQ N i j - gradBivariate n (S N) (D.yPos N i j))])
        (norm2_nonneg _))
    have hshift_w : Tendsto (fun N =>
        dot2 ((dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) -
          (dQ N i j - gradBivariate n (S N) (D.yPos N i j))) (w N i j)) atTop (𝓝 0) := by
      have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => dot2 p.1 p.2) :=
        ((continuous_fst.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
      simpa [Function.comp_def, dot2] using hcont.continuousAt.tendsto.comp ((hdQS_shift_zero i j).prodMk_nhds (hw_lim i j))
    have hsub : Tendsto (fun N =>
        (dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))
          ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) -
        (polyDerivEvalReal n (q N j) (D.s_par N i j) + H_Q' N i j)) -
        dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))
          (((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) - w N i j) -
        dot2 ((dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) -
          (dQ N i j - gradBivariate n (S N) (D.yPos N i j))) (w N i j)) atTop (𝓝 0) := by
      simpa using ((hcol_C i j).sub hdir_diff).sub hshift_w
    refine hsub.congr fun N => ?_; unfold dot2; dsimp; ring
  -- Step 2: Line 4 of (7) — Transverse analytic polynomial `L N j` of degree `≤ m` (`R20` L167–172)
  let φ : ℕ → Fin J → ℂ → ℂ := fun N j s =>
    K_col N j s - dot2C (gradBivariateC n (S N) (D.C_arc N j s)) (V_col N j s)
  let L : ℕ → Fin J → Fin (m + 1) → ℝ := fun N j r => (iteratedDslope (φ N j) r.val 0).re
  have hφ_sample : ∀ i j, Tendsto (fun N =>
      dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j) -
        (φ N j (D.s_par N i j)).re) atTop (𝓝 0) := by
    intro i j
    have hV_diff : Tendsto (fun N =>
        dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))
          (((V_col N j (D.s_par N i j)).1.re, (V_col N j (D.s_par N i j)).2.re) - (v N i j - w N i j)))
        atTop (𝓝 0) := by
      have hnorm0 : Tendsto (fun N =>
          norm2 (((V_col N j (D.s_par N i j)).1.re, (V_col N j (D.s_par N i j)).2.re) - (v N i j - w N i j)))
          atTop (𝓝 0) := by
        have hcont : Continuous (fun u : ℝ × ℝ => norm2 u) :=
          Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
        simpa [Function.comp_def, norm2, normSq2] using hcont.continuousAt.tendsto.comp (hV_sample i j)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using hnorm0.const_mul C_dQS)
      filter_upwards [hdQS_bd_ev] with N hbd
      rw [Real.norm_eq_abs]
      exact (abs_dot2_le_norm2_mul _ _).trans (mul_le_mul_of_nonneg_right
        (by linarith [hbd i j, norm2_nonneg (dQ N i j - gradBivariate n (S N) (D.yPos N i j))])
        (norm2_nonneg _))
    have hshift_vw : Tendsto (fun N =>
        dot2 ((dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) -
          (dQ N i j - gradBivariate n (S N) (D.yPos N i j))) (v N i j - w N i j)) atTop (𝓝 0) := by
      have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => dot2 p.1 p.2) :=
        ((continuous_fst.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
      simpa [Function.comp_def, dot2] using hcont.continuousAt.tendsto.comp
        ((hdQS_shift_zero i j).prodMk_nhds ((hv_lim i j).sub (hw_lim i j)))
    have hsub : Tendsto (fun N =>
        (dot2 (dQ_bar N i j) ((V_col N j (D.s_par N i j)).1.re, (V_col N j (D.s_par N i j)).2.re) -
          (K_col N j (D.s_par N i j)).re) -
        dot2 (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))
          (((V_col N j (D.s_par N i j)).1.re, (V_col N j (D.s_par N i j)).2.re) - (v N i j - w N i j)) -
        dot2 ((dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j)) -
          (dQ N i j - gradBivariate n (S N) (D.yPos N i j))) (v N i j - w N i j)) atTop (𝓝 0) := by
      simpa using ((hdQ_trans i j).sub hV_diff).sub hshift_vw
    refine hsub.congr' ?_
    filter_upwards [D.hC_real, hV_real, hR₁_le,
      Metric.tendsto_nhds.mp (D.hs_par i j) 1 zero_lt_one,
      hR₁_top.eventually (Filter.eventually_ge_atTop (T_box + 2))] with N hCr hVr hR1le hs hR1big
    rw [Real.dist_eq] at hs
    have hs_le : |D.s_par N i j| ≤ R₁ N := by
      have hsup := Finset.le_sup' (f := fun i' : Fin I => |D.s_lim i'|) (Finset.mem_univ i)
      have := abs_sub_abs_le_abs_sub (D.s_par N i j) (D.s_lim i)
      linarith [le_max_left (Finset.univ.sup' Finset.univ_nonempty fun i' : Fin I => |D.s_lim i'|)
        (Finset.univ.sup' Finset.univ_nonempty fun j' : Fin J => |D.t_lim j'|)]
    have hCeq : D.C_arc N j (D.s_par N i j) = ofReal2 (D.yBar N i j) :=
      Prod.ext (Complex.ext rfl (hCr j _ (hs_le.trans hR1le)).1) (Complex.ext rfl (hCr j _ (hs_le.trans hR1le)).2)
    have hVeq : V_col N j (D.s_par N i j) =
        ofReal2 ((V_col N j (D.s_par N i j)).1.re, (V_col N j (D.s_par N i j)).2.re) :=
      Prod.ext (Complex.ext rfl (hVr j _ hs_le).1) (Complex.ext rfl (hVr j _ hs_le).2)
    have hφ_re : (φ N j (D.s_par N i j)).re = (K_col N j (D.s_par N i j)).re -
        dot2 (gradBivariate n (S N) (D.yBar N i j))
          ((V_col N j (D.s_par N i j)).1.re, (V_col N j (D.s_par N i j)).2.re) := by
      dsimp only [φ]
      conv_lhs => rw [Complex.sub_re, hCeq, gradBivariateC_ofReal2, hVeq, dot2C_ofReal2, Complex.ofReal_re]
    rw [hφ_re]; unfold dot2; dsimp; ring
  -- Uniform Vandermonde inversion for `L N j` on the first `m + 1` rows `i₀ : Fin (m + 1)`
  have hs_m_inj : Function.Injective (fun i₀ : Fin (m + 1) => D.s_lim (Fin.castLE hmI i₀)) :=
    D.hs_inj.comp (Fin.castLE_injective hmI)
  have hVm_all : ∀ j : Fin J, ∃ C > 0, ∀ᶠ N in atTop,
      ∀ (c : Fin (m + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (m + 1), |∑ r : Fin (m + 1), c r * (D.s_par N (Fin.castLE hmI i₀) j) ^ r.val| ≤ B) →
        ∀ r, |c r| ≤ C * B := fun j =>
    vandermonde_inv_uniform_bound hs_m_inj (fun N i₀ => D.s_par N (Fin.castLE hmI i₀) j)
      (fun i₀ => D.hs_par (Fin.castLE hmI i₀) j)
  set C_Vm : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin J => (hVm_all j).choose
  have hCVm_pos : 0 < C_Vm := lt_of_lt_of_le (hVm_all (Classical.arbitrary (Fin J))).choose_spec.1
    (Finset.le_sup' (f := fun j' : Fin J => (hVm_all j').choose) (Finset.mem_univ _))
  set C_grad : ℝ := 2 * (n + 1 : ℝ) ^ 3 * (2 * T_box) ^ n * C_S + 1
  have hCgrad_ge1 : 1 ≤ C_grad := by
    dsimp only [C_grad]
    linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n + 1 : ℝ) ^ 3)
      (pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * T_box) n)) hCS_pos.le]
  set C_L : ℝ := C_Vm * (3 * C_dQS + 2) + 1
  set C_poly : ℝ := max C_pq C_L
  have hCpoly_pos : 0 < C_poly := lt_of_lt_of_le hCpq_pos (le_max_left _ _)
  have hL_tail_zero : Tendsto (fun N => (C_grad * B_tr N) * (2 * (T_box + 1) / R₁ N) ^ (m + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => C_grad * (2 * (T_box + 1)) ^ (m + 1) * (B_tr N / (R₁ N) ^ (m + 1))) atTop (𝓝 0) := by
      simpa using hBtr_zero.const_mul (C_grad * (2 * (T_box + 1)) ^ (m + 1))
    refine h1.congr' ?_
    filter_upwards [hR₁_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hR1
    rw [div_pow]; field_simp [(by linarith : R₁ N ≠ 0)]
  have hL_ev : ∀ᶠ N in atTop,
      (∀ j r, |L N j r| ≤ C_L) ∧
      (∀ i j, |(φ N j (D.s_par N i j)).re - polyEvalReal m (L N j) (D.s_par N i j)| ≤
        (C_grad * B_tr N) * (2 * (T_box + 1) / R₁ N) ^ (m + 1)) := by
    have hVm_ev : ∀ᶠ N in atTop, ∀ j (c : Fin (m + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (m + 1), |∑ r : Fin (m + 1), c r * (D.s_par N (Fin.castLE hmI i₀) j) ^ r.val| ≤ B) →
        ∀ r, |c r| ≤ C_Vm * B := by
      rw [Filter.eventually_all]; intro j
      filter_upwards [(hVm_all j).choose_spec.2] with N hN c B hB hbd r
      exact (hN c B hB hbd r).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (f := fun j' : Fin J => (hVm_all j').choose) (Finset.mem_univ j)) hB)
    have hsample_ev : ∀ᶠ N in atTop, ∀ i j,
        |D.s_par N i j| ≤ T_box + 1 ∧ |D.t_hat N j| + D.δ_arc N ≤ T_box ∧
        norm2 (v N i j - w N i j) ≤ 3 ∧
        |dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j) -
          (φ N j (D.s_par N i j)).re| ≤ 1 := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      filter_upwards [Metric.tendsto_nhds.mp (D.hs_par i j) 1 zero_lt_one,
        Metric.tendsto_nhds.mp (D.ht_hat j) (1 / 2) (by norm_num),
        Metric.tendsto_nhds.mp D.hδ_zero (1 / 2) (by norm_num),
        Metric.tendsto_nhds.mp ((hv_lim i j).sub (hw_lim i j)) (1 / 2) (by norm_num),
        Metric.tendsto_nhds.mp (hφ_sample i j) 1 zero_lt_one] with N hs hth hδ hvw hφs
      rw [Real.dist_eq] at hs hth hδ; rw [sub_zero, abs_of_nonneg (D.hδ_nn N)] at hδ
      rw [Real.dist_eq, sub_zero] at hφs
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hvw
      have hsup_s := Finset.le_sup' (f := fun i' : Fin I => |D.s_lim i'|) (Finset.mem_univ i)
      have hsup_t := Finset.le_sup' (f := fun j' : Fin J => |D.t_lim j'|) (Finset.mem_univ j)
      have h1 := lt_of_le_of_lt (le_max_left _ _) hvw
      have h2 := lt_of_le_of_lt (le_max_right _ _) hvw
      have h1' : |(v N i j - w N i j).1 - 1| < 1 / 2 := by simpa using h1
      have h2' : |(v N i j - w N i j).2 - (-1)| < 1 / 2 := by simpa using h2
      have ha1 := abs_sub_abs_le_abs_sub (v N i j - w N i j).1 1
      have ha2 := abs_sub_abs_le_abs_sub (v N i j - w N i j).2 (-1)
      rw [abs_one] at ha1; rw [abs_neg, abs_one] at ha2
      refine ⟨by have := abs_sub_abs_le_abs_sub (D.s_par N i j) (D.s_lim i); linarith [le_max_left (Finset.univ.sup' Finset.univ_nonempty fun i' : Fin I => |D.s_lim i'|) (Finset.univ.sup' Finset.univ_nonempty fun j' : Fin J => |D.t_lim j'|)],
        by have := abs_sub_abs_le_abs_sub (D.t_hat N j) (D.t_lim j); linarith [le_max_right (Finset.univ.sup' Finset.univ_nonempty fun i' : Fin I => |D.s_lim i'|) (Finset.univ.sup' Finset.univ_nonempty fun j' : Fin J => |D.t_lim j'|)],
        (norm2_le_abs_add_abs _).trans (by linarith), hφs.le⟩
    filter_upwards [habs_ev, hdQS_bd_ev, D.hC_diff, D.hC_real, D.hC_approx, hR₁_le, hΩ₁_sub, hΩ₁_in_R,
      hV_diff, hK_diff, hV_real, hK_real, hcond3, hVm_ev, hsample_ev,
      Metric.tendsto_nhds.mp D.hε_zero 1 zero_lt_one,
      Metric.tendsto_nhds.mp hL_tail_zero 1 zero_lt_one,
      hR₁_top.eventually (Filter.eventually_ge_atTop (T_box + 3))] with
        N hN hbdQS hCd hCr hCa hR1le hΩ1s hΩ1R hVd hKd hVr hKr hc3 hVm hsamp hεlt hlt1 hR1big
    have hε1 : D.ε_arc N ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.hε_nn N)] at hεlt; exact hεlt.le
    have hlt1' : (C_grad * B_tr N) * (2 * (T_box + 1) / R₁ N) ^ (m + 1) ≤ 1 := by
      rw [Real.dist_eq, sub_zero] at hlt1; exact (le_abs_self _).trans hlt1.le
    have hφ_extract : ∀ j : Fin J,
        (∀ r, |L N j r| ≤ C_L) ∧
        (∀ i : Fin I, |(φ N j (D.s_par N i j)).re - polyEvalReal m (L N j) (D.s_par N i j)| ≤
          (C_grad * B_tr N) * (2 * (T_box + 1) / R₁ N) ^ (m + 1)) := by
      intro j
      have hφ_diff : DifferentiableOn ℂ (φ N j) (Ω₁ N) := by
        have h1 := differentiableOn_gradBivariateC_comp (S N) ((hCd j).mono hΩ1R)
        have hdot : DifferentiableOn ℂ (fun s => dot2C (gradBivariateC n (S N) (D.C_arc N j s)) (V_col N j s)) (Ω₁ N) :=
          ((differentiableOn_fst.comp h1 (mapsTo_image _ _)).mul (differentiableOn_fst.comp (hVd j) (mapsTo_image _ _))).add
            ((differentiableOn_snd.comp h1 (mapsTo_image _ _)).mul (differentiableOn_snd.comp (hVd j) (mapsTo_image _ _)))
        exact (hKd j).sub hdot
      have hφ_real : ∀ x : ℝ, |x| ≤ R₁ N → (φ N j x).im = 0 := fun x hx => by
        dsimp only [φ]; rw [Complex.sub_im, hKr j x hx]
        have hCeq : D.C_arc N j x = ofReal2 ((D.C_arc N j x).1.re, (D.C_arc N j x).2.re) :=
          Prod.ext (Complex.ext rfl (hCr j x (hx.trans hR1le)).1) (Complex.ext rfl (hCr j x (hx.trans hR1le)).2)
        have hVeq : V_col N j x = ofReal2 ((V_col N j x).1.re, (V_col N j x).2.re) :=
          Prod.ext (Complex.ext rfl (hVr j x hx).1) (Complex.ext rfl (hVr j x hx).2)
        rw [hCeq, gradBivariateC_ofReal2, hVeq, dot2C_ofReal2, Complex.ofReal_im, sub_self]
      have hφ_bd : ∀ s ∈ closedBall (0 : ℂ) (R₁ N), ‖φ N j s‖ ≤ C_grad * B_tr N := fun s hs => by
        have hsR : s ∈ closedBall (0 : ℂ) (D.R N) := closedBall_subset_closedBall hR1le hs
        have hM_nn : 0 ≤ C_S * (D.G N + (D.R N) ^ n) :=
          mul_nonneg hCS_pos.le (by linarith [D.hG_ge1 N, pow_nonneg (by linarith : (0 : ℝ) ≤ D.R N) n])
        have hgrad := norm2C_gradBivariateC_col_le (S N) (by linarith) hM_nn (D.hε_nn N) hε1 (D.hδ_nn N)
          (by linarith) (hsamp (Classical.arbitrary (Fin I)) j).2.1 hN.2.2.1 (mem_closedBall_zero_iff.mp hsR)
          (hCa j s hsR).1 (hCa j s hsR).2
        have hdot := (norm_dot2C_le (gradBivariateC n (S N) (D.C_arc N j s)) (V_col N j s)).trans
          (mul_le_mul_of_nonneg_right hgrad (norm2C_nonneg _))
        have hc3s := hc3 j s hs
        calc ‖φ N j s‖ ≤ ‖K_col N j s‖ + ‖dot2C (gradBivariateC n (S N) (D.C_arc N j s)) (V_col N j s)‖ := norm_sub_le _ _
          _ ≤ ‖K_col N j s‖ + (2 * (n + 1 : ℝ) ^ 3 * (2 * T_box) ^ n * C_S) * ((D.G N + (D.R N) ^ n) * norm2C (V_col N j s)) := by
              have hre : 2 * (n + 1 : ℝ) ^ 3 * (2 * T_box) ^ n * (C_S * (D.G N + (D.R N) ^ n)) * norm2C (V_col N j s) =
                  (2 * (n + 1 : ℝ) ^ 3 * (2 * T_box) ^ n * C_S) * ((D.G N + (D.R N) ^ n) * norm2C (V_col N j s)) := by ring
              linarith
          _ ≤ C_grad * (‖K_col N j s‖ + (D.G N + (D.R N) ^ n) * norm2C (V_col N j s)) := by
              have hnn1 : 0 ≤ ‖K_col N j s‖ := norm_nonneg _
              have hnn2 : 0 ≤ (D.G N + (D.R N) ^ n) * norm2C (V_col N j s) :=
                mul_nonneg (by linarith [D.hG_ge1 N, pow_nonneg (by linarith : (0 : ℝ) ≤ D.R N) n]) (norm2C_nonneg _)
              dsimp only [C_grad]; nlinarith
          _ ≤ C_grad * B_tr N := mul_le_mul_of_nonneg_left hc3s (by linarith)
      have hφ_val : ∀ i₀ : Fin (m + 1), |(φ N j (D.s_par N (Fin.castLE hmI i₀) j)).re| ≤ 3 * C_dQS + 1 := by
        intro i₀; let i := Fin.castLE hmI i₀
        have hcs : |dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j)| ≤ 3 * C_dQS := by
          have h2 : norm2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) ≤ C_dQS := by
            linarith [hbdQS i j, norm2_nonneg (dQ_bar N i j - gradBivariate n (S N) (D.yBar N i j))]
          calc |dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j)|
              ≤ norm2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) * norm2 (v N i j - w N i j) :=
                abs_dot2_le_norm2_mul _ _
            _ ≤ C_dQS * 3 := mul_le_mul h2 (hsamp i j).2.2.1 (norm2_nonneg _) hCdQS_pos.le
            _ = 3 * C_dQS := by ring
        have htri := abs_sub_le (φ N j (D.s_par N i j)).re (dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j)) 0
        rw [sub_zero, sub_zero, abs_sub_comm (φ N j (D.s_par N i j)).re] at htri
        linarith [(hsamp i j).2.2.2]
      have hu := univariate_taylor_poly_from_nodes (hΩ₁_open N) (by linarith : 1 ≤ T_box + 1)
        (by linarith : (T_box + 1) + 1 ≤ R₁ N) (mul_nonneg (by linarith) (hBtr_nn N))
        (by linarith) hCVm_pos hΩ1s hφ_diff hφ_real hφ_bd
        (fun i₀ => (hsamp (Fin.castLE hmI i₀) j).1) (hVm j) hφ_val
      refine ⟨fun r => (hu.1 r).trans (by dsimp only [C_L]; nlinarith), fun i => (hu.2 (D.s_par N i j) (hsamp i j).1).1⟩
    exact ⟨fun j r => (hφ_extract j).1 r, fun i j => (hφ_extract j).2 i⟩
  -- Assemble all conclusions
  refine ⟨S, p, q, L, C_poly, C_dQS, hCpoly_pos, hCdQS_pos, ?_, ?_⟩
  · filter_upwards [habs_ev, hdQS_bd_ev, hL_ev] with N hN hbdQS ⟨hLbd, _⟩
    exact ⟨fun i k => (hN.2.2.2.1 i k).trans (le_max_left _ _),
      fun j l => (hN.2.2.2.2.1 j l).trans (le_max_left _ _),
      fun j r => (hLbd j r).trans (le_max_right _ _), hbdQS⟩
  · intro i j
    have hline4 : Tendsto (fun N =>
        dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j) -
          polyEvalReal m (L N j) (D.s_par N i j)) atTop (𝓝 0) := by
      have hrem : Tendsto (fun N => (φ N j (D.s_par N i j)).re - polyEvalReal m (L N j) (D.s_par N i j)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hL_tail_zero
        filter_upwards [hL_ev] with N ⟨_, hrem⟩; rw [Real.norm_eq_abs]; exact hrem i j
      have hsum : Tendsto (fun N =>
          (dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j) - (φ N j (D.s_par N i j)).re) +
          ((φ N j (D.s_par N i j)).re - polyEvalReal m (L N j) (D.s_par N i j))) atTop (𝓝 0) := by
        simpa using (hφ_sample i j).add hrem
      refine hsum.congr fun N => by ring
    have hcompat : Tendsto (fun N =>
        (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j) -
          ((polyDerivEvalReal n (q N j) (D.s_par N i j) + H_Q' N i j) +
            polyEvalReal m (L N j) (D.s_par N i j))) atTop (𝓝 0) := by
      have hsum : Tendsto (fun N =>
          (dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (w N i j) -
            (polyDerivEvalReal n (q N j) (D.s_par N i j) + H_Q' N i j)) +
          (dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j - w N i j) -
            polyEvalReal m (L N j) (D.s_par N i j)) -
          (dot2 (dQ N i j - gradBivariate n (S N) (D.yPos N i j)) (v N i j) -
            (polyDerivEvalReal n (p N i) (D.t_par N i j) + H_P' N i j))) atTop (𝓝 0) := by
        simpa using ((hline3 i j).add hline4).sub (hline2 i j)
      refine hsum.congr fun N => ?_; unfold dot2; dsimp; ring
    exact ⟨(hlim_all i j).2.2.2.2.1, (hlim_all i j).2.2.2.2.2.1, hline2 i j, hline3 i j, hline4, hcompat⟩

end SmallParameterStandardMap.R22.Step5
