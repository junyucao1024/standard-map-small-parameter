module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2b2_ElimBAndJacISeries
public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c1_HoloInvAndCanon

@[expose] public section

/-!
# `R02` Stage 2c2c2a: Uniform Holomorphic Bounds and Area Integral `G`, `η`

Provides compact, uniform `K`-independent holomorphic bounds and the area-normalization
primitive `G(I) = ∑' k, cJ (k, k) / (k + 1) * I ^ k`, `η(I) = I * G(I)`:
1. `s2Norm_derivU_half_le`, `s2Norm_derivV_half_le`, `s2Norm_scale_order1`, `s2Eval_zero_zero`.
2. `holo_sub_one_le_half` (1D Schwarz-type bound) and `holo2_fderiv_close_id` (2D derivative bound).
3. `moserPhi_diff_and_jacMat` and `moser_J0_and_G_props` (`HasDerivAt η (J₀ I) I`,
   `‖J₀ I - 1‖ ≤ 1 / 2`, `‖G I - 1‖ ≤ 1 / 2`, realness on `ℝ`).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Uniform power-series derivative and near-identity helpers -/

lemma s2Eval_zero_zero (c : ℕ × ℕ → ℂ) : s2Eval c 0 0 = c (0, 0) := by
  unfold s2Eval
  rw [tsum_eq_single (0, 0) (fun p hp => by
    rcases p with ⟨a, b⟩
    by_cases ha : a = 0
    · simp [zero_pow (show b ≠ 0 from fun hb => hp (Prod.ext ha hb))]
    · simp [zero_pow ha])]
  simp

private lemma nat_mul_half_pow_le_one (n : ℕ) : (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
  have hlt : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [one_div, inv_pow]
  exact (mul_inv_le_iff₀ (pow_pos two_pos n)).mpr (by simpa using hlt)

lemma s2Norm_derivU_half_le {r : ℝ} (hr : 0 < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c) :
    s2Norm (r / 2) (s2DerivU c) ≤ (2 / r) * s2Norm r c := by
  have hd := hasS2Norm_derivU (r' := r / 2) (by positivity) (by linarith) hc
  have hshift : Summable (fun p : ℕ × ℕ => ‖c (p.1 + 1, p.2)‖ * r ^ ((p.1 + 1) + p.2)) :=
    hc.comp_injective (fun a b (h : (a.1 + 1, a.2) = (b.1 + 1, b.2)) => by
      cases a; cases b; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2)
  have hterm : ∀ p : ℕ × ℕ, ‖s2DerivU c p‖ * (r / 2) ^ (p.1 + p.2) ≤
      (2 / r) * (‖c (p.1 + 1, p.2)‖ * r ^ ((p.1 + 1) + p.2)) := fun p => by
    dsimp only [s2DerivU]
    rw [norm_mul, Complex.norm_natCast]
    have hpow : (r / 2) ^ (p.1 + p.2) = (2 / r) * (1 / 2 : ℝ) ^ (p.1 + 1 + p.2) * r ^ (p.1 + 1 + p.2) := by
      rw [div_pow, one_div, inv_pow, show p.1 + 1 + p.2 = (p.1 + p.2) + 1 by omega, pow_succ (2 : ℝ),
        pow_succ r]
      field_simp [hr.ne']
    have hle_nat : ((p.1 + 1 : ℕ) : ℝ) ≤ ((p.1 + 1 + p.2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right (p.1 + 1) p.2
    have hdeg : ((p.1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (p.1 + 1 + p.2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hle_nat (by positivity)).trans (nat_mul_half_pow_le_one _)
    rw [hpow]
    calc ((p.1 + 1 : ℕ) : ℝ) * ‖c (p.1 + 1, p.2)‖ *
          ((2 / r) * (1 / 2 : ℝ) ^ (p.1 + 1 + p.2) * r ^ (p.1 + 1 + p.2))
        = (((p.1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (p.1 + 1 + p.2)) *
          ((2 / r) * (‖c (p.1 + 1, p.2)‖ * r ^ (p.1 + 1 + p.2))) := by ring
      _ ≤ 1 * ((2 / r) * (‖c (p.1 + 1, p.2)‖ * r ^ (p.1 + 1 + p.2))) :=
          mul_le_mul_of_nonneg_right hdeg (by positivity)
      _ = (2 / r) * (‖c (p.1 + 1, p.2)‖ * r ^ (p.1 + 1 + p.2)) := one_mul _
  have hle_shift : ∑' p : ℕ × ℕ, ‖c (p.1 + 1, p.2)‖ * r ^ ((p.1 + 1) + p.2) ≤ s2Norm r c :=
    tsum_comp_le_tsum_of_inj hc (fun _ => by positivity) (fun a b (h : (a.1 + 1, a.2) = (b.1 + 1, b.2)) => by
      cases a; cases b; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2)
  calc s2Norm (r / 2) (s2DerivU c)
      ≤ ∑' p : ℕ × ℕ, (2 / r) * (‖c (p.1 + 1, p.2)‖ * r ^ ((p.1 + 1) + p.2)) :=
        hd.tsum_le_tsum hterm (hshift.mul_left _)
    _ = (2 / r) * ∑' p : ℕ × ℕ, ‖c (p.1 + 1, p.2)‖ * r ^ ((p.1 + 1) + p.2) := tsum_mul_left
    _ ≤ (2 / r) * s2Norm r c := mul_le_mul_of_nonneg_left hle_shift (by positivity)

lemma s2Norm_derivV_half_le {r : ℝ} (hr : 0 < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c) :
    s2Norm (r / 2) (s2DerivV c) ≤ (2 / r) * s2Norm r c := by
  have hd := hasS2Norm_derivV (r' := r / 2) (by positivity) (by linarith) hc
  have hshift : Summable (fun p : ℕ × ℕ => ‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1))) :=
    hc.comp_injective (fun a b (h : (a.1, a.2 + 1) = (b.1, b.2 + 1)) => by
      cases a; cases b; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2)
  have hterm : ∀ p : ℕ × ℕ, ‖s2DerivV c p‖ * (r / 2) ^ (p.1 + p.2) ≤
      (2 / r) * (‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1))) := fun p => by
    dsimp only [s2DerivV]
    rw [norm_mul, Complex.norm_natCast]
    have hpow : (r / 2) ^ (p.1 + p.2) = (2 / r) * (1 / 2 : ℝ) ^ (p.1 + (p.2 + 1)) * r ^ (p.1 + (p.2 + 1)) := by
      rw [div_pow, one_div, inv_pow, show p.1 + (p.2 + 1) = (p.1 + p.2) + 1 by omega, pow_succ (2 : ℝ),
        pow_succ r]
      field_simp [hr.ne']
    have hle_nat : ((p.2 + 1 : ℕ) : ℝ) ≤ ((p.1 + (p.2 + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left (p.2 + 1) p.1
    have hdeg : ((p.2 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (p.1 + (p.2 + 1)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hle_nat (by positivity)).trans (nat_mul_half_pow_le_one _)
    rw [hpow]
    calc ((p.2 + 1 : ℕ) : ℝ) * ‖c (p.1, p.2 + 1)‖ *
          ((2 / r) * (1 / 2 : ℝ) ^ (p.1 + (p.2 + 1)) * r ^ (p.1 + (p.2 + 1)))
        = (((p.2 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (p.1 + (p.2 + 1))) *
          ((2 / r) * (‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1)))) := by ring
      _ ≤ 1 * ((2 / r) * (‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1)))) :=
          mul_le_mul_of_nonneg_right hdeg (by positivity)
      _ = (2 / r) * (‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1))) := one_mul _
  have hle_shift : ∑' p : ℕ × ℕ, ‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1)) ≤ s2Norm r c :=
    tsum_comp_le_tsum_of_inj hc (fun _ => by positivity) (fun a b (h : (a.1, a.2 + 1) = (b.1, b.2 + 1)) => by
      cases a; cases b; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2)
  calc s2Norm (r / 2) (s2DerivV c)
      ≤ ∑' p : ℕ × ℕ, (2 / r) * (‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1))) :=
        hd.tsum_le_tsum hterm (hshift.mul_left _)
    _ = (2 / r) * ∑' p : ℕ × ℕ, ‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1)) := tsum_mul_left
    _ ≤ (2 / r) * s2Norm r c := mul_le_mul_of_nonneg_left hle_shift (by positivity)

lemma s2Norm_scale_order1 {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R) (hle : ρ ≤ R)
    {c : ℕ × ℕ → ℂ} (hc : HasS2Norm R c) (hc0 : c (0, 0) = 0) :
    s2Norm ρ c ≤ (ρ / R) * s2Norm R c := by
  have hcρ : HasS2Norm ρ c := hasS2Norm_mono hρ hle hc
  have hterm : ∀ p : ℕ × ℕ, ‖c p‖ * ρ ^ (p.1 + p.2) ≤ (ρ / R) * (‖c p‖ * R ^ (p.1 + p.2)) := fun p => by
    by_cases hp0 : p.1 + p.2 = 0
    · have hp : p = (0, 0) := Prod.ext (by omega) (by omega)
      rw [hp, hc0, norm_zero, zero_mul, zero_mul, mul_zero]
    · have hge1 : 1 ≤ p.1 + p.2 := by omega
      have hrat : (ρ / R) ^ (p.1 + p.2) ≤ ρ / R := by
        simpa [pow_one] using pow_le_pow_of_le_one (by positivity) ((div_le_one hR).mpr hle) hge1
      have hpow : ρ ^ (p.1 + p.2) = (ρ / R) ^ (p.1 + p.2) * R ^ (p.1 + p.2) := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
      rw [hpow]
      calc ‖c p‖ * ((ρ / R) ^ (p.1 + p.2) * R ^ (p.1 + p.2))
          = (ρ / R) ^ (p.1 + p.2) * (‖c p‖ * R ^ (p.1 + p.2)) := by ring
        _ ≤ (ρ / R) * (‖c p‖ * R ^ (p.1 + p.2)) := mul_le_mul_of_nonneg_right hrat (by positivity)
  calc s2Norm ρ c ≤ ∑' p : ℕ × ℕ, (ρ / R) * (‖c p‖ * R ^ (p.1 + p.2)) :=
        hcρ.tsum_le_tsum hterm (hc.mul_left _)
    _ = (ρ / R) * s2Norm R c := tsum_mul_left

/-- Uniform Schwarz-type bound: if `f` is holomorphic on `ball 0 R` with `f 0 = 1` and
`‖f z‖ ≤ M` (`M ≥ 1`), then `‖f z - 1‖ ≤ 1 / 2` on `ball 0 (R / (64 * M))`. -/
lemma holo_sub_one_le_half {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hf0 : f 0 = 1)
    (hf_bd : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) (R / (64 * M)), ‖f z - 1‖ ≤ 1 / 2 := by
  let g2 : ℂ × ℂ → ℂ := fun z => f z.1 - 1
  have ht := taylor2_spec (f := g2) (R₀ := R) (R₁ := R / 2) (R := R / 4) (M := M + 1)
    (by positivity) (by linarith) (by linarith) (by linarith)
    (fun _ _ => hf_diff.sub (differentiableOn_const 1))
    (fun u _ => differentiableOn_const (f u - 1))
    (fun u hu _ _ => by
      have h1 := norm_sub_le (f u) 1; rw [norm_one] at h1; linarith [hf_bd u hu])
  have hc0 : taylor2 g2 (0, 0) = 0 := by
    have h0 := ht.2.2.2 (u := 0) (v := 0) (by simp; positivity) (by simp; positivity)
    rw [s2Eval_zero_zero] at h0; simpa [g2, hf0] using h0
  intro z hz
  have hz_lt : ‖z‖ < R / (64 * M) := mem_ball_zero_iff.mp hz
  set ρ : ℝ := R / (64 * M)
  have hρ_le : ρ ≤ R / 4 := by
    dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hev := ht.2.2.2 (u := z) (v := 0) (hz_lt.le.trans hρ_le) (by simp; positivity)
  have hnorm_le : ‖g2 (z, 0)‖ ≤ s2Norm ρ (taylor2 g2) := by
    rw [← hev]; exact norm_s2Eval_le (by positivity) (hasS2Norm_mono (by positivity) hρ_le ht.2.1)
      hz_lt.le (by simp; positivity)
  have hscale := s2Norm_scale_order1 (by positivity) (by positivity) hρ_le ht.2.1 hc0
  have hbase : s2Norm (R / 4) (taylor2 g2) ≤ 4 * (M + 1) := by
    have h1 := ht.2.2.1
    have hrat : (1 - R / 4 / (R / 2)) ^ 2 = (1 / 4 : ℝ) := by field_simp [hR.ne']; ring
    rw [hrat] at h1; linarith
  have hprod : ρ / (R / 4) * (4 * (M + 1)) ≤ 1 / 2 := by
    have heq : ρ / (R / 4) * (4 * (M + 1)) = (M + 1) / (4 * M) := by
      dsimp [ρ]; field_simp [hR.ne', (show (0 : ℝ) < M by linarith).ne']; ring
    rw [heq, div_le_iff₀ (by linarith)]; linarith
  calc ‖f z - 1‖ = ‖g2 (z, 0)‖ := rfl
    _ ≤ s2Norm ρ (taylor2 g2) := hnorm_le
    _ ≤ (ρ / (R / 4)) * s2Norm (R / 4) (taylor2 g2) := hscale
    _ ≤ (ρ / (R / 4)) * (4 * (M + 1)) := mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ 1 / 2 := hprod

private lemma holo2_comp_deriv_le_quarter {R M₁ : ℝ} (hR : 0 < R) (hM₁ : 0 < M₁)
    {g : ℂ × ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ × ℂ) R))
    (hg_bd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖g z‖ ≤ M₁)
    (hgu0 : fderiv ℂ g 0 (1, 0) = 0) (hgv0 : fderiv ℂ g 0 (0, 1) = 0) :
    ∀ z ∈ ball (0 : ℂ × ℂ) (min (R / 8) (R ^ 2 / (2048 * M₁))),
      ‖fderiv ℂ g z (1, 0)‖ ≤ 1 / 4 ∧ ‖fderiv ℂ g z (0, 1)‖ ≤ 1 / 4 := by
  have ht := taylor2_spec (f := g) (R₀ := R) (R₁ := R / 2) (R := R / 4) (M := M₁)
    (by positivity) (by linarith) (by linarith) hM₁.le
    (fun v hv => hg_diff.comp (differentiableOn_id.prodMk (differentiableOn_const v))
      (fun u hu => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu => hg_diff.comp ((differentiableOn_const u).prodMk differentiableOn_id)
      (fun v hv => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu v hv => hg_bd (u, v) (by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
  set c := taylor2 g
  have hp := s2Eval_partials_spec (by positivity : 0 < R / 4) ht.2.1
  have hfg_eq : ∀ z ∈ ball (0 : ℂ × ℂ) (R / 4),
      fderiv ℂ g z = fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z := by
    intro z hz
    have hev : g =ᶠ[𝓝 z] (fun w : ℂ × ℂ => s2Eval c w.1 w.2) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hw_lt := mem_ball_zero_iff.mp hw
      exact (ht.2.2.2 ((le_max_left _ _).trans_lt hw_lt).le ((le_max_right _ _).trans_lt hw_lt).le).symm
    exact hev.fderiv_eq
  have hdU0 : s2DerivU c (0, 0) = 0 := by
    have h0 := hp.1 0 (Metric.mem_ball_self (by positivity))
    rw [← hfg_eq 0 (Metric.mem_ball_self (by positivity)), hgu0] at h0
    simp only [Prod.fst_zero, Prod.snd_zero, s2Eval_zero_zero] at h0
    exact h0.symm
  have hdV0 : s2DerivV c (0, 0) = 0 := by
    have h0 := hp.2.1 0 (Metric.mem_ball_self (by positivity))
    rw [← hfg_eq 0 (Metric.mem_ball_self (by positivity)), hgv0] at h0
    simp only [Prod.fst_zero, Prod.snd_zero, s2Eval_zero_zero] at h0
    exact h0.symm
  have hc_base : s2Norm (R / 4) c ≤ 4 * M₁ := by
    have h1 := ht.2.2.1
    have hrat : (1 - R / 4 / (R / 2)) ^ 2 = (1 / 4 : ℝ) := by field_simp [hR.ne']; ring
    rw [hrat] at h1; linarith
  have hdU_base : s2Norm (R / 8) (s2DerivU c) ≤ 32 * M₁ / R := by
    have h1 := s2Norm_derivU_half_le (by positivity : 0 < R / 4) ht.2.1
    rw [show R / 4 / 2 = R / 8 by ring, show 2 / (R / 4) = 8 / R by field_simp [hR.ne']; ring] at h1
    calc s2Norm (R / 8) (s2DerivU c) ≤ (8 / R) * s2Norm (R / 4) c := h1
      _ ≤ (8 / R) * (4 * M₁) := mul_le_mul_of_nonneg_left hc_base (by positivity)
      _ = 32 * M₁ / R := by ring
  have hdV_base : s2Norm (R / 8) (s2DerivV c) ≤ 32 * M₁ / R := by
    have h1 := s2Norm_derivV_half_le (by positivity : 0 < R / 4) ht.2.1
    rw [show R / 4 / 2 = R / 8 by ring, show 2 / (R / 4) = 8 / R by field_simp [hR.ne']; ring] at h1
    calc s2Norm (R / 8) (s2DerivV c) ≤ (8 / R) * s2Norm (R / 4) c := h1
      _ ≤ (8 / R) * (4 * M₁) := mul_le_mul_of_nonneg_left hc_base (by positivity)
      _ = 32 * M₁ / R := by ring
  intro z hz
  set ρ : ℝ := min (R / 8) (R ^ 2 / (2048 * M₁))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_le : ρ ≤ R / 8 := min_le_left _ _
  have hρ_bd : ρ ≤ R ^ 2 / (2048 * M₁) := min_le_right _ _
  have hz_lt : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
  have hz_b : z ∈ ball (0 : ℂ × ℂ) (R / 4) := ball_subset_ball (by linarith) hz
  have hdU_n : HasS2Norm (R / 8) (s2DerivU c) := hasS2Norm_derivU (by positivity) (by linarith) ht.2.1
  have hdV_n : HasS2Norm (R / 8) (s2DerivV c) := hasS2Norm_derivV (by positivity) (by linarith) ht.2.1
  have hbound : ρ / (R / 8) * (32 * M₁ / R) ≤ 1 / 4 := by
    have h1 : ρ / (R / 8) * (32 * M₁ / R) = ρ * (256 * M₁ / R ^ 2) := by
      field_simp [hR.ne']; ring
    rw [h1]
    calc ρ * (256 * M₁ / R ^ 2)
        ≤ (R ^ 2 / (2048 * M₁)) * (256 * M₁ / R ^ 2) := mul_le_mul_of_nonneg_right hρ_bd (by positivity)
      _ = 1 / 8 := by field_simp [hR.ne', hM₁.ne']; ring
      _ ≤ 1 / 4 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [hfg_eq z hz_b, hp.1 z hz_b]
    calc ‖s2Eval (s2DerivU c) z.1 z.2‖
        ≤ s2Norm ρ (s2DerivU c) := norm_s2Eval_le hρ_pos.le (hasS2Norm_mono hρ_pos.le hρ_le hdU_n)
          ((le_max_left _ _).trans_lt hz_lt).le ((le_max_right _ _).trans_lt hz_lt).le
      _ ≤ (ρ / (R / 8)) * s2Norm (R / 8) (s2DerivU c) :=
          s2Norm_scale_order1 hρ_pos.le (by positivity) hρ_le hdU_n hdU0
      _ ≤ (ρ / (R / 8)) * (32 * M₁ / R) := mul_le_mul_of_nonneg_left hdU_base (by positivity)
      _ ≤ 1 / 4 := hbound
  · rw [hfg_eq z hz_b, hp.2.1 z hz_b]
    calc ‖s2Eval (s2DerivV c) z.1 z.2‖
        ≤ s2Norm ρ (s2DerivV c) := norm_s2Eval_le hρ_pos.le (hasS2Norm_mono hρ_pos.le hρ_le hdV_n)
          ((le_max_left _ _).trans_lt hz_lt).le ((le_max_right _ _).trans_lt hz_lt).le
      _ ≤ (ρ / (R / 8)) * s2Norm (R / 8) (s2DerivV c) :=
          s2Norm_scale_order1 hρ_pos.le (by positivity) hρ_le hdV_n hdV0
      _ ≤ (ρ / (R / 8)) * (32 * M₁ / R) := mul_le_mul_of_nonneg_left hdV_base (by positivity)
      _ ≤ 1 / 4 := hbound

/-- Uniform 2D derivative closeness to identity: if `F` is holomorphic on `ball 0 R` with
`jacMat F 0 = 1` and `‖F z‖ ≤ M` (`M ≥ 1`), then `‖fderiv ℂ F z - id‖ ≤ 1 / 2`
on `ball 0 (min (R / 8) (R ^ 2 / (2048 * (M + R))))`. -/
lemma holo2_fderiv_close_id {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M) {F : ℂ × ℂ → ℂ × ℂ}
    (hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ × ℂ) R)) (hJ0 : jacMat F 0 = 1)
    (hF_bd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖F z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ × ℂ) (min (R / 8) (R ^ 2 / (2048 * (M + R)))),
      ‖fderiv ℂ F z - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 1 / 2 := by
  let H : ℂ × ℂ → ℂ × ℂ := fun z => F z - z
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ × ℂ) R) := hF_diff.sub differentiableOn_id
  have hH_bd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖H z‖ ≤ M + R := fun z hz => by
    have h1 := norm_sub_le (F z) z; have hz_lt : ‖z‖ < R := mem_ball_zero_iff.mp hz; linarith [hF_bd z hz]
  have hH_fderiv : ∀ z ∈ ball (0 : ℂ × ℂ) R,
      fderiv ℂ H z = fderiv ℂ F z - ContinuousLinearMap.id ℂ (ℂ × ℂ) := fun z hz =>
    ((hF_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
  have hH1_fderiv : ∀ z ∈ ball (0 : ℂ × ℂ) R,
      fderiv ℂ (fun w => (H w).1) z = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ H z) := fun z hz =>
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp z
      (hH_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt).fderiv
  have hH2_fderiv : ∀ z ∈ ball (0 : ℂ × ℂ) R,
      fderiv ℂ (fun w => (H w).2) z = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ H z) := fun z hz =>
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp z
      (hH_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt).fderiv
  have hJ0_entries : fderiv ℂ F 0 (1, 0) = (1, 0) ∧ fderiv ℂ F 0 (0, 1) = (0, 1) := by
    have h00 := congrFun (congrFun hJ0 0) 0; have h10 := congrFun (congrFun hJ0 1) 0
    have h01 := congrFun (congrFun hJ0 0) 1; have h11 := congrFun (congrFun hJ0 1) 1
    simp only [jacMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h10 h01 h11
    exact ⟨Prod.ext h00 h10, Prod.ext h01 h11⟩
  have h1 := holo2_comp_deriv_le_quarter hR (by positivity : 0 < M + R) (g := fun w => (H w).1)
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hH_diff)
    (fun z hz => (le_max_left _ _).trans (hH_bd z hz))
    (by rw [hH1_fderiv 0 (Metric.mem_ball_self hR), hH_fderiv 0 (Metric.mem_ball_self hR)]; simp [hJ0_entries.1])
    (by rw [hH1_fderiv 0 (Metric.mem_ball_self hR), hH_fderiv 0 (Metric.mem_ball_self hR)]; simp [hJ0_entries.2])
  have h2 := holo2_comp_deriv_le_quarter hR (by positivity : 0 < M + R) (g := fun w => (H w).2)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hH_diff)
    (fun z hz => (le_max_right _ _).trans (hH_bd z hz))
    (by rw [hH2_fderiv 0 (Metric.mem_ball_self hR), hH_fderiv 0 (Metric.mem_ball_self hR)]; simp [hJ0_entries.1])
    (by rw [hH2_fderiv 0 (Metric.mem_ball_self hR), hH_fderiv 0 (Metric.mem_ball_self hR)]; simp [hJ0_entries.2])
  intro z hz
  have hz_R : z ∈ ball (0 : ℂ × ℂ) R := ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz
  rw [← hH_fderiv z hz_R]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ⟨v₁, v₂⟩ => ?_
  have hdecomp : (v₁, v₂) = v₁ • ((1 : ℂ), (0 : ℂ)) + v₂ • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  have hL : fderiv ℂ H z (v₁, v₂) = v₁ • fderiv ℂ H z (1, 0) + v₂ • fderiv ℂ H z (0, 1) := by
    conv_lhs => rw [hdecomp]; rw [map_add, map_smul, map_smul]
  have h1z := h1 z hz; have h2z := h2 z hz
  rw [hH1_fderiv z hz_R] at h1z; rw [hH2_fderiv z hz_R] at h2z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at h1z h2z
  rw [hL, Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    calc ‖v₁ * (fderiv ℂ H z (1, 0)).1 + v₂ * (fderiv ℂ H z (0, 1)).1‖
        ≤ ‖v₁‖ * ‖(fderiv ℂ H z (1, 0)).1‖ + ‖v₂‖ * ‖(fderiv ℂ H z (0, 1)).1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖(v₁, v₂)‖ * (1 / 4) + ‖(v₁, v₂)‖ * (1 / 4) := by
          gcongr
          · exact le_max_left _ _
          · exact h1z.1
          · exact le_max_right _ _
          · exact h1z.2
      _ = 1 / 2 * ‖(v₁, v₂)‖ := by ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc ‖v₁ * (fderiv ℂ H z (1, 0)).2 + v₂ * (fderiv ℂ H z (0, 1)).2‖
        ≤ ‖v₁‖ * ‖(fderiv ℂ H z (1, 0)).2‖ + ‖v₂‖ * ‖(fderiv ℂ H z (0, 1)).2‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖(v₁, v₂)‖ * (1 / 4) + ‖(v₁, v₂)‖ * (1 / 4) := by
          gcongr
          · exact le_max_left _ _
          · exact h2z.1
          · exact le_max_right _ _
          · exact h2z.2
      _ = 1 / 2 * ‖(v₁, v₂)‖ := by ring

/-! ## 2. Jacobian matrix of `moserPhi` and the area-normalization primitive `G`, `η` -/

lemma moserPhi_diff_and_jacMat {r : ℝ} (hr : 0 < r) {U₁ U₂ : ℕ × ℕ → ℂ}
    (hU1 : HasS2Norm r U₁) (hU2 : HasS2Norm r U₂)
    (hoU1 : HasOrderGe 2 U₁) (hoU2 : HasOrderGe 2 U₂) :
    DifferentiableOn ℂ (moserPhi U₁ U₂) (ball (0 : ℂ × ℂ) r) ∧
    moserPhi U₁ U₂ 0 = 0 ∧
    jacMat (moserPhi U₁ U₂) 0 = 1 ∧
    ∀ z ∈ ball (0 : ℂ × ℂ) r,
      jacMat (moserPhi U₁ U₂) z = !![1 + s2Eval (s2DerivU U₁) z.1 z.2, s2Eval (s2DerivV U₁) z.1 z.2;
        s2Eval (s2DerivU U₂) z.1 z.2, 1 + s2Eval (s2DerivV U₂) z.1 z.2] := by
  have hdiff : DifferentiableOn ℂ (moserPhi U₁ U₂) (ball (0 : ℂ × ℂ) r) := fun z hz => by
    have h1 := (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).add (s2Eval_hasFDerivAt hr hU1 hz)
    have h2 := (hasFDerivAt_snd (𝕜 := ℂ) (p := z)).add (s2Eval_hasFDerivAt hr hU2 hz)
    exact ((h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).differentiableAt.differentiableWithinAt
  have hjac : ∀ z ∈ ball (0 : ℂ × ℂ) r,
      jacMat (moserPhi U₁ U₂) z = !![1 + s2Eval (s2DerivU U₁) z.1 z.2, s2Eval (s2DerivV U₁) z.1 z.2;
        s2Eval (s2DerivU U₂) z.1 z.2, 1 + s2Eval (s2DerivV U₂) z.1 z.2] := by
    intro z hz
    have hfd1 := (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).add (s2Eval_hasFDerivAt hr hU1 hz)
    have hfd2 := (hasFDerivAt_snd (𝕜 := ℂ) (p := z)).add (s2Eval_hasFDerivAt hr hU2 hz)
    have hfd : HasFDerivAt (moserPhi U₁ U₂) _ z :=
      (hfd1.prodMk hfd2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hp1 := s2Eval_partials_spec hr hU1; have hp2 := s2Eval_partials_spec hr hU2
    refine jacMat_eq_of_hasFDerivAt hfd ?_ ?_
    · ext
      · simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
          smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
        rw [← hp1.1 z hz, (s2Eval_hasFDerivAt hr hU1 hz).fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, mul_one, mul_zero, add_zero]
      · simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
          smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← hp2.1 z hz, (s2Eval_hasFDerivAt hr hU2 hz).fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, mul_one, mul_zero, add_zero]
    · ext
      · simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
          smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← hp1.2.1 z hz, (s2Eval_hasFDerivAt hr hU1 hz).fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, mul_one, mul_zero, zero_add]
      · simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
          smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← hp2.2.1 z hz, (s2Eval_hasFDerivAt hr hU2 hz).fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, mul_one, mul_zero, zero_add]
  have h0 : moserPhi U₁ U₂ 0 = 0 := by
    simp [moserPhi, Prod.zero_eq_mk, s2Eval_zero_zero, hoU1 (0, 0) (by omega), hoU2 (0, 0) (by omega)]
  have hJ0 : jacMat (moserPhi U₁ U₂) 0 = 1 := by
    rw [hjac 0 (Metric.mem_ball_self hr)]
    simp only [Prod.fst_zero, Prod.snd_zero, s2Eval_zero_zero, s2DerivU, s2DerivV,
      hoU1 (1, 0) (by omega), hoU1 (0, 1) (by omega), hoU2 (1, 0) (by omega), hoU2 (0, 1) (by omega),
      mul_zero, add_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact ⟨hdiff, h0, hJ0, hjac⟩

/-- Area-normalization primitive `G(I) = ∑' k, cJ (k, k) / (k + 1) * I ^ k`, `η(I) = I * G(I)`,
with `HasDerivAt η (iSeries1D cJ I) I` and uniform bounds `‖iSeries1D cJ I - 1‖ ≤ 1 / 2`,
`‖G I - 1‖ ≤ 1 / 2` on `ball 0 (r ^ 2 / 2048)`. -/
lemma moser_J0_and_G_props {r : ℝ} (hr : 0 < r) (hr48 : r ≤ 1 / 48)
    {U₁ U₂ cJ : ℕ × ℕ → ℂ} (hU1 : HasS2Norm r U₁) (hU2 : HasS2Norm r U₂)
    (hcJ : HasS2Norm (r / 2) cJ) (hoU1 : HasOrderGe 2 U₁) (hoU2 : HasOrderGe 2 U₂)
    (hiJ : IsISeries cJ) (hcJ0 : cJ (0, 0) = 1) (hrcJ : IsRealS2 cJ)
    (hsum : s2Norm r U₁ + s2Norm r U₂ ≤ r ^ ((3 : ℝ) / 2))
    (hdet : ∀ z ∈ ball (0 : ℂ × ℂ) (r / 2),
      (jacMat (moserPhi U₁ U₂) z).det = iSeries1D cJ (z.1 * z.2)) :
    let Rη : ℝ := r ^ 2 / 2048
    let cG : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then cJ p / ((p.1 : ℂ) + 1) else 0
    let G : ℂ → ℂ := iSeries1D cG
    let η : ℂ → ℂ := fun I => I * G I
    DifferentiableOn ℂ G (ball (0 : ℂ) Rη) ∧
    DifferentiableOn ℂ η (ball (0 : ℂ) Rη) ∧
    G 0 = 1 ∧ η 0 = 0 ∧ iSeries1D cJ 0 = 1 ∧
    (∀ I ∈ ball (0 : ℂ) Rη, HasDerivAt η (iSeries1D cJ I) I) ∧
    (∀ I ∈ ball (0 : ℂ) Rη, ‖iSeries1D cJ I - 1‖ ≤ 1 / 2) ∧
    (∀ I ∈ ball (0 : ℂ) Rη, ‖G I - 1‖ ≤ 1 / 2 ∧ G I ≠ 0) ∧
    (∀ x : ℝ, |x| ≤ (r / 2) ^ 2 → (G (x : ℂ)).im = 0) := by
  set Rη : ℝ := r ^ 2 / 2048
  have hRη_pos : 0 < Rη := by dsimp [Rη]; positivity
  have hRη_le : Rη ≤ r ^ 2 / 16 := by dsimp [Rη]; nlinarith [sq_pos_of_pos hr]
  have hRη_lt_sq : Rη < (r / 2) ^ 2 := by dsimp [Rη]; nlinarith [sq_pos_of_pos hr]
  set J₀ := iSeries1D cJ
  have hJ₀_spec := iSeries1D_spec (by positivity : 0 < r / 2) hcJ hiJ
  have hJ₀_0 : J₀ 0 = 1 := by
    unfold J₀ iSeries1D
    rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]; simp [hcJ0]
  have hPhi_jac := (moserPhi_diff_and_jacMat hr hU1 hU2 hoU1 hoU2).2.2.2
  have hsqrt_r : r ^ ((3 : ℝ) / 2) ≤ r / 6 := by
    have h1 : r ^ (3 : ℕ) ≤ (r / 6) ^ (2 : ℕ) := by nlinarith [sq_pos_of_pos hr]
    have hr32 : (r ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = r ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
    have hnn : 0 ≤ r ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hr.le _
    nlinarith [sq_nonneg (r ^ ((3 : ℝ) / 2) - r / 6)]
  have hU1_le : s2Norm r U₁ ≤ r / 6 :=
    (le_add_of_nonneg_right (tsum_nonneg fun _ => by positivity)).trans (hsum.trans hsqrt_r)
  have hU2_le : s2Norm r U₂ ≤ r / 6 :=
    (le_add_of_nonneg_left (tsum_nonneg fun _ => by positivity)).trans (hsum.trans hsqrt_r)
  have hd_le : ∀ {U : ℕ × ℕ → ℂ}, HasS2Norm r U → s2Norm r U ≤ r / 6 →
      s2Norm (r / 2) (s2DerivU U) ≤ 1 / 3 ∧ s2Norm (r / 2) (s2DerivV U) ≤ 1 / 3 := by
    intro U hU hUle
    constructor
    · calc s2Norm (r / 2) (s2DerivU U) ≤ (2 / r) * s2Norm r U := s2Norm_derivU_half_le hr hU
        _ ≤ (2 / r) * (r / 6) := mul_le_mul_of_nonneg_left hUle (by positivity)
        _ = 1 / 3 := by field_simp [hr.ne']; ring
    · calc s2Norm (r / 2) (s2DerivV U) ≤ (2 / r) * s2Norm r U := s2Norm_derivV_half_le hr hU
        _ ≤ (2 / r) * (r / 6) := mul_le_mul_of_nonneg_left hUle (by positivity)
        _ = 1 / 3 := by field_simp [hr.ne']; ring
  have hJ₀_bd2 : ∀ I ∈ ball (0 : ℂ) (r ^ 2 / 16), ‖J₀ I‖ ≤ 2 := by
    intro I hI
    have hI_lt : ‖I‖ < r ^ 2 / 16 := mem_ball_zero_iff.mp hI
    let u : ℂ := I / ((r / 4 : ℝ) : ℂ); let v : ℂ := ((r / 4 : ℝ) : ℂ)
    have hu_lt : ‖u‖ < r / 2 := by
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_lt_iff₀ (by positivity)]; nlinarith
    have hv_lt : ‖v‖ < r / 2 := by
      dsimp [v]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    have huv_mem : (u, v) ∈ ball (0 : ℂ × ℂ) (r / 2) := by
      rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt hu_lt hv_lt
    have huv_eq : u * v = I := div_mul_cancel₀ I (Complex.ofReal_ne_zero.mpr (by positivity))
    rw [show J₀ I = (jacMat (moserPhi U₁ U₂) (u, v)).det by rw [← huv_eq, hdet (u, v) huv_mem],
      hPhi_jac (u, v) (ball_subset_ball (by linarith) huv_mem), Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha := (norm_s2Eval_le (by positivity) (hasS2Norm_derivU (by positivity) (by linarith) hU1)
      hu_lt.le hv_lt.le).trans (hd_le hU1 hU1_le).1
    have hb := (norm_s2Eval_le (by positivity) (hasS2Norm_derivV (by positivity) (by linarith) hU1)
      hu_lt.le hv_lt.le).trans (hd_le hU1 hU1_le).2
    have hc := (norm_s2Eval_le (by positivity) (hasS2Norm_derivU (by positivity) (by linarith) hU2)
      hu_lt.le hv_lt.le).trans (hd_le hU2 hU2_le).1
    have hd := (norm_s2Eval_le (by positivity) (hasS2Norm_derivV (by positivity) (by linarith) hU2)
      hu_lt.le hv_lt.le).trans (hd_le hU2 hU2_le).2
    have h1 : ‖1 + s2Eval (s2DerivU U₁) u v‖ ≤ 4 / 3 := by
      have := norm_add_le (1 : ℂ) (s2Eval (s2DerivU U₁) u v); rw [norm_one] at this; linarith
    have h2 : ‖1 + s2Eval (s2DerivV U₂) u v‖ ≤ 4 / 3 := by
      have := norm_add_le (1 : ℂ) (s2Eval (s2DerivV U₂) u v); rw [norm_one] at this; linarith
    calc ‖(1 + s2Eval (s2DerivU U₁) u v) * (1 + s2Eval (s2DerivV U₂) u v) -
            s2Eval (s2DerivV U₁) u v * s2Eval (s2DerivU U₂) u v‖
        ≤ ‖1 + s2Eval (s2DerivU U₁) u v‖ * ‖1 + s2Eval (s2DerivV U₂) u v‖ +
          ‖s2Eval (s2DerivV U₁) u v‖ * ‖s2Eval (s2DerivU U₂) u v‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (4 / 3) * (4 / 3) + (1 / 3) * (1 / 3) := by gcongr
      _ ≤ 2 := by norm_num
  have hJ₀_sub : ∀ I ∈ ball (0 : ℂ) Rη, ‖J₀ I - 1‖ ≤ 1 / 2 := by
    have hsub := holo_sub_one_le_half (R := r ^ 2 / 16) (M := 2) (by positivity) (by norm_num)
      (hJ₀_spec.1.mono (ball_subset_ball (by nlinarith [sq_pos_of_pos hr]))) hJ₀_0 hJ₀_bd2
    simpa only [show r ^ 2 / 16 / (64 * 2) = Rη by dsimp [Rη]; ring] using hsub
  let cG : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then cJ p / ((p.1 : ℂ) + 1) else 0
  have hiG : IsISeries cG := fun p hne => by dsimp [cG]; simp [hne]
  have hcG : HasS2Norm (r / 2) cG := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) hcJ
    dsimp only [cG]; split_ifs
    · rw [norm_div]
      have hge1 : (1 : ℝ) ≤ ‖((p.1 : ℂ) + 1)‖ := by
        rw [show ((p.1 : ℂ) + 1) = (((p.1 + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact_mod_cast Nat.succ_pos p.1
      exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hge1) (by positivity)
    · rw [norm_zero, zero_mul]; positivity
  have hrG : IsRealS2 cG := fun p => by
    dsimp only [cG]; split_ifs
    · have hd : ((p.1 : ℂ) + 1) = (((p.1 + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hd, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im,
        mul_zero, hrcJ p, zero_mul, add_zero]
    · simp
  let G : ℂ → ℂ := iSeries1D cG
  let η : ℂ → ℂ := fun I => I * G I
  have hG_spec := iSeries1D_spec (by positivity : 0 < r / 2) hcG hiG
  have hG0 : G 0 = 1 := by
    unfold G iSeries1D; rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]; simp [cG, hcJ0]
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) Rη) :=
    hG_spec.1.mono (ball_subset_ball hRη_lt_sq.le)
  have hη_diff : DifferentiableOn ℂ η (ball (0 : ℂ) Rη) := differentiableOn_id.mul hG_diff
  have hη0 : η 0 = 0 := by simp [η]
  -- Derivative `HasDerivAt η (J₀ I) I` via `s2Eval_partials_spec` on `cEtaU`
  let cEtaU : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 + 1 then cJ (p.2, p.2) / ((p.2 : ℂ) + 1) else 0
  have hcEtaU : HasS2Norm (r / 2) cEtaU := by
    have hsum_k : Summable (fun k : ℕ => ‖cJ (k, k)‖ * (r / 2) ^ (k + k)) :=
      hcJ.comp_injective (fun a b (h : (a, a) = (b, b)) => (Prod.mk.inj h).1)
    let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 = p.2 + 1}
    let e : ℕ ≃ S :=
      { toFun := fun k => ⟨(k + 1, k), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext hab.symm rfl) }
    have hind : (fun p : ℕ × ℕ => ‖cEtaU p‖ * (r / 2) ^ (p.1 + p.2)) =
        S.indicator (fun p : ℕ × ℕ => ‖cEtaU p‖ * (r / 2) ^ (p.1 + p.2)) := by
      funext p; by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; simp only [S, Set.mem_ofPred_eq] at hp
        dsimp only [cEtaU]; simp [hp]
    rw [HasS2Norm, hind, ← summable_subtype_iff_indicator, ← e.summable_iff]
    refine Summable.of_nonneg_of_le (fun k => by
        change 0 ≤ ‖cEtaU (k + 1, k)‖ * (r / 2) ^ (k + 1 + k); positivity) (fun k => ?_) (hsum_k.mul_left (r / 2))
    change ‖cEtaU (k + 1, k)‖ * (r / 2) ^ (k + 1 + k) ≤ r / 2 * (‖cJ (k, k)‖ * (r / 2) ^ (k + k))
    dsimp only [cEtaU]; simp only [↓reduceIte, norm_div]
    have hge1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
      rw [show ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast Nat.succ_pos k)]
      exact_mod_cast Nat.succ_pos k
    have hdiv : ‖cJ (k, k)‖ / ‖((k : ℂ) + 1)‖ ≤ ‖cJ (k, k)‖ := div_le_self (norm_nonneg _) hge1
    rw [show k + 1 + k = (k + k) + 1 by omega, pow_succ]
    calc ‖cJ (k, k)‖ / ‖((k : ℂ) + 1)‖ * ((r / 2) ^ (k + k) * (r / 2))
        ≤ ‖cJ (k, k)‖ * ((r / 2) ^ (k + k) * (r / 2)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = r / 2 * (‖cJ (k, k)‖ * (r / 2) ^ (k + k)) := by ring
  have hη_deriv : ∀ I ∈ ball (0 : ℂ) Rη, HasDerivAt η (J₀ I) I := by
    have hd_eq : s2DerivU cEtaU = cJ := by
      funext ⟨m, n⟩; dsimp only [s2DerivU, cEtaU]
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]; push_cast
        exact mul_div_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero m))
      · have hne1 : ¬ (m + 1 = n + 1) := by omega
        simp only [hne1, ↓reduceIte, mul_zero]; exact (hiJ (m, n) hmn).symm
    have heval_eta : ∀ u v : ℂ, s2Eval cEtaU u v = u * G (u * v) := by
      intro u v; unfold s2Eval G iSeries1D
      rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.1 = p.2 + 1}) (fun p hp => by
        by_contra hne; simp only [Set.mem_ofPred_eq] at hne
        exact hp (by dsimp only [cEtaU]; simp [hne]))]
      let e : ℕ ≃ {p : ℕ × ℕ | p.1 = p.2 + 1} :=
        { toFun := fun k => ⟨(k + 1, k), rfl⟩, invFun := fun x => x.1.2,
          left_inv := fun _ => rfl,
          right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext hab.symm rfl) }
      rw [← e.tsum_eq, ← tsum_mul_left]; congr 1; funext k
      simp only [e, Equiv.coe_fn_mk, cEtaU, cG, ↓reduceIte]
      rw [pow_succ, mul_pow]; ring
    intro I hI
    have hI_lt : ‖I‖ < Rη := mem_ball_zero_iff.mp hI
    set v₀ : ℂ := ((r / 4 : ℝ) : ℂ)
    have hv₀_ne : v₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hu₀_lt : ‖I / v₀‖ < r / 2 := by
      dsimp [v₀]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_lt_iff₀ (by positivity)]; nlinarith
    have hpt : (I / v₀, v₀) ∈ ball (0 : ℂ × ℂ) (r / 2) := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt hu₀_lt (by dsimp [v₀]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
    have hfd := s2Eval_hasFDerivAt (by positivity : 0 < r / 2) hcEtaU hpt
    have hp := (s2Eval_partials_spec (by positivity : 0 < r / 2) hcEtaU).1 (I / v₀, v₀) hpt
    have hline : HasDerivAt (fun u : ℂ => s2Eval cEtaU u v₀) (s2Eval (s2DerivU cEtaU) (I / v₀) v₀) (I / v₀) := by
      have hc := hfd.comp (I / v₀) ((hasDerivAt_id (I / v₀)).prodMk (hasDerivAt_const (I / v₀) v₀) |>.hasFDerivAt)
      have hval := hc.hasDerivAt
      rw [hfd.fderiv] at hp
      refine hval.congr_deriv ?_
      rw [← hp]; simp [ContinuousLinearMap.comp_apply]
    have hcomp2 := (hline.comp I ((hasDerivAt_id' I).div_const v₀)).const_mul v₀
    have hderiv_val : v₀ * (s2Eval (s2DerivU cEtaU) (I / v₀) v₀ * (1 / v₀)) = J₀ I := by
      rw [hd_eq, hJ₀_spec.2.1 hu₀_lt.le
        (by dsimp [v₀]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith),
        div_mul_cancel₀ _ hv₀_ne]
      field_simp [hv₀_ne]; rfl
    exact (hcomp2.congr_deriv hderiv_val).congr_of_eventuallyEq (Eventually.of_forall fun w => by
      dsimp only [Function.comp_apply, η]; rw [heval_eta, div_mul_cancel₀ _ hv₀_ne]; field_simp [hv₀_ne])
  have hG_sub : ∀ I ∈ ball (0 : ℂ) Rη, ‖G I - 1‖ ≤ 1 / 2 ∧ G I ≠ 0 := by
    intro I hI
    have hsub_le : ‖G I - 1‖ ≤ 1 / 2 := by
      by_cases hI0 : I = 0
      · subst hI0; simp [hG0]
      · have hfd_bd : ∀ z ∈ ball (0 : ℂ) Rη,
            ‖fderivWithin ℂ (fun w => η w - w) (ball 0 Rη) z‖ ≤ 1 / 2 := fun z hz => by
          have h1 : HasFDerivAt (fun w => η w - w) (ContinuousLinearMap.toSpanSingleton ℂ (J₀ z - 1)) z :=
            ((hη_deriv z hz).sub (hasDerivAt_id z)).hasFDerivAt
          rw [h1.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn z hz),
            ContinuousLinearMap.norm_toSpanSingleton]
          exact hJ₀_sub z hz
        have hmvt := (convex_ball (0 : ℂ) Rη).norm_image_sub_le_of_norm_fderivWithin_le
          (hη_diff.sub differentiableOn_id) hfd_bd (Metric.mem_ball_self hRη_pos) hI
        simp only [Pi.sub_apply, id_eq, hη0, sub_zero] at hmvt
        have hfac : η I - I = I * (G I - 1) := by dsimp [η]; ring
        rw [hfac, norm_mul] at hmvt
        have hI_pos : 0 < ‖I‖ := norm_pos_iff.mpr hI0
        nlinarith
    refine ⟨hsub_le, fun h0 => ?_⟩
    rw [h0, zero_sub, norm_neg, norm_one] at hsub_le; linarith
  exact ⟨hG_diff, hη_diff, hG0, hη0, hJ₀_0, hη_deriv, hJ₀_sub, hG_sub, hG_spec.2.2.2 hrG⟩

end SmallParameterStandardMap.ReturnGeom.R02
