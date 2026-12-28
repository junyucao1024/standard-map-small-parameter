module

public import SmallParameterStandardMap.Rigidity.R09.Step2b_RepeatedSetup
public import SmallParameterStandardMap.Rigidity.R09.Step2c3a1_MatrixAndRegular

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3a3): Initial Cone Membership at Inserted Orbit Joins

Proves `initial_cones_of_small_arcs`: under `HasSmallArcEndpoints S`, the initial unstable
direction `unitU A d (w M)` and terminal stable direction `unitS A d (orbitAt A d (w M) (M * S.n))`
lie inside the `[-1/2, 1/2]` unstable and stable cones of `(S.E₀, S.Y₀)`, uniformly in `M ≥ 1`.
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
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-- Pure linear-algebra cone lemma: if `v_s, y` are `1 / (32*(C_inv+1))`-close to `v₀`,
`w` is `1 / (32*(C_inv+1))`-close to `w₀`, and unit vectors `E₀, Y₀` are collinear with `w, y`,
then `|uCoord E₀ Y₀ v_s| ≤ (1/2) * |sCoord E₀ Y₀ v_s|`. -/
private lemma cone_of_c1_close {v₀ w₀ y w v_s E₀ Y₀ : ℝ × ℝ}
    (hdet : det2 v₀ w₀ ≠ 0)
    (hE1 : norm2 E₀ = 1) (hY1 : norm2 Y₀ = 1)
    (hE_col : det2 w E₀ = 0) (hY_col : det2 y Y₀ = 0)
    (hy_cl : norm2 (y - v₀) ≤ 1 / (32 * ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀| + 1)))
    (hw_cl : norm2 (w - w₀) ≤ 1 / (32 * ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀| + 1)))
    (hvs_cl : norm2 (v_s - v₀) ≤ 1 / (32 * ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀| + 1))) :
    |uCoord E₀ Y₀ v_s| ≤ (1 / 2 : ℝ) * |sCoord E₀ Y₀ v_s| := by
  set C_inv : ℝ := (norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀|
  have hdet_pos : 0 < |det2 v₀ w₀| := abs_pos.mpr hdet
  have hnum_ge1 : 1 ≤ norm2 v₀ + norm2 w₀ + 1 := by linarith [norm2_nonneg' v₀, norm2_nonneg' w₀]
  have hCinv_pos : 0 < C_inv := div_pos (by linarith only [hnum_ge1]) hdet_pos
  set ε : ℝ := 1 / (32 * (C_inv + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 32 := by
    dsimp only [ε]; rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]; linarith only [hCinv_pos]
  have hε_Cinv : C_inv * ε ≤ 1 / 32 := by
    dsimp only [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith only [hCinv_pos]
  have hdet_cs : ∀ a b : ℝ × ℝ, |det2 a b| ≤ norm2 a * norm2 b := fun a b => by
    have hsq : (det2 a b) ^ 2 ≤ normSq2 a * normSq2 b := by
      unfold det2 normSq2; nlinarith [sq_nonneg (a.1 * b.1 + a.2 * b.2)]
    rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul (by unfold normSq2; positivity)]
    exact Real.sqrt_le_sqrt hsq
  have hdet_wy_lo : (15 / 16 : ℝ) * |det2 v₀ w₀| ≤ |det2 w y| := by
    have hsp : det2 w y - det2 w₀ v₀ =
        det2 (w - w₀) v₀ + det2 w₀ (y - v₀) + det2 (w - w₀) (y - v₀) := by unfold det2; simp; ring
    have h1 : |det2 (w - w₀) v₀| ≤ ε * norm2 v₀ :=
      (hdet_cs _ _).trans (mul_le_mul_of_nonneg_right hw_cl (norm2_nonneg' _))
    have h2 : |det2 w₀ (y - v₀)| ≤ norm2 w₀ * ε :=
      (hdet_cs _ _).trans (mul_le_mul_of_nonneg_left hy_cl (norm2_nonneg' _))
    have h3 : |det2 (w - w₀) (y - v₀)| ≤ ε * ε :=
      (hdet_cs _ _).trans (mul_le_mul hw_cl hy_cl (norm2_nonneg' _) hε_pos.le)
    have hdiff : |det2 w y - det2 w₀ v₀| ≤ ε * (norm2 v₀ + norm2 w₀ + 1) := by
      rw [hsp]
      have hε1 : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left (hε_le.trans (by norm_num)) hε_pos.le
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h3).trans (by linarith only [h1, h2, hε1]))
    have hrel : ε * (norm2 v₀ + norm2 w₀ + 1) ≤ (1 / 32 : ℝ) * |det2 v₀ w₀| := by
      have heq : norm2 v₀ + norm2 w₀ + 1 = C_inv * |det2 v₀ w₀| := by
        dsimp only [C_inv]; field_simp [hdet_pos.ne']
      rw [heq]; calc ε * (C_inv * |det2 v₀ w₀|) = (C_inv * ε) * |det2 v₀ w₀| := by ring
        _ ≤ (1 / 32 : ℝ) * |det2 v₀ w₀| := mul_le_mul_of_nonneg_right hε_Cinv hdet_pos.le
    have hsw : |det2 w₀ v₀| = |det2 v₀ w₀| := by
      rw [show det2 w₀ v₀ = -det2 v₀ w₀ by unfold det2; ring, abs_neg]
    have htri : |det2 w₀ v₀| - |det2 w y - det2 w₀ v₀| ≤ |det2 w y| := by
      have := abs_add_le (det2 w y) (-(det2 w y - det2 w₀ v₀))
      rw [show det2 w y + -(det2 w y - det2 w₀ v₀) = det2 w₀ v₀ by ring, abs_neg] at this
      linarith only [this]
    rw [hsw] at htri; linarith only [htri, hdiff, hrel, hdet_pos]
  have hdet_wy_pos : 0 < |det2 w y| := by linarith only [hdet_wy_lo, hdet_pos]
  have hnw_pos : 0 < norm2 w := by
    by_contra hle; push Not at hle
    have h0 := (norm2_eq_zero_iff' _).mp (le_antisymm hle (norm2_nonneg' _))
    rw [h0] at hdet_wy_pos; simp [det2] at hdet_wy_pos
  have hny_pos : 0 < norm2 y := by
    by_contra hle; push Not at hle
    have h0 := (norm2_eq_zero_iff' _).mp (le_antisymm hle (norm2_nonneg' _))
    rw [h0] at hdet_wy_pos; simp [det2] at hdet_wy_pos
  have hw_eq : (norm2 w)⁻¹ • w = E₀ ∨ (norm2 w)⁻¹ • w = -E₀ :=
    eq_or_eq_neg_of_unit_det2_zero hE1
      (by rw [norm2_smul', abs_of_pos (inv_pos.mpr hnw_pos), inv_mul_cancel₀ hnw_pos.ne'])
      (by rw [show det2 E₀ ((norm2 w)⁻¹ • w) = -((norm2 w)⁻¹ * det2 w E₀) by unfold det2; simp; ring,
        hE_col, mul_zero, neg_zero])
  have hy_eq : (norm2 y)⁻¹ • y = Y₀ ∨ (norm2 y)⁻¹ • y = -Y₀ :=
    eq_or_eq_neg_of_unit_det2_zero hY1
      (by rw [norm2_smul', abs_of_pos (inv_pos.mpr hny_pos), inv_mul_cancel₀ hny_pos.ne'])
      (by rw [show det2 Y₀ ((norm2 y)⁻¹ • y) = -((norm2 y)⁻¹ * det2 y Y₀) by unfold det2; simp; ring,
        hY_col, mul_zero, neg_zero])
  have hdet_EY_abs : |det2 E₀ Y₀| = |det2 w y| / (norm2 w * norm2 y) := by
    have h1 : ∀ a b : ℝ × ℝ, det2 (-a) b = -det2 a b := fun a b => by unfold det2; simp; ring
    have h2 : ∀ a b : ℝ × ℝ, det2 a (-b) = -det2 a b := fun a b => by unfold det2; simp; ring
    have hscale : |det2 ((norm2 w)⁻¹ • w) ((norm2 y)⁻¹ • y)| = |det2 w y| / (norm2 w * norm2 y) := by
      rw [show det2 ((norm2 w)⁻¹ • w) ((norm2 y)⁻¹ • y) = (norm2 w * norm2 y)⁻¹ * det2 w y by
        unfold det2; simp; ring, abs_mul, abs_inv, abs_of_pos (mul_pos hnw_pos hny_pos), inv_mul_eq_div]
    rcases hw_eq with hw' | hw' <;> rcases hy_eq with hy' | hy'
    · rw [← hw', ← hy', hscale]
    · rw [← hw', show Y₀ = -((norm2 y)⁻¹ • y) by rw [hy', neg_neg], h2, abs_neg, hscale]
    · rw [show E₀ = -((norm2 w)⁻¹ • w) by rw [hw', neg_neg], ← hy', h1, abs_neg, hscale]
    · rw [show E₀ = -((norm2 w)⁻¹ • w) by rw [hw', neg_neg],
        show Y₀ = -((norm2 y)⁻¹ • y) by rw [hy', neg_neg], h1, h2, neg_neg, hscale]
  have hvs_y : norm2 (v_s - y) ≤ 2 * ε := by
    have hsp : v_s - y = (v_s - v₀) + -(y - v₀) := by abel
    rw [hsp]
    have hneg : norm2 (-(y - v₀)) = norm2 (y - v₀) := by
      have := norm2_smul' (-1 : ℝ) (y - v₀); simpa using this
    exact (norm2_add_le' _ _).trans (by rw [hneg]; linarith only [hvs_cl, hy_cl])
  have hratio : norm2 w / |det2 w y| * (2 * ε) ≤ 1 / 8 := by
    have hnw_le : norm2 w ≤ (33 / 32 : ℝ) * (norm2 v₀ + norm2 w₀ + 1) := by
      have hsp : w = w₀ + (w - w₀) := by abel
      have h1 : norm2 w ≤ norm2 w₀ + ε := by rw [hsp]; exact (norm2_add_le' _ _).trans (by linarith only [hw_cl])
      linarith only [h1, hε_le, norm2_nonneg' v₀, norm2_nonneg' w₀]
    have hdiv_le : norm2 w / |det2 w y| ≤ (2 : ℝ) * C_inv := by
      rw [div_le_iff₀ hdet_wy_pos]
      have hC_eq : C_inv * |det2 v₀ w₀| = norm2 v₀ + norm2 w₀ + 1 := by
        dsimp only [C_inv]; field_simp [hdet_pos.ne']
      calc norm2 w ≤ (33 / 32 : ℝ) * (norm2 v₀ + norm2 w₀ + 1) := hnw_le
        _ = (33 / 32 : ℝ) * (C_inv * |det2 v₀ w₀|) := by rw [hC_eq]
        _ ≤ 2 * C_inv * ((15 / 16 : ℝ) * |det2 v₀ w₀|) := by nlinarith only [hCinv_pos, hdet_pos]
        _ ≤ 2 * C_inv * |det2 w y| := mul_le_mul_of_nonneg_left hdet_wy_lo (by positivity)
    calc norm2 w / |det2 w y| * (2 * ε)
        ≤ (2 * C_inv) * (2 * ε) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = 4 * (C_inv * ε) := by ring
      _ ≤ 4 * (1 / 32 : ℝ) := mul_le_mul_of_nonneg_left hε_Cinv (by norm_num)
      _ = 1 / 8 := by ring
  have hdet_EY_pos : 0 < |det2 E₀ Y₀| := by rw [hdet_EY_abs]; positivity
  have hu_le : |uCoord E₀ Y₀ v_s| ≤ (1 / 8 : ℝ) * norm2 y := by
    have hnum : det2 v_s Y₀ = det2 (v_s - y) Y₀ := by
      have hsp : v_s = (v_s - y) + y := by abel
      conv_lhs => rw [hsp]
      have : det2 ((v_s - y) + y) Y₀ = det2 (v_s - y) Y₀ + det2 y Y₀ := by unfold det2; simp; ring
      rw [this, hY_col, add_zero]
    unfold uCoord; rw [abs_div, hnum, hdet_EY_abs]
    have h1 : |det2 (v_s - y) Y₀| ≤ 2 * ε := by
      calc |det2 (v_s - y) Y₀| ≤ norm2 (v_s - y) * norm2 Y₀ := hdet_cs _ _
        _ = norm2 (v_s - y) := by rw [hY1, mul_one]
        _ ≤ 2 * ε := hvs_y
    calc |det2 (v_s - y) Y₀| / (|det2 w y| / (norm2 w * norm2 y))
        ≤ (2 * ε) / (|det2 w y| / (norm2 w * norm2 y)) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (norm2 w / |det2 w y| * (2 * ε)) * norm2 y := by field_simp [hdet_wy_pos.ne', hnw_pos.ne', hny_pos.ne']
      _ ≤ (1 / 8 : ℝ) * norm2 y := mul_le_mul_of_nonneg_right hratio hny_pos.le
  have hs_ge : (7 / 8 : ℝ) * norm2 y ≤ |sCoord E₀ Y₀ v_s| := by
    have hsp : sCoord E₀ Y₀ v_s = sCoord E₀ Y₀ y + sCoord E₀ Y₀ (v_s - y) := by
      unfold sCoord; rw [← add_div]; congr 1; unfold det2; simp; ring
    have hsy_abs : |sCoord E₀ Y₀ y| = norm2 y := by
      have hy_smul : y = norm2 y • ((norm2 y)⁻¹ • y) := by
        rw [smul_smul, mul_inv_cancel₀ hny_pos.ne', one_smul]
      unfold sCoord
      rcases hy_eq with hy' | hy'
      · conv_lhs => rw [hy_smul, hy']
        rw [show det2 E₀ (norm2 y • Y₀) = norm2 y * det2 E₀ Y₀ by unfold det2; simp; ring,
          mul_div_cancel_right₀ _ (abs_pos.mp hdet_EY_pos), abs_of_pos hny_pos]
      · conv_lhs => rw [hy_smul, hy']
        rw [show det2 E₀ (norm2 y • (-Y₀)) = -(norm2 y) * det2 E₀ Y₀ by unfold det2; simp; ring,
          mul_div_cancel_right₀ _ (abs_pos.mp hdet_EY_pos), abs_neg, abs_of_pos hny_pos]
    have hs_err : |sCoord E₀ Y₀ (v_s - y)| ≤ (1 / 8 : ℝ) * norm2 y := by
      unfold sCoord; rw [abs_div, hdet_EY_abs]
      have h1 : |det2 E₀ (v_s - y)| ≤ 2 * ε := by
        calc |det2 E₀ (v_s - y)| ≤ norm2 E₀ * norm2 (v_s - y) := hdet_cs _ _
          _ = norm2 (v_s - y) := by rw [hE1, one_mul]
          _ ≤ 2 * ε := hvs_y
      calc |det2 E₀ (v_s - y)| / (|det2 w y| / (norm2 w * norm2 y))
          ≤ (2 * ε) / (|det2 w y| / (norm2 w * norm2 y)) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (norm2 w / |det2 w y| * (2 * ε)) * norm2 y := by field_simp [hdet_wy_pos.ne', hnw_pos.ne', hny_pos.ne']
        _ ≤ (1 / 8 : ℝ) * norm2 y := mul_le_mul_of_nonneg_right hratio hny_pos.le
    have htri : |sCoord E₀ Y₀ y| - |sCoord E₀ Y₀ (v_s - y)| ≤ |sCoord E₀ Y₀ v_s| := by
      rw [hsp]
      have := abs_add_le (sCoord E₀ Y₀ y + sCoord E₀ Y₀ (v_s - y)) (-(sCoord E₀ Y₀ (v_s - y)))
      rw [add_neg_cancel_right, abs_neg] at this; linarith only [this]
    rw [hsy_abs] at htri; linarith only [htri, hs_err]
  linarith only [hu_le, hs_ge, hny_pos]

private lemma deriv_from_c1 {γ : ℝ → ℝ × ℝ} {v₀ : ℝ × ℝ} {δ₀ ε u : ℝ}
    (hδ₀ : 0 < δ₀) (hu : u ∈ Icc (-δ₀) δ₀)
    (hc1 : ∀ s₁ ∈ Icc (-δ₀) δ₀, ∀ s₂ ∈ Icc (-δ₀) δ₀, norm2 ((γ s₂ - γ s₁) - (s₂ - s₁) • v₀) ≤ ε * |s₂ - s₁|)
    {v_d : ℝ × ℝ} (hd : HasDerivAt γ v_d u) : norm2 (v_d - v₀) ≤ ε := by
  have hdir : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ h : ℝ, 0 < h → h ≤ δ₀ → u + σ * h ∈ Icc (-δ₀) δ₀ := by
    by_cases hu0 : u ≤ 0
    · exact ⟨1, Or.inl rfl, fun h hh hle => ⟨by linarith only [hu.1, hh], by linarith only [hu0, hle]⟩⟩
    · exact ⟨-1, Or.inr rfl, fun h hh hle => ⟨by linarith only [hu0, hle], by linarith only [hu.2, hh]⟩⟩
  obtain ⟨σ, hσ, hmem⟩ := hdir
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hslope := hd.tendsto_slope_zero
  have hseq_tend : Tendsto (fun k : ℕ => σ * ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k => mul_ne_zero hσ_ne (inv_ne_zero (by positivity))⟩
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.mul hinv
  have hlim_v : Tendsto (fun k : ℕ => norm2 (((σ * ((k : ℝ) + 1)⁻¹)⁻¹ • (γ (u + σ * ((k : ℝ) + 1)⁻¹) - γ u)) - v₀))
      atTop (𝓝 (norm2 (v_d - v₀))) :=
    continuous_norm2.continuousAt.tendsto.comp ((hslope.comp hseq_tend).sub tendsto_const_nhds)
  refine le_of_tendsto hlim_v ?_
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ₀
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle_δ : ((k : ℝ) + 1)⁻¹ ≤ δ₀ := by
    have hk1 : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    calc ((k : ℝ) + 1)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hk1
      _ = 1 / ((K : ℝ) + 1) := (one_div _).symm
      _ ≤ δ₀ := hK.le
  have hstep := hc1 u hu (u + σ * ((k : ℝ) + 1)⁻¹) (hmem ((k : ℝ) + 1)⁻¹ (inv_pos.mpr hk_pos) hle_δ)
  set t := σ * ((k : ℝ) + 1)⁻¹
  have ht_ne : t ≠ 0 := mul_ne_zero hσ_ne (inv_ne_zero hk_pos.ne')
  rw [show (u + t) - u = t by ring] at hstep
  have hrew : t⁻¹ • (γ (u + t) - γ u) - v₀ = t⁻¹ • ((γ (u + t) - γ u) - t • v₀) := by
    rw [eq_comm, smul_sub, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
  rw [hrew, norm2_smul', abs_inv]
  calc |t|⁻¹ * norm2 ((γ (u + t) - γ u) - t • v₀)
      ≤ |t|⁻¹ * (ε * |t|) := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (abs_nonneg _))
    _ = ε := by field_simp [(abs_pos.mpr ht_ne).ne']

private lemma regular_orbit_deriv_bounded (D : RegularOrbitData) {t Cy : ℝ}
    (ht_abs : |t| ≤ 2) (hCy : ∀ k : ℕ, norm2 (D.Y_seq k) ≤ Cy) :
    ∃ C_b : ℝ, ∀ k : ℕ, norm2 (deriv (D.Γ k) t) ≤ C_b := by
  set N_a := D.radAnchor ⌈(4 : ℝ)⌉₊
  set C_b : ℝ := 2 * D.opConst + Cy + 1 + ∑ j ∈ Finset.range N_a, norm2 (deriv (D.Γ j) t)
  refine ⟨C_b, fun k => ?_⟩
  by_cases hk : k < N_a
  · have hs := Finset.single_le_sum (f := fun j : ℕ => norm2 (deriv (D.Γ j) t))
      (fun j _ => norm2_nonneg' _) (Finset.mem_range.mpr hk)
    have hCy_nn : 0 ≤ Cy := (norm2_nonneg' _).trans (hCy 0)
    dsimp only [C_b]; linarith [D.opConst_nonneg]
  · have hge : N_a ≤ k := not_lt.mp hk
    have hball : (t : ℂ) ∈ ball (0 : ℂ) (4 - 1 : ℝ) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [ht_abs]
    have h1 := D.norm_deriv_Γ_C_sub_Y_le (R := 4) (by norm_num) hge hball
    have h2 : norm2 (deriv (D.Γ k) t - D.Y_seq k) ≤ 2 * D.opConst := by
      have hd_eq : deriv (D.Γ k) t - D.Y_seq k = re2 (deriv (D.Γ_C k) (t : ℂ) - toC2 (D.Y_seq k)) := by
        rw [D.deriv_Γ_eq_re2]; ext <;> simp [re2, toC2]
      have hre_le : ∀ v : ℂ × ℂ, norm2 (re2 v) ≤ 2 * ‖v‖ := fun v => by
        have h1' : |v.1.re| ≤ ‖v‖ := (Complex.abs_re_le_norm v.1).trans (norm_fst_le v)
        have h2' : |v.2.re| ≤ ‖v‖ := (Complex.abs_re_le_norm v.2).trans (norm_snd_le v)
        unfold norm2 normSq2 re2; dsimp only
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖v‖)]
        have hs1 : v.1.re ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_abs v.1.re, abs_nonneg v.1.re, norm_nonneg v, h1']
        have hs2 : v.2.re ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_abs v.2.re, abs_nonneg v.2.re, norm_nonneg v, h2']
        exact Real.sqrt_le_sqrt (by nlinarith [hs1, hs2])
      rw [hd_eq]
      have hexp : Real.exp (-(194 / 100 : ℝ) * D.χ * (k : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [D.χ_pos, Nat.cast_nonneg (α := ℝ) k])
      calc norm2 (re2 (deriv (D.Γ_C k) (t : ℂ) - toC2 (D.Y_seq k)))
          ≤ 2 * ‖deriv (D.Γ_C k) (t : ℂ) - toC2 (D.Y_seq k)‖ := hre_le _
        _ ≤ 2 * (D.opConst * Real.exp (-(194 / 100 : ℝ) * D.χ * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 zero_le_two
        _ ≤ 2 * (D.opConst * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp D.opConst_nonneg) zero_le_two
        _ = 2 * D.opConst := by ring
    have hsp : deriv (D.Γ k) t = (deriv (D.Γ k) t - D.Y_seq k) + D.Y_seq k := by abel
    rw [hsp]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N_a, norm2 (deriv (D.Γ j) t) :=
      Finset.sum_nonneg fun j _ => norm2_nonneg' _
    exact (norm2_add_le' _ _).trans (by dsimp only [C_b]; linarith only [h2, hCy k, hsum_nn])

private lemma scheduleLiftDerivIter_eq_sineDerivProd_a3 (A : ℝ) (d : SineSchedule)
    (i₀ : ℕ) (x : ℝ × ℝ) (k : ℕ) :
    scheduleLiftDerivIter A d i₀ k x =
      sineDerivProd (fun n : ℤ => A * d.entry (i₀ + n).natAbs) x k := by
  have horb : ∀ j : ℕ, scheduleLiftIter A d i₀ j x =
      sineOrbit (fun n : ℤ => A * d.entry (i₀ + n).natAbs) x j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [scheduleLiftIter, sineOrbit, ih]; unfold scheduleLift sineStepR; dsimp only
  induction k with
  | zero => rfl
  | succ k ih => simp only [scheduleLiftDerivIter, sineDerivProd, ih, horb k]; unfold scheduleLiftDeriv sineDerivMat; dsimp only

/-- Along a short projective stable arc `borelProjGamma A d m z u` (`u ∈ [-δ, δ]` with
`4 * (|b| + 1) * δ ≤ 1` and `δ ≤ 1`), the curve has a derivative `v_d` which equals `normY` at
`u = 0` and is collinear with `unitS` at every regular point `q(u)`. -/
private lemma borelProjGamma_deriv_collinear_unitS {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {m : ℕ} {z : Fin d.period × RadianTorus} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h4b : 4 * (|borelProjB (decodeIdx m) A d (decodePiece m).1 z| + 1) * δ ≤ 1)
    (hz : z ∈ projPiece A d m) :
    HasDerivAt (borelProjGamma A d m z) (normY (decodeIdx m) A d z) 0 ∧
    ∀ {u : ℝ}, u ∈ Icc (-δ) δ →
      let q := (z.1, radianLiftProj (borelProjGamma A d m z u))
      q ∈ scheduleRegSet A d →
      ∃ v_d : ℝ × ℝ, HasDerivAt (borelProjGamma A d m z) v_d u ∧ det2 v_d (unitS A d q) = 0 := by
  set b := borelProjB (decodeIdx m) A d (decodePiece m).1 z
  have hz_reg : z ∈ scheduleRegSet A d := hz.1
  have hcoord := hz.2.2.1
  obtain ⟨_, hbr, hreg_z⟩ := normYE_spec_of_regSet hz_reg hcoord
  have hz_eq : (z.1, radianLiftProj (torusCanonLift z.2)) = z :=
    Prod.ext rfl (radianLiftProj_torusCanonLift _)
  have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (scheduleChiSel A d z) := by rwa [hz_eq]
  let D := mkRegularOrbitData hA one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
    rfl hreg_l hbr
  let C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1 :=
    mkCanonicalCurve hA (d₀ := 1) one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
      rfl hreg_l hbr
  have hb1_nn : 0 ≤ |b| + 1 := by linarith [abs_nonneg b]
  have hΓ_nbhd : ∀ u ∈ Icc (-δ) δ, borelProjGamma A d m z =ᶠ[𝓝 u] fun s => C.Γ 0 (projParamR b s) := fun u hu => by
    filter_upwards [Ioo_mem_nhds (show u - δ / 2 < u by linarith only [hδ])
      (show u < u + δ / 2 by linarith only [hδ])] with s hs
    refine borelProjGamma_eq_of_mem_projPiece hA hz C ?_
    have hs_abs : |s| ≤ 3 / 2 * δ :=
      abs_le.mpr ⟨by linarith only [hs.1, hu.1], by linarith only [hs.2, hu.2]⟩
    have habs : |b * s| ≤ 3 / 8 := by
      rw [abs_mul]
      calc |b| * |s| ≤ (|b| + 1) * (3 / 2 * δ) := mul_le_mul (by linarith) hs_abs (abs_nonneg _) hb1_nn
        _ = 3 / 8 * (4 * (|b| + 1) * δ) := by ring
        _ ≤ 3 / 8 * 1 := mul_le_mul_of_nonneg_left h4b (by norm_num)
        _ = 3 / 8 := mul_one _
    have hden : 5 / 8 ≤ 1 - b * s := by linarith only [(abs_le.mp habs).2]
    have ht : |projParamR b s| ≤ 3 := by
      dsimp only [projParamR]
      rw [abs_div, abs_of_pos (show 0 < 1 - b * s by linarith only [hden]),
        div_le_iff₀ (show 0 < 1 - b * s by linarith only [hden])]
      linarith only [hs_abs, hδ1, hden]
    exact ⟨by linarith only [(abs_le.mp ht).1], by linarith only [(abs_le.mp ht).2]⟩
  have hhd_at : ∀ u ∈ Icc (-δ) δ,
      HasDerivAt (borelProjGamma A d m z)
        (((1 - b * u) ^ 2)⁻¹ • deriv (C.Γ 0) (projParamR b u)) u := fun u hu => by
    have hden_u : 0 < 1 - b * u := by
      have habs : |b * u| ≤ 1 / 4 := by
        rw [abs_mul]
        calc |b| * |u| ≤ (|b| + 1) * δ := mul_le_mul (by linarith) (abs_le.mpr hu) (abs_nonneg _) hb1_nn
          _ ≤ 1 / 4 := by linarith only [h4b]
      linarith only [(abs_le.mp habs).2]
    have hp_hd : HasDerivAt (projParamR b) ((1 - b * u) ^ 2)⁻¹ u := by
      have hsub_hd : HasDerivAt (fun s : ℝ => 1 - b * s) (-b) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul b)
        simpa [Pi.sub_def] using h
      have h1 : HasDerivAt (fun s : ℝ => s / (1 - b * s))
          ((1 * (1 - b * u) - u * (-b)) / (1 - b * u) ^ 2) u :=
        (hasDerivAt_id u).div hsub_hd hden_u.ne'
      have heq : (1 * (1 - b * u) - u * (-b)) / (1 - b * u) ^ 2 = ((1 - b * u) ^ 2)⁻¹ := by
        field_simp [hden_u.ne']; ring
      rwa [heq] at h1
    have hC_hd : HasDerivAt (C.Γ 0) (deriv (C.Γ 0) (projParamR b u)) (projParamR b u) :=
      (C.analytic 0 (projParamR b u) (mem_univ _)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s => C.Γ 0 (projParamR b s))
        (((1 - b * u) ^ 2)⁻¹ • deriv (C.Γ 0) (projParamR b u)) u :=
      hC_hd.scomp u hp_hd
    exact hcomp.congr_of_eventuallyEq (hΓ_nbhd u hu)
  constructor
  · have h0 := hhd_at 0 ⟨by linarith only [hδ], hδ.le⟩
    simpa [projParamR, C.vel0] using h0
  · intro u hu q hq_reg
    set t := projParamR b u
    have hval_u : borelProjGamma A d m z u = D.Γ 0 t := (hΓ_nbhd u hu).self_of_nhds
    have ht_abs : |t| ≤ 2 := by
      have habs : |b * u| ≤ 1 / 4 := by
        rw [abs_mul]
        calc |b| * |u| ≤ (|b| + 1) * δ := mul_le_mul (by linarith) (abs_le.mpr hu) (abs_nonneg _) hb1_nn
          _ ≤ 1 / 4 := by linarith only [h4b]
      have hden : 1 / 2 ≤ 1 - b * u := by linarith only [(abs_le.mp habs).2]
      dsimp only [t, projParamR]
      rw [abs_div, abs_of_pos (show 0 < 1 - b * u by linarith only [hden]),
        div_le_iff₀ (show 0 < 1 - b * u by linarith only [hden])]
      linarith only [abs_le.mpr hu, hδ1, hden]
    obtain ⟨Cy, hCy⟩ := bounded_of_neg_lyap
      (fun k => norm2_nonneg' (matApp (cocycleStep A d z 0 k) (normY (decodeIdx m) A d z)))
      (show -scheduleChiSel A d z < 0 by linarith [hreg_z.1])
      (by simpa [cocycleStep, orbitAt_zero] using hreg_z.2.2.2.1)
    have htr_v : ∀ k : ℕ, matApp (cocycleStep A d (z.1, radianLiftProj (borelProjGamma A d m z u)) 0 k)
        (deriv (D.Γ 0) t) = deriv (D.Γ k) t := fun k => by
      rw [hval_u]
      have hc_eq : cocycleStep A d (z.1, radianLiftProj (D.Γ 0 t)) 0 k =
          scheduleLiftDerivIter A d z.1.val k (D.Γ 0 t) := by
        simp only [cocycleStep, Int.natCast_nonneg, ↓reduceIte, sub_zero, Int.toNat_natCast, orbitAt_zero]
        exact (scheduleLiftDerivIter_eq_cocycleProdGen A d z.1 k (D.Γ 0 t)).symm
      rw [hc_eq]
      have hfd := scheduleLiftIter_hasFDerivAt A d z.1.val k (D.Γ 0 t)
      have hΓ0_hd : HasDerivAt (D.Γ 0) (deriv (D.Γ 0) t) t :=
        (D.analytic_Γ 0 t (mem_univ _)).differentiableAt.hasDerivAt
      have hcomp := hfd.comp_hasDerivAt t hΓ0_hd
      have hfun : (fun s => scheduleLiftIter A d z.1.val k (D.Γ 0 s)) = D.Γ k := funext fun s => by
        clear hc_eq hfd hΓ0_hd hcomp
        induction k with
        | zero => rfl
        | succ k ih => simp only [scheduleLiftIter, ih]; push_cast; exact (C.transport k s).symm
      change HasDerivAt (fun s => scheduleLiftIter A d z.1.val k (D.Γ 0 s))
        (matApp (scheduleLiftDerivIter A d z.1.val k (D.Γ 0 t)) (deriv (D.Γ 0) t)) t at hcomp
      rw [hfun] at hcomp; exact hcomp.deriv.symm
    have hcol_raw : det2 (deriv (D.Γ 0) t) (unitS A d (z.1, radianLiftProj (borelProjGamma A d m z u))) = 0 := by
      have hCy_D : ∀ k : ℕ, norm2 (D.Y_seq k) ≤ Cy := fun k => by
        have hY_eq : D.Y_seq k = matApp (cocycleStep A d z 0 k) (normY (decodeIdx m) A d z) := by
          have h1' := scheduleLiftDerivIter_eq_cocycleProdGen A d z.1 k (torusCanonLift z.2)
          rw [radianLiftProj_torusCanonLift] at h1'
          simp only [cocycleStep, Int.natCast_nonneg, ↓reduceIte, sub_zero, Int.toNat_natCast, orbitAt_zero, ← h1']
          exact congrArg (fun M => matApp M (normY (decodeIdx m) A d z))
            (scheduleLiftDerivIter_eq_sineDerivProd_a3 A d z.1.val (torusCanonLift z.2) k).symm
        rw [hY_eq]; exact hCy k
      obtain ⟨C_b, hCb⟩ := regular_orbit_deriv_bounded D ht_abs hCy_D
      exact collinear_unitS_of_fwd_bounded hq_reg (C := C_b) fun k => by rw [htr_v k]; exact hCb k
    refine ⟨((1 - b * u) ^ 2)⁻¹ • deriv (D.Γ 0) t, hhd_at u hu, ?_⟩
    rw [show det2 (((1 - b * u) ^ 2)⁻¹ • deriv (D.Γ 0) t) _ =
      ((1 - b * u) ^ 2)⁻¹ * det2 (deriv (D.Γ 0) t) _ by unfold det2; simp; ring, hcol_raw, mul_zero]

/-- Under `HasSmallArcEndpoints S`, the initial unstable direction `unitU (w_0)` and terminal
stable direction `unitS (w_{M*n})` lie in the `[-1/2, 1/2]` cones of `(S.E₀, S.Y₀)`. -/
theorem initial_cones_of_small_arcs {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N)
    (hsmall : HasSmallArcEndpoints S)
    (hw_reg : ∀ M : ℕ, 1 ≤ M → (S.P.i₀, radianLiftProj (S.w_lift M)) ∈ scheduleRegSet A d) :
    ∀ M : ℕ, 1 ≤ M →
      let w := (S.P.i₀, radianLiftProj (S.w_lift M))
      |sCoord S.E₀ S.Y₀ (unitU A d w)| ≤ (1 / 2 : ℝ) * |uCoord S.E₀ S.Y₀ (unitU A d w)| ∧
      |uCoord S.E₀ S.Y₀ (unitS A d (orbitAt A d w (M * S.n)))| ≤
        (1 / 2 : ℝ) * |sCoord S.E₀ S.Y₀ (unitS A d (orbitAt A d w (M * S.n)))| := by
  obtain ⟨⟨δ_f, hδf_pos, hδf_le1, hbf_sm, hSf⟩, ⟨δ_p, hδp_pos, hδp_le1, hbp_sm, hUp⟩⟩ := hsmall
  obtain ⟨hd_f0, hcol_f⟩ := borelProjGamma_deriv_collinear_unitS hA hδf_pos hδf_le1 hbf_sm (S.P.hsub S.hz_P).1
  obtain ⟨hd_p0, hcol_p⟩ := borelProjGamma_deriv_collinear_unitS hA hδp_pos hδp_le1 hbp_sm (S.P.hsub S.hz_P).2
  have hy_cl : norm2 (normY (decodeIdx S.P.m) A d S.z - S.P.v₀) ≤
      1 / (32 * ((norm2 S.P.v₀ + norm2 S.P.w₀ + 1) / |det2 S.P.v₀ S.P.w₀| + 1)) :=
    deriv_from_c1 S.P.hδ₀_pos ⟨by linarith [S.P.hδ₀_pos], S.P.hδ₀_pos.le⟩ (S.P.hS_c1 S.z S.hz_P) hd_f0
  have hw_cl : norm2 (unstableVelOf A d S.P.m' S.z - S.P.w₀) ≤
      1 / (32 * ((norm2 S.P.v₀ + norm2 S.P.w₀ + 1) / |det2 S.P.v₀ S.P.w₀| + 1)) :=
    deriv_from_c1 S.P.hδ₀_pos ⟨by linarith [S.P.hδ₀_pos], S.P.hδ₀_pos.le⟩ (S.P.hU_c1 S.z S.hz_P)
      ((hd_p0.snd).prodMk (hd_p0.fst))
  -- Lower bound helper: any vector close to `v₀` or `w₀` is nonzero
  have hne_of_close : ∀ {a b x : ℝ × ℝ}, det2 a b ≠ 0 →
      norm2 (x - a) ≤ 1 / (32 * ((norm2 a + norm2 b + 1) / |det2 a b| + 1)) → x ≠ 0 := by
    intro a b x hdet hcl h0
    rw [h0, zero_sub, show norm2 (-a) = norm2 a by have := norm2_smul' (-1 : ℝ) a; simpa using this] at hcl
    set C_inv := (norm2 a + norm2 b + 1) / |det2 a b|
    have hdet_pos : 0 < |det2 a b| := abs_pos.mpr hdet
    have hC_pos : 0 < C_inv := div_pos (by linarith [norm2_nonneg' a, norm2_nonneg' b]) hdet_pos
    have hcs : |det2 a b| ≤ norm2 a * norm2 b := by
      have hsq : (det2 a b) ^ 2 ≤ normSq2 a * normSq2 b := by
        unfold det2 normSq2; nlinarith [sq_nonneg (a.1 * b.1 + a.2 * b.2)]
      rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul (by unfold normSq2; positivity)]
      exact Real.sqrt_le_sqrt hsq
    have ha_lo : C_inv⁻¹ ≤ norm2 a := by
      dsimp only [C_inv]; rw [inv_div, div_le_iff₀ (by linarith [norm2_nonneg' a, norm2_nonneg' b])]
      nlinarith [hcs, norm2_nonneg' a, norm2_nonneg' b]
    have hlt : 1 / (32 * (C_inv + 1)) < C_inv⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by positivity) hC_pos]; linarith only [hC_pos]
    linarith only [hcl, ha_lo, hlt]
  intro M hM
  set w := (S.P.i₀, radianLiftProj (S.w_lift M))
  have hw0_reg : w ∈ scheduleRegSet A d := hw_reg M hM
  have hwMn_reg : orbitAt A d w (M * S.n) ∈ scheduleRegSet A d := scheduleRegSet_orbitAt hw0_reg (M * S.n)
  constructor
  · obtain ⟨t₀, ht₀_p, ht₀_r, hw_U⟩ := hUp M hM
    have hrev_w : scheduleRev d w =
        ((scheduleRev d S.z).1, radianLiftProj (borelProjGamma A d S.P.m' (scheduleRev d S.z) t₀)) := by
      refine Prod.ext (by simp [w, scheduleRev, S.P.hsh S.z S.hz_P]) ?_
      ext <;> simp [w, hw_U, scheduleRev, borelProjUnstable, revLift, radianLiftProj]
    have hq_reg : ((scheduleRev d S.z).1, radianLiftProj (borelProjGamma A d S.P.m' (scheduleRev d S.z) t₀)) ∈
        scheduleRegSet A d := by rw [← hrev_w]; exact (mem_scheduleRegSet_scheduleRev_iff A d w).mpr hw0_reg
    obtain ⟨v_d, hd_p, hcol_vd⟩ := hcol_p ht₀_p hq_reg
    rw [← hrev_w] at hcol_vd
    have hvu_cl : norm2 (revLift v_d - S.P.w₀) ≤
        1 / (32 * ((norm2 S.P.v₀ + norm2 S.P.w₀ + 1) / |det2 S.P.v₀ S.P.w₀| + 1)) :=
      deriv_from_c1 S.P.hδ₀_pos ⟨by linarith [ht₀_r.1, returnSubRadius_le S.P],
        by linarith [ht₀_r.2, returnSubRadius_le S.P]⟩ (S.P.hU_c1 S.z S.hz_P) ((hd_p.snd).prodMk (hd_p.fst))
    have hs_ne : unitS A d (scheduleRev d w) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec ((mem_scheduleRegSet_scheduleRev_iff A d w).mpr hw0_reg)).2.1
      rw [h0] at this; simp [norm2, normSq2] at this
    have hdet_vr := det2_eq_zero_of_collinear_nz hs_ne hcol_vd (unitS_scheduleRev_collinear hw0_reg)
    have hcol_vu : det2 (revLift v_d) (unitU A d w) = 0 := by
      have h := congrArg Neg.neg (det2_revLift v_d (revLift (unitU A d w)))
      rw [hdet_vr, neg_neg, show revLift (revLift (unitU A d w)) = unitU A d w by ext <;> simp [revLift]] at h
      linarith only [h]
    have hdet_sw : det2 S.P.w₀ S.P.v₀ ≠ 0 := by
      rw [show det2 S.P.w₀ S.P.v₀ = -det2 S.P.v₀ S.P.w₀ by unfold det2; ring]; exact neg_ne_zero.mpr S.P.hdet
    have hC_eq : (norm2 S.P.w₀ + norm2 S.P.v₀ + 1) / |det2 S.P.w₀ S.P.v₀| =
        (norm2 S.P.v₀ + norm2 S.P.w₀ + 1) / |det2 S.P.v₀ S.P.w₀| := by
      rw [show det2 S.P.w₀ S.P.v₀ = -det2 S.P.v₀ S.P.w₀ by unfold det2; ring, abs_neg, add_comm (norm2 S.P.w₀)]
    have hcone_vu : |sCoord S.E₀ S.Y₀ (revLift v_d)| ≤ (1 / 2 : ℝ) * |uCoord S.E₀ S.Y₀ (revLift v_d)| := by
      have h := cone_of_c1_close hdet_sw S.hTup0.2.1 S.hTup0.1 S.hY_col S.hE_col
        (by rw [hC_eq]; exact hw_cl) (by rw [hC_eq]; exact hy_cl) (by rw [hC_eq]; exact hvu_cl)
      have hu_sw : |uCoord S.Y₀ S.E₀ (revLift v_d)| = |sCoord S.E₀ S.Y₀ (revLift v_d)| := by
        unfold uCoord sCoord
        rw [show det2 (revLift v_d) S.E₀ = -det2 S.E₀ (revLift v_d) by unfold det2; ring,
          show det2 S.Y₀ S.E₀ = -det2 S.E₀ S.Y₀ by unfold det2; ring, neg_div_neg_eq]
      have hs_sw : |sCoord S.Y₀ S.E₀ (revLift v_d)| = |uCoord S.E₀ S.Y₀ (revLift v_d)| := by
        unfold uCoord sCoord
        rw [show det2 S.Y₀ (revLift v_d) = -det2 (revLift v_d) S.Y₀ by unfold det2; ring,
          show det2 S.Y₀ S.E₀ = -det2 S.E₀ S.Y₀ by unfold det2; ring, neg_div_neg_eq]
      rwa [hu_sw, hs_sw] at h
    have hvu_ne : revLift v_d ≠ 0 := hne_of_close hdet_sw (by rw [hC_eq]; exact hvu_cl)
    have hu_ne : unitU A d w ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hw0_reg).1; rw [h0] at this; simp [norm2, normSq2] at this
    obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hu_ne hcol_vu
    have hc_ne : c ≠ 0 := fun h0 => hvu_ne (by rw [hc, h0, zero_smul])
    rw [hc, sCoord_smul, uCoord_smul, abs_mul, abs_mul] at hcone_vu
    exact le_of_mul_le_mul_left (by linarith only [hcone_vu]) (abs_pos.mpr hc_ne)
  · obtain ⟨s_M, hsM_f, hsM_r, hw_S⟩ := hSf M hM
    have hwMn_eq : orbitAt A d w (M * S.n) = (S.z.1, radianLiftProj (borelProjGamma A d S.P.m S.z s_M)) := by
      rw [show (M * S.n : ℤ) = ((M * S.n : ℕ) : ℤ) by push_cast; rfl, orbitAt_nat, hw_S, S.P.hsh S.z S.hz_P]
    have hq_reg : (S.z.1, radianLiftProj (borelProjGamma A d S.P.m S.z s_M)) ∈ scheduleRegSet A d := by
      rw [← hwMn_eq]; exact hwMn_reg
    obtain ⟨v_d, hd_f, hcol_vs⟩ := hcol_f hsM_f hq_reg
    rw [← hwMn_eq] at hcol_vs
    have hvs_cl : norm2 (v_d - S.P.v₀) ≤
        1 / (32 * ((norm2 S.P.v₀ + norm2 S.P.w₀ + 1) / |det2 S.P.v₀ S.P.w₀| + 1)) :=
      deriv_from_c1 S.P.hδ₀_pos ⟨by linarith [hsM_r.1, returnSubRadius_le S.P],
        by linarith [hsM_r.2, returnSubRadius_le S.P]⟩ (S.P.hS_c1 S.z S.hz_P) hd_f
    have hcone_vs := cone_of_c1_close S.P.hdet S.hTup0.1 S.hTup0.2.1 S.hE_col S.hY_col hy_cl hw_cl hvs_cl
    have hvs_ne : v_d ≠ 0 := hne_of_close S.P.hdet hvs_cl
    have hs_ne : unitS A d (orbitAt A d w (M * S.n)) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hwMn_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
    obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hs_ne hcol_vs
    have hc_ne : c ≠ 0 := fun h0 => hvs_ne (by rw [hc, h0, zero_smul])
    rw [hc, uCoord_smul, sCoord_smul, abs_mul, abs_mul] at hcone_vs
    exact le_of_mul_le_mul_left (by linarith only [hcone_vs]) (abs_pos.mpr hc_ne)

end SmallParameterStandardMap.Rigidity.R09
