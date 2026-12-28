module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4a1_GreedyChain
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4a2_TargetDecayBracket

@[expose] public section

/-!
# `R18` Step 7b1b4b1: Holomorphic Montel Compactness & Arm Target Curve (`R07` L111–128)

1. `holo_scalar_family_subseq_tendsto` & `holo_pair_family_subseq_tendsto`: Montel compactness for
   countable families of uniformly bounded holomorphic functions on `ball 0 (2 * R)` via Cauchy
   Taylor coefficients in the compact metrizable product `Π (r, k), closedBall 0 (M / R^k)`,
   yielding uniform convergence of both `f` and `deriv f` on `closedBall 0 (R / 2)` together with
   real-on-`ℝ` derivative compatibility.
2. `holo_arm_seg_unique`: complex identity-theorem uniqueness for holomorphic displaced segments
   starting at `t • ctx.X₀_c ctx.p` and satisfying `F.sectionLiftStep` on `inSeg ctx.p r`.
3. `arm_holo_target_curve`: packages the large-date holomorphic curve `Z_seg : ℤ → ℂ → ℂ × ℂ`
   on `ball 0 (2 * R_hol)` at `r` from `LargeBlockPropData` + one `HasScaleTransferDisks` step,
   with decay, bracket, real-orbit match, and exact chain-rule velocity identity
   `deriv (Z_seg r) t₀ = cMatApp (cMatOfReal (transferMat orb' p r)) (ctx.X₀_c p)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Power-Series Differentiation & Holomorphic Montel Compactness -/

private lemma geom_nat_mul_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * q ^ k) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := q) (by rwa [Real.norm_of_nonneg hq0])
  have h0 := summable_geometric_of_lt_one hq0 hq1
  refine (h1.add h0).congr fun k => ?_
  push_cast; ring

private lemma geom_nat_sq_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * q ^ k) := by
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (k := 2) (r := q) (by rwa [Real.norm_of_nonneg hq0])
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := q) (by rwa [Real.norm_of_nonneg hq0])
  have h0 := summable_geometric_of_lt_one hq0 hq1
  refine (((h2.add (h1.mul_left 3)).add (h0.mul_left 2))).congr fun k => ?_
  push_cast; ring

/-- Elementary Taylor remainder bound for `u ↦ u ^ (k + 2)` on `closedBall 0 ρ`. -/
private lemma pow_sub_linear_le {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {t w : ℂ}
    (ht : ‖t‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖w ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * (w - t)‖ ≤
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ρ ^ k * ‖w - t‖ ^ 2 := by
  have h1 : ∀ m : ℕ, ‖w ^ (m + 1) - t ^ (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ m * ‖w - t‖ := fun m => by
    have hgeom : w ^ (m + 1) - t ^ (m + 1) = (w - t) * ∑ j ∈ Finset.range (m + 1), w ^ j * t ^ (m - j) := by
      rw [mul_comm]; exact (geom_sum₂_mul w t (m + 1)).symm
    rw [hgeom, norm_mul, mul_comm ‖w - t‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖∑ j ∈ Finset.range (m + 1), w ^ j * t ^ (m - j)‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖w ^ j * t ^ (m - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ρ ^ m := Finset.sum_le_sum fun j hj => by
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖w‖ ^ j * ‖t‖ ^ (m - j)
              ≤ ρ ^ j * ρ ^ (m - j) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw j) (pow_le_pow_left₀ (norm_nonneg _) ht (m - j))
                  (pow_nonneg (norm_nonneg _) _) (pow_nonneg hρ _)
            _ = ρ ^ (j + (m - j)) := (pow_add ρ j (m - j)).symm
            _ = ρ ^ m := by rw [Nat.add_sub_of_le hj_le]
      _ = ((m + 1 : ℕ) : ℝ) * ρ ^ m := by simp
  let f : ℂ → ℂ := fun u => u ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * u
  have hf_diff : ∀ u : ℂ, HasDerivAt f (((k + 2 : ℕ) : ℂ) * (u ^ (k + 1) - t ^ (k + 1))) u := fun u => by
    have hp := hasDerivAt_pow (k + 2) u
    have hl := (hasDerivAt_id u).const_mul (((k + 2 : ℕ) : ℂ) * t ^ (k + 1))
    have hsub' := hp.sub hl
    have heq_f : (fun x => x ^ (k + 2)) - (fun y => ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * id y) = f := by
      funext x; rfl
    rw [heq_f] at hsub'
    convert hsub' using 1; rw [show k + 2 - 1 = k + 1 by omega]; ring
  have hsub : f w - f t = w ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * (w - t) := by
    dsimp only [f]; ring
  rw [← hsub]
  let S : Set ℂ := closedBall t ‖w - t‖ ∩ closedBall 0 ρ
  have hS_conv : Convex ℝ S := (convex_closedBall t ‖w - t‖).inter (convex_closedBall 0 ρ)
  have htS : t ∈ S := ⟨mem_closedBall_self (norm_nonneg _), by simpa [mem_closedBall, dist_zero_right] using ht⟩
  have hwS : w ∈ S := ⟨by simp [mem_closedBall, dist_eq_norm], by simpa [mem_closedBall, dist_zero_right] using hw⟩
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (f := f)
    (C := ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ρ ^ k * ‖w - t‖)
    (fun u _ => (hf_diff u).differentiableAt)
    (fun u hu => by
      rw [(hf_diff u).deriv, norm_mul, Complex.norm_natCast]
      have huρ : ‖u‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hu.2
      have hut : ‖u - t‖ ≤ ‖w - t‖ := by simpa [mem_closedBall, dist_eq_norm] using hu.1
      -- Geometric sum bound for `u^(k+1) - t^(k+1)`
      have hgeom : u ^ (k + 1) - t ^ (k + 1) = (u - t) * ∑ j ∈ Finset.range (k + 1), u ^ j * t ^ (k - j) := by
        rw [mul_comm]; exact (geom_sum₂_mul u t (k + 1)).symm
      have hu_le : ‖u ^ (k + 1) - t ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * ρ ^ k * ‖w - t‖ := by
        rw [hgeom, norm_mul, mul_comm ‖u - t‖]
        refine (mul_le_mul ?_ hut (norm_nonneg _) (by positivity))
        calc ‖∑ j ∈ Finset.range (k + 1), u ^ j * t ^ (k - j)‖
            ≤ ∑ j ∈ Finset.range (k + 1), ‖u ^ j * t ^ (k - j)‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range (k + 1), ρ ^ k := Finset.sum_le_sum fun j hj => by
              have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [norm_mul, norm_pow, norm_pow]
              calc ‖u‖ ^ j * ‖t‖ ^ (k - j)
                  ≤ ρ ^ j * ρ ^ (k - j) :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) huρ j) (pow_le_pow_left₀ (norm_nonneg _) ht (k - j))
                      (pow_nonneg (norm_nonneg _) _) (pow_nonneg hρ _)
                _ = ρ ^ k := by rw [← pow_add, Nat.add_sub_of_le hj_le]
          _ = ((k + 1 : ℕ) : ℝ) * ρ ^ k := by simp
      calc ((k + 2 : ℕ) : ℝ) * ‖u ^ (k + 1) - t ^ (k + 1)‖
          ≤ ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ρ ^ k * ‖w - t‖) :=
            mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg _)
        _ = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ρ ^ k * ‖w - t‖ := by ring)
    hS_conv htS hwS
  calc ‖f w - f t‖
      ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ρ ^ k * ‖w - t‖ * ‖w - t‖ := hbound
    _ = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ρ ^ k * ‖w - t‖ ^ 2 := by ring

/-- Power series with Cauchy-bounded coefficients `‖c k‖ ≤ M / R^k` is holomorphic on `ball 0 R`
with exact termwise derivative `∑' k, (k + 1) * c (k + 1) * t ^ k`. -/
lemma hasDerivAt_cauchy_tsum {c : ℕ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ M / R ^ k) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun z : ℂ => ∑' k : ℕ, c k * z ^ k)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * t ^ k) t := by
  have ht_lt : ‖t‖ < R := by simpa [mem_ball, dist_zero_right] using ht
  set ρ : ℝ := (‖t‖ + R) / 2
  have ht_lt_ρ : ‖t‖ < ρ := by dsimp only [ρ]; linarith
  have hρ_lt_R : ρ < R := by dsimp only [ρ]; linarith
  have hρ_nn : 0 ≤ ρ := le_trans (norm_nonneg _) ht_lt_ρ.le
  set q : ℝ := ρ / R
  have hq0 : 0 ≤ q := div_nonneg hρ_nn hR.le
  have hq1 : q < 1 := (div_lt_one hR).mpr hρ_lt_R
  have hsum_val : ∀ z : ℂ, ‖z‖ ≤ ρ → Summable (fun k : ℕ => c k * z ^ k) := fun z hz => by
    refine Summable.of_norm_bounded (g := fun k => M * q ^ k)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left M) fun k => ?_
    rw [norm_mul, norm_pow]
    calc ‖c k‖ * ‖z‖ ^ k ≤ (M / R ^ k) * ρ ^ k :=
          mul_le_mul (hc k) (pow_le_pow_left₀ (norm_nonneg _) hz k) (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = M * q ^ k := by
          have : ∀ a b : ℝ, (M / b ^ k) * a ^ k = M * (a / b) ^ k := fun a b => by rw [div_pow]; ring
          exact this ρ R
  have hsum_der : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * c (k + 1) * t ^ k) := by
    refine Summable.of_norm_bounded (g := fun k => (M / R) * (((k + 1 : ℕ) : ℝ) * q ^ k))
      ((geom_nat_mul_summable hq0 hq1).mul_left (M / R)) fun k => ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc ((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ * ‖t‖ ^ k
        ≤ ((k + 1 : ℕ) : ℝ) * (M / R ^ (k + 1)) * ρ ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc (k + 1)) (Nat.cast_nonneg _))
            (pow_le_pow_left₀ (norm_nonneg _) ht_lt_ρ.le k) (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (M / R) * (((k + 1 : ℕ) : ℝ) * q ^ k) := by
          have : ∀ a : ℝ, ((k + 1 : ℕ) : ℝ) * (M / R ^ (k + 1)) * a ^ k =
              (M / R) * (((k + 1 : ℕ) : ℝ) * (a / R) ^ k) := fun a => by rw [pow_succ, div_pow]; field_simp [hR.ne']
          exact this ρ
  have hsum_rem : Summable (fun k : ℕ => (M / R ^ 2) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * q ^ k)) :=
    (geom_nat_sq_summable hq0 hq1).mul_left (M / R ^ 2)
  set C_rem : ℝ := ∑' k : ℕ, (M / R ^ 2) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * q ^ k)
  have hrem_bound : ∀ w : ℂ, ‖w‖ ≤ ρ →
      ‖(∑' k : ℕ, c k * w ^ k) - (∑' k : ℕ, c k * t ^ k) -
        (w - t) * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * t ^ k)‖ ≤ C_rem * ‖w - t‖ ^ 2 := fun w hw => by
    have hsw := hsum_val w hw
    have hst := hsum_val t ht_lt_ρ.le
    have hsd := hsum_der.mul_left (w - t)
    have hdiff_eq : (∑' k : ℕ, c k * w ^ k) - (∑' k : ℕ, c k * t ^ k) -
        (w - t) * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * t ^ k) =
        ∑' k : ℕ, c (k + 2) * (w ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * (w - t)) := by
      have hw2 := hsw.sum_add_tsum_nat_add 2
      have ht2 := hst.sum_add_tsum_nat_add 2
      have hd1 := hsd.sum_add_tsum_nat_add 1
      rw [← hw2, ← ht2, ← tsum_mul_left, ← hd1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
        Nat.cast_one, one_mul]
      have hsw2 := (summable_nat_add_iff 2).mpr hsw
      have hst2 := (summable_nat_add_iff 2).mpr hst
      have hsd1 := (summable_nat_add_iff 1).mpr hsd
      have hcomb : (∑' k : ℕ, c (k + 2) * w ^ (k + 2)) - (∑' k : ℕ, c (k + 2) * t ^ (k + 2)) -
          (∑' k : ℕ, (w - t) * (((k + 1 + 1 : ℕ) : ℂ) * c (k + 1 + 1) * t ^ (k + 1))) =
          ∑' k : ℕ, c (k + 2) * (w ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * (w - t)) := by
        rw [← hsw2.tsum_sub hst2, ← (hsw2.sub hst2).tsum_sub hsd1]
        congr 1; funext k; ring
      rw [← hcomb]; ring
    rw [hdiff_eq]
    have hterm : ∀ k : ℕ,
        ‖c (k + 2) * (w ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * (w - t))‖ ≤
          ((M / R ^ 2) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * q ^ k)) * ‖w - t‖ ^ 2 := fun k => by
      rw [norm_mul]
      calc ‖c (k + 2)‖ * ‖w ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * (w - t)‖
          ≤ (M / R ^ (k + 2)) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ρ ^ k * ‖w - t‖ ^ 2) :=
            mul_le_mul (hc (k + 2)) (pow_sub_linear_le hρ_nn k ht_lt_ρ.le hw) (norm_nonneg _) (by positivity)
        _ = ((M / R ^ 2) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * q ^ k)) * ‖w - t‖ ^ 2 := by
            have : ∀ a : ℝ, (M / R ^ (k + 2)) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * a ^ k * ‖w - t‖ ^ 2) =
                ((M / R ^ 2) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (a / R) ^ k)) * ‖w - t‖ ^ 2 := fun a => by
              rw [pow_add, div_pow]; field_simp [hR.ne']
            exact this ρ
    have hsn := (hsum_rem.mul_right (‖w - t‖ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    calc ‖∑' k : ℕ, c (k + 2) * (w ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * (w - t))‖
        ≤ ∑' k : ℕ, ‖c (k + 2) * (w ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * t ^ (k + 1) * (w - t))‖ :=
          norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℕ, ((M / R ^ 2) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * q ^ k)) * ‖w - t‖ ^ 2 :=
          hsn.tsum_le_tsum hterm (hsum_rem.mul_right _)
      _ = C_rem * ‖w - t‖ ^ 2 := tsum_mul_right
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ_pos : 0 < min (ρ - ‖t‖) (ε / (C_rem + 1)) := lt_min (by linarith) (div_pos hε (by
    have hCnn : 0 ≤ C_rem := tsum_nonneg fun k => by positivity
    linarith))
  filter_upwards [Metric.ball_mem_nhds t hδ_pos] with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hw_le_ρ : ‖w‖ ≤ ρ := by
    calc ‖w‖ = ‖(w - t) + t‖ := by abel_nf
      _ ≤ ‖w - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ (ρ - ‖t‖) + ‖t‖ := add_le_add (hw.le.trans (min_le_left _ _)) le_rfl
      _ = ρ := by ring
  have hCnn : 0 ≤ C_rem := tsum_nonneg fun k => by positivity
  have hw_le_ε : C_rem * ‖w - t‖ ≤ ε := by
    have h1 : ‖w - t‖ ≤ ε / (C_rem + 1) := hw.le.trans (min_le_right _ _)
    calc C_rem * ‖w - t‖ ≤ (C_rem + 1) * (ε / (C_rem + 1)) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  simpa only [smul_eq_mul, mul_comm (w - t)] using (hrem_bound w hw_le_ρ).trans
    (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hw_le_ε (norm_nonneg _))

/-- Montel compactness for a countable family of holomorphic functions `f r n : ℂ → ℂ` on
`ball 0 (2 * R)` uniformly bounded by `M` on `closedBall 0 R` for `n ≥ N_r`: extracts a strictly
increasing subsequence `φ` along which `f r (φ n) → g r` and `deriv (f r (φ n)) → deriv (g r)`
uniformly on `closedBall 0 (R / 2)` for every `r : ι`. -/
theorem holo_scalar_family_subseq_tendsto {ι : Type*} [Countable ι]
    {f : ι → ℕ → ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (N_of : ι → ℕ)
    (hdiff : ∀ r : ι, ∀ n ≥ N_of r, DifferentiableOn ℂ (f r n) (ball 0 (2 * R)))
    (hbdd : ∀ r : ι, ∀ n ≥ N_of r, ∀ w ∈ closedBall (0 : ℂ) R, ‖f r n w‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ι → ℂ → ℂ),
      StrictMono φ ∧
      (∀ r : ι, DifferentiableOn ℂ (g r) (ball 0 R)) ∧
      (∀ r : ι, TendstoUniformlyOn (fun n => f r (φ n)) (g r) atTop (closedBall 0 (R / 2))) ∧
      (∀ r : ι, TendstoUniformlyOn (fun n => deriv (f r (φ n))) (deriv (g r)) atTop (closedBall 0 (R / 2))) := by
  let a (r : ι) (n k : ℕ) : ℂ :=
    if N_of r ≤ n then (k.factorial : ℂ)⁻¹ * iteratedDeriv k (f r n) 0 else 0
  have ha_le : ∀ (r : ι) (n k : ℕ), ‖a r n k‖ ≤ M / R ^ k := fun r n k => by
    dsimp only [a]; split_ifs with hn
    · have hk := SmallParameterStandardMap.KAM.norm_iteratedDeriv_le_of_closedBall
        ((hdiff r n hn).mono (closedBall_subset_ball (by linarith))) hR Subset.rfl (hbdd r n hn) k
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfp : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (f r n) 0‖
          ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * M / R ^ k) :=
            mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hfp.le)
        _ = M / R ^ k := by field_simp [hfp.ne']
    · rw [norm_zero]; positivity
  let K : Set (ι × ℕ → ℂ) := Set.pi Set.univ fun p : ι × ℕ => closedBall (0 : ℂ) (M / R ^ p.2)
  have hK_comp : IsCompact K := isCompact_univ_pi fun p => isCompact_closedBall 0 (M / R ^ p.2)
  have hmem : ∀ n : ℕ, (fun p : ι × ℕ => a p.1 n p.2) ∈ K := fun n p _ => by
    simpa [mem_closedBall, dist_zero_right] using ha_le p.1 n p.2
  obtain ⟨c_all, hc_mem, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hmem
  let c (r : ι) (k : ℕ) : ℂ := c_all (r, k)
  have hc_le : ∀ (r : ι) (k : ℕ), ‖c r k‖ ≤ M / R ^ k := fun r k => by
    simpa [mem_closedBall, dist_zero_right] using hc_mem (r, k) (mem_univ _)
  have hc_lim : ∀ (r : ι) (k : ℕ), Tendsto (fun n => a r (φ n) k) atTop (𝓝 (c r k)) := fun r k =>
    (continuous_apply (r, k)).continuousAt.tendsto.comp hφ_lim
  let g (r : ι) (t : ℂ) : ℂ := ∑' k : ℕ, c r k * t ^ k
  have hg_hasDeriv : ∀ (r : ι), ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (g r) (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c r (k + 1) * t ^ k) t :=
    fun r t ht => hasDerivAt_cauchy_tsum hR hM (hc_le r) ht
  refine ⟨φ, g, hφ_mono, fun r t ht => (hg_hasDeriv r t ht).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · -- Uniform convergence of `f r (φ n) → g r` on `closedBall 0 (R / 2)`
    intro r
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hex_K : ∃ K : ℕ, (4 * M) * ((2 : ℝ)⁻¹) ^ K < ε / 2 := by
      have ht0 : Tendsto (fun K : ℕ => (4 * M) * ((2 : ℝ)⁻¹) ^ K) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num)).const_mul (4 * M)
      have ht := ht0.eventually (Iio_mem_nhds (half_pos hε))
      exact (Filter.eventually_atTop.mp ht).imp fun K hK => hK K le_rfl
    obtain ⟨K, hK⟩ := hex_K
    have hfin_ev : ∀ᶠ n in atTop, N_of r ≤ φ n ∧
        ∀ k ∈ Finset.range K, ‖a r (φ n) k - c r k‖ * (R / 2) ^ k < ε / (2 * (K + 1 : ℕ)) := by
      have hN : ∀ᶠ n in atTop, N_of r ≤ φ n := hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop (N_of r))
      have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K,
          ‖a r (φ n) k - c r k‖ * (R / 2) ^ k < ε / (2 * (K + 1 : ℕ)) := by
        rw [Filter.eventually_all_finset]
        intro k _
        have hpos : 0 < (R / 2) ^ k := pow_pos (half_pos hR) k
        have hlim := ((tendsto_iff_norm_sub_tendsto_zero.mp (hc_lim r k)).mul_const ((R / 2) ^ k))
        rw [zero_mul] at hlim
        exact hlim.eventually (Iio_mem_nhds (div_pos hε (by positivity)))
      exact hN.and hfin
    refine hfin_ev.mono fun n ⟨hnN, hfin⟩ t ht => ?_
    rw [dist_comm, dist_eq_norm]
    have ht_le : ‖t‖ ≤ R / 2 := by simpa [mem_closedBall, dist_zero_right] using ht
    have ht_ball : t ∈ ball (0 : ℂ) (2 * R) := by rw [mem_ball, dist_zero_right]; linarith
    have hsf : HasSum (fun k : ℕ => a r (φ n) k * t ^ k) (f r (φ n) t) := by
      have H := Complex.hasSum_taylorSeries_on_ball (hdiff r (φ n) hnN) ht_ball
      convert H using 1; ext k; simp only [a, hnN, ↓reduceIte, sub_zero, smul_eq_mul]; ring
    have hsg : Summable (fun k : ℕ => c r k * t ^ k) :=
      Summable.of_norm_bounded (g := fun k => M * ((2 : ℝ)⁻¹) ^ k)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M) fun k => by
          rw [norm_mul, norm_pow]
          calc ‖c r k‖ * ‖t‖ ^ k ≤ (M / R ^ k) * (R / 2) ^ k :=
                mul_le_mul (hc_le r k) (pow_le_pow_left₀ (norm_nonneg _) ht_le k) (pow_nonneg (norm_nonneg _) _) (by positivity)
            _ = M * ((2 : ℝ)⁻¹) ^ k := by rw [div_pow, inv_pow]; field_simp [hR.ne']
    have hsub_sum : f r (φ n) t - g r t = ∑' k : ℕ, (a r (φ n) k - c r k) * t ^ k := by
      dsimp only [g]; rw [← hsf.tsum_eq, ← hsf.summable.tsum_sub hsg]; congr 1; funext k; ring
    have hsub_s : Summable (fun k : ℕ => (a r (φ n) k - c r k) * t ^ k) :=
      (hsf.summable.sub hsg).congr fun k => by ring
    rw [hsub_sum, ← hsub_s.sum_add_tsum_nat_add K]
    have hhead : ‖∑ k ∈ Finset.range K, (a r (φ n) k - c r k) * t ^ k‖ < ε / 2 := by
      calc ‖∑ k ∈ Finset.range K, (a r (φ n) k - c r k) * t ^ k‖
          ≤ ∑ k ∈ Finset.range K, ‖(a r (φ n) k - c r k) * t ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K, ‖a r (φ n) k - c r k‖ * (R / 2) ^ k := Finset.sum_le_sum fun k _ => by
            rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht_le k) (norm_nonneg _)
        _ ≤ ∑ _k ∈ Finset.range K, (ε / (2 * (K + 1 : ℕ))) := Finset.sum_le_sum fun k hk => (hfin k hk).le
        _ = (K : ℝ) * (ε / (2 * (K + 1 : ℕ))) := by simp
        _ < ε / 2 := by
            have hK1 : (0 : ℝ) < (K + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos K)
            have hlt : (K : ℝ) < (K + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self K
            have : (K : ℝ) * (ε / (2 * (K + 1 : ℕ))) = ((K : ℝ) / (K + 1 : ℕ)) * (ε / 2) := by ring
            rw [this]; exact (mul_lt_of_lt_one_left (half_pos hε) ((div_lt_one hK1).mpr hlt))
    have htail_term : ∀ m : ℕ, ‖(a r (φ n) (m + K) - c r (m + K)) * t ^ (m + K)‖ ≤
        (2 * M * ((2 : ℝ)⁻¹) ^ K) * ((2 : ℝ)⁻¹) ^ m := fun m => by
      rw [norm_mul, norm_pow]
      have hdiff_le : ‖a r (φ n) (m + K) - c r (m + K)‖ ≤ 2 * M / R ^ (m + K) := by
        calc ‖a r (φ n) (m + K) - c r (m + K)‖ ≤ ‖a r (φ n) (m + K)‖ + ‖c r (m + K)‖ := norm_sub_le _ _
          _ ≤ M / R ^ (m + K) + M / R ^ (m + K) := add_le_add (ha_le r (φ n) _) (hc_le r _)
          _ = 2 * M / R ^ (m + K) := by ring
      calc ‖a r (φ n) (m + K) - c r (m + K)‖ * ‖t‖ ^ (m + K)
          ≤ (2 * M / R ^ (m + K)) * (R / 2) ^ (m + K) :=
            mul_le_mul hdiff_le (pow_le_pow_left₀ (norm_nonneg _) ht_le _) (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = (2 * M * ((2 : ℝ)⁻¹) ^ K) * ((2 : ℝ)⁻¹) ^ m := by
            rw [pow_add, div_pow, inv_pow, inv_pow, ← pow_add]; field_simp [hR.ne']; ring
    have htail_sum : HasSum (fun m : ℕ => (2 * M * ((2 : ℝ)⁻¹) ^ K) * ((2 : ℝ)⁻¹) ^ m)
        (4 * M * ((2 : ℝ)⁻¹) ^ K) := by
      have hg0 : HasSum (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) 2 := by
        convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) using 1; norm_num
      convert hg0.mul_left (2 * M * ((2 : ℝ)⁻¹) ^ K) using 1; ring
    have hsn := htail_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_term
    have htail : ‖∑' m : ℕ, (a r (φ n) (m + K) - c r (m + K)) * t ^ (m + K)‖ ≤ 4 * M * ((2 : ℝ)⁻¹) ^ K :=
      (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum htail_term htail_sum.summable).trans_eq htail_sum.tsum_eq)
    exact (norm_add_le _ _).trans_lt (by linarith)
  · -- Uniform convergence of `deriv (f r (φ n)) → deriv (g r)` on `closedBall 0 (R / 2)`
    intro r
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hsum_maj : Summable (fun k : ℕ => (2 * M / R) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k)) :=
      (geom_nat_mul_summable (by norm_num) (by norm_num)).mul_left (2 * M / R)
    have hex_K : ∃ K : ℕ, ∑' m : ℕ, (2 * M / R) * (((m + K + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (m + K)) < ε / 2 := by
      have hts := hsum_maj.hasSum.tendsto_sum_nat
      have hsub : Tendsto (fun K : ℕ =>
          (∑' k : ℕ, (2 * M / R) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k)) -
            ∑ k ∈ Finset.range K, (2 * M / R) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k)) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' k : ℕ, (2 * M / R) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k))).sub hts
      have hsub_eq : Tendsto (fun K : ℕ =>
          ∑' m : ℕ, (2 * M / R) * (((m + K + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (m + K))) atTop (𝓝 0) :=
        hsub.congr fun K => by
          have := hsum_maj.sum_add_tsum_nat_add K
          linarith
      have ht := hsub_eq.eventually (Iio_mem_nhds (half_pos hε))
      exact (Filter.eventually_atTop.mp ht).imp fun K hK => hK K le_rfl
    obtain ⟨K, hK⟩ := hex_K
    have hfin_ev : ∀ᶠ n in atTop, N_of r ≤ φ n ∧
        ∀ k ∈ Finset.range K,
          ((k + 1 : ℕ) : ℝ) * ‖a r (φ n) (k + 1) - c r (k + 1)‖ * (R / 2) ^ k < ε / (2 * (K + 1 : ℕ)) := by
      have hN : ∀ᶠ n in atTop, N_of r ≤ φ n := hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop (N_of r))
      have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K,
          ((k + 1 : ℕ) : ℝ) * ‖a r (φ n) (k + 1) - c r (k + 1)‖ * (R / 2) ^ k < ε / (2 * (K + 1 : ℕ)) := by
        rw [Filter.eventually_all_finset]
        intro k _
        have hlim := ((tendsto_iff_norm_sub_tendsto_zero.mp (hc_lim r (k + 1))).const_mul ((k + 1 : ℕ) : ℝ)).mul_const ((R / 2) ^ k)
        simp only [mul_zero, zero_mul] at hlim
        exact hlim.eventually (Iio_mem_nhds (div_pos hε (by positivity)))
      exact hN.and hfin
    refine hfin_ev.mono fun n ⟨hnN, hfin⟩ t ht => ?_
    rw [dist_comm, dist_eq_norm]
    have ht_le : ‖t‖ ≤ R / 2 := by simpa [mem_closedBall, dist_zero_right] using ht
    have ht_ball : t ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
    have hdf_eq : deriv (f r (φ n)) t = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * a r (φ n) (k + 1) * t ^ k := by
      have hfn_eq : ∀ z ∈ ball (0 : ℂ) R, f r (φ n) z = ∑' k : ℕ, a r (φ n) k * z ^ k := fun z hz => by
        have hz2 : z ∈ ball (0 : ℂ) (2 * R) := ball_subset_ball (by linarith) hz
        have H := Complex.hasSum_taylorSeries_on_ball (hdiff r (φ n) hnN) hz2
        rw [← H.tsum_eq]; congr 1; funext k; simp only [a, hnN, ↓reduceIte, sub_zero, smul_eq_mul]; ring
      have hd1 := hasDerivAt_cauchy_tsum hR hM (ha_le r (φ n)) ht_ball
      have hev : f r (φ n) =ᶠ[𝓝 t] (fun z => ∑' k : ℕ, a r (φ n) k * z ^ k) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds ht_ball) hfn_eq
      exact (hd1.congr_of_eventuallyEq hev).deriv
    have hdg_eq : deriv (g r) t = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c r (k + 1) * t ^ k :=
      (hg_hasDeriv r t ht_ball).deriv
    have hsd_f : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * a r (φ n) (k + 1) * t ^ k) :=
      Summable.of_norm_bounded (g := fun k => (M / R) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k))
        ((geom_nat_mul_summable (by norm_num) (by norm_num)).mul_left (M / R)) fun k => by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          calc ((k + 1 : ℕ) : ℝ) * ‖a r (φ n) (k + 1)‖ * ‖t‖ ^ k
              ≤ ((k + 1 : ℕ) : ℝ) * (M / R ^ (k + 1)) * (R / 2) ^ k :=
                mul_le_mul (mul_le_mul_of_nonneg_left (ha_le r (φ n) (k + 1)) (Nat.cast_nonneg _))
                  (pow_le_pow_left₀ (norm_nonneg _) ht_le k) (pow_nonneg (norm_nonneg _) _) (by positivity)
            _ = (M / R) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k) := by rw [pow_succ, div_pow, inv_pow]; field_simp [hR.ne']
    have hsd_g : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * c r (k + 1) * t ^ k) :=
      Summable.of_norm_bounded (g := fun k => (M / R) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k))
        ((geom_nat_mul_summable (by norm_num) (by norm_num)).mul_left (M / R)) fun k => by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          calc ((k + 1 : ℕ) : ℝ) * ‖c r (k + 1)‖ * ‖t‖ ^ k
              ≤ ((k + 1 : ℕ) : ℝ) * (M / R ^ (k + 1)) * (R / 2) ^ k :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hc_le r (k + 1)) (Nat.cast_nonneg _))
                  (pow_le_pow_left₀ (norm_nonneg _) ht_le k) (pow_nonneg (norm_nonneg _) _) (by positivity)
            _ = (M / R) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k) := by rw [pow_succ, div_pow, inv_pow]; field_simp [hR.ne']
    have hsub_eq : deriv (f r (φ n)) t - deriv (g r) t =
        ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (a r (φ n) (k + 1) - c r (k + 1)) * t ^ k := by
      rw [hdf_eq, hdg_eq, ← hsd_f.tsum_sub hsd_g]; congr 1; funext k; ring
    have hsub_s : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * (a r (φ n) (k + 1) - c r (k + 1)) * t ^ k) :=
      (hsd_f.sub hsd_g).congr fun k => by ring
    rw [hsub_eq, ← hsub_s.sum_add_tsum_nat_add K]
    have hhead : ‖∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℂ) * (a r (φ n) (k + 1) - c r (k + 1)) * t ^ k‖ < ε / 2 := by
      calc ‖∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℂ) * (a r (φ n) (k + 1) - c r (k + 1)) * t ^ k‖
          ≤ ∑ k ∈ Finset.range K, ‖((k + 1 : ℕ) : ℂ) * (a r (φ n) (k + 1) - c r (k + 1)) * t ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * ‖a r (φ n) (k + 1) - c r (k + 1)‖ * (R / 2) ^ k :=
            Finset.sum_le_sum fun k _ => by
              rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht_le k) (by positivity)
        _ ≤ ∑ _k ∈ Finset.range K, (ε / (2 * (K + 1 : ℕ))) := Finset.sum_le_sum fun k hk => (hfin k hk).le
        _ = (K : ℝ) * (ε / (2 * (K + 1 : ℕ))) := by simp
        _ < ε / 2 := by
            have hK1 : (0 : ℝ) < (K + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos K)
            have hlt : (K : ℝ) < (K + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self K
            have : (K : ℝ) * (ε / (2 * (K + 1 : ℕ))) = ((K : ℝ) / (K + 1 : ℕ)) * (ε / 2) := by ring
            rw [this]; exact (mul_lt_of_lt_one_left (half_pos hε) ((div_lt_one hK1).mpr hlt))
    have htail_term : ∀ m : ℕ, ‖((m + K + 1 : ℕ) : ℂ) * (a r (φ n) (m + K + 1) - c r (m + K + 1)) * t ^ (m + K)‖ ≤
        (2 * M / R) * (((m + K + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (m + K)) := fun m => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hdiff_le : ‖a r (φ n) (m + K + 1) - c r (m + K + 1)‖ ≤ 2 * M / R ^ (m + K + 1) := by
        calc ‖a r (φ n) (m + K + 1) - c r (m + K + 1)‖
            ≤ ‖a r (φ n) (m + K + 1)‖ + ‖c r (m + K + 1)‖ := norm_sub_le _ _
          _ ≤ M / R ^ (m + K + 1) + M / R ^ (m + K + 1) := add_le_add (ha_le r (φ n) _) (hc_le r _)
          _ = 2 * M / R ^ (m + K + 1) := by ring
      calc ((m + K + 1 : ℕ) : ℝ) * ‖a r (φ n) (m + K + 1) - c r (m + K + 1)‖ * ‖t‖ ^ (m + K)
          ≤ ((m + K + 1 : ℕ) : ℝ) * (2 * M / R ^ (m + K + 1)) * (R / 2) ^ (m + K) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _))
              (pow_le_pow_left₀ (norm_nonneg _) ht_le _) (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = (2 * M / R) * (((m + K + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (m + K)) := by
            rw [pow_succ, div_pow, inv_pow]; field_simp [hR.ne']
    have hsum_tail := (summable_nat_add_iff K).mpr hsum_maj
    have hsn := hsum_tail.of_nonneg_of_le (fun _ => norm_nonneg _) htail_term
    have htail : ‖∑' m : ℕ, ((m + K + 1 : ℕ) : ℂ) * (a r (φ n) (m + K + 1) - c r (m + K + 1)) * t ^ (m + K)‖ ≤
        ∑' m : ℕ, (2 * M / R) * (((m + K + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (m + K)) :=
      (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum htail_term hsum_tail)
    exact (norm_add_le _ _).trans_lt (by linarith)

/-- Real-line derivative compatibility for a holomorphic map `g : ℂ → ℂ × ℂ` on `ball 0 R`:
`deriv (fun t : ℝ => ((g t).1.re, (g t).2.re)) τ = ((deriv g τ).1.re, (deriv g τ).2.re)`. -/
lemma real_deriv_eq_re_complex_deriv {g : ℂ → ℂ × ℂ} {R : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 R)) {τ : ℝ} (hτ : |τ| < R) :
    deriv (fun t : ℝ => ((g (t : ℂ)).1.re, (g (t : ℂ)).2.re)) τ =
      ((deriv g (τ : ℂ)).1.re, (deriv g (τ : ℂ)).2.re) := by
  have hτ_ball : (τ : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hτ
  have hg_at : HasDerivAt g (deriv g (τ : ℂ)) (τ : ℂ) :=
    (hg.differentiableAt (isOpen_ball.mem_nhds hτ_ball)).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).1.re) (deriv g (τ : ℂ)).1.re τ := by
    have hc : HasDerivAt (fun t : ℝ => (g (t : ℂ)).1) (deriv g (τ : ℂ)).1 τ :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (τ : ℂ) hg_at).comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hc
  have h2 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).2.re) (deriv g (τ : ℂ)).2.re τ := by
    have hc : HasDerivAt (fun t : ℝ => (g (t : ℂ)).2) (deriv g (τ : ℂ)).2 τ :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (τ : ℂ) hg_at).comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hc
  exact (h1.prodMk h2).deriv

/-- Pair version (`ℂ → ℂ × ℂ`) of `holo_scalar_family_subseq_tendsto`. -/
theorem holo_pair_family_subseq_tendsto {ι : Type*} [Countable ι]
    {f : ι → ℕ → ℂ → ℂ × ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (N_of : ι → ℕ)
    (hdiff : ∀ r : ι, ∀ n ≥ N_of r, DifferentiableOn ℂ (f r n) (ball 0 (2 * R)))
    (hbdd : ∀ r : ι, ∀ n ≥ N_of r, ∀ w ∈ closedBall (0 : ℂ) R, cNorm (f r n w) ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ι → ℂ → ℂ × ℂ),
      StrictMono φ ∧
      (∀ r : ι, DifferentiableOn ℂ (g r) (ball 0 R)) ∧
      (∀ r : ι, TendstoUniformlyOn (fun n => f r (φ n)) (g r) atTop (closedBall 0 (R / 2))) ∧
      (∀ r : ι, TendstoUniformlyOn (fun n => deriv (f r (φ n))) (deriv (g r)) atTop (closedBall 0 (R / 2))) := by
  let fs : ι × Bool → ℕ → ℂ → ℂ := fun p n t => if p.2 then (f p.1 n t).1 else (f p.1 n t).2
  have hdiff_s : ∀ p : ι × Bool, ∀ n ≥ N_of p.1, DifferentiableOn ℂ (fs p n) (ball 0 (2 * R)) := fun p n hn => by
    rcases p with ⟨r, b⟩; cases b
    · change DifferentiableOn ℂ (Prod.snd ∘ f r n) (ball 0 (2 * R))
      exact differentiable_snd.comp_differentiableOn (hdiff r n hn)
    · change DifferentiableOn ℂ (Prod.fst ∘ f r n) (ball 0 (2 * R))
      exact differentiable_fst.comp_differentiableOn (hdiff r n hn)
  have hbdd_s : ∀ p : ι × Bool, ∀ n ≥ N_of p.1, ∀ w ∈ closedBall (0 : ℂ) R, ‖fs p n w‖ ≤ M := fun p n hn w hw => by
    rcases p with ⟨r, b⟩
    have hnorm := (norm_le_cNorm (f r n w)).trans (hbdd r n hn w hw)
    rw [Prod.norm_def, max_le_iff] at hnorm
    cases b
    · simpa [fs] using hnorm.2
    · simpa [fs] using hnorm.1
  obtain ⟨φ, gs, hφ, hgs_diff, hgs_u, hgs_du⟩ :=
    holo_scalar_family_subseq_tendsto hR hM (fun p : ι × Bool => N_of p.1) hdiff_s hbdd_s
  let g (r : ι) (t : ℂ) : ℂ × ℂ := (gs (r, true) t, gs (r, false) t)
  refine ⟨φ, g, hφ, fun r => (hgs_diff (r, true)).prodMk (hgs_diff (r, false)), fun r => ?_, fun r => ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := (Metric.tendstoUniformlyOn_iff.mp (hgs_u (r, true))) ε hε
    have h2 := (Metric.tendstoUniformlyOn_iff.mp (hgs_u (r, false))) ε hε
    exact (h1.and h2).mono fun n ⟨hn1, hn2⟩ t ht => by
      rw [Prod.dist_eq]; exact max_lt (hn1 t ht) (hn2 t ht)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := (Metric.tendstoUniformlyOn_iff.mp (hgs_du (r, true))) ε hε
    have h2 := (Metric.tendstoUniformlyOn_iff.mp (hgs_du (r, false))) ε hε
    have hN : ∀ᶠ n in atTop, N_of r ≤ φ n := hφ.tendsto_atTop.eventually (eventually_ge_atTop (N_of r))
    exact (hN.and (h1.and h2)).mono fun n ⟨hnN, hn1, hn2⟩ t ht => by
      have ht_R : t ∈ ball (0 : ℂ) R := by
        rw [mem_closedBall, dist_zero_right] at ht; rw [mem_ball, dist_zero_right]; linarith
      have ht_2R : t ∈ ball (0 : ℂ) (2 * R) := ball_subset_ball (by linarith) ht_R
      have hdf_eq : deriv (f r (φ n)) t = (deriv (fs (r, true) (φ n)) t, deriv (fs (r, false) (φ n)) t) :=
        (((hdiff_s (r, true) (φ n) hnN).differentiableAt (isOpen_ball.mem_nhds ht_2R)).hasDerivAt.prodMk
          ((hdiff_s (r, false) (φ n) hnN).differentiableAt (isOpen_ball.mem_nhds ht_2R)).hasDerivAt).deriv
      have hdg_eq : deriv (g r) t = (deriv (gs (r, true)) t, deriv (gs (r, false)) t) :=
        (((hgs_diff (r, true)).differentiableAt (isOpen_ball.mem_nhds ht_R)).hasDerivAt.prodMk
          ((hgs_diff (r, false)).differentiableAt (isOpen_ball.mem_nhds ht_R)).hasDerivAt).deriv
      rw [hdf_eq, hdg_eq, Prod.dist_eq]
      exact max_lt (hn1 t ht) (hn2 t ht)

/-! ## 2. Identity-Theorem Uniqueness for Holomorphic Displaced Segments -/

/-- Two holomorphic displaced segments on `ball 0 R` (`0 < R`) vanishing at `0`, agreeing at
`s₀ ∈ [a, b]`, and both satisfying the centered `F.sectionLiftStep` equation on `[a, b]` coincide
identically on `[a, b] × ball 0 R`. -/
lemma holo_arm_seg_unique {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {orb : ℤ → Torus} {a b_end s₀ : ℤ} (h₁ : a ≤ s₀) (h₂ : s₀ ≤ b_end)
    (horb : ∀ i : ℤ, orb i ∈ F.goodCarrier k_s ∧ orb (i + 1) = (F.sec k_s).returnMap (orb i))
    {R : ℝ} (hR : 0 < R) {Z₁ Z₂ : ℤ → ℂ → ℂ × ℂ}
    (hZ₁_0 : ∀ i : ℤ, a ≤ i → i ≤ b_end → Z₁ i 0 = (0, 0))
    (hZ₂_0 : ∀ i : ℤ, a ≤ i → i ≤ b_end → Z₂ i 0 = (0, 0))
    (hZ₁_diff : ∀ i : ℤ, a ≤ i → i ≤ b_end → DifferentiableOn ℂ (Z₁ i) (ball 0 R))
    (hZ₂_diff : ∀ i : ℤ, a ≤ i → i ≤ b_end → DifferentiableOn ℂ (Z₂ i) (ball 0 R))
    (hZ₁_step : ∀ i : ℤ, a ≤ i → i < b_end → ∀ t ∈ ball (0 : ℂ) R,
      let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z₁ i t).1, w₀ + (Z₁ i t).2)
      Z₁ (i + 1) t = (shifted.1 - base.1, shifted.2 - base.2))
    (hZ₂_step : ∀ i : ℤ, a ≤ i → i < b_end → ∀ t ∈ ball (0 : ℂ) R,
      let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z₂ i t).1, w₀ + (Z₂ i t).2)
      Z₂ (i + 1) t = (shifted.1 - base.1, shifted.2 - base.2))
    (hs₀ : ∀ t ∈ ball (0 : ℂ) R, Z₁ s₀ t = Z₂ s₀ t) :
    ∀ i : ℤ, a ≤ i → i ≤ b_end → ∀ t ∈ ball (0 : ℂ) R, Z₁ i t = Z₂ i t := by
  have hfwd : ∀ k : ℕ, s₀ + (k : ℤ) ≤ b_end → ∀ t ∈ ball (0 : ℂ) R, Z₁ (s₀ + (k : ℤ)) t = Z₂ (s₀ + (k : ℤ)) t := by
    intro k
    induction k with
    | zero => intro _ t ht; simpa using hs₀ t ht
    | succ m ih =>
      intro hm t ht
      have hprev := ih (by omega) t ht
      rw [show s₀ + ((m + 1 : ℕ) : ℤ) = (s₀ + (m : ℤ)) + 1 by push_cast; ring,
        hZ₁_step (s₀ + (m : ℤ)) (by omega) (by omega) t ht,
        hZ₂_step (s₀ + (m : ℤ)) (by omega) (by omega) t ht, hprev]
  have hbwd : ∀ k : ℕ, a ≤ s₀ - (k : ℤ) → ∀ t ∈ ball (0 : ℂ) R, Z₁ (s₀ - (k : ℤ)) t = Z₂ (s₀ - (k : ℤ)) t := by
    intro k
    induction k with
    | zero => intro _ t ht; simpa using hs₀ t ht
    | succ m ih =>
      intro hm
      let i : ℤ := s₀ - ((m + 1 : ℕ) : ℤ)
      have hi_add : i + 1 = s₀ - (m : ℤ) := by dsimp only [i]; push_cast; ring
      have hnext : ∀ t ∈ ball (0 : ℂ) R, Z₁ (i + 1) t = Z₂ (i + 1) t := by rw [hi_add]; exact ih (by omega)
      have hg := SD.germ_spec (horb i).1
      have hB2 : 2 ≤ (F.sec k_s).stepBound (orb i) := hg.1
      set r2 : ℝ := (2 * ((F.sec k_s).stepBound (orb i)) ^ 2)⁻¹
      have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R := by simp [mem_ball, hR]
      have hcont1 : ContinuousAt (Z₁ i) 0 := (hZ₁_diff i (by omega) (by omega)).continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)
      have hcont2 : ContinuousAt (Z₂ i) 0 := (hZ₂_diff i (by omega) (by omega)).continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)
      have hev1 : ∀ᶠ t in 𝓝 (0 : ℂ), Z₁ i t ∈ cBall r2 :=
        hcont1.eventually ((isOpen_cBall r2).mem_nhds (by rw [hZ₁_0 i (by omega) (by omega), mem_cBall_iff hr2_pos, cNorm_zero]; exact hr2_pos))
      have hev2 : ∀ᶠ t in 𝓝 (0 : ℂ), Z₂ i t ∈ cBall r2 :=
        hcont2.eventually ((isOpen_cBall r2).mem_nhds (by rw [hZ₂_0 i (by omega) (by omega), mem_cBall_iff hr2_pos, cNorm_zero]; exact hr2_pos))
      have hev_eq : Z₁ i =ᶠ[𝓝 (0 : ℂ)] Z₂ i := by
        filter_upwards [isOpen_ball.mem_nhds h0_mem, hev1, hev2] with t ht h1 h2
        have hr2_le_r : r2 ≤ ((F.sec k_s).stepBound (orb i))⁻¹ := by
          dsimp only [r2]; rw [inv_le_inv₀ (by positivity) (by linarith)]; nlinarith
        have hgf1 : SD.germFwd (orb i) (Z₁ i t) = Z₁ (i + 1) t :=
          (hg.2.2.2.1 _ (cBall_mono hr2_pos.le hr2_le_r h1)).trans (hZ₁_step i (by omega) (by omega) t ht).symm
        have hgf2 : SD.germFwd (orb i) (Z₂ i t) = Z₂ (i + 1) t :=
          (hg.2.2.2.1 _ (cBall_mono hr2_pos.le hr2_le_r h2)).trans (hZ₂_step i (by omega) (by omega) t ht).symm
        calc Z₁ i t = SD.germInv (orb i) (SD.germFwd (orb i) (Z₁ i t)) := (hg.2.2.2.2.2.2.1 _ h1).2.1.symm
          _ = SD.germInv (orb i) (SD.germFwd (orb i) (Z₂ i t)) := by rw [hgf1, hgf2, hnext t ht]
          _ = Z₂ i t := (hg.2.2.2.2.2.2.1 _ h2).2.1
      have hconn : IsPreconnected (ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
      intro t ht
      have hp1 : (Z₁ i t).1 = (Z₂ i t).1 :=
        ((differentiable_fst.comp_differentiableOn (hZ₁_diff i (by omega) (by omega))).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
          ((differentiable_fst.comp_differentiableOn (hZ₂_diff i (by omega) (by omega))).analyticOnNhd isOpen_ball)
          hconn h0_mem (hev_eq.mono fun s hs => congrArg Prod.fst hs) ht
      have hp2 : (Z₁ i t).2 = (Z₂ i t).2 :=
        ((differentiable_snd.comp_differentiableOn (hZ₁_diff i (by omega) (by omega))).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
          ((differentiable_snd.comp_differentiableOn (hZ₂_diff i (by omega) (by omega))).analyticOnNhd isOpen_ball)
          hconn h0_mem (hev_eq.mono fun s hs => congrArg Prod.snd hs) ht
      exact Prod.ext hp1 hp2
  intro i hi1 hi2 t ht
  by_cases hsi : s₀ ≤ i
  · simpa only [show s₀ + ((i - s₀).toNat : ℤ) = i by omega] using hfwd (i - s₀).toNat (by omega) t ht
  · simpa only [show s₀ - ((s₀ - i).toNat : ℤ) = i by omega] using hbwd (s₀ - i).toNat (by omega) t ht

end

end SmallParameterStandardMap.TwoPeak.R18
