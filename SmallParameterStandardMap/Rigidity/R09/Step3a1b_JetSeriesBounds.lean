module

public import SmallParameterStandardMap.Rigidity.R09.Step3a1a_Jet2AndInvBound

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a1b): Uniform `B⁴`/`B⁹` Bounds & Borel Measurability of Jet Series

Builds on `Step3a1a_Jet2AndInvBound`:
1. `norm2_jetQuadTerm_le`, `norm2_jetQuadCoeff_le`: uniform `O(B₀⁴)` bound and exponential decay
   for `jetQuadTerm` and `jetQuadCoeff` (`R09` L152).
2. `norm2_jetCubTerm_le`, `norm2_jetCubCoeff_le`: uniform `O(B₀⁹)` bound and exponential decay
   for `jetCubTerm` and `jetCubCoeff` (`R09` L152).
3. `pointwise_jet_bounds_of_reg`: every regular point satisfies the contraction/angle bounds.
4. `measurable_jetQuadCoeff_reg`, `measurable_jetCubCoeff_reg`: Borel measurability on `scheduleRegSet`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.TwoPeak.R18
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24

/-! ### 1. Shared step helpers & uniform quadratic/cubic jet series bounds -/

private lemma unitS_step_pos {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) (k : ℤ) :
    0 < norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z)) := by
  apply norm2_pos_of_ne_zero; intro h0
  have h1 := det2_matApp (cocycleStep A d z 0 k) (unitU A d z) (unitS A d z)
  rw [h0, cocycleStep_det_one, one_mul] at h1; simp [det2] at h1
  exact (unitU_unitS_spec hz).2.2.1 h1.symm

private lemma unitS_step_back_ratio {A : ℝ} {d : SineSchedule}
    (z : Fin d.period × RadianTorus) (k : ℕ) :
    norm2 (matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z)) ≤
      (4 + |A| * scheduleMaxK d) * norm2 (matApp (cocycleStep A d z 0 ((k + 1 : ℕ) : ℤ)) (unitS A d z)) := by
  have hcomp : matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z) =
      matApp (cocycleStep A d z ((k + 1 : ℕ) : ℤ) (k : ℤ))
        (matApp (cocycleStep A d z 0 ((k + 1 : ℕ) : ℤ)) (unitS A d z)) := by
    rw [← matApp_mul_eq', cocycleStep_comp]
  rw [hcomp]
  exact (norm2_matApp_le _ _).trans
    (mul_le_mul_of_nonneg_right (matNorm2_cocycleStep_back_one_le A d z k) (norm2_nonneg' _))

private lemma abs_sineRad_le_one (q : RadianCircle) : |sineRad q| ≤ 1 := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q; rw [← hx]; exact Real.abs_sin_le_one x

private lemma abs_cosRad_le_one (q : RadianCircle) : |cosRad q| ≤ 1 := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q; rw [← hx, R10.cosRad_coe]; exact Real.abs_cos_le_one x

private lemma abs_fst_le_norm2 (v : ℝ × ℝ) : |v.1| ≤ norm2 v := by
  unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.2])

private lemma abs_snd_le_norm2 (v : ℝ × ℝ) : |v.2| ≤ norm2 v := by
  unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.1])

private lemma norm2_tsum_nat_pair_le {f : ℕ → ℝ × ℝ} (hf : Summable fun k => norm2 (f k)) :
    norm2 (∑' k : ℕ, (f k).1, ∑' k : ℕ, (f k).2) ≤ 2 * ∑' k : ℕ, norm2 (f k) := by
  have hs1 : Summable (fun k => ‖(f k).1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact abs_fst_le_norm2 _) hf
  have hs2 : Summable (fun k => ‖(f k).2‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact abs_snd_le_norm2 _) hf
  have h1 : |∑' k : ℕ, (f k).1| ≤ ∑' k : ℕ, norm2 (f k) :=
    (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact abs_fst_le_norm2 _) hf)
  have h2 : |∑' k : ℕ, (f k).2| ≤ ∑' k : ℕ, norm2 (f k) :=
    (norm_tsum_le_tsum_norm hs2).trans (hs2.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact abs_snd_le_norm2 _) hf)
  have hnn : 0 ≤ ∑' k : ℕ, norm2 (f k) := tsum_nonneg fun _ => norm2_nonneg' _
  conv_rhs => rw [← Real.sqrt_sq (by linarith only [hnn] : 0 ≤ 2 * ∑' k : ℕ, norm2 (f k))]
  have hsq1 : (∑' k : ℕ, (f k).1) ^ 2 ≤ (∑' k : ℕ, norm2 (f k)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq2 : (∑' k : ℕ, (f k).2) ^ 2 ≤ (∑' k : ℕ, norm2 (f k)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  exact Real.sqrt_le_sqrt (by unfold normSq2; dsimp only; nlinarith only [hsq1, hsq2, hnn])

lemma norm2_jetQuadTerm_le {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {B₀ η ε : ℝ} (hB₀ : 1 ≤ B₀) (hη : 0 < η) (hε : 0 < ε) (_hεη : ε ≤ η / 2)
    (hang : ∀ k : ℕ, |det2 (unitU A d (orbitAt A d z (k : ℤ))) (unitS A d (orbitAt A d z (k : ℤ)))|⁻¹ ≤
      B₀ * Real.exp (ε * (k : ℝ)))
    (hcon : ∀ k : ℕ, norm2 (matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z)) ≤
      B₀ * Real.exp (-(2 * η) * (k : ℝ))) (k : ℕ) :
    norm2 (jetQuadTerm A d z (unitS A d z) k) ≤
      (|A| * scheduleMaxK d * (4 + |A| * scheduleMaxK d) ^ 2 * Real.exp ε * B₀ ^ 4) *
        Real.exp (-(2 * η - ε) * (k : ℝ)) := by
  set B_A := |A| * scheduleMaxK d
  set M_step := 4 + B_A
  have hBA_nn : 0 ≤ B_A := by have := one_le_scheduleMaxK d; positivity
  have hMs_ge1 : 1 ≤ M_step := by dsimp only [M_step]; linarith
  have hB₀_pos : 0 < B₀ := by linarith
  set a_k := norm2 (matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z))
  set a_k1 := norm2 (matApp (cocycleStep A d z 0 ((k + 1 : ℕ) : ℤ)) (unitS A d z))
  have ha_k1_pos : 0 < a_k1 := unitS_step_pos hz _
  have hstep_inv : a_k ≤ M_step * a_k1 := unitS_step_back_ratio z k
  have hinv := norm2_cocycleStep_inv_le hz (l := 0) (k := ((k + 1 : ℕ) : ℤ))
    (-(1 / 2 : ℝ) * A * d.entry (orbitAt A d z (k : ℤ)).1.val * sineRad (orbitAt A d z (k : ℤ)).2.1 *
      (matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z)).1 ^ 2, 0)
  rw [orbitAt_zero] at hinv
  have hforce : norm2 (-(1 / 2 : ℝ) * A * d.entry (orbitAt A d z (k : ℤ)).1.val *
      sineRad (orbitAt A d z (k : ℤ)).2.1 * (matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z)).1 ^ 2, (0 : ℝ)) ≤
      (1 / 2 : ℝ) * B_A * a_k ^ 2 := by
    unfold norm2 normSq2; simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
    have h1 : (1 / 2 : ℝ) * |A| * |d.entry (orbitAt A d z (k : ℤ)).1.val| *
        |sineRad (orbitAt A d z (k : ℤ)).2.1| ≤ (1 / 2 : ℝ) * B_A := by
      calc _ ≤ (1 / 2 : ℝ) * |A| * |d.entry (orbitAt A d z (k : ℤ)).1.val| * 1 :=
            mul_le_mul_of_nonneg_left (abs_sineRad_le_one _) (by positivity)
        _ = (1 / 2 : ℝ) * (|A| * |d.entry (orbitAt A d z (k : ℤ)).1.val|) := by ring
        _ ≤ (1 / 2 : ℝ) * B_A := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg _)) (by positivity)
    exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le_norm2 _) 2) (by positivity) (by positivity)
  have hang0 : |det2 (unitU A d z) (unitS A d z)|⁻¹ ≤ B₀ := by simpa [orbitAt_zero] using hang 0
  have hcon_k : a_k ≤ B₀ * Real.exp (-(2 * η) * (k : ℝ)) := hcon k
  have hcon_k1 : a_k1 ≤ B₀ * Real.exp (-(2 * η) * (k : ℝ)) :=
    (hcon (k + 1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith only [hη])) hB₀_pos.le)
  have h1 : a_k1 * |det2 (unitU A d z) (unitS A d z)|⁻¹ * a_k ^ 2 ≤
      B₀ ^ 4 * Real.exp (-(2 * η - ε) * (k : ℝ)) := by
    have ha_le : a_k ≤ B₀ := hcon_k.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith only [hη, Nat.cast_nonneg (α := ℝ) k])) hB₀_pos.le).trans_eq (mul_one _))
    have hm2 := mul_le_mul (mul_le_mul hcon_k1 hang0 (inv_nonneg.mpr (abs_nonneg _)) (by positivity))
      (pow_le_pow_left₀ (norm2_nonneg' _) ha_le 2) (sq_nonneg _) (by positivity)
    refine hm2.trans ?_
    calc B₀ * Real.exp (-(2 * η) * (k : ℝ)) * B₀ * B₀ ^ 2
        = B₀ ^ 4 * Real.exp (-(2 * η) * (k : ℝ)) := by ring
      _ ≤ B₀ ^ 4 * Real.exp (-(2 * η - ε) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hε, Nat.cast_nonneg (α := ℝ) k])) (by positivity)
  have h2 : a_k1⁻¹ * |det2 (unitU A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))
      (unitS A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))|⁻¹ * a_k ^ 2 ≤
      M_step * B₀ ^ 2 * Real.exp ε * Real.exp (-(2 * η - ε) * (k : ℝ)) := by
    have hdiv : a_k1⁻¹ * a_k ^ 2 ≤ M_step * a_k := by
      have hsq : a_k ^ 2 ≤ (M_step * a_k1) * a_k := by rw [sq]; exact mul_le_mul_of_nonneg_right hstep_inv (norm2_nonneg' _)
      calc a_k1⁻¹ * a_k ^ 2 ≤ a_k1⁻¹ * (M_step * a_k1 * a_k) := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr ha_k1_pos.le)
        _ = M_step * a_k := by field_simp [ha_k1_pos.ne']
    calc a_k1⁻¹ * |det2 (unitU A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))
          (unitS A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))|⁻¹ * a_k ^ 2
        = (a_k1⁻¹ * a_k ^ 2) * |det2 (unitU A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))
            (unitS A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))|⁻¹ := by ring
      _ ≤ (M_step * (B₀ * Real.exp (-(2 * η) * (k : ℝ)))) * (B₀ * Real.exp (ε * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul (hdiv.trans (mul_le_mul_of_nonneg_left hcon_k (by positivity))) (hang (k + 1))
            (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
      _ = M_step * B₀ ^ 2 * Real.exp ε * Real.exp (-(2 * η - ε) * (k : ℝ)) := by
          have : Real.exp (-(2 * η) * (k : ℝ)) * Real.exp (ε * ((k + 1 : ℕ) : ℝ)) =
              Real.exp ε * Real.exp (-(2 * η - ε) * (k : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
          calc _ = M_step * B₀ ^ 2 * (Real.exp (-(2 * η) * (k : ℝ)) * Real.exp (ε * ((k + 1 : ℕ) : ℝ))) := by ring
            _ = _ := by rw [this]; ring
  have hcomb1 : B₀ ^ 4 ≤ M_step ^ 2 * Real.exp ε * B₀ ^ 4 :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hMs_ge1) (Real.one_le_exp hε.le))
  have hcomb2 : M_step * B₀ ^ 2 * Real.exp ε ≤ M_step ^ 2 * Real.exp ε * B₀ ^ 4 := by
    have := mul_le_mul (mul_le_mul (by nlinarith : M_step ≤ M_step ^ 2)
      (pow_le_pow_right₀ hB₀ (by norm_num : 2 ≤ 4)) (by positivity) (by positivity))
      (le_rfl : Real.exp ε ≤ Real.exp ε) (Real.exp_nonneg _) (by positivity)
    linarith only [this]
  refine hinv.trans ((mul_le_mul_of_nonneg_left hforce (by positivity)).trans ?_)
  calc (a_k1 * |det2 (unitU A d z) (unitS A d z)|⁻¹ +
        a_k1⁻¹ * |det2 (unitU A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))
          (unitS A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))|⁻¹) * ((1 / 2 : ℝ) * B_A * a_k ^ 2)
      = (1 / 2 : ℝ) * B_A * (a_k1 * |det2 (unitU A d z) (unitS A d z)|⁻¹ * a_k ^ 2 +
          a_k1⁻¹ * |det2 (unitU A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))
            (unitS A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))|⁻¹ * a_k ^ 2) := by ring
    _ ≤ (1 / 2 : ℝ) * B_A * ((M_step ^ 2 * Real.exp ε * B₀ ^ 4) * Real.exp (-(2 * η - ε) * (k : ℝ)) +
          (M_step ^ 2 * Real.exp ε * B₀ ^ 4) * Real.exp (-(2 * η - ε) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (h1.trans (mul_le_mul_of_nonneg_right hcomb1 (Real.exp_nonneg _)))
          (h2.trans (mul_le_mul_of_nonneg_right hcomb2 (Real.exp_nonneg _)))) (by positivity)
    _ = (B_A * M_step ^ 2 * Real.exp ε * B₀ ^ 4) * Real.exp (-(2 * η - ε) * (k : ℝ)) := by ring

lemma norm2_jetQuadCoeff_le {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {B₀ η ε : ℝ} (hB₀ : 1 ≤ B₀) (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / 2)
    (hang : ∀ k : ℕ, |det2 (unitU A d (orbitAt A d z (k : ℤ))) (unitS A d (orbitAt A d z (k : ℤ)))|⁻¹ ≤
      B₀ * Real.exp (ε * (k : ℝ)))
    (hcon : ∀ k : ℕ, norm2 (matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z)) ≤
      B₀ * Real.exp (-(2 * η) * (k : ℝ))) :
    Summable (fun k : ℕ => norm2 (jetQuadTerm A d z (unitS A d z) k)) ∧
    norm2 (jetQuadCoeff A d z (unitS A d z)) ≤
      (2 * |A| * scheduleMaxK d * (4 + |A| * scheduleMaxK d) ^ 2 * Real.exp ε * B₀ ^ 4) /
        (1 - Real.exp (-(2 * η - ε))) := by
  set C_q := |A| * scheduleMaxK d * (4 + |A| * scheduleMaxK d) ^ 2 * Real.exp ε * B₀ ^ 4
  have hCq_nn : 0 ≤ C_q := by have := one_le_scheduleMaxK d; positivity
  have hq_lt : Real.exp (-(2 * η - ε)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => C_q * Real.exp (-(2 * η - ε) * (k : ℝ))) :=
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hq_lt).congr fun k => by
      rw [← Real.exp_natCast_mul]; congr 1; ring).mul_left C_q
  have hsum : Summable (fun k : ℕ => norm2 (jetQuadTerm A d z (unitS A d z) k)) :=
    Summable.of_nonneg_of_le (fun _ => norm2_nonneg' _)
      (fun k => norm2_jetQuadTerm_le hz hB₀ hη hε hεη hang hcon k) hgeom
  refine ⟨hsum, ?_⟩
  have hneg : norm2 (jetQuadCoeff A d z (unitS A d z)) =
      norm2 (∑' k : ℕ, (jetQuadTerm A d z (unitS A d z) k).1,
        ∑' k : ℕ, (jetQuadTerm A d z (unitS A d z) k).2) := by unfold jetQuadCoeff norm2 normSq2; simp
  rw [hneg]
  have hgeom_val : ∑' k : ℕ, C_q * Real.exp (-(2 * η - ε) * (k : ℝ)) = C_q / (1 - Real.exp (-(2 * η - ε))) := by
    rw [tsum_mul_left, show (fun k : ℕ => Real.exp (-(2 * η - ε) * (k : ℝ))) = fun k : ℕ => (Real.exp (-(2 * η - ε))) ^ k from
      funext fun k => by rw [← Real.exp_natCast_mul]; congr 1; ring,
      tsum_geometric_of_lt_one (Real.exp_nonneg _) hq_lt, ← div_eq_mul_inv]
  calc norm2 (∑' k : ℕ, (jetQuadTerm A d z (unitS A d z) k).1, ∑' k : ℕ, (jetQuadTerm A d z (unitS A d z) k).2)
      ≤ 2 * ∑' k : ℕ, norm2 (jetQuadTerm A d z (unitS A d z) k) := norm2_tsum_nat_pair_le hsum
    _ ≤ 2 * (C_q / (1 - Real.exp (-(2 * η - ε)))) := mul_le_mul_of_nonneg_left
        (hgeom_val ▸ hsum.tsum_le_tsum (fun k => norm2_jetQuadTerm_le hz hB₀ hη hε hεη hang hcon k) hgeom) zero_le_two
    _ = _ := by dsimp only [C_q]; ring

lemma norm2_jetCubTerm_le {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {B₀ η ε : ℝ} (hB₀ : 1 ≤ B₀) (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / 4)
    (hang : ∀ k : ℕ, |det2 (unitU A d (orbitAt A d z (k : ℤ))) (unitS A d (orbitAt A d z (k : ℤ)))|⁻¹ ≤
      B₀ * Real.exp (ε * (k : ℝ)))
    (hcon : ∀ l k : ℕ, l ≤ k →
      norm2 (matApp (cocycleStep A d z (l : ℤ) (k : ℤ)) (unitS A d (orbitAt A d z (l : ℤ)))) ≤
        B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ))) (k : ℕ) :
    let B_A := |A| * scheduleMaxK d
    let M_step := 4 + B_A
    let K_q := 2 * B_A * M_step ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε))) + 1
    norm2 (jetCubTerm A d z (unitS A d z) k) ≤
      (4 * B_A * M_step ^ 3 * K_q * Real.exp ε * B₀ ^ 9) *
        Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) := by
  intro B_A M_step K_q
  have hBA_nn : 0 ≤ B_A := by have := one_le_scheduleMaxK d; positivity
  have hMs_ge1 : 1 ≤ M_step := by dsimp only [M_step]; linarith
  have hB₀_pos : 0 < B₀ := by linarith
  have hq_lt : Real.exp (-(2 * η - ε)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hKq_ge1 : 1 ≤ K_q := by
    have hden : 0 < 1 - Real.exp (-(2 * η - ε)) := sub_pos.mpr hq_lt
    dsimp only [K_q]; linarith [div_nonneg (show 0 ≤ 2 * B_A * M_step ^ 2 * Real.exp ε by positivity) hden.le]
  set zk := orbitAt A d z (k : ℤ)
  have hzk_reg : zk ∈ scheduleRegSet A d := scheduleRegSet_orbitAt hz (k : ℤ)
  set vk := matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z)
  set a_k := norm2 vk
  set a_k1 := norm2 (matApp (cocycleStep A d z 0 ((k + 1 : ℕ) : ℤ)) (unitS A d z))
  set B_k := B₀ * Real.exp (ε * (k : ℝ))
  have hBk_ge1 : 1 ≤ B_k := one_le_mul_of_one_le_of_one_le hB₀ (Real.one_le_exp (by positivity))
  have hQk_unit : norm2 (jetQuadCoeff A d zk (unitS A d zk)) ≤ K_q * B_k ^ 4 := by
    have h1 := (norm2_jetQuadCoeff_le hzk_reg hBk_ge1 hη hε (by linarith)
      (fun j => by
        rw [show orbitAt A d zk (j : ℤ) = orbitAt A d z ((k + j : ℕ) : ℤ) by
          dsimp only [zk]; rw [← orbitAt_add]; push_cast; rfl]
        refine (hang (k + j)).trans_eq ?_
        dsimp only [B_k]; rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring)
      (fun j => by
        rw [show cocycleStep A d zk 0 (j : ℤ) = cocycleStep A d z (k : ℤ) ((k + j : ℕ) : ℤ) by
          dsimp only [zk]
          have hsh := cocycleStep_shift A d z (k : ℤ) 0 (j : ℤ)
          rw [add_zero] at hsh
          rw [hsh]; push_cast; rfl]
        refine (hcon k (k + j) (Nat.le_add_right k j)).trans_eq ?_
        rw [Nat.add_sub_cancel_left]; dsimp only [B_k]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring)).2
    refine h1.trans ?_
    calc (2 * |A| * scheduleMaxK d * (4 + |A| * scheduleMaxK d) ^ 2 * Real.exp ε * B_k ^ 4) /
          (1 - Real.exp (-(2 * η - ε)))
        = (2 * B_A * M_step ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε)))) * B_k ^ 4 := by
          dsimp only [B_A, M_step]; ring
      _ ≤ K_q * B_k ^ 4 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hsk_ne : unitS A d zk ≠ 0 := fun h0 => by
    have := (unitU_unitS_spec hzk_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
  obtain ⟨c_k, hck⟩ := exists_smul_of_det2_zero hsk_ne (cocycleStep_unitS_collinear hz 0 (k : ℤ))
  rw [orbitAt_zero] at hck
  have ha_k_nn : 0 ≤ a_k := norm2_nonneg' _
  have hKq_pos : 0 < K_q := by linarith
  have hBk_pos : 0 < B_k := by positivity
  have hack : a_k = |c_k| := by dsimp only [a_k, vk]; rw [hck, norm2_smul', (unitU_unitS_spec hzk_reg).2.1, mul_one]
  have hQk_bd : norm2 (jetQuadCoeff A d zk vk) ≤ K_q * B_k ^ 4 * a_k ^ 2 := by
    dsimp only [vk]; rw [hck, jetQuadCoeff_smul, norm2_smul', abs_pow, ← hack]
    exact (mul_le_mul_of_nonneg_left hQk_unit (sq_nonneg _)).trans_eq (by ring)
  have hforce : norm2 (-(A * d.entry zk.1.val * (sineRad zk.2.1 * vk.1 * (jetQuadCoeff A d zk vk).1 +
      (1 / 6 : ℝ) * cosRad zk.2.1 * vk.1 ^ 3)), (0 : ℝ)) ≤ B_A * (2 * K_q * B_k ^ 4) * a_k ^ 3 := by
    unfold norm2 normSq2; simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg]
    rw [abs_mul, abs_mul]
    have ht1 : |sineRad zk.2.1 * vk.1 * (jetQuadCoeff A d zk vk).1| ≤ K_q * B_k ^ 4 * a_k ^ 3 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * a_k * (K_q * B_k ^ 4 * a_k ^ 2) := mul_le_mul
            (mul_le_mul (abs_sineRad_le_one _) (abs_fst_le_norm2 vk) (abs_nonneg _) zero_le_one)
            ((abs_fst_le_norm2 _).trans hQk_bd) (abs_nonneg _) (by positivity)
        _ = K_q * B_k ^ 4 * a_k ^ 3 := by ring
    have ht2 : |(1 / 6 : ℝ) * cosRad zk.2.1 * vk.1 ^ 3| ≤ K_q * B_k ^ 4 * a_k ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), abs_pow]
      have h16 : (1 / 6 : ℝ) ≤ K_q * B_k ^ 4 := by
        have := one_le_mul_of_one_le_of_one_le hKq_ge1 (one_le_pow₀ hBk_ge1 (n := 4)); linarith
      calc _ ≤ (1 / 6 : ℝ) * 1 * a_k ^ 3 := mul_le_mul (mul_le_mul_of_nonneg_left (abs_cosRad_le_one _) (by positivity))
            (pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le_norm2 vk) 3) (by positivity) (by positivity)
        _ = (1 / 6 : ℝ) * a_k ^ 3 := by ring
        _ ≤ (K_q * B_k ^ 4) * a_k ^ 3 := mul_le_mul_of_nonneg_right h16 (by positivity)
    calc |A| * |d.entry zk.1.val| * |sineRad zk.2.1 * vk.1 * (jetQuadCoeff A d zk vk).1 +
          (1 / 6 : ℝ) * cosRad zk.2.1 * vk.1 ^ 3|
        ≤ B_A * (2 * K_q * B_k ^ 4 * a_k ^ 3) := mul_le_mul
          (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg _))
          (by have := (abs_add_le _ _).trans (add_le_add ht1 ht2); linarith only [this]) (abs_nonneg _) hBA_nn
      _ = B_A * (2 * K_q * B_k ^ 4) * a_k ^ 3 := by ring
  have hinv := norm2_cocycleStep_inv_le hz (l := 0) (k := ((k + 1 : ℕ) : ℤ))
    (-(A * d.entry zk.1.val * (sineRad zk.2.1 * vk.1 * (jetQuadCoeff A d zk vk).1 +
      (1 / 6 : ℝ) * cosRad zk.2.1 * vk.1 ^ 3)), 0)
  rw [orbitAt_zero] at hinv
  have ha_k1_pos : 0 < a_k1 := unitS_step_pos hz _
  have hstep_inv : a_k ≤ M_step * a_k1 := unitS_step_back_ratio z k
  have hang0 : |det2 (unitU A d z) (unitS A d z)|⁻¹ ≤ B₀ := by simpa [orbitAt_zero] using hang 0
  have hcon_k : a_k ≤ B₀ * Real.exp (-(2 * η) * (k : ℝ)) := by simpa [orbitAt_zero] using hcon 0 k (Nat.zero_le k)
  have hcon_k1 : a_k1 ≤ B₀ * Real.exp (-(2 * η) * (k : ℝ)) := by
    have h0 := hcon 0 (k + 1) (Nat.zero_le (k + 1))
    simp only [orbitAt_zero, Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith only [hη])) hB₀_pos.le)
  have hBk4_eq : B_k ^ 4 = B₀ ^ 4 * Real.exp (4 * ε * (k : ℝ)) := by
    dsimp only [B_k]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have htA : a_k1 * |det2 (unitU A d z) (unitS A d z)|⁻¹ * (B_k ^ 4 * a_k ^ 3) ≤
      B₀ ^ 9 * Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) := by
    have hak3 : a_k ^ 3 ≤ B₀ ^ 3 * Real.exp (-(6 * η) * (k : ℝ)) := by
      refine (pow_le_pow_left₀ (norm2_nonneg' _) hcon_k 3).trans_eq ?_
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have hm2 := mul_le_mul (mul_le_mul hcon_k1 hang0 (inv_nonneg.mpr (abs_nonneg _)) (by positivity))
      (mul_le_mul_of_nonneg_left hak3 (by positivity : 0 ≤ B_k ^ 4)) (by positivity) (by positivity)
    refine hm2.trans ?_; rw [hBk4_eq]
    have hexp : Real.exp (-(2 * η) * (k : ℝ)) * (Real.exp (4 * ε * (k : ℝ)) * Real.exp (-(6 * η) * (k : ℝ))) ≤
        Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hη, hε, Nat.cast_nonneg (α := ℝ) k])
    calc _ = B₀ ^ 9 * (Real.exp (-(2 * η) * (k : ℝ)) * (Real.exp (4 * ε * (k : ℝ)) * Real.exp (-(6 * η) * (k : ℝ)))) := by ring
      _ ≤ B₀ ^ 9 * Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
  have htB : a_k1⁻¹ * |det2 (unitU A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))
      (unitS A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))|⁻¹ * (B_k ^ 4 * a_k ^ 3) ≤
      M_step * B₀ ^ 7 * Real.exp ε * Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) := by
    have hdiv : a_k1⁻¹ * a_k ^ 3 ≤ M_step * a_k ^ 2 := by
      have h1 : a_k ^ 3 ≤ (M_step * a_k1) * a_k ^ 2 := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hstep_inv (sq_nonneg _)
      calc a_k1⁻¹ * a_k ^ 3 ≤ a_k1⁻¹ * (M_step * a_k1 * a_k ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha_k1_pos.le)
        _ = M_step * a_k ^ 2 := by field_simp [ha_k1_pos.ne']
    have hak2 : a_k ^ 2 ≤ B₀ ^ 2 * Real.exp (-(4 * η) * (k : ℝ)) := by
      refine (pow_le_pow_left₀ (norm2_nonneg' _) hcon_k 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul (hdiv.trans (mul_le_mul_of_nonneg_left hak2 (by positivity)))
      (hang (k + 1)) (inv_nonneg.mpr (abs_nonneg _)) (by positivity)) (by positivity : 0 ≤ B_k ^ 4)
    refine (le_of_eq (by ring)).trans (hm2.trans_eq ?_); rw [hBk4_eq]
    have hexp : Real.exp (4 * ε * (k : ℝ)) * Real.exp (-(4 * η) * (k : ℝ)) * Real.exp (ε * ((k + 1 : ℕ) : ℝ)) =
        Real.exp ε * Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    calc _ = M_step * B₀ ^ 7 * (Real.exp (4 * ε * (k : ℝ)) * Real.exp (-(4 * η) * (k : ℝ)) *
            Real.exp (ε * ((k + 1 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [hexp]; ring
  have hA_le : B₀ ^ 9 ≤ M_step ^ 3 * Real.exp ε * B₀ ^ 9 :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hMs_ge1) (Real.one_le_exp hε.le))
  have hB_le : M_step * B₀ ^ 7 * Real.exp ε ≤ M_step ^ 3 * Real.exp ε * B₀ ^ 9 := by
    have hMs_le3 : M_step ≤ M_step ^ 3 := by have := one_le_pow₀ hMs_ge1 (n := 2); nlinarith
    have := mul_le_mul (mul_le_mul hMs_le3 (pow_le_pow_right₀ hB₀ (by norm_num : 7 ≤ 9)) (by positivity) (by positivity))
      (le_rfl : Real.exp ε ≤ Real.exp ε) (Real.exp_nonneg _) (by positivity)
    linarith only [this]
  refine hinv.trans ((mul_le_mul_of_nonneg_left hforce (by positivity)).trans ?_)
  calc (a_k1 * |det2 (unitU A d z) (unitS A d z)|⁻¹ +
        a_k1⁻¹ * |det2 (unitU A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))
          (unitS A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))|⁻¹) * (B_A * (2 * K_q * B_k ^ 4) * a_k ^ 3)
      = 2 * B_A * K_q * (a_k1 * |det2 (unitU A d z) (unitS A d z)|⁻¹ * (B_k ^ 4 * a_k ^ 3) +
          a_k1⁻¹ * |det2 (unitU A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))
            (unitS A d (orbitAt A d z ((k + 1 : ℕ) : ℤ)))|⁻¹ * (B_k ^ 4 * a_k ^ 3)) := by ring
    _ ≤ 2 * B_A * K_q * ((M_step ^ 3 * Real.exp ε * B₀ ^ 9) * Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) +
          (M_step ^ 3 * Real.exp ε * B₀ ^ 9) * Real.exp (-(4 * η - 5 * ε) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (htA.trans (mul_le_mul_of_nonneg_right hA_le (Real.exp_nonneg _)))
          (htB.trans (mul_le_mul_of_nonneg_right hB_le (Real.exp_nonneg _)))) (by positivity)
    _ = (4 * B_A * M_step ^ 3 * K_q * Real.exp ε * B₀ ^ 9) * Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) := by ring

lemma norm2_jetCubCoeff_le {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {B₀ η ε : ℝ} (hB₀ : 1 ≤ B₀) (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / 4)
    (hang : ∀ k : ℕ, |det2 (unitU A d (orbitAt A d z (k : ℤ))) (unitS A d (orbitAt A d z (k : ℤ)))|⁻¹ ≤
      B₀ * Real.exp (ε * (k : ℝ)))
    (hcon : ∀ l k : ℕ, l ≤ k →
      norm2 (matApp (cocycleStep A d z (l : ℤ) (k : ℤ)) (unitS A d (orbitAt A d z (l : ℤ)))) ≤
        B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ))) :
    let B_A := |A| * scheduleMaxK d
    let M_step := 4 + B_A
    let K_q := 2 * B_A * M_step ^ 2 * Real.exp ε / (1 - Real.exp (-(2 * η - ε))) + 1
    Summable (fun k : ℕ => norm2 (jetCubTerm A d z (unitS A d z) k)) ∧
    norm2 (jetCubCoeff A d z (unitS A d z)) ≤
      (8 * B_A * M_step ^ 3 * K_q * Real.exp ε * B₀ ^ 9) / (1 - Real.exp (-(4 * η - 5 * ε))) := by
  intro B_A M_step K_q
  set C_c := 4 * B_A * M_step ^ 3 * K_q * Real.exp ε * B₀ ^ 9
  have hBA_nn : 0 ≤ B_A := by have := one_le_scheduleMaxK d; positivity
  have hMs_pos : 0 < M_step := by dsimp only [M_step]; linarith
  have hq1_lt : Real.exp (-(2 * η - ε)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hKq_pos : 0 < K_q := by
    have hden : 0 < 1 - Real.exp (-(2 * η - ε)) := sub_pos.mpr hq1_lt
    dsimp only [K_q]; linarith [div_nonneg (show 0 ≤ 2 * B_A * M_step ^ 2 * Real.exp ε by positivity) hden.le]
  have hB₀_pos : 0 < B₀ := by linarith
  have hCc_nn : 0 ≤ C_c := by positivity
  have hq_lt : Real.exp (-(4 * η - 5 * ε)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => C_c * Real.exp (-(4 * η - 5 * ε) * (k : ℝ))) :=
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hq_lt).congr fun k => by
      rw [← Real.exp_natCast_mul]; congr 1; ring).mul_left C_c
  have hsum : Summable (fun k : ℕ => norm2 (jetCubTerm A d z (unitS A d z) k)) :=
    Summable.of_nonneg_of_le (fun _ => norm2_nonneg' _)
      (fun k => norm2_jetCubTerm_le hz hB₀ hη hε hεη hang hcon k) hgeom
  refine ⟨hsum, ?_⟩
  have hneg : norm2 (jetCubCoeff A d z (unitS A d z)) =
      norm2 (∑' k : ℕ, (jetCubTerm A d z (unitS A d z) k).1,
        ∑' k : ℕ, (jetCubTerm A d z (unitS A d z) k).2) := by unfold jetCubCoeff norm2 normSq2; simp
  rw [hneg]
  have hgeom_val : ∑' k : ℕ, C_c * Real.exp (-(4 * η - 5 * ε) * (k : ℝ)) = C_c / (1 - Real.exp (-(4 * η - 5 * ε))) := by
    rw [tsum_mul_left, show (fun k : ℕ => Real.exp (-(4 * η - 5 * ε) * (k : ℝ))) = fun k : ℕ => (Real.exp (-(4 * η - 5 * ε))) ^ k from
      funext fun k => by rw [← Real.exp_natCast_mul]; congr 1; ring,
      tsum_geometric_of_lt_one (Real.exp_nonneg _) hq_lt, ← div_eq_mul_inv]
  calc norm2 (∑' k : ℕ, (jetCubTerm A d z (unitS A d z) k).1, ∑' k : ℕ, (jetCubTerm A d z (unitS A d z) k).2)
      ≤ 2 * ∑' k : ℕ, norm2 (jetCubTerm A d z (unitS A d z) k) := norm2_tsum_nat_pair_le hsum
    _ ≤ 2 * (C_c / (1 - Real.exp (-(4 * η - 5 * ε)))) := mul_le_mul_of_nonneg_left
        (hgeom_val ▸ hsum.tsum_le_tsum (fun k => norm2_jetCubTerm_le hz hB₀ hη hε hεη hang hcon k) hgeom) zero_le_two
    _ = _ := by dsimp only [C_c]; ring

/-! ### 2. Pointwise regularity bounds & Borel measurability -/

lemma pointwise_jet_bounds_of_reg {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    ∃ B₀ η ε : ℝ, 1 ≤ B₀ ∧ 0 < η ∧ 0 < ε ∧ ε ≤ η / 4 ∧
      (∀ k : ℕ, |det2 (unitU A d (orbitAt A d z (k : ℤ))) (unitS A d (orbitAt A d z (k : ℤ)))|⁻¹ ≤
        B₀ * Real.exp (ε * (k : ℝ))) ∧
      (∀ l k : ℕ, l ≤ k →
        norm2 (matApp (cocycleStep A d z (l : ℤ) (k : ℤ)) (unitS A d (orbitAt A d z (l : ℤ)))) ≤
          B₀ * Real.exp (-(2 * η) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ))) := by
  obtain ⟨hχ0, hG⟩ := pointwise_greenKernel_bound hz
  set χ := Classical.choose (unitU_unitS_spec hz).2.2.2
  have hχ : 0 < χ := hχ0
  set η : ℝ := χ / 4
  set ε : ℝ := χ / 16
  obtain ⟨C_G, _, hCG_bd⟩ := hG (ε / 2) (by positivity) (by dsimp only [η, ε]; linarith only [hχ])
  obtain ⟨_, K, hK1, hK⟩ := regular_unit_growth_bounds hz (show 0 < ε / 2 by positivity)
  set B₀ : ℝ := max (max C_G (K ^ 2)) 1
  refine ⟨B₀, η, ε, le_max_right _ _, by positivity, by positivity, by dsimp only [η, ε]; linarith, fun k => ?_, fun l k hlk => ?_⟩
  · have h2 := hCG_bd (k : ℤ) (k : ℤ)
    simp only [sub_self, Int.cast_zero, abs_zero, mul_zero, zero_add] at h2
    have hgk : greenKernel A d z (k : ℤ) (k : ℤ) = projMatS A d (orbitAt A d z (k : ℤ)) := by simp [greenKernel, cocycleStep_self]
    rw [hgk, show 2 * (ε / 2) * |((k : ℤ) : ℝ)| = ε * (k : ℝ) by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; ring] at h2
    exact ((inv_det2_unit_le_matNorm2_projMatS (scheduleRegSet_orbitAt hz (k : ℤ))).trans h2).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_nonneg _))
  · have hmul := cocycleStep_unitS_norm_mul hz 0 (l : ℤ) (k : ℤ)
    rw [orbitAt_zero] at hmul
    have hK_pos : 0 < K := by linarith
    have hlo_pos : 0 < K⁻¹ * Real.exp (-(χ + ε / 2) * (l : ℝ)) := by positivity
    have hdiv : norm2 (matApp (cocycleStep A d z (l : ℤ) (k : ℤ)) (unitS A d (orbitAt A d z (l : ℤ)))) ≤
        K ^ 2 * Real.exp (-(χ - ε / 2) * ((k - l : ℕ) : ℝ) + ε * (l : ℝ)) := by
      have h1 : norm2 (matApp (cocycleStep A d z (l : ℤ) (k : ℤ)) (unitS A d (orbitAt A d z (l : ℤ)))) *
          (K⁻¹ * Real.exp (-(χ + ε / 2) * (l : ℝ))) ≤ K * Real.exp (-(χ - ε / 2) * (k : ℝ)) := by
        calc _ ≤ norm2 (matApp (cocycleStep A d z (l : ℤ) (k : ℤ)) (unitS A d (orbitAt A d z (l : ℤ)))) *
              norm2 (matApp (cocycleStep A d z 0 (l : ℤ)) (unitS A d z)) := mul_le_mul_of_nonneg_left (hK l).2.2.1 (norm2_nonneg' _)
          _ = norm2 (matApp (cocycleStep A d z 0 (k : ℤ)) (unitS A d z)) := by rw [mul_comm, ← hmul]
          _ ≤ _ := (hK k).2.2.2
      refine ((le_div_iff₀ hlo_pos).mpr h1).trans_eq ?_
      rw [Nat.cast_sub hlk, div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg]
      calc K * Real.exp (-(χ - ε / 2) * (k : ℝ)) * (K * Real.exp (-(-(χ + ε / 2) * (l : ℝ))))
          = K ^ 2 * (Real.exp (-(χ - ε / 2) * (k : ℝ)) * Real.exp (-(-(χ + ε / 2) * (l : ℝ)))) := by ring
        _ = K ^ 2 * Real.exp (-(χ - ε / 2) * ((k : ℝ) - (l : ℝ)) + ε * (l : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
    refine hdiv.trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
    dsimp only [η, ε]; nlinarith only [hχ, Nat.cast_nonneg (α := ℝ) (k - l)]

private lemma measurable_matApp_pair {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} (hM : Measurable M) {v : α → ℝ × ℝ} (hv : Measurable v) :
    Measurable (fun x => matApp (M x) (v x)) := by
  have hm := measurable_matrix_iff.mp hM
  exact (((hm 0 0).mul hv.fst).add ((hm 0 1).mul hv.snd)).prodMk (((hm 1 0).mul hv.fst).add ((hm 1 1).mul hv.snd))

private lemma measurable_tsum_nat_real {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ k, Measurable (f k)) (hs : ∀ x, Summable (fun k => f k x)) :
    Measurable (fun x => ∑' k : ℕ, f k x) :=
  measurable_of_tendsto_metrizable (f := fun N x => ∑ k ∈ Finset.range N, f k x)
    (fun _ => Finset.measurable_sum _ fun k _ => hf k)
    (tendsto_pi_nhds.mpr fun x => (hs x).hasSum.tendsto_sum_nat)

private lemma unitS_eq_or_neg_scheduleYSel {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    unitS A d z = scheduleYSel A d z ∨ unitS A d z = -scheduleYSel A d z := by
  have hsel := scheduleSel_spec_of_regular (Classical.choose_spec (unitU_unitS_spec hz).2.2.2)
  exact eq_or_eq_neg_of_unit_det2_zero
    (by unfold norm2; rw [normSq2_scheduleYSel A d z, Real.sqrt_one])
    (unitU_unitS_spec hz).2.1 hsel.2.1

lemma measurable_jetQuadCoeff_reg (A : ℝ) (d : SineSchedule) :
    Measurable (fun z => if z ∈ scheduleRegSet A d then jetQuadCoeff A d z (scheduleYSel A d z) else (0, 0)) := by
  have hterm : ∀ k : ℕ, Measurable (fun z => if z ∈ scheduleRegSet A d then jetQuadTerm A d z (scheduleYSel A d z) k else (0, 0)) := fun k => by
    refine Measurable.ite (measurableSet_scheduleRegSet A d) ?_ measurable_const
    unfold jetQuadTerm
    have horb := measurable_orbitAt A d (k : ℤ)
    have hvk := measurable_matApp_pair (measurable_cocycleStep A d 0 (k : ℤ)) (measurable_scheduleYSel A d)
    have hsc : Measurable (fun z => -(1 / 2 : ℝ) * A * d.entry (orbitAt A d z (k : ℤ)).1.val *
        sineRad (orbitAt A d z (k : ℤ)).2.1 * (matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z)).1 ^ 2) :=
      (((measurable_const.mul ((measurable_of_finite (fun i : Fin d.period => d.entry i.val)).comp (measurable_fst.comp horb))).mul
        (measurable_sineRad.comp (measurable_fst.comp (measurable_snd.comp horb)))).mul (hvk.fst.pow_const 2))
    exact measurable_matApp_pair (measurable_cocycleStep A d ((k + 1 : ℕ) : ℤ) 0) (hsc.prodMk measurable_const)
  have hsum : ∀ z, Summable (fun k : ℕ => norm2 (if z ∈ scheduleRegSet A d then jetQuadTerm A d z (scheduleYSel A d z) k else (0, 0))) := fun z => by
    by_cases hz : z ∈ scheduleRegSet A d
    · simp only [hz, ↓reduceIte]
      obtain ⟨B₀, η, ε, hB₀, hη, hε, _, hang, hcon⟩ := pointwise_jet_bounds_of_reg hz
      have hsum_u := (norm2_jetQuadCoeff_le hz hB₀ hη hε (by linarith) hang (fun k => by
        simpa [orbitAt_zero] using hcon 0 k (Nat.zero_le k))).1
      rcases unitS_eq_or_neg_scheduleYSel hz with hpos | hneg
      · rwa [← hpos]
      · refine hsum_u.congr fun k => ?_
        rw [hneg, show -scheduleYSel A d z = (-1 : ℝ) • scheduleYSel A d z by simp, jetQuadTerm_smul]; norm_num
    · simp only [hz, ↓reduceIte, norm2, normSq2]; simp
  have h1 := (measurable_tsum_nat_real (fun k => (hterm k).fst) fun z =>
    Summable.of_norm ((hsum z).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [Real.norm_eq_abs]; exact abs_fst_le_norm2 _)).neg
  have h2 := (measurable_tsum_nat_real (fun k => (hterm k).snd) fun z =>
    Summable.of_norm ((hsum z).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [Real.norm_eq_abs]; exact abs_snd_le_norm2 _)).neg
  have heq : (fun z => if z ∈ scheduleRegSet A d then jetQuadCoeff A d z (scheduleYSel A d z) else (0, 0)) =
      fun z => (-(∑' k : ℕ, (if z ∈ scheduleRegSet A d then jetQuadTerm A d z (scheduleYSel A d z) k else (0, 0)).1),
                -(∑' k : ℕ, (if z ∈ scheduleRegSet A d then jetQuadTerm A d z (scheduleYSel A d z) k else (0, 0)).2)) :=
    funext fun z => by by_cases hz : z ∈ scheduleRegSet A d <;> simp [hz, jetQuadCoeff]
  rw [heq]; exact h1.prodMk h2

lemma measurable_jetCubCoeff_reg (A : ℝ) (d : SineSchedule) :
    Measurable (fun z => if z ∈ scheduleRegSet A d then jetCubCoeff A d z (scheduleYSel A d z) else (0, 0)) := by
  let Qreg : (Fin d.period × RadianTorus) → ℝ × ℝ :=
    fun z => if z ∈ scheduleRegSet A d then jetQuadCoeff A d z (scheduleYSel A d z) else (0, 0)
  have hQreg_meas : Measurable Qreg := measurable_jetQuadCoeff_reg A d
  let termM : ℕ → (Fin d.period × RadianTorus) → ℝ × ℝ := fun k z =>
    if z ∈ scheduleRegSet A d then
      let zk := orbitAt A d z (k : ℤ)
      let vk := matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z)
      let Qk := normSq2 vk • Qreg zk
      matApp (cocycleStep A d z ((k + 1 : ℕ) : ℤ) 0)
        (-(A * d.entry zk.1.val * (sineRad zk.2.1 * vk.1 * Qk.1 + (1 / 6 : ℝ) * cosRad zk.2.1 * vk.1 ^ 3)), 0)
    else (0, 0)
  have hterm_eq : ∀ k z, termM k z = if z ∈ scheduleRegSet A d then jetCubTerm A d z (scheduleYSel A d z) k else (0, 0) := fun k z => by
    by_cases hz : z ∈ scheduleRegSet A d
    · simp only [termM, hz, ↓reduceIte, jetCubTerm, Qreg, scheduleRegSet_orbitAt hz (k : ℤ)]
      congr 2
      have hzk_reg := scheduleRegSet_orbitAt hz (k : ℤ)
      have hsk_ne : unitS A d (orbitAt A d z (k : ℤ)) ≠ 0 := fun h0 => by
        have := (unitU_unitS_spec hzk_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
      obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hsk_ne (cocycleStep_unitS_collinear hz 0 (k : ℤ))
      rw [orbitAt_zero] at hc
      have hv_unit : ∃ α : ℝ, matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z) =
          α • scheduleYSel A d (orbitAt A d z (k : ℤ)) := by
        rcases unitS_eq_or_neg_scheduleYSel hz with hz1 | hz2 <;>
          rcases unitS_eq_or_neg_scheduleYSel hzk_reg with hk1 | hk2
        · exact ⟨c, by rw [← hz1, ← hk1, hc]⟩
        · exact ⟨-c, by rw [← hz1, hc, hk2, smul_neg, neg_smul]⟩
        · have hz2' : scheduleYSel A d z = (-1 : ℝ) • unitS A d z := by rw [hz2]; simp
          exact ⟨-c, by rw [hz2', matApp_smul, hc, ← hk1, smul_smul]; simp⟩
        · have hz2' : scheduleYSel A d z = (-1 : ℝ) • unitS A d z := by rw [hz2]; simp
          exact ⟨c, by rw [hz2', matApp_smul, hc, hk2]; simp [smul_smul]⟩
      obtain ⟨α, hα⟩ := hv_unit
      have hQ_eq : jetQuadCoeff A d (orbitAt A d z (k : ℤ)) (matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z)) =
          normSq2 (matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z)) •
            jetQuadCoeff A d (orbitAt A d z (k : ℤ)) (scheduleYSel A d (orbitAt A d z (k : ℤ))) := by
        rw [hα, jetQuadCoeff_smul]
        have hnsq : normSq2 (α • scheduleYSel A d (orbitAt A d z (k : ℤ))) = α ^ 2 := by
          have := normSq2_scheduleYSel A d (orbitAt A d z (k : ℤ))
          unfold normSq2 at this ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          calc _ = α ^ 2 * ((scheduleYSel A d (orbitAt A d z (k : ℤ))).1 ^ 2 +
                (scheduleYSel A d (orbitAt A d z (k : ℤ))).2 ^ 2) := by ring
            _ = α ^ 2 := by rw [this, mul_one]
        rw [hnsq]
      rw [hQ_eq]
    · simp only [termM, hz, ↓reduceIte]
  have hterm_meas : ∀ k, Measurable (termM k) := fun k => by
    refine Measurable.ite (measurableSet_scheduleRegSet A d) ?_ measurable_const
    have horb := measurable_orbitAt A d (k : ℤ)
    have hvk := measurable_matApp_pair (measurable_cocycleStep A d 0 (k : ℤ)) (measurable_scheduleYSel A d)
    have hnsq : Measurable (fun z => normSq2 (matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z))) :=
      (hvk.fst.pow_const 2).add (hvk.snd.pow_const 2)
    have hQk1 : Measurable (fun z => (normSq2 (matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z)) •
        Qreg (orbitAt A d z (k : ℤ))).1) := hnsq.mul (hQreg_meas.comp horb).fst
    have hsc : Measurable (fun z => -(A * d.entry (orbitAt A d z (k : ℤ)).1.val *
        (sineRad (orbitAt A d z (k : ℤ)).2.1 * (matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z)).1 *
          (normSq2 (matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z)) • Qreg (orbitAt A d z (k : ℤ))).1 +
          (1 / 6 : ℝ) * cosRad (orbitAt A d z (k : ℤ)).2.1 *
          (matApp (cocycleStep A d z 0 (k : ℤ)) (scheduleYSel A d z)).1 ^ 3))) :=
      ((measurable_const.mul ((measurable_of_finite (fun i : Fin d.period => d.entry i.val)).comp (measurable_fst.comp horb))).mul
        ((((measurable_sineRad.comp (measurable_fst.comp (measurable_snd.comp horb))).mul hvk.fst).mul hQk1).add
          ((measurable_const.mul (measurable_cosRad.comp (measurable_fst.comp (measurable_snd.comp horb)))).mul (hvk.fst.pow_const 3)))).neg
    exact measurable_matApp_pair (measurable_cocycleStep A d ((k + 1 : ℕ) : ℤ) 0) (hsc.prodMk measurable_const)
  have hsum : ∀ z, Summable (fun k : ℕ => norm2 (termM k z)) := fun z => by
    simp_rw [hterm_eq]
    by_cases hz : z ∈ scheduleRegSet A d
    · simp only [hz, ↓reduceIte]
      obtain ⟨B₀, η, ε, hB₀, hη, hε, hεη, hang, hcon⟩ := pointwise_jet_bounds_of_reg hz
      have hsum_u := (norm2_jetCubCoeff_le hz hB₀ hη hε hεη hang hcon).1
      rcases unitS_eq_or_neg_scheduleYSel hz with hpos | hneg
      · rwa [← hpos]
      · refine hsum_u.congr fun k => ?_
        rw [hneg, show -scheduleYSel A d z = (-1 : ℝ) • scheduleYSel A d z by simp, jetCubTerm_smul, norm2_smul']; norm_num
    · simp only [hz, ↓reduceIte, norm2, normSq2]; simp
  have h1 := (measurable_tsum_nat_real (fun k => (hterm_meas k).fst) fun z =>
    Summable.of_norm ((hsum z).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [Real.norm_eq_abs]; exact abs_fst_le_norm2 _)).neg
  have h2 := (measurable_tsum_nat_real (fun k => (hterm_meas k).snd) fun z =>
    Summable.of_norm ((hsum z).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [Real.norm_eq_abs]; exact abs_snd_le_norm2 _)).neg
  have heq : (fun z => if z ∈ scheduleRegSet A d then jetCubCoeff A d z (scheduleYSel A d z) else (0, 0)) =
      fun z => (-(∑' k : ℕ, (termM k z).1), -(∑' k : ℕ, (termM k z).2)) :=
    funext fun z => by simp_rw [hterm_eq]; by_cases hz : z ∈ scheduleRegSet A d <;> simp [hz, jetCubCoeff]
  rw [heq]; exact h1.prodMk h2

end SmallParameterStandardMap.Rigidity.R09
