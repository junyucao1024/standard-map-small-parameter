module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3a1_MatrixAndRegular

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3b2a): Regular Growth Bounds & Forward-Tail Unstable Gronwall

Provides:
1. `regular_unit_growth_bounds`: uniform two-sided exponential growth/decay bands for
   `matApp (cocycleStep A d z 0 k) (unitU A d z)` and `(unitS A d z)`.
2. Elementary tail helpers (`exists_max_of_tendsto_zero`, `geom_Ico_sum_le`, `nat_mul_exp_le`,
   `det2_le_norm2_mul`, `orbitAt_nat_fst_eq`).
3. `tail_unstable_gronwall`: uniform-in-`w` Gronwall upper bound `norm2 u_k ≤ C_ub * norm2 e_k`
   and exponential decay of `|det2 e_k u_k| * (norm2 y_k / norm2 e_k)` along any forward-shadowing
   orbit `w`.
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

/-! ### 1. Elementary helpers (regular growth bounds, geometric tail, vanishing sequence max) -/

lemma regular_unit_growth_bounds {A : ℝ} {d : SineSchedule} {z : Fin d.period × RadianTorus}
    (hz : z ∈ scheduleRegSet A d) {η : ℝ} (hη : 0 < η) :
    let χ := Classical.choose (unitU_unitS_spec hz).2.2.2
    0 < χ ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ,
      K⁻¹ * Real.exp ((χ - η) * (k : ℝ)) ≤ norm2 (matApp (cocycleStep A d z 0 k) (unitU A d z)) ∧
      norm2 (matApp (cocycleStep A d z 0 k) (unitU A d z)) ≤ K * Real.exp ((χ + η) * (k : ℝ)) ∧
      K⁻¹ * Real.exp (-(χ + η) * (k : ℝ)) ≤ norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z)) ∧
      norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z)) ≤ K * Real.exp (-(χ - η) * (k : ℝ)) := by
  have hspec := unitU_unitS_spec hz
  set χ := Classical.choose hspec.2.2.2
  have hreg : IsScheduleRegular A d z (unitU A d z) (unitS A d z) χ := Classical.choose_spec hspec.2.2.2
  have hpos_vec : ∀ k : ℕ,
      0 < norm2 (matApp (cocycleStep A d z 0 k) (unitU A d z)) ∧
      0 < norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z)) := fun k => by
    have hdet := det2_matApp_eq (cocycleStep A d z 0 k) (unitU A d z) (unitS A d z)
    rw [cocycleStep_det_one, one_mul] at hdet
    have hne : det2 (matApp (cocycleStep A d z 0 k) (unitU A d z))
        (matApp (cocycleStep A d z 0 k) (unitS A d z)) ≠ 0 := by rw [hdet]; exact hspec.2.2.1
    constructor
    · refine lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm fun h0 => hne ?_)
      rw [(norm2_eq_zero_iff' _).mp h0]; simp [det2]
    · refine lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm fun h0 => hne ?_)
      rw [(norm2_eq_zero_iff' _).mp h0]; simp [det2]
  have hband : ∀ (f : ℕ → ℝ) (L : ℝ), (∀ k, 0 < f k) →
      Tendsto (fun k : ℕ => Real.log (f k) / (k : ℝ)) atTop (𝓝 L) →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, K⁻¹ * Real.exp ((L - η) * (k : ℝ)) ≤ f k ∧ f k ≤ K * Real.exp ((L + η) * (k : ℝ)) := by
    intro f L hf hlim
    have hev := ((hlim.eventually (lt_mem_nhds (show L - η < L by linarith only [hη]))).and
      (hlim.eventually (gt_mem_nhds (show L < L + η by linarith only [hη])))).and (eventually_ge_atTop (1 : ℕ))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    set K : ℝ := 1 + ∑ j ∈ Finset.range N₀,
      (f j * Real.exp (-(L + η) * (j : ℝ)) + (f j)⁻¹ * Real.exp ((L - η) * (j : ℝ)))
    have hK1 : 1 ≤ K := by
      have : 0 ≤ ∑ j ∈ Finset.range N₀,
          (f j * Real.exp (-(L + η) * (j : ℝ)) + (f j)⁻¹ * Real.exp ((L - η) * (j : ℝ))) :=
        Finset.sum_nonneg fun j _ => by have := hf j; positivity
      dsimp only [K]; linarith
    refine ⟨K, hK1, fun k => ?_⟩
    by_cases hk : k < N₀
    · have hs := Finset.single_le_sum
        (f := fun j => f j * Real.exp (-(L + η) * (j : ℝ)) + (f j)⁻¹ * Real.exp ((L - η) * (j : ℝ)))
        (fun j _ => by have := hf j; positivity) (Finset.mem_range.mpr hk)
      have hfk := hf k
      have h1 : f k * Real.exp (-(L + η) * (k : ℝ)) ≤ K := by
        dsimp only [K]; linarith [mul_pos (inv_pos.mpr hfk) (Real.exp_pos ((L - η) * (k : ℝ)))]
      have h2 : (f k)⁻¹ * Real.exp ((L - η) * (k : ℝ)) ≤ K := by
        dsimp only [K]; linarith [mul_pos hfk (Real.exp_pos (-(L + η) * (k : ℝ)))]
      constructor
      · have h3 : Real.exp ((L - η) * (k : ℝ)) ≤ K * f k := by
          have := mul_le_mul_of_nonneg_right h2 hfk.le
          rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ hfk.ne', one_mul] at this
          linarith only [this]
        exact (inv_mul_le_iff₀ (by linarith only [hK1])).mpr (by linarith only [h3])
      · have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((L + η) * (k : ℝ))).le
        rw [mul_assoc, ← Real.exp_add, show -(L + η) * (k : ℝ) + (L + η) * (k : ℝ) = 0 by ring,
          Real.exp_zero, mul_one] at h3
        exact h3
    · obtain ⟨⟨hlo, hhi⟩, hk1⟩ := hN₀ k (not_lt.mp hk)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (L - η) * (k : ℝ) < Real.log (f k) := (lt_div_iff₀ hk_pos).mp hlo
      have h2 : Real.log (f k) < (L + η) * (k : ℝ) := (div_lt_iff₀ hk_pos).mp hhi
      have hlo' : Real.exp ((L - η) * (k : ℝ)) ≤ f k := by
        rw [← Real.exp_log (hf k)]; exact Real.exp_le_exp.mpr h1.le
      have hhi' : f k ≤ Real.exp ((L + η) * (k : ℝ)) := by
        rw [← Real.exp_log (hf k)]; exact Real.exp_le_exp.mpr h2.le
      have hKinv : K⁻¹ ≤ 1 := (inv_le_one₀ (by linarith only [hK1])).mpr hK1
      exact ⟨(mul_le_of_le_one_left (Real.exp_nonneg _) hKinv).trans hlo',
        hhi'.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hK1)⟩
  obtain ⟨Ku, hKu1, hKu⟩ := hband (fun k => norm2 (matApp (cocycleStep A d z 0 k) (unitU A d z))) χ
    (fun k => (hpos_vec k).1) (by simpa [cocycleStep, orbitAt_zero] using hreg.2.2.1)
  obtain ⟨Ks, hKs1, hKs⟩ := hband (fun k => norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z))) (-χ)
    (fun k => (hpos_vec k).2) (by simpa [cocycleStep, orbitAt_zero] using hreg.2.2.2.1)
  set K := max Ku Ks
  have hK1 : 1 ≤ K := hKu1.trans (le_max_left _ _)
  have hKu_inv : K⁻¹ ≤ Ku⁻¹ := inv_anti₀ (by linarith only [hKu1]) (le_max_left _ _)
  have hKs_inv : K⁻¹ ≤ Ks⁻¹ := inv_anti₀ (by linarith only [hKs1]) (le_max_right _ _)
  refine ⟨hreg.1, K, hK1, fun k => ?_⟩
  refine ⟨(mul_le_mul_of_nonneg_right hKu_inv (Real.exp_nonneg _)).trans (hKu k).1,
    (hKu k).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)), ?_, ?_⟩
  · have h := (hKs k).1
    rw [show -χ - η = -(χ + η) by ring] at h
    exact (mul_le_mul_of_nonneg_right hKs_inv (Real.exp_nonneg _)).trans h
  · have h := (hKs k).2
    rw [show -χ + η = -(χ - η) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

lemma exists_max_of_tendsto_zero {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hlim : Tendsto f atTop (𝓝 0)) (k₀ : ℕ) :
    ∃ k_star : ℕ, k₀ ≤ k_star ∧ ∀ k : ℕ, k₀ ≤ k → f k ≤ f k_star := by
  by_cases hall : ∀ k ≥ k₀, f k = 0
  · exact ⟨k₀, le_rfl, fun k hk => by rw [hall k hk, hall k₀ le_rfl]⟩
  · push Not at hall
    obtain ⟨r₀, hr₀, hfr₀_ne⟩ := hall
    have hfr₀_pos : 0 < f r₀ := lt_of_le_of_ne (hf r₀) (Ne.symm hfr₀_ne)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hfr₀_pos))
    set B := max r₀ R
    have hne : (Finset.Icc k₀ B).Nonempty := ⟨r₀, Finset.mem_Icc.mpr ⟨hr₀, le_max_left _ _⟩⟩
    obtain ⟨k_star, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.Icc k₀ B) f hne
    refine ⟨k_star, (Finset.mem_Icc.mp hk_mem).1, fun k hk => ?_⟩
    by_cases hle : k ≤ B
    · exact hk_max k (Finset.mem_Icc.mpr ⟨hk, hle⟩)
    · have hgt : R ≤ k := le_trans (le_max_right r₀ R) (by omega)
      have h1 : f k < f r₀ := hR k hgt
      have h2 : f r₀ ≤ f k_star := hk_max r₀ (Finset.mem_Icc.mpr ⟨hr₀, le_max_left _ _⟩)
      linarith only [h1, h2]

lemma geom_Ico_sum_le {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    ∑ r ∈ Finset.Ico a b, Real.exp (-c * (r : ℝ)) ≤ Real.exp (-c * (a : ℝ)) / (1 - Real.exp (-c)) := by
  have hr_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hden : 0 < 1 - Real.exp (-c) := by linarith only [hr_lt1]
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty_of_le hab, Finset.sum_empty]; positivity
  · have hshift : ∑ r ∈ Finset.Ico a b, Real.exp (-c * (r : ℝ)) =
        Real.exp (-c * (a : ℝ)) * ∑ j ∈ Finset.range (b - a), (Real.exp (-c)) ^ j := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hshift, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [geom_sum_eq hr_lt1.ne]
    have hrew : ((Real.exp (-c)) ^ (b - a) - 1) / (Real.exp (-c) - 1) =
        (1 - (Real.exp (-c)) ^ (b - a)) * (1 - Real.exp (-c))⁻¹ := by
      have h1 : Real.exp (-c) - 1 = -(1 - Real.exp (-c)) := by ring
      rw [h1, div_neg, ← neg_div, neg_sub, div_eq_mul_inv]
    rw [hrew]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (by linarith [pow_nonneg (Real.exp_nonneg (-c)) (b - a)])

lemma nat_mul_exp_le {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (k : ℝ) * Real.exp (-α * (k : ℝ)) ≤ (α / 2)⁻¹ * Real.exp (-(α / 2) * (k : ℝ)) := by
  have h1 : (α / 2) * (k : ℝ) ≤ Real.exp ((α / 2) * (k : ℝ)) :=
    le_trans (by linarith) (Real.add_one_le_exp ((α / 2) * (k : ℝ)))
  have h2 : (k : ℝ) ≤ (α / 2)⁻¹ * Real.exp ((α / 2) * (k : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (half_pos hα).le)
    rw [← mul_assoc, inv_mul_cancel₀ (half_pos hα).ne', one_mul] at this; exact this
  calc (k : ℝ) * Real.exp (-α * (k : ℝ))
      ≤ ((α / 2)⁻¹ * Real.exp ((α / 2) * (k : ℝ))) * Real.exp (-α * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (α / 2)⁻¹ * Real.exp (-(α / 2) * (k : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma det2_le_norm2_mul (a b : ℝ × ℝ) : |det2 a b| ≤ norm2 a * norm2 b := by
  have hsq : (det2 a b) ^ 2 ≤ normSq2 a * normSq2 b := by
    unfold det2 normSq2; nlinarith [sq_nonneg (a.1 * b.1 + a.2 * b.2)]
  rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul (by unfold normSq2; positivity)]
  exact Real.sqrt_le_sqrt hsq

lemma orbitAt_nat_fst_eq (A : ℝ) (d : SineSchedule) {w z : Fin d.period × RadianTorus}
    (hsh : w.1 = z.1) (k : ℕ) : (orbitAt A d w k).1 = (orbitAt A d z k).1 := by
  rw [orbitAt_nat, orbitAt_nat]
  induction k with
  | zero => exact hsh
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp only [scheduleMap]; exact Fin.ext (by simp [ih])

/-! ### 2. Forward-tail unstable Gronwall & `β_k^u` decay -/

theorem tail_unstable_gronwall {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {C_sh β_sh : ℝ} (hCsh : 0 < C_sh) (hβsh : 0 < β_sh) :
    let χ_z := Classical.choose (unitU_unitS_spec hz).2.2.2
    ∃ C_ub C_βu : ℝ, 0 < C_ub ∧ 0 < C_βu ∧
      ∀ {w : Fin d.period × RadianTorus}, w.1 = z.1 →
        (∀ k : ℕ, dist ((scheduleMap A d)^[k] w).2 ((scheduleMap A d)^[k] z).2 ≤
          C_sh * Real.exp (-β_sh * (k : ℝ))) →
        ∀ k : ℕ,
          let e_k := matApp (cocycleStep A d z 0 k) (unitU A d z)
          let y_k := matApp (cocycleStep A d z 0 k) (unitS A d z)
          let u_k := matApp (cocycleStep A d w 0 k) (unitU A d w)
          norm2 u_k ≤ C_ub * norm2 e_k ∧
          |det2 e_k u_k| * (norm2 y_k / norm2 e_k) ≤
            C_βu * Real.exp (-(min (χ_z / 2) (β_sh / 4)) * (k : ℝ)) := by
  set e₀ := unitU A d z
  set y₀ := unitS A d z
  have hz_spec := unitU_unitS_spec hz
  have hdet0_ne : det2 e₀ y₀ ≠ 0 := hz_spec.2.2.1
  have hdet0_pos : 0 < |det2 e₀ y₀| := abs_pos.mpr hdet0_ne
  set D₀ : ℝ := |det2 e₀ y₀|⁻¹
  have hD₀_pos : 0 < D₀ := inv_pos.mpr hdet0_pos
  set e_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d z 0 k) e₀
  set y_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d z 0 k) y₀
  have hdet_ek_yk : ∀ k : ℕ, det2 (e_k k) (y_k k) = det2 e₀ y₀ := fun k => by
    dsimp only [e_k, y_k]; rw [det2_matApp_eq, cocycleStep_det_one, one_mul]
  set C_M : ℝ := |A| * scheduleMaxK d * C_sh + 1
  have hCM_pos : 0 < C_M := by have := one_le_scheduleMaxK d; positivity
  set χ_z := Classical.choose hz_spec.2.2.2
  have hχz_pos : 0 < χ_z := (Classical.choose_spec hz_spec.2.2.2).1
  set η₁ : ℝ := min (χ_z / 8) (β_sh / 8)
  have hη1_pos : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hη1_χ : η₁ ≤ χ_z / 8 := min_le_left _ _
  have hη1_β : η₁ ≤ β_sh / 8 := min_le_right _ _
  obtain ⟨_, K₁, hK1_ge1, hK1⟩ := regular_unit_growth_bounds hz hη1_pos
  have hK1_pos : 0 < K₁ := by linarith only [hK1_ge1]
  have hM_step : ∀ {w : Fin d.period × RadianTorus}, w.1 = z.1 →
      (∀ k : ℕ, dist ((scheduleMap A d)^[k] w).2 ((scheduleMap A d)^[k] z).2 ≤
        C_sh * Real.exp (-β_sh * (k : ℝ))) →
      ∀ r : ℕ, matNorm2 (scheduleDerivMat A d (orbitAt A d w r) - scheduleDerivMat A d (orbitAt A d z r)) ≤
        C_M * Real.exp (-β_sh * (r : ℝ)) := fun {w} hsh hshad r => by
    have h1 := matNorm2_scheduleDerivMat_sub_le A d (orbitAt_nat_fst_eq A d hsh r)
    rw [orbitAt_nat, orbitAt_nat] at h1
    refine h1.trans ?_
    calc |A| * scheduleMaxK d * dist ((scheduleMap A d)^[r] w).2 ((scheduleMap A d)^[r] z).2
        ≤ |A| * scheduleMaxK d * (C_sh * Real.exp (-β_sh * (r : ℝ))) :=
          mul_le_mul_of_nonneg_left (hshad r) (by have := one_le_scheduleMaxK d; positivity)
      _ = (|A| * scheduleMaxK d * C_sh) * Real.exp (-β_sh * (r : ℝ)) := by ring
      _ ≤ C_M * Real.exp (-β_sh * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_M]; linarith) (Real.exp_nonneg _)
  set E₁ : ℝ := Real.exp (χ_z + η₁)
  set C_gr : ℝ := D₀ * C_M * (K₁ ^ 2 + K₁ ^ 4 * E₁)
  set C_init : ℝ := D₀ * (1 + K₁ ^ 2)
  set C_ub : ℝ := C_init * Real.exp (C_gr / (1 - Real.exp (-(β_sh / 2))))
  set γ₀ : ℝ := min χ_z (β_sh / 2)
  have hγ0_pos : 0 < γ₀ := lt_min hχz_pos (half_pos hβsh)
  set C_βu : ℝ := K₁ ^ 2 + C_M * K₁ ^ 4 * E₁ * C_ub * (γ₀ / 2)⁻¹ + 1
  have hCgr_nn : 0 ≤ C_gr := by positivity
  have hCinit_pos : 0 < C_init := by positivity
  have hCub_pos : 0 < C_ub := by positivity
  have hCβu_pos : 0 < C_βu := by positivity
  refine ⟨C_ub, C_βu, hCub_pos, hCβu_pos, fun {w} hsh hshad => ?_⟩
  set u_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d w 0 k) (unitU A d w)
  have hu_rec : ∀ r : ℕ, u_k (r + 1) = matApp (scheduleDerivMat A d (orbitAt A d w r)) (u_k r) := fun r => by
    dsimp only [u_k]; rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right, matApp_mul_eq']
  have he_rec : ∀ r : ℕ, e_k (r + 1) = matApp (scheduleDerivMat A d (orbitAt A d z r)) (e_k r) := fun r => by
    dsimp only [e_k]; rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right, matApp_mul_eq']
  have hy_rec : ∀ r : ℕ, y_k (r + 1) = matApp (scheduleDerivMat A d (orbitAt A d z r)) (y_k r) := fun r => by
    dsimp only [y_k]; rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right, matApp_mul_eq']
  have hMz_det : ∀ r : ℕ, (scheduleDerivMat A d (orbitAt A d z r)).det = 1 := fun r => by
    unfold scheduleDerivMat; simp [Matrix.det_fin_two]
  have hvoc_y := variation_of_constants_det2 (Mz := fun r => scheduleDerivMat A d (orbitAt A d z r))
    (Mw := fun r => scheduleDerivMat A d (orbitAt A d w r)) hMz_det hu_rec hy_rec
  have hvoc_e := variation_of_constants_det2 (Mz := fun r => scheduleDerivMat A d (orbitAt A d z r))
    (Mw := fun r => scheduleDerivMat A d (orbitAt A d w r)) hMz_det hu_rec he_rec
  have he_pos : ∀ k : ℕ, 0 < norm2 (e_k k) := fun k =>
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hK1_pos) (Real.exp_pos _)) (hK1 k).1
  have hu0_le1 : norm2 (u_k 0) ≤ 1 := by
    dsimp only [u_k]; rw [Nat.cast_zero, cocycleStep_self, matApp_one]
    by_cases hw : w ∈ scheduleRegSet A d
    · exact (unitU_unitS_spec hw).1.le
    · unfold unitU; simp only [hw, ↓reduceDIte]; unfold norm2 normSq2; norm_num
  set a : ℕ → ℝ := fun k => norm2 (u_k k) / norm2 (e_k k)
  have ha_nn : ∀ k, 0 ≤ a k := fun k => div_nonneg (norm2_nonneg' _) (he_pos k).le
  have hα_bd : ∀ k : ℕ, |det2 (u_k k) (y_k k)| ≤
      1 + ∑ r ∈ Finset.range k, C_M * K₁ ^ 2 * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r := fun k => by
    rw [hvoc_y k]
    have h0 : |det2 (u_k 0) (y_k 0)| ≤ 1 := by
      have hy0 : norm2 (y_k 0) = 1 := by dsimp only [y_k]; rw [Nat.cast_zero, cocycleStep_self, matApp_one]; exact hz_spec.2.1
      calc |det2 (u_k 0) (y_k 0)| ≤ norm2 (u_k 0) * norm2 (y_k 0) := det2_le_norm2_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hu0_le1 hy0.le (norm2_nonneg' _) zero_le_one
        _ = 1 := mul_one _
    refine (abs_add_le _ _).trans (add_le_add h0 ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)))
    have h1 : |det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) - scheduleDerivMat A d (orbitAt A d z r)) (u_k r))
        (y_k (r + 1))| ≤ C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (u_k r) * norm2 (y_k (r + 1)) := by
      calc _ ≤ norm2 (matApp _ (u_k r)) * norm2 (y_k (r + 1)) := det2_le_norm2_mul _ _
        _ ≤ (matNorm2 _ * norm2 (u_k r)) * norm2 (y_k (r + 1)) :=
            mul_le_mul_of_nonneg_right (norm2_matApp_le _ _) (norm2_nonneg' _)
        _ ≤ (C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (u_k r)) * norm2 (y_k (r + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM_step hsh hshad r) (norm2_nonneg' _)) (norm2_nonneg' _)
    have hur : norm2 (u_k r) = a r * norm2 (e_k r) := by dsimp only [a]; rw [div_mul_cancel₀ _ (he_pos r).ne']
    have hprod : norm2 (e_k r) * norm2 (y_k (r + 1)) ≤ K₁ ^ 2 * Real.exp (2 * η₁ * (r : ℝ)) := by
      calc norm2 (e_k r) * norm2 (y_k (r + 1))
          ≤ (K₁ * Real.exp ((χ_z + η₁) * (r : ℝ))) * (K₁ * Real.exp (-(χ_z - η₁) * ((r + 1 : ℕ) : ℝ))) :=
            mul_le_mul (hK1 r).2.1 (hK1 (r + 1)).2.2.2 (norm2_nonneg' _) (by positivity)
        _ = K₁ ^ 2 * (Real.exp ((χ_z + η₁) * (r : ℝ)) * Real.exp (-(χ_z - η₁) * ((r + 1 : ℕ) : ℝ))) := by ring
        _ = K₁ ^ 2 * Real.exp ((χ_z + η₁) * (r : ℝ) + -(χ_z - η₁) * ((r + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]
        _ ≤ K₁ ^ 2 * Real.exp (2 * η₁ * (r : ℝ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            push_cast; linarith only [hχz_pos, hη1_χ])) (by positivity)
    have hexp : Real.exp (-β_sh * (r : ℝ)) * Real.exp (2 * η₁ * (r : ℝ)) ≤ Real.exp (-(β_sh / 2) * (r : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hβsh, hη1_β, Nat.cast_nonneg (α := ℝ) r])
    calc _ ≤ C_M * Real.exp (-β_sh * (r : ℝ)) * (a r * norm2 (e_k r)) * norm2 (y_k (r + 1)) := by rwa [← hur]
      _ = C_M * Real.exp (-β_sh * (r : ℝ)) * (norm2 (e_k r) * norm2 (y_k (r + 1))) * a r := by ring
      _ ≤ C_M * Real.exp (-β_sh * (r : ℝ)) * (K₁ ^ 2 * Real.exp (2 * η₁ * (r : ℝ))) * a r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) (ha_nn r)
      _ = C_M * K₁ ^ 2 * (Real.exp (-β_sh * (r : ℝ)) * Real.exp (2 * η₁ * (r : ℝ))) * a r := by ring
      _ ≤ C_M * K₁ ^ 2 * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (ha_nn r)
  have hβ_bd : ∀ k : ℕ, |det2 (e_k k) (u_k k)| * (norm2 (y_k k) / norm2 (e_k k)) ≤
      K₁ ^ 2 * Real.exp (-χ_z * (k : ℝ)) +
      ∑ r ∈ Finset.range k, C_M * K₁ ^ 4 * E₁ * Real.exp (-χ_z * ((k - r : ℕ) : ℝ) - (β_sh / 2) * (r : ℝ)) * a r := fun k => by
    have hsw : |det2 (e_k k) (u_k k)| = |det2 (u_k k) (e_k k)| := by
      rw [show det2 (e_k k) (u_k k) = -det2 (u_k k) (e_k k) by unfold det2; ring, abs_neg]
    rw [hsw, hvoc_e k]
    have h0 : |det2 (u_k 0) (e_k 0)| ≤ 1 := by
      have he0 : norm2 (e_k 0) = 1 := by dsimp only [e_k]; rw [Nat.cast_zero, cocycleStep_self, matApp_one]; exact hz_spec.1
      calc |det2 (u_k 0) (e_k 0)| ≤ norm2 (u_k 0) * norm2 (e_k 0) := det2_le_norm2_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hu0_le1 he0.le (norm2_nonneg' _) zero_le_one
        _ = 1 := mul_one _
    have hrat_k : norm2 (y_k k) / norm2 (e_k k) ≤ K₁ ^ 2 * Real.exp (-2 * (χ_z - η₁) * (k : ℝ)) := by
      have hlo := (hK1 k).1; have hhi := (hK1 k).2.2.2
      have hinv : (norm2 (e_k k))⁻¹ ≤ K₁ * Real.exp (-(χ_z - η₁) * (k : ℝ)) := by
        have h1 := inv_anti₀ (mul_pos (inv_pos.mpr hK1_pos) (Real.exp_pos _)) hlo
        rw [mul_inv, inv_inv, ← Real.exp_neg] at h1
        exact h1.trans_eq (by congr 2; ring)
      rw [div_eq_mul_inv]
      calc norm2 (y_k k) * (norm2 (e_k k))⁻¹
          ≤ (K₁ * Real.exp (-(χ_z - η₁) * (k : ℝ))) * (K₁ * Real.exp (-(χ_z - η₁) * (k : ℝ))) :=
            mul_le_mul hhi hinv (inv_nonneg.mpr (he_pos k).le) (by positivity)
        _ = K₁ ^ 2 * (Real.exp (-(χ_z - η₁) * (k : ℝ)) * Real.exp (-(χ_z - η₁) * (k : ℝ))) := by ring
        _ = K₁ ^ 2 * Real.exp (-2 * (χ_z - η₁) * (k : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
    have hrat_nn : 0 ≤ norm2 (y_k k) / norm2 (e_k k) := div_nonneg (norm2_nonneg' _) (he_pos k).le
    have hsum_le : |det2 (u_k 0) (e_k 0) + ∑ r ∈ Finset.range k,
          det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
            scheduleDerivMat A d (orbitAt A d z r)) (u_k r)) (e_k (r + 1))| * (norm2 (y_k k) / norm2 (e_k k)) ≤
        1 * (norm2 (y_k k) / norm2 (e_k k)) +
        ∑ r ∈ Finset.range k, |det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
          scheduleDerivMat A d (orbitAt A d z r)) (u_k r)) (e_k (r + 1))| * (norm2 (y_k k) / norm2 (e_k k)) := by
      rw [← Finset.sum_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h0 (Finset.abs_sum_le_sum_abs _ _))) hrat_nn
    refine hsum_le.trans (add_le_add ?_ (Finset.sum_le_sum fun r hr => ?_))
    · rw [one_mul]; exact hrat_k.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith only [hχz_pos, hη1_χ, Nat.cast_nonneg (α := ℝ) k])) (by positivity))
    · have hr_lt : r < k := Finset.mem_range.mp hr
      have h1 : |det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) - scheduleDerivMat A d (orbitAt A d z r)) (u_k r))
          (e_k (r + 1))| ≤ C_M * Real.exp (-β_sh * (r : ℝ)) * (a r * norm2 (e_k r)) * norm2 (e_k (r + 1)) := by
        have hur : norm2 (u_k r) = a r * norm2 (e_k r) := by dsimp only [a]; rw [div_mul_cancel₀ _ (he_pos r).ne']
        rw [← hur]
        exact (det2_le_norm2_mul _ _).trans (mul_le_mul_of_nonneg_right
          ((norm2_matApp_le _ _).trans (mul_le_mul_of_nonneg_right (hM_step hsh hshad r) (norm2_nonneg' _)))
          (norm2_nonneg' _))
      have hprod : norm2 (e_k r) * norm2 (e_k (r + 1)) ≤ K₁ ^ 2 * E₁ * Real.exp (2 * (χ_z + η₁) * (r : ℝ)) := by
        calc norm2 (e_k r) * norm2 (e_k (r + 1))
            ≤ (K₁ * Real.exp ((χ_z + η₁) * (r : ℝ))) * (K₁ * Real.exp ((χ_z + η₁) * ((r + 1 : ℕ) : ℝ))) :=
              mul_le_mul (hK1 r).2.1 (hK1 (r + 1)).2.1 (norm2_nonneg' _) (by positivity)
          _ = K₁ ^ 2 * (Real.exp ((χ_z + η₁) * (r : ℝ)) * Real.exp ((χ_z + η₁) * ((r + 1 : ℕ) : ℝ))) := by ring
          _ = K₁ ^ 2 * E₁ * Real.exp (2 * (χ_z + η₁) * (r : ℝ)) := by
              dsimp only [E₁]; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; push_cast; ring
      have hexp : Real.exp (-β_sh * (r : ℝ)) * Real.exp (2 * (χ_z + η₁) * (r : ℝ)) *
          Real.exp (-2 * (χ_z - η₁) * (k : ℝ)) ≤ Real.exp (-χ_z * ((k - r : ℕ) : ℝ) - (β_sh / 2) * (r : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [Nat.cast_sub hr_lt.le]
        have hkr : (0 : ℝ) ≤ (k : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hr_lt.le)
        nlinarith only [hχz_pos, hβsh, hη1_χ, hη1_β, hkr, Nat.cast_nonneg (α := ℝ) r]
      calc _ ≤ (C_M * Real.exp (-β_sh * (r : ℝ)) * (a r * norm2 (e_k r)) * norm2 (e_k (r + 1))) *
              (K₁ ^ 2 * Real.exp (-2 * (χ_z - η₁) * (k : ℝ))) :=
            mul_le_mul h1 hrat_k hrat_nn (by have := ha_nn r; have := (he_pos r).le; have := (he_pos (r + 1)).le; positivity)
        _ = C_M * Real.exp (-β_sh * (r : ℝ)) * (norm2 (e_k r) * norm2 (e_k (r + 1))) *
              K₁ ^ 2 * Real.exp (-2 * (χ_z - η₁) * (k : ℝ)) * a r := by ring
        _ ≤ C_M * Real.exp (-β_sh * (r : ℝ)) * (K₁ ^ 2 * E₁ * Real.exp (2 * (χ_z + η₁) * (r : ℝ))) *
              K₁ ^ 2 * Real.exp (-2 * (χ_z - η₁) * (k : ℝ)) * a r := by
            have hnn : 0 ≤ C_M * Real.exp (-β_sh * (r : ℝ)) := by positivity
            have hnn2 : 0 ≤ K₁ ^ 2 * Real.exp (-2 * (χ_z - η₁) * (k : ℝ)) * a r := by have := ha_nn r; positivity
            nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hnn) hnn2]
        _ = C_M * K₁ ^ 4 * E₁ * (Real.exp (-β_sh * (r : ℝ)) * Real.exp (2 * (χ_z + η₁) * (r : ℝ)) *
              Real.exp (-2 * (χ_z - η₁) * (k : ℝ))) * a r := by ring
        _ ≤ C_M * K₁ ^ 4 * E₁ * Real.exp (-χ_z * ((k - r : ℕ) : ℝ) - (β_sh / 2) * (r : ℝ)) * a r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (ha_nn r)
  have ha_rec : ∀ k : ℕ, a k ≤ C_init + ∑ r ∈ Finset.range k, (C_gr * Real.exp (-(β_sh / 2) * (r : ℝ))) * a r := by
    intro k
    have hdecomp : u_k k = (det2 (u_k k) (y_k k) / det2 e₀ y₀) • e_k k +
        (det2 (e_k k) (u_k k) / det2 e₀ y₀) • y_k k := by
      have h := frame_decomp (show det2 (e_k k) (y_k k) ≠ 0 by rw [hdet_ek_yk]; exact hdet0_ne) (u_k k)
      simpa only [uCoord, sCoord, hdet_ek_yk] using h
    have ha_split : a k ≤ D₀ * |det2 (u_k k) (y_k k)| + D₀ * (|det2 (e_k k) (u_k k)| * (norm2 (y_k k) / norm2 (e_k k))) := by
      have h1 : norm2 (u_k k) ≤ D₀ * |det2 (u_k k) (y_k k)| * norm2 (e_k k) +
          D₀ * |det2 (e_k k) (u_k k)| * norm2 (y_k k) := by
        conv_lhs => rw [hdecomp]
        refine (norm2_add_le' _ _).trans ?_
        rw [norm2_smul', norm2_smul', abs_div, abs_div, div_eq_inv_mul, div_eq_inv_mul]
      dsimp only [a]; rw [div_le_iff₀ (he_pos k)]
      calc norm2 (u_k k) ≤ D₀ * |det2 (u_k k) (y_k k)| * norm2 (e_k k) +
            D₀ * |det2 (e_k k) (u_k k)| * norm2 (y_k k) := h1
        _ = (D₀ * |det2 (u_k k) (y_k k)| + D₀ * (|det2 (e_k k) (u_k k)| * (norm2 (y_k k) / norm2 (e_k k)))) *
            norm2 (e_k k) := by field_simp [(he_pos k).ne']
    have hβ_drop : ∀ r ∈ Finset.range k,
        Real.exp (-χ_z * ((k - r : ℕ) : ℝ) - (β_sh / 2) * (r : ℝ)) ≤ Real.exp (-(β_sh / 2) * (r : ℝ)) := fun r _ =>
      Real.exp_le_exp.mpr (by nlinarith [hχz_pos, Nat.cast_nonneg (α := ℝ) (k - r)])
    have hα' := hα_bd k; have hβ' := hβ_bd k
    have hβ_le : |det2 (e_k k) (u_k k)| * (norm2 (y_k k) / norm2 (e_k k)) ≤
        K₁ ^ 2 + ∑ r ∈ Finset.range k, C_M * K₁ ^ 4 * E₁ * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r := by
      refine hβ'.trans (add_le_add ?_ (Finset.sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ_drop r hr) (by positivity)) (ha_nn r)))
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [hχz_pos, Nat.cast_nonneg (α := ℝ) k]))
    calc a k ≤ D₀ * (1 + ∑ r ∈ Finset.range k, C_M * K₁ ^ 2 * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r) +
            D₀ * (K₁ ^ 2 + ∑ r ∈ Finset.range k, C_M * K₁ ^ 4 * E₁ * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r) :=
          ha_split.trans (add_le_add (mul_le_mul_of_nonneg_left hα' hD₀_pos.le)
            (mul_le_mul_of_nonneg_left hβ_le hD₀_pos.le))
      _ = C_init + ∑ r ∈ Finset.range k, (C_gr * Real.exp (-(β_sh / 2) * (r : ℝ))) * a r := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          have hrearr : D₀ * 1 + (∑ r ∈ Finset.range k, D₀ * (C_M * K₁ ^ 2 * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r)) +
              (D₀ * K₁ ^ 2 + ∑ r ∈ Finset.range k, D₀ * (C_M * K₁ ^ 4 * E₁ * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r)) =
              C_init + ((∑ r ∈ Finset.range k, D₀ * (C_M * K₁ ^ 2 * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r)) +
              ∑ r ∈ Finset.range k, D₀ * (C_M * K₁ ^ 4 * E₁ * Real.exp (-(β_sh / 2) * (r : ℝ)) * a r)) := by
            dsimp only [C_init]; ring
          rw [hrearr, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun r _ => ?_; dsimp only [C_gr]; ring
  have ha_ub : ∀ k : ℕ, a k ≤ C_ub := fun k => by
    have h1 := discrete_gronwall_prod hCinit_pos.le ha_nn (fun r => by positivity) ha_rec k
    have hsum : ∑ r ∈ Finset.range k, C_gr * Real.exp (-(β_sh / 2) * (r : ℝ)) ≤
        C_gr / (1 - Real.exp (-(β_sh / 2))) := by
      rw [← Finset.mul_sum, Finset.range_eq_Ico]
      have hg := geom_Ico_sum_le (half_pos hβsh) 0 k
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero] at hg
      exact (mul_le_mul_of_nonneg_left hg hCgr_nn).trans_eq (mul_one_div _ _)
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hCinit_pos.le)
  intro k
  refine ⟨(div_le_iff₀ (he_pos k)).mp (ha_ub k), ?_⟩
  have hβ' := hβ_bd k
  have hsum_bd : ∑ r ∈ Finset.range k, C_M * K₁ ^ 4 * E₁ *
      Real.exp (-χ_z * ((k - r : ℕ) : ℝ) - (β_sh / 2) * (r : ℝ)) * a r ≤
      C_M * K₁ ^ 4 * E₁ * C_ub * ((k : ℝ) * Real.exp (-γ₀ * (k : ℝ))) := by
    have hterm : ∀ r ∈ Finset.range k,
        C_M * K₁ ^ 4 * E₁ * Real.exp (-χ_z * ((k - r : ℕ) : ℝ) - (β_sh / 2) * (r : ℝ)) * a r ≤
        C_M * K₁ ^ 4 * E₁ * C_ub * Real.exp (-γ₀ * (k : ℝ)) := fun r hr => by
      have hr_lt : r < k := Finset.mem_range.mp hr
      have hexp : Real.exp (-χ_z * ((k - r : ℕ) : ℝ) - (β_sh / 2) * (r : ℝ)) ≤ Real.exp (-γ₀ * (k : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [Nat.cast_sub hr_lt.le]
        have h1 : γ₀ ≤ χ_z := min_le_left _ _
        have h2 : γ₀ ≤ β_sh / 2 := min_le_right _ _
        have hkr : (0 : ℝ) ≤ (k : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hr_lt.le)
        nlinarith only [h1, h2, hkr, Nat.cast_nonneg (α := ℝ) r]
      calc _ ≤ C_M * K₁ ^ 4 * E₁ * Real.exp (-γ₀ * (k : ℝ)) * C_ub :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (ha_ub r) (ha_nn r) (by positivity)
        _ = C_M * K₁ ^ 4 * E₁ * C_ub * Real.exp (-γ₀ * (k : ℝ)) := by ring
    calc _ ≤ ∑ _r ∈ Finset.range k, C_M * K₁ ^ 4 * E₁ * C_ub * Real.exp (-γ₀ * (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = C_M * K₁ ^ 4 * E₁ * C_ub * ((k : ℝ) * Real.exp (-γ₀ * (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hγ_half : min (χ_z / 2) (β_sh / 4) = γ₀ / 2 := by
    dsimp only [γ₀]
    rw [show β_sh / 4 = (β_sh / 2) / 2 by ring, min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hγ_half]
  have h1 : K₁ ^ 2 * Real.exp (-χ_z * (k : ℝ)) ≤ K₁ ^ 2 * Real.exp (-(γ₀ / 2) * (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have : γ₀ ≤ χ_z := min_le_left _ _; nlinarith only [this, hγ0_pos, Nat.cast_nonneg (α := ℝ) k])) (by positivity)
  have h2 : C_M * K₁ ^ 4 * E₁ * C_ub * ((k : ℝ) * Real.exp (-γ₀ * (k : ℝ))) ≤
      C_M * K₁ ^ 4 * E₁ * C_ub * ((γ₀ / 2)⁻¹ * Real.exp (-(γ₀ / 2) * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left (nat_mul_exp_le hγ0_pos k) (by positivity)
  calc |det2 (e_k k) (u_k k)| * (norm2 (y_k k) / norm2 (e_k k))
      ≤ K₁ ^ 2 * Real.exp (-(γ₀ / 2) * (k : ℝ)) +
        C_M * K₁ ^ 4 * E₁ * C_ub * ((γ₀ / 2)⁻¹ * Real.exp (-(γ₀ / 2) * (k : ℝ))) :=
        hβ'.trans (add_le_add h1 (hsum_bd.trans h2))
    _ = (K₁ ^ 2 + C_M * K₁ ^ 4 * E₁ * C_ub * (γ₀ / 2)⁻¹) * Real.exp (-(γ₀ / 2) * (k : ℝ)) := by ring
    _ ≤ C_βu * Real.exp (-(γ₀ / 2) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_βu]; linarith) (Real.exp_nonneg _)

end SmallParameterStandardMap.Rigidity.R09
