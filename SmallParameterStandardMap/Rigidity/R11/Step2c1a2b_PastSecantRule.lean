module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1a2a_PastOrbitLip

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1a2b): Pointwise Past-Bin Difference Rule & Signed Secant Limit

Exports:
- `past_e_and_c_lip`: pointwise past-bin Lipschitz bounds on `det2 e_x e_x'`, `e_x' - e_x`, and `c_x' - c_x`,
  independent of curve parametrization at `0`.
- `past_secant_tendsto`: pointwise signed-secant convergence
  `det2 e_x e_n / ρ_n → scheduleSignedSecant A d i₀ z_x e_x V 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R23

/-- Pointwise past-bin Lipschitz bounds on `det2 e_x e_x'`, `e_x' - e_x`, and `c_x' - c_x`,
completely independent of curve parametrization at `0`. -/
theorem past_e_and_c_lip {A a χ_p K_p η_y : ℝ} {d : SineSchedule} {i₀ : ℤ}
    (hA : 0 < A) (ha : a ≠ 0) (hχp : 0 < χ_p) (hKp : 1 ≤ K_p) (hη : 0 < η_y) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ {z_x z_x' e_x e_x' y_x y_x' : ℝ × ℝ},
        a * det2 e_x y_x = 1 → a * det2 e_x' y_x' = 1 →
        η_y ≤ norm2 y_x → η_y ≤ norm2 y_x' →
        (∀ l : ℕ, norm2 (scheduleVecPast A d i₀ z_x e_x l) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) →
        (∀ l : ℕ, norm2 (scheduleVecPast A d i₀ z_x y_x l) ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ))) →
        (∀ l : ℕ, norm2 (scheduleVecPast A d i₀ z_x' e_x' l) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) →
        |det2 e_x e_x'| ≤ C_lip * norm2 (z_x' - z_x) ∧
        norm2 (e_x' - e_x) ≤ C_lip * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)) ∧
        |a * det2 (frameComp (B_orth a) y_x') e_x' - a * det2 (frameComp (B_orth a) y_x) e_x| ≤
          C_lip * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)) := by
  let d_max := schedEntryMax d
  let C_orb := pastOrbLipConst A d a χ_p K_p
  have hCorb_pos := pastOrbLipConst_pos (A := A) (d := d) (χ_p := χ_p) ha hKp
  let r_exp : ℝ := Real.exp (-(988 / 1000) * χ_p)
  have hr_lt1 : r_exp < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ r_exp := Real.exp_nonneg _
  let C_det : ℝ := (2 * A * d_max * C_orb * K_p ^ 2) / (1 - r_exp)
  have hCdet_pos : 0 < C_det := by
    have : 0 < 1 - r_exp := sub_pos.mpr hr_lt1
    have := one_le_schedEntryMax d
    positivity
  let C_e : ℝ := |a| * (K_p * C_det + 2 * K_p ^ 2)
  have hCe_pos : 0 < C_e := by have : 0 < |a| := abs_pos.mpr ha; positivity
  let C_D : ℝ := 3 / (|a| * η_y ^ 2)
  have hCD_pos : 0 < C_D := by have : 0 < |a| := abs_pos.mpr ha; positivity
  let C_c : ℝ := 2 * |a| * (C_e / (|a| * η_y) + C_D * K_p)
  have hCc_pos : 0 < C_c := by have : 0 < |a| := abs_pos.mpr ha; positivity
  refine ⟨max C_det (max C_e C_c), by positivity, fun {z_x z_x' e_x e_x' y_x y_x'} hbr hbr' hηy hηy' he hy he' => ?_⟩
  have htel := past_det2_telescope (by linarith : 0 ≤ K_p) (by linarith : 0 ≤ K_p) hχp hχp he he'
  let term : ℕ → ℝ := fun l =>
    let j : ℤ := -((l + 1 : ℕ) : ℤ)
    let zj := scheduleTwoSidedOrb A d i₀ z_x j
    let zj' := scheduleTwoSidedOrb A d i₀ z_x' j
    let c_l := d.entry (i₀ + j).natAbs
    let δm := (A * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1) *
      (scheduleVecPast A d i₀ z_x' e_x' (l + 1)).1
    det2 (scheduleVecPast A d i₀ z_x e_x l) (δm, 0)
  have hterm_bd : ∀ l : ℕ, |term l| ≤ (2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z_x' - z_x)) * r_exp ^ l := fun l => by
    dsimp only [term]
    let j : ℤ := -((l + 1 : ℕ) : ℤ)
    let c_l := d.entry (i₀ + j).natAbs
    have hcos := past_orbit_linear_lip_of_bin (z_x' := z_x') hA hχp hKp ha hbr he hy l
    have he_l := he l
    have he'_l1 := he' (l + 1)
    have hfst : |(scheduleVecPast A d i₀ z_x' e_x' (l + 1)).1| ≤ norm2 (scheduleVecPast A d i₀ z_x' e_x' (l + 1)) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg (scheduleVecPast A d i₀ z_x' e_x' (l + 1)).2])
    have he'_le : |(scheduleVecPast A d i₀ z_x' e_x' (l + 1)).1| ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) := by
      refine (hfst.trans he'_l1).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith)) (by linarith)
    have hdz_nn : 0 ≤ norm2 (z_x' - z_x) := norm2_nonneg_r11 _
    have hδm : |(A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ z_x' j).1 -
          A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ z_x j).1) *
        (scheduleVecPast A d i₀ z_x' e_x' (l + 1)).1| ≤
        A * d_max * C_orb * norm2 (z_x' - z_x) * K_p *
          Real.exp ((11 / 1000) * χ_p * (l : ℝ)) := by
      rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_pos hA]
      have hcl : |c_l| ≤ d_max := abs_entry_le_schedEntryMax d _
      have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
      have h1 : A * |c_l| ≤ A * d_max := mul_le_mul_of_nonneg_left hcl hA.le
      have h2 : A * |c_l| * |Real.cos (scheduleTwoSidedOrb A d i₀ z_x' j).1 -
            Real.cos (scheduleTwoSidedOrb A d i₀ z_x j).1| ≤
          A * d_max * (C_orb * norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ))) :=
        mul_le_mul h1 hcos (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul h2 he'_le (abs_nonneg _) (by positivity)
      have hexp : Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) =
          Real.exp ((11 / 1000) * χ_p * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ _ := h3
        _ = A * d_max * C_orb * norm2 (z_x' - z_x) * K_p *
              (Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) := by ring
        _ = _ := by rw [hexp]
    have hdet_le := abs_det2_le_r11 (scheduleVecPast A d i₀ z_x e_x l)
      ((A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ z_x' j).1 -
        A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ z_x j).1) *
        (scheduleVecPast A d i₀ z_x' e_x' (l + 1)).1, 0)
    have hnorm0 : ∀ s : ℝ, norm2 (s, 0) = |s| := fun s => by
      rw [norm2, normSq2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [hnorm0] at hdet_le
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left he_l zero_le_two) hδm (abs_nonneg _) (by positivity)
    have hexp : Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) * Real.exp ((11 / 1000) * χ_p * (l : ℝ)) = r_exp ^ l := by
      dsimp only [r_exp]; rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
    calc |det2 _ _| ≤ _ := hdet_le
      _ ≤ _ := hprod
      _ = (2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z_x' - z_x)) *
            (Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) * Real.exp ((11 / 1000) * χ_p * (l : ℝ))) := by ring
      _ = _ := by rw [hexp]
  have hdet_bd : |det2 e_x e_x'| ≤ C_det * norm2 (z_x' - z_x) := by
    have htel_eq : det2 e_x e_x' = ∑' l, term l := htel.2
    rw [htel_eq]
    have hgeom := (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left (2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z_x' - z_x))
    have hnorm_sum : Summable (fun l => |term l|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_bd hgeom
    have hnorm_sum' : Summable (fun l => ‖term l‖) := by
      simpa only [Real.norm_eq_abs] using hnorm_sum
    have habs_tsum : |∑' l, term l| ≤ ∑' l, |term l| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum'
    calc |∑' l, term l| ≤ ∑' l, |term l| := habs_tsum
      _ ≤ ∑' l, (2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z_x' - z_x)) * r_exp ^ l :=
          Summable.tsum_le_tsum hterm_bd hnorm_sum hgeom
      _ = (2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z_x' - z_x)) * (1 - r_exp)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
      _ = C_det * norm2 (z_x' - z_x) := by dsimp only [C_det]; ring
  have hdz_nn : 0 ≤ norm2 (z_x' - z_x) := norm2_nonneg_r11 _
  have hdy_nn : 0 ≤ norm2 (y_x' - y_x) := norm2_nonneg_r11 _
  have he0 : norm2 e_x ≤ K_p := by simpa [scheduleVecPast] using he 0
  have hy0 : norm2 y_x ≤ K_p := by simpa [scheduleVecPast] using hy 0
  have he'0 : norm2 e_x' ≤ K_p := by simpa [scheduleVecPast] using he' 0
  have he_diff_bd : norm2 (e_x' - e_x) ≤ C_e * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)) := by
    have hres_e : e_x' - e_x = (a * det2 (e_x' - e_x) y_x) • e_x + (a * det2 e_x (e_x' - e_x)) • y_x := by
      ext <;> dsimp [det2] at hbr ⊢
      · linear_combination -(e_x'.1 - e_x.1) * hbr
      · linear_combination -(e_x'.2 - e_x.2) * hbr
    have h1 : det2 e_x (e_x' - e_x) = det2 e_x e_x' := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    have h2 : det2 (e_x' - e_x) y_x = det2 e_x' (y_x - y_x') := by
      have hdeq : det2 e_x' y_x' = det2 e_x y_x := mul_left_cancel₀ ha (hbr'.trans hbr.symm)
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdeq ⊢; linarith only [hdeq]
    rw [hres_e, h1, h2]
    have hsw : norm2 (y_x - y_x') = norm2 (y_x' - y_x) := by
      rw [show y_x - y_x' = -(y_x' - y_x) by abel, norm2_neg]
    have hdet_y : |det2 e_x' (y_x - y_x')| ≤ 2 * K_p * norm2 (y_x' - y_x) :=
      (abs_det2_le_r11 _ _).trans (by rw [hsw]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he'0 zero_le_two) hdy_nn)
    have ht1 : |a * det2 e_x' (y_x - y_x')| * norm2 e_x ≤ (|a| * (2 * K_p * norm2 (y_x' - y_x))) * K_p := by
      rw [abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_y (abs_nonneg a)) he0 (norm2_nonneg_r11 _) (by positivity)
    have ht2 : |a * det2 e_x e_x'| * norm2 y_x ≤ (|a| * (C_det * norm2 (z_x' - z_x))) * K_p := by
      rw [abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_bd (abs_nonneg a)) hy0 (norm2_nonneg_r11 _) (by positivity)
    calc norm2 ((a * det2 e_x' (y_x - y_x')) • e_x + (a * det2 e_x e_x') • y_x)
        ≤ |a * det2 e_x' (y_x - y_x')| * norm2 e_x + |a * det2 e_x e_x'| * norm2 y_x := by
          calc _ ≤ norm2 ((a * det2 e_x' (y_x - y_x')) • e_x) + norm2 ((a * det2 e_x e_x') • y_x) := norm2_add_le _ _
            _ = _ := by rw [norm2_smul, norm2_smul]
      _ ≤ (|a| * (2 * K_p * norm2 (y_x' - y_x))) * K_p + (|a| * (C_det * norm2 (z_x' - z_x))) * K_p :=
          add_le_add ht1 ht2
      _ ≤ C_e * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)) := by
          dsimp only [C_e]
          have hnn1 : 0 ≤ |a| * (2 * K_p ^ 2) * norm2 (z_x' - z_x) := by positivity
          have hnn2 : 0 ≤ |a| * (K_p * C_det) * norm2 (y_x' - y_x) := by positivity
          linarith only [hnn1, hnn2]
  have hc_diff_bd : |a * det2 (frameComp (B_orth a) y_x') e_x' - a * det2 (frameComp (B_orth a) y_x) e_x| ≤
      C_c * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)) := by
    have hD_norm : ∀ y : ℝ × ℝ, η_y ≤ norm2 y → norm2 (frameComp (B_orth a) y) ≤ (|a| * η_y)⁻¹ := fun y hy_lo => by
      rw [frameComp_B_orth ha, norm2_smul]
      have hnsq_eq : normSq2 y = (norm2 y) ^ 2 := by rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)]
      have hrot : norm2 (y.2, -y.1) = norm2 y := by unfold norm2 normSq2; simp [add_comm]
      have hy_pos : 0 < norm2 y := lt_of_lt_of_le hη hy_lo
      rw [hrot, abs_inv, abs_mul, hnsq_eq, abs_of_pos (sq_pos_of_pos hy_pos)]
      calc (|a| * norm2 y ^ 2)⁻¹ * norm2 y = (|a| * norm2 y)⁻¹ := by field_simp [abs_pos.mpr ha, hy_pos.ne']
        _ ≤ (|a| * η_y)⁻¹ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hy_lo (abs_nonneg a))
    have hD_lip : norm2 (frameComp (B_orth a) y_x' - frameComp (B_orth a) y_x) ≤ C_D * norm2 (y_x' - y_x) := by
      rw [frameComp_B_orth ha, frameComp_B_orth ha]
      have hnsq : normSq2 y_x = (norm2 y_x) ^ 2 := by rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)]
      have hnsq' : normSq2 y_x' = (norm2 y_x') ^ 2 := by rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)]
      have hny_pos : 0 < norm2 y_x := lt_of_lt_of_le hη hηy
      have hny'_pos : 0 < norm2 y_x' := lt_of_lt_of_le hη hηy'
      have hsplit : (a * normSq2 y_x')⁻¹ • (y_x'.2, -y_x'.1) - (a * normSq2 y_x)⁻¹ • (y_x.2, -y_x.1) =
          (a * normSq2 y_x')⁻¹ • ((y_x'.2 - y_x.2, -(y_x'.1 - y_x.1))) +
          ((a * normSq2 y_x')⁻¹ - (a * normSq2 y_x)⁻¹) • (y_x.2, -y_x.1) := by
        ext <;> simp <;> ring
      rw [hsplit]
      have hrot_d : norm2 (y_x'.2 - y_x.2, -(y_x'.1 - y_x.1)) = norm2 (y_x' - y_x) := by
        unfold norm2 normSq2; congr 1; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      have hrot_y : norm2 (y_x.2, -y_x.1) = norm2 y_x := by unfold norm2 normSq2; simp [add_comm]
      have htri : |norm2 y_x - norm2 y_x'| ≤ norm2 (y_x' - y_x) := by
        have h1 : norm2 y_x ≤ norm2 y_x' + norm2 (y_x' - y_x) := by
          have := norm2_add_le y_x' (y_x - y_x'); rw [add_sub_cancel] at this
          rwa [show y_x - y_x' = -(y_x' - y_x) by abel, norm2_neg] at this
        have h2 : norm2 y_x' ≤ norm2 y_x + norm2 (y_x' - y_x) := by
          have := norm2_add_le y_x (y_x' - y_x); rwa [add_sub_cancel] at this
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hterm1 : norm2 ((a * normSq2 y_x')⁻¹ • (y_x'.2 - y_x.2, -(y_x'.1 - y_x.1))) ≤
          (1 / (|a| * η_y ^ 2)) * norm2 (y_x' - y_x) := by
        rw [norm2_smul, hrot_d, abs_inv, abs_mul, hnsq', abs_of_pos (sq_pos_of_pos hny'_pos), one_div]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by gcongr)) hdy_nn
      have hterm2 : norm2 (((a * normSq2 y_x')⁻¹ - (a * normSq2 y_x)⁻¹) • (y_x.2, -y_x.1)) ≤
          (2 / (|a| * η_y ^ 2)) * norm2 (y_x' - y_x) := by
        rw [norm2_smul, hrot_y]
        have heq : ((a * normSq2 y_x')⁻¹ - (a * normSq2 y_x)⁻¹) =
            (norm2 y_x + norm2 y_x') * (norm2 y_x - norm2 y_x') / (a * norm2 y_x' ^ 2 * norm2 y_x ^ 2) := by
          rw [hnsq, hnsq']; field_simp [ha, hny_pos.ne', hny'_pos.ne']; ring
        rw [heq, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < norm2 y_x + norm2 y_x'),
          abs_of_pos (sq_pos_of_pos hny'_pos), abs_of_pos (sq_pos_of_pos hny_pos)]
        have ha_pos : 0 < |a| := abs_pos.mpr ha
        have hfrac : (norm2 y_x + norm2 y_x') * |norm2 y_x - norm2 y_x'| /
            (|a| * norm2 y_x' ^ 2 * norm2 y_x ^ 2) * norm2 y_x =
            ((|a| * norm2 y_x' ^ 2)⁻¹ + (|a| * norm2 y_x' * norm2 y_x)⁻¹) * |norm2 y_x - norm2 y_x'| := by
          field_simp [ha_pos.ne', hny_pos.ne', hny'_pos.ne']
        rw [hfrac]
        have h1 : (|a| * norm2 y_x' ^ 2)⁻¹ ≤ (|a| * η_y ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by gcongr)
        have h2 : (|a| * norm2 y_x' * norm2 y_x)⁻¹ ≤ (|a| * η_y ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by rw [sq, ← mul_assoc]; gcongr)
        calc ((|a| * norm2 y_x' ^ 2)⁻¹ + (|a| * norm2 y_x' * norm2 y_x)⁻¹) * |norm2 y_x - norm2 y_x'|
            ≤ ((|a| * η_y ^ 2)⁻¹ + (|a| * η_y ^ 2)⁻¹) * norm2 (y_x' - y_x) :=
              mul_le_mul (add_le_add h1 h2) htri (abs_nonneg _) (by positivity)
          _ = (2 / (|a| * η_y ^ 2)) * norm2 (y_x' - y_x) := by ring
      calc norm2 _ ≤ norm2 ((a * normSq2 y_x')⁻¹ • (y_x'.2 - y_x.2, -(y_x'.1 - y_x.1))) +
            norm2 (((a * normSq2 y_x')⁻¹ - (a * normSq2 y_x)⁻¹) • (y_x.2, -y_x.1)) := norm2_add_le _ _
        _ ≤ (1 / (|a| * η_y ^ 2)) * norm2 (y_x' - y_x) + (2 / (|a| * η_y ^ 2)) * norm2 (y_x' - y_x) :=
            add_le_add hterm1 hterm2
        _ = C_D * norm2 (y_x' - y_x) := by dsimp [C_D]; ring
    have hsplit_c : a * det2 (frameComp (B_orth a) y_x') e_x' - a * det2 (frameComp (B_orth a) y_x) e_x =
        a * det2 (frameComp (B_orth a) y_x') (e_x' - e_x) +
        a * det2 (frameComp (B_orth a) y_x' - frameComp (B_orth a) y_x) e_x := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hsplit_c]
    calc |a * det2 (frameComp (B_orth a) y_x') (e_x' - e_x) +
            a * det2 (frameComp (B_orth a) y_x' - frameComp (B_orth a) y_x) e_x|
        ≤ |a| * (2 * norm2 (frameComp (B_orth a) y_x') * norm2 (e_x' - e_x)) +
          |a| * (2 * norm2 (frameComp (B_orth a) y_x' - frameComp (B_orth a) y_x) * norm2 e_x) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_det2_le_r11 _ _) (abs_nonneg a)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_det2_le_r11 _ _) (abs_nonneg a)
      _ ≤ |a| * (2 * (|a| * η_y)⁻¹ * (C_e * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)))) +
          |a| * (2 * (C_D * norm2 (y_x' - y_x)) * K_p) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg a))
          · exact mul_le_mul (mul_le_mul_of_nonneg_left (hD_norm y_x' hηy') zero_le_two) he_diff_bd
              (norm2_nonneg_r11 _) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hD_lip zero_le_two) he0
              (norm2_nonneg_r11 _) (by positivity)
      _ ≤ C_c * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)) := by
          dsimp only [C_c]
          have ha_pos : 0 < |a| := abs_pos.mpr ha
          have h1 : |a| * (2 * (|a| * η_y)⁻¹ * (C_e * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)))) =
              2 * |a| * (C_e / (|a| * η_y)) * (norm2 (z_x' - z_x) + norm2 (y_x' - y_x)) := by ring
          have hnn : 0 ≤ 2 * |a| * (C_D * K_p) * norm2 (z_x' - z_x) := by positivity
          linarith only [h1, hnn]
  exact ⟨hdet_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdz_nn),
    he_diff_bd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (add_nonneg hdz_nn hdy_nn)),
    hc_diff_bd.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (add_nonneg hdz_nn hdy_nn))⟩

/-- Pointwise past-bin signed secant limit: if `ρ_n → 0` (`ρ_n ≠ 0`), `(z_n - z_x) / ρ_n → V`,
and `(z_n, e_n, y_n)` satisfy uniform past-bin bounds, then
`det2 e_x e_n / ρ_n → scheduleSignedSecant A d i₀ z_x e_x V 0`. -/
theorem past_secant_tendsto {A a χ_p K_p η_y : ℝ} {d : SineSchedule} {i₀ : ℤ}
    (hA : 0 < A) (ha : a ≠ 0) (hχp : 0 < χ_p) (hKp : 1 ≤ K_p) (hη : 0 < η_y)
    {z_x e_x y_x V : ℝ × ℝ}
    (hbr : a * det2 e_x y_x = 1) (hηy : η_y ≤ norm2 y_x)
    (he : ∀ l : ℕ, norm2 (scheduleVecPast A d i₀ z_x e_x l) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)))
    (hy : ∀ l : ℕ, norm2 (scheduleVecPast A d i₀ z_x y_x l) ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)))
    {z_seq e_seq y_seq : ℕ → ℝ × ℝ} {ρ_seq : ℕ → ℝ}
    (hρ_ne : ∀ n, ρ_seq n ≠ 0) (hρ_lim : Tendsto ρ_seq atTop (𝓝 0))
    (hz_quot : Tendsto (fun n => (ρ_seq n)⁻¹ • (z_seq n - z_x)) atTop (𝓝 V))
    (hy_lim : Tendsto y_seq atTop (𝓝 y_x))
    (hbr_n : ∀ n, a * det2 (e_seq n) (y_seq n) = 1)
    (he_n : ∀ n l, norm2 (scheduleVecPast A d i₀ (z_seq n) (e_seq n) l) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) :
    Tendsto (fun n => det2 e_x (e_seq n) / ρ_seq n) atTop (𝓝 (scheduleSignedSecant A d i₀ z_x e_x V 0)) := by
  let d_max := schedEntryMax d
  let C_orb := pastOrbLipConst A d a χ_p K_p
  have hCorb_pos := pastOrbLipConst_pos (A := A) (d := d) (χ_p := χ_p) ha hKp
  let r_exp : ℝ := Real.exp (-(988 / 1000) * χ_p)
  have hr_lt1 : r_exp < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ r_exp := Real.exp_nonneg _
  have hcont_n2 : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hquot_norm : Tendsto (fun n => norm2 (z_seq n - z_x) / |ρ_seq n|) atTop (𝓝 (norm2 V)) := by
    have h1 := (hcont_n2.tendsto V).comp hz_quot
    exact h1.congr fun n => by
      dsimp only [Function.comp_apply]
      rw [norm2_smul, abs_inv, inv_mul_eq_div]
  have hquot_bd : ∀ᶠ n in atTop, norm2 (z_seq n - z_x) / |ρ_seq n| ≤ norm2 V + 1 :=
    (hquot_norm.eventually (gt_mem_nhds (lt_add_one (norm2 V)))).mono fun _ h => h.le
  have hz_lim : Tendsto z_seq atTop (𝓝 z_x) := by
    have h1 : Tendsto (fun n => ρ_seq n • ((ρ_seq n)⁻¹ • (z_seq n - z_x))) atTop (𝓝 ((0 : ℝ) • V)) :=
      hρ_lim.smul hz_quot
    rw [zero_smul] at h1
    have h2 : Tendsto (fun n => z_seq n - z_x) atTop (𝓝 0) :=
      h1.congr fun n => by rw [smul_smul, mul_inv_cancel₀ (hρ_ne n), one_smul]
    simpa [sub_add_cancel] using h2.add_const z_x
  have he_lim : Tendsto e_seq atTop (𝓝 e_x) := by
    obtain ⟨C_lip, hClip_pos, hlip⟩ := past_e_and_c_lip (d := d) (i₀ := i₀) hA ha hχp hKp (half_pos hη)
    have hy_ev : ∀ᶠ n in atTop, η_y / 2 ≤ norm2 (y_seq n) :=
      ((hcont_n2.tendsto y_x).comp hy_lim).eventually (le_mem_nhds (by linarith [hη, hηy]))
    have hnorm0 : norm2 (0 : ℝ × ℝ) = 0 := by unfold norm2 normSq2; simp
    have h0_z : Tendsto (fun n => norm2 (z_seq n - z_x)) atTop (𝓝 0) := by
      have hz0 : Tendsto (fun n => z_seq n - z_x) atTop (𝓝 (0 : ℝ × ℝ)) := by
        simpa [sub_self] using hz_lim.sub_const z_x
      have h : Tendsto (fun n => norm2 (z_seq n - z_x)) atTop (𝓝 (norm2 (0 : ℝ × ℝ))) :=
        (hcont_n2.tendsto (0 : ℝ × ℝ)).comp hz0
      rwa [hnorm0] at h
    have h0_y : Tendsto (fun n => norm2 (y_seq n - y_x)) atTop (𝓝 0) := by
      have hy0 : Tendsto (fun n => y_seq n - y_x) atTop (𝓝 (0 : ℝ × ℝ)) := by
        simpa [sub_self] using hy_lim.sub_const y_x
      have h : Tendsto (fun n => norm2 (y_seq n - y_x)) atTop (𝓝 (norm2 (0 : ℝ × ℝ))) :=
        (hcont_n2.tendsto (0 : ℝ × ℝ)).comp hy0
      rwa [hnorm0] at h
    have h0_rhs : Tendsto (fun n => C_lip * (norm2 (z_seq n - z_x) + norm2 (y_seq n - y_x))) atTop (𝓝 0) := by
      simpa [add_zero, mul_zero] using (h0_z.add h0_y).const_mul C_lip
    have h0 : Tendsto (fun n => norm2 (e_seq n - e_x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0_rhs
      filter_upwards [hy_ev] with n hn
      rw [Real.norm_of_nonneg (norm2_nonneg_r11 _)]
      exact (hlip hbr (hbr_n n) (by linarith [hη, hηy]) hn he hy (he_n n)).2.1
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hlt : norm2 (e_seq n - e_x) < ε := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm2_nonneg_r11 _)] using hN n hn
    have hd_le : dist (e_seq n) e_x ≤ norm2 (e_seq n - e_x) := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨?_, ?_⟩ <;> rw [norm2, ← Real.sqrt_sq_eq_abs] <;>
        exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg ((e_seq n).1 - e_x.1), sq_nonneg ((e_seq n).2 - e_x.2)])
    exact lt_of_le_of_lt hd_le hlt
  let F : ℕ → ℕ → ℝ := fun n l =>
    let j : ℤ := -((l + 1 : ℕ) : ℤ)
    let zj := scheduleTwoSidedOrb A d i₀ z_x j
    let zj' := scheduleTwoSidedOrb A d i₀ (z_seq n) j
    let c_l := d.entry (i₀ + j).natAbs
    let δm := (A * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1) *
      (scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)).1
    det2 (scheduleVecPast A d i₀ z_x e_x l) (δm, 0) / ρ_seq n
  have hsum_eq : ∀ n, det2 e_x (e_seq n) / ρ_seq n = ∑' l, F n l := fun n => by
    have htel := past_det2_telescope (by linarith : 0 ≤ K_p) (by linarith : 0 ≤ K_p) hχp hχp he (he_n n)
    rw [htel.2, ← tsum_div_const]
  simp_rw [hsum_eq]
  unfold scheduleSignedSecant
  have hdom : Summable (fun l : ℕ => (2 * A * d_max * C_orb * K_p ^ 2 * (norm2 V + 1)) * r_exp ^ l) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  have horb_q := past_orbit_diff_quot_tendsto (d := d) hA i₀ hρ_ne hρ_lim hz_quot
    (show Tendsto (fun n => (A - A) / (A * ρ_seq n)) atTop (𝓝 0) by simp)
  refine tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := F)
    (g := fun l => scheduleSecantTerm A d i₀ z_x e_x V 0 l) hdom (fun l => ?_) ?_
  · let j : ℤ := -((l + 1 : ℕ) : ℤ)
    let c_l := d.entry (i₀ + j).natAbs
    have hzj_q : Tendsto (fun n => ((scheduleTwoSidedOrb A d i₀ (z_seq n) j).1 -
        (scheduleTwoSidedOrb A d i₀ z_x j).1) / ρ_seq n) atTop (𝓝 (scheduleVarPast A d i₀ z_x V 0 (l + 1)).1) := by
      have h1 := continuous_fst.continuousAt.tendsto.comp (horb_q (l + 1))
      exact h1.congr fun n => by
        have h_orb : ∀ w : ℝ × ℝ, scheduleTwoSidedOrb A d i₀ w j = scheduleLiftPast A d i₀ (l + 1) w := fun _ => rfl
        simp [h_orb, inv_mul_eq_div]
    have hcos_q : Tendsto (fun n => (Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1 -
        Real.cos (scheduleTwoSidedOrb A d i₀ z_x j).1) / ρ_seq n) atTop
        (𝓝 (-Real.sin (scheduleTwoSidedOrb A d i₀ z_x j).1 * (scheduleVarPast A d i₀ z_x V 0 (l + 1)).1)) :=
      (tendsto_sin_cos_diff_quot hρ_ne hρ_lim hzj_q).2.2
    have he_past_lim : Tendsto (fun n => (scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)).1) atTop
        (𝓝 (scheduleVecPast A d i₀ z_x e_x (l + 1)).1) := by
      have h1 : Tendsto (fun n => (A, (z_seq n, e_seq n))) atTop (𝓝 (A, (z_x, e_x))) :=
        (tendsto_const_nhds (x := A)).prodMk_nhds (hz_lim.prodMk_nhds he_lim)
      have h2 := (continuous_scheduleVecPast_joint d i₀ (l + 1)).continuousAt.tendsto.comp h1
      have h3 := continuous_fst.continuousAt.tendsto.comp h2
      exact h3.congr fun _ => rfl
    have hlim_all := ((hcos_q.const_mul (A * c_l)).mul he_past_lim).const_mul (-(scheduleVecPast A d i₀ z_x e_x l).2)
    have htarget : -(scheduleVecPast A d i₀ z_x e_x l).2 *
        (A * c_l * (-Real.sin (scheduleTwoSidedOrb A d i₀ z_x j).1 * (scheduleVarPast A d i₀ z_x V 0 (l + 1)).1) *
          (scheduleVecPast A d i₀ z_x e_x (l + 1)).1) =
        scheduleSecantTerm A d i₀ z_x e_x V 0 l := by
      unfold scheduleSecantTerm scheduleLiftDeriv2 det2
      simp only [Prod.fst_add, Prod.snd_add, add_zero, j, c_l]
      ring
    rw [htarget] at hlim_all
    exact hlim_all.congr fun n => by
      dsimp only [F, det2, j, c_l]; ring
  · filter_upwards [hquot_bd] with n hn l
    rw [Real.norm_eq_abs]
    dsimp only [F]
    let j : ℤ := -((l + 1 : ℕ) : ℤ)
    let c_l := d.entry (i₀ + j).natAbs
    have hcos := past_orbit_linear_lip_of_bin (z_x' := z_seq n) hA hχp hKp ha hbr he hy l
    have he_l := he l
    have he'_l1 := he_n n (l + 1)
    have hfst : |(scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)).1| ≤
        norm2 (scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg (scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)).2])
    have he'_le : |(scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)).1| ≤
        K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
      (hfst.trans he'_l1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith)) (by linarith))
    have hdz_nn : 0 ≤ norm2 (z_seq n - z_x) := norm2_nonneg_r11 _
    have hnum_bd : |det2 (scheduleVecPast A d i₀ z_x e_x l)
        ((A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1 -
          A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ z_x j).1) *
          (scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)).1, 0)| ≤
        (2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z_seq n - z_x)) * r_exp ^ l := by
      have hdet_le := abs_det2_le_r11 (scheduleVecPast A d i₀ z_x e_x l)
        ((A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1 -
          A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ z_x j).1) *
          (scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)).1, 0)
      have hnorm0 : ∀ s : ℝ, norm2 (s, 0) = |s| := fun s => by
        rw [norm2, normSq2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      rw [hnorm0] at hdet_le
      have hcl : |c_l| ≤ d_max := abs_entry_le_schedEntryMax d _
      have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
      have h1 : A * |c_l| * |Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1 -
            Real.cos (scheduleTwoSidedOrb A d i₀ z_x j).1| ≤
          A * d_max * (C_orb * norm2 (z_seq n - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcl hA.le) hcos (abs_nonneg _) (by positivity)
      have h2' : |(A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1 -
            A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ z_x j).1) *
          (scheduleVecPast A d i₀ (z_seq n) (e_seq n) (l + 1)).1| ≤
          A * d_max * (C_orb * norm2 (z_seq n - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ))) *
            (K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) := by
        rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_pos hA]
        exact mul_le_mul h1 he'_le (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left he_l zero_le_two) h2' (abs_nonneg _) (by positivity)
      have hexp : Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) *
          (Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) = r_exp ^ l := by
        dsimp only [r_exp]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
      calc _ ≤ _ := hdet_le
        _ ≤ _ := h3
        _ = (2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z_seq n - z_x)) *
              (Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) *
                (Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)))) := by ring
        _ = _ := by rw [hexp]
    rw [abs_div]
    calc |det2 _ _| / |ρ_seq n|
        ≤ ((2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z_seq n - z_x)) * r_exp ^ l) / |ρ_seq n| :=
          div_le_div_of_nonneg_right hnum_bd (abs_nonneg _)
      _ = (2 * A * d_max * C_orb * K_p ^ 2 * (norm2 (z_seq n - z_x) / |ρ_seq n|)) * r_exp ^ l := by ring
      _ ≤ (2 * A * d_max * C_orb * K_p ^ 2 * (norm2 V + 1)) * r_exp ^ l := by
          have := one_le_schedEntryMax d; gcongr

end SmallParameterStandardMap.Rigidity.R11
