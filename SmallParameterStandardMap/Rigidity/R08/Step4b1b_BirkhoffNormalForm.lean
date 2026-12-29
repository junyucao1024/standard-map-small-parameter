module

public import SmallParameterStandardMap.Rigidity.R08.Step4b1a_Jet3Algebra

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4b1b, `≤ 600` lines): Birkhoff Normal Form & Area Preservation

Core algebraic pieces of the degree-3 Birkhoff normal form (`R08` L153–161):
1. `exists_birkhoff_normal_form`: conjugates any diagonalized hyperbolic jet `H`
   (`DH(0) = diag(lam, lam⁻¹)`, `0 < |lam| < 1`) via an explicit polynomial jet `T` (tangent to
   identity, with explicit degree-3 inverse `Tinv`) to the resonant normal form
   `Hnf(x, y) = (lam * x + c1 * x^2 * y, lam⁻¹ * y + c2 * x * y^2)`.
2. `birkhoff_area_preserving`: `det DH(z) = 1 + O(‖z‖³)` forces `lam⁻¹ * c1 + lam * c2 = 0`.
3. `birkhoff_nf_conj_det`: any conjugacy (`f = 0`) or reverser (`f = 1`) jet `Q` of a non-flat
   resonant normal form (`c1 ≠ 0`, `lam⁻¹ * c1 + lam * c2 = 0`) with `det DQ(0) ≠ 0` satisfies
   `det DQ(0) = (-1)^f`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology

section BirkhoffNormalForm

-- A product of two jets without constant term contributes no linear term.
lemma Jet3.subst_c10 (p : Poly3) (B : Jet3) :
    (Jet3.substPoly3 p B).c10 = p.c10 * B.p1.c10 + p.c01 * B.p2.c10 := by
  change _ + _ + p.c20 * 0 + p.c11 * 0 + p.c02 * 0 + p.c30 * 0 + p.c21 * 0 +
    p.c12 * 0 + p.c03 * 0 = _
  simp only [mul_zero, add_zero, Poly3.smul]

lemma Jet3.subst_c01 (p : Poly3) (B : Jet3) :
    (Jet3.substPoly3 p B).c01 = p.c10 * B.p1.c01 + p.c01 * B.p2.c01 := by
  change _ + _ + p.c20 * 0 + p.c11 * 0 + p.c02 * 0 + p.c30 * 0 + p.c21 * 0 +
    p.c12 * 0 + p.c03 * 0 = _
  simp only [mul_zero, add_zero, Poly3.smul]

lemma Jet3.jac_zero (J : Jet3) : J.jac 0 = !![J.p1.c10, J.p1.c01; J.p2.c10, J.p2.c01] := by
  dsimp only [Jet3.jac, Poly3.dx, Poly3.dy]
  simp

lemma jac_comp3_zero (A B : Jet3) : (A.comp3 B).jac 0 = A.jac 0 * B.jac 0 := by
  rw [Jet3.jac_zero, Jet3.jac_zero, Jet3.jac_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jet3.comp3, Jet3.subst_c10, Jet3.subst_c01, Matrix.mul_apply, Fin.sum_univ_two]

/-- Abstract Birkhoff conjugation identity over free coefficient variables (zero `let` unfolding). -/
private lemma birkhoff_conj_of_coeffs (H : Jet3) (lam : ℝ) (hlam0 : lam ≠ 0)
    (h10 : H.p1.c10 = lam) (h01 : H.p1.c01 = 0) (h20 : H.p2.c10 = 0) (h21 : H.p2.c01 = lam⁻¹)
    (q1_20 q1_11 q1_02 q2_20 q2_11 q2_02 q1_30 q1_12 q1_03 q2_30 q2_21 q2_03 c1 c2 : ℝ)
    (e1 : H.p1.c20 + q1_20 * (lam ^ 2 - lam) = 0)
    (e2 : H.p1.c11 + q1_11 * (1 - lam) = 0)
    (e3 : H.p1.c02 + q1_02 * (lam⁻¹ ^ 2 - lam) = 0)
    (e4 : H.p2.c20 + q2_20 * (lam ^ 2 - lam⁻¹) = 0)
    (e5 : H.p2.c11 + q2_11 * (1 - lam⁻¹) = 0)
    (e6 : H.p2.c02 + q2_02 * (lam⁻¹ ^ 2 - lam⁻¹) = 0)
    (e7 : H.p1.c30 + 2 * lam * q1_20 * H.p1.c20 + lam * q1_11 * H.p2.c20 + q1_30 * (lam ^ 3 - lam) = 0)
    (e8 : c1 = H.p1.c21 + 2 * lam * q1_20 * H.p1.c11 + lam * q1_11 * H.p2.c11 +
      lam⁻¹ * q1_11 * H.p1.c20 + 2 * lam⁻¹ * q1_02 * H.p2.c20)
    (e9 : H.p1.c12 + 2 * lam * q1_20 * H.p1.c02 + lam * q1_11 * H.p2.c02 +
      lam⁻¹ * q1_11 * H.p1.c11 + 2 * lam⁻¹ * q1_02 * H.p2.c11 + q1_12 * (lam⁻¹ - lam) = 0)
    (e10 : H.p1.c03 + lam⁻¹ * q1_11 * H.p1.c02 + 2 * lam⁻¹ * q1_02 * H.p2.c02 +
      q1_03 * (lam⁻¹ ^ 3 - lam) = 0)
    (e11 : H.p2.c30 + 2 * lam * q2_20 * H.p1.c20 + lam * q2_11 * H.p2.c20 +
      q2_30 * (lam ^ 3 - lam⁻¹) = 0)
    (e12 : H.p2.c21 + 2 * lam * q2_20 * H.p1.c11 + lam * q2_11 * H.p2.c11 +
      lam⁻¹ * q2_11 * H.p1.c20 + 2 * lam⁻¹ * q2_02 * H.p2.c20 + q2_21 * (lam - lam⁻¹) = 0)
    (e13 : c2 = H.p2.c12 + 2 * lam * q2_20 * H.p1.c02 + lam * q2_11 * H.p2.c02 +
      lam⁻¹ * q2_11 * H.p1.c11 + 2 * lam⁻¹ * q2_02 * H.p2.c11)
    (e14 : H.p2.c03 + lam⁻¹ * q2_11 * H.p1.c02 + 2 * lam⁻¹ * q2_02 * H.p2.c02 +
      q2_03 * (lam⁻¹ ^ 3 - lam⁻¹) = 0) :
    let T : Jet3 :=
      ⟨⟨1, 0, q1_20, q1_11, q1_02, q1_30, 0, q1_12, q1_03⟩,
       ⟨0, 1, q2_20, q2_11, q2_02, q2_30, q2_21, 0, q2_03⟩⟩
    let Hnf : Jet3 :=
      ⟨⟨lam, 0, 0, 0, 0, 0, c1, 0, 0⟩, ⟨0, lam⁻¹, 0, 0, 0, 0, 0, c2, 0⟩⟩
    T.comp3 H = Hnf.comp3 T := by
  dsimp only
  have hl : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0
  ext <;>
    dsimp only [Jet3.comp3, Jet3.substPoly3, Poly3.add, Poly3.smul, Poly3.mul3] <;>
    simp only [h10, h01, h20, h21, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  · linarith
  · have : lam * lam⁻¹ * q1_11 = q1_11 := by rw [hl, one_mul]
    linarith
  · linarith
  · linarith
  · rw [e8]; ring
  · have : lam * (lam⁻¹ ^ 2) = lam⁻¹ := by field_simp [hlam0]
    have hq : q1_12 * (lam * lam⁻¹ ^ 2) = q1_12 * lam⁻¹ := by rw [this]
    linear_combination e9 + hq
  · linarith
  · linarith
  · have : lam * lam⁻¹ * q2_11 = q2_11 := by rw [hl, one_mul]
    linarith
  · linarith
  · linarith
  · have : lam ^ 2 * lam⁻¹ = lam := by field_simp [hlam0]
    have hq : q2_21 * (lam ^ 2 * lam⁻¹) = q2_21 * lam := by rw [this]
    linear_combination e12 + hq
  · rw [e13]; ring
  · linarith

/-- Degree-3 Birkhoff normal form `T` (tangent to identity) and resonant normal form
`Hnf(x, y) = (lam * x + c1 * x² y, lam⁻¹ * y + c2 * x y²)` for a diagonalized jet `H`. -/
theorem exists_birkhoff_normal_form (H : Jet3) {lam : ℝ}
    (hlam0 : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hH_lin : H.p1.c10 = lam ∧ H.p1.c01 = 0 ∧ H.p2.c10 = 0 ∧ H.p2.c01 = lam⁻¹) :
    ∃ (T Tinv : Jet3) (c1 c2 : ℝ),
      T.p1.c10 = 1 ∧ T.p1.c01 = 0 ∧ T.p2.c10 = 0 ∧ T.p2.c01 = 1 ∧
      T.comp3 Tinv = Jet3.id ∧ Tinv.comp3 T = Jet3.id ∧
      let H_nf : Jet3 :=
        ⟨⟨lam, 0, 0, 0, 0, 0, c1, 0, 0⟩, ⟨0, lam⁻¹, 0, 0, 0, 0, 0, c2, 0⟩⟩
      T.comp3 H = H_nf.comp3 T := by
  -- Separate the multipliers by absolute value. This certifies all
  -- nonresonant denominators without clearing any inverse powers.
  have hl := abs_pos.mpr hlam0
  have hi : 1 < |lam⁻¹| := by rw [abs_inv]; exact (one_lt_inv₀ hl).mpr hlam_lt
  have hl2 : |lam ^ 2| < |lam| := by
    rw [abs_pow]; exact pow_lt_self_of_lt_one₀ hl hlam_lt (by decide)
  have hl3 : |lam ^ 3| < |lam| := by
    rw [abs_pow]; exact pow_lt_self_of_lt_one₀ hl hlam_lt (by decide)
  have hi2 : |lam⁻¹| < |lam⁻¹ ^ 2| := by
    rw [abs_pow]; exact lt_self_pow₀ hi (by decide)
  have hi3 : |lam⁻¹| < |lam⁻¹ ^ 3| := by
    rw [abs_pow]; exact lt_self_pow₀ hi (by decide)
  have hli := hlam_lt.trans hi
  have hne {x y : ℝ} (h : |x| < |y|) : x - y ≠ 0 :=
    sub_ne_zero.mpr (fun eq => h.ne (congrArg abs eq))
  have hne' {x y : ℝ} (h : |x| < |y|) : y - x ≠ 0 :=
    sub_ne_zero.mpr (fun eq => h.ne (congrArg abs eq.symm))
  set q1_20 := -H.p1.c20 / (lam ^ 2 - lam)
  set q1_11 := -H.p1.c11 / (1 - lam)
  set q1_02 := -H.p1.c02 / (lam⁻¹ ^ 2 - lam)
  set q2_20 := -H.p2.c20 / (lam ^ 2 - lam⁻¹)
  set q2_11 := -H.p2.c11 / (1 - lam⁻¹)
  set q2_02 := -H.p2.c02 / (lam⁻¹ ^ 2 - lam⁻¹)
  set r1_30 := H.p1.c30 + 2 * lam * q1_20 * H.p1.c20 + lam * q1_11 * H.p2.c20
  set c1 := H.p1.c21 + 2 * lam * q1_20 * H.p1.c11 + lam * q1_11 * H.p2.c11 +
    lam⁻¹ * q1_11 * H.p1.c20 + 2 * lam⁻¹ * q1_02 * H.p2.c20
  set r1_12 := H.p1.c12 + 2 * lam * q1_20 * H.p1.c02 + lam * q1_11 * H.p2.c02 +
    lam⁻¹ * q1_11 * H.p1.c11 + 2 * lam⁻¹ * q1_02 * H.p2.c11
  set r1_03 := H.p1.c03 + lam⁻¹ * q1_11 * H.p1.c02 + 2 * lam⁻¹ * q1_02 * H.p2.c02
  set r2_30 := H.p2.c30 + 2 * lam * q2_20 * H.p1.c20 + lam * q2_11 * H.p2.c20
  set r2_21 := H.p2.c21 + 2 * lam * q2_20 * H.p1.c11 + lam * q2_11 * H.p2.c11 +
    lam⁻¹ * q2_11 * H.p1.c20 + 2 * lam⁻¹ * q2_02 * H.p2.c20
  set c2 := H.p2.c12 + 2 * lam * q2_20 * H.p1.c02 + lam * q2_11 * H.p2.c02 +
    lam⁻¹ * q2_11 * H.p1.c11 + 2 * lam⁻¹ * q2_02 * H.p2.c11
  set r2_03 := H.p2.c03 + lam⁻¹ * q2_11 * H.p1.c02 + 2 * lam⁻¹ * q2_02 * H.p2.c02
  set q1_30 := -r1_30 / (lam ^ 3 - lam)
  set q1_12 := -r1_12 / (lam⁻¹ - lam)
  set q1_03 := -r1_03 / (lam⁻¹ ^ 3 - lam)
  set q2_30 := -r2_30 / (lam ^ 3 - lam⁻¹)
  set q2_21 := -r2_21 / (lam - lam⁻¹)
  set q2_03 := -r2_03 / (lam⁻¹ ^ 3 - lam⁻¹)
  let T : Jet3 :=
    ⟨⟨1, 0, q1_20, q1_11, q1_02, q1_30, 0, q1_12, q1_03⟩,
     ⟨0, 1, q2_20, q2_11, q2_02, q2_30, q2_21, 0, q2_03⟩⟩
  let Tinv : Jet3 :=
    ⟨⟨1, 0, -q1_20, -q1_11, -q1_02,
      2 * q1_20 ^ 2 + q1_11 * q2_20 - q1_30,
      3 * q1_20 * q1_11 + q1_11 * q2_11 + 2 * q1_02 * q2_20,
      2 * q1_20 * q1_02 + q1_11 ^ 2 + q1_11 * q2_02 + 2 * q1_02 * q2_11 - q1_12,
      q1_11 * q1_02 + 2 * q1_02 * q2_02 - q1_03⟩,
     ⟨0, 1, -q2_20, -q2_11, -q2_02,
      2 * q2_20 * q1_20 + q2_11 * q2_20 - q2_30,
      2 * q2_20 * q1_11 + q2_11 * q1_20 + q2_11 * q2_11 + 2 * q2_02 * q2_20 - q2_21,
      2 * q2_20 * q1_02 + q2_11 * q1_11 + q2_11 * q2_02 + 2 * q2_02 * q2_11,
      q2_11 * q1_02 + 2 * q2_02 ^ 2 - q2_03⟩⟩
  have hcancel : ∀ a d : ℝ, d ≠ 0 → a + (-a / d) * d = 0 := fun a d hd => by
    rw [div_mul_cancel₀ _ hd, add_neg_cancel]
  refine ⟨T, Tinv, c1, c2, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · ext <;> dsimp only [Jet3.comp3, Jet3.substPoly3, Jet3.id, Poly3.coord1, Poly3.coord2,
      Poly3.add, Poly3.smul, Poly3.mul3, T, Tinv] <;>
      simp only [zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one] <;> ring
  · ext <;> dsimp only [Jet3.comp3, Jet3.substPoly3, Jet3.id, Poly3.coord1, Poly3.coord2,
      Poly3.add, Poly3.smul, Poly3.mul3, T, Tinv] <;>
      simp only [zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one] <;> ring
  · exact birkhoff_conj_of_coeffs H lam hlam0 hH_lin.1 hH_lin.2.1 hH_lin.2.2.1 hH_lin.2.2.2
      q1_20 q1_11 q1_02 q2_20 q2_11 q2_02 q1_30 q1_12 q1_03 q2_30 q2_21 q2_03 c1 c2
      (hcancel _ _ (hne hl2)) (hcancel _ _ (hne' (by rwa [abs_one])))
      (hcancel _ _ (hne' (hli.trans hi2))) (hcancel _ _ (hne (hl2.trans hli)))
      (hcancel _ _ (hne (by rwa [abs_one]))) (hcancel _ _ (hne' hi2))
      (hcancel r1_30 _ (hne hl3)) rfl (hcancel r1_12 _ (hne' hli))
      (hcancel r1_03 _ (hne' (hli.trans hi3))) (hcancel r2_30 _ (hne (hl3.trans hli)))
      (hcancel r2_21 _ (hne hli)) rfl (hcancel r2_03 _ (hne' hi3))

/-- If `|a1 * t + a2 * t^2| ≤ M * |t|^3` near `0`, then `a1 = 0` and `a2 = 0`. -/
private lemma eq_zero_of_quad_O3 {a1 a2 M : ℝ} (hM0 : 0 ≤ M)
    (hcomb : ∀ᶠ t in 𝓝 (0 : ℝ), |a1 * t + a2 * t ^ 2| ≤ M * |t| ^ 3) :
    a1 = 0 ∧ a2 = 0 := by
  have ha1 : a1 = 0 := eq_zero_of_pow_O_succ (k := 1) (B := |a2| + M) (by
    filter_upwards [hcomb, Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with t ht h1
    have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h1
    have htri : |a1 * t ^ 1| ≤ |a1 * t + a2 * t ^ 2| + |a2| * |t| ^ 2 := by
      conv_lhs => rw [pow_one, ← add_sub_cancel_right (a1 * t) (a2 * t ^ 2)]
      exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_pow])
    have ht3 : |t| ^ 3 ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht1 (by omega)
    have hM_le : M * |t| ^ 3 ≤ M * |t| ^ 2 := mul_le_mul_of_nonneg_left ht3 hM0
    rw [show (1 : ℕ) + 1 = 2 from rfl]; linarith only [htri, ht, hM_le])
  have ha2 : a2 = 0 := eq_zero_of_pow_O_succ (k := 2) (B := M) (by
    filter_upwards [hcomb] with t ht
    rw [ha1, zero_mul, zero_add] at ht; exact ht)
  exact ⟨ha1, ha2⟩

-- On a line the four entries of the Jacobian are quadratic polynomials.
-- Keep the coefficients independent of the jet when taking the determinant.
private lemma det_coeffs {l m a b c d e f g h C : ℝ} (hlm : l * m = 1)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ),
      |(l + a * t + b * t ^ 2) * (m + c * t + d * t ^ 2) -
        (e * t + f * t ^ 2) * (g * t + h * t ^ 2) - 1| ≤ C * |t| ^ 3) :
    m * a + l * c = 0 ∧ m * b + l * d + a * c - e * g = 0 := by
  let r (t : ℝ) := a * d + b * c - e * h - f * g + t * (b * d - f * h)
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), |r t| ≤ |r 0| + 1 :=
    ((show ContinuousAt r 0 by unfold r; fun_prop).abs.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  apply eq_zero_of_quad_O3 (M := |C| + (|r 0| + 1)) (by positivity)
  filter_upwards [hdet, hr] with t ht ht'
  rw [show (m * a + l * c) * t + (m * b + l * d + a * c - e * g) * t ^ 2 =
      ((l + a * t + b * t ^ 2) * (m + c * t + d * t ^ 2) -
        (e * t + f * t ^ 2) * (g * t + h * t ^ 2) - 1) - r t * t ^ 3 by
    dsimp only [r]
    linear_combination -hlm]
  rw [add_mul |C|]
  refine (abs_sub _ _).trans (add_le_add
    (ht.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right ht' (by positivity)

/-- The x, y and xy coefficients of the area defect vanish. -/
private lemma area_coeffs {H : Jet3} {l m : ℝ} (hlm : l * m = 1)
    (hlin : H.p1.c10 = l ∧ H.p1.c01 = 0 ∧ H.p2.c10 = 0 ∧ H.p2.c01 = m)
    (hdet : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), |(H.jac z).det - 1| ≤ C * ‖z‖ ^ 3) :
    2 * m * H.p1.c20 + l * H.p2.c11 = 0 ∧
    m * H.p1.c11 + 2 * l * H.p2.c02 = 0 ∧
    m * H.p1.c21 + l * H.p2.c12 + 2 * (H.p1.c20 * H.p2.c02 - H.p1.c02 * H.p2.c20) = 0 := by
  obtain ⟨C, hC⟩ := hdet
  obtain ⟨h10, h01, h20, h21⟩ := hlin
  have along (u v : ℝ) := det_coeffs hlm
    (a := 2 * H.p1.c20 * u + H.p1.c11 * v)
    (b := 3 * H.p1.c30 * u ^ 2 + 2 * H.p1.c21 * u * v + H.p1.c12 * v ^ 2)
    (c := H.p2.c11 * u + 2 * H.p2.c02 * v)
    (d := H.p2.c21 * u ^ 2 + 2 * H.p2.c12 * u * v + 3 * H.p2.c03 * v ^ 2)
    (e := H.p1.c11 * u + 2 * H.p1.c02 * v)
    (f := H.p1.c21 * u ^ 2 + 2 * H.p1.c12 * u * v + 3 * H.p1.c03 * v ^ 2)
    (g := 2 * H.p2.c20 * u + H.p2.c11 * v)
    (h := 3 * H.p2.c30 * u ^ 2 + 2 * H.p2.c21 * u * v + H.p2.c12 * v ^ 2)
    (C := C * ‖(u, v)‖ ^ 3) (by
      have ht : Tendsto (fun t : ℝ => t • (u, v)) (𝓝 0) (𝓝 0) := by
        simpa only [zero_smul] using (show ContinuousAt (fun t : ℝ => t • (u, v)) 0 by fun_prop).tendsto
      filter_upwards [ht.eventually hC] with t ht'
      rw [Jet3.jac, Matrix.det_fin_two_of, norm_smul, Real.norm_eq_abs, mul_pow,
        mul_comm (|t| ^ 3), ← mul_assoc] at ht'
      dsimp only [Poly3.dx, Poly3.dy, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ht'
      rw [h10, h01, h20, h21] at ht'
      refine le_trans (le_of_eq ?_) ht'
      congr 4 <;> ring)
  have hx := along 1 0
  have hy := along 0 1
  have hz := (along 1 1).2
  simp only [one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, zero_add, add_zero] at hx hy hz
  exact ⟨by linear_combination hx.1, by linear_combination hy.1,
    by linear_combination (hz - hx.2 - hy.2) / 2⟩

-- The quadratic part of a change of coordinates tangent to the identity
-- has zero divergence here. Its two remaining contributions to the mixed
-- area coefficient cancel using lm = 1.
private lemma resonance_area {l m a b c A B C e F p q r u v w c₁ c₂ : ℝ}
    (hlm : l * m = 1) (hl : l ≠ 1) (hm : m ≠ 1)
    (hx : 2 * m * a + l * B = 0) (hy : m * b + 2 * l * C = 0)
    (hxy : m * e + l * F + 2 * (a * C - c * A) = 0)
    (ha : a + p * (l * l) = l * p) (hb : b + q = l * q) (hc : c + r * (m * m) = l * r)
    (hA : A + u * (l * l) = m * u) (hB : B + v = m * v) (hC : C + w * (m * m) = m * w)
    (he : e + p * (l * b + b * l) + q * (l * B + a * m) + r * (m * A + A * m) = c₁)
    (hF : F + u * (l * c + c * l) + v * (l * C + b * m) + w * (m * B + B * m) = c₂) :
    m * c₁ + l * c₂ = 0 := by
  have hx' : 2 * p + v = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hl.symm)
    linear_combination hx - 2 * m * ha - l * hB + (2 * p * (l - 1) - v) * hlm
  have hy' : 2 * w + q = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hm.symm)
    linear_combination hy - 2 * l * hC - m * hb + (2 * w * (m - 1) - q) * hlm
  have hdiag : 4 * a * C - b * B = 0 := by
    linear_combination 2 * l * C * hx - l * B * hy - (4 * a * C - b * B) * hlm
  have hmix : q * B + b * v + b * B = 0 := by
    linear_combination (B + v) * hb + l * q * hB + q * v * hlm
  have h₁ : m ^ 2 * q * a + l ^ 2 * v * C - 2 * a * C = 0 := by
    linear_combination (m * q * hx + l * v * hy - hmix - hdiag - (q * B + b * v) * hlm) / 2
  have h₂ : m ^ 2 * r * A + l ^ 2 * u * c + c * A = 0 := by
    linear_combination (A + l ^ 2 * u) * hc + l * r * hA - l * m * r * u * hlm
  linear_combination hxy + b * hx' + B * hy' + h₁ + 2 * h₂ +
    (2 * p * b + q * B + v * b + 2 * w * B) * hlm - m * he - l * hF

/-- Area preservation (`det DH(z) = 1 + O(‖z‖³)`) forces `lam⁻¹ * c1 + lam * c2 = 0` in the
degree-3 Birkhoff normal form. -/
theorem birkhoff_area_preserving {H T : Jet3} {lam c1 c2 : ℝ}
    (hlam0 : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hH_lin : H.p1.c10 = lam ∧ H.p1.c01 = 0 ∧ H.p2.c10 = 0 ∧ H.p2.c01 = lam⁻¹)
    (hT_lin : T.p1.c10 = 1 ∧ T.p1.c01 = 0 ∧ T.p2.c10 = 0 ∧ T.p2.c01 = 1)
    (hH_det : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), |(H.jac z).det - 1| ≤ C * ‖z‖ ^ 3)
    (hconj : T.comp3 H =
      (⟨⟨lam, 0, 0, 0, 0, 0, c1, 0, 0⟩, ⟨0, lam⁻¹, 0, 0, 0, 0, 0, c2, 0⟩⟩ : Jet3).comp3 T) :
    lam⁻¹ * c1 + lam * c2 = 0 := by
  have hlm := mul_inv_cancel₀ hlam0
  have hl : lam ≠ 1 := by intro e; simp [e] at hlam_lt
  obtain ⟨hx, hy, hxy⟩ := area_coeffs hlm hH_lin hH_det
  obtain ⟨h10, h01, h20, h21⟩ := hH_lin
  obtain ⟨ht10, ht01, ht20, ht21⟩ := hT_lin
  have ha := congrArg (fun J : Jet3 => J.p1.c20) hconj
  have hb := congrArg (fun J : Jet3 => J.p1.c11) hconj
  have hc := congrArg (fun J : Jet3 => J.p1.c02) hconj
  have hA := congrArg (fun J : Jet3 => J.p2.c20) hconj
  have hB := congrArg (fun J : Jet3 => J.p2.c11) hconj
  have hC := congrArg (fun J : Jet3 => J.p2.c02) hconj
  have he := congrArg (fun J : Jet3 => J.p1.c21) hconj
  have hF := congrArg (fun J : Jet3 => J.p2.c12) hconj
  dsimp only [Jet3.comp3, Jet3.substPoly3, Poly3.add, Poly3.smul, Poly3.mul3] at ha hb hc hA hB hC he hF
  simp only [h10, h01, h20, h21, ht10, ht01, ht20, ht21, zero_mul, mul_zero, add_zero,
    zero_add, one_mul, mul_one, hlm, ← mul_assoc lam lam⁻¹ lam⁻¹] at ha hb hc hA hB hC he hF
  rw [mul_comm T.p1.c21 lam, add_comm, add_right_inj] at he
  rw [mul_comm T.p2.c12 lam⁻¹, add_comm, add_right_inj] at hF
  exact resonance_area hlm hl (fun e => hl (inv_eq_one.mp e)) hx hy hxy ha hb hc hA hB hC he hF

-- In the first component of a commuting (respectively reversing) jet
-- only the x²y (respectively xy²) resonance is needed. The normal form
-- has no quadratic term, so quadratic coefficients of Q drop out.
private def normalJet (l a b : ℝ) : Jet3 :=
  ⟨⟨l, 0, 0, 0, 0, 0, a, 0, 0⟩, ⟨0, l⁻¹, 0, 0, 0, 0, 0, b, 0⟩⟩

private lemma subst_normal_c21 (P : Poly3) {l : ℝ} (hl : l ≠ 0) (a b : ℝ) :
    (Jet3.substPoly3 P (normalJet l a b)).c21 = P.c10 * a + P.c21 * l := by
  dsimp only [Jet3.substPoly3, normalJet, Poly3.add, Poly3.smul, Poly3.mul3]
  simp only [zero_mul, mul_zero, add_zero, mul_inv_cancel₀ hl, mul_one]

private lemma subst_normal_c12 (P : Poly3) {l : ℝ} (hl : l ≠ 0) (a b : ℝ) :
    (Jet3.substPoly3 P (normalJet l a b)).c12 = P.c01 * b + P.c12 * l⁻¹ := by
  dsimp only [Jet3.substPoly3, normalJet, Poly3.add, Poly3.smul, Poly3.mul3]
  simp only [zero_mul, mul_zero, add_zero, zero_add, ← mul_assoc l l⁻¹ l⁻¹, mul_inv_cancel₀ hl, one_mul]

private lemma normal_comp_c21 (Q : Jet3) (l a b : ℝ) (hz : Q.p1.c01 = 0) :
    ((normalJet l a b).comp3 Q).p1.c21 =
      l * Q.p1.c21 + a * (Q.p1.c10 * (Q.p1.c10 * Q.p2.c01)) := by
  dsimp only [Jet3.comp3, Jet3.substPoly3, normalJet, Poly3.add, Poly3.smul, Poly3.mul3]
  simp only [hz, mul_zero, zero_mul, add_zero]

private lemma normal_comp_c12 (Q : Jet3) (l a b : ℝ) (hz : Q.p1.c10 = 0) :
    ((normalJet l a b).comp3 Q).p1.c12 =
      l * Q.p1.c12 + a * (Q.p1.c01 * (Q.p1.c01 * Q.p2.c10)) := by
  dsimp only [Jet3.comp3, Jet3.substPoly3, normalJet, Poly3.add, Poly3.smul, Poly3.mul3]
  simp only [hz, mul_zero, zero_mul, zero_add, add_zero]

/-- Abstract normal-form conjugacy/reverser determinant lemma. -/
theorem birkhoff_nf_conj_det (Q : Jet3) {lam c1 c2 : ℝ}
    (hlam0 : lam ≠ 0) (hlam_lt : |lam| < 1) (hc1 : c1 ≠ 0)
    (harea : lam⁻¹ * c1 + lam * c2 = 0) (hQ_det_ne : (Q.jac 0).det ≠ 0) (f : Fin 2)
    (hrel : let Hnf : Jet3 := ⟨⟨lam, 0, 0, 0, 0, 0, c1, 0, 0⟩, ⟨0, lam⁻¹, 0, 0, 0, 0, 0, c2, 0⟩⟩
      (f = 0 → Q.comp3 Hnf = Hnf.comp3 Q) ∧ (f = 1 → Hnf.comp3 (Q.comp3 Hnf) = Q)) :
    (Q.jac 0).det = (-1 : ℝ) ^ f.val := by
  let N := normalJet lam c1 c2
  have hsq : lam * lam ≠ 1 := by
    rw [← sq, ← sq_abs]
    exact (pow_lt_one₀ (abs_nonneg _) hlam_lt (by decide)).ne
  rw [Jet3.jac_zero, Matrix.det_fin_two_of] at hQ_det_ne ⊢
  fin_cases f
  · have he : Q.comp3 N = N.comp3 Q := hrel.1 rfl
    have hz : Q.p1.c01 = 0 := by
      have h := congrArg (fun J : Jet3 => J.p1.c01) he
      simp only [Jet3.comp3, Jet3.subst_c01, N, normalJet, mul_zero, add_zero, zero_mul,
        zero_add] at h
      by_contra hn
      have hi := mul_left_cancel₀ hn (h.trans (mul_comm _ _))
      exact hsq ((congrArg (· * lam) hi.symm).trans (inv_mul_cancel₀ hlam0))
    rw [hz, zero_mul, sub_zero] at hQ_det_ne ⊢
    have h := congrArg (fun J : Jet3 => J.p1.c21) he
    rw [normal_comp_c21 Q _ _ _ hz] at h
    change (Jet3.substPoly3 Q.p1 N).c21 = _ at h
    rw [subst_normal_c21 _ hlam0, mul_comm _ lam, add_comm, mul_left_comm c1,
      ← mul_assoc Q.p1.c10 c1] at h
    exact mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul hQ_det_ne) hc1)
      ((add_left_cancel h).symm.trans (mul_one _).symm)
  · have he : N.comp3 (Q.comp3 N) = Q := hrel.2 rfl
    have hz : Q.p1.c10 = 0 := by
      have h := congrArg (fun J : Jet3 => J.p1.c10) he
      simp only [Jet3.comp3, Jet3.subst_c10, N, normalJet, mul_zero, add_zero, zero_mul] at h
      by_contra hn
      rw [mul_comm Q.p1.c10 lam, ← mul_assoc] at h
      exact hsq (mul_right_cancel₀ hn (h.trans (one_mul _).symm))
    rw [hz, zero_mul, zero_sub] at hQ_det_ne ⊢
    have hn : Q.p1.c01 * Q.p2.c10 ≠ 0 := neg_ne_zero.mp hQ_det_ne
    have hz' : (Q.comp3 N).p1.c10 = 0 := by
      simp only [Jet3.comp3, Jet3.subst_c10, N, normalJet, hz, zero_mul, mul_zero, add_zero]
    have h := congrArg (fun J : Jet3 => J.p1.c12) he
    rw [normal_comp_c12 _ _ _ _ hz'] at h
    simp only [Jet3.comp3, Jet3.subst_c01, Jet3.subst_c10, N, subst_normal_c12 _ hlam0] at h
    simp only [normalJet, mul_zero, add_zero, zero_add] at h
    rw [mul_add, mul_left_comm lam _ c2, mul_left_comm lam _ lam⁻¹, mul_inv_cancel₀ hlam0,
      mul_one, mul_mul_mul_comm _ _ Q.p2.c10, inv_mul_cancel₀ hlam0, mul_one,
      ← mul_assoc c1, mul_left_comm c1, mul_comm c1, eq_neg_of_add_eq_zero_right harea,
      mul_neg, add_comm (-_), add_assoc] at h
    have hp := neg_add_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))
    have hprod := mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul hn)
      (mul_ne_zero (inv_ne_zero hlam0) hc1)) (hp.symm.trans (mul_one _).symm)
    simp [hprod]

end BirkhoffNormalForm

end SmallParameterStandardMap.Rigidity.R08
