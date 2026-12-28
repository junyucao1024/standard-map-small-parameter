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

lemma matApp_mul_jet (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp (A * B) v = matApp A (matApp B v) := by
  ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma jac_comp3_zero (A B : Jet3) : (A.comp3 B).jac 0 = A.jac 0 * B.jac 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jet3.comp3, Jet3.substPoly3, Jet3.jac, Poly3.dx, Poly3.dy, Poly3.add, Poly3.smul,
      Poly3.mul3, Matrix.mul_apply, Fin.sum_univ_two]

/-- If `|a1 * t + a2 * t^2| ≤ M * |t|^3` near `0`, then `a1 = 0` and `a2 = 0`. -/
private lemma eq_zero_of_quad_O3 {a1 a2 M : ℝ} (hM0 : 0 ≤ M)
    (hcomb : ∀ᶠ t in 𝓝 (0 : ℝ), |a1 * t + a2 * t ^ 2| ≤ M * |t| ^ 3) :
    a1 = 0 ∧ a2 = 0 := by
  have ha1 : a1 = 0 := eq_zero_of_pow_O_succ (k := 1) (B := |a2| + M) (by
    filter_upwards [hcomb, Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with t ht h1
    have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h1
    have htri : |a1 * t ^ 1| ≤ |a1 * t + a2 * t ^ 2| + |a2| * |t| ^ 2 := by
      rw [show a1 * t ^ 1 = (a1 * t + a2 * t ^ 2) - a2 * t ^ 2 by ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_pow])
    have ht3 : |t| ^ 3 ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht1 (by omega)
    have hM_le : M * |t| ^ 3 ≤ M * |t| ^ 2 := mul_le_mul_of_nonneg_left ht3 hM0
    rw [show (1 : ℕ) + 1 = 2 from rfl]; linarith only [htri, ht, hM_le])
  have ha2 : a2 = 0 := eq_zero_of_pow_O_succ (k := 2) (B := M) (by
    filter_upwards [hcomb] with t ht
    rw [ha1, zero_mul, zero_add] at ht; exact ht)
  exact ⟨ha1, ha2⟩

/-- Abstract polynomial remainder identity used to avoid unfolding `let`-bound jet coefficients. -/
private lemma poly_det_rem_eq
    (lam c1 c2 u v t τ10 τ01 τ20 τ11 τ02 qH1 cH1 qH2 cH2 dA dB rH r0 Tdet : ℝ)
    (hlam0 : lam ≠ 0) :
    let aH := lam * u + t * qH1 + t ^ 2 * cH1
    let bH := lam⁻¹ * v + t * qH2 + t ^ 2 * cH2
    let aT := u + t * dA
    let bT := v + t * dB
    let a1 := τ10 * (lam - 1) * u + τ01 * (lam⁻¹ - 1) * v
    let a2 := τ10 * qH1 + τ01 * qH2 + τ20 * (lam ^ 2 - 1) * u ^ 2 +
      (-2 * (lam⁻¹ * c1 + lam * c2)) * u * v + τ02 * (lam⁻¹ ^ 2 - 1) * v ^ 2
    let rem :=
      (τ10 * cH1 + τ01 * cH2 +
       τ20 * (2 * lam * u * (qH1 + t * cH1) + t * (qH1 + t * cH1) ^ 2) +
       τ11 * (lam * u * (qH2 + t * cH2) + lam⁻¹ * v * (qH1 + t * cH1) +
         t * (qH1 + t * cH1) * (qH2 + t * cH2)) +
       τ02 * (2 * lam⁻¹ * v * (qH2 + t * cH2) + t * (qH2 + t * cH2) ^ 2) + rH) -
      (r0 +
       2 * (lam⁻¹ * c1 + lam * c2) * (u * dB + v * dA + t * dA * dB) +
       2 * (lam⁻¹ * c1 + lam * c2) * (aT * bT) *
         (τ10 * u + τ01 * v + t * (τ20 * u ^ 2 + τ11 * u * v + τ02 * v ^ 2) + t ^ 2 * r0) +
       3 * c1 * c2 * t * (aT ^ 2 * bT ^ 2) * Tdet)
    (1 + τ10 * (t * aH) + τ01 * (t * bH) +
      τ20 * (t * aH) ^ 2 + τ11 * (t * aH) * (t * bH) + τ02 * (t * bH) ^ 2 + t ^ 3 * rH) -
    ((1 + 2 * (lam⁻¹ * c1 + lam * c2) * (t ^ 2 * (aT * bT))) *
      (1 + τ10 * (t * u) + τ01 * (t * v) +
        τ20 * (t * u) ^ 2 + τ11 * (t * u) * (t * v) + τ02 * (t * v) ^ 2 + t ^ 3 * r0) +
      3 * c1 * c2 * (t ^ 4 * (aT ^ 2 * bT ^ 2)) * Tdet) =
    a1 * t + a2 * t ^ 2 + rem * t ^ 3 := by
  dsimp only; field_simp [hlam0]; ring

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
    simp only [Jet3.comp3, Jet3.substPoly3, Poly3.add, Poly3.smul, Poly3.mul3,
      h10, h01, h20, h21, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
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
  have hlam_ne1 : lam ≠ 1 := fun h => by rw [h] at hlam_lt; norm_num at hlam_lt
  have hlam_sq_ne1 : lam ^ 2 ≠ 1 := fun h => by
    have : |lam| ^ 2 = 1 := by rw [sq_abs, h]
    nlinarith [abs_nonneg lam]
  have hlam_cu_ne1 : lam ^ 3 ≠ 1 := fun h => by
    have : |lam| ^ 3 = 1 := by rw [← abs_pow, h]; norm_num
    nlinarith [abs_nonneg lam, sq_nonneg |lam|]
  have hlam_fo_ne1 : lam ^ 4 ≠ 1 := fun h => by
    have h4 : |lam| ^ 4 = 1 := by rw [← abs_pow, h]; norm_num
    have h2 : |lam| ^ 2 < 1 := by nlinarith [abs_nonneg lam]
    have h2' : (|lam| ^ 2) ^ 2 < 1 := by nlinarith [sq_nonneg |lam|]
    linarith [show (|lam| ^ 2) ^ 2 = |lam| ^ 4 by ring]
  have hd1 : lam ^ 2 - lam ≠ 0 := fun h => hlam_ne1 (mul_left_cancel₀ hlam0 (by linarith))
  have hd2 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam_ne1.symm
  have hd3 : lam⁻¹ ^ 2 - lam ≠ 0 := fun h => hlam_cu_ne1 (by
    have := congrArg (· * lam ^ 2) h; field_simp at this; linarith)
  have hd4 : lam ^ 2 - lam⁻¹ ≠ 0 := fun h => hlam_cu_ne1 (by
    have := congrArg (· * lam) h; field_simp at this; linarith)
  have hd5 : 1 - lam⁻¹ ≠ 0 := fun h => hlam_ne1 (by
    have := congrArg (· * lam) h; field_simp at this; linarith)
  have hd6 : lam⁻¹ ^ 2 - lam⁻¹ ≠ 0 := fun h => hlam_ne1 (by
    have := congrArg (· * lam ^ 2) h; field_simp at this; linarith)
  have hd7 : lam ^ 3 - lam ≠ 0 := fun h => hlam_sq_ne1 (mul_left_cancel₀ hlam0 (by linarith))
  have hd8 : lam⁻¹ - lam ≠ 0 := fun h => hlam_sq_ne1 (by
    have := congrArg (· * lam) h; field_simp at this; linarith)
  have hd9 : lam⁻¹ ^ 3 - lam ≠ 0 := fun h => hlam_fo_ne1 (by
    have := congrArg (· * lam ^ 3) h; field_simp at this; linarith)
  have hd10 : lam ^ 3 - lam⁻¹ ≠ 0 := fun h => hlam_fo_ne1 (by
    have := congrArg (· * lam) h; field_simp at this; linarith)
  have hd11 : lam - lam⁻¹ ≠ 0 := fun h => hlam_sq_ne1 (by
    have := congrArg (· * lam) h; field_simp at this; linarith)
  have hd12 : lam⁻¹ ^ 3 - lam⁻¹ ≠ 0 := fun h => hlam_sq_ne1 (by
    have := congrArg (· * lam ^ 3) h; field_simp at this; linarith)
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
  have hcancel : ∀ a d : ℝ, d ≠ 0 → a + (-a / d) * d = 0 := fun a d hd => by field_simp [hd]; ring
  refine ⟨T, Tinv, c1, c2, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · ext <;> simp only [Jet3.comp3, Jet3.substPoly3, Jet3.id, Poly3.coord1, Poly3.coord2,
      Poly3.add, Poly3.smul, Poly3.mul3, T, Tinv, zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one] <;> ring
  · ext <;> simp only [Jet3.comp3, Jet3.substPoly3, Jet3.id, Poly3.coord1, Poly3.coord2,
      Poly3.add, Poly3.smul, Poly3.mul3, T, Tinv, zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one] <;> ring
  · exact birkhoff_conj_of_coeffs H lam hlam0 hH_lin.1 hH_lin.2.1 hH_lin.2.2.1 hH_lin.2.2.2
      q1_20 q1_11 q1_02 q2_20 q2_11 q2_02 q1_30 q1_12 q1_03 q2_30 q2_21 q2_03 c1 c2
      (hcancel _ _ hd1) (hcancel _ _ hd2) (hcancel _ _ hd3)
      (hcancel _ _ hd4) (hcancel _ _ hd5) (hcancel _ _ hd6)
      (hcancel r1_30 _ hd7) rfl (hcancel r1_12 _ hd8) (hcancel r1_03 _ hd9)
      (hcancel r2_30 _ hd10) (hcancel r2_21 _ hd11) rfl (hcancel r2_03 _ hd12)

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
  let Hnf : Jet3 := ⟨⟨lam, 0, 0, 0, 0, 0, c1, 0, 0⟩, ⟨0, lam⁻¹, 0, 0, 0, 0, 0, c2, 0⟩⟩
  have hO4 : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      ‖T.eval (H.eval z) - Hnf.eval (T.eval z)‖ ≤ C * ‖z‖ ^ 4 := by
    obtain ⟨C1, h1⟩ := T.comp3_eval_O4 H
    obtain ⟨C2, h2⟩ := Hnf.comp3_eval_O4 T
    refine ⟨C1 + C2, ?_⟩
    filter_upwards [h1, h2] with z hz1 hz2
    calc ‖T.eval (H.eval z) - Hnf.eval (T.eval z)‖
        = ‖-((T.comp3 H).eval z - T.eval (H.eval z)) + ((Hnf.comp3 T).eval z - Hnf.eval (T.eval z))‖ := by
            rw [hconj]; congr 1; abel
      _ ≤ ‖(T.comp3 H).eval z - T.eval (H.eval z)‖ + ‖(Hnf.comp3 T).eval z - Hnf.eval (T.eval z)‖ :=
            (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ _ := by linarith
  have hF_an : AnalyticAt ℝ (fun z => T.eval (H.eval z)) 0 :=
    (show AnalyticAt ℝ T.eval (H.eval 0) by rw [show H.eval 0 = 0 from H.eval_zero]; exact T.analyticAt_eval 0).comp
      (H.analyticAt_eval 0)
  have hG_an : AnalyticAt ℝ (fun z => Hnf.eval (T.eval z)) 0 :=
    (show AnalyticAt ℝ Hnf.eval (T.eval 0) by rw [show T.eval 0 = 0 from T.eval_zero]; exact Hnf.analyticAt_eval 0).comp
      (T.analyticAt_eval 0)
  obtain ⟨Cd, hCd⟩ := fderiv_sub_O3_of_eval_O4 hF_an (by simp [Prod.zero_eq_mk])
    hG_an (by simp [Prod.zero_eq_mk]) hO4
  have hmat_O3 : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      |((T.jac (H.eval z)).det) - ((Hnf.jac (T.eval z)).det * (T.jac z).det)| ≤ C * ‖z‖ ^ 3 := by
    obtain ⟨Chd, hChd⟩ := hH_det
    have hcontM : Continuous (fun z => T.jac (H.eval z) * H.jac z) := by
      unfold Jet3.jac Jet3.eval Poly3.eval Poly3.dx Poly3.dy
      apply continuous_pi; intro i; apply continuous_pi; intro j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
    have hcontN : Continuous (fun z => Hnf.jac (T.eval z) * T.jac z) := by
      unfold Jet3.jac Jet3.eval Poly3.eval Poly3.dx Poly3.dy
      apply continuous_pi; intro i; apply continuous_pi; intro j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
    have hcontT : Continuous (fun z => (T.jac (H.eval z)).det) := by
      unfold Jet3.jac Jet3.eval Poly3.eval Poly3.dx Poly3.dy
      simp only [Matrix.det_fin_two]; fun_prop
    have hent : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
        let M := T.jac (H.eval z) * H.jac z
        let N := Hnf.jac (T.eval z) * T.jac z
        |M 0 0 - N 0 0| ≤ Cd * ‖z‖ ^ 3 ∧ |M 1 0 - N 1 0| ≤ Cd * ‖z‖ ^ 3 ∧
        |M 0 1 - N 0 1| ≤ Cd * ‖z‖ ^ 3 ∧ |M 1 1 - N 1 1| ≤ Cd * ‖z‖ ^ 3 := by
      filter_upwards [hCd] with z hz
      have hchain : ∀ v : ℝ × ℝ,
          fderiv ℝ (fun w => T.eval (H.eval w)) z v = matApp (T.jac (H.eval z) * H.jac z) v ∧
          fderiv ℝ (fun w => Hnf.eval (T.eval w)) z v = matApp (Hnf.jac (T.eval z) * T.jac z) v := by
        intro v
        have h1 : fderiv ℝ (fun w => T.eval (H.eval w)) z =
            (fderiv ℝ T.eval (H.eval z)).comp (fderiv ℝ H.eval z) :=
          fderiv_comp z (T.analyticAt_eval _).differentiableAt (H.analyticAt_eval _).differentiableAt
        have h2 : fderiv ℝ (fun w => Hnf.eval (T.eval w)) z =
            (fderiv ℝ Hnf.eval (T.eval z)).comp (fderiv ℝ T.eval z) :=
          fderiv_comp z (Hnf.analyticAt_eval _).differentiableAt (T.analyticAt_eval _).differentiableAt
        refine ⟨?_, ?_⟩
        · rw [h1, ContinuousLinearMap.comp_apply, H.fderiv_eval_apply, T.fderiv_eval_apply, ← matApp_mul_jet]
        · rw [h2, ContinuousLinearMap.comp_apply, T.fderiv_eval_apply, Hnf.fderiv_eval_apply, ← matApp_mul_jet]
      have hb1 := hz (1, 0); have hb2 := hz (0, 1)
      rw [(hchain (1, 0)).1, (hchain (1, 0)).2] at hb1
      rw [(hchain (0, 1)).1, (hchain (0, 1)).2] at hb2
      have hn1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have hn2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hn1, mul_one] at hb1; rw [hn2, mul_one] at hb2
      have he1 : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
          matApp A (1, 0) - matApp B (1, 0) = (A 0 0 - B 0 0, A 1 0 - B 1 0) := fun A B => by
        ext <;> simp [matApp]
      have he2 : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
          matApp A (0, 1) - matApp B (0, 1) = (A 0 1 - B 0 1, A 1 1 - B 1 1) := fun A B => by
        ext <;> simp [matApp]
      rw [he1, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb1
      rw [he2, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb2
      exact ⟨(le_max_left _ _).trans hb1, (le_max_right _ _).trans hb1,
        (le_max_left _ _).trans hb2, (le_max_right _ _).trans hb2⟩
    have hbdM : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
        let M := T.jac (H.eval z) * H.jac z
        let N := Hnf.jac (T.eval z) * T.jac z
        |M 0 0| ≤ B ∧ |M 0 1| ≤ B ∧ |N 1 1| ≤ B ∧ |N 1 0| ≤ B ∧ |(T.jac (H.eval z)).det| ≤ B := by
      let M0 := T.jac (H.eval 0) * H.jac 0
      let N0 := Hnf.jac (T.eval 0) * T.jac 0
      let B := |M0 0 0| + |M0 0 1| + |N0 1 1| + |N0 1 0| + |(T.jac (H.eval 0)).det| + 1
      refine ⟨B, by positivity, ?_⟩
      have hc1 : ContinuousAt (fun z => |(T.jac (H.eval z) * H.jac z) 0 0|) 0 :=
        ((continuous_apply 0).comp ((continuous_apply 0).comp hcontM)).abs.continuousAt
      have hc2 : ContinuousAt (fun z => |(T.jac (H.eval z) * H.jac z) 0 1|) 0 :=
        ((continuous_apply 1).comp ((continuous_apply 0).comp hcontM)).abs.continuousAt
      have hc3 : ContinuousAt (fun z => |(Hnf.jac (T.eval z) * T.jac z) 1 1|) 0 :=
        ((continuous_apply 1).comp ((continuous_apply 1).comp hcontN)).abs.continuousAt
      have hc4 : ContinuousAt (fun z => |(Hnf.jac (T.eval z) * T.jac z) 1 0|) 0 :=
        ((continuous_apply 0).comp ((continuous_apply 1).comp hcontN)).abs.continuousAt
      have hc5 : ContinuousAt (fun z => |(T.jac (H.eval z)).det|) 0 := hcontT.abs.continuousAt
      have hB1 : |M0 0 0| < B := by dsimp only [B]; linarith [abs_nonneg (M0 0 1), abs_nonneg (N0 1 1), abs_nonneg (N0 1 0), abs_nonneg (T.jac (H.eval 0)).det]
      have hB2 : |M0 0 1| < B := by dsimp only [B]; linarith [abs_nonneg (M0 0 0), abs_nonneg (N0 1 1), abs_nonneg (N0 1 0), abs_nonneg (T.jac (H.eval 0)).det]
      have hB3 : |N0 1 1| < B := by dsimp only [B]; linarith [abs_nonneg (M0 0 0), abs_nonneg (M0 0 1), abs_nonneg (N0 1 0), abs_nonneg (T.jac (H.eval 0)).det]
      have hB4 : |N0 1 0| < B := by dsimp only [B]; linarith [abs_nonneg (M0 0 0), abs_nonneg (M0 0 1), abs_nonneg (N0 1 1), abs_nonneg (T.jac (H.eval 0)).det]
      have hB5 : |(T.jac (H.eval 0)).det| < B := by dsimp only [B]; linarith [abs_nonneg (M0 0 0), abs_nonneg (M0 0 1), abs_nonneg (N0 1 1), abs_nonneg (N0 1 0)]
      filter_upwards [hc1.eventually (gt_mem_nhds hB1), hc2.eventually (gt_mem_nhds hB2),
        hc3.eventually (gt_mem_nhds hB3), hc4.eventually (gt_mem_nhds hB4),
        hc5.eventually (gt_mem_nhds hB5)] with z h1 h2 h3 h4 h5
      exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le⟩
    obtain ⟨B, hB0, hB⟩ := hbdM
    refine ⟨4 * B * |Cd| + B * |Chd|, ?_⟩
    filter_upwards [hent, hB, hChd] with z ⟨e00, e10, e01, e11⟩ ⟨b1, b2, b3, b4, b5⟩ hdet
    set M := T.jac (H.eval z) * H.jac z
    set N := Hnf.jac (T.eval z) * T.jac z
    have hn3 : 0 ≤ ‖z‖ ^ 3 := pow_nonneg (norm_nonneg z) 3
    have hdetMN : |M.det - N.det| ≤ 4 * B * |Cd| * ‖z‖ ^ 3 := by
      have hid : M.det - N.det =
          (M 0 0 - N 0 0) * N 1 1 + M 0 0 * (M 1 1 - N 1 1) -
          (M 0 1 - N 0 1) * N 1 0 - M 0 1 * (M 1 0 - N 1 0) := by
        simp only [Matrix.det_fin_two]; ring
      rw [hid]
      have hCd_le : Cd * ‖z‖ ^ 3 ≤ |Cd| * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) hn3
      calc _ ≤ |(M 0 0 - N 0 0) * N 1 1 + M 0 0 * (M 1 1 - N 1 1) - (M 0 1 - N 0 1) * N 1 0| +
              |M 0 1 * (M 1 0 - N 1 0)| := abs_sub _ _
        _ ≤ |(M 0 0 - N 0 0) * N 1 1 + M 0 0 * (M 1 1 - N 1 1)| + |(M 0 1 - N 0 1) * N 1 0| +
              |M 0 1 * (M 1 0 - N 1 0)| := by gcongr; exact abs_sub _ _
        _ ≤ |(M 0 0 - N 0 0) * N 1 1| + |M 0 0 * (M 1 1 - N 1 1)| + |(M 0 1 - N 0 1) * N 1 0| +
              |M 0 1 * (M 1 0 - N 1 0)| := by gcongr; exact abs_add_le _ _
        _ = |M 0 0 - N 0 0| * |N 1 1| + |M 0 0| * |M 1 1 - N 1 1| +
              |M 0 1 - N 0 1| * |N 1 0| + |M 0 1| * |M 1 0 - N 1 0| := by simp only [abs_mul]
        _ ≤ (|Cd| * ‖z‖ ^ 3) * B + B * (|Cd| * ‖z‖ ^ 3) + (|Cd| * ‖z‖ ^ 3) * B + B * (|Cd| * ‖z‖ ^ 3) := by
              gcongr <;> linarith
        _ = 4 * B * |Cd| * ‖z‖ ^ 3 := by ring
    have hdetM : M.det = (T.jac (H.eval z)).det * (H.jac z).det := Matrix.det_mul _ _
    have hdetN : N.det = (Hnf.jac (T.eval z)).det * (T.jac z).det := Matrix.det_mul _ _
    have hsplit : (T.jac (H.eval z)).det - N.det =
        (M.det - N.det) - (T.jac (H.eval z)).det * ((H.jac z).det - 1) := by rw [hdetM]; ring
    rw [← hdetN, hsplit]
    have h2 : |(T.jac (H.eval z)).det * ((H.jac z).det - 1)| ≤ B * |Chd| * ‖z‖ ^ 3 := by
      rw [abs_mul]
      calc _ ≤ B * (Chd * ‖z‖ ^ 3) := mul_le_mul b5 hdet (abs_nonneg _) hB0
        _ ≤ B * (|Chd| * ‖z‖ ^ 3) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_abs_self _) hn3) hB0
        _ = _ := by ring
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨Cdet, hCdet⟩ := hmat_O3
  rcases hH_lin with ⟨hH10, hH01, hH20, hH21⟩
  rcases hT_lin with ⟨hT10, hT01, hT20, hT21⟩
  let τ10 := 2 * T.p1.c20 + T.p2.c11
  let τ01 := T.p1.c11 + 2 * T.p2.c02
  let τ20 := 3 * T.p1.c30 + 2 * T.p1.c20 * T.p2.c11 + T.p2.c21 - 2 * T.p1.c11 * T.p2.c20
  let τ11 := 2 * T.p1.c21 + 4 * T.p1.c20 * T.p2.c02 + 2 * T.p2.c12 - 4 * T.p1.c02 * T.p2.c20
  let τ02 := T.p1.c12 + 2 * T.p1.c11 * T.p2.c02 + 3 * T.p2.c03 - 2 * T.p1.c02 * T.p2.c11
  let rT : ℝ → ℝ → ℝ → ℝ := fun a b t =>
    (3 * T.p1.c30 * a ^ 2 + 2 * T.p1.c21 * a * b + T.p1.c12 * b ^ 2) *
      (T.p2.c11 * a + 2 * T.p2.c02 * b + t * (T.p2.c21 * a ^ 2 + 2 * T.p2.c12 * a * b + 3 * T.p2.c03 * b ^ 2)) +
    (2 * T.p1.c20 * a + T.p1.c11 * b) * (T.p2.c21 * a ^ 2 + 2 * T.p2.c12 * a * b + 3 * T.p2.c03 * b ^ 2) -
    (T.p1.c21 * a ^ 2 + 2 * T.p1.c12 * a * b + 3 * T.p1.c03 * b ^ 2) *
      (2 * T.p2.c20 * a + T.p2.c11 * b + t * (3 * T.p2.c30 * a ^ 2 + 2 * T.p2.c21 * a * b + T.p2.c12 * b ^ 2)) -
    (T.p1.c11 * a + 2 * T.p1.c02 * b) * (3 * T.p2.c30 * a ^ 2 + 2 * T.p2.c21 * a * b + T.p2.c12 * b ^ 2)
  have hTdet_scale : ∀ a b t : ℝ, (T.jac (t * a, t * b)).det =
      1 + τ10 * (t * a) + τ01 * (t * b) +
      τ20 * (t * a) ^ 2 + τ11 * (t * a) * (t * b) + τ02 * (t * b) ^ 2 + t ^ 3 * rT a b t := fun a b t => by
    simp only [Jet3.jac, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Poly3.dx, Poly3.dy,
      τ10, τ01, τ20, τ11, τ02, rT, hT10, hT01, hT20, hT21]; ring
  have hdeg1_2 : ∀ u v : ℝ,
      τ10 * (lam - 1) * u + τ01 * (lam⁻¹ - 1) * v = 0 ∧
      (τ10 = 0 → τ01 = 0 →
        τ20 * (lam ^ 2 - 1) * u ^ 2 + (-2 * (lam⁻¹ * c1 + lam * c2)) * u * v +
          τ02 * (lam⁻¹ ^ 2 - 1) * v ^ 2 = 0) := by
    intro u v
    let g : ℝ → ℝ := fun t =>
      (T.jac (H.eval (t * u, t * v))).det -
        (Hnf.jac (T.eval (t * u, t * v))).det * (T.jac (t * u, t * v)).det
    have hcont : ContinuousAt (fun t : ℝ => (t * u, t * v)) 0 := by fun_prop
    have htend : Tendsto (fun t : ℝ => (t * u, t * v)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
      simpa [Prod.zero_eq_mk] using hcont.tendsto
    have hg_O3 : ∀ᶠ t in 𝓝 (0 : ℝ), |g t| ≤ (Cdet * ‖(u, v)‖ ^ 3) * |t| ^ 3 := by
      filter_upwards [htend.eventually hCdet] with t ht
      have hnorm : ‖(t * u, t * v)‖ = |t| * ‖(u, v)‖ := by
        rw [show (t * u, t * v) = t • (u, v) from rfl, norm_smul, Real.norm_eq_abs]
      rw [hnorm, mul_pow] at ht; dsimp only [g]; linarith
    let qH1 := H.p1.c20 * u ^ 2 + H.p1.c11 * u * v + H.p1.c02 * v ^ 2
    let cH1 := H.p1.c30 * u ^ 3 + H.p1.c21 * u ^ 2 * v + H.p1.c12 * u * v ^ 2 + H.p1.c03 * v ^ 3
    let qH2 := H.p2.c20 * u ^ 2 + H.p2.c11 * u * v + H.p2.c02 * v ^ 2
    let cH2 := H.p2.c30 * u ^ 3 + H.p2.c21 * u ^ 2 * v + H.p2.c12 * u * v ^ 2 + H.p2.c03 * v ^ 3
    let aH : ℝ → ℝ := fun t => lam * u + t * qH1 + t ^ 2 * cH1
    let bH : ℝ → ℝ := fun t => lam⁻¹ * v + t * qH2 + t ^ 2 * cH2
    let dA : ℝ → ℝ := fun t => (T.p1.c20 * u ^ 2 + T.p1.c11 * u * v + T.p1.c02 * v ^ 2) +
      t * (T.p1.c30 * u ^ 3 + T.p1.c21 * u ^ 2 * v + T.p1.c12 * u * v ^ 2 + T.p1.c03 * v ^ 3)
    let dB : ℝ → ℝ := fun t => (T.p2.c20 * u ^ 2 + T.p2.c11 * u * v + T.p2.c02 * v ^ 2) +
      t * (T.p2.c30 * u ^ 3 + T.p2.c21 * u ^ 2 * v + T.p2.c12 * u * v ^ 2 + T.p2.c03 * v ^ 3)
    let aT : ℝ → ℝ := fun t => u + t * dA t
    let bT : ℝ → ℝ := fun t => v + t * dB t
    let a1 := τ10 * (lam - 1) * u + τ01 * (lam⁻¹ - 1) * v
    let a2 := τ10 * qH1 + τ01 * qH2 + τ20 * (lam ^ 2 - 1) * u ^ 2 +
      (-2 * (lam⁻¹ * c1 + lam * c2)) * u * v + τ02 * (lam⁻¹ ^ 2 - 1) * v ^ 2
    let rem : ℝ → ℝ := fun t =>
      (τ10 * cH1 + τ01 * cH2 +
       τ20 * (2 * lam * u * (qH1 + t * cH1) + t * (qH1 + t * cH1) ^ 2) +
       τ11 * (lam * u * (qH2 + t * cH2) + lam⁻¹ * v * (qH1 + t * cH1) +
         t * (qH1 + t * cH1) * (qH2 + t * cH2)) +
       τ02 * (2 * lam⁻¹ * v * (qH2 + t * cH2) + t * (qH2 + t * cH2) ^ 2) +
       rT (aH t) (bH t) t) -
      (rT u v t +
       2 * (lam⁻¹ * c1 + lam * c2) * (u * dB t + v * dA t + t * dA t * dB t) +
       2 * (lam⁻¹ * c1 + lam * c2) * (aT t * bT t) *
         (τ10 * u + τ01 * v + t * (τ20 * u ^ 2 + τ11 * u * v + τ02 * v ^ 2) + t ^ 2 * rT u v t) +
       3 * c1 * c2 * t * (aT t ^ 2 * bT t ^ 2) * (T.jac (t * u, t * v)).det)
    have hrem_eq : ∀ t : ℝ, g t = a1 * t + a2 * t ^ 2 + rem t * t ^ 3 := fun t => by
      have hHpair : H.eval (t * u, t * v) = (t * aH t, t * bH t) := by
        ext <;> simp only [Jet3.eval, Poly3.eval, aH, bH, qH1, cH1, qH2, cH2, hH10, hH01, hH20, hH21] <;> ring
      have hTpair : T.eval (t * u, t * v) = (t * aT t, t * bT t) := by
        ext <;> simp only [Jet3.eval, Poly3.eval, aT, bT, dA, dB, hT10, hT01, hT20, hT21] <;> ring
      have hHnf_det : (Hnf.jac (T.eval (t * u, t * v))).det =
          1 + 2 * (lam⁻¹ * c1 + lam * c2) * (t ^ 2 * (aT t * bT t)) +
            3 * c1 * c2 * (t ^ 4 * (aT t ^ 2 * bT t ^ 2)) := by
        rw [hTpair]
        -- Keep the coordinates atomic while normalizing the determinant.
        generalize aT t = a, bT t = b
        simp only [Hnf, Jet3.jac, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Poly3.dx, Poly3.dy]
        field_simp [hlam0]; ring
      dsimp only [g]; rw [hHpair, hTdet_scale (aH t) (bH t) t, hHnf_det]
      have hprod : (1 + 2 * (lam⁻¹ * c1 + lam * c2) * (t ^ 2 * (aT t * bT t)) +
          3 * c1 * c2 * (t ^ 4 * (aT t ^ 2 * bT t ^ 2))) * (T.jac (t * u, t * v)).det =
          (1 + 2 * (lam⁻¹ * c1 + lam * c2) * (t ^ 2 * (aT t * bT t))) *
            (1 + τ10 * (t * u) + τ01 * (t * v) +
              τ20 * (t * u) ^ 2 + τ11 * (t * u) * (t * v) + τ02 * (t * v) ^ 2 + t ^ 3 * rT u v t) +
          3 * c1 * c2 * (t ^ 4 * (aT t ^ 2 * bT t ^ 2)) * (T.jac (t * u, t * v)).det := by
        conv_lhs => rw [add_mul]; lhs; rw [hTdet_scale u v t]
      rw [hprod]
      exact poly_det_rem_eq lam c1 c2 u v t τ10 τ01 τ20 τ11 τ02 qH1 cH1 qH2 cH2 (dA t) (dB t)
        (rT (aH t) (bH t) t) (rT u v t) (T.jac (t * u, t * v)).det hlam0
    have hrem_c : ContinuousAt rem 0 := by
      dsimp only [rem, rT, aH, bH, aT, bT, dA, dB, Jet3.jac, Matrix.det_fin_two, Poly3.dx, Poly3.dy]
      fun_prop
    have hM : ∀ᶠ t in 𝓝 (0 : ℝ), |rem t| ≤ |rem 0| + 1 :=
      (hrem_c.abs.eventually (gt_mem_nhds (by linarith : |rem 0| < |rem 0| + 1))).mono fun _ h => h.le
    set M := |Cdet * ‖(u, v)‖ ^ 3| + (|rem 0| + 1)
    have hM0 : 0 ≤ M := by positivity
    have hcomb : ∀ᶠ t in 𝓝 (0 : ℝ), |a1 * t + a2 * t ^ 2| ≤ M * |t| ^ 3 := by
      filter_upwards [hg_O3, hM] with t ht hmt
      rw [eq_sub_of_add_eq (hrem_eq t).symm]
      have h1' : |g t - rem t * t ^ 3| ≤ |g t| + |rem t| * |t| ^ 3 :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_pow])
      have h2' : |rem t| * |t| ^ 3 ≤ (|rem 0| + 1) * |t| ^ 3 :=
        mul_le_mul_of_nonneg_right hmt (pow_nonneg (abs_nonneg t) 3)
      have h3' : Cdet * ‖(u, v)‖ ^ 3 * |t| ^ 3 ≤ |Cdet * ‖(u, v)‖ ^ 3| * |t| ^ 3 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (abs_nonneg t) 3)
      exact h1'.trans (by linarith only [ht, h2', h3'])
    obtain ⟨ha1, ha2⟩ := eq_zero_of_quad_O3 hM0 hcomb
    refine ⟨ha1, fun h10 h01 => ?_⟩
    dsimp only [a2] at ha2
    rw [h10, h01, zero_mul, zero_mul, zero_add, zero_add] at ha2
    exact ha2
  have hlam_ne1 : lam ≠ 1 := fun h => by rw [h] at hlam_lt; norm_num at hlam_lt
  have hτ10 : τ10 = 0 := by
    have h := (hdeg1_2 1 0).1; simp only [mul_one, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hlam_ne1)
  have hτ01 : τ01 = 0 := by
    have h := (hdeg1_2 0 1).1; simp only [mul_zero, zero_add, mul_one] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr fun heq => hlam_ne1 (inv_eq_one.mp heq))
  have h10 := (hdeg1_2 1 0).2 hτ10 hτ01
  have h01 := (hdeg1_2 0 1).2 hτ10 hτ01
  have h11 := (hdeg1_2 1 1).2 hτ10 hτ01
  linarith only [h10, h01, h11]

/-- Abstract normal-form conjugacy/reverser determinant lemma. -/
theorem birkhoff_nf_conj_det (Q : Jet3) {lam c1 c2 : ℝ}
    (hlam0 : lam ≠ 0) (hlam_lt : |lam| < 1) (hc1 : c1 ≠ 0)
    (harea : lam⁻¹ * c1 + lam * c2 = 0) (hQ_det_ne : (Q.jac 0).det ≠ 0) (f : Fin 2)
    (hrel : let Hnf : Jet3 := ⟨⟨lam, 0, 0, 0, 0, 0, c1, 0, 0⟩, ⟨0, lam⁻¹, 0, 0, 0, 0, 0, c2, 0⟩⟩
      (f = 0 → Q.comp3 Hnf = Hnf.comp3 Q) ∧ (f = 1 → Hnf.comp3 (Q.comp3 Hnf) = Q)) :
    (Q.jac 0).det = (-1 : ℝ) ^ f.val := by
  let Hnf : Jet3 := ⟨⟨lam, 0, 0, 0, 0, 0, c1, 0, 0⟩, ⟨0, lam⁻¹, 0, 0, 0, 0, 0, c2, 0⟩⟩
  have hne : lam ≠ 1 ∧ lam ^ 2 ≠ 1 ∧ lam ^ 3 ≠ 1 := by
    refine ⟨fun h => by rw [h] at hlam_lt; norm_num at hlam_lt, fun h => ?_, fun h => ?_⟩
    · have : |lam| ^ 2 = 1 := by rw [sq_abs, h]
      nlinarith [abs_nonneg lam]
    · have : |lam| ^ 3 = 1 := by rw [← abs_pow, h]; norm_num
      nlinarith [abs_nonneg lam, sq_nonneg |lam|]
  have hdiv : ∀ {a b : ℝ}, a * b = 0 → b ≠ 0 → a = 0 := fun h hb => (mul_eq_zero.mp h).resolve_right hb
  have hd_l1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hne.1
  have hd_1l : 1 - lam ≠ 0 := sub_ne_zero.mpr hne.1.symm
  have hd_l2 : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hne.2.1
  have hd_l3 : lam ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hne.2.2
  have hd_li : lam - lam⁻¹ ≠ 0 := fun h => hne.2.1 (by have := congrArg (· * lam) h; field_simp at this; linarith)
  have hd_il : lam⁻¹ - lam ≠ 0 := fun h => hd_li (by linarith)
  have hd_l2l : lam ^ 2 - lam ≠ 0 := fun h => hne.1 (mul_left_cancel₀ hlam0 (by linarith))
  have hd_i2l : lam⁻¹ ^ 2 - lam ≠ 0 := fun h => hne.2.2 (by have := congrArg (· * lam ^ 2) h; field_simp at this; linarith)
  have hd_l2i : lam ^ 2 - lam⁻¹ ≠ 0 := fun h => hne.2.2 (by have := congrArg (· * lam) h; field_simp at this; linarith)
  have hd_1i : 1 - lam⁻¹ ≠ 0 := fun h => hne.1 (by have := congrArg (· * lam) h; field_simp at this; linarith)
  have hd_i1 : lam⁻¹ - 1 ≠ 0 := fun h => hd_1i (by linarith)
  have hd_i2i : lam⁻¹ ^ 2 - lam⁻¹ ≠ 0 := fun h => hne.1 (by have := congrArg (· * lam ^ 2) h; field_simp at this; linarith)
  have hd_i21 : lam⁻¹ ^ 2 - 1 ≠ 0 := fun h => hne.2.1 (by have := congrArg (· * lam ^ 2) h; field_simp at this; linarith)
  have hd_i31 : lam⁻¹ ^ 3 - 1 ≠ 0 := fun h => hne.2.2 (by have := congrArg (· * lam ^ 3) h; field_simp at this; linarith)
  fin_cases f
  · have hQH : Q.comp3 Hnf = Hnf.comp3 Q := hrel.1 rfl
    have h01 : Q.p1.c01 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p1.c01) hQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_il
    have h10 : Q.p2.c10 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p2.c10) hQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_li
    have hq1_20 : Q.p1.c20 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p1.c20) hQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h01, h10, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_l2l
    have hq1_11 : Q.p1.c11 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p1.c11) hQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h01, h10, zero_mul, mul_zero, add_zero, zero_add] at h
      field_simp [hlam0] at h ⊢; linarith) hd_1l
    have hq1_02 : Q.p1.c02 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p1.c02) hQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h01, h10, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_i2l
    have hq2_20 : Q.p2.c20 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p2.c20) hQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h01, h10, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_l2i
    have hq2_11 : Q.p2.c11 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p2.c11) hQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h01, h10, zero_mul, mul_zero, add_zero, zero_add] at h
      field_simp [hlam0] at h ⊢; linarith) hd_1i
    have hq2_02 : Q.p2.c02 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p2.c02) hQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h01, h10, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_i2i
    have h21 := congrArg (fun J : Jet3 => J.p1.c21) hQH
    simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3,
      h01, h10, hq1_20, hq1_11, hq1_02, hq2_20, hq2_11, hq2_02, zero_mul, mul_zero, add_zero, zero_add] at h21
    have hdet_eq : (Q.jac 0).det = Q.p1.c10 * Q.p2.c01 := by
      simp [Jet3.jac, Matrix.det_fin_two, Poly3.dx, Poly3.dy, h01, h10]
    have hα_ne : Q.p1.c10 ≠ 0 := fun h => hQ_det_ne (by rw [hdet_eq, h, zero_mul])
    have hprod1 : Q.p1.c10 * Q.p2.c01 = 1 := by
      have := (mul_eq_zero.mp (show Q.p1.c10 * c1 * (1 - Q.p1.c10 * Q.p2.c01) = 0 by
        field_simp [hlam0] at h21; nlinarith)).resolve_left (mul_ne_zero hα_ne hc1); linarith
    simp [hdet_eq, hprod1]
  · have hHQH : Hnf.comp3 (Q.comp3 Hnf) = Q := hrel.2 rfl
    have h10 : Q.p1.c10 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p1.c10) hHQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_l2
    have h01 : Q.p2.c01 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p2.c01) hHQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_i21
    have hq1_20 : Q.p1.c20 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p1.c20) hHQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h10, h01, zero_mul, mul_zero, add_zero, zero_add] at h; linarith) hd_l3
    have hq1_11 : Q.p1.c11 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p1.c11) hHQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h10, h01, zero_mul, mul_zero, add_zero, zero_add] at h
      field_simp [hlam0] at h ⊢; linarith) hd_l1
    have hq1_02 : Q.p1.c02 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p1.c02) hHQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h10, h01, zero_mul, mul_zero, add_zero, zero_add] at h
      field_simp [hlam0] at h ⊢; linarith) hd_i1
    have hq2_20 : Q.p2.c20 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p2.c20) hHQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h10, h01, zero_mul, mul_zero, add_zero, zero_add] at h
      field_simp [hlam0] at h ⊢; linarith) hd_l1
    have hq2_11 : Q.p2.c11 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p2.c11) hHQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h10, h01, zero_mul, mul_zero, add_zero, zero_add] at h
      field_simp [hlam0] at h ⊢; linarith) hd_i1
    have hq2_02 : Q.p2.c02 = 0 := hdiv (by
      have h := congrArg (fun J : Jet3 => J.p2.c02) hHQH
      simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3, h10, h01, zero_mul, mul_zero, add_zero, zero_add] at h
      field_simp [hlam0] at h ⊢; linarith) hd_i31
    have h12 := congrArg (fun J : Jet3 => J.p1.c12) hHQH
    simp only [Jet3.comp3, Jet3.substPoly3, Hnf, Poly3.add, Poly3.smul, Poly3.mul3,
      h10, h01, hq1_20, hq1_11, hq1_02, hq2_20, hq2_11, hq2_02, zero_mul, mul_zero, add_zero, zero_add] at h12
    have hdet_eq : (Q.jac 0).det = -(Q.p1.c01 * Q.p2.c10) := by
      simp [Jet3.jac, Matrix.det_fin_two, Poly3.dx, Poly3.dy, h10, h01]
    have hβ_ne : Q.p1.c01 ≠ 0 := fun h => hQ_det_ne (by rw [hdet_eq, h, zero_mul, neg_zero])
    have hc2_eq : lam * c2 = -(lam⁻¹ * c1) := by linarith
    have hprod1 : Q.p1.c01 * Q.p2.c10 = 1 := by
      have h12' : lam * Q.p1.c01 * c2 + c1 * Q.p1.c01 ^ 2 * Q.p2.c10 * lam⁻¹ = 0 := by
        field_simp [hlam0] at h12 ⊢; linarith
      have hmul : Q.p1.c01 * lam⁻¹ * c1 * (Q.p1.c01 * Q.p2.c10 - 1) = 0 := by
        have : Q.p1.c01 * (lam * c2) + c1 * Q.p1.c01 ^ 2 * Q.p2.c10 * lam⁻¹ = 0 := by linarith
        rw [hc2_eq] at this; linarith
      have := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero hβ_ne (inv_ne_zero hlam0)) hc1)
      linarith
    simp [hdet_eq, hprod1]

end BirkhoffNormalForm

end SmallParameterStandardMap.Rigidity.R08
