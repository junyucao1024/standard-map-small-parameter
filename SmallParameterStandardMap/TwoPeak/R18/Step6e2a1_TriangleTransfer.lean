module

public import SmallParameterStandardMap.Excursions.R12
public import SmallParameterStandardMap.TwoPeak.R18.Step6e1a_PairDef

@[expose] public section

/-!
# `R18` Step 6e2a1: Deterministic Unipotent-Frame Triangle Transfer Bound (`R04` L112, `R12` L119)

Proves `transferMat_unipotent_shear_sum` and `transferMat_triangle_bound_of_depth_and_step`:
from the polynomial step bound and `(4/5)` depth lower bound on a consistent section orbit,
`‖T_{a, b}‖ ≤ C_T (2 + |m|)^{C_T} exp(Δ_a + Δ_b - 2 m)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Deterministic Unipotent-Frame Triangle Transfer Estimate (`R04` L112) -/

/-- Orthonormal basis matrix `[e | orthoRot2 e]` with `det = 1`. -/
private def orthoFrameMat (e : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![e.1, -e.2; e.2, e.1]

private lemma orthoFrameMat_mul_transpose {e : ℝ × ℝ} (he : normSq2 e = 1) :
    orthoFrameMat e * (orthoFrameMat e).transpose = 1 ∧
    (orthoFrameMat e).transpose * orthoFrameMat e = 1 := by
  have hsq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
  constructor <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma sl2OpNorm_orthoFrame_mul {e : ℝ × ℝ} (he : normSq2 e = 1)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2OpNorm (orthoFrameMat e * A) = sl2OpNorm A ∧
    sl2OpNorm (A * (orthoFrameMat e).transpose) = sl2OpNorm A := by
  have hsq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
  have hrot_norm : ∀ v : ℝ × ℝ, sl2NormSq2 (sl2MatApp (orthoFrameMat e) v) = sl2NormSq2 v := fun v => by
    unfold sl2NormSq2 sl2MatApp orthoFrameMat
    dsimp only
    calc (e.1 * v.1 + -e.2 * v.2) ^ 2 + (e.2 * v.1 + e.1 * v.2) ^ 2
        = (e.1 ^ 2 + e.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
      _ = v.1 ^ 2 + v.2 ^ 2 := by rw [hsq, one_mul]
  have ht_norm : ∀ v : ℝ × ℝ,
      sl2NormSq2 (sl2MatApp (orthoFrameMat e).transpose v) = sl2NormSq2 v := fun v => by
    unfold sl2NormSq2 sl2MatApp orthoFrameMat
    dsimp only
    calc (e.1 * v.1 + e.2 * v.2) ^ 2 + (-e.2 * v.1 + e.1 * v.2) ^ 2
        = (e.1 ^ 2 + e.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
      _ = v.1 ^ 2 + v.2 ^ 2 := by rw [hsq, one_mul]
  have hnorm_of_pres : ∀ (B C : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ v, sl2Norm2 (sl2MatApp B v) ≤ sl2OpNorm C * sl2Norm2 v) →
      (∀ v, sl2Norm2 (sl2MatApp C v) ≤ sl2OpNorm B * sl2Norm2 v) →
      sl2OpNorm B = sl2OpNorm C := fun B C h1 h2 =>
    le_antisymm (sl2OpNorm_le_of_bound (sl2OpNorm_nonneg C) h1)
      (sl2OpNorm_le_of_bound (sl2OpNorm_nonneg B) h2)
  constructor
  · refine hnorm_of_pres _ _ (fun v => ?_) (fun v => ?_)
    · rw [sl2MatApp_mul]; unfold sl2Norm2; rw [hrot_norm]; exact sl2Norm2_matApp_le A v
    · have h1 := sl2Norm2_matApp_le (orthoFrameMat e * A) v
      rw [sl2MatApp_mul] at h1; unfold sl2Norm2 at h1; rwa [hrot_norm] at h1
  · refine hnorm_of_pres _ _ (fun v => ?_) (fun v => ?_)
    · rw [sl2MatApp_mul]
      calc sl2Norm2 (sl2MatApp A (sl2MatApp (orthoFrameMat e).transpose v))
          ≤ sl2OpNorm A * sl2Norm2 (sl2MatApp (orthoFrameMat e).transpose v) := sl2Norm2_matApp_le A _
        _ = sl2OpNorm A * sl2Norm2 v := by unfold sl2Norm2; rw [ht_norm]
    · have h1 := sl2Norm2_matApp_le (A * (orthoFrameMat e).transpose) (sl2MatApp (orthoFrameMat e) v)
      rw [← sl2MatApp_mul, Matrix.mul_assoc, (orthoFrameMat_mul_transpose he).2, Matrix.mul_one] at h1
      have h2 : sl2Norm2 (sl2MatApp (orthoFrameMat e) v) = sl2Norm2 v := by
        unfold sl2Norm2; rw [hrot_norm]
      rwa [h2] at h1

/-- Upper-triangular step matrix `Q_{i+1}ᵀ M_i Q_i` in the orthonormal `(e_i, n_i)` frames:
diagonal entries `exp(h_{i+1} - h_i)`, `exp(h_i - h_{i+1})`, and upper-right shear `|s_i| ≤ ‖M_i‖`. -/
private lemma orthoFrame_step_upperTri {M : Matrix (Fin 2) (Fin 2) ℝ} {e₀ e₁ : ℝ × ℝ} {δ : ℝ}
    (hdet : M.det = 1) (he₀ : normSq2 e₀ = 1) (he₁ : normSq2 e₁ = 1)
    (hstep : matApp M e₀ = Real.exp δ • e₁) :
    let U := (orthoFrameMat e₁).transpose * M * orthoFrameMat e₀
    U 0 0 = Real.exp δ ∧ U 1 0 = 0 ∧ U 1 1 = Real.exp (-δ) ∧ |U 0 1| ≤ sl2OpNorm M := by
  let U := (orthoFrameMat e₁).transpose * M * orthoFrameMat e₀
  have hcol0 : sl2MatApp U (1, 0) = (Real.exp δ, 0) := by
    dsimp only [U]
    rw [Matrix.mul_assoc, sl2MatApp_mul, sl2MatApp_mul]
    have h1 : sl2MatApp (orthoFrameMat e₀) (1, 0) = e₀ := by
      ext <;> simp [sl2MatApp, orthoFrameMat]
    rw [h1, show sl2MatApp M e₀ = matApp M e₀ from rfl, hstep, sl2MatApp_smul]
    have h2 : sl2MatApp (orthoFrameMat e₁).transpose e₁ = (1, 0) := by
      have hsq : e₁.1 ^ 2 + e₁.2 ^ 2 = 1 := he₁
      ext <;> simp [sl2MatApp, orthoFrameMat] <;> linarith
    rw [h2]; ext <;> simp
  have h00 : U 0 0 = Real.exp δ := by
    have := congrArg Prod.fst hcol0; simpa [sl2MatApp] using this
  have h10 : U 1 0 = 0 := by
    have := congrArg Prod.snd hcol0; simpa [sl2MatApp] using this
  have hdetU : U.det = 1 := by
    have hd : ∀ e : ℝ × ℝ, normSq2 e = 1 → (orthoFrameMat e).det = 1 := fun e he => by
      have hsq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
      simp [orthoFrameMat, Matrix.det_fin_two]; linarith
    dsimp only [U]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd e₁ he₁, hdet, hd e₀ he₀]; ring
  have h11 : U 1 1 = Real.exp (-δ) := by
    rw [Matrix.det_fin_two, h00, h10, mul_zero, sub_zero] at hdetU
    have hexp : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact mul_left_cancel₀ (Real.exp_ne_zero δ) (hdetU.trans hexp.symm)
  have h01 : |U 0 1| ≤ sl2OpNorm M := by
    have hU_norm : sl2OpNorm U = sl2OpNorm M := by
      dsimp only [U]
      have h1 := (sl2OpNorm_orthoFrame_mul he₀ ((orthoFrameMat e₁).transpose * M)).1
      have hT : (orthoFrameMat e₁).transpose = orthoFrameMat (e₁.1, -e₁.2) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [orthoFrameMat]
      have he1' : normSq2 (e₁.1, -e₁.2) = 1 := by simpa [normSq2] using he₁
      have h0' : orthoFrameMat e₀ = (orthoFrameMat (e₀.1, -e₀.2)).transpose := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [orthoFrameMat]
      have he0' : normSq2 (e₀.1, -e₀.2) = 1 := by simpa [normSq2] using he₀
      rw [h0', (sl2OpNorm_orthoFrame_mul he0' _).2, hT, (sl2OpNorm_orthoFrame_mul he1' M).1]
    have hcol1 := sl2Norm2_matApp_le U (0, 1)
    rw [hU_norm, show sl2Norm2 (0, 1) = 1 by simp [sl2Norm2, sl2NormSq2], mul_one] at hcol1
    calc |U 0 1| = Real.sqrt ((U 0 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ sl2Norm2 (sl2MatApp U (0, 1)) := by
          unfold sl2Norm2 sl2NormSq2 sl2MatApp; dsimp only
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (U 1 1)])
      _ ≤ sl2OpNorm M := hcol1
  exact ⟨h00, h10, h11, h01⟩

/-- Unipotent shear telescoping along a consistent section orbit (`a ≤ b`):
`‖T_{a, b}‖ ≤ exp(Δ_b - Δ_a) + exp(Δ_a - Δ_b) + exp(Δ_a + Δ_b) * ∑_{i=a}^{b-1} ‖M_i‖ e^{-Δ_i - Δ_{i+1}}`. -/
lemma transferMat_unipotent_shear_sum {d_plus d_minus h_mult b : ℝ → ℝ} {C k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e) (u : ℝ) (a : ℤ) (n : ℕ) :
    let Δ (t : ℤ) := h t - u
    eucOpNorm (transferMat (F.sec k).returnDeriv orb a (a + (n : ℤ))) ≤
      Real.exp (Δ (a + n) - Δ a) + Real.exp (Δ a - Δ (a + n)) +
      Real.exp (Δ a + Δ (a + n)) *
        ∑ r ∈ Finset.range n,
          sl2OpNorm ((F.sec k).returnDeriv (orb (a + r))) *
            Real.exp (-Δ (a + r) - Δ (a + r + 1)) := by
  intro Δ
  have he_sq : ∀ t : ℤ, normSq2 (e t) = 1 := fun t => by
    have hn1 := (hcons.2 t).2.2.2.2.1
    have hnn : 0 ≤ normSq2 (e t) := by unfold normSq2; positivity
    have hsq := congrArg (· ^ 2) hn1
    rwa [norm2, Real.sq_sqrt hnn, one_pow] at hsq
  -- Inductively track `P_n := (orthoFrameMat (e (a + n)))ᵀ * T_{a, a+n} * orthoFrameMat (e a)`
  have hP : ∀ m : ℕ,
      let P := (orthoFrameMat (e (a + m))).transpose *
        transferMat (F.sec k).returnDeriv orb a (a + m) * orthoFrameMat (e a)
      P 0 0 = Real.exp (Δ (a + m) - Δ a) ∧ P 1 0 = 0 ∧ P 1 1 = Real.exp (Δ a - Δ (a + m)) ∧
      |P 0 1| ≤ Real.exp (Δ a + Δ (a + m)) *
        ∑ r ∈ Finset.range m,
          sl2OpNorm ((F.sec k).returnDeriv (orb (a + r))) *
            Real.exp (-Δ (a + r) - Δ (a + r + 1)) := fun m => by
    induction m with
    | zero =>
      have hT0 : transferMat (F.sec k).returnDeriv orb a (a + ((0 : ℕ) : ℤ)) = 1 := by
        simp [transferMat, forwardTransfer]
      dsimp only; rw [hT0, Matrix.mul_one, Nat.cast_zero, add_zero,
        (orthoFrameMat_mul_transpose (he_sq a)).2]
      simp [sub_self, Real.exp_zero]
    | succ m ih =>
      obtain ⟨ih00, ih10, ih11, ih01⟩ := ih
      set T_m := transferMat (F.sec k).returnDeriv orb a (a + m)
      set M_m := (F.sec k).returnDeriv (orb (a + m))
      have hT_succ : transferMat (F.sec k).returnDeriv orb a (a + ((m + 1 : ℕ) : ℤ)) = M_m * T_m := by
        dsimp only [T_m, M_m, transferMat]
        have hpos1 : a ≤ a + ((m + 1 : ℕ) : ℤ) := by omega
        have hpos0 : a ≤ a + (m : ℤ) := by omega
        simp only [hpos1, hpos0, ↓reduceIte]
        have htoNat1 : ((a + ((m + 1 : ℕ) : ℤ)) - a).toNat = m + 1 := by omega
        have htoNat0 : ((a + (m : ℤ)) - a).toNat = m := by omega
        rw [htoNat1, htoNat0]; rfl
      let Q_a := orthoFrameMat (e a)
      let Q_m := orthoFrameMat (e (a + m))
      let Q_s := orthoFrameMat (e (a + ((m + 1 : ℕ) : ℤ)))
      let U_m := Q_s.transpose * M_m * Q_m
      let P_m := Q_m.transpose * T_m * Q_a
      have hP_mul : Q_s.transpose * transferMat (F.sec k).returnDeriv orb a (a + ((m + 1 : ℕ) : ℤ)) * Q_a =
          U_m * P_m := by
        rw [hT_succ]
        dsimp only [U_m, P_m]
        calc Q_s.transpose * (M_m * T_m) * Q_a
            = (Q_s.transpose * M_m) * (1 * T_m) * Q_a := by rw [Matrix.one_mul, ← Matrix.mul_assoc]
          _ = Q_s.transpose * M_m * (Q_m * Q_m.transpose * T_m) * Q_a := by
              rw [(orthoFrameMat_mul_transpose (he_sq (a + m))).1]
          _ = (Q_s.transpose * M_m * Q_m) * (Q_m.transpose * T_m * Q_a) := by
              simp only [Matrix.mul_assoc]
      have hstep_m := (hcons.2 (a + m)).2.2.2.2.2.1
      rw [show (a + (m : ℤ)) + 1 = a + ((m + 1 : ℕ) : ℤ) by omega] at hstep_m
      obtain ⟨u00, u10, u11, u01⟩ := orthoFrame_step_upperTri (hcons.2 (a + m)).2.2.2.1
        (he_sq (a + m)) (he_sq (a + ((m + 1 : ℕ) : ℤ))) hstep_m
      have hδ_eq : h (a + ((m + 1 : ℕ) : ℤ)) - h (a + m) = Δ (a + ((m + 1 : ℕ) : ℤ)) - Δ (a + m) := by
        dsimp only [Δ]; ring
      rw [hδ_eq] at u00 u11
      change (Q_s.transpose * transferMat (F.sec k).returnDeriv orb a (a + ((m + 1 : ℕ) : ℤ)) * Q_a) 0 0 = _ ∧
        (Q_s.transpose * transferMat (F.sec k).returnDeriv orb a (a + ((m + 1 : ℕ) : ℤ)) * Q_a) 1 0 = 0 ∧
        (Q_s.transpose * transferMat (F.sec k).returnDeriv orb a (a + ((m + 1 : ℕ) : ℤ)) * Q_a) 1 1 = _ ∧
        |(Q_s.transpose * transferMat (F.sec k).returnDeriv orb a (a + ((m + 1 : ℕ) : ℤ)) * Q_a) 0 1| ≤ _
      rw [hP_mul]
      have hU00 : U_m 0 0 = Real.exp (Δ (a + ((m + 1 : ℕ) : ℤ)) - Δ (a + m)) := u00
      have hU10 : U_m 1 0 = 0 := u10
      have hU11 : U_m 1 1 = Real.exp (-(Δ (a + ((m + 1 : ℕ) : ℤ)) - Δ (a + m))) := u11
      have hP00 : P_m 0 0 = Real.exp (Δ (a + m) - Δ a) := ih00
      have hP10 : P_m 1 0 = 0 := ih10
      have hP11 : P_m 1 1 = Real.exp (Δ a - Δ (a + m)) := ih11
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hU00, hP00, hP10, mul_zero, add_zero,
          ← Real.exp_add]; congr 1; ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hU10, hP10, zero_mul, mul_zero, add_zero]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hU10, hU11, hP11, zero_mul, zero_add,
          ← Real.exp_add]; congr 1; ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hU00, hP11, Finset.sum_range_succ, mul_add]
        have htri := abs_add_le (Real.exp (Δ (a + ((m + 1 : ℕ) : ℤ)) - Δ (a + m)) * P_m 0 1)
          (U_m 0 1 * Real.exp (Δ a - Δ (a + m)))
        refine htri.trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (Δ (a + ((m + 1 : ℕ) : ℤ)) - Δ (a + m)) * |P_m 0 1|
              ≤ Real.exp (Δ (a + ((m + 1 : ℕ) : ℤ)) - Δ (a + m)) *
                  (Real.exp (Δ a + Δ (a + m)) * ∑ r ∈ Finset.range m,
                    sl2OpNorm ((F.sec k).returnDeriv (orb (a + r))) *
                      Real.exp (-Δ (a + r) - Δ (a + r + 1))) :=
                mul_le_mul_of_nonneg_left ih01 (Real.exp_pos _).le
            _ = Real.exp (Δ a + Δ (a + ((m + 1 : ℕ) : ℤ))) * ∑ r ∈ Finset.range m,
                  sl2OpNorm ((F.sec k).returnDeriv (orb (a + r))) *
                    Real.exp (-Δ (a + r) - Δ (a + r + 1)) := by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |U_m 0 1| * Real.exp (Δ a - Δ (a + m))
              ≤ sl2OpNorm M_m * Real.exp (Δ a - Δ (a + m)) :=
                mul_le_mul_of_nonneg_right u01 (Real.exp_pos _).le
            _ = Real.exp (Δ a + Δ (a + ((m + 1 : ℕ) : ℤ))) *
                  (sl2OpNorm M_m * Real.exp (-Δ (a + m) - Δ (a + m + 1))) := by
                rw [show (a + (m : ℤ)) + 1 = a + ((m + 1 : ℕ) : ℤ) by omega]
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  obtain ⟨h00, h10, h11, h01⟩ := hP n
  let P_n := (orthoFrameMat (e (a + n))).transpose *
    transferMat (F.sec k).returnDeriv orb a (a + n) * orthoFrameMat (e a)
  have hnorm_eq : eucOpNorm (transferMat (F.sec k).returnDeriv orb a (a + n)) = sl2OpNorm P_n := by
    change sl2OpNorm (transferMat (F.sec k).returnDeriv orb a (a + n)) = sl2OpNorm P_n
    dsimp only [P_n]
    have hT : (orthoFrameMat (e (a + n))).transpose = orthoFrameMat ((e (a + n)).1, -(e (a + n)).2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [orthoFrameMat]
    have he1' : normSq2 ((e (a + n)).1, -(e (a + n)).2) = 1 := by simpa [normSq2] using he_sq (a + n)
    have h0' : orthoFrameMat (e a) = (orthoFrameMat ((e a).1, -(e a).2)).transpose := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [orthoFrameMat]
    have he0' : normSq2 ((e a).1, -(e a).2) = 1 := by simpa [normSq2] using he_sq a
    rw [h0', (sl2OpNorm_orthoFrame_mul he0' _).2, hT, (sl2OpNorm_orthoFrame_mul he1' _).1]
  rw [hnorm_eq]
  have hP00 : P_n 0 0 = Real.exp (Δ (a + n) - Δ a) := h00
  have hP10 : P_n 1 0 = 0 := h10
  have hP11 : P_n 1 1 = Real.exp (Δ a - Δ (a + n)) := h11
  have hP01 : |P_n 0 1| ≤ Real.exp (Δ a + Δ (a + n)) * ∑ r ∈ Finset.range n,
      sl2OpNorm ((F.sec k).returnDeriv (orb (a + r))) * Real.exp (-Δ (a + r) - Δ (a + r + 1)) := h01
  have hbound : sl2OpNorm P_n ≤ |P_n 0 0| + |P_n 1 1| + |P_n 0 1| := by
    refine sl2OpNorm_le_of_bound (by positivity) fun v => ?_
    have hv1 : |v.1| ≤ sl2Norm2 v := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold sl2NormSq2; nlinarith)
    have hv2 : |v.2| ≤ sl2Norm2 v := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold sl2NormSq2; nlinarith)
    have h1 : |P_n 0 0 * v.1 + P_n 0 1 * v.2| ≤ (|P_n 0 0| + |P_n 0 1|) * sl2Norm2 v := by
      calc |P_n 0 0 * v.1 + P_n 0 1 * v.2|
          ≤ |P_n 0 0| * |v.1| + |P_n 0 1| * |v.2| := by
            simpa [abs_mul] using abs_add_le (P_n 0 0 * v.1) (P_n 0 1 * v.2)
        _ ≤ |P_n 0 0| * sl2Norm2 v + |P_n 0 1| * sl2Norm2 v :=
            add_le_add (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _))
        _ = (|P_n 0 0| + |P_n 0 1|) * sl2Norm2 v := by ring
    have h2 : |P_n 1 0 * v.1 + P_n 1 1 * v.2| ≤ |P_n 1 1| * sl2Norm2 v := by
      rw [hP10, zero_mul, zero_add, abs_mul]
      exact mul_le_mul_of_nonneg_left hv2 (abs_nonneg _)
    rw [← Real.sqrt_sq (mul_nonneg (by positivity : 0 ≤ |P_n 0 0| + |P_n 1 1| + |P_n 0 1|)
      (sl2Norm2_nonneg v))]
    unfold sl2Norm2 sl2NormSq2 sl2MatApp; dsimp only
    refine Real.sqrt_le_sqrt ?_
    have ha : (P_n 0 0 * v.1 + P_n 0 1 * v.2) ^ 2 ≤ ((|P_n 0 0| + |P_n 0 1|) * sl2Norm2 v) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hb : (P_n 1 0 * v.1 + P_n 1 1 * v.2) ^ 2 ≤ (|P_n 1 1| * sl2Norm2 v) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hsq_v : (sl2Norm2 v) ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
      unfold sl2Norm2 sl2NormSq2; exact Real.sq_sqrt (by positivity)
    rw [mul_pow, hsq_v] at ha hb
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ v.1 ^ 2 + v.2 ^ 2)]
    have hcoeff : (|P_n 0 0| + |P_n 0 1|) ^ 2 + |P_n 1 1| ^ 2 ≤
        (|P_n 0 0| + |P_n 1 1| + |P_n 0 1|) ^ 2 := by
      nlinarith [abs_nonneg (P_n 0 0), abs_nonneg (P_n 1 1), abs_nonneg (P_n 0 1)]
    have hsum := add_le_add ha hb
    have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ v.1 ^ 2 + v.2 ^ 2)
    linarith
  refine hbound.trans ?_
  rw [hP00, hP11, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  exact add_le_add_right hP01 _

private lemma rpow_depth_poly_bound {C_B m r d : ℝ} (hCB : 2 ≤ C_B) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hdr : d ^ (4 / 5 : ℝ) ≤ C_B * (|m| + r + 1 + C_B)) :
    2 + d ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + r)) ^ (5 / 4 : ℝ) := by
  have hbase_ge1 : 1 ≤ C_B * (|m| + r + 1 + C_B) := by nlinarith [abs_nonneg m]
  have hd_raw : d ≤ (C_B * (|m| + r + 1 + C_B)) ^ (5 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hd _) hdr (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rwa [← Real.rpow_mul hd, show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at this
  have hpow1 : (1 : ℝ) ≤ (C_B * (|m| + r + 1 + C_B)) ^ (5 / 4 : ℝ) :=
    Real.one_le_rpow hbase_ge1 (by norm_num)
  have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ (5 / 4 : ℝ) :=
    (Real.rpow_one 3).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hlin : C_B * (|m| + r + 1 + C_B) ≤ C_B ^ 2 * (2 + |m|) * (1 + r) := by
    have h2m : 2 ≤ (2 + |m|) * (1 + r) := by nlinarith [abs_nonneg m]
    have hmr : |m| + r + 1 ≤ (2 + |m|) * (1 + r) := by nlinarith [abs_nonneg m]
    have h1 : |m| + r + 1 + C_B ≤ C_B * (2 + |m|) * (1 + r) := by nlinarith [h2m, hmr]
    nlinarith
  calc 2 + d ≤ 2 + (C_B * (|m| + r + 1 + C_B)) ^ (5 / 4 : ℝ) := by linarith
    _ ≤ 3 * (C_B * (|m| + r + 1 + C_B)) ^ (5 / 4 : ℝ) := by linarith
    _ ≤ (3 : ℝ) ^ (5 / 4 : ℝ) * (C_B * (|m| + r + 1 + C_B)) ^ (5 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h3_le (by linarith)
    _ = (3 * (C_B * (|m| + r + 1 + C_B))) ^ (5 / 4 : ℝ) :=
        (Real.mul_rpow (by norm_num) (by linarith)).symm
    _ ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + r)) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)

/-- Deterministic triangle transfer bound (`R04` L112, `R12` L119) from the polynomial step bound
and `(4/5)` depth lower bound. -/
theorem transferMat_triangle_bound_of_depth_and_step {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {C_B : ℝ} (hCB : 2 ≤ C_B) :
    ∃ C_T : ℝ, 2 ≤ C_T ∧
      ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
        IsConsistentSectionOrbit F k orb h e → 2 ≤ j →
        (∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
          C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
        (∀ i : ℕ, i ≤ j →
          ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
        ∀ {a b' : ℕ} {m : ℝ}, a ≤ b' → b' ≤ j →
          (∀ i : ℕ, a ≤ i → i ≤ b' → m ≤ h (i : ℤ) - u) →
          eucOpNorm (transferMat (F.sec k).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
            C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m) := by
  let p_exp : ℝ := (5 / 4 : ℝ) * (C_B + 1)
  have hp_pos : 0 < p_exp := by dsimp only [p_exp]; linarith
  let p_nat : ℕ := ⌈p_exp⌉₊
  have hp_le : p_exp ≤ (p_nat : ℝ) := Nat.le_ceil p_exp
  have hsum_k : Summable fun r : ℕ => ((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ)) := by
    have hgeom : Summable fun r : ℕ =>
        ((2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp (1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * (r : ℝ)) := by
      refine ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) < 0))).congr fun r => by
          rw [← Real.exp_natCast_mul]; congr 1; ring).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) hgeom
    have htay := Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * (1 + (r : ℝ))) (by positivity) p_nat
    have hfac_pos : (0 : ℝ) < (p_nat.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p_nat)
    have hpow_le : (1 + (r : ℝ)) ^ p_nat ≤
        (2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp ((1 / 2 : ℝ) * (1 + (r : ℝ))) := by
      have hmul := (div_le_iff₀ hfac_pos).mp htay
      rw [mul_pow] at hmul
      have h2p : (2 : ℝ) ^ p_nat * ((1 / 2 : ℝ) ^ p_nat) = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 + (r : ℝ)) ^ p_nat
          = (2 : ℝ) ^ p_nat * ((1 / 2 : ℝ) ^ p_nat * (1 + (r : ℝ)) ^ p_nat) := by
            rw [← mul_assoc, h2p, one_mul]
        _ ≤ (2 : ℝ) ^ p_nat * (Real.exp ((1 / 2 : ℝ) * (1 + (r : ℝ))) * (p_nat.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp ((1 / 2 : ℝ) * (1 + (r : ℝ))) := by ring
    calc ((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))
        ≤ ((2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp ((1 / 2 : ℝ) * (1 + (r : ℝ)))) *
            Real.exp (-(r : ℝ)) := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = ((2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp (1 / 2 : ℝ)) *
            Real.exp (-(1 / 2 : ℝ) * (r : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add,
            show (1 / 2 : ℝ) * (1 + (r : ℝ)) + -(r : ℝ) = (1 / 2 : ℝ) + -(1 / 2 : ℝ) * (r : ℝ) by ring,
            Real.exp_add]
          ring
  set S_k : ℝ := ∑' r : ℕ, ((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))
  have hSk_nn : 0 ≤ S_k := tsum_nonneg fun _ => by positivity
  set K_pre : ℝ := 16 * C_B * (3 * C_B ^ 2) ^ p_exp
  set C_T : ℝ := max (max 2 (p_nat : ℝ)) (2 + K_pre * S_k)
  have hCT2 : 2 ≤ C_T := (le_max_left 2 _).trans (le_max_left _ _)
  have hCTp : (p_nat : ℝ) ≤ C_T := (le_max_right 2 _).trans (le_max_left _ _)
  have hCT_sum : 2 + K_pre * S_k ≤ C_T := le_max_right _ _
  refine ⟨C_T, hCT2, fun {orb h e u j} hcons _ hstep hdepth {a b'} {m} hab hbj hm => ?_⟩
  let Δ (t : ℤ) : ℝ := h t - u
  have hmain := transferMat_unipotent_shear_sum hcons u (a : ℤ) (b' - a)
  rw [show (a : ℤ) + ((b' - a : ℕ) : ℤ) = (b' : ℤ) by omega] at hmain
  have hma : m ≤ Δ (a : ℤ) := hm a le_rfl hab
  have hmb : m ≤ Δ (b' : ℤ) := hm b' hab le_rfl
  have hdiag1 : Real.exp (Δ (b' : ℤ) - Δ (a : ℤ)) ≤ Real.exp (Δ (a : ℤ) + Δ (b' : ℤ) - 2 * m) :=
    Real.exp_le_exp.mpr (by linarith)
  have hdiag2 : Real.exp (Δ (a : ℤ) - Δ (b' : ℤ)) ≤ Real.exp (Δ (a : ℤ) + Δ (b' : ℤ) - 2 * m) :=
    Real.exp_le_exp.mpr (by linarith)
  let grp (r : ℕ) : Finset ℕ := (Finset.range (b' - a)).filter
    fun s => ⌊Δ ((a + s : ℕ) : ℤ) - m⌋₊ = r
  have hterm_le : ∀ r : ℕ, ∀ s ∈ grp r,
      sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ)))) *
        Real.exp (-Δ ((a : ℤ) + (s : ℤ)) - Δ ((a : ℤ) + (s : ℤ) + 1)) ≤
        (2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
          Real.exp (-2 * m - (r : ℝ)) := fun r s hs => by
    rw [Finset.mem_filter, Finset.mem_range] at hs
    have hi_le : a + s ≤ j := by omega
    have hΔ_ge : m + (r : ℝ) ≤ Δ ((a + s : ℕ) : ℤ) := by
      have hnn : 0 ≤ Δ ((a + s : ℕ) : ℤ) - m := sub_nonneg.mpr (hm (a + s) (by omega) (by omega))
      have := Nat.floor_le hnn; rw [hs.2] at this; linarith
    have hΔ_lt : Δ ((a + s : ℕ) : ℤ) < m + (r : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Δ ((a + s : ℕ) : ℤ) - m); rw [hs.2] at this; linarith
    have hΔ_next : m ≤ Δ ((a + s + 1 : ℕ) : ℤ) := hm (a + s + 1) (by omega) (by omega)
    let d_i : ℕ := min (a + s) (j - (a + s))
    have hd_rpow : (d_i : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (|m| + (r : ℝ) + 1 + C_B) := by
      have hd1 := hdepth (a + s) hi_le
      have hcast : min ((a + s : ℕ) : ℝ) ((j : ℝ) - ((a + s : ℕ) : ℝ)) = (d_i : ℝ) := by
        dsimp only [d_i]; rw [Nat.cast_min, Nat.cast_sub hi_le]
      rw [hcast] at hd1
      have hm_le : m ≤ |m| := le_abs_self m
      have hdiv_le : (d_i : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ |m| + (r : ℝ) + 1 + C_B := by
        dsimp only [Δ] at hΔ_lt; linarith
      have hmul := (div_le_iff₀ (by linarith : 0 < C_B)).mp hdiv_le
      linarith
    have hd_le : 2 + (d_i : ℝ) ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) :=
      rpow_depth_poly_bound hCB (Nat.cast_nonneg r) (Nat.cast_nonneg d_i) hd_rpow
    have hnorm_s : sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ)))) ≤
        2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B) := by
      have h1 := returnDeriv_opNorm_le_two_stepBound SD (hcons.2 ((a : ℤ) + (s : ℤ))).1
      have h2 := hstep ((a : ℤ) + (s : ℤ))
      have hmin_eq : min (((a : ℤ) + (s : ℤ)).natAbs : ℝ) ((((a : ℤ) + (s : ℤ)) - (j : ℤ)).natAbs : ℝ) = (d_i : ℝ) := by
        have h1' : ((a : ℤ) + (s : ℤ)).natAbs = a + s := by omega
        have h2' : (((a : ℤ) + (s : ℤ)) - (j : ℤ)).natAbs = j - (a + s) := by omega
        rw [h1', h2', ← Nat.cast_min]
      rw [hmin_eq] at h2
      calc sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ))))
          ≤ 2 * (C_B * (2 + (d_i : ℝ)) ^ C_B) := h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
        _ ≤ 2 * (C_B * ((3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ)) ^ C_B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hd_le (by linarith)) (by linarith)) zero_le_two
        _ = 2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B) := by
            rw [← Real.rpow_mul (by positivity), ← mul_assoc]
    have hexp_s : Real.exp (-Δ ((a : ℤ) + (s : ℤ)) - Δ ((a : ℤ) + (s : ℤ) + 1)) ≤
        Real.exp (-2 * m - (r : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 : ((a : ℤ) + (s : ℤ)) = ((a + s : ℕ) : ℤ) := by omega
      have h2 : ((a : ℤ) + (s : ℤ) + 1) = ((a + s + 1 : ℕ) : ℤ) := by omega
      rw [h2, h1]; linarith
    exact mul_le_mul hnorm_s hexp_s (Real.exp_pos _).le (by positivity)
  have hcard_le : ∀ r : ℕ, ((grp r).card : ℝ) ≤
      4 * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) := fun r => by
    let D_r : ℕ := ⌊(3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ)⌋₊
    have hsub : grp r ⊆ (Finset.range (D_r + 1)).image (fun i => i - a) ∪
        (Finset.range (D_r + 1)).image (fun i => j - i - a) := by
      intro s hs; rw [Finset.mem_filter, Finset.mem_range] at hs
      have hi_le : a + s ≤ j := by omega
      have hΔ_lt : Δ ((a + s : ℕ) : ℤ) < m + (r : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (Δ ((a + s : ℕ) : ℤ) - m); rw [hs.2] at this; linarith
      let d_i : ℕ := min (a + s) (j - (a + s))
      have hd_rpow : (d_i : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (|m| + (r : ℝ) + 1 + C_B) := by
        have hd1 := hdepth (a + s) hi_le
        have hcast : min ((a + s : ℕ) : ℝ) ((j : ℝ) - ((a + s : ℕ) : ℝ)) = (d_i : ℝ) := by
          dsimp only [d_i]; rw [Nat.cast_min, Nat.cast_sub hi_le]
        rw [hcast] at hd1
        have hm_le : m ≤ |m| := le_abs_self m
        have hdiv_le : (d_i : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ |m| + (r : ℝ) + 1 + C_B := by
          dsimp only [Δ] at hΔ_lt; linarith
        have hmul := (div_le_iff₀ (by linarith : 0 < C_B)).mp hdiv_le
        linarith
      have hd_le_real : (d_i : ℝ) ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) := by
        linarith [rpow_depth_poly_bound hCB (Nat.cast_nonneg r) (Nat.cast_nonneg d_i) hd_rpow]
      have hd_nat : d_i ≤ D_r := Nat.le_floor hd_le_real
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases hle : a + s ≤ j - (a + s)
      · left; refine ⟨a + s, Finset.mem_range.mpr ?_, by omega⟩
        have : d_i = a + s := min_eq_left hle; omega
      · right; refine ⟨j - (a + s), Finset.mem_range.mpr ?_, by omega⟩
        have : d_i = j - (a + s) := min_eq_right (le_of_not_ge hle); omega
    have hcard_nat : (grp r).card ≤ 2 * (D_r + 1) := by
      calc (grp r).card ≤ ((Finset.range (D_r + 1)).image (fun i => i - a) ∪
            (Finset.range (D_r + 1)).image (fun i => j - i - a)).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range (D_r + 1)).image (fun i => i - a)).card +
            ((Finset.range (D_r + 1)).image (fun i => j - i - a)).card := Finset.card_union_le _ _
        _ ≤ (Finset.range (D_r + 1)).card + (Finset.range (D_r + 1)).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * (D_r + 1) := by rw [Finset.card_range]; ring
    have hDr_le : (D_r : ℝ) ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hge1 : (1 : ℝ) ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) := by
      have h1 : 1 ≤ (2 + |m|) * (1 + (r : ℝ)) := by nlinarith [abs_nonneg m, Nat.cast_nonneg (α := ℝ) r]
      have h2 : 1 ≤ 3 * C_B ^ 2 := by nlinarith
      exact Real.one_le_rpow (by nlinarith) (by norm_num)
    calc ((grp r).card : ℝ) ≤ (2 * (D_r + 1) : ℕ) := by exact_mod_cast hcard_nat
      _ = 2 * ((D_r : ℝ) + 1) := by push_cast; ring
      _ ≤ 4 * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) := by linarith
  -- Sum over all active groups `r ≤ R_max`
  let R_max : ℕ := (Finset.range (b' - a)).sup (fun s => ⌊Δ ((a + s : ℕ) : ℤ) - m⌋₊) + 1
  have hpart : ∑ s ∈ Finset.range (b' - a),
      sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ)))) *
        Real.exp (-Δ ((a : ℤ) + (s : ℤ)) - Δ ((a : ℤ) + (s : ℤ) + 1)) ≤
      K_pre * (2 + |m|) ^ p_nat * S_k * Real.exp (-2 * m) := by
    have hsplit : (∑ s ∈ Finset.range (b' - a),
        sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ)))) *
          Real.exp (-Δ ((a : ℤ) + (s : ℤ)) - Δ ((a : ℤ) + (s : ℤ) + 1))) =
        ∑ r ∈ Finset.range R_max, ∑ s ∈ grp r,
          sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ)))) *
            Real.exp (-Δ ((a : ℤ) + (s : ℤ)) - Δ ((a : ℤ) + (s : ℤ) + 1)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => ⌊Δ ((a + s : ℕ) : ℤ) - m⌋₊)
        (t := Finset.range R_max) fun s hs =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun s => ⌊Δ ((a + s : ℕ) : ℤ) - m⌋₊) hs))]
    rw [hsplit]
    have hgrp_le : ∀ r ∈ Finset.range R_max,
        (∑ s ∈ grp r, sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ)))) *
          Real.exp (-Δ ((a : ℤ) + (s : ℤ)) - Δ ((a : ℤ) + (s : ℤ) + 1))) ≤
        (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
          (((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))) := fun r _ => by
      calc (∑ s ∈ grp r, sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ)))) *
              Real.exp (-Δ ((a : ℤ) + (s : ℤ)) - Δ ((a : ℤ) + (s : ℤ) + 1)))
          ≤ ∑ _s ∈ grp r, (2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
              Real.exp (-2 * m - (r : ℝ)) := Finset.sum_le_sum (hterm_le r)
        _ = ((grp r).card : ℝ) * ((2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
              Real.exp (-2 * m - (r : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ)) *
              ((2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
                Real.exp (-2 * m - (r : ℝ))) :=
            mul_le_mul_of_nonneg_right (hcard_le r) (by positivity)
        _ = (8 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp) *
              (Real.exp (-2 * m) * Real.exp (-(r : ℝ))) := by
            rw [show -2 * m - (r : ℝ) = -2 * m + -(r : ℝ) by ring, Real.exp_add]
            have hpow : (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) *
                (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B) =
                (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp := by
              rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [p_exp]; ring
            calc (4 * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ)) *
                  (2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B) *
                    (Real.exp (-2 * m) * Real.exp (-(r : ℝ))))
                = 8 * C_B * ((3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) *
                    (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
                    (Real.exp (-2 * m) * Real.exp (-(r : ℝ))) := by ring
              _ = (8 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp) *
                    (Real.exp (-2 * m) * Real.exp (-(r : ℝ))) := by rw [hpow]
        _ ≤ (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
              (((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))) := by
            have hfac : (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp ≤
                (3 * C_B ^ 2) ^ p_exp * (2 + |m|) ^ p_nat * (1 + (r : ℝ)) ^ p_nat := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
              have hm_p : (2 + |m|) ^ p_exp ≤ (2 + |m|) ^ p_nat := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg m]) hp_le
              have hr_p : (1 + (r : ℝ)) ^ p_exp ≤ (1 + (r : ℝ)) ^ p_nat := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) hp_le
              exact mul_le_mul (mul_le_mul_of_nonneg_left hm_p (Real.rpow_nonneg (by positivity) _))
                hr_p (Real.rpow_nonneg (by positivity) _) (by positivity)
            calc (8 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp) *
                  (Real.exp (-2 * m) * Real.exp (-(r : ℝ)))
                ≤ (16 * C_B * ((3 * C_B ^ 2) ^ p_exp * (2 + |m|) ^ p_nat * (1 + (r : ℝ)) ^ p_nat)) *
                  (Real.exp (-2 * m) * Real.exp (-(r : ℝ))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  exact mul_le_mul (by linarith : 8 * C_B ≤ 16 * C_B) hfac
                    (Real.rpow_nonneg (by positivity) _) (by positivity)
              _ = (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
                  (((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))) := by
                  dsimp only [K_pre]; ring
    calc (∑ r ∈ Finset.range R_max, ∑ s ∈ grp r,
            sl2OpNorm ((F.sec k).returnDeriv (orb ((a : ℤ) + (s : ℤ)))) *
              Real.exp (-Δ ((a : ℤ) + (s : ℤ)) - Δ ((a : ℤ) + (s : ℤ) + 1)))
        ≤ ∑ r ∈ Finset.range R_max, (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
            (((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))) := Finset.sum_le_sum hgrp_le
      _ = (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
            ∑ r ∈ Finset.range R_max, ((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) * S_k :=
          mul_le_mul_of_nonneg_left (hsum_k.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
      _ = K_pre * (2 + |m|) ^ p_nat * S_k * Real.exp (-2 * m) := by ring
  have hpow_CT : (2 + |m|) ^ p_nat ≤ (2 + |m|) ^ C_T := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg m]) hCTp
  have h1_le_pow : (1 : ℝ) ≤ (2 + |m|) ^ C_T :=
    Real.one_le_rpow (by linarith [abs_nonneg m]) (by linarith)
  calc eucOpNorm (transferMat (F.sec k).returnDeriv orb (a : ℤ) (b' : ℤ))
      ≤ Real.exp (Δ (a : ℤ) + Δ (b' : ℤ) - 2 * m) + Real.exp (Δ (a : ℤ) + Δ (b' : ℤ) - 2 * m) +
        Real.exp (Δ (a : ℤ) + Δ (b' : ℤ)) * (K_pre * (2 + |m|) ^ p_nat * S_k * Real.exp (-2 * m)) :=
        hmain.trans (add_le_add (add_le_add hdiag1 hdiag2)
          (mul_le_mul_of_nonneg_left hpart (Real.exp_pos _).le))
    _ = (2 + K_pre * (2 + |m|) ^ p_nat * S_k) * Real.exp (Δ (a : ℤ) + Δ (b' : ℤ) - 2 * m) := by
        rw [show Δ (a : ℤ) + Δ (b' : ℤ) - 2 * m = (Δ (a : ℤ) + Δ (b' : ℤ)) + (-2 * m) by ring,
          Real.exp_add]; ring
    _ ≤ (C_T * (2 + |m|) ^ C_T) * Real.exp (Δ (a : ℤ) + Δ (b' : ℤ) - 2 * m) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hK : K_pre * (2 + |m|) ^ p_nat * S_k ≤ (K_pre * S_k) * (2 + |m|) ^ C_T := by
          have hKS : 0 ≤ K_pre * S_k := by positivity
          calc K_pre * (2 + |m|) ^ p_nat * S_k = (K_pre * S_k) * (2 + |m|) ^ p_nat := by ring
            _ ≤ (K_pre * S_k) * (2 + |m|) ^ C_T := mul_le_mul_of_nonneg_left hpow_CT hKS
        nlinarith [h1_le_pow, hCT_sum, hK]


end SmallParameterStandardMap.TwoPeak.R18
