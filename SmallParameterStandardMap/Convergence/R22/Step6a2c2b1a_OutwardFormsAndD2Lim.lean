module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2a2b2_AnchorArcData
public import SmallParameterStandardMap.Convergence.R22.Step4b2b2_SampledLineDeriv
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# R22 Step 6a2c2b1a: Outward Step Germs, Local Linear Forms & Polydisk `D2` Limits

First half of `Step6a2c2b1`:
1. `outwardDate`, `sectionLiftStepInv`, `outwardStepGerm`, `outwardStepMat`, `outwardStepD2`,
   `outTransfer_outwardStepMat`, `outwardStepD2_norm_le`, `outwardLocalForm`, `outwardLocalFormC`,
   and uniform norm bound `abs_outwardLocalForm_le` via `summable_poly_stretched_exp`.
2. `polydisk_germRealMat_and_D2_tendsto` and exact closed forms
   `limitingCenteredPhysicalStep_outward_deriv_D2`, `limitingCenteredPhysicalStepInv_outward_deriv_D2`
   matching `B_in * invStepDerivMat(D) * B_in⁻¹`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Outward Step Germs, Local Linear Forms & Uniform Norm Bound -/

/-- Outward date at step `m : ℕ` from `o_start` in direction `goNeg` (`true` = backward `-m`,
`false` = forward `+m`). -/
def outwardDate (o_start : ℤ) (goNeg : Bool) (m : ℕ) : ℤ :=
  if goNeg then o_start - (m : ℤ) else o_start + (m : ℤ)

lemma outwardDate_zero (o_start : ℤ) (goNeg : Bool) : outwardDate o_start goNeg 0 = o_start := by
  unfold outwardDate; split_ifs <;> simp

/-- Holomorphic inverse germ of `centeredSectionLiftStep F k z` on `U_r`, chosen via
`F.analytic_germs` when `z ∈ goodCarrier k`. -/
def sectionLiftStepInv {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : Torus) : ℂ × ℂ → ℂ × ℂ :=
  let Bz := (F.sec k).stepBound z
  let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 }
  let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((2 * Bz ^ 2)⁻¹) ^ 2 }
  if h : ∃ gI : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ gI U_r ∧ gI (0, 0) = (0, 0) ∧
      (∀ ζ ∈ U_r2, centeredSectionLiftStep F k z ζ ∈ U_r ∧ gI (centeredSectionLiftStep F k z ζ) = ζ ∧
        gI ζ ∈ U_r ∧ centeredSectionLiftStep F k z (gI ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r → (gI (u, v)).1.im = 0 ∧ (gI (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ gI ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ, let w := matApp ((F.sec k).returnDeriv z)⁻¹ (u, v)
        fderiv ℂ gI (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ)))
  then Classical.choose h else id

/-- Property bundle extracted from `F.analytic_germs` for `sectionLiftStepInv F k z`. -/
lemma sectionLiftStepInv_spec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {z : Torus}
    (hBz2 : 2 ≤ (F.sec k).stepBound z)
    (hgerm : ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound z
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((2 * Bz ^ 2)⁻¹) ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ DifferentiableOn ℂ germInv U_r ∧
      (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k z ζ) ∧
      germFwd (0, 0) = (0, 0) ∧ germInv (0, 0) = (0, 0) ∧
      (∀ ζ ∈ U_r2, germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
        germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
        (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ germFwd ζ‖ ≤ Bz ∧ ‖fderiv ℂ germInv ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ, let w := matApp ((F.sec k).returnDeriv z) (u, v)
        fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
      (∀ u v : ℝ, let w := matApp ((F.sec k).returnDeriv z)⁻¹ (u, v)
        fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ)))) :
    let Bz := (F.sec k).stepBound z
    let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 }
    let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((2 * Bz ^ 2)⁻¹) ^ 2 }
    let gI := sectionLiftStepInv F k z
    DifferentiableOn ℂ gI U_r ∧ gI (0, 0) = (0, 0) ∧
    (∀ ζ ∈ U_r2, centeredSectionLiftStep F k z ζ ∈ U_r ∧ gI (centeredSectionLiftStep F k z ζ) = ζ ∧
      gI ζ ∈ U_r ∧ centeredSectionLiftStep F k z (gI ζ) = ζ) ∧
    (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r → (gI (u, v)).1.im = 0 ∧ (gI (u, v)).2.im = 0) ∧
    (∀ ζ ∈ U_r, ‖fderiv ℂ gI ζ‖ ≤ Bz) ∧
    (∀ u v : ℝ, let w := matApp ((F.sec k).returnDeriv z)⁻¹ (u, v)
      fderiv ℂ gI (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) := by
  intro Bz U_r U_r2
  have hU2_sub : U_r2 ⊆ U_r := fun ζ hζ => by
    have hinv_le : (2 * Bz ^ 2)⁻¹ ≤ Bz⁻¹ := inv_anti₀ (by linarith) (by nlinarith)
    exact lt_of_lt_of_le hζ (pow_le_pow_left₀ (by positivity) hinv_le 2)
  have hex : ∃ gI : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ gI U_r ∧ gI (0, 0) = (0, 0) ∧
      (∀ ζ ∈ U_r2, centeredSectionLiftStep F k z ζ ∈ U_r ∧ gI (centeredSectionLiftStep F k z ζ) = ζ ∧
        gI ζ ∈ U_r ∧ centeredSectionLiftStep F k z (gI ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r → (gI (u, v)).1.im = 0 ∧ (gI (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ gI ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ, let w := matApp ((F.sec k).returnDeriv z)⁻¹ (u, v)
        fderiv ℂ gI (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) := by
    obtain ⟨gF, gI, _, hgId, hFeq, _, hgI0, hinv, hre, hfd, _, hdI⟩ := hgerm
    refine ⟨gI, hgId, hgI0, fun ζ hζ => ?_, fun u v huv => ⟨(hre u v huv).2.2.1, (hre u v huv).2.2.2⟩,
      fun ζ hζ => (hfd ζ hζ).2, hdI⟩
    have h1 := hinv ζ hζ
    rw [← hFeq ζ (hU2_sub hζ), ← hFeq (gI ζ) h1.2.2.1]
    exact h1
  have heq : sectionLiftStepInv F k z = Classical.choose hex := by
    unfold sectionLiftStepInv; dsimp only; split_ifs with h
    · rfl
    · exact absurd hex h
  dsimp only; rw [heq]; exact Classical.choose_spec hex

/-- One-step outward centered holomorphic germ moving from `outwardDate o_start goNeg m` to
`outwardDate o_start goNeg (m + 1)`. -/
def outwardStepGerm {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (o_start : ℤ) (goNeg : Bool) (m : ℕ) : ℂ × ℂ → ℂ × ℂ :=
  if goNeg then sectionLiftStepInv F k (orb (o_start - ((m + 1 : ℕ) : ℤ)))
  else centeredSectionLiftStep F k (orb (o_start + (m : ℤ)))

/-- One-step outward transfer matrix from `outwardDate o_start goNeg m` to `m + 1`. -/
def outwardStepMat {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (o_start : ℤ) (goNeg : Bool) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  transferMat (F.sec k).returnDeriv orb (outwardDate o_start goNeg m) (outwardDate o_start goNeg (m + 1))

/-- Linear map `v ↦ DA_m[v]` of the second derivative of `outwardStepGerm` at `(0, 0)`. -/
def outwardStepD2 {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (o_start : ℤ) (goNeg : Bool) (m : ℕ) : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := germRealD2 (outwardStepGerm F k orb o_start goNeg m)
  map_add' := germRealD2_add _
  map_smul' c v := by simp [germRealD2_smul]

lemma outwardStepMat_eq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    (hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1) (o_start : ℤ) (goNeg : Bool) (m : ℕ) :
    outwardStepMat F k orb o_start goNeg m =
      if goNeg then ((F.sec k).returnDeriv (orb (o_start - ((m + 1 : ℕ) : ℤ))))⁻¹
      else (F.sec k).returnDeriv (orb (o_start + (m : ℤ))) := by
  unfold outwardStepMat outwardDate
  cases goNeg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show o_start + ((m + 1 : ℕ) : ℤ) = (o_start + (m : ℤ)) + 1 by push_cast; ring, transferMat_step_fwd]
  · simp only [↓reduceIte]
    rw [← transferMat_inv hdet (o_start - ((m + 1 : ℕ) : ℤ)) (o_start - (m : ℤ)),
      show o_start - (m : ℤ) = (o_start - ((m + 1 : ℕ) : ℤ)) + 1 by push_cast; ring, transferMat_step_fwd]

lemma outTransfer_outwardStepMat {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    (hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1) (o_start : ℤ) (goNeg : Bool) (u : ℕ) :
    outTransfer (outwardStepMat F k orb o_start goNeg) 0 u =
      transferMat (F.sec k).returnDeriv orb o_start (outwardDate o_start goNeg u) := by
  induction u with
  | zero => simp [outTransfer_self, outwardDate_zero, transferMat_self]
  | succ m ih =>
    rw [outTransfer_succ _ (Nat.zero_le m), ih]
    unfold outwardStepMat
    exact transferMat_comp hdet o_start (outwardDate o_start goNeg m) (outwardDate o_start goNeg (m + 1))

/-- Outward local linear form `L_form v` (`R21` eq. (11), `Step4b2b2`). -/
def outwardLocalForm (n_stop : ℕ) (A_out : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (DA_out : ℕ → (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (e_start v : ℝ × ℝ) : ℝ :=
  -∑ m ∈ Finset.range n_stop,
    det2 (matApp (outTransfer A_out 0 (m + 1)) e_start)
      (matApp (DA_out m (matApp (outTransfer A_out 0 m) v)) (matApp (outTransfer A_out 0 m) e_start))

lemma outwardLocalForm_add (n_stop : ℕ) (A_out : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (DA_out : ℕ → (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (e_start u v : ℝ × ℝ) :
    outwardLocalForm n_stop A_out DA_out e_start (u + v) =
      outwardLocalForm n_stop A_out DA_out e_start u + outwardLocalForm n_stop A_out DA_out e_start v := by
  unfold outwardLocalForm
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro m _
  rw [matApp_add, map_add]; unfold det2 matApp; simp; ring

lemma outwardLocalForm_smul (n_stop : ℕ) (A_out : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (DA_out : ℕ → (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (e_start : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    outwardLocalForm n_stop A_out DA_out e_start (c • v) =
      c * outwardLocalForm n_stop A_out DA_out e_start v := by
  unfold outwardLocalForm
  rw [mul_neg, Finset.mul_sum]; congr 1
  apply Finset.sum_congr rfl; intro m _
  rw [matApp_smul, map_smul]; unfold det2 matApp; simp; ring

/-- Complexified outward local linear form on `ℂ × ℂ`. -/
def outwardLocalFormC (n_stop : ℕ) (A_out : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (DA_out : ℕ → (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (e_start : ℝ × ℝ) (ζ : ℂ × ℂ) : ℂ :=
  (outwardLocalForm n_stop A_out DA_out e_start (1, 0) : ℂ) * ζ.1 +
    (outwardLocalForm n_stop A_out DA_out e_start (0, 1) : ℂ) * ζ.2

lemma outwardLocalFormC_ofReal2 (n_stop : ℕ) (A_out : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (DA_out : ℕ → (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (e_start v : ℝ × ℝ) :
    outwardLocalFormC n_stop A_out DA_out e_start (ofReal2 v) =
      (outwardLocalForm n_stop A_out DA_out e_start v : ℂ) := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_rhs => rw [hv, outwardLocalForm_add, outwardLocalForm_smul, outwardLocalForm_smul]
  dsimp [outwardLocalFormC, ofReal2]; push_cast; ring

/-- Quantitative Taylor bound on `outwardStepD2` from `F.analytic_germs`. -/
lemma outwardStepD2_norm_le {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {o_start : ℤ} {goNeg : Bool} {m : ℕ}
    (hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1)
    (hstep_germ : let z := orb (if goNeg then o_start - ((m + 1 : ℕ) : ℤ) else o_start + (m : ℤ))
      let Bz := (F.sec k).stepBound z
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((2 * Bz ^ 2)⁻¹) ^ 2 }
      2 ≤ Bz ∧
      ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
        DifferentiableOn ℂ germFwd U_r ∧ DifferentiableOn ℂ germInv U_r ∧
        (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k z ζ) ∧
        germFwd (0, 0) = (0, 0) ∧ germInv (0, 0) = (0, 0) ∧
        (∀ ζ ∈ U_r2, germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
          germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
          (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
          (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0) ∧
        (∀ ζ ∈ U_r, ‖fderiv ℂ germFwd ζ‖ ≤ Bz ∧ ‖fderiv ℂ germInv ζ‖ ≤ Bz) ∧
        (∀ u v : ℝ, let w := matApp ((F.sec k).returnDeriv z) (u, v)
          fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
        (∀ u v : ℝ, let w := matApp ((F.sec k).returnDeriv z)⁻¹ (u, v)
          fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ)))) :
    let z := orb (if goNeg then o_start - ((m + 1 : ℕ) : ℤ) else o_start + (m : ℤ))
    let Bz := (F.sec k).stepBound z
    (∀ v : ℝ × ℝ, eucOpNorm (outwardStepD2 F k orb o_start goNeg m v) ≤ 16 * Bz ^ 2 * norm2 v) ∧
    (∀ p : ℝ × ℝ, norm2 p ≤ Bz⁻¹ / 4 →
      eucOpNorm (germRealMat (outwardStepGerm F k orb o_start goNeg m) p -
        outwardStepMat F k orb o_start goNeg m) ≤ 16 * Bz ^ 2 * norm2 p ∧
      eucOpNorm (germRealMat (outwardStepGerm F k orb o_start goNeg m) p -
        outwardStepMat F k orb o_start goNeg m -
        outwardStepD2 F k orb o_start goNeg m p) ≤ 64 * Bz ^ 3 * norm2 p ^ 2 ∧
      norm2 (germRealVal (outwardStepGerm F k orb o_start goNeg m) p -
        matApp (outwardStepMat F k orb o_start goNeg m) p) ≤ 16 * Bz ^ 2 * norm2 p ^ 2) := by
  dsimp only
  rw [outwardStepMat_eq hdet]
  cases goNeg
  · simp only [Bool.false_eq_true, ↓reduceIte, outwardStepGerm, outwardStepD2, LinearMap.coe_mk, AddHom.coe_mk] at hstep_germ ⊢
    obtain ⟨hBz2, gF, _, hgFd, _, hFeq, hgF0, _, _, _, hfd, hdF, _⟩ := hstep_germ
    let z := orb (o_start + (m : ℤ)); let Bz := (F.sec k).stepBound z
    have hU_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 } := isOpen_eucBallC Bz⁻¹
    have hdiff : DifferentiableOn ℂ (centeredSectionLiftStep F k z) { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 } :=
      hgFd.congr fun ζ hζ => (hFeq ζ hζ).symm
    have hfd_eq : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 →
        fderiv ℂ (centeredSectionLiftStep F k z) ζ = fderiv ℂ gF ζ := fun ζ hζ => by
      have hev : centeredSectionLiftStep F k z =ᶠ[𝓝 ζ] gF :=
        Filter.eventually_of_mem (hU_open.mem_nhds hζ) fun w hw => (hFeq w hw).symm
      exact hev.fderiv_eq
    have h0_mem : ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < (Bz⁻¹) ^ 2 := by
      have hBz_pos : 0 < Bz := by dsimp [Bz, z]; linarith
      simp; positivity
    exact germ_taylor_bounds hBz2 hdiff (by rw [← hFeq (0, 0) h0_mem, hgF0])
      (fun ζ hζ => by rw [hfd_eq ζ hζ]; exact (hfd ζ hζ).1)
      (fun u v => by rw [hfd_eq (0, 0) h0_mem]; exact hdF u v)
  · simp only [↓reduceIte, outwardStepGerm, outwardStepD2, LinearMap.coe_mk, AddHom.coe_mk] at hstep_germ ⊢
    obtain ⟨hBz2, hg⟩ := hstep_germ
    obtain ⟨hgId, hgI0, _, _, hfdI, hdI⟩ := sectionLiftStepInv_spec hBz2 hg
    exact germ_taylor_bounds hBz2 hgId hgI0 hfdI hdI

/-- Uniform operator-norm bound on `outwardLocalForm` depending only on `C_B` and `C_D`
(independent of `n_stop`). -/
lemma abs_outwardLocalForm_le {n_stop : ℕ} {A_out : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {DA_out : ℕ → (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} {e_start : ℝ × ℝ} {C_B C_D : ℝ}
    (hCB : 1 ≤ C_B) (hCD : 1 ≤ C_D) (he1 : norm2 e_start = 1)
    (hrec : ∀ u ≤ n_stop,
      let E_u := matApp (outTransfer A_out 0 u) e_start
      let P_u := outRecMax (fun j => matApp (outTransfer A_out 0 j) e_start) u
      norm2 E_u ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * P_u) ∧
      eucOpNorm (outTransfer A_out 0 u) ≤ C_B * Real.exp ((1005 / 1000 : ℝ) * P_u) ∧
      (u : ℝ) ≤ C_B * (2 + P_u) ^ (4 / 3 : ℝ))
    (hDA : ∀ m < n_stop, ∀ v : ℝ × ℝ, eucOpNorm (DA_out m v) ≤ C_D * (2 + (m : ℝ)) ^ C_D * norm2 v) :
    let c_str : ℝ := (985 / 1000 : ℝ) * C_B ^ (-(3 / 4 : ℝ))
    let maj : ℕ → ℝ := fun m => (C_B ^ 3 * C_D * Real.exp 2) * (2 + (m : ℝ)) ^ C_D * Real.exp (-c_str * (m : ℝ) ^ (3 / 4 : ℝ))
    Summable maj ∧ ∀ v : ℝ × ℝ, |outwardLocalForm n_stop A_out DA_out e_start v| ≤ (∑' m, maj m) * norm2 v := by
  intro c_str maj
  have hCB0 : 0 < C_B := by linarith
  have hCD0 : 0 < C_D := by linarith
  have hc_pos : 0 < c_str := mul_pos (by norm_num) (Real.rpow_pos_of_pos hCB0 _)
  have hmaj_sum : Summable maj :=
    ((summable_poly_stretched_exp (C_u := C_D) hc_pos).mul_left (C_B ^ 3 * C_D * Real.exp 2)).congr
      fun m => by dsimp [maj]; ring
  have hmaj_nn : ∀ m, 0 ≤ maj m := fun m => by
    dsimp [maj]; exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le
  refine ⟨hmaj_sum, fun v => ?_⟩
  unfold outwardLocalForm; rw [abs_neg]
  have hterm : ∀ m ∈ Finset.range n_stop,
      |det2 (matApp (outTransfer A_out 0 (m + 1)) e_start)
        (matApp (DA_out m (matApp (outTransfer A_out 0 m) v)) (matApp (outTransfer A_out 0 m) e_start))| ≤
      maj m * norm2 v := fun m hm => by
    have hm_lt : m < n_stop := Finset.mem_range.mp hm
    let E_seq := fun u => matApp (outTransfer A_out 0 u) e_start
    have hE0 : norm2 (E_seq 0) = 1 := by simp [E_seq, outTransfer_self, matApp_one, he1]
    have hPm_nn : 0 ≤ outRecMax E_seq m := outRecMax_nonneg hE0 m
    have hPm_mono : outRecMax E_seq m ≤ outRecMax E_seq (m + 1) := outRecMax_mono E_seq (Nat.le_succ m)
    have hE1 : norm2 (E_seq (m + 1)) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m) :=
      (hrec (m + 1) hm_lt).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCB0.le)
    have hPlb : C_B ^ (-(3 / 4 : ℝ)) * (m : ℝ) ^ (3 / 4 : ℝ) - 2 ≤ outRecMax E_seq m := by
      have hdiv : (m : ℝ) / C_B ≤ (2 + outRecMax E_seq m) ^ (4 / 3 : ℝ) :=
        (div_le_iff₀ hCB0).mpr (by linarith [(hrec m hm_lt.le).2.2])
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [← Real.rpow_mul (by linarith : 0 ≤ 2 + outRecMax E_seq m), show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one, div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg m) (by positivity),
        Real.inv_rpow hCB0.le, ← Real.rpow_neg hCB0.le] at hpow
      linarith
    have hdet_le : ∀ a b : ℝ × ℝ, |det2 a b| ≤ norm2 a * norm2 b := fun a b => by
      have hsq : (det2 a b) ^ 2 ≤ normSq2 a * normSq2 b := by
        unfold det2 normSq2; nlinarith [sq_nonneg (a.1 * b.1 + a.2 * b.2)]
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (normSq2_nonneg a)] at h1
    have hpow_m_nn : 0 ≤ (2 + (m : ℝ)) ^ C_D := Real.rpow_nonneg (by positivity) _
    have hTm_v : norm2 (matApp (outTransfer A_out 0 m) v) ≤
        C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) * norm2 v :=
      (norm2_matApp_le_eucOpNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hrec m hm_lt.le).2.1 (Real.sqrt_nonneg _))
    have hDA_le : eucOpNorm (DA_out m (matApp (outTransfer A_out 0 m) v)) ≤
        C_D * (2 + (m : ℝ)) ^ C_D * (C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) * norm2 v) :=
      (hDA m hm_lt _).trans (mul_le_mul_of_nonneg_left hTm_v (mul_nonneg hCD0.le hpow_m_nn))
    have harg : norm2 (matApp (DA_out m (matApp (outTransfer A_out 0 m) v)) (E_seq m)) ≤
        C_D * (2 + (m : ℝ)) ^ C_D * (C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) * norm2 v) *
          (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m)) :=
      (norm2_matApp_le_eucOpNorm _ _).trans
        (mul_le_mul hDA_le (hrec m hm_lt.le).1 (Real.sqrt_nonneg _)
          (mul_nonneg (mul_nonneg hCD0.le hpow_m_nn) (mul_nonneg (mul_nonneg hCB0.le (Real.exp_pos _).le) (Real.sqrt_nonneg _))))
    have hexp_comb : Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m) *
        Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) *
        Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m) ≤
        Real.exp 2 * Real.exp (-c_str * (m : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [c_str]; nlinarith [hPlb]
    calc |det2 (E_seq (m + 1)) (matApp (DA_out m (matApp (outTransfer A_out 0 m) v)) (E_seq m))|
        ≤ norm2 (E_seq (m + 1)) * norm2 (matApp (DA_out m (matApp (outTransfer A_out 0 m) v)) (E_seq m)) := hdet_le _ _
      _ ≤ (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m)) *
            (C_D * (2 + (m : ℝ)) ^ C_D * (C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) * norm2 v) *
              (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m))) :=
            mul_le_mul hE1 harg (Real.sqrt_nonneg _) (mul_nonneg hCB0.le (Real.exp_pos _).le)
      _ = (C_B ^ 3 * C_D * (2 + (m : ℝ)) ^ C_D * norm2 v) *
            (Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m) *
              Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) *
              Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m)) := by ring
      _ ≤ (C_B ^ 3 * C_D * (2 + (m : ℝ)) ^ C_D * norm2 v) * (Real.exp 2 * Real.exp (-c_str * (m : ℝ) ^ (3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_comb
              (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hCB0.le 3) hCD0.le) hpow_m_nn) (Real.sqrt_nonneg _))
      _ = maj m * norm2 v := by dsimp [maj]; ring
  calc |∑ m ∈ Finset.range n_stop, _|
      ≤ ∑ m ∈ Finset.range n_stop, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range n_stop, maj m * norm2 v := Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.range n_stop, maj m) * norm2 v := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' m, maj m) * norm2 v :=
        mul_le_mul_of_nonneg_right (hmaj_sum.sum_le_tsum (Finset.range n_stop) fun m _ => hmaj_nn m) (Real.sqrt_nonneg _)

/-! ## 2. Polydisk `fderiv`/`D2` Convergence & Exact `outwardLimStep` Derivatives -/

/-- Uniform convergence of holomorphic maps on `closedBall (0, 0) 3` implies entrywise
convergence of `germRealMat · (0, 0)` and `germRealD2 · v`. -/
lemma polydisk_germRealMat_and_D2_tendsto {g : ℕ → ℂ × ℂ → ℂ × ℂ} {g_lim : ℂ × ℂ → ℂ × ℂ}
    (hg_lim : DifferentiableOn ℂ g_lim (ball ((0 : ℂ), (0 : ℂ)) 4))
    (hg_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (ball ((0 : ℂ), (0 : ℂ)) 4))
    (hg_unif : TendstoUniformlyOn g g_lim atTop (closedBall ((0 : ℂ), (0 : ℂ)) 3)) :
    (∀ a b : Fin 2, Tendsto (fun n => germRealMat (g n) (0, 0) a b) atTop (𝓝 (germRealMat g_lim (0, 0) a b))) ∧
    (∀ (v : ℝ × ℝ) (a b : Fin 2), Tendsto (fun n => germRealD2 (g n) v a b) atTop (𝓝 (germRealD2 g_lim v a b))) := by
  have hmat_unif : ∀ a b : Fin 2, TendstoUniformlyOn (fun n ζ => germMatC (g n) ζ a b)
      (fun ζ => germMatC g_lim ζ a b) atTop (closedBall ((0 : ℂ), (0 : ℂ)) 2) := by
    intro a b; rw [Metric.tendstoUniformlyOn_iff] at hg_unif ⊢
    intro ε hε
    filter_upwards [hg_unif (ε / 8) (by positivity), hg_diff] with n hn hd ζ hζ
    have hdiff_sub : DifferentiableOn ℂ (fun w => g_lim w - g n w) (ball ((0 : ℂ), (0 : ℂ)) (2 + 1)) :=
      (hg_lim.sub hd).mono (ball_subset_ball (by norm_num))
    have hbd_sub : ∀ w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (2 + 1), ‖g_lim w - g n w‖ ≤ ε / 8 := fun w hw => by
      have h1 := hn w (by norm_num at hw; exact hw); rw [dist_eq_norm] at h1; exact h1.le
    have hfd_le : ‖fderiv ℂ (fun w => g_lim w - g n w) ζ‖ ≤ 4 * (ε / 8) :=
      polydisk_fderiv_norm_le (R := 2) (by norm_num) (by positivity) hdiff_sub hbd_sub hζ
    have hζ_in : ζ ∈ ball ((0 : ℂ), (0 : ℂ)) 4 := closedBall_subset_ball (by norm_num) hζ
    have hfd_sub : fderiv ℂ (fun w => g_lim w - g n w) ζ = fderiv ℂ g_lim ζ - fderiv ℂ (g n) ζ :=
      fderiv_sub (hg_lim.differentiableAt (isOpen_ball.mem_nhds hζ_in))
        (hd.differentiableAt (isOpen_ball.mem_nhds hζ_in))
    have hdiff_mat : germMatC g_lim ζ a b - germMatC (g n) ζ a b =
        germMatC (fun w => g_lim w - g n w) ζ a b := by
      fin_cases a <;> fin_cases b <;> simp [germMatC, hfd_sub]
    rw [dist_eq_norm, hdiff_mat]
    exact (norm_germMatC_entry_le hfd_le a b).trans_lt (by linarith)
  refine ⟨fun a b => ?_, fun v a b => ?_⟩
  · have h0 := (Metric.tendstoUniformlyOn_iff.mp (hmat_unif a b))
    have hlimC : Tendsto (fun n => germMatC (g n) (0, 0) a b) atTop (𝓝 (germMatC g_lim (0, 0) a b)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0 ε hε)
      exact ⟨N, fun n hn => by rw [dist_comm]; exact hN n hn (0, 0) (mem_closedBall_self (by norm_num))⟩
    exact (Complex.continuous_re.tendsto _).comp hlimC
  · by_cases hv : norm2 v = 0
    · have hv0 : v = (0, 0) := by
        have hsq : normSq2 v = 0 := by
          have := congrArg (· ^ 2) hv; rwa [norm2, Real.sq_sqrt (normSq2_nonneg v), zero_pow (by norm_num)] at this
        ext <;> (unfold normSq2 at hsq; nlinarith [sq_nonneg v.1, sq_nonneg v.2])
      subst hv0; simp [germRealD2_zero]
    · have hv_pos : 0 < norm2 v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
      let u : ℝ × ℝ := (norm2 v)⁻¹ • v
      have hu : norm2 u = 1 := by
        dsimp [u]; rw [norm2_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv]
      have husq : u.1 ^ 2 + u.2 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hu; rwa [norm2, Real.sq_sqrt (normSq2_nonneg u), one_pow] at this
      have hv_eq : v = norm2 v • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
      have hslice_lim : Tendsto (fun n => germRealD2 (g n) u a b) atTop (𝓝 (germRealD2 g_lim u a b)) := by
        have hball_sub : { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 : ℝ) ^ 2 } ⊆ ball ((0 : ℂ), (0 : ℂ)) 4 := fun ζ hζ => by
          have hζ' : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 : ℝ) ^ 2 := hζ
          rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
          have h1 : ‖ζ.1‖ < 2 := by nlinarith [norm_nonneg ζ.1, sq_nonneg ‖ζ.2‖]
          have h2 : ‖ζ.2‖ < 2 := by nlinarith [norm_nonneg ζ.2, sq_nonneg ‖ζ.1‖]
          exact max_lt (by linarith) (by linarith)
        have hslice_in : ∀ z ∈ ball (0 : ℂ) 2, (z * (u.1 : ℂ), z * (u.2 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 : ℝ) ^ 2 } :=
          fun z hz => by
            rw [mem_ball, dist_zero_right] at hz
            show ‖z * (u.1 : ℂ)‖ ^ 2 + ‖z * (u.2 : ℂ)‖ ^ 2 < (2 : ℝ) ^ 2
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
            rw [show ‖z‖ ^ 2 * u.1 ^ 2 + ‖z‖ ^ 2 * u.2 ^ 2 = ‖z‖ ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring, husq, mul_one]
            exact pow_lt_pow_left₀ hz (norm_nonneg z) (by norm_num)
        have hgl_diff : DifferentiableOn ℂ (fun z : ℂ => germMatC g_lim (z * (u.1 : ℂ), z * (u.2 : ℂ)) a b) (ball 0 2) :=
          (differentiableOn_germMatC_entry (hg_lim.mono hball_sub) a b).comp
            ((differentiable_id.mul_const (u.1 : ℂ)).prodMk (differentiable_id.mul_const (u.2 : ℂ))).differentiableOn hslice_in
        have hderivC : Tendsto (fun n => fderiv ℂ (fun ζ => germMatC (g n) ζ a b) (0, 0) ((u.1 : ℂ), (u.2 : ℂ)))
            atTop (𝓝 (fderiv ℂ (fun ζ => germMatC g_lim ζ a b) (0, 0) ((u.1 : ℂ), (u.2 : ℂ)))) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          have hmu := (Metric.tendstoUniformlyOn_iff.mp (hmat_unif a b)) (ε / 2) (by positivity)
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hmu.and hg_diff)
          refine ⟨N, fun n hn => ?_⟩
          obtain ⟨hmu_n, hd_n⟩ := hN n hn
          have hgn_diff : DifferentiableOn ℂ (fun z : ℂ => germMatC (g n) (z * (u.1 : ℂ), z * (u.2 : ℂ)) a b) (ball 0 2) :=
            (differentiableOn_germMatC_entry (hd_n.mono hball_sub) a b).comp
              ((differentiable_id.mul_const (u.1 : ℂ)).prodMk (differentiable_id.mul_const (u.2 : ℂ))).differentiableOn hslice_in
          have hlin1 : HasDerivAt (fun z : ℂ => z * (u.1 : ℂ)) (u.1 : ℂ) 0 := by
            simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const (u.1 : ℂ)
          have hlin2 : HasDerivAt (fun z : ℂ => z * (u.2 : ℂ)) (u.2 : ℂ) 0 := by
            simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const (u.2 : ℂ)
          have hlin : HasDerivAt (fun z : ℂ => (z * (u.1 : ℂ), z * (u.2 : ℂ))) ((u.1 : ℂ), (u.2 : ℂ)) 0 :=
            hlin1.prodMk hlin2
          have h0e : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 : ℝ) ^ 2 } := by simp
          have h0eq : ((0 : ℂ) * (u.1 : ℂ), (0 : ℂ) * (u.2 : ℂ)) = ((0 : ℂ), (0 : ℂ)) := by simp
          have hdl : deriv (fun z => germMatC g_lim (z * (u.1 : ℂ), z * (u.2 : ℂ)) a b) 0 =
              fderiv ℂ (fun ζ => germMatC g_lim ζ a b) (0, 0) ((u.1 : ℂ), (u.2 : ℂ)) := by
            have hdf := ((differentiableOn_germMatC_entry (hg_lim.mono hball_sub) a b).differentiableAt
              ((isOpen_eucBallC 2).mem_nhds h0e)).hasFDerivAt
            have hcomp := (h0eq.symm ▸ hdf).comp_hasDerivAt 0 hlin
            simpa only [Function.comp_def, h0eq] using hcomp.deriv
          have hdn : deriv (fun z => germMatC (g n) (z * (u.1 : ℂ), z * (u.2 : ℂ)) a b) 0 =
              fderiv ℂ (fun ζ => germMatC (g n) ζ a b) (0, 0) ((u.1 : ℂ), (u.2 : ℂ)) := by
            have hdf := ((differentiableOn_germMatC_entry (hd_n.mono hball_sub) a b).differentiableAt
              ((isOpen_eucBallC 2).mem_nhds h0e)).hasFDerivAt
            have hcomp := (h0eq.symm ▸ hdf).comp_hasDerivAt 0 hlin
            simpa only [Function.comp_def, h0eq] using hcomp.deriv
          have hbd := norm_deriv_le_of_closedBall (Ω := ball (0 : ℂ) 2) isOpen_ball (R₁ := 0) (R₂ := 1)
            (B := ε / 2) le_rfl (by norm_num) (by positivity) (closedBall_subset_ball (by norm_num))
            (hgn_diff.sub hgl_diff)
            (fun z hz => by
              have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
              have hu1 : |u.1| ≤ 1 ∧ |u.2| ≤ 1 :=
                ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.2]⟩,
                 abs_le.mpr ⟨by nlinarith [sq_nonneg u.1], by nlinarith [sq_nonneg u.1]⟩⟩
              have hmem : (z * (u.1 : ℂ), z * (u.2 : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) 2 := by
                rw [mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
                simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact max_le (by nlinarith [norm_nonneg z, abs_nonneg u.1]) (by nlinarith [norm_nonneg z, abs_nonneg u.2])
              have h1 := hmu_n _ hmem; rw [dist_comm, dist_eq_norm] at h1; exact h1.le)
            0 (mem_closedBall_self le_rfl)
          rw [deriv_sub (hgn_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))))
            (hgl_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))), hdn, hdl] at hbd
          rw [dist_eq_norm]; exact hbd.trans_lt (by linarith)
        exact (Complex.continuous_re.tendsto _).comp hderivC
      have hscaled := (tendsto_const_nhds (x := norm2 v)).mul hslice_lim
      have hlim_v : norm2 v * germRealD2 g_lim u a b = germRealD2 g_lim v a b := by
        conv_rhs => rw [hv_eq, germRealD2_smul]
        simp only [Matrix.smul_apply, smul_eq_mul]
      rw [hlim_v] at hscaled
      exact hscaled.congr fun n => by
        conv_rhs => rw [hv_eq, germRealD2_smul]
        simp only [Matrix.smul_apply, smul_eq_mul]

/-- Fast helper: if `fderiv ℂ g ζ` agrees with matrix multiplication by `M`, then `germMatC g ζ = M`. -/
private lemma germMatC_eq_of_fderiv {g : ℂ × ℂ → ℂ × ℂ} {ζ : ℂ × ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hfd : ∀ w : ℂ × ℂ, fderiv ℂ g ζ w = (M 0 0 * w.1 + M 0 1 * w.2, M 1 0 * w.1 + M 1 1 * w.2)) :
    germMatC g ζ = M := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [germMatC, hfd]

/-- Fast helper: `(A.map ofReal * M * A⁻¹.map ofReal)` applied to `w` equals
`matAppComplex A (M_app (matAppComplex A⁻¹ w))`. -/
private lemma conj_matC_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ × ℂ) :
    let C := A.map Complex.ofReal * M * A⁻¹.map Complex.ofReal
    let u := matAppComplex A⁻¹ w
    matAppComplex A (M 0 0 * u.1 + M 0 1 * u.2, M 1 0 * u.1 + M 1 1 * u.2) =
      (C 0 0 * w.1 + C 0 1 * w.2, C 1 0 * w.1 + C 1 1 * w.2) := by
  ext <;> simp [matAppComplex, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Exact `germRealMat` and `germRealD2` of `limitingCenteredPhysicalStep` in reversed coordinates
(`inwardFwd = false`, `B_in = actionFrame s₀ * reversalFrame`). -/
lemma limitingCenteredPhysicalStep_outward_deriv_D2 {D_plus D_minus s₀ A : ℝ} {d : SineSchedule}
    {sh : Bool} {idx : ℤ} (hs₀ : s₀ ≠ 0)
    (hK : A * d.entry idx.natAbs = 2 * Real.pi * (sheetD D_plus D_minus sh / |s₀|))
    (z_cur : ℝ × ℝ) :
    let B := actionFrame s₀ * reversalFrame
    let qp := matApp reversalFrame z_cur
    let g := limitingCenteredPhysicalStep D_plus D_minus s₀ sh qp.1 qp.2
    germRealMat g (0, 0) = B * invStepDerivMat A d idx z_cur * B⁻¹ ∧
    ∀ v : ℝ × ℝ, germRealD2 g v = B * invStepDerivMatD A d idx z_cur (matApp B⁻¹ v) * B⁻¹ := by
  intro B qp g
  have hdetA : (actionFrame s₀).det ≠ 0 := actionFrame_det_ne_zero hs₀
  have hBinv : B⁻¹ = reversalFrame * (actionFrame s₀)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc B * (reversalFrame * (actionFrame s₀)⁻¹)
        = actionFrame s₀ * (reversalFrame * reversalFrame) * (actionFrame s₀)⁻¹ := by dsimp [B]; noncomm_ring
      _ = actionFrame s₀ * (actionFrame s₀)⁻¹ := by rw [reversalFrame_mul_self, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetA)
  let K : ℝ := A * d.entry idx.natAbs
  have hKc : (2 : ℂ) * (Real.pi : ℂ) * ((sheetD D_plus D_minus sh : ℂ) / ((|s₀| : ℝ) : ℂ)) = (K : ℂ) := by
    dsimp [K]; rw [hK]; push_cast; rfl
  let A_mat : Matrix (Fin 2) (Fin 2) ℝ := actionFrame s₀
  let L_inv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (((A_mat⁻¹ 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (A_mat⁻¹ 0 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
     ((A_mat⁻¹ 1 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (A_mat⁻¹ 1 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ))
  let L_fwd : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (((A_mat 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (A_mat 0 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
     ((A_mat 1 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (A_mat 1 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ))
  have hLinv_app : ∀ ζ, L_inv ζ = matAppComplex A_mat⁻¹ ζ := fun ζ => by ext <;> simp [L_inv, matAppComplex]
  have hLfwd_app : ∀ ζ, L_fwd ζ = matAppComplex A_mat ζ := fun ζ => by ext <;> simp [L_fwd, matAppComplex]
  let F_ang : ℂ × ℂ → ℂ × ℂ := fun w =>
    (2 * w.1 - w.2 + (K : ℂ) * (Complex.sin ((qp.1 : ℂ) + w.1) - Complex.sin (qp.1 : ℂ)), w.1)
  have hg_eq : g = fun ζ => L_fwd (F_ang (L_inv ζ)) := by
    funext ζ; rw [hLfwd_app, hLinv_app]; dsimp only [g, limitingCenteredPhysicalStep, limitingComplexStep, F_ang]
    rw [hKc]; congr 1; ext <;> simp <;> ring
  have hFang_fderiv : ∀ w : ℂ × ℂ, HasFDerivAt F_ang
      ((((2 + (K : ℂ) * Complex.cos ((qp.1 : ℂ) + w.1)) • ContinuousLinearMap.fst ℂ ℂ ℂ -
          ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ))) w := fun w => by
    have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) w := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) w := hasFDerivAt_snd
    have hsin : HasFDerivAt (fun z : ℂ × ℂ => Complex.sin ((qp.1 : ℂ) + z.1))
        (Complex.cos ((qp.1 : ℂ) + w.1) • ContinuousLinearMap.fst ℂ ℂ ℂ) w := by
      have hc := (Complex.hasDerivAt_sin ((qp.1 : ℂ) + w.1)).comp_hasFDerivAt w ((hasFDerivAt_const _ w).add h1)
      convert hc using 1
      · funext z; rfl
      · rw [zero_add]
    have hc1 : HasFDerivAt (fun z : ℂ × ℂ => 2 * z.1 - z.2 + (K : ℂ) * (Complex.sin ((qp.1 : ℂ) + z.1) - Complex.sin (qp.1 : ℂ)))
        ((2 + (K : ℂ) * Complex.cos ((qp.1 : ℂ) + w.1)) • ContinuousLinearMap.fst ℂ ℂ ℂ -
          ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
      have hcomb := (((h1.const_mul (2 : ℂ)).sub h2).add ((hsin.sub (hasFDerivAt_const (Complex.sin (qp.1 : ℂ)) w)).const_mul (K : ℂ)))
      convert hcomb using 1; ext <;> simp
    exact hc1.prodMk h1
  let M_ang : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ζ =>
    !![2 + (K : ℂ) * Complex.cos ((qp.1 : ℂ) + (matAppComplex A_mat⁻¹ ζ).1), -1; 1, 0]
  have hg_matC : ∀ ζ : ℂ × ℂ, germMatC g ζ = A_mat.map Complex.ofReal * M_ang ζ * A_mat⁻¹.map Complex.ofReal := by
    intro ζ
    have hfd : fderiv ℂ g ζ = L_fwd.comp (((((2 + (K : ℂ) * Complex.cos ((qp.1 : ℂ) + (L_inv ζ).1)) •
        ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)).comp L_inv)) := by
      rw [hg_eq]
      exact (L_fwd.hasFDerivAt.comp ζ ((hFang_fderiv (L_inv ζ)).comp ζ L_inv.hasFDerivAt)).fderiv
    apply germMatC_eq_of_fderiv; intro w
    rw [hfd]; simp only [ContinuousLinearMap.comp_apply, hLfwd_app, hLinv_app]
    rw [← conj_matC_apply A_mat (M_ang ζ) w]
    congr 1; ext <;> simp [M_ang, sub_eq_add_neg]
  have hqp1 : qp.1 = -z_cur.2 := by simp [qp, matApp, reversalFrame]
  have hconj_mat : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      B * (reversalFrame * M * reversalFrame) * B⁻¹ = A_mat * M * A_mat⁻¹ := fun M => by
    rw [hBinv]; dsimp [B]
    calc A_mat * reversalFrame * (reversalFrame * M * reversalFrame) * (reversalFrame * A_mat⁻¹)
        = A_mat * (reversalFrame * reversalFrame) * M * (reversalFrame * reversalFrame) * A_mat⁻¹ := by noncomm_ring
      _ = A_mat * M * A_mat⁻¹ := by rw [reversalFrame_mul_self, Matrix.mul_one, Matrix.mul_one]
  refine ⟨?_, fun v => ?_⟩
  · have hrev : reversalFrame * !![2 + K * Real.cos (-z_cur.2), -1; 1, 0] * reversalFrame = invStepDerivMat A d idx z_cur := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [reversalFrame, invStepDerivMat, K, Real.cos_neg, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← hrev, hconj_mat]
    have hM0 : M_ang (0, 0) = (!![2 + K * Real.cos (-z_cur.2), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [M_ang, matAppComplex, hqp1, Complex.ofReal_cos, Complex.ofReal_neg]
    ext a b
    simp only [germRealMat, Matrix.of_apply, Complex.ofReal_zero]
    rw [hg_matC (0, 0), hM0]
    simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos]
  · have hM_fderiv : ∀ (a b : Fin 2), HasFDerivAt (fun ζ : ℂ × ℂ => germMatC g ζ a b)
        ((-(K : ℂ) * Complex.sin (qp.1 : ℂ) * (A_mat a 0 * A_mat⁻¹ 0 b : ℂ)) •
            ((A_mat⁻¹ 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (A_mat⁻¹ 0 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) (0, 0) := fun a b => by
      have heq : (fun ζ => germMatC g ζ a b) = fun ζ =>
          (A_mat a 0 * A_mat⁻¹ 0 b : ℂ) * (2 + (K : ℂ) * Complex.cos ((qp.1 : ℂ) + (matAppComplex A_mat⁻¹ ζ).1)) +
          ((A_mat a 0 * (-A_mat⁻¹ 1 b) + A_mat a 1 * A_mat⁻¹ 0 b : ℝ) : ℂ) := by
        funext ζ; rw [hg_matC ζ]
        fin_cases a <;> fin_cases b <;>
          simp [M_ang, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [heq]
      have hlin : HasFDerivAt (fun ζ : ℂ × ℂ => (qp.1 : ℂ) + (matAppComplex A_mat⁻¹ ζ).1)
          ((A_mat⁻¹ 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (A_mat⁻¹ 0 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) := by
        have hfst : HasFDerivAt (fun ζ : ℂ × ℂ => ζ.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) ((0 : ℂ), (0 : ℂ)) := hasFDerivAt_fst
        have hsnd : HasFDerivAt (fun ζ : ℂ × ℂ => ζ.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) ((0 : ℂ), (0 : ℂ)) := hasFDerivAt_snd
        have h1 := (hfst.const_mul (A_mat⁻¹ 0 0 : ℂ)).add (hsnd.const_mul (A_mat⁻¹ 0 1 : ℂ))
        have h2 := (hasFDerivAt_const (qp.1 : ℂ) ((0 : ℂ), (0 : ℂ))).add h1
        convert h2 using 1
        · funext ζ; simp [matAppComplex]
        · rw [zero_add]
      have hcos := (Complex.hasDerivAt_cos ((qp.1 : ℂ) + (matAppComplex A_mat⁻¹ (0, 0)).1)).comp_hasFDerivAt (0, 0) hlin
      have hsimp : (qp.1 : ℂ) + (matAppComplex A_mat⁻¹ (0, 0)).1 = (qp.1 : ℂ) := by simp [matAppComplex]
      rw [hsimp] at hcos
      have htot := (((hasFDerivAt_const (2 : ℂ) ((0 : ℂ), (0 : ℂ))).add (hcos.const_mul (K : ℂ))).const_mul
        (A_mat a 0 * A_mat⁻¹ 0 b : ℂ)).add (hasFDerivAt_const ((A_mat a 0 * (-A_mat⁻¹ 1 b) + A_mat a 1 * A_mat⁻¹ 0 b : ℝ) : ℂ) ((0 : ℂ), (0 : ℂ)))
      convert htot using 1
      · funext ζ; rfl
      · ext <;> simp <;> ring
    have hu1 : (matApp A_mat⁻¹ v).1 = -(matApp B⁻¹ v).2 := by
      rw [hBinv, matApp_mul]; simp [matApp, reversalFrame, A_mat]
    have hrevD : reversalFrame * !![-K * Real.sin (-z_cur.2) * (matApp A_mat⁻¹ v).1, 0; 0, 0] * reversalFrame =
        invStepDerivMatD A d idx z_cur (matApp B⁻¹ v) := by
      rw [hu1, Real.sin_neg]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [reversalFrame, invStepDerivMatD, K, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← hrevD, hconj_mat]
    ext a b
    simp only [germRealD2, Matrix.of_apply, (hM_fderiv a b).fderiv, hqp1]
    have hre : ((-(K : ℂ) * Complex.sin ((-z_cur.2 : ℝ) : ℂ) * (A_mat a 0 * A_mat⁻¹ 0 b : ℂ)) *
        ((A_mat⁻¹ 0 0 : ℂ) * (v.1 : ℂ) + (A_mat⁻¹ 0 1 : ℂ) * (v.2 : ℂ))).re =
        (-K * Real.sin (-z_cur.2) * (A_mat a 0 * A_mat⁻¹ 0 b)) * (A_mat⁻¹ 0 0 * v.1 + A_mat⁻¹ 0 1 * v.2) := by
      rw [← Complex.ofReal_sin]; norm_cast
    change ((-(K : ℂ) * Complex.sin ((-z_cur.2 : ℝ) : ℂ) * (A_mat a 0 * A_mat⁻¹ 0 b : ℂ)) *
        ((A_mat⁻¹ 0 0 : ℂ) * (v.1 : ℂ) + (A_mat⁻¹ 0 1 : ℂ) * (v.2 : ℂ))).re = _
    rw [hre]; simp [matApp, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Exact `germRealMat` and `germRealD2` of `limitingCenteredPhysicalStepInv`
(`inwardFwd = true`, `B_in = actionFrame s₀`). -/
lemma limitingCenteredPhysicalStepInv_outward_deriv_D2 {D_plus D_minus s₀ A : ℝ} {d : SineSchedule}
    {sh : Bool} {idx : ℤ} (_hs₀ : s₀ ≠ 0)
    (hK : A * d.entry idx.natAbs = 2 * Real.pi * (sheetD D_plus D_minus sh / |s₀|))
    (z_cur : ℝ × ℝ) (p_unused : ℝ) :
    let B := actionFrame s₀
    let g := limitingCenteredPhysicalStepInv D_plus D_minus s₀ sh z_cur.2 p_unused
    germRealMat g (0, 0) = B * invStepDerivMat A d idx z_cur * B⁻¹ ∧
    ∀ v : ℝ × ℝ, germRealD2 g v = B * invStepDerivMatD A d idx z_cur (matApp B⁻¹ v) * B⁻¹ := by
  intro B g
  let K : ℝ := A * d.entry idx.natAbs
  let L_inv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (((B⁻¹ 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (B⁻¹ 0 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
     ((B⁻¹ 1 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (B⁻¹ 1 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ))
  let L_fwd : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (((B 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (B 0 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
     ((B 1 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (B 1 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ))
  have hLinv_app : ∀ ζ, L_inv ζ = matAppComplex B⁻¹ ζ := fun ζ => by ext <;> simp [L_inv, matAppComplex]
  have hLfwd_app : ∀ ζ, L_fwd ζ = matAppComplex B ζ := fun ζ => by ext <;> simp [L_fwd, matAppComplex]
  let F_ang : ℂ × ℂ → ℂ × ℂ := fun w =>
    (w.2, 2 * w.2 - w.1 + (K : ℂ) * (Complex.sin ((z_cur.2 : ℂ) + w.2) - Complex.sin (z_cur.2 : ℂ)))
  have hg_eq : g = fun ζ => L_fwd (F_ang (L_inv ζ)) := by
    funext ζ; rw [hLfwd_app, hLinv_app]; dsimp only [g, limitingCenteredPhysicalStepInv, F_ang]
    have hK' : ((2 * Real.pi * (sheetD D_plus D_minus sh / |s₀|) : ℝ) : ℂ) = (K : ℂ) := by dsimp [K]; rw [hK]
    rw [hK']
  have hFang_fderiv : ∀ w : ℂ × ℂ, HasFDerivAt F_ang
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        ((-ContinuousLinearMap.fst ℂ ℂ ℂ) +
          (2 + (K : ℂ) * Complex.cos ((z_cur.2 : ℂ) + w.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ)) w := fun w => by
    have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) w := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) w := hasFDerivAt_snd
    have hsin : HasFDerivAt (fun z : ℂ × ℂ => Complex.sin ((z_cur.2 : ℂ) + z.2))
        (Complex.cos ((z_cur.2 : ℂ) + w.2) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
      have hc := (Complex.hasDerivAt_sin ((z_cur.2 : ℂ) + w.2)).comp_hasFDerivAt w ((hasFDerivAt_const _ w).add h2)
      convert hc using 1
      · funext z; rfl
      · rw [zero_add]
    have hc2 : HasFDerivAt (fun z : ℂ × ℂ => 2 * z.2 - z.1 + (K : ℂ) * (Complex.sin ((z_cur.2 : ℂ) + z.2) - Complex.sin (z_cur.2 : ℂ)))
        ((-ContinuousLinearMap.fst ℂ ℂ ℂ) +
          (2 + (K : ℂ) * Complex.cos ((z_cur.2 : ℂ) + w.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
      have hcomb := (((h2.const_mul (2 : ℂ)).sub h1).add ((hsin.sub (hasFDerivAt_const (Complex.sin (z_cur.2 : ℂ)) w)).const_mul (K : ℂ)))
      convert hcomb using 1; ext <;> simp
    exact h2.prodMk hc2
  let M_ang : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ζ =>
    !![0, 1; -1, 2 + (K : ℂ) * Complex.cos ((z_cur.2 : ℂ) + (matAppComplex B⁻¹ ζ).2)]
  have hg_matC : ∀ ζ : ℂ × ℂ, germMatC g ζ = B.map Complex.ofReal * M_ang ζ * B⁻¹.map Complex.ofReal := by
    intro ζ
    have hfd : fderiv ℂ g ζ = L_fwd.comp (((ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        ((-ContinuousLinearMap.fst ℂ ℂ ℂ) +
          (2 + (K : ℂ) * Complex.cos ((z_cur.2 : ℂ) + (L_inv ζ).2)) • ContinuousLinearMap.snd ℂ ℂ ℂ)).comp L_inv) := by
      rw [hg_eq]
      exact (L_fwd.hasFDerivAt.comp ζ ((hFang_fderiv (L_inv ζ)).comp ζ L_inv.hasFDerivAt)).fderiv
    apply germMatC_eq_of_fderiv; intro w
    rw [hfd]; simp only [ContinuousLinearMap.comp_apply, hLfwd_app, hLinv_app]
    rw [← conj_matC_apply B (M_ang ζ) w]
    congr 1; ext <;> simp [M_ang]
  refine ⟨?_, fun v => ?_⟩
  · have hM0 : M_ang (0, 0) = (invStepDerivMat A d idx z_cur).map Complex.ofReal := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [M_ang, invStepDerivMat, K, matAppComplex, Complex.ofReal_cos]
    ext a b
    simp only [germRealMat, Matrix.of_apply, Complex.ofReal_zero]
    rw [hg_matC (0, 0), hM0]
    simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos]
  · have hM_fderiv : ∀ (a b : Fin 2), HasFDerivAt (fun ζ : ℂ × ℂ => germMatC g ζ a b)
        ((-(K : ℂ) * Complex.sin (z_cur.2 : ℂ) * (B a 1 * B⁻¹ 1 b : ℂ)) •
            ((B⁻¹ 1 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (B⁻¹ 1 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) (0, 0) := fun a b => by
      have heq : (fun ζ => germMatC g ζ a b) = fun ζ =>
          (B a 1 * B⁻¹ 1 b : ℂ) * (2 + (K : ℂ) * Complex.cos ((z_cur.2 : ℂ) + (matAppComplex B⁻¹ ζ).2)) +
          ((B a 0 * B⁻¹ 1 b - B a 1 * B⁻¹ 0 b : ℝ) : ℂ) := by
        funext ζ; rw [hg_matC ζ]
        fin_cases a <;> fin_cases b <;>
          simp [M_ang, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [heq]
      have hlin : HasFDerivAt (fun ζ : ℂ × ℂ => (z_cur.2 : ℂ) + (matAppComplex B⁻¹ ζ).2)
          ((B⁻¹ 1 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (B⁻¹ 1 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) := by
        have hfst : HasFDerivAt (fun ζ : ℂ × ℂ => ζ.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) ((0 : ℂ), (0 : ℂ)) := hasFDerivAt_fst
        have hsnd : HasFDerivAt (fun ζ : ℂ × ℂ => ζ.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) ((0 : ℂ), (0 : ℂ)) := hasFDerivAt_snd
        have h1 := (hfst.const_mul (B⁻¹ 1 0 : ℂ)).add (hsnd.const_mul (B⁻¹ 1 1 : ℂ))
        have h2 := (hasFDerivAt_const (z_cur.2 : ℂ) ((0 : ℂ), (0 : ℂ))).add h1
        convert h2 using 1
        · funext ζ; simp [matAppComplex]
        · rw [zero_add]
      have hcos := (Complex.hasDerivAt_cos ((z_cur.2 : ℂ) + (matAppComplex B⁻¹ (0, 0)).2)).comp_hasFDerivAt (0, 0) hlin
      have hsimp : (z_cur.2 : ℂ) + (matAppComplex B⁻¹ (0, 0)).2 = (z_cur.2 : ℂ) := by simp [matAppComplex]
      rw [hsimp] at hcos
      have htot := (((hasFDerivAt_const (2 : ℂ) ((0 : ℂ), (0 : ℂ))).add (hcos.const_mul (K : ℂ))).const_mul
        (B a 1 * B⁻¹ 1 b : ℂ)).add (hasFDerivAt_const ((B a 0 * B⁻¹ 1 b - B a 1 * B⁻¹ 0 b : ℝ) : ℂ) ((0 : ℂ), (0 : ℂ)))
      convert htot using 1
      · funext ζ; rfl
      · ext <;> simp <;> ring
    ext a b
    simp only [germRealD2, Matrix.of_apply, (hM_fderiv a b).fderiv]
    have hre : ((-(K : ℂ) * Complex.sin (z_cur.2 : ℂ) * (B a 1 * B⁻¹ 1 b : ℂ)) *
        ((B⁻¹ 1 0 : ℂ) * (v.1 : ℂ) + (B⁻¹ 1 1 : ℂ) * (v.2 : ℂ))).re =
        (-K * Real.sin z_cur.2 * (B a 1 * B⁻¹ 1 b)) * (B⁻¹ 1 0 * v.1 + B⁻¹ 1 1 * v.2) := by
      rw [← Complex.ofReal_sin]; norm_cast
    change ((-(K : ℂ) * Complex.sin (z_cur.2 : ℂ) * (B a 1 * B⁻¹ 1 b : ℂ)) *
        ((B⁻¹ 1 0 : ℂ) * (v.1 : ℂ) + (B⁻¹ 1 1 : ℂ) * (v.2 : ℂ))).re = _
    rw [hre]; simp [invStepDerivMatD, K, matApp, Matrix.mul_apply, Fin.sum_univ_two]; ring

end

end SmallParameterStandardMap.R22.Step6
