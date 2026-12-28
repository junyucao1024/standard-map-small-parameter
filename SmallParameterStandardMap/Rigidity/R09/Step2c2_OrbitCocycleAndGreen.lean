module

public import SmallParameterStandardMap.Rigidity.R09.Step2a_RepeatedOrbit

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c2): Two-Sided Cocycle, Sign-Independent Projections, Green Kernel & Gronwall

Shared linear-algebraic and hyperbolic cocycle infrastructure for BOTH `R09` and `R24`:
1. **`orbitAt` & `cocycleStep`**: two-sided integer-date orbit `w_j` (`j : ℤ`) and derivative
   cocycle `T^w_{l, j}` (`det = 1`, full groupoid law `T_{k, j} * T_{l, k} = T_{l, j}`).
2. **Canonical unit directions & sign-independent projections**: `unitU A d z`, `unitS A d z`,
   `projMatS A d z`, `projMatU A d z`, and `greenKernel A d w j l` (completely independent of
   sign choices `±unitU, ±unitS`), with exact jump recurrence and operator norm bounds.
3. **`discrete_gronwall_prod` & `variation_of_constants_det2`**: discrete Gronwall inequality
   and determinant variation-of-constants identity (`det T = 1` cancels the future propagator!).
4. **`projGamma_deriv_decay_at`**: uniform `O(exp (-1.94 χ i))` derivative convergence of
   `D.Γ i t` to `D.Y_seq i` along short stable arcs (from `CanonicalCurve.norm_deriv_Γ_C_sub_Y_le`).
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

/-! ### 1. Two-sided orbit `orbitAt` and two-sided derivative cocycle `cocycleStep` -/

def orbitAt (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j : ℤ) :
    Fin d.period × RadianTorus :=
  if 0 ≤ j then (scheduleMap A d)^[j.toNat] w else (scheduleInvMap A d)^[(-j).toNat] w

lemma orbitAt_zero (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) :
    orbitAt A d w 0 = w := by simp [orbitAt]

lemma orbitAt_nat (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (k : ℕ) :
    orbitAt A d w (k : ℤ) = (scheduleMap A d)^[k] w := by simp [orbitAt]

lemma orbitAt_neg_nat (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (k : ℕ) :
    orbitAt A d w (-(k : ℤ)) = (scheduleInvMap A d)^[k] w := by
  cases k with
  | zero => simp [orbitAt]
  | succ k =>
    have hlt : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
    simp only [orbitAt, hlt, ↓reduceIte, neg_neg, Int.toNat_natCast]

lemma orbitAt_add_one (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j : ℤ) :
    orbitAt A d w (j + 1) = scheduleMap A d (orbitAt A d w j) := by
  by_cases hj : 0 ≤ j
  · have hj1 : 0 ≤ j + 1 := by omega
    simp only [orbitAt, hj, hj1, ↓reduceIte]
    rw [show (j + 1).toNat = j.toNat + 1 by omega, Function.iterate_succ_apply']
  · by_cases hj1 : j + 1 = 0
    · have hj_neg : j = -1 := by omega
      subst hj_neg
      simp only [orbitAt, show (-1 + 1 : ℤ) = 0 by omega, le_refl, ↓reduceIte,
        show ¬ (0 : ℤ) ≤ -1 by omega, Int.toNat_zero, Function.iterate_zero_apply]
      have h1 : (-(-1 : ℤ)).toNat = 1 := by decide
      rw [h1, Function.iterate_one, R08.scheduleMap_scheduleInvMap]
    · have hlt1 : ¬ 0 ≤ j + 1 := by omega
      simp only [orbitAt, hj, hlt1, ↓reduceIte]
      rw [show (-j).toNat = (-(j + 1)).toNat + 1 by omega, Function.iterate_succ_apply',
        R08.scheduleMap_scheduleInvMap]

lemma orbitAt_sub_one (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j : ℤ) :
    orbitAt A d w (j - 1) = scheduleInvMap A d (orbitAt A d w j) := by
  have h := orbitAt_add_one A d w (j - 1)
  rw [sub_add_cancel] at h
  rw [h, R08.scheduleInvMap_scheduleMap]

lemma orbitAt_add (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j k : ℤ) :
    orbitAt A d w (j + k) = orbitAt A d (orbitAt A d w j) k := by
  induction k using Int.induction_on with
  | zero => simp [orbitAt_zero]
  | succ m ih =>
    rw [show j + (m + 1 : ℤ) = (j + m) + 1 by ring, orbitAt_add_one, ih, orbitAt_add_one]
  | pred m ih =>
    rw [show j + (-m - 1 : ℤ) = (j + (-m)) - 1 by ring, orbitAt_sub_one, ih, orbitAt_sub_one]

/-- Derivative transport `T^w_{l, j}` from date `l` to date `j` along `orbitAt A d w`. -/
def cocycleStep (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (l j : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if l ≤ j then
    cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (orbitAt A d w l) (j - l).toNat
  else
    cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (orbitAt A d w l) (l - j).toNat

lemma cocycleStep_self (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j : ℤ) :
    cocycleStep A d w j j = 1 := by simp [cocycleStep, cocycleProdGen]

lemma cocycleStep_succ (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j : ℤ) :
    cocycleStep A d w j (j + 1) = scheduleDerivMat A d (orbitAt A d w j) := by
  have hle : j ≤ j + 1 := by omega
  simp only [cocycleStep, hle, ↓reduceIte, show (j + 1 - j).toNat = 1 by omega, cocycleProdGen,
    Function.iterate_zero_apply, Matrix.mul_one]

lemma cocycleStep_pred (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j : ℤ) :
    cocycleStep A d w j (j - 1) = scheduleInvDerivMat A d (orbitAt A d w j) := by
  have hlt : ¬ j ≤ j - 1 := by omega
  simp only [cocycleStep, hlt, ↓reduceIte, show (j - (j - 1)).toNat = 1 by omega, cocycleProdGen,
    Function.iterate_zero_apply, Matrix.mul_one]

private lemma mat2_mul_eq_one_comm {M N : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) (h : M * N = 1) :
    N * M = 1 := by
  have hN : N = Matrix.adjugate M := by
    calc N = 1 * N := (Matrix.one_mul _).symm
      _ = (Matrix.adjugate M * M) * N := by rw [Matrix.adjugate_mul, hM, one_smul]
      _ = Matrix.adjugate M := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  rw [hN, Matrix.adjugate_mul, hM, one_smul]

private lemma scheduleDerivMat_det_one (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    (scheduleDerivMat A d z).det = 1 := by
  unfold scheduleDerivMat; simp [Matrix.det_fin_two]

private lemma scheduleInvDerivMat_mul_fwd (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    scheduleInvDerivMat A d (scheduleMap A d z) * scheduleDerivMat A d z = 1 := by
  have h1 := cocycleProdGen_inv_mul_fwd A d z 1
  simpa only [cocycleProdGen, Function.iterate_zero_apply, Function.iterate_one, Matrix.mul_one] using h1

private lemma scheduleDerivMat_mul_inv (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    scheduleDerivMat A d (scheduleInvMap A d z) * scheduleInvDerivMat A d z = 1 := by
  have h1 := scheduleInvDerivMat_mul_fwd A d (scheduleInvMap A d z)
  rw [R08.scheduleMap_scheduleInvMap] at h1
  have hdet : (scheduleInvDerivMat A d z).det = 1 := by
    have h := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one, scheduleDerivMat_det_one, mul_one] at h
    exact h
  exact mat2_mul_eq_one_comm hdet h1

private lemma scheduleInvDerivMat_det_one (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    (scheduleInvDerivMat A d z).det = 1 := by
  have h := congrArg Matrix.det (scheduleDerivMat_mul_inv A d z)
  rw [Matrix.det_mul, Matrix.det_one, scheduleDerivMat_det_one, one_mul] at h
  exact h

lemma cocycleStep_det_one (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (l j : ℤ) :
    (cocycleStep A d w l j).det = 1 := by
  unfold cocycleStep
  split_ifs
  · have hdet : ∀ (z : Fin d.period × RadianTorus) (n : ℕ),
        (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).det = 1 := fun z n => by
      induction n with
      | zero => simp [cocycleProdGen]
      | succ n ih => simp only [cocycleProdGen, Matrix.det_mul, ih, mul_one, scheduleDerivMat_det_one]
    exact hdet _ _
  · have hdet : ∀ (z : Fin d.period × RadianTorus) (n : ℕ),
        (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n).det = 1 := fun z n => by
      induction n with
      | zero => simp [cocycleProdGen]
      | succ n ih => simp only [cocycleProdGen, Matrix.det_mul, ih, mul_one, scheduleInvDerivMat_det_one]
    exact hdet _ _

lemma cocycleStep_add_one_right (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (l j : ℤ) :
    cocycleStep A d w l (j + 1) = scheduleDerivMat A d (orbitAt A d w j) * cocycleStep A d w l j := by
  by_cases hlj : l ≤ j
  · have hlj1 : l ≤ j + 1 := by omega
    simp only [cocycleStep, hlj, hlj1, ↓reduceIte]
    rw [show (j + 1 - l).toNat = (j - l).toNat + 1 by omega, cocycleProdGen]
    have horb : (scheduleMap A d)^[(j - l).toNat] (orbitAt A d w l) = orbitAt A d w j := by
      rw [← orbitAt_nat, ← orbitAt_add]; congr 1; omega
    rw [horb]
  · by_cases hj1 : l = j + 1
    · subst hj1
      rw [cocycleStep_self, show cocycleStep A d w (j + 1) j = cocycleStep A d w (j + 1) ((j + 1) - 1) by
        congr 1; omega, cocycleStep_pred]
      have hback : scheduleInvMap A d (orbitAt A d w (j + 1)) = orbitAt A d w j := by
        rw [orbitAt_add_one, R08.scheduleInvMap_scheduleMap]
      rw [← hback, scheduleDerivMat_mul_inv]
    · have hlt1 : ¬ l ≤ j + 1 := by omega
      simp only [cocycleStep, hlj, hlt1, ↓reduceIte]
      set m := (l - (j + 1)).toNat
      have hm : (l - j).toNat = m + 1 := by omega
      rw [hm, cocycleProdGen]
      have horb : (scheduleInvMap A d)^[m] (orbitAt A d w l) = orbitAt A d w (j + 1) := by
        rw [← orbitAt_neg_nat, ← orbitAt_add]; congr 1; omega
      have hback : scheduleInvMap A d (orbitAt A d w (j + 1)) = orbitAt A d w j := by
        rw [orbitAt_add_one, R08.scheduleInvMap_scheduleMap]
      rw [horb, ← Matrix.mul_assoc, ← hback, scheduleDerivMat_mul_inv, Matrix.one_mul]

lemma cocycleStep_sub_one_right (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (l j : ℤ) :
    cocycleStep A d w l (j - 1) = scheduleInvDerivMat A d (orbitAt A d w j) * cocycleStep A d w l j := by
  have h := cocycleStep_add_one_right A d w l (j - 1)
  rw [sub_add_cancel] at h
  calc cocycleStep A d w l (j - 1)
      = 1 * cocycleStep A d w l (j - 1) := (Matrix.one_mul _).symm
    _ = (scheduleInvDerivMat A d (orbitAt A d w j) * scheduleDerivMat A d (orbitAt A d w (j - 1))) *
          cocycleStep A d w l (j - 1) := by
        rw [orbitAt_sub_one, show scheduleInvDerivMat A d (orbitAt A d w j) *
          scheduleDerivMat A d (scheduleInvMap A d (orbitAt A d w j)) = 1 from by
          have := scheduleInvDerivMat_mul_fwd A d (scheduleInvMap A d (orbitAt A d w j))
          rwa [R08.scheduleMap_scheduleInvMap] at this]
    _ = scheduleInvDerivMat A d (orbitAt A d w j) * cocycleStep A d w l j := by
        rw [Matrix.mul_assoc, ← h]

lemma cocycleStep_comp (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (l k j : ℤ) :
    cocycleStep A d w k j * cocycleStep A d w l k = cocycleStep A d w l j := by
  have hgen : ∀ m : ℤ, cocycleStep A d w k (k + m) * cocycleStep A d w l k =
      cocycleStep A d w l (k + m) := fun m => by
    induction m using Int.induction_on with
    | zero => simp [cocycleStep_self]
    | succ m ih =>
      rw [show k + (m + 1 : ℤ) = (k + m) + 1 by ring, cocycleStep_add_one_right,
        Matrix.mul_assoc, ih, ← cocycleStep_add_one_right]
    | pred m ih =>
      rw [show k + (-m - 1 : ℤ) = (k + (-m)) - 1 by ring, cocycleStep_sub_one_right,
        Matrix.mul_assoc, ih, ← cocycleStep_sub_one_right]
  simpa [add_sub_cancel] using hgen (j - k)

lemma cocycleStep_shift (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (s l j : ℤ) :
    cocycleStep A d (orbitAt A d w s) l j = cocycleStep A d w (s + l) (s + j) := by
  unfold cocycleStep
  have h1 : j - l = (s + j) - (s + l) := by ring
  have h2 : l - j = (s + l) - (s + j) := by ring
  rw [← orbitAt_add, h1, h2]
  split_ifs <;> first | rfl | omega

/-! ### 2. Sign-independent unit directions, projections `P^s, P^u` and Green kernel `G(j, l)` -/

/-- `projMatAlong u v` projects onto `span {v}` along `span {u}`:
`matApp (projMatAlong u v) w = (det2 u w / det2 u v) • v`, invariant under rescaling `u, v`. -/
def projMatAlong (u v : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (det2 u v)⁻¹ • !![-u.2 * v.1, u.1 * v.1; -u.2 * v.2, u.1 * v.2]

lemma matApp_projMatAlong (u v w : ℝ × ℝ) :
    matApp (projMatAlong u v) w = (det2 u w / det2 u v) • v := by
  ext <;> simp [projMatAlong, matApp, det2, div_eq_inv_mul] <;> ring

lemma projMatAlong_scale_invariant {u v : ℝ × ℝ} {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    projMatAlong (c₁ • u) (c₂ • v) = projMatAlong u v := by
  have hdet : det2 (c₁ • u) (c₂ • v) = (c₁ * c₂) * det2 u v := by unfold det2; simp; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projMatAlong, hdet] <;>
    field_simp [hc₁, hc₂]

lemma projMatAlong_add_swap {u v : ℝ × ℝ} (hdet : det2 u v ≠ 0) :
    projMatAlong u v + projMatAlong v u = 1 := by
  have hdet' : u.1 * v.2 - u.2 * v.1 ≠ 0 := hdet
  have hvec : ∀ w : ℝ × ℝ, matApp (projMatAlong u v + projMatAlong v u) w = w := fun w => by
    have hadd : matApp (projMatAlong u v + projMatAlong v u) w =
        matApp (projMatAlong u v) w + matApp (projMatAlong v u) w := by
      ext <;> simp [matApp] <;> ring
    rw [hadd, matApp_projMatAlong, matApp_projMatAlong]
    have hsw : det2 v u = -(det2 u v) := by unfold det2; ring
    rw [hsw, div_neg]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]; field_simp [hdet']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2]; field_simp [hdet']; ring
  have h0 := hvec (1, 0)
  have h1 := hvec (0, 1)
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j
  · simpa [matApp] using congrArg Prod.fst h0
  · simpa [matApp] using congrArg Prod.fst h1
  · simpa [matApp] using congrArg Prod.snd h0
  · simpa [matApp] using congrArg Prod.snd h1

lemma projMatAlong_self {u v : ℝ × ℝ} (hdet : det2 u v ≠ 0) :
    matApp (projMatAlong u v) v = v := by
  rw [matApp_projMatAlong, div_self hdet, one_smul]

lemma projMatAlong_ker (u v : ℝ × ℝ) :
    matApp (projMatAlong u v) u = 0 := by
  rw [matApp_projMatAlong, show det2 u u = 0 by unfold det2; ring, zero_div, zero_smul]

lemma cocycleStep_mul_projMatAlong {M : Matrix (Fin 2) (Fin 2) ℝ} (hMdet : M.det = 1)
    {u v : ℝ × ℝ} :
    M * projMatAlong u v = projMatAlong (matApp M u) (matApp M v) * M := by
  apply Matrix.ext; intro i j
  -- Verify on standard basis vectors `e₀ = (1, 0)` and `e₁ = (0, 1)` via `matApp`!
  have hvec : ∀ w : ℝ × ℝ, matApp (M * projMatAlong u v) w =
      matApp (projMatAlong (matApp M u) (matApp M v) * M) w := fun w => by
    rw [matApp_mul_eq', matApp_mul_eq', matApp_projMatAlong, matApp_projMatAlong, matApp_smul,
      det2_matApp_eq, det2_matApp_eq, hMdet, one_mul, one_mul]
  have h0 := hvec (1, 0)
  have h1 := hvec (0, 1)
  fin_cases i <;> fin_cases j
  · simpa [matApp] using congrArg Prod.fst h0
  · simpa [matApp] using congrArg Prod.fst h1
  · simpa [matApp] using congrArg Prod.snd h0
  · simpa [matApp] using congrArg Prod.snd h1

open Classical in
/-- Canonical unit unstable & stable direction representatives at any regular point. -/
def unitU (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  if h : z ∈ scheduleRegSet A d then
    let E := Classical.choose h
    (norm2 E)⁻¹ • E
  else (1, 0)

open Classical in
/-- Canonical unit stable direction representative at any regular point. -/
def unitS (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  if h : z ∈ scheduleRegSet A d then
    let Y := Classical.choose (Classical.choose_spec h)
    (norm2 Y)⁻¹ • Y
  else (0, 1)

lemma unitU_unitS_spec {A : ℝ} {d : SineSchedule} {z : Fin d.period × RadianTorus}
    (hz : z ∈ scheduleRegSet A d) :
    norm2 (unitU A d z) = 1 ∧ norm2 (unitS A d z) = 1 ∧
    det2 (unitU A d z) (unitS A d z) ≠ 0 ∧
    ∃ χ : ℝ, IsScheduleRegular A d z (unitU A d z) (unitS A d z) χ := by
  classical
  set E := Classical.choose hz
  set Y := Classical.choose (Classical.choose_spec hz)
  obtain ⟨χ, hreg⟩ := Classical.choose_spec (Classical.choose_spec hz)
  have hdet_ne : det2 E Y ≠ 0 := hreg.2.1
  have hE_ne : E ≠ 0 := fun h0 => hdet_ne (by rw [h0]; simp [det2])
  have hY_ne : Y ≠ 0 := fun h0 => hdet_ne (by rw [h0]; simp [det2])
  have hnE : 0 < norm2 E := lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm (mt (norm2_eq_zero_iff' _).mp hE_ne))
  have hnY : 0 < norm2 Y := lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm (mt (norm2_eq_zero_iff' _).mp hY_ne))
  have hU_eq : unitU A d z = (norm2 E)⁻¹ • E := by simp only [unitU, hz, ↓reduceDIte]; rfl
  have hS_eq : unitS A d z = (norm2 Y)⁻¹ • Y := by simp only [unitS, hz, ↓reduceDIte]; rfl
  have hU1 : norm2 (unitU A d z) = 1 := by
    rw [hU_eq, norm2_smul', abs_of_pos (inv_pos.mpr hnE), inv_mul_cancel₀ hnE.ne']
  have hS1 : norm2 (unitS A d z) = 1 := by
    rw [hS_eq, norm2_smul', abs_of_pos (inv_pos.mpr hnY), inv_mul_cancel₀ hnY.ne']
  have hdet_u : det2 (unitU A d z) (unitS A d z) ≠ 0 := by
    rw [hU_eq, hS_eq, show det2 ((norm2 E)⁻¹ • E) ((norm2 Y)⁻¹ • Y) =
      (norm2 E)⁻¹ * (norm2 Y)⁻¹ * det2 E Y by unfold det2; simp; ring]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hnE.ne') (inv_ne_zero hnY.ne')) hdet_ne
  refine ⟨hU1, hS1, hdet_u, χ, ?_⟩
  have hscale_lim : ∀ (f : ℕ → ℝ × ℝ) {c L : ℝ}, 0 < c → (∀ n, norm2 (f n) ≠ 0) →
      Tendsto (fun n : ℕ => Real.log (norm2 (f n)) / (n : ℝ)) atTop (𝓝 L) →
      Tendsto (fun n : ℕ => Real.log (norm2 (c • f n)) / (n : ℝ)) atTop (𝓝 L) := fun f c L hc hf_ne hlim => by
    have hrew : (fun n : ℕ => Real.log (norm2 (c • f n)) / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ => Real.log c / (n : ℝ) + Real.log (norm2 (f n)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
      rw [norm2_smul', abs_of_pos hc, Real.log_mul hc.ne' (hf_ne n), add_div]
    have hc0 : Tendsto (fun n : ℕ => Real.log c / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [zero_add] using (hc0.add hlim).congr' hrew.symm
  have hne_fwd : ∀ v : ℝ × ℝ, v ≠ 0 → ∀ n : ℕ,
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) v) ≠ 0 := fun v hv n h0 => by
    have hv0 := (norm2_eq_zero_iff' _).mp h0
    have hdet1 : (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).det = 1 := by
      have h := cocycleStep_det_one A d z 0 n
      simpa [cocycleStep, orbitAt_zero] using h
    have hinv := matApp_mul_eq' (Matrix.adjugate (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n))
      (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) v
    rw [Matrix.adjugate_mul, hdet1, one_smul, matApp_one, hv0] at hinv
    have h0' : matApp (Matrix.adjugate (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)) 0 = 0 := by
      simp [matApp]
    exact hv (hinv.trans h0')
  have hne_bwd : ∀ v : ℝ × ℝ, v ≠ 0 → ∀ n : ℕ,
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) v) ≠ 0 := fun v hv n h0 => by
    have hv0 := (norm2_eq_zero_iff' _).mp h0
    have hdet1 : (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n).det = 1 := by
      cases n with
      | zero => simp [cocycleProdGen]
      | succ n =>
        have h := cocycleStep_det_one A d z 0 (-((n + 1 : ℕ) : ℤ))
        have hlt : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
        simp only [cocycleStep, hlt, ↓reduceIte, sub_neg_eq_add, zero_add, Int.toNat_natCast, orbitAt_zero] at h
        exact h
    have hinv := matApp_mul_eq' (Matrix.adjugate (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n))
      (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) v
    rw [Matrix.adjugate_mul, hdet1, one_smul, matApp_one, hv0] at hinv
    have h0' : matApp (Matrix.adjugate (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n)) 0 = 0 := by
      simp [matApp]
    exact hv (hinv.trans h0')
  refine ⟨hreg.1, hdet_u, ?_, ?_, ?_, ?_⟩
  · simpa only [hU_eq, matApp_smul] using hscale_lim _ (inv_pos.mpr hnE) (hne_fwd E hE_ne) hreg.2.2.1
  · simpa only [hS_eq, matApp_smul] using hscale_lim _ (inv_pos.mpr hnY) (hne_fwd Y hY_ne) hreg.2.2.2.1
  · simpa only [hU_eq, matApp_smul] using hscale_lim _ (inv_pos.mpr hnE) (hne_bwd E hE_ne) hreg.2.2.2.2.1
  · simpa only [hS_eq, matApp_smul] using hscale_lim _ (inv_pos.mpr hnY) (hne_bwd Y hY_ne) hreg.2.2.2.2.2

/-- Sign-independent stable and unstable projections at any regular point `z`. -/
def projMatS (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : Matrix (Fin 2) (Fin 2) ℝ :=
  projMatAlong (unitU A d z) (unitS A d z)

def projMatU (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : Matrix (Fin 2) (Fin 2) ℝ :=
  projMatAlong (unitS A d z) (unitU A d z)

/-- Sign-independent hyperbolic Green kernel `G^w(j, l)` along a regular orbit `orbitAt A d w`. -/
def greenKernel (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j l : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if l ≤ j then
    cocycleStep A d w l j * projMatS A d (orbitAt A d w l)
  else
    -(cocycleStep A d w l j * projMatU A d (orbitAt A d w l))

lemma greenKernel_jump {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : ∀ j : ℤ, orbitAt A d w j ∈ scheduleRegSet A d) (j l : ℤ) :
    greenKernel A d w (j + 1) l - scheduleDerivMat A d (orbitAt A d w j) * greenKernel A d w j l =
      if l = j + 1 then 1 else 0 := by
  unfold greenKernel
  by_cases hlj : l ≤ j
  · have hlj1 : l ≤ j + 1 := by omega
    have hne : l ≠ j + 1 := by omega
    simp only [hlj, hlj1, hne, ↓reduceIte]
    rw [cocycleStep_add_one_right, Matrix.mul_assoc, sub_self]
  · by_cases heq : l = j + 1
    · rw [heq]
      have hle1 : j + 1 ≤ j + 1 := le_rfl
      have hlt : ¬ j + 1 ≤ j := by omega
      simp only [hle1, hlt, ↓reduceIte]
      rw [cocycleStep_self, Matrix.one_mul, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
        ← cocycleStep_add_one_right, cocycleStep_self, Matrix.one_mul]
      exact projMatAlong_add_swap (unitU_unitS_spec (hw (j + 1))).2.2.1
    · have hlt1 : ¬ l ≤ j + 1 := by omega
      simp only [hlj, hlt1, heq, ↓reduceIte]
      rw [cocycleStep_add_one_right, Matrix.mul_neg, Matrix.mul_assoc, sub_self]

/-! ### 3. Discrete Gronwall inequality & determinant variation-of-constants identity -/

lemma discrete_gronwall_prod {a c : ℕ → ℝ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (hrec : ∀ i, a i ≤ C₀ + ∑ r ∈ Finset.range i, c r * a r) :
    ∀ i : ℕ, a i ≤ C₀ * Real.exp (∑ r ∈ Finset.range i, c r) := by
  -- Stronger induction on the running upper bound `S i := C₀ + ∑ r < i, c r * a r`
  have hS : ∀ i : ℕ, C₀ + ∑ r ∈ Finset.range i, c r * a r ≤
      C₀ * Real.exp (∑ r ∈ Finset.range i, c r) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
      have h1 : C₀ + (∑ r ∈ Finset.range i, c r * a r + c i * a i) ≤
          (1 + c i) * (C₀ + ∑ r ∈ Finset.range i, c r * a r) := by
        have hstep := hrec i
        have hci := hc i
        nlinarith only [hstep, hci]
      have hexp : 1 + c i ≤ Real.exp (c i) := by linarith [Real.add_one_le_exp (c i)]
      have hS_nn : 0 ≤ C₀ + ∑ r ∈ Finset.range i, c r * a r :=
        add_nonneg hC₀ (Finset.sum_nonneg fun r _ => mul_nonneg (hc r) (ha r))
      calc C₀ + (∑ r ∈ Finset.range i, c r * a r + c i * a i)
          ≤ (1 + c i) * (C₀ + ∑ r ∈ Finset.range i, c r * a r) := h1
        _ ≤ Real.exp (c i) * (C₀ * Real.exp (∑ r ∈ Finset.range i, c r)) :=
            mul_le_mul hexp ih hS_nn (Real.exp_nonneg _)
        _ = C₀ * (Real.exp (∑ r ∈ Finset.range i, c r) * Real.exp (c i)) := by ring
  exact fun i => (hrec i).trans (hS i)

/-- **Determinant variation-of-constants (`R09` L137)**:
For two `SL(2, ℝ)` matrix sequences `M^w_r, M^z_r` (`det = 1`) and orbits `u_{r+1} = M^w_r u_r`,
`v_{r+1} = M^z_r v_r`, we have `det2 (u_i) (v_i) = det2 (u_0) (v_0) + ∑_{r < i} det2 ((M^w_r - M^z_r) u_r) (v_{r+1})`. -/
lemma variation_of_constants_det2 {Mw Mz : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {u v : ℕ → ℝ × ℝ}
    (hMz_det : ∀ r, (Mz r).det = 1)
    (hu : ∀ r, u (r + 1) = matApp (Mw r) (u r))
    (hv : ∀ r, v (r + 1) = matApp (Mz r) (v r)) (i : ℕ) :
    det2 (u i) (v i) = det2 (u 0) (v 0) +
      ∑ r ∈ Finset.range i, det2 (matApp (Mw r - Mz r) (u r)) (v (r + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have hsplit : u (i + 1) = matApp (Mz i) (u i) + matApp (Mw i - Mz i) (u i) := by
      rw [hu i]; ext <;> simp [matApp] <;> ring
    have hdet_add : ∀ a b c : ℝ × ℝ, det2 (a + b) c = det2 a c + det2 b c := fun a b c => by
      unfold det2; simp; ring
    rw [hsplit, hdet_add, hv i, det2_matApp_eq, hMz_det i, one_mul]

/-! ### 4. Uniform derivative convergence `deriv (D.Γ i) t → D.Y_seq i` along short stable arcs -/

private lemma scheduleLiftDerivIter_eq_sineDerivProd (A : ℝ) (d : SineSchedule)
    (i₀ : ℕ) (x : ℝ × ℝ) (k : ℕ) :
    scheduleLiftDerivIter A d i₀ k x =
      sineDerivProd (fun n : ℤ => A * d.entry (i₀ + n).natAbs) x k := by
  have horb : ∀ j : ℕ, scheduleLiftIter A d i₀ j x =
      sineOrbit (fun n : ℤ => A * d.entry (i₀ + n).natAbs) x j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [scheduleLiftIter, sineOrbit, ih]
      unfold scheduleLift sineStepR; dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scheduleLiftDerivIter, sineDerivProd, ih, horb k]
    unfold scheduleLiftDeriv sineDerivMat; dsimp only

lemma projGamma_deriv_decay_at {A : ℝ} (hA : 0 < A) {d : SineSchedule} {m : ℕ}
    {δ₀ B_m : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1) (hBm_nn : 0 ≤ B_m)
    (h4Bδ : 4 * (B_m + 1) * δ₀ ≤ 1)
    {z : Fin d.period × RadianTorus} (hz : z ∈ projPiece A d m)
    (hb : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| ≤ B_m)
    (hΓ_bor : ∀ u ∈ Icc (-δ₀) δ₀,
      ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
          (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1),
        borelProjGamma A d m z u =
          C.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u)) :
    ∃ (C_v : ℝ) (χ_z : ℝ), 0 < C_v ∧ 0 < χ_z ∧
      ∀ u ∈ Icc (-δ₀) δ₀,
        ∃ v₀ : ℝ × ℝ, v₀ ≠ 0 ∧
          ∀ k : ℕ,
            norm2 (matApp (cocycleStep A d (z.1, radianLiftProj (borelProjGamma A d m z u)) 0 k) v₀ -
              matApp (cocycleStep A d z 0 k) (normY (decodeIdx m) A d z)) ≤
              C_v * Real.exp (-(194 / 100 : ℝ) * χ_z * (k : ℝ)) := by
  let idx : Bool := decodeIdx m
  have hidx : decodeIdx m = idx := rfl
  obtain ⟨k_bin, i_sh, idx_n, a_box, b_box, hdec⟩ :
      ∃ k_bin i_sh idx_n a_box b_box, decodePiece m = (k_bin, i_sh, idx_n, a_box, b_box) :=
    ⟨_, _, _, _, _, rfl⟩
  obtain ⟨a, q_χ, m_f, m_Q, hcode⟩ :
      ∃ a q_χ m_f m_Q, (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm k_bin = (a, q_χ, m_f, m_Q) :=
    ⟨_, _, _, _, rfl⟩
  obtain ⟨_, _, _, _, hbr, _, hreg_l, _⟩ := unpack_projPiece_code hA hidx hdec hcode hz
  let D := mkRegularOrbitData hA one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
    rfl hreg_l hbr
  let C_curv : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE idx A d z) (normY idx A d z) 1 :=
    mkCanonicalCurve hA (d₀ := 1) one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
      rfl hreg_l hbr
  set N := D.radAnchor ⌈(4 : ℝ)⌉₊
  have hcont_k : ∀ k : ℕ, Continuous (fun t : ℝ => norm2 (deriv (D.Γ k) t - D.Y_seq k)) := fun k => by
    have hΓk : Continuous (fun t : ℝ => deriv (D.Γ k) t) :=
      continuousOn_univ.mp (D.analytic_Γ k).deriv.continuousOn
    exact continuous_norm2.comp (hΓk.sub continuous_const)
  have hfin_bd : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ t ∈ Icc (-3 : ℝ) 3, norm2 (deriv (D.Γ k) t - D.Y_seq k) ≤ M_k := fun k => by
    obtain ⟨M_k, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_k k).continuousOn
    refine ⟨max 0 M_k, le_max_left _ _, fun t ht => ?_⟩
    have h1 := hMk t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm2_nonneg' _)] at h1
    exact h1.trans (le_max_right _ _)
  choose M_of hM_nn hM_bd using hfin_bd
  set C_v : ℝ := 2 * D.opConst + 1 + ∑ k ∈ Finset.range N, M_of k * Real.exp ((194 / 100 : ℝ) * D.χ * (k : ℝ))
  have hCv_ge : 2 * D.opConst + 1 ≤ C_v := by
    have : 0 ≤ ∑ k ∈ Finset.range N, M_of k * Real.exp ((194 / 100 : ℝ) * D.χ * (k : ℝ)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hM_nn k) (Real.exp_nonneg _)
    dsimp only [C_v]; linarith
  have hCv_pos : 0 < C_v := by
    have h1 : 0 ≤ D.opConst := D.opConst_nonneg
    linarith only [hCv_ge, h1]
  refine ⟨C_v, D.χ, hCv_pos, D.χ_pos, ?_⟩
  intro u hu
  set t := projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u
  have hC_eq : borelProjGamma A d m z u = D.Γ 0 t := hΓ_bor u hu C_curv
  have ht_abs : |t| ≤ 2 := by
    have hu_abs : |u| ≤ δ₀ := abs_le.mpr hu
    have hbu : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| * |u| ≤ 1 / 2 := by
      have h1 : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| * |u| ≤ B_m * δ₀ :=
        mul_le_mul hb hu_abs (abs_nonneg _) hBm_nn
      have h2 : B_m * δ₀ ≤ (B_m + 1) * δ₀ := mul_le_mul_of_nonneg_right (by linarith) hδ₀_pos.le
      linarith only [h1, h2, h4Bδ]
    have hden : 1 / 2 ≤ 1 - borelProjB (decodeIdx m) A d (decodePiece m).1 z * u := by
      have habs : |borelProjB (decodeIdx m) A d (decodePiece m).1 z * u| ≤ 1 / 2 := by
        rw [abs_mul]; exact hbu
      linarith only [(abs_le.mp habs).2]
    dsimp only [t, projParamR]
    rw [abs_div, abs_of_pos (by linarith only [hden] : 0 < 1 - borelProjB (decodeIdx m) A d (decodePiece m).1 z * u)]
    rw [div_le_iff₀ (by linarith only [hden])]
    linarith only [hu_abs, hδ₀_le1, hden]
  refine ⟨deriv (D.Γ 0) t, D.deriv_Γ_ne_zero t, fun k => ?_⟩
  -- Transport `deriv (D.Γ 0) t` via `cocycleStep` equals `deriv (D.Γ k) t`
  have htr_vel : matApp (cocycleStep A d (z.1, radianLiftProj (borelProjGamma A d m z u)) 0 k) (deriv (D.Γ 0) t) =
      deriv (D.Γ k) t := by
    rw [hC_eq]
    have htr_pos : ∀ j : ℕ, scheduleLiftIter A d z.1.val j (D.Γ 0 t) = D.Γ j t := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => simp only [scheduleLiftIter, ih]; exact (C_curv.transport j t).symm
    have hc_eq : cocycleStep A d (z.1, radianLiftProj (D.Γ 0 t)) 0 k =
        scheduleLiftDerivIter A d z.1.val k (D.Γ 0 t) := by
      simp only [cocycleStep, Int.natCast_nonneg, ↓reduceIte, sub_zero, Int.toNat_natCast, orbitAt_zero]
      exact (scheduleLiftDerivIter_eq_cocycleProdGen A d z.1 k (D.Γ 0 t)).symm
    rw [hc_eq]
    have hfd := scheduleLiftIter_hasFDerivAt A d z.1.val k (D.Γ 0 t)
    have hΓ0_hd : HasDerivAt (D.Γ 0) (deriv (D.Γ 0) t) t :=
      (D.analytic_Γ 0 t (mem_univ t)).differentiableAt.hasDerivAt
    have hcomp := hfd.comp_hasDerivAt t hΓ0_hd
    have hfun_eq : (fun s => scheduleLiftIter A d z.1.val k (D.Γ 0 s)) = D.Γ k := funext fun s => by
      clear htr_pos hc_eq hfd hΓ0_hd hcomp
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [scheduleLiftIter, ih]
        push_cast
        exact (C_curv.transport k s).symm
    change HasDerivAt (fun s => scheduleLiftIter A d z.1.val k (D.Γ 0 s))
      (matApp (scheduleLiftDerivIter A d z.1.val k (D.Γ 0 t)) (deriv (D.Γ 0) t)) t at hcomp
    rw [hfun_eq] at hcomp
    exact hcomp.deriv.symm
  have hY_eq : matApp (cocycleStep A d z 0 k) (normY (decodeIdx m) A d z) = D.Y_seq k := by
    have hc_eq : cocycleStep A d z 0 k =
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z k := by
      simp [cocycleStep, orbitAt_zero]
    rw [hc_eq]
    have h1 := scheduleLiftDerivIter_eq_cocycleProdGen A d z.1 k (torusCanonLift z.2)
    rw [radianLiftProj_torusCanonLift] at h1
    rw [← h1]
    exact congrArg (fun M => matApp M (normY idx A d z))
      (scheduleLiftDerivIter_eq_sineDerivProd A d z.1.val (torusCanonLift z.2) k)
  rw [htr_vel, hY_eq]
  by_cases hk : k < N
  · have ht_icc : t ∈ Icc (-3 : ℝ) 3 := by
      have := abs_le.mp ht_abs; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
    have hterm_le : M_of k * Real.exp ((194 / 100 : ℝ) * D.χ * (k : ℝ)) ≤ C_v := by
      have hs := Finset.single_le_sum (f := fun j => M_of j * Real.exp ((194 / 100 : ℝ) * D.χ * (j : ℝ)))
        (fun j _ => mul_nonneg (hM_nn j) (Real.exp_nonneg _)) (Finset.mem_range.mpr hk)
      have h1 : 0 ≤ D.opConst := D.opConst_nonneg
      dsimp only [C_v]; linarith
    have hexp0 : (194 / 100 : ℝ) * D.χ * (k : ℝ) + -(194 / 100 : ℝ) * D.χ * (k : ℝ) = 0 := by ring
    calc norm2 (deriv (D.Γ k) t - D.Y_seq k)
        ≤ M_of k := hM_bd k t ht_icc
      _ = (M_of k * Real.exp ((194 / 100 : ℝ) * D.χ * (k : ℝ))) * Real.exp (-(194 / 100 : ℝ) * D.χ * (k : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
      _ ≤ C_v * Real.exp (-(194 / 100 : ℝ) * D.χ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hterm_le (Real.exp_nonneg _)
  · have hkN : N ≤ k := not_lt.mp hk
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) ((4 : ℝ) - 1) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [ht_abs]
    have hcauchy := D.norm_deriv_Γ_C_sub_Y_le (R := 4) (by norm_num) hkN ht_ball
    have hto : toC2 (deriv (D.Γ k) t - D.Y_seq k) = deriv (D.Γ_C (k : ℤ)) (t : ℂ) - toC2 (D.Y_seq k) := by
      rw [toC2_sub, D.toC2_deriv_Γ (k : ℤ) t]
    calc norm2 (deriv (D.Γ k) t - D.Y_seq k)
        ≤ 2 * ‖toC2 (deriv (D.Γ k) t - D.Y_seq k)‖ := eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * (D.opConst * Real.exp (-(194 / 100 : ℝ) * D.χ * (k : ℝ))) := by
          rw [hto]; exact mul_le_mul_of_nonneg_left hcauchy zero_le_two
      _ = (2 * D.opConst) * Real.exp (-(194 / 100 : ℝ) * D.χ * (k : ℝ)) := by ring
      _ ≤ C_v * Real.exp (-(194 / 100 : ℝ) * D.χ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hCv_ge]) (Real.exp_nonneg _)

end SmallParameterStandardMap.Rigidity.R09
