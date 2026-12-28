module

public import SmallParameterStandardMap.Rigidity.R10.Step1b1_WeightedShadowing

@[expose] public section

/-!
# Track 5 (`R10`, Stage 1b2a, `≤ 600` lines): Closing Operator, Orbit Identity & Weighted Difference

Defines the nonlinear hyperbolic closing operator `closingOp` on `Fin (n + 1) → ℝ × ℝ` and proves:
1. `closingLinear_sCoord_zero` & `closingLinear_uCoord_end`: exact prescribed boundary inputs
   `sCoord v_0 = s_in` and `uCoord (v_n + Δ) = u_out`.
2. `closingOp_fixedPoint_orbit`: any fixed point of `closingOp` solves the exact nonlinear lifted
   orbit equation `scheduleLiftIter A d i₀ j (z_lift + v_0) = z_j + v_j`.
3. `closingNonlinB_lip` & `closingOp_wNorm_diff_le`: uniform weighted Lipschitz difference estimate
   for `closingOp` jointly in `(s_in, u_out)` and `v` on the weighted `R₀`-ball.
-/
set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open Filter Set MeasureTheory Topology
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

/-! ### 1. Exact Green closing operator with prescribed `(s_in, u_out)` -/

/-- Auxiliary coefficient `c_n(b, s_in, u_out)` solving `uCoord (v_n + Δ) = u_out`. -/
def closingCoeffC (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ E_n Δ : ℝ × ℝ) (n : ℕ)
    (b : ℕ → ℝ × ℝ) (s_in u_out : ℝ) : ℝ :=
  (u_out - uCoord E₀ Y₀ Δ -
      uCoord E₀ Y₀ (greenSumS A d i₀ z_lift E₀ Y₀ b n) -
      s_in * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀ z_lift 0 n) Y₀)) /
    uCoord E₀ Y₀ E_n

/-- Linear Green map `v_j` on `Fin (n + 1)` with prescribed `(s_in, u_out)` and forcing `b`. -/
def closingLinear (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ E_n Δ : ℝ × ℝ) (n : ℕ)
    (b : ℕ → ℝ × ℝ) (s_in u_out : ℝ) (j : Fin (n + 1)) : ℝ × ℝ :=
  let c_n := closingCoeffC A d i₀ z_lift E₀ Y₀ E_n Δ n b s_in u_out
  greenSumS A d i₀ z_lift E₀ Y₀ b j.val - greenSumU A d i₀ z_lift E₀ Y₀ n b j.val +
    s_in • matApp (liftCocycleStep A d i₀ z_lift 0 j.val) Y₀ +
    c_n • matApp (liftCocycleStep A d i₀ z_lift n j.val) E_n

/-- Nonlinear forcing `b(v)` padded by `0` outside `1 ≤ l ≤ n`. -/
def closingNonlinB (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift : ℝ × ℝ) (n : ℕ)
    (v : Fin (n + 1) → ℝ × ℝ) (l : ℕ) : ℝ × ℝ :=
  if h : 1 ≤ l ∧ l ≤ n then
    nonlinRem A d i₀ z_lift (l - 1) (v ⟨l - 1, by omega⟩)
  else 0

/-- Full nonlinear closing operator `T(v) = closingLinear (closingNonlinB v) s_in u_out`. -/
def closingOp (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ E_n Δ : ℝ × ℝ) (n : ℕ)
    (s_in u_out : ℝ) (v : Fin (n + 1) → ℝ × ℝ) : Fin (n + 1) → ℝ × ℝ :=
  closingLinear A d i₀ z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀ z_lift n v) s_in u_out

lemma closingNonlinB_zero (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift : ℝ × ℝ) (n : ℕ) (l : ℕ) :
    closingNonlinB A d i₀ z_lift n 0 l = 0 := by
  unfold closingNonlinB
  split_ifs with h
  · exact nonlinRem_zero A d i₀ z_lift (l - 1)
  · rfl

lemma greenSumS_zero (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ) (j : ℕ) :
    greenSumS A d i₀ z_lift E₀ Y₀ (fun _ => 0) j = 0 := by
  unfold greenSumS
  refine Finset.sum_eq_zero fun l _ => ?_
  have hp : projS A d i₀ z_lift E₀ Y₀ l 0 = 0 := by unfold projS det2; simp
  rw [hp]; ext <;> simp [matApp]

lemma greenSumU_zero (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ) (n j : ℕ) :
    greenSumU A d i₀ z_lift E₀ Y₀ n (fun _ => 0) j = 0 := by
  unfold greenSumU
  refine Finset.sum_eq_zero fun l _ => ?_
  have hp : projU A d i₀ z_lift E₀ Y₀ l 0 = 0 := by unfold projU det2; simp
  rw [hp]; ext <;> simp [matApp]

lemma greenSumS_sub (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ)
    (b₁ b₂ : ℕ → ℝ × ℝ) (j : ℕ) :
    greenSumS A d i₀ z_lift E₀ Y₀ b₁ j - greenSumS A d i₀ z_lift E₀ Y₀ b₂ j =
      greenSumS A d i₀ z_lift E₀ Y₀ (fun l => b₁ l - b₂ l) j := by
  unfold greenSumS
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hp : projS A d i₀ z_lift E₀ Y₀ l (b₁ l) - projS A d i₀ z_lift E₀ Y₀ l (b₂ l) =
      projS A d i₀ z_lift E₀ Y₀ l (b₁ l - b₂ l) := by
    unfold projS det2; ext <;> simp <;> ring
  rw [← hp]
  ext <;> simp [matApp] <;> ring

lemma greenSumU_sub (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ)
    (n : ℕ) (b₁ b₂ : ℕ → ℝ × ℝ) (j : ℕ) :
    greenSumU A d i₀ z_lift E₀ Y₀ n b₁ j - greenSumU A d i₀ z_lift E₀ Y₀ n b₂ j =
      greenSumU A d i₀ z_lift E₀ Y₀ n (fun l => b₁ l - b₂ l) j := by
  unfold greenSumU
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hp : projU A d i₀ z_lift E₀ Y₀ l (b₁ l) - projU A d i₀ z_lift E₀ Y₀ l (b₂ l) =
      projU A d i₀ z_lift E₀ Y₀ l (b₁ l - b₂ l) := by
    unfold projU det2; ext <;> simp <;> ring
  rw [← hp]
  ext <;> simp [matApp] <;> ring

/-! ### 2. Exact orbit & boundary identities for fixed points of `closingOp` -/

lemma closingLinear_sCoord_zero {A : ℝ} {d : SineSchedule} {χ₀ C : ℝ}
    (hχ : 0 < χ₀) (hC : 1 ≤ C)
    {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n Δ : ℝ × ℝ} {n : ℕ}
    (h0 : ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C)
    (hn : ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈
      PesinTuple A d χ₀ (χ₀ / 40) C)
    (b : ℕ → ℝ × ℝ) (s_in u_out : ℝ) :
    sCoord E₀ Y₀ (closingLinear A d i₀.val z_lift E₀ Y₀ E_n Δ n b s_in u_out ⟨0, Nat.zero_lt_succ n⟩) =
      s_in := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hdet0 : det2 E₀ Y₀ ≠ 0 := by
    intro h0'; have := h0.2.2.1; rw [h0', abs_zero] at this; linarith [inv_pos.mpr hC_pos]
  unfold closingLinear
  have hS0 : greenSumS A d i₀.val z_lift E₀ Y₀ b 0 = 0 := by unfold greenSumS; simp
  have hT00 : matApp (liftCocycleStep A d i₀.val z_lift 0 0) Y₀ = Y₀ := by
    rw [liftCocycleStep_self]; ext <;> simp [matApp]
  have hU0 : sCoord E₀ Y₀ (greenSumU A d i₀.val z_lift E₀ Y₀ n b 0) = 0 := by
    unfold greenSumU
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ × ℝ),
        sCoord E₀ Y₀ (∑ l ∈ s, f l) = ∑ l ∈ s, sCoord E₀ Y₀ (f l) := fun s f => by
      classical
      induction s using Finset.induction_on with
      | empty => unfold sCoord det2; simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sCoord_add, ih]
    rw [hsum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [liftCocycleStep_projU, scheduleLiftDerivIter, show matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) E₀ = E₀ by
      ext <;> simp [matApp], sCoord_smul, sCoord_E₀, mul_zero]
  have hEn0 : sCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) = 0 := by
    obtain ⟨hparE, _⟩ := pesin_endpoint_parallel (by linarith : 0 < χ₀ / 40) (by linarith) hC_pos h0 hn
    have hdet_eq : det2 E₀ (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) = 0 := by
      have h1 : det2 (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) E₀) E_n =
          det2 E₀ (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) := by
        have hM : matApp (liftCocycleStep A d i₀.val z_lift n 0)
            (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) E₀) = E₀ := by
          rw [← matApp_mul_eq', ← liftCocycleStep_zero A d i₀.val z_lift n,
            liftCocycleStep_comp, liftCocycleStep_self]; ext <;> simp [matApp]
        have hdetL : (liftCocycleStep A d i₀.val z_lift n 0).det = 1 := by
          unfold liftCocycleStep
          rw [Matrix.det_mul, scheduleLiftDerivIter_det_one', Matrix.det_nonsing_inv,
            scheduleLiftDerivIter_det_one', Ring.inverse_one, mul_one]
        calc det2 (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) E₀) E_n
            = 1 * det2 (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) E₀) E_n := (one_mul _).symm
          _ = (liftCocycleStep A d i₀.val z_lift n 0).det *
                det2 (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) E₀) E_n := by rw [hdetL]
          _ = det2 (matApp (liftCocycleStep A d i₀.val z_lift n 0)
                (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) E₀))
                (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) := (det2_matApp_eq _ _ _).symm
          _ = det2 E₀ (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) := by rw [hM]
      rw [← h1, hparE]
    unfold sCoord; rw [hdet_eq, zero_div]
  rw [hS0, zero_sub, hT00, sCoord_add, sCoord_add,
    show sCoord E₀ Y₀ (-greenSumU A d i₀.val z_lift E₀ Y₀ n b 0) =
      -sCoord E₀ Y₀ (greenSumU A d i₀.val z_lift E₀ Y₀ n b 0) by
      unfold sCoord det2; simp; ring,
    hU0, neg_zero, zero_add, sCoord_smul, sCoord_Y₀ hdet0, mul_one,
    sCoord_smul, hEn0, mul_zero, add_zero]

lemma closingLinear_uCoord_end {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z_lift E₀ Y₀ E_n Δ : ℝ × ℝ} {n : ℕ}
    (huEn : uCoord E₀ Y₀ E_n ≠ 0) (b : ℕ → ℝ × ℝ) (s_in u_out : ℝ) :
    uCoord E₀ Y₀ (closingLinear A d i₀ z_lift E₀ Y₀ E_n Δ n b s_in u_out ⟨n, Nat.lt_succ_self n⟩ + Δ) =
      u_out := by
  unfold closingLinear closingCoeffC
  have hUn : greenSumU A d i₀ z_lift E₀ Y₀ n b n = 0 := by
    unfold greenSumU
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hTnn : matApp (liftCocycleStep A d i₀ z_lift n n) E_n = E_n := by
    rw [liftCocycleStep_self]; ext <;> simp [matApp]
  rw [hUn, sub_zero, hTnn, uCoord_add, uCoord_add, uCoord_add, uCoord_smul, uCoord_smul,
    div_mul_cancel₀ _ huEn]
  ring

/-- Any fixed point `v = closingOp ... v` defines an exact lifted orbit `z_j + v_j = F_lift^j(z_0 + v_0)`. -/
lemma closingOp_fixedPoint_orbit {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z_lift E₀ Y₀ E_n Δ : ℝ × ℝ} {n : ℕ}
    (hdet : det2 E₀ Y₀ ≠ 0) {s_in u_out : ℝ} {v : Fin (n + 1) → ℝ × ℝ}
    (hfix : closingOp A d i₀ z_lift E₀ Y₀ E_n Δ n s_in u_out v = v) :
    ∀ j : Fin (n + 1),
      scheduleLiftIter A d i₀ j.val (z_lift + v ⟨0, Nat.zero_lt_succ n⟩) =
        scheduleLiftIter A d i₀ j.val z_lift + v j := by
  intro ⟨j, hj⟩
  induction j with
  | zero => simp [scheduleLiftIter]
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_lt_succ hj
    have hprev := ih (Nat.lt_trans (Nat.lt_succ_self j) hj)
    rw [scheduleLiftIter, hprev]
    have hrec := green_recurrence (A := A) (d := d) (i₀ := i₀) (z_lift := z_lift)
      (E₀ := E₀) (Y₀ := Y₀) (E_n := E_n) hdet (closingNonlinB A d i₀ z_lift n v)
      s_in (closingCoeffC A d i₀ z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀ z_lift n v) s_in u_out) hj_lt
    have hvj : v ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ =
        closingLinear A d i₀ z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀ z_lift n v) s_in u_out
          ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ := (congrFun hfix _).symm
    have hvj1 : v ⟨j + 1, hj⟩ =
        closingLinear A d i₀ z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀ z_lift n v) s_in u_out
          ⟨j + 1, hj⟩ := (congrFun hfix _).symm
    have hstep : v ⟨j + 1, hj⟩ -
        matApp (scheduleLiftDeriv A d (i₀ + j) (scheduleLiftIter A d i₀ j z_lift))
          (v ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩) =
        nonlinRem A d i₀ z_lift j (v ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩) := by
      conv_lhs => rw [hvj1, hvj]
      simpa only [closingLinear, closingNonlinB, show 1 ≤ j + 1 ∧ j + 1 ≤ n by omega,
        and_self, dite_true, Nat.add_sub_cancel] using hrec
    unfold nonlinRem at hstep
    rw [scheduleLiftIter]
    ext
    · have h1 := congrArg Prod.fst hstep; simp only [Prod.fst_sub, Prod.fst_add] at h1 ⊢; linarith
    · have h2 := congrArg Prod.snd hstep; simp only [Prod.snd_sub, Prod.snd_add] at h2 ⊢; linarith

/-! ### 3. Weighted nonlinear Lipschitz estimate & joint operator difference bound -/

lemma closingNonlinB_lip {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z_lift : ℝ × ℝ} {n : ℕ}
    {α R₀ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀)
    {u v : Fin (n + 1) → ℝ × ℝ} (hu : wNorm n α u ≤ R₀) (hv : wNorm n α v ≤ R₀)
    {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    norm2 (closingNonlinB A d i₀ z_lift n u l - closingNonlinB A d i₀ z_lift n v l) ≤
      (Real.exp (2 * α) * (sinKickBound A d + 1) * R₀ * wNorm n α (u - v)) *
        Real.exp (-(2 * α) * (edgeDist n l : ℝ)) := by
  unfold closingNonlinB
  simp only [hl1, hln, and_self, dite_true]
  let k : Fin (n + 1) := ⟨l - 1, by omega⟩
  have hlip := norm2_nonlinRem_sub_le A d i₀ z_lift (l - 1) (u k) (v k)
  have huk : norm2 (u k) ≤ R₀ * Real.exp (-α * (edgeDist n k.val : ℝ)) :=
    (norm2_le_wNorm_mul_exp n α u k).trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  have hvk : norm2 (v k) ≤ R₀ * Real.exp (-α * (edgeDist n k.val : ℝ)) :=
    (norm2_le_wNorm_mul_exp n α v k).trans (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le)
  have hmax : max (norm2 (u k)) (norm2 (v k)) ≤ R₀ * Real.exp (-α * (edgeDist n k.val : ℝ)) :=
    max_le huk hvk
  have hdiff : norm2 (u k - v k) ≤ wNorm n α (u - v) * Real.exp (-α * (edgeDist n k.val : ℝ)) :=
    norm2_le_wNorm_mul_exp n α (u - v) k
  have hD : (edgeDist n l : ℝ) ≤ (edgeDist n k.val : ℝ) + 1 := by
    have hnat : edgeDist n l ≤ edgeDist n (l - 1) + 1 := by
      have := edgeDist_succ_le n (l - 1); rwa [Nat.sub_add_cancel hl1] at this
    exact_mod_cast hnat
  have hexp_prod : Real.exp (-α * (edgeDist n k.val : ℝ)) * Real.exp (-α * (edgeDist n k.val : ℝ)) ≤
      Real.exp (2 * α) * Real.exp (-(2 * α) * (edgeDist n l : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsk_le : sinKickBound A d ≤ sinKickBound A d + 1 := by linarith
  have hsk_nn : 0 ≤ sinKickBound A d :=
    mul_nonneg (abs_nonneg A) (le_trans zero_le_one (le_max_left _ _))
  calc norm2 (nonlinRem A d i₀ z_lift (l - 1) (u k) - nonlinRem A d i₀ z_lift (l - 1) (v k))
      ≤ sinKickBound A d * max (norm2 (u k)) (norm2 (v k)) * norm2 (u k - v k) := hlip
    _ ≤ (sinKickBound A d + 1) * (R₀ * Real.exp (-α * (edgeDist n k.val : ℝ))) *
          (wNorm n α (u - v) * Real.exp (-α * (edgeDist n k.val : ℝ))) := by
        refine mul_le_mul (mul_le_mul hsk_le hmax (le_trans (norm2_nonneg' _) (le_max_left _ _)) (by linarith))
          hdiff (norm2_nonneg' _) (mul_nonneg (by linarith) (mul_nonneg hR₀.le (Real.exp_pos _).le))
    _ = (sinKickBound A d + 1) * R₀ * wNorm n α (u - v) *
          (Real.exp (-α * (edgeDist n k.val : ℝ)) * Real.exp (-α * (edgeDist n k.val : ℝ))) := by ring
    _ ≤ (sinKickBound A d + 1) * R₀ * wNorm n α (u - v) *
          (Real.exp (2 * α) * Real.exp (-(2 * α) * (edgeDist n l : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_prod (mul_nonneg (mul_nonneg (by linarith) hR₀.le) (wNorm_nonneg _ _ _))
    _ = (Real.exp (2 * α) * (sinKickBound A d + 1) * R₀ * wNorm n α (u - v)) *
          Real.exp (-(2 * α) * (edgeDist n l : ℝ)) := by ring

lemma closingHom_weighted_bounds {A : ℝ} {d : SineSchedule} {χ₀ C : ℝ}
    (hχ : 0 < χ₀) (hC : 1 ≤ C)
    {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n : ℝ × ℝ} {n : ℕ}
    (h0 : ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C)
    (hn : ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈
      PesinTuple A d χ₀ (χ₀ / 40) C) (j : Fin (n + 1)) :
    let a := χ₀ - χ₀ / 80
    let α := a / 3
    Real.exp (α * (edgeDist n j.val : ℝ)) *
      norm2 (matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀) ≤ C ∧
    Real.exp (α * (edgeDist n j.val : ℝ)) *
      norm2 (matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n) ≤ C := by
  intro a α
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  constructor
  · have hYj := (h0.2.2.2.2.1 j.val).2
    rw [← scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ j.val z_lift,
      ← liftCocycleStep_zero A d i₀.val z_lift j.val] at hYj
    have hDj : (edgeDist n j.val : ℝ) ≤ (j.val : ℝ) := by
      exact_mod_cast (show edgeDist n j.val ≤ j.val from min_le_left _ _)
    have hexp : Real.exp (α * (edgeDist n j.val : ℝ)) * Real.exp (-a * (j.val : ℝ)) ≤ 1 := by
      rw [← Real.exp_add]; refine Real.exp_le_one_iff.mpr ?_
      have h1 : α * (edgeDist n j.val : ℝ) ≤ α * (j.val : ℝ) := mul_le_mul_of_nonneg_left hDj hα_pos.le
      have h2 : α ≤ a := by dsimp [α]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
    calc Real.exp (α * (edgeDist n j.val : ℝ)) *
          norm2 (matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀)
        ≤ Real.exp (α * (edgeDist n j.val : ℝ)) * (C * Real.exp (-a * (j.val : ℝ))) := by
          have ha_eq : -(χ₀ - χ₀ / 40 / 2) = -a := by dsimp [a]; ring
          rw [ha_eq] at hYj; exact mul_le_mul_of_nonneg_left hYj (Real.exp_pos _).le
      _ = C * (Real.exp (α * (edgeDist n j.val : ℝ)) * Real.exp (-a * (j.val : ℝ))) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC_pos.le
      _ = C := mul_one C
  · have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    have hEj := (hn.2.2.2.2.2.1 (n - j.val)).2
    rw [← liftCocycleStep_from_n_eq_invCocycle A d i₀ z_lift hjn] at hEj
    have hDj : (edgeDist n j.val : ℝ) ≤ ((n - j.val : ℕ) : ℝ) := by
      exact_mod_cast (show edgeDist n j.val ≤ n - j.val from min_le_right _ _)
    have hexp : Real.exp (α * (edgeDist n j.val : ℝ)) * Real.exp (-a * ((n - j.val : ℕ) : ℝ)) ≤ 1 := by
      rw [← Real.exp_add]; refine Real.exp_le_one_iff.mpr ?_
      have h1 : α * (edgeDist n j.val : ℝ) ≤ α * ((n - j.val : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hDj hα_pos.le
      have h2 : α ≤ a := by dsimp [α]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (n - j.val)]
    calc Real.exp (α * (edgeDist n j.val : ℝ)) *
          norm2 (matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n)
        ≤ Real.exp (α * (edgeDist n j.val : ℝ)) * (C * Real.exp (-a * ((n - j.val : ℕ) : ℝ))) := by
          have ha_eq : -(χ₀ - χ₀ / 40 / 2) = -a := by dsimp [a]; ring
          rw [ha_eq] at hEj; exact mul_le_mul_of_nonneg_left hEj (Real.exp_pos _).le
      _ = C * (Real.exp (α * (edgeDist n j.val : ℝ)) * Real.exp (-a * ((n - j.val : ℕ) : ℝ))) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC_pos.le
      _ = C := mul_one C

/-- Joint weighted difference estimate for `closingOp` on the `R₀`-ball. -/
theorem closingOp_wNorm_diff_le {A : ℝ} {d : SineSchedule} {χ₀ C R₀ : ℝ}
    (hχ : 0 < χ₀) (hC : 1 ≤ C) (hR₀ : 0 < R₀)
    {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n Δ : ℝ × ℝ} {n : ℕ}
    (h0 : ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C)
    (hn : ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈
      PesinTuple A d χ₀ (χ₀ / 40) C)
    (huEn : (1 / 2 : ℝ) ≤ uCoord E₀ Y₀ E_n)
    (hsmall_n : 2 * C ^ 2 * Real.exp (-(χ₀ - χ₀ / 80) * (n : ℝ)) ≤ 1)
    (hR₀_contr :
      let a := χ₀ - χ₀ / 80
      let α := a / 3
      let C_G := 2 * C ^ 3 * (1 - Real.exp (-(a / 4)))⁻¹
      (2 * C_G + 4 * C ^ 2 * C_G) * (Real.exp (2 * α) * (sinKickBound A d + 1)) * R₀ ≤ 1 / 2)
    (p q : ℝ × ℝ) {u v : Fin (n + 1) → ℝ × ℝ}
    (hu : wNorm n ((χ₀ - χ₀ / 80) / 3) u ≤ R₀)
    (hv : wNorm n ((χ₀ - χ₀ / 80) / 3) v ≤ R₀) :
    wNorm n ((χ₀ - χ₀ / 80) / 3)
      (closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 u -
        closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n q.1 q.2 v) ≤
      (1 / 2 : ℝ) * wNorm n ((χ₀ - χ₀ / 80) / 3) (u - v) +
        (C + 4 * C ^ 2 + 2 * C) * max |p.1 - q.1| |p.2 - q.2| := by
  set a := χ₀ - χ₀ / 80
  set α := a / 3
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have huEn_pos : 0 < uCoord E₀ Y₀ E_n := by linarith
  have huEn_inv : (uCoord E₀ Y₀ E_n)⁻¹ ≤ 2 := by rw [inv_le_comm₀ huEn_pos two_pos]; linarith
  have hdet0_lo : C⁻¹ ≤ |det2 E₀ Y₀| := h0.2.2.1
  have hY₀1 : norm2 Y₀ = 1 := h0.2.1
  set C_G : ℝ := 2 * C ^ 3 * (1 - Real.exp (-(a / 4)))⁻¹
  have hdenom_pos : 0 < 1 - Real.exp (-(a / 4)) := by
    have : Real.exp (-(a / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  have hCG_pos : 0 < C_G := mul_pos (mul_pos two_pos (pow_pos hC_pos 3)) (inv_pos.mpr hdenom_pos)
  set B := Real.exp (2 * α) * (sinKickBound A d + 1) * R₀ * wNorm n α (u - v)
  have hB_nn : 0 ≤ B := by
    have hsk_nn : 0 ≤ sinKickBound A d :=
      mul_nonneg (abs_nonneg A) (le_trans zero_le_one (le_max_left _ _))
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) hR₀.le) (wNorm_nonneg _ _ _)
  set b_diff : ℕ → ℝ × ℝ := fun l =>
    closingNonlinB A d i₀.val z_lift n u l - closingNonlinB A d i₀.val z_lift n v l
  have hb_diff : ∀ l : ℕ, 1 ≤ l → l ≤ n →
      norm2 (b_diff l) ≤ B * Real.exp (-(2 * α) * (edgeDist n l : ℝ)) :=
    fun l hl1 hln => closingNonlinB_lip hα_pos hR₀ hu hv hl1 hln
  have hSn_bd : norm2 (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) ≤ C_G * B := by
    have h := (greenSum_weighted_bounds hχ hC h0 hn hB_nn hb_diff le_rfl).1
    have hDn : edgeDist n n = 0 := by unfold edgeDist; simp
    simpa only [hDn, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using h
  have hY_n_norm : norm2 (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀) ≤
      C * Real.exp (-a * (n : ℝ)) := by
    have hYn := (h0.2.2.2.2.1 n).2
    rw [← scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ n z_lift,
      ← liftCocycleStep_zero A d i₀.val z_lift n] at hYn
    simpa only [show -(χ₀ - χ₀ / 40 / 2) = -a by dsimp [a]; ring] using hYn
  set dc := closingCoeffC A d i₀.val z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀.val z_lift n u) p.1 p.2 -
    closingCoeffC A d i₀.val z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀.val z_lift n v) q.1 q.2
  set d_pq := max |p.1 - q.1| |p.2 - q.2|
  have hd_nn : 0 ≤ d_pq := le_trans (abs_nonneg _) (le_max_left _ _)
  have hdc_abs : |dc| ≤ 4 * d_pq + 4 * C * (C_G * B) := by
    have hdc_eq : dc = ((p.2 - q.2) - uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) -
        (p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)) /
        uCoord E₀ Y₀ E_n := by
      dsimp only [dc, closingCoeffC]; rw [← sub_div]; congr 1
      have hSsub : uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ (closingNonlinB A d i₀.val z_lift n u) n) -
          uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ (closingNonlinB A d i₀.val z_lift n v) n) =
          uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) := by
        rw [← uCoord_sub, greenSumS_sub]
      linarith
    rw [hdc_eq, abs_div, abs_of_pos huEn_pos, div_eq_mul_inv]
    have h2 := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hSn_bd (by positivity))
    have h3 : |(p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| ≤ d_pq := by
      rw [abs_mul]
      have h3b := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans
        (mul_le_mul_of_nonneg_left hY_n_norm (by positivity))
      have h3c : 2 * C * (C * Real.exp (-a * (n : ℝ))) ≤ 1 := by
        simpa only [show 2 * C * (C * Real.exp (-a * (n : ℝ))) = 2 * C ^ 2 * Real.exp (-a * (n : ℝ)) by ring] using hsmall_n
      calc |p.1 - q.1| * |uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)|
          ≤ d_pq * (2 * C * (C * Real.exp (-a * (n : ℝ)))) :=
            mul_le_mul (le_max_left _ _) h3b (abs_nonneg _) hd_nn
        _ ≤ d_pq * 1 := mul_le_mul_of_nonneg_left h3c hd_nn
        _ = d_pq := mul_one d_pq
    have hnum : |(p.2 - q.2) - uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) -
        (p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| ≤
        2 * d_pq + 2 * C * (C_G * B) := by
      calc _ ≤ |(p.2 - q.2) - uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n)| +
            |(p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| := abs_sub _ _
        _ ≤ |p.2 - q.2| + |uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n)| +
            |(p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| := by
              gcongr; exact abs_sub _ _
        _ ≤ d_pq + 2 * C * (C_G * B) + d_pq := by linarith [le_max_right |p.1 - q.1| |p.2 - q.2|]
        _ = 2 * d_pq + 2 * C * (C_G * B) := by ring
    calc _ ≤ (2 * d_pq + 2 * C * (C_G * B)) * 2 :=
          mul_le_mul hnum huEn_inv (inv_nonneg.mpr huEn_pos.le) (by positivity)
      _ = 4 * d_pq + 4 * C * (C_G * B) := by ring
  rw [wNorm_le_iff]
  intro j
  have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have ⟨hSj, hUj⟩ := greenSum_weighted_bounds hχ hC h0 hn hB_nn hb_diff hjn
  have ⟨hhomY, hhomE⟩ := closingHom_weighted_bounds hχ hC h0 hn j
  have hpt : (closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 u -
        closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n q.1 q.2 v) j =
      greenSumS A d i₀.val z_lift E₀ Y₀ b_diff j.val +
        (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val) +
        (p.1 - q.1) • matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀ +
        dc • matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n := by
    simp only [Pi.sub_apply, closingOp, closingLinear]
    have hS := greenSumS_sub A d i₀.val z_lift E₀ Y₀
      (closingNonlinB A d i₀.val z_lift n u) (closingNonlinB A d i₀.val z_lift n v) j.val
    have hU := greenSumU_sub A d i₀.val z_lift E₀ Y₀ n
      (closingNonlinB A d i₀.val z_lift n u) (closingNonlinB A d i₀.val z_lift n v) j.val
    dsimp only [dc, b_diff]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · have hS1 := congrArg Prod.fst hS; have hU1 := congrArg Prod.fst hU
      simp only [Prod.fst_sub] at hS1 hU1; linarith
    · have hS2 := congrArg Prod.snd hS; have hU2 := congrArg Prod.snd hU
      simp only [Prod.snd_sub] at hS2 hU2; linarith
  rw [hpt]
  have hneg_norm : norm2 (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val) =
      norm2 (greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val) := by
    unfold norm2 normSq2; simp
  have htri : norm2 (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff j.val +
        (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val) +
        (p.1 - q.1) • matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀ +
        dc • matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n) ≤
      norm2 (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff j.val) +
      norm2 (greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val) +
      |p.1 - q.1| * norm2 (matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀) +
      |dc| * norm2 (matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n) := by
    have t1 := norm2_add_le' (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff j.val +
        (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val) +
        (p.1 - q.1) • matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀)
      (dc • matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n)
    have t2 := norm2_add_le' (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff j.val +
        (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val))
      ((p.1 - q.1) • matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀)
    have t3 := norm2_add_le' (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff j.val)
      (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val)
    rw [hneg_norm] at t3; rw [norm2_smul'] at t1; rw [norm2_smul'] at t2; linarith
  have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (α * (edgeDist n j.val : ℝ))).le
  have h1 : Real.exp (α * (edgeDist n j.val : ℝ)) *
      (|p.1 - q.1| * norm2 (matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀)) ≤ C * d_pq := by
    calc _ = |p.1 - q.1| * (Real.exp (α * (edgeDist n j.val : ℝ)) *
          norm2 (matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀)) := by ring
      _ ≤ d_pq * C := mul_le_mul (le_max_left _ _) hhomY
            (mul_nonneg (Real.exp_pos _).le (norm2_nonneg' _)) hd_nn
      _ = C * d_pq := by ring
  have h2 : Real.exp (α * (edgeDist n j.val : ℝ)) *
      (|dc| * norm2 (matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n)) ≤ |dc| * C := by
    calc _ = |dc| * (Real.exp (α * (edgeDist n j.val : ℝ)) *
          norm2 (matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n)) := by ring
      _ ≤ |dc| * C := mul_le_mul_of_nonneg_left hhomE (abs_nonneg _)
  have h3 : |dc| * C ≤ 4 * C ^ 2 * C_G * B + (4 * C ^ 2 + 2 * C) * d_pq := by
    have h6 := mul_le_mul_of_nonneg_right hdc_abs hC_pos.le
    have hC_le : 4 * C ≤ 4 * C ^ 2 + 2 * C := by nlinarith [hC]
    have hdp : 4 * C * d_pq ≤ (4 * C ^ 2 + 2 * C) * d_pq := mul_le_mul_of_nonneg_right hC_le hd_nn
    linarith
  have hB_K : (2 * C_G + 4 * C ^ 2 * C_G) * B ≤ (1 / 2 : ℝ) * wNorm n α (u - v) := by
    have heq : (2 * C_G + 4 * C ^ 2 * C_G) * B =
        ((2 * C_G + 4 * C ^ 2 * C_G) * (Real.exp (2 * α) * (sinKickBound A d + 1)) * R₀) *
          wNorm n α (u - v) := by dsimp only [B]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hR₀_contr (wNorm_nonneg _ _ _)
  calc Real.exp (α * (edgeDist n j.val : ℝ)) *
        norm2 (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff j.val +
          (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val) +
          (p.1 - q.1) • matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀ +
          dc • matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n)
      ≤ Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff j.val) +
        Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff j.val) +
        Real.exp (α * (edgeDist n j.val : ℝ)) *
          (|p.1 - q.1| * norm2 (matApp (liftCocycleStep A d i₀.val z_lift 0 j.val) Y₀)) +
        Real.exp (α * (edgeDist n j.val : ℝ)) *
          (|dc| * norm2 (matApp (liftCocycleStep A d i₀.val z_lift n j.val) E_n)) := by linarith
    _ ≤ C_G * B + C_G * B + C * d_pq + (4 * C ^ 2 * C_G * B + (4 * C ^ 2 + 2 * C) * d_pq) := by linarith
    _ = (2 * C_G + 4 * C ^ 2 * C_G) * B + (C + 4 * C ^ 2 + 2 * C) * d_pq := by ring
    _ ≤ (1 / 2 : ℝ) * wNorm n α (u - v) + (C + 4 * C ^ 2 + 2 * C) * d_pq := by linarith

end SmallParameterStandardMap.Rigidity.R10
