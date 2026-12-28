module

public import SmallParameterStandardMap.Rigidity.R10.Step1b2a_ClosingOp

@[expose] public section

/-!
# Track 5 (`R10`, Stage 1b2b, `≤ 600` lines): Shadowing Branch & 1/8-Lipschitz Output Map

Uses `closingOp_wNorm_diff_le` and `wNorm_banach_fixedPoint` to prove `exists_shadowing_branch`
(`R10` L92–106): for every lifted return of length `n ≥ N₀` between points of
`PesinBlock A d χ₀ (χ₀/40) C` with frame discrepancy `≤ η₀` and shift `norm2 Δ ≤ ρ₀`, there is a
unique shadowing branch `branch (s_in, u_out)` in the weighted `R₀`-ball on `[-r₀, r₀]²`,
agreeing with `0` at `(0, uCoord Δ)`, uniformly `C_out`-Lipschitz in `wNorm`, whose output map
`Q(s_in, u_out) = (uCoord v_0, sCoord (v_n + Δ))` has `Lip Q ≤ 1 / 8` and
`‖Q(0, 0)‖_∞ ≤ C_out * norm2 Δ`.
-/
set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open Filter Set MeasureTheory Topology
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

/-- Helper: `1/8`-Lipschitz bound on the output map `Q(p) = (uCoord v_0, sCoord (v_n + Δ))`
for any two fixed points `vp, vq` of `closingOp` in the weighted `R₀`-ball. -/
private lemma closingQ_lip_le {A : ℝ} {d : SineSchedule} {χ₀ C R₀ C_out : ℝ}
    (hχ : 0 < χ₀) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (_hCout : 0 < C_out)
    {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n Δ : ℝ × ℝ} {n : ℕ}
    (h0 : ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C)
    (hn : ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈
      PesinTuple A d χ₀ (χ₀ / 40) C)
    (huEn : (1 / 2 : ℝ) ≤ uCoord E₀ Y₀ E_n)
    (hsEn_small : |sCoord E₀ Y₀ E_n| ≤ 1 / (64 * (2 * C + 1)))
    (hexp_small : 2 * C ^ 2 * Real.exp (-(χ₀ - χ₀ / 80) * (n : ℝ)) ≤ 1 / 64)
    (hR0_nl :
      let a := χ₀ - χ₀ / 80
      let α := a / 3
      let C_G := 2 * C ^ 3 * (1 - Real.exp (-(a / 4)))⁻¹
      2 * C * (1 + 2 * C) * C_G * (Real.exp (2 * α) * (sinKickBound A d + 1)) * C_out * R₀ ≤ 1 / 32)
    {p q : ℝ × ℝ} {vp vq : Fin (n + 1) → ℝ × ℝ}
    (hpb : wNorm n ((χ₀ - χ₀ / 80) / 3) vp ≤ R₀)
    (hqb : wNorm n ((χ₀ - χ₀ / 80) / 3) vq ≤ R₀)
    (hpfix : closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 vp = vp)
    (hqfix : closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n q.1 q.2 vq = vq)
    (hw_lip : wNorm n ((χ₀ - χ₀ / 80) / 3) (vp - vq) ≤ C_out * max |p.1 - q.1| |p.2 - q.2|) :
    max |uCoord E₀ Y₀ (vp ⟨0, Nat.zero_lt_succ n⟩) - uCoord E₀ Y₀ (vq ⟨0, Nat.zero_lt_succ n⟩)|
        |sCoord E₀ Y₀ (vp ⟨n, Nat.lt_succ_self n⟩ + Δ) - sCoord E₀ Y₀ (vq ⟨n, Nat.lt_succ_self n⟩ + Δ)| ≤
      (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2| := by
  set a := χ₀ - χ₀ / 80
  set α := a / 3
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have huEn_pos : 0 < uCoord E₀ Y₀ E_n := by linarith
  have huEn_inv : (uCoord E₀ Y₀ E_n)⁻¹ ≤ 2 := by rw [inv_le_comm₀ huEn_pos two_pos]; linarith
  have hdet0_lo : C⁻¹ ≤ |det2 E₀ Y₀| := h0.2.2.1
  have hE₀1 : norm2 E₀ = 1 := h0.1
  have hY₀1 : norm2 Y₀ = 1 := h0.2.1
  have hdenom_pos : 0 < 1 - Real.exp (-(a / 4)) := by
    have : Real.exp (-(a / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  set C_G : ℝ := 2 * C ^ 3 * (1 - Real.exp (-(a / 4)))⁻¹
  have hCG_pos : 0 < C_G := mul_pos (mul_pos two_pos (pow_pos hC_pos 3)) (inv_pos.mpr hdenom_pos)
  have hsk_nn : 0 ≤ sinKickBound A d :=
    mul_nonneg (abs_nonneg A) (le_trans zero_le_one (le_max_left _ _))
  set dpq := max |p.1 - q.1| |p.2 - q.2|
  have hd_nn : 0 ≤ dpq := le_trans (abs_nonneg _) (le_max_left _ _)
  set B := Real.exp (2 * α) * (sinKickBound A d + 1) * R₀ * wNorm n α (vp - vq)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) hR₀.le) (wNorm_nonneg _ _ _)
  set b_diff : ℕ → ℝ × ℝ := fun l =>
    closingNonlinB A d i₀.val z_lift n vp l - closingNonlinB A d i₀.val z_lift n vq l
  have hb_diff : ∀ l : ℕ, 1 ≤ l → l ≤ n →
      norm2 (b_diff l) ≤ B * Real.exp (-(2 * α) * (edgeDist n l : ℝ)) :=
    fun l hl1 hln => closingNonlinB_lip hα_pos hR₀ hpb hqb hl1 hln
  have hU0_bd : norm2 (greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff 0) ≤ C_G * B := by
    have h := (greenSum_weighted_bounds hχ hC h0 hn hB_nn hb_diff (Nat.zero_le n)).2
    have hD0 : edgeDist n 0 = 0 := by unfold edgeDist; simp
    simpa only [hD0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using h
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
  have hE_0_norm : norm2 (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) ≤
      C * Real.exp (-a * (n : ℝ)) := by
    have hE0 := (hn.2.2.2.2.2.1 n).2
    have hlift := liftCocycleStep_from_n_eq_invCocycle A d i₀ z_lift (Nat.zero_le n)
    rw [Nat.sub_zero] at hlift
    rw [hlift]
    simpa only [show -(χ₀ - χ₀ / 40 / 2) = -a by dsimp [a]; ring] using hE0
  have hnl_small : 2 * C * (1 + 2 * C) * (C_G * B) ≤ (1 / 32 : ℝ) * dpq := by
    have hcoeff_nn : 0 ≤ 2 * C * (1 + 2 * C) * C_G * (Real.exp (2 * α) * (sinKickBound A d + 1)) * R₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC_pos.le) (by linarith)) hCG_pos.le)
        (mul_nonneg (Real.exp_pos _).le (by linarith))) hR₀.le
    calc 2 * C * (1 + 2 * C) * (C_G * B)
        = (2 * C * (1 + 2 * C) * C_G * (Real.exp (2 * α) * (sinKickBound A d + 1)) * R₀) *
            wNorm n α (vp - vq) := by dsimp [B]; ring
      _ ≤ (2 * C * (1 + 2 * C) * C_G * (Real.exp (2 * α) * (sinKickBound A d + 1)) * R₀) *
            (C_out * dpq) := mul_le_mul_of_nonneg_left hw_lip hcoeff_nn
      _ = (2 * C * (1 + 2 * C) * C_G * (Real.exp (2 * α) * (sinKickBound A d + 1)) * C_out * R₀) * dpq := by ring
      _ ≤ (1 / 32 : ℝ) * dpq := mul_le_mul_of_nonneg_right hR0_nl hd_nn
  set dc := closingCoeffC A d i₀.val z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀.val z_lift n vp) p.1 p.2 -
    closingCoeffC A d i₀.val z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀.val z_lift n vq) q.1 q.2
  have hdc_le : |dc| ≤ 4 * dpq + 4 * C * (C_G * B) := by
    have hdc_eq : dc = ((p.2 - q.2) - uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) -
        (p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)) /
        uCoord E₀ Y₀ E_n := by
      dsimp only [dc, closingCoeffC]; rw [← sub_div]; congr 1
      have hSsub : uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ (closingNonlinB A d i₀.val z_lift n vp) n) -
          uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ (closingNonlinB A d i₀.val z_lift n vq) n) =
          uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) := by
        rw [← uCoord_sub, greenSumS_sub]
      linarith
    rw [hdc_eq, abs_div, abs_of_pos huEn_pos, div_eq_mul_inv]
    have h2 := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hSn_bd (by positivity))
    have h3 : |(p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| ≤ dpq := by
      rw [abs_mul]
      have h3b := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hY_n_norm (by positivity))
      have h3c : 2 * C * (C * Real.exp (-a * (n : ℝ))) ≤ 1 := by linarith
      calc |p.1 - q.1| * |uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)|
          ≤ dpq * (2 * C * (C * Real.exp (-a * (n : ℝ)))) :=
            mul_le_mul (le_max_left _ _) h3b (abs_nonneg _) hd_nn
        _ ≤ dpq * 1 := mul_le_mul_of_nonneg_left h3c hd_nn
        _ = dpq := mul_one dpq
    have hnum : |(p.2 - q.2) - uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) -
        (p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| ≤
        2 * dpq + 2 * C * (C_G * B) := by
      calc _ ≤ |(p.2 - q.2) - uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n)| +
            |(p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| := abs_sub _ _
        _ ≤ |p.2 - q.2| + |uCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n)| +
            |(p.1 - q.1) * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| := by
              gcongr; exact abs_sub _ _
        _ ≤ dpq + 2 * C * (C_G * B) + dpq := by linarith [le_max_right |p.1 - q.1| |p.2 - q.2|]
        _ = 2 * dpq + 2 * C * (C_G * B) := by ring
    calc _ ≤ (2 * dpq + 2 * C * (C_G * B)) * 2 :=
          mul_le_mul hnum huEn_inv (inv_nonneg.mpr huEn_pos.le) (by positivity)
      _ = 4 * dpq + 4 * C * (C_G * B) := by ring
  refine max_le ?_ ?_
  · have h0_eq : uCoord E₀ Y₀ (vp ⟨0, Nat.zero_lt_succ n⟩) - uCoord E₀ Y₀ (vq ⟨0, Nat.zero_lt_succ n⟩) =
        -uCoord E₀ Y₀ (greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff 0) +
          dc * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) := by
      rw [← uCoord_sub, ← hpfix, ← hqfix]
      simp only [closingOp, closingLinear]
      have hS0 : ∀ b, greenSumS A d i₀.val z_lift E₀ Y₀ b 0 = 0 := fun _ => by unfold greenSumS; simp
      have hT00 : matApp (liftCocycleStep A d i₀.val z_lift 0 0) Y₀ = Y₀ := by
        rw [liftCocycleStep_self]; ext <;> simp [matApp]
      rw [hS0, hS0, zero_sub, zero_sub, hT00]
      have hsub : (-greenSumU A d i₀.val z_lift E₀ Y₀ n (closingNonlinB A d i₀.val z_lift n vp) 0 +
            p.1 • Y₀ + closingCoeffC A d i₀.val z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀.val z_lift n vp) p.1 p.2 •
              matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) -
          (-greenSumU A d i₀.val z_lift E₀ Y₀ n (closingNonlinB A d i₀.val z_lift n vq) 0 +
            q.1 • Y₀ + closingCoeffC A d i₀.val z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀.val z_lift n vq) q.1 q.2 •
              matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n) =
          (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff 0) + (p.1 - q.1) • Y₀ +
            dc • matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n := by
        have hU := greenSumU_sub A d i₀.val z_lift E₀ Y₀ n
          (closingNonlinB A d i₀.val z_lift n vp) (closingNonlinB A d i₀.val z_lift n vq) 0
        dsimp only [dc, b_diff]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · have hU1 := congrArg Prod.fst hU; simp only [Prod.fst_sub] at hU1; linarith
        · have hU2 := congrArg Prod.snd hU; simp only [Prod.snd_sub] at hU2; linarith
      rw [hsub, uCoord_add, uCoord_add, uCoord_smul, uCoord_Y₀, mul_zero, add_zero, uCoord_smul]
      have hneg : uCoord E₀ Y₀ (-greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff 0) =
          -uCoord E₀ Y₀ (greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff 0) := by
        unfold uCoord det2; simp; ring
      rw [hneg]
    rw [h0_eq]
    have h1 : |-uCoord E₀ Y₀ (greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff 0)| ≤ 2 * C * (C_G * B) := by
      rw [abs_neg]
      exact (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hU0_bd (by positivity))
    have h2 : |dc * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n)| ≤
        (4 * dpq + 4 * C * (C_G * B)) * (1 / 64) := by
      rw [abs_mul]
      have hE0 := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hE_0_norm (by positivity))
      have hE0' : |uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n)| ≤ 1 / 64 := by
        calc _ ≤ 2 * C * (C * Real.exp (-a * (n : ℝ))) := hE0
          _ = 2 * C ^ 2 * Real.exp (-a * (n : ℝ)) := by ring
          _ ≤ 1 / 64 := hexp_small
      exact mul_le_mul hdc_le hE0' (abs_nonneg _) (by positivity)
    have hnl1 : 2 * C * (C_G * B) ≤ 2 * C * (1 + 2 * C) * (C_G * B) := by
      have hnn : 0 ≤ 2 * C * (C_G * B) := by positivity
      calc 2 * C * (C_G * B) = 1 * (2 * C * (C_G * B)) := by ring
        _ ≤ (1 + 2 * C) * (2 * C * (C_G * B)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC_pos]) hnn
        _ = 2 * C * (1 + 2 * C) * (C_G * B) := by ring
    have hnl2 : 4 * C * (C_G * B) * (1 / 64) ≤ 2 * C * (1 + 2 * C) * (C_G * B) := by
      have hnn : 0 ≤ 2 * C * (C_G * B) := by positivity
      calc 4 * C * (C_G * B) * (1 / 64) = (1 / 32) * (2 * C * (C_G * B)) := by ring
        _ ≤ (1 + 2 * C) * (2 * C * (C_G * B)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC_pos]) hnn
        _ = 2 * C * (1 + 2 * C) * (C_G * B) := by ring
    calc _ ≤ |-uCoord E₀ Y₀ (greenSumU A d i₀.val z_lift E₀ Y₀ n b_diff 0)| +
          |dc * uCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift n 0) E_n)| := abs_add_le _ _
      _ ≤ 2 * C * (C_G * B) + (4 * dpq + 4 * C * (C_G * B)) * (1 / 64) := add_le_add h1 h2
      _ ≤ (1 / 32 : ℝ) * dpq + (4 / 64) * dpq + (1 / 32 : ℝ) * dpq := by
          linarith only [hnl1, hnl2, hnl_small]
      _ = (1 / 8 : ℝ) * dpq := by ring
  · have hn_eq : sCoord E₀ Y₀ (vp ⟨n, Nat.lt_succ_self n⟩ + Δ) -
        sCoord E₀ Y₀ (vq ⟨n, Nat.lt_succ_self n⟩ + Δ) =
        sCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) +
          (p.1 - q.1) * sCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀) +
          dc * sCoord E₀ Y₀ E_n := by
      rw [← sCoord_sub, show (vp ⟨n, Nat.lt_succ_self n⟩ + Δ) - (vq ⟨n, Nat.lt_succ_self n⟩ + Δ) =
        vp ⟨n, Nat.lt_succ_self n⟩ - vq ⟨n, Nat.lt_succ_self n⟩ by abel,
        ← hpfix, ← hqfix]
      simp only [closingOp, closingLinear]
      have hUn : ∀ b, greenSumU A d i₀.val z_lift E₀ Y₀ n b n = 0 := fun _ => by
        unfold greenSumU; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hTnn : matApp (liftCocycleStep A d i₀.val z_lift n n) E_n = E_n := by
        rw [liftCocycleStep_self]; ext <;> simp [matApp]
      rw [hUn, hUn, sub_zero, sub_zero, hTnn]
      have hsub : (greenSumS A d i₀.val z_lift E₀ Y₀ (closingNonlinB A d i₀.val z_lift n vp) n +
            p.1 • matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀ +
            closingCoeffC A d i₀.val z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀.val z_lift n vp) p.1 p.2 • E_n) -
          (greenSumS A d i₀.val z_lift E₀ Y₀ (closingNonlinB A d i₀.val z_lift n vq) n +
            q.1 • matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀ +
            closingCoeffC A d i₀.val z_lift E₀ Y₀ E_n Δ n (closingNonlinB A d i₀.val z_lift n vq) q.1 q.2 • E_n) =
          greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n +
            (p.1 - q.1) • matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀ + dc • E_n := by
        have hS := greenSumS_sub A d i₀.val z_lift E₀ Y₀
          (closingNonlinB A d i₀.val z_lift n vp) (closingNonlinB A d i₀.val z_lift n vq) n
        dsimp only [dc, b_diff]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · have hS1 := congrArg Prod.fst hS; simp only [Prod.fst_sub] at hS1; linarith
        · have hS2 := congrArg Prod.snd hS; simp only [Prod.snd_sub] at hS2; linarith
      rw [hsub, sCoord_add, sCoord_add, sCoord_smul, sCoord_smul]
    rw [hn_eq]
    have h1 : |sCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n)| ≤ 2 * C * (C_G * B) :=
      (abs_sCoord_le hC_pos hE₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hSn_bd (by positivity))
    have h2 : |(p.1 - q.1) * sCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| ≤
        (1 / 64 : ℝ) * dpq := by
      rw [abs_mul]
      have hYn := (abs_sCoord_le hC_pos hE₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hY_n_norm (by positivity))
      have hYn' : |sCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| ≤ 1 / 64 := by
        calc _ ≤ 2 * C * (C * Real.exp (-a * (n : ℝ))) := hYn
          _ = 2 * C ^ 2 * Real.exp (-a * (n : ℝ)) := by ring
          _ ≤ 1 / 64 := hexp_small
      calc |p.1 - q.1| * |sCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)|
          ≤ dpq * (1 / 64) := mul_le_mul (le_max_left _ _) hYn' (abs_nonneg _) hd_nn
        _ = (1 / 64) * dpq := by ring
    have h3 : |dc * sCoord E₀ Y₀ E_n| ≤ (4 / 64) * dpq + (1 / 64 : ℝ) * dpq := by
      rw [abs_mul]
      have h3a : |dc| * |sCoord E₀ Y₀ E_n| ≤ (4 * dpq + 4 * C * (C_G * B)) * (1 / (64 * (2 * C + 1))) :=
        mul_le_mul hdc_le hsEn_small (abs_nonneg _) (by positivity)
      have hpart1 : 4 * dpq * (1 / (64 * (2 * C + 1))) ≤ (4 / 64) * dpq := by
        have hinv1 : 1 / (64 * (2 * C + 1)) ≤ 1 / 64 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [hC_pos])
        calc 4 * dpq * (1 / (64 * (2 * C + 1))) ≤ 4 * dpq * (1 / 64) :=
              mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ = (4 / 64) * dpq := by ring
      have hpart2 : 4 * C * (C_G * B) * (1 / (64 * (2 * C + 1))) ≤ (1 / 2) * (2 * C * (1 + 2 * C) * (C_G * B)) := by
        have hinv : 1 / (64 * (2 * C + 1)) ≤ 1 / 4 := by
          rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [hC_pos]
        have hnn : 0 ≤ 2 * C * (C_G * B) := by positivity
        calc 4 * C * (C_G * B) * (1 / (64 * (2 * C + 1)))
            ≤ 4 * C * (C_G * B) * (1 / 4) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (1 / 2) * (1 * (2 * C * (C_G * B))) := by ring
          _ ≤ (1 / 2) * ((1 + 2 * C) * (2 * C * (C_G * B))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hC_pos]) hnn) (by norm_num)
          _ = (1 / 2) * (2 * C * (1 + 2 * C) * (C_G * B)) := by ring
      calc _ ≤ 4 * dpq * (1 / (64 * (2 * C + 1))) + 4 * C * (C_G * B) * (1 / (64 * (2 * C + 1))) := by
            linarith only [h3a]
        _ ≤ (4 / 64) * dpq + (1 / 64 : ℝ) * dpq := by linarith only [hpart1, hpart2, hnl_small]
    have hnl1 : 2 * C * (C_G * B) ≤ (1 / 32 : ℝ) * dpq := by
      have hnn : 0 ≤ 2 * C * (C_G * B) := by positivity
      have hle : 2 * C * (C_G * B) ≤ 2 * C * (1 + 2 * C) * (C_G * B) := by
        calc 2 * C * (C_G * B) = 1 * (2 * C * (C_G * B)) := by ring
          _ ≤ (1 + 2 * C) * (2 * C * (C_G * B)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hC_pos]) hnn
          _ = 2 * C * (1 + 2 * C) * (C_G * B) := by ring
      exact hle.trans hnl_small
    calc _ ≤ |sCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n) +
            (p.1 - q.1) * sCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| +
          |dc * sCoord E₀ Y₀ E_n| := abs_add_le _ _
      _ ≤ |sCoord E₀ Y₀ (greenSumS A d i₀.val z_lift E₀ Y₀ b_diff n)| +
          |(p.1 - q.1) * sCoord E₀ Y₀ (matApp (liftCocycleStep A d i₀.val z_lift 0 n) Y₀)| +
          |dc * sCoord E₀ Y₀ E_n| := by gcongr; exact abs_add_le _ _
      _ ≤ (1 / 32 : ℝ) * dpq + (1 / 64 : ℝ) * dpq + ((4 / 64 : ℝ) * dpq + (1 / 64 : ℝ) * dpq) := by
          linarith only [h1, h2, h3, hnl1]
      _ ≤ (1 / 8 : ℝ) * dpq := by linarith only [hd_nn]

/-- **Uniform Hyperbolic Shadowing Branch (`R10` L92–106)**. -/
theorem exists_shadowing_branch {A : ℝ} {d : SineSchedule} {χ₀ C : ℝ}
    (hχ : 0 < χ₀) (hC : 1 ≤ C) :
    let a := χ₀ - χ₀ / 80
    let α := a / 3
    ∃ (η₀ R₀ r₀ ρ₀ C_out : ℝ) (N₀ : ℕ),
      0 < η₀ ∧ 0 < R₀ ∧ 0 < r₀ ∧ 0 < ρ₀ ∧ 0 < C_out ∧ 1 ≤ N₀ ∧
      2 * C * ρ₀ ≤ r₀ ∧
      ∀ {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n Δ : ℝ × ℝ} {n : ℕ},
        N₀ ≤ n →
        ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C →
        ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈
          PesinTuple A d χ₀ (χ₀ / 40) C →
        norm2 (E_n - E₀) ≤ η₀ →
        norm2 Δ ≤ ρ₀ →
        ∃ branch : ℝ × ℝ → Fin (n + 1) → ℝ × ℝ,
          (∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ →
            wNorm n α (branch p) ≤ R₀ ∧
            closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 (branch p) = branch p ∧
            (∀ j : Fin (n + 1),
              scheduleLiftIter A d i₀.val j.val (z_lift + branch p ⟨0, Nat.zero_lt_succ n⟩) =
                scheduleLiftIter A d i₀.val j.val z_lift + branch p j) ∧
            sCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩) = p.1 ∧
            uCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ) = p.2) ∧
          branch (0, uCoord E₀ Y₀ Δ) = 0 ∧
          (∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
            wNorm n α (branch p - branch q) ≤ C_out * max |p.1 - q.1| |p.2 - q.2|) ∧
          (let Q : ℝ × ℝ → ℝ × ℝ := fun p =>
            (uCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩),
             sCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ))
           max |(Q (0, 0)).1| |(Q (0, 0)).2| ≤ C_out * norm2 Δ ∧
           ∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
            max |(Q p).1 - (Q q).1| |(Q p).2 - (Q q).2| ≤
              (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2|) := by
  intro a α
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hdenom_pos : 0 < 1 - Real.exp (-(a / 4)) := by
    have : Real.exp (-(a / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  set C_G : ℝ := 2 * C ^ 3 * (1 - Real.exp (-(a / 4)))⁻¹
  have hCG_pos : 0 < C_G := mul_pos (mul_pos two_pos (pow_pos hC_pos 3)) (inv_pos.mpr hdenom_pos)
  have hsk_nn : 0 ≤ sinKickBound A d :=
    mul_nonneg (abs_nonneg A) (le_trans zero_le_one (le_max_left _ _))
  set K_lip : ℝ := (2 * C_G + 4 * C ^ 2 * C_G) * (Real.exp (2 * α) * (sinKickBound A d + 1))
  have hKlip_pos : 0 < K_lip :=
    mul_pos (by positivity) (mul_pos (Real.exp_pos _) (by linarith))
  set C_hom : ℝ := C + 4 * C ^ 2 + 2 * C
  have hChom_pos : 0 < C_hom := by positivity
  set C_out : ℝ := 2 * (2 * C * C_hom + 2 * C + 4 * C ^ 2 + C_hom + 1)
  have hCout_pos : 0 < C_out := by positivity
  set M_nl_out : ℝ := 2 * C * (1 + 2 * C) * C_G * (Real.exp (2 * α) * (sinKickBound A d + 1)) * C_out
  have hMnl_pos : 0 < M_nl_out :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hC_pos) (by linarith)) hCG_pos)
      (mul_pos (Real.exp_pos _) (by linarith))) hCout_pos
  set R₀ : ℝ := min (1 / (2 * K_lip)) (1 / (32 * M_nl_out))
  have hR₀_pos : 0 < R₀ := lt_min (by positivity) (by positivity)
  set η₀ : ℝ := min (1 / (4 * C)) (1 / (128 * C * (2 * C + 1)))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hexp_zero : Tendsto (fun N : ℕ => Real.exp (-a * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hexp_zero.eventually (gt_mem_nhds (show 0 < 1 / (64 * (4 * C ^ 2 + 2 * C)) by positivity)))
  set N₀ : ℕ := max N₁ 1
  have hN₀_ge1 : 1 ≤ N₀ := le_max_right _ _
  set r₀ : ℝ := R₀ / (4 * (C_hom + 2 * C * C_hom + 1))
  have hr₀_pos : 0 < r₀ := by positivity
  set ρ₀ : ℝ := r₀ / (2 * C + 1)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have h2Cρ : 2 * C * ρ₀ ≤ r₀ := by
    dsimp only [ρ₀]
    rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 2 * C + 1)]
    nlinarith [hr₀_pos]
  refine ⟨η₀, R₀, r₀, ρ₀, C_out, N₀, hη₀_pos, hR₀_pos, hr₀_pos, hρ₀_pos, hCout_pos, hN₀_ge1, h2Cρ, ?_⟩
  intro i₀ z_lift E₀ Y₀ E_n Y_n Δ n hn_ge h0 hn hEn_close hΔ_le
  have hdet0_lo : C⁻¹ ≤ |det2 E₀ Y₀| := h0.2.2.1
  have hdet0_ne : det2 E₀ Y₀ ≠ 0 := by
    intro h0'; rw [h0', abs_zero] at hdet0_lo; linarith [inv_pos.mpr hC_pos]
  have hE₀1 : norm2 E₀ = 1 := h0.1
  have hY₀1 : norm2 Y₀ = 1 := h0.2.1
  have huEn_ge : (1 / 2 : ℝ) ≤ uCoord E₀ Y₀ E_n := by
    have hdiff : uCoord E₀ Y₀ E_n - 1 = uCoord E₀ Y₀ (E_n - E₀) := by
      rw [uCoord_sub, uCoord_E₀ hdet0_ne]
    have habs : |uCoord E₀ Y₀ (E_n - E₀)| ≤ 1 / 2 := by
      calc |uCoord E₀ Y₀ (E_n - E₀)| ≤ 2 * C * norm2 (E_n - E₀) := abs_uCoord_le hC_pos hY₀1 hdet0_lo _
        _ ≤ 2 * C * η₀ := mul_le_mul_of_nonneg_left hEn_close (by positivity)
        _ ≤ 2 * C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = 1 / 2 := by field_simp [hC_pos.ne']; norm_num
    linarith [neg_abs_le (uCoord E₀ Y₀ (E_n - E₀))]
  have huEn_pos : 0 < uCoord E₀ Y₀ E_n := by linarith
  have hsEn_small : |sCoord E₀ Y₀ E_n| ≤ 1 / (64 * (2 * C + 1)) := by
    have heq : sCoord E₀ Y₀ E_n = sCoord E₀ Y₀ (E_n - E₀) := by rw [sCoord_sub, sCoord_E₀, sub_zero]
    rw [heq]
    calc |sCoord E₀ Y₀ (E_n - E₀)| ≤ 2 * C * norm2 (E_n - E₀) := abs_sCoord_le hC_pos hE₀1 hdet0_lo _
      _ ≤ 2 * C * η₀ := mul_le_mul_of_nonneg_left hEn_close (by positivity)
      _ ≤ 2 * C * (1 / (128 * C * (2 * C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / (64 * (2 * C + 1)) := by field_simp [hC_pos.ne']; ring
  have hexp_n : Real.exp (-a * (n : ℝ)) < 1 / (64 * (4 * C ^ 2 + 2 * C)) :=
    hN₁ n (le_trans (le_max_left _ _) hn_ge)
  have hexp_small : 2 * C ^ 2 * Real.exp (-a * (n : ℝ)) ≤ 1 / 64 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 64 * (4 * C ^ 2 + 2 * C))).mp hexp_n
    nlinarith [sq_nonneg C, hC_pos]
  have hsmall_n : 2 * C ^ 2 * Real.exp (-a * (n : ℝ)) ≤ 1 := by linarith
  have hR0_contr : K_lip * R₀ ≤ 1 / 2 := by
    calc K_lip * R₀ ≤ K_lip * (1 / (2 * K_lip)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hKlip_pos.le
      _ = 1 / 2 := by field_simp [hKlip_pos.ne']
  have hR0_nl : M_nl_out * R₀ ≤ 1 / 32 := by
    calc M_nl_out * R₀ ≤ M_nl_out * (1 / (32 * M_nl_out)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hMnl_pos.le
      _ = 1 / 32 := by field_simp [hMnl_pos.ne']
  have hop_diff : ∀ (p q : ℝ × ℝ) (u v : Fin (n + 1) → ℝ × ℝ),
      wNorm n α u ≤ R₀ → wNorm n α v ≤ R₀ →
      wNorm n α (closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 u -
        closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n q.1 q.2 v) ≤
        (1 / 2 : ℝ) * wNorm n α (u - v) + C_hom * max |p.1 - q.1| |p.2 - q.2| :=
    fun p q u v hu hv => closingOp_wNorm_diff_le hχ hC hR₀_pos h0 hn huEn_ge hsmall_n hR0_contr p q hu hv
  have hbase_fix : closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n 0 (uCoord E₀ Y₀ Δ) 0 = 0 := by
    funext j
    unfold closingOp closingLinear closingCoeffC
    have hb0 : closingNonlinB A d i₀.val z_lift n 0 = fun _ => 0 := funext (closingNonlinB_zero A d i₀.val z_lift n)
    rw [hb0, greenSumS_zero, greenSumU_zero, greenSumS_zero]
    simp only [sub_self, zero_sub, zero_mul, sub_zero, zero_smul, add_zero]
    unfold uCoord det2; simp
  have huΔ_le : |uCoord E₀ Y₀ Δ| ≤ r₀ :=
    (abs_uCoord_le hC_pos hY₀1 hdet0_lo Δ).trans
      ((mul_le_mul_of_nonneg_left hΔ_le (by positivity)).trans h2Cρ)
  have hmaps : ∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ →
      ∀ v, wNorm n α v ≤ R₀ →
        wNorm n α (closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 v) ≤ R₀ := by
    intro p hp1 hp2 v hv
    have hdiff := hop_diff p (0, uCoord E₀ Y₀ Δ) v 0 hv (by rw [wNorm_zero]; exact hR₀_pos.le)
    rw [hbase_fix, sub_zero, sub_zero, sub_zero] at hdiff
    have hmax : max |p.1| |p.2 - uCoord E₀ Y₀ Δ| ≤ 2 * r₀ :=
      max_le (by linarith) ((abs_sub _ _).trans (by linarith))
    have hCh : C_hom * (2 * r₀) ≤ R₀ / 2 := by
      dsimp only [r₀]
      rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity : 0 < 4 * (C_hom + 2 * C * C_hom + 1)) two_pos]
      have hpos1 : 0 ≤ 2 * C * C_hom + 1 := by nlinarith only [hC_pos, hChom_pos]
      nlinarith only [hR₀_pos, hpos1]
    calc wNorm n α (closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 v)
        ≤ (1 / 2 : ℝ) * wNorm n α v + C_hom * max |p.1| |p.2 - uCoord E₀ Y₀ Δ| := hdiff
      _ ≤ (1 / 2 : ℝ) * R₀ + C_hom * (2 * r₀) :=
          add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) (mul_le_mul_of_nonneg_left hmax hChom_pos.le)
      _ ≤ R₀ / 2 + R₀ / 2 := by linarith
      _ = R₀ := by ring
  have hex : ∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ →
      ∃! v : Fin (n + 1) → ℝ × ℝ, wNorm n α v ≤ R₀ ∧
        closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 v = v := fun p hp1 hp2 =>
    wNorm_banach_fixedPoint hα_pos.le hR₀_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (hmaps p hp1 hp2) (fun u v hu hv => by simpa using hop_diff p p u v hu hv)
  let branch : ℝ × ℝ → Fin (n + 1) → ℝ × ℝ := fun p =>
    if h : |p.1| ≤ r₀ ∧ |p.2| ≤ r₀ then Classical.choose (hex p h.1 h.2) else 0
  have hbr_spec : ∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ →
      wNorm n α (branch p) ≤ R₀ ∧
      closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 (branch p) = branch p := fun p hp1 hp2 => by
    dsimp only [branch]; simp only [hp1, hp2, and_self, dite_true]
    exact (Classical.choose_spec (hex p hp1 hp2)).1
  have hbr_uniq : ∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → ∀ v,
      wNorm n α v ≤ R₀ → closingOp A d i₀.val z_lift E₀ Y₀ E_n Δ n p.1 p.2 v = v →
      v = branch p := fun p hp1 hp2 v hv hfix => by
    dsimp only [branch]; simp only [hp1, hp2, and_self, dite_true]
    exact (Classical.choose_spec (hex p hp1 hp2)).2 v ⟨hv, hfix⟩
  have hbr_base : branch (0, uCoord E₀ Y₀ Δ) = 0 :=
    (hbr_uniq (0, uCoord E₀ Y₀ Δ) (by simp [hr₀_pos.le]) huΔ_le 0 (by rw [wNorm_zero]; exact hR₀_pos.le) hbase_fix).symm
  have hbr_lip_out : ∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
      wNorm n α (branch p - branch q) ≤ C_out * max |p.1 - q.1| |p.2 - q.2| := by
    intro p q hp1 hp2 hq1 hq2
    obtain ⟨hpb, hpfix⟩ := hbr_spec p hp1 hp2
    obtain ⟨hqb, hqfix⟩ := hbr_spec q hq1 hq2
    have hdiff := hop_diff p q (branch p) (branch q) hpb hqb
    rw [hpfix, hqfix] at hdiff
    have h2 : wNorm n α (branch p - branch q) ≤ 2 * C_hom * max |p.1 - q.1| |p.2 - q.2| := by
      linarith only [hdiff]
    have hcoeff : 2 * C_hom ≤ C_out := by dsimp only [C_out]; nlinarith only [hC_pos, hChom_pos]
    exact h2.trans (mul_le_mul_of_nonneg_right hcoeff (le_trans (abs_nonneg _) (le_max_left _ _)))
  let Q : ℝ × ℝ → ℝ × ℝ := fun p =>
    (uCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩),
     sCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ))
  have hQ_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
      max |(Q p).1 - (Q q).1| |(Q p).2 - (Q q).2| ≤ (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2| := by
    intro p q hp1 hp2 hq1 hq2
    obtain ⟨hpb, hpfix⟩ := hbr_spec p hp1 hp2
    obtain ⟨hqb, hqfix⟩ := hbr_spec q hq1 hq2
    exact closingQ_lip_le hχ hC hR₀_pos hCout_pos h0 hn huEn_ge hsEn_small hexp_small hR0_nl
      hpb hqb hpfix hqfix (hbr_lip_out p q hp1 hp2 hq1 hq2)
  have hQ0 : max |(Q (0, 0)).1| |(Q (0, 0)).2| ≤ C_out * norm2 Δ := by
    have hQbase : Q (0, uCoord E₀ Y₀ Δ) = (0, sCoord E₀ Y₀ Δ) := by
      dsimp only [Q]; rw [hbr_base]; simp only [Pi.zero_apply, zero_add]
      ext
      · unfold uCoord det2; simp
      · rfl
    have hlip0 := hQ_lip (0, 0) (0, uCoord E₀ Y₀ Δ)
      (by simp [hr₀_pos.le]) (by simp [hr₀_pos.le]) (by simp [hr₀_pos.le]) huΔ_le
    rw [hQbase] at hlip0
    have hmax0 : max |(0 : ℝ) - 0| |(0 : ℝ) - uCoord E₀ Y₀ Δ| = |uCoord E₀ Y₀ Δ| := by
      simp only [sub_self, abs_zero, zero_sub, abs_neg]
      exact max_eq_right (abs_nonneg _)
    rw [hmax0] at hlip0
    have hu_le : |uCoord E₀ Y₀ Δ| ≤ 2 * C * norm2 Δ := abs_uCoord_le hC_pos hY₀1 hdet0_lo Δ
    have hs_le : |sCoord E₀ Y₀ Δ| ≤ 2 * C * norm2 Δ := abs_sCoord_le hC_pos hE₀1 hdet0_lo Δ
    have h1 : |(Q (0, 0)).1| ≤ (1 / 8 : ℝ) * (2 * C * norm2 Δ) := by
      have := (le_max_left _ _).trans hlip0
      simp only [sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left hu_le (by norm_num))
    have h2 : |(Q (0, 0)).2| ≤ (1 / 8 : ℝ) * (2 * C * norm2 Δ) + 2 * C * norm2 Δ := by
      have := (le_max_right _ _).trans hlip0
      have htri : |(Q (0, 0)).2| ≤ |(Q (0, 0)).2 - sCoord E₀ Y₀ Δ| + |sCoord E₀ Y₀ Δ| := by
        simpa [sub_add_cancel] using abs_add_le ((Q (0, 0)).2 - sCoord E₀ Y₀ Δ) (sCoord E₀ Y₀ Δ)
      linarith [mul_le_mul_of_nonneg_left hu_le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have hC_out_ge : (1 / 8 : ℝ) * (2 * C) + 2 * C ≤ C_out := by
      dsimp only [C_out, C_hom]; nlinarith [hC_pos]
    refine max_le ?_ ?_
    · calc |(Q (0, 0)).1| ≤ ((1 / 8 : ℝ) * (2 * C)) * norm2 Δ := by linarith
        _ ≤ C_out * norm2 Δ := mul_le_mul_of_nonneg_right (by linarith) (norm2_nonneg' Δ)
    · calc |(Q (0, 0)).2| ≤ ((1 / 8 : ℝ) * (2 * C) + 2 * C) * norm2 Δ := by linarith
        _ ≤ C_out * norm2 Δ := mul_le_mul_of_nonneg_right hC_out_ge (norm2_nonneg' Δ)
  refine ⟨branch, fun p hp1 hp2 => ?_, hbr_base, hbr_lip_out, hQ0, hQ_lip⟩
  obtain ⟨hb, hfix⟩ := hbr_spec p hp1 hp2
  refine ⟨hb, hfix, closingOp_fixedPoint_orbit hdet0_ne hfix, ?_, ?_⟩
  · rw [← hfix]; exact closingLinear_sCoord_zero hχ hC h0 hn _ p.1 p.2
  · rw [← hfix]; exact closingLinear_uCoord_end huEn_pos.ne' _ p.1 p.2

end SmallParameterStandardMap.Rigidity.R10
