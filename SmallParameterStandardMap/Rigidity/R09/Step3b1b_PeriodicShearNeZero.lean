module

public import SmallParameterStandardMap.Rigidity.R09.Step3b1a_TaylorAndCurveShift
public import SmallParameterStandardMap.Rigidity.R08
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3b1b): Nonvanishing of Periodic Shear Sum Outside `D_exc_2_R08`
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24

/-! ### 3. Main theorem: `periodic_sum_shearObs_ne_zero` -/

lemma periodic_sum_shearObs_ne_zero {γ A : ℝ} (hγ : 1 < γ)
    {d : SineSchedule} (hd : d = SineSchedule.constant ∨ d = SineSchedule.alternating γ)
    (hA : 0 < A) (hnot : A ∉ D_exc_2_R08 γ hγ)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {p : Fin d.period × RadianTorus} {n : ℕ} (hn : 0 < n) (hn_per : d.period ∣ n)
    (hp_per : (scheduleMap A d)^[n] p = p)
    (hp_reg : p ∈ scheduleRegSet A d)
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p n).trace|) :
    ∑ j ∈ Finset.range n, shearObs B A d ((scheduleMap A d)^[j] p) ≠ 0 := by
  intro hsum0
  set M_n := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p n
  set tr := M_n.trace
  have htr_gt : 2 < |tr| := hhyp
  have hdisc_pos : 0 < tr ^ 2 - 4 := by
    have h4 : 4 < |tr| ^ 2 := by nlinarith only [htr_gt]
    rw [sq_abs] at h4; linarith only [h4]
  set s := Real.sqrt (tr ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = tr ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  set lam : ℝ := if 0 ≤ tr then (tr - s) / 2 else (tr + s) / 2
  have hlam_quad : lam ^ 2 - tr * lam + 1 = 0 := by dsimp only [lam]; split_ifs <;> nlinarith only [hs_sq]
  have hlam_ne : lam ≠ 0 := fun h0 => by rw [h0] at hlam_quad; norm_num at hlam_quad
  have hlam_tr : lam + lam⁻¹ = tr := by field_simp [hlam_ne]; linarith only [hlam_quad]
  have hlam_lt : |lam| < 1 := by
    dsimp only [lam]; split_ifs with htr0
    · have htr2 : 2 < tr := by rwa [abs_of_nonneg htr0] at htr_gt
      have hs_lt : s < tr := by nlinarith only [hs_sq, hs_pos, htr2]
      have hs_gt : tr - 2 < s := by nlinarith only [hs_sq, hs_pos, htr2]
      rw [abs_of_pos (by linarith only [hs_lt])]; linarith only [hs_gt]
    · have htr_neg : tr < -2 := by have := abs_of_neg (lt_of_not_ge htr0); linarith only [this, htr_gt]
      have hs_lt : s < -tr := by nlinarith only [hs_sq, hs_pos, htr_neg]
      have hs_gt : -tr - 2 < s := by nlinarith only [hs_sq, hs_pos, htr_neg]
      rw [abs_of_neg (by linarith only [hs_lt])]; linarith only [hs_gt]
  set z_lift := torusCanonLift p.2
  have hz_lift : radianLiftProj z_lift = p.2 := radianLiftProj_torusCanonLift p.2
  have hp_reg' := hp_reg
  obtain ⟨E₀, Y₀, χ₀, hreg₀⟩ := hp_reg'
  have hsel := scheduleSel_spec_of_regular hreg₀
  obtain ⟨hbr, hreg, _⟩ := hsel.2.2.2.2.2.2 B.det hB
  set E := scheduleESel A d B.det p; set Y := scheduleYSel A d p; set χ := scheduleChiSel A d p
  let C := mkCanonicalCurve hA hB hz_lift hreg hbr
  have hdet_M_n : M_n.det = 1 := by
    have hstep : M_n = cocycleStep A d p 0 (n : ℤ) := by dsimp only [M_n]; simp [cocycleStep, orbitAt_zero]
    rw [hstep]; exact cocycleStep_det_one A d p 0 (n : ℤ)
  have hY_ne : Y ≠ 0 := fun h0 => by
    have h1 : normSq2 Y = 1 := normSq2_scheduleYSel A d p
    rw [h0] at h1; simp [normSq2] at h1
  have hMn_Y : matApp M_n Y = lam • Y := by
    have hcol : det2 (matApp M_n Y) Y = 0 := by
      have h1 := cocycleStep_unitS_collinear hp_reg 0 (n : ℤ)
      rw [orbitAt_zero, orbitAt_nat, hp_per,
        show cocycleStep A d p 0 (n : ℤ) = M_n by dsimp only [M_n]; simp [cocycleStep, orbitAt_zero]] at h1
      have hsu := scheduleSel_spec_of_regular (Classical.choose_spec (unitU_unitS_spec hp_reg).2.2.2)
      have hs_ne : unitS A d p ≠ 0 := fun h0 => by
        have := (unitU_unitS_spec hp_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
      obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hs_ne hsu.2.1
      change det2 (matApp M_n (scheduleYSel A d p)) (scheduleYSel A d p) = 0
      rw [hc, matApp_smul]; unfold det2 at h1 ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination c ^ 2 * h1
    obtain ⟨μ, hμ⟩ := exists_smul_of_det2_zero hY_ne hcol
    have hCH : μ ^ 2 - tr * μ + 1 = 0 := by
      have hM2 : matApp (M_n * M_n) Y = (μ ^ 2) • Y := by rw [matApp_mul_eq', hμ, matApp_smul, hμ, smul_smul, sq]
      have hCH_mat : M_n * M_n - tr • (1 : Matrix (Fin 2) (Fin 2) ℝ) * M_n + 1 = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [tr, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at hdet_M_n ⊢ <;>
          nlinarith only [hdet_M_n]
      have happ : matApp (M_n * M_n - tr • (1 : Matrix (Fin 2) (Fin 2) ℝ) * M_n + 1) Y = 0 := by rw [hCH_mat]; simp [matApp]
      have heval : matApp (M_n * M_n - tr • (1 : Matrix (Fin 2) (Fin 2) ℝ) * M_n + 1) Y = (μ ^ 2 - tr * μ + 1) • Y := by
        have hlin : ∀ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), matApp (P + Q) v = matApp P v + matApp Q v :=
          fun P Q v => by ext <;> simp [matApp] <;> ring
        have hsub : ∀ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), matApp (P - Q) v = matApp P v - matApp Q v :=
          fun P Q v => by ext <;> simp [matApp] <;> ring
        rw [hlin, hsub, hM2, Matrix.smul_mul, Matrix.one_mul,
          show matApp (tr • M_n) Y = tr • matApp M_n Y by ext <;> simp [matApp] <;> ring,
          hμ, smul_smul, matApp_one]
        ext <;> simp <;> ring
      rw [heval] at happ; exact (smul_eq_zero.mp happ).resolve_right hY_ne
    have hμ_lt : |μ| < 1 := by
      have hkn : ∀ k : ℕ, (scheduleMap A d)^[k * n] p = p := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp_per, ih]
      have hpow : ∀ k : ℕ, matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p (k * n)) Y = (μ ^ k) • Y := fun k => by
        induction k with
        | zero => simp [cocycleProdGen, matApp]
        | succ k ih =>
          rw [Nat.succ_mul, cocycleProdGen_add, hkn k, matApp_mul_eq', ih, matApp_smul, hμ, smul_smul, pow_succ]
      have hsub : Tendsto (fun k : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p (k * n)) Y)) / ((k * n : ℕ) : ℝ))
          atTop (𝓝 (-χ)) := hreg.2.2.2.1.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by nlinarith only [hk, hn]⟩)
      have hμ_ne : μ ≠ 0 := fun h0 => by rw [h0] at hCH; norm_num at hCH
      have hY_n : norm2 Y = 1 := by unfold norm2; rw [normSq2_scheduleYSel, Real.sqrt_one]
      have hconst : ∀ᶠ k : ℕ in atTop,
          Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p (k * n)) Y)) / ((k * n : ℕ) : ℝ) =
          Real.log |μ| / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [hpow k, norm2_smul', hY_n, mul_one, abs_pow, Real.log_pow, Nat.cast_mul]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0]
      have heq := tendsto_nhds_unique (hsub.congr' hconst) tendsto_const_nhds
      have hlog_neg : Real.log |μ| < 0 := by
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hχ_pos : 0 < χ := hreg.1
        have : Real.log |μ| = -χ * (n : ℝ) := by field_simp [hn_pos_r.ne'] at heq; linarith only [heq]
        nlinarith only [this, hχ_pos, hn_pos_r]
      exact (Real.log_lt_iff_lt_exp (abs_pos.mpr hμ_ne)).mp hlog_neg |>.trans_eq Real.exp_zero
    have hμ_eq : μ = lam := by
      have hfac : (μ - lam) * (μ - lam⁻¹) = 0 := by
        have : μ ^ 2 - (lam + lam⁻¹) * μ + 1 = 0 := by rw [hlam_tr]; exact hCH
        have h1 : (μ - lam) * (μ - lam⁻¹) = μ ^ 2 - (lam + lam⁻¹) * μ + lam * lam⁻¹ := by ring
        rw [h1, mul_inv_cancel₀ hlam_ne]; exact this
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith only [h1]
      · exfalso; have h2' : μ = lam⁻¹ := by linarith only [h2]
        rw [h2', abs_inv] at hμ_lt
        have := (inv_lt_iff_one_lt_mul₀ (abs_pos.mpr hlam_ne)).mp hμ_lt
        linarith only [this, hlam_lt]
    rw [hμ, hμ_eq]
  -- Periodic rescaling identity `C.Γ n t = z_n + (C.Γ 0 (lam * t) - z_lift)` via `canonicalCurve_shift_nat`:
  set z_n := scheduleLiftIter A d p.1.val n z_lift
  have hzn_proj : radianLiftProj z_n = p.2 := by
    have h1 := scheduleMap_iter_lift A d p.1 z_lift n
    have hp_eq : p = (p.1, radianLiftProj z_lift) := Prod.ext rfl hz_lift.symm
    rw [← hp_eq, hp_per] at h1; exact (congrArg Prod.snd h1).symm
  have hMn_lift : scheduleLiftDerivIter A d p.1.val n z_lift = M_n := scheduleLiftDerivIter_eq_cocycleProdGen hz_lift n
  have hreg_n : IsScheduleRegular A d p (matApp M_n E) (matApp M_n Y) χ := by
    simpa [hp_per] using isScheduleRegular_push_nat hreg n
  have hbr_n : B.det * det2 (matApp M_n E) (matApp M_n Y) = 1 := by rw [det2_matApp, hdet_M_n, one_mul]; exact hbr
  have hC_n_sc : ∀ t : ℝ, C.Γ (n : ℤ) t = z_n + (C.Γ 0 (lam * t) - z_lift) := by
    let C_n_raw := canonicalCurve_shift_nat C n
    let C_n : CanonicalStableCurve A d p.1.val z_n (matApp M_n E) (matApp M_n Y) B.det :=
      { Γ := C_n_raw.Γ, analytic := C_n_raw.analytic, base := C_n_raw.base,
        vel0 := by simpa [hMn_lift] using C_n_raw.vel0,
        transport := fun i t => by simpa [hp_per] using C_n_raw.transport i t,
        decay := fun t => by simpa [hp_per] using C_n_raw.decay t,
        normalization := fun t => by simpa [hp_per, hMn_lift] using C_n_raw.normalization t }
    obtain ⟨b, _, hb_Y, hΓ_sc, _⟩ := radianLiftProj_canonicalCurve_eq_scale hA hB hz_lift hreg hbr C
      hB hzn_proj hreg_n hbr_n C_n
    have hb_eq : b = lam := by
      have h0 : (b - lam) • Y = 0 := by rw [sub_smul, ← hb_Y, hMn_Y, sub_self]
      linarith only [(smul_eq_zero.mp h0).resolve_right hY_ne]
    intro t; simpa [C_n, C_n_raw, canonicalCurve_shift_nat, zero_add, hb_eq] using hΓ_sc t
  -- Derivatives & analyticity of `curveShearStep B C j` and `U(t) := ∑ j < n, curveShearStep B C j t`:
  have hstep_ident : ∀ j : ℕ,
      AnalyticAt ℝ (curveShearStep B C j) 0 ∧
      iteratedDeriv 2 (curveShearStep B C j) 0 / 2 = shearObs B A d ((scheduleMap A d)^[j] p) := fun j => by
    set pj := (scheduleMap A d)^[j] p
    set zj := scheduleLiftIter A d p.1.val j z_lift
    set Mj := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j
    have hMj_lift : scheduleLiftDerivIter A d p.1.val j z_lift = Mj := scheduleLiftDerivIter_eq_cocycleProdGen hz_lift j
    have hzj_proj : radianLiftProj zj = pj.2 := by
      have h1 := scheduleMap_iter_lift A d p.1 z_lift j
      have hp_eq : p = (p.1, radianLiftProj z_lift) := Prod.ext rfl hz_lift.symm
      rw [← hp_eq] at h1; exact (congrArg Prod.snd h1).symm
    have hreg_j := isScheduleRegular_push_nat hreg j
    have hMj_det : Mj.det = 1 := by
      have hstep : Mj = cocycleStep A d p 0 (j : ℤ) := by dsimp only [Mj]; simp [cocycleStep, orbitAt_zero]
      rw [hstep]; exact cocycleStep_det_one A d p 0 (j : ℤ)
    have hbr_j : B.det * det2 (matApp Mj E) (matApp Mj Y) = 1 := by rw [det2_matApp, hMj_det, one_mul]; exact hbr
    let Cj_raw := canonicalCurve_shift_nat C j
    let Cj : CanonicalStableCurve A d pj.1.val zj (matApp Mj E) (matApp Mj Y) B.det :=
      { Γ := Cj_raw.Γ, analytic := Cj_raw.analytic, base := Cj_raw.base,
        vel0 := by simpa [hMj_lift] using Cj_raw.vel0,
        transport := Cj_raw.transport, decay := Cj_raw.decay,
        normalization := fun t => by simpa [hMj_lift] using Cj_raw.normalization t }
    have hsh_eq : curveShearStep B C j = curveShearStep B Cj 0 := funext fun t => by
      unfold curveShearStep curveCompSeq
      simp only [Nat.cast_zero, zero_add, add_zero, Cj, Cj_raw, canonicalCurve_shift_nat]
      have hent : d.entry ((p.1.val : ℤ) + (j : ℤ)).natAbs = d.entry (pj.1.val : ℤ).natAbs := by
        have hmod : pj.1.val = (p.1.val + j) % d.period := by
          have h1 := scheduleMap_iter_lift A d p.1 z_lift j
          have hp_eq : p = (p.1, radianLiftProj z_lift) := Prod.ext rfl hz_lift.symm
          dsimp only [pj]; rw [hp_eq, h1]
        rw [hmod]
        cases d with
        | constant => simp [SineSchedule.entry]
        | alternating γ =>
          simp only [SineSchedule.entry, SineSchedule.period]
          have : ((p.1.val : ℤ) + (j : ℤ)).natAbs = p.1.val + j := by omega
          simp only [this, Int.natAbs_natCast, Nat.mod_mod]
      have h1 : (1 : ℤ) + (j : ℤ) = (j : ℤ) + 1 := by ring
      rw [h1]; unfold scheduleLiftDeriv; rw [hent]
    rw [hsh_eq]
    have hobs := shearObs_eq_half_secondDeriv hA hB hzj_proj hreg_j hbr_j Cj
    refine ⟨?_, hobs.symm⟩
    -- Analyticity of `curveShearStep B Cj 0` at `0` (rational in analytic functions with nonzero denom at 0):
    have ha0 : AnalyticAt ℝ (fun t => deriv (Cj.Γ 0) t) 0 := (Cj.analytic 0 0 trivial).deriv
    have ha1 : AnalyticAt ℝ (fun t => deriv (Cj.Γ 1) t) 0 := (Cj.analytic 1 0 trivial).deriv
    have hfc_ana : ∀ {g : ℝ → ℝ × ℝ}, AnalyticAt ℝ g 0 → g 0 ≠ 0 → AnalyticAt ℝ (fun t => frameComp B (g t)) 0 :=
      fun {g} hg hg0 => by
        have hg1 : AnalyticAt ℝ (fun t => (g t).1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hg
        have hg2 : AnalyticAt ℝ (fun t => (g t).2) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hg
        have hw1 : AnalyticAt ℝ (fun t => (matApp B (g t)).1) 0 := (analyticAt_const.mul hg1).add (analyticAt_const.mul hg2)
        have hw2 : AnalyticAt ℝ (fun t => (matApp B (g t)).2) 0 := (analyticAt_const.mul hg1).add (analyticAt_const.mul hg2)
        have hden : AnalyticAt ℝ (fun t => normSq2 (matApp B (g t))) 0 := (hw1.pow 2).add (hw2.pow 2)
        have hBg0 : matApp B (g 0) ≠ 0 := fun h0 => hg0 (by rw [← matApp_inv_matApp hB (g 0), h0]; simp [matApp])
        have hden0 : normSq2 (matApp B (g 0)) ≠ 0 := (normSq2_pos_of_ne_zero hBg0).ne'
        have he1 : AnalyticAt ℝ (fun t => (eucComp (matApp B (g t))).1) 0 := hw2.div hden hden0
        have he2 : AnalyticAt ℝ (fun t => (eucComp (matApp B (g t))).2) 0 := hw1.neg.div hden hden0
        have hf1 : AnalyticAt ℝ (fun t => (frameComp B (g t)).1) 0 := (analyticAt_const.mul he1).add (analyticAt_const.mul he2)
        have hf2 : AnalyticAt ℝ (fun t => (frameComp B (g t)).2) 0 := (analyticAt_const.mul he1).add (analyticAt_const.mul he2)
        exact hf1.prod hf2
    have hY0_ne : deriv (Cj.Γ 0) 0 ≠ 0 := by rw [Cj.vel0]; intro h0; rw [h0] at hbr_j; simp [det2] at hbr_j
    have hY1_ne : deriv (Cj.Γ 1) 0 ≠ 0 := by
      have h1 := (canonicalCurve_deriv_iter Cj 1 0).2
      push_cast at h1; rw [Cj.vel0] at h1
      have hdet1 : (scheduleLiftDerivIter A d pj.1.val 1 (Cj.Γ 0 0)).det = 1 := by
        simp [scheduleLiftDerivIter, scheduleLiftDeriv, Matrix.det_fin_two]
      intro h0; rw [h0] at h1
      have h2 := det2_matApp (scheduleLiftDerivIter A d pj.1.val 1 (Cj.Γ 0 0)) (matApp Mj E) (matApp Mj Y)
      rw [← h1, hdet1, one_mul, show det2 (matApp (scheduleLiftDerivIter A d pj.1.val 1 (Cj.Γ 0 0)) (matApp Mj E)) 0 = 0 by simp [det2]] at h2
      rw [← h2, mul_zero] at hbr_j; norm_num at hbr_j
    have hD0_ana := hfc_ana ha0 hY0_ne
    have hD1_ana := hfc_ana ha1 hY1_ne
    have hcos_ana : AnalyticAt ℝ (fun t => Real.cos (Cj.Γ 0 t).1) 0 :=
      (Real.analyticAt_cos).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (Cj.analytic 0 0 trivial))
    have hD0_1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hD0_ana
    have hD0_2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hD0_ana
    have hD1_1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hD1_ana
    have hD1_2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hD1_ana
    have hM_1 : AnalyticAt ℝ (fun t => (2 + A * d.entry (pj.1.val : ℤ).natAbs * Real.cos (Cj.Γ 0 t).1) * (curveCompSeq B Cj 0 t).1 -
        (curveCompSeq B Cj 0 t).2) 0 :=
      ((analyticAt_const.add (analyticAt_const.mul hcos_ana)).mul hD0_1).sub hD0_2
    have hdet_ana : AnalyticAt ℝ (fun t => B.det * ((curveCompSeq B Cj 1 t).1 * (curveCompSeq B Cj 0 t).1 -
        (curveCompSeq B Cj 1 t).2 * ((2 + A * d.entry (pj.1.val : ℤ).natAbs * Real.cos (Cj.Γ 0 t).1) *
          (curveCompSeq B Cj 0 t).1 - (curveCompSeq B Cj 0 t).2))) 0 :=
      analyticAt_const.mul ((hD1_1.mul hD0_1).sub (hD1_2.mul hM_1))
    exact hdet_ana.congr (Eventually.of_forall fun t => by
      unfold curveShearStep scheduleLiftDeriv det2 matApp
      simp only [Nat.cast_zero, zero_add, add_zero, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring)
  -- Define `U(t) := ∑ j ∈ Finset.range n, curveShearStep B C j t`, solve degree-1 gauge `h(t)`, construct `W(t)`:
  let U : ℝ → ℝ := fun t => ∑ j ∈ Finset.range n, curveShearStep B C j t
  have hU_ana : AnalyticAt ℝ U 0 := by
    have hrec : ∀ s : Finset ℕ, AnalyticAt ℝ (fun t => ∑ j ∈ s, curveShearStep B C j t) 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | insert a s ha ih =>
        have heq : (fun t => ∑ j ∈ insert a s, curveShearStep B C j t) =
            fun t => curveShearStep B C a t + ∑ j ∈ s, curveShearStep B C j t :=
          funext fun t => Finset.sum_insert ha
        rw [heq]; exact (hstep_ident a).1.add ih
    exact hrec (Finset.range n)
  have hU_d2_zero : iteratedDeriv 2 U 0 / 2 = 0 := by
    have hsum_d2 : ∀ s : Finset ℕ, iteratedDeriv 2 (fun t => ∑ j ∈ s, curveShearStep B C j t) 0 =
        ∑ j ∈ s, iteratedDeriv 2 (curveShearStep B C j) 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [iteratedDeriv_succ]
      | insert a s ha ih =>
        have heq : (fun t => ∑ j ∈ insert a s, curveShearStep B C j t) =
            fun t => curveShearStep B C a t + ∑ j ∈ s, curveShearStep B C j t :=
          funext fun t => Finset.sum_insert ha
        have hJa := (hstep_ident a).1
        have hs_ana : AnalyticAt ℝ (fun t => ∑ j ∈ s, curveShearStep B C j t) 0 := by
          clear ih ha heq; induction s using Finset.induction_on with
          | empty => simpa using analyticAt_const
          | insert b t hb iht =>
            have : (fun x => ∑ j ∈ insert b t, curveShearStep B C j x) =
                fun x => curveShearStep B C b x + ∑ j ∈ t, curveShearStep B C j x :=
              funext fun x => Finset.sum_insert hb
            rw [this]; exact (hstep_ident b).1.add iht
        have hJ_a : HasJet2 (curveShearStep B C a) ⟨_, _, iteratedDeriv 2 (curveShearStep B C a) 0 / 2⟩ :=
          ⟨hJa.eventually_analyticAt.mono fun _ h => h.differentiableAt, hJa.deriv.differentiableAt, rfl, rfl, rfl⟩
        have hJ_s : HasJet2 (fun t => ∑ j ∈ s, curveShearStep B C j t)
            ⟨_, _, iteratedDeriv 2 (fun t => ∑ j ∈ s, curveShearStep B C j t) 0 / 2⟩ :=
          ⟨hs_ana.eventually_analyticAt.mono fun _ h => h.differentiableAt, hs_ana.deriv.differentiableAt, rfl, rfl, rfl⟩
        have hadd := (hasJet2_add hJ_a hJ_s).2.2.2.2
        rw [heq, Finset.sum_insert ha, ← ih]; dsimp only [Jet2.add] at hadd; linarith only [hadd]
    rw [show U = fun t => ∑ j ∈ Finset.range n, curveShearStep B C j t from rfl, hsum_d2 (Finset.range n), Finset.sum_div]
    calc ∑ j ∈ Finset.range n, iteratedDeriv 2 (curveShearStep B C j) 0 / 2
        = ∑ j ∈ Finset.range n, shearObs B A d ((scheduleMap A d)^[j] p) :=
          Finset.sum_congr rfl fun j _ => (hstep_ident j).2
      _ = 0 := hsum0
  have hlam_sub_inv_ne : lam - lam⁻¹ ≠ 0 := by
    intro h0
    have hsq : lam ^ 2 = 1 := by
      have : lam = lam⁻¹ := by linarith only [h0]
      calc lam ^ 2 = lam * lam := sq lam
        _ = lam * lam⁻¹ := by rw [← this]
        _ = 1 := mul_inv_cancel₀ hlam_ne
    have : |lam| ^ 2 = 1 := by rwa [sq_abs]
    nlinarith only [this, hlam_lt, abs_nonneg lam]
  have hlam_sub_one_ne : lam - 1 ≠ 0 := fun h0 => by
    have : lam = 1 := by linarith only [h0]
    rw [this, abs_one] at hlam_lt; linarith only [hlam_lt]
  set h₀ : ℝ := -(lam * U 0) / (lam - lam⁻¹)
  set h₁ : ℝ := -(lam * deriv U 0) / (lam - 1)
  let h : ℝ → ℝ := fun t => h₀ + h₁ * t
  let R : ℝ → ℝ := fun t => lam * U t + lam * h t - lam⁻¹ * h (lam * t)
  have hR_ana : AnalyticAt ℝ R 0 :=
    ((analyticAt_const.mul hU_ana).add (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))).sub
      (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul analyticAt_id))))
  have hR_O3 : ∃ C_R : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), |R t| ≤ C_R * |t| ^ 3 := by
    obtain ⟨C_R, hCR⟩ := analyticAt_taylor2_O3 hR_ana
    have hR0 : R 0 = 0 := by
      have h1 : (lam - lam⁻¹) * h₀ = -(lam * U 0) := by dsimp only [h₀]; exact mul_div_cancel₀ _ hlam_sub_inv_ne
      have h2 : R 0 = lam * U 0 + (lam - lam⁻¹) * h₀ := by simp only [R, h, mul_zero, add_zero]; ring
      linarith only [h1, h2]
    have hR_eq : R = fun t => lam * U t + ((lam - lam⁻¹) * h₀ + (lam - 1) * h₁ * t) := funext fun t => by
      dsimp only [R, h]; field_simp [hlam_ne]; ring
    have hR1 : deriv R 0 = 0 := by
      rw [hR_eq]
      have hdU := hU_ana.differentiableAt.hasDerivAt
      have hdp : HasDerivAt (fun t : ℝ => (lam - lam⁻¹) * h₀ + (lam - 1) * h₁ * t) ((lam - 1) * h₁) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((lam - 1) * h₁)).const_add ((lam - lam⁻¹) * h₀)
      have hd := ((hdU.const_mul lam).add hdp).deriv
      change deriv (fun t => lam * U t + ((lam - lam⁻¹) * h₀ + (lam - 1) * h₁ * t)) 0 = _ at hd
      rw [hd]; dsimp only [h₁]; field_simp [hlam_sub_one_ne]; ring
    have hR2 : iteratedDeriv 2 R 0 / 2 = 0 := by
      rw [hR_eq]
      have hJU : HasJet2 U ⟨U 0, deriv U 0, iteratedDeriv 2 U 0 / 2⟩ :=
        ⟨hU_ana.eventually_analyticAt.mono fun _ h => h.differentiableAt, hU_ana.deriv.differentiableAt, rfl, rfl, rfl⟩
      have hJ_lin : HasJet2 (fun t : ℝ => (lam - lam⁻¹) * h₀ + (lam - 1) * h₁ * t) ⟨(lam - lam⁻¹) * h₀, (lam - 1) * h₁, 0⟩ := by
        refine ⟨Eventually.of_forall fun t => (((differentiableAt_id).const_mul _).const_add _), ?_, by simp, ?_, ?_⟩
        · have heq : deriv (fun t : ℝ => (lam - lam⁻¹) * h₀ + (lam - 1) * h₁ * t) = fun _ => (lam - 1) * h₁ :=
            funext fun t => by simp
          rw [heq]; exact differentiableAt_const _
        · simp
        · have heq : deriv (fun t : ℝ => (lam - lam⁻¹) * h₀ + (lam - 1) * h₁ * t) = fun _ => (lam - 1) * h₁ :=
            funext fun t => by simp
          rw [iteratedDeriv_succ, iteratedDeriv_one, heq, deriv_const, zero_div]
      have hJ_sum := (hasJet2_add (hasJet2_smul lam hJU) hJ_lin).2.2.2.2
      dsimp only [Jet2.add, Jet2.smul] at hJ_sum; rw [hJ_sum, hU_d2_zero]; ring
    refine ⟨C_R, ?_⟩
    filter_upwards [hCR] with t ht; simpa only [hR0, hR1, hR2, mul_zero, add_zero, sub_zero] using ht
  -- Build smooth transverse vector field `W(t) := B.det • (D_0(t) + h(t) • Y_0(t))` and check `hdet`, `hO1`, `hO2`:
  let W : ℝ → ℝ × ℝ := fun t => B.det • (curveCompSeq B C 0 t + h t • deriv (C.Γ 0) t)
  have hY0_ana : AnalyticAt ℝ (deriv (C.Γ 0)) 0 := (C.analytic 0 0 trivial).deriv
  have hD0_ana : AnalyticAt ℝ (curveCompSeq B C 0) 0 := by
    have hg1 : AnalyticAt ℝ (fun t => (deriv (C.Γ 0) t).1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hY0_ana
    have hg2 : AnalyticAt ℝ (fun t => (deriv (C.Γ 0) t).2) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hY0_ana
    have hw1 : AnalyticAt ℝ (fun t => (matApp B (deriv (C.Γ 0) t)).1) 0 := (analyticAt_const.mul hg1).add (analyticAt_const.mul hg2)
    have hw2 : AnalyticAt ℝ (fun t => (matApp B (deriv (C.Γ 0) t)).2) 0 := (analyticAt_const.mul hg1).add (analyticAt_const.mul hg2)
    have hden : AnalyticAt ℝ (fun t => normSq2 (matApp B (deriv (C.Γ 0) t))) 0 := (hw1.pow 2).add (hw2.pow 2)
    have hBg0 : matApp B (deriv (C.Γ 0) 0) ≠ 0 := fun h0 => hY_ne (by rw [← C.vel0, ← matApp_inv_matApp hB (deriv (C.Γ 0) 0), h0]; simp [matApp])
    have hden0 : normSq2 (matApp B (deriv (C.Γ 0) 0)) ≠ 0 := (normSq2_pos_of_ne_zero hBg0).ne'
    have he1 : AnalyticAt ℝ (fun t => (eucComp (matApp B (deriv (C.Γ 0) t))).1) 0 := hw2.div hden hden0
    have he2 : AnalyticAt ℝ (fun t => (eucComp (matApp B (deriv (C.Γ 0) t))).2) 0 := hw1.neg.div hden hden0
    exact ((analyticAt_const.mul he1).add (analyticAt_const.mul he2)).prod ((analyticAt_const.mul he1).add (analyticAt_const.mul he2))
  have hW_ana : AnalyticAt ℝ W 0 := by
    have hh_ana : AnalyticAt ℝ h 0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have h1 : AnalyticAt ℝ (fun t => h t • deriv (C.Γ 0) t) 0 := hh_ana.smul hY0_ana
    have h2 : AnalyticAt ℝ (fun t => curveCompSeq B C 0 t + h t • deriv (C.Γ 0) t) 0 := hD0_ana.add h1
    exact (analyticAt_const (v := B.det)).smul h2
  -- Exact 2-jets `γ₂(t) = z_lift + t • Y + t² • a` and `W₂(t) = W0 + t • W1 + t² • W2`:
  set a : ℝ × ℝ := (iteratedDeriv 2 (fun t => (C.Γ 0 t).1) 0 / 2, iteratedDeriv 2 (fun t => (C.Γ 0 t).2) 0 / 2)
  set W0 : ℝ × ℝ := W 0
  set W1 : ℝ × ℝ := (deriv (fun t => (W t).1) 0, deriv (fun t => (W t).2) 0)
  set W2 : ℝ × ℝ := (iteratedDeriv 2 (fun t => (W t).1) 0 / 2, iteratedDeriv 2 (fun t => (W t).2) 0 / 2)
  have hdet_W0 : det2 W0 Y = 1 := by
    have hbr0 : B.det * det2 (curveCompSeq B C 0 0) (deriv (C.Γ 0) 0) = 1 :=
      frameComp_det2_self hB (by rw [C.vel0]; exact hY_ne)
    rw [C.vel0] at hbr0
    dsimp only [W0, W]; rw [C.vel0]; unfold det2 at hbr0 ⊢; simp; linarith only [hbr0]
  have hγ_O3 : ∃ C_γ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), norm2 (C.Γ 0 t - (z_lift + t • Y + (t ^ 2) • a)) ≤ C_γ * |t| ^ 3 := by
    obtain ⟨C_γ, hCγ⟩ := analyticAt_prod_taylor2_O3 (C.analytic 0 0 trivial)
    have hv0 : (deriv (fun t => (C.Γ 0 t).1) 0, deriv (fun t => (C.Γ 0 t).2) 0) = Y := by
      have hd0 : HasDerivAt (C.Γ 0) Y 0 := by simpa only [C.vel0] using (C.analytic 0 0 trivial).differentiableAt.hasDerivAt
      exact Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0).deriv
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0).deriv
    refine ⟨C_γ, ?_⟩
    filter_upwards [hCγ] with t ht; simpa only [C.base, hv0] using ht
  have hW_O3 : ∃ C_W : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), norm2 (W t - (W0 + t • W1 + (t ^ 2) • W2)) ≤ C_W * |t| ^ 3 :=
    analyticAt_prod_taylor2_O3 hW_ana
  -- Verify `hO1`:
  have hO1 : ∃ C₁ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (scheduleLiftIter A d p.1.val n (z_lift + t • Y + (t ^ 2) • a) -
        (z_n + (lam * t) • Y + ((lam * t) ^ 2) • a)) ≤ C₁ * |t| ^ 3 := by
    obtain ⟨C_γ, hCγ⟩ := hγ_O3
    have hcont : ContinuousAt (fun t : ℝ => lam * t) 0 := (continuous_const.mul continuous_id).continuousAt
    have hCγ_lam := hcont.tendsto.eventually (by simpa only [mul_zero] using hCγ)
    set L := 4 + |A| * scheduleMaxK d
    refine ⟨max 0 C_γ * (L ^ n + 1), ?_⟩
    filter_upwards [hCγ, hCγ_lam] with t ht ht_lam
    set γ₂ := z_lift + t • Y + (t ^ 2) • a
    have hsp : scheduleLiftIter A d p.1.val n γ₂ - (z_n + (lam * t) • Y + ((lam * t) ^ 2) • a) =
        (scheduleLiftIter A d p.1.val n γ₂ - scheduleLiftIter A d p.1.val n (C.Γ 0 t)) +
        (C.Γ 0 (lam * t) - (z_lift + (lam * t) • Y + ((lam * t) ^ 2) • a)) := by
      rw [← (canonicalCurve_deriv_iter C n t).1, hC_n_sc t]; abel
    rw [hsp]
    have ht1 : norm2 (scheduleLiftIter A d p.1.val n γ₂ - scheduleLiftIter A d p.1.val n (C.Γ 0 t)) ≤
        L ^ n * (max 0 C_γ * |t| ^ 3) := by
      refine (norm2_scheduleLiftIter_sub_le A d p.1.val n γ₂ (C.Γ 0 t)).trans ?_
      have hsym : norm2 (γ₂ - C.Γ 0 t) = norm2 (C.Γ 0 t - γ₂) := by rw [← norm2_neg]; congr 1; abel
      rw [hsym]
      exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        (by have := one_le_scheduleMaxK d; positivity)
    have ht2 : norm2 (C.Γ 0 (lam * t) - (z_lift + (lam * t) • Y + ((lam * t) ^ 2) • a)) ≤ max 0 C_γ * |t| ^ 3 := by
      have hlam3 : |lam * t| ^ 3 ≤ |t| ^ 3 := by
        rw [abs_mul, mul_pow]; exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hlam_lt.le))
      exact ht_lam.trans (mul_le_mul (le_max_right _ _) hlam3 (by positivity) (le_max_left _ _))
    exact (norm2_add_le _ _).trans (by linarith only [ht1, ht2])
  -- Verify `hO2`:
  have hO2 : ∃ C₂ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (matApp (scheduleLiftDerivIter A d p.1.val n (z_lift + t • Y + (t ^ 2) • a))
          (W0 + t • W1 + (t ^ 2) • W2) -
        lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)) ≤ C₂ * |t| ^ 3 := by
    obtain ⟨C_γ, hCγ⟩ := hγ_O3
    obtain ⟨C_W, hCW⟩ := hW_O3
    obtain ⟨C_R, hCR⟩ := hR_O3
    have hcont_lam : ContinuousAt (fun t : ℝ => lam * t) 0 := (continuous_const.mul continuous_id).continuousAt
    have hCW_lam := hcont_lam.tendsto.eventually (by simpa only [mul_zero] using hCW)
    -- Eventually `deriv (C.Γ j) t ≠ 0` for all `j ≤ n`, and `norm2 (W₂ t) ≤ M_W`, `norm2 (deriv (C.Γ 0) (lam * t)) ≤ M_Y`:
    have hne_all : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ≤ n, deriv (C.Γ (j : ℤ)) t ≠ 0 := by
      have hne_each : ∀ j : ℕ, ∀ᶠ t in 𝓝 (0 : ℝ), deriv (C.Γ (j : ℤ)) t ≠ 0 := fun j => by
        have h0 : deriv (C.Γ (j : ℤ)) 0 ≠ 0 := by
          have hd := (canonicalCurve_deriv_iter C j 0).2
          rw [C.base, C.vel0, scheduleLiftDerivIter_eq_cocycleProdGen hz_lift j] at hd
          rw [hd]; intro hzero
          have hdet1 : (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j).det = 1 := by
            have hstep : cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j = cocycleStep A d p 0 (j : ℤ) := by
              simp [cocycleStep, orbitAt_zero]
            rw [hstep]; exact cocycleStep_det_one A d p 0 (j : ℤ)
          have h2 := det2_matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j) E Y
          rw [hzero, hdet1, one_mul,
            show det2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j) E) 0 = 0 by simp [det2]] at h2
          rw [← h2, mul_zero] at hbr; norm_num at hbr
        exact (C.analytic (j : ℤ) 0 trivial).deriv.continuousAt.eventually_ne h0
      have hfin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ Finset.range (n + 1), deriv (C.Γ (j : ℤ)) t ≠ 0 :=
        eventually_all_finset (Finset.range (n + 1)) |>.mpr fun j _ => hne_each j
      filter_upwards [hfin] with t ht j hj using ht j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hY_bd : ∀ᶠ t in 𝓝 (0 : ℝ), norm2 (deriv (C.Γ 0) (lam * t)) ≤ norm2 Y + 1 := by
      have h1 : ContinuousAt (fun t : ℝ => deriv (C.Γ 0) (lam * t)) 0 :=
        (show ContinuousAt (deriv (C.Γ 0)) (lam * 0) by simpa only [mul_zero] using hY0_ana.continuousAt).comp hcont_lam
      have hc : ContinuousAt (fun t : ℝ => norm2 (deriv (C.Γ 0) (lam * t))) 0 :=
        continuous_norm2.continuousAt.comp h1
      have h0 : norm2 (deriv (C.Γ 0) (lam * 0)) < norm2 Y + 1 := by rw [mul_zero, C.vel0]; linarith
      exact (hc.eventually (gt_mem_nhds h0)).mono fun _ h => h.le
    have hW2_bd : ∀ᶠ t in 𝓝 (0 : ℝ), norm2 (W0 + t • W1 + (t ^ 2) • W2) ≤ norm2 W0 + norm2 W1 + norm2 W2 := by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      have h1 := norm2_add_le (W0 + t • W1) ((t ^ 2) • W2)
      have h2 := norm2_add_le W0 (t • W1)
      rw [norm2_smul' (t ^ 2) W2, abs_pow] at h1
      rw [norm2_smul' t W1] at h2
      have s1 : |t| * norm2 W1 ≤ norm2 W1 := mul_le_of_le_one_left (norm2_nonneg' _) ht1
      have s2 : |t| ^ 2 * norm2 W2 ≤ norm2 W2 := mul_le_of_le_one_left (norm2_nonneg' _) (pow_le_one₀ (abs_nonneg _) ht1)
      linarith only [h1, h2, s1, s2]
    set L := 4 + |A| * scheduleMaxK d
    set M_W := norm2 W0 + norm2 W1 + norm2 W2
    set M_Y := norm2 Y + 1
    set C_all : ℝ := (2 * (n : ℝ) * L ^ (2 * n) * max 0 C_γ) * M_W +
      (2 * L ^ n) * max 0 C_W + |B.det| * max 0 C_R * M_Y + |lam⁻¹| * max 0 C_W
    refine ⟨C_all, ?_⟩
    filter_upwards [hCγ, hCW, hCW_lam, hCR, hne_all, hY_bd, hW2_bd] with t ht_γ ht_W ht_Wl ht_R ht_ne ht_Y ht_W2
    set γ₂ := z_lift + t • Y + (t ^ 2) • a
    set W₂ := W0 + t • W1 + (t ^ 2) • W2
    set W₂_l := W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2
    -- Exact pushforward of `W t` along `C.Γ 0 t`:
    have hpush_W : matApp (scheduleLiftDerivIter A d p.1.val n (C.Γ 0 t)) (W t) - lam⁻¹ • W (lam * t) =
        (B.det * R t) • deriv (C.Γ 0) (lam * t) := by
      have hYn : deriv (C.Γ (n : ℤ)) t = lam • deriv (C.Γ 0) (lam * t) := by
        have hfun : C.Γ (n : ℤ) = fun s => z_n + (C.Γ 0 (lam * s) - z_lift) := funext hC_n_sc
        rw [hfun]
        have h1 := (((C.analytic 0 (lam * t) trivial).differentiableAt.hasDerivAt.scomp t
          (by simpa using (hasDerivAt_id t).const_mul lam : HasDerivAt (fun s => lam * s) lam t)).sub_const z_lift).const_add z_n
        exact h1.deriv
      have hDn : curveCompSeq B C (n : ℤ) t = lam⁻¹ • curveCompSeq B C 0 (lam * t) := by
        unfold curveCompSeq; rw [hYn]; unfold frameComp eucComp; rw [matApp_smul]
        have hnsq : normSq2 (lam • matApp B (deriv (C.Γ 0) (lam * t))) = lam ^ 2 * normSq2 (matApp B (deriv (C.Γ 0) (lam * t))) := by
          unfold normSq2; simp; ring
        rw [hnsq]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have heq : (lam * (matApp B (deriv (C.Γ 0) (lam * t))).2 / (lam ^ 2 * normSq2 (matApp B (deriv (C.Γ 0) (lam * t)))),
            -(lam * (matApp B (deriv (C.Γ 0) (lam * t))).1) / (lam ^ 2 * normSq2 (matApp B (deriv (C.Γ 0) (lam * t))))) =
            lam⁻¹ • ((matApp B (deriv (C.Γ 0) (lam * t))).2 / normSq2 (matApp B (deriv (C.Γ 0) (lam * t))),
              -(matApp B (deriv (C.Γ 0) (lam * t))).1 / normSq2 (matApp B (deriv (C.Γ 0) (lam * t)))) := by
          apply Prod.ext <;> simp <;> field_simp [hlam_ne]
        rw [heq, matApp_smul]
      have hDF_D := canonicalCurve_comp_push_iter hB C n t ht_ne
      have hDF_Y : matApp (scheduleLiftDerivIter A d p.1.val n (C.Γ 0 t)) (deriv (C.Γ 0) t) = deriv (C.Γ (n : ℤ)) t :=
        (canonicalCurve_deriv_iter C n t).2.symm
      dsimp only [W, R, U]
      rw [matApp_smul, matApp_add, matApp_smul, hDF_D, hDF_Y, hDn, hYn]
      ext <;> simp <;> ring
    -- Split into 4 `O(|t|³)` terms:
    have hsp : matApp (scheduleLiftDerivIter A d p.1.val n γ₂) W₂ - lam⁻¹ • W₂_l =
        matApp (scheduleLiftDerivIter A d p.1.val n γ₂ - scheduleLiftDerivIter A d p.1.val n (C.Γ 0 t)) W₂ +
        matApp (scheduleLiftDerivIter A d p.1.val n (C.Γ 0 t)) (W₂ - W t) +
        (matApp (scheduleLiftDerivIter A d p.1.val n (C.Γ 0 t)) (W t) - lam⁻¹ • W (lam * t)) +
        lam⁻¹ • (W (lam * t) - W₂_l) := by
      ext <;> simp [matApp, Matrix.sub_apply] <;> ring
    rw [hsp, hpush_W]
    have ht1 : norm2 (matApp (scheduleLiftDerivIter A d p.1.val n γ₂ - scheduleLiftDerivIter A d p.1.val n (C.Γ 0 t)) W₂) ≤
        (2 * (n : ℝ) * L ^ (2 * n) * max 0 C_γ) * M_W * |t| ^ 3 := by
      have hsym : norm2 (γ₂ - C.Γ 0 t) = norm2 (C.Γ 0 t - γ₂) := by rw [← norm2_neg]; congr 1; abel
      have hLnn : 0 ≤ L := by have := one_le_scheduleMaxK d; dsimp only [L]; positivity
      have hm : matNorm2 (scheduleLiftDerivIter A d p.1.val n γ₂ - scheduleLiftDerivIter A d p.1.val n (C.Γ 0 t)) ≤
          2 * (n : ℝ) * L ^ (2 * n) * (max 0 C_γ * |t| ^ 3) := by
        refine (matNorm2_scheduleLiftDerivIter_sub_le A d p.1.val n γ₂ (C.Γ 0 t)).trans ?_
        rw [hsym]
        exact mul_le_mul_of_nonneg_left (ht_γ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) (by positivity)
      exact ((norm2_matApp_le _ _).trans (mul_le_mul hm ht_W2 (norm2_nonneg' _) (by positivity))).trans_eq (by ring)
    have ht2 : norm2 (matApp (scheduleLiftDerivIter A d p.1.val n (C.Γ 0 t)) (W₂ - W t)) ≤
        (2 * L ^ n) * max 0 C_W * |t| ^ 3 := by
      have hsym : norm2 (W₂ - W t) = norm2 (W t - W₂) := by rw [← norm2_neg]; congr 1; abel
      have hw : norm2 (W₂ - W t) ≤ max 0 C_W * |t| ^ 3 := by
        rw [hsym]; exact ht_W.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      exact ((norm2_matApp_le _ _).trans (mul_le_mul (matNorm2_scheduleLiftDerivIter_le A d p.1.val n _)
        hw (norm2_nonneg' _) (by have := one_le_scheduleMaxK d; positivity))).trans_eq (by dsimp only [L]; ring)
    have ht3 : norm2 ((B.det * R t) • deriv (C.Γ 0) (lam * t)) ≤ |B.det| * max 0 C_R * M_Y * |t| ^ 3 := by
      rw [norm2_smul', abs_mul]
      have hR' : |R t| ≤ max 0 C_R * |t| ^ 3 := ht_R.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hR' (abs_nonneg _)) ht_Y (norm2_nonneg' _) (by positivity)).trans_eq (by ring)
    have ht4 : norm2 (lam⁻¹ • (W (lam * t) - W₂_l)) ≤ |lam⁻¹| * max 0 C_W * |t| ^ 3 := by
      rw [norm2_smul']
      have hlam3 : |lam * t| ^ 3 ≤ |t| ^ 3 := by
        rw [abs_mul, mul_pow]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hlam_lt.le)
      have hWl' : norm2 (W (lam * t) - W₂_l) ≤ max 0 C_W * |t| ^ 3 :=
        ht_Wl.trans (mul_le_mul (le_max_right _ _) hlam3 (by positivity) (le_max_left _ _))
      exact (mul_le_mul_of_nonneg_left hWl' (abs_nonneg _)).trans_eq (by ring)
    refine ((norm2_add_le _ _).trans (add_le_add ((norm2_add_le _ _).trans (add_le_add (norm2_add_le _ _) le_rfl)) le_rfl)).trans ?_
    dsimp only [C_all]; linarith only [ht1, ht2, ht3, ht4]
  exact uniformSaddleData_part1_of_not_mem_D_exc_2 hγ hA hnot hd p z_lift n hn hz_lift hp_per hhyp
    lam hlam_lt hlam_tr Y a W0 W1 W2 hdet_W0 hO1 hO2

end SmallParameterStandardMap.Rigidity.R09
