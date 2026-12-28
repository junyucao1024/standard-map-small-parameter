module

public import SmallParameterStandardMap.Rigidity.R09.Step4c1_PastOrbitLip
public import SmallParameterStandardMap.Rigidity.R09.Step4b2_CDagNoLinExp

@[expose] public section

/-!
# Track 5 (`R09`, Stage 4c2a): Termwise Within-Derivatives & Algebraic Basis Helpers

Provides the within-set differentiation and elementary linear-algebra helpers needed for
`Step4c2b_LinearAnalyticTest`:
1. `hasDerivWithinAt_scheduleLiftPast`, `hasDerivWithinAt_scheduleVecPast`, and
   `hasDerivWithinAt_scheduleSecantTerm` (`a = 0`).
2. `hasDerivWithinAt_curveC_on_mCut`: `HasDerivWithinAt (curveC B C) (curveCDag B C t) S_loc t`
   at any density-1 point of a subset `S_loc ⊆ {mCutOf ≤ M}`.
3. `vec_eq_zero_of_det2_basis`, `mat_scalar_of_quad_basis`, and `smooth_lipschitz_on_Icc`.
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

/-! ### 1. Term-by-term `HasDerivWithinAt` for `scheduleLiftPast`, `scheduleVecPast`, and `scheduleSecantTerm` -/

private lemma hasDerivWithinAt_fst {f : ℝ → ℝ × ℝ} {df : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f df S t) : HasDerivWithinAt (fun τ => (f τ).1) df.1 S t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_snd {f : ℝ → ℝ × ℝ} {df : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f df S t) : HasDerivWithinAt (fun τ => (f τ).2) df.2 S t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hf

lemma hasDerivWithinAt_scheduleLiftPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    {z_fn : ℝ → ℝ × ℝ} {dz : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z_fn dz S t) (k : ℕ) :
    ∃ dzk : ℝ × ℝ, HasDerivWithinAt (fun τ => scheduleLiftPast A d i₀ k (z_fn τ)) dzk S t := by
  induction k with
  | zero => exact ⟨dz, hz⟩
  | succ k ih =>
    obtain ⟨dzk, hzk⟩ := ih
    have h1 := hasDerivWithinAt_fst hzk
    have h2 := hasDerivWithinAt_snd hzk
    set c_k := d.entry (i₀ - ((k + 1 : ℕ) : ℤ)).natAbs
    have hsin : HasDerivWithinAt (fun τ => Real.sin (scheduleLiftPast A d i₀ k (z_fn τ)).2)
        (Real.cos (scheduleLiftPast A d i₀ k (z_fn t)).2 * dzk.2) S t :=
      (Real.hasDerivAt_sin _).comp_hasDerivWithinAt t h2
    have hsnd := ((h2.const_mul 2).add (hsin.const_mul (A * c_k))).sub h1
    exact ⟨_, h2.prodMk hsnd⟩

lemma hasDerivWithinAt_scheduleVecPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    {z_fn u_fn : ℝ → ℝ × ℝ} {dz du : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z_fn dz S t) (hu : HasDerivWithinAt u_fn du S t) (k : ℕ) :
    ∃ duk : ℝ × ℝ, HasDerivWithinAt (fun τ => scheduleVecPast A d i₀ (z_fn τ) (u_fn τ) k) duk S t := by
  induction k with
  | zero => exact ⟨du, hu⟩
  | succ k ih =>
    obtain ⟨duk, huk⟩ := ih
    obtain ⟨dzk, hzk⟩ := hasDerivWithinAt_scheduleLiftPast A d i₀ hz k
    have hu1 := hasDerivWithinAt_fst huk
    have hu2 := hasDerivWithinAt_snd huk
    have hz2 := hasDerivWithinAt_snd hzk
    set c_k := d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs
    have hcos : HasDerivWithinAt (fun τ => Real.cos (scheduleLiftPast A d i₀ k (z_fn τ)).2)
        (-Real.sin (scheduleLiftPast A d i₀ k (z_fn t)).2 * dzk.2) S t :=
      (Real.hasDerivAt_cos _).comp_hasDerivWithinAt t hz2
    have htr := (hcos.const_mul (A * c_k)).const_add 2
    have hsnd := (htr.mul hu2).sub hu1
    have hstep : ∀ τ : ℝ, scheduleVecPast A d i₀ (z_fn τ) (u_fn τ) (k + 1) =
        ((scheduleVecPast A d i₀ (z_fn τ) (u_fn τ) k).2,
          (2 + A * c_k * Real.cos (scheduleLiftPast A d i₀ k (z_fn τ)).2) *
            (scheduleVecPast A d i₀ (z_fn τ) (u_fn τ) k).2 -
          (scheduleVecPast A d i₀ (z_fn τ) (u_fn τ) k).1) := fun τ => by
      dsimp only [scheduleVecPast]
      rw [Matrix.inv_def, det_scheduleLiftDeriv, Ring.inverse_one, one_smul]
      have hzfst : (scheduleTwoSidedOrb A d i₀ (z_fn τ) (-((k + 1 : ℕ) : ℤ))).1 =
          (scheduleLiftPast A d i₀ k (z_fn τ)).2 := rfl
      unfold scheduleLiftDeriv; rw [hzfst]
      apply Prod.ext
      · simp [Matrix.adjugate_fin_two, matApp]
      · simp [Matrix.adjugate_fin_two, matApp, c_k]; ring
    refine ⟨_, (hu2.prodMk hsnd).congr (fun τ _ => hstep τ) (hstep t)⟩

lemma hasDerivWithinAt_scheduleSecantTerm (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    {z_fn e_fn V_fn : ℝ → ℝ × ℝ} {dz de dV : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z_fn dz S t) (he : HasDerivWithinAt e_fn de S t)
    (hV : HasDerivWithinAt V_fn dV S t) (k : ℕ) :
    ∃ dTk : ℝ, HasDerivWithinAt (fun τ => scheduleSecantTerm A d i₀ (z_fn τ) (e_fn τ) (V_fn τ) 0 k) dTk S t := by
  obtain ⟨dz1, hz1⟩ := hasDerivWithinAt_scheduleLiftPast A d i₀ hz (k + 1)
  obtain ⟨de0, he0⟩ := hasDerivWithinAt_scheduleVecPast A d i₀ hz he k
  obtain ⟨de1, he1⟩ := hasDerivWithinAt_scheduleVecPast A d i₀ hz he (k + 1)
  obtain ⟨dV1, hV1⟩ := hasDerivWithinAt_scheduleVecPast A d i₀ hz hV (k + 1)
  have hsin : HasDerivWithinAt (fun τ => Real.sin (scheduleLiftPast A d i₀ (k + 1) (z_fn τ)).1) _ S t :=
    (Real.hasDerivAt_sin _).comp_hasDerivWithinAt t (hasDerivWithinAt_fst hz1)
  set c_k := d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs
  have hprod := ((((hsin.const_mul (A * c_k)).mul (hasDerivWithinAt_snd he0)).mul
    (hasDerivWithinAt_fst he1)).mul (hasDerivWithinAt_fst hV1))
  refine ⟨_, hprod.congr (fun τ _ => ?_) ?_⟩
  · rw [scheduleSecantTerm_zero_eq]; dsimp only [c_k, Pi.mul_apply]
  · rw [scheduleSecantTerm_zero_eq]; dsimp only [c_k, Pi.mul_apply]

/-! ### 2. `HasDerivWithinAt` of `curveC` on `{mCutOf ≤ M}` -/

lemma hasDerivWithinAt_curveC_on_mCut {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz_proj : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : B.det * det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det)
    {R : ℝ} (hR : 0 < R) {M : ℕ} {S_loc : Set ℝ} {t : ℝ}
    (htS : t ∈ S_loc)
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun _ : ℝ => B u v) (Ioi 0))
    (hB_det : ∀ A' : ℝ, 0 < A' → B.det ≠ 0)
    (hS_sub : ∀ τ ∈ S_loc, τ ∈ Icc (-R) R ∧
      mCutOf d R hB_ana hB_det ((A, z.1, z_lift, E, Y), τ) ≤ M ∧
      ∃ E_τ χ_τ, B.det * det2 E_τ (deriv (C.Γ 0) τ) = 1 ∧
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 τ)) E_τ (deriv (C.Γ 0) τ) χ_τ)
    (ht_dens : HasDensityOneAt S_loc t) :
    HasDerivWithinAt (curveC B C) (curveCDag B C t) S_loc t := by
  set E_fn : ℝ → ℝ × ℝ := fun s => scheduleUniqueE A d B.det (z.1, radianLiftProj (C.Γ 0 s)) (deriv (C.Γ 0) s)
  have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj z_lift) E Y χ := by
    rwa [show (z.1, radianLiftProj z_lift) = z from Prod.ext rfl hz_proj]
  obtain ⟨htI, htM, E_t, χ_t, hbr_t, hreg_t⟩ := hS_sub t htS
  have hY_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
  set k := chartIdxOf d R hB_ana hB_det (A, z.1, z_lift, E, Y)
  have hsec_fn := (past_lipschitz_and_secant_part3 hR hB_ana hB_det k M A z.1 z_lift E Y χ C t E_t χ_t
    hA htI hreg_l hbr rfl hreg_t hbr_t).2.2.2 htM
  set W_t := scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0
  have htend_det : Tendsto (fun s => det2 E_t (E_fn s) / (s - t)) (𝓝[S_loc \ {t}] t) (𝓝 W_t) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    by_contra hnot; push Not at hnot
    choose xs hxs_mem hxs_dist hxs_far using fun j : ℕ => hnot ((1 : ℝ) / ((j : ℝ) + 1)) (by positivity)
    let ρs : ℕ → ℝ := fun j => xs j - t
    have hxs_lim : Tendsto xs atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun j hj => lt_of_lt_of_le (hxs_dist j)
        (le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)) hN.le)⟩
    have hρ_lim : Tendsto ρs atTop (𝓝 0) := by
      simpa only [sub_self] using hxs_lim.sub (tendsto_const_nhds (x := t))
    have hEj : ∀ j, ∃ χ_j, B.det * det2 (E_fn (xs j)) (deriv (C.Γ 0) (xs j)) = 1 ∧
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 (xs j))) (E_fn (xs j)) (deriv (C.Γ 0) (xs j)) χ_j := fun j => by
      obtain ⟨_, _, E_j, χ_j, hbr_j, hreg_j⟩ := hS_sub (xs j) (hxs_mem j).1
      dsimp only [E_fn]; rw [(curveC_eq_of_regular hB C hbr_j hreg_j).1]; exact ⟨χ_j, hbr_j, hreg_j⟩
    choose χs hEj_br hEj_reg using hEj
    have hV_lim : Tendsto (fun j => (ρs j)⁻¹ • (C.Γ 0 (xs j) - C.Γ 0 t)) atTop (𝓝 (deriv (C.Γ 0) t)) := by
      have hslope := hasDerivAt_iff_tendsto_slope.mp (C.analytic 0 t trivial).differentiableAt.hasDerivAt
      have hxs_ne : Tendsto xs atTop (𝓝[≠] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_lim
          (Eventually.of_forall fun j => (hxs_mem j).2)
      exact (hslope.comp hxs_ne).congr fun j => by simp [slope_def_module, ρs]
    have ha_lim : Tendsto (fun j => (A - A) / (A * ρs j)) atTop (𝓝 0) := by
      simp only [sub_self, zero_div]; exact tendsto_const_nhds
    have hlim_sh := hsec_fn (fun _ => A) (fun _ => z_lift) (fun _ => E) (fun _ => Y) (fun _ => χ)
      (fun _ => C) xs ρs (fun j => E_fn (xs j)) χs (deriv (C.Γ 0) t) 0 1
      (fun j => ⟨hA, (hS_sub (xs j) (hxs_mem j).1).1, sub_ne_zero.mpr (hxs_mem j).2,
        hreg_l, hbr, rfl, (hS_sub (xs j) (hxs_mem j).1).2.1, hEj_reg j, hEj_br j,
        by simp [norm2, normSq2, ρs]⟩) hρ_lim hV_lim ha_lim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_sh) ε hε
    exact (not_lt.mpr (hxs_far N)) (hN N le_rfl)
  have hD_diff : HasDerivAt (curveCompSeq B C 0) (deriv (curveCompSeq B C 0) t) t :=
    (analyticAt_curveCompSeq hB C hY_ne).differentiableAt.hasDerivAt
  have hY_diff : HasDerivAt (deriv (C.Γ 0)) (deriv (deriv (C.Γ 0)) t) t :=
    (C.analytic 0 t trivial).deriv.differentiableAt.hasDerivAt
  have hdet_lin : ∀ (f : ℝ → ℝ × ℝ) (df : ℝ × ℝ), HasDerivAt f df t →
      Tendsto (fun s => det2 E_t (f s - f t) / (s - t)) (𝓝[S_loc \ {t}] t) (𝓝 (det2 E_t df)) := fun f df hf => by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
    have hcomb : HasDerivAt (fun s => det2 E_t (f s)) (det2 E_t df) t :=
      (h2.const_mul E_t.1).sub (h1.const_mul E_t.2)
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hcomb).mono_left
      (nhdsWithin_mono t (show S_loc \ {t} ⊆ ({t}ᶜ : Set ℝ) from fun _ h => h.2))
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [slope_def_field, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have htend_D := hdet_lin (curveCompSeq B C 0) (deriv (curveCompSeq B C 0) t) hD_diff
  have htend_Y := hdet_lin (deriv (C.Γ 0)) (deriv (deriv (C.Γ 0)) t) hY_diff
  have htend_den : Tendsto (fun s => det2 E_t (deriv (C.Γ 0) s)) (𝓝[S_loc \ {t}] t) (𝓝 (det2 E_t (deriv (C.Γ 0) t))) := by
    have hc : ContinuousAt (fun s => det2 E_t (deriv (C.Γ 0) s)) t :=
      (continuousAt_const.mul (continuous_snd.continuousAt.comp hY_diff.continuousAt)).sub
        (continuousAt_const.mul (continuous_fst.continuousAt.comp hY_diff.continuousAt))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hden_ne : det2 E_t (deriv (C.Γ 0) t) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hbr_t; norm_num at hbr_t
  have htend_num : Tendsto (fun s => det2 E_t (E_fn s) / (s - t) -
        det2 E_t (curveCompSeq B C 0 s - curveCompSeq B C 0 t) / (s - t) -
        curveC B C t * (det2 E_t (deriv (C.Γ 0) s - deriv (C.Γ 0) t) / (s - t)))
      (𝓝[S_loc \ {t}] t)
      (𝓝 (W_t - det2 E_t (deriv (curveCompSeq B C 0) t) - curveC B C t * det2 E_t (deriv (deriv (C.Γ 0)) t))) :=
    (htend_det.sub htend_D).sub ((tendsto_const_nhds (x := curveC B C t)).mul htend_Y)
  have htend_quot := htend_num.div htend_den hden_ne
  set d_val : ℝ := B.det * (W_t - det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t))
  have hval_eq : (W_t - det2 E_t (deriv (curveCompSeq B C 0) t) - curveC B C t * det2 E_t (deriv (deriv (C.Γ 0)) t)) /
      det2 E_t (deriv (C.Γ 0) t) = d_val := by
    have hlin : det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) =
        det2 E_t (deriv (curveCompSeq B C 0) t) + curveC B C t * det2 E_t (deriv (deriv (C.Γ 0)) t) := by
      unfold det2; simp; ring
    have hinv : (det2 E_t (deriv (C.Γ 0) t))⁻¹ = B.det := (eq_inv_of_mul_eq_one_left hbr_t).symm
    dsimp only [d_val]; rw [div_eq_mul_inv, hinv, hlin]; ring
  rw [hval_eq] at htend_quot
  have htend_c : Tendsto (fun s => (curveC B C s - curveC B C t) / (s - t)) (𝓝[S_loc \ {t}] t) (𝓝 d_val) := by
    refine htend_quot.congr' ?_
    filter_upwards [self_mem_nhdsWithin, htend_den.eventually_ne hden_ne] with s ⟨hsS, hst⟩ hden_s
    obtain ⟨_, _, E_s, χ_s, hbr_s, hreg_s⟩ := hS_sub s hsS
    have hYs_ne : deriv (C.Γ 0) s ≠ 0 := fun h0 => by rw [h0] at hbr_s; simp [det2] at hbr_s
    have hEs_cram : E_fn s = curveCompSeq B C 0 s + curveC B C s • deriv (C.Γ 0) s := by
      dsimp only [E_fn]; rw [(curveC_eq_of_regular hB C hbr_s hreg_s).1, (curveC_eq_of_regular hB C hbr_s hreg_s).2]
      exact (frameComp_det2_and_cramer hB hYs_ne hbr_s).2
    have hEt_cram : E_t = curveCompSeq B C 0 t + curveC B C t • deriv (C.Γ 0) t := by
      rw [(curveC_eq_of_regular hB C hbr_t hreg_t).2]; exact (frameComp_det2_and_cramer hB hY_ne hbr_t).2
    have hid : det2 E_t (E_fn s) - det2 E_t (curveCompSeq B C 0 s - curveCompSeq B C 0 t) -
        curveC B C t * det2 E_t (deriv (C.Γ 0) s - deriv (C.Γ 0) t) =
        (curveC B C s - curveC B C t) * det2 E_t (deriv (C.Γ 0) s) := by
      have h0 : det2 E_t (curveCompSeq B C 0 t + curveC B C t • deriv (C.Γ 0) t) = 0 := by
        rw [← hEt_cram]; simp [det2]; ring
      rw [hEs_cram]; unfold det2 at h0 ⊢; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢; linear_combination h0
    dsimp only [Pi.div_apply]
    have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hst
    field_simp [hst_ne, hden_s]; linarith only [hid]
  have hdag_eq : curveCDag B C t = d_val :=
    curveCDag_eq_of_hasApproxDerivAt C (ht_dens.hasApproxDerivAt_of_tendsto_within htend_c)
  rw [hdag_eq, hasDerivWithinAt_iff_tendsto_slope]
  exact htend_c.congr fun s => by simp [slope_def_field]

/-! ### 3. Algebraic basis lemmas and local Lipschitz bound on compact subintervals -/

lemma vec_eq_zero_of_det2_basis {u v w : ℝ × ℝ} (huv : det2 u v ≠ 0)
    (hu : det2 u w = 0) (hv : det2 v w = 0) : w = (0, 0) := by
  have h1 : det2 u v * w.1 = 0 := by unfold det2 at hu hv ⊢; linear_combination v.1 * hu - u.1 * hv
  have h2 : det2 u v * w.2 = 0 := by unfold det2 at hu hv ⊢; linear_combination v.2 * hu - u.2 * hv
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left huv) ((mul_eq_zero.mp h2).resolve_left huv)

lemma mat_scalar_of_quad_basis {u v : ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (huv : det2 u v ≠ 0)
    (hu : det2 u (matApp M u) = 0) (hv : det2 v (matApp M v) = 0)
    (hcross : det2 u (matApp M v) + det2 v (matApp M u) = 0) :
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  have hu_ne : u ≠ 0 := fun h0 => huv (by simp [h0, det2])
  have hv_ne : v ≠ 0 := fun h0 => huv (by simp [h0, det2])
  obtain ⟨lu, hlu⟩ := exists_smul_of_det2_zero hu_ne (show det2 (matApp M u) u = 0 by unfold det2 at hu ⊢; linarith only [hu])
  obtain ⟨lv, hlv⟩ := exists_smul_of_det2_zero hv_ne (show det2 (matApp M v) v = 0 by unfold det2 at hv ⊢; linarith only [hv])
  have hdiff : (lv - lu) * det2 u v = 0 := by
    rw [hlu, hlv] at hcross; unfold det2 at hcross ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hcross; linarith only [hcross]
  have hleq : lv = lu := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right huv)
  rw [hleq] at hlv
  have hM : ∀ w : ℝ × ℝ, matApp M w = lu • w := fun w => by
    have hc : w = ((det2 u v)⁻¹ * det2 w v) • u + ((det2 u v)⁻¹ * det2 u w) • v := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        unfold det2 at huv ⊢; field_simp [huv]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        unfold det2 at huv ⊢; field_simp [huv]; ring
    conv_lhs => rw [hc]
    have hlin : ∀ (a b : ℝ) (p q : ℝ × ℝ), matApp M (a • p + b • q) = a • matApp M p + b • matApp M q :=
      fun a b p q => by apply Prod.ext <;> (simp [matApp]; ring)
    rw [hlin, hlu, hlv, smul_comm ((det2 u v)⁻¹ * det2 w v) lu,
        smul_comm ((det2 u v)⁻¹ * det2 u w) lu, ← smul_add, ← hc]
  have h10 := hM (1, 0)
  have h01 := hM (0, 1)
  have he1 := congrArg Prod.fst h10; have he2 := congrArg Prod.snd h10
  have hf1 := congrArg Prod.fst h01; have hf2 := congrArg Prod.snd h01
  simp only [matApp, mul_one, mul_zero, add_zero, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at he1 he2 hf1 hf2
  exact ⟨hf1, he2, by linarith only [he1, hf2]⟩

lemma smooth_lipschitz_on_Icc {f : ℝ → ℝ × ℝ} {a b t δ : ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (hsub : Icc (t - δ) (t + δ) ⊆ Ioo a b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Icc (t - δ) (t + δ), norm2 (f τ - f t) ≤ L * |τ - t| := by
  have hcont : ContinuousOn (fun s => norm2 (deriv f s)) (Icc (t - δ) (t + δ)) := by
    have hd : ContinuousOn (deriv f) (Icc (t - δ) (t + δ)) := fun s hs =>
      (hf s (hsub hs)).deriv.continuousAt.continuousWithinAt
    exact (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousOn.comp
      hd (mapsTo_univ _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨Real.sqrt 2 * max M 0, by positivity, fun τ hτ => ?_⟩
  have hnorm_eq : ∀ v : ℝ × ℝ, ‖v‖ ≤ norm2 v := fun v => by
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · unfold norm2 normSq2; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v.2])
    · unfold norm2 normSq2; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v.1])
  have hnorm_ge : ∀ v : ℝ × ℝ, norm2 v ≤ Real.sqrt 2 * ‖v‖ := fun v => by
    unfold norm2 normSq2
    have h1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by
      have : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_left _ _
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by
      have : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_right _ _
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    calc Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
        ≤ Real.sqrt (2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt (‖v‖ ^ 2) := Real.sqrt_mul zero_le_two _
      _ = Real.sqrt 2 * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := deriv f) (s := Icc (t - δ) (t + δ)) (C := max M 0)
    (fun s hs => (hf s (hsub hs)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun s hs => (hnorm_eq _).trans ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM s hs).trans (le_max_left _ _))))
    (convex_Icc _ _) ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩ hτ
  rw [Real.norm_eq_abs] at hmv
  exact (hnorm_ge _).trans ((mul_le_mul_of_nonneg_left hmv (Real.sqrt_nonneg _)).trans_eq (by ring))

end SmallParameterStandardMap.Rigidity.R09
