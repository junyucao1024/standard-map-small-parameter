module

public import SmallParameterStandardMap.Rigidity.R09.Step1b1_RefinedPieces

@[expose] public section

/-!
# Track 5 (`R09`, Stage 1c): Short-Arc Return Null Avoidance (`R09`/`R24`)

Builds on `Step1b1_RefinedPieces`:
- **`ae_shortArc_return_avoids_null` (`R09` L88 & `R24` L60)**: for any `P : RefinedPieceData A d`,
  on a uniform sub-interval `[-returnSubRadius P, returnSubRadius P]` (`0 < returnSubRadius P ≤ P.δ₀`),
  for any measurable null set `N` (`scheduleArea d N = 0`), for `scheduleArea d`-a.e. `z ∈ P.piece`,
  EVERY point `w_0` on the short unstable arc `borelProjUnstable A d P.m' z t` (`|t| ≤ returnSubRadius P`)
  whose `m_ret`-th forward iterate (`m_ret > 0`) lands on the short stable arc
  `borelProjGamma A d P.m z s` (`|s| ≤ returnSubRadius P`) avoids `N`.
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

/-! ### 1. 2D anti-Lipschitz null-preimage & local Lipschitz bound for `scheduleLiftIter` -/

private lemma dist_le_norm2_sub' (x y : ℝ × ℝ) : dist x y ≤ norm2 (x - y) := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  refine ⟨?_, ?_⟩ <;> rw [norm2, ← Real.sqrt_sq_eq_abs] <;>
    exact Real.sqrt_le_sqrt (by
      unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)])

private lemma norm2_sub_le_two_dist' (x y : ℝ × ℝ) : norm2 (x - y) ≤ 2 * dist x y := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have h1 : |x.1 - y.1| ≤ dist x y := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have h2 : |x.2 - y.2| ≤ dist x y := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have hs1 : (x.1 - y.1) ^ 2 ≤ (dist x y) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : (x.2 - y.2) ^ 2 ≤ (dist x y) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold norm2 normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
  exact (Real.sqrt_le_sqrt (by nlinarith only [hs1, hs2])).trans_eq
    (Real.sqrt_sq (by linarith only [hd]))

private lemma volume_R2_eq_zero_of_antilipschitz {S U : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ × ℝ}
    {K : ℝ} (hK : 0 ≤ K)
    (hanti : ∀ x ∈ S, ∀ y ∈ S, norm2 (x - y) ≤ K * norm2 (Φ x - Φ y))
    (hU : (volume : Measure (ℝ × ℝ)) U = 0) :
    (volume : Measure (ℝ × ℝ)) (S ∩ Φ ⁻¹' U) = 0 := by
  classical
  let E := S ∩ Φ ⁻¹' U
  have hinj : InjOn Φ E := fun x hx y hy hxy => by
    have h0 : norm2 (x - y) ≤ 0 := (hanti x hx.1 y hy.1).trans
      (by rw [hxy, sub_self, (norm2_eq_zero_iff' 0).mpr rfl, mul_zero])
    exact sub_eq_zero.mp ((norm2_eq_zero_iff' _).mp (le_antisymm h0 (norm2_nonneg' _)))
  let g := Function.invFunOn Φ E
  have hg_spec : ∀ v ∈ Φ '' E, g v ∈ E ∧ Φ (g v) = v := fun v hv => by
    rcases hv with ⟨x, hx, rfl⟩
    exact ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
  have hsub : E ⊆ g '' (Φ '' E) := fun x hx => by
    refine ⟨Φ x, ⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨hm, he⟩ := hg_spec (Φ x) ⟨x, hx, rfl⟩
    exact hinj hm hx he
  have hlip : LipschitzOnWith ⟨2 * K, by positivity⟩ g (Φ '' E) := by
    refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ => ?_
    obtain ⟨hm₁, he₁⟩ := hg_spec v₁ hv₁; obtain ⟨hm₂, he₂⟩ := hg_spec v₂ hv₂
    have h1 := hanti _ hm₁.1 _ hm₂.1
    rw [he₁, he₂] at h1
    calc dist (g v₁) (g v₂) ≤ norm2 (g v₁ - g v₂) := dist_le_norm2_sub' _ _
      _ ≤ K * norm2 (v₁ - v₂) := h1
      _ ≤ K * (2 * dist v₁ v₂) := mul_le_mul_of_nonneg_left (norm2_sub_le_two_dist' v₁ v₂) hK
      _ = (2 * K) * dist v₁ v₂ := by ring
  have hΦE_null : (volume : Measure (ℝ × ℝ)) (Φ '' E) = 0 :=
    measure_mono_null (image_subset_iff.mpr fun _ hx => hx.2) hU
  have himg := hlip.hausdorffMeasure_image_le (d := 2) zero_le_two
  rw [hausdorffMeasure_prod_real, hΦE_null, mul_zero, nonpos_iff_eq_zero] at himg
  exact measure_mono_null hsub himg

private lemma scheduleLiftIter_lipschitz_on_ball (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (n : ℕ) (c : ℝ × ℝ) (R : ℝ) :
    ∃ L_F : ℝ, 0 ≤ L_F ∧ ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
      norm2 (scheduleLiftIter A d i₀ n x - scheduleLiftIter A d i₀ n y) ≤ L_F * norm2 (x - y) := by
  have hstep : ∀ (j : ℤ), ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ × ℝ,
      norm2 (scheduleLift A d j x - scheduleLift A d j y) ≤ L * norm2 (x - y) := fun j => by
    refine ⟨4 + 2 * |A * d.entry j.natAbs|, by positivity, fun x y => ?_⟩
    have hsin : |Real.sin x.1 - Real.sin y.1| ≤ |x.1 - y.1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x.1 y.1
    have hx1 : |x.1 - y.1| ≤ norm2 (x - y) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]; nlinarith [sq_nonneg (x.2 - y.2)])
    have hx2 : |x.2 - y.2| ≤ norm2 (x - y) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]; nlinarith [sq_nonneg (x.1 - y.1)])
    have hc1 : |(scheduleLift A d j x - scheduleLift A d j y).1| ≤
        (3 + |A * d.entry j.natAbs|) * norm2 (x - y) := by
      have heq : (scheduleLift A d j x - scheduleLift A d j y).1 =
          2 * (x.1 - y.1) - (x.2 - y.2) + A * d.entry j.natAbs * (Real.sin x.1 - Real.sin y.1) := by
        simp [scheduleLift]; ring
      rw [heq]
      have t1 := abs_add_le (2 * (x.1 - y.1) - (x.2 - y.2))
        (A * d.entry j.natAbs * (Real.sin x.1 - Real.sin y.1))
      have t2 := abs_sub (2 * (x.1 - y.1)) (x.2 - y.2)
      rw [abs_mul] at t1
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at t2
      have h3 : |A * d.entry j.natAbs| * |Real.sin x.1 - Real.sin y.1| ≤
          |A * d.entry j.natAbs| * norm2 (x - y) :=
        mul_le_mul_of_nonneg_left (hsin.trans hx1) (abs_nonneg _)
      linarith only [t1, t2, h3, hx1, hx2]
    have hc2 : |(scheduleLift A d j x - scheduleLift A d j y).2| ≤ norm2 (x - y) := by
      simpa [scheduleLift] using hx1
    have hnorm_sum : ∀ w : ℝ × ℝ, norm2 w ≤ |w.1| + |w.2| := fun w => by
      unfold norm2 normSq2
      have hsq : w.1 ^ 2 + w.2 ^ 2 ≤ (|w.1| + |w.2|) ^ 2 := by
        nlinarith [sq_abs w.1, sq_abs w.2, abs_nonneg w.1, abs_nonneg w.2]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc norm2 (scheduleLift A d j x - scheduleLift A d j y)
        ≤ |(scheduleLift A d j x - scheduleLift A d j y).1| +
          |(scheduleLift A d j x - scheduleLift A d j y).2| := hnorm_sum _
      _ ≤ (3 + |A * d.entry j.natAbs|) * norm2 (x - y) + norm2 (x - y) := add_le_add hc1 hc2
      _ ≤ (4 + 2 * |A * d.entry j.natAbs|) * norm2 (x - y) := by
          nlinarith only [norm2_nonneg' (x - y), abs_nonneg (A * d.entry j.natAbs)]
  induction n with
  | zero => exact ⟨1, zero_le_one, fun x _ y _ => by simp [scheduleLiftIter]⟩
  | succ n ih =>
    obtain ⟨L_n, hLn, hbd_n⟩ := ih
    obtain ⟨L_s, hLs, hbd_s⟩ := hstep (i₀ + n)
    refine ⟨L_s * L_n, mul_nonneg hLs hLn, fun x hx y hy => ?_⟩
    simp only [scheduleLiftIter]
    exact (hbd_s _ _).trans ((mul_le_mul_of_nonneg_left (hbd_n x hx y hy) hLs).trans_eq (mul_assoc _ _ _).symm)

/-! ### 2. Short-arc return null avoidance (`R09` L88 & `R24` L60) -/

/-- Uniform sub-radius `δ₁ ≤ P.δ₀` making `(z, t, s) ↦ (U_z(t), S_z(s))` anti-Lipschitz. -/
def returnSubRadius {A : ℝ} {d : SineSchedule} (P : RefinedPieceData A d) : ℝ :=
  let C_inv := (norm2 P.v₀ + norm2 P.w₀ + 1) / |det2 P.v₀ P.w₀|
  min P.δ₀ (1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2) * (P.L_tot + 1)))

lemma returnSubRadius_pos {A : ℝ} {d : SineSchedule} (P : RefinedPieceData A d) :
    0 < returnSubRadius P := by
  have hC : 0 < (norm2 P.v₀ + norm2 P.w₀ + 1) / |det2 P.v₀ P.w₀| :=
    div_pos (by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]) (abs_pos.mpr P.hdet)
  have h1 : 0 < norm2 P.v₀ + norm2 P.w₀ + 2 := by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]
  have h2 : 0 < P.L_tot + 1 := by linarith [P.hL_nn]
  exact lt_min P.hδ₀_pos (by positivity)

lemma returnSubRadius_le {A : ℝ} {d : SineSchedule} (P : RefinedPieceData A d) :
    returnSubRadius P ≤ P.δ₀ := min_le_left _ _

/-- **Short-Arc Return Null Avoidance (`R09` L88 & `R24` L60)**:
For any refined piece `P` and any area-null set `N`, for `scheduleArea d`-a.e. `z ∈ P.piece`,
every point `w_0` on the short unstable arc of `z` (`|t| ≤ returnSubRadius P`) whose `m_ret`-th
iterate (`m_ret > 0`) lands on the short stable arc of `z` (`|s| ≤ returnSubRadius P`) avoids `N`. -/
theorem ae_shortArc_return_avoids_null {A : ℝ} {d : SineSchedule} (P : RefinedPieceData A d)
    {N : Set (Fin d.period × RadianTorus)} (hN_null : scheduleArea d N = 0) :
    ∀ᵐ z ∂scheduleArea d, z ∈ P.piece →
      ∀ (m_ret : ℕ), 0 < m_ret →
        ∀ t ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
        ∀ s ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
          (scheduleMap A d)^[m_ret] (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) =
            (P.i₀, radianLiftProj (borelProjGamma A d P.m z s)) →
          (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) ∉ N := by
  classical
  set δ₁ := returnSubRadius P
  have hδ₁_pos : 0 < δ₁ := returnSubRadius_pos P
  have hδ₁_le : δ₁ ≤ P.δ₀ := returnSubRadius_le P
  set C_inv : ℝ := (norm2 P.v₀ + norm2 P.w₀ + 1) / |det2 P.v₀ P.w₀|
  have hCinv_pos : 0 < C_inv :=
    div_pos (by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]) (abs_pos.mpr P.hdet)
  have hLδ₁ : P.L_tot * δ₁ ≤ 1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2)) := by
    have hle1 : δ₁ ≤ 1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2) * (P.L_tot + 1)) :=
      min_le_right _ _
    have hden : 0 < P.L_tot + 1 := by linarith [P.hL_nn]
    calc P.L_tot * δ₁ ≤ (P.L_tot + 1) *
          (1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2) * (P.L_tot + 1))) :=
          mul_le_mul (by linarith only []) hle1 hδ₁_pos.le hden.le
      _ = 1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2)) := by field_simp [hden.ne']
  obtain ⟨N', hN_sub, hN'_meas, hN'_null⟩ := exists_measurable_superset_of_null hN_null
  let N_sh : Set RadianTorus := { x | (P.i₀, x) ∈ N' }
  have hNsh_meas : MeasurableSet N_sh := hN'_meas.preimage (measurable_const.prodMk measurable_id)
  have hNsh_null : radianArea N_sh = 0 := by
    have hsub : ({P.i₀} : Set (Fin d.period)) ×ˢ N_sh ⊆ N' := by
      rintro ⟨j, x⟩ ⟨hj, hx⟩
      have hj' : j = P.i₀ := mem_singleton_iff.mp hj
      subst hj'; exact hx
    have h0 : scheduleArea d (({P.i₀} : Set (Fin d.period)) ×ˢ N_sh) = 0 :=
      measure_mono_null hsub hN'_null
    change ((scheduleSheetMeasure d).prod radianArea) (({P.i₀} : Set (Fin d.period)) ×ˢ N_sh) = 0 at h0
    rw [Measure.prod_prod, mul_eq_zero] at h0
    have hsh_ne : scheduleSheetMeasure d {P.i₀} ≠ 0 := by
      simp [scheduleSheetMeasure, ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d.period)]
    exact h0.resolve_left hsh_ne
  have hNlift_null : (volume : Measure (ℝ × ℝ)) (radianLiftProj ⁻¹' N_sh) = 0 :=
    volume_preimage_radianLiftProj_null hNsh_meas hNsh_null
  -- Fix `(m_ret, k₁, k₂) : ℕ × ℤ × ℤ` and show the corresponding bad `z`-set has area 0
  let BadOf (m_ret : ℕ) (k₁ k₂ : ℤ) : Set (Fin d.period × RadianTorus) :=
    { z ∈ P.piece |
      ∃ t ∈ Icc (-δ₁) δ₁, ∃ s ∈ Icc (-δ₁) δ₁,
        scheduleLiftIter A d P.i₀.val m_ret (borelProjUnstable A d P.m' z t) =
          borelProjGamma A d P.m z s + (2 * Real.pi * k₁, 2 * Real.pi * k₂) ∧
        (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) ∈ N' }
  have hBad_null : ∀ (m_ret : ℕ) (k₁ k₂ : ℤ), scheduleArea d (BadOf m_ret k₁ k₂) = 0 := by
    intro m_ret k₁ k₂
    let Bad_tor : Set RadianTorus := { x | (P.i₀, x) ∈ BadOf m_ret k₁ k₂ }
    have hBad_prod : BadOf m_ret k₁ k₂ ⊆ ({P.i₀} : Set (Fin d.period)) ×ˢ Bad_tor := fun z hz => by
      have hj : z.1 = P.i₀ := P.hsh z hz.1
      refine ⟨mem_singleton_iff.mpr hj, ?_⟩
      show (P.i₀, z.2) ∈ BadOf m_ret k₁ k₂; rwa [← hj, Prod.mk.eta]
    obtain ⟨L_F, hLF_nn, hLF_lip⟩ :=
      scheduleLiftIter_lipschitz_on_ball A d P.i₀.val m_ret P.c₀ (P.ρ + (norm2 P.w₀ + 1) * δ₁ + 1)
    let Φ_ts : (ℝ × ℝ) → ℝ × ℝ := fun y =>
      let z := (P.i₀, radianLiftProj y)
      if h : z ∈ BadOf m_ret k₁ k₂ then
        let t := Classical.choose h.2
        borelProjUnstable A d P.m' z t
      else y
    let S_bad : Set (ℝ × ℝ) := torusCanonLift '' Bad_tor
    have hneg_n : ∀ u : ℝ × ℝ, norm2 (-u) = norm2 u := fun u => by
      simpa using norm2_smul' (-1 : ℝ) u
    have hsub_n : ∀ a b : ℝ × ℝ, norm2 (a - b) ≤ norm2 a + norm2 b := fun a b => by
      rw [sub_eq_add_neg]; exact (norm2_add_le' a (-b)).trans_eq (by rw [hneg_n])
    have hK_anti : ∃ K_A : ℝ, 0 ≤ K_A ∧
        ∀ y₁ ∈ S_bad, ∀ y₂ ∈ S_bad, norm2 (y₁ - y₂) ≤ K_A * norm2 (Φ_ts y₁ - Φ_ts y₂) := by
      have hw0_nn := norm2_nonneg' P.w₀
      refine ⟨4 * (1 + (norm2 P.w₀ + 1) * (2 * C_inv * (1 + L_F))), by positivity, ?_⟩
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      set z₁ : Fin d.period × RadianTorus := (P.i₀, x₁)
      set z₂ : Fin d.period × RadianTorus := (P.i₀, x₂)
      have hz₁_bad : z₁ ∈ BadOf m_ret k₁ k₂ := hx₁
      have hz₂_bad : z₂ ∈ BadOf m_ret k₁ k₂ := hx₂
      have hΦ1 : Φ_ts (torusCanonLift x₁) = borelProjUnstable A d P.m' z₁ (Classical.choose hz₁_bad.2) := by
        simp only [Φ_ts, radianLiftProj_torusCanonLift, z₁, hz₁_bad, ↓reduceDIte]
      have hΦ2 : Φ_ts (torusCanonLift x₂) = borelProjUnstable A d P.m' z₂ (Classical.choose hz₂_bad.2) := by
        simp only [Φ_ts, radianLiftProj_torusCanonLift, z₂, hz₂_bad, ↓reduceDIte]
      set t₁ := Classical.choose hz₁_bad.2
      have ht₁_spec := Classical.choose_spec hz₁_bad.2
      set s₁ := Classical.choose ht₁_spec.2
      have hs₁_spec := Classical.choose_spec ht₁_spec.2
      set t₂ := Classical.choose hz₂_bad.2
      have ht₂_spec := Classical.choose_spec hz₂_bad.2
      set s₂ := Classical.choose ht₂_spec.2
      have hs₂_spec := Classical.choose_spec ht₂_spec.2
      set w₁ := borelProjUnstable A d P.m' z₁ t₁
      set w₂ := borelProjUnstable A d P.m' z₂ t₂
      set y₁ := borelProjGamma A d P.m z₁ s₁
      set y₂ := borelProjGamma A d P.m z₂ s₂
      rw [hΦ1, hΦ2]
      have ht₁_δ₀ : t₁ ∈ Icc (-P.δ₀) P.δ₀ := ⟨by linarith [ht₁_spec.1.1, hδ₁_le], by linarith [ht₁_spec.1.2, hδ₁_le]⟩
      have ht₂_δ₀ : t₂ ∈ Icc (-P.δ₀) P.δ₀ := ⟨by linarith [ht₂_spec.1.1, hδ₁_le], by linarith [ht₂_spec.1.2, hδ₁_le]⟩
      have hs₁_δ₀ : s₁ ∈ Icc (-P.δ₀) P.δ₀ := ⟨by linarith [hs₁_spec.1.1, hδ₁_le], by linarith [hs₁_spec.1.2, hδ₁_le]⟩
      have hs₂_δ₀ : s₂ ∈ Icc (-P.δ₀) P.δ₀ := ⟨by linarith [hs₂_spec.1.1, hδ₁_le], by linarith [hs₂_spec.1.2, hδ₁_le]⟩
      have hw_ball : ∀ z ∈ P.piece, ∀ t ∈ Icc (-δ₁) δ₁,
          borelProjUnstable A d P.m' z t ∈ closedBall P.c₀ (P.ρ + (norm2 P.w₀ + 1) * δ₁ + 1) := by
        intro z hz t ht
        rw [mem_closedBall]
        have ht_δ₀ : t ∈ Icc (-P.δ₀) P.δ₀ := ⟨by linarith [ht.1, hδ₁_le], by linarith [ht.2, hδ₁_le]⟩
        have hc1 := P.hU_c1 z hz 0 ⟨by linarith [P.hδ₀_pos], P.hδ₀_pos.le⟩ t ht_δ₀
        rw [P.hU0 z hz, sub_zero] at hc1
        have hstep : norm2 (borelProjUnstable A d P.m' z t - torusCanonLift z.2) ≤ (norm2 P.w₀ + 1) * |t| := by
          have hsp : borelProjUnstable A d P.m' z t - torusCanonLift z.2 =
              ((borelProjUnstable A d P.m' z t - torusCanonLift z.2) - t • P.w₀) + t • P.w₀ := by abel
          rw [hsp]
          have hc1_le : 1 / (32 * (C_inv + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hCinv_pos]
          refine (norm2_add_le' _ _).trans ?_
          rw [norm2_smul']
          have h1 := hc1.trans ((mul_le_mul_of_nonneg_right hc1_le (abs_nonneg t)).trans_eq (one_mul _))
          linarith only [h1]
        have htab : |t| ≤ δ₁ := abs_le.mpr ht
        have htri : norm2 (borelProjUnstable A d P.m' z t - P.c₀) ≤ P.ρ + (norm2 P.w₀ + 1) * δ₁ := by
          have hsp : borelProjUnstable A d P.m' z t - P.c₀ =
              (borelProjUnstable A d P.m' z t - torusCanonLift z.2) + (torusCanonLift z.2 - P.c₀) := by abel
          rw [hsp]
          have h1 := hstep.trans (mul_le_mul_of_nonneg_left htab (by linarith [norm2_nonneg' P.w₀]))
          have h2 := norm2_add_le' (borelProjUnstable A d P.m' z t - torusCanonLift z.2) (torusCanonLift z.2 - P.c₀)
          linarith only [h1, h2, P.hball z hz]
        exact (dist_le_norm2_sub' _ _).trans (by linarith only [htri])
      have hy_diff : norm2 (y₁ - y₂) ≤ L_F * norm2 (w₁ - w₂) := by
        have h1 : y₁ - y₂ = scheduleLiftIter A d P.i₀.val m_ret w₁ -
            scheduleLiftIter A d P.i₀.val m_ret w₂ := by
          rw [hs₁_spec.2.1, hs₂_spec.2.1]; abel
        rw [h1]
        exact hLF_lip w₁ (hw_ball z₁ hz₁_bad.1 t₁ ht₁_spec.1) w₂ (hw_ball z₂ hz₂_bad.1 t₂ ht₂_spec.1)
      -- Recover `max |s₁ - s₂| |t₁ - t₂|` from `(y₁ - y₂) - (w₁ - w₂)` using `linear_frame_solve`
      set Δz := norm2 (torusCanonLift x₁ - torusCanonLift x₂)
      have hts_le : max |s₁ - s₂| |t₁ - t₂| ≤
          2 * C_inv * (norm2 (w₁ - w₂) + norm2 (y₁ - y₂)) +
          (1 / (8 * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz := by
        -- `(s₁ - s₂) • v₀ - (t₁ - t₂) • w₀ = (y₁ - y₂) - (w₁ - w₂) - err`
        let err : ℝ × ℝ :=
          ((borelProjGamma A d P.m z₁ s₁ - borelProjGamma A d P.m z₁ s₂) - (s₁ - s₂) • P.v₀) +
          ((borelProjGamma A d P.m z₁ s₂ - torusCanonLift x₁) - (borelProjGamma A d P.m z₂ s₂ - torusCanonLift x₂)) -
          ((borelProjUnstable A d P.m' z₁ t₁ - borelProjUnstable A d P.m' z₁ t₂) - (t₁ - t₂) • P.w₀) -
          ((borelProjUnstable A d P.m' z₁ t₂ - torusCanonLift x₁) - (borelProjUnstable A d P.m' z₂ t₂ - torusCanonLift x₂))
        have hlin_eq : (s₁ - s₂) • P.v₀ - (t₁ - t₂) • P.w₀ = (y₁ - y₂) - (w₁ - w₂) - err := by
          dsimp only [err, y₁, y₂, w₁, w₂, z₁, z₂]; abel
        have hsol_id : (s₁ - s₂, t₁ - t₂) =
            (det2 ((y₁ - y₂) - (w₁ - w₂) - err) P.w₀ / det2 P.v₀ P.w₀,
             det2 ((y₁ - y₂) - (w₁ - w₂) - err) P.v₀ / det2 P.v₀ P.w₀) := by
          have hdet' : P.v₀.1 * P.w₀.2 - P.v₀.2 * P.w₀.1 ≠ 0 := P.hdet
          rw [← hlin_eq]; ext
          · dsimp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            symm; rw [div_eq_iff hdet']; ring
          · dsimp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            symm; rw [div_eq_iff hdet']; ring
        have hsol_bd := (linear_frame_solve P.v₀ P.w₀ ((y₁ - y₂) - (w₁ - w₂) - err) P.hdet).2
        have hmax_lhs : max |s₁ - s₂| |t₁ - t₂| ≤ C_inv * (norm2 (y₁ - y₂) + norm2 (w₁ - w₂) + norm2 err) := by
          have h1 : max |s₁ - s₂| |t₁ - t₂| ≤ C_inv * norm2 ((y₁ - y₂) - (w₁ - w₂) - err) := by
            have he1 : s₁ - s₂ = det2 ((y₁ - y₂) - (w₁ - w₂) - err) P.w₀ / det2 P.v₀ P.w₀ := congrArg Prod.fst hsol_id
            have he2 : t₁ - t₂ = det2 ((y₁ - y₂) - (w₁ - w₂) - err) P.v₀ / det2 P.v₀ P.w₀ := congrArg Prod.snd hsol_id
            rw [he1, he2]; exact hsol_bd
          have h2 : norm2 ((y₁ - y₂) - (w₁ - w₂) - err) ≤ norm2 (y₁ - y₂) + norm2 (w₁ - w₂) + norm2 err :=
            (hsub_n _ err).trans (add_le_add (hsub_n (y₁ - y₂) (w₁ - w₂)) le_rfl)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hCinv_pos.le)
        have herr_bd : norm2 err ≤
            (2 / (32 * (C_inv + 1))) * max |s₁ - s₂| |t₁ - t₂| +
            (2 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz := by
          have hcS := P.hS_c1 z₁ hz₁_bad.1 s₂ hs₂_δ₀ s₁ hs₁_δ₀
          have hcU := P.hU_c1 z₁ hz₁_bad.1 t₂ ht₂_δ₀ t₁ ht₁_δ₀
          have hlS := P.hS_lip_z z₂ hz₂_bad.1 z₁ hz₁_bad.1 s₂ hs₂_δ₀
          have hlU := P.hU_lip_z z₂ hz₂_bad.1 z₁ hz₁_bad.1 t₂ ht₂_δ₀
          have hs2_ab : |s₂| ≤ δ₁ := abs_le.mpr hs₂_spec.1
          have ht2_ab : |t₂| ≤ δ₁ := abs_le.mpr ht₂_spec.1
          have hlS' : norm2 ((borelProjGamma A d P.m z₁ s₂ - torusCanonLift x₁) -
              (borelProjGamma A d P.m z₂ s₂ - torusCanonLift x₂)) ≤
              (1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz :=
            hlS.trans (mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hs2_ab P.hL_nn).trans hLδ₁) (norm2_nonneg' _))
          have hlU' : norm2 ((borelProjUnstable A d P.m' z₁ t₂ - torusCanonLift x₁) -
              (borelProjUnstable A d P.m' z₂ t₂ - torusCanonLift x₂)) ≤
              (1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz :=
            hlU.trans (mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left ht2_ab P.hL_nn).trans hLδ₁) (norm2_nonneg' _))
          have herr_tri : norm2 err ≤
              norm2 ((borelProjGamma A d P.m z₁ s₁ - borelProjGamma A d P.m z₁ s₂) - (s₁ - s₂) • P.v₀) +
              norm2 ((borelProjGamma A d P.m z₁ s₂ - torusCanonLift x₁) - (borelProjGamma A d P.m z₂ s₂ - torusCanonLift x₂)) +
              norm2 ((borelProjUnstable A d P.m' z₁ t₁ - borelProjUnstable A d P.m' z₁ t₂) - (t₁ - t₂) • P.w₀) +
              norm2 ((borelProjUnstable A d P.m' z₁ t₂ - torusCanonLift x₁) - (borelProjUnstable A d P.m' z₂ t₂ - torusCanonLift x₂)) := by
            dsimp only [err]
            exact (hsub_n _ _).trans (add_le_add ((hsub_n _ _).trans (add_le_add (norm2_add_le' _ _) le_rfl)) le_rfl)
          have hmax1 : |s₁ - s₂| ≤ max |s₁ - s₂| |t₁ - t₂| := le_max_left _ _
          have hmax2 : |t₁ - t₂| ≤ max |s₁ - s₂| |t₁ - t₂| := le_max_right _ _
          have hcS' := hcS.trans (mul_le_mul_of_nonneg_left hmax1 (by positivity))
          have hcU' := hcU.trans (mul_le_mul_of_nonneg_left hmax2 (by positivity))
          have hsum_c : (1 / (32 * (C_inv + 1))) * max |s₁ - s₂| |t₁ - t₂| +
              (1 / (32 * (C_inv + 1))) * max |s₁ - s₂| |t₁ - t₂| =
              (2 / (32 * (C_inv + 1))) * max |s₁ - s₂| |t₁ - t₂| := by ring
          have hsum_l : (1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz +
              (1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz =
              (2 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz := by ring
          linarith only [herr_tri, hcS', hcU', hlS', hlU', hsum_c, hsum_l]
        have hfac1 : C_inv * (2 / (32 * (C_inv + 1))) ≤ 1 / 2 := by
          have hC1 : C_inv / (C_inv + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
          calc C_inv * (2 / (32 * (C_inv + 1))) = (C_inv / (C_inv + 1)) * (1 / 16) := by field_simp; ring
            _ ≤ 1 * (1 / 16) := mul_le_mul_of_nonneg_right hC1 (by norm_num)
            _ ≤ 1 / 2 := by norm_num
        have hfac2 : C_inv * (2 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2))) ≤
            1 / (16 * (norm2 P.v₀ + norm2 P.w₀ + 2)) := by
          have hC1 : C_inv / (C_inv + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
          have hvw : 0 < norm2 P.v₀ + norm2 P.w₀ + 2 := by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]
          calc C_inv * (2 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2)))
              = (C_inv / (C_inv + 1)) * (1 / (32 * (norm2 P.v₀ + norm2 P.w₀ + 2))) := by field_simp; ring
            _ ≤ 1 * (1 / (32 * (norm2 P.v₀ + norm2 P.w₀ + 2))) :=
                mul_le_mul_of_nonneg_right hC1 (by positivity)
            _ ≤ 1 / (16 * (norm2 P.v₀ + norm2 P.w₀ + 2)) := by
                rw [one_mul]; exact one_div_le_one_div_of_le (by positivity) (by linarith only [hvw])
        have hm1 : C_inv * norm2 err ≤ (1 / 2) * max |s₁ - s₂| |t₁ - t₂| +
            (1 / (16 * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz := by
          calc C_inv * norm2 err
              ≤ C_inv * ((2 / (32 * (C_inv + 1))) * max |s₁ - s₂| |t₁ - t₂| +
                  (2 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz) :=
                mul_le_mul_of_nonneg_left herr_bd hCinv_pos.le
            _ = (C_inv * (2 / (32 * (C_inv + 1)))) * max |s₁ - s₂| |t₁ - t₂| +
                (C_inv * (2 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2)))) * Δz := by ring
            _ ≤ (1 / 2) * max |s₁ - s₂| |t₁ - t₂| + (1 / (16 * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz :=
                add_le_add (mul_le_mul_of_nonneg_right hfac1 (le_max_of_le_left (abs_nonneg _)))
                  (mul_le_mul_of_nonneg_right hfac2 (norm2_nonneg' _))
        rw [mul_add, mul_add] at hmax_lhs
        have hvw_ne : norm2 P.v₀ + norm2 P.w₀ + 2 ≠ 0 := by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]
        have h16 : 2 * (1 / (16 * (norm2 P.v₀ + norm2 P.w₀ + 2)) * Δz) =
            1 / (8 * (norm2 P.v₀ + norm2 P.w₀ + 2)) * Δz := by field_simp [hvw_ne]; ring
        have hc_eq : 2 * (C_inv * norm2 (y₁ - y₂) + C_inv * norm2 (w₁ - w₂)) =
            2 * C_inv * (norm2 (w₁ - w₂) + norm2 (y₁ - y₂)) := by ring
        linarith only [hmax_lhs, hm1, h16, hc_eq]
      -- Now recover `Δz` from `w₁ - w₂` and `|t₁ - t₂|`
      have hΔz_step : Δz ≤ 2 * (norm2 (w₁ - w₂) + (norm2 P.w₀ + 1) * |t₁ - t₂|) := by
        have hsplit : torusCanonLift x₁ - torusCanonLift x₂ =
            (w₁ - w₂) -
            ((borelProjUnstable A d P.m' z₁ t₁ - borelProjUnstable A d P.m' z₁ t₂) - (t₁ - t₂) • P.w₀) -
            (t₁ - t₂) • P.w₀ -
            ((borelProjUnstable A d P.m' z₁ t₂ - torusCanonLift x₁) -
              (borelProjUnstable A d P.m' z₂ t₂ - torusCanonLift x₂)) := by
          dsimp only [w₁, w₂, z₁, z₂]; abel
        have hc1 := P.hU_c1 z₁ hz₁_bad.1 t₂ ht₂_δ₀ t₁ ht₁_δ₀
        have hc1_le : 1 / (32 * (C_inv + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hCinv_pos]
        have hlU := P.hU_lip_z z₂ hz₂_bad.1 z₁ hz₁_bad.1 t₂ ht₂_δ₀
        have hL_half : P.L_tot * |t₂| ≤ 1 / 2 := by
          have ht2_ab : |t₂| ≤ δ₁ := abs_le.mpr ht₂_spec.1
          have h1 : P.L_tot * |t₂| ≤ 1 / (64 * (C_inv + 1) * (norm2 P.v₀ + norm2 P.w₀ + 2)) :=
            (mul_le_mul_of_nonneg_left ht2_ab P.hL_nn).trans hLδ₁
          refine h1.trans ?_
          have hvw : 2 ≤ norm2 P.v₀ + norm2 P.w₀ + 2 := by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]
          rw [one_div_le_one_div (by nlinarith only [hCinv_pos, hvw]) (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [hCinv_pos, hvw]
        have htri : Δz ≤ norm2 (w₁ - w₂) +
            norm2 ((borelProjUnstable A d P.m' z₁ t₁ - borelProjUnstable A d P.m' z₁ t₂) - (t₁ - t₂) • P.w₀) +
            norm2 ((t₁ - t₂) • P.w₀) +
            norm2 ((borelProjUnstable A d P.m' z₁ t₂ - torusCanonLift x₁) -
              (borelProjUnstable A d P.m' z₂ t₂ - torusCanonLift x₂)) := by
          dsimp only [Δz]; rw [hsplit]
          exact (hsub_n _ _).trans (add_le_add ((hsub_n _ _).trans (add_le_add (hsub_n _ _) le_rfl)) le_rfl)
        rw [norm2_smul'] at htri
        have hl2 : norm2 ((borelProjUnstable A d P.m' z₁ t₂ - torusCanonLift x₁) -
            (borelProjUnstable A d P.m' z₂ t₂ - torusCanonLift x₂)) ≤ (1 / 2) * Δz :=
          hlU.trans (mul_le_mul_of_nonneg_right hL_half (norm2_nonneg' _))
        have hc1' : norm2 ((borelProjUnstable A d P.m' z₁ t₁ - borelProjUnstable A d P.m' z₁ t₂) - (t₁ - t₂) • P.w₀) ≤
            |t₁ - t₂| := hc1.trans ((mul_le_mul_of_nonneg_right hc1_le (abs_nonneg _)).trans_eq (one_mul _))
        linarith only [htri, hl2, hc1']
      have ht_le : |t₁ - t₂| ≤ 2 * C_inv * ((1 + L_F) * norm2 (w₁ - w₂)) +
          (1 / (8 * (norm2 P.v₀ + norm2 P.w₀ + 2))) * Δz := by
        have h1 := (le_max_right |s₁ - s₂| |t₁ - t₂|).trans hts_le
        have h2 : norm2 (w₁ - w₂) + norm2 (y₁ - y₂) ≤ (1 + L_F) * norm2 (w₁ - w₂) := by
          linarith only [hy_diff]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * C_inv)
        linarith only [h1, h3]
      have hvw_ratio : 2 * (norm2 P.w₀ + 1) * (1 / (8 * (norm2 P.v₀ + norm2 P.w₀ + 2))) ≤ 1 / 2 := by
        have hvw_pos : 0 < norm2 P.v₀ + norm2 P.w₀ + 2 := by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]
        have hnum : norm2 P.w₀ + 1 ≤ norm2 P.v₀ + norm2 P.w₀ + 2 := by linarith [norm2_nonneg' P.v₀]
        calc 2 * (norm2 P.w₀ + 1) * (1 / (8 * (norm2 P.v₀ + norm2 P.w₀ + 2)))
            = ((norm2 P.w₀ + 1) / (norm2 P.v₀ + norm2 P.w₀ + 2)) * (1 / 4) := by field_simp; ring
          _ ≤ 1 * (1 / 4) := mul_le_mul_of_nonneg_right ((div_le_one hvw_pos).mpr hnum) (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      have hsub_tot : Δz ≤ 2 * norm2 (w₁ - w₂) +
          2 * (norm2 P.w₀ + 1) * (2 * C_inv * ((1 + L_F) * norm2 (w₁ - w₂))) + (1 / 2) * Δz := by
        have h1 := mul_le_mul_of_nonneg_left ht_le (by linarith [norm2_nonneg' P.w₀] : 0 ≤ 2 * (norm2 P.w₀ + 1))
        have h2 := mul_le_mul_of_nonneg_right hvw_ratio (norm2_nonneg' (torusCanonLift x₁ - torusCanonLift x₂))
        linarith only [hΔz_step, h1, h2]
      have hfinal_eq : 2 * (2 * norm2 (w₁ - w₂) +
          2 * (norm2 P.w₀ + 1) * (2 * C_inv * ((1 + L_F) * norm2 (w₁ - w₂)))) =
          4 * (1 + (norm2 P.w₀ + 1) * (2 * C_inv * (1 + L_F))) * norm2 (w₁ - w₂) := by ring
      linarith only [hsub_tot, hfinal_eq]
    obtain ⟨K_A, hKA_nn, hanti_ts⟩ := hK_anti
    have hS_sub : S_bad ⊆ S_bad ∩ Φ_ts ⁻¹' (radianLiftProj ⁻¹' N_sh) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      show (P.i₀, radianLiftProj (Φ_ts (torusCanonLift x))) ∈ N'
      have hx' : (P.i₀, x) ∈ BadOf m_ret k₁ k₂ := hx
      simp only [Φ_ts, radianLiftProj_torusCanonLift, hx', ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec hx'.2).2).2.2
    have hS_vol0 : (volume : Measure (ℝ × ℝ)) S_bad = 0 :=
      measure_mono_null hS_sub (volume_R2_eq_zero_of_antilipschitz hKA_nn hanti_ts hNlift_null)
    -- Lift `volume S_bad = 0` to `radianArea Bad_tor = 0` via measurable superset
    obtain ⟨S_m, hSm_sub, hSm_meas, hSm_null⟩ := exists_measurable_superset_of_null hS_vol0
    let Bad_m : Set RadianTorus := torusCanonLift ⁻¹' S_m
    have hBadm_meas : MeasurableSet Bad_m := hSm_meas.preimage measurable_torusCanonLift
    have hBadm_rad0 : radianArea Bad_m = 0 := by
      rw [radianArea_eq_zero_iff_volume_lift hBadm_meas]
      exact measure_mono_null (image_preimage_subset _ _) hSm_null
    have hBad_tor_sub : Bad_tor ⊆ Bad_m := fun x hx => hSm_sub ⟨x, hx, rfl⟩
    have hBad_tor_0 : radianArea Bad_tor = 0 := measure_mono_null hBad_tor_sub hBadm_rad0
    refine measure_mono_null hBad_prod ?_
    change ((scheduleSheetMeasure d).prod radianArea) (({P.i₀} : Set (Fin d.period)) ×ˢ Bad_tor) = 0
    rw [Measure.prod_prod, hBad_tor_0, mul_zero]
  -- Countable union over `(m_ret, k₁, k₂) : ℕ × ℤ × ℤ`
  have hae_all : ∀ᵐ z ∂scheduleArea d, ∀ p : ℕ × ℤ × ℤ, z ∉ BadOf p.1 p.2.1 p.2.2 :=
    ae_all_iff.mpr fun p => ae_iff.mpr (by simpa using hBad_null p.1 p.2.1 p.2.2)
  filter_upwards [hae_all] with z hz_good hzP m_ret _hm_pos t ht s hs hret_eq hzN
  have hproj_eq : radianLiftProj (scheduleLiftIter A d P.i₀.val m_ret (borelProjUnstable A d P.m' z t)) =
      radianLiftProj (borelProjGamma A d P.m z s) := by
    have hp := scheduleLiftIter_proj A d P.i₀ m_ret (borelProjUnstable A d P.m' z t)
    rw [hret_eq] at hp
    exact (congrArg Prod.snd hp).symm
  have hk_ex : ∃ k₁ k₂ : ℤ,
      scheduleLiftIter A d P.i₀.val m_ret (borelProjUnstable A d P.m' z t) =
        borelProjGamma A d P.m z s + (2 * Real.pi * k₁, 2 * Real.pi * k₂) := by
    have h1 := congrArg Prod.fst hproj_eq; have h2 := congrArg Prod.snd hproj_eq
    dsimp only [radianLiftProj] at h1 h2
    rw [QuotientAddGroup.eq] at h1 h2
    obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
    simp only [zsmul_eq_mul] at hk₁ hk₂
    exact ⟨-k₁, -k₂, by ext <;> simp only [Prod.fst_add, Prod.snd_add, Int.cast_neg] <;> linarith⟩
  obtain ⟨k₁, k₂, hk_eq⟩ := hk_ex
  exact hz_good (m_ret, k₁, k₂) ⟨hzP, t, ht, s, hs, hk_eq, hN_sub hzN⟩

end SmallParameterStandardMap.Rigidity.R09
