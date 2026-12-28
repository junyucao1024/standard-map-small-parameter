module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2a2_CanonPhysVel

@[expose] public section

/-!
# `R18` Step 7b1b4b2b2a: Bounded Pigeonhole, Uniform Evaluation & One-Step Inward Lift

Exports lightweight deterministic building blocks for `Step7b1b4b2b2b_MontelIdent` and
`Step7b1b4b2b2c_ArmDispConv`:
1. `exists_subseq_const_of_le`: pigeonhole extraction of a constant subsequence from any bounded
   `ℕ`-valued sequence.
2. `tendsto_eval_of_tendstoUniformlyOn`: `f_n(t_n) → g(τ)` under uniform convergence on `K` and
   `t_n → τ`.
3. `limX_fst_eq`: constancy of the action coordinate along `limX w k` for `w ∈ GoodLim`.
4. `inward_centered_step_one`: single-step bridge from `limitingCenteredPhysicalStep` on real
   displacements to `scheduleLift` in inward coordinates (avoiding a global `∀ k : ℤ` assumption).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Pigeonhole extraction of a constant subsequence from any bounded `ℕ`-valued sequence. -/
lemma exists_subseq_const_of_le {a : ℕ → ℕ} {B : ℕ} (h : ∀ n, a n ≤ B) :
    ∃ (ψ : ℕ → ℕ) (c : ℕ), StrictMono ψ ∧ c ≤ B ∧ ∀ n, a (ψ n) = c := by
  have hinf : ∃ c ≤ B, ∀ N : ℕ, ∃ n ≥ N, a n = c := by
    by_contra hall
    push Not at hall
    choose f hf using hall
    let M : ℕ := (Finset.range (B + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos B)⟩
      (fun c => if hc : c ≤ B then f c hc else 0)
    have hle : a M ≤ B := h M
    have hge : f (a M) hle ≤ M := by
      have hmem : a M ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have := Finset.le_sup' (f := fun c => if hc : c ≤ B then f c hc else 0) hmem
      simpa only [hle, ↓reduceDIte] using this
    exact hf (a M) hle M hge rfl
  obtain ⟨c, hcB, hinf_c⟩ := hinf
  let ψ : ℕ → ℕ := Nat.rec (hinf_c 0).choose (fun _ prev => (hinf_c (prev + 1)).choose)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => by
    have h1 : ψ k + 1 ≤ (hinf_c (ψ k + 1)).choose := (hinf_c (ψ k + 1)).choose_spec.1
    change ψ k < (hinf_c (ψ k + 1)).choose; omega
  have hψ_eq : ∀ n, a (ψ n) = c := fun n => by
    cases n with
    | zero => exact (hinf_c 0).choose_spec.2
    | succ m => exact (hinf_c (ψ m + 1)).choose_spec.2
  exact ⟨ψ, c, hψ_mono, hcB, hψ_eq⟩

/-- Evaluation convergence `f n (t n) → g τ` under `TendstoUniformlyOn f g atTop K`,
`ContinuousAt g τ`, `t n ∈ K` eventually, and `t n → τ`. -/
lemma tendsto_eval_of_tendstoUniformlyOn {f : ℕ → ℂ → ℂ × ℂ} {g : ℂ → ℂ × ℂ}
    {K : Set ℂ} {t : ℕ → ℂ} {τ : ℂ}
    (hu : TendstoUniformlyOn f g atTop K) (hgc : ContinuousAt g τ)
    (hmem : ∀ᶠ n in atTop, t n ∈ K) (ht : Tendsto t atTop (𝓝 τ)) :
    Tendsto (fun n => f n (t n)) atTop (𝓝 (g τ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ n in atTop, ∀ x ∈ K, dist (g x) (f n x) < ε / 2 :=
    (Metric.tendstoUniformlyOn_iff.mp hu) (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ n in atTop, dist (g (t n)) (g τ) < ε / 2 :=
    (hgc.tendsto.comp ht).eventually (Metric.ball_mem_nhds (g τ) (half_pos hε))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and (h2.and hmem))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hu_n, hc_n, hm_n⟩ := hN n hn
  calc dist (f n (t n)) (g τ)
      ≤ dist (f n (t n)) (g (t n)) + dist (g (t n)) (g τ) := dist_triangle _ _ _
    _ = dist (g (t n)) (f n (t n)) + dist (g (t n)) (g τ) := by rw [dist_comm (f n _)]
    _ < ε / 2 + ε / 2 := add_lt_add (hu_n (t n) hm_n) hc_n
    _ = ε := add_halves ε

/-- Constancy of the action coordinate `(limX w k).1 = (limX w 0).1` for any `w ∈ GoodLim`. -/
lemma limX_fst_eq {D_plus D_minus C₁ C : ℝ} {hC : 0 < C}
    {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (k : ℤ) :
    (limX w k).1 = (limX w 0).1 := by
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hlim_step : ∀ j : ℤ, limX w (j + 1) = limitingMap D_plus D_minus (limX w j) := fun j => by
    rw [hw.2.1 (j + 1), hw.2.1 j]; exact (limSys D_plus D_minus hC).orb_add_one hG0 j
  have hf : ∀ m : ℕ, (limX w (m : ℤ)).1 = (limX w 0).1 := fun m => by
    induction m with
    | zero => rfl
    | succ s ih =>
      rw [show ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 by push_cast; rfl, hlim_step, limitingMap_fst, ih]
  have hb : ∀ m : ℕ, (limX w (-(m : ℤ))).1 = (limX w 0).1 := fun m => by
    induction m with
    | zero => rfl
    | succ s ih =>
      have h1 := hlim_step (-((s + 1 : ℕ) : ℤ))
      rw [show -((s + 1 : ℕ) : ℤ) + 1 = -(s : ℤ) by push_cast; ring] at h1
      exact (limitingMap_fst D_plus D_minus _ ▸ (congrArg Prod.fst h1).symm).trans ih
  by_cases hk : 0 ≤ k
  · have := hf k.toNat; rwa [Int.toNat_of_nonneg hk] at this
  · have := hb (-k).toNat; rwa [show -(((-k).toNat : ℤ)) = k by omega] at this

/-- Single-step bridge from `limitingCenteredPhysicalStep` on real displacements to `scheduleLift`
in inward coordinates (for one inward step `r → r + 1`, avoiding a global `∀ k : ℤ` assumption). -/
theorem inward_centered_step_one {D_plus D_minus C C₁ : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = (limInwardState isLeft (limX w 0)).2.2)
    (r : ℕ) {ζ_curr ζ_next : ℝ × ℝ}
    (hstep : ∀ qk pk : ℝ,
      if isLeft then
        (((qk : RadianCircle), (pk : RadianCircle)) = (limX w (r : ℤ)).2.2 →
          ((ζ_next.1 : ℂ), (ζ_next.2 : ℂ)) =
            limitingCenteredPhysicalStep D_plus D_minus (limX w (r : ℤ)).1 (limX w (r : ℤ)).2.1 qk pk
              ((ζ_curr.1 : ℂ), (ζ_curr.2 : ℂ)))
      else
        (((qk : RadianCircle), (pk : RadianCircle)) = (limX w (-((r + 1 : ℕ) : ℤ))).2.2 →
          ((ζ_curr.1 : ℂ), (ζ_curr.2 : ℂ)) =
            limitingCenteredPhysicalStep D_plus D_minus (limX w (-((r + 1 : ℕ) : ℤ))).1
              (limX w (-((r + 1 : ℕ) : ℤ))).2.1 qk pk ((ζ_next.1 : ℂ), (ζ_next.2 : ℂ)))) :
    let w₀ := limInwardState isLeft (limX w 0)
    let lbl := limLabel hDp hDm isLeft w₀
    let i₀ : ℤ := (limIdxValAt w₀.1 w₀.2.1 : ℤ)
    let z_inw := inwardBaseLift hDp hDm isLeft w z₀
    z_inw ((r + 1 : ℕ) : ℤ) + matApp (limInwardFrameInv isLeft w₀.1) ζ_next =
      scheduleLift lbl.scale lbl.schedule (i₀ + (r : ℤ))
        (z_inw (r : ℤ) + matApp (limInwardFrameInv isLeft w₀.1) ζ_curr) := by
  intro w₀ lbl i₀ z_inw
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hs0 : (limX w 0).1 ≠ 0 := hG0.1
  have hw₀_s : w₀.1 = (limX w 0).1 := by cases isLeft <;> rfl
  have hw₀_ne : w₀.1 ≠ 0 := hw₀_s.symm ▸ hs0
  have hlim_step : ∀ k : ℤ, limX w (k + 1) = limitingMap D_plus D_minus (limX w k) := fun k => by
    rw [hw.2.1 (k + 1), hw.2.1 k]; exact (limSys D_plus D_minus hC).orb_add_one hG0 k
  have hx_s : ∀ k : ℤ, (limX w k).1 = w₀.1 := fun k => (limX_fst_eq hw k).trans hw₀_s.symm
  have hinw_step : ∀ m : ℕ,
      limInwardState isLeft (limX w (if isLeft then ((m + 1 : ℕ) : ℤ) else -((m + 1 : ℕ) : ℤ))) =
        limitingMap D_plus D_minus (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))) := fun m => by
    cases isLeft
    · simp only [limInwardState, Bool.false_eq_true, ↓reduceIte]
      have h1 := hlim_step (-((m + 1 : ℕ) : ℤ)); rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at h1
      have h2 := congrArg (limitingInvMap D_plus D_minus) h1; rw [limitingInvMap_left_inv] at h2
      rw [← h2, limitingRightRev_limitingInvMap D_plus D_minus (by rw [hx_s]; exact hw₀_ne)]
    · simp only [limInwardState, ↓reduceIte, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl]
      exact hlim_step (m : ℤ)
  have hmod_nat : ∀ m : ℕ, (limIdxValAt w₀.1 w₀.2.1 + m) % lbl.schedule.period =
      limIdxValAt w₀.1 (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 := fun m => by
    induction m with
    | zero =>
      simp only [add_zero]
      have hlt : limIdxValAt w₀.1 w₀.2.1 < lbl.schedule.period := by
        dsimp only [lbl, limLabel, limSchedule, limIdxValAt]
        split_ifs <;> simp [SineSchedule.period]
      simpa only [Nat.cast_zero, neg_zero, ite_self] using Nat.mod_eq_of_lt hlt
    | succ k ih =>
      have hper : lbl.schedule.period = if 0 < w₀.1 then 1 else 2 := by
        dsimp only [lbl, limLabel, limSchedule]; split_ifs <;> rfl
      rw [hinw_step k]; rw [hper] at ih ⊢
      have hk_s : (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).1 = w₀.1 := by
        cases isLeft <;> simp [limInwardState, limitingRightRev, hx_s]
      by_cases hpos : 0 < w₀.1
      · simp [hpos, limIdxValAt, Nat.mod_one]
      · simp only [hpos, ↓reduceIte, limIdxValAt, limitingMap, hk_s, hw₀_ne] at ih ⊢
        cases hsh : (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).2.1 <;>
          simp only [hsh, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> omega
  have hkick_nat : ∀ m : ℕ, lbl.scale * lbl.schedule.entry (i₀ + (m : ℤ)).natAbs =
      2 * Real.pi * (sheetD D_plus D_minus (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 / |w₀.1|) := fun m => by
    have hnat : (i₀ + (m : ℤ)).natAbs = limIdxValAt w₀.1 w₀.2.1 + m := by dsimp only [i₀]; omega
    rw [hnat, ← sineSchedule_entry_mod, hmod_nat m]
    have hsh_pos : 0 < w₀.1 → ∀ k : ℕ, (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).2.1 = w₀.2.1 := fun hpos k => by
      induction k with
      | zero => simp [w₀]
      | succ s ih =>
        have hs1 : (limInwardState isLeft (limX w (if isLeft then (s : ℤ) else -(s : ℤ)))).1 = w₀.1 := by
          cases isLeft <;> simp [limInwardState, limitingRightRev, hx_s]
        rw [hinw_step s]; simp only [limitingMap, hs1, hw₀_ne, hpos, ↓reduceIte]; exact ih
    dsimp only [lbl, limLabel, limScale, limSchedule, limIdxValAt, SineSchedule.entry]
    by_cases hpos : 0 < w₀.1
    · simp only [hpos, hw₀_ne, ↓reduceIte, sheetD, abs_of_pos hpos, mul_one, hsh_pos hpos m]; ring
    · have hneg : w₀.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw₀_ne
      cases hsh : (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1
      · simp only [hpos, hw₀_ne, ↓reduceIte, sheetD, abs_of_neg hneg, Bool.false_eq_true]
        change (2 * Real.pi * D_plus / -w₀.1) * (D_minus / D_plus) = 2 * Real.pi * (D_minus / -w₀.1)
        field_simp [hDp.ne', hneg.ne]
      · simp only [hpos, hw₀_ne, ↓reduceIte, sheetD, abs_of_neg hneg]
        change (2 * Real.pi * D_plus / -w₀.1) * 1 = 2 * Real.pi * (D_plus / -w₀.1); ring
  have hproj_inw : ∀ m : ℕ, radianLiftProj (z_inw (m : ℤ)) =
      (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.2 := fun m => by
    induction m with
    | zero => simpa [z_inw, inwardBaseLift_zero] using hz₀
    | succ k ih =>
      rw [hinw_step k]
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl]
      dsimp only [z_inw]; rw [inwardBaseLift_step]
      have hk_s : (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).1 = w₀.1 := by
        cases isLeft <;> simp [limInwardState, limitingRightRev, hx_s]
      have hq1 := congrArg Prod.fst ih; have hp1 := congrArg Prod.snd ih
      dsimp only [radianLiftProj] at hq1 hp1
      dsimp only [scheduleLift, radianLiftProj, limitingMap]
      simp only [hk_s, hw₀_ne, ↓reduceIte]
      change (((2 * (z_inw (k : ℤ)).1 + lbl.scale * lbl.schedule.entry (i₀ + (k : ℤ)).natAbs * Real.sin (z_inw (k : ℤ)).1 -
          (z_inw (k : ℤ)).2 : ℝ) : RadianCircle), ((z_inw (k : ℤ)).1 : RadianCircle)) = _
      rw [hkick_nat k]
      simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
        show 2 * (z_inw (k : ℤ)).1 = (z_inw (k : ℤ)).1 + (z_inw (k : ℤ)).1 by ring,
        hq1, hp1, ← sineRad_coe]
      refine Prod.ext ?_ rfl; dsimp only; abel
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hdetA : (actionFrame w₀.1).det ≠ 0 := by rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hw₀_ne) (pow_ne_zero 2 hpi)
  have hinvA : (actionFrame w₀.1)⁻¹ * actionFrame w₀.1 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA)
  have hstep_z : z_inw ((r + 1 : ℕ) : ℤ) = scheduleLift lbl.scale lbl.schedule (i₀ + (r : ℤ)) (z_inw (r : ℤ)) := by
    rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl]; exact inwardBaseLift_step hDp hDm isLeft w z₀ (r : ℤ)
  have hkick_r := hkick_nat r
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstep hkick_r ⊢
    have hproj_next := hproj_inw (r + 1)
    have hproj_k : (((-(z_inw ((r + 1 : ℕ) : ℤ)).2 : ℝ) : RadianCircle), ((-(z_inw ((r + 1 : ℕ) : ℤ)).1 : ℝ) : RadianCircle)) =
        (limX w (-((r + 1 : ℕ) : ℤ))).2.2 := by
      simp only [Bool.false_eq_true, ↓reduceIte, radianLiftProj, limInwardState, limitingRightRev] at hproj_next
      have hfst := congrArg Prod.fst hproj_next; have hsnd := congrArg Prod.snd hproj_next
      dsimp only at hfst hsnd
      refine Prod.ext ?_ ?_
      · dsimp only; rw [QuotientAddGroup.mk_neg, hsnd, neg_neg]
      · dsimp only; rw [QuotientAddGroup.mk_neg, hfst, neg_neg]
    have hsc := hstep (-(z_inw ((r + 1 : ℕ) : ℤ)).2) (-(z_inw ((r + 1 : ℕ) : ℤ)).1) hproj_k
    rw [hx_s] at hsc
    have hsh_eq : (limX w (-((r + 1 : ℕ) : ℤ))).2.1 = (limInwardState false (limX w (-(r : ℤ)))).2.1 := by
      have h1 := hlim_step (-((r + 1 : ℕ) : ℤ)); rw [show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by push_cast; ring] at h1
      have hs1 := hx_s (-((r + 1 : ℕ) : ℤ))
      simp only [limInwardState, Bool.false_eq_true, ↓reduceIte, limitingRightRev, h1, limitingMap, hs1, hw₀_ne]
      by_cases hpos : 0 < w₀.1 <;> simp [hpos]
    rw [hsh_eq] at hsc
    have hstep_ang := congrArg (matAppComplex (actionFrame w₀.1)⁻¹) hsc
    dsimp only [limitingCenteredPhysicalStep, limitingComplexStep] at hstep_ang
    rw [← matAppComplex_mul, hinvA, matAppComplex_one] at hstep_ang
    set u_k := matApp (actionFrame w₀.1)⁻¹ ζ_next
    set u_n := matApp (actionFrame w₀.1)⁻¹ ζ_curr
    have huk : matAppComplex (actionFrame w₀.1)⁻¹ ((ζ_next.1 : ℂ), (ζ_next.2 : ℂ)) = ((u_k.1 : ℂ), (u_k.2 : ℂ)) := by
      ext <;> simp [matAppComplex, matApp, u_k]
    have hun : matAppComplex (actionFrame w₀.1)⁻¹ ((ζ_curr.1 : ℂ), (ζ_curr.2 : ℂ)) = ((u_n.1 : ℂ), (u_n.2 : ℂ)) := by
      ext <;> simp [matAppComplex, matApp, u_n]
    rw [huk, hun] at hstep_ang
    have hre1 : u_n.1 = 2 * u_k.1 - u_k.2 +
        (2 * Real.pi * (sheetD D_plus D_minus (limInwardState false (limX w (-(r : ℤ)))).2.1 / |w₀.1|)) *
          (Real.sin (-(z_inw ((r + 1 : ℕ) : ℤ)).2 + u_k.1) - Real.sin (-(z_inw ((r + 1 : ℕ) : ℤ)).2)) := by
      have h1 := congrArg Prod.fst hstep_ang; dsimp only at h1
      exact Complex.ofReal_injective (by rw [h1]; push_cast; ring)
    have hre2 : u_n.2 = u_k.1 := Complex.ofReal_injective (by have h2 := congrArg Prod.snd hstep_ang; dsimp only at h2; rw [h2]; ring)
    have hz2 : (z_inw ((r + 1 : ℕ) : ℤ)).2 = (z_inw (r : ℤ)).1 := congrArg Prod.snd hstep_z
    have hz1 : (z_inw ((r + 1 : ℕ) : ℤ)).1 =
        2 * (z_inw (r : ℤ)).1 + lbl.scale * lbl.schedule.entry (i₀ + (r : ℤ)).natAbs * Real.sin (z_inw (r : ℤ)).1 -
          (z_inw (r : ℤ)).2 := congrArg Prod.fst hstep_z
    have hrev_app : ∀ v : ℝ × ℝ, matApp (limInwardFrameInv false w₀.1) v =
        (-(matApp (actionFrame w₀.1)⁻¹ v).2, -(matApp (actionFrame w₀.1)⁻¹ v).1) := fun v => by
      simp only [limInwardFrameInv, Bool.false_eq_true, ↓reduceIte]
      rw [← actionFrame_inv_eq hw₀_ne]
      change sl2MatApp (_ * _) _ = _; rw [sl2MatApp_mul]
      ext <;> simp [sl2MatApp, matApp, reversalFrame]
    dsimp only [scheduleLift]
    rw [hrev_app, hrev_app]
    change ((z_inw ((r + 1 : ℕ) : ℤ)).1 + -u_k.2, (z_inw ((r + 1 : ℕ) : ℤ)).2 + -u_k.1) =
      (2 * ((z_inw (r : ℤ)).1 + -u_n.2) + lbl.scale * lbl.schedule.entry (i₀ + (r : ℤ)).natAbs *
        Real.sin ((z_inw (r : ℤ)).1 + -u_n.2) - ((z_inw (r : ℤ)).2 + -u_n.1), (z_inw (r : ℤ)).1 + -u_n.2)
    rw [hz1, hz2, hre2, hre1, ← hkick_r, hz2,
      show Real.sin (-(z_inw (r : ℤ)).1 + u_k.1) = -Real.sin ((z_inw (r : ℤ)).1 + -u_k.1) by rw [← Real.sin_neg]; congr 1; ring,
      Real.sin_neg]
    ext
    · dsimp only; ring
    · rfl
  · simp only [↓reduceIte] at hstep hkick_r ⊢
    simp only [limInwardState, ↓reduceIte] at hkick_r
    have hsc := hstep (z_inw (r : ℤ)).1 (z_inw (r : ℤ)).2 (by simpa only [↓reduceIte, limInwardState, radianLiftProj] using hproj_inw r)
    rw [hx_s] at hsc
    have hstep_ang := congrArg (matAppComplex (actionFrame w₀.1)⁻¹) hsc
    dsimp only [limitingCenteredPhysicalStep, limitingComplexStep] at hstep_ang
    rw [← matAppComplex_mul, hinvA, matAppComplex_one] at hstep_ang
    set u_i := matApp (actionFrame w₀.1)⁻¹ ζ_curr
    set u_n := matApp (actionFrame w₀.1)⁻¹ ζ_next
    have hui : matAppComplex (actionFrame w₀.1)⁻¹ ((ζ_curr.1 : ℂ), (ζ_curr.2 : ℂ)) = ((u_i.1 : ℂ), (u_i.2 : ℂ)) := by
      ext <;> simp [matAppComplex, matApp, u_i]
    have hun : matAppComplex (actionFrame w₀.1)⁻¹ ((ζ_next.1 : ℂ), (ζ_next.2 : ℂ)) = ((u_n.1 : ℂ), (u_n.2 : ℂ)) := by
      ext <;> simp [matAppComplex, matApp, u_n]
    rw [hui, hun] at hstep_ang
    have hre1 : u_n.1 = 2 * u_i.1 - u_i.2 +
        (2 * Real.pi * (sheetD D_plus D_minus (limX w (r : ℤ)).2.1 / |w₀.1|)) *
          (Real.sin ((z_inw (r : ℤ)).1 + u_i.1) - Real.sin (z_inw (r : ℤ)).1) := by
      have h1 := congrArg Prod.fst hstep_ang; dsimp only at h1
      exact Complex.ofReal_injective (by
        rw [h1]; push_cast
        rw [show ((z_inw (r : ℤ)).1 : ℂ) + (u_i.1 : ℂ) = (((z_inw (r : ℤ)).1 + u_i.1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_sin, ← Complex.ofReal_sin]
        push_cast; ring)
    have hre2 : u_n.2 = u_i.1 := Complex.ofReal_injective (by have h2 := congrArg Prod.snd hstep_ang; dsimp only at h2; rw [h2]; ring)
    have hinv_eq : limInwardFrameInv true w₀.1 = (actionFrame w₀.1)⁻¹ := by rw [limInwardFrameInv_eq hw₀_ne]; rfl
    dsimp only [scheduleLift]
    rw [hinv_eq, hstep_z]
    change (2 * (z_inw (r : ℤ)).1 + lbl.scale * lbl.schedule.entry (i₀ + (r : ℤ)).natAbs * Real.sin (z_inw (r : ℤ)).1 -
        (z_inw (r : ℤ)).2 + u_n.1, (z_inw (r : ℤ)).1 + u_n.2) =
      (2 * ((z_inw (r : ℤ)).1 + u_i.1) + lbl.scale * lbl.schedule.entry (i₀ + (r : ℤ)).natAbs *
        Real.sin ((z_inw (r : ℤ)).1 + u_i.1) - ((z_inw (r : ℤ)).2 + u_i.2), (z_inw (r : ℤ)).1 + u_i.1)
    rw [hre1, hre2, ← hkick_r]
    ext
    · dsimp only; ring
    · rfl

end

end SmallParameterStandardMap.TwoPeak.R18
