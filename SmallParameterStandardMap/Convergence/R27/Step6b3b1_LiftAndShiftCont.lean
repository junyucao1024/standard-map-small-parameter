module

public import SmallParameterStandardMap.Convergence.R27.Step6b3_DeterministicMagLimit

@[expose] public section

/-!
# R27 Step 6b3b1 (`2π`-Integer Shift Equivariance, Near Lifts, and Code-Shift Continuity)

Helper lemmas for the deterministic magnification subsequence identification (`R26` L165–172):
1. `linShift` & `scheduleLiftIter_add_linShift` & `scheduleLiftDerivIter_add_linShift`: exact
   `2π`-integer-shift equivariance of `scheduleLiftIter` and invariance of `scheduleLiftDerivIter`,
   eliminating any `canonicalRadianLift` branch-cut discontinuity at `0 mod 2π`.
2. `exists_near_lift_circle` & `exists_near_lift_torus`: lifts a convergent sequence in
   `RadianTorus` to a convergent sequence in `ℝ × ℝ` differing by `linShift 0 a b`.
3. `exists_subseq_const_of_mem_Icc`: pigeonhole constant-subsequence extraction on `Finset.Icc`.
4. `continuous_scheduleLiftIter`, `continuous_scheduleLiftDerivIter_app`,
   `continuous_scheduleLiftInvIter`, and `tendsto_shiftDate_encode`.
-/

namespace SmallParameterStandardMap.R27.Step6

open Filter Set Metric Topology Finset
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-! ## 1. `2π`-integer-shift equivariance, near lifts, and pigeonhole subsequence -/

/-- Linear `2π`-integer shift propagated along the standard map: at step `j`,
`((j + 1) a - j b, j a - (j - 1) b) * (2π)`. -/
noncomputable def linShift (j : ℕ) (a b : ℤ) : ℝ × ℝ :=
  ((2 * Real.pi) * ((((j : ℤ) + 1) * a - (j : ℤ) * b : ℤ) : ℝ),
   (2 * Real.pi) * (((j : ℤ) * a - ((j : ℤ) - 1) * b : ℤ) : ℝ))

lemma radianLiftProj_add_linShift (z : ℝ × ℝ) (j : ℕ) (a b : ℤ) :
    radianLiftProj (z + linShift j a b) = radianLiftProj z := by
  have hzero : ∀ n : ℤ, ((2 * Real.pi * (n : ℝ) : ℝ) : RadianCircle) = 0 := fun n => by
    have hmul : (2 * Real.pi * (n : ℝ) : ℝ) = n • (2 * Real.pi) := by rw [zsmul_eq_mul, mul_comm]
    rw [hmul, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]
  unfold radianLiftProj linShift
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add]
  · rw [QuotientAddGroup.mk_add, hzero, add_zero]
  · rw [QuotientAddGroup.mk_add, hzero, add_zero]

lemma scheduleLiftIter_add_linShift (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℝ × ℝ) (a b : ℤ) :
    ∀ j : ℕ, scheduleLiftIter A d i₀ j (z + linShift 0 a b) =
      scheduleLiftIter A d i₀ j z + linShift j a b
  | 0 => rfl
  | j + 1 => by
      change scheduleLift A d (i₀ + (j : ℤ)) (scheduleLiftIter A d i₀ j (z + linShift 0 a b)) =
        scheduleLift A d (i₀ + (j : ℤ)) (scheduleLiftIter A d i₀ j z) + linShift (j + 1) a b
      rw [scheduleLiftIter_add_linShift A d i₀ z a b j]
      set u := scheduleLiftIter A d i₀ j z
      have hsin : Real.sin (u.1 + (linShift j a b).1) = Real.sin u.1 := by
        dsimp [linShift]
        rw [mul_comm (2 * Real.pi)]
        exact Real.sin_add_int_mul_two_pi u.1 (((j : ℤ) + 1) * a - (j : ℤ) * b)
      unfold scheduleLift
      ext
      · dsimp only [Prod.fst_add, Prod.snd_add]
        rw [hsin]
        dsimp only [linShift]; push_cast; ring
      · dsimp only [Prod.fst_add, Prod.snd_add, linShift]; push_cast; ring

lemma scheduleLiftDerivIter_add_linShift (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℝ × ℝ) (a b : ℤ) :
    ∀ j : ℕ, scheduleLiftDerivIter A d i₀ j (z + linShift 0 a b) =
      scheduleLiftDerivIter A d i₀ j z
  | 0 => rfl
  | j + 1 => by
      change scheduleLiftDeriv A d (i₀ + (j : ℤ)) (scheduleLiftIter A d i₀ j (z + linShift 0 a b)) *
          scheduleLiftDerivIter A d i₀ j (z + linShift 0 a b) =
        scheduleLiftDeriv A d (i₀ + (j : ℤ)) (scheduleLiftIter A d i₀ j z) *
          scheduleLiftDerivIter A d i₀ j z
      rw [scheduleLiftIter_add_linShift, scheduleLiftDerivIter_add_linShift A d i₀ z a b j]
      congr 1
      unfold scheduleLiftDeriv
      have hcos : Real.cos ((scheduleLiftIter A d i₀ j z + linShift j a b).1) =
          Real.cos (scheduleLiftIter A d i₀ j z).1 := by
        dsimp [linShift, Prod.fst_add]
        rw [mul_comm (2 * Real.pi)]
        exact Real.cos_add_int_mul_two_pi _ (((j : ℤ) + 1) * a - (j : ℤ) * b)
      rw [hcos]

lemma exists_near_lift_circle {x : ℕ → ℝ} {y : ℝ}
    (ht : Tendsto (fun k => (x k : RadianCircle)) atTop (𝓝 (y : RadianCircle))) :
    ∃ a : ℕ → ℤ, Tendsto (fun k => x k + 2 * Real.pi * (a k : ℝ)) atTop (𝓝 y) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let a : ℕ → ℤ := fun k => -round ((x k - y) / T)
  refine ⟨a, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ht (min ε (T / 2)) (lt_min hε (half_pos hT))] with k hk
  rw [Real.dist_eq]
  set m : ℤ := round ((x k - y) / T)
  have hm_le : |(x k - y) / T - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hu_le : |x k + T * (a k : ℝ) - y| ≤ T / 2 := by
    have heq : x k + T * (a k : ℝ) - y = T * ((x k - y) / T - (m : ℝ)) := by
      dsimp [a]; push_cast; field_simp [hT.ne']; ring
    rw [heq, abs_mul, abs_of_pos hT]
    calc T * |(x k - y) / T - (m : ℝ)| ≤ T * (1 / 2) := mul_le_mul_of_nonneg_left hm_le hT.le
      _ = T / 2 := by ring
  have hcoe : ((x k + T * (a k : ℝ) - y : ℝ) : RadianCircle) = (x k : RadianCircle) - (y : RadianCircle) := by
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]
    have h0 : ((T * (a k : ℝ) : ℝ) : RadianCircle) = 0 := by
      have hmul : T * (a k : ℝ) = (a k) • T := by rw [zsmul_eq_mul, mul_comm]
      rw [hmul, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]
    rw [h0, add_zero]
  have hnorm : ‖((x k + T * (a k : ℝ) - y : ℝ) : RadianCircle)‖ = |x k + T * (a k : ℝ) - y| :=
    (AddCircle.norm_coe_eq_abs_iff T hT.ne').mpr (by simpa [abs_of_pos hT] using hu_le)
  have hdist_eq : |x k + T * (a k : ℝ) - y| = dist (x k : RadianCircle) (y : RadianCircle) := by
    rw [← hnorm, hcoe, dist_eq_norm]
  rw [hdist_eq]
  exact lt_of_lt_of_le hk (min_le_left _ _)

lemma exists_near_lift_torus {z : ℕ → ℝ × ℝ} {z_bar : ℝ × ℝ}
    (ht : Tendsto (fun k => radianLiftProj (z k)) atTop (𝓝 (radianLiftProj z_bar))) :
    ∃ a b : ℕ → ℤ, Tendsto (fun k => z k + linShift 0 (a k) (b k)) atTop (𝓝 z_bar) := by
  have ht1 : Tendsto (fun k => ((z k).1 : RadianCircle)) atTop (𝓝 (z_bar.1 : RadianCircle)) :=
    (continuous_fst.tendsto _).comp ht
  have ht2 : Tendsto (fun k => ((z k).2 : RadianCircle)) atTop (𝓝 (z_bar.2 : RadianCircle)) :=
    (continuous_snd.tendsto _).comp ht
  obtain ⟨a, ha⟩ := exists_near_lift_circle ht1
  obtain ⟨b, hb⟩ := exists_near_lift_circle ht2
  refine ⟨a, b, ?_⟩
  have h1 : (fun k => z k + linShift 0 (a k) (b k)) =
      fun k => ((z k).1 + 2 * Real.pi * (a k : ℝ), (z k).2 + 2 * Real.pi * (b k : ℝ)) := by
    funext k; ext <;> simp [linShift]
  rw [h1]
  exact ha.prodMk_nhds hb

lemma exists_subseq_const_of_mem_Icc {a b : ℤ} {f : ℕ → ℤ} (hf : ∀ k, f k ∈ Finset.Icc a b) :
    ∃ (m : ℤ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = m := by
  have hfin : (Set.range f).Finite :=
    (Finset.Icc a b).finite_toSet.subset (by rintro _ ⟨k, rfl⟩; exact hf k)
  obtain ⟨m, hm_inf⟩ : ∃ m : ℤ, (f ⁻¹' {m}).Infinite := by
    by_contra hnot
    push Not at hnot
    have huniv : (Set.univ : Set ℕ) = ⋃ m ∈ Set.range f, f ⁻¹' {m} := by
      ext k; simp
    have hfin_nat : (Set.univ : Set ℕ).Finite := by
      rw [huniv]; exact hfin.biUnion fun m _ => hnot m
    exact Set.infinite_univ hfin_nat
  have hnext : ∀ N : ℕ, ∃ k : ℕ, N < k ∧ f k = m := fun N => by
    obtain ⟨k, hk_mem, hk_gt⟩ := hm_inf.exists_gt N
    exact ⟨k, hk_gt, hk_mem⟩
  choose g hg_gt hg_eq using hnext
  let φ : ℕ → ℕ := Nat.rec (g 0) (fun _ prev => g prev)
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k => hg_gt (φ k)
  have hval : ∀ k, f (φ k) = m := fun k => by
    cases k with
    | zero => exact hg_eq 0
    | succ k => exact hg_eq (φ k)
  exact ⟨m, φ, hmono, hval⟩

/-! ## 2. Continuity of lifted map/derivative and code-shift limit -/

lemma continuous_scheduleLiftIter (d : SineSchedule) (i₀ : ℤ) :
    ∀ j : ℕ, Continuous (fun p : ℝ × (ℝ × ℝ) => scheduleLiftIter p.1 d i₀ j p.2)
  | 0 => continuous_snd
  | j + 1 => by
      have ih := continuous_scheduleLiftIter d i₀ j
      unfold scheduleLiftIter scheduleLift
      refine Continuous.prodMk ?_ (continuous_fst.comp ih)
      exact (((continuous_const.mul (continuous_fst.comp ih)).add
        ((continuous_fst.mul continuous_const).mul (Real.continuous_sin.comp (continuous_fst.comp ih)))).sub
        (continuous_snd.comp ih))

lemma continuous_scheduleLiftDerivIter_app (d : SineSchedule) (i₀ : ℤ) :
    ∀ j : ℕ, Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
      matApp (scheduleLiftDerivIter p.1 d i₀ j p.2.1) p.2.2)
  | 0 => by
      have heq : (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => matApp (scheduleLiftDerivIter p.1 d i₀ 0 p.2.1) p.2.2) =
          fun p => p.2.2 := funext fun p => by simp [scheduleLiftDerivIter, matApp_one_eq]
      rw [heq]; exact continuous_snd.comp continuous_snd
  | j + 1 => by
      have ih := continuous_scheduleLiftDerivIter_app d i₀ j
      have hproj : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.2.1)) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hz := (continuous_scheduleLiftIter d i₀ j).comp hproj
      have heq : (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => matApp (scheduleLiftDerivIter p.1 d i₀ (j + 1) p.2.1) p.2.2) =
          fun p =>
            let v := matApp (scheduleLiftDerivIter p.1 d i₀ j p.2.1) p.2.2
            let q := (scheduleLiftIter p.1 d i₀ j p.2.1).1
            ((2 + p.1 * d.entry (i₀ + (j : ℤ)).natAbs * Real.cos q) * v.1 + (-1) * v.2, v.1) := by
        funext p
        change matApp (scheduleLiftDeriv p.1 d (i₀ + (j : ℤ)) (scheduleLiftIter p.1 d i₀ j p.2.1) *
            scheduleLiftDerivIter p.1 d i₀ j p.2.1) p.2.2 = _
        rw [matApp_mul_eq]
        unfold scheduleLiftDeriv matApp
        ext <;> simp
      rw [heq]
      refine Continuous.prodMk ?_ (continuous_fst.comp ih)
      have hc : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
          2 + p.1 * d.entry (i₀ + (j : ℤ)).natAbs * Real.cos (scheduleLiftIter p.1 d i₀ j p.2.1).1) :=
        continuous_const.add ((continuous_fst.mul continuous_const).mul
          (Real.continuous_cos.comp (continuous_fst.comp hz)))
      exact (hc.mul (continuous_fst.comp ih)).add (continuous_const.mul (continuous_snd.comp ih))

lemma continuous_scheduleLiftInvIter (d : SineSchedule) (i₀ : ℤ) :
    ∀ j : ℕ, Continuous (fun p : ℝ × (ℝ × ℝ) =>
      Nat.rec (motive := fun _ => ℝ × ℝ) p.2
        (fun r prev => scheduleLiftInv p.1 d (i₀ + ((j - 1 - r : ℕ) : ℤ)) prev) j) := by
  intro j
  have hgen : ∀ (k : ℕ), Continuous (fun p : ℝ × (ℝ × ℝ) =>
      Nat.rec (motive := fun _ => ℝ × ℝ) p.2
        (fun r prev => scheduleLiftInv p.1 d (i₀ + ((j - 1 - r : ℕ) : ℤ)) prev) k) := by
    intro k; induction k with
    | zero => exact continuous_snd
    | succ k ih =>
        unfold scheduleLiftInv
        refine Continuous.prodMk (continuous_snd.comp ih) ?_
        exact (((continuous_const.mul (continuous_snd.comp ih)).add
          ((continuous_fst.mul continuous_const).mul
            (Real.continuous_sin.comp (continuous_snd.comp ih)))).sub (continuous_fst.comp ih))
  exact hgen j

private lemma tendsto_crossingCode_mk
    {f1 : ℕ → Bool} {a1 : Bool} {f2 : ℕ → ℝ} {a2 : ℝ} {f3 : ℕ → ℝ} {a3 : ℝ}
    {f4 : ℕ → ℕ} {a4 : ℕ} {f5 : ℕ → RadianTorus} {a5 : RadianTorus}
    {f6 : ℕ → ℝ × ℝ} {a6 : ℝ × ℝ} {f7 : ℕ → ℝ × ℝ} {a7 : ℝ × ℝ}
    (h1 : Tendsto f1 atTop (𝓝 a1)) (h2 : Tendsto f2 atTop (𝓝 a2))
    (h3 : Tendsto f3 atTop (𝓝 a3)) (h4 : Tendsto f4 atTop (𝓝 a4))
    (h5 : Tendsto f5 atTop (𝓝 a5)) (h6 : Tendsto f6 atTop (𝓝 a6))
    (h7 : Tendsto f7 atTop (𝓝 a7)) :
    Tendsto (fun k => (f1 k, f2 k, f3 k, f4 k, f5 k, f6 k, f7 k)) atTop
      (𝓝 (a1, a2, a3, a4, a5, a6, a7)) := by
  have h67 := h6.prodMk_nhds h7
  have h57 := h5.prodMk_nhds h67
  have h47 := h4.prodMk_nhds h57
  have h37 := h3.prodMk_nhds h47
  have h27 := h2.prodMk_nhds h37
  exact h1.prodMk_nhds h27

private lemma continuous_scheduleMap_pt (d : SineSchedule) (i₀ : Fin d.period) :
    Continuous (fun p : ℝ × RadianTorus => (scheduleMap p.1 d (i₀, p.2)).2) := by
  unfold scheduleMap
  refine Continuous.prodMk ?_ (continuous_fst.comp continuous_snd)
  have hsin : Continuous (fun p : ℝ × RadianTorus =>
      ((p.1 * d.entry i₀.val * sineRad p.2.1 : ℝ) : RadianCircle)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).comp
      ((continuous_fst.mul continuous_const).mul (continuous_sineRad.comp (continuous_fst.comp continuous_snd)))
  exact (((continuous_fst.comp continuous_snd).add (continuous_fst.comp continuous_snd)).sub
    (continuous_snd.comp continuous_snd)).add hsin

private lemma continuous_scheduleDerivMat_app (d : SineSchedule) (i₀ : Fin d.period) :
    Continuous (fun p : ℝ × RadianTorus × (ℝ × ℝ) =>
      matApp (scheduleDerivMat p.1 d (i₀, p.2.1)) p.2.2) := by
  have heq : (fun p : ℝ × RadianTorus × (ℝ × ℝ) => matApp (scheduleDerivMat p.1 d (i₀, p.2.1)) p.2.2) =
      fun p => ((2 + p.1 * d.entry i₀.val * cosRad p.2.1.1) * p.2.2.1 + (-1) * p.2.2.2, p.2.2.1) := by
    funext p; unfold scheduleDerivMat matApp; ext <;> simp
  rw [heq]
  refine Continuous.prodMk ?_ (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hc : Continuous (fun p : ℝ × RadianTorus × (ℝ × ℝ) =>
      2 + p.1 * d.entry i₀.val * cosRad p.2.1.1) :=
    continuous_const.add ((continuous_fst.mul continuous_const).mul
      (continuous_cosRad.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))))
  exact (hc.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).add
    (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma scheduleInvMap_eq_explicit (d : SineSchedule) (i₀ : Fin d.period)
    (i_prev : Fin d.period) (hinv_idx : ∀ (A : ℝ) (p : RadianTorus), (scheduleInvMap A d (i₀, p)).1 = i_prev)
    (A : ℝ) (p : RadianTorus) :
    (scheduleInvMap A d (i₀, p)).2 =
      (p.2, p.2 + p.2 + ((A * d.entry i_prev.val * sineRad p.2 : ℝ) : RadianCircle) - p.1) := by
  have hlift : ∃ u : ℝ × ℝ, radianLiftProj u = p := by
    obtain ⟨u1, hu1⟩ := QuotientAddGroup.mk_surjective p.1
    obtain ⟨u2, hu2⟩ := QuotientAddGroup.mk_surjective p.2
    exact ⟨(u1, u2), Prod.ext hu1 hu2⟩
  obtain ⟨u, rfl⟩ := hlift
  set w := scheduleLiftInv A d i_prev.val u
  have hfwd_eq : scheduleMap A d (i_prev, radianLiftProj w) = (i₀, radianLiftProj u) := by
    have h1' : (scheduleMap A d (i_prev, radianLiftProj w)).1 = i₀ := by
      have hcomp := congrArg Prod.fst (scheduleMap_scheduleInvMap A d (i₀, radianLiftProj u))
      have hfst_indep : ∀ (p₁ p₂ : RadianTorus),
          (scheduleMap A d (i_prev, p₁)).1 = (scheduleMap A d (i_prev, p₂)).1 := fun _ _ => rfl
      have hpair : scheduleInvMap A d (i₀, radianLiftProj u) =
          (i_prev, (scheduleInvMap A d (i₀, radianLiftProj u)).2) :=
        Prod.ext (hinv_idx A (radianLiftProj u)) rfl
      rw [hpair] at hcomp
      exact (hfst_indep _ _).trans hcomp
    have h2' : (scheduleMap A d (i_prev, radianLiftProj w)).2 = radianLiftProj u := by
      have hl := scheduleLift_scheduleLiftInv A d i_prev.val u
      rw [← hl]
      unfold scheduleMap scheduleLift radianLiftProj
      dsimp only
      have hsin : sineRad (w.1 : RadianCircle) = Real.sin w.1 := Real.sin_periodic.lift_coe _
      have hent : d.entry i_prev.val = d.entry (i_prev.val : ℤ).natAbs := rfl
      rw [hsin, hent]
      ext
      · simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, two_mul]; abel
      · rfl
    exact Prod.ext h1' h2'
  have hinv_eq := congrArg (scheduleInvMap A d) hfwd_eq
  rw [scheduleInvMap_scheduleMap] at hinv_eq
  have h2'' := congrArg Prod.snd hinv_eq
  rw [← h2'']
  unfold w scheduleLiftInv radianLiftProj
  ext
  · rfl
  · dsimp only
    have hsin : sineRad (u.2 : RadianCircle) = Real.sin u.2 := Real.sin_periodic.lift_coe _
    have hent : d.entry (i_prev.val : ℤ).natAbs = d.entry i_prev.val := rfl
    rw [hsin, hent]
    simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, two_mul]

private lemma continuous_scheduleInvMap_pt (d : SineSchedule) (i₀ i_prev : Fin d.period)
    (hinv_idx : ∀ (A : ℝ) (p : RadianTorus), (scheduleInvMap A d (i₀, p)).1 = i_prev) :
    Continuous (fun p : ℝ × RadianTorus => (scheduleInvMap p.1 d (i₀, p.2)).2) := by
  have heq : (fun p : ℝ × RadianTorus => (scheduleInvMap p.1 d (i₀, p.2)).2) =
      fun p => (p.2.2, p.2.2 + p.2.2 + ((p.1 * d.entry i_prev.val * sineRad p.2.2 : ℝ) : RadianCircle) - p.2.1) :=
    funext fun p => scheduleInvMap_eq_explicit d i₀ i_prev hinv_idx p.1 p.2
  rw [heq]
  refine Continuous.prodMk (continuous_snd.comp continuous_snd) ?_
  have hsin : Continuous (fun p : ℝ × RadianTorus =>
      ((p.1 * d.entry i_prev.val * sineRad p.2.2 : ℝ) : RadianCircle)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).comp
      ((continuous_fst.mul continuous_const).mul (continuous_sineRad.comp (continuous_snd.comp continuous_snd)))
  exact (((continuous_snd.comp continuous_snd).add (continuous_snd.comp continuous_snd)).add hsin).sub
    (continuous_fst.comp continuous_snd)

private lemma continuous_scheduleInvDerivMat_app (d : SineSchedule) (i₀ i_prev : Fin d.period)
    (hinv_idx : ∀ (A : ℝ) (p : RadianTorus), (scheduleInvMap A d (i₀, p)).1 = i_prev) :
    Continuous (fun p : ℝ × RadianTorus × (ℝ × ℝ) =>
      matApp (scheduleInvDerivMat p.1 d (i₀, p.2.1)) p.2.2) := by
  have hinv_mat : ∀ (A : ℝ) (p : RadianTorus), scheduleInvDerivMat A d (i₀, p) =
      !![0, 1; -1, 2 + A * d.entry i_prev.val * cosRad p.2] := fun A p => by
    unfold scheduleInvDerivMat
    refine Matrix.inv_eq_right_inv ?_
    have hpt2 : (scheduleInvMap A d (i₀, p)).2.1 = p.2 :=
      congrArg Prod.fst (scheduleInvMap_eq_explicit d i₀ i_prev hinv_idx A p)
    unfold scheduleDerivMat
    rw [hinv_idx, hpt2]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have heq : (fun p : ℝ × RadianTorus × (ℝ × ℝ) => matApp (scheduleInvDerivMat p.1 d (i₀, p.2.1)) p.2.2) =
      fun p => (p.2.2.2, -p.2.2.1 + (2 + p.1 * d.entry i_prev.val * cosRad p.2.1.2) * p.2.2.2) := by
    funext p; rw [hinv_mat]; unfold matApp; ext <;> simp
  rw [heq]
  refine Continuous.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)) ?_
  have hc : Continuous (fun p : ℝ × RadianTorus × (ℝ × ℝ) =>
      2 + p.1 * d.entry i_prev.val * cosRad p.2.1.2) :=
    continuous_const.add ((continuous_fst.mul continuous_const).mul
      (continuous_cosRad.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))))
  exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).neg.add
    (hc.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma tendsto_stepFwd_encode {γ : ℝ} {Y_seq : ℕ → LabeledCrossing γ}
    {Y_bar : LabeledCrossing γ}
    (hY : Tendsto (fun k => (Y_seq k).encode) atTop (𝓝 Y_bar.encode)) :
    Tendsto (fun k => (Y_seq k).stepFwd.encode) atTop (𝓝 Y_bar.stepFwd.encode) := by
  have h1 : Tendsto (fun k => (Y_seq k).encode.1) atTop (𝓝 Y_bar.encode.1) := (continuous_fst.tendsto _).comp hY
  have ht2 := (continuous_snd.tendsto _).comp hY
  have h2 : Tendsto (fun k => (Y_seq k).label.scale) atTop (𝓝 Y_bar.label.scale) := (continuous_fst.tendsto _).comp ht2
  have ht3 := (continuous_snd.tendsto _).comp ht2
  have h3 : Tendsto (fun k => (Y_seq k).label.multiplier) atTop (𝓝 Y_bar.label.multiplier) := (continuous_fst.tendsto _).comp ht3
  have ht4 := (continuous_snd.tendsto _).comp ht3
  have h4 : Tendsto (fun k => (Y_seq k).point.1.val) atTop (𝓝 Y_bar.point.1.val) := (continuous_fst.tendsto _).comp ht4
  have ht5 := (continuous_snd.tendsto _).comp ht4
  have h5 : Tendsto (fun k => (Y_seq k).point.2) atTop (𝓝 Y_bar.point.2) := (continuous_fst.tendsto _).comp ht5
  have ht6 := (continuous_snd.tendsto _).comp ht5
  have h6 : Tendsto (fun k => (Y_seq k).E) atTop (𝓝 Y_bar.E) := (continuous_fst.tendsto _).comp ht6
  have h7 : Tendsto (fun k => (Y_seq k).Y) atTop (𝓝 Y_bar.Y) := (continuous_snd.tendsto _).comp ht6
  have hev_sched : ∀ᶠ k in atTop, (Y_seq k).label.schedule = Y_bar.label.schedule := by
    filter_upwards [(tendsto_pure.mp (by rwa [nhds_discrete] at h1))] with k hk
    rcases (Y_seq k).label.valid_schedule with hs1 | hs1 <;>
      rcases Y_bar.label.valid_schedule with hs2 | hs2 <;>
      simp_all [LabeledCrossing.encode, SineSchedule.isAlternating]
  have hev_i : ∀ᶠ k in atTop, (Y_seq k).point.1.val = Y_bar.point.1.val :=
    tendsto_pure.mp (by rwa [nhds_discrete] at h4)
  let d := Y_bar.label.schedule
  let i₀ := Y_bar.point.1
  have hstep_ev : ∀ᶠ k in atTop,
      (Y_seq k).stepFwd.encode =
        (Y_bar.encode.1, (Y_seq k).label.scale, (Y_seq k).label.multiplier,
          (i₀.val + 1) % d.period,
          (scheduleMap (Y_seq k).label.scale d (i₀, (Y_seq k).point.2)).2,
          matApp (scheduleDerivMat (Y_seq k).label.scale d (i₀, (Y_seq k).point.2)) (Y_seq k).E,
          matApp (scheduleDerivMat (Y_seq k).label.scale d (i₀, (Y_seq k).point.2)) (Y_seq k).Y) := by
    filter_upwards [hev_sched, hev_i] with k hsk hik
    have hgen : ∀ (W : LabeledCrossing γ) (hs : W.label.schedule = d) (hi : W.point.1.val = i₀.val),
        W.stepFwd.encode =
          (Y_bar.encode.1, W.label.scale, W.label.multiplier, (i₀.val + 1) % d.period,
            (scheduleMap W.label.scale d (i₀, W.point.2)).2,
            matApp (scheduleDerivMat W.label.scale d (i₀, W.point.2)) W.E,
            matApp (scheduleDerivMat W.label.scale d (i₀, W.point.2)) W.Y) := by
      intro W hs hi
      cases W with | mk l p E Y br =>
      cases l with | mk sched vs sc sp mul mnz =>
      dsimp only at hs hi ⊢; subst hs
      have hpeq : p = (i₀, p.2) := Prod.ext (Fin.ext hi) rfl
      rw [hpeq]; rfl
    exact hgen (Y_seq k) hsk hik
  have hbar_eq : Y_bar.stepFwd.encode =
      (Y_bar.encode.1, Y_bar.label.scale, Y_bar.label.multiplier,
        (i₀.val + 1) % d.period,
        (scheduleMap Y_bar.label.scale d (i₀, Y_bar.point.2)).2,
        matApp (scheduleDerivMat Y_bar.label.scale d (i₀, Y_bar.point.2)) Y_bar.E,
        matApp (scheduleDerivMat Y_bar.label.scale d (i₀, Y_bar.point.2)) Y_bar.Y) := rfl
  rw [hbar_eq]
  refine Filter.Tendsto.congr' (hstep_ev.mono fun _ h => h.symm) ?_
  have hp5 := ((continuous_scheduleMap_pt d i₀).tendsto (Y_bar.label.scale, Y_bar.point.2)).comp (h2.prodMk_nhds h5)
  have hp6 := ((continuous_scheduleDerivMat_app d i₀).tendsto (Y_bar.label.scale, Y_bar.point.2, Y_bar.E)).comp
    (h2.prodMk_nhds (h5.prodMk_nhds h6))
  have hp7 := ((continuous_scheduleDerivMat_app d i₀).tendsto (Y_bar.label.scale, Y_bar.point.2, Y_bar.Y)).comp
    (h2.prodMk_nhds (h5.prodMk_nhds h7))
  exact tendsto_crossingCode_mk tendsto_const_nhds h2 h3 tendsto_const_nhds hp5 hp6 hp7

private lemma tendsto_stepBwd_encode {γ : ℝ} {Y_seq : ℕ → LabeledCrossing γ}
    {Y_bar : LabeledCrossing γ}
    (hY : Tendsto (fun k => (Y_seq k).encode) atTop (𝓝 Y_bar.encode)) :
    Tendsto (fun k => (Y_seq k).stepBwd.encode) atTop (𝓝 Y_bar.stepBwd.encode) := by
  have h1 : Tendsto (fun k => (Y_seq k).encode.1) atTop (𝓝 Y_bar.encode.1) := (continuous_fst.tendsto _).comp hY
  have ht2 := (continuous_snd.tendsto _).comp hY
  have h2 : Tendsto (fun k => (Y_seq k).label.scale) atTop (𝓝 Y_bar.label.scale) := (continuous_fst.tendsto _).comp ht2
  have ht3 := (continuous_snd.tendsto _).comp ht2
  have h3 : Tendsto (fun k => (Y_seq k).label.multiplier) atTop (𝓝 Y_bar.label.multiplier) := (continuous_fst.tendsto _).comp ht3
  have ht4 := (continuous_snd.tendsto _).comp ht3
  have h4 : Tendsto (fun k => (Y_seq k).point.1.val) atTop (𝓝 Y_bar.point.1.val) := (continuous_fst.tendsto _).comp ht4
  have ht5 := (continuous_snd.tendsto _).comp ht4
  have h5 : Tendsto (fun k => (Y_seq k).point.2) atTop (𝓝 Y_bar.point.2) := (continuous_fst.tendsto _).comp ht5
  have ht6 := (continuous_snd.tendsto _).comp ht5
  have h6 : Tendsto (fun k => (Y_seq k).E) atTop (𝓝 Y_bar.E) := (continuous_fst.tendsto _).comp ht6
  have h7 : Tendsto (fun k => (Y_seq k).Y) atTop (𝓝 Y_bar.Y) := (continuous_snd.tendsto _).comp ht6
  have hev_sched : ∀ᶠ k in atTop, (Y_seq k).label.schedule = Y_bar.label.schedule := by
    filter_upwards [(tendsto_pure.mp (by rwa [nhds_discrete] at h1))] with k hk
    rcases (Y_seq k).label.valid_schedule with hs1 | hs1 <;>
      rcases Y_bar.label.valid_schedule with hs2 | hs2 <;>
      simp_all [LabeledCrossing.encode, SineSchedule.isAlternating]
  have hev_i : ∀ᶠ k in atTop, (Y_seq k).point.1.val = Y_bar.point.1.val :=
    tendsto_pure.mp (by rwa [nhds_discrete] at h4)
  let d := Y_bar.label.schedule
  let i₀ := Y_bar.point.1
  let i_prev : Fin d.period := (scheduleInvMap Y_bar.label.scale d (i₀, Y_bar.point.2)).1
  have hinv_idx : ∀ (A : ℝ) (p : RadianTorus), (scheduleInvMap A d (i₀, p)).1 = i_prev := fun _ _ => rfl
  have hstep_ev : ∀ᶠ k in atTop,
      (Y_seq k).stepBwd.encode =
        (Y_bar.encode.1, (Y_seq k).label.scale, (Y_seq k).label.multiplier,
          i_prev.val,
          (scheduleInvMap (Y_seq k).label.scale d (i₀, (Y_seq k).point.2)).2,
          matApp (scheduleInvDerivMat (Y_seq k).label.scale d (i₀, (Y_seq k).point.2)) (Y_seq k).E,
          matApp (scheduleInvDerivMat (Y_seq k).label.scale d (i₀, (Y_seq k).point.2)) (Y_seq k).Y) := by
    filter_upwards [hev_sched, hev_i] with k hsk hik
    have hgen : ∀ (W : LabeledCrossing γ) (hs : W.label.schedule = d) (hi : W.point.1.val = i₀.val),
        W.stepBwd.encode =
          (Y_bar.encode.1, W.label.scale, W.label.multiplier, i_prev.val,
            (scheduleInvMap W.label.scale d (i₀, W.point.2)).2,
            matApp (scheduleInvDerivMat W.label.scale d (i₀, W.point.2)) W.E,
            matApp (scheduleInvDerivMat W.label.scale d (i₀, W.point.2)) W.Y) := by
      intro W hs hi
      cases W with | mk l p E Y br =>
      cases l with | mk sched vs sc sp mul mnz =>
      dsimp only at hs hi ⊢; subst hs
      have hpeq : p = (i₀, p.2) := Prod.ext (Fin.ext hi) rfl
      rw [hpeq]; rfl
    exact hgen (Y_seq k) hsk hik
  have hbar_eq : Y_bar.stepBwd.encode =
      (Y_bar.encode.1, Y_bar.label.scale, Y_bar.label.multiplier, i_prev.val,
        (scheduleInvMap Y_bar.label.scale d (i₀, Y_bar.point.2)).2,
        matApp (scheduleInvDerivMat Y_bar.label.scale d (i₀, Y_bar.point.2)) Y_bar.E,
        matApp (scheduleInvDerivMat Y_bar.label.scale d (i₀, Y_bar.point.2)) Y_bar.Y) := rfl
  rw [hbar_eq]
  refine Filter.Tendsto.congr' (hstep_ev.mono fun _ h => h.symm) ?_
  have hp5 := ((continuous_scheduleInvMap_pt d i₀ i_prev hinv_idx).tendsto (Y_bar.label.scale, Y_bar.point.2)).comp
    (h2.prodMk_nhds h5)
  have hp6 := ((continuous_scheduleInvDerivMat_app d i₀ i_prev hinv_idx).tendsto (Y_bar.label.scale, Y_bar.point.2, Y_bar.E)).comp
    (h2.prodMk_nhds (h5.prodMk_nhds h6))
  have hp7 := ((continuous_scheduleInvDerivMat_app d i₀ i_prev hinv_idx).tendsto (Y_bar.label.scale, Y_bar.point.2, Y_bar.Y)).comp
    (h2.prodMk_nhds (h5.prodMk_nhds h7))
  exact tendsto_crossingCode_mk tendsto_const_nhds h2 h3 tendsto_const_nhds hp5 hp6 hp7

/-- Continuity of `X ↦ X.shiftDate m` along sequences with fixed schedule (`R26` L165). -/
lemma tendsto_shiftDate_encode {γ : ℝ} {X_seq : ℕ → LabeledCrossing γ}
    {X_bar : LabeledCrossing γ}
    (ht : Tendsto (fun k => (X_seq k).encode) atTop (𝓝 X_bar.encode)) (m : ℤ) :
    Tendsto (fun k => ((X_seq k).shiftDate m).encode) atTop (𝓝 (X_bar.shiftDate m).encode) := by
  cases m with
  | ofNat n =>
      induction n with
      | zero => simpa [shiftDate_zero] using ht
      | succ n ih =>
          have heq : ∀ X : LabeledCrossing γ, X.shiftDate (Int.ofNat (n + 1)) = (X.shiftDate (Int.ofNat n)).stepFwd :=
            fun X => by change X.shiftDate ((n : ℤ) + 1) = (X.shiftDate (n : ℤ)).stepFwd; rw [shiftDate_succ]
          simp_rw [heq]; exact tendsto_stepFwd_encode ih
  | negSucc n =>
      induction n with
      | zero =>
          have heq : ∀ X : LabeledCrossing γ, X.shiftDate (Int.negSucc 0) = X.stepBwd := fun X => by
            change X.shiftDate (0 - 1) = _; rw [shiftDate_pred, shiftDate_zero]
          simp_rw [heq]; exact tendsto_stepBwd_encode ht
      | succ n ih =>
          have heq : ∀ X : LabeledCrossing γ, X.shiftDate (Int.negSucc (n + 1)) = (X.shiftDate (Int.negSucc n)).stepBwd :=
            fun X => by
              have h1 : Int.negSucc (n + 1) = Int.negSucc n - 1 := by omega
              rw [h1, shiftDate_pred]
          simp_rw [heq]; exact tendsto_stepBwd_encode ih

end SmallParameterStandardMap.R27.Step6
