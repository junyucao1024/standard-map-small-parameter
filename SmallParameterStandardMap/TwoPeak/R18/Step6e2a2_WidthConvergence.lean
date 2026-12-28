module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e1a_PairDef

@[expose] public section

/-!
# `R18` Step 6e2a2: Limiting Excursion Widths on `CoupledLimitingLift` (`R04` Item 1, `R12` Eq. (1))

Proves `pairWidthBwd_le_finWindow_add`, `pairWidthFwd_le_finWindow_add`, and
`coupledLimitingLift_pairWidth_L1_and_fwd_limsup`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 2. Limiting Excursion Widths on `CoupledLimitingLift` (`R04` Item 1, `R12` Eq. (1)) -/

/-- Pointwise window upper bound for `pairWidthBwd` at any finite window `K ≥ 1`. -/
lemma pairWidthBwd_le_finWindow_add (H : ℤ → ℝ) (J : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    pairWidthBwd H J ≤
      max 0 ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r => H (-((r + 1 : ℕ) : ℤ)))) +
      (if J < (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r => H (-((r + 1 : ℕ) : ℤ))) then max 0 (H (-1)) else 0) := by
  have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  refine max_le (add_nonneg (le_max_left 0 _) (by split_ifs <;> simp)) ?_
  by_cases hbdd : BddAbove (range fun i : ℕ =>
      min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
        (fun r => H (-((r + 1 : ℕ) : ℤ)))) (H (-((i + 1 : ℕ) : ℤ)) - J))
  · refine ciSup_le fun i => ?_
    by_cases hi : K ≤ i + 1
    · have hinf : (Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
          (fun r => H (-((r + 1 : ℕ) : ℤ))) ≤
          (Finset.range K).inf' hne (fun r => H (-((r + 1 : ℕ) : ℤ))) :=
        Finset.le_inf' hne _ fun r hr => Finset.inf'_le (f := fun r : ℕ => H (-((r + 1 : ℕ) : ℤ)))
          (Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega))
      have h2_nn : 0 ≤ if J < (Finset.range K).sup' hne (fun r => H (-((r + 1 : ℕ) : ℤ)))
          then max 0 (H (-1)) else 0 := by split_ifs <;> simp
      exact ((min_le_left _ _).trans hinf).trans ((le_max_right 0 _).trans (le_add_of_nonneg_right h2_nn))
    · push Not at hi
      by_cases hpos : 0 < H (-((i + 1 : ℕ) : ℤ)) - J
      · have hsup : J < (Finset.range K).sup' hne (fun r => H (-((r + 1 : ℕ) : ℤ))) :=
          lt_of_lt_of_le (by linarith) (Finset.le_sup' (f := fun r : ℕ => H (-((r + 1 : ℕ) : ℤ)))
            (Finset.mem_range.mpr (by omega)))
        simp only [hsup, ↓reduceIte]
        have h1 : (Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
            (fun r => H (-((r + 1 : ℕ) : ℤ))) ≤ H (-1) :=
          Finset.inf'_le (f := fun r : ℕ => H (-((r + 1 : ℕ) : ℤ))) (Finset.mem_range.mpr (Nat.succ_pos i))
        exact ((min_le_left _ _).trans h1).trans ((le_max_right 0 _).trans
          (le_add_of_nonneg_left (le_max_left 0 _)))
      · exact ((min_le_right _ _).trans (not_lt.mp hpos)).trans
          (add_nonneg (le_max_left 0 _) (by split_ifs <;> simp))
  · rw [Real.iSup_of_not_bddAbove hbdd]
    exact add_nonneg (le_max_left 0 _) (by split_ifs <;> simp)

/-- Pointwise window upper bound for `pairWidthFwd` at any finite window `K ≥ 1`. -/
lemma pairWidthFwd_le_finWindow_add (H : ℤ → ℝ) (J : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    pairWidthFwd H J ≤
      max 0 ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r => H ((r + 1 : ℕ) : ℤ))) +
      (if J < (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r => H ((r + 1 : ℕ) : ℤ)) then max 0 (H 1) else 0) := by
  have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  refine max_le (add_nonneg (le_max_left 0 _) (by split_ifs <;> simp)) ?_
  by_cases hbdd : BddAbove (range fun i : ℕ =>
      min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
        (fun r => H ((r + 1 : ℕ) : ℤ))) (H ((i + 1 : ℕ) : ℤ) - J))
  · refine ciSup_le fun i => ?_
    by_cases hi : K ≤ i + 1
    · have hinf : (Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
          (fun r => H ((r + 1 : ℕ) : ℤ)) ≤
          (Finset.range K).inf' hne (fun r => H ((r + 1 : ℕ) : ℤ)) :=
        Finset.le_inf' hne _ fun r hr => Finset.inf'_le (f := fun r : ℕ => H ((r + 1 : ℕ) : ℤ))
          (Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega))
      have h2_nn : 0 ≤ if J < (Finset.range K).sup' hne (fun r => H ((r + 1 : ℕ) : ℤ))
          then max 0 (H 1) else 0 := by split_ifs <;> simp
      exact ((min_le_left _ _).trans hinf).trans ((le_max_right 0 _).trans (le_add_of_nonneg_right h2_nn))
    · push Not at hi
      by_cases hpos : 0 < H ((i + 1 : ℕ) : ℤ) - J
      · have hsup : J < (Finset.range K).sup' hne (fun r => H ((r + 1 : ℕ) : ℤ)) :=
          lt_of_lt_of_le (by linarith) (Finset.le_sup' (f := fun r : ℕ => H ((r + 1 : ℕ) : ℤ))
            (Finset.mem_range.mpr (by omega)))
        simp only [hsup, ↓reduceIte]
        have h1 : (Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
            (fun r => H ((r + 1 : ℕ) : ℤ)) ≤ H 1 :=
          Finset.inf'_le (f := fun r : ℕ => H ((r + 1 : ℕ) : ℤ)) (Finset.mem_range.mpr (Nat.succ_pos i))
        exact ((min_le_left _ _).trans h1).trans ((le_max_right 0 _).trans
          (le_add_of_nonneg_left (le_max_left 0 _)))
      · exact ((min_le_right _ _).trans (not_lt.mp hpos)).trans
          (add_nonneg (le_max_left 0 _) (by split_ifs <;> simp))
  · rw [Real.iSup_of_not_bddAbove hbdd]
    exact add_nonneg (le_max_left 0 _) (by split_ifs <;> simp)

private lemma tendsto_finset_inf' {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ r ∈ s, Tendsto (fun m => f m r) atTop (𝓝 (g r))) :
    Tendsto (fun m => s.inf' hs (fun r => f m r)) atTop (𝓝 (s.inf' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have heq : (fun m => (Finset.cons i t hi).inf' (Finset.cons_nonempty hi) (fun r => f m r)) =
        fun m => min (f m i) (t.inf' ht (fun r => f m r)) := funext fun m => Finset.inf'_cons _ _
    rw [heq, Finset.inf'_cons ht]
    exact (hf i (Finset.mem_cons_self i t)).min (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_sup' {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ r ∈ s, Tendsto (fun m => f m r) atTop (𝓝 (g r))) :
    Tendsto (fun m => s.sup' hs (fun r => f m r)) atTop (𝓝 (s.sup' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have heq : (fun m => (Finset.cons i t hi).sup' (Finset.cons_nonempty hi) (fun r => f m r)) =
        fun m => max (f m i) (t.sup' ht (fun r => f m r)) := funext fun m => Finset.sup'_cons _ _
    rw [heq, Finset.sup'_cons ht]
    exact (hf i (Finset.mem_cons_self i t)).max (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

/-- On `CoupledLimitingLift`, `L¹` distance between `pairWidthBwd (H_m) J` and `limWm` becomes
arbitrarily small for large `J` and sufficiently large `m`, and `limsup pairWidthFwd (H_m) (J_m) ≤ limWp`
almost surely for any `J_m → ∞`. -/
theorem coupledLimitingLift_pairWidth_L1_and_fwd_limsup {d_plus d_minus h_mult b : ℝ → ℝ}
    {C : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J →
      ∃ M₀ : ℕ, ∀ m ≥ M₀,
        (∫ ω, |pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J -
          limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) ≤ ε) ∧
    (∀ J_seq : ℕ → ℝ, Tendsto J_seq atTop atTop →
      ∀ᵐ ω ∂L.ℙ_inf, ∀ K : ℕ, ∀ hK : 1 ≤ K,
        ∀ᶠ m in atTop,
          pairWidthFwd ((L.SL m).H (L.stgLift m ω)) (J_seq m) ≤
            max 0 ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr (by omega))
              (fun r => (L.SL m).H (L.stgLift m ω) ((r + 1 : ℕ) : ℤ)))) := by
  let _ : MeasurableSpace L.Ω_inf := L.mΩ_inf
  have _ : IsProbabilityMeasure L.ℙ_inf := L.isProb_inf
  have _ : IsProbabilityMeasure L.μ_K := L.isProb_K
  obtain ⟨_, _, _, hWm_int_eq, _, hae_Wm_neg⟩ :=
    coupledLimitingLift_widths_and_splitting L hℓ_nn hℓ_lt
  have hae_clean : ∀ᵐ ω ∂L.ℙ_inf, L.limRec ω ∈ CleanLim D_plus D_minus L.C₁ hC := by
    have h1 := ae_mem_CleanLim L
    rw [L.μ_K_eq] at h1
    exact ae_of_ae_map L.measurable_limRec.aemeasurable h1
  have hae_neg_inf : ∀ᵐ ω ∂L.ℙ_inf, 0 < limWm D_plus D_minus L.C₁ (L.limRec ω) →
      limSignedSpeed D_plus D_minus hC (L.limRec ω) < 0 := by
    have h1 := hae_Wm_neg
    rw [L.μ_K_eq] at h1
    exact (ae_of_ae_map L.measurable_limRec.aemeasurable h1).mono fun ω hω hpos => by
      have ⟨hχ, hv, _⟩ := hω hpos; linarith
  have hlimRec_mp : MeasurePreserving L.limRec L.ℙ_inf L.μ_K := ⟨L.measurable_limRec, L.μ_K_eq.symm⟩
  have hH_m1_K : Integrable (fun w => max 0 (limH D_plus D_minus L.C₁ w (-1))) L.μ_K := by
    have heq : (fun w => limH D_plus D_minus L.C₁ w (-1)) =
        fun w => -limH D_plus D_minus L.C₁ (shiftKLimInv w) 1 := funext fun w => by
      have h1 := limH_iterate D_plus D_minus L.C₁ (shiftKLimInv w) 1 (-1)
      have hinv : shiftKLim (shiftKLimInv w) = w := by funext t; simp [shiftKLim, shiftKLimInv]
      rw [Function.iterate_one, hinv, Nat.cast_one, neg_add_cancel, limH_zero] at h1; linarith
    have h1 : Integrable (fun w => limH D_plus D_minus L.C₁ w 1) L.μ_K :=
      ((integrable_const (1 : ℝ)).add L.integrable_H1_sq).mono'
        (measurable_limH D_plus D_minus L.C₁ 1).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|limH D_plus D_minus L.C₁ w 1| - 1), sq_abs (limH D_plus D_minus L.C₁ w 1)])
    have hm1 : Integrable (fun w => limH D_plus D_minus L.C₁ w (-1)) L.μ_K := by
      rw [heq]; exact (L.shiftInv_mp.integrable_comp_of_integrable h1).neg
    exact (integrable_const 0).sup hm1
  have hWm_int_K : Integrable (limWm D_plus D_minus L.C₁) L.μ_K :=
    hH_m1_K.mono' (measurable_limWm D_plus D_minus L.C₁).aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      by_cases hbdd : BddBelow (range fun i : ℕ => limH D_plus D_minus L.C₁ w (-((i : ℤ) + 1)))
      · exact max_le_max_left 0 (by simpa using ciInf_le hbdd 0)
      · unfold limWm; rw [Real.iInf_of_not_bddBelow hbdd, max_self]; exact le_max_left 0 _)
  have hWm_int : Integrable (fun ω => limWm D_plus D_minus L.C₁ (L.limRec ω)) L.ℙ_inf :=
    hlimRec_mp.integrable_comp_of_integrable hWm_int_K
  have hHm1_sq : ∀ m : ℕ, Integrable (fun ω => ((L.SL m).H (L.stgLift m ω) (-1)) ^ 2) L.ℙ_inf ∧
      ∫ ω, ((L.SL m).H (L.stgLift m ω) (-1)) ^ 2 ∂L.ℙ_inf ≤ 4 + 24 * L.C₂ := fun m => by
    have heq : (fun x : LiftState Torus => ((L.SL m).H x (-1)) ^ 2) =
        fun x => ((L.SL m).H (liftShiftZ (-1) x) 1) ^ 2 := funext fun x => by
      rw [H_shiftZ (L.SL m) (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, (L.SL m).H_zero, zero_sub, neg_sq]
    have h1 : Integrable (fun x : LiftState Torus => ((L.SL m).H x (-1)) ^ 2) (L.SL m).ν := by
      rw [heq]; exact (liftShiftZ_mp (L.SL m) (-1)).integrable_comp_of_integrable (L.SL m).integrable_H1_sq
    have h2 : ∫ x, ((L.SL m).H x (-1)) ^ 2 ∂(L.SL m).ν ≤ 4 + 24 * L.C₂ := by
      rw [heq]
      exact (integral_comp_measurePreserving (g := fun x => ((L.SL m).H x 1) ^ 2)
        (liftShiftZ_mp (L.SL m) (-1)) (L.SL m).integrable_H1_sq.aestronglyMeasurable).le.trans
        (L.SL m).H1_sq_le
    refine ⟨(L.stgLift_mp m).integrable_comp_of_integrable h1, ?_⟩
    have hmap : ∫ ω, ((L.SL m).H (L.stgLift m ω) (-1)) ^ 2 ∂L.ℙ_inf =
        ∫ x, ((L.SL m).H x (-1)) ^ 2 ∂(L.SL m).ν := by
      rw [← (L.stgLift_mp m).map_eq, integral_map (L.measurable_stgLift m).aemeasurable
        (by rw [(L.stgLift_mp m).map_eq]; exact h1.aestronglyMeasurable)]
    exact hmap.le.trans h2
  constructor
  · intro ε hε
    -- Step A: choose window `K ≥ 1` where `∫ (w_{-, K}(limH) - limWm) ≤ ε / 4`
    let wK_lim (K : ℕ) (w : KLimPath) : ℝ :=
      max 0 ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun r => limH D_plus D_minus L.C₁ w (-((r + 1 : ℕ) : ℤ))))
    have hwK_lim_tend : ∀ w : KLimPath,
        Tendsto (fun K : ℕ => wK_lim K w) atTop (𝓝 (limWm D_plus D_minus L.C₁ w)) := fun w => by
      have hdec : Antitone (fun K : ℕ => (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
          (fun r => limH D_plus D_minus L.C₁ w (-((r + 1 : ℕ) : ℤ)))) := fun K₁ K₂ hle =>
        Finset.le_inf' Finset.nonempty_range_add_one _ fun r hr =>
          Finset.inf'_le (f := fun r : ℕ => limH D_plus D_minus L.C₁ w (-((r + 1 : ℕ) : ℤ)))
            (Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega))
      by_cases hbdd : BddBelow (range fun i : ℕ => limH D_plus D_minus L.C₁ w (-((i : ℤ) + 1)))
      · have hinf_eq : (⨅ K : ℕ, (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
            (fun r => limH D_plus D_minus L.C₁ w (-((r + 1 : ℕ) : ℤ)))) =
            ⨅ i : ℕ, limH D_plus D_minus L.C₁ w (-((i : ℤ) + 1)) := by
          apply le_antisymm
          · refine le_ciInf fun i => (ciInf_le ?_ i).trans ?_
            · obtain ⟨b, hb⟩ := hbdd
              refine ⟨b, ?_⟩; rintro _ ⟨K, rfl⟩
              exact Finset.le_inf' _ _ fun r _ => by
                simpa [Nat.cast_add, Nat.cast_one] using hb ⟨r, rfl⟩
            · have hle := Finset.inf'_le (f := fun r : ℕ => limH D_plus D_minus L.C₁ w (-((r + 1 : ℕ) : ℤ)))
                (Finset.mem_range.mpr (Nat.lt_succ_self i))
              exact hle.trans_eq (by push_cast; rfl)
          · refine le_ciInf fun K => Finset.le_inf' _ _ fun r _ => ?_
            simpa [Nat.cast_add, Nat.cast_one] using ciInf_le hbdd r
        have hbdd' : BddBelow (range fun K : ℕ => (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
            (fun r => limH D_plus D_minus L.C₁ w (-((r + 1 : ℕ) : ℤ)))) := by
          obtain ⟨b, hb⟩ := hbdd; refine ⟨b, ?_⟩; rintro _ ⟨K, rfl⟩
          exact Finset.le_inf' _ _ fun r _ => by simpa [Nat.cast_add, Nat.cast_one] using hb ⟨r, rfl⟩
        have ht := tendsto_atTop_ciInf hdec hbdd'
        rw [hinf_eq] at ht
        exact (continuous_const.max continuous_id).continuousAt.tendsto.comp ht
      · have hlim0 : limWm D_plus D_minus L.C₁ w = 0 := by
          unfold limWm; rw [Real.iInf_of_not_bddBelow hbdd, max_self]
        rw [hlim0]
        have hneg : ∃ i : ℕ, limH D_plus D_minus L.C₁ w (-((i : ℤ) + 1)) ≤ 0 := by
          by_contra hall; push Not at hall
          exact hbdd ⟨0, by rintro _ ⟨i, rfl⟩; exact (hall i).le⟩
        obtain ⟨i₀, hi₀⟩ := hneg
        refine tendsto_const_nhds.congr' (eventually_ge_atTop i₀ |>.mono fun K hK => ?_)
        dsimp only [wK_lim]; symm; apply max_eq_left
        have hle := Finset.inf'_le (f := fun r : ℕ => limH D_plus D_minus L.C₁ w (-((r + 1 : ℕ) : ℤ)))
          (Finset.mem_range.mpr (by omega : i₀ < K + 1))
        exact hle.trans (by simpa [Nat.cast_add, Nat.cast_one] using hi₀)
    have htend_wK : Tendsto (fun K : ℕ => ∫ w, wK_lim K w ∂L.μ_K) atTop
        (𝓝 (∫ w, limWm D_plus D_minus L.C₁ w ∂L.μ_K)) := by
      refine tendsto_integral_of_dominated_convergence (fun w => max 0 (limH D_plus D_minus L.C₁ w (-1)))
        (fun K => (measurable_const.max (measurable_finset_inf' Finset.nonempty_range_add_one
          fun r _ => measurable_limH D_plus D_minus L.C₁ (-((r + 1 : ℕ) : ℤ)))).aestronglyMeasurable)
        hH_m1_K (fun K => Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
          exact max_le_max_left 0 (Finset.inf'_le (f := fun r : ℕ => limH D_plus D_minus L.C₁ w (-((r + 1 : ℕ) : ℤ)))
            (Finset.mem_range.mpr (Nat.succ_pos K))))
        (Eventually.of_forall hwK_lim_tend)
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend_wK (ε / 4) (by linarith)
    have hwK₀_le : ∫ w, wK_lim K₀ w ∂L.μ_K ≤ (∫ w, limWm D_plus D_minus L.C₁ w ∂L.μ_K) + ε / 4 := by
      have := hK₀ K₀ le_rfl; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    let K : ℕ := K₀ + 1
    -- Step B: choose `J₀ ≥ 1` killing the finite-window indicator tail `(K * (4 + 24 * L.C₂)) / J₀ ≤ ε / 4`
    let J₀ : ℝ := max 1 (4 * (K : ℝ) * (4 + 24 * L.C₂) / ε)
    refine ⟨J₀, le_max_left 1 _, fun J hJ => ?_⟩
    have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hJ)
    have htail_J : ∀ m : ℕ,
        ∫ ω, (if J < (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ)))
          then max 0 ((L.SL m).H (L.stgLift m ω) (-1)) else 0) ∂L.ℙ_inf ≤ ε / 4 := fun m => by
      let S_sup (x : LiftState Torus) : ℝ :=
        (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun r => (L.SL m).H x (-((r + 1 : ℕ) : ℤ)))
      let A_m : Set (LiftState Torus) := { x | J < S_sup x }
      have hS_meas : Measurable S_sup :=
        measurable_finset_sup' _ fun r _ => (L.SL m).measurable_H (-((r + 1 : ℕ) : ℤ))
      have hA_meas : MeasurableSet A_m := measurableSet_lt measurable_const hS_meas
      have hS_le_sum : ∀ x, S_sup x ≤ ∑ r ∈ Finset.range K, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| := fun x => by
        refine Finset.sup'_le _ _ fun r hr => ?_
        have htel : (L.SL m).H x (-((r + 1 : ℕ) : ℤ)) =
            ∑ s ∈ Finset.range (r + 1), -((L.SL m).H (liftShiftZ (-(s + 1 : ℤ)) x) 1) := by
          clear hr
          induction r with
          | zero =>
            rw [Finset.sum_range_one]
            have h1 := H_shiftZ (L.SL m) (-1) 1 x
            rw [show (1 : ℤ) + -1 = 0 by omega, (L.SL m).H_zero] at h1
            norm_num; linarith
          | succ r ih =>
            rw [Finset.sum_range_succ, ← ih]
            have h1 := H_shiftZ (L.SL m) (-((r + 1 + 1 : ℕ) : ℤ)) 1 x
            rw [show (1 : ℤ) + -((r + 1 + 1 : ℕ) : ℤ) = -((r + 1 : ℕ) : ℤ) by omega] at h1
            have hcast : -(((r + 1 : ℕ) : ℤ) + 1) = -((r + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hcast]; linarith
        rw [htel]
        calc ∑ s ∈ Finset.range (r + 1), -((L.SL m).H (liftShiftZ (-(s + 1 : ℤ)) x) 1)
            ≤ ∑ s ∈ Finset.range (r + 1), |(L.SL m).H (liftShiftZ (-(s + 1 : ℤ)) x) 1| :=
              Finset.sum_le_sum fun s _ => by linarith [neg_le_abs ((L.SL m).H (liftShiftZ (-(s + 1 : ℤ)) x) 1)]
          _ ≤ ∑ s ∈ Finset.range K, |(L.SL m).H (liftShiftZ (-(s + 1 : ℤ)) x) 1| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by rw [Finset.mem_range] at hr; omega))
                (fun _ _ _ => abs_nonneg _)
      have hpt : ∀ x : LiftState Torus,
          (if J < S_sup x then max 0 ((L.SL m).H x (-1)) else 0) ≤
            (∑ r ∈ Finset.range K, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1|) *
              |(L.SL m).H x (-1)| / J := fun x => by
        split_ifs with hlt
        · have h1 : max 0 ((L.SL m).H x (-1)) ≤ |(L.SL m).H x (-1)| :=
            max_le (abs_nonneg _) (le_abs_self _)
          have h2 : 1 ≤ (∑ r ∈ Finset.range K, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1|) / J :=
            (one_le_div hJ_pos).mpr (hlt.le.trans (hS_le_sum x))
          calc max 0 ((L.SL m).H x (-1)) ≤ |(L.SL m).H x (-1)| := h1
            _ = 1 * |(L.SL m).H x (-1)| := (one_mul _).symm
            _ ≤ ((∑ r ∈ Finset.range K, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1|) / J) *
                  |(L.SL m).H x (-1)| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            _ = _ := by rw [div_mul_eq_mul_div]
        · exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)) hJ_pos.le
      have hterm_int : ∀ r : ℕ,
          Integrable (fun x : LiftState Torus =>
            |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| * |(L.SL m).H x (-1)|) (L.SL m).ν ∧
          ∫ x, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| * |(L.SL m).H x (-1)| ∂(L.SL m).ν ≤
            4 + 24 * L.C₂ := fun r => by
        have hsq1 : Integrable (fun x => ((L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1) ^ 2) (L.SL m).ν :=
          (liftShiftZ_mp (L.SL m) _).integrable_comp_of_integrable (L.SL m).integrable_H1_sq
        have hsq2 : Integrable (fun x => ((L.SL m).H x (-1)) ^ 2) (L.SL m).ν := by
          have heq : (fun x => ((L.SL m).H x (-1)) ^ 2) = fun x => ((L.SL m).H (liftShiftZ (-1) x) 1) ^ 2 :=
            funext fun x => by
              rw [H_shiftZ (L.SL m) (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, (L.SL m).H_zero, zero_sub, neg_sq]
          rw [heq]; exact (liftShiftZ_mp (L.SL m) (-1)).integrable_comp_of_integrable (L.SL m).integrable_H1_sq
        have hamgm : ∀ x, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| * |(L.SL m).H x (-1)| ≤
            (((L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1) ^ 2 + ((L.SL m).H x (-1)) ^ 2) / 2 := fun x => by
          nlinarith [sq_nonneg (|(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| - |(L.SL m).H x (-1)|),
            sq_abs ((L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1), sq_abs ((L.SL m).H x (-1))]
        have hm_p : Measurable fun x : LiftState Torus =>
            |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| * |(L.SL m).H x (-1)| :=
          (((L.SL m).measurable_H 1).comp (measurable_liftShiftZ _)).abs.mul ((L.SL m).measurable_H (-1)).abs
        have hint : Integrable (fun x => |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| * |(L.SL m).H x (-1)|) (L.SL m).ν :=
          ((hsq1.add hsq2).div_const 2).mono' hm_p.aestronglyMeasurable
            (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hamgm x)
        refine ⟨hint, (integral_mono hint ((hsq1.add hsq2).div_const 2) hamgm).trans ?_⟩
        change (∫ x, (((L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1) ^ 2 +
            ((L.SL m).H x (-1)) ^ 2) / 2 ∂(L.SL m).ν) ≤ 4 + 24 * L.C₂
        rw [integral_div, integral_add hsq1 hsq2,
          integral_comp_measurePreserving (g := fun x => ((L.SL m).H x 1) ^ 2)
            (liftShiftZ_mp (L.SL m) _) (L.SL m).integrable_H1_sq.aestronglyMeasurable]
        have hHm1_le : ∫ x, ((L.SL m).H x (-1)) ^ 2 ∂(L.SL m).ν ≤ 4 + 24 * L.C₂ := by
          have heq : (fun x => ((L.SL m).H x (-1)) ^ 2) = fun x => ((L.SL m).H (liftShiftZ (-1) x) 1) ^ 2 :=
            funext fun x => by
              rw [H_shiftZ (L.SL m) (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, (L.SL m).H_zero, zero_sub, neg_sq]
          rw [heq]
          exact (integral_comp_measurePreserving (g := fun x => ((L.SL m).H x 1) ^ 2)
            (liftShiftZ_mp (L.SL m) (-1)) (L.SL m).integrable_H1_sq.aestronglyMeasurable).le.trans
            (L.SL m).H1_sq_le
        linarith [(L.SL m).H1_sq_le, hHm1_le]
      have hdom_int : Integrable (fun x : LiftState Torus =>
          (∑ r ∈ Finset.range K, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1|) *
            |(L.SL m).H x (-1)| / J) (L.SL m).ν := by
        have heq : (fun x : LiftState Torus =>
            (∑ r ∈ Finset.range K, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1|) *
              |(L.SL m).H x (-1)| / J) =
            fun x => (∑ r ∈ Finset.range K,
              |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| * |(L.SL m).H x (-1)|) / J :=
          funext fun x => by rw [Finset.sum_mul]
        rw [heq]; exact (integrable_finsetSum _ fun r _ => (hterm_int r).1).div_const J
      have hite_meas : Measurable fun x : LiftState Torus =>
          if J < S_sup x then max 0 ((L.SL m).H x (-1)) else 0 :=
        Measurable.ite hA_meas (measurable_const.max ((L.SL m).measurable_H (-1))) measurable_const
      have hite_int : Integrable (fun x : LiftState Torus =>
          if J < S_sup x then max 0 ((L.SL m).H x (-1)) else 0) (L.SL m).ν :=
        hdom_int.mono' hite_meas.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> simp)]; exact hpt x)
      have hmap_ite : (∫ ω, (if J < S_sup (L.stgLift m ω) then max 0 ((L.SL m).H (L.stgLift m ω) (-1)) else 0) ∂L.ℙ_inf) =
          ∫ x, (if J < S_sup x then max 0 ((L.SL m).H x (-1)) else 0) ∂(L.SL m).ν := by
        rw [← (L.stgLift_mp m).map_eq, integral_map (L.measurable_stgLift m).aemeasurable
          (by rw [(L.stgLift_mp m).map_eq]; exact hite_meas.aestronglyMeasurable)]
      change (∫ ω, (if J < S_sup (L.stgLift m ω) then max 0 ((L.SL m).H (L.stgLift m ω) (-1)) else 0) ∂L.ℙ_inf) ≤ ε / 4
      rw [hmap_ite]
      refine (integral_mono hite_int hdom_int hpt).trans ?_
      have heq_s : (fun x : LiftState Torus =>
          (∑ r ∈ Finset.range K, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1|) *
            |(L.SL m).H x (-1)| / J) =
          fun x => (∑ r ∈ Finset.range K,
            |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| * |(L.SL m).H x (-1)|) / J :=
        funext fun x => by rw [Finset.sum_mul]
      rw [heq_s, integral_div, integral_finsetSum _ fun r _ => (hterm_int r).1]
      have hsum_le : ∑ r ∈ Finset.range K,
          ∫ x, |(L.SL m).H (liftShiftZ (-(r + 1 : ℤ)) x) 1| * |(L.SL m).H x (-1)| ∂(L.SL m).ν ≤
          (K : ℝ) * (4 + 24 * L.C₂) := by
        calc ∑ r ∈ Finset.range K, _ ≤ ∑ _r ∈ Finset.range K, (4 + 24 * L.C₂) :=
              Finset.sum_le_sum fun r _ => (hterm_int r).2
          _ = (K : ℝ) * (4 + 24 * L.C₂) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hJ_ge : 4 * (K : ℝ) * (4 + 24 * L.C₂) / ε ≤ J := (le_max_right 1 _).trans hJ
      calc (∑ r ∈ Finset.range K, _) / J ≤ ((K : ℝ) * (4 + 24 * L.C₂)) / J :=
            div_le_div_of_nonneg_right hsum_le hJ_pos.le
        _ ≤ ε / 4 := by
            rw [div_le_div_iff₀ hJ_pos (by norm_num : (0 : ℝ) < 4)]
            have := (div_le_iff₀ hε).mp hJ_ge; linarith
    -- Step C: `∫ wK_stg m → ∫ wK_lim K₀` and `∫ max 0 (limWm - pairWidthBwd (H_m) J) → 0`
    let wK_stg (m : ℕ) (ω : L.Ω_inf) : ℝ :=
      max 0 ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ))))
    have hwK_sq_pt : ∀ m ω, (wK_stg m ω) ^ 2 ≤ ((L.SL m).H (L.stgLift m ω) (-1)) ^ 2 := fun m ω => by
      have hle : wK_stg m ω ≤ |(L.SL m).H (L.stgLift m ω) (-1)| :=
        max_le (abs_nonneg _) ((Finset.inf'_le (f := fun r : ℕ => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ)))
          (Finset.mem_range.mpr (Nat.succ_pos K₀))).trans (le_abs_self _))
      have hnn : 0 ≤ wK_stg m ω := le_max_left 0 _
      nlinarith [sq_abs ((L.SL m).H (L.stgLift m ω) (-1))]
    have hwK_stg_meas : ∀ m, Measurable (wK_stg m) := fun m =>
      measurable_const.max (measurable_finset_inf' _ fun r _ =>
        ((L.SL m).measurable_H (-((r + 1 : ℕ) : ℤ))).comp (L.measurable_stgLift m))
    have hwK_sq_int : ∀ m, Integrable (fun ω => (wK_stg m ω) ^ 2) L.ℙ_inf := fun m =>
      (hHm1_sq m).1.mono' ((hwK_stg_meas m).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hwK_sq_pt m ω)
    have hwK_stg_tend : Tendsto (fun m => ∫ ω, wK_stg m ω ∂L.ℙ_inf) atTop
        (𝓝 (∫ w, wK_lim K₀ w ∂L.μ_K)) := by
      have hlim_eq : ∫ w, wK_lim K₀ w ∂L.μ_K = ∫ ω, wK_lim K₀ (L.limRec ω) ∂L.ℙ_inf := by
        rw [L.μ_K_eq, integral_map L.measurable_limRec.aemeasurable
          (measurable_const.max (measurable_finset_inf' Finset.nonempty_range_add_one
            fun r _ => measurable_limH D_plus D_minus L.C₁ (-((r + 1 : ℕ) : ℤ)))).aestronglyMeasurable]
      rw [hlim_eq]
      refine (integrable_sq_and_tendsto_integral_of_ae_tendsto (f := wK_stg) (M := 4 + 24 * L.C₂)
        (by linarith [L.hC₂_pos])
        (fun m => (hwK_stg_meas m).aestronglyMeasurable)
        ((measurable_const.max (measurable_finset_inf' Finset.nonempty_range_add_one
          fun r _ => measurable_limH D_plus D_minus L.C₁ (-((r + 1 : ℕ) : ℤ)))).comp
          L.measurable_limRec).aestronglyMeasurable
        hwK_sq_int (fun m => (integral_mono (hwK_sq_int m) (hHm1_sq m).1 (hwK_sq_pt m)).trans (hHm1_sq m).2) ?_).2.2.2
      · filter_upwards [L.ae_coupled] with ω hω
        have hfin : ∀ r ∈ Finset.range K,
            Tendsto (fun m => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ))) atTop
              (𝓝 (limH D_plus D_minus L.C₁ (L.limRec ω) (-((r + 1 : ℕ) : ℤ)))) := fun r _ =>
          (hω.2.2.2.2.2.2 (-((r + 1 : ℕ) : ℤ))).2.2.2.2.1
        have hinf_t : Tendsto (fun m => (Finset.range K).inf' (Finset.nonempty_range_iff.mpr (by omega))
            (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ)))) atTop
            (𝓝 ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr (by omega))
              (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) (-((r + 1 : ℕ) : ℤ))))) :=
          tendsto_finset_inf' _ _ _ hfin
        exact tendsto_const_nhds.max hinf_t
    have hneg_part_tend : Tendsto (fun m => ∫ ω, max 0 (limWm D_plus D_minus L.C₁ (L.limRec ω) -
        pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J) ∂L.ℙ_inf) atTop (𝓝 0) := by
      have hdom_c : Tendsto (fun m => ∫ ω, max 0 (limWm D_plus D_minus L.C₁ (L.limRec ω) -
          pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J) ∂L.ℙ_inf) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂L.ℙ_inf)) := by
        refine tendsto_integral_of_dominated_convergence (fun ω => limWm D_plus D_minus L.C₁ (L.limRec ω))
          (fun m => (measurable_const.max ((measurable_limWm D_plus D_minus L.C₁).comp L.measurable_limRec |>.sub
            ((measurable_pairWidthBwd (L.SL m) J).comp (L.measurable_stgLift m)))).aestronglyMeasurable)
          hWm_int (fun m => Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
            have hnn_w : 0 ≤ pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J := le_max_left 0 _
            have hnn_l : 0 ≤ limWm D_plus D_minus L.C₁ (L.limRec ω) := le_max_left 0 _
            exact max_le hnn_l (by linarith)) ?_
        filter_upwards [L.ae_coupled, hae_clean, hae_neg_inf] with ω hω hcl hneg
        by_cases hwm0 : limWm D_plus D_minus L.C₁ (L.limRec ω) = 0
        · refine tendsto_const_nhds.congr fun m => ?_
          rw [hwm0, zero_sub]; symm
          have hnn_w : 0 ≤ pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J := le_max_left 0 _
          exact max_eq_left (by linarith)
        · have hwm_pos : 0 < limWm D_plus D_minus L.C₁ (L.limRec ω) :=
            lt_of_le_of_ne (le_max_left 0 _) (Ne.symm hwm0)
          have hv_neg : limSignedSpeed D_plus D_minus hC (L.limRec ω) < 0 := hneg hwm_pos
          have hb_rate := ((goodLim_rates hC hcl.1).1 hcl.2).2
          have hb_top : Tendsto (fun n : ℕ => limH D_plus D_minus L.C₁ (L.limRec ω) (-(n : ℤ))) atTop atTop := by
            have hpos_r : Tendsto (fun n : ℕ => limH D_plus D_minus L.C₁ (L.limRec ω) (-(n : ℤ)) / (n : ℝ))
                atTop (𝓝 (-limSignedSpeed D_plus D_minus hC (L.limRec ω))) :=
              hb_rate.neg.congr fun n => by rw [div_neg, neg_neg]
            have hmul := Filter.Tendsto.pos_mul_atTop (neg_pos.mpr hv_neg) hpos_r tendsto_natCast_atTop_atTop
            refine hmul.congr' (eventually_ge_atTop 1 |>.mono fun n hn => ?_)
            have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; field_simp [hnp.ne']
          obtain ⟨i₀, hi₀⟩ := (Filter.tendsto_atTop.mp hb_top (limWm D_plus D_minus L.C₁ (L.limRec ω) + J + 1)).exists
          have hi₀_pos : 1 ≤ i₀ := by
            by_contra h0; push Not at h0
            have heq0 : i₀ = 0 := by omega
            rw [heq0, Nat.cast_zero, neg_zero, limH_zero] at hi₀; linarith
          have hinf_ge : limWm D_plus D_minus L.C₁ (L.limRec ω) ≤
              min ((Finset.range i₀).inf' (Finset.nonempty_range_iff.mpr (by omega))
                (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) (-((r + 1 : ℕ) : ℤ))))
                (limH D_plus D_minus L.C₁ (L.limRec ω) (-(i₀ : ℤ)) - J) := by
            refine le_min (Finset.le_inf' _ _ fun r _ => ?_) (by linarith)
            have hbdd : BddBelow (range fun n : ℕ => limH D_plus D_minus L.C₁ (L.limRec ω) (-((n : ℤ) + 1))) := by
              by_contra hnb; unfold limWm at hwm_pos
              rw [Real.iInf_of_not_bddBelow hnb, max_self] at hwm_pos; exact lt_irrefl 0 hwm_pos
            have hle := ciInf_le hbdd r
            have hwm_eq : limWm D_plus D_minus L.C₁ (L.limRec ω) =
                ⨅ n : ℕ, limH D_plus D_minus L.C₁ (L.limRec ω) (-((n : ℤ) + 1)) := by
              unfold limWm at hwm_pos ⊢; exact max_eq_right (by
                by_contra hlt; push Not at hlt
                rw [max_eq_left hlt.le] at hwm_pos; exact lt_irrefl 0 hwm_pos)
            rw [hwm_eq]; simpa [Nat.cast_add, Nat.cast_one] using hle
          have hterm_tend : Tendsto (fun m => min ((Finset.range i₀).inf' (Finset.nonempty_range_iff.mpr (by omega))
              (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ))))
              ((L.SL m).H (L.stgLift m ω) (-(i₀ : ℤ)) - J)) atTop
              (𝓝 (min ((Finset.range i₀).inf' (Finset.nonempty_range_iff.mpr (by omega))
                (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) (-((r + 1 : ℕ) : ℤ))))
                (limH D_plus D_minus L.C₁ (L.limRec ω) (-(i₀ : ℤ)) - J))) :=
            (tendsto_finset_inf' _ _ _ fun r _ => (hω.2.2.2.2.2.2 (-((r + 1 : ℕ) : ℤ))).2.2.2.2.1).min
              ((hω.2.2.2.2.2.2 (-(i₀ : ℤ))).2.2.2.2.1.sub tendsto_const_nhds)
          have hdom_tend : Tendsto (fun m => max 0 (limWm D_plus D_minus L.C₁ (L.limRec ω) -
              min ((Finset.range i₀).inf' (Finset.nonempty_range_iff.mpr (by omega))
                (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ))))
                ((L.SL m).H (L.stgLift m ω) (-(i₀ : ℤ)) - J))) atTop (𝓝 0) := by
            have h1 := (tendsto_const_nhds (x := (0 : ℝ))).max
              ((tendsto_const_nhds (x := limWm D_plus D_minus L.C₁ (L.limRec ω))).sub hterm_tend)
            rwa [max_eq_left (sub_nonpos.mpr hinf_ge)] at h1
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_tend
            (fun _ => le_max_left 0 _) (fun m => max_le_max_left 0 (sub_le_sub_left ?_ _))
          have hbdd_m : BddAbove (range fun n : ℕ =>
              min ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
                (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ))))
                ((L.SL m).H (L.stgLift m ω) (-((n + 1 : ℕ) : ℤ)) - J)) :=
            ⟨(L.SL m).H (L.stgLift m ω) (-1), by
              rintro _ ⟨n, rfl⟩
              exact (min_le_left _ _).trans (Finset.inf'_le (f := fun r : ℕ => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ)))
                (Finset.mem_range.mpr (Nat.succ_pos n)))⟩
          have hle_i : min ((Finset.range (i₀ - 1 + 1)).inf' Finset.nonempty_range_add_one
              (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ))))
              ((L.SL m).H (L.stgLift m ω) (-((i₀ - 1 + 1 : ℕ) : ℤ)) - J) ≤
              pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J :=
            (le_ciSup hbdd_m (i₀ - 1)).trans (le_max_right 0 _)
          simpa only [show i₀ - 1 + 1 = i₀ by omega] using hle_i
      simpa using hdom_c
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hwK_stg_tend (ε / 4) (by linarith)
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hneg_part_tend (ε / 8) (by linarith)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    have hm1 : M₁ ≤ m := (le_max_left _ _).trans hm
    have hm2 : M₂ ≤ m := (le_max_right _ _).trans hm
    have h1 := hM₁ m hm1; rw [Real.dist_eq] at h1
    have h2 := hM₂ m hm2; rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_max_left 0 _)] at h2
    have hwb_int : Integrable (fun ω => pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J) L.ℙ_inf := by
      have hm_wb : Measurable fun ω => pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J :=
        (measurable_pairWidthBwd (L.SL m) J).comp (L.measurable_stgLift m)
      have hsq_m : Integrable (fun ω => (pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J) ^ 2) L.ℙ_inf :=
        (hHm1_sq m).1.mono' (hm_wb.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hnn : 0 ≤ pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J := le_max_left 0 _
          have hle := (pairWidthBwd_le_max_Hm1 ((L.SL m).H (L.stgLift m ω)) J).trans
            (max_le (abs_nonneg _) (le_abs_self _))
          nlinarith [sq_abs ((L.SL m).H (L.stgLift m ω) (-1))])
      exact ((integrable_const (1 : ℝ)).add hsq_m).mono' hm_wb.aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J - 1)])
    have hneg_int : Integrable (fun ω => max 0 (limWm D_plus D_minus L.C₁ (L.limRec ω) -
        pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J)) L.ℙ_inf :=
      (integrable_const 0).sup (hWm_int.sub hwb_int)
    have habs_id : (fun ω => |pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J -
        limWm D_plus D_minus L.C₁ (L.limRec ω)|) =
        fun ω => (pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J - limWm D_plus D_minus L.C₁ (L.limRec ω)) +
          2 * max 0 (limWm D_plus D_minus L.C₁ (L.limRec ω) -
            pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J) := funext fun ω => by
      rcases le_total (limWm D_plus D_minus L.C₁ (L.limRec ω))
        (pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
    have hHm1_int : Integrable (fun ω => |(L.SL m).H (L.stgLift m ω) (-1)|) L.ℙ_inf :=
      ((integrable_const (1 : ℝ)).add (hHm1_sq m).1).mono'
        (((L.SL m).measurable_H (-1)).comp (L.measurable_stgLift m)).abs.aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_abs]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|(L.SL m).H (L.stgLift m ω) (-1)| - 1), sq_abs ((L.SL m).H (L.stgLift m ω) (-1))])
    have hwK_int : Integrable (wK_stg m) L.ℙ_inf :=
      hHm1_int.mono' (hwK_stg_meas m).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact max_le (abs_nonneg _) ((Finset.inf'_le (f := fun r : ℕ => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ)))
          (Finset.mem_range.mpr (Nat.succ_pos K₀))).trans (le_abs_self _)))
    have hite_int : Integrable (fun ω => if J < (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ)))
        then max 0 ((L.SL m).H (L.stgLift m ω) (-1)) else 0) L.ℙ_inf :=
      hHm1_int.mono' (Measurable.ite (measurableSet_lt measurable_const
        (measurable_finset_sup' _ fun r _ => ((L.SL m).measurable_H (-((r + 1 : ℕ) : ℤ))).comp (L.measurable_stgLift m)))
        (measurable_const.max (((L.SL m).measurable_H (-1)).comp (L.measurable_stgLift m)))
        measurable_const).aestronglyMeasurable (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> simp)]
          split_ifs
          · exact max_le (abs_nonneg _) (le_abs_self _)
          · exact abs_nonneg _)
    have hwb_le_int : ∫ ω, pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J ∂L.ℙ_inf ≤
        (∫ ω, wK_stg m ω ∂L.ℙ_inf) + ε / 4 := by
      have h1' := integral_mono hwb_int (hwK_int.add hite_int) fun ω =>
        pairWidthBwd_le_finWindow_add ((L.SL m).H (L.stgLift m ω)) J K (by omega)
      have hadd := integral_add hwK_int hite_int
      change (∫ ω, pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J ∂L.ℙ_inf) ≤
        ∫ ω, (wK_stg m ω + if J < (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun r => (L.SL m).H (L.stgLift m ω) (-((r + 1 : ℕ) : ℤ)))
          then max 0 ((L.SL m).H (L.stgLift m ω) (-1)) else 0) ∂L.ℙ_inf at h1'
      linarith [h1', hadd, htail_J m]
    have hWm_eq_K : ∫ ω, limWm D_plus D_minus L.C₁ (L.limRec ω) ∂L.ℙ_inf =
        ∫ w, limWm D_plus D_minus L.C₁ w ∂L.μ_K := by
      rw [L.μ_K_eq, integral_map L.measurable_limRec.aemeasurable
        (measurable_limWm D_plus D_minus L.C₁).aestronglyMeasurable]
    have hadd_abs := integral_add (hwb_int.sub hWm_int) (hneg_int.const_mul 2)
    dsimp only [Pi.sub_apply] at hadd_abs
    have hsub_abs := integral_sub hwb_int hWm_int
    have hmul_abs := integral_const_mul (μ := L.ℙ_inf) (2 : ℝ)
      (fun ω => max 0 (limWm D_plus D_minus L.C₁ (L.limRec ω) -
        pairWidthBwd ((L.SL m).H (L.stgLift m ω)) J))
    rw [habs_id]
    linarith [(abs_lt.mp h1).2, hwK₀_le, hwb_le_int, h2, hadd_abs, hsub_abs, hmul_abs, hWm_eq_K]
  · intro J_seq hJ_top
    filter_upwards [L.ae_coupled] with ω hω K hK
    have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    let M_K : ℝ := (Finset.range K).sup' hne (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ))
    have hsup_tend : Tendsto (fun m => (Finset.range K).sup' hne
        (fun r => (L.SL m).H (L.stgLift m ω) ((r + 1 : ℕ) : ℤ))) atTop (𝓝 M_K) :=
      tendsto_finset_sup' _ _ _ fun r _ => (hω.2.2.2.2.2.2 ((r + 1 : ℕ) : ℤ)).2.2.2.2.1
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsup_tend 1 zero_lt_one),
      Filter.tendsto_atTop.mp hJ_top (M_K + 2)] with m hm1 hm2
    have hlt_J : (Finset.range K).sup' hne (fun r => (L.SL m).H (L.stgLift m ω) ((r + 1 : ℕ) : ℤ)) ≤ J_seq m := by
      rw [Real.dist_eq] at hm1; linarith [(abs_lt.mp hm1).2]
    have hle := pairWidthFwd_le_finWindow_add ((L.SL m).H (L.stgLift m ω)) (J_seq m) K hK
    simpa only [not_lt.mpr hlt_J, ↓reduceIte, add_zero] using hle

end SmallParameterStandardMap.TwoPeak.R18
