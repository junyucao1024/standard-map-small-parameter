module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2c2a1_SliceStrip

@[expose] public section

/-! # `R18` Step 9b3b2c2a. Separation of probes on the Q arm -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

/-! ## 3. `X`-Probe `Q`-Pair Asymptotic Strip Bound -/

/-- Every distinct `Q`-probe pair `(i, j)` (`i ≠ j : Fin (n + 3)`) has `4 * η`-strip probability
`≤ 12 * η` for all sufficiently large `n`. -/
lemma stageLaw_X_probe_Q_pair_strip_le {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let SL := L.SL (S.sub' (A.sub₀ n))
      let β := A.β_seq (A.sub₀ n)
      let Λ := A.stageLaw hℓ_nn hℓ_lt n
      ∀ (r c : Fin (n + 2)) (i j : Fin (n + 3)), i ≠ j →
        let pairQ : StageOmega n → Fin (n + 3) → LiftState Torus :=
          fun ω => Fin.cons (α := fun _ => LiftState Torus) (ω.1.2.2 r c) (fun u => ω.2.2.1 (r, c) u)
        (Λ { ω : StageOmega n |
          let x0 := ω.1.2.2 r c
          let b0 := r15BandOf SL x0
          let θ0 := r15TagOf SL β x0
          |dyadicFloorRescale (r15DepthXQ b0 θ0 ω.1.2.1) (r15YCoordQ SL θ0 (pairQ ω i)) -
            dyadicFloorRescale (r15DepthXQ b0 θ0 ω.1.2.1) (r15YCoordQ SL θ0 (pairQ ω j))| ≤ 4 * η }).toReal ≤
          12 * η := by
  have hL_pos : 0 < ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2 := by
    have hlt_top := limitingMeanExponent_lt_top D_plus D_minus hC
    have h1 := ENNReal.toReal_strict_mono hlt_top.ne hℓ_lt
    rw [ENNReal.toReal_ofReal hℓ_nn] at h1; linarith
  set Z_min : ℝ := (25 / 64 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2)
  have hZmin_pos : 0 < Z_min := by positivity
  set δ_s : ℝ := min 1 η
  have hδ_pos : 0 < δ_s := lt_min zero_lt_one hη
  have hδ_le_η : δ_s ≤ η := min_le_right _ _
  have hmin_eq : min 1 δ_s = δ_s := min_eq_right (min_le_left _ _)
  obtain ⟨r_dig, hr_dig⟩ : ∃ r_dig : ℕ, 4 * (2 : ℝ) ^ (-(r_dig : ℤ)) / δ_s ≤ η := by
    have hlim : Tendsto (fun k : ℕ => 4 * ((2 : ℝ)⁻¹) ^ k / δ_s) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
      simpa using (h0.const_mul 4).div_const δ_s
    obtain ⟨k, hk⟩ := (tendsto_order.mp hlim).2 η hη |>.exists
    refine ⟨k, ?_⟩
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ)⁻¹) ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hpow]; exact hk.le
  let C_tag : ℝ := (42 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + 2)
  let E_Q : ℕ → ℝ := fun n =>
    (r_dig : ℝ) * (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
        6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + A.β_seq (A.sub₀ n))) +
      Z_min⁻¹ * (64 * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n)))
  have hEQ_lim : Tendsto E_Q atTop (𝓝 0) := by
    have h1 := tendsto_linear_div_two_pow_zero A.hb_grow
    have hβ0 : Tendsto (fun n => A.β_seq (A.sub₀ n)) atTop (𝓝 0) :=
      A.hβ_lim.comp A.hsub₀_mono.tendsto_atTop
    have hrt0 : Tendsto (fun n => 1 / Real.sqrt ((2 : ℝ) ^ A.b_min n)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n => Real.sqrt ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n)) (fun _ => by positivity) (fun n => ?_) (by simpa using h1.sqrt)
      rw [one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (A.b_min n)]) (by positivity))
    have hcomb : Tendsto E_Q atTop (𝓝 ((r_dig : ℝ) * (8 / 7 * (C_tag * 0 + 6 * (0 + 0)) + Z_min⁻¹ * (64 * 0)))) :=
      (((h1.const_mul C_tag).add ((hrt0.add hβ0).const_mul 6)).const_mul (8 / 7)).add
        ((h1.const_mul 64).const_mul Z_min⁻¹) |>.const_mul (r_dig : ℝ)
    simpa using hcomb
  have hsqrt_lim : Tendsto (fun n => 2 * Real.sqrt ((Real.log 2 / (99 / 100 : ℝ)) * E_Q n) / δ_s) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => 2 * Real.sqrt ((Real.log 2 / (99 / 100 : ℝ)) * E_Q n) / δ_s) atTop
        (𝓝 (2 * Real.sqrt ((Real.log 2 / (99 / 100 : ℝ)) * 0) / δ_s)) :=
      (((hEQ_lim.const_mul _).sqrt).const_mul 2).div_const δ_s
    simpa using h0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hsqrt_lim).2 η hη)
  refine ⟨N₀, fun n hn => ?_⟩
  intro SL β Λ r c i j hij pairQ
  have _hSL := SL.isProb
  have _hstd := standardBorelSpace_liftStateTorus
  have _hPtl := A.isProb_trimLaw hℓ_nn hℓ_lt n
  have hd := r15_domAct_bθ_decomp A n
  have hb_props := A.stageLaw_basic_props hℓ_nn hℓ_lt n
  let F_bθ := r15ActBTheta A n
  have hZ_ge : Z_min ≤ (A.Zact n).toReal := A.hZ_ge n
  have hZ_toR_pos : 0 < (A.Zact n).toReal := lt_of_lt_of_le hZmin_pos hZ_ge
  have hZ_pos : 0 < ∑ a ∈ F_bθ, SL.ν (r15SliceBTheta A n a) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2) := by
    rw [← hd.2.2.2]
    by_contra h0; push Not at h0
    have hz : A.Zact n = 0 := le_antisymm h0 bot_le
    rw [hz, ENNReal.toReal_zero] at hZ_toR_pos; exact lt_irrefl 0 hZ_toR_pos
  let idxOf : LiftState Torus → ℕ × R15Tag := fun x => (r15BandOf SL x, r15TagOf SL β x)
  have hidx_m : Measurable idxOf := (measurable_r15BandOf SL).prodMk (measurable_r15TagOf SL β)
  let w_of : ℕ × R15Tag → LiftState Torus → ℝ := fun a => r15WCoordQ SL a.2
  let y_of : ℕ × R15Tag → LiftState Torus → ℝ := fun a => r15YCoordQ SL a.2
  let n_of : ℕ × R15Tag → ℝ → ℕ := fun a => r15DepthXQ a.1 a.2
  let n_lo : ℕ × R15Tag → ℕ := fun a =>
    Nat.ceil ((a.2.bHat ((2 : ℝ) ^ a.1) + (99 / 100 : ℝ) * ((1 / 32 : ℝ) * (2 : ℝ) ^ a.1)) / Real.log 2)
  let n_hi : ℕ × R15Tag → ℕ := fun a =>
    Nat.ceil ((a.2.bHat ((2 : ℝ) ^ a.1) + (99 / 100 : ℝ) * (2 * (2 : ℝ) ^ a.1)) / Real.log 2) + r_dig
  have hn_spec : ∀ a ∈ F_bθ, ∀ t ∈ r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2,
      0 < a.2.bHat ((2 : ℝ) ^ a.1) + (99 / 100 : ℝ) * t ∧
      n_of a t = Nat.ceil ((a.2.bHat ((2 : ℝ) ^ a.1) + (99 / 100 : ℝ) * t) / Real.log 2) ∧
      n_lo a ≤ n_of a t ∧ n_of a t ≤ n_hi a - r_dig := fun a ha t ht => by
    have hvb := r15TagTrimIoo_vol_bounds A n ha
    have hDb128 := (hd.1 a ha).2.2.2.2.1
    have ht_sub := hvb.2.2.2.2.1 ht
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hinv_le : 1 / (2 : ℝ) ^ a.1 ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    refine ⟨by linarith [hvb.2.2.2.2.2.1, ht_sub.1], rfl,
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [ht_sub.1]) hlog2.le), ?_⟩
    have hsub_eq : n_hi a - r_dig =
        Nat.ceil ((a.2.bHat ((2 : ℝ) ^ a.1) + (99 / 100 : ℝ) * (2 * (2 : ℝ) ^ a.1)) / Real.log 2) :=
      Nat.add_sub_cancel _ r_dig
    rw [hsub_eq]
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [ht_sub.2]) hlog2.le)
  have hE_bd : ((∑ a ∈ F_bθ, SL.ν (r15SliceBTheta A n a) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2)).toReal)⁻¹ *
      ∑ a ∈ F_bθ, (SL.ν (r15SliceBTheta A n a)).toReal *
        (∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r_dig),
          ((r_dig : ℝ) * Real.log 2 - condFinEnt
            (((SL.ν (r15SliceBTheta A n a))⁻¹ • SL.ν.restrict (r15SliceBTheta A n a)).map
              (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r_dig (y_of a x)))))) ≤ E_Q n := by
    rw [← hd.2.2.2]
    have hwin_a : ∀ a ∈ F_bθ,
        (SL.ν (r15SliceBTheta A n a)).toReal *
          (∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r_dig),
            ((r_dig : ℝ) * Real.log 2 - condFinEnt
              (((SL.ν (r15SliceBTheta A n a))⁻¹ • SL.ν.restrict (r15SliceBTheta A n a)).map
                (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r_dig (y_of a x)))))) ≤
          (r_dig : ℝ) * ((SL.ν (r15SliceBTheta A n a)).toReal *
            (((n_hi a - n_lo a : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) a.2.s_Q
                (n_lo a) (n_hi a - n_lo a) (r15SliceBTheta A n a)))) := fun a ha => by
      set Sa := r15SliceBTheta A n a
      have ha_p := hd.1 a ha
      have hpos_a : 0 < (SL.ν Sa).toReal := ENNReal.toReal_pos ha_p.2.1.ne' ha_p.2.2.1.ne
      have hswap : ∀ m : ℕ, condFinEnt (((SL.ν Sa)⁻¹ • SL.ν.restrict Sa).map
            (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r_dig (y_of a x)))) =
          condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) a.2.s_Q m r_dig Sa) := fun m =>
        condFinEnt_swap_eq_axisSubLaw SL (measurable_valleyQDate SL) a.2.s_Q m r_dig ha_p.2.1 ha_p.2.2.1
      simp_rw [hswap, Finset.mul_sum]
      have hmap_le : Measure.map (fun x : LiftState Torus =>
            signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.s_Q
              ((liftShiftZ (valleyQDate (SL.H x) x.2.2) x).1 0)) (SL.ν.restrict Sa) ≤
          sheetRectMeas (SD_all (S.sub' (A.sub₀ n))) a.2.s_Q := by
        let shiftQ : LiftState Torus → LiftState Torus := fun x => liftShiftZ (valleyQDate (SL.H x) x.2.2) x
        have hm_shQ : Measurable shiftQ := by
          intro U hU
          have heq : shiftQ ⁻¹' U = ⋃ z : ℤ, (fun x => valleyQDate (SL.H x) x.2.2) ⁻¹' {z} ∩ liftShiftZ z ⁻¹' U := by
            ext x; simp only [shiftQ, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
            exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨z, hz, h⟩ => hz ▸ h⟩
          rw [heq]; exact MeasurableSet.iUnion fun z =>
            (measurable_valleyQDate SL (measurableSet_singleton z)).inter (hU.preimage (measurable_liftShiftZ z))
        have hm_c0 : Measurable fun x : LiftState Torus =>
            signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.s_Q (x.1 0) :=
          (measurable_signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.s_Q).comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst)
        have hcomp : (fun x : LiftState Torus =>
            signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.s_Q ((shiftQ x).1 0)) =
            (fun x => signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.s_Q (x.1 0)) ∘ shiftQ := rfl
        have hsh_m : MeasurableSet { x : LiftState Torus | (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet (x.1 0) = a.2.sh_Q } :=
          ((F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).measurable_sheet.comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst))
            (measurableSet_singleton _)
        have hsh_sub : SL.ν.restrict Sa = (SL.ν.restrict Sa).restrict (shiftQ ⁻¹' { x | (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet (x.1 0) = a.2.sh_Q }) := by
          rw [Measure.restrict_restrict (hsh_m.preimage hm_shQ)]
          congr 1; ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
          symm; rw [and_iff_right_iff_imp]
          intro hx; have hθ := (ha_p.2.2.2.2.2 x hx).2.2.2.1
          have hsh := congrArg R15Tag.sh_Q hθ; simpa [r15TagOf, shiftQ, liftShiftZ] using hsh
        have hmapQ : Measure.map shiftQ (SL.ν.restrict Sa) ≤ SL.ν :=
          map_shiftQ_le SL ha_p.1 fun x hx => by
            have hx_s := (ha_p.2.2.2.2.2 x hx).1
            exact ⟨lt_of_le_of_lt bot_le hx_s.1.2.1, hx_s.1.2.2.1⟩
        calc Measure.map (fun x => signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.s_Q ((shiftQ x).1 0)) (SL.ν.restrict Sa)
            = Measure.map (fun x => signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.s_Q (x.1 0))
                ((Measure.map shiftQ (SL.ν.restrict Sa)).restrict { x | (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet (x.1 0) = a.2.sh_Q }) := by
              rw [hcomp, ← Measure.map_map hm_c0 hm_shQ]
              rw [Measure.restrict_map hm_shQ hsh_m, ← hsh_sub]
          _ ≤ sheetRectMeas (SD_all (S.sub' (A.sub₀ n))) a.2.s_Q :=
              map_signedAxisCoord_le_sheetRectMeas (SD_all (S.sub' (A.sub₀ n))) SL hmapQ a.2.sh_Q a.2.s_Q
      have hle_n : n_lo a + r_dig ≤ n_hi a := by
        dsimp only [n_lo, n_hi]
        have h1 : Nat.ceil ((a.2.bHat ((2 : ℝ) ^ a.1) + (99 / 100 : ℝ) * ((1 / 32 : ℝ) * (2 : ℝ) ^ a.1)) / Real.log 2) ≤
            Nat.ceil ((a.2.bHat ((2 : ℝ) ^ a.1) + (99 / 100 : ℝ) * (2 * (2 : ℝ) ^ a.1)) / Real.log 2) :=
          Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) < (2 : ℝ) ^ a.1 by positivity])
            (Real.log_pos (by norm_num)).le)
        omega
      exact sum_axisSubLaw_deficiency_window_le (SD_all (S.sub' (A.sub₀ n))) SL
        (measurable_valleyQDate SL) a.2.s_Q ha_p.1 hpos_a hmap_le hle_n
    have hband_bd : ∀ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
        let D_b : ℝ := (2 : ℝ) ^ k_b
        let F_kb := F_bθ.filter (fun a => a.1 = k_b)
        let Z_kb : ℝ := ∑ a ∈ F_kb, (SL.ν (r15SliceBTheta A n a)).toReal * (volume (r15TagTrimIoo D_b a.2)).toReal
        ∑ a ∈ F_kb, (SL.ν (r15SliceBTheta A n a)).toReal *
          (((n_hi a - n_lo a : ℕ) : ℝ) * Real.log 2 -
            condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) a.2.s_Q
              (n_lo a) (n_hi a - n_lo a) (r15SliceBTheta A n a))) ≤
          Z_kb * (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
            6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β))) + 16 * ((1 + (k_b : ℝ)) / D_b) := fun k_b hk_b => by
      intro D_b F_kb Z_kb
      have htag := r15_band_tag_log_card_div_le A n hk_b
      set Θ := r15TagFinset A.C_T0 D_b β
      let Sel_b : Set (LiftState Torus) := ⋃ a ∈ F_kb, r15SliceBTheta A n a
      have hSel_m : MeasurableSet Sel_b :=
        Finset.measurableSet_biUnion _ fun a ha => (hd.1 a (Finset.mem_filter.mp ha).1).1
      have hDb_ge_bmin : (2 : ℝ) ^ A.b_min n ≤ D_b :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Ico.mp hk_b).1
      have hDb16 : (16 : ℝ) ≤ D_b := by
        have h1 : (2 : ℝ) ^ (n + 40) ≤ D_b := (A.hb_grow n).trans hDb_ge_bmin
        have h2 : (16 : ℝ) ≤ (2 : ℝ) ^ (n + 40) := by
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (2 : ℝ) ^ (n + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hSel_sub : ∀ x ∈ Sel_b, 0 < valleySmallerRise (SL.H x) x.2.2 ∧ valleySmallerRise (SL.H x) x.2.2 < ⊤ := by
        intro x hx; rcases mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
        have hxs := (hd.1 a (Finset.mem_filter.mp ha).1).2.2.2.2.2 x hxa |>.1
        exact ⟨lt_of_le_of_lt bot_le hxs.1.2.1, hxs.1.2.2.1⟩
      have htag_mem : ∀ x ∈ Sel_b, r15TagOf SL β x ∈ Θ := fun x hx => by
        rcases mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
        have hfa := Finset.mem_filter.mp ha
        have hxp := (hd.1 a hfa.1).2.2.2.2.2 x hxa
        exact htag.1 x hxp.1 (by rw [hxp.2.1, hfa.2])
      have hsh_eq : ∀ θ ∈ Θ, ∀ x ∈ Sel_b ∩ r15TagOf SL β ⁻¹' {θ},
          (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet ((liftShiftZ (valleyQDate (SL.H x) x.2.2) x).1 0) = θ.sh_Q := fun θ _ x hx => by
        have hsh := congrArg R15Tag.sh_Q hx.2; simpa [r15TagOf, liftShiftZ] using hsh
      have hr14 := r14_lowerPeak_entropy_bound (SD_all (S.sub' (A.sub₀ n))) SL hDb16 Θ le_rfl
        hSel_m hSel_sub (r15TagOf SL β) (fun θ _ => (measurable_r15TagOf SL β) (measurableSet_singleton θ))
        htag_mem R15Tag.sh_Q R15Tag.s_Q hsh_eq (fun θ => n_lo (k_b, θ)) (fun θ => n_hi (k_b, θ))
        (fun θ => by
          dsimp only [n_lo, n_hi]
          have h1 := Nat.ceil_mono (div_le_div_of_nonneg_right
            (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k_b by positivity]) (Real.log_pos (by norm_num)).le :
            (θ.bHat ((2 : ℝ) ^ k_b) + (99 / 100 : ℝ) * ((1 / 32 : ℝ) * (2 : ℝ) ^ k_b)) / Real.log 2 ≤
              (θ.bHat ((2 : ℝ) ^ k_b) + (99 / 100 : ℝ) * (2 * (2 : ℝ) ^ k_b)) / Real.log 2)
          omega)
      have hslice_eq : ∀ a ∈ F_kb, Sel_b ∩ r15TagOf SL β ⁻¹' {a.2} = r15SliceBTheta A n a := fun a ha => by
        ext x; simp only [Sel_b, mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨⟨a', ha', hxa'⟩, hθx⟩
          have hfa := Finset.mem_filter.mp ha; have hfa' := Finset.mem_filter.mp ha'
          have hθ' := (hd.1 a' hfa'.1).2.2.2.2.2 x hxa' |>.2.2.2.1
          have heq : a' = a := Prod.ext (hfa'.2.trans hfa.2.symm) (hθ'.symm.trans hθx)
          rwa [← heq]
        · intro hxa; exact ⟨⟨a, ha, hxa⟩, (hd.1 a (Finset.mem_filter.mp ha).1).2.2.2.2.2 x hxa |>.2.2.2.1⟩
      have hsum_le_r14 : ∑ a ∈ F_kb, (SL.ν (r15SliceBTheta A n a)).toReal *
            (((n_hi a - n_lo a : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) a.2.s_Q
                (n_lo a) (n_hi a - n_lo a) (r15SliceBTheta A n a))) ≤
          ∑ θ ∈ Θ, (if 0 < (SL.ν (Sel_b ∩ r15TagOf SL β ⁻¹' {θ})).toReal then
              (SL.ν (Sel_b ∩ r15TagOf SL β ⁻¹' {θ})).toReal *
                (((n_hi (k_b, θ) - n_lo (k_b, θ) : ℕ) : ℝ) * Real.log 2 -
                  condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) θ.s_Q
                    (n_lo (k_b, θ)) (n_hi (k_b, θ) - n_lo (k_b, θ)) (Sel_b ∩ r15TagOf SL β ⁻¹' {θ})))
            else 0) := by
        have hmaps : ∀ a ∈ F_kb, a.2 ∈ Θ := fun a ha => by
          have hfa := Finset.mem_filter.mp ha
          have hne : (r15SliceBTheta A n a).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            have h0 := (hd.1 a hfa.1).2.1; rw [hemp, measure_empty] at h0; exact lt_irrefl 0 h0
          rcases hne with ⟨x, hx⟩
          have hxp := (hd.1 a hfa.1).2.2.2.2.2 x hx
          rw [← hxp.2.2.2.1]; exact htag.1 x hxp.1 (by rw [hxp.2.1, hfa.2])
        have hinj : Set.InjOn Prod.snd (F_kb : Set (ℕ × R15Tag)) := fun a₁ h₁ a₂ h₂ heq =>
          Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
        calc ∑ a ∈ F_kb, _
            = ∑ a ∈ F_kb, (if 0 < (SL.ν (Sel_b ∩ r15TagOf SL β ⁻¹' {a.2})).toReal then
                (SL.ν (Sel_b ∩ r15TagOf SL β ⁻¹' {a.2})).toReal *
                  (((n_hi (k_b, a.2) - n_lo (k_b, a.2) : ℕ) : ℝ) * Real.log 2 -
                    condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) a.2.s_Q
                      (n_lo (k_b, a.2)) (n_hi (k_b, a.2) - n_lo (k_b, a.2)) (Sel_b ∩ r15TagOf SL β ⁻¹' {a.2})))
              else 0) := Finset.sum_congr rfl fun a ha => by
                have hfa := Finset.mem_filter.mp ha
                have hpos := ENNReal.toReal_pos (hd.1 a hfa.1).2.1.ne' (hd.1 a hfa.1).2.2.1.ne
                have ha_eq : (k_b, a.2) = a := Prod.ext hfa.2.symm rfl
                rw [hslice_eq a ha, ite_eq_left hpos, ha_eq]
          _ = ∑ θ ∈ F_kb.image Prod.snd, _ := by rw [Finset.sum_image hinj]
          _ ≤ ∑ θ ∈ Θ, _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                fun θ _ _ => by
                  split_ifs with hp
                  · refine mul_nonneg hp.le (sub_nonneg.mpr ?_)
                    have hne0 : SL.ν (Sel_b ∩ r15TagOf SL β ⁻¹' {θ}) ≠ 0 := by
                      intro h0; rw [h0, ENNReal.toReal_zero] at hp; exact lt_irrefl 0 hp
                    have _hPsub : IsProbabilityMeasure (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) θ.s_Q
                        (n_lo (k_b, θ)) (n_hi (k_b, θ) - n_lo (k_b, θ)) (Sel_b ∩ r15TagOf SL β ⁻¹' {θ})) := by
                      have hm_sh : Measurable fun x : LiftState Torus => liftShiftZ (valleyQDate (SL.H x) x.2.2) x := by
                        intro U hU
                        have heq : (fun x : LiftState Torus => liftShiftZ (valleyQDate (SL.H x) x.2.2) x) ⁻¹' U =
                            ⋃ z : ℤ, (fun x => valleyQDate (SL.H x) x.2.2) ⁻¹' {z} ∩ liftShiftZ z ⁻¹' U := by
                          ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
                          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨z, hz, h⟩ => hz ▸ h⟩
                        rw [heq]; exact MeasurableSet.iUnion fun z =>
                          (measurable_valleyQDate SL (measurableSet_singleton z)).inter (hU.preimage (measurable_liftShiftZ z))
                      have hm_c : Measurable fun x : LiftState Torus =>
                          signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) θ.s_Q ((liftShiftZ (valleyQDate (SL.H x) x.2.2) x).1 0) :=
                        (measurable_signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) θ.s_Q).comp
                          (((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst).comp hm_sh)
                      have hm_ax : Measurable fun x : LiftState Torus =>
                          let p := signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) θ.s_Q ((liftShiftZ (valleyQDate (SL.H x) x.2.2) x).1 0)
                          ((dyadicFloor (n_lo (k_b, θ)) p.1, p.2), dyadicFloorSub (n_lo (k_b, θ)) (n_hi (k_b, θ) - n_lo (k_b, θ)) p.1) :=
                        (((measurable_dyadicFloor _).comp (measurable_fst.comp hm_c)).prodMk (measurable_snd.comp hm_c)).prodMk
                          ((measurable_dyadicFloorSub _ _).comp (measurable_fst.comp hm_c))
                      exact ⟨by
                        unfold axisSubLaw
                        rw [Measure.map_apply hm_ax MeasurableSet.univ, preimage_univ,
                          Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
                        exact ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)⟩
                    have hle1 := (condFinEnt_le_finEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) θ.s_Q
                        (n_lo (k_b, θ)) (n_hi (k_b, θ) - n_lo (k_b, θ)) (Sel_b ∩ r15TagOf SL β ⁻¹' {θ}))).trans
                      (finEnt_le_log_card _)
                    simpa [Fintype.card_fin, Real.log_pow] using hle1
                  · exact le_rfl
      have hSel_vol : (SL.ν Sel_b).toReal ≤ (8 / 7 : ℝ) * D_b⁻¹ * Z_kb := by
        have hdisj_b : (SL.ν Sel_b).toReal = ∑ a ∈ F_kb, (SL.ν (r15SliceBTheta A n a)).toReal := by
          rw [measure_biUnion_finset
            (fun a₁ h₁ a₂ h₂ hne => hd.2.1 a₁ (Finset.mem_filter.mp h₁).1 a₂ (Finset.mem_filter.mp h₂).1 hne)
            (fun a ha => (hd.1 a (Finset.mem_filter.mp ha).1).1),
            ENNReal.toReal_sum fun a _ => measure_ne_top _ _]
        rw [hdisj_b]
        have hterm : ∀ a ∈ F_kb, (SL.ν (r15SliceBTheta A n a)).toReal ≤
            (8 / 7 : ℝ) * D_b⁻¹ * ((SL.ν (r15SliceBTheta A n a)).toReal * (volume (r15TagTrimIoo D_b a.2)).toReal) := by
          intro a ha
          have hfa := Finset.mem_filter.mp ha
          have hvb := r15TagTrimIoo_vol_bounds A n hfa.1
          rw [hfa.2] at hvb
          have hDb_pos : 0 < D_b := by positivity
          have h1 : 1 ≤ (8 / 7 : ℝ) * D_b⁻¹ * (volume (r15TagTrimIoo D_b a.2)).toReal := by
            have := mul_le_mul_of_nonneg_left hvb.1 (by positivity : (0 : ℝ) ≤ (8 / 7 : ℝ) * D_b⁻¹)
            have hsimp : (8 / 7 : ℝ) * D_b⁻¹ * ((7 / 8 : ℝ) * D_b) = 1 := by field_simp [hDb_pos.ne']
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := SL.ν (r15SliceBTheta A n a)))
          linarith [show (SL.ν (r15SliceBTheta A n a)).toReal * ((8 / 7 : ℝ) * D_b⁻¹ * (volume (r15TagTrimIoo D_b a.2)).toReal) =
            (8 / 7 : ℝ) * D_b⁻¹ * ((SL.ν (r15SliceBTheta A n a)).toReal * (volume (r15TagTrimIoo D_b a.2)).toReal) by ring]
        exact (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum])
      have hΘ1 : 1 ≤ Θ.card := htag.2.1
      have hlog_nn : 0 ≤ Real.log (Θ.card : ℝ) + Real.log D_b :=
        add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hΘ1)) (Real.log_nonneg (by linarith only [hDb16]))
      have hrate_mono : (1 + (k_b : ℝ)) / D_b ≤ (2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n := by
        have hkb_ge : A.b_min n ≤ k_b := (Finset.mem_Ico.mp hk_b).1
        have hmono_k : ∀ m : ℕ, 1 ≤ m → (1 + ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (m + 1) ≤ (1 + (m : ℝ)) / (2 : ℝ) ^ m := fun m hm => by
          have h2p : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          rw [pow_succ, div_le_div_iff₀ (by positivity) h2p]; push_cast
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        have hle_bmin : (1 + (k_b : ℝ)) / D_b ≤ (1 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n := by
          dsimp only [D_b]
          have hb_pos : 1 ≤ A.b_min n := by
            by_contra h0; push Not at h0
            have h1 := A.hb_grow n; have h2 : (2 : ℝ) ^ (n + 40) ≥ 2 := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ (n + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
            have h3 : A.b_min n = 0 := by omega
            rw [h3, pow_zero] at h1; linarith
          clear * - hkb_ge hb_pos hmono_k
          induction k_b, hkb_ge using Nat.le_induction with
          | base => exact le_rfl
          | succ m hm ih => exact (hmono_k m (hb_pos.trans hm)).trans ih
        exact hle_bmin.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hrt_mono : 1 / Real.sqrt D_b ≤ 1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hDb_ge_bmin)
      have hlog_div : (Real.log (Θ.card : ℝ) + Real.log D_b) / D_b ≤
          C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
            6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β) := by
        have h1 : (Real.log (Θ.card : ℝ) + Real.log D_b) / D_b ≤ (1 + Real.log (Θ.card : ℝ) + Real.log D_b) / D_b :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hC_nn : 0 ≤ C_tag := by
          dsimp only [C_tag]; have := A.hCT2; have : 0 ≤ Real.log (2 + A.C_T0) := Real.log_nonneg (by linarith); positivity
        calc (Real.log (Θ.card : ℝ) + Real.log D_b) / D_b
            ≤ (1 + Real.log (Θ.card : ℝ) + Real.log D_b) / D_b := h1
          _ ≤ C_tag * ((1 + (k_b : ℝ)) / D_b) + 6 * (1 / Real.sqrt D_b + β) := htag.2.2
          _ ≤ C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
                6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β) := by gcongr
      have he_bd : 16 / (Real.exp 1 * D_b) ≤ 16 * ((1 + (k_b : ℝ)) / D_b) := by
        have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have hDb_pos : 0 < D_b := by positivity
        calc 16 / (Real.exp 1 * D_b) ≤ 16 / (1 * D_b) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          _ = 16 * (1 / D_b) := by ring
          _ ≤ 16 * ((1 + (k_b : ℝ)) / D_b) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k_b]
      have hZkb_nn : 0 ≤ Z_kb := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      calc ∑ a ∈ F_kb, _
          ≤ (SL.ν Sel_b).toReal * (Real.log (Θ.card : ℝ) + Real.log D_b) + 16 / (Real.exp 1 * D_b) :=
            hsum_le_r14.trans hr14
        _ ≤ ((8 / 7 : ℝ) * D_b⁻¹ * Z_kb) * (Real.log (Θ.card : ℝ) + Real.log D_b) + 16 * ((1 + (k_b : ℝ)) / D_b) :=
            add_le_add (mul_le_mul_of_nonneg_right hSel_vol hlog_nn) he_bd
        _ = Z_kb * ((8 / 7 : ℝ) * ((Real.log (Θ.card : ℝ) + Real.log D_b) / D_b)) + 16 * ((1 + (k_b : ℝ)) / D_b) := by
            ring
        _ ≤ Z_kb * (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
              6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β))) + 16 * ((1 + (k_b : ℝ)) / D_b) := by
            gcongr
    have hZ_split : (A.Zact n).toReal = ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
        ∑ a ∈ F_bθ.filter (fun a => a.1 = k_b),
          (SL.ν (r15SliceBTheta A n a)).toReal * (volume (r15TagTrimIoo ((2 : ℝ) ^ k_b) a.2)).toReal := by
      rw [hd.2.2.2, ENNReal.toReal_sum fun a ha => ENNReal.mul_ne_top (hd.1 a ha).2.2.1.ne
        (r15TagTrimIoo_vol_bounds A n ha).2.2.2.1.ne]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.Ico (A.b_min n) (A.B_max n))
        (fun a ha => (hd.1 a ha).2.2.2.1)]
      refine Finset.sum_congr rfl fun k_b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [ENNReal.toReal_mul, (Finset.mem_filter.mp ha).2]
    calc (A.Zact n).toReal⁻¹ * ∑ a ∈ F_bθ, _
        ≤ (A.Zact n).toReal⁻¹ * ∑ a ∈ F_bθ, (r_dig : ℝ) * ((SL.ν (r15SliceBTheta A n a)).toReal *
            (((n_hi a - n_lo a : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) a.2.s_Q
                (n_lo a) (n_hi a - n_lo a) (r15SliceBTheta A n a)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hwin_a) (inv_nonneg.mpr hZ_toR_pos.le)
      _ = (r_dig : ℝ) * ((A.Zact n).toReal⁻¹ * ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
            ∑ a ∈ F_bθ.filter (fun a => a.1 = k_b), (SL.ν (r15SliceBTheta A n a)).toReal *
              (((n_hi a - n_lo a : ℕ) : ℝ) * Real.log 2 -
                condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) a.2.s_Q
                  (n_lo a) (n_hi a - n_lo a) (r15SliceBTheta A n a)))) := by
          rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
            (t := Finset.Ico (A.b_min n) (A.B_max n)) (fun a ha => (hd.1 a ha).2.2.2.1)]; ring
      _ ≤ (r_dig : ℝ) * ((A.Zact n).toReal⁻¹ * ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
            ((∑ a ∈ F_bθ.filter (fun a => a.1 = k_b),
                (SL.ν (r15SliceBTheta A n a)).toReal * (volume (r15TagTrimIoo ((2 : ℝ) ^ k_b) a.2)).toReal) *
              (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
                6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β))) + 16 * ((1 + (k_b : ℝ)) / (2 : ℝ) ^ k_b))) := by
          gcongr with k_b hk_b; exact hband_bd k_b hk_b
      _ = (r_dig : ℝ) * (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
              6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β)) +
            (A.Zact n).toReal⁻¹ * (16 * ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
              (1 + (k_b : ℝ)) / (2 : ℝ) ^ k_b)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hZ_split, ← Finset.mul_sum, mul_add,
            ← mul_assoc (A.Zact n).toReal⁻¹, inv_mul_cancel₀ hZ_toR_pos.ne', one_mul]
      _ ≤ E_Q n := by
          dsimp only [E_Q]
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg _)
          calc (A.Zact n).toReal⁻¹ * (16 * ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n), (1 + (k_b : ℝ)) / (2 : ℝ) ^ k_b)
              ≤ Z_min⁻¹ * (16 * (4 * (2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n)) :=
                mul_le_mul (inv_anti₀ hZmin_pos hZ_ge)
                  (mul_le_mul_of_nonneg_left (sum_Ico_linear_div_two_pow_le (A.b_min n) (A.B_max n)) (by norm_num))
                  (by positivity) (inv_nonneg.mpr hZmin_pos.le)
            _ = Z_min⁻¹ * (64 * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n)) := by ring
  have hEQ_nn : 0 ≤ E_Q n := by
    dsimp only [E_Q, C_tag]
    have hCT2 := A.hCT2; have : 0 ≤ Real.log (2 + A.C_T0) := Real.log_nonneg (by linarith)
    have := (A.hβ_pos (A.sub₀ n)).le; positivity
  have hstrip := sliceMixture_pair_strip_le_of_window_deficiency SL.ν F_bθ
    (r15SliceBTheta A n) (fun a => r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2)
    (fun a ha => (hd.1 a ha).1) (fun _ _ => measurableSet_r15TagTrimIoo _ _)
    hd.2.1 (fun a ha => (hd.1 a ha).2.1) (fun a ha => (hd.1 a ha).2.2.1)
    (fun a ha => (r15TagTrimIoo_vol_bounds A n ha).2.2.2.1) hZ_pos
    idxOf hidx_m (fun a ha x hx => Prod.ext ((hd.1 a ha).2.2.2.2.2 x hx).2.2.1 ((hd.1 a ha).2.2.2.2.2 x hx).2.2.2.1)
    w_of y_of (fun a => measurable_r15WCoordQ SL a.2) (fun a => measurable_r15YCoordQ SL a.2)
    n_of (fun a => measurable_r15DepthXQ a.1 a.2) n_lo n_hi r_dig (by norm_num : (0 : ℝ) < 99 / 100)
    (abs_of_pos (by norm_num : (0 : ℝ) < 99 / 100))
    (fun a => a.2.bHat ((2 : ℝ) ^ a.1)) hn_spec hη hδ_pos hEQ_nn hE_bd
  dsimp only at hstrip
  have hlaw_pair : Λ.map (fun ω : StageOmega n =>
      (r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1), ![(pairQ ω i, ω.1.2.1), (pairQ ω j, ω.1.2.1)])) =
      (A.trimLaw n).map (r15PhiXQ SL β) ⊗ₘ condCopyListKernel (A.trimLaw n) (r15PhiXQ SL β) 2 := by
    have hlaw_full := (hb_props.2.2.2.2.2.2.1 r c).2
    have hm_rc : Measurable fun ω : StageOmega n => (ω.1.2.2 r c, ω.1.2.1) :=
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    have hm_Q : ∀ u : Fin (n + 2), Measurable fun ω : StageOmega n => (ω.2.2.1 (r, c) u, ω.1.2.1) :=
      fun _ => by fun_prop
    have hm_full : Measurable fun ω : StageOmega n =>
        (r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1), Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.2.1 (r, c) u, ω.1.2.1))) :=
      ((measurable_r15PhiXQ SL β).comp hm_rc).prodMk (measurable_pi_iff.mpr fun k => by
        refine Fin.cases ?_ ?_ k
        · simpa only [Fin.cons_zero] using hm_rc
        · intro u
          simpa only [Fin.cons_succ] using hm_Q u)
    have hm_pr : Measurable fun p : ((ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin (n + 3) → LiftState Torus × ℝ) =>
        (p.1, ![p.2 i, p.2 j]) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun l => by
        fin_cases l; · exact (measurable_pi_apply i).comp measurable_snd
        · exact (measurable_pi_apply j).comp measurable_snd)
    have hcomp : (fun ω : StageOmega n =>
          (r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1), ![(pairQ ω i, ω.1.2.1), (pairQ ω j, ω.1.2.1)])) =
        (fun p : ((ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin (n + 3) → LiftState Torus × ℝ) => (p.1, ![p.2 i, p.2 j])) ∘
          (fun ω => (r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.2.1 (r, c) u, ω.1.2.1)))) := by
      funext ω; refine Prod.ext rfl (funext fun l => ?_)
      fin_cases l
      · simp only [Function.comp_apply]
        refine Fin.cases (by simp [pairQ]) (fun u => by simp [pairQ]) i
      · simp only [Function.comp_apply]
        refine Fin.cases (by simp [pairQ]) (fun u => by simp [pairQ]) j
    have _hPt := A.isProb_trimLaw hℓ_nn hℓ_lt n
    rw [hcomp, ← Measure.map_map hm_pr hm_full, hlaw_full]
    exact condCopyListKernel_map_pair (A.trimLaw n) (measurable_r15PhiXQ SL β) (n + 3) hij
  have hP_eq : A.trimLaw n = (∑ a ∈ F_bθ, SL.ν (r15SliceBTheta A n a) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2))⁻¹ •
      (SL.ν.prod volume).restrict (⋃ a ∈ F_bθ, r15SliceBTheta A n a ×ˢ r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2) := by
    unfold AsymptoticMainArraySeq.trimLaw; rw [← hd.2.2.1, ← hd.2.2.2]
  have hE2_m : MeasurableSet { p : ((ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) |
      |dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 0).1) -
        dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 1).1)| ≤ 4 * η } := by
    have hm_coord : ∀ l : Fin 2, Measurable fun p : ((ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) =>
        dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 l).1) := fun l => by
      intro s hs
      have heq : (fun p : ((ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) =>
            dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 l).1)) ⁻¹' s =
          ⋃ a : ℕ × R15Tag, ⋃ m : ℕ, ((fun p : ((ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) => p.1.1) ⁻¹' {a}) ∩
            ((fun p : ((ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) => n_of a p.1.2.1) ⁻¹' {m}) ∩
            ((fun p : ((ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) => dyadicFloorRescale m (y_of a (p.2 l).1)) ⁻¹' s) := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
        (((measurable_fst.comp measurable_fst) (measurableSet_singleton a)).inter
          (((measurable_r15DepthXQ a.1 a.2).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))) (measurableSet_singleton m))).inter
          (((measurable_dyadicFloorRescale m).comp ((measurable_r15YCoordQ SL a.2).comp
            (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)))) hs)
    exact measurableSet_le (continuous_abs.measurable.comp ((hm_coord 0).sub (hm_coord 1))) measurable_const
  have hm_pair_ω : Measurable fun ω : StageOmega n =>
      (r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1), ![(pairQ ω i, ω.1.2.1), (pairQ ω j, ω.1.2.1)]) := by
    have hm_rc : Measurable fun ω : StageOmega n => (ω.1.2.2 r c, ω.1.2.1) :=
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    have hm_Q : ∀ u : Fin (n + 2), Measurable fun ω : StageOmega n => (ω.2.2.1 (r, c) u, ω.1.2.1) :=
      fun _ => by fun_prop
    have hm_pQ : ∀ k : Fin (n + 3), Measurable fun ω : StageOmega n => (pairQ ω k, ω.1.2.1) := fun k => by
      refine Fin.cases ?_ ?_ k
      · simpa only [pairQ, Fin.cons_zero] using hm_rc
      · intro u
        simpa only [pairQ, Fin.cons_succ] using hm_Q u
    exact ((measurable_r15PhiXQ SL β).comp hm_rc).prodMk (measurable_pi_iff.mpr fun l => by
      fin_cases l; · simpa using hm_pQ i
      · simpa using hm_pQ j)
  have hmeas_eq : Λ { ω : StageOmega n |
      let x0 := ω.1.2.2 r c
      let b0 := r15BandOf SL x0
      let θ0 := r15TagOf SL β x0
      |dyadicFloorRescale (r15DepthXQ b0 θ0 ω.1.2.1) (r15YCoordQ SL θ0 (pairQ ω i)) -
        dyadicFloorRescale (r15DepthXQ b0 θ0 ω.1.2.1) (r15YCoordQ SL θ0 (pairQ ω j))| ≤ 4 * η } =
      ((A.trimLaw n).map (r15PhiXQ SL β) ⊗ₘ condCopyListKernel (A.trimLaw n) (r15PhiXQ SL β) 2)
        { p | |dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 0).1) -
          dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 1).1)| ≤ 4 * η } := by
    rw [← hlaw_pair, Measure.map_apply hm_pair_ω hE2_m]; rfl
  rw [hmeas_eq]
  have h1 := hstrip
  rw [hmin_eq, add_div] at h1
  have h2 := hN₀ n hn
  have h3 := h1.trans (show 8 * η + 2 * δ_s + (4 * (2 : ℝ) ^ (-(r_dig : ℤ)) / δ_s +
      2 * Real.sqrt (Real.log 2 / (99 / 100) * E_Q n) / δ_s) ≤ 12 * η by
    linarith only [hδ_le_η, hr_dig, h2])
  simp only [← hP_eq] at h3
  exact h3

end

end SmallParameterStandardMap.TwoPeak.R18
