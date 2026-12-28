module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2c2a1_SliceStrip

@[expose] public section

/-! # `R18` Step 9b3b2c2b. Entropy bound for both P probe families -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

/-- A P-probe resampling rule indexed by its dyadic depth. -/
def r15HigherPhi {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ)
    (depth : ℕ → ℕ → R15Tag → ℝ → ℕ) (q : LiftState Torus × ℝ) :
    (ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ :=
  let b := r15BandOf SL q.1
  let j := r15JOf SL q.1
  let θ := r15TagOf SL β q.1
  ((b, j, θ), q.2, r15WCoordP SL θ q.1, dyadicFloor (depth b j θ q.2) (r15YCoordP SL θ q.1))

/-- A single estimate for the increasing depth at offset X and the decreasing depths used
by the tiny probes. Their exponents are B + (u + c)t + u(b − t). -/
lemma higher_probe_pair_strip_le {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S)
    (depth : ℕ → ℕ → R15Tag → ℝ → ℕ)
    (hdepth_m : ∀ i j θ, Measurable (depth i j θ))
    {u c : ℝ} (hu : u ∈ Icc (0 : ℝ) 2) (huc : u + c ∈ Ioc (0 : ℝ) 1) (hc : c ≠ 0)
    (hdepth : ∀ i j θ t, depth i j θ t = Nat.ceil
      ((θ.BHatP ((2 : ℝ) ^ i) j + u * θ.bHat ((2 : ℝ) ^ i) + c * t) / Real.log 2))
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let _ := standardBorelSpace_liftStateTorus
      let _ := A.isProb_trimLaw hℓ_nn hℓ_lt n
      let SL := L.SL (S.sub' (A.sub₀ n))
      let β := A.β_seq (A.sub₀ n)
      let Φ := r15HigherPhi SL β depth
      (((A.trimLaw n).map Φ ⊗ₘ condCopyListKernel (A.trimLaw n) Φ 2)
        { p | |dyadicFloorRescale (depth p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1)
          (r15YCoordP SL p.1.1.2.2 (p.2 0).1) -
          dyadicFloorRescale (depth p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1)
          (r15YCoordP SL p.1.1.2.2 (p.2 1).1)| ≤ 4 * η }).toReal ≤ 12 * η := by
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
  let C_tot : ℝ := max 2 (5 + 24 * L.C₂)
  have htot : 0 ≤ C_tot := le_trans (by norm_num) (le_max_left _ _)
  let E_P : ℕ → ℝ := fun n =>
    (r_dig : ℝ) * (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
        6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + A.β_seq (A.sub₀ n))) +
      Z_min⁻¹ * ((640000 * C_tot) * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n)))
  have hEP_lim : Tendsto E_P atTop (𝓝 0) := by
    have h1 := tendsto_linear_div_two_pow_zero A.hb_grow
    have hβ0 : Tendsto (fun n => A.β_seq (A.sub₀ n)) atTop (𝓝 0) :=
      A.hβ_lim.comp A.hsub₀_mono.tendsto_atTop
    have hrt0 : Tendsto (fun n => 1 / Real.sqrt ((2 : ℝ) ^ A.b_min n)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n => Real.sqrt ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n)) (fun _ => by positivity) (fun n => ?_) (by simpa using h1.sqrt)
      rw [one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (A.b_min n)]) (by positivity))
    have hcomb : Tendsto E_P atTop (𝓝 ((r_dig : ℝ) * (8 / 7 * (C_tag * 0 + 6 * (0 + 0)) + Z_min⁻¹ * ((640000 * C_tot) * 0)))) :=
      (((h1.const_mul C_tag).add ((hrt0.add hβ0).const_mul 6)).const_mul (8 / 7)).add
        ((h1.const_mul (640000 * C_tot)).const_mul Z_min⁻¹) |>.const_mul (r_dig : ℝ)
    simpa using hcomb
  have hsqrt_lim : Tendsto (fun n => 2 * Real.sqrt ((Real.log 2 / |c|) * E_P n) / δ_s) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => 2 * Real.sqrt ((Real.log 2 / |c|) * E_P n) / δ_s) atTop
        (𝓝 (2 * Real.sqrt ((Real.log 2 / |c|) * 0) / δ_s)) :=
      (((hEP_lim.const_mul _).sqrt).const_mul 2).div_const δ_s
    simpa using h0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hsqrt_lim).2 η hη)
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 40)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 40)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop ((r_dig : ℝ) * Real.log 2))
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  intro _hstd _hPt SL β Φ
  have _hSL := SL.isProb
  have hd := r15_domAct_bjθ_decomp A n
  have hd' := r15_domAct_bθ_decomp A n
  let F_bθ := r15ActBJTheta A n
  have hZ_ge : Z_min ≤ (A.Zact n).toReal := A.hZ_ge n
  have hZ_toR_pos : 0 < (A.Zact n).toReal := lt_of_lt_of_le hZmin_pos hZ_ge
  have hZ_pos : 0 < ∑ a ∈ F_bθ, SL.ν (r15SliceBJTheta A n a) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2) := by
    rw [← hd.2.2.2]
    by_contra h0; push Not at h0
    have hz : A.Zact n = 0 := le_antisymm h0 bot_le
    rw [hz, ENNReal.toReal_zero] at hZ_toR_pos; exact lt_irrefl 0 hZ_toR_pos
  let idxOf : LiftState Torus → ℕ × ℕ × R15Tag := fun x => (r15BandOf SL x, r15JOf SL x, r15TagOf SL β x)
  have hidx_m : Measurable idxOf := (measurable_r15BandOf SL).prodMk
    ((measurable_r15JOf SL).prodMk (measurable_r15TagOf SL β))
  let w_of : ℕ × ℕ × R15Tag → LiftState Torus → ℝ := fun a => r15WCoordP SL a.2.2
  let y_of : ℕ × ℕ × R15Tag → LiftState Torus → ℝ := fun a => r15YCoordP SL a.2.2
  let n_of : ℕ × ℕ × R15Tag → ℝ → ℕ := fun a => depth a.1 a.2.1 a.2.2
  let n_lo : ℕ × ℕ × R15Tag → ℕ := fun a =>
    Nat.ceil (a.2.2.BHatP ((2 : ℝ) ^ a.1) a.2.1 / Real.log 2)
  let n_hi : ℕ × ℕ × R15Tag → ℕ := fun a =>
    Nat.ceil ((a.2.2.BHatP ((2 : ℝ) ^ a.1) a.2.1 + 6 * (2 : ℝ) ^ a.1) / Real.log 2) + r_dig
  let base : ℕ × ℕ × R15Tag → ℝ := fun a =>
    a.2.2.BHatP ((2 : ℝ) ^ a.1) a.2.1 + u * a.2.2.bHat ((2 : ℝ) ^ a.1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_inc : ∀ a, n_lo a + r_dig ≤ n_hi a := fun a => Nat.add_le_add_right
    (Nat.ceil_mono (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hlog2.le)) _
  have hn_spec : ∀ a ∈ F_bθ, ∀ t ∈ r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2,
      0 < base a + c * t ∧
      n_of a t = Nat.ceil ((base a + c * t) / Real.log 2) ∧
      n_lo a ≤ n_of a t ∧ n_of a t ≤ n_hi a - r_dig := fun a ha t ht' => by
    have hvb := r15TagTrimIoo_vol_bounds A n (hd.1 a ha).2.2.2.1
    have ht_sub := hvb.2.2.2.2.1 ht'
    have hb := r15ActBJTheta_BHatP_bounds A n ha
    let D : ℝ := 2 ^ a.1
    have hD : 0 < D := by positivity
    have htpos : 0 < t := (mul_pos (by norm_num : (0 : ℝ) < 1 / 32) hD).trans ht'.1
    have hepos : 0 < a.2.2.bHat D - t := by linarith only [ht'.2, hD]
    have hmulpos : 0 < u * a.2.2.bHat D + c * t := by
      linarith only [mul_pos huc.1 htpos, mul_nonneg hu.1 hepos.le]
    have hmulbd : u * a.2.2.bHat D + c * t ≤ 6 * D := by
      linarith only [mul_le_mul_of_nonneg_right huc.2 htpos.le, mul_le_mul_of_nonneg_right hu.2 hepos.le,
        htpos, hvb.2.2.2.2.2.2, hD]
    have hB : 0 ≤ a.2.2.BHatP D a.2.1 := (show 0 ≤ (a.2.1 : ℝ) * (D / 8) by positivity).trans hb.1
    have he : n_of a t = Nat.ceil ((base a + c * t) / Real.log 2) := hdepth _ _ _ _
    refine ⟨by unfold base; linarith only [hmulpos, hB], he, ?_, ?_⟩
    · rw [he]
      exact Nat.ceil_mono (div_le_div_of_nonneg_right (by unfold base; linarith only [hmulpos]) hlog2.le)
    · rw [he]; unfold n_hi; rw [Nat.add_sub_cancel]
      exact Nat.ceil_mono (div_le_div_of_nonneg_right (by unfold base; linarith only [hmulbd]) hlog2.le)
  have hE_bd : ((∑ a ∈ F_bθ, SL.ν (r15SliceBJTheta A n a) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2)).toReal)⁻¹ *
      ∑ a ∈ F_bθ, (SL.ν (r15SliceBJTheta A n a)).toReal *
        (∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r_dig),
          ((r_dig : ℝ) * Real.log 2 - condFinEnt
            (((SL.ν (r15SliceBJTheta A n a))⁻¹ • SL.ν.restrict (r15SliceBJTheta A n a)).map
              (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r_dig (y_of a x)))))) ≤ E_P n := by
    rw [← hd.2.2.2]
    have hwin_a : ∀ a ∈ F_bθ,
        (SL.ν (r15SliceBJTheta A n a)).toReal *
          (∑ m ∈ Finset.Icc (n_lo a) (n_hi a - r_dig),
            ((r_dig : ℝ) * Real.log 2 - condFinEnt
              (((SL.ν (r15SliceBJTheta A n a))⁻¹ • SL.ν.restrict (r15SliceBJTheta A n a)).map
                (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r_dig (y_of a x)))))) ≤
          (r_dig : ℝ) * ((SL.ν (r15SliceBJTheta A n a)).toReal *
            (((n_hi a - n_lo a : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) a.2.2.s_P
                (n_lo a) (n_hi a - n_lo a) (r15SliceBJTheta A n a)))) := fun a ha => by
      set Sa := r15SliceBJTheta A n a
      have ha_p := hd.1 a ha
      have hpos_a : 0 < (SL.ν Sa).toReal := ENNReal.toReal_pos ha_p.2.1.ne' ha_p.2.2.1.ne
      have hswap : ∀ m : ℕ, condFinEnt (((SL.ν Sa)⁻¹ • SL.ν.restrict Sa).map
            (fun x => ((w_of a x, dyadicFloor m (y_of a x)), dyadicFloorSub m r_dig (y_of a x)))) =
          condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) a.2.2.s_P m r_dig Sa) := fun m =>
        condFinEnt_swap_eq_axisSubLaw SL (measurable_valleyPDate SL) a.2.2.s_P m r_dig ha_p.2.1 ha_p.2.2.1
      simp_rw [hswap, Finset.mul_sum]
      have hmap_le : Measure.map (fun x : LiftState Torus =>
            signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.2.s_P
              ((liftShiftZ (valleyPDate (SL.H x) x.2.2) x).1 0)) (SL.ν.restrict Sa) ≤
          sheetRectMeas (SD_all (S.sub' (A.sub₀ n))) a.2.2.s_P := by
        let shiftP : LiftState Torus → LiftState Torus := fun x => liftShiftZ (valleyPDate (SL.H x) x.2.2) x
        have hm_shP : Measurable shiftP := by
          intro U hU
          have heq : shiftP ⁻¹' U = ⋃ z : ℤ, (fun x => valleyPDate (SL.H x) x.2.2) ⁻¹' {z} ∩ liftShiftZ z ⁻¹' U := by
            ext x; simp only [shiftP, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
            exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨z, hz, h⟩ => hz ▸ h⟩
          rw [heq]; exact MeasurableSet.iUnion fun z =>
            (measurable_valleyPDate SL (measurableSet_singleton z)).inter (hU.preimage (measurable_liftShiftZ z))
        have hm_c0 : Measurable fun x : LiftState Torus =>
            signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.2.s_P (x.1 0) :=
          (measurable_signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.2.s_P).comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst)
        have hcomp : (fun x : LiftState Torus =>
            signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.2.s_P ((shiftP x).1 0)) =
            (fun x => signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.2.s_P (x.1 0)) ∘ shiftP := rfl
        have hsh_m : MeasurableSet { x : LiftState Torus | (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet (x.1 0) = a.2.2.sh_P } :=
          ((F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).measurable_sheet.comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst))
            (measurableSet_singleton _)
        have hsh_sub : SL.ν.restrict Sa = (SL.ν.restrict Sa).restrict (shiftP ⁻¹' { x | (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet (x.1 0) = a.2.2.sh_P }) := by
          rw [Measure.restrict_restrict (hsh_m.preimage hm_shP)]
          congr 1; ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
          symm; rw [and_iff_right_iff_imp]
          intro hx; have hθ := (ha_p.2.2.2.2.2 x hx).2.2.2.2
          have hsh := congrArg R15Tag.sh_P hθ; simpa [r15TagOf, shiftP, liftShiftZ] using hsh
        have hsel := r15_band_sel_isR14 A n a.1 a.2.1 ha_p.1 fun x hx => by
          have hs := ha_p.2.2.2.2.2 x hx
          exact ⟨hs.1, hs.2.1, hs.2.2.2.1⟩
        have hmapP : Measure.map shiftP (SL.ν.restrict Sa) ≤ SL.ν :=
          (map_shiftP_band_j_le SL (by linarith [A.hD1 n]) (by positivity) hsel).trans
            (Measure.restrict_le_self)
        calc Measure.map (fun x => signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.2.s_P ((shiftP x).1 0)) (SL.ν.restrict Sa)
            = Measure.map (fun x => signedAxisCoord F (ks (L.sub (S.sub' (A.sub₀ n)))) a.2.2.s_P (x.1 0))
                ((Measure.map shiftP (SL.ν.restrict Sa)).restrict { x | (F.sec (ks (L.sub (S.sub' (A.sub₀ n))))).sheet (x.1 0) = a.2.2.sh_P }) := by
              rw [hcomp, ← Measure.map_map hm_c0 hm_shP]
              rw [Measure.restrict_map hm_shP hsh_m, ← hsh_sub]
          _ ≤ sheetRectMeas (SD_all (S.sub' (A.sub₀ n))) a.2.2.s_P :=
              map_signedAxisCoord_le_sheetRectMeas (SD_all (S.sub' (A.sub₀ n))) SL hmapP a.2.2.sh_P a.2.2.s_P
      exact sum_axisSubLaw_deficiency_window_le (SD_all (S.sub' (A.sub₀ n))) SL
        (measurable_valleyPDate SL) a.2.2.s_P ha_p.1 hpos_a hmap_le (hn_inc a)
    have hband : ∀ k ∈ Finset.Ico (A.b_min n) (A.B_max n),
        ∀ a ∈ F_bθ.filter (fun a => a.1 = k),
        let D : ℝ := (2 : ℝ) ^ k
        Nat.floor ((a.2.1 : ℝ) * (D / 8) / Real.log 2) ≤ n_lo a ∧
        n_lo a ≤ n_hi a ∧
        n_hi a ≤ Nat.ceil ((((a.2.1 : ℝ) + 1) * (D / 8) + 200 * D) / Real.log 2) := by
      intro k hk a ha D
      have haf := Finset.mem_filter.mp ha
      have hb := r15ActBJTheta_BHatP_bounds A n haf.1
      have hD : (r_dig : ℝ) * Real.log 2 ≤ D :=
        ((hN₁ n (le_trans (le_max_right _ _) hn)).trans (A.hb_grow n)).trans
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hk).1)
      have hdpos : 0 < D := by positivity
      have hD' : (2 : ℝ) ^ a.1 = D := by unfold D; rw [haf.2]
      dsimp only at hb
      rw [hD'] at hb
      refine ⟨?_, (Nat.le_add_right _ _).trans (hn_inc a), ?_⟩
      · unfold n_lo; rw [hD']
        exact (Nat.floor_le_ceil _).trans
          (Nat.ceil_mono (div_le_div_of_nonneg_right hb.1 hlog2.le))
      · unfold n_hi; rw [hD']
        have hb0 : 0 ≤ a.2.2.BHatP D a.2.1 :=
          le_trans (by positivity) hb.1
        have hsum : Nat.ceil ((a.2.2.BHatP D a.2.1 + 6 * D) / Real.log 2) + r_dig =
            Nat.ceil ((a.2.2.BHatP D a.2.1 + 6 * D) / Real.log 2 + r_dig) :=
          (Nat.ceil_add_natCast (by positivity) r_dig).symm
        rw [hsum]; refine Nat.ceil_mono ?_
        rw [div_add' _ _ _ hlog2.ne']
        exact div_le_div_of_nonneg_right (by linarith only [hb.2, hD, hdpos]) hlog2.le
    have hZ_split : (A.Zact n).toReal = ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
        ∑ a ∈ F_bθ.filter (fun a => a.1 = k_b),
          (SL.ν (r15SliceBJTheta A n a)).toReal * (volume (r15TagTrimIoo ((2 : ℝ) ^ k_b) a.2.2)).toReal := by
      rw [hd.2.2.2, ENNReal.toReal_sum fun a ha => ENNReal.mul_ne_top (hd.1 a ha).2.2.1.ne
        (r15TagTrimIoo_vol_bounds A n (hd.1 a ha).2.2.2.1).2.2.2.1.ne]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.Ico (A.b_min n) (A.B_max n))
        (fun a ha => (hd'.1 _ (hd.1 a ha).2.2.2.1).2.2.2.1)]
      refine Finset.sum_congr rfl fun k_b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [ENNReal.toReal_mul, (Finset.mem_filter.mp ha).2]
    calc (A.Zact n).toReal⁻¹ * ∑ a ∈ F_bθ, _
        ≤ (A.Zact n).toReal⁻¹ * ∑ a ∈ F_bθ, (r_dig : ℝ) * ((SL.ν (r15SliceBJTheta A n a)).toReal *
            (((n_hi a - n_lo a : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) a.2.2.s_P
                (n_lo a) (n_hi a - n_lo a) (r15SliceBJTheta A n a)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hwin_a) (inv_nonneg.mpr hZ_toR_pos.le)
      _ = (r_dig : ℝ) * ((A.Zact n).toReal⁻¹ * ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
            ∑ a ∈ F_bθ.filter (fun a => a.1 = k_b), (SL.ν (r15SliceBJTheta A n a)).toReal *
              (((n_hi a - n_lo a : ℕ) : ℝ) * Real.log 2 -
                condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) a.2.2.s_P
                  (n_lo a) (n_hi a - n_lo a) (r15SliceBJTheta A n a)))) := by
          rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
            (t := Finset.Ico (A.b_min n) (A.B_max n)) (fun a ha => (hd'.1 _ (hd.1 a ha).2.2.2.1).2.2.2.1)]; ring
      _ ≤ (r_dig : ℝ) * ((A.Zact n).toReal⁻¹ * ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
            ((∑ a ∈ F_bθ.filter (fun a => a.1 = k_b),
                (SL.ν (r15SliceBJTheta A n a)).toReal * (volume (r15TagTrimIoo ((2 : ℝ) ^ k_b) a.2.2)).toReal) *
              (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
                6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β))) + (160000 * C_tot) * ((1 + (k_b : ℝ)) / (2 : ℝ) ^ k_b))) := by
          gcongr with k_b hk_b
          exact r15_higherPeak_band_def_bound A n hk_b _ (Finset.Subset.refl _) n_lo n_hi (hband k_b hk_b)
      _ = (r_dig : ℝ) * (8 / 7 * (C_tag * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n) +
              6 * (1 / Real.sqrt ((2 : ℝ) ^ A.b_min n) + β)) +
            (A.Zact n).toReal⁻¹ * ((160000 * C_tot) * ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n),
              (1 + (k_b : ℝ)) / (2 : ℝ) ^ k_b)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hZ_split, ← Finset.mul_sum, mul_add,
            ← mul_assoc (A.Zact n).toReal⁻¹, inv_mul_cancel₀ hZ_toR_pos.ne', one_mul]
      _ ≤ E_P n := by
          dsimp only [E_P]
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg _)
          calc (A.Zact n).toReal⁻¹ * ((160000 * C_tot) * ∑ k_b ∈ Finset.Ico (A.b_min n) (A.B_max n), (1 + (k_b : ℝ)) / (2 : ℝ) ^ k_b)
              ≤ Z_min⁻¹ * ((160000 * C_tot) * (4 * (2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n)) :=
                mul_le_mul (inv_anti₀ hZmin_pos hZ_ge)
                  (mul_le_mul_of_nonneg_left (sum_Ico_linear_div_two_pow_le (A.b_min n) (A.B_max n)) (by positivity))
                  (by positivity) (inv_nonneg.mpr hZmin_pos.le)
            _ = Z_min⁻¹ * ((640000 * C_tot) * ((2 + (A.b_min n : ℝ)) / (2 : ℝ) ^ A.b_min n)) := by ring
  have hEP_nn : 0 ≤ E_P n := by
    dsimp only [E_P, C_tag]
    have hCT2 := A.hCT2; have : 0 ≤ Real.log (2 + A.C_T0) := Real.log_nonneg (by linarith)
    have := (A.hβ_pos (A.sub₀ n)).le; positivity
  have hstrip := sliceMixture_pair_strip_le_of_window_deficiency SL.ν F_bθ
    (r15SliceBJTheta A n) (fun a => r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2)
    (fun a ha => (hd.1 a ha).1) (fun _ _ => measurableSet_r15TagTrimIoo _ _)
    hd.2.1 (fun a ha => (hd.1 a ha).2.1) (fun a ha => (hd.1 a ha).2.2.1)
    (fun a ha => (r15TagTrimIoo_vol_bounds A n (hd.1 a ha).2.2.2.1).2.2.2.1) hZ_pos
    idxOf hidx_m (fun a ha x hx =>
      let hp := (hd.1 a ha).2.2.2.2.2 x hx
      Prod.ext hp.2.2.1 (Prod.ext hp.2.2.2.1 hp.2.2.2.2))
    w_of y_of (fun a => measurable_r15WCoordP SL a.2.2) (fun a => measurable_r15YCoordP SL a.2.2)
    n_of (fun a => hdepth_m _ _ _) n_lo n_hi r_dig (abs_pos.mpr hc) rfl
    base hn_spec hη hδ_pos hEP_nn hE_bd
  dsimp only at hstrip
  have hP_eq : A.trimLaw n = (∑ a ∈ F_bθ, SL.ν (r15SliceBJTheta A n a) *
        volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2))⁻¹ •
      (SL.ν.prod volume).restrict (⋃ a ∈ F_bθ, r15SliceBJTheta A n a ×ˢ
        r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2) := by
    have ht0 := hd.2.2.1
    rw [hd.2.2.2] at ht0
    exact ht0
  have h1 := hstrip
  rw [hmin_eq, add_div] at h1
  have h2 := hN₀ n (le_trans (le_max_left _ _) hn)
  have h3 := h1.trans (show 8 * η + 2 * δ_s + (4 * (2 : ℝ) ^ (-(r_dig : ℤ)) / δ_s +
      2 * Real.sqrt (Real.log 2 / (|c|) * E_P n) / δ_s) ≤ 12 * η by
    linarith only [hδ_le_η, hr_dig, h2])
  simp only [← hP_eq] at h3
  exact h3


private lemma measurableSet_higherStrip {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (depth : ℕ → ℕ → R15Tag → ℝ → ℕ) (hdepth : ∀ b j θ, Measurable (depth b j θ)) (η : ℝ) :
    let n_of : ℕ × ℕ × R15Tag → ℝ → ℕ := fun a => depth a.1 a.2.1 a.2.2
    let y_of : ℕ × ℕ × R15Tag → LiftState Torus → ℝ := fun a => r15YCoordP SL a.2.2
    MeasurableSet { p : ((ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) |
      |dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 0).1) -
        dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 1).1)| ≤ 4 * η } := by
    intro n_of y_of
    have hm_coord : ∀ l : Fin 2, Measurable fun p : ((ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) =>
        dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 l).1) := fun l => by
      intro s hs
      have heq : (fun p : ((ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) =>
            dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 l).1)) ⁻¹' s =
          ⋃ a : ℕ × ℕ × R15Tag, ⋃ m : ℕ, ((fun p : ((ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) => p.1.1) ⁻¹' {a}) ∩
            ((fun p : ((ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) => n_of a p.1.2.1) ⁻¹' {m}) ∩
            ((fun p : ((ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin 2 → LiftState Torus × ℝ) => dyadicFloorRescale m (y_of a (p.2 l).1)) ⁻¹' s) := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
        (((measurable_fst.comp measurable_fst) (measurableSet_singleton a)).inter
          (((hdepth a.1 a.2.1 a.2.2).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))) (measurableSet_singleton m))).inter
          (((measurable_dyadicFloorRescale m).comp ((measurable_r15YCoordP SL a.2.2).comp
            (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)))) hs)
    exact measurableSet_le (continuous_abs.measurable.comp ((hm_coord 0).sub (hm_coord 1))) measurable_const

/-- Every distinct `P`-probe pair `(i, j)` (`i ≠ j : Fin (n + 3)`) has `4 * η`-strip probability
`≤ 12 * η` for all sufficiently large `n`. -/
lemma stageLaw_X_probe_P_pair_strip_le {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
        let pairP : StageOmega n → Fin (n + 3) → LiftState Torus :=
          fun ω => Fin.cons (α := fun _ => LiftState Torus) (ω.1.2.2 r c) (fun u => ω.2.1 (r, c) u)
        (Λ { ω : StageOmega n |
          let x0 := ω.1.2.2 r c
          let b0 := r15BandOf SL x0
          let θ0 := r15TagOf SL β x0
          |dyadicFloorRescale (r15DepthXP b0 (r15JOf SL x0) θ0 ω.1.2.1) (r15YCoordP SL θ0 (pairP ω i)) -
            dyadicFloorRescale (r15DepthXP b0 (r15JOf SL x0) θ0 ω.1.2.1) (r15YCoordP SL θ0 (pairP ω j))| ≤ 4 * η }).toReal ≤
          12 * η := by
  obtain ⟨N, hN⟩ := higher_probe_pair_strip_le hℓ_nn hℓ_lt A r15DepthXP measurable_r15DepthXP
    (u := 0) (c := 99 / 100) (by norm_num [mem_Icc]) (by norm_num [mem_Ioc]) (by norm_num)
    (fun _ _ _ _ => by simp [r15DepthXP]) hη
  refine ⟨N, fun n hn => ?_⟩
  intro SL β Λ r c i j hij pairP
  have _hstd := standardBorelSpace_liftStateTorus
  have _hPtl := A.isProb_trimLaw hℓ_nn hℓ_lt n
  have hb_props := A.stageLaw_basic_props hℓ_nn hℓ_lt n
  let y_of : ℕ × ℕ × R15Tag → LiftState Torus → ℝ := fun a => r15YCoordP SL a.2.2
  let n_of : ℕ × ℕ × R15Tag → ℝ → ℕ := fun a => r15DepthXP a.1 a.2.1 a.2.2
  have hlaw_pair : Λ.map (fun ω : StageOmega n =>
      (r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1), ![(pairP ω i, ω.1.2.1), (pairP ω j, ω.1.2.1)])) =
      (A.trimLaw n).map (r15PhiXP SL β) ⊗ₘ condCopyListKernel (A.trimLaw n) (r15PhiXP SL β) 2 := by
    have hlaw_full := (hb_props.2.2.2.2.2.2.1 r c).1
    have hm_rc : Measurable fun ω : StageOmega n => (ω.1.2.2 r c, ω.1.2.1) :=
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    have hm_P : ∀ u : Fin (n + 2), Measurable fun ω : StageOmega n => (ω.2.1 (r, c) u, ω.1.2.1) :=
      fun _ => by fun_prop
    have hm_full : Measurable fun ω : StageOmega n =>
        (r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1), Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.1 (r, c) u, ω.1.2.1))) :=
      ((measurable_r15PhiXP SL β).comp hm_rc).prodMk (measurable_pi_iff.mpr fun k => by
        refine Fin.cases ?_ ?_ k
        · simpa only [Fin.cons_zero] using hm_rc
        · intro u
          simpa only [Fin.cons_succ] using hm_P u)
    have hm_pr : Measurable fun p : ((ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin (n + 3) → LiftState Torus × ℝ) =>
        (p.1, ![p.2 i, p.2 j]) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun l => by
        fin_cases l; · exact (measurable_pi_apply i).comp measurable_snd
        · exact (measurable_pi_apply j).comp measurable_snd)
    have hcomp : (fun ω : StageOmega n =>
          (r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1), ![(pairP ω i, ω.1.2.1), (pairP ω j, ω.1.2.1)])) =
        (fun p : ((ℕ × ℕ × R15Tag) × ℝ × ℝ × ℤ) × (Fin (n + 3) → LiftState Torus × ℝ) => (p.1, ![p.2 i, p.2 j])) ∘
          (fun ω => (r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1),
            Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1) (fun u => (ω.2.1 (r, c) u, ω.1.2.1)))) := by
      funext ω; refine Prod.ext rfl (funext fun l => ?_)
      fin_cases l
      · simp only [Function.comp_apply]
        refine Fin.cases (by simp [pairP]) (fun u => by simp [pairP]) i
      · simp only [Function.comp_apply]
        refine Fin.cases (by simp [pairP]) (fun u => by simp [pairP]) j
    have _hPt := A.isProb_trimLaw hℓ_nn hℓ_lt n
    rw [hcomp, ← Measure.map_map hm_pr hm_full, hlaw_full]
    exact condCopyListKernel_map_pair (A.trimLaw n) (measurable_r15PhiXP SL β) (n + 3) hij
  have hE2_m := measurableSet_higherStrip SL r15DepthXP measurable_r15DepthXP η
  have hm_pair_ω : Measurable fun ω : StageOmega n =>
      (r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1), ![(pairP ω i, ω.1.2.1), (pairP ω j, ω.1.2.1)]) := by
    have hm_rc : Measurable fun ω : StageOmega n => (ω.1.2.2 r c, ω.1.2.1) :=
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)
    have hm_P : ∀ u : Fin (n + 2), Measurable fun ω : StageOmega n => (ω.2.1 (r, c) u, ω.1.2.1) :=
      fun _ => by fun_prop
    have hm_pP : ∀ k : Fin (n + 3), Measurable fun ω : StageOmega n => (pairP ω k, ω.1.2.1) := fun k => by
      refine Fin.cases ?_ ?_ k
      · simpa only [pairP, Fin.cons_zero] using hm_rc
      · intro u
        simpa only [pairP, Fin.cons_succ] using hm_P u
    exact ((measurable_r15PhiXP SL β).comp hm_rc).prodMk (measurable_pi_iff.mpr fun l => by
      fin_cases l; · simpa using hm_pP i
      · simpa using hm_pP j)
  have hmeas_eq : Λ { ω : StageOmega n |
      let x0 := ω.1.2.2 r c
      let b0 := r15BandOf SL x0
      let θ0 := r15TagOf SL β x0
      |dyadicFloorRescale (r15DepthXP b0 (r15JOf SL x0) θ0 ω.1.2.1) (r15YCoordP SL θ0 (pairP ω i)) -
        dyadicFloorRescale (r15DepthXP b0 (r15JOf SL x0) θ0 ω.1.2.1) (r15YCoordP SL θ0 (pairP ω j))| ≤ 4 * η } =
      ((A.trimLaw n).map (r15PhiXP SL β) ⊗ₘ condCopyListKernel (A.trimLaw n) (r15PhiXP SL β) 2)
        { p | |dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 0).1) -
          dyadicFloorRescale (n_of p.1.1 p.1.2.1) (y_of p.1.1 (p.2 1).1)| ≤ 4 * η } := by
    rw [← hlaw_pair, Measure.map_apply hm_pair_ω hE2_m]; rfl
  rw [hmeas_eq]
  exact hN n hn

/-- Tiny resampling at an interior exponent almost never produces a collision
at a fixed fraction of its dyadic cell width. -/
lemma stageLaw_tiny_pair_strip_le {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (l : Fin 216) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let SL := L.SL (S.sub' (A.sub₀ n))
      let β := A.β_seq (A.sub₀ n)
      let Λ := A.stageLaw hℓ_nn hℓ_lt n
      ∀ (r c : Fin (n + 2)),
        (Λ { ω : StageOmega n |
          let x0 := ω.1.2.2 r c
          let θ0 := r15TagOf SL β x0
          let m := r15DepthTiny1 l (r15BandOf SL x0) (r15JOf SL x0) θ0 ω.1.2.1
          |dyadicFloorRescale m (r15YCoordP SL θ0 x0) -
            dyadicFloorRescale m (r15YCoordP SL θ0 (ω.2.2.2 (r, c, l)))| ≤ 4 * η }).toReal ≤
          12 * η := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, _⟩ := tinyBand_params_spec l
  obtain ⟨N, hN⟩ := higher_probe_pair_strip_le hℓ_nn hℓ_lt A (r15DepthTiny1 l)
    (measurable_r15DepthTiny1 l) (u := tinyBandP1 l) (c := 1 - tinyBandP1 l)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    (fun _ _ _ _ => by unfold r15DepthTiny1; congr 2; ring) hη
  refine ⟨N, fun n hn => ?_⟩
  intro SL β Λ r c
  have _hstd := standardBorelSpace_liftStateTorus
  have _hPtl := A.isProb_trimLaw hℓ_nn hℓ_lt n
  have htiny := (A.stageLaw_basic_props hℓ_nn hℓ_lt n).2.2.2.2.2.2.2 r c l
  have hm : Measurable fun ω : StageOmega n => (r15PhiTiny SL β l (ω.1.2.2 r c, ω.1.2.1),
        Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1)
          (fun _ : Fin 1 => (ω.2.2.2 (r, c, l), ω.1.2.1))) := by
    refine ((measurable_r15PhiTiny SL β l).comp (show Measurable fun ω : StageOmega n =>
      (ω.1.2.2 r c, ω.1.2.1) by fun_prop)).prodMk (measurable_pi_iff.mpr fun i => ?_)
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]; fun_prop
    · intro j; simp only [Fin.cons_succ]; fun_prop
  have ht := hN n hn
  dsimp only at ht
  have ht' : Λ.map (fun ω : StageOmega n => (r15PhiTiny SL β l (ω.1.2.2 r c, ω.1.2.1),
        Fin.cons (α := fun _ => LiftState Torus × ℝ) (ω.1.2.2 r c, ω.1.2.1)
          (fun _ : Fin 1 => (ω.2.2.2 (r, c, l), ω.1.2.1)))) =
      ((A.trimLaw n).map (r15HigherPhi SL β (r15DepthTiny1 l))) ⊗ₘ
        condCopyListKernel (A.trimLaw n) (r15HigherPhi SL β (r15DepthTiny1 l)) 2 := htiny
  have he := measurableSet_higherStrip SL (r15DepthTiny1 l) (measurable_r15DepthTiny1 l) η
  dsimp only at he
  rw [← ht', Measure.map_apply hm he] at ht
  exact ht

end

end SmallParameterStandardMap.TwoPeak.R18
