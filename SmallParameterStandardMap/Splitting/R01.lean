module

public import SmallParameterStandardMap.Splitting.R01.Step7b2_TangentAndSlope

@[expose] public section

/-!
# Track 4 (`SmallParameterStandardMap/Splitting/R01.lean`): Symmetric One-Third Connections & Exponential Splitting (`R01`)

Assembles all 7 stages of `SmallParameterStandardMap/Splitting/R01/` to export
`SmallParameterStandardMap.symmetricSplitting_proof : SmallParameterStandardMap.SymmetricSplittingProp`.
-/

namespace SmallParameterStandardMap

open Set Filter Metric
open scoped Topology
open SmallParameterStandardMap.Splitting.R01

/-! ## 1. Parameter scaling and radian-to-torus projection lemmas -/

private lemma aScale_pos_and_K_eq {k : ℝ} (hk : 0 < k) :
    0 < aScale k ∧ 2 * (aScale k) ^ ((2 : ℝ) / 3) = K k := by
  have hK0 : 0 < K k := by unfold K; positivity
  have ha_eq : aScale k = (K k / 2) ^ ((3 : ℝ) / 2) := by
    unfold aScale K
    have h1 : (2 * Real.pi * k) ^ 3 / 8 = (2 * Real.pi * k / 2) ^ 3 := by ring
    rw [h1, ← Real.rpow_natCast (2 * Real.pi * k / 2) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have ha0 : 0 < aScale k := by rw [ha_eq]; exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨ha0, ?_⟩
  rw [ha_eq, ← Real.rpow_mul (by positivity), show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
  ring

private lemma tendsto_K_nhdsGT : Tendsto K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous K := by unfold K; fun_prop
    simpa [K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hk

private lemma tendsto_aScale_nhdsGT : Tendsto aScale (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hinner : Tendsto (fun k : ℝ => (2 * Real.pi * k) ^ 3 / 8) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun k : ℝ => (2 * Real.pi * k) ^ 3 / 8) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpow := hinner.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2))
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)] at hpow
    exact hpow
  · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact (aScale_pos_and_K_eq hk).1

private lemma normSlope_eq_aScale (slope : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    normSlope (fun t => slope (aScale t)) bScale k =
      ((aScale k) ^ 2 / (9 * Real.pi * ω ^ 3)) * Real.exp ((Real.pi / (2 * aScale k)) * ω) * slope (aScale k) := by
  have ha0 : 0 < aScale k := (aScale_pos_and_K_eq hk).1
  have hω_pos : 0 < ω := by unfold ω; positivity
  have hB : BExp k = (Real.pi / (2 * aScale k)) * ω := by unfold BExp ω; field_simp [ha0.ne']
  unfold normSlope bScale
  rw [zpow_neg, zpow_two, ← sq, hB, Real.exp_neg]
  field_simp [ha0.ne', Real.pi_pos.ne', hω_pos.ne', (Real.exp_pos _).ne']; ring

private lemma sine_div_two_pi (X : ℝ) : sine ((X / (2 * Real.pi) : ℝ) : Circle) = Real.sin X := by
  unfold sine; rw [Function.Periodic.lift_coe]
  congr 1; field_simp [Real.pi_pos.ne']

private lemma cosine_div_two_pi (X : ℝ) : cosine ((X / (2 * Real.pi) : ℝ) : Circle) = Real.cos X := by
  unfold cosine; rw [Function.Periodic.lift_coe]
  congr 1; field_simp [Real.pi_pos.ne']

private lemma radianToTorus_radianStep (k : ℝ) (z : ℝ × ℝ) :
    radianToTorus (radianStep (K k) z) = standardMap k (radianToTorus z) := by
  unfold radianToTorus radianStep standardMap
  rw [sine_div_two_pi]
  ext
  · dsimp only
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
    congr 1; unfold K; field_simp [Real.pi_pos.ne']
  · dsimp only
    rw [← QuotientAddGroup.mk_add]
    congr 1; unfold K; field_simp [Real.pi_pos.ne']

private lemma radianToTorus_add_two_pi_int (z : ℝ × ℝ) (m : ℤ) :
    radianToTorus (z.1 + (m : ℝ) * (2 * Real.pi), z.2) = radianToTorus z := by
  unfold radianToTorus
  ext
  · dsimp only
    have h1 : (z.1 + (m : ℝ) * (2 * Real.pi)) / (2 * Real.pi) = z.1 / (2 * Real.pi) + (m : ℤ) • (1 : ℝ) := by
      simp only [zsmul_eq_mul, mul_one]; field_simp [Real.pi_pos.ne']
    rw [h1, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
  · rfl

private lemma dist_radianToTorus_saddle {k : ℝ} (hK0 : 0 < K k) (hK1 : K k < 1) :
    dist (radianToTorus (0, pSaddle (K k))) (0, ((1 / 3 : ℝ) : Circle)) ≤ k := by
  rw [Prod.dist_eq]
  have h1 : dist (((0 / (2 * Real.pi) : ℝ) : Circle)) (0 : Circle) = 0 := by simp
  have h2 : dist (((pSaddle (K k) / (2 * Real.pi) : ℝ) : Circle)) ((1 / 3 : ℝ) : Circle) ≤ k := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    have hle : ‖((pSaddle (K k) / (2 * Real.pi) - 1 / 3 : ℝ) : Circle)‖ ≤ ‖pSaddle (K k) / (2 * Real.pi) - 1 / 3‖ :=
      QuotientAddGroup.norm_mk_le_norm
    have hsub : |pSaddle (K k) / (2 * Real.pi) - 1 / 3| = |pSaddle (K k) - 2 * Real.pi / 3| / (2 * Real.pi) := by
      rw [show pSaddle (K k) / (2 * Real.pi) - 1 / 3 = (pSaddle (K k) - 2 * Real.pi / 3) / (2 * Real.pi) by
        field_simp [Real.pi_pos.ne'], abs_div, abs_of_pos Real.two_pi_pos]
    have hlt := abs_pSaddle_sub_lt hK0 hK1
    refine hle.trans ?_
    rw [Real.norm_eq_abs, hsub, div_le_iff₀ Real.two_pi_pos]
    unfold K at hlt ⊢; linarith
  have hk_nn : 0 ≤ k := by unfold K at hK0; nlinarith [Real.pi_pos]
  exact max_le (by dsimp [radianToTorus]; rw [h1]; exact hk_nn) h2

private lemma standardMap_pSaddle_cycle_and_trace {k : ℝ} (hK0 : 0 < K k) (hK1 : K k < 1) :
    let p0 := radianToTorus (0, pSaddle (K k))
    (standardMap k)^[1] p0 = radianToTorus (pSaddle (K k), pSaddle (K k)) ∧
    (standardMap k)^[2] p0 = radianToTorus (2 * Real.pi - pSaddle (K k), 2 * Real.pi - 2 * pSaddle (K k)) ∧
    (standardMap k)^[3] p0 = p0 ∧
    cocycleProd (standardMap k) (standardDerivMat k) p0 3 = saddleMat3 (K k) := by
  intro p0
  obtain ⟨hc1, hc2, hc3⟩ := radianStep_pSaddle_cycle hK0 hK1
  have hf1 : (standardMap k)^[1] p0 = radianToTorus (pSaddle (K k), pSaddle (K k)) := by
    simp only [Function.iterate_one]; rw [← radianToTorus_radianStep, hc1]
  have hf2 : (standardMap k)^[2] p0 =
      radianToTorus (2 * Real.pi - pSaddle (K k), 2 * Real.pi - 2 * pSaddle (K k)) := by
    change standardMap k ((standardMap k)^[1] p0) = _
    rw [hf1, ← radianToTorus_radianStep, hc2]
  have hf3 : (standardMap k)^[3] p0 = p0 := by
    change standardMap k ((standardMap k)^[2] p0) = p0
    rw [hf2, ← radianToTorus_radianStep, hc3]
    simpa using radianToTorus_add_two_pi_int (0, pSaddle (K k)) 1
  have hderiv : ∀ X p : ℝ, standardDerivMat k (radianToTorus (X, p)) = stepMat (K k * Real.cos X) := fun X p => by
    unfold standardDerivMat radianToTorus stepMat K; dsimp only; rw [cosine_div_two_pi]
  refine ⟨hf1, hf2, hf3, ?_⟩
  simp only [cocycleProd, cocycleProdGen, Function.iterate_zero, id_eq, Matrix.mul_one]
  rw [hf2, hf1]
  dsimp only [p0]
  rw [hderiv, hderiv, hderiv, Real.cos_two_pi_sub, Real.cos_zero, mul_one]
  rfl

private lemma radianStep_eq_standardRadianLift (k : ℝ) (z : ℝ × ℝ) :
    radianStep (K k) z = standardRadianLift k z := by
  unfold radianStep standardRadianLift; exact Prod.ext (by ring) rfl

private lemma radianRev_eq_radianReverser (k : ℝ) (z : ℝ × ℝ) :
    radianRev (K k) z = radianReverser k z := by
  unfold radianRev radianReverser; rfl

private lemma radianDerivMat_eq_standardRadianDeriv (k : ℝ) (z : ℝ × ℝ) :
    radianDerivMat (K k) z = standardRadianDeriv k z := by
  unfold radianDerivMat standardRadianDeriv stepMat; rfl

private lemma symmetricConnectionData_aux (slope_p slope_m : ℝ → ℝ)
    (hp1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (hm1 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
    (htan_p : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
      ∃ v_pos v_neg : ℤ → ℝ × ℝ,
        (∀ n : ℤ, v_pos (n + 1) = matApp2 (radianDerivMat K_a (exactOrb 1 hp1 a n)) (v_pos n)) ∧
        (∀ n : ℤ, v_neg (n + 1) = matApp2 (radianDerivMat K_a (exactOrb 1 hp1 a n)) (v_neg n)) ∧
        (v_pos 0).1 ≠ 0 ∧ (v_neg 0).1 ≠ 0 ∧
        Tendsto (fun n : ℕ => norm2 (v_pos (n : ℤ))) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => norm2 (v_neg (-(n : ℤ)))) atTop (𝓝 0) ∧
        slope_p a = (v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1)
    (htan_m : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
      ∃ v_pos v_neg : ℤ → ℝ × ℝ,
        (∀ n : ℤ, v_pos (n + 1) = matApp2 (radianDerivMat K_a (exactOrb (-1) hm1 a n)) (v_pos n)) ∧
        (∀ n : ℤ, v_neg (n + 1) = matApp2 (radianDerivMat K_a (exactOrb (-1) hm1 a n)) (v_neg n)) ∧
        (v_pos 0).1 ≠ 0 ∧ (v_neg 0).1 ≠ 0 ∧
        Tendsto (fun n : ℕ => norm2 (v_pos (n : ℤ))) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => norm2 (v_neg (-(n : ℤ)))) atTop (𝓝 0) ∧
        slope_m a = (v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1) :
    IsSymmetricConnectionData (fun k => slope_p (aScale k)) (fun k => slope_m (aScale k)) (fun k => hSaddle (K k)) := by
  obtain ⟨a_op, C_op, haop_pos, _, hCop1, horb_p⟩ := exactOrb_step_profile_and_tail hp1
  obtain ⟨a_om, C_om, haom_pos, _, hCom1, horb_m⟩ := exactOrb_step_profile_and_tail hm1
  have hpos_h : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < hSaddle (K k) :=
    tendsto_K_nhdsGT.eventually (hSaddle_pos_and_exp_eq_trace.mono fun _ h => h.1)
  have hh_asymp : Tendsto (fun k => hSaddle (K k) / (3 * aScale k)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (tendsto_hSaddle_div_scale.comp tendsto_K_nhdsGT).congr fun _ => rfl
  let C_e : ℝ := max C_op C_om
  let err : ℝ → ℝ := fun k => max k (C_e * (aScale k) ^ ((1 : ℝ) / 3))
  have herr0 : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ => k) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun k : ℝ => C_e * (aScale k) ^ ((1 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hr := (tendsto_aScale_nhdsGT.mono_right nhdsWithin_le_nhds).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
      simpa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using hr.const_mul C_e
    simpa [err] using h1.max h2
  refine ⟨hpos_h, hh_asymp, err, herr0, ?_⟩
  have ha_op_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ), aScale k ≤ a_op :=
    (tendsto_aScale_nhdsGT.mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds haop_pos)
  have ha_om_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ), aScale k ≤ a_om :=
    (tendsto_aScale_nhdsGT.mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds haom_pos)
  have ha_le1_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ), aScale k ≤ 1 :=
    (tendsto_aScale_nhdsGT.mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds zero_lt_one)
  have hK_lt1_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ), K k < 1 :=
    (tendsto_K_nhdsGT.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
  have htr_ev := tendsto_K_nhdsGT.eventually hSaddle_pos_and_exp_eq_trace
  have htan_p_k := tendsto_aScale_nhdsGT.eventually htan_p
  have htan_m_k := tendsto_aScale_nhdsGT.eventually htan_m
  filter_upwards [self_mem_nhdsWithin, ha_op_ev, ha_om_ev, ha_le1_ev, hK_lt1_ev, htr_ev, htan_p_k, htan_m_k]
    with k (hk : 0 < k) ha_op ha_om ha1 hK1 htr htp htm
  obtain ⟨ha0, hKa_eq⟩ := aScale_pos_and_K_eq hk
  have hK0 : 0 < K k := by unfold K; positivity
  obtain ⟨hf1, hf2, hf3, hcoc⟩ := standardMap_pSaddle_cycle_and_trace hK0 hK1
  refine ⟨radianToTorus (0, pSaddle (K k)),
    (dist_radianToTorus_saddle hK0 hK1).trans (le_max_left _ _), hf3, by rw [hcoc, htr.2], ?_⟩
  have hrad_cont : Continuous radianToTorus := by
    unfold radianToTorus; exact (continuous_quotient_mk'.comp (continuous_fst.div_const _)).prodMk
      (continuous_quotient_mk'.comp (continuous_snd.div_const _))
  have ha23_13 : (aScale k) ^ ((2 : ℝ) / 3) ≤ (aScale k) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
  intro i
  cases i with
  | true =>
    obtain ⟨_, _, _, hstep, hX0, hrev, hQ, hY, hfwd, hbwd⟩ := horb_p ha0 ha_op
    obtain ⟨v_pos, v_neg, hvp_s, hvn_s, hvp0, hvn0, hvp_t, hvn_t, hsl⟩ := htp
    refine ⟨exactOrb 1 hp1 (aScale k), fun n => by rw [hstep n, hKa_eq, radianStep_eq_standardRadianLift], hX0,
      fun n => by rw [hrev n, hKa_eq, radianRev_eq_radianReverser], fun n => ⟨?_, ?_⟩, ⟨⟨2, by decide⟩, ⟨1, by decide⟩, ?_, ?_⟩,
      v_pos, v_neg, fun n => by rw [hvp_s n, hKa_eq, radianDerivMat_eq_standardRadianDeriv]; rfl,
      fun n => by rw [hvn_s n, hKa_eq, radianDerivMat_eq_standardRadianDeriv]; rfl,
      hvp0, hvn0, hvp_t, hvn_t, hsl⟩
    · exact (hQ n).trans ((mul_le_mul (le_max_left C_op C_om) ha23_13 (by positivity) (by positivity)).trans (le_max_right _ _))
    · have h1 := hY n; rw [hKa_eq] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_left C_op C_om) (by positivity)).trans (le_max_right _ _))
    · rw [hf2]; simp only [↓reduceIte, hKa_eq] at hfwd
      refine ((hrad_cont.tendsto _).comp hfwd).congr fun m => ?_
      dsimp [Function.comp_apply]
      have h := radianToTorus_add_two_pi_int (exactOrb 1 hp1 (aScale k) (3 * (m : ℤ))) (-(m : ℤ))
      simpa [neg_mul, ← sub_eq_add_neg] using h
    · rw [hf1]; simp only [↓reduceIte, hKa_eq] at hbwd
      refine ((hrad_cont.tendsto _).comp hbwd).congr fun m => ?_
      dsimp [Function.comp_apply]
      exact radianToTorus_add_two_pi_int (exactOrb 1 hp1 (aScale k) (-(3 * (m : ℤ)))) (m : ℤ)
  | false =>
    obtain ⟨_, _, _, hstep, hX0, hrev, hQ, hY, hfwd, hbwd⟩ := horb_m ha0 ha_om
    obtain ⟨v_pos, v_neg, hvp_s, hvn_s, hvp0, hvn0, hvp_t, hvn_t, hsl⟩ := htm
    refine ⟨exactOrb (-1) hm1 (aScale k), fun n => by rw [hstep n, hKa_eq, radianStep_eq_standardRadianLift], hX0,
      fun n => by rw [hrev n, hKa_eq, radianRev_eq_radianReverser], fun n => ⟨?_, ?_⟩, ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ?_, ?_⟩,
      v_pos, v_neg, fun n => by rw [hvp_s n, hKa_eq, radianDerivMat_eq_standardRadianDeriv]; rfl,
      fun n => by rw [hvn_s n, hKa_eq, radianDerivMat_eq_standardRadianDeriv]; rfl,
      hvp0, hvn0, hvp_t, hvn_t, hsl⟩
    · exact (hQ n).trans ((mul_le_mul (le_max_right C_op C_om) ha23_13 (by positivity) (by positivity)).trans (le_max_right _ _))
    · have h1 := hY n; rw [hKa_eq] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_right C_op C_om) (by positivity)).trans (le_max_right _ _))
    · rw [hf1]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hKa_eq] at hfwd
      refine ((hrad_cont.tendsto _).comp hfwd).congr fun m => ?_
      dsimp [Function.comp_apply]
      have h := radianToTorus_add_two_pi_int (exactOrb (-1) hm1 (aScale k) (3 * (m : ℤ))) (-(m : ℤ))
      simpa [neg_mul, ← sub_eq_add_neg] using h
    · rw [hf2]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hKa_eq] at hbwd
      refine ((hrad_cont.tendsto _).comp hbwd).congr fun m => ?_
      dsimp [Function.comp_apply]
      exact radianToTorus_add_two_pi_int (exactOrb (-1) hm1 (aScale k) (-(3 * (m : ℤ)))) (m : ℤ)

/-! ## 2. Proof of `SmallParameterStandardMap.SymmetricSplittingProp` (`R01`) -/

/-- `R01` (`a160c20e02a8fa25`): unconditional proof of `SymmetricSplittingProp`. -/
theorem symmetricSplitting_proof : SymmetricSplittingProp := by
  have hp1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm1 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨b_vp, _, hCp_all⟩ := exists_r01CutoffVolterraData 1 hp1
  obtain ⟨b_vm, _, hCm_all⟩ := exists_r01CutoffVolterraData (-1) hm1
  obtain ⟨b_sp, _, hsp_all⟩ := exactTangent_and_normSlope_tendsto hp1
  obtain ⟨b_sm, _, hsm_all⟩ := exactTangent_and_normSlope_tendsto hm1
  let b : ℝ := max (max b_vp b_vm) (max b_sp b_sm)
  obtain ⟨C_p, hCR_p, hDp_pos, hVol_p⟩ := hCp_all (b := b) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨C_m, hCR_m, hDm_pos, hVol_m⟩ := hCm_all (b := b) ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨slope_p, htan_p, hlim_p⟩ := hsp_all (b := b) ((le_max_left _ _).trans (le_max_right _ _)) C_p hCR_p
  obtain ⟨slope_m, htan_m, hlim_m⟩ := hsm_all (b := b) ((le_max_right _ _).trans (le_max_right _ _)) C_m hCR_m
  let d_plus : ℝ → ℝ := fun k => slope_p (aScale k)
  let d_minus : ℝ → ℝ := fun k => slope_m (aScale k)
  let h_mult : ℝ → ℝ := fun k => hSaddle (K k)
  let c_lo : ℝ := min C_p.endpointD C_m.endpointD / 2
  let C_hi : ℝ := 2 * max C_p.endpointD C_m.endpointD
  have hclo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hclo_le : c_lo ≤ C_hi := by
    have h1 : min C_p.endpointD C_m.endpointD ≤ max C_p.endpointD C_m.endpointD :=
      (min_le_left _ _).trans (le_max_left _ _)
    dsimp [c_lo, C_hi] at hclo_pos ⊢; linarith
  have hpos_h : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < h_mult k :=
    tendsto_K_nhdsGT.eventually (hSaddle_pos_and_exp_eq_trace.mono fun _ h => h.1)
  have hh_asymp : Tendsto (fun k => h_mult k / (3 * aScale k)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (tendsto_hSaddle_div_scale.comp tendsto_K_nhdsGT).congr fun _ => rfl
  have hnorm_p : Tendsto (normSlope d_plus bScale) (𝓝[>] (0 : ℝ)) (𝓝 C_p.endpointD) := by
    refine (hlim_p.comp tendsto_aScale_nhdsGT).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact (normSlope_eq_aScale slope_p hk).symm
  have hnorm_m : Tendsto (normSlope d_minus bScale) (𝓝[>] (0 : ℝ)) (𝓝 C_m.endpointD) := by
    refine (hlim_m.comp tendsto_aScale_nhdsGT).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact (normSlope_eq_aScale slope_m hk).symm
  have hbounds : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      c_lo ≤ normSlope d_plus bScale k ∧ normSlope d_plus bScale k ≤ C_hi ∧
      c_lo ≤ normSlope d_minus bScale k ∧ normSlope d_minus bScale k ≤ C_hi := by
    have hp_lo : ∀ᶠ k in 𝓝[>] (0 : ℝ), c_lo < normSlope d_plus bScale k :=
      hnorm_p.eventually (Ioi_mem_nhds (by dsimp [c_lo]; linarith [min_le_left C_p.endpointD C_m.endpointD]))
    have hp_hi : ∀ᶠ k in 𝓝[>] (0 : ℝ), normSlope d_plus bScale k < C_hi :=
      hnorm_p.eventually (Iio_mem_nhds (by dsimp [C_hi]; linarith [le_max_left C_p.endpointD C_m.endpointD]))
    have hm_lo : ∀ᶠ k in 𝓝[>] (0 : ℝ), c_lo < normSlope d_minus bScale k :=
      hnorm_m.eventually (Ioi_mem_nhds (by dsimp [c_lo]; linarith [min_le_right C_p.endpointD C_m.endpointD]))
    have hm_hi : ∀ᶠ k in 𝓝[>] (0 : ℝ), normSlope d_minus bScale k < C_hi :=
      hnorm_m.eventually (Iio_mem_nhds (by dsimp [C_hi]; linarith [le_max_right C_p.endpointD C_m.endpointD]))
    filter_upwards [hp_lo, hp_hi, hm_lo, hm_hi] with k h1 h2 h3 h4
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  have hconn := symmetricConnectionData_aux slope_p slope_m hp1 hm1 htan_p htan_m
  refine ⟨d_plus, d_minus, h_mult, c_lo, C_hi, hconn, hclo_pos, hclo_le, hpos_h, hh_asymp, hbounds, ?_⟩
  intro ks hks_pos hks_lim
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ks hks_lim (Eventually.of_forall hks_pos)
  exact ⟨id, C_p.endpointD, C_m.endpointD, strictMono_id, hnorm_p.comp hks_gt, hnorm_m.comp hks_gt, hVol_p, hVol_m⟩

end SmallParameterStandardMap
