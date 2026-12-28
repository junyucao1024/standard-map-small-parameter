module

public import SmallParameterStandardMap.Rigidity.R09.Step3a3c3_ShearExpComparison
public import SmallParameterStandardMap.Rigidity.R09.Step3b1b_PeriodicShearNeZero

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3b2): Non-Coboundary of the Quadratic Shear Observable `shearObs`

Combines `shearObs_exp_comparison_along_inserted` (Stage 3a3c3) and
`periodic_sum_shearObs_ne_zero` (Stage 3b1b) via the repeated-closing telescoping
engine from `R09/Step2` (`R24/Step2b2` blueprint) to prove that `shearObs B A d`
is not a measurable coboundary on any positive-area invariant regular set outside
`D_exc_2_R08`.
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

private lemma periodic_regular_trace_gt_two_R09 {A : ℝ} {d : SineSchedule}
    {p_tor : Fin d.period × RadianTorus} {n : ℕ} (hn : 0 < n)
    (hp_per : (scheduleMap A d)^[n] p_tor = p_tor)
    (hp_reg : p_tor ∈ scheduleRegSet A d) :
    2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p_tor n).trace| := by
  set M := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p_tor n
  have hM_eq : M = cocycleStep A d p_tor 0 (n : ℤ) := by
    dsimp only [M]; simp [cocycleStep, orbitAt_zero]
  have hM_det : M.det = 1 := by rw [hM_eq]; exact cocycleStep_det_one A d p_tor 0 (n : ℤ)
  have hu_ne : unitU A d p_tor ≠ 0 := fun h0 => by
    have := (unitU_unitS_spec hp_reg).1; rw [h0] at this; simp [norm2, normSq2] at this
  have hs_ne : unitS A d p_tor ≠ 0 := fun h0 => by
    have := (unitU_unitS_spec hp_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
  have hcol_u : det2 (matApp M (unitU A d p_tor)) (unitU A d p_tor) = 0 := by
    have h := cocycleStep_unitU_collinear hp_reg 0 (n : ℤ)
    simpa [orbitAt, hp_per, hM_eq] using h
  have hcol_s : det2 (matApp M (unitS A d p_tor)) (unitS A d p_tor) = 0 := by
    have h := cocycleStep_unitS_collinear hp_reg 0 (n : ℤ)
    simpa [orbitAt, hp_per, hM_eq] using h
  obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne hcol_u
  obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne hcol_s
  have hprod : cu * cs = 1 := by
    have hdet_us : det2 (unitU A d p_tor) (unitS A d p_tor) ≠ 0 := (unitU_unitS_spec hp_reg).2.2.1
    have h1 : det2 (matApp M (unitU A d p_tor)) (matApp M (unitS A d p_tor)) =
        det2 (unitU A d p_tor) (unitS A d p_tor) := by rw [det2_matApp_eq, hM_det, one_mul]
    rw [hcu, hcs, show det2 (cu • unitU A d p_tor) (cs • unitS A d p_tor) =
        cu * cs * det2 (unitU A d p_tor) (unitS A d p_tor) by unfold det2; simp; ring] at h1
    exact mul_right_cancel₀ hdet_us (by linarith only [h1])
  have htr : M.trace = cu + cs := by
    have hdet_us : det2 (unitU A d p_tor) (unitS A d p_tor) ≠ 0 := (unitU_unitS_spec hp_reg).2.2.1
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(unitU A d p_tor).1, (unitS A d p_tor).1; (unitU A d p_tor).2, (unitS A d p_tor).2]
    have hPdet : P.det = det2 (unitU A d p_tor) (unitS A d p_tor) := by
      simp [P, det2, Matrix.det_fin_two]; ring
    have hMP : M * P = P * !![cu, 0; 0, cs] := by
      have h1 := congrArg Prod.fst hcu; have h2 := congrArg Prod.snd hcu
      have h3 := congrArg Prod.fst hcs; have h4 := congrArg Prod.snd hcs
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, matApp] at h1 h2 h3 h4 ⊢ <;> linarith
    have htr1 : (P * !![cu, 0; 0, cs] * Matrix.adjugate P).trace = P.det * (cu + cs) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul]
      simp [Matrix.trace_fin_two]
    have htr2 : (M * P * Matrix.adjugate P).trace = P.det * M.trace := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
      rfl
    rw [hMP] at htr2
    exact mul_left_cancel₀ (hPdet ▸ hdet_us) (htr2.symm.trans htr1)
  have hcu_ne1 : |cu| ≠ 1 := by
    intro habs1
    have horb : ∀ k : ℕ, orbitAt A d p_tor ((k * n : ℕ) : ℤ) = p_tor := fun k => by
      rw [orbitAt_nat]; induction k with
      | zero => simp
      | succ k ihk => rw [Nat.succ_mul, Function.iterate_add_apply, hp_per, ihk]
    have hpow_u : ∀ k : ℕ, norm2 (matApp (cocycleStep A d p_tor 0 ((k * n : ℕ) : ℤ)) (unitU A d p_tor)) = 1 := fun k => by
      induction k with
      | zero => simpa [cocycleStep_self, matApp_one] using (unitU_unitS_spec hp_reg).1
      | succ k ih =>
        have hstep : cocycleStep A d p_tor ((k * n : ℕ) : ℤ) (((k + 1) * n : ℕ) : ℤ) = M := by
          rw [show (((k + 1) * n : ℕ) : ℤ) = ((k * n : ℕ) : ℤ) + (n : ℤ) by push_cast; ring,
            show cocycleStep A d p_tor ((k * n : ℕ) : ℤ) (((k * n : ℕ) : ℤ) + (n : ℤ)) =
              cocycleStep A d (orbitAt A d p_tor ((k * n : ℕ) : ℤ)) 0 (n : ℤ) by
              rw [cocycleStep_shift, add_zero], horb k, hM_eq]
        have hmul := cocycleStep_unitU_norm_mul hp_reg 0 ((k * n : ℕ) : ℤ) (((k + 1) * n : ℕ) : ℤ)
        rw [orbitAt_zero] at hmul
        rw [hmul, ih, one_mul, hstep, horb k, hcu, norm2_smul', habs1, one_mul, (unitU_unitS_spec hp_reg).1]
    obtain ⟨_, K, hK1, hK⟩ := regular_unit_growth_bounds hp_reg
      (show 0 < Classical.choose (unitU_unitS_spec hp_reg).2.2.2 / 2 by
        exact half_pos (Classical.choose_spec (unitU_unitS_spec hp_reg).2.2.2).1)
    set χ := Classical.choose (unitU_unitS_spec hp_reg).2.2.2
    obtain ⟨k, hk⟩ := exists_nat_gt (K / ((χ / 2) * (n : ℝ)))
    have hkn := (hK (k * n)).1
    rw [hpow_u k] at hkn
    have hK_pos : 0 < K := by linarith only [hK1]
    have hexp : (χ / 2) * ((k * n : ℕ) : ℝ) + 1 ≤ Real.exp ((χ - χ / 2) * ((k * n : ℕ) : ℝ)) := by
      have : (χ - χ / 2) * ((k * n : ℕ) : ℝ) = (χ / 2) * ((k * n : ℕ) : ℝ) := by ring
      rw [this]; exact Real.add_one_le_exp _
    have hmulK : Real.exp ((χ - χ / 2) * ((k * n : ℕ) : ℝ)) ≤ K := by
      have := mul_le_mul_of_nonneg_left hkn hK_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul, mul_one] at this
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hχ_pos : 0 < χ := (Classical.choose_spec (unitU_unitS_spec hp_reg).2.2.2).1
    have hlt := (div_lt_iff₀ (show 0 < (χ / 2) * (n : ℝ) by positivity)).mp hk
    rw [Nat.cast_mul] at hexp hmulK
    nlinarith only [hexp, hmulK, hlt]
  rw [htr]
  have hcs_eq : cs = cu⁻¹ := eq_inv_of_mul_eq_one_right hprod
  rw [hcs_eq]
  have hcu_ne0 : cu ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; norm_num at hprod
  have hsame : |cu + cu⁻¹| = |cu| + |cu|⁻¹ := by
    rcases lt_or_gt_of_ne hcu_ne0 with hneg | hpos
    · have hinv : cu⁻¹ < 0 := inv_lt_zero.mpr hneg
      rw [abs_of_neg (add_neg hneg hinv), abs_of_neg hneg, inv_neg]; ring
    · have hinv : 0 < cu⁻¹ := inv_pos.mpr hpos
      rw [abs_of_pos (add_pos hpos hinv), abs_of_pos hpos]
  rw [hsame]
  have habs_pos : 0 < |cu| := abs_pos.mpr hcu_ne0
  have hsq : 0 < (|cu| - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hcu_ne1)
  have hmul : 2 * |cu| < |cu| * |cu| + 1 := by nlinarith only [hsq]
  have hdiv := (lt_div_iff₀ habs_pos).mpr hmul
  have heq : (|cu| * |cu| + 1) / |cu| = |cu| + |cu|⁻¹ := by field_simp [habs_pos.ne']
  linarith only [hdiv, heq]

/-- Outside `D_exc_2_R08`, the quadratic shear observable `shearObs B A d` is not a
measurable coboundary on any positive-area `scheduleMap A d`-invariant measurable
regular subset `S_set`. -/
theorem shearObs_not_coboundary {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) {A : ℝ} (hA : 0 < A)
    (hnot : A ∉ D_exc_2_R08 γ hγ)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {S_set : Set (Fin d.period × RadianTorus)} (hS_meas : MeasurableSet S_set)
    (hS_pos : 0 < scheduleArea d S_set)
    (hS_reg : ∀ z ∈ S_set, ∃ E Y : ℝ × ℝ, ∃ χ : ℝ, IsScheduleRegular A d z E Y χ)
    (hS_inv : ∀ᵐ z ∂scheduleArea d, z ∈ S_set ↔ scheduleMap A d z ∈ S_set) :
    ¬ ∃ h : (Fin d.period × RadianTorus) → ℝ, Measurable h ∧
      ∀ᵐ z ∂(scheduleArea d).restrict S_set, shearObs B A d z = h (scheduleMap A d z) - h z := by
  rintro ⟨h, hh_meas, hcob_ae⟩
  let N_inv : Set (Fin d.period × RadianTorus) := { z | ¬ (z ∈ S_set ↔ scheduleMap A d z ∈ S_set) }
  let N_cob : Set (Fin d.period × RadianTorus) := { z | z ∈ S_set ∧ shearObs B A d z ≠ h (scheduleMap A d z) - h z }
  have hNinv_meas : MeasurableSet N_inv := by
    have heq : N_inv = (S_set ∩ (scheduleMap A d ⁻¹' S_set)ᶜ) ∪ (S_setᶜ ∩ (scheduleMap A d ⁻¹' S_set)) := by
      ext z; simp only [N_inv, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage]; tauto
    rw [heq]; exact (hS_meas.inter ((measurable_scheduleMap A d hS_meas).compl)).union
      (hS_meas.compl.inter (measurable_scheduleMap A d hS_meas))
  have hNinv_null : scheduleArea d N_inv = 0 := ae_iff.mp hS_inv
  have hNcob_meas : MeasurableSet N_cob :=
    hS_meas.inter (measurableSet_eq_fun (measurable_shearObs B A d)
      ((hh_meas.comp (measurable_scheduleMap A d)).sub hh_meas)).compl
  have hNcob_null : scheduleArea d N_cob = 0 := by
    rw [ae_restrict_iff' hS_meas] at hcob_ae
    have hsub : N_cob ⊆ { z | ¬ (z ∈ S_set → shearObs B A d z = h (scheduleMap A d z) - h z) } := by
      intro z ⟨hzS, hne⟩ h_imp; exact hne (h_imp hzS)
    exact measure_mono_null hsub (ae_iff.mp hcob_ae)
  have hN_meas : MeasurableSet (N_inv ∪ N_cob) := hNinv_meas.union hNcob_meas
  have hN_null : scheduleArea d (N_inv ∪ N_cob) = 0 := measure_union_null hNinv_null hNcob_null
  obtain ⟨r, T, _, hT_meas, hT_null, hT_disj, hT_fwd, hT_bwd, hT_asym_fwd, hT_asym_bwd⟩ :=
    exists_asymptotic_tail_full_set A d hN_meas hN_null (measurable_const.indicator hS_meas) hh_meas
  have hX_meas : MeasurableSet (S_set ∩ T) := hS_meas.inter hT_meas
  have hX_reg : S_set ∩ T ⊆ scheduleRegSet A d := fun z hz => hS_reg z hz.1
  have hX_pos : 0 < scheduleArea d (S_set ∩ T) := by
    have hdiff : scheduleArea d (S_set \ (S_set ∩ T)) = 0 :=
      measure_mono_null (fun z hz => show z ∈ Tᶜ from fun hzT => hz.2 ⟨hz.1, hzT⟩) hT_null
    have heq : scheduleArea d S_set = scheduleArea d (S_set ∩ T) := by
      have hunion : S_set = (S_set ∩ T) ∪ (S_set \ (S_set ∩ T)) :=
        (Set.union_sdiff_cancel Set.inter_subset_left).symm
      conv_lhs => rw [hunion]
      rw [measure_union disjoint_sdiff_self_right (hS_meas.diff hX_meas), hdiff, add_zero]
    rwa [← heq]
  obtain ⟨S, hsm⟩ := exists_repeated_closing_setup_with_small_arcs hA hX_meas hX_reg hX_pos hT_null
  have hT_Xinv : ∀ z ∈ T, z ∈ S_set ↔ scheduleMap A d z ∈ S_set := fun z hzT => by
    by_contra hbad; exact hT_disj z hzT (Or.inl hbad)
  have hT_cob : ∀ z ∈ T, z ∈ S_set → shearObs B A d z = h (scheduleMap A d z) - h z := fun z hzT hzS => by
    by_contra hbad; exact hT_disj z hzT (Or.inr ⟨hzS, hbad⟩)
  have hz_reg : S.z ∈ scheduleRegSet A d := hX_reg S.hz_X
  have hT_iter_bwd : ∀ {y}, y ∈ T → ∀ k : ℕ, (scheduleInvMap A d)^[k] y ∈ T := fun hy k => by
    induction k with | zero => exact hy | succ k ih => rw [Function.iterate_succ_apply']; exact (hT_bwd _).mpr ih
  have hX_iter_bwd : ∀ {y}, y ∈ T → ∀ k : ℕ, (scheduleInvMap A d)^[k] y ∈ S_set ↔ y ∈ S_set := fun hy k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk := hT_iter_bwd hy (k + 1); rw [Function.iterate_succ_apply'] at hk
      rw [hT_Xinv _ hk, R08.scheduleMap_scheduleInvMap]; exact ih
  have hw_reg : ∀ M : ℕ, 1 ≤ M → (S.P.i₀, radianLiftProj (S.w_lift M)) ∈ scheduleRegSet A d := fun M hM => by
    set w := (S.P.i₀, radianLiftProj (S.w_lift M))
    have hwT : w ∈ T := Classical.not_not.mp (S.hw_not_N M hM)
    have hzT : S.z ∈ T := S.hz_X.2
    have hzS : S.z ∈ S_set := S.hz_X.1
    have hw_sh : w.1 = S.z.1 := (S.P.hsh S.z S.hz_P).symm
    obtain ⟨hX_lim, _⟩ := hT_asym_bwd hwT hzT hw_sh ⟨S.C_sh, S.β_sh, S.hβ_sh, S.hshad_past M hM⟩
    have hconst : (fun l => S_set.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] w) -
        S_set.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] S.z)) =
        fun _ => S_set.indicator (fun _ => (1 : ℝ)) w - 1 := funext fun l => by
      have h1 : S_set.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] w) =
          S_set.indicator (fun _ => (1 : ℝ)) w := by
        by_cases hwin : w ∈ S_set
        · rw [Set.indicator_of_mem ((hX_iter_bwd hwT (r l)).mpr hwin), Set.indicator_of_mem hwin]
        · rw [Set.indicator_of_notMem (mt (hX_iter_bwd hwT (r l)).mp hwin), Set.indicator_of_notMem hwin]
      have h2 : S_set.indicator (fun _ => (1 : ℝ)) ((scheduleInvMap A d)^[r l] S.z) = 1 :=
        Set.indicator_of_mem ((hX_iter_bwd hzT (r l)).mpr hzS) _
      rw [h1, h2]
    rw [hconst] at hX_lim
    have h0 : S_set.indicator (fun _ => (1 : ℝ)) w - 1 = 0 := tendsto_nhds_unique tendsto_const_nhds hX_lim
    have hwS : w ∈ S_set := by
      by_contra hnw; rw [Set.indicator_of_notMem hnw] at h0; norm_num at h0
    exact hS_reg w hwS
  obtain ⟨U⟩ := exists_uniform_inserted_orbit_bounds hA S hsm hz_reg hw_reg
  obtain ⟨C_o, c_o, hCo_pos, hco_pos, ho_cmp⟩ := shearObs_exp_comparison_along_inserted hB U hz_reg
  have ⟨hp_per, hp_reg, _⟩ := periodic_saddle_regular S
  have hn_pos : 0 < S.n := Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos
  set p_tor := (S.P.i₀, radianLiftProj S.p_lift)
  set C_o' : ℝ := C_o + |shearObs B A d p_tor - shearObs B A d S.z|
  have hCo'_nn : 0 ≤ C_o' := add_nonneg hCo_pos.le (abs_nonneg _)
  have hCo_le : C_o ≤ C_o' := le_add_of_nonneg_right (abs_nonneg _)
  have hp_Mn : ∀ M : ℕ, (scheduleMap A d)^[M * S.n] p_tor = p_tor := fun M => by
    induction M with
    | zero => simp
    | succ M ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp_per, ih]
  have hsum_zero : ∑ j ∈ Finset.range S.n,
      shearObs B A d ((scheduleMap A d)^[j] p_tor) = 0 :=
    periodic_sum_eq_zero_of_exp_comparison hT_fwd hT_bwd hT_Xinv hT_cob
      (fun hwT hzT hsh hex => (hT_asym_fwd hwT hzT hsh hex).2)
      (fun hwT hzT hsh hex => hT_asym_bwd hwT hzT hsh hex)
      S hCo'_nn hco_pos
      (fun M hM k => by
        by_cases hk0 : k = 0
        · subst hk0
          have h0 := ho_cmp M hM 0
          unfold refOrbit refDist at h0
          simp only [lt_irrefl, ↓reduceIte, Int.natCast_nonneg, Int.toNat_zero, Nat.zero_min,
            Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, orbitAt_zero] at h0
          simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          have htri := abs_sub_le (shearObs B A d (S.P.i₀, radianLiftProj (S.w_lift M)))
            (shearObs B A d p_tor) (shearObs B A d S.z)
          dsimp only [C_o']; linarith only [htri, h0]
        · have h1 := ho_cmp M hM (-(k : ℤ))
          have hneg : -(k : ℤ) < 0 := by omega
          unfold refOrbit refDist at h1
          simp only [hneg, ↓reduceIte, neg_neg, Int.toNat_natCast, orbitAt_neg_nat] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hCo_le (Real.exp_nonneg _)))
      (fun M hM j hj => by
        have h1 := ho_cmp M hM (j : ℤ)
        have hge : ¬ (j : ℤ) < 0 := by omega
        have hle : (j : ℤ) ≤ ((M * S.n : ℕ) : ℤ) := by omega
        unfold refOrbit refDist at h1
        simp only [hge, hle, ↓reduceIte, Int.toNat_natCast, orbitAt_nat] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hCo_le (Real.exp_nonneg _)))
      (fun M hM k => by
        by_cases hk0 : k = 0
        · subst hk0
          have h0 := ho_cmp M hM ((M * S.n : ℕ) : ℤ)
          unfold refOrbit refDist at h0
          simp only [show ¬ ((M * S.n : ℕ) : ℤ) < 0 by omega, le_rfl, ↓reduceIte, Int.toNat_natCast,
            Nat.sub_self, Nat.min_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, orbitAt_nat] at h0
          rw [show (S.P.i₀, radianLiftProj S.p_lift) = p_tor from rfl, hp_Mn M] at h0
          simp only [add_zero, Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          have htri := abs_sub_le (shearObs B A d ((scheduleMap A d)^[M * S.n] (S.P.i₀, radianLiftProj (S.w_lift M))))
            (shearObs B A d p_tor) (shearObs B A d S.z)
          dsimp only [C_o']; linarith only [htri, h0]
        · have h1 := ho_cmp M hM ((M * S.n + k : ℕ) : ℤ)
          have hge : ¬ ((M * S.n + k : ℕ) : ℤ) < 0 := by omega
          have hgt : ¬ ((M * S.n + k : ℕ) : ℤ) ≤ ((M * S.n : ℕ) : ℤ) := by omega
          have hsub : ((M * S.n + k : ℕ) : ℤ) - ((M * S.n : ℕ) : ℤ) = (k : ℤ) := by omega
          unfold refOrbit refDist at h1
          simp only [hge, hgt, ↓reduceIte, hsub, Int.toNat_natCast, orbitAt_nat] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hCo_le (Real.exp_nonneg _)))
  have hhyp := periodic_regular_trace_gt_two_R09 hn_pos hp_per hp_reg
  exact periodic_sum_shearObs_ne_zero hγ hd hA hnot hB hn_pos S.hn_per hp_per hp_reg hhyp hsum_zero

end SmallParameterStandardMap.Rigidity.R09
