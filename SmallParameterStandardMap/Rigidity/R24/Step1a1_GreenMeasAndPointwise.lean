module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3b2a_TailGronwall

@[expose] public section

/-!
# Track 5 (`R24`, Stage 1a1): Green Kernel Measurability, Shift Identity & Pointwise Bounds

Provides:
1. `projMatAlong_smul`, `projMatS_eq_sel`, `projMatU_eq_sel`: sign-independent identification of
   `projMatS` and `projMatU` with the measurable selectors `scheduleERaw`, `scheduleYSel`.
2. `measurable_projMatAlong`, `measurable_orbitAt`, `measurable_cocycleStep`,
   `measurable_greenKernel_reg`: Borel measurability of the Green kernel on `scheduleRegSet A d`.
3. `greenKernel_shift` and `pointwise_greenKernel_bound`: shift invariance and two-sided
   exponential decay `matNorm2 (greenKernel A d z j l) ≤ C_ε * exp (-(χ - ε) * |j - l| + 2 * ε * |l|)`
   at every regular point `z ∈ scheduleRegSet A d`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R24

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.TwoPeak.R18
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R09

/-! ### 1. Measurability of `projMatS`, `projMatU`, and `greenKernel` on `scheduleRegSet` -/

lemma projMatAlong_smul {E Y : ℝ × ℝ} {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    projMatAlong (c₁ • E) (c₂ • Y) = projMatAlong E Y :=
  projMatAlong_scale_invariant hc₁ hc₂

lemma projMatS_eq_sel {A : ℝ} {d : SineSchedule} {z : Fin d.period × RadianTorus}
    (hz : z ∈ scheduleRegSet A d) :
    projMatS A d z = projMatAlong (scheduleERaw A d z) (scheduleYSel A d z) := by
  have hspec := unitU_unitS_spec hz
  obtain ⟨χ, hreg⟩ := hspec.2.2.2
  have hsel := scheduleSel_spec_of_regular hreg
  have hE_ne : scheduleERaw A d z ≠ 0 := fun h0 => by
    have := hsel.2.2.2.1; rw [h0] at this; simp [det2] at this
  have hY_ne : scheduleYSel A d z ≠ 0 := fun h0 => by
    have := hsel.2.2.2.1; rw [h0] at this; simp [det2] at this
  obtain ⟨c₁, hc₁⟩ := exists_smul_of_det2_zero hE_ne (by
    rw [show det2 (unitU A d z) (scheduleERaw A d z) = -det2 (scheduleERaw A d z) (unitU A d z) by unfold det2; ring,
      hsel.2.2.1, neg_zero])
  obtain ⟨c₂, hc₂⟩ := exists_smul_of_det2_zero hY_ne (by
    rw [show det2 (unitS A d z) (scheduleYSel A d z) = -det2 (scheduleYSel A d z) (unitS A d z) by unfold det2; ring,
      hsel.2.1, neg_zero])
  have hc1_ne : c₁ ≠ 0 := fun h0 => by
    have := hspec.1; rw [hc₁, h0, zero_smul] at this; simp [norm2, normSq2] at this
  have hc2_ne : c₂ ≠ 0 := fun h0 => by
    have := hspec.2.1; rw [hc₂, h0, zero_smul] at this; simp [norm2, normSq2] at this
  unfold projMatS; rw [hc₁, hc₂, projMatAlong_smul hc1_ne hc2_ne]

lemma projMatU_eq_sel {A : ℝ} {d : SineSchedule} {z : Fin d.period × RadianTorus}
    (hz : z ∈ scheduleRegSet A d) :
    projMatU A d z = projMatAlong (scheduleYSel A d z) (scheduleERaw A d z) := by
  have hspec := unitU_unitS_spec hz
  obtain ⟨χ, hreg⟩ := hspec.2.2.2
  have hsel := scheduleSel_spec_of_regular hreg
  have hE_ne : scheduleERaw A d z ≠ 0 := fun h0 => by
    have := hsel.2.2.2.1; rw [h0] at this; simp [det2] at this
  have hY_ne : scheduleYSel A d z ≠ 0 := fun h0 => by
    have := hsel.2.2.2.1; rw [h0] at this; simp [det2] at this
  obtain ⟨c₁, hc₁⟩ := exists_smul_of_det2_zero hE_ne (by
    rw [show det2 (unitU A d z) (scheduleERaw A d z) = -det2 (scheduleERaw A d z) (unitU A d z) by unfold det2; ring,
      hsel.2.2.1, neg_zero])
  obtain ⟨c₂, hc₂⟩ := exists_smul_of_det2_zero hY_ne (by
    rw [show det2 (unitS A d z) (scheduleYSel A d z) = -det2 (scheduleYSel A d z) (unitS A d z) by unfold det2; ring,
      hsel.2.1, neg_zero])
  have hc1_ne : c₁ ≠ 0 := fun h0 => by
    have := hspec.1; rw [hc₁, h0, zero_smul] at this; simp [norm2, normSq2] at this
  have hc2_ne : c₂ ≠ 0 := fun h0 => by
    have := hspec.2.1; rw [hc₂, h0, zero_smul] at this; simp [norm2, normSq2] at this
  unfold projMatU; rw [hc₁, hc₂, projMatAlong_smul hc2_ne hc1_ne]

lemma measurable_projMatAlong {α : Type*} [MeasurableSpace α]
    {E Y : α → ℝ × ℝ} (hE : Measurable E) (hY : Measurable Y) :
    Measurable (fun x => projMatAlong (E x) (Y x)) := by
  rw [measurable_matrix_iff]; intro i j
  have hdet : Measurable (fun x => (det2 (E x) (Y x))⁻¹) :=
    ((hE.fst.mul hY.snd).sub (hE.snd.mul hY.fst)).inv
  fin_cases i <;> fin_cases j <;> simp only [projMatAlong, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact hdet.mul (hE.snd.neg.mul hY.fst)
  · exact hdet.mul (hE.fst.mul hY.fst)
  · exact hdet.mul (hE.snd.neg.mul hY.snd)
  · exact hdet.mul (hE.fst.mul hY.snd)

lemma measurable_orbitAt (A : ℝ) (d : SineSchedule) (k : ℤ) :
    Measurable (fun z => orbitAt A d z k) := by
  unfold orbitAt
  split_ifs
  · exact (measurable_scheduleMap A d).iterate k.toNat
  · exact (measurable_scheduleInvMap A d).iterate (-k).toNat

lemma measurable_cocycleStep (A : ℝ) (d : SineSchedule) (l j : ℤ) :
    Measurable (fun z => cocycleStep A d z l j) := by
  unfold cocycleStep
  split_ifs
  · have h : (fun z => cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (orbitAt A d z l) (j - l).toNat) =
        fun z => cocycleFwd (scheduleMap A d) (scheduleDerivMat A d) (orbitAt A d z l) (j - l).toNat :=
      funext fun z => cocycleProdGen_eq_cocycleFwd _ _ _ _
    rw [h]
    exact (measurable_cocycleFwd (measurable_scheduleMap A d) (measurable_scheduleDerivMat A d) _).comp
      (measurable_orbitAt A d l)
  · have h : (fun z => cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (orbitAt A d z l) (l - j).toNat) =
        fun z => cocycleFwd (scheduleInvMap A d) (scheduleInvDerivMat A d) (orbitAt A d z l) (l - j).toNat :=
      funext fun z => cocycleProdGen_eq_cocycleFwd _ _ _ _
    rw [h]
    exact (measurable_cocycleFwd (measurable_scheduleInvMap A d) (measurable_scheduleInvDerivMat A d) _).comp
      (measurable_orbitAt A d l)

lemma measurable_greenKernel_reg (A : ℝ) (d : SineSchedule) (j l : ℤ) :
    Measurable (fun z => if z ∈ scheduleRegSet A d then greenKernel A d z j l else 0) := by
  have heq : (fun z => if z ∈ scheduleRegSet A d then greenKernel A d z j l else 0) =
      fun z => if z ∈ scheduleRegSet A d then
        (if l ≤ j then
          cocycleStep A d z l j * projMatAlong (scheduleERaw A d (orbitAt A d z l)) (scheduleYSel A d (orbitAt A d z l))
        else
          -(cocycleStep A d z l j * projMatAlong (scheduleYSel A d (orbitAt A d z l)) (scheduleERaw A d (orbitAt A d z l))))
      else 0 := funext fun z => by
    by_cases hz : z ∈ scheduleRegSet A d
    · have hzl := scheduleRegSet_orbitAt hz l
      simp only [hz, ↓reduceIte, greenKernel, projMatS_eq_sel hzl, projMatU_eq_sel hzl]
    · simp only [hz, ↓reduceIte]
  rw [heq]
  refine Measurable.ite (measurableSet_scheduleRegSet A d) ?_ measurable_const
  split_ifs
  · exact measurable_matrix_mul (measurable_cocycleStep A d l j)
      (measurable_projMatAlong ((measurable_scheduleERaw A d).comp (measurable_orbitAt A d l))
        ((measurable_scheduleYSel A d).comp (measurable_orbitAt A d l)))
  · have hm := measurable_matrix_mul (measurable_cocycleStep A d l j)
      (measurable_projMatAlong ((measurable_scheduleYSel A d).comp (measurable_orbitAt A d l))
        ((measurable_scheduleERaw A d).comp (measurable_orbitAt A d l)))
    rw [measurable_matrix_iff] at hm ⊢
    intro r s; exact (hm r s).neg

/-! ### 2. Shift invariance & pointwise exponential decay of `greenKernel` -/

lemma greenKernel_shift (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (m j l : ℤ) :
    greenKernel A d (orbitAt A d z m) j l = greenKernel A d z (m + j) (m + l) := by
  unfold greenKernel
  have hiff : l ≤ j ↔ m + l ≤ m + j := ⟨fun h => by omega, fun h => by omega⟩
  by_cases hlj : l ≤ j
  · simp only [hlj, hiff.mp hlj, ↓reduceIte, cocycleStep_shift, orbitAt_add]
  · simp only [hlj, show ¬ m + l ≤ m + j by omega, ↓reduceIte, cocycleStep_shift, orbitAt_add]

lemma pointwise_greenKernel_bound {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    let χ := Classical.choose (unitU_unitS_spec hz).2.2.2
    0 < χ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ χ / 4 →
      ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ j l : ℤ,
        matNorm2 (greenKernel A d z j l) ≤
          C_ε * Real.exp (-(χ - ε) * |((j - l : ℤ) : ℝ)| + 2 * ε * |(l : ℝ)|) := by
  set χ := Classical.choose (unitU_unitS_spec hz).2.2.2
  have hreg : IsScheduleRegular A d z (unitU A d z) (unitS A d z) χ := Classical.choose_spec (unitU_unitS_spec hz).2.2.2
  have hχ : 0 < χ := hreg.1
  refine ⟨hχ, fun ε hε hε_le => ?_⟩
  have hdet0_ne : det2 (unitU A d z) (unitS A d z) ≠ 0 := (unitU_unitS_spec hz).2.2.1
  have hdet0_pos : 0 < |det2 (unitU A d z) (unitS A d z)| := abs_pos.mpr hdet0_ne
  obtain ⟨_, K₁, hK1_ge1, hK1⟩ := regular_unit_growth_bounds hz hε
  have hz_rev : scheduleRev d z ∈ scheduleRegSet A d := (mem_scheduleRegSet_scheduleRev_iff A d z).mpr hz
  have hχ_rev : Classical.choose (unitU_unitS_spec hz_rev).2.2.2 = χ := by
    have h1 := isScheduleRegular_scheduleRev hreg
    have h2 := Classical.choose_spec (unitU_unitS_spec hz_rev).2.2.2
    linarith only [(scheduleSel_spec_of_regular h1).1, (scheduleSel_spec_of_regular h2).1]
  obtain ⟨_, K₂, hK2_ge1, hK2⟩ := regular_unit_growth_bounds hz_rev hε
  rw [hχ_rev] at hK2
  set K := max K₁ K₂
  have hK_ge1 : 1 ≤ K := hK1_ge1.trans (le_max_left _ _)
  have hK_pos : 0 < K := by linarith only [hK_ge1]
  have hrev_u : ∀ k : ℕ, norm2 (matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitU A d z)) =
      norm2 (matApp (cocycleStep A d (scheduleRev d z) 0 k) (unitS A d (scheduleRev d z))) := fun k => by
    have hcol : revLift (unitU A d z) = unitS A d (scheduleRev d z) ∨
        revLift (unitU A d z) = -unitS A d (scheduleRev d z) :=
      eq_or_eq_neg_of_unit_det2_zero
        (unitU_unitS_spec hz_rev).2.1
        (by rw [norm2_revLift]; exact (unitU_unitS_spec hz).1)
        (by rw [show det2 (unitS A d (scheduleRev d z)) (revLift (unitU A d z)) =
              -det2 (revLift (unitU A d z)) (unitS A d (scheduleRev d z)) by unfold det2; ring,
            unitS_scheduleRev_collinear hz, neg_zero])
    rw [cocycleStep_scheduleRev, neg_zero, matApp_mul_eq', matApp_mul_eq', matApp_J_rev, matApp_J_rev, norm2_revLift]
    rcases hcol with h | h
    · rw [← h, show revLift (revLift (unitU A d z)) = unitU A d z by ext <;> simp [revLift]]
    · have h' : unitS A d (scheduleRev d z) = -revLift (unitU A d z) := by rw [← neg_eq_iff_eq_neg]; exact h.symm
      rw [h', show revLift (-revLift (unitU A d z)) = -(unitU A d z) by ext <;> simp [revLift],
        show matApp _ (-(unitU A d z)) = -matApp _ (unitU A d z) by
          have := matApp_smul (cocycleStep A d z 0 (-(k : ℤ))) (-1 : ℝ) (unitU A d z); simpa using this,
        show norm2 (-matApp _ _) = norm2 (matApp _ _) by
          have := norm2_smul' (-1 : ℝ) (matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitU A d z)); simpa using this]
  have hrev_s : ∀ k : ℕ, norm2 (matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitS A d z)) =
      norm2 (matApp (cocycleStep A d (scheduleRev d z) 0 k) (unitU A d (scheduleRev d z))) := fun k => by
    have hcol : revLift (unitS A d z) = unitU A d (scheduleRev d z) ∨
        revLift (unitS A d z) = -unitU A d (scheduleRev d z) :=
      eq_or_eq_neg_of_unit_det2_zero
        (unitU_unitS_spec hz_rev).1
        (by rw [norm2_revLift]; exact (unitU_unitS_spec hz).2.1)
        (by rw [show det2 (unitU A d (scheduleRev d z)) (revLift (unitS A d z)) =
              -det2 (revLift (unitS A d z)) (unitU A d (scheduleRev d z)) by unfold det2; ring,
            unitU_scheduleRev_collinear hz, neg_zero])
    rw [cocycleStep_scheduleRev, neg_zero, matApp_mul_eq', matApp_mul_eq', matApp_J_rev, matApp_J_rev, norm2_revLift]
    rcases hcol with h | h
    · rw [← h, show revLift (revLift (unitS A d z)) = unitS A d z by ext <;> simp [revLift]]
    · have h' : unitU A d (scheduleRev d z) = -revLift (unitS A d z) := by rw [← neg_eq_iff_eq_neg]; exact h.symm
      rw [h', show revLift (-revLift (unitS A d z)) = -(unitS A d z) by ext <;> simp [revLift],
        show matApp _ (-(unitS A d z)) = -matApp _ (unitS A d z) by
          have := matApp_smul (cocycleStep A d z 0 (-(k : ℤ))) (-1 : ℝ) (unitS A d z); simpa using this,
        show norm2 (-matApp _ _) = norm2 (matApp _ _) by
          have := norm2_smul' (-1 : ℝ) (matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitS A d z)); simpa using this]
  have hbd_all : ∀ m : ℤ,
      norm2 (matApp (cocycleStep A d z 0 m) (unitU A d z)) ≤ K * Real.exp (χ * (m : ℝ) + ε * |(m : ℝ)|) ∧
      norm2 (matApp (cocycleStep A d z 0 m) (unitS A d z)) ≤ K * Real.exp (-χ * (m : ℝ) + ε * |(m : ℝ)|) := fun m => by
    by_cases hm : 0 ≤ m
    · set k := m.toNat; have hk : m = (k : ℤ) := by omega
      rw [hk, show ((k : ℤ) : ℝ) = (k : ℝ) by rfl, abs_of_nonneg (Nat.cast_nonneg k)]
      have hu1 : norm2 (matApp (cocycleStep A d z 0 k) (unitU A d z)) ≤ K₁ * Real.exp ((χ + ε) * (k : ℝ)) :=
        (hK1 k).2.1
      have hs1 : norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z)) ≤ K₁ * Real.exp (-(χ - ε) * (k : ℝ)) :=
        (hK1 k).2.2.2
      refine ⟨hu1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)) (Real.exp_nonneg _) hK_pos.le),
        hs1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)) (Real.exp_nonneg _) hK_pos.le)⟩
    · set k := (-m).toNat; have hk : m = -(k : ℤ) := by omega
      rw [hk, hrev_u k, hrev_s k, show ((-(k : ℤ) : ℤ) : ℝ) = -(k : ℝ) by push_cast; rfl,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      refine ⟨(hK2 k).2.2.2.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)) (Real.exp_nonneg _) hK_pos.le),
        (hK2 k).2.1.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)) (Real.exp_nonneg _) hK_pos.le)⟩
  set C_ε : ℝ := 4 * K ^ 2 / |det2 (unitU A d z) (unitS A d z)|
  refine ⟨C_ε, by positivity, fun j l => ?_⟩
  set e_j := matApp (cocycleStep A d z 0 j) (unitU A d z)
  set y_j := matApp (cocycleStep A d z 0 j) (unitS A d z)
  set e_l := matApp (cocycleStep A d z 0 l) (unitU A d z)
  set y_l := matApp (cocycleStep A d z 0 l) (unitS A d z)
  have hdet_l : det2 e_l y_l = det2 (unitU A d z) (unitS A d z) := by
    dsimp only [e_l, y_l]; rw [det2_matApp_eq, cocycleStep_det_one, one_mul]
  have hdet_l_ne : det2 e_l y_l ≠ 0 := by rw [hdet_l]; exact hdet0_ne
  have hPS_eq : projMatS A d (orbitAt A d z l) = projMatAlong e_l y_l := by
    have hzl := scheduleRegSet_orbitAt hz l
    have hu_ne : unitU A d (orbitAt A d z l) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hzl).1; rw [h0] at this; simp [norm2, normSq2] at this
    have hs_ne : unitS A d (orbitAt A d z l) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hzl).2.1; rw [h0] at this; simp [norm2, normSq2] at this
    have hcol_u := cocycleStep_unitU_collinear hz 0 l; rw [orbitAt_zero] at hcol_u
    have hcol_s := cocycleStep_unitS_collinear hz 0 l; rw [orbitAt_zero] at hcol_s
    obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne hcol_u
    obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne hcol_s
    have hcu_ne : cu ≠ 0 := fun h0 => hdet_l_ne (by dsimp only [e_l]; rw [hcu, h0, zero_smul]; simp [det2])
    have hcs_ne : cs ≠ 0 := fun h0 => hdet_l_ne (by dsimp only [y_l]; rw [hcs, h0, zero_smul]; simp [det2])
    unfold projMatS; dsimp only [e_l, y_l]; rw [hcu, hcs, projMatAlong_smul hcu_ne hcs_ne]
  have hPU_eq : projMatU A d (orbitAt A d z l) = projMatAlong y_l e_l := by
    have hzl := scheduleRegSet_orbitAt hz l
    have hu_ne : unitU A d (orbitAt A d z l) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hzl).1; rw [h0] at this; simp [norm2, normSq2] at this
    have hs_ne : unitS A d (orbitAt A d z l) ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hzl).2.1; rw [h0] at this; simp [norm2, normSq2] at this
    have hcol_u := cocycleStep_unitU_collinear hz 0 l; rw [orbitAt_zero] at hcol_u
    have hcol_s := cocycleStep_unitS_collinear hz 0 l; rw [orbitAt_zero] at hcol_s
    obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne hcol_u
    obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne hcol_s
    have hcu_ne : cu ≠ 0 := fun h0 => hdet_l_ne (by dsimp only [e_l]; rw [hcu, h0, zero_smul]; simp [det2])
    have hcs_ne : cs ≠ 0 := fun h0 => hdet_l_ne (by dsimp only [y_l]; rw [hcs, h0, zero_smul]; simp [det2])
    unfold projMatU; dsimp only [e_l, y_l]; rw [hcu, hcs, projMatAlong_smul hcs_ne hcu_ne]
  have hvec : ∀ v : ℝ × ℝ, norm2 v = 1 →
      norm2 (matApp (greenKernel A d z j l) v) ≤
        (K ^ 2 / |det2 (unitU A d z) (unitS A d z)|) * Real.exp (-(χ - ε) * |((j - l : ℤ) : ℝ)| + 2 * ε * |(l : ℝ)|) := fun v hv => by
    have habs_tri : |(j : ℝ)| ≤ |((j - l : ℤ) : ℝ)| + |(l : ℝ)| := by
      have h1 := abs_add_le ((j : ℝ) - (l : ℝ)) (l : ℝ)
      rw [sub_add_cancel] at h1
      simpa only [Int.cast_sub] using h1
    unfold greenKernel
    split_ifs with hlj
    · rw [hPS_eq, matApp_mul_eq', matApp_projMatAlong, matApp_smul]
      have hpush : matApp (cocycleStep A d z l j) y_l = y_j := by
        dsimp only [y_l, y_j]; rw [← matApp_mul_eq', cocycleStep_comp]
      rw [hpush, norm2_smul']
      have hsc : |det2 e_l v / det2 e_l y_l| ≤ norm2 e_l / |det2 (unitU A d z) (unitS A d z)| := by
        rw [abs_div, hdet_l]
        exact div_le_div_of_nonneg_right ((det2_le_norm2_mul _ _).trans_eq (by rw [hv, mul_one])) hdet0_pos.le
      calc _ ≤ (norm2 e_l / |det2 (unitU A d z) (unitS A d z)|) * norm2 y_j :=
            mul_le_mul_of_nonneg_right hsc (norm2_nonneg' _)
        _ ≤ (K * Real.exp (χ * (l : ℝ) + ε * |(l : ℝ)|) / |det2 (unitU A d z) (unitS A d z)|) *
              (K * Real.exp (-χ * (j : ℝ) + ε * |(j : ℝ)|)) :=
            mul_le_mul (div_le_div_of_nonneg_right (hbd_all l).1 hdet0_pos.le) (hbd_all j).2 (norm2_nonneg' _) (by positivity)
        _ = (K ^ 2 / |det2 (unitU A d z) (unitS A d z)|) *
              (Real.exp (χ * (l : ℝ) + ε * |(l : ℝ)|) * Real.exp (-χ * (j : ℝ) + ε * |(j : ℝ)|)) := by ring
        _ ≤ (K ^ 2 / |det2 (unitU A d z) (unitS A d z)|) *
              Real.exp (-(χ - ε) * |((j - l : ℤ) : ℝ)| + 2 * ε * |(l : ℝ)|) := by
            rw [← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hsub : (0 : ℝ) ≤ (j : ℝ) - (l : ℝ) := sub_nonneg.mpr (by exact_mod_cast hlj)
            rw [Int.cast_sub, abs_of_nonneg hsub] at habs_tri ⊢
            nlinarith only [hε, habs_tri]
    · have hjlt : j < l := not_le.mp hlj
      have hneg : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, matApp (-M) v = -matApp M v := fun M => by ext <;> simp [matApp] <;> ring
      rw [hPU_eq, hneg, show norm2 (-matApp _ v) = norm2 (matApp _ v) by
        have := norm2_smul' (-1 : ℝ) (matApp (cocycleStep A d z l j * projMatAlong y_l e_l) v); simpa using this,
        matApp_mul_eq']
      rw [matApp_projMatAlong, matApp_smul]
      have hpush : matApp (cocycleStep A d z l j) e_l = e_j := by
        dsimp only [e_l, e_j]; rw [← matApp_mul_eq', cocycleStep_comp]
      rw [hpush, norm2_smul']
      have huc : |det2 y_l v / det2 y_l e_l| ≤ norm2 y_l / |det2 (unitU A d z) (unitS A d z)| := by
        rw [abs_div, show det2 y_l e_l = -det2 e_l y_l by unfold det2; ring, abs_neg, hdet_l]
        exact div_le_div_of_nonneg_right ((det2_le_norm2_mul _ _).trans_eq (by rw [hv, mul_one])) hdet0_pos.le
      calc _ ≤ (norm2 y_l / |det2 (unitU A d z) (unitS A d z)|) * norm2 e_j :=
            mul_le_mul_of_nonneg_right huc (norm2_nonneg' _)
        _ ≤ (K * Real.exp (-χ * (l : ℝ) + ε * |(l : ℝ)|) / |det2 (unitU A d z) (unitS A d z)|) *
              (K * Real.exp (χ * (j : ℝ) + ε * |(j : ℝ)|)) :=
            mul_le_mul (div_le_div_of_nonneg_right (hbd_all l).2 hdet0_pos.le) (hbd_all j).1 (norm2_nonneg' _) (by positivity)
        _ = (K ^ 2 / |det2 (unitU A d z) (unitS A d z)|) *
              (Real.exp (-χ * (l : ℝ) + ε * |(l : ℝ)|) * Real.exp (χ * (j : ℝ) + ε * |(j : ℝ)|)) := by ring
        _ ≤ (K ^ 2 / |det2 (unitU A d z) (unitS A d z)|) *
              Real.exp (-(χ - ε) * |((j - l : ℤ) : ℝ)| + 2 * ε * |(l : ℝ)|) := by
            rw [← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hsub : (j : ℝ) - (l : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hjlt.le)
            rw [Int.cast_sub, abs_of_nonpos hsub] at habs_tri ⊢
            nlinarith only [hε, habs_tri]
  have h1 := hvec (1, 0) (by unfold norm2 normSq2; simp)
  have h2 := hvec (0, 1) (by unfold norm2 normSq2; simp)
  have he1 : |greenKernel A d z j l 0 0| ≤ norm2 (matApp (greenKernel A d z j l) (1, 0)) := by
    unfold matApp norm2 normSq2; simp only [mul_one, mul_zero, add_zero]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (greenKernel A d z j l 1 0)])
  have he2 : |greenKernel A d z j l 1 0| ≤ norm2 (matApp (greenKernel A d z j l) (1, 0)) := by
    unfold matApp norm2 normSq2; simp only [mul_one, mul_zero, add_zero]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (greenKernel A d z j l 0 0)])
  have he3 : |greenKernel A d z j l 0 1| ≤ norm2 (matApp (greenKernel A d z j l) (0, 1)) := by
    unfold matApp norm2 normSq2; simp only [mul_one, mul_zero, zero_add]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (greenKernel A d z j l 1 1)])
  have he4 : |greenKernel A d z j l 1 1| ≤ norm2 (matApp (greenKernel A d z j l) (0, 1)) := by
    unfold matApp norm2 normSq2; simp only [mul_one, mul_zero, zero_add]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (greenKernel A d z j l 0 1)])
  have hmul : C_ε * Real.exp (-(χ - ε) * |((j - l : ℤ) : ℝ)| + 2 * ε * |(l : ℝ)|) =
      4 * (K ^ 2 / |det2 (unitU A d z) (unitS A d z)| *
        Real.exp (-(χ - ε) * |((j - l : ℤ) : ℝ)| + 2 * ε * |(l : ℝ)|)) := by
    dsimp only [C_ε]; ring
  unfold matNorm2; linarith only [he1, he2, he3, he4, h1, h2, hmul]

end SmallParameterStandardMap.Rigidity.R24
