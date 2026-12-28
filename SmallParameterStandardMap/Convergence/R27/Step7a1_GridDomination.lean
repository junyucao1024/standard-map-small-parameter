module

public import SmallParameterStandardMap.Convergence.R27.Step6b_MagnificationInvariance
public import SmallParameterStandardMap.Convergence.R27.Step7b1a_PairDiscrepancyDef
public import SmallParameterStandardMap.Convergence.R26

@[expose] public section

/-!
# R27 Step 7a1 (`R26` Uniform 4D Shift Space & 1D/2D Jacobian-1 Domination)

Defines the 4D uniform shift space `unif4Measure M` (`(u, v, a, b)`) and clamped grid shifts
`gridShiftU`, `gridShiftV` for `R26` eq. `(7)`–`(9)` (`R26` L176–215), and proves:
1. `isProbabilityMeasure_unifIoo_symm`, `isProbabilityMeasure_unif4Measure`, `unif4Measure_box_ae`.
2. `unifIoo_add_const_le`, `unif4_dom_b_add_mul_u`, `unif4_dom_a_add_v`.
3. 2D Jacobian-1 shear domination `unif4_shear_dom_row` and `unif4_shear_dom_col`.
4. `unif4_null_of_volume_null_v_add_mul_u` (Lebesgue null sets vanish under `v_j + c * u_i`).
-/

namespace SmallParameterStandardMap.R27.Step7

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2
  SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step5 SmallParameterStandardMap.R27.Step6

/-! ## 1. Uniform 4D shift space `(u, v, a, b)` and clamping -/

/-- Product probability measure `Unif(-M, M) × Unif(-M, M) × Unif(-1, 1) × Unif(-1, 1)`
on `ℝ × ℝ × ℝ × ℝ` (`(u, v, a, b)`). -/
noncomputable def unif4Measure (M : ℝ) : Measure (ℝ × ℝ × ℝ × ℝ) :=
  (unifIooMeasure (-M) M).prod
    ((unifIooMeasure (-M) M).prod ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)))

lemma isProbabilityMeasure_unifIoo_symm {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (unifIooMeasure (-L) L) := by
  refine ⟨?_⟩
  have hlt : -L < L := by linarith
  have hpos : 0 < L - -L := sub_pos.mpr hlt
  rw [unifIooMeasure_of_lt hlt, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one]

lemma isProbabilityMeasure_unif4Measure {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (unif4Measure M) := by
  have := isProbabilityMeasure_unifIoo_symm hM
  have := isProbabilityMeasure_unifIoo_symm (L := 1) zero_lt_one
  unfold unif4Measure; infer_instance

/-- Clamp `x` to `[-L, L]`. -/
def clampInterval (L x : ℝ) : ℝ := max (-L) (min L x)

lemma measurable_clampInterval (L : ℝ) : Measurable (clampInterval L) :=
  measurable_const.max (measurable_const.min measurable_id)

lemma abs_clampInterval_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |clampInterval L x| ≤ L := by
  dsimp [clampInterval]; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampInterval_eq_self {L x : ℝ} (hx : |x| ≤ L) : clampInterval L x = x := by
  rcases abs_le.mp hx with ⟨h1, h2⟩
  dsimp [clampInterval]; rw [min_eq_right h2, max_eq_right h1]

/-- Uniform bound on all `q + 3` grid shifts `u_0 = a, u_{i+1} = u + i h` and `v_0 = b, v_{j+1} = v + j h`. -/
def gridShiftBound (q : ℕ) (h M : ℝ) : ℝ := M + ((q + 1 : ℕ) : ℝ) * h + 2

lemma gridShiftBound_pos {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M) : 0 < gridShiftBound q h M := by
  unfold gridShiftBound; positivity

/-- Clamped row shift tuple `u_sh (u, v, a, b) : Fin (q + 3) → ℝ` with `u_0 = a`, `u_{i+1} = u + i h`. -/
def gridShiftU (q : ℕ) (h M : ℝ) (ω : ℝ × ℝ × ℝ × ℝ) : Fin (q + 3) → ℝ :=
  Fin.cons (clampInterval (gridShiftBound q h M) ω.2.2.1)
    (fun i : Fin (q + 2) => clampInterval (gridShiftBound q h M) (ω.1 + (i.val : ℝ) * h))

/-- Clamped column shift tuple `v_sh (u, v, a, b) : Fin (q + 3) → ℝ` with `v_0 = b`, `v_{j+1} = v + j h`. -/
def gridShiftV (q : ℕ) (h M : ℝ) (ω : ℝ × ℝ × ℝ × ℝ) : Fin (q + 3) → ℝ :=
  Fin.cons (clampInterval (gridShiftBound q h M) ω.2.2.2)
    (fun j : Fin (q + 2) => clampInterval (gridShiftBound q h M) (ω.2.1 + (j.val : ℝ) * h))

lemma measurable_gridShiftU (q : ℕ) (h M : ℝ) : Measurable (gridShiftU q h M) := by
  refine measurable_pi_iff.mpr fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [gridShiftU, Fin.cons_zero]
    exact (measurable_clampInterval _).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · simp only [gridShiftU, Fin.cons_succ]
    exact (measurable_clampInterval _).comp (measurable_fst.add measurable_const)

lemma measurable_gridShiftV (q : ℕ) (h M : ℝ) : Measurable (gridShiftV q h M) := by
  refine measurable_pi_iff.mpr fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [gridShiftV, Fin.cons_zero]
    exact (measurable_clampInterval _).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  · simp only [gridShiftV, Fin.cons_succ]
    exact (measurable_clampInterval _).comp ((measurable_fst.comp measurable_snd).add measurable_const)

lemma abs_gridShiftU_le {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M) (ω : ℝ × ℝ × ℝ × ℝ)
    (k : Fin (q + 3)) : |gridShiftU q h M ω k| ≤ gridShiftBound q h M := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simpa [gridShiftU] using abs_clampInterval_le (gridShiftBound_pos hh hM).le ω.2.2.1
  · simpa [gridShiftU] using abs_clampInterval_le (gridShiftBound_pos hh hM).le (ω.1 + (i.val : ℝ) * h)

lemma abs_gridShiftV_le {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M) (ω : ℝ × ℝ × ℝ × ℝ)
    (k : Fin (q + 3)) : |gridShiftV q h M ω k| ≤ gridShiftBound q h M := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simpa [gridShiftV] using abs_clampInterval_le (gridShiftBound_pos hh hM).le ω.2.2.2
  · simpa [gridShiftV] using abs_clampInterval_le (gridShiftBound_pos hh hM).le (ω.2.1 + (j.val : ℝ) * h)

/-- Support box `(-M, M) × (-M, M) × (-1, 1) × (-1, 1)` has full `unif4Measure M` measure. -/
def unif4Box (M : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Set.Ioo (-M) M ×ˢ (Set.Ioo (-M) M ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1))

lemma measurableSet_unif4Box (M : ℝ) : MeasurableSet (unif4Box M) :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))

lemma unif4Measure_box_ae {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂(unif4Measure M), ω ∈ unif4Box M := by
  have := isProbabilityMeasure_unifIoo_symm hM
  have := isProbabilityMeasure_unifIoo_symm (L := 1) zero_lt_one
  have := isProbabilityMeasure_unif4Measure hM
  have hfull : ∀ {L : ℝ} (hL : 0 < L), unifIooMeasure (-L) L (Set.Ioo (-L) L) = 1 := fun {L} hL => by
    have hlt : -L < L := by linarith
    have hpos : 0 < L - -L := sub_pos.mpr hlt
    rw [unifIooMeasure_of_lt hlt, Measure.smul_apply, Measure.restrict_apply_self, Real.volume_Ioo,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  have h1 : unif4Measure M (unif4Box M) = 1 := by
    unfold unif4Measure unif4Box
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hfull hM, hfull zero_lt_one]
    simp
  rw [ae_iff]
  change unif4Measure M (unif4Box M)ᶜ = 0
  rw [prob_compl_eq_one_sub (measurableSet_unif4Box M), h1, tsub_self]

lemma gridShift_unclamped_of_mem_box {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M)
    {ω : ℝ × ℝ × ℝ × ℝ} (hω : ω ∈ unif4Box M) :
    gridShiftU q h M ω 0 = ω.2.2.1 ∧
    gridShiftV q h M ω 0 = ω.2.2.2 ∧
    (∀ i : Fin (q + 2), gridShiftU q h M ω i.succ = ω.1 + (i.val : ℝ) * h) ∧
    (∀ j : Fin (q + 2), gridShiftV q h M ω j.succ = ω.2.1 + (j.val : ℝ) * h) := by
  rcases hω with ⟨hu, hv, ha, hb⟩
  refine ⟨?_, ?_, fun i => ?_, fun j => ?_⟩
  · simp only [gridShiftU, Fin.cons_zero]
    exact clampInterval_eq_self (by
      rw [abs_le]; unfold gridShiftBound
      constructor <;> linarith [ha.1, ha.2, hM, show (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * h by positivity])
  · simp only [gridShiftV, Fin.cons_zero]
    exact clampInterval_eq_self (by
      rw [abs_le]; unfold gridShiftBound
      constructor <;> linarith [hb.1, hb.2, hM, show (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * h by positivity])
  · simp only [gridShiftU, Fin.cons_succ]
    have hi_le : (i.val : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hih : (i.val : ℝ) * h ≤ ((q + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hi_le hh.le
    exact clampInterval_eq_self (by
      rw [abs_le]; unfold gridShiftBound
      constructor <;> linarith [hu.1, hu.2, show (0 : ℝ) ≤ (i.val : ℝ) * h by positivity])
  · simp only [gridShiftV, Fin.cons_succ]
    have hj_le : (j.val : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hjh : (j.val : ℝ) * h ≤ ((q + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hj_le hh.le
    exact clampInterval_eq_self (by
      rw [abs_le]; unfold gridShiftBound
      constructor <;> linarith [hv.1, hv.2, show (0 : ℝ) ≤ (j.val : ℝ) * h by positivity])

/-! ## 2. 1D and 2D Lebesgue domination under `unif4Measure M` -/

/-- Translation of `Unif(-L, L)` by `d` is dominated by `(2 L)⁻¹ • volume.restrict [-R, R]`
whenever `L + |d| ≤ R`. -/
lemma unifIoo_add_const_le {L R d : ℝ} (hL : 0 < L) (hR : L + |d| ≤ R)
    {s : Set ℝ} (_hs : MeasurableSet s) :
    unifIooMeasure (-L) L { x | x + d ∈ s } ≤
      ENNReal.ofReal (2 * L)⁻¹ * volume.restrict (Icc (-R) R) s := by
  have hlt : -L < L := by linarith
  rw [unifIooMeasure_of_lt hlt, Measure.smul_apply, smul_eq_mul, show L - -L = 2 * L by ring]
  refine mul_le_mul_right ?_ _
  rw [Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Icc]
  have hsub : { x : ℝ | x + d ∈ s } ∩ Set.Ioo (-L) L ⊆ (fun x => x + d) ⁻¹' (s ∩ Icc (-R) R) := by
    intro x ⟨hx_s, hx_Ioo⟩
    refine ⟨hx_s, ?_⟩
    have hd := abs_le.mp (le_rfl : |d| ≤ |d|)
    exact ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩
  calc volume ({ x : ℝ | x + d ∈ s } ∩ Set.Ioo (-L) L)
      ≤ volume ((fun x => x + d) ⁻¹' (s ∩ Icc (-R) R)) := measure_mono hsub
    _ = volume (s ∩ Icc (-R) R) :=
      (measurePreserving_add_right volume d).measure_preimage (_hs.inter measurableSet_Icc).nullMeasurableSet

/-- **1D Row-side shift domination:** for `|c| ≤ K`, `b + c * u_{i+1}` is dominated by
`(1 / 2) • volume.restrict [-R_K, R_K]`. -/
lemma unif4_dom_b_add_mul_u {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M) (i : Fin (q + 2)) :
    ∀ K : ℝ, 0 < K → ∃ R_K M_K : ℝ, 0 < R_K ∧ 0 < M_K ∧
      ∀ c : ℝ, |c| ≤ K → ∀ s : Set ℝ, MeasurableSet s →
        unif4Measure M { ω | gridShiftV q h M ω 0 + c * gridShiftU q h M ω i.succ ∈ s } ≤
          ENNReal.ofReal M_K * volume.restrict (Icc (-R_K) R_K) s := by
  have := isProbabilityMeasure_unifIoo_symm hM
  have := isProbabilityMeasure_unifIoo_symm (L := 1) zero_lt_one
  intro K hK
  let B₀ := gridShiftBound q h M
  have hB₀ : 0 < B₀ := gridShiftBound_pos hh hM
  refine ⟨1 + K * B₀, (2 : ℝ)⁻¹, by positivity, by norm_num, fun c hc s hs => ?_⟩
  let E : Set (ℝ × ℝ × ℝ × ℝ) := { ω | gridShiftV q h M ω 0 + c * gridShiftU q h M ω i.succ ∈ s }
  have hE_m : MeasurableSet E :=
    (((measurable_pi_apply 0).comp (measurable_gridShiftV q h M)).add
      (measurable_const.mul ((measurable_pi_apply i.succ).comp (measurable_gridShiftU q h M)))) hs
  have hE_eq : unif4Measure M E = unif4Measure M (E ∩ unif4Box M) := by
    refine measure_congr ?_
    filter_upwards [unif4Measure_box_ae hM] with ω hω
    exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  rw [hE_eq]
  have hbox_m : MeasurableSet (unif4Box M) := measurableSet_unif4Box M
  unfold unif4Measure
  rw [Measure.prod_apply (hE_m.inter hbox_m)]
  calc ∫⁻ u, ((unifIooMeasure (-M) M).prod ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)))
        (Prod.mk u ⁻¹' (E ∩ unif4Box M)) ∂(unifIooMeasure (-M) M)
      ≤ ∫⁻ _u, ENNReal.ofReal (2 : ℝ)⁻¹ * volume.restrict (Icc (-(1 + K * B₀)) (1 + K * B₀)) s
          ∂(unifIooMeasure (-M) M) := by
        refine lintegral_mono fun u => ?_
        rw [Measure.prod_apply (measurable_prodMk_left (hE_m.inter hbox_m))]
        calc ∫⁻ v, ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1))
              (Prod.mk v ⁻¹' (Prod.mk u ⁻¹' (E ∩ unif4Box M))) ∂(unifIooMeasure (-M) M)
            ≤ ∫⁻ _v, ENNReal.ofReal (2 : ℝ)⁻¹ * volume.restrict (Icc (-(1 + K * B₀)) (1 + K * B₀)) s
                ∂(unifIooMeasure (-M) M) := by
              refine lintegral_mono fun v => ?_
              rw [Measure.prod_apply (measurable_prodMk_left (measurable_prodMk_left (hE_m.inter hbox_m)))]
              calc ∫⁻ a, (unifIooMeasure (-1) 1)
                    (Prod.mk a ⁻¹' (Prod.mk v ⁻¹' (Prod.mk u ⁻¹' (E ∩ unif4Box M)))) ∂(unifIooMeasure (-1) 1)
                  ≤ ∫⁻ _a, ENNReal.ofReal (2 : ℝ)⁻¹ * volume.restrict (Icc (-(1 + K * B₀)) (1 + K * B₀)) s
                      ∂(unifIooMeasure (-1) 1) := by
                    refine lintegral_mono fun a => ?_
                    let d : ℝ := c * (u + (i.val : ℝ) * h)
                    by_cases hu : u ∈ Set.Ioo (-M) M
                    · have hd_bd : 1 + |d| ≤ 1 + K * B₀ := by
                        have h1 : |u + (i.val : ℝ) * h| ≤ B₀ := by
                          have hi_le : (i.val : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
                          have hih : (i.val : ℝ) * h ≤ ((q + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hi_le hh.le
                          rw [abs_le]; dsimp [B₀, gridShiftBound]
                          constructor <;> linarith [hu.1, hu.2, show (0 : ℝ) ≤ (i.val : ℝ) * h by positivity]
                        dsimp [d]; rw [abs_mul]
                        linarith [mul_le_mul hc h1 (abs_nonneg _) hK.le]
                      have hsub : Prod.mk a ⁻¹' (Prod.mk v ⁻¹' (Prod.mk u ⁻¹' (E ∩ unif4Box M))) ⊆
                          { b : ℝ | b + d ∈ s } := fun b hb => by
                        have hunc := gridShift_unclamped_of_mem_box (q := q) hh hM hb.2
                        have hmem : gridShiftV q h M (u, v, a, b) 0 + c * gridShiftU q h M (u, v, a, b) i.succ ∈ s := hb.1
                        rw [hunc.2.1, hunc.2.2.1 i] at hmem
                        exact hmem
                      exact (measure_mono hsub).trans (by simpa [mul_one] using unifIoo_add_const_le zero_lt_one hd_bd hs)
                    · have hemp : Prod.mk a ⁻¹' (Prod.mk v ⁻¹' (Prod.mk u ⁻¹' (E ∩ unif4Box M))) = ∅ := by
                        ext b; simp [unif4Box, hu]
                      rw [hemp, measure_empty]; exact bot_le
                _ = ENNReal.ofReal (2 : ℝ)⁻¹ * volume.restrict (Icc (-(1 + K * B₀)) (1 + K * B₀)) s := by
                    rw [lintegral_const, measure_univ, mul_one]
          _ = ENNReal.ofReal (2 : ℝ)⁻¹ * volume.restrict (Icc (-(1 + K * B₀)) (1 + K * B₀)) s := by
              rw [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (2 : ℝ)⁻¹ * volume.restrict (Icc (-(1 + K * B₀)) (1 + K * B₀)) s := by
        rw [lintegral_const, measure_univ, mul_one]

/-- **1D Column-side shift domination:** `v_{j+1} + c * a` is dominated by `(2 M)⁻¹ • volume.restrict [-R_K, R_K]`. -/
lemma unif4_dom_a_add_v {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M) (j : Fin (q + 2)) :
    ∀ K : ℝ, 0 < K → ∃ R_K M_K : ℝ, 0 < R_K ∧ 0 < M_K ∧
      ∀ c : ℝ, |c| ≤ K → ∀ s : Set ℝ, MeasurableSet s →
        unif4Measure M { ω | gridShiftV q h M ω j.succ + c * gridShiftU q h M ω 0 ∈ s } ≤
          ENNReal.ofReal M_K * volume.restrict (Icc (-R_K) R_K) s := by
  have := isProbabilityMeasure_unifIoo_symm hM
  have := isProbabilityMeasure_unifIoo_symm (L := 1) zero_lt_one
  intro K hK
  let B₀ := gridShiftBound q h M
  have hB₀ : 0 < B₀ := gridShiftBound_pos hh hM
  let R₀ : ℝ := M + ((q + 1 : ℕ) : ℝ) * h + K * B₀ + 2
  refine ⟨R₀, (2 * M)⁻¹, by dsimp [R₀]; positivity, by positivity, fun c hc s hs => ?_⟩
  let E : Set (ℝ × ℝ × ℝ × ℝ) := { ω | gridShiftV q h M ω j.succ + c * gridShiftU q h M ω 0 ∈ s }
  have hE_m : MeasurableSet E :=
    (((measurable_pi_apply j.succ).comp (measurable_gridShiftV q h M)).add
      (measurable_const.mul ((measurable_pi_apply 0).comp (measurable_gridShiftU q h M)))) hs
  have hE_eq : unif4Measure M E = unif4Measure M (E ∩ unif4Box M) := by
    refine measure_congr ?_
    filter_upwards [unif4Measure_box_ae hM] with ω hω
    exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  rw [hE_eq]
  have hbox_m : MeasurableSet (unif4Box M) := measurableSet_unif4Box M
  unfold unif4Measure
  rw [Measure.prod_apply (hE_m.inter hbox_m)]
  calc ∫⁻ u, ((unifIooMeasure (-M) M).prod ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)))
        (Prod.mk u ⁻¹' (E ∩ unif4Box M)) ∂(unifIooMeasure (-M) M)
      ≤ ∫⁻ _u, ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₀) R₀) s ∂(unifIooMeasure (-M) M) := by
        refine lintegral_mono fun u => ?_
        rw [Measure.prod_apply_symm (measurable_prodMk_left (hE_m.inter hbox_m))]
        calc ∫⁻ ab, (unifIooMeasure (-M) M)
              { v | (u, v, ab) ∈ E ∩ unif4Box M } ∂((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1))
            ≤ ∫⁻ _ab, ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₀) R₀) s
                ∂((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)) := by
              refine lintegral_mono fun ⟨a, b⟩ => ?_
              by_cases ha : a ∈ Set.Ioo (-1 : ℝ) 1
              · let d : ℝ := (j.val : ℝ) * h + c * a
                have hd_bd : M + |d| ≤ R₀ := by
                  have hj_le : (j.val : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
                  have hjh : (j.val : ℝ) * h ≤ ((q + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hj_le hh.le
                  have ha1 : |a| ≤ 1 := by rw [abs_le]; exact ⟨ha.1.le, ha.2.le⟩
                  have haB : |a| ≤ B₀ := ha1.trans (by dsimp [B₀, gridShiftBound]; linarith [show (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * h by positivity])
                  have hca : |c * a| ≤ K * B₀ := by rw [abs_mul]; exact mul_le_mul hc haB (abs_nonneg _) hK.le
                  have hd1 : |d| ≤ ((q + 1 : ℕ) : ℝ) * h + K * B₀ :=
                    (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
                  dsimp [R₀]; linarith
                have hsub : { v : ℝ | (u, v, a, b) ∈ E ∩ unif4Box M } ⊆ { v : ℝ | v + d ∈ s } := fun v hv => by
                  have hunc := gridShift_unclamped_of_mem_box (q := q) hh hM hv.2
                  have hmem : gridShiftV q h M (u, v, a, b) j.succ + c * gridShiftU q h M (u, v, a, b) 0 ∈ s := hv.1
                  rw [hunc.1, hunc.2.2.2 j] at hmem
                  simpa [d, add_assoc] using hmem
                exact (measure_mono hsub).trans (unifIoo_add_const_le hM hd_bd hs)
              · have hemp : { v : ℝ | (u, v, a, b) ∈ E ∩ unif4Box M } = ∅ := by
                  ext v; simp [unif4Box, ha]
                rw [hemp, measure_empty]; exact bot_le
          _ = ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₀) R₀) s := by
              rw [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₀) R₀) s := by
        rw [lintegral_const, measure_univ, mul_one]

/-- **2D Shear Domination (Row side):** for fixed `c` with `|c| ≤ K`, the pushforward of `unif4Measure M`
under `ω ↦ (b + c * u_{i+1}, v_{j+1} - b)` is dominated by
`(4 M)⁻¹ • (volume.restrict [-R₁, R₁] × volume.restrict [-R₂, R₂])`. -/
lemma unif4_shear_dom_row {q : ℕ} {h M K : ℝ} (hh : 0 < h) (hM : 0 < M) (hK : 0 < K)
    (i j : Fin (q + 2)) {c : ℝ} (hc : |c| ≤ K) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    let R₁ : ℝ := 1 + K * gridShiftBound q h M
    let R₂ : ℝ := M + ((q + 1 : ℕ) : ℝ) * h + 1
    unif4Measure M { ω | (gridShiftV q h M ω 0 + c * gridShiftU q h M ω i.succ,
      gridShiftV q h M ω j.succ - gridShiftV q h M ω 0) ∈ E } ≤
      ENNReal.ofReal (4 * M)⁻¹ *
        ((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) E := by
  have := isProbabilityMeasure_unifIoo_symm hM
  have := isProbabilityMeasure_unifIoo_symm (L := 1) zero_lt_one
  intro R₁ R₂
  let S : Set (ℝ × ℝ × ℝ × ℝ) := { ω | (gridShiftV q h M ω 0 + c * gridShiftU q h M ω i.succ,
    gridShiftV q h M ω j.succ - gridShiftV q h M ω 0) ∈ E }
  have hS_m : MeasurableSet S :=
    ((((measurable_pi_apply 0).comp (measurable_gridShiftV q h M)).add
        (measurable_const.mul ((measurable_pi_apply i.succ).comp (measurable_gridShiftU q h M)))).prodMk
      (((measurable_pi_apply j.succ).comp (measurable_gridShiftV q h M)).sub
        ((measurable_pi_apply 0).comp (measurable_gridShiftV q h M)))) hE
  have hbox_m : MeasurableSet (unif4Box M) := measurableSet_unif4Box M
  have hS_eq : unif4Measure M S = unif4Measure M (S ∩ unif4Box M) := by
    refine measure_congr ?_
    filter_upwards [unif4Measure_box_ae hM] with ω hω
    exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  rw [hS_eq]
  unfold unif4Measure
  rw [Measure.prod_apply (hS_m.inter hbox_m)]
  have hRHS_eq : ENNReal.ofReal (4 * M)⁻¹ *
        ((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) E =
      ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ t₁ in Icc (-R₁) R₁,
        ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₂) R₂) (Prod.mk t₁ ⁻¹' E) := by
    rw [Measure.prod_apply hE, lintegral_const_mul _ (measurable_measure_prodMk_left hE),
      ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    congr 2; field_simp; ring
  rw [hRHS_eq]
  calc ∫⁻ u, ((unifIooMeasure (-M) M).prod ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)))
        (Prod.mk u ⁻¹' (S ∩ unif4Box M)) ∂(unifIooMeasure (-M) M)
      ≤ ∫⁻ (_u : ℝ), (ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ t₁ in Icc (-R₁) R₁,
          ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₂) R₂) (Prod.mk t₁ ⁻¹' E))
          ∂(unifIooMeasure (-M) M) := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ Set.Ioo (-M) M
        · rw [Measure.prod_apply_symm (measurable_prodMk_left (hS_m.inter hbox_m))]
          let f_ab : ℝ × ℝ → ℝ≥0∞ := fun ab =>
            (unifIooMeasure (-M) M) { v | (u, v, ab) ∈ S ∩ unif4Box M }
          have hf_m : Measurable f_ab :=
            measurable_measure_prodMk_right (measurable_prodMk_left (hS_m.inter hbox_m))
          change ∫⁻ y, f_ab y ∂((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)) ≤ _
          rw [lintegral_prod _ hf_m.aemeasurable]
          calc ∫⁻ a, ∫⁻ b, f_ab (a, b) ∂(unifIooMeasure (-1) 1) ∂(unifIooMeasure (-1) 1)
              ≤ ∫⁻ (_a : ℝ), (ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ t₁ in Icc (-R₁) R₁,
                  ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₂) R₂) (Prod.mk t₁ ⁻¹' E))
                  ∂(unifIooMeasure (-1) 1) := by
                refine lintegral_mono fun a => ?_
                let d₁ : ℝ := c * (u + (i.val : ℝ) * h)
                have hd₁_bd : 1 + |d₁| ≤ R₁ := by
                  have hi_le : (i.val : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
                  have hih : (i.val : ℝ) * h ≤ ((q + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hi_le hh.le
                  have h1 : |u + (i.val : ℝ) * h| ≤ gridShiftBound q h M := by
                    rw [abs_le]; unfold gridShiftBound
                    constructor <;> linarith [hu.1, hu.2, show (0 : ℝ) ≤ (i.val : ℝ) * h by positivity]
                  dsimp [d₁, R₁]; rw [abs_mul]; linarith [mul_le_mul hc h1 (abs_nonneg _) hK.le]
                have hb_bd : ∀ b ∈ Set.Ioo (-1 : ℝ) 1,
                    f_ab (a, b) ≤ ENNReal.ofReal (2 * M)⁻¹ *
                      volume.restrict (Icc (-R₂) R₂) (Prod.mk (b + d₁) ⁻¹' E) := fun b hb => by
                  have hd₂_bd : M + |(j.val : ℝ) * h - b| ≤ R₂ := by
                    have hj_le : (j.val : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
                    have hjh : (j.val : ℝ) * h ≤ ((q + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hj_le hh.le
                    have h1 : |(j.val : ℝ) * h - b| ≤ ((q + 1 : ℕ) : ℝ) * h + 1 := by
                      rw [abs_le]; constructor <;> linarith [hb.1, hb.2, show (0 : ℝ) ≤ (j.val : ℝ) * h by positivity]
                    dsimp [R₂]; linarith
                  have hsub : { v : ℝ | (u, v, a, b) ∈ S ∩ unif4Box M } ⊆
                      { v : ℝ | v + ((j.val : ℝ) * h - b) ∈ Prod.mk (b + d₁) ⁻¹' E } := fun v hv => by
                    have hunc := gridShift_unclamped_of_mem_box (q := q) hh hM hv.2
                    have hmem : (gridShiftV q h M (u, v, a, b) 0 + c * gridShiftU q h M (u, v, a, b) i.succ,
                        gridShiftV q h M (u, v, a, b) j.succ - gridShiftV q h M (u, v, a, b) 0) ∈ E := hv.1
                    rw [hunc.2.1, hunc.2.2.1 i, hunc.2.2.2 j] at hmem
                    simpa [d₁, Set.mem_preimage, add_sub_assoc] using hmem
                  exact (measure_mono hsub).trans (unifIoo_add_const_le hM hd₂_bd (measurable_prodMk_left hE))
                rw [unifIooMeasure_of_lt (by norm_num : (-1 : ℝ) < 1), lintegral_smul_measure,
                  smul_eq_mul, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num]
                refine mul_le_mul_right ?_ _
                calc ∫⁻ b in Set.Ioo (-1 : ℝ) 1, f_ab (a, b)
                    ≤ ∫⁻ b in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (2 * M)⁻¹ *
                        volume.restrict (Icc (-R₂) R₂) (Prod.mk (b + d₁) ⁻¹' E) :=
                      setLIntegral_mono' measurableSet_Ioo hb_bd
                  _ ≤ ∫⁻ b in (fun x => x + d₁) ⁻¹' Icc (-R₁) R₁, ENNReal.ofReal (2 * M)⁻¹ *
                        volume.restrict (Icc (-R₂) R₂) (Prod.mk (b + d₁) ⁻¹' E) := by
                      refine lintegral_mono_set fun b hb => ?_
                      have hd1 := abs_le.mp (le_rfl : |d₁| ≤ |d₁|)
                      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
                  _ = ∫⁻ t₁ in Icc (-R₁) R₁, ENNReal.ofReal (2 * M)⁻¹ *
                        volume.restrict (Icc (-R₂) R₂) (Prod.mk t₁ ⁻¹' E) := by
                      let g : ℝ → ℝ≥0∞ := fun t₁ => ENNReal.ofReal (2 * M)⁻¹ *
                        volume.restrict (Icc (-R₂) R₂) (Prod.mk t₁ ⁻¹' E)
                      have hg_m : Measurable g :=
                        measurable_const.mul (measurable_measure_prodMk_left hE)
                      have hadd_m : Measurable (fun b : ℝ => b + d₁) := measurable_id.add measurable_const
                      have hmp : MeasurePreserving (fun b : ℝ => b + d₁) volume volume :=
                        measurePreserving_add_right volume d₁
                      exact (setLIntegral_map measurableSet_Icc hg_m hadd_m).symm.trans (by rw [hmp.map_eq])
            _ = ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ t₁ in Icc (-R₁) R₁,
                  ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₂) R₂) (Prod.mk t₁ ⁻¹' E) := by
                rw [lintegral_const, measure_univ, mul_one]
        · have hemp : Prod.mk u ⁻¹' (S ∩ unif4Box M) = ∅ := by ext x; simp [unif4Box, hu]
          rw [hemp, measure_empty]; exact bot_le
    _ = ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ t₁ in Icc (-R₁) R₁,
          ENNReal.ofReal (2 * M)⁻¹ * volume.restrict (Icc (-R₂) R₂) (Prod.mk t₁ ⁻¹' E) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- **2D Shear Domination (Column side):** the pushforward of `unif4Measure M` under
`ω ↦ (a + v_{j+1}, u_{i+1} - a)` is dominated by
`(4 M)⁻¹ • (volume.restrict [-R₁, R₁] × volume.restrict [-R₂, R₂])`. -/
lemma unif4_shear_dom_col {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M)
    (i j : Fin (q + 2)) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    let R₁ : ℝ := 1 + 1 * gridShiftBound q h M
    let R₂ : ℝ := M + ((q + 1 : ℕ) : ℝ) * h + 1
    unif4Measure M { ω | (gridShiftU q h M ω 0 + gridShiftV q h M ω j.succ,
      gridShiftU q h M ω i.succ - gridShiftU q h M ω 0) ∈ E } ≤
      ENNReal.ofReal (4 * M)⁻¹ *
        ((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) E := by
  have := isProbabilityMeasure_unifIoo_symm hM
  have := isProbabilityMeasure_unifIoo_symm (L := 1) zero_lt_one
  intro R₁ R₂
  let sw : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) := fun ω => (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
  have hsw_m : Measurable sw :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hsw_pres : (unif4Measure M).map sw = unif4Measure M := by
    have h1 : MeasurePreserving Prod.swap
        ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1))
        ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)) := Measure.measurePreserving_swap
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hsw_m hA]
    unfold unif4Measure
    rw [Measure.prod_apply (hsw_m hA), Measure.prod_apply hA]
    have hinner : ∀ u v : ℝ,
        ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)) (Prod.mk v ⁻¹' (Prod.mk u ⁻¹' (sw ⁻¹' A))) =
        ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)) (Prod.mk u ⁻¹' (Prod.mk v ⁻¹' A)) := fun u v => by
      have hmA : MeasurableSet (Prod.mk u ⁻¹' (Prod.mk v ⁻¹' A)) :=
        measurable_prodMk_left (measurable_prodMk_left hA)
      have hset : Prod.mk v ⁻¹' (Prod.mk u ⁻¹' (sw ⁻¹' A)) = Prod.swap ⁻¹' (Prod.mk u ⁻¹' (Prod.mk v ⁻¹' A)) := by
        ext ⟨a, b⟩; rfl
      rw [hset, ← Measure.map_apply measurable_swap hmA, h1.map_eq]
    have hstep : ∀ u : ℝ,
        ((unifIooMeasure (-M) M).prod ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)))
          (Prod.mk u ⁻¹' (sw ⁻¹' A)) =
        ∫⁻ v, ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1))
          (Prod.mk u ⁻¹' (Prod.mk v ⁻¹' A)) ∂(unifIooMeasure (-M) M) := fun u => by
      rw [Measure.prod_apply (measurable_prodMk_left (hsw_m hA))]
      exact lintegral_congr fun v => hinner u v
    simp_rw [hstep]
    let f_uv : ℝ → ℝ → ℝ≥0∞ := fun u v =>
      ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1)) (Prod.mk u ⁻¹' (Prod.mk v ⁻¹' A))
    have hfg_m : Measurable (Function.uncurry f_uv) := by
      have hre : Function.uncurry f_uv =
          (fun p : ℝ × ℝ => ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1))
            (Prod.mk p ⁻¹' ((fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.2, q.1.1, q.2)) ⁻¹' A))) := rfl
      rw [hre]
      refine measurable_measure_prodMk_left ?_
      exact ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hA
    change ∫⁻ u, ∫⁻ v, f_uv u v ∂(unifIooMeasure (-M) M) ∂(unifIooMeasure (-M) M) = _
    rw [lintegral_lintegral_swap hfg_m.aemeasurable]
    refine lintegral_congr fun v => ?_
    exact (Measure.prod_apply (measurable_prodMk_left hA)).symm
  let S_col : Set (ℝ × ℝ × ℝ × ℝ) := { ω | (gridShiftU q h M ω 0 + gridShiftV q h M ω j.succ,
    gridShiftU q h M ω i.succ - gridShiftU q h M ω 0) ∈ E }
  have hScol_m : MeasurableSet S_col :=
    ((((measurable_pi_apply 0).comp (measurable_gridShiftU q h M)).add
        ((measurable_pi_apply j.succ).comp (measurable_gridShiftV q h M))).prodMk
      (((measurable_pi_apply i.succ).comp (measurable_gridShiftU q h M)).sub
        ((measurable_pi_apply 0).comp (measurable_gridShiftU q h M)))) hE
  have hpre : sw ⁻¹' S_col = { ω | (gridShiftV q h M ω 0 + 1 * gridShiftU q h M ω j.succ,
      gridShiftV q h M ω i.succ - gridShiftV q h M ω 0) ∈ E } := by
    ext ω; simp [sw, S_col, gridShiftU, gridShiftV]
  rw [← hsw_pres, Measure.map_apply hsw_m hScol_m, hpre]
  exact unif4_shear_dom_row (q := q) (K := 1) hh hM zero_lt_one j i (c := 1) (by simp) hE

/-- Lebesgue null sets have `unif4Measure M`-measure `0` under `v_j + c * u_i`. -/
lemma unif4_null_of_volume_null_v_add_mul_u {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M)
    (i j : Fin (q + 2)) (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hvol : volume s = 0) :
    unif4Measure M { ω | gridShiftV q h M ω j.succ + c * gridShiftU q h M ω i.succ ∈ s } = 0 := by
  have := isProbabilityMeasure_unifIoo_symm hM
  have := isProbabilityMeasure_unifIoo_symm (L := 1) zero_lt_one
  let E : Set (ℝ × ℝ × ℝ × ℝ) := { ω | gridShiftV q h M ω j.succ + c * gridShiftU q h M ω i.succ ∈ s }
  have hE_m : MeasurableSet E :=
    (((measurable_pi_apply j.succ).comp (measurable_gridShiftV q h M)).add
      (measurable_const.mul ((measurable_pi_apply i.succ).comp (measurable_gridShiftU q h M)))) hs
  have hbox_m : MeasurableSet (unif4Box M) := measurableSet_unif4Box M
  have hE_eq : unif4Measure M E = unif4Measure M (E ∩ unif4Box M) := by
    refine measure_congr ?_
    filter_upwards [unif4Measure_box_ae hM] with ω hω
    exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  rw [hE_eq]
  unfold unif4Measure
  rw [Measure.prod_apply (hE_m.inter hbox_m)]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hE_m.inter hbox_m))).mpr
    (Eventually.of_forall fun u => ?_)
  dsimp only [Pi.zero_apply]
  rw [Measure.prod_apply_symm (measurable_prodMk_left (hE_m.inter hbox_m))]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right (measurable_prodMk_left (hE_m.inter hbox_m)))).mpr
    (Eventually.of_forall fun ⟨a, b⟩ => ?_)
  dsimp only [Pi.zero_apply]
  let d : ℝ := (j.val : ℝ) * h + c * (u + (i.val : ℝ) * h)
  have hsub : { v : ℝ | (u, v, a, b) ∈ E ∩ unif4Box M } ⊆ { v : ℝ | v + d ∈ s } := fun v hv => by
    have hunc := gridShift_unclamped_of_mem_box (q := q) hh hM hv.2
    have hmem : gridShiftV q h M (u, v, a, b) j.succ + c * gridShiftU q h M (u, v, a, b) i.succ ∈ s := hv.1
    rw [hunc.2.2.1 i, hunc.2.2.2 j] at hmem
    simpa [d, add_assoc] using hmem
  have hle := (measure_mono hsub).trans (unifIoo_add_const_le hM (R := M + |d|) le_rfl hs)
  have hres0 : volume.restrict (Icc (-(M + |d|)) (M + |d|)) s = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hvol)) bot_le
  rw [hres0, mul_zero] at hle
  exact le_antisymm hle bot_le

end SmallParameterStandardMap.R27.Step7
