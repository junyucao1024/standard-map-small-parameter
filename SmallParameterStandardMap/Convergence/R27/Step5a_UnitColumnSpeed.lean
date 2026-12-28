module

public import SmallParameterStandardMap.Convergence.R27.Step5a1_DetDerivs
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# R27 Step 5a (`R25` Part 2b): Unit Column Speed and Zero Column Scale Derivative

Formalizes `R25` Proof L142–152:
1. `ae_col_F_dot_sub_F_dag_lagrange_zero`: differentiates the first `ae_elim_row_tuple` equation
   along simultaneous column cutoffs via `ae_ann_pos_and_neBot`, `tendsto_F_val_arg_secant`, and
   `tendsto_F_val_part_secant`, then subtracts the second equation (`L142–146`).
2. `ae_col_F_dot_sub_F_dag_eq_poly`: Fubini + `eq_interpolate_of_lagrangeWeights_snoc_zero` yields
   a degree-`≤ q` polynomial `Q` with `P_col.F_dot (h, b) s - C₂.F_dag b.2 s = Q.eval s` a.e.
   on `Ioo (a₁ h) (b₁ h)` (`L146–147`).
3. `unit_column_speed_of_poly_diff` & `ae_unit_column_speed`: subtracts the two determinant
   derivative formulas, applies `C₂.rigidity_test` and `analyticOnNhd_eq_zero_of_eq_zero_on_sub_Ioo`,
   and concludes `P_col.k_dot (h, b) = 0` and `∀ x ∈ [-R, R], P_col.Γ_dot (h, b) x = C₂.Y_R b.2 x`
   (`L65–67`, `L148–152`).
-/

namespace SmallParameterStandardMap.R27.Step5

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset Polynomial
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3 SmallParameterStandardMap.R27.Step4

/-! ## 1. Differentiating the eliminated row-tuple identity along simultaneous cutoffs (`L142–146`) -/

private lemma ae_fst_mem_Ioo_unif {α : Type*} [MeasurableSpace α] {ν : Measure (ℝ × α)}
    {a b : ℝ} (hab : a < b) (hunif : ν.map Prod.fst = unifIooMeasure a b) :
    ∀ᵐ r ∂ν, r.1 ∈ Ioo a b := by
  rw [ae_iff]; change ν (Prod.fst ⁻¹' (Ioo a b)ᶜ) = 0
  rw [← Measure.map_apply measurable_fst measurableSet_Ioo.compl, hunif, unifIooMeasure_of_lt hab]
  simp

/-- On a fixed fiber `h`, differentiating the eliminated row-tuple identity along simultaneous
cutoffs and subtracting the second identity gives `∑ i, a_i * (F_dot - F_dag) = 0` a.s. -/
lemma ae_col_F_dot_sub_F_dag_lagrange_zero
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} {q : ℕ}
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    {a₁ b₁ a₂ b₂ : H → ℝ} (P_col : R25PartSystem H R α₂ C₂ a₂ b₂) {h : H}
    (ha₁_lo : -R ≤ a₁ h) (hab₁ : a₁ h < b₁ h) (hb₁_hi : b₁ h ≤ R)
    (ha₂_lo : -R ≤ a₂ h) (hab₂ : a₂ h < b₂ h) (hb₂_hi : b₂ h ≤ R)
    (hκ₁_unif : (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h))
    (hκ₂_unif : (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h))
    (hgm₁ : ∀ᵐ r ∂(κ₁ h), r.2 ∈ C₁.GoodMark)
    (hcol_exh : ∀ᵐ b ∂(κ₂ h), ∃ p : ℕ, (h, b) ∈ P_col.Part p)
    (hcol_der : ∀ᵐ b ∂(κ₂ h), P_col.HasPartDerivsAt h b)
    (helim : ∀ᵐ rs ∂(Measure.pi fun _ : Fin (q + 2) => κ₁ h),
      Function.Injective (fun i : Fin (q + 2) => (rs i).1) ∧
      ∃ P : Polynomial ℝ, P.natDegree ≤ q ∧
        ∀ᵐ b ∂(κ₂ h),
          (∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rs l).1) i *
            (C₁.F_val (rs i).2 b.1 - C₂.F_val b.2 (rs i).1) = P.eval b.1) ∧
          (∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rs l).1) i *
            (C₁.F_dag (rs i).2 b.1 - C₂.F_dag b.2 (rs i).1) = (Polynomial.derivative P).eval b.1)) :
    ∀ᵐ rs ∂(Measure.pi fun _ : Fin (q + 2) => κ₁ h), ∀ᵐ b ∂(κ₂ h),
      ∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rs l).1) i *
        (P_col.F_dot (h, b) (rs i).1 - C₂.F_dag b.2 (rs i).1) = 0 := by
  have hgm₂ : ∀ᵐ b ∂(κ₂ h), b.2 ∈ C₂.GoodMark :=
    hcol_exh.mono fun b ⟨_, hp⟩ => (P_col.part_mem hp).1
  -- Fubini: for `κ₁ h`-a.e. `r`, for `κ₂ h`-a.e. `b`, `(b.2, r.1) ∈ C₂.GoodEval`
  have hae_ge2_one : ∀ᵐ r ∂(κ₁ h), ∀ᵐ b ∂(κ₂ h), (b.2, r.1) ∈ C₂.GoodEval := by
    let Bad2 : Set ((ℝ × α₁) × (ℝ × α₂)) :=
      { rb | rb.2.2 ∈ C₂.GoodMark ∧ rb.1.1 ∈ Icc (-R) R ∧ (rb.2.2, rb.1.1) ∉ C₂.GoodEval }
    have hBad2_m : MeasurableSet Bad2 :=
      ((measurable_snd.comp measurable_snd) C₂.meas_goodMark).inter <|
        ((measurable_fst.comp measurable_fst) measurableSet_Icc).inter <|
        (((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))
          C₂.meas_goodEval.compl)
    have hBad2_null : ((κ₁ h).prod (κ₂ h)) Bad2 = 0 := by
      rw [Measure.prod_apply_symm hBad2_m,
        lintegral_eq_zero_iff (measurable_measure_prodMk_right hBad2_m)]
      refine Eventually.of_forall fun b => ?_
      change (κ₁ h) ((fun r => (r, b)) ⁻¹' Bad2) = 0
      by_cases hb : b.2 ∈ C₂.GoodMark
      · have hS : MeasurableSet { s ∈ Icc (-R) R | (b.2, s) ∉ C₂.GoodEval } :=
          measurableSet_Icc.inter ((measurable_const.prodMk measurable_id) C₂.meas_goodEval.compl)
        have hsec : (fun r => (r, b)) ⁻¹' Bad2 =
            Prod.fst ⁻¹' { s ∈ Icc (-R) R | (b.2, s) ∉ C₂.GoodEval } := by ext r; simp [Bad2, hb]
        rw [hsec, ← Measure.map_apply measurable_fst hS, hκ₁_unif]
        refine unifIooMeasure_null_of_volume_null hab₁
          (measure_mono_null (fun s ⟨h1, h2⟩ => ?_) (ae_iff.mp (C₂.ae_goodEval b.2 hb)))
        exact fun h3 => h2 (h3 h1)
      · have hsec : (fun r => (r, b)) ⁻¹' Bad2 = ∅ := by ext r; simp [Bad2, hb]
        simp [hsec]
    rw [Measure.prod_apply hBad2_m,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad2_m)] at hBad2_null
    change ∀ᵐ r ∂(κ₁ h), (κ₂ h) (Prod.mk r ⁻¹' Bad2) = 0 at hBad2_null
    filter_upwards [ae_fst_mem_Ioo_unif hab₁ hκ₁_unif, hBad2_null] with r hr_Ioo hr_null
    have hr_Icc : r.1 ∈ Icc (-R) R := ⟨by linarith [hr_Ioo.1], by linarith [hr_Ioo.2]⟩
    have hae_nb : ∀ᵐ b ∂(κ₂ h), (r, b) ∉ Bad2 := by
      rw [ae_iff]; convert hr_null using 2; ext b; simp
    filter_upwards [hgm₂, hae_nb] with b hb_gm hnb
    by_contra hnot; exact hnb ⟨hb_gm, hr_Icc, hnot⟩
  have hae_r_good : ∀ᵐ r ∂(κ₁ h),
      r.2 ∈ C₁.GoodMark ∧ r.1 ∈ Ioo (a₁ h) (b₁ h) ∧ ∀ᵐ b ∂(κ₂ h), (b.2, r.1) ∈ C₂.GoodEval :=
    hgm₁.and ((ae_fst_mem_Ioo_unif hab₁ hκ₁_unif).and hae_ge2_one)
  have hae_rs_good : ∀ᵐ rs ∂(Measure.pi fun _ : Fin (q + 2) => κ₁ h), ∀ i : Fin (q + 2),
      (rs i).2 ∈ C₁.GoodMark ∧ (rs i).1 ∈ Ioo (a₁ h) (b₁ h) ∧
        ∀ᵐ b ∂(κ₂ h), (b.2, (rs i).1) ∈ C₂.GoodEval := by
    refine ae_all_iff.mpr fun i => ?_
    exact (measurePreserving_eval (fun _ : Fin (q + 2) => κ₁ h) i).quasiMeasurePreserving.ae
      hae_r_good
  filter_upwards [hae_rs_good, helim] with rs hrs_good ⟨_, P, _, hP_ae⟩
  let a_w : Fin (q + 2) → ℝ := lagrangeWeights q (fun l => (rs l).1)
  let E_good : ℕ × ℕ → Set (ℝ × α₂) := fun ⟨p, M⟩ =>
    { b | (h, b) ∈ P_col.Part p ∧ P_col.HasPartDerivsAt h b ∧
      (∀ i : Fin (q + 2), (b.2, (rs i).1) ∈ C₂.GoodEval ∧ C₂.m_cut b.2 (rs i).1 ≤ M) ∧
      (∀ i : Fin (q + 2), ((rs i).2, b.1) ∈ C₁.GoodEval ∧ C₁.m_cut (rs i).2 b.1 ≤ M) ∧
      (∑ i : Fin (q + 2), a_w i * (C₁.F_val (rs i).2 b.1 - C₂.F_val b.2 (rs i).1) = P.eval b.1) ∧
      (∑ i : Fin (q + 2), a_w i * (C₁.F_dag (rs i).2 b.1 - C₂.F_dag b.2 (rs i).1) =
        (Polynomial.derivative P).eval b.1) }
  have hae_ge1 : ∀ᵐ b ∂(κ₂ h), ∀ i : Fin (q + 2), ((rs i).2, b.1) ∈ C₁.GoodEval := by
    refine ae_all_iff.mpr fun i => ?_
    have h1 := ae_unifIoo_of_ae_volume hab₂ hκ₂_unif (C₁.ae_goodEval (rs i).2 (hrs_good i).1)
    filter_upwards [ae_fst_mem_Ioo_unif hab₂ hκ₂_unif, h1] with b hb_Ioo hge
    exact hge ⟨by linarith [hb_Ioo.1], by linarith [hb_Ioo.2]⟩
  have hae_ge2 : ∀ᵐ b ∂(κ₂ h), ∀ i : Fin (q + 2), (b.2, (rs i).1) ∈ C₂.GoodEval :=
    ae_all_iff.mpr fun i => (hrs_good i).2.2
  have hae_ann : ∀ᵐ b ∂(κ₂ h), ∀ pM : ℕ × ℕ, b ∈ E_good pM →
      (𝓝[(Prod.fst '' E_good pM) \ {b.1}] b.1).NeBot :=
    ae_all_iff.mpr fun pM =>
      (ae_ann_pos_and_neBot hab₂ hκ₂_unif (E_good pM)).mono fun b hb hmem => (hb hmem).2
  filter_upwards [hcol_exh, hcol_der, hae_ge1, hae_ge2, hP_ae, hae_ann]
    with b₀ ⟨p, hb₀_part⟩ hb₀_der hb₀_ge1 hb₀_ge2 hb₀_P hb₀_ann
  let M : ℕ := Finset.univ.sup fun i : Fin (q + 2) =>
    max (C₂.m_cut b₀.2 (rs i).1) (C₁.m_cut (rs i).2 b₀.1)
  have hb₀_E : b₀ ∈ E_good (p, M) := by
    refine ⟨hb₀_part, hb₀_der, fun i => ⟨hb₀_ge2 i, ?_⟩, fun i => ⟨hb₀_ge1 i, ?_⟩, hb₀_P.1, hb₀_P.2⟩
    · exact (le_max_left _ _).trans
        (Finset.le_sup (f := fun j : Fin (q + 2) => max (C₂.m_cut b₀.2 (rs j).1)
          (C₁.m_cut (rs j).2 b₀.1)) (Finset.mem_univ i))
    · exact (le_max_right _ _).trans
        (Finset.le_sup (f := fun j : Fin (q + 2) => max (C₂.m_cut b₀.2 (rs j).1)
          (C₁.m_cut (rs j).2 b₀.1)) (Finset.mem_univ i))
  have hneBot := hb₀_ann (p, M) hb₀_E
  have hex_seq : ∀ n : ℕ, ∃ b' ∈ E_good (p, M), b'.1 ≠ b₀.1 ∧ |b'.1 - b₀.1| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hmem : Metric.ball b₀.1 (1 / ((n : ℝ) + 1)) ∩ ((Prod.fst '' E_good (p, M)) \ {b₀.1}) ∈
        𝓝[(Prod.fst '' E_good (p, M)) \ {b₀.1}] b₀.1 :=
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds b₀.1 (by positivity)))
        self_mem_nhdsWithin
    obtain ⟨t', ht'_ball, ⟨b', hb'_E, rfl⟩, ht'_ne⟩ := hneBot.nonempty_of_mem hmem
    exact ⟨b', hb'_E, Set.mem_compl_singleton_iff.mp ht'_ne, by simpa [Real.dist_eq] using ht'_ball⟩
  choose b_seq hb_seq_E hb_seq_ne hb_seq_dist using hex_seq
  have hb_tend : Tendsto (fun n => (b_seq n).1) atTop (𝓝 b₀.1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq]
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
    have h2 : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ hε).mp h1; linarith
    exact lt_trans (hb_seq_dist n) h2
  have hb₀_Icc : b₀.1 ∈ Icc (-R) R := by
    have h1 := (P_col.part_mem hb₀_part).2.1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hLHS_tend : Tendsto
      (fun n => ∑ i : Fin (q + 2), a_w i *
        ((C₁.F_val (rs i).2 (b_seq n).1 - C₁.F_val (rs i).2 b₀.1) / ((b_seq n).1 - b₀.1) -
          (C₂.F_val (b_seq n).2 (rs i).1 - C₂.F_val b₀.2 (rs i).1) / ((b_seq n).1 - b₀.1)))
      atTop
      (𝓝 (∑ i : Fin (q + 2), a_w i * (C₁.F_dag (rs i).2 b₀.1 - P_col.F_dot (h, b₀) (rs i).1))) := by
    refine tendsto_finsetSum Finset.univ fun i _ => tendsto_const_nhds.mul ?_
    have hs_i : (rs i).1 ∈ Icc (-R) R :=
      ⟨by linarith [(hrs_good i).2.1.1], by linarith [(hrs_good i).2.1.2]⟩
    have h1 := tendsto_F_val_arg_secant C₁ (hrs_good i).1 (hb₀_E.2.2.2.1 i).1 hb₀_Icc
      (hb₀_E.2.2.2.1 i).2 (x_seq := fun n => (b_seq n).1)
      (fun n => by
        have hIoo := (P_col.part_mem (hb_seq_E n).1).2.1
        exact ⟨⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩,
          ((hb_seq_E n).2.2.2.1 i).1, ((hb_seq_E n).2.2.2.1 i).2, hb_seq_ne n⟩) hb_tend
    have h2 := tendsto_F_val_part_secant P_col hb₀_part hb₀_der hs_i (hb₀_E.2.2.1 i).1
      (hb₀_E.2.2.1 i).2 (b_seq := b_seq)
      (fun n => ⟨(hb_seq_E n).1, ((hb_seq_E n).2.2.1 i).1, ((hb_seq_E n).2.2.1 i).2, hb_seq_ne n⟩)
      hb_tend
    exact h1.sub h2
  have hRHS_tend : Tendsto (fun n => (P.eval (b_seq n).1 - P.eval b₀.1) / ((b_seq n).1 - b₀.1))
      atTop (𝓝 ((Polynomial.derivative P).eval b₀.1)) :=
    tendsto_poly_eval_secant P hb_seq_ne hb_tend
  have hLHS_eq_RHS : Tendsto (fun n => (P.eval (b_seq n).1 - P.eval b₀.1) / ((b_seq n).1 - b₀.1))
      atTop
      (𝓝 (∑ i : Fin (q + 2), a_w i * (C₁.F_dag (rs i).2 b₀.1 - P_col.F_dot (h, b₀) (rs i).1))) := by
    refine hLHS_tend.congr fun n => ?_
    rw [← (hb_seq_E n).2.2.2.2.1, ← hb₀_E.2.2.2.2.1, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [div_eq_mul_inv]; ring
  have heq_P' : ∑ i : Fin (q + 2), a_w i * (C₁.F_dag (rs i).2 b₀.1 - P_col.F_dot (h, b₀) (rs i).1) =
      (Polynomial.derivative P).eval b₀.1 :=
    tendsto_nhds_unique hLHS_eq_RHS hRHS_tend
  have hsub0 : (∑ i : Fin (q + 2), a_w i * (C₁.F_dag (rs i).2 b₀.1 - C₂.F_dag b₀.2 (rs i).1)) -
      (∑ i : Fin (q + 2), a_w i * (C₁.F_dag (rs i).2 b₀.1 - P_col.F_dot (h, b₀) (rs i).1)) = 0 := by
    rw [hb₀_P.2, heq_P', sub_self]
  rw [← Finset.sum_sub_distrib] at hsub0
  refine hsub0.symm ▸ (Finset.sum_congr rfl fun i _ => by ring).symm

/-! ## 2. Polynomial identification of `F_dot - F_dag` on `Ioo (a₁ h) (b₁ h)` (`L146–147`) -/

/-- From `∑ i, a_i * (F_dot - F_dag) = 0` a.s., Fubini and Lagrange interpolation show that for
`(κ₂ h)`-a.e. column `b`, `P_col.F_dot (h, b) - C₂.F_dag b.2` agrees with a degree-`≤ q` polynomial
Lebesgue-a.e. on `Ioo (a₁ h) (b₁ h)`. -/
lemma ae_col_F_dot_sub_F_dag_eq_poly
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} {q : ℕ}
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₂ : R25ChartSystem R α₂)
    {a₁ b₁ a₂ b₂ : H → ℝ} (P_col : R25PartSystem H R α₂ C₂ a₂ b₂) {h : H}
    (hab₁ : a₁ h < b₁ h)
    (hκ₁_unif : (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h))
    (hlag : ∀ᵐ rs ∂(Measure.pi fun _ : Fin (q + 2) => κ₁ h), ∀ᵐ b ∂(κ₂ h),
      ∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rs l).1) i *
        (P_col.F_dot (h, b) (rs i).1 - C₂.F_dag b.2 (rs i).1) = 0) :
    ∀ᵐ b ∂(κ₂ h), ∃ Q : Polynomial ℝ, Q.natDegree ≤ q ∧
      volume { s ∈ Ioo (a₁ h) (b₁ h) | P_col.F_dot (h, b) s - C₂.F_dag b.2 s ≠ Q.eval s } = 0 := by
  let μs : Measure ℝ := unifIooMeasure (a₁ h) (b₁ h)
  let πs : Measure (Fin (q + 2) → ℝ) := Measure.pi fun _ : Fin (q + 2) => μs
  let Z_set : Set ((Fin (q + 2) → ℝ) × (ℝ × α₂)) :=
    { sb | ∑ i : Fin (q + 2), lagrangeWeights q sb.1 i *
      (P_col.F_dot (h, sb.2) (sb.1 i) - C₂.F_dag sb.2.2 (sb.1 i)) = 0 }
  have hZ_meas : MeasurableSet Z_set := by
    let X := (Fin (q + 2) → ℝ) × (ℝ × α₂)
    have hsum_m : Measurable (fun sb : X =>
        ∑ i : Fin (q + 2), lagrangeWeights q sb.1 i *
          (P_col.F_dot (h, sb.2) (sb.1 i) - C₂.F_dag sb.2.2 (sb.1 i))) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_lagrangeWeights q (fun l => (measurable_pi_apply l).comp measurable_fst) i).mul
          (((measurable_F_dot P_col).comp
              ((measurable_const.prodMk measurable_snd).prodMk
                ((measurable_pi_apply i).comp measurable_fst))).sub
            ((measurable_F_dag C₂).comp
              ((measurable_snd.comp measurable_snd).prodMk
                ((measurable_pi_apply i).comp measurable_fst))))
    exact measurableSet_eq_fun hsum_m measurable_const
  let projPos : (Fin (q + 2) → ℝ × α₁) → (Fin (q + 2) → ℝ) := fun rs i => (rs i).1
  have hproj_m : Measurable projPos :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hmap_pi : (Measure.pi fun _ : Fin (q + 2) => κ₁ h).map projPos = πs := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin (q + 2) => κ₁ h)
      (f := fun _ : Fin (q + 2) => (Prod.fst : ℝ × α₁ → ℝ))
      (fun _ => measurable_fst.aemeasurable)
    simpa [projPos, πs, μs, hκ₁_unif] using h1
  have hprod0 : (πs.prod (κ₂ h)) Z_setᶜ = 0 := by
    have hprod_rs : ((Measure.pi fun _ : Fin (q + 2) => κ₁ h).prod (κ₂ h))
        ((Prod.map projPos id) ⁻¹' Z_setᶜ) = 0 := by
      have hm_pre : MeasurableSet ((Prod.map projPos id) ⁻¹' Z_setᶜ) :=
        (hproj_m.prodMap measurable_id) hZ_meas.compl
      rw [Measure.prod_apply hm_pre,
        lintegral_eq_zero_iff (measurable_measure_prodMk_left hm_pre)]
      change ∀ᵐ rs ∂(Measure.pi fun _ : Fin (q + 2) => κ₁ h),
        (κ₂ h) (Prod.mk rs ⁻¹' (Prod.map projPos id ⁻¹' Z_setᶜ)) = 0
      filter_upwards [hlag] with rs hrs
      exact ae_iff.mp hrs
    have hmap_prod : ((Measure.pi fun _ : Fin (q + 2) => κ₁ h).prod (κ₂ h)).map
        (Prod.map projPos id) = πs.prod (κ₂ h) := by
      rw [← Measure.map_prod_map _ _ hproj_m measurable_id, hmap_pi, Measure.map_id]
    rw [← hmap_prod, Measure.map_apply (hproj_m.prodMap measurable_id) hZ_meas.compl]
    exact hprod_rs
  rw [Measure.prod_apply_symm hZ_meas.compl,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hZ_meas.compl)] at hprod0
  change ∀ᵐ b ∂(κ₂ h), πs ((fun s => (s, b)) ⁻¹' Z_setᶜ) = 0 at hprod0
  -- Pairwise distinctness of `Fin (q + 1)` nodes under `Measure.pi (fun _ => μs)`
  have hatom_s : ∀ x : ℝ, μs {x} = 0 := fun x =>
    unifIooMeasure_null_of_volume_null hab₁ Real.volume_singleton
  have hinj_s0 : ∀ᵐ s₀ : Fin (q + 1) → ℝ ∂(Measure.pi fun _ : Fin (q + 1) => μs),
      Function.Injective s₀ := by
    have h1 := ae_injective_fst_of_pi (μ := μs.prod (Measure.dirac ()))
      (fun x => by
        have hpre : (Prod.fst : ℝ × Unit → ℝ) ⁻¹' {x} = {x} ×ˢ Set.univ := by ext; simp
        rw [hpre, Measure.prod_prod, hatom_s x, zero_mul]) (q + 1)
    have hmp : MeasurePreserving (fun p : Fin (q + 1) → ℝ × Unit => fun i => (p i).1)
        (Measure.pi fun _ : Fin (q + 1) => μs.prod (Measure.dirac ()))
        (Measure.pi fun _ : Fin (q + 1) => μs) := by
      refine ⟨Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i), ?_⟩
      have hmap := Measure.pi_map_pi (μ := fun _ : Fin (q + 1) => μs.prod (Measure.dirac ()))
        (f := fun _ : Fin (q + 1) => (Prod.fst : ℝ × Unit → ℝ))
        (fun _ => measurable_fst.aemeasurable)
      have hfst : (μs.prod (Measure.dirac ())).map Prod.fst = μs := by simp
      simpa [hfst] using hmap
    rw [← hmp.map_eq]
    have hm_set : MeasurableSet { s : Fin (q + 1) → ℝ | Function.Injective s } := by
      have heq : { s : Fin (q + 1) → ℝ | Function.Injective s } =
          ⋂ (i : Fin (q + 1)) (j : Fin (q + 1)) (_ : i ≠ j), { s | s i ≠ s j } := by
        ext s; simp only [Set.mem_iInter, ne_eq]
        exact ⟨fun h i j hij heq => hij (h heq),
          fun h i j heq => by_contra fun hij => h i j hij heq⟩
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    rw [ae_iff]
    change (Measure.map (fun p : Fin (q + 1) → ℝ × Unit => fun i => (p i).1) _)
      { s : Fin (q + 1) → ℝ | Function.Injective s }ᶜ = 0
    rw [Measure.map_apply hmp.measurable hm_set.compl]
    exact ae_iff.mp h1
  filter_upwards [hprod0] with b hb0
  let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 2) => ℝ) (Fin.last (q + 1))
  have hmp_last := measurePreserving_piFinSuccAbove (fun _ : Fin (q + 2) => μs) (Fin.last (q + 1))
  let T_b : Set (ℝ × (Fin (q + 1) → ℝ)) := { xs | (e_last.symm xs, b) ∉ Z_set }
  have hTb_meas : MeasurableSet T_b :=
    (e_last.symm.measurable.prodMk measurable_const) hZ_meas.compl
  have hprod_b : (μs.prod (Measure.pi fun _ : Fin (q + 1) => μs)) T_b = 0 := by
    rw [← hmp_last.map_eq, Measure.map_apply e_last.measurable hTb_meas]
    have hpre : e_last ⁻¹' T_b = (fun s => (s, b)) ⁻¹' Z_setᶜ := by ext s; simp [T_b]
    rw [hpre]; exact hb0
  rw [Measure.prod_apply_symm hTb_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hTb_meas)] at hprod_b
  change ∀ᵐ s₀ ∂(Measure.pi fun _ : Fin (q + 1) => μs), μs ((fun x => (x, s₀)) ⁻¹' T_b) = 0 at hprod_b
  obtain ⟨s₀, hs₀_inj, hs₀_null⟩ := (hinj_s0.and hprod_b).exists
  let g : ℝ → ℝ := fun s => P_col.F_dot (h, b) s - C₂.F_dag b.2 s
  let Q : Polynomial ℝ := Lagrange.interpolate Finset.univ s₀ (fun k => g (s₀ k))
  refine ⟨Q, natDegree_interpolate_le_uncond _ _, ?_⟩
  let BadX : Set ℝ := { s ∈ Ioo (a₁ h) (b₁ h) | g s ≠ Q.eval s }
  have hBadX_meas : MeasurableSet BadX :=
    measurableSet_Ioo.inter (measurableSet_eq_fun
      (((measurable_F_dot P_col).comp (measurable_const.prodMk measurable_id)).sub
        ((measurable_F_dag C₂).comp (measurable_const.prodMk measurable_id)))
      Q.continuous.measurable).compl
  have hsub : BadX ⊆ ((fun x => (x, s₀)) ⁻¹' T_b) ∪ ⋃ k : Fin (q + 1), {s₀ k} := by
    intro x ⟨_, hneq⟩
    by_cases hhit : ∃ k : Fin (q + 1), x = s₀ k
    · rcases hhit with ⟨k, rfl⟩; exact Or.inr (Set.mem_iUnion.mpr ⟨k, rfl⟩)
    · refine Or.inl ?_
      push Not at hhit
      intro hmemZ
      have heq_snoc : e_last.symm (x, s₀) = Fin.snoc (α := fun _ => ℝ) s₀ x := by
        ext i; simp [e_last, MeasurableEquiv.piFinSuccAbove]
      have hsum0 : ∑ i : Fin (q + 2), lagrangeWeights q (Fin.snoc (α := fun _ => ℝ) s₀ x) i *
          g (Fin.snoc (α := fun _ => ℝ) s₀ x i) = 0 := by
        simpa [Z_set, g, heq_snoc] using hmemZ
      exact hneq (eq_interpolate_of_lagrangeWeights_snoc_zero hs₀_inj hhit hsum0)
  have hμs_bad : μs BadX = 0 :=
    measure_mono_null hsub (measure_union_null hs₀_null (measure_iUnion_null fun k => hatom_s (s₀ k)))
  have hpos : 0 < b₁ h - a₁ h := sub_pos.mpr hab₁
  have hvol_eq : volume BadX = ENNReal.ofReal (b₁ h - a₁ h) * μs BadX := by
    rw [show μs = unifIooMeasure (a₁ h) (b₁ h) from rfl, unifIooMeasure_of_lt hab₁,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hBadX_meas,
      Set.inter_eq_self_of_subset_left (fun x (hx : x ∈ BadX) => hx.1), ← mul_assoc,
      ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]
  rw [hvol_eq, hμs_bad, mul_zero]

/-! ## 3. Rigidity subtraction and unit column speed (`R25` Part 2b, L65–67 & L148–152) -/

/-- Pointwise analytic rigidity step (`R25` Proof L148–152): if `P_col.F_dot (h, b) - C₂.F_dag b.2`
agrees a.e. on `Ioo (a₁ h) (b₁ h)` with a polynomial `Q`, then `P_col.k_dot (h, b) = 0` and
`P_col.Γ_dot (h, b) x = C₂.Y_R b.2 x` for every `x ∈ [-R, R]`. -/
theorem unit_column_speed_of_poly_diff
    {H α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₂] {R : ℝ}
    (C₂ : R25ChartSystem R α₂) {a₁ b₁ a₂ b₂ : H → ℝ}
    (P_col : R25PartSystem H R α₂ C₂ a₂ b₂) {p : ℕ} {h : H} {b : ℝ × α₂}
    (ha₁_lo : -R ≤ a₁ h) (hab₁ : a₁ h < b₁ h) (hb₁_hi : b₁ h ≤ R)
    (hb_part : (h, b) ∈ P_col.Part p) (hb_der : P_col.HasPartDerivsAt h b)
    {Q : Polynomial ℝ}
    (hpoly : volume { s ∈ Ioo (a₁ h) (b₁ h) |
      P_col.F_dot (h, b) s - C₂.F_dag b.2 s ≠ Q.eval s } = 0) :
    P_col.k_dot (h, b) = 0 ∧ ∀ x ∈ Icc (-R) R, P_col.Γ_dot (h, b) x = C₂.Y_R b.2 x := by
  set k := P_col.chart_part p
  set r_k := C₂.r_chart k
  have hrk : 0 < r_k := C₂.r_chart_pos k
  rcases P_col.part_mem hb_part with ⟨hu, _, hk⟩
  obtain ⟨Φ_dot_C, hΦ_dot_holo, _, hΦ_dot_eq, hdΦ_dot_eq, _⟩ := hb_der p hb_part
  let J_big : Set ℝ := Ioo (-R - r_k / 2) (R + r_k / 2)
  have hIoo_sub_big : Ioo (a₁ h) (b₁ h) ⊆ J_big := fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  have hIoo_sub_k : Ioo (a₁ h) (b₁ h) ⊆ Ioo (-R - r_k) (R + r_k) :=
    fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  have hbig_sub_k : J_big ⊆ Ioo (-R - r_k) (R + r_k) :=
    fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  have hΦ_holo : DifferentiableOn ℂ (C₂.Φ_C b.2) (openComplexBox R r_k) := by
    simpa [r_k, k, hk] using C₂.Φ_holo b.2 hu
  have hdΦ_holo : DifferentiableOn ℂ (deriv (C₂.Φ_C b.2)) (openComplexBox R r_k) :=
    (hΦ_holo.analyticOnNhd (isOpen_openComplexBox R r_k)).deriv.differentiableOn
  have hd2Φ_holo : DifferentiableOn ℂ (deriv (deriv (C₂.Φ_C b.2))) (openComplexBox R r_k) :=
    (hdΦ_holo.analyticOnNhd (isOpen_openComplexBox R r_k)).deriv.differentiableOn
  have hdΦ_dot_holo : DifferentiableOn ℂ (deriv Φ_dot_C) (openComplexBox R (r_k / 2)) :=
    (hΦ_dot_holo.analyticOnNhd (isOpen_openComplexBox R _)).deriv.differentiableOn
  have hΦ_re_an : ∀ j : Fin 5, AnalyticOnNhd ℝ (fun s : ℝ => (C₂.Φ_C b.2 (s : ℂ) j).re) J_big :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box hrk
      (differentiableOn_pi.mp hΦ_holo j)).1.mono hbig_sub_k
  have hdΦ_re_an : ∀ j : Fin 5,
      AnalyticOnNhd ℝ (fun s : ℝ => (deriv (C₂.Φ_C b.2) (s : ℂ) j).re) J_big :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box hrk
      (differentiableOn_pi.mp hdΦ_holo j)).1.mono hbig_sub_k
  have hd2Φ_re_an : ∀ j : Fin 5,
      AnalyticOnNhd ℝ (fun s : ℝ => (deriv (deriv (C₂.Φ_C b.2)) (s : ℂ) j).re) J_big :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box hrk
      (differentiableOn_pi.mp hd2Φ_holo j)).1.mono hbig_sub_k
  have hΦd_re_an : ∀ j : Fin 5, AnalyticOnNhd ℝ (fun s : ℝ => (Φ_dot_C (s : ℂ) j).re) J_big :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box (half_pos hrk)
      (differentiableOn_pi.mp hΦ_dot_holo j)).1
  have hdΦd_re_an : ∀ j : Fin 5,
      AnalyticOnNhd ℝ (fun s : ℝ => (deriv Φ_dot_C (s : ℂ) j).re) J_big :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box (half_pos hrk)
      (differentiableOn_pi.mp hdΦ_dot_holo j)).1
  let V : ℝ → ℝ × ℝ := fun s =>
    ((Φ_dot_C (s : ℂ) 0).re - (deriv (C₂.Φ_C b.2) (s : ℂ) 0).re,
      (Φ_dot_C (s : ℂ) 1).re - (deriv (C₂.Φ_C b.2) (s : ℂ) 1).re)
  have hV_an_big : AnalyticOnNhd ℝ V J_big :=
    analyticOnNhd_prodMk (fun s hs => (hΦd_re_an 0 s hs).sub (hdΦ_re_an 0 s hs))
      (fun s hs => (hΦd_re_an 1 s hs).sub (hdΦ_re_an 1 s hs))
  let H₁ : ℝ → ℝ := fun s =>
    Q.eval s - ((Φ_dot_C (s : ℂ) 4).re - (deriv (C₂.Φ_C b.2) (s : ℂ) 4).re)
  have hQ_an : AnalyticOnNhd ℝ (fun s : ℝ => Q.eval s) (Ioo (a₁ h) (b₁ h)) := by
    have hrew : (fun s : ℝ => Q.eval s) =
        (fun s : ℝ => (polyOfCoeffs (coeffsOfPoly Q.natDegree Q)).eval s) := by
      ext s; rw [polyOfCoeffs_coeffsOfPoly le_rfl]
    rw [hrew]; exact analyticOnNhd_polyOfCoeffs _ _
  have hH₁_an : AnalyticOnNhd ℝ H₁ (Ioo (a₁ h) (b₁ h)) := fun s hs =>
    (hQ_an s hs).sub ((hΦd_re_an 4 s (hIoo_sub_big hs)).sub (hdΦ_re_an 4 s (hIoo_sub_big hs)))
  let D_raw : ℝ → ℝ × ℝ := fun s => ((C₂.Φ_C b.2 (s : ℂ) 2).re, (C₂.Φ_C b.2 (s : ℂ) 3).re)
  let Y_raw : ℝ → ℝ × ℝ := fun s =>
    ((deriv (C₂.Φ_C b.2) (s : ℂ) 0).re, (deriv (C₂.Φ_C b.2) (s : ℂ) 1).re)
  let vD_raw : ℝ → ℝ × ℝ := fun s =>
    (((Φ_dot_C (s : ℂ) 2).re - (deriv (C₂.Φ_C b.2) (s : ℂ) 2).re,
      (Φ_dot_C (s : ℂ) 3).re - (deriv (C₂.Φ_C b.2) (s : ℂ) 3).re) + H₁ s • Y_raw s)
  let vY_raw : ℝ → ℝ × ℝ := fun s =>
    ((deriv Φ_dot_C (s : ℂ) 0).re - (deriv (deriv (C₂.Φ_C b.2)) (s : ℂ) 0).re,
      (deriv Φ_dot_C (s : ℂ) 1).re - (deriv (deriv (C₂.Φ_C b.2)) (s : ℂ) 1).re)
  let N_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    matrixOfFrameR (D_raw s) (Y_raw s) (vD_raw s) (vY_raw s)
  have hN_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => N_mat s i j) (Ioo (a₁ h) (b₁ h)) := by
    have hD_an := (analyticOnNhd_prodMk (hΦ_re_an 2) (hΦ_re_an 3)).mono hIoo_sub_big
    have hY_an := (analyticOnNhd_prodMk (hdΦ_re_an 0) (hdΦ_re_an 1)).mono hIoo_sub_big
    have hvY_an := (analyticOnNhd_prodMk
      (fun s hs => (hdΦd_re_an 0 s hs).sub (hd2Φ_re_an 0 s hs))
      (fun s hs => (hdΦd_re_an 1 s hs).sub (hd2Φ_re_an 1 s hs))).mono hIoo_sub_big
    have hvD_an : AnalyticOnNhd ℝ vD_raw (Ioo (a₁ h) (b₁ h)) := by
      refine (analyticOnNhd_prodMk
        (fun s hs => ((hΦd_re_an 2 s (hIoo_sub_big hs)).sub (hdΦ_re_an 2 s (hIoo_sub_big hs))).add
          ((hH₁_an s hs).mul (hdΦ_re_an 0 s (hIoo_sub_big hs))))
        (fun s hs => ((hΦd_re_an 3 s (hIoo_sub_big hs)).sub (hdΦ_re_an 3 s (hIoo_sub_big hs))).add
          ((hH₁_an s hs).mul (hdΦ_re_an 1 s (hIoo_sub_big hs))))).congr isOpen_Ioo
        fun s _ => by ext <;> simp [vD_raw, Y_raw, smul_eq_mul]
    exact analyticOnNhd_matrixOfFrameR hD_an hY_an hvD_an hvY_an
      fun s hs => C₂.frame_det_ne b.2 hu s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let S_rig : Set ℝ :=
    { s ∈ Ioo (a₁ h) (b₁ h) | (b.2, s) ∈ C₂.GoodEval ∧
      P_col.F_dot (h, b) s - C₂.F_dag b.2 s = Q.eval s }
  have hS_meas : MeasurableSet S_rig :=
    measurableSet_Ioo.inter (((measurable_const.prodMk measurable_id) C₂.meas_goodEval).inter
      (measurableSet_eq_fun
        (((measurable_F_dot P_col).comp (measurable_const.prodMk measurable_id)).sub
          ((measurable_F_dag C₂).comp (measurable_const.prodMk measurable_id)))
        Q.continuous.measurable))
  have hS_vol : 0 < volume S_rig := by
    have hdiff_null : volume (Ioo (a₁ h) (b₁ h) \ S_rig) = 0 := by
      have hsub_d : Ioo (a₁ h) (b₁ h) \ S_rig ⊆
          { s : ℝ | s ∈ Icc (-R) R ∧ (b.2, s) ∉ C₂.GoodEval } ∪
          { s ∈ Ioo (a₁ h) (b₁ h) | P_col.F_dot (h, b) s - C₂.F_dag b.2 s ≠ Q.eval s } := by
        intro s ⟨hs_Ioo, hnot_S⟩
        by_cases he : (b.2, s) ∈ C₂.GoodEval
        · exact Or.inr ⟨hs_Ioo, fun hfeq => hnot_S ⟨hs_Ioo, he, hfeq⟩⟩
        · exact Or.inl ⟨⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩, he⟩
      have hge_null : volume { s : ℝ | s ∈ Icc (-R) R ∧ (b.2, s) ∉ C₂.GoodEval } = 0 := by
        refine measure_mono_null (fun s hs => ?_) (ae_iff.mp (C₂.ae_goodEval b.2 hu))
        exact fun h => hs.2 (h hs.1)
      exact measure_mono_null hsub_d (measure_union_null hge_null hpoly)
    have hIoo_pos : 0 < volume (Ioo (a₁ h) (b₁ h)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab₁)
    have hle : volume (Ioo (a₁ h) (b₁ h)) ≤ volume S_rig :=
      calc volume (Ioo (a₁ h) (b₁ h))
          ≤ volume (S_rig ∪ (Ioo (a₁ h) (b₁ h) \ S_rig)) :=
            measure_mono fun s hs => if h' : s ∈ S_rig then Or.inl h' else Or.inr ⟨hs, h'⟩
        _ ≤ volume S_rig + volume (Ioo (a₁ h) (b₁ h) \ S_rig) := measure_union_le _ _
        _ = volume S_rig := by rw [hdiff_null, add_zero]
    exact lt_of_lt_of_le hIoo_pos hle
  have hrig_eq : ∀ s ∈ S_rig,
      C₂.W_form b.2 s (V s, P_col.k_dot (h, b) / C₂.k_scale b.2) =
        det2R (D_raw s + C₂.c_coeff b.2 s • Y_raw s)
          (matAppR (N_mat s) (D_raw s + C₂.c_coeff b.2 s • Y_raw s)) := by
    intro s ⟨hs_Ioo, _, hFeq⟩
    have hs_Icc : s ∈ Icc (-R) R := ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
    have hdet : det2R (D_raw s) (Y_raw s) ≠ 0 := C₂.frame_det_ne b.2 hu s hs_Icc
    have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) (c : ℝ),
        matAppR M (u + c • v) = matAppR M u + c • matAppR M v := fun M u v c => by
      ext <;> simp [matAppR] <;> ring
    have hN_app : matAppR (N_mat s) (D_raw s + C₂.c_coeff b.2 s • Y_raw s) =
        vD_raw s + C₂.c_coeff b.2 s • vY_raw s := by
      rw [hlin]; dsimp [N_mat]
      rw [matrixOfFrameR_app_left hdet, matrixOfFrameR_app_right hdet]
    have hΦ_at : P_col.Φ_dot_R (h, b) s = fun j => (Φ_dot_C (s : ℂ) j).re := hΦ_dot_eq s hs_Icc
    have hdΦ_at : P_col.deriv_Φ_dot_R (h, b) s = fun j => (deriv Φ_dot_C (s : ℂ) j).re :=
      hdΦ_dot_eq s hs_Icc
    have hc_diff : P_col.c_dot (h, b) s - C₂.c_dag b.2 s = H₁ s := by
      have h1 : P_col.G_dot (h, b) s = (Φ_dot_C (s : ℂ) 4).re := by
        simp [R25PartSystem.G_dot, hΦ_at]
      have h2 : C₂.G'_R b.2 s = (deriv (C₂.Φ_C b.2) (s : ℂ) 4).re := C₂.G'_R_eq hu hs_Icc
      dsimp [R25PartSystem.F_dot, R25ChartSystem.F_dag] at hFeq
      dsimp [H₁]; linarith
    have hW_sub : C₂.W_form b.2 s (V s, P_col.k_dot (h, b) / C₂.k_scale b.2) =
        C₂.W_form b.2 s (P_col.Γ_dot (h, b) s, P_col.k_dot (h, b) / C₂.k_scale b.2) -
        C₂.W_form b.2 s (C₂.Y_R b.2 s, 0) := by
      rw [← map_sub]; congr 1
      have hΓ : P_col.Γ_dot (h, b) s = ((Φ_dot_C (s : ℂ) 0).re, (Φ_dot_C (s : ℂ) 1).re) := by
        simp [R25PartSystem.Γ_dot, hΦ_at]
      rw [hΓ, C₂.Y_R_eq hu hs_Icc]
      ext <;> simp [V]
    rw [hW_sub, hN_app, C₂.Y_R_eq hu hs_Icc]
    have hmul := congrArg (· * det2R (D_raw s) (Y_raw s)) hc_diff
    dsimp [R25PartSystem.c_dot, R25ChartSystem.c_dag] at hmul
    rw [C₂.D_R_eq hu hs_Icc, C₂.Y_R_eq hu hs_Icc, C₂.E_vec_eq hu hs_Icc,
      C₂.D'_R_eq hu hs_Icc, C₂.Y'_R_eq hu hs_Icc, sub_mul, div_mul_cancel₀ _ hdet,
      div_mul_cancel₀ _ hdet] at hmul
    have hD_dot : P_col.D_dot (h, b) s = ((Φ_dot_C (s : ℂ) 2).re, (Φ_dot_C (s : ℂ) 3).re) := by
      simp [R25PartSystem.D_dot, hΦ_at]
    have hY_dot : P_col.Y_dot (h, b) s =
        ((deriv Φ_dot_C (s : ℂ) 0).re, (deriv Φ_dot_C (s : ℂ) 1).re) := by
      simp [R25PartSystem.Y_dot, hdΦ_at]
    rw [hD_dot, hY_dot] at hmul
    have hdet_alg :
        det2R (D_raw s + C₂.c_coeff b.2 s • Y_raw s) (vD_raw s + C₂.c_coeff b.2 s • vY_raw s) =
        H₁ s * det2R (D_raw s) (Y_raw s) +
          det2R (D_raw s + C₂.c_coeff b.2 s • Y_raw s)
            (((Φ_dot_C (s : ℂ) 2).re, (Φ_dot_C (s : ℂ) 3).re) +
              C₂.c_coeff b.2 s • ((deriv Φ_dot_C (s : ℂ) 0).re, (deriv Φ_dot_C (s : ℂ) 1).re)) -
          det2R (D_raw s + C₂.c_coeff b.2 s • Y_raw s)
            (((deriv (C₂.Φ_C b.2) (s : ℂ) 2).re, (deriv (C₂.Φ_C b.2) (s : ℂ) 3).re) +
              C₂.c_coeff b.2 s • ((deriv (deriv (C₂.Φ_C b.2)) (s : ℂ) 0).re,
                (deriv (deriv (C₂.Φ_C b.2)) (s : ℂ) 1).re)) := by
      dsimp [D_raw, Y_raw, vD_raw, vY_raw, det2R]; ring
    dsimp [D_raw, Y_raw] at hmul hdet_alg ⊢
    linarith
  rcases C₂.rigidity_test hu hab₁ (by rw [hk]; exact hIoo_sub_big) hS_meas (fun _ h => h.1)
      (fun _ h => h.2.1) hS_vol V N_mat (P_col.k_dot (h, b) / C₂.k_scale b.2)
      (hV_an_big.mono hIoo_sub_big) hN_an hrig_eq with ⟨hV_Ioo, ha_zero⟩
  have hk_dot_0 : P_col.k_dot (h, b) = 0 := by
    have h1 := congrArg (· * C₂.k_scale b.2) ha_zero
    rwa [div_mul_cancel₀ _ (C₂.k_scale_pos b.2 hu).ne', zero_mul] at h1
  refine ⟨hk_dot_0, fun x hx => ?_⟩
  have hx_big : x ∈ J_big := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hV0_big : ∀ t ∈ J_big, (V t).1 = 0 :=
    analyticOnNhd_eq_zero_of_eq_zero_on_sub_Ioo hab₁ hIoo_sub_big
      (fun t ht => (hΦd_re_an 0 t ht).sub (hdΦ_re_an 0 t ht))
      (fun t ht => congrArg Prod.fst (hV_Ioo t ht))
  have hV1_big : ∀ t ∈ J_big, (V t).2 = 0 :=
    analyticOnNhd_eq_zero_of_eq_zero_on_sub_Ioo hab₁ hIoo_sub_big
      (fun t ht => (hΦd_re_an 1 t ht).sub (hdΦ_re_an 1 t ht))
      (fun t ht => congrArg Prod.snd (hV_Ioo t ht))
  rw [C₂.Y_R_eq hu hx]
  ext
  · change P_col.Φ_dot_R (h, b) x 0 = _; rw [hΦ_dot_eq x hx]
    exact sub_eq_zero.mp (hV0_big x hx_big)
  · change P_col.Φ_dot_R (h, b) x 1 = _; rw [hΦ_dot_eq x hx]
    exact sub_eq_zero.mp (hV1_big x hx_big)

/-- **Main `R25` Part 2b Theorem (`ae_unit_column_speed`, `R25` L65–67 & L142–152)**:
For `P_H`-almost every `h` and `(κ₂ h)`-almost every column `b`, `P_col.k_dot (h, b) = 0` and
`P_col.Γ_dot (h, b) x = C₂.Y_R b.2 x` for every `x ∈ [-R, R]`. -/
theorem ae_unit_column_speed
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} {q : ℕ}
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    {a₁ b₁ a₂ b₂ : H → ℝ} (P_col : R25PartSystem H R α₂ C₂ a₂ b₂)
    (hiv : ∀ᵐ h ∂P_H, -R ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ R ∧ -R ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ R ∧
      (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h) ∧
      (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h) ∧
      (∀ᵐ r ∂(κ₁ h), r.2 ∈ C₁.GoodMark) ∧ (∀ᵐ b ∂(κ₂ h), b.2 ∈ C₂.GoodMark))
    (hcol_exh : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), ∃ p : ℕ, (h, b) ∈ P_col.Part p)
    (hcol_der : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), P_col.HasPartDerivsAt h b)
    (helim : ∀ᵐ h ∂P_H, ∀ᵐ rs ∂(kernelPiFin κ₁ (q + 2) h),
      Function.Injective (fun i : Fin (q + 2) => (rs i).1) ∧
      ∃ P : Polynomial ℝ, P.natDegree ≤ q ∧
        ∀ᵐ b ∂(κ₂ h),
          (∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rs l).1) i *
            (C₁.F_val (rs i).2 b.1 - C₂.F_val b.2 (rs i).1) = P.eval b.1) ∧
          (∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rs l).1) i *
            (C₁.F_dag (rs i).2 b.1 - C₂.F_dag b.2 (rs i).1) = (Polynomial.derivative P).eval b.1)) :
    ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h),
      P_col.k_dot (h, b) = 0 ∧ ∀ x ∈ Icc (-R) R, P_col.Γ_dot (h, b) x = C₂.Y_R b.2 x := by
  filter_upwards [hiv, hcol_exh, hcol_der, helim]
    with h ⟨ha₁_lo, hab₁, hb₁_hi, ha₂_lo, hab₂, hb₂_hi, hκ₁_unif, hκ₂_unif, hgm₁, _⟩
      hexh_h hder_h helim_h
  rw [kernelPiFin_apply] at helim_h
  have hlag := ae_col_F_dot_sub_F_dag_lagrange_zero κ₁ κ₂ C₁ C₂ P_col
    ha₁_lo hab₁ hb₁_hi ha₂_lo hab₂ hb₂_hi hκ₁_unif hκ₂_unif hgm₁ hexh_h hder_h helim_h
  have hpoly := ae_col_F_dot_sub_F_dag_eq_poly κ₁ κ₂ C₂ P_col hab₁ hκ₁_unif hlag
  filter_upwards [hexh_h, hder_h, hpoly] with b ⟨p, hb_part⟩ hb_der ⟨_, _, hQ⟩
  exact unit_column_speed_of_poly_diff C₂ P_col ha₁_lo hab₁ hb₁_hi hb_part hb_der hQ

end SmallParameterStandardMap.R27.Step5
