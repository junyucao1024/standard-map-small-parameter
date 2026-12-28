module

public import SmallParameterStandardMap.TwoPeak.R18.Step1_Kingman
public import SmallParameterStandardMap.TwoPeak.R18.Step2_SL2Singular
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # `R18` Step 3a: Deterministic 2D Oseledets Limits & Forward/Backward Cocycle Rates (`R18` L70–80) -/

namespace SmallParameterStandardMap.TwoPeak.R18
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators Matrix

/-- Forward `n`-step matrix cocycle product (matching `SmallParameterStandardMap.cocycleProdGen`). -/
def cocycleFwd {X : Type*} (f : X → X) (A : X → Matrix (Fin 2) (Fin 2) ℝ) (x : X) :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => A (f^[n] x) * cocycleFwd f A x n

lemma cocycleFwd_add {X : Type*} (f : X → X) (A : X → Matrix (Fin 2) (Fin 2) ℝ)
    (x : X) (m n : ℕ) :
    cocycleFwd f A x (m + n) = cocycleFwd f A (f^[m] x) n * cocycleFwd f A x m := by
  induction n with
  | zero => simp [cocycleFwd]
  | succ n ih =>
    rw [Nat.add_succ, cocycleFwd, cocycleFwd, ih, ← Matrix.mul_assoc, ← Function.iterate_add_apply,
      Nat.add_comm n m]

lemma measurable_matrix_iff {X : Type*} [MeasurableSpace X]
    {M : X → Matrix (Fin 2) (Fin 2) ℝ} :
    Measurable M ↔ ∀ i j : Fin 2, Measurable fun x => M x i j := by
  change Measurable (fun x (i : Fin 2) (j : Fin 2) => M x i j) ↔ _; simp_rw [measurable_pi_iff]

lemma measurable_matrix_mul {X : Type*} [MeasurableSpace X]
    {B C : X → Matrix (Fin 2) (Fin 2) ℝ} (hB : Measurable B) (hC : Measurable C) :
    Measurable fun x => B x * C x := by
  rw [measurable_matrix_iff] at hB hC ⊢; intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hB i 0).mul (hC 0 j)).add ((hB i 1).mul (hC 1 j))

lemma measurable_cocycleFwd {X : Type*} [MeasurableSpace X] {f : X → X} (hf : Measurable f)
    {A : X → Matrix (Fin 2) (Fin 2) ℝ} (hA : Measurable A) (n : ℕ) :
    Measurable fun x => cocycleFwd f A x n := by
  induction n with
  | zero => exact measurable_const
  | succ _ ih => exact measurable_matrix_mul (hA.comp (hf.iterate _)) ih

/-- Polynomial inverse `A.det • adjugate(A)`, agreeing with `A⁻¹` whenever `A.det ^ 2 = 1`. -/
def sl2DetInv (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  A.det • !![A 1 1, -A 0 1; -A 1 0, A 0 0]

lemma measurable_sl2DetInv_comp {X : Type*} [MeasurableSpace X]
    {A : X → Matrix (Fin 2) (Fin 2) ℝ} (hA : Measurable A) :
    Measurable fun x => sl2DetInv (A x) := by
  rw [measurable_matrix_iff] at hA ⊢
  have hdet : Measurable fun x => (A x).det := by
    simp only [Matrix.det_fin_two]; exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  intro i j; fin_cases i <;> fin_cases j <;> simp [sl2DetInv]
  · exact hdet.mul (hA 1 1)
  · exact hdet.mul (hA 0 1)
  · exact hdet.mul (hA 1 0)
  · exact hdet.mul (hA 0 0)

lemma sl2DetInv_eq_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ^ 2 = 1) :
    sl2DetInv A = A⁻¹ := by
  have hinv_det : (A.det)⁻¹ = A.det := inv_eq_of_mul_eq_one_right (by simpa only [sq] using hA)
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv', hinv_det, sl2DetInv]

lemma det_sq_cocycleFwd {X : Type*} (f : X → X) {A : X → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ y, (A y).det ^ 2 = 1) (x : X) (n : ℕ) : (cocycleFwd f A x n).det ^ 2 = 1 := by
  induction n with
  | zero => simp [cocycleFwd]
  | succ _ ih => rw [cocycleFwd, Matrix.det_mul, mul_pow, hA _, ih, mul_one]

/-- Collinearity characterization on `ℝ × ℝ` relative to a unit vector. -/
lemma collinear_unit_eq {u w : ℝ × ℝ} (hu : sl2NormSq2 u = 1) (h0 : sl2Det2 u w = 0) :
    w = (sl2Inner2 u w) • u ∧ |sl2Inner2 u w| = sl2Norm2 w := by
  have hv1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  have hw_eq : w = (sl2Inner2 u w) • u := by
    ext <;> dsimp only [sl2Inner2, sl2Det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢
    · linear_combination -w.1 * hv1 - u.2 * h0
    · linear_combination -w.2 * hv1 + u.1 * h0
  have hlag := sl2Lagrange u w
  rw [hu, one_mul, h0, zero_pow (by norm_num), add_zero] at hlag
  exact ⟨hw_eq, by rw [sl2Norm2, ← hlag, Real.sqrt_sq_eq_abs]⟩

lemma measurableSet_tendsto_real {X : Type*} [MeasurableSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {x | Tendsto (fun n => f n x) atTop (𝓝 (g x))} := by
  have heq : {x | Tendsto (fun n => f n x) atTop (𝓝 (g x))} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ∈ Set.Ici N, {x | |f n x - g x| < 1 / ((k : ℝ) + 1)} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_Ici, Metric.tendsto_atTop,
      Real.dist_eq]
    refine ⟨fun h k => h _ (by positivity), fun h ε hε => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k; exact ⟨N, fun n hn => (hN n hn).trans hk⟩
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.biInter (Set.to_countable _) fun n _ =>
      measurableSet_lt ((hf n).sub hg).norm measurable_const

/-- Measurable coordinatewise limit for sequences bounded below by `-1`. -/
noncomputable def realBoundedLim (a : ℕ → ℝ) : ℝ :=
  (Filter.liminf (fun n : ℕ => ENNReal.ofReal (a n + 1)) atTop).toReal - 1
lemma measurable_realBoundedLim {X : Type*} [MeasurableSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ n, Measurable (f n)) : Measurable fun x => realBoundedLim (fun n => f n x) :=
  ((Measurable.liminf fun n => ((hf n).add_const 1).ennreal_ofReal).ennreal_toReal).sub_const 1
lemma realBoundedLim_eq_of_tendsto {a : ℕ → ℝ} {L : ℝ}
    (hge : ∀ n, -1 ≤ a n) (ha : Tendsto a atTop (𝓝 L)) : realBoundedLim a = L := by
  have hL : -1 ≤ L := ge_of_tendsto' ha hge
  have henn : Tendsto (fun n => ENNReal.ofReal (a n + 1)) atTop (𝓝 (ENNReal.ofReal (L + 1))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ha.add tendsto_const_nhds)
  dsimp only [realBoundedLim]
  rw [henn.liminf_eq, ENNReal.toReal_ofReal (by linarith), add_sub_cancel_right]

/-- Measurable limit of double-angle vectors `projDouble (minStretchDir (T_seq n))`. -/
noncomputable def oseledetsLimitDir (T_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ :=
  halfAngleDir (realBoundedLim (fun n => (projDouble (minStretchDir (T_seq n))).1),
     realBoundedLim (fun n => (projDouble (minStretchDir (T_seq n))).2))
lemma measurable_oseledetsLimitDir {X : Type*} [MeasurableSpace X]
    {T_seq : ℕ → X → Matrix (Fin 2) (Fin 2) ℝ} (hT : ∀ n, Measurable (T_seq n)) :
    Measurable fun x => oseledetsLimitDir (fun n => T_seq n x) := by
  have hq : ∀ n, Measurable fun x => projDouble (minStretchDir (T_seq n x)) :=
    fun n => continuous_projDouble.measurable.comp (measurable_minStretchDir.comp (hT n))
  exact measurable_halfAngleDir.comp
    ((measurable_realBoundedLim fun n => (hq n).fst).prodMk
      (measurable_realBoundedLim fun n => (hq n).snd))

private lemma coord_ge_neg_one_of_normSq_one {q : ℝ × ℝ} (hq : sl2NormSq2 q = 1) :
    -1 ≤ q.1 ∧ -1 ≤ q.2 := by
  dsimp only [sl2NormSq2] at hq
  exact ⟨by nlinarith [sq_nonneg q.2, sq_nonneg (q.1 + 1)],
    by nlinarith [sq_nonneg q.1, sq_nonneg (q.2 + 1)]⟩

/-- Deterministic 2D Oseledets theorem along any `GL±(2, ℝ)` sequence with positive rate `χ > 0`
and subexponential one-step growth. -/
theorem deterministic_sl2_oseledets {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ k, (A k).det ^ 2 = 1) {χ : ℝ} (hχ : 0 < χ)
    (hlim_T : Tendsto (fun n : ℕ => Real.log (sl2OpNorm (cocycleFwd Nat.succ A 0 n)) / (n : ℝ))
      atTop (𝓝 χ))
    (hlim_A : Tendsto (fun n : ℕ => Real.log (sl2OpNorm (A n)) / (n : ℝ)) atTop (𝓝 0)) :
    let T_seq (n : ℕ) := cocycleFwd Nat.succ A 0 n
    let v_lim := oseledetsLimitDir T_seq
    sl2NormSq2 v_lim = 1 ∧
    Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (T_seq n) v_lim)) / (n : ℝ))
      atTop (𝓝 (-χ)) ∧
    ∀ u : ℝ × ℝ, sl2NormSq2 u = 1 → sl2Det2 v_lim u ≠ 0 →
      Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (T_seq n) u)) / (n : ℝ))
        atTop (𝓝 χ) := by
  set T_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n => cocycleFwd Nat.succ A 0 n
  have hT_step : ∀ k : ℕ, T_seq (k + 1) = A k * T_seq k := fun k => by
    have hit : Nat.succ^[k] 0 = k := by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]
    dsimp only [T_seq, cocycleFwd]; rw [hit]
  have hT_det : ∀ n : ℕ, (T_seq n).det ^ 2 = 1 := det_sq_cocycleFwd Nat.succ hA 0
  set v : ℕ → ℝ × ℝ := fun n => minStretchDir (T_seq n)
  set q : ℕ → ℝ × ℝ := fun n => projDouble (v n)
  have hq_unit : ∀ n, sl2NormSq2 (q n) = 1 := fun n => by
    rw [sl2NormSq2_projDouble, sl2NormSq2_minStretchDir, one_pow]
  have hdist_le_norm2 : ∀ z w : ℝ × ℝ, dist z w ≤ sl2Norm2 (z - w) := fun z w => by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨?_, ?_⟩ <;> rw [← Real.sqrt_sq_eq_abs] <;>
      exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith)
  have hnorm2_le_two_dist : ∀ z w : ℝ × ℝ, sl2Norm2 (z - w) ≤ 2 * dist z w := fun z w => by
    have h1 : |z.1 - w.1| ≤ dist z w := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |z.2 - w.2| ≤ dist z w := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have hs1 : (z.1 - w.1) ^ 2 ≤ (dist z w) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : (z.2 - w.2) ^ 2 ≤ (dist z w) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * dist z w)]
    refine Real.sqrt_le_sqrt ?_; dsimp only [sl2NormSq2, Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_nonneg (dist z w)]
  have htail_bound : ∀ ε : ℝ, 0 < ε → 4 * ε < χ →
      ∃ (K : ℝ) (q_inf : ℝ × ℝ), 0 < K ∧ Tendsto q atTop (𝓝 q_inf) ∧
        ∀ n : ℕ, sl2Norm2 (q n - q_inf) ≤ K * Real.exp (-(2 * χ - 3 * ε) * (n : ℝ)) := by
    intro ε hε hεχ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_T.eventually (Ioi_mem_nhds (by linarith : χ - ε < χ)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim_A.eventually (Iio_mem_nhds hε))
    let N₀ := max 1 (max N₁ N₂); let r : ℝ := Real.exp (-(2 * χ - 3 * ε))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hstep_ev : ∀ n ≥ N₀, dist (q n) (q (n + 1)) ≤ 2 * r ^ n := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by have := le_trans (le_max_left _ _) hn; positivity
      have hN1_n : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hTn : Real.exp ((χ - ε) * (n : ℝ)) ≤ sl2OpNorm (T_seq n) :=
        (Real.exp_le_exp.mpr ((lt_div_iff₀ hn_pos).mp (hN₁ n hN1_n)).le).trans_eq
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hT_det n))))
      have hTn1 : Real.exp ((χ - ε) * (n : ℝ)) ≤ sl2OpNorm (T_seq (n + 1)) := by
        have hle1 := ((lt_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mp
          (hN₁ (n + 1) (by omega))).le
        have hle0 : (χ - ε) * (n : ℝ) ≤ (χ - ε) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
        exact (Real.exp_le_exp.mpr (hle0.trans hle1)).trans_eq (Real.exp_log
          (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hT_det (n + 1)))))
      have hAn : sl2OpNorm (A n) ≤ Real.exp (ε * (n : ℝ)) := by
        have hlt := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hA n)))]
        exact Real.exp_le_exp.mpr ((div_lt_iff₀ hn_pos).mp hlt).le
      have hdet_step : |sl2Det2 (v n) (v (n + 1))| ≤ r ^ n := by
        dsimp only [v]; rw [hT_step n]
        calc |sl2Det2 (minStretchDir (T_seq n)) (minStretchDir (A n * T_seq n))|
            ≤ sl2OpNorm (A n) / (sl2OpNorm (T_seq n) * sl2OpNorm (A n * T_seq n)) :=
              abs_det2_minStretchDir_step (hT_det n) (hA n)
          _ = sl2OpNorm (A n) / (sl2OpNorm (T_seq n) * sl2OpNorm (T_seq (n + 1))) := by
              rw [← hT_step n]
          _ ≤ Real.exp (ε * (n : ℝ)) /
                (Real.exp ((χ - ε) * (n : ℝ)) * Real.exp ((χ - ε) * (n : ℝ))) :=
              div_le_div₀ (Real.exp_nonneg _) hAn
                (mul_pos (Real.exp_pos _) (Real.exp_pos _))
                (mul_le_mul hTn hTn1 (Real.exp_nonneg _) (sl2OpNorm_nonneg _))
          _ = r ^ n := by
              dsimp only [r]
              rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_natCast_mul]
              congr 1; ring
      calc dist (q n) (q (n + 1))
          ≤ sl2Norm2 (q n - q (n + 1)) := hdist_le_norm2 _ _
        _ = 2 * |sl2Det2 (v n) (v (n + 1))| :=
            sl2Norm2_projDouble_sub (sl2NormSq2_minStretchDir _) (sl2NormSq2_minStretchDir _)
        _ ≤ 2 * r ^ n := mul_le_mul_of_nonneg_left hdet_step (by norm_num)
    let C_all : ℝ := max 2
      ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        fun k => dist (q k) (q (k + 1)) / r ^ k)
    have hC_pos : 0 < C_all := lt_of_lt_of_le two_pos (le_max_left _ _)
    have hstep_all : ∀ n : ℕ, dist (q n) (q (n + 1)) ≤ C_all * r ^ n := fun n => by
      by_cases hn : N₀ ≤ n
      · exact (hstep_ev n hn).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le n))
      · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
        exact (div_le_iff₀ (pow_pos hr_pos n)).mp
          ((Finset.le_sup' (fun k => dist (q k) (q (k + 1)) / r ^ k) hmem).trans
            (le_max_right _ _))
    obtain ⟨q_inf, hq_lim⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric r C_all hr_lt1 hstep_all)
    refine ⟨2 * C_all / (1 - r), q_inf, div_pos (by positivity) (by linarith), hq_lim, fun n => ?_⟩
    have hd := dist_le_of_le_geometric_of_tendsto r C_all hr_lt1 hstep_all hq_lim n
    calc sl2Norm2 (q n - q_inf) ≤ 2 * dist (q n) q_inf := hnorm2_le_two_dist _ _
      _ ≤ 2 * (C_all * r ^ n / (1 - r)) := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = (2 * C_all / (1 - r)) * Real.exp (-(2 * χ - 3 * ε) * (n : ℝ)) := by
          dsimp only [r]; rw [← Real.exp_natCast_mul, mul_comm (n : ℝ)]; ring
  obtain ⟨_, q_inf, _, hq_lim, _⟩ := htail_bound (χ / 5) (by positivity) (by linarith)
  have hq_lim1 : realBoundedLim (fun n => (q n).1) = q_inf.1 :=
    realBoundedLim_eq_of_tendsto (fun n => (coord_ge_neg_one_of_normSq_one (hq_unit n)).1)
      (continuous_fst.tendsto _ |>.comp hq_lim)
  have hq_lim2 : realBoundedLim (fun n => (q n).2) = q_inf.2 :=
    realBoundedLim_eq_of_tendsto (fun n => (coord_ge_neg_one_of_normSq_one (hq_unit n)).2)
      (continuous_snd.tendsto _ |>.comp hq_lim)
  have hq_inf_unit : sl2NormSq2 q_inf = 1 := by
    have hcont : Continuous sl2NormSq2 := by unfold sl2NormSq2; fun_prop
    exact tendsto_nhds_unique (hcont.tendsto _ |>.comp hq_lim)
      (tendsto_const_nhds.congr fun n => (hq_unit n).symm)
  set v_lim := oseledetsLimitDir T_seq
  have hv_eq : v_lim = halfAngleDir q_inf := by
    dsimp only [v_lim, oseledetsLimitDir, q, v]; rw [hq_lim1, hq_lim2, Prod.mk.eta]
  have hv_spec : sl2NormSq2 v_lim = 1 ∧ projDouble v_lim = q_inf := by
    rw [hv_eq]; exact halfAngleDir_spec hq_inf_unit
  refine ⟨hv_spec.1, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]; intro δ hδ
    let ε := min (δ / 5) (χ / 5)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hεχ : 4 * ε < χ := by have := min_le_right (δ / 5) (χ / 5); linarith
    obtain ⟨K, q_inf', hK_pos, hq_lim', hq_tail⟩ := htail_bound ε hε hεχ
    rw [tendsto_nhds_unique hq_lim' hq_lim] at hq_tail
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      ((hlim_T.eventually (Metric.ball_mem_nhds χ (lt_min hε (half_pos hδ)))).and
        ((tendsto_const_nhds (x := Real.log (1 + K ^ 2)).div_atTop
          tendsto_natCast_atTop_atTop).eventually
          (gt_mem_nhds (show (0 : ℝ) < δ - 4 * ε by
            have := min_le_left (δ / 5) (χ / 5); linarith))))
    refine ⟨max 1 N₃, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_left _ _) hn; positivity
    obtain ⟨hT_ball, hK_small⟩ := hN₃ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, abs_lt] at hT_ball
    have hlow_norm : (sl2OpNorm (T_seq n))⁻¹ ≤ sl2Norm2 (sl2MatApp (T_seq n) v_lim) :=
      sl2Norm2_matApp_ge_inv_of_unit (hT_det n) hv_spec.1
    have hTn_pos : 0 < sl2OpNorm (T_seq n) :=
      lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hT_det n))
    have hlow_log : -(Real.log (sl2OpNorm (T_seq n)) / (n : ℝ)) ≤
        Real.log (sl2Norm2 (sl2MatApp (T_seq n) v_lim)) / (n : ℝ) := by
      have hl := Real.log_le_log (inv_pos.mpr hTn_pos) hlow_norm
      rw [Real.log_inv] at hl; rw [← neg_div]; exact div_le_div_of_nonneg_right hl hn_pos.le
    have hdet_n : |sl2Det2 (v n) v_lim| ≤ K * Real.exp (-(2 * χ - 3 * ε) * (n : ℝ)) := by
      have h2 : sl2Norm2 (q n - q_inf) = 2 * |sl2Det2 (v n) v_lim| := by
        simpa only [q, v, hv_spec.2] using
          sl2Norm2_projDouble_sub (sl2NormSq2_minStretchDir (T_seq n)) hv_spec.1
      linarith [hq_tail n, h2, abs_nonneg (sl2Det2 (v n) v_lim)]
    have hTn_ub : sl2OpNorm (T_seq n) ≤ Real.exp ((χ + ε) * (n : ℝ)) := by
      have hlt : Real.log (sl2OpNorm (T_seq n)) / (n : ℝ) < χ + ε := by
        linarith [hT_ball.2, min_le_left ε (δ / 2)]
      rw [← Real.exp_log hTn_pos]
      exact Real.exp_le_exp.mpr ((div_lt_iff₀ hn_pos).mp hlt).le
    have hTn_lb : Real.exp ((χ - ε) * (n : ℝ)) ≤ sl2OpNorm (T_seq n) := by
      have hlt : χ - ε < Real.log (sl2OpNorm (T_seq n)) / (n : ℝ) := by
        linarith [hT_ball.1, min_le_left ε (δ / 2)]
      exact (Real.exp_le_exp.mpr ((lt_div_iff₀ hn_pos).mp hlt).le).trans_eq (Real.exp_log hTn_pos)
    have hTn_inv_ub : (sl2OpNorm (T_seq n))⁻¹ ≤ Real.exp (-(χ - 4 * ε) * (n : ℝ)) := by
      calc (sl2OpNorm (T_seq n))⁻¹ ≤ (Real.exp ((χ - ε) * (n : ℝ)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) hTn_lb
        _ = Real.exp (-(χ - ε) * (n : ℝ)) := by rw [← Real.exp_neg, neg_mul]
        _ ≤ Real.exp (-(χ - 4 * ε) * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    have hprod_ub : |sl2Det2 (v n) v_lim| * sl2OpNorm (T_seq n) ≤
        K * Real.exp (-(χ - 4 * ε) * (n : ℝ)) := by
      calc |sl2Det2 (v n) v_lim| * sl2OpNorm (T_seq n)
          ≤ (K * Real.exp (-(2 * χ - 3 * ε) * (n : ℝ))) * Real.exp ((χ + ε) * (n : ℝ)) :=
            mul_le_mul hdet_n hTn_ub hTn_pos.le (by positivity)
        _ = K * Real.exp (-(χ - 4 * ε) * (n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hinner_le1 : (sl2Inner2 (v n) v_lim) ^ 2 ≤ 1 := by
      have hlag := sl2Lagrange (v n) v_lim
      rw [sl2NormSq2_minStretchDir, hv_spec.1, mul_one] at hlag
      linarith [sq_nonneg (sl2Det2 (v n) v_lim)]
    have hsq_ub : sl2NormSq2 (sl2MatApp (T_seq n) v_lim) ≤
        (1 + K ^ 2) * (Real.exp (-(χ - 4 * ε) * (n : ℝ))) ^ 2 := by
      rw [sl2NormSq2_matApp_eq_svd (hT_det n) v_lim]
      have hs := pow_le_pow_left₀ (by positivity) hTn_inv_ub 2
      have ht1 : (sl2Inner2 (v n) v_lim) ^ 2 * ((sl2OpNorm (T_seq n))⁻¹) ^ 2 ≤
          (Real.exp (-(χ - 4 * ε) * (n : ℝ))) ^ 2 := by
        nlinarith [sq_nonneg (sl2Inner2 (v n) v_lim)]
      have ht2 : (sl2Det2 (v n) v_lim) ^ 2 * (sl2OpNorm (T_seq n)) ^ 2 ≤
          K ^ 2 * (Real.exp (-(χ - 4 * ε) * (n : ℝ))) ^ 2 := by
        have heq : (sl2Det2 (v n) v_lim) ^ 2 * (sl2OpNorm (T_seq n)) ^ 2 =
            (|sl2Det2 (v n) v_lim| * sl2OpNorm (T_seq n)) ^ 2 := by rw [mul_pow, sq_abs]
        rw [heq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hprod_ub 2
      linarith
    have hub_norm : sl2Norm2 (sl2MatApp (T_seq n) v_lim) ≤
        Real.sqrt (1 + K ^ 2) * Real.exp (-(χ - 4 * ε) * (n : ℝ)) := by
      rw [← Real.sqrt_sq (Real.exp_nonneg _), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hsq_ub
    have hub_log : Real.log (sl2Norm2 (sl2MatApp (T_seq n) v_lim)) / (n : ℝ) < -χ + δ := by
      have hl := Real.log_le_log (lt_of_lt_of_le (inv_pos.mpr hTn_pos) hlow_norm) hub_norm
      rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_sqrt (by positivity)] at hl
      have hdiv : Real.log (sl2Norm2 (sl2MatApp (T_seq n) v_lim)) / (n : ℝ) ≤
          (Real.log (1 + K ^ 2) / 2) / (n : ℝ) - (χ - 4 * ε) := by
        rw [div_le_iff₀ hn_pos]
        calc Real.log (sl2Norm2 (sl2MatApp (T_seq n) v_lim))
            ≤ Real.log (1 + K ^ 2) / 2 + -(χ - 4 * ε) * (n : ℝ) := hl
          _ = ((Real.log (1 + K ^ 2) / 2) / (n : ℝ) - (χ - 4 * ε)) * (n : ℝ) := by
              field_simp [hn_pos.ne']; ring
      have hpos_log : 0 < Real.log (1 + K ^ 2) := Real.log_pos (by nlinarith)
      have hK_half : (Real.log (1 + K ^ 2) / 2) / (n : ℝ) < δ - 4 * ε :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hn_pos.le) hK_small
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlow_log, hT_ball.2, min_le_right ε (δ / 2)], by linarith [hub_log]⟩
  · intro u hu hdet_ne
    have hdet_pos : 0 < |sl2Det2 v_lim u| := abs_pos.mpr hdet_ne
    have hdet_lim : Tendsto (fun n => 2 * |sl2Det2 (v n) u|) atTop
        (𝓝 (2 * |sl2Det2 v_lim u|)) := by
      have hcont : Continuous fun z : ℝ × ℝ => sl2Norm2 (z - projDouble u) := by
        unfold sl2Norm2 sl2NormSq2; fun_prop
      have ht := (hcont.tendsto q_inf).comp hq_lim
      rw [← hv_spec.2, sl2Norm2_projDouble_sub hv_spec.1 hu] at ht
      exact ht.congr fun n => sl2Norm2_projDouble_sub (sl2NormSq2_minStretchDir (T_seq n)) hu
    obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
      (hdet_lim.eventually (lt_mem_nhds (by linarith : |sl2Det2 v_lim u| < 2 * |sl2Det2 v_lim u|)))
    have hlb_lim : Tendsto
        (fun n : ℕ => Real.log (|sl2Det2 v_lim u| / 2) / (n : ℝ) +
          Real.log (sl2OpNorm (T_seq n)) / (n : ℝ)) atTop (𝓝 χ) := by
      simpa only [zero_add] using
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hlim_T)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hlim_T ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 N₄)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := le_trans (le_max_left _ _) hn; positivity
      have h2det : |sl2Det2 v_lim u| < 2 * |sl2Det2 (v n) u| :=
        hN₄ n (le_trans (le_max_right _ _) hn)
      have hTn_pos : 0 < sl2OpNorm (T_seq n) :=
        lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hT_det n))
      have hnorm_lb : (|sl2Det2 v_lim u| / 2) * sl2OpNorm (T_seq n) ≤
          sl2Norm2 (sl2MatApp (T_seq n) u) := by
        have h1 := (le_div_iff₀ hTn_pos).mp (abs_det2_minStretchDir_le (hT_det n) u)
        nlinarith
      have hlog := Real.log_le_log (mul_pos (by positivity) hTn_pos) hnorm_lb
      rw [Real.log_mul (by positivity) hTn_pos.ne'] at hlog
      rw [← add_div]; exact div_le_div_of_nonneg_right hlog hn_pos.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hTn_pos : 0 < sl2OpNorm (T_seq n) :=
        lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hT_det n))
      have hub : sl2Norm2 (sl2MatApp (T_seq n) u) ≤ sl2OpNorm (T_seq n) := by
        simpa [sl2Norm2, hu] using sl2Norm2_matApp_le (T_seq n) u
      have hpos_u : 0 < sl2Norm2 (sl2MatApp (T_seq n) u) :=
        lt_of_lt_of_le (inv_pos.mpr hTn_pos) (sl2Norm2_matApp_ge_inv_of_unit (hT_det n) hu)
      exact div_le_div_of_nonneg_right (Real.log_le_log hpos_u hub) hn_pos.le

/-- Measure-preserving invertible `GL±(2, ℝ)` cocycle system on a finite measure space. -/
structure InvertibleSL2System (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  isFinite : IsFiniteMeasure μ
  T : X → X
  T_inv : X → X
  measurable_T : Measurable T
  measurable_T_inv : Measurable T_inv
  hT : MeasurePreserving T μ μ
  G₀ : Set X
  measurableSet_G₀ : MeasurableSet G₀
  ae_G₀ : ∀ᵐ x ∂μ, x ∈ G₀
  mapsTo_T : ∀ x ∈ G₀, T x ∈ G₀
  mapsTo_T_inv : ∀ x ∈ G₀, T_inv x ∈ G₀
  left_inv : ∀ x ∈ G₀, T_inv (T x) = x
  right_inv : ∀ x ∈ G₀, T (T_inv x) = x
  M : X → Matrix (Fin 2) (Fin 2) ℝ
  measurable_M : Measurable M
  det_sq_one : ∀ x ∈ G₀, (M x).det ^ 2 = 1
  integrable_log_norm : Integrable (G₀.indicator fun x => Real.log (sl2OpNorm (M x))) μ

namespace InvertibleSL2System
variable {X : Type*} [MeasurableSpace X] (S : InvertibleSL2System X)
attribute [instance] InvertibleSL2System.isFinite

lemma hT_inv : MeasurePreserving S.T_inv S.μ S.μ := by
  refine ⟨S.measurable_T_inv, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply S.measurable_T_inv hA,
    ← S.hT.measure_preimage (hA.preimage S.measurable_T_inv).nullMeasurableSet]
  refine measure_congr (S.ae_G₀.mono fun x hx => ?_)
  simp only [mem_preimage, S.left_inv x hx]

/-- Cleaned forward matrix cocycle equal to `1` off `G₀` (`det² = 1` everywhere). -/
noncomputable def M_clean (x : X) : Matrix (Fin 2) (Fin 2) ℝ :=
  open scoped Classical in if x ∈ S.G₀ then S.M x else 1
/-- Backward one-step matrix cocycle `(M_clean (T_inv x))⁻¹`. -/
noncomputable def M_bwd (x : X) : Matrix (Fin 2) (Fin 2) ℝ := sl2DetInv (S.M_clean (S.T_inv x))
lemma measurable_M_clean : Measurable S.M_clean :=
  Measurable.ite S.measurableSet_G₀ S.measurable_M measurable_const
lemma measurable_M_bwd : Measurable S.M_bwd :=
  measurable_sl2DetInv_comp (S.measurable_M_clean.comp S.measurable_T_inv)
lemma det_sq_M_clean (x : X) : (S.M_clean x).det ^ 2 = 1 := by
  dsimp only [M_clean]; split_ifs with hx
  · exact S.det_sq_one x hx
  · simp
lemma det_sq_M_bwd (x : X) : (S.M_bwd x).det ^ 2 = 1 := by
  have hc := S.det_sq_M_clean (S.T_inv x)
  have hne : (S.M_clean (S.T_inv x)).det ≠ 0 := fun h0 => by rw [h0] at hc; norm_num at hc
  dsimp only [M_bwd]; rw [sl2DetInv_eq_inv hc]
  have h1 : (S.M_clean (S.T_inv x) * (S.M_clean (S.T_inv x))⁻¹).det ^ 2 = 1 := by
    rw [(sl2Mat_mul_inv hne).1]; simp
  rwa [Matrix.det_mul, mul_pow, hc, one_mul] at h1
lemma iter_T_mem_G₀ {x : X} (hx : x ∈ S.G₀) (n : ℕ) : S.T^[n] x ∈ S.G₀ := by
  induction n with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact S.mapsTo_T _ ih
lemma iter_T_inv_mem_G₀ {x : X} (hx : x ∈ S.G₀) (n : ℕ) : S.T_inv^[n] x ∈ S.G₀ := by
  induction n with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact S.mapsTo_T_inv _ ih
lemma cocycleFwd_M_clean_eq {x : X} (hx : x ∈ S.G₀) (n : ℕ) :
    cocycleFwd S.T S.M_clean x n = cocycleFwd S.T S.M x n := by
  induction n with
  | zero => rfl
  | succ n ih => have hxn := S.iter_T_mem_G₀ hx n; dsimp only [cocycleFwd, M_clean]; split_ifs; rw [ih]

lemma cocycleFwd_bwd_eq_inv {x : X} (hx : x ∈ S.G₀) (n : ℕ) :
    cocycleFwd S.T_inv S.M_bwd (S.T^[n] x) n = (cocycleFwd S.T S.M_clean x n)⁻¹ := by
  induction n with
  | zero => simp [cocycleFwd]
  | succ n ih =>
    have hxn := S.iter_T_mem_G₀ hx n
    rw [show n + 1 = 1 + n by omega, cocycleFwd_add S.T_inv S.M_bwd _ 1 n]
    have h1 : S.T_inv^[1] (S.T^[1 + n] x) = S.T^[n] x := by
      rw [Function.iterate_one, show 1 + n = n + 1 by omega, Function.iterate_succ_apply',
        S.left_inv _ hxn]
    have hc1 : cocycleFwd S.T_inv S.M_bwd (S.T^[1 + n] x) 1 = (S.M_clean (S.T^[n] x))⁻¹ := by
      dsimp only [cocycleFwd]; rw [Function.iterate_zero, id_eq, Matrix.mul_one]
      rw [show 1 + n = n + 1 by omega, Function.iterate_succ_apply']
      dsimp only [M_bwd]; rw [S.left_inv _ hxn, sl2DetInv_eq_inv (S.det_sq_M_clean _)]
    rw [h1, hc1, ih, show 1 + n = n + 1 by omega]
    dsimp only [cocycleFwd]
    have hdA := S.det_sq_M_clean (S.T^[n] x)
    have hdB := det_sq_cocycleFwd S.T S.det_sq_M_clean x n
    have hneA : (S.M_clean (S.T^[n] x)).det ≠ 0 := fun h => by rw [h] at hdA; norm_num at hdA
    have hneB : (cocycleFwd S.T S.M_clean x n).det ≠ 0 := fun h => by rw [h] at hdB; norm_num at hdB
    have hneAB : (S.M_clean (S.T^[n] x) * cocycleFwd S.T S.M_clean x n).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero hneA hneB
    calc (cocycleFwd S.T S.M_clean x n)⁻¹ * (S.M_clean (S.T^[n] x))⁻¹
        = ((cocycleFwd S.T S.M_clean x n)⁻¹ * (S.M_clean (S.T^[n] x))⁻¹) *
            ((S.M_clean (S.T^[n] x) * cocycleFwd S.T S.M_clean x n) *
             (S.M_clean (S.T^[n] x) * cocycleFwd S.T S.M_clean x n)⁻¹) := by
          rw [(sl2Mat_mul_inv hneAB).1, Matrix.mul_one]
      _ = ((cocycleFwd S.T S.M_clean x n)⁻¹ *
            ((S.M_clean (S.T^[n] x))⁻¹ * S.M_clean (S.T^[n] x)) *
            cocycleFwd S.T S.M_clean x n) *
           (S.M_clean (S.T^[n] x) * cocycleFwd S.T S.M_clean x n)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (S.M_clean (S.T^[n] x) * cocycleFwd S.T S.M_clean x n)⁻¹ := by
          rw [(sl2Mat_mul_inv hneA).2, Matrix.mul_one, (sl2Mat_mul_inv hneB).2, Matrix.one_mul]

/-- Subadditive log-operator-norm cocycle associated to any `GL±(2, ℝ)` map/matrix pair. -/
noncomputable def logNormCocycle (f : X → X) (hf : Measurable f)
    (A : X → Matrix (Fin 2) (Fin 2) ℝ) (hA : Measurable A) (hd : ∀ x, (A x).det ^ 2 = 1) :
    SubadditiveCocycle X f where
  val n x := Real.log (sl2OpNorm (cocycleFwd f A x n))
  val_zero x := by simp [cocycleFwd, sl2OpNorm_one]
  measurable n := Real.measurable_log.comp
    (measurable_sl2OpNorm.comp (measurable_cocycleFwd hf hA n))
  nonneg n x := Real.log_nonneg (sl2OpNorm_ge_one_of_det_sq_one (det_sq_cocycleFwd f hd x n))
  subadd m n x := by
    rw [cocycleFwd_add]
    have h1 := lt_of_lt_of_le zero_lt_one
      (sl2OpNorm_ge_one_of_det_sq_one (det_sq_cocycleFwd f hd (f^[m] x) n))
    have h2 := lt_of_lt_of_le zero_lt_one
      (sl2OpNorm_ge_one_of_det_sq_one (det_sq_cocycleFwd f hd x m))
    have hdet_mul : (cocycleFwd f A (f^[m] x) n * cocycleFwd f A x m).det ^ 2 = 1 := by
      have hd1 := det_sq_cocycleFwd f hd (f^[m] x) n
      have hd2 := det_sq_cocycleFwd f hd x m
      rw [Matrix.det_mul, mul_pow, hd1, hd2, mul_one]
    have h3 := lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hdet_mul)
    calc Real.log (sl2OpNorm (cocycleFwd f A (f^[m] x) n * cocycleFwd f A x m))
        ≤ Real.log (sl2OpNorm (cocycleFwd f A (f^[m] x) n) * sl2OpNorm (cocycleFwd f A x m)) :=
          Real.log_le_log h3 (sl2OpNorm_mul_le _ _)
      _ = Real.log (sl2OpNorm (cocycleFwd f A x m)) +
            Real.log (sl2OpNorm (cocycleFwd f A (f^[m] x) n)) := by
          rw [Real.log_mul h1.ne' h2.ne', add_comm]

noncomputable def fwdCocycle : SubadditiveCocycle X S.T :=
  logNormCocycle S.T S.measurable_T S.M_clean S.measurable_M_clean S.det_sq_M_clean
noncomputable def bwdCocycle : SubadditiveCocycle X S.T_inv :=
  logNormCocycle S.T_inv S.measurable_T_inv S.M_bwd S.measurable_M_bwd S.det_sq_M_bwd
/-- Pointwise asymptotic Lyapunov exponent `χ(x) ≥ 0`. -/
noncomputable def chi (x : X) : ℝ := S.fwdCocycle.rate x
lemma measurable_chi : Measurable S.chi := S.fwdCocycle.measurable_rate
lemma chi_nonneg (x : X) : 0 ≤ S.chi x := S.fwdCocycle.rate_nonneg x

lemma integrable_fwd1 : Integrable (S.fwdCocycle.val 1) S.μ := by
  refine S.integrable_log_norm.congr (Eventually.of_forall fun x => ?_)
  dsimp only [fwdCocycle, logNormCocycle, cocycleFwd, M_clean]
  rw [Function.iterate_zero, id_eq, Matrix.mul_one]
  classical
  by_cases hx : x ∈ S.G₀ <;> simp [hx, sl2OpNorm_one]
lemma bwd1_eq_fwd1_comp (y : X) : S.bwdCocycle.val 1 y = S.fwdCocycle.val 1 (S.T_inv y) := by
  dsimp only [bwdCocycle, fwdCocycle, logNormCocycle, cocycleFwd, M_bwd]
  simp only [Function.iterate_zero, id_eq, Matrix.mul_one,
    sl2DetInv_eq_inv (S.det_sq_M_clean _), sl2OpNorm_inv_of_det_sq_one (S.det_sq_M_clean _)]
lemma integrable_bwd1 : Integrable (S.bwdCocycle.val 1) S.μ :=
  (S.hT_inv.integrable_comp_of_integrable S.integrable_fwd1).congr
    (Eventually.of_forall fun y => (S.bwd1_eq_fwd1_comp y).symm)
lemma bwd_val_comp_eq {x : X} (hx : x ∈ S.G₀) (n : ℕ) :
    S.bwdCocycle.val n (S.T^[n] x) = S.fwdCocycle.val n x := by
  dsimp only [bwdCocycle, fwdCocycle, logNormCocycle]
  rw [S.cocycleFwd_bwd_eq_inv hx n,
    sl2OpNorm_inv_of_det_sq_one (det_sq_cocycleFwd S.T S.det_sq_M_clean x n)]
lemma integrable_chi : Integrable S.chi S.μ :=
  S.fwdCocycle.integrable_rate S.hT S.integrable_fwd1

/-- Forward and backward Kingman rates agree `μ`-a.e. (`R18` L73–75). -/
lemma ae_bwd_rate_eq_chi : ∀ᵐ x ∂S.μ, S.bwdCocycle.rate x = S.chi x := by
  have hbwd_inv_T : ∀ᵐ x ∂S.μ, S.bwdCocycle.rate (S.T x) = S.bwdCocycle.rate x := by
    filter_upwards [S.ae_G₀,
      S.hT.quasiMeasurePreserving.ae (S.bwdCocycle.ae_rate_shift S.hT_inv S.integrable_bwd1)]
      with x hx hinv
    rwa [S.left_inv x hx, eq_comm] at hinv
  have hbwd_iter : ∀ᵐ x ∂S.μ, ∀ n : ℕ, S.bwdCocycle.rate (S.T^[n] x) = S.bwdCocycle.rate x := by
    have hall := ae_all_iff.mpr fun k => (S.hT.iterate k).quasiMeasurePreserving.ae hbwd_inv_T
    filter_upwards [hall] with x hx n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hx n, ih]
  have hl1_fwd := (S.fwdCocycle.tendsto_integral_average S.hT S.integrable_fwd1).2
  have hl1_bwd := (S.bwdCocycle.tendsto_integral_average S.hT_inv S.integrable_bwd1).2
  have hint_bwd := S.bwdCocycle.integrable_rate S.hT_inv S.integrable_bwd1
  have hdiff_le : ∀ n : ℕ, ∫ x, |S.bwdCocycle.rate x - S.chi x| ∂S.μ ≤
      (∫ x, |S.fwdCocycle.val (n + 1) x / ((n + 1 : ℕ) : ℝ) - S.chi x| ∂S.μ) +
      (∫ y, |S.bwdCocycle.val (n + 1) y / ((n + 1 : ℕ) : ℝ) - S.bwdCocycle.rate y| ∂S.μ) := by
    intro n
    let g_obs (y : X) : ℝ := |S.bwdCocycle.val (n + 1) y / ((n + 1 : ℕ) : ℝ) - S.bwdCocycle.rate y|
    have hg_meas : Measurable g_obs :=
      (((S.bwdCocycle.measurable (n + 1)).div_const _).sub S.bwdCocycle.measurable_rate).norm
    have hcomp_eq : (∫ y, g_obs y ∂S.μ) =
        ∫ x, |S.fwdCocycle.val (n + 1) x / ((n + 1 : ℕ) : ℝ) - S.bwdCocycle.rate x| ∂S.μ := by
      rw [← integral_comp_measurePreserving (S.hT.iterate (n + 1)) hg_meas.aestronglyMeasurable]
      refine integral_congr_ae (by
        filter_upwards [S.ae_G₀, hbwd_iter] with x hx hiter
        dsimp only [g_obs]; rw [S.bwd_val_comp_eq hx (n + 1), hiter (n + 1)])
    change _ ≤ _ + ∫ y, g_obs y ∂S.μ; rw [hcomp_eq]
    have havg_int : Integrable (fun x => S.fwdCocycle.val (n + 1) x / ((n + 1 : ℕ) : ℝ)) S.μ :=
      (S.fwdCocycle.integrable_val S.hT S.integrable_fwd1 (n + 1)).div_const _
    have hf1 : Integrable
        (fun x => |S.fwdCocycle.val (n + 1) x / ((n + 1 : ℕ) : ℝ) - S.chi x|) S.μ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (havg_int.sub S.integrable_chi).norm
    have hf2 : Integrable
        (fun x => |S.fwdCocycle.val (n + 1) x / ((n + 1 : ℕ) : ℝ) - S.bwdCocycle.rate x|) S.μ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (havg_int.sub hint_bwd).norm
    rw [← integral_add hf1 hf2]
    refine integral_mono (hint_bwd.sub S.integrable_chi).norm (hf1.add hf2) fun x => ?_
    dsimp only [Pi.add_apply, Real.norm_eq_abs]
    exact (abs_sub_le (S.bwdCocycle.rate x)
      (S.fwdCocycle.val (n + 1) x / ((n + 1 : ℕ) : ℝ)) (S.chi x)).trans
      (by rw [abs_sub_comm (S.bwdCocycle.rate x), add_comm])
  have hsum0 : Tendsto (fun n : ℕ =>
      (∫ x, |S.fwdCocycle.val (n + 1) x / ((n + 1 : ℕ) : ℝ) - S.chi x| ∂S.μ) +
      (∫ y, |S.bwdCocycle.val (n + 1) y / ((n + 1 : ℕ) : ℝ) - S.bwdCocycle.rate y| ∂S.μ))
      atTop (𝓝 0) := by dsimp only [chi]; simpa only [add_zero] using hl1_fwd.add hl1_bwd
  have hzero : ∫ x, |S.bwdCocycle.rate x - S.chi x| ∂S.μ = 0 :=
    le_antisymm (ge_of_tendsto' hsum0 hdiff_le) (integral_nonneg fun _ => abs_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    (hint_bwd.sub S.integrable_chi).norm).mp hzero
  filter_upwards [hae0] with x hx; exact sub_eq_zero.mp (abs_eq_zero.mp hx)

end InvertibleSL2System
end SmallParameterStandardMap.TwoPeak.R18
