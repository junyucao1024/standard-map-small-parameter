module

public import SmallParameterStandardMap.Convergence.R27.Step4b_ChartCutoffs

@[expose] public section

/-!
# R27 Step 4c (`R25` Part 2a Subsequence & Tightness): Normalized Jet, Montel, & Polynomial Extraction

Formalizes the first half of the fixed-base contradiction argument of `R25` Proof L101–116
(equation `(1)`):
1. Elementary polynomial Lipschitz bounds, real-analytic continuation of zero from subintervals,
   and `2 × 2` determinant perturbation helpers.
2. Joint Borel measurability (`LocalLipAt`) of the local Lipschitz jet condition in `(h, r)`.
3. Simultaneous compactness extraction (`extract_tight_subseq_on_piece`) of a unit jet limit
   `v_star`, a holomorphic box limit `Ψ` (with uniform `0, 1, 2`-order complex derivative limits),
   and a tight polynomial coefficient limit `c_star` along a violating sequence on a cutoff piece.
-/

namespace SmallParameterStandardMap.R27.Step4

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset Polynomial
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3

/-! ## 1. Polynomial, analytic-continuation, determinant, and uniform-marginal helpers -/

lemma coeffsOfPoly_polyOfCoeffs {q : ℕ} (c : Fin (q + 1) → ℝ) :
    coeffsOfPoly q (polyOfCoeffs c) = c := by
  ext j
  simp only [coeffsOfPoly, polyOfCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; have hne : j.val ≠ l.val := fun h => hl (Fin.ext h.symm); simp [hne]
  · intro habs; exact False.elim (habs (Finset.mem_univ j))

lemma abs_pow_sub_pow_le {R : ℝ} (hR : 0 ≤ R) (m : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc (-R) R) (hs₂ : s₂ ∈ Icc (-R) R) :
    |s₂ ^ m - s₁ ^ m| ≤ (m : ℝ) * (R + 1) ^ m * |s₂ - s₁| := by
  have hs1_bd : |s₁| ≤ R + 1 := (abs_le.mpr hs₁).trans (by linarith)
  have hs2_bd : |s₂| ≤ R + 1 := (abs_le.mpr hs₂).trans (by linarith)
  have hR1 : 1 ≤ R + 1 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
      have hdecomp : s₂ ^ (m + 1) - s₁ ^ (m + 1) = (s₂ - s₁) * s₂ ^ m + s₁ * (s₂ ^ m - s₁ ^ m) := by
        ring
      have hpow2 : |s₂ ^ m| ≤ (R + 1) ^ (m + 1) := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg s₂) hs2_bd m).trans
          (pow_le_pow_right₀ hR1 (Nat.le_succ m))
      calc |s₂ ^ (m + 1) - s₁ ^ (m + 1)|
          ≤ |(s₂ - s₁) * s₂ ^ m| + |s₁ * (s₂ ^ m - s₁ ^ m)| := by rw [hdecomp]; exact abs_add_le _ _
        _ = |s₂ - s₁| * |s₂ ^ m| + |s₁| * |s₂ ^ m - s₁ ^ m| := by rw [abs_mul, abs_mul]
        _ ≤ |s₂ - s₁| * (R + 1) ^ (m + 1) + (R + 1) * ((m : ℝ) * (R + 1) ^ m * |s₂ - s₁|) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _))
              (mul_le_mul hs1_bd ih (abs_nonneg _) (by positivity))
        _ = ((m + 1 : ℕ) : ℝ) * (R + 1) ^ (m + 1) * |s₂ - s₁| := by push_cast; ring

lemma abs_eval_polyOfCoeffs_sub_arg_le {q : ℕ} {R : ℝ} (hR : 0 ≤ R) (c : Fin (q + 1) → ℝ)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (-R) R) (hs₂ : s₂ ∈ Icc (-R) R) :
    |(polyOfCoeffs c).eval s₂ - (polyOfCoeffs c).eval s₁| ≤
      ((q + 1 : ℝ) ^ 2 * (R + 1) ^ q) * ‖c‖ * |s₂ - s₁| := by
  have hR1 : 1 ≤ R + 1 := by linarith
  simp only [eval_polyOfCoeffs, ← Finset.sum_sub_distrib, ← mul_sub]
  calc |∑ j : Fin (q + 1), c j * (s₂ ^ j.val - s₁ ^ j.val)|
      ≤ ∑ j : Fin (q + 1), |c j| * |s₂ ^ j.val - s₁ ^ j.val| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _))
    _ ≤ ∑ _j : Fin (q + 1), ‖c‖ * (((q : ℝ) + 1) * (R + 1) ^ q * |s₂ - s₁|) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul (norm_le_pi_norm c j) ?_ (abs_nonneg _) (norm_nonneg _)
        refine (abs_pow_sub_pow_le hR j.val hs₁ hs₂).trans ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (abs_nonneg _)
        · exact_mod_cast j.isLt.le
        · exact pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp j.isLt)
    _ = ((q + 1 : ℝ) ^ 2 * (R + 1) ^ q) * ‖c‖ * |s₂ - s₁| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

lemma abs_eval_polyOfCoeffs_sub_coeff_le {q : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (c₁ c₂ : Fin (q + 1) → ℝ) {t : ℝ} (ht : t ∈ Icc (-R) R) :
    |(polyOfCoeffs c₂).eval t - (polyOfCoeffs c₁).eval t| ≤
      ((q + 1 : ℝ) * (R + 1) ^ q) * ‖c₂ - c₁‖ := by
  have ht_bd : |t| ≤ R + 1 := (abs_le.mpr ht).trans (by linarith)
  have hR1 : 1 ≤ R + 1 := by linarith
  simp only [eval_polyOfCoeffs, ← Finset.sum_sub_distrib, ← sub_mul]
  calc |∑ j : Fin (q + 1), (c₂ j - c₁ j) * t ^ j.val|
      ≤ ∑ j : Fin (q + 1), |c₂ j - c₁ j| * |t| ^ j.val :=
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
          rw [abs_mul, abs_pow]))
    _ ≤ ∑ _j : Fin (q + 1), ‖c₂ - c₁‖ * (R + 1) ^ q := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul (norm_le_pi_norm (c₂ - c₁) j) ?_
          (pow_nonneg (abs_nonneg t) _) (norm_nonneg _)
        exact (pow_le_pow_left₀ (abs_nonneg t) ht_bd j.val).trans
          (pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp j.isLt))
    _ = ((q + 1 : ℝ) * (R + 1) ^ q) * ‖c₂ - c₁‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

lemma analyticOnNhd_polyOfCoeffs {q : ℕ} (c : Fin (q + 1) → ℝ) (U : Set ℝ) :
    AnalyticOnNhd ℝ (fun t => (polyOfCoeffs c).eval t) U := by
  have heq : (fun t => (polyOfCoeffs c).eval t) =
      ∑ j : Fin (q + 1), fun t : ℝ => c j * t ^ j.val := by ext t; simp [eval_polyOfCoeffs]
  rw [heq]; intro t _
  exact Finset.analyticAt_sum Finset.univ fun j _ =>
    analyticAt_const.mul (analyticAt_id.pow j.val)

lemma analyticOnNhd_prodMk {U : Set ℝ} {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun x => (f x, g x)) U := fun x hx =>
  ((((ContinuousLinearMap.inl ℝ ℝ ℝ).analyticAt (𝕜 := ℝ) (f x)).comp (hf x hx)).add
    (((ContinuousLinearMap.inr ℝ ℝ ℝ).analyticAt (𝕜 := ℝ) (g x)).comp (hg x hx))).congr
    (Eventually.of_forall fun y => by ext <;> simp)

/-- Real-analytic continuation of zero from a nonempty subinterval `Ioo a b ⊆ Ioo α β`. -/
lemma analyticOnNhd_eq_zero_of_eq_zero_on_sub_Ioo {α β a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ Ioo α β) {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioo α β))
    (h0 : ∀ x ∈ Ioo a b, f x = 0) :
    ∀ x ∈ Ioo α β, f x = 0 := by
  let z₀ : ℝ := (a + b) / 2
  have hz₀_ab : z₀ ∈ Ioo a b := ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  have hfreq : ∃ᶠ x : ℝ in 𝓝[≠] z₀, f x = (0 : ℝ → ℝ) x := by
    rw [Filter.frequently_iff]; intro W hW; rw [mem_nhdsWithin] at hW
    obtain ⟨U, hU_open, hzU, hUW⟩ := hW
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hzU
    let ε := min (δ / 2) ((b - a) / 4)
    have hε : 0 < ε := lt_min (half_pos hδ) (by linarith)
    refine ⟨z₀ + ε, hUW ⟨hball ?_, Set.mem_compl_singleton_iff.mpr (by linarith)⟩,
      h0 _ ⟨by dsimp [z₀]; linarith [min_le_right (δ / 2) ((b - a) / 4)],
        by dsimp [z₀]; linarith [min_le_right (δ / 2) ((b - a) / 4)]⟩⟩
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  exact hf.eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_const)
    isPreconnected_Ioo (hsub hz₀_ab) hfreq

lemma measurable_ite_of_continuousOn_open {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : ContinuousOn g U) : Measurable (fun x => if x ∈ U then g x else 0) := by
  refine Measurable.of_comap_le ?_
  conv_lhs => rw [Real.measurableSpace, Real.borel_eq_generateFrom_Iic_rat]
  rw [MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le fun _ hs => ?_
  rcases hs with ⟨s, hs_mem, rfl⟩
  obtain ⟨q, hq_eq⟩ := Set.mem_iUnion.mp hs_mem
  rw [Set.mem_singleton_iff] at hq_eq; subst hq_eq
  have hmeas_le : MeasurableSet (U ∩ g ⁻¹' Iic (q : ℝ)) := by
    have heq : U ∩ g ⁻¹' Iic (q : ℝ) = U \ (U ∩ g ⁻¹' Ioi (q : ℝ)) := by ext x; simp [not_lt]
    rw [heq]; exact hU.measurableSet.diff (hg.isOpen_inter_preimage hU isOpen_Ioi).measurableSet
  by_cases hq : (0 : ℝ) ≤ (q : ℝ)
  · have heq : (fun x => if x ∈ U then g x else 0) ⁻¹' Iic (q : ℝ) =
        Uᶜ ∪ (U ∩ g ⁻¹' Iic (q : ℝ)) := by ext x; by_cases hx : x ∈ U <;> simp [hx, hq]
    rw [heq]; exact hU.measurableSet.compl.union hmeas_le
  · have heq : (fun x => if x ∈ U then g x else 0) ⁻¹' Iic (q : ℝ) = U ∩ g ⁻¹' Iic (q : ℝ) := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, hq]
    rw [heq]; exact hmeas_le

lemma volume_eq_mul_unifIoo_preimage {α : Type*} [MeasurableSpace α]
    {ν : Measure (ℝ × α)} {a b : ℝ} (hab : a < b)
    (hunif : ν.map Prod.fst = unifIooMeasure a b)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioo a b) :
    volume S = ENNReal.ofReal (b - a) * ν (Prod.fst ⁻¹' S) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [← Measure.map_apply measurable_fst hS_meas, hunif, unifIooMeasure_of_lt hab,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS_meas,
    Set.inter_eq_self_of_subset_left hS_sub, ← mul_assoc,
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

lemma det2R_div_eq_sub_smul (u v : ℝ × ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    det2R u v / ρ = det2R u (ρ⁻¹ • (v - u)) := by
  unfold det2R; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  field_simp; ring

lemma abs_det2R_sub_le (u w₁ w₂ : ℝ × ℝ) :
    |det2R u w₁ - det2R u w₂| ≤ 2 * ‖u‖ * ‖w₁ - w₂‖ := by
  have heq : det2R u w₁ - det2R u w₂ = u.1 * (w₁.2 - w₂.2) - u.2 * (w₁.1 - w₂.1) := by
    unfold det2R; ring
  have hu1 : |u.1| ≤ ‖u‖ := by simp [Prod.norm_def]
  have hu2 : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def]
  have hw1 : |w₁.1 - w₂.1| ≤ ‖w₁ - w₂‖ := by simp [Prod.norm_def]
  have hw2 : |w₁.2 - w₂.2| ≤ ‖w₁ - w₂‖ := by simp [Prod.norm_def]
  calc |det2R u w₁ - det2R u w₂|
      ≤ |u.1 * (w₁.2 - w₂.2)| + |u.2 * (w₁.1 - w₂.1)| := by rw [heq]; exact abs_sub _ _
    _ = |u.1| * |w₁.2 - w₂.2| + |u.2| * |w₁.1 - w₂.1| := by rw [abs_mul, abs_mul]
    _ ≤ ‖u‖ * ‖w₁ - w₂‖ + ‖u‖ * ‖w₁ - w₂‖ :=
        add_le_add (mul_le_mul hu1 hw2 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hu2 hw1 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖u‖ * ‖w₁ - w₂‖ := by ring

lemma ae_eq_on_Ioo_of_close_in_volume {a b : ℝ} {X : ℕ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      volume { t ∈ Ioo a b | δ ≤ |X m t - f₁ t| } ≤ ENNReal.ofReal ε)
    (h₂ : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      volume { t ∈ Ioo a b | δ ≤ |X m t - f₂ t| } ≤ ENNReal.ofReal ε) :
    volume { t ∈ Ioo a b | f₁ t ≠ f₂ t } = 0 := by
  have hcov : { t ∈ Ioo a b | f₁ t ≠ f₂ t } ⊆
      ⋃ k : ℕ, { t ∈ Ioo a b | 1 / ((k : ℝ) + 1) ≤ |f₁ t - f₂ t| } := by
    intro t ⟨ht, hne⟩
    have hpos : 0 < |f₁ t - f₂ t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |f₁ t - f₂ t|)
    refine Set.mem_iUnion.mpr ⟨k, ht, ?_⟩
    have hlt : 1 / |f₁ t - f₂ t| < (k : ℝ) + 1 := lt_trans hk (by linarith)
    have hmul : 1 < ((k : ℝ) + 1) * |f₁ t - f₂ t| := (div_lt_iff₀ hpos).mp hlt
    rw [div_le_iff₀ (by positivity), mul_comm]; exact hmul.le
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  let δ : ℝ := (1 / ((k : ℝ) + 1)) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine le_antisymm (le_of_forall_pos_le_add fun ε' hε' => ?_) (by positivity)
  rw [zero_add]
  by_cases htop : ε' = ⊤
  · rw [htop]; exact le_top
  · have hε_pos : 0 < ε'.toReal / 2 := half_pos (ENNReal.toReal_pos hε'.ne' htop)
    obtain ⟨N₁, hN₁⟩ := h₁ δ (ε'.toReal / 2) hδ hε_pos
    obtain ⟨N₂, hN₂⟩ := h₂ δ (ε'.toReal / 2) hδ hε_pos
    let m := max N₁ N₂
    have hsub : { t ∈ Ioo a b | 1 / ((k : ℝ) + 1) ≤ |f₁ t - f₂ t| } ⊆
        { t ∈ Ioo a b | δ ≤ |X m t - f₁ t| } ∪ { t ∈ Ioo a b | δ ≤ |X m t - f₂ t| } := by
      intro t ⟨ht, hge⟩
      have htri : |f₁ t - f₂ t| ≤ |X m t - f₁ t| + |X m t - f₂ t| := by
        calc |f₁ t - f₂ t| = |(X m t - f₂ t) - (X m t - f₁ t)| := by ring_nf
          _ ≤ |X m t - f₂ t| + |X m t - f₁ t| := abs_sub _ _
          _ = |X m t - f₁ t| + |X m t - f₂ t| := add_comm _ _
      by_contra hnot
      have hnot1 : ¬ (t ∈ Ioo a b ∧ δ ≤ |X m t - f₁ t|) := fun h => hnot (Or.inl h)
      have hnot2 : ¬ (t ∈ Ioo a b ∧ δ ≤ |X m t - f₂ t|) := fun h => hnot (Or.inr h)
      have h1 : |X m t - f₁ t| < δ := lt_of_not_ge fun hge' => hnot1 ⟨ht, hge'⟩
      have h2 : |X m t - f₂ t| < δ := lt_of_not_ge fun hge' => hnot2 ⟨ht, hge'⟩
      dsimp [δ] at h1 h2; linarith
    calc volume { t ∈ Ioo a b | 1 / ((k : ℝ) + 1) ≤ |f₁ t - f₂ t| }
        ≤ volume { t ∈ Ioo a b | δ ≤ |X m t - f₁ t| } +
            volume { t ∈ Ioo a b | δ ≤ |X m t - f₂ t| } :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (ε'.toReal / 2) + ENNReal.ofReal (ε'.toReal / 2) :=
          add_le_add (hN₁ m (le_max_left _ _)) (hN₂ m (le_max_right _ _))
      _ = ε' := by
          rw [← ENNReal.ofReal_add hε_pos.le hε_pos.le, add_halves, ENNReal.ofReal_toReal htop]

/-! ## 2. Measurable local Lipschitz jet condition (`R25` Proof L101–105, L128) -/

/-- Jointly measurable event that `(h, r) ∈ P` satisfies the local Lipschitz jet bound at integer
scale `n + 1` against `(κ₁ h)`-almost every `r'` with `(h, r') ∈ P` (`R25` eq. `(1)`, L128). -/
def LocalLipAt {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) (C₁ : R25ChartSystem R α₁)
    (P : Set (H × (ℝ × α₁))) (n : ℕ) : Set (H × (ℝ × α₁)) :=
  { hr | hr ∈ P ∧
    κ₁ hr.1 { r' | (hr.1, r') ∈ P ∧
      ‖C₁.jet r'.2 - C₁.jet hr.2.2‖ < 1 / ((n : ℝ) + 1) ∧
      ((n : ℝ) + 1) * |r'.1 - hr.2.1| < ‖C₁.jet r'.2 - C₁.jet hr.2.2‖ } = 0 }

lemma measurableSet_localLipAt {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁] (C₁ : R25ChartSystem R α₁)
    {P : Set (H × (ℝ × α₁))} (hP : MeasurableSet P) (n : ℕ) :
    MeasurableSet (LocalLipAt κ₁ C₁ P n) := by
  let X := (H × (ℝ × α₁)) × (ℝ × α₁)
  let κ₁' : Kernel (H × (ℝ × α₁)) (ℝ × α₁) := κ₁.comap Prod.fst measurable_fst
  have hjet_diff : Measurable (fun q : X => ‖C₁.jet q.2.2 - C₁.jet q.1.2.2‖) :=
    continuous_norm.measurable.comp
      ((C₁.meas_jet.comp (measurable_snd.comp measurable_snd)).sub
        (C₁.meas_jet.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hpos_diff : Measurable (fun q : X => ((n : ℝ) + 1) * |q.2.1 - q.1.2.1|) :=
    measurable_const.mul (continuous_abs.measurable.comp
      ((measurable_fst.comp measurable_snd).sub
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  let Viol : Set X :=
    { q | (q.1.1, q.2) ∈ P ∧
      ‖C₁.jet q.2.2 - C₁.jet q.1.2.2‖ < 1 / ((n : ℝ) + 1) ∧
      ((n : ℝ) + 1) * |q.2.1 - q.1.2.1| < ‖C₁.jet q.2.2 - C₁.jet q.1.2.2‖ }
  have hViol : MeasurableSet Viol :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hP).inter <|
      (measurableSet_lt hjet_diff measurable_const).inter (measurableSet_lt hpos_diff hjet_diff)
  exact hP.inter ((Kernel.measurable_kernel_prodMk_left (κ := κ₁') hViol)
    (measurableSet_singleton 0))

lemma ae_le_of_mem_localLipAt {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    {κ₁ : Kernel H (ℝ × α₁)} {C₁ : R25ChartSystem R α₁}
    {P : Set (H × (ℝ × α₁))} {n : ℕ} {h : H} {r : ℝ × α₁}
    (hmem : (h, r) ∈ LocalLipAt κ₁ C₁ P n) :
    ∀ᵐ r' ∂(κ₁ h), (h, r') ∈ P →
      ‖C₁.jet r'.2 - C₁.jet r.2‖ < 1 / ((n : ℝ) + 1) →
      ‖C₁.jet r'.2 - C₁.jet r.2‖ ≤ ((n : ℝ) + 1) * |r'.1 - r.1| := by
  rw [ae_iff]
  refine measure_mono_null (fun r' hr' => ?_) hmem.2
  push Not at hr'; exact ⟨hr'.1, hr'.2.1, hr'.2.2⟩

/-! ## 3. Simultaneous normalized-jet, Montel, and tight-polynomial extraction (`R25` L106–116) -/

/-- Along any sequence `r_seq : ℕ → ℝ × α₁` on a cutoff-chart piece around a base `r` with
`0 < ρ n = ‖jet (r_seq n) - jet r‖ < 1 / (n + 1)`, `|(r_seq n).1 - r.1| < ρ n / (n + 1)`, and
`ν₂`-full value-identity sections, extracts a strictly increasing subsequence `ψ : ℕ → ℕ` with:
- unit jet limit `v_star` (`‖v_star‖ = 1`),
- holomorphic `Ψ` on `openComplexBox R (r_k / 2)` with uniform `0, 1, 2`-derivative convergence,
- polynomial coefficient limit `c_star`, and
- dyadic 5-set subtraction bounds at every level `l`. -/
theorem extract_tight_subseq_on_piece
    {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R a₂ b₂ : ℝ} {q k : ℕ}
    (ν₂ : Measure (ℝ × α₂)) [IsProbabilityMeasure ν₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    (ha₂_lo : -R ≤ a₂) (hab₂ : a₂ < b₂) (hb₂_hi : b₂ ≤ R)
    {p₁ : ℝ × α₁ → Fin (q + 1) → ℝ} {p₂ : ℝ × α₂ → Fin (q + 1) → ℝ}
    (hp₂ : Measurable p₂)
    (hν₂_unif : ν₂.map Prod.fst = unifIooMeasure a₂ b₂)
    {M_l : ℕ → ℕ} {r : ℝ × α₁} {r_seq : ℕ → ℝ × α₁}
    (hr_prop : r.2 ∈ C₁.GoodMark ∧ r.1 ∈ Icc (-R) R ∧ C₁.chartIdx r.2 = k ∧
      ∀ l : ℕ, ν₂ { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1))
    (hseq_prop : ∀ n : ℕ,
      (r_seq n).2 ∈ C₁.GoodMark ∧ (r_seq n).1 ∈ Icc (-R) R ∧ C₁.chartIdx (r_seq n).2 = k ∧
      ∀ l : ℕ, ν₂ { b | (r_seq n, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1))
    (hr_id : ∀ᵐ b ∂ν₂,
      C₁.F_val r.2 b.1 + (polyOfCoeffs (p₁ r)).eval b.1 =
        C₂.F_val b.2 r.1 + (polyOfCoeffs (p₂ b)).eval r.1)
    (hseq_id : ∀ n : ℕ, ∀ᵐ b ∂ν₂,
      C₁.F_val (r_seq n).2 b.1 + (polyOfCoeffs (p₁ (r_seq n))).eval b.1 =
        C₂.F_val b.2 (r_seq n).1 + (polyOfCoeffs (p₂ b)).eval (r_seq n).1)
    (hρ_lt : ∀ n : ℕ, ‖C₁.jet (r_seq n).2 - C₁.jet r.2‖ < 1 / ((n : ℝ) + 1))
    (hpos_lt : ∀ n : ℕ,
      ((n : ℝ) + 1) * |(r_seq n).1 - r.1| < ‖C₁.jet (r_seq n).2 - C₁.jet r.2‖) :
    let ρ : ℕ → ℝ := fun n => ‖C₁.jet (r_seq n).2 - C₁.jet r.2‖
    let r_k : ℝ := C₁.r_chart k
    let Φ_sec : ℕ → ℂ → (Fin 5 → ℂ) :=
      fun n w => ((ρ n : ℂ))⁻¹ • (C₁.Φ_C (r_seq n).2 w - C₁.Φ_C r.2 w)
    ∃ (ψ : ℕ → ℕ) (v_star : Fin 7 → ℝ) (Ψ : ℂ → (Fin 5 → ℂ)) (c_star : Fin (q + 1) → ℝ),
      StrictMono ψ ∧
      Tendsto (fun m => ρ (ψ m)) atTop (𝓝 0) ∧
      ‖v_star‖ = 1 ∧
      Tendsto (fun m => (ρ (ψ m))⁻¹ • (C₁.jet (r_seq (ψ m)).2 - C₁.jet r.2)) atTop (𝓝 v_star) ∧
      DifferentiableOn ℂ Ψ (openComplexBox R (r_k / 2)) ∧
      (∀ w ∈ complexBox R (r_k / 2), ‖Ψ w‖ ≤ C₁.L_chart k) ∧
      TendstoUniformlyOn (Φ_sec ∘ ψ) Ψ atTop (complexBox R (r_k / 2)) ∧
      TendstoUniformlyOn (fun m => deriv (Φ_sec (ψ m))) (deriv Ψ) atTop (complexBox R (r_k / 3)) ∧
      TendstoUniformlyOn (fun m => deriv (deriv (Φ_sec (ψ m)))) (deriv (deriv Ψ)) atTop
        (complexBox R (r_k / 3)) ∧
      Tendsto (fun m => (ρ (ψ m))⁻¹ • (p₁ (r_seq (ψ m)) - p₁ r)) atTop (𝓝 c_star) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (l : ℕ) (C_lip : ℝ), 0 ≤ C_lip ∧
        (b₂ - a₂) * (5 * (1 / 2 : ℝ) ^ (l + 1)) ≤ ε ∧
        ∀ m : ℕ,
          volume { t ∈ Ioo a₂ b₂ |
            C_lip / ((ψ m : ℝ) + 1) <
              |(C₁.F_val (r_seq (ψ m)).2 t - C₁.F_val r.2 t) / ρ (ψ m) +
                (polyOfCoeffs ((ρ (ψ m))⁻¹ • (p₁ (r_seq (ψ m)) - p₁ r))).eval t| } ≤
            ENNReal.ofReal ε) := by
  have hR_pos : 0 < R := by linarith
  rcases hr_prop with ⟨hu₀, hs₀_Icc, hk₀, hcut₀⟩
  let ρ : ℕ → ℝ := fun n => ‖C₁.jet (r_seq n).2 - C₁.jet r.2‖
  have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (abs_nonneg _)) (hpos_lt n)
  have hρ_tend : Tendsto ρ atTop (𝓝 0) :=
    squeeze_zero (fun n => (hρ_pos n).le) (fun n => (hρ_lt n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs_diff : ∀ n : ℕ, |(r_seq n).1 - r.1| < ρ n / ((n : ℝ) + 1) := fun n => by
    rw [lt_div_iff₀ (by positivity), mul_comm]; exact hpos_lt n
  let v_seq : ℕ → Fin 7 → ℝ := fun n => (ρ n)⁻¹ • (C₁.jet (r_seq n).2 - C₁.jet r.2)
  obtain ⟨v_star, hv_sph, φ₁, hφ₁_mono, hφ₁_tend⟩ :=
    (isCompact_sphere (0 : Fin 7 → ℝ) 1).tendsto_subseq (x := v_seq) fun n => by
      rw [mem_sphere_zero_iff_norm]; dsimp [v_seq, ρ]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hρ_pos n).ne']
  have hv_star_norm : ‖v_star‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hv_sph
  let r_k : ℝ := C₁.r_chart k
  have hrk : 0 < r_k := C₁.r_chart_pos k
  let L_k : ℝ := C₁.L_chart k
  let Φ_sec : ℕ → ℂ → (Fin 5 → ℂ) :=
    fun n w => ((ρ n : ℂ))⁻¹ • (C₁.Φ_C (r_seq n).2 w - C₁.Φ_C r.2 w)
  have hΦ_holo : ∀ m, DifferentiableOn ℂ (Φ_sec (φ₁ m)) (openComplexBox R r_k) := fun m => by
    rcases hseq_prop (φ₁ m) with ⟨hum, _, hkm, _⟩
    have h1 : DifferentiableOn ℂ (C₁.Φ_C (r_seq (φ₁ m)).2) (openComplexBox R r_k) := by
      simpa [r_k, hkm] using C₁.Φ_holo _ hum
    have h0 : DifferentiableOn ℂ (C₁.Φ_C r.2) (openComplexBox R r_k) := by
      simpa [r_k, hk₀] using C₁.Φ_holo _ hu₀
    exact (h1.sub h0).const_smul ((ρ (φ₁ m) : ℂ)⁻¹)
  have hΦ_bd : ∀ m, ∀ w ∈ openComplexBox R r_k, ‖Φ_sec (φ₁ m) w‖ ≤ L_k := fun m w hw => by
    rcases hseq_prop (φ₁ m) with ⟨hum, _, hkm, _⟩
    have hlip := C₁.Φ_lip r.2 hu₀ _ hum (hkm.trans hk₀.symm) w (by simpa [r_k, hk₀] using hw)
    have hlip' : ‖C₁.Φ_C (r_seq (φ₁ m)).2 w - C₁.Φ_C r.2 w‖ ≤ L_k * ρ (φ₁ m) := by
      simpa [L_k, hk₀, ρ] using hlip
    dsimp [Φ_sec]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ_pos _)]
    calc (ρ (φ₁ m))⁻¹ * ‖C₁.Φ_C (r_seq (φ₁ m)).2 w - C₁.Φ_C r.2 w‖
        ≤ (ρ (φ₁ m))⁻¹ * (L_k * ρ (φ₁ m)) :=
          mul_le_mul_of_nonneg_left hlip' (inv_nonneg.mpr (hρ_pos _).le)
      _ = L_k := by rw [mul_comm L_k]; exact inv_mul_cancel_left₀ (hρ_pos _).ne' L_k
  obtain ⟨φ₂, Ψ, hφ₂_mono, hΨ_holo, hΨ_bd, hunif_Ψ, hunif_d1Ψ, hunif_d2Ψ⟩ :=
    holomorphic_box_subseq_limit hR_pos hrk (C₁.L_chart_nonneg k) hΦ_holo hΦ_bd
  let ψ₁ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ₁_mono : StrictMono ψ₁ := hφ₁_mono.comp hφ₂_mono
  let c_poly : ℕ → Fin (q + 1) → ℝ := fun n => (ρ n)⁻¹ • (p₁ (r_seq n) - p₁ r)
  let P_poly : ℕ → Polynomial ℝ := fun n => polyOfCoeffs (c_poly n)
  have hP_eval : ∀ n (t : ℝ), (P_poly n).eval t =
      (ρ n)⁻¹ * ((polyOfCoeffs (p₁ (r_seq n))).eval t - (polyOfCoeffs (p₁ r)).eval t) := by
    intro n t
    simp only [P_poly, c_poly, eval_polyOfCoeffs, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum, ← sub_mul, ← Finset.sum_sub_distrib]
  let K_poly : ℝ := (q + 1 : ℝ) ^ 2 * (R + 1) ^ q
  have hK_poly_nn : 0 ≤ K_poly := by dsimp [K_poly]; positivity
  have hex_KB : ∀ l : ℕ, ∃ K_B : ℝ, 0 ≤ K_B ∧
      ν₂ { b | K_B < ‖p₂ b‖ } ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1) := fun l => by
    let T_seq : ℕ → Set (ℝ × α₂) := fun M => { b | (M : ℝ) < ‖p₂ b‖ }
    have hT_empty : (⋂ M : ℕ, T_seq M) = ∅ := by
      ext b; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨M, hM⟩ := exists_nat_gt ‖p₂ b‖; exact ⟨M, not_lt.mpr hM.le⟩
    have htend := tendsto_measure_iInter_atTop (μ := ν₂) (s := T_seq)
      (fun M => (measurableSet_lt measurable_const
        (continuous_norm.measurable.comp hp₂)).nullMeasurableSet)
      (fun M₁ M₂ h b (hlt : (M₂ : ℝ) < ‖p₂ b‖) => lt_of_le_of_lt (by exact_mod_cast h) hlt)
      ⟨0, measure_ne_top ν₂ _⟩
    rw [hT_empty, measure_empty] at htend
    have hhalf : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (ENNReal.pow_pos hhalf (l + 1))))
    exact ⟨(M : ℝ), Nat.cast_nonneg M, (hM M le_rfl).le⟩
  have h_five_set : ∀ (l : ℕ) {K_B : ℝ}, 0 ≤ K_B →
      ν₂ { b | K_B < ‖p₂ b‖ } ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1) → ∀ n : ℕ,
        ν₂ { b | b.1 ∈ Ioo a₂ b₂ ∧
          (C₂.maxLip (M_l l) + K_poly * K_B) / ((n : ℝ) + 1) <
            |(C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) / ρ n +
              (P_poly n).eval b.1| } ≤ 3 * (1 / 2 : ℝ≥0∞) ^ (l + 1) := by
    intro l K_B hKB_nn hKB_mass n
    rcases hseq_prop n with ⟨_, hsn_Icc, _, hcutn⟩
    let Id0 : Set (ℝ × α₂) := { b | C₁.F_val r.2 b.1 + (polyOfCoeffs (p₁ r)).eval b.1 =
      C₂.F_val b.2 r.1 + (polyOfCoeffs (p₂ b)).eval r.1 }
    let Idn : Set (ℝ × α₂) := { b | C₁.F_val (r_seq n).2 b.1 +
      (polyOfCoeffs (p₁ (r_seq n))).eval b.1 =
      C₂.F_val b.2 (r_seq n).1 + (polyOfCoeffs (p₂ b)).eval (r_seq n).1 }
    let Bad : Set (ℝ × α₂) :=
      Id0ᶜ ∪ Idnᶜ ∪ { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ∪
      { b | (r_seq n, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ∪ { b | K_B < ‖p₂ b‖ }
    have hsub : { b : ℝ × α₂ | b.1 ∈ Ioo a₂ b₂ ∧
        (C₂.maxLip (M_l l) + K_poly * K_B) / ((n : ℝ) + 1) <
          |(C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) / ρ n + (P_poly n).eval b.1| } ⊆ Bad := by
      intro b ⟨_, hstrict⟩; by_contra hnb
      have hid0 : b ∈ Id0 := by_contra fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl h))))
      have hidn : b ∈ Idn := by_contra fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inr h))))
      have hg0 : (r, b) ∈ GoodPairCut C₁ C₂ (M_l l) :=
        by_contra fun h => hnb (Or.inl (Or.inl (Or.inr h)))
      have hgn : (r_seq n, b) ∈ GoodPairCut C₁ C₂ (M_l l) :=
        by_contra fun h => hnb (Or.inl (Or.inr h))
      have hp2_bd : ‖p₂ b‖ ≤ K_B := not_lt.mp fun h => hnb (Or.inr h)
      rcases hg0 with ⟨_, hgm2_0, _, _, _, he2_0, _, hm2_0, hch2_0⟩
      rcases hgn with ⟨_, _, _, _, _, he2_n, _, hm2_n, _⟩
      have heq_sub : (C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) +
          ((polyOfCoeffs (p₁ (r_seq n))).eval b.1 - (polyOfCoeffs (p₁ r)).eval b.1) =
          (C₂.F_val b.2 (r_seq n).1 - C₂.F_val b.2 r.1) +
          ((polyOfCoeffs (p₂ b)).eval (r_seq n).1 - (polyOfCoeffs (p₂ b)).eval r.1) := by
        change C₁.F_val r.2 b.1 + _ = _ at hid0
        change C₁.F_val (r_seq n).2 b.1 + _ = _ at hidn; linarith
      have hdiv : (C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) / ρ n + (P_poly n).eval b.1 =
          ((C₂.F_val b.2 (r_seq n).1 - C₂.F_val b.2 r.1) +
            ((polyOfCoeffs (p₂ b)).eval (r_seq n).1 - (polyOfCoeffs (p₂ b)).eval r.1)) / ρ n := by
        rw [hP_eval, div_eq_inv_mul, div_eq_inv_mul, ← mul_add, heq_sub]
      have hF2_lip : |C₂.F_val b.2 (r_seq n).1 - C₂.F_val b.2 r.1| ≤
          C₂.maxLip (M_l l) * |(r_seq n).1 - r.1| := by
        simpa using C₂.F_val_lip_of_cutoff hgm2_0 hgm2_0 he2_0 he2_n hs₀_Icc hsn_Icc rfl hch2_0
          hm2_0 hm2_n
      have hQ_lip : |(polyOfCoeffs (p₂ b)).eval (r_seq n).1 - (polyOfCoeffs (p₂ b)).eval r.1| ≤
          K_poly * K_B * |(r_seq n).1 - r.1| :=
        (abs_eval_polyOfCoeffs_sub_arg_le hR_pos.le (p₂ b) hs₀_Icc hsn_Icc).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_bd hK_poly_nn) (abs_nonneg _))
      have hsum_le : |(C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) / ρ n + (P_poly n).eval b.1| ≤
          (C₂.maxLip (M_l l) + K_poly * K_B) / ((n : ℝ) + 1) := by
        rw [hdiv, abs_div, abs_of_pos (hρ_pos n), div_le_iff₀ (hρ_pos n)]
        calc |(C₂.F_val b.2 (r_seq n).1 - C₂.F_val b.2 r.1) +
                ((polyOfCoeffs (p₂ b)).eval (r_seq n).1 - (polyOfCoeffs (p₂ b)).eval r.1)|
            ≤ (C₂.maxLip (M_l l) + K_poly * K_B) * |(r_seq n).1 - r.1| := by
              refine (abs_add_le _ _).trans ?_; linarith [hF2_lip, hQ_lip]
          _ ≤ (C₂.maxLip (M_l l) + K_poly * K_B) * (ρ n / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (hs_diff n).le
                (add_nonneg (C₂.maxLip_nonneg _) (mul_nonneg hK_poly_nn hKB_nn))
          _ = (C₂.maxLip (M_l l) + K_poly * K_B) / ((n : ℝ) + 1) * ρ n := by ring
      exact not_lt_of_ge hsum_le hstrict
    have hnull0 : ν₂ Id0ᶜ = 0 := ae_iff.mp hr_id
    have hnulln : ν₂ Idnᶜ = 0 := ae_iff.mp (hseq_id n)
    calc ν₂ _ ≤ ν₂ Bad := measure_mono hsub
      _ ≤ ((ν₂ Id0ᶜ + ν₂ Idnᶜ) + ν₂ { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) } +
            ν₂ { b | (r_seq n, b) ∉ GoodPairCut C₁ C₂ (M_l l) }) + ν₂ { b | K_B < ‖p₂ b‖ } :=
          (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add ((measure_union_le _ _).trans
              (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)
      _ ≤ ((0 + 0) + (1 / 2 : ℝ≥0∞) ^ (l + 1) + (1 / 2 : ℝ≥0∞) ^ (l + 1)) +
            (1 / 2 : ℝ≥0∞) ^ (l + 1) := by
          rw [hnull0, hnulln]
          exact add_le_add (add_le_add (add_le_add le_rfl (hcut₀ l)) (hcutn l)) hKB_mass
      _ = 3 * (1 / 2 : ℝ≥0∞) ^ (l + 1) := by ring
  have hex_dyad : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, (b₂ - a₂) * (5 * (1 / 2 : ℝ) ^ (l + 1)) ≤ ε := by
    intro ε hε
    have htend : Tendsto (fun l : ℕ => (b₂ - a₂) * (5 * (1 / 2 : ℝ) ^ (l + 1))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity)
          (by norm_num)).comp (tendsto_add_atTop_nat 1)))
    obtain ⟨l, hl⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    exact ⟨l, (hl l le_rfl).le⟩
  have hc_ofReal : ∀ (c l : ℕ), (c : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (l + 1) =
      ENNReal.ofReal ((c : ℝ) * (1 / 2 : ℝ) ^ (l + 1)) := fun c l => by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
      ← h2]
  have hP_tight : ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ m : ℕ,
      (volume { t ∈ Ioo a₂ b₂ | C_ε < |(P_poly (ψ₁ m)).eval t| }).toReal ≤ ε := by
    intro ε hε
    obtain ⟨l, hl⟩ := hex_dyad ε hε
    obtain ⟨K_B, hKB_nn, hKB_mass⟩ := hex_KB l
    let C_ε : ℝ := C₂.maxLip (M_l l) + K_poly * K_B + C₁.maxLip (max k (M_l l))
    refine ⟨C_ε, fun m => ?_⟩
    set n := ψ₁ m
    rcases hseq_prop n with ⟨hun, _, hkn, hcutn⟩
    let S_m : Set ℝ := { t ∈ Ioo a₂ b₂ | C_ε < |(P_poly n).eval t| }
    have hSm_meas : MeasurableSet S_m := measurableSet_Ioo.inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (measurable_eval_polyOfCoeffs measurable_const measurable_id)))
    have hpre_sub : Prod.fst ⁻¹' S_m ⊆
        { b : ℝ × α₂ | b.1 ∈ Ioo a₂ b₂ ∧
          (C₂.maxLip (M_l l) + K_poly * K_B) / ((n : ℝ) + 1) <
            |(C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) / ρ n + (P_poly n).eval b.1| } ∪
        { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ∪
        { b | (r_seq n, b) ∉ GoodPairCut C₁ C₂ (M_l l) } := by
      intro b ⟨hb_Ioo, hgt⟩
      by_cases hg0 : (r, b) ∉ GoodPairCut C₁ C₂ (M_l l); · exact Or.inl (Or.inr hg0)
      by_cases hgn : (r_seq n, b) ∉ GoodPairCut C₁ C₂ (M_l l); · exact Or.inr hgn
      push Not at hg0 hgn; refine Or.inl (Or.inl ⟨hb_Ioo, ?_⟩)
      rcases hg0 with ⟨_, _, _, _, he1_0, _, hm1_0, _, _⟩
      rcases hgn with ⟨_, _, _, _, he1_n, _, hm1_n, _, _⟩
      have hb_Icc : b.1 ∈ Icc (-R) R := ⟨by linarith [hb_Ioo.1], by linarith [hb_Ioo.2]⟩
      have hF1_lip : |C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1| / ρ n ≤
          C₁.maxLip (max k (M_l l)) := by
        rw [div_le_iff₀ (hρ_pos n)]
        simpa [ρ] using C₁.F_val_lip_of_cutoff hu₀ hun he1_0 he1_n hb_Icc hb_Icc
          (hkn.trans hk₀.symm) (hk₀.le.trans (le_max_left _ _))
          (hm1_0.trans (le_max_right _ _)) (hm1_n.trans (le_max_right _ _))
      have hdiv_le : (C₂.maxLip (M_l l) + K_poly * K_B) / ((n : ℝ) + 1) ≤
          C₂.maxLip (M_l l) + K_poly * K_B :=
        div_le_self (add_nonneg (C₂.maxLip_nonneg _) (mul_nonneg hK_poly_nn hKB_nn)) (by linarith)
      have htri : |(P_poly n).eval b.1| ≤
          |(C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) / ρ n + (P_poly n).eval b.1| +
            |C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1| / ρ n := by
        calc |(P_poly n).eval b.1|
            = |((C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) / ρ n + (P_poly n).eval b.1) -
                (C₁.F_val (r_seq n).2 b.1 - C₁.F_val r.2 b.1) / ρ n| := by ring_nf
          _ ≤ _ := abs_sub _ _
          _ = _ := by rw [abs_div, abs_of_pos (hρ_pos n)]
      dsimp [C_ε] at hgt; linarith
    have hν_le : ν₂ (Prod.fst ⁻¹' S_m) ≤ (5 : ℕ) * (1 / 2 : ℝ≥0∞) ^ (l + 1) := by
      calc ν₂ (Prod.fst ⁻¹' S_m)
          ≤ (ν₂ _ + ν₂ { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) }) +
              ν₂ { b | (r_seq n, b) ∉ GoodPairCut C₁ C₂ (M_l l) } :=
            (measure_mono hpre_sub).trans ((measure_union_le _ _).trans
              (add_le_add (measure_union_le _ _) le_rfl))
        _ ≤ (3 * (1 / 2 : ℝ≥0∞) ^ (l + 1) + (1 / 2 : ℝ≥0∞) ^ (l + 1)) +
              (1 / 2 : ℝ≥0∞) ^ (l + 1) :=
            add_le_add (add_le_add (h_five_set l hKB_nn hKB_mass n) (hcut₀ l)) (hcutn l)
        _ = (5 : ℕ) * (1 / 2 : ℝ≥0∞) ^ (l + 1) := by norm_num; ring
    have h5eq : ((5 : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (l + 1) =
        ENNReal.ofReal (5 * (1 / 2 : ℝ) ^ (l + 1)) := by simpa using hc_ofReal 5 l
    have hvol_le : volume S_m ≤ ENNReal.ofReal ((b₂ - a₂) * (5 * (1 / 2 : ℝ) ^ (l + 1))) := by
      rw [volume_eq_mul_unifIoo_preimage hab₂ hν₂_unif hSm_meas (fun _ h => h.1),
        ENNReal.ofReal_mul (sub_pos.mpr hab₂).le, ← h5eq]
      exact mul_le_mul_of_nonneg_left hν_le (by positivity)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans
      (by rw [ENNReal.toReal_ofReal (by positivity)]; exact hl)
  obtain ⟨B_poly, hB_poly⟩ := poly_coeffs_bounded_of_tight_on_Ioo hab₂
    (fun m => natDegree_polyOfCoeffs_le (c_poly (ψ₁ m))) hP_tight
  obtain ⟨c_star, _, φ₃, hφ₃_mono, hc_tend⟩ :=
    (isCompact_closedBall (0 : Fin (q + 1) → ℝ) (max B_poly 0)).tendsto_subseq
      (x := fun m => c_poly (ψ₁ m)) fun m => by
        rw [mem_closedBall_zero_iff]
        have hbm : ‖c_poly (ψ₁ m)‖ ≤ B_poly := by
          simpa [P_poly, coeffsOfPoly_polyOfCoeffs] using hB_poly m
        exact hbm.trans (le_max_left _ _)
  let ψ : ℕ → ℕ := ψ₁ ∘ φ₃
  have hcomp_unif : ∀ {F : ℕ → ℂ → Fin 5 → ℂ} {G : ℂ → Fin 5 → ℂ} {K : Set ℂ},
      TendstoUniformlyOn F G atTop K → TendstoUniformlyOn (fun m => F (φ₃ m)) G atTop K :=
    fun h => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hφ₃_mono.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  refine ⟨ψ, v_star, Ψ, c_star, hψ₁_mono.comp hφ₃_mono,
    hρ_tend.comp (hψ₁_mono.comp hφ₃_mono).tendsto_atTop, hv_star_norm,
    (hφ₁_tend.comp hφ₂_mono.tendsto_atTop).comp hφ₃_mono.tendsto_atTop, hΨ_holo, hΨ_bd,
    hcomp_unif hunif_Ψ, hcomp_unif hunif_d1Ψ, hcomp_unif hunif_d2Ψ, hc_tend, fun ε hε => ?_⟩
  obtain ⟨l, hl⟩ := hex_dyad ε hε
  obtain ⟨K_B, hKB_nn, hKB_mass⟩ := hex_KB l
  refine ⟨l, C₂.maxLip (M_l l) + K_poly * K_B,
    add_nonneg (C₂.maxLip_nonneg _) (mul_nonneg hK_poly_nn hKB_nn), hl, fun m => ?_⟩
  let S_c : Set ℝ :=
    { t ∈ Ioo a₂ b₂ |
      (C₂.maxLip (M_l l) + K_poly * K_B) / ((ψ m : ℝ) + 1) <
        |(C₁.F_val (r_seq (ψ m)).2 t - C₁.F_val r.2 t) / ρ (ψ m) + (P_poly (ψ m)).eval t| }
  have hSc_meas : MeasurableSet S_c :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((((C₁.measurable_F_val.comp (measurable_const.prodMk measurable_id)).sub
        (C₁.measurable_F_val.comp (measurable_const.prodMk measurable_id))).div_const _).add
        (measurable_eval_polyOfCoeffs measurable_const measurable_id))))
  have hν_le : ν₂ (Prod.fst ⁻¹' S_c) ≤ (3 : ℕ) * (1 / 2 : ℝ≥0∞) ^ (l + 1) := by
    simpa [S_c] using h_five_set l hKB_nn hKB_mass (ψ m)
  have h3eq : ((3 : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (l + 1) =
      ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ (l + 1)) := by simpa using hc_ofReal 3 l
  have hle1 : volume S_c ≤ ENNReal.ofReal ((b₂ - a₂) * (3 * (1 / 2 : ℝ) ^ (l + 1))) := by
    rw [volume_eq_mul_unifIoo_preimage hab₂ hν₂_unif hSc_meas (fun _ h => h.1),
      ENNReal.ofReal_mul (sub_pos.mpr hab₂).le, ← h3eq]
    exact mul_le_mul_of_nonneg_left hν_le (by positivity)
  exact hle1.trans (ENNReal.ofReal_le_ofReal (by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (l + 1) := by positivity
    nlinarith [sub_pos.mpr hab₂]))

end SmallParameterStandardMap.R27.Step4
