module

public import SmallParameterStandardMap.TwoPeak.R18.Step7a1b_DyadicCellGains
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# `R18` Step 7a1c: Multi-Scale Dyadic Refinement Telescoping (`R05` eq. (1), L80–90)

Proves `dyadic_refinement_finset_bounds`: for monotone bounded densities `0 ≤ g_l ≤ f_l ≤ 1`
supported in `[-R, R]` on `(Y, μ_fib) × ℝ` with `∑ ∫ f_l ≤ M`, `∫ f_l ≤ M / l`, and dyadic
scales `m_l = ⌈l / log 2⌉ - b`:
1. `∑_{k < N} ‖P_{m(l₀+k)+r} f_{l₀+k} - P_{m(l₀+k)} f_{l₀+k}‖₁ ≤ f_err`,
2. `∑_{k < N} ‖P_{m(l₀+k)+r} g_{l₀+k} - P_{m(l₀+k)} g_{l₀+k}‖₁ ≤ f_err + √(M * (r M / l₀ + ∑ (‖Δ_r f‖₁ + 2 ‖Δ_r g‖₁)))`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology

private lemma finset_range_telescope (a : ℕ → ℝ) (l₀ r N : ℕ) :
    ∑ k ∈ Finset.range N, (a (l₀ + k + r) - a (l₀ + k)) =
      (∑ k ∈ Finset.range r, a (l₀ + N + k)) - ∑ k ∈ Finset.range r, a (l₀ + k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hshift : (∑ k ∈ Finset.range r, a (l₀ + (n + 1) + k)) - ∑ k ∈ Finset.range r, a (l₀ + n + k) =
        a (l₀ + n + r) - a (l₀ + n) := by
      have h1 : ∑ k ∈ Finset.range r, a (l₀ + (n + 1) + k) = ∑ k ∈ Finset.range r, a (l₀ + n + (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by congr 1; omega
      rw [h1, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => a (l₀ + n + k)) r, add_zero]
    linarith

/-- Finite-window multi-scale dyadic refinement bounds (`R05` eq. (1), L80–90). -/
theorem dyadic_refinement_finset_bounds {Y : Type*} [MeasurableSpace Y]
    {μ_fib : Measure Y} [IsFiniteMeasure μ_fib] {R V_tot M : ℝ}
    (hR : 0 ≤ R) (hV : 0 < V_tot) (hV_ge : (μ_fib univ).toReal * (2 * R + 2) ≤ V_tot) (hM : 0 < M)
    {b r l₀ : ℕ} (hb_le : b ≤ l₀) (hl₀_ge : 2 ≤ l₀)
    {f g : ℕ → Y × ℝ → ℝ}
    (hf_m : ∀ l, Measurable (f l)) (hg_m : ∀ l, Measurable (g l))
    (hg0 : ∀ l p, 0 ≤ g l p) (hgf : ∀ l p, g l p ≤ f l p) (hf1 : ∀ l p, f l p ≤ 1)
    (hf_supp : ∀ l y x, R < |x| → f l (y, x) = 0)
    (hf_mono : ∀ l p, f (l + 1) p ≤ f l p)
    (hsum_f : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ p, f (l₀ + k) p ∂(μ_fib.prod volume) ≤ M)
    (htail_f : ∀ l, l₀ ≤ l → ∫ p, f l p ∂(μ_fib.prod volume) ≤ M / (l : ℝ)) :
    let m : ℕ → ℕ := fun l => Nat.ceil ((l : ℝ) / Real.log 2) - b
    let Pf (l k_m : ℕ) (p : Y × ℝ) : ℝ := dyadicAvg k_m (fun x => f l (p.1, x)) p.2
    let Pg (l k_m : ℕ) (p : Y × ℝ) : ℝ := dyadicAvg k_m (fun x => g l (p.1, x)) p.2
    ∀ N : ℕ,
      let f_err := Real.sqrt (4 * M * ((r : ℝ) * (M / (l₀ : ℝ)) * (Real.log (l₀ : ℝ) + 1) +
        (r : ℝ) * V_tot / (Real.exp 1 * (l₀ : ℝ))))
      (∑ k ∈ Finset.range N, ∫ p, |Pf (l₀ + k) (m (l₀ + k) + r) p - Pf (l₀ + k) (m (l₀ + k)) p| ∂(μ_fib.prod volume)) ≤ f_err ∧
      (∑ k ∈ Finset.range N, ∫ p, |Pg (l₀ + k) (m (l₀ + k) + r) p - Pg (l₀ + k) (m (l₀ + k)) p| ∂(μ_fib.prod volume)) ≤
        f_err + Real.sqrt (M * ((r : ℝ) * (M / (l₀ : ℝ)) +
          ∑ k ∈ Finset.range N, ∫ p, (|f (l₀ + k + r) p - f (l₀ + k) p| +
            2 * |g (l₀ + k + r) p - g (l₀ + k) p|) ∂(μ_fib.prod volume))) := by
  intro m Pf Pg N f_err
  let ν := μ_fib.prod (volume : Measure ℝ)
  let A_supp : Set (Y × ℝ) := univ ×ˢ Icc (-(R + 1)) (R + 1)
  have hAm : MeasurableSet A_supp := MeasurableSet.univ.prod measurableSet_Icc
  have hνA_le : ν A_supp ≤ ENNReal.ofReal V_tot := by
    rw [Measure.prod_prod, Real.volume_Icc]
    have heq : (R + 1) - -(R + 1) = 2 * R + 2 := by ring
    rw [heq, ← ENNReal.ofReal_toReal (measure_ne_top μ_fib univ), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hV_ge
  have hfinA : ν A_supp < ⊤ := lt_of_le_of_lt hνA_le ENNReal.ofReal_lt_top
  have hfinI : (volume : Measure ℝ) (Icc (-(R + 1)) (R + 1)) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hf0 : ∀ l p, 0 ≤ f l p := fun l p => (hg0 l p).trans (hgf l p)
  have hg_supp : ∀ l y x, R < |x| → g l (y, x) = 0 := fun l y x hx =>
    le_antisymm ((hgf l (y, x)).trans_eq (hf_supp l y x hx)) (hg0 l (y, x))
  have hgt_of_notMem : ∀ x : ℝ, x ∉ Icc (-(R + 1)) (R + 1) → R + 1 < |x| := fun x hx => by
    rw [mem_Icc] at hx; rcases not_and_or.mp hx with h | h <;> push Not at h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h
  have hint_slice : ∀ {h : Y × ℝ → ℝ}, Measurable h → (∀ p, |h p| ≤ 4) →
      (∀ y x, R + 1 < |x| → h (y, x) = 0) → ∀ y, Integrable (fun x => h (y, x)) volume := fun hm h4 hsp y => by
    have hdom : Integrable ((Icc (-(R + 1)) (R + 1)).indicator fun _ => (4 : ℝ)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hfinI.ne)
    refine hdom.mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Icc (-(R + 1)) (R + 1)
    · rw [Set.indicator_of_mem hx]; exact h4 (y, x)
    · rw [Set.indicator_of_notMem hx, hsp y x (hgt_of_notMem x hx), abs_zero]
  have hint_prod : ∀ {h : Y × ℝ → ℝ}, Measurable h → (∀ p, |h p| ≤ 4) →
      (∀ y x, R + 1 < |x| → h (y, x) = 0) → Integrable h ν := fun hm h4 hsp => by
    have hdom : Integrable (A_supp.indicator fun _ => (4 : ℝ)) ν :=
      (integrable_indicator_iff hAm).mpr (integrableOn_const hfinA.ne)
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ A_supp
    · rw [Set.indicator_of_mem hp]; exact h4 p
    · rw [Set.indicator_of_notMem hp, hsp p.1 p.2 (hgt_of_notMem p.2 fun h => hp ⟨mem_univ _, h⟩), abs_zero]
  have hf_slice : ∀ l y, Integrable (fun x => f l (y, x)) volume := fun l y =>
    hint_slice (hf_m l) (fun p => by rw [abs_of_nonneg (hf0 l p)]; linarith [hf1 l p])
      (fun y' x hx => hf_supp l y' x (by linarith)) y
  have hg_slice : ∀ l y, Integrable (fun x => g l (y, x)) volume := fun l y =>
    hint_slice (hg_m l) (fun p => by rw [abs_of_nonneg (hg0 l p)]; linarith [hgf l p, hf1 l p])
      (fun y' x hx => hg_supp l y' x (by linarith)) y
  have hf_int : ∀ l, Integrable (f l) ν := fun l =>
    hint_prod (hf_m l) (fun p => by rw [abs_of_nonneg (hf0 l p)]; linarith [hf1 l p])
      (fun y x hx => hf_supp l y x (by linarith))
  have hg_int : ∀ l, Integrable (g l) ν := fun l =>
    hint_prod (hg_m l) (fun p => by rw [abs_of_nonneg (hg0 l p)]; linarith [hgf l p, hf1 l p])
      (fun y x hx => hg_supp l y x (by linarith))
  have hPf_m : ∀ l k_m, Measurable (Pf l k_m) := fun l k_m => measurable_dyadicAvg_prod k_m (hf_m l)
  have hPg_m : ∀ l k_m, Measurable (Pg l k_m) := fun l k_m => measurable_dyadicAvg_prod k_m (hg_m l)
  have hPf_bnd : ∀ l k_m p, 0 ≤ Pf l k_m p ∧ Pf l k_m p ≤ 1 := fun l k_m p =>
    ⟨dyadicAvg_nonneg (fun x => hf0 l (p.1, x)) p.2,
     dyadicAvg_le_const (fun x => hf1 l (p.1, x)) (hf_slice l p.1) p.2⟩
  have hPg_bnd : ∀ l k_m p, 0 ≤ Pg l k_m p ∧ Pg l k_m p ≤ Pf l k_m p := fun l k_m p =>
    ⟨dyadicAvg_nonneg (fun x => hg0 l (p.1, x)) p.2,
     dyadicAvg_mono (hg_slice l p.1) (hf_slice l p.1) (fun x => hgf l (p.1, x)) p.2⟩
  have hPf_supp : ∀ l k_m y x, R + 1 < |x| → Pf l k_m (y, x) = 0 := fun l k_m y x hx =>
    dyadicAvg_zero_outside (fun x' hx' => hf_supp l y x' hx') hx
  have hPg_supp : ∀ l k_m y x, R + 1 < |x| → Pg l k_m (y, x) = 0 := fun l k_m y x hx =>
    dyadicAvg_zero_outside (fun x' hx' => hg_supp l y x' hx') hx
  have hxlogx_bnd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |t * Real.log t| ≤ 1 := fun t ht0 ht1 => by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht0 (Real.log_nonpos ht0 ht1))]
      have h1 := entropy_deficiency_dyadic_bound (C := 1) (D := 1) zero_lt_one zero_lt_one ht_pos
      rw [Real.log_one, mul_zero, zero_add, mul_one, Real.log_div one_ne_zero ht_pos.ne', Real.log_one, zero_sub] at h1
      have hinv : 1 / Real.exp 1 ≤ 1 := div_le_one_of_le₀ (Real.one_le_exp zero_le_one) (Real.exp_pos 1).le
      linarith
  have hPf_int : ∀ l k_m, Integrable (Pf l k_m) ν := fun l k_m =>
    hint_prod (hPf_m l k_m) (fun p => by rw [abs_of_nonneg (hPf_bnd l k_m p).1]; linarith [(hPf_bnd l k_m p).2])
      (hPf_supp l k_m)
  have hPg_int : ∀ l k_m, Integrable (Pg l k_m) ν := fun l k_m =>
    hint_prod (hPg_m l k_m) (fun p => by rw [abs_of_nonneg (hPg_bnd l k_m p).1]; linarith [(hPg_bnd l k_m p).2, (hPf_bnd l k_m p).2])
      (hPg_supp l k_m)
  have hPf_ent_int : ∀ l k_m, Integrable (fun p => Pf l k_m p * Real.log (Pf l k_m p)) ν := fun l k_m =>
    hint_prod ((hPf_m l k_m).mul (Real.measurable_log.comp (hPf_m l k_m)))
      (fun p => (hxlogx_bnd _ (hPf_bnd l k_m p).1 (hPf_bnd l k_m p).2).trans (by norm_num))
      (fun y x hx => by rw [hPf_supp l k_m y x hx, zero_mul])
  have hPsi_m : ∀ l k_m, Measurable fun p => perspPsi (Pf l k_m p) (Pg l k_m p) := fun l k_m =>
    Measurable.ite (measurableSet_eq_fun (hPf_m l k_m) measurable_const) measurable_const
      (((hPg_m l k_m).pow_const 2).div (hPf_m l k_m))
  have hPsi_int : ∀ l k_m, Integrable (fun p => perspPsi (Pf l k_m p) (Pg l k_m p)) ν := fun l k_m =>
    hint_prod (hPsi_m l k_m)
      (fun p => by have hb := perspPsi_bounds (hPg_bnd l k_m p).1 (hPg_bnd l k_m p).2
                   rw [abs_of_nonneg hb.1]; linarith [(hPf_bnd l k_m p).2])
      (fun y x hx => by rw [hPf_supp l k_m y x hx]; simp [perspPsi])
  have hint_Pf_eq : ∀ l k_m, ∫ p, Pf l k_m p ∂ν = ∫ p, f l p ∂ν := fun l k_m => by
    rw [MeasureTheory.integral_prod _ (hPf_int l k_m), MeasureTheory.integral_prod _ (hf_int l)]
    exact integral_congr_ae (Eventually.of_forall fun y => (integral_dyadicAvg_of_supp hR (hf_slice l y) (hf_supp l y)).2)
  let F_ent (l k_m : ℕ) : ℝ := ∫ p, Pf l k_m p * Real.log (Pf l k_m p) ∂ν
  let Φ_persp (l k_m : ℕ) : ℝ := ∫ p, perspPsi (Pf l k_m p) (Pg l k_m p) ∂ν
  -- 1. Fiberwise Cauchy-Schwarz for `F_ent` and `Φ_persp`!
  have hEnt_step : ∀ l m₁ m₂, m₁ ≤ m₂ →
      0 ≤ F_ent l m₂ - F_ent l m₁ ∧
      (∫ p, |Pf l m₂ p - Pf l m₁ p| ∂ν) ^ 2 ≤ 4 * (∫ p, f l p ∂ν) * (F_ent l m₂ - F_ent l m₁) := fun l m₁ m₂ hm => by
    have hdiff_int : Integrable (fun p => |Pf l m₂ p - Pf l m₁ p|) ν := ((hPf_int l m₂).sub (hPf_int l m₁)).abs
    have hL_prod : ∫ p, |Pf l m₂ p - Pf l m₁ p| ∂ν = ∫ y, (∫ x, |Pf l m₂ (y, x) - Pf l m₁ (y, x)|) ∂μ_fib :=
      MeasureTheory.integral_prod _ hdiff_int
    have hF_prod : F_ent l m₂ - F_ent l m₁ = ∫ y, ((∫ x, Pf l m₂ (y, x) * Real.log (Pf l m₂ (y, x))) -
        (∫ x, Pf l m₁ (y, x) * Real.log (Pf l m₁ (y, x)))) ∂μ_fib := by
      dsimp only [F_ent]
      rw [MeasureTheory.integral_prod _ (hPf_ent_int l m₂), MeasureTheory.integral_prod _ (hPf_ent_int l m₁),
        ← integral_sub (hPf_ent_int l m₂).integral_prod_left (hPf_ent_int l m₁).integral_prod_left]
    have hI_prod : ∫ p, f l p ∂ν = ∫ y, (∫ x, f l (y, x)) ∂μ_fib := MeasureTheory.integral_prod _ (hf_int l)
    let B_y (y : Y) : ℝ := 4 * ∫ x, f l (y, x)
    let C_y (y : Y) : ℝ := (∫ x, Pf l m₂ (y, x) * Real.log (Pf l m₂ (y, x))) -
      (∫ x, Pf l m₁ (y, x) * Real.log (Pf l m₁ (y, x)))
    have hCy_nn : ∀ y, 0 ≤ C_y y := fun y =>
      (dyadicAvg_entropy_gain_le hm hR (fun x => hf0 l (y, x)) (hf_slice l y) (fun x hx => hf_supp l y x hx)).1
    have hBy_nn : ∀ y, 0 ≤ B_y y := fun y => mul_nonneg (by positivity) (integral_nonneg fun x => hf0 l (y, x))
    have hcs := cs_integral_sqrt_le hBy_nn hCy_nn ((hf_int l).integral_prod_left.const_mul 4)
      (((hPf_ent_int l m₂).integral_prod_left).sub ((hPf_ent_int l m₁).integral_prod_left))
    have hle_int : ∫ y, (∫ x, |Pf l m₂ (y, x) - Pf l m₁ (y, x)|) ∂μ_fib ≤
        ∫ y, Real.sqrt (B_y y) * Real.sqrt (C_y y) ∂μ_fib :=
      integral_mono hdiff_int.integral_prod_left hcs.1 fun y => by
        rw [← Real.sqrt_mul (hBy_nn y)]
        exact Real.le_sqrt_of_sq_le (dyadicAvg_entropy_gain_le hm hR (fun x => hf0 l (y, x))
          (hf_slice l y) (fun x hx => hf_supp l y x hx)).2
    refine ⟨by rw [hF_prod]; exact integral_nonneg hCy_nn, ?_⟩
    rw [hL_prod, hF_prod, hI_prod,
      show 4 * ∫ y, (∫ x, f l (y, x)) ∂μ_fib = ∫ y, B_y y ∂μ_fib from (integral_const_mul 4 _).symm]
    exact (pow_le_pow_left₀ (integral_nonneg fun y => integral_nonneg fun x => abs_nonneg _) hle_int 2).trans hcs.2
  -- 2. Monotonicity in `l` (`f (l+r) ≤ f l`) and `F_ent` telescoping -> Part 1!
  have hf_le_add : ∀ l s p, f (l + s) p ≤ f l p := fun l s p => by
    induction s with | zero => exact le_rfl | succ k ih => exact (hf_mono (l + k) p).trans ih
  have hEnt_mono_l : ∀ l, l₀ ≤ l →
      F_ent l (m l + r) - F_ent l (m l) ≤ F_ent (l + r) (m (l + r)) - F_ent l (m l) +
        ((∫ p, f l p ∂ν) - ∫ p, f (l + r) p ∂ν) := fun l hl => by
    have hstep_nn := (hEnt_step l (m l + r) (m (l + r)) (dyadicScale_add_ge (hb_le.trans hl))).1
    have hinc : F_ent l (m (l + r)) - F_ent (l + r) (m (l + r)) ≤ (∫ p, f l p ∂ν) - ∫ p, f (l + r) p ∂ν := by
      dsimp only [F_ent]
      rw [← integral_sub (hPf_ent_int l _) (hPf_ent_int (l + r) _),
        ← hint_Pf_eq l (m (l + r)), ← hint_Pf_eq (l + r) (m (l + r)),
        ← integral_sub (hPf_int l _) (hPf_int (l + r) _)]
      refine integral_mono ((hPf_ent_int l _).sub (hPf_ent_int (l + r) _)) ((hPf_int l _).sub (hPf_int (l + r) _)) fun p =>
        monotone_slog_increment_le (hPf_bnd (l + r) _ p).1
          (dyadicAvg_mono (hf_slice (l + r) p.1) (hf_slice l p.1) (fun x => hf_le_add l r (p.1, x)) p.2)
          (hPf_bnd l _ p).2
    linarith
  have hsum_Ent : ∑ k ∈ Finset.range N, (F_ent (l₀ + k) (m (l₀ + k) + r) - F_ent (l₀ + k) (m (l₀ + k))) ≤
      (r : ℝ) * (M / (l₀ : ℝ)) * (Real.log (l₀ : ℝ) + 1) + (r : ℝ) * V_tot / (Real.exp 1 * (l₀ : ℝ)) := by
    have h1 : ∑ k ∈ Finset.range N, (F_ent (l₀ + k) (m (l₀ + k) + r) - F_ent (l₀ + k) (m (l₀ + k))) ≤
        (∑ k ∈ Finset.range N, (F_ent (l₀ + k + r) (m (l₀ + k + r)) - F_ent (l₀ + k) (m (l₀ + k)))) +
        (∑ k ∈ Finset.range N, ((∫ p, f (l₀ + k) p ∂ν) - ∫ p, f (l₀ + k + r) p ∂ν)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => hEnt_mono_l (l₀ + k) (Nat.le_add_right l₀ k)
    have hF_nonpos : ∀ l, F_ent l (m l) ≤ 0 := fun l =>
      integral_nonpos_of_ae (Eventually.of_forall fun p =>
        mul_nonpos_of_nonneg_of_nonpos (hPf_bnd l _ p).1 (Real.log_nonpos (hPf_bnd l _ p).1 (hPf_bnd l _ p).2))
    have hF_low : ∀ l, l₀ ≤ l →
        -((M / (l₀ : ℝ)) * Real.log (l₀ : ℝ) + V_tot / (Real.exp 1 * (l₀ : ℝ))) ≤ F_ent l (m l) := fun l hl => by
      have hF_eq : F_ent l (m l) = ∫ p in A_supp, Pf l (m l) p * Real.log (Pf l (m l) p) ∂ν := by
        dsimp only [F_ent]; rw [← integral_indicator hAm]
        refine integral_congr_ae (Eventually.of_forall fun ⟨y, x⟩ => ?_)
        by_cases hp : (y, x) ∈ A_supp
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]; dsimp only
          rw [hPf_supp l (m l) y x (hgt_of_notMem x fun h => hp ⟨mem_univ _, h⟩), zero_mul]
      have hI_eq : ∫ p in A_supp, Pf l (m l) p ∂ν = ∫ p, f l p ∂ν := by
        rw [← hint_Pf_eq l (m l), ← integral_indicator hAm]
        refine integral_congr_ae (Eventually.of_forall fun ⟨y, x⟩ => ?_)
        by_cases hp : (y, x) ∈ A_supp
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp, hPf_supp l (m l) y x (hgt_of_notMem x fun h => hp ⟨mem_univ _, h⟩)]
      have hl₀_pos : (0 : ℝ) < (l₀ : ℝ) := by positivity
      have hj := integral_mul_log_ge_jensen hAm hV hl₀_pos hνA_le (fun p => (hPf_bnd l (m l) p).1)
        (hPf_int l (m l)).integrableOn (hPf_ent_int l (m l)).integrableOn
      rw [← hF_eq, hI_eq] at hj
      have hI_le : ∫ p, f l p ∂ν ≤ M / (l₀ : ℝ) :=
        (htail_f l hl).trans (div_le_div_of_nonneg_left hM.le hl₀_pos (Nat.cast_le.mpr hl))
      have hlog_nn : 0 ≤ Real.log (l₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l₀))
      linarith [mul_le_mul_of_nonneg_right hI_le hlog_nn]
    have hsum1 : ∑ k ∈ Finset.range N, (F_ent (l₀ + k + r) (m (l₀ + k + r)) - F_ent (l₀ + k) (m (l₀ + k))) ≤
        (r : ℝ) * ((M / (l₀ : ℝ)) * Real.log (l₀ : ℝ) + V_tot / (Real.exp 1 * (l₀ : ℝ))) := by
      rw [finset_range_telescope (fun l => F_ent l (m l)) l₀ r N]
      have htop0 : ∑ k ∈ Finset.range r, F_ent (l₀ + N + k) (m (l₀ + N + k)) ≤ 0 :=
        Finset.sum_nonpos fun k _ => hF_nonpos _
      have hbot : -(r : ℝ) * ((M / (l₀ : ℝ)) * Real.log (l₀ : ℝ) + V_tot / (Real.exp 1 * (l₀ : ℝ))) ≤
          ∑ k ∈ Finset.range r, F_ent (l₀ + k) (m (l₀ + k)) := by
        calc -(r : ℝ) * ((M / (l₀ : ℝ)) * Real.log (l₀ : ℝ) + V_tot / (Real.exp 1 * (l₀ : ℝ)))
            = ∑ _ ∈ Finset.range r, -((M / (l₀ : ℝ)) * Real.log (l₀ : ℝ) + V_tot / (Real.exp 1 * (l₀ : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ ∑ k ∈ Finset.range r, F_ent (l₀ + k) (m (l₀ + k)) :=
              Finset.sum_le_sum fun k _ => hF_low (l₀ + k) (Nat.le_add_right l₀ k)
      linarith
    have hsum2 : ∑ k ∈ Finset.range N, ((∫ p, f (l₀ + k) p ∂ν) - ∫ p, f (l₀ + k + r) p ∂ν) ≤
        (r : ℝ) * (M / (l₀ : ℝ)) := by
      have heq2 : ∑ k ∈ Finset.range N, ((∫ p, f (l₀ + k) p ∂ν) - ∫ p, f (l₀ + k + r) p ∂ν) =
          ∑ k ∈ Finset.range N, (-(∫ p, f (l₀ + k + r) p ∂ν) - -(∫ p, f (l₀ + k) p ∂ν)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [heq2, finset_range_telescope (fun l => -(∫ p, f l p ∂ν)) l₀ r N, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
      have htop0 : 0 ≤ ∑ k ∈ Finset.range r, ∫ p, f (l₀ + N + k) p ∂ν :=
        Finset.sum_nonneg fun k _ => integral_nonneg (hf0 _)
      have hbot : ∑ k ∈ Finset.range r, ∫ p, f (l₀ + k) p ∂ν ≤ (r : ℝ) * (M / (l₀ : ℝ)) :=
        (Finset.sum_le_sum fun k _ => (htail_f (l₀ + k) (Nat.le_add_right _ _)).trans
          (div_le_div_of_nonneg_left hM.le (by positivity) (Nat.cast_le.mpr (Nat.le_add_right _ _)))).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      linarith
    calc ∑ k ∈ Finset.range N, (F_ent (l₀ + k) (m (l₀ + k) + r) - F_ent (l₀ + k) (m (l₀ + k)))
        ≤ (r : ℝ) * ((M / (l₀ : ℝ)) * Real.log (l₀ : ℝ) + V_tot / (Real.exp 1 * (l₀ : ℝ))) + (r : ℝ) * (M / (l₀ : ℝ)) := by linarith
      _ = (r : ℝ) * (M / (l₀ : ℝ)) * (Real.log (l₀ : ℝ) + 1) + (r : ℝ) * V_tot / (Real.exp 1 * (l₀ : ℝ)) := by ring
  have hpart1 : (∑ k ∈ Finset.range N, ∫ p, |Pf (l₀ + k) (m (l₀ + k) + r) p - Pf (l₀ + k) (m (l₀ + k)) p| ∂ν) ≤ f_err := by
    let X (k : ℕ) : ℝ := Real.sqrt (4 * ∫ p, f (l₀ + k) p ∂ν)
    let Y (k : ℕ) : ℝ := Real.sqrt (F_ent (l₀ + k) (m (l₀ + k) + r) - F_ent (l₀ + k) (m (l₀ + k)))
    have hF_nn : ∀ k, 0 ≤ F_ent (l₀ + k) (m (l₀ + k) + r) - F_ent (l₀ + k) (m (l₀ + k)) := fun k =>
      (hEnt_step (l₀ + k) (m (l₀ + k)) (m (l₀ + k) + r) (Nat.le_add_right _ _)).1
    have hCS_k : (∑ k ∈ Finset.range N, ∫ p, |Pf (l₀ + k) (m (l₀ + k) + r) p - Pf (l₀ + k) (m (l₀ + k)) p| ∂ν) ^ 2 ≤
        (4 * ∑ k ∈ Finset.range N, ∫ p, f (l₀ + k) p ∂ν) *
        (∑ k ∈ Finset.range N, (F_ent (l₀ + k) (m (l₀ + k) + r) - F_ent (l₀ + k) (m (l₀ + k)))) := by
      have hsum_le : ∑ k ∈ Finset.range N, ∫ p, |Pf (l₀ + k) (m (l₀ + k) + r) p - Pf (l₀ + k) (m (l₀ + k)) p| ∂ν ≤
          ∑ k ∈ Finset.range N, X k * Y k := Finset.sum_le_sum fun k _ => by
        dsimp only [X, Y]; rw [← Real.sqrt_mul (mul_nonneg (by positivity) (integral_nonneg (hf0 _)))]
        exact Real.le_sqrt_of_sq_le (hEnt_step (l₀ + k) (m (l₀ + k)) (m (l₀ + k) + r) (Nat.le_add_right _ _)).2
      have hnn_L : 0 ≤ ∑ k ∈ Finset.range N, ∫ p, |Pf (l₀ + k) (m (l₀ + k) + r) p - Pf (l₀ + k) (m (l₀ + k)) p| ∂ν :=
        Finset.sum_nonneg fun k _ => integral_nonneg fun _ => abs_nonneg _
      refine (pow_le_pow_left₀ hnn_L hsum_le 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) X Y).trans_eq ?_)
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
          Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg (hf0 _)))
      · refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hF_nn k)
    exact Real.le_sqrt_of_sq_le (hCS_k.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hsum_f N) (by positivity))
      hsum_Ent (Finset.sum_nonneg fun k _ => hF_nn k) (by positivity)))
  -- 3. Perspective `Φ_persp` step & telescoping -> Part 2!
  have hPersp_step : ∀ l m₁ m₂, m₁ ≤ m₂ →
      0 ≤ Φ_persp l m₂ - Φ_persp l m₁ ∧
      ∫ p, |Pg l m₂ p - Pg l m₁ p| ∂ν ≤ (∫ p, |Pf l m₂ p - Pf l m₁ p| ∂ν) +
        Real.sqrt ((∫ p, f l p ∂ν) * (Φ_persp l m₂ - Φ_persp l m₁)) := fun l m₁ m₂ hm => by
    have hdiffg_int : Integrable (fun p => |Pg l m₂ p - Pg l m₁ p|) ν := ((hPg_int l m₂).sub (hPg_int l m₁)).abs
    have hdifff_int : Integrable (fun p => |Pf l m₂ p - Pf l m₁ p|) ν := ((hPf_int l m₂).sub (hPf_int l m₁)).abs
    have hΦ_prod : Φ_persp l m₂ - Φ_persp l m₁ =
        ∫ y, ((∫ x, perspPsi (Pf l m₂ (y, x)) (Pg l m₂ (y, x))) -
          (∫ x, perspPsi (Pf l m₁ (y, x)) (Pg l m₁ (y, x)))) ∂μ_fib := by
      dsimp only [Φ_persp]
      rw [MeasureTheory.integral_prod _ (hPsi_int l m₂), MeasureTheory.integral_prod _ (hPsi_int l m₁),
        ← integral_sub (hPsi_int l m₂).integral_prod_left (hPsi_int l m₁).integral_prod_left]
    let B_y (y : Y) : ℝ := ∫ x, f l (y, x)
    let C_y (y : Y) : ℝ := (∫ x, perspPsi (Pf l m₂ (y, x)) (Pg l m₂ (y, x))) -
      (∫ x, perspPsi (Pf l m₁ (y, x)) (Pg l m₁ (y, x)))
    have hBy_nn : ∀ y, 0 ≤ B_y y := fun y => integral_nonneg fun x => hf0 l (y, x)
    have hCy_nn : ∀ y, 0 ≤ C_y y := fun y =>
      (dyadicAvg_persp_gain_le hm hR (fun x => hg0 l (y, x)) (fun x => hgf l (y, x))
        (hf_slice l y) (hg_slice l y) (fun x hx => hf_supp l y x hx)).1
    have hcs := cs_integral_sqrt_le hBy_nn hCy_nn (hf_int l).integral_prod_left
      (((hPsi_int l m₂).integral_prod_left).sub ((hPsi_int l m₁).integral_prod_left))
    refine ⟨by rw [hΦ_prod]; exact integral_nonneg hCy_nn, ?_⟩
    rw [MeasureTheory.integral_prod _ hdiffg_int, MeasureTheory.integral_prod _ hdifff_int,
      MeasureTheory.integral_prod _ (hf_int l), hΦ_prod]
    have hmono := integral_mono hdiffg_int.integral_prod_left (hdifff_int.integral_prod_left.add hcs.1) fun y => by
      have h1 := (dyadicAvg_persp_gain_le hm hR (fun x => hg0 l (y, x)) (fun x => hgf l (y, x))
        (hf_slice l y) (hg_slice l y) (fun x hx => hf_supp l y x hx)).2
      rwa [Real.sqrt_mul (hBy_nn y)] at h1
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hdifff_int.integral_prod_left hcs.1] at hmono
    exact hmono.trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le hcs.2))
  -- Lipschitz change in `Φ_persp` when shifting `l ↦ l + r` at fixed resolution `k_m`:
  have hPersp_lip : ∀ l k_m,
      Φ_persp l k_m - Φ_persp (l + r) k_m ≤
        ∫ p, (|f (l + r) p - f l p| + 2 * |g (l + r) p - g l p|) ∂ν := fun l k_m => by
    dsimp only [Φ_persp]; rw [← integral_sub (hPsi_int l k_m) (hPsi_int (l + r) k_m)]
    have hpt : ∀ p, perspPsi (Pf l k_m p) (Pg l k_m p) - perspPsi (Pf (l + r) k_m p) (Pg (l + r) k_m p) ≤
        |Pf (l + r) k_m p - Pf l k_m p| + 2 * |Pg (l + r) k_m p - Pg l k_m p| := fun p =>
      (le_abs_self _).trans <| (by rw [abs_sub_comm] : |perspPsi (Pf l k_m p) (Pg l k_m p) -
        perspPsi (Pf (l + r) k_m p) (Pg (l + r) k_m p)| = |perspPsi (Pf (l + r) k_m p) (Pg (l + r) k_m p) -
        perspPsi (Pf l k_m p) (Pg l k_m p)|).trans_le
        (abs_perspPsi_sub_le (hPg_bnd l k_m p).1 (hPg_bnd l k_m p).2 (hPg_bnd (l + r) k_m p).1 (hPg_bnd (l + r) k_m p).2)
    have h1 := integral_mono ((hPsi_int l k_m).sub (hPsi_int (l + r) k_m))
      (((hPf_int (l + r) k_m).sub (hPf_int l k_m)).abs.add (((hPg_int (l + r) k_m).sub (hPg_int l k_m)).abs.const_mul 2)) hpt
    -- Contraction of `P_{k_m}` in `L¹`: `∫ |P_{k_m} h₁ - P_{k_m} h₂| ≤ ∫ |h₁ - h₂|`!
    have hL1_contr : ∀ {h₁ h₂ : Y × ℝ → ℝ}, Integrable h₁ ν → Integrable h₂ ν →
        (∀ y, Integrable (fun x => h₁ (y, x)) volume) → (∀ y, Integrable (fun x => h₂ (y, x)) volume) →
        (∀ y x, R < |x| → h₁ (y, x) = 0) → (∀ y x, R < |x| → h₂ (y, x) = 0) →
        (∀ y, Integrable (fun x => dyadicAvg k_m (fun t => h₁ (y, t)) x) volume) →
        Integrable (fun p : Y × ℝ => |dyadicAvg k_m (fun t => h₁ (p.1, t)) p.2 -
          dyadicAvg k_m (fun t => h₂ (p.1, t)) p.2|) ν →
        ∫ p, |dyadicAvg k_m (fun t => h₁ (p.1, t)) p.2 - dyadicAvg k_m (fun t => h₂ (p.1, t)) p.2| ∂ν ≤
          ∫ p, |h₁ p - h₂ p| ∂ν := fun {h₁ h₂} hh₁ hh₂ hs₁ hs₂ hsp₁ hsp₂ _ hdiff_int => by
      have hsub_int : Integrable (fun p => |h₁ p - h₂ p|) ν := (hh₁.sub hh₂).abs
      rw [MeasureTheory.integral_prod _ hdiff_int, MeasureTheory.integral_prod _ hsub_int]
      refine integral_mono hdiff_int.integral_prod_left hsub_int.integral_prod_left fun y => ?_
      have hsub_avg : ∀ x, |dyadicAvg k_m (fun t => h₁ (y, t)) x - dyadicAvg k_m (fun t => h₂ (y, t)) x| ≤
          dyadicAvg k_m (fun t => |h₁ (y, t) - h₂ (y, t)|) x := fun x => by
        unfold dyadicAvg; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity),
          ← integral_sub (hs₁ y).integrableOn (hs₂ y).integrableOn]
        exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      have hsp_abs : ∀ x, R < |x| → |h₁ (y, x) - h₂ (y, x)| = 0 := fun x hx => by rw [hsp₁ y x hx, hsp₂ y x hx, sub_self, abs_zero]
      have hint_abs := integral_dyadicAvg_of_supp (m := k_m) hR ((hs₁ y).sub (hs₂ y)).abs hsp_abs
      have hdiff_y : Integrable (fun x => |dyadicAvg k_m (fun t => h₁ (y, t)) x - dyadicAvg k_m (fun t => h₂ (y, t)) x|) volume :=
        ((integral_dyadicAvg_of_supp (m := k_m) hR (hs₁ y) (hsp₁ y)).1.sub
         (integral_dyadicAvg_of_supp (m := k_m) hR (hs₂ y) (hsp₂ y)).1).abs
      exact (integral_mono hdiff_y hint_abs.1 hsub_avg).trans_eq hint_abs.2
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1
    have hPf_diff_int : Integrable (fun p => |Pf (l + r) k_m p - Pf l k_m p|) ν := ((hPf_int (l + r) k_m).sub (hPf_int l k_m)).abs
    have hPg_diff_int : Integrable (fun p => |Pg (l + r) k_m p - Pg l k_m p|) ν := ((hPg_int (l + r) k_m).sub (hPg_int l k_m)).abs
    have hf_diff_int : Integrable (fun p => |f (l + r) p - f l p|) ν := ((hf_int (l + r)).sub (hf_int l)).abs
    have hg_diff_int : Integrable (fun p => |g (l + r) p - g l p|) ν := ((hg_int (l + r)).sub (hg_int l)).abs
    rw [integral_add hPf_diff_int (hPg_diff_int.const_mul 2), integral_const_mul] at h1
    rw [integral_add hf_diff_int (hg_diff_int.const_mul 2), integral_const_mul]
    have hcf := hL1_contr (hf_int (l + r)) (hf_int l) (hf_slice (l + r)) (hf_slice l) (hf_supp (l + r)) (hf_supp l)
      (fun y => (integral_dyadicAvg_of_supp (m := k_m) hR (hf_slice (l + r) y) (hf_supp (l + r) y)).1)
      ((hPf_int (l + r) k_m).sub (hPf_int l k_m)).abs
    have hcg := hL1_contr (hg_int (l + r)) (hg_int l) (hg_slice (l + r)) (hg_slice l) (hg_supp (l + r)) (hg_supp l)
      (fun y => (integral_dyadicAvg_of_supp (m := k_m) hR (hg_slice (l + r) y) (hg_supp (l + r) y)).1)
      ((hPg_int (l + r) k_m).sub (hPg_int l k_m)).abs
    linarith
  have hsum_Persp : ∑ k ∈ Finset.range N, (Φ_persp (l₀ + k) (m (l₀ + k) + r) - Φ_persp (l₀ + k) (m (l₀ + k))) ≤
      (r : ℝ) * (M / (l₀ : ℝ)) + ∑ k ∈ Finset.range N, ∫ p, (|f (l₀ + k + r) p - f (l₀ + k) p| +
        2 * |g (l₀ + k + r) p - g (l₀ + k) p|) ∂ν := by
    have h1 : ∑ k ∈ Finset.range N, (Φ_persp (l₀ + k) (m (l₀ + k) + r) - Φ_persp (l₀ + k) (m (l₀ + k))) ≤
        (∑ k ∈ Finset.range N, (Φ_persp (l₀ + k + r) (m (l₀ + k + r)) - Φ_persp (l₀ + k) (m (l₀ + k)))) +
        ∑ k ∈ Finset.range N, ∫ p, (|f (l₀ + k + r) p - f (l₀ + k) p| +
          2 * |g (l₀ + k + r) p - g (l₀ + k) p|) ∂ν := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hstep := (hPersp_step (l₀ + k) (m (l₀ + k) + r) (m (l₀ + k + r))
        (dyadicScale_add_ge (hb_le.trans (Nat.le_add_right l₀ k)))).1
      have hlip := hPersp_lip (l₀ + k) (m (l₀ + k + r))
      linarith
    have htele : ∑ k ∈ Finset.range N, (Φ_persp (l₀ + k + r) (m (l₀ + k + r)) - Φ_persp (l₀ + k) (m (l₀ + k))) ≤
        (r : ℝ) * (M / (l₀ : ℝ)) := by
      rw [finset_range_telescope (fun l => Φ_persp l (m l)) l₀ r N]
      have hbot_nn : 0 ≤ ∑ k ∈ Finset.range r, Φ_persp (l₀ + k) (m (l₀ + k)) :=
        Finset.sum_nonneg fun k _ => integral_nonneg fun p => (perspPsi_bounds (hPg_bnd _ _ p).1 (hPg_bnd _ _ p).2).1
      have htop_le : ∑ k ∈ Finset.range r, Φ_persp (l₀ + N + k) (m (l₀ + N + k)) ≤ (r : ℝ) * (M / (l₀ : ℝ)) := by
        calc ∑ k ∈ Finset.range r, Φ_persp (l₀ + N + k) (m (l₀ + N + k))
            ≤ ∑ k ∈ Finset.range r, ∫ p, f (l₀ + N + k) p ∂ν := Finset.sum_le_sum fun k _ => by
              rw [← hint_Pf_eq (l₀ + N + k) (m (l₀ + N + k))]
              exact integral_mono (hPsi_int _ _) (hPf_int _ _) fun p => (perspPsi_bounds (hPg_bnd _ _ p).1 (hPg_bnd _ _ p).2).2
          _ ≤ ∑ _ ∈ Finset.range r, (M / (l₀ : ℝ)) := Finset.sum_le_sum fun k _ =>
              (htail_f (l₀ + N + k) (by omega)).trans
                (div_le_div_of_nonneg_left hM.le (by positivity) (Nat.cast_le.mpr (by omega)))
          _ = (r : ℝ) * (M / (l₀ : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    linarith
  refine ⟨hpart1, ?_⟩
  have hP_nn : ∀ k, 0 ≤ Φ_persp (l₀ + k) (m (l₀ + k) + r) - Φ_persp (l₀ + k) (m (l₀ + k)) := fun k =>
    (hPersp_step (l₀ + k) (m (l₀ + k)) (m (l₀ + k) + r) (Nat.le_add_right _ _)).1
  have hsum_g : ∑ k ∈ Finset.range N, ∫ p, |Pg (l₀ + k) (m (l₀ + k) + r) p - Pg (l₀ + k) (m (l₀ + k)) p| ∂ν ≤
      (∑ k ∈ Finset.range N, ∫ p, |Pf (l₀ + k) (m (l₀ + k) + r) p - Pf (l₀ + k) (m (l₀ + k)) p| ∂ν) +
      ∑ k ∈ Finset.range N, Real.sqrt ((∫ p, f (l₀ + k) p ∂ν) *
        (Φ_persp (l₀ + k) (m (l₀ + k) + r) - Φ_persp (l₀ + k) (m (l₀ + k)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (hPersp_step (l₀ + k) (m (l₀ + k)) (m (l₀ + k) + r) (Nat.le_add_right _ _)).2
  have hCS_g : (∑ k ∈ Finset.range N, Real.sqrt ((∫ p, f (l₀ + k) p ∂ν) *
      (Φ_persp (l₀ + k) (m (l₀ + k) + r) - Φ_persp (l₀ + k) (m (l₀ + k))))) ^ 2 ≤
      M * ((r : ℝ) * (M / (l₀ : ℝ)) + ∑ k ∈ Finset.range N, ∫ p, (|f (l₀ + k + r) p - f (l₀ + k) p| +
        2 * |g (l₀ + k + r) p - g (l₀ + k) p|) ∂ν) := by
    let X (k : ℕ) : ℝ := Real.sqrt (∫ p, f (l₀ + k) p ∂ν)
    let Y (k : ℕ) : ℝ := Real.sqrt (Φ_persp (l₀ + k) (m (l₀ + k) + r) - Φ_persp (l₀ + k) (m (l₀ + k)))
    have heq : ∑ k ∈ Finset.range N, Real.sqrt ((∫ p, f (l₀ + k) p ∂ν) *
        (Φ_persp (l₀ + k) (m (l₀ + k) + r) - Φ_persp (l₀ + k) (m (l₀ + k)))) = ∑ k ∈ Finset.range N, X k * Y k :=
      Finset.sum_congr rfl fun k _ => Real.sqrt_mul (integral_nonneg (hf0 _)) _
    rw [heq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) X Y).trans ?_
    have hX : ∑ k ∈ Finset.range N, X k ^ 2 ≤ M :=
      (Finset.sum_congr rfl fun k _ => Real.sq_sqrt (integral_nonneg (hf0 _))).trans_le (hsum_f N)
    have hY : ∑ k ∈ Finset.range N, Y k ^ 2 =
        ∑ k ∈ Finset.range N, (Φ_persp (l₀ + k) (m (l₀ + k) + r) - Φ_persp (l₀ + k) (m (l₀ + k))) :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hP_nn k)
    rw [hY]
    exact mul_le_mul hX hsum_Persp (Finset.sum_nonneg fun k _ => hP_nn k) hM.le
  exact hsum_g.trans (add_le_add hpart1 (Real.le_sqrt_of_sq_le hCS_g))

end SmallParameterStandardMap.TwoPeak.R18
