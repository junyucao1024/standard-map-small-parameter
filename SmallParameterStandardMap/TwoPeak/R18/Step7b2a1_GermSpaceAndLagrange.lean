module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b3b2b_EndTransferShear
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b3d_EndRecentering

@[expose] public section

/-!
# `R18` Step 7b2a1: Compact Analytic Germ Space, Lagrange Shear Bound & Forward-Difference Recovery

Provides the self-contained analytic-germ and interpolation toolkit for `R07` L152–159:
1. Compact metric space `GermSpace := I1 × (ℤ → (Fin 2 × Fin 2 → I1))` encoding real-analytic
   `2 × 2` matrix germs `A(t)` at `0` with radius `ρ ∈ (0, 1]` and Cauchy bound `‖A‖ ≤ ρ⁻¹`:
   - `evalGerm g t`: real power-series evaluation on `|t| < g.1`;
   - `analyticAt_evalGermEntry`: real-analyticity at `0` whenever `0 < (g.1 : ℝ)`;
   - `tendsto_evalGerm_of_tendsto`: joint convergence `evalGerm (g_n) (t_n) → evalGerm g t`;
   - `measurable_evalGerm`: joint measurability in `(g, t)` on `GermSpace × ℝ`.
2. `holo_end_transfer_unif_bound`: Lagrange interpolation bound turning uniform bounds at `q + 1`
   separated real points + the `exists_end_transfer_shear` decomposition into a uniform sup-norm
   bound on the entire complex disk `ball (0 : ℂ) r_end` (`R07` L153–155).
3. `fwdDiff` & `tendsto_fwdDiff_holo_re`: exact recovery of `(iteratedDeriv m f 0).re` as a limit
   of real forward differences `fwdDiff m (fun t => (f t).re) ((N + 1)⁻¹)` for holomorphic `f`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Compact Metric Germ Space `GermSpace` -/

abbrev GermCoeff := Fin 2 × Fin 2 → I1
abbrev GermSpace := I1 × (ℤ → GermCoeff)

/-- Real power-series evaluation of the `(i, j)` entry of a germ code `g : GermSpace` at `t : ℝ`. -/
def evalGermEntry (g : GermSpace) (i j : Fin 2) (t : ℝ) : ℝ :=
  if |t| < (g.1 : ℝ) then
    ∑' m : ℕ, ((g.2 (m : ℤ) (i, j) : ℝ) / (g.1 : ℝ)) * (t / (g.1 : ℝ)) ^ m
  else 0

/-- Matrix evaluation of a germ code `g : GermSpace` at `t : ℝ`. -/
def evalGerm (g : GermSpace) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => evalGermEntry g i j t

lemma evalGerm_apply (g : GermSpace) (t : ℝ) (i j : Fin 2) :
    evalGerm g t i j = evalGermEntry g i j t := rfl

/-- Complex power series matching `evalGermEntry g i j` on real arguments when `0 < g.1`. -/
private def evalGermEntryC (g : GermSpace) (i j : Fin 2) (z : ℂ) : ℂ :=
  ∑' m : ℕ, (((g.2 (m : ℤ) (i, j) : ℝ) / ((g.1 : ℝ) ^ (m + 1)) : ℝ) : ℂ) * z ^ m

lemma summable_evalGermEntry (g : GermSpace) {t : ℝ} (hg : 0 < (g.1 : ℝ)) (ht : |t| < (g.1 : ℝ))
    (i j : Fin 2) :
    Summable (fun m : ℕ => ((g.2 (m : ℤ) (i, j) : ℝ) / (g.1 : ℝ)) * (t / (g.1 : ℝ)) ^ m) := by
  have hq0 : 0 ≤ |t| / (g.1 : ℝ) := by positivity
  have hq1 : |t| / (g.1 : ℝ) < 1 := (div_lt_one hg).mpr ht
  refine Summable.of_norm_bounded (g := fun m : ℕ => (g.1 : ℝ)⁻¹ * (|t| / (g.1 : ℝ)) ^ m)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left _) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hg, abs_pow, abs_div, abs_of_pos hg, div_eq_mul_inv]
  have hu : |(g.2 (m : ℤ) (i, j) : ℝ)| ≤ 1 := abs_le.mpr (g.2 (m : ℤ) (i, j)).2
  calc |(g.2 (m : ℤ) (i, j) : ℝ)| * (g.1 : ℝ)⁻¹ * (|t| / (g.1 : ℝ)) ^ m
      ≤ 1 * (g.1 : ℝ)⁻¹ * (|t| / (g.1 : ℝ)) ^ m := by gcongr
    _ = (g.1 : ℝ)⁻¹ * (|t| / (g.1 : ℝ)) ^ m := by ring

lemma analyticAt_evalGermEntry (g : GermSpace) (hg : 0 < (g.1 : ℝ)) (i j : Fin 2) :
    AnalyticAt ℝ (fun t => evalGerm g t i j) 0 := by
  let ρ : ℝ := (g.1 : ℝ)
  let c : ℕ → ℂ := fun m => (((g.2 (m : ℤ) (i, j) : ℝ) / (ρ ^ (m + 1)) : ℝ) : ℂ)
  have hc_le : ∀ m : ℕ, ‖c m‖ ≤ ρ⁻¹ / ρ ^ m := fun m => by
    dsimp only [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hg _)]
    have hu : |(g.2 (m : ℤ) (i, j) : ℝ)| ≤ 1 := abs_le.mpr (g.2 (m : ℤ) (i, j)).2
    calc |(g.2 (m : ℤ) (i, j) : ℝ)| / ρ ^ (m + 1) ≤ 1 / ρ ^ (m + 1) := by gcongr
      _ = ρ⁻¹ / ρ ^ m := by rw [pow_succ]; field_simp [hg.ne']
  have hdiffC : DifferentiableOn ℂ (evalGermEntryC g i j) (ball 0 ρ) := fun z hz =>
    (hasDerivAt_cauchy_tsum hg (inv_nonneg.mpr hg.le) hc_le hz).differentiableAt.differentiableWithinAt
  have hanC : AnalyticAt ℂ (evalGermEntryC g i j) 0 :=
    hdiffC.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hg))
  have hanR : AnalyticAt ℝ (fun t : ℝ => (evalGermEntryC g i j (t : ℂ)).re) 0 := by
    have h0 : Complex.ofRealCLM (0 : ℝ) = (0 : ℂ) := rfl
    have hanC' : AnalyticAt ℝ (evalGermEntryC g i j) (Complex.ofRealCLM (0 : ℝ)) := by
      rw [h0]; exact hanC.restrictScalars
    have h1 : AnalyticAt ℝ (evalGermEntryC g i j ∘ Complex.ofRealCLM) 0 :=
      hanC'.comp (Complex.ofRealCLM.analyticAt 0)
    exact (Complex.reCLM.analyticAt _).comp h1
  refine hanR.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ρ) ρ from ⟨by linarith, hg⟩)] with t ht
  have ht_abs : |t| < (g.1 : ℝ) := abs_lt.mpr ht
  dsimp only [evalGerm, Matrix.of_apply, evalGermEntry, evalGermEntryC]
  simp only [ht_abs, ↓reduceIte]
  have hterm : ∀ m : ℕ, ((((g.2 (m : ℤ) (i, j) : ℝ) / (g.1 : ℝ) ^ (m + 1) : ℝ) : ℂ) * (t : ℂ) ^ m) =
      ((((g.2 (m : ℤ) (i, j) : ℝ) / (g.1 : ℝ)) * (t / (g.1 : ℝ)) ^ m : ℝ) : ℂ) := fun m => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]; congr 1
    rw [div_pow, pow_succ]; field_simp [hg.ne']
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Joint continuity of `evalGerm` in `(g, t)` at any point with `|t| < g.1`. -/
lemma tendsto_evalGerm_of_tendsto {g_seq : ℕ → GermSpace} {g : GermSpace}
    {t_seq : ℕ → ℝ} {t : ℝ} (hg_pos : 0 < (g.1 : ℝ)) (ht_lt : |t| < (g.1 : ℝ))
    (hg : Tendsto g_seq atTop (𝓝 g)) (ht : Tendsto t_seq atTop (𝓝 t)) :
    Tendsto (fun n => evalGerm (g_seq n) (t_seq n)) atTop (𝓝 (evalGerm g t)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  let ρ : ℝ := (g.1 : ℝ)
  let θ : ℝ := (|t| / ρ + 1) / 2
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ1 : θ < 1 := by dsimp only [θ]; have : |t| / ρ < 1 := (div_lt_one hg_pos).mpr ht_lt; linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hρ_lim : Tendsto (fun n => (g_seq n).1.val) atTop (𝓝 ρ) :=
    (continuous_subtypeVal.comp continuous_fst).tendsto g |>.comp hg
  have hdiv_lim : Tendsto (fun n => |t_seq n| / (g_seq n).1.val) atTop (𝓝 (|t| / ρ)) :=
    (continuous_abs.tendsto t |>.comp ht).div hρ_lim hg_pos.ne'
  have htail_lim : Tendsto (fun M : ℕ => (4 / (ρ * (1 - θ))) * θ ^ M) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul (4 / (ρ * (1 - θ)))
  obtain ⟨M, hM⟩ := (htail_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))).exists
  let term (g' : GermSpace) (t' : ℝ) (m : ℕ) : ℝ :=
    ((g'.2 (m : ℤ) (i, j) : ℝ) / (g'.1 : ℝ)) * (t' / (g'.1 : ℝ)) ^ m
  have hfin_lim : Tendsto (fun n => ∑ m ∈ Finset.range M, term (g_seq n) (t_seq n) m) atTop
      (𝓝 (∑ m ∈ Finset.range M, term g t m)) := by
    refine tendsto_finsetSum _ fun m _ => ?_
    have hcont_u : Continuous (fun g' : GermSpace => (g'.2 (m : ℤ) (i, j) : ℝ)) :=
      continuous_subtypeVal.comp ((continuous_apply (i, j) : Continuous fun c : GermCoeff => c (i, j)).comp
        ((continuous_apply (m : ℤ) : Continuous fun s : ℤ → GermCoeff => s (m : ℤ)).comp continuous_snd))
    have hu_lim : Tendsto (fun n => ((g_seq n).2 (m : ℤ) (i, j) : ℝ)) atTop (𝓝 ((g.2 (m : ℤ) (i, j) : ℝ))) :=
      (hcont_u.tendsto g).comp hg
    exact (hu_lim.div hρ_lim hg_pos.ne').mul ((ht.div hρ_lim hg_pos.ne').pow m)
  have hρ_ev : ∀ᶠ n in atTop, ρ / 2 < (g_seq n).1.val := hρ_lim.eventually (Ioi_mem_nhds (by linarith))
  have hdiv_ev : ∀ᶠ n in atTop, |t_seq n| / (g_seq n).1.val < θ :=
    hdiv_lim.eventually (Iio_mem_nhds (by dsimp only [θ]; have : |t| / ρ < 1 := (div_lt_one hg_pos).mpr ht_lt; linarith))
  have hfin_ev : ∀ᶠ n in atTop, |∑ m ∈ Finset.range M, term (g_seq n) (t_seq n) m -
      ∑ m ∈ Finset.range M, term g t m| < ε / 3 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hfin_lim (ε / 3) (by linarith)
  have htail_bound : ∀ (g' : GermSpace) (t' : ℝ), ρ / 2 < (g'.1 : ℝ) → |t'| / (g'.1 : ℝ) < θ →
      |evalGermEntry g' i j t' - ∑ m ∈ Finset.range M, term g' t' m| ≤ (2 / (ρ * (1 - θ))) * θ ^ M := by
    intro g' t' hρ' hdiv'
    have hg'_pos : 0 < (g'.1 : ℝ) := by linarith
    have ht'_lt : |t'| < (g'.1 : ℝ) := (div_lt_one hg'_pos).mp (hdiv'.trans hθ1)
    have hs' := summable_evalGermEntry g' hg'_pos ht'_lt i j
    dsimp only [evalGermEntry]; simp only [ht'_lt, ↓reduceIte]
    rw [← hs'.sum_add_tsum_nat_add M, add_sub_cancel_left]
    have hsm : Summable (fun k : ℕ => (2 / ρ) * (θ ^ M * θ ^ k)) :=
      ((summable_geometric_of_lt_one hθ0 hθ1).mul_left (θ ^ M)).mul_left (2 / ρ)
    have hterm_le : ∀ k : ℕ, ‖term g' t' (k + M)‖ ≤ (2 / ρ) * (θ ^ M * θ ^ k) := fun k => by
      dsimp only [term]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hg'_pos, abs_pow, abs_div, abs_of_pos hg'_pos]
      have hu : |(g'.2 ((k + M : ℕ) : ℤ) (i, j) : ℝ)| ≤ 1 := abs_le.mpr (g'.2 ((k + M : ℕ) : ℤ) (i, j)).2
      have hinv : (g'.1 : ℝ)⁻¹ ≤ 2 / ρ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hg'_pos hg_pos]; linarith
      calc |(g'.2 ((k + M : ℕ) : ℤ) (i, j) : ℝ)| / (g'.1 : ℝ) * (|t'| / (g'.1 : ℝ)) ^ (k + M)
          ≤ 1 * (g'.1 : ℝ)⁻¹ * θ ^ (k + M) := by
            rw [div_eq_mul_inv]; gcongr
        _ ≤ (2 / ρ) * (θ ^ M * θ ^ k) := by
            rw [one_mul, pow_add, mul_comm (θ ^ k)]; gcongr
    have hnorm := norm_tsum_le_tsum_norm (hs'.comp_injective (add_left_injective M)).norm
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (((hs'.comp_injective (add_left_injective M)).norm.tsum_le_tsum hterm_le hsm).trans_eq ?_)
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hθ0 hθ1]
    field_simp [hg_pos.ne', h1θ.ne']
  filter_upwards [hρ_ev, hdiv_ev, hfin_ev] with n hρn hdivn hfinn
  rw [Real.dist_eq, evalGerm_apply, evalGerm_apply]
  have ht1 := htail_bound (g_seq n) (t_seq n) hρn hdivn
  have ht2 := htail_bound g t (by linarith) (by dsimp only [θ]; have : |t| / ρ < 1 := (div_lt_one hg_pos).mpr ht_lt; linarith)
  have htri : |evalGermEntry (g_seq n) i j (t_seq n) - evalGermEntry g i j t| ≤
      |evalGermEntry (g_seq n) i j (t_seq n) - ∑ m ∈ Finset.range M, term (g_seq n) (t_seq n) m| +
      |∑ m ∈ Finset.range M, term (g_seq n) (t_seq n) m - ∑ m ∈ Finset.range M, term g t m| +
      |evalGermEntry g i j t - ∑ m ∈ Finset.range M, term g t m| := by
    have h1 := abs_sub_le (evalGermEntry (g_seq n) i j (t_seq n)) (∑ m ∈ Finset.range M, term (g_seq n) (t_seq n) m) (evalGermEntry g i j t)
    have h2 := abs_sub_le (∑ m ∈ Finset.range M, term (g_seq n) (t_seq n) m) (∑ m ∈ Finset.range M, term g t m) (evalGermEntry g i j t)
    rw [abs_sub_comm (∑ m ∈ Finset.range M, term g t m)] at h2; linarith
  have h24 : 2 * (2 / (ρ * (1 - θ)) * θ ^ M) = 4 / (ρ * (1 - θ)) * θ ^ M := by ring
  linarith

/-- Joint measurability of `(g, t) ↦ evalGerm g t` on `GermSpace × ℝ`. -/
lemma measurable_evalGerm : Measurable (fun p : GermSpace × ℝ => evalGerm p.1 p.2) := by
  have : BorelSpace GermCoeff := Pi.borelSpace
  have : BorelSpace (ℤ → GermCoeff) := Pi.borelSpace
  have : BorelSpace GermSpace := inferInstance
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  let partSum (N : ℕ) (p : GermSpace × ℝ) : ℝ :=
    ∑ m ∈ Finset.range N, ((p.1.2 (m : ℤ) (i, j) : ℝ) / (p.1.1 : ℝ)) * (p.2 / (p.1.1 : ℝ)) ^ m
  have hpart_m : ∀ N : ℕ, Measurable (partSum N) := fun N => by
    refine Finset.measurable_sum _ fun m _ => ?_
    have h1 : Measurable (fun p : GermSpace × ℝ => (p.1.2 (m : ℤ) (i, j) : ℝ)) :=
      measurable_subtypeVal.comp ((measurable_pi_apply (i, j)).comp
        ((measurable_pi_apply (m : ℤ)).comp (measurable_snd.comp measurable_fst)))
    have h2 : Measurable (fun p : GermSpace × ℝ => (p.1.1 : ℝ)) :=
      measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)
    exact (h1.div h2).mul ((measurable_snd.div h2).pow_const m)
  have hopen : IsOpen { p : GermSpace × ℝ | |p.2| < (p.1.1 : ℝ) } :=
    isOpen_lt (continuous_abs.comp continuous_snd) (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))
  let approx (N : ℕ) (p : GermSpace × ℝ) : ℝ := if |p.2| < (p.1.1 : ℝ) then partSum N p else 0
  have happrox_m : ∀ N : ℕ, Measurable (approx N) := fun N =>
    Measurable.ite hopen.measurableSet (hpart_m N) measurable_const
  refine measurable_of_tendsto_metrizable happrox_m (tendsto_pi_nhds.mpr fun p => ?_)
  dsimp only [approx, evalGerm, Matrix.of_apply, evalGermEntry]
  split_ifs with hlt
  · have hg_pos : 0 < (p.1.1 : ℝ) := lt_of_le_of_lt (abs_nonneg _) hlt
    exact (summable_evalGermEntry p.1 hg_pos hlt i j).hasSum.tendsto_sum_nat
  · exact tendsto_const_nhds

/-! ## 2. Lagrange Interpolation Bound for Polynomial-Shear Holomorphic Transfer Matrix (`R07` L152–155) -/

/-- A complex polynomial of degree `≤ q` vanishing at `q + 1` distinct points vanishes everywhere. -/
private lemma poly_eval_zero_of_roots : ∀ (q : ℕ) (c x : Fin (q + 1) → ℂ),
    (∀ a b : Fin (q + 1), a ≠ b → x a ≠ x b) →
    (∀ a : Fin (q + 1), ∑ r : Fin (q + 1), c r * (x a) ^ r.val = 0) →
    ∀ t : ℂ, ∑ r : Fin (q + 1), c r * t ^ r.val = 0
  | 0, c, x, _, hroot, t => by
    have h0 := hroot 0; simpa using h0
  | q + 1, c, x, hinj, hroot, t => by
    let x_last : ℂ := x (Fin.last (q + 1))
    let c' : Fin (q + 1) → ℂ := fun j =>
      ∑ r ∈ Finset.univ.filter (fun r : Fin (q + 2) => j.val < r.val), c r * x_last ^ (r.val - 1 - j.val)
    have hfac : ∀ u : ℂ, ∑ r : Fin (q + 2), c r * u ^ r.val =
        (u - x_last) * ∑ j : Fin (q + 1), c' j * u ^ j.val := fun u => by
      have hsub : ∑ r : Fin (q + 2), c r * u ^ r.val =
          ∑ r : Fin (q + 2), c r * (u ^ r.val - x_last ^ r.val) := by
        have hl := hroot (Fin.last (q + 1))
        calc ∑ r : Fin (q + 2), c r * u ^ r.val
            = ∑ r : Fin (q + 2), c r * u ^ r.val - ∑ r : Fin (q + 2), c r * x_last ^ r.val := by rw [hl, sub_zero]
          _ = ∑ r : Fin (q + 2), c r * (u ^ r.val - x_last ^ r.val) := by rw [← Finset.sum_sub_distrib]; congr 1; ext r; ring
      rw [hsub]
      have hgeom : ∀ r : Fin (q + 2), c r * (u ^ r.val - x_last ^ r.val) =
          (u - x_last) * ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => j.val < r.val),
            c r * x_last ^ (r.val - 1 - j.val) * u ^ j.val := fun r => by
        cases hr : r.val with
        | zero => simp
        | succ m =>
          have hg := geom_sum₂_mul u x_last (m + 1)
          simp only [Nat.add_sub_cancel] at hg
          have hsum_j : ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => j.val < m + 1),
              c r * x_last ^ (m - j.val) * u ^ j.val =
              c r * ∑ k ∈ Finset.range (m + 1), u ^ k * x_last ^ (m - k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro j₁ _ j₂ _ heq; exact Fin.ext heq
            · intro k hk
              have hlt : k < m + 1 := Finset.mem_range.mp hk
              exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            · intro j _; ring
          rw [show m + 1 - 1 = m by omega, hsum_j]
          calc c r * (u ^ (m + 1) - x_last ^ (m + 1))
              = c r * ((∑ k ∈ Finset.range (m + 1), u ^ k * x_last ^ (m - k)) * (u - x_last)) := by rw [hg]
            _ = (u - x_last) * (c r * ∑ k ∈ Finset.range (m + 1), u ^ k * x_last ^ (m - k)) := by ring
      simp_rw [hgeom, ← Finset.mul_sum]; congr 1
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c']; rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    have hroot' : ∀ a : Fin (q + 1), ∑ j : Fin (q + 1), c' j * (x a.castSucc) ^ j.val = 0 := fun a => by
      have h1 := hroot a.castSucc
      rw [hfac] at h1
      have hne : x a.castSucc - x_last ≠ 0 :=
        sub_ne_zero.mpr (hinj a.castSucc (Fin.last (q + 1)) (Fin.castSucc_lt_last a).ne)
      exact (mul_eq_zero.mp h1).resolve_left hne
    have hinj' : ∀ a b : Fin (q + 1), a ≠ b → x a.castSucc ≠ x b.castSucc := fun a b hab =>
      hinj a.castSucc b.castSucc (fun h => hab (Fin.castSucc_injective _ h))
    rw [hfac t, poly_eval_zero_of_roots q c' (fun a => x a.castSucc) hinj' hroot' t, mul_zero]

/-- Expanding a monic product `∏ b ∈ S, (t - f b)` into monomials of degree `≤ S.card`. -/
private lemma prod_linear_eq_poly {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ) :
    ∃ d : Fin (S.card + 1) → ℂ, ∀ t : ℂ, ∏ b ∈ S, (t - f b) = ∑ r : Fin (S.card + 1), d r * t ^ r.val := by
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => 1, fun t => by rw [Finset.prod_empty, Fin.sum_univ_eq_sum_range (fun k => (1 : ℂ) * t ^ k)]; simp⟩
  | @insert a S ha ih =>
    obtain ⟨d, hd⟩ := ih
    let d' : Fin ((insert a S).card + 1) → ℂ := fun r =>
      (if h1 : 0 < r.val then d ⟨r.val - 1, by have := Finset.card_insert_of_notMem ha; omega⟩ else 0) -
      (if h2 : r.val < S.card + 1 then f a * d ⟨r.val, h2⟩ else 0)
    refine ⟨d', fun t => ?_⟩
    rw [Finset.prod_insert ha, hd t]
    have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    have hsum1 : ∑ r : Fin ((insert a S).card + 1),
        (if h1 : 0 < r.val then d ⟨r.val - 1, by omega⟩ else 0) * t ^ r.val =
        t * ∑ j : Fin (S.card + 1), d j * t ^ j.val := by
      rw [Finset.mul_sum]
      have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin ((insert a S).card + 1) => 0 < r.val),
          (if h1 : 0 < r.val then d ⟨r.val - 1, by have := r.isLt; omega⟩ else 0) * t ^ r.val =
          ∑ j : Fin (S.card + 1), t * (d j * t ^ j.val) := by
        refine Finset.sum_bij (fun r _ => ⟨r.val - 1, by have := r.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ heq
          have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
          have := congrArg (fun x : Fin (S.card + 1) => x.val) heq; dsimp only at this; exact Fin.ext (by omega)
        · intro j _
          exact ⟨⟨j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, Fin.ext (by simp)⟩
        · intro r hr
          have h1 := (Finset.mem_filter.mp hr).2
          simp only [h1, ↓reduceDIte]
          have hpow : t ^ r.val = t * t ^ (r.val - 1) := by
            conv_lhs => rw [show r.val = (r.val - 1) + 1 by omega]
            rw [pow_succ']
          rw [hpow]; ring
      rw [← hbi, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    have hsum2 : ∑ r : Fin ((insert a S).card + 1),
        (if h2 : r.val < S.card + 1 then f a * d ⟨r.val, h2⟩ else 0) * t ^ r.val =
        f a * ∑ j : Fin (S.card + 1), d j * t ^ j.val := by
      rw [Finset.mul_sum]
      have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin ((insert a S).card + 1) => r.val < S.card + 1),
          (if h2 : r.val < S.card + 1 then f a * d ⟨r.val, h2⟩ else 0) * t ^ r.val =
          ∑ j : Fin (S.card + 1), f a * (d j * t ^ j.val) := by
        refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ heq; exact Fin.ext (congrArg (fun x : Fin (S.card + 1) => x.val) heq)
        · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
        · intro r hr; simp only [(Finset.mem_filter.mp hr).2, ↓reduceDIte]; ring
      rw [← hbi, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    calc (t - f a) * ∑ j : Fin (S.card + 1), d j * t ^ j.val
        = t * ∑ j : Fin (S.card + 1), d j * t ^ j.val - f a * ∑ j : Fin (S.card + 1), d j * t ^ j.val := by ring
      _ = _ := by rw [← hsum1, ← hsum2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by dsimp only [d']; ring

/-- Complex Lagrange interpolation identity for degree-`≤ q` polynomials at `q + 1` distinct nodes. -/
lemma lagrange_interp_complex {q : ℕ} (c x : Fin (q + 1) → ℂ)
    (hinj : ∀ a b : Fin (q + 1), a ≠ b → x a ≠ x b) (t : ℂ) :
    (∑ r : Fin (q + 1), c r * t ^ r.val) =
      ∑ a : Fin (q + 1), (∑ r : Fin (q + 1), c r * (x a) ^ r.val) *
        ∏ b ∈ Finset.univ.erase a, ((t - x b) / (x a - x b)) := by
  let P (u : ℂ) : ℂ := ∑ r : Fin (q + 1), c r * u ^ r.val
  have hlag_poly : ∀ a : Fin (q + 1), ∃ d : Fin (q + 1) → ℂ, ∀ u : ℂ,
      ∏ b ∈ Finset.univ.erase a, ((u - x b) / (x a - x b)) = ∑ r : Fin (q + 1), d r * u ^ r.val := fun a => by
    obtain ⟨d₀, hd₀⟩ := prod_linear_eq_poly (Finset.univ.erase a) x
    have hcard : (Finset.univ.erase a).card = q := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
    let denom : ℂ := ∏ b ∈ Finset.univ.erase a, (x a - x b)
    refine ⟨fun r => denom⁻¹ * d₀ ⟨r.val, by omega⟩, fun u => ?_⟩
    rw [Finset.prod_div_distrib, hd₀ u, div_eq_mul_inv, mul_comm, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h; exact Fin.ext (congrArg (fun x : Fin (q + 1) => x.val) h)
    · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro r _; dsimp only; ring
  choose d_lag hd_lag using hlag_poly
  let c_diff : Fin (q + 1) → ℂ := fun r => c r - ∑ a : Fin (q + 1), P (x a) * d_lag a r
  have hdiff_eq : ∀ u : ℂ, ∑ r : Fin (q + 1), c_diff r * u ^ r.val =
      P u - ∑ a : Fin (q + 1), P (x a) * ∏ b ∈ Finset.univ.erase a, ((u - x b) / (x a - x b)) := fun u => by
    simp_rw [c_diff, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, ← hd_lag a u]
  have hroot : ∀ a : Fin (q + 1), ∑ r : Fin (q + 1), c_diff r * (x a) ^ r.val = 0 := fun a => by
    rw [hdiff_eq (x a)]
    have hsum_a : ∑ a' : Fin (q + 1), P (x a') * ∏ b ∈ Finset.univ.erase a', ((x a - x b) / (x a' - x b)) = P (x a) := by
      rw [Finset.sum_eq_single a]
      · have hprod1 : ∏ b ∈ Finset.univ.erase a, ((x a - x b) / (x a - x b)) = 1 :=
          Finset.prod_eq_one fun b hb => div_self (sub_ne_zero.mpr (hinj a b (Finset.ne_of_mem_erase hb).symm))
        rw [hprod1, mul_one]
      · intro a' _ hne
        have hmem : a ∈ Finset.univ.erase a' := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a⟩
        rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsum_a, sub_self]
  have h0 := poly_eval_zero_of_roots q c_diff x hinj hroot t
  rw [hdiff_eq t, sub_eq_zero] at h0; exact h0

/-- Uniform sup-norm bound on `ball (0 : ℂ) r_end` from the total unipotent shear decomposition
(`exists_end_transfer_shear`) and uniform bounds at `q + 1` separated real nodes (`R07` L152–155). -/
theorem holo_end_transfer_unif_bound {r_end B_fr B_rem B_tr δ_sep : ℝ} {q : ℕ}
    (hr_le1 : r_end ≤ 1) (hBfr : 0 ≤ B_fr) (hBrem : 0 ≤ B_rem) (hBtr : 0 ≤ B_tr) (hδ : 0 < δ_sep)
    {A_end F_0 F_0_inv F_j F_j_inv : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {c_tot : Fin (q + 1) → ℂ} {R_tot : ℂ → ℂ}
    (hshear : ∀ t ∈ ball (0 : ℂ) r_end,
      F_0_inv t * F_0 t = 1 ∧ F_0 t * F_0_inv t = 1 ∧
      F_j_inv t * F_j t = 1 ∧ F_j t * F_j_inv t = 1 ∧
      (∀ p q' : Fin 2, ‖F_0 t p q'‖ ≤ B_fr ∧ ‖F_0_inv t p q'‖ ≤ B_fr ∧
        ‖F_j t p q'‖ ≤ B_fr ∧ ‖F_j_inv t p q'‖ ≤ B_fr) ∧
      ‖R_tot t‖ ≤ B_rem ∧
      F_j_inv t * A_end t * F_0 t = lowerUnipMat ((∑ r : Fin (q + 1), c_tot r * t ^ r.val) + R_tot t))
    {x : Fin (q + 1) → ℝ} (hx_ball : ∀ a : Fin (q + 1), |x a| < r_end)
    (hx_sep : ∀ a b : Fin (q + 1), a ≠ b → δ_sep ≤ |x a - x b|)
    (hA_nodes : ∀ (a : Fin (q + 1)) (i j : Fin 2), ‖A_end (x a : ℂ) i j‖ ≤ B_tr) :
    ∀ t ∈ ball (0 : ℂ) r_end, ∀ i j : Fin 2,
      ‖A_end t i j‖ ≤ 4 * B_fr ^ 2 * (1 + ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q + B_rem) := by
  let P (u : ℂ) : ℂ := ∑ r : Fin (q + 1), c_tot r * u ^ r.val
  have hP_node : ∀ a : Fin (q + 1), ‖P (x a : ℂ)‖ ≤ 4 * B_fr ^ 2 * B_tr + B_rem := fun a => by
    have hxa : (x a : ℂ) ∈ ball (0 : ℂ) r_end := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx_ball a
    obtain ⟨_, _, _, _, hF, hR, hU⟩ := hshear (x a : ℂ) hxa
    have h10 : P (x a : ℂ) + R_tot (x a : ℂ) = (F_j_inv (x a : ℂ) * A_end (x a : ℂ) * F_0 (x a : ℂ)) 1 0 := by
      rw [hU]; simp [lowerUnipMat, P]
    have hmul3 : ‖(F_j_inv (x a : ℂ) * A_end (x a : ℂ) * F_0 (x a : ℂ)) 1 0‖ ≤ 4 * B_fr ^ 2 * B_tr := by
      have h := entry_mul3_le (F_j_inv (x a : ℂ)) (A_end (x a : ℂ)) (F_0 (x a : ℂ)) hBfr hBtr
        (fun p q' => (hF p q').2.2.2) (hA_nodes a) (fun p q' => (hF p q').1) 1 0
      linarith [show 4 * B_fr * B_tr * B_fr = 4 * B_fr ^ 2 * B_tr by ring]
    have hsub := norm_sub_le (P (x a : ℂ) + R_tot (x a : ℂ)) (R_tot (x a : ℂ))
    rw [add_sub_cancel_right, h10] at hsub; linarith
  have hinj : ∀ a b : Fin (q + 1), a ≠ b → ((x a : ℂ) ≠ (x b : ℂ)) := fun a b hab hEq => by
    have h0 : x a - x b = 0 := sub_eq_zero.mpr (Complex.ofReal_injective hEq)
    have := hx_sep a b hab; rw [h0, abs_zero] at this; linarith
  intro t ht i j
  have ht_norm : ‖t‖ ≤ 1 := by rw [mem_ball, dist_zero_right] at ht; linarith
  have hP_t : ‖P t‖ ≤ ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q := by
    rw [show P t = _ from lagrange_interp_complex c_tot (fun a => (x a : ℂ)) hinj t]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : Fin (q + 1), ‖P (x a : ℂ) * ∏ b ∈ Finset.univ.erase a, ((t - (x b : ℂ)) / ((x a : ℂ) - (x b : ℂ)))‖
        ≤ ∑ _a : Fin (q + 1), (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q := Finset.sum_le_sum fun a _ => by
          rw [norm_mul, norm_prod]
          refine mul_le_mul (hP_node a) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          have hcard : (Finset.univ.erase a).card = q := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
          have hprod_le : ∀ (S : Finset (Fin (q + 1))) (u : Fin (q + 1) → ℝ) (c : ℝ), 0 ≤ c →
              (∀ b ∈ S, 0 ≤ u b ∧ u b ≤ c) → ∏ b ∈ S, u b ≤ c ^ S.card := fun S u c hc hu => by
            induction S using Finset.induction with
            | empty => simp
            | @insert b₀ S hb₀ ih =>
              rw [Finset.prod_insert hb₀, Finset.card_insert_of_notMem hb₀, pow_succ']
              exact mul_le_mul (hu b₀ (Finset.mem_insert_self _ _)).2
                (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))
                (Finset.prod_nonneg fun b hb => (hu b (Finset.mem_insert_of_mem hb)).1) hc
          have h1 := hprod_le (Finset.univ.erase a) (fun b => ‖(t - (x b : ℂ)) / ((x a : ℂ) - (x b : ℂ))‖)
            (2 / δ_sep) (by positivity) fun b hb => ⟨norm_nonneg _, by
              rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              have hnum : ‖t - (x b : ℂ)‖ ≤ 2 := by
                have h1 := norm_sub_le t (x b : ℂ)
                rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith [hx_ball b]
              exact div_le_div₀ (by positivity) hnum hδ (hx_sep a b (Finset.ne_of_mem_erase hb).symm)⟩
          rwa [hcard] at h1
      _ = ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨_, hF0_r, _, hFj_r, hF, hR, hU⟩ := hshear t ht
  have hA_eq : A_end t = F_j t * lowerUnipMat (P t + R_tot t) * F_0_inv t := by
    calc A_end t = (F_j t * F_j_inv t) * A_end t * (F_0 t * F_0_inv t) := by rw [hFj_r, hF0_r, Matrix.one_mul, Matrix.mul_one]
      _ = F_j t * (F_j_inv t * A_end t * F_0 t) * F_0_inv t := by simp only [Matrix.mul_assoc]
      _ = F_j t * lowerUnipMat (P t + R_tot t) * F_0_inv t := by rw [hU]
  have hL_ent : ∀ p q' : Fin 2, ‖lowerUnipMat (P t + R_tot t) p q'‖ ≤
      1 + ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q + B_rem := fun p q' => by
    have hPR : ‖P t + R_tot t‖ ≤ ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q + B_rem :=
      (norm_add_le _ _).trans (add_le_add hP_t hR)
    have h0 : (0 : ℝ) ≤ ((q : ℝ) + 1) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q := by positivity
    push_cast at hPR
    fin_cases p <;> fin_cases q' <;> simp [lowerUnipMat] <;> linarith
  rw [hA_eq]
  have h := entry_mul3_le (F_j t) (lowerUnipMat (P t + R_tot t)) (F_0_inv t) hBfr (by positivity)
    (fun p q' => (hF p q').2.2.1) hL_ent (fun p q' => (hF p q').2.1) i j
  linarith [show 4 * B_fr * (1 + ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q + B_rem) * B_fr =
    4 * B_fr ^ 2 * (1 + ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q + B_rem) by ring]

/-! ## 3. Forward-Difference Recovery of Taylor Derivatives -/

/-- `m`-th forward difference quotient of `f : ℝ → ℝ` at `0` with step `h`. -/
def fwdDiff (m : ℕ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  h⁻¹ ^ m * ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * f ((r : ℝ) * h)

private lemma unitStepDiff_iter (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    ((fun φ : ℝ → ℝ => fun u => φ (u + 1) - φ u)^[m] g) x =
      ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * g (x + (r : ℝ)) := by
  induction m generalizing g x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    have hsplit : ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) *
        (g (x + (r : ℝ) + 1) - g (x + (r : ℝ))) =
        (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * g (x + ((r + 1 : ℕ) : ℝ))) -
        (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * g (x + (r : ℝ))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    rw [hsplit]
    have h1 : ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * g (x + ((r + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (m + 2), if k = 0 then 0 else (-1 : ℝ) ^ (m + 1 - k) * (Nat.choose m (k - 1) : ℝ) * g (x + (k : ℝ)) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r _ => by rw [Nat.add_sub_add_right]
    have h2 : ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * g (x + (r : ℝ)) =
        ∑ k ∈ Finset.range (m + 2), if k = m + 1 then 0 else (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * g (x + (k : ℝ)) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => by
        have hlt : k < m + 1 := Finset.mem_range.mp hk
        simp only [hlt.ne, ↓reduceIte]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.choose_zero_right, pow_succ]
    · by_cases hkm : k = m + 1
      · subst hkm; simp [Nat.choose_self]
      · simp only [hk0, hkm, ↓reduceIte]
        have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_le_m : k ≤ m := by omega
        have hch : (Nat.choose (m + 1) k : ℝ) = (Nat.choose m (k - 1) : ℝ) + (Nat.choose m k : ℝ) := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
        have hpow : (-1 : ℝ) ^ (m + 1 - k) = -((-1 : ℝ) ^ (m - k)) := by
          rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring
        rw [hch, hpow]; ring

private lemma binom_pow_sum (m : ℕ) : ∀ n : ℕ,
    (n < m → ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ n = 0) ∧
    (n = m → ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ n = (m.factorial : ℝ)) := by
  have hgen : ∀ m : ℕ, ∀ n : ℕ,
      (n < m → ∀ x : ℝ, ((fun φ : ℝ → ℝ => fun u => φ (u + 1) - φ u)^[m] (fun u => u ^ n)) x = 0) ∧
      (n = m → ∀ x : ℝ, ((fun φ : ℝ → ℝ => fun u => φ (u + 1) - φ u)^[m] (fun u => u ^ n)) x = (m.factorial : ℝ)) := by
    intro m; induction m with
    | zero => intro n; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h x => by subst h; simp⟩
    | succ m ih =>
      have hsum_lin : ∀ (k N : ℕ) (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (x : ℝ),
          ((fun φ : ℝ → ℝ => fun u => φ (u + 1) - φ u)^[k] (fun u => ∑ i ∈ Finset.range N, c i * f i u)) x =
            ∑ i ∈ Finset.range N, c i * ((fun φ : ℝ → ℝ => fun u => φ (u + 1) - φ u)^[k] (f i)) x := fun k N c f x => by
        simp_rw [unitStepDiff_iter, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
      intro n
      have hdiff_pow : (fun u : ℝ => (u + 1) ^ n - u ^ n) =
          fun u => ∑ j ∈ Finset.range n, (Nat.choose n j : ℝ) * u ^ j := funext fun u => by
        rw [add_pow, Finset.sum_range_succ]; simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun j _ => by ring
      constructor
      · intro hlt x
        rw [Function.iterate_succ_apply, hdiff_pow, hsum_lin m n (fun j => (Nat.choose n j : ℝ)) (fun j u => u ^ j) x]
        exact Finset.sum_eq_zero fun j hj => by
          rw [(ih j).1 (by have := Finset.mem_range.mp hj; omega) x, mul_zero]
      · intro heq x; subst heq
        rw [Function.iterate_succ_apply, hdiff_pow, hsum_lin m (m + 1) (fun j => (Nat.choose (m + 1) j : ℝ)) (fun j u => u ^ j) x,
          Finset.sum_range_succ]
        have hlt0 : ∑ j ∈ Finset.range m, (Nat.choose (m + 1) j : ℝ) *
            ((fun φ : ℝ → ℝ => fun u => φ (u + 1) - φ u)^[m] (fun u => u ^ j)) x = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [(ih j).1 (Finset.mem_range.mp hj) x, mul_zero]
        rw [hlt0, zero_add, (ih m).2 rfl x, Nat.choose_succ_self_right, Nat.factorial_succ]; push_cast; ring
  intro n
  have h0 := unitStepDiff_iter m (fun u => u ^ n) 0
  simp only [zero_add] at h0
  exact ⟨fun h => by rw [← h0]; exact (hgen m n).1 h 0, fun h => by rw [← h0]; exact (hgen m n).2 h 0⟩

/-- For holomorphic `f` on `ball 0 R` bounded by `M`, `fwdDiff m (fun t => (f t).re) ((N + 1)⁻¹)`
converges to `(iteratedDeriv m f 0).re` as `N → ∞`. -/
lemma tendsto_fwdDiff_holo_re {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) (m : ℕ) :
    Tendsto (fun N : ℕ => fwdDiff m (fun t => (f (t : ℂ)).re) (((N + 1 : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 ((iteratedDeriv m f 0).re)) := by
  let r₀ : ℝ := R / 2; have hr₀ : 0 < r₀ := by positivity
  let a : ℕ → ℝ := fun n => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re
  have ha_le : ∀ n : ℕ, |a n| ≤ M / r₀ ^ n := fun n => by
    have hsub : closedBall (0 : ℂ) r₀ ⊆ ball 0 R := closedBall_subset_ball (by dsimp only [r₀]; linarith)
    have hc := SmallParameterStandardMap.KAM.norm_iteratedDeriv_le_of_closedBall hdiff hr₀ hsub (fun z hz => hb z (hsub hz)) n
    have hnorm : ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖ ≤ M / r₀ ^ n := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
          ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * M / r₀ ^ n) := by gcongr
        _ = M / r₀ ^ n := by field_simp [hfac.ne']
    exact (Complex.abs_re_le_norm _).trans hnorm
  have hps : ∀ t : ℝ, |t| < r₀ → (f (t : ℂ)).re = ∑' n : ℕ, a n * t ^ n := fun t ht => by
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀] at ht; linarith
    have hs : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * (t : ℂ) ^ n) (f (t : ℂ)) := by
      have H := Complex.hasSum_taylorSeries_on_ball hdiff ht_ball
      convert H using 1; ext n; simp only [sub_zero, smul_eq_mul]; ring
    have hre := Complex.reCLM.hasSum hs
    have hre_t : ∀ n : ℕ, Complex.reCLM (((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * (t : ℂ) ^ n) = a n * t ^ n := fun n => by
      simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, a]
    simpa only [hre_t, Complex.reCLM_apply] using hre.tsum_eq.symm
  let B_m : ℝ := 2 ^ m * ((m + 1 : ℕ) : ℝ) ^ (m + 1) * (M / r₀ ^ (m + 1)) * 2
  have htail_ev : ∀ᶠ N : ℕ in atTop,
      let h : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹
      |fwdDiff m (fun t => (f (t : ℂ)).re) h - (iteratedDeriv m f 0).re| ≤ B_m * h := by
    have hN_lim : Tendsto (fun N : ℕ => ((m + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul ((m + 1 : ℕ) : ℝ)
    filter_upwards [hN_lim.eventually (Iio_mem_nhds (by positivity : 0 < r₀ / 2))] with N hN
    intro h
    have hh_pos : 0 < h := by positivity
    have hmh_lt : ((m + 1 : ℕ) : ℝ) * h < r₀ / 2 := hN
    have hr_lt : ∀ r ∈ Finset.range (m + 1), |(r : ℝ) * h| < r₀ := fun r hr => by
      rw [abs_of_nonneg (by positivity)]
      have hrl : (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      nlinarith
    have hsum_r : ∀ r ∈ Finset.range (m + 1), Summable (fun n : ℕ => a n * ((r : ℝ) * h) ^ n) := fun r hr => by
      have hr' : (r : ℝ) * h < r₀ := by have := hr_lt r hr; rwa [abs_of_nonneg (by positivity)] at this
      have hq1 : ((r : ℝ) * h) / r₀ < 1 := (div_lt_one hr₀).mpr hr'
      refine Summable.of_norm_bounded (g := fun n : ℕ => M * (((r : ℝ) * h) / r₀) ^ n)
        ((summable_geometric_of_lt_one (by positivity) hq1).mul_left M) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) * h), div_pow]
      calc |a n| * ((r : ℝ) * h) ^ n ≤ (M / r₀ ^ n) * ((r : ℝ) * h) ^ n := by gcongr; exact ha_le n
        _ = M * (((r : ℝ) * h) ^ n / r₀ ^ n) := by ring
    have hfd_eq : fwdDiff m (fun t => (f (t : ℂ)).re) h =
        ∑' n : ℕ, a n * (h⁻¹ ^ m * h ^ n) *
          (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ n) := by
      dsimp only [fwdDiff]
      have h1 : ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (f (((r : ℝ) * h : ℝ) : ℂ)).re =
          ∑ r ∈ Finset.range (m + 1), ∑' n : ℕ, ((-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ)) * (a n * ((r : ℝ) * h) ^ n) :=
        Finset.sum_congr rfl fun r hr => by rw [hps _ (hr_lt r hr), ← tsum_mul_left]
      rw [h1, ← Summable.tsum_finsetSum (fun r hr => (hsum_r r hr).mul_left _), ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [mul_pow]; ring
    rw [hfd_eq]
    have hsm_all : Summable (fun n : ℕ => a n * (h⁻¹ ^ m * h ^ n) *
        (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ n)) := by
      have hsum_t : Summable (fun n : ℕ => ∑ r ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ)) * (a n * ((r : ℝ) * h) ^ n)) :=
        summable_sum (fun r hr => (hsum_r r hr).mul_left _)
      refine (hsum_t.mul_left (h⁻¹ ^ m)).congr fun n => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [mul_pow]; ring
    rw [← hsm_all.sum_add_tsum_nat_add (m + 1)]
    have hhead : ∑ n ∈ Finset.range (m + 1), a n * (h⁻¹ ^ m * h ^ n) *
        (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ n) =
        (iteratedDeriv m f 0).re := by
      rw [Finset.sum_range_succ]
      have hlt0 : ∑ n ∈ Finset.range m, a n * (h⁻¹ ^ m * h ^ n) *
          (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ n) = 0 :=
        Finset.sum_eq_zero fun n hn => by rw [(binom_pow_sum m n).1 (Finset.mem_range.mp hn), mul_zero]
      rw [hlt0, zero_add, (binom_pow_sum m m).2 rfl, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hh_pos.ne'), mul_one]
      have ha_m : a m = (m.factorial : ℝ)⁻¹ * (iteratedDeriv m f 0).re := by
        dsimp only [a]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      rw [ha_m]
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      field_simp [hfac.ne']
    rw [hhead, add_sub_cancel_left]
    have hgeom : Summable (fun k : ℕ => (2 ^ m * ((m + 1 : ℕ) : ℝ) ^ (m + 1) * (M / r₀ ^ (m + 1)) * h) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hbd_k : ∀ k : ℕ, ‖a (k + (m + 1)) * (h⁻¹ ^ m * h ^ (k + (m + 1))) *
        (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ (k + (m + 1)))‖ ≤
        (2 ^ m * ((m + 1 : ℕ) : ℝ) ^ (m + 1) * (M / r₀ ^ (m + 1)) * h) * (1 / 2 : ℝ) ^ k := fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hpow_h : |h⁻¹ ^ m * h ^ (k + (m + 1))| = h ^ (k + 1) := by
        rw [abs_of_pos (by positivity), inv_pow, show k + (m + 1) = m + (k + 1) by omega, pow_add,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hh_pos.ne'), one_mul]
      have hsum_le : |∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ (k + (m + 1))| ≤
          2 ^ m * ((m + 1 : ℕ) : ℝ) ^ (k + (m + 1)) := by
        calc _ ≤ ∑ r ∈ Finset.range (m + 1), |(-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) * (r : ℝ) ^ (k + (m + 1))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (k + (m + 1)) :=
              Finset.sum_le_sum fun r hr => by
                rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
                gcongr; exact Nat.cast_le.mpr (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
          _ = (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (k + (m + 1)) := (Finset.sum_mul _ _ _).symm
          _ = 2 ^ m * ((m + 1 : ℕ) : ℝ) ^ (k + (m + 1)) := by
              rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
      have hq_le : (((m + 1 : ℕ) : ℝ) * h / r₀) ^ k ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hr₀]; linarith) k
      rw [hpow_h]
      calc |a (k + (m + 1))| * h ^ (k + 1) * |∑ r ∈ Finset.range (m + 1), _|
          ≤ (M / r₀ ^ (k + (m + 1))) * h ^ (k + 1) * (2 ^ m * ((m + 1 : ℕ) : ℝ) ^ (k + (m + 1))) := by
            gcongr; exact ha_le _
        _ = (2 ^ m * ((m + 1 : ℕ) : ℝ) ^ (m + 1) * (M / r₀ ^ (m + 1)) * h) * ((((m + 1 : ℕ) : ℝ) * h / r₀) ^ k) := by
            rw [show ((((m + 1 : ℕ) : ℝ) * h / r₀) ^ k) = ((m + 1 : ℕ) : ℝ) ^ k * h ^ k / r₀ ^ k by rw [div_pow, mul_pow],
              pow_add, pow_add, pow_succ]; ring
        _ ≤ _ := by gcongr
    have hnt := norm_tsum_le_tsum_norm (hsm_all.comp_injective (add_left_injective (m + 1))).norm
    rw [Real.norm_eq_abs] at hnt
    refine hnt.trans (((hsm_all.comp_injective (add_left_injective (m + 1))).norm.tsum_le_tsum hbd_k hgeom).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; dsimp only [B_m]; ring
  have hzero : Tendsto (fun N : ℕ => B_m * (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul B_m
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (htail_ev.mono fun N hN => by simpa [Real.norm_eq_abs] using hN) hzero)

end

end SmallParameterStandardMap.TwoPeak.R18
