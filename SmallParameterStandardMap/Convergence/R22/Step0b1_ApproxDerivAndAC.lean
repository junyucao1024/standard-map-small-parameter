module

public import SmallParameterStandardMap.Convergence.R22.Step0a_FramesAndSecant

@[expose] public section

/-!
# R22 Step 0b1: Canonical Approximate Differentiability & `IsCrossingVolumeAC` Regularity Transfer

Proves the two core regularity-transfer theorems for `R22` (`30f2d9e1504c6aea`):
1. `ae_hasApproxDerivAt_borelProfile_of_regular`: combines `RegularProfilesProp` Part 3
   (Lipschitz `(e, c)` and signed secant convergence on `{m_cut ≤ M}`), the 1D Lebesgue density
   theorem (`ae_rel_compl_tendsto_zero`), and the exact determinant identity for `det2 E(t) E(s)`
   to prove `HasApproxDerivAt (borelProfile ...) (borelDirDeriv ... t) t` at a.e. `t ∈ ℝ`.
2. `ae_regular_along_curve_of_ac`: transfers `RegularProfilesProp` Part 1 (full-set transfer)
   to varying labels under `IsCrossingVolumeAC`.
-/

namespace SmallParameterStandardMap.R22.Step0

open MeasureTheory ProbabilityTheory Filter Set Finset Metric Topology
open scoped BigOperators Topology Matrix ENNReal NNReal Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6

/-! ## 1. A.e. Approximate Differentiability of `borelProfile` (`F^{dir} = F†` a.e.) -/

private lemma hasApproxDerivAt_of_density_tendsto {f : ℝ → ℝ} {S : Set ℝ} {t d : ℝ}
    (hdens : Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S)).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0))
    (hlim : ∀ (seq : ℕ → ℝ), (∀ n, seq n ∈ S ∧ seq n ≠ t) → Tendsto seq atTop (𝓝 t) →
      Tendsto (fun n => (f (seq n) - f t) / (seq n - t)) atTop (𝓝 d)) :
    HasApproxDerivAt f d t := by
  intro ε hε
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, |s - t| ≤ δ → |f s - f t - d * (s - t)| ≤ ε * |s - t| := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ s ∈ S, |s - t| ≤ (((n + 1 : ℕ) : ℝ))⁻¹ ∧
        ε * |s - t| < |f s - f t - d * (s - t)| := fun n => hno _ (by positivity)
    choose seq hseqS hseq_le hseq_bad using hex
    have hseq_ne : ∀ n, seq n ≠ t := fun n heq => by
      have hb := hseq_bad n; rw [heq] at hb; simp at hb
    have hseq_tend : Tendsto seq atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hN' : 1 / ((N + 1 : ℕ) : ℝ) < η := by push_cast; exact hN
      calc |seq n - t| ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := hseq_le n
        _ = 1 / ((n + 1 : ℕ) : ℝ) := (one_div _).symm
        _ ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        _ < η := hN'
    have hquot := hlim seq (fun n => ⟨hseqS n, hseq_ne n⟩) hseq_tend
    rw [Metric.tendsto_atTop] at hquot
    obtain ⟨N, hN⟩ := hquot ε hε
    have hlt := hN N le_rfl
    rw [Real.dist_eq] at hlt
    have hne0 : seq N - t ≠ 0 := sub_ne_zero.mpr (hseq_ne N)
    have hrew : |(f (seq N) - f t) / (seq N - t) - d| =
        |f (seq N) - f t - d * (seq N - t)| / |seq N - t| := by
      rw [← abs_div]; congr 1; field_simp [hne0]
    rw [hrew, div_lt_iff₀ (abs_pos.mpr hne0)] at hlt
    linarith [hseq_bad N]
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex
  have hnonneg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ (volume { s ∈ Icc (t - r) (t + r) | ε * |s - t| < |f s - f t - d * (s - t)| }).toReal /
        (2 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  refine squeeze_zero' hnonneg ?_ hdens
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr_pos, hr_lt⟩
  have hsub : { s ∈ Icc (t - r) (t + r) | ε * |s - t| < |f s - f t - d * (s - t)| } ⊆
      Icc (t - r) (t + r) \ S := by
    intro s ⟨hsI, hsBad⟩
    refine ⟨hsI, fun hsS => ?_⟩
    have hdist : |s - t| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [hsI.1, hsI.2]
    linarith [hδ s hsS hdist]
  have hfin : volume (Icc (t - r) (t + r) \ S) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sdiff_subset)
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin (measure_mono hsub)) (by linarith)

private lemma hasDerivAt_hasApproxDerivAt {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasApproxDerivAt g g' x :=
  hasApproxDerivAt_of_density_tendsto (S := Set.univ)
    (by simp)
    (fun seq hne htend => by
      have hsub : Tendsto (fun n => seq n - x) atTop (𝓝 0) := by
        simpa only [sub_self] using htend.sub (tendsto_const_nhds (x := x))
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hg).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub
          (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (sub_ne_zero.mpr (hne n).2)))
      refine hsl.congr fun n => ?_
      simp [smul_eq_mul, div_eq_inv_mul])

private lemma hasApproxDerivAt_add' {f g : ℝ → ℝ} {df dg x : ℝ}
    (hf : HasApproxDerivAt f df x) (hg : HasApproxDerivAt g dg x) :
    HasApproxDerivAt (fun t => f t + g t) (df + dg) x := by
  intro ε hε
  have hf2 := hf (ε / 2) (by linarith)
  have hg2 := hg (ε / 2) (by linarith)
  have hnonneg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ (volume { t ∈ Icc (x - r) (x + r) |
        ε * |t - x| < |(f t + g t) - (f x + g x) - (df + dg) * (t - x)| }).toReal / (2 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  refine squeeze_zero' hnonneg ?_ (by simpa only [add_zero] using hf2.add hg2)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let Sf := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |f t - f x - df * (t - x)| }
  let Sg := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |g t - g x - dg * (t - x)| }
  let Sfg := { t ∈ Icc (x - r) (x + r) |
      ε * |t - x| < |(f t + g t) - (f x + g x) - (df + dg) * (t - x)| }
  have hsub : Sfg ⊆ Sf ∪ Sg := by
    intro t ⟨htI, htBad⟩; by_contra hnot
    have h1 : |f t - f x - df * (t - x)| ≤ (ε / 2) * |t - x| :=
      le_of_not_gt fun h => hnot (Or.inl ⟨htI, h⟩)
    have h2 : |g t - g x - dg * (t - x)| ≤ (ε / 2) * |t - x| :=
      le_of_not_gt fun h => hnot (Or.inr ⟨htI, h⟩)
    have hrew : (f t + g t) - (f x + g x) - (df + dg) * (t - x) =
        (f t - f x - df * (t - x)) + (g t - g x - dg * (t - x)) := by ring
    have htri : |(f t + g t) - (f x + g x) - (df + dg) * (t - x)| ≤ ε * |t - x| := by
      rw [hrew]; linarith [abs_add_le (f t - f x - df * (t - x)) (g t - g x - dg * (t - x))]
    linarith
  have hf_fin : volume Sf ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Set.sep_subset (Icc (x - r) (x + r)) _))
  have hg_fin : volume Sg ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Set.sep_subset (Icc (x - r) (x + r)) _))
  have hu_fin : volume (Sf ∪ Sg) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf_fin, hg_fin⟩) (measure_union_le Sf Sg)
  have hvol : (volume Sfg).toReal ≤ (volume Sf).toReal + (volume Sg).toReal :=
    (ENNReal.toReal_mono hu_fin (measure_mono hsub)).trans
      ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_fin, hg_fin⟩) (measure_union_le Sf Sg)).trans
        (ENNReal.toReal_add hf_fin hg_fin).le)
  calc (volume Sfg).toReal / (2 * r)
      ≤ ((volume Sf).toReal + (volume Sg).toReal) / (2 * r) :=
        div_le_div_of_nonneg_right hvol (by linarith)
    _ = (volume Sf).toReal / (2 * r) + (volume Sg).toReal / (2 * r) := add_div _ _ _

/-- **A.e. approximate differentiability of `borelProfile` with derivative `borelDirDeriv`:**
Using `RegularProfilesProp` Part 3 (`m_cut`, Lipschitz `(e, c)`, signed secant convergence) and
Lebesgue density, `borelProfile` has approximate derivative `borelDirDeriv` at a.e. `t ∈ ℝ`. -/
theorem ae_hasApproxDerivAt_borelProfile_of_regular {d : SineSchedule}
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det_ne : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    (hR23 : RegularProfilesProp)
    {A : ℝ} (hA : 0 < A) {i₀ : Fin d.period} {z₀ E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ)
    (hbr : (B_fam A).det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z₀ E Y (B_fam A).det)
    (hae_reg : ∀ᵐ t ∂(volume : Measure ℝ),
      ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
        (B_fam A).det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
        IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      HasApproxDerivAt (borelProfile (B_fam A) A d i₀ z₀ Y)
        (borelDirDeriv (B_fam A) A d i₀ z₀ Y t) t := by
  let B := B_fam A
  have hBne : B.det ≠ 0 := hB_det_ne A hA
  have hcover : (Set.univ : Set ℝ) = ⋃ R : ℕ, Ioo (-((R + 1 : ℕ) : ℝ)) ((R + 1 : ℕ) : ℝ) := by
    ext t; simp only [mem_univ, mem_iUnion, Set.mem_Ioo, true_iff]
    obtain ⟨R, hR⟩ := exists_nat_gt |t|
    refine ⟨R, ?_, ?_⟩ <;> push_cast <;> linarith [(abs_lt.mp hR).1, (abs_lt.mp hR).2]
  suffices hR : ∀ R : ℕ,
      ∀ᵐ t ∂(volume.restrict (Ioo (-((R + 1 : ℕ) : ℝ)) ((R + 1 : ℕ) : ℝ))),
        HasApproxDerivAt (borelProfile B A d i₀ z₀ Y) (borelDirDeriv B A d i₀ z₀ Y t) t by
    rw [ae_iff]
    have hsub : { t : ℝ | ¬ HasApproxDerivAt (borelProfile B A d i₀ z₀ Y) (borelDirDeriv B A d i₀ z₀ Y t) t } ⊆
        ⋃ R : ℕ, Ioo (-((R + 1 : ℕ) : ℝ)) ((R + 1 : ℕ) : ℝ) ∩
          { t : ℝ | ¬ HasApproxDerivAt (borelProfile B A d i₀ z₀ Y) (borelDirDeriv B A d i₀ z₀ Y t) t } := by
      intro t ht
      have hmem : t ∈ ⋃ R : ℕ, Ioo (-((R + 1 : ℕ) : ℝ)) ((R + 1 : ℕ) : ℝ) := by rw [← hcover]; trivial
      rcases mem_iUnion.mp hmem with ⟨R, hRmem⟩
      exact mem_iUnion.mpr ⟨R, hRmem, ht⟩
    refine measure_mono_null hsub (measure_iUnion_null fun R => ?_)
    have h0 := hR R
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h0
    exact measure_mono_null (fun t ⟨h1, h2⟩ => fun h => h2 (h h1)) h0
  intro R
  let R' : ℝ := ((R + 1 : ℕ) : ℝ)
  have hR'_pos : 0 < R' := by positivity
  obtain ⟨chartIdx, _, m_cut, L_past, _, hmcut_m, _, hPart3⟩ :=
    hR23.2 d R' B_fam hR'_pos hB_ana hB_det_ne
  let k := chartIdx (A, i₀, z₀, E, Y)
  obtain ⟨N₀, hN₀_sub, hN₀_m, hN₀_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hae_reg)
  let S_M (M : ℕ) : Set ℝ :=
    (Ioo (-R') R' \ N₀) ∩ { t : ℝ | m_cut ((A, i₀, z₀, E, Y), t) ≤ M }
  have hS_M_meas : ∀ M : ℕ, MeasurableSet (S_M M) := fun M =>
    (measurableSet_Ioo.diff hN₀_m).inter
      ((hmcut_m.comp (measurable_const.prodMk measurable_id)) (measurableSet_Iic (a := M)))
  have hSM_cover : Ioo (-R') R' \ N₀ ⊆ ⋃ M : ℕ, S_M M := fun t ht =>
    mem_iUnion.mpr ⟨m_cut ((A, i₀, z₀, E, Y), t), ht, show m_cut ((A, i₀, z₀, E, Y), t) ≤ _ from le_rfl⟩
  have hG_ana : AnalyticOnNhd ℝ (curveShearSeries B C) Set.univ := by
    obtain ⟨⟨C₀, _, hC₀_ana⟩, hC_uniq, _, _⟩ :=
      (hR23.1 d A B hA hBne).1 (i₀, radianLiftProj z₀) z₀ E Y χ rfl hreg hbr
    have hC_eq : ∀ i, C.Γ i = C₀.Γ i := fun i => funext (hC_uniq C C₀ i)
    have hstep_eq : ∀ i, curveShearStep B C i = curveShearStep B C₀ i := fun i =>
      funext fun s => by simp only [curveShearStep, curveCompSeq, hC_eq]
    have heq : curveShearSeries B C = curveShearSeries B C₀ :=
      funext fun s => by simp only [curveShearSeries, hstep_eq]
    rwa [heq]
  have hsh := borelShearSeries_eq_of_regular hR23 hA hBne hbr hreg C
  have hΓ := (borelGamma_eq_of_regular hR23 hA hBne hbr hreg).2 C
  have hper_M : ∀ M : ℕ, ∀ᵐ t ∂(volume.restrict (S_M M)),
      HasApproxDerivAt (borelProfile B A d i₀ z₀ Y) (borelDirDeriv B A d i₀ z₀ Y t) t := by
    intro M
    filter_upwards [ae_restrict_mem (hS_M_meas M), ae_rel_compl_tendsto_zero (hS_M_meas M)] with t htSM hdens
    have ht_reg : ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
        IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t := by
      by_contra hno; exact htSM.1.2 (hN₀_sub hno)
    obtain ⟨E_t, χ_t, hbr_t, hreg_t⟩ := ht_reg
    have ht_Icc : t ∈ Icc (-R') R' := ⟨htSM.1.1.1.le, htSM.1.1.2.le⟩
    have h3t := hPart3 k M A i₀ z₀ E Y χ C t E_t χ_t hA ht_Icc hreg hbr rfl hreg_t hbr_t
    have hsum_t : Summable (scheduleSecantTerm A d i₀.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0) :=
      h3t.1 (deriv (C.Γ 0) t) 0
    have heval_t := borelProfile_and_dirDeriv_eq_of_regular hR23 hA hBne hbr hreg C hbr_t hreg_t hsum_t
    let c_fn : ℝ → ℝ := borelCurveCoeffC B A d i₀ z₀ Y
    let d_c : ℝ := B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 -
      B.det * det2 E_t (deriv (curveCompSeq B C 0) t +
        (B.det * det2 (curveCompSeq B C 0 t) E_t) • deriv (deriv (C.Γ 0)) t)
    have hc_approx : HasApproxDerivAt c_fn d_c t := by
      refine hasApproxDerivAt_of_density_tendsto hdens fun seq hseq hseq_tend => ?_
      have hreg_seq : ∀ n, ∃ (E_n : ℝ × ℝ) (χ_n : ℝ),
          B.det * det2 E_n (deriv (C.Γ 0) (seq n)) = 1 ∧
          IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 (seq n))) E_n (deriv (C.Γ 0) (seq n)) χ_n :=
        fun n => by by_contra hno; exact (hseq n).1.1.2 (hN₀_sub hno)
      choose E_seq χ_seq hbr_seq hreg_seq using hreg_seq
      let ρ_seq : ℕ → ℝ := fun n => seq n - t
      have hρ_ne : ∀ n, ρ_seq n ≠ 0 := fun n => sub_ne_zero.mpr (hseq n).2
      have hρ_tend : Tendsto ρ_seq atTop (𝓝 0) := by
        simpa only [sub_self] using hseq_tend.sub (tendsto_const_nhds (x := t))
      have hsec_lim : Tendsto (fun n => det2 E_t (E_seq n) / ρ_seq n) atTop
          (𝓝 (scheduleSignedSecant A d i₀.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0)) := by
        refine h3t.2.2.2 htSM.2 (fun _ => A) (fun _ => z₀) (fun _ => E) (fun _ => Y) (fun _ => χ)
          (fun _ => C) seq ρ_seq E_seq χ_seq (deriv (C.Γ 0) t) 0 1 (fun n => ?_) hρ_tend ?_ ?_
        · refine ⟨hA, ⟨(hseq n).1.1.1.1.le, (hseq n).1.1.1.2.le⟩, hρ_ne n, hreg, hbr, rfl,
            (hseq n).1.2, hreg_seq n, hbr_seq n, ?_⟩
          simp [norm2, normSq2, ρ_seq]
        · have hdg := (C.analytic 0 t trivial).differentiableAt.hasDerivAt
          have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hdg).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tend
              (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hρ_ne n)))
          refine hsl.congr fun n => ?_; simp only [Function.comp_def, ρ_seq, add_sub_cancel]
        · simp
      have hy_diff : HasDerivAt (deriv (C.Γ 0)) (deriv (deriv (C.Γ 0)) t) t :=
        (C.analytic 0 t trivial).deriv.differentiableAt.hasDerivAt
      have hy_slope : Tendsto (fun n => (ρ_seq n)⁻¹ • (deriv (C.Γ 0) (seq n) - deriv (C.Γ 0) t))
          atTop (𝓝 (deriv (deriv (C.Γ 0)) t)) := by
        have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hy_diff).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tend
            (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hρ_ne n)))
        refine hsl.congr fun n => ?_; simp only [Function.comp_def, ρ_seq, add_sub_cancel]
      have hD_diff : HasDerivAt (curveCompSeq B C 0) (deriv (curveCompSeq B C 0) t) t := by
        have hy_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
        have hBy_ne : matApp B (deriv (C.Γ 0) t) ≠ 0 := fun h0 => by
          apply hy_ne
          have h1 := matApp_inv_cancel_left (isUnit_iff_ne_zero.mpr hBne) (deriv (C.Γ 0) t)
          rw [h0] at h1
          exact Prod.ext (by simpa [matApp] using congrArg Prod.fst h1.symm)
            (by simpa [matApp] using congrArg Prod.snd h1.symm)
        have hnsq_ne : normSq2 (matApp B (deriv (C.Γ 0) t)) ≠ 0 := (normSq2_pos_of_ne_zero hBy_ne).ne'
        have h1 : DifferentiableAt ℝ (fun s => (matApp B (deriv (C.Γ 0) s)).1) t :=
          ((differentiableAt_const _).mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp t
            hy_diff.differentiableAt)).add
          ((differentiableAt_const _).mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp t
            hy_diff.differentiableAt))
        have h2 : DifferentiableAt ℝ (fun s => (matApp B (deriv (C.Γ 0) s)).2) t :=
          ((differentiableAt_const _).mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp t
            hy_diff.differentiableAt)).add
          ((differentiableAt_const _).mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp t
            hy_diff.differentiableAt))
        have hnsq : DifferentiableAt ℝ (fun s => normSq2 (matApp B (deriv (C.Γ 0) s))) t :=
          (h1.pow 2).add (h2.pow 2)
        have he1 : DifferentiableAt ℝ (fun s => (eucComp (matApp B (deriv (C.Γ 0) s))).1) t :=
          h2.div hnsq hnsq_ne
        have he2 : DifferentiableAt ℝ (fun s => (eucComp (matApp B (deriv (C.Γ 0) s))).2) t :=
          h1.neg.div hnsq hnsq_ne
        exact ((((differentiableAt_const _).mul he1).add ((differentiableAt_const _).mul he2)).prodMk
          (((differentiableAt_const _).mul he1).add ((differentiableAt_const _).mul he2))).hasDerivAt
      have hD_slope : Tendsto (fun n => (ρ_seq n)⁻¹ • (curveCompSeq B C 0 (seq n) - curveCompSeq B C 0 t))
          atTop (𝓝 (deriv (curveCompSeq B C 0) t)) := by
        have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hD_diff).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tend
            (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hρ_ne n)))
        refine hsl.congr fun n => ?_; simp only [Function.comp_def, ρ_seq, add_sub_cancel]
      have hct_eq : c_fn t = B.det * det2 (curveCompSeq B C 0 t) E_t := by
        dsimp only [c_fn, borelCurveCoeffC]
        rw [hΓ 0 t, hsh.1 0 t, (borelExpandingE_eq_of_regular hBne hreg_t hbr_t).2.1]; rfl
      have hcs_eq : ∀ n, c_fn (seq n) = B.det * det2 (curveCompSeq B C 0 (seq n)) (E_seq n) := fun n => by
        dsimp only [c_fn, borelCurveCoeffC]
        rw [hΓ 0 (seq n), hsh.1 0 (seq n), (borelExpandingE_eq_of_regular hBne (hreg_seq n) (hbr_seq n)).2.1]; rfl
      have hcs_tend : Tendsto (fun n => c_fn (seq n)) atTop (𝓝 (c_fn t)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        have hlip : ∀ n, |c_fn (seq n) - c_fn t| ≤ L_past k M * |ρ_seq n| := fun n => by
          rw [hcs_eq n, hct_eq]
          have h2 := (h3t.2.2.1 htSM.2 A z₀ E Y χ C (seq n) (E_seq n) (χ_seq n) hA
            ⟨(hseq n).1.1.1.1.le, (hseq n).1.1.1.2.le⟩ hreg hbr rfl (hseq n).1.2 (hreg_seq n) (hbr_seq n)).2
          simpa [norm2, normSq2, ρ_seq] using h2
        have hzero : Tendsto (fun n => L_past k M * |ρ_seq n|) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := L_past k M)).mul hρ_tend.abs
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) η hη
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hlt := hN n hn; rw [Real.dist_eq, sub_zero] at hlt
        exact lt_of_le_of_lt (hlip n) (lt_of_le_of_lt (le_abs_self _) hlt)
      have hident : ∀ n, (c_fn (seq n) - c_fn t) / ρ_seq n =
          B.det * (det2 E_t (E_seq n) / ρ_seq n) -
          B.det * det2 E_t ((ρ_seq n)⁻¹ • (curveCompSeq B C 0 (seq n) - curveCompSeq B C 0 t)) -
          c_fn (seq n) * (B.det * det2 E_t ((ρ_seq n)⁻¹ • (deriv (C.Γ 0) (seq n) - deriv (C.Γ 0) t))) := by
        intro n
        have hEs_decomp : E_seq n = curveCompSeq B C 0 (seq n) + c_fn (seq n) • deriv (C.Γ 0) (seq n) := by
          have h1 := (borelExpandingE_eq_of_regular hBne (hreg_seq n) (hbr_seq n)).2.2
          have h2 := (borelExpandingE_eq_of_regular hBne (hreg_seq n) (hbr_seq n)).2.1
          rw [← h1]; unfold borelExpandingE; rw [h2, hcs_eq n]; rfl
        have hdet_calc : B.det * det2 E_t (E_seq n) =
            B.det * det2 E_t (curveCompSeq B C 0 (seq n) - curveCompSeq B C 0 t) +
            c_fn (seq n) * (B.det * det2 E_t (deriv (C.Γ 0) (seq n) - deriv (C.Γ 0) t)) +
            (c_fn (seq n) - c_fn t) := by
          rw [hEs_decomp, det2_add_right, det2_smul_right,
            det2_sub_right, det2_sub_right, det2_swap E_t (curveCompSeq B C 0 t), hct_eq]
          linear_combination c_fn (seq n) * hbr_t
        have hne := hρ_ne n
        rw [det2_smul_right, det2_smul_right]
        have h1 : B.det * (det2 E_t (E_seq n) / ρ_seq n) = (B.det * det2 E_t (E_seq n)) / ρ_seq n := by ring
        rw [h1, hdet_calc]; field_simp [hne]; ring
      have hdet_cont : Continuous (fun v : ℝ × ℝ => det2 E_t v) :=
        (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)
      have hlim_rhs : Tendsto (fun n =>
          B.det * (det2 E_t (E_seq n) / ρ_seq n) -
          B.det * det2 E_t ((ρ_seq n)⁻¹ • (curveCompSeq B C 0 (seq n) - curveCompSeq B C 0 t)) -
          c_fn (seq n) * (B.det * det2 E_t ((ρ_seq n)⁻¹ • (deriv (C.Γ 0) (seq n) - deriv (C.Γ 0) t))))
          atTop (𝓝 d_c) := by
        have h1 := (tendsto_const_nhds (x := B.det)).mul hsec_lim
        have h2 := (tendsto_const_nhds (x := B.det)).mul (hdet_cont.continuousAt.tendsto.comp hD_slope)
        have h3 := hcs_tend.mul ((tendsto_const_nhds (x := B.det)).mul (hdet_cont.continuousAt.tendsto.comp hy_slope))
        refine ((h1.sub h2).sub h3).mono_right (le_of_eq ?_)
        congr 1; dsimp only [d_c]; rw [hct_eq, det2_add_right, det2_smul_right]; ring
      exact hlim_rhs.congr fun n => (hident n).symm
    have hG_deriv : HasDerivAt (borelShearSeries B A d i₀.val z₀ Y) (deriv (curveShearSeries B C) t) t := by
      have hf : borelShearSeries B A d i₀.val z₀ Y = curveShearSeries B C := funext hsh.2.2
      rw [hf]; exact (hG_ana t trivial).differentiableAt.hasDerivAt
    have hadd := hasApproxDerivAt_add' hc_approx (hasDerivAt_hasApproxDerivAt hG_deriv)
    have heq_d : d_c + deriv (curveShearSeries B C) t = borelDirDeriv B A d i₀ z₀ Y t := by
      rw [heval_t.2]; dsimp only [d_c]; ring
    rwa [heq_d] at hadd
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  have hsub : { t : ℝ | ¬ (t ∈ Ioo (-R') R' →
      HasApproxDerivAt (borelProfile B A d i₀ z₀ Y) (borelDirDeriv B A d i₀ z₀ Y t) t) } ⊆
      N₀ ∪ ⋃ M : ℕ, S_M M ∩
        { t : ℝ | ¬ HasApproxDerivAt (borelProfile B A d i₀ z₀ Y) (borelDirDeriv B A d i₀ z₀ Y t) t } := by
    intro t ht; push Not at ht
    by_cases hN : t ∈ N₀
    · exact Or.inl hN
    · rcases mem_iUnion.mp (hSM_cover ⟨ht.1, hN⟩) with ⟨M, hM⟩
      exact Or.inr (mem_iUnion.mpr ⟨M, hM, ht.2⟩)
  refine measure_mono_null hsub (measure_union_null hN₀_zero (measure_iUnion_null fun M => ?_))
  have h0 := hper_M M
  rw [ae_restrict_iff' (hS_M_meas M), ae_iff] at h0
  exact measure_mono_null (fun t ⟨h1, h2⟩ => fun h => h2 (h h1)) h0

/-! ## 2. Varying-Label A.e.-`t` Regularity Transfer under `IsCrossingVolumeAC` -/

private lemma null_bool_if_eq {γ : ℝ} {N : Set (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ)}
    (h0 : ∀ A a, ((scheduleArea .constant).prod (volume : Measure ℝ))
      { p : (Fin SineSchedule.constant.period × RadianTorus) × ℝ |
        (false, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = 0)
    (h1 : ∀ A a, ((scheduleArea (.alternating γ)).prod (volume : Measure ℝ))
      { p : (Fin (SineSchedule.alternating γ).period × RadianTorus) × ℝ |
        (true, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = 0) :
    ∀ (b : Bool) (A a : ℝ),
      let d := if b = true then SineSchedule.alternating γ else SineSchedule.constant
      ((scheduleArea d).prod (volume : Measure ℝ))
        { p : (Fin d.period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = 0 := by
  intro b A a
  dsimp only
  cases b
  · generalize h : (if false = true then SineSchedule.alternating γ else SineSchedule.constant) = d
    have hd : d = SineSchedule.constant := by rw [← h]; exact ite_eq_right_iff.mpr fun hc => absurd hc Bool.false_ne_true
    subst hd; exact h0 A a
  · generalize h : (if true = true then SineSchedule.alternating γ else SineSchedule.constant) = d
    have hd : d = SineSchedule.alternating γ := by rw [← h]; exact ite_eq_left_iff.mpr fun hc => absurd rfl hc
    subst hd; exact h1 A a

theorem ae_regular_along_curve_of_ac {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {γ : ℝ}
    (hR23 : RegularProfilesProp)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {X_rv : Ω → LabeledCrossing γ}
    (hAC : IsCrossingVolumeAC π X_rv)
    (hreg : ∀ᵐ ω ∂π, ∃ χ : ℝ, IsScheduleRegular (X_rv ω).label.scale
      (X_rv ω).label.schedule (X_rv ω).point (X_rv ω).E (X_rv ω).Y χ) :
    ∀ᵐ ω ∂π,
      (B_fam (X_rv ω).label.scale).det = (X_rv ω).label.multiplier →
      ∀ᵐ t ∂(volume : Measure ℝ),
        let W := X_rv ω
        let B := B_fam W.label.scale
        let z₀ := canonicalRadianLift W.point.2
        let z_t : Fin W.label.schedule.period × RadianTorus :=
          (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t))
        let y_t := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t
        let e_t := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y t
        B.det * det2 e_t y_t = 1 ∧
        ∃ χ_t : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_t e_t y_t χ_t := by
  let B_meas : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun A => if 0 < A then B_fam A else 1
  have hBm_entry : ∀ u v : Fin 2, Measurable (fun A : ℝ => B_meas A u v) := fun u v => by
    have hcont : Continuous ((Ioi (0 : ℝ)).domRestrict (fun A => B_fam A u v)) :=
      continuousOn_iff_continuous_domRestrict.mp (hB_ana u v).continuousOn
    let clampPos : ℝ → Ioi (0 : ℝ) := fun A =>
      ⟨if 0 < A then A else (1 : ℝ), by split_ifs with h; exact h; norm_num⟩
    have hclamp : Measurable clampPos :=
      Measurable.subtype_mk (Measurable.ite measurableSet_Ioi measurable_id measurable_const)
    have hrew : (fun A : ℝ => B_meas A u v) =
        fun A => if 0 < A then ((Ioi (0 : ℝ)).domRestrict (fun x => B_fam x u v)) (clampPos A)
          else (1 : Matrix (Fin 2) (Fin 2) ℝ) u v := by
      funext A; dsimp [B_meas, clampPos]; by_cases hA : 0 < A <;> simp [hA]
    rw [hrew]
    exact Measurable.ite measurableSet_Ioi (hcont.measurable.comp hclamp) measurable_const
  let d_of : Bool → SineSchedule := fun b => match b with | false => .constant | true => .alternating γ
  let GoodAt (b : Bool) (i : Fin (d_of b).period) (A : ℝ) (qp : RadianTorus) (Y : ℝ × ℝ) (t : ℝ) : Prop :=
    let d := d_of b
    let B := B_meas A
    let z₀ := canonicalRadianLift qp
    let z_t : Fin d.period × RadianTorus := (i, radianLiftProj (borelGamma A d i.val z₀ Y 0 t))
    let y_t := borelGammaDeriv A d i.val z₀ Y 0 t
    let e_t := borelCurveE B A d i z₀ Y t
    B.det * det2 e_t y_t = 1 ∧ ∃ χ_t : ℝ, IsScheduleRegular A d z_t e_t y_t χ_t
  let N : Set (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) :=
    { q | 0 < q.2.1 ∧ q.2.2.1 = (B_meas q.2.1).det ∧
        ∃ (hi : q.2.2.2.1 < (d_of q.1).period) (k : Fin 4),
          let d := d_of q.1
          let i : Fin d.period := ⟨q.2.2.2.1, hi⟩
          let z : Fin d.period × RadianTorus := (i, q.2.2.2.2.1)
          let Y := candY k q.2.1 d z q.2.2.2.2.2
          let E := borelExpandingE (B_meas q.2.1) q.2.1 d z Y
          (B_meas q.2.1).det * det2 E Y = 1 ∧
          (∃ χ : ℝ, IsScheduleRegular q.2.1 d z E Y χ) ∧
          ¬ ∀ᵐ t ∂(volume : Measure ℝ), GoodAt q.1 i q.2.1 q.2.2.2.2.1 Y t }
  have hN_meas : MeasurableSet N := by
    have hsplit : N = ⋃ (b : Bool) (i : Fin (d_of b).period) (k : Fin 4),
        { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ |
          q.1 = b ∧ q.2.2.2.1 = i.val ∧ 0 < q.2.1 ∧ q.2.2.1 = (B_meas q.2.1).det ∧
            let z : Fin (d_of b).period × RadianTorus := (i, q.2.2.2.2.1)
            let Y := candY k q.2.1 (d_of b) z q.2.2.2.2.2
            let E := borelExpandingE (B_meas q.2.1) q.2.1 (d_of b) z Y
            (B_meas q.2.1).det * det2 E Y = 1 ∧
            (∃ χ : ℝ, IsScheduleRegular q.2.1 (d_of b) z E Y χ) ∧
            volume { t : ℝ | ¬ GoodAt b i q.2.1 q.2.2.2.2.1 Y t } ≠ 0 } := by
      ext ⟨b₀, A, a, i₀, qp, r⟩
      simp only [N, mem_iUnion, ae_iff]
      constructor
      · rintro ⟨hA, ha, hi, k, h1, h2, h3⟩; exact ⟨b₀, ⟨i₀, hi⟩, k, rfl, rfl, hA, ha, h1, h2, h3⟩
      · rintro ⟨b, i, k, hb, hi, hA, ha, h1, h2, h3⟩
        dsimp only at hb hi hA ha h1 h2 h3; subst b; subst i₀; exact ⟨hA, ha, i.isLt, k, h1, h2, h3⟩
    rw [hsplit]
    refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => ?_
    have hm_b : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | q.1 = b } :=
      measurable_fst (measurableSet_singleton b)
    have hm_i : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | q.2.2.2.1 = i.val } :=
      measurable_snd.snd.snd.fst (measurableSet_singleton i.val)
    have hm_pos : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | 0 < q.2.1 } :=
      measurableSet_lt measurable_const measurable_snd.fst
    have hBq : ∀ u v : Fin 2, Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => B_meas q.2.1 u v) :=
      fun u v => (hBm_entry u v).comp measurable_snd.fst
    have hdet_q : Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => (B_meas q.2.1).det) := by
      have hrew : (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => (B_meas q.2.1).det) =
          fun q => B_meas q.2.1 0 0 * B_meas q.2.1 1 1 - B_meas q.2.1 0 1 * B_meas q.2.1 1 0 :=
        funext fun q => Matrix.det_fin_two _
      rw [hrew]; exact ((hBq 0 0).mul (hBq 1 1)).sub ((hBq 0 1).mul (hBq 1 0))
    have hm_a : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | q.2.2.1 = (B_meas q.2.1).det } :=
      measurableSet_eq_fun measurable_snd.snd.fst hdet_q
    have hz_q : Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ =>
        ((i, q.2.2.2.2.1) : Fin (d_of b).period × RadianTorus)) :=
      measurable_const.prodMk measurable_snd.snd.snd.snd.fst
    have hexp_q := Real.continuous_exp.measurable.comp
      (measurable_snd.snd.snd.snd.snd : Measurable fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => q.2.2.2.2.2)
    have hustab_q := (measurable_candUnitStab k (d_of b)).comp (measurable_snd.fst.prodMk hz_q)
    have hY_q : Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ =>
        candY k q.2.1 (d_of b) (i, q.2.2.2.2.1) q.2.2.2.2.2) :=
      (hexp_q.mul hustab_q.fst).prodMk (hexp_q.mul hustab_q.snd)
    have hE_q := measurable_borelExpandingE hBq measurable_snd.fst hz_q hY_q
    have hm_br : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ |
        (B_meas q.2.1).det * det2 (borelExpandingE (B_meas q.2.1) q.2.1 (d_of b) (i, q.2.2.2.2.1)
          (candY k q.2.1 (d_of b) (i, q.2.2.2.2.1) q.2.2.2.2.2))
          (candY k q.2.1 (d_of b) (i, q.2.2.2.2.1) q.2.2.2.2.2) = 1 } :=
      measurableSet_eq_fun (hdet_q.mul ((hE_q.fst.mul hY_q.snd).sub (hE_q.snd.mul hY_q.fst))) measurable_const
    have hm_reg := measurableSet_exists_isScheduleRegular measurable_snd.fst hz_q hE_q hY_q
    have hBad_pair : MeasurableSet { p : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) × ℝ |
        ¬ GoodAt b i p.1.2.1 p.1.2.2.2.2.1 (candY k p.1.2.1 (d_of b) (i, p.1.2.2.2.2.1) p.1.2.2.2.2.2) p.2 } := by
      have hA_p : Measurable (fun p : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) × ℝ => p.1.2.1) :=
        measurable_snd.fst.comp measurable_fst
      have hB_p : ∀ u v : Fin 2, Measurable (fun p : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) × ℝ => B_meas p.1.2.1 u v) :=
        fun u v => (hBq u v).comp measurable_fst
      have hdet_p : Measurable (fun p : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) × ℝ => (B_meas p.1.2.1).det) :=
        hdet_q.comp measurable_fst
      have hz0_p : Measurable (fun p : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) × ℝ => canonicalRadianLift p.1.2.2.2.2.1) :=
        measurable_canonicalRadianLift.comp (measurable_snd.snd.snd.snd.fst.comp measurable_fst)
      have hY_p : Measurable (fun p : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) × ℝ =>
          candY k p.1.2.1 (d_of b) (i, p.1.2.2.2.2.1) p.1.2.2.2.2.2) := hY_q.comp measurable_fst
      have hΓ_p := measurable_borelGamma hA_p hz0_p hY_p measurable_snd (d_of b) i.val 0
      have hzt_p : Measurable (fun p : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) × ℝ =>
          ((i, radianLiftProj (borelGamma p.1.2.1 (d_of b) i.val (canonicalRadianLift p.1.2.2.2.2.1)
            (candY k p.1.2.1 (d_of b) (i, p.1.2.2.2.2.1) p.1.2.2.2.2.2) 0 p.2)) : Fin (d_of b).period × RadianTorus)) :=
        measurable_const.prodMk (measurable_radianLiftProj.comp hΓ_p)
      have hyt_p := measurable_borelGammaDeriv (d := d_of b) hA_p hz0_p hY_p measurable_snd i.val 0
      have het_p := measurable_borelCurveE (d := d_of b) hB_p hA_p hz0_p hY_p measurable_snd i
      have hbr_p : MeasurableSet { p : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) × ℝ |
          (B_meas p.1.2.1).det * det2
            (borelCurveE (B_meas p.1.2.1) p.1.2.1 (d_of b) i (canonicalRadianLift p.1.2.2.2.2.1)
              (candY k p.1.2.1 (d_of b) (i, p.1.2.2.2.2.1) p.1.2.2.2.2.2) p.2)
            (borelGammaDeriv p.1.2.1 (d_of b) i.val (canonicalRadianLift p.1.2.2.2.2.1)
              (candY k p.1.2.1 (d_of b) (i, p.1.2.2.2.2.1) p.1.2.2.2.2.2) 0 p.2) = 1 } :=
        measurableSet_eq_fun (hdet_p.mul ((het_p.fst.mul hyt_p.snd).sub (het_p.snd.mul hyt_p.fst))) measurable_const
      have hreg_p := measurableSet_exists_isScheduleRegular hA_p hzt_p het_p hyt_p
      exact (hbr_p.inter hreg_p).compl
    have hm_vol : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ |
        volume { t : ℝ | ¬ GoodAt b i q.2.1 q.2.2.2.2.1
          (candY k q.2.1 (d_of b) (i, q.2.2.2.2.1) q.2.2.2.2.2) t } ≠ 0 } :=
      ((measurable_measure_prodMk_left hBad_pair) (measurableSet_singleton 0)).compl
    exact hm_b.inter (hm_i.inter (hm_pos.inter (hm_a.inter (hm_br.inter (hm_reg.inter hm_vol)))))
  have hN_null : ∀ (b : Bool) (A a : ℝ),
      ((scheduleArea (d_of b)).prod (volume : Measure ℝ))
        { p : (Fin (d_of b).period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = 0 := by
    intro b A a
    by_cases hA : 0 < A
    · have hB_eq : B_meas A = B_fam A := by simp [B_meas, hA]
      have hBne : (B_meas A).det ≠ 0 := by rw [hB_eq]; exact hB_det A hA
      have hfull := (hR23.1 (d_of b) A (B_meas A) hA hBne).2 ∅ Set.univ MeasurableSet.empty
        measure_empty MeasurableSet.univ (Eventually.of_forall fun _ => Iff.rfl)
      have hzero_z : scheduleArea (d_of b) { z : Fin (d_of b).period × RadianTorus |
          ∃ r : ℝ, (b, A, a, z.1.val, z.2, r) ∈ N } = 0 := by
        refine measure_mono_null (fun z ⟨r, hz⟩ => ?_) (ae_iff.mp hfull)
        intro hgood
        obtain ⟨_, _, hi, k, hbr0, ⟨χ0, hreg0⟩, hnot_ae⟩ := hz
        have hi_eq : (⟨z.1.val, hi⟩ : Fin (d_of b).period) = z.1 := Fin.ext rfl
        obtain ⟨⟨C, _, _⟩, _, _, _⟩ :=
          (hR23.1 (d_of b) A (B_meas A) hA hBne).1 z (canonicalRadianLift z.2)
            (borelExpandingE (B_meas A) A (d_of b) z (candY k A (d_of b) z r))
            (candY k A (d_of b) z r) χ0 (radianLiftProj_canonicalRadianLift _)
            (by simpa only [hi_eq] using hreg0) (by simpa only [hi_eq] using hbr0)
        have hΓ := (borelGamma_eq_of_regular hR23 hA hBne (by simpa only [hi_eq] using hbr0)
          (by simpa only [hi_eq, radianLiftProj_canonicalRadianLift] using hreg0)).2 C 0
        have hY := (borelShearSeries_eq_of_regular hR23 hA hBne (by simpa only [hi_eq] using hbr0)
          (by simpa only [hi_eq, radianLiftProj_canonicalRadianLift] using hreg0) C).1 0
        have hae_t := hgood (canonicalRadianLift z.2)
          (borelExpandingE (B_meas A) A (d_of b) z (candY k A (d_of b) z r))
          (candY k A (d_of b) z r) χ0 (radianLiftProj_canonicalRadianLift _)
          (by simpa only [hi_eq] using hreg0) (by simpa only [hi_eq] using hbr0) C
        apply hnot_ae
        filter_upwards [hae_t] with t ⟨_, _, E_t, χ_t, hbr_t, hreg_t⟩
        have hE_eq := (borelExpandingE_eq_of_regular hBne hreg_t hbr_t).2.2
        dsimp only [GoodAt]
        simp only [hi_eq, hΓ t, hY t]
        have hEt_eq : borelCurveE (B_meas A) A (d_of b) z.1 (canonicalRadianLift z.2)
            (candY k A (d_of b) z r) t = E_t := by
          unfold borelCurveE; rw [hΓ t, hY t, hE_eq]
        rw [hEt_eq]; exact ⟨hbr_t, χ_t, hreg_t⟩
      have hsub : { p : (Fin (d_of b).period × RadianTorus) × ℝ |
            (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } ⊆
          { z : Fin (d_of b).period × RadianTorus | ∃ r : ℝ, (b, A, a, z.1.val, z.2, r) ∈ N } ×ˢ Set.univ :=
        fun p hp => ⟨⟨p.2, hp⟩, trivial⟩
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod, hzero_z, zero_mul]
    · have hempty : { p : (Fin (d_of b).period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hA h.1
      rw [hempty, measure_empty]
  have havoid := ae_shiftDate_avoid_of_crossingVolumeAC hAC hreg hN_meas
    (null_bool_if_eq (hN_null false) (hN_null true)) 0
  filter_upwards [havoid, hreg] with ω hnot ⟨χ, hregX⟩ hdet_eq
  rw [shiftDate_zero] at hnot
  set W := X_rv ω
  have hB_eq : B_meas W.label.scale = B_fam W.label.scale := by simp [B_meas, W.label.scale_pos]
  have hBne : (B_fam W.label.scale).det ≠ 0 := hB_det W.label.scale W.label.scale_pos
  have hbr_W : (B_fam W.label.scale).det * det2 W.E W.Y = 1 := by rw [hdet_eq]; exact W.bracket_one
  have hE_eq : borelExpandingE (B_fam W.label.scale) W.label.scale W.label.schedule W.point W.Y = W.E :=
    (borelExpandingE_eq_of_regular hBne hregX hbr_W).2.2
  obtain ⟨k, _, hk_Y⟩ := exists_candY_eq_of_regular hregX
  by_contra hbad
  apply hnot
  generalize hW_eq : W = W₀ at hB_eq hBne hbr_W hE_eq hregX hk_Y hdet_eq hbad ⊢
  rcases W₀ with ⟨⟨sched, hvalid, sc, hsc, mult, hmult⟩, pt, E_w, Y_w, hbr_w⟩
  dsimp only at hB_eq hBne hbr_W hE_eq hregX hk_Y hdet_eq hbad ⊢
  rcases hvalid with rfl | rfl
  · refine ⟨hsc, by rw [hB_eq, hdet_eq], pt.1.isLt, k, ?_⟩
    have hpt : ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2) = pt :=
      Prod.ext (Fin.ext rfl) rfl
    have hpt1 : (⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period) = pt.1 := Fin.ext rfl
    dsimp only [LabeledCrossing.encode, SineSchedule.isAlternating, d_of] at hbad ⊢
    simp only [hpt, hB_eq]
    rw [hk_Y, hE_eq]
    exact ⟨hbr_W, ⟨χ, hregX⟩, by simpa only [GoodAt, d_of, hB_eq, hpt1] using hbad⟩
  · refine ⟨hsc, by rw [hB_eq, hdet_eq], pt.1.isLt, k, ?_⟩
    have hpt : ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2) = pt :=
      Prod.ext (Fin.ext rfl) rfl
    have hpt1 : (⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period) = pt.1 := Fin.ext rfl
    dsimp only [LabeledCrossing.encode, SineSchedule.isAlternating, d_of] at hbad ⊢
    simp only [hpt, hB_eq]
    rw [hk_Y, hE_eq]
    exact ⟨hbr_W, ⟨χ, hregX⟩, by simpa only [GoodAt, d_of, hB_eq, hpt1] using hbad⟩

end SmallParameterStandardMap.R22.Step0
