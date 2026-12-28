module

public import SmallParameterStandardMap.Rigidity.R08.Step3b1a_BranchAndGraphCover
public import SmallParameterStandardMap.Rigidity.R23.Step4a_ProjectivePieces
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2a, `≤ 600` lines): Real-Analytic Zero-Set Nullity & 4-Phase Selection

Implements the area-nullity and zero-orbit derivative step (`R08` L108):
1. `countable_zeros_of_analyticOnNhd_real` and `volume_zero_of_analyticOnNhd_real2`:
   a continuous separately real-analytic function `f : ℝ × ℝ → ℝ` that is not identically zero
   has Lebesgue-null zero set (via 1D zero countability + Tonelli).
2. `zeroOrbDeriv` and `hasDerivAt_scheduleLiftIter_zero_p`: at `(0, 0)`, the `p`-derivative
   `u'_k` of `(scheduleLiftIter A d i₀ k (0, p)).1` satisfies `u'_0 = 0, u'_1 = -1` and
   `u'_{k+1} < u'_k < 0` for `A > 0` and `d_j > 0`, so `u'_{k₂} ≠ ± u'_{k₁}` for `k₁ < k₂`.
3. `exists_point_avoiding_four_phases`: given any `S ⊆ Fin d.period × RadianTorus` with
   `0 < scheduleArea d (closure S)` and any finite set `F_avoid : Finset RadianCircle`, there exists
   `z ∈ S` whose first 4 phases `(q₀, q₁, q₂, q₃)` avoid `± F_avoid`, avoid `0, π`, and are
   pairwise distinct up to sign modulo `2π`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set MeasureTheory
open scoped Topology

section RealAnalyticZeroNullity

/-- A non-identically-zero real-analytic function `f : ℝ → ℝ` on all of `ℝ` has countably many zeros. -/
lemma countable_zeros_of_analyticOnNhd_real {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hne : ∃ x₀ : ℝ, f x₀ ≠ 0) :
    { x : ℝ | f x = 0 }.Countable := by
  let Z : Set ℝ := { x : ℝ | f x = 0 }
  have hisol : ∀ t ∈ Z, ∃ δ > 0, ∀ s ∈ Z, |s - t| < δ → s = t := fun t ht => by
    have hnot_freq : ¬ ∃ᶠ x in 𝓝[≠] t, f x = 0 := fun hfreq => by
      obtain ⟨x₀, hx₀⟩ := hne
      have hzero := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (mem_univ t) hfreq
      exact hx₀ (hzero (mem_univ x₀))
    rw [Filter.not_frequently] at hnot_freq
    obtain ⟨V, hV_open, htV, hVU⟩ := mem_nhdsWithin.mp hnot_freq
    obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV_open t htV
    refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
    by_contra hst
    exact hVU ⟨hδV (by rwa [Metric.mem_ball, Real.dist_eq]), hst⟩ hs
  have hrat : ∀ t : Z, ∃ pq : ℚ × ℚ, (pq.1 : ℝ) < t.1 ∧ (t.1 : ℝ) < (pq.2 : ℝ) ∧
      ∀ s ∈ Z, (pq.1 : ℝ) < s → s < (pq.2 : ℝ) → s = t.1 := fun t => by
    obtain ⟨δ, hδ_pos, hδ⟩ := hisol t.1 t.2
    obtain ⟨p, _, hp2⟩ := exists_rat_btwn (show t.1 - δ < t.1 by linarith)
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (show t.1 < t.1 + δ by linarith)
    refine ⟨(p, q), hp2, hq1, fun s hs hps hsq => hδ s hs (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  choose g hg1 hg2 hguniq using hrat
  have hinj : Function.Injective g := fun t₁ t₂ heq => by
    apply Subtype.ext
    have h1 := hg1 t₂; have h2 := hg2 t₂; rw [← heq] at h1 h2
    exact (hguniq t₁ t₂.1 t₂.2 h1 h2).symm
  exact Set.countable_coe_iff.mp hinj.countable

/-- Any continuous separately real-analytic function `f : ℝ × ℝ → ℝ` that is not identically zero
has Lebesgue-null zero set in `ℝ × ℝ`. -/
lemma volume_zero_of_analyticOnNhd_real2 {f : ℝ × ℝ → ℝ}
    (hcont : Continuous f)
    (hf_p : ∀ q : ℝ, AnalyticOnNhd ℝ (fun p => f (q, p)) univ)
    (hf_q : ∀ p : ℝ, AnalyticOnNhd ℝ (fun q => f (q, p)) univ)
    (hne : ∃ z₀ : ℝ × ℝ, f z₀ ≠ 0) :
    (volume : Measure (ℝ × ℝ)) { z : ℝ × ℝ | f z = 0 } = 0 := by
  obtain ⟨⟨q₀, p₀⟩, hz₀⟩ := hne
  have hmeas : MeasurableSet { z : ℝ × ℝ | f z = 0 } :=
    (isClosed_eq hcont continuous_const).measurableSet
  have hbad_cnt : { q : ℝ | f (q, p₀) = 0 }.Countable :=
    countable_zeros_of_analyticOnNhd_real (hf_q p₀) ⟨q₀, hz₀⟩
  have hbad_null : (volume : Measure ℝ) { q : ℝ | f (q, p₀) = 0 } = 0 :=
    hbad_cnt.measure_zero volume
  have hprod : (volume : Measure (ℝ × ℝ)) { z : ℝ × ℝ | f z = 0 } =
      ∫⁻ q : ℝ, (volume : Measure ℝ) (Prod.mk q ⁻¹' { z : ℝ × ℝ | f z = 0 }) ∂volume := by
    rw [Measure.volume_eq_prod]; exact Measure.prod_apply hmeas
  rw [hprod]
  have hae : (fun q : ℝ => (volume : Measure ℝ) (Prod.mk q ⁻¹' { z : ℝ × ℝ | f z = 0 })) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hbad_null] with q hq
    exact (countable_zeros_of_analyticOnNhd_real (hf_p q) ⟨p₀, hq⟩).measure_zero volume
  rw [lintegral_congr_ae hae, lintegral_zero]

lemma radianArea_zero_of_lift_volume_zero {E : Set RadianTorus} (hE : IsClosed E)
    (hvol : (volume : Measure (ℝ × ℝ)) (radianLiftProj ⁻¹' E) = 0) :
    radianArea E = 0 := by
  rw [SmallParameterStandardMap.Rigidity.R23.radianArea_eq_zero_iff_volume_lift hE.measurableSet]
  refine measure_mono_null ?_ hvol
  rintro _ ⟨x, hx, rfl⟩
  simpa only [mem_preimage, SmallParameterStandardMap.Rigidity.R23.radianLiftProj_torusCanonLift] using hx

lemma scheduleArea_zero_of_fiber_null {d : SineSchedule}
    {E : Set (Fin d.period × RadianTorus)} (hE : IsClosed E)
    (hfiber : ∀ i : Fin d.period, radianArea { x : RadianTorus | (i, x) ∈ E } = 0) :
    scheduleArea d E = 0 := by
  unfold scheduleArea
  rw [Measure.prod_apply hE.measurableSet]
  have hae : (fun i : Fin d.period => radianArea (Prod.mk i ⁻¹' E)) =ᵐ[(d.period : ENNReal)⁻¹ • Measure.count] fun _ => 0 :=
    Filter.Eventually.of_forall fun i => hfiber i
  rw [lintegral_congr_ae hae, lintegral_zero]

end RealAnalyticZeroNullity

section ZeroOrbitDerivative

/-- Zero orbit `scheduleLiftIter A d i₀ k (0, 0) = (0, 0)`. -/
lemma scheduleLiftIter_zero_orbit (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (k : ℕ) :
    scheduleLiftIter A d i₀ k (0, 0) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scheduleLiftIter, ih, scheduleLift, Real.sin_zero]
    ext <;> ring

/-- Separate real-analyticity and continuity of `scheduleLiftIter A d i₀ k`. -/
lemma scheduleLiftIter_analytic_and_cont (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (k : ℕ) :
    Continuous (scheduleLiftIter A d i₀ k) ∧
    (∀ q : ℝ, AnalyticOnNhd ℝ (fun p => (scheduleLiftIter A d i₀ k (q, p)).1) univ ∧
      AnalyticOnNhd ℝ (fun p => (scheduleLiftIter A d i₀ k (q, p)).2) univ) ∧
    (∀ p : ℝ, AnalyticOnNhd ℝ (fun q => (scheduleLiftIter A d i₀ k (q, p)).1) univ ∧
      AnalyticOnNhd ℝ (fun q => (scheduleLiftIter A d i₀ k (q, p)).2) univ) := by
  induction k with
  | zero =>
    refine ⟨continuous_id,
      fun _ => ⟨analyticOnNhd_const, analyticOnNhd_id⟩,
      fun _ => ⟨analyticOnNhd_id, analyticOnNhd_const⟩⟩
  | succ k ih =>
    obtain ⟨hc, hp, hq⟩ := ih
    refine ⟨?_, fun q => ?_, fun p => ?_⟩
    · refine ((continuous_const.mul hc.fst).add
        ((continuous_const.mul (Real.continuous_sin.comp hc.fst)))).sub hc.snd |>.prodMk hc.fst
    · obtain ⟨hp1, hp2⟩ := hp q
      refine ⟨fun x _ => (((analyticAt_const.mul (hp1 x (mem_univ x))).add
        (analyticAt_const.mul (Real.analyticAt_sin.comp (hp1 x (mem_univ x))))).sub
          (hp2 x (mem_univ x))), hp1⟩
    · obtain ⟨hq1, hq2⟩ := hq p
      refine ⟨fun x _ => (((analyticAt_const.mul (hq1 x (mem_univ x))).add
        (analyticAt_const.mul (Real.analyticAt_sin.comp (hq1 x (mem_univ x))))).sub
          (hq2 x (mem_univ x))), hq1⟩

/-- `p`-derivative sequence along the zero orbit `(0, 0)`:
`u'_0 = 0, u'_1 = -1, u'_{k+2} = (2 + A d_{i₀ + k + 1}) u'_{k+1} - u'_k`. -/
def zeroOrbDeriv (A : ℝ) (d : SineSchedule) (i₀ : ℤ) : ℕ → ℝ
  | 0 => 0
  | 1 => -1
  | k + 2 => (2 + A * d.entry (i₀ + (k + 1 : ℕ)).natAbs) * zeroOrbDeriv A d i₀ (k + 1) -
      zeroOrbDeriv A d i₀ k

lemma hasDerivAt_scheduleLiftIter_zero_p (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (k : ℕ) :
    HasDerivAt (fun p : ℝ => (scheduleLiftIter A d i₀ k (0, p)).1) (zeroOrbDeriv A d i₀ k) 0 ∧
    HasDerivAt (fun p : ℝ => (scheduleLiftIter A d i₀ k (0, p)).2)
      (match k with | 0 => 1 | m + 1 => zeroOrbDeriv A d i₀ m) 0 := by
  induction k with
  | zero =>
    exact ⟨hasDerivAt_const 0 0, hasDerivAt_id 0⟩
  | succ k ih =>
    refine ⟨?_, ih.1⟩
    have h0 : (scheduleLiftIter A d i₀ k (0, 0)).1 = 0 :=
      congrArg Prod.fst (scheduleLiftIter_zero_orbit A d i₀ k)
    have hsin : HasDerivAt (fun p => Real.sin (scheduleLiftIter A d i₀ k (0, p)).1)
        (Real.cos 0 * zeroOrbDeriv A d i₀ k) 0 := by
      have := (Real.hasDerivAt_sin (scheduleLiftIter A d i₀ k (0, 0)).1).comp 0 ih.1
      rwa [h0] at this
    have hcomb := ((ih.1.const_mul 2).add (hsin.const_mul (A * d.entry (i₀ + k).natAbs))).sub ih.2
    refine hcomb.congr_deriv ?_
    cases k with
    | zero => simp [zeroOrbDeriv]
    | succ m =>
      simp only [zeroOrbDeriv, Real.cos_zero, one_mul]
      ring

lemma zeroOrbDeriv_strict_decreasing {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    (hd : ∀ j : ℕ, 0 < d.entry j) (i₀ : ℤ) :
    ∀ k : ℕ, zeroOrbDeriv A d i₀ (k + 1) < zeroOrbDeriv A d i₀ k ∧ zeroOrbDeriv A d i₀ (k + 1) < 0 := by
  intro k
  induction k with
  | zero => simp [zeroOrbDeriv]
  | succ k ih =>
    have hAd : 0 < A * d.entry (i₀ + (k + 1 : ℕ)).natAbs := mul_pos hA (hd _)
    have hlt : zeroOrbDeriv A d i₀ (k + 2) < zeroOrbDeriv A d i₀ (k + 1) := by
      simp only [zeroOrbDeriv]
      nlinarith [ih.1, ih.2]
    exact ⟨hlt, hlt.trans ih.2⟩

lemma zeroOrbDeriv_antitone_strict {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    (hd : ∀ j : ℕ, 0 < d.entry j) (i₀ : ℤ) {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    zeroOrbDeriv A d i₀ k₂ < zeroOrbDeriv A d i₀ k₁ ∧ zeroOrbDeriv A d i₀ k₂ < 0 := by
  induction hlt with
  | refl => exact zeroOrbDeriv_strict_decreasing hA hd i₀ k₁
  | @step m _ ih =>
    have hstep := zeroOrbDeriv_strict_decreasing hA hd i₀ m
    exact ⟨hstep.1.trans ih.1, hstep.2⟩

lemma zeroOrbDeriv_sub_signed_ne_zero {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    (hd : ∀ j : ℕ, 0 < d.entry j) (i₀ : ℤ) {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    zeroOrbDeriv A d i₀ k₂ - s * zeroOrbDeriv A d i₀ k₁ ≠ 0 := by
  have ⟨hdec, hneg₂⟩ := zeroOrbDeriv_antitone_strict hA hd i₀ hlt
  have hle₁ : zeroOrbDeriv A d i₀ k₁ ≤ 0 := by
    cases k₁ with
    | zero => simp [zeroOrbDeriv]
    | succ m => exact (zeroOrbDeriv_strict_decreasing hA hd i₀ m).2.le
  rcases hs with rfl | rfl <;> linarith

end ZeroOrbitDerivative

section FourPhaseSelection

lemma continuous_scheduleMap (A : ℝ) (d : SineSchedule) : Continuous (scheduleMap A d) := by
  have h1 : Continuous (fun x : Fin d.period × RadianTorus =>
      (⟨(x.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
    (continuous_of_discreteTopology
      (f := fun i : Fin d.period => (⟨(i.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
      continuous_fst
  have hsin : Continuous sineRad :=
    Real.continuous_sin.quotient_liftOn' _
  have h2 : Continuous (fun x : Fin d.period × RadianTorus =>
      x.2.1 + x.2.1 - x.2.2 +
        ((A * d.entry x.1.val * sineRad x.2.1 : ℝ) : RadianCircle)) := by
    have hcoeff : Continuous (fun x : Fin d.period × RadianTorus =>
        A * d.entry x.1.val * sineRad x.2.1) :=
      (continuous_const.mul ((continuous_of_discreteTopology
        (f := fun i : Fin d.period => d.entry i.val)).comp continuous_fst)).mul
        (hsin.comp (continuous_fst.comp continuous_snd))
    exact (((continuous_fst.comp continuous_snd).add (continuous_fst.comp continuous_snd)).sub
      (continuous_snd.comp continuous_snd)).add (QuotientAddGroup.continuous_mk.comp hcoeff)
  exact h1.prodMk (h2.prodMk (continuous_fst.comp continuous_snd))

/-- Single-phase value avoidance `((scheduleMap A d)^[k] z).2.1 = c` has zero `scheduleArea`. -/
lemma scheduleArea_phase_eq_const_zero {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    (hd : ∀ j : ℕ, 0 < d.entry j) (k : ℕ) (c : RadianCircle) :
    scheduleArea d { z : Fin d.period × RadianTorus | ((scheduleMap A d)^[k] z).2.1 = c } = 0 := by
  have hcont_k : Continuous (fun z : Fin d.period × RadianTorus => ((scheduleMap A d)^[k] z).2.1) :=
    continuous_fst.comp (continuous_snd.comp ((continuous_scheduleMap A d).iterate k))
  have hcl : IsClosed { z : Fin d.period × RadianTorus | ((scheduleMap A d)^[k] z).2.1 = c } :=
    isClosed_eq hcont_k continuous_const
  refine scheduleArea_zero_of_fiber_null hcl fun i₀ => ?_
  have hcl_i : IsClosed { x : RadianTorus | ((scheduleMap A d)^[k] (i₀, x)).2.1 = c } :=
    hcl.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨cR, rfl⟩ := Quotient.exists_rep c
  refine radianArea_zero_of_lift_volume_zero hcl_i ?_
  let f : ℝ × ℝ → ℝ := fun z => Real.sin ((scheduleLiftIter A d i₀.val k z).1 - cR)
  have hsub : radianLiftProj ⁻¹' { x : RadianTorus | ((scheduleMap A d)^[k] (i₀, x)).2.1 = (cR : RadianCircle) } ⊆
      { z : ℝ × ℝ | f z = 0 } := fun z hz => by
    have hiter := scheduleMap_iterate_proj A d i₀ z k
    have hq : ((scheduleLiftIter A d i₀.val k z).1 : RadianCircle) = (cR : RadianCircle) := by
      have h1 : ((scheduleMap A d)^[k] (i₀, radianLiftProj z)).2.1 = (cR : RadianCircle) := hz
      rw [hiter] at h1; exact h1
    obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hq)
    simp only [zsmul_eq_mul] at hm
    change Real.sin ((scheduleLiftIter A d i₀.val k z).1 - cR) = 0
    rw [show (scheduleLiftIter A d i₀.val k z).1 - cR = (m : ℝ) * (2 * Real.pi) by linarith]
    simpa [mul_assoc, mul_comm, mul_left_comm] using Real.sin_int_mul_pi (2 * m)
  obtain ⟨hcont_l, hp_an, hq_an⟩ := scheduleLiftIter_analytic_and_cont A d i₀.val k
  have hf_cont : Continuous f := Real.continuous_sin.comp (hcont_l.fst.sub continuous_const)
  have hf_p : ∀ q, AnalyticOnNhd ℝ (fun p => f (q, p)) univ := fun q x _ =>
    Real.analyticAt_sin.comp (((hp_an q).1 x (mem_univ x)).sub analyticAt_const)
  have hf_q : ∀ p, AnalyticOnNhd ℝ (fun q => f (q, p)) univ := fun p x _ =>
    Real.analyticAt_sin.comp (((hq_an p).1 x (mem_univ x)).sub analyticAt_const)
  have hne : ∃ z₀ : ℝ × ℝ, f z₀ ≠ 0 := by
    cases k with
    | zero =>
      refine ⟨(cR + Real.pi / 2, 0), ?_⟩
      simp [f, scheduleLiftIter]
    | succ m =>
      by_contra hall; push Not at hall
      have hzero_p : ∀ p : ℝ, Real.sin ((scheduleLiftIter A d i₀.val (m + 1) (0, p)).1 - cR) = 0 :=
        fun p => hall (0, p)
      have hu : HasDerivAt (fun p => (scheduleLiftIter A d i₀.val (m + 1) (0, p)).1 - cR)
          (zeroOrbDeriv A d i₀.val (m + 1)) 0 :=
        (hasDerivAt_scheduleLiftIter_zero_p A d i₀.val (m + 1)).1.sub_const cR
      have hdsin : HasDerivAt (fun p => Real.sin ((scheduleLiftIter A d i₀.val (m + 1) (0, p)).1 - cR))
          (Real.cos ((scheduleLiftIter A d i₀.val (m + 1) (0, 0)).1 - cR) *
            zeroOrbDeriv A d i₀.val (m + 1)) 0 :=
        (Real.hasDerivAt_sin _).comp 0 hu
      have hdsin0 : HasDerivAt (fun p => Real.sin ((scheduleLiftIter A d i₀.val (m + 1) (0, p)).1 - cR)) 0 0 :=
        (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hzero_p)
      have heq0 := hdsin.unique hdsin0
      have hder_ne : zeroOrbDeriv A d i₀.val (m + 1) ≠ 0 :=
        (zeroOrbDeriv_strict_decreasing hA hd i₀.val m).2.ne
      have hcos0 : Real.cos ((scheduleLiftIter A d i₀.val (m + 1) (0, 0)).1 - cR) = 0 :=
        (mul_eq_zero.mp heq0).resolve_right hder_ne
      have hsin0 : Real.sin ((scheduleLiftIter A d i₀.val (m + 1) (0, 0)).1 - cR) = 0 := hzero_p 0
      have hpyth := Real.sin_sq_add_cos_sq ((scheduleLiftIter A d i₀.val (m + 1) (0, 0)).1 - cR)
      rw [hsin0, hcos0] at hpyth; norm_num at hpyth
  exact measure_mono_null hsub (volume_zero_of_analyticOnNhd_real2 hf_cont hf_p hf_q hne)

/-- Pairwise signed phase coincidence `q_{k₂} = ± q_{k₁}` (`k₁ < k₂`) has zero `scheduleArea`. -/
lemma scheduleArea_phase_eq_signed_zero {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    (hd : ∀ j : ℕ, 0 < d.entry j) {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (neg : Bool) :
    scheduleArea d { z : Fin d.period × RadianTorus |
      ((scheduleMap A d)^[k₂] z).2.1 =
        if neg then -((scheduleMap A d)^[k₁] z).2.1 else ((scheduleMap A d)^[k₁] z).2.1 } = 0 := by
  have hcont₁ : Continuous (fun z : Fin d.period × RadianTorus => ((scheduleMap A d)^[k₁] z).2.1) :=
    continuous_fst.comp (continuous_snd.comp ((continuous_scheduleMap A d).iterate k₁))
  have hcont₂ : Continuous (fun z : Fin d.period × RadianTorus => ((scheduleMap A d)^[k₂] z).2.1) :=
    continuous_fst.comp (continuous_snd.comp ((continuous_scheduleMap A d).iterate k₂))
  have hcl : IsClosed { z : Fin d.period × RadianTorus |
      ((scheduleMap A d)^[k₂] z).2.1 =
        if neg then -((scheduleMap A d)^[k₁] z).2.1 else ((scheduleMap A d)^[k₁] z).2.1 } := by
    cases neg
    · exact isClosed_eq hcont₂ hcont₁
    · exact isClosed_eq hcont₂ hcont₁.neg
  refine scheduleArea_zero_of_fiber_null hcl fun i₀ => ?_
  have hcl_i : IsClosed { x : RadianTorus | ((scheduleMap A d)^[k₂] (i₀, x)).2.1 =
      if neg then -((scheduleMap A d)^[k₁] (i₀, x)).2.1 else ((scheduleMap A d)^[k₁] (i₀, x)).2.1 } :=
    hcl.preimage (continuous_const.prodMk continuous_id)
  refine radianArea_zero_of_lift_volume_zero hcl_i ?_
  let s : ℝ := if neg then -1 else 1
  have hs : s = 1 ∨ s = -1 := by cases neg <;> simp [s]
  let f : ℝ × ℝ → ℝ := fun z =>
    Real.sin ((scheduleLiftIter A d i₀.val k₂ z).1 - s * (scheduleLiftIter A d i₀.val k₁ z).1)
  have hsub : radianLiftProj ⁻¹' { x : RadianTorus | ((scheduleMap A d)^[k₂] (i₀, x)).2.1 =
      if neg then -((scheduleMap A d)^[k₁] (i₀, x)).2.1 else ((scheduleMap A d)^[k₁] (i₀, x)).2.1 } ⊆
      { z : ℝ × ℝ | f z = 0 } := fun z hz => by
    have hiter₁ := scheduleMap_iterate_proj A d i₀ z k₁
    have hiter₂ := scheduleMap_iterate_proj A d i₀ z k₂
    have hq : ((scheduleLiftIter A d i₀.val k₂ z).1 : RadianCircle) =
        ((s * (scheduleLiftIter A d i₀.val k₁ z).1 : ℝ) : RadianCircle) := by
      have h1 : ((scheduleMap A d)^[k₂] (i₀, radianLiftProj z)).2.1 =
          if neg then -((scheduleMap A d)^[k₁] (i₀, radianLiftProj z)).2.1
          else ((scheduleMap A d)^[k₁] (i₀, radianLiftProj z)).2.1 := hz
      rw [hiter₁, hiter₂] at h1
      cases neg
      · simpa [s, radianLiftProj] using h1
      · simpa [s, radianLiftProj, QuotientAddGroup.mk_neg] using h1
    obtain ⟨m, hm⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq
    simp only [zsmul_eq_mul] at hm
    change Real.sin ((scheduleLiftIter A d i₀.val k₂ z).1 - s * (scheduleLiftIter A d i₀.val k₁ z).1) = 0
    rw [show (scheduleLiftIter A d i₀.val k₂ z).1 - s * (scheduleLiftIter A d i₀.val k₁ z).1 =
        (m : ℝ) * (2 * Real.pi) by linarith]
    simpa [mul_assoc, mul_comm, mul_left_comm] using Real.sin_int_mul_pi (2 * m)
  obtain ⟨hc₁, hp₁, hq₁⟩ := scheduleLiftIter_analytic_and_cont A d i₀.val k₁
  obtain ⟨hc₂, hp₂, hq₂⟩ := scheduleLiftIter_analytic_and_cont A d i₀.val k₂
  have hf_cont : Continuous f :=
    Real.continuous_sin.comp (hc₂.fst.sub (continuous_const.mul hc₁.fst))
  have hf_p : ∀ q, AnalyticOnNhd ℝ (fun p => f (q, p)) univ := fun q x _ =>
    Real.analyticAt_sin.comp
      (((hp₂ q).1 x (mem_univ x)).sub (analyticAt_const.mul ((hp₁ q).1 x (mem_univ x))))
  have hf_q : ∀ p, AnalyticOnNhd ℝ (fun q => f (q, p)) univ := fun p x _ =>
    Real.analyticAt_sin.comp
      (((hq₂ p).1 x (mem_univ x)).sub (analyticAt_const.mul ((hq₁ p).1 x (mem_univ x))))
  have hne : ∃ z₀ : ℝ × ℝ, f z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0_1 : (scheduleLiftIter A d i₀.val k₁ (0, 0)).1 = 0 :=
      congrArg Prod.fst (scheduleLiftIter_zero_orbit A d i₀.val k₁)
    have h0_2 : (scheduleLiftIter A d i₀.val k₂ (0, 0)).1 = 0 :=
      congrArg Prod.fst (scheduleLiftIter_zero_orbit A d i₀.val k₂)
    have hu : HasDerivAt (fun p => (scheduleLiftIter A d i₀.val k₂ (0, p)).1 -
          s * (scheduleLiftIter A d i₀.val k₁ (0, p)).1)
        (zeroOrbDeriv A d i₀.val k₂ - s * zeroOrbDeriv A d i₀.val k₁) 0 :=
      (hasDerivAt_scheduleLiftIter_zero_p A d i₀.val k₂).1.sub
        ((hasDerivAt_scheduleLiftIter_zero_p A d i₀.val k₁).1.const_mul s)
    have hdsin := (Real.hasDerivAt_sin _).comp 0 hu
    have hdsin0 : HasDerivAt (fun p => f (0, p)) 0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => hall (0, p))
    have heq0 := hdsin.unique hdsin0
    rw [h0_2, h0_1, mul_zero, sub_zero, Real.cos_zero, one_mul] at heq0
    exact zeroOrbDeriv_sub_signed_ne_zero hA hd i₀.val hlt hs heq0
  exact measure_mono_null hsub (volume_zero_of_analyticOnNhd_real2 hf_cont hf_p hf_q hne)

/-- **4-Phase Selection from Positive-Area Closure (`R08` L108–110)**:
Given `S` with `0 < scheduleArea d (closure S)` and any finite set `F_avoid : Finset RadianCircle`,
there exists `z ∈ S` whose first 4 phases avoid `± F_avoid`, avoid `0` and `π`, and are pairwise
distinct up to sign modulo `2π`. -/
theorem exists_point_avoiding_four_phases {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    (hd : ∀ j : ℕ, 0 < d.entry j) (F_avoid : Finset RadianCircle)
    {S : Set (Fin d.period × RadianTorus)} (hpos : 0 < scheduleArea d (closure S)) :
    ∃ z ∈ S,
      (∀ j : Fin 4,
        ((scheduleMap A d)^[j.val] z).2.1 ∉ F_avoid ∧
        -((scheduleMap A d)^[j.val] z).2.1 ∉ F_avoid ∧
        ((scheduleMap A d)^[j.val] z).2.1 ≠ 0 ∧
        ((scheduleMap A d)^[j.val] z).2.1 ≠ (Real.pi : RadianCircle)) ∧
      (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
        ((scheduleMap A d)^[j₁.val] z).2.1 ≠ ((scheduleMap A d)^[j₂.val] z).2.1 ∧
        ((scheduleMap A d)^[j₁.val] z).2.1 ≠ -((scheduleMap A d)^[j₂.val] z).2.1) := by
  let F_all : Finset RadianCircle :=
    F_avoid ∪ (F_avoid.image Neg.neg) ∪ {0, (Real.pi : RadianCircle)}
  let Bad₁ : Set (Fin d.period × RadianTorus) :=
    ⋃ (j : Fin 4), ⋃ c ∈ F_all, { z | ((scheduleMap A d)^[j.val] z).2.1 = c }
  let Bad₂ : Set (Fin d.period × RadianTorus) :=
    ⋃ (j₁ : Fin 4), ⋃ (j₂ : Fin 4), ⋃ (_ : j₁.val < j₂.val), ⋃ (neg : Bool),
      { z | ((scheduleMap A d)^[j₂.val] z).2.1 =
        if neg then -((scheduleMap A d)^[j₁.val] z).2.1 else ((scheduleMap A d)^[j₁.val] z).2.1 }
  let Bad := Bad₁ ∪ Bad₂
  have hcl₁ : IsClosed Bad₁ :=
    isClosed_iUnion_of_finite fun j =>
      isClosed_biUnion_finset fun c _ =>
        isClosed_eq (continuous_fst.comp (continuous_snd.comp ((continuous_scheduleMap A d).iterate j.val)))
          continuous_const
  have hcl₂ : IsClosed Bad₂ :=
    isClosed_iUnion_of_finite fun j₁ => isClosed_iUnion_of_finite fun j₂ =>
      isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun neg => by
        have h1 := continuous_fst.comp (continuous_snd.comp ((continuous_scheduleMap A d).iterate j₁.val))
        have h2 := continuous_fst.comp (continuous_snd.comp ((continuous_scheduleMap A d).iterate j₂.val))
        cases neg
        · exact isClosed_eq h2 h1
        · exact isClosed_eq h2 h1.neg
  have hBad_cl : IsClosed Bad := hcl₁.union hcl₂
  have hnull₁ : scheduleArea d Bad₁ = 0 :=
    measure_iUnion_null fun j => (measure_biUnion_null_iff (Finset.countable_toSet F_all)).mpr fun c _ =>
      scheduleArea_phase_eq_const_zero hA hd j.val c
  have hnull₂ : scheduleArea d Bad₂ = 0 :=
    measure_iUnion_null fun j₁ => measure_iUnion_null fun j₂ =>
      measure_iUnion_null fun hlt => measure_iUnion_null fun neg =>
        scheduleArea_phase_eq_signed_zero hA hd hlt neg
  have hBad_null : scheduleArea d Bad = 0 := measure_union_null hnull₁ hnull₂
  have hdiff_ne : (closure S ∩ Badᶜ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : closure S ⊆ Bad := fun x hx => by
      by_contra hnot; exact Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hx, hnot⟩
    exact hpos.ne' (measure_mono_null hsub hBad_null)
  obtain ⟨x, hx_cl, hx_not⟩ := hdiff_ne
  obtain ⟨z, hz_not, hz_S⟩ := mem_closure_iff.mp hx_cl Badᶜ hBad_cl.isOpen_compl hx_not
  refine ⟨z, hz_S, fun j => ?_, fun j₁ j₂ hne => ?_⟩
  · have hnot_F : ∀ c ∈ F_all, ((scheduleMap A d)^[j.val] z).2.1 ≠ c := fun c hc heq =>
      hz_not (Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion₂.mpr ⟨c, hc, heq⟩⟩))
    refine ⟨fun h => hnot_F _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)) rfl,
      fun h => hnot_F ((scheduleMap A d)^[j.val] z).2.1
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨-((scheduleMap A d)^[j.val] z).2.1, h, neg_neg _⟩))) rfl,
      hnot_F 0 (Finset.mem_union_right _ (by simp)),
      hnot_F (Real.pi : RadianCircle) (Finset.mem_union_right _ (by simp))⟩
  · have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · refine ⟨fun h => hz_not (Or.inr (mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨j₂,
          mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr ⟨false, h.symm⟩⟩⟩⟩)),
        fun h => hz_not (Or.inr (mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨j₂,
          mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr ⟨true,
            by change ((scheduleMap A d)^[j₂.val] z).2.1 = -((scheduleMap A d)^[j₁.val] z).2.1
               rw [h, neg_neg]⟩⟩⟩⟩))⟩
    · refine ⟨fun h => hz_not (Or.inr (mem_iUnion.mpr ⟨j₂, mem_iUnion.mpr ⟨j₁,
          mem_iUnion.mpr ⟨hgt, mem_iUnion.mpr ⟨false, h⟩⟩⟩⟩)),
        fun h => hz_not (Or.inr (mem_iUnion.mpr ⟨j₂, mem_iUnion.mpr ⟨j₁,
          mem_iUnion.mpr ⟨hgt, mem_iUnion.mpr ⟨true, h⟩⟩⟩⟩))⟩

end FourPhaseSelection

end SmallParameterStandardMap.Rigidity.R08
