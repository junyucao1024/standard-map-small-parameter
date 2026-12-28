module

public import SmallParameterStandardMap.Rigidity.R10.Step1a0_LiftHelpers
public import SmallParameterStandardMap.Rigidity.R08.Step4b2a_LiftedSymmetries
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# Track 5 (`R10`, Stage 2, `≤ 600` lines): 2D Analytic Identity Theorem & Component Intertwining

Establishes the real-analytic uniqueness and lifted measure tools for `R10`:
1. `countable_zeros_of_analyticOnNhd_Ioo` & `analyticOnNhd_eq_zero_of_pos_volume`:
   any real-analytic function `f : ℝ × ℝ → ℝ` on a connected open set `W ⊆ ℝ × ℝ` whose zero set
   in `W` has positive 2D Lebesgue measure vanishes identically on `W`.
2. `scheduleArea_image_lift_zero_of_volume_zero`: if `S ⊆ ℝ × ℝ` is a countable union of compact
   sets with `volume S = 0`, then `scheduleArea d ((fun u => (i₀, radianLiftProj u)) '' S) = 0`.
3. `exists_intertwining_component_full`: given `(i₀, j₀, U, P₀, Ψ)` with `AnalyticOnNhd ℝ Ψ U`,
   there is a `scheduleArea d`-null set `NullBad` such that for every `z ∈ P₀ \ NullBad` and every
   return `(n, m)` with `F^n z ∈ P₀` and `Θ (F^n z) = G^m (Θ z)`, whenever `u ∈ U` lifts `z` and
   `v = F_lift^n u - 2π k ∈ U` lifts `F^n z`, the lifted intertwining identity
   `Ψ (F_lift^n x - 2π k) = G_lift^m (Ψ x) - 2π c` holds identically on the entire connected
   component of `U ∩ { x | F_lift^n x - 2π k ∈ U }` containing `u`!
-/
set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open Filter Set MeasureTheory Topology
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

/-! ### 1. 1D and 2D real-analytic identity theorem from positive Lebesgue measure -/

lemma countable_zeros_of_analyticOnNhd_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (hne : ∃ x₀ ∈ Ioo a b, f x₀ ≠ 0) :
    { x ∈ Ioo a b | f x = 0 }.Countable := by
  let Z : Set ℝ := { x ∈ Ioo a b | f x = 0 }
  have hisol : ∀ t ∈ Z, ∃ δ > 0, ∀ s ∈ Z, |s - t| < δ → s = t := fun t ht => by
    have hnot_freq : ¬ ∃ᶠ x in 𝓝[≠] t, f x = 0 := fun hfreq => by
      obtain ⟨x₀, hx₀, hfx₀⟩ := hne
      have hzero := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_Ioo ht.1 hfreq
      exact hfx₀ (hzero hx₀)
    rw [Filter.not_frequently] at hnot_freq
    obtain ⟨V, hV_open, htV, hVU⟩ := mem_nhdsWithin.mp hnot_freq
    obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV_open t htV
    refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
    by_contra hst
    exact hVU ⟨hδV (by rwa [Metric.mem_ball, Real.dist_eq]), hst⟩ hs.2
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

/-- **2D Real-Analytic Identity Theorem from Positive Measure**:
If `f : ℝ × ℝ → ℝ` is real-analytic on a connected open set `W ⊆ ℝ × ℝ` and
`0 < volume { u ∈ W | f u = 0 }`, then `∀ u ∈ W, f u = 0`. -/
theorem analyticOnNhd_eq_zero_of_pos_volume {W : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    (hf : AnalyticOnNhd ℝ f W)
    (hpos : 0 < (volume : Measure (ℝ × ℝ)) { u ∈ W | f u = 0 }) :
    ∀ u ∈ W, f u = 0 := by
  -- Cover `W` by countably many rational open rectangles `Q(r) ⊆ W`
  let RatBox : Set (ℚ × ℚ × ℚ × ℚ) :=
    { r | (r.1 : ℝ) < (r.2.1 : ℝ) ∧ (r.2.2.1 : ℝ) < (r.2.2.2 : ℝ) ∧
          Ioo (r.1 : ℝ) (r.2.1 : ℝ) ×ˢ Ioo (r.2.2.1 : ℝ) (r.2.2.2 : ℝ) ⊆ W }
  have hcov : W ⊆ ⋃ r : RatBox,
      Ioo (r.1.1 : ℝ) (r.1.2.1 : ℝ) ×ˢ Ioo (r.1.2.2.1 : ℝ) (r.1.2.2.2 : ℝ) := by
    intro ⟨x, y⟩ hxy
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open (x, y) hxy
    obtain ⟨a₁, ha₁_gt, ha₁_lt⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨b₁, hb₁_gt, hb₁_lt⟩ := exists_rat_btwn (show x < x + δ by linarith)
    obtain ⟨a₂, ha₂_gt, ha₂_lt⟩ := exists_rat_btwn (show y - δ < y by linarith)
    obtain ⟨b₂, hb₂_gt, hb₂_lt⟩ := exists_rat_btwn (show y < y + δ by linarith)
    have hsub : Ioo (a₁ : ℝ) (b₁ : ℝ) ×ˢ Ioo (a₂ : ℝ) (b₂ : ℝ) ⊆ W := by
      intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    exact mem_iUnion.mpr ⟨⟨(a₁, b₁, a₂, b₂), by linarith, by linarith, hsub⟩,
      ⟨ha₁_lt, hb₁_gt⟩, ⟨ha₂_lt, hb₂_gt⟩⟩
  -- Some rational box `Q ⊆ W` intersects `{ u ∈ W | f u = 0 }` in positive measure
  have hex_box : ∃ r : RatBox,
      0 < (volume : Measure (ℝ × ℝ))
        ({ u ∈ Ioo (r.1.1 : ℝ) (r.1.2.1 : ℝ) ×ˢ Ioo (r.1.2.2.1 : ℝ) (r.1.2.2.2 : ℝ) | f u = 0 }) := by
    by_contra hall
    push Not at hall
    have hsub : { u ∈ W | f u = 0 } ⊆ ⋃ r : RatBox,
        { u ∈ Ioo (r.1.1 : ℝ) (r.1.2.1 : ℝ) ×ˢ Ioo (r.1.2.2.1 : ℝ) (r.1.2.2.2 : ℝ) | f u = 0 } := by
      intro u ⟨huW, hfu⟩
      obtain ⟨r, hr⟩ := mem_iUnion.mp (hcov huW)
      exact mem_iUnion.mpr ⟨r, hr, hfu⟩
    have hnull : (volume : Measure (ℝ × ℝ)) (⋃ r : RatBox,
        { u ∈ Ioo (r.1.1 : ℝ) (r.1.2.1 : ℝ) ×ˢ Ioo (r.1.2.2.1 : ℝ) (r.1.2.2.2 : ℝ) | f u = 0 }) = 0 :=
      measure_iUnion_null fun r => le_antisymm (hall r) bot_le
    exact hpos.ne' (measure_mono_null hsub hnull)
  obtain ⟨⟨⟨a₁, b₁, a₂, b₂⟩, hab₁, hab₂, hQ_sub⟩, hQ_pos⟩ := hex_box
  let Q : Set (ℝ × ℝ) := Ioo (a₁ : ℝ) (b₁ : ℝ) ×ˢ Ioo (a₂ : ℝ) (b₂ : ℝ)
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hQ_cont : ContinuousOn f Q := (hf.mono hQ_sub).continuousOn
  have hZQ_meas : MeasurableSet { u ∈ Q | f u = 0 } := by
    have hopen_nz : IsOpen { u ∈ Q | f u ≠ 0 } := by
      have hsub_open : IsOpen { u : Q | f u.1 ≠ 0 } :=
        isOpen_ne_fun hQ_cont.domRestrict continuous_const
      have heq : { u ∈ Q | f u ≠ 0 } = (Subtype.val : Q → ℝ × ℝ) '' { u : Q | f u.1 ≠ 0 } := by
        ext u; constructor
        · rintro ⟨hu, hfu⟩; exact ⟨⟨u, hu⟩, hfu, rfl⟩
        · rintro ⟨⟨u, hu⟩, hfu, rfl⟩; exact ⟨hu, hfu⟩
      rw [heq]
      exact hQ_open.isOpenMap_subtype_val _ hsub_open
    have hdiff : { u ∈ Q | f u = 0 } = Q \ { u ∈ Q | f u ≠ 0 } := by
      ext u; simp only [Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, hne⟩ => hne h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by_contra fun hne => h2 ⟨h1, hne⟩⟩⟩
    rw [hdiff]
    exact hQ_open.measurableSet.diff hopen_nz.measurableSet
  -- By Tonelli, the set `S_x = { x ∈ Ioo a₁ b₁ | 0 < volume { y ∈ Ioo a₂ b₂ | f (x, y) = 0 } }` has positive volume
  have hprod : (volume : Measure (ℝ × ℝ)) { u ∈ Q | f u = 0 } =
      ∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' { u ∈ Q | f u = 0 }) ∂volume := by
    rw [Measure.volume_eq_prod]; exact Measure.prod_apply hZQ_meas
  let S_x : Set ℝ := { x ∈ Ioo (a₁ : ℝ) (b₁ : ℝ) |
    0 < (volume : Measure ℝ) { y ∈ Ioo (a₂ : ℝ) (b₂ : ℝ) | f (x, y) = 0 } }
  have hSx_pos : 0 < (volume : Measure ℝ) S_x := by
    by_contra h0
    have hSx_null : (volume : Measure ℝ) S_x = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hae : (fun x : ℝ => (volume : Measure ℝ) (Prod.mk x ⁻¹' { u ∈ Q | f u = 0 })) =ᵐ[volume]
        fun _ => 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hSx_null] with x hx
      by_cases hxI : x ∈ Ioo (a₁ : ℝ) (b₁ : ℝ)
      · have hnot : ¬ (0 < (volume : Measure ℝ) { y ∈ Ioo (a₂ : ℝ) (b₂ : ℝ) | f (x, y) = 0 }) :=
          fun hp => hx ⟨hxI, hp⟩
        have hEq : Prod.mk x ⁻¹' { u ∈ Q | f u = 0 } = { y ∈ Ioo (a₂ : ℝ) (b₂ : ℝ) | f (x, y) = 0 } := by
          ext y; simp only [mem_preimage, mem_ofPred_eq, Q, mem_prod, hxI, true_and]
        rw [hEq]; exact le_antisymm (not_lt.mp hnot) bot_le
      · have hEq : Prod.mk x ⁻¹' { u ∈ Q | f u = 0 } = ∅ := by
          ext y; simp only [mem_preimage, mem_ofPred_eq, Q, mem_prod, hxI, false_and, mem_empty_iff_false]
        rw [hEq, measure_empty]
    rw [hprod, lintegral_congr_ae hae, lintegral_zero] at hQ_pos
    exact lt_irrefl _ hQ_pos
  -- For every `x ∈ S_x`, `f (x, y) = 0` for all `y ∈ Ioo a₂ b₂`
  have hfx_zero : ∀ x ∈ S_x, ∀ y ∈ Ioo (a₂ : ℝ) (b₂ : ℝ), f (x, y) = 0 := by
    intro x hx y hy
    have hfp : AnalyticOnNhd ℝ (fun s => f (x, s)) (Ioo (a₂ : ℝ) (b₂ : ℝ)) := fun s hs => by
      have hpair : AnalyticAt ℝ (fun t : ℝ => (x, t)) s := analyticAt_const.prod analyticAt_id
      exact (hf (x, s) (hQ_sub ⟨hx.1, hs⟩)).comp hpair
    by_contra hne
    have hcnt := countable_zeros_of_analyticOnNhd_Ioo hfp ⟨y, hy, hne⟩
    exact hx.2.ne' (hcnt.measure_zero volume)
  -- For every `y ∈ Ioo a₂ b₂`, `f (x, y) = 0` for all `x ∈ Ioo a₁ b₁`
  have hfQ_zero : ∀ u ∈ Q, f u = 0 := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    have hfq : AnalyticOnNhd ℝ (fun s => f (s, y)) (Ioo (a₁ : ℝ) (b₁ : ℝ)) := fun s hs => by
      have hpair : AnalyticAt ℝ (fun t : ℝ => (t, y)) s := analyticAt_id.prod analyticAt_const
      exact AnalyticAt.comp (g := f) (f := fun t : ℝ => (t, y)) (hf (s, y) (hQ_sub ⟨hs, hy⟩)) hpair
    by_contra hne
    have hcnt := countable_zeros_of_analyticOnNhd_Ioo hfq ⟨x, hx, hne⟩
    have hsub : S_x ⊆ { s ∈ Ioo (a₁ : ℝ) (b₁ : ℝ) | f (s, y) = 0 } :=
      fun s hs => ⟨hs.1, hfx_zero s hs y hy⟩
    exact hSx_pos.ne' (measure_mono_null hsub (hcnt.measure_zero volume))
  -- Therefore `f` vanishes on the open nonempty neighborhood `Q ⊆ W`, hence identically on `W`!
  dsimp only at hab₁ hab₂
  let u₀ : ℝ × ℝ := (((a₁ : ℝ) + (b₁ : ℝ)) / 2, ((a₂ : ℝ) + (b₂ : ℝ)) / 2)
  have hu₀_Q : u₀ ∈ Q := ⟨⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩,
    ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩⟩
  have hev : f =ᶠ[𝓝 u₀] 0 := by
    filter_upwards [hQ_open.mem_nhds hu₀_Q] with u hu
    exact hfQ_zero u hu
  exact fun u hu => hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW_conn (hQ_sub hu₀_Q) hev hu

/-! ### 2. Lifted null-set projection to `scheduleArea d` -/

lemma scheduleArea_image_lift_zero_of_compact_volume_zero {d : SineSchedule}
    (i₀ : Fin d.period) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hvol : (volume : Measure (ℝ × ℝ)) K = 0) :
    scheduleArea d ((fun u => (i₀, radianLiftProj u)) '' K) = 0 := by
  have hproj_cont : Continuous radianLiftProj :=
    (AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_fst |>.prodMk
      ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd)
  have hKimg_comp : IsCompact (radianLiftProj '' K) := hK.image hproj_cont
  have hE_comp : IsCompact ((fun u => (i₀, radianLiftProj u)) '' K) :=
    hK.image (continuous_const.prodMk hproj_cont)
  have hrad0 : radianArea (radianLiftProj '' K) = 0 := by
    rw [R23.radianArea_eq_zero_iff_volume_lift hKimg_comp.isClosed.measurableSet]
    have hsub : R23.torusCanonLift '' (radianLiftProj '' K) ⊆
        ⋃ k : ℤ × ℤ, (fun u : ℝ × ℝ => u + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))) '' K := by
      rintro w ⟨x, ⟨u, huK, rfl⟩, rfl⟩
      have hproj_eq : radianLiftProj (R23.torusCanonLift (radianLiftProj u)) = radianLiftProj u :=
        R23.radianLiftProj_torusCanonLift (radianLiftProj u)
      have h1 := congrArg Prod.fst hproj_eq; have h2 := congrArg Prod.snd hproj_eq
      dsimp only [radianLiftProj] at h1 h2
      rw [QuotientAddGroup.eq] at h1 h2
      obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
      simp only [zsmul_eq_mul] at hk₁ hk₂
      refine mem_iUnion.mpr ⟨(-k₁, -k₂), u, huK, ?_⟩
      dsimp only [radianLiftProj]
      ext
      · simp only [Prod.fst_add, Int.cast_neg]; linarith
      · simp only [Prod.snd_add, Int.cast_neg]; linarith
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    have htrans : (volume : Measure (ℝ × ℝ))
        ((fun u : ℝ × ℝ => u + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))) '' K) =
        (volume : Measure (ℝ × ℝ)) K := by
      rw [show (fun u : ℝ × ℝ => u + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))) '' K =
          (fun u : ℝ × ℝ => u + (-(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)))) ⁻¹' K by
        ext w; simp only [mem_image, mem_preimage]; constructor
        · rintro ⟨u, hu, rfl⟩
          have hcancel : u + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)) +
              -(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)) = u := by abel
          rwa [hcancel]
        · intro hw; exact ⟨w + -(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)), hw, by abel⟩]
      exact measure_preimage_add_right volume _ K
    rw [htrans, hvol]
  refine scheduleArea_zero_of_fiber_null hE_comp.isClosed fun i => ?_
  by_cases hi : i = i₀
  · subst hi
    refine measure_mono_null (fun x hx => ?_) hrad0
    obtain ⟨u, huK, heq⟩ := hx
    exact ⟨u, huK, congrArg Prod.snd heq⟩
  · have hemp : { x : RadianTorus | (i, x) ∈ (fun u => (i₀, radianLiftProj u)) '' K } = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨u, _, heq⟩; exact hi (congrArg Prod.fst heq).symm
    rw [hemp, measure_empty]

lemma scheduleArea_image_lift_zero_of_closedIn_open_volume_zero {d : SineSchedule}
    (i₀ : Fin d.period) {W S : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hS_sub : S ⊆ W) (hS_cl : IsClosed { u : W | u.1 ∈ S })
    (hvol : (volume : Measure (ℝ × ℝ)) S = 0) :
    scheduleArea d ((fun u => (i₀, radianLiftProj u)) '' S) = 0 := by
  -- Cover `W` by countably many compact closed balls `closedBall (q₁, q₂) (1 / (m + 1)) ⊆ W`
  let GoodBall : Set ((ℚ × ℚ) × ℕ) :=
    { p | Metric.closedBall ((p.1.1 : ℝ), (p.1.2 : ℝ)) (1 / ((p.2 : ℝ) + 1)) ⊆ W }
  have hcov : W ⊆ ⋃ p : GoodBall,
      Metric.closedBall ((p.1.1.1 : ℝ), (p.1.1.2 : ℝ)) (1 / ((p.1.2 : ℝ) + 1)) := by
    intro u huW
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW u huW
    obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ)
    have hr_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hr_lt : 1 / ((m : ℝ) + 1) < δ / 4 := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by norm_num : (0 : ℝ) < 4)]
      have h1 : 4 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
      nlinarith
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show u.1 - 1 / ((m : ℝ) + 1) < u.1 by linarith)
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show u.2 - 1 / ((m : ℝ) + 1) < u.2 by linarith)
    have hdist_uq : dist u ((q₁ : ℝ), (q₂ : ℝ)) < 1 / ((m : ℝ) + 1) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hsubW : Metric.closedBall ((q₁ : ℝ), (q₂ : ℝ)) (1 / ((m : ℝ) + 1)) ⊆ W := fun v hv => by
      refine hball ?_
      rw [Metric.mem_ball]
      have htri := dist_triangle v ((q₁ : ℝ), (q₂ : ℝ)) u
      rw [Metric.mem_closedBall] at hv
      rw [dist_comm u ((q₁ : ℝ), (q₂ : ℝ))] at hdist_uq
      linarith
    exact mem_iUnion.mpr ⟨⟨((q₁, q₂), m), hsubW⟩, Metric.mem_closedBall.mpr hdist_uq.le⟩
  have hS_eq : S = ⋃ p : GoodBall,
      (Metric.closedBall ((p.1.1.1 : ℝ), (p.1.1.2 : ℝ)) (1 / ((p.1.2 : ℝ) + 1)) ∩ S) := by
    ext u; constructor
    · intro huS
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hcov (hS_sub huS))
      exact mem_iUnion.mpr ⟨p, hp, huS⟩
    · intro hu; obtain ⟨p, _, huS⟩ := mem_iUnion.mp hu; exact huS
  rw [hS_eq, image_iUnion]
  refine measure_iUnion_null fun p => ?_
  let B := Metric.closedBall ((p.1.1.1 : ℝ), (p.1.1.2 : ℝ)) (1 / ((p.1.2 : ℝ) + 1))
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hBS_cl : IsClosed (B ∩ S) := by
    have hpre : (Subtype.val : W → ℝ × ℝ) ⁻¹' B ∩ { u : W | u.1 ∈ S } =
        (Subtype.val : W → ℝ × ℝ) ⁻¹' (B ∩ S) := rfl
    have hcl_sub : IsClosed ((Subtype.val : W → ℝ × ℝ) ⁻¹' (B ∩ S)) :=
      (Metric.isClosed_closedBall.preimage continuous_subtypeVal).inter hS_cl
    have hcomp_W : IsCompact ((Subtype.val : W → ℝ × ℝ) ⁻¹' B) := by
      have himg : (Subtype.val : W → ℝ × ℝ) '' ((Subtype.val : W → ℝ × ℝ) ⁻¹' B) = B :=
        image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact p.2)
      exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr (by rw [himg]; exact hB_comp)
    have hcomp_BS : IsCompact ((Subtype.val : W → ℝ × ℝ) ⁻¹' (B ∩ S)) :=
      hcomp_W.of_isClosed_subset hcl_sub (preimage_mono inter_subset_left)
    have himg2 : (Subtype.val : W → ℝ × ℝ) '' ((Subtype.val : W → ℝ × ℝ) ⁻¹' (B ∩ S)) = B ∩ S :=
      image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact inter_subset_left.trans p.2)
    rw [← himg2]
    exact (hcomp_BS.image continuous_subtypeVal).isClosed
  have hBS_comp : IsCompact (B ∩ S) := hB_comp.of_isClosed_subset hBS_cl inter_subset_left
  exact scheduleArea_image_lift_zero_of_compact_volume_zero i₀ hBS_comp
    (measure_mono_null inter_subset_right hvol)

/-! ### 3. Full-measure connected-component intertwining extraction for `R10` -/

/-- Given `AnalyticOnNhd ℝ Ψ U` on open `U ⊆ ℝ × ℝ`, there exists a `scheduleArea d`-null set
`NullBad` such that for every `n, m : ℕ`, deck shifts `k_q, k_p, c_q, c_p : ℤ`, and every
`u ∈ U` with `F_lift^n u - (2π k_q, 2π k_p) ∈ U`:
if `(i₀, radianLiftProj u) ∉ NullBad` and
`Ψ (F_lift^n u - (2π k_q, 2π k_p)) = G_lift^m (Ψ u) - (2π c_q, 2π c_p)`,
then that equality holds IDENTICALLY on the entire connected component of
`U ∩ { x | F_lift^n x - (2π k_q, 2π k_p) ∈ U }` containing `u`! -/
theorem exists_nullBad_intertwining_components
    {d d' : SineSchedule} {A B : ℝ} {i₀ : Fin d.period} {j₀ : Fin d'.period}
    {U : Set (ℝ × ℝ)} {Ψ : ℝ × ℝ → ℝ × ℝ}
    (hU_open : IsOpen U) (hΨ_an : AnalyticOnNhd ℝ Ψ U) :
    ∃ NullBad : Set (Fin d.period × RadianTorus),
      scheduleArea d NullBad = 0 ∧
      ∀ (n m : ℕ) (k_q k_p c_q c_p : ℤ) (u : ℝ × ℝ),
        let O : Set (ℝ × ℝ) :=
          U ∩ { x | scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p) ∈ U }
        u ∈ O →
        (i₀, radianLiftProj u) ∉ NullBad →
        Ψ (scheduleLiftIter A d i₀.val n u - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) =
          scheduleLiftIter B d' j₀.val m (Ψ u) - (2 * Real.pi * c_q, 2 * Real.pi * c_p) →
        ∀ x ∈ connectedComponentIn O u,
          Ψ (scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) =
            scheduleLiftIter B d' j₀.val m (Ψ x) - (2 * Real.pi * c_q, 2 * Real.pi * c_p) := by
  classical
  let O_of (n : ℕ) (k_q k_p : ℤ) : Set (ℝ × ℝ) :=
    U ∩ { x | scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p) ∈ U }
  have hO_open : ∀ n k_q k_p, IsOpen (O_of n k_q k_p) := fun n k_q k_p =>
    hU_open.inter (hU_open.preimage
      ((continuous_iff_continuousAt.mpr fun x => (scheduleLiftIter_analyticAt_all A d i₀.val n x).continuousAt).sub
        continuous_const))
  let D_of (n m : ℕ) (k_q k_p c_q c_p : ℤ) (x : ℝ × ℝ) : ℝ × ℝ :=
    Ψ (scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) -
      (scheduleLiftIter B d' j₀.val m (Ψ x) - (2 * Real.pi * c_q, 2 * Real.pi * c_p))
  have hD_an : ∀ n m k_q k_p c_q c_p, AnalyticOnNhd ℝ (D_of n m k_q k_p c_q c_p) (O_of n k_q k_p) := by
    intro n m k_q k_p c_q c_p x hx
    have hF : AnalyticAt ℝ (fun y => scheduleLiftIter A d i₀.val n y - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) x :=
      (scheduleLiftIter_analyticAt_all A d i₀.val n x).sub analyticAt_const
    have hL : AnalyticAt ℝ (fun y => Ψ (scheduleLiftIter A d i₀.val n y - (2 * Real.pi * k_q, 2 * Real.pi * k_p))) x :=
      AnalyticAt.comp (g := Ψ)
        (f := fun y => scheduleLiftIter A d i₀.val n y - (2 * Real.pi * k_q, 2 * Real.pi * k_p))
        (hΨ_an (scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) hx.2) hF
    have hR : AnalyticAt ℝ (fun y => scheduleLiftIter B d' j₀.val m (Ψ y) - (2 * Real.pi * c_q, 2 * Real.pi * c_p)) x :=
      ((scheduleLiftIter_analyticAt_all B d' j₀.val m (Ψ x)).comp (hΨ_an x hx.1)).sub analyticAt_const
    exact hL.sub hR
  -- Index bad zero sets over countable tuples `(n, m, k_q, k_p, c_q, c_p, r_q, r_p)`
  let Idx := ℕ × ℕ × ℤ × ℤ × ℤ × ℤ × ℚ × ℚ
  let piece (idx : Idx) : Set (Fin d.period × RadianTorus) :=
    let n := idx.1
    let m := idx.2.1
    let k_q := idx.2.2.1
    let k_p := idx.2.2.2.1
    let c_q := idx.2.2.2.2.1
    let c_p := idx.2.2.2.2.2.1
    let r : ℝ × ℝ := ((idx.2.2.2.2.2.2.1 : ℝ), (idx.2.2.2.2.2.2.2 : ℝ))
    let W := connectedComponentIn (O_of n k_q k_p) r
    if ∃ x ∈ W, D_of n m k_q k_p c_q c_p x ≠ 0 then
      (fun u => (i₀, radianLiftProj u)) '' { u ∈ W | D_of n m k_q k_p c_q c_p u = 0 }
    else ∅
  refine ⟨⋃ idx : Idx, piece idx, ?_, ?_⟩
  · refine measure_iUnion_null fun idx => ?_
    dsimp only [piece]
    split_ifs with hne
    · set n := idx.1; set m := idx.2.1
      set k_q := idx.2.2.1; set k_p := idx.2.2.2.1
      set c_q := idx.2.2.2.2.1; set c_p := idx.2.2.2.2.2.1
      set r : ℝ × ℝ := ((idx.2.2.2.2.2.2.1 : ℝ), (idx.2.2.2.2.2.2.2 : ℝ))
      set W := connectedComponentIn (O_of n k_q k_p) r
      have hW_open : IsOpen W := (hO_open n k_q k_p).connectedComponentIn
      have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
      have hW_sub : W ⊆ O_of n k_q k_p := connectedComponentIn_subset _ _
      have hD_W : AnalyticOnNhd ℝ (D_of n m k_q k_p c_q c_p) W :=
        (hD_an n m k_q k_p c_q c_p).mono hW_sub
      have hvol0 : (volume : Measure (ℝ × ℝ)) { u ∈ W | D_of n m k_q k_p c_q c_p u = 0 } = 0 := by
        obtain ⟨x₀, hx₀W, hx₀_ne⟩ := hne
        have hcomp_ne : (D_of n m k_q k_p c_q c_p x₀).1 ≠ 0 ∨ (D_of n m k_q k_p c_q c_p x₀).2 ≠ 0 := by
          by_contra hboth; push Not at hboth
          exact hx₀_ne (Prod.ext hboth.1 hboth.2)
        rcases hcomp_ne with h1 | h2
        · have hf1 : AnalyticOnNhd ℝ (fun u => (D_of n m k_q k_p c_q c_p u).1) W :=
            fun u hu => analyticAt_fst.comp (hD_W u hu)
          have hv1 : (volume : Measure (ℝ × ℝ)) { u ∈ W | (D_of n m k_q k_p c_q c_p u).1 = 0 } = 0 := by
            by_contra hpos
            have h0 := analyticOnNhd_eq_zero_of_pos_volume hW_open hW_conn hf1
              (pos_iff_ne_zero.mpr hpos) x₀ hx₀W
            exact h1 h0
          exact measure_mono_null (s := { u ∈ W | D_of n m k_q k_p c_q c_p u = 0 })
            (t := { u ∈ W | (D_of n m k_q k_p c_q c_p u).1 = 0 })
            (fun u hu => ⟨hu.1, congrArg Prod.fst hu.2⟩) hv1
        · have hf2 : AnalyticOnNhd ℝ (fun u => (D_of n m k_q k_p c_q c_p u).2) W :=
            fun u hu => analyticAt_snd.comp (hD_W u hu)
          have hv2 : (volume : Measure (ℝ × ℝ)) { u ∈ W | (D_of n m k_q k_p c_q c_p u).2 = 0 } = 0 := by
            by_contra hpos
            have h0 := analyticOnNhd_eq_zero_of_pos_volume hW_open hW_conn hf2
              (pos_iff_ne_zero.mpr hpos) x₀ hx₀W
            exact h2 h0
          exact measure_mono_null (s := { u ∈ W | D_of n m k_q k_p c_q c_p u = 0 })
            (t := { u ∈ W | (D_of n m k_q k_p c_q c_p u).2 = 0 })
            (fun u hu => ⟨hu.1, congrArg Prod.snd hu.2⟩) hv2
      have hcl : IsClosed { u : W | u.1 ∈ { v ∈ W | D_of n m k_q k_p c_q c_p v = 0 } } := by
        have heq : { u : W | u.1 ∈ { v ∈ W | D_of n m k_q k_p c_q c_p v = 0 } } =
            { u : W | D_of n m k_q k_p c_q c_p u.1 = 0 } := by ext u; simp
        rw [heq]
        exact isClosed_eq hD_W.continuousOn.domRestrict continuous_const
      exact scheduleArea_image_lift_zero_of_closedIn_open_volume_zero i₀ hW_open
        (fun _ h => h.1) hcl hvol0
    · exact measure_empty
  · intro n m k_q k_p c_q c_p u O huO hu_not heq x hxW
    have hW_open : IsOpen (connectedComponentIn O u) := (hO_open n k_q k_p).connectedComponentIn
    have hu_in : u ∈ connectedComponentIn O u := mem_connectedComponentIn huO
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open u hu_in
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show u.1 - δ < u.1 by linarith)
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show u.2 - δ < u.2 by linarith)
    have hr_in : ((q₁ : ℝ), (q₂ : ℝ)) ∈ connectedComponentIn O u := by
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hW_eq : connectedComponentIn (O_of n k_q k_p) ((q₁ : ℝ), (q₂ : ℝ)) = connectedComponentIn O u :=
      (connectedComponentIn_eq hr_in).symm
    by_contra hne_x
    have hne : ∃ y ∈ connectedComponentIn (O_of n k_q k_p) ((q₁ : ℝ), (q₂ : ℝ)),
        D_of n m k_q k_p c_q c_p y ≠ 0 :=
      ⟨x, hW_eq.symm ▸ hxW, sub_ne_zero.mpr hne_x⟩
    let idx : Idx := (n, m, k_q, k_p, c_q, c_p, q₁, q₂)
    apply hu_not
    refine mem_iUnion.mpr ⟨idx, ?_⟩
    dsimp only [piece, idx]
    rw [ite_eq_left hne]
    exact ⟨u, ⟨hW_eq.symm ▸ hu_in, sub_eq_zero.mpr heq⟩, rfl⟩

end SmallParameterStandardMap.Rigidity.R10
