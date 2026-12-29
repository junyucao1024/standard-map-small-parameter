module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b2a1b_CollarConfinement
public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2a2_SectionEmbArea

@[expose] public section

/-!
# `R02` Stage 5b2a2: Coordinate Measure Preservation, Full-Measure Good Set `G_coord`, and Area Law

Builds on `Step5b2a1b_CollarConfinement` and `Step4a2a2_SectionEmbArea` to prove:
1. Measure preservation of `x ↦ Int.fract (x + c)` and `x ↦ Int.fract (-x + c)` on `volume.restrict (Ico 0 1)`,
   and via Fubini, measure preservation of `coordDelay`, `coordDelayInv`, and `coordRev` on `coordMeas`.
2. Measure preservation of `coordKick` on `Bool × Ico 0 1 × { |h w| < 2 C }` by partitioning into
   integer phase cells `⌊(W_i p).1⌋ = m` and applying `lintegral_abs_det_fderiv_eq_addHaar_image`
   with `det DW_i = 1`.
3. `collar_goodSet_and_measure_pointwise`: constructs the full-measure two-sided `coordReturn`-
   and `coordRev`-invariant regular set `G_coord ⊆ A_coord`, proves `MeasurePreserving` of
   `coordReturn` and `coordRev` on `coordMeas.restrict A_coord`, and proves the coordinate area law
   `|(coordMeas A_coord).toReal - 4 * C / h| ≤ 12 * C`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Coordinate product measure and circle-translation / reflection measure preservation -/

/-- Two-sheet coordinate Lebesgue measure `Measure.count × volume` on `Bool × ℝ × ℝ`. -/
noncomputable def coordMeas : Measure (Bool × ℝ × ℝ) := Measure.count.prod volume

lemma coordMeas_apply {S : Set (Bool × ℝ × ℝ)} (hS : MeasurableSet S) :
    coordMeas S = volume (Prod.mk true ⁻¹' S) + volume (Prod.mk false ⁻¹' S) := by
  rw [coordMeas, Measure.prod_apply hS, lintegral_count, tsum_bool, add_comm]

private lemma volume_preimage_fract_add (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    volume ((fun x : ℝ => Int.fract (x + c)) ⁻¹' S ∩ Ico (0 : ℝ) 1) = volume (S ∩ Ico (0 : ℝ) 1) := by
  let q : ℝ → SmallParameterStandardMap.Circle := fun x => (x : SmallParameterStandardMap.Circle)
  let rep : SmallParameterStandardMap.Circle → ℝ := fun y => (AddCircle.equivIco (1 : ℝ) (0 : ℝ) y).val
  have hmp_q : MeasurePreserving q (volume.restrict (Ico (0 : ℝ) 1)) volume := by
    have hp := AddCircle.measurePreserving_mk (1 : ℝ) 0
    simp only [zero_add] at hp; rwa [← restrict_Ico_eq_restrict_Ioc] at hp
  have hmp_tr : MeasurePreserving (fun y : SmallParameterStandardMap.Circle => y + (c : SmallParameterStandardMap.Circle)) volume volume :=
    measurePreserving_add_right volume (c : SmallParameterStandardMap.Circle)
  have hrep_meas : Measurable rep :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) (0 : ℝ)).measurable
  have hrep_q : ∀ x : ℝ, rep (q x) = Int.fract x := fun x => by
    dsimp [rep, q]; rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one]
  have hS'_meas : MeasurableSet (rep ⁻¹' S) := hrep_meas hS
  have h1 := hmp_q.measure_preimage hS'_meas.nullMeasurableSet
  have h2 := (hmp_tr.comp hmp_q).measure_preimage hS'_meas.nullMeasurableSet
  rw [Measure.restrict_apply (hmp_q.measurable hS'_meas)] at h1
  rw [Measure.restrict_apply ((hmp_tr.comp hmp_q).measurable hS'_meas)] at h2
  have hpre1 : q ⁻¹' (rep ⁻¹' S) ∩ Ico (0 : ℝ) 1 = S ∩ Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_inter_iff, mem_preimage, hrep_q]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by rwa [Int.fract_eq_self.mpr h2] at h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨by rwa [Int.fract_eq_self.mpr h2], h2⟩⟩
  have hpre2 : ((fun y : SmallParameterStandardMap.Circle => y + (c : SmallParameterStandardMap.Circle)) ∘ q) ⁻¹' (rep ⁻¹' S) ∩ Ico (0 : ℝ) 1 =
      (fun x : ℝ => Int.fract (x + c)) ⁻¹' S ∩ Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
    have hadd : q x + (c : SmallParameterStandardMap.Circle) = q (x + c) := by simp [q]
    rw [hadd, hrep_q]
  rw [hpre1] at h1; rw [hpre2] at h2; exact h2.trans h1.symm

private lemma volume_preimage_fract_neg_add (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    volume ((fun x : ℝ => Int.fract (-x + c)) ⁻¹' S ∩ Ico (0 : ℝ) 1) = volume (S ∩ Ico (0 : ℝ) 1) := by
  let T : Set ℝ := (fun x : ℝ => Int.fract (x + c)) ⁻¹' S
  have hT_meas : MeasurableSet T := hS.preimage (measurable_fract.comp (measurable_id.add measurable_const))
  have hT_per : ∀ x : ℝ, x + 1 ∈ T ↔ x ∈ T := fun x => by
    simp only [T, mem_preimage]
    have : x + 1 + c = x + c + (1 : ℤ) := by push_cast; ring
    rw [this, Int.fract_add_intCast]
  have h1 : (fun x : ℝ => Int.fract (-x + c)) ⁻¹' S ∩ Ico (0 : ℝ) 1 =
      Neg.neg ⁻¹' (T ∩ Ioc (-1 : ℝ) 0) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Ioc, T]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have h2 : T ∩ Ioc (-1 : ℝ) 0 = (fun x : ℝ => x + 1) ⁻¹' (T ∩ Ioc (0 : ℝ) 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioc, hT_per]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have h3 : volume (T ∩ Ioc (0 : ℝ) 1) = volume (T ∩ Ico (0 : ℝ) 1) := by
    rw [← Measure.restrict_apply hT_meas, ← Measure.restrict_apply hT_meas, restrict_Ico_eq_restrict_Ioc]
  rw [h1, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage (hT_meas.inter measurableSet_Ioc).nullMeasurableSet,
    h2, measure_preimage_add_right, h3]
  exact volume_preimage_fract_add c hS

/-- Fubini measure-preservation for any fiberwise circle-shift or reflection with sheet swap on `w ≤ 0`. -/
private lemma coordMeas_preimage_fiber_shift {P : Bool → ℝ → ℝ} (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hP_meas : ∀ i, Measurable (P i)) :
    let F : Bool × ℝ × ℝ → Bool × ℝ × ℝ := fun p =>
      (if 0 < p.2.2 then p.1 else !p.1, Int.fract (sgn * p.2.1 + P p.1 p.2.2), p.2.2)
    ∀ {S : Set (Bool × ℝ × ℝ)}, MeasurableSet S →
      coordMeas (F ⁻¹' S ∩ (univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ univ))) =
        coordMeas (S ∩ (univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ univ))) := by
  intro F S hS
  have hsh_meas : ∀ i : Bool, Measurable (fun q : ℝ × ℝ => if 0 < q.2 then i else !i) := fun i =>
    Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet measurable_const measurable_const
  have hF_meas : Measurable F := measurable_bool_prod
    ((hsh_meas true).prodMk ((measurable_fract.comp ((measurable_const.mul measurable_fst).add ((hP_meas true).comp measurable_snd))).prodMk measurable_snd))
    ((hsh_meas false).prodMk ((measurable_fract.comp ((measurable_const.mul measurable_fst).add ((hP_meas false).comp measurable_snd))).prodMk measurable_snd))
  let dom : Set (Bool × ℝ × ℝ) := univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ univ)
  have hdom : MeasurableSet dom := MeasurableSet.univ.prod (measurableSet_Ico.prod MeasurableSet.univ)
  rw [coordMeas_apply ((hF_meas hS).inter hdom), coordMeas_apply (hS.inter hdom)]
  have hsheet_int : ∀ i : Bool,
      volume (Prod.mk i ⁻¹' (F ⁻¹' S ∩ dom)) =
        ∫⁻ w : ℝ, volume ({ x : ℝ | (if 0 < w then i else !i, x, w) ∈ S } ∩ Ico (0 : ℝ) 1) := fun i => by
    have hm : MeasurableSet (Prod.mk i ⁻¹' (F ⁻¹' S ∩ dom)) :=
      ((hF_meas hS).inter hdom).preimage (measurable_const.prodMk measurable_id)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
    refine lintegral_congr fun w => ?_
    let Sw : Set ℝ := { x : ℝ | (if 0 < w then i else !i, x, w) ∈ S }
    have hSw_meas : MeasurableSet Sw :=
      hS.preimage (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hsec : (Prod.mk · w) ⁻¹' (Prod.mk i ⁻¹' (F ⁻¹' S ∩ dom)) =
        (fun x : ℝ => Int.fract (sgn * x + P i w)) ⁻¹' Sw ∩ Ico (0 : ℝ) 1 := by
      ext x; simp [Sw, F, dom]
    rw [hsec]
    rcases hsgn with rfl | rfl
    · simpa [one_mul] using volume_preimage_fract_add (P i w) hSw_meas
    · simpa [neg_one_mul] using volume_preimage_fract_neg_add (P i w) hSw_meas
  have hrhs_int : ∀ i : Bool,
      volume (Prod.mk i ⁻¹' (S ∩ dom)) =
        ∫⁻ w : ℝ, volume ({ x : ℝ | (i, x, w) ∈ S } ∩ Ico (0 : ℝ) 1) := fun i => by
    have hm : MeasurableSet (Prod.mk i ⁻¹' (S ∩ dom)) :=
      (hS.inter hdom).preimage (measurable_const.prodMk measurable_id)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
    refine lintegral_congr fun w => ?_; congr 1; ext x; simp [dom]
  rw [hsheet_int true, hsheet_int false, hrhs_int true, hrhs_int false]
  have hmeas_fib : ∀ i : Bool, Measurable (fun w : ℝ => volume ({ x : ℝ | (i, x, w) ∈ S } ∩ Ico (0 : ℝ) 1)) := fun i => by
    have hm : MeasurableSet (Prod.mk i ⁻¹' (S ∩ dom)) :=
      (hS.inter hdom).preimage (measurable_const.prodMk measurable_id)
    have h1 := measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hm
    have heq : (fun w : ℝ => volume ((Prod.mk · w) ⁻¹' (Prod.mk i ⁻¹' (S ∩ dom)))) =
        fun w : ℝ => volume ({ x : ℝ | (i, x, w) ∈ S } ∩ Ico (0 : ℝ) 1) := funext fun w => by
      congr 1; ext x; simp [dom]
    rwa [heq] at h1
  have hmeas_sw : ∀ i : Bool, Measurable (fun w : ℝ => volume ({ x : ℝ | (if 0 < w then i else !i, x, w) ∈ S } ∩ Ico (0 : ℝ) 1)) := fun i => by
    have heq : (fun w : ℝ => volume ({ x : ℝ | (if 0 < w then i else !i, x, w) ∈ S } ∩ Ico (0 : ℝ) 1)) =
        fun w => if 0 < w then volume ({ x : ℝ | (i, x, w) ∈ S } ∩ Ico (0 : ℝ) 1)
          else volume ({ x : ℝ | (!i, x, w) ∈ S } ∩ Ico (0 : ℝ) 1) := funext fun w => by split_ifs <;> rfl
    rw [heq]; exact Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet (hmeas_fib i) (hmeas_fib (!i))
  rw [← lintegral_add_left (hmeas_sw true), ← lintegral_add_left (hmeas_fib true)]
  refine lintegral_congr fun w => ?_
  by_cases hw : 0 < w
  · simp [hw]
  · simp [hw, add_comm]

/-! ## 2. Exact Lebesgue volume preservation of `coordKick` -/

/-- Sheet-level volume preservation of `(x, w) ↦ (Int.fract (W_i(x, w)).1.re, (W_i(x, w)).2.re)`
on measurable subsets `E ⊆ Ico 0 1 × { |h w| < 2 C }`. -/
private lemma volume_image_coordKick_sheet {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ} {i : Bool}
    {W_inv : ℂ × ℂ → ℂ × ℂ}
    (hW_diff : ∀ p : ℂ × ℂ, |p.1.im| ≤ 1 → ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ 2 * C →
      DifferentiableAt ℂ (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p ∧
      (jacMat (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p).det = 1 ∧
      W_inv (kickMap pack ρ₂_s loc K (sheetSign i) b_k p) = p)
    (hW_real : ∀ x w : ℝ, |Splitting.R01.hSaddle K * w| < 2 * C →
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.im = 0)
    {E : Set (ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ { q : ℝ × ℝ | q.1 ∈ Ico (0 : ℝ) 1 ∧ |Splitting.R01.hSaddle K * q.2| < 2 * C }) :
    let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
    let f : ℝ × ℝ → ℝ × ℝ := fun q => (Int.fract (W ((q.1 : ℂ), (q.2 : ℂ))).1.re, (W ((q.1 : ℂ), (q.2 : ℂ))).2.re)
    volume (f '' E) = volume E := by
  set h := Splitting.R01.hSaddle K
  set W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
  let WR : ℝ × ℝ → ℝ × ℝ := fun q => ((W ((q.1 : ℂ), (q.2 : ℂ))).1.re, (W ((q.1 : ℂ), (q.2 : ℂ))).2.re)
  let f : ℝ × ℝ → ℝ × ℝ := fun q => (Int.fract (WR q).1, (WR q).2)
  let U : Set (ℝ × ℝ) := { q : ℝ × ℝ | |h * q.2| < 2 * C }
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const
  have hWR_fd : ∀ q ∈ U,
      let J := jacMat W ((q.1 : ℂ), (q.2 : ℂ))
      let M : Matrix (Fin 2) (Fin 2) ℝ := !![(J 0 0).re, (J 0 1).re; (J 1 0).re, (J 1 1).re]
      HasFDerivAt WR (realProdMatCLM M) q ∧ (realProdMatCLM M).det = 1 := fun q hq => by
    have hd := hW_diff ((q.1 : ℂ), (q.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq.le)
    have hev : ∀ᶠ r : ℝ × ℝ in 𝓝 q, (W ((r.1 : ℂ), (r.2 : ℂ))).1.im = 0 ∧ (W ((r.1 : ℂ), (r.2 : ℂ))).2.im = 0 := by
      filter_upwards [hU_open.mem_nhds hq] with r hr; exact hW_real r.1 r.2 hr
    have hre := hasFDerivAt_realPart_of_holo hd.1 hev
    refine ⟨hre.1, ?_⟩
    rw [realProdMatCLM_det, hre.2.2, hd.2.1]; simp
  have hWR_cont : ContinuousOn WR U := fun q hq => (hWR_fd q hq).1.continuousAt.continuousWithinAt
  have hWR_inj : InjOn WR U := fun a ha b hb hab => by
    have hra := hW_real a.1 a.2 ha; have hrb := hW_real b.1 b.2 hb
    have hWa : W ((a.1 : ℂ), (a.2 : ℂ)) = W ((b.1 : ℂ), (b.2 : ℂ)) :=
      Prod.ext (Complex.ext (congrArg Prod.fst hab) (by rw [hra.1, hrb.1]))
        (Complex.ext (congrArg Prod.snd hab) (by rw [hra.2, hrb.2]))
    have h1 := (hW_diff ((a.1 : ℂ), (a.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact ha.le)).2.2
    have h2 := (hW_diff ((b.1 : ℂ), (b.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hb.le)).2.2
    have h3 := congrArg W_inv hWa; rw [h1, h2] at h3
    exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst h3)) (Complex.ofReal_injective (congrArg Prod.snd h3))
  have hWR_per : ∀ (q : ℝ × ℝ) (m : ℤ), WR (q.1 + (m : ℝ), q.2) = ((WR q).1 + (m : ℝ), (WR q).2) := fun q m => by
    dsimp [WR, W]; rw [Complex.ofReal_add, Complex.ofReal_intCast,
      kickMap_add_int pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ)) m]; simp
  let Em : ℤ → Set (ℝ × ℝ) := fun m => E ∩ { q | ⌊(WR q).1⌋ = m }
  have hEm_meas : ∀ m : ℤ, MeasurableSet (Em m) := fun m => by
    have hWR_m : Measurable (fun q : ℝ × ℝ => if q ∈ U then (WR q).1 else 0) :=
      measurable_ite_of_continuousOn_open hU_open (continuous_fst.comp_continuousOn hWR_cont) measurable_const
    have hfl_m : MeasurableSet { q : ℝ × ℝ | ⌊if q ∈ U then (WR q).1 else 0⌋ = m } :=
      (measurableSet_singleton m).preimage (Int.measurable_floor.comp hWR_m)
    have heq : Em m = E ∩ { q : ℝ × ℝ | ⌊if q ∈ U then (WR q).1 else 0⌋ = m } := by
      ext q; constructor
      · rintro ⟨hqE, hqm⟩; refine ⟨hqE, ?_⟩
        have hqU : q ∈ U := (hE_sub hqE).2
        change ⌊if q ∈ U then (WR q).1 else 0⌋ = m
        rw [ite_eq_left_iff.mpr fun hn => (hn hqU).elim]; exact hqm
      · rintro ⟨hqE, hqm⟩; refine ⟨hqE, ?_⟩
        have hqU : q ∈ U := (hE_sub hqE).2
        change ⌊if q ∈ U then (WR q).1 else 0⌋ = m at hqm
        rw [ite_eq_left_iff.mpr fun hn => (hn hqU).elim] at hqm; exact hqm
    rw [heq]; exact hE_meas.inter hfl_m
  have hEm_disj : Pairwise fun m₁ m₂ : ℤ => Disjoint (Em m₁) (Em m₂) := fun m₁ m₂ hne =>
    Set.disjoint_left.mpr fun q h1 h2 => hne (h1.2.symm.trans h2.2)
  have hE_eq : E = ⋃ m : ℤ, Em m := by ext q; simp [Em]
  have hf_img_Em : ∀ m : ℤ, f '' Em m = (fun r : ℝ × ℝ => r + (-(m : ℝ), 0)) '' (WR '' Em m) := fun m => by
    ext y; constructor
    · rintro ⟨q, ⟨hqE, hqm⟩, rfl⟩
      refine ⟨WR q, ⟨q, ⟨hqE, hqm⟩, rfl⟩, ?_⟩
      ext
      · dsimp [f]; rw [Int.fract, hqm]; ring
      · dsimp [f]; ring
    · rintro ⟨_, ⟨q, ⟨hqE, hqm⟩, rfl⟩, rfl⟩
      refine ⟨q, ⟨hqE, hqm⟩, ?_⟩
      ext
      · dsimp [f]; rw [Int.fract, hqm]; ring
      · dsimp [f]; ring
  have hf_disj : Pairwise fun m₁ m₂ : ℤ => Disjoint (f '' Em m₁) (f '' Em m₂) := fun m₁ m₂ hne =>
    Set.disjoint_left.mpr fun y hy1 hy2 => by
      rcases hy1 with ⟨p₁, hp₁, rfl⟩; rcases hy2 with ⟨p₂, hp₂, heq⟩
      have hf1 : (WR p₁).1 - (m₁ : ℝ) = (WR p₂).1 - (m₂ : ℝ) := by
        have h1 := congrArg Prod.fst heq; dsimp [f] at h1; rw [Int.fract, Int.fract, hp₁.2, hp₂.2] at h1; exact h1.symm
      have hf2 : (WR p₁).2 = (WR p₂).2 := (congrArg Prod.snd heq).symm
      have hWR_eq : WR (p₁.1 + ((m₂ - m₁ : ℤ) : ℝ), p₁.2) = WR p₂ := by
        rw [hWR_per p₁ (m₂ - m₁)]; push_cast; exact Prod.ext (by linarith) hf2
      have hp_eq := hWR_inj (show (p₁.1 + ((m₂ - m₁ : ℤ) : ℝ), p₁.2) ∈ U from (hE_sub hp₁.1).2) (hE_sub hp₂.1).2 hWR_eq
      have hx_eq : p₁.1 + ((m₂ - m₁ : ℤ) : ℝ) = p₂.1 := congrArg Prod.fst hp_eq
      have h1 := (hE_sub hp₁.1).1; have h2 := (hE_sub hp₂.1).1
      have hlt1 : (-1 : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := by linarith [h1.1, h1.2, h2.1, h2.2]
      have hlt2 : ((m₂ - m₁ : ℤ) : ℝ) < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
      have hint1 : (-1 : ℤ) < m₂ - m₁ := by exact_mod_cast hlt1
      have hint2 : m₂ - m₁ < 1 := by exact_mod_cast hlt2
      exact hne (by omega)
  have hf_meas : ∀ m : ℤ, MeasurableSet (f '' Em m) := fun m => by
    rw [hf_img_Em m]
    have hWR_m : MeasurableSet (WR '' Em m) :=
      (hEm_meas m).image_of_continuousOn_injOn (hWR_cont.mono (fun q hq => (hE_sub hq.1).2))
        (hWR_inj.mono (fun q hq => (hE_sub hq.1).2))
    have htr : (fun r : ℝ × ℝ => r + (-(m : ℝ), 0)) '' (WR '' Em m) =
        (fun r : ℝ × ℝ => r + ((m : ℝ), 0)) ⁻¹' (WR '' Em m) := by
      ext r; constructor
      · rintro ⟨z, hz, rfl⟩; simp only [mem_preimage]; convert hz using 1; ext <;> simp
      · intro hr; exact ⟨r + ((m : ℝ), 0), hr, by ext <;> simp⟩
    rw [htr]; exact hWR_m.preimage (measurable_id.add measurable_const)
  have hvol_Em : ∀ m : ℤ, volume (f '' Em m) = volume (Em m) := fun m => by
    rw [hf_img_Em m]
    have htr : (fun r : ℝ × ℝ => r + (-(m : ℝ), 0)) '' (WR '' Em m) =
        (fun r : ℝ × ℝ => r + ((m : ℝ), 0)) ⁻¹' (WR '' Em m) := by
      ext r; constructor
      · rintro ⟨z, hz, rfl⟩; simp only [mem_preimage]; convert hz using 1; ext <;> simp
      · intro hr; exact ⟨r + ((m : ℝ), 0), hr, by ext <;> simp⟩
    rw [htr, measure_preimage_add_right]
    have hD : ∀ q ∈ Em m, HasFDerivWithinAt WR
        (realProdMatCLM !![(jacMat W ((q.1 : ℂ), (q.2 : ℂ)) 0 0).re, (jacMat W ((q.1 : ℂ), (q.2 : ℂ)) 0 1).re;
          (jacMat W ((q.1 : ℂ), (q.2 : ℂ)) 1 0).re, (jacMat W ((q.1 : ℂ), (q.2 : ℂ)) 1 1).re]) (Em m) q :=
      fun q hq => (hWR_fd q (hE_sub hq.1).2).1.hasFDerivWithinAt
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (hEm_meas m) hD
      (hWR_inj.mono fun q hq => (hE_sub hq.1).2)]
    have hcongr : ∀ q ∈ Em m,
        ENNReal.ofReal |(realProdMatCLM !![(jacMat W ((q.1 : ℂ), (q.2 : ℂ)) 0 0).re, (jacMat W ((q.1 : ℂ), (q.2 : ℂ)) 0 1).re;
          (jacMat W ((q.1 : ℂ), (q.2 : ℂ)) 1 0).re, (jacMat W ((q.1 : ℂ), (q.2 : ℂ)) 1 1).re]).det| = 1 :=
      fun q hq => by rw [(hWR_fd q (hE_sub hq.1).2).2, abs_one, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun (hEm_meas m) hcongr, setLIntegral_one]
  dsimp only
  conv_lhs => rw [hE_eq, image_iUnion]
  rw [measure_iUnion hf_disj hf_meas]
  conv_rhs => rw [hE_eq]
  rw [measure_iUnion hEm_disj hEm_meas]
  exact tsum_congr hvol_Em

/-- Full two-sheet `coordMeas` volume preservation of `coordKick` on `Bool × Ico 0 1 × { |h w| < 2 C }`. -/
private lemma coordMeas_image_coordKick {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ} {W_inv : Bool → ℂ × ℂ → ℂ × ℂ}
    (hW_diff : ∀ i : Bool, ∀ p : ℂ × ℂ, |p.1.im| ≤ 1 → ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ 2 * C →
      DifferentiableAt ℂ (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p ∧
      (jacMat (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p).det = 1 ∧
      W_inv i (kickMap pack ρ₂_s loc K (sheetSign i) b_k p) = p)
    (hW_real : ∀ i : Bool, ∀ x w : ℝ, |Splitting.R01.hSaddle K * w| < 2 * C →
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.im = 0)
    {E : Set (Bool × ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |Splitting.R01.hSaddle K * p.2.2| < 2 * C })
    (hImg_meas : MeasurableSet (coordKick pack ρ₂_s loc K b_k C '' E)) :
    coordMeas (coordKick pack ρ₂_s loc K b_k C '' E) = coordMeas E := by
  rw [coordMeas_apply hImg_meas, coordMeas_apply hE_meas]
  have hsh : ∀ i : Bool,
      Prod.mk i ⁻¹' (coordKick pack ρ₂_s loc K b_k C '' E) =
        (fun q : ℝ × ℝ => (Int.fract (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))).1.re,
          (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))).2.re)) '' (Prod.mk i ⁻¹' E) := fun i => by
    ext q; constructor
    · rintro ⟨⟨j, r⟩, hrE, hEq⟩
      rw [coordKick_of_lt (hE_sub hrE).2] at hEq
      have hij : j = i := congrArg Prod.fst hEq
      subst hij
      exact ⟨r, hrE, congrArg Prod.snd hEq⟩
    · rintro ⟨r, hrE, rfl⟩
      refine ⟨(i, r), hrE, ?_⟩
      rw [coordKick_of_lt (hE_sub hrE).2]
  rw [hsh true, hsh false,
    volume_image_coordKick_sheet (hW_diff true) (hW_real true) (hE_meas.preimage measurable_prodMk_left)
      (fun q hq => hE_sub hq),
    volume_image_coordKick_sheet (hW_diff false) (hW_real false) (hE_meas.preimage measurable_prodMk_left)
      (fun q hq => hE_sub hq)]

/-! ## 3. Full-measure good set `G_coord`, `MeasurePreserving` of `R_c` & `J_c`, and coordinate area law -/

/-- Pointwise construction of the full-measure two-sided `coordReturn`- and `coordRev`-invariant
good set `G_coord ⊆ A_coord`, measure preservation of `coordReturn` and `coordRev` on
`coordMeas.restrict A_coord`, and the coordinate area law `|(coordMeas A_coord).toReal - 4 C / h| ≤ 12 C`. -/
theorem collar_goodSet_and_measure_pointwise {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    {γ_pos γ_neg : Bool → ℝ → ℝ} {W_inv : Bool → ℂ × ℂ → ℂ × ℂ}
    (d : CollarConfData pack ρ₂_s loc K b_k C γ_pos γ_neg W_inv)
    (hW_det : ∀ i : Bool, ∀ p : ℂ × ℂ, |p.1.im| ≤ 1 → ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ 2 * C →
      (jacMat (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p).det = 1) :
    let h := Splitting.R01.hSaddle K
    let R_c := coordReturn pack ρ₂_s loc K b_k C
    let R_inv := coordReturnInv pack ρ₂_s loc K b_k C W_inv
    let J_c := coordRev pack ρ₂_s loc K b_k C
    let Ω_trap : Set (Bool × ℝ × ℝ) := { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ γ_neg p.1 p.2.1 < p.2.2 ∧ p.2.2 < γ_pos p.1 p.2.1 }
    let A_coord : Set (Bool × ℝ × ℝ) := { p | p ∈ Ω_trap ∧ p.2.2 ≠ 0 ∧ J_c p ∈ Ω_trap }
    MeasurableSet A_coord ∧
    Measurable R_c ∧ Measurable R_inv ∧ Measurable J_c ∧
    0 < coordMeas A_coord ∧ coordMeas A_coord < ⊤ ∧
    |(coordMeas A_coord).toReal - 4 * C / h| ≤ 12 * C ∧
    (∃ G_coord : Set (Bool × ℝ × ℝ),
      MeasurableSet G_coord ∧ G_coord ⊆ A_coord ∧ coordMeas (A_coord \ G_coord) = 0 ∧
      (∀ p ∈ G_coord,
        p.2.2 ≠ 0 ∧ (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re ≠ 0 ∧
        R_c p ∈ G_coord ∧ R_inv p ∈ G_coord ∧ J_c p ∈ G_coord ∧
        R_inv (R_c p) = p ∧ R_c (R_inv p) = p ∧ J_c (J_c p) = p ∧ R_c (J_c (R_c p)) = J_c p)) ∧
    MeasurePreserving R_c (coordMeas.restrict A_coord) (coordMeas.restrict A_coord) ∧
    MeasurePreserving J_c (coordMeas.restrict A_coord) (coordMeas.restrict A_coord) := by
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC4]
  set W_c := coordKick pack ρ₂_s loc K b_k C
  set W_inv_c := coordKickInv W_inv K C
  set T_c := coordDelay pack ρ₂_s loc K b_k C
  set T_inv_c := coordDelayInv pack ρ₂_s loc K b_k C
  set R_c := coordReturn pack ρ₂_s loc K b_k C
  set R_inv := coordReturnInv pack ρ₂_s loc K b_k C W_inv
  set J_c := coordRev pack ρ₂_s loc K b_k C
  let Ω_trap : Set (Bool × ℝ × ℝ) := { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ γ_neg p.1 p.2.1 < p.2.2 ∧ p.2.2 < γ_pos p.1 p.2.1 }
  let A_coord : Set (Bool × ℝ × ℝ) := { p | p ∈ Ω_trap ∧ p.2.2 ≠ 0 ∧ J_c p ∈ Ω_trap }
  -- Measurability of all coordinate maps and `A_coord`
  have hP_meas : ∀ i : Bool, Measurable (delayCut pack ρ₂_s loc K b_k C i) := fun i =>
    measurable_delayCut i (d.hP_cont i)
  obtain ⟨hT_meas, hTinv_meas, hJ_meas⟩ := measurable_coordDelay_and_rev hP_meas
  have hW_cont : ∀ i : Bool, ContinuousOn (fun q : ℝ × ℝ =>
      let z := kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))
      (z.1.re, z.2.re)) { q : ℝ × ℝ | |h * q.2| < 2 * C } := fun i q hq => by
    have hd := ((d.hW i).1 ((q.1 : ℂ), (q.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq.le)).1.continuousAt
    have hin : ContinuousAt (fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) q :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun r : ℝ × ℝ => kickMap pack ρ₂_s loc K (sheetSign i) b_k ((r.1 : ℂ), (r.2 : ℂ))) q :=
      ContinuousAt.comp (g := kickMap pack ρ₂_s loc K (sheetSign i) b_k) (f := fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) hd hin
    exact ((Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp hc)).prodMk
      (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hc))).continuousWithinAt
  have hWinv_cont : ∀ i : Bool, ContinuousOn (fun q : ℝ × ℝ =>
      let z := W_inv i ((q.1 : ℂ), (q.2 : ℂ))
      (z.1.re, z.2.re)) { q : ℝ × ℝ | |h * q.2| < 2 * C } := fun i q hq => by
    have hd := ((d.hW i).2.2.1 ((q.1 : ℂ), (q.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq.le)).1.continuousAt
    have hin : ContinuousAt (fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) q :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun r : ℝ × ℝ => W_inv i ((r.1 : ℂ), (r.2 : ℂ))) q :=
      ContinuousAt.comp (g := W_inv i) (f := fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) hd hin
    exact ((Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp hc)).prodMk
      (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hc))).continuousWithinAt
  have hW_meas : Measurable W_c := measurable_coordKick hW_cont
  have hWinv_meas : Measurable W_inv_c := measurable_coordKickInv hWinv_cont
  have hR_meas : Measurable R_c := hT_meas.comp hW_meas
  have hRinv_meas : Measurable R_inv := hWinv_meas.comp hTinv_meas
  have hΩ_meas : MeasurableSet Ω_trap := by
    have hγp_m : Measurable (fun p : Bool × ℝ × ℝ => γ_pos p.1 p.2.1) :=
      measurable_bool_prod ((d.hγ true).1.measurable.comp measurable_fst) ((d.hγ false).1.measurable.comp measurable_fst)
    have hγn_m : Measurable (fun p : Bool × ℝ × ℝ => γ_neg p.1 p.2.1) :=
      measurable_bool_prod ((d.hγ true).2.2.2.2.2.2.2.1.measurable.comp measurable_fst)
        ((d.hγ false).2.2.2.2.2.2.2.1.measurable.comp measurable_fst)
    exact (measurableSet_Ico.preimage (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_lt hγn_m (measurable_snd.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd) hγp_m))
  have hA_meas : MeasurableSet A_coord :=
    hΩ_meas.inter ((isOpen_ne.measurableSet.preimage (measurable_snd.comp measurable_snd)).inter (hJ_meas hΩ_meas))
  -- Trapping and confinement data from `collar_trapped_region_pointwise`
  have hconf :
      (∀ i : Bool, ∀ x ∈ Ico (0 : ℝ) 1, ∀ w : ℝ, w ≠ 0 → |w| < C / h - 3 * C → (i, x, w) ∈ A_coord) ∧
      (∀ p ∈ A_coord, p.2.1 ∈ Ico (0 : ℝ) 1 ∧ p.2.2 ≠ 0 ∧ |p.2.2| < C / h + 3 * C ∧ |h * p.2.2| < (3 / 2 : ℝ) * C) ∧
      (∀ p ∈ A_coord, J_c p ∈ A_coord ∧ J_c (J_c p) = p) ∧
      (∀ p ∈ A_coord,
        let w' := (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re
        |h * w'| < (3 / 2 : ℝ) * C ∧
        (w' ≠ 0 → R_c p ∈ A_coord ∧ R_inv (R_c p) = p ∧ J_c (R_c p) = R_inv (J_c p) ∧ R_c (J_c (R_c p)) = J_c p)) ∧
      (∀ q ∈ A_coord,
        let w_b := (R_inv q).2.2
        |h * w_b| < (3 / 2 : ℝ) * C ∧
        (w_b ≠ 0 → R_inv q ∈ A_coord ∧ R_c (R_inv q) = q ∧ J_c (R_inv q) = R_c (J_c q))) :=
    collar_trapped_region_pointwise d
  obtain ⟨hA_in, hA_out, hJ_A, hR_A, hRinv_A⟩ := hconf
  -- Coordinate area law `|(coordMeas A_coord).toReal - 4 C / h| ≤ 12 C`
  have hCh_big : 16 * C < C / h := by rw [lt_div_iff₀ hh0]; nlinarith [d.hh64, hC0]
  have h4C_eq : 4 * C / h = 4 * (C / h) := by ring
  have hA_area_bds : ENNReal.ofReal (4 * C / h - 12 * C) ≤ coordMeas A_coord ∧
      coordMeas A_coord ≤ ENNReal.ofReal (4 * C / h + 12 * C) := by
    let B_in : Set (Bool × ℝ × ℝ) := univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ (Ioo (-(C / h - 3 * C)) (C / h - 3 * C) \ {0}))
    let B_out : Set (Bool × ℝ × ℝ) := univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h + 3 * C)) (C / h + 3 * C))
    have hsub_in : B_in ⊆ A_coord := fun ⟨i, x, w⟩ h => hA_in i x h.2.1 w h.2.2.2 (abs_lt.mpr h.2.2.1)
    have hsub_out : A_coord ⊆ B_out := fun p hp =>
      ⟨trivial, (hA_out p hp).1, abs_lt.mp (hA_out p hp).2.2.1⟩
    have hBin_meas : MeasurableSet B_in := MeasurableSet.univ.prod (measurableSet_Ico.prod (measurableSet_Ioo.diff (measurableSet_singleton 0)))
    have hBout_meas : MeasurableSet B_out := MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ioo)
    have hvol_in : coordMeas B_in = ENNReal.ofReal (4 * C / h - 12 * C) := by
      rw [coordMeas_apply hBin_meas]
      have hsh : ∀ i : Bool, volume (Prod.mk i ⁻¹' B_in) = ENNReal.ofReal (2 * (C / h - 3 * C)) := fun i => by
        have heq : Prod.mk i ⁻¹' B_in = Ico (0 : ℝ) 1 ×ˢ (Ioo (-(C / h - 3 * C)) (C / h - 3 * C) \ {0}) := by ext q; simp [B_in]
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul,
          measure_sdiff_null Real.volume_singleton, Real.volume_Ioo]
        congr 1; ring
      rw [hsh true, hsh false, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    have hvol_out : coordMeas B_out = ENNReal.ofReal (4 * C / h + 12 * C) := by
      rw [coordMeas_apply hBout_meas]
      have hsh : ∀ i : Bool, volume (Prod.mk i ⁻¹' B_out) = ENNReal.ofReal (2 * (C / h + 3 * C)) := fun i => by
        have heq : Prod.mk i ⁻¹' B_out = Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h + 3 * C)) (C / h + 3 * C) := by ext q; simp [B_out]
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul, Real.volume_Ioo]
        congr 1; ring
      rw [hsh true, hsh false, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    exact ⟨hvol_in ▸ measure_mono hsub_in, (measure_mono hsub_out).trans hvol_out.le⟩
  have hA_pos : 0 < coordMeas A_coord :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) hA_area_bds.1
  have hA_fin : coordMeas A_coord < ⊤ := lt_of_le_of_lt hA_area_bds.2 ENNReal.ofReal_lt_top
  have hA_law : |(coordMeas A_coord).toReal - 4 * C / h| ≤ 12 * C := by
    have hlo : 4 * C / h - 12 * C ≤ (coordMeas A_coord).toReal := by
      have := ENNReal.toReal_mono hA_fin.ne hA_area_bds.1; rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hhi : (coordMeas A_coord).toReal ≤ 4 * C / h + 12 * C := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_area_bds.2; rwa [ENNReal.toReal_ofReal (by linarith)] at this
    rw [abs_le]; constructor <;> linarith
  -- Measure preservation of `J_c`, `T_c`, `T_inv_c`
  let dom : Set (Bool × ℝ × ℝ) := univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ univ)
  have hA_sub_dom : A_coord ⊆ dom := fun p hp => ⟨trivial, (hA_out p hp).1, trivial⟩
  have hT_mp_dom : ∀ {S : Set (Bool × ℝ × ℝ)}, MeasurableSet S →
      coordMeas (T_c ⁻¹' S ∩ dom) = coordMeas (S ∩ dom) := fun {S} hS => by
    have h1 := coordMeas_preimage_fiber_shift (P := delayCut pack ρ₂_s loc K b_k C) 1 (Or.inl rfl) hP_meas hS
    have hF : (fun p : Bool × ℝ × ℝ => (if 0 < p.2.2 then p.1 else !p.1,
        Int.fract (1 * p.2.1 + delayCut pack ρ₂_s loc K b_k C p.1 p.2.2), p.2.2)) = T_c :=
      funext fun p => by unfold T_c coordDelay; simp [one_mul]
    rw [hF] at h1; exact h1
  have hJ_mp_dom : ∀ {S : Set (Bool × ℝ × ℝ)}, MeasurableSet S →
      coordMeas (J_c ⁻¹' S ∩ dom) = coordMeas (S ∩ dom) := fun {S} hS => by
    have h1 := coordMeas_preimage_fiber_shift (P := delayCut pack ρ₂_s loc K b_k C) (-1) (Or.inr rfl) hP_meas hS
    have hF : (fun p : Bool × ℝ × ℝ => (if 0 < p.2.2 then p.1 else !p.1,
        Int.fract ((-1) * p.2.1 + delayCut pack ρ₂_s loc K b_k C p.1 p.2.2), p.2.2)) = J_c :=
      funext fun p => by unfold J_c coordRev; simp
    rw [hF] at h1; exact h1
  have hJ_mp : MeasurePreserving J_c (coordMeas.restrict A_coord) (coordMeas.restrict A_coord) := by
    refine ⟨hJ_meas, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply hJ_meas hS, Measure.restrict_apply (hJ_meas hS), Measure.restrict_apply hS]
    have hpre : J_c ⁻¹' (S ∩ A_coord) ∩ dom = J_c ⁻¹' S ∩ A_coord := by
      ext p; constructor
      · rintro ⟨⟨h1, h2⟩, hp_dom⟩
        have hinv := coordRev_invol pack ρ₂_s loc K b_k C hp_dom.2.1
        have hpA : p ∈ A_coord := by rw [← hinv]; exact (hJ_A (J_c p) h2).1
        exact ⟨h1, hpA⟩
      · rintro ⟨h1, hpA⟩; exact ⟨⟨h1, (hJ_A p hpA).1⟩, hA_sub_dom hpA⟩
    have hS_dom : S ∩ A_coord ∩ dom = S ∩ A_coord := inter_eq_left.mpr (inter_subset_right.trans hA_sub_dom)
    rw [← hpre]; conv_rhs => rw [← hS_dom]
    exact hJ_mp_dom (hS.inter hA_meas)
  -- Zero-energy bad set `bad₀` has `coordMeas = 0`
  let bad₀ : Set (Bool × ℝ × ℝ) := { p ∈ A_coord | (W_c p).2.2 = 0 }
  have hbad₀_meas : MeasurableSet bad₀ :=
    hA_meas.inter ((measurableSet_singleton 0).preimage ((measurable_snd.comp measurable_snd).comp hW_meas))
  have hW_diff_all : ∀ i : Bool, ∀ p : ℂ × ℂ, |p.1.im| ≤ 1 → ‖(h : ℂ) * p.2‖ ≤ 2 * C →
      DifferentiableAt ℂ (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p ∧
      (jacMat (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p).det = 1 ∧
      W_inv i (kickMap pack ρ₂_s loc K (sheetSign i) b_k p) = p := fun i p h1 h2 =>
    ⟨((d.hW i).1 p h1 h2).1, hW_det i p h1 h2, ((d.hW i).1 p h1 h2).2⟩
  have hW_real_all : ∀ i : Bool, ∀ x w : ℝ, |h * w| < 2 * C →
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.im = 0 := fun i x w hw =>
    ⟨((d.hW i).2.1 x w hw.le).1, ((d.hW i).2.1 x w hw.le).2.1⟩
  have hbad₀_null : coordMeas bad₀ = 0 := by
    have hvol : ∀ i : Bool, volume (Prod.mk i ⁻¹' bad₀) = 0 := fun i => by
      have hv := volume_image_coordKick_sheet (hW_diff_all i) (hW_real_all i)
        (hbad₀_meas.preimage measurable_prodMk_left)
        (fun q hq => ⟨(hA_out (i, q) hq.1).1, by linarith [(hA_out (i, q) hq.1).2.2.2]⟩)
      rw [← hv]
      refine measure_mono_null (fun r hr => ?_) (show volume (Ico (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) = 0 by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero])
      rcases hr with ⟨q, hq, rfl⟩
      have hw0 : (coordKick pack ρ₂_s loc K b_k C (i, q)).2.2 = 0 := hq.2
      rw [coordKick_of_lt (by linarith [(hA_out (i, q) hq.1).2.2.2])] at hw0
      exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hw0⟩
    rw [coordMeas_apply hbad₀_meas, hvol true, hvol false, add_zero]
  -- Measure preservation of `R_c` on measurable subsets of `A_1 := A_coord \ bad₀`
  let A_1 : Set (Bool × ℝ × ℝ) := A_coord \ bad₀
  let A_1b : Set (Bool × ℝ × ℝ) := J_c ⁻¹' A_1 ∩ A_coord
  have hA1_meas : MeasurableSet A_1 := hA_meas.diff hbad₀_meas
  have hA1b_meas : MeasurableSet A_1b := (hJ_meas hA1_meas).inter hA_meas
  have hA1_w' : ∀ p ∈ A_1, (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re ≠ 0 := fun p hp => by
    intro h0; apply hp.2; refine ⟨hp.1, ?_⟩
    dsimp [W_c]; rw [coordKick_of_lt (by linarith [(hA_out p hp.1).2.2.2])]; exact h0
  have hA1b_wb : ∀ q ∈ A_1b, (R_inv q).2.2 ≠ 0 := fun q hq => by
    have hJq : J_c q ∈ A_1 := hq.1
    have h1 := (hR_A (J_c q) hJq.1).2 (hA1_w' (J_c q) hJq)
    have hinv := (hJ_A q hq.2).2
    -- Reversal and delay preserve the last coordinate. Project the
    -- identity before unfolding either of the two return maps.
    have hJR := h1.2.2.1.trans (congrArg R_inv hinv)
    have hv (p : Bool × ℝ × ℝ) : (J_c (R_c p)).2.2 = (W_c p).2.2 := rfl
    intro hz
    exact hJq.2 ⟨hJq.1, (hv _).symm.trans ((congrArg (fun p => p.2.2) hJR).trans hz)⟩
  have hR_img_eq : ∀ {E : Set (Bool × ℝ × ℝ)}, MeasurableSet E → E ⊆ A_1 →
      R_c '' E = R_inv ⁻¹' E ∩ A_1b ∧ coordMeas (R_c '' E) = coordMeas E := fun {E} hE hE1 => by
    have himg : R_c '' E = R_inv ⁻¹' E ∩ A_1b := by
      ext q; constructor
      · rintro ⟨p, hpE, rfl⟩
        have h1 := (hR_A p (hE1 hpE).1).2 (hA1_w' p (hE1 hpE))
        refine ⟨by rw [mem_preimage, h1.2.1]; exact hpE, ?_, h1.1⟩
        refine ⟨(hJ_A _ h1.1).1, fun hbad => ?_⟩
        have hw0 : (W_c (J_c (R_c p))).2.2 = 0 := hbad.2
        have hstep := congrArg (fun r : Bool × ℝ × ℝ => r.2.2) h1.2.2.2
        change (W_c (J_c (R_c p))).2.2 = p.2.2 at hstep
        exact (hA_out p (hE1 hpE).1).2.1 (hstep.symm.trans hw0)
      · rintro ⟨hqE, hq1b⟩
        have h1 := (hRinv_A q hq1b.2).2 (hA1b_wb q hq1b)
        exact ⟨R_inv q, hqE, h1.2.1⟩
    have himg_m : MeasurableSet (R_c '' E) := by rw [himg]; exact (hRinv_meas hE).inter hA1b_meas
    have hW_img_eq : W_c '' E = T_c ⁻¹' (R_c '' E) ∩ dom := by
      ext r; constructor
      · rintro ⟨p, hpE, rfl⟩
        refine ⟨⟨p, hpE, rfl⟩, trivial, ?_, trivial⟩
        change (coordKick pack ρ₂_s loc K b_k C p).2.1 ∈ Ico (0 : ℝ) 1
        rw [coordKick_of_lt (by linarith [(hA_out p (hE1 hpE).1).2.2.2])]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · rintro ⟨⟨p, hpE, hpEq⟩, hr_dom⟩
        have h1 : coordDelayInv pack ρ₂_s loc K b_k C (coordDelay pack ρ₂_s loc K b_k C (W_c p)) =
            coordDelayInv pack ρ₂_s loc K b_k C (coordDelay pack ρ₂_s loc K b_k C r) := congrArg T_inv_c hpEq
        have hWp_x : (W_c p).2.1 ∈ Ico (0 : ℝ) 1 := by
          change (coordKick pack ρ₂_s loc K b_k C p).2.1 ∈ Ico (0 : ℝ) 1
          rw [coordKick_of_lt (by linarith [(hA_out p (hE1 hpE).1).2.2.2])]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        rw [coordDelayInv_left _ _ _ _ _ _ hr_dom.2.1, coordDelayInv_left _ _ _ _ _ _ hWp_x] at h1
        exact ⟨p, hpE, h1⟩
    have hW_m : MeasurableSet (W_c '' E) := by rw [hW_img_eq]; exact (hT_meas himg_m).inter (MeasurableSet.univ.prod (measurableSet_Ico.prod MeasurableSet.univ))
    have hT_eq : coordMeas (W_c '' E) = coordMeas (R_c '' E) := by
      rw [hW_img_eq]
      have hsub_dom : R_c '' E ∩ dom = R_c '' E := inter_eq_left.mpr (by rw [himg]; exact inter_subset_right.trans (inter_subset_right.trans hA_sub_dom))
      rw [hT_mp_dom himg_m, hsub_dom]
    have hW_eq := coordMeas_image_coordKick hW_diff_all hW_real_all hE
      (fun p hp => ⟨(hA_out p (hE1 hp).1).1, by linarith [(hA_out p (hE1 hp).1).2.2.2]⟩) hW_m
    exact ⟨himg, hT_eq.symm.trans hW_eq⟩
  -- Build full-measure two-sided invariant good set `G_coord`
  let S_fwd : Set (Bool × ℝ × ℝ) := ⋂ n : ℕ, R_c^[n] ⁻¹' A_1
  let S_bwd : Set (Bool × ℝ × ℝ) := ⋂ n : ℕ, R_inv^[n] ⁻¹' A_1b
  let G_coord : Set (Bool × ℝ × ℝ) := S_fwd ∩ S_bwd ∩ J_c ⁻¹' (S_fwd ∩ S_bwd)
  have hSf_meas : MeasurableSet S_fwd := MeasurableSet.iInter fun n => (hR_meas.iterate n) hA1_meas
  have hSb_meas : MeasurableSet S_bwd := MeasurableSet.iInter fun n => (hRinv_meas.iterate n) hA1b_meas
  have hG_meas : MeasurableSet G_coord := (hSf_meas.inter hSb_meas).inter (hJ_meas (hSf_meas.inter hSb_meas))
  have hG_sub : G_coord ⊆ A_coord := fun p hp => (mem_iInter.mp hp.1.1 0).1
  have hSf_null : coordMeas (A_coord \ S_fwd) = 0 := by
    have hstep : ∀ n : ℕ, coordMeas (A_coord \ (R_c^[n] ⁻¹' A_1)) = 0 := fun n => by
      induction n with
      | zero =>
        have heq : A_coord \ (R_c^[0] ⁻¹' A_1) = bad₀ := by
          ext p; simp only [Function.iterate_zero, preimage_id_eq, Set.mem_sdiff, A_1]
          exact ⟨fun ⟨hpA, hnot⟩ => by by_contra hnb; exact hnot ⟨hpA, hnb⟩, fun hb => ⟨hb.1, fun h => h.2 hb⟩⟩
        rw [heq]; exact hbad₀_null
      | succ k ih =>
        let N := A_coord \ (R_c^[k] ⁻¹' A_1)
        have hN_meas : MeasurableSet N := hA_meas.diff ((hR_meas.iterate k) hA1_meas)
        have hsub : A_coord \ (R_c^[k + 1] ⁻¹' A_1) ⊆ bad₀ ∪ (R_c ⁻¹' N ∩ A_1) := fun p ⟨hpA, hpnot⟩ => by
          by_cases hb : p ∈ bad₀
          · exact Or.inl hb
          · refine Or.inr ⟨⟨(hR_A p hpA).2 (hA1_w' p ⟨hpA, hb⟩) |>.1, ?_⟩, ⟨hpA, hb⟩⟩
            intro hmem; apply hpnot; simpa [Function.iterate_succ_apply] using hmem
        have hpre_null : coordMeas (R_c ⁻¹' N ∩ A_1) = 0 := by
          have h1 := (hR_img_eq ((hR_meas hN_meas).inter hA1_meas) inter_subset_right).2
          rw [← h1]
          exact measure_mono_null (image_subset_iff.mpr fun p hp => hp.1) ih
        exact measure_mono_null hsub (measure_union_null hbad₀_null hpre_null)
    have heq : A_coord \ S_fwd = ⋃ n : ℕ, A_coord \ (R_c^[n] ⁻¹' A_1) := by ext p; simp [S_fwd]
    rw [heq]; exact measure_iUnion_null hstep
  have hJ_A1b : A_coord \ S_bwd ⊆ J_c ⁻¹' (A_coord \ S_fwd) ∩ A_coord := by
    intro q ⟨hqA, hqnot⟩
    refine ⟨⟨(hJ_A q hqA).1, fun hmem => hqnot ?_⟩, hqA⟩
    rw [mem_iInter]; intro n
    -- By induction on `n`, `J_c (R_c^[n] (J_c q)) = R_inv^[n] q` and `R_inv^[n] q ∈ A_1b`
    have hind : ∀ m : ℕ, R_inv^[m] q ∈ A_1b ∧ J_c (R_inv^[m] q) = R_c^[m] (J_c q) := fun m => by
      induction m with
      | zero =>
        have h0 : J_c q ∈ A_1 := mem_iInter.mp hmem 0
        exact ⟨⟨h0, hqA⟩, rfl⟩
      | succ k ih =>
        have hk := (hRinv_A (R_inv^[k] q) ih.1.2).2 (hA1b_wb _ ih.1)
        have hJk : J_c (R_inv^[k + 1] q) = R_c^[k + 1] (J_c q) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk.2.2, ih.2]
        have hmem_k1 : R_c^[k + 1] (J_c q) ∈ A_1 := mem_iInter.mp hmem (k + 1)
        exact ⟨⟨by rw [mem_preimage, hJk]; exact hmem_k1, by rw [Function.iterate_succ_apply']; exact hk.1⟩, hJk⟩
    exact (hind n).1
  have hSb_null : coordMeas (A_coord \ S_bwd) = 0 := by
    refine measure_mono_null hJ_A1b ?_
    have h1 := hJ_mp.measure_preimage (hA_meas.diff hSf_meas).nullMeasurableSet
    rw [Measure.restrict_apply (hJ_meas (hA_meas.diff hSf_meas)), Measure.restrict_apply (hA_meas.diff hSf_meas)] at h1
    rw [h1]; exact measure_mono_null inter_subset_left hSf_null
  have hSfb_null : coordMeas (A_coord \ (S_fwd ∩ S_bwd)) = 0 := by
    have hsub : A_coord \ (S_fwd ∩ S_bwd) ⊆ (A_coord \ S_fwd) ∪ (A_coord \ S_bwd) := fun p ⟨hpA, hnot⟩ => by
      by_cases hf : p ∈ S_fwd
      · exact Or.inr ⟨hpA, fun hb => hnot ⟨hf, hb⟩⟩
      · exact Or.inl ⟨hpA, hf⟩
    exact measure_mono_null hsub (measure_union_null hSf_null hSb_null)
  have hG_null : coordMeas (A_coord \ G_coord) = 0 := by
    have hsub : A_coord \ G_coord ⊆ (A_coord \ (S_fwd ∩ S_bwd)) ∪ (J_c ⁻¹' (A_coord \ (S_fwd ∩ S_bwd)) ∩ A_coord) := by
      intro p ⟨hpA, hnot⟩
      by_cases h1 : p ∈ S_fwd ∩ S_bwd
      · exact Or.inr ⟨⟨(hJ_A p hpA).1, fun h2 => hnot ⟨h1, h2⟩⟩, hpA⟩
      · exact Or.inl ⟨hpA, h1⟩
    have h2 : coordMeas (J_c ⁻¹' (A_coord \ (S_fwd ∩ S_bwd)) ∩ A_coord) = 0 := by
      have hm := hJ_mp.measure_preimage (hA_meas.diff (hSf_meas.inter hSb_meas)).nullMeasurableSet
      rw [Measure.restrict_apply (hJ_meas (hA_meas.diff (hSf_meas.inter hSb_meas))),
        Measure.restrict_apply (hA_meas.diff (hSf_meas.inter hSb_meas))] at hm
      rw [hm]; exact measure_mono_null inter_subset_left hSfb_null
    exact measure_mono_null hsub (measure_union_null hSfb_null h2)
  -- Two-sided invariance of `G_coord`
  have hG_inv : ∀ p ∈ G_coord,
      p.2.2 ≠ 0 ∧ (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re ≠ 0 ∧
      R_c p ∈ G_coord ∧ R_inv p ∈ G_coord ∧ J_c p ∈ G_coord ∧
      R_inv (R_c p) = p ∧ R_c (R_inv p) = p ∧ J_c (J_c p) = p ∧ R_c (J_c (R_c p)) = J_c p := by
    have hR_Sfb : ∀ p ∈ S_fwd ∩ S_bwd, R_c p ∈ S_fwd ∩ S_bwd := fun p ⟨hpf, hpb⟩ => by
      have hp1 : p ∈ A_1 := mem_iInter.mp hpf 0
      have h1 := (hR_A p hp1.1).2 (hA1_w' p hp1)
      refine ⟨mem_iInter.mpr fun n => ?_, mem_iInter.mpr fun n => ?_⟩
      · have h := mem_iInter.mp hpf (n + 1); simpa [Function.iterate_succ_apply] using h
      · cases n with
        | zero =>
          refine ⟨⟨(hJ_A _ h1.1).1, fun hbad => ?_⟩, h1.1⟩
          have hstep := congrArg (fun r : Bool × ℝ × ℝ => r.2.2) h1.2.2.2
          change (W_c (J_c (R_c p))).2.2 = p.2.2 at hstep
          exact (hA_out p hp1.1).2.1 (hstep.symm.trans hbad.2)
        | succ m =>
          change R_inv^[m] (R_inv (R_c p)) ∈ A_1b; rw [h1.2.1]; exact mem_iInter.mp hpb m
    have hRinv_Sfb : ∀ p ∈ S_fwd ∩ S_bwd, R_inv p ∈ S_fwd ∩ S_bwd := fun p ⟨hpf, hpb⟩ => by
      have hp1b : p ∈ A_1b := mem_iInter.mp hpb 0
      have h1 := (hRinv_A p hp1b.2).2 (hA1b_wb p hp1b)
      refine ⟨mem_iInter.mpr fun n => ?_, mem_iInter.mpr fun n => ?_⟩
      · cases n with
        | zero =>
          refine ⟨h1.1, fun hbad => ?_⟩
          have hstep := congrArg (fun r : Bool × ℝ × ℝ => r.2.2) h1.2.1
          change (W_c (R_inv p)).2.2 = p.2.2 at hstep
          exact (hA_out p hp1b.2).2.1 (hstep.symm.trans hbad.2)
        | succ m =>
          change R_c^[m] (R_c (R_inv p)) ∈ A_1; rw [h1.2.1]; exact mem_iInter.mp hpf m
      · have h := mem_iInter.mp hpb (n + 1); simpa [Function.iterate_succ_apply] using h
    intro p hp
    have hp1 : p ∈ A_1 := mem_iInter.mp hp.1.1 0
    have hp1b : p ∈ A_1b := mem_iInter.mp hp.1.2 0
    have hR := (hR_A p hp1.1).2 (hA1_w' p hp1)
    have hRi := (hRinv_A p hp1b.2).2 (hA1b_wb p hp1b)
    have hJ := hJ_A p hp1.1
    refine ⟨(hA_out p hp1.1).2.1, hA1_w' p hp1, ?_, ?_, ?_, hR.2.1, hRi.2.1, hJ.2, hR.2.2.2⟩
    · refine ⟨hR_Sfb p hp.1, ?_⟩; change J_c (R_c p) ∈ S_fwd ∩ S_bwd; rw [hR.2.2.1]; exact hRinv_Sfb (J_c p) hp.2
    · refine ⟨hRinv_Sfb p hp.1, ?_⟩; change J_c (R_inv p) ∈ S_fwd ∩ S_bwd; rw [hRi.2.2]; exact hR_Sfb (J_c p) hp.2
    · refine ⟨hp.2, ?_⟩; change J_c (J_c p) ∈ S_fwd ∩ S_bwd; rw [hJ.2]; exact hp.1
  -- Measure preservation of `R_c` on `coordMeas.restrict A_coord`
  have hR_mp : MeasurePreserving R_c (coordMeas.restrict A_coord) (coordMeas.restrict A_coord) := by
    refine ⟨hR_meas, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply hR_meas hS, Measure.restrict_apply (hR_meas hS), Measure.restrict_apply hS]
    have hnull_eq : ∀ {T : Set (Bool × ℝ × ℝ)}, coordMeas (T ∩ A_coord) = coordMeas (T ∩ G_coord) := fun {T} => by
      refine le_antisymm ?_ (measure_mono (inter_subset_inter_right T hG_sub))
      calc coordMeas (T ∩ A_coord) ≤ coordMeas ((T ∩ G_coord) ∪ (A_coord \ G_coord)) :=
            measure_mono fun p ⟨hpT, hpA⟩ => by by_cases hg : p ∈ G_coord; exact Or.inl ⟨hpT, hg⟩; exact Or.inr ⟨hpA, hg⟩
        _ ≤ coordMeas (T ∩ G_coord) + coordMeas (A_coord \ G_coord) := measure_union_le _ _
        _ = coordMeas (T ∩ G_coord) := by rw [hG_null, add_zero]
    rw [hnull_eq, hnull_eq (T := S)]
    have hG_A1 : G_coord ⊆ A_1 := fun p hp => mem_iInter.mp hp.1.1 0
    have himg : R_c '' (R_c ⁻¹' S ∩ G_coord) = S ∩ G_coord := by
      ext q; constructor
      · rintro ⟨p, ⟨hpS, hpG⟩, rfl⟩; exact ⟨hpS, (hG_inv p hpG).2.2.1⟩
      · rintro ⟨hqS, hqG⟩
        have hq := hG_inv q hqG
        exact ⟨R_inv q, ⟨by rw [mem_preimage, hq.2.2.2.2.2.2.1]; exact hqS, hq.2.2.2.1⟩, hq.2.2.2.2.2.2.1⟩
    have h1 := (hR_img_eq ((hR_meas hS).inter hG_meas) (inter_subset_right.trans hG_A1)).2
    rw [himg] at h1; exact h1.symm
  exact ⟨hA_meas, hR_meas, hRinv_meas, hJ_meas, hA_pos, hA_fin, hA_law,
    ⟨G_coord, hG_meas, hG_sub, hG_null, hG_inv⟩, hR_mp, hJ_mp⟩

end SmallParameterStandardMap.ReturnGeom.R02
