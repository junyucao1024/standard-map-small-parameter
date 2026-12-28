module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b2a_MovesAndEntryDom
public import SmallParameterStandardMap.TwoPeak.R18.Step9b2b_MultibandFamily
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a1b_GermDetOne

@[expose] public section

/-!
# R18 Step 9b3a: Asymptotic Prelimit Main Array Sequence (`R15` + `R13` + Diagonalization)

Packages the full prelimit main square-array sequence along a strictly increasing subsequence
`sub₀ : ℕ → ℕ` (into `S.sub'`), with growing array sizes `m = n + 2 → ∞`:
1. Refines the null bad set `B_torus` by `F.goodCarrier \ denseGoodCarrier SD` so `hdet_step`
   (`det D(sectionLiftStep) = 1` on `cBall r`) holds on ALL of `F.goodCarrier \ B_torus`
   via `denseGood_germFwd_det_one` with zero mass loss.
2. Pigeonholes the temporal side `pOnLeft : Bool` and chooses finite dyadic band/height cutoffs
   `b_min, B_max, J` keeping `Z_act ≥ (25 / 64) * L_loss`.
3. Applies `r15_multiband_dyadicLaw_family` + `r13_shared_label_dyadic_rectangles` and diagonalizes
   over `m = n + 2` into `AsymptoticMainArraySeq`, whose stage-`n` main array law `A.mainLaw n`
   has `c_x`-parametrized BL uniformity error `≤ (1 / 2) ^ n` on `Fin (2 * (n + 2)) → ℝ`
   (and restricts cleanly to any fixed prefix `1 ≤ m ≤ n + 2` via `restrictArrayZ`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

local instance : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
local instance : Nonempty (LiftState Torus) := ⟨(fun _ => 0, fun _ => (1, 0), fun _ => 0)⟩

/-! ## 1. Prefix Restriction `restrictArrayZ` on `unifCube` and `IsBLTest` -/

/-- Restrict a `2 * M`-coordinate vector `(col 0..M-1, row 0..M-1)` to its `2 * m` prefix
`(col 0..m-1, row 0..m-1)` for `m ≤ M`. -/
def restrictArrayZ (m M : ℕ) (hmM : m ≤ M) (v : Fin (2 * M) → ℝ) : Fin (2 * m) → ℝ :=
  fun k => if h : k.val < m then v ⟨k.val, by omega⟩ else v ⟨M + (k.val - m), by omega⟩

lemma measurable_restrictArrayZ (m M : ℕ) (hmM : m ≤ M) :
    Measurable (restrictArrayZ m M hmM) := by
  unfold restrictArrayZ
  refine measurable_pi_iff.mpr fun k => ?_
  split_ifs <;> exact measurable_pi_apply _

lemma isBLTest_comp_restrictArrayZ {m M : ℕ} (hmM : m ≤ M)
    {φ : (Fin (2 * m) → ℝ) → ℝ} (hφ : IsBLTest φ) :
    IsBLTest (fun v : Fin (2 * M) → ℝ => φ (restrictArrayZ m M hmM v)) := by
  refine ⟨hφ.1.comp (measurable_restrictArrayZ m M hmM), fun v => hφ.2.1 _, fun u v => ?_⟩
  refine (hφ.2.2 _ _).trans ?_
  let emb : Fin (2 * m) → Fin (2 * M) := fun k =>
    if h : k.val < m then ⟨k.val, by omega⟩ else ⟨M + (k.val - m), by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    dsimp only [emb] at hab
    split_ifs at hab with ha hb hb <;> (have hv := congrArg Fin.val hab; dsimp only at hv; exact Fin.ext (by omega))
  have hterm : ∀ k : Fin (2 * m),
      |restrictArrayZ m M hmM u k - restrictArrayZ m M hmM v k| = |u (emb k) - v (emb k)| := fun k => by
    dsimp only [restrictArrayZ, emb]; split_ifs <;> rfl
  simp_rw [hterm]
  rw [← Finset.sum_image (f := fun j : Fin (2 * M) => |u j - v j|) (fun a _ b _ h => hemb_inj h)]
  exact Finset.sum_le_univ_sum_of_nonneg fun j => abs_nonneg _

private lemma measPow_eq_pi {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ k : ℕ, measPow μ k = Measure.pi (fun _ : Fin k => μ)
  | 0 => by
    symm; refine Measure.pi_eq fun s _ => ?_
    have huniv : Set.univ.pi s = univ := by ext f; simp
    rw [huniv, measure_univ]; simp
  | k + 1 => by
    have hmap : measPow μ (k + 1) = (μ.prod (measPow μ k)).map (finConsEquiv α k) := by
      unfold measPow; dsimp only [kernelPow]
      rw [Kernel.map_apply _ (finConsEquiv α k).measurable, Kernel.prod_apply, Kernel.const_apply]
    symm; refine Measure.pi_eq fun s hs => ?_
    rw [hmap, Measure.map_apply (finConsEquiv α k).measurable (MeasurableSet.univ_pi hs)]
    have hpre : (finConsEquiv α k) ⁻¹' Set.univ.pi s = s 0 ×ˢ Set.univ.pi (s ∘ Fin.succ) := by
      ext ⟨a, f⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, Function.comp_apply, finConsEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h => ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩,
        fun ⟨h0, hrest⟩ i => Fin.cases h0 hrest i⟩
    rw [hpre, Measure.prod_prod, measPow_eq_pi μ k, Measure.pi_pi, Fin.prod_univ_succ]; rfl

lemma unifCube_map_restrictArrayZ {m M : ℕ} (hmM : m ≤ M) :
    (unifCube (2 * M)).map (restrictArrayZ m M hmM) = unifCube (2 * m) := by
  let μ0 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ0_prob : IsProbabilityMeasure μ0 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let emb : Fin (2 * m) → Fin (2 * M) := fun k =>
    if h : k.val < m then ⟨k.val, by omega⟩ else ⟨M + (k.val - m), by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    dsimp only [emb] at hab
    split_ifs at hab with ha hb hb <;> (have hv := congrArg Fin.val hab; dsimp only at hv; exact Fin.ext (by omega))
  have hrew : restrictArrayZ m M hmM = fun v k => v (emb k) := by
    ext v k; dsimp only [restrictArrayZ, emb]; split_ifs <;> rfl
  unfold unifCube
  rw [measPow_eq_pi μ0 (2 * M), measPow_eq_pi μ0 (2 * m)]
  symm
  refine Measure.pi_eq (μ := fun _ : Fin (2 * m) => μ0) fun s hs => ?_
  rw [Measure.map_apply (measurable_restrictArrayZ m M hmM) (MeasurableSet.univ_pi hs)]
  classical
  let s' : Fin (2 * M) → Set ℝ := fun j =>
    if h : ∃ k : Fin (2 * m), emb k = j then s (Classical.choose h) else univ
  have hpre : restrictArrayZ m M hmM ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext v
    simp only [mem_preimage, mem_univ_pi, hrew]
    constructor
    · intro hv j
      dsimp only [s']
      split_ifs with h
      · have hk := Classical.choose_spec h
        simpa only [hk] using hv (Classical.choose h)
      · exact mem_univ _
    · intro hv k
      have hk := hv (emb k)
      dsimp only [s'] at hk
      split_ifs at hk with hex
      · have heq : Classical.choose hex = k := hemb_inj (Classical.choose_spec hex)
        rwa [heq] at hk
      · exact absurd ⟨k, rfl⟩ hex
  rw [hpre, Measure.pi_pi (μ := fun _ : Fin (2 * M) => μ0)]
  have hprod_split : ∏ j : Fin (2 * M), μ0 (s' j) =
      ∏ j ∈ Finset.univ.image emb, μ0 (s' j) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hnot : ¬ ∃ k : Fin (2 * m), emb k = j := fun ⟨k, hk⟩ =>
      hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    simp only [s', hnot, dite_false]; exact measure_univ
  rw [hprod_split, Finset.prod_image (fun a _ b _ h => hemb_inj h)]
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only [s']
  split_ifs with hex
  · rw [hemb_inj (Classical.choose_spec hex)]
  · exact absurd ⟨k, rfl⟩ hex

/-! ## 2. Null-Set Refinement for `hdet_step` via `denseGoodCarrier` -/

/-- Enlarging `B_torus` by the null set `F.goodCarrier k_s \ denseGoodCarrier SD` preserves
`(F.sec k_s).prob B_torus' = 0`, supplies `hdet_step` on ALL `z ∈ F.goodCarrier k_s \ B_torus'`,
and preserves `valleyMeas SL D` of `R15ValleySelection` with zero mass loss. -/
lemma r15_refine_B_torus_denseGood {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {D : ℝ} {B_torus GoodDisk : Set Torus} (hBm : MeasurableSet B_torus)
    (hB_prob : (F.sec k_s).prob B_torus = 0)
    (C_B C₃ C₄ a_ref d_shape ρ β : ℝ) (m₀ : ℕ) :
    let B_torus' : Set Torus := B_torus ∪ (F.goodCarrier k_s \ denseGoodCarrier SD)
    MeasurableSet B_torus' ∧
    (F.sec k_s).prob B_torus' = 0 ∧
    B_torus ⊆ B_torus' ∧
    (∀ z ∈ F.goodCarrier k_s, z ∉ B_torus' →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1) ∧
    (R15ValleySelection SD SL D B_torus' GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β ⊆
      R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) ∧
    (∀ S : Set (LiftState Torus × ℝ),
      valleyMeas SL D (S ∩ { q | q.1 ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β }) =
      valleyMeas SL D (S ∩ { q | q.1 ∈ R15ValleySelection SD SL D B_torus' GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β })) := by
  intro B_torus'
  have hdg := measurableSet_and_prob_denseGoodCarrier SD
  have hdiff_m : MeasurableSet (F.goodCarrier k_s \ denseGoodCarrier SD) :=
    (F.measurable_goodCarrier k_s).diff hdg.1
  have hdiff_prob : (F.sec k_s).prob (F.goodCarrier k_s \ denseGoodCarrier SD) = 0 := by
    have hadd := measure_inter_add_sdiff (F.goodCarrier k_s) hdg.1 (μ := (F.sec k_s).prob)
    rw [inter_eq_right.mpr (denseGoodCarrier_subset SD), hdg.2, SD.prob_goodCarrier] at hadd
    have hne : (1 : ℝ≥0∞) ≠ ⊤ := by simp
    have hsub := congrArg (· - 1) hadd
    simp only [ENNReal.add_sub_cancel_left hne, tsub_self] at hsub
    exact hsub
  have hB'_m : MeasurableSet B_torus' := hBm.union hdiff_m
  have hB'_prob : (F.sec k_s).prob B_torus' = 0 :=
    nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hB_prob, hdiff_prob, add_zero]))
  have hdet : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus' →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1 := fun z hzg hnb ζ hζ => by
    have hzdg : z ∈ denseGoodCarrier SD := by
      by_contra hnot; exact hnb (Or.inr ⟨hzg, hnot⟩)
    have hgs := SD.germ_spec hzg
    let r := ((F.sec k_s).stepBound z)⁻¹
    let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
    let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
    let sh₀ : Bool := (F.sec k_s).sheet z
    let g : ℂ × ℂ → ℂ × ℂ := fun ξ =>
      let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ξ.1, w₀c + ξ.2)
      (shifted.1 - base.1, shifted.2 - base.2)
    have hg_eq : ∀ ξ ∈ cBall r, g ξ = SD.germFwd z ξ := fun ξ hξ => (hgs.2.2.2.1 ξ hξ).symm
    have hg_diff : DifferentiableOn ℂ g (cBall r) :=
      hgs.2.1.congr fun ξ hξ => hg_eq ξ hξ
    have hdet1 := denseGood_germFwd_det_one SD hzdg hg_diff (fun _ _ => rfl) ζ hζ
    rw [Matrix.det_fin_two] at hdet1
    simpa [cLinMat] using hdet1
  have hsub_sel : R15ValleySelection SD SL D B_torus' GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β ⊆
      R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β := fun x hx =>
    ⟨hx.1, fun t ht => hx.2.1 t (Or.inl ht), hx.2.2⟩
  have hnull_ν : SL.ν { x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ F.goodCarrier k_s \ denseGoodCarrier SD } = 0 := by
    have hrew : { x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ F.goodCarrier k_s \ denseGoodCarrier SD } =
        ⋃ t : ℤ, (fun x : LiftState Torus => x.1 t) ⁻¹' (F.goodCarrier k_s \ denseGoodCarrier SD) := by
      ext x; simp
    rw [hrew]
    refine measure_iUnion_null fun t => ?_
    have hm_ev0 : Measurable fun x : LiftState Torus => x.1 0 :=
      (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
    have hmp := liftShiftZ_mp SL t
    have hpre_eq : (fun x : LiftState Torus => x.1 t) ⁻¹' (F.goodCarrier k_s \ denseGoodCarrier SD) =
        liftShiftZ t ⁻¹' ((fun x : LiftState Torus => x.1 0) ⁻¹' (F.goodCarrier k_s \ denseGoodCarrier SD)) := by
      ext x; simp [liftShiftZ]
    rw [hpre_eq, hmp.measure_preimage (hm_ev0 hdiff_m).nullMeasurableSet,
      ← Measure.map_apply hm_ev0 hdiff_m, SL.marg_zero, hdiff_prob]
  have hnull_val : valleyMeas SL D
      { q : LiftState Torus × ℝ | ∃ t : ℤ, q.1.1 t ∈ F.goodCarrier k_s \ denseGoodCarrier SD } = 0 := by
    have hsub_dom : valleyMeas SL D
        { q : LiftState Torus × ℝ | ∃ t : ℤ, q.1.1 t ∈ F.goodCarrier k_s \ denseGoodCarrier SD } ≤
        (SL.ν.prod (volume : Measure ℝ)) ({ x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ F.goodCarrier k_s \ denseGoodCarrier SD } ×ˢ univ) := by
      rw [valleyMeas, Measure.restrict_apply']
      · exact measure_mono fun q hq => ⟨hq.1, mem_univ _⟩
      · exact measurableSet_valleyDom SL D
    have hprod0 : (SL.ν.prod (volume : Measure ℝ))
        ({ x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ F.goodCarrier k_s \ denseGoodCarrier SD } ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, hnull_ν, zero_mul]
    exact nonpos_iff_eq_zero.mp (hsub_dom.trans (le_of_eq hprod0))
  refine ⟨hB'_m, hB'_prob, subset_union_left, hdet, hsub_sel, fun S => ?_⟩
  apply le_antisymm
  · have hsub : S ∩ { q | q.1 ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β } ⊆
        (S ∩ { q | q.1 ∈ R15ValleySelection SD SL D B_torus' GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β }) ∪
          { q | ∃ t : ℤ, q.1.1 t ∈ F.goodCarrier k_s \ denseGoodCarrier SD } := by
      rintro q ⟨hqS, hqSel⟩
      by_cases hex : ∃ t : ℤ, q.1.1 t ∈ F.goodCarrier k_s \ denseGoodCarrier SD
      · exact Or.inr hex
      · left
        refine ⟨hqS, hqSel.1, fun t ht => ?_, hqSel.2.2⟩
        rcases ht with htB | htD
        · exact hqSel.2.1 t htB
        · exact hex ⟨t, htD⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull_val, add_zero]))
  · exact measure_mono (inter_subset_inter_right S fun q hq => hsub_sel hq)

/-! ## 3. Pigeonhole Subsequence & Finite Dyadic Cutoffs -/

/-- Pigeonhole on a `Bool`-valued eventually-true property yields a strictly increasing subsequence
with a constant `Bool` value. -/
lemma exists_strictMono_const_bool {P : ℕ → Prop} {Q : ℕ → Bool → Prop}
    (hev : ∀ᶠ n in atTop, P n ∧ ∃ b : Bool, Q n b) :
    ∃ (b : Bool) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ t, P (φ t) ∧ Q (φ t) b := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hfreq : (∀ N, ∃ n ≥ N, P n ∧ Q n true) ∨ (∀ N, ∃ n ≥ N, P n ∧ Q n false) := by
    by_contra h
    push Not at h
    obtain ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ := h
    let n := max N₀ (max N₁ N₂)
    obtain ⟨hP, b, hQ⟩ := hN₀ n (le_max_left _ _)
    cases b
    · exact hN₂ n (le_trans (le_max_right _ _) (le_max_right _ _)) hP hQ
    · exact hN₁ n (le_trans (le_max_left _ _) (le_max_right _ _)) hP hQ
  have build : ∀ b : Bool, (∀ N, ∃ n ≥ N, P n ∧ Q n b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t, P (φ t) ∧ Q (φ t) b := fun b hf => by
    let step : ℕ → ℕ := fun N => Classical.choose (hf N)
    have hstep : ∀ N, step N ≥ N ∧ P (step N) ∧ Q (step N) b := fun N => Classical.choose_spec (hf N)
    let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev => step (prev + 1)
    have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun t => by
      change φ t < step (φ t + 1)
      have := (hstep (φ t + 1)).1; omega
    have hprop : ∀ t, P (φ t) ∧ Q (φ t) b := fun t => by
      cases t with
      | zero => exact (hstep 0).2
      | succ t' => exact (hstep (φ t' + 1)).2
    exact ⟨φ, hmono, hprop⟩
  rcases hfreq with h1 | h2
  · obtain ⟨φ, hm, hp⟩ := build true h1; exact ⟨true, φ, hm, hp⟩
  · obtain ⟨φ, hm, hp⟩ := build false h2; exact ⟨false, φ, hm, hp⟩

/-- Finite dyadic band & `j`-cutoffs `(B_max, J)` capturing `RetDom_side` up to arbitrary `ε > 0`. -/
lemma exists_finite_r15_cutoffs {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {D : ℝ} (hD : 1 ≤ D) (hω_fin : valleyMeas SL D univ < ⊤)
    {Sel : Set (LiftState Torus)} (hSel_b : ∀ x ∈ Sel,
      Function.Injective x.2.2 ∧ ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 ∧
      valleySmallerRise (SL.H x) x.2.2 < ⊤ ∧
      (valleySmallerRise (SL.H x) x.2.2).toReal ≤ SL.H x (valleyPDate (SL.H x) x.2.2))
    (pOnLeft : Bool) (b_min : ℕ) (hb_min_le : (2 : ℝ) ^ b_min ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    let RetDom_side : Set (LiftState Torus × ℝ) :=
      { q | q.1 ∈ Sel ∧ q ∈ TrimmedOffsetDom SL ∧
        decide (valleyPDir (SL.H q.1) q.1.2.2 = -1) = pOnLeft }
    let Dom_cut : ℕ → ℕ → Set (LiftState Torus × ℝ) := fun B_max J =>
      { q | q.1 ∈ Sel ∧ q ∈ TrimmedOffsetDom SL ∧
        decide (valleyPDir (SL.H q.1) q.1.2.2 = -1) = pOnLeft ∧
        (∃ k ∈ Finset.Ico b_min B_max, dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal = (2 : ℝ) ^ k) ∧
        Nat.floor (SL.H q.1 (valleyPDate (SL.H q.1) q.1.2.2) /
          (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 8)) ∈ Finset.Ico 8 J }
    ∃ B_max J : ℕ, b_min < B_max ∧ 8 < J ∧
      (valleyMeas SL D RetDom_side).toReal - ε ≤ (valleyMeas SL D (Dom_cut B_max J)).toReal := by
  intro RetDom_side Dom_cut
  have hcov : RetDom_side = ⋃ N : ℕ, Dom_cut (b_min + N + 1) (9 + N) := by
    ext q
    simp only [RetDom_side, Dom_cut, mem_iUnion, mem_ofPred_eq, Finset.mem_Ico]
    constructor
    · rintro ⟨hqSel, hqTrim, hqSide⟩
      have hsb := hSel_b q.1 hqSel
      have hb_gt_D : D < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by
        have h1 := ENNReal.toReal_strict_mono hsb.2.2.1.ne hsb.2.1
        rwa [ENNReal.toReal_ofReal (by linarith)] at h1
      have hb1 : 1 ≤ (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by linarith
      have hDb_sp := dyadicBand_spec hb1
      have hDb_pos : 0 < dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by linarith [hDb_sp.1]
      have hDb_le := hDb_sp.2.1
      have hDb_lt := hDb_sp.2.2.1
      let k : ℕ := Nat.floor (Real.log (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / Real.log 2)
      have hk_eq : dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal = (2 : ℝ) ^ k := hDb_sp.2.2.2
      have hk_ge : b_min ≤ k := by
        by_contra hlt; push Not at hlt
        have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ b_min :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have : 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        rw [hk_eq] at hDb_lt; linarith
      set j := Nat.floor (SL.H q.1 (valleyPDate (SL.H q.1) q.1.2.2) /
        (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 8))
      have hj8 : 8 ≤ j := by
        apply Nat.le_floor
        rw [Nat.cast_ofNat, le_div_iff₀ (by linarith)]
        have : (8 : ℝ) * (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 8) =
            dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by ring
        linarith [hsb.2.2.2, hDb_le]
      refine ⟨max k j, hqSel, hqTrim, hqSide, ⟨k, ⟨hk_ge, by omega⟩, hk_eq⟩, ⟨hj8, by omega⟩⟩
    · rintro ⟨_, hqSel, hqTrim, hqSide, _, _⟩
      exact ⟨hqSel, hqTrim, hqSide⟩
  have hmono : Monotone fun N : ℕ => Dom_cut (b_min + N + 1) (9 + N) := by
    intro a b hab q hq
    refine ⟨hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
    · obtain ⟨k, hk, heq⟩ := hq.2.2.2.1
      exact ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, by have := (Finset.mem_Ico.mp hk).2; omega⟩, heq⟩
    · exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hq.2.2.2.2).1, by have := (Finset.mem_Ico.mp hq.2.2.2.2).2; omega⟩
  have hμ_fin : ∀ s, valleyMeas SL D s ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top hω_fin.ne (measure_mono (subset_univ s))
  have htend : Tendsto (fun N => valleyMeas SL D (Dom_cut (b_min + N + 1) (9 + N))) atTop
      (𝓝 (valleyMeas SL D RetDom_side)) := by
    rw [hcov]; exact tendsto_measure_iUnion_atTop hmono
  have htendR : Tendsto (fun N => (valleyMeas SL D (Dom_cut (b_min + N + 1) (9 + N))).toReal) atTop
      (𝓝 (valleyMeas SL D RetDom_side).toReal) :=
    (ENNReal.continuousAt_toReal (hμ_fin RetDom_side)).tendsto.comp htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htendR ε hε
  have hdist := hN N le_rfl
  rw [Real.dist_eq] at hdist
  have habs := abs_lt.mp hdist
  exact ⟨b_min + N + 1, 9 + N, by omega, by omega, by linarith⟩

/-! ## 4. Main Asymptotic Prelimit Array Sequence (`R15` + `R13` Diagonalization) -/

/-- Bundled per-stage data chosen before diagonalization to keep `Classical.choose` shallow. -/
private structure R15StageChoice where
  B_lift : ℕ → Set (ℝ × ℝ)
  B_torus : Set Torus
  GoodDisk : Set Torus
  ρ : ℝ
  b_min : ℕ
  B_max : ℕ
  J : ℕ
  I_act : Finset R15BandTileIdx
  L_fam : R15BandTileIdx → DyadicLawData (LiftState Torus) R15RowLabel ℤ

/-- Pure real tendency helper for the multiband `W_def` upper bound as `b_min → ∞` and `β → 0`. -/
private lemma tendsto_multiband_def_bound {C_T C_tot_ub V_tot_ub : ℝ}
    {b_min : ℕ → ℕ} {β : ℕ → ℝ}
    (hb_top : Tendsto b_min atTop atTop) (hβ_lim : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun t : ℕ =>
      let D₀ : ℝ := (2 : ℝ) ^ b_min t
      (4 * (2 + (b_min t : ℝ)) / D₀) * (160000 * C_tot_ub + 64 * C_tot_ub + 4) +
        V_tot_ub * (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) / D₀ + 4 / Real.sqrt D₀) +
          6 * (1 / Real.sqrt D₀ + β t)) + (2 / Real.sqrt D₀ + 20 / D₀))) atTop (𝓝 0) := by
  have hD₀_top : Tendsto (fun t : ℕ => (2 : ℝ) ^ b_min t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hb_top
  have hinv_D₀ : Tendsto (fun t : ℕ => ((2 : ℝ) ^ b_min t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hD₀_top
  have hrt_top : Tendsto (fun t : ℕ => Real.sqrt ((2 : ℝ) ^ b_min t)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hD₀_top |>.congr fun t =>
      (Real.sqrt_eq_rpow _).symm
  have hinv_rt : Tendsto (fun t : ℕ => (Real.sqrt ((2 : ℝ) ^ b_min t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hrt_top
  have hlin_zero : Tendsto (fun t : ℕ => 4 * (2 + (b_min t : ℝ)) / (2 : ℝ) ^ b_min t) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have hsq : ∀ n : ℕ, 0 ≤ (n : ℝ) / (2 : ℝ) ^ n ∧ (n : ℝ) / (2 : ℝ) ^ n ≤ 2 / ((n : ℝ) + 1) := fun n => by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2n : ((n : ℝ) + 1) * (n : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
          induction n with
          | zero => norm_num
          | succ k ih =>
            push_cast; rw [pow_succ]
            rcases k with _ | k'
            · norm_num
            · push_cast at ih ⊢
              have h2k : (2 : ℝ) ^ (k' + 1) ≥ (k' : ℝ) + 2 := by
                clear ih
                induction k' with
                | zero => norm_num
                | succ m ihm => push_cast at ihm ⊢; rw [pow_succ]; linarith
              nlinarith
        linarith
      exact squeeze_zero (fun n => (hsq n).1) (fun n => (hsq n).2)
        (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (2 : ℝ))
    have h1 : Tendsto (fun t : ℕ => (b_min t : ℝ) / (2 : ℝ) ^ b_min t) atTop (𝓝 0) := hbase.comp hb_top
    have h2 : Tendsto (fun t : ℕ => 8 * ((2 : ℝ) ^ b_min t)⁻¹ + 4 * ((b_min t : ℝ) / (2 : ℝ) ^ b_min t)) atTop (𝓝 0) := by
      simpa using (hinv_D₀.const_mul 8).add (h1.const_mul 4)
    exact h2.congr fun t => by ring
  have hterm1 : Tendsto (fun t : ℕ => (4 * (2 + (b_min t : ℝ)) / (2 : ℝ) ^ b_min t) *
      (160000 * C_tot_ub + 64 * C_tot_ub + 4)) atTop (𝓝 0) := by
    simpa using hlin_zero.mul_const (160000 * C_tot_ub + 64 * C_tot_ub + 4)
  have hc_div_D : ∀ c : ℝ, Tendsto (fun t : ℕ => c / (2 : ℝ) ^ b_min t) atTop (𝓝 0) := fun c => by
    simpa [div_eq_mul_inv] using hinv_D₀.const_mul c
  have hc_div_rt : ∀ c : ℝ, Tendsto (fun t : ℕ => c / Real.sqrt ((2 : ℝ) ^ b_min t)) atTop (𝓝 0) := fun c => by
    simpa [div_eq_mul_inv] using hinv_rt.const_mul c
  have hterm2 : Tendsto (fun t : ℕ =>
      V_tot_ub * (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) / (2 : ℝ) ^ b_min t + 4 / Real.sqrt ((2 : ℝ) ^ b_min t)) +
        6 * (1 / Real.sqrt ((2 : ℝ) ^ b_min t) + β t)) +
        (2 / Real.sqrt ((2 : ℝ) ^ b_min t) + 20 / (2 : ℝ) ^ b_min t))) atTop (𝓝 0) := by
    have ha := (hc_div_D (Real.log (2 + C_T))).add (hc_div_rt 4)
    have hb := (hc_div_rt 1).add hβ_lim
    have hc := (hc_div_rt 2).add (hc_div_D 20)
    have h1 := ((ha.const_mul (40 + 4 * C_T)).add (hb.const_mul 6)).const_mul 2
    simpa using (h1.add hc).const_mul V_tot_ub
  simpa using hterm1.add hterm2

/-- Bundled asymptotic prelimit main-array sequence along a strictly increasing subsequence
`sub₀ : ℕ → ℕ` into `S.sub'`, with array sizes `m_n = n + 2 → ∞`, separate exchangeability,
exact entry marginal domination, a.e. `R15` shared-label structure, and `c_x`-parametrized
BL uniformity error `≤ (1 / 2) ^ n`. -/
structure AsymptoticMainArraySeq {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n)))
    {R_cap : ℕ → ℝ} (S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap) where
  pOnLeft : Bool
  C_B0 : ℝ
  C_T0 : ℝ
  C₃0 : ℝ
  C₄0 : ℝ
  a_ref : ℝ
  L_cut0 : ℕ
  m₀0 : ℕ
  d_shape : ℕ
  β_seq : ℕ → ℝ
  sub₀ : ℕ → ℕ
  B_lift : ℕ → ℕ → Set (ℝ × ℝ)
  B_torus : ℕ → Set Torus
  GoodDisk : ℕ → Set Torus
  ρ_n : ℕ → ℝ
  b_min : ℕ → ℕ
  B_max : ℕ → ℕ
  J : ℕ → ℕ
  I_act : ℕ → Finset R15BandTileIdx
  L_fam : ℕ → R15BandTileIdx → DyadicLawData (LiftState Torus) R15RowLabel ℤ
  hCB6 : 6 ≤ C_B0
  hCT2 : 2 ≤ C_T0
  hL2 : 2 ≤ (L_cut0 : ℝ)
  hC3 : 0 ≤ C₃0
  hC4 : 0 ≤ C₄0
  hm₀2 : 2 ≤ m₀0
  ha : 1 < a_ref
  hβ_pos : ∀ q, 0 < β_seq q
  hβ_lim : Tendsto β_seq atTop (𝓝 0)
  hsub₀_mono : StrictMono sub₀
  htri_all : ∀ n {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
    IsConsistentSectionOrbit F (ks (L.sub (S.sub' (sub₀ n)))) orb h e →
    (∀ t : ℤ, (F.sec (ks (L.sub (S.sub' (sub₀ n))))).stepBound (orb t) ≤
      C_B0 * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B0) →
    (∀ i : ℕ, i ≤ j →
      ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B0 - C_B0 ≤ h (i : ℤ) - u) →
    ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
      (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
      eucOpNorm (transferMat (F.sec (ks (L.sub (S.sub' (sub₀ n))))).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
        C_T0 * (2 + |m|) ^ C_T0 * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m)
  hD1 : ∀ n, 1 ≤ S.D_seq (sub₀ n)
  hds_le : ∀ n, (d_shape : ℝ) ≤ S.D_seq (sub₀ n)
  hβ_sm : ∀ n, β_seq (sub₀ n) ≤ 1 / 200000
  hβ_arm : ∀ n, β_seq (sub₀ n) ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048
  hb_lt : ∀ n, b_min n < B_max n
  hJ_gt : ∀ n, 8 < J n
  hb_grow : ∀ n, (2 : ℝ) ^ (n + 40) ≤ (2 : ℝ) ^ b_min n
  hb_thresh : ∀ n, r15ColDepthThresh C_B0 C_T0 (d_shape : ℝ) a_ref L_cut0 ≤ (2 : ℝ) ^ b_min n
  hBm : ∀ n, MeasurableSet (B_torus n)
  hB_prob : ∀ n, (F.sec (ks (L.sub (S.sub' (sub₀ n))))).prob (B_torus n) = 0
  hB0 : ∀ n (sh : Bool), (SD_all (S.sub' (sub₀ n))).chartBadPer sh ⊆ B_lift n 0
  hB_step : ∀ n (m : ℕ) (z : Torus) (p : ℝ × ℝ),
    z ∈ F.goodCarrier (ks (L.sub (S.sub' (sub₀ n)))) → p ∈ stepBall F (ks (L.sub (S.sub' (sub₀ n)))) z →
    p ∈ B_lift n m → ∀ k_int : ℤ,
      ((stepMapReal F (ks (L.sub (S.sub' (sub₀ n)))) ((F.sec (ks (L.sub (S.sub' (sub₀ n))))).sheet z) p).1 + (k_int : ℝ),
       (stepMapReal F (ks (L.sub (S.sub' (sub₀ n)))) ((F.sec (ks (L.sub (S.sub' (sub₀ n))))).sheet z) p).2) ∈ B_lift n (m + 1)
  hB_avoid : ∀ n (m : ℕ) (z' : Torus),
    z' ∈ F.goodCarrier (ks (L.sub (S.sub' (sub₀ n)))) → z' ∉ B_torus n →
    (F.phaseLift (ks (L.sub (S.sub' (sub₀ n)))) z', (F.sec (ks (L.sub (S.sub' (sub₀ n))))).energy z') ∉ B_lift n m
  hdet_step : ∀ n, ∀ z ∈ F.goodCarrier (ks (L.sub (S.sub' (sub₀ n)))), z ∉ B_torus n →
    let k_s := ks (L.sub (S.sub' (sub₀ n)))
    let r := ((F.sec k_s).stepBound z)⁻¹
    let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
    let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
    let sh₀ : Bool := (F.sec k_s).sheet z
    let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
      let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
      (shifted.1 - base.1, shifted.2 - base.2)
    ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
      d1.1 * d2.2 - d2.1 * d1.2 = 1
  hGDm : ∀ n, MeasurableSet (GoodDisk n)
  hGD_sub : ∀ n, GoodDisk n ⊆ F.goodCarrier (ks (L.sub (S.sub' (sub₀ n))))
  hρ : ∀ n, ρ_n n ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)
  hGD : ∀ n, ∀ z₀ ∈ GoodDisk n,
    HasScaleTransferDisks F (ks (L.sub (S.sub' (sub₀ n)))) (goodOrb F (ks (L.sub (S.sub' (sub₀ n)))) z₀) 0 1 (L_cut0 : ℝ)
  hI_disj : ∀ n, ∀ idx₁ ∈ I_act n, ∀ idx₂ ∈ I_act n, idx₁ ≠ idx₂ →
    let SL := L.SL (S.sub' (sub₀ n))
    let ValSel := R15ValleySelection (SD_all (S.sub' (sub₀ n))) SL (S.D_seq (sub₀ n))
      (B_torus n) (GoodDisk n) C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) (ρ_n n) (β_seq (sub₀ n))
    Disjoint (r15BandTileSlice SL (β_seq (sub₀ n)) ValSel (J n) idx₁)
      (r15BandTileSlice SL (β_seq (sub₀ n)) ValSel (J n) idx₂)
  hI_spec : ∀ n, ∀ idx ∈ I_act n,
    let k_s := ks (L.sub (S.sub' (sub₀ n)))
    let SL := L.SL (S.sub' (sub₀ n))
    let SD := SD_all (S.sub' (sub₀ n))
    let β := β_seq (sub₀ n)
    let ValSel := R15ValleySelection SD SL (S.D_seq (sub₀ n))
      (B_torus n) (GoodDisk n) C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) (ρ_n n) β
    idx.1 ∈ Finset.Ico (b_min n) (B_max n) ∧ idx.2.1.pOnLeft = pOnLeft ∧ (128 : ℝ) ≤ (2 : ℝ) ^ idx.1 ∧
    0 < SL.ν (r15BandTileSlice SL β ValSel (J n) idx) ∧
    r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ⊆ Ioo ((1 / 32 : ℝ) * (2 : ℝ) ^ idx.1) (2 * (2 : ℝ) ^ idx.1) ∧
    (L_fam n idx).μE = (SL.ν (r15BandTileSlice SL β ValSel (J n) idx))⁻¹ •
      SL.ν.restrict (r15BandTileSlice SL β ValSel (J n) idx) ∧
    (L_fam n idx).K = r15TileDepth ((2 : ℝ) ^ idx.1) ∧
    (L_fam n idx).ζ = 2 * r15SlopeBound β a_ref ((2 : ℝ) ^ idx.1) ∧
    (L_fam n idx).R_of = r15RowLabelOf SL (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 ∧
    (L_fam n idx).C_of = r15ColLabelOf SD SL β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 ∧
    (L_fam n idx).u = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 x).1) ∧
    (L_fam n idx).v = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 x).2) ∧
    (L_fam n idx).Sfull = r15BandTileSlice SL β ValSel (J n) idx
  hDom_sub : ∀ n,
    let SL := L.SL (S.sub' (sub₀ n))
    let ValSel := R15ValleySelection (SD_all (S.sub' (sub₀ n))) SL (S.D_seq (sub₀ n))
      (B_torus n) (GoodDisk n) C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) (ρ_n n) (β_seq (sub₀ n))
    (⋃ idx ∈ I_act n, r15BandTileSlice SL (β_seq (sub₀ n)) ValSel (J n) idx ×ˢ
      r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) ⊆ valleyDom SL (S.D_seq (sub₀ n))
  hZ_ge : ∀ n,
    let SL := L.SL (S.sub' (sub₀ n))
    let ValSel := R15ValleySelection (SD_all (S.sub' (sub₀ n))) SL (S.D_seq (sub₀ n))
      (B_torus n) (GoodDisk n) C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) (ρ_n n) (β_seq (sub₀ n))
    (25 / 64 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2) ≤
      (∑ idx ∈ I_act n, SL.ν (r15BandTileSlice SL (β_seq (sub₀ n)) ValSel (J n) idx) *
        volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)).toReal
  hZ_lt : ∀ n,
    let SL := L.SL (S.sub' (sub₀ n))
    let ValSel := R15ValleySelection (SD_all (S.sub' (sub₀ n))) SL (S.D_seq (sub₀ n))
      (B_torus n) (GoodDisk n) C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) (ρ_n n) (β_seq (sub₀ n))
    (∑ idx ∈ I_act n, SL.ν (r15BandTileSlice SL (β_seq (sub₀ n)) ValSel (J n) idx) *
      volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)) < ⊤
  hBL_le : ∀ n,
    let SL := L.SL (S.sub' (sub₀ n))
    let ValSel := R15ValleySelection (SD_all (S.sub' (sub₀ n))) SL (S.D_seq (sub₀ n))
      (B_torus n) (GoodDisk n) C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) (ρ_n n) (β_seq (sub₀ n))
    (Real.log 2 / ((25 / 64 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2))) *
      (∑ idx ∈ I_act n, (SL.ν (r15BandTileSlice SL (β_seq (sub₀ n)) ValSel (J n) idx)).toReal *
        (L_fam n idx).totalBLSum (n + 2)) ≤ (1 / 2 : ℝ) ^ n

/-- Stage-`n` `R15ValleySelection` of an `AsymptoticMainArraySeq`. -/
def AsymptoticMainArraySeq.valSel {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) : Set (LiftState Torus) :=
  R15ValleySelection (SD_all (S.sub' (A.sub₀ n))) (L.SL (S.sub' (A.sub₀ n))) (S.D_seq (A.sub₀ n))
    (A.B_torus n) (A.GoodDisk n) A.C_B0 A.C₃0 A.C₄0 A.m₀0 A.a_ref (A.d_shape : ℝ) (A.ρ_n n) (A.β_seq (A.sub₀ n))

/-- Stage-`n` active domain `⋃ idx ∈ I_act n, slice ×ˢ trimIoo` of an `AsymptoticMainArraySeq`. -/
def AsymptoticMainArraySeq.domAct {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) : Set (LiftState Torus × ℝ) :=
  ⋃ idx ∈ A.I_act n,
    r15BandTileSlice (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n)) (A.valSel n) (A.J n) idx ×ˢ
      r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1

/-- Stage-`n` normalizing mass `Z_act n`. -/
def AsymptoticMainArraySeq.Zact {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) : ℝ≥0∞ :=
  ∑ idx ∈ A.I_act n,
    (L.SL (S.sub' (A.sub₀ n))).ν
      (r15BandTileSlice (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n)) (A.valSel n) (A.J n) idx) *
      volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)

/-- Stage-`n` prelimit main square-array law `Λ_main n` of size `(n + 2) × (n + 2)`. -/
def AsymptoticMainArraySeq.mainLaw {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    Measure (ℝ × ℝ × (Fin (n + 2) → Fin (n + 2) → LiftState Torus)) :=
  r15StageMainArrayLaw (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n)) (A.valSel n) (A.J n)
    (n + 2) (A.I_act n) (A.L_fam n)

/-- All exact stage-`n` properties of `A.mainLaw n` (probability, exchangeability, exact marginal,
`x_off` & `(99/100) * x_off` domination, a.e. `R15` structure, and `(1/2)^n` `c_x`-parametrized BL bound). -/
theorem AsymptoticMainArraySeq.mainLaw_props {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let SD := SD_all (S.sub' (A.sub₀ n))
    let k_s := ks (L.sub (S.sub' (A.sub₀ n)))
    let D := S.D_seq (A.sub₀ n)
    let β := A.β_seq (A.sub₀ n)
    let Λ := A.mainLaw n
    IsProbabilityMeasure Λ ∧
    (∀ (σ τ : Equiv.Perm (Fin (n + 2))),
      Λ.map (fun ω => (ω.1, ω.2.1, fun i j => ω.2.2 (σ i) (τ j))) = Λ) ∧
    (∀ i j : Fin (n + 2),
      Λ.map (fun ω => (ω.2.2 i j, ω.2.1)) = (A.Zact n)⁻¹ • (SL.ν.prod volume).restrict (A.domAct n)) ∧
    (∀ (i j : Fin (n + 2)) (E : Set (LiftState Torus × ℝ)), MeasurableSet E →
      Λ { ω | (ω.2.2 i j, ω.2.1) ∈ E } ≤ (A.Zact n)⁻¹ * valleyMeas SL D E ∧
      Λ { ω | (ω.2.2 i j, (99 / 100 : ℝ) * ω.2.1) ∈ E } ≤
        ENNReal.ofReal (100 / 99) * (A.Zact n)⁻¹ * valleyMeas SL D E) ∧
    (∀ᵐ ω ∂Λ, ∃ idx ∈ A.I_act n,
      ω.1 = (2 : ℝ) ^ idx.1 ∧
      ω.2.1 ∈ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ∧
      (∀ i j : Fin (n + 2), ω.2.2 i j ∈ r15BandTileSlice SL β (A.valSel n) (A.J n) idx) ∧
      (∀ i j j' : Fin (n + 2),
        r15RowLabelOf SL (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 (ω.2.2 i j) =
        r15RowLabelOf SL (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 (ω.2.2 i j')) ∧
      (∀ i i' j : Fin (n + 2),
        r15ColLabelOf SD SL β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 (ω.2.2 i j) =
        r15ColLabelOf SD SL β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 (ω.2.2 i' j)) ∧
      (∀ i j : Fin (n + 2),
        let n_x := r15OffsetDepth ((2 : ℝ) ^ idx.1) ω.2.1
        |dyadicRescale n_x (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 (ω.2.2 i j)).1 -
          r15MainArrayZ SL β (Nat.succ_pos (n + 1)) ω ⟨j.val, by omega⟩| ≤
            4 * r15SlopeBound β A.a_ref ((2 : ℝ) ^ idx.1) ∧
        |dyadicRescale n_x (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 (ω.2.2 i j)).2 -
          r15MainArrayZ SL β (Nat.succ_pos (n + 1)) ω ⟨(n + 2) + i.val, by omega⟩| ≤
            4 * r15SlopeBound β A.a_ref ((2 : ℝ) ^ idx.1)) ∧
      (∀ k : Fin (2 * (n + 2)), r15MainArrayZ SL β (Nat.succ_pos (n + 1)) ω k ∈ Icc (0 : ℝ) 1)) ∧
    (∀ (Φ : ℝ → (Fin (2 * (n + 2)) → ℝ) → ℝ),
      Measurable (Function.uncurry Φ) → (∀ c, IsBLTest (Φ c)) →
      |∫ ω, Φ (r15OffsetC ω.1 ω.2.1) (r15MainArrayZ SL β (Nat.succ_pos (n + 1)) ω) ∂Λ -
        ∫ ω, (∫ u, Φ (r15OffsetC ω.1 ω.2.1) u ∂(unifCube (2 * (n + 2)))) ∂Λ| ≤ (1 / 2 : ℝ) ^ n) := by
  intro SL SD k_s D β Λ
  have hL_pos : 0 < ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2 := by
    have hlt_top := limitingMeanExponent_lt_top D_plus D_minus hC
    have hlt := ENNReal.toReal_strict_mono hlt_top.ne hℓ_lt
    rw [ENNReal.toReal_ofReal hℓ_nn] at hlt; linarith
  have hSel_m : MeasurableSet (A.valSel n) :=
    measurableSet_r15ValleySelection SD SL (A.hBm n) (A.hGDm n) A.C_B0 A.C₃0 A.C₄0 A.m₀0 A.a_ref (A.d_shape : ℝ) (A.ρ_n n) β
  have hZ_pos : 0 < A.Zact n := by
    have hge : (25 / 64 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2) ≤ (A.Zact n).toReal := A.hZ_ge n
    by_contra h0; push Not at h0
    have hzero : A.Zact n = 0 := nonpos_iff_eq_zero.mp h0
    rw [hzero, ENNReal.toReal_zero] at hge; linarith
  have hmain := r15StageMainArrayLaw_props SL hSel_m (Nat.succ_pos (n + 1)) (A.I_act n) (A.L_fam n)
    (A.hI_disj n)
    (fun idx hi => by
      have hs := A.hI_spec n idx hi
      exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.1, rfl, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    hZ_pos
  have hdom_all := fun (i j : Fin (n + 2)) (E : Set (LiftState Torus × ℝ)) (hE : MeasurableSet E) =>
    r15StageMainArray_entry_dom SL (A.hDom_sub n) hmain.2.2.1 i j hE
  refine ⟨hmain.1, fun σ τ => hmain.2.1 (σ, τ), hmain.2.2.1, hdom_all, ?_, ?_⟩
  · filter_upwards [hmain.2.2.2.1] with ω hω
    obtain ⟨idx, hi, hd, htrim, hmem, hR, hC, hZ_ap, hZ_in⟩ := hω
    have hs := A.hI_spec n idx hi
    rw [hs.2.2.2.2.2.2.2.2.1] at hR
    rw [hs.2.2.2.2.2.2.2.2.2.1] at hC
    refine ⟨idx, hi, hd, htrim, hmem, hR, hC, ?_, hZ_in⟩
    · intro i j
      have h1 := hZ_ap i j
      rw [hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hd] at h1
      dsimp only at h1 ⊢
      exact ⟨h1.1.trans (by linarith), h1.2.trans (by linarith)⟩
  · intro Φ hΦm hΦbl
    refine (hmain.2.2.2.2 Φ hΦm hΦbl).trans ?_
    have hsum_nn : 0 ≤ ∑ idx ∈ A.I_act n,
        (SL.ν (r15BandTileSlice SL β (A.valSel n) (A.J n) idx)).toReal * (A.L_fam n idx).totalBLSum (n + 2) :=
      Finset.sum_nonneg fun idx _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun a _ => by
          by_cases ha : (A.L_fam n idx).cellProb d a = 0
          · simp [ha]
          · exact mul_nonneg ENNReal.toReal_nonneg
              ((A.L_fam n idx).cellBLDist_bounds (Nat.succ_pos _) (Finset.mem_range.mp hd).le a ha 0).1)
    have hdiv_le : Real.log 2 / (A.Zact n).toReal ≤
        Real.log 2 / ((25 / 64 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2)) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by positivity) (A.hZ_ge n)
    exact (mul_le_mul_of_nonneg_right hdiv_le hsum_nn).trans (A.hBL_le n)

/-- **Main Theorem of Step 9b3a**: Existence of `AsymptoticMainArraySeq` under strict loss `ℓ < L_*`. -/
theorem exists_asymptotic_r15_main_arrays {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hC₂ : 0 < L.C₂) (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n)))
    {R_cap : ℕ → ℝ} (S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp) :
    Nonempty (AsymptoticMainArraySeq L SD_all S) := by
  classical
  set L_loss : ℝ := ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2
  have hL_pos : 0 < L_loss := by
    have hlt_top := limitingMeanExponent_lt_top D_plus D_minus hC
    have hlt := ENNReal.toReal_strict_mono hlt_top.ne hℓ_lt
    rw [ENNReal.toReal_ofReal hℓ_nn] at hlt; dsimp only [L_loss]; linarith
  obtain ⟨C_B0, C_T0, C₃0, C₄0, a_ref, L_cut0, m₀0, d_shape, β_seq,
      hCB6, hCT2, hL2, hC3, hC4, hm₀2, ha, hβ_pos, hβ_lim, _hm_gap, htri_all, hsel_ev⟩ :=
    exists_r15ValleySelection_and_pOnLeft hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR 0 (show 0 < L_loss / 1000 by positivity)
  have hsat := saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  have htot_ev : ∀ᶠ q in atTop,
      (valleyMeas (L.SL (S.sub' q)) (S.D_seq q) univ).toReal ≤ 2 * L_loss ∧
      valleyMeas (L.SL (S.sub' q)) (S.D_seq q) univ < ⊤ := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsat.2.1 (L_loss / 2) (by positivity)),
      S.tendsto_D.eventually_ge_atTop 1] with q hq hD1q
    have hfin : valleyMeas (L.SL (S.sub' q)) (S.D_seq q) univ < ⊤ := by
      have h1 := (map_upperPairMap_le_and_total_mass_le (L.SL (S.sub' q)) hC₂ (by norm_num : (0 : ℝ) < 1)
        (by linarith : 0 < S.D_seq q)).2.2
      have hμ_lt : highPairMeas (L.SL (S.sub' q)) 1 univ < ⊤ :=
        lt_of_le_of_lt (by
          rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]
          exact measure_mono fun r hr => hr.1) (pairMeas_univ_lt_top _)
      exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
    rw [Real.dist_eq] at hq
    have := abs_lt.mp hq
    dsimp only [L_loss] at *; exact ⟨by linarith, hfin⟩
  have hε_arm_pos : 0 < armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048 := by
    unfold armPropEps
    have : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha
    linarith
  have hβ_ev : ∀ᶠ q in atTop, β_seq q ≤ 1 / 200000 ∧ β_seq q ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048 := by
    have h1 := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hβ_lim
      (min (1 / 200000 : ℝ) (armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048))
      (lt_min (by norm_num) hε_arm_pos))
    filter_upwards [h1] with q hq
    rw [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos q)] at hq
    exact ⟨(hq.trans_le (min_le_left _ _)).le, (hq.trans_le (min_le_right _ _)).le⟩
  have hD_ev : ∀ᶠ q in atTop,
      max (max (1 : ℝ) (d_shape : ℝ)) (2 * r15ColDepthThresh C_B0 C_T0 (d_shape : ℝ) a_ref L_cut0 + 4) ≤ S.D_seq q :=
    S.tendsto_D.eventually_ge_atTop _
  have hcomb_ev : ∀ᶠ q in atTop,
      ((valleyMeas (L.SL (S.sub' q)) (S.D_seq q) univ).toReal ≤ 2 * L_loss ∧
        valleyMeas (L.SL (S.sub' q)) (S.D_seq q) univ < ⊤ ∧
        β_seq q ≤ 1 / 200000 ∧ β_seq q ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048 ∧
        max (max (1 : ℝ) (d_shape : ℝ)) (2 * r15ColDepthThresh C_B0 C_T0 (d_shape : ℝ) a_ref L_cut0 + 4) ≤ S.D_seq q) ∧
      ∃ pOnLeft : Bool,
        let k_s := ks (L.sub (S.sub' q))
        let SL := L.SL (S.sub' q)
        let SD := SD_all (S.sub' q)
        let D := S.D_seq q
        ∃ (B_lift : ℕ → Set (ℝ × ℝ)) (B_torus GoodDisk : Set Torus) (ρ_q : ℝ),
          MeasurableSet B_torus ∧ (F.sec k_s).prob B_torus = 0 ∧
          (∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0) ∧
          (∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
            p ∈ B_lift m → ∀ k_int : ℤ,
              ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
               (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1)) ∧
          (∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
            (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m) ∧
          MeasurableSet GoodDisk ∧ GoodDisk ⊆ F.goodCarrier k_s ∧
          ρ_q ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ) ∧
          (∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 1 (L_cut0 : ℝ)) ∧
          let ValSel := R15ValleySelection SD SL D B_torus GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ρ_q (β_seq q)
          let RetDom := { r : LiftState Torus × ℝ | r.1 ∈ ValSel } ∩ TrimmedOffsetDom SL
          (13 / 32 : ℝ) * L_loss ≤
            (valleyMeas SL D (RetDom ∩ { r | decide (valleyPDir (SL.H r.1) r.1.2.2 = -1) = pOnLeft })).toReal := by
    filter_upwards [htot_ev, hβ_ev, hD_ev, hsel_ev] with q ht hb hd hs
    obtain ⟨B_lift, B_torus, GoodDisk, ρ_q, hBm, hBp, hB0, hBs, hBa, hGDm, hGDs, hρ, hGD, _, ⟨pL, hpL⟩, _⟩ := hs
    refine ⟨⟨ht.1, ht.2, hb.1, hb.2, hd⟩, pL, B_lift, B_torus, GoodDisk, ρ_q,
      hBm, hBp, hB0, hBs, hBa, hGDm, hGDs, hρ, ?_, hpL⟩
    simpa only [Nat.zero_add, Nat.cast_one] using hGD
  obtain ⟨pOnLeft, q₁, hq₁_mono, hq₁_prop⟩ := exists_strictMono_const_bool hcomb_ev
  have hstage_t : ∀ t : ℕ,
      let q := q₁ t
      let k_s := ks (L.sub (S.sub' q))
      let SL := L.SL (S.sub' q)
      let SD := SD_all (S.sub' q)
      let D := S.D_seq q
      let β := β_seq q
      ∃ ch : R15StageChoice,
        let ValSel := R15ValleySelection SD SL D ch.B_torus ch.GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ch.ρ β
        let Z_act := ∑ idx ∈ ch.I_act,
          SL.ν (r15BandTileSlice SL β ValSel ch.J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)
        (2 : ℝ) ^ ch.b_min ≤ D ∧ D < (2 : ℝ) ^ (ch.b_min + 1) ∧
        ch.b_min < ch.B_max ∧ 8 < ch.J ∧
        r15ColDepthThresh C_B0 C_T0 (d_shape : ℝ) a_ref L_cut0 ≤ (2 : ℝ) ^ ch.b_min ∧
        MeasurableSet ch.B_torus ∧ (F.sec k_s).prob ch.B_torus = 0 ∧
        (∀ sh : Bool, SD.chartBadPer sh ⊆ ch.B_lift 0) ∧
        (∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
          p ∈ ch.B_lift m → ∀ k_int : ℤ,
            ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
             (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ ch.B_lift (m + 1)) ∧
        (∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ ch.B_torus →
          (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ ch.B_lift m) ∧
        (∀ z ∈ F.goodCarrier k_s, z ∉ ch.B_torus →
          let r := ((F.sec k_s).stepBound z)⁻¹
          let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
          let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
          let sh₀ : Bool := (F.sec k_s).sheet z
          let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
            let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
            let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
            (shifted.1 - base.1, shifted.2 - base.2)
          ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
            d1.1 * d2.2 - d2.1 * d1.2 = 1) ∧
        MeasurableSet ch.GoodDisk ∧ ch.GoodDisk ⊆ F.goodCarrier k_s ∧
        ch.ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ) ∧
        (∀ z₀ ∈ ch.GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 1 (L_cut0 : ℝ)) ∧
        (∀ idx₁ ∈ ch.I_act, ∀ idx₂ ∈ ch.I_act, idx₁ ≠ idx₂ →
          Disjoint (r15BandTileSlice SL β ValSel ch.J idx₁) (r15BandTileSlice SL β ValSel ch.J idx₂)) ∧
        (∀ idx ∈ ch.I_act,
          idx.1 ∈ Finset.Ico ch.b_min ch.B_max ∧ idx.2.1.pOnLeft = pOnLeft ∧ (128 : ℝ) ≤ (2 : ℝ) ^ idx.1 ∧
          0 < SL.ν (r15BandTileSlice SL β ValSel ch.J idx) ∧
          r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ⊆ Ioo ((1 / 32 : ℝ) * (2 : ℝ) ^ idx.1) (2 * (2 : ℝ) ^ idx.1) ∧
          (ch.L_fam idx).μE = (SL.ν (r15BandTileSlice SL β ValSel ch.J idx))⁻¹ • SL.ν.restrict (r15BandTileSlice SL β ValSel ch.J idx) ∧
          (ch.L_fam idx).K = r15TileDepth ((2 : ℝ) ^ idx.1) ∧
          (ch.L_fam idx).ζ = 2 * r15SlopeBound β a_ref ((2 : ℝ) ^ idx.1) ∧
          (ch.L_fam idx).R_of = r15RowLabelOf SL (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 ∧
          (ch.L_fam idx).C_of = r15ColLabelOf SD SL β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 ∧
          (ch.L_fam idx).u = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 x).1) ∧
          (ch.L_fam idx).v = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 x).2) ∧
          (ch.L_fam idx).Sfull = r15BandTileSlice SL β ValSel ch.J idx ∧
          mutInfo ((ch.L_fam idx).μE.map (fun e => ((ch.L_fam idx).R_of e, (ch.L_fam idx).C_of e))) ≠ ⊤ ∧
          r15TileDepth ((2 : ℝ) ^ ch.b_min) ≤ (ch.L_fam idx).K ∧
          (ch.L_fam idx).ζ ≤ 2 * r15SlopeBound β a_ref ((2 : ℝ) ^ ch.b_min)) ∧
        ((⋃ idx ∈ ch.I_act, r15BandTileSlice SL β ValSel ch.J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) ⊆
          valleyDom SL D) ∧
        (25 / 64 : ℝ) * L_loss ≤ Z_act.toReal ∧ Z_act < ⊤ ∧
        (∑ idx ∈ ch.I_act, (SL.ν (r15BandTileSlice SL β ValSel ch.J idx)).toReal * ((ch.L_fam idx).K : ℝ) ≤ 10 * L_loss) ∧
        (∑ idx ∈ ch.I_act, (SL.ν (r15BandTileSlice SL β ValSel ch.J idx)).toReal *
          ((mutInfo ((ch.L_fam idx).μE.map (fun e => ((ch.L_fam idx).R_of e, (ch.L_fam idx).C_of e)))).toReal +
            (2 * ((ch.L_fam idx).K : ℝ) * Real.log 2 - finEnt ((ch.L_fam idx).μE.map ((ch.L_fam idx).sqMap (ch.L_fam idx).K)))) ≤
          (4 * (2 + (ch.b_min : ℝ)) / (2 : ℝ) ^ ch.b_min) * (160000 * max 2 (5 + 24 * L.C₂) + 64 * max 2 (5 + 24 * L.C₂) + 4) +
            (2 * L_loss) * (2 * ((40 + 4 * C_T0) * (Real.log (2 + C_T0) / (2 : ℝ) ^ ch.b_min + 4 / Real.sqrt ((2 : ℝ) ^ ch.b_min)) +
              6 * (1 / Real.sqrt ((2 : ℝ) ^ ch.b_min) + β)) + (2 / Real.sqrt ((2 : ℝ) ^ ch.b_min) + 20 / (2 : ℝ) ^ ch.b_min))) := fun t => by
    obtain ⟨⟨hV_le, hω_fin, hβ_sm, hβ_arm, hD_big⟩,
        B_lift, B_torus₀, GoodDisk, ρ_t, hBm0, hBp0, hB0, hBs, hBa0, hGDm, hGDs, hρ, hGD, hpL0⟩ := hq₁_prop t
    set q := q₁ t; set k_s := ks (L.sub (S.sub' q)); set SL := L.SL (S.sub' q); set SD := SD_all (S.sub' q)
    set D := S.D_seq q; set β := β_seq q
    have hD1 : 1 ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD_big)
    have hds_le : (d_shape : ℝ) ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD_big)
    have hD_th : 2 * r15ColDepthThresh C_B0 C_T0 (d_shape : ℝ) a_ref L_cut0 + 4 ≤ D := (le_max_right _ _).trans hD_big
    have href := r15_refine_B_torus_denseGood SD SL (D := D) (GoodDisk := GoodDisk) hBm0 hBp0 C_B0 C₃0 C₄0 a_ref (d_shape : ℝ) ρ_t β m₀0
    set B_torus := B_torus₀ ∪ (F.goodCarrier k_s \ denseGoodCarrier SD)
    have hBa : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
        (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m := fun m z' hz' hnb =>
      hBa0 m z' hz' fun hb => hnb (href.2.2.1 hb)
    have hpL : (13 / 32 : ℝ) * L_loss ≤ (valleyMeas SL D
        { r : LiftState Torus × ℝ | r.1 ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ρ_t β ∧
          r ∈ TrimmedOffsetDom SL ∧ decide (valleyPDir (SL.H r.1) r.1.2.2 = -1) = pOnLeft }).toReal := by
      have heq := href.2.2.2.2.2 ({ r : LiftState Torus × ℝ | r ∈ TrimmedOffsetDom SL ∧
        decide (valleyPDir (SL.H r.1) r.1.2.2 = -1) = pOnLeft })
      have hset0 : ({ r : LiftState Torus × ℝ | r.1 ∈ R15ValleySelection SD SL D B_torus₀ GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ρ_t β } ∩
          TrimmedOffsetDom SL) ∩ { r | decide (valleyPDir (SL.H r.1) r.1.2.2 = -1) = pOnLeft } =
          { r | r ∈ TrimmedOffsetDom SL ∧ decide (valleyPDir (SL.H r.1) r.1.2.2 = -1) = pOnLeft } ∩
            { r | r.1 ∈ R15ValleySelection SD SL D B_torus₀ GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ρ_t β } := by
        ext r; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
      have hset1 : { r : LiftState Torus × ℝ | r.1 ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ρ_t β ∧
          r ∈ TrimmedOffsetDom SL ∧ decide (valleyPDir (SL.H r.1) r.1.2.2 = -1) = pOnLeft } =
          { r | r ∈ TrimmedOffsetDom SL ∧ decide (valleyPDir (SL.H r.1) r.1.2.2 = -1) = pOnLeft } ∩
            { r | r.1 ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ρ_t β } := by
        ext r; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
      dsimp only at hpL0
      rw [hset0] at hpL0; rw [hset1, ← heq]; exact hpL0
    have hDb_sp := dyadicBand_spec hD1
    let b_min : ℕ := Nat.floor (Real.log D / Real.log 2)
    have hb_eq : dyadicBand D = (2 : ℝ) ^ b_min := hDb_sp.2.2.2
    have hb_le_D : (2 : ℝ) ^ b_min ≤ D := by rw [← hb_eq]; exact hDb_sp.2.1
    have hD_lt_b : D < (2 : ℝ) ^ (b_min + 1) := by rw [pow_succ, mul_comm, ← hb_eq]; exact hDb_sp.2.2.1
    have hb_thresh : r15ColDepthThresh C_B0 C_T0 (d_shape : ℝ) a_ref L_cut0 ≤ (2 : ℝ) ^ b_min := by
      have : (2 : ℝ) ^ (b_min + 1) = 2 * (2 : ℝ) ^ b_min := by rw [pow_succ]; ring
      linarith
    obtain ⟨B_max, J, hB_gt, hJ_gt, hcut_ge⟩ := exists_finite_r15_cutoffs SL hD1 hω_fin
      (Sel := R15ValleySelection SD SL D B_torus GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ρ_t β)
      (fun x hx => by
        have hltD : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) hx.1.2.1
        have hfinx : valleySmallerRise (SL.H x) x.2.2 < ⊤ := hx.1.2.2.1
        have hbD : D < (valleySmallerRise (SL.H x) x.2.2).toReal := by
          have h1 := ENNReal.toReal_strict_mono hfinx.ne hltD
          rwa [ENNReal.toReal_ofReal (by linarith)] at h1
        have hDb_sp := dyadicBand_spec (by linarith : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal)
        let x₀ : ℝ := ρ_t * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal
        have hx₀_pos : 0 < x₀ := mul_pos (by linarith [hρ.1]) (by linarith [hDb_sp.1])
        have hx₀_lt : ENNReal.ofReal x₀ < valleySmallerRise (SL.H x) x.2.2 := by
          rw [← ENNReal.ofReal_toReal hfinx.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by nlinarith [hρ.2, hDb_sp.2.1, hDb_sp.1])
        have hgo := hx.1.2.2.2.2.2.2.1
        have hpk := lowerPair_peaks_and_piece_shape SL (by linarith) ⟨hltD, hx₀_pos, hx₀_lt⟩
          hx.1.1 hgo.1 hgo.2.2.1 hgo.2.1
        have hPdir : valleyPDir (SL.H x) x.2.2 = -1 ∨ valleyPDir (SL.H x) x.2.2 = 1 := by
          unfold valleyPDir valleyQDir; split_ifs <;> simp
        have hd_ge2 : 2 ≤ firstLowerDist (SL.H x) x.2.2 (valleyPDir (SL.H x) x.2.2) := by
          rcases hPdir with h1 | h1 <;> rw [h1]; exact hpk.1.1; exact hpk.2.1.1
        have hsp0 := sidePeakDate_spec hPdir hx.1.1 (SL.H_zero x) hd_ge2
        have hsr_ge : valleySmallerRise (SL.H x) x.2.2 ≤ sideRise (SL.H x) x.2.2 (valleyPDir (SL.H x) x.2.2) := by
          rcases hPdir with h1 | h1 <;> rw [h1]; exact min_le_left _ _; exact min_le_right _ _
        have hle_real := ENNReal.toReal_mono (by rw [← hsp0.2.1]; exact ENNReal.ofReal_ne_top) hsr_ge
        rw [← hsp0.2.1, ENNReal.toReal_ofReal hsp0.2.2.1] at hle_real
        exact ⟨hx.1.1, hltD, hfinx, hle_real⟩)
      pOnLeft b_min hb_le_D (show 0 < L_loss / 64 by positivity)
    obtain ⟨I_act, L_fam, hdisj, hspec, hdom_sub, hZ_eq, hWK, hWdef⟩ :=
      r15_multiband_dyadicLaw_family SD SL hD1 href.1 hGDm hB0 hBs hBa href.2.2.2.1
        hCB6 hCT2 hL2 ha (Nat.cast_nonneg d_shape) hds_le hρ (hβ_pos q) hβ_sm hβ_arm
        le_rfl hGD (htri_all q) hω_fin b_min B_max J hb_thresh pOnLeft
    let ValSel := R15ValleySelection SD SL D B_torus GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) ρ_t β
    have hZ_lt : (∑ idx ∈ I_act, SL.ν (r15BandTileSlice SL β ValSel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)) < ⊤ := by
      rw [hZ_eq]; exact lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin
    have hZ_ge : (25 / 64 : ℝ) * L_loss ≤
        (∑ idx ∈ I_act, SL.ν (r15BandTileSlice SL β ValSel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)).toReal := by
      rw [hZ_eq]; linarith
    have hCtot_le : max 2 (pairMeas SL univ).toReal ≤ max 2 (5 + 24 * L.C₂) := by
      refine max_le_max_left 2 ?_
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (pairMeas_univ_le_five_add SL)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    refine ⟨⟨B_lift, B_torus, GoodDisk, ρ_t, b_min, B_max, J, I_act, L_fam⟩,
      hb_le_D, hD_lt_b, hB_gt, hJ_gt, hb_thresh, href.1, href.2.1, hB0, hBs, hBa, href.2.2.2.1,
      hGDm, hGDs, hρ, hGD, hdisj, hspec, hdom_sub, hZ_ge, hZ_lt,
      hWK.trans (by linarith), hWdef.trans ?_⟩
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b_min := by positivity
    have hlogCT_nn : 0 ≤ Real.log (2 + C_T0) := Real.log_nonneg (by linarith)
    have hC1_le : (4 * (2 + (b_min : ℝ)) / (2 : ℝ) ^ b_min) *
          (160000 * max 2 (pairMeas SL univ).toReal + 64 * max 2 (pairMeas SL univ).toReal + 4) ≤
        (4 * (2 + (b_min : ℝ)) / (2 : ℝ) ^ b_min) *
          (160000 * max 2 (5 + 24 * L.C₂) + 64 * max 2 (5 + 24 * L.C₂) + 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hC2_le : (valleyMeas SL D univ).toReal *
          (2 * ((40 + 4 * C_T0) * (Real.log (2 + C_T0) / (2 : ℝ) ^ b_min + 4 / Real.sqrt ((2 : ℝ) ^ b_min)) +
            6 * (1 / Real.sqrt ((2 : ℝ) ^ b_min) + β)) + (2 / Real.sqrt ((2 : ℝ) ^ b_min) + 20 / (2 : ℝ) ^ b_min)) ≤
        (2 * L_loss) *
          (2 * ((40 + 4 * C_T0) * (Real.log (2 + C_T0) / (2 : ℝ) ^ b_min + 4 / Real.sqrt ((2 : ℝ) ^ b_min)) +
            6 * (1 / Real.sqrt ((2 : ℝ) ^ b_min) + β)) + (2 / Real.sqrt ((2 : ℝ) ^ b_min) + 20 / (2 : ℝ) ^ b_min)) := by
      have hβ0 := (hβ_pos q).le
      exact mul_le_mul_of_nonneg_right hV_le (by positivity)
    linarith
  let ch_t : ℕ → R15StageChoice := fun t => Classical.choose (hstage_t t)
  have hsp_t := fun t => Classical.choose_spec (hstage_t t)
  have hb_min_top : Tendsto (fun t => (ch_t t).b_min) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hD_top : Tendsto (fun t => S.D_seq (q₁ t)) atTop atTop := S.tendsto_D.comp hq₁_mono.tendsto_atTop
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hD_top.eventually_ge_atTop ((2 : ℝ) ^ (M + 1)))
    refine ⟨T₀, fun t ht => ?_⟩
    have h1 := hT₀ t ht
    have h2 : S.D_seq (q₁ t) < (2 : ℝ) ^ ((ch_t t).b_min + 1) := (hsp_t t).2.1
    by_contra hlt; push Not at hlt
    have hpow : (2 : ℝ) ^ ((ch_t t).b_min + 1) ≤ (2 : ℝ) ^ (M + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hβ_t_lim : Tendsto (fun t => β_seq (q₁ t)) atTop (𝓝 0) := hβ_lim.comp hq₁_mono.tendsto_atTop
  let w_t : ∀ t, R15BandTileIdx → ℝ := fun t idx =>
    ((L.SL (S.sub' (q₁ t))).ν (r15BandTileSlice (L.SL (S.sub' (q₁ t))) (β_seq (q₁ t))
      (R15ValleySelection (SD_all (S.sub' (q₁ t))) (L.SL (S.sub' (q₁ t))) (S.D_seq (q₁ t))
        (ch_t t).B_torus (ch_t t).GoodDisk C_B0 C₃0 C₄0 m₀0 a_ref (d_shape : ℝ) (ch_t t).ρ (β_seq (q₁ t)))
      (ch_t t).J idx)).toReal
  have hBL_tendsto : ∀ (m : ℕ), 0 < m →
      Tendsto (fun t => ∑ idx ∈ (ch_t t).I_act, w_t t idx * ((ch_t t).L_fam idx).totalBLSum m) atTop (𝓝 0) := fun m hm => by
    have _ : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
    have _ : Nonempty (LiftState Torus) := ⟨(fun _ => 0, fun _ => (1, 0), fun _ => 0)⟩
    have _ : Nonempty R15RowLabel := ⟨(0, 0, 0)⟩
    have hw_pos : ∀ t, ∀ idx ∈ (ch_t t).I_act, 0 < w_t t idx := fun t idx hi => by
      have _ := (L.SL (S.sub' (q₁ t))).isProb
      exact ENNReal.toReal_pos ((hsp_t t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hi).2.2.2.1.ne' (measure_ne_top _ _)
    have hK_inf : ∀ N : ℕ, ∀ᶠ t in atTop, ∀ idx ∈ (ch_t t).I_act, N ≤ ((ch_t t).L_fam idx).K := fun N => by
      have ht_top : Tendsto (fun t => r15TileDepth ((2 : ℝ) ^ (ch_t t).b_min)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        have hD_top : Tendsto (fun t => (2 : ℝ) ^ (ch_t t).b_min) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hb_min_top
        obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hD_top.eventually_ge_atTop ((M : ℝ) * Real.log 2))
        refine ⟨T₀, fun t ht => ?_⟩
        unfold r15TileDepth
        have h1 : (M : ℝ) ≤ 3 * (2 : ℝ) ^ (ch_t t).b_min / Real.log 2 := by
          have h2 : (M : ℝ) ≤ (2 : ℝ) ^ (ch_t t).b_min / Real.log 2 :=
            (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (hT₀ t ht)
          exact h2.trans (div_le_div_of_nonneg_right
            (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (ch_t t).b_min])
            (Real.log_pos (by norm_num)).le)
        exact_mod_cast h1.trans (Nat.le_ceil _)
      filter_upwards [ht_top.eventually_ge_atTop N] with t ht idx hi
      exact ht.trans ((hsp_t t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hζ_sup : ∀ ε > 0, ∀ᶠ t in atTop, ∀ idx ∈ (ch_t t).I_act, ((ch_t t).L_fam idx).ζ < ε := fun ε hε => by
      have hD_top : Tendsto (fun t => (2 : ℝ) ^ (ch_t t).b_min) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hb_min_top
      have hζ_lim : Tendsto (fun t => 2 * r15SlopeBound (β_seq (q₁ t)) a_ref ((2 : ℝ) ^ (ch_t t).b_min)) atTop (𝓝 0) := by
        have hγ : 0 < armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 512 := by
          unfold armPropEps; have : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha; linarith
        have h1 : Tendsto (fun t => Real.exp (-(1 / 2 : ℝ) * r15LD (β_seq (q₁ t)) ((2 : ℝ) ^ (ch_t t).b_min))) atTop (𝓝 0) := by
          refine squeeze_zero (g := fun t => Real.exp (-(1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (ch_t t).b_min)))
            (fun t => (Real.exp_pos _).le) (fun t => Real.exp_le_exp.mpr (by
              unfold r15LD
              have : 0 ≤ β_seq (q₁ t) * (2 : ℝ) ^ (ch_t t).b_min := mul_nonneg (hβ_pos _).le (by positivity)
              linarith)) ?_
          have hrt : Tendsto (fun t => Real.sqrt ((2 : ℝ) ^ (ch_t t).b_min)) atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hD_top |>.congr fun t => (Real.sqrt_eq_rpow _).symm
          exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (hrt.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))).congr fun t => by
              change Real.exp (-(1 / 2 * Real.sqrt ((2 : ℝ) ^ (ch_t t).b_min))) = _; congr 1; ring
        have h2 : Tendsto (fun t => Real.exp (-armPropEps ((2 - (1 + 1 / a_ref)) / 4) * ((2 : ℝ) ^ (ch_t t).b_min / 512))) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hD_top.const_mul_atTop hγ))).congr fun t => by
            change Real.exp (-(armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 512 * (2 : ℝ) ^ (ch_t t).b_min)) = _; congr 1; ring
        have h3 : Tendsto (fun t => Real.exp (-(1 / 2000 : ℝ) * (2 : ℝ) ^ (ch_t t).b_min)) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hD_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2000)))).congr fun t => by
            change Real.exp (-(1 / 2000 * (2 : ℝ) ^ (ch_t t).b_min)) = _; congr 1; ring
        simpa [r15SlopeBound] using ((h1.add h2).add h3).const_mul 2
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hζ_lim ε hε)] with t ht idx hi
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by norm_num) (r15SlopeBound_pos _ _ _))] at ht
      exact ((hsp_t t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans_lt ht
    have hdef_zero : Tendsto (fun t => ∑ idx ∈ (ch_t t).I_act, w_t t idx *
        ((mutInfo (((ch_t t).L_fam idx).μE.map (fun e => (((ch_t t).L_fam idx).R_of e, ((ch_t t).L_fam idx).C_of e)))).toReal +
          (2 * (((ch_t t).L_fam idx).K : ℝ) * Real.log 2 - finEnt (((ch_t t).L_fam idx).μE.map (((ch_t t).L_fam idx).sqMap ((ch_t t).L_fam idx).K)))))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun t => Finset.sum_nonneg fun idx hi => mul_nonneg (hw_pos t idx hi).le
        (add_nonneg ENNReal.toReal_nonneg (by
          have _ : IsProbabilityMeasure (((ch_t t).L_fam idx).μE.map (((ch_t t).L_fam idx).sqMap ((ch_t t).L_fam idx).K)) :=
            ⟨by rw [Measure.map_apply (((ch_t t).L_fam idx).measurable_sqMap _) MeasurableSet.univ]; exact measure_univ⟩
          have hle := finEnt_le_log_card (((ch_t t).L_fam idx).μE.map (((ch_t t).L_fam idx).sqMap ((ch_t t).L_fam idx).K))
          have hc : Real.log (Fintype.card (Fin (2 ^ ((ch_t t).L_fam idx).K) × Fin (2 ^ ((ch_t t).L_fam idx).K)) : ℝ) =
              2 * (((ch_t t).L_fam idx).K : ℝ) * Real.log 2 := by
            have h1 : (Fintype.card (Fin (2 ^ ((ch_t t).L_fam idx).K) × Fin (2 ^ ((ch_t t).L_fam idx).K)) : ℝ) =
                (2 : ℝ) ^ (2 * ((ch_t t).L_fam idx).K) := by simp [Fintype.card_prod, ← pow_add, two_mul]
            rw [h1, Real.log_pow]; push_cast; ring
          rw [hc] at hle; linarith)))
        (fun t => (hsp_t t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        (tendsto_multiband_def_bound hb_min_top hβ_t_lim)
    exact (r13_shared_label_dyadic_rectangles hm (fun t => (ch_t t).I_act) w_t (fun t => (ch_t t).L_fam)
      hw_pos (10 * L_loss) (by positivity)
      (fun t => (hsp_t t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hK_inf hζ_sup
      (Eventually.of_forall fun t idx hi => ((hsp_t t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hi).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hdef_zero).1
  have hdiag_step : ∀ (n T_lo : ℕ), ∃ t ≥ T_lo,
      (2 : ℝ) ^ (n + 40) ≤ (2 : ℝ) ^ (ch_t t).b_min ∧
      (Real.log 2 / ((25 / 64 : ℝ) * L_loss)) *
        (∑ idx ∈ (ch_t t).I_act, w_t t idx * ((ch_t t).L_fam idx).totalBLSum (n + 2)) ≤ (1 / 2 : ℝ) ^ n := fun n T_lo => by
    have h1 := hb_min_top.eventually_ge_atTop (n + 40)
    have h2 : ∀ᶠ t in atTop, dist ((Real.log 2 / ((25 / 64 : ℝ) * L_loss)) *
        (∑ idx ∈ (ch_t t).I_act, w_t t idx * ((ch_t t).L_fam idx).totalBLSum (n + 2))) 0 < (1 / 2 : ℝ) ^ n := by
      have hm := (hBL_tendsto (n + 2) (Nat.succ_pos _)).const_mul (Real.log 2 / ((25 / 64 : ℝ) * L_loss))
      rw [mul_zero] at hm
      exact Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hm ((1 / 2 : ℝ) ^ n) (by positivity))
    obtain ⟨t, htb, ht_bl, ht_ge⟩ := (h1.and (h2.and (eventually_ge_atTop T_lo))).exists
    rw [Real.dist_eq, sub_zero] at ht_bl
    refine ⟨t, ht_ge, pow_le_pow_right₀ (by norm_num) htb, (le_abs_self _).trans ht_bl.le⟩
  let nextT : ℕ → ℕ → ℕ := fun n T_lo => Classical.choose (hdiag_step n T_lo)
  have hnextT := fun n T_lo => Classical.choose_spec (hdiag_step n T_lo)
  let t_diag : ℕ → ℕ := Nat.rec (nextT 0 0) fun k prev => nextT (k + 1) (prev + 1)
  have ht_mono : StrictMono t_diag := strictMono_nat_of_lt_succ fun k => by
    change t_diag k < nextT (k + 1) (t_diag k + 1)
    have hge : t_diag k + 1 ≤ nextT (k + 1) (t_diag k + 1) := (hnextT (k + 1) (t_diag k + 1)).1
    omega
  have ht_spec : ∀ n, (2 : ℝ) ^ (n + 40) ≤ (2 : ℝ) ^ (ch_t (t_diag n)).b_min ∧
      (Real.log 2 / ((25 / 64 : ℝ) * L_loss)) *
        (∑ idx ∈ (ch_t (t_diag n)).I_act, w_t (t_diag n) idx * ((ch_t (t_diag n)).L_fam idx).totalBLSum (n + 2)) ≤
        (1 / 2 : ℝ) ^ n := fun n => by
    cases n with
    | zero => exact (hnextT 0 0).2
    | succ k => exact (hnextT (k + 1) (t_diag k + 1)).2
  exact ⟨{
    pOnLeft := pOnLeft
    C_B0 := C_B0, C_T0 := C_T0, C₃0 := C₃0, C₄0 := C₄0, a_ref := a_ref
    L_cut0 := L_cut0, m₀0 := m₀0, d_shape := d_shape, β_seq := β_seq
    sub₀ := fun n => q₁ (t_diag n)
    B_lift := fun n => (ch_t (t_diag n)).B_lift
    B_torus := fun n => (ch_t (t_diag n)).B_torus
    GoodDisk := fun n => (ch_t (t_diag n)).GoodDisk
    ρ_n := fun n => (ch_t (t_diag n)).ρ
    b_min := fun n => (ch_t (t_diag n)).b_min
    B_max := fun n => (ch_t (t_diag n)).B_max
    J := fun n => (ch_t (t_diag n)).J
    I_act := fun n => (ch_t (t_diag n)).I_act
    L_fam := fun n => (ch_t (t_diag n)).L_fam
    hCB6 := hCB6, hCT2 := hCT2, hL2 := hL2, hC3 := hC3, hC4 := hC4, hm₀2 := hm₀2, ha := ha
    hβ_pos := hβ_pos, hβ_lim := hβ_lim, hsub₀_mono := hq₁_mono.comp ht_mono
    htri_all := fun n => htri_all (q₁ (t_diag n))
    hD1 := fun n => (le_max_left _ _).trans ((le_max_left _ _).trans (hq₁_prop (t_diag n)).1.2.2.2.2)
    hds_le := fun n => (le_max_right _ _).trans ((le_max_left _ _).trans (hq₁_prop (t_diag n)).1.2.2.2.2)
    hβ_sm := fun n => (hq₁_prop (t_diag n)).1.2.2.1
    hβ_arm := fun n => (hq₁_prop (t_diag n)).1.2.2.2.1
    hb_lt := fun n => (hsp_t (t_diag n)).2.2.1
    hJ_gt := fun n => (hsp_t (t_diag n)).2.2.2.1
    hb_grow := fun n => (ht_spec n).1
    hb_thresh := fun n => (hsp_t (t_diag n)).2.2.2.2.1
    hBm := fun n => (hsp_t (t_diag n)).2.2.2.2.2.1
    hB_prob := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.1
    hB0 := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.1
    hB_step := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.1
    hB_avoid := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.1
    hdet_step := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.1
    hGDm := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.1
    hGD_sub := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.2.1
    hρ := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hGD := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hI_disj := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hI_spec := fun n idx hi => by
      have hs := (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hi
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hDom_sub := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hZ_ge := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hZ_lt := fun n => (hsp_t (t_diag n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hBL_le := fun n => (ht_spec n).2
  }⟩

end

end SmallParameterStandardMap.TwoPeak.R18
