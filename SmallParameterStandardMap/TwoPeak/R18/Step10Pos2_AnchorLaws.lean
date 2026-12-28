module

public import SmallParameterStandardMap.TwoPeak.R18.Step10Pos1b_UniformPrefix
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

/-!
# R18 Step 10. Law of the fresh marked positions

We rescale the two independent uniform lists conditionally on their anchors, and
pass permutation invariance to the joint limit before applying measurable encodings.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

namespace AnchorPosLimit

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  {Ω : Type*} [MeasurableSpace Ω] {A : AsymptoticMainArraySeq L SD_all S}
  {π : Measure Ω} [IsProbabilityMeasure π] {sub : ℕ → ℕ}
  {M : ∀ n, Ω → MainOmega (sub n)} {c : Ω → ℝ} {u v : ℕ → Ω → ℝ}

/-! ## Affine rescaling of open cubes -/

private lemma rescale {N : ℕ} {r : ℝ} (hr : 0 < r) (a : ℝ) (ψ : (Fin N → ℝ) → ℝ) :
    (∫ z, ψ (fun i => r * (z i - a)) ∂unifCube N) =
      (r * (1 - a) - -r * a) ^ (-(N : ℤ)) *
        ∫ z in Set.pi Set.univ (fun _ : Fin N => Ioo (-r * a) (r * (1 - a))), ψ z := by
  let D := Set.pi Set.univ (fun _ : Fin N => Ioo (0 : ℝ) 1)
  let E := Set.pi Set.univ (fun _ : Fin N => Ioo (-r * a) (r * (1 - a)))
  let d : Fin N → ℝ := fun _ => -a
  let T : (Fin N → ℝ) → (Fin N → ℝ) := fun z => r • (z + d)
  have hD : MeasurableSet D := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hvol : unifCube N = volume.restrict D := by
    rw [cube_pi, volume_pi, Measure.restrict_pi_pi]
  have hpre : T ⁻¹' E = D := by
    ext z
    simp only [mem_preimage, D, E, mem_univ_pi, mem_Ioo, T, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      d, neg_mul, ← mul_neg, sub_eq_add_neg, mul_lt_mul_iff_right₀ hr, lt_add_iff_pos_left,
      add_lt_add_iff_right]
  have hlen : r * (1 - a) - -r * a = r := by ring
  calc
    _ = ∫ z, E.indicator ψ (T z) := by
      rw [hvol, ← integral_indicator hD]
      apply integral_congr_ae
      filter_upwards with z
      rw [← Set.indicator_comp_right T, hpre]
      simp only [Function.comp_def, T, Pi.smul_def, Pi.add_def, d, sub_eq_add_neg, smul_eq_mul]
    _ = ∫ z, E.indicator ψ (r • z) :=
      integral_add_right_eq_self (fun z => E.indicator ψ (r • z)) d
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume (E.indicator ψ) r (hR := hr.le),
        integral_indicator hE, hlen, zpow_neg, zpow_natCast, Module.finrank_pi, Fintype.card_fin,
        smul_eq_mul]

/-- Conditional uniformity in exactly the bounded measurable form of the realization. -/
theorem positions_cond_uniform (H : AnchorPosLimit A π sub M c u v)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (N : ℕ) (φ : ℝ × ℝ × ℝ × ℝ → ℝ) (ψ_s ψ_t : (Fin N → ℝ) → ℝ)
    (hφ : Measurable φ) (hs : Measurable ψ_s) (ht : Measurable ψ_t)
    (h₀ : ∃ B₀ : ℝ, ∀ iv, |φ iv| ≤ B₀)
    (h₁ : ∃ B₁ : ℝ, ∀ xs, |ψ_s xs| ≤ B₁ ∧ |ψ_t xs| ≤ B₁) :
    (∫ ω, φ (-c ω * v 0 ω, c ω * (1 - v 0 ω), -c ω * u 0 ω, c ω * (1 - u 0 ω)) *
      ψ_s (fun i => c ω * (v (i.val + 1) ω - v 0 ω)) *
      ψ_t (fun j => c ω * (u (j.val + 1) ω - u 0 ω)) ∂π) =
    ∫ ω, φ (-c ω * v 0 ω, c ω * (1 - v 0 ω), -c ω * u 0 ω, c ω * (1 - u 0 ω)) *
      ((c ω * (1 - v 0 ω) - -c ω * v 0 ω) ^ (-(N : ℤ)) *
        ∫ xs in Set.pi Set.univ (fun _ : Fin N => Ioo (-c ω * v 0 ω) (c ω * (1 - v 0 ω))), ψ_s xs) *
      ((c ω * (1 - u 0 ω) - -c ω * u 0 ω) ^ (-(N : ℤ)) *
        ∫ xt in Set.pi Set.univ (fun _ : Fin N => Ioo (-c ω * u 0 ω) (c ω * (1 - u 0 ω))), ψ_t xt) ∂π := by
  obtain ⟨B₀, hB₀⟩ := h₀
  obtain ⟨B₁, hB₁⟩ := h₁
  let B := fun ω => (c ω, v 0 ω, u 0 ω)
  let ρ := (unifCube N).prod (unifCube N)
  let f : (ℝ × ℝ × ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p =>
    let r := p.1.1
    let a := p.1.2.1
    let b := p.1.2.2
    φ (-r * a, r * (1 - a), -r * b, r * (1 - b)) *
      ψ_s (fun i => r * (p.2.1 i - a)) * ψ_t (fun i => r * (p.2.2 i - b))
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hp : MeasurePreserving (Prod.map B id) (π.prod ρ) ((π.map B).prod ρ) :=
    (show MeasurePreserving B π (π.map B) from
      ⟨H.meas_c.prodMk ((H.meas_v 0).prodMk (H.meas_u 0)), rfl⟩).prod (MeasurePreserving.id ρ)
  have hi : Integrable f ((π.map B).prod ρ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (B₀ * B₁ * B₁) (ae_of_all _ fun p => ?_)
    have hB := (abs_nonneg _).trans (hB₀ 0)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hB₀ _) (hB₁ _).1 (abs_nonneg _) hB) (hB₁ _).2
      (abs_nonneg _) (mul_nonneg hB ((abs_nonneg _).trans (hB₁ 0).1))
  refine (integral_of_mp (H.fresh_law hℓ_nn hℓ_lt N) hm).trans ?_
  rw [← integral_of_mp hp hm, integral_prod (fun p => f (Prod.map B id p))
    (hp.integrable_comp_of_integrable hi)]
  apply integral_congr_ae
  filter_upwards [H.scale_mem hℓ_nn hℓ_lt] with ω hc
  have hr := zero_lt_one.trans_le hc.1
  dsimp only [B, f, Prod.map, id, ρ, Function.comp_apply]
  rw [integral_prod_mul (fun xs : Fin N → ℝ => φ _ * ψ_s (fun i => c ω * (xs i - v 0 ω)))
    (fun xt : Fin N → ℝ => ψ_t (fun i => c ω * (xt i - u 0 ω))), integral_const_mul,
    rescale hr (v 0 ω) ψ_s, rescale hr (u 0 ω) ψ_t]

/-! ## Permutations of the nonanchor indices -/

private def permArray {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 2))) (w : MainOmega n) : MainOmega n :=
  (w.1, w.2.1, fun i j => w.2.2 (σ i) (τ j))

/-- Fixing the anchor preserves the tag used to compute every coordinate. Each
individual column or row average then changes only by reindexing one finite sum. -/
private lemma perm_pos (A : AsymptoticMainArraySeq L SD_all S) {n : ℕ}
    {σ τ : Equiv.Perm (Fin (n + 2))} (hσ : σ 0 = 0) (hτ : τ 0 = 0)
    (w : MainOmega n) (i : Fin (n + 2)) :
    A.posU n i.val (permArray σ τ w) = A.posU n (τ i).val w ∧
    A.posV n i.val (permArray σ τ w) = A.posV n (σ i).val w := by
  have hz : (⟨0, Nat.succ_pos (n + 1)⟩ : Fin (n + 2)) = 0 := rfl
  simp only [AsymptoticMainArraySeq.posU, AsymptoticMainArraySeq.posV, AsymptoticMainArraySeq.posZ,
    r15MainArrayZ, permArray, hz, hσ, hτ, arrayCoordAvg, Fin.isLt, ↓reduceDIte,
    Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Fin.eta]
  constructor
  · congr 1
    exact Fintype.sum_equiv σ _ _ fun _ => rfl
  · congr 1
    exact Fintype.sum_equiv τ _ _ fun _ => rfl

variable {E : Type*} [MeasurableSpace E] {N : ℕ}

private abbrev Raw (N : ℕ) (E : Type*) :=
  (ℝ × ℝ × ℝ) × (Fin N → ℝ × E) × (Fin N → ℝ × E)

private def raw {X : Type*} (C' : X → ℝ) (U V : ℕ → X → ℝ) (P Q : ℕ → X → E)
    (σ τ : Equiv.Perm (Fin N)) (x : X) : Raw N E :=
  ((C' x, V 0 x, U 0 x),
    (fun i => (V ((σ i).val + 1) x, P (σ i).val x)),
    fun j => (U ((τ j).val + 1) x, Q (τ j).val x))

private lemma meas_raw {X : Type*} [MeasurableSpace X] {C' : X → ℝ}
    {U V : ℕ → X → ℝ} {P Q : ℕ → X → E}
    (hc : Measurable C') (hu : ∀ i, Measurable (U i)) (hv : ∀ i, Measurable (V i))
    (hp : ∀ i, Measurable (P i)) (hq : ∀ i, Measurable (Q i)) (σ τ : Equiv.Perm (Fin N)) :
    Measurable (raw C' U V P Q σ τ) :=
  (hc.prodMk ((hv 0).prodMk (hu 0))).prodMk
    ((measurable_pi_iff.mpr fun i : Fin N => (hv ((σ i).val + 1)).prodMk (hp (σ i).val)).prodMk
      (measurable_pi_iff.mpr fun j : Fin N => (hu ((τ j).val + 1)).prodMk (hq (τ j).val)))

private def stageRaw (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ)
    (mark : LiftState Torus × ℝ → E) (σ τ : Equiv.Perm (Fin N)) : MainOmega n → Raw N E :=
  raw r15MainC (A.posU n) (A.posV n)
    (fun i w => mark (r15AnchorCell (i+1) 0 w))
    (fun j w => mark (r15AnchorCell 0 (j+1) w)) σ τ

private lemma meas_stageRaw (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ)
    {mark : LiftState Torus × ℝ → E} (hm : Measurable mark) (σ τ : Equiv.Perm (Fin N)) :
    Measurable (stageRaw A n mark σ τ) :=
  meas_raw (measurable_r15MainC n) (A.measurable_posU n) (A.measurable_posV n)
    (fun i => hm.comp (measurable_r15AnchorCell n (i+1) 0))
    (fun j => hm.comp (measurable_r15AnchorCell n 0 (j+1))) σ τ

private def nextEmb {n : ℕ} (hn : N ≤ n + 1) : Fin N ↪ Fin (n+2) :=
  ⟨fun i => ⟨i.val + 1, by omega⟩, fun i j h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩

private lemma extend_perm {n : ℕ} (hn : N ≤ n + 1) (ρ : Equiv.Perm (Fin N)) :
    ∃ s : Equiv.Perm (Fin (n+2)), s 0 = 0 ∧ ∀ i, s (nextEmb hn i) = nextEmb hn (ρ i) := by
  have hz : 0 ∉ Set.range (nextEmb hn) := by
    rintro ⟨i, hi⟩
    exact Nat.succ_ne_zero _ (congrArg Fin.val hi)
  exact ⟨ρ.viaEmbedding _, ρ.viaEmbedding_apply_of_notMem _ 0 hz, ρ.viaEmbedding_apply _⟩

private lemma perm_cell {n : ℕ} (s t : Equiv.Perm (Fin (n+2))) (w : MainOmega n)
    (i j : Fin (n+2)) : r15AnchorCell i.val j.val (permArray s t w) =
      r15AnchorCell (s i).val (t j).val w := by
  simp only [r15AnchorCell, permArray, Fin.isLt, ↓reduceDIte]

omit [MeasurableSpace E] in
private lemma stageRaw_comp (A : AsymptoticMainArraySeq L SD_all S)
    {n : ℕ} (hn : N ≤ n + 1) (mark : LiftState Torus × ℝ → E) (σ τ : Equiv.Perm (Fin N))
    {s t : Equiv.Perm (Fin (n+2))} (hs : s 0 = 0) (ht : t 0 = 0)
    (hsi : ∀ i, s (nextEmb hn i) = nextEmb hn (σ i))
    (htj : ∀ i, t (nextEmb hn i) = nextEmb hn (τ i)) :
    stageRaw A n mark (1 : Equiv.Perm (Fin N)) 1 ∘ permArray s t = stageRaw A n mark σ τ := by
  funext w
  have h0 := perm_pos A hs ht w 0
  rw [hs, ht] at h0
  have hv (i : Fin N) : (nextEmb hn i).val = i.val + 1 := rfl
  simp only [Function.comp_apply, stageRaw, raw, Equiv.Perm.one_apply, Prod.mk.injEq]
  refine ⟨⟨rfl, h0.2, h0.1⟩, funext fun i => ?_, funext fun j => ?_⟩
  · have hi := (perm_pos A hs ht w (nextEmb hn i)).2
    have hm := perm_cell s t w (nextEmb hn i) 0
    rw [hsi, hv, hv] at hi
    rw [hsi, ht, hv, hv, Fin.val_zero] at hm
    exact congrArg₂ Prod.mk hi (congrArg mark hm)
  · have hj := (perm_pos A hs ht w (nextEmb hn j)).1
    have hm := perm_cell s t w 0 (nextEmb hn j)
    rw [htj, hv, hv] at hj
    rw [htj, hs, hv, hv, Fin.val_zero] at hm
    exact congrArg₂ Prod.mk hj (congrArg mark hm)

private lemma permArray_mp (A : AsymptoticMainArraySeq L SD_all S)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {n : ℕ} (s t : Equiv.Perm (Fin (n+2))) :
    MeasurePreserving (permArray s t) (A.mainLaw n) (A.mainLaw n) :=
  ⟨measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_pi_iff.mpr fun _ =>
    measurable_pi_iff.mpr fun _ => measurable_snd.snd.eval.eval)),
    (A.mainLaw_props hℓ_nn hℓ_lt n).2.1 s t⟩

private lemma perm_raw (A : AsymptoticMainArraySeq L SD_all S)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {n : ℕ} (hn : N ≤ n + 1) {mark : LiftState Torus × ℝ → E} (hm : Measurable mark)
    (σ τ : Equiv.Perm (Fin N)) :
    (A.mainLaw n).map (stageRaw A n mark σ τ) =
      (A.mainLaw n).map (stageRaw A n mark (1 : Equiv.Perm (Fin N)) 1) := by
  obtain ⟨s, hs, hsi⟩ := extend_perm hn σ
  obtain ⟨t, ht, htj⟩ := extend_perm hn τ
  have hperm := permArray_mp A hℓ_nn hℓ_lt s t
  have heq := stageRaw_comp A hn mark σ τ hs ht hsi htj
  rw [← heq, ← Measure.map_map (meas_stageRaw A n hm _ _) hperm.measurable, hperm.map_eq]

/-- Separate exchangeability including the intervals, with an arbitrary measurable
encoding on each of the two types of anchor records. Only the raw records need to
converge. The encodings are applied after identifying the limit laws. -/
theorem exchangeable_marks [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    (H : AnchorPosLimit A π sub M c u v)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (mark : ℕ → LiftState Torus × ℝ → E) (hm : ∀ n, Measurable (mark n))
    (P Q : ℕ → Ω → E) (hP : ∀ i, Measurable (P i)) (hQ : ∀ j, Measurable (Q j))
    (hlimP : ∀ i, ∀ᵐ ω ∂π, Tendsto
      (fun n => mark (sub n) (r15AnchorCell (i+1) 0 (M n ω))) atTop (𝓝 (P i ω)))
    (hlimQ : ∀ j, ∀ᵐ ω ∂π, Tendsto
      (fun n => mark (sub n) (r15AnchorCell 0 (j+1) (M n ω))) atTop (𝓝 (Q j ω)))
    (encP encQ : E → CrossingCode) (hmP : Measurable encP) (hmQ : Measurable encQ)
    (N : ℕ) (σ τ : Equiv.Perm (Fin N))
    (T : Set ((ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × CrossingCode) × (Fin N → ℝ × CrossingCode)))
    (hT : MeasurableSet T) :
    π {ω | ((-c ω * v 0 ω, c ω * (1 - v 0 ω), -c ω * u 0 ω, c ω * (1 - u 0 ω)),
      (fun i => (c ω * (v ((σ i).val + 1) ω - v 0 ω), encP (P (σ i).val ω))),
      (fun j => (c ω * (u ((τ j).val + 1) ω - u 0 ω), encQ (Q (τ j).val ω)))) ∈ T} =
    π {ω | ((-c ω * v 0 ω, c ω * (1 - v 0 ω), -c ω * u 0 ω, c ω * (1 - u 0 ω)),
      (fun i => (c ω * (v (i.val + 1) ω - v 0 ω), encP (P i.val ω))),
      (fun j => (c ω * (u (j.val + 1) ω - u 0 ω), encQ (Q j.val ω)))) ∈ T} := by
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  let X := raw c u v P Q (N := N)
  let Y (s t : Equiv.Perm (Fin N)) (n : ℕ) := stageRaw A (sub n) (mark (sub n)) s t ∘ M n
  have hX (s t) : Measurable (X s t) := meas_raw H.meas_c H.meas_u H.meas_v hP hQ s t
  have hY (s t n) : Measurable (Y s t n) :=
    (meas_stageRaw A (sub n) (hm _) s t).comp (H.law n).measurable
  have hl (s t) : ∀ᵐ ω ∂π, Tendsto (fun n => Y s t n ω) atTop (𝓝 (X s t ω)) := by
    filter_upwards [H.lim_c, ae_all_iff.mpr H.lim_u, ae_all_iff.mpr H.lim_v,
      ae_all_iff.mpr hlimP, ae_all_iff.mpr hlimQ] with ω hc hu hv hp hq
    exact (hc.prodMk_nhds ((hv 0).prodMk_nhds (hu 0))).prodMk_nhds
      ((tendsto_pi_nhds.mpr fun i : Fin N => (hv ((s i).val + 1)).prodMk_nhds (hp (s i).val)).prodMk_nhds
        (tendsto_pi_nhds.mpr fun j : Fin N => (hu ((t j).val + 1)).prodMk_nhds (hq (t j).val)))
  have hmap : π.map (X σ τ) = π.map (X 1 1) := by
    refine map_eq_of_tests (hX σ τ) (hX 1 1) (hY σ τ) (hY 1 1) (hl σ τ) (hl 1 1)
      (ε := fun _ => 0) tendsto_const_nhds ?_
    intro φ hφ _
    filter_upwards [H.mono.tendsto_atTop.eventually (eventually_ge_atTop N)] with n hn
    have he (s t : Equiv.Perm (Fin N)) : π.map (Y s t n) =
        (A.mainLaw (sub n)).map (stageRaw A (sub n) (mark (sub n)) s t) := by
      rw [← (H.law n).map_eq, Measure.map_map (meas_stageRaw A _ (hm _) s t) (H.law n).measurable]
    have hφ' := hφ.continuous.measurable
    rw [← integral_map (hY σ τ n).aemeasurable hφ'.aestronglyMeasurable,
      ← integral_map (hY 1 1 n).aemeasurable hφ'.aestronglyMeasurable, he, he,
      perm_raw A hℓ_nn hℓ_lt (by omega : N ≤ sub n + 1) (hm _) σ τ, sub_self, abs_zero]
  let enc := fun x : Raw N E =>
    let r := x.1.1
    let a := x.1.2.1
    let b := x.1.2.2
    ((-r * a, r * (1 - a), -r * b, r * (1 - b)),
      (fun i => (r * ((x.2.1 i).1 - a), encP (x.2.1 i).2)),
      fun j => (r * ((x.2.2 j).1 - b), encQ (x.2.2 j).2))
  have henc : Measurable enc := by dsimp [enc]; fun_prop
  have h := congrArg (fun μ : Measure (Raw N E) => μ (enc ⁻¹' T)) hmap
  change π.map (X σ τ) (enc ⁻¹' T) = π.map (X 1 1) (enc ⁻¹' T) at h
  rw [Measure.map_apply (hX σ τ) (henc hT), Measure.map_apply (hX 1 1) (henc hT)] at h
  exact h

end AnchorPosLimit

end

end SmallParameterStandardMap.TwoPeak.R18
