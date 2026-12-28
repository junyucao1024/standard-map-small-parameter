module

public import SmallParameterStandardMap.Rigidity.R11.Step2c2a_DisjointGraphsAndWeights

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c2b1): `compDateStep`-Invariance of `D.α` and Atomic Disintegration of `F.μ`

1. Exact bijective inverse `orientedBaseMapInv` and `C.σ_fin`-a.e. inverse `compDateStepInv` of
   `compDateStep γ L₁`.
2. `ae_eq_on_of_setLIntegral_eq`, `GraphDecomp.α_compDateStep_ae`, and `GraphDecomp.α_compDateStepInv_ae`:
   the conditional atom weight `D.α` is invariant under `compDateStep γ L₁` and its inverse `C.σ_fin`-a.e.
3. Exact atomic disintegration of `C.σ` (`lintegral_σ_eq_sum_graphs`) and of `F.μ` over `F.μ.fst`
   (`lintegral_F_eq_sum_graphs`) with the same conditional weights `D.w n` and lifted atom weight `D.α_F`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Exact inverse of `orientedBaseMap` and `compDateStepInv` -/

/-- Global bijective inverse of `orientedBaseMap A d`. -/
def orientedBaseMapInv (A : ℝ) (d : SineSchedule) (p : (Fin d.period × RadianTorus) × Bool) :
    (Fin d.period × RadianTorus) × Bool :=
  let z := scheduleInvMap A d p.1
  (z, if orientFlip A d z then p.2 else !p.2)

lemma measurable_orientedBaseMapInv (A : ℝ) (d : SineSchedule) :
    Measurable (orientedBaseMapInv A d) := by
  have hz : Measurable (fun p : (Fin d.period × RadianTorus) × Bool => scheduleInvMap A d p.1) :=
    (measurePreserving_scheduleInvMap A d).measurable.comp measurable_fst
  have hf : Measurable (fun p : (Fin d.period × RadianTorus) × Bool => orientFlip A d (scheduleInvMap A d p.1)) :=
    (measurable_orientFlip A d).comp hz
  exact hz.prodMk ((measurable_of_countable (fun q : Bool × Bool => if q.1 then q.2 else !q.2)).comp (hf.prodMk measurable_snd))

lemma orientedBaseMapInv_orientedBaseMap (A : ℝ) (d : SineSchedule)
    (p : (Fin d.period × RadianTorus) × Bool) :
    orientedBaseMapInv A d (orientedBaseMap A d p) = p := by
  unfold orientedBaseMapInv orientedBaseMap; dsimp only
  rw [R23.scheduleInvMap_scheduleMap]
  refine Prod.ext rfl ?_
  cases orientFlip A d p.1 <;> cases p.2 <;> rfl

lemma orientedBaseMap_orientedBaseMapInv (A : ℝ) (d : SineSchedule)
    (p : (Fin d.period × RadianTorus) × Bool) :
    orientedBaseMap A d (orientedBaseMapInv A d p) = p := by
  unfold orientedBaseMap orientedBaseMapInv; dsimp only
  rw [R23.scheduleMap_scheduleInvMap]
  refine Prod.ext rfl ?_
  cases orientFlip A d (scheduleInvMap A d p.1) <;> cases p.2 <;> rfl

/-- Regular fundamental-domain crossing codes are fixed by `codeToFund γ`. -/
lemma codeToFund_eq_self_of_fundDom {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (hfd : c ∈ fundDomCode γ) :
    codeToFund γ c = c := by
  obtain ⟨_, hreg_p, henc, _, _⟩ := regular_of_isRegCode_label hlbl hr
  let p : CrossingCoord L.schedule := codeToCoord L c
  have hfd_p : p ∈ fundDomCoord L :=
    mem_fundDomCoord_of_mem_fundDomCode L hreg_p (by rw [henc]; exact hfd)
  have h1 := codeToFund_coordToCode L hreg_p
  have h0 : ∀ q : CrossingCoord L.schedule, dateShiftCoord L.scale L.schedule 0 q = q := fun _ => rfl
  have htf : toFundDom L p = p := by
    unfold toFundDom; rw [fundDomDate_eq_of_mem L (p := p) (n := 0) hfd_p, h0]
  rw [henc] at h1
  rw [h1, htf, henc]

/-- Measurable a.e. inverse of `compDateStep γ L₁` on regular fundamental-domain crossings. -/
def compDateStepInv (γ : ℝ) (L₁ : RigidityLabel γ)
    (y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode :=
  let q := orientedBaseMapInv L₁.scale L₁.schedule y.1
  (q, codeToFund γ (codeHeightShift (-logC1 L₁.scale L₁.schedule q) y.2))

lemma measurable_compDateStepInv (γ : ℝ) (L₁ : RigidityLabel γ) :
    Measurable (compDateStepInv γ L₁) := by
  have hq : Measurable (fun y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
      orientedBaseMapInv L₁.scale L₁.schedule y.1) :=
    (measurable_orientedBaseMapInv L₁.scale L₁.schedule).comp measurable_fst
  have hr : Measurable (fun y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
      -logC1 L₁.scale L₁.schedule (orientedBaseMapInv L₁.scale L₁.schedule y.1)) :=
    ((measurable_logC1 L₁.scale L₁.schedule).comp hq).neg
  exact hq.prodMk ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp (hr.prodMk measurable_snd)))

lemma compDateStepInv_compDateStep {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) (hfd : x.2 ∈ fundDomCode γ) :
    compDateStepInv γ L₁ (compDateStep γ L₁ x) = x := by
  unfold compDateStepInv compDateStep; dsimp only
  rw [orientedBaseMapInv_orientedBaseMap]
  refine Prod.ext rfl ?_
  rw [codeToFund_heightShift_comp_2b L₂ hlbl hr (-logC1 L₁.scale L₁.schedule x.1) (logC1 L₁.scale L₁.schedule x.1),
    neg_add_cancel]
  have h0 : codeHeightShift 0 x.2 = x.2 := by
    rcases x.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
  rw [h0]
  exact codeToFund_eq_self_of_fundDom L₂ hlbl hr hfd

lemma compDateStep_compDateStepInv {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf y.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ y.2) (hfd : y.2 ∈ fundDomCode γ) :
    compDateStep γ L₁ (compDateStepInv γ L₁ y) = y := by
  unfold compDateStep compDateStepInv; dsimp only
  rw [orientedBaseMap_orientedBaseMapInv]
  refine Prod.ext rfl ?_
  rw [codeToFund_heightShift_comp_2b L₂ hlbl hr
    (logC1 L₁.scale L₁.schedule (orientedBaseMapInv L₁.scale L₁.schedule y.1))
    (-logC1 L₁.scale L₁.schedule (orientedBaseMapInv L₁.scale L₁.schedule y.1)), add_neg_cancel]
  have h0 : codeHeightShift 0 y.2 = y.2 := by
    rcases y.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
  rw [h0]
  exact codeToFund_eq_self_of_fundDom L₂ hlbl hr hfd

lemma σ_fin_fst_inv {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
    (C : CompensatedMatchLaw γ L₁ L₂ F) :
    C.σ_fin.fst.map (orientedBaseMap L₁.scale L₁.schedule) = C.σ_fin.fst := by
  change (C.σ_fin.map Prod.fst).map (orientedBaseMap L₁.scale L₁.schedule) = C.σ_fin.map Prod.fst
  rw [Measure.map_map (measurable_orientedBaseMap L₁.scale L₁.schedule) measurable_fst]
  have hcomm : orientedBaseMap L₁.scale L₁.schedule ∘ Prod.fst = Prod.fst ∘ compDateStep γ L₁ := rfl
  rw [hcomm, ← Measure.map_map measurable_fst (measurable_compDateStep γ L₁), C.σ_fin_inv]

lemma σ_fin_inv_compDateStepInv {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
    (C : CompensatedMatchLaw γ L₁ L₂ F) :
    C.σ_fin.map (compDateStepInv γ L₁) = C.σ_fin := by
  have hT_m := measurable_compDateStep γ L₁
  have hTi_m := measurable_compDateStepInv γ L₁
  conv_lhs => rw [← C.σ_fin_inv]
  rw [Measure.map_map hTi_m hT_m]
  have hae : compDateStepInv γ L₁ ∘ compDateStep γ L₁ =ᵐ[C.σ_fin] id := by
    filter_upwards [C.supp_ae] with x hx
    exact compDateStepInv_compDateStep L₁ L₂ hx.2.1 hx.2.2.1 hx.2.2.2
  rw [Measure.map_congr hae, Measure.map_id]

/-- Compensated coordinates `(q, W)` associated to a pair `p : CrossingCode × CrossingCode`. -/
def compCode (γ : ℝ) (L₁ : RigidityLabel γ) (p : CrossingCode × CrossingCode) :
    ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode :=
  let c := compMap γ L₁ (codeToCoord L₁ p.1, p.2)
  (c.1.1, c.2)

lemma measurable_compCode (γ : ℝ) (L₁ : RigidityLabel γ) : Measurable (compCode γ L₁) :=
  (((measurable_fst.comp measurable_fst).prodMk measurable_snd).comp
    ((measurable_compMap γ L₁).comp ((measurable_codeToCoord L₁).prodMap measurable_id)))

/-! ### 2. Set-integral uniqueness and `compDateStep`-invariance of `D.α` -/

/-- Two a.e.-finite measurable `ℝ≥0∞` functions with equal set integrals on every measurable
subset `U ⊆ B` agree `μ`-a.e. on `B`. -/
lemma ae_eq_on_of_setLIntegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {B : Set α} (hB : MeasurableSet B) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf_fin : ∀ᵐ a ∂μ, f a ≠ ⊤) (hg_fin : ∀ᵐ a ∂μ, g a ≠ ⊤)
    (heq : ∀ U, MeasurableSet U → U ⊆ B → ∫⁻ a in U, f a ∂μ = ∫⁻ a in U, g a ∂μ) :
    ∀ᵐ a ∂μ, a ∈ B → f a = g a := by
  have hle : ∀ (u v : α → ℝ≥0∞), Measurable u → Measurable v →
      (∀ᵐ a ∂μ, v a ≠ ⊤) →
      (∀ U, MeasurableSet U → U ⊆ B → ∫⁻ a in U, u a ∂μ = ∫⁻ a in U, v a ∂μ) →
      ∀ᵐ a ∂μ, a ∈ B → u a ≤ v a := fun u v hu hv hv_fin huv => by
    let E : ℕ → ℕ → Set α := fun n k =>
      B ∩ { a | v a + ((k : ℝ≥0∞) + 1)⁻¹ ≤ u a } ∩ { a | v a ≤ (n : ℝ≥0∞) }
    have hE_null : ∀ n k : ℕ, μ (E n k) = 0 := fun n k => by
      have hEnk_m : MeasurableSet (E n k) :=
        (hB.inter (measurableSet_le (hv.add measurable_const) hu)).inter (measurableSet_le hv measurable_const)
      have hEnk_sub : E n k ⊆ B := fun _ ha => ha.1.1
      have hint_eq := huv (E n k) hEnk_m hEnk_sub
      have hint_fin : ∫⁻ a in E n k, v a ∂μ ≠ ⊤ := by
        have hle1 : ∫⁻ a in E n k, v a ∂μ ≤ ∫⁻ _ in E n k, (n : ℝ≥0∞) ∂μ :=
          setLIntegral_mono' hEnk_m fun a ha => ha.2
        rw [setLIntegral_const] at hle1
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ne_top μ (E n k))) hle1
      have hsum_le : (∫⁻ a in E n k, v a ∂μ) + ((k : ℝ≥0∞) + 1)⁻¹ * μ (E n k) ≤ ∫⁻ a in E n k, v a ∂μ := by
        rw [← setLIntegral_const, ← lintegral_add_left hv, ← hint_eq]
        exact setLIntegral_mono' hEnk_m fun a ha => ha.1.2
      have hmul_zero : ((k : ℝ≥0∞) + 1)⁻¹ * μ (E n k) = 0 := by
        have h1 : (∫⁻ a in E n k, v a ∂μ) + ((k : ℝ≥0∞) + 1)⁻¹ * μ (E n k) ≤ (∫⁻ a in E n k, v a ∂μ) + 0 := by
          simpa using hsum_le
        exact le_antisymm ((ENNReal.add_le_add_iff_left hint_fin).mp h1) bot_le
      have hinv_ne : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
      exact (mul_eq_zero.mp hmul_zero).resolve_left hinv_ne
    have hsub : { a | ¬ (a ∈ B → u a ≤ v a) } ⊆ { a | v a = ⊤ } ∪ ⋃ n : ℕ, ⋃ k : ℕ, E n k := by
      intro a ha
      have ha' : a ∈ B ∧ v a < u a := by simpa only [mem_ofPred_eq, not_imp, not_le] using ha
      by_cases htop : v a = ⊤
      · exact Or.inl htop
      · right
        obtain ⟨n, hn⟩ := exists_nat_ge (v a).toReal
        have hvn : v a ≤ (n : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_le_ofReal hn).trans (by simp)
        refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ?_⟩
        by_cases hutop : u a = ⊤
        · exact ⟨0, ⟨ha'.1, by show v a + (((0 : ℕ) : ℝ≥0∞) + 1)⁻¹ ≤ u a; rw [hutop]; exact le_top⟩, hvn⟩
        · have hlt_r : (v a).toReal < (u a).toReal := (ENNReal.toReal_lt_toReal htop hutop).mpr ha'.2
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_r)
          refine ⟨k, ⟨ha'.1, ?_⟩, hvn⟩
          show v a + ((k : ℝ≥0∞) + 1)⁻¹ ≤ u a
          have hinv_eq : ((k : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
              ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_toReal hutop, hinv_eq,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [ae_iff]
    refine measure_mono_null hsub ?_
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    rw [show μ { a | v a = ⊤ } = 0 from by simpa using ae_iff.mp hv_fin, zero_add]
    exact (measure_iUnion_null fun n => measure_iUnion_null (hE_null n)).le
  filter_upwards [hle f g hf hg hg_fin heq, hle g f hg hf hf_fin fun U hU hUB => (heq U hU hUB).symm] with a h1 h2 haB
  exact le_antisymm (h1 haB) (h2 haB)

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Invariance of the conditional atom weight `D.α` under `compDateStep γ L₁`, `C.σ_fin`-a.e. -/
lemma α_compDateStep_ae : ∀ᵐ x ∂C.σ_fin, D.α (compDateStep γ L₁ x) = D.α x := by
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  have : IsFiniteMeasure C.σ_fin.fst := Measure.isFiniteMeasure_map C.σ_fin Prod.fst
  let T₁ := orientedBaseMap L₁.scale L₁.schedule
  let T₁_inv := orientedBaseMapInv L₁.scale L₁.schedule
  have hT₁_m : Measurable T₁ := measurable_orientedBaseMap L₁.scale L₁.schedule
  have hT₁i_m : Measurable T₁_inv := measurable_orientedBaseMapInv L₁.scale L₁.schedule
  have hTc_m : Measurable (compDateStep γ L₁) := measurable_compDateStep γ L₁
  let GoodSupp : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    { x | labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ }
  have hGS_ae : ∀ᵐ x ∂C.σ_fin, x ∈ GoodSupp := C.supp_ae.mono fun _ hx => hx.2
  have hpair : ∀ m n : ℕ, ∀ᵐ q ∂C.σ_fin.fst,
      (q ∈ D.S m ∧ T₁ q ∈ D.S n ∧ (compDateStep γ L₁ (q, D.Θ m q)).2 = D.Θ n (T₁ q) ∧
        (q, D.Θ m q) ∈ GoodSupp) →
      D.w m q = D.w n (T₁ q) := fun m n => by
    let B : Set ((Fin L₁.schedule.period × RadianTorus) × Bool) :=
      { q | q ∈ D.S m ∧ T₁ q ∈ D.S n ∧ (compDateStep γ L₁ (q, D.Θ m q)).2 = D.Θ n (T₁ q) ∧
        (q, D.Θ m q) ∈ GoodSupp }
    have hB_m : MeasurableSet B := by
      have : T2Space CrossingCode := by
        have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
        have : T2Space RadianCircle := inferInstance
        have : T2Space RadianTorus := inferInstance
        have : T2Space ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
        have : T2Space (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
        have : T2Space (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
        have : T2Space (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
        have : T2Space (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
        exact inferInstance
      have : SecondCountableTopology CrossingCode := by
        have : PolishSpace CrossingCode := polishSpace_crossingCode
        exact inferInstance
      have hm1 : MeasurableSet (D.S m) := D.measurableSet_S m
      have hm2 : MeasurableSet (T₁ ⁻¹' D.S n) := hT₁_m (D.measurableSet_S n)
      have hm3 : MeasurableSet { q | (compDateStep γ L₁ (q, D.Θ m q)).2 = D.Θ n (T₁ q) } :=
        measurableSet_eq_fun (measurable_snd.comp (hTc_m.comp (measurable_id.prodMk (D.Θ_meas m))))
          ((D.Θ_meas n).comp hT₁_m)
      have hm_lbl : Measurable (fun c : CrossingCode => labelCodeOf c) := by
        have h1 : Measurable (fun c : CrossingCode => c.1) := measurable_fst
        have h2 : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
        have h3 : Measurable (fun c : CrossingCode => c.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
        exact h1.prodMk (h2.prodMk h3)
      have hm_GS : MeasurableSet { q | (q, D.Θ m q) ∈ GoodSupp } := by
        have heq : { q | (q, D.Θ m q) ∈ GoodSupp } =
            ((fun c => labelCodeOf c) ∘ D.Θ m ⁻¹' {(L₂.schedule.isAlternating, L₂.scale, L₂.multiplier)}) ∩
            (D.Θ m ⁻¹' { c | IsRegCode γ c }) ∩ (D.Θ m ⁻¹' fundDomCode γ) := by
          ext q; simp only [GoodSupp, mem_ofPred_eq, mem_inter_iff, mem_preimage, comp_apply, mem_singleton_iff, and_assoc]
        rw [heq]
        exact (((hm_lbl.comp (D.Θ_meas m)) (measurableSet_singleton _)).inter
          ((D.Θ_meas m) (measurableSet_isRegCode γ))).inter ((D.Θ_meas m) (measurableSet_fundDomCode γ))
      have hBeq : B = D.S m ∩ (T₁ ⁻¹' D.S n) ∩ { q | (compDateStep γ L₁ (q, D.Θ m q)).2 = D.Θ n (T₁ q) } ∩
          { q | (q, D.Θ m q) ∈ GoodSupp } := by
        ext q; simp only [B, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
      rw [hBeq]
      exact ((hm1.inter hm2).inter hm3).inter hm_GS
    have hwn_fin : ∀ᵐ q ∂C.σ_fin.fst, D.w n (T₁ q) ≠ ⊤ := by
      have h1 : ∀ᵐ q ∂C.σ_fin.fst, D.w n q ≠ ⊤ :=
        (D.w_le_one_ae n).mono fun _ h => ne_top_of_le_ne_top ENNReal.one_ne_top h
      have hset : { q | ¬ D.w n (T₁ q) ≠ ⊤ } = T₁ ⁻¹' (D.w n ⁻¹' {⊤}) := by
        ext q; simp only [mem_ofPred_eq, not_not, mem_preimage, mem_singleton_iff]
      rw [ae_iff, hset, ← Measure.map_apply hT₁_m ((D.measurable_w n) (measurableSet_singleton ⊤)), σ_fin_fst_inv C]
      convert ae_iff.mp h1 using 2
      ext q; simp
    refine ae_eq_on_of_setLIntegral_eq hB_m (D.measurable_w m) ((D.measurable_w n).comp hT₁_m)
      ((D.w_le_one_ae m).mono fun _ h => ne_top_of_le_ne_top ENNReal.one_ne_top h) hwn_fin fun U hU hUB => ?_
    let A_U := D.G m ∩ Prod.fst ⁻¹' U
    let A'_U := D.G n ∩ Prod.fst ⁻¹' (T₁_inv ⁻¹' U)
    have hAU_m : MeasurableSet A_U := (D.measurableSet_G m).inter (measurable_fst hU)
    have hA'U_m : MeasurableSet A'_U := (D.measurableSet_G n).inter (measurable_fst (hT₁i_m hU))
    have hpre_eq : ∀ x ∈ GoodSupp, (compDateStep γ L₁ x ∈ A'_U ↔ x ∈ A_U) := fun x hxGS => by
      constructor
      · rintro ⟨hx'G, hx'U⟩
        have hqU : x.1 ∈ U := by
          change T₁_inv (T₁ x.1) ∈ U at hx'U
          dsimp only [T₁, T₁_inv] at hx'U
          rwa [orientedBaseMapInv_orientedBaseMap] at hx'U
        have hqB := hUB hqU
        have heq_step : compDateStep γ L₁ x = compDateStep γ L₁ (x.1, D.Θ m x.1) := by
          refine Prod.ext rfl ?_
          have h2 : (compDateStep γ L₁ x).2 = D.Θ n (T₁ x.1) := hx'G.2
          rw [h2, ← hqB.2.2.1]
        have hx_eq : x = (x.1, D.Θ m x.1) := by
          have h1 := compDateStepInv_compDateStep L₁ L₂ hxGS.1 hxGS.2.1 hxGS.2.2
          have h2 := compDateStepInv_compDateStep L₁ L₂ hqB.2.2.2.1 hqB.2.2.2.2.1 hqB.2.2.2.2.2
          rw [← h1, heq_step, h2]
        exact ⟨⟨hqB.1, congrArg Prod.snd hx_eq⟩, hqU⟩
      · rintro ⟨hxG, hqU⟩
        have hqB := hUB hqU
        have hx_eq : x = (x.1, D.Θ m x.1) := Prod.ext rfl hxG.2
        refine ⟨⟨hqB.2.1, ?_⟩, ?_⟩
        · conv_lhs => rw [hx_eq]
          exact hqB.2.2.1
        · change T₁_inv (T₁ x.1) ∈ U
          dsimp only [T₁, T₁_inv]
          rwa [orientedBaseMapInv_orientedBaseMap]
    have hmeas_eq : C.σ_fin A_U = C.σ_fin A'_U := by
      have h1 : C.σ_fin A'_U = C.σ_fin (compDateStep γ L₁ ⁻¹' A'_U) := by
        rw [← Measure.map_apply hTc_m hA'U_m, C.σ_fin_inv]
      rw [h1]
      refine measure_congr ?_
      filter_upwards [hGS_ae] with x hxGS
      exact (hpre_eq x hxGS).symm
    have hLHS : C.σ_fin A_U = ∫⁻ q in U, D.w m q ∂C.σ_fin.fst := by
      let indU : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞ :=
        (Prod.fst ⁻¹' U).indicator (fun _ => (1 : ℝ≥0∞))
      have h1 := D.lintegral_restrict_G m (f := indU) (measurable_const.indicator (measurable_fst hU))
      have h_lhs : ∫⁻ x in D.G m, indU x ∂C.σ_fin = C.σ_fin A_U := by
        change ∫⁻ x in D.G m, (Prod.fst ⁻¹' U).indicator 1 x ∂C.σ_fin = C.σ_fin A_U
        rw [lintegral_indicator_one (measurable_fst hU), Measure.restrict_apply (measurable_fst hU), inter_comm]
      rw [h_lhs] at h1; rw [h1, ← lintegral_indicator hU]
      congr 1; funext q
      by_cases hq : q ∈ U
      · simp only [(hUB hq).1, ↓reduceIte, indU, indicator_of_mem hq,
          indicator_of_mem (show (q, D.Θ m q) ∈ Prod.fst ⁻¹' U from hq), mul_one]
      · simp only [indicator_of_notMem hq]
        by_cases hs : q ∈ D.S m
        · simp only [hs, ↓reduceIte, indU, indicator_of_notMem (show (q, D.Θ m q) ∉ Prod.fst ⁻¹' U from hq), mul_zero]
        · simp only [hs, ↓reduceIte]
    have hRHS : C.σ_fin A'_U = ∫⁻ q in U, D.w n (T₁ q) ∂C.σ_fin.fst := by
      let U' := T₁_inv ⁻¹' U
      have hU'_m : MeasurableSet U' := hT₁i_m hU
      let indU' : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞ :=
        (Prod.fst ⁻¹' U').indicator (fun _ => (1 : ℝ≥0∞))
      have h1 := D.lintegral_restrict_G n (f := indU') (measurable_const.indicator (measurable_fst hU'_m))
      have h_lhs : ∫⁻ x in D.G n, indU' x ∂C.σ_fin = C.σ_fin A'_U := by
        change ∫⁻ x in D.G n, (Prod.fst ⁻¹' U').indicator 1 x ∂C.σ_fin = C.σ_fin A'_U
        rw [lintegral_indicator_one (measurable_fst hU'_m), Measure.restrict_apply (measurable_fst hU'_m), inter_comm]
      rw [h_lhs] at h1
      have h2 : ∫⁻ q, (if q ∈ D.S n then D.w n q * indU' (q, D.Θ n q) else 0) ∂C.σ_fin.fst =
          ∫⁻ q' in U', D.w n q' ∂C.σ_fin.fst := by
        rw [← lintegral_indicator hU'_m]
        congr 1; funext q'
        by_cases hq' : q' ∈ U'
        · have hqS : q' ∈ D.S n := by
            have h1' : T₁_inv q' ∈ U := hq'
            have h2' := (hUB h1').2.1
            dsimp only [T₁, T₁_inv] at h2'
            rwa [orientedBaseMap_orientedBaseMapInv] at h2'
          simp only [hqS, ↓reduceIte, indU', indicator_of_mem hq',
            indicator_of_mem (show (q', D.Θ n q') ∈ Prod.fst ⁻¹' U' from hq'), mul_one]
        · simp only [indicator_of_notMem hq']
          by_cases hs : q' ∈ D.S n
          · simp only [hs, ↓reduceIte, indU', indicator_of_notMem (show (q', D.Θ n q') ∉ Prod.fst ⁻¹' U' from hq'), mul_zero]
          · simp only [hs, ↓reduceIte]
      have h3 : ∫⁻ q' in U', D.w n q' ∂C.σ_fin.fst = ∫⁻ q in U, D.w n (T₁ q) ∂C.σ_fin.fst := by
        conv_lhs => rw [← σ_fin_fst_inv C]
        rw [setLIntegral_map hU'_m (D.measurable_w n) hT₁_m]
        have hpre_U : T₁ ⁻¹' U' = U := by
          ext q; simp only [U', mem_preimage, T₁, T₁_inv, orientedBaseMapInv_orientedBaseMap]
        rw [hpre_U]
      rw [h1, h2, h3]
    rw [← hLHS, ← hRHS, hmeas_eq]
  -- Combine over countable `(m, n) : ℕ × ℕ`
  have hall_q : ∀ᵐ q ∂C.σ_fin.fst, ∀ m n : ℕ,
      (q ∈ D.S m ∧ T₁ q ∈ D.S n ∧ (compDateStep γ L₁ (q, D.Θ m q)).2 = D.Θ n (T₁ q) ∧
        (q, D.Θ m q) ∈ GoodSupp) →
      D.w m q = D.w n (T₁ q) :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => hpair m n
  have hall_x : ∀ᵐ x ∂C.σ_fin, ∀ m n : ℕ,
      (x.1 ∈ D.S m ∧ T₁ x.1 ∈ D.S n ∧ (compDateStep γ L₁ (x.1, D.Θ m x.1)).2 = D.Θ n (T₁ x.1) ∧
        (x.1, D.Θ m x.1) ∈ GoodSupp) →
      D.w m x.1 = D.w n (T₁ x.1) := by
    have hnull : C.σ_fin.fst { q | ¬ ∀ m n, _ } = 0 := ae_iff.mp hall_q
    obtain ⟨N, hN_sub, hN_m, hN_0⟩ := exists_measurable_superset_of_null hnull
    rw [ae_iff]
    refine measure_mono_null (t := Prod.fst ⁻¹' N) (fun x hx => hN_sub hx) ?_
    rw [← Measure.map_apply measurable_fst hN_m]; exact hN_0
  have hmem_G : ∀ᵐ x ∂C.σ_fin, x ∈ ⋃ m : ℕ, D.G m := ae_iff.mpr D.iUnion_G_compl_null
  have hmem_G' : ∀ᵐ x ∂C.σ_fin, compDateStep γ L₁ x ∈ ⋃ n : ℕ, D.G n := by
    have hUm : MeasurableSet (⋃ n : ℕ, D.G n) := MeasurableSet.iUnion D.measurableSet_G
    rw [ae_iff]
    change C.σ_fin (compDateStep γ L₁ ⁻¹' (⋃ n : ℕ, D.G n)ᶜ) = 0
    rw [← Measure.map_apply hTc_m hUm.compl, C.σ_fin_inv]
    exact D.iUnion_G_compl_null
  filter_upwards [hGS_ae, hmem_G, hmem_G', hall_x] with x hxGS hxG hx'G hx_eq
  obtain ⟨m, hm⟩ := mem_iUnion.mp hxG
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx'G
  rw [D.α_eq_w_on_G hm, D.α_eq_w_on_G hn]
  have hx_id : (x.1, D.Θ m x.1) = x := Prod.ext rfl hm.2.symm
  symm
  exact hx_eq m n ⟨hm.1, hn.1, by rw [hx_id]; exact hn.2, by rwa [hx_id]⟩

lemma α_compDateStepInv_ae : ∀ᵐ x ∂C.σ_fin, D.α (compDateStepInv γ L₁ x) = D.α x := by
  have hTi_m := measurable_compDateStepInv γ L₁
  have h1 : ∀ᵐ y ∂C.σ_fin, D.α (compDateStep γ L₁ (compDateStepInv γ L₁ y)) = D.α (compDateStepInv γ L₁ y) := by
    have h_ae := D.α_compDateStep_ae
    rw [← σ_fin_inv_compDateStepInv C] at h_ae
    exact ae_of_ae_map hTi_m.aemeasurable h_ae
  filter_upwards [C.supp_ae, h1] with y hy h_eq
  rw [compDateStep_compDateStepInv L₁ L₂ hy.2.1 hy.2.2.1 hy.2.2.2] at h_eq
  exact h_eq.symm

/-! ### 3. Atomic disintegration of `C.σ` and `F.μ` with the same conditional weights `D.w n` -/

lemma lintegral_σ_eq_sum_graphs
    {f : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂C.σ =
      ∫⁻ q, (∑' n : ℕ, if q ∈ D.S n then D.w n q * f (q, D.Θ n q) else 0) ∂C.σ.fst := by
  have hφ_lt : ∀ᵐ q ∂(orientedArea L₁.schedule), C.φ q < ⊤ := C.φ_lt_top
  have h1p_m : Measurable (fun q => (1 + C.φ q : ℝ≥0∞)) := measurable_const.add C.φ_meas
  have h1p_x : Measurable (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode => (1 + C.φ x.1 : ℝ≥0∞)) :=
    h1p_m.comp measurable_fst
  have h1p_inv : Measurable (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode => (1 + C.φ x.1 : ℝ≥0∞)⁻¹) :=
    h1p_x.inv
  have hσ_eq : C.σ = C.σ_fin.withDensity (fun x => 1 + C.φ x.1) := by
    have hae : (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
        (1 + C.φ x.1)⁻¹ * (1 + C.φ x.1)) =ᵐ[C.σ] (fun _ => 1) := by
      have hnull : C.σ (Prod.fst ⁻¹' (C.φ ⁻¹' {⊤})) = 0 := by
        rw [← Measure.map_apply measurable_fst (C.φ_meas (measurableSet_singleton ⊤))]
        change C.σ.fst (C.φ ⁻¹' {⊤}) = 0
        rw [C.σ_fst, withDensity_apply C.φ (C.φ_meas (measurableSet_singleton ⊤))]
        exact setLIntegral_measure_zero _ _ (by convert ae_iff.mp hφ_lt using 2; ext q; simp [lt_top_iff_ne_top])
      have hae_fin : ∀ᵐ x ∂C.σ, C.φ x.1 ≠ ⊤ := by
        rw [ae_iff]; convert hnull using 2; ext x; simp
      filter_upwards [hae_fin] with x hx
      have hne0 : (1 + C.φ x.1 : ℝ≥0∞) ≠ 0 := by simp
      have hneT : (1 + C.φ x.1 : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hx⟩
      exact ENNReal.inv_mul_cancel hne0 hneT
    ext E hE
    rw [withDensity_apply _ hE, C.σ_fin_def,
      setLIntegral_withDensity_eq_setLIntegral_mul _ h1p_inv h1p_x hE]
    have hcongr : ∫⁻ x in E,
        ((fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode => (1 + C.φ x.1)⁻¹) *
          fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode => 1 + C.φ x.1) x ∂C.σ =
        ∫⁻ _ in E, (1 : ℝ≥0∞) ∂C.σ :=
      lintegral_congr_ae (ae_restrict_of_ae hae)
    rw [hcongr, setLIntegral_one]
  have hfst_eq : C.σ.fst = C.σ_fin.fst.withDensity (fun q => 1 + C.φ q) := by
    ext E hE
    rw [withDensity_apply _ hE]
    change C.σ.map Prod.fst E = _
    rw [Measure.map_apply measurable_fst hE, hσ_eq, withDensity_apply _ (measurable_fst hE),
      ← setLIntegral_map hE h1p_m measurable_fst]
    rfl
  let rhs_fn : ((Fin L₁.schedule.period × RadianTorus) × Bool) → ℝ≥0∞ :=
    fun q => ∑' n : ℕ, if q ∈ D.S n then D.w n q * f (q, D.Θ n q) else 0
  have hrhs_m : Measurable rhs_fn :=
    Measurable.tsum fun n => Measurable.ite (D.measurableSet_S n)
      ((D.measurable_w n).mul (hf.comp (measurable_id.prodMk (D.Θ_meas n)))) measurable_const
  conv_lhs => rw [hσ_eq]
  conv_rhs => rw [hfst_eq]
  change ∫⁻ x, f x ∂C.σ_fin.withDensity (fun x => 1 + C.φ x.1) =
    ∫⁻ q, rhs_fn q ∂C.σ_fin.fst.withDensity (fun q => 1 + C.φ q)
  rw [lintegral_withDensity_eq_lintegral_mul _ h1p_x hf,
    D.lintegral_eq_sum_graphs (h1p_x.mul hf),
    lintegral_withDensity_eq_lintegral_mul _ h1p_m hrhs_m]
  congr 1; funext q
  dsimp only [Pi.mul_apply, rhs_fn]
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext n
  by_cases hq : q ∈ D.S n
  · simp only [hq, ↓reduceIte]; ring
  · simp only [hq, ↓reduceIte, mul_zero]

/-- Conditional atom weight lifted to the fixed-label probability law `F.μ`. -/
def α_F (p : CrossingCode × CrossingCode) : ℝ≥0∞ :=
  D.α (compCode γ L₁ p)

lemma measurable_α_F : Measurable D.α_F := D.measurable_α.comp (measurable_compCode γ L₁)

/-- Target representative of graph `n` restored to the source crossing's height `u₁`. -/
def Θ_F (n : ℕ) (c₁ : CrossingCode) : CrossingCode :=
  let p₁ := codeToCoord L₁ c₁
  let u₁ := p₁.2 - logNormStableVel L₁.scale L₁.schedule p₁.1
  codeToFund γ (codeHeightShift u₁ (D.Θ n p₁.1))

lemma measurable_Θ_F (n : ℕ) : Measurable (D.Θ_F n) := by
  have hp₁ := measurable_codeToCoord L₁
  have hq₁ := measurable_fst.comp hp₁
  have hu₁ := (measurable_snd.comp hp₁).sub ((measurable_logNormStableVel L₁.scale L₁.schedule).comp hq₁)
  exact (measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp (hu₁.prodMk ((D.Θ_meas n).comp hq₁)))

lemma lintegral_F_eq_sum_graphs {f : CrossingCode × CrossingCode → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂F.μ =
      ∫⁻ c₁, (∑' n : ℕ, if (codeToCoord L₁ c₁).1 ∈ D.S n then
        D.w n (codeToCoord L₁ c₁).1 * f (c₁, D.Θ_F n c₁) else 0) ∂F.μ.fst := by
  let ρ : Measure (CrossingCoord L₁.schedule × CrossingCode) :=
    F.μ.map (Prod.map (codeToCoord L₁) id)
  have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : CrossingCode → CrossingCode)) :=
    (measurable_codeToCoord L₁).prodMap measurable_id
  let SuppF : Set (CrossingCode × CrossingCode) :=
    { p | labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧ p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ }
  have hSuppF_ae : ∀ᵐ p ∂F.μ, p ∈ SuppF := ae_iff.mpr F.supp
  have hρ_fd : ρ ((fundDomCoord L₁ ×ˢ univ)ᶜ) = 0 := by
    have hm : MeasurableSet (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode))ᶜ :=
      ((measurableSet_fundDomCoord L₁).prod MeasurableSet.univ).compl
    rw [Measure.map_apply hmap_m hm]
    refine measure_mono_null (fun p hp => ?_) F.supp
    intro hS; apply hp
    have hr1 := (regular_of_isRegCode_label hS.1 hS.2.2.1).2.1
    have he1 := (regular_of_isRegCode_label hS.1 hS.2.2.1).2.2.1
    exact ⟨mem_fundDomCoord_of_mem_fundDomCode L₁ hr1 (by dsimp only [Prod.map]; rw [he1]; exact hS.2.2.2.2.1), mem_univ _⟩
  let g_comp : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) → ℝ≥0∞ :=
    fun y =>
      let p₁ : CrossingCoord L₁.schedule := (y.1.1, y.2 + logNormStableVel L₁.scale L₁.schedule y.1.1)
      if p₁ ∈ fundDomCoord L₁ then
        f (coordToCode L₁ p₁, codeToFund γ (codeHeightShift y.2 y.1.2))
      else 0
  have hp₁_m : Measurable (fun y : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) =>
      (y.1.1, y.2 + logNormStableVel L₁.scale L₁.schedule y.1.1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.add ((measurable_logNormStableVel L₁.scale L₁.schedule).comp (measurable_fst.comp measurable_fst)))
  have hg_m : Measurable g_comp :=
    Measurable.ite (hp₁_m (measurableSet_fundDomCoord L₁))
      (hf.comp (((measurable_coordToCode L₁).comp hp₁_m).prodMk
        ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))))
      measurable_const
  let perm : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) →
      CrossingCoord L₁.schedule × CrossingCode := fun x => ((x.1.1, x.2), x.1.2)
  let perm_inv : CrossingCoord L₁.schedule × CrossingCode →
      ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) := fun y => ((y.1.1, y.2), y.1.2)
  have hperm_m : Measurable perm := (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hpermi_m : Measurable perm_inv := (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hg_pi : Measurable (fun z => g_comp (perm_inv z)) := hg_m.comp hpermi_m
  -- Step 1: `∫⁻ p, f p ∂F.μ = ∫⁻ y, g_comp y ∂(C.σ.prod volume)`
  have hstep1 : ∫⁻ p, f p ∂F.μ = ∫⁻ y, g_comp y ∂(C.σ.prod (volume : Measure ℝ)) := by
    have hprod := congrArg (fun m => ∫⁻ z, g_comp (perm_inv z) ∂m) C.product_eq
    rw [lintegral_map hg_pi (measurable_compMap γ L₁),
      lintegral_map hg_pi hperm_m] at hprod
    have hId : (fun y => g_comp (perm_inv (perm y))) = g_comp := rfl
    rw [hId] at hprod
    rw [← hprod]
    have hsupp_g : ∀ z : CrossingCoord L₁.schedule × CrossingCode,
        z ∉ fundDomCoord L₁ ×ˢ (univ : Set CrossingCode) →
        g_comp (perm_inv (compMap γ L₁ z)) = 0 := fun z hz => by
      have hz1 : z.1 ∉ fundDomCoord L₁ := fun h => hz ⟨h, mem_univ _⟩
      have heq : (z.1.1, (z.1.2 - logNormStableVel L₁.scale L₁.schedule z.1.1) + logNormStableVel L₁.scale L₁.schedule z.1.1) = z.1 :=
        Prod.ext rfl (by ring)
      dsimp only [g_comp, perm_inv, compMap]; rw [heq]; simp [hz1]
    have hrest : ∫⁻ z, g_comp (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) =
        ∫⁻ z in fundDomCoord L₁ ×ˢ (univ : Set CrossingCode), g_comp (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) := by
      have hm : MeasurableSet (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode)) :=
        (measurableSet_fundDomCoord L₁).prod MeasurableSet.univ
      have hsp := lintegral_add_compl (fun z => g_comp (perm_inv (compMap γ L₁ z))) hm (μ := dateLift L₁ ρ)
      have h0 : ∫⁻ z in (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode))ᶜ,
          g_comp (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) = 0 :=
        (setLIntegral_congr_fun hm.compl fun z hz => hsupp_g z hz).trans (by simp)
      rw [h0, add_zero] at hsp; exact hsp.symm
    have hg_comp_map : Measurable (fun z => g_comp (perm_inv (compMap γ L₁ z))) := hg_pi.comp (measurable_compMap γ L₁)
    rw [hrest, dateLift_restrict_fundDom L₁ hρ_fd, lintegral_map hg_comp_map hmap_m]
    refine lintegral_congr_ae ?_
    filter_upwards [hSuppF_ae] with p hp
    have hr1 := (regular_of_isRegCode_label hp.1 hp.2.2.1).2.1
    have he1 := (regular_of_isRegCode_label hp.1 hp.2.2.1).2.2.1
    have hfd1 : codeToCoord L₁ p.1 ∈ fundDomCoord L₁ :=
      mem_fundDomCoord_of_mem_fundDomCode L₁ hr1 (by rw [he1]; exact hp.2.2.2.2.1)
    dsimp only [g_comp, perm_inv, compMap, Prod.map, id]
    have hp1_eq : ((codeToCoord L₁ p.1).1,
        (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1 +
          logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1) = codeToCoord L₁ p.1 :=
      Prod.ext rfl (by ring)
    rw [hp1_eq]; simp only [hfd1, ↓reduceIte, he1]
    have hp2_eq : codeToFund γ (codeHeightShift ((codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1)
        (codeToFund γ (codeHeightShift (-((codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1)) p.2))) = p.2 := by
      rw [codeToFund_heightShift_comp_2b L₂ hp.2.1 hp.2.2.2.1, add_neg_cancel]
      have h0 : codeHeightShift 0 p.2 = p.2 := by rcases p.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
      rw [h0]; exact codeToFund_eq_self_of_fundDom L₂ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2
    rw [hp2_eq]
  -- Step 2: Apply Fubini + `D.lintegral_σ_eq_sum_graphs` to `∫⁻ y, g_comp y ∂(C.σ.prod volume)`
  have : SigmaFinite C.σ := C.σ_sf
  have : SigmaFinite C.σ.fst := by
    rw [C.σ_fst]
    have : SigmaFinite (orientedArea L₁.schedule) := by
      unfold orientedArea; infer_instance
    exact SigmaFinite.withDensity_of_ne_top (C.φ_lt_top.mono fun _ h => h.ne)
  have hstep2 : ∫⁻ y, g_comp y ∂(C.σ.prod (volume : Measure ℝ)) =
      ∫⁻ u, ∫⁻ q, (if (q, u + logNormStableVel L₁.scale L₁.schedule q) ∈ fundDomCoord L₁ then
        ∑' n : ℕ, if q ∈ D.S n then
          D.w n q * f (coordToCode L₁ (q, u + logNormStableVel L₁.scale L₁.schedule q),
            codeToFund γ (codeHeightShift u (D.Θ n q))) else 0 else 0) ∂C.σ.fst ∂volume := by
    rw [lintegral_prod_symm _ hg_m.aemeasurable]
    congr 1; funext u
    have hgu : Measurable (fun x => g_comp (x, u)) := hg_m.comp (measurable_id.prodMk measurable_const)
    rw [D.lintegral_σ_eq_sum_graphs hgu]
    congr 1; funext q
    by_cases hfd : (q, u + logNormStableVel L₁.scale L₁.schedule q) ∈ fundDomCoord L₁
    · simp only [g_comp, hfd, ↓reduceIte]
    · simp only [g_comp, hfd, ↓reduceIte]
      refine ENNReal.tsum_eq_zero.mpr fun n => ?_
      by_cases hs : q ∈ D.S n <;> simp [hs]
  -- Step 3: Apply the same Step 1 + Step 2 to the first-marginal function `h_fst`
  let h_fst : CrossingCode → ℝ≥0∞ := fun c₁ =>
    ∑' n : ℕ, if (codeToCoord L₁ c₁).1 ∈ D.S n then
      D.w n (codeToCoord L₁ c₁).1 * f (c₁, D.Θ_F n c₁) else 0
  have hh_m : Measurable h_fst :=
    Measurable.tsum fun n => Measurable.ite ((measurable_fst.comp (measurable_codeToCoord L₁)) (D.measurableSet_S n))
      (((D.measurable_w n).comp (measurable_fst.comp (measurable_codeToCoord L₁))).mul
        (hf.comp (measurable_id.prodMk (D.measurable_Θ_F n)))) measurable_const
  have hstep3 : ∫⁻ c₁, h_fst c₁ ∂F.μ.fst =
      ∫⁻ u, ∫⁻ q, (if (q, u + logNormStableVel L₁.scale L₁.schedule q) ∈ fundDomCoord L₁ then
        h_fst (coordToCode L₁ (q, u + logNormStableVel L₁.scale L₁.schedule q)) else 0) ∂C.σ.fst ∂volume := by
    change ∫⁻ c₁, h_fst c₁ ∂(F.μ.map Prod.fst) = _
    rw [lintegral_map hh_m measurable_fst]
    let g_fst : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) → ℝ≥0∞ :=
      fun y =>
        let p₁ : CrossingCoord L₁.schedule := (y.1.1, y.2 + logNormStableVel L₁.scale L₁.schedule y.1.1)
        if p₁ ∈ fundDomCoord L₁ then h_fst (coordToCode L₁ p₁) else 0
    have hgf_m : Measurable g_fst :=
      Measurable.ite (hp₁_m (measurableSet_fundDomCoord L₁)) (hh_m.comp ((measurable_coordToCode L₁).comp hp₁_m)) measurable_const
    have hgf_pi : Measurable (fun z => g_fst (perm_inv z)) := hgf_m.comp hpermi_m
    have hprod_f := congrArg (fun m => ∫⁻ z, g_fst (perm_inv z) ∂m) C.product_eq
    rw [lintegral_map hgf_pi (measurable_compMap γ L₁),
      lintegral_map hgf_pi hperm_m] at hprod_f
    have hId_f : (fun y => g_fst (perm_inv (perm y))) = g_fst := rfl
    rw [hId_f] at hprod_f
    have h1 : ∫⁻ p, h_fst p.1 ∂F.μ = ∫⁻ y, g_fst y ∂(C.σ.prod (volume : Measure ℝ)) := by
      rw [← hprod_f]
      have hsupp_gf : ∀ z : CrossingCoord L₁.schedule × CrossingCode,
          z ∉ fundDomCoord L₁ ×ˢ (univ : Set CrossingCode) →
          g_fst (perm_inv (compMap γ L₁ z)) = 0 := fun z hz => by
        have hz1 : z.1 ∉ fundDomCoord L₁ := fun h => hz ⟨h, mem_univ _⟩
        have heq : (z.1.1, (z.1.2 - logNormStableVel L₁.scale L₁.schedule z.1.1) + logNormStableVel L₁.scale L₁.schedule z.1.1) = z.1 :=
          Prod.ext rfl (by ring)
        dsimp only [g_fst, perm_inv, compMap]; rw [heq]; simp [hz1]
      have hrest : ∫⁻ z, g_fst (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) =
          ∫⁻ z in fundDomCoord L₁ ×ˢ (univ : Set CrossingCode), g_fst (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) := by
        have hm : MeasurableSet (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode)) :=
        (measurableSet_fundDomCoord L₁).prod MeasurableSet.univ
        have hsp := lintegral_add_compl (fun z => g_fst (perm_inv (compMap γ L₁ z))) hm (μ := dateLift L₁ ρ)
        have h0 : ∫⁻ z in (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode))ᶜ,
            g_fst (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) = 0 :=
          (setLIntegral_congr_fun hm.compl fun z hz => hsupp_gf z hz).trans (by simp)
        rw [h0, add_zero] at hsp; exact hsp.symm
      have hgf_comp_map : Measurable (fun z => g_fst (perm_inv (compMap γ L₁ z))) := hgf_pi.comp (measurable_compMap γ L₁)
      rw [hrest, dateLift_restrict_fundDom L₁ hρ_fd, lintegral_map hgf_comp_map hmap_m]
      refine lintegral_congr_ae ?_
      filter_upwards [hSuppF_ae] with p hp
      have hr1 := (regular_of_isRegCode_label hp.1 hp.2.2.1).2.1
      have he1 := (regular_of_isRegCode_label hp.1 hp.2.2.1).2.2.1
      have hfd1 : codeToCoord L₁ p.1 ∈ fundDomCoord L₁ :=
        mem_fundDomCoord_of_mem_fundDomCode L₁ hr1 (by rw [he1]; exact hp.2.2.2.2.1)
      dsimp only [g_fst, perm_inv, compMap, Prod.map, id]
      have hp1_eq : ((codeToCoord L₁ p.1).1,
          (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1 +
            logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1) = codeToCoord L₁ p.1 :=
        Prod.ext rfl (by ring)
      rw [hp1_eq]; simp only [hfd1, ↓reduceIte, he1]
    rw [h1, lintegral_prod_symm _ hgf_m.aemeasurable]
    congr 1; funext u
    let fu : ((Fin L₁.schedule.period × RadianTorus) × Bool) → ℝ≥0∞ := fun q =>
      if (q, u + logNormStableVel L₁.scale L₁.schedule q) ∈ fundDomCoord L₁ then
        h_fst (coordToCode L₁ (q, u + logNormStableVel L₁.scale L₁.schedule q)) else 0
    have hfu_m : Measurable fu :=
      Measurable.ite
        ((measurable_id.prodMk (measurable_const.add (measurable_logNormStableVel L₁.scale L₁.schedule))) (measurableSet_fundDomCoord L₁))
        (hh_m.comp ((measurable_coordToCode L₁).comp (measurable_id.prodMk (measurable_const.add (measurable_logNormStableVel L₁.scale L₁.schedule)))))
        measurable_const
    change ∫⁻ x, fu x.1 ∂C.σ = ∫⁻ q, fu q ∂C.σ.fst
    exact (lintegral_map hfu_m measurable_fst).symm
  -- Match Step 2 and Step 3 via `codeToCoord_coordToCode L₁`!
  rw [hstep1, hstep2, hstep3]
  congr 1; funext u; congr 1; funext q
  by_cases hfd : (q, u + logNormStableVel L₁.scale L₁.schedule q) ∈ fundDomCoord L₁
  · simp only [hfd, ↓reduceIte, h_fst, Θ_F, codeToCoord_coordToCode L₁, add_sub_cancel_right]
  · simp only [hfd, ↓reduceIte]

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
