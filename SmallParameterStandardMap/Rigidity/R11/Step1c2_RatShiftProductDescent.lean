module

public import SmallParameterStandardMap.Rigidity.R11.Step1c1_FundDomAndDateLift
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1c2): Rational-Shift Product Measure Descent

Proves the general rational-translation-invariant product factorization theorem:
- `ae_eq_of_rnDeriv_rat_inv`: the Radon–Nikodym derivative of a σ-finite `μ ≪ μ_base × volume`
  invariant under `u ↦ u + r` (`∀ r : ℚ`) depends only on the first coordinate `μ_base × volume`-a.e.
- `exists_prod_volume_of_rat_add_inv`: any measure `ν` on `(α × ℝ) × β` with σ-finite first
  marginal `ν.fst ≪ μ_base × volume` and `∀ r : ℚ` translation invariance in `ℝ` factors as
  `(σ × volume).map perm` with `σ.fst = μ_base.withDensity φ`.
  (Reused in Stage 1c3 and Stage 2b for `dσ(z, o, W) du`!)
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 0. Instances for `CrossingCoord`, `orientedArea`, and `crossingRef` -/

instance instNonempty_crossingCoord (d : SineSchedule) : Nonempty (CrossingCoord d) :=
  ⟨(((⟨0, d.period_pos⟩, (0, 0)), false), 0)⟩

instance instIsFiniteMeasure_orientedArea (d : SineSchedule) : IsFiniteMeasure (orientedArea d) :=
  ⟨by
    unfold orientedArea
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      show (univ : Set Bool) = (↑({false, true} : Finset Bool) : Set Bool) by ext b; cases b <;> simp,
      Measure.count_apply_finset]
    simp⟩

instance instSigmaFinite_crossingRef (d : SineSchedule) : SigmaFinite (crossingRef d) := by
  unfold crossingRef; infer_instance

/-! ### 1. Rational-translation-invariant Radon–Nikodym descent and product factorization -/

lemma ae_eq_of_rnDeriv_rat_inv {α : Type*} [MeasurableSpace α]
    {μ_base : Measure α} [IsFiniteMeasure μ_base]
    {μ : Measure (α × ℝ)} [SigmaFinite μ]
    (hac : μ ≪ μ_base.prod volume)
    (hinv : ∀ r : ℚ, μ.map (fun p : α × ℝ => (p.1, p.2 + (r : ℝ))) = μ) :
    ∃ φ : α → ℝ≥0∞, Measurable φ ∧
      μ.rnDeriv (μ_base.prod volume) =ᵐ[μ_base.prod volume] fun p => φ p.1 := by
  let g := μ.rnDeriv (μ_base.prod volume)
  have hg_m : Measurable g := μ.measurable_rnDeriv _
  have hg_lt : ∀ᵐ p ∂(μ_base.prod volume), g p < ⊤ := Measure.rnDeriv_lt_top μ _
  have hg_inv : ∀ r : ℚ, (fun p : α × ℝ => g (p.1, p.2 + (r : ℝ))) =ᵐ[μ_base.prod volume] g := fun r => by
    let T : α × ℝ → α × ℝ := fun p => (p.1, p.2 + (r : ℝ))
    let Tinv : α × ℝ → α × ℝ := fun p => (p.1, p.2 + -(r : ℝ))
    have hT_m : Measurable T := measurable_fst.prodMk (measurable_snd.add measurable_const)
    have hTinv_m : Measurable Tinv := measurable_fst.prodMk (measurable_snd.add measurable_const)
    have hT_mp : MeasurePreserving T (μ_base.prod volume) (μ_base.prod volume) :=
      (MeasurePreserving.id μ_base).prod (measurePreserving_add_right volume (r : ℝ))
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hg_m.comp hT_m) hg_m fun S hS _ => ?_
    have hpre : T ⁻¹' (Tinv ⁻¹' S) = S := by ext ⟨q, u⟩; simp [T, Tinv]
    calc ∫⁻ p in S, g (T p) ∂(μ_base.prod volume)
        = ∫⁻ p in T ⁻¹' (Tinv ⁻¹' S), g (T p) ∂(μ_base.prod volume) := by rw [hpre]
      _ = ∫⁻ w in Tinv ⁻¹' S, g w ∂((μ_base.prod volume).map T) :=
          (setLIntegral_map (hTinv_m hS) hg_m hT_m).symm
      _ = ∫⁻ w in Tinv ⁻¹' S, g w ∂(μ_base.prod volume) := by rw [hT_mp.map_eq]
      _ = μ (Tinv ⁻¹' S) := by
          rw [← withDensity_apply _ (hTinv_m hS), Measure.withDensity_rnDeriv_eq _ _ hac]
      _ = μ (T ⁻¹' (Tinv ⁻¹' S)) := by rw [← Measure.map_apply hT_m (hTinv_m hS), hinv r]
      _ = μ S := by rw [hpre]
      _ = ∫⁻ p in S, g p ∂(μ_base.prod volume) := by
          rw [← withDensity_apply _ hS, Measure.withDensity_rnDeriv_eq _ _ hac]
  have hf_inv : ∀ r : ℚ, (fun p : α × ℝ => (g (p.1, p.2 + (r : ℝ))).toReal) =ᵐ[μ_base.prod volume]
      fun p => (g p).toReal := fun r => by
    filter_upwards [hg_inv r] with p hp; rw [hp]
  obtain ⟨ψ, hψ_m, hψ_ae⟩ := ae_eq_fst_of_rat_add_inv_prod (μ := μ_base) hg_m.ennreal_toReal hf_inv
  refine ⟨fun q => ENNReal.ofReal (ψ q), ENNReal.measurable_ofReal.comp hψ_m, ?_⟩
  filter_upwards [hg_lt, hψ_ae] with p hlt hψ
  rw [← hψ, ENNReal.ofReal_toReal hlt.ne]

lemma sigmaFinite_of_le_measure {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite ν] (hle : μ ≤ ν) : SigmaFinite μ :=
  ⟨⟨{
    set := spanningSets ν
    set_mem := fun _ => trivial
    finite := fun n => lt_of_le_of_lt (hle _) (measure_spanningSets_lt_top ν n)
    spanning := iUnion_spanningSets ν
  }⟩⟩

/-- Any measure `ν` on `(α × ℝ) × β` whose first marginal is σ-finite and `≪ μ_base × volume` and
which is invariant under `u ↦ u + r` for all `r : ℚ` factors as `σ × volume` (after permuting
`(q, y, u) ↦ ((q, u), y)`) with `σ.fst = μ_base.withDensity φ`. -/
theorem exists_prod_volume_of_rat_add_inv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ_base : Measure α} [IsFiniteMeasure μ_base]
    {ν : Measure ((α × ℝ) × β)} [SigmaFinite ν.fst]
    (hac : ν.fst ≪ μ_base.prod volume)
    (hinv : ∀ r : ℚ, ν.map (fun x : (α × ℝ) × β => ((x.1.1, x.1.2 + (r : ℝ)), x.2)) = ν) :
    ∃ (σ : Measure (α × β)) (φ : α → ℝ≥0∞),
      Measurable φ ∧
      SigmaFinite σ ∧
      σ.fst = μ_base.withDensity φ ∧
      ν = (σ.prod volume).map (fun x : (α × β) × ℝ => ((x.1.1, x.2), x.1.2)) := by
  have hinv_fst : ∀ r : ℚ, ν.fst.map (fun p : α × ℝ => (p.1, p.2 + (r : ℝ))) = ν.fst := fun r => by
    let T : α × ℝ → α × ℝ := fun p => (p.1, p.2 + (r : ℝ))
    have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add measurable_const)
    have hTx : Measurable (fun x : (α × ℝ) × β => ((x.1.1, x.1.2 + (r : ℝ)), x.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_const)).prodMk
        measurable_snd
    ext E hE
    rw [Measure.map_apply hT hE, Measure.fst_apply (hT hE), Measure.fst_apply hE]
    have h1 := congrArg (fun m : Measure ((α × ℝ) × β) => m (Prod.fst ⁻¹' E)) (hinv r)
    rw [Measure.map_apply hTx (measurable_fst hE)] at h1
    exact h1
  obtain ⟨φ, hφ_m, hφ_ae⟩ := ae_eq_of_rnDeriv_rat_inv hac hinv_fst
  have hν_fst_eq : ν.fst = (μ_base.prod volume).withDensity (fun p => φ p.1) := by
    rw [← Measure.withDensity_rnDeriv_eq ν.fst (μ_base.prod volume) hac]
    exact withDensity_congr_ae hφ_ae
  have h_slice : ∀ (F : Set β), MeasurableSet F →
      ∃ φ_F : α → ℝ≥0∞, Measurable φ_F ∧
        ∀ (A : Set α) (I : Set ℝ), MeasurableSet A → MeasurableSet I →
          ν ((A ×ˢ I) ×ˢ F) = (∫⁻ q in A, φ_F q ∂μ_base) * volume I := fun F hF => by
    let μ_F : Measure (α × ℝ) := (ν.restrict (univ ×ˢ F)).fst
    have hle : μ_F ≤ ν.fst := Measure.fst_mono Measure.restrict_le_self
    have : SigmaFinite μ_F := sigmaFinite_of_le_measure hle
    have hac_F : μ_F ≪ μ_base.prod volume := (Measure.absolutelyContinuous_of_le hle).trans hac
    have hinv_F : ∀ r : ℚ, μ_F.map (fun p : α × ℝ => (p.1, p.2 + (r : ℝ))) = μ_F := fun r => by
      let T : α × ℝ → α × ℝ := fun p => (p.1, p.2 + (r : ℝ))
      have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add measurable_const)
      have hTx : Measurable (fun x : (α × ℝ) × β => ((x.1.1, x.1.2 + (r : ℝ)), x.2)) :=
        ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_const)).prodMk
          measurable_snd
      ext E hE
      rw [Measure.map_apply hT hE, Measure.fst_apply (hT hE), Measure.fst_apply hE,
        Measure.restrict_apply (measurable_fst (hT hE)), Measure.restrict_apply (measurable_fst hE)]
      have hpre : (Prod.fst ⁻¹' (T ⁻¹' E)) ∩ (univ ×ˢ F) =
          (fun x : (α × ℝ) × β => ((x.1.1, x.1.2 + (r : ℝ)), x.2)) ⁻¹' ((Prod.fst ⁻¹' E) ∩ (univ ×ˢ F)) := by
        ext ⟨⟨q, u⟩, y⟩; simp [T]
      rw [hpre, ← Measure.map_apply hTx ((measurable_fst hE).inter (MeasurableSet.univ.prod hF)), hinv r]
    obtain ⟨φ_F, hφF_m, hφF_ae⟩ := ae_eq_of_rnDeriv_rat_inv hac_F hinv_F
    refine ⟨φ_F, hφF_m, fun A I hA hI => ?_⟩
    have h1 : ν ((A ×ˢ I) ×ˢ F) = μ_F (A ×ˢ I) := by
      rw [Measure.fst_apply (hA.prod hI), Measure.restrict_apply (measurable_fst (hA.prod hI))]
      congr 1; ext ⟨p, y⟩; simp
    rw [h1, ← Measure.withDensity_rnDeriv_eq μ_F (μ_base.prod volume) hac_F,
      withDensity_apply _ (hA.prod hI),
      setLIntegral_congr_fun_ae (hA.prod hI) (hφF_ae.mono fun _ h _ => h),
      ← lintegral_indicator (hA.prod hI)]
    have hind : (A ×ˢ I).indicator (fun p : α × ℝ => φ_F p.1) =
        fun p => A.indicator φ_F p.1 * I.indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
      ext ⟨q, u⟩; by_cases hq : q ∈ A <;> by_cases hu : u ∈ I <;> simp [hq, hu]
    rw [hind, lintegral_prod_mul (hφF_m.indicator hA).aemeasurable (measurable_const.indicator hI).aemeasurable,
      lintegral_indicator hA, lintegral_indicator hI, setLIntegral_const, one_mul]
  have hφ_lt : ∀ᵐ q ∂μ_base, φ q < ⊤ := by
    have hlt := Measure.rnDeriv_lt_top ν.fst (μ_base.prod (volume : Measure ℝ))
    have h2 : ∀ᵐ p ∂(μ_base.prod (volume : Measure ℝ)), φ p.1 < ⊤ := by
      filter_upwards [hlt, hφ_ae] with p hp hEq; rwa [← hEq]
    have h3 := (Measure.ae_prod_iff_ae_ae (μ := μ_base) (ν := (volume : Measure ℝ))
      (measurableSet_lt (hφ_m.comp measurable_fst) measurable_const)).mp h2
    filter_upwards [h3] with q hq
    obtain ⟨u, hu⟩ := (hq.and (ae_of_all (volume : Measure ℝ) fun _ => trivial)).exists
    exact hu.1
  let D : ℕ → Set α := fun k => { q | (k : ℝ≥0∞) ≤ φ q ∧ φ q < ((k + 1 : ℕ) : ℝ≥0∞) }
  have hD_m : ∀ k, MeasurableSet (D k) := fun k =>
    (measurableSet_le measurable_const hφ_m).inter (measurableSet_lt hφ_m measurable_const)
  have hD_disj : Pairwise (Disjoint on D) := fun i j hij => Set.disjoint_left.mpr fun q hi hj => by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : ((i + 1 : ℕ) : ℝ≥0∞) ≤ (j : ℝ≥0∞) := Nat.cast_le.mpr hlt
      exact not_lt.mpr (h1.trans hj.1) hi.2
    · have h1 : ((j + 1 : ℕ) : ℝ≥0∞) ≤ (i : ℝ≥0∞) := Nat.cast_le.mpr hgt
      exact not_lt.mpr (h1.trans hi.1) hj.2
  let proj : (α × ℝ) × β → α × β := fun x => (x.1.1, x.2)
  have hproj_m : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  let σ_k : ℕ → Measure (α × β) := fun k =>
    (ν.restrict ((D k ×ˢ Icc (0 : ℝ) 1) ×ˢ univ)).map proj
  let σ : Measure (α × β) := Measure.sum σ_k
  have hσ_rect : ∀ (A : Set α) (F : Set β), MeasurableSet A → MeasurableSet F →
      ∀ (I : Set ℝ), MeasurableSet I →
        ν ((A ×ˢ I) ×ˢ F) = σ (A ×ˢ F) * volume I := fun A F hA hF I hI => by
    obtain ⟨φ_F, hφF_m, hφF⟩ := h_slice F hF
    have hσ_val : σ (A ×ˢ F) = ∫⁻ q in A, φ_F q ∂μ_base := by
      rw [Measure.sum_apply _ (hA.prod hF)]
      have hterm : ∀ k : ℕ, σ_k k (A ×ˢ F) = ∫⁻ q in A ∩ D k, φ_F q ∂μ_base := fun k => by
        dsimp only [σ_k]
        rw [Measure.map_apply hproj_m (hA.prod hF), Measure.restrict_apply (hproj_m (hA.prod hF))]
        have hset : proj ⁻¹' (A ×ˢ F) ∩ ((D k ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) =
            ((A ∩ D k) ×ˢ Icc (0 : ℝ) 1) ×ˢ F := by
          ext ⟨⟨q, u⟩, y⟩; simp [proj]; tauto
        rw [hset, hφF (A ∩ D k) (Icc (0 : ℝ) 1) (hA.inter (hD_m k)) measurableSet_Icc,
          Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      simp_rw [hterm]
      rw [← lintegral_iUnion (fun k => hA.inter (hD_m k))
        (fun i j hij => (hD_disj hij).mono inter_subset_right inter_subset_right)]
      refine setLIntegral_congr ?_
      have hunion : (⋃ k : ℕ, A ∩ D k) = A ∩ { q | φ q < ⊤ } := by
        ext q; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, D]
        constructor
        · rintro ⟨k, hqA, _, hlt⟩
          exact ⟨hqA, lt_trans hlt (ENNReal.natCast_lt_top (k + 1))⟩
        · rintro ⟨hqA, hlt⟩
          set r := (φ q).toReal
          refine ⟨Nat.floor r, hqA, ?_, ?_⟩
          · rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
          · rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
            exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
              (by push_cast; exact Nat.lt_floor_add_one r)
      rw [hunion]
      filter_upwards [hφ_lt] with q hq
      simp [hq]
    rw [hσ_val, hφF A I hA hI]
  have hσ_fst : σ.fst = μ_base.withDensity φ := by
    ext A hA
    rw [Measure.fst_apply hA, withDensity_apply _ hA]
    have h1 := hσ_rect A univ hA MeasurableSet.univ (Icc (0 : ℝ) 1) measurableSet_Icc
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h1
    have h2 : ν ((A ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) = ν.fst (A ×ˢ Icc (0 : ℝ) 1) := by
      rw [Measure.fst_apply (hA.prod measurableSet_Icc)]
      congr 1; ext ⟨p, y⟩; simp
    rw [show Prod.fst ⁻¹' A = A ×ˢ (univ : Set β) by ext ⟨q, y⟩; simp, ← h1, h2,
      hν_fst_eq, withDensity_apply _ (hA.prod measurableSet_Icc), ← lintegral_indicator (hA.prod measurableSet_Icc)]
    have hind : (A ×ˢ Icc (0 : ℝ) 1).indicator (fun p : α × ℝ => φ p.1) =
        fun p => A.indicator φ p.1 * (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
      ext ⟨q, u⟩; by_cases hq : q ∈ A <;> by_cases hu : u ∈ Icc (0 : ℝ) 1 <;> simp [hq, hu]
    rw [hind, lintegral_prod_mul (hφ_m.indicator hA).aemeasurable (measurable_const.indicator measurableSet_Icc).aemeasurable,
      lintegral_indicator hA, lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul, mul_one]
  let D_cov : ℕ → Set α := fun n => match n with | 0 => { q | φ q = ⊤ } | k + 1 => D k
  have hD_cov_m : ∀ n, MeasurableSet (D_cov n) := fun n => by
    cases n with
    | zero => exact measurableSet_eq_fun hφ_m measurable_const
    | succ k => exact hD_m k
  have hD_cov_disj : Pairwise (Disjoint on D_cov) := fun i j hij => by
    cases i with
    | zero =>
      cases j with
      | zero => exact (hij rfl).elim
      | succ k =>
        exact Set.disjoint_left.mpr fun q h0 hk =>
          (lt_trans hk.2 (ENNReal.natCast_lt_top _)).ne h0
    | succ i =>
      cases j with
      | zero =>
        exact Set.disjoint_left.mpr fun q hi h0 =>
          (lt_trans hi.2 (ENNReal.natCast_lt_top _)).ne h0
      | succ j => exact hD_disj (fun h => hij (congrArg Nat.succ h))
  have hD_cov_union : (⋃ n : ℕ, D_cov n) = univ := by
    ext q; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases htop : φ q = ⊤
    · exact ⟨0, htop⟩
    · set r := (φ q).toReal
      refine ⟨Nat.floor r + 1, ?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
      · rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
          (by push_cast; exact Nat.lt_floor_add_one r)
  have hσ_cov_lt : ∀ n : ℕ, σ (D_cov n ×ˢ univ) < ⊤ := fun n => by
    rw [show D_cov n ×ˢ (univ : Set β) = Prod.fst ⁻¹' (D_cov n) by ext ⟨q, y⟩; simp,
      ← Measure.fst_apply (hD_cov_m n), hσ_fst, withDensity_apply _ (hD_cov_m n)]
    cases n with
    | zero =>
      have h0 : μ_base { q | φ q = ⊤ } = 0 := by
        have h := ae_iff.mp (hφ_lt.mono fun q hq => hq.ne)
        simpa using h
      rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]; exact ENNReal.zero_lt_top
    | succ k =>
      calc ∫⁻ q in D k, φ q ∂μ_base
          ≤ ∫⁻ _ in D k, ((k + 1 : ℕ) : ℝ≥0∞) ∂μ_base :=
            setLIntegral_mono' (hD_m k) fun q hq => hq.2.le
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * μ_base (D k) := by rw [setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top μ_base _)
  have hσ_sf : SigmaFinite σ := ⟨⟨{
    set := fun n => D_cov n ×ˢ univ
    set_mem := fun _ => trivial
    finite := hσ_cov_lt
    spanning := by
      ext ⟨q, y⟩; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
      have := congrArg (q ∈ ·) hD_cov_union
      simpa using this
  }⟩⟩
  refine ⟨σ, φ, hφ_m, hσ_sf, hσ_fst, ?_⟩
  let perm : (α × β) × ℝ ≃ᵐ (α × ℝ) × β :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst) }
  suffices hprod : ν.map perm.symm = σ.prod volume by
    calc ν = ν.map (perm ∘ perm.symm) := by
            have : (perm ∘ perm.symm : (α × ℝ) × β → (α × ℝ) × β) = id := funext perm.apply_symm_apply
            rw [this, Measure.map_id]
      _ = (ν.map perm.symm).map perm := (Measure.map_map perm.measurable perm.symm.measurable).symm
      _ = (σ.prod volume).map perm := by rw [hprod]
  refine (Measure.prod_eq fun S I hS hI => ?_).symm
  have h_fin : ∀ (J : Set ℝ), MeasurableSet J → volume J < ⊤ →
      ν.map perm.symm (S ×ˢ J) = σ S * volume J := fun J hJ hJ_lt => by
    have hS_eq : S = ⋃ n : ℕ, S ∩ (D_cov n ×ˢ univ) := by
      ext ⟨q, y⟩; simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_univ, and_true]
      have hq : ∃ n, q ∈ D_cov n := by
        have := congrArg (q ∈ ·) hD_cov_union; simpa using this
      exact ⟨fun hS => let ⟨n, hn⟩ := hq; ⟨n, hS, hn⟩, fun ⟨_, hS, _⟩ => hS⟩
    have hdisj_S : Pairwise (Disjoint on fun n : ℕ => S ∩ (D_cov n ×ˢ univ)) := fun i j hij =>
      Set.disjoint_left.mpr fun ⟨q, y⟩ hi hj => Set.disjoint_left.mp (hD_cov_disj hij) hi.2.1 hj.2.1
    have hdisj_SJ : Pairwise (Disjoint on fun n : ℕ => (S ∩ (D_cov n ×ˢ univ)) ×ˢ J) := fun i j hij =>
      Set.disjoint_left.mpr fun ⟨p, u⟩ hi hj => Set.disjoint_left.mp (hdisj_S hij) hi.1 hj.1
    have hSJ_eq : S ×ˢ J = ⋃ n : ℕ, (S ∩ (D_cov n ×ˢ univ)) ×ˢ J := by
      conv_lhs => rw [hS_eq]
      ext ⟨p, u⟩; simp
    rw [hSJ_eq, measure_iUnion hdisj_SJ (fun n => (hS.inter ((hD_cov_m n).prod MeasurableSet.univ)).prod hJ)]
    conv_rhs => rw [hS_eq, measure_iUnion hdisj_S (fun n => hS.inter ((hD_cov_m n).prod MeasurableSet.univ)),
      ← ENNReal.tsum_mul_right]
    congr 1; ext n
    let lam1 : Measure (α × β) := ((ν.map perm.symm).restrict ((D_cov n ×ˢ univ) ×ˢ J)).fst
    let lam2 : Measure (α × β) := (volume J) • (σ.restrict (D_cov n ×ˢ univ))
    have hlam2_univ : lam2 univ = volume J * σ (D_cov n ×ˢ univ) := by
      simp [lam2]
    have hlam1_rect : ∀ (A : Set α) (F : Set β), MeasurableSet A → MeasurableSet F →
        lam1 (A ×ˢ F) = lam2 (A ×ˢ F) := fun A F hA hF => by
      dsimp only [lam1, lam2]
      rw [Measure.fst_apply (hA.prod hF), Measure.restrict_apply (measurable_fst (hA.prod hF)),
        Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hA.prod hF)]
      have h1 : Prod.fst ⁻¹' (A ×ˢ F) ∩ ((D_cov n ×ˢ univ) ×ˢ J) = ((A ∩ D_cov n) ×ˢ F) ×ˢ J := by
        ext ⟨⟨q, y⟩, u⟩; simp; tauto
      have h2 : (A ×ˢ F) ∩ (D_cov n ×ˢ univ) = (A ∩ D_cov n) ×ˢ F := by
        ext ⟨q, y⟩; simp; tauto
      rw [h1, h2, Measure.map_apply perm.symm.measurable (((hA.inter (hD_cov_m n)).prod hF).prod hJ)]
      have h3 : perm.symm ⁻¹' (((A ∩ D_cov n) ×ˢ F) ×ˢ J) = ((A ∩ D_cov n) ×ˢ J) ×ˢ F := by
        ext ⟨⟨q, u⟩, y⟩; simp [perm]; tauto
      rw [h3, hσ_rect (A ∩ D_cov n) F (hA.inter (hD_cov_m n)) hF J hJ, mul_comm]
    have : IsFiniteMeasure lam2 := ⟨by rw [hlam2_univ]; exact ENNReal.mul_lt_top hJ_lt (hσ_cov_lt n)⟩
    have : IsFiniteMeasure lam1 := ⟨by
      have heq := hlam1_rect univ univ MeasurableSet.univ MeasurableSet.univ
      rw [univ_prod_univ] at heq; rw [heq]; exact measure_lt_top lam2 univ⟩
    have hlam_eq : lam1 = lam2 := Measure.ext_prod fun hA hF => hlam1_rect _ _ hA hF
    have hS_eq' := congrArg (fun m : Measure (α × β) => m S) hlam_eq
    dsimp only [lam1, lam2] at hS_eq'
    rw [Measure.fst_apply hS, Measure.restrict_apply (measurable_fst hS),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS] at hS_eq'
    have hpre : Prod.fst ⁻¹' S ∩ ((D_cov n ×ˢ univ) ×ˢ J) = (S ∩ (D_cov n ×ˢ univ)) ×ˢ J := by
      ext ⟨p, u⟩; simp; tauto
    rw [hpre] at hS_eq'
    rw [hS_eq', mul_comm]
  have hI_mono : Monotone (fun m : ℕ => I ∩ Icc (-(m : ℝ)) (m : ℝ)) := fun m₁ m₂ hm =>
    inter_subset_inter_right I (Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hm)) (Nat.cast_le.mpr hm))
  have hSI_mono : Monotone (fun m : ℕ => S ×ˢ (I ∩ Icc (-(m : ℝ)) (m : ℝ))) := fun m₁ m₂ hm =>
    prod_subset_prod_iff.mpr (Or.inl ⟨Subset.rfl, hI_mono hm⟩)
  have hI_union : (⋃ m : ℕ, I ∩ Icc (-(m : ℝ)) (m : ℝ)) = I := by
    ext u; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge |u|
    exact ⟨m, hu, neg_le_of_abs_le hm, le_of_abs_le hm⟩
  have hSI_union : (⋃ m : ℕ, S ×ˢ (I ∩ Icc (-(m : ℝ)) (m : ℝ))) = S ×ˢ I := by
    rw [← prod_iUnion, hI_union]
  rw [← hSI_union, hSI_mono.measure_iUnion]
  conv_rhs => rw [← hI_union, hI_mono.measure_iUnion, ENNReal.mul_iSup]
  congr 1; ext m
  exact h_fin (I ∩ Icc (-(m : ℝ)) (m : ℝ)) (hI.inter measurableSet_Icc)
    (lt_of_le_of_lt (measure_mono inter_subset_right) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))

end SmallParameterStandardMap.Rigidity.R11
