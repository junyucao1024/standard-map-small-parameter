module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1c1b_CompactJetLipBound
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1c2a): Lusin Compact Exhaustion, Piece Subdivision, Target `R09`, & Source Bin Lip

Provides the five reusable building blocks for Stage 2c1c2b (`exhaust_sigmaFin_by_goodCompactPieces`):
1. `instPolishSpace_compSpace` & Lusin's theorem (`exists_isCompact_continuousOn_sdiff_lt`,
   `exists_seq_compact_continuousOn_exhaust`) for finite Borel measures on Polish spaces.
2. `measurable_uncurry_of_caratheodory`: 15-line Carathéodory joint measurability in `(x, t)`.
3. `GoodCompactPiece.restrict` & `subdivide_goodCompactPiece_global_lip`: subdividing any
   `GoodCompactPiece C` into finitely many compact subpieces with a global jet-Lipschitz bound.
4. `target_R09_test_ae`: transferring `R09`'s fixed-scale linear analytic test from
   `scheduleArea L₂.schedule` to `C.σ_fin`-a.e. point via `F.ac₂` and `C.product_eq`.
5. `source_proj_vel_and_w2_lip_of_bin`: unified source bin wrapper combining
   `uniform_bin_single_curve`, `second_jet_step_and_bound`, `w2_all_bound`, and
   `proj_vel_and_secondJet_lip_fin4`.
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

/-! ### 1. Polish space instance, Lusin's theorem, and Carathéodory joint measurability -/

lemma polishSpace_radianCircle : PolishSpace RadianCircle := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨hpos⟩
  exact inferInstance

lemma polishSpace_crossingCode : PolishSpace CrossingCode := by
  have : PolishSpace RadianCircle := polishSpace_radianCircle
  have : PolishSpace RadianTorus := inferInstance
  have : PolishSpace ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : PolishSpace (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : PolishSpace (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : PolishSpace (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : PolishSpace (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  exact inferInstance

lemma polishSpace_compSpace (d : SineSchedule) :
    PolishSpace (((Fin d.period × RadianTorus) × Bool) × CrossingCode) := by
  have : PolishSpace RadianCircle := polishSpace_radianCircle
  have : PolishSpace RadianTorus := inferInstance
  have : PolishSpace (Fin d.period × RadianTorus) := inferInstance
  have : PolishSpace ((Fin d.period × RadianTorus) × Bool) := inferInstance
  have : PolishSpace CrossingCode := polishSpace_crossingCode
  exact inferInstance

/-- **Lusin's theorem** for a finite Borel measure on a Polish space and any measurable map into
a nonempty second-countable topological space. -/
theorem exists_isCompact_continuousOn_sdiff_lt
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Y} (hf : Measurable f)
    {E : Set X} (hE : MeasurableSet E) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set X, K ⊆ E ∧ IsCompact K ∧ ContinuousOn f K ∧ μ (E \ K) < ε := by
  -- Replace `ε` by a finite positive `ε' ≤ ε`
  let ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min (pos_iff_ne_zero.mpr hε) zero_lt_one
  have hε'_ne0 : ε' ≠ 0 := hε'_pos.ne'
  have hε'_ne_top : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  -- Countable open basis `U : ℕ → Set Y`
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis Y
  have hB_ne : B.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    obtain ⟨V, hVB, _, _⟩ := hB_basis.mem_nhds_iff.mp (isOpen_univ.mem_nhds (mem_univ y₀))
    exact ⟨V, hVB⟩
  obtain ⟨U, hU_range⟩ := hB_count.exists_eq_range hB_ne
  have hU_open : ∀ n, IsOpen (U n) := fun n =>
    hB_basis.isOpen (hU_range ▸ mem_range_self n)
  have hU_basis : TopologicalSpace.IsTopologicalBasis (Set.range U) := hU_range ▸ hB_basis
  -- Step 1: compact `K₀ ⊆ E` with `μ (E \ K₀) < ε' / 2`
  have hε2_ne0 : ε' / 2 ≠ 0 := by
    intro h0
    have := ENNReal.div_eq_zero_iff.mp h0
    rcases this with h | h
    · exact hε'_ne0 h
    · exact (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h
  obtain ⟨K₀, hK₀_sub, hK₀_comp, hK₀_lt⟩ :=
    hE.exists_isCompact_sdiff_lt (measure_ne_top μ E) hε2_ne0
  -- Step 2: for each `n`, approximate `K₀ ∩ f⁻¹(U n)` and `K₀ \ f⁻¹(U n)` by compacts `A n, B n`
  have hδ_ne0 : ∀ n : ℕ, ε' / (2 ^ (n + 3) : ℝ≥0∞) ≠ 0 := fun n h0 => by
    rcases ENNReal.div_eq_zero_iff.mp h0 with h | h
    · exact hε'_ne0 h
    · exact (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) h
  have hpair : ∀ n : ℕ,
      ∃ (A B : Set X), A ⊆ K₀ ∩ f ⁻¹' (U n) ∧ IsCompact A ∧ μ ((K₀ ∩ f ⁻¹' (U n)) \ A) < ε' / (2 ^ (n + 3) : ℝ≥0∞) ∧
        B ⊆ K₀ \ f ⁻¹' (U n) ∧ IsCompact B ∧ μ ((K₀ \ f ⁻¹' (U n)) \ B) < ε' / (2 ^ (n + 3) : ℝ≥0∞) := fun n => by
    have hmU : MeasurableSet (f ⁻¹' (U n)) := hf (hU_open n).measurableSet
    obtain ⟨A, hA_sub, hA_comp, hA_lt⟩ :=
      (hK₀_comp.measurableSet.inter hmU).exists_isCompact_sdiff_lt (measure_ne_top μ _) (hδ_ne0 n)
    obtain ⟨B, hB_sub, hB_comp, hB_lt⟩ :=
      (hK₀_comp.measurableSet.diff hmU).exists_isCompact_sdiff_lt (measure_ne_top μ _) (hδ_ne0 n)
    exact ⟨A, B, hA_sub, hA_comp, hA_lt, hB_sub, hB_comp, hB_lt⟩
  choose A B hA_sub hA_comp hA_lt hB_sub hB_comp hB_lt using hpair
  let K : Set X := K₀ ∩ ⋂ n : ℕ, (A n ∪ B n)
  have hK_sub : K ⊆ E := (inter_subset_left).trans hK₀_sub
  have hK_comp : IsCompact K :=
    hK₀_comp.inter_right (isClosed_iInter fun n => (hA_comp n).isClosed.union (hB_comp n).isClosed)
  -- Measure bound `μ (E \ K) < ε' ≤ ε`
  have hdiff_sub : E \ K ⊆ (E \ K₀) ∪ ⋃ n : ℕ, (((K₀ ∩ f ⁻¹' (U n)) \ A n) ∪ ((K₀ \ f ⁻¹' (U n)) \ B n)) := by
    intro x ⟨hxE, hxK⟩
    by_cases hx0 : x ∈ K₀
    · right
      have hnot : ¬ ∀ n, x ∈ A n ∪ B n := fun hall => hxK ⟨hx0, mem_iInter.mpr hall⟩
      push Not at hnot
      obtain ⟨n, hn⟩ := hnot
      rw [mem_union, not_or] at hn
      refine mem_iUnion.mpr ⟨n, ?_⟩
      by_cases hU : x ∈ f ⁻¹' (U n)
      · exact Or.inl ⟨⟨hx0, hU⟩, hn.1⟩
      · exact Or.inr ⟨⟨hx0, hU⟩, hn.2⟩
    · exact Or.inl ⟨hxE, hx0⟩
  have hsum_bd : ∑' n : ℕ, μ (((K₀ ∩ f ⁻¹' (U n)) \ A n) ∪ ((K₀ \ f ⁻¹' (U n)) \ B n)) ≤ ε' / 2 := by
    have hterm : ∀ n : ℕ,
        μ (((K₀ ∩ f ⁻¹' (U n)) \ A n) ∪ ((K₀ \ f ⁻¹' (U n)) \ B n)) ≤ ε' * ((1 / 2 : ℝ≥0∞) ^ (n + 2)) := fun n => by
      have h1 := (measure_union_le _ _).trans (add_le_add (hA_lt n).le (hB_lt n).le)
      refine h1.trans_eq ?_
      rw [← two_mul, show (2 : ℝ≥0∞) ^ (n + 3) = 2 * 2 ^ (n + 2) by ring,
        ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      calc (2 : ℝ≥0∞) * (2⁻¹ * (2 ^ (n + 2))⁻¹ * ε')
          = ((2 : ℝ≥0∞) * 2⁻¹) * (ε' * (2 ^ (n + 2))⁻¹) := by ring
        _ = 1 * (ε' * (2 ^ (n + 2))⁻¹) := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        _ = ε' * (1 / 2 : ℝ≥0∞) ^ (n + 2) := by rw [one_mul, one_div, ENNReal.inv_pow]
    calc ∑' n : ℕ, μ (((K₀ ∩ f ⁻¹' (U n)) \ A n) ∪ ((K₀ \ f ⁻¹' (U n)) \ B n))
        ≤ ∑' n : ℕ, ε' * ((1 / 2 : ℝ≥0∞) ^ (n + 2)) := ENNReal.tsum_le_tsum hterm
      _ = ε' * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 2) := ENNReal.tsum_mul_left
      _ = ε' * ((1 / 2 : ℝ≥0∞) ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) := by
          congr 1; rw [← ENNReal.tsum_mul_left]; congr 1; funext n; ring
      _ = ε' / 2 := by
          have h12 : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
            conv_lhs => arg 1; rw [← ENNReal.add_halves (1 : ℝ≥0∞)]
            exact ENNReal.add_sub_cancel_right (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ 0))
          rw [ENNReal.tsum_geometric, h12, sq, mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one,
            one_div, ENNReal.div_eq_inv_mul, mul_comm]
  have hμ_lt : μ (E \ K) < ε := by
    have h1 : μ (E \ K) ≤ μ (E \ K₀) + ∑' n, μ (((K₀ ∩ f ⁻¹' (U n)) \ A n) ∪ ((K₀ \ f ⁻¹' (U n)) \ B n)) :=
      (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _)))
    have h2 : μ (E \ K₀) + ε' / 2 < ε' :=
      (ENNReal.add_lt_add_right (ENNReal.div_ne_top hε'_ne_top (by norm_num)) hK₀_lt).trans_eq (ENNReal.add_halves ε')
    exact lt_of_le_of_lt (h1.trans (add_le_add le_rfl hsum_bd)) (lt_of_lt_of_le h2 hε'_le)
  -- Continuity of `f` on `K`: for every basis open `U n`, `(f|_K)⁻¹(U n) = ((↑)⁻¹ (B n)ᶜ)` is open in `K`
  have hcont : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hU_basis.continuous_iff.mpr ?_
    rintro V ⟨n, rfl⟩
    have heq : (K.domRestrict f) ⁻¹' (U n) = ((↑) : K → X) ⁻¹' (B n)ᶜ := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, Set.domRestrict_apply, mem_compl_iff]
      constructor
      · intro hfx hxB; exact (hB_sub n hxB).2 hfx
      · intro hxB
        rcases mem_iInter.mp hx.2 n with hxA | hxB'
        · exact (hA_sub n hxA).2
        · exact False.elim (hxB hxB')
    rw [heq]
    exact isOpen_induced (hB_comp n).isClosed.isOpen_compl
  exact ⟨K, hK_sub, hK_comp, hcont, hμ_lt⟩

/-- Exhausting a measurable set `E` up to a `μ`-null set by a sequence of compacts on which `f` is
continuous. -/
theorem exists_seq_compact_continuousOn_exhaust
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Y} (hf : Measurable f)
    {E : Set X} (hE : MeasurableSet E) :
    ∃ K : ℕ → Set X,
      (∀ n : ℕ, K n ⊆ E ∧ IsCompact (K n) ∧ ContinuousOn f (K n)) ∧
      μ (E \ ⋃ n : ℕ, K n) = 0 := by
  have hex : ∀ n : ℕ, ∃ K, K ⊆ E ∧ IsCompact K ∧ ContinuousOn f K ∧
      μ (E \ K) < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := fun n =>
    exists_isCompact_continuousOn_sdiff_lt hf hE (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  choose K hK_sub hK_comp hK_cont hK_lt using hex
  refine ⟨K, fun n => ⟨hK_sub n, hK_comp n, hK_cont n⟩, ?_⟩
  have hle : ∀ n : ℕ, μ (E \ ⋃ m : ℕ, K m) ≤ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := fun n =>
    (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))).trans (hK_lt n).le
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    rw [ENNReal.ofReal_zero] at h
    exact h
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

/-- Carathéodory joint measurability: if `F x t` is measurable in `x` for every fixed `t : ℝ` and
continuous in `t` for every fixed `x : X`, then `Function.uncurry F` is jointly measurable. -/
lemma measurable_uncurry_of_caratheodory {X : Type*} [MeasurableSpace X]
    {F : X → ℝ → ℝ}
    (hmeas_t : ∀ t : ℝ, Measurable (fun x : X => F x t))
    (hcont_x : ∀ x : X, Continuous (fun t : ℝ => F x t)) :
    Measurable (Function.uncurry F) := by
  let Fn : ℕ → X × ℝ → ℝ := fun n p =>
    F p.1 (((Int.floor ((2 : ℝ) ^ n * p.2) : ℤ) : ℝ) / (2 : ℝ) ^ n)
  have hFn_meas : ∀ n : ℕ, Measurable (Fn n) := fun n => by
    intro U hU
    have heq : Fn n ⁻¹' U = ⋃ k : ℤ,
        ({ x : X | F x ((k : ℝ) / (2 : ℝ) ^ n) ∈ U } ×ˢ
          { t : ℝ | Int.floor ((2 : ℝ) ^ n * t) = k }) := by
      ext ⟨x, t⟩
      simp only [mem_preimage, mem_iUnion, mem_prod, Set.mem_ofPred_eq, Fn]
      exact ⟨fun h => ⟨Int.floor ((2 : ℝ) ^ n * t), h, rfl⟩, fun ⟨k, h1, h2⟩ => by rwa [h2]⟩
    rw [heq]
    refine MeasurableSet.iUnion fun k => (hmeas_t _ hU).prod ?_
    have hfl : Measurable (fun t : ℝ => Int.floor ((2 : ℝ) ^ n * t)) :=
      Int.measurable_floor.comp (measurable_const.mul measurable_id)
    exact hfl (measurableSet_singleton k)
  refine measurable_of_tendsto_metrizable hFn_meas (tendsto_pi_nhds.mpr fun ⟨x, t⟩ => ?_)
  have ht_lim : Tendsto (fun n : ℕ => ((Int.floor ((2 : ℝ) ^ n * t) : ℤ) : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 t) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle1 : ((Int.floor ((2 : ℝ) ^ n * t) : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * t := Int.floor_le _
    have hlt2 : (2 : ℝ) ^ n * t - 1 < ((Int.floor ((2 : ℝ) ^ n * t) : ℤ) : ℝ) := by
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * t)]
    have habs : |((Int.floor ((2 : ℝ) ^ n * t) : ℤ) : ℝ) / (2 : ℝ) ^ n - t| < (1 / 2 : ℝ) ^ n := by
      have hdiv_le : ((Int.floor ((2 : ℝ) ^ n * t) : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ t :=
        (div_le_iff₀ h2pos).mpr (by linarith only [hle1])
      have hdiv_gt : t - (1 / 2 : ℝ) ^ n < ((Int.floor ((2 : ℝ) ^ n * t) : ℤ) : ℝ) / (2 : ℝ) ^ n := by
        rw [lt_div_iff₀ h2pos]
        have h1 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        nlinarith only [hlt2, h1]
      exact abs_lt.mpr ⟨by linarith only [hdiv_gt], by linarith only [hdiv_le, show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]⟩
    exact lt_trans habs ((pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hN)
  exact (hcont_x x).continuousAt.tendsto.comp ht_lim


/-! ### 2. Restriction and finite global-Lipschitz subdivision of `GoodCompactPiece` -/

/-- Restrict a `GoodCompactPiece C` to any compact subset `K' ⊆ P.K`, preserving all data and `projJetDist`. -/
def GoodCompactPiece.restrict {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C) (K' : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode))
    (hK'_comp : IsCompact K') (hK'_sub : K' ⊆ P.K) : GoodCompactPiece C where
  K := K'
  K_compact := hK'_comp
  i₁ := P.i₁
  o₁ := P.o₁
  k₁ := P.k₁
  i₂ := P.i₂
  B_max := P.B_max
  r_0 := P.r_0
  r_1 := P.r_1
  L_γ₁ := P.L_γ₁
  L_G₁ := P.L_G₁
  L_γ₂ := P.L_γ₂
  L_G₂ := P.L_G₂
  η_y := P.η_y
  χ_p1 := P.χ_p1
  χ_p2 := P.χ_p2
  K_p := P.K_p
  hBmax := P.hBmax
  hr0_pos := P.hr0_pos
  hr0_half := P.hr0_half
  h4Br0 := P.h4Br0
  hr1_pos := P.hr1_pos
  hr1_lt := P.hr1_lt
  hLγ₁ := P.hLγ₁
  hLG₁ := P.hLG₁
  hLγ₂ := P.hLγ₂
  hLG₂ := P.hLG₂
  hηy_pos := P.hηy_pos
  hχp1 := P.hχp1
  hχp2 := P.hχp2
  hKp := P.hKp
  z₁ := P.z₁
  z₂ := P.z₂
  E₁ := P.E₁
  Y₁ := P.Y₁
  b₁ := P.b₁
  w2₂_0 := P.w2₂_0
  γ₁_C := P.γ₁_C
  G₁_C := P.G₁_C
  γ₂_C := P.γ₂_C
  G₂_C := P.G₂_C
  z₁_cont := P.z₁_cont.mono hK'_sub
  z₂_cont := P.z₂_cont.mono hK'_sub
  E₁_cont := P.E₁_cont.mono hK'_sub
  Y₁_cont := P.Y₁_cont.mono hK'_sub
  b₁_cont := P.b₁_cont.mono hK'_sub
  w2₂_0_cont := P.w2₂_0_cont.mono hK'_sub
  mem_spec := fun x hx => P.mem_spec x (hK'_sub hx)
  source_lip := fun x hx x' hx' => P.source_lip x (hK'_sub hx) x' (hK'_sub hx')
  target_lip := fun x hx x' hx' => P.target_lip x (hK'_sub hx) x' (hK'_sub hx')
  curve_spec := fun x hx => P.curve_spec x (hK'_sub hx)

lemma projJetDist_symm {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C) (x x' : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    projJetDist P x x' = projJetDist P x' x := by
  have hneg : ∀ u v : ℝ × ℝ, norm2 (v - u) = norm2 (u - v) := fun u v => by
    rw [show v - u = (-1 : ℝ) • (u - v) by ext <;> simp, norm2_smul]; norm_num
  unfold projJetDist
  rw [hneg (P.z₂ x) (P.z₂ x'), hneg x.2.2.2.2.2.2.2 x'.2.2.2.2.2.2.2,
    hneg ((2 : ℝ) • (P.w2₂_0 x + P.b₁ x • x.2.2.2.2.2.2.2))
      ((2 : ℝ) • (P.w2₂_0 x' + P.b₁ x' • x'.2.2.2.2.2.2.2))]

lemma projJetDist_triangle {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C) (x y z : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    projJetDist P x z ≤ projJetDist P x y + projJetDist P y z := by
  have htri : ∀ a b c : ℝ × ℝ, norm2 (c - a) ≤ norm2 (b - a) + norm2 (c - b) := fun a b c => by
    rw [show c - a = (b - a) + (c - b) by abel]; exact norm2_add_le _ _
  unfold projJetDist
  linarith [htri (P.z₂ x) (P.z₂ y) (P.z₂ z), htri x.2.2.2.2.2.2.2 y.2.2.2.2.2.2.2 z.2.2.2.2.2.2.2,
    htri ((2 : ℝ) • (P.w2₂_0 x + P.b₁ x • x.2.2.2.2.2.2.2))
      ((2 : ℝ) • (P.w2₂_0 y + P.b₁ y • y.2.2.2.2.2.2.2))
      ((2 : ℝ) • (P.w2₂_0 z + P.b₁ z • z.2.2.2.2.2.2.2))]

/-- Any `GoodCompactPiece C` can be covered by finitely many restricted `GoodCompactPiece C`s
on each of which `projJetDist ≤ C_lip * norm2 (Δz₁)` holds globally. -/
theorem subdivide_goodCompactPiece_global_lip {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C) :
    ∃ (M : ℕ) (Q : Fin M → GoodCompactPiece C) (C_lip : ℝ),
      0 ≤ C_lip ∧
      P.K = ⋃ j : Fin M, (Q j).K ∧
      ∀ j : Fin M, (Q j).z₁ = P.z₁ ∧ (Q j).z₂ = P.z₂ ∧ (Q j).E₁ = P.E₁ ∧ (Q j).Y₁ = P.Y₁ ∧
        ∀ x ∈ (Q j).K, ∀ x' ∈ (Q j).K,
          projJetDist (Q j) x x' ≤ C_lip * norm2 ((Q j).z₁ x' - (Q j).z₁ x) := by
  obtain ⟨δ₀, C_lip, hδ₀, hClip, hloc⟩ := exists_jetLip_on_goodCompactPiece P
  have hcont_c : ∀ c, ContinuousOn (fun y => projJetDist P c y) P.K := fun c => by
    have hn2 : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hY₂_c : Continuous (fun y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode => y.2.2.2.2.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    have h1 := hn2.comp_continuousOn (P.z₂_cont.sub (continuousOn_const (c := P.z₂ c)))
    have h2 := hn2.comp_continuousOn ((hY₂_c.continuousOn (s := P.K)).sub (continuousOn_const (c := c.2.2.2.2.2.2.2)))
    have hjet : ContinuousOn (fun y => (2 : ℝ) • (P.w2₂_0 y + P.b₁ y • y.2.2.2.2.2.2.2)) P.K :=
      (continuousOn_const (c := (2 : ℝ))).smul (P.w2₂_0_cont.add (P.b₁_cont.smul (hY₂_c.continuousOn (s := P.K))))
    have h3 := hn2.comp_continuousOn (hjet.sub (continuousOn_const (c := (2 : ℝ) • (P.w2₂_0 c + P.b₁ c • c.2.2.2.2.2.2.2))))
    exact (h1.add h2).add h3
  have hopen_c : ∀ c ∈ P.K, ∃ V : Set _, IsOpen V ∧ c ∈ V ∧
      ∀ y ∈ P.K ∩ V, projJetDist P c y < δ₀ / 3 := fun c hc => by
    have h0 : projJetDist P c c = 0 := by simp [projJetDist, norm2, normSq2]
    have hnhds : { y | projJetDist P c y < δ₀ / 3 } ∈ 𝓝[P.K] c :=
      (hcont_c c c hc).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds (show projJetDist P c c < δ₀ / 3 by rw [h0]; positivity))
    obtain ⟨V, hV_open, hcV, hV_sub⟩ := mem_nhdsWithin.mp hnhds
    exact ⟨V, hV_open, hcV, fun y ⟨hyK, hyV⟩ => hV_sub ⟨hyV, hyK⟩⟩
  let V_of : P.K → Set _ := fun c => (hopen_c c.1 c.2).choose
  have hV_open : ∀ c : P.K, IsOpen (V_of c) := fun c => (hopen_c c.1 c.2).choose_spec.1
  have hV_mem : ∀ c : P.K, c.1 ∈ V_of c := fun c => (hopen_c c.1 c.2).choose_spec.2.1
  have hV_lt : ∀ c : P.K, ∀ y ∈ P.K ∩ V_of c, projJetDist P c.1 y < δ₀ / 3 :=
    fun c => (hopen_c c.1 c.2).choose_spec.2.2
  have hcov : P.K ⊆ ⋃ c : P.K, V_of c := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem ⟨x, hx⟩⟩
  obtain ⟨t, ht_cov⟩ := P.K_compact.elim_finite_subcover V_of hV_open hcov
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let K_piece : Fin t.card → Set _ := fun j => P.K ∩ { y | projJetDist P (e j).1.1 y ≤ δ₀ / 3 }
  have hK_comp : ∀ j : Fin t.card, IsCompact (K_piece j) := fun j => by
    have hcl : IsClosed { y : P.K | projJetDist P (e j).1.1 y.1 ≤ δ₀ / 3 } :=
      isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp (hcont_c (e j).1.1))
    have hKsub : K_piece j = ((↑) : P.K → _) '' { y : P.K | projJetDist P (e j).1.1 y.1 ≤ δ₀ / 3 } := by
      ext y; simp only [K_piece, mem_inter_iff, Set.mem_ofPred_eq, mem_image, Subtype.exists]
      exact ⟨fun ⟨hyK, hle⟩ => ⟨y, hyK, hle, rfl⟩, fun ⟨_, hyK, hle, heq⟩ => by subst heq; exact ⟨hyK, hle⟩⟩
    rw [hKsub]
    have : CompactSpace P.K := isCompact_iff_compactSpace.mp P.K_compact
    exact hcl.isCompact.image continuous_subtypeVal
  let Q : Fin t.card → GoodCompactPiece C := fun j => P.restrict (K_piece j) (hK_comp j) inter_subset_left
  refine ⟨t.card, Q, C_lip, hClip, ?_, fun j => ⟨rfl, rfl, rfl, rfl, fun x hx x' hx' => ?_⟩⟩
  · ext y
    simp only [mem_iUnion]
    constructor
    · intro hyK
      obtain ⟨c, hc_t, hyV⟩ := mem_iUnion₂.mp (ht_cov hyK)
      exact ⟨e.symm ⟨c, hc_t⟩, hyK, by
        simpa [e.apply_symm_apply] using (hV_lt c y ⟨hyK, hyV⟩).le⟩
    · rintro ⟨j, hyK, _⟩; exact hyK
  · have hd_lt : projJetDist P x x' < δ₀ := by
      have h1 : projJetDist P x (e j).1.1 ≤ δ₀ / 3 := by rw [projJetDist_symm]; exact hx.2
      have h2 : projJetDist P (e j).1.1 x' ≤ δ₀ / 3 := hx'.2
      linarith [projJetDist_triangle P x (e j).1.1 x', hδ₀]
    exact hloc x hx.1 x' hx'.1 hd_lt

/-! ### 3. Transferring `R09`'s fixed-scale linear analytic test to `C.σ_fin` -/

private lemma scheduleArea_null_orbit_closure {A : ℝ} {d : SineSchedule}
    {N : Set (Fin d.period × RadianTorus)} (hN_m : MeasurableSet N) (hN0 : scheduleArea d N = 0) :
    let N_orb : Set (Fin d.period × RadianTorus) :=
      (⋃ n : ℕ, ((scheduleMap A d)^[n]) ⁻¹' N) ∪ (⋃ n : ℕ, ((scheduleInvMap A d)^[n]) ⁻¹' N)
    MeasurableSet N_orb ∧ scheduleArea d N_orb = 0 := by
  intro N_orb
  have hm_fwd : ∀ n : ℕ, Measurable ((scheduleMap A d)^[n]) := fun n =>
    (measurePreserving_scheduleMap A d).iterate n |>.measurable
  have hm_bwd : ∀ n : ℕ, Measurable ((scheduleInvMap A d)^[n]) := fun n =>
    (measurePreserving_scheduleInvMap A d).iterate n |>.measurable
  refine ⟨(MeasurableSet.iUnion fun n => hm_fwd n hN_m).union (MeasurableSet.iUnion fun n => hm_bwd n hN_m), ?_⟩
  refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
  have h1 : scheduleArea d (⋃ n : ℕ, ((scheduleMap A d)^[n]) ⁻¹' N) = 0 :=
    measure_iUnion_null fun n => by
      rw [((measurePreserving_scheduleMap A d).iterate n).measure_preimage hN_m.nullMeasurableSet]; exact hN0
  have h2 : scheduleArea d (⋃ n : ℕ, ((scheduleInvMap A d)^[n]) ⁻¹' N) = 0 :=
    measure_iUnion_null fun n => by
      rw [((measurePreserving_scheduleInvMap A d).iterate n).measure_preimage hN_m.nullMeasurableSet]; exact hN0
  rw [h1, h2, add_zero]

private lemma dateShiftCoord_point_mem_orb {A : ℝ} {d : SineSchedule}
    (q : CrossingCoord d) (m : ℤ) {N : Set (Fin d.period × RadianTorus)}
    (hmem : (dateShiftCoord A d m q).1.1 ∈ N) :
    q.1.1 ∈ (⋃ n : ℕ, ((scheduleMap A d)^[n]) ⁻¹' N) ∪
      (⋃ n : ℕ, ((scheduleInvMap A d)^[n]) ⁻¹' N) := by
  have hfwd : ∀ k : ℕ, (dateShiftCoord A d (k : ℤ) q).1.1 = (scheduleMap A d)^[k] q.1.1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      change ((dateStepCoord A d)^[k + 1] q).1.1 = (scheduleMap A d)^[k + 1] q.1.1
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (scheduleMap A d) ih
  have hbwd : ∀ k : ℕ, ((dateStepInvCoord A d)^[k] q).1.1 = (scheduleInvMap A d)^[k] q.1.1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (scheduleInvMap A d) ih
  cases m with
  | ofNat k => exact Or.inl (mem_iUnion.mpr ⟨k, by rw [mem_preimage, ← hfwd k]; exact hmem⟩)
  | negSucc k =>
    exact Or.inr (mem_iUnion.mpr ⟨k + 1, by rw [mem_preimage, ← hbwd (k + 1)]; exact hmem⟩)

/-- Transfer of `R09`'s fixed-scale linear analytic test to `C.σ_fin`-a.e. point `x`. -/
theorem target_R09_test_ae {γ : ℝ} (hγ : 1 < γ) {L₁ L₂ : RigidityLabel γ}
    (hL₂_not_exc : L₂.scale ∉ D_exc_R08 γ hγ)
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) :
    ∀ᵐ x ∂C.σ_fin,
      ∃ i₂ : Fin L₂.schedule.period, x.2.2.2.2.1 = i₂.val ∧
        ∀ (z₂_lift : ℝ × ℝ) (χ₂ : ℝ),
          radianLiftProj z₂_lift = x.2.2.2.2.2.1 →
          IsScheduleRegular L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 χ₂ →
          (B_orth L₂.multiplier).det * det2 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 = 1 →
          ∀ (C₂ : CanonicalStableCurve L₂.scale L₂.schedule i₂.val z₂_lift x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det),
          ∀ (a₁ b₁ : ℝ) (S : Set ℝ) (V : ℝ → ℝ × ℝ) (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
            a₁ < b₁ → MeasurableSet S → S ⊆ Ioo a₁ b₁ → 0 < volume S →
            AnalyticOnNhd ℝ V (Ioo a₁ b₁) →
            (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => J t i j) (Ioo a₁ b₁)) →
            (∀ᵐ t ∂(volume.restrict S),
              ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
                (B_orth L₂.multiplier).det * det2 E_t (deriv (C₂.Γ 0) t) = 1 ∧
                IsScheduleRegular L₂.scale L₂.schedule (i₂, radianLiftProj (C₂.Γ 0 t)) E_t (deriv (C₂.Γ 0) t) χ_t ∧
                scheduleSignedSecant L₂.scale L₂.schedule i₂.val (C₂.Γ 0 t) E_t (V t) 0 =
                  det2 E_t (matApp (J t) E_t)) →
            ∀ t ∈ Ioo a₁ b₁, V t = (0, 0) ∧ J t 0 1 = 0 ∧ J t 1 0 = 0 ∧ J t 0 0 = J t 1 1 := by
  have hB₂_ne : (B_orth L₂.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L₂.multiplier_ne_zero
  have hnot2 : L₂.scale ∉ D_exc_2_R08 γ hγ :=
    not_mem_D_exc_2_of_not_mem_D_exc_R08 hγ L₂.scale_pos hL₂_not_exc
  have hdag_ae := curveCDag_no_approxLinExp_ae hγ L₂.valid_schedule L₂.scale_pos hnot2 hB₂_ne
  obtain ⟨N₂, hN₂_sub, hN₂_m, hN₂_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hdag_ae)
  let N₂_orb : Set (Fin L₂.schedule.period × RadianTorus) :=
    (⋃ n : ℕ, ((scheduleMap L₂.scale L₂.schedule)^[n]) ⁻¹' N₂) ∪
    (⋃ n : ℕ, ((scheduleInvMap L₂.scale L₂.schedule)^[n]) ⁻¹' N₂)
  obtain ⟨hNorb_m, hNorb_0⟩ := scheduleArea_null_orbit_closure (A := L₂.scale) hN₂_m hN₂_0
  -- `N₂_orb` has `F.μ`-measure `0` on coordinate 2 via `F.ac₂`
  have hF_null : F.μ { p : CrossingCode × CrossingCode | (codeToCoord L₂ p.2).1.1 ∈ N₂_orb } = 0 := by
    let S_coord : Set (CrossingCoord L₂.schedule) := { q | q.1.1 ∈ N₂_orb }
    have hS_m : MeasurableSet S_coord := (measurable_fst.comp measurable_fst) hNorb_m
    have href_0 : crossingRef L₂.schedule S_coord = 0 := by
      have hprod : S_coord = (N₂_orb ×ˢ (univ : Set Bool)) ×ˢ (univ : Set ℝ) := by
        ext ⟨⟨z, o⟩, u⟩; simp [S_coord]
      rw [hprod, crossingRef, Measure.prod_prod, orientedArea, Measure.prod_prod, hNorb_0, zero_mul, zero_mul]
    have hres_0 : ((crossingRef L₂.schedule).restrict (fundDomCoord L₂)) S_coord = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans href_0.le) bot_le
    have hmap_0 : (F.μ.snd.map (codeToCoord L₂)) S_coord = 0 := F.ac₂ hres_0
    rw [Measure.map_apply (measurable_codeToCoord L₂) hS_m, Measure.snd_apply ((measurable_codeToCoord L₂) hS_m)] at hmap_0
    exact hmap_0
  -- Push forward to `C.σ_fin` via `C.product_eq`
  have hσ_N₂ : ∀ᵐ x ∂C.σ_fin, (codeToCoord L₂ x.2).1.1 ∉ N₂ := by
    have : SigmaFinite C.σ := C.σ_sf
    refine C.σ_fin_ac (ae_of_product_eq_ae C.product_eq ?_)
    let ρ : Measure (CrossingCoord L₁.schedule × CrossingCode) := F.μ.map (Prod.map (codeToCoord L₁) id)
    let Bad : Set (CrossingCoord L₁.schedule × CrossingCode) := { y | (codeToCoord L₂ y.2).1.1 ∈ N₂ }
    have hBad_m : MeasurableSet Bad := ((measurable_fst.comp measurable_fst).comp ((measurable_codeToCoord L₂).comp measurable_snd)) hN₂_m
    rw [ae_iff]; simp only [not_not]; change ((dateLift L₁ ρ).map (compMap γ L₁)) Bad = 0
    rw [Measure.map_apply (measurable_compMap γ L₁) hBad_m, dateLift_apply L₁ ρ ((measurable_compMap γ L₁) hBad_m)]
    refine ENNReal.tsum_eq_zero.mpr fun n => ?_
    have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : CrossingCode → CrossingCode)) :=
      (measurable_codeToCoord L₁).prodMap measurable_id
    rw [Measure.map_apply hmap_m (((measurable_dateShiftCoord L₁.scale L₁.schedule n).prodMap measurable_id)
      ((measurable_compMap γ L₁) hBad_m))]
    have hunion0 : F.μ ({ p : CrossingCode × CrossingCode |
        labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
        labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
        p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ }ᶜ ∪
        { p : CrossingCode × CrossingCode | (codeToCoord L₂ p.2).1.1 ∈ N₂_orb }) = 0 :=
      le_antisymm ((measure_union_le _ _).trans (by rw [F.supp, hF_null]; simp)) bot_le
    refine measure_mono_null (fun p hp => ?_) hunion0
    by_cases hsupp : labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
        labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧ p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ
    · right
      obtain ⟨_, hreg_q₂, henc₂, _, _⟩ := regular_of_isRegCode_label hsupp.2.1 hsupp.2.2.2.1
      let q₂ : CrossingCoord L₂.schedule := codeToCoord L₂ p.2
      let u := (dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1)).2 -
        logNormStableVel L₁.scale L₁.schedule (dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1)).1
      have hcf : codeToFund γ (codeHeightShift (-u) p.2) =
          coordToCode L₂ (toFundDom L₂ (heightShiftCoord (-u) q₂)) := by
        rw [← henc₂, codeHeightShift_coordToCode L₂ (-u)]
        exact codeToFund_coordToCode L₂ hreg_q₂
      have hmem_N₂ : (codeToCoord L₂ (codeToFund γ (codeHeightShift (-u) p.2))).1.1 ∈ N₂ := hp
      rw [hcf, codeToCoord_coordToCode L₂] at hmem_N₂
      have hmem_shift : (dateShiftCoord L₂.scale L₂.schedule
          (fundDomDate L₂ (heightShiftCoord (-u) q₂)) (heightShiftCoord (-u) q₂)).1.1 ∈ N₂ := hmem_N₂
      exact dateShiftCoord_point_mem_orb (heightShiftCoord (-u) q₂) _ hmem_shift
    · exact Or.inl hsupp
  -- Combine `hσ_N₂` with `C.supp_ae` and apply `fixed_scale_linear_analytic_test`
  filter_upwards [C.supp_ae, hσ_N₂] with x hx_supp hx_notN₂
  have hi₂_lt : x.2.2.2.2.1 < L₂.schedule.period := by
    obtain ⟨_, _, henc₂, _, _⟩ := regular_of_isRegCode_label hx_supp.2.1 hx_supp.2.2.1
    have hpt : (codeToCoord L₂ x.2).1.1.1.val = x.2.2.2.2.1 % L₂.schedule.period := rfl
    have henc_k : (coordToCode L₂ (codeToCoord L₂ x.2)).2.2.2.1 = (codeToCoord L₂ x.2).1.1.1.val := rfl
    rw [← henc₂] at *
    exact (codeToCoord L₂ x.2).1.1.1.isLt
  let i₂ : Fin L₂.schedule.period := ⟨x.2.2.2.2.1, hi₂_lt⟩
  refine ⟨i₂, rfl, fun z₂_lift χ₂ hz₂ hreg₂ hbr₂ C₂ => ?_⟩
  have hpt_eq : (codeToCoord L₂ x.2).1.1 = (i₂, x.2.2.2.2.2.1) := by
    dsimp only [codeToCoord, i₂]; congr 1; ext; exact Nat.mod_eq_of_lt hi₂_lt
  have hdag_x := not_not.mp fun hbad => hx_notN₂ (hN₂_sub (by rwa [hpt_eq]))
  have hdag_C₂ := (hdag_x z₂_lift x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 χ₂ hz₂ hreg₂ hbr₂ C₂).2
  intro a₁ b₁ S V J hab hSm hSs hSp hVa hJa hae
  exact fixed_scale_linear_analytic_test L₂.scale_pos hB₂_ne hz₂ hreg₂ hbr₂ C₂ hdag_C₂
    hab hSm hSs hSp hVa hJa hae

/-! ### 4. Source bin wrapper: uniform `C_Y, C_w0, B_max` from `(i₁, k₁, χ₁, K_f1)` -/

/-- Unified source bin wrapper: from forward exponential bounds `(χ₁, K_f1)` on a fixed source
chart `k₁ : Fin 4` and sheet `i₁`, derives uniform constants `B_max, C_Y, C_w0 ≥ 0` bounding
`|b₁| ≤ B_max`, `norm2 (Y' - Y) ≤ C_Y * norm2 (z' - z)`, and
`norm2 ((w2' + (b' - b) • Y') - w2) ≤ C_w0 * norm2 (z' - z)`. -/
theorem source_proj_vel_and_w2_lip_of_bin
    {A A_hi a χ₁ K_f1 : ℝ} {d : SineSchedule} (i₁ : Fin d.period) (k₁ : Fin 4)
    (hA : 0 < A) (hA_hi : A ≤ A_hi) (hAhi : 1 ≤ A_hi) (ha : a ≠ 0)
    (hχ₁ : 0 < χ₁) (hKf1 : 1 ≤ K_f1) :
    ∃ (B_max C_Y C_w0 : ℝ), 0 ≤ B_max ∧ 0 ≤ C_Y ∧ 0 ≤ C_w0 ∧
      ∀ (z₀ E Y : ℝ × ℝ) (χ : ℝ),
        IsScheduleRegular A d (i₁, radianLiftProj z₀) E Y χ →
        (B_orth a).det * det2 E Y = 1 →
        projCoord k₁ Y = 1 →
        ∀ (C : CanonicalStableCurve A d i₁.val z₀ E Y (B_orth a).det),
        (∀ l : ℕ,
          norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₁.val) z₀ l) E) ≤
            K_f1 * Real.exp ((1001 / 1000) * χ₁ * (l : ℝ)) ∧
          norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₁.val) z₀ l) Y) ≤
            K_f1 * Real.exp (-(999 / 1000) * χ₁ * (l : ℝ))) →
        let w2_0 : ℝ × ℝ := ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
          (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
        let b : ℝ := -projCoord k₁ w2_0
        |b| ≤ B_max ∧
        ∀ (z₀' E' Y' : ℝ × ℝ) (χ' : ℝ),
          IsScheduleRegular A d (i₁, radianLiftProj z₀') E' Y' χ' →
          (B_orth a).det * det2 E' Y' = 1 →
          projCoord k₁ Y' = 1 →
          ∀ (C' : CanonicalStableCurve A d i₁.val z₀' E' Y' (B_orth a).det),
          (∀ l : ℕ,
            norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₁.val) z₀' l) E') ≤
              K_f1 * Real.exp ((1001 / 1000) * χ₁ * (l : ℝ)) ∧
            norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₁.val) z₀' l) Y') ≤
              K_f1 * Real.exp (-(999 / 1000) * χ₁ * (l : ℝ))) →
          let w2'_0 : ℝ × ℝ := ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
            (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
          let b' : ℝ := -projCoord k₁ w2'_0
          norm2 (Y' - Y) ≤ C_Y * norm2 (z₀' - z₀) ∧
          norm2 ((w2'_0 + (b' - b) • Y') - w2_0) ≤ C_w0 * norm2 (z₀' - z₀) := by
  let K_B := B_orth_K a
  obtain ⟨hKB, hBdet, _, _, _⟩ := B_orth_bounds ha
  change 1 ≤ K_B at hKB; change |(B_orth a).det| ≤ K_B at hBdet
  let d_max := schedEntryMax d
  have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
  let c_seq : ℤ → ℝ := fun k => d.entry ((i₁.val : ℤ) + k).natAbs
  have hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max := fun n => abs_entry_le_schedEntryMax d _
  let C_q := binCQuad K_B K_f1 A_hi d_max χ₁
  have hCq : 0 ≤ C_q := binCQuad_nonneg hχ₁ hKB hKf1 hAhi hd1
  let i_cut := binCutoff K_B K_f1 A_hi d_max χ₁ 10
  let C_w2 := binCw2All (max (A_hi * d_max) K_f1) K_f1 C_q χ₁ i_cut
  have hKm1 : 1 ≤ max (A_hi * d_max) K_f1 := le_trans hKf1 (le_max_right _ _)
  have hCw2 : 0 ≤ C_w2 := binCw2All_nonneg (by positivity) (by linarith only [hKf1]) hCq χ₁ i_cut
  let K_f1' := max 1 |a| * K_f1
  have hKf1' : 1 ≤ K_f1' := by have : 1 ≤ max (1 : ℝ) |a| := le_max_left _ _; dsimp [K_f1']; nlinarith only [this, hKf1]
  let C_Y := (A_hi * d_max * binCTrig 1 K_f1' A_hi d_max χ₁ * K_f1' ^ 2) * (1 - Real.exp (-(978 / 1000) * χ₁))⁻¹
  let C_DY := binCDY 1 K_f1' A_hi d_max χ₁ * (1 + C_Y)
  let C_trig := binCTrig 1 K_f1' A_hi d_max χ₁ * (1 + C_Y)
  let C_detw := A_hi * d_max * (C_trig * K_f1' ^ 3 + 3 * K_f1' ^ 2 * C_DY) * (1 - Real.exp (-(1968 / 1000) * χ₁))⁻¹
  let C_w0 := C_detw + C_Y * C_w2 * (2 + K_f1')
  have hCtrig_nn : 0 ≤ binCTrig 1 K_f1' A_hi d_max χ₁ := (binCTrig_pos hχ₁ le_rfl hKf1' hAhi hd1).le
  have hCDY_nn : 0 ≤ binCDY 1 K_f1' A_hi d_max χ₁ := (binCDY_pos hχ₁ le_rfl hKf1' hAhi hd1).le
  have hq978 : Real.exp (-(978 / 1000) * χ₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ₁])
  have hq1968 : Real.exp (-(1968 / 1000) * χ₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ₁])
  have hCY_nn : 0 ≤ C_Y := mul_nonneg (by positivity) (inv_pos.mpr (sub_pos.mpr hq978)).le
  have hCw0_nn : 0 ≤ C_w0 := by
    have hCDY' : 0 ≤ C_DY := mul_nonneg hCDY_nn (by linarith only [hCY_nn])
    have hCtr' : 0 ≤ C_trig := mul_nonneg hCtrig_nn (by linarith only [hCY_nn])
    have hCdw : 0 ≤ C_detw := mul_nonneg (by positivity) (inv_pos.mpr (sub_pos.mpr hq1968)).le
    dsimp only [C_w0]; positivity
  -- Helper producing `(w2_step, w2_all)` and identifying `w2 0` with `C`
  have hw2_pack : ∀ (z₀ E Y : ℝ × ℝ) (χ : ℝ)
      (hreg : IsScheduleRegular A d (i₁, radianLiftProj z₀) E Y χ)
      (hbr : (B_orth a).det * det2 E Y = 1)
      (C : CanonicalStableCurve A d i₁.val z₀ E Y (B_orth a).det)
      (hEY : ∀ l : ℕ,
        norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₁.val) z₀ l) E) ≤
          K_f1 * Real.exp ((1001 / 1000) * χ₁ * (l : ℝ)) ∧
        norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₁.val) z₀ l) Y) ≤
          K_f1 * Real.exp (-(999 / 1000) * χ₁ * (l : ℝ))),
      let D := mkRegularOrbitData hA (by rw [det_B_orth]; exact ha) rfl hreg hbr
      let w2 : ℕ → ℝ × ℝ := fun l =>
        ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D.Γ (l : ℤ) s).1) 0,
         (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D.Γ (l : ℤ) s).2) 0)
      w2 0 = ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) ∧
      (∀ l : ℕ, w2 (l + 1) =
        matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ) (sineOrbit (fun m => A * c_seq m) z₀ l)) (w2 l) +
        (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1 *
          ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1) ^ 2, 0)) ∧
      (∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₁ * (l : ℝ))) := by
    intro z₀ E Y χ hreg hbr C hEY D w2
    have hχ_lo : (999 / 1000) * χ₁ ≤ χ := regular_exponent_ge_of_decay hKf1 rfl hreg (fun n => (hEY n).2)
    obtain ⟨hZ_ub, _⟩ := uniform_bin_single_curve (z := (i₁, radianLiftProj z₀))
      hA hA_hi (by rw [det_B_orth]; exact ha) hBdet hχ₁ hχ_lo hKB hKf1 hAhi hd1
      (by norm_num : (0 : ℝ) < 10) hc_bd rfl hreg hbr (fun n => (hEY n).1) (fun n => (hEY n).2)
    let K_s : ℤ → ℝ := fun k => A * c_seq k
    have hK_bd : ∀ l : ℕ, |K_s (l : ℤ)| ≤ max (A_hi * d_max) K_f1 := fun l =>
      le_trans (by dsimp [K_s]; rw [abs_mul, abs_of_pos hA]
                   exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith only [hAhi]))
        (le_max_left _ _)
    have hR_ge1 : ∀ l : ℕ, 1 ≤ Real.exp ((800 / 1000) * χ₁ * (l : ℝ)) := fun l =>
      Real.one_le_exp (mul_nonneg (by positivity) (Nat.cast_nonneg l))
    let Z_c : ℕ → ℂ → ℂ × ℂ := fun l w => D.Γ_C (l : ℤ) w - toC2 (sineOrbit K_s z₀ l)
    have hw2_p := second_jet_step_and_bound (K_seq := K_s) (z₀ := z₀) (Y := Y)
      (Γ_r := fun l => D.Γ (l : ℤ)) (Z_c := Z_c) (i_cut := i_cut) hχ₁ hKm1 hCq hK_bd
      (fun l => (hEY l).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
      (fun l => ((D.differentiable_Γ_C (l : ℤ)).sub (differentiable_const _)).differentiableOn)
      (fun l s _ => by dsimp [Z_c]; rw [← D.toC2_Γ]; abel_nf)
      (fun l => by change re2 (D.Γ_C (l : ℤ) 0) = _; rw [(D.Γ_C_zero_at_nat l).1, re2_toC2]; rfl)
      (fun l => by rw [D.deriv_Γ_eq_re2 (l : ℤ) 0, Complex.ofReal_zero, (D.Γ_C_zero_at_nat l).2, re2_toC2]; rfl)
      (fun l s => by rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega]; exact D.Γ_transport (l : ℤ) s)
      (fun l hl w hw => by
        have hw4 : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₁ * (l : ℝ))) := by
          rw [mem_ball, dist_zero_right] at hw ⊢; linarith [hR_ge1 l]
        have hq := (hZ_ub l hl l le_rfl w hw4).2.2.1
        have hw1 : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
        have hw2_1 : ‖w‖ ^ 2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg w) hw1 2).trans_eq (one_pow 2)
        exact (hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2_1 hCq) (Real.exp_nonneg _))).trans_eq (by ring))
    have hw2_all := w2_all_bound hχ₁ hKm1 hKf1 hCq hK_bd (fun l => (hEY l).2) hw2_p.1 hw2_p.2.1
    have hC_eq : C.Γ 0 = D.Γ 0 := funext fun t =>
      canonicalCurve_unique hA (by rw [det_B_orth]; exact ha) rfl hreg hbr C
        (mkCanonicalCurve hA (by rw [det_B_orth]; exact ha) rfl hreg hbr) 0 t
    exact ⟨by dsimp only [w2]; rw [hC_eq]; rfl, hw2_p.1, hw2_all⟩
  refine ⟨C_w2, C_Y, C_w0, hCw2, hCY_nn, hCw0_nn, fun z₀ E Y χ hreg hbr hYc C hEY => ?_⟩
  obtain ⟨hw0, hw_step, hw_all⟩ := hw2_pack z₀ E Y χ hreg hbr C hEY
  have hself := proj_vel_and_secondJet_lip_fin4 (c_seq := c_seq) k₁ hχ₁ hKf1 hAhi hd1 ha hCw2 hc_bd hA hA_hi
    hbr hbr hYc hYc (fun l => (hEY l).1) (fun l => (hEY l).2) (fun l => (hEY l).1) (fun l => (hEY l).2)
    hw_step hw_step hw_all hw_all
  refine ⟨by rw [← hw0]; exact hself.1, fun z₀' E' Y' χ' hreg' hbr' hYc' C' hEY' => ?_⟩
  obtain ⟨hw0', hw'_step, hw'_all⟩ := hw2_pack z₀' E' Y' χ' hreg' hbr' C' hEY'
  have htwo := proj_vel_and_secondJet_lip_fin4 (c_seq := c_seq) k₁ hχ₁ hKf1 hAhi hd1 ha hCw2 hc_bd hA hA_hi
    hbr hbr' hYc hYc' (fun l => (hEY l).1) (fun l => (hEY l).2) (fun l => (hEY' l).1) (fun l => (hEY' l).2)
    hw_step hw'_step hw_all hw'_all
  rw [← hw0, ← hw0']
  exact ⟨htwo.2.2.1, htwo.2.2.2⟩

end SmallParameterStandardMap.Rigidity.R11
