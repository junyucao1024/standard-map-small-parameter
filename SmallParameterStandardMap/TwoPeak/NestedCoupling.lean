module

public import OAI.Dynamics.StandardMap.Coupling.FiniteMaximalCoupling
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-!
# Nested Compact-Partition Coupling & Full-Stage Conditional Restoration (`R07` L117, `R17` L97–100)

Proves the simultaneous subsequence coupling and full-stage conditional restoration theorem used in
`R07`, `R16`, `R17`, and `R18`:
Given any sequence of probability spaces `(Ω n, ℙ n)` with measurable record maps `recMap n : Ω n → K`
into a nonempty compact metric space `K` (`[MeasurableSpace K] [BorelSpace K]`), there exist a
strictly monotone subsequence `sub : ℕ → ℕ`, a single coupled probability space `(Ω_∞, ℙ_∞)`, and
measurable maps `stage : ∀ m : ℕ, Ω_∞ → Ω (sub m)` and `limRec : Ω_∞ → K` such that:
1. Every stage preserves its exact full law: `MeasurePreserving (stage m) ℙ_∞ (ℙ (sub m))`;
2. The stage records converge almost surely:
   `∀ᵐ ω ∂ℙ_∞, Tendsto (fun m => recMap (sub m) (stage m ω)) atTop (𝓝 (limRec ω))`;
3. For every bounded continuous `φ : K → ℝ`,
   `Tendsto (fun m => ∫ x, φ (recMap (sub m) x) ∂(ℙ (sub m))) atTop (𝓝 (∫ ω, φ (limRec ω) ∂ℙ_∞))`.
-/

namespace SmallParameterStandardMap.TwoPeak

open MeasureTheory Set Filter Metric Preorder
open scoped ENNReal BigOperators Topology

universe u v

/-! ### 1. Nested Borel partitions of a nonempty compact metric space -/

/-- A finite Borel partition of `K` into `N > 0` pairwise disjoint cells of diameter `< r`. -/
structure PartitionLevel (K : Type*) [MetricSpace K] [MeasurableSpace K] (r : ℝ) where
  N : ℕ
  hN : 0 < N
  cell : Fin N → Set K
  meas : ∀ a, MeasurableSet (cell a)
  disj : Pairwise (fun a b => Disjoint (cell a) (cell b))
  cover : (⋃ a, cell a) = Set.univ
  diam : ∀ a, ∀ x ∈ cell a, ∀ y ∈ cell a, dist x y < r

/-- Every nonempty compact metric Borel space admits a `PartitionLevel K r` for any `r > 0`. -/
noncomputable def rawPartitionLevel (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (r : ℝ) (hr : 0 < r) : PartitionLevel K r := by
  classical
  have hr2 : 0 < r / 2 := half_pos hr
  have hcov_all : (Set.univ : Set K) ⊆ ⋃ x : K, Metric.ball x (r / 2) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr2⟩
  have hfin := isCompact_univ.elim_finite_subcover (fun x : K => Metric.ball x (r / 2))
    (fun _ => Metric.isOpen_ball) hcov_all
  let t : Finset K := Classical.choose hfin
  have ht : (Set.univ : Set K) ⊆ ⋃ x ∈ t, Metric.ball x (r / 2) := Classical.choose_spec hfin
  let s : Finset K := insert (Classical.arbitrary K) t
  have hN : 0 < s.card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  let e : Fin s.card ≃ { x // x ∈ s } := s.equivFin.symm
  let B : Fin s.card → Set K := fun a => Metric.ball (e a).val (r / 2)
  let C : Fin s.card → Set K := fun a => B a \ ⋃ b : { b : Fin s.card // b < a }, B b.val
  have hmeas : ∀ a, MeasurableSet (C a) := fun a =>
    Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion (fun _ => Metric.isOpen_ball.measurableSet))
  have hdisj : Pairwise (fun a₁ a₂ => Disjoint (C a₁) (C a₂)) := by
    intro a₁ a₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx₂.2 (Set.mem_iUnion.mpr ⟨⟨a₁, hlt⟩, hx₁.1⟩)
    · exact hx₁.2 (Set.mem_iUnion.mpr ⟨⟨a₂, hgt⟩, hx₂.1⟩)
  have hcover : (⋃ a, C a) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr (fun x => ?_)
    have hx_t : x ∈ ⋃ y ∈ t, Metric.ball y (r / 2) := ht (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hx_t
    obtain ⟨y, hy_t, hxy⟩ := hx_t
    have hy_s : y ∈ s := Finset.mem_insert_of_mem hy_t
    let a₀ : Fin s.card := e.symm ⟨y, hy_s⟩
    have hxa₀ : x ∈ B a₀ := by
      dsimp only [B, a₀]
      rw [Equiv.apply_symm_apply]
      exact hxy
    have hex : ∃ k : ℕ, ∃ hk : k < s.card, x ∈ B ⟨k, hk⟩ := ⟨a₀.val, a₀.isLt, hxa₀⟩
    let k_min : ℕ := Nat.find hex
    have hk_spec := Nat.find_spec hex
    obtain ⟨hk_lt, hxk⟩ := hk_spec
    refine Set.mem_iUnion.mpr ⟨⟨k_min, hk_lt⟩, hxk, ?_⟩
    rw [Set.mem_iUnion]
    rintro ⟨⟨b, hb_lt⟩, hxb⟩
    exact Nat.find_min hex hb_lt ⟨b.isLt, hxb⟩
  have hdiam : ∀ a, ∀ x ∈ C a, ∀ y ∈ C a, dist x y < r := by
    intro a x hx y hy
    have hxB : dist x (e a).val < r / 2 := Metric.mem_ball.mp hx.1
    have hyB : dist y (e a).val < r / 2 := Metric.mem_ball.mp hy.1
    calc dist x y ≤ dist x (e a).val + dist y (e a).val := dist_triangle_right x y (e a).val
      _ < r / 2 + r / 2 := add_lt_add hxB hyB
      _ = r := add_halves r
  exact ⟨s.card, hN, C, hmeas, hdisj, hcover, hdiam⟩

/-- Product refinement of two `PartitionLevel`s, keeping `P` as parent partition and `R`'s diameter. -/
def PartitionLevel.refine {K : Type*} [MetricSpace K] [MeasurableSpace K] {r₁ r₂ : ℝ}
    (P : PartitionLevel K r₁) (R : PartitionLevel K r₂) : PartitionLevel K r₂ where
  N := P.N * R.N
  hN := Nat.mul_pos P.hN R.hN
  cell c := P.cell (finProdFinEquiv.symm c).1 ∩ R.cell (finProdFinEquiv.symm c).2
  meas c := (P.meas _).inter (R.meas _)
  disj := by
    intro c₁ c₂ hne
    have hne_pair : finProdFinEquiv.symm c₁ ≠ finProdFinEquiv.symm c₂ :=
      fun h => hne (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm c₁).1 = (finProdFinEquiv.symm c₂).1
    · have h2 : (finProdFinEquiv.symm c₁).2 ≠ (finProdFinEquiv.symm c₂).2 :=
        fun h2 => hne_pair (Prod.ext h1 h2)
      exact (R.disj h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (P.disj h1).mono Set.inter_subset_left Set.inter_subset_left
  cover := by
    refine Set.eq_univ_iff_forall.mpr (fun x => ?_)
    have hxP : x ∈ ⋃ a, P.cell a := by rw [P.cover]; trivial
    have hxR : x ∈ ⋃ b, R.cell b := by rw [R.cover]; trivial
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hxP
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hxR
    refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (a, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨ha, hb⟩
  diam c x hx y hy := R.diam _ x hx.2 y hy.2

/-- Parent map from `P.refine R` back to `P`. -/
def PartitionLevel.refineParent {K : Type*} [MetricSpace K] [MeasurableSpace K] {r₁ r₂ : ℝ}
    (P : PartitionLevel K r₁) (R : PartitionLevel K r₂) (c : Fin (P.N * R.N)) : Fin P.N :=
  (finProdFinEquiv.symm c).1

lemma PartitionLevel.refine_subset_parent {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {r₁ r₂ : ℝ} (P : PartitionLevel K r₁) (R : PartitionLevel K r₂)
    (c : Fin (P.refine R).N) :
    (P.refine R).cell c ⊆ P.cell (P.refineParent R c) :=
  Set.inter_subset_left

lemma PartitionLevel.refine_iUnion_children {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {r₁ r₂ : ℝ} (P : PartitionLevel K r₁) (R : PartitionLevel K r₂) (a : Fin P.N) :
    (⋃ c ∈ { c : Fin (P.refine R).N | P.refineParent R c = a }, (P.refine R).cell c) =
      P.cell a := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨c, rfl, hx⟩
    exact hx.1
  · intro hxa
    have hxR : x ∈ ⋃ b, R.cell b := by rw [R.cover]; trivial
    obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hxR
    let c₀ : Fin (P.refine R).N := finProdFinEquiv (a, b)
    refine ⟨c₀, ?_, ?_⟩
    · show (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1 = a
      rw [Equiv.symm_apply_apply]
    · show x ∈ P.cell (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1 ∩
          R.cell (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2
      rw [Equiv.symm_apply_apply]
      exact ⟨hxa, hxb⟩

/-- Nested hierarchy of Borel partitions of `K` at radii `2^{-j}` (`j : ℕ`). -/
noncomputable def nestedLevel (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] : ∀ j : ℕ, PartitionLevel K ((2 : ℝ) ^ (-(j : ℤ)))
  | 0 => rawPartitionLevel K ((2 : ℝ) ^ (-(0 : ℤ))) (by positivity)
  | j + 1 =>
    (nestedLevel K j).refine
      (rawPartitionLevel K ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) (by positivity))

/-- Parent index from depth `j + 1` to depth `j` in `nestedLevel K`. -/
noncomputable def nestedParent (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (j : ℕ) :
    Fin (nestedLevel K (j + 1)).N → Fin (nestedLevel K j).N :=
  (nestedLevel K j).refineParent
    (rawPartitionLevel K ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) (by positivity))

lemma nestedLevel_subset_parent (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (j : ℕ) (c : Fin (nestedLevel K (j + 1)).N) :
    (nestedLevel K (j + 1)).cell c ⊆ (nestedLevel K j).cell (nestedParent K j c) :=
  (nestedLevel K j).refine_subset_parent _ c

lemma nestedLevel_iUnion_children (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (j : ℕ) (a : Fin (nestedLevel K j).N) :
    (⋃ c ∈ { c : Fin (nestedLevel K (j + 1)).N | nestedParent K j c = a },
      (nestedLevel K (j + 1)).cell c) = (nestedLevel K j).cell a :=
  (nestedLevel K j).refine_iUnion_children _ a

lemma nestedLevel_subset_le (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K]
    (branch : ∀ j : ℕ, Fin (nestedLevel K j).N)
    (hparent : ∀ j : ℕ, nestedParent K j (branch (j + 1)) = branch j)
    {i j : ℕ} (hij : i ≤ j) :
    (nestedLevel K j).cell (branch j) ⊆ (nestedLevel K i).cell (branch i) := by
  induction hij with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    refine Subset.trans ?_ ih
    have hsub := nestedLevel_subset_parent K m (branch (m + 1))
    rwa [hparent m] at hsub

/-! ### 2. Diagonal subsequence extraction for partition-tree probability weights -/

private structure SubseqStage {M : ℕ → ℕ} (p : ℕ → ∀ j : ℕ, Fin (M j) → ℝ) (j : ℕ) where
  seq : ℕ → ℕ
  mono : StrictMono seq

private noncomputable def nextSubseqStage {M : ℕ → ℕ}
    (p : ℕ → ∀ j : ℕ, Fin (M j) → ℝ)
    (hp0 : ∀ n j a, 0 ≤ p n j a) (hp1 : ∀ n j a, p n j a ≤ 1)
    (j : ℕ) (st : SubseqStage p j) :
    { st' : SubseqStage p (j + 1) //
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ st'.seq = st.seq ∘ φ) ∧
      ∃ q : Fin (M j) → ℝ, Tendsto (fun k => p (st'.seq k) j) atTop (𝓝 q) } := by
  classical
  let K_fin : Set (Fin (M j) → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hcomp : IsCompact K_fin := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem : ∀ k : ℕ, (fun a => p (st.seq k) j a) ∈ K_fin :=
    fun k a _ => ⟨hp0 (st.seq k) j a, hp1 (st.seq k) j a⟩
  have hex := hcomp.tendsto_subseq hmem
  let q : Fin (M j) → ℝ := Classical.choose hex
  have hq_spec := Classical.choose_spec hex
  let φ : ℕ → ℕ := Classical.choose hq_spec.2
  have hφ_spec := Classical.choose_spec hq_spec.2
  exact ⟨⟨st.seq ∘ φ, st.mono.comp hφ_spec.1⟩, ⟨⟨φ, hφ_spec.1, rfl⟩, ⟨q, hφ_spec.2⟩⟩⟩

/-- Diagonal extraction on a countable sequence of finite simplex distributions `p n j : Fin (M j) → ℝ`:
yields `sub : ℕ → ℕ` (`StrictMono sub`) and `q : ∀ j, Fin (M j) → ℝ` such that at depth `m`,
`∑ a, |p (sub m) m a - q m a| ≤ 2^{-m}` and `p (sub m) j a → q j a` for every `(j, a)`. -/
theorem exists_diagonal_tree_subseq {M : ℕ → ℕ}
    (p : ℕ → ∀ j : ℕ, Fin (M j) → ℝ)
    (hp0 : ∀ n j a, 0 ≤ p n j a)
    (hp_sum : ∀ n j, ∑ a : Fin (M j), p n j a = 1) :
    ∃ (sub : ℕ → ℕ) (q : ∀ j : ℕ, Fin (M j) → ℝ),
      StrictMono sub ∧
      (∀ j a, 0 ≤ q j a) ∧
      (∀ j, ∑ a : Fin (M j), q j a = 1) ∧
      (∀ j a, Tendsto (fun m => p (sub m) j a) atTop (𝓝 (q j a))) ∧
      (∀ m : ℕ, ∑ a : Fin (M m), |p (sub m) m a - q m a| ≤ (2 : ℝ) ^ (-(m : ℤ))) := by
  have hp1 : ∀ n j a, p n j a ≤ 1 := by
    intro n j a
    rw [← hp_sum n j]
    exact Finset.single_le_sum (fun b _ => hp0 n j b) (Finset.mem_univ a)
  let stage : ∀ j : ℕ, SubseqStage p j := fun j =>
    Nat.recOn j ⟨id, strictMono_id⟩ (fun k prev => (nextSubseqStage p hp0 hp1 k prev).val)
  have hstage_step : ∀ j : ℕ,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ (stage (j + 1)).seq = (stage j).seq ∘ φ) ∧
      ∃ q : Fin (M j) → ℝ, Tendsto (fun k => p ((stage (j + 1)).seq k) j) atTop (𝓝 q) :=
    fun j => (nextSubseqStage p hp0 hp1 j (stage j)).property
  -- Show `(stage i).seq` is a subsequence of `(stage j).seq` for `j ≤ i`
  have hsub_rel : ∀ {j i : ℕ}, j ≤ i →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (stage i).seq = (stage j).seq ∘ ψ := by
    intro j i hji
    induction hji with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih
      obtain ⟨⟨φ, hφ, heq₂⟩, _⟩ := hstage_step m
      refine ⟨ψ₁ ∘ φ, hψ₁.comp hφ, ?_⟩
      rw [heq₂, heq₁]
      rfl
  -- Diagonal sequence `d k := (stage k).seq k`
  let d : ℕ → ℕ := fun k => (stage k).seq k
  have hd_mono : StrictMono d := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    obtain ⟨⟨φ, hφ, heq⟩, _⟩ := hstage_step k
    dsimp only [d]
    rw [heq, Function.comp_apply]
    have hk_le : k < φ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hφ.id_le (k + 1))
    exact (stage k).mono hk_le
  let q : ∀ j : ℕ, Fin (M j) → ℝ := fun j => Classical.choose (hstage_step j).2
  have hq_lim_stage : ∀ j : ℕ,
      Tendsto (fun k => p ((stage (j + 1)).seq k) j) atTop (𝓝 (q j)) :=
    fun j => Classical.choose_spec (hstage_step j).2
  have hd_tail : ∀ j : ℕ, ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∀ r : ℕ, d (j + 1 + r) = (stage (j + 1)).seq (θ r) := by
    intro j
    choose ψ hψ_mono hψ_eq using fun r : ℕ =>
      hsub_rel (Nat.le_add_right (j + 1) r)
    -- Wait: `ψ r (j + 1 + r)` need not be strictly monotone directly, instead `d (j + 1 + r)`
    -- equals `(stage (j + 1)).seq (ψ r (j + 1 + r))`, and since `(stage (j + 1)).mono` is
    -- `StrictMono` and `d` is `StrictMono`, `θ r := ψ r (j + 1 + r)` IS `StrictMono`!
    let θ : ℕ → ℕ := fun r => ψ r (j + 1 + r)
    have hθ_eq : ∀ r : ℕ, d (j + 1 + r) = (stage (j + 1)).seq (θ r) := by
      intro r
      dsimp only [d, θ]
      rw [hψ_eq r]
      rfl
    have hθ_mono : StrictMono θ := by
      intro r₁ r₂ hr
      have hd_lt : d (j + 1 + r₁) < d (j + 1 + r₂) := hd_mono (by omega)
      rw [hθ_eq r₁, hθ_eq r₂] at hd_lt
      exact (stage (j + 1)).mono.lt_iff_lt.mp hd_lt
    exact ⟨θ, hθ_mono, hθ_eq⟩
  have hq_lim_d : ∀ (j : ℕ) (a : Fin (M j)),
      Tendsto (fun k => p (d k) j a) atTop (𝓝 (q j a)) := by
    intro j a
    obtain ⟨θ, hθ_mono, hθ_eq⟩ := hd_tail j
    have hcomp_lim : Tendsto (fun r => p ((stage (j + 1)).seq (θ r)) j a) atTop (𝓝 (q j a)) :=
      ((tendsto_pi_nhds.mp (hq_lim_stage j) a).comp hθ_mono.tendsto_atTop)
    have hshift : Tendsto (fun r => p (d (r + (j + 1))) j a) atTop (𝓝 (q j a)) := by
      refine hcomp_lim.congr (fun r => ?_)
      rw [Nat.add_comm r (j + 1), hθ_eq r]
    exact (tendsto_add_atTop_iff_nat (j + 1)).mp hshift
  -- Now pass from `d` to `sub` achieving `L^1` error `≤ 2^{-m}` at depth `m`
  have hl1_lim : ∀ m : ℕ,
      Tendsto (fun k => ∑ a : Fin (M m), |p (d k) m a - q m a|) atTop (𝓝 0) := by
    intro m
    have hterm : ∀ a : Fin (M m), Tendsto (fun k => |p (d k) m a - q m a|) atTop (𝓝 0) := by
      intro a
      simpa only [sub_self, abs_zero] using
        ((hq_lim_d m a).sub (tendsto_const_nhds (x := q m a))).abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ => hterm a)
  have hex_fast : ∀ (m N : ℕ), ∃ k : ℕ, N ≤ k ∧
      ∑ a : Fin (M m), |p (d k) m a - q m a| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    intro m N
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    have hev := (hl1_lim m).eventually (ge_mem_nhds hpos)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
    exact ⟨max N K₀, le_max_left _ _, hK₀ _ (le_max_right _ _)⟩
  let idx : ℕ → ℕ := fun m => Nat.recOn m
    (Classical.choose (hex_fast 0 0))
    (fun m' prev => Classical.choose (hex_fast (m' + 1) (prev + 1)))
  have hidx_mono : StrictMono idx :=
    strictMono_nat_of_lt_succ (fun m => (Classical.choose_spec (hex_fast (m + 1) (idx m + 1))).1)
  have hidx_err : ∀ m : ℕ,
      ∑ a : Fin (M m), |p (d (idx m)) m a - q m a| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hex_fast 0 0)).2
    | succ m' => exact (Classical.choose_spec (hex_fast (m' + 1) (idx m' + 1))).2
  let sub : ℕ → ℕ := d ∘ idx
  have hsub_mono : StrictMono sub := hd_mono.comp hidx_mono
  have hq_lim_sub : ∀ j a, Tendsto (fun m => p (sub m) j a) atTop (𝓝 (q j a)) :=
    fun j a => (hq_lim_d j a).comp hidx_mono.tendsto_atTop
  have hq_nn : ∀ j a, 0 ≤ q j a := fun j a =>
    ge_of_tendsto' (hq_lim_sub j a) (fun m => hp0 (sub m) j a)
  have hq_sum : ∀ j, ∑ a : Fin (M j), q j a = 1 := by
    intro j
    have hsum_lim : Tendsto (fun m => ∑ a : Fin (M j), p (sub m) j a) atTop
        (𝓝 (∑ a : Fin (M j), q j a)) :=
      tendsto_finsetSum Finset.univ (fun a _ => hq_lim_sub j a)
    have hconst : Tendsto (fun m : ℕ => ∑ a : Fin (M j), p (sub m) j a) atTop (𝓝 1) := by
      simp_rw [hp_sum _ j]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum_lim hconst
  exact ⟨sub, q, hsub_mono, hq_nn, hq_sum, hq_lim_sub, hidx_err⟩

/-! ### 3. Finite discrete quantile sampler on `unif01 = volume.restrict (Icc 0 1)` -/

/-- Uniform probability measure on `[0, 1]`. -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_unif01 : IsProbabilityMeasure unif01 := by
  refine ⟨?_⟩
  unfold unif01
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Cumulative prefix weight `∑_{a.val < k} w a` of `w : Fin N → ℝ`. -/
def finCum {N : ℕ} (w : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin N => a.val < k), w a

lemma finCum_zero {N : ℕ} (w : Fin N → ℝ) : finCum w 0 = 0 := by
  unfold finCum
  have : Finset.univ.filter (fun a : Fin N => a.val < 0) = ∅ := by
    ext a; simp
  rw [this, Finset.sum_empty]

lemma finCum_all {N : ℕ} (w : Fin N → ℝ) : finCum w N = ∑ a : Fin N, w a := by
  unfold finCum
  have : Finset.univ.filter (fun a : Fin N => a.val < N) = Finset.univ := by
    ext a; simp
  rw [this]

lemma finCum_succ_lt {N : ℕ} (w : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    finCum w (k + 1) = finCum w k + w ⟨k, hk⟩ := by
  unfold finCum
  have hinsert : Finset.univ.filter (fun a : Fin N => a.val < k + 1) =
      insert (⟨k, hk⟩ : Fin N) (Finset.univ.filter (fun a : Fin N => a.val < k)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin N) ∉ Finset.univ.filter (fun a : Fin N => a.val < k) := by
    simp
  rw [hinsert, Finset.sum_insert hnotmem, add_comm]

lemma finCum_mono {N : ℕ} {w : Fin N → ℝ} (hw : ∀ a, 0 ≤ w a) : Monotone (finCum w) := by
  intro k₁ k₂ hk
  unfold finCum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hw a)
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  omega

/-- Measurable discrete quantile selector mapping `u ∈ [0, 1]` to `Fin N` with law `w`. -/
noncomputable def finQuantileAux {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) : ℕ → ℝ → Fin N
  | 0, _ => ⟨0, hN⟩
  | k + 1, u =>
    if hk : k < N then
      if u ∈ Set.Ico (finCum w k) (finCum w (k + 1)) then ⟨k, hk⟩
      else finQuantileAux hN w k u
    else finQuantileAux hN w k u

lemma finQuantileAux_zero {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (u : ℝ) :
    finQuantileAux hN w 0 u = ⟨0, hN⟩ := rfl

lemma finQuantileAux_succ {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (k : ℕ) (u : ℝ) :
    finQuantileAux hN w (k + 1) u =
      if hk : k < N then
        if u ∈ Set.Ico (finCum w k) (finCum w (k + 1)) then ⟨k, hk⟩
        else finQuantileAux hN w k u
      else finQuantileAux hN w k u := rfl

/-- Discrete quantile sampler on `[0, 1]` realizing any probability vector `w : Fin N → ℝ`. -/
noncomputable def finQuantile {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (u : ℝ) : Fin N :=
  finQuantileAux hN w N u

lemma measurableSet_finQuantile_eq {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (a : Fin N) :
    MeasurableSet { u : ℝ | finQuantile hN w u = a } := by
  unfold finQuantile
  suffices ∀ (k : ℕ) (b : Fin N), MeasurableSet { u : ℝ | finQuantileAux hN w k u = b } from
    this N a
  intro k
  induction k with
  | zero =>
    intro b
    simp only [finQuantileAux_zero]
    by_cases h0 : (⟨0, hN⟩ : Fin N) = b
    · have : { _u : ℝ | (⟨0, hN⟩ : Fin N) = b } = Set.univ := by ext u; simp [h0]
      rw [this]; exact MeasurableSet.univ
    · have : { _u : ℝ | (⟨0, hN⟩ : Fin N) = b } = ∅ := by ext u; simp [h0]
      rw [this]; exact MeasurableSet.empty
  | succ k ih =>
    intro b
    by_cases hk : k < N
    · have hdecomp : { u : ℝ | finQuantileAux hN w (k + 1) u = b } =
          (Set.Ico (finCum w k) (finCum w (k + 1)) ∩ { _u : ℝ | (⟨k, hk⟩ : Fin N) = b }) ∪
          ((Set.Ico (finCum w k) (finCum w (k + 1)))ᶜ ∩ { u : ℝ | finQuantileAux hN w k u = b }) := by
        ext u
        change (finQuantileAux hN w (k + 1) u = b) ↔ _
        rw [finQuantileAux_succ]
        simp only [hk, ↓reduceDIte]
        by_cases hu : u ∈ Set.Ico (finCum w k) (finCum w (k + 1))
        · simp [hu]
        · simp [hu]
      rw [hdecomp]
      have hconst : MeasurableSet { _u : ℝ | (⟨k, hk⟩ : Fin N) = b } := by
        by_cases hb : (⟨k, hk⟩ : Fin N) = b
        · have : { _u : ℝ | (⟨k, hk⟩ : Fin N) = b } = Set.univ := by ext; simp [hb]
          rw [this]; exact MeasurableSet.univ
        · have : { _u : ℝ | (⟨k, hk⟩ : Fin N) = b } = ∅ := by ext; simp [hb]
          rw [this]; exact MeasurableSet.empty
      exact (measurableSet_Ico.inter hconst).union (measurableSet_Ico.compl.inter (ih b))
    · have hdecomp : { u : ℝ | finQuantileAux hN w (k + 1) u = b } =
          { u : ℝ | finQuantileAux hN w k u = b } := by
        ext u
        change (finQuantileAux hN w (k + 1) u = b) ↔ _
        rw [finQuantileAux_succ]
        simp [hk]
      rw [hdecomp]
      exact ih b

lemma finQuantile_eq_of_mem_Ico {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ} (hw : ∀ a, 0 ≤ w a)
    (a : Fin N) {u : ℝ} (hu : u ∈ Set.Ico (finCum w a.val) (finCum w (a.val + 1))) :
    finQuantile hN w u = a := by
  unfold finQuantile
  have hmono := finCum_mono hw
  suffices ∀ k : ℕ, a.val < k → k ≤ N → finQuantileAux hN w k u = a from this N a.isLt le_rfl
  intro k hak hkN
  induction k with
  | zero => omega
  | succ k ih =>
    unfold finQuantileAux
    have hk_lt : k < N := Nat.lt_of_succ_le hkN
    simp only [hk_lt, ↓reduceDIte]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hak) with hEq | hlt
    · subst hEq
      have ha_eq : (⟨a.val, hk_lt⟩ : Fin N) = a := Fin.ext rfl
      simp only [hu, ↓reduceIte, ha_eq]
    · have hnot : u ∉ Set.Ico (finCum w k) (finCum w (k + 1)) := by
        intro huk
        have hle : finCum w (a.val + 1) ≤ finCum w k := hmono (Nat.succ_le_of_lt hlt)
        linarith [hu.2, huk.1]
      simp only [hnot, ↓reduceIte]
      exact ih hlt (Nat.le_of_succ_le hkN)

lemma finQuantile_of_not_mem_Ico {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ} (hw : ∀ a, 0 ≤ w a)
    {u : ℝ} (hu : u ∉ Set.Ico (finCum w 0) (finCum w N)) :
    finQuantile hN w u = ⟨0, hN⟩ := by
  unfold finQuantile
  have hmono := finCum_mono hw
  suffices ∀ k : ℕ, k ≤ N → finQuantileAux hN w k u = ⟨0, hN⟩ from this N le_rfl
  intro k hkN
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold finQuantileAux
    have hk_lt : k < N := Nat.lt_of_succ_le hkN
    simp only [hk_lt, ↓reduceDIte]
    have hnot : u ∉ Set.Ico (finCum w k) (finCum w (k + 1)) := by
      intro huk
      apply hu
      exact ⟨le_trans (hmono (Nat.zero_le k)) huk.1, lt_of_lt_of_le huk.2 (hmono hkN)⟩
    simp only [hnot, ↓reduceIte]
    exact ih (Nat.le_of_succ_le hkN)

/-- Exact distribution of `finQuantile hN w` under `unif01`:
`unif01 { u | finQuantile hN w u = a } = ENNReal.ofReal (w a)` for every `a : Fin N`. -/
theorem unif01_finQuantile_eq {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ}
    (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : Fin N, w a = 1) (a : Fin N) :
    unif01 { u | finQuantile hN w u = a } = ENNReal.ofReal (w a) := by
  have hc0 : finCum w 0 = 0 := finCum_zero w
  have hcN : finCum w N = 1 := (finCum_all w).trans hw_sum
  have hmono := finCum_mono hw_nn
  let I_a : Set ℝ := Set.Ico (finCum w a.val) (finCum w (a.val + 1))
  have hIa_sub : I_a ⊆ Set.Ico (0 : ℝ) 1 := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [← hc0]; exact le_trans (hmono (Nat.zero_le a.val)) hu.1
    · rw [← hcN]; exact lt_of_lt_of_le hu.2 (hmono (Nat.succ_le_of_lt a.isLt))
  have hvol_Ia : volume I_a = ENNReal.ofReal (w a) := by
    dsimp only [I_a]
    rw [Real.volume_Ico, finCum_succ_lt w a.isLt, add_sub_cancel_left]
  -- Compare `{ u | finQuantile hN w u = a } ∩ Icc 0 1` with `I_a`: they differ at most at `{1}`
  unfold unif01
  rw [Measure.restrict_apply' measurableSet_Icc]
  have hsymm_sub :
      (({ u | finQuantile hN w u = a } ∩ Set.Icc (0 : ℝ) 1) \ I_a) ∪
      (I_a \ ({ u | finQuantile hN w u = a } ∩ Set.Icc (0 : ℝ) 1)) ⊆ ({1} : Set ℝ) := by
    intro u hu
    rcases hu with ⟨⟨hqa, hu01⟩, hnotIa⟩ | ⟨huIa, hnot⟩
    · -- `u ∈ Icc 0 1` and `finQuantile u = a` and `u ∉ I_a` ⇒ `u = 1`
      by_contra hu1
      have hu_Ico01 : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu01.1, lt_of_le_of_ne hu01.2 hu1⟩
      -- Partition `[0, 1)` into `⋃ b : Fin N, Ico (finCum w b) (finCum w (b + 1))`
      have hex_b : ∃ b : Fin N, u ∈ Set.Ico (finCum w b.val) (finCum w (b.val + 1)) := by
        have hex_k : ∃ k : ℕ, k ≤ N ∧ u < finCum w k := ⟨N, le_rfl, by rw [hcN]; exact hu_Ico01.2⟩
        let k₀ := Nat.find hex_k
        have hk₀ : k₀ ≤ N ∧ u < finCum w k₀ := Nat.find_spec hex_k
        have hk₀_pos : 0 < k₀ := by
          by_contra hk0
          have hk0_eq : k₀ = 0 := by omega
          rw [hk0_eq, hc0] at hk₀
          linarith [hu_Ico01.1, hk₀.2]
        let b : Fin N := ⟨k₀ - 1, by omega⟩
        refine ⟨b, ?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          exact Nat.find_min hex_k (by omega : k₀ - 1 < k₀) ⟨by omega, hlt⟩
        · have hb1 : b.val + 1 = k₀ := by dsimp only [b]; omega
          rw [hb1]
          exact hk₀.2
      obtain ⟨b, hub⟩ := hex_b
      have hqb : finQuantile hN w u = b := finQuantile_eq_of_mem_Ico hN hw_nn b hub
      rw [hqa] at hqb
      subst hqb
      exact hnotIa hub
    · exfalso
      apply hnot
      exact ⟨finQuantile_eq_of_mem_Ico hN hw_nn a huIa,
        Set.Ico_subset_Icc_self (hIa_sub huIa)⟩
  have hae_eq : ({ u | finQuantile hN w u = a } ∩ Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] I_a := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · exact measure_mono_null (Set.subset_union_left.trans hsymm_sub) Real.volume_singleton
    · exact measure_mono_null (Set.subset_union_right.trans hsymm_sub) Real.volume_singleton
  rw [measure_congr hae_eq, hvol_Ia]

lemma finQuantile_weight_pos_of_mem_Ico01 {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ}
    (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : Fin N, w a = 1)
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    0 < w (finQuantile hN w u) := by
  have hc0 : finCum w 0 = 0 := finCum_zero w
  have hcN : finCum w N = 1 := (finCum_all w).trans hw_sum
  have hex_k : ∃ k : ℕ, k ≤ N ∧ u < finCum w k := ⟨N, le_rfl, by rw [hcN]; exact hu.2⟩
  let k₀ := Nat.find hex_k
  have hk₀ : k₀ ≤ N ∧ u < finCum w k₀ := Nat.find_spec hex_k
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have hk0_eq : k₀ = 0 := by omega
    rw [hk0_eq, hc0] at hk₀
    linarith [hu.1, hk₀.2]
  let b : Fin N := ⟨k₀ - 1, by omega⟩
  have hub : u ∈ Set.Ico (finCum w b.val) (finCum w (b.val + 1)) := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact Nat.find_min hex_k (by omega : k₀ - 1 < k₀) ⟨by omega, hlt⟩
    · have hb1 : b.val + 1 = k₀ := by dsimp only [b]; omega
      rw [hb1]
      exact hk₀.2
  rw [finQuantile_eq_of_mem_Ico hN hw_nn b hub]
  have hlt : finCum w b.val < finCum w (b.val + 1) := lt_of_le_of_lt hub.1 hub.2
  rw [finCum_succ_lt w b.isLt] at hlt
  linarith

/-! ### 4. Prefix independence on `Measure.infinitePi` and conditional finite-cell sampling -/

/-- Under `μ_inf = Measure.infinitePi (fun _ : ℕ => unif01)`, any discrete event depending only on
`u 0, ..., u j` (`f ∘ (Finset.Iic j).restrict`) is independent of `u (j + 1)`. -/
lemma infinitePi_unif01_prefix_indep {α : Type*}
    (j : ℕ) (f : (Finset.Iic j → ℝ) → α)
    (hf_meas : ∀ a, MeasurableSet { x : Finset.Iic j → ℝ | f x = a })
    (a : α) {B : Set ℝ} (hB : MeasurableSet B) :
    let μ_inf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => unif01)
    μ_inf { u | f ((Finset.Iic j).restrict u) = a ∧ u (j + 1) ∈ B } =
      μ_inf { u | f ((Finset.Iic j).restrict u) = a } * unif01 B := by
  intro μ_inf
  let A : Set (Finset.Iic j → ℝ) := { x | f x = a }
  have hA : MeasurableSet A := hf_meas a
  let μ_le : Measure (Finset.Iic j → ℝ) := Measure.pi (fun _ : Finset.Iic j => unif01)
  let μ_gt : Measure (Finset.Ioc j (j + 1) → ℝ) :=
    Measure.pi (fun _ : Finset.Ioc j (j + 1) => unif01)
  let μ_next : Measure (Finset.Iic (j + 1) → ℝ) :=
    Measure.pi (fun _ : Finset.Iic (j + 1) => unif01)
  have hproj_j : μ_inf.map (Finset.Iic j).restrict = μ_le :=
    Measure.infinitePi_map_restrict (fun _ : ℕ => unif01)
  have hproj_j1 : μ_inf.map (Finset.Iic (j + 1)).restrict = μ_next :=
    Measure.infinitePi_map_restrict (fun _ : ℕ => unif01)
  have hprod_map : (μ_le.prod μ_gt).map (IicProdIoc (X := fun _ : ℕ => ℝ) j (j + 1)) = μ_next :=
    Measure.pi_prod_map_IicProdIoc (fun _ : ℕ => unif01)
  have hsing : unif01.map (MeasurableEquiv.piSingleton (X := fun _ : ℕ => ℝ) j) = μ_gt :=
    Measure.map_piSingleton (fun _ : ℕ => unif01) j
  let B' : Set (Finset.Ioc j (j + 1) → ℝ) :=
    { y | y ⟨j + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self j, le_rfl⟩⟩ ∈ B }
  have hB' : MeasurableSet B' :=
    hB.preimage (measurable_pi_apply (X := fun _ : Finset.Ioc j (j + 1) => ℝ) _)
  have hB'_meas : μ_gt B' = unif01 B := by
    rw [← hsing, Measure.map_apply (MeasurableEquiv.measurable _) hB']
    rfl
  let res_le : (Finset.Iic (j + 1) → ℝ) → (Finset.Iic j → ℝ) :=
    fun z i => z ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
  have hres_le_meas : Measurable res_le :=
    Measurable.of_eval (fun i =>
      measurable_pi_apply (X := fun _ : Finset.Iic (j + 1) => ℝ) _)
  let S : Set (Finset.Iic (j + 1) → ℝ) :=
    (res_le ⁻¹' A) ∩ ((fun z : Finset.Iic (j + 1) → ℝ =>
      z ⟨j + 1, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' B)
  have hS : MeasurableSet S :=
    (hA.preimage hres_le_meas).inter
      (hB.preimage (measurable_pi_apply (X := fun _ : Finset.Iic (j + 1) => ℝ) _))
  have hset_eq :
      { u : ℕ → ℝ | f ((Finset.Iic j).restrict u) = a ∧ u (j + 1) ∈ B } =
        (Finset.Iic (j + 1)).restrict ⁻¹' S := rfl
  rw [hset_eq, ← Measure.map_apply (Finset.measurable_restrict _) hS, hproj_j1,
    ← hprod_map, Measure.map_apply (measurable_IicProdIoc (X := fun _ : ℕ => ℝ)) hS]
  have hpre_prod : IicProdIoc (X := fun _ : ℕ => ℝ) j (j + 1) ⁻¹' S = A ×ˢ B' := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, S, A, B']
    have h1 : res_le (IicProdIoc (X := fun _ : ℕ => ℝ) j (j + 1) (x, y)) = x := by
      ext ⟨k, hk⟩
      have hkj : k ≤ j := Finset.mem_Iic.mp hk
      simp [res_le, IicProdIoc, hkj]
    have h2 : IicProdIoc (X := fun _ : ℕ => ℝ) j (j + 1) (x, y)
        ⟨j + 1, Finset.mem_Iic.mpr le_rfl⟩ =
        y ⟨j + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self j, le_rfl⟩⟩ := by
      have hnot : ¬ (j + 1 ≤ j) := Nat.not_succ_le_self j
      simp [IicProdIoc, hnot]
    rw [h1, h2]
    rfl
  rw [hpre_prod, Measure.prod_prod, hB'_meas]
  congr 1
  change μ_le A = μ_inf ((Finset.Iic j).restrict ⁻¹' A)
  rw [← Measure.map_apply (Finset.measurable_restrict _) hA, hproj_j]

/-- Conditional probability measure of `μ` on `S`, falling back to `μ` when `μ S = 0`. -/
noncomputable def condCellProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set Ω) : Measure Ω :=
  if μ S = 0 then μ else (μ S)⁻¹ • μ.restrict S

lemma isProbabilityMeasure_condCellProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) :
    IsProbabilityMeasure (condCellProb μ S) := by
  unfold condCellProb
  split_ifs with h0
  · infer_instance
  · refine ⟨?_⟩
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 (measure_ne_top μ S)]

lemma condCellProb_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S E : Set Ω} (hS : MeasurableSet S) :
    μ S * condCellProb μ S E = μ (E ∩ S) := by
  unfold condCellProb
  by_cases h0 : μ S = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    symm
    exact measure_mono_null Set.inter_subset_right h0
  · simp only [h0, ↓reduceIte, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (measure_ne_top μ S), one_mul,
      Measure.restrict_apply' hS]

/-! ### 5. Main theorem: Simultaneous subsequence coupling with full-stage law restoration -/

/-- **Simultaneous subsequence coupling & full-stage conditional restoration**
(`R07` L117, `R17` L97–100):
Given any sequence of probability spaces `(Ω n, ℙ n)` and measurable maps `recMap n : Ω n → K`
into a nonempty compact metric Borel space `K`, there exist a strictly monotone subsequence
`sub : ℕ → ℕ`, a single coupled probability space `(Ω_∞, mΩ_∞, ℙ_∞)`, and measurable maps
`stage : ∀ m : ℕ, Ω_∞ → Ω (sub m)` and `limRec : Ω_∞ → K` such that:
1. `MeasurePreserving (stage m) ℙ_∞ (ℙ (sub m))` for every `m : ℕ`;
2. `∀ᵐ ω ∂ℙ_∞, Tendsto (fun m => recMap (sub m) (stage m ω)) atTop (𝓝 (limRec ω))`;
3. `Tendsto (fun m => ∫ x, φ (recMap (sub m) x) ∂(ℙ (sub m))) atTop (𝓝 (∫ ω, φ (limRec ω) ∂ℙ_∞))`
   for every bounded continuous `φ : K → ℝ`. -/
theorem exists_subseq_ae_coupled_restoration
    (K : Type u) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K]
    (Ω : ℕ → Type v) [mΩ : ∀ n, MeasurableSpace (Ω n)]
    (ℙ : ∀ n, Measure (Ω n)) [hℙ : ∀ n, IsProbabilityMeasure (ℙ n)]
    (recMap : ∀ n, Ω n → K) (hrec : ∀ n, Measurable (recMap n)) :
    ∃ (sub : ℕ → ℕ) (Ω_inf : Type v) (mΩ_inf : MeasurableSpace Ω_inf) (ℙ_inf : Measure Ω_inf),
      StrictMono sub ∧
      @IsProbabilityMeasure Ω_inf mΩ_inf ℙ_inf ∧
      ∃ (stage : ∀ m : ℕ, Ω_inf → Ω (sub m)) (limRec : Ω_inf → K),
        (∀ m : ℕ, @Measurable Ω_inf (Ω (sub m)) mΩ_inf (mΩ (sub m)) (stage m)) ∧
        @Measurable Ω_inf K mΩ_inf _ limRec ∧
        (∀ m : ℕ, @MeasurePreserving Ω_inf (Ω (sub m)) mΩ_inf (mΩ (sub m))
          (stage m) ℙ_inf (ℙ (sub m))) ∧
        (∀ᵐ ω ∂ℙ_inf, Tendsto (fun m => recMap (sub m) (stage m ω)) atTop (𝓝 (limRec ω))) ∧
        (∀ φ : K → ℝ, Continuous φ →
          Tendsto (fun m => ∫ x, φ (recMap (sub m) x) ∂(ℙ (sub m))) atTop
            (𝓝 (∫ ω, φ (limRec ω) ∂ℙ_inf))) := by
  classical
  let L : ∀ j : ℕ, PartitionLevel K ((2 : ℝ) ^ (-(j : ℤ))) := nestedLevel K
  let par : ∀ j : ℕ, Fin (L (j + 1)).N → Fin (L j).N := nestedParent K
  -- Cell probabilities `p n j a`
  let cellEvt : ∀ (n j : ℕ), Fin (L j).N → Set (Ω n) :=
    fun n j a => recMap n ⁻¹' (L j).cell a
  have hcellEvt_meas : ∀ n j a, MeasurableSet (cellEvt n j a) :=
    fun n j a => ((L j).meas a).preimage (hrec n)
  let p : ℕ → ∀ j : ℕ, Fin (L j).N → ℝ :=
    fun n j a => ((ℙ n) (cellEvt n j a)).toReal
  have hp0 : ∀ n j a, 0 ≤ p n j a := fun _ _ _ => ENNReal.toReal_nonneg
  have hp_sum : ∀ n j, ∑ a : Fin (L j).N, p n j a = 1 := by
    intro n j
    have hdisj : Pairwise (fun a b : Fin (L j).N => Disjoint (cellEvt n j a) (cellEvt n j b)) :=
      fun a b hne => ((L j).disj hne).preimage (recMap n)
    have hcov : (⋃ a : Fin (L j).N, cellEvt n j a) = Set.univ := by
      dsimp only [cellEvt]
      rw [← Set.preimage_iUnion, (L j).cover, Set.preimage_univ]
    have hsum_enn : ∑ a : Fin (L j).N, (ℙ n) (cellEvt n j a) = 1 := by
      rw [← measure_biUnion_finset (fun a _ b _ hne => hdisj hne) (fun a _ => hcellEvt_meas n j a)]
      have : (⋃ a ∈ (Finset.univ : Finset (Fin (L j).N)), cellEvt n j a) =
          ⋃ a : Fin (L j).N, cellEvt n j a := by simp
      rw [this, hcov, measure_univ]
    have hfin : ∀ a ∈ (Finset.univ : Finset (Fin (L j).N)), (ℙ n) (cellEvt n j a) ≠ ⊤ :=
      fun a _ => measure_ne_top (ℙ n) _
    dsimp only [p]
    rw [← ENNReal.toReal_sum hfin, hsum_enn, ENNReal.toReal_one]
  have hp_parent : ∀ n j (a : Fin (L j).N),
      ∑ b ∈ Finset.univ.filter (fun b : Fin (L (j + 1)).N => par j b = a), p n (j + 1) b =
        p n j a := by
    intro n j a
    let S_a := Finset.univ.filter (fun b : Fin (L (j + 1)).N => par j b = a)
    have hdisj : Set.Pairwise (S_a : Set (Fin (L (j + 1)).N))
        (fun b₁ b₂ => Disjoint (cellEvt n (j + 1) b₁) (cellEvt n (j + 1) b₂)) :=
      fun b₁ _ b₂ _ hne => ((L (j + 1)).disj hne).preimage (recMap n)
    have hunion : (⋃ b ∈ S_a, cellEvt n (j + 1) b) = cellEvt n j a := by
      dsimp only [cellEvt, S_a]
      have h1 : (⋃ b ∈ Finset.univ.filter (fun b : Fin (L (j + 1)).N => par j b = a),
          recMap n ⁻¹' (L (j + 1)).cell b) =
        recMap n ⁻¹' (⋃ b ∈ { b : Fin (L (j + 1)).N | par j b = a }, (L (j + 1)).cell b) := by
        ext x; simp
      rw [h1, nestedLevel_iUnion_children K j a]
    have hsum_enn : ∑ b ∈ S_a, (ℙ n) (cellEvt n (j + 1) b) = (ℙ n) (cellEvt n j a) := by
      rw [← measure_biUnion_finset hdisj (fun b _ => hcellEvt_meas n (j + 1) b), hunion]
    have hfin : ∀ b ∈ S_a, (ℙ n) (cellEvt n (j + 1) b) ≠ ⊤ :=
      fun b _ => measure_ne_top (ℙ n) _
    dsimp only [p]
    rw [← ENNReal.toReal_sum hfin, hsum_enn]
  -- Extract diagonal subsequence `sub` and consistent tree weights `q`
  obtain ⟨sub, q, hsub_mono, hq_nn, hq_sum, hq_lim, h_l1_err⟩ :=
    exists_diagonal_tree_subseq p hp0 hp_sum
  have hq_parent : ∀ j (a : Fin (L j).N),
      ∑ b ∈ Finset.univ.filter (fun b : Fin (L (j + 1)).N => par j b = a), q (j + 1) b =
        q j a := by
    intro j a
    let S_a := Finset.univ.filter (fun b : Fin (L (j + 1)).N => par j b = a)
    have h1 : Tendsto (fun m => ∑ b ∈ S_a, p (sub m) (j + 1) b) atTop
        (𝓝 (∑ b ∈ S_a, q (j + 1) b)) :=
      tendsto_finsetSum S_a (fun b _ => hq_lim (j + 1) b)
    have h2 : Tendsto (fun m => ∑ b ∈ S_a, p (sub m) (j + 1) b) atTop (𝓝 (q j a)) := by
      have hrew : (fun m => ∑ b ∈ S_a, p (sub m) (j + 1) b) = fun m => p (sub m) j a := by
        ext m; exact hp_parent (sub m) j a
      rw [hrew]
      exact hq_lim j a
    exact tendsto_nhds_unique h1 h2
  -- Conditional child weights `childW j a` on `Fin (L (j + 1)).N`
  let defaultVec : ∀ j : ℕ, Fin (L j).N → ℝ :=
    fun j b => if b.val = 0 then 1 else 0
  have hdef_nn : ∀ j b, 0 ≤ defaultVec j b := by
    intro j b; dsimp only [defaultVec]; split_ifs <;> norm_num
  have hdef_sum : ∀ j, ∑ b : Fin (L j).N, defaultVec j b = 1 := by
    intro j
    have h0 : (⟨0, (L j).hN⟩ : Fin (L j).N) ∈ Finset.univ := Finset.mem_univ _
    have hrew : ∀ b : Fin (L j).N, defaultVec j b =
        if b = ⟨0, (L j).hN⟩ then (1 : ℝ) else 0 := by
      intro b; dsimp only [defaultVec]; simp [Fin.ext_iff]
    simp_rw [hrew]
    simp
  let childW : ∀ j : ℕ, Fin (L j).N → Fin (L (j + 1)).N → ℝ :=
    fun j a b =>
      if 0 < q j a then
        if par j b = a then q (j + 1) b / q j a else 0
      else defaultVec (j + 1) b
  have hchildW_nn : ∀ j a b, 0 ≤ childW j a b := by
    intro j a b
    dsimp only [childW]
    split_ifs with hqa hpar
    · exact div_nonneg (hq_nn (j + 1) b) hqa.le
    · exact le_rfl
    · exact hdef_nn (j + 1) b
  have hchildW_sum : ∀ j a, ∑ b : Fin (L (j + 1)).N, childW j a b = 1 := by
    intro j a
    dsimp only [childW]
    by_cases hqa : 0 < q j a
    · simp only [hqa, ↓reduceIte]
      rw [← Finset.sum_filter, ← Finset.sum_div, hq_parent j a, div_self hqa.ne']
    · simp only [hqa, ↓reduceIte]
      exact hdef_sum (j + 1)
  -- Prefix-based tree branch `branchPre j : (Finset.Iic j → ℝ) → Fin (L j).N`
  let branchPre : ∀ j : ℕ, (Finset.Iic j → ℝ) → Fin (L j).N := fun j =>
    Nat.recOn j
      (fun x => finQuantile (L 0).hN (q 0) (x ⟨0, Finset.mem_Iic.mpr le_rfl⟩))
      (fun k prev x =>
        let x_prev : Finset.Iic k → ℝ := fun i =>
          x ⟨i.val, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
        let a := prev x_prev
        finQuantile (L (k + 1)).hN (childW k a) (x ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩))
  have hbranchPre_succ : ∀ (k : ℕ) (x : Finset.Iic (k + 1) → ℝ),
      branchPre (k + 1) x =
        finQuantile (L (k + 1)).hN
          (childW k (branchPre k (fun i =>
            x ⟨i.val, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩)))
          (x ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) := fun _ _ => rfl
  have hbranchPre_meas : ∀ (j : ℕ) (a : Fin (L j).N),
      MeasurableSet { x : Finset.Iic j → ℝ | branchPre j x = a } := by
    intro j
    induction j with
    | zero =>
      intro a
      exact (measurableSet_finQuantile_eq (L 0).hN (q 0) a).preimage
        (measurable_pi_apply (X := fun _ : Finset.Iic 0 => ℝ) ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    | succ k ih =>
      intro b
      have hdecomp : { x : Finset.Iic (k + 1) → ℝ | branchPre (k + 1) x = b } =
          ⋃ a : Fin (L k).N,
            ({ x : Finset.Iic (k + 1) → ℝ |
              branchPre k (fun i => x ⟨i.val, Finset.mem_Iic.mpr
                (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩) = a } ∩
            { x : Finset.Iic (k + 1) → ℝ |
              finQuantile (L (k + 1)).hN (childW k a)
                (x ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) = b }) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        change (branchPre (k + 1) x = b) ↔ _
        rw [hbranchPre_succ k x]
        exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, ha, hb⟩ => by rwa [ha]⟩
      rw [hdecomp]
      refine MeasurableSet.iUnion (fun a => ?_)
      have hm1 : Measurable (fun (x : Finset.Iic (k + 1) → ℝ) (i : Finset.Iic k) =>
          x ⟨i.val, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩) :=
        Measurable.of_eval (fun _ =>
          measurable_pi_apply (X := fun _ : Finset.Iic (k + 1) => ℝ) _)
      have hs1 := (ih a).preimage hm1
      have hs2 : MeasurableSet { x : Finset.Iic (k + 1) → ℝ |
          finQuantile (L (k + 1)).hN (childW k a)
            (x ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) = b } :=
        (measurableSet_finQuantile_eq (L (k + 1)).hN (childW k a) b).preimage
          (measurable_pi_apply (X := fun _ : Finset.Iic (k + 1) => ℝ)
            ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩)
      exact hs1.inter hs2
  let branch : ∀ j : ℕ, (ℕ → ℝ) → Fin (L j).N :=
    fun j u => branchPre j ((Finset.Iic j).restrict u)
  have hbranch_step : ∀ (j : ℕ) (u : ℕ → ℝ),
      branch (j + 1) u =
        finQuantile (L (j + 1)).hN (childW j (branch j u)) (u (j + 1)) := by
    intro j u
    rfl
  let μ_tree : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => unif01)
  -- Marginal distribution of `branch j` under `μ_tree` is `q j`
  have hbranch_law : ∀ (j : ℕ) (a : Fin (L j).N),
      μ_tree { u | branch j u = a } = ENNReal.ofReal (q j a) := by
    intro j
    induction j with
    | zero =>
      intro a
      have hev := measurePreserving_eval_infinitePi (fun _ : ℕ => unif01) 0
      have hS : MeasurableSet { s : ℝ | finQuantile (L 0).hN (q 0) s = a } :=
        measurableSet_finQuantile_eq (L 0).hN (q 0) a
      have hpre : { u : ℕ → ℝ | branch 0 u = a } =
          (Function.eval 0) ⁻¹' { s : ℝ | finQuantile (L 0).hN (q 0) s = a } := rfl
      rw [hpre, hev.measure_preimage hS.nullMeasurableSet,
        unif01_finQuantile_eq (L 0).hN (hq_nn 0) (hq_sum 0) a]
    | succ k ih =>
      intro b
      let E_a : Fin (L k).N → Set (ℕ → ℝ) := fun a =>
        { u | branch k u = a ∧ finQuantile (L (k + 1)).hN (childW k a) (u (k + 1)) = b }
      have hcov : { u : ℕ → ℝ | branch (k + 1) u = b } = ⋃ a : Fin (L k).N, E_a a := by
        ext u
        simp only [Set.mem_iUnion, E_a]
        change (branch (k + 1) u = b) ↔ _
        rw [hbranch_step]
        exact ⟨fun h => ⟨branch k u, rfl, h⟩, fun ⟨a, ha, hb⟩ => by rwa [ha]⟩
      have hdisj : Pairwise (fun a₁ a₂ : Fin (L k).N => Disjoint (E_a a₁) (E_a a₂)) := by
        intro a₁ a₂ hne
        rw [Set.disjoint_left]
        intro u h1 h2
        exact hne (h1.1.symm.trans h2.1)
      have hEa_meas : ∀ a, MeasurableSet (E_a a) := by
        intro a
        have h1 := (hbranchPre_meas k a).preimage
          (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) (Finset.Iic k))
        have h2 : MeasurableSet { u : ℕ → ℝ |
            finQuantile (L (k + 1)).hN (childW k a) (u (k + 1)) = b } :=
          (measurableSet_finQuantile_eq (L (k + 1)).hN (childW k a) b).preimage
            (measurable_pi_apply (X := fun _ : ℕ => ℝ) (k + 1))
        exact h1.inter h2
      have hunion_fin : (⋃ a : Fin (L k).N, E_a a) =
          ⋃ a ∈ (Finset.univ : Finset (Fin (L k).N)), E_a a := by simp
      rw [hcov, hunion_fin,
        measure_biUnion_finset (fun a₁ _ a₂ _ hne => hdisj hne) (fun a _ => hEa_meas a)]
      have hslice : ∀ a : Fin (L k).N,
          μ_tree (E_a a) = ENNReal.ofReal (if par k b = a then q (k + 1) b else 0) := by
        intro a
        have hB : MeasurableSet { s : ℝ | finQuantile (L (k + 1)).hN (childW k a) s = b } :=
          measurableSet_finQuantile_eq (L (k + 1)).hN (childW k a) b
        have hind := infinitePi_unif01_prefix_indep k (branchPre k) (hbranchPre_meas k) a hB
        change μ_tree (E_a a) = _ at hind
        rw [hind, ih a,
          unif01_finQuantile_eq (L (k + 1)).hN (hchildW_nn k a) (hchildW_sum k a) b,
          ← ENNReal.ofReal_mul (hq_nn k a)]
        congr 1
        dsimp only [childW]
        by_cases hqa : 0 < q k a
        · simp only [hqa, ↓reduceIte]
          by_cases hpar : par k b = a
          · simp only [hpar, ↓reduceIte, mul_div_cancel₀ _ hqa.ne']
          · simp only [hpar, ↓reduceIte, mul_zero]
        · have hqa0 : q k a = 0 := le_antisymm (not_lt.mp hqa) (hq_nn k a)
          rw [hqa0, zero_mul]
          by_cases hpar : par k b = a
          · simp only [hpar, ↓reduceIte]
            have hle : q (k + 1) b ≤ q k a := by
              rw [← hq_parent k a]
              exact Finset.single_le_sum (fun c _ => hq_nn (k + 1) c)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpar⟩)
            linarith [hq_nn (k + 1) b]
          · simp only [hpar, ↓reduceIte]
      simp_rw [hslice]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by
        split_ifs
        · exact hq_nn _ _
        · exact le_rfl)]
      simp [Finset.sum_ite_eq]
  -- Full-measure tree consistency set `G_tree = ⋂ j, { u | u j ∈ Ico 0 1 }`
  let G_tree : Set (ℕ → ℝ) := ⋂ j : ℕ, { u : ℕ → ℝ | u j ∈ Set.Ico (0 : ℝ) 1 }
  have hG_tree_meas : MeasurableSet G_tree :=
    MeasurableSet.iInter (fun j => measurableSet_Ico.preimage (measurable_pi_apply j))
  have hG_tree_compl_zero : μ_tree G_treeᶜ = 0 := by
    have hcompl : G_treeᶜ = ⋃ j : ℕ, { u : ℕ → ℝ | u j ∉ Set.Ico (0 : ℝ) 1 } := by
      ext u; simp [G_tree]
    rw [hcompl]
    refine measure_iUnion_null (fun j => ?_)
    have hev := measurePreserving_eval_infinitePi (fun _ : ℕ => unif01) j
    have hS : MeasurableSet (Set.Ico (0 : ℝ) 1)ᶜ := measurableSet_Ico.compl
    change μ_tree ((Function.eval j) ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) = 0
    rw [hev.measure_preimage hS.nullMeasurableSet]
    unfold unif01
    rw [Measure.restrict_apply hS]
    have hsub : (Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ ({1} : Set ℝ) := by
      intro s ⟨hnot, hs0, hs1⟩
      rw [Set.mem_singleton_iff]
      by_contra hne1
      exact hnot ⟨hs0, lt_of_le_of_ne hs1 hne1⟩
    exact measure_mono_null hsub Real.volume_singleton
  have hG_q_pos : ∀ u ∈ G_tree, ∀ j : ℕ, 0 < q j (branch j u) := by
    intro u hu j
    have huj : ∀ k : ℕ, u k ∈ Set.Ico (0 : ℝ) 1 := fun k => Set.mem_iInter.mp hu k
    induction j with
    | zero =>
      exact finQuantile_weight_pos_of_mem_Ico01 (L 0).hN (hq_nn 0) (hq_sum 0) (huj 0)
    | succ k ih =>
      have hcw_pos : 0 < childW k (branch k u) (branch (k + 1) u) := by
        rw [hbranch_step k u]
        exact finQuantile_weight_pos_of_mem_Ico01 (L (k + 1)).hN
          (hchildW_nn k (branch k u)) (hchildW_sum k (branch k u)) (huj (k + 1))
      dsimp only [childW] at hcw_pos
      simp only [ih, ↓reduceIte] at hcw_pos
      have hpar_eq : par k (branch (k + 1) u) = branch k u :=
        Classical.byContradiction fun hne => by
          simp only [hne, ↓reduceIte] at hcw_pos
          exact lt_irrefl 0 hcw_pos
      simp only [hpar_eq, ↓reduceIte] at hcw_pos
      by_contra hle0
      push Not at hle0
      have : q (k + 1) (branch (k + 1) u) / q k (branch k u) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle0 ih.le
      linarith
  have hG_par : ∀ u ∈ G_tree, ∀ k : ℕ, par k (branch (k + 1) u) = branch k u := by
    intro u hu k
    have hqa_pos := hG_q_pos u hu k
    have hcw_pos : 0 < childW k (branch k u) (branch (k + 1) u) := by
      rw [hbranch_step k u]
      exact finQuantile_weight_pos_of_mem_Ico01 (L (k + 1)).hN
        (hchildW_nn k (branch k u)) (hchildW_sum k (branch k u)) (Set.mem_iInter.mp hu (k + 1))
    dsimp only [childW] at hcw_pos
    simp only [hqa_pos, ↓reduceIte] at hcw_pos
    exact Classical.byContradiction fun hne => by
      simp only [hne, ↓reduceIte] at hcw_pos
      exact lt_irrefl 0 hcw_pos
  -- Every positive-`q` cell is nonempty in `K`
  have hcell_nonempty_of_q_pos : ∀ j (a : Fin (L j).N), 0 < q j a → ((L j).cell a).Nonempty := by
    intro j a hqa
    have hev := (hq_lim j a).eventually (lt_mem_nhds hqa)
    obtain ⟨m, hm⟩ := hev.exists
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hp_zero : p (sub m) j a = 0 := by
      dsimp only [p, cellEvt]
      rw [hemp, Set.preimage_empty, measure_empty, ENNReal.toReal_zero]
    linarith
  let rep : ∀ j : ℕ, Fin (L j).N → K := fun j a =>
    if h : ((L j).cell a).Nonempty then Classical.choose h else Classical.arbitrary K
  have hrep_mem : ∀ j a, 0 < q j a → rep j a ∈ (L j).cell a := by
    intro j a hqa
    have hne := hcell_nonempty_of_q_pos j a hqa
    dsimp only [rep]
    simp only [hne, ↓reduceDIte]
    exact Classical.choose_spec hne
  -- Cauchy limit `limRec_tree : (ℕ → ℝ) → K`
  let seqLim : ℕ → (ℕ → ℝ) → K := fun j u =>
    if u ∈ G_tree then rep j (branch j u) else Classical.arbitrary K
  have hseqLim_meas : ∀ j : ℕ, Measurable (seqLim j) := by
    intro j
    refine Measurable.ite hG_tree_meas (fun S _ => ?_) measurable_const
    have hpre : (fun u : ℕ → ℝ => rep j (branch j u)) ⁻¹' S =
        ⋃ a ∈ Finset.univ.filter (fun a : Fin (L j).N => rep j a ∈ S),
          (Finset.Iic j).restrict ⁻¹' { x | branchPre j x = a } := by
      ext u; simp [branch]
    rw [hpre]
    exact Finset.measurableSet_biUnion _ (fun a _ =>
      (hbranchPre_meas j a).preimage
        (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) (Finset.Iic j)))
  have hseqLim_cauchy : ∀ u : ℕ → ℝ, CauchySeq (fun j => seqLim j u) := by
    intro u
    by_cases hu : u ∈ G_tree
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      have hpow0 : Tendsto (fun J : ℕ => (2 : ℝ) ^ (-(J : ℤ))) atTop (𝓝 0) := by
        have : (fun J : ℕ => (2 : ℝ) ^ (-(J : ℤ))) = fun J : ℕ => ((2 : ℝ)⁻¹) ^ J := by
          ext J; rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul]
        rw [this]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hpow0.eventually (gt_mem_nhds hε))
      refine ⟨J, fun i hi k hk => ?_⟩
      dsimp only [seqLim]
      simp only [hu, ↓reduceIte]
      have hmem_i : rep i (branch i u) ∈ (L J).cell (branch J u) :=
        nestedLevel_subset_le K (fun r => branch r u) (hG_par u hu) hi
          (hrep_mem i (branch i u) (hG_q_pos u hu i))
      have hmem_k : rep k (branch k u) ∈ (L J).cell (branch J u) :=
        nestedLevel_subset_le K (fun r => branch r u) (hG_par u hu) hk
          (hrep_mem k (branch k u) (hG_q_pos u hu k))
      exact lt_trans ((L J).diam (branch J u) _ hmem_i _ hmem_k) (hJ J le_rfl)
    · dsimp only [seqLim]
      simp only [hu, ↓reduceIte]
      exact cauchySeq_const _
  let limRec_tree : (ℕ → ℝ) → K := fun u => limUnder atTop (fun j => seqLim j u)
  have hseqLim_tendsto : ∀ u : ℕ → ℝ, Tendsto (fun j => seqLim j u) atTop (𝓝 (limRec_tree u)) :=
    fun u => (hseqLim_cauchy u).tendsto_limUnder
  have hlimRec_tree_meas : Measurable limRec_tree :=
    measurable_of_tendsto_metrizable hseqLim_meas (tendsto_pi_nhds.mpr hseqLim_tendsto)
  have hrep_dist_lim : ∀ u ∈ G_tree, ∀ m : ℕ,
      dist (rep m (branch m u)) (limRec_tree u) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    intro u hu m
    have hdist_lim : Tendsto (fun j => dist (rep m (branch m u)) (seqLim j u)) atTop
        (𝓝 (dist (rep m (branch m u)) (limRec_tree u))) :=
      tendsto_const_nhds.dist (hseqLim_tendsto u)
    refine le_of_tendsto hdist_lim ?_
    filter_upwards [eventually_ge_atTop m] with j hj
    dsimp only [seqLim]
    simp only [hu, ↓reduceIte]
    have hmem_m := hrep_mem m (branch m u) (hG_q_pos u hu m)
    have hmem_j : rep j (branch j u) ∈ (L m).cell (branch m u) :=
      nestedLevel_subset_le K (fun r => branch r u) (hG_par u hu) hj
        (hrep_mem j (branch j u) (hG_q_pos u hu j))
    exact le_of_lt ((L m).diam (branch m u) _ hmem_m _ hmem_j)
  -- Maximal coupling matrices `r_mat m` at each depth `m` between `q m` and `p (sub m) m`
  have hmax_coup : ∀ m : ℕ,
      ∃ r : Fin (L m).N → Fin (L m).N → ℝ,
        (∀ a b, 0 ≤ r a b) ∧
        (∀ a, ∑ b, r a b = q m a) ∧
        (∀ b, ∑ a, r a b = p (sub m) m b) ∧
        (∑ a, ∑ b, r a b * (if a = b then 0 else 1)) =
          ∑ a, max (q m a - p (sub m) m a) 0 :=
    fun m => OAI.HyperbolicCoding.finite_maximal_coupling (q m) (p (sub m) m)
      (hq_nn m) (hp0 (sub m) m) (hq_sum m) (hp_sum (sub m) m)
  choose r_mat hr_nn hr_row hr_col hr_err using hmax_coup
  let coupleW : ∀ m : ℕ, Fin (L m).N → Fin (L m).N → ℝ :=
    fun m a b => if 0 < q m a then r_mat m a b / q m a else p (sub m) m b
  have hcoupleW_nn : ∀ m a b, 0 ≤ coupleW m a b := by
    intro m a b
    dsimp only [coupleW]
    split_ifs with hqa
    · exact div_nonneg (hr_nn m a b) hqa.le
    · exact hp0 (sub m) m b
  have hcoupleW_sum : ∀ m a, ∑ b : Fin (L m).N, coupleW m a b = 1 := by
    intro m a
    dsimp only [coupleW]
    by_cases hqa : 0 < q m a
    · simp only [hqa, ↓reduceIte, ← Finset.sum_div, hr_row m a, div_self hqa.ne']
    · simp only [hqa, ↓reduceIte, hp_sum (sub m) m]
  -- Stage probability space `StageSpace m = ℝ × (Fin (L m).N → Ω (sub m))`
  let StageSpace : ℕ → Type _ := fun m => ℝ × (Fin (L m).N → Ω (sub m))
  let condProb : ∀ m : ℕ, Fin (L m).N → Measure (Ω (sub m)) :=
    fun m b => condCellProb (ℙ (sub m)) (cellEvt (sub m) m b)
  have hcondProb_isProb : ∀ m b, IsProbabilityMeasure (condProb m b) :=
    fun m b => isProbabilityMeasure_condCellProb (ℙ (sub m)) (cellEvt (sub m) m b)
  let μ_stage : ∀ m : ℕ, Measure (StageSpace m) :=
    fun m => unif01.prod (Measure.pi (condProb m))
  have hμ_stage_isProb : ∀ m, IsProbabilityMeasure (μ_stage m) :=
    fun m => inferInstance
  -- Full coupled probability space `Ω_inf = (ℕ → ℝ) × (Π m : ℕ, StageSpace m)`
  let Ω_inf : Type _ := (ℕ → ℝ) × (∀ m : ℕ, StageSpace m)
  let ℙ_inf : Measure Ω_inf := μ_tree.prod (Measure.infinitePi μ_stage)
  have hℙ_inf_isProb : IsProbabilityMeasure ℙ_inf := inferInstance
  let coupledCell : ∀ m : ℕ, Ω_inf → Fin (L m).N :=
    fun m ω => finQuantile (L m).hN (coupleW m (branch m ω.1)) (ω.2 m).1
  let stage : ∀ m : ℕ, Ω_inf → Ω (sub m) :=
    fun m ω => (ω.2 m).2 (coupledCell m ω)
  let limRec : Ω_inf → K := fun ω => limRec_tree ω.1
  have hbranch_fst_meas : ∀ (m : ℕ) (a : Fin (L m).N),
      MeasurableSet { ω : Ω_inf | branch m ω.1 = a } :=
    fun m a => ((hbranchPre_meas m a).preimage
      (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) (Finset.Iic m))).preimage
      (measurable_fst : Measurable (Prod.fst : Ω_inf → ℕ → ℝ))
  have hquant_snd_meas : ∀ (m : ℕ) (a b : Fin (L m).N),
      MeasurableSet { ω : Ω_inf | finQuantile (L m).hN (coupleW m a) (ω.2 m).1 = b } :=
    fun m a b => (measurableSet_finQuantile_eq (L m).hN (coupleW m a) b).preimage
      (measurable_fst.comp ((measurable_pi_apply m).comp
        (measurable_snd : Measurable (Prod.snd : Ω_inf → ∀ m, StageSpace m))))
  have hcoupledCell_meas : ∀ (m : ℕ) (b : Fin (L m).N),
      MeasurableSet { ω : Ω_inf | coupledCell m ω = b } := by
    intro m b
    have hdecomp : { ω : Ω_inf | coupledCell m ω = b } =
        ⋃ a : Fin (L m).N,
          ({ ω : Ω_inf | branch m ω.1 = a } ∩
           { ω : Ω_inf | finQuantile (L m).hN (coupleW m a) (ω.2 m).1 = b }) := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      change (coupledCell m ω = b) ↔ _
      dsimp only [coupledCell]
      exact ⟨fun h => ⟨branch m ω.1, rfl, h⟩, fun ⟨a, ha, hb⟩ => by rwa [ha]⟩
    rw [hdecomp]
    exact MeasurableSet.iUnion (fun a => (hbranch_fst_meas m a).inter (hquant_snd_meas m a b))
  have hstage_meas : ∀ m : ℕ, Measurable (stage m) := by
    intro m S hS
    have hdecomp : stage m ⁻¹' S =
        ⋃ b : Fin (L m).N,
          ({ ω : Ω_inf | coupledCell m ω = b } ∩
           { ω : Ω_inf | (ω.2 m).2 b ∈ S }) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      dsimp only [stage]
      exact ⟨fun h => ⟨coupledCell m ω, rfl, h⟩, fun ⟨b, hb, hS'⟩ => by rwa [hb]⟩
    rw [hdecomp]
    refine MeasurableSet.iUnion (fun b => (hcoupledCell_meas m b).inter ?_)
    exact hS.preimage
      ((measurable_pi_apply b).comp (measurable_snd.comp ((measurable_pi_apply m).comp measurable_snd)))
  have hlimRec_meas : Measurable limRec := hlimRec_tree_meas.comp measurable_fst
  -- Joint law of `(ω.1, ω.2 m)` under `ℙ_inf` is `μ_tree.prod (μ_stage m)`
  have hjoint_m : ∀ m : ℕ,
      MeasurePreserving (fun ω : Ω_inf => (ω.1, ω.2 m)) ℙ_inf (μ_tree.prod (μ_stage m)) :=
    fun m => (MeasurePreserving.id μ_tree).prod (measurePreserving_eval_infinitePi μ_stage m)
  -- Key joint probability formula for `{ branch m = a ∧ finQuantile (coupleW m a) v = b ∧ sample b ∈ S }`
  have hslice_prob : ∀ (m : ℕ) (a b : Fin (L m).N) {S : Set (Ω (sub m))} (hS : MeasurableSet S),
      ℙ_inf { ω : Ω_inf | branch m ω.1 = a ∧
        finQuantile (L m).hN (coupleW m a) (ω.2 m).1 = b ∧ (ω.2 m).2 b ∈ S } =
      ENNReal.ofReal (r_mat m a b) * condProb m b S := by
    intro m a b S hS
    let A_tree : Set (ℕ → ℝ) := { u | branch m u = a }
    let B_unif : Set ℝ := { v | finQuantile (L m).hN (coupleW m a) v = b }
    let C_samp : Set (Fin (L m).N → Ω (sub m)) := { f | f b ∈ S }
    have hA_m : MeasurableSet A_tree :=
      (hbranchPre_meas m a).preimage
        (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) (Finset.Iic m))
    have hB_m : MeasurableSet B_unif :=
      measurableSet_finQuantile_eq (L m).hN (coupleW m a) b
    have hC_m : MeasurableSet C_samp := hS.preimage (measurable_pi_apply b)
    have hpre : { ω : Ω_inf | branch m ω.1 = a ∧
        finQuantile (L m).hN (coupleW m a) (ω.2 m).1 = b ∧ (ω.2 m).2 b ∈ S } =
        (fun ω : Ω_inf => (ω.1, ω.2 m)) ⁻¹' (A_tree ×ˢ (B_unif ×ˢ C_samp)) := rfl
    rw [hpre, (hjoint_m m).measure_preimage (hA_m.prod (hB_m.prod hC_m)).nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod,
      hbranch_law m a,
      unif01_finQuantile_eq (L m).hN (hcoupleW_nn m a) (hcoupleW_sum m a) b]
    have hsamp_eval : (Measure.pi (condProb m)) C_samp = condProb m b S := by
      have hev := measurePreserving_eval (condProb m) b
      change (Measure.pi (condProb m)) ((Function.eval b) ⁻¹' S) = _
      exact hev.measure_preimage hS.nullMeasurableSet
    rw [hsamp_eval, ← mul_assoc, ← ENNReal.ofReal_mul (hq_nn m a)]
    congr 2
    dsimp only [coupleW]
    by_cases hqa : 0 < q m a
    · simp only [hqa, ↓reduceIte, mul_div_cancel₀ _ hqa.ne']
    · have hqa0 : q m a = 0 := le_antisymm (not_lt.mp hqa) (hq_nn m a)
      have hr0 : r_mat m a b = 0 := by
        have hle : r_mat m a b ≤ q m a := by
          rw [← hr_row m a]
          exact Finset.single_le_sum (fun c _ => hr_nn m a c) (Finset.mem_univ b)
        linarith [hr_nn m a b]
      rw [hqa0, hr0, zero_mul]
  -- 1. `MeasurePreserving (stage m) ℙ_inf (ℙ (sub m))`
  have hstage_mp : ∀ m : ℕ, MeasurePreserving (stage m) ℙ_inf (ℙ (sub m)) := by
    intro m
    refine ⟨hstage_meas m, Measure.ext (fun S hS => ?_)⟩
    rw [Measure.map_apply (hstage_meas m) hS]
    let E_ab : Fin (L m).N × Fin (L m).N → Set Ω_inf := fun ab =>
      { ω | branch m ω.1 = ab.1 ∧
        finQuantile (L m).hN (coupleW m ab.1) (ω.2 m).1 = ab.2 ∧ (ω.2 m).2 ab.2 ∈ S }
    have hcov : stage m ⁻¹' S = ⋃ ab : Fin (L m).N × Fin (L m).N, E_ab ab := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Prod.exists]
      dsimp only [stage, coupledCell, E_ab]
      exact ⟨fun h => ⟨branch m ω.1, _, rfl, rfl, h⟩,
        fun ⟨a, b, ha, hb, hS'⟩ => by rw [ha, hb]; exact hS'⟩
    have hdisj : Pairwise (fun p₁ p₂ : Fin (L m).N × Fin (L m).N => Disjoint (E_ab p₁) (E_ab p₂)) := by
      intro p₁ p₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      have ha : p₁.1 = p₂.1 := h1.1.symm.trans h2.1
      have hb : p₁.2 = p₂.2 := by
        have h1' := h1.2.1
        rw [ha] at h1'
        exact h1'.symm.trans h2.2.1
      exact hne (Prod.ext ha hb)
    have hE_meas : ∀ ab, MeasurableSet (E_ab ab) := by
      intro ab
      have h3 : MeasurableSet { ω : Ω_inf | (ω.2 m).2 ab.2 ∈ S } :=
        hS.preimage ((measurable_pi_apply ab.2).comp (measurable_snd.comp
          ((measurable_pi_apply m).comp
            (measurable_snd : Measurable (Prod.snd : Ω_inf → ∀ m, StageSpace m)))))
      exact (hbranch_fst_meas m ab.1).inter ((hquant_snd_meas m ab.1 ab.2).inter h3)
    have hunion_ab : (⋃ ab : Fin (L m).N × Fin (L m).N, E_ab ab) =
        ⋃ ab ∈ (Finset.univ : Finset (Fin (L m).N × Fin (L m).N)), E_ab ab := by simp
    rw [hcov, hunion_ab,
      measure_biUnion_finset (fun p₁ _ p₂ _ hne => hdisj hne) (fun ab _ => hE_meas ab),
      Fintype.sum_prod_type]
    have hslice_m : ∀ (a b : Fin (L m).N),
        ℙ_inf (E_ab (a, b)) = ENNReal.ofReal (r_mat m a b) * condProb m b S :=
      fun a b => hslice_prob m a b hS
    simp_rw [hslice_m]
    rw [Finset.sum_comm]
    have hcol_sum : ∀ b : Fin (L m).N,
        ∑ a : Fin (L m).N, ENNReal.ofReal (r_mat m a b) * condProb m b S =
          (ℙ (sub m)) (S ∩ cellEvt (sub m) m b) := by
      intro b
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => hr_nn m a b),
        hr_col m b]
      have hp_enn : ENNReal.ofReal (p (sub m) m b) = (ℙ (sub m)) (cellEvt (sub m) m b) :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)
      rw [hp_enn]
      exact condCellProb_mul_eq (ℙ (sub m)) (hcellEvt_meas (sub m) m b)
    simp_rw [hcol_sum]
    have hdisj_S : Pairwise (fun b₁ b₂ : Fin (L m).N =>
        Disjoint (S ∩ cellEvt (sub m) m b₁) (S ∩ cellEvt (sub m) m b₂)) :=
      fun b₁ b₂ hne => (((L m).disj hne).preimage (recMap (sub m))).mono
        Set.inter_subset_right Set.inter_subset_right
    rw [← measure_biUnion_finset (fun b₁ _ b₂ _ hne => hdisj_S hne)
      (fun b _ => hS.inter (hcellEvt_meas (sub m) m b))]
    congr 1
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    have hcov_x : recMap (sub m) x ∈ ⋃ b, (L m).cell b := by rw [(L m).cover]; trivial
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hcov_x
    exact ⟨b, hx, hb⟩
  -- 2. Almost sure convergence via Borel–Cantelli (`measure_limsup_eq_zero`)
  -- First, for every `m`, `ℙ_inf { ω | recMap (sub m) (stage m ω) ∉ (L m).cell (coupledCell m ω) ∧
  --   coupledCell m ω = branch m ω.1 ∧ ω.1 ∈ G_tree } = 0`
  let badCellEvt : ℕ → Set Ω_inf := fun m =>
    { ω | ω.1 ∈ G_tree ∧ coupledCell m ω = branch m ω.1 ∧
      recMap (sub m) (stage m ω) ∉ (L m).cell (branch m ω.1) }
  have hbadCell_zero : ∀ m : ℕ, ℙ_inf (badCellEvt m) = 0 := by
    intro m
    have hsub_bad : badCellEvt m ⊆
        ⋃ a : Fin (L m).N,
          { ω : Ω_inf | 0 < q m a ∧ branch m ω.1 = a ∧
            finQuantile (L m).hN (coupleW m a) (ω.2 m).1 = a ∧
            (ω.2 m).2 a ∈ (cellEvt (sub m) m a)ᶜ } := by
      intro ω ⟨hG, hc_eq, hnot⟩
      refine Set.mem_iUnion.mpr ⟨branch m ω.1, hG_q_pos ω.1 hG m, rfl, ?_, ?_⟩
      · exact hc_eq
      · dsimp only [stage, cellEvt] at hnot ⊢
        rwa [hc_eq] at hnot
    refine measure_mono_null hsub_bad (measure_iUnion_null (fun a => ?_))
    by_cases hqa : 0 < q m a
    · have hsub_a : { ω : Ω_inf | 0 < q m a ∧ branch m ω.1 = a ∧
          finQuantile (L m).hN (coupleW m a) (ω.2 m).1 = a ∧
          (ω.2 m).2 a ∈ (cellEvt (sub m) m a)ᶜ } ⊆
          { ω : Ω_inf | branch m ω.1 = a ∧
            finQuantile (L m).hN (coupleW m a) (ω.2 m).1 = a ∧
            (ω.2 m).2 a ∈ (cellEvt (sub m) m a)ᶜ } := fun _ h => h.2
      refine measure_mono_null hsub_a ?_
      rw [hslice_prob m a a (hcellEvt_meas (sub m) m a).compl]
      by_cases hp_pos : (ℙ (sub m)) (cellEvt (sub m) m a) = 0
      · -- Then `p (sub m) m a = 0`, so `r_mat m a a ≤ p (sub m) m a = 0`!
        have hp0_a : p (sub m) m a = 0 := by dsimp only [p]; rw [hp_pos, ENNReal.toReal_zero]
        have hr0 : r_mat m a a = 0 := by
          have hle : r_mat m a a ≤ p (sub m) m a := by
            rw [← hr_col m a]
            exact Finset.single_le_sum (fun c _ => hr_nn m c a) (Finset.mem_univ a)
          linarith [hr_nn m a a]
        simp [hr0]
      · have hcond0 : condProb m a (cellEvt (sub m) m a)ᶜ = 0 := by
          dsimp only [condProb, condCellProb]
          simp only [hp_pos, ↓reduceIte, Measure.smul_apply,
            Measure.restrict_apply (hcellEvt_meas (sub m) m a).compl,
            Set.compl_inter_self, measure_empty, smul_zero]
        simp [hcond0]
    · have hemp : { ω : Ω_inf | 0 < q m a ∧ branch m ω.1 = a ∧
          finQuantile (L m).hN (coupleW m a) (ω.2 m).1 = a ∧
          (ω.2 m).2 a ∈ (cellEvt (sub m) m a)ᶜ } = ∅ := by
        ext ω; simp [hqa]
      exact measure_mono_null hemp.subset measure_empty
  -- Second, mismatch probability `ℙ_inf { ω | coupledCell m ω ≠ branch m ω.1 } ≤ 2^{-m}`
  let mismatchEvt : ℕ → Set Ω_inf := fun m => { ω | coupledCell m ω ≠ branch m ω.1 }
  have hmismatch_le : ∀ m : ℕ, ℙ_inf (mismatchEvt m) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ))) := by
    intro m
    let M_ab : Fin (L m).N × Fin (L m).N → Set Ω_inf := fun ab =>
      { ω | branch m ω.1 = ab.1 ∧
        finQuantile (L m).hN (coupleW m ab.1) (ω.2 m).1 = ab.2 ∧
        (ω.2 m).2 ab.2 ∈ (Set.univ : Set (Ω (sub m))) }
    let OffDiag := Finset.univ.filter (fun ab : Fin (L m).N × Fin (L m).N => ab.2 ≠ ab.1)
    have hcov : mismatchEvt m = ⋃ ab ∈ OffDiag, M_ab ab := by
      ext ω
      simp only [OffDiag, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iUnion, Prod.exists]
      change (coupledCell m ω ≠ branch m ω.1) ↔ _
      dsimp only [M_ab, coupledCell]
      exact ⟨fun h => ⟨branch m ω.1, _, h, rfl, rfl, trivial⟩,
        fun ⟨a, b, hne, ha, hb, _⟩ => by rw [ha, hb]; exact hne⟩
    have hdisj : Set.Pairwise (OffDiag : Set (Fin (L m).N × Fin (L m).N))
        (fun p₁ p₂ => Disjoint (M_ab p₁) (M_ab p₂)) := by
      intro p₁ _ p₂ _ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      have ha : p₁.1 = p₂.1 := h1.1.symm.trans h2.1
      have hb : p₁.2 = p₂.2 := by
        have h1' := h1.2.1
        rw [ha] at h1'
        exact h1'.symm.trans h2.2.1
      exact hne (Prod.ext ha hb)
    have hM_meas : ∀ ab ∈ OffDiag, MeasurableSet (M_ab ab) :=
      fun ab _ => (hbranch_fst_meas m ab.1).inter
        ((hquant_snd_meas m ab.1 ab.2).inter MeasurableSet.univ)
    rw [hcov, measure_biUnion_finset hdisj hM_meas]
    have hterm : ∀ ab ∈ OffDiag, ℙ_inf (M_ab ab) = ENNReal.ofReal (r_mat m ab.1 ab.2) := by
      intro ab _
      rw [hslice_prob m ab.1 ab.2 MeasurableSet.univ, measure_univ, mul_one]
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg (fun ab _ => hr_nn m ab.1 ab.2)]
    apply ENNReal.ofReal_le_ofReal
    have hsum_off : ∑ ab ∈ OffDiag, r_mat m ab.1 ab.2 =
        ∑ a : Fin (L m).N, ∑ b : Fin (L m).N, r_mat m a b * (if a = b then 0 else 1) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    rw [hsum_off, hr_err m]
    refine le_trans ?_ (h_l1_err m)
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hsum_mismatch_lt_top : (∑' m : ℕ, ℙ_inf (mismatchEvt m)) ≠ ⊤ := by
    have hpow_eq : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ)⁻¹) ^ m := by
      intro m; rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul]
    have hsum_real : Summable (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hle : (∑' m : ℕ, ℙ_inf (mismatchEvt m)) ≤
        ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ m) := by
      refine ENNReal.tsum_le_tsum (fun m => ?_)
      rw [← hpow_eq m]
      exact hmismatch_le m
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  have hae_G : ∀ᵐ ω ∂ℙ_inf, ω.1 ∈ G_tree := by
    rw [ae_iff]
    change ℙ_inf (Prod.fst ⁻¹' G_treeᶜ) = 0
    dsimp only [ℙ_inf]
    have hprod_eq : Prod.fst ⁻¹' G_treeᶜ = G_treeᶜ ×ˢ (Set.univ : Set (∀ m, StageSpace m)) := by
      ext ω; simp
    rw [hprod_eq, Measure.prod_prod, hG_tree_compl_zero, zero_mul]
  have hae_no_bad : ∀ᵐ ω ∂ℙ_inf, ∀ m : ℕ, ω ∉ badCellEvt m := by
    rw [ae_iff]
    have : { ω : Ω_inf | ¬ ∀ m : ℕ, ω ∉ badCellEvt m } = ⋃ m : ℕ, badCellEvt m := by
      ext ω; simp
    rw [this]
    exact measure_iUnion_null hbadCell_zero
  have hae_match : ∀ᵐ ω ∂ℙ_inf, ∀ᶠ m in atTop, ω ∉ mismatchEvt m :=
    ae_eventually_notMem hsum_mismatch_lt_top
  have hae_tendsto : ∀ᵐ ω ∂ℙ_inf,
      Tendsto (fun m => recMap (sub m) (stage m ω)) atTop (𝓝 (limRec ω)) := by
    filter_upwards [hae_G, hae_no_bad, hae_match] with ω hG hnobad hev_match
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow0 : Tendsto (fun m : ℕ => 2 * (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
      have : (fun m : ℕ => 2 * (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ => 2 * ((2 : ℝ)⁻¹) ^ m := by
        ext m; rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul]
      rw [this]
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 : ℝ)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hpow0.eventually (gt_mem_nhds hε))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hev_match
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    have hm1 : M₁ ≤ m := (le_max_left _ _).trans hm
    have hm2 : M₂ ≤ m := (le_max_right _ _).trans hm
    have hcell_eq : coupledCell m ω = branch m ω.1 :=
      not_ne_iff.mp (hM₂ m hm2)
    have hrec_mem : recMap (sub m) (stage m ω) ∈ (L m).cell (branch m ω.1) := by
      by_contra hnot
      exact hnobad m ⟨hG, hcell_eq, hnot⟩
    have hrep_m : rep m (branch m ω.1) ∈ (L m).cell (branch m ω.1) :=
      hrep_mem m (branch m ω.1) (hG_q_pos ω.1 hG m)
    have hd1 : dist (recMap (sub m) (stage m ω)) (rep m (branch m ω.1)) < (2 : ℝ) ^ (-(m : ℤ)) :=
      (L m).diam (branch m ω.1) _ hrec_mem _ hrep_m
    have hd2 : dist (rep m (branch m ω.1)) (limRec ω) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
      hrep_dist_lim ω.1 hG m
    calc dist (recMap (sub m) (stage m ω)) (limRec ω)
        ≤ dist (recMap (sub m) (stage m ω)) (rep m (branch m ω.1)) +
            dist (rep m (branch m ω.1)) (limRec ω) := dist_triangle _ _ _
      _ < (2 : ℝ) ^ (-(m : ℤ)) + (2 : ℝ) ^ (-(m : ℤ)) := add_lt_add_of_lt_of_le hd1 hd2
      _ = 2 * (2 : ℝ) ^ (-(m : ℤ)) := by ring
      _ < ε := hM₁ m hm1
  -- 3. Weak convergence for all continuous `φ : K → ℝ` (bounded by compactness of `K`)
  have hweak : ∀ φ : K → ℝ, Continuous φ →
      Tendsto (fun m => ∫ x, φ (recMap (sub m) x) ∂(ℙ (sub m))) atTop
        (𝓝 (∫ ω, φ (limRec ω) ∂ℙ_inf)) := by
    intro φ hφ
    obtain ⟨B_φ, hB_φ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    have hpull : ∀ m : ℕ,
        ∫ x, φ (recMap (sub m) x) ∂(ℙ (sub m)) =
          ∫ ω, φ (recMap (sub m) (stage m ω)) ∂ℙ_inf := by
      intro m
      have hmp := hstage_mp m
      have hint : AEStronglyMeasurable (fun x => φ (recMap (sub m) x)) (ℙ (sub m)) :=
        (hφ.measurable.comp (hrec (sub m))).aestronglyMeasurable
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
      rwa [hmp.map_eq]
    simp_rw [hpull]
    refine tendsto_integral_of_dominated_convergence (fun _ => B_φ)
      (fun m => (hφ.measurable.comp ((hrec (sub m)).comp (hstage_meas m))).aestronglyMeasurable)
      (integrable_const B_φ)
      (fun m => Eventually.of_forall (fun ω => hB_φ _ (Set.mem_univ _)))
      ?_
    filter_upwards [hae_tendsto] with ω hω
    exact (hφ.tendsto (limRec ω)).comp hω
  exact ⟨sub, Ω_inf, inferInstance, ℙ_inf, hsub_mono, hℙ_inf_isProb,
    stage, limRec, hstage_meas, hlimRec_meas, hstage_mp, hae_tendsto, hweak⟩

end SmallParameterStandardMap.TwoPeak
