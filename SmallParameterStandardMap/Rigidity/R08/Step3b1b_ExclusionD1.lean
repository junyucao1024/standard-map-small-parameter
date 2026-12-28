module

public import SmallParameterStandardMap.Rigidity.R08.Step3b1a_BranchAndGraphCover

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b1b, `≤ 600` lines): Master Exclusion Set `D_exc_1` & `R08` Part (3)

Constructs the countable exclusion set `D_exc_1 γ ⊆ Ioi 0` (`R08` L93) from the countable
branch and graph covers of `Step3b1a`, proving:
1. Nonzero saddle trace derivative `deriv b.rTrace A ≠ 0` at every saddle branch over `A ∉ D_exc_1`
   (used in `R24` and `Step3b2`).
2. Common invertible analytic germ `B = φ(A)` for all trace-matched branch pairs at `(A, B)` with
   `A ∉ D_exc_1`, and `φ =ᶠ id` when `B = A` (used in `Step3b2`).
3. `UniformSaddleDataProp` part (3): self trace matching on saddle periodic points at `A ∉ D_exc_1`
   implies equal period `n = m`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set
open scoped Topology

section ExclusionSetD1

/-- Schedule indexed by `Bool`: `false ↦ .constant`, `true ↦ .alternating γ`. -/
def schedOfBool (γ : ℝ) : Bool → SineSchedule
  | false => .constant
  | true => .alternating γ

lemma schedOfBool_entry_ne_zero {γ : ℝ} (hγ : 1 < γ) (tag : Bool) (k : ℕ) :
    (schedOfBool γ tag).entry k ≠ 0 := by
  cases tag
  · exact (schedule_entry_pos_of_mem hγ (Or.inl rfl) k).ne'
  · exact (schedule_entry_pos_of_mem hγ (Or.inr rfl) k).ne'

lemma exists_bool_schedOfBool {γ : ℝ} {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) : ∃ tag : Bool, d = schedOfBool γ tag := by
  rcases hd with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- Coincidence set on the overlap of two holomorphic functions on real-centered balls,
when they do NOT agree identically on the overlap. -/
def isolatedCoincidences (A₁ r₁ A₂ r₂ : ℝ) (φ₁ φ₂ : ℂ → ℂ) : Set ℝ :=
  { A : ℝ |
    (∃ z ∈ Metric.ball ((((max (A₁ - r₁) (A₂ - r₂) + min (A₁ + r₁) (A₂ + r₂)) / 2 : ℝ) : ℂ))
      ((min (A₁ + r₁) (A₂ + r₂) - max (A₁ - r₁) (A₂ - r₂)) / 2), φ₁ z ≠ φ₂ z) ∧
    A ∈ Ioo (max (A₁ - r₁) (A₂ - r₂)) (min (A₁ + r₁) (A₂ + r₂)) ∧
    φ₁ (A : ℂ) = φ₂ (A : ℂ) }

lemma isolatedCoincidences_countable {A₁ r₁ A₂ r₂ : ℝ} {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : AnalyticOnNhd ℂ φ₁ (Metric.ball (A₁ : ℂ) r₁))
    (h₂ : AnalyticOnNhd ℂ φ₂ (Metric.ball (A₂ : ℂ) r₂)) :
    (isolatedCoincidences A₁ r₁ A₂ r₂ φ₁ φ₂).Countable := by
  by_cases h : ∃ z ∈ Metric.ball
      ((((max (A₁ - r₁) (A₂ - r₂) + min (A₁ + r₁) (A₂ + r₂)) / 2 : ℝ) : ℂ))
      ((min (A₁ + r₁) (A₂ + r₂) - max (A₁ - r₁) (A₂ - r₂)) / 2), φ₁ z ≠ φ₂ z
  · obtain ⟨z, hz, hne⟩ := h
    set L := max (A₁ - r₁) (A₂ - r₂)
    set R := min (A₁ + r₁) (A₂ + r₂)
    set M := (L + R) / 2
    set rad := (R - L) / 2
    have hsub₁ : Metric.ball (M : ℂ) rad ⊆ Metric.ball (A₁ : ℂ) r₁ := fun w hw => by
      have hw' := Metric.mem_ball.mp hw
      rw [Metric.mem_ball]
      have hdist : dist (M : ℂ) (A₁ : ℂ) = |M - A₁| := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : A₁ - r₁ ≤ L := le_max_left _ _
      have h2 : R ≤ A₁ + r₁ := min_le_left _ _
      have habs : |M - A₁| ≤ r₁ - rad :=
        abs_le.mpr ⟨by dsimp only [M, rad]; linarith, by dsimp only [M, rad]; linarith⟩
      calc dist w (A₁ : ℂ) ≤ dist w (M : ℂ) + dist (M : ℂ) (A₁ : ℂ) := dist_triangle _ _ _
        _ < rad + |M - A₁| := by linarith
        _ ≤ r₁ := by linarith
    have hsub₂ : Metric.ball (M : ℂ) rad ⊆ Metric.ball (A₂ : ℂ) r₂ := fun w hw => by
      have hw' := Metric.mem_ball.mp hw
      rw [Metric.mem_ball]
      have hdist : dist (M : ℂ) (A₂ : ℂ) = |M - A₂| := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : A₂ - r₂ ≤ L := le_max_right _ _
      have h2 : R ≤ A₂ + r₂ := min_le_right _ _
      have habs : |M - A₂| ≤ r₂ - rad :=
        abs_le.mpr ⟨by dsimp only [M, rad]; linarith, by dsimp only [M, rad]; linarith⟩
      calc dist w (A₂ : ℂ) ≤ dist w (M : ℂ) + dist (M : ℂ) (A₂ : ℂ) := dist_triangle _ _ _
        _ < rad + |M - A₂| := by linarith
        _ ≤ r₂ := by linarith
    have hdiff : AnalyticOnNhd ℂ (fun w => φ₁ w - φ₂ w) (Metric.ball (M : ℂ) rad) :=
      (h₁.mono hsub₁).sub (h₂.mono hsub₂)
    have hcnt := countable_real_zeros_of_analyticOnNhd hdiff ⟨z, hz, sub_ne_zero.mpr hne⟩
    refine hcnt.mono fun A hA => ?_
    exact ⟨⟨by dsimp only [M, rad]; linarith [hA.2.1.1],
      by dsimp only [M, rad]; linarith [hA.2.1.2]⟩, sub_eq_zero.mpr hA.2.2⟩
  · have hempty : isolatedCoincidences A₁ r₁ A₂ r₂ φ₁ φ₂ = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hA => h hA.1
    rw [hempty]; exact Set.countable_empty

lemma eq_eventually_of_not_mem_isolatedCoincidences {A₁ r₁ A₂ r₂ : ℝ} {φ₁ φ₂ : ℂ → ℂ}
    {A : ℝ} (hA₁ : A ∈ Ioo (A₁ - r₁) (A₁ + r₁)) (hA₂ : A ∈ Ioo (A₂ - r₂) (A₂ + r₂))
    (hcoinc : φ₁ (A : ℂ) = φ₂ (A : ℂ)) (hnot : A ∉ isolatedCoincidences A₁ r₁ A₂ r₂ φ₁ φ₂) :
    φ₁ =ᶠ[𝓝 (A : ℂ)] φ₂ := by
  let L := max (A₁ - r₁) (A₂ - r₂)
  let R := min (A₁ + r₁) (A₂ + r₂)
  let M := (L + R) / 2
  let rad := (R - L) / 2
  have hA_LR : A ∈ Ioo L R := ⟨max_lt hA₁.1 hA₂.1, lt_min hA₁.2 hA₂.2⟩
  have hnot_ex : ¬ ∃ z ∈ Metric.ball (M : ℂ) rad, φ₁ z ≠ φ₂ z := fun hex =>
    hnot ⟨hex, hA_LR, hcoinc⟩
  push Not at hnot_ex
  have hA_ball : (A : ℂ) ∈ Metric.ball (M : ℂ) rad := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by dsimp only [M, rad]; linarith [hA_LR.2], by dsimp only [M, rad]; linarith [hA_LR.1]⟩
  exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hA_ball) hnot_ex

private lemma real_mem_ball_of_Ioo {A₀ r A : ℝ} (hA : A ∈ Ioo (A₀ - r) (A₀ + r)) :
    (A : ℂ) ∈ Metric.ball (A₀ : ℂ) r := by
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_lt_iff]
  exact ⟨by linarith [hA.2], by linarith [hA.1]⟩

/-- **Master Exclusion Package for `R08` (`D_exc_1 γ`, `R08` L93)**:
Produces a countable set `D_exc_1 γ ⊆ Ioi 0` outside which:
1. Every saddle branch has `deriv b.rTrace A ≠ 0` (exported for `R24`),
2. All trace-matched branch pairs at `(A, B)` share a single invertible analytic germ `B = φ(A)`,
   with `φ =ᶠ id` when `B = A` (exported for `Step3b2`),
3. Self trace matching on saddle periodic points implies equal period `n = m` (`R08` part 3). -/
theorem exists_D_exc_1 (γ : ℝ) (hγ : 1 < γ) :
    ∃ D_exc_1 : Set ℝ, D_exc_1.Countable ∧ D_exc_1 ⊆ Ioi 0 ∧
      (∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
        ∀ (b : SaddleBranch d) (A : ℝ), 0 < A → A ∉ D_exc_1 →
          A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r) → deriv b.rTrace A ≠ 0) ∧
      (∀ (A B : ℝ), 0 < A → A ∉ D_exc_1 → 0 < B →
        (∃ (d₁ d₂ : SineSchedule), (d₁ = .constant ∨ d₁ = .alternating γ) ∧
          (d₂ = .constant ∨ d₂ = .alternating γ) ∧
          ∃ (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂),
            A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) ∧ B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) ∧
            b₁.rTrace A = b₂.rTrace B) →
        ∃ (φ : ℂ → ℂ), AnalyticAt ℂ φ (A : ℂ) ∧ φ (A : ℂ) = (B : ℂ) ∧ deriv φ (A : ℂ) ≠ 0 ∧
          (B = A → φ =ᶠ[𝓝 (A : ℂ)] id) ∧
          ∀ (d₁ d₂ : SineSchedule), (d₁ = .constant ∨ d₁ = .alternating γ) →
            (d₂ = .constant ∨ d₂ = .alternating γ) →
            ∀ (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂),
              A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) → B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) →
              b₁.rTrace A = b₂.rTrace B →
              (fun z => b₂.cTrace (φ z)) =ᶠ[𝓝 (A : ℂ)] b₁.cTrace) ∧
      (∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
        ∀ (A : ℝ), 0 < A → A ∉ D_exc_1 →
          ∀ (z w : Fin d.period × RadianTorus) (n m : ℕ), 0 < n → 0 < m →
            (scheduleMap A d)^[n] z = z → (scheduleMap A d)^[m] w = w →
            2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace| →
            (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
            (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) w m).trace →
            n = m) := by
  choose 𝓑 h𝓑_cnt h𝓑_cov using fun tag : Bool => exists_countable_branchCover (schedOfBool γ tag)
  have : ∀ tag : Bool, Countable (𝓑 tag) := fun tag => Set.countable_coe_iff.mpr (h𝓑_cnt tag)
  choose 𝓖 h𝓖_cnt h𝓖_cov using
    fun (t₁ t₂ : Bool) (b₁ : 𝓑 t₁) (b₂ : 𝓑 t₂) => exists_countable_graphCover b₁.1 b₂.1
  have : ∀ (t₁ t₂ : Bool) (b₁ : 𝓑 t₁) (b₂ : 𝓑 t₂), Countable (𝓖 t₁ t₂ b₁ b₂) :=
    fun t₁ t₂ b₁ b₂ => Set.countable_coe_iff.mpr (h𝓖_cnt t₁ t₂ b₁ b₂)
  -- Critical points of each chart `b ∈ 𝓑 t`
  let Crit : ∀ (t : Bool), 𝓑 t → Set ℝ := fun t b =>
    { A : ℝ | A ∈ Ioo (b.1.A₀ - b.1.r) (b.1.A₀ + b.1.r) ∧ deriv b.1.rTrace A = 0 }
  have hCrit_cnt : ∀ (t : Bool) (b : 𝓑 t), (Crit t b).Countable := fun t b => by
    obtain ⟨A₁, hA₁_Ioo, hA₁_ne⟩ :=
      saddleBranch_rTrace_deriv_not_all_zero b.1 (schedOfBool_entry_ne_zero hγ t)
    have hcnt := countable_real_zeros_of_analyticOnNhd
      (f := deriv b.1.cTrace) (A₀ := b.1.A₀) (r := b.1.r)
      (fun z hz => (b.1.cTrace_analyticAt hz).deriv)
      ⟨(A₁ : ℂ), real_mem_ball_of_Ioo hA₁_Ioo,
        by rw [b.1.deriv_cTrace_ofReal hA₁_Ioo]; exact Complex.ofReal_ne_zero.mpr hA₁_ne⟩
    refine hcnt.mono fun A hA => ?_
    exact ⟨hA.1, by rw [b.1.deriv_cTrace_ofReal hA.1, hA.2, Complex.ofReal_zero]⟩
  -- Countable set of all critical values
  let CritVals : Set ℝ := ⋃ (t : Bool), ⋃ b : 𝓑 t, b.1.rTrace '' Crit t b
  have hCritVals_cnt : CritVals.Countable :=
    Set.countable_iUnion fun t => Set.countable_iUnion fun b => (hCrit_cnt t b).image _
  have : Countable CritVals := Set.countable_coe_iff.mpr hCritVals_cnt
  -- Preimages of critical values on each chart `b ∈ 𝓑 t`
  let PreCrit : ∀ (t : Bool), 𝓑 t → CritVals → Set ℝ := fun t b v =>
    { A : ℝ | A ∈ Ioo (b.1.A₀ - b.1.r) (b.1.A₀ + b.1.r) ∧ b.1.rTrace A = v.1 }
  have hPreCrit_cnt : ∀ (t : Bool) (b : 𝓑 t) (v : CritVals), (PreCrit t b v).Countable :=
    fun t b v => by
      have hne : ∃ z ∈ Metric.ball (b.1.A₀ : ℂ) b.1.r, b.1.cTrace z - (v.1 : ℂ) ≠ 0 := by
        by_contra hall; push Not at hall
        obtain ⟨A₁, hA₁_Ioo, hA₁_ne⟩ :=
          saddleBranch_rTrace_deriv_not_all_zero b.1 (schedOfBool_entry_ne_zero hγ t)
        have hev : b.1.cTrace =ᶠ[𝓝 (A₁ : ℂ)] fun _ => (v.1 : ℂ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (real_mem_ball_of_Ioo hA₁_Ioo))
            fun z hz => sub_eq_zero.mp (hall z hz)
        have hd0 : deriv b.1.cTrace (A₁ : ℂ) = 0 := by
          rw [hev.deriv_eq]; exact deriv_const (A₁ : ℂ) (v.1 : ℂ)
        rw [b.1.deriv_cTrace_ofReal hA₁_Ioo] at hd0
        exact hA₁_ne (Complex.ofReal_eq_zero.mp hd0)
      have hcnt := countable_real_zeros_of_analyticOnNhd
        (f := fun z => b.1.cTrace z - (v.1 : ℂ)) (A₀ := b.1.A₀) (r := b.1.r)
        (fun z hz => (b.1.cTrace_analyticAt hz).sub analyticAt_const) hne
      refine hcnt.mono fun A hA => ?_
      exact ⟨hA.1, by rw [b.1.cTrace_ofReal hA.1, hA.2, sub_self]⟩
  -- Countable index type of all trace graphs
  let GraphIdx := Σ (t₁ t₂ : Bool) (b₁ : 𝓑 t₁) (b₂ : 𝓑 t₂), 𝓖 t₁ t₂ b₁ b₂
  let gA₀ : GraphIdx → ℝ := fun idx => idx.2.2.2.2.1.A₀
  let gr : GraphIdx → ℝ := fun idx => idx.2.2.2.2.1.r
  let gφ : GraphIdx → ℂ → ℂ := fun idx => idx.2.2.2.2.1.φ
  have hg_an : ∀ idx : GraphIdx, AnalyticOnNhd ℂ (gφ idx) (Metric.ball (gA₀ idx : ℂ) (gr idx)) :=
    fun idx => idx.2.2.2.2.1.h_an
  let CoincPair : GraphIdx → GraphIdx → Set ℝ := fun i₁ i₂ =>
    isolatedCoincidences (gA₀ i₁) (gr i₁) (gA₀ i₂) (gr i₂) (gφ i₁) (gφ i₂)
  let CoincId : GraphIdx → Set ℝ := fun i =>
    isolatedCoincidences (gA₀ i) (gr i) (gA₀ i) (gr i) (gφ i) id
  let D_exc_1 : Set ℝ :=
    ((⋃ (t : Bool), ⋃ b : 𝓑 t, Crit t b) ∪
     (⋃ (t : Bool), ⋃ b : 𝓑 t, ⋃ v : CritVals, PreCrit t b v) ∪
     (⋃ i₁ : GraphIdx, ⋃ i₂ : GraphIdx, CoincPair i₁ i₂) ∪
     (⋃ i : GraphIdx, CoincId i)) ∩ Ioi 0
  have hD_cnt : D_exc_1.Countable := by
    refine (((((Set.countable_iUnion fun t => Set.countable_iUnion fun b => hCrit_cnt t b).union
      (Set.countable_iUnion fun t => Set.countable_iUnion fun b =>
        Set.countable_iUnion fun v => hPreCrit_cnt t b v)).union
      (Set.countable_iUnion fun i₁ => Set.countable_iUnion fun i₂ =>
        isolatedCoincidences_countable (hg_an i₁) (hg_an i₂))).union
      (Set.countable_iUnion fun i =>
        isolatedCoincidences_countable (hg_an i) (fun _ _ => analyticAt_id)))).mono
      Set.inter_subset_left
  -- Helper: cover any `SaddleBranch (schedOfBool γ t)` at `A > 0` by a chart in `𝓑 t`
  have hcover_branch : ∀ (t : Bool) (b : SaddleBranch (schedOfBool γ t)) (A : ℝ),
      0 < A → A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r) →
      ∃ b' : 𝓑 t, A ∈ Ioo (b'.1.A₀ - b'.1.r) (b'.1.A₀ + b'.1.r) ∧
        b'.1.rTrace =ᶠ[𝓝 A] b.rTrace ∧ b'.1.cTrace =ᶠ[𝓝 (A : ℂ)] b.cTrace :=
    fun t b A hA hA_Ioo => by
      obtain ⟨b', hb'_mem, hb'_i, hb'_n, hb'_kq, hb'_kp, hA_b', hz_b'⟩ :=
        h𝓑_cov t A hA b.i₀ (b.zR A) b.n b.hn b.hper_dvd b.k_q b.k_p
          (b.h_per_real hA_Ioo) (b.h_hyp A hA_Ioo)
      have ⟨_, hr_ev, hc_ev⟩ :=
        saddleBranch_eq_eventually_of_eq_at b' b hA hb'_i hb'_n hb'_kq hb'_kp hA_b' hA_Ioo hz_b'
      exact ⟨⟨b', hb'_mem⟩, hA_b', hr_ev, hc_ev⟩
  -- Helper (1): nonzero derivative for any `SaddleBranch (schedOfBool γ t)` over `A ∈ Ioi 0 \ D_exc_1`
  have hderiv_ne : ∀ (t : Bool) (b : SaddleBranch (schedOfBool γ t)) (A : ℝ),
      0 < A → A ∉ D_exc_1 → A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r) → deriv b.rTrace A ≠ 0 :=
    fun t b A hA hnot hA_Ioo h0 => by
      obtain ⟨b', hA_b', hr_ev, _⟩ := hcover_branch t b A hA hA_Ioo
      have hd' : deriv b'.1.rTrace A = 0 := by rw [hr_ev.deriv_eq]; exact h0
      exact hnot ⟨Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨b', hA_b', hd'⟩⟩))), hA⟩
  -- Helper: get a graph index for any matched pair `(b₁, b₂)` at `(A, B)` with `A ∈ Ioi 0 \ D_exc_1`, `B > 0`
  have hmatch_graph : ∀ (t₁ t₂ : Bool) (b₁ : SaddleBranch (schedOfBool γ t₁))
      (b₂ : SaddleBranch (schedOfBool γ t₂)) (A B : ℝ),
      0 < A → A ∉ D_exc_1 → 0 < B →
      A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) → B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) →
      b₁.rTrace A = b₂.rTrace B →
      ∃ idx : GraphIdx,
        A ∈ Ioo (gA₀ idx - gr idx) (gA₀ idx + gr idx) ∧
        gφ idx (A : ℂ) = (B : ℂ) ∧
        deriv (gφ idx) (A : ℂ) ≠ 0 ∧
        (fun z => b₂.cTrace (gφ idx z)) =ᶠ[𝓝 (A : ℂ)] b₁.cTrace :=
    fun t₁ t₂ b₁ b₂ A B hA hnot hB hA₁ hB₂ hmatch => by
      obtain ⟨b₁', hA₁', hr₁_ev, hc₁_ev⟩ := hcover_branch t₁ b₁ A hA hA₁
      obtain ⟨b₂', hB₂', hr₂_ev, hc₂_ev⟩ := hcover_branch t₂ b₂ B hB hB₂
      have hm' : b₁'.1.rTrace A = b₂'.1.rTrace B := by
        rw [hr₁_ev.eq_of_nhds, hr₂_ev.eq_of_nhds]; exact hmatch
      have hd₁' : deriv b₁'.1.rTrace A ≠ 0 := hderiv_ne t₁ b₁'.1 A hA hnot hA₁'
      have hd₂' : deriv b₂'.1.rTrace B ≠ 0 := fun h0 => by
        have hv_mem : b₁'.1.rTrace A ∈ CritVals :=
          mem_iUnion.mpr ⟨t₂, mem_iUnion.mpr ⟨b₂', B, ⟨hB₂', h0⟩, hm'.symm⟩⟩
        exact hnot ⟨Or.inl (Or.inl (Or.inr
          (mem_iUnion.mpr ⟨t₁, mem_iUnion.mpr ⟨b₁', mem_iUnion.mpr ⟨⟨_, hv_mem⟩, hA₁', rfl⟩⟩⟩))), hA⟩
      obtain ⟨g, hg_mem, hA_g, hφ_AB⟩ := h𝓖_cov t₁ t₂ b₁' b₂' A hA₁' B hB₂' hm' hd₁' hd₂'
      let idx : GraphIdx := ⟨t₁, t₂, b₁', b₂', ⟨g, hg_mem⟩⟩
      have hA_gball : (A : ℂ) ∈ Metric.ball (g.A₀ : ℂ) g.r := real_mem_ball_of_Ioo hA_g
      have hcomp_ev : (fun z => b₂.cTrace (g.φ z)) =ᶠ[𝓝 (A : ℂ)] b₁.cTrace := by
        have h1 : (fun z => b₂.cTrace (g.φ z)) =ᶠ[𝓝 (A : ℂ)] (fun z => b₂'.1.cTrace (g.φ z)) := by
          have hcont : ContinuousAt g.φ (A : ℂ) := (g.h_an (A : ℂ) hA_gball).continuousAt
          have hpre := hcont.preimage_mem_nhds (by rw [hφ_AB]; exact hc₂_ev)
          filter_upwards [hpre] with z hz; exact hz.symm
        have h2 : (fun z => b₂'.1.cTrace (g.φ z)) =ᶠ[𝓝 (A : ℂ)] b₁'.1.cTrace :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hA_gball) fun z hz => g.h_match z hz
        exact (h1.trans h2).trans hc₁_ev
      exact ⟨idx, hA_g, hφ_AB, g.h_deriv (A : ℂ) hA_gball, hcomp_ev⟩
  -- Assemble all 3 conclusions
  refine ⟨D_exc_1, hD_cnt, Set.inter_subset_right, ?_, ?_, ?_⟩
  · intro d hd b A hA hnot hA_Ioo
    obtain ⟨t, rfl⟩ := exists_bool_schedOfBool hd
    exact hderiv_ne t b A hA hnot hA_Ioo
  · intro A B hA hnot hB ⟨d₁, d₂, hd₁, hd₂, b₁, b₂, hA₁, hB₂, hmatch⟩
    obtain ⟨t₁, rfl⟩ := exists_bool_schedOfBool hd₁
    obtain ⟨t₂, rfl⟩ := exists_bool_schedOfBool hd₂
    obtain ⟨idx₀, hA₀_g, hφ₀_AB, hdφ₀, _⟩ := hmatch_graph t₁ t₂ b₁ b₂ A B hA hnot hB hA₁ hB₂ hmatch
    refine ⟨gφ idx₀, hg_an idx₀ (A : ℂ) (real_mem_ball_of_Ioo hA₀_g), hφ₀_AB, hdφ₀, ?_, ?_⟩
    · intro hBA
      have hnot_id : A ∉ CoincId idx₀ := fun h =>
        hnot ⟨Or.inr (mem_iUnion.mpr ⟨idx₀, h⟩), hA⟩
      exact eq_eventually_of_not_mem_isolatedCoincidences hA₀_g hA₀_g
        (by rw [hφ₀_AB, hBA]; rfl) hnot_id
    · intro d₁' d₂' hd₁' hd₂' b₁' b₂' hA₁' hB₂' hmatch'
      obtain ⟨t₁', rfl⟩ := exists_bool_schedOfBool hd₁'
      obtain ⟨t₂', rfl⟩ := exists_bool_schedOfBool hd₂'
      obtain ⟨idx₁, hA₁_g, hφ₁_AB, _, hcomp₁⟩ :=
        hmatch_graph t₁' t₂' b₁' b₂' A B hA hnot hB hA₁' hB₂' hmatch'
      have hnot_pair : A ∉ CoincPair idx₀ idx₁ := fun h =>
        hnot ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨idx₀, mem_iUnion.mpr ⟨idx₁, h⟩⟩)), hA⟩
      have hφ_eq : gφ idx₀ =ᶠ[𝓝 (A : ℂ)] gφ idx₁ :=
        eq_eventually_of_not_mem_isolatedCoincidences hA₀_g hA₁_g (hφ₀_AB.trans hφ₁_AB.symm) hnot_pair
      filter_upwards [hφ_eq, hcomp₁] with z hz hcz
      rw [hz]; exact hcz
  · intro d hd A hA hnot z w n m hn hm hz_per hw_per hhyp htr_eq
    obtain ⟨t, rfl⟩ := exists_bool_schedOfBool hd
    obtain ⟨q₁, hq₁⟩ := Quotient.exists_rep z.2.1
    obtain ⟨p₁, hp₁⟩ := Quotient.exists_rep z.2.2
    obtain ⟨q₂, hq₂⟩ := Quotient.exists_rep w.2.1
    obtain ⟨p₂, hp₂⟩ := Quotient.exists_rep w.2.2
    have hzl₁ : radianLiftProj (q₁, p₁) = z.2 := Prod.ext hq₁ hp₁
    have hzl₂ : radianLiftProj (q₂, p₂) = w.2 := Prod.ext hq₂ hp₂
    obtain ⟨hdvd₁, kq₁, kp₁, hper₁, hder₁⟩ := exists_saddleLift_of_periodic A _ z (q₁, p₁) hzl₁ n hz_per
    obtain ⟨hdvd₂, kq₂, kp₂, hper₂, hder₂⟩ := exists_saddleLift_of_periodic A _ w (q₂, p₂) hzl₂ m hw_per
    have hhyp₁ : 2 < |(scheduleLiftDerivIter A (schedOfBool γ t) z.1.val n (q₁, p₁)).trace| := by
      rw [hder₁]; exact hhyp
    have hhyp₂ : 2 < |(scheduleLiftDerivIter A (schedOfBool γ t) w.1.val m (q₂, p₂)).trace| := by
      rw [hder₂, ← htr_eq]; exact hhyp
    obtain ⟨b₁, hb₁_A, hb₁_i, hb₁_n, _, _, hb₁_z⟩ :=
      exists_holomorphic_saddle_branch _ A hA z.1 (q₁, p₁) n hn hdvd₁ kq₁ kp₁ hper₁ hhyp₁
    obtain ⟨b₂, hb₂_A, hb₂_i, hb₂_n, _, _, hb₂_z⟩ :=
      exists_holomorphic_saddle_branch _ A hA w.1 (q₂, p₂) m hm hdvd₂ kq₂ kp₂ hper₂ hhyp₂
    have hA_b₁ : A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) := by
      rw [hb₁_A]; exact ⟨by linarith [b₁.hr], by linarith [b₁.hr]⟩
    have hA_b₂ : A ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) := by
      rw [hb₂_A]; exact ⟨by linarith [b₂.hr], by linarith [b₂.hr]⟩
    have hm_rtr : b₁.rTrace A = b₂.rTrace A := by
      simp only [SaddleBranch.rTrace, hb₁_i, hb₁_n, hb₁_z, hb₂_i, hb₂_n, hb₂_z, hder₁, hder₂]
      exact htr_eq
    obtain ⟨idx, hA_g, hφ_AA, _, hcomp⟩ :=
      hmatch_graph t t b₁ b₂ A A hA hnot hA hA_b₁ hA_b₂ hm_rtr
    have hnot_id : A ∉ CoincId idx := fun h => hnot ⟨Or.inr (mem_iUnion.mpr ⟨idx, h⟩), hA⟩
    have hφ_id : gφ idx =ᶠ[𝓝 (A : ℂ)] id :=
      eq_eventually_of_not_mem_isolatedCoincidences hA_g hA_g hφ_AA hnot_id
    have hc_eq : b₁.cTrace =ᶠ[𝓝 (b₁.A₀ : ℂ)] fun u => (1 : ℂ) * b₂.cTrace u := by
      rw [hb₁_A]
      filter_upwards [hcomp, hφ_id] with u hu hiu
      rw [one_mul, ← hu, hiu]; rfl
    have hper_eq := saddleBranch_same_scale_period_eq b₁ b₂
      (schedOfBool_entry_ne_zero hγ t) (schedOfBool_entry_ne_zero hγ t)
      (hb₁_A.trans hb₂_A.symm) one_ne_zero hc_eq
    rw [← hb₁_n, ← hb₂_n]; exact hper_eq

end ExclusionSetD1

end SmallParameterStandardMap.Rigidity.R08
