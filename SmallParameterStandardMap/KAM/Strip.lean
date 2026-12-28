module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic

@[expose] public section

/-!
# Complex Horizontal Strips, Periodic Holomorphic Functions, and Cauchy Bounds

Port and 1D specialization of `KAM.complexStrip`, `KAM.Strip.Cauchy`,
`KAM.Strip.Periodic`, `KAM.Strip.Limits`, and `KAM.Apost.Limit` from
`scottnarmstrong/KAM-dev` (commit `b6af80d73f92877f6320683c2a85987b5d765b6b`, Apache-2.0).

Used in `R02` Section 6 ("Trapping by analytic graphs"),
`R06` (Cauchy estimates on complex balls), and `R08`–`R09` (uniform limits of
analytic maps and derivatives).
-/

open Set Filter Metric Topology

namespace SmallParameterStandardMap.KAM

/-! ### Complex horizontal strips -/

/-- The 1D open complex horizontal strip `{z ∈ ℂ | |Im z| < r}`. -/
def strip (r : ℝ) : Set ℂ :=
  {z : ℂ | |z.im| < r}

lemma mem_strip {r : ℝ} {z : ℂ} : z ∈ strip r ↔ |z.im| < r := Iff.rfl

lemma isOpen_strip (r : ℝ) : IsOpen (strip r) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

lemma strip_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : strip r₁ ⊆ strip r₂ :=
  fun _ hz => lt_of_lt_of_le hz h

lemma strip_nonempty {r : ℝ} (hr : 0 < r) : (strip r).Nonempty :=
  ⟨0, by simp [strip, hr]⟩

lemma ofReal_mem_strip {r : ℝ} (hr : 0 < r) (x : ℝ) : (x : ℂ) ∈ strip r := by
  simpa [strip] using hr

lemma add_ofReal_mem_strip {r : ℝ} {z : ℂ} (hz : z ∈ strip r) (x : ℝ) :
    z + (x : ℂ) ∈ strip r := by
  simpa [strip] using hz

lemma add_int_mem_strip {r : ℝ} {z : ℂ} (hz : z ∈ strip r) (m : ℤ) :
    z + (m : ℂ) ∈ strip r := by
  simpa [strip] using hz

lemma add_one_mem_strip {r : ℝ} {z : ℂ} (hz : z ∈ strip r) :
    z + 1 ∈ strip r := by
  simpa [strip] using hz

lemma convex_strip (r : ℝ) : Convex ℝ (strip r) := by
  intro z hz w hw a b ha hb hab
  rw [mem_strip] at hz hw ⊢
  have him : (a • z + b • w).im = a * z.im + b * w.im := by
    simp [Complex.real_smul]
  rw [him]
  calc |a * z.im + b * w.im|
      ≤ |a * z.im| + |b * w.im| := abs_add_le _ _
    _ = a * |z.im| + b * |w.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | hap
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · have h1 : a * |z.im| < a * r := mul_lt_mul_of_pos_left hz hap
          have h2 : b * |w.im| ≤ b * r := mul_le_mul_of_nonneg_left hw.le hb
          linarith
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Every closed disk of radius `δ` centered in `strip (r - δ)` lies inside `strip r`. -/
lemma closedBall_subset_strip {r δ : ℝ} {z : ℂ} (hz : z ∈ strip (r - δ)) :
    closedBall z δ ⊆ strip r := by
  intro w hw
  have hwδ : ‖w - z‖ ≤ δ := by simpa only [mem_closedBall, dist_eq_norm] using hw
  have him : |(w - z).im| ≤ δ := (Complex.abs_im_le_norm _).trans hwδ
  rw [mem_strip] at hz ⊢
  calc |w.im| = |(w - z).im + z.im| := by simp
    _ ≤ |(w - z).im| + |z.im| := abs_add_le _ _
    _ < δ + (r - δ) := add_lt_add_of_le_of_lt him hz
    _ = r := by ring

/-! ### Periodicity, boundedness, strip-holomorphic functions, and sup norm -/

variable {F : Type*}

/-- `1`-periodicity on `strip r`. -/
def StripPeriodic (f : ℂ → F) (r : ℝ) : Prop :=
  ∀ z ∈ strip r, f (z + 1) = f z

lemma StripPeriodic.mono {f : ℂ → F} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (hp : StripPeriodic f r₂) :
    StripPeriodic f r₁ :=
  fun z hz => hp z (strip_mono h hz)

lemma StripPeriodic.add_int {f : ℂ → F} {r : ℝ} (hp : StripPeriodic f r) (m : ℤ)
    {z : ℂ} (hz : z ∈ strip r) : f (z + (m : ℂ)) = f z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := hp (z + (k : ℂ)) (add_int_mem_strip hz k)
    have heq : z + (((k : ℤ) + 1 : ℤ) : ℂ) = (z + (k : ℂ)) + 1 := by push_cast; ring
    change f (z + (((k : ℤ) + 1 : ℤ) : ℂ)) = f z
    rw [heq, h1]
    exact ih
  | pred k ih =>
    have h1 := hp (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)) (add_int_mem_strip hz _)
    have heq : (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [heq] at h1
    change f (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)) = f z
    rw [← h1]
    exact ih

lemma StripPeriodic.comp_add_real {f : ℂ → F} {r : ℝ} (hp : StripPeriodic f r) (α : ℝ) :
    StripPeriodic (fun z => f (z + (α : ℂ))) r := by
  intro z hz
  dsimp only
  have : z + 1 + (α : ℂ) = (z + (α : ℂ)) + 1 := by ring
  rw [this]
  exact hp (z + (α : ℂ)) (add_ofReal_mem_strip hz α)

/-- Boundedness on `strip r`. -/
def StripBounded [NormedAddCommGroup F] (f : ℂ → F) (r : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ strip r, ‖f z‖ ≤ M

lemma StripBounded.mono [NormedAddCommGroup F] {f : ℂ → F} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂)
    (hb : StripBounded f r₂) : StripBounded f r₁ :=
  let ⟨M, hM, hbound⟩ := hb
  ⟨M, hM, fun z hz => hbound z (strip_mono h hz)⟩

lemma StripBounded.bddAbove_image [NormedAddCommGroup F] {f : ℂ → F} {r : ℝ}
    (hb : StripBounded f r) : BddAbove ((fun z => ‖f z‖) '' strip r) := by
  obtain ⟨M, -, hbound⟩ := hb
  exact ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hbound z hz⟩

/-- Sup norm `‖f‖_r = sup_{|Im z| < r} ‖f(z)‖` on the horizontal strip `strip r`. -/
noncomputable def stripSupNorm [NormedAddCommGroup F] (f : ℂ → F) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' strip r)

lemma stripSupNorm_nonneg [NormedAddCommGroup F] {f : ℂ → F} {r : ℝ} (hr : 0 < r)
    (hb : StripBounded f r) : 0 ≤ stripSupNorm f r := by
  exact le_trans (norm_nonneg (f 0))
    (le_csSup hb.bddAbove_image ⟨0, by simp [strip, hr], rfl⟩)

lemma norm_le_stripSupNorm [NormedAddCommGroup F] {f : ℂ → F} {r : ℝ}
    (hb : StripBounded f r) {z : ℂ} (hz : z ∈ strip r) :
    ‖f z‖ ≤ stripSupNorm f r :=
  le_csSup hb.bddAbove_image ⟨z, hz, rfl⟩

lemma stripSupNorm_le [NormedAddCommGroup F] {f : ℂ → F} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ strip r, ‖f z‖ ≤ M) : stripSupNorm f r ≤ M := by
  refine csSup_le ((strip_nonempty hr).image _) ?_
  rintro _ ⟨_, hz, rfl⟩
  exact hM _ hz

lemma stripSupNorm_mono [NormedAddCommGroup F] {f : ℂ → F} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h : r₁ ≤ r₂) (hb : StripBounded f r₂) :
    stripSupNorm f r₁ ≤ stripSupNorm f r₂ :=
  stripSupNorm_le hr₁ fun _ hz => norm_le_stripSupNorm hb (strip_mono h hz)

lemma stripSupNorm_zero [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r) :
    stripSupNorm (fun _ : ℂ => (0 : F)) r = 0 := by
  apply le_antisymm
  · exact stripSupNorm_le hr fun _ _ => by simp
  · exact stripSupNorm_nonneg hr ⟨0, le_rfl, fun _ _ => by simp⟩

lemma stripSupNorm_const [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r) (c : F) :
    stripSupNorm (fun _ : ℂ => c) r = ‖c‖ := by
  apply le_antisymm
  · exact stripSupNorm_le hr fun _ _ => le_rfl
  · exact norm_le_stripSupNorm ⟨‖c‖, norm_nonneg c, fun _ _ => le_rfl⟩
      (z := 0) (by simp [strip, hr])

lemma stripSupNorm_add_le [NormedAddCommGroup F] {f g : ℂ → F} {r : ℝ} (hr : 0 < r)
    (hf : StripBounded f r) (hg : StripBounded g r) :
    stripSupNorm (fun z => f z + g z) r ≤ stripSupNorm f r + stripSupNorm g r :=
  stripSupNorm_le hr fun _ hz =>
    (norm_add_le _ _).trans (add_le_add (norm_le_stripSupNorm hf hz) (norm_le_stripSupNorm hg hz))

lemma stripSupNorm_sub_le [NormedAddCommGroup F] {f g : ℂ → F} {r : ℝ} (hr : 0 < r)
    (hf : StripBounded f r) (hg : StripBounded g r) :
    stripSupNorm (fun z => f z - g z) r ≤ stripSupNorm f r + stripSupNorm g r :=
  stripSupNorm_le hr fun _ hz =>
    (norm_sub_le _ _).trans (add_le_add (norm_le_stripSupNorm hf hz) (norm_le_stripSupNorm hg hz))

lemma stripSupNorm_smul_le [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F} {r : ℝ}
    (hr : 0 < r) (c : ℂ) (hf : StripBounded f r) :
    stripSupNorm (fun z => c • f z) r ≤ ‖c‖ * stripSupNorm f r :=
  stripSupNorm_le hr fun z hz => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_le_stripSupNorm hf hz) (norm_nonneg c)

lemma stripSupNorm_mul_le {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : StripBounded f r) (hg : StripBounded g r) :
    stripSupNorm (fun z => f z * g z) r ≤ stripSupNorm f r * stripSupNorm g r :=
  stripSupNorm_le hr fun z hz => by
    rw [norm_mul]
    exact mul_le_mul (norm_le_stripSupNorm hf hz) (norm_le_stripSupNorm hg hz)
      (norm_nonneg _) (stripSupNorm_nonneg hr hf)

lemma stripSupNorm_comp_add_real {f : ℂ → F} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r)
    (α : ℝ) (hf : StripBounded f r) :
    stripSupNorm (fun z => f (z + (α : ℂ))) r = stripSupNorm f r := by
  have hb : StripBounded (fun z => f (z + (α : ℂ))) r := by
    obtain ⟨M, hM, h⟩ := hf
    exact ⟨M, hM, fun z hz => h _ (add_ofReal_mem_strip hz α)⟩
  apply le_antisymm
  · exact stripSupNorm_le hr fun z hz => norm_le_stripSupNorm hf (add_ofReal_mem_strip hz α)
  · refine stripSupNorm_le hr fun z hz => ?_
    have hz' : z - (α : ℂ) ∈ strip r := by simpa [strip] using hz
    have h := norm_le_stripSupNorm hb hz'
    simpa [sub_add_cancel] using h

/-- Bounded `1`-periodic holomorphic functions on `strip r`. -/
structure StripHolomorphic [NormedAddCommGroup F] [NormedSpace ℂ F] (f : ℂ → F) (r : ℝ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (strip r)
  periodic : StripPeriodic f r
  bounded : StripBounded f r

namespace StripHolomorphic

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma mono {f : ℂ → F} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (hf : StripHolomorphic f r₂) :
    StripHolomorphic f r₁ :=
  ⟨hf.differentiableOn.mono (strip_mono h), hf.periodic.mono h, hf.bounded.mono h⟩

lemma const (r : ℝ) (c : F) : StripHolomorphic (fun _ => c) r :=
  ⟨differentiableOn_const c, fun _ _ => rfl, ⟨‖c‖, norm_nonneg c, fun _ _ => le_rfl⟩⟩

lemma zero (r : ℝ) : StripHolomorphic (fun _ : ℂ => (0 : F)) r :=
  const r 0

lemma add {f g : ℂ → F} {r : ℝ} (hf : StripHolomorphic f r) (hg : StripHolomorphic g r) :
    StripHolomorphic (fun z => f z + g z) r := by
  refine ⟨hf.differentiableOn.add hg.differentiableOn,
    fun z hz => by simp [hf.periodic z hz, hg.periodic z hz], ?_⟩
  obtain ⟨Mf, hMf, hfb⟩ := hf.bounded
  obtain ⟨Mg, hMg, hgb⟩ := hg.bounded
  exact ⟨Mf + Mg, add_nonneg hMf hMg, fun z hz => (norm_add_le _ _).trans (add_le_add (hfb z hz) (hgb z hz))⟩

lemma neg {f : ℂ → F} {r : ℝ} (hf : StripHolomorphic f r) :
    StripHolomorphic (fun z => -f z) r := by
  refine ⟨hf.differentiableOn.neg, fun z hz => by simp [hf.periodic z hz], ?_⟩
  obtain ⟨M, hM, hb⟩ := hf.bounded
  exact ⟨M, hM, fun z hz => by simpa using hb z hz⟩

lemma sub {f g : ℂ → F} {r : ℝ} (hf : StripHolomorphic f r) (hg : StripHolomorphic g r) :
    StripHolomorphic (fun z => f z - g z) r := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul {f : ℂ → F} {r : ℝ} (c : ℂ) (hf : StripHolomorphic f r) :
    StripHolomorphic (fun z => c • f z) r := by
  refine ⟨hf.differentiableOn.const_smul c, fun z hz => by simp [hf.periodic z hz], ?_⟩
  obtain ⟨M, hM, hb⟩ := hf.bounded
  exact ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM,
    fun z hz => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg c)⟩

lemma mul {f g : ℂ → ℂ} {r : ℝ} (hf : StripHolomorphic f r) (hg : StripHolomorphic g r) :
    StripHolomorphic (fun z => f z * g z) r := by
  refine ⟨hf.differentiableOn.mul hg.differentiableOn,
    fun z hz => by simp [hf.periodic z hz, hg.periodic z hz], ?_⟩
  obtain ⟨Mf, hMf, hfb⟩ := hf.bounded
  obtain ⟨Mg, hMg, hgb⟩ := hg.bounded
  exact ⟨Mf * Mg, mul_nonneg hMf hMg,
    fun z hz => by rw [norm_mul]; exact mul_le_mul (hfb z hz) (hgb z hz) (norm_nonneg _) hMf⟩

lemma comp_add_real {f : ℂ → F} {r : ℝ} (α : ℝ) (hf : StripHolomorphic f r) :
    StripHolomorphic (fun z => f (z + (α : ℂ))) r := by
  refine ⟨hf.differentiableOn.comp (differentiable_id.add_const (α : ℂ)).differentiableOn
      (fun z hz => add_ofReal_mem_strip hz α),
    hf.periodic.comp_add_real α, ?_⟩
  obtain ⟨M, hM, hb⟩ := hf.bounded
  exact ⟨M, hM, fun z hz => hb _ (add_ofReal_mem_strip hz α)⟩

lemma continuousOn_real {f : ℂ → F} {r : ℝ} (hr : 0 < r) (hf : StripHolomorphic f r) :
    Continuous (fun x : ℝ => f x) :=
  hf.differentiableOn.continuousOn.comp_continuous Complex.continuous_ofReal
    (ofReal_mem_strip hr)

end StripHolomorphic

/-! ### Cauchy derivative estimates on closed balls and shrunken strips -/

/-- Cauchy's first-derivative estimate on a closed complex disk. -/
theorem norm_deriv_le_of_closedBall [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set ℂ} {f : ℂ → F} (hf : DifferentiableOn ℂ f U)
    {z : ℂ} {δ A : ℝ} (hδ : 0 < δ) (hz : closedBall z δ ⊆ U)
    (hA : ∀ w ∈ closedBall z δ, ‖f w‖ ≤ A) :
    ‖deriv f z‖ ≤ A / δ :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    ((hf.mono hz).diffContOnCl_ball Subset.rfl)
    (fun w hw => hA w (sphere_subset_closedBall hw))

/-- Cauchy's `j`-th derivative estimate on a closed complex disk. -/
theorem norm_iteratedDeriv_le_of_closedBall [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {U : Set ℂ} {f : ℂ → F} (hf : DifferentiableOn ℂ f U)
    {z : ℂ} {δ A : ℝ} (hδ : 0 < δ) (hz : closedBall z δ ⊆ U)
    (hA : ∀ w ∈ closedBall z δ, ‖f w‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f z‖ ≤ j.factorial * A / δ ^ j :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hδ
    ((hf.mono hz).diffContOnCl_ball Subset.rfl)
    (fun w hw => hA w (sphere_subset_closedBall hw))

/-- Cauchy's first-derivative estimate on the shrunken strip `strip (r - δ)`. -/
theorem norm_deriv_le_of_strip [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {r δ A : ℝ} (hf : DifferentiableOn ℂ f (strip r))
    (hA : ∀ w ∈ strip r, ‖f w‖ ≤ A) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ strip (r - δ)) :
    ‖deriv f z‖ ≤ A / δ :=
  norm_deriv_le_of_closedBall hf hδ (closedBall_subset_strip hz)
    (fun w hw => hA w (closedBall_subset_strip hz hw))

/-- Cauchy's `j`-th derivative estimate on the shrunken strip `strip (r - δ)`. -/
theorem norm_iteratedDeriv_le_of_strip [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {r δ A : ℝ} (hf : DifferentiableOn ℂ f (strip r))
    (hA : ∀ w ∈ strip r, ‖f w‖ ≤ A) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ strip (r - δ)) (j : ℕ) :
    ‖iteratedDeriv j f z‖ ≤ j.factorial * A / δ ^ j :=
  norm_iteratedDeriv_le_of_closedBall hf hδ (closedBall_subset_strip hz)
    (fun w hw => hA w (closedBall_subset_strip hz hw)) j

lemma deriv_stripPeriodic [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {r : ℝ} (hp : StripPeriodic f r) :
    StripPeriodic (deriv f) r := by
  intro z hz
  have h1 : (fun w => f (w + 1)) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem ((isOpen_strip r).mem_nhds hz) hp
  have h2 : deriv (fun w => f (w + 1)) z = deriv f z := h1.deriv_eq
  have h3 : deriv (fun w => f (w + 1)) z = deriv f (z + 1) := by
    simpa using deriv_comp_add_const f (1 : ℂ) z
  exact h3.symm.trans h2

/-- The derivative of a `StripHolomorphic` function on `strip r` is `StripHolomorphic`
on any strictly narrower strip `strip (r - δ)`. -/
lemma StripHolomorphic.deriv_strip [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hf : StripHolomorphic f r) :
    StripHolomorphic (deriv f) (r - δ) := by
  have hd_sub : DifferentiableOn ℂ (deriv f) (strip r) :=
    (hf.differentiableOn.analyticOnNhd (isOpen_strip r)).deriv.differentiableOn
  refine ⟨hd_sub.mono (strip_mono (by linarith)),
    (deriv_stripPeriodic hf.periodic).mono (by linarith), ?_⟩
  refine ⟨stripSupNorm f r / δ, div_nonneg (stripSupNorm_nonneg hr hf.bounded) hδ.le,
    fun z hz => norm_deriv_le_of_strip hf.differentiableOn
      (fun w hw => norm_le_stripSupNorm hf.bounded hw) hδ hz⟩

/-- Strip sup-norm Cauchy estimate: `‖f'‖_{r - δ} ≤ ‖f‖_r / δ`. -/
theorem stripSupNorm_deriv_le [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hf : StripHolomorphic f r) :
    stripSupNorm (deriv f) (r - δ) ≤ stripSupNorm f r / δ :=
  stripSupNorm_le (by linarith) fun _ hz =>
    norm_deriv_le_of_strip hf.differentiableOn
      (fun w hw => norm_le_stripSupNorm hf.bounded hw) hδ hz

/-- Strip sup-norm higher-order Cauchy estimate: `‖f^{(j)}‖_{r - δ} ≤ j! ‖f‖_r / δ^j`. -/
theorem stripSupNorm_iteratedDeriv_le [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hf : StripHolomorphic f r) (j : ℕ) :
    stripSupNorm (iteratedDeriv j f) (r - δ) ≤ j.factorial * stripSupNorm f r / δ ^ j :=
  stripSupNorm_le (by linarith) fun _ hz =>
    norm_iteratedDeriv_le_of_strip hf.differentiableOn
      (fun w hw => norm_le_stripSupNorm hf.bounded hw) hδ hz j

/-! ### Mean value increment bound and uniform-limit holomorphy -/

/-- Mean value increment bound on a convex horizontal strip. -/
theorem norm_sub_le_of_strip [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {r A : ℝ} (hf : DifferentiableOn ℂ f (strip r))
    (hA : ∀ x ∈ strip r, ‖deriv f x‖ ≤ A) {z w : ℂ} (hz : z ∈ strip r) (hw : w ∈ strip r) :
    ‖f w - f z‖ ≤ A * ‖w - z‖ := by
  refine (convex_strip r).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hf.differentiableAt ((isOpen_strip r).mem_nhds hx)) hA hz hw

/-- If holomorphic maps `f_s` on an open set `U` converge pointwise to `g` and their
derivatives converge uniformly on `U` to `Λ`, then `g` is holomorphic on `U` with `g' = Λ`. -/
theorem differentiableOn_of_tendstoUniformlyOn_deriv
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → F} {g Λ : ℂ → F}
    (hf : ∀ s, DifferentiableOn ℂ (f s) U)
    (hpt : ∀ z ∈ U, Tendsto (fun s => f s z) atTop (𝓝 (g z)))
    (hder : TendstoUniformlyOn (fun s z => deriv (f s) z) Λ atTop U) :
    DifferentiableOn ℂ g U ∧ ∀ z ∈ U, deriv g z = Λ z := by
  have hd : ∀ z ∈ U, HasDerivAt g (Λ z) z := fun z hz =>
    hasDerivAt_of_tendstoUniformlyOn hU hder
      (Eventually.of_forall fun s y hy => ((hf s).differentiableAt (hU.mem_nhds hy)).hasDerivAt)
      hpt hz
  exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
    fun z hz => (hd z hz).deriv⟩

/-- Telescoping uniform convergence (adapted from `KAM.Apost.tendstoUniformlyOn_telescope`). -/
theorem tendstoUniformlyOn_telescope {α : Type*}
    [NormedAddCommGroup F] [CompleteSpace F]
    {f : ℕ → α → F} {S : Set α} {u : ℕ → ℝ}
    (hu : Summable u) (hf : ∀ s, ∀ x ∈ S, ‖f (s + 1) x - f s x‖ ≤ u s) :
    TendstoUniformlyOn f (fun x => f 0 x + ∑' j, (f (j + 1) x - f j x)) atTop S := by
  have h := tendstoUniformlyOn_tsum_nat (f := fun j x => f (j + 1) x - f j x) hu hf
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with N hN x hx
  have hsum : f N x = f 0 x + ∑ j ∈ Finset.range N, (f (j + 1) x - f j x) := by
    rw [Finset.sum_range_sub (fun j => f j x) N]
    abel
  rw [hsum, dist_add_left]
  exact hN x hx

/-- Bound on the telescoping series remainder. -/
theorem norm_telescope_le {α : Type*} [NormedAddCommGroup F]
    {f : ℕ → α → F} {S : Set α} {u : ℕ → ℝ}
    (hu : Summable u) (hf : ∀ s, ∀ x ∈ S, ‖f (s + 1) x - f s x‖ ≤ u s)
    {x : α} (hx : x ∈ S) :
    ‖∑' j, (f (j + 1) x - f j x)‖ ≤ ∑' j, u j :=
  tsum_of_norm_bounded hu.hasSum fun j => hf j x hx

/-- Real-valuedness on the real axis. -/
def IsRealOnReals (f : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, (f x).im = 0

lemma IsRealOnReals.of_tendsto {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ s, IsRealOnReals (f s))
    (hpt : ∀ x : ℝ, Tendsto (fun s => f s x) atTop (𝓝 (g x))) :
    IsRealOnReals g := by
  intro x
  have him : Tendsto (fun s => (f s x).im) atTop (𝓝 (g x).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (hpt x)
  have hzero : (fun s => (f s x).im) = fun _ => 0 := funext fun s => hf s x
  rw [hzero] at him
  exact (tendsto_nhds_unique him tendsto_const_nhds)

end SmallParameterStandardMap.KAM
