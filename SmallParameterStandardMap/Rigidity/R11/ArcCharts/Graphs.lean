/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.ArcCharts.Estimates
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

@[expose] public section

/-! # Analytic graphs on slices in aligned coordinates -/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.ArcCharts

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve

variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {R L M : ℝ} {D r : ℝ}
  {F : Family E Θ R L M}

/-- A Lipschitz inverse on the image, with no assumptions away from the set. -/
lemma inverse_lip {X : Type*} [NormedAddCommGroup X] {S : Set X} {f : X → X} {K : ℝ≥0}
    (hl : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ (K : ℝ) * ‖f x - f y‖) :
    ∃ g : X → X, LeftInvOn g f S ∧ LipschitzOnWith K g (f '' S) := by
  have hi : InjOn f S := by
    intro x hx y hy he
    have hb := hl x hx y hy
    rw [he, sub_self, norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  refine ⟨invFunOn f S, hi.leftInvOn_invFunOn, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy, dist_eq_norm, dist_eq_norm]
  exact hl x hx y hy

/-- Pull back a full-measure property under a map with a lower Lipschitz bound.
There is no joint measurability requirement for the target data. -/
lemma ae_pullback {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ S, ∀ y ∈ S, c * |x - y| ≤ |f x - f y|)
    {P : ℝ → Prop} (hp : ∀ᵐ t ∂(volume : Measure ℝ), P t) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S → P (f x) := by
  rw [ae_iff] at hp ⊢
  let B := {x | ¬ (x ∈ S → P (f x))}
  have hB : B ⊆ S := fun x hx => by by_contra h; exact hx (fun hx' => (h hx').elim)
  have hnull : volume (f '' B) = 0 := by
    apply measure_mono_null _ hp
    rintro _ ⟨x, hx, rfl⟩
    exact fun hfx => hx (fun _ => hfx)
  let K : ℝ≥0 := ⟨c⁻¹, by positivity⟩
  have hb : ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ (K : ℝ) * ‖f x - f y‖ := by
    intro x hx y hy
    change ‖x - y‖ ≤ c⁻¹ * ‖f x - f y‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, le_inv_mul_iff₀ hc]
    exact hl x (hB hx) y (hB hy)
  obtain ⟨g, hgf, hgl⟩ := inverse_lip hb
  have h := hgl.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, hgf.image_image, hnull, mul_zero] at h
  exact le_antisymm h bot_le

/-- Horizontal slice at height `r ^ 2 * c`. -/
structure Slice (E : Set (ℝ × ℝ)) (r : ℝ) where
  A : Set ℝ
  c : ℝ
  hc : |c| ≤ 1
  compact : IsCompact A
  sub : A ⊆ Icc (-1) 1
  length : 1 ≤ volume A
  mem : ∀ a ∈ A, r ^ 2 • (a, c) ∈ E

namespace Slice

def z (S : Slice E r) (a : ℝ) := r ^ 2 • (a, S.c)

lemma size (S : Slice E r) {a : ℝ} (ha : a ∈ S.A) : ‖S.z a‖ ≤ r ^ 2 := by
  have h : ‖(a, S.c)‖ ≤ 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.mpr (S.sub ha)) S.hc
  unfold z
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
  exact mul_le_of_le_one_right (sq_nonneg _) h

lemma dist (S : Slice E r) (a b : ℝ) : ‖S.z a - S.z b‖ = r ^ 2 * |a - b| := by
  simp [z, Prod.norm_def, Real.norm_eq_abs, ← mul_sub]
  positivity

lemma dist_fst (S : Slice E r) (a b : ℝ) :
    ‖((S.z a).1 : ℂ) - ((S.z b).1 : ℂ)‖ = ‖S.z a - S.z b‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Prod.norm_def]
  simp [z]

end Slice

namespace GraphFamily

/-- All graphs pass through their indexed point at a common height. -/
def Centered {C : ℝ} (G : GraphFamily r C M) : Prop :=
  ∃ c : ℝ, |c| ≤ r ∧ ∀ a ∈ G.A, G.g a c = ↑(r * a)

/-- The actual slice of centers. In rescaled coordinates the common height
is `r * c`, and in physical coordinates every center belongs to `E`. -/
def OnSlice {C : ℝ} (G : GraphFamily r C M) (E : Set (ℝ × ℝ))
    (V : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ c : ℝ, |c| ≤ 1 ∧ ∀ a ∈ G.A, G.g a ↑(r * c) = ↑(r * a) ∧ V (r • (a, c)) ∈ E

lemma OnSlice.centered {C : ℝ} {G : GraphFamily r C M} {V : ℝ × ℝ → ℝ × ℝ}
    (h : G.OnSlice E V) (hr : 0 < r) : G.Centered := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨r * c, ?_, fun a ha => (h a ha).1⟩
  rw [abs_mul, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hc

/-- Pointwise in the center index, the target data agree almost everywhere
whenever the parametrized source point belongs to the compact set. -/
def OnHits {C : ℝ} (G : GraphFamily r C M) (E : Set (ℝ × ℝ))
    (Θ V : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ a ∈ G.A, ∀ᵐ (y : ℝ) ∂(volume : Measure ℝ), |y| < 2 →
    V ((G.g a y).re, y) ∈ E → G.u a y = toC2 (Θ (V ((G.g a y).re, y)))

end GraphFamily

namespace Family

def graph (F : Family E Θ R L M) (r : ℝ) (z : ℝ × ℝ) (y : ℂ) :=
  (F.src z (F.param r z y)).1 / (r : ℂ)

def data (F : Family E Θ R L M) (r : ℝ) (z : ℝ × ℝ) (y : ℂ) :=
  F.tgt z (F.param r z y)

end Family

lemma real_disk {y : ℝ} (hy : |y| < 2) : (y : ℂ) ∈ ball (0 : ℂ) 2 := by
  rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]

namespace Flat

variable {z : ℝ × ℝ} {y x : ℂ}

lemma graph_diff (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2) :
    DifferentiableOn ℂ (F.graph r z) (ball 0 2) := by
  have hcmp := (F.src_diff z hz).comp (h.param_diff hz hzr)
    (fun _ hy => h.param_sub hz hzr hy)
  exact hcmp.fst.div_const _

lemma data_diff (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2) :
    DifferentiableOn ℂ (F.data r z) (ball 0 2) :=
  (F.tgt_diff z hz).comp (h.param_diff hz hzr) (fun _ hy => h.param_sub hz hzr hy)

lemma graph_mul (h : Flat F D r) (z : ℝ × ℝ) (y : ℂ) :
    (r : ℂ) * F.graph r z y = (F.src z (F.param r z y)).1 := by
  exact mul_div_cancel₀ _ (by exact_mod_cast h.pos.ne')

lemma graph_bound (h : Flat F D r) (hD : 0 < D) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hy : y ∈ ball (0 : ℂ) 2) : ‖F.graph r z y‖ ≤ (1 + 4 * D) * r := by
  have hr := h.pos
  have ht := (h.param_spec hz hzr hy).1
  have h1 : ‖(F.error z (F.param r z y)).1‖ ≤ D * r * (4 * r) :=
    (norm_fst_le _).trans ((h.error_small hz hzr ht).trans
      (mul_le_mul_of_nonneg_left ht (by positivity)))
  have h2 : ‖(z.1 : ℂ)‖ ≤ r ^ 2 := by
    rw [Complex.norm_real]; exact (norm_fst_le z).trans hzr
  rw [Family.error_fst] at h1
  apply le_of_mul_le_mul_left _ hr
  calc
    r * ‖F.graph r z y‖ = ‖(r : ℂ) * F.graph r z y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    _ = ‖(F.src z (F.param r z y)).1‖ := by rw [h.graph_mul]
    _ ≤ D * r * (4 * r) + r ^ 2 := (norm_le_norm_sub_add _ _).trans (add_le_add h1 h2)
    _ = r * ((1 + 4 * D) * r) := by ring

lemma graph_slope (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hy : y ∈ ball (0 : ℂ) 2) (hx : x ∈ ball (0 : ℂ) 2) :
    ‖F.graph r z y - F.graph r z x‖ ≤ 1 / 4 * ‖y - x‖ := by
  have he := h.error_eighth hz hzr (h.param_spec hz hzr hy).1 (h.param_spec hz hzr hx).1
  have h₁ := (norm_fst_le _).trans he
  rw [Prod.fst_sub, Family.error_fst, Family.error_fst, sub_sub_sub_cancel_right] at h₁
  apply le_of_mul_le_mul_left _ h.pos
  have heq : r * ‖F.graph r z y - F.graph r z x‖ =
      ‖(F.src z (F.param r z y)).1 - (F.src z (F.param r z x)).1‖ := by
    rw [← h.graph_mul, ← h.graph_mul, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h.pos]
  rw [heq]
  linarith only [h₁, (h.param_dist hz hzr hy hx).2]

lemma graph_centers (h : Flat F D r) (S : Slice E r) {a b : ℝ}
    (ha : a ∈ S.A) (hb : b ∈ S.A) (hy : y ∈ ball (0 : ℂ) 2) :
    r / 2 * |a - b| ≤ ‖F.graph r (S.z a) y - F.graph r (S.z b) y‖ ∧
    ‖F.graph r (S.z a) y - F.graph r (S.z b) y‖ ≤ 2 * r * |a - b| := by
  have he := h.param_errors (S.mem a ha) (S.size ha) (S.mem b hb) (S.size hb) rfl hy
  let u := (r : ℂ) * (F.graph r (S.z a) y - F.graph r (S.z b) y)
  let v := ((S.z a).1 : ℂ) - ((S.z b).1 : ℂ)
  have h1 : ‖u - v‖ ≤ 1 / 2 * ‖S.z a - S.z b‖ := by
    unfold u v
    rw [mul_sub, h.graph_mul, h.graph_mul, sub_sub_sub_comm]
    have hfst := (norm_fst_le _).trans he
    rw [Prod.fst_sub, Family.error_fst, Family.error_fst] at hfst
    exact hfst
  have h2 := abs_le.mp ((abs_norm_sub_norm_le u v).trans h1)
  unfold u v at h2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.pos, S.dist_fst,
    S.dist] at h2
  constructor
  · apply le_of_mul_le_mul_left _ h.pos
    linarith only [h2.1]
  · apply le_of_mul_le_mul_left _ h.pos
    linarith only [h2.2, mul_nonneg (sq_nonneg r) (abs_nonneg (a - b))]

lemma graph_center (h : Flat F D r) (S : Slice E r) {a : ℝ} (ha : a ∈ S.A) :
    F.graph r (S.z a) (↑(r * S.c)) = ↑(r * a) := by
  have hr := h.pos
  have hc : |r * S.c| ≤ r := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le S.hc
  have hy := real_disk (hc.trans_lt (by linarith [h.small]))
  have he : (r : ℂ) * ↑(r * S.c) = ((S.z a).2 : ℂ) := by
    simp [Slice.z, pow_two, mul_assoc]
  have hza : S.z a ∈ E := S.mem a ha
  have ht := h.param_center hza (S.size ha) hy he
  apply mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne')
  rw [h.graph_mul, ht, F.src_zero _ hza]
  simp [toC2, Slice.z, pow_two, mul_assoc]


lemma param_small_real (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    {u : ℝ} (hu : |u| < 2) : |(F.param r z u).re| < R :=
  (Complex.abs_re_le_norm _).trans_lt
    ((h.param_spec hz hzr (real_disk hu)).1.trans_lt h.sub)

lemma graph_real (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    {u : ℝ} (hu : |u| < 2) : (F.graph r z u).im = 0 := by
  have he := F.src_real z hz _ (h.param_small_real hz hzr hu)
  rw [h.param_real hz hzr hu] at he
  unfold Family.graph
  rw [← he]
  simp [toC2, Complex.div_im]

lemma src_real_graph (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    {u : ℝ} (hu : |u| < 2) :
    re2 (F.src z (F.param r z u)) = r • ((F.graph r z u).re, u) := by
  unfold re2
  rw [← h.graph_mul, h.src_param hz hzr (real_disk hu)]
  simp

lemma graph_agree (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2) :
    ∀ᵐ (y : ℝ) ∂(volume : Measure ℝ), |y| < 2 → r • ((F.graph r z y).re, y) ∈ E →
      F.data r z y = toC2 (Θ (r • ((F.graph r z y).re, y))) := by
  let f : ℝ → ℝ := fun u => (F.param r z u).re
  let S : Set ℝ := {u | |u| < 2}
  have hl : ∀ u ∈ S, ∀ v ∈ S, r / 2 * |u - v| ≤ |f u - f v| := by
    intro u hu v hv
    have h₁ := (h.param_dist hz hzr (real_disk hu) (real_disk hv)).1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₁
    rw [← Real.norm_eq_abs (f u - f v), ← Complex.norm_real, Complex.ofReal_sub]
    unfold f
    rw [h.param_real hz hzr hu, h.param_real hz hzr hv]
    linarith only [h₁]
  have hfull := ae_pullback (half_pos h.pos) hl (F.agree z hz)
  filter_upwards [hfull] with y hy hu hmem
  have he := hy hu (h.param_small_real hz hzr hu)
  unfold f at he
  rw [h.param_real hz hzr hu, h.src_real_graph hz hzr hu] at he
  exact he hmem

/-- A single slice gives graphs on the whole fixed complex disk, including the
lower bound on their separation, and a.e. agreement on all real hits. -/
theorem graphs (h : Flat F D r) (hD : 0 < D) {C : ℝ} (hC : 1 + 4 * D ≤ C)
    (S : Slice E r) :
    ∃ G : GraphFamily r C M, G.OnSlice E (fun p => r • p) ∧ G.OnHits E Θ (fun p => r • p) := by
  have hmem : ∀ a ∈ S.A, S.z a ∈ E := S.mem
  let G : GraphFamily r C M := {
    A := S.A
    compact := S.compact
    sub := S.sub
    length := S.length
    g := fun a => F.graph r (S.z a)
    u := fun a => F.data r (S.z a)
    g_diff := fun a ha => h.graph_diff (hmem a ha) (S.size ha)
    u_diff := fun a ha => h.data_diff (hmem a ha) (S.size ha)
    g_real := fun a ha _ ht => h.graph_real (hmem a ha) (S.size ha) ht
    g_bound := fun a ha _ ht => (h.graph_bound hD (hmem a ha) (S.size ha) ht).trans
      (mul_le_mul_of_nonneg_right hC h.pos.le)
    u_bound := fun a ha _ ht => F.tgt_bound _ (hmem a ha) _
      (h.param_sub (hmem a ha) (S.size ha) ht)
    slope := fun a ha _ ht _ hs => h.graph_slope (hmem a ha) (S.size ha) ht hs
    lower := fun _ ha _ hb _ ht => (h.graph_centers S ha hb ht).1
    upper := fun _ ha _ hb _ ht => (h.graph_centers S ha hb ht).2
  }
  refine ⟨G, ⟨S.c, S.hc, fun a ha => ⟨h.graph_center S ha, ?_⟩⟩,
    fun a ha => h.graph_agree (hmem a ha) (S.size ha)⟩
  change r • r • (a, S.c) ∈ E
  rw [smul_smul, ← sq]
  exact S.mem a ha

end Flat

/-! ## Aligning the reference velocities in a real affine chart -/

/-- The linear part of a chart, mapping normalized displacements to physical
displacements. -/
abbrev Frame := (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)

namespace Frame

/-- Chart centered at `p`, before shrinking the radius. -/
def point (A : Frame) (p q : ℝ × ℝ) : ℝ × ℝ := p + A q

lemma point_zero (A : Frame) (p : ℝ × ℝ) : A.point p 0 = p := by
  simp [point]

lemma continuous_point (A : Frame) (p : ℝ × ℝ) : Continuous (A.point p) :=
  continuous_const.add A.continuous

lemma point_sub (A : Frame) (p x y : ℝ × ℝ) :
    A.point p x - A.point p y = A (x - y) := by
  simp [point]

/-- Reverse the order of the normalized axes. -/
def flip (A : Frame) : Frame := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans A

lemma flip_apply (A : Frame) (q : ℝ × ℝ) : A.flip q = A q.swap := rfl

/-- The affine equivalence used to pass back to physical coordinates. -/
def chart (A : Frame) (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  ((LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) r hr.ne').trans A.toLinearEquiv).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (ℝ × ℝ) p)

lemma chart_apply (A : Frame) (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ) :
    A.chart p hr q = A.point p (r • q) := rfl

lemma chart_continuous (A : Frame) (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (A.chart p hr) :=
  (A.continuous_point p).comp (continuous_const.smul continuous_id)

lemma chart_dilate (A : Frame) (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ) :
    A.chart p hr (r • q) = A.point p (r ^ 2 • q) := by
  rw [chart_apply, smul_smul, sq]

/-- The complex-linear extension, in the real coordinate basis. -/
def complexify (A : Frame) : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (toC2 (A (1, 0))) +
  (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (toC2 (A (0, 1)))

lemma complexify_real (A : Frame) (x : ℝ × ℝ) : A.complexify (toC2 x) = toC2 (A x) := by
  have he : x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) = x := by
    ext <;> simp
  change (x.1 : ℂ) • toC2 (A (1, 0)) + (x.2 : ℂ) • toC2 (A (0, 1)) = _
  rw [← toC2_smul, ← toC2_smul, ← toC2_add, ← map_smul, ← map_smul, ← map_add, he]

/-- The columns of the frame are the velocities in reverse order, making the
first family vertical in these coordinates, the second one after swapping. -/
lemma exists_aligned {u v : ℝ × ℝ} (h : det2 u v ≠ 0) :
    ∃ A : Frame, A (0, 1) = u ∧ A.flip (0, 1) = v := by
  let B : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u
  have hi : Injective B.toLinearMap := by
    intro x y he
    have h₁ : x.1 * v.1 + x.2 * u.1 = y.1 * v.1 + y.2 * u.1 := congrArg Prod.fst he
    have h₂ : x.1 * v.2 + x.2 * u.2 = y.1 * v.2 + y.2 * u.2 := congrArg Prod.snd he
    apply Prod.ext
    · apply mul_left_cancel₀ h
      unfold det2
      linear_combination u.1 * h₂ - u.2 * h₁
    · apply mul_left_cancel₀ h
      unfold det2
      linear_combination v.2 * h₁ - v.1 * h₂
  refine ⟨(LinearEquiv.ofInjectiveEndo B.toLinearMap hi).toContinuousLinearEquiv, ?_, ?_⟩
  · change (0 : ℝ) • v + (1 : ℝ) • u = u
    simp
  · change (1 : ℝ) • v + (0 : ℝ) • u = v
    simp

end Frame

namespace Family

/-- Change only the coordinates in the source. The target needs no change at all. -/
def sourceIn (F : Family E Θ R L M) (A : Frame) (p z : ℝ × ℝ) (t : ℂ) :=
  (Frame.complexify A.symm) (F.src (A.point p z) t - toC2 p)

lemma sourceIn_zero (F : Family E Θ R L M) (A : Frame) (p : ℝ × ℝ)
    {z : ℝ × ℝ} (hz : A.point p z ∈ E) : F.sourceIn A p z 0 = toC2 z := by
  rw [sourceIn, F.src_zero _ hz, ← toC2_sub, Frame.complexify_real,
    Frame.point, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]

lemma sourceIn_real (F : Family E Θ R L M) (A : Frame) (p : ℝ × ℝ)
    {z : ℝ × ℝ} (hz : A.point p z ∈ E) {t : ℝ} (ht : |t| < R) :
    F.sourceIn A p z t =
      toC2 (A.symm (re2 (F.src (A.point p z) t) - p)) := by
  unfold sourceIn
  rw [← Frame.complexify_real, toC2_sub, F.src_real _ hz t ht]

lemma sourceIn_physical (F : Family E Θ R L M) (A : Frame) (p : ℝ × ℝ)
    {z : ℝ × ℝ} (hz : A.point p z ∈ E) {t : ℝ} (ht : |t| < R) :
    A.point p (re2 (F.sourceIn A p z t)) = re2 (F.src (A.point p z) t) := by
  rw [F.sourceIn_real A p hz ht, re2_toC2, Frame.point,
    ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

lemma sourceIn_diff (F : Family E Θ R L M) (A : Frame) (p : ℝ × ℝ)
    {z : ℝ × ℝ} (hz : A.point p z ∈ E) :
    DifferentiableOn ℂ (F.sourceIn A p z) (ball 0 R) :=
  (Frame.complexify A.symm).differentiable.comp_differentiableOn
    ((F.src_diff _ hz).sub_const (toC2 p))

lemma sourceIn_deriv (F : Family E Θ R L M) (A : Frame) (p : ℝ × ℝ) (hR : 0 < R)
    {z : ℝ × ℝ} (hz : A.point p z ∈ E) :
    deriv (F.sourceIn A p z) 0 = toC2 (A.symm (F.vel (A.point p z))) := by
  have hd := ((F.src_diff _ hz).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
  rw [F.src_deriv _ hz] at hd
  rw [← Frame.complexify_real]
  exact ((Frame.complexify A.symm).hasFDerivAt.comp_hasDerivAt 0 (hd.sub_const (toC2 p))).deriv

/-- A positive common Lipschitz bound for the normalized arcs. -/
def changeBound (A : Frame) (L : ℝ) := 1 + ‖(Frame.complexify A.symm)‖ * L * ‖A.toContinuousLinearMap‖

lemma changeBound_pos (A : Frame) (hL : 0 < L) : 0 < changeBound A L := by
  unfold changeBound
  positivity

lemma sourceIn_lip (F : Family E Θ R L M) (A : Frame) (p : ℝ × ℝ) (hL : 0 < L)
    {z w : ℝ × ℝ} (hz : A.point p z ∈ E) (hw : A.point p w ∈ E)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    ‖F.sourceIn A p z t - F.sourceIn A p w t‖ ≤ changeBound A L * ‖z - w‖ := by
  unfold sourceIn
  rw [← map_sub, sub_sub_sub_cancel_right]
  have hb := F.src_lip _ hz _ hw t ht
  rw [A.point_sub] at hb
  have hA : ‖A (z - w)‖ ≤ ‖A.toContinuousLinearMap‖ * ‖z - w‖ :=
    A.toContinuousLinearMap.le_opNorm _
  calc
    _ ≤ ‖(Frame.complexify A.symm)‖ * ‖F.src (A.point p z) t - F.src (A.point p w) t‖ :=
      (Frame.complexify A.symm).le_opNorm _
    _ ≤ ‖(Frame.complexify A.symm)‖ * (L * (‖A.toContinuousLinearMap‖ * ‖z - w‖)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hA hL.le)) (norm_nonneg _)
    _ ≤ changeBound A L * ‖z - w‖ := by
      unfold changeBound
      linarith only [norm_nonneg (z - w)]

/-- The arc hypotheses are preserved in coordinates with the same analytic
radius, the same target bound and a modified center Lipschitz constant. -/
def inChart (F : Family E Θ R L M) (A : Frame) (p : ℝ × ℝ) (hR : 0 < R) (hL : 0 < L) :
    Family (A.point p ⁻¹' E) (Θ ∘ A.point p) R (changeBound A L) M where
  src := F.sourceIn A p
  tgt := fun z => F.tgt (A.point p z)
  vel := fun z => A.symm (F.vel (A.point p z))
  src_diff := fun _ hz => F.sourceIn_diff A p hz
  tgt_diff := fun _ hz => F.tgt_diff _ hz
  src_zero := fun _ hz => F.sourceIn_zero A p hz
  src_deriv := fun _ hz => F.sourceIn_deriv A p hR hz
  src_real := fun _ hz _ ht => by rw [F.sourceIn_real A p hz ht, re2_toC2]
  src_lip := fun _ hz _ hw _ ht => F.sourceIn_lip A p hL hz hw ht
  tgt_bound := fun _ hz => F.tgt_bound _ hz
  agree := by
    intro z hz
    filter_upwards [F.agree (A.point p z) hz] with t h ht hmem
    change A.point p (re2 (F.sourceIn A p z t)) ∈ E at hmem
    rw [F.sourceIn_physical A p hz ht] at hmem
    rw [comp_apply, F.sourceIn_physical A p hz ht]
    exact h ht hmem

theorem chart_flat (hR : 0 < R) (hL : 0 < L) (A : Frame) {p : ℝ × ℝ}
    (hp : p ∈ E) (haligned : A (0, 1) = F.vel p) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, Flat (F.inChart A p hR hL) D r := by
  apply eventually_flat hR (changeBound_pos A hL)
  · rw [mem_preimage, Frame.point_zero]
    exact hp
  · change A.symm (F.vel (A.point p 0)) = _
    rw [Frame.point_zero, ← haligned, ContinuousLinearEquiv.symm_apply_apply]

theorem chart_graphs {A : Frame} {p : ℝ × ℝ} {hR : 0 < R} {hL : 0 < L}
    (h : Flat (F.inChart A p hR hL) D r) (hD : 0 < D)
    {C : ℝ} (hC : 1 + 4 * D ≤ C) (S : Slice (A.point p ⁻¹' E) r) :
    ∃ G : GraphFamily r C M, G.OnSlice E (A.chart p h.pos) ∧ G.OnHits E Θ (A.chart p h.pos) :=
  h.graphs hD hC S

end Family

end SmallParameterStandardMap.Rigidity.R11.ArcCharts
