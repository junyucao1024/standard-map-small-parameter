/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.ArcCharts.Graphs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-! # Crossings of two families and the measure of the set of hits -/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.ArcCharts

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve

variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {M : ℝ}
variable {r C : ℝ} {G H : GraphFamily r C M}
  {X T : ℝ × ℝ → ℝ × ℝ}

namespace GraphFamily

def val (G : GraphFamily r C M) (a t : ℝ) : ℝ := (G.g a t).re

lemma val_cast {a t : ℝ} (ha : a ∈ G.A) (ht : |t| < 2) :
    (G.val a t : ℂ) = G.g a t := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im, G.g_real a ha t ht]

lemma val_slope {a t s : ℝ} (ha : a ∈ G.A) (ht : |t| < 2) (hs : |s| < 2) :
    |G.val a t - G.val a s| ≤ 1 / 4 * |t - s| := by
  rw [← Real.norm_eq_abs (G.val a t - G.val a s), ← Complex.norm_real, Complex.ofReal_sub,
    val_cast ha ht, val_cast ha hs]
  have h := G.slope a ha t (real_disk ht) s (real_disk hs)
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h

lemma val_dist {a b t : ℝ} (ha : a ∈ G.A) (hb : b ∈ G.A) (ht : |t| < 2) :
    r / 2 * |a - b| ≤ |G.val a t - G.val b t| ∧
    |G.val a t - G.val b t| ≤ 2 * r * |a - b| := by
  rw [← Real.norm_eq_abs (G.val a t - G.val b t), ← Complex.norm_real, Complex.ofReal_sub,
    val_cast ha ht, val_cast hb ht]
  exact ⟨G.lower a ha b hb _ (real_disk ht), G.upper a ha b hb _ (real_disk ht)⟩

/-- The graph through `(r * a, c)` stays in the smaller real square, regardless
of the constant in the bound on the whole complex disk. -/
lemma val_small (h : G.Centered) (hr : 0 < r) (hr' : r < 1 / 4)
    {a t : ℝ} (ha : a ∈ G.A) (ht : |t| ≤ 2 * r) : |G.val a t| ≤ 2 * r := by
  obtain ⟨c, hc, hcenter⟩ := h
  have h0 : |G.val a c| ≤ r := by
    unfold val
    rw [hcenter a ha, Complex.ofReal_re, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.mpr (G.sub ha))
  have h₁ := val_slope ha (show |t| < 2 by linarith) (show |c| < 2 by linarith)
  have h₂ := norm_le_norm_sub_add (G.val a t) (G.val a c)
  simp only [Real.norm_eq_abs] at h₂
  linarith [abs_sub t c]

/-- Map whose fixed point is a crossing. -/
def move (G H : GraphFamily r C M) (p z : ℝ × ℝ) : ℝ × ℝ :=
  (G.val p.1 z.2, H.val p.2 z.1)

lemma move_small (hG : G.Centered) (hH : H.Centered) (hr : 0 < r) (hr' : r < 1 / 4)
    {p : ℝ × ℝ} (hp : p ∈ G.A ×ˢ H.A) {z : ℝ × ℝ} (hz : ‖z‖ ≤ 2 * r) :
    ‖G.move H p z‖ ≤ 2 * r := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz
  unfold move
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (val_small hG hr hr' hp.1 hz.2) (val_small hH hr hr' hp.2 hz.1)

lemma move_slope (hr' : r < 1 / 4) {p : ℝ × ℝ} (hp : p ∈ G.A ×ˢ H.A)
    {z w : ℝ × ℝ} (hz : ‖z‖ ≤ 2 * r) (hw : ‖w‖ ≤ 2 * r) :
    ‖G.move H p z - G.move H p w‖ ≤ 1 / 4 * ‖z - w‖ := by
  have h : 2 * r < 2 := by linarith
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz hw
  simp only [move, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  refine max_le ((val_slope hp.1 (hz.2.trans_lt h) (hw.2.trans_lt h)).trans ?_)
    ((val_slope hp.2 (hz.1.trans_lt h) (hw.1.trans_lt h)).trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)

lemma move_dist (hr : 0 < r) (hr' : r < 1 / 4) {p q : ℝ × ℝ}
    (hp : p ∈ G.A ×ˢ H.A) (hq : q ∈ G.A ×ˢ H.A) {z : ℝ × ℝ} (hz : ‖z‖ ≤ 2 * r) :
    r / 2 * ‖p - q‖ ≤ ‖G.move H p z - G.move H q z‖ ∧
    ‖G.move H p z - G.move H q z‖ ≤ 2 * r * ‖p - q‖ := by
  have h : 2 * r < 2 := by linarith
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz
  obtain ⟨hx, hx'⟩ := val_dist hp.1 hq.1 (hz.2.trans_lt h)
  obtain ⟨hy, hy'⟩ := val_dist hp.2 hq.2 (hz.1.trans_lt h)
  simp only [move, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  rw [mul_max_of_nonneg _ _ (show 0 ≤ r / 2 by positivity),
    mul_max_of_nonneg _ _ (show 0 ≤ 2 * r by positivity)]
  exact ⟨max_le_max hx hy, max_le_max hx' hy'⟩

end GraphFamily

/-- A full rectangle of real crossings, before testing membership in `E`. -/
structure Crossings (G H : GraphFamily r C M) (X : ℝ × ℝ → ℝ × ℝ) : Prop where
  pos : 0 < r
  radius : r < 1 / 4
  small : ∀ p ∈ G.A ×ˢ H.A, ‖X p‖ ≤ 2 * r
  fixed : ∀ p ∈ G.A ×ˢ H.A, G.move H p (X p) = X p

theorem exists_crossings (hr : 0 < r) (hr' : r < 1 / 4)
    (hG : G.Centered) (hH : H.Centered) : ∃ X, Crossings G H X := by
  have hex (p : ℝ × ℝ) (hp : p ∈ G.A ×ˢ H.A) :
      ∃ x : ℝ × ℝ, ‖x‖ ≤ 2 * r ∧ G.move H p x = x :=
    fixed_ball (by positivity) _ (fun _ hz => GraphFamily.move_small hG hH hr hr' hp hz)
      (fun _ hz _ hw => GraphFamily.move_slope hr' hp hz hw)
  choose! X hsmall hfix using hex
  exact ⟨X, hr, hr', hsmall, hfix⟩

lemma swap_norm (z : ℝ × ℝ) : ‖z.swap‖ = ‖z‖ := by
  simp [Prod.norm_def, max_comm]

namespace Crossings

variable {p q : ℝ × ℝ}

lemma swap (h : Crossings G H X) :
    Crossings H G (fun p => (X p.swap).swap) where
  pos := h.pos
  radius := h.radius
  small := fun p hp => by
    rw [swap_norm]
    exact h.small p.swap ⟨hp.2, hp.1⟩
  fixed := fun p hp => congrArg Prod.swap (h.fixed p.swap ⟨hp.2, hp.1⟩)

lemma snd_lt (h : Crossings G H X) (hp : p ∈ G.A ×ˢ H.A) : |(X p).2| < 2 := by
  have hb := (norm_snd_le _).trans (h.small p hp)
  rw [Real.norm_eq_abs] at hb
  linarith [h.radius]

lemma fst_lt (h : Crossings G H X) (hp : p ∈ G.A ×ˢ H.A) : |(X p).1| < 2 :=
  h.swap.snd_lt (p := p.swap) ⟨hp.2, hp.1⟩

lemma eq_g (h : Crossings G H X) (hp : p ∈ G.A ×ˢ H.A) :
    G.g p.1 (X p).2 = ((X p).1 : ℂ) := by
  rw [← GraphFamily.val_cast hp.1 (h.snd_lt hp)]
  exact congrArg Complex.ofReal (congrArg Prod.fst (h.fixed p hp))

lemma eq_h (h : Crossings G H X) (hp : p ∈ G.A ×ˢ H.A) :
    H.g p.2 (X p).1 = ((X p).2 : ℂ) :=
  h.swap.eq_g (p := p.swap) ⟨hp.2, hp.1⟩

/-- The two families give upper and lower bounds in the real index pair. -/
lemma dist (h : Crossings G H X) (hp : p ∈ G.A ×ˢ H.A) (hq : q ∈ G.A ×ˢ H.A) :
    r / 4 * ‖p - q‖ ≤ ‖X p - X q‖ ∧ ‖X p - X q‖ ≤ 4 * r * ‖p - q‖ := by
  have hd := GraphFamily.move_dist h.pos h.radius hp hq (h.small q hq)
  rw [h.fixed q hq] at hd
  have hs := GraphFamily.move_slope h.radius hp (h.small p hp) (h.small q hq)
  rw [h.fixed p hp] at hs
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (G.move H p (X q)) (X p) (X q)
  rw [norm_sub_rev (G.move H p (X q)) (X p)] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (X p) (G.move H p (X q)) (X q)
  constructor
  · linarith only [h₁, hd.1, hs, norm_nonneg (X p - X q)]
  · linarith only [h₂, hd.2, hs, norm_nonneg (X p - X q)]

lemma continuousOn (h : Crossings G H X) : ContinuousOn X (G.A ×ˢ H.A) := by
  have hl : LipschitzOnWith ⟨4 * r, by linarith [h.pos]⟩ X (G.A ×ˢ H.A) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [dist_eq_norm, dist_eq_norm]
    exact (h.dist hp hq).2
  exact hl.continuousOn

/-- At a fixed first index the second component alone controls the distance. -/
lemma slice_lower (h : Crossings G H X) {a : ℝ} (ha : a ∈ G.A)
    {b c : ℝ} (hb : b ∈ H.A) (hc : c ∈ H.A) :
    r / 4 * |b - c| ≤ |(X (a, b)).2 - (X (a, c)).2| := by
  have hp : (a, b) ∈ G.A ×ˢ H.A := ⟨ha, hb⟩
  have hq : (a, c) ∈ G.A ×ˢ H.A := ⟨ha, hc⟩
  have h₁ := GraphFamily.val_slope ha (h.snd_lt hp) (h.snd_lt hq)
  have h₂ : G.val a (X (a, b)).2 = (X (a, b)).1 := congrArg Prod.fst (h.fixed _ hp)
  have h₃ : G.val a (X (a, c)).2 = (X (a, c)).1 := congrArg Prod.fst (h.fixed _ hq)
  rw [h₂, h₃] at h₁
  have h₄ : |(X (a, b)).1 - (X (a, c)).1| ≤ |(X (a, b)).2 - (X (a, c)).2| := by
    linarith [abs_nonneg ((X (a, b)).2 - (X (a, c)).2)]
  simpa [Prod.norm_def, Real.norm_eq_abs, max_eq_right h₄] using (h.dist hp hq).1

lemma hits_ae_slice (h : Crossings G H X) (hag : G.OnHits E Θ T) {a : ℝ} (ha : a ∈ G.A) :
    ∀ᵐ (b : ℝ) ∂(volume : Measure ℝ), b ∈ H.A → T (X (a, b)) ∈ E →
      G.u a (X (a, b)).2 = toC2 (Θ (T (X (a, b)))) := by
  have hr := h.pos
  have hx := ae_pullback (S := H.A) (f := fun b => (X (a, b)).2)
    (show 0 < r / 4 by positivity) (fun _ hb _ hc => h.slice_lower ha hb hc) (hag a ha)
  filter_upwards [hx] with b hb hb'
  have hp : (a, b) ∈ G.A ×ˢ H.A := ⟨ha, hb'⟩
  have he := hb hb' (h.snd_lt hp)
  have heq : (G.g a (X (a, b)).2).re = (X (a, b)).1 := congrArg Prod.fst (h.fixed _ hp)
  rw [heq, Prod.mk.eta] at he
  exact he

end Crossings

/-! ## Two-sided target agreement on a compact set of index pairs -/

open TopologicalSpace

/-!
The exceptional parameters of either family may vary in an arbitrary way with
the center. Apply Fubini to the hit set alone. For a.e. hit, every neighborhood
along its section has positive length in the hit set. Continuity along this
section extends the desired equality from almost everywhere to that point.
-/

private lemma ae_section_pos {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ S → 0 < volume (Prod.mk p.1 ⁻¹' S) := by
  rw [Measure.volume_eq_prod]
  have hm : MeasurableSet {p : ℝ × ℝ | p ∈ S → 0 < volume (Prod.mk p.1 ⁻¹' S)} := by
    simp only [imp_iff_not_or, ofPred_or]
    exact hS.compl.union (measurableSet_lt measurable_const
      ((measurable_measure_prodMk_left hS).comp measurable_fst))
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards with a
  by_cases h : 0 < volume (Prod.mk a ⁻¹' S)
  · exact Eventually.of_forall fun _ _ => h
  · rw [ae_iff]
    exact measure_mono_null (fun b hb => by
      change (a, b) ∈ S
      by_contra hn
      exact hb (fun h' => (hn h').elim)) (nonpos_iff_eq_zero.mp (not_lt.mp h))

/-- Almost every hit belongs to the support of the one-dimensional section. -/
lemma ae_section_support {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ S →
      ∀ U ∈ 𝓝 p.2, 0 < volume ((Prod.mk p.1 ⁻¹' S) ∩ U) := by
  have hbase : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ B ∈ countableBasis ℝ,
      p ∈ S ∩ Prod.snd ⁻¹' B → 0 < volume (Prod.mk p.1 ⁻¹' (S ∩ Prod.snd ⁻¹' B)) := by
    rw [ae_ball_iff (countable_countableBasis ℝ)]
    intro B hB
    exact ae_section_pos (hS.inter (measurable_snd ((isBasis_countableBasis ℝ).isOpen hB).measurableSet))
  filter_upwards [hbase] with p hp hps U hU
  obtain ⟨B, hB, hpB, hBU⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp hU
  exact lt_of_lt_of_le (hp B hB ⟨hps, hpB⟩)
    (measure_mono (fun _ hx => ⟨hx.1, hBU hx.2⟩))

/-- On a closed hit set, continuous values on the sections which agree a.e.
on each section agree at almost every pair, without joint measurability. -/
lemma ae_section_eq {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    {u v : ℝ × ℝ → ℂ × ℂ}
    (hu : ∀ a : ℝ, ContinuousOn (u ∘ Prod.mk a) (Prod.mk a ⁻¹' S))
    (hv : ContinuousOn v S)
    (he : ∀ a : ℝ, ∀ᵐ (b : ℝ) ∂volume, (a, b) ∈ S → u (a, b) = v (a, b)) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ S → u p = v p := by
  filter_upwards [ae_section_support hS.measurableSet] with p hsec hp
  let a := p.1
  let A := Prod.mk a ⁻¹' S
  let B := A ∩ ((u ∘ Prod.mk a) - (v ∘ Prod.mk a)) ⁻¹' {(0 : ℂ × ℂ)}
  have hcont : Continuous (Prod.mk a : ℝ → ℝ × ℝ) := continuous_const.prodMk continuous_id
  have hB : IsClosed B :=
    ((hu a).sub (hv.comp hcont.continuousOn (mapsTo_preimage _ _))).preimage_isClosed_of_isClosed
      (hS.preimage hcont) isClosed_singleton
  have hne : p.2 ∈ B := by
    by_contra hout
    have hpos : 0 < volume (A ∩ Bᶜ) := hsec hp Bᶜ (hB.isOpen_compl.mem_nhds hout)
    have hzero : volume (A ∩ Bᶜ) = 0 := by
      apply measure_mono_null _ (ae_iff.mp (he a))
      intro b hb heq
      exact hb.2 ⟨hb.1, sub_eq_zero.mpr (heq hb.1)⟩
    exact hpos.ne' hzero
  exact sub_eq_zero.mp hne.2

namespace Crossings

/-- Apply the section argument to the first family with a general closed set
of hits. The second family then follows by swapping both coordinates. -/
lemma ae_agree (h : Crossings G H X) (hΘ : Continuous Θ) (hT : Continuous T)
    (hag : G.OnHits E Θ T) {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hsub : S ⊆ G.A ×ˢ H.A) (hmem : ∀ p ∈ S, T (X p) ∈ E) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ S →
      G.u p.1 (X p).2 = toC2 (Θ (T (X p))) := by
  refine ae_section_eq (u := fun p => G.u p.1 (X p).2)
    (v := fun p => toC2 (Θ (T (X p)))) hS ?_ ?_ ?_
  · intro a
    by_cases ha : a ∈ G.A
    · have hx : ContinuousOn (fun b => X (a, b)) (Prod.mk a ⁻¹' S) :=
        (h.continuousOn.mono hsub).comp
          (continuous_const.prodMk continuous_id).continuousOn (mapsTo_preimage _ _)
      have hy : ContinuousOn (fun b => ((X (a, b)).2 : ℂ)) (Prod.mk a ⁻¹' S) :=
        Complex.continuous_ofReal.comp_continuousOn hx.snd
      exact (G.u_diff a ha).continuousOn.comp hy
        (fun b hb => real_disk (h.snd_lt (hsub hb)))
    · intro b hb
      exact (ha (hsub hb).1).elim
  · have hc : Continuous toC2 := by unfold toC2; fun_prop
    exact (hc.comp (hΘ.comp hT)).comp_continuousOn (h.continuousOn.mono hsub)
  · intro a
    by_cases ha : a ∈ G.A
    · filter_upwards [h.hits_ae_slice hag ha] with b hb hp
      exact hb (hsub hp).2 (hmem _ hp)
    · exact Eventually.of_forall fun _ hp => (ha (hsub hp).1).elim

lemma ae_agree_swap (h : Crossings G H X) (hΘ : Continuous Θ) (hT : Continuous T)
    (hag : H.OnHits E Θ (fun q => T q.swap)) {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hsub : S ⊆ G.A ×ˢ H.A) (hmem : ∀ p ∈ S, T (X p) ∈ E) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ S →
      H.u p.2 (X p).1 = toC2 (Θ (T (X p))) := by
  have hall := h.swap.ae_agree hΘ (hT.comp continuous_swap) hag
    (hS.preimage continuous_swap)
    (fun _ hp => ⟨(hsub hp).2, (hsub hp).1⟩)
    (fun _ hp => hmem _ hp)
  have hswap : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact hswap.quasiMeasurePreserving.ae hall


/-- The normalized crossing map has inverse Lipschitz constant `4`. Haar
area on the product with its max norm is exactly Hausdorff measure of degree 2.
Consequently the same factor `16` controls all measurable and outer areas. -/
lemma area_distortion (h : Crossings G H X)
    {B : Set (ℝ × ℝ)} (hB : B ⊆ G.A ×ˢ H.A) :
    volume B ≤ 16 * volume ((fun p => r⁻¹ • X p) '' B) := by
  have hl : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ ((4 : ℝ≥0) : ℝ) * ‖r⁻¹ • X p - r⁻¹ • X q‖ := by
    intro p hp q hq
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h.pos),
      NNReal.coe_ofNat, ← mul_assoc, ← div_eq_mul_inv]
    apply le_of_mul_le_mul_left _ h.pos
    have hr := h.pos
    calc
      r * ‖p - q‖ ≤ 4 * ‖X p - X q‖ := by
        linarith only [(h.dist (hB hp) (hB hq)).1]
      _ = r * (4 / r * ‖X p - X q‖) := by field_simp
  obtain ⟨g, hgf, hgl⟩ := inverse_lip (f := fun p => r⁻¹ • X p) hl
  have harea := hgl.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [hausdorffMeasure_prod_real, hgf.image_image, ENNReal.rpow_two,
    show ((4 : ℝ≥0) : ℝ≥0∞) ^ 2 = 16 by norm_num] at harea
  exact harea

/-- If the rescaled square has only a small exceptional set then the
intersection array also loses little area. -/
lemma area_miss (h : Crossings G H X)
    (hd : volume {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ T (r • q) ∉ E} ≤ 1 / 2048) :
    volume ((G.A ×ˢ H.A) \ ((G.A ×ˢ H.A) ∩ X ⁻¹' (T ⁻¹' E))) ≤ 1 / 128 := by
  let B := (G.A ×ˢ H.A) \ ((G.A ×ˢ H.A) ∩ X ⁻¹' (T ⁻¹' E))
  have hsub : (fun p => r⁻¹ • X p) '' B ⊆ {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ T (r • q) ∉ E} := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h.pos), inv_mul_le_iff₀ h.pos,
        mul_comm]
      exact h.small p hp.1
    · rw [smul_inv_smul₀ h.pos.ne']
      exact fun hmem => hp.2 ⟨hp.1, hmem⟩
  calc
    volume B ≤ 16 * (1 / 2048) :=
      (h.area_distortion (B := B) sdiff_subset).trans
        (mul_le_mul' le_rfl ((measure_mono hsub).trans hd))
    _ ≤ 1 / 128 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      norm_num

/-- Compact approximation with a prescribed budget for all omitted pairs.
The null set here may contain the failures of both section identities. -/
private lemma compact_restrict {A S N : Set (ℝ × ℝ)} (hA : IsCompact A)
    (hS : IsClosed S) (hSA : S ⊆ A) (hm : volume (A \ S) ≤ 1 / 128)
    (hN : MeasurableSet N) (hn : volume N = 0) :
    ∃ K ⊆ S \ N, IsCompact K ∧ volume (A \ K) ≤ 1 / 64 := by
  have hf : volume (S \ N) ≠ ⊤ :=
    ne_top_of_le_ne_top hA.measure_lt_top.ne (measure_mono (sdiff_subset.trans hSA))
  obtain ⟨K, hK, hKc, hk⟩ :=
    (hS.measurableSet.diff hN).exists_isCompact_sdiff_lt hf
      (show (1 / 128 : ℝ≥0∞) ≠ 0 by norm_num)
  refine ⟨K, hK, hKc, ?_⟩
  have hsub : A \ K ⊆ ((A \ S) ∪ N) ∪ ((S \ N) \ K) := by
    intro p hp
    by_cases hs : p ∈ S
    · by_cases hn' : p ∈ N
      · exact Or.inl (Or.inr hn')
      · exact Or.inr ⟨⟨hs, hn'⟩, hp.2⟩
    · exact Or.inl (Or.inl ⟨hp.1, hs⟩)
  calc
    volume (A \ K) ≤ volume ((A \ S) ∪ N) + volume ((S \ N) \ K) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (volume (A \ S) + volume N) + volume ((S \ N) \ K) :=
      add_le_add (measure_union_le _ _) le_rfl
    _ ≤ 1 / 128 + 1 / 128 := by
      rw [hn, add_zero]
      exact add_le_add hm hk.le
    _ ≤ 1 / 64 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num

private lemma area_of_missing {K : Set (ℝ × ℝ)} (hsub : K ⊆ G.A ×ˢ H.A)
    (hmiss : volume ((G.A ×ˢ H.A) \ K) ≤ 1 / 64) : 1 / 2 ≤ volume K := by
  have hp : 1 ≤ volume (G.A ×ˢ H.A) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simpa only [one_mul] using mul_le_mul' G.length H.length
  have hsum := measure_union_le (μ := volume) K ((G.A ×ˢ H.A) \ K)
  rw [union_sdiff_cancel hsub] at hsum
  by_contra! hbad
  have hlo := (hp.trans hsum).trans (add_le_add hbad.le hmiss)
  have hhi : (1 / 2 : ℝ≥0∞) + 1 / 64 < 1 := by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  exact (not_lt_of_ge hlo) hhi

/-- Pass to a compact subset of the good hits. On it both targets agree
pointwise with the same physical map. -/
lemma compact_hits (h : Crossings G H X) (hE : IsCompact E) (hΘ : Continuous Θ)
    (hT : Continuous T) (hG : G.OnHits E Θ T) (hH : H.OnHits E Θ (fun p => T p.swap))
    (hd : volume {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ T (r • q) ∉ E} ≤ 1 / 2048) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ G.A ×ˢ H.A ∧ 1 / 2 ≤ volume K ∧
      volume ((G.A ×ˢ H.A) \ K) ≤ 1 / 64 ∧
      (∀ p ∈ K, T (X p) ∈ E) ∧
      (∀ p ∈ K, G.u p.1 (X p).2 = toC2 (Θ (T (X p)))) ∧
      (∀ p ∈ K, H.u p.2 (X p).1 = toC2 (Θ (T (X p)))) := by
  let S := (G.A ×ˢ H.A) ∩ X ⁻¹' (T ⁻¹' E)
  have hS : IsClosed S := h.continuousOn.preimage_isClosed_of_isClosed
    (G.compact.prod H.compact).isClosed (hE.isClosed.preimage hT)
  have hsub : S ⊆ G.A ×ˢ H.A := inter_subset_left
  have hmem : ∀ p ∈ S, T (X p) ∈ E := fun _ hp => hp.2
  have hfull : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ S →
      G.u p.1 (X p).2 = toC2 (Θ (T (X p))) ∧
      H.u p.2 (X p).1 = toC2 (Θ (T (X p))) := by
    filter_upwards [h.ae_agree hΘ hT hG hS hsub hmem,
      h.ae_agree_swap hΘ hT hH hS hsub hmem] with p hp hp' hs
    exact ⟨hp hs, hp' hs⟩
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfull)
  obtain ⟨K, hK, hKc, hmiss⟩ := compact_restrict (G.compact.prod H.compact) hS hsub
    (h.area_miss hd) hNm hN0
  have hKsub : K ⊆ G.A ×ˢ H.A := hK.trans (sdiff_subset.trans hsub)
  have hKa := area_of_missing hKsub hmiss
  have he (p : ℝ × ℝ) (hp : p ∈ K) :
      G.u p.1 (X p).2 = toC2 (Θ (T (X p))) ∧
      H.u p.2 (X p).1 = toC2 (Θ (T (X p))) := by
    by_contra hbad
    exact (hK hp).2 (hNsub (fun hf => hbad (hf (hK hp).1)))
  exact ⟨K, hKc, hKsub, hKa, hmiss, fun p hp => hmem p (hK hp).1,
    fun p hp => (he p hp).1, fun p hp => (he p hp).2⟩

end Crossings

/-- Assemble the two independent graph constructions once a rescaled chart
has small enough area loss. -/
theorem prepared_of_graphs (hE : IsCompact E) (hΘ : Continuous Θ)
    (A : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (hA : Continuous A)
    (hr : 0 < r) (hr' : r < 1 / 4) (hGc : G.OnSlice E A) (hHc : H.OnSlice E (fun q => A q.swap))
    (hG : G.OnHits E Θ A) (hH : H.OnHits E Θ (fun p => A p.swap))
    (hd : volume {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ A (r • q) ∉ E} ≤ 1 / 2048) :
    ∃ P : Prepared E Θ r C M, P.T = A ∧
      P.G.OnSlice E A ∧ P.H.OnSlice E (fun q => A q.swap) := by
  obtain ⟨X, hx⟩ := exists_crossings hr hr' (hGc.centered hr) (hHc.centered hr)
  obtain ⟨K, hK, hsub, harea, hmiss, hmem, hu, hv⟩ := hx.compact_hits hE hΘ hA hG hH hd
  exact ⟨{
    T := A
    G := G
    H := H
    cross := X
    small := hx.small
    eq_g := fun _ hp => hx.eq_g hp
    eq_h := fun _ hp => hx.eq_h hp
    lower := fun _ hp _ hq => (hx.dist hp hq).1
    upper := fun _ hp _ hq => (hx.dist hp hq).2
    K := K
    compact := hK
    sub := hsub
    area := harea
    missing := hmiss
    mem := hmem
    eq_u := hu
    eq_v := hv
  }, rfl, hGc, hHc⟩

end SmallParameterStandardMap.Rigidity.R11.ArcCharts
