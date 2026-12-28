/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Bidisk.Basis
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-! # Holomorphic correction of the two interpolation polynomials

On each vertical graph divide the difference by the product of the
horizontal factors. Compatibility removes all possible poles. The key
estimate uses the holomorphic function of the first coordinate on each
boundary slice. Repeated divided differences of this function give a
Newton interpolation bound with no inverse powers of the node separation.
-/

set_option autoImplicit false

noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Bidisk

open Metric Filter Set Topology
open scoped Classical

variable {r M C : ℝ} {A B : Finset ℝ} {g u h v : ℝ → ℂ → ℂ}
  {n : ℕ} {a b : ℝ} {x y : ℂ}

/-- Agreement at every simultaneous intersection in the unit bidisk.
The order of the coordinates is the same for both data sets. -/
def Compatible (A B : Finset ℝ) (g u h v : ℝ → ℂ → ℂ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
    g a y = x → h b x = y → u a y = v b x

/-- For the given slopes, one compatible crossing per pair suffices. -/
lemma compatible_of_crossing (G : IsFamily A g u r M C) (H : IsFamily B h v r M C)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, ∃ x y : ℂ,
      ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ g a y = x ∧ h b x = y ∧ u a y = v b x) :
    Compatible A B g u h v := by
  intro a ha b hb x y hx hy hg hh
  obtain ⟨x', y', hx', hy', hg', hh', hv⟩ := hcross a ha b hb
  have h₁ := G.slope a ha y (mem_two_of_le_one hy.le) y' (mem_two_of_le_one hy'.le)
  have h₂ := H.slope b hb x (mem_two_of_le_one hx.le) x' (mem_two_of_le_one hx'.le)
  rw [hg, hg'] at h₁
  rw [hh, hh'] at h₂
  have heqx : x = x' := sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  have heqy : y = y' := sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  rwa [heqx, heqy]

section Removal

variable {f t : ℂ → ℂ} {s : ℂ}

/-- A divided difference of a strict contraction has norm less than one
also at its center, where the divided difference is the derivative. -/
private lemma dslope_ne_one
    (hlip : ∀ z ∈ ball (0 : ℂ) 2, ∀ w ∈ ball (0 : ℂ) 2,
      ‖t z - t w‖ ≤ (1 / 16) * ‖z - w‖)
    (hs : s ∈ ball (0 : ℂ) 2) (hy : y ∈ ball (0 : ℂ) 2) :
    1 - dslope t s y ≠ 0 := by
  have hbound : ‖dslope t s y‖ ≤ 1 / 16 := by
    rcases eq_or_ne y s with rfl | hne
    · rw [dslope_same]
      exact norm_deriv_le_of_lip' (by norm_num)
        ((isOpen_ball.eventually_mem hs).mono fun z hz => hlip z hz _ hs)
    · rw [dslope_of_ne _ hne, slope_def_field, norm_div,
        div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
      exact hlip y hy s hs
  apply sub_ne_zero.mpr
  intro heq
  rw [← heq, norm_one] at hbound
  norm_num at hbound

/-- Divide by a single graph factor `y - t y`. At a fixed point both the
numerator and denominator have a linear factor, and dividing it out from
the denominator leaves the nonvanishing function `1 - dslope t s`. -/
private lemma divide_one (hf : DifferentiableOn ℂ f (ball 0 2))
    (ht : DifferentiableOn ℂ t (ball 0 2))
    (hlip : ∀ z ∈ ball (0 : ℂ) 2, ∀ w ∈ ball (0 : ℂ) 2,
      ‖t z - t w‖ ≤ (1 / 16) * ‖z - w‖)
    (hzero : ∀ z ∈ ball (0 : ℂ) 2, t z = z → f z = 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 2) ∧
      ∀ z ∈ ball (0 : ℂ) 2, q z * (z - t z) = f z := by
  by_cases h : ∃ s ∈ ball (0 : ℂ) 2, t s = s
  · obtain ⟨s, hs, hts⟩ := h
    have hn := isOpen_ball.mem_nhds hs
    refine ⟨fun z => dslope f s z / (1 - dslope t s z), ?_, ?_⟩
    · exact ((Complex.differentiableOn_dslope hn).mpr hf).fun_div
        ((differentiableOn_const _).fun_sub ((Complex.differentiableOn_dslope hn).mpr ht))
        (fun _ hz => dslope_ne_one hlip hs hz)
    · intro z hz
      have hid : z - t z = (1 - dslope t s z) * (z - s) := by
        rw [sub_mul, one_mul, mul_comm (dslope t s z), ← smul_eq_mul, sub_smul_dslope, hts]
        ring
      rw [hid, ← mul_assoc, div_mul_cancel₀ _ (dslope_ne_one hlip hs hz), mul_comm,
        ← smul_eq_mul, sub_smul_dslope_of_zero (hzero s hs hts)]
  · have hne : ∀ z ∈ ball (0 : ℂ) 2, z - t z ≠ 0 :=
      fun z hz => sub_ne_zero.mpr fun heq => h ⟨z, hz, heq.symm⟩
    exact ⟨fun z => f z / (z - t z), hf.fun_div (differentiableOn_id.fun_sub ht) hne,
      fun z hz => div_mul_cancel₀ _ (hne z hz)⟩

/-- Divide by the product one factor at a time. Distinctness at every
point ensures that the remaining zeros survive each division. -/
private lemma divide_product {T : ℝ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 2))
    (hd : ∀ b ∈ B, DifferentiableOn ℂ (T b) (ball 0 2))
    (hlip : ∀ b ∈ B, ∀ z ∈ ball (0 : ℂ) 2, ∀ w ∈ ball (0 : ℂ) 2,
      ‖T b z - T b w‖ ≤ (1 / 16) * ‖z - w‖)
    (hinj : ∀ z ∈ ball (0 : ℂ) 2, InjOn (fun b => T b z) (↑B : Set ℝ))
    (hzero : ∀ b ∈ B, ∀ z ∈ ball (0 : ℂ) 2, T b z = z → f z = 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 2) ∧
      ∀ z ∈ ball (0 : ℂ) 2, q z * (∏ b ∈ B, (z - T b z)) = f z := by
  induction B using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, fun z _ => by rw [Finset.prod_empty, mul_one]⟩
  | @insert b B hb ih =>
    have hb' := Finset.mem_insert_self b B
    obtain ⟨w, hw, he⟩ := divide_one hf (hd b hb') (hlip b hb') (hzero b hb')
    have hzero' : ∀ c ∈ B, ∀ z ∈ ball (0 : ℂ) 2, T c z = z → w z = 0 := by
      intro c hc z hz hcz
      have hc' : c ∈ insert b B := Finset.mem_insert_of_mem hc
      have hne : z - T b z ≠ 0 := by
        apply sub_ne_zero.mpr
        exact fun heq => (hinj z hz).ne hc' hb' (ne_of_mem_of_not_mem hc hb) (hcz.trans heq)
      exact (mul_eq_zero.mp ((he z hz).trans (hzero c hc' z hz hcz))).resolve_right hne
    obtain ⟨q, hq, hq'⟩ := ih hw (fun c hc => hd c (Finset.mem_insert_of_mem hc))
      (fun c hc => hlip c (Finset.mem_insert_of_mem hc))
      (fun z hz => (hinj z hz).mono fun _ hc => Finset.mem_insert_of_mem hc) hzero'
    refine ⟨q, hq, fun z hz => ?_⟩
    rw [Finset.prod_insert hb, mul_comm (z - T b z), ← mul_assoc,
      hq' z hz, he z hz]

end Removal

/-- A holomorphic quotient on every vertical graph, with the removable
values at the crossings included in the defining identity. -/
private lemma exists_trace (G : IsFamily A g u r M C) (H : IsFamily B h v r M C)
    (S : Scale r M C) (hc : Compatible A B g u h v) (ha : a ∈ A) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 2) ∧
      ∀ z ∈ ball (0 : ℂ) 2, q z * divisor B h (z, g a z) =
        u a z - lagrange B h v (z, g a z) := by
  let T (b : ℝ) (z : ℂ) := h b (g a z)
  have hm := G.g_mem S ha
  have hf : DifferentiableOn ℂ (fun z => u a z - lagrange B h v (z, g a z)) (ball 0 2) :=
    (G.u_diff a ha).fun_sub ((H.diff_lagrange S).fun_comp
      (differentiableOn_id.prodMk (G.g_diff a ha)) fun _ hz =>
        mem_bidisk_iff.mpr ⟨mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp (hm hz)⟩)
  refine divide_product (T := T) (B := B) hf ?_ ?_ ?_ ?_
  · exact fun b hb => (H.g_diff b hb).fun_comp (G.g_diff a ha) hm
  · intro b hb z hz w hw
    exact (H.slope b hb _ (hm hz) _ (hm hw)).trans
      (by linarith [G.slope a ha z hz w hw])
  · exact fun _ hz => H.inj S (hm hz)
  · intro b hb z hz hzero
    change h b (g a z) = z at hzero
    have h₁ := (G.g_bound a ha z hz).trans_lt S.mr_lt
    have h₂ : ‖z‖ < 1 := hzero ▸ (H.g_bound b hb _ (hm hz)).trans_lt S.mr_lt
    have he := H.lagrange_apply S hb (hm hz)
    rw [hzero] at he
    exact sub_eq_zero.mpr ((hc a ha b hb _ _ h₁ h₂ rfl hzero).trans he.symm)

section Newton

variable {F : ℂ → ℂ → ℂ} {D : ℝ} {d : ℝ → ℂ → ℂ} {s : Finset ℝ}

/-- The maximum principle on the unit disk, including the boundary. -/
private lemma bound_on_disk {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ D) (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ D := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := 1))
    (hf.diffContOnCl_ball (closedBall_subset_ball (by norm_num)))
  · exact fun z hz => hb z (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz))
  · rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr hx

/-- Subtract the value at a small node and divide by the corresponding
linear factor. The outer circle stays fixed through all the divisions. -/
private lemma bound_dslope {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ D) (hy : ‖y‖ ≤ 1 / 4) (hx : ‖x‖ ≤ 1) :
    ‖dslope f y x‖ ≤ 4 * D := by
  have hy' : ‖y‖ ≤ 1 := by linarith
  apply bound_on_disk
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_two_of_le_one hy'))).mpr hf)
    _ hx
  intro z hz
  have hdist : 1 / 2 ≤ ‖z - y‖ := le_trans (by linarith) (norm_sub_norm_le _ _)
  have hmul := (norm_sub_le (f z) (f y)).trans (add_le_add (hb z hz.le) (hb y hy'))
  rw [← sub_smul_dslope, norm_smul] at hmul
  linarith [mul_le_mul_of_nonneg_right hdist (norm_nonneg (dslope f y z))]

/-- Holomorphic data `d` on the graphs which, on each slice `‖y‖ = 1`,
are the values of the same holomorphic function `F y` at the moving nodes. -/
private structure BoundaryData (s : Finset ℝ) (g d : ℝ → ℂ → ℂ)
    (F : ℂ → ℂ → ℂ) (D : ℝ) : Prop where
  diff : ∀ a ∈ s, DifferentiableOn ℂ (d a) (ball 0 2)
  slice : ∀ y : ℂ, ‖y‖ = 1 → DifferentiableOn ℂ (F y) (ball 0 2)
  bound : ∀ y : ℂ, ‖y‖ = 1 → ∀ x : ℂ, ‖x‖ ≤ 1 → ‖F y x‖ ≤ D
  eq : ∀ a ∈ s, ∀ y : ℂ, ‖y‖ = 1 → F y (g a y) = d a y

/-- One Newton step on the data and the common boundary functions. -/
private lemma BoundaryData.step (T : BoundaryData (insert a s) g d F D)
    (G : IsFamily A g u r M C) (S : Scale r M C) (ha : a ∉ s)
    (hs : insert a s ⊆ A) :
    BoundaryData s g (fun b z => (d b z - d a z) / (g b z - g a z))
      (fun y => dslope (F y) (g a y)) (4 * D) := by
  have ha' := Finset.mem_insert_self a s
  have hne : ∀ b ∈ s, ∀ z ∈ ball (0 : ℂ) 2, g b z ≠ g a z :=
    fun b hb z hz => (G.inj S hz).ne (hs (Finset.mem_insert_of_mem hb))
      (hs ha') (ne_of_mem_of_not_mem hb ha)
  have hsmall (y : ℂ) (hy : ‖y‖ = 1) : ‖g a y‖ ≤ 1 / 4 :=
    G.g_small S (hs ha') (mem_two_of_le_one hy.le)
  constructor
  · intro b hb
    have hb' : b ∈ insert a s := Finset.mem_insert_of_mem hb
    exact ((T.diff b hb').fun_sub (T.diff a ha')).fun_div
      ((G.g_diff b (hs hb')).fun_sub (G.g_diff a (hs ha')))
      fun z hz => sub_ne_zero.mpr (hne b hb z hz)
  · intro y hy
    have hm := G.g_mem S (hs ha') (mem_two_of_le_one hy.le)
    exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hm)).mpr (T.slice y hy)
  · exact fun y hy _ hx => bound_dslope (T.slice y hy) (T.bound y hy) (hsmall y hy) hx
  · intro b hb y hy
    rw [dslope_of_ne _ (hne b hb y (mem_two_of_le_one hy.le)), slope_def_field,
      T.eq b (Finset.mem_insert_of_mem hb) y hy, T.eq a ha' y hy]

private lemma newton_estimate {p q t : ℂ} (hp : ‖p‖ ≤ D) (ht : ‖t‖ ≤ 2)
    (hq : ‖q‖ ≤ 9 ^ n * (4 * D)) : ‖p + t * q‖ ≤ 9 ^ (n + 1) * D := by
  have hD := (norm_nonneg _).trans hp
  have hpow : D ≤ 9 ^ n * D := le_mul_of_one_le_left hD (one_le_pow₀ (by norm_num))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, pow_succ]
  exact (add_le_add hp (mul_le_mul ht hq (norm_nonneg _) (by norm_num))).trans (by linarith)

/-- Interpolation by repeated subtraction and division. Every step only
uses separation to obtain a nonzero denominator for the graph data. The
bound is measured on boundary slices and does not involve that denominator. -/
private lemma newton (G : IsFamily A g u r M C) (S : Scale r M C)
    (hs : s ⊆ A) (T : BoundaryData s g d F D) :
    ∃ P : ℂ × ℂ → ℂ, DifferentiableOn ℂ P (ball 0 2) ∧
      (∀ a ∈ s, ∀ z ∈ ball (0 : ℂ) 2, P (g a z, z) = d a z) ∧
      ∀ y : ℂ, ‖y‖ = 1 → ∀ x : ℂ, ‖x‖ ≤ 1 → ‖P (x, y)‖ ≤ 9 ^ s.card * D := by
  induction s using Finset.induction_on generalizing d F D with
  | empty =>
    have hD := (norm_nonneg _).trans (T.bound 1 norm_one 0 (by simp))
    exact ⟨fun _ => 0, differentiableOn_const _, by simp, fun _ _ _ _ => by simpa using hD⟩
  | @insert a s ha ih =>
    have ha' := Finset.mem_insert_self a s
    have haA := hs ha'
    obtain ⟨Q, hQ, heQ, hbQ⟩ := ih (fun _ hb => hs (Finset.mem_insert_of_mem hb))
      (T.step G S ha hs)
    refine ⟨fun p => d a p.2 + (p.1 - g a p.2) * Q p, ?_, ?_, ?_⟩
    · exact (diff_from_second (T.diff a ha')).fun_add
        ((differentiable_fst.differentiableOn.fun_sub
          (diff_from_second (G.g_diff a haA))).fun_mul hQ)
    · intro b hb z hz
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · simp
      · have hne : g b z ≠ g a z := (G.inj S hz).ne (hs hb) haA
          (ne_of_mem_of_not_mem hbs ha)
        dsimp
        rw [heQ b hbs z hz, mul_div_cancel₀ _ (sub_ne_zero.mpr hne), add_sub_cancel]
    · intro y hy x hx
      have hgy := (G.g_bound a haA y (mem_two_of_le_one hy.le)).trans S.mr_lt.le
      rw [Finset.card_insert_of_notMem ha]
      apply newton_estimate _ _ (hbQ y hy x hx)
      · rw [← T.eq a ha' y hy]
        exact T.bound y hy _ hgy
      · exact (norm_sub_le _ _).trans (by dsimp; linarith)

end Newton

/-- The correcting polynomial in the first variable. On each vertical graph,
multiplying it by the horizontal product exactly supplies the amount missing
from the horizontal Lagrange polynomial. -/
lemma exists_correction (G : IsFamily A g u r M C) (H : IsFamily B h v r M C)
    (S : Scale r M C) (hn : 1 ≤ n) (hA : A.card = n) (hB : B.card = n)
    (hc : Compatible A B g u h v) :
    ∃ P : ℂ × ℂ → ℂ, DifferentiableOn ℂ P (ball 0 2) ∧
      (∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 2, P (g a z, z) * divisor B h (z, g a z) =
        u a z - lagrange B h v (z, g a z)) ∧
      ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖P (x, y)‖ ≤ (144 * M * C / r) ^ n := by
  have he : ∀ a ∈ A, ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 2) ∧
      ∀ z ∈ ball (0 : ℂ) 2, q z * divisor B h (z, g a z) =
        u a z - lagrange B h v (z, g a z) :=
    fun _ ha => exists_trace G H S hc ha
  choose! d hd heq using he
  have T : BoundaryData A g d (circleQuotient A B g u h v) ((16 * M * C / r) ^ n) := by
    refine ⟨hd, fun _ hy => diff_circleQuotient G H S hy,
      fun _ hy _ hx => norm_circleQuotient_le G H S hn hA hB hy hx, ?_⟩
    intro a ha y hy
    have hy' := mem_two_of_le_one hy.le
    have hne := H.divisor_ne S hy (G.g_mem S ha hy')
    rw [circleQuotient, G.lagrange_apply S ha hy', div_eq_iff hne]
    exact (heq a ha y hy').symm
  obtain ⟨P, hP, heP, hbP⟩ := newton G S (Finset.Subset.refl A) T
  refine ⟨P, hP, ?_, ?_⟩
  · intro a ha z hz
    rw [heP a ha z hz, heq a ha z hz]
  · intro x y hx hy
    have hbound : ‖P (x, y)‖ ≤ 9 ^ A.card * (16 * M * C / r) ^ n :=
      bound_on_disk (diff_second hP (hx.trans_lt (by norm_num)))
        (fun z hz => hbP z hz x hx) hy
    refine hbound.trans_eq ?_
    rw [hA, ← mul_pow]
    congr 1
    ring

end SmallParameterStandardMap.Rigidity.R11.Bidisk
