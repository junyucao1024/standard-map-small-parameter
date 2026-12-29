module

public import SmallParameterStandardMap.Convergence.R22.Step6a2a1_RowColAnchors

@[expose] public section

/-!
# R22 Step 6a2a2: Inner-Arm Valley Motion `B_z^β` & Split Outer-Arm Motion (`R21` L29, `R22` L53–60, L97)

Builds the deterministic inner-arm and split outer-arm deep motions for any main array entry
`(r, c) ≤ M_idx` and either side `isP : Bool` under `GoodTwoPeakOmega`:
1. `holo_vec_schwarz_bound`: Schwarz-Cauchy bound `norm2C (f t) ≤ 4 * ‖t‖ / R_big` for holomorphic
   `f : ℂ → ℂ × ℂ` vanishing at `0` with `norm2C ≤ 1` on `closedBall 0 R_big`.
2. `inner_arm_B_z_bounds`: builds `Z_in n` and `B_z^x(t) = e^x (Z_in n)'(t)` analytic on
   `ball 0 (exp ((5/6) x + (4/3) κ x))`, real on `ℝ`, exact `B_z^x(0) = W_z^J`, uniform decay
   `≤ exp (-(15/6) κ x)` on `closedBall 0 (exp ((5/6) x))`, Schwarz bound `4 * ‖t‖ * exp (-(5/6) x)`
   on `closedBall 0 (exp ((4/5) x))`, and polynomial bound `norm2 W_z^J ≤ C_W * (2 + x)^C_W`.
3. `split_outer_arm_motion`: builds the split `x`-outer arm `DeepArmMotionOutput` on `[J_peak, o_J]`
   with `splitIdx = (J_peak - a_J).natAbs`, guaranteeing `a_J` is an exact block boundary.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! On a directed arm, distance from the peak parametrizes the entire
integer segment. Each prefix is the segment to its last date. -/
namespace ArmDate

variable {J a o t : ℤ} {dir : Bool} {i j : ℕ}

theorem split_order (h : if dir then o < a ∧ a < J else J < a ∧ a < o) :
    (if dir then a < J else J < a) ∧ (if dir then o < J else J < o) ∧
    (J - a).natAbs ≤ (J - o).natAbs := by
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

theorem endpoint (h : if dir then a < J else J < a) :
    (if dir then J - ((J - a).natAbs : ℤ) else J + ((J - a).natAbs : ℤ)) = a := by
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

theorem zero (h : if dir then 0 < J else J < 0) :
    (if dir then J - (J.natAbs : ℤ) else J + (J.natAbs : ℤ)) = 0 := by
  simpa only [sub_zero] using endpoint (a := 0) h

theorem nonzero (h : if dir then a < J else J < a) : (J - a).natAbs ≠ 0 := by
  rw [Ne, Int.natAbs_eq_zero, sub_eq_zero]
  split at h
  · exact h.ne'
  · exact h.ne

theorem prefix_mem (J : ℤ) (dir : Bool) (h : i ≤ j) :
    let u := if dir then J - (i : ℤ) else J + (i : ℤ)
    let v := if dir then J - (j : ℤ) else J + (j : ℤ)
    min J v ≤ u ∧ u ≤ max J v := by
  have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg i
  have hij : (i : ℤ) ≤ j := Int.ofNat_le.mpr h
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨(min_le_left ..).trans (le_add_of_nonneg_right hi),
      (add_le_add_right hij J).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (sub_le_sub_left hij J),
      (sub_le_self J hi).trans (le_max_left ..)⟩

theorem mem (h : if dir then a < J else J < a) (hj : j ≤ (J - a).natAbs) :
    let u := if dir then J - (j : ℤ) else J + (j : ℤ)
    min J a ≤ u ∧ u ≤ max J a := by
  simpa only [endpoint h] using prefix_mem J dir hj

theorem mem_zero (h : if dir then 0 < J else J < 0) (hj : j ≤ J.natAbs) :
    let u := if dir then J - (j : ℤ) else J + (j : ℤ)
    min 0 J ≤ u ∧ u ≤ max 0 J := by
  simpa only [zero h, min_comm J 0, max_comm J 0] using prefix_mem J dir hj

theorem remaining (h : if dir then a < J else J < a) (hj : j ≤ (J - a).natAbs) :
    let u := if dir then J - (j : ℤ) else J + (j : ℤ)
    (u - a).natAbs = (J - a).natAbs - j := by
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

theorem block (J : ℤ) (dir : Bool) (h : i ≤ j) {t : ℤ} :
    let u := if dir then J - (i : ℤ) else J + (i : ℤ)
    let v := if dir then J - (j : ℤ) else J + (j : ℤ)
    t ∈ Set.Icc (min u v) (max u v) →
    (min J t ≤ u ∧ u ≤ max J t) ∧
    ∃ l ≤ j, (if dir then J - (l : ℤ) else J + (l : ℤ)) = t := by
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;> intro ht
  · rw [min_eq_left (by omega), max_eq_right (by omega)] at ht
    exact ⟨⟨(min_le_left ..).trans (le_add_of_nonneg_right (Int.natCast_nonneg _)),
      ht.1.trans (le_max_right ..)⟩, (t - J).toNat, by omega, by omega⟩
  · rw [min_eq_right (by omega), max_eq_left (by omega)] at ht
    exact ⟨⟨(min_le_right ..).trans ht.2, (sub_le_self J (Int.natCast_nonneg _)).trans
      (le_max_left ..)⟩, (J - t).toNat, by omega, by omega⟩

theorem subinterval {b c x y : ℤ}
    (hx : min b c ≤ x ∧ x ≤ max b c) (hy : min b c ≤ y ∧ y ≤ max b c)
    (ht : t ∈ Set.Icc (min x y) (max x y)) : t ∈ Set.Icc (min b c) (max b c) :=
  ⟨(le_min hx.1 hy.1).trans ht.1, ht.2.trans (max_le hx.2 hy.2)⟩

theorem outer {o : ℤ} (ht : min J o ≤ t ∧ t ≤ max J o) :
    min (min 0 J) o ≤ t ∧ t ≤ max (max 0 J) o :=
  ⟨(min_le_min (min_le_right 0 J) le_rfl).trans ht.1,
    ht.2.trans (max_le_max (le_max_right 0 J) le_rfl)⟩

/-- The peak, split and endpoint of the chosen arm are J, a and o.
The other arm has the corresponding dates K, b and p. -/
structure ArmOrder (outward inward : Bool) (o a J K b p : ℤ) : Prop where
  split : if outward then o < a ∧ a < J else J < a ∧ a < o
  inward_sign : if inward then 0 < J else J < 0
  side : if outward then J ≤ b else b ≤ J
  outside : min o p ≤ min J o ∧ max J o ≤ max o p
  inside : min o p ≤ min J 0 ∧ max J 0 ≤ max o p
  to_split : min a b ≤ min J a ∧ max J a ≤ max a b
  far : ∀ t ∈ Set.Icc (min J a) (max J a), (K - b).natAbs ≤ (t - b).natAbs

private theorem both_arms {o a J K b p : ℤ}
    (h : o < a ∧ a < J ∧ J < 0 ∧ 0 < K ∧ K < b ∧ b < p) :
    ArmOrder true false o a J K b p ∧ ArmOrder false true p b K J a o := by
  obtain ⟨hoa, haJ, hJ, hK, hKb, hbp⟩ := h
  have hoJ := hoa.le.trans haJ.le
  have hJK := hJ.le.trans hK.le
  have hKp := hKb.le.trans hbp.le
  have ho0 := hoJ.trans hJ.le
  have h0p := hK.le.trans hKp
  have hJb := hJK.trans hKb.le
  have haK := haJ.le.trans hJK
  have hop := ho0.trans h0p
  have hab := haK.trans hKb.le
  constructor
  · refine ⟨⟨hoa, haJ⟩, hJ, hJb, ?_, ?_, ?_, ?_⟩
    · rw [min_eq_left hop, max_eq_right hop, min_eq_right hoJ, max_eq_left hoJ]
      exact ⟨le_rfl, hJ.le.trans h0p⟩
    · rw [min_eq_left hop, max_eq_right hop, min_eq_left hJ.le, max_eq_right hJ.le]
      exact ⟨hoJ, h0p⟩
    · rw [min_eq_left hab, max_eq_right hab, min_eq_right haJ.le, max_eq_left haJ.le]
      exact ⟨le_rfl, hJb⟩
    · intro t ht
      have htK := ht.2.trans (max_le hJK haK)
      rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_nonpos (sub_nonpos.mpr hKb.le), abs_of_nonpos (sub_nonpos.mpr (htK.trans hKb.le))]
      exact neg_le_neg (sub_le_sub_right htK b)
  · refine ⟨⟨hKb, hbp⟩, hK, haK, ?_, ?_, ?_, ?_⟩
    · rw [min_eq_right hop, max_eq_left hop, min_eq_left hKp, max_eq_right hKp]
      exact ⟨ho0.trans hK.le, le_rfl⟩
    · rw [min_eq_right hop, max_eq_left hop, min_eq_right hK.le, max_eq_left hK.le]
      exact ⟨ho0, hKp⟩
    · rw [min_eq_right hab, max_eq_left hab, min_eq_left hKb.le, max_eq_right hKb.le]
      exact ⟨haK, le_rfl⟩
    · intro t ht
      have hJt := (le_min hJK hJb).trans ht.1
      rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_nonneg (sub_nonneg.mpr haJ.le), abs_of_nonneg (sub_nonneg.mpr (haJ.le.trans hJt))]
      exact sub_le_sub_right hJt a

theorem order (isP : Bool) {left : Bool} {oP aP tP tQ aQ oQ : ℤ}
    (h : if left then oP < aP ∧ aP < tP ∧ tP < 0 ∧ 0 < tQ ∧ tQ < aQ ∧ aQ < oQ
      else oQ < aQ ∧ aQ < tQ ∧ tQ < 0 ∧ 0 < tP ∧ tP < aP ∧ aP < oP) :
    ArmOrder (if isP then left else !left) (if isP then !left else left)
      (if isP then oP else oQ) (if isP then aP else aQ) (if isP then tP else tQ)
      (if isP then tQ else tP) (if isP then aQ else aP) (if isP then oQ else oP) := by
  cases isP <;> cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact (both_arms h).1
  · exact (both_arms h).2
  · exact (both_arms h).2
  · exact (both_arms h).1

theorem pair_min (i : Bool) (a b : ℤ) :
    min (if i then a else b) (if i then b else a) = min a b := by
  cases i
  · exact min_comm b a
  · rfl

theorem pair_max (i : Bool) (a b : ℤ) :
    max (if i then a else b) (if i then b else a) = max a b := by
  cases i
  · exact max_comm b a
  · rfl

theorem inward_date {J a : ℤ} {dir : Bool} {j : ℕ}
    (h : if dir then a < J else J < a) (hj : j ≤ (J - a).natAbs) :
    (if dir then J - (j : ℤ) else J + (j : ℤ)) = inwardDate a dir ((J - a).natAbs - j) := by
  rw [inwardDate, Int.natCast_sub hj]
  have he := endpoint h
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢ <;> omega

end ArmDate

/-! ## 1. Vector Schwarz-Cauchy Helper -/

private lemma holo_vec_schwarz_bound {R_sm R_big R_open : ℝ} (hRsm : 0 < R_sm) (hRbig : 0 < R_big)
    (hRgap : R_sm ≤ R_big / 2) (hRopen : R_big < R_open)
    {f : ℂ → ℂ × ℂ} (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R_open))
    (hf0 : f 0 = (0, 0)) (hf_bd : ∀ w ∈ closedBall (0 : ℂ) R_big, norm2C (f w) ≤ 1)
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) R_sm) :
    norm2C (f t) ≤ 4 * ‖t‖ / R_big := by
  have hcb_in : closedBall (0 : ℂ) R_big ⊆ ball (0 : ℂ) R_open := closedBall_subset_ball hRopen
  have hcoord : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball (0 : ℂ) R_open) →
      g 0 = 0 → (∀ w ∈ closedBall (0 : ℂ) R_big, ‖g w‖ ≤ 1) → ‖g t‖ ≤ 2 * ‖t‖ / R_big := by
    intro g hg_d hg0 hg_bd
    have hder_bd : ∀ w ∈ closedBall (0 : ℂ) R_sm, ‖deriv g w‖ ≤ 2 / R_big := fun w hw => by
      have hw_le : ‖w‖ ≤ R_sm := by simpa [mem_closedBall, dist_zero_right] using hw
      have hsub : closedBall w (R_big / 2) ⊆ closedBall (0 : ℂ) R_big := fun z hz => by
        rw [mem_closedBall, dist_zero_right]; rw [mem_closedBall, dist_eq_norm] at hz
        calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
          _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ R_big / 2 + R_sm := add_le_add hz hw_le
          _ ≤ R_big := by linarith
      have hgd' : DiffContOnCl ℂ g (ball w (R_big / 2)) :=
        ⟨hg_d.mono (fun z hz => hcb_in (hsub (ball_subset_closedBall hz))),
          hg_d.continuousOn.mono (fun z hz => hcb_in (hsub (closure_ball_subset_closedBall hz)))⟩
      have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hRbig) hgd'
        (fun z hz => hg_bd z (hsub (sphere_subset_closedBall hz)))
      simpa [div_div_eq_mul_div] using hc
    have hlip := (convex_closedBall (0 : ℂ) R_sm).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hg_d.differentiableAt (isOpen_ball.mem_nhds
        (hcb_in (closedBall_subset_closedBall (by linarith) hw))))
      hder_bd (mem_closedBall_self hRsm.le) ht
    rw [hg0, sub_zero, sub_zero] at hlip
    simpa [div_mul_eq_mul_div] using hlip
  have hfst : ∀ u : ℂ × ℂ, ‖u.1‖ ≤ norm2C u := fun u => by
    unfold norm2C; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u.2‖])
  have hsnd : ∀ u : ℂ × ℂ, ‖u.2‖ ≤ norm2C u := fun u => by
    unfold norm2C; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u.1‖])
  have hadd : ∀ u : ℂ × ℂ, norm2C u ≤ ‖u.1‖ + ‖u.2‖ := fun u => by
    unfold norm2C; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg u.1, norm_nonneg u.2]⟩
  have hc1 := hcoord (fun w => (f w).1) (differentiableOn_fst.comp hf_diff (mapsTo_image _ _))
    (congrArg Prod.fst hf0) (fun w hw => (hfst _).trans (hf_bd w hw))
  have hc2 := hcoord (fun w => (f w).2) (differentiableOn_snd.comp hf_diff (mapsTo_image _ _))
    (congrArg Prod.snd hf0) (fun w hw => (hsnd _).trans (hf_bd w hw))
  calc norm2C (f t) ≤ ‖(f t).1‖ + ‖(f t).2‖ := hadd _
    _ ≤ 2 * ‖t‖ / R_big + 2 * ‖t‖ / R_big := add_le_add hc1 hc2
    _ = 4 * ‖t‖ / R_big := by ring

/-! ## 2. Inner-Arm Single-Step Helpers -/

private lemma inner_W_z_norm_bound {d_plus d_minus h_mult b : ℝ → ℝ} {C C_B C_tr0 : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    (hCB : 1 ≤ C_B) (hCtr0 : 1 ≤ C_tr0)
    (hT_unif : ∀ {α : Type} (DR : α → Matrix (Fin 2) (Fin 2) ℝ) (orb : ℤ → α) (H : ℤ → ℝ)
      (e : ℤ → ℝ × ℝ) (o₁ o₂ a b : ℤ) (m : ℝ), a ≤ b →
      (∀ t ∈ Set.Icc a b, (DR (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
        matApp (DR (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1)) →
      (∀ t ∈ Set.Icc a b, eucOpNorm (DR (orb t)) ≤ 2 * C_B * (2 + (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)) ^ (2 * C_B)) →
      (∀ t ∈ Set.Icc a b, ((min (t - o₁).natAbs (t - o₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 1 * H t) →
      (∀ t ∈ Set.Icc a b, m ≤ H t) →
      ∀ i ∈ Set.Icc a b, ∀ j ∈ Set.Icc a b,
        eucOpNorm (transferMat DR orb i j) ≤ C_tr0 * (2 + |m|) ^ C_tr0 * Real.exp (H i + H j - 2 * m))
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {o₁ o₂ J : ℤ} {v : ℝ × ℝ} {x : ℝ}
    (hx : 1 ≤ x) (hcons : IsConsistentSectionOrbit F k orb h e)
    (hv1 : norm2 v = 1) (hd1 : 1 / Real.sqrt 2 ≤ det2 (e J) v)
    (hJ_oo : min o₁ o₂ ≤ min J 0 ∧ max J 0 ≤ max o₁ o₂)
    (hstep : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ C_B * (2 + (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)) ^ C_B)
    (hend : ∀ t : ℤ, min o₁ o₂ ≤ t → t ≤ max o₁ o₂ →
      ((min (t - o₁).natAbs (t - o₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ x + h t)
    (hnn : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → 0 ≤ h t) :
    let C_W : ℝ := max (2 * Real.sqrt 2 * C_tr0) 1
    norm2 (matApp (transferMat (F.sec k).returnDeriv orb J 0)
      ((Real.exp (-(h J)) / det2 (e J) v) • v)) ≤ C_W * (2 + x) ^ C_W := by
  intro C_W
  have hT0 := hT_unif (F.sec k).returnDeriv orb (fun t => h t + x) e o₁ o₂ (min J 0) (max J 0) x min_le_max
    (fun t _ => ⟨(hcons.2 t).2.2.2.1, (hcons.2 t).2.2.2.2.1, by
      have h1 := (hcons.2 t).2.2.2.2.2.1; rwa [show h (t + 1) - h t = (h (t + 1) + x) - (h t + x) by ring] at h1⟩)
    (fun t _ => (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans (by
      have hs := hstep t
      have hm_nn : (0 : ℝ) ≤ min ((t - o₁).natAbs : ℝ) ((t - o₂).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 + min _ _) (by linarith : C_B ≤ 2 * C_B)
      calc 2 * (F.sec k).stepBound (orb t) ≤ (2 * C_B) * (2 + min _ _) ^ C_B := by linarith
        _ ≤ (2 * C_B) * (2 + min _ _) ^ (2 * C_B) := mul_le_mul_of_nonneg_left hpow (by linarith)))
    (fun t ht => by
      have he := hend t (hJ_oo.1.trans ht.1) (ht.2.trans hJ_oo.2)
      rwa [one_mul, add_comm (h t)])
    (fun t ht => by
      rw [min_comm, max_comm] at ht
      exact le_add_of_nonneg_left (hnn t ht.1 ht.2))
    J ⟨min_le_left _ _, le_max_left _ _⟩ 0 ⟨min_le_right _ _, le_max_right _ _⟩
  rw [hcons.1, zero_add, abs_of_pos (by linarith : 0 < x)] at hT0
  have hd_pos : 0 < det2 (e J) v := lt_of_lt_of_le (by positivity) hd1
  have hmul : norm2 (matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v) • v)) ≤
      eucOpNorm (transferMat (F.sec k).returnDeriv orb J 0) * (Real.exp (-(h J)) * (det2 (e J) v)⁻¹) := by
    rw [← div_eq_mul_inv]
    calc norm2 _ ≤ eucOpNorm _ * norm2 ((Real.exp (-(h J)) / det2 (e J) v) • v) := norm2_matApp_le_eucOpNorm _ _
      _ = eucOpNorm _ * (Real.exp (-(h J)) / det2 (e J) v) := by
          rw [norm2_smul, hv1, mul_one, abs_of_pos (div_pos (Real.exp_pos _) hd_pos)]
  have hd_inv : (det2 (e J) v)⁻¹ ≤ Real.sqrt 2 := by rw [one_div] at hd1; exact inv_le_of_inv_le₀ (by positivity) hd1
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpow : (2 + x) ^ C_tr0 ≤ (2 + x) ^ C_W :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_trans (by nlinarith) (le_max_left _ _))
  have hexp_c : Real.exp (h J + x + x - 2 * x) * Real.exp (-(h J)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  calc norm2 _ ≤ (C_tr0 * (2 + x) ^ C_tr0 * Real.exp (h J + x + x - 2 * x)) * (Real.exp (-(h J)) * (det2 (e J) v)⁻¹) :=
        hmul.trans (mul_le_mul_of_nonneg_right hT0 (by positivity))
    _ = C_tr0 * (2 + x) ^ C_tr0 * (det2 (e J) v)⁻¹ := by
        calc _ = C_tr0 * (2 + x) ^ C_tr0 * (Real.exp (h J + x + x - 2 * x) * Real.exp (-(h J))) * (det2 (e J) v)⁻¹ := by ring
          _ = C_tr0 * (2 + x) ^ C_tr0 * (det2 (e J) v)⁻¹ := by rw [hexp_c, mul_one]
    _ ≤ (Real.sqrt 2 * C_tr0) * (2 + x) ^ C_tr0 := by
        have := mul_le_mul_of_nonneg_left hd_inv (by positivity : 0 ≤ C_tr0 * (2 + x) ^ C_tr0); linarith
    _ ≤ C_W * (2 + x) ^ C_W :=
        mul_le_mul (le_trans (by nlinarith) (le_max_left _ _)) hpow (by positivity) (by linarith [le_max_right (2 * Real.sqrt 2 * C_tr0) 1])

private lemma inner_arm_B_z_from_output {d_plus d_minus h_mult b : ℝ → ℝ} {C C_W C_tr C_adj M_arm lam x : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {J : ℤ} {goNeg : Bool} {v : ℝ × ℝ}
    (hlam2 : lam < 2) (_hMarm : 2 ≤ M_arm) (hx100 : 100 ≤ x) (hxM : 6 * M_arm + 6 ≤ x)
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (hgerm : ∀ t : ℤ, ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧
      (∀ ζ ∈ U_r,
        let x₀ : ℂ := (F.phaseLift k (orb t) : ℂ); let w₀ : ℂ := ((F.sec k).energy (orb t) : ℂ)
        let sh₀ : Bool := (F.sec k).sheet (orb t)
        let base := F.sectionLiftStep k sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k sh₀ (x₀ + ζ.1, w₀ + ζ.2)
        germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ u v' : ℝ, let w := matApp ((F.sec k).returnDeriv (orb t)) (u, v')
        fderiv ℂ germFwd (0, 0) ((u : ℂ), (v' : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))))
    (hJ_sign : if goNeg then 0 < J else J < 0)
    (hnn : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → 0 ≤ h t)
    (hW_bd : norm2 (matApp (transferMat (F.sec k).returnDeriv orb J 0)
      ((Real.exp (-(h J)) / det2 (e J) v) • v)) ≤ C_W * (2 + x) ^ C_W)
    (out : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg J.natAbs 0 v (det2 (e J) v)
      ((2 - lam) / 1000) C_tr C_adj M_arm) :
    let κ := (2 - lam) / 1000
    let W_z := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v) • v)
    let Z_in (t : ℂ) : ℂ × ℂ := out.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
    let B_z (t : ℂ) : ℂ × ℂ := (Real.exp x : ℂ) • deriv Z_in t
    out.idx (Fin.last out.numBlocks) = J.natAbs ∧
    Z_in 0 = (0, 0) ∧
    DifferentiableOn ℂ Z_in (ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x))) ∧
    (∀ t : ℝ, |t| < Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x) → (Z_in t).1.im = 0 ∧ (Z_in t).2.im = 0) ∧
    B_z 0 = ofReal2 W_z ∧
    (∀ t ∈ closedBall (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x)),
      norm2C (B_z t - ofReal2 W_z) ≤ Real.exp (-(15 / 6 : ℝ) * κ * x) ∧
      norm2C (B_z t) ≤ C_W * (2 + x) ^ C_W + 1) ∧
    (∀ t ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * x)),
      norm2C (B_z t - ofReal2 W_z) ≤ 4 * ‖t‖ * Real.exp (-(5 / 6 : ℝ) * x)) := by
  intro κ W_z Z_in B_z
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hlast_eq : out.idx (Fin.last out.numBlocks) = J.natAbs := by
    rcases out.last_stop with h1 | h2
    · exact h1
    · exfalso
      have hle := out.idx_le (Fin.last out.numBlocks)
      have hmem := ArmDate.mem_zero hJ_sign hle
      linarith [hnn _ hmem.1 hmem.2]
  have hu_last : (if goNeg then J - (out.idx (Fin.last out.numBlocks) : ℤ)
      else J + (out.idx (Fin.last out.numBlocks) : ℤ)) = 0 := by
    rw [hlast_eq]
    exact ArmDate.zero hJ_sign
  have hbb := out.boundary_bounds (Fin.last out.numBlocks)
  simp only [hu_last, hcons.1, zero_add] at hbb
  have hV0_eq : centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) J v (det2 (e J) v) 0 =
      Real.exp (-(x / 6)) • W_z := by
    unfold centralVel; dsimp only [W_z]
    rw [show -(h J + x / 6) = -(x / 6) + -(h J) by ring, Real.exp_add]
    ext <;> simp [matApp] <;> ring
  set sc : ℝ := Real.exp (-(5 / 6 : ℝ) * x)
  have hsc_pos : 0 < sc := Real.exp_pos _
  have hmap_ball : ∀ t ∈ ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x)),
      (sc : ℂ) * t ∈ ball (0 : ℂ) (Real.exp (8 * κ * (x / 6))) := fun t ht => by
    rw [mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
    calc sc * ‖t‖ < sc * Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x) := mul_lt_mul_of_pos_left ht hsc_pos
      _ = Real.exp (8 * κ * (x / 6)) := by dsimp [sc]; rw [← Real.exp_add]; congr 1; ring
  have hZ_diff : DifferentiableOn ℂ Z_in (ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x))) :=
    hbb.2.1.comp ((differentiableOn_const _).mul differentiableOn_id) hmap_ball
  have hZ_der : ∀ t ∈ ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x)),
      deriv Z_in t = (sc : ℂ) • deriv (out.u_arm 0) ((sc : ℂ) * t) := fun t ht => by
    have hda1 : HasDerivAt (fun w : ℂ => (sc : ℂ) * w) (sc : ℂ) t := by simpa using (hasDerivAt_id t).const_mul (sc : ℂ)
    have hda2 : HasDerivAt (out.u_arm 0) (deriv (out.u_arm 0) ((sc : ℂ) * t)) ((sc : ℂ) * t) :=
      (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds (hmap_ball t ht))).hasDerivAt
    have hcomp := (hda2.scomp t hda1).deriv
    dsimp only [Z_in]; exact hcomp
  have hB_eq : ∀ t ∈ ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x)),
      B_z t = (Real.exp (x / 6) : ℂ) • deriv (out.u_arm 0) ((sc : ℂ) * t) := fun t ht => by
    dsimp only [B_z]; rw [hZ_der t ht, smul_smul, ← Complex.ofReal_mul]; dsimp [sc]
    rw [← Real.exp_add, show x + -(5 / 6 : ℝ) * x = x / 6 by ring]
  have hB0 : B_z 0 = ofReal2 W_z := by
    rw [hB_eq 0 (mem_ball_self (Real.exp_pos _)), mul_zero]
    have hder0 := deriv_u_arm_zero_eq_centralVel (fun t => (hcons.2 t).2.2.2.1) hgerm out (Fin.last out.numBlocks)
    simp only [hu_last] at hder0; rw [hder0, hV0_eq]
    have hc : (Real.exp (x / 6) : ℂ) * (Real.exp (-(x / 6)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    ext <;> simp only [ofReal2, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.ofReal_mul, ← mul_assoc, hc, one_mul]
  have hcb_in : closedBall (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x)) ⊆
      ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x)) :=
    closedBall_subset_ball (Real.exp_lt_exp.mpr (by nlinarith))
  have hB_diff_bd : ∀ t ∈ closedBall (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x)),
      norm2C (B_z t - ofReal2 W_z) ≤ Real.exp (-(15 / 6 : ℝ) * κ * x) := fun t ht => by
    rw [hB_eq t (hcb_in ht)]
    have hsc_t : (sc : ℂ) * t ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * (x / 6))) := by
      rw [mem_closedBall, dist_zero_right] at ht ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
      calc sc * ‖t‖ ≤ sc * Real.exp ((5 / 6 : ℝ) * x) := mul_le_mul_of_nonneg_left ht hsc_pos.le
        _ = 1 := by dsimp [sc]; rw [← Real.exp_add]; convert Real.exp_zero; ring
        _ ≤ Real.exp (4 * κ * (x / 6)) := Real.one_le_exp (by positivity)
    have h1 := hbb.2.2.2.2 ((sc : ℂ) * t) hsc_t; rw [hV0_eq] at h1
    have hc : (Real.exp (x / 6) : ℂ) * (Real.exp (-(x / 6)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have hrew : (Real.exp (x / 6) : ℂ) • deriv (out.u_arm 0) ((sc : ℂ) * t) - ofReal2 W_z =
        (Real.exp (x / 6) : ℂ) • (deriv (out.u_arm 0) ((sc : ℂ) * t) - ofReal2 (Real.exp (-(x / 6)) • W_z)) := by
      ext <;> simp only [ofReal2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, mul_sub, Complex.ofReal_mul, ← mul_assoc, hc, one_mul]
    rw [hrew, norm2C_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (x / 6) * norm2C _ ≤ Real.exp (x / 6) * Real.exp (-(x / 6) - 15 * κ * (x / 6)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(15 / 6 : ℝ) * κ * x) := by rw [← Real.exp_add]; congr 1; ring
  have hR_gap : Real.exp ((4 / 5 : ℝ) * x) ≤ Real.exp ((5 / 6 : ℝ) * x) / 2 := by
    have hrat : Real.exp ((4 / 5 : ℝ) * x) / Real.exp ((5 / 6 : ℝ) * x) = Real.exp (-(1 / 30 : ℝ) * x) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hexp_le : Real.exp (-(1 / 30 : ℝ) * x) ≤ 1 / 2 := by
      calc Real.exp (-(1 / 30 : ℝ) * x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 2 := by rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have := (div_le_iff₀ (Real.exp_pos ((5 / 6 : ℝ) * x))).mp (hrat.le.trans hexp_le); linarith
  refine ⟨hlast_eq, by dsimp [Z_in]; rw [mul_zero]; exact hbb.1, hZ_diff, fun t ht => ?_, hB0,
    fun t ht => ⟨hB_diff_bd t ht, ?_⟩, fun t ht => ?_⟩
  · dsimp only [Z_in]; rw [← Complex.ofReal_mul]
    exact hbb.2.2.1 (sc * t) (by
      rw [abs_mul, abs_of_pos hsc_pos]
      calc sc * |t| < sc * Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x) := mul_lt_mul_of_pos_left ht hsc_pos
        _ = Real.exp (8 * κ * (x / 6)) := by dsimp [sc]; rw [← Real.exp_add]; congr 1; ring)
  · have h1 := (hB_diff_bd t ht).trans (Real.exp_le_one_iff.mpr (by nlinarith))
    have htri := norm2C_add_le (B_z t - ofReal2 W_z) (ofReal2 W_z)
    simp only [sub_add_cancel, norm2C_ofReal2] at htri; linarith
  · have hB_diff : DifferentiableOn ℂ (fun w => B_z w - ofReal2 W_z)
        (ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x))) :=
      ((differentiableOn_const (Real.exp x : ℂ)).smul (hZ_diff.deriv isOpen_ball)).sub (differentiableOn_const (ofReal2 W_z))
    have hscw := holo_vec_schwarz_bound (f := fun w => B_z w - ofReal2 W_z) (Real.exp_pos _) (Real.exp_pos _) hR_gap
      (Real.exp_lt_exp.mpr (by nlinarith)) hB_diff
      (by rw [hB0, sub_self]; rfl)
      (fun w hw => (hB_diff_bd w hw).trans (Real.exp_le_one_iff.mpr (by nlinarith))) ht
    rw [div_eq_mul_inv, ← Real.exp_neg] at hscw
    exact hscw.trans_eq (by congr 2; ring)

/-! ## 3. Unified Inner-Arm `B_z^x` Theorem -/

/-- For any entry `(r, c) ≤ M_idx` and either side `isP : Bool`, builds the inner-arm valley motion
`Z_in n` and scaled velocity `B_z^x(t) = e^x (Z_in n)'(t)` (`R21` L29, L114–116, `R22` L53–58, L97). -/
theorem inner_arm_B_z_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool) :
    let J_n : ℕ → ℤ := fun n => if isP then T.dateP n r c ω else T.dateQ n r c ω
    let v_n : ℕ → ℝ × ℝ := fun n => if isP then T.axisP n ω else T.axisQ n ω
    let d_n : ℕ → ℝ := fun n => det2 (T.mainVec n r c ω (J_n n)) (v_n n)
    let W_z : ℕ → ℝ × ℝ := fun n =>
      matApp (transferMat (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r c ω) (J_n n) 0)
        ((Real.exp (-(T.mainH n r c ω (J_n n))) / d_n n) • v_n n)
    ∃ (C_W C_tr C_adj M_cut : ℝ) (Z_in : ℕ → ℂ → ℂ × ℂ),
      1 ≤ C_W ∧ 1 ≤ C_tr ∧ 1 ≤ C_adj ∧ 2 ≤ M_cut ∧
      (∀ᶠ n in atTop,
        let k := ks (T.sub n); let x := T.x_off n ω; let κ := (2 - T.lam) / 1000
        let B_z (t : ℂ) : ℂ × ℂ := (Real.exp x : ℂ) • deriv (Z_in n) t
        norm2 (W_z n) ≤ C_W * (2 + x) ^ C_W ∧
        Z_in n 0 = (0, 0) ∧
        DifferentiableOn ℂ (Z_in n) (ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x))) ∧
        (∀ t : ℝ, |t| < Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x) →
          (Z_in n t).1.im = 0 ∧ (Z_in n t).2.im = 0) ∧
        B_z 0 = ofReal2 (W_z n) ∧
        (∀ t ∈ closedBall (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x)),
          norm2C (B_z t - ofReal2 (W_z n)) ≤ Real.exp (-(15 / 6 : ℝ) * κ * x) ∧
          norm2C (B_z t) ≤ C_W * (2 + x) ^ C_W + 1) ∧
        (∀ t ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * x)),
          norm2C (B_z t - ofReal2 (W_z n)) ≤ 4 * ‖t‖ * Real.exp (-(5 / 6 : ℝ) * x)) ∧
        ∃ out : DeepArmMotionOutput F k (T.mainOrb n r c ω)
            (fun t => T.mainH n r c ω t + x / 6) (J_n n) (if isP then !T.pOnLeft else T.pOnLeft)
            (J_n n).natAbs 0 (v_n n) (d_n n) κ C_tr C_adj M_cut,
          out.idx (Fin.last out.numBlocks) = (J_n n).natAbs ∧
          ∀ t : ℂ, Z_in n t = out.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) := by
  intro J_n v_n d_n W_z
  obtain ⟨C_B, _, n₀, hCB, _, hlaw⟩ := hω.array_laws
  have hCs : 1 ≤ 2 * C_B := by linarith
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  obtain ⟨C_tr, C_adj, M_arm, hCtr1, hCadj1, hMarm2, hdeep⟩ :=
    deep_arm_motion hCs hCB (by norm_num : (1 : ℝ) ≤ 6) (by linarith : (0 : ℝ) ≤ C_B)
      T.lam_ge_one T.lam_lt_two hW1 (m_disk_cut := C_B)
  obtain ⟨C_tr0, hCtr0, hT_unif⟩ := transferMat_height_bound hCs hCB le_rfl
  let C_W : ℝ := max (2 * Real.sqrt 2 * C_tr0) 1
  have hks_nhds : Tendsto (fun n => ks (T.sub n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hks_lim.comp T.strictMono_sub.tendsto_atTop) (Eventually.of_forall fun n => hks_pos (T.sub n))
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  set goNeg : Bool := if isP then !T.pOnLeft else T.pOnLeft
  have hsign_ev : ∀ᶠ n in atTop,
      (if goNeg then 0 < J_n n else J_n n < 0) ∧
      min (T.extP_x n r c ω) (T.extQ_x n r c ω) ≤ min (J_n n) 0 ∧
      max (J_n n) 0 ≤ max (T.extP_x n r c ω) (T.extQ_x n r c ω) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hord := ((hlaw n hn).cell r hr c hc).order
    have hs := ArmDate.order isP hord
    exact ⟨hs.inward_sign, by simpa only [ArmDate.pair_min, ArmDate.pair_max] using hs.inside⟩
  have hex_out : ∀ᶠ n in atTop,
      Nonempty (DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
        (fun t => T.mainH n r c ω t + T.x_off n ω / 6) (J_n n) goNeg
        (J_n n).natAbs 0 (v_n n) (d_n n) ((2 - T.lam) / 1000) C_tr C_adj M_arm) := by
    filter_upwards [eventually_ge_atTop n₀, hsign_ev,
      (goodOmega_x_off_top hω).1.eventually (eventually_ge_atTop (6 * M_arm + 6))] with n hn hsgn hx
    have hL := hlaw n hn; have hrc := hL.cell r hr c hc; have hcons := hrc.consistent
    set k := ks (T.sub n); set orb := T.mainOrb n r c ω; set h := T.mainH n r c ω
    set e := T.mainVec n r c ω; set x := T.x_off n ω; set H_in : ℤ → ℝ := fun t => h t + x / 6
    have hJ_end := ArmDate.zero hsgn.1
    have hv1 : norm2 (v_n n) = 1 := by dsimp [v_n]; cases isP; exact hL.axisQ_unit; exact hL.axisP_unit
    have hd1 : 1 / Real.sqrt 2 ≤ d_n n := by dsimp [d_n, J_n, v_n]; cases isP; exact hrc.detQ; exact hrc.detP
    have hmin_arm : ∀ t : ℤ, min 0 (J_n n) ≤ t → t ≤ max 0 (J_n n) →
        0 ≤ h t ∧ (∀ s : ℤ, min (J_n n) t ≤ s → s ≤ max (J_n n) t →
          h t ≤ 2 * h s + x / 12 + C_B ∧ x + h t ≤ T.lam * (x + h s) + C_B) := fun t ht1 ht2 => by
      dsimp only [J_n] at ht1 ht2 ⊢
      rcases Bool.eq_false_or_eq_true isP with hi | hi
      · simp only [hi, ↓reduceIte] at ht1 ht2 ⊢
        have h1 := hrc.inwardP t ht1 ht2
        have h2 := hrc.outerP_shape t ((min_le_left ..).trans ht1) (ht2.trans (le_max_left ..))
        exact ⟨h1.1, fun s hs1 hs2 => ⟨h1.2 s hs1 hs2, h2.2 s hs1 hs2⟩⟩
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at ht1 ht2 ⊢
        have h1 := hrc.inwardQ t ht1 ht2
        have h2 := hrc.outerQ_shape t ((min_le_left ..).trans ht1) (ht2.trans (le_max_left ..))
        exact ⟨h1.1, fun s hs1 hs2 => ⟨h1.2 s hs1 hs2, h2.2 s hs1 hs2⟩⟩
    exact hdeep F k orb H_in e (T.extP_x n r c ω) (T.extQ_x n r c ω) (J_n n) goNeg (J_n n).natAbs 0
      (v_n n) (d_n n) M_arm (Nat.zero_le _) le_rfl hv1 hd1 (fun t => (hcons.2 t).2.2.2.1)
      (fun t _ => ⟨(hcons.2 t).2.2.2.2.1, by
        have h1 := (hcons.2 t).2.2.2.2.2.1; rwa [show h (t + 1) - h t = H_in (t + 1) - H_in t by dsimp [H_in]; ring] at h1⟩)
      (fun t _ => (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans (by
        have hs := (hrc.step_bounds t).1
        have hm_nn : (0 : ℝ) ≤ min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) :=
          le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 + min _ _) (by linarith : C_B ≤ 2 * C_B)
        calc 2 * (F.sec k).stepBound (orb t) ≤ (2 * C_B) * (2 + min _ _) ^ C_B := by linarith
          _ ≤ (2 * C_B) * (2 + min _ _) ^ (2 * C_B) := mul_le_mul_of_nonneg_left hpow (by linarith)))
      (fun t ht => by
        simp only [Set.mem_Icc] at ht; rw [hJ_end] at ht
        have hend := hrc.outer_ends t (hsgn.2.1.trans ht.1) (ht.2.trans hsgn.2.2)
        rw [min_comm, max_comm] at ht
        have hnn := (hmin_arm t ht.1 ht.2).1
        dsimp [H_in]; linarith)
      (fun j hj l hl => by
        set dj := if goNeg then J_n n - (j : ℤ) else J_n n + (j : ℤ)
        set dl := if goNeg then J_n n - (l : ℤ) else J_n n + (l : ℤ)
        have hdj : min 0 (J_n n) ≤ dj ∧ dj ≤ max 0 (J_n n) := ArmDate.mem_zero hsgn.1 hj
        have hdl : min (J_n n) dj ≤ dl ∧ dl ≤ max (J_n n) dj := ArmDate.prefix_mem (J_n n) goNeg hl
        have hpair := (hmin_arm dj hdj.1 hdj.2).2 dl hdl.1 hdl.2
        exact (inner_arm_unified_shape_bound (x := x) (m := H_in dl) (H_i := H_in dj) (C := C_B)
          T.lam_ge_one T.lam_lt_two (by linarith)
          (by dsimp [H_in]; linarith [hpair.1]) (by dsimp [H_in]; linarith [hpair.2])).1)
      (fun j hj => by have : j = 0 := Nat.eq_zero_of_le_zero hj; subst this; exact le_rfl)
      (fun j hj => by
        dsimp only; rw [hJ_end]
        have hdj := ArmDate.mem_zero hsgn.1 hj
        have hnn := (hmin_arm _ hdj.1 hdj.2).1; dsimp [H_in]; rw [hcons.1]; linarith)
      (by have hnn := (hmin_arm (J_n n) (min_le_right ..) (le_max_right ..)).1
          dsimp [H_in]; linarith)
      hrc.outerP_disks
      hrc.outerQ_disks
  let Z_in : ℕ → ℂ → ℂ × ℂ := fun n t =>
    if h : Nonempty (DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
        (fun t => T.mainH n r c ω t + T.x_off n ω / 6) (J_n n) goNeg
        (J_n n).natAbs 0 (v_n n) (d_n n) ((2 - T.lam) / 1000) C_tr C_adj M_arm) then
      h.some.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * T.x_off n ω) : ℂ) * t)
    else (0, 0)
  refine ⟨C_W, C_tr, C_adj, M_arm, Z_in, le_max_right _ _, hCtr1, hCadj1, hMarm2, ?_⟩
  filter_upwards [eventually_ge_atTop n₀, hks_nhds.eventually hgerms, hsign_ev, hex_out,
    (goodOmega_x_off_top hω).1.eventually (eventually_ge_atTop (max (6 * M_arm + 6) 100))] with n hn hg hsgn hne hx
  have hL := hlaw n hn; have hrc := hL.cell r hr c hc; have hcons := hrc.consistent
  have hv1 : norm2 (v_n n) = 1 := by dsimp [v_n]; cases isP; exact hL.axisQ_unit; exact hL.axisP_unit
  have hd1 : 1 / Real.sqrt 2 ≤ d_n n := by dsimp [d_n, J_n, v_n]; cases isP; exact hrc.detQ; exact hrc.detP
  have hnn : ∀ t : ℤ, min 0 (J_n n) ≤ t → t ≤ max 0 (J_n n) → 0 ≤ T.mainH n r c ω t := fun t ht1 ht2 => by
    dsimp only [J_n] at ht1 ht2
    rcases Bool.eq_false_or_eq_true isP with hi | hi
    · simp only [hi, ↓reduceIte] at ht1 ht2
      exact (hrc.inwardP t ht1 ht2).1
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at ht1 ht2
      exact (hrc.inwardQ t ht1 ht2).1
  have hW_bd := inner_W_z_norm_bound hCB hCtr0 hT_unif (by linarith [le_max_right (6 * M_arm + 6) 100])
    hcons hv1 hd1 hsgn.2 (fun t => (hrc.step_bounds t).1)
    hrc.outer_ends hnn
  have hres := inner_arm_B_z_from_output T.lam_lt_two hMarm2
    (le_trans (le_max_right _ _) hx) (le_trans (le_max_left _ _) hx) hcons
    (fun t => by
      obtain ⟨germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩ :=
        (hg.2.2.2.2.2 (T.mainOrb n r c ω t) (hcons.2 t).1).2.2.2.2.2.2.2.2.2.2
      exact ⟨germFwd, hg_d, hg_eq, hg_fd⟩)
    hsgn.1 hnn hW_bd hne.some
  have hZ_fun : Z_in n = fun t => hne.some.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * T.x_off n ω) : ℂ) * t) :=
    funext fun t => by dsimp only [Z_in]; simp only [hne, ↓reduceDIte]
  rw [hZ_fun]
  exact ⟨hW_bd, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2,
    hne.some, hres.1, fun _ => rfl⟩

/-! ## 4. Split Outer-Arm Deep Motion on `[J_peak, o_J]` Split at `a_J` (`R22` L60) -/

/-- For any entry `(r, c) ≤ M_idx` and either side `isP : Bool`, builds the split `x`-outer arm
`DeepArmMotionOutput` on `[J_peak, o_J]` with `splitIdx = (J_peak - a_J).natAbs` (`R22` L60),
guaranteeing that eventually `a_J` is an exact block boundary `u_{s_a} = a_J`. -/
theorem split_outer_arm_motion {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool) :
    let J_n : ℕ → ℤ := fun n => if isP then T.dateP n r c ω else T.dateQ n r c ω
    let a_n : ℕ → ℤ := fun n => if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    let o_n : ℕ → ℤ := fun n => if isP then T.extP_x n r c ω else T.extQ_x n r c ω
    let v_n : ℕ → ℝ × ℝ := fun n => if isP then T.axisP n ω else T.axisQ n ω
    let d_n : ℕ → ℝ := fun n => det2 (T.mainVec n r c ω (J_n n)) (v_n n)
    let goNeg : Bool := if isP then T.pOnLeft else !T.pOnLeft
    ∃ C_tr C_adj M_arm C_B : ℝ,
      1 ≤ C_tr ∧ 1 ≤ C_adj ∧ 2 ≤ M_arm ∧ 1 ≤ C_B ∧
      ∀ M_cut ≥ M_arm, ∀ᶠ n in atTop,
        ∃ out : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
            (fun t => T.mainH n r c ω t + T.x_off n ω) (J_n n) goNeg
            (J_n n - o_n n).natAbs (J_n n - a_n n).natAbs (v_n n) (d_n n)
            ((2 - T.lam) / 1000) C_tr C_adj M_cut,
          ∃ s_a : Fin (out.numBlocks + 1),
            out.idx s_a = (J_n n - a_n n).natAbs ∧
            (if goNeg then J_n n - (out.idx s_a : ℤ) else J_n n + (out.idx s_a : ℤ)) = a_n n ∧
            |T.mainH n r c ω (a_n n) + T.x_off n ω - T.x_off n ω / 100| ≤ C_B := by
  intro J_n a_n o_n v_n d_n goNeg
  obtain ⟨C_B, _, n₀, hCB, _, hlaw⟩ := hω.array_laws
  have hCs : 1 ≤ 2 * C_B := by linarith
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  obtain ⟨C_tr, C_adj, M_arm, hCtr1, hCadj1, hMarm2, hdeep⟩ :=
    deep_arm_motion hCs hCB le_rfl (by linarith : (0 : ℝ) ≤ 2 * C_B)
      T.lam_ge_one T.lam_lt_two hW1 (m_disk_cut := C_B)
  refine ⟨C_tr, C_adj, M_arm, C_B, hCtr1, hCadj1, hMarm2, hCB, fun M_cut hMcut => ?_⟩
  filter_upwards [eventually_ge_atTop n₀,
    (goodOmega_x_off_top hω).1.eventually (eventually_ge_atTop (100 * (M_cut + C_B + 1)))] with n hn hx
  have hL := hlaw n hn; have hrc := hL.cell r hr c hc
  have hcons := hrc.consistent; have hord := hrc.order
  set k := ks (T.sub n); set orb := T.mainOrb n r c ω; set h := T.mainH n r c ω
  set e := T.mainVec n r c ω; set x := T.x_off n ω; set H_x : ℤ → ℝ := fun t => h t + x
  have hord_arm : (if goNeg then o_n n < a_n n ∧ a_n n < J_n n else J_n n < a_n n ∧ a_n n < o_n n) ∧
      min (T.extP_x n r c ω) (T.extQ_x n r c ω) ≤ min (J_n n) (o_n n) ∧
      max (J_n n) (o_n n) ≤ max (T.extP_x n r c ω) (T.extQ_x n r c ω) := by
    have hs := ArmDate.order isP hord
    exact ⟨hs.split, by simpa only [ArmDate.pair_min, ArmDate.pair_max] using hs.outside⟩
  obtain ⟨ha, ho, hsplit_le⟩ := ArmDate.split_order hord_arm.1
  have ha_eq := ArmDate.endpoint ha
  have ho_eq := ArmDate.endpoint ho
  have hha_bd : |h (a_n n) + x - x / 100| ≤ C_B := by
    have h1 : |h (a_n n) + (99 / 100 : ℝ) * x| ≤ C_B := by
      dsimp only [a_n]; cases isP
      exact hrc.innerQ_height
      exact hrc.innerP_height
    rwa [show h (a_n n) + x - x / 100 = h (a_n n) + (99 / 100 : ℝ) * x by ring]
  have hho_bd : |H_x (o_n n)| ≤ C_B := by
    dsimp only [H_x, o_n]; cases isP
    exact hrc.outerQ_height
    exact hrc.outerP_height
  have hhtJ_nn : 0 ≤ h (J_n n) := by
    have hD1 : 1 ≤ T.D_band n ω := hL.band_lower; have hDb : T.D_band n ω ≤ T.b_edge n ω := hL.band_upper
    have hhtQ := hrc.heightQ; have hhtP := hrc.heightQP
    have hDinv : (T.D_band n ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1
    have := neg_abs_le (h (T.dateQ n r c ω) - T.b_edge n ω)
    dsimp only [J_n]; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hv1 : norm2 (v_n n) = 1 := by dsimp [v_n]; cases isP; exact hL.axisQ_unit; exact hL.axisP_unit
  have hd1 : 1 / Real.sqrt 2 ≤ d_n n := by dsimp [d_n, J_n, v_n]; cases isP; exact hrc.detQ; exact hrc.detP
  have hmin_o : ∀ s : ℤ, min (J_n n) (o_n n) ≤ s → s ≤ max (J_n n) (o_n n) → h (o_n n) ≤ h s := by
    dsimp only [J_n, o_n]; cases isP
    exact hrc.outerQ_min
    exact hrc.outerP_min
  have hmin_a : ∀ s : ℤ, min (J_n n) (a_n n) ≤ s → s ≤ max (J_n n) (a_n n) → h (a_n n) ≤ h s := by
    dsimp only [J_n, a_n]; cases isP
    exact hrc.innerQ_min
    exact hrc.innerP_min
  obtain ⟨out⟩ := hdeep F k orb H_x e (T.extP_x n r c ω) (T.extQ_x n r c ω) (J_n n) goNeg
    (J_n n - o_n n).natAbs (J_n n - a_n n).natAbs (v_n n) (d_n n) M_cut hsplit_le hMcut hv1 hd1
    (fun t => (hcons.2 t).2.2.2.1)
    (fun t _ => ⟨(hcons.2 t).2.2.2.2.1, by
      have h1 := (hcons.2 t).2.2.2.2.2.1; rwa [show h (t + 1) - h t = H_x (t + 1) - H_x t by dsimp [H_x]; ring] at h1⟩)
    (fun t _ => (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans (by
      have hs := (hrc.step_bounds t).1
      have hm_nn : (0 : ℝ) ≤ min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) :=
        le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 + min _ _) (by linarith : C_B ≤ 2 * C_B)
      calc 2 * (F.sec k).stepBound (orb t) ≤ (2 * C_B) * (2 + min _ _) ^ C_B := by linarith
        _ ≤ (2 * C_B) * (2 + min _ _) ^ (2 * C_B) := mul_le_mul_of_nonneg_left hpow (by linarith)))
    (fun t ht => by
      simp only [Set.mem_Icc] at ht; rw [ho_eq] at ht
      have hend := hrc.outer_ends t (hord_arm.2.1.trans ht.1) (ht.2.trans hord_arm.2.2)
      dsimp [H_x]; linarith only [hend])
    (fun j hj l hl => by
      set dj := if goNeg then J_n n - (j : ℤ) else J_n n + (j : ℤ)
      set dl := if goNeg then J_n n - (l : ℤ) else J_n n + (l : ℤ)
      have hdj : min (J_n n) (o_n n) ≤ dj ∧ dj ≤ max (J_n n) (o_n n) := ArmDate.mem ho hj
      have hdl : min (J_n n) dj ≤ dl ∧ dl ≤ max (J_n n) dj := ArmDate.prefix_mem (J_n n) goNeg hl
      have hdl_o := ArmDate.mem ho (hl.trans hj)
      have hsh : x + h dj ≤ T.lam * (x + h dl) + C_B := by
        dsimp only [J_n, o_n] at hdj hdl
        rcases Bool.eq_false_or_eq_true isP with hi | hi
        · simp only [hi, ↓reduceIte] at hdj hdl
          exact (hrc.outerP_shape dj (ArmDate.outer hdj).1 (ArmDate.outer hdj).2).2 dl hdl.1 hdl.2
        · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hdj hdl
          exact (hrc.outerQ_shape dj (ArmDate.outer hdj).1 (ArmDate.outer hdj).2).2 dl hdl.1 hdl.2
      have hlb : -C_B ≤ H_x dl := by
        have h1 := hmin_o dl hdl_o.1 hdl_o.2; have h2 := neg_abs_le (H_x (o_n n)); dsimp [H_x] at h2 ⊢; linarith
      have hlam_lt : T.lam ≤ 2 - (2 - T.lam) / 24 := by linarith [T.lam_lt_two]
      change H_x dj ≤ (2 - (2 - T.lam) / 24) * H_x dl + 2 * C_B
      dsimp only [H_x] at hlb ⊢; nlinarith [T.lam_ge_one, T.lam_lt_two, hCB])
    (fun j hj => by
      dsimp only; rw [ha_eq]
      have hdj := ArmDate.mem ha hj
      exact add_le_add_left (hmin_a _ hdj.1 hdj.2) _)
    (fun j hj => by
      dsimp only; rw [ho_eq]
      have hdj := ArmDate.mem ho hj
      exact add_le_add_left (hmin_o _ hdj.1 hdj.2) _)
    (by dsimp [H_x]; linarith)
    hrc.outerP_disks
    hrc.outerQ_disks
  have ha_deep : M_cut < H_x (if goNeg then J_n n - ((J_n n - a_n n).natAbs : ℤ)
      else J_n n + ((J_n n - a_n n).natAbs : ℤ)) := by
    rw [ha_eq]; dsimp [H_x]; have := neg_abs_le (h (a_n n) + x - x / 100); linarith
  obtain ⟨s_a, hsa⟩ := out.split_mem ha_deep
  exact ⟨out, s_a, hsa, by rw [hsa]; exact ha_eq, hha_bd⟩

end

end SmallParameterStandardMap.R22.Step6
