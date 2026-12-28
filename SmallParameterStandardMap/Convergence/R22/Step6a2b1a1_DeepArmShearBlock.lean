module

public import SmallParameterStandardMap.Convergence.R22.Step6a2a2_InnerAndSplitArms
public import SmallParameterStandardMap.Convergence.R22.Step3a2b1_DeepArmShear

@[expose] public section

/-!
# R22 Step 6a2b1a1: Deep-Arm Tail Count & Single-Block Holomorphic Shear (`R22` L109–113)

Provides the three building blocks for `Step6a2b1a2_DeepArmShearChain`:
1. `deepArm_exp_sum_tail_of_end_bound`: polynomial band count and exponential tail sum from
   injectivity and the end bound.
2. `block_map_agrees_with_u_arm`: agrees `Φ u_next (u_arm u_r t) = u_arm u_next t` on `ball 0 R`
   in both forward and backward directions.
3. `deepArm_single_block_shear`: single deep-block holomorphic transfer `Φ` and shear `U_r`
   extracted from `HasScaleTransferDisks` and `single_deep_block_shear_bound`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Polynomial Band Count & Exponential Tail Sum From End Bound -/

private lemma card_int_min_natAbs_le (e₁ e₂ : ℤ) (N : ℕ) {L : ℕ}
    {pos : Fin L → ℤ} (hpos : Function.Injective pos)
    (hbd : ∀ r : Fin L, min (pos r - e₁).natAbs (pos r - e₂).natAbs ≤ N) :
    L ≤ 4 * N + 2 := by
  let S : Finset ℤ := Finset.Icc (e₁ - (N : ℤ)) (e₁ + (N : ℤ)) ∪ Finset.Icc (e₂ - (N : ℤ)) (e₂ + (N : ℤ))
  have hmem : ∀ r : Fin L, pos r ∈ S := fun r => by
    have h := hbd r
    rcases le_total (pos r - e₁).natAbs (pos r - e₂).natAbs with h1 | h2
    · rw [min_eq_left h1] at h; exact Finset.mem_union_left _ (Finset.mem_Icc.mpr (by omega))
    · rw [min_eq_right h2] at h; exact Finset.mem_union_right _ (Finset.mem_Icc.mpr (by omega))
  have hcard : L ≤ S.card := by
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ = ((Finset.univ : Finset (Fin L)).image pos).card := (Finset.card_image_of_injective _ hpos).symm
      _ ≤ S.card := Finset.card_le_card fun z hz => by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz; exact hmem r
  have hS : S.card ≤ 4 * N + 2 := by
    have h1 : (Finset.Icc (e₁ - (N : ℤ)) (e₁ + (N : ℤ))).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    have h2 : (Finset.Icc (e₂ - (N : ℤ)) (e₂ + (N : ℤ))).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    calc S.card ≤ (Finset.Icc (e₁ - (N : ℤ)) (e₁ + (N : ℤ))).card +
          (Finset.Icc (e₂ - (N : ℤ)) (e₂ + (N : ℤ))).card := Finset.card_union_le _ _
      _ = 4 * N + 2 := by omega
  exact hcard.trans hS

/-- Polynomial count & exponential tail sum for any injective sequence of dates obeying the end bound. -/
theorem deepArm_exp_sum_tail_of_end_bound {C_e K_end α : ℝ}
    (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) (hα : 0 < α) :
    ∃ C_cnt C_α : ℝ, 1 ≤ C_cnt ∧ 1 ≤ C_α ∧
      (∀ {L : ℕ} {pos : Fin L → ℤ} {m : Fin L → ℝ} {e₁ e₂ : ℤ} {M_hi : ℝ},
        0 ≤ M_hi → Function.Injective pos →
        (∀ r, ((min (pos r - e₁).natAbs (pos r - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * m r) →
        (∀ r, m r ≤ M_hi) →
        (L : ℝ) ≤ C_cnt * (2 + M_hi) ^ 2) ∧
      (∀ {L : ℕ} {pos : Fin L → ℤ} {m : Fin L → ℝ} {e₁ e₂ : ℤ} {M_lo : ℝ},
        1 ≤ M_lo → Function.Injective pos →
        (∀ r, ((min (pos r - e₁).natAbs (pos r - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * m r) →
        (∀ r, M_lo ≤ m r) →
        ∑ r : Fin L, Real.exp (-α * m r) ≤ C_cnt * C_α * (2 + M_lo) ^ 2 * Real.exp (-α * M_lo)) := by
  let C_cnt : ℝ := max (8 * (C_e * (K_end + C_e)) ^ 2 + 8) 1
  have hCcnt1 : 1 ≤ C_cnt := le_max_right _ _
  have hcount : ∀ {L : ℕ} {pos : Fin L → ℤ} {m : Fin L → ℝ} {e₁ e₂ : ℤ} {M : ℝ},
      0 ≤ M → Function.Injective pos →
      (∀ r, ((min (pos r - e₁).natAbs (pos r - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * m r) →
      (∀ r, m r ≤ M) → (L : ℝ) ≤ C_cnt * (2 + M) ^ 2 := by
    intro L pos m e₁ e₂ M hM hpos hend hm_le
    let B : ℝ := C_e * (K_end * M + C_e)
    have hB_ge1 : 1 ≤ B := by
      have hKM : 0 ≤ K_end * M := mul_nonneg (by linarith) hM
      dsimp [B]; nlinarith
    let N : ℕ := Nat.ceil (B ^ (5 / 4 : ℝ))
    have hbd : ∀ r : Fin L, min (pos r - e₁).natAbs (pos r - e₂).natAbs ≤ N := fun r => by
      have h1 : ((min (pos r - e₁).natAbs (pos r - e₂).natAbs : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤ B := by
        have hr := hend r; rw [Nat.cast_min]
        have hdiv : (min ((pos r - e₁).natAbs : ℝ) ((pos r - e₂).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_e ≤ K_end * M + C_e := by
          have : K_end * m r ≤ K_end * M := mul_le_mul_of_nonneg_left (hm_le r) (by linarith)
          linarith
        exact ((div_le_iff₀ (by linarith : (0 : ℝ) < C_e)).mp hdiv).trans (by dsimp [B]; linarith)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
      exact Nat.cast_le.mp (hpow.trans (Nat.le_ceil _))
    have hL_le : (L : ℝ) ≤ 4 * (N : ℝ) + 2 := by exact_mod_cast card_int_min_natAbs_le e₁ e₂ N hpos hbd
    have hN_le : (N : ℝ) ≤ B ^ (5 / 4 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hB_pow : B ^ (5 / 4 : ℝ) ≤ B ^ 2 := by
      rw [← Real.rpow_natCast B 2]
      exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
    have hB_lin : B ≤ (C_e * (K_end + C_e)) * (2 + M) := by
      have h1 : K_end * M + C_e ≤ (K_end + C_e) * (2 + M) := by nlinarith
      exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (by ring)
    have hB_sq : B ^ 2 ≤ (C_e * (K_end + C_e)) ^ 2 * (2 + M) ^ 2 := by
      have := sq_le_sq' (by nlinarith) hB_lin; nlinarith
    have h2M_ge : (1 : ℝ) ≤ (2 + M) ^ 2 := by nlinarith
    calc (L : ℝ) ≤ 4 * (B ^ (5 / 4 : ℝ) + 1) + 2 := by linarith
      _ ≤ 4 * B ^ 2 + 6 := by linarith
      _ ≤ 4 * ((C_e * (K_end + C_e)) ^ 2 * (2 + M) ^ 2) + 6 * (2 + M) ^ 2 := by nlinarith
      _ ≤ C_cnt * (2 + M) ^ 2 := by
          have : 4 * (C_e * (K_end + C_e)) ^ 2 + 6 ≤ C_cnt :=
            le_trans (by nlinarith [sq_nonneg (C_e * (K_end + C_e))]) (le_max_left _ _)
          nlinarith
  have hsum_k : Summable (fun k : ℕ => ((k : ℝ) + 2) ^ 2 * Real.exp (-α * (k : ℝ))) := by
    have h1 : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 2) ^ 2 * Real.exp (-α * (k : ℝ)) ≤ Real.exp (-(α / 2) * (k : ℝ)) := by
      have ht : Tendsto (fun x : ℝ => (x + 2) ^ 2 * Real.exp (-(α / 2) * x)) atTop (𝓝 0) := by
        have hcomp := (isLittleO_rpow_exp_atTop (s := (2 : ℝ))).tendsto_div_nhds_zero.comp
          (Tendsto.const_mul_atTop (half_pos hα) (tendsto_atTop_add_const_right atTop 2 tendsto_id))
        refine (by simpa using hcomp.const_mul ((α / 2)⁻¹ ^ 2 * Real.exp α) :
          Tendsto (fun x : ℝ => ((α / 2)⁻¹ ^ 2 * Real.exp α) *
            (((α / 2) * (x + 2)) ^ (2 : ℝ) / Real.exp ((α / 2) * (x + 2)))) atTop (𝓝 0)).congr fun x => ?_
        rw [Real.rpow_two, mul_pow, show (α / 2) * (x + 2) = (α / 2) * x + α by ring, Real.exp_add]
        field_simp [(half_pos hα).ne', (Real.exp_pos _).ne']
        rw [mul_assoc, ← Real.exp_add]; simp
      filter_upwards [(ht.comp tendsto_natCast_atTop_atTop).eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
      change dist (((k : ℝ) + 2) ^ 2 * Real.exp (-(α / 2) * (k : ℝ))) 0 < 1 at hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
      have hmul := mul_le_mul_of_nonneg_right hk.le (Real.exp_pos (-(α / 2) * (k : ℝ))).le
      rw [one_mul, mul_assoc, ← Real.exp_add, show -(α / 2) * (k : ℝ) + -(α / 2) * (k : ℝ) = -α * (k : ℝ) by ring] at hmul
      exact hmul
    have hgeom : Summable (fun k : ℕ => Real.exp (-(α / 2) * (k : ℝ))) :=
      (summable_geometric_of_lt_one (Real.exp_pos (-(α / 2))).le (Real.exp_lt_one_iff.mpr (by linarith))).congr fun k => by
        rw [← Real.exp_natCast_mul]; congr 1; ring
    exact Summable.of_norm_bounded_eventually hgeom
      (Nat.cofinite_eq_atTop ▸ h1.mono fun k hk => by rw [Real.norm_of_nonneg (by positivity)]; exact hk)
  let C_α : ℝ := max (∑' k : ℕ, ((k : ℝ) + 2) ^ 2 * Real.exp (-α * (k : ℝ))) 1
  refine ⟨C_cnt, C_α, hCcnt1, le_max_right _ _, fun hM hpos hend hm => hcount hM hpos hend hm, ?_⟩
  intro L pos m e₁ e₂ M_lo hMlo hpos hend hm_lo
  by_cases hL0 : L = 0
  · subst hL0; simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hL0⟩, Finset.mem_univ _⟩
    let K_max : ℕ := Finset.univ.sup' hne (fun r => Nat.floor (m r - M_lo)) + 1
    let band (k : ℕ) : Finset (Fin L) := Finset.univ.filter (fun r => Nat.floor (m r - M_lo) = k)
    have hpart : ∑ r : Fin L, Real.exp (-α * m r) =
        ∑ k ∈ Finset.range K_max, ∑ r ∈ band k, Real.exp (-α * m r) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, band, Finset.mem_filter, true_and, true_iff]
        exact ⟨Nat.floor (m r - M_lo), Nat.lt_succ_of_le (Finset.le_sup' (fun r => Nat.floor (m r - M_lo)) (Finset.mem_univ r)), rfl⟩
      · intro a _ b _ hab
        change Disjoint (band a) (band b)
        rw [Finset.disjoint_left]; intro r ha hb
        simp only [band, Finset.mem_filter] at ha hb; exact hab (ha.2.symm.trans hb.2)
    rw [hpart]
    have hband_le : ∀ k ∈ Finset.range K_max,
        ∑ r ∈ band k, Real.exp (-α * m r) ≤
          C_cnt * (2 + M_lo) ^ 2 * (((k : ℝ) + 2) ^ 2 * Real.exp (-α * (k : ℝ))) * Real.exp (-α * M_lo) := by
      intro k _
      have hcard_k : ((band k).card : ℝ) ≤ C_cnt * (2 + (M_lo + (k : ℝ) + 1)) ^ 2 := by
        let eqv := (band k).equivFin
        have hinj : Function.Injective (fun j : Fin (band k).card => pos (eqv.symm j).1) :=
          hpos.comp (Subtype.val_injective.comp eqv.symm.injective)
        have hle_k : ∀ j : Fin (band k).card, m (eqv.symm j).1 ≤ M_lo + (k : ℝ) + 1 := fun j => by
          have hj := (Finset.mem_filter.mp (eqv.symm j).2).2
          have hlt := Nat.lt_floor_add_one (m (eqv.symm j).1 - M_lo)
          rw [hj] at hlt; linarith
        exact hcount (by positivity) hinj (fun j => hend (eqv.symm j).1) hle_k
      have hsq_split : (2 + (M_lo + (k : ℝ) + 1)) ^ 2 ≤ (2 + M_lo) ^ 2 * ((k : ℝ) + 2) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hlin : 2 + (M_lo + (k : ℝ) + 1) ≤ (2 + M_lo) * ((k : ℝ) + 2) := by nlinarith
        have := sq_le_sq' (by nlinarith) hlin; nlinarith
      have hterm : ∀ r ∈ band k, Real.exp (-α * m r) ≤ Real.exp (-α * (k : ℝ)) * Real.exp (-α * M_lo) := fun r hr => by
        have hf := (Finset.mem_filter.mp hr).2
        have hge : (k : ℝ) ≤ m r - M_lo := by rw [← hf]; exact Nat.floor_le (by linarith [hm_lo r])
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc ∑ r ∈ band k, Real.exp (-α * m r)
          ≤ ∑ _r ∈ band k, (Real.exp (-α * (k : ℝ)) * Real.exp (-α * M_lo)) := Finset.sum_le_sum hterm
        _ = ((band k).card : ℝ) * (Real.exp (-α * (k : ℝ)) * Real.exp (-α * M_lo)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_cnt * ((2 + M_lo) ^ 2 * ((k : ℝ) + 2) ^ 2)) * (Real.exp (-α * (k : ℝ)) * Real.exp (-α * M_lo)) :=
            mul_le_mul_of_nonneg_right (hcard_k.trans (mul_le_mul_of_nonneg_left hsq_split (by positivity))) (by positivity)
        _ = C_cnt * (2 + M_lo) ^ 2 * (((k : ℝ) + 2) ^ 2 * Real.exp (-α * (k : ℝ))) * Real.exp (-α * M_lo) := by ring
    calc ∑ k ∈ Finset.range K_max, ∑ r ∈ band k, Real.exp (-α * m r)
        ≤ ∑ k ∈ Finset.range K_max,
            (C_cnt * (2 + M_lo) ^ 2 * Real.exp (-α * M_lo)) * (((k : ℝ) + 2) ^ 2 * Real.exp (-α * (k : ℝ))) :=
          Finset.sum_le_sum fun k hk => (hband_le k hk).trans_eq (by ring)
      _ = (C_cnt * (2 + M_lo) ^ 2 * Real.exp (-α * M_lo)) *
            ∑ k ∈ Finset.range K_max, ((k : ℝ) + 2) ^ 2 * Real.exp (-α * (k : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_cnt * (2 + M_lo) ^ 2 * Real.exp (-α * M_lo)) * C_α :=
          mul_le_mul_of_nonneg_left
            ((hsum_k.sum_le_tsum (Finset.range K_max) fun k _ => by positivity).trans (le_max_left _ _)) (by positivity)
      _ = C_cnt * C_α * (2 + M_lo) ^ 2 * Real.exp (-α * M_lo) := by ring

/-! ## 2. Block Map Agreement Along Deep Arm -/

lemma block_map_agrees_with_u_arm {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {t₁ t₂ u_r u_next : ℤ} {R rad : ℝ} (hR : 0 < R)
    (ht₁ : t₁ = min u_r u_next) (ht₂ : t₂ = max u_r u_next)
    {u_arm : ℤ → ℂ → ℂ × ℂ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ}
    (hstep_inj : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
        ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
        centeredSectionLiftStep F k (orb i) ζ₁ = centeredSectionLiftStep F k (orb i) ζ₂ → ζ₁ = ζ₂)
    (hΦ_id : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → Φ u_r ζ = ζ)
    (hΦ_diff : ∀ i ∈ Finset.Icc t₁ t₂, DifferentiableOn ℂ (Φ i) { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hΦ_0 : ∀ i ∈ Finset.Icc t₁ t₂, Φ i (0, 0) = (0, 0))
    (hΦ_step : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
      Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ))
    (hu_diff : ∀ i ∈ Finset.Icc t₁ t₂, DifferentiableOn ℂ (u_arm i) (ball (0 : ℂ) R))
    (hu_0 : ∀ i ∈ Finset.Icc t₁ t₂, u_arm i 0 = (0, 0))
    (hu_in : ∀ t ∈ ball (0 : ℂ) R, ‖(u_arm u_r t).1‖ ^ 2 + ‖(u_arm u_r t).2‖ ^ 2 < rad ^ 2)
    (hu_step : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ t ∈ ball (0 : ℂ) R,
      u_arm (i + 1) t = centeredSectionLiftStep F k (orb i) (u_arm i t)) :
    ∀ t ∈ ball (0 : ℂ) R, Φ u_next (u_arm u_r t) = u_arm u_next t := by
  by_cases hle : u_r ≤ u_next
  · have ht1_eq : t₁ = u_r := by rw [ht₁, min_eq_left hle]
    have ht2_eq : t₂ = u_next := by rw [ht₂, max_eq_right hle]
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    have hstep_d : ∀ m : ℕ, (m : ℤ) ≤ u_next - u_r → ∀ t ∈ ball (0 : ℂ) R,
        Φ (u_r + m) (u_arm u_r t) = u_arm (u_r + m) t := fun m => by
      induction m with
      | zero => intro _ t ht; simp only [Nat.cast_zero, add_zero]; exact hΦ_id _ (hu_in t ht)
      | succ m ih =>
        intro hm t ht
        rw [show u_r + ((m + 1 : ℕ) : ℤ) = (u_r + (m : ℤ)) + 1 by push_cast; ring,
          hΦ_step (u_r + m) (by omega) (by omega) _ (hu_in t ht), ih (by omega) t ht,
          hu_step (u_r + m) (by omega) (by omega) t ht]
    intro t ht; have h := hstep_d d (by omega) t ht; rwa [show u_r + (d : ℤ) = u_next by omega] at h
  · push Not at hle
    have ht1_eq : t₁ = u_next := by rw [ht₁, min_eq_right hle.le]
    have ht2_eq : t₂ = u_r := by rw [ht₂, max_eq_left hle.le]
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle.le)
    have hstep_d : ∀ m : ℕ, (m : ℤ) ≤ u_r - u_next →
        EqOn (fun t => Φ (u_r - m) (u_arm u_r t)) (u_arm (u_r - m)) (ball (0 : ℂ) R) := fun m => by
      induction m with
      | zero => intro _ t ht; simp only [Nat.cast_zero, sub_zero]; exact hΦ_id _ (hu_in t ht)
      | succ m ih =>
        intro hm
        have hih := ih (by omega)
        set i := u_r - (m : ℤ) - 1
        have hi_mem : i ∈ Finset.Icc t₁ t₂ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hf_diff : DifferentiableOn ℂ (fun t => Φ i (u_arm u_r t)) (ball (0 : ℂ) R) :=
          (hΦ_diff i hi_mem).comp (hu_diff u_r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hu_in
        have hg_diff : DifferentiableOn ℂ (u_arm i) (ball (0 : ℂ) R) := hu_diff i hi_mem
        obtain ⟨r₂, hr₂_pos, hinj⟩ := hstep_inj i (by omega) (by omega)
        have hball_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r₂ ^ 2 } :=
          isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
            ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
        have h0_in : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r₂ ^ 2 } := by
          simp [sq_pos_of_pos hr₂_pos]
        have hf_cont : ContinuousAt (fun t => Φ i (u_arm u_r t)) 0 :=
          hf_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
        have hg_cont : ContinuousAt (u_arm i) 0 :=
          hg_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
        have hf0 : Φ i (u_arm u_r 0) = (0, 0) := by
          rw [hu_0 u_r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; exact hΦ_0 i hi_mem
        have hg0 : u_arm i 0 = (0, 0) := hu_0 i hi_mem
        have hev_f : ∀ᶠ t in 𝓝 (0 : ℂ), ‖(Φ i (u_arm u_r t)).1‖ ^ 2 + ‖(Φ i (u_arm u_r t)).2‖ ^ 2 < r₂ ^ 2 :=
          hf_cont.eventually (hball_open.mem_nhds (by change Φ i (u_arm u_r 0) ∈ _; rwa [hf0]))
        have hev_g : ∀ᶠ t in 𝓝 (0 : ℂ), ‖(u_arm i t).1‖ ^ 2 + ‖(u_arm i t).2‖ ^ 2 < r₂ ^ 2 :=
          hg_cont.eventually (hball_open.mem_nhds (by rwa [hg0]))
        have hev_eq : (fun t => Φ i (u_arm u_r t)) =ᶠ[𝓝 (0 : ℂ)] u_arm i := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR), hev_f, hev_g] with t ht hft hgt
          refine hinj _ _ hft hgt ?_
          rw [← hΦ_step i (by omega) (by omega) _ (hu_in t ht), ← hu_step i (by omega) (by omega) t ht]
          have hi1 : i + 1 = u_r - (m : ℤ) := by dsimp [i]; ring
          rw [hi1]; exact hih ht
        have heq_on : EqOn (fun t => Φ i (u_arm u_r t)) (u_arm i) (ball (0 : ℂ) R) := by
          have h1 := ((differentiable_fst.comp_differentiableOn hf_diff).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
            ((differentiable_fst.comp_differentiableOn hg_diff).analyticOnNhd isOpen_ball)
            (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) (hev_eq.mono fun _ h => congrArg Prod.fst h)
          have h2 := ((differentiable_snd.comp_differentiableOn hf_diff).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
            ((differentiable_snd.comp_differentiableOn hg_diff).analyticOnNhd isOpen_ball)
            (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) (hev_eq.mono fun _ h => congrArg Prod.snd h)
          intro w hw; exact Prod.ext (h1 hw) (h2 hw)
        simpa only [show u_r - ((m + 1 : ℕ) : ℤ) = i by dsimp [i]; omega] using heq_on
    intro t ht; have h := hstep_d d (by omega) ht; rwa [show u_r - (d : ℤ) = u_next by omega] at h

/-! ## 3. Single Deep-Block Holomorphic Transfer & Shear Extraction -/

private lemma one_le_eucOpNorm_one : (1 : ℝ) ≤ eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h2 := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0)
  simp only [matApp, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero,
    norm2, normSq2, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_one, mul_one] at h2
  exact h2

private lemma abs_matrix_entry_le_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2) :
    |M p q| ≤ eucOpNorm M := by
  let eqv : ℝ × ℝ := if q = 0 then (1, 0) else (0, 1)
  have heq1 : norm2 eqv = 1 := by fin_cases q <;> simp [eqv, norm2, normSq2]
  have hle := norm2_matApp_le_eucOpNorm M eqv
  rw [heq1, mul_one] at hle
  have hf : ∀ v : ℝ × ℝ, |v.1| ≤ norm2 v := fun v => Real.abs_le_sqrt (by unfold normSq2; linarith only [sq_nonneg v.2])
  have hs : ∀ v : ℝ × ℝ, |v.2| ≤ norm2 v := fun v => Real.abs_le_sqrt (by unfold normSq2; linarith only [sq_nonneg v.1])
  fin_cases p <;> fin_cases q <;> first | exact (hf _).trans (by simpa [eqv, matApp] using hle) | exact (hs _).trans (by simpa [eqv, matApp] using hle)

private lemma deepArm_block_disk_exists
    {C_e K_end C_sh lam W_const m_disk_cut C_tr C_adj : ℝ}
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (H : ℤ → ℝ) (e₁ e₂ J_peak : ℤ) (goNeg : Bool)
    (armLen splitIdx : ℕ) (v_J : ℝ × ℝ) (d_J M_cut : ℝ)
    (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) (hCsh : 0 ≤ C_sh) (hlam1 : 1 ≤ lam) (hW : 1 ≤ W_const)
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J d_J ((2 - lam) / 1000) C_tr C_adj M_cut)
    (br : Fin out.numBlocks)
    (hend : ∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
      ((min (t - e₁).natAbs (t - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t)
    (hshape : ∀ j ≤ armLen, ∀ l ≤ j,
      H (if goNeg then J_peak - (j : ℤ) else J_peak + (j : ℤ)) ≤
        (2 - (2 - lam) / 24) * H (if goNeg then J_peak - (l : ℤ) else J_peak + (l : ℤ)) + C_sh)
    (hd1 : HasScaleTransferDisks F k orb e₁ W_const m_disk_cut)
    (hd2 : HasScaleTransferDisks F k orb e₂ W_const m_disk_cut) :
    let u_r := if goNeg then J_peak - (out.idx br.castSucc : ℤ) else J_peak + (out.idx br.castSucc : ℤ)
    let u_next := if goNeg then J_peak - (out.idx br.succ : ℤ) else J_peak + (out.idx br.succ : ℤ)
    let m := H u_r; let m' := H u_next
    let t₁ := min u_r u_next; let t₂ := max u_r u_next
    4 ≤ m → m_disk_cut ≤ m →
    3 * (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ) + 1 ≤ m ^ (4 / 3 : ℝ) →
    (∀ t ∈ Set.Icc t₁ t₂,
      t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))) ∧
    (∀ t ∈ Set.Icc t₁ t₂, m' ≤ H t ∧ H t ≤ (2 - (2 - lam) / 24) * m + C_sh) ∧
    ∃ (rad M_max : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      let I_seg := Finset.Icc t₁ t₂
      let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
      M_max = Finset.sup' I_seg ⟨u_r, Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩⟩
        (fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb u_r i)) ∧
      rad = Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max ∧
      (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
      (∀ i ∈ I_seg, Φ i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ i) U_disk ∧
        (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ U_disk → (Φ i (x, y)).1.im = 0 ∧ (Φ i (x, y)).2.im = 0) ∧
        (∀ ζ ∈ U_disk, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w =
          (DΦ i ζ 0 0 * w.1 + DΦ i ζ 0 1 * w.2, DΦ i ζ 1 0 * w.1 + DΦ i ζ 1 1 * w.2))) ∧
      (∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U_disk,
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
      (∀ i ∈ I_seg, ∀ ζ ∈ U_disk, ∀ p q : Fin 2,
        ‖DΦ i ζ p q - (transferMat (F.sec k).returnDeriv orb u_r i p q : ℂ)‖ ≤
          eucOpNorm (transferMat (F.sec k).returnDeriv orb u_r i) *
            (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2))) := by
  intro u_r u_next m m' t₁ t₂ hm_ge4 hm_disk hbe2
  have hsub_arm : ∀ t ∈ Set.Icc t₁ t₂,
      t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))) := fun t ht => by
    simp only [Set.mem_Icc] at ht ⊢
    have h1 := out.idx_le br.castSucc; have h2 := out.idx_le br.succ
    dsimp only [t₁, t₂, u_r, u_next] at ht
    rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> omega
  have hH_blk : ∀ t ∈ Set.Icc t₁ t₂, m' ≤ H t ∧ H t ≤ (2 - (2 - lam) / 24) * m + C_sh := fun t ht => by
    simp only [Set.mem_Icc] at ht
    have hlt_idx : out.idx br.castSucc < out.idx br.succ := out.idx_strictMono (Fin.castSucc_lt_succ (i := br))
    have hle2 := out.idx_le br.succ
    have hpos_j : ∃ j : ℕ, out.idx br.castSucc ≤ j ∧ j ≤ out.idx br.succ ∧
        t = if goNeg then J_peak - (j : ℤ) else J_peak + (j : ℤ) := by
      dsimp only [t₁, t₂, u_r, u_next] at ht
      rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn
      · simp only [hgn, ↓reduceIte] at ht ⊢
        rw [min_eq_right (by omega : J_peak - (out.idx br.succ : ℤ) ≤ J_peak - (out.idx br.castSucc : ℤ)),
          max_eq_left (by omega : J_peak - (out.idx br.succ : ℤ) ≤ J_peak - (out.idx br.castSucc : ℤ))] at ht
        exact ⟨(J_peak - t).toNat, by omega, by omega, by omega⟩
      · simp only [hgn, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        rw [min_eq_left (by omega : J_peak + (out.idx br.castSucc : ℤ) ≤ J_peak + (out.idx br.succ : ℤ)),
          max_eq_right (by omega : J_peak + (out.idx br.castSucc : ℤ) ≤ J_peak + (out.idx br.succ : ℤ))] at ht
        exact ⟨(t - J_peak).toNat, by omega, by omega, by omega⟩
    obtain ⟨j, hj1, hj2, rfl⟩ := hpos_j
    exact ⟨out.boundary_running_min br.succ j hj2, hshape j (hj2.trans hle2) (out.idx br.castSucc) hj1⟩
  let R_w : ℕ := Nat.floor ((C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ))
  have hnear : ∀ t ∈ Set.Icc t₁ t₂, min (t - e₁).natAbs (t - e₂).natAbs ≤ R_w := fun t ht => by
    have he_t := hend t (hsub_arm t ht); have hHt := (hH_blk t ht).2
    have h1 : ((min (t - e₁).natAbs (t - e₂).natAbs : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤
        C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e) := by
      rw [Nat.cast_min]
      have hdiv : (min ((t - e₁).natAbs : ℝ) ((t - e₂).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_e ≤
          K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e := by
        have := mul_le_mul_of_nonneg_left hHt (by linarith only [hKend] : 0 ≤ K_end); linarith only [he_t, this]
      exact ((div_le_iff₀ (by linarith only [hCe] : (0 : ℝ) < C_e)).mp hdiv).trans_eq (mul_comm _ _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    exact Nat.le_floor hpow
  have hRw3 : (3 * R_w + 1 : ℝ) ≤ W_const * m ^ (4 / 3 : ℝ) := by
    have hbase_nn : 0 ≤ C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e) := by
      have h1 : 0 ≤ (2 - (2 - lam) / 24) * m := by nlinarith only [hlam1, hm_ge4]
      exact mul_nonneg (by linarith only [hCe]) (add_nonneg (mul_nonneg (by linarith only [hKend]) (by linarith only [h1, hCsh])) (by linarith only [hCe]))
    have hfl : (R_w : ℝ) ≤ (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hbase_nn _)
    exact (by linarith only [hfl, hbe2] : (3 * R_w + 1 : ℝ) ≤ m ^ (4 / 3 : ℝ)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [hm_ge4]) _) hW)
  refine ⟨hsub_arm, hH_blk, ?_⟩
  rcases discrete_interval_near_one_of_two min_le_max hnear with h1 | h2
  · obtain ⟨Φ, DΦ, hΦ_id, hΦ_seg, hΦ_step, hΦ_err⟩ :=
      hd1 m hm_disk t₁ t₂ u_r (min_le_left _ _) (le_max_left _ _)
        ((by exact_mod_cast h1 t₁ ⟨le_rfl, min_le_max⟩ : ((t₁ - e₁).natAbs : ℝ) ≤ 3 * R_w + 1).trans hRw3)
        ((by exact_mod_cast h1 t₂ ⟨min_le_max, le_rfl⟩ : ((t₂ - e₁).natAbs : ℝ) ≤ 3 * R_w + 1).trans hRw3)
    exact ⟨_, _, Φ, DΦ, rfl, rfl, hΦ_id, hΦ_seg, hΦ_step, hΦ_err⟩
  · obtain ⟨Φ, DΦ, hΦ_id, hΦ_seg, hΦ_step, hΦ_err⟩ :=
      hd2 m hm_disk t₁ t₂ u_r (min_le_left _ _) (le_max_left _ _)
        ((by exact_mod_cast h2 t₁ ⟨le_rfl, min_le_max⟩ : ((t₁ - e₂).natAbs : ℝ) ≤ 3 * R_w + 1).trans hRw3)
        ((by exact_mod_cast h2 t₂ ⟨min_le_max, le_rfl⟩ : ((t₂ - e₂).natAbs : ℝ) ≤ 3 * R_w + 1).trans hRw3)
    exact ⟨_, _, Φ, DΦ, rfl, rfl, hΦ_id, hΦ_seg, hΦ_step, hΦ_err⟩

private lemma transfer_unext_rpow_bound {C_tr C_tr0 C_adj m m' : ℝ}
    (hCtr1 : 1 ≤ C_tr) (hCtr0 : 1 ≤ C_tr0) (hm4 : 4 ≤ m) (hm'0 : 0 ≤ m')
    (hm'_lo : m - 2 - C_adj * Real.log (2 + m) ≤ m') (hm'_hi : m' ≤ m) :
    C_tr0 * (2 + |m'|) ^ C_tr0 * Real.exp (m + m' - 2 * m') ≤
      max C_tr C_tr0 * Real.exp 2 * (2 + m) ^ (max C_tr C_tr0 + C_adj) := by
  have hCtrm1 : 1 ≤ max C_tr C_tr0 := le_trans hCtr1 (le_max_left _ _)
  have hexp_diff : Real.exp (m + m' - 2 * m') ≤ Real.exp 2 * (2 + m) ^ C_adj := by
    calc Real.exp (m + m' - 2 * m') ≤ Real.exp (2 + C_adj * Real.log (2 + m)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 2 * Real.exp (Real.log (2 + m) * C_adj) := by rw [Real.exp_add]; congr 2; ring
      _ = Real.exp 2 * (2 + m) ^ C_adj := by rw [← Real.rpow_def_of_pos (by linarith : 0 < 2 + m)]
  have hpow_m : (2 + m') ^ C_tr0 ≤ (2 + m) ^ (max C_tr C_tr0) :=
    (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _))
  rw [abs_of_nonneg hm'0]
  calc C_tr0 * (2 + m') ^ C_tr0 * Real.exp (m + m' - 2 * m')
      ≤ max C_tr C_tr0 * (2 + m) ^ (max C_tr C_tr0) * (Real.exp 2 * (2 + m) ^ C_adj) :=
        mul_le_mul (mul_le_mul (le_max_right _ _) hpow_m (by positivity) (by linarith))
          hexp_diff (Real.exp_pos _).le (by positivity)
    _ = max C_tr C_tr0 * Real.exp 2 * ((2 + m) ^ (max C_tr C_tr0) * (2 + m) ^ C_adj) := by ring
    _ = max C_tr C_tr0 * Real.exp 2 * (2 + m) ^ (max C_tr C_tr0 + C_adj) := by rw [← Real.rpow_add (by linarith : 0 < 2 + m)]

private lemma u_src_norm_lt_rad_scalar {A_maj m κ M_max rad tn un : ℝ}
    (hAmaj : 1 ≤ A_maj) (hm4 : 4 ≤ m) (hκ : 0 < κ) (hM1 : 1 ≤ M_max)
    (hMle : M_max ≤ Real.exp ((1 - 35 * κ) * m)) (hrad : rad = Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max)
    (hmr : 2 * A_maj * (2 + m) ^ A_maj * Real.exp (m ^ (9 / 10 : ℝ) - 27 * κ * m) < 1 / 2)
    (htn : tn < Real.exp (2 * κ * m)) (hun : un ≤ A_maj * (2 + m) ^ A_maj * Real.exp (-m) * tn) :
    un < rad := by
  have hrad_lb : Real.exp (-(m ^ (9 / 10 : ℝ)) - (1 - 35 * κ) * m) ≤ rad := by
    rw [hrad, Real.exp_sub, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hMle) (Real.exp_pos _).le
  have hstep1 : A_maj * (2 + m) ^ A_maj * Real.exp (-m) * tn ≤ A_maj * (2 + m) ^ A_maj * Real.exp (-m + 2 * κ * m) := by
    rw [Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htn.le (Real.exp_pos _).le) (by positivity)
  have hstep2 : A_maj * (2 + m) ^ A_maj * Real.exp (-m + 2 * κ * m) < Real.exp (-(m ^ (9 / 10 : ℝ)) - (1 - 35 * κ) * m) := by
    have hmul := mul_lt_mul_of_pos_right hmr (Real.exp_pos (-(m ^ (9 / 10 : ℝ)) - (1 - 35 * κ) * m))
    have hrew : 2 * A_maj * (2 + m) ^ A_maj * Real.exp (m ^ (9 / 10 : ℝ) - 27 * κ * m) *
          Real.exp (-(m ^ (9 / 10 : ℝ)) - (1 - 35 * κ) * m) =
        2 * A_maj * (2 + m) ^ A_maj * Real.exp (-m + 8 * κ * m) := by
      rw [mul_assoc (2 * A_maj * (2 + m) ^ A_maj), ← Real.exp_add]; congr 2; ring
    rw [hrew] at hmul
    have hexp28 : Real.exp (-m + 2 * κ * m) ≤ Real.exp (-m + 8 * κ * m) := Real.exp_le_exp.mpr (by nlinarith)
    have hpos_a : 0 < A_maj * (2 + m) ^ A_maj := by positivity
    have h2le : A_maj * (2 + m) ^ A_maj * Real.exp (-m + 2 * κ * m) ≤
        2 * A_maj * (2 + m) ^ A_maj * Real.exp (-m + 8 * κ * m) := by nlinarith [Real.exp_pos (-m + 2 * κ * m)]
    linarith [Real.exp_pos (-(m ^ (9 / 10 : ℝ)) - (1 - 35 * κ) * m)]
  exact (hun.trans hstep1).trans_lt (hstep2.trans_le hrad_lb)

private lemma deepArm_block_transfer_bounds
    {C_s C_e K_end C_sh lam W_const m_disk_cut C_tr C_tr0 C_adj : ℝ}
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (h_base H : ℤ → ℝ) (e : ℤ → ℝ × ℝ) (e₁ e₂ J_peak : ℤ) (goNeg : Bool)
    (armLen splitIdx : ℕ) (v_J : ℝ × ℝ) (M_cut : ℝ)
    (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) (hCsh : 0 ≤ C_sh) (hlam1 : 1 ≤ lam) (hlam2 : lam < 2)
    (hW : 1 ≤ W_const) (hCtr1 : 1 ≤ C_tr) (hCtr0 : 1 ≤ C_tr0)
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J (det2 (e J_peak) v_J) ((2 - lam) / 1000) C_tr C_adj M_cut)
    (br : Fin out.numBlocks)
    (hcons : IsConsistentSectionOrbit F k orb h_base e) (c_off : ℝ) (hH_eq : ∀ t : ℤ, H t = h_base t + c_off)
    (hstep : ∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
      eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ C_s * (2 + (min (t - e₁).natAbs (t - e₂).natAbs : ℝ)) ^ C_s)
    (hend : ∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
      ((min (t - e₁).natAbs (t - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t)
    (hshape : ∀ j ≤ armLen, ∀ l ≤ j,
      H (if goNeg then J_peak - (j : ℤ) else J_peak + (j : ℤ)) ≤
        (2 - (2 - lam) / 24) * H (if goNeg then J_peak - (l : ℤ) else J_peak + (l : ℤ)) + C_sh)
    (hd1 : HasScaleTransferDisks F k orb e₁ W_const m_disk_cut)
    (hd2 : HasScaleTransferDisks F k orb e₂ W_const m_disk_cut)
    (hT_unif : ∀ (a b : ℤ) (m : ℝ), a ≤ b →
      (∀ t ∈ Set.Icc a b, ((F.sec k).returnDeriv (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
        matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1)) →
      (∀ t ∈ Set.Icc a b, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ C_s * (2 + (min (t - e₁).natAbs (t - e₂).natAbs : ℝ)) ^ C_s) →
      (∀ t ∈ Set.Icc a b, ((min (t - e₁).natAbs (t - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t) →
      (∀ t ∈ Set.Icc a b, m ≤ H t) → ∀ i ∈ Set.Icc a b, ∀ j ∈ Set.Icc a b,
      eucOpNorm (transferMat (F.sec k).returnDeriv orb i j) ≤ C_tr0 * (2 + |m|) ^ C_tr0 * Real.exp (H i + H j - 2 * m)) :
    let u_r := if goNeg then J_peak - (out.idx br.castSucc : ℤ) else J_peak + (out.idx br.castSucc : ℤ)
    let u_next := if goNeg then J_peak - (out.idx br.succ : ℤ) else J_peak + (out.idx br.succ : ℤ)
    let m := H u_r; let m' := H u_next; let κ := (2 - lam) / 1000
    let C_tr_m := max C_tr C_tr0; let A_maj := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
    let B_T := 2 * C_tr_m * Real.exp 2 * (2 + m) ^ (C_tr_m + C_adj)
    4 ≤ m → 0 ≤ m' → m_disk_cut ≤ m →
    ((∀ H_k ≤ (2 - (2 - lam) / 24) * m + C_sh,
        C_tr_m * (2 + |m'|) ^ C_tr_m * Real.exp (m + H_k - 2 * m') ≤ Real.exp ((1 - 35 * κ) * m)) ∧
      3 * (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ) + 1 ≤ m ^ (4 / 3 : ℝ)) →
    2 * A_maj * (2 + m) ^ A_maj * Real.exp (m ^ (9 / 10 : ℝ) - 27 * κ * m) < 1 / 2 →
    ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      let I_seg := Finset.Icc (min u_r u_next) (max u_r u_next)
      let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
      (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
      (∀ i ∈ I_seg, Φ i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ i) U_disk ∧
        (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ U_disk → (Φ i (x, y)).1.im = 0 ∧ (Φ i (x, y)).2.im = 0) ∧
        (∀ ζ ∈ U_disk, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w =
          (DΦ i ζ 0 0 * w.1 + DΦ i ζ 0 1 * w.2, DΦ i ζ 1 0 * w.1 + DΦ i ζ 1 1 * w.2))) ∧
      (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
      (∀ ζ ∈ U_disk, ∀ p q : Fin 2, ‖DΦ u_next ζ p q‖ ≤ B_T) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)),
        ‖(out.u_arm u_r t).1‖ ^ 2 + ‖(out.u_arm u_r t).2‖ ^ 2 < rad ^ 2) := by
  intro u_r u_next m m' κ C_tr_m A_maj B_T hm_ge4 hm'_ge0 hm_disk hbe hmr_lt
  have hκ : 0 < κ := by dsimp [κ]; linarith only [hlam2]
  have hCtrm1 : 1 ≤ C_tr_m := le_trans hCtr1 (le_max_left _ _)
  have hAmaj1 : 1 ≤ A_maj := by
    have h1 : C_tr ≤ max (4 * Real.sqrt 2 * C_tr) C_tr := le_max_right _ _
    dsimp [A_maj]; linarith only [hCtr1, h1]
  have hdrop := out.boundary_drop br
  set t₁ := min u_r u_next; set t₂ := max u_r u_next
  obtain ⟨hsub_arm, hH_blk, rad, M_max, Φ, DΦ, hMmax_eq, hrad_eq, hΦ_id, hΦ_seg, hΦ_step, hΦ_err⟩ :=
    deepArm_block_disk_exists F k orb H e₁ e₂ J_peak goNeg armLen splitIdx v_J (det2 (e J_peak) v_J) M_cut
      hCe hKend hCsh hlam1 hW out br hend hshape hd1 hd2 hm_ge4 hm_disk hbe.2
  have hMmax_ge1 : 1 ≤ M_max := by
    rw [hMmax_eq]
    have h1 := Finset.le_sup' (fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb u_r i))
      (Finset.mem_Icc.mpr ⟨min_le_left u_r u_next, le_max_left u_r u_next⟩)
    rw [transferMat_self] at h1
    exact one_le_eucOpNorm_one.trans h1
  have hT_blk : ∀ i ∈ Set.Icc t₁ t₂,
      eucOpNorm (transferMat (F.sec k).returnDeriv orb u_r i) ≤
        C_tr0 * (2 + |m'|) ^ C_tr0 * Real.exp (m + H i - 2 * m') := fun i hi =>
    hT_unif t₁ t₂ m' min_le_max
      (fun t _ => ⟨(hcons.2 t).2.2.2.1, (hcons.2 t).2.2.2.2.1, by
        have h1 := (hcons.2 t).2.2.2.2.2.1
        rwa [hH_eq (t + 1), hH_eq t, show h_base (t + 1) + c_off - (h_base t + c_off) = h_base (t + 1) - h_base t by ring]⟩)
      (fun t ht => hstep t (hsub_arm t ht)) (fun t ht => hend t (hsub_arm t ht))
      (fun t ht => (hH_blk t ht).1) u_r ⟨min_le_left _ _, le_max_left _ _⟩ i hi
  have hMmax_le : M_max ≤ Real.exp ((1 - 35 * κ) * m) := by
    rw [hMmax_eq]
    apply Finset.sup'_le
    intro i hi
    have hi_cc : i ∈ Set.Icc t₁ t₂ := Finset.mem_Icc.mp hi
    have hle_ctr : C_tr0 * (2 + |m'|) ^ C_tr0 ≤ C_tr_m * (2 + |m'|) ^ C_tr_m :=
      mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg m']) (le_max_right _ _))
        (Real.rpow_nonneg (by linarith only [abs_nonneg m']) _) (by linarith only [hCtrm1])
    exact ((hT_blk i hi_cc).trans (mul_le_mul_of_nonneg_right hle_ctr (Real.exp_pos _).le)).trans (hbe.1 (H i) (hH_blk i hi_cc).2)
  have hunext_in : u_next ∈ Finset.Icc t₁ t₂ := Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩
  have hT_unext : eucOpNorm (transferMat (F.sec k).returnDeriv orb u_r u_next) ≤
      C_tr_m * Real.exp 2 * (2 + m) ^ (C_tr_m + C_adj) :=
    (hT_blk u_next ⟨min_le_right _ _, le_max_right _ _⟩).trans
      (transfer_unext_rpow_bound hCtr1 hCtr0 hm_ge4 hm'_ge0 hdrop.1 hdrop.2)
  have hDΦ_bd : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ p q : Fin 2, ‖DΦ u_next ζ p q‖ ≤ B_T := fun ζ hζ p q => by
    have herr := hΦ_err u_next hunext_in ζ hζ p q
    have hrad_pos : 0 < rad := by rw [hrad_eq]; exact div_pos (Real.exp_pos _) (by linarith only [hMmax_ge1])
    have hfac : Real.exp (m ^ (9 / 10 : ℝ)) * M_max * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) ≤ 1 := by
      have h1 : Real.exp (m ^ (9 / 10 : ℝ)) * M_max * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) ≤
          Real.exp (m ^ (9 / 10 : ℝ)) * M_max * rad :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hrad_pos.le, hζ.le⟩)
          (mul_nonneg (Real.exp_pos _).le (by linarith only [hMmax_ge1]))
      have h2 : Real.exp (m ^ (9 / 10 : ℝ)) * M_max * rad = 1 := by
        have hrad' : rad = Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max := hrad_eq
        rw [hrad', div_eq_mul_inv (a := Real.exp (-(m ^ (9 / 10 : ℝ)))), mul_comm (Real.exp (-(m ^ (9 / 10 : ℝ)))),
          ← mul_assoc, mul_assoc (Real.exp (m ^ (9 / 10 : ℝ))), mul_inv_cancel₀ (by linarith only [hMmax_ge1]), mul_one,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      exact h1.trans_eq h2
    have hTpq : ‖(transferMat (F.sec k).returnDeriv orb u_r u_next p q : ℂ)‖ ≤
        eucOpNorm (transferMat (F.sec k).returnDeriv orb u_r u_next) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_matrix_entry_le_eucOpNorm _ p q
    have htri := norm_add_le (DΦ u_next ζ p q - (transferMat (F.sec k).returnDeriv orb u_r u_next p q : ℂ))
      (transferMat (F.sec k).returnDeriv orb u_r u_next p q : ℂ)
    rw [sub_add_cancel] at htri
    have h1 := herr.trans (mul_le_of_le_one_right (eucOpNorm_nonneg _) hfac)
    have hBT_eq : B_T = 2 * (C_tr_m * Real.exp 2 * (2 + m) ^ (C_tr_m + C_adj)) := by dsimp only [B_T]; ring
    linarith only [htri, h1, hTpq, hT_unext, hBT_eq]
  have h28 : 2 * κ * m ≤ 8 * κ * m := by nlinarith only [hκ, hm_ge4]
  have hu_src_in : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)),
      ‖(out.u_arm u_r t).1‖ ^ 2 + ‖(out.u_arm u_r t).2‖ ^ 2 < rad ^ 2 := fun t ht => by
    have ht_norm : ‖t‖ < Real.exp (2 * κ * m) := by rw [mem_ball, dist_zero_right] at ht; exact ht
    have ht_8 : t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m)) := ball_subset_ball (Real.exp_le_exp.mpr h28) ht
    have hlt_rad : norm2C (out.u_arm u_r t) < rad :=
      u_src_norm_lt_rad_scalar hAmaj1 hm_ge4 hκ hMmax_ge1 hMmax_le hrad_eq hmr_lt ht_norm
        ((out.boundary_bounds br.castSucc).2.2.2.1 t ht_8).2
    have hsq := sq_lt_sq' (by linarith only [hlt_rad, norm2C_nonneg (out.u_arm u_r t)]) hlt_rad
    rwa [norm2C_sq] at hsq
  exact ⟨rad, Φ, DΦ, hΦ_id, hΦ_seg, hΦ_step, hDΦ_bd, hu_src_in⟩

lemma deepArm_single_block_shear
    {C_s C_e K_end C_sh lam W_const m_disk_cut C_tr C_tr0 C_adj : ℝ} {q : ℕ}
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (h_base H : ℤ → ℝ) (e : ℤ → ℝ × ℝ) (e₁ e₂ J_peak : ℤ) (goNeg : Bool)
    (armLen splitIdx : ℕ) (v_J : ℝ × ℝ) (M_cut T : ℝ)
    (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) (hCsh : 0 ≤ C_sh) (hlam1 : 1 ≤ lam) (hlam2 : lam < 2)
    (hW : 1 ≤ W_const) (hCtr1 : 1 ≤ C_tr) (hCtr0 : 1 ≤ C_tr0) (_hCadj1 : 1 ≤ C_adj)
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J (det2 (e J_peak) v_J) ((2 - lam) / 1000) C_tr C_adj M_cut)
    (br : Fin out.numBlocks)
    (D_src D_dst : ℂ → ℂ × ℂ)
    (hcons : IsConsistentSectionOrbit F k orb h_base e) (c_off : ℝ) (hH_eq : ∀ t : ℤ, H t = h_base t + c_off)
    (hstep : ∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
      eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ C_s * (2 + (min (t - e₁).natAbs (t - e₂).natAbs : ℝ)) ^ C_s)
    (hend : ∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
      ((min (t - e₁).natAbs (t - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t)
    (hshape : ∀ j ≤ armLen, ∀ l ≤ j,
      H (if goNeg then J_peak - (j : ℤ) else J_peak + (j : ℤ)) ≤
        (2 - (2 - lam) / 24) * H (if goNeg then J_peak - (l : ℤ) else J_peak + (l : ℤ)) + C_sh)
    (hgerm : ∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧ (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1))
    (hd1 : HasScaleTransferDisks F k orb e₁ W_const m_disk_cut)
    (hd2 : HasScaleTransferDisks F k orb e₂ W_const m_disk_cut)
    (hT_unif : ∀ (a b : ℤ) (m : ℝ), a ≤ b →
      (∀ t ∈ Set.Icc a b, ((F.sec k).returnDeriv (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
        matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1)) →
      (∀ t ∈ Set.Icc a b, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ C_s * (2 + (min (t - e₁).natAbs (t - e₂).natAbs : ℝ)) ^ C_s) →
      (∀ t ∈ Set.Icc a b, ((min (t - e₁).natAbs (t - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t) →
      (∀ t ∈ Set.Icc a b, m ≤ H t) → ∀ i ∈ Set.Icc a b, ∀ j ∈ Set.Icc a b,
      eucOpNorm (transferMat (F.sec k).returnDeriv orb i j) ≤ C_tr0 * (2 + |m|) ^ C_tr0 * Real.exp (H i + H j - 2 * m)) :
    let u_r := if goNeg then J_peak - (out.idx br.castSucc : ℤ) else J_peak + (out.idx br.castSucc : ℤ)
    let u_next := if goNeg then J_peak - (out.idx br.succ : ℤ) else J_peak + (out.idx br.succ : ℤ)
    let m := H u_r; let m' := H u_next; let κ := (2 - lam) / 1000
    let C_tr_m := max C_tr C_tr0; let A_maj := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
    4 ≤ m → 0 ≤ m' → m_disk_cut ≤ m → 0 ≤ T → T + 1 ≤ Real.exp (κ * m) →
    ((∀ H_k ≤ (2 - (2 - lam) / 24) * m + C_sh,
        C_tr_m * (2 + |m'|) ^ C_tr_m * Real.exp (m + H_k - 2 * m') ≤ Real.exp ((1 - 35 * κ) * m)) ∧
      3 * (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ) + 1 ≤ m ^ (4 / 3 : ℝ)) →
    64 * (2 * C_tr_m * Real.exp 2 * (2 + m) ^ (C_tr_m + C_adj)) ≤ Real.exp m →
    2 * A_maj * (2 + m) ^ A_maj * Real.exp (m ^ (9 / 10 : ℝ) - 27 * κ * m) < 1 / 2 →
    DifferentiableOn ℂ D_src (ball (0 : ℂ) (Real.exp (2 * κ * m))) →
    (∀ x : ℝ, |x| < Real.exp (2 * κ * m) → (D_src x).1.im = 0 ∧ (D_src x).2.im = 0) →
    (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)), Step3.det2C (D_src t) (deriv (out.u_arm u_r) t) = 1 ∧ norm2C (D_src t) ≤ 4 * Real.exp m) →
    DifferentiableOn ℂ D_dst (ball (0 : ℂ) (Real.exp (2 * κ * m))) →
    (∀ x : ℝ, |x| < Real.exp (2 * κ * m) → (D_dst x).1.im = 0 ∧ (D_dst x).2.im = 0) →
    (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)), Step3.det2C (D_dst t) (deriv (out.u_arm u_next) t) = 1 ∧ norm2C (D_dst t) ≤ 4 * Real.exp m) →
    ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (U_r : ℂ → ℂ),
      let I_seg := Finset.Icc (min u_r u_next) (max u_r u_next)
      let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
      (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
      (∀ i ∈ I_seg, DifferentiableOn ℂ (Φ i) U_disk) ∧
      (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)),
        ‖(out.u_arm u_r t).1‖ ^ 2 + ‖(out.u_arm u_r t).2‖ ^ 2 < rad ^ 2 ∧ Φ u_next (out.u_arm u_r t) = out.u_arm u_next t) ∧
      DifferentiableOn ℂ U_r (ball (0 : ℂ) (Real.exp (2 * κ * m))) ∧
      (∀ x : ℝ, |x| < Real.exp (2 * κ * m) → (U_r x).im = 0) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)),
        IsFrameShearC (fderiv ℂ (Φ u_next) (out.u_arm u_r t))
          (D_src t) (deriv (out.u_arm u_r) t) (D_dst t) (deriv (out.u_arm u_next) t) (U_r t)) ∧
      (∀ t ∈ closedBall (0 : ℂ) (Real.exp (κ * m)), ‖U_r t‖ ≤ Real.exp (3 * m)) := by
  intro u_r u_next m m' κ C_tr_m A_maj hm_ge4 hm'_ge0 hm_disk hT hTR hbe hBT_le hmr_lt
    hDsrc_d hDsrc_r hDsrc_bd hDdst_d hDdst_r hDdst_bd
  have hκ : 0 < κ := by dsimp [κ]; linarith only [hlam2]
  have hCtrm1 : 1 ≤ C_tr_m := le_trans hCtr1 (le_max_left _ _)
  obtain ⟨rad, Φ, DΦ, hΦ_id, hΦ_seg, hΦ_step, hDΦ_bd, hu_src_in⟩ :=
    deepArm_block_transfer_bounds F k orb h_base H e e₁ e₂ J_peak goNeg armLen splitIdx v_J M_cut
      hCe hKend hCsh hlam1 hlam2 hW hCtr1 hCtr0 out br hcons c_off hH_eq hstep hend hshape hd1 hd2
      hT_unif hm_ge4 hm'_ge0 hm_disk hbe hmr_lt
  have hunext_in : u_next ∈ Finset.Icc (min u_r u_next) (max u_r u_next) := Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩
  have hΦ_det : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → cJacDet (Φ u_next) ζ = 1 :=
    cJacDet_eq_one_of_sectionLiftStep_chain F (min_le_left u_r u_next) (le_max_left u_r u_next) hΦ_id
      (fun i hi => (hΦ_seg i hi).2.1) (fun i hi1 hi2 ζ hζ => hΦ_step i hi1 hi2 ζ hζ)
      (fun i _ _ => by obtain ⟨gF, _, hg_d, hg_eq, _, hg_det⟩ := hgerm i; exact ⟨gF, hg_d, hg_eq, hg_det⟩) u_next hunext_in
  have h28 : 2 * κ * m ≤ 8 * κ * m := by nlinarith only [hκ, hm_ge4]
  have hmap_eq : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)), Φ u_next (out.u_arm u_r t) = out.u_arm u_next t :=
    block_map_agrees_with_u_arm (Real.exp_pos _) rfl rfl
      (fun i _ _ => by
        obtain ⟨gF, gI, _, hg_eq, hg_inv, _⟩ := hgerm i
        have hBz : 2 ≤ (F.sec k).stepBound (orb i) := (hcons.2 i).2.2.2.2.2.2.1
        refine ⟨(2 * (F.sec k).stepBound (orb i) ^ 2)⁻¹, by positivity, fun ζ₁ ζ₂ h1 h2 heq => ?_⟩
        have hr_lt : (2 * (F.sec k).stepBound (orb i) ^ 2)⁻¹ ≤ ((F.sec k).stepBound (orb i))⁻¹ :=
          inv_anti₀ (by linarith only [hBz]) (by nlinarith only [hBz])
        have h1' := h1.trans_le (pow_le_pow_left₀ (by positivity) hr_lt 2)
        have h2' := h2.trans_le (pow_le_pow_left₀ (by positivity) hr_lt 2)
        rw [← hg_eq ζ₁ h1', ← hg_eq ζ₂ h2'] at heq
        have := congrArg gI heq; rwa [hg_inv ζ₁ h1, hg_inv ζ₂ h2] at this)
      hΦ_id (fun i hi => (hΦ_seg i hi).2.1) (fun i hi => (hΦ_seg i hi).1)
      (fun i hi1 hi2 ζ hζ => (hΦ_step i hi1 hi2 ζ hζ).2)
      (fun i hi => ((out.block_bounds br).1 i hi).2.1.mono (ball_subset_ball (Real.exp_le_exp.mpr h28)))
      (fun i hi => ((out.block_bounds br).1 i hi).1) hu_src_in
      (fun i hi1 hi2 t ht => ((out.block_bounds br).2 i hi1 hi2 t (ball_subset_ball (Real.exp_le_exp.mpr h28) ht)).2)
  have hbb_r := out.boundary_bounds br.castSucc
  have hsub_28 : ball (0 : ℂ) (Real.exp (2 * κ * m)) ⊆ ball (0 : ℂ) (Real.exp (8 * κ * m)) :=
    ball_subset_ball (Real.exp_le_exp.mpr h28)
  have hsh_blk := single_deep_block_shear_bound (q := q) hκ (by linarith only [hm_ge4] : 0 < m)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hCtrm1])) (Real.exp_pos _).le)
      (Real.rpow_nonneg (by linarith only [hm_ge4]) _))
    hBT_le hT hTR (hΦ_seg u_next hunext_in).2.1 (hΦ_seg u_next hunext_in).2.2.1 hΦ_det
    (hΦ_seg u_next hunext_in).2.2.2 hDΦ_bd (hbb_r.2.1.mono hsub_28)
    (fun x hx => hbb_r.2.2.1 x (hx.trans_le (Real.exp_le_exp.mpr h28)))
    hu_src_in hmap_eq hDsrc_d hDdst_d hDsrc_r hDdst_r
    (fun t ht => (hDsrc_bd t ht).1) (fun t ht => (hDdst_bd t ht).1)
    (fun t ht => (hDsrc_bd t ht).2) (fun t ht => (hDdst_bd t ht).2)
  exact ⟨rad, Φ, fun t => Step3.det2C (D_dst t) (fderiv ℂ (Φ u_next) (out.u_arm u_r t) (D_src t)),
    hΦ_id, fun i hi => (hΦ_seg i hi).2.1, hΦ_step,
    fun t ht => ⟨hu_src_in t ht, hmap_eq t ht⟩,
    hsh_blk.1, hsh_blk.2.1, hsh_blk.2.2.1, hsh_blk.2.2.2.1⟩

end

end SmallParameterStandardMap.R22.Step6
