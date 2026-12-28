module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2a1_PowerSeriesAlg

@[expose] public section

/-!
# `R02` Stage 2a2: Completeness, 1-Variable Functional Calculus, and 2-Variable Composition (`R02` Sec 3)

Extends the weighted `ℓ¹_r` power series Banach algebra (`Step2a1_PowerSeriesAlg.lean`) with:
- Completeness under summable `s2Norm r` increments,
- Evaluation homomorphism `s2Eval_mul` and `s2Eval_pow`,
- 1-variable functional calculus `s2Comp1 α z` (norm bound, `I`-series preservation, Lipschitz bound, evaluation),
- 2-variable composition `s2Comp2 P f g` (order-2 norm bound, Lipschitz bound, evaluation).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric
open scoped Topology BigOperators

/-! ## 1. Evaluation homomorphism for `s2Mul` and `s2Pow` -/

lemma s2Eval_mul {r : ℝ} {a b : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (ha : HasS2Norm r a) (hb : HasS2Norm r b)
    {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    s2Eval (s2Mul a b) u v = s2Eval a u v * s2Eval b u v := by
  have hab := (hasS2Norm_mul_and_le hr ha hb).1
  have hsum_a := summable_s2Eval hr ha hu hv
  have hsum_b := summable_s2Eval hr hb hu hv
  have hsum_ab := summable_s2Eval hr hab hu hv
  -- Compare truncated sums on square boxes `range (N+1) ×ˢ range (N+1)`
  have hsq_tend : ∀ {c : ℕ × ℕ → ℂ}, Summable (fun p : ℕ × ℕ => c p * u ^ p.1 * v ^ p.2) →
      Tendsto (fun N : ℕ => ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), c p * u ^ p.1 * v ^ p.2)
        atTop (𝓝 (s2Eval c u v)) := by
    intro c hc
    have hcov : Tendsto (fun N : ℕ => Finset.range (N + 1) ×ˢ Finset.range (N + 1)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup (fun p => max p.1 p.2), fun N hN p hp => ?_⟩
      simp only [Finset.mem_product, Finset.mem_range]
      have h1 : p.1 ≤ s.sup (fun q : ℕ × ℕ => max q.1 q.2) :=
        (le_max_left _ _).trans (Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp)
      have h2 : p.2 ≤ s.sup (fun q : ℕ × ℕ => max q.1 q.2) :=
        (le_max_right _ _).trans (Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp)
      omega
    exact hc.hasSum.comp hcov
  have hlim_lhs := hsq_tend hsum_ab
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), a p * u ^ p.1 * v ^ p.2) *
      (∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), b q * u ^ q.1 * v ^ q.2))
      atTop (𝓝 (s2Eval a u v * s2Eval b u v)) :=
    (hsq_tend hsum_a).mul (hsq_tend hsum_b)
  -- Show difference of truncated sums at N tends to 0 by bounding outside terms with `s2Norm` tails
  have hdiff : Tendsto (fun N : ℕ =>
      (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), s2Mul a b p * u ^ p.1 * v ^ p.2) -
      (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), a p * u ^ p.1 * v ^ p.2) *
      (∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), b q * u ^ q.1 * v ^ q.2)) atTop (𝓝 0) := by
    let F : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun pq =>
      (a pq.1 * u ^ pq.1.1 * v ^ pq.1.2) * (b pq.2 * u ^ pq.2.1 * v ^ pq.2.2)
    have hF_norm : ∀ pq : (ℕ × ℕ) × (ℕ × ℕ),
        ‖F pq‖ ≤ (‖a pq.1‖ * r ^ (pq.1.1 + pq.1.2)) * (‖b pq.2‖ * r ^ (pq.2.1 + pq.2.2)) := fun pq => by
      dsimp [F]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
        pow_add, pow_add]
      have h1 : ‖a pq.1‖ * ‖u‖ ^ pq.1.1 * ‖v‖ ^ pq.1.2 ≤ ‖a pq.1‖ * (r ^ pq.1.1 * r ^ pq.1.2) := by
        have hm := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu pq.1.1) (pow_le_pow_left₀ (norm_nonneg _) hv pq.1.2)
          (by positivity) (by positivity)
        calc ‖a pq.1‖ * ‖u‖ ^ pq.1.1 * ‖v‖ ^ pq.1.2 = ‖a pq.1‖ * (‖u‖ ^ pq.1.1 * ‖v‖ ^ pq.1.2) := by ring
          _ ≤ ‖a pq.1‖ * (r ^ pq.1.1 * r ^ pq.1.2) := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      have h2 : ‖b pq.2‖ * ‖u‖ ^ pq.2.1 * ‖v‖ ^ pq.2.2 ≤ ‖b pq.2‖ * (r ^ pq.2.1 * r ^ pq.2.2) := by
        have hm := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu pq.2.1) (pow_le_pow_left₀ (norm_nonneg _) hv pq.2.2)
          (by positivity) (by positivity)
        calc ‖b pq.2‖ * ‖u‖ ^ pq.2.1 * ‖v‖ ^ pq.2.2 = ‖b pq.2‖ * (‖u‖ ^ pq.2.1 * ‖v‖ ^ pq.2.2) := by ring
          _ ≤ ‖b pq.2‖ * (r ^ pq.2.1 * r ^ pq.2.2) := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
    have hF_sum : Summable (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => ‖F pq‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF_norm
        (ha.mul_of_nonneg hb (fun _ => by positivity) (fun _ => by positivity))
    -- Express both finite sums as sums of `F` over `T N` and `B N ×ˢ B N`, both containing `B (N/2) ×ˢ B (N/2)`
    let B : ℕ → Finset (ℕ × ℕ) := fun N => Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    let T : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun N =>
      (B N).biUnion fun p => (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)).image
        fun ij => (ij, (p.1 - ij.1, p.2 - ij.2))
    have hT_eq : ∀ N, ∑ p ∈ B N, s2Mul a b p * u ^ p.1 * v ^ p.2 = ∑ pq ∈ T N, F pq := by
      intro N
      have hdisj : Set.PairwiseDisjoint (B N : Set (ℕ × ℕ))
          (fun p => (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)).image
            fun ij => (ij, (p.1 - ij.1, p.2 - ij.2))) := by
        intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro pq h1 h2
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at h1 h2
        rcases h1 with ⟨ij1, ⟨hi1, hj1⟩, rfl⟩
        rcases h2 with ⟨ij2, ⟨hi2, hj2⟩, heq⟩
        have hfst : ij2 = ij1 := congrArg Prod.fst heq
        have hsnd : (p2.1 - ij2.1, p2.2 - ij2.2) = (p1.1 - ij1.1, p1.2 - ij1.2) := congrArg Prod.snd heq
        subst hfst
        exact hne (Prod.ext (by have := congrArg Prod.fst hsnd; omega) (by have := congrArg Prod.snd hsnd; omega))
      rw [show T N = _ from rfl, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h), Finset.sum_product]
      unfold s2Mul
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi' : i ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have he1 : i + (p.1 - i) = p.1 := by omega
      have he2 : j + (p.2 - j) = p.2 := by omega
      have hu_pow : u ^ p.1 = u ^ i * u ^ (p.1 - i) := by rw [← pow_add, he1]
      have hv_pow : v ^ p.2 = v ^ j * v ^ (p.2 - j) := by rw [← pow_add, he2]
      dsimp [F]; rw [hu_pow, hv_pow]; ring
    have hB_eq : ∀ N, (∑ p ∈ B N, a p * u ^ p.1 * v ^ p.2) * (∑ q ∈ B N, b q * u ^ q.1 * v ^ q.2) =
        ∑ pq ∈ B N ×ˢ B N, F pq := fun N => by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hT_sub : ∀ N, T N ⊆ B N ×ˢ B N := fun N pq hpq => by
      simp only [T, B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hpq ⊢
      rcases hpq with ⟨p, ⟨hp1, hp2⟩, ij, ⟨hi, hj⟩, rfl⟩
      dsimp only; omega
    have hhalf_sub : ∀ N, B (N / 2) ×ˢ B (N / 2) ⊆ T N := fun N pq hpq => by
      simp only [T, B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hpq ⊢
      rcases hpq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨(pq.1.1 + pq.2.1, pq.1.2 + pq.2.2), ⟨by omega, by omega⟩, pq.1, ⟨by omega, by omega⟩, ?_⟩
      change (pq.1, (pq.1.1 + pq.2.1 - pq.1.1, pq.1.2 + pq.2.2 - pq.1.2)) = pq
      exact Prod.ext rfl (Prod.ext (Nat.add_sub_cancel_left _ _) (Nat.add_sub_cancel_left _ _))
    have htail : Tendsto (fun N : ℕ => ∑' pq : (ℕ × ℕ) × (ℕ × ℕ), ‖F pq‖ -
        ∑ pq ∈ B (N / 2) ×ˢ B (N / 2), ‖F pq‖) atTop (𝓝 0) := by
      have hcov : Tendsto (fun N : ℕ => B (N / 2) ×ˢ B (N / 2)) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro s
        let M : ℕ := s.sup fun pq => max (max pq.1.1 pq.1.2) (max pq.2.1 pq.2.2)
        refine ⟨2 * M + 2, fun N hN pq hpq => ?_⟩
        have hM : max (max pq.1.1 pq.1.2) (max pq.2.1 pq.2.2) ≤ M :=
          Finset.le_sup (f := fun pq : (ℕ × ℕ) × (ℕ × ℕ) => max (max pq.1.1 pq.1.2) (max pq.2.1 pq.2.2)) hpq
        simp only [B, Finset.mem_product, Finset.mem_range]
        omega
      have hsub := (tendsto_const_nhds (x := ∑' pq : (ℕ × ℕ) × (ℕ × ℕ), ‖F pq‖)).sub (hF_sum.hasSum.comp hcov)
      rwa [sub_self] at hsub
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    rw [sub_zero, hT_eq N, hB_eq N]
    have hdiff_set : ∑ pq ∈ T N, F pq - ∑ pq ∈ B N ×ˢ B N, F pq =
        -(∑ pq ∈ (B N ×ˢ B N) \ T N, F pq) := by
      have h := Finset.sum_sdiff (hT_sub N) (f := F)
      rw [← h]; ring
    rw [hdiff_set, norm_neg]
    calc ‖∑ pq ∈ (B N ×ˢ B N) \ T N, F pq‖
        ≤ ∑ pq ∈ (B N ×ˢ B N) \ T N, ‖F pq‖ := norm_sum_le _ _
      _ = ∑ pq ∈ B N ×ˢ B N, ‖F pq‖ - ∑ pq ∈ T N, ‖F pq‖ := by
          have := Finset.sum_sdiff (hT_sub N) (f := fun pq => ‖F pq‖); linarith
      _ ≤ ∑' pq, ‖F pq‖ - ∑ pq ∈ B (N / 2) ×ˢ B (N / 2), ‖F pq‖ := by
          have h1 : ∑ pq ∈ B N ×ˢ B N, ‖F pq‖ ≤ ∑' pq, ‖F pq‖ :=
            hF_sum.sum_le_tsum _ fun _ _ => norm_nonneg _
          have h2 : ∑ pq ∈ B (N / 2) ×ˢ B (N / 2), ‖F pq‖ ≤ ∑ pq ∈ T N, ‖F pq‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (hhalf_sub N) fun _ _ _ => norm_nonneg _
          linarith
  have hsub := hlim_lhs.sub hlim_rhs
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub hdiff)

lemma s2Eval_pow {r : ℝ} {a : ℕ × ℕ → ℂ} (hr : 0 ≤ r) (ha : HasS2Norm r a)
    {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (k : ℕ) :
    s2Eval (s2Pow a k) u v = (s2Eval a u v) ^ k := by
  induction k with
  | zero => simp [s2Pow, s2Eval_one]
  | succ k ih =>
    rw [s2Pow, s2Eval_mul hr (hasS2Norm_pow_and_le hr ha k).1 ha hu hv, ih, pow_succ]

/-! ## 2. Completeness of `s2Norm r` under summable increments -/

/-- If `a : ℕ → ℕ × ℕ → ℂ` satisfies `∑' k, s2Norm r (a k) < ∞`, then the coefficientwise sum
`p ↦ ∑' k, a k p` has finite `s2Norm r`, bounded by `∑' k, s2Norm r (a k)`, and evaluates to
`∑' k, s2Eval (a k) u v`. -/
theorem hasS2Norm_tsum_and_le {r : ℝ} (hr : 0 < r) {a : ℕ → ℕ × ℕ → ℂ}
    (ha : ∀ k, HasS2Norm r (a k)) (hsum : Summable (fun k => s2Norm r (a k))) :
    (∀ p, Summable (fun k => a k p)) ∧
    HasS2Norm r (fun p => ∑' k, a k p) ∧
    s2Norm r (fun p => ∑' k, a k p) ≤ ∑' k, s2Norm r (a k) ∧
    (∀ {u v : ℂ}, ‖u‖ ≤ r → ‖v‖ ≤ r →
      Summable (fun k => s2Eval (a k) u v) ∧
      s2Eval (fun p => ∑' k, a k p) u v = ∑' k, s2Eval (a k) u v) := by
  have hpt_sum : ∀ p : ℕ × ℕ, Summable (fun k => ‖a k p‖) := fun p => by
    have hrp : 0 < r ^ (p.1 + p.2) := pow_pos hr _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hsum.mul_right (r ^ (p.1 + p.2))⁻¹)
    exact (le_mul_inv_iff₀ hrp).mpr (norm_coeff_mul_pow_le hr.le (ha k) p)
  have hpt : ∀ p, Summable (fun k => a k p) := fun p => (hpt_sum p).of_norm
  have hfin : ∀ s : Finset (ℕ × ℕ),
      ∑ p ∈ s, ‖∑' k, a k p‖ * r ^ (p.1 + p.2) ≤ ∑' k, s2Norm r (a k) := by
    intro s
    have h1 : ∑ p ∈ s, ‖∑' k, a k p‖ * r ^ (p.1 + p.2) ≤
        ∑ p ∈ s, ∑' k, (‖a k p‖ * r ^ (p.1 + p.2)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hpt_sum p)) (by positivity)
    have h2 : ∑ p ∈ s, ∑' k, (‖a k p‖ * r ^ (p.1 + p.2)) =
        ∑' k, ∑ p ∈ s, (‖a k p‖ * r ^ (p.1 + p.2)) :=
      (Summable.tsum_finsetSum fun p _ => (hpt_sum p).mul_right _).symm
    have h3 : ∑' k, ∑ p ∈ s, (‖a k p‖ * r ^ (p.1 + p.2)) ≤ ∑' k, s2Norm r (a k) := by
      have hs_sum : Summable (fun k => ∑ p ∈ s, ‖a k p‖ * r ^ (p.1 + p.2)) :=
        Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
          (fun k => (ha k).sum_le_tsum s fun _ _ => by positivity) hsum
      exact hs_sum.tsum_le_tsum (fun k => (ha k).sum_le_tsum s fun _ _ => by positivity) hsum
    linarith
  have hS : HasS2Norm r (fun p => ∑' k, a k p) :=
    summable_of_sum_le (fun _ => by positivity) hfin
  have hle : s2Norm r (fun p => ∑' k, a k p) ≤ ∑' k, s2Norm r (a k) :=
    hS.tsum_le_of_sum_le hfin
  refine ⟨hpt, hS, hle, ?_⟩
  intro u v hu hv
  have heval_sum : Summable (fun k => s2Eval (a k) u v) :=
    Summable.of_norm_bounded hsum fun k => norm_s2Eval_le hr.le (ha k) hu hv
  refine ⟨heval_sum, ?_⟩
  -- Swap `∑'_p ∑'_k` via Fubini on `ℕ × (ℕ × ℕ)`
  have hjoint : Summable (fun kp : ℕ × (ℕ × ℕ) => ‖a kp.1 kp.2 * u ^ kp.2.1 * v ^ kp.2.2‖) := by
    have hdom : Summable (fun kp : ℕ × (ℕ × ℕ) => ‖a kp.1 kp.2‖ * r ^ (kp.2.1 + kp.2.2)) :=
      (summable_prod_of_nonneg fun _ => by positivity).mpr ⟨ha, hsum⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun kp => ?_) hdom
    rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add]
    have hm := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu kp.2.1) (pow_le_pow_left₀ (norm_nonneg _) hv kp.2.2)
      (by positivity) (by positivity)
    calc ‖a kp.1 kp.2‖ * ‖u‖ ^ kp.2.1 * ‖v‖ ^ kp.2.2 = ‖a kp.1 kp.2‖ * (‖u‖ ^ kp.2.1 * ‖v‖ ^ kp.2.2) := by ring
      _ ≤ ‖a kp.1 kp.2‖ * (r ^ kp.2.1 * r ^ kp.2.2) := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      _ = ‖a kp.1 kp.2‖ * (r ^ kp.2.1 * r ^ kp.2.2) := rfl
  have hswap : ∑' p : ℕ × ℕ, ∑' k : ℕ, a k p * u ^ p.1 * v ^ p.2 =
      ∑' k : ℕ, ∑' p : ℕ × ℕ, a k p * u ^ p.1 * v ^ p.2 :=
    Summable.tsum_comm (f := fun k (p : ℕ × ℕ) => a k p * u ^ p.1 * v ^ p.2) hjoint.of_norm
  unfold s2Eval
  have hpush : ∀ p : ℕ × ℕ, (∑' k : ℕ, a k p) * u ^ p.1 * v ^ p.2 =
      ∑' k : ℕ, a k p * u ^ p.1 * v ^ p.2 := fun p => by
    rw [← tsum_mul_right, ← tsum_mul_right]
  simp_rw [hpush]
  exact hswap

/-! ## 3. 1-variable functional calculus `s2Comp1 α z` -/

/-- Substitute a 2-variable series `z` into a 1-variable power series `∑' k, α k * z^k`. -/
noncomputable def s2Comp1 (α : ℕ → ℂ) (z : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  ∑' k : ℕ, α k * s2Pow z k p

lemma isISeries_mul {a b : ℕ × ℕ → ℂ} (ha : IsISeries a) (hb : IsISeries b) :
    IsISeries (s2Mul a b) := by
  rintro ⟨m, n⟩ hne; unfold s2Mul
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  by_cases hij : i = j
  · subst hij
    have hmn : m - i ≠ n - i := by
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    rw [hb (m - i, n - i) hmn, mul_zero]
  · rw [ha (i, j) hij, zero_mul]

lemma isISeries_pow {z : ℕ × ℕ → ℂ} (hz : IsISeries z) (k : ℕ) : IsISeries (s2Pow z k) := by
  induction k with
  | zero => intro p hne; simp [s2Pow, s2One]; intro heq; subst heq; exact hne rfl
  | succ k ih => exact isISeries_mul ih hz

lemma isISeries_comp1 (α : ℕ → ℂ) {z : ℕ × ℕ → ℂ} (hz : IsISeries z) :
    IsISeries (s2Comp1 α z) := by
  intro p hne; unfold s2Comp1
  have : ∀ k, α k * s2Pow z k p = 0 := fun k => by rw [isISeries_pow hz k p hne, mul_zero]
  simp_rw [this, tsum_zero]

theorem s2Comp1_spec {r ρ : ℝ} (hr : 0 < r) {α : ℕ → ℂ} {z : ℕ × ℕ → ℂ}
    (hα : Summable (fun k => ‖α k‖ * ρ ^ k)) (hz : HasS2Norm r z) (hz_le : s2Norm r z ≤ ρ) :
    HasS2Norm r (s2Comp1 α z) ∧
    s2Norm r (s2Comp1 α z) ≤ ∑' k, ‖α k‖ * s2Norm r z ^ k ∧
    (∀ {u v : ℂ}, ‖u‖ ≤ r → ‖v‖ ≤ r →
      s2Eval (s2Comp1 α z) u v = ∑' k, α k * (s2Eval z u v) ^ k) := by
  let a : ℕ → ℕ × ℕ → ℂ := fun k => α k • s2Pow z k
  have ha : ∀ k, HasS2Norm r (a k) := fun k => hasS2Norm_smul (α k) (hasS2Norm_pow_and_le hr.le hz k).1
  have ha_le : ∀ k, s2Norm r (a k) ≤ ‖α k‖ * s2Norm r z ^ k := fun k => by
    rw [s2Norm_smul]; exact mul_le_mul_of_nonneg_left (hasS2Norm_pow_and_le hr.le hz k).2 (norm_nonneg _)
  have hsum_z : Summable (fun k => ‖α k‖ * s2Norm r z ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (s2Norm_nonneg hr.le z) k))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s2Norm_nonneg hr.le z) hz_le k) (norm_nonneg _)) hα
  have hsum_a : Summable (fun k => s2Norm r (a k)) :=
    Summable.of_nonneg_of_le (fun k => s2Norm_nonneg hr.le (a k)) ha_le hsum_z
  obtain ⟨_, hS, hle, heval⟩ := hasS2Norm_tsum_and_le hr ha hsum_a
  have hcomp_eq : (fun p => ∑' k, a k p) = s2Comp1 α z := rfl
  rw [hcomp_eq] at hS hle heval
  refine ⟨hS, hle.trans (hsum_a.tsum_le_tsum ha_le hsum_z), fun hu hv => ?_⟩
  rw [(heval hu hv).2]
  congr 1; funext k
  rw [s2Eval_smul, s2Eval_pow hr.le hz hu hv k]

private lemma s2Mul_zero_left (a : ℕ × ℕ → ℂ) : s2Mul 0 a = 0 := by
  funext ⟨m, n⟩; unfold s2Mul; simp

private lemma s2Mul_zero_right (a : ℕ × ℕ → ℂ) : s2Mul a 0 = 0 := by
  rw [s2Mul_comm, s2Mul_zero_left]

lemma s2Pow_sub_bound {r M : ℝ} (hr : 0 ≤ r) {z₁ z₂ : ℕ × ℕ → ℂ}
    (h1 : HasS2Norm r z₁) (h2 : HasS2Norm r z₂)
    (hm1 : s2Norm r z₁ ≤ M) (hm2 : s2Norm r z₂ ≤ M) (k : ℕ) :
    s2Norm r (s2Pow z₁ k - s2Pow z₂ k) ≤ (k : ℝ) * M ^ (k - 1) * s2Norm r (z₁ - z₂) := by
  induction k with
  | zero => simp [s2Pow, s2Norm_zero]
  | succ k ih =>
    have hM0 : 0 ≤ M := (s2Norm_nonneg hr z₁).trans hm1
    have hrew : s2Pow z₁ (k + 1) - s2Pow z₂ (k + 1) =
        s2Mul (s2Pow z₁ k - s2Pow z₂ k) z₁ + s2Mul (s2Pow z₂ k) (z₁ - z₂) := by
      simp only [s2Pow, s2Mul_sub_left, s2Mul_sub_right]; abel
    rw [hrew]
    have hp1 := hasS2Norm_pow_and_le hr h1 k
    have hp2 := hasS2Norm_pow_and_le hr h2 k
    have hsub_p := hasS2Norm_sub hr hp1.1 hp2.1
    have hsub_z := hasS2Norm_sub hr h1 h2
    have hm_a := hasS2Norm_mul_and_le hr hsub_p h1
    have hm_b := hasS2Norm_mul_and_le hr hp2.1 hsub_z
    have hadd := s2Norm_add_le hr hm_a.1 hm_b.1
    have ha_le : s2Norm r (s2Mul (s2Pow z₁ k - s2Pow z₂ k) z₁) ≤
        (k : ℝ) * M ^ k * s2Norm r (z₁ - z₂) := by
      cases k with
      | zero => simp [s2Pow, s2Mul_zero_left, s2Norm_zero]
      | succ k' =>
        calc s2Norm r (s2Mul (s2Pow z₁ (k' + 1) - s2Pow z₂ (k' + 1)) z₁)
            ≤ s2Norm r (s2Pow z₁ (k' + 1) - s2Pow z₂ (k' + 1)) * s2Norm r z₁ := hm_a.2
          _ ≤ (((k' + 1 : ℕ) : ℝ) * M ^ k' * s2Norm r (z₁ - z₂)) * M :=
              mul_le_mul ih hm1 (s2Norm_nonneg hr z₁) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 _)) (s2Norm_nonneg hr _))
          _ = ((k' + 1 : ℕ) : ℝ) * M ^ (k' + 1) * s2Norm r (z₁ - z₂) := by rw [pow_succ]; ring
    have hb_le : s2Norm r (s2Mul (s2Pow z₂ k) (z₁ - z₂)) ≤ M ^ k * s2Norm r (z₁ - z₂) := by
      calc s2Norm r (s2Mul (s2Pow z₂ k) (z₁ - z₂))
          ≤ s2Norm r (s2Pow z₂ k) * s2Norm r (z₁ - z₂) := hm_b.2
        _ ≤ M ^ k * s2Norm r (z₁ - z₂) :=
            mul_le_mul_of_nonneg_right (hp2.2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr z₂) hm2 k))
              (s2Norm_nonneg hr _)
    calc s2Norm r (s2Mul (s2Pow z₁ k - s2Pow z₂ k) z₁ + s2Mul (s2Pow z₂ k) (z₁ - z₂))
        ≤ (k : ℝ) * M ^ k * s2Norm r (z₁ - z₂) + M ^ k * s2Norm r (z₁ - z₂) := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k * s2Norm r (z₁ - z₂) := by push_cast; ring

theorem s2Comp1_lipschitz {r M : ℝ} (hr : 0 < r) {α : ℕ → ℂ} {z₁ z₂ : ℕ × ℕ → ℂ}
    (hα : Summable (fun k => ‖α k‖ * M ^ k))
    (hα' : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖α (k + 1)‖ * M ^ k))
    (h1 : HasS2Norm r z₁) (h2 : HasS2Norm r z₂)
    (hm1 : s2Norm r z₁ ≤ M) (hm2 : s2Norm r z₂ ≤ M) :
    s2Norm r (s2Comp1 α z₁ - s2Comp1 α z₂) ≤
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖α (k + 1)‖ * M ^ k) * s2Norm r (z₁ - z₂) := by
  let d : ℕ → ℕ × ℕ → ℂ := fun k => α (k + 1) • (s2Pow z₁ (k + 1) - s2Pow z₂ (k + 1))
  have hd : ∀ k, HasS2Norm r (d k) := fun k =>
    hasS2Norm_smul _ (hasS2Norm_sub hr.le (hasS2Norm_pow_and_le hr.le h1 _).1 (hasS2Norm_pow_and_le hr.le h2 _).1)
  have hd_le : ∀ k, s2Norm r (d k) ≤ (((k + 1 : ℕ) : ℝ) * ‖α (k + 1)‖ * M ^ k) * s2Norm r (z₁ - z₂) := fun k => by
    rw [s2Norm_smul]
    calc ‖α (k + 1)‖ * s2Norm r (s2Pow z₁ (k + 1) - s2Pow z₂ (k + 1))
        ≤ ‖α (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * M ^ k * s2Norm r (z₁ - z₂)) :=
          mul_le_mul_of_nonneg_left (s2Pow_sub_bound hr.le h1 h2 hm1 hm2 (k + 1)) (norm_nonneg _)
      _ = (((k + 1 : ℕ) : ℝ) * ‖α (k + 1)‖ * M ^ k) * s2Norm r (z₁ - z₂) := by ring
  have hsum_d : Summable (fun k => s2Norm r (d k)) :=
    Summable.of_nonneg_of_le (fun k => s2Norm_nonneg hr.le (d k)) hd_le (hα'.mul_right _)
  obtain ⟨_, _, hle, _⟩ := hasS2Norm_tsum_and_le hr hd hsum_d
  have hdiff_eq : s2Comp1 α z₁ - s2Comp1 α z₂ = fun p => ∑' k, d k p := by
    funext p
    have hs1 : Summable (fun k => α k * s2Pow z₁ k p) := by
      have hrp : 0 < r ^ (p.1 + p.2) := pow_pos hr _
      refine Summable.of_norm_bounded (hα.mul_right (r ^ (p.1 + p.2))⁻¹) fun k => ?_
      rw [norm_mul]
      have hc := (le_mul_inv_iff₀ hrp).mpr (norm_coeff_mul_pow_le hr.le (hasS2Norm_pow_and_le hr.le h1 k).1 p)
      have hp := (hasS2Norm_pow_and_le hr.le h1 k).2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le z₁) hm1 k)
      calc ‖α k‖ * ‖s2Pow z₁ k p‖ ≤ ‖α k‖ * (M ^ k * (r ^ (p.1 + p.2))⁻¹) :=
            mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hp (by positivity))) (norm_nonneg _)
        _ = ‖α k‖ * M ^ k * (r ^ (p.1 + p.2))⁻¹ := by ring
    have hs2 : Summable (fun k => α k * s2Pow z₂ k p) := by
      have hrp : 0 < r ^ (p.1 + p.2) := pow_pos hr _
      refine Summable.of_norm_bounded (hα.mul_right (r ^ (p.1 + p.2))⁻¹) fun k => ?_
      rw [norm_mul]
      have hc := (le_mul_inv_iff₀ hrp).mpr (norm_coeff_mul_pow_le hr.le (hasS2Norm_pow_and_le hr.le h2 k).1 p)
      have hp := (hasS2Norm_pow_and_le hr.le h2 k).2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le z₂) hm2 k)
      calc ‖α k‖ * ‖s2Pow z₂ k p‖ ≤ ‖α k‖ * (M ^ k * (r ^ (p.1 + p.2))⁻¹) :=
            mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hp (by positivity))) (norm_nonneg _)
        _ = ‖α k‖ * M ^ k * (r ^ (p.1 + p.2))⁻¹ := by ring
    dsimp only [Pi.sub_apply, s2Comp1, d, Pi.smul_apply, smul_eq_mul]
    rw [← hs1.tsum_sub hs2, (hs1.sub hs2).tsum_eq_zero_add]
    simp [s2Pow, mul_sub]
  rw [hdiff_eq]
  refine hle.trans ?_
  rw [← tsum_mul_right]
  exact hsum_d.tsum_le_tsum hd_le (hα'.mul_right _)

/-! ## 4. 2-variable composition `s2Comp2 P f g` -/

/-- Substitute 2-variable series `(f, g)` into a 2-variable series `P`:
`∑' (m, n), P (m, n) * f^m * g^n`. -/
noncomputable def s2Comp2 (P f g : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  ∑' q : ℕ × ℕ, P q * s2Mul (s2Pow f q.1) (s2Pow g q.2) p

theorem s2Comp2_spec {r ρ R : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R)
    {P f g : ℕ × ℕ → ℂ} (hP : HasS2Norm R P) (hf : HasS2Norm r f) (hg : HasS2Norm r g)
    (hf_le : s2Norm r f ≤ ρ) (hg_le : s2Norm r g ≤ ρ) :
    HasS2Norm r (s2Comp2 P f g) ∧
    s2Norm r (s2Comp2 P f g) ≤ s2Norm ρ P ∧
    (∀ {u v : ℂ}, ‖u‖ ≤ r → ‖v‖ ≤ r →
      s2Eval (s2Comp2 P f g) u v = s2Eval P (s2Eval f u v) (s2Eval g u v)) := by
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let a : ℕ → ℕ × ℕ → ℂ := fun k => P (e k) • s2Mul (s2Pow f (e k).1) (s2Pow g (e k).2)
  have ha : ∀ k, HasS2Norm r (a k) := fun k =>
    hasS2Norm_smul _ (hasS2Norm_mul_and_le hr.le (hasS2Norm_pow_and_le hr.le hf _).1
      (hasS2Norm_pow_and_le hr.le hg _).1).1
  have ha_le : ∀ k, s2Norm r (a k) ≤ ‖P (e k)‖ * ρ ^ ((e k).1 + (e k).2) := fun k => by
    rw [s2Norm_smul]
    have hm := (hasS2Norm_mul_and_le hr.le (hasS2Norm_pow_and_le hr.le hf (e k).1).1
      (hasS2Norm_pow_and_le hr.le hg (e k).2).1).2
    have h1 := (hasS2Norm_pow_and_le hr.le hf (e k).1).2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le f) hf_le _)
    have h2 := (hasS2Norm_pow_and_le hr.le hg (e k).2).2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le g) hg_le _)
    have hprod : s2Norm r (s2Pow f (e k).1) * s2Norm r (s2Pow g (e k).2) ≤ ρ ^ ((e k).1 + (e k).2) := by
      rw [pow_add]; exact mul_le_mul h1 h2 (s2Norm_nonneg hr.le _) (pow_nonneg hρ _)
    exact mul_le_mul_of_nonneg_left (hm.trans hprod) (norm_nonneg _)
  have hPρ : HasS2Norm ρ P := hasS2Norm_mono hρ hρR hP
  have hsum_e : Summable (fun k => ‖P (e k)‖ * ρ ^ ((e k).1 + (e k).2)) :=
    (e.summable_iff (f := fun q : ℕ × ℕ => ‖P q‖ * ρ ^ (q.1 + q.2))).mpr hPρ
  have hsum_a : Summable (fun k => s2Norm r (a k)) :=
    Summable.of_nonneg_of_le (fun k => s2Norm_nonneg hr.le (a k)) ha_le hsum_e
  obtain ⟨_, hS, hle, heval⟩ := hasS2Norm_tsum_and_le hr ha hsum_a
  have hcomp_eq : (fun p => ∑' k, a k p) = s2Comp2 P f g := by
    funext p; unfold s2Comp2; exact e.tsum_eq (fun q : ℕ × ℕ => P q * s2Mul (s2Pow f q.1) (s2Pow g q.2) p)
  rw [hcomp_eq] at hS hle heval
  have hnorm_le : s2Norm r (s2Comp2 P f g) ≤ s2Norm ρ P := by
    refine hle.trans ((hsum_a.tsum_le_tsum ha_le hsum_e).trans_eq ?_)
    exact e.tsum_eq (fun q : ℕ × ℕ => ‖P q‖ * ρ ^ (q.1 + q.2))
  refine ⟨hS, hnorm_le, ?_⟩
  intro u v hu hv
  rw [(heval hu hv).2]
  have hterm : ∀ k, s2Eval (a k) u v = P (e k) * (s2Eval f u v) ^ (e k).1 * (s2Eval g u v) ^ (e k).2 := fun k => by
    dsimp [a]
    rw [s2Eval_smul, s2Eval_mul hr.le (hasS2Norm_pow_and_le hr.le hf _).1 (hasS2Norm_pow_and_le hr.le hg _).1 hu hv,
      s2Eval_pow hr.le hf hu hv _, s2Eval_pow hr.le hg hu hv _, mul_assoc]
  simp_rw [hterm]
  exact e.tsum_eq (fun q : ℕ × ℕ => P q * (s2Eval f u v) ^ q.1 * (s2Eval g u v) ^ q.2)

theorem s2Comp2_lipschitz {r ρ R : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hR : 0 < R) (hρR : ρ < R)
    {P f₁ g₁ f₂ g₂ : ℕ × ℕ → ℂ} (hP : HasS2Norm R P)
    (hf₁ : HasS2Norm r f₁) (hg₁ : HasS2Norm r g₁) (hf₂ : HasS2Norm r f₂) (hg₂ : HasS2Norm r g₂)
    (h1f : s2Norm r f₁ ≤ ρ) (h1g : s2Norm r g₁ ≤ ρ) (h2f : s2Norm r f₂ ≤ ρ) (h2g : s2Norm r g₂ ≤ ρ) :
    s2Norm r (s2Comp2 P f₁ g₁ - s2Comp2 P f₂ g₂) ≤
      (R / (R - ρ) ^ 2) * s2Norm R P * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) := by
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let d : ℕ → ℕ × ℕ → ℂ := fun k =>
    P (e k) • (s2Mul (s2Pow f₁ (e k).1) (s2Pow g₁ (e k).2) - s2Mul (s2Pow f₂ (e k).1) (s2Pow g₂ (e k).2))
  have hq_bd : ∀ q : ℕ × ℕ,
      s2Norm r (s2Mul (s2Pow f₁ q.1) (s2Pow g₁ q.2) - s2Mul (s2Pow f₂ q.1) (s2Pow g₂ q.2)) ≤
        ((q.1 + q.2 : ℕ) : ℝ) * ρ ^ (q.1 + q.2 - 1) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) := by
    rintro ⟨m, n⟩
    have hrew : s2Mul (s2Pow f₁ m) (s2Pow g₁ n) - s2Mul (s2Pow f₂ m) (s2Pow g₂ n) =
        s2Mul (s2Pow f₁ m - s2Pow f₂ m) (s2Pow g₁ n) + s2Mul (s2Pow f₂ m) (s2Pow g₁ n - s2Pow g₂ n) := by
      rw [s2Mul_sub_left, s2Mul_sub_right]; abel
    rw [hrew]
    have hp1f := hasS2Norm_pow_and_le hr.le hf₁ m
    have hp2f := hasS2Norm_pow_and_le hr.le hf₂ m
    have hp1g := hasS2Norm_pow_and_le hr.le hg₁ n
    have hp2g := hasS2Norm_pow_and_le hr.le hg₂ n
    have hma := hasS2Norm_mul_and_le hr.le (hasS2Norm_sub hr.le hp1f.1 hp2f.1) hp1g.1
    have hmb := hasS2Norm_mul_and_le hr.le hp2f.1 (hasS2Norm_sub hr.le hp1g.1 hp2g.1)
    have hA : s2Norm r (s2Mul (s2Pow f₁ m - s2Pow f₂ m) (s2Pow g₁ n)) ≤
        (m : ℝ) * ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂) := by
      cases m with
      | zero => simp [s2Pow, s2Mul_zero_left, s2Norm_zero]
      | succ m' =>
        have h1 := s2Pow_sub_bound hr.le hf₁ hf₂ h1f h2f (m' + 1)
        have h2 := hp1g.2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le g₁) h1g n)
        have hexp : m' + n = m' + 1 + n - 1 := by omega
        calc _ ≤ s2Norm r (s2Pow f₁ (m' + 1) - s2Pow f₂ (m' + 1)) * s2Norm r (s2Pow g₁ n) := hma.2
          _ ≤ (((m' + 1 : ℕ) : ℝ) * ρ ^ m' * s2Norm r (f₁ - f₂)) * ρ ^ n :=
              mul_le_mul h1 h2 (s2Norm_nonneg hr.le _)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ _)) (s2Norm_nonneg hr.le _))
          _ = ((m' + 1 : ℕ) : ℝ) * (ρ ^ m' * ρ ^ n) * s2Norm r (f₁ - f₂) := by ring
          _ = ((m' + 1 : ℕ) : ℝ) * ρ ^ (m' + 1 + n - 1) * s2Norm r (f₁ - f₂) := by rw [← pow_add, hexp]
    have hB : s2Norm r (s2Mul (s2Pow f₂ m) (s2Pow g₁ n - s2Pow g₂ n)) ≤
        (n : ℝ) * ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂) := by
      cases n with
      | zero => simp [s2Pow, s2Mul_zero_right, s2Norm_zero]
      | succ n' =>
        have h1 := s2Pow_sub_bound hr.le hg₁ hg₂ h1g h2g (n' + 1)
        have h2 := hp2f.2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le f₂) h2f m)
        have hexp : m + n' = m + (n' + 1) - 1 := by omega
        calc _ ≤ s2Norm r (s2Pow f₂ m) * s2Norm r (s2Pow g₁ (n' + 1) - s2Pow g₂ (n' + 1)) := hmb.2
          _ ≤ ρ ^ m * (((n' + 1 : ℕ) : ℝ) * ρ ^ n' * s2Norm r (g₁ - g₂)) :=
              mul_le_mul h2 h1 (s2Norm_nonneg hr.le _) (pow_nonneg hρ _)
          _ = ((n' + 1 : ℕ) : ℝ) * (ρ ^ m * ρ ^ n') * s2Norm r (g₁ - g₂) := by ring
          _ = ((n' + 1 : ℕ) : ℝ) * ρ ^ (m + (n' + 1) - 1) * s2Norm r (g₁ - g₂) := by rw [← pow_add, hexp]
    have hadd := s2Norm_add_le hr.le hma.1 hmb.1
    have hnn1 : 0 ≤ s2Norm r (f₁ - f₂) := s2Norm_nonneg hr.le _
    have hnn2 : 0 ≤ s2Norm r (g₁ - g₂) := s2Norm_nonneg hr.le _
    have hρp : 0 ≤ ρ ^ (m + n - 1) := pow_nonneg hρ _
    have hmn1 : (m : ℝ) * ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂) ≤
        ((m + n : ℕ) : ℝ) * ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂) := by
      have hm_le : (m : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m n
      calc (m : ℝ) * ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂)
          = (m : ℝ) * (ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂)) := by ring
        _ ≤ ((m + n : ℕ) : ℝ) * (ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂)) :=
            mul_le_mul_of_nonneg_right hm_le (mul_nonneg hρp hnn1)
        _ = ((m + n : ℕ) : ℝ) * ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂) := by ring
    have hmn2 : (n : ℝ) * ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂) ≤
        ((m + n : ℕ) : ℝ) * ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂) := by
      have hn_le : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n m
      calc (n : ℝ) * ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂)
          = (n : ℝ) * (ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂)) := by ring
        _ ≤ ((m + n : ℕ) : ℝ) * (ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂)) :=
            mul_le_mul_of_nonneg_right hn_le (mul_nonneg hρp hnn2)
        _ = ((m + n : ℕ) : ℝ) * ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂) := by ring
    linarith
  -- Elementary scalar inequality: `N * (ρ / R)^{N - 1} ≤ R / (R - ρ)^2` for all `N : ℕ`
  have hscalar : ∀ N : ℕ, (N : ℝ) * ρ ^ (N - 1) ≤ (R / (R - ρ) ^ 2) * R ^ N := by
    intro N
    cases N with
    | zero => simp; positivity
    | succ N =>
      have hratio : 0 ≤ ρ / R := div_nonneg hρ hR.le
      have hlt : ρ / R < 1 := (div_lt_one hR).mpr hρR
      have hgeom : ((N + 1 : ℕ) : ℝ) * (ρ / R) ^ N ≤ 1 / (1 - ρ / R) ^ 2 := by
        have hx : 0 < 1 - ρ / R := by linarith
        have hsum_id : (1 - ρ / R) * ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) * (ρ / R) ^ j =
            ∑ j ∈ Finset.range (N + 1), (ρ / R) ^ j - ((N + 1 : ℕ) : ℝ) * (ρ / R) ^ (N + 1) := by
          clear hP hf₁ hg₁ hf₂ hg₂ h1f h1g h2f h2g hq_bd
          induction N with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (n := n + 1)]
            push_cast; rw [pow_succ, pow_succ]; ring
        have hterm_le : ((N + 1 : ℕ) : ℝ) * (ρ / R) ^ N ≤
            ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) * (ρ / R) ^ j :=
          Finset.single_le_sum (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) * (ρ / R) ^ j)
            (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
        have hgeo_le : ∑ j ∈ Finset.range (N + 1), (ρ / R) ^ j ≤ 1 / (1 - ρ / R) := by
          rw [geom_sum_eq hlt.ne]
          have h1 : 1 - (ρ / R) ^ (N + 1) ≤ 1 := by linarith [pow_nonneg hratio (N + 1)]
          have hdiv : ((ρ / R) ^ (N + 1) - 1) / (ρ / R - 1) = (1 - (ρ / R) ^ (N + 1)) / (1 - ρ / R) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [hdiv]
          exact div_le_div_of_nonneg_right h1 hx.le
        have h1 : (1 - ρ / R) * (((N + 1 : ℕ) : ℝ) * (ρ / R) ^ N) ≤ 1 / (1 - ρ / R) := by
          calc (1 - ρ / R) * (((N + 1 : ℕ) : ℝ) * (ρ / R) ^ N)
              ≤ (1 - ρ / R) * ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) * (ρ / R) ^ j :=
                mul_le_mul_of_nonneg_left hterm_le hx.le
            _ ≤ ∑ j ∈ Finset.range (N + 1), (ρ / R) ^ j := by
                rw [hsum_id]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (N + 1)) (pow_nonneg hratio (N + 1))]
            _ ≤ 1 / (1 - ρ / R) := hgeo_le
        rw [le_div_iff₀ (sq_pos_of_pos hx)]
        have h2 := (le_div_iff₀ hx).mp h1
        calc ((N + 1 : ℕ) : ℝ) * (ρ / R) ^ N * (1 - ρ / R) ^ 2
            = (1 - ρ / R) * (((N + 1 : ℕ) : ℝ) * (ρ / R) ^ N) * (1 - ρ / R) := by ring
          _ ≤ 1 := h2
      have hdiv_eq : (1 / (1 - ρ / R) ^ 2) * R ^ N = (R / (R - ρ) ^ 2) * R ^ (N + 1) := by
        have hRρ : R - ρ ≠ 0 := by linarith
        rw [show 1 - ρ / R = (R - ρ) / R by field_simp [hR.ne']]
        field_simp [hR.ne', hRρ]
        rw [pow_succ]; ring
      have hm := mul_le_mul_of_nonneg_right hgeom (pow_nonneg hR.le N)
      rw [hdiv_eq] at hm
      have hlhs : ((N + 1 : ℕ) : ℝ) * (ρ / R) ^ N * R ^ N = ((N + 1 : ℕ) : ℝ) * ρ ^ N := by
        rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero N hR.ne')]
      rw [hlhs] at hm
      exact hm
  have hd : ∀ k, HasS2Norm r (d k) := fun k =>
    hasS2Norm_smul _ (hasS2Norm_sub hr.le
      (hasS2Norm_mul_and_le hr.le (hasS2Norm_pow_and_le hr.le hf₁ _).1 (hasS2Norm_pow_and_le hr.le hg₁ _).1).1
      (hasS2Norm_mul_and_le hr.le (hasS2Norm_pow_and_le hr.le hf₂ _).1 (hasS2Norm_pow_and_le hr.le hg₂ _).1).1)
  have hd_le : ∀ k, s2Norm r (d k) ≤
      (R / (R - ρ) ^ 2) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) *
        (‖P (e k)‖ * R ^ ((e k).1 + (e k).2)) := fun k => by
    rw [s2Norm_smul]
    have h1 := hq_bd (e k)
    have h2 := hscalar ((e k).1 + (e k).2)
    have hnn : 0 ≤ s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂) := add_nonneg (s2Norm_nonneg hr.le _) (s2Norm_nonneg hr.le _)
    have h3 : ((e k).1 + (e k).2 : ℕ) * ρ ^ ((e k).1 + (e k).2 - 1) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) ≤
        (R / (R - ρ) ^ 2) * R ^ ((e k).1 + (e k).2) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) :=
      mul_le_mul_of_nonneg_right h2 hnn
    calc ‖P (e k)‖ * s2Norm r (s2Mul (s2Pow f₁ (e k).1) (s2Pow g₁ (e k).2) -
            s2Mul (s2Pow f₂ (e k).1) (s2Pow g₂ (e k).2))
        ≤ ‖P (e k)‖ * ((R / (R - ρ) ^ 2) * R ^ ((e k).1 + (e k).2) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂))) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (norm_nonneg _)
      _ = (R / (R - ρ) ^ 2) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) *
          (‖P (e k)‖ * R ^ ((e k).1 + (e k).2)) := by ring
  have hsum_e : Summable (fun k => ‖P (e k)‖ * R ^ ((e k).1 + (e k).2)) :=
    (e.summable_iff (f := fun q : ℕ × ℕ => ‖P q‖ * R ^ (q.1 + q.2))).mpr hP
  have hsum_d : Summable (fun k => s2Norm r (d k)) :=
    Summable.of_nonneg_of_le (fun k => s2Norm_nonneg hr.le (d k)) hd_le (hsum_e.mul_left _)
  obtain ⟨_, _, hle, _⟩ := hasS2Norm_tsum_and_le hr hd hsum_d
  have hdiff_eq : s2Comp2 P f₁ g₁ - s2Comp2 P f₂ g₂ = fun p => ∑' k, d k p := by
    funext p
    have hPρ : HasS2Norm ρ P := hasS2Norm_mono hρ hρR.le hP
    have hterm_s : ∀ f g, HasS2Norm r f → HasS2Norm r g → s2Norm r f ≤ ρ → s2Norm r g ≤ ρ →
        Summable (fun q : ℕ × ℕ => P q * s2Mul (s2Pow f q.1) (s2Pow g q.2) p) := by
      intro f g hf hg hfl hgl
      have hrp : 0 < r ^ (p.1 + p.2) := pow_pos hr _
      refine Summable.of_norm_bounded (hPρ.mul_right (r ^ (p.1 + p.2))⁻¹) fun q => ?_
      rw [norm_mul]
      have hm := hasS2Norm_mul_and_le hr.le (hasS2Norm_pow_and_le hr.le hf q.1).1 (hasS2Norm_pow_and_le hr.le hg q.2).1
      have hc := (le_mul_inv_iff₀ hrp).mpr (norm_coeff_mul_pow_le hr.le hm.1 p)
      have h1 := (hasS2Norm_pow_and_le hr.le hf q.1).2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le f) hfl _)
      have h2 := (hasS2Norm_pow_and_le hr.le hg q.2).2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le g) hgl _)
      have hprod : s2Norm r (s2Mul (s2Pow f q.1) (s2Pow g q.2)) ≤ ρ ^ (q.1 + q.2) := by
        rw [pow_add]; exact hm.2.trans (mul_le_mul h1 h2 (s2Norm_nonneg hr.le _) (pow_nonneg hρ _))
      calc ‖P q‖ * ‖s2Mul (s2Pow f q.1) (s2Pow g q.2) p‖
          ≤ ‖P q‖ * (ρ ^ (q.1 + q.2) * (r ^ (p.1 + p.2))⁻¹) :=
            mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hprod (by positivity))) (norm_nonneg _)
        _ = ‖P q‖ * ρ ^ (q.1 + q.2) * (r ^ (p.1 + p.2))⁻¹ := by ring
    dsimp only [Pi.sub_apply, s2Comp2, d, Pi.smul_apply, smul_eq_mul]
    rw [← (hterm_s f₁ g₁ hf₁ hg₁ h1f h1g).tsum_sub (hterm_s f₂ g₂ hf₂ hg₂ h2f h2g)]
    symm
    convert e.tsum_eq (fun q : ℕ × ℕ => P q * (s2Mul (s2Pow f₁ q.1) (s2Pow g₁ q.2) p -
        s2Mul (s2Pow f₂ q.1) (s2Pow g₂ q.2) p)) using 2
    funext q; ring
  rw [hdiff_eq]
  refine hle.trans ((hsum_d.tsum_le_tsum hd_le (hsum_e.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, e.tsum_eq (fun q : ℕ × ℕ => ‖P q‖ * R ^ (q.1 + q.2))]
  unfold s2Norm; ring

end SmallParameterStandardMap.ReturnGeom.R02
