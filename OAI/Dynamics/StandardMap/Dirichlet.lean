/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.StandardMap

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace StandardMapEntropy

noncomputable def drawdown (z : ℕ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max 0 (drawdown z c n + c + z n - z (n + 1))

lemma drawdown_nonneg (z : ℕ → ℝ) (c : ℝ) (n : ℕ) : 0 ≤ drawdown z c n := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_left _ _

lemma drawdown_ge_drop (z : ℕ → ℝ) (c : ℝ) (j l : ℕ) (hl : l ≤ j) :
    z l - z j + c * ((j : ℝ) - (l : ℝ)) ≤ drawdown z c j := by
  induction j with
  | zero =>
    have : l = 0 := by omega
    simp [this, drawdown]
  | succ j ih =>
    by_cases hlj : l = j + 1
    · simpa [hlj] using drawdown_nonneg z c (j + 1)
    · have hl' : l ≤ j := by omega
      have hi := ih hl'
      have hm : drawdown z c j + c + z j - z (j + 1) ≤ drawdown z c (j + 1) :=
        le_max_right _ _
      push_cast
      nlinarith only [hi, hm]

lemma drawdown_pos_of_bad (z : ℕ → ℝ) (c : ℝ) (j : ℕ)
    (h : ∃ l < j, z j - z l < c * ((j : ℝ) - (l : ℝ))) :
    0 < drawdown z c j := by
  obtain ⟨l, hlj, hdrop⟩ := h
  have hg := drawdown_ge_drop z c j l hlj.le
  linarith

lemma drawdown_step_account (z : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (hz : z (n + 1) - z n ≤ 1) :
    (if 0 < drawdown z c (n + 1) then 1 - c else 0) ≤
      1 - (z (n + 1) - z n) + drawdown z c n - drawdown z c (n + 1) := by
  split_ifs with hp
  · have he : drawdown z c (n + 1) = drawdown z c n + c + z n - z (n + 1) := by
      change max 0 (drawdown z c n + c + z n - z (n + 1)) = _
      apply max_eq_right
      change 0 < max 0 (drawdown z c n + c + z n - z (n + 1)) at hp
      rcases lt_max_iff.mp hp with hp | hp
      · exact False.elim ((lt_irrefl _) hp)
      · exact hp.le
    rw [he]
    linarith
  · have he : drawdown z c (n + 1) = 0 :=
      le_antisymm (not_lt.mp hp) (drawdown_nonneg z c _)
    rw [he]
    linarith [drawdown_nonneg z c n]

lemma drawdown_account_sum (z : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      (1 - (z (n + 1) - z n) + drawdown z c n - drawdown z c (n + 1))) =
      (N : ℝ) - (z N - z 0) - drawdown z c N := by
  induction N with
  | zero => simp [drawdown]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma drawdown_count (z : ℕ → ℝ) (c : ℝ) (N : ℕ)
    (hz : ∀ n < N, z (n + 1) - z n ≤ 1) :
    (((Finset.range N).filter (fun n => 0 < drawdown z c (n + 1))).card : ℝ) * (1 - c) ≤
      (N : ℝ) - (z N - z 0) := by
  classical
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun n hn =>
    drawdown_step_account z c n (hz n (Finset.mem_range.mp hn)))
  rw [drawdown_account_sum] at hsum
  have hc :
      (((Finset.range N).filter (fun n => 0 < drawdown z c (n + 1))).card : ℝ) * (1 - c) =
      ∑ n ∈ Finset.range N, if 0 < drawdown z c (n + 1) then 1 - c else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← hc] at hsum
  linarith [drawdown_nonneg z c N]

theorem shortfall_count (z : ℕ → ℝ) (c : ℝ) (hc : c < 1) (N : ℕ)
    (hz : ∀ n < N, z (n + 1) - z n ≤ 1) :
    (((Finset.range N).filter fun n =>
      ∃ l < n + 1, z (n + 1) - z l < c * ((n + 1 : ℕ) - (l : ℝ))).card : ℝ) ≤
      ((N : ℝ) - (z N - z 0)) / (1 - c) := by
  classical
  have hsub : ((Finset.range N).filter fun n =>
        ∃ l < n + 1, z (n + 1) - z l < c * ((n + 1 : ℕ) - (l : ℝ))) ⊆
      ((Finset.range N).filter fun n => 0 < drawdown z c (n + 1)) := by
    intro n hn
    obtain ⟨hnN, hbad⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnN, drawdown_pos_of_bad z c (n + 1) hbad⟩
  have hcard :
      (((Finset.range N).filter fun n =>
        ∃ l < n + 1, z (n + 1) - z l < c * ((n + 1 : ℕ) - (l : ℝ))).card : ℝ) ≤
      (((Finset.range N).filter fun n => 0 < drawdown z c (n + 1))).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
  exact (mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr hc.le)).trans
    (drawdown_count z c N hz)

noncomputable def goodExponent : ℝ := 99 / 100
noncomputable def growthBase (k : ℝ) : ℝ := 2 * Real.pi * k + 4
noncomputable def pairMagnitude (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  max |u j| |u (j - 1)|
noncomputable def pairLog (M : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.logb M (pairMagnitude u j)

def GoodIndex (M : ℝ) (v : ℕ → ℝ) (b : ℝ) (j : ℕ) : Prop :=
  2 ≤ j ∧
  (∀ l : ℕ, 1 ≤ l → l < j →
    goodExponent * ((j : ℝ) - (l : ℝ)) ≤
      pairLog M (tSolution v) j - pairLog M (tSolution v) l) ∧
  goodExponent ≤ pairLog M (tSolution v) (j + 1) - pairLog M (tSolution v) j ∧
  goodExponent ≤ pairLog M (linearSolution v 1 b) j -
      pairLog M (linearSolution v 1 b) (j + 1) ∧
  goodExponent ≤ pairLog M (linearSolution v 1 b) (j + 1) -
      pairLog M (linearSolution v 1 b) (j + 2)

def CommonGood (k q₀ θ : ℝ) (jMinus jPlus : ℕ) : Prop :=
  ∃ b : ℝ,
    GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b jMinus ∧
    GoodIndex (growthBase k) (orbitCoefficient k q₀ (phi k q₀ - θ))
      (potential k q₀ - b) jPlus

noncomputable def matchedScale (k q₀ θ : ℝ) (jMinus jPlus : ℕ) : ℝ :=
  max |tSolution (orbitCoefficient k q₀ θ) jMinus|
    |tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) jPlus|

def MatchedLogs (k q₀ θ : ℝ) (jMinus jPlus : ℕ) : Prop :=
  |pairLog (growthBase k) (tSolution (orbitCoefficient k q₀ θ)) jMinus -
    pairLog (growthBase k) (tSolution (orbitCoefficient k q₀ (phi k q₀ - θ))) jPlus| ≤ 3 / 5

def localSuccessfulSet (k q₀ θ : ℝ) (jMinus jPlus : ℕ) : Set ℝ :=
  {h | h ∈ Icc (-1) 1 ∧
    CommonGood k q₀ (θ + h / matchedScale k q₀ θ jMinus jPlus) jMinus jPlus}

def LocalScarcityObligation : Prop :=
  ∀ η : ℝ, 0 < η → ∃ η' : ℝ, 0 < η' ∧ ∃ Mη : ℝ,
    ∀ k : ℝ, 0 < k → Mη ≤ growthBase k → ∀ q₀ θ : ℝ, ∀ jMinus jPlus : ℕ,
      CommonGood k q₀ θ jMinus jPlus → MatchedLogs k q₀ θ jMinus jPlus →
      volume {x : ℝ | ∃ y ∈ localSuccessfulSet k q₀ θ jMinus jPlus, dist x y < η'} ≤
        ENNReal.ofReal η

lemma goodExponent_pos : 0 < goodExponent := by norm_num [goodExponent]
lemma goodExponent_lt_one : goodExponent < 1 := by norm_num [goodExponent]

lemma pairMagnitude_nonneg (u : ℕ → ℝ) (j : ℕ) : 0 ≤ pairMagnitude u j :=
  (abs_nonneg _).trans (le_max_left _ _)

lemma pairMagnitude_zero (u : ℕ → ℝ) (j : ℕ) (h : pairMagnitude u j = 0) :
    u j = 0 ∧ u (j - 1) = 0 := by
  constructor
  · apply abs_nonpos_iff.mp
    exact (le_max_left _ _).trans_eq h
  · apply abs_nonpos_iff.mp
    exact (le_max_right _ _).trans_eq h

lemma pairMagnitude_normalized_pos (v : ℕ → ℝ) (b : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    0 < pairMagnitude (linearSolution v 1 b) j := by
  by_contra h
  have hz := pairMagnitude_zero _ j
    (le_antisymm (not_lt.mp h) (pairMagnitude_nonneg _ _))
  have hn : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hw := solution_wronskian v 1 b (j - 1)
  rw [hn, hz.1, hz.2] at hw
  norm_num at hw

lemma pairMagnitude_t_pos (v : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    0 < pairMagnitude (tSolution v) j := by
  by_contra h
  have hz := pairMagnitude_zero _ j
    (le_antisymm (not_lt.mp h) (pairMagnitude_nonneg _ _))
  have hn : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hw := solution_wronskian v 1 0 (j - 1)
  rw [hn, hz.1, hz.2] at hw
  norm_num at hw

lemma logb_growth (M A B a : ℝ) (hM : 1 < M) (hA : 0 < A) (hB : 0 < B)
    (h : a ≤ Real.logb M B - Real.logb M A) : M ^ a * A ≤ B := by
  have hd : 0 < B / A := div_pos hB hA
  rw [← Real.logb_div (ne_of_gt hB) (ne_of_gt hA)] at h
  exact (le_div_iff₀ hA).mp ((Real.le_logb_iff_rpow_le hM hd).mp h)

lemma pairMagnitude_eq_abs_of_growth (M : ℝ) (u : ℕ → ℝ) (j : ℕ)
    (hM : 1 < M) (hprev : 0 < pairMagnitude u (j - 1))
    (hj : 0 < pairMagnitude u j)
    (hg : pairLog M u (j - 1) < pairLog M u j) : pairMagnitude u j = |u j| := by
  have hi : pairMagnitude u (j - 1) < pairMagnitude u j :=
    (Real.logb_lt_logb_iff hM hprev hj).mp hg
  have ha : |u (j - 1)| ≤ pairMagnitude u (j - 1) := le_max_left _ _
  have hs : |u (j - 1)| < pairMagnitude u j := ha.trans_lt hi
  unfold pairMagnitude at hs ⊢
  rcases lt_max_iff.mp hs with hh | hh
  · exact max_eq_left hh.le
  · exact False.elim ((lt_irrefl _) hh)

lemma GoodIndex.t_dominant {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) :
    pairMagnitude (tSolution v) j = |tSolution v j| := by
  have hjp : 1 ≤ j - 1 := by have := hg.1; omega
  have hjlt : j - 1 < j := by have := hg.1; omega
  have hs := hg.2.1 (j - 1) hjp hjlt
  have hn : j - 1 + 1 = j := Nat.sub_add_cancel (by have := hg.1; omega)
  have hr : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
    have hr := congrArg (fun n : ℕ => (n : ℝ)) hn
    push_cast at hr
    linarith
  rw [hr, mul_one] at hs
  apply pairMagnitude_eq_abs_of_growth M (tSolution v) j hM
    (pairMagnitude_t_pos v _ hjp) (pairMagnitude_t_pos v _ (by have := hg.1; omega))
  linarith [goodExponent_pos]

lemma GoodIndex.t_ne_zero {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) : tSolution v j ≠ 0 := by
  have hp := pairMagnitude_t_pos v j (by have := hg.1; omega)
  rw [hg.t_dominant hM] at hp
  exact abs_pos.mp hp

lemma GoodIndex.t_next_dominant {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) :
    pairMagnitude (tSolution v) (j + 1) = |tSolution v (j + 1)| := by
  apply pairMagnitude_eq_abs_of_growth M (tSolution v) (j + 1) hM
  · simpa only [Nat.add_sub_cancel] using pairMagnitude_t_pos v j (by have := hg.1; omega)
  · exact pairMagnitude_t_pos v _ (by omega)
  · simp only [Nat.add_sub_cancel]
    have h := hg.2.2.1
    linarith [goodExponent_pos]

lemma GoodIndex.t_growth {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) :
    M ^ goodExponent * |tSolution v j| ≤ |tSolution v (j + 1)| := by
  have h := logb_growth M _ _ goodExponent hM
    (pairMagnitude_t_pos v j (by have := hg.1; omega))
    (pairMagnitude_t_pos v (j + 1) (by omega)) hg.2.2.1
  simpa only [hg.t_dominant hM, hg.t_next_dominant hM] using h

lemma GoodIndex.t_next_ne_zero {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) : tSolution v (j + 1) ≠ 0 := by
  have hp := pairMagnitude_t_pos v (j + 1) (by omega)
  rw [hg.t_next_dominant hM] at hp
  exact abs_pos.mp hp

lemma GoodIndex.t_earlier {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) (l : ℕ) (hl : 1 ≤ l) (hlj : l < j) :
    |tSolution v l| ≤ |tSolution v j| * M ^ (-goodExponent * ((j : ℝ) - (l : ℝ))) := by
  have hp : 0 < M := lt_trans zero_lt_one hM
  have h := logb_growth M _ _ (goodExponent * ((j : ℝ) - (l : ℝ))) hM
    (pairMagnitude_t_pos v l hl) (pairMagnitude_t_pos v j (by have := hg.1; omega))
    (hg.2.1 l hl hlj)
  rw [hg.t_dominant hM] at h
  have h' : |tSolution v l| ≤ |tSolution v j| /
      M ^ (goodExponent * ((j : ℝ) - (l : ℝ))) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
    calc
      |tSolution v l| * M ^ (goodExponent * ((j : ℝ) - (l : ℝ))) ≤
          pairMagnitude (tSolution v) l * M ^ (goodExponent * ((j : ℝ) - (l : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp.le _)
      _ ≤ |tSolution v j| := by simpa only [mul_comm] using h
  simpa only [neg_mul, Real.rpow_neg hp.le, div_eq_mul_inv] using h'

lemma pairMagnitude_eq_prev_of_decrease (M : ℝ) (u : ℕ → ℝ) (j : ℕ)
    (hM : 1 < M) (hj : 0 < pairMagnitude u j) (hnext : 0 < pairMagnitude u (j + 1))
    (hg : pairLog M u (j + 1) < pairLog M u j) :
    pairMagnitude u j = |u (j - 1)| := by
  have hi : pairMagnitude u (j + 1) < pairMagnitude u j :=
    (Real.logb_lt_logb_iff hM hnext hj).mp hg
  have ha : |u j| ≤ pairMagnitude u (j + 1) := by
    simpa only [pairMagnitude, Nat.add_sub_cancel] using le_max_right |u (j + 1)| |u j|
  have hs : |u j| < pairMagnitude u j := ha.trans_lt hi
  unfold pairMagnitude at hs ⊢
  rcases lt_max_iff.mp hs with hh | hh
  · exact False.elim ((lt_irrefl _) hh)
  · exact max_eq_right hh.le

lemma GoodIndex.u_dominant {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) :
    pairMagnitude (linearSolution v 1 b) j = |linearSolution v 1 b (j - 1)| := by
  apply pairMagnitude_eq_prev_of_decrease M _ j hM
    (pairMagnitude_normalized_pos v b j (by have := hg.1; omega))
    (pairMagnitude_normalized_pos v b (j + 1) (by omega))
  have h := hg.2.2.2.1
  linarith [goodExponent_pos]

lemma GoodIndex.u_next_dominant {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) :
    pairMagnitude (linearSolution v 1 b) (j + 1) = |linearSolution v 1 b j| := by
  have h := pairMagnitude_eq_prev_of_decrease M (linearSolution v 1 b) (j + 1) hM
    (pairMagnitude_normalized_pos v b (j + 1) (by omega))
    (pairMagnitude_normalized_pos v b (j + 1 + 1) (by omega))
  apply (by simpa only [Nat.add_sub_cancel] using h)
  have hs := hg.2.2.2.2
  linarith [goodExponent_pos]

lemma GoodIndex.u_decay {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) :
    M ^ goodExponent * |linearSolution v 1 b j| ≤ |linearSolution v 1 b (j - 1)| ∧
    M ^ goodExponent * |linearSolution v 1 b (j + 1)| ≤ |linearSolution v 1 b j| := by
  have h₁ := logb_growth M _ _ goodExponent hM
    (pairMagnitude_normalized_pos v b (j + 1) (by omega))
    (pairMagnitude_normalized_pos v b j (by have := hg.1; omega)) hg.2.2.2.1
  rw [hg.u_dominant hM, hg.u_next_dominant hM] at h₁
  have h₂ := logb_growth M _ _ goodExponent hM
    (pairMagnitude_normalized_pos v b (j + 2) (by omega))
    (pairMagnitude_normalized_pos v b (j + 1) (by omega)) hg.2.2.2.2
  rw [hg.u_next_dominant hM] at h₂
  refine ⟨h₁, ?_⟩
  calc
    M ^ goodExponent * |linearSolution v 1 b (j + 1)| ≤
        M ^ goodExponent * pairMagnitude (linearSolution v 1 b) (j + 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_trans zero_le_one hM.le) _)
      change |linearSolution v 1 b (j + 1)| ≤ max _ |linearSolution v 1 b (j + 1)|
      exact le_max_right _ _
    _ ≤ _ := h₂

lemma GoodIndex.t_previous_growth {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 1 < M) :
    M ^ goodExponent * |tSolution v (j - 1)| ≤ |tSolution v j| := by
  have hprev : 1 ≤ j - 1 := by have := hg.1; omega
  have hlt : j - 1 < j := by have := hg.1; omega
  have hs := hg.2.1 (j - 1) hprev hlt
  have hr : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by have := hg.1; omega)]
    push_cast
    ring
  rw [hr, mul_one] at hs
  have h := logb_growth M _ _ goodExponent hM (pairMagnitude_t_pos v _ hprev)
    (pairMagnitude_t_pos v j (by have := hg.1; omega)) hs
  rw [hg.t_dominant hM] at h
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (Real.rpow_nonneg (le_trans zero_le_one hM.le) _)).trans h

lemma goodScale_square (M : ℝ) (hM : 2 ≤ M) : 2 ≤ (M ^ goodExponent) ^ (2 : ℕ) := by
  have hm : 1 ≤ M := by linarith
  have he : (1 : ℝ) ≤ goodExponent * 2 := by norm_num [goodExponent]
  have h := Real.rpow_le_rpow_of_exponent_le hm he
  rw [Real.rpow_one, Real.rpow_mul (le_trans zero_le_one hm), Real.rpow_two] at h
  exact hM.trans h

lemma GoodIndex.u_wronskian_bound {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 2 ≤ M) :
    |linearSolution v 1 b (j - 1)| * |tSolution v j| ≤ 2 := by
  have hM₁ : 1 < M := by linarith
  let q : ℝ := M ^ goodExponent
  have hq : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hq₂ : 2 ≤ q ^ 2 := goodScale_square M hM
  have ht := hg.t_previous_growth hM₁
  have hu := (hg.u_decay hM₁).1
  have hp := mul_le_mul hu ht (by positivity) (abs_nonneg _)
  have hw := solution_wronskian v 1 b (j - 1)
  have hn : j - 1 + 1 = j := Nat.sub_add_cancel (by have := hg.1; omega)
  rw [hn] at hw
  have habs : |linearSolution v 1 b (j - 1)| * |tSolution v j| ≤
      1 + |linearSolution v 1 b j| * |tSolution v (j - 1)| := by
    rw [← abs_mul, show linearSolution v 1 b (j - 1) * tSolution v j =
      1 + linearSolution v 1 b j * tSolution v (j - 1) by linarith only [hw]]
    simpa only [abs_mul, abs_one] using
      abs_add_le (1 : ℝ) (linearSolution v 1 b j * tSolution v (j - 1))
  have hp' : q ^ 2 * (|linearSolution v 1 b j| * |tSolution v (j - 1)|) ≤
      |linearSolution v 1 b (j - 1)| * |tSolution v j| := by
    dsimp [q]
    nlinarith only [hp]
  have hs := mul_le_mul_of_nonneg_right hq₂
    (mul_nonneg (abs_nonneg (linearSolution v 1 b j)) (abs_nonneg (tSolution v (j - 1))))
  nlinarith only [habs, hp', hs]

lemma GoodIndex.u_bound {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 2 ≤ M) :
    |linearSolution v 1 b (j - 1)| ≤ 2 / |tSolution v j| := by
  exact (le_div_iff₀ (abs_pos.mpr (hg.t_ne_zero (by linarith)))).mpr
    (hg.u_wronskian_bound hM)

theorem GoodIndex.boundary_expansion_error {M : ℝ} {v : ℕ → ℝ} {b : ℝ} {j : ℕ}
    (hg : GoodIndex M v b j) (hM : 2 ≤ M) :
    |b - (boundaryValue v j + 1 / (tSolution v j * tSolution v (j + 1)))| ≤
      2 / ((M ^ goodExponent) ^ (3 : ℕ) * |tSolution v j| ^ 2) := by
  have hM₁ : 1 < M := by linarith
  let q : ℝ := M ^ goodExponent
  let L : ℝ := |tSolution v j|
  have hq : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 < L := abs_pos.mpr (hg.t_ne_zero hM₁)
  have ht := hg.t_growth hM₁
  have hu₁ := (hg.u_decay hM₁).1
  have hu₂ := (hg.u_decay hM₁).2
  have hb := hg.u_wronskian_bound hM
  have hu : |linearSolution v 1 b (j + 1)| ≤ 2 / (q ^ 2 * L) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hu₁' := mul_le_mul_of_nonneg_right hu₁ hL.le
    have hu₂' := mul_le_mul_of_nonneg_right hu₂ (mul_nonneg hq.le hL.le)
    dsimp [q, L] at *
    nlinarith only [hu₁', hu₂', hb]
  have he := boundary_expansion_exact v j (hg.t_ne_zero hM₁) (hg.t_next_ne_zero hM₁) b
  have hid : b - (boundaryValue v j + 1 / (tSolution v j * tSolution v (j + 1))) =
      linearSolution v 1 b (j + 1) / tSolution v (j + 1) := by linarith only [he]
  rw [hid, abs_div]
  calc
    |linearSolution v 1 b (j + 1)| / |tSolution v (j + 1)| ≤
        (2 / (q ^ 2 * L)) / (q * L) :=
      div_le_div₀ (by positivity) hu (mul_pos hq hL) ht
    _ = 2 / ((M ^ goodExponent) ^ (3 : ℕ) * |tSolution v j| ^ 2) := by
      dsimp [q, L]
      ring

lemma growthBase_ge_four (k : ℝ) (hk : 0 ≤ k) : 4 ≤ growthBase k := by
  have h : 0 ≤ 2 * Real.pi * k := mul_nonneg (by positivity) hk
  unfold growthBase
  linarith

lemma potential_bound (k x : ℝ) (hk : 0 ≤ k) : |potential k x| + 1 ≤ growthBase k := by
  have hK : 0 ≤ 2 * Real.pi * k := by positivity
  have hc := Real.abs_cos_le_one (2 * Real.pi * x)
  calc
    |potential k x| + 1 ≤ (2 + (2 * Real.pi * k) * |Real.cos (2 * Real.pi * x)|) + 1 := by
      unfold potential
      have h := abs_add_le (2 : ℝ) (2 * Real.pi * k * Real.cos (2 * Real.pi * x))
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos Real.pi_pos, abs_of_nonneg hk] at h
      linarith only [h]
    _ ≤ growthBase k := by
      have h := mul_le_mul_of_nonneg_left hc hK
      unfold growthBase
      linarith

lemma potential_lipschitz (k x y : ℝ) (hk : 0 ≤ k) :
    |potential k y - potential k x| ≤ (2 * Real.pi * growthBase k) * |y - x| := by
  have hK : 0 ≤ 2 * Real.pi * k := by positivity
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hid : potential k y - potential k x =
      (2 * Real.pi * k) * (Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * x)) := by
    unfold potential
    ring
  rw [hid, abs_mul, abs_of_nonneg hK]
  have hdiff : |2 * Real.pi * y - 2 * Real.pi * x| = (2 * Real.pi) * |y - x| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hπ]
  calc
    (2 * Real.pi * k) * |Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * x)| ≤
        (2 * Real.pi * k) * ((2 * Real.pi) * |y - x|) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← hdiff]
      exact Real.abs_cos_sub_cos_le _ _
    _ ≤ (2 * Real.pi * growthBase k) * |y - x| := by
      have h : 2 * Real.pi * k ≤ growthBase k := by unfold growthBase; linarith
      have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hπ (abs_nonneg (y - x)))
      nlinarith only [h']

lemma abs_sub_left_of_mem_uIcc (x y z : ℝ) (hz : z ∈ uIcc x y) : |z - x| ≤ |y - x| := by
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith [hz.2]
  · rw [uIcc_of_ge hyx] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
    linarith [hz.1]

theorem phi_quadratic_error (k x y : ℝ) (hk : 0 ≤ k) :
    |phi k y - phi k x - potential k x * (y - x)| ≤
      (2 * Real.pi * growthBase k) * |y - x| ^ 2 := by
  let f : ℝ → ℝ := fun z => phi k z - potential k x * z
  have hd : ∀ z : ℝ, HasDerivAt f (potential k z - potential k x) z := by
    intro z
    have h := (hasDerivAt_phi k z).sub ((hasDerivAt_id z).const_mul (potential k x))
    convert! h using 1
    simp
  have hC : 0 ≤ 2 * Real.pi * growthBase k := by
    have := growthBase_ge_four k hk
    positivity
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun z => potential k z - potential k x)
    (s := uIcc x y) (C := (2 * Real.pi * growthBase k) * |y - x|)
    (fun z _ => (hd z).hasDerivWithinAt)
    (fun z hz => by
      simp only [Real.norm_eq_abs]
      exact (potential_lipschitz k x z hk).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc x y z hz) hC))
    (convex_uIcc x y) (left_mem_uIcc) (right_mem_uIcc)
  simp only [Real.norm_eq_abs, f] at h
  have he : phi k y - phi k x - potential k x * (y - x) =
      phi k y - potential k x * y - (phi k x - potential k x * x) := by ring
  rw [← he] at h
  nlinarith only [h]

noncomputable def forcingResponse (v F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => v (n + 1) * forcingResponse v F (n + 1) - forcingResponse v F n + F (n + 1)

noncomputable def forcingBudget (M : ℝ) (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => M * forcingBudget M F n + |F (n + 1)|

lemma forcingBudget_nonneg (M : ℝ) (F : ℕ → ℝ) (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ forcingBudget M F n := by
  induction n with
  | zero => rfl
  | succ n ih => exact add_nonneg (mul_nonneg hM ih) (abs_nonneg _)

lemma forcingResponse_bound (M : ℝ) (v F : ℕ → ℝ) (hM : 1 ≤ M)
    (hv : ∀ i : ℕ, |v i| + 1 ≤ M) (n : ℕ) :
    max |forcingResponse v F (n + 1)| |forcingResponse v F n| ≤ forcingBudget M F n := by
  induction n with
  | zero => simp [forcingResponse, forcingBudget]
  | succ n ih =>
    let R := max |forcingResponse v F (n + 1)| |forcingResponse v F n|
    have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
    have h₀ : |forcingResponse v F n| ≤ R := le_max_right _ _
    have h₁ : |forcingResponse v F (n + 1)| ≤ R := le_max_left _ _
    have hnext : |forcingResponse v F (n + 2)| ≤ M * R + |F (n + 1)| := by
      change |v (n + 1) * forcingResponse v F (n + 1) - forcingResponse v F n + F (n + 1)| ≤ _
      calc
        _ ≤ |v (n + 1) * forcingResponse v F (n + 1) - forcingResponse v F n| + |F (n + 1)| :=
          abs_add_le _ _
        _ ≤ |v (n + 1)| * |forcingResponse v F (n + 1)| +
            |forcingResponse v F n| + |F (n + 1)| := by
          gcongr
          simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using
            abs_sub_le (v (n + 1) * forcingResponse v F (n + 1)) (0 : ℝ) (forcingResponse v F n)
        _ ≤ (|v (n + 1)| + 1) * R + |F (n + 1)| := by
          have h := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (v (n + 1)))
          nlinarith only [h, h₀]
        _ ≤ M * R + |F (n + 1)| := by
          gcongr
          exact hv _
    change max |forcingResponse v F (n + 2)| |forcingResponse v F (n + 1)| ≤
      M * forcingBudget M F n + |F (n + 1)|
    apply max_le
    · exact hnext.trans (add_le_add (mul_le_mul_of_nonneg_left ih (le_trans zero_le_one hM)) le_rfl)
    · have hinc : R ≤ M * R := by nlinarith only [hM, hR]
      exact h₁.trans (hinc.trans ((mul_le_mul_of_nonneg_left ih (le_trans zero_le_one hM)).trans
        (le_add_of_nonneg_right (abs_nonneg _))))

lemma forcingBudget_sum (M : ℝ) (F : ℕ → ℝ) (n : ℕ) :
    forcingBudget M F n = ∑ i ∈ Finset.range n, M ^ (n - 1 - i) * |F (i + 1)| := by
  induction n with
  | zero => simp [forcingBudget]
  | succ n ih =>
    rw [forcingBudget, ih, Finset.sum_range_succ, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i < n := Finset.mem_range.mp hi
    have hexp : n - i = (n - 1 - i) + 1 := by omega
    rw [hexp, pow_succ]
    ring

noncomputable def orbitDisplacement (k q₀ θ δ : ℝ) (n : ℕ) : ℝ :=
  liftedOrbit k q₀ (θ + δ) n - liftedOrbit k q₀ θ n

noncomputable def orbitForcing (k q₀ θ δ : ℝ) (n : ℕ) : ℝ :=
  phi k (liftedOrbit k q₀ (θ + δ) n) - phi k (liftedOrbit k q₀ θ n) -
    orbitCoefficient k q₀ θ n * orbitDisplacement k q₀ θ δ n

lemma orbitDisplacement_step (k q₀ θ δ : ℝ) (n : ℕ) :
    orbitDisplacement k q₀ θ δ (n + 2) =
      orbitCoefficient k q₀ θ (n + 1) * orbitDisplacement k q₀ θ δ (n + 1) -
        orbitDisplacement k q₀ θ δ n + orbitForcing k q₀ θ δ (n + 1) := by
  simp only [orbitDisplacement, liftedOrbit_step, orbitForcing]
  ring

lemma orbitDisplacement_representation (k q₀ θ δ : ℝ) (n : ℕ) :
    orbitDisplacement k q₀ θ δ n = δ * tSolution (orbitCoefficient k q₀ θ) n +
      forcingResponse (orbitCoefficient k q₀ θ) (orbitForcing k q₀ θ δ) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [orbitDisplacement, tSolution, forcingResponse]
  | one => simp [orbitDisplacement, tSolution, forcingResponse]
  | more n h₀ h₁ =>
    rw [orbitDisplacement_step, h₀, h₁]
    simp only [tSolution, linearSolution_step, forcingResponse]
    ring

lemma orbitForcing_bound (k q₀ θ δ : ℝ) (hk : 0 ≤ k) (n : ℕ) :
    |orbitForcing k q₀ θ δ n| ≤
      (2 * Real.pi * growthBase k) * |orbitDisplacement k q₀ θ δ n| ^ 2 :=
  phi_quadratic_error k _ _ hk

lemma orbitDisplacement_comparison (k q₀ θ δ : ℝ) (hk : 0 ≤ k) (n : ℕ) :
    |orbitDisplacement k q₀ θ δ (n + 1)| ≤
      |δ| * |tSolution (orbitCoefficient k q₀ θ) (n + 1)| +
        forcingBudget (growthBase k) (orbitForcing k q₀ θ δ) n := by
  have h := forcingResponse_bound (growthBase k) (orbitCoefficient k q₀ θ)
    (orbitForcing k q₀ θ δ) (by have := growthBase_ge_four k hk; linarith)
    (fun i => potential_bound k _ hk) n
  rw [orbitDisplacement_representation]
  calc
    _ ≤ |δ * tSolution (orbitCoefficient k q₀ θ) (n + 1)| +
        |forcingResponse (orbitCoefficient k q₀ θ) (orbitForcing k q₀ θ δ) (n + 1)| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add le_rfl ((le_max_left _ _).trans h)

lemma forcing_bootstrap (M C : ℝ) (D F B : ℕ → ℝ) (j : ℕ) (hM : 0 ≤ M)
    (hB : ∀ l : ℕ, 1 ≤ l → l ≤ j → 0 ≤ B l ∧ B l ≤ 1)
    (hscale : ∀ l : ℕ, 1 ≤ l → l < j → M * (1 + 4 * C) * (B l) ^ 2 ≤ (B (l + 1)) ^ 2)
    (hsplit : ∀ l : ℕ, 1 ≤ l → l ≤ j → |D l| ≤ B l + forcingBudget M F (l - 1))
    (hforce : ∀ l : ℕ, 1 ≤ l → l < j → |D l| ≤ 2 * B l →
      |F l| ≤ 4 * C * M * (B l) ^ 2) :
    ∀ l : ℕ, 1 ≤ l → l ≤ j →
      forcingBudget M F (l - 1) ≤ (B l) ^ 2 ∧ |D l| ≤ 2 * B l := by
  have h : ∀ n : ℕ, n + 1 ≤ j →
      forcingBudget M F n ≤ (B (n + 1)) ^ 2 ∧ |D (n + 1)| ≤ 2 * B (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro hj
      refine ⟨by exact sq_nonneg _, ?_⟩
      have hs := hsplit 1 (by omega) hj
      have hb := hB 1 (by omega) hj
      simp only [Nat.sub_self, forcingBudget] at hs
      linarith only [hs, hb.1]
    | succ n ih =>
      intro hj
      obtain ⟨he, hd⟩ := ih (by omega)
      have hf := hforce (n + 1) (by omega) (by omega) hd
      have hb := hB (n + 2) (by omega) (by omega)
      have he' : forcingBudget M F (n + 1) ≤ (B (n + 2)) ^ 2 := by
        change M * forcingBudget M F n + |F (n + 1)| ≤ _
        calc
          _ ≤ M * (B (n + 1)) ^ 2 + 4 * C * M * (B (n + 1)) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left he hM) hf
          _ = M * (1 + 4 * C) * (B (n + 1)) ^ 2 := by ring
          _ ≤ (B (n + 2)) ^ 2 := hscale (n + 1) (by omega) (by omega)
      refine ⟨he', ?_⟩
      have hs := hsplit (n + 2) (by omega) (by omega)
      change |D (n + 2)| ≤ B (n + 2) + forcingBudget M F (n + 1) at hs
      nlinarith only [hs, he', hb.1, hb.2]
  intro l hl hlj
  have heq : l - 1 + 1 = l := Nat.sub_add_cancel hl
  simpa only [heq] using h (l - 1) (by omega)

lemma power_backward_weight (r : ℝ) (j l : ℕ) (hl : l < j) :
    r ^ (j - l) = r * r ^ (j - (l + 1)) := by
  have he : j - l = (j - (l + 1)) + 1 := by omega
  rw [he, pow_succ, mul_comm]

lemma negative_power_good (M : ℝ) (hM : 1 < M) :
    0 < M ^ (-goodExponent) ∧ M ^ (-goodExponent) ≤ 1 := by
  have hp : 0 < M := lt_trans zero_lt_one hM
  rw [Real.rpow_neg hp.le]
  have hq : 1 < M ^ goodExponent := Real.one_lt_rpow hM goodExponent_pos
  constructor
  · positivity
  · exact inv_le_one_of_one_le₀ hq.le

lemma GoodIndex.rescaled_linear_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) (l : ℕ) (hl : 1 ≤ l) (hlj : l ≤ j) :
    |ξ / (|tSolution (orbitCoefficient k q₀ θ) j|)| * |tSolution (orbitCoefficient k q₀ θ) l| ≤
      (growthBase k ^ (-goodExponent)) ^ (j - l) := by
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hL : 0 < |tSolution (orbitCoefficient k q₀ θ) j| := abs_pos.mpr (hg.t_ne_zero hM)
  have ht : |tSolution (orbitCoefficient k q₀ θ) l| ≤
      |tSolution (orbitCoefficient k q₀ θ) j| * (growthBase k ^ (-goodExponent)) ^ (j - l) := by
    rcases lt_or_eq_of_le hlj with hlt | rfl
    · have ht := hg.t_earlier hM l hl hlt
      have hp : 0 ≤ growthBase k := le_trans zero_le_one hM.le
      rw [← Nat.cast_sub hlj, Real.rpow_mul hp, Real.rpow_natCast] at ht
      exact ht
    · simp
  rw [abs_div, abs_abs]
  calc
    |ξ| / |tSolution (orbitCoefficient k q₀ θ) j| * |tSolution (orbitCoefficient k q₀ θ) l| ≤
        1 / |tSolution (orbitCoefficient k q₀ θ) j| * |tSolution (orbitCoefficient k q₀ θ) l| := by
      gcongr
    _ ≤ _ := by
      rw [one_div, ← div_eq_inv_mul]
      exact (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using ht)

theorem GoodIndex.rescaled_displacement {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hsmall : growthBase k * (1 + 8 * Real.pi) * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ) ≤ 1)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) (l : ℕ) (hl : l ≤ j) :
    |orbitDisplacement k q₀ θ (ξ / |tSolution (orbitCoefficient k q₀ θ) j|) l| ≤
      2 * (growthBase k ^ (-goodExponent)) ^ (j - l) := by
  let M := growthBase k
  let r := M ^ (-goodExponent)
  let δ := ξ / |tSolution (orbitCoefficient k q₀ θ) j|
  let D := orbitDisplacement k q₀ θ δ
  let F := orbitForcing k q₀ θ δ
  let B : ℕ → ℝ := fun i => r ^ (j - i)
  have hM : 1 < M := by have := growthBase_ge_four k hk; dsimp [M]; linarith
  have hr := negative_power_good M hM
  have hB : ∀ i : ℕ, 1 ≤ i → i ≤ j → 0 ≤ B i ∧ B i ≤ 1 := by
    intro i _ _
    exact ⟨pow_nonneg hr.1.le _, pow_le_one₀ hr.1.le hr.2⟩
  have hscale : ∀ i : ℕ, 1 ≤ i → i < j →
      M * (1 + 4 * (2 * Real.pi)) * (B i) ^ 2 ≤ (B (i + 1)) ^ 2 := by
    intro i _ hij
    have he : B i = r * B (i + 1) := power_backward_weight r j i hij
    rw [he]
    have hs := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (B (i + 1)))
    dsimp [M, r] at *
    nlinarith only [hs]
  have hsplit : ∀ i : ℕ, 1 ≤ i → i ≤ j → |D i| ≤ B i + forcingBudget M F (i - 1) := by
    intro i hi hij
    have he : i - 1 + 1 = i := Nat.sub_add_cancel hi
    have hc := orbitDisplacement_comparison k q₀ θ δ hk (i - 1)
    rw [he] at hc
    exact hc.trans (add_le_add (hg.rescaled_linear_bound hk ξ hξ i hi hij) le_rfl)
  have hforce : ∀ i : ℕ, 1 ≤ i → i < j → |D i| ≤ 2 * B i →
      |F i| ≤ 4 * (2 * Real.pi) * M * (B i) ^ 2 := by
    intro i hi hij hd
    have hf := orbitForcing_bound k q₀ θ δ hk i
    have hs : |D i| ^ 2 ≤ (2 * B i) ^ 2 := by
      gcongr
    have hs' := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 2 * Real.pi * M by have := hM.le; positivity)
    dsimp [D, F, M] at *
    nlinarith only [hf, hs']
  by_cases hl₀ : l = 0
  · subst l
    simp only [orbitDisplacement, liftedOrbit_zero, sub_self, abs_zero, Nat.sub_zero]
    positivity
  · exact (forcing_bootstrap M (2 * Real.pi) D F B j (le_trans zero_le_one hM.le)
      hB hscale hsplit hforce l (by omega) hl).2

lemma tSolution_comparison (v w : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    a * tSolution w n = a * tSolution v n +
      forcingResponse v (fun i => (w i - v i) * (a * tSolution w i)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tSolution, forcingResponse]
  | one => simp [tSolution, forcingResponse]
  | more n h₀ h₁ =>
    change a * (w (n + 1) * tSolution w (n + 1) - tSolution w n) =
      a * (v (n + 1) * tSolution v (n + 1) - tSolution v n) +
        (v (n + 1) * forcingResponse v (fun i => (w i - v i) * (a * tSolution w i)) (n + 1) -
          forcingResponse v (fun i => (w i - v i) * (a * tSolution w i)) n +
            (w (n + 1) - v (n + 1)) * (a * tSolution w (n + 1)))
    linear_combination v (n + 1) * h₁ - h₀

theorem GoodIndex.rescaled_derivative {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hsmall : growthBase k * (1 + 8 * Real.pi) * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ) ≤ 1)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) (l : ℕ) (hl : l ≤ j) :
    |tSolution (orbitCoefficient k q₀ (θ + ξ / |tSolution (orbitCoefficient k q₀ θ) j|)) l /
      (|tSolution (orbitCoefficient k q₀ θ) j|)| ≤
      2 * (growthBase k ^ (-goodExponent)) ^ (j - l) := by
  let M := growthBase k
  let r := M ^ (-goodExponent)
  let L := |tSolution (orbitCoefficient k q₀ θ) j|
  let δ := ξ / L
  let v := orbitCoefficient k q₀ θ
  let w := orbitCoefficient k q₀ (θ + δ)
  let D : ℕ → ℝ := fun i => L⁻¹ * tSolution w i
  let F : ℕ → ℝ := fun i => (w i - v i) * D i
  let B : ℕ → ℝ := fun i => r ^ (j - i)
  have hM : 1 < M := by have := growthBase_ge_four k hk; dsimp [M]; linarith
  have hL : 0 < L := abs_pos.mpr (hg.t_ne_zero hM)
  have hr := negative_power_good M hM
  have hB : ∀ i : ℕ, 1 ≤ i → i ≤ j → 0 ≤ B i ∧ B i ≤ 1 := by
    intro i _ _
    exact ⟨pow_nonneg hr.1.le _, pow_le_one₀ hr.1.le hr.2⟩
  have hscale : ∀ i : ℕ, 1 ≤ i → i < j →
      M * (1 + 4 * (2 * Real.pi)) * (B i) ^ 2 ≤ (B (i + 1)) ^ 2 := by
    intro i _ hij
    rw [show B i = r * B (i + 1) from power_backward_weight r j i hij]
    have hs := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (B (i + 1)))
    dsimp [M, r] at *
    nlinarith only [hs]
  have hsplit : ∀ i : ℕ, 1 ≤ i → i ≤ j → |D i| ≤ B i + forcingBudget M F (i - 1) := by
    intro i hi hij
    have he : i - 1 + 1 = i := Nat.sub_add_cancel hi
    have hc := forcingResponse_bound M v F hM.le (fun i => potential_bound k _ hk) (i - 1)
    rw [he] at hc
    have ht := hg.rescaled_linear_bound hk 1 (by norm_num) i hi hij
    have hbase : |L⁻¹ * tSolution v i| ≤ B i := by
      simpa only [L, v, B, r, M, abs_mul, abs_inv, abs_abs, abs_div, abs_one, one_div] using ht
    change |L⁻¹ * tSolution w i| ≤ _
    rw [tSolution_comparison v w L⁻¹ i]
    exact (abs_add_le _ _).trans (add_le_add hbase ((le_max_left _ _).trans hc))
  have hforce : ∀ i : ℕ, 1 ≤ i → i < j → |D i| ≤ 2 * B i →
      |F i| ≤ 4 * (2 * Real.pi) * M * (B i) ^ 2 := by
    intro i _ hij hd
    have hdisp := hg.rescaled_displacement hk hsmall ξ hξ i hij.le
    have hv := potential_lipschitz k (liftedOrbit k q₀ θ i)
      (liftedOrbit k q₀ (θ + δ) i) hk
    have hv' : |w i - v i| ≤ (2 * Real.pi * M) * (2 * B i) :=
      hv.trans (mul_le_mul_of_nonneg_left hdisp (by have := hM.le; positivity))
    have hmul := mul_le_mul hv' hd (abs_nonneg (D i)) (by have := (hB i (by omega) hij.le).1; positivity)
    change |(w i - v i) * D i| ≤ _
    rw [abs_mul]
    nlinarith only [hmul]
  have hresult : |D l| ≤ 2 * B l := by
    by_cases hl₀ : l = 0
    · subst l
      simp only [D, tSolution, linearSolution_zero, mul_zero, abs_zero]
      positivity
    · exact (forcing_bootstrap M (2 * Real.pi) D F B j (le_trans zero_le_one hM.le)
        hB hscale hsplit hforce l (by omega) hl).2
  simpa only [D, L, w, δ, B, r, M, div_eq_mul_inv, mul_comm] using hresult

lemma forcingBudget_weighted (M A C r : ℝ) (F : ℕ → ℝ) (j : ℕ)
    (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hscale : (M * A + C) * r ^ 2 ≤ A)
    (hF : ∀ i : ℕ, 1 ≤ i → i < j → |F i| ≤ C * (r ^ (j - i)) ^ 2) :
    ∀ i : ℕ, 1 ≤ i → i ≤ j →
      forcingBudget M F (i - 1) ≤ A * (r ^ (j - i)) ^ 2 := by
  have hb : ∀ n : ℕ, n + 1 ≤ j → forcingBudget M F n ≤ A * (r ^ (j - (n + 1))) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro _
      exact mul_nonneg hA (sq_nonneg _)
    | succ n ih =>
      intro hj
      have he := mul_le_mul_of_nonneg_left (ih (by omega)) hM
      have hf := hF (n + 1) (by omega) (by omega)
      have hweight := power_backward_weight r j (n + 1) (by omega)
      have hs := mul_le_mul_of_nonneg_right hscale (sq_nonneg (r ^ (j - (n + 2))))
      change M * forcingBudget M F n + |F (n + 1)| ≤ _
      rw [hweight] at he hf
      nlinarith only [he, hf, hs]
  intro i hi hij
  simpa only [Nat.sub_add_cancel hi] using hb (i - 1) (by omega)

lemma eventually_rescaling_small :
    ∀ᶠ M : ℝ in Filter.atTop,
      M * (1 + 8 * Real.pi) * (M ^ (-goodExponent)) ^ (2 : ℕ) ≤ (1 : ℝ) / 2 := by
  have ht : Filter.Tendsto (fun M : ℝ => (1 + 8 * Real.pi) * M ^ (-(2 * goodExponent - 1)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < 2 * goodExponent - 1 by norm_num [goodExponent])).const_mul
        (1 + 8 * Real.pi)
  have he := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [he, Filter.eventually_gt_atTop (0 : ℝ)] with M hsmall hM
  have hid : M * (1 + 8 * Real.pi) * (M ^ (-goodExponent)) ^ (2 : ℕ) =
      (1 + 8 * Real.pi) * M ^ (-(2 * goodExponent - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    have hexp : -(2 * goodExponent - 1) = 1 + (-goodExponent) * (2 : ℝ) := by ring
    rw [hexp, Real.rpow_add hM, Real.rpow_one]
    ring_nf
  rw [hid]
  exact hsmall.le

lemma tSolution_comparison_error (M : ℝ) (v w : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (hM : 1 ≤ M) (hv : ∀ i : ℕ, |v i| + 1 ≤ M) :
    |a * tSolution w (n + 1) - a * tSolution v (n + 1)| ≤
      forcingBudget M (fun i => (w i - v i) * (a * tSolution w i)) n := by
  have hid : a * tSolution w (n + 1) - a * tSolution v (n + 1) =
      forcingResponse v (fun i => (w i - v i) * (a * tSolution w i)) (n + 1) := by
    linarith only [tSolution_comparison v w a (n + 1)]
  rw [hid]
  exact (le_max_left _ _).trans (forcingResponse_bound M v _ hM hv n)

lemma GoodIndex.rescaled_variation_force_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hsmall : growthBase k * (1 + 8 * Real.pi) * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ) ≤ 1)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) (i : ℕ) (hi : i ≤ j) :
    |(orbitCoefficient k q₀ (θ + ξ / |tSolution (orbitCoefficient k q₀ θ) j|) i -
        orbitCoefficient k q₀ θ i) *
      (|tSolution (orbitCoefficient k q₀ θ) j|⁻¹ *
        tSolution (orbitCoefficient k q₀ (θ + ξ / |tSolution (orbitCoefficient k q₀ θ) j|)) i)| ≤
      (8 * Real.pi * growthBase k) * ((growthBase k ^ (-goodExponent)) ^ (j - i)) ^ 2 := by
  have hdisp := hg.rescaled_displacement hk hsmall ξ hξ i hi
  have hder := hg.rescaled_derivative hk hsmall ξ hξ i hi
  have hv := potential_lipschitz k (liftedOrbit k q₀ θ i)
    (liftedOrbit k q₀ (θ + ξ / |tSolution (orbitCoefficient k q₀ θ) j|) i) hk
  have hM := growthBase_ge_four k hk
  have hcoeff := hv.trans (mul_le_mul_of_nonneg_left hdisp (by positivity))
  have hmul := mul_le_mul hcoeff hder (abs_nonneg _) (by positivity)
  rw [abs_mul]
  simp only [orbitCoefficient, div_eq_mul_inv, mul_comm] at hmul ⊢
  nlinarith only [hmul]

theorem GoodIndex.varied_t_lower {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hsmall : growthBase k * (1 + 8 * Real.pi) * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ) ≤ 1 / 2)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    |tSolution (orbitCoefficient k q₀ θ) j| / 2 ≤
      |tSolution (orbitCoefficient k q₀ (θ + ξ / |tSolution (orbitCoefficient k q₀ θ) j|)) j| := by
  let M := growthBase k
  let r := M ^ (-goodExponent)
  let v := orbitCoefficient k q₀ θ
  let L := |tSolution v j|
  let w := orbitCoefficient k q₀ (θ + ξ / L)
  let F : ℕ → ℝ := fun i => (w i - v i) * (L⁻¹ * tSolution w i)
  have hM : 1 < M := by have := growthBase_ge_four k hk; dsimp [M]; linarith
  have hL : 0 < L := abs_pos.mpr (hg.t_ne_zero hM)
  have hj : 1 ≤ j := by have := hg.1; omega
  have he : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hsmall₁ : M * (1 + 8 * Real.pi) * r ^ 2 ≤ 1 := by linarith
  have hscale : (M * (1 / 2) + 8 * Real.pi * M) * r ^ 2 ≤ 1 / 2 := by
    have hMr : 0 ≤ M * r ^ 2 := mul_nonneg (le_trans zero_le_one hM.le) (sq_nonneg _)
    dsimp [M, r] at *
    nlinarith only [hsmall, hMr]
  have hF : ∀ i : ℕ, 1 ≤ i → i < j → |F i| ≤
      (8 * Real.pi * M) * (r ^ (j - i)) ^ 2 := by
    intro i _ hi
    exact hg.rescaled_variation_force_bound hk hsmall₁ ξ hξ i hi.le
  have hb := forcingBudget_weighted M (1 / 2) (8 * Real.pi * M) r F j
    (le_trans zero_le_one hM.le) (by norm_num) hscale hF j hj le_rfl
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one] at hb
  have hc := tSolution_comparison_error M v w L⁻¹ (j - 1) hM.le (fun i => potential_bound k _ hk)
  rw [he] at hc
  have hdiff : |L⁻¹ * tSolution w j - L⁻¹ * tSolution v j| ≤ 1 / 2 := hc.trans hb
  have hbase : |L⁻¹ * tSolution v j| = 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hL]
    exact inv_mul_cancel₀ hL.ne'
  have hlow : 1 / 2 ≤ |L⁻¹ * tSolution w j| := by
    have htri := abs_sub_le (L⁻¹ * tSolution v j) (L⁻¹ * tSolution w j) 0
    rw [sub_zero, sub_zero, abs_sub_comm, hbase] at htri
    linarith only [htri, hdiff]
  rw [abs_mul, abs_inv, abs_of_pos hL, ← div_eq_inv_mul] at hlow
  exact (le_div_iff₀ hL).mp hlow |>.trans' (by dsimp [L, v]; ring_nf; rfl)

noncomputable def phiSecond (k x : ℝ) : ℝ := -(2 * Real.pi) ^ 2 * k * Real.sin (2 * Real.pi * x)

lemma hasDerivAt_potential (k x : ℝ) : HasDerivAt (potential k) (phiSecond k x) x := by
  have h := (hasDerivAt_const x (2 : ℝ)).add
    ((((hasDerivAt_id x).const_mul (2 * Real.pi)).cos).const_mul (2 * Real.pi * k))
  convert! h using 1
  simp only [id_eq]
  unfold phiSecond
  ring

lemma phiSecond_bound (k x : ℝ) (hk : 0 ≤ k) : |phiSecond k x| ≤ 2 * Real.pi * growthBase k := by
  have hM : 2 * Real.pi * k ≤ growthBase k := by unfold growthBase; linarith
  have hsin := Real.abs_sin_le_one (2 * Real.pi * x)
  have h₁ := mul_le_mul_of_nonneg_left hsin (show 0 ≤ (2 * Real.pi) ^ 2 * k by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2 * Real.pi by positivity)
  unfold phiSecond
  rw [abs_mul, abs_mul, abs_neg, abs_pow, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_nonneg hk]
  nlinarith only [h₁, h₂]

noncomputable def rescaledOrbit (k q₀ θ L ξ : ℝ) (n : ℕ) : ℝ :=
  liftedOrbit k q₀ (θ + ξ / L) n

noncomputable def rescaledD₁ (k q₀ θ L ξ : ℝ) (n : ℕ) : ℝ :=
  tSolution (orbitCoefficient k q₀ (θ + ξ / L)) n / L

noncomputable def rescaledD₂ (k q₀ θ L ξ : ℝ) : ℕ → ℝ :=
  forcingResponse (orbitCoefficient k q₀ (θ + ξ / L))
    (fun i => phiSecond k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 2)

lemma hasDerivAt_rescaledOrbit (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledOrbit k q₀ θ L x n) (rescaledD₁ k q₀ θ L ξ n) ξ := by
  have h := (hasDerivAt_liftedOrbit k q₀ (θ + ξ / L) n).comp ξ
    ((hasDerivAt_const ξ θ).add ((hasDerivAt_id ξ).div_const L))
  convert! h using 1
  simp [rescaledD₁, div_eq_mul_inv]

lemma rescaledD₁_step (k q₀ θ L ξ : ℝ) (n : ℕ) :
    rescaledD₁ k q₀ θ L ξ (n + 2) =
      potential k (rescaledOrbit k q₀ θ L ξ (n + 1)) * rescaledD₁ k q₀ θ L ξ (n + 1) -
        rescaledD₁ k q₀ θ L ξ n := by
  simp only [rescaledD₁, tSolution, linearSolution_step, orbitCoefficient, rescaledOrbit]
  ring

lemma hasDerivAt_rescaledD₁ (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledD₁ k q₀ θ L x n) (rescaledD₂ k q₀ θ L ξ n) ξ := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [rescaledD₁, rescaledD₂, tSolution, forcingResponse] using hasDerivAt_const ξ (0 : ℝ)
  | one => simpa [rescaledD₁, rescaledD₂, tSolution, forcingResponse] using hasDerivAt_const ξ (1 / L)
  | more n h₀ h₁ =>
    have hv := (hasDerivAt_potential k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ
      (hasDerivAt_rescaledOrbit k q₀ θ L ξ (n + 1))
    have h := (hv.mul h₁).sub h₀
    convert! h using 1
    · funext x
      exact rescaledD₁_step k q₀ θ L x n
    · simp only [rescaledD₂, forcingResponse, orbitCoefficient, rescaledOrbit, Function.comp_apply]
      ring

lemma GoodIndex.rescaled_second_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hsmall : growthBase k * (1 + 8 * Real.pi) * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ) ≤ 1 / 2)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) (l : ℕ) (hl : l ≤ j) :
    |rescaledD₂ k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| ξ l| ≤
      (16 * Real.pi * growthBase k * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ)) *
        ((growthBase k ^ (-goodExponent)) ^ (j - l)) ^ 2 := by
  let M := growthBase k
  let r := M ^ (-goodExponent)
  let L := |tSolution (orbitCoefficient k q₀ θ) j|
  let w := orbitCoefficient k q₀ (θ + ξ / L)
  let F : ℕ → ℝ := fun i => phiSecond k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 2
  have hM : 1 < M := by have := growthBase_ge_four k hk; dsimp [M]; linarith
  have hsmall₁ : M * (1 + 8 * Real.pi) * r ^ 2 ≤ 1 := by linarith
  have hMr₀ : 0 ≤ M * r ^ 2 := by have := hM.le; positivity
  have hMr : M * r ^ 2 ≤ 1 / 2 := by
    have hnonneg : 0 ≤ 8 * Real.pi * (M * r ^ 2) := mul_nonneg (by positivity) hMr₀
    dsimp [M, r] at *
    nlinarith only [hsmall, hnonneg]
  have hscale : (M * (16 * Real.pi * M * r ^ 2) + 8 * Real.pi * M) * r ^ 2 ≤
      16 * Real.pi * M * r ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hMr (mul_nonneg (show 0 ≤ 16 * Real.pi by positivity) hMr₀)
    nlinarith only [h]
  have hF : ∀ i : ℕ, 1 ≤ i → i < j → |F i| ≤ (8 * Real.pi * M) * (r ^ (j - i)) ^ 2 := by
    intro i _ hi
    have hd := hg.rescaled_derivative hk hsmall₁ ξ hξ i hi.le
    have hp := phiSecond_bound k (rescaledOrbit k q₀ θ L ξ i) hk
    have hs : |rescaledD₁ k q₀ θ L ξ i| ^ 2 ≤ (2 * r ^ (j - i)) ^ 2 := by
      gcongr
      exact hd
    have hm := mul_le_mul hp hs (sq_nonneg _) (by have := hM.le; positivity)
    change |phiSecond k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 2| ≤ _
    rw [abs_mul, abs_pow]
    nlinarith only [hm]
  by_cases hl₀ : l = 0
  · subst l
    simp only [rescaledD₂, forcingResponse, abs_zero]
    have := hM.le
    positivity
  · have hl₁ : 1 ≤ l := by omega
    have he : l - 1 + 1 = l := Nat.sub_add_cancel hl₁
    have hc := forcingResponse_bound M w F hM.le (fun i => potential_bound k _ hk) (l - 1)
    rw [he] at hc
    exact ((le_max_left _ _).trans hc).trans
      (forcingBudget_weighted M (16 * Real.pi * M * r ^ 2) (8 * Real.pi * M) r F j
        (le_trans zero_le_one hM.le) (by have := hM.le; positivity) hscale hF l hl₁ hl)

lemma forcingBudget_weighted_pow (M A C r : ℝ) (p : ℕ) (F : ℕ → ℝ) (j : ℕ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hscale : (M * A + C) * r ^ p ≤ A)
    (hF : ∀ i : ℕ, 1 ≤ i → i < j → |F i| ≤ C * (r ^ (j - i)) ^ p) :
    ∀ i : ℕ, 1 ≤ i → i ≤ j → forcingBudget M F (i - 1) ≤ A * (r ^ (j - i)) ^ p := by
  have hb : ∀ n : ℕ, n + 1 ≤ j → forcingBudget M F n ≤ A * (r ^ (j - (n + 1))) ^ p := by
    intro n
    induction n with
    | zero =>
      intro _
      exact mul_nonneg hA (pow_nonneg (pow_nonneg hr _) _)
    | succ n ih =>
      intro hj
      have he := mul_le_mul_of_nonneg_left (ih (by omega)) hM
      have hf := hF (n + 1) (by omega) (by omega)
      have hweight := power_backward_weight r j (n + 1) (by omega)
      have hs := mul_le_mul_of_nonneg_right hscale (pow_nonneg (pow_nonneg hr (j - (n + 2))) p)
      change M * forcingBudget M F n + |F (n + 1)| ≤ _
      rw [hweight, mul_pow] at he hf
      nlinarith only [he, hf, hs]
  intro i hi hij
  simpa only [Nat.sub_add_cancel hi] using hb (i - 1) (by omega)

noncomputable def phiThird (k x : ℝ) : ℝ := -(2 * Real.pi) ^ 3 * k * Real.cos (2 * Real.pi * x)
noncomputable def phiFourth (k x : ℝ) : ℝ := (2 * Real.pi) ^ 4 * k * Real.sin (2 * Real.pi * x)
noncomputable def phiFifth (k x : ℝ) : ℝ := (2 * Real.pi) ^ 5 * k * Real.cos (2 * Real.pi * x)

lemma hasDerivAt_phiSecond (k x : ℝ) : HasDerivAt (phiSecond k) (phiThird k x) x := by
  have h := ((((hasDerivAt_id x).const_mul (2 * Real.pi)).sin).const_mul (-(2 * Real.pi) ^ 2 * k))
  convert! h using 1
  simp only [id_eq, phiThird]
  ring

lemma hasDerivAt_phiThird (k x : ℝ) : HasDerivAt (phiThird k) (phiFourth k x) x := by
  have h := ((((hasDerivAt_id x).const_mul (2 * Real.pi)).cos).const_mul (-(2 * Real.pi) ^ 3 * k))
  convert! h using 1
  simp only [id_eq, phiFourth]
  ring

lemma hasDerivAt_phiFourth (k x : ℝ) : HasDerivAt (phiFourth k) (phiFifth k x) x := by
  have h := ((((hasDerivAt_id x).const_mul (2 * Real.pi)).sin).const_mul ((2 * Real.pi) ^ 4 * k))
  convert! h using 1
  simp only [id_eq, phiFifth]
  ring

noncomputable def rescaledF₃ (k q₀ θ L ξ : ℝ) (i : ℕ) : ℝ :=
  phiThird k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 3 +
    3 * phiSecond k (rescaledOrbit k q₀ θ L ξ i) * rescaledD₁ k q₀ θ L ξ i * rescaledD₂ k q₀ θ L ξ i
noncomputable def rescaledD₃ (k q₀ θ L ξ : ℝ) : ℕ → ℝ :=
  forcingResponse (orbitCoefficient k q₀ (θ + ξ / L)) (rescaledF₃ k q₀ θ L ξ)

lemma rescaledD₂_step (k q₀ θ L ξ : ℝ) (n : ℕ) :
    rescaledD₂ k q₀ θ L ξ (n + 2) =
      potential k (rescaledOrbit k q₀ θ L ξ (n + 1)) * rescaledD₂ k q₀ θ L ξ (n + 1) -
        rescaledD₂ k q₀ θ L ξ n +
          phiSecond k (rescaledOrbit k q₀ θ L ξ (n + 1)) * (rescaledD₁ k q₀ θ L ξ (n + 1)) ^ 2 := rfl

lemma hasDerivAt_rescaledD₂ (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledD₂ k q₀ θ L x n) (rescaledD₃ k q₀ θ L ξ n) ξ := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [rescaledD₂, rescaledD₃, forcingResponse] using hasDerivAt_const ξ (0 : ℝ)
  | one => simpa [rescaledD₂, rescaledD₃, forcingResponse] using hasDerivAt_const ξ (0 : ℝ)
  | more n h₀ h₁ =>
    have hq := hasDerivAt_rescaledOrbit k q₀ θ L ξ (n + 1)
    have hd := hasDerivAt_rescaledD₁ k q₀ θ L ξ (n + 1)
    have hv := (hasDerivAt_potential k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have hp := (hasDerivAt_phiSecond k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have h := ((hv.mul h₁).sub h₀).add (hp.mul (hd.pow 2))
    convert! h using 1
    simp only [rescaledD₃, forcingResponse, rescaledF₃, orbitCoefficient, rescaledOrbit,
      Function.comp_apply, Pi.pow_apply,
      Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring

noncomputable def rescaledF₄ (k q₀ θ L ξ : ℝ) (i : ℕ) : ℝ :=
  phiFourth k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 4 +
    6 * phiThird k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 2 * rescaledD₂ k q₀ θ L ξ i +
    3 * phiSecond k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₂ k q₀ θ L ξ i) ^ 2 +
    4 * phiSecond k (rescaledOrbit k q₀ θ L ξ i) * rescaledD₁ k q₀ θ L ξ i * rescaledD₃ k q₀ θ L ξ i
noncomputable def rescaledD₄ (k q₀ θ L ξ : ℝ) : ℕ → ℝ :=
  forcingResponse (orbitCoefficient k q₀ (θ + ξ / L)) (rescaledF₄ k q₀ θ L ξ)

lemma hasDerivAt_rescaledD₃ (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledD₃ k q₀ θ L x n) (rescaledD₄ k q₀ θ L ξ n) ξ := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [rescaledD₃, rescaledD₄, forcingResponse] using hasDerivAt_const ξ (0 : ℝ)
  | one => simpa [rescaledD₃, rescaledD₄, forcingResponse] using hasDerivAt_const ξ (0 : ℝ)
  | more n h₀ h₁ =>
    have hq := hasDerivAt_rescaledOrbit k q₀ θ L ξ (n + 1)
    have hd₁ := hasDerivAt_rescaledD₁ k q₀ θ L ξ (n + 1)
    have hd₂ := hasDerivAt_rescaledD₂ k q₀ θ L ξ (n + 1)
    have hv := (hasDerivAt_potential k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have hp₂ := (hasDerivAt_phiSecond k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have hp₃ := (hasDerivAt_phiThird k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have h := ((hv.mul h₁).sub h₀).add
      ((hp₃.mul (hd₁.pow 3)).add ((((hp₂.const_mul 3).mul hd₁).mul hd₂)))
    convert! h using 1
    simp only [rescaledD₄, forcingResponse, rescaledF₄, orbitCoefficient, rescaledOrbit,
      Function.comp_apply, Pi.pow_apply, Pi.mul_apply,
      Nat.reduceSub, Nat.cast_ofNat]
    ring

noncomputable def rescaledF₅ (k q₀ θ L ξ : ℝ) (i : ℕ) : ℝ :=
  phiFifth k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 5 +
    10 * phiFourth k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 3 * rescaledD₂ k q₀ θ L ξ i +
    15 * phiThird k (rescaledOrbit k q₀ θ L ξ i) * rescaledD₁ k q₀ θ L ξ i * (rescaledD₂ k q₀ θ L ξ i) ^ 2 +
    10 * phiThird k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 2 * rescaledD₃ k q₀ θ L ξ i +
    10 * phiSecond k (rescaledOrbit k q₀ θ L ξ i) * rescaledD₂ k q₀ θ L ξ i * rescaledD₃ k q₀ θ L ξ i +
    5 * phiSecond k (rescaledOrbit k q₀ θ L ξ i) * rescaledD₁ k q₀ θ L ξ i * rescaledD₄ k q₀ θ L ξ i
noncomputable def rescaledD₅ (k q₀ θ L ξ : ℝ) : ℕ → ℝ :=
  forcingResponse (orbitCoefficient k q₀ (θ + ξ / L)) (rescaledF₅ k q₀ θ L ξ)

lemma hasDerivAt_rescaledD₄ (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledD₄ k q₀ θ L x n) (rescaledD₅ k q₀ θ L ξ n) ξ := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [rescaledD₄, rescaledD₅, forcingResponse] using hasDerivAt_const ξ (0 : ℝ)
  | one => simpa [rescaledD₄, rescaledD₅, forcingResponse] using hasDerivAt_const ξ (0 : ℝ)
  | more n h₀ h₁ =>
    have hq := hasDerivAt_rescaledOrbit k q₀ θ L ξ (n + 1)
    have hd₁ := hasDerivAt_rescaledD₁ k q₀ θ L ξ (n + 1)
    have hd₂ := hasDerivAt_rescaledD₂ k q₀ θ L ξ (n + 1)
    have hd₃ := hasDerivAt_rescaledD₃ k q₀ θ L ξ (n + 1)
    have hv := (hasDerivAt_potential k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have hp₂ := (hasDerivAt_phiSecond k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have hp₃ := (hasDerivAt_phiThird k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have hp₄ := (hasDerivAt_phiFourth k (rescaledOrbit k q₀ θ L ξ (n + 1))).comp ξ hq
    have h := ((hv.mul h₁).sub h₀).add
      ((((hp₄.mul (hd₁.pow 4)).add ((((hp₃.const_mul 6).mul (hd₁.pow 2)).mul hd₂))).add
        ((hp₂.const_mul 3).mul (hd₂.pow 2))).add (((hp₂.const_mul 4).mul hd₁).mul hd₃))
    convert! h using 1
    simp only [rescaledD₅, forcingResponse, rescaledF₅, orbitCoefficient, rescaledOrbit,
      Function.comp_apply, Pi.pow_apply, Pi.mul_apply,
      Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring

noncomputable def derivativeMajorant : ℝ := (1 + 2 * Real.pi) ^ (4 : ℕ)

lemma derivativeMajorant_pos : 0 < derivativeMajorant := by unfold derivativeMajorant; positivity

lemma trig_amplitude_bound (k z : ℝ) (p : ℕ) (hk : 0 ≤ k) (hz : |z| ≤ 1) (hp : p ≤ 4) :
    |(2 * Real.pi) ^ (p + 1) * k * z| ≤ derivativeMajorant * growthBase k := by
  have ha : 0 ≤ 2 * Real.pi := by positivity
  have hK : 2 * Real.pi * k ≤ growthBase k := by unfold growthBase; linarith
  have hpow : (2 * Real.pi) ^ p ≤ derivativeMajorant := by
    unfold derivativeMajorant
    calc
      (2 * Real.pi) ^ p ≤ (1 + 2 * Real.pi) ^ p := by gcongr; linarith
      _ ≤ (1 + 2 * Real.pi) ^ 4 := pow_le_pow_right₀ (by linarith) hp
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg ha, abs_of_nonneg hk]
  calc
    (2 * Real.pi) ^ (p + 1) * k * |z| ≤ (2 * Real.pi) ^ (p + 1) * k :=
      mul_le_of_le_one_right (by positivity) hz
    _ = (2 * Real.pi) ^ p * (2 * Real.pi * k) := by rw [pow_succ]; ring
    _ ≤ derivativeMajorant * growthBase k :=
      mul_le_mul hpow hK (by positivity) derivativeMajorant_pos.le

lemma uniform_phiSecond_bound (k x : ℝ) (hk : 0 ≤ k) :
    |phiSecond k x| ≤ derivativeMajorant * growthBase k := by
  simpa [phiSecond, neg_mul, abs_neg] using
    trig_amplitude_bound k (Real.sin (2 * Real.pi * x)) 1 hk (Real.abs_sin_le_one _) (by norm_num)
lemma uniform_phiThird_bound (k x : ℝ) (hk : 0 ≤ k) :
    |phiThird k x| ≤ derivativeMajorant * growthBase k := by
  simpa [phiThird, neg_mul, abs_neg] using
    trig_amplitude_bound k (Real.cos (2 * Real.pi * x)) 2 hk (Real.abs_cos_le_one _) (by norm_num)
lemma uniform_phiFourth_bound (k x : ℝ) (hk : 0 ≤ k) :
    |phiFourth k x| ≤ derivativeMajorant * growthBase k := by
  simpa [phiFourth] using
    trig_amplitude_bound k (Real.sin (2 * Real.pi * x)) 3 hk (Real.abs_sin_le_one _) (by norm_num)
lemma uniform_phiFifth_bound (k x : ℝ) (hk : 0 ≤ k) :
    |phiFifth k x| ≤ derivativeMajorant * growthBase k := by
  simpa [phiFifth] using
    trig_amplitude_bound k (Real.cos (2 * Real.pi * x)) 4 hk (Real.abs_cos_le_one _) (by norm_num)

lemma bell₃_bound (V B a b x y : ℝ) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hx : |x| ≤ 2 * B) (hy : |y| ≤ B ^ 2) :
    |a * x ^ 3 + 3 * b * x * y| ≤ 14 * V * B ^ 3 := by
  calc
    |a * x ^ 3 + 3 * b * x * y| ≤ |a| * |x| ^ 3 + 3 * |b| * |x| * |y| := by
      have ht := abs_add_le (a * x ^ (3 : ℕ)) (3 * b * x * y)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht
      exact ht
    _ ≤ V * (2 * B) ^ 3 + 3 * V * (2 * B) * B ^ 2 := by gcongr
    _ = 14 * V * B ^ 3 := by ring

lemma bell₄_bound (V B a b c x y z : ℝ) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V)
    (hx : |x| ≤ 2 * B) (hy : |y| ≤ B ^ 2) (hz : |z| ≤ B ^ 3) :
    |a * x ^ 4 + 6 * b * x ^ 2 * y + 3 * c * y ^ 2 + 4 * c * x * z| ≤ 51 * V * B ^ 4 := by
  calc
    _ ≤ |a * x ^ 4| + |6 * b * x ^ 2 * y| + |3 * c * y ^ 2| + |4 * c * x * z| := by
      grw [abs_add_le, abs_add_le, abs_add_le]
    _ = |a| * |x| ^ 4 + 6 * |b| * |x| ^ 2 * |y| + 3 * |c| * |y| ^ 2 + 4 * |c| * |x| * |z| := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    _ ≤ V * (2 * B) ^ 4 + 6 * V * (2 * B) ^ 2 * B ^ 2 + 3 * V * (B ^ 2) ^ 2 + 4 * V * (2 * B) * B ^ 3 := by
      gcongr
    _ = 51 * V * B ^ 4 := by ring

lemma bell₅_bound (V B a b c d x y z w : ℝ) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V)
    (hx : |x| ≤ 2 * B) (hy : |y| ≤ B ^ 2) (hz : |z| ≤ B ^ 3) (hw : |w| ≤ B ^ 4) :
    |a * x ^ 5 + 10 * b * x ^ 3 * y + 15 * c * x * y ^ 2 + 10 * c * x ^ 2 * z +
      10 * d * y * z + 5 * d * x * w| ≤ 202 * V * B ^ 5 := by
  calc
    _ ≤ |a * x ^ 5| + |10 * b * x ^ 3 * y| + |15 * c * x * y ^ 2| +
        |10 * c * x ^ 2 * z| + |10 * d * y * z| + |5 * d * x * w| := by
      grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le, abs_add_le]
    _ = |a| * |x| ^ 5 + 10 * |b| * |x| ^ 3 * |y| + 15 * |c| * |x| * |y| ^ 2 +
        10 * |c| * |x| ^ 2 * |z| + 10 * |d| * |y| * |z| + 5 * |d| * |x| * |w| := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    _ ≤ V * (2 * B) ^ 5 + 10 * V * (2 * B) ^ 3 * B ^ 2 + 15 * V * (2 * B) * (B ^ 2) ^ 2 +
        10 * V * (2 * B) ^ 2 * B ^ 3 + 10 * V * B ^ 2 * B ^ 3 + 5 * V * (2 * B) * B ^ 4 := by
      gcongr
    _ = 202 * V * B ^ 5 := by ring

lemma forcingResponse_fixed_order (M V r : ℝ) (p j : ℕ) (w F : ℕ → ℝ)
    (hM : 1 ≤ M) (hV : 0 ≤ V) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hp : 2 ≤ p)
    (hMr : M * r ^ 2 ≤ 1 / 2) (hw : ∀ i, |w i| + 1 ≤ M)
    (hF : ∀ i, 1 ≤ i → i < j → |F i| ≤ 256 * V * (r ^ (j - i)) ^ p)
    (l : ℕ) (hl : l ≤ j) :
    |forcingResponse w F l| ≤ (512 * V * r ^ p) * (r ^ (j - l)) ^ p := by
  have hrp : r ^ p ≤ r ^ 2 := pow_le_pow_of_le_one hr hr₁ hp
  have hMp : M * r ^ p ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hrp (by linarith)).trans hMr
  have hA : 0 ≤ 512 * V * r ^ p := by positivity
  have hscale : (M * (512 * V * r ^ p) + 256 * V) * r ^ p ≤ 512 * V * r ^ p := by
    have h := mul_le_mul_of_nonneg_right hMp hA
    nlinarith only [h]
  by_cases hl₀ : l = 0
  · subst l
    simp only [forcingResponse, abs_zero]
    positivity
  · have hl₁ : 1 ≤ l := by omega
    have he : l - 1 + 1 = l := Nat.sub_add_cancel hl₁
    have hc := forcingResponse_bound M w F hM hw (l - 1)
    rw [he] at hc
    exact ((le_max_left _ _).trans hc).trans
      (forcingBudget_weighted_pow M (512 * V * r ^ p) (256 * V) r p F j
        (by linarith) hA hr hscale hF l hl₁ hl)

lemma fixed_order_coarse (V r : ℝ) (p : ℕ) (hV : 0 ≤ V) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hp : 2 ≤ p) (hsmall : 512 * V * r ^ 2 ≤ 1) : 512 * V * r ^ p ≤ 1 := by
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr₁ hp) (by positivity)).trans hsmall

lemma rescaling_ratio_bounds (k : ℝ) (hk : 0 ≤ k) :
    0 < growthBase k ^ (-goodExponent) ∧ growthBase k ^ (-goodExponent) ≤ 1 := by
  have hM := growthBase_ge_four k hk
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith) (by norm_num [goodExponent])⟩

def HigherControl (k : ℝ) : Prop :=
  growthBase k * (1 + 8 * Real.pi) * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ) ≤ 1 / 2 ∧
  512 * (derivativeMajorant * growthBase k) * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ) ≤ 1

lemma HigherControl.base_small {k : ℝ} (hc : HigherControl k) (hk : 0 ≤ k) :
    growthBase k * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ) ≤ 1 / 2 := by
  have hM := growthBase_ge_four k hk
  have hp : 0 ≤ 8 * Real.pi * (growthBase k * (growthBase k ^ (-goodExponent)) ^ (2 : ℕ)) := by positivity
  nlinarith only [hc.1, hp]

lemma eventually_scalar_rescaling_small (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in Filter.atTop, C * M * (M ^ (-goodExponent)) ^ (2 : ℕ) ≤ ε := by
  have ht : Filter.Tendsto (fun M : ℝ => C * M ^ (-(2 * goodExponent - 1)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < 2 * goodExponent - 1 by norm_num [goodExponent])).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds hε), Filter.eventually_gt_atTop (0 : ℝ)] with M hsmall hM
  have hid : C * M * (M ^ (-goodExponent)) ^ (2 : ℕ) = C * M ^ (-(2 * goodExponent - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    have hexp : -(2 * goodExponent - 1) = 1 + (-goodExponent) * (2 : ℝ) := by ring
    rw [hexp, Real.rpow_add hM, Real.rpow_one]
    ring_nf
  rw [hid]
  exact hsmall.le

lemma tendsto_growthBase : Filter.Tendsto growthBase Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun k : ℝ => (2 * Real.pi) * k) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
  exact Filter.tendsto_atTop_mono (fun k => by dsimp [growthBase]; linarith) h

lemma eventually_HigherControl : ∀ᶠ k : ℝ in Filter.atTop, HigherControl k := by
  have h₁ := tendsto_growthBase.eventually (eventually_scalar_rescaling_small
    (1 + 8 * Real.pi) (1 / 2) (by norm_num))
  have h₂ := tendsto_growthBase.eventually (eventually_scalar_rescaling_small
    (512 * derivativeMajorant) 1 zero_lt_one)
  filter_upwards [h₁, h₂] with k hk₁ hk₂
  constructor
  · convert hk₁ using 1; ring
  · convert hk₂ using 1; ring

theorem GoodIndex.rescaled_high_bounds {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    let r := growthBase k ^ (-goodExponent)
    let V := derivativeMajorant * growthBase k
    let L := |tSolution (orbitCoefficient k q₀ θ) j|
    ∀ l : ℕ, l ≤ j →
      |rescaledD₂ k q₀ θ L ξ l| ≤ (512 * V * r ^ 2) * (r ^ (j - l)) ^ 2 ∧
      |rescaledD₃ k q₀ θ L ξ l| ≤ (512 * V * r ^ 3) * (r ^ (j - l)) ^ 3 ∧
      |rescaledD₄ k q₀ θ L ξ l| ≤ (512 * V * r ^ 4) * (r ^ (j - l)) ^ 4 ∧
      |rescaledD₅ k q₀ θ L ξ l| ≤ (512 * V * r ^ 5) * (r ^ (j - l)) ^ 5 := by
  dsimp only
  let M := growthBase k
  let r := M ^ (-goodExponent)
  let V := derivativeMajorant * M
  let L := |tSolution (orbitCoefficient k q₀ θ) j|
  let w := orbitCoefficient k q₀ (θ + ξ / L)
  have hM : 1 ≤ M := by have := growthBase_ge_four k hk; dsimp [M]; linarith
  have hV : 0 ≤ V := mul_nonneg derivativeMajorant_pos.le (le_trans zero_le_one hM)
  have hr : 0 ≤ r := (rescaling_ratio_bounds k hk).1.le
  have hr₁ : r ≤ 1 := (rescaling_ratio_bounds k hk).2
  have hB (i : ℕ) : 0 ≤ r ^ (j - i) := pow_nonneg hr _
  have hfirst : ∀ i, i ≤ j → |rescaledD₁ k q₀ θ L ξ i| ≤ 2 * r ^ (j - i) := by
    intro i hi
    exact hg.rescaled_derivative hk (by linarith only [hc.1]) ξ hξ i hi
  have hresponse (p : ℕ) (hp : 2 ≤ p) (F : ℕ → ℝ)
      (hF : ∀ i, 1 ≤ i → i < j → |F i| ≤ 256 * V * (r ^ (j - i)) ^ p)
      (l : ℕ) (hl : l ≤ j) :
      |forcingResponse w F l| ≤ (512 * V * r ^ p) * (r ^ (j - l)) ^ p :=
    forcingResponse_fixed_order M V r p j w F hM hV hr hr₁ hp (hc.base_small hk)
      (fun _ => potential_bound k _ hk) hF l hl
  have hcoarse (p : ℕ) (hp : 2 ≤ p) (f : ℕ → ℝ)
      (hf : ∀ l, l ≤ j → |f l| ≤ (512 * V * r ^ p) * (r ^ (j - l)) ^ p)
      (l : ℕ) (hl : l ≤ j) : |f l| ≤ (r ^ (j - l)) ^ p := by
    have hc' := fixed_order_coarse V r p hV hr hr₁ hp hc.2
    exact (hf l hl).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc' (pow_nonneg (hB l) p))
  have h₂ : ∀ l, l ≤ j → |rescaledD₂ k q₀ θ L ξ l| ≤ (512 * V * r ^ 2) * (r ^ (j - l)) ^ 2 := by
    apply hresponse 2 (by norm_num)
    intro i _ hi
    have hp := uniform_phiSecond_bound k (rescaledOrbit k q₀ θ L ξ i) hk
    have hd := hfirst i hi.le
    change |phiSecond k (rescaledOrbit k q₀ θ L ξ i) * (rescaledD₁ k q₀ θ L ξ i) ^ 2| ≤ _
    rw [abs_mul, abs_pow]
    calc
      _ ≤ V * (2 * r ^ (j - i)) ^ 2 := by gcongr
      _ ≤ 256 * V * (r ^ (j - i)) ^ 2 := by nlinarith [mul_nonneg hV (sq_nonneg (r ^ (j - i)))]
  have hc₂ := hcoarse 2 (by norm_num) _ h₂
  have h₃ : ∀ l, l ≤ j → |rescaledD₃ k q₀ θ L ξ l| ≤ (512 * V * r ^ 3) * (r ^ (j - l)) ^ 3 := by
    apply hresponse 3 (by norm_num)
    intro i _ hi
    have h := bell₃_bound V (r ^ (j - i))
      (phiThird k (rescaledOrbit k q₀ θ L ξ i)) (phiSecond k (rescaledOrbit k q₀ θ L ξ i))
      (rescaledD₁ k q₀ θ L ξ i) (rescaledD₂ k q₀ θ L ξ i) hV (hB i)
      (uniform_phiThird_bound k _ hk) (uniform_phiSecond_bound k _ hk) (hfirst i hi.le) (hc₂ i hi.le)
    exact h.trans (by nlinarith [mul_nonneg hV (pow_nonneg (hB i) 3)])
  have hc₃ := hcoarse 3 (by norm_num) _ h₃
  have h₄ : ∀ l, l ≤ j → |rescaledD₄ k q₀ θ L ξ l| ≤ (512 * V * r ^ 4) * (r ^ (j - l)) ^ 4 := by
    apply hresponse 4 (by norm_num)
    intro i _ hi
    have h := bell₄_bound V (r ^ (j - i))
      (phiFourth k (rescaledOrbit k q₀ θ L ξ i)) (phiThird k (rescaledOrbit k q₀ θ L ξ i))
      (phiSecond k (rescaledOrbit k q₀ θ L ξ i))
      (rescaledD₁ k q₀ θ L ξ i) (rescaledD₂ k q₀ θ L ξ i) (rescaledD₃ k q₀ θ L ξ i) hV (hB i)
      (uniform_phiFourth_bound k _ hk) (uniform_phiThird_bound k _ hk) (uniform_phiSecond_bound k _ hk)
      (hfirst i hi.le) (hc₂ i hi.le) (hc₃ i hi.le)
    exact h.trans (by nlinarith [mul_nonneg hV (pow_nonneg (hB i) 4)])
  have hc₄ := hcoarse 4 (by norm_num) _ h₄
  have h₅ : ∀ l, l ≤ j → |rescaledD₅ k q₀ θ L ξ l| ≤ (512 * V * r ^ 5) * (r ^ (j - l)) ^ 5 := by
    apply hresponse 5 (by norm_num)
    intro i _ hi
    have h := bell₅_bound V (r ^ (j - i))
      (phiFifth k (rescaledOrbit k q₀ θ L ξ i)) (phiFourth k (rescaledOrbit k q₀ θ L ξ i))
      (phiThird k (rescaledOrbit k q₀ θ L ξ i)) (phiSecond k (rescaledOrbit k q₀ θ L ξ i))
      (rescaledD₁ k q₀ θ L ξ i) (rescaledD₂ k q₀ θ L ξ i) (rescaledD₃ k q₀ θ L ξ i)
      (rescaledD₄ k q₀ θ L ξ i) hV (hB i)
      (uniform_phiFifth_bound k _ hk) (uniform_phiFourth_bound k _ hk)
      (uniform_phiThird_bound k _ hk) (uniform_phiSecond_bound k _ hk)
      (hfirst i hi.le) (hc₂ i hi.le) (hc₃ i hi.le) (hc₄ i hi.le)
    exact h.trans (by nlinarith [mul_nonneg hV (pow_nonneg (hB i) 5)])
  intro l hl
  exact ⟨h₂ l hl, h₃ l hl, h₄ l hl, h₅ l hl⟩

lemma recurrence_pair_backward_step (M : ℝ) (v u : ℕ → ℝ)
    (hM : 1 ≤ M) (hv : ∀ i, |v i| + 1 ≤ M)
    (hu : ∀ n, u (n + 2) = v (n + 1) * u (n + 1) - u n) (n : ℕ) :
    max |u (n + 1)| |u n| ≤ M * max |u (n + 2)| |u (n + 1)| := by
  let N := max |u (n + 2)| |u (n + 1)|
  have hN : 0 ≤ N := (abs_nonneg _).trans (le_max_left _ _)
  have h₁ : |u (n + 1)| ≤ N := le_max_right _ _
  have h₂ : |u (n + 2)| ≤ N := le_max_left _ _
  have hNM : N ≤ M * N := by nlinarith only [mul_nonneg (sub_nonneg.mpr hM) hN]
  apply max_le (h₁.trans hNM)
  have he : u n = v (n + 1) * u (n + 1) - u (n + 2) := by linarith only [hu n]
  rw [he]
  calc
    _ ≤ |v (n + 1) * u (n + 1)| + |u (n + 2)| := abs_sub _ _
    _ = |v (n + 1)| * |u (n + 1)| + |u (n + 2)| := by rw [abs_mul]
    _ ≤ (|v (n + 1)| + 1) * N := by nlinarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg (v (n + 1))), h₂]
    _ ≤ M * N := mul_le_mul_of_nonneg_right (hv (n + 1)) hN

lemma recurrence_pair_backward (M : ℝ) (v u : ℕ → ℝ)
    (hM : 1 ≤ M) (hv : ∀ i, |v i| + 1 ≤ M)
    (hu : ∀ n, u (n + 2) = v (n + 1) * u (n + 1) - u n) (d n : ℕ) :
    max |u (n + 1)| |u n| ≤ M ^ d * max |u (n + d + 1)| |u (n + d)| := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_left (ih (n + 1)) (le_trans zero_le_one hM)
    calc
      _ ≤ M * max |u (n + 2)| |u (n + 1)| := recurrence_pair_backward_step M v u hM hv hu n
      _ ≤ M * (M ^ d * max |u (n + 1 + d + 1)| |u (n + 1 + d)|) := h
      _ = M ^ (d + 1) * max |u (n + (d + 1) + 1)| |u (n + (d + 1))| := by
        rw [pow_succ]
        have hn₁ : n + 1 + d + 1 = n + (d + 1) + 1 := by omega
        have hn₂ : n + 1 + d = n + (d + 1) := by omega
        rw [hn₁, hn₂]
        ring

lemma dirichletSolution_backward_bound (M : ℝ) (v : ℕ → ℝ) (j a : ℕ)
    (hM : 1 ≤ M) (hv : ∀ i, |v i| + 1 ≤ M) (hj : tSolution v j ≠ 0) (ha : a < j) :
    |dirichletSolution v j a| ≤ M ^ (j - a - 1) / |tSolution v j| := by
  have hj₁ : 1 ≤ j := by omega
  have he : j - 1 + 1 = j := Nat.sub_add_cancel hj₁
  have h := recurrence_pair_backward M v (dirichletSolution v j) hM hv
    (dirichletSolution_step v j) (j - a - 1) a
  have he₁ : a + (j - a - 1) + 1 = j := by omega
  have he₂ : a + (j - a - 1) = j - 1 := by omega
  rw [he₁, he₂, dirichletSolution_boundary v j hj, abs_zero] at h
  have hr := dirichletSolution_right v (j - 1) (by simpa only [he] using hj)
  rw [he] at hr
  rw [hr, abs_div, abs_one, max_eq_right (div_nonneg zero_le_one (abs_nonneg _))] at h
  exact (le_max_right _ _).trans (h.trans_eq (by simp only [div_eq_mul_inv, one_mul]))

lemma GoodIndex.varied_dirichlet_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (a : ℕ) (ha : a < j) :
    let L := |tSolution (orbitCoefficient k q₀ θ) j|
    let w := orbitCoefficient k q₀ (θ + ξ / L)
    L * |dirichletSolution w j a| ≤ 2 * growthBase k ^ (j - a - 1) := by
  dsimp only
  let L := |tSolution (orbitCoefficient k q₀ θ) j|
  let w := orbitCoefficient k q₀ (θ + ξ / L)
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hL : 0 < L := abs_pos.mpr (hg.t_ne_zero hM)
  have ht : L / 2 ≤ |tSolution w j| := hg.varied_t_lower hk hc.1 ξ hξ
  have hwpos : 0 < |tSolution w j| := lt_of_lt_of_le (by linarith) ht
  have h := dirichletSolution_backward_bound (growthBase k) w j a hM.le
    (fun _ => potential_bound k _ hk) (abs_pos.mp hwpos) ha
  have h' := (le_div_iff₀ hwpos).mp h
  have hm := mul_le_mul_of_nonneg_left ht (abs_nonneg (dirichletSolution w j a))
  nlinarith only [h', hm]

lemma GoodIndex.varied_green_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (a d : ℕ) (ha : a < j) (hd : d < j) :
    let L := |tSolution (orbitCoefficient k q₀ θ) j|
    let w := orbitCoefficient k q₀ (θ + ξ / L)
    |greenKernel w j a d| ≤ 4 * growthBase k ^ (j - max a d - 1) *
      (growthBase k ^ (-goodExponent)) ^ (j - min a d) := by
  dsimp only
  let M := growthBase k
  let r := M ^ (-goodExponent)
  let L := |tSolution (orbitCoefficient k q₀ θ) j|
  let w := orbitCoefficient k q₀ (θ + ξ / L)
  have hM : 1 < M := by have := growthBase_ge_four k hk; dsimp [M]; linarith
  have hL : 0 < L := abs_pos.mpr (hg.t_ne_zero hM)
  have ht := hg.rescaled_derivative hk (by linarith only [hc.1]) ξ hξ (min a d) (by omega)
  have hu : L * |dirichletSolution w j (max a d)| ≤ 2 * M ^ (j - max a d - 1) :=
    hg.varied_dirichlet_bound hk hc ξ hξ (max a d) (max_lt ha hd)
  change |tSolution w (min a d) / L| ≤ 2 * r ^ (j - min a d) at ht
  rw [abs_div, abs_of_pos hL] at ht
  have htp := (div_le_iff₀ hL).mp ht
  have hs := mul_le_mul_of_nonneg_right htp (abs_nonneg (dirichletSolution w j (max a d)))
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * r ^ (j - min a d) by
    have hr := (rescaling_ratio_bounds k hk).1; positivity)
  unfold greenKernel
  rw [abs_mul]
  nlinarith only [hs, hu']

section InverseChains
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

lemma hasDerivAt_ringInverse_comp {f : ℝ → R} {f' : R} {x : ℝ}
    (hf : HasDerivAt f f' x) (hu : IsUnit (f x)) :
    HasDerivAt (fun y => Ring.inverse (f y))
      (-(Ring.inverse (f x) * f' * Ring.inverse (f x))) x := by
  obtain ⟨u, hu⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  convert! hi.comp_hasDerivAt x hf using 1
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, ← hu, Ring.inverse_unit]

def inverseJet₁ (G B₁ : R) : R := -(G * B₁ * G)
def inverseJet₂ (G B₁ B₂ : R) : R :=
  2 * G * B₁ * G * B₁ * G - G * B₂ * G

def inverseJet₃ (G B₁ B₂ B₃ : R) : R :=
  -(6 * G * B₁ * G * B₁ * G * B₁ * G) +
  3 * G * B₂ * G * B₁ * G + 3 * G * B₁ * G * B₂ * G - G * B₃ * G

def inverseJet₄ (G B₁ B₂ B₃ B₄ : R) : R :=
  24 * G * B₁ * G * B₁ * G * B₁ * G * B₁ * G -
  12 * G * B₂ * G * B₁ * G * B₁ * G -
  12 * G * B₁ * G * B₂ * G * B₁ * G -
  12 * G * B₁ * G * B₁ * G * B₂ * G +
  6 * G * B₂ * G * B₂ * G + 4 * G * B₃ * G * B₁ * G +
  4 * G * B₁ * G * B₃ * G - G * B₄ * G

omit [HasSummableGeomSeries R] in
lemma hasDerivAt_inverseJet₁ {G B₁ B₂ : ℝ → R} {x : ℝ}
    (hG : HasDerivAt G (inverseJet₁ (G x) (B₁ x)) x)
    (hB : HasDerivAt B₁ (B₂ x) x) :
    HasDerivAt (fun y => inverseJet₁ (G y) (B₁ y))
      (inverseJet₂ (G x) (B₁ x) (B₂ x)) x := by
  convert! ((hG.mul hB).mul hG).neg using 1
  simp only [inverseJet₁, inverseJet₂, Pi.mul_apply]
  noncomm_ring

omit [HasSummableGeomSeries R] in
lemma hasDerivAt_inverseJet₂ {G B₁ B₂ B₃ : ℝ → R} {x : ℝ}
    (hG : HasDerivAt G (inverseJet₁ (G x) (B₁ x)) x)
    (hB₁ : HasDerivAt B₁ (B₂ x) x) (hB₂ : HasDerivAt B₂ (B₃ x) x) :
    HasDerivAt (fun y => inverseJet₂ (G y) (B₁ y) (B₂ y))
      (inverseJet₃ (G x) (B₁ x) (B₂ x) (B₃ x)) x := by
  convert! (((((hasDerivAt_const x (2 : R)).mul hG).mul hB₁).mul hG).mul hB₁).mul hG |>.sub
    ((hG.mul hB₂).mul hG) using 1
  simp only [inverseJet₁, inverseJet₃, Pi.mul_apply]
  noncomm_ring

omit [HasSummableGeomSeries R] in
lemma hasDerivAt_inverseJet₃ {G B₁ B₂ B₃ B₄ : ℝ → R} {x : ℝ}
    (hG : HasDerivAt G (inverseJet₁ (G x) (B₁ x)) x)
    (hB₁ : HasDerivAt B₁ (B₂ x) x) (hB₂ : HasDerivAt B₂ (B₃ x) x)
    (hB₃ : HasDerivAt B₃ (B₄ x) x) :
    HasDerivAt (fun y => inverseJet₃ (G y) (B₁ y) (B₂ y) (B₃ y))
      (inverseJet₄ (G x) (B₁ x) (B₂ x) (B₃ x) (B₄ x)) x := by
  have h₁ := (((((((hasDerivAt_const x (6 : R)).mul hG).mul hB₁).mul hG).mul hB₁).mul hG).mul hB₁).mul hG
  have h₂ := (((((hasDerivAt_const x (3 : R)).mul hG).mul hB₂).mul hG).mul hB₁).mul hG
  have h₃ := (((((hasDerivAt_const x (3 : R)).mul hG).mul hB₁).mul hG).mul hB₂).mul hG
  have h₄ := (hG.mul hB₃).mul hG
  convert! ((h₁.neg.add h₂).add h₃).sub h₄ using 1
  simp only [inverseJet₁, inverseJet₄, Pi.mul_apply]
  noncomm_ring
end InverseChains

lemma path_variation_lower (d : ℕ → ℝ) (n r : ℕ) (hr : r ≤ n) :
    d 0 + d n - 2 * d r ≤ ∑ i ∈ Finset.range n, |d (i + 1) - d i| := by
  induction n generalizing r with
  | zero =>
    have hre : r = 0 := by omega
    subst r
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hrn : r ≤ n
    · have h := ih r hrn
      have h' := le_abs_self (d (n + 1) - d n)
      linarith
    · have hre : r = n + 1 := by omega
      subst r
      have h := ih n le_rfl
      have h' := neg_le_abs (d (n + 1) - d n)
      linarith

lemma path_max_sum_bound (d : ℕ → ℝ) (n : ℕ) (hd : ∀ i ≤ n, 0 ≤ d i) :
    ∑ i ∈ Finset.range n, max (d i) (d (i + 1)) ≤
      2 * ∑ i ∈ Finset.range (n + 1), d i := by
  have h : ∑ i ∈ Finset.range n, max (d i) (d (i + 1)) ≤
      ∑ i ∈ Finset.range n, (d i + d (i + 1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    exact max_le (by linarith only [hd (i + 1) (by omega)])
      (by linarith only [hd i (by omega)])
  rw [Finset.sum_add_distrib] at h
  have h₁ := Finset.sum_range_succ d n
  have h₂ := Finset.sum_range_succ' d n
  linarith only [h, h₁, h₂, hd 0 (Nat.zero_le n), hd n le_rfl]

lemma inverse_chain_exponent (n : ℕ) (d p : ℕ → ℝ)
    (hd : ∀ i ≤ n, 0 ≤ d i) (hp : ∀ i ≤ n, 1 ≤ p i)
    (hs : ∑ i ∈ Finset.range (n + 1), p i = 4) :
    -1 + d 0 + d n +
      (∑ i ∈ Finset.range n, (min (d i) (d (i + 1)) -
        (99 / 100 : ℝ) * max (d i) (d (i + 1)))) -
      (99 / 100 : ℝ) * (∑ i ∈ Finset.range (n + 1), p i * d i) ≤
    -1 - (47 / 100 : ℝ) * (∑ i ∈ Finset.range (n + 1), p i * d i) := by
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1)) d
    (Finset.nonempty_range_iff.mpr (by omega))
  have hrn : r ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hr
  have hv := path_variation_lower d n r hrn
  have hm := path_max_sum_bound d n hd
  have hdw : (∑ i ∈ Finset.range (n + 1), d i) ≤
      ∑ i ∈ Finset.range (n + 1), p i * d i := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hp i hi')) (hd i hi')]
  have hrw : 4 * d r ≤ ∑ i ∈ Finset.range (n + 1), p i * d i := by
    calc
      _ = ∑ i ∈ Finset.range (n + 1), p i * d r := by rw [← Finset.sum_mul, hs]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hmin i hi)
        (le_trans zero_le_one (hp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))))
  have he : (∑ i ∈ Finset.range n, (min (d i) (d (i + 1)) -
      (99 / 100 : ℝ) * max (d i) (d (i + 1)))) =
      -(∑ i ∈ Finset.range n, |d (i + 1) - d i|) +
        (1 / 100 : ℝ) * (∑ i ∈ Finset.range n, max (d i) (d (i + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (d i) (d (i + 1)) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [he]
  linarith only [hv, hm, hdw, hrw]

noncomputable def dirichletMatrix (v : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => (if a = b then v (a.val + 1) else 0) -
    (if a.val = b.val + 1 then 1 else 0) - (if b.val = a.val + 1 then 1 else 0)

noncomputable def greenMatrix (v : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => greenKernel v (n + 1) (a.val + 1) (b.val + 1)

lemma sum_fin_predecessor {n : ℕ} (f : ℕ → ℝ) (hf : f 0 = 0) (a : Fin n) :
    (∑ i : Fin n, if a.val = i.val + 1 then f (i.val + 1) else 0) = f a.val := by
  by_cases ha : a.val = 0
  · simp [ha, hf]
  · let b : Fin n := ⟨a.val - 1, by omega⟩
    have hb : b.val + 1 = a.val := by dsimp [b]; omega
    rw [Finset.sum_eq_single b]
    · simp [hb]
    · intro i _ hi
      have hne : a.val ≠ i.val + 1 := by
        intro he
        apply hi
        apply Fin.ext
        dsimp [b]
        omega
      simp [hne]
    · simp

lemma sum_fin_successor {n : ℕ} (f : ℕ → ℝ) (hf : f (n + 1) = 0) (a : Fin n) :
    (∑ i : Fin n, if i.val = a.val + 1 then f (i.val + 1) else 0) = f (a.val + 2) := by
  by_cases ha : a.val + 1 < n
  · let b : Fin n := ⟨a.val + 1, ha⟩
    rw [Finset.sum_eq_single b]
    · simp [b, Nat.add_assoc]
    · intro i _ hi
      have hne : i.val ≠ a.val + 1 := by
        intro he
        exact hi (Fin.ext he)
      simp [hne]
    · simp
  · have he : a.val + 1 = n := by omega
    have he' : a.val + 2 = n + 1 := by omega
    rw [he', hf]
    apply Finset.sum_eq_zero
    intro i _
    have hne : i.val ≠ a.val + 1 := by omega
    simp [hne]

theorem dirichletMatrix_mul_greenMatrix (v : ℕ → ℝ) (n : ℕ)
    (ht : tSolution v (n + 1) ≠ 0) :
    dirichletMatrix v n * greenMatrix v n = 1 := by
  ext a b
  simp only [Matrix.mul_apply, dirichletMatrix, sub_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, greenMatrix]
  rw [sum_fin_predecessor (fun i => greenKernel v (n + 1) i (b.val + 1))
    (greenKernel_zero v (n + 1) (b.val + 1)) a]
  rw [sum_fin_successor (fun i => greenKernel v (n + 1) i (b.val + 1))
    (greenKernel_boundary v (n + 1) (b.val + 1) ht (by omega)) a]
  rw [greenKernel_jump, Matrix.one_apply]
  simp only [Nat.add_right_cancel_iff, Fin.val_inj]

lemma dirichletMatrix_isUnit (v : ℕ → ℝ) (n : ℕ) (ht : tSolution v (n + 1) ≠ 0) :
    IsUnit (dirichletMatrix v n) := by
  exact isUnit_iff_exists_inv.mpr ⟨greenMatrix v n, dirichletMatrix_mul_greenMatrix v n ht⟩

theorem dirichletMatrix_inverse (v : ℕ → ℝ) (n : ℕ) (ht : tSolution v (n + 1) ≠ 0) :
    Ring.inverse (dirichletMatrix v n) = greenMatrix v n := by
  rw [← Matrix.nonsing_inv_eq_ringInverse]
  exact Matrix.inv_eq_right_inv (dirichletMatrix_mul_greenMatrix v n ht)

end StandardMapEntropy

end OAI
