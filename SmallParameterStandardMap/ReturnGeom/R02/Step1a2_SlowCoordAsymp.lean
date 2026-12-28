module

public import SmallParameterStandardMap.ReturnGeom.R02.Step1a1_SlowCoordContraction

@[expose] public section

/-!
# `R02` Stage 1a2: Slow-Coordinate Symmetries, Identities, Asymptotics & Saddle Match (`R02` Sec 2)

Proves all exact symmetries (`ξSlow`, `φSlow`, `NSlow`, `LSlow`), the fundamental difference
identity `φ(q + ω) + φ(q - ω) - 2 φ(q) = K sin(φ(q)) - N(q)`, uniform asymptotic bounds
`ξ(q) = -(K/3) sin q + (K²/9) sin q cos q + O(K³)`, `N(q) = (K³/24) sin(3 q) + O(K⁴)`,
Cauchy derivative bounds on shrunken strips, and exact identification `(φSlow K ω).re = pSaddle K`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric
open scoped Topology BigOperators
open SmallParameterStandardMap.KAM

/-! ## 1. Exact symmetries and algebraic identities -/

lemma ξVec_add_omega {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ξVec K (q + (ω : ℂ)) = fun r => ξVec K q (r + 1) := by
  obtain ⟨hv, hfix⟩ := ξVec_spec hq hK
  have hq' : |(q + (ω : ℂ)).im| ≤ ρ := by simpa using hq
  let w : Fin 3 → ℂ := fun r => ξVec K q (r + 1)
  have hw : w ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right] at hv ⊢
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro r; exact (norm_le_pi_norm (ξVec K q) (r + 1)).trans hv
  have hsin_shift : ∀ r : Fin 3,
      Complex.sin (q + (ω : ℂ) + (r.val : ℂ) * (ω : ℂ) + w r) =
        Complex.sin (q + ((r + 1).val : ℂ) * (ω : ℂ) + ξVec K q (r + 1)) := by
    intro r; fin_cases r
    · change Complex.sin (q + (ω : ℂ) + ((0 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 1) =
        Complex.sin (q + ((1 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 1)
      congr 1; push_cast; ring
    · change Complex.sin (q + (ω : ℂ) + ((1 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 2) =
        Complex.sin (q + ((2 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 2)
      congr 1; push_cast; ring
    · change Complex.sin (q + (ω : ℂ) + ((2 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 0) =
        Complex.sin (q + ((0 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 0)
      have harg : q + (ω : ℂ) + ((2 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 0 =
          (q + ((0 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 0) + 2 * (Real.pi : ℂ) := by
        unfold ω; push_cast; ring
      rw [harg, Complex.sin_add_two_pi]
  have hsum_shift : (∑ l : Fin 3, Complex.sin (q + (ω : ℂ) + (l.val : ℂ) * (ω : ℂ) + w l)) =
      ∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + ξVec K q l) := by
    simp_rw [hsin_shift]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3))
      (fun l => Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + ξVec K q l))
  have hw_fix : tripleMap K (q + (ω : ℂ)) w = w := by
    funext r; unfold tripleMap
    rw [hsin_shift r, hsum_shift]
    exact congrFun hfix (r + 1)
  exact (ξVec_unique hq' hK hw hw_fix).symm

lemma ξVec_eq_ξSlow {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) (r : Fin 3) :
    ξVec K q r = ξSlow K (q + (r.val : ℂ) * (ω : ℂ)) := by
  have h1 := ξVec_add_omega hq hK
  have hq1 : |(q + (ω : ℂ)).im| ≤ ρ := by simpa using hq
  have h2 := ξVec_add_omega hq1 hK
  fin_cases r
  · simp [ξSlow]
  · change ξVec K q 1 = ξSlow K (q + ((1 : ℕ) : ℂ) * (ω : ℂ))
    rw [Nat.cast_one, one_mul]; exact (congrFun h1 0).symm
  · change ξVec K q 2 = ξSlow K (q + ((2 : ℕ) : ℂ) * (ω : ℂ))
    rw [show q + ((2 : ℕ) : ℂ) * (ω : ℂ) = q + (ω : ℂ) + (ω : ℂ) by push_cast; ring]
    exact ((congrFun h2 0).trans (congrFun h1 1)).symm

lemma ξVec_add_two_pi {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ξVec K (q + 2 * (Real.pi : ℂ)) = ξVec K q := by
  obtain ⟨hv, hfix⟩ := ξVec_spec hq hK
  have hq' : |(q + 2 * (Real.pi : ℂ)).im| ≤ ρ := by simpa using hq
  have hfix' : tripleMap K (q + 2 * (Real.pi : ℂ)) (ξVec K q) = ξVec K q := by
    funext r; unfold tripleMap
    have hs : ∀ l : Fin 3, Complex.sin (q + 2 * (Real.pi : ℂ) + (l.val : ℂ) * (ω : ℂ) + ξVec K q l) =
        Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + ξVec K q l) := fun l => by
      rw [show q + 2 * (Real.pi : ℂ) + (l.val : ℂ) * (ω : ℂ) + ξVec K q l =
          (q + (l.val : ℂ) * (ω : ℂ) + ξVec K q l) + 2 * (Real.pi : ℂ) by ring,
        Complex.sin_add_two_pi]
    simp_rw [hs]; exact congrFun hfix r
  exact (ξVec_unique hq' hK hv hfix').symm

lemma ξSlow_add_two_pi {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ξSlow K (q + 2 * (Real.pi : ℂ)) = ξSlow K q :=
  congrFun (ξVec_add_two_pi hq hK) 0

lemma φSlow_add_two_pi {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    φSlow K (q + 2 * (Real.pi : ℂ)) = φSlow K q + 2 * (Real.pi : ℂ) := by
  unfold φSlow; rw [ξSlow_add_two_pi hq hK]; ring

lemma ξVec_neg {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ξVec K (-q) = fun r => -ξVec K q (-r) := by
  obtain ⟨hv, hfix⟩ := ξVec_spec hq hK
  have hq' : |(-q).im| ≤ ρ := by simpa using hq
  let w : Fin 3 → ℂ := fun r => -ξVec K q (-r)
  have hw : w ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right] at hv ⊢
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro r; dsimp [w]; rw [norm_neg]; exact (norm_le_pi_norm (ξVec K q) (-r)).trans hv
  have hsin_neg : ∀ r : Fin 3,
      Complex.sin (-q + (r.val : ℂ) * (ω : ℂ) + w r) =
        -Complex.sin (q + ((-r).val : ℂ) * (ω : ℂ) + ξVec K q (-r)) := by
    intro r; fin_cases r
    · change Complex.sin (-q + ((0 : ℕ) : ℂ) * (ω : ℂ) + -ξVec K q 0) =
        -Complex.sin (q + ((0 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 0)
      rw [show -q + ((0 : ℕ) : ℂ) * (ω : ℂ) + -ξVec K q 0 =
          -(q + ((0 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 0) by push_cast; ring, Complex.sin_neg]
    · change Complex.sin (-q + ((1 : ℕ) : ℂ) * (ω : ℂ) + -ξVec K q 2) =
        -Complex.sin (q + ((2 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 2)
      have harg : -q + ((1 : ℕ) : ℂ) * (ω : ℂ) + -ξVec K q 2 =
          -(q + ((2 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 2) + 2 * (Real.pi : ℂ) := by
        unfold ω; push_cast; ring
      rw [harg, Complex.sin_add_two_pi, Complex.sin_neg]
    · change Complex.sin (-q + ((2 : ℕ) : ℂ) * (ω : ℂ) + -ξVec K q 1) =
        -Complex.sin (q + ((1 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 1)
      have harg : -q + ((2 : ℕ) : ℂ) * (ω : ℂ) + -ξVec K q 1 =
          -(q + ((1 : ℕ) : ℂ) * (ω : ℂ) + ξVec K q 1) + 2 * (Real.pi : ℂ) := by
        unfold ω; push_cast; ring
      rw [harg, Complex.sin_add_two_pi, Complex.sin_neg]
  have hsum_neg : (∑ l : Fin 3, Complex.sin (-q + (l.val : ℂ) * (ω : ℂ) + w l)) =
      -∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + ξVec K q l) := by
    simp_rw [hsin_neg, Finset.sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp (Equiv.neg (Fin 3))
      (fun l => Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + ξVec K q l))
  have hw_fix : tripleMap K (-q) w = w := by
    funext r; unfold tripleMap
    rw [hsin_neg r, hsum_neg]
    have h0 := congrFun hfix (-r)
    unfold tripleMap at h0
    dsimp [w]; linear_combination -h0
  exact (ξVec_unique hq' hK hw hw_fix).symm

lemma ξSlow_neg {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ξSlow K (-q) = -ξSlow K q := by
  simpa [ξSlow] using congrFun (ξVec_neg hq hK) 0

lemma φSlow_neg {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    φSlow K (-q) = -φSlow K q := by
  unfold φSlow; rw [ξSlow_neg hq hK]; ring

lemma ξSlow_zero {K : ℝ} (hK : |K| ≤ kMaxSlow 0) : ξSlow K 0 = 0 := by
  have h := ξSlow_neg (ρ := 0) (q := 0) (by simp) hK
  simp only [neg_zero] at h; linear_combination h / 2

lemma φSlow_zero {K : ℝ} (hK : |K| ≤ kMaxSlow 0) : φSlow K 0 = 0 := by
  unfold φSlow; rw [ξSlow_zero hK, zero_add]

lemma ξVec_real_im {K : ℝ} {x : ℝ} (hK : |K| ≤ kMaxSlow 0) :
    ∀ r : Fin 3, (ξVec K (x : ℂ) r).im = 0 := by
  have hx : |(x : ℂ).im| ≤ 0 := by simp
  obtain ⟨hv, hfix⟩ := ξVec_spec hx hK
  let w : Fin 3 → ℂ := fun r => star (ξVec K (x : ℂ) r)
  have hw : w ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right] at hv ⊢
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro r; dsimp [w]; rw [Complex.norm_conj]; exact (norm_le_pi_norm (ξVec K (x : ℂ)) r).trans hv
  have hw_fix : tripleMap K (x : ℂ) w = w := by
    funext r; unfold tripleMap; dsimp [w]
    have h0 := congrArg (starRingEnd ℂ) (congrFun hfix r)
    unfold tripleMap at h0
    simp only [map_mul, map_neg, map_div₀, map_sub, map_sum, Complex.conj_ofReal,
      map_ofNat, map_one, ← Complex.sin_conj, map_add, map_natCast] at h0
    exact h0
  have heq := ξVec_unique hx hK hw hw_fix
  intro r
  exact Complex.conj_eq_iff_im.mp (congrFun heq r)

lemma ξSlow_real_im {K : ℝ} {x : ℝ} (hK : |K| ≤ kMaxSlow 0) : (ξSlow K (x : ℂ)).im = 0 :=
  ξVec_real_im hK 0

lemma φSlow_real_im {K : ℝ} {x : ℝ} (hK : |K| ≤ kMaxSlow 0) : (φSlow K (x : ℂ)).im = 0 := by
  unfold φSlow; simp [ξSlow_real_im hK]

lemma NSlow_real_im {K : ℝ} {x : ℝ} (hK : |K| ≤ kMaxSlow 0) : (NSlow K (x : ℂ)).im = 0 := by
  unfold NSlow
  have h1 : ∀ l : Fin 3, (Complex.sin (φSlow K ((x : ℂ) + (l.val : ℂ) * (ω : ℂ)))).im = 0 := fun l => by
    have harg : (x : ℂ) + (l.val : ℂ) * (ω : ℂ) = ((x + l.val * ω : ℝ) : ℂ) := by push_cast; rfl
    rw [harg]
    have hre : φSlow K ((x + l.val * ω : ℝ) : ℂ) = ((φSlow K ((x + l.val * ω : ℝ) : ℂ)).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (φSlow_real_im hK))).symm
    rw [hre, ← Complex.ofReal_sin]; simp
  have hsum : (∑ l : Fin 3, Complex.sin (φSlow K ((x : ℂ) + (l.val : ℂ) * (ω : ℂ)))).im = 0 := by
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun l _ => h1 l
  have hK_im : ((K / 3 : ℂ)).im = 0 := by simp
  rw [Complex.mul_im, hsum, hK_im]; ring

lemma LSlow_real_im {K : ℝ} {x : ℝ} (hK : |K| ≤ kMaxSlow 0) : (LSlow K (x : ℂ)).im = 0 := by
  unfold LSlow
  have harg : (x : ℂ) - (ω : ℂ) = ((x - ω : ℝ) : ℂ) := by push_cast; rfl
  simp only [Complex.sub_im, harg, φSlow_real_im hK,
    show (NSlow K (x : ℂ) / 2).im = (NSlow K (x : ℂ)).im / 2 by simp, NSlow_real_im hK]
  ring

lemma ξSlow_triple_sum {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ξSlow K q + ξSlow K (q + (ω : ℂ)) + ξSlow K (q - (ω : ℂ)) = 0 := by
  obtain ⟨_, hfix⟩ := ξVec_spec hq hK
  have hsum : ∑ r : Fin 3, ξVec K q r = 0 := by rw [← hfix]; exact tripleMap_sum_zero K q _
  rw [Fin.sum_univ_three] at hsum
  simp_rw [ξVec_eq_ξSlow hq hK] at hsum
  have h2 : ξSlow K (q + ((2 : ℕ) : ℂ) * (ω : ℂ)) = ξSlow K (q - (ω : ℂ)) := by
    have hq' : |(q - (ω : ℂ)).im| ≤ ρ := by simpa using hq
    have heq : q + ((2 : ℕ) : ℂ) * (ω : ℂ) = (q - (ω : ℂ)) + 2 * (Real.pi : ℂ) := by
      unfold ω; push_cast; ring
    rw [heq, ξSlow_add_two_pi hq' hK]
  simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_one, Nat.cast_one,
    one_mul, Fin.val_two, h2] using hsum

lemma φSlow_second_diff {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    φSlow K (q + (ω : ℂ)) + φSlow K (q - (ω : ℂ)) - 2 * φSlow K q =
      (K : ℂ) * Complex.sin (φSlow K q) - NSlow K q := by
  obtain ⟨_, hfix⟩ := ξVec_spec hq hK
  have h0 := congrFun hfix 0
  unfold tripleMap at h0
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at h0
  have harg : ∀ l : Fin 3, q + (l.val : ℂ) * (ω : ℂ) + ξVec K q l =
      φSlow K (q + (l.val : ℂ) * (ω : ℂ)) := fun l => by
    rw [ξVec_eq_ξSlow hq hK l]; rfl
  simp_rw [harg] at h0
  have h0s : q + ξVec K q 0 = φSlow K q := rfl
  rw [h0s] at h0
  have h0' : (3 : ℂ) * ξSlow K q = -(K : ℂ) * Complex.sin (φSlow K q) + NSlow K q := by
    unfold ξSlow NSlow; linear_combination 3 * h0.symm
  have htri := ξSlow_triple_sum hq hK
  change (q + (ω : ℂ) + ξSlow K (q + (ω : ℂ))) + (q - (ω : ℂ) + ξSlow K (q - (ω : ℂ))) -
    2 * (q + ξSlow K q) = (K : ℂ) * Complex.sin (φSlow K q) - NSlow K q
  linear_combination htri - h0'

lemma LSlow_eq_symm {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    LSlow K q = (φSlow K (q + (ω : ℂ)) - φSlow K (q - (ω : ℂ)) - (K : ℂ) * Complex.sin (φSlow K q)) / 2 := by
  have h2 := φSlow_second_diff hq hK
  unfold LSlow; linear_combination -h2 / 2

lemma NSlow_add_omega {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    NSlow K (q + (ω : ℂ)) = NSlow K q := by
  unfold NSlow; congr 1
  have hshift : ∀ l : Fin 3,
      Complex.sin (φSlow K (q + (ω : ℂ) + (l.val : ℂ) * (ω : ℂ))) =
        Complex.sin (φSlow K (q + ((l + 1).val : ℂ) * (ω : ℂ))) := by
    intro l; fin_cases l
    · change Complex.sin (φSlow K (q + (ω : ℂ) + ((0 : ℕ) : ℂ) * (ω : ℂ))) =
        Complex.sin (φSlow K (q + ((1 : ℕ) : ℂ) * (ω : ℂ)))
      congr 2; push_cast; ring
    · change Complex.sin (φSlow K (q + (ω : ℂ) + ((1 : ℕ) : ℂ) * (ω : ℂ))) =
        Complex.sin (φSlow K (q + ((2 : ℕ) : ℂ) * (ω : ℂ)))
      congr 2; push_cast; ring
    · change Complex.sin (φSlow K (q + (ω : ℂ) + ((2 : ℕ) : ℂ) * (ω : ℂ))) =
        Complex.sin (φSlow K (q + ((0 : ℕ) : ℂ) * (ω : ℂ)))
      have harg : q + (ω : ℂ) + ((2 : ℕ) : ℂ) * (ω : ℂ) =
          (q + ((0 : ℕ) : ℂ) * (ω : ℂ)) + 2 * (Real.pi : ℂ) := by unfold ω; push_cast; ring
      have hq0 : |(q + ((0 : ℕ) : ℂ) * (ω : ℂ)).im| ≤ ρ := by simpa using hq
      rw [harg, φSlow_add_two_pi hq0 hK, Complex.sin_add_two_pi]
  simp_rw [hshift]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3))
    (fun l => Complex.sin (φSlow K (q + (l.val : ℂ) * (ω : ℂ))))

lemma NSlow_neg {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    NSlow K (-q) = -NSlow K q := by
  unfold NSlow
  have hneg : ∀ l : Fin 3,
      Complex.sin (φSlow K (-q + (l.val : ℂ) * (ω : ℂ))) =
        -Complex.sin (φSlow K (q + ((-l).val : ℂ) * (ω : ℂ))) := by
    intro l; fin_cases l
    · change Complex.sin (φSlow K (-q + ((0 : ℕ) : ℂ) * (ω : ℂ))) =
        -Complex.sin (φSlow K (q + ((0 : ℕ) : ℂ) * (ω : ℂ)))
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [φSlow_neg hq hK, Complex.sin_neg]
    · change Complex.sin (φSlow K (-q + ((1 : ℕ) : ℂ) * (ω : ℂ))) =
        -Complex.sin (φSlow K (q + ((2 : ℕ) : ℂ) * (ω : ℂ)))
      have harg : -q + ((1 : ℕ) : ℂ) * (ω : ℂ) = -(q + ((2 : ℕ) : ℂ) * (ω : ℂ)) + 2 * (Real.pi : ℂ) := by
        unfold ω; push_cast; ring
      have hq2 : |(q + ((2 : ℕ) : ℂ) * (ω : ℂ)).im| ≤ ρ := by simpa using hq
      have hq2n : |(-(q + ((2 : ℕ) : ℂ) * (ω : ℂ))).im| ≤ ρ := by simpa using hq
      rw [harg, φSlow_add_two_pi hq2n hK, Complex.sin_add_two_pi, φSlow_neg hq2 hK, Complex.sin_neg]
    · change Complex.sin (φSlow K (-q + ((2 : ℕ) : ℂ) * (ω : ℂ))) =
        -Complex.sin (φSlow K (q + ((1 : ℕ) : ℂ) * (ω : ℂ)))
      have harg : -q + ((2 : ℕ) : ℂ) * (ω : ℂ) = -(q + ((1 : ℕ) : ℂ) * (ω : ℂ)) + 2 * (Real.pi : ℂ) := by
        unfold ω; push_cast; ring
      have hq1 : |(q + ((1 : ℕ) : ℂ) * (ω : ℂ)).im| ≤ ρ := by simpa using hq
      have hq1n : |(-(q + ((1 : ℕ) : ℂ) * (ω : ℂ))).im| ≤ ρ := by simpa using hq
      rw [harg, φSlow_add_two_pi hq1n hK, Complex.sin_add_two_pi, φSlow_neg hq1 hK, Complex.sin_neg]
  simp_rw [hneg, Finset.sum_neg_distrib, mul_neg]
  congr 2
  exact Equiv.sum_comp (Equiv.neg (Fin 3))
    (fun l => Complex.sin (φSlow K (q + (l.val : ℂ) * (ω : ℂ))))

lemma NSlow_zero {K : ℝ} (hK : |K| ≤ kMaxSlow 0) : NSlow K 0 = 0 := by
  have h := NSlow_neg (ρ := 0) (q := 0) (by simp) hK
  simp only [neg_zero] at h; linear_combination h / 2

lemma LSlow_neg {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    LSlow K (-q) = LSlow K q + (K : ℂ) * Complex.sin (φSlow K q) := by
  have hq' : |(-q).im| ≤ ρ := by simpa using hq
  have hqp : |(q + (ω : ℂ)).im| ≤ ρ := by simpa using hq
  have hqm : |(q - (ω : ℂ)).im| ≤ ρ := by simpa using hq
  rw [LSlow_eq_symm hq' hK, LSlow_eq_symm hq hK,
    show -q + (ω : ℂ) = -(q - (ω : ℂ)) by ring,
    show -q - (ω : ℂ) = -(q + (ω : ℂ)) by ring,
    φSlow_neg hqm hK, φSlow_neg hqp hK, φSlow_neg hq hK, Complex.sin_neg]
  ring

lemma LSlow_add_two_pi {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    LSlow K (q + 2 * (Real.pi : ℂ)) = LSlow K q := by
  have hqp : |(q + (ω : ℂ)).im| ≤ ρ := by simpa using hq
  have hqm : |(q - (ω : ℂ)).im| ≤ ρ := by simpa using hq
  have hq2 : |(q + 2 * (Real.pi : ℂ)).im| ≤ ρ := by simpa using hq
  rw [LSlow_eq_symm hq2 hK, LSlow_eq_symm hq hK,
    show q + 2 * (Real.pi : ℂ) + (ω : ℂ) = (q + (ω : ℂ)) + 2 * (Real.pi : ℂ) by ring,
    show q + 2 * (Real.pi : ℂ) - (ω : ℂ) = (q - (ω : ℂ)) + 2 * (Real.pi : ℂ) by ring,
    φSlow_add_two_pi hqp hK, φSlow_add_two_pi hqm hK, φSlow_add_two_pi hq hK,
    Complex.sin_add_two_pi]
  ring

/-! ## 2. Uniform asymptotic expansions, Cauchy derivative bounds & `pSaddle K` -/

lemma norm_ξVec_le {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ‖ξVec K q‖ ≤ (8 / 9 : ℝ) * Real.exp ρ * |K| := by
  have h0 := ξVec_dist_le_of_residual hq hK (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))
  simp only [sub_zero] at h0
  have hT0 : ‖tripleMap K q 0‖ ≤ (2 / 3 : ℝ) * Real.exp ρ * |K| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; unfold tripleMap; simp only [Pi.zero_apply, add_zero]
    rw [csin_triple_sum q, mul_zero, sub_zero, norm_mul, norm_neg, norm_div,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have hsin : ‖Complex.sin (q + (r.val : ℂ) * (ω : ℂ))‖ ≤ Real.exp ρ :=
      (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr (by simpa using hq))
    calc |K| / 3 * ‖Complex.sin (q + (r.val : ℂ) * (ω : ℂ))‖
        ≤ |K| / 3 * Real.exp ρ := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ ≤ (2 / 3 : ℝ) * Real.exp ρ * |K| := by nlinarith [Real.exp_pos ρ, abs_nonneg K]
  linarith

lemma norm_ξSlow_le {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ‖ξSlow K q‖ ≤ (8 / 9 : ℝ) * Real.exp ρ * |K| :=
  (norm_le_pi_norm (ξVec K q) 0).trans (norm_ξVec_le hq hK)

lemma norm_deriv_ξSlow_le {ρ δ K : ℝ} {q : ℂ} (hδ : 0 < δ) (hq : q ∈ strip (ρ - δ))
    (hK : |K| ≤ kMaxSlow ρ) :
    ‖deriv (ξSlow K) q‖ ≤ ((8 / 9 : ℝ) * Real.exp ρ * |K|) / δ :=
  norm_deriv_le_of_strip (ξSlow_differentiableOn hK)
    (fun _ hw => norm_ξSlow_le (le_of_lt hw) hK) hδ hq

lemma norm_iteratedDeriv_ξSlow_le {ρ δ K : ℝ} {q : ℂ} (hδ : 0 < δ) (hq : q ∈ strip (ρ - δ))
    (hK : |K| ≤ kMaxSlow ρ) (j : ℕ) :
    ‖iteratedDeriv j (ξSlow K) q‖ ≤ j.factorial * ((8 / 9 : ℝ) * Real.exp ρ * |K|) / δ ^ j :=
  norm_iteratedDeriv_le_of_strip (ξSlow_differentiableOn hK)
    (fun _ hw => norm_ξSlow_le (le_of_lt hw) hK) hδ hq j

/-- Second-order explicit approximation `w_r = -(K/3) sin(q + r ω) + (K²/9) sin(q + r ω) cos(q + r ω)`. -/
noncomputable def ξApprox2 (K : ℝ) (q : ℂ) (r : Fin 3) : ℂ :=
  let z := q + (r.val : ℂ) * (ω : ℂ);
  -(K / 3 : ℂ) * Complex.sin z + (K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z

private lemma kMaxSlow_of_tight {ρ K : ℝ} (hρ : 0 ≤ ρ)
    (hK : |K| ≤ (1 / 4 : ℝ) * Real.exp (-(2 * ρ + 1))) :
    |K| ≤ kMaxSlow ρ ∧ |K| * Real.exp (2 * ρ + 1) ≤ 1 / 4 ∧ |K| * Real.exp ρ ≤ 1 / 4 := by
  have h1 : |K| * Real.exp (2 * ρ + 1) ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right hK (Real.exp_pos (2 * ρ + 1)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  have h2 : |K| ≤ kMaxSlow ρ := by
    unfold kMaxSlow
    have he : Real.exp (-(2 * ρ + 1)) ≤ Real.exp (-(ρ + 1 / 2)) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (-(ρ + 1 / 2))]
  have h3 : |K| * Real.exp ρ ≤ 1 / 4 := by
    have he : Real.exp ρ ≤ Real.exp (2 * ρ + 1) := Real.exp_le_exp.mpr (by linarith)
    nlinarith [abs_nonneg K]
  exact ⟨h2, h1, h3⟩

private lemma norm_ξApprox2_le {ρ K : ℝ} {q : ℂ} (hρ : 0 ≤ ρ) (hq : |q.im| ≤ ρ)
    (hK : |K| ≤ (1 / 4 : ℝ) * Real.exp (-(2 * ρ + 1))) (l : Fin 3) :
    ‖ξApprox2 K q l‖ ≤ (1 / 2 : ℝ) * Real.exp ρ * |K| := by
  have hK1 := (kMaxSlow_of_tight hρ hK).2.2
  unfold ξApprox2
  have him : |(q + (l.val : ℂ) * (ω : ℂ)).im| ≤ ρ := by simpa using hq
  have hs := (norm_csin_le_exp_abs_im (q + (l.val : ℂ) * (ω : ℂ))).trans (Real.exp_le_exp.mpr him)
  have hc := (norm_ccos_le_exp_abs_im (q + (l.val : ℂ) * (ω : ℂ))).trans (Real.exp_le_exp.mpr him)
  have h1 : ‖-(K / 3 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ))‖ ≤ |K| / 3 * Real.exp ρ := by
    rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : ‖(K : ℂ) ^ 2 / 9 * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) *
      Complex.cos (q + (l.val : ℂ) * (ω : ℂ))‖ ≤ |K| ^ 2 / 9 * Real.exp ρ * Real.exp ρ := by
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hc (norm_nonneg _) (by positivity)
  calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ |K| / 3 * Real.exp ρ + |K| ^ 2 / 9 * Real.exp ρ * Real.exp ρ := add_le_add h1 h2
    _ ≤ (1 / 2 : ℝ) * Real.exp ρ * |K| := by
        have hA : 0 ≤ Real.exp ρ * |K| := by positivity
        nlinarith [hK1, hA]

theorem norm_ξVec_sub_approx2_le {ρ K : ℝ} {q : ℂ} (hρ : 0 ≤ ρ) (hq : |q.im| ≤ ρ)
    (hK : |K| ≤ (1 / 4 : ℝ) * Real.exp (-(2 * ρ + 1))) :
    ‖ξVec K q - ξApprox2 K q‖ ≤ 8 * Real.exp (4 * ρ + 1) * |K| ^ 3 := by
  obtain ⟨hK_slow, _, hK1⟩ := kMaxSlow_of_tight hρ hK
  have hw_norm := norm_ξApprox2_le hρ hq hK
  have hw_ball : ξApprox2 K q ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro l; exact (hw_norm l).trans (by linarith)
  have hsin_exp : ∀ l : Fin 3,
      let z := q + (l.val : ℂ) * (ω : ℂ)
      ‖Complex.sin (z + ξApprox2 K q l) - (Complex.sin z - (K / 3 : ℂ) * Complex.sin z * Complex.cos z)‖ ≤
        3 * Real.exp (3 * ρ + 1) * |K| ^ 2 := by
    intro l; dsimp only
    set z := q + (l.val : ℂ) * (ω : ℂ)
    set h := ξApprox2 K q l
    have hz : |z.im| ≤ ρ := by simpa [z] using hq
    have hs := (norm_csin_le_exp_abs_im z).trans (Real.exp_le_exp.mpr hz)
    have hc := (norm_ccos_le_exp_abs_im z).trans (Real.exp_le_exp.mpr hz)
    have ht := norm_csin_taylor2_le hz ((hw_norm l).trans (by linarith))
    have hsplit : Complex.sin (z + h) - (Complex.sin z - (K / 3 : ℂ) * Complex.sin z * Complex.cos z) =
        (Complex.sin (z + h) - (Complex.sin z + h * Complex.cos z - h ^ 2 / 2 * Complex.sin z)) +
        ((K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z ^ 2 - h ^ 2 / 2 * Complex.sin z) := by
      dsimp [h, ξApprox2]; ring
    rw [hsplit]
    have he3 : Real.exp ρ * Real.exp ρ ^ 2 = Real.exp (3 * ρ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hrem1 : ‖(K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z ^ 2‖ ≤ |K| ^ 2 / 9 * Real.exp (3 * ρ) := by
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      have hmul := mul_le_mul hs (pow_le_pow_left₀ (norm_nonneg _) hc 2) (by positivity) (Real.exp_pos _).le
      rw [he3] at hmul; nlinarith
    have hrem2 : ‖h ^ 2 / 2 * Complex.sin z‖ ≤ (1 / 8 : ℝ) * Real.exp (3 * ρ) * |K| ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hw_norm l) 2
      have hm := mul_le_mul (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2)) hs (norm_nonneg _) (by positivity)
      calc ‖h‖ ^ 2 / 2 * ‖Complex.sin z‖ ≤ ((1 / 2 : ℝ) * Real.exp ρ * |K|) ^ 2 / 2 * Real.exp ρ := hm
        _ = (1 / 8 : ℝ) * (Real.exp ρ * Real.exp ρ ^ 2) * |K| ^ 2 := by ring
        _ = (1 / 8 : ℝ) * Real.exp (3 * ρ) * |K| ^ 2 := by rw [he3]
    have hrem3 : Real.exp (ρ + 1) * ‖h‖ ^ 3 ≤ (1 / 8 : ℝ) * Real.exp (3 * ρ + 1) * |K| ^ 2 := by
      have hc3 := pow_le_pow_left₀ (norm_nonneg _) (hw_norm l) 3
      have he4 : Real.exp (ρ + 1) * Real.exp ρ ^ 2 = Real.exp (3 * ρ + 1) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (ρ + 1) * ‖h‖ ^ 3
          ≤ Real.exp (ρ + 1) * ((1 / 2 : ℝ) * Real.exp ρ * |K|) ^ 3 := mul_le_mul_of_nonneg_left hc3 (Real.exp_pos _).le
        _ = (1 / 8 : ℝ) * (Real.exp (ρ + 1) * Real.exp ρ ^ 2) * (|K| * Real.exp ρ) * |K| ^ 2 := by ring
        _ = (1 / 8 : ℝ) * Real.exp (3 * ρ + 1) * (|K| * Real.exp ρ) * |K| ^ 2 := by rw [he4]
        _ ≤ (1 / 8 : ℝ) * Real.exp (3 * ρ + 1) * |K| ^ 2 := by
            have hA : 0 ≤ Real.exp (3 * ρ + 1) * |K| ^ 2 := by positivity
            nlinarith [hK1, hA]
    have he_mono : Real.exp (3 * ρ) ≤ Real.exp (3 * ρ + 1) := Real.exp_le_exp.mpr (by linarith)
    have htri : ‖Complex.sin (z + h) - (Complex.sin z + h * Complex.cos z - h ^ 2 / 2 * Complex.sin z) +
        ((K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z ^ 2 - h ^ 2 / 2 * Complex.sin z)‖ ≤
        ‖Complex.sin (z + h) - (Complex.sin z + h * Complex.cos z - h ^ 2 / 2 * Complex.sin z)‖ +
        ‖(K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z ^ 2‖ + ‖h ^ 2 / 2 * Complex.sin z‖ := by
      have h1 := norm_add_le (Complex.sin (z + h) - (Complex.sin z + h * Complex.cos z - h ^ 2 / 2 * Complex.sin z))
        ((K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z ^ 2 - h ^ 2 / 2 * Complex.sin z)
      have h2 := norm_sub_le ((K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z ^ 2) (h ^ 2 / 2 * Complex.sin z)
      linarith
    nlinarith [sq_nonneg |K|, Real.exp_pos (3 * ρ + 1)]
  have hres : ‖tripleMap K q (ξApprox2 K q) - ξApprox2 K q‖ ≤ 6 * Real.exp (4 * ρ + 1) * |K| ^ 3 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    let R : Fin 3 → ℂ := fun l =>
      let z := q + (l.val : ℂ) * (ω : ℂ)
      Complex.sin (z + ξApprox2 K q l) - (Complex.sin z - (K / 3 : ℂ) * Complex.sin z * Complex.cos z)
    have havg0 : ∑ l : Fin 3, (Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) -
        (K / 3 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) * Complex.cos (q + (l.val : ℂ) * (ω : ℂ))) = 0 := by
      rw [Finset.sum_sub_distrib, csin_triple_sum q, zero_sub]
      simp_rw [mul_assoc, ← Finset.mul_sum, csin_cos_triple_sum q, mul_zero, neg_zero]
    have hrew : (tripleMap K q (ξApprox2 K q) - ξApprox2 K q) r =
        -(K / 3 : ℂ) * (R r - (1 / 3 : ℂ) * ∑ l : Fin 3, R l) := by
      have hs : ∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + ξApprox2 K q l) =
          ∑ l : Fin 3, (Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + ξApprox2 K q l) -
            (Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) -
              (K / 3 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) * Complex.cos (q + (l.val : ℂ) * (ω : ℂ)))) := by
        rw [Finset.sum_sub_distrib, havg0, sub_zero]
      simp only [Pi.sub_apply, tripleMap, R]
      rw [hs]; dsimp [ξApprox2]; ring
    rw [hrew, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have hbr : ‖R r - (1 / 3 : ℂ) * ∑ l : Fin 3, R l‖ ≤ 6 * Real.exp (3 * ρ + 1) * |K| ^ 2 := by
      have hs : ‖(1 / 3 : ℂ) * ∑ l : Fin 3, R l‖ ≤ 3 * Real.exp (3 * ρ + 1) * |K| ^ 2 := by
        rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
        have hsum : ‖∑ l : Fin 3, R l‖ ≤ 3 * (3 * Real.exp (3 * ρ + 1) * |K| ^ 2) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hsin_exp l).trans_eq (by simp))
        linarith
      exact (norm_sub_le _ _).trans (by linarith [hsin_exp r])
    have he_m : Real.exp (3 * ρ + 1) ≤ Real.exp (4 * ρ + 1) := Real.exp_le_exp.mpr (by linarith)
    calc |K| / 3 * ‖R r - (1 / 3 : ℂ) * ∑ l : Fin 3, R l‖
        ≤ |K| / 3 * (6 * Real.exp (3 * ρ + 1) * |K| ^ 2) := mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = 2 * Real.exp (3 * ρ + 1) * |K| ^ 3 := by ring
      _ ≤ 6 * Real.exp (4 * ρ + 1) * |K| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg K) 3, Real.exp_pos (3 * ρ + 1)]
  linarith [ξVec_dist_le_of_residual hq hK_slow hw_ball]

theorem norm_NSlow_sub_approx_le {ρ K : ℝ} {q : ℂ} (hρ : 0 ≤ ρ) (hq : |q.im| ≤ ρ)
    (hK : |K| ≤ (1 / 4 : ℝ) * Real.exp (-(2 * ρ + 1))) :
    ‖NSlow K q - (K : ℂ) ^ 3 / 24 * Complex.sin (3 * q)‖ ≤ 40 * Real.exp (5 * ρ + 1) * |K| ^ 4 := by
  obtain ⟨hK_slow, hKe, hK1⟩ := kMaxSlow_of_tight hρ hK
  have hξ_err := norm_ξVec_sub_approx2_le hρ hq hK
  have hξ_bd := norm_ξVec_le hq hK_slow
  have hterm : ∀ l : Fin 3,
      let z := q + (l.val : ℂ) * (ω : ℂ)
      let M := Complex.sin z - (K / 3 : ℂ) * Complex.sin z * Complex.cos z +
        (K : ℂ) ^ 2 * ((1 / 9 : ℂ) * Complex.sin z * Complex.cos z ^ 2 - (1 / 18 : ℂ) * Complex.sin z ^ 3)
      ‖Complex.sin (φSlow K z) - M‖ ≤ 40 * Real.exp (5 * ρ + 1) * |K| ^ 3 := by
    intro l; dsimp only
    set z := q + (l.val : ℂ) * (ω : ℂ)
    set v := ξVec K q l
    have hv_eq : φSlow K z = z + v := by unfold φSlow; dsimp [z, v]; rw [← ξVec_eq_ξSlow hq hK_slow l]
    rw [hv_eq]
    have hz : |z.im| ≤ ρ := by simpa [z] using hq
    have hs := (norm_csin_le_exp_abs_im z).trans (Real.exp_le_exp.mpr hz)
    have hc := (norm_ccos_le_exp_abs_im z).trans (Real.exp_le_exp.mpr hz)
    have hv_norm : ‖v‖ ≤ (8 / 9 : ℝ) * Real.exp ρ * |K| := (norm_le_pi_norm _ l).trans hξ_bd
    have ht := norm_csin_taylor2_le hz (hv_norm.trans (by linarith))
    have hv_diff : ‖v - ξApprox2 K q l‖ ≤ 8 * Real.exp (4 * ρ + 1) * |K| ^ 3 :=
      (norm_le_pi_norm (ξVec K q - ξApprox2 K q) l).trans hξ_err
    have hlin : ‖v + (K / 3 : ℂ) * Complex.sin z‖ ≤ 3 * Real.exp (2 * ρ) * |K| ^ 2 := by
      have h1 : v + (K / 3 : ℂ) * Complex.sin z =
          (v - ξApprox2 K q l) + (K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z := by
        dsimp [ξApprox2]; ring
      rw [h1]
      have h2 : ‖(K : ℂ) ^ 2 / 9 * Complex.sin z * Complex.cos z‖ ≤ |K| ^ 2 / 9 * Real.exp (2 * ρ) := by
        rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
        have he2 : Real.exp ρ * Real.exp ρ = Real.exp (2 * ρ) := by rw [← Real.exp_add]; congr 1; ring
        have hm := mul_le_mul hs hc (norm_nonneg _) (Real.exp_pos _).le
        rw [he2] at hm; nlinarith
      have h3 : 8 * Real.exp (4 * ρ + 1) * |K| ^ 3 ≤ 2 * Real.exp (2 * ρ) * |K| ^ 2 := by
        have he : Real.exp (4 * ρ + 1) = Real.exp (2 * ρ) * Real.exp (2 * ρ + 1) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he]
        have h4 : 8 * (Real.exp (2 * ρ) * Real.exp (2 * ρ + 1)) * |K| ^ 3 =
            8 * (|K| * Real.exp (2 * ρ + 1)) * (Real.exp (2 * ρ) * |K| ^ 2) := by ring
        rw [h4]
        have hA : 0 ≤ Real.exp (2 * ρ) * |K| ^ 2 := by positivity
        nlinarith [hKe, hA]
      exact (norm_add_le _ _).trans (by nlinarith [Real.exp_pos (2 * ρ), sq_nonneg |K|])
    have hsq_diff : ‖v ^ 2 - ((K / 3 : ℂ) * Complex.sin z) ^ 2‖ ≤ 6 * Real.exp (3 * ρ) * |K| ^ 3 := by
      have hfac : v ^ 2 - ((K / 3 : ℂ) * Complex.sin z) ^ 2 =
          (v + (K / 3 : ℂ) * Complex.sin z) * (v - (K / 3 : ℂ) * Complex.sin z) := by ring
      rw [hfac, norm_mul]
      have hsub : ‖v - (K / 3 : ℂ) * Complex.sin z‖ ≤ 2 * Real.exp ρ * |K| := by
        have hKs : ‖(K / 3 : ℂ) * Complex.sin z‖ ≤ |K| / 3 * Real.exp ρ := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_left hs (by positivity)
        exact (norm_sub_le _ _).trans (by nlinarith [Real.exp_pos ρ, abs_nonneg K])
      have he3 : Real.exp (2 * ρ) * Real.exp ρ = Real.exp (3 * ρ) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ (3 * Real.exp (2 * ρ) * |K| ^ 2) * (2 * Real.exp ρ * |K|) :=
            mul_le_mul hlin hsub (norm_nonneg _) (by positivity)
        _ = 6 * (Real.exp (2 * ρ) * Real.exp ρ) * |K| ^ 3 := by ring
        _ = 6 * Real.exp (3 * ρ) * |K| ^ 3 := by rw [he3]
    have hsplit : Complex.sin (z + v) - (Complex.sin z - (K / 3 : ℂ) * Complex.sin z * Complex.cos z +
        (K : ℂ) ^ 2 * ((1 / 9 : ℂ) * Complex.sin z * Complex.cos z ^ 2 - (1 / 18 : ℂ) * Complex.sin z ^ 3)) =
        (Complex.sin (z + v) - (Complex.sin z + v * Complex.cos z - v ^ 2 / 2 * Complex.sin z)) +
        (v - ξApprox2 K q l) * Complex.cos z -
        (v ^ 2 - ((K / 3 : ℂ) * Complex.sin z) ^ 2) / 2 * Complex.sin z := by
      dsimp [ξApprox2]; ring
    rw [hsplit]
    have he4 : Real.exp (4 * ρ + 1) * Real.exp ρ = Real.exp (5 * ρ + 1) := by rw [← Real.exp_add]; congr 1; ring
    have he31 : Real.exp (ρ + 1) * Real.exp ρ ^ 3 = Real.exp (4 * ρ + 1) := by
      rw [pow_three, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he40 : Real.exp (3 * ρ) * Real.exp ρ = Real.exp (4 * ρ) := by rw [← Real.exp_add]; congr 1; ring
    have hb1 : Real.exp (ρ + 1) * ‖v‖ ^ 3 ≤ Real.exp (5 * ρ + 1) * |K| ^ 3 := by
      have hc3 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 3
      calc Real.exp (ρ + 1) * ‖v‖ ^ 3
          ≤ Real.exp (ρ + 1) * ((8 / 9 : ℝ) * Real.exp ρ * |K|) ^ 3 := mul_le_mul_of_nonneg_left hc3 (Real.exp_pos _).le
        _ = (8 / 9 : ℝ) ^ 3 * (Real.exp (ρ + 1) * Real.exp ρ ^ 3) * |K| ^ 3 := by ring
        _ = (8 / 9 : ℝ) ^ 3 * Real.exp (4 * ρ + 1) * |K| ^ 3 := by rw [he31]
        _ ≤ Real.exp (5 * ρ + 1) * |K| ^ 3 := by
            have := Real.exp_le_exp.mpr (show 4 * ρ + 1 ≤ 5 * ρ + 1 by linarith)
            nlinarith [pow_nonneg (abs_nonneg K) 3, Real.exp_pos (5 * ρ + 1)]
    have hb2 : ‖(v - ξApprox2 K q l) * Complex.cos z‖ ≤ 8 * Real.exp (5 * ρ + 1) * |K| ^ 3 := by
      rw [norm_mul]
      calc _ ≤ (8 * Real.exp (4 * ρ + 1) * |K| ^ 3) * Real.exp ρ :=
            mul_le_mul hv_diff hc (norm_nonneg _) (by positivity)
        _ = 8 * (Real.exp (4 * ρ + 1) * Real.exp ρ) * |K| ^ 3 := by ring
        _ = 8 * Real.exp (5 * ρ + 1) * |K| ^ 3 := by rw [he4]
    have hb3 : ‖(v ^ 2 - ((K / 3 : ℂ) * Complex.sin z) ^ 2) / 2 * Complex.sin z‖ ≤
        3 * Real.exp (5 * ρ + 1) * |K| ^ 3 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      calc _ ≤ (6 * Real.exp (3 * ρ) * |K| ^ 3) / 2 * Real.exp ρ :=
            mul_le_mul (div_le_div_of_nonneg_right hsq_diff (by norm_num : (0 : ℝ) ≤ 2)) hs (norm_nonneg _) (by positivity)
        _ = 3 * (Real.exp (3 * ρ) * Real.exp ρ) * |K| ^ 3 := by ring
        _ = 3 * Real.exp (4 * ρ) * |K| ^ 3 := by rw [he40]
        _ ≤ 3 * Real.exp (5 * ρ + 1) * |K| ^ 3 := by
            nlinarith [Real.exp_le_exp.mpr (show 4 * ρ ≤ 5 * ρ + 1 by linarith), pow_nonneg (abs_nonneg K) 3]
    have htri1 := norm_sub_le
      ((Complex.sin (z + v) - (Complex.sin z + v * Complex.cos z - v ^ 2 / 2 * Complex.sin z)) +
        (v - ξApprox2 K q l) * Complex.cos z)
      ((v ^ 2 - ((K / 3 : ℂ) * Complex.sin z) ^ 2) / 2 * Complex.sin z)
    have htri2 := norm_add_le
      (Complex.sin (z + v) - (Complex.sin z + v * Complex.cos z - v ^ 2 / 2 * Complex.sin z))
      ((v - ξApprox2 K q l) * Complex.cos z)
    nlinarith [Real.exp_pos (5 * ρ + 1), pow_nonneg (abs_nonneg K) 3]
  have hMsum : (K / 3 : ℂ) * ∑ l : Fin 3,
      (Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) -
        (K / 3 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) * Complex.cos (q + (l.val : ℂ) * (ω : ℂ)) +
        (K : ℂ) ^ 2 * ((1 / 9 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) *
          Complex.cos (q + (l.val : ℂ) * (ω : ℂ)) ^ 2 -
          (1 / 18 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) ^ 3)) =
      (K : ℂ) ^ 3 / 24 * Complex.sin (3 * q) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, csin_triple_sum q]
    have h2 : ∑ l : Fin 3, (K / 3 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) *
        Complex.cos (q + (l.val : ℂ) * (ω : ℂ)) = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, csin_cos_triple_sum q, mul_zero]
    rw [h2, ← Finset.mul_sum, cubic_trig_triple_sum q]; ring
  rw [← hMsum]; unfold NSlow
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_ofNat]
  have hsum : ‖∑ l : Fin 3, (Complex.sin (φSlow K (q + (l.val : ℂ) * (ω : ℂ))) -
      (Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) -
        (K / 3 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) * Complex.cos (q + (l.val : ℂ) * (ω : ℂ)) +
        (K : ℂ) ^ 2 * ((1 / 9 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) *
          Complex.cos (q + (l.val : ℂ) * (ω : ℂ)) ^ 2 -
          (1 / 18 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) ^ 3)))‖ ≤
      3 * (40 * Real.exp (5 * ρ + 1) * |K| ^ 3) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans_eq (by simp))
  calc |K| / 3 * _ ≤ |K| / 3 * (3 * (40 * Real.exp (5 * ρ + 1) * |K| ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 40 * Real.exp (5 * ρ + 1) * |K| ^ 4 := by ring

/-- Exact identification `(φSlow K ω).re = pSaddle K` connecting the slow 3-cycle `(j ω, 0)`
directly to the period-3 saddle `(0, pSaddle K)` of `Step1_Period3Saddle.lean`. -/
theorem φSlow_omega_re_eq_pSaddle {K : ℝ} (hK0 : 0 < K) (hK : K ≤ kMaxSlow 0) :
    (φSlow K (ω : ℂ)).re = Splitting.R01.pSaddle K := by
  have hKa : |K| ≤ kMaxSlow 0 := by rwa [abs_of_pos hK0]
  have hKlt1 : K < 1 := by
    have : kMaxSlow 0 < 1 := by
      unfold kMaxSlow
      linarith [Real.exp_le_one_iff.mpr (by norm_num : -(0 + 1 / 2 : ℝ) ≤ 0)]
    linarith
  have h2 := φSlow_second_diff (ρ := 0) (q := (ω : ℂ)) (by simp) hKa
  have hN : NSlow K (ω : ℂ) = 0 := by
    have := NSlow_add_omega (ρ := 0) (q := 0) (by simp) hKa
    simpa [NSlow_zero hKa] using this
  have h2ω : φSlow K ((ω : ℂ) + (ω : ℂ)) = 2 * (Real.pi : ℂ) - φSlow K (ω : ℂ) := by
    have harg : (ω : ℂ) + (ω : ℂ) = -(ω : ℂ) + 2 * (Real.pi : ℂ) := by unfold ω; push_cast; ring
    rw [harg, φSlow_add_two_pi (ρ := 0) (by simp) hKa, φSlow_neg (ρ := 0) (by simp) hKa]; ring
  rw [h2ω, sub_self, φSlow_zero hKa, hN, sub_zero] at h2
  set p : ℝ := (φSlow K (ω : ℂ)).re
  have hp_c : φSlow K (ω : ℂ) = (p : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (φSlow_real_im hKa))).symm
  rw [hp_c, ← Complex.ofReal_sin] at h2
  have hreal : 3 * p - 2 * Real.pi + K * Real.sin p = 0 := by
    have hre := congrArg Complex.re h2
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, add_zero] at hre
    linarith
  have hps_eq := Splitting.R01.pSaddle_eq hK0 hKlt1
  by_contra hne
  have hsub_eq : 3 * (p - Splitting.R01.pSaddle K) =
      -K * (Real.sin p - Real.sin (Splitting.R01.pSaddle K)) := by linarith
  have hlip : |Real.sin p - Real.sin (Splitting.R01.pSaddle K)| ≤ |p - Splitting.R01.pSaddle K| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul p (Splitting.R01.pSaddle K)
  have h1 : 3 * |p - Splitting.R01.pSaddle K| ≤ K * |p - Splitting.R01.pSaddle K| := by
    calc 3 * |p - Splitting.R01.pSaddle K| = |3 * (p - Splitting.R01.pSaddle K)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ = |-K * (Real.sin p - Real.sin (Splitting.R01.pSaddle K))| := by rw [hsub_eq]
      _ = K * |Real.sin p - Real.sin (Splitting.R01.pSaddle K)| := by
          rw [abs_mul, abs_neg, abs_of_pos hK0]
      _ ≤ K * |p - Splitting.R01.pSaddle K| := mul_le_mul_of_nonneg_left hlip hK0.le
  have hpos : 0 < |p - Splitting.R01.pSaddle K| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith

end SmallParameterStandardMap.ReturnGeom.R02
