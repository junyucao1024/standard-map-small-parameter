module

public import SmallParameterStandardMap.Rigidity.R09.Step3a3a_JetNormAndMatrixLip

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a3b): Uniform Polynomial Lipschitz Bound for `(shearJet2 ...).c2`

Exports `shearJet2_c2_lip`: for invertible `B`, `|K| ≤ |A| * scheduleMaxK d`, unit `v₁, v₂`,
and `norm2 Qᵢ, norm2 Rᵢ ≤ M_QR` (`1 ≤ M_QR`),
`|(shearJet2 B K q₁ v₁ Q₁ R₁).c2 - (shearJet2 B K q₂ v₂ Q₂ R₂).c2| ≤ C_sh * M_QR ^ 36 * (dist q₁ q₂ + norm2 (v₁ - v₂) + norm2 (Q₁ - Q₂) + norm2 (R₁ - R₂))`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24

private def shearJetM (K : ℝ) (q : RadianCircle) (v Q : ℝ × ℝ) : Jet2 :=
  Jet2.add (Jet2.const 2) (Jet2.smul K
    ⟨cosRad q, -sineRad q * v.1, -sineRad q * Q.1 - (1 / 2 : ℝ) * cosRad q * v.1 ^ 2⟩)

private def shearJet2Parts (B : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) (q : RadianCircle) (v Q R : ℝ × ℝ) : Jet2 × Jet2 :=
  let m := shearJetM K q v Q
  let dy0_1 : Jet2 := ⟨v.1, 2 * Q.1, 3 * R.1⟩
  let dy0_2 : Jet2 := ⟨v.2, 2 * Q.2, 3 * R.2⟩
  let dy1_1 : Jet2 := Jet2.sub (Jet2.mul m dy0_1) dy0_2
  let w0_1 : Jet2 := Jet2.add (Jet2.smul (B 0 0) dy0_1) (Jet2.smul (B 0 1) dy0_2)
  let w0_2 : Jet2 := Jet2.add (Jet2.smul (B 1 0) dy0_1) (Jet2.smul (B 1 1) dy0_2)
  let w1_1 : Jet2 := Jet2.add (Jet2.smul (B 0 0) dy1_1) (Jet2.smul (B 0 1) dy0_1)
  let w1_2 : Jet2 := Jet2.add (Jet2.smul (B 1 0) dy1_1) (Jet2.smul (B 1 1) dy0_1)
  let e0_1 := Jet2.smul (-1) w0_2
  let e1_1 := Jet2.smul (-1) w1_2
  let Bi := B⁻¹
  let u0_1 := Jet2.add (Jet2.smul (Bi 0 0) e0_1) (Jet2.smul (Bi 0 1) w0_1)
  let u0_2 := Jet2.add (Jet2.smul (Bi 1 0) e0_1) (Jet2.smul (Bi 1 1) w0_1)
  let v0_1 := Jet2.sub (Jet2.mul m u0_1) u0_2
  let z0_1 := Jet2.add (Jet2.smul (B 0 0) v0_1) (Jet2.smul (B 0 1) u0_1)
  let z0_2 := Jet2.add (Jet2.smul (B 1 0) v0_1) (Jet2.smul (B 1 1) u0_1)
  let num := Jet2.sub (Jet2.mul e1_1 z0_2) (Jet2.mul w1_1 z0_1)
  let den := Jet2.mul (Jet2.add (Jet2.mul w1_1 w1_1) (Jet2.mul w1_2 w1_2))
    (Jet2.add (Jet2.mul w0_1 w0_1) (Jet2.mul w0_2 w0_2))
  (num, den)

private lemma shearJet2_eq_div (B : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) (q : RadianCircle) (v Q R : ℝ × ℝ) :
    shearJet2 B K q v Q R = Jet2.div (shearJet2Parts B K q v Q R).1 (shearJet2Parts B K q v Q R).2 := rfl

private lemma abs_coord_le_norm2 (x : ℝ × ℝ) : |x.1| ≤ norm2 x ∧ |x.2| ≤ norm2 x := by
  constructor
  · unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg x.2])
  · unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg x.1])

private lemma abs_entry_le_matNorm2 (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |M i j| ≤ matNorm2 M := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> unfold matNorm2 <;>
    linarith only [abs_nonneg (M 0 0), abs_nonneg (M 0 1), abs_nonneg (M 1 0), abs_nonneg (M 1 1)]

private lemma jetNorm_neg1_le {a : Jet2} {N : ℝ} (ha : jetNorm a ≤ N) :
    jetNorm (Jet2.smul (-1) a) ≤ N := by rw [jetNorm_smul]; simpa using ha

private lemma jetDiff_neg1_le {a b : Jet2} {D : ℝ} (h : jetDiff a b ≤ D) :
    jetDiff (Jet2.smul (-1) a) (Jet2.smul (-1) b) ≤ D := by rw [jetDiff_smul]; simpa using h

private lemma abs_cosRad_le1 (q : RadianCircle) : |cosRad q| ≤ 1 := by
  induction q using QuotientAddGroup.induction_on with | H x => exact Real.abs_cos_le_one x

private lemma abs_sineRad_le1 (q : RadianCircle) : |sineRad q| ≤ 1 := by
  induction q using QuotientAddGroup.induction_on with | H x => exact Real.abs_sin_le_one x

private lemma jetNorm_lin2_le {c₁ c₂ C Na : ℝ} {a b : Jet2} (hc1 : |c₁| ≤ C) (hc2 : |c₂| ≤ C)
    (hC : 0 ≤ C) (ha : jetNorm a ≤ Na) (hb : jetNorm b ≤ Na) :
    jetNorm (Jet2.add (Jet2.smul c₁ a) (Jet2.smul c₂ b)) ≤ 2 * C * Na := by
  refine (jetNorm_add_le _ _).trans ?_
  rw [jetNorm_smul, jetNorm_smul]
  have t1 := mul_le_mul hc1 ha (jetNorm_nonneg _) hC
  have t2 := mul_le_mul hc2 hb (jetNorm_nonneg _) hC
  linarith only [t1, t2]

private lemma jetDiff_lin2_le {c₁ c₂ C Da : ℝ} {a₁ a₂ b₁ b₂ : Jet2} (hc1 : |c₁| ≤ C) (hc2 : |c₂| ≤ C)
    (hC : 0 ≤ C) (ha : jetDiff a₁ a₂ ≤ Da) (hb : jetDiff b₁ b₂ ≤ Da) :
    jetDiff (Jet2.add (Jet2.smul c₁ a₁) (Jet2.smul c₂ b₁))
      (Jet2.add (Jet2.smul c₁ a₂) (Jet2.smul c₂ b₂)) ≤ 2 * C * Da := by
  refine (jetDiff_add_le _ _ _ _).trans ?_
  rw [jetDiff_smul, jetDiff_smul]
  have t1 := mul_le_mul hc1 ha (jetDiff_nonneg _ _) hC
  have t2 := mul_le_mul hc2 hb (jetDiff_nonneg _ _) hC
  linarith only [t1, t2]

private lemma shearJetM_norm_le {K K_max M_QR : ℝ} (hK : |K| ≤ K_max) (hK1 : 1 ≤ K_max) (hM : 1 ≤ M_QR)
    (q : RadianCircle) {v Q : ℝ × ℝ} (hv : norm2 v = 1) (hQ : norm2 Q ≤ M_QR) :
    jetNorm (shearJetM K q v Q) ≤ 6 * K_max * M_QR := by
  have hv1 : |v.1| ≤ 1 := (abs_coord_le_norm2 v).1.trans hv.le
  have hQ1 : |Q.1| ≤ M_QR := (abs_coord_le_norm2 Q).1.trans hQ
  have h1 : jetNorm (Jet2.const 2) = 2 := by unfold jetNorm Jet2.const; norm_num
  have h2 : jetNorm ⟨cosRad q, -sineRad q * v.1, -sineRad q * Q.1 - 1 / 2 * cosRad q * v.1 ^ 2⟩ ≤ 4 * M_QR := by
    unfold jetNorm; dsimp only
    have t1 : |-sineRad q * v.1| ≤ 1 := by
      rw [abs_mul, abs_neg]; nlinarith only [mul_le_mul (abs_sineRad_le1 q) hv1 (abs_nonneg _) zero_le_one]
    have t2 : |-sineRad q * Q.1 - 1 / 2 * cosRad q * v.1 ^ 2| ≤ M_QR + 1 / 2 := by
      have ha := abs_sub (-sineRad q * Q.1) (1 / 2 * cosRad q * v.1 ^ 2)
      have s1 : |-sineRad q * Q.1| ≤ M_QR := by
        rw [abs_mul, abs_neg]; nlinarith only [mul_le_mul (abs_sineRad_le1 q) hQ1 (abs_nonneg _) zero_le_one]
      have s2 : |1 / 2 * cosRad q * v.1 ^ 2| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hvsq : |v.1| ^ 2 ≤ 1 := by nlinarith only [hv1, abs_nonneg v.1]
        nlinarith only [mul_le_mul (abs_cosRad_le1 q) hvsq (sq_nonneg _) zero_le_one]
      linarith only [ha, s1, s2]
    linarith only [abs_cosRad_le1 q, t1, t2, hM]
  unfold shearJetM
  have hK0 : 0 ≤ K_max := by linarith only [hK1]
  have h2_smul : jetNorm (Jet2.smul K ⟨cosRad q, -sineRad q * v.1, -sineRad q * Q.1 - 1 / 2 * cosRad q * v.1 ^ 2⟩) ≤
      K_max * (4 * M_QR) := by rw [jetNorm_smul]; exact mul_le_mul hK h2 (jetNorm_nonneg _) hK0
  have h3 := (jetNorm_add_le (Jet2.const 2) _).trans (add_le_add h1.le h2_smul)
  have hKM : 1 ≤ K_max * M_QR := one_le_mul_of_one_le_of_one_le hK1 hM
  linarith only [h3, hKM]

private lemma shearJetM_diff_le {K K_max M_QR : ℝ} (hK : |K| ≤ K_max) (hK1 : 1 ≤ K_max) (hM : 1 ≤ M_QR)
    (q₁ q₂ : RadianCircle) {v₁ v₂ Q₁ Q₂ R₁ R₂ : ℝ × ℝ}
    (hv₁ : norm2 v₁ = 1) (hv₂ : norm2 v₂ = 1) (hQ₂ : norm2 Q₂ ≤ M_QR) :
    let Δ := dist q₁ q₂ + norm2 (v₁ - v₂) + norm2 (Q₁ - Q₂) + norm2 (R₁ - R₂)
    jetDiff (shearJetM K q₁ v₁ Q₁) (shearJetM K q₂ v₂ Q₂) ≤ 8 * K_max * M_QR * Δ := by
  intro Δ
  have hΔ_nn : 0 ≤ Δ := add_nonneg (add_nonneg (add_nonneg dist_nonneg (norm2_nonneg' _)) (norm2_nonneg' _)) (norm2_nonneg' _)
  have hv1 : |v₁.1| ≤ 1 := (abs_coord_le_norm2 v₁).1.trans hv₁.le
  have hv2 : |v₂.1| ≤ 1 := (abs_coord_le_norm2 v₂).1.trans hv₂.le
  have hQ2_1 : |Q₂.1| ≤ M_QR := (abs_coord_le_norm2 Q₂).1.trans hQ₂
  have hdq : dist q₁ q₂ ≤ Δ := by dsimp only [Δ]; linarith only [norm2_nonneg' (v₁ - v₂), norm2_nonneg' (Q₁ - Q₂), norm2_nonneg' (R₁ - R₂)]
  have hdv1 : |v₁.1 - v₂.1| ≤ Δ := (abs_coord_le_norm2 (v₁ - v₂)).1.trans (by
    dsimp only [Δ]; linarith only [dist_nonneg (x := q₁) (y := q₂), norm2_nonneg' (Q₁ - Q₂), norm2_nonneg' (R₁ - R₂)])
  have hdQ1 : |Q₁.1 - Q₂.1| ≤ Δ := (abs_coord_le_norm2 (Q₁ - Q₂)).1.trans (by
    dsimp only [Δ]; linarith only [dist_nonneg (x := q₁) (y := q₂), norm2_nonneg' (v₁ - v₂), norm2_nonneg' (R₁ - R₂)])
  have hdcos : |cosRad q₁ - cosRad q₂| ≤ Δ := (abs_cosRad_sub_le_dist q₁ q₂).trans hdq
  have hdsin : |sineRad q₁ - sineRad q₂| ≤ Δ := (abs_sineRad_sub_le_dist q₁ q₂).trans hdq
  have hconst0 : jetDiff (Jet2.const 2) (Jet2.const 2) = 0 := by unfold jetDiff jetNorm Jet2.sub Jet2.const; norm_num
  unfold shearJetM
  refine (jetDiff_add_le _ _ _ _).trans ?_
  rw [hconst0, zero_add, jetDiff_smul]
  have hinner : jetDiff ⟨cosRad q₁, -sineRad q₁ * v₁.1, -sineRad q₁ * Q₁.1 - 1 / 2 * cosRad q₁ * v₁.1 ^ 2⟩
      ⟨cosRad q₂, -sineRad q₂ * v₂.1, -sineRad q₂ * Q₂.1 - 1 / 2 * cosRad q₂ * v₂.1 ^ 2⟩ ≤ 8 * M_QR * Δ := by
    unfold jetDiff jetNorm Jet2.sub; dsimp only
    have t1 : |-sineRad q₁ * v₁.1 - -sineRad q₂ * v₂.1| ≤ 2 * Δ := by
      have heq : -sineRad q₁ * v₁.1 - -sineRad q₂ * v₂.1 = -(sineRad q₁ * (v₁.1 - v₂.1) + (sineRad q₁ - sineRad q₂) * v₂.1) := by ring
      rw [heq, abs_neg]
      have htri := abs_add_le (sineRad q₁ * (v₁.1 - v₂.1)) ((sineRad q₁ - sineRad q₂) * v₂.1)
      simp only [abs_mul] at htri
      have s1 := mul_le_mul (abs_sineRad_le1 q₁) hdv1 (abs_nonneg _) zero_le_one
      have s2 := mul_le_mul hdsin hv2 (abs_nonneg _) hΔ_nn
      linarith only [htri, s1, s2, hΔ_nn]
    have t2a : |-sineRad q₁ * Q₁.1 - -sineRad q₂ * Q₂.1| ≤ 2 * M_QR * Δ := by
      have heq : -sineRad q₁ * Q₁.1 - -sineRad q₂ * Q₂.1 = -(sineRad q₁ * (Q₁.1 - Q₂.1) + (sineRad q₁ - sineRad q₂) * Q₂.1) := by ring
      rw [heq, abs_neg]
      have htri := abs_add_le (sineRad q₁ * (Q₁.1 - Q₂.1)) ((sineRad q₁ - sineRad q₂) * Q₂.1)
      simp only [abs_mul] at htri
      have s1 := mul_le_mul (abs_sineRad_le1 q₁) hdQ1 (abs_nonneg _) zero_le_one
      have s2 := mul_le_mul hdsin hQ2_1 (abs_nonneg _) hΔ_nn
      nlinarith only [htri, s1, s2, hM, hΔ_nn]
    have t2b : |1 / 2 * cosRad q₁ * v₁.1 ^ 2 - 1 / 2 * cosRad q₂ * v₂.1 ^ 2| ≤ 2 * Δ := by
      have heq : 1 / 2 * cosRad q₁ * v₁.1 ^ 2 - 1 / 2 * cosRad q₂ * v₂.1 ^ 2 =
          1 / 2 * ((cosRad q₁ - cosRad q₂) * v₁.1 ^ 2 + cosRad q₂ * ((v₁.1 - v₂.1) * (v₁.1 + v₂.1))) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htri := abs_add_le ((cosRad q₁ - cosRad q₂) * v₁.1 ^ 2) (cosRad q₂ * ((v₁.1 - v₂.1) * (v₁.1 + v₂.1)))
      simp only [abs_mul, abs_pow] at htri
      have hv1sq : |v₁.1| ^ 2 ≤ 1 := by nlinarith only [hv1, abs_nonneg v₁.1]
      have hvsum : |v₁.1 + v₂.1| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hv1, hv2])
      have s1 := mul_le_mul hdcos hv1sq (sq_nonneg _) hΔ_nn
      have s2 := mul_le_mul (abs_cosRad_le1 q₂) (mul_le_mul hdv1 hvsum (abs_nonneg _) hΔ_nn) (by positivity) zero_le_one
      linarith only [htri, s1, s2, hΔ_nn]
    have t2 : |-sineRad q₁ * Q₁.1 - 1 / 2 * cosRad q₁ * v₁.1 ^ 2 - (-sineRad q₂ * Q₂.1 - 1 / 2 * cosRad q₂ * v₂.1 ^ 2)| ≤
        2 * M_QR * Δ + 2 * Δ := by
      have heq : -sineRad q₁ * Q₁.1 - 1 / 2 * cosRad q₁ * v₁.1 ^ 2 - (-sineRad q₂ * Q₂.1 - 1 / 2 * cosRad q₂ * v₂.1 ^ 2) =
          (-sineRad q₁ * Q₁.1 - -sineRad q₂ * Q₂.1) - (1 / 2 * cosRad q₁ * v₁.1 ^ 2 - 1 / 2 * cosRad q₂ * v₂.1 ^ 2) := by ring
      rw [heq]; linarith only [abs_sub (-sineRad q₁ * Q₁.1 - -sineRad q₂ * Q₂.1) (1 / 2 * cosRad q₁ * v₁.1 ^ 2 - 1 / 2 * cosRad q₂ * v₂.1 ^ 2), t2a, t2b]
    nlinarith only [hdcos, t1, t2, hM, hΔ_nn]
  exact (mul_le_mul hK hinner (jetDiff_nonneg _ _) (by linarith only [hK1])).trans_eq (by ring)

private lemma shearJet2Parts_norm_le {B : Matrix (Fin 2) (Fin 2) ℝ} {K K_max M_QR : ℝ}
    (hK : |K| ≤ K_max) (hK1 : 1 ≤ K_max) (hM : 1 ≤ M_QR)
    (q : RadianCircle) {v Q R : ℝ × ℝ} (hv : norm2 v = 1) (hQ : norm2 Q ≤ M_QR) (hR : norm2 R ≤ M_QR) :
    let B_n := matNorm2 B + 1
    let Bi_n := matNorm2 B⁻¹ + 1
    let M_all := (5000000 * K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2) * M_QR ^ 6
    jetNorm (shearJet2Parts B K q v Q R).1 ≤ M_all ∧
    jetNorm (shearJet2Parts B K q v Q R).2 ≤ M_all := by
  intro B_n Bi_n M_all
  have hBn1 : 1 ≤ B_n := by dsimp only [B_n]; linarith only [matNorm2_nonneg B]
  have hBin1 : 1 ≤ Bi_n := by dsimp only [Bi_n]; linarith only [matNorm2_nonneg B⁻¹]
  have hB : ∀ i j, |B i j| ≤ B_n := fun i j => (abs_entry_le_matNorm2 B i j).trans (by dsimp only [B_n]; linarith only [])
  have hBi : ∀ i j, |B⁻¹ i j| ≤ Bi_n := fun i j => (abs_entry_le_matNorm2 B⁻¹ i j).trans (by dsimp only [Bi_n]; linarith only [])
  have hm := shearJetM_norm_le hK hK1 hM q hv hQ
  have hd1 : jetNorm ⟨v.1, 2 * Q.1, 3 * R.1⟩ ≤ 6 * M_QR := by
    unfold jetNorm; dsimp only; simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith only [(abs_coord_le_norm2 v).1, hv, (abs_coord_le_norm2 Q).1, hQ, (abs_coord_le_norm2 R).1, hR, hM]
  have hd2 : jetNorm ⟨v.2, 2 * Q.2, 3 * R.2⟩ ≤ 6 * M_QR := by
    unfold jetNorm; dsimp only; simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith only [(abs_coord_le_norm2 v).2, hv, (abs_coord_le_norm2 Q).2, hQ, (abs_coord_le_norm2 R).2, hR, hM]
  have hKM_le : M_QR ≤ K_max * M_QR ^ 2 := by
    have h1 : 1 ≤ K_max * M_QR := one_le_mul_of_one_le_of_one_le hK1 hM
    nlinarith only [h1, hM]
  have hdy11 : jetNorm (Jet2.sub (Jet2.mul (shearJetM K q v Q) ⟨v.1, 2 * Q.1, 3 * R.1⟩) ⟨v.2, 2 * Q.2, 3 * R.2⟩) ≤
      42 * K_max * M_QR ^ 2 := by
    have h1 := (jetNorm_mul_le _ _).trans (mul_le_mul hm hd1 (jetNorm_nonneg _) (by positivity))
    have h2 := (jetNorm_sub_le _ _).trans (add_le_add h1 hd2)
    linarith only [h2, hKM_le]
  have hw01 := jetNorm_lin2_le (hB 0 0) (hB 0 1) (by positivity) hd1 hd2
  have hw02 := jetNorm_lin2_le (hB 1 0) (hB 1 1) (by positivity) hd1 hd2
  have hw11 := jetNorm_lin2_le (hB 0 0) (hB 0 1) (by positivity) hdy11 (hd1.trans (by linarith only [hKM_le, hM]))
  have hw12 := jetNorm_lin2_le (hB 1 0) (hB 1 1) (by positivity) hdy11 (hd1.trans (by linarith only [hKM_le, hM]))
  have he01 := jetNorm_neg1_le hw02
  have he11 := jetNorm_neg1_le hw12
  have hu01 := jetNorm_lin2_le (hBi 0 0) (hBi 0 1) (by positivity) he01 hw01
  have hu02 := jetNorm_lin2_le (hBi 1 0) (hBi 1 1) (by positivity) he01 hw01
  have hBBi : 0 ≤ B_n * Bi_n := by positivity
  have hv01 := (jetNorm_sub_le _ _).trans (add_le_add ((jetNorm_mul_le _ _).trans (mul_le_mul hm hu01 (jetNorm_nonneg _) (by positivity))) hu02)
  have hv01' := hv01.trans (show (6 * K_max * M_QR) * (2 * Bi_n * (2 * B_n * (6 * M_QR))) + 2 * Bi_n * (2 * B_n * (6 * M_QR)) ≤
      168 * K_max * B_n * Bi_n * M_QR ^ 2 by
    have := mul_le_mul_of_nonneg_left hKM_le hBBi; linarith only [this])
  have hu01_le : 2 * Bi_n * (2 * B_n * (6 * M_QR)) ≤ 168 * K_max * B_n * Bi_n * M_QR ^ 2 := by
    have := mul_le_mul_of_nonneg_left hKM_le hBBi; linarith only [this, show 0 ≤ K_max * B_n * Bi_n * M_QR ^ 2 by positivity]
  have hz01 := jetNorm_lin2_le (hB 0 0) (hB 0 1) (by positivity) hv01' (hu01.trans hu01_le)
  have hz02 := jetNorm_lin2_le (hB 1 0) (hB 1 1) (by positivity) hv01' (hu01.trans hu01_le)
  have hP1 : K_max ^ 2 * B_n ^ 3 * Bi_n * M_QR ^ 4 ≤ K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6 := by
    have a := mul_le_mul (pow_le_pow_right₀ hK1 (by norm_num : 2 ≤ 4)) (pow_le_pow_right₀ hBn1 (by norm_num : 3 ≤ 6)) (by positivity) (by positivity)
    have b := mul_le_mul a (by nlinarith only [hBin1] : Bi_n ≤ Bi_n ^ 2) (by positivity) (by positivity)
    exact mul_le_mul b (pow_le_pow_right₀ hM (by norm_num : 4 ≤ 6)) (by positivity) (by positivity)
  have hP2 : K_max ^ 2 * B_n ^ 4 * M_QR ^ 6 ≤ K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6 := by
    have a := mul_le_mul (pow_le_pow_right₀ hK1 (by norm_num : 2 ≤ 4)) (pow_le_pow_right₀ hBn1 (by norm_num : 4 ≤ 6)) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (a.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBin1))) (by positivity)
  have hPos : 0 ≤ K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6 := by positivity
  unfold shearJet2Parts; dsimp only
  constructor
  · have h1 := (jetNorm_mul_le _ _).trans (mul_le_mul he11 hz02 (jetNorm_nonneg _) (by positivity))
    have h2 := (jetNorm_mul_le _ _).trans (mul_le_mul hw11 hz01 (jetNorm_nonneg _) (by positivity))
    have h3 := (jetNorm_sub_le _ _).trans (add_le_add h1 h2)
    dsimp only [M_all]; linarith only [h3, hP1, hPos]
  · have hw1sq := (jetNorm_add_le _ _).trans (add_le_add
      ((jetNorm_mul_le _ _).trans (mul_le_mul hw11 hw11 (jetNorm_nonneg _) (by positivity)))
      ((jetNorm_mul_le _ _).trans (mul_le_mul hw12 hw12 (jetNorm_nonneg _) (by positivity))))
    have hw0sq := (jetNorm_add_le _ _).trans (add_le_add
      ((jetNorm_mul_le _ _).trans (mul_le_mul hw01 hw01 (jetNorm_nonneg _) (by positivity)))
      ((jetNorm_mul_le _ _).trans (mul_le_mul hw02 hw02 (jetNorm_nonneg _) (by positivity))))
    have h3 := (jetNorm_mul_le _ _).trans (mul_le_mul hw1sq hw0sq (jetNorm_nonneg _) (by positivity))
    dsimp only [M_all]; linarith only [h3, hP2, hPos]

private lemma shearJet2Parts_diff_le {B : Matrix (Fin 2) (Fin 2) ℝ} {K K_max M_QR : ℝ}
    (hK : |K| ≤ K_max) (hK1 : 1 ≤ K_max) (hM : 1 ≤ M_QR)
    (q₁ q₂ : RadianCircle) {v₁ v₂ Q₁ Q₂ R₁ R₂ : ℝ × ℝ}
    (hv₁ : norm2 v₁ = 1) (hv₂ : norm2 v₂ = 1)
    (hQ₁ : norm2 Q₁ ≤ M_QR) (hQ₂ : norm2 Q₂ ≤ M_QR) (hR₁ : norm2 R₁ ≤ M_QR) (hR₂ : norm2 R₂ ≤ M_QR) :
    let B_n := matNorm2 B + 1
    let Bi_n := matNorm2 B⁻¹ + 1
    let Δ := dist q₁ q₂ + norm2 (v₁ - v₂) + norm2 (Q₁ - Q₂) + norm2 (R₁ - R₂)
    jetDiff (shearJet2Parts B K q₁ v₁ Q₁ R₁).1 (shearJet2Parts B K q₂ v₂ Q₂ R₂).1 +
    jetDiff (shearJet2Parts B K q₁ v₁ Q₁ R₁).2 (shearJet2Parts B K q₂ v₂ Q₂ R₂).2 ≤
      (20000000 * K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2) * M_QR ^ 6 * Δ := by
  intro B_n Bi_n Δ
  have hBn1 : 1 ≤ B_n := by dsimp only [B_n]; linarith only [matNorm2_nonneg B]
  have hBin1 : 1 ≤ Bi_n := by dsimp only [Bi_n]; linarith only [matNorm2_nonneg B⁻¹]
  have hΔ_nn : 0 ≤ Δ := add_nonneg (add_nonneg (add_nonneg dist_nonneg (norm2_nonneg' _)) (norm2_nonneg' _)) (norm2_nonneg' _)
  have hB : ∀ i j, |B i j| ≤ B_n := fun i j => (abs_entry_le_matNorm2 B i j).trans (by dsimp only [B_n]; linarith only [])
  have hBi : ∀ i j, |B⁻¹ i j| ≤ Bi_n := fun i j => (abs_entry_le_matNorm2 B⁻¹ i j).trans (by dsimp only [Bi_n]; linarith only [])
  have hKM_le : M_QR ≤ K_max * M_QR ^ 2 := by
    have h1 : 1 ≤ K_max * M_QR := one_le_mul_of_one_le_of_one_le hK1 hM; nlinarith only [h1, hM]
  have h1_KM2 : 1 ≤ K_max * M_QR ^ 2 := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hM)
  have hm1_n := shearJetM_norm_le hK hK1 hM q₁ hv₁ hQ₁
  have hm2_n := shearJetM_norm_le hK hK1 hM q₂ hv₂ hQ₂
  have hm_d := shearJetM_diff_le hK hK1 hM q₁ q₂ hv₁ hv₂ hQ₂ (Q₁ := Q₁) (R₁ := R₁) (R₂ := R₂)
  have hd_n : ∀ {v Q R : ℝ × ℝ}, norm2 v = 1 → norm2 Q ≤ M_QR → norm2 R ≤ M_QR →
      jetNorm ⟨v.1, 2 * Q.1, 3 * R.1⟩ ≤ 6 * M_QR ∧ jetNorm ⟨v.2, 2 * Q.2, 3 * R.2⟩ ≤ 6 * M_QR := fun {v Q R} hv hQ hR => by
    constructor <;> (unfold jetNorm; dsimp only; simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)])
    · linarith only [(abs_coord_le_norm2 v).1, hv, (abs_coord_le_norm2 Q).1, hQ, (abs_coord_le_norm2 R).1, hR, hM]
    · linarith only [(abs_coord_le_norm2 v).2, hv, (abs_coord_le_norm2 Q).2, hQ, (abs_coord_le_norm2 R).2, hR, hM]
  have hd1_n := hd_n hv₁ hQ₁ hR₁; have hd2_n := hd_n hv₂ hQ₂ hR₂
  have hd_d : jetDiff ⟨v₁.1, 2 * Q₁.1, 3 * R₁.1⟩ ⟨v₂.1, 2 * Q₂.1, 3 * R₂.1⟩ ≤ 3 * Δ ∧
      jetDiff ⟨v₁.2, 2 * Q₁.2, 3 * R₁.2⟩ ⟨v₂.2, 2 * Q₂.2, 3 * R₂.2⟩ ≤ 3 * Δ := by
    have hdv := abs_coord_le_norm2 (v₁ - v₂); have hdQ := abs_coord_le_norm2 (Q₁ - Q₂); have hdR := abs_coord_le_norm2 (R₁ - R₂)
    simp only [Prod.fst_sub, Prod.snd_sub] at hdv hdQ hdR
    constructor <;> (unfold jetDiff jetNorm Jet2.sub; dsimp only)
    · rw [show 2 * Q₁.1 - 2 * Q₂.1 = 2 * (Q₁.1 - Q₂.1) by ring, show 3 * R₁.1 - 3 * R₂.1 = 3 * (R₁.1 - R₂.1) by ring,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      dsimp only [Δ]; linarith only [dist_nonneg (x := q₁) (y := q₂), hdv.1, hdQ.1, hdR.1, norm2_nonneg' (v₁ - v₂), norm2_nonneg' (Q₁ - Q₂)]
    · rw [show 2 * Q₁.2 - 2 * Q₂.2 = 2 * (Q₁.2 - Q₂.2) by ring, show 3 * R₁.2 - 3 * R₂.2 = 3 * (R₁.2 - R₂.2) by ring,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      dsimp only [Δ]; linarith only [dist_nonneg (x := q₁) (y := q₂), hdv.2, hdQ.2, hdR.2, norm2_nonneg' (v₁ - v₂), norm2_nonneg' (Q₁ - Q₂)]
  -- Layer norms (1 and 2) and diffs:
  have hdy11_1n : jetNorm (Jet2.sub (Jet2.mul (shearJetM K q₁ v₁ Q₁) ⟨v₁.1, 2 * Q₁.1, 3 * R₁.1⟩) ⟨v₁.2, 2 * Q₁.2, 3 * R₁.2⟩) ≤ 42 * K_max * M_QR ^ 2 := by
    have h1 := (jetNorm_mul_le _ _).trans (mul_le_mul hm1_n hd1_n.1 (jetNorm_nonneg _) (by positivity))
    linarith only [(jetNorm_sub_le _ _).trans (add_le_add h1 hd1_n.2), hKM_le]
  have hdy11_2n : jetNorm (Jet2.sub (Jet2.mul (shearJetM K q₂ v₂ Q₂) ⟨v₂.1, 2 * Q₂.1, 3 * R₂.1⟩) ⟨v₂.2, 2 * Q₂.2, 3 * R₂.2⟩) ≤ 42 * K_max * M_QR ^ 2 := by
    have h1 := (jetNorm_mul_le _ _).trans (mul_le_mul hm2_n hd2_n.1 (jetNorm_nonneg _) (by positivity))
    linarith only [(jetNorm_sub_le _ _).trans (add_le_add h1 hd2_n.2), hKM_le]
  have hdy11_d : jetDiff (Jet2.sub (Jet2.mul (shearJetM K q₁ v₁ Q₁) ⟨v₁.1, 2 * Q₁.1, 3 * R₁.1⟩) ⟨v₁.2, 2 * Q₁.2, 3 * R₁.2⟩)
      (Jet2.sub (Jet2.mul (shearJetM K q₂ v₂ Q₂) ⟨v₂.1, 2 * Q₂.1, 3 * R₂.1⟩) ⟨v₂.2, 2 * Q₂.2, 3 * R₂.2⟩) ≤ 69 * K_max * M_QR ^ 2 * Δ := by
    have hm := (jetDiff_mul_le _ _ _ _).trans (add_le_add
      (mul_le_mul hm_d hd1_n.1 (jetNorm_nonneg _) (by positivity))
      (mul_le_mul hm2_n hd_d.1 (jetDiff_nonneg _ _) (by positivity)))
    have h1 := (jetDiff_sub_le _ _ _ _).trans (add_le_add hm hd_d.2)
    have h2 : K_max * M_QR * Δ ≤ K_max * M_QR ^ 2 * Δ := by
      have : M_QR ≤ M_QR ^ 2 := by nlinarith only [hM]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hΔ_nn
    have h3 : Δ ≤ K_max * M_QR ^ 2 * Δ := le_mul_of_one_le_left hΔ_nn h1_KM2
    linarith only [h1, h2, h3]
  have hw01_1n := jetNorm_lin2_le (hB 0 0) (hB 0 1) (by positivity) hd1_n.1 hd1_n.2
  have hw02_1n := jetNorm_lin2_le (hB 1 0) (hB 1 1) (by positivity) hd1_n.1 hd1_n.2
  have hw01_2n := jetNorm_lin2_le (hB 0 0) (hB 0 1) (by positivity) hd2_n.1 hd2_n.2
  have hw02_2n := jetNorm_lin2_le (hB 1 0) (hB 1 1) (by positivity) hd2_n.1 hd2_n.2
  have hw11_1n := jetNorm_lin2_le (hB 0 0) (hB 0 1) (by positivity) hdy11_1n (hd1_n.1.trans (by linarith only [hKM_le, hM]))
  have hw12_1n := jetNorm_lin2_le (hB 1 0) (hB 1 1) (by positivity) hdy11_1n (hd1_n.1.trans (by linarith only [hKM_le, hM]))
  have hw11_2n := jetNorm_lin2_le (hB 0 0) (hB 0 1) (by positivity) hdy11_2n (hd2_n.1.trans (by linarith only [hKM_le, hM]))
  have hw12_2n := jetNorm_lin2_le (hB 1 0) (hB 1 1) (by positivity) hdy11_2n (hd2_n.1.trans (by linarith only [hKM_le, hM]))
  have he01_1n := jetNorm_neg1_le hw02_1n
  have he01_2n := jetNorm_neg1_le hw02_2n
  have he11_2n := jetNorm_neg1_le hw12_2n
  have hu01_1n := jetNorm_lin2_le (hBi 0 0) (hBi 0 1) (by positivity) he01_1n hw01_1n
  have hu02_1n := jetNorm_lin2_le (hBi 1 0) (hBi 1 1) (by positivity) he01_1n hw01_1n
  have hu01_2n := jetNorm_lin2_le (hBi 0 0) (hBi 0 1) (by positivity) he01_2n hw01_2n
  have hv01_1n := ((jetNorm_sub_le _ _).trans (add_le_add ((jetNorm_mul_le _ _).trans
    (mul_le_mul hm1_n hu01_1n (jetNorm_nonneg _) (by positivity))) hu02_1n)).trans
    (show (6 * K_max * M_QR) * (2 * Bi_n * (2 * B_n * (6 * M_QR))) + 2 * Bi_n * (2 * B_n * (6 * M_QR)) ≤
        168 * K_max * B_n * Bi_n * M_QR ^ 2 by
      have h3 := mul_le_mul_of_nonneg_left hKM_le (show 0 ≤ B_n * Bi_n by positivity); linarith only [h3])
  have hu01_1le : 2 * Bi_n * (2 * B_n * (6 * M_QR)) ≤ 168 * K_max * B_n * Bi_n * M_QR ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hKM_le (show 0 ≤ B_n * Bi_n by positivity)
    linarith only [h3, show 0 ≤ K_max * B_n * Bi_n * M_QR ^ 2 by positivity]
  have hz01_1n := jetNorm_lin2_le (hB 0 0) (hB 0 1) (by positivity) hv01_1n (hu01_1n.trans hu01_1le)
  have hz02_1n := jetNorm_lin2_le (hB 1 0) (hB 1 1) (by positivity) hv01_1n (hu01_1n.trans hu01_1le)
  have hw01_d := jetDiff_lin2_le (hB 0 0) (hB 0 1) (by positivity) hd_d.1 hd_d.2
  have hw02_d := jetDiff_lin2_le (hB 1 0) (hB 1 1) (by positivity) hd_d.1 hd_d.2
  have hΔ_KM2 : Δ ≤ K_max * M_QR ^ 2 * Δ := le_mul_of_one_le_left hΔ_nn h1_KM2
  have hw11_d := jetDiff_lin2_le (hB 0 0) (hB 0 1) (by positivity) hdy11_d (hd_d.1.trans (by linarith only [hΔ_KM2, hΔ_nn]))
  have hw12_d := jetDiff_lin2_le (hB 1 0) (hB 1 1) (by positivity) hdy11_d (hd_d.1.trans (by linarith only [hΔ_KM2, hΔ_nn]))
  have he01_d := jetDiff_neg1_le hw02_d
  have he11_d := jetDiff_neg1_le hw12_d
  have hu01_d := jetDiff_lin2_le (hBi 0 0) (hBi 0 1) (by positivity) he01_d hw01_d
  have hu02_d := jetDiff_lin2_le (hBi 1 0) (hBi 1 1) (by positivity) he01_d hw01_d
  have hv01_d := ((jetDiff_sub_le _ _ _ _).trans (add_le_add ((jetDiff_mul_le _ _ _ _).trans (add_le_add
      (mul_le_mul hm_d hu01_1n (jetNorm_nonneg _) (by positivity))
      (mul_le_mul hm2_n hu01_d (jetDiff_nonneg _ _) (by positivity)))) hu02_d)).trans
    (show (8 * K_max * M_QR * Δ) * (2 * Bi_n * (2 * B_n * (6 * M_QR))) +
        (6 * K_max * M_QR) * (2 * Bi_n * (2 * B_n * (3 * Δ))) + 2 * Bi_n * (2 * B_n * (3 * Δ)) ≤
        276 * K_max * B_n * Bi_n * M_QR ^ 2 * Δ by
      have h2 : K_max * B_n * Bi_n * M_QR * Δ ≤ K_max * B_n * Bi_n * M_QR ^ 2 * Δ := by
        have : M_QR ≤ M_QR ^ 2 := by nlinarith only [hM]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hΔ_nn
      have h3 : B_n * Bi_n * Δ ≤ K_max * B_n * Bi_n * M_QR ^ 2 * Δ := by
        have := mul_le_mul_of_nonneg_left hΔ_KM2 (show 0 ≤ B_n * Bi_n by positivity); linarith only [this]
      linarith only [h2, h3])
  have hu01_dle : 2 * Bi_n * (2 * B_n * (3 * Δ)) ≤ 276 * K_max * B_n * Bi_n * M_QR ^ 2 * Δ := by
    have h3 := mul_le_mul_of_nonneg_left hΔ_KM2 (show 0 ≤ B_n * Bi_n by positivity)
    linarith only [h3, show 0 ≤ K_max * B_n * Bi_n * M_QR ^ 2 * Δ by positivity]
  have hz01_d := jetDiff_lin2_le (hB 0 0) (hB 0 1) (by positivity) hv01_d (hu01_d.trans hu01_dle)
  have hz02_d := jetDiff_lin2_le (hB 1 0) (hB 1 1) (by positivity) hv01_d (hu01_d.trans hu01_dle)
  -- Combine into `num` and `den` diff bounds:
  have hP1 : K_max ^ 2 * B_n ^ 3 * Bi_n * M_QR ^ 4 ≤ K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6 := by
    have a := mul_le_mul (pow_le_pow_right₀ hK1 (by norm_num : 2 ≤ 4)) (pow_le_pow_right₀ hBn1 (by norm_num : 3 ≤ 6)) (by positivity) (by positivity)
    have b := mul_le_mul a (by nlinarith only [hBin1] : Bi_n ≤ Bi_n ^ 2) (by positivity) (by positivity)
    exact mul_le_mul b (pow_le_pow_right₀ hM (by norm_num : 4 ≤ 6)) (by positivity) (by positivity)
  have hP2 : K_max ^ 2 * B_n ^ 4 * M_QR ^ 6 ≤ K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6 := by
    have a := mul_le_mul (pow_le_pow_right₀ hK1 (by norm_num : 2 ≤ 4)) (pow_le_pow_right₀ hBn1 (by norm_num : 4 ≤ 6)) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (a.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBin1))) (by positivity)
  unfold shearJet2Parts; dsimp only
  have hnum_d := ((jetDiff_sub_le _ _ _ _).trans (add_le_add
    ((jetDiff_mul_le _ _ _ _).trans (add_le_add
      (mul_le_mul he11_d hz02_1n (jetNorm_nonneg _) (by positivity))
      (mul_le_mul he11_2n hz02_d (jetDiff_nonneg _ _) (by positivity))))
    ((jetDiff_mul_le _ _ _ _).trans (add_le_add
      (mul_le_mul hw11_d hz01_1n (jetNorm_nonneg _) (by positivity))
      (mul_le_mul hw11_2n hz01_d (jetDiff_nonneg _ _) (by positivity)))))).trans
    (show _ ≤ 185472 * (K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6) * Δ by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 185472)) hΔ_nn
      linarith only [hmul])
  have hw1sq_2n := (jetNorm_add_le _ _).trans (add_le_add
    ((jetNorm_mul_le _ _).trans (mul_le_mul hw11_2n hw11_2n (jetNorm_nonneg _) (by positivity)))
    ((jetNorm_mul_le _ _).trans (mul_le_mul hw12_2n hw12_2n (jetNorm_nonneg _) (by positivity))))
  have hw0sq_1n := (jetNorm_add_le _ _).trans (add_le_add
    ((jetNorm_mul_le _ _).trans (mul_le_mul hw01_1n hw01_1n (jetNorm_nonneg _) (by positivity)))
    ((jetNorm_mul_le _ _).trans (mul_le_mul hw02_1n hw02_1n (jetNorm_nonneg _) (by positivity))))
  have hw1sq_d := (jetDiff_add_le _ _ _ _).trans (add_le_add
    ((jetDiff_mul_le _ _ _ _).trans (add_le_add
      (mul_le_mul hw11_d hw11_1n (jetNorm_nonneg _) (by positivity))
      (mul_le_mul hw11_2n hw11_d (jetDiff_nonneg _ _) (by positivity))))
    ((jetDiff_mul_le _ _ _ _).trans (add_le_add
      (mul_le_mul hw12_d hw12_1n (jetNorm_nonneg _) (by positivity))
      (mul_le_mul hw12_2n hw12_d (jetDiff_nonneg _ _) (by positivity)))))
  have hw0sq_d := (jetDiff_add_le _ _ _ _).trans (add_le_add
    ((jetDiff_mul_le _ _ _ _).trans (add_le_add
      (mul_le_mul hw01_d hw01_1n (jetNorm_nonneg _) (by positivity))
      (mul_le_mul hw01_2n hw01_d (jetDiff_nonneg _ _) (by positivity))))
    ((jetDiff_mul_le _ _ _ _).trans (add_le_add
      (mul_le_mul hw02_d hw02_1n (jetNorm_nonneg _) (by positivity))
      (mul_le_mul hw02_2n hw02_d (jetDiff_nonneg _ _) (by positivity)))))
  have hden_d := ((jetDiff_mul_le _ _ _ _).trans (add_le_add
    (mul_le_mul hw1sq_d hw0sq_1n (jetNorm_nonneg _) (by positivity))
    (mul_le_mul hw1sq_2n hw0sq_d (jetDiff_nonneg _ _) (by positivity)))).trans
    (show _ ≤ 18000000 * (K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6) * Δ by
      have hM56 : M_QR ^ 5 ≤ M_QR ^ 6 := pow_le_pow_right₀ hM (by norm_num)
      have h2 : 4064256 * (K_max ^ 2 * B_n ^ 4 * M_QR ^ 5) * Δ ≤ 4064256 * (K_max ^ 2 * B_n ^ 4 * M_QR ^ 6) * Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM56 (by positivity)) (by norm_num)) hΔ_nn
      have h3 : 18000000 * (K_max ^ 2 * B_n ^ 4 * M_QR ^ 6) * Δ ≤
          18000000 * (K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6) * Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 (by norm_num)) hΔ_nn
      have hnn : 0 ≤ K_max ^ 2 * B_n ^ 4 * M_QR ^ 6 * Δ := by positivity
      linarith only [h2, h3, hnn])
  have hPos : 0 ≤ K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2 * M_QR ^ 6 * Δ := by positivity
  linarith only [hnum_d, hden_d, hPos]

private lemma shearJet2Parts_den_c0_ge {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {A K : ℝ} {d : SineSchedule} (hK : |K| ≤ |A| * scheduleMaxK d)
    (q : RadianCircle) {v Q R : ℝ × ℝ} (hv : norm2 v = 1) :
    (matNorm2 B⁻¹ + 1)⁻¹ ^ 4 * (4 + |A| * scheduleMaxK d)⁻¹ ^ 2 ≤
      |(shearJet2Parts B K q v Q R).2.c0| := by
  set Bi_n : ℝ := matNorm2 B⁻¹ + 1
  set L_M : ℝ := 4 + |A| * scheduleMaxK d
  have hBi_pos : 0 < Bi_n := by dsimp only [Bi_n]; linarith only [matNorm2_nonneg B⁻¹]
  have hLM_pos : 0 < L_M := by have := one_le_scheduleMaxK d; dsimp only [L_M]; positivity
  set w0 := matApp B v
  set v1 : ℝ × ℝ := ((2 + K * cosRad q) * v.1 - v.2, v.1)
  set w1 := matApp B v1
  have hBw0 : Bi_n⁻¹ ≤ norm2 w0 := by
    have h1 : 1 = norm2 (matApp B⁻¹ w0) := by rw [← hv]; dsimp only [w0]; rw [matApp_inv_matApp hB]
    have h2 : norm2 (matApp B⁻¹ w0) ≤ Bi_n * norm2 w0 :=
      (norm2_matApp_le B⁻¹ w0).trans (mul_le_mul_of_nonneg_right (by dsimp only [Bi_n]; linarith only []) (norm2_nonneg' _))
    rw [← h1] at h2; exact (inv_le_iff_one_le_mul₀' hBi_pos).mpr h2
  have hv1_lo : L_M⁻¹ ≤ norm2 v1 := by
    set M_inv : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 2 + K * cosRad q]
    have hrec : matApp M_inv v1 = v := by ext <;> simp [M_inv, matApp, v1]
    have hMn : matNorm2 M_inv ≤ L_M := by
      unfold matNorm2 M_inv
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, abs_zero, abs_one, abs_neg]
      have h1 : |2 + K * cosRad q| ≤ 2 + |A| * scheduleMaxK d := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
        nlinarith only [mul_le_mul hK (abs_cosRad_le1 q) (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)]
      dsimp only [L_M]; linarith only [h1]
    have h2 : 1 ≤ L_M * norm2 v1 := by
      rw [← hv, ← hrec]; exact (norm2_matApp_le M_inv v1).trans (mul_le_mul_of_nonneg_right hMn (norm2_nonneg' _))
    exact (inv_le_iff_one_le_mul₀' hLM_pos).mpr h2
  have hBw1 : Bi_n⁻¹ * L_M⁻¹ ≤ norm2 w1 := by
    have h1 : norm2 v1 = norm2 (matApp B⁻¹ w1) := by dsimp only [w1]; rw [matApp_inv_matApp hB]
    have h2 : norm2 v1 ≤ Bi_n * norm2 w1 := by
      rw [h1]; exact (norm2_matApp_le B⁻¹ w1).trans (mul_le_mul_of_nonneg_right (by dsimp only [Bi_n]; linarith only []) (norm2_nonneg' _))
    have h3 : L_M⁻¹ ≤ Bi_n * norm2 w1 := hv1_lo.trans h2
    calc Bi_n⁻¹ * L_M⁻¹ ≤ Bi_n⁻¹ * (Bi_n * norm2 w1) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = norm2 w1 := by field_simp [hBi_pos.ne']
  have hs0 : Bi_n⁻¹ ^ 2 ≤ w0.1 * w0.1 + w0.2 * w0.2 := by
    have := pow_le_pow_left₀ (by positivity) hBw0 2
    rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this; simpa [normSq2, sq] using this
  have hs1 : (Bi_n⁻¹ * L_M⁻¹) ^ 2 ≤ w1.1 * w1.1 + w1.2 * w1.2 := by
    have := pow_le_pow_left₀ (by positivity) hBw1 2
    rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this; simpa [normSq2, sq] using this
  have hden_eq : (shearJet2Parts B K q v Q R).2.c0 = (w1.1 * w1.1 + w1.2 * w1.2) * (w0.1 * w0.1 + w0.2 * w0.2) := by
    dsimp only [shearJet2Parts, shearJetM, Jet2.mul, Jet2.add, Jet2.sub, Jet2.smul, Jet2.const, matApp, w0, w1, v1]
  have hw1_nn : 0 ≤ w1.1 * w1.1 + w1.2 * w1.2 := by nlinarith only [sq_nonneg w1.1, sq_nonneg w1.2]
  have hw0_nn : 0 ≤ w0.1 * w0.1 + w0.2 * w0.2 := by nlinarith only [sq_nonneg w0.1, sq_nonneg w0.2]
  rw [hden_eq, abs_of_nonneg (mul_nonneg hw1_nn hw0_nn)]
  refine (mul_le_mul hs1 hs0 (by positivity) hw1_nn).trans_eq' ?_
  ring

/-- Uniform polynomial Lipschitz estimate for `(shearJet2 B K q v Q R).c2`. -/
lemma shearJet2_c2_lip {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) (A : ℝ) (d : SineSchedule) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ {K : ℝ}, |K| ≤ |A| * scheduleMaxK d →
      ∀ (q₁ q₂ : RadianCircle) (v₁ v₂ Q₁ Q₂ R₁ R₂ : ℝ × ℝ) {M_QR : ℝ}, 1 ≤ M_QR →
        norm2 v₁ = 1 → norm2 v₂ = 1 →
        norm2 Q₁ ≤ M_QR → norm2 Q₂ ≤ M_QR → norm2 R₁ ≤ M_QR → norm2 R₂ ≤ M_QR →
        |(shearJet2 B K q₁ v₁ Q₁ R₁).c2 - (shearJet2 B K q₂ v₂ Q₂ R₂).c2| ≤
          C_sh * M_QR ^ 36 * (dist q₁ q₂ + norm2 (v₁ - v₂) + norm2 (Q₁ - Q₂) + norm2 (R₁ - R₂)) := by
  set K_max : ℝ := |A| * scheduleMaxK d + 1
  set B_n : ℝ := matNorm2 B + 1
  set Bi_n : ℝ := matNorm2 B⁻¹ + 1
  set L_M : ℝ := 4 + |A| * scheduleMaxK d
  set δ_B : ℝ := Bi_n⁻¹ ^ 4 * L_M⁻¹ ^ 2
  set C_0 : ℝ := 5000000 * K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2
  set C_sh : ℝ := 24 * C_0 ^ 5 / δ_B ^ 6 * (20000000 * K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2)
  have hK1 : 1 ≤ K_max := by have := one_le_scheduleMaxK d; dsimp only [K_max]; nlinarith [abs_nonneg A]
  have hBn1 : 1 ≤ B_n := by dsimp only [B_n]; linarith only [matNorm2_nonneg B]
  have hBin1 : 1 ≤ Bi_n := by dsimp only [Bi_n]; linarith only [matNorm2_nonneg B⁻¹]
  have hLM_pos : 0 < L_M := by have := one_le_scheduleMaxK d; dsimp only [L_M]; positivity
  have hδB_pos : 0 < δ_B := by dsimp only [δ_B]; positivity
  have hC0_ge1 : 1 ≤ C_0 := by
    have p1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1 (n := 4)) (one_le_pow₀ hBn1 (n := 6))
    have p2 := one_le_mul_of_one_le_of_one_le p1 (one_le_pow₀ hBin1 (n := 2))
    dsimp only [C_0]; linarith only [p2]
  refine ⟨C_sh, by dsimp only [C_sh]; positivity, fun {K} hK q₁ q₂ v₁ v₂ Q₁ Q₂ R₁ R₂ {M_QR} hMQR hv₁ hv₂ hQ₁ hQ₂ hR₁ hR₂ => ?_⟩
  have hK_le : |K| ≤ K_max := hK.trans (by dsimp only [K_max]; linarith only [])
  have hn1 := shearJet2Parts_norm_le (B := B) hK_le hK1 hMQR q₁ hv₁ hQ₁ hR₁
  have hn2 := shearJet2Parts_norm_le (B := B) hK_le hK1 hMQR q₂ hv₂ hQ₂ hR₂
  have hd := shearJet2Parts_diff_le (B := B) hK_le hK1 hMQR q₁ q₂ hv₁ hv₂ hQ₁ hQ₂ hR₁ hR₂
  have hlo1 := shearJet2Parts_den_c0_ge hB hK q₁ hv₁ (Q := Q₁) (R := R₁)
  have hlo2 := shearJet2Parts_den_c0_ge hB hK q₂ hv₂ (Q := Q₂) (R := R₂)
  have hMall1 : 1 ≤ C_0 * M_QR ^ 6 := one_le_mul_of_one_le_of_one_le hC0_ge1 (one_le_pow₀ hMQR)
  have hmain := abs_div_c2_sub_le hMall1 hδB_pos hn1.1 hn2.1 hn1.2 hn2.2 hlo1 hlo2
  rw [shearJet2_eq_div, shearJet2_eq_div]
  have hfac_nn : 0 ≤ 24 * (C_0 * M_QR ^ 6) ^ 5 / δ_B ^ 6 := by positivity
  have hring : ∀ (a b c m x : ℝ), 24 * (a * m ^ 6) ^ 5 / b ^ 6 * (c * m ^ 6 * x) =
      (24 * a ^ 5 / b ^ 6 * c) * m ^ 36 * x := fun a b c m x => by ring
  refine hmain.trans ((mul_le_mul_of_nonneg_left hd hfac_nn).trans_eq ?_)
  exact hring C_0 δ_B (20000000 * K_max ^ 4 * B_n ^ 6 * Bi_n ^ 2) M_QR _

end SmallParameterStandardMap.Rigidity.R09
