module

public import SmallParameterStandardMap.Rigidity.R09.Step3a2b_ShearObsIdent

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a3a): `Jet2` Norm/Div Calculus, `unitS` Alignment & Matrix Telescoping

Provides the reusable analytic-algebraic building blocks for `Step3a3b_ShearJetLip` and
`Step3a3c_ShearExpComparison`:
1. `jetNorm` & `jetDiff` submultiplicative norm calculus on `Jet2` + `abs_div_c2_sub_le`.
2. `shearObs_eq_unitS`: invariance of `shearObs` under replacing `scheduleYSel` by `unitS`.
3. `exists_sign_norm2_sub_le_two_mul_det2`: orientation alignment for unit vectors.
4. `matNorm2_cocycleStep_{fwd,back}_le` & `matNorm2_cocycleStep_{fwd,back}_sub_le`:
   finite-step matrix norm and Lipschitz telescoping bounds for `cocycleStep`.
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

/-! ### 1. `jetNorm` & `jetDiff` submultiplicative calculus on `Jet2` -/

def jetNorm (a : Jet2) : ℝ := |a.c0| + |a.c1| + |a.c2|

def jetDiff (a b : Jet2) : ℝ := jetNorm (Jet2.sub a b)

lemma jetNorm_nonneg (a : Jet2) : 0 ≤ jetNorm a := by
  unfold jetNorm; positivity

lemma jetDiff_nonneg (a b : Jet2) : 0 ≤ jetDiff a b := jetNorm_nonneg _

lemma abs_c0_le_jetNorm (a : Jet2) : |a.c0| ≤ jetNorm a := by
  unfold jetNorm; linarith [abs_nonneg a.c1, abs_nonneg a.c2]

lemma abs_c1_le_jetNorm (a : Jet2) : |a.c1| ≤ jetNorm a := by
  unfold jetNorm; linarith [abs_nonneg a.c0, abs_nonneg a.c2]

lemma abs_c2_le_jetNorm (a : Jet2) : |a.c2| ≤ jetNorm a := by
  unfold jetNorm; linarith [abs_nonneg a.c0, abs_nonneg a.c1]

lemma jetNorm_add_le (a b : Jet2) : jetNorm (Jet2.add a b) ≤ jetNorm a + jetNorm b := by
  unfold jetNorm Jet2.add; dsimp only
  linarith [abs_add_le a.c0 b.c0, abs_add_le a.c1 b.c1, abs_add_le a.c2 b.c2]

lemma jetNorm_sub_le (a b : Jet2) : jetNorm (Jet2.sub a b) ≤ jetNorm a + jetNorm b := by
  unfold jetNorm Jet2.sub; dsimp only
  linarith [abs_sub a.c0 b.c0, abs_sub a.c1 b.c1, abs_sub a.c2 b.c2]

lemma jetNorm_smul (c : ℝ) (a : Jet2) : jetNorm (Jet2.smul c a) = |c| * jetNorm a := by
  unfold jetNorm Jet2.smul; dsimp only; simp only [abs_mul]; ring

lemma jetNorm_mul_le (a b : Jet2) : jetNorm (Jet2.mul a b) ≤ jetNorm a * jetNorm b := by
  unfold jetNorm Jet2.mul; dsimp only
  have h1 : |a.c1 * b.c0 + a.c0 * b.c1| ≤ |a.c1| * |b.c0| + |a.c0| * |b.c1| := by
    simpa only [abs_mul] using abs_add_le (a.c1 * b.c0) (a.c0 * b.c1)
  have h2 : |a.c2 * b.c0 + a.c1 * b.c1 + a.c0 * b.c2| ≤
      |a.c2| * |b.c0| + |a.c1| * |b.c1| + |a.c0| * |b.c2| := by
    have h2a := abs_add_le (a.c2 * b.c0 + a.c1 * b.c1) (a.c0 * b.c2)
    have h2b := abs_add_le (a.c2 * b.c0) (a.c1 * b.c1)
    simp only [abs_mul] at h2a h2b; linarith
  rw [abs_mul]
  nlinarith [abs_nonneg a.c0, abs_nonneg a.c1, abs_nonneg a.c2,
    abs_nonneg b.c0, abs_nonneg b.c1, abs_nonneg b.c2]

lemma jetDiff_add_le (a₁ a₂ b₁ b₂ : Jet2) :
    jetDiff (Jet2.add a₁ b₁) (Jet2.add a₂ b₂) ≤ jetDiff a₁ a₂ + jetDiff b₁ b₂ := by
  have heq : Jet2.sub (Jet2.add a₁ b₁) (Jet2.add a₂ b₂) = Jet2.add (Jet2.sub a₁ a₂) (Jet2.sub b₁ b₂) := by
    simp [Jet2.sub, Jet2.add]; constructor <;> [ring; constructor <;> ring]
  unfold jetDiff; rw [heq]; exact jetNorm_add_le _ _

lemma jetDiff_sub_le (a₁ a₂ b₁ b₂ : Jet2) :
    jetDiff (Jet2.sub a₁ b₁) (Jet2.sub a₂ b₂) ≤ jetDiff a₁ a₂ + jetDiff b₁ b₂ := by
  have heq : Jet2.sub (Jet2.sub a₁ b₁) (Jet2.sub a₂ b₂) = Jet2.sub (Jet2.sub a₁ a₂) (Jet2.sub b₁ b₂) := by
    simp [Jet2.sub]; constructor <;> [ring; constructor <;> ring]
  unfold jetDiff; rw [heq]; exact jetNorm_sub_le _ _

lemma jetDiff_smul (c : ℝ) (a₁ a₂ : Jet2) :
    jetDiff (Jet2.smul c a₁) (Jet2.smul c a₂) = |c| * jetDiff a₁ a₂ := by
  have heq : Jet2.sub (Jet2.smul c a₁) (Jet2.smul c a₂) = Jet2.smul c (Jet2.sub a₁ a₂) := by
    simp [Jet2.sub, Jet2.smul]; constructor <;> [ring; constructor <;> ring]
  unfold jetDiff; rw [heq]; exact jetNorm_smul c _

lemma jetDiff_mul_le (a₁ a₂ b₁ b₂ : Jet2) :
    jetDiff (Jet2.mul a₁ b₁) (Jet2.mul a₂ b₂) ≤
      jetDiff a₁ a₂ * jetNorm b₁ + jetNorm a₂ * jetDiff b₁ b₂ := by
  have heq : Jet2.sub (Jet2.mul a₁ b₁) (Jet2.mul a₂ b₂) =
      Jet2.add (Jet2.mul (Jet2.sub a₁ a₂) b₁) (Jet2.mul a₂ (Jet2.sub b₁ b₂)) := by
    simp [Jet2.sub, Jet2.add, Jet2.mul]; constructor <;> [ring; constructor <;> ring]
  unfold jetDiff; rw [heq]
  exact (jetNorm_add_le _ _).trans (add_le_add (jetNorm_mul_le _ _) (jetNorm_mul_le _ _))

lemma abs_div_c2_sub_le {a₁ a₂ b₁ b₂ : Jet2} {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ)
    (ha₁ : jetNorm a₁ ≤ M) (ha₂ : jetNorm a₂ ≤ M) (hb₁ : jetNorm b₁ ≤ M) (hb₂ : jetNorm b₂ ≤ M)
    (hd₁ : δ ≤ |b₁.c0|) (hd₂ : δ ≤ |b₂.c0|) :
    |(Jet2.div a₁ b₁).c2 - (Jet2.div a₂ b₂).c2| ≤
      24 * M ^ 5 / δ ^ 6 * (jetDiff a₁ a₂ + jetDiff b₁ b₂) := by
  set N₁ := a₁.c2 * b₁.c0 ^ 2 - a₁.c1 * b₁.c0 * b₁.c1 + a₁.c0 * (b₁.c1 ^ 2 - b₁.c0 * b₁.c2)
  set N₂ := a₂.c2 * b₂.c0 ^ 2 - a₂.c1 * b₂.c0 * b₂.c1 + a₂.c0 * (b₂.c1 ^ 2 - b₂.c0 * b₂.c2)
  set d₁ := b₁.c0 ^ 3
  set d₂ := b₂.c0 ^ 3
  have hd1_ge : δ ^ 3 ≤ |d₁| := by
    dsimp only [d₁]; rw [abs_pow]; exact pow_le_pow_left₀ hδ.le hd₁ 3
  have hd2_ge : δ ^ 3 ≤ |d₂| := by
    dsimp only [d₂]; rw [abs_pow]; exact pow_le_pow_left₀ hδ.le hd₂ 3
  have hd1_ne : d₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at hd1_ge; linarith [pow_pos hδ 3]
  have hd2_ne : d₂ ≠ 0 := by intro h0; rw [h0, abs_zero] at hd2_ge; linarith [pow_pos hδ 3]
  have hM0 : 0 ≤ M := by linarith
  have hba1 : |b₁.c0| ≤ M := (abs_c0_le_jetNorm b₁).trans hb₁
  have hba2 : |b₂.c0| ≤ M := (abs_c0_le_jetNorm b₂).trans hb₂
  have hN2 : |N₂| ≤ 4 * M ^ 3 := by
    have a0 := (abs_c0_le_jetNorm a₂).trans ha₂
    have a1 := (abs_c1_le_jetNorm a₂).trans ha₂
    have a2 := (abs_c2_le_jetNorm a₂).trans ha₂
    have b0 := (abs_c0_le_jetNorm b₂).trans hb₂
    have b1 := (abs_c1_le_jetNorm b₂).trans hb₂
    have b2 := (abs_c2_le_jetNorm b₂).trans hb₂
    have htri : |N₂| ≤ |a₂.c2| * |b₂.c0| ^ 2 + |a₂.c1| * |b₂.c0| * |b₂.c1| +
        |a₂.c0| * (|b₂.c1| ^ 2 + |b₂.c0| * |b₂.c2|) := by
      dsimp only [N₂]
      have hs : |b₂.c1 ^ 2 - b₂.c0 * b₂.c2| ≤ |b₂.c1| ^ 2 + |b₂.c0| * |b₂.c2| := by
        have h := abs_sub (b₂.c1 ^ 2) (b₂.c0 * b₂.c2); rwa [abs_pow, abs_mul] at h
      calc |a₂.c2 * b₂.c0 ^ 2 - a₂.c1 * b₂.c0 * b₂.c1 + a₂.c0 * (b₂.c1 ^ 2 - b₂.c0 * b₂.c2)|
          ≤ |a₂.c2 * b₂.c0 ^ 2 - a₂.c1 * b₂.c0 * b₂.c1| + |a₂.c0 * (b₂.c1 ^ 2 - b₂.c0 * b₂.c2)| := abs_add_le _ _
        _ ≤ (|a₂.c2 * b₂.c0 ^ 2| + |a₂.c1 * b₂.c0 * b₂.c1|) + |a₂.c0| * |b₂.c1 ^ 2 - b₂.c0 * b₂.c2| := by
            rw [abs_mul]; exact add_le_add (abs_sub _ _) le_rfl
        _ ≤ (|a₂.c2| * |b₂.c0| ^ 2 + |a₂.c1| * |b₂.c0| * |b₂.c1|) + |a₂.c0| * (|b₂.c1| ^ 2 + |b₂.c0| * |b₂.c2|) := by
            simp only [abs_mul, abs_pow]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    have t1 : |a₂.c2| * |b₂.c0| ^ 2 ≤ M ^ 3 := by nlinarith [pow_le_pow_left₀ (abs_nonneg _) b0 2]
    have t2 : |a₂.c1| * |b₂.c0| * |b₂.c1| ≤ M ^ 3 := by
      have : |a₂.c1| * |b₂.c0| ≤ M * M := mul_le_mul a1 b0 (abs_nonneg _) hM0
      nlinarith [mul_le_mul this b1 (abs_nonneg _) (by positivity)]
    have t3 : |a₂.c0| * (|b₂.c1| ^ 2 + |b₂.c0| * |b₂.c2|) ≤ 2 * M ^ 3 := by
      have s1 : |b₂.c1| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) b1 2
      have s2 : |b₂.c0| * |b₂.c2| ≤ M * M := mul_le_mul b0 b2 (abs_nonneg _) hM0
      nlinarith [mul_le_mul a0 (show |b₂.c1| ^ 2 + |b₂.c0| * |b₂.c2| ≤ 2 * M ^ 2 by nlinarith) (by positivity) hM0]
    linarith only [htri, t1, t2, t3]
  have hd_diff : |d₂ - d₁| ≤ 3 * M ^ 2 * jetDiff b₁ b₂ := by
    have hfac : d₂ - d₁ = -(b₁.c0 - b₂.c0) * (b₁.c0 ^ 2 + b₁.c0 * b₂.c0 + b₂.c0 ^ 2) := by dsimp only [d₁, d₂]; ring
    rw [hfac, abs_mul, abs_neg]
    have h0 : |b₁.c0 - b₂.c0| ≤ jetDiff b₁ b₂ := abs_c0_le_jetNorm (Jet2.sub b₁ b₂)
    have hq : |b₁.c0 ^ 2 + b₁.c0 * b₂.c0 + b₂.c0 ^ 2| ≤ 3 * M ^ 2 := by
      have htri := (abs_add_le (b₁.c0 ^ 2 + b₁.c0 * b₂.c0) (b₂.c0 ^ 2)).trans
        (add_le_add (abs_add_le (b₁.c0 ^ 2) (b₁.c0 * b₂.c0)) le_rfl)
      simp only [abs_pow, abs_mul] at htri
      have s1 : |b₁.c0| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hba1 2
      have s2 : |b₂.c0| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hba2 2
      have s3 : |b₁.c0| * |b₂.c0| ≤ M * M := mul_le_mul hba1 hba2 (abs_nonneg _) hM0
      linarith only [htri, s1, s2, s3]
    exact (mul_le_mul h0 hq (abs_nonneg _) (jetDiff_nonneg _ _)).trans_eq (by ring)
  have htrip : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : ℝ, |x₁| ≤ M → |x₂| ≤ M → |y₁| ≤ M → |y₂| ≤ M → |z₁| ≤ M → |z₂| ≤ M →
      |x₁ * y₁ * z₁ - x₂ * y₂ * z₂| ≤ M ^ 2 * (|x₁ - x₂| + |y₁ - y₂| + |z₁ - z₂|) := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx₂ hy₁ hy₂ hz₁ hz₂
    have heq : x₁ * y₁ * z₁ - x₂ * y₂ * z₂ =
        (x₁ - x₂) * (y₁ * z₁) + (y₁ - y₂) * (x₂ * z₁) + (z₁ - z₂) * (x₂ * y₂) := by ring
    rw [heq]
    have htri := (abs_add_le ((x₁ - x₂) * (y₁ * z₁) + (y₁ - y₂) * (x₂ * z₁)) ((z₁ - z₂) * (x₂ * y₂))).trans
      (add_le_add (abs_add_le ((x₁ - x₂) * (y₁ * z₁)) ((y₁ - y₂) * (x₂ * z₁))) le_rfl)
    simp only [abs_mul] at htri
    have p1 : |y₁| * |z₁| ≤ M ^ 2 := by nlinarith [mul_le_mul hy₁ hz₁ (abs_nonneg _) hM0]
    have p2 : |x₂| * |z₁| ≤ M ^ 2 := by nlinarith [mul_le_mul hx₂ hz₁ (abs_nonneg _) hM0]
    have p3 : |x₂| * |y₂| ≤ M ^ 2 := by nlinarith [mul_le_mul hx₂ hy₂ (abs_nonneg _) hM0]
    nlinarith [mul_le_mul_of_nonneg_left p1 (abs_nonneg (x₁ - x₂)),
      mul_le_mul_of_nonneg_left p2 (abs_nonneg (y₁ - y₂)),
      mul_le_mul_of_nonneg_left p3 (abs_nonneg (z₁ - z₂))]
  have hN_diff : |N₁ - N₂| ≤ 12 * M ^ 2 * (jetDiff a₁ a₂ + jetDiff b₁ b₂) := by
    have heq : N₁ - N₂ =
        (a₁.c2 * b₁.c0 * b₁.c0 - a₂.c2 * b₂.c0 * b₂.c0) -
        (a₁.c1 * b₁.c0 * b₁.c1 - a₂.c1 * b₂.c0 * b₂.c1) +
        (a₁.c0 * b₁.c1 * b₁.c1 - a₂.c0 * b₂.c1 * b₂.c1) -
        (a₁.c0 * b₁.c0 * b₁.c2 - a₂.c0 * b₂.c0 * b₂.c2) := by dsimp only [N₁, N₂]; ring
    rw [heq]
    have h1 := htrip a₁.c2 a₂.c2 b₁.c0 b₂.c0 b₁.c0 b₂.c0 ((abs_c2_le_jetNorm _).trans ha₁)
      ((abs_c2_le_jetNorm _).trans ha₂) hba1 hba2 hba1 hba2
    have h2 := htrip a₁.c1 a₂.c1 b₁.c0 b₂.c0 b₁.c1 b₂.c1 ((abs_c1_le_jetNorm _).trans ha₁)
      ((abs_c1_le_jetNorm _).trans ha₂) hba1 hba2 ((abs_c1_le_jetNorm _).trans hb₁) ((abs_c1_le_jetNorm _).trans hb₂)
    have h3 := htrip a₁.c0 a₂.c0 b₁.c1 b₂.c1 b₁.c1 b₂.c1 ((abs_c0_le_jetNorm _).trans ha₁)
      ((abs_c0_le_jetNorm _).trans ha₂) ((abs_c1_le_jetNorm _).trans hb₁) ((abs_c1_le_jetNorm _).trans hb₂)
      ((abs_c1_le_jetNorm _).trans hb₁) ((abs_c1_le_jetNorm _).trans hb₂)
    have h4 := htrip a₁.c0 a₂.c0 b₁.c0 b₂.c0 b₁.c2 b₂.c2 ((abs_c0_le_jetNorm _).trans ha₁)
      ((abs_c0_le_jetNorm _).trans ha₂) hba1 hba2 ((abs_c2_le_jetNorm _).trans hb₁) ((abs_c2_le_jetNorm _).trans hb₂)
    have hda_s : |a₁.c2 - a₂.c2| + |a₁.c1 - a₂.c1| + |a₁.c0 - a₂.c0| + |a₁.c0 - a₂.c0| ≤ 4 * jetDiff a₁ a₂ := by
      unfold jetDiff jetNorm Jet2.sub; dsimp only
      linarith [abs_nonneg (a₁.c0 - a₂.c0), abs_nonneg (a₁.c1 - a₂.c1), abs_nonneg (a₁.c2 - a₂.c2)]
    have hdb_s : (|b₁.c0 - b₂.c0| + |b₁.c0 - b₂.c0|) + (|b₁.c0 - b₂.c0| + |b₁.c1 - b₂.c1|) +
        (|b₁.c1 - b₂.c1| + |b₁.c1 - b₂.c1|) + (|b₁.c0 - b₂.c0| + |b₁.c2 - b₂.c2|) ≤ 8 * jetDiff b₁ b₂ := by
      unfold jetDiff jetNorm Jet2.sub; dsimp only
      linarith [abs_nonneg (b₁.c0 - b₂.c0), abs_nonneg (b₁.c1 - b₂.c1), abs_nonneg (b₁.c2 - b₂.c2)]
    have htri1 := abs_sub (a₁.c2 * b₁.c0 * b₁.c0 - a₂.c2 * b₂.c0 * b₂.c0 -
      (a₁.c1 * b₁.c0 * b₁.c1 - a₂.c1 * b₂.c0 * b₂.c1) + (a₁.c0 * b₁.c1 * b₁.c1 - a₂.c0 * b₂.c1 * b₂.c1))
      (a₁.c0 * b₁.c0 * b₁.c2 - a₂.c0 * b₂.c0 * b₂.c2)
    have htri2 := abs_add_le (a₁.c2 * b₁.c0 * b₁.c0 - a₂.c2 * b₂.c0 * b₂.c0 -
      (a₁.c1 * b₁.c0 * b₁.c1 - a₂.c1 * b₂.c0 * b₂.c1)) (a₁.c0 * b₁.c1 * b₁.c1 - a₂.c0 * b₂.c1 * b₂.c1)
    have htri3 := abs_sub (a₁.c2 * b₁.c0 * b₁.c0 - a₂.c2 * b₂.c0 * b₂.c0)
      (a₁.c1 * b₁.c0 * b₁.c1 - a₂.c1 * b₂.c0 * b₂.c1)
    have hda_m := mul_le_mul_of_nonneg_left hda_s (sq_nonneg M)
    have hdb_m := mul_le_mul_of_nonneg_left hdb_s (sq_nonneg M)
    have ha_nn : 0 ≤ M ^ 2 * jetDiff a₁ a₂ := mul_nonneg (sq_nonneg M) (jetDiff_nonneg _ _)
    have hb_nn : 0 ≤ M ^ 2 * jetDiff b₁ b₂ := mul_nonneg (sq_nonneg M) (jetDiff_nonneg _ _)
    linarith only [htri1, htri2, htri3, h1, h2, h3, h4, hda_m, hdb_m, ha_nn, hb_nn]
  have hdiv_eq : (Jet2.div a₁ b₁).c2 - (Jet2.div a₂ b₂).c2 = ((N₁ - N₂) * d₂ + N₂ * (d₂ - d₁)) / (d₁ * d₂) := by
    unfold Jet2.div; dsimp only; change N₁ / d₁ - N₂ / d₂ = _; field_simp [hd1_ne, hd2_ne]; ring
  rw [hdiv_eq, abs_div, abs_mul]
  have hd2_le : |d₂| ≤ M ^ 3 := by dsimp only [d₂]; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hba2 3
  have hdd_nn : 0 ≤ jetDiff a₁ a₂ + jetDiff b₁ b₂ := add_nonneg (jetDiff_nonneg _ _) (jetDiff_nonneg _ _)
  have hnum_bd : |(N₁ - N₂) * d₂ + N₂ * (d₂ - d₁)| ≤ 24 * M ^ 5 * (jetDiff a₁ a₂ + jetDiff b₁ b₂) := by
    have h1 := (abs_add_le ((N₁ - N₂) * d₂) (N₂ * (d₂ - d₁)))
    simp only [abs_mul] at h1
    have t1 : |N₁ - N₂| * |d₂| ≤ 12 * M ^ 5 * (jetDiff a₁ a₂ + jetDiff b₁ b₂) :=
      (mul_le_mul hN_diff hd2_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t2 : |N₂| * |d₂ - d₁| ≤ 12 * M ^ 5 * jetDiff b₁ b₂ :=
      (mul_le_mul hN2 hd_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hda_nn : 0 ≤ jetDiff a₁ a₂ := jetDiff_nonneg _ _
    nlinarith only [h1, t1, t2, hda_nn, pow_nonneg hM0 5]
  have hden_ge : δ ^ 6 ≤ |d₁| * |d₂| := by
    calc δ ^ 6 = δ ^ 3 * δ ^ 3 := by ring
      _ ≤ |d₁| * |d₂| := mul_le_mul hd1_ge hd2_ge (by positivity) (abs_nonneg _)
  calc |(N₁ - N₂) * d₂ + N₂ * (d₂ - d₁)| / (|d₁| * |d₂|)
      ≤ (24 * M ^ 5 * (jetDiff a₁ a₂ + jetDiff b₁ b₂)) / δ ^ 6 :=
        div_le_div₀ (by positivity) hnum_bd (pow_pos hδ 6) hden_ge
    _ = 24 * M ^ 5 / δ ^ 6 * (jetDiff a₁ a₂ + jetDiff b₁ b₂) := by ring

/-! ### 2. `shearObs_eq_unitS` and unit-vector orientation alignment -/

lemma shearObs_eq_unitS {B : Matrix (Fin 2) (Fin 2) ℝ} {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    shearObs B A d z =
      (shearJet2 B (A * d.entry z.1.val) z.2.1 (unitS A d z)
        (jetQuadCoeff A d z (unitS A d z)) (jetCubCoeff A d z (unitS A d z))).c2 := by
  simp only [shearObs, hz, ↓reduceIte]
  have hsu := scheduleSel_spec_of_regular (Classical.choose_spec (unitU_unitS_spec hz).2.2.2)
  have hy_norm : normSq2 (scheduleYSel A d z) = 1 := normSq2_scheduleYSel A d z
  have hs_norm : norm2 (unitS A d z) = 1 := (unitU_unitS_spec hz).2.1
  have hs_ne : unitS A d z ≠ 0 := fun h0 => by rw [h0] at hs_norm; simp [norm2, normSq2] at hs_norm
  have hcol : det2 (scheduleYSel A d z) (unitS A d z) = 0 := hsu.2.1
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hs_ne hcol
  have hc_sq : c ^ 2 = 1 := by
    have h1 : normSq2 (c • unitS A d z) = c ^ 2 * normSq2 (unitS A d z) := by unfold normSq2; simp; ring
    have h2 : normSq2 (unitS A d z) = 1 := by
      have := congrArg (· ^ 2) hs_norm; rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this; simpa using this
    rw [← hc, hy_norm, h2, mul_one] at h1; exact h1.symm
  rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
  · rw [hc, one_smul]
  · rw [hc, jetQuadCoeff_smul, jetCubCoeff_smul]
    have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    have h2 : (-1 : ℝ) ^ 3 = -1 := by norm_num
    rw [h1, h2, one_smul, neg_one_smul, neg_one_smul, shearJet2_neg_c2]

lemma exists_sign_norm2_sub_le_two_mul_det2 {u v : ℝ × ℝ} (hu : norm2 u = 1) (hv : norm2 v = 1) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ norm2 (u - sgn • v) ≤ 2 * |det2 u v| := by
  have hu2 : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu; rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this; simpa [normSq2] using this
  have hv2 : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hv; rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at this; simpa [normSq2] using this
  set dot := u.1 * v.1 + u.2 * v.2
  have hlag : dot ^ 2 + (det2 u v) ^ 2 = 1 := by
    dsimp only [dot, det2]
    calc (u.1 * v.1 + u.2 * v.2) ^ 2 + (u.1 * v.2 - u.2 * v.1) ^ 2
        = (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
      _ = 1 := by rw [hu2, hv2, mul_one]
  set sgn : ℝ := if 0 ≤ dot then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
  have hdot_sgn : sgn * dot = |dot| := by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hdot_le1 : |dot| ≤ 1 := by
    have : |dot| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (det2 u v)]
    nlinarith [abs_nonneg dot]
  refine ⟨sgn, hsgn, ?_⟩
  have hsq : normSq2 (u - sgn • v) ≤ 2 * (det2 u v) ^ 2 := by
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
    have hexp : normSq2 (u - sgn • v) = 2 - 2 * |dot| := by
      unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      calc (u.1 - sgn * v.1) ^ 2 + (u.2 - sgn * v.2) ^ 2
          = (u.1 ^ 2 + u.2 ^ 2) + sgn ^ 2 * (v.1 ^ 2 + v.2 ^ 2) - 2 * (sgn * dot) := by dsimp only [dot]; ring
        _ = 2 - 2 * |dot| := by rw [hu2, hv2, hsgn2, hdot_sgn]; ring
    rw [hexp]
    have h1 : 1 - |dot| ≤ 1 - dot ^ 2 := by
      rw [← sq_abs dot]; nlinarith [abs_nonneg dot]
    linarith
  unfold norm2
  calc Real.sqrt (normSq2 (u - sgn • v))
      ≤ Real.sqrt ((2 * |det2 u v|) ^ 2) := Real.sqrt_le_sqrt (by rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (det2 u v)])
    _ = 2 * |det2 u v| := Real.sqrt_sq (by positivity)

/-! ### 3. Finite-step matrix norm & Lipschitz telescoping for `cocycleStep` -/

lemma matNorm2_cocycleStep_back_one_sub_le (A : ℝ) (d : SineSchedule)
    {z₁ z₂ : Fin d.period × RadianTorus} (hsh : z₁.1 = z₂.1) :
    matNorm2 (cocycleStep A d z₁ 1 0 - cocycleStep A d z₂ 1 0) ≤
      |A| * scheduleMaxK d * dist z₁.2 z₂.2 := by
  have hinv : ∀ z : Fin d.period × RadianTorus,
      cocycleStep A d z 1 0 = !![(0 : ℝ), 1; -1, 2 + A * d.entry z.1.val * cosRad z.2.1] := fun z => by
    have h1 : cocycleStep A d z 1 0 = (scheduleDerivMat A d z)⁻¹ := by
      have hm := cocycleStep_add_one_right A d z 0 0
      rw [cocycleStep_self, Matrix.mul_one, zero_add, orbitAt_zero] at hm
      have hdet : (scheduleDerivMat A d z).det = 1 := by simp [scheduleDerivMat, Matrix.det_fin_two]
      have hprod : cocycleStep A d z 1 0 * scheduleDerivMat A d z = 1 := by
        rw [← hm, cocycleStep_comp, cocycleStep_self]
      calc cocycleStep A d z 1 0 = cocycleStep A d z 1 0 * (scheduleDerivMat A d z * (scheduleDerivMat A d z)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one), Matrix.mul_one]
        _ = (cocycleStep A d z 1 0 * scheduleDerivMat A d z) * (scheduleDerivMat A d z)⁻¹ := by rw [Matrix.mul_assoc]
        _ = (scheduleDerivMat A d z)⁻¹ := by rw [hprod, Matrix.one_mul]
    rw [h1, Matrix.inv_def, show (scheduleDerivMat A d z).det = 1 by simp [scheduleDerivMat, Matrix.det_fin_two],
      Ring.inverse_one, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, scheduleDerivMat]
  rw [hinv z₁, hinv z₂]
  unfold matNorm2
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero, zero_add, hsh]
  have heq : 2 + A * d.entry z₂.1.val * cosRad z₁.2.1 - (2 + A * d.entry z₂.1.val * cosRad z₂.2.1) =
      A * d.entry z₂.1.val * (cosRad z₁.2.1 - cosRad z₂.2.1) := by ring
  rw [heq, abs_mul, abs_mul]
  have hq : dist z₁.2.1 z₂.2.1 ≤ dist z₁.2 z₂.2 := le_max_left _ _
  calc |A| * |d.entry z₂.1.val| * |cosRad z₁.2.1 - cosRad z₂.2.1|
      ≤ |A| * scheduleMaxK d * dist z₁.2.1 z₂.2.1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg _))
          (abs_cosRad_sub_le_dist _ _) (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)
    _ ≤ |A| * scheduleMaxK d * dist z₁.2 z₂.2 :=
        mul_le_mul_of_nonneg_left hq (by have := one_le_scheduleMaxK d; positivity)

lemma matNorm2_cocycleStep_fwd_le (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (k : ℕ) :
    matNorm2 (cocycleStep A d z 0 (k : ℤ)) ≤ 2 * (4 + |A| * scheduleMaxK d) ^ k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, cocycleStep_self, pow_zero, mul_one]
    unfold matNorm2; simp; norm_num
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, cocycleStep_add_one_right, pow_succ']
    refine (matNorm2_mul_le _ _).trans ((mul_le_mul (matNorm2_scheduleDerivMat_le A d _) ih
      (matNorm2_nonneg _) (by have := one_le_scheduleMaxK d; positivity)).trans_eq (by ring))

lemma matNorm2_cocycleStep_back_le (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (k : ℕ) :
    matNorm2 (cocycleStep A d z (k : ℤ) 0) ≤ 2 * (4 + |A| * scheduleMaxK d) ^ k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, cocycleStep_self, pow_zero, mul_one]
    unfold matNorm2; simp; norm_num
  | succ k ih =>
    have hcomp : cocycleStep A d z ((k + 1 : ℕ) : ℤ) 0 =
        cocycleStep A d z (k : ℤ) 0 * cocycleStep A d z ((k + 1 : ℕ) : ℤ) (k : ℤ) := by
      rw [cocycleStep_comp]
    rw [hcomp, pow_succ]
    have h1 := matNorm2_cocycleStep_back_one_le A d z k
    refine (matNorm2_mul_le _ _).trans ((mul_le_mul ih h1 (matNorm2_nonneg _)
      (by have := one_le_scheduleMaxK d; positivity)).trans_eq (by ring))

lemma matNorm2_cocycleStep_fwd_sub_le (A : ℝ) (d : SineSchedule)
    {z₁ z₂ : Fin d.period × RadianTorus} {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    (hstep : ∀ l : ℕ, l < k → (orbitAt A d z₁ (l : ℤ)).1 = (orbitAt A d z₂ (l : ℤ)).1 ∧
      dist (orbitAt A d z₁ (l : ℤ)).2 (orbitAt A d z₂ (l : ℤ)).2 ≤ δ) :
    matNorm2 (cocycleStep A d z₁ 0 (k : ℤ) - cocycleStep A d z₂ 0 (k : ℤ)) ≤
      2 * (k : ℝ) * (4 + |A| * scheduleMaxK d) ^ k * δ := by
  set L := 4 + |A| * scheduleMaxK d
  have hL_nn : 0 ≤ L := by have := one_le_scheduleMaxK d; dsimp only [L]; positivity
  induction k with
  | zero => simp [cocycleStep_self, matNorm2]
  | succ k ih =>
    have hih := ih (fun l hl => hstep l (Nat.lt_succ_of_lt hl))
    have hk := hstep k (Nat.lt_succ_self k)
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, cocycleStep_add_one_right, cocycleStep_add_one_right]
    set M₁ := scheduleDerivMat A d (orbitAt A d z₁ (k : ℤ))
    set M₂ := scheduleDerivMat A d (orbitAt A d z₂ (k : ℤ))
    set P₁ := cocycleStep A d z₁ 0 (k : ℤ)
    set P₂ := cocycleStep A d z₂ 0 (k : ℤ)
    have hsplit : M₁ * P₁ - M₂ * P₂ = (M₁ - M₂) * P₁ + M₂ * (P₁ - P₂) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    have h1 : matNorm2 ((M₁ - M₂) * P₁) ≤ L * δ * (2 * L ^ k) := by
      have hm : matNorm2 (M₁ - M₂) ≤ L * δ := by
        refine (matNorm2_scheduleDerivMat_sub_le A d hk.1).trans ?_
        calc |A| * scheduleMaxK d * dist (orbitAt A d z₁ (k : ℤ)).2 (orbitAt A d z₂ (k : ℤ)).2
            ≤ |A| * scheduleMaxK d * δ := mul_le_mul_of_nonneg_left hk.2 (by have := one_le_scheduleMaxK d; positivity)
          _ ≤ L * δ := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) hδ
      exact (matNorm2_mul_le _ _).trans (mul_le_mul hm (matNorm2_cocycleStep_fwd_le A d z₁ k) (matNorm2_nonneg _) (by positivity))
    have h2 : matNorm2 (M₂ * (P₁ - P₂)) ≤ L * (2 * (k : ℝ) * L ^ k * δ) :=
      (matNorm2_mul_le _ _).trans (mul_le_mul (matNorm2_scheduleDerivMat_le A d _) hih (matNorm2_nonneg _) hL_nn)
    refine (matNorm2_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast; rw [pow_succ']; ring

lemma matNorm2_cocycleStep_back_sub_le (A : ℝ) (d : SineSchedule)
    {z₁ z₂ : Fin d.period × RadianTorus} {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    (hstep : ∀ l : ℕ, l < k → (orbitAt A d z₁ (l : ℤ)).1 = (orbitAt A d z₂ (l : ℤ)).1 ∧
      dist (orbitAt A d z₁ (l : ℤ)).2 (orbitAt A d z₂ (l : ℤ)).2 ≤ δ) :
    matNorm2 (cocycleStep A d z₁ (k : ℤ) 0 - cocycleStep A d z₂ (k : ℤ) 0) ≤
      2 * (k : ℝ) * (4 + |A| * scheduleMaxK d) ^ k * δ := by
  set L := 4 + |A| * scheduleMaxK d
  have hL_nn : 0 ≤ L := by have := one_le_scheduleMaxK d; dsimp only [L]; positivity
  induction k with
  | zero => simp [cocycleStep_self, matNorm2]
  | succ k ih =>
    have hih := ih (fun l hl => hstep l (Nat.lt_succ_of_lt hl))
    have hk := hstep k (Nat.lt_succ_self k)
    have hcomp1 : cocycleStep A d z₁ ((k + 1 : ℕ) : ℤ) 0 =
        cocycleStep A d z₁ (k : ℤ) 0 * cocycleStep A d (orbitAt A d z₁ (k : ℤ)) 1 0 := by
      have hsh := cocycleStep_shift A d z₁ (k : ℤ) 1 0
      rw [add_zero, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hsh
      rw [hsh, cocycleStep_comp]
    have hcomp2 : cocycleStep A d z₂ ((k + 1 : ℕ) : ℤ) 0 =
        cocycleStep A d z₂ (k : ℤ) 0 * cocycleStep A d (orbitAt A d z₂ (k : ℤ)) 1 0 := by
      have hsh := cocycleStep_shift A d z₂ (k : ℤ) 1 0
      rw [add_zero, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hsh
      rw [hsh, cocycleStep_comp]
    rw [hcomp1, hcomp2]
    set P₁ := cocycleStep A d z₁ (k : ℤ) 0; set P₂ := cocycleStep A d z₂ (k : ℤ) 0
    set Q₁ := cocycleStep A d (orbitAt A d z₁ (k : ℤ)) 1 0
    set Q₂ := cocycleStep A d (orbitAt A d z₂ (k : ℤ)) 1 0
    have hsplit : P₁ * Q₁ - P₂ * Q₂ = (P₁ - P₂) * Q₁ + P₂ * (Q₁ - Q₂) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    have hQ1 : matNorm2 Q₁ ≤ L := by
      have := matNorm2_cocycleStep_back_one_le A d (orbitAt A d z₁ (k : ℤ)) 0
      simpa [Q₁] using this
    have hQ_sub : matNorm2 (Q₁ - Q₂) ≤ L * δ := by
      refine (matNorm2_cocycleStep_back_one_sub_le A d hk.1).trans ?_
      calc |A| * scheduleMaxK d * dist (orbitAt A d z₁ (k : ℤ)).2 (orbitAt A d z₂ (k : ℤ)).2
          ≤ |A| * scheduleMaxK d * δ := mul_le_mul_of_nonneg_left hk.2 (by have := one_le_scheduleMaxK d; positivity)
        _ ≤ L * δ := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) hδ
    have h1 : matNorm2 ((P₁ - P₂) * Q₁) ≤ (2 * (k : ℝ) * L ^ k * δ) * L :=
      (matNorm2_mul_le _ _).trans (mul_le_mul hih hQ1 (matNorm2_nonneg _) (by positivity))
    have h2 : matNorm2 (P₂ * (Q₁ - Q₂)) ≤ (2 * L ^ k) * (L * δ) :=
      (matNorm2_mul_le _ _).trans (mul_le_mul (matNorm2_cocycleStep_back_le A d z₂ k) hQ_sub (matNorm2_nonneg _) (by positivity))
    refine (matNorm2_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast; rw [pow_succ]; ring

end SmallParameterStandardMap.Rigidity.R09
