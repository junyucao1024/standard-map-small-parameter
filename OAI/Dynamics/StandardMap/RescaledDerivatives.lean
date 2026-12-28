/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.Dirichlet

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace StandardMapEntropy

noncomputable def rescaledV₁ (k q₀ θ L ξ : ℝ) (a : ℕ) : ℝ :=
  phiSecond k (rescaledOrbit k q₀ θ L ξ a) * rescaledD₁ k q₀ θ L ξ a
noncomputable def rescaledV₂ (k q₀ θ L ξ : ℝ) (a : ℕ) : ℝ :=
  phiThird k (rescaledOrbit k q₀ θ L ξ a) * (rescaledD₁ k q₀ θ L ξ a) ^ 2 +
    phiSecond k (rescaledOrbit k q₀ θ L ξ a) * rescaledD₂ k q₀ θ L ξ a
noncomputable def rescaledV₃ (k q₀ θ L ξ : ℝ) (a : ℕ) : ℝ :=
  phiFourth k (rescaledOrbit k q₀ θ L ξ a) * (rescaledD₁ k q₀ θ L ξ a) ^ 3 +
    3 * phiThird k (rescaledOrbit k q₀ θ L ξ a) * rescaledD₁ k q₀ θ L ξ a * rescaledD₂ k q₀ θ L ξ a +
    phiSecond k (rescaledOrbit k q₀ θ L ξ a) * rescaledD₃ k q₀ θ L ξ a
noncomputable def rescaledV₄ (k q₀ θ L ξ : ℝ) (a : ℕ) : ℝ :=
  phiFifth k (rescaledOrbit k q₀ θ L ξ a) * (rescaledD₁ k q₀ θ L ξ a) ^ 4 +
    6 * phiFourth k (rescaledOrbit k q₀ θ L ξ a) * (rescaledD₁ k q₀ θ L ξ a) ^ 2 * rescaledD₂ k q₀ θ L ξ a +
    3 * phiThird k (rescaledOrbit k q₀ θ L ξ a) * (rescaledD₂ k q₀ θ L ξ a) ^ 2 +
    4 * phiThird k (rescaledOrbit k q₀ θ L ξ a) * rescaledD₁ k q₀ θ L ξ a * rescaledD₃ k q₀ θ L ξ a +
    phiSecond k (rescaledOrbit k q₀ θ L ξ a) * rescaledD₄ k q₀ θ L ξ a

lemma hasDerivAt_rescaledPotential (k q₀ θ L ξ : ℝ) (a : ℕ) :
    HasDerivAt (fun x => potential k (rescaledOrbit k q₀ θ L x a)) (rescaledV₁ k q₀ θ L ξ a) ξ := by
  exact (hasDerivAt_potential k _).comp ξ (hasDerivAt_rescaledOrbit k q₀ θ L ξ a)

lemma hasDerivAt_rescaledV₁ (k q₀ θ L ξ : ℝ) (a : ℕ) :
    HasDerivAt (fun x => rescaledV₁ k q₀ θ L x a) (rescaledV₂ k q₀ θ L ξ a) ξ := by
  have hp := (hasDerivAt_phiSecond k _).comp ξ (hasDerivAt_rescaledOrbit k q₀ θ L ξ a)
  convert! hp.mul (hasDerivAt_rescaledD₁ k q₀ θ L ξ a) using 1
  simp only [rescaledV₂, Function.comp_apply]
  ring

lemma hasDerivAt_rescaledV₂ (k q₀ θ L ξ : ℝ) (a : ℕ) :
    HasDerivAt (fun x => rescaledV₂ k q₀ θ L x a) (rescaledV₃ k q₀ θ L ξ a) ξ := by
  have hq := hasDerivAt_rescaledOrbit k q₀ θ L ξ a
  have hd₁ := hasDerivAt_rescaledD₁ k q₀ θ L ξ a
  have hd₂ := hasDerivAt_rescaledD₂ k q₀ θ L ξ a
  have hp₂ := (hasDerivAt_phiSecond k _).comp ξ hq
  have hp₃ := (hasDerivAt_phiThird k _).comp ξ hq
  convert! (hp₃.mul (hd₁.pow 2)).add (hp₂.mul hd₂) using 1
  simp only [rescaledV₃, Function.comp_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

lemma hasDerivAt_rescaledV₃ (k q₀ θ L ξ : ℝ) (a : ℕ) :
    HasDerivAt (fun x => rescaledV₃ k q₀ θ L x a) (rescaledV₄ k q₀ θ L ξ a) ξ := by
  have hq := hasDerivAt_rescaledOrbit k q₀ θ L ξ a
  have hd₁ := hasDerivAt_rescaledD₁ k q₀ θ L ξ a
  have hd₂ := hasDerivAt_rescaledD₂ k q₀ θ L ξ a
  have hd₃ := hasDerivAt_rescaledD₃ k q₀ θ L ξ a
  have hp₂ := (hasDerivAt_phiSecond k _).comp ξ hq
  have hp₃ := (hasDerivAt_phiThird k _).comp ξ hq
  have hp₄ := (hasDerivAt_phiFourth k _).comp ξ hq
  convert! ((hp₄.mul (hd₁.pow 3)).add (((hp₃.const_mul 3).mul hd₁).mul hd₂)).add
    (hp₂.mul hd₃) using 1
  simp only [rescaledV₄, Function.comp_apply, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub, Nat.cast_ofNat]
  ring

lemma GoodIndex.rescaled_coarse_high_bounds {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (a : ℕ) (ha : a ≤ j) :
    let r := growthBase k ^ (-goodExponent)
    let L := |tSolution (orbitCoefficient k q₀ θ) j|
    |rescaledD₂ k q₀ θ L ξ a| ≤ (r ^ (j - a)) ^ 2 ∧
    |rescaledD₃ k q₀ θ L ξ a| ≤ (r ^ (j - a)) ^ 3 ∧
    |rescaledD₄ k q₀ θ L ξ a| ≤ (r ^ (j - a)) ^ 4 ∧
    |rescaledD₅ k q₀ θ L ξ a| ≤ (r ^ (j - a)) ^ 5 := by
  dsimp only
  have hr := rescaling_ratio_bounds k hk
  have hM := growthBase_ge_four k hk
  have hV : 0 ≤ derivativeMajorant * growthBase k := by unfold derivativeMajorant; positivity
  have hs (p : ℕ) (hp : 2 ≤ p) := fixed_order_coarse (derivativeMajorant * growthBase k)
    (growthBase k ^ (-goodExponent)) p hV hr.1.le hr.2 hp hc.2
  have hh := hg.rescaled_high_bounds hk hc ξ hξ a ha
  refine ⟨hh.1.trans ?_, hh.2.1.trans ?_, hh.2.2.1.trans ?_, hh.2.2.2.trans ?_⟩
  all_goals apply mul_le_of_le_one_left (by positivity)
  · exact hs 2 (by omega)
  · exact hs 3 (by omega)
  · exact hs 4 (by omega)
  · exact hs 5 (by omega)

lemma potential_bell_bounds (V B a b c d x y z w : ℝ) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V)
    (hx : |x| ≤ 2 * B) (hy : |y| ≤ B ^ 2) (hz : |z| ≤ B ^ 3) (hw : |w| ≤ B ^ 4) :
    |a * x| ≤ 2 * V * B ∧
    |b * x ^ 2 + a * y| ≤ 5 * V * B ^ 2 ∧
    |c * x ^ 3 + 3 * b * x * y + a * z| ≤ 15 * V * B ^ 3 ∧
    |d * x ^ 4 + 6 * c * x ^ 2 * y + 3 * b * y ^ 2 + 4 * b * x * z + a * w| ≤ 52 * V * B ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = |a| * |x| := abs_mul _ _
      _ ≤ V * (2 * B) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ |b * x ^ 2| + |a * y| := abs_add_le _ _
      _ = |b| * |x| ^ 2 + |a| * |y| := by simp only [abs_mul, abs_pow]
      _ ≤ V * (2 * B) ^ 2 + V * B ^ 2 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ |c * x ^ 3 + 3 * b * x * y| + |a * z| := abs_add_le _ _
      _ ≤ 14 * V * B ^ 3 + V * B ^ 3 := by
        apply add_le_add (bell₃_bound V B c b x y hV hB hc hb hx hy)
        rw [abs_mul]
        gcongr
      _ = _ := by ring
  · calc
      _ ≤ |d * x ^ 4 + 6 * c * x ^ 2 * y + 3 * b * y ^ 2 + 4 * b * x * z| + |a * w| := abs_add_le _ _
      _ ≤ 51 * V * B ^ 4 + V * B ^ 4 := by
        apply add_le_add (bell₄_bound V B d c b x y z hV hB hd hc hb hx hy hz)
        rw [abs_mul]
        gcongr
      _ = _ := by ring

theorem GoodIndex.rescaled_potential_bounds {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (a : ℕ) (ha : a ≤ j) :
    let r := growthBase k ^ (-goodExponent)
    let V := derivativeMajorant * growthBase k
    let L := |tSolution (orbitCoefficient k q₀ θ) j|
    |rescaledV₁ k q₀ θ L ξ a| ≤ 2 * V * (r ^ (j - a)) ∧
    |rescaledV₂ k q₀ θ L ξ a| ≤ 5 * V * (r ^ (j - a)) ^ 2 ∧
    |rescaledV₃ k q₀ θ L ξ a| ≤ 15 * V * (r ^ (j - a)) ^ 3 ∧
    |rescaledV₄ k q₀ θ L ξ a| ≤ 52 * V * (r ^ (j - a)) ^ 4 := by
  dsimp only
  let L := |tSolution (orbitCoefficient k q₀ θ) j|
  let q := rescaledOrbit k q₀ θ L ξ a
  have hr := rescaling_ratio_bounds k hk
  have hM := growthBase_ge_four k hk
  have hV : 0 ≤ derivativeMajorant * growthBase k := by unfold derivativeMajorant; positivity
  have hh := hg.rescaled_coarse_high_bounds hk hc ξ hξ a ha
  exact potential_bell_bounds (derivativeMajorant * growthBase k)
    ((growthBase k ^ (-goodExponent)) ^ (j - a))
    (phiSecond k q) (phiThird k q) (phiFourth k q) (phiFifth k q)
    (rescaledD₁ k q₀ θ L ξ a) (rescaledD₂ k q₀ θ L ξ a)
    (rescaledD₃ k q₀ θ L ξ a) (rescaledD₄ k q₀ θ L ξ a) hV (by positivity)
    (uniform_phiSecond_bound k q hk) (uniform_phiThird_bound k q hk)
    (uniform_phiFourth_bound k q hk) (uniform_phiFifth_bound k q hk)
    (hg.rescaled_derivative hk (by linarith only [hc.1]) ξ hξ a ha) hh.1 hh.2.1 hh.2.2.1

open scoped Matrix.Norms.Operator

noncomputable def matrixEntryCLM (n : ℕ) (a b : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (show Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ from {
    toFun := fun A => A a b
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }).toContinuousLinearMap

lemma hasDerivAt_matrix_diagonal {n : ℕ} {v v' : ℝ → Fin n → ℝ} {x : ℝ}
    (hv : ∀ a, HasDerivAt (fun y => v y a) (v' x a) x) :
    HasDerivAt (fun y => Matrix.diagonal (v y)) (Matrix.diagonal (v' x)) x := by
  have hs := HasDerivAt.sum (u := Finset.univ)
    (fun a _ => (hv a).smul_const (Matrix.single a a (1 : ℝ)))
  convert! hs using 1
  · ext y
    simp only [Finset.sum_apply, Matrix.smul_single, smul_eq_mul, mul_one,
      Matrix.sum_single_eq_diagonal]
  · simp only [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.sum_single_eq_diagonal]

lemma hasDerivAt_dirichletMatrix {n : ℕ} {v v' : ℝ → ℕ → ℝ} {x : ℝ}
    (hv : ∀ a : Fin n, HasDerivAt (fun y => v y (a.val + 1)) (v' x (a.val + 1)) x) :
    HasDerivAt (fun y => dirichletMatrix (v y) n)
      (Matrix.diagonal (fun a : Fin n => v' x (a.val + 1))) x := by
  have hd := hasDerivAt_matrix_diagonal (n := n) (v := fun y a => v y (a.val + 1))
    (v' := fun y a => v' y (a.val + 1)) hv
  convert! hd.add_const (dirichletMatrix (fun _ => 0) n) using 1
  ext y a b
  simp only [Matrix.add_apply, Matrix.diagonal_apply, dirichletMatrix]
  split_ifs <;> ring

noncomputable def rescaledMatrix (k q₀ θ L ξ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  dirichletMatrix (fun a => potential k (rescaledOrbit k q₀ θ L ξ a)) n

noncomputable def rescaledDiagonal (v : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (k q₀ θ L ξ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun a : Fin n => v k q₀ θ L ξ (a.val + 1))

lemma hasDerivAt_rescaledMatrix (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledMatrix k q₀ θ L x n)
      (rescaledDiagonal rescaledV₁ k q₀ θ L ξ n) ξ := by
  apply hasDerivAt_dirichletMatrix
  intro a
  exact hasDerivAt_rescaledPotential k q₀ θ L ξ (a.val + 1)

lemma hasDerivAt_rescaledDiagonal₁ (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledDiagonal rescaledV₁ k q₀ θ L x n)
      (rescaledDiagonal rescaledV₂ k q₀ θ L ξ n) ξ :=
  hasDerivAt_matrix_diagonal (n := n) (x := ξ)
    (v := fun x a => rescaledV₁ k q₀ θ L x (a.val + 1))
    (v' := fun x a => rescaledV₂ k q₀ θ L x (a.val + 1))
    (fun a => hasDerivAt_rescaledV₁ k q₀ θ L ξ (a.val + 1))
lemma hasDerivAt_rescaledDiagonal₂ (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledDiagonal rescaledV₂ k q₀ θ L x n)
      (rescaledDiagonal rescaledV₃ k q₀ θ L ξ n) ξ :=
  hasDerivAt_matrix_diagonal (n := n) (x := ξ)
    (v := fun x a => rescaledV₂ k q₀ θ L x (a.val + 1))
    (v' := fun x a => rescaledV₃ k q₀ θ L x (a.val + 1))
    (fun a => hasDerivAt_rescaledV₂ k q₀ θ L ξ (a.val + 1))
lemma hasDerivAt_rescaledDiagonal₃ (k q₀ θ L ξ : ℝ) (n : ℕ) :
    HasDerivAt (fun x => rescaledDiagonal rescaledV₃ k q₀ θ L x n)
      (rescaledDiagonal rescaledV₄ k q₀ θ L ξ n) ξ :=
  hasDerivAt_matrix_diagonal (n := n) (x := ξ)
    (v := fun x a => rescaledV₃ k q₀ θ L x (a.val + 1))
    (v' := fun x a => rescaledV₄ k q₀ θ L x (a.val + 1))
    (fun a => hasDerivAt_rescaledV₃ k q₀ θ L ξ (a.val + 1))

noncomputable def rescaledInverse (k q₀ θ L ξ : ℝ) (n : ℕ) :=
  Ring.inverse (rescaledMatrix k q₀ θ L ξ n)
noncomputable def rescaledInverse₁ (k q₀ θ L ξ : ℝ) (n : ℕ) :=
  inverseJet₁ (rescaledInverse k q₀ θ L ξ n) (rescaledDiagonal rescaledV₁ k q₀ θ L ξ n)
noncomputable def rescaledInverse₂ (k q₀ θ L ξ : ℝ) (n : ℕ) :=
  inverseJet₂ (rescaledInverse k q₀ θ L ξ n) (rescaledDiagonal rescaledV₁ k q₀ θ L ξ n)
    (rescaledDiagonal rescaledV₂ k q₀ θ L ξ n)
noncomputable def rescaledInverse₃ (k q₀ θ L ξ : ℝ) (n : ℕ) :=
  inverseJet₃ (rescaledInverse k q₀ θ L ξ n) (rescaledDiagonal rescaledV₁ k q₀ θ L ξ n)
    (rescaledDiagonal rescaledV₂ k q₀ θ L ξ n) (rescaledDiagonal rescaledV₃ k q₀ θ L ξ n)
noncomputable def rescaledInverse₄ (k q₀ θ L ξ : ℝ) (n : ℕ) :=
  inverseJet₄ (rescaledInverse k q₀ θ L ξ n) (rescaledDiagonal rescaledV₁ k q₀ θ L ξ n)
    (rescaledDiagonal rescaledV₂ k q₀ θ L ξ n) (rescaledDiagonal rescaledV₃ k q₀ θ L ξ n)
    (rescaledDiagonal rescaledV₄ k q₀ θ L ξ n)

lemma hasDerivAt_rescaledInverse (k q₀ θ L ξ : ℝ) (n : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (n + 1) ≠ 0) :
    HasDerivAt (fun x => rescaledInverse k q₀ θ L x n) (rescaledInverse₁ k q₀ θ L ξ n) ξ := by
  apply hasDerivAt_ringInverse_comp (hasDerivAt_rescaledMatrix k q₀ θ L ξ n)
  exact dirichletMatrix_isUnit _ _ ht

lemma hasDerivAt_rescaledInverse₁ (k q₀ θ L ξ : ℝ) (n : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (n + 1) ≠ 0) :
    HasDerivAt (fun x => rescaledInverse₁ k q₀ θ L x n) (rescaledInverse₂ k q₀ θ L ξ n) ξ :=
  hasDerivAt_inverseJet₁
    (G := fun x => rescaledInverse k q₀ θ L x n)
    (B₁ := fun x => rescaledDiagonal rescaledV₁ k q₀ θ L x n)
    (B₂ := fun x => rescaledDiagonal rescaledV₂ k q₀ θ L x n)
    (hasDerivAt_rescaledInverse k q₀ θ L ξ n ht)
    (hasDerivAt_rescaledDiagonal₁ k q₀ θ L ξ n)
lemma hasDerivAt_rescaledInverse₂ (k q₀ θ L ξ : ℝ) (n : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (n + 1) ≠ 0) :
    HasDerivAt (fun x => rescaledInverse₂ k q₀ θ L x n) (rescaledInverse₃ k q₀ θ L ξ n) ξ :=
  hasDerivAt_inverseJet₂
    (G := fun x => rescaledInverse k q₀ θ L x n)
    (B₁ := fun x => rescaledDiagonal rescaledV₁ k q₀ θ L x n)
    (B₂ := fun x => rescaledDiagonal rescaledV₂ k q₀ θ L x n)
    (B₃ := fun x => rescaledDiagonal rescaledV₃ k q₀ θ L x n)
    (hasDerivAt_rescaledInverse k q₀ θ L ξ n ht)
    (hasDerivAt_rescaledDiagonal₁ k q₀ θ L ξ n) (hasDerivAt_rescaledDiagonal₂ k q₀ θ L ξ n)
lemma hasDerivAt_rescaledInverse₃ (k q₀ θ L ξ : ℝ) (n : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (n + 1) ≠ 0) :
    HasDerivAt (fun x => rescaledInverse₃ k q₀ θ L x n) (rescaledInverse₄ k q₀ θ L ξ n) ξ :=
  hasDerivAt_inverseJet₃
    (G := fun x => rescaledInverse k q₀ θ L x n)
    (B₁ := fun x => rescaledDiagonal rescaledV₁ k q₀ θ L x n)
    (B₂ := fun x => rescaledDiagonal rescaledV₂ k q₀ θ L x n)
    (B₃ := fun x => rescaledDiagonal rescaledV₃ k q₀ θ L x n)
    (B₄ := fun x => rescaledDiagonal rescaledV₄ k q₀ θ L x n)
    (hasDerivAt_rescaledInverse k q₀ θ L ξ n ht)
    (hasDerivAt_rescaledDiagonal₁ k q₀ θ L ξ n) (hasDerivAt_rescaledDiagonal₂ k q₀ θ L ξ n)
    (hasDerivAt_rescaledDiagonal₃ k q₀ θ L ξ n)

theorem rescaledInverse_eq_greenMatrix (k q₀ θ L ξ : ℝ) (n : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (n + 1) ≠ 0) :
    rescaledInverse k q₀ θ L ξ n = greenMatrix (orbitCoefficient k q₀ (θ + ξ / L)) n :=
  dirichletMatrix_inverse _ _ ht

lemma geometric_positive_tail (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (n : ℕ) :
    (∑ d ∈ Finset.range n, q ^ (d + 1)) ≤ 2 * q := by
  calc
    _ = q * ∑ d ∈ Finset.range n, q ^ d := by simp only [Finset.mul_sum, pow_succ']
    _ ≤ q * ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ d := by gcongr
    _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hq
    _ = _ := mul_comm _ _

lemma weighted_geometric_sites (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1 / 2)
    (p n : ℕ) (hp : 1 ≤ p) :
    (∑ a : Fin n, z ^ (p * (n - a.val))) ≤ 2 * z ^ p := by
  have hzp : z ^ p ≤ 1 / 2 := by
    calc
      z ^ p ≤ z ^ 1 := pow_le_pow_of_le_one hz (by linarith) hp
      _ = z := pow_one z
      _ ≤ _ := hz'
  calc
    _ = ∑ a ∈ Finset.range n, (z ^ p) ^ (n - a) := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [pow_mul]
    _ = ∑ a ∈ Finset.range n, (z ^ p) ^ (a + 1) := by
      conv_rhs => rw [← Finset.sum_range_reflect (fun a => (z ^ p) ^ (a + 1)) n]
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := Finset.mem_range.mp ha
      congr 1
      omega
    _ ≤ _ := geometric_positive_tail (z ^ p) (pow_nonneg hz _) hzp n

lemma inverse_chain_site_sum (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1 / 2)
    (s n : ℕ) (p : Fin s → ℕ) (hp : ∀ i, 1 ≤ p i) (hs : ∑ i, p i = 4) :
    (∑ a : Fin s → Fin n, ∏ i, z ^ (p i * (n - (a i).val))) ≤ 2 ^ s * z ^ 4 := by
  rw [← Fintype.prod_sum (fun (i : Fin s) (a : Fin n) => z ^ (p i * (n - a.val)))]
  calc
    _ ≤ ∏ i, (2 * z ^ p i) := Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg (fun a _ => pow_nonneg hz _))
      (fun i _ => weighted_geometric_sites z hz hz' (p i) n (hp i))
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hs]

lemma prod_const_rpow (M C : ℝ) (hM : 0 < M) (f : ℕ → ℝ) (n : ℕ) :
    (∏ i ∈ Finset.range n, C * M ^ f i) = C ^ n * M ^ (∑ i ∈ Finset.range n, f i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Real.rpow_sum_of_pos hM]

lemma scalar_inverse_chain_bound (M A : ℝ) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (n : ℕ) (d p v g : ℕ → ℝ) (u w : ℝ)
    (hd : ∀ i ≤ n, 0 ≤ d i) (hp : ∀ i ≤ n, 1 ≤ p i)
    (hs : ∑ i ∈ Finset.range (n + 1), p i = 4)
    (hu : |u| ≤ 2 * M ^ (d 0 - 1)) (hw : |w| ≤ 2 * M ^ (d n - 1))
    (hv : ∀ i ≤ n, |v i| ≤ A * M ^ (1 - (99 / 100 : ℝ) * p i * d i))
    (hg : ∀ i < n, |g i| ≤ 4 * M ^ (min (d i) (d (i + 1)) - 1 -
      (99 / 100 : ℝ) * max (d i) (d (i + 1)))) :
    |u * (∏ i ∈ Finset.range (n + 1), v i) * (∏ i ∈ Finset.range n, g i) * w| ≤
      (4 * A) ^ (n + 1) * M ^ (-1 - (47 / 100 : ℝ) *
        (∑ i ∈ Finset.range (n + 1), p i * d i)) := by
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hvp : (∏ i ∈ Finset.range (n + 1), |v i|) ≤
      ∏ i ∈ Finset.range (n + 1), A * M ^ (1 - (99 / 100 : ℝ) * p i * d i) :=
    Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i hi => hv i (by
      have := Finset.mem_range.mp hi; omega))
  have hgp : (∏ i ∈ Finset.range n, |g i|) ≤
      ∏ i ∈ Finset.range n, 4 * M ^ (min (d i) (d (i + 1)) - 1 -
        (99 / 100 : ℝ) * max (d i) (d (i + 1))) :=
    Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i hi => hg i (Finset.mem_range.mp hi))
  have he := inverse_chain_exponent n d p hd hp hs
  calc
    _ = |u| * (∏ i ∈ Finset.range (n + 1), |v i|) *
        (∏ i ∈ Finset.range n, |g i|) * |w| := by simp only [abs_mul, Finset.abs_prod]
    _ ≤ (2 * M ^ (d 0 - 1)) *
        (∏ i ∈ Finset.range (n + 1), A * M ^ (1 - (99 / 100 : ℝ) * p i * d i)) *
        (∏ i ∈ Finset.range n, 4 * M ^ (min (d i) (d (i + 1)) - 1 -
          (99 / 100 : ℝ) * max (d i) (d (i + 1)))) * (2 * M ^ (d n - 1)) := by
      gcongr
    _ = (4 * A) ^ (n + 1) * M ^ (-1 + d 0 + d n +
        (∑ i ∈ Finset.range n, (min (d i) (d (i + 1)) -
          (99 / 100 : ℝ) * max (d i) (d (i + 1)))) -
        (99 / 100 : ℝ) * (∑ i ∈ Finset.range (n + 1), p i * d i)) := by
      rw [prod_const_rpow M A hMp, prod_const_rpow M 4 hMp]
      have hvsum : (∑ i ∈ Finset.range (n + 1), (1 - (99 / 100 : ℝ) * p i * d i)) =
          (n + 1 : ℝ) - (99 / 100 : ℝ) * ∑ i ∈ Finset.range (n + 1), p i * d i := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hgsum : (∑ i ∈ Finset.range n, (min (d i) (d (i + 1)) - 1 -
          (99 / 100 : ℝ) * max (d i) (d (i + 1)))) =
          (∑ i ∈ Finset.range n, (min (d i) (d (i + 1)) -
            (99 / 100 : ℝ) * max (d i) (d (i + 1)))) - n := by
        have hn : (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
        rw [hn, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hvsum, hgsum, mul_pow, pow_succ 4 n]
      rw [show (2 * M ^ (d 0 - 1)) *
          (A ^ (n + 1) * M ^ ((n + 1 : ℝ) - 99 / 100 * ∑ i ∈ Finset.range (n + 1), p i * d i)) *
          (4 ^ n * M ^ ((∑ i ∈ Finset.range n, (min (d i) (d (i + 1)) - 99 / 100 * max (d i) (d (i + 1)))) - n)) *
          (2 * M ^ (d n - 1)) =
          (4 ^ n * 4 * A ^ (n + 1)) *
            (M ^ (d 0 - 1) * M ^ ((n + 1 : ℝ) - 99 / 100 * ∑ i ∈ Finset.range (n + 1), p i * d i) *
            M ^ ((∑ i ∈ Finset.range n, (min (d i) (d (i + 1)) - 99 / 100 * max (d i) (d (i + 1)))) - n) *
            M ^ (d n - 1)) by ring]
      simp only [← Real.rpow_add hMp]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM he) (by positivity)

def finTotal {n : ℕ} (f : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then f ⟨i, h⟩ else 0
@[simp] lemma finTotal_coe {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : finTotal f i.val = f i := by
  simp [finTotal, i.isLt]
lemma finTotal_sum {n : ℕ} (f : Fin n → ℝ) :
    (∑ i ∈ Finset.range n, finTotal f i) = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [finTotal_coe]
lemma finTotal_prod {n : ℕ} (f : Fin n → ℝ) :
    (∏ i ∈ Finset.range n, finTotal f i) = ∏ i, f i := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [finTotal_coe]

lemma finite_inverse_chain_bound (M A : ℝ) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (s : ℕ) (d p v : Fin (s + 1) → ℝ) (g : Fin s → ℝ) (u w : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hp : ∀ i, 1 ≤ p i) (hs : ∑ i, p i = 4)
    (hu : |u| ≤ 2 * M ^ (d 0 - 1)) (hw : |w| ≤ 2 * M ^ (d (Fin.last s) - 1))
    (hv : ∀ i, |v i| ≤ A * M ^ (1 - (99 / 100 : ℝ) * p i * d i))
    (hg : ∀ i, |g i| ≤ 4 * M ^ (min (d i.castSucc) (d i.succ) - 1 -
      (99 / 100 : ℝ) * max (d i.castSucc) (d i.succ))) :
    |u * (∏ i, v i) * (∏ i, g i) * w| ≤ (4 * A) ^ (s + 1) *
      M ^ (-1 - (47 / 100 : ℝ) * ∑ i, p i * d i) := by
  have hz : finTotal d 0 = d 0 := by simp [finTotal]
  have hl : finTotal d s = d (Fin.last s) := by simp [finTotal, Fin.last]
  have h := scalar_inverse_chain_bound M A hM hA s (finTotal d) (finTotal p)
    (finTotal v) (finTotal g) u w
    (fun i hi => by simpa only [finTotal, dite_eq_left (by omega : i < s + 1)] using hd ⟨i, by omega⟩)
    (fun i hi => by simpa only [finTotal, dite_eq_left (by omega : i < s + 1)] using hp ⟨i, by omega⟩)
    (by rw [finTotal_sum]; exact hs) (by rwa [hz]) (by rwa [hl])
    (fun i hi => by simpa only [finTotal, dite_eq_left (by omega : i < s + 1)] using hv ⟨i, by omega⟩)
    (fun i hi => by
      simpa only [finTotal, dite_eq_left hi, dite_eq_left (by omega : i < s + 1),
        dite_eq_left (by omega : i + 1 < s + 1), Fin.castSucc_mk, Fin.succ_mk] using hg ⟨i, hi⟩)
  rw [finTotal_prod, finTotal_prod] at h
  have hsum : (∑ i ∈ Finset.range (s + 1), finTotal p i * finTotal d i) = ∑ i, p i * d i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [finTotal_coe]
  rwa [hsum] at h

lemma inverse_chain_rpow_factor (M : ℝ) (hM : 0 < M) (s n : ℕ)
    (p : Fin s → ℕ) (a : Fin s → Fin n) :
    M ^ (-1 - (47 / 100 : ℝ) * ∑ i, (p i : ℝ) * (n - (a i).val)) =
      M ^ (-1 : ℝ) * ∏ i, (M ^ (-(47 / 100 : ℝ))) ^ (p i * (n - (a i).val)) := by
  have hd (i : Fin s) : ((n - (a i).val : ℕ) : ℝ) = n - (a i).val :=
    Nat.cast_sub (Nat.le_of_lt (a i).isLt)
  rw [sub_eq_add_neg, Real.rpow_add hM]
  congr 1
  rw [show -(47 / 100 * ∑ i, (p i : ℝ) * (n - (a i).val)) =
      ∑ i, (-(47 / 100 : ℝ)) * ((p i : ℝ) * (n - (a i).val)) by
    rw [← Finset.mul_sum]; ring]
  rw [Real.rpow_sum_of_pos hM]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.rpow_mul_natCast hM.le, Nat.cast_mul, hd]

noncomputable def boundaryChain {n : ℕ} (U : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) (v : Fin (s + 1) → Fin n → ℝ)
    (a : Fin (s + 1) → Fin n) : ℝ :=
  U (a 0) * (∏ i, v i (a i)) *
    (∏ i : Fin s, G (a i.castSucc) (a i.succ)) * U (a (Fin.last s))

lemma fourth_chain_sum_bound (M A L : ℝ) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hz : M ^ (-(47 / 100 : ℝ)) ≤ 1 / 2) (s n : ℕ)
    (p : Fin (s + 1) → ℕ) (hp : ∀ i, 1 ≤ p i) (hs : ∑ i, p i = 4)
    (U : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin (s + 1) → Fin n → ℝ)
    (hU : ∀ a, |L * U a| ≤ 2 * M ^ ((n : ℝ) - a.val - 1))
    (hG : ∀ a b, |G a b| ≤ 4 * M ^
      (min ((n : ℝ) - a.val) ((n : ℝ) - b.val) - 1 -
        (99 / 100 : ℝ) * max ((n : ℝ) - a.val) ((n : ℝ) - b.val)))
    (hV : ∀ i a, |v i a| ≤ A * M ^
      (1 - (99 / 100 : ℝ) * p i * ((n : ℝ) - a.val))) :
    L ^ 2 * |∑ a : Fin (s + 1) → Fin n, boundaryChain U G s v a| ≤
      (8 * A) ^ (s + 1) * M ^ (-(72 / 25 : ℝ)) := by
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hterm (a : Fin (s + 1) → Fin n) :
      L ^ 2 * |boundaryChain U G s v a| ≤
        (4 * A) ^ (s + 1) * M ^ (-1 : ℝ) *
          ∏ i, (M ^ (-(47 / 100 : ℝ))) ^ (p i * (n - (a i).val)) := by
    have h := finite_inverse_chain_bound M A hM hA s
      (fun i => (n : ℝ) - (a i).val) (fun i => (p i : ℝ))
      (fun i => v i (a i)) (fun i => G (a i.castSucc) (a i.succ))
      (L * U (a 0)) (L * U (a (Fin.last s)))
      (fun i => sub_nonneg.mpr (by exact_mod_cast (a i).isLt.le))
      (fun i => by exact_mod_cast hp i) (by exact_mod_cast hs)
      (hU _) (hU _) (fun i => hV i _) (fun i => hG _ _)
    rw [inverse_chain_rpow_factor M hMp] at h
    have he : (L * U (a 0)) * (∏ i, v i (a i)) *
        (∏ i : Fin s, G (a i.castSucc) (a i.succ)) * (L * U (a (Fin.last s))) =
        L ^ 2 * boundaryChain U G s v a := by unfold boundaryChain; ring
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg L)] at h
    simpa only [mul_assoc] using h
  calc
    _ ≤ L ^ 2 * ∑ a : Fin (s + 1) → Fin n, |boundaryChain U G s v a| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg L)
    _ = ∑ a : Fin (s + 1) → Fin n, L ^ 2 * |boundaryChain U G s v a| :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ a : Fin (s + 1) → Fin n, (4 * A) ^ (s + 1) * M ^ (-1 : ℝ) *
        ∏ i, (M ^ (-(47 / 100 : ℝ))) ^ (p i * (n - (a i).val)) :=
      Finset.sum_le_sum (fun a _ => hterm a)
    _ = ((4 * A) ^ (s + 1) * M ^ (-1 : ℝ)) *
        ∑ a : Fin (s + 1) → Fin n,
          ∏ i, (M ^ (-(47 / 100 : ℝ))) ^ (p i * (n - (a i).val)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((4 * A) ^ (s + 1) * M ^ (-1 : ℝ)) *
        (2 ^ (s + 1) * (M ^ (-(47 / 100 : ℝ))) ^ (4 : ℕ)) :=
      mul_le_mul_of_nonneg_left
        (inverse_chain_site_sum _ (Real.rpow_nonneg hMp.le _) hz _ _ p hp hs) (by positivity)
    _ = _ := by
      have he : (M ^ (-(47 / 100 : ℝ))) ^ (4 : ℕ) = M ^ (-(47 / 25 : ℝ)) := by
        rw [← Real.rpow_mul_natCast hMp.le]
        norm_num
      rw [he]
      calc
        _ = (8 * A) ^ (s + 1) * (M ^ (-1 : ℝ) * M ^ (-(47 / 25 : ℝ))) := by
          rw [show (8 * A) ^ (s + 1) = (4 * A) ^ (s + 1) * 2 ^ (s + 1) by
            rw [← mul_pow]; congr 1; ring]
          ring
        _ = _ := by rw [← Real.rpow_add hMp]; norm_num

lemma sum_fin_functions_cons {α : Type*} [Fintype α] (s : ℕ)
    (f : (Fin (s + 1) → α) → ℝ) :
    ∑ a, f a = ∑ a₀, ∑ a : Fin s → α, f (Fin.cons a₀ a) := by
  rw [← (Fin.consEquiv (fun _ : Fin (s + 1) => α)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

noncomputable def matrixChain {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    (s : ℕ) → (Fin (s + 1) → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0, v => G * Matrix.diagonal (v 0) * G
  | s + 1, v => G * Matrix.diagonal (v 0) * matrixChain G s (fun i => v i.succ)

noncomputable def matrixPath {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (s : ℕ) (v : Fin (s + 1) → Fin n → ℝ) (a : Fin (s + 1) → Fin n)
    (row col : Fin n) : ℝ :=
  G row (a 0) * (∏ i, v i (a i)) *
    (∏ i : Fin s, G (a i.castSucc) (a i.succ)) * G (a (Fin.last s)) col

lemma matrixPath_cons {n s : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin (s + 1 + 1) → Fin n → ℝ) (a₀ : Fin n) (a : Fin (s + 1) → Fin n)
    (row col : Fin n) :
    matrixPath G (s + 1) v ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n)) row col =
      G row a₀ * v 0 a₀ * matrixPath G s (fun i => v i.succ) a a₀ col := by
  have hV : (∏ i : Fin (s + 1 + 1), v i ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n) i)) =
      v 0 a₀ * ∏ i : Fin (s + 1), v i.succ (a i) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hG : (∏ i : Fin (s + 1), G ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n) i.castSucc) ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n) i.succ)) =
      G a₀ (a 0) * ∏ i : Fin s, G (a i.castSucc) (a i.succ) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ]
  change G row ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n) 0) * (∏ i, v i ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n) i)) *
      (∏ i : Fin (s + 1), G ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n) i.castSucc) ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n) i.succ)) *
      G ((Fin.cons a₀ a : Fin (s + 1 + 1) → Fin n) (Fin.last (s + 1))) col =
    G row a₀ * v 0 a₀ * (G a₀ (a 0) * (∏ i, v i.succ (a i)) *
      (∏ i : Fin s, G (a i.castSucc) (a i.succ)) * G (a (Fin.last s)) col)
  rw [hV, hG]
  have hl : Fin.last (s + 1) = (Fin.last s).succ := rfl
  rw [hl, Fin.cons_zero, Fin.cons_succ]
  ring

lemma matrixChain_entry {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (s : ℕ) (v : Fin (s + 1) → Fin n → ℝ) (row col : Fin n) :
    matrixChain G s v row col = ∑ a, matrixPath G s v a row col := by
  induction s generalizing row col with
  | zero =>
    rw [matrixChain, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    rw [sum_fin_functions_cons]
    apply Finset.sum_congr rfl
    intro a₀ _
    simp [matrixPath]
  | succ s ih =>
    rw [matrixChain, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    rw [sum_fin_functions_cons]
    apply Finset.sum_congr rfl
    intro a₀ _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact (matrixPath_cons G v a₀ a row col).symm

lemma matrixChain_boundary {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin n → ℝ) (b : Fin n) (hrow : ∀ a, G b a = U a) (hcol : ∀ a, G a b = U a)
    (s : ℕ) (v : Fin (s + 1) → Fin n → ℝ) :
    matrixChain G s v b b = ∑ a, boundaryChain U G s v a := by
  rw [matrixChain_entry]
  apply Finset.sum_congr rfl
  intro a _
  simp only [matrixPath, boundaryChain, hrow, hcol]

lemma fourth_chain_entry_bound (M A L : ℝ) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hz : M ^ (-(47 / 100 : ℝ)) ≤ 1 / 2) (s n : ℕ)
    (p : Fin (s + 1) → ℕ) (hp : ∀ i, 1 ≤ p i) (hs : ∑ i, p i = 4)
    (U : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (b : Fin n)
    (hrow : ∀ a, G b a = U a) (hcol : ∀ a, G a b = U a)
    (v : Fin (s + 1) → Fin n → ℝ)
    (hU : ∀ a, |L * U a| ≤ 2 * M ^ ((n : ℝ) - a.val - 1))
    (hG : ∀ a b, |G a b| ≤ 4 * M ^
      (min ((n : ℝ) - a.val) ((n : ℝ) - b.val) - 1 -
        (99 / 100 : ℝ) * max ((n : ℝ) - a.val) ((n : ℝ) - b.val)))
    (hV : ∀ i a, |v i a| ≤ A * M ^
      (1 - (99 / 100 : ℝ) * p i * ((n : ℝ) - a.val))) :
    L ^ 2 * |matrixChain G s v b b| ≤ (8 * A) ^ (s + 1) * M ^ (-(72 / 25 : ℝ)) := by
  rw [matrixChain_boundary G U b hrow hcol]
  exact fourth_chain_sum_bound M A L hM hA hz s n p hp hs U G v hU hG hV

lemma inverseJet₄_chains {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v₁ v₂ v₃ v₄ : Fin n → ℝ) :
    inverseJet₄ G (Matrix.diagonal v₁) (Matrix.diagonal v₂)
      (Matrix.diagonal v₃) (Matrix.diagonal v₄) =
      (24 : ℕ) • matrixChain G 3 ![v₁, v₁, v₁, v₁] -
      (12 : ℕ) • matrixChain G 2 ![v₂, v₁, v₁] -
      (12 : ℕ) • matrixChain G 2 ![v₁, v₂, v₁] -
      (12 : ℕ) • matrixChain G 2 ![v₁, v₁, v₂] +
      (6 : ℕ) • matrixChain G 1 ![v₂, v₂] +
      (4 : ℕ) • matrixChain G 1 ![v₃, v₁] +
      (4 : ℕ) • matrixChain G 1 ![v₁, v₃] - matrixChain G 0 ![v₄] := by
  simp [inverseJet₄, matrixChain, nsmul_eq_mul, ← mul_assoc]

noncomputable def inverseFourthMajorant (A : ℝ) : ℝ :=
  24 * (8 * A) ^ 4 + 36 * (8 * A) ^ 3 + 14 * (8 * A) ^ 2 + 8 * A

lemma absolute_polynomial_bound (L t C₄ C₃ C₂ C₁ a b c d e f g h : ℝ)
    (hL : 0 ≤ L)
    (ha : L * |a| ≤ C₄ * t) (hb : L * |b| ≤ C₃ * t)
    (hc : L * |c| ≤ C₃ * t) (hd : L * |d| ≤ C₃ * t)
    (he : L * |e| ≤ C₂ * t) (hf : L * |f| ≤ C₂ * t)
    (hg : L * |g| ≤ C₂ * t) (hh : L * |h| ≤ C₁ * t) :
    L * |24 * a - 12 * b - 12 * c - 12 * d + 6 * e + 4 * f + 4 * g - h| ≤
      (24 * C₄ + 36 * C₃ + 14 * C₂ + C₁) * t := by
  have habs : |24 * a - 12 * b - 12 * c - 12 * d + 6 * e + 4 * f + 4 * g - h| ≤
      24 * |a| + 12 * |b| + 12 * |c| + 12 * |d| + 6 * |e| + 4 * |f| + 4 * |g| + |h| := by
    calc
      _ ≤ |24 * a| + |12 * b| + |12 * c| + |12 * d| + |6 * e| + |4 * f| + |4 * g| + |h| := by
        have h₁ := abs_sub (24 * a) (12 * b)
        have h₂ := abs_sub (24 * a - 12 * b) (12 * c)
        have h₃ := abs_sub (24 * a - 12 * b - 12 * c) (12 * d)
        have h₄ := abs_add_le (24 * a - 12 * b - 12 * c - 12 * d) (6 * e)
        have h₅ := abs_add_le (24 * a - 12 * b - 12 * c - 12 * d + 6 * e) (4 * f)
        have h₆ := abs_add_le (24 * a - 12 * b - 12 * c - 12 * d + 6 * e + 4 * f) (4 * g)
        have h₇ := abs_sub (24 * a - 12 * b - 12 * c - 12 * d + 6 * e + 4 * f + 4 * g) h
        linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
      _ = _ := by norm_num [abs_mul]
  have hm := mul_le_mul_of_nonneg_left habs hL
  nlinarith only [hm, ha, hb, hc, hd, he, hf, hg, hh]

lemma inverseJet₄_boundary_bound (M A L : ℝ) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hz : M ^ (-(47 / 100 : ℝ)) ≤ 1 / 2) (n : ℕ)
    (U : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (b : Fin n)
    (hrow : ∀ a, G b a = U a) (hcol : ∀ a, G a b = U a)
    (v : Fin 4 → Fin n → ℝ)
    (hU : ∀ a, |L * U a| ≤ 2 * M ^ ((n : ℝ) - a.val - 1))
    (hG : ∀ a b, |G a b| ≤ 4 * M ^
      (min ((n : ℝ) - a.val) ((n : ℝ) - b.val) - 1 -
        (99 / 100 : ℝ) * max ((n : ℝ) - a.val) ((n : ℝ) - b.val)))
    (hV : ∀ i a, |v i a| ≤ A * M ^
      (1 - (99 / 100 : ℝ) * (i.val + 1) * ((n : ℝ) - a.val))) :
    L ^ 2 * |inverseJet₄ G (Matrix.diagonal (v 0)) (Matrix.diagonal (v 1))
        (Matrix.diagonal (v 2)) (Matrix.diagonal (v 3)) b b| ≤
      inverseFourthMajorant A * M ^ (-(72 / 25 : ℝ)) := by
  have H (s : ℕ) (q : Fin (s + 1) → Fin 4) (hq : ∑ i, ((q i).val + 1) = 4) :
      L ^ 2 * |matrixChain G s (fun i => v (q i)) b b| ≤
        (8 * A) ^ (s + 1) * M ^ (-(72 / 25 : ℝ)) := by
    apply fourth_chain_entry_bound M A L hM hA hz s n (fun i => (q i).val + 1)
      (fun _ => Nat.succ_le_succ (Nat.zero_le _)) hq U G b hrow hcol _ hU hG
    intro i a
    simpa only [Nat.cast_add, Nat.cast_one] using hV (q i) a
  have h₁ := H 3 ![0, 0, 0, 0] (by decide)
  have h₂ := H 2 ![1, 0, 0] (by decide)
  have h₃ := H 2 ![0, 1, 0] (by decide)
  have h₄ := H 2 ![0, 0, 1] (by decide)
  have h₅ := H 1 ![1, 1] (by decide)
  have h₆ := H 1 ![2, 0] (by decide)
  have h₇ := H 1 ![0, 2] (by decide)
  have h₈ := H 0 ![3] (by decide)
  have comp {m : ℕ} (q : Fin m → Fin 4) (w : Fin m → (Fin n → ℝ))
      (hw : ∀ i, v (q i) = w i) : (fun i => v (q i)) = w := funext hw
  rw [comp _ ![v 0, v 0, v 0, v 0] (by intro i; fin_cases i <;> rfl)] at h₁
  rw [comp _ ![v 1, v 0, v 0] (by intro i; fin_cases i <;> rfl)] at h₂
  rw [comp _ ![v 0, v 1, v 0] (by intro i; fin_cases i <;> rfl)] at h₃
  rw [comp _ ![v 0, v 0, v 1] (by intro i; fin_cases i <;> rfl)] at h₄
  rw [comp _ ![v 1, v 1] (by intro i; fin_cases i <;> rfl)] at h₅
  rw [comp _ ![v 2, v 0] (by intro i; fin_cases i <;> rfl)] at h₆
  rw [comp _ ![v 0, v 2] (by intro i; fin_cases i <;> rfl)] at h₇
  rw [comp _ ![v 3] (by intro i; fin_cases i; rfl)] at h₈
  rw [inverseJet₄_chains]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  exact absolute_polynomial_bound (L ^ 2) (M ^ (-(72 / 25 : ℝ)))
    ((8 * A) ^ 4) ((8 * A) ^ 3) ((8 * A) ^ 2) (8 * A) _ _ _ _ _ _ _ _
    (sq_nonneg _) h₁ h₂ h₃ h₄ h₅ h₆ h₇ (by simpa only [Nat.zero_add, pow_one] using h₈)

lemma decay_nat_power (M c : ℝ) (hM : 0 < M) (n p : ℕ) :
    ((M ^ (-c)) ^ n) ^ p = M ^ (-c * (p : ℝ) * (n : ℝ)) := by
  rw [← pow_mul, ← Real.rpow_mul_natCast hM.le, Nat.cast_mul]
  congr 1
  ring
lemma potential_power_identity (M A c : ℝ) (hM : 0 < M) (n p : ℕ) :
    A * M * ((M ^ (-c)) ^ n) ^ p = A * M ^ (1 - c * (p : ℝ) * (n : ℝ)) := by
  rw [decay_nat_power M c hM]
  rw [show 1 - c * (p : ℝ) * (n : ℝ) = 1 + (-c * (p : ℝ) * (n : ℝ)) by ring,
    Real.rpow_add hM, Real.rpow_one, mul_assoc]
lemma natural_distance_power (M : ℝ) (n a : ℕ) (ha : a < n) :
    M ^ (n - a - 1) = M ^ ((n : ℝ) - a - 1) := by
  rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n - a),
    Nat.cast_sub (Nat.le_of_lt ha), Nat.cast_one]
lemma successive_distance_power (M : ℝ) (n a : ℕ) (ha : a < n) :
    M ^ (n + 1 - (a + 1) - 1) = M ^ ((n : ℝ) - a - 1) := by
  rw [Nat.add_sub_add_right]
  exact natural_distance_power M n a ha
lemma green_power_identity (M c : ℝ) (hM : 0 < M) (n a b : ℕ) (ha : a < n) (hb : b < n) :
    M ^ (n + 1 - max (a + 1) (b + 1) - 1) *
      (M ^ (-c)) ^ (n + 1 - min (a + 1) (b + 1)) =
    M ^ (min ((n : ℝ) - a) ((n : ℝ) - b) - 1 -
      c * max ((n : ℝ) - a) ((n : ℝ) - b)) := by
  rcases le_total a b with h | h
  · have hab : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [max_eq_right (Nat.add_le_add_right h 1), min_eq_left (Nat.add_le_add_right h 1),
      successive_distance_power M n b hb, Nat.add_sub_add_right,
      ← Real.rpow_mul_natCast hM.le, Nat.cast_sub ha.le,
      ← Real.rpow_add hM, min_eq_right (by linarith : (n : ℝ) - b ≤ n - a),
      max_eq_left (by linarith : (n : ℝ) - b ≤ n - a)]
    congr 1
    ring
  · have hab : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [max_eq_left (Nat.add_le_add_right h 1), min_eq_right (Nat.add_le_add_right h 1),
      successive_distance_power M n a ha, Nat.add_sub_add_right,
      ← Real.rpow_mul_natCast hM.le, Nat.cast_sub hb.le,
      ← Real.rpow_add hM, min_eq_left (by linarith : (n : ℝ) - a ≤ n - b),
      max_eq_right (by linarith : (n : ℝ) - a ≤ n - b)]
    congr 1
    ring

lemma GoodIndex.varied_dirichlet_real_bound {k q₀ θ b : ℝ} {n : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b (n + 1)) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (a : Fin n) :
    let L := |tSolution (orbitCoefficient k q₀ θ) (n + 1)|
    let w := orbitCoefficient k q₀ (θ + ξ / L)
    |L * dirichletSolution w (n + 1) (a.val + 1)| ≤
      2 * growthBase k ^ ((n : ℝ) - a.val - 1) := by
  dsimp only
  rw [abs_mul, abs_abs]
  have h := hg.varied_dirichlet_bound hk hc ξ hξ (a.val + 1) (by omega)
  simpa only [successive_distance_power _ _ _ a.isLt] using h

lemma GoodIndex.varied_green_real_bound {k q₀ θ b : ℝ} {n : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b (n + 1)) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (a d : Fin n) :
    let L := |tSolution (orbitCoefficient k q₀ θ) (n + 1)|
    let w := orbitCoefficient k q₀ (θ + ξ / L)
    |greenMatrix w n a d| ≤ 4 * growthBase k ^
      (min ((n : ℝ) - a.val) ((n : ℝ) - d.val) - 1 -
        (99 / 100 : ℝ) * max ((n : ℝ) - a.val) ((n : ℝ) - d.val)) := by
  dsimp only
  have hM : 0 < growthBase k := lt_of_lt_of_le (by norm_num) (growthBase_ge_four k hk)
  have h := hg.varied_green_bound hk hc ξ hξ (a.val + 1) (d.val + 1) (by omega) (by omega)
  dsimp only at h
  rw [mul_assoc, green_power_identity (growthBase k) goodExponent hM n a.val d.val a.isLt d.isLt] at h
  simpa only [greenMatrix, goodExponent] using h

noncomputable def rescaledPotentialJets (k q₀ θ L ξ : ℝ) (n : ℕ) : Fin 4 → Fin n → ℝ :=
  ![fun a => rescaledV₁ k q₀ θ L ξ (a.val + 1),
    fun a => rescaledV₂ k q₀ θ L ξ (a.val + 1),
    fun a => rescaledV₃ k q₀ θ L ξ (a.val + 1),
    fun a => rescaledV₄ k q₀ θ L ξ (a.val + 1)]

lemma inflate_potential_bound (x C A M c : ℝ) (d p : ℕ) (hM : 0 < M)
    (hA : 0 ≤ A) (hC : C ≤ 52)
    (hx : |x| ≤ C * (A * M) * ((M ^ (-c)) ^ d) ^ p) :
    |x| ≤ (52 * A) * M ^ (1 - c * (p : ℝ) * (d : ℝ)) := by
  calc
    _ ≤ C * (A * M) * ((M ^ (-c)) ^ d) ^ p := hx
    _ ≤ 52 * (A * M) * ((M ^ (-c)) ^ d) ^ p := by gcongr
    _ = _ := by rw [← mul_assoc, potential_power_identity M (52 * A) c hM d p]

lemma GoodIndex.rescaled_potential_real_bound {k q₀ θ b : ℝ} {n : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b (n + 1)) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (i : Fin 4) (a : Fin n) :
    let L := |tSolution (orbitCoefficient k q₀ θ) (n + 1)|
    |rescaledPotentialJets k q₀ θ L ξ n i a| ≤
      (52 * derivativeMajorant) * growthBase k ^
        (1 - (99 / 100 : ℝ) * (i.val + 1) * ((n : ℝ) - a.val)) := by
  dsimp only
  have hM : 0 < growthBase k := lt_of_lt_of_le (by norm_num) (growthBase_ge_four k hk)
  have hA : 0 ≤ derivativeMajorant := by unfold derivativeMajorant; positivity
  have h := hg.rescaled_potential_bounds hk hc ξ hξ (a.val + 1) (by omega)
  have hd : ((n + 1 - (a.val + 1) : ℕ) : ℝ) = (n : ℝ) - a.val := by
    rw [Nat.add_sub_add_right, Nat.cast_sub a.isLt.le]
  have H (x C : ℝ) (p : ℕ) (hC : C ≤ 52)
      (hx : |x| ≤ C * (derivativeMajorant * growthBase k) *
        ((growthBase k ^ (-goodExponent)) ^ (n + 1 - (a.val + 1))) ^ p) :
      |x| ≤ (52 * derivativeMajorant) * growthBase k ^
        (1 - (99 / 100 : ℝ) * (p : ℝ) * ((n : ℝ) - a.val)) := by
    have hh := inflate_potential_bound x C derivativeMajorant (growthBase k) goodExponent
      (n + 1 - (a.val + 1)) p hM hA hC hx
    simpa only [hd, goodExponent] using hh
  fin_cases i
  · simpa [rescaledPotentialJets, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num] using H _ 2 1 (by norm_num) (by simpa only [pow_one] using h.1)
  · simpa [rescaledPotentialJets, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num] using H _ 5 2 (by norm_num) h.2.1
  · simpa [rescaledPotentialJets, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num] using H _ 15 3 (by norm_num) h.2.2.1
  · simpa [rescaledPotentialJets, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num] using H _ 52 4 le_rfl h.2.2.2

lemma greenMatrix_first_row {n : ℕ} (v : ℕ → ℝ) (a : Fin (n + 1)) :
    greenMatrix v (n + 1) 0 a = dirichletSolution v (n + 2) (a.val + 1) := by
  simp only [greenMatrix, greenKernel, Fin.val_zero, zero_add,
    min_eq_left (by omega : 1 ≤ a.val + 1), max_eq_right (by omega : 1 ≤ a.val + 1),
    tSolution, linearSolution, one_mul]

lemma greenMatrix_first_col {n : ℕ} (v : ℕ → ℝ) (a : Fin (n + 1)) :
    greenMatrix v (n + 1) a 0 = dirichletSolution v (n + 2) (a.val + 1) := by
  change greenKernel _ _ _ _ = _
  rw [greenKernel_symm]
  exact greenMatrix_first_row v a

theorem GoodIndex.rescaled_inverse_fourth_bound {k q₀ θ b : ℝ} {n : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b (n + 2)) (hk : 0 ≤ k)
    (hc : HigherControl k) (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    let L := |tSolution (orbitCoefficient k q₀ θ) (n + 2)|
    L ^ 2 * |rescaledInverse₄ k q₀ θ L ξ (n + 1) 0 0| ≤
      inverseFourthMajorant (52 * derivativeMajorant) * growthBase k ^ (-(72 / 25 : ℝ)) := by
  dsimp only
  let L := |tSolution (orbitCoefficient k q₀ θ) (n + 2)|
  let w := orbitCoefficient k q₀ (θ + ξ / L)
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hL : 0 < L := abs_pos.mpr (hg.t_ne_zero hM)
  have ht : tSolution w (n + 2) ≠ 0 := by
    have hh : L / 2 ≤ |tSolution w (n + 2)| := hg.varied_t_lower hk hc.1 ξ hξ
    exact abs_pos.mp (by linarith)
  have he := rescaledInverse_eq_greenMatrix k q₀ θ L ξ (n + 1) ht
  unfold rescaledInverse₄
  rw [he]
  exact inverseJet₄_boundary_bound (growthBase k) (52 * derivativeMajorant) L hM.le
    (by unfold derivativeMajorant; positivity) hz (n + 1)
    (fun a => dirichletSolution w (n + 2) (a.val + 1)) (greenMatrix w (n + 1)) 0
    (greenMatrix_first_row w) (greenMatrix_first_col w) (rescaledPotentialJets k q₀ θ L ξ (n + 1))
    (hg.varied_dirichlet_real_bound hk hc ξ hξ) (hg.varied_green_real_bound hk hc ξ hξ)
    (hg.rescaled_potential_real_bound hk hc ξ hξ)

lemma continuous_linearSolution {v : ℝ → ℕ → ℝ} (hv : ∀ n, Continuous (fun x => v x n))
    (a b : ℝ) (n : ℕ) : Continuous (fun x => linearSolution (v x) a b n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more n h₀ h₁ => exact ((hv (n + 1)).mul h₁).sub h₀

lemma continuous_orbitCoefficient (k q₀ : ℝ) (n : ℕ) :
    Continuous (fun x => orbitCoefficient k q₀ x n) := by
  exact (continuous_iff_continuousAt.mpr (fun z => (hasDerivAt_potential k z).continuousAt)).comp
    (continuous_liftedOrbit k q₀ n)

lemma continuous_rescaled_tSolution (k q₀ θ L : ℝ) (j : ℕ) :
    Continuous (fun ξ => tSolution (orbitCoefficient k q₀ (θ + ξ / L)) j) := by
  exact (continuous_linearSolution (continuous_orbitCoefficient k q₀) 0 1 j).comp
    (continuous_const.add (continuous_id.div_const L))

lemma iteratedDeriv_of_jets (s : Set ℝ) (hs : IsOpen s) (f : ℕ → ℝ → ℝ) (n : ℕ)
    (hd : ∀ i < n, ∀ x ∈ s, HasDerivAt (f i) (f (i + 1) x) x) :
    ∀ i ≤ n, ∀ x ∈ s, iteratedDeriv i (f 0) x = f i x := by
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    intro hi x hx
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv i (f 0) =ᶠ[nhds x] f i := by
      filter_upwards [hs.eventually_mem hx] with y hy
      exact ih (by omega) y hy
    rw [he.deriv_eq]
    exact (hd i (by omega) x hx).deriv

lemma hasDerivAt_matrix_entry {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {x : ℝ} (hf : HasDerivAt f f' x) (a b : Fin n) :
    HasDerivAt (fun y => f y a b) (f' a b) x := by
  exact (matrixEntryCLM n a b).hasFDerivAt.comp_hasDerivAt x hf

lemma iteratedDeriv_rescaledInverse_entry (k q₀ θ L ξ : ℝ) (n : ℕ) (a b : Fin n)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (n + 1) ≠ 0) :
    iteratedDeriv 4 (fun x => rescaledInverse k q₀ θ L x n a b) ξ =
      rescaledInverse₄ k q₀ θ L ξ n a b := by
  let g : ℕ → ℝ → ℝ := fun i => match i with
    | 0 => fun x => rescaledInverse k q₀ θ L x n a b
    | 1 => fun x => rescaledInverse₁ k q₀ θ L x n a b
    | 2 => fun x => rescaledInverse₂ k q₀ θ L x n a b
    | 3 => fun x => rescaledInverse₃ k q₀ θ L x n a b
    | _ => fun x => rescaledInverse₄ k q₀ θ L x n a b
  let s : Set ℝ := {x | tSolution (orbitCoefficient k q₀ (θ + x / L)) (n + 1) ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage (continuous_rescaled_tSolution k q₀ θ L (n + 1))
  have hd : ∀ i < 4, ∀ x ∈ s, HasDerivAt (g i) (g (i + 1) x) x := by
    intro i hi x hx
    interval_cases i
    · exact hasDerivAt_matrix_entry (hasDerivAt_rescaledInverse k q₀ θ L x n hx) a b
    · exact hasDerivAt_matrix_entry (hasDerivAt_rescaledInverse₁ k q₀ θ L x n hx) a b
    · exact hasDerivAt_matrix_entry (hasDerivAt_rescaledInverse₂ k q₀ θ L x n hx) a b
    · exact hasDerivAt_matrix_entry (hasDerivAt_rescaledInverse₃ k q₀ θ L x n hx) a b
  exact iteratedDeriv_of_jets s hs g 4 hd 4 le_rfl ξ ht

lemma rescaledInverse_boundary (k q₀ θ L ξ : ℝ) (n : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (n + 2) ≠ 0) :
    rescaledInverse k q₀ θ L ξ (n + 1) 0 0 =
      boundaryValue (orbitCoefficient k q₀ (θ + ξ / L)) (n + 2) := by
  rw [rescaledInverse_eq_greenMatrix _ _ _ _ _ _ ht, greenMatrix_first_row]
  rfl

lemma iteratedDeriv_boundaryValue (k q₀ θ L ξ : ℝ) (n : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (n + 2) ≠ 0) :
    iteratedDeriv 4 (fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / L)) (n + 2)) ξ =
      rescaledInverse₄ k q₀ θ L ξ (n + 1) 0 0 := by
  have he : (fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / L)) (n + 2))
      =ᶠ[nhds ξ] (fun x => rescaledInverse k q₀ θ L x (n + 1) 0 0) := by
    filter_upwards [(continuous_rescaled_tSolution k q₀ θ L (n + 2)).continuousAt.eventually_ne ht]
      with x hx
    exact (rescaledInverse_boundary k q₀ θ L x n hx).symm
  rw [he.iteratedDeriv_eq 4]
  exact iteratedDeriv_rescaledInverse_entry k q₀ θ L ξ (n + 1) 0 0 ht

theorem GoodIndex.boundary_fourth_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    let L := |tSolution (orbitCoefficient k q₀ θ) j|
    L ^ 2 * |iteratedDeriv 4 (fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / L)) j) ξ| ≤
      inverseFourthMajorant (52 * derivativeMajorant) * growthBase k ^ (-(14 / 5 : ℝ)) := by
  dsimp only
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hA : 0 ≤ inverseFourthMajorant (52 * derivativeMajorant) := by
    unfold inverseFourthMajorant derivativeMajorant; positivity
  rcases j with _ | j
  · simp [boundaryValue, sSolution, tSolution, linearSolution]
    positivity
  rcases j with _ | n
  · simp [boundaryValue, sSolution, tSolution, linearSolution]
    positivity
  have hL := abs_pos.mpr (hg.t_ne_zero hM)
  have ht : tSolution (orbitCoefficient k q₀ (θ + ξ / |tSolution (orbitCoefficient k q₀ θ) (n + 2)|))
      (n + 2) ≠ 0 := by
    apply abs_pos.mp
    have hh := hg.varied_t_lower hk hc.1 ξ hξ
    linarith
  rw [iteratedDeriv_boundaryValue _ _ _ _ _ _ ht]
  exact (hg.rescaled_inverse_fourth_bound hk hc hz ξ hξ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM.le (by norm_num)) hA)

lemma eventually_chain_ratio_small :
    ∀ᶠ k : ℝ in Filter.atTop, growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2 := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 47 / 100 by norm_num)).comp tendsto_growthBase
  exact (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).mono (fun _ h => h.le)

theorem eventually_boundary_fourth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℝ in Filter.atTop,
      ∀ (q₀ θ b : ℝ) (j : ℕ), GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j →
      ∀ ξ : ℝ, |ξ| ≤ 1 →
      let L := |tSolution (orbitCoefficient k q₀ θ) j|
      L ^ 2 * |iteratedDeriv 4 (fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / L)) j) ξ| ≤
        C * growthBase k ^ (-(14 / 5 : ℝ)) := by
  refine ⟨inverseFourthMajorant (52 * derivativeMajorant), ?_, ?_⟩
  · unfold inverseFourthMajorant derivativeMajorant; positivity
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), eventually_HigherControl,
    eventually_chain_ratio_small] with k hk hc hz
  intro q₀ θ b j hg ξ hξ
  exact hg.boundary_fourth_bound hk hc hz ξ hξ

noncomputable def scalarReciprocalJet (i : ℕ) (d : ℕ → ℝ) : ℝ := match i with
  | 0 => (d 0)⁻¹
  | 1 => inverseJet₁ (d 0)⁻¹ (d 1)
  | 2 => inverseJet₂ (d 0)⁻¹ (d 1) (d 2)
  | 3 => inverseJet₃ (d 0)⁻¹ (d 1) (d 2) (d 3)
  | _ => inverseJet₄ (d 0)⁻¹ (d 1) (d 2) (d 3) (d 4)

noncomputable def scalarProductJet (i : ℕ) (n d : ℕ → ℝ) : ℝ := match i with
  | 0 => n 0 * d 0
  | 1 => n 1 * d 0 + n 0 * d 1
  | 2 => n 2 * d 0 + 2 * n 1 * d 1 + n 0 * d 2
  | 3 => n 3 * d 0 + 3 * n 2 * d 1 + 3 * n 1 * d 2 + n 0 * d 3
  | _ => n 4 * d 0 + 4 * n 3 * d 1 + 6 * n 2 * d 2 + 4 * n 1 * d 3 + n 0 * d 4

lemma hasDerivAt_scalarReciprocalJet {d : ℕ → ℝ → ℝ} {x : ℝ}
    (hd : ∀ i < 4, HasDerivAt (d i) (d (i + 1) x) x) (h₀ : d 0 x ≠ 0)
    (i : ℕ) (hi : i < 4) :
    HasDerivAt (fun y => scalarReciprocalJet i (fun p => d p y))
      (scalarReciprocalJet (i + 1) (fun p => d p x)) x := by
  have hG : HasDerivAt (fun y => (d 0 y)⁻¹) (inverseJet₁ (d 0 x)⁻¹ (d 1 x)) x := by
    convert! (hd 0 (by omega)).inv h₀ using 1
    simp only [inverseJet₁, div_eq_mul_inv]
    ring
  interval_cases i
  · exact hG
  · exact hasDerivAt_inverseJet₁ hG (hd 1 (by omega))
  · exact hasDerivAt_inverseJet₂ hG (hd 1 (by omega)) (hd 2 (by omega))
  · exact hasDerivAt_inverseJet₃ hG (hd 1 (by omega)) (hd 2 (by omega)) (hd 3 (by omega))

lemma hasDerivAt_scalarProductJet {n d : ℕ → ℝ → ℝ} {x : ℝ}
    (hn : ∀ i < 4, HasDerivAt (n i) (n (i + 1) x) x)
    (hd : ∀ i < 4, HasDerivAt (d i) (d (i + 1) x) x) (i : ℕ) (hi : i < 4) :
    HasDerivAt (fun y => scalarProductJet i (fun p => n p y) (fun p => d p y))
      (scalarProductJet (i + 1) (fun p => n p x) (fun p => d p x)) x := by
  have hn₀ := hn 0 (by omega); have hn₁ := hn 1 (by omega)
  have hn₂ := hn 2 (by omega); have hn₃ := hn 3 (by omega)
  have hd₀ := hd 0 (by omega); have hd₁ := hd 1 (by omega)
  have hd₂ := hd 2 (by omega); have hd₃ := hd 3 (by omega)
  interval_cases i
  · exact hn₀.mul hd₀
  · convert! (hn₁.mul hd₀).add (hn₀.mul hd₁) using 1
    simp only [scalarProductJet, Nat.reduceAdd]
    ring
  · convert! ((hn₂.mul hd₀).add ((hn₁.const_mul 2).mul hd₁)).add (hn₀.mul hd₂)
      using 1
    simp only [scalarProductJet, Nat.reduceAdd]
    ring
  · convert! (((hn₃.mul hd₀).add ((hn₂.const_mul 3).mul hd₁)).add
      ((hn₁.const_mul 3).mul hd₂)).add (hn₀.mul hd₃)
      using 1
    simp only [scalarProductJet, Nat.reduceAdd]
    ring

lemma scalarReciprocalJet_bound (d : ℕ → ℝ) (hd₀ : 1 / 2 ≤ |d 0|)
    (hd : ∀ i, 1 ≤ i → i ≤ 4 → |d i| ≤ 2) (i : ℕ) (hi : i ≤ 4) :
    |scalarReciprocalJet i d| ≤ 20000 := by
  have hG : |(d 0)⁻¹| ≤ 2 := by
    rw [abs_inv, inv_le_iff_one_le_mul₀ (by linarith : 0 < |d 0|)]
    linarith
  have h₁ := hd 1 (by omega) (by omega)
  have h₂ := hd 2 (by omega) (by omega)
  have h₃ := hd 3 (by omega) (by omega)
  have h₄ := hd 4 (by omega) (by omega)
  interval_cases i
  · exact hG.trans (by norm_num)
  · simp only [scalarReciprocalJet, inverseJet₁, abs_neg, abs_mul]
    calc
      |(d 0)⁻¹| * |d 1| * |(d 0)⁻¹| ≤ 2 * 2 * 2 := by gcongr
      _ ≤ 20000 := by norm_num
  · simp only [scalarReciprocalJet, inverseJet₂]
    calc
      _ ≤ |2 * (d 0)⁻¹ * d 1 * (d 0)⁻¹ * d 1 * (d 0)⁻¹| + |(d 0)⁻¹ * d 2 * (d 0)⁻¹| := abs_sub _ _
      _ ≤ 2 * 2 * 2 * 2 * 2 * 2 + 2 * 2 * 2 := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
      _ ≤ 20000 := by norm_num
  · simp only [scalarReciprocalJet, inverseJet₃]
    calc
      _ ≤ |6 * (d 0)⁻¹ * d 1 * (d 0)⁻¹ * d 1 * (d 0)⁻¹ * d 1 * (d 0)⁻¹| +
          |3 * (d 0)⁻¹ * d 2 * (d 0)⁻¹ * d 1 * (d 0)⁻¹| +
          |3 * (d 0)⁻¹ * d 1 * (d 0)⁻¹ * d 2 * (d 0)⁻¹| + |(d 0)⁻¹ * d 3 * (d 0)⁻¹| := by
        grw [abs_sub, abs_add_le, abs_add_le]; rw [abs_neg]
      _ ≤ 6 * 2 * 2 * 2 * 2 * 2 * 2 * 2 + 3 * 2 * 2 * 2 * 2 * 2 +
          3 * 2 * 2 * 2 * 2 * 2 + 2 * 2 * 2 := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        gcongr
      _ ≤ 20000 := by norm_num
  · have he : inverseJet₄ (d 0)⁻¹ (d 1) (d 2) (d 3) (d 4) =
        24 * ((d 0)⁻¹)^5 * (d 1)^4 - 36 * ((d 0)⁻¹)^4 * (d 1)^2 * d 2 +
        6 * ((d 0)⁻¹)^3 * (d 2)^2 + 8 * ((d 0)⁻¹)^3 * d 1 * d 3 - ((d 0)⁻¹)^2 * d 4 := by
      unfold inverseJet₄; ring
    simp only [scalarReciprocalJet]
    rw [he]
    calc
      _ ≤ |24 * ((d 0)⁻¹)^5 * (d 1)^4| + |36 * ((d 0)⁻¹)^4 * (d 1)^2 * d 2| +
        |6 * ((d 0)⁻¹)^3 * (d 2)^2| + |8 * ((d 0)⁻¹)^3 * d 1 * d 3| + |((d 0)⁻¹)^2 * d 4| := by
        grw [abs_sub, abs_add_le, abs_add_le, abs_sub]
      _ ≤ 24 * 2^5 * 2^4 + 36 * 2^4 * 2^2 * 2 + 6 * 2^3 * 2^2 +
        8 * 2^3 * 2 * 2 + 2^2 * 2 := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24),
          abs_of_pos (by norm_num : (0 : ℝ) < 36), abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        gcongr
      _ ≤ 20000 := by norm_num

lemma scalarProductJet_bound (n d : ℕ → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hn : ∀ i ≤ 4, |n i| ≤ B) (hd : ∀ i ≤ 4, |d i| ≤ C) (i : ℕ) (hi : i ≤ 4) :
    |scalarProductJet i n d| ≤ 16 * B * C := by
  have h₀ := hn 0 (by omega); have h₁ := hn 1 (by omega); have h₂ := hn 2 (by omega)
  have h₃ := hn 3 (by omega); have h₄ := hn 4 (by omega)
  have g₀ := hd 0 (by omega); have g₁ := hd 1 (by omega); have g₂ := hd 2 (by omega)
  have g₃ := hd 3 (by omega); have g₄ := hd 4 (by omega)
  interval_cases i <;> simp only [scalarProductJet]
  · rw [abs_mul]
    exact (mul_le_mul h₀ g₀ (abs_nonneg _) hB).trans (by nlinarith [mul_nonneg hB hC])
  · calc
      _ ≤ |n 1 * d 0| + |n 0 * d 1| := abs_add_le _ _
      _ ≤ B * C + B * C := by simp only [abs_mul]; gcongr
      _ ≤ 16 * B * C := by nlinarith [mul_nonneg hB hC]
  · calc
      _ ≤ |n 2 * d 0| + |2 * n 1 * d 1| + |n 0 * d 2| := by grw [abs_add_le, abs_add_le]
      _ ≤ B * C + 2 * B * C + B * C := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
      _ ≤ 16 * B * C := by nlinarith [mul_nonneg hB hC]
  · calc
      _ ≤ |n 3 * d 0| + |3 * n 2 * d 1| + |3 * n 1 * d 2| + |n 0 * d 3| := by
        grw [abs_add_le, abs_add_le, abs_add_le]
      _ ≤ B * C + 3 * B * C + 3 * B * C + B * C := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
      _ ≤ 16 * B * C := by nlinarith [mul_nonneg hB hC]
  · calc
      _ ≤ |n 4 * d 0| + |4 * n 3 * d 1| + |6 * n 2 * d 2| + |4 * n 1 * d 3| + |n 0 * d 4| := by
        grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le]
      _ ≤ B * C + 4 * B * C + 6 * B * C + 4 * B * C + B * C := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 6)]; gcongr
      _ = 16 * B * C := by ring

noncomputable def rescaledTJet (p : ℕ) (k q₀ θ L ξ : ℝ) (l : ℕ) : ℝ := match p with
  | 0 => rescaledD₁ k q₀ θ L ξ l
  | 1 => rescaledD₂ k q₀ θ L ξ l
  | 2 => rescaledD₃ k q₀ θ L ξ l
  | 3 => rescaledD₄ k q₀ θ L ξ l
  | _ => rescaledD₅ k q₀ θ L ξ l

lemma hasDerivAt_rescaledTJet (k q₀ θ L ξ : ℝ) (l p : ℕ) (hp : p < 4) :
    HasDerivAt (fun x => rescaledTJet p k q₀ θ L x l) (rescaledTJet (p + 1) k q₀ θ L ξ l) ξ := by
  interval_cases p
  · exact hasDerivAt_rescaledD₁ k q₀ θ L ξ l
  · exact hasDerivAt_rescaledD₂ k q₀ θ L ξ l
  · exact hasDerivAt_rescaledD₃ k q₀ θ L ξ l
  · exact hasDerivAt_rescaledD₄ k q₀ θ L ξ l

lemma GoodIndex.rescaledTJet_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (l : ℕ) (hl : l ≤ j)
    (p : ℕ) (hp : p ≤ 4) :
    |rescaledTJet p k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| ξ l| ≤
      2 * (growthBase k ^ (-goodExponent)) ^ (j - l) := by
  let r := growthBase k ^ (-goodExponent)
  let V := derivativeMajorant * growthBase k
  have hr : 0 ≤ r := (rescaling_ratio_bounds k hk).1.le
  have hr₁ : r ≤ 1 := (rescaling_ratio_bounds k hk).2
  have hV : 0 ≤ V := mul_nonneg derivativeMajorant_pos.le
    (by have := growthBase_ge_four k hk; linarith)
  have hB : 0 ≤ r ^ (j - l) := pow_nonneg hr _
  have hB₁ : r ^ (j - l) ≤ 1 := pow_le_one₀ hr hr₁
  have hcoarse (i : ℕ) (hi : 2 ≤ i) (z : ℝ)
      (hz : |z| ≤ (512 * V * r ^ i) * (r ^ (j - l)) ^ i) : |z| ≤ 2 * r ^ (j - l) := by
    have hc' := fixed_order_coarse V r i hV hr hr₁ hi hc.2
    have hp' : (r ^ (j - l)) ^ i ≤ r ^ (j - l) := by
      simpa only [pow_one] using pow_le_pow_of_le_one hB hB₁ (show 1 ≤ i by omega)
    calc
      |z| ≤ (512 * V * r ^ i) * (r ^ (j - l)) ^ i := hz
      _ ≤ 1 * r ^ (j - l) := mul_le_mul hc' hp' (pow_nonneg hB _) zero_le_one
      _ ≤ 2 * r ^ (j - l) := by linarith
  have hh := hg.rescaled_high_bounds hk hc ξ hξ l hl
  interval_cases p
  · exact hg.rescaled_derivative hk (by linarith only [hc.1]) ξ hξ l hl
  · exact hcoarse 2 (by omega) _ hh.1
  · exact hcoarse 3 (by omega) _ hh.2.1
  · exact hcoarse 4 (by omega) _ hh.2.2.1
  · exact hcoarse 5 (by omega) _ hh.2.2.2

lemma GoodIndex.rescaledD₁_terminal_lower {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    1 / 2 ≤ |rescaledD₁ k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| ξ j| := by
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hL := abs_pos.mpr (hg.t_ne_zero hM)
  have ht := hg.varied_t_lower hk hc.1 ξ hξ
  rw [rescaledD₁, abs_div, abs_abs, le_div_iff₀ hL]
  linarith

noncomputable def terminalQuotient (k q₀ θ L ξ : ℝ) (j : ℕ) : ℝ :=
  tSolution (orbitCoefficient k q₀ (θ + ξ / L)) (j - 1) /
    tSolution (orbitCoefficient k q₀ (θ + ξ / L)) j

lemma terminalQuotient_eq (k q₀ θ L ξ : ℝ) (j : ℕ) (hL : L ≠ 0) :
    terminalQuotient k q₀ θ L ξ j =
      rescaledTJet 0 k q₀ θ L ξ (j - 1) * scalarReciprocalJet 0 (fun p => rescaledTJet p k q₀ θ L ξ j) := by
  simp only [terminalQuotient, rescaledTJet, scalarReciprocalJet, rescaledD₁]
  rw [← div_eq_mul_inv, div_div_div_cancel_right₀ hL]

lemma iteratedDeriv_terminalQuotient (k q₀ θ L ξ : ℝ) (j p : ℕ) (hp : p ≤ 4)
    (hL : L ≠ 0) (ht : rescaledD₁ k q₀ θ L ξ j ≠ 0) :
    iteratedDeriv p (fun x => terminalQuotient k q₀ θ L x j) ξ =
      scalarProductJet p (fun i => rescaledTJet i k q₀ θ L ξ (j - 1))
        (fun i => scalarReciprocalJet i (fun v => rescaledTJet v k q₀ θ L ξ j)) := by
  let s : Set ℝ := {x | rescaledD₁ k q₀ θ L x j ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage (continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_rescaledD₁ k q₀ θ L x j).continuousAt))
  let g : ℕ → ℝ → ℝ := fun i x =>
    scalarProductJet i (fun v => rescaledTJet v k q₀ θ L x (j - 1))
      (fun v => scalarReciprocalJet v (fun u => rescaledTJet u k q₀ θ L x j))
  have hg : ∀ i < 4, ∀ x ∈ s, HasDerivAt (g i) (g (i + 1) x) x := by
    intro i hi x hx
    exact hasDerivAt_scalarProductJet
      (fun v hv => hasDerivAt_rescaledTJet k q₀ θ L x (j - 1) v hv)
      (fun v hv => hasDerivAt_scalarReciprocalJet
        (fun u hu => hasDerivAt_rescaledTJet k q₀ θ L x j u hu) hx v hv) i hi
  have he : (fun x => terminalQuotient k q₀ θ L x j) = g 0 :=
    funext (fun x => terminalQuotient_eq k q₀ θ L x j hL)
  rw [he]
  exact iteratedDeriv_of_jets s hs g 4 hg p hp ξ ht

theorem GoodIndex.quotient_derivatives {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (ξ : ℝ) (hξ : |ξ| ≤ 1) (p : ℕ) (hp : p ≤ 4) :
    |iteratedDeriv p (fun x => terminalQuotient k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| x j) ξ| ≤
      640000 * growthBase k ^ (-goodExponent) := by
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hL := abs_pos.mpr (hg.t_ne_zero hM)
  have ht := hg.rescaledD₁_terminal_lower hk hc ξ hξ
  have ht₀ : rescaledD₁ k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| ξ j ≠ 0 := by
    apply abs_pos.mp; linarith
  rw [iteratedDeriv_terminalQuotient _ _ _ _ _ _ _ hp hL.ne' ht₀]
  have hn : ∀ i ≤ 4, |rescaledTJet i k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| ξ (j - 1)| ≤
      2 * growthBase k ^ (-goodExponent) := by
    intro i hi
    have hh := hg.rescaledTJet_bound hk hc ξ hξ (j - 1) (by omega) i hi
    have he : j - (j - 1) = 1 := by have := hg.1; omega
    simpa only [he, pow_one] using hh
  have hd : ∀ i ≤ 4, |rescaledTJet i k q₀ θ |tSolution (orbitCoefficient k q₀ θ) j| ξ j| ≤ 2 := by
    intro i hi
    simpa only [Nat.sub_self, pow_zero, mul_one] using hg.rescaledTJet_bound hk hc ξ hξ j le_rfl i hi
  have hr := (rescaling_ratio_bounds k hk).1.le
  have h := scalarProductJet_bound _ _ (2 * growthBase k ^ (-goodExponent)) 20000
    (by positivity) (by norm_num) hn (fun i hi => scalarReciprocalJet_bound _ ht
      (fun v _ hv => hd v hv) i hi) p hp
  convert h using 1
  ring

lemma analytic_zeros_finite {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ x, f x ≠ 0) {K : Set ℝ} (hK : IsCompact K) :
    {x ∈ K | f x = 0}.Finite := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hz | hz
  · obtain ⟨x, hx⟩ := hn
    exact False.elim (hx (hz (mem_univ x)))
  · have hh := hK.finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (subset_univ K) hz)
    convert hh using 1
    ext x
    simp

lemma analytic_eq_of_positive_measure {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    {K S : Set ℝ} (hK : IsCompact K) (hSK : S ⊆ K)
    (hm : volume S ≠ 0) (he : EqOn f g S) : f = g := by
  by_contra hn
  have hx : ∃ x, (f - g) x ≠ 0 := by
    simpa only [Pi.sub_apply, sub_ne_zero] using Function.ne_iff.mp hn
  have hz := analytic_zeros_finite (hf.sub hg) hx hK
  have hsub : S ⊆ {x ∈ K | (f - g) x = 0} := by
    intro x hx
    exact ⟨hSK hx, sub_eq_zero.mpr (he hx)⟩
  exact hm (measure_mono_null hsub (hz.measure_zero volume))

lemma analytic_affine_cosine (z b : ℝ) :
    AnalyticOnNhd ℝ (fun h => Real.cos (2 * Real.pi * (z + b * h))) univ := by
  intro x _
  exact (Real.analyticAt_cos).comp
    (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))

lemma analytic_affine_sine (z b : ℝ) :
    AnalyticOnNhd ℝ (fun h => Real.sin (2 * Real.pi * (z + b * h))) univ := by
  intro x _
  exact (Real.analyticAt_sin).comp
    (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))

lemma polynomial_secant_obstruction (p : Polynomial ℝ) (z b : ℝ) (hb : b ≠ 0) :
    ¬ ∀ h : ℝ, p.eval h * Real.cos (2 * Real.pi * (z + b * h)) = 1 := by
  intro he
  have h := he ((1 / 4 - z) / b)
  have hphase : 2 * Real.pi * (z + b * ((1 / 4 - z) / b)) = Real.pi / 2 := by
    field_simp
    ring
  rw [hphase, Real.cos_pi_div_two, mul_zero] at h
  norm_num at h

lemma polynomial_secant_equality_null (p : Polynomial ℝ) (z b : ℝ) (hb : b ≠ 0)
    {K : Set ℝ} (hK : IsCompact K) :
    volume {h ∈ K | p.eval h * Real.cos (2 * Real.pi * (z + b * h)) = 1} = 0 := by
  have ha := (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p).mul (analytic_affine_cosine z b)
  have hn : ∃ h, (p.eval h * Real.cos (2 * Real.pi * (z + b * h))) - 1 ≠ 0 := by
    simpa only [sub_ne_zero, not_forall] using polynomial_secant_obstruction p z b hb
  have hz := analytic_zeros_finite (ha.sub analyticOnNhd_const) hn hK
  simpa only [Pi.sub_apply, Pi.pow_apply, sub_eq_zero] using hz.measure_zero volume

lemma polynomial_reciprocal_affine_obstruction (p : Polynomial ℝ) (a b : ℝ) (hb : b ≠ 0) :
    ¬ ∀ h : ℝ, p.eval h * (a + b * h) = 1 := by
  intro he
  have h := he (-a / b)
  have hr : a + b * (-a / b) = 0 := by field_simp; ring
  rw [hr, mul_zero] at h
  norm_num at h

lemma cosine_zero_sine_nonzero {x : ℝ} (hx : Real.cos x = 0) : Real.sin x ≠ 0 := by
  have h := Real.cos_sq_add_sin_sq x
  rw [hx] at h
  intro hs
  rw [hs] at h
  norm_num at h

lemma cosine_root_spacing (a r : ℝ) (hr : r ≠ 0) (hle : |r| ≤ 1)
    (hroots : ∀ x : ℝ, Real.cos (2 * Real.pi * x) = 0 →
      Real.cos (2 * Real.pi * (a + r * x)) = 0) : |r| = 1 := by
  have h₀ := hroots (1 / 4) (by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two])
  have h₁ := hroots (3 / 4) (by
    rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])
  have hang : 2 * Real.pi * (a + r * (3 / 4)) =
      2 * Real.pi * (a + r * (1 / 4)) + Real.pi * r := by ring
  rw [hang, Real.cos_add, h₀, zero_mul, zero_sub] at h₁
  have hs : Real.sin (Real.pi * r) = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp h₁)).resolve_left (cosine_zero_sine_nonzero h₀)
  by_contra he
  have hlt : |r| < 1 := lt_of_le_of_ne hle he
  have hb := abs_lt.mp hlt
  have hz := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])).mp hs
  exact hr ((mul_eq_zero.mp hz).resolve_left Real.pi_ne_zero)

lemma cosine_roots_same_frequency (a r : ℝ) (hr : |r| = 1)
    (hroot : Real.cos (2 * Real.pi * (a + r * (1 / 4))) = 0) :
    (Real.cos (2 * Real.pi * a)) ^ 2 = 1 ∧
    ∀ x : ℝ, Real.cos (2 * Real.pi * (a + r * x)) =
      Real.cos (2 * Real.pi * a) * Real.cos (2 * Real.pi * x) := by
  have hor : r = 1 ∨ r = -1 := (abs_eq (by norm_num)).mp hr
  have hs : Real.sin (2 * Real.pi * a) = 0 := by
    rcases hor with hr | hr
    · rw [hr, show 2 * Real.pi * (a + 1 * (1 / 4)) =
        2 * Real.pi * a + Real.pi / 2 by ring, Real.cos_add_pi_div_two] at hroot
      exact neg_eq_zero.mp hroot
    · rw [hr, show 2 * Real.pi * (a + -1 * (1 / 4)) =
        2 * Real.pi * a - Real.pi / 2 by ring, Real.cos_sub_pi_div_two] at hroot
      exact hroot
  constructor
  · simpa only [hs, zero_pow (by decide : 2 ≠ 0), add_zero] using
      Real.cos_sq_add_sin_sq (2 * Real.pi * a)
  · intro x
    rcases hor with hr | hr
    · rw [hr, show 2 * Real.pi * (a + 1 * x) =
        2 * Real.pi * a + 2 * Real.pi * x by ring, Real.cos_add, hs]
      ring
    · rw [hr, show 2 * Real.pi * (a + -1 * x) =
        2 * Real.pi * a - 2 * Real.pi * x by ring, Real.cos_sub, hs]
      ring

lemma two_secants_polynomial_limit (p : Polynomial ℝ) (a r A B : ℝ)
    (hr : r ≠ 0) (hle : |r| ≤ 1) (hA : 0 < A) (hB : 0 < B)
    (hid : ∀ x : ℝ,
      p.eval x * Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * (a + r * x)) =
        A * Real.cos (2 * Real.pi * (a + r * x)) + B * Real.cos (2 * Real.pi * x)) :
    |r| = 1 ∧ A = B ∧
      ∀ x : ℝ, Real.cos (2 * Real.pi * (a + r * x)) = -Real.cos (2 * Real.pi * x) := by
  have hroots : ∀ x : ℝ, Real.cos (2 * Real.pi * x) = 0 →
      Real.cos (2 * Real.pi * (a + r * x)) = 0 := by
    intro x hx
    have h := hid x
    rw [hx] at h
    have hz : A * Real.cos (2 * Real.pi * (a + r * x)) = 0 := by nlinarith only [h]
    exact (mul_eq_zero.mp hz).resolve_left hA.ne'
  have hfreq := cosine_root_spacing a r hr hle hroots
  have hquarter : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  obtain ⟨hsq, hprop⟩ := cosine_roots_same_frequency a r hfreq (hroots _ hquarter)
  let c := Real.cos (2 * Real.pi * a)
  have hc₁ : HasDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * x)) (-2 * Real.pi) (1 / 4) := by
    convert! ((hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * Real.pi)).cos using 1
    dsimp only [id_eq]
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  have hc₂ : HasDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * (a + r * x)))
      (c * (-2 * Real.pi)) (1 / 4) := by
    convert! hc₁.const_mul c using 1
    exact funext hprop
  have hleft := ((p.hasDerivAt (1 / 4)).mul hc₁).mul hc₂
  have hright := (hc₂.const_mul A).add (hc₁.const_mul B)
  have heq := hleft.unique (hright.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => hid x)))
  simp only [Pi.mul_apply, hquarter, hroots _ hquarter, mul_zero, zero_mul, zero_add] at heq
  have hlin : A * c + B = 0 := by
    have hh : (A * c + B) * (-2 * Real.pi) = 0 := by nlinarith only [heq]
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hc : c = -1 := by
    change c ^ 2 = 1 at hsq
    have hs : c = 1 ∨ c = -1 := (sq_eq_one_iff).mp hsq
    rcases hs with hs | hs
    · rw [hs] at hlin
      linarith
    · exact hs
  refine ⟨hfreq, ?_, ?_⟩
  · rw [hc] at hlin
    linarith
  · intro x
    rw [hprop]
    change c * _ = _
    rw [hc, neg_one_mul]

noncomputable def oppositeLimitDifference (p : Polynomial ℝ) (A B C β z b : ℝ) (h : ℝ) : ℝ :=
  p.eval h * b ^ 2 * (Real.cos (2 * Real.pi * (z + b * h))) ^ 2 -
    (2 / b * (2 * A * h + B) * Real.cos (2 * Real.pi * (z + b * h)) -
      2 * Real.pi * (A * h ^ 2 + B * h + C) * Real.sin (2 * Real.pi * (z + b * h)) - 4 * β)

lemma oppositeLimitDifference_analytic (p : Polynomial ℝ) (A B C β z b : ℝ) :
    AnalyticOnNhd ℝ (oppositeLimitDifference p A B C β z b) univ := by
  have hc := analytic_affine_cosine z b
  have hs := analytic_affine_sine z b
  apply ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p).mul analyticOnNhd_const |>.mul (hc.pow 2)).sub
  apply (AnalyticOnNhd.mul analyticOnNhd_const
    ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const) |>.mul hc |>.sub ?_).sub
    analyticOnNhd_const
  exact (analyticOnNhd_const.mul
    (((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).add
      (analyticOnNhd_const.mul analyticOnNhd_id)).add analyticOnNhd_const)).mul hs

lemma opposite_limit_obstruction (p : Polynomial ℝ) (A B C β z b : ℝ) (hb : b ≠ 0)
    (hN : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ β ≠ 0) :
    ∃ h, oppositeLimitDifference p A B C β z b h ≠ 0 := by
  by_contra hn
  push Not at hn
  have hz := alternating_cosine_obstruction A B C β z b hb (fun x hx => by
    have he := hn x
    simp only [oppositeLimitDifference, hx, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_sub] at he
    linarith)
  rcases hN with hA | hB | hC | hβ
  · exact hA hz.1
  · exact hB hz.2.1
  · exact hC hz.2.2.1
  · exact hβ hz.2.2.2

theorem opposite_limit_equality_null (p : Polynomial ℝ) (A B C β z b : ℝ) (hb : b ≠ 0)
    (hN : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ β ≠ 0) {K : Set ℝ} (hK : IsCompact K) :
    volume {h ∈ K | oppositeLimitDifference p A B C β z b h = 0} = 0 :=
  (analytic_zeros_finite (oppositeLimitDifference_analytic p A B C β z b)
    (opposite_limit_obstruction p A B C β z b hb hN) hK).measure_zero volume

lemma polynomial_quartic_obstruction (p : Polynomial ℝ) (hp : p.natDegree ≤ 3) :
    ¬ ∀ x : ℝ, p.eval x = x ^ 4 := by
  intro he
  have hpoly : p = Polynomial.X ^ 4 := Polynomial.funext (by simpa using he)
  rw [hpoly] at hp
  norm_num at hp

lemma polynomial_quartic_equality_null (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    {K : Set ℝ} (hK : IsCompact K) : volume {h ∈ K | p.eval h = h ^ 4} = 0 := by
  have hn : ∃ x : ℝ, p.eval x - x ^ 4 ≠ 0 := by
    simpa only [sub_ne_zero, not_forall] using polynomial_quartic_obstruction p hp
  have hz := analytic_zeros_finite
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p).sub (analyticOnNhd_id.pow 4)) hn hK
  simpa only [Pi.sub_apply, Pi.pow_apply, sub_eq_zero] using hz.measure_zero volume

noncomputable def taylorPolynomialAtZero (f : ℝ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (iteratedDeriv i f 0 / (i.factorial : ℝ))

lemma taylorPolynomialAtZero_eval (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (taylorPolynomialAtZero f n).eval x =
      ∑ i ∈ Finset.range (n + 1), iteratedDeriv i f 0 / (i.factorial : ℝ) * x ^ i := by
  simp only [taylorPolynomialAtZero, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

lemma taylorPolynomialAtZero_degree (f : ℝ → ℝ) (n : ℕ) :
    (taylorPolynomialAtZero f n).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

lemma taylorPolynomialAtZero_eval_eq (f : ℝ → ℝ) (n : ℕ) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (h₀ : (0 : ℝ) ∈ s) (hf : AnalyticAt ℝ f 0) (x : ℝ) :
    (taylorPolynomialAtZero f n).eval x = taylorWithinEval f n s 0 x := by
  induction n with
  | zero => simp [taylorPolynomialAtZero, iteratedDeriv_zero]
  | succ n ih =>
    rw [taylorWithinEval_succ, ← ih, taylorPolynomialAtZero_eval,
      Finset.sum_range_succ, taylorPolynomialAtZero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hf.contDiffAt h₀]
    simp only [sub_zero, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma taylorPolynomialAtZero_eval_zero (f : ℝ → ℝ) (n : ℕ) :
    (taylorPolynomialAtZero f n).eval 0 = f 0 := by
  rw [taylorPolynomialAtZero_eval, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · simp

lemma analytic_taylor_remainder_bound {f : ℝ → ℝ} (n : ℕ)
    (hf : AnalyticOnNhd ℝ f (Icc (-1) 1)) {C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ x ∈ Icc (-1) 1, |iteratedDeriv (n + 1) f x| ≤ C)
    {x : ℝ} (hx : |x| ≤ 1) :
    |f x - (taylorPolynomialAtZero f n).eval x| ≤
      C * |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hzero : x = 0
  · subst x
    simp [taylorPolynomialAtZero_eval_zero]
  have hseg : uIcc (0 : ℝ) x ⊆ Icc (-1) 1 := by
    rw [uIcc]
    exact Icc_subset_Icc (le_min (by norm_num) (abs_le.mp hx).1)
      (max_le (by norm_num) (abs_le.mp hx).2)
  have han := hf.mono hseg
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
    (Ne.symm hzero) han.contDiffOn_of_completeSpace
  have hpol := taylorPolynomialAtZero_eval_eq f n (uniqueDiffOn_uIcc (Ne.symm hzero))
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 x) (hf 0 (by norm_num)) x
  rw [hpol, he, abs_div, abs_mul, abs_pow, sub_zero, Nat.abs_cast]
  gcongr
  exact hb y (hseg (⟨hy.1.le, hy.2.le⟩))

lemma analytic_liftedOrbit (k q₀ : ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (fun x => liftedOrbit k q₀ x n) univ := by
  induction n using Nat.twoStepInduction with
  | zero => exact analyticOnNhd_const
  | one => exact analyticOnNhd_id
  | more n h₀ h₁ =>
    intro x hx
    exact ((analyticAt_const.mul (h₁ x hx)).add
      (analyticAt_const.mul (Real.analyticAt_sin.comp
        (analyticAt_const.mul (h₁ x hx))))).sub (h₀ x hx)

lemma analytic_orbitCoefficient (k q₀ : ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (fun x => orbitCoefficient k q₀ x n) univ := by
  intro x hx
  exact analyticAt_const.add (analyticAt_const.mul (Real.analyticAt_cos.comp
    (analyticAt_const.mul (analytic_liftedOrbit k q₀ n x hx))))

lemma analytic_linearSolution {v : ℝ → ℕ → ℝ}
    (hv : ∀ n, AnalyticOnNhd ℝ (fun x => v x n) univ) (a b : ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (fun x => linearSolution (v x) a b n) univ := by
  induction n using Nat.twoStepInduction with
  | zero => exact analyticOnNhd_const
  | one => exact analyticOnNhd_const
  | more n h₀ h₁ => exact ((hv (n + 1)).mul h₁).sub h₀

lemma analytic_rescaledOrbit (k q₀ θ L : ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (fun x => rescaledOrbit k q₀ θ L x n) univ := by
  intro x _
  exact (analytic_liftedOrbit k q₀ n _ (mem_univ _)).comp
    (analyticAt_const.add (analyticAt_id.div_const))

lemma analyticAt_boundaryValue (k q₀ θ L ξ : ℝ) (j : ℕ)
    (ht : tSolution (orbitCoefficient k q₀ (θ + ξ / L)) j ≠ 0) :
    AnalyticAt ℝ (fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / L)) j) ξ := by
  have ha : AnalyticAt ℝ (fun x : ℝ => θ + x / L) ξ :=
    analyticAt_const.add (analyticAt_id.div_const)
  exact (((analytic_linearSolution (analytic_orbitCoefficient k q₀) 1 0 j _
    (mem_univ _)).comp ha).neg).div
      ((analytic_linearSolution (analytic_orbitCoefficient k q₀) 0 1 j _
        (mem_univ _)).comp ha) ht

lemma iteratedDeriv_rescaledOrbit (k q₀ θ L ξ : ℝ) (n p : ℕ) (hp : p ≤ 4) :
    iteratedDeriv (p + 1) (fun x => rescaledOrbit k q₀ θ L x n) ξ =
      rescaledTJet p k q₀ θ L ξ n := by
  induction p generalizing ξ with
  | zero => simpa only [Nat.zero_add, iteratedDeriv_one, rescaledTJet] using
      (hasDerivAt_rescaledOrbit k q₀ θ L ξ n).deriv
  | succ p ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv (p + 1) (fun x => rescaledOrbit k q₀ θ L x n) =
        (fun x => rescaledTJet p k q₀ θ L x n) := by
      funext x
      exact ih x (by omega)
    rw [he]
    exact (hasDerivAt_rescaledTJet k q₀ θ L ξ n p (by omega)).deriv

lemma GoodIndex.boundary_taylor_bound {k q₀ θ b : ℝ} {j : ℕ}
    (hg : GoodIndex (growthBase k) (orbitCoefficient k q₀ θ) b j) (hk : 0 ≤ k)
    (hc : HigherControl k) (hz : growthBase k ^ (-(47 / 100 : ℝ)) ≤ 1 / 2)
    (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    let L := |tSolution (orbitCoefficient k q₀ θ) j|
    let f := fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / L)) j
    L ^ 2 * |f ξ - (taylorPolynomialAtZero f 3).eval ξ| ≤
      inverseFourthMajorant (52 * derivativeMajorant) * growthBase k ^ (-(14 / 5 : ℝ)) *
        |ξ| ^ 4 / 24 := by
  dsimp only
  let L := |tSolution (orbitCoefficient k q₀ θ) j|
  let f := fun x => boundaryValue (orbitCoefficient k q₀ (θ + x / L)) j
  let C := inverseFourthMajorant (52 * derivativeMajorant) * growthBase k ^ (-(14 / 5 : ℝ))
  have hM : 1 < growthBase k := by have := growthBase_ge_four k hk; linarith
  have hL : 0 < L := abs_pos.mpr (hg.t_ne_zero hM)
  have hC : 0 ≤ C := by
    dsimp [C]
    apply mul_nonneg
    · unfold inverseFourthMajorant derivativeMajorant; positivity
    · positivity
  have han : AnalyticOnNhd ℝ f (Icc (-1) 1) := by
    intro x hx
    apply analyticAt_boundaryValue
    apply abs_pos.mp
    have hh := hg.varied_t_lower hk hc.1 x (abs_le.mpr hx)
    change 0 < L at hL
    linarith
  have hb : ∀ x ∈ Icc (-1) 1, |iteratedDeriv (3 + 1) f x| ≤ C / L ^ 2 := by
    intro x hx
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    have hh := hg.boundary_fourth_bound hk hc hz x (abs_le.mpr hx)
    change L ^ 2 * |iteratedDeriv 4 f x| ≤ C at hh
    nlinarith only [hh]
  have ht := analytic_taylor_remainder_bound 3 han (div_nonneg hC (sq_nonneg L)) hb hξ
  norm_num only [Nat.factorial, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at ht
  have hh := mul_le_mul_of_nonneg_left ht (sq_nonneg L)
  change L ^ 2 * |f ξ - (taylorPolynomialAtZero f 3).eval ξ| ≤ C * |ξ| ^ 4 / 24
  calc
    L ^ 2 * |f ξ - (taylorPolynomialAtZero f 3).eval ξ| ≤
        L ^ 2 * (C / L ^ 2 * |ξ| ^ 4 / 24) := hh
    _ = C * |ξ| ^ 4 / 24 := by field_simp [ne_of_gt hL]

end StandardMapEntropy

end OAI
