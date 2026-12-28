/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.Analysis
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace StandardMapEntropy

abbrev Circle := AddCircle (1 : ℝ)
abbrev Torus := Circle × Circle

lemma sine_periodic : Function.Periodic (fun x : ℝ => Real.sin (2 * Real.pi * x)) 1 := by
  intro x
  dsimp only
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
  exact Real.sin_add_two_pi _

noncomputable def sine (x : Circle) : ℝ := sine_periodic.lift x

noncomputable def standardMap (k : ℝ) (z : Torus) : Torus :=
  (z.1 + z.2 + (k * sine z.1 : ℝ), z.2 + (k * sine z.1 : ℝ))

noncomputable def area : Measure Torus :=
  (volume : Measure Circle).prod (volume : Measure Circle)

def FinitePartition (r : ℕ) := { p : Torus → Fin (r + 1) // Measurable p }

def blockAtom {r : ℕ} (f : Torus → Torus) (p : FinitePartition r)
    (n : ℕ) (w : Fin n → Fin (r + 1)) : Set Torus :=
  { z | ∀ i : Fin n, p.val (f^[i.val] z) = w i }

noncomputable def blockEntropy {r : ℕ} (μ : Measure Torus) (f : Torus → Torus)
    (p : FinitePartition r) (n : ℕ) : ℝ :=
  - ∑ w : Fin n → Fin (r + 1),
    (μ (blockAtom f p n w)).toReal * Real.log (μ (blockAtom f p n w)).toReal

noncomputable def partitionEntropy {r : ℕ} (μ : Measure Torus) (f : Torus → Torus)
    (p : FinitePartition r) : ℝ≥0∞ :=
  ⨅ n : ℕ, ENNReal.ofReal (blockEntropy μ f p (n + 1) / (n + 1 : ℝ))

noncomputable def metricEntropy (μ : Measure Torus) (f : Torus → Torus) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ p : FinitePartition r, partitionEntropy μ f p

def MainObligation : Prop :=
  ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ k : ℝ, k₀ ≤ k → 0 < metricEntropy area (standardMap k)

@[simp] lemma sine_coe (x : ℝ) : sine (x : Circle) = Real.sin (2 * Real.pi * x) :=
  sine_periodic.lift_coe x

lemma continuous_sine : Continuous sine := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
  change Continuous (fun x : ℝ => sine (x : Circle))
  simpa only [sine_coe, Function.comp_def, Pi.mul_apply, id_eq] using
    Real.continuous_sin.comp (continuous_const.mul continuous_id)

instance circleVolumeProbability : IsProbabilityMeasure (volume : Measure Circle) := by
  constructor
  rw [AddCircle.measure_univ]
  norm_num

instance areaProbability : IsProbabilityMeasure area := by
  unfold area
  infer_instance

noncomputable def kick (k : ℝ) (x : Circle) : Circle := (k * sine x : ℝ)

lemma continuous_kick (k : ℝ) : Continuous (kick k) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_sine)

lemma continuous_standardMap (k : ℝ) : Continuous (standardMap k) := by
  exact ((continuous_fst.add continuous_snd).add
    ((continuous_kick k).comp continuous_fst)).prodMk
      (continuous_snd.add ((continuous_kick k).comp continuous_fst))

theorem measurePreserving_standardMap (k : ℝ) : MeasurePreserving (standardMap k) area area := by
  unfold area
  have hkick : MeasurePreserving
      (fun z : Torus => (z.1, z.2 + kick k z.1))
        ((volume : Measure Circle).prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id (volume : Measure Circle)).skew_product
      (g := fun x y : Circle => y + kick k x) ?_ ?_
    · exact measurable_snd.add ((continuous_kick k).measurable.comp measurable_fst)
    · exact Filter.Eventually.of_forall (fun x => map_add_right_eq_self volume (kick k x))
  convert (measurePreserving_add_prod (volume : Measure Circle) volume).comp hkick using 1
  funext z
  simp only [Function.comp_apply, standardMap, kick]
  congr 1
  abel

noncomputable def inverseMap (k : ℝ) (z : Torus) : Torus :=
  (z.1 - z.2, z.2 - kick k (z.1 - z.2))

lemma standardMap_inverseMap (k : ℝ) (z : Torus) :
    standardMap k (inverseMap k z) = z := by
  apply Prod.ext <;> simp only [standardMap, inverseMap, kick]
  · abel
  · abel

lemma inverseMap_standardMap (k : ℝ) (z : Torus) :
    inverseMap k (standardMap k z) = z := by
  have hx : (standardMap k z).1 - (standardMap k z).2 = z.1 := by
    simp only [standardMap]
    abel
  apply Prod.ext
  · exact hx
  · change (standardMap k z).2 - kick k
      ((standardMap k z).1 - (standardMap k z).2) = z.2
    rw [hx]
    simp [standardMap, kick]

def recurrenceCoordinates (z : Torus) : Torus := (z.1, z.1 - z.2)

lemma recurrenceCoordinates_involutive : Function.Involutive recurrenceCoordinates := by
  intro z
  apply Prod.ext <;> simp [recurrenceCoordinates]

noncomputable def recurrenceMap (k : ℝ) (z : Torus) : Torus :=
  (2 • z.1 + kick k z.1 - z.2, z.1)

lemma standardMap_conjugacy (k : ℝ) (z : Torus) :
    recurrenceCoordinates (standardMap k z) =
      recurrenceMap k (recurrenceCoordinates z) := by
  apply Prod.ext <;> simp only [recurrenceCoordinates, recurrenceMap, standardMap, kick, two_smul]
  · abel
  · abel

noncomputable def phi (k x : ℝ) : ℝ := 2 * x + k * Real.sin (2 * Real.pi * x)

noncomputable def potential (k x : ℝ) : ℝ := 2 + (2 * Real.pi * k) * Real.cos (2 * Real.pi * x)

lemma hasDerivAt_phi (k x : ℝ) : HasDerivAt (phi k) (potential k x) x := by
  have hs : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
  have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  convert! hl.add (hs.const_mul k) using 1
  unfold potential
  ring

noncomputable def linearSolution (v : ℕ → ℝ) (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | n + 2 => v (n + 1) * linearSolution v a b (n + 1) - linearSolution v a b n

@[simp] lemma linearSolution_zero (v : ℕ → ℝ) (a b : ℝ) :
    linearSolution v a b 0 = a := rfl

@[simp] lemma linearSolution_one (v : ℕ → ℝ) (a b : ℝ) :
    linearSolution v a b 1 = b := rfl

lemma linearSolution_step (v : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    linearSolution v a b (n + 2) =
      v (n + 1) * linearSolution v a b (n + 1) - linearSolution v a b n := rfl

noncomputable def tSolution (v : ℕ → ℝ) : ℕ → ℝ := linearSolution v 0 1

noncomputable def sSolution (v : ℕ → ℝ) : ℕ → ℝ := linearSolution v 1 0

lemma linearSolution_decomposition (v : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    linearSolution v a b n = a * sSolution v n + b * tSolution v n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sSolution, tSolution]
  | one => simp [sSolution, tSolution]
  | more n h₀ h₁ =>
    rw [linearSolution_step, h₀, h₁]
    dsimp only [sSolution, tSolution] at *
    rw [linearSolution_step, linearSolution_step]
    ring

theorem solution_wronskian (v : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    linearSolution v a b n * tSolution v (n + 1) -
      linearSolution v a b (n + 1) * tSolution v n = a := by
  induction n with
  | zero => simp [tSolution]
  | succ n ih =>
    change linearSolution v a b (n + 1) * tSolution v (n + 2) -
      linearSolution v a b (n + 2) * tSolution v (n + 1) = a
    simp only [tSolution, linearSolution_step] at *
    nlinarith only [ih]

noncomputable def boundaryValue (v : ℕ → ℝ) (j : ℕ) : ℝ :=
  -sSolution v j / tSolution v j

lemma boundaryValue_vanishes (v : ℕ → ℝ) (j : ℕ) (hj : tSolution v j ≠ 0) :
    linearSolution v 1 (boundaryValue v j) j = 0 := by
  rw [linearSolution_decomposition]
  simp [boundaryValue, hj]

lemma boundaryValue_unique (v : ℕ → ℝ) (j : ℕ) (hj : tSolution v j ≠ 0)
    (b : ℝ) (hb : linearSolution v 1 b j = 0) : b = boundaryValue v j := by
  rw [linearSolution_decomposition] at hb
  apply (eq_div_iff hj).mpr
  linarith

lemma boundaryValue_increment (v : ℕ → ℝ) (j : ℕ)
    (hj : tSolution v j ≠ 0) (hj₁ : tSolution v (j + 1) ≠ 0) :
    boundaryValue v (j + 1) - boundaryValue v j =
      1 / (tSolution v j * tSolution v (j + 1)) := by
  have hw := solution_wronskian v 1 0 j
  change sSolution v j * tSolution v (j + 1) -
    sSolution v (j + 1) * tSolution v j = 1 at hw
  unfold boundaryValue
  field_simp
  nlinarith only [hw]

lemma initial_from_boundary (v : ℕ → ℝ) (j : ℕ)
    (hj : tSolution v j ≠ 0) (b : ℝ) :
    b = boundaryValue v j + linearSolution v 1 b j / tSolution v j := by
  rw [linearSolution_decomposition]
  unfold boundaryValue
  field_simp
  ring

theorem boundary_expansion_exact (v : ℕ → ℝ) (j : ℕ)
    (hj : tSolution v j ≠ 0) (hj₁ : tSolution v (j + 1) ≠ 0) (b : ℝ) :
    b = boundaryValue v j + 1 / (tSolution v j * tSolution v (j + 1)) +
      linearSolution v 1 b (j + 1) / tSolution v (j + 1) := by
  rw [← boundaryValue_increment v j hj hj₁]
  simpa only [add_sub_cancel] using initial_from_boundary v (j + 1) hj₁ b

lemma boundary_denominator (v : ℕ → ℝ) (n : ℕ)
    (hn : tSolution v (n + 1) ≠ 0) :
    tSolution v (n + 1) * tSolution v (n + 2) =
      (tSolution v (n + 1)) ^ 2 * (v (n + 1) - tSolution v n / tSolution v (n + 1)) := by
  change tSolution v (n + 1) *
    (v (n + 1) * tSolution v (n + 1) - tSolution v n) = _
  field_simp

noncomputable def liftedOrbit (k q₀ q₁ : ℝ) : ℕ → ℝ
  | 0 => q₀
  | 1 => q₁
  | n + 2 => phi k (liftedOrbit k q₀ q₁ (n + 1)) - liftedOrbit k q₀ q₁ n

@[simp] lemma liftedOrbit_zero (k q₀ q₁ : ℝ) : liftedOrbit k q₀ q₁ 0 = q₀ := rfl
@[simp] lemma liftedOrbit_one (k q₀ q₁ : ℝ) : liftedOrbit k q₀ q₁ 1 = q₁ := rfl
lemma liftedOrbit_step (k q₀ q₁ : ℝ) (n : ℕ) :
    liftedOrbit k q₀ q₁ (n + 2) =
      phi k (liftedOrbit k q₀ q₁ (n + 1)) - liftedOrbit k q₀ q₁ n := rfl

noncomputable def orbitCoefficient (k q₀ q₁ : ℝ) (n : ℕ) : ℝ :=
  potential k (liftedOrbit k q₀ q₁ n)

theorem hasDerivAt_liftedOrbit (k q₀ θ : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ => liftedOrbit k q₀ x n)
      (tSolution (orbitCoefficient k q₀ θ) n) θ := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [tSolution] using hasDerivAt_const θ q₀
  | one =>
    convert! hasDerivAt_id θ using 1
  | more n h₀ h₁ =>
    have h := ((hasDerivAt_phi k (liftedOrbit k q₀ θ (n + 1))).comp θ h₁).sub h₀
    convert! h using 1

lemma continuous_liftedOrbit (k q₀ : ℝ) (n : ℕ) :
    Continuous (fun x : ℝ => liftedOrbit k q₀ x n) := by
  exact continuous_iff_continuousAt.mpr (fun θ => (hasDerivAt_liftedOrbit k q₀ θ n).continuousAt)

theorem hasDerivAt_plusOrbit (k q₀ θ : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ => liftedOrbit k q₀ (phi k q₀ - x) n)
      (-tSolution (orbitCoefficient k q₀ (phi k q₀ - θ)) n) θ := by
  have h := (hasDerivAt_liftedOrbit k q₀ (phi k q₀ - θ) n).comp θ
    ((hasDerivAt_const θ (phi k q₀)).sub (hasDerivAt_id θ))
  convert! h using 1
  simp

noncomputable def dirichletSolution (v : ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  linearSolution v 1 (boundaryValue v j)

noncomputable def greenKernel (v : ℕ → ℝ) (j a b : ℕ) : ℝ :=
  tSolution v (min a b) * dirichletSolution v j (max a b)

lemma dirichletSolution_zero (v : ℕ → ℝ) (j : ℕ) :
    dirichletSolution v j 0 = 1 := rfl

lemma dirichletSolution_boundary (v : ℕ → ℝ) (j : ℕ) (hj : tSolution v j ≠ 0) :
    dirichletSolution v j j = 0 := boundaryValue_vanishes v j hj

lemma dirichletSolution_step (v : ℕ → ℝ) (j n : ℕ) :
    dirichletSolution v j (n + 2) =
      v (n + 1) * dirichletSolution v j (n + 1) - dirichletSolution v j n := rfl

lemma dirichletSolution_right (v : ℕ → ℝ) (n : ℕ) (hn : tSolution v (n + 1) ≠ 0) :
    dirichletSolution v (n + 1) n = 1 / tSolution v (n + 1) := by
  have h := solution_wronskian v 1 (boundaryValue v (n + 1)) n
  change dirichletSolution v (n + 1) n * tSolution v (n + 1) -
    dirichletSolution v (n + 1) (n + 1) * tSolution v n = 1 at h
  rw [dirichletSolution_boundary v _ hn, zero_mul, sub_zero] at h
  exact (eq_div_iff hn).mpr h

lemma greenKernel_symm (v : ℕ → ℝ) (j a b : ℕ) :
    greenKernel v j a b = greenKernel v j b a := by
  simp only [greenKernel, min_comm, max_comm]

lemma greenKernel_zero (v : ℕ → ℝ) (j b : ℕ) : greenKernel v j 0 b = 0 := by
  simp [greenKernel, tSolution]

lemma greenKernel_boundary (v : ℕ → ℝ) (j b : ℕ)
    (hj : tSolution v j ≠ 0) (hb : b ≤ j) : greenKernel v j j b = 0 := by
  simp only [greenKernel, max_eq_left hb, dirichletSolution_boundary v j hj, mul_zero]

theorem greenKernel_jump (v : ℕ → ℝ) (j a b : ℕ) :
    v (a + 1) * greenKernel v j (a + 1) b -
      greenKernel v j a b - greenKernel v j (a + 2) b =
      if a + 1 = b then 1 else 0 := by
  rcases lt_trichotomy (a + 1) b with hab | hab | hab
  · have ha : a ≤ b := by omega
    have ha₁ : a + 1 ≤ b := by omega
    have ha₂ : a + 2 ≤ b := by omega
    simp only [greenKernel, min_eq_left ha, max_eq_right ha,
      min_eq_left ha₁, max_eq_right ha₁, min_eq_left ha₂, max_eq_right ha₂,
      ite_eq_right (ne_of_lt hab)]
    change v (a + 1) * (tSolution v (a + 1) * dirichletSolution v j b) -
      tSolution v a * dirichletSolution v j b -
      (v (a + 1) * tSolution v (a + 1) - tSolution v a) * dirichletSolution v j b = 0
    ring
  · subst b
    rw [ite_eq_left rfl]
    have ha : a ≤ a + 1 := by omega
    have ha₂ : a + 1 ≤ a + 2 := by omega
    simp only [greenKernel, min_self, max_self, min_eq_left ha, max_eq_right ha,
      min_eq_right ha₂, max_eq_left ha₂]
    have hw := solution_wronskian v 1 (boundaryValue v j) (a + 1)
    change dirichletSolution v j (a + 1) *
      (v (a + 1) * tSolution v (a + 1) - tSolution v a) -
      dirichletSolution v j (a + 2) * tSolution v (a + 1) = 1 at hw
    nlinarith only [hw]
  · have ha : b ≤ a := by omega
    have ha₁ : b ≤ a + 1 := by omega
    have ha₂ : b ≤ a + 2 := by omega
    simp only [greenKernel, min_eq_right ha, max_eq_left ha,
      min_eq_right ha₁, max_eq_left ha₁, min_eq_right ha₂, max_eq_left ha₂,
      ite_eq_right (ne_of_gt hab), dirichletSolution_step]
    ring

lemma quadratic_alternating_four (A B C β c x d : ℝ)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (h₀ : c * (A * x ^ 2 + B * x + C) + 4 * β = 0)
    (h₁ : -c * (A * (x + d) ^ 2 + B * (x + d) + C) + 4 * β = 0)
    (h₂ : c * (A * (x + 2 * d) ^ 2 + B * (x + 2 * d) + C) + 4 * β = 0)
    (h₃ : -c * (A * (x + 3 * d) ^ 2 + B * (x + 3 * d) + C) + 4 * β = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ β = 0 := by
  have hβ : β = 0 := by
    linear_combination (h₀ + 3 * h₁ + 3 * h₂ + h₃) / 32
  have hp₀ : A * x ^ 2 + B * x + C = 0 := by
    simpa only [hβ, mul_zero, add_zero, mul_eq_zero, hc, false_or] using h₀
  have hp₁ : A * (x + d) ^ 2 + B * (x + d) + C = 0 := by
    simpa only [hβ, mul_zero, add_zero, mul_eq_zero, neg_ne_zero.mpr hc, false_or] using h₁
  have hp₂ : A * (x + 2 * d) ^ 2 + B * (x + 2 * d) + C = 0 := by
    simpa only [hβ, mul_zero, add_zero, mul_eq_zero, hc, false_or] using h₂
  have hAd : A * d ^ 2 = 0 := by
    linear_combination (hp₀ - 2 * hp₁ + hp₂) / 2
  have hA : A = 0 := (mul_eq_zero.mp hAd).resolve_right (pow_ne_zero _ hd)
  have hBd : B * d = 0 := by
    rw [hA] at hp₀ hp₁
    linear_combination hp₁ - hp₀
  have hB : B = 0 := (mul_eq_zero.mp hBd).resolve_right hd
  have hC : C = 0 := by simpa only [hA, hB, zero_mul, zero_add] using hp₀
  exact ⟨hA, hB, hC, hβ⟩

lemma affine_cosine_zeros (z b : ℝ) (hb : b ≠ 0) (n : ℕ) :
    Real.cos (2 * Real.pi * (z + b * ((1 / 4 - z) / b + (n : ℝ) * (1 / (2 * b))))) = 0 ∧
    Real.sin (2 * Real.pi * (z + b * ((1 / 4 - z) / b + (n : ℝ) * (1 / (2 * b))))) =
      (-1 : ℝ) ^ n := by
  have hangle : 2 * Real.pi * (z + b * ((1 / 4 - z) / b + (n : ℝ) * (1 / (2 * b)))) =
      Real.pi / 2 + (n : ℝ) * Real.pi := by
    field_simp
    ring
  rw [hangle, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  simp

theorem alternating_cosine_obstruction (A B C β z b : ℝ) (hb : b ≠ 0)
    (h : ∀ x : ℝ, Real.cos (2 * Real.pi * (z + b * x)) = 0 →
      2 * Real.pi * (A * x ^ 2 + B * x + C) *
        Real.sin (2 * Real.pi * (z + b * x)) + 4 * β = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ β = 0 := by
  let x : ℝ := (1 / 4 - z) / b
  let d : ℝ := 1 / (2 * b)
  have hnodes (n : ℕ) :
      2 * Real.pi * (A * (x + (n : ℝ) * d) ^ 2 + B * (x + (n : ℝ) * d) + C) *
        (-1 : ℝ) ^ n + 4 * β = 0 := by
    have hz := affine_cosine_zeros z b hb n
    have hn := h (x + (n : ℝ) * d) hz.1
    rw [hz.2] at hn
    exact hn
  have h₀ := hnodes 0
  have h₁ := hnodes 1
  have h₂ := hnodes 2
  have h₃ := hnodes 3
  norm_num at h₀ h₁ h₂ h₃
  apply quadratic_alternating_four A B C β (2 * Real.pi) x d
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hb))
  · exact h₀
  · nlinarith only [h₁]
  · exact h₂
  · nlinarith only [h₃]

end StandardMapEntropy

end OAI
