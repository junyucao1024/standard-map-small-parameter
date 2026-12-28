module

public import SmallParameterStandardMap.Statement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Tactic

@[expose] public section

/-!
# Definitions for the standard map and its return dynamics

The numbering R01–R29 identifies groups of intermediate results.
The torus, its area and the entropy function are defined in `SmallParameterStandardMap.Statement`.
The bridge lemmas in `SmallParameterStandardMap.Tower.R02` identify them by definitional
equality with the corresponding objects in `OAI.StandardMapEntropy`.
-/

namespace SmallParameterStandardMap

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Fundamental parameters and scales (`R01`, `R02`, `R03`, `R29`) -/

/-- Angular kick parameter `K(k) = 2π k`. -/
noncomputable def K (k : ℝ) : ℝ := 2 * Real.pi * k

/-- Saddle scale parameter `a(k) = ((2π k)³ / 8)^{1/2} = (π k)^{3/2}`. -/
noncomputable def aScale (k : ℝ) : ℝ := ((2 * Real.pi * k) ^ 3 / 8) ^ ((1 : ℝ) / 2)

/-- Frequency `ω = 2π / 3` of the one-third resonance. -/
noncomputable def ω : ℝ := 2 * Real.pi / 3

/-- Exponential exponent `B(k) = π² / (3 a(k))`. -/
noncomputable def BExp (k : ℝ) : ℝ := Real.pi ^ 2 / (3 * aScale k)

/-- Half-strip height `η(k) = π / (2 a(k))` (so `η(k) * ω = B(k)`). -/
noncomputable def ηScale (k : ℝ) : ℝ := Real.pi / (2 * aScale k)

/-- Canonical splitting scale `b(k) = 6 ω³ a(k)^{-2} exp(-π² / (3 a(k)))`. -/
noncomputable def bScale (k : ℝ) : ℝ :=
  6 * ω ^ 3 * (aScale k) ^ (-2 : ℤ) * Real.exp (-BExp k)

/-! ## 2. 2×2 matrix Euclidean operator norm, planar geometry, and radian lifts -/

/-- Euclidean operator norm of a real `2 × 2` matrix acting on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- Signed determinant `[u, v] = u₁ v₂ - u₂ v₁` on `ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Euclidean norm squared `u₁² + u₂²` on `ℝ × ℝ`. -/
def normSq2 (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- Euclidean norm `√(u₁² + u₂²)` on `ℝ × ℝ`. -/
noncomputable def norm2 (u : ℝ × ℝ) : ℝ := Real.sqrt (normSq2 u)

/-- Euclidean complement `D(y) = (y₂, -y₁) / |y|²` (so `det2 (D y) y = 1`). -/
noncomputable def eucComp (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2 / normSq2 y, -y.1 / normSq2 y)

/-- Right-angle rotation `e^⊥ = (-e₂, e₁)` satisfying `det2 e e^⊥ = |e|²`. -/
def rot90 (e : ℝ × ℝ) : ℝ × ℝ := (-e.2, e.1)

/-- Action of a `2 × 2` real matrix on `ℝ × ℝ`. -/
def matApp (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

/-- Physical complement `D_B(y) = B⁻¹ ((B y)₂, -(B y)₁) / |B y|²` satisfying
`B.det * det2 (frameComp B y) y = 1` for `y ≠ 0` and `B.det ≠ 0` (`R23`, `R27`). -/
noncomputable def frameComp (B : Matrix (Fin 2) (Fin 2) ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  matApp B⁻¹ (eucComp (matApp B y))

/-- The radian circle `ℝ / (2π ℤ)`. -/
abbrev RadianCircle := AddCircle (2 * Real.pi)

/-- Positivity of `2π` for Haar measure on `RadianCircle`. -/
instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The radian two-torus `(ℝ / (2π ℤ))²`. -/
abbrev RadianTorus := RadianCircle × RadianCircle

/-- Projection from `ℝ × ℝ` onto `RadianTorus = (ℝ / (2π ℤ))²`. -/
noncomputable def radianLiftProj (z : ℝ × ℝ) : RadianTorus :=
  ((z.1 : RadianCircle), (z.2 : RadianCircle))

/-- Projection from angular coordinates `(X, p) ∈ ℝ × ℝ` to turn coordinates `(x, y) ∈ (ℝ/ℤ)²`. -/
noncomputable def radianToTorus (z : ℝ × ℝ) : Torus :=
  (((z.1 / (2 * Real.pi) : ℝ) : Circle), ((z.2 / (2 * Real.pi) : ℝ) : Circle))

/-- `sin(q)` lifted to `ℝ / (2π ℤ)`. -/
noncomputable def sineRad (q : RadianCircle) : ℝ :=
  Real.sin_periodic.lift q

/-- `cos(q)` lifted to `ℝ / (2π ℤ)`. -/
noncomputable def cosRad (q : RadianCircle) : ℝ :=
  Real.cos_periodic.lift q

/-- Normalized Haar probability measure on `ℝ / (2π ℤ)`. -/
noncomputable def radianHaar : Measure RadianCircle :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure RadianCircle)

/-- Normalized Haar probability measure on `(ℝ / (2π ℤ))²`. -/
noncomputable def radianArea : Measure RadianTorus :=
  radianHaar.prod radianHaar

/-- Sign `±1` of a sheet label `i : Bool` (`true ↦ +1`, `false ↦ -1`). -/
def sheetSign (i : Bool) : ℝ := if i then 1 else -1

/-- Sheet-dependent kick coefficient `D_i` (`true ↦ D_plus`, `false ↦ D_minus`). -/
def sheetD (D_plus D_minus : ℝ) (i : Bool) : ℝ := if i then D_plus else D_minus

/-- Forward `n`-step cocycle product for a general map `R` and matrix cocycle `DR`. -/
noncomputable def cocycleProdGen {α : Type*} (R : α → α) (DR : α → Matrix (Fin 2) (Fin 2) ℝ)
    (z : α) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => DR (R^[n] z) * cocycleProdGen R DR z n

/-- Forward `n`-step cocycle product on `Torus`. -/
noncomputable def cocycleProd (R : Torus → Torus) (DR : Torus → Matrix (Fin 2) (Fin 2) ℝ)
    (z : Torus) : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
  cocycleProdGen R DR z

/-- Forward `n`-step matrix transfer along an orbit `orb : ℤ → α` starting at `i`. -/
noncomputable def forwardTransfer {α : Type*} (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → α) (i : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => M (orb (i + n)) * forwardTransfer M orb i n

/-- Two-sided derivative transfer `T_{ij}` along an invertible orbit `orb : ℤ → α`. -/
noncomputable def transferMat {α : Type*} (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → α) (i j : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i ≤ j then
    forwardTransfer M orb i (j - i).toNat
  else
    (forwardTransfer M orb j (i - j).toNat)⁻¹

lemma cosine_periodic : Function.Periodic (fun x : ℝ => Real.cos (2 * Real.pi * x)) 1 := by
  intro x
  dsimp only
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
  exact Real.cos_add_two_pi _

/-- `cos(2π x)` lifted to `ℝ/ℤ`. -/
noncomputable def cosine (x : Circle) : ℝ := cosine_periodic.lift x

/-- Standard map derivative matrix in `(x, y)` turn coordinates (determinant `1`). -/
noncomputable def standardDerivMat (k : ℝ) (z : Torus) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := 2 * Real.pi * k * cosine z.1
  !![1 + c, 1; c, 1]

/-- Real radian lift `F_k(X, p) = (X + p + K sin X, p + K sin X)` of `standardMap k` (`R01`, `R02`). -/
noncomputable def standardRadianLift (k : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let p' := z.2 + K k * Real.sin z.1
  (z.1 + p', p')

/-- Jacobian matrix of `standardRadianLift k` in `(X, p)` radian coordinates (determinant `1`). -/
noncomputable def standardRadianDeriv (k : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := K k * Real.cos z.1
  !![1 + c, 1; c, 1]

/-- Radian time-reversing involution `(X, p) ↦ (2π - X, p + K sin X)` centered at `X = π` (`R01`, `R02`). -/
noncomputable def radianReverser (k : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.pi - z.1, z.2 + K k * Real.sin z.1)

/-- Slow momentum profile `P_K(X) = ω - (K/6)(sin(X+ω) - sin(X-ω)) - (K/2) sin X` (`R02` Sec 1). -/
noncomputable def P_K (k X : ℝ) : ℝ :=
  ω - (K k / 6) * (Real.sin (X + ω) - Real.sin (X - ω)) - (K k / 2) * Real.sin X

/-- Limiting pendulum connection angle `Q_ε(ξ) = π + ε (4 arctan(e^ξ) - π) / 3` (`R01`, `R02` (1)). -/
noncomputable def Q_conn (eps ξ : ℝ) : ℝ :=
  Real.pi + eps * (4 * Real.arctan (Real.exp ξ) - Real.pi) / 3

/-- Limiting pendulum connection velocity `Y_ε(ξ) = Q_ε'(ξ) = (4 ε / 3) e^ξ / (1 + e^{2ξ})` (`R02` (1)). -/
noncomputable def Y_conn (eps ξ : ℝ) : ℝ :=
  eps * (4 / 3) * (Real.exp ξ / (1 + Real.exp (2 * ξ)))

/-- Normalized kick slopes `D_{i,k} = 2 d_i(k) / (3π b(k))`. -/
noncomputable def normSlope (d b : ℝ → ℝ) (k : ℝ) : ℝ :=
  2 * d k / (3 * Real.pi * b k)

/-! ## 3. Limiting skew-product system on `(-C, C) × Bool × (ℝ/2πℤ)²` (`R02`, `R28`, `R29`) -/

/-- State space of the limiting return system: `(s, i, q, p)`.
Here `s ∈ (-C, C)` is the invariant action, `i : Bool` is the sheet `±`,
and `(q, p) ∈ (ℝ/2πℤ)²` are the current and preceding radian phases. -/
abbrev LimitingState := ℝ × Bool × RadianCircle × RadianCircle

/-- Normalized product probability measure on `(-C, C) × Bool × (ℝ/2πℤ)²`:
uniform on `(-C, C)`, uniform on `{+, -}`, and independent Haar angles `(q, p)`. -/
noncomputable def limitingMeasure (C : ℝ) : Measure LimitingState :=
  ((ENNReal.ofReal (2 * C))⁻¹ • (volume.restrict (Ioo (-C) C))).prod <|
    ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod radianArea

/-- The limiting return map `(s, i, q, p) ↦ (s, i · sgn(s), 2q - p + 2π (D_i / |s|) sin q, q)`
(identity on the null slice `s = 0`). -/
noncomputable def limitingMap (D_plus D_minus : ℝ) (x : LimitingState) : LimitingState :=
  let s := x.1
  let i := x.2.1
  let q := x.2.2.1
  let p := x.2.2.2
  if s = 0 then x
  else
    let i' : Bool := if 0 < s then i else !i
    let q' : RadianCircle :=
      q + q - p + ((2 * Real.pi * (sheetD D_plus D_minus i / |s|) * sineRad q : ℝ) : RadianCircle)
    (s, i', q', q)

/-- Real/complex lifted one-step map of `limitingMap` at nonzero action `s ≠ 0` and sheet `i`
in `(q, p)` coordinates: `(q, p) ↦ (2q - p + 2π (D_i / |s|) sin q, q)`. -/
noncomputable def limitingComplexStep (D_plus D_minus s : ℝ) (i : Bool) (z : ℂ × ℂ) : ℂ × ℂ :=
  (2 * z.1 - z.2 + (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin z.1, z.1)

/-- Complex action of a real `2 × 2` matrix on `ℂ × ℂ`. -/
def matAppComplex (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((M 0 0 : ℂ) * z.1 + (M 0 1 : ℂ) * z.2, (M 1 0 : ℂ) * z.1 + (M 1 1 : ℂ) * z.2)

/-- Angle Jacobian matrix of `limitingMap` in `(q, p)` coordinates (determinant `1`). -/
noncomputable def limitingAngleDeriv (D_plus D_minus : ℝ) (x : LimitingState) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let s := x.1
  let i := x.2.1
  let q := x.2.2.1
  if s = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ)
  else !![2 + 2 * Real.pi * (sheetD D_plus D_minus i / |s|) * cosRad q, -1; 1, 0]

/-- Forward `n`-step angle derivative cocycle product along `limitingMap`. -/
noncomputable def limitingAngleDerivProd (D_plus D_minus : ℝ) (x : LimitingState) :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
  cocycleProdGen (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) x

/-- Phase-to-physical linear frame `B_s(dq, dp) = (dq, s(dq - dp)) / (2π)` (det `-s/(2π)²`). -/
noncomputable def actionFrame (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 * Real.pi)⁻¹, 0; s * (2 * Real.pi)⁻¹, -s * (2 * Real.pi)⁻¹]

/-- Time-reversal involution `J(dq, dp) = (-dp, -dq)` used on the right end (det `-1`). -/
def reversalFrame : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0]

/-- Centered one-step complex displacement of `limitingMap` in `(dq, dp)` coordinates around
`(q₀, p₀) ∈ ℝ × ℝ` at nonzero action `s` and sheet `i`, conjugated into physical `(dx, dw)`
coordinates by `actionFrame s` (`R02` Sec 7, `R18` L58–66). -/
noncomputable def limitingCenteredPhysicalStep (D_plus D_minus s : ℝ) (i : Bool)
    (q₀ p₀ : ℝ) (ζ : ℂ × ℂ) : ℂ × ℂ :=
  let B := actionFrame s
  let dq_dp := matAppComplex B⁻¹ ζ
  let base := limitingComplexStep D_plus D_minus s i ((q₀ : ℂ), (p₀ : ℂ))
  let shifted := limitingComplexStep D_plus D_minus s i ((q₀ : ℂ) + dq_dp.1, (p₀ : ℂ) + dq_dp.2)
  matAppComplex B (shifted.1 - base.1, shifted.2 - base.2)

/-- Mean top Lyapunov exponent `L_*(D_+, D_-, C)` of the limiting return system,
expressed as the subadditive infimum of normalized `n`-step log operator norm averages. -/
noncomputable def limitingMeanExponent (D_plus D_minus C : ℝ) : ℝ≥0∞ :=
  ⨅ n : ℕ, ENNReal.ofReal
    ((∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (n + 1)))
        ∂limitingMeasure C) / (n + 1 : ℝ))

/-! ## 4. Symmetric period-3 connections, first-return section, and `ReturnGeomFamily` (`R01`, `R02`) -/

/-- Geometric connection predicate (`R01`, `R02` eq. (1)) tying `(d_plus, d_minus, h_mult)`
directly to the actual period-3 hyperbolic saddle of `standardMap k` near `(0, 1/3)` and the
two radian-reverser-symmetric homoclinic connections with `X_0 = π` and stable-minus-unstable
slopes `d_plus k`, `d_minus k`. -/
def IsSymmetricConnectionData (d_plus d_minus h_mult : ℝ → ℝ) : Prop :=
  (∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < h_mult k) ∧
  Tendsto (fun k => h_mult k / (3 * aScale k)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
  ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (∃ p0 : Torus,
        dist p0 (0, ((1 / 3 : ℝ) : Circle)) ≤ err k ∧
        (standardMap k)^[3] p0 = p0 ∧
        (cocycleProd (standardMap k) (standardDerivMat k) p0 3).trace =
          Real.exp (h_mult k) + Real.exp (-h_mult k) ∧
        ∀ i : Bool,
          let eps := sheetSign i
          let d_i := if i then d_plus k else d_minus k
          ∃ orb : ℤ → ℝ × ℝ,
            (∀ n : ℤ, orb (n + 1) = standardRadianLift k (orb n)) ∧
            (orb 0).1 = Real.pi ∧
            (∀ n : ℤ, orb (-n) = radianReverser k (orb n)) ∧
            (∀ n : ℤ,
              |(orb n).1 - ((n : ℝ) * ω + Q_conn eps (aScale k * (n : ℝ)))| ≤ err k ∧
              |((orb n).2 - P_K k (orb n).1) / aScale k - Y_conn eps (aScale k * (n : ℝ))| ≤ err k) ∧
            (∃ r_plus r_minus : Fin 3,
              Tendsto (fun m : ℕ => radianToTorus (orb (3 * (m : ℤ)))) atTop
                (𝓝 ((standardMap k)^[r_plus.val] p0)) ∧
              Tendsto (fun m : ℕ => radianToTorus (orb (-(3 * (m : ℤ))))) atTop
                (𝓝 ((standardMap k)^[r_minus.val] p0))) ∧
            ∃ v_pos v_neg : ℤ → ℝ × ℝ,
              (∀ n : ℤ, v_pos (n + 1) = matApp (standardRadianDeriv k (orb n)) (v_pos n)) ∧
              (∀ n : ℤ, v_neg (n + 1) = matApp (standardRadianDeriv k (orb n)) (v_neg n)) ∧
              (v_pos 0).1 ≠ 0 ∧ (v_neg 0).1 ≠ 0 ∧
              Tendsto (fun n : ℕ => norm2 (v_pos (n : ℤ))) atTop (𝓝 0) ∧
              Tendsto (fun n : ℕ => norm2 (v_neg (-(n : ℤ)))) atTop (𝓝 0) ∧
              d_i = (v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1)

/-- First-return section datum at parameter `k` carrying the genuine two-sheet
first return map, flat `(x, w)` section chart coordinates, area law, return time,
derivative cocycle, and its normalized mean top Lyapunov exponent `L_k`. -/
structure ReturnSection (k : ℝ) where
  carrier : Set Torus
  measurable_carrier : MeasurableSet carrier
  area_pos : 0 < SmallParameterStandardMap.area carrier
  returnTime : Torus → ℕ
  measurable_returnTime : Measurable returnTime
  isFirstReturn :
    ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict carrier),
      0 < returnTime z ∧
      (standardMap k)^[returnTime z] z ∈ carrier ∧
      ∀ j : ℕ, 0 < j → j < returnTime z → (standardMap k)^[j] z ∉ carrier
  sheet : Torus → Bool
  measurable_sheet : Measurable sheet
  phase : Torus → Circle
  measurable_phase : Measurable phase
  energy : Torus → ℝ
  measurable_energy : Measurable energy
  returnDeriv : Torus → Matrix (Fin 2) (Fin 2) ℝ
  measurable_returnDeriv : Measurable returnDeriv
  det_returnDeriv : ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict carrier), (returnDeriv z).det = 1
  chartFrame : Torus → Matrix (Fin 2) (Fin 2) ℝ
  measurable_chartFrame : Measurable chartFrame
  chartFrame_det_ne_zero : ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict carrier), (chartFrame z).det ≠ 0
  chartFrame_intertwines :
    ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict carrier),
      let Rz := (standardMap k)^[returnTime z] z
      returnDeriv z * chartFrame z =
        chartFrame Rz * cocycleProd (standardMap k) (standardDerivMat k) z (returnTime z)
  chartFrame_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict carrier),
      eucOpNorm (chartFrame z) ≤ Real.exp M ∧ eucOpNorm (chartFrame z)⁻¹ ≤ Real.exp M
  stepBound : Torus → ℝ
  measurable_stepBound : Measurable stepBound
  meanExponent : ℝ≥0∞
  meanExponent_eq :
    meanExponent =
      ⨅ n : ℕ, ENNReal.ofReal
        ((∫ z in carrier,
            Real.log (eucOpNorm (cocycleProd (fun w => (standardMap k)^[returnTime w] w)
              returnDeriv z (n + 1)))
          ∂SmallParameterStandardMap.area) /
        ((SmallParameterStandardMap.area carrier).toReal * (n + 1 : ℝ)))

/-- Normalized section probability measure `μ_k = m|_{A_k} / m(A_k)`. -/
noncomputable def ReturnSection.prob {k : ℝ} (S : ReturnSection k) : Measure Torus :=
  (SmallParameterStandardMap.area S.carrier)⁻¹ • (SmallParameterStandardMap.area.restrict S.carrier)

/-- The genuine first-return map `R_k(z) = f_k^{τ(z)}(z)`. -/
noncomputable def ReturnSection.returnMap {k : ℝ} (S : ReturnSection k) (z : Torus) : Torus :=
  (standardMap k)^[S.returnTime z] z

/-- Action coordinate `s = h · w` on a return section. -/
def ReturnSection.action {k : ℝ} (S : ReturnSection k) (h : ℝ) (z : Torus) : ℝ :=
  h * S.energy z

/-- The splitting hypothesis `(2)` of `R02` (`5babc2444e33150a`) along small `k > 0`,
coupled to the actual period-3 saddle and symmetric homoclinic connections (`R02` (1)). -/
structure SplittingHypothesis (d_plus d_minus h_mult b : ℝ → ℝ) : Prop where
  conn_data : IsSymmetricConnectionData d_plus d_minus h_mult
  pos_h : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < h_mult k
  h_asymp : Tendsto (fun k => h_mult k / (3 * aScale k)) (𝓝[>] (0 : ℝ)) (𝓝 1)
  pos_b : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < b k
  beta_pos : ∃ β : ℝ, 0 < β ∧ β < 2 * Real.pi ^ 2 ∧
    ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k
  bounds : ∃ c_star D_star : ℝ, 0 < c_star ∧ c_star ≤ D_star ∧
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let Dp := normSlope d_plus b k
      let Dn := normSlope d_minus b k
      c_star ≤ max |Dp| |Dn| ∧ max |Dp| |Dn| ≤ D_star

/-- Full geometric and analytic package delivered by `ReturnGeom/` (`R02` Sec 2–7) for a fixed
sufficiently large section size `C` and geometric parameters `(d_+, d_-, h, b)`. -/
structure ReturnGeomFamily (d_plus d_minus h_mult b : ℝ → ℝ) (C : ℝ) where
  sec : (k : ℝ) → ReturnSection k
  /-- Real section lift `phaseLift k z ∈ [0, 1)` of `(sec k).phase z` and logarithmic delay
  `delay k i w` (`P_{ij}(w)` with `j = i · sgn(w)`). -/
  phaseLift : ℝ → Torus → ℝ
  measurable_phaseLift : ∀ k, Measurable (phaseLift k)
  phaseLift_coe : ∀ k z, ((phaseLift k z : ℝ) : Circle) = (sec k).phase z
  phaseLift_mem : ∀ k z, phaseLift k z ∈ Ico (0 : ℝ) 1
  delay : ℝ → Bool → ℝ → ℝ
  measurable_delay : ∀ k i, Measurable (delay k i)
  /-- Holomorphic lifted one-step section map `sectionLiftStep k i (x, w)` (`= (T ∘ W)_i(x, w)`)
  whose centered complex germs at `(phaseLift k z, (sec k).energy z)` give `analytic_germs`. -/
  sectionLiftStep : ℝ → Bool → ℂ × ℂ → ℂ × ℂ
  /-- Full-measure two-sided `returnMap`-invariant regular domain `goodCarrier k ⊆ (sec k).carrier`
  off seams and zero-energy exceptions, with measurable inverse `returnInv k` (`R15` L147, `R18` L48–56). -/
  goodCarrier : ℝ → Set Torus
  measurable_goodCarrier : ∀ k, MeasurableSet (goodCarrier k)
  goodCarrier_subset : ∀ k, goodCarrier k ⊆ (sec k).carrier
  returnInv : ℝ → Torus → Torus
  measurable_returnInv : ∀ k, Measurable (returnInv k)
  /-- Disjoint two-sheet flat `(x, w)` chart embeddings with exact constant physical area
  element `(a h b / (4π²)) dx dw`, inner/outer trapping `|w| < C/h ± M₀`, and invariance of `prob`. -/
  flat_chart :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      MeasurePreserving (sec k).returnMap (sec k).prob (sec k).prob ∧
      ∃ emb : Bool → ℝ × ℝ → Torus,
        (∀ i, Measurable (emb i)) ∧
        (∀ i x w, emb i (x + 1, w) = emb i (x, w)) ∧
        Set.InjOn (fun p : Bool × ℝ × ℝ => emb p.1 p.2)
          { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2.2| < 2 * C / h_mult k } ∧
        (∀ z ∈ goodCarrier k,
          |(sec k).energy z| < C / h_mult k + M₀ ∧
          emb ((sec k).sheet z) (phaseLift k z, (sec k).energy z) = z) ∧
        (∀ᵐ z ∂(SmallParameterStandardMap.area.restrict (sec k).carrier),
          |(sec k).energy z| < C / h_mult k + M₀ ∧
          emb ((sec k).sheet z) (phaseLift k z, (sec k).energy z) = z) ∧
        (∀ i : Bool,
          ∀ᵐ p ∂(volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀))),
            emb i p ∈ (sec k).carrier ∧
            (sec k).sheet (emb i p) = i ∧
            phaseLift k (emb i p) = p.1 ∧
            (sec k).energy (emb i p) = p.2) ∧
        (∀ (E : Set Torus), MeasurableSet E → E ⊆ (sec k).carrier → ∀ i : Bool,
          SmallParameterStandardMap.area (E ∩ { z | (sec k).sheet z = i }) =
            ENNReal.ofReal (aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) *
              volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧
                |p.2| < C / h_mult k + M₀ ∧ emb i p ∈ E })
  area_law :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      |((SmallParameterStandardMap.area (sec k).carrier).toReal /
          (aScale k * h_mult k * b k / (4 * Real.pi ^ 2))) - 4 * C / h_mult k| ≤ M
  energy_trap :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ᵐ z ∂((sec k).prob), |(sec k).energy z| < C / h_mult k + M
  /-- Exact `R02` step bound `B = C₁ (1 + |s|⁻¹ + |s'|⁻¹)` (`C₁ ≥ 2`, `s ≠ 0`, `s' ≠ 0` a.e.)
  with uniform exponential log tail `μ(log B > t) ≤ C₂ e^{-t}`. -/
  stepBound_tail :
    ∃ C₁ C₂ : ℝ, 2 ≤ C₁ ∧ 0 < C₂ ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (∀ z ∈ goodCarrier k,
        let s := (sec k).action (h_mult k) z
        let s' := (sec k).action (h_mult k) ((sec k).returnMap z)
        s ≠ 0 ∧ s' ≠ 0 ∧
        (sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹)) ∧
      (∀ᵐ z ∂((sec k).prob),
        let s := (sec k).action (h_mult k) z
        let s' := (sec k).action (h_mult k) ((sec k).returnMap z)
        s ≠ 0 ∧ s' ≠ 0 ∧
        (sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹)) ∧
      ∀ t : ℝ, 0 ≤ t →
        ((sec k).prob { z | t < Real.log ((sec k).stepBound z) }).toReal ≤ C₂ * Real.exp (-t)
  /-- Holomorphic kick-delay decomposition `R = T ∘ W`, enlarged real cylinder 1-periodicity and
  injectivity modulo `ℤ`, and forward/inverse complex germs of radius `1 / stepBound z` and
  derivative bound `stepBound z` on the invariant full-measure set `goodCarrier k`
  (`R02` Sec 4–5, `R15` L147, `R18` Sec 1). -/
  analytic_germs :
    ∃ (c_delay : ℝ → Bool → Bool → ℝ) (c_exp M_del : ℝ),
      0 < c_exp ∧ 0 ≤ M_del ∧
      (∀ᶠ k in 𝓝[>] (0 : ℝ),
        (∀ i j : Bool, c_delay k i j = c_delay k j i) ∧
        (∀ i : Bool, ∀ w : ℝ, w ≠ 0 → |h_mult k * w| < 2 * C →
          let j : Bool := if 0 < w then i else !i
          |delay k i w - (c_delay k i j + (h_mult k)⁻¹ * Real.log |w|)| ≤
            M_del * Real.exp (-c_exp / h_mult k)) ∧
        -- Enlarged real cylinder `|h_mult k * w| < (3/2) * C` real-valuedness, 1-periodicity,
        -- and injectivity modulo `ℤ` off zero post-kick energy (`R15` L147, `R18` L50)
        (∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
          (sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
          ((sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
            (sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
            sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
              ((sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
               (sectionLiftStep k i ((x : ℂ), (w : ℂ))).2))) ∧
        (∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
          |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
          let out₁ := sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
          let out₂ := sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
          out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
          let sh₁ : Bool := if 0 < out₁.2.re then i₁ else !i₁
          let sh₂ : Bool := if 0 < out₂.2.re then i₂ else !i₂
          sh₁ = sh₂ → out₁.2.re = out₂.2.re →
          (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
          i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂) ∧
        (sec k).prob (goodCarrier k) = 1 ∧
        ∀ z ∈ goodCarrier k,
          (sec k).returnMap z ∈ goodCarrier k ∧
          returnInv k z ∈ goodCarrier k ∧
          returnInv k ((sec k).returnMap z) = z ∧
          (sec k).returnMap (returnInv k z) = z ∧
          ((sec k).returnDeriv z).det = 1 ∧
          (sec k).action (h_mult k) z ≠ 0 ∧
          let Bz := (sec k).stepBound z
          let r := Bz⁻¹
          let r2 := (2 * Bz ^ 2)⁻¹
          let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
          let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 }
          let x₀ : ℝ := phaseLift k z
          let w₀ : ℝ := (sec k).energy z
          let sh₀ : Bool := (sec k).sheet z
          2 ≤ Bz ∧
          0 < ((sec k).energy ((sec k).returnMap z)) ^ 2 ∧
          (∃ m_step : ℤ,
            sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ)) =
              (((phaseLift k ((sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
               (((sec k).energy ((sec k).returnMap z) : ℝ) : ℂ))) ∧
          (∀ z' ∈ goodCarrier k,
            (sec k).sheet z' = sh₀ →
            0 < (sec k).energy ((sec k).returnMap z') * (sec k).energy ((sec k).returnMap z) →
            ∀ m₀ : ℤ,
              let du : ℝ := phaseLift k z' + (m₀ : ℝ) - x₀
              let dv : ℝ := (sec k).energy z' - w₀
              du ^ 2 + dv ^ 2 < r ^ 2 →
              (sec k).sheet ((sec k).returnMap z') = (sec k).sheet ((sec k).returnMap z) ∧
              ∃ m₁ : ℤ,
                sectionLiftStep k sh₀ (((x₀ + du : ℝ) : ℂ), ((w₀ + dv : ℝ) : ℂ)) =
                  (((phaseLift k ((sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
                   (((sec k).energy ((sec k).returnMap z') : ℝ) : ℂ))) ∧
          ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
            DifferentiableOn ℂ germFwd U_r ∧
            DifferentiableOn ℂ germInv U_r ∧
            (∀ ζ ∈ U_r,
              let base := sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ))
              let shifted := sectionLiftStep k sh₀ ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
              germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
            germFwd (0, 0) = (0, 0) ∧
            germInv (0, 0) = (0, 0) ∧
            (∀ ζ ∈ U_r2,
              germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
              germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
            (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
              (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
              (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0) ∧
            (∀ ζ ∈ U_r, ‖fderiv ℂ germFwd ζ‖ ≤ Bz ∧ ‖fderiv ℂ germInv ζ‖ ≤ Bz) ∧
            (∀ u v : ℝ,
              let w := matApp ((sec k).returnDeriv z) (u, v)
              fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
            (∀ u v : ℝ,
              let w := matApp ((sec k).returnDeriv z)⁻¹ (u, v)
              fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))))
  returnTime_asymp :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ᵐ z ∂((sec k).prob),
        let s' := (sec k).action (h_mult k) ((sec k).returnMap z)
        |((sec k).returnTime z : ℝ) -
          (3 / h_mult k) * (Real.log (h_mult k / b k) - Real.log |s'|)| ≤ M / h_mult k ∧
        1 + Real.log (eucOpNorm ((sec k).returnDeriv z)) ≤ M * (1 + max 0 (Real.log |s'|⁻¹))
  hasReversingInvolution :
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∃ J : Torus → Torus, Measurable J ∧
        MeasurePreserving J (sec k).prob (sec k).prob ∧
        (∀ᵐ z ∂((sec k).prob),
          J (J z) = z ∧ (sec k).returnMap (J ((sec k).returnMap z)) = J z)
  /-- Finite-window convergence of normalized log-norm integrals in the limiting section frame
  `actionFrame x.1` (`R02` L75–76 & L110). -/
  finiteWindow_converges :
    ∀ (ks : ℕ → ℝ) (D_plus D_minus : ℝ),
      (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
      Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
      Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
      ∀ m : ℕ,
        Tendsto
          (fun n =>
            (∫ z in (sec (ks n)).carrier,
                Real.log (eucOpNorm (cocycleProd (sec (ks n)).returnMap
                  (sec (ks n)).returnDeriv z (m + 1)))
              ∂SmallParameterStandardMap.area) /
            ((SmallParameterStandardMap.area (sec (ks n)).carrier).toReal * (m + 1 : ℝ)))
          atTop
          (𝓝 ((∫ x,
                Real.log (eucOpNorm (actionFrame x.1 *
                  limitingAngleDerivProd D_plus D_minus x (m + 1) * (actionFrame x.1)⁻¹))
              ∂limitingMeasure C) / (m + 1 : ℝ)))
  /-- Stationary finite-window weak convergence of fast coordinates `(s, sheet, q, p)` to the
  limiting skew-product system and uniform compact-ball centered germ convergence in `actionFrame s`
  (`R02` Sec 7, `R18` Sec 1). -/
  stationary_window_limit :
    ∀ (ks : ℕ → ℝ) (D_plus D_minus : ℝ),
      (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
      Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
      Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
      ∀ (m : ℕ) (φ : (Fin (m + 1) → LimitingState) → ℝ),
        Continuous φ → (∃ B_φ : ℝ, ∀ w, |φ w| ≤ B_φ) →
        let fastLift (k : ℝ) (z : Torus) : LimitingState :=
          let s := (sec k).action (h_mult k) z
          let i := (sec k).sheet z
          let q_real := 2 * Real.pi * (phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
          let p_real := q_real - 2 * Real.pi * delay k i ((sec k).energy z)
          (s, i, (q_real : RadianCircle), (p_real : RadianCircle))
        Tendsto
          (fun n => ∫ z, φ (fun r => fastLift (ks n) (((sec (ks n)).returnMap)^[r.val] z))
            ∂(sec (ks n)).prob)
          atTop
          (𝓝 (∫ x, φ (fun r => ((limitingMap D_plus D_minus)^[r.val] x)) ∂limitingMeasure C))
  /-- Uniform compact-ball centered holomorphic step convergence in frame `actionFrame s₀` and
  two-sided one-step fast-coordinate propagation at any converging sequence of section records with
  nonzero limiting action `s₀` (`|s₀| ≤ C`) (`R18` L58–66, `R22` item 2 / L99). -/
  centered_germ_limit :
    ∀ (ks : ℕ → ℝ) (D_plus D_minus : ℝ),
      (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
      Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
      Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
      ∀ (zs : ℕ → Torus) (s₀ q₀ p₀ : ℝ) (i₀ : Bool),
        s₀ ≠ 0 → |s₀| ≤ C →
        (∀ n, (sec (ks n)).sheet (zs n) = i₀) →
        Tendsto (fun n => (sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀) →
        Tendsto (fun n =>
          let s := (sec (ks n)).action (h_mult (ks n)) (zs n)
          ((2 * Real.pi * (phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) :
            RadianCircle)) atTop (𝓝 (q₀ : RadianCircle)) →
        Tendsto (fun n =>
          let s := (sec (ks n)).action (h_mult (ks n)) (zs n)
          let q_r := 2 * Real.pi * (phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0)
          ((q_r - 2 * Real.pi * delay (ks n) i₀ ((sec (ks n)).energy (zs n)) : ℝ) :
            RadianCircle)) atTop (𝓝 (p₀ : RadianCircle)) →
        (∀ R : ℝ, 0 < R →
          TendstoUniformlyOn
            (fun n (ζ : ℂ × ℂ) =>
              let k := ks n
              let x₀ : ℂ := (phaseLift k (zs n) : ℂ)
              let w₀ : ℂ := ((sec k).energy (zs n) : ℂ)
              let base := sectionLiftStep k i₀ (x₀, w₀)
              let shifted := sectionLiftStep k i₀ (x₀ + ζ.1, w₀ + ζ.2)
              (shifted.1 - base.1, shifted.2 - base.2))
            (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀)
            atTop (Metric.closedBall ((0 : ℂ), (0 : ℂ)) R)) ∧
        ((∀ n, zs n ∈ goodCarrier (ks n)) →
          let i_step : Bool := if 0 < s₀ then i₀ else !i₀
          let q_next : ℝ :=
            2 * q₀ - p₀ + 2 * Real.pi * (sheetD D_plus D_minus i₀ / |s₀|) * Real.sin q₀
          let p_prev : ℝ :=
            2 * p₀ - q₀ + 2 * Real.pi * (sheetD D_plus D_minus i_step / |s₀|) * Real.sin p₀
          (∀ᶠ n in atTop, (sec (ks n)).sheet ((sec (ks n)).returnMap (zs n)) = i_step) ∧
          Tendsto (fun n => (sec (ks n)).action (h_mult (ks n)) ((sec (ks n)).returnMap (zs n)))
            atTop (𝓝 s₀) ∧
          Tendsto (fun n =>
            let z₁ := (sec (ks n)).returnMap (zs n)
            let s₁ := (sec (ks n)).action (h_mult (ks n)) z₁
            ((2 * Real.pi * (phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0) : ℝ) :
              RadianCircle)) atTop (𝓝 (q_next : RadianCircle)) ∧
          Tendsto (fun n =>
            let z₁ := (sec (ks n)).returnMap (zs n)
            let s₁ := (sec (ks n)).action (h_mult (ks n)) z₁
            let q₁ := 2 * Real.pi * (phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0)
            ((q₁ - 2 * Real.pi * delay (ks n) ((sec (ks n)).sheet z₁) ((sec (ks n)).energy z₁) :
              ℝ) : RadianCircle)) atTop (𝓝 (q₀ : RadianCircle)) ∧
          (∀ᶠ n in atTop, (sec (ks n)).sheet (returnInv (ks n) (zs n)) = i_step) ∧
          Tendsto (fun n => (sec (ks n)).action (h_mult (ks n)) (returnInv (ks n) (zs n)))
            atTop (𝓝 s₀) ∧
          Tendsto (fun n =>
            let z₁ := returnInv (ks n) (zs n)
            let s₁ := (sec (ks n)).action (h_mult (ks n)) z₁
            ((2 * Real.pi * (phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0) : ℝ) :
              RadianCircle)) atTop (𝓝 (p₀ : RadianCircle)) ∧
          Tendsto (fun n =>
            let z₁ := returnInv (ks n) (zs n)
            let s₁ := (sec (ks n)).action (h_mult (ks n)) z₁
            let q₁ := 2 * Real.pi * (phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0)
            ((q₁ - 2 * Real.pi * delay (ks n) ((sec (ks n)).sheet z₁) ((sec (ks n)).energy z₁) :
              ℝ) : RadianCircle)) atTop (𝓝 (p_prev : RadianCircle)))
  /-- Unit complex Jacobian determinant of centered `sectionLiftStep` on `U_r` and large-ball
  holomorphy with unit determinant along converging sequences (`R02` Sec 4–5 & 7, `R22` L99–115). -/
  sectionLiftStep_holo_det_one :
    (∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ z ∈ goodCarrier k,
        let Bz := (sec k).stepBound z
        let r := Bz⁻¹
        let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
        let x₀ : ℂ := (phaseLift k z : ℂ)
        let w₀ : ℂ := ((sec k).energy z : ℂ)
        let sh₀ : Bool := (sec k).sheet z
        let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
          let base := sectionLiftStep k sh₀ (x₀, w₀)
          let shifted := sectionLiftStep k sh₀ (x₀ + ζ.1, w₀ + ζ.2)
          (shifted.1 - base.1, shifted.2 - base.2)
        ∀ ζ ∈ U_r,
          let d1 := fderiv ℂ g ζ (1, 0)
          let d2 := fderiv ℂ g ζ (0, 1)
          d1.1 * d2.2 - d2.1 * d1.2 = 1) ∧
    (∀ (ks : ℕ → ℝ) (D_plus D_minus : ℝ),
      (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
      Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
      Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
      ∀ (zs : ℕ → Torus) (s₀ q₀ p₀ : ℝ) (i₀ : Bool),
        s₀ ≠ 0 → |s₀| ≤ C →
        (∀ n, (sec (ks n)).sheet (zs n) = i₀) →
        Tendsto (fun n => (sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀) →
        Tendsto (fun n =>
          let s := (sec (ks n)).action (h_mult (ks n)) (zs n)
          ((2 * Real.pi * (phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) :
            RadianCircle)) atTop (𝓝 (q₀ : RadianCircle)) →
        Tendsto (fun n =>
          let s := (sec (ks n)).action (h_mult (ks n)) (zs n)
          let q_r := 2 * Real.pi * (phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0)
          ((q_r - 2 * Real.pi * delay (ks n) i₀ ((sec (ks n)).energy (zs n)) : ℝ) :
            RadianCircle)) atTop (𝓝 (p₀ : RadianCircle)) →
        ∀ R : ℝ, 0 < R →
          ∀ᶠ n in atTop,
            let k := ks n
            let x₀ : ℂ := (phaseLift k (zs n) : ℂ)
            let w₀ : ℂ := ((sec k).energy (zs n) : ℂ)
            let centeredFwd : ℂ × ℂ → ℂ × ℂ := fun ζ =>
              let base := sectionLiftStep k i₀ (x₀, w₀)
              let shifted := sectionLiftStep k i₀ (x₀ + ζ.1, w₀ + ζ.2)
              (shifted.1 - base.1, shifted.2 - base.2)
            DifferentiableOn ℂ centeredFwd (Metric.ball ((0 : ℂ), (0 : ℂ)) R) ∧
            ∀ ζ ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) R,
              let d1 := fderiv ℂ centeredFwd ζ (1, 0)
              let d2 := fderiv ℂ centeredFwd ζ (0, 1)
              d1.1 * d2.2 - d2.1 * d1.2 = 1)

/-! ## 5. Track 1 (`SmallParameterStandardMap/Top/`): `R29` and `MainTheorem` -/

/-- Measurability of `k ↦ H(k)` (from Pesin's formula + subadditivity + continuity in `t`). -/
def MeasurableHProp : Prop :=
  Measurable SmallParameterStandardMap.H

/-- Limiting slice lower bound (`R29`, `R02` (4)):
`L_*(C) ≥ (1 / (4C)) * Σ_{i=±} D_i ∫_{D_i/C}^∞ H(t) / t² dt`. -/
def LimitingSliceLowerBoundProp : Prop :=
  ∀ (D_plus D_minus C : ℝ), 0 < D_plus → 0 < D_minus → 0 < C →
    ENNReal.ofReal (1 / (4 * C)) *
      (ENNReal.ofReal D_plus *
          (∫⁻ t in Ioi (D_plus / C), SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) +
        ENNReal.ofReal D_minus *
          (∫⁻ t in Ioi (D_minus / C), SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))) ≤
      limitingMeanExponent D_plus D_minus C

/-! ## 6. Track 2 (`SmallParameterStandardMap/Tower/`): `R02` Sec 1 & 7 -/

/-- Abramov–Pesin / Kac tower return inequality (`R02` (4)):
for any `k ≥ 0` and genuine first-return section `S` with integrable return time
and integrable one-step log norm, `m(A_k) * L_k ≤ H(k)`. -/
def TowerReturnInequalityProp : Prop :=
  ∀ (k : ℝ), 0 ≤ k → ∀ (S : ReturnSection k),
    Integrable (fun z => (S.returnTime z : ℝ)) S.prob →
    Integrable (fun z => Real.log (eucOpNorm (S.returnDeriv z))) S.prob →
    SmallParameterStandardMap.area S.carrier * S.meanExponent ≤ SmallParameterStandardMap.H k

/-- Finite-window upper bound (`R02` (4)):
along any sequence `k_n ↓ 0` with `D_{i,k_n} → D_i`, `limsup_{n → ∞} L_{k_n} ≤ L_*`. -/
def FiniteWindowLimsupProp : Prop :=
  ∀ (d_plus d_minus h_mult b : ℝ → ℝ) (C : ℝ) (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (ks : ℕ → ℝ) (D_plus D_minus : ℝ),
    0 < C → (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
    Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
    Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
    Filter.limsup (fun n => (F.sec (ks n)).meanExponent) atTop ≤
      limitingMeanExponent D_plus D_minus C

/-! ## 7. Track 3 (`SmallParameterStandardMap/ReturnGeom/`): `R02` Sec 2–6 -/

/-- Period-3 saddle and uniform analytic saddle multiplier (`R02` Sec 2–3). -/
def Period3SaddleProp : Prop :=
  ∃ h_mult : ℝ → ℝ,
    (∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < h_mult k) ∧
    Tendsto (fun k => h_mult k / (3 * aScale k)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∃ p0 : Torus, (standardMap k)^[3] p0 = p0 ∧
        (cocycleProd (standardMap k) (standardDerivMat k) p0 3).trace =
          Real.exp (h_mult k) + Real.exp (-h_mult k)

/-- Return geometry and analytic graph trapping (`R02` Sec 2–7):
under `SplittingHypothesis` (which carries `IsSymmetricConnectionData`), for every
sufficiently large fixed `C`, the genuine two-sheet first-return section family exists. -/
def ReturnGeomProp : Prop :=
  ∀ (d_plus d_minus h_mult b : ℝ → ℝ),
    SplittingHypothesis d_plus d_minus h_mult b →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Nonempty (ReturnGeomFamily d_plus d_minus h_mult b C)

/-! ## 8. Track 4 (`SmallParameterStandardMap/Splitting/`): `R01` & `R03` -/

/-- Cyclic convolution `(u * v)_l(t) = Σ_{j + k = l mod 3} ∫₀^t u_j(s) v_k(t - s) ds`. -/
noncomputable def mod3Conv (u v : ZMod 3 → ℝ → ℝ) (l : ZMod 3) (t : ℝ) : ℝ :=
  ∑ j : ZMod 3, ∫ s in Ioo 0 t, u j s * v (l - j) (t - s)

/-- Initial exponents `α = (2, 2/3, 4/3)` in the mod-3 Volterra system (`R01`, `R03`). -/
noncomputable def volterraAlpha (l : ZMod 3) : ℝ :=
  match l.val with
  | 0 => 2
  | 1 => 2 / 3
  | _ => 4 / 3

/-- Initial coefficients `A = (2/3, 4^{1/3}/(Γ(2/3) ω^{4/3}), 4^{2/3}/(Γ(1/3) ω^{2/3}))`. -/
noncomputable def volterraCoeffA (l : ZMod 3) : ℝ :=
  match l.val with
  | 0 => 2 / 3
  | 1 => (4 : ℝ) ^ ((1 : ℝ) / 3) / (Real.Gamma (2 / 3) * ω ^ ((4 : ℝ) / 3))
  | _ => (4 : ℝ) ^ ((2 : ℝ) / 3) / (Real.Gamma (1 / 3) * ω ^ ((2 : ℝ) / 3))

/-- Kernel `H_l(t) = 1_{0 < t ≤ 1/2} * (ω² t / (4 sin²((ω t + ε l ω)/2))) * g_l(t)`. -/
noncomputable def volterraKernel (eps : ℝ) (g : ZMod 3 → ℝ → ℝ) (l : ZMod 3) (t : ℝ) : ℝ :=
  if 0 < t ∧ t ≤ 1 / 2 then
    (ω ^ 2 * t) / (4 * Real.sin ((ω * t + eps * (l.val : ℝ) * ω) / 2) ^ 2) * g l t
  else 0

/-- A positive continuous solution of the mod-3 Volterra equation `t g = H * g` on `(0, 1]`
with the initial Gamma asymptotics of `R01` (4). -/
structure VolterraSolution (eps : ℝ) (D : ℝ) where
  g : ZMod 3 → ℝ → ℝ
  pos : ∀ l : ZMod 3, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < g l t
  cont : ∀ l : ZMod 3, ContinuousOn (g l) (Ioc 0 1)
  eq_conv : ∀ l : ZMod 3, ∀ t : ℝ, 0 < t → t ≤ 1 →
    t * g l t = mod3Conv (volterraKernel eps g) g l t
  endpoint : D = g (if eps = 1 then -1 else 1) 1
  initial_asymp :
    ∀ l : ZMod 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      |g l t / (volterraCoeffA l * t ^ (volterraAlpha l - 1)) -
        (1 - (if l = 2 then eps * ω * t / (2 * Real.sqrt 3) else 0))| ≤
          M * t ^ ((4 : ℝ) / 3)

/-- `R01` (`a160c20e02a8fa25`): existence of the two symmetric one-third connections
(`IsSymmetricConnectionData`), uniform exponential scaling bounds on `d_±`, and
subsequential Volterra limits. -/
def SymmetricSplittingProp : Prop :=
  ∃ (d_plus d_minus h_mult : ℝ → ℝ) (c_lo C_hi : ℝ),
    IsSymmetricConnectionData d_plus d_minus h_mult ∧
    0 < c_lo ∧ c_lo ≤ C_hi ∧
    (∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < h_mult k) ∧
    Tendsto (fun k => h_mult k / (3 * aScale k)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    (∀ᶠ k in 𝓝[>] (0 : ℝ),
      c_lo ≤ normSlope d_plus bScale k ∧ normSlope d_plus bScale k ≤ C_hi ∧
      c_lo ≤ normSlope d_minus bScale k ∧ normSlope d_minus bScale k ≤ C_hi) ∧
    ∀ ks : ℕ → ℝ, (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
      ∃ (sub : ℕ → ℕ) (D_plus D_minus : ℝ),
        StrictMono sub ∧
        Tendsto (fun n => normSlope d_plus bScale (ks (sub n))) atTop (𝓝 D_plus) ∧
        Tendsto (fun n => normSlope d_minus bScale (ks (sub n))) atTop (𝓝 D_minus) ∧
        Nonempty (VolterraSolution 1 D_plus) ∧
        Nonempty (VolterraSolution (-1) D_minus)

/-- `R03` (`a1bec14e3025009c`): any positive Volterra solutions for `ε = +1` and `ε = -1`
satisfy `0 < D_+ ≤ 0.991 * D_- < ∞`. -/
def VolterraDistinctLimitsProp : Prop :=
  ∀ (D_plus D_minus : ℝ),
    Nonempty (VolterraSolution 1 D_plus) →
    Nonempty (VolterraSolution (-1) D_minus) →
    0 < D_plus ∧ D_plus ≤ (991 / 1000 : ℝ) * D_minus

/-- Combined output of Track 4 (`R01` + `R03`): unconditional distinct positive
limiting strengths `0 < D_+ ≤ 0.991 * D_- < ∞` and `SplittingHypothesis` at `bScale`. -/
def DistinctLimitingStrengthsProp : Prop :=
  ∃ (d_plus d_minus h_mult : ℝ → ℝ) (D_plus D_minus : ℝ),
    0 < D_plus ∧ D_plus ≤ (991 / 1000 : ℝ) * D_minus ∧
    SplittingHypothesis d_plus d_minus h_mult bScale ∧
    Tendsto (normSlope d_plus bScale) (𝓝[>] (0 : ℝ)) (𝓝 D_plus) ∧
    Tendsto (normSlope d_minus bScale) (𝓝[>] (0 : ℝ)) (𝓝 D_minus)

/-! ## 9. Track 5 (`SmallParameterStandardMap/Rigidity/`): `R08`, `R09`, `R10`, `R11`, `R23`, `R24` -/

/-- Periodic sine schedule: constant `(1)` or alternating `(1, γ)` with `γ > 1`. -/
inductive SineSchedule where
  | constant : SineSchedule
  | alternating (γ : ℝ) : SineSchedule

/-- Boolean tag distinguishing `SineSchedule.alternating _` (`true`) from `.constant` (`false`). -/
def SineSchedule.isAlternating : SineSchedule → Bool
  | .constant => false
  | .alternating _ => true

/-- Period `b = |d|` of a `SineSchedule`. -/
def SineSchedule.period : SineSchedule → ℕ
  | .constant => 1
  | .alternating _ => 2

/-- Entry `d_i` of a `SineSchedule` indexed modulo `d.period`. -/
def SineSchedule.entry : SineSchedule → ℕ → ℝ
  | .constant, _ => 1
  | .alternating γ, i => if i % 2 = 0 then 1 else γ

/-- Positivity of `SineSchedule.period`. -/
lemma SineSchedule.period_pos (d : SineSchedule) : 0 < d.period := by
  cases d <;> simp [SineSchedule.period]

/-- Scheduled radian standard map `F_{A,d}(i, q, p) = (i+1, 2q + A d_i sin q - p, q)`. -/
noncomputable def scheduleMap (A : ℝ) (d : SineSchedule)
    (x : Fin d.period × RadianTorus) : Fin d.period × RadianTorus :=
  let nextIdx : Fin d.period := ⟨(x.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩
  let q := x.2.1
  let p := x.2.2
  let q' : RadianCircle := q + q - p + ((A * d.entry x.1.val * sineRad q : ℝ) : RadianCircle)
  (nextIdx, q', q)

/-- One-step lifted scheduled map `f_i(q, p) = (2q + A d_i sin q - p, q)` on `ℝ × ℝ`. -/
noncomputable def scheduleLift (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * z.1 + A * d.entry i.natAbs * Real.sin z.1 - z.2, z.1)

/-- Jacobian matrix of `scheduleMap A d` in `(q, p)` coordinates (determinant `1`). -/
noncomputable def scheduleDerivMat (A : ℝ) (d : SineSchedule)
    (x : Fin d.period × RadianTorus) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 + A * d.entry x.1.val * cosRad x.2.1, -1; 1, 0]

/-- Jacobian matrix of `scheduleLift` at index `i` and point `z ∈ ℝ × ℝ`. -/
noncomputable def scheduleLiftDeriv (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 + A * d.entry i.natAbs * Real.cos z.1, -1; 1, 0]

/-- Second spatial derivative `D²f_i(z)[u, v] = (-A d_i sin(z.1) u.1 v.1, 0)`. -/
noncomputable def scheduleLiftDeriv2 (A : ℝ) (d : SineSchedule) (i : ℤ) (z u v : ℝ × ℝ) : ℝ × ℝ :=
  (-(A * d.entry i.natAbs * Real.sin z.1 * u.1 * v.1), 0)

/-- Product probability measure on `Fin d.period × (ℝ/2πℤ)²`: uniform sheet times Haar area. -/
noncomputable def scheduleArea (d : SineSchedule) : Measure (Fin d.period × RadianTorus) :=
  ((d.period : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d.period))).prod radianArea

/-- Symmetry `N(i, q, p) = (i, -q, -p)` of `scheduleMap`. -/
noncomputable def scheduleNeg (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    Fin d.period × RadianTorus :=
  (x.1, -x.2.1, -x.2.2)

/-- Reverser `J(i, q, p) = (i - 1, p, q)` of `scheduleMap`. -/
noncomputable def scheduleRev (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    Fin d.period × RadianTorus :=
  let prevIdx : Fin d.period :=
    ⟨(x.1.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩
  (prevIdx, x.2.2, x.2.1)

/-- Inverse scheduled map `F_{A,d}⁻¹ = J ∘ F_{A,d} ∘ J` on `Fin d.period × RadianTorus`. -/
noncomputable def scheduleInvMap (A : ℝ) (d : SineSchedule)
    (w : Fin d.period × RadianTorus) : Fin d.period × RadianTorus :=
  scheduleRev d (scheduleMap A d (scheduleRev d w))

/-- Inverse Jacobian matrix `DF_{A,d}⁻¹(w) = (DF_{A,d}(F_{A,d}⁻¹ w))⁻¹`. -/
noncomputable def scheduleInvDerivMat (A : ℝ) (d : SineSchedule)
    (w : Fin d.period × RadianTorus) : Matrix (Fin 2) (Fin 2) ℝ :=
  (scheduleDerivMat A d (scheduleInvMap A d w))⁻¹

/-- Lifted `n`-step iterate of `scheduleLift` starting at cyclic index `i₀`. -/
noncomputable def scheduleLiftIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, z => z
  | n + 1, z => scheduleLift A d (i₀ + n) (scheduleLiftIter A d i₀ n z)

/-- Lifted `n`-step Jacobian matrix product along `scheduleLiftIter`. -/
noncomputable def scheduleLiftDerivIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ℕ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | n + 1, z =>
    scheduleLiftDeriv A d (i₀ + n) (scheduleLiftIter A d i₀ n z) *
      scheduleLiftDerivIter A d i₀ n z

/-- Two-sided hyperbolic regular predicate on a scheduled sine map (`R09`, `R11`, `R23`, `R24`),
using the true backward cocycle `DF^{-n}(z) = cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n`. -/
def IsScheduleRegular (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus)
    (E Y : ℝ × ℝ) (χ : ℝ) : Prop :=
  0 < χ ∧ det2 E Y ≠ 0 ∧
  Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) E)) /
        (n : ℝ)) atTop (𝓝 χ) ∧
  Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) Y)) /
        (n : ℝ)) atTop (𝓝 (-χ)) ∧
  Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp
        (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E)) /
        (n : ℝ)) atTop (𝓝 (-χ)) ∧
  Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp
        (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) Y)) /
        (n : ℝ)) atTop (𝓝 χ)

/-- One-step inverse of `scheduleLift A d j` on `ℝ × ℝ`:
`(q', p') ↦ (p', 2 p' + A d_j sin p' - q')`. -/
noncomputable def scheduleLiftInv (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, 2 * w.2 + A * d.entry j.natAbs * Real.sin w.2 - w.1)

/-- Backward `k`-step lifted iterate of `scheduleLiftInv` starting at cyclic index `i₀`. -/
noncomputable def scheduleLiftPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, z => z
  | k + 1, z =>
    scheduleLiftInv A d (i₀ - ((k + 1 : ℕ) : ℤ)) (scheduleLiftPast A d i₀ k z)

/-- Full two-sided lifted orbit `z_j` (`j ∈ ℤ`) of `scheduleLift` based at `(i₀, z₀)`. -/
noncomputable def scheduleTwoSidedOrb (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) :
    ℤ → ℝ × ℝ
  | Int.ofNat n => scheduleLiftIter A d i₀ n z₀
  | Int.negSucc k => scheduleLiftPast A d i₀ (k + 1) z₀

/-- Backward `k`-step tangent vector transport along `scheduleTwoSidedOrb`. -/
noncomputable def scheduleVecPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ v₀ : ℝ × ℝ) :
    ℕ → ℝ × ℝ
  | 0 => v₀
  | k + 1 =>
    let j : ℤ := -((k + 1 : ℕ) : ℤ)
    let zj := scheduleTwoSidedOrb A d i₀ z₀ j
    matApp (scheduleLiftDeriv A d (i₀ + j) zj)⁻¹ (scheduleVecPast A d i₀ z₀ v₀ k)

/-- Backward `k`-step inhomogeneous scale-variation `V_{-k}` solving
`V_{j+1} = DF_j(z_j) V_j + a (A d_j sin q_j, 0)` with `V_0 = V₀` (`R23` Part 3, `R27` L45). -/
noncomputable def scheduleVarPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ V₀ : ℝ × ℝ)
    (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => V₀
  | k + 1 =>
    let j : ℤ := -((k + 1 : ℕ) : ℤ)
    let zj := scheduleTwoSidedOrb A d i₀ z₀ j
    let b_j : ℝ × ℝ := (a * A * d.entry (i₀ + j).natAbs * Real.sin zj.1, 0)
    matApp (scheduleLiftDeriv A d (i₀ + j) zj)⁻¹ (scheduleVarPast A d i₀ z₀ V₀ a k - b_j)

/-- `k`-th past summand (`j = -(k + 1) < 0`) of the signed secant functional `W_x(V, a)`
(`R09` bullet 4, `R23` Part 3, `R27` L46):
`det2 e_{j+1} (D²f_j(z_j)[V_j, e_j] + a A ∂_A Df_j(z_j) e_j)`. -/
noncomputable def scheduleSecantTerm (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z₀ e₀ V₀ : ℝ × ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  let j : ℤ := -((k + 1 : ℕ) : ℤ)
  let zj := scheduleTwoSidedOrb A d i₀ z₀ j
  let ej := scheduleVecPast A d i₀ z₀ e₀ (k + 1)
  let ej_next := scheduleVecPast A d i₀ z₀ e₀ k
  let Vj := scheduleVarPast A d i₀ z₀ V₀ a (k + 1)
  let d2 := scheduleLiftDeriv2 A d (i₀ + j) zj Vj ej
  let dA : ℝ × ℝ := (a * A * d.entry (i₀ + j).natAbs * Real.cos zj.1 * ej.1, 0)
  det2 ej_next (d2 + dA)

/-- Signed secant functional `W_x(V, a) = ∑'_{j < 0} det2 e_{j+1} (...)` (`R09`, `R23`, `R27`). -/
noncomputable def scheduleSignedSecant (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z₀ e₀ V₀ : ℝ × ℝ) (a : ℝ) : ℝ :=
  ∑' k : ℕ, scheduleSecantTerm A d i₀ z₀ e₀ V₀ a k

/-- Approximate continuity at `x` (convergence to `f x` in relative length on `[x - r, x + r]`). -/
def HasApproxContAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε < |f t - f x| }).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0)

/-- Approximate derivative `f†(x) = d` (difference quotient converges to `d` in relative length). -/
def HasApproxDerivAt (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d * (t - x)| }).toReal /
        (2 * r)) (𝓝[>] 0) (𝓝 0)

/-- Approximate first-order expansion at `x`: agreement with `c₀ + c₁ (t - x)` up to `o(|t - x|)`
in Lebesgue density as `t → x`. -/
def HasApproxLinearExpAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ c₀ c₁ : ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - c₀ - c₁ * (t - x)| }).toReal /
        (2 * r)) (𝓝[>] 0) (𝓝 0)

/-- Taylor polynomial through degree four at `0`: `T_4 u (t) = ∑_{k=0}^4 u^{(k)}(0) t^k / k!`. -/
noncomputable def tay4 (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 5, (iteratedDeriv k u 0 / (Nat.factorial k : ℝ)) * t ^ k

/-- Canonical stable curve data attached to a regular point `(z, E, Y)` (`R09`, `R23`). -/
structure CanonicalStableCurve (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ)
    (E Y : ℝ × ℝ) (d₀ : ℝ) where
  Γ : ℤ → ℝ → ℝ × ℝ
  analytic : ∀ i : ℤ, AnalyticOnNhd ℝ (Γ i) univ
  base : Γ 0 0 = z₀
  vel0 : deriv (Γ 0) 0 = Y
  transport : ∀ i : ℤ, ∀ t : ℝ, Γ (i + 1) t = scheduleLift A d (i₀ + i) (Γ i t)
  decay : ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ,
    norm2 (Γ n t - scheduleLiftIter A d i₀ n z₀) ≤ C * Real.exp (-c * n)
  normalization : ∀ t : ℝ,
    Tendsto (fun n : ℕ =>
      d₀ * det2 (matApp (scheduleLiftDerivIter A d i₀ n z₀) E)
        (Γ n t - scheduleLiftIter A d i₀ n z₀)) atTop (𝓝 t)

/-- Physical complement sequence `D_i(t) = frameComp B (Γ_i'(t))` along a `CanonicalStableCurve`. -/
noncomputable def curveCompSeq {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℝ) (C : CanonicalStableCurve A d i₀ z₀ E Y d₀)
    (i : ℤ) (t : ℝ) : ℝ × ℝ :=
  frameComp B (deriv (C.Γ i) t)

/-- One-step shear `U_i(t) = B.det * det2 D_{i+1}(t) (DF_i(Γ_i(t)) D_i(t))` (`R23` Part 2). -/
noncomputable def curveShearStep {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℝ) (C : CanonicalStableCurve A d i₀ z₀ E Y d₀)
    (i : ℕ) (t : ℝ) : ℝ :=
  B.det * det2 (curveCompSeq B C ((i : ℤ) + 1) t)
    (matApp (scheduleLiftDeriv A d (i₀ + (i : ℤ)) (C.Γ (i : ℤ) t)) (curveCompSeq B C (i : ℤ) t))

/-- Degree-4-corrected shear series `G(t) = ∑'_{i ≥ 0} (U_i(t) - T_4 U_i(t))` (`R09`, `R23`, `R27`). -/
noncomputable def curveShearSeries {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℝ) (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) (t : ℝ) : ℝ :=
  ∑' i : ℕ, (curveShearStep B C i t - tay4 (curveShearStep B C i) t)

/-- A label in the variable-label matching rigidity theorem (`R11`, `R27`). -/
structure RigidityLabel (γ : ℝ) where
  schedule : SineSchedule
  valid_schedule : schedule = .constant ∨ schedule = .alternating γ
  scale : ℝ
  scale_pos : 0 < scale
  multiplier : ℝ
  multiplier_ne_zero : multiplier ≠ 0

/-- A labeled crossing representative `(label, z, E, Y)` with `[E, Y]_a = 1`. -/
structure LabeledCrossing (γ : ℝ) where
  label : RigidityLabel γ
  point : Fin label.schedule.period × RadianTorus
  E : ℝ × ℝ
  Y : ℝ × ℝ
  bracket_one : label.multiplier * det2 E Y = 1

lemma scheduleDerivMat_det (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    (scheduleDerivMat A d x).det = 1 := by
  simp [scheduleDerivMat, Matrix.det_fin_two]

lemma scheduleInvDerivMat_det (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    (scheduleInvDerivMat A d x).det = 1 := by
  unfold scheduleInvDerivMat
  rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]

private lemma det2_matApp_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  rw [Matrix.det_fin_two]
  unfold det2 matApp
  dsimp only
  ring

/-- One-step forward date shift `(z, E, Y) ↦ (F z, DF(z) E, DF(z) Y)` on `LabeledCrossing γ`. -/
noncomputable def LabeledCrossing.stepFwd {γ : ℝ} (X : LabeledCrossing γ) : LabeledCrossing γ where
  label := X.label
  point := scheduleMap X.label.scale X.label.schedule X.point
  E := matApp (scheduleDerivMat X.label.scale X.label.schedule X.point) X.E
  Y := matApp (scheduleDerivMat X.label.scale X.label.schedule X.point) X.Y
  bracket_one := by
    rw [det2_matApp_eq, scheduleDerivMat_det, one_mul]
    exact X.bracket_one

/-- One-step backward date shift `(z, E, Y) ↦ (F⁻¹ z, DF⁻¹(z) E, DF⁻¹(z) Y)` on `LabeledCrossing γ`. -/
noncomputable def LabeledCrossing.stepBwd {γ : ℝ} (X : LabeledCrossing γ) : LabeledCrossing γ where
  label := X.label
  point := scheduleInvMap X.label.scale X.label.schedule X.point
  E := matApp (scheduleInvDerivMat X.label.scale X.label.schedule X.point) X.E
  Y := matApp (scheduleInvDerivMat X.label.scale X.label.schedule X.point) X.Y
  bracket_one := by
    rw [det2_matApp_eq, scheduleInvDerivMat_det, one_mul]
    exact X.bracket_one

/-- Integer date shift on `LabeledCrossing γ`. -/
noncomputable def LabeledCrossing.shiftDate {γ : ℝ} : ℤ → LabeledCrossing γ → LabeledCrossing γ
  | Int.ofNat m, X => (LabeledCrossing.stepFwd)^[m] X
  | Int.negSucc m, X => (LabeledCrossing.stepBwd)^[m + 1] X

/-- Height scaling `Φ_r : (z, E, Y) ↦ (z, e^{-r} E, e^r Y)` preserving `label` and `bracket_one`. -/
noncomputable def LabeledCrossing.heightShift {γ : ℝ} (r : ℝ) (X : LabeledCrossing γ) :
    LabeledCrossing γ where
  label := X.label
  point := X.point
  E := Real.exp (-r) • X.E
  Y := Real.exp r • X.Y
  bracket_one := by
    have hdet : det2 (Real.exp (-r) • X.E) (Real.exp r • X.Y) = det2 X.E X.Y := by
      unfold det2
      change (Real.exp (-r) * X.E.1) * (Real.exp r * X.Y.2) -
        (Real.exp (-r) * X.E.2) * (Real.exp r * X.Y.1) = _
      have hexp : Real.exp (-r) * Real.exp r = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (Real.exp (-r) * X.E.1) * (Real.exp r * X.Y.2) -
            (Real.exp (-r) * X.E.2) * (Real.exp r * X.Y.1)
          = (Real.exp (-r) * Real.exp r) * (X.E.1 * X.Y.2 - X.E.2 * X.Y.1) := by ring
        _ = X.E.1 * X.Y.2 - X.E.2 * X.Y.1 := by rw [hexp, one_mul]
    rw [hdet]
    exact X.bracket_one

/-- Standard Borel coordinate tuple encoding a `LabeledCrossing γ`. -/
abbrev CrossingCode := Bool × ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)

/-- Encoding of `X : LabeledCrossing γ` into `CrossingCode`. -/
def LabeledCrossing.encode {γ : ℝ} (X : LabeledCrossing γ) : CrossingCode :=
  (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier,
    X.point.1.val, X.point.2, X.E, X.Y)

/-- Componentwise measurability of a random `LabeledCrossing γ` on `(Ω, mΩ)`. -/
def MeasurableCrossingRV {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    (X : Ω → LabeledCrossing γ) : Prop :=
  Measurable (fun ω => (X ω).encode)

/-- Crossing equivalence modulo integer date shifts. -/
def SameCrossingClass {γ : ℝ} (X X' : LabeledCrossing γ) : Prop :=
  ∃ n : ℤ, X' = X.shiftDate n

/-- A pair set `S : Set (CrossingCode × CrossingCode)` invariant under independent integer date
shifts on both coordinates. -/
def IsDateInvariantPairSet (γ : ℝ) (S : Set (CrossingCode × CrossingCode)) : Prop :=
  ∀ (X₁ X₂ : LabeledCrossing γ) (n₁ n₂ : ℤ),
    ((X₁.shiftDate n₁).encode, (X₂.shiftDate n₂).encode) ∈ S ↔ (X₁.encode, X₂.encode) ∈ S

/-- Conditional crossing-volume absolute continuity (`R11` item 1, `R27`):
conditional on its own label `(schedule, scale, multiplier)`, `(point, log |Y|)` is absolutely
continuous with respect to `scheduleArea schedule × volume` (characterized via zero-measure
of all fiberwise crossing-volume-null measurable sets). -/
def IsCrossingVolumeAC {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    (π : Measure Ω) (X : Ω → LabeledCrossing γ) : Prop :=
  ∀ N : Set (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ), MeasurableSet N →
    (∀ (b : Bool) (A a : ℝ),
      let d : SineSchedule := if b then .alternating γ else .constant
      ((scheduleArea d).prod (volume : Measure ℝ))
        { p : (Fin d.period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = 0) →
    π { ω | ((X ω).label.schedule.isAlternating, (X ω).label.scale,
      (X ω).label.multiplier, (X ω).point.1.val, (X ω).point.2,
      Real.log (norm2 (X ω).Y)) ∈ N } = 0

/-- Predicate stating that `X_t` is a valid regular canonical-curve recentering `S_t X`
(modulo integer date shift) at canonical parameter `t : ℝ`. -/
def IsCanonicalRecentering {γ : ℝ} (X X_t : LabeledCrossing γ) (t : ℝ) : Prop :=
  ∃ (z_lift E_raw : ℝ × ℝ) (χ χ_t : ℝ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift
      X.E X.Y X.label.multiplier)
    (hbr : X.label.multiplier * det2 E_raw (deriv (C.Γ 0) t) = 1),
    let W : LabeledCrossing γ :=
      { label := X.label
        point := (X.point.1, radianLiftProj (C.Γ 0 t))
        E := E_raw
        Y := deriv (C.Γ 0) t
        bracket_one := hbr }
    radianLiftProj z_lift = X.point.2 ∧
    IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ ∧
    IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ_t ∧
    SameCrossingClass W X_t

/-- `R08` (`63ffb515d1bbdc09`): uniform saddle data and jet obstruction outside a single
countable set `D_exc ⊆ (0, ∞)` for both schedules `(1)` and `(1, γ)`. -/
def UniformSaddleDataProp : Prop :=
  ∀ γ : ℝ, 1 < γ →
    ∃ D_exc : Set ℝ, D_exc.Countable ∧ D_exc ⊆ Ioi 0 ∧
      ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
        ∀ A : ℝ, 0 < A → A ∉ D_exc →
          -- (1) Nonzero trace derivative and jet obstruction at every saddle return
          (∀ (z : Fin d.period × RadianTorus) (z_lift : ℝ × ℝ) (n : ℕ),
            radianLiftProj z_lift = z.2 → 0 < n →
            (scheduleMap A d)^[n] z = z →
            let M := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n
            2 < |M.trace| →
            ∀ (lam : ℝ), |lam| < 1 → lam + lam⁻¹ = M.trace →
            ∀ (y a W0 W1 W2 : ℝ × ℝ), det2 W0 y = 1 →
            let Γ : ℝ → ℝ × ℝ := fun t => z_lift + t • y + (t ^ 2) • a
            let W : ℝ → ℝ × ℝ := fun t => W0 + t • W1 + (t ^ 2) • W2
            (∃ C₁ : ℝ, ∀ᶠ t in 𝓝 0,
              norm2 (scheduleLiftIter A d z.1.val n (Γ t) -
                (scheduleLiftIter A d z.1.val n z_lift + (lam * t) • y + ((lam * t) ^ 2) • a))
                ≤ C₁ * |t| ^ 3) →
            ¬ ∃ C₂ : ℝ, ∀ᶠ t in 𝓝 0,
              norm2 (matApp (scheduleLiftDerivIter A d z.1.val n (Γ t)) (W t) -
                (lam⁻¹) • W (lam * t)) ≤ C₂ * |t| ^ 3) ∧
          -- (2) Positive-area trace matching forces `d' = d` and `B = A`
          (∀ (d' : SineSchedule), (d' = .constant ∨ d' = .alternating γ) →
            ∀ B : ℝ, 0 < B →
              ∀ S : Set (Fin d.period × RadianTorus),
                0 < scheduleArea d (closure S) →
                (∀ z ∈ S, ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
                  (scheduleMap A d)^[n] z = z ∧
                  2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace| ∧
                  ∃ w : Fin d'.period × RadianTorus,
                    (scheduleMap B d')^[m] w = w ∧
                    (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
                    (cocycleProdGen (scheduleMap B d') (scheduleDerivMat B d') w m).trace) →
                d' = d ∧ B = A) ∧
          -- (3) Self trace matching on saddle periodic points implies equal period
          (∀ (z w : Fin d.period × RadianTorus) (n m : ℕ), 0 < n → 0 < m →
            (scheduleMap A d)^[n] z = z → (scheduleMap A d)^[m] w = w →
            2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace| →
            (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
            (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) w m).trace →
            n = m)

/-- `R09` (`551bccdd20e0e70b`): fixed-schedule stable-curve test — canonical curves,
essential countability of invariant measurable functions on the regular set, approximate
continuity of `c` at `0`, a.e. approximate derivative `c†` with `¬ HasApproxLinearExpAt c†`,
degree-`≤ 2` polynomial non-relation for `c` with real-analytic coefficients, and the
fixed-scale linear analytic test `W_t(V(t)) = det2 E_t (J(t) E_t) ⇒ V = 0 ∧ J scalar`
outside the countable saddle-obstruction set `D_exc ⊆ (0, ∞)`. -/
def FixedScheduleCurveTestProp : Prop :=
  ∀ (γ : ℝ), 1 < γ →
    ∃ D_exc : Set ℝ, D_exc.Countable ∧ D_exc ⊆ Ioi 0 ∧
      ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
        ∀ A : ℝ, 0 < A → A ∉ D_exc →
          -- (1) Essential countability of invariant Borel functions on the regular set
          (∀ g : (Fin d.period × RadianTorus) → ℝ, Measurable g →
            (∀ᵐ z ∂scheduleArea d, g (scheduleMap A d z) = g z) →
            ∃ S_val : Set ℝ, S_val.Countable ∧
              ∀ᵐ z ∂scheduleArea d,
                (∃ E Y : ℝ × ℝ, ∃ χ : ℝ, IsScheduleRegular A d z E Y χ) → g z ∈ S_val) ∧
          -- (2) Canonical curves, approximate derivative & non-expansion of `c†`, degree-`≤ 2`
          -- polynomial non-relation, and fixed-scale linear analytic test for any frame `B`
          (∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.det ≠ 0 →
            ∀ᵐ z ∂scheduleArea d,
              ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
                radianLiftProj z_lift = z.2 →
                IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
                Nonempty (CanonicalStableCurve A d z.1.val z_lift E Y B.det) ∧
                ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
                  (∀ c : ℝ → ℝ, Measurable c →
                    c 0 = B.det * det2 (curveCompSeq B C 0 0) E →
                    (∀ᵐ t ∂(volume : Measure ℝ),
                      ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
                        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
                        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t))
                          E_t (deriv (C.Γ 0) t) χ_t ∧
                        c t = B.det * det2 (curveCompSeq B C 0 t) E_t) →
                    HasApproxContAt c 0 ∧
                    (∃ c_dag : ℝ → ℝ, Measurable c_dag ∧
                      ∀ᵐ t ∂(volume : Measure ℝ),
                        HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t) ∧
                    (∀ (a b : ℝ) (S : Set ℝ) (a₀ a₁ a₂ : ℝ → ℝ),
                      a < b → MeasurableSet S → S ⊆ Ioo a b → 0 < volume S →
                      AnalyticOnNhd ℝ a₀ (Ioo a b) →
                      AnalyticOnNhd ℝ a₁ (Ioo a b) →
                      AnalyticOnNhd ℝ a₂ (Ioo a b) →
                      (∀ t ∈ S, a₂ t * (c t) ^ 2 + a₁ t * c t + a₀ t = 0) →
                      ∀ t ∈ Ioo a b, a₂ t = 0 ∧ a₁ t = 0 ∧ a₀ t = 0)) ∧
                  (∀ (a b : ℝ) (S : Set ℝ) (V : ℝ → ℝ × ℝ)
                    (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
                    a < b → MeasurableSet S → S ⊆ Ioo a b → 0 < volume S →
                    AnalyticOnNhd ℝ V (Ioo a b) →
                    (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => J t i j) (Ioo a b)) →
                    (∀ᵐ t ∂(volume.restrict S),
                      ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
                        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
                        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t))
                          E_t (deriv (C.Γ 0) t) χ_t ∧
                        scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (V t) 0 =
                          det2 E_t (matApp (J t) E_t)) →
                    ∀ t ∈ Ioo a b,
                      V t = (0, 0) ∧ J t 0 1 = 0 ∧ J t 1 0 = 0 ∧ J t 0 0 = J t 1 1))

/-- `R10` (`75706bf0aae57d22`): two transverse real-analytic arc families on a positive-area
compact set `E` with uniform hyperbolic splitting, Lipschitz conjugacy `Θ` of Jacobian
`d₁ / d₂`, and recurrent return matching `Θ(F^n z) = G^m Θ(z)` force `A = B`, `d = d'`,
and `d₁ = d₂`. -/
def TwoTransverseFamiliesObstructionProp : Prop :=
  ∀ (γ : ℝ), 1 < γ →
    ∃ D_exc : Set ℝ, D_exc.Countable ∧ D_exc ⊆ Ioi 0 ∧
      ∀ (d d' : SineSchedule), (d = .constant ∨ d = .alternating γ) →
        (d' = .constant ∨ d' = .alternating γ) →
        ∀ (A B d₁ d₂ : ℝ), 0 < A → A ∉ D_exc → 0 < B → d₁ ≠ 0 → d₂ ≠ 0 →
          ∀ (E : Set (Fin d.period × RadianTorus))
            (Θ : Fin d.period × RadianTorus → Fin d'.period × RadianTorus),
            IsCompact E → 0 < scheduleArea d E →
            -- Uniform hyperbolic splitting on `E`
            (∀ z ∈ E, ∃ E_vec Y_vec : ℝ × ℝ, ∃ χ : ℝ, IsScheduleRegular A d z E_vec Y_vec χ) →
            -- Return matching on every positive-area compact subset `P ⊆ E`
            (∀ P : Set (Fin d.period × RadianTorus), IsCompact P → P ⊆ E →
              0 < scheduleArea d P →
              ∀ᵐ z ∂(scheduleArea d).restrict P,
                ∀ N : ℕ, ∃ n m : ℕ, N ≤ n ∧ 0 < n ∧ 0 < m ∧
                  (scheduleMap A d)^[n] z ∈ P ∧
                  Θ ((scheduleMap A d)^[n] z) = (scheduleMap B d')^[m] (Θ z)) →
            -- Positive-area lifted neighborhood where `Θ` agrees with a real-analytic map `Ψ`
            -- of constant Jacobian `d₁ / d₂` (obtained from the two transverse arc families)
            (∃ (i₀ : Fin d.period) (j₀ : Fin d'.period)
              (U : Set (ℝ × ℝ)) (P₀ : Set (Fin d.period × RadianTorus))
              (Ψ : ℝ × ℝ → ℝ × ℝ),
              IsOpen U ∧ U.Nonempty ∧ Set.InjOn radianLiftProj U ∧ MeasurableSet P₀ ∧ P₀ ⊆ E ∧ 0 < scheduleArea d P₀ ∧
              AnalyticOnNhd ℝ Ψ U ∧
              (∀ z ∈ P₀, z.1 = i₀ ∧ ∃ u ∈ U, radianLiftProj u = z.2 ∧
                Θ z = (j₀, radianLiftProj (Ψ u))) ∧
              (∀ u ∈ U, (fderiv ℝ Ψ u).det = d₁ / d₂)) →
            A = B ∧ d = d' ∧ d₁ = d₂

/-- `R23` (`e80a1618e318dc09`): regular analytic profiles — Part 1 existence, uniqueness,
scaling, and recentering of `CanonicalStableCurve`; Part 2 real-analyticity of `curveShearSeries`
and countable Borel Lipschitz jet charts on `[-R, R]` for smooth invertible frame families
`B_fam(A)`; Part 3 past-regularity cutoff `m_cut` and signed secant limit `[e, ẽ]/ρ → W_x(V, a)`;
and Part 4 invariant-set transfer along canonical stable curves. -/
def RegularProfilesProp : Prop :=
  -- Parts 1, 2 (analyticity), and 4 (full-set transfer) at fixed `(A, B)`
  (∀ (d : SineSchedule) (A : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ), 0 < A → B.det ≠ 0 →
    (∀ (z : Fin d.period × RadianTorus) (z_lift E Y : ℝ × ℝ) (χ : ℝ),
      radianLiftProj z_lift = z.2 →
      IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
      (∃ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
        (∀ t : ℝ, deriv (C.Γ 0) t ≠ 0 ∧
          Summable (fun i : ℕ => curveShearStep B C i t - tay4 (curveShearStep B C i) t)) ∧
        AnalyticOnNhd ℝ (curveShearSeries B C) univ) ∧
      (∀ C₁ C₂ : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
        ∀ (i : ℤ) (t : ℝ), C₁.Γ i t = C₂.Γ i t) ∧
      (∀ (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det) (b : ℝ), b ≠ 0 →
        ∃ C_b : CanonicalStableCurve A d z.1.val z_lift (b⁻¹ • E) (b • Y) B.det,
          ∀ (i : ℤ) (t : ℝ), C_b.Γ i t = C.Γ i (b * t)) ∧
      (∀ (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det)
        (t₀ : ℝ) (E₀ : ℝ × ℝ) (χ₀ : ℝ),
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t₀)) E₀ (deriv (C.Γ 0) t₀) χ₀ →
        B.det * det2 E₀ (deriv (C.Γ 0) t₀) = 1 →
        ∃ C_t₀ : CanonicalStableCurve A d z.1.val (C.Γ 0 t₀) E₀ (deriv (C.Γ 0) t₀) B.det,
          ∀ (i : ℤ) (t : ℝ), C_t₀.Γ i t = C.Γ i (t₀ + t))) ∧
    (∀ (N P : Set (Fin d.period × RadianTorus)),
      MeasurableSet N → scheduleArea d N = 0 →
      MeasurableSet P → (∀ᵐ w ∂scheduleArea d, w ∈ P ↔ scheduleMap A d w ∈ P) →
      ∀ᵐ z ∂scheduleArea d,
        ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
          radianLiftProj z_lift = z.2 →
          IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
          ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
            ∀ᵐ t ∂(volume : Measure ℝ),
              let z_t : Fin d.period × RadianTorus := (z.1, radianLiftProj (C.Γ 0 t))
              z_t ∉ N ∧ (z_t ∈ P ↔ z ∈ P) ∧
              ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
                B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
                IsScheduleRegular A d z_t E_t (deriv (C.Γ 0) t) χ_t)) ∧
  -- Parts 2 (Lipschitz jet charts) & 3 (cutoff `m_cut` and signed secant `W_x(V, a)`)
  (∀ (d : SineSchedule) (R : ℝ) (B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
    0 < R →
    (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A i j) (Ioi 0)) →
    (∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) →
    ∃ (chartIdx : ℝ × Fin d.period × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℕ)
      (L_chart : ℕ → ℝ)
      (m_cut : (ℝ × Fin d.period × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℕ)
      (L_past : ℕ → ℕ → ℝ),
      Measurable chartIdx ∧ Measurable m_cut ∧
      -- (2) Lipschitz dependence of `(Γ_0, D_0, G)` on `(A, z_lift, Γ'(0), Γ''(0))` per chart
      (∀ (k : ℕ) (A A' : ℝ) (i₀ : Fin d.period)
        (z_lift z_lift' E E' Y Y' : ℝ × ℝ) (χ χ' : ℝ)
        (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
        (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det),
        0 < A → 0 < A' →
        IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ →
        IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ' →
        (B_fam A).det * det2 E Y = 1 →
        (B_fam A').det * det2 E' Y' = 1 →
        chartIdx (A, i₀, z_lift, E, Y) = k →
        chartIdx (A', i₀, z_lift', E', Y') = k →
        let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
          iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
        let q₂' : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
          iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
        let d_jet : ℝ := |A' - A| + norm2 (z_lift' - z_lift) +
          norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂)
        ∀ t ∈ Icc (-R) R,
          norm2 (C'.Γ 0 t - C.Γ 0 t) ≤ L_chart k * d_jet ∧
          norm2 (curveCompSeq (B_fam A') C' 0 t - curveCompSeq (B_fam A) C 0 t) ≤
            L_chart k * d_jet ∧
          |curveShearSeries (B_fam A') C' t - curveShearSeries (B_fam A) C t| ≤
            L_chart k * d_jet) ∧
      -- (3) Absolute convergence & linearity of `W_x(V, a)`, Lipschitz `(e, c)` on `{m_cut ≤ M}`,
      -- and signed secant convergence `[e, ẽ]/ρ → W_x(V, a)`
      (∀ (k M : ℕ) (A : ℝ) (i₀ : Fin d.period) (z_lift E Y : ℝ × ℝ) (χ : ℝ)
        (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
        (x : ℝ) (e_x : ℝ × ℝ) (χ_x : ℝ),
        0 < A → x ∈ Icc (-R) R →
        IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ →
        (B_fam A).det * det2 E Y = 1 →
        chartIdx (A, i₀, z_lift, E, Y) = k →
        IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x →
        (B_fam A).det * det2 e_x (deriv (C.Γ 0) x) = 1 →
        (∀ (V : ℝ × ℝ) (a : ℝ),
          Summable (scheduleSecantTerm A d i₀.val (C.Γ 0 x) e_x V a)) ∧
        (∀ (V₁ V₂ : ℝ × ℝ) (a₁ a₂ c₁ c₂ : ℝ),
          scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x (c₁ • V₁ + c₂ • V₂) (c₁ * a₁ + c₂ * a₂) =
            c₁ * scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x V₁ a₁ +
              c₂ * scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x V₂ a₂) ∧
        (m_cut ((A, i₀, z_lift, E, Y), x) ≤ M →
          ∀ (A' : ℝ) (z_lift' E' Y' : ℝ × ℝ) (χ' : ℝ)
            (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
            (x' : ℝ) (e_x' : ℝ × ℝ) (χ_x' : ℝ),
            0 < A' → x' ∈ Icc (-R) R →
            IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ' →
            (B_fam A').det * det2 E' Y' = 1 →
            chartIdx (A', i₀, z_lift', E', Y') = k →
            m_cut ((A', i₀, z_lift', E', Y'), x') ≤ M →
            IsScheduleRegular A' d (i₀, radianLiftProj (C'.Γ 0 x')) e_x' (deriv (C'.Γ 0) x') χ_x' →
            (B_fam A').det * det2 e_x' (deriv (C'.Γ 0) x') = 1 →
            let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
              iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
            let q₂' : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
              iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
            let d_arg : ℝ := |A' - A| + norm2 (z_lift' - z_lift) +
              norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂) + |x' - x|
            norm2 (e_x' - e_x) ≤ L_past k M * d_arg ∧
            |(B_fam A').det * det2 (curveCompSeq (B_fam A') C' 0 x') e_x' -
                (B_fam A).det * det2 (curveCompSeq (B_fam A) C 0 x) e_x| ≤
              L_past k M * d_arg) ∧
        (m_cut ((A, i₀, z_lift, E, Y), x) ≤ M →
          ∀ (A_seq : ℕ → ℝ) (z_seq E_seq Y_seq : ℕ → ℝ × ℝ) (χ_seq : ℕ → ℝ)
            (C_seq : ∀ n, CanonicalStableCurve (A_seq n) d i₀.val (z_seq n)
              (E_seq n) (Y_seq n) (B_fam (A_seq n)).det)
            (x_seq ρ_seq : ℕ → ℝ) (e_seq : ℕ → ℝ × ℝ) (χx_seq : ℕ → ℝ)
            (V : ℝ × ℝ) (a : ℝ) (K_lip : ℝ),
            (∀ n, 0 < A_seq n ∧ x_seq n ∈ Icc (-R) R ∧ ρ_seq n ≠ 0 ∧
              IsScheduleRegular (A_seq n) d (i₀, radianLiftProj (z_seq n))
                (E_seq n) (Y_seq n) (χ_seq n) ∧
              (B_fam (A_seq n)).det * det2 (E_seq n) (Y_seq n) = 1 ∧
              chartIdx (A_seq n, i₀, z_seq n, E_seq n, Y_seq n) = k ∧
              m_cut ((A_seq n, i₀, z_seq n, E_seq n, Y_seq n), x_seq n) ≤ M ∧
              IsScheduleRegular (A_seq n) d (i₀, radianLiftProj ((C_seq n).Γ 0 (x_seq n)))
                (e_seq n) (deriv ((C_seq n).Γ 0) (x_seq n)) (χx_seq n) ∧
              (B_fam (A_seq n)).det * det2 (e_seq n) (deriv ((C_seq n).Γ 0) (x_seq n)) = 1 ∧
              let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
                iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
              let q₂n : ℝ × ℝ := (iteratedDeriv 2 (fun s => ((C_seq n).Γ 0 s).1) 0,
                iteratedDeriv 2 (fun s => ((C_seq n).Γ 0 s).2) 0)
              |A_seq n - A| + norm2 (z_seq n - z_lift) +
                norm2 (deriv ((C_seq n).Γ 0) 0 - deriv (C.Γ 0) 0) +
                norm2 (q₂n - q₂) + |x_seq n - x| ≤ K_lip * |ρ_seq n|) →
            Tendsto ρ_seq atTop (𝓝 0) →
            Tendsto (fun n => (ρ_seq n)⁻¹ • ((C_seq n).Γ 0 (x_seq n) - C.Γ 0 x))
              atTop (𝓝 V) →
            Tendsto (fun n => (A_seq n - A) / (A * ρ_seq n)) atTop (𝓝 a) →
            Tendsto (fun n => det2 e_x (e_seq n) / ρ_seq n) atTop
              (𝓝 (scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x V a)))))

/-- `R24` (`809c18ebf72ec528`): outside a countable scale exclusion set `D_exc ⊆ (0, ∞)`
depending only on `γ > 1`, the logarithmic scale response `R_resp` is not a measurable
coboundary on any positive-area a.e.-invariant regular subset, and the unique subexponential
scale-variation solution `V_star` (`V^*_{j+1} = DF(z_j) V^*_j + A ∂_A F(z_j)`) admits no
finite first approximate derivative along canonical stable curves at `0` or a.e. argument. -/
def ScaleResponseObstructionProp : Prop :=
  ∀ (γ : ℝ), 1 < γ →
    ∃ D_exc : Set ℝ, D_exc.Countable ∧ D_exc ⊆ Ioi 0 ∧
      ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
        ∀ (A : ℝ), 0 < A → A ∉ D_exc →
          ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ)
            (R_resp : (Fin d.period × RadianTorus) → ℝ),
            Measurable V_star ∧ Measurable R_resp ∧
            -- (1) Inhomogeneous scale-variation recurrence on the regular set
            (∀ (z : Fin d.period × RadianTorus) (E Y : ℝ × ℝ) (χ : ℝ),
              IsScheduleRegular A d z E Y χ →
              V_star (scheduleMap A d z) =
                matApp (scheduleDerivMat A d z) (V_star z) +
                  (A * d.entry z.1.val * sineRad z.2.1, 0) ∧
              ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
                norm2 (V_star ((scheduleMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
                norm2 (V_star ((scheduleInvMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ))) ∧
            -- (2) `R_resp` is not a measurable coboundary `h ∘ F - h` on any positive-area
            -- a.e.-invariant regular subset
            (∀ (S : Set (Fin d.period × RadianTorus)),
              MeasurableSet S → 0 < scheduleArea d S →
              (∀ z ∈ S, ∃ E Y : ℝ × ℝ, ∃ χ : ℝ, IsScheduleRegular A d z E Y χ) →
              (∀ᵐ z ∂scheduleArea d, z ∈ S ↔ scheduleMap A d z ∈ S) →
              ¬ ∃ h : (Fin d.period × RadianTorus) → ℝ, Measurable h ∧
                ∀ᵐ z ∂(scheduleArea d).restrict S,
                  R_resp z = h (scheduleMap A d z) - h z) ∧
            -- (3) `V_star` has no finite first approximate derivative along canonical stable curves
            -- at `0` or at Lebesgue-a.e. real argument
            (∀ᵐ z ∂scheduleArea d,
              ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
                radianLiftProj z_lift = z.2 →
                IsScheduleRegular A d z E Y χ → det2 E Y = 1 →
                ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y 1,
                  (¬ ∃ w : ℝ × ℝ,
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 0 ∧
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 0) ∧
                  ∀ᵐ t ∂(volume : Measure ℝ),
                    ¬ ∃ w : ℝ × ℝ,
                      HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 t ∧
                      HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 t)

/-- A probability law `π` on pairs of labeled crossings `(X₁, X₂)` satisfying all three
hypotheses of `R11` (`b7a46724bc196070`): conditional crossing-volume absolute continuity
avoiding `D_exc`, simultaneous `Φ_r` (`r : ℚ`) and a.e.-`t` `S_t` invariance modulo date shifts,
and `π`-a.s. real-analytic matching matrix germ `L(t)` at `0` with `a₂ det L(t) = a₁`. -/
structure CrossingMatchLaw (γ : ℝ) (D_exc : Set ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  π : Measure Ω
  isProb : IsProbabilityMeasure π
  X₁ : Ω → LabeledCrossing γ
  X₂ : Ω → LabeledCrossing γ
  meas₁ : MeasurableCrossingRV X₁
  meas₂ : MeasurableCrossingRV X₂
  regular_and_scale :
    ∀ᵐ ω ∂π,
      (X₁ ω).label.scale ∉ D_exc ∧
      (X₂ ω).label.scale ∉ D_exc ∧
      (∃ χ₁ : ℝ, IsScheduleRegular (X₁ ω).label.scale (X₁ ω).label.schedule
        (X₁ ω).point (X₁ ω).E (X₁ ω).Y χ₁) ∧
      (∃ χ₂ : ℝ, IsScheduleRegular (X₂ ω).label.scale (X₂ ω).label.schedule
        (X₂ ω).point (X₂ ω).E (X₂ ω).Y χ₂)
  ac₁ : IsCrossingVolumeAC π X₁
  ac₂ : IsCrossingVolumeAC π X₂
  height_inv :
    ∀ (r : ℚ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet γ S →
      π { ω | (((X₁ ω).heightShift (r : ℝ)).encode,
        ((X₂ ω).heightShift (r : ℝ)).encode) ∈ S } =
        π { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S }
  stable_inv :
    ∀ᵐ t ∂(volume : Measure ℝ),
      ∃ X₁_t X₂_t : Ω → LabeledCrossing γ,
        MeasurableCrossingRV X₁_t ∧ MeasurableCrossingRV X₂_t ∧
        (∀ᵐ ω ∂π, IsCanonicalRecentering (X₁ ω) (X₁_t ω) t ∧
          IsCanonicalRecentering (X₂ ω) (X₂_t ω) t) ∧
        ∀ S : Set (CrossingCode × CrossingCode),
          MeasurableSet S → IsDateInvariantPairSet γ S →
          π { ω | ((X₁_t ω).encode, (X₂_t ω).encode) ∈ S } =
            π { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S }
  analytic_match :
    ∀ᵐ ω ∂π,
      ∃ (z₁_lift z₂_lift : ℝ × ℝ)
        (C₁ : CanonicalStableCurve (X₁ ω).label.scale (X₁ ω).label.schedule
          (X₁ ω).point.1.val z₁_lift (X₁ ω).E (X₁ ω).Y (X₁ ω).label.multiplier)
        (C₂ : CanonicalStableCurve (X₂ ω).label.scale (X₂ ω).label.schedule
          (X₂ ω).point.1.val z₂_lift (X₂ ω).E (X₂ ω).Y (X₂ ω).label.multiplier)
        (δ : ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        radianLiftProj z₁_lift = (X₁ ω).point.2 ∧
        radianLiftProj z₂_lift = (X₂ ω).point.2 ∧
        0 < δ ∧
        (∀ i j : Fin 2, AnalyticAt ℝ (fun t => L t i j) 0) ∧
        (∀ t ∈ Ioo (-δ) δ,
          (X₂ ω).label.multiplier * (L t).det = (X₁ ω).label.multiplier) ∧
        matApp (L 0) (X₁ ω).E = (X₂ ω).E ∧
        matApp (L 0) (X₁ ω).Y = (X₂ ω).Y ∧
        ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
          ∃ (E₁_t E₂_t : ℝ × ℝ) (χ₁_t χ₂_t : ℝ),
            (X₁ ω).label.multiplier * det2 E₁_t (deriv (C₁.Γ 0) t) = 1 ∧
            (X₂ ω).label.multiplier * det2 E₂_t (deriv (C₂.Γ 0) t) = 1 ∧
            IsScheduleRegular (X₁ ω).label.scale (X₁ ω).label.schedule
              ((X₁ ω).point.1, radianLiftProj (C₁.Γ 0 t)) E₁_t (deriv (C₁.Γ 0) t) χ₁_t ∧
            IsScheduleRegular (X₂ ω).label.scale (X₂ ω).label.schedule
              ((X₂ ω).point.1, radianLiftProj (C₂.Γ 0 t)) E₂_t (deriv (C₂.Γ 0) t) χ₂_t ∧
            matApp (L t) E₁_t = E₂_t ∧
            matApp (L t) (deriv (C₁.Γ 0) t) = deriv (C₂.Γ 0) t

/-- `R11` (`b7a46724bc196070`): variable-label matching rigidity — for every `γ > 1`, outside a
countable scale exclusion set `D_exc ⊆ (0, ∞)`, every `M : CrossingMatchLaw γ D_exc` satisfies
`(schedule₁, scale₁, multiplier₁) = (schedule₂, scale₂, multiplier₂)` almost surely. -/
def VariableLabelRigidityProp : Prop :=
  ∀ (γ : ℝ), 1 < γ →
    ∃ D_exc : Set ℝ, D_exc.Countable ∧ D_exc ⊆ Ioi 0 ∧
      ∀ (M : CrossingMatchLaw γ D_exc),
        ∀ᵐ ω ∂M.π,
          (M.X₁ ω).label.schedule = (M.X₂ ω).label.schedule ∧
          (M.X₁ ω).label.scale = (M.X₂ ω).label.scale ∧
          (M.X₁ ω).label.multiplier = (M.X₂ ω).label.multiplier

/-! ## 10. Track 6 & Track 7 (`SmallParameterStandardMap/Excursions/`, `SmallParameterStandardMap/TwoPeak/`): `R04`–`R07`, `R12`–`R18` -/

/-- A stationary two-sided `SL(2, ℝ)` matrix path process with uniform exponential
log-norm tail (`R04`, `R05`, `R12`). -/
structure StationarySL2Process where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  isProb : IsProbabilityMeasure μ
  shift : Ω → Ω
  shift_mp : MeasurePreserving shift μ μ
  stepMat : Ω → Matrix (Fin 2) (Fin 2) ℝ
  det_one : ∀ᵐ ω ∂μ, (stepMat ω).det = 1
  stepBound : Ω → ℝ
  bound_ge_two : ∀ᵐ ω ∂μ, 2 ≤ stepBound ω
  norm_le_bound : ∀ᵐ ω ∂μ, eucOpNorm (stepMat ω) ≤ stepBound ω
  tailC : ℝ
  tailc : ℝ
  tail_pos : 0 < tailC ∧ 0 < tailc
  log_tail : ∀ t : ℝ, 0 ≤ t →
    (μ { ω | t < Real.log (stepBound ω) }).toReal ≤ tailC * Real.exp (-tailc * t)

/-- `R04` (`a478c34638a66acf`): stationary excursion crossing identity measuring
exponent loss `L = (ℓ_* - ℓ) / 2` via unpaired width integrals `W_± = (inf_{i ≥ 1} H_{±i})_+`. -/
def StationaryExcursionLossProp : Prop :=
  ∀ (P : StationarySL2Process) (H : P.Ω → ℤ → ℝ) (χ : P.Ω → ℝ) (v : P.Ω → ℝ),
    (∀ ω, H ω 0 = 0) →
    (∀ ω n i, H (P.shift^[n] ω) i = H ω (i + n) - H ω n) →
    (∀ ω (i : ℕ), |H ω (i + 1 : ℤ) - H ω (i : ℤ)| ≤ Real.log (P.stepBound (P.shift^[i] ω))) →
    Integrable (fun ω => H ω 1) P.μ →
    Integrable χ P.μ →
    (∀ᵐ ω ∂P.μ, |v ω| = χ ω) →
    (∀ᵐ ω ∂P.μ,
      Tendsto (fun n : ℕ => H ω n / (n : ℝ)) atTop (𝓝 (v ω)) ∧
      Tendsto (fun n : ℕ => H ω (-(n : ℤ)) / (-(n : ℝ))) atTop (𝓝 (v ω))) →
    (∫ ω, H ω 1 ∂P.μ = ∫ ω, v ω ∂P.μ) →
    let Wp := fun ω => max 0 (⨅ i : ℕ, H ω (i + 1 : ℤ))
    let Wm := fun ω => max 0 (⨅ i : ℕ, H ω (-(i + 1 : ℤ)))
    Integrable Wp P.μ ∧ Integrable Wm P.μ →
    (∫ ω, Wp ω ∂P.μ = ∫ ω, max 0 (v ω) ∂P.μ) ∧
    (∫ ω, Wm ω ∂P.μ = ∫ ω, max 0 (-v ω) ∂P.μ) ∧
    (∫ ω, Wp ω ∂P.μ + ∫ ω, Wm ω ∂P.μ = ∫ ω, χ ω ∂P.μ)

/-- Relative entropy `D(ρ ‖ π) = ∫ f log f dπ` (for `f = dρ/dπ`) in `ℝ≥0∞`. -/
noncomputable def klDiv {α : Type*} [MeasurableSpace α] (ρ π : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((ρ.rnDeriv π x).toReal * Real.log (ρ.rnDeriv π x).toReal) ∂π

/-- Finite Shannon entropy `H(A) = -∑_a p(a) log p(a)` (natural logarithms). -/
noncomputable def finEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ a : α, p a * Real.log (p a)

/-- Consistent genuine two-sided section orbit `(orb, h, e)` with `h 0 = 0`, unit-vector cocycle
`DR(orb t) e_t = exp(h_{t+1} - h_t) e_{t+1}`, and one-step holomorphic forward/inverse lift branches
on the reciprocal step-bound ball tracking nearby real section points (`R18` Sec 1, `R22` item 1). -/
def IsConsistentSectionOrbit {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (orb : ℤ → Torus) (h : ℤ → ℝ) (e : ℤ → ℝ × ℝ) : Prop :=
  h 0 = 0 ∧
  ∀ t : ℤ,
    orb t ∈ F.goodCarrier k ∧
    orb t ∈ (F.sec k).carrier ∧
    orb (t + 1) = (F.sec k).returnMap (orb t) ∧
    ((F.sec k).returnDeriv (orb t)).det = 1 ∧
    norm2 (e t) = 1 ∧
    matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp (h (t + 1) - h t) • e (t + 1) ∧
    let Bz := (F.sec k).stepBound (orb t)
    let r := Bz⁻¹
    let r2 := (2 * Bz ^ 2)⁻¹
    let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
    let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 }
    let x₀ : ℝ := F.phaseLift k (orb t)
    let w₀ : ℝ := (F.sec k).energy (orb t)
    let sh₀ : Bool := (F.sec k).sheet (orb t)
    2 ≤ Bz ∧
    (∃ m_step : ℤ,
      F.sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ)) =
        (((F.phaseLift k (orb (t + 1)) + (m_step : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy (orb (t + 1)) : ℝ) : ℂ))) ∧
    (∀ z' ∈ F.goodCarrier k,
      (F.sec k).sheet z' = sh₀ →
      0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy (orb (t + 1)) →
      ∀ m₀ : ℤ,
        let du : ℝ := F.phaseLift k z' + (m₀ : ℝ) - x₀
        let dv : ℝ := (F.sec k).energy z' - w₀
        du ^ 2 + dv ^ 2 < r ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet (orb (t + 1)) ∧
        ∃ m₁ : ℤ,
          F.sectionLiftStep k sh₀ (((x₀ + du : ℝ) : ℂ), ((w₀ + dv : ℝ) : ℂ)) =
            (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
             (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
    (∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ germFwd U_r ∧
      DifferentiableOn ℂ germInv U_r ∧
      (∀ ζ ∈ U_r,
        let base := F.sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ))
        let shifted := F.sectionLiftStep k sh₀ ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
        germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      germFwd (0, 0) = (0, 0) ∧
      germInv (0, 0) = (0, 0) ∧
      (∀ ζ ∈ U_r2,
        germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
        germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
        (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ germFwd ζ‖ ≤ Bz ∧ ‖fderiv ℂ germInv ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ,
        let w := matApp ((F.sec k).returnDeriv (orb t)) (u, v)
        fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
      (∀ u v : ℝ,
        let w := matApp ((F.sec k).returnDeriv (orb t))⁻¹ (u, v)
        fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))))

/-- Outward record bound starting at `o_start` in temporal direction `goNeg` (`true` for decreasing
dates, `false` for increasing dates), reaching `[0.97 ℓ_n, 1.02 ℓ_n]` with exponential contraction
`0.995`, transfer bound `1.005`, `(4/3)`-time bound, and polynomial step bounds (`R17` L36–41). -/
def IsOutwardRecordAt {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (orb : ℤ → Torus) (e_start : ℝ × ℝ) (o_start : ℤ) (goNeg : Bool) (ℓ_n C_B : ℝ) : Prop :=
  let dateOf (u : ℕ) : ℤ := if goNeg then o_start - (u : ℤ) else o_start + (u : ℤ)
  let T_out (u : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
    transferMat ((F.sec k).returnDeriv) orb o_start (dateOf u)
  let E_out (u : ℕ) : ℝ × ℝ := matApp (T_out u) e_start
  let P_rec (u : ℕ) : ℝ :=
    Finset.sup' (Finset.range (u + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩
      (fun v => -Real.log (norm2 (E_out v)))
  ∃ n_stop : ℕ,
    (97 / 100 : ℝ) * ℓ_n ≤ P_rec n_stop ∧ P_rec n_stop ≤ (102 / 100 : ℝ) * ℓ_n ∧
    ∀ u ≤ n_stop,
      norm2 (E_out u) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * P_rec u) ∧
      eucOpNorm (T_out u) ≤ C_B * Real.exp ((1005 / 1000 : ℝ) * P_rec u) ∧
      (u : ℝ) ≤ C_B * (2 + P_rec u) ^ (4 / 3 : ℝ) ∧
      (F.sec k).stepBound (orb (dateOf u)) ≤ C_B * (2 + (u : ℝ)) ^ C_B

/-- Scale-`m` local analytic displacement disk of radius `exp(-m^{0.9}) / M_max` and relative
transfer derivative error `exp(m^{0.9}) * M_max * |ζ|` on every segment `[t₁, t₂]` within
`W_const * m^{4/3}` dates of exterior `e_ext`, starting from any `a ∈ [t₁, t₂]` (`R17` L29/L71,
`R22` item 1, `R28` L37–38). -/
def HasScaleTransferDisks {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (orb : ℤ → Torus) (e_ext : ℤ) (W_const m_cut : ℝ) : Prop :=
  ∀ (m : ℝ), m_cut ≤ m →
    ∀ (t₁ t₂ a : ℤ) (h₁ : t₁ ≤ a) (h₂ : a ≤ t₂),
      ((t₁ - e_ext).natAbs : ℝ) ≤ W_const * m ^ (4 / 3 : ℝ) →
      ((t₂ - e_ext).natAbs : ℝ) ≤ W_const * m ^ (4 / 3 : ℝ) →
      let I_seg : Finset ℤ := Finset.Icc t₁ t₂
      let h_ne : I_seg.Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨h₁, h₂⟩⟩
      let M_max : ℝ :=
        Finset.sup' I_seg h_ne
          (fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) orb a i))
      let rad : ℝ := Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max
      let U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
      ∃ (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ ζ ∈ U_disk, Φ a ζ = ζ) ∧
        (∀ i ∈ I_seg,
          Φ i (0, 0) = (0, 0) ∧
          DifferentiableOn ℂ (Φ i) U_disk ∧
          (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_disk →
            (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
          (∀ ζ ∈ U_disk, ∀ w : ℂ × ℂ,
            fderiv ℂ (Φ i) ζ w =
              (DΦ i ζ 0 0 * w.1 + DΦ i ζ 0 1 * w.2,
               DΦ i ζ 1 0 * w.1 + DΦ i ζ 1 1 * w.2))) ∧
        (∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U_disk,
          let x₀ : ℂ := (F.phaseLift k (orb i) : ℂ)
          let w₀ : ℂ := ((F.sec k).energy (orb i) : ℂ)
          let sh₀ : Bool := (F.sec k).sheet (orb i)
          ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          let base := F.sectionLiftStep k sh₀ (x₀, w₀)
          let shifted := F.sectionLiftStep k sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
          Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
        (∀ i ∈ I_seg, ∀ ζ ∈ U_disk,
          let T_ai := transferMat ((F.sec k).returnDeriv) orb a i
          let ζ_norm := Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)
          ∀ p q : Fin 2,
            ‖DΦ i ζ p q - (T_ai p q : ℂ)‖ ≤
              eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * ζ_norm))

/-- Two-peak array and limiting exchangeable end-record realization produced by `R18`
(`d4658535e9cf25ae`, combining `R16` `0c711589bd000df5` and `R17` `48e65a15a063dc75` at trim
`δ = 1/32`, `ε = (L_* - ℓ)/16`, `p = 216` probes) under strict loss `L_{k_n} → ℓ < L_*`. -/
structure TwoPeakArrayRealization (d_plus d_minus h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (ks : ℕ → ℝ)
    (D_plus D_minus ℓ : ℝ) where
  sub : ℕ → ℕ
  strictMono_sub : StrictMono sub
  /-- Temporal orientation of the chosen positive-mass side: `true` if `P` is on the left
  (`dateP < 0 < dateQ`), `false` if `P` is on the right (`dateQ < 0 < dateP`). -/
  pOnLeft : Bool
  /-- Retained pair mass on the chosen temporal side `≥ (13 / 32) * ((L_* - ℓ) / 2) > 0`. -/
  retainedMass : ℝ
  retainedMass_ge :
    (13 / 32 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2) ≤ retainedMass
  retainedMass_pos : 0 < retainedMass
  /-- Uniform outward-record shape ratio `1 ≤ lam < 2` (`R12`, `R16`, `R17`). -/
  lam : ℝ
  lam_ge_one : 1 ≤ lam
  lam_lt_two : lam < 2
  /-- Coupled realization probability space carrying both the increasing prelimit square arrays
  along `ks (sub n)` (`R17`) and the limiting fresh anchor lists (`R16` Part 3, `R18`). -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  π : Measure Ω
  isProb : IsProbabilityMeasure π
  /-- Fresh lists of marked representatives `(s_pos i, P_mark i)` (from anchor column `(i+1, 0)`)
  and `(t_pos j, Q_mark j)` (from anchor row `(0, j+1)`), together with their recentered fresh
  intersection `(X, Z) = (S_{t_pos 0} (P_mark 0), S_{s_pos 0} (Q_mark 0))` (cell `(1, 1)`, i.e.
  `(2, 2)` in 1-based indexing) and per-row/per-column limiting actions `sP i, sQ j`. -/
  P_mark : ℕ → Ω → LabeledCrossing (D_minus / D_plus)
  Q_mark : ℕ → Ω → LabeledCrossing (D_minus / D_plus)
  s_pos : ℕ → Ω → ℝ
  t_pos : ℕ → Ω → ℝ
  X : Ω → LabeledCrossing (D_minus / D_plus)
  Z : Ω → LabeledCrossing (D_minus / D_plus)
  sP : ℕ → Ω → ℝ
  sQ : ℕ → Ω → ℝ
  /-- Left/right interval endpoints `(aL, bL), (aR, bR) ⊆ (-3, 3)` for the conditional uniform positions. -/
  aL : Ω → ℝ
  bL : Ω → ℝ
  aR : Ω → ℝ
  bR : Ω → ℝ
  meas_P : ∀ i, MeasurableCrossingRV (P_mark i)
  meas_Q : ∀ j, MeasurableCrossingRV (Q_mark j)
  meas_s : ∀ i, Measurable (s_pos i)
  meas_t : ∀ j, Measurable (t_pos j)
  meas_X : MeasurableCrossingRV X
  meas_Z : MeasurableCrossingRV Z
  meas_sP : ∀ i, Measurable (sP i)
  meas_sQ : ∀ j, Measurable (sQ j)
  meas_intervals : Measurable aL ∧ Measurable bL ∧ Measurable aR ∧ Measurable bR
  intervals_sub :
    ∀ᵐ ω ∂π, -3 ≤ aL ω ∧ aL ω < bL ω ∧ bL ω ≤ 3 ∧
      -3 ≤ aR ω ∧ aR ω < bR ω ∧ bR ω ≤ 3 ∧
      (∀ i, s_pos i ω ∈ Ioo (aL ω) (bL ω)) ∧
      (∀ j, t_pos j ω ∈ Ioo (aR ω) (bR ω))
  /-- Opposite-sign physical area multipliers `(∓ sP i / (2π)²)` vs `(± sQ j / (2π)²)` determined
  by `pOnLeft`, constant (`s > 0`) vs alternating `(1, D_- / D_+)` (`s < 0`) schedules, and
  shared labels `(P_mark 0 ω).label = (X ω).label`, `(Q_mark 0 ω).label = (Z ω).label`. -/
  action_labels :
    ∀ᵐ ω ∂π,
      (P_mark 0 ω).label = (X ω).label ∧
      (Q_mark 0 ω).label = (Z ω).label ∧
      (∀ i,
        sP i ω ≠ 0 ∧ |sP i ω| < C ∧
        (P_mark i ω).label.multiplier =
          (if pOnLeft then -1 else 1) * sP i ω / (2 * Real.pi) ^ 2 ∧
        (P_mark i ω).label.schedule =
          (if 0 < sP i ω then .constant else .alternating (D_minus / D_plus)) ∧
        ((P_mark i ω).label.scale = 2 * Real.pi * D_plus / |sP i ω| ∨
          (P_mark i ω).label.scale = 2 * Real.pi * D_minus / |sP i ω|)) ∧
      (∀ j,
        sQ j ω ≠ 0 ∧ |sQ j ω| < C ∧
        (Q_mark j ω).label.multiplier =
          (if pOnLeft then 1 else -1) * sQ j ω / (2 * Real.pi) ^ 2 ∧
        (Q_mark j ω).label.schedule =
          (if 0 < sQ j ω then .constant else .alternating (D_minus / D_plus)) ∧
        ((Q_mark j ω).label.scale = 2 * Real.pi * D_plus / |sQ j ω| ∨
          (Q_mark j ω).label.scale = 2 * Real.pi * D_minus / |sQ j ω|))
  /-- Lebesgue absolute continuity of every row/column limiting action law (so every countable
  scale exclusion set `D_exc ⊆ (0, ∞)` has zero probability across all marks). -/
  sP_ac : ∀ i, Measure.map (sP i) π ≪ (volume : Measure ℝ)
  sQ_ac : ∀ j, Measure.map (sQ j) π ≪ (volume : Measure ℝ)
  /-- Conditional crossing-volume absolute continuity and two-sided regularity of marks and cell `(X, Z)`. -/
  ac_P : ∀ i, IsCrossingVolumeAC π (P_mark i)
  ac_Q : ∀ j, IsCrossingVolumeAC π (Q_mark j)
  ac_X : IsCrossingVolumeAC π X
  ac_Z : IsCrossingVolumeAC π Z
  regular_marks_and_cell :
    ∀ᵐ ω ∂π,
      (∀ i, ∃ χ : ℝ, IsScheduleRegular (P_mark i ω).label.scale (P_mark i ω).label.schedule
        (P_mark i ω).point (P_mark i ω).E (P_mark i ω).Y χ) ∧
      (∀ j, ∃ χ : ℝ, IsScheduleRegular (Q_mark j ω).label.scale (Q_mark j ω).label.schedule
        (Q_mark j ω).point (Q_mark j ω).E (Q_mark j ω).Y χ) ∧
      IsCanonicalRecentering (P_mark 0 ω) (X ω) (t_pos 0 ω) ∧
      IsCanonicalRecentering (Q_mark 0 ω) (Z ω) (s_pos 0 ω)
  /-- Simultaneous `Φ_r` height invariance of `(X, Z)` (`R16`, `R18`, `R28` L53). -/
  height_inv :
    ∀ (r : ℝ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet (D_minus / D_plus) S →
      π { ω | (((X ω).heightShift r).encode, ((Z ω).heightShift r).encode) ∈ S } =
        π { ω | ((X ω).encode, (Z ω).encode) ∈ S }
  /-- Conditional on the common interval data `(aL, bL, aR, bR)`, the fresh position lists
  `(s_pos i)` and `(t_pos j)` are independent lists of independent uniforms on `(aL, bL)` and
  `(aR, bR)` (`R16` Part 3, `R25` L17, `R28` L61; no assumption of independence of a mark from
  its own position). -/
  positions_cond_uniform :
    ∀ (N : ℕ) (φ : ℝ × ℝ × ℝ × ℝ → ℝ)
      (ψ_s ψ_t : (Fin N → ℝ) → ℝ),
      Measurable φ → Measurable ψ_s → Measurable ψ_t →
      (∃ B_0 : ℝ, ∀ iv, |φ iv| ≤ B_0) →
      (∃ B_1 : ℝ, ∀ xs, |ψ_s xs| ≤ B_1 ∧ |ψ_t xs| ≤ B_1) →
      ∫ ω, φ (aL ω, bL ω, aR ω, bR ω) *
          ψ_s (fun i => s_pos i.val ω) * ψ_t (fun j => t_pos j.val ω) ∂π =
        ∫ ω, φ (aL ω, bL ω, aR ω, bR ω) *
          ((bL ω - aL ω) ^ (-(N : ℤ)) *
            ∫ xs in Set.pi Set.univ (fun _ : Fin N => Ioo (aL ω) (bL ω)), ψ_s xs) *
          ((bR ω - aR ω) ^ (-(N : ℤ)) *
            ∫ xt in Set.pi Set.univ (fun _ : Fin N => Ioo (aR ω) (bR ω)), ψ_t xt) ∂π
  /-- Separate finite-permutation exchangeability of the marked lists jointly with `(aL, bL, aR, bR)`. -/
  exchangeable_marks :
    ∀ (N : ℕ) (σ τ : Equiv.Perm (Fin N))
      (S : Set ((ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × CrossingCode) × (Fin N → ℝ × CrossingCode))),
      MeasurableSet S →
      π { ω | ((aL ω, bL ω, aR ω, bR ω),
        (fun i => (s_pos (σ i).val ω, (P_mark (σ i).val ω).encode)),
        (fun j => (t_pos (τ j).val ω, (Q_mark (τ j).val ω).encode))) ∈ S } =
      π { ω | ((aL ω, bL ω, aR ω, bR ω),
        (fun i => (s_pos i.val ω, (P_mark i.val ω).encode)),
        (fun j => (t_pos j.val ω, (Q_mark j.val ω).encode))) ∈ S }
  /-- Prelimit genuine two-peak orbit-array realization along `F.sec (ks (sub n))` (`R16` + `R17` + `R18`,
  with `p = 216` tiny `P`-probes and growing `X`-probes at `X_n = (99 / 100) * x_n`), supplying all
  central-disk, axis-move, probe, and outward-record hypotheses of `R19`–`R22`. -/
  arrSize : ℕ → ℕ
  tendsto_arrSize : Tendsto arrSize atTop atTop
  D_band : ℕ → Ω → ℝ
  b_edge : ℕ → Ω → ℝ
  x_off : ℕ → Ω → ℝ
  mainOrb : ℕ → ℕ → ℕ → Ω → ℤ → Torus
  mainH : ℕ → ℕ → ℕ → Ω → ℤ → ℝ
  mainVec : ℕ → ℕ → ℕ → Ω → ℤ → ℝ × ℝ
  dateP : ℕ → ℕ → ℕ → Ω → ℤ
  dateQ : ℕ → ℕ → ℕ → Ω → ℤ
  extP_x : ℕ → ℕ → ℕ → Ω → ℤ
  extQ_x : ℕ → ℕ → ℕ → Ω → ℤ
  extP_X : ℕ → ℕ → ℕ → Ω → ℤ
  extQ_X : ℕ → ℕ → ℕ → Ω → ℤ
  axisP : ℕ → Ω → ℝ × ℝ
  axisQ : ℕ → Ω → ℝ × ℝ
  t_move : ℕ → ℕ → ℕ → Ω → ℝ
  s_move : ℕ → ℕ → ℕ → Ω → ℝ
  probeOrbP_X : ℕ → ℕ → ℕ → ℕ → Ω → ℤ → Torus
  probeHP_X : ℕ → ℕ → ℕ → ℕ → Ω → ℤ → ℝ
  probeVecP_X : ℕ → ℕ → ℕ → ℕ → Ω → ℤ → ℝ × ℝ
  probeExtP_X : ℕ → ℕ → ℕ → ℕ → Ω → ℤ
  probeOrbQ_X : ℕ → ℕ → ℕ → ℕ → Ω → ℤ → Torus
  probeHQ_X : ℕ → ℕ → ℕ → ℕ → Ω → ℤ → ℝ
  probeVecQ_X : ℕ → ℕ → ℕ → ℕ → Ω → ℤ → ℝ × ℝ
  probeExtQ_X : ℕ → ℕ → ℕ → ℕ → Ω → ℤ
  probeParamP_X : ℕ → ℕ → ℕ → ℕ → Ω → ℝ
  probeParamQ_X : ℕ → ℕ → ℕ → ℕ → Ω → ℝ
  probeLimP_X : ℕ → ℕ → ℕ → Ω → ℝ
  probeLimQ_X : ℕ → ℕ → ℕ → Ω → ℝ
  tinyOrbP : ℕ → ℕ → ℕ → Fin 216 → Ω → ℤ → Torus
  tinyH : ℕ → ℕ → ℕ → Fin 216 → Ω → ℤ → ℝ
  tinyVecP : ℕ → ℕ → ℕ → Fin 216 → Ω → ℤ → ℝ × ℝ
  tinyExtP : ℕ → ℕ → ℕ → Fin 216 → Ω → ℤ
  tinyExtQ : ℕ → ℕ → ℕ → Fin 216 → Ω → ℤ
  tinyParam : ℕ → ℕ → ℕ → Fin 216 → Ω → ℝ
  prelimit_two_peak_laws :
    ∀ (M_idx : ℕ),
      ∀ᵐ ω ∂π,
        Tendsto (fun n => D_band n ω) atTop atTop ∧
        (∀ r ≤ M_idx, ∀ c ≤ M_idx,
          (1 ≤ r → Tendsto (fun n => s_move n r c ω) atTop (𝓝 (s_pos (r - 1) ω))) ∧
          (1 ≤ c → Tendsto (fun n => t_move n r c ω) atTop (𝓝 (t_pos (c - 1) ω))) ∧
          (∀ u ≤ M_idx,
            probeLimP_X r c u ω ≠ 0 ∧ probeLimQ_X r c u ω ≠ 0 ∧
            Tendsto (fun n => probeParamP_X n r c u ω) atTop (𝓝 (probeLimP_X r c u ω)) ∧
            Tendsto (fun n => probeParamQ_X n r c u ω) atTop (𝓝 (probeLimQ_X r c u ω))) ∧
          (∀ u₁ ≤ M_idx, ∀ u₂ ≤ M_idx, u₁ ≠ u₂ →
            probeLimP_X r c u₁ ω ≠ probeLimP_X r c u₂ ω ∧
            probeLimQ_X r c u₁ ω ≠ probeLimQ_X r c u₂ ω) ∧
          (∀ l : Fin 215,
            Tendsto (fun n =>
              |tinyParam n r c ⟨l.val, Nat.lt_trans l.isLt (by omega)⟩ ω| /
                |tinyParam n r c ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ ω|) atTop atTop)) ∧
        -- Anchor exterior records `(i + 1, 0)` at `extP_x` and `(0, j + 1)` at `extQ_x` converge
        -- to `P_mark i ω` and `Q_mark j ω` in the inward `pOnLeft` action frames (`R18` L103–109, `R28` L47–60)
        (∀ i < M_idx,
          ∃ sh₀ : Bool,
            let sh_in : Bool := if pOnLeft then sh₀ else (if 0 < sP i ω then sh₀ else !sh₀)
            (∀ᶠ n in atTop,
              let k := ks (sub n)
              (F.sec k).sheet (mainOrb n (i + 1) 0 ω (extP_x n (i + 1) 0 ω)) = sh₀) ∧
            (P_mark i ω).label.scale =
              2 * Real.pi * (if 0 < sP i ω then sheetD D_plus D_minus sh_in else D_plus) /
                |sP i ω| ∧
            (P_mark i ω).point.1.val = (if 0 < sP i ω then 0 else if sh_in then 0 else 1) ∧
            Tendsto (fun n =>
              let k := ks (sub n)
              let z := mainOrb n (i + 1) 0 ω (extP_x n (i + 1) 0 ω)
              (F.sec k).action (h_mult k) z)
              atTop (𝓝 (sP i ω)) ∧
            Tendsto (fun n =>
              let k := ks (sub n)
              let oP := extP_x n (i + 1) 0 ω
              let z := mainOrb n (i + 1) 0 ω oP
              let s := (F.sec k).action (h_mult k) z
              let qr := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
              let pr := qr - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)
              if pOnLeft then ((qr : RadianCircle), (pr : RadianCircle))
              else (-(pr : RadianCircle), -(qr : RadianCircle)))
              atTop (𝓝 (P_mark i ω).point.2) ∧
            Tendsto (fun n =>
              let k := ks (sub n)
              let oP := extP_x n (i + 1) 0 ω
              let z := mainOrb n (i + 1) 0 ω oP
              let s := (F.sec k).action (h_mult k) z
              let B_in := if pOnLeft then actionFrame s else actionFrame s * reversalFrame
              Real.exp (mainH n (i + 1) 0 ω oP + x_off n ω) •
                matApp B_in⁻¹ (mainVec n (i + 1) 0 ω oP))
              atTop (𝓝 (P_mark i ω).E)) ∧
        (∀ j < M_idx,
          ∃ sh₀ : Bool,
            let sh_in : Bool := if pOnLeft then (if 0 < sQ j ω then sh₀ else !sh₀) else sh₀
            (∀ᶠ n in atTop,
              let k := ks (sub n)
              (F.sec k).sheet (mainOrb n 0 (j + 1) ω (extQ_x n 0 (j + 1) ω)) = sh₀) ∧
            (Q_mark j ω).label.scale =
              2 * Real.pi * (if 0 < sQ j ω then sheetD D_plus D_minus sh_in else D_plus) /
                |sQ j ω| ∧
            (Q_mark j ω).point.1.val = (if 0 < sQ j ω then 0 else if sh_in then 0 else 1) ∧
            Tendsto (fun n =>
              let k := ks (sub n)
              let z := mainOrb n 0 (j + 1) ω (extQ_x n 0 (j + 1) ω)
              (F.sec k).action (h_mult k) z)
              atTop (𝓝 (sQ j ω)) ∧
            Tendsto (fun n =>
              let k := ks (sub n)
              let oQ := extQ_x n 0 (j + 1) ω
              let z := mainOrb n 0 (j + 1) ω oQ
              let s := (F.sec k).action (h_mult k) z
              let qr := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
              let pr := qr - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)
              if pOnLeft then (-(pr : RadianCircle), -(qr : RadianCircle))
              else ((qr : RadianCircle), (pr : RadianCircle)))
              atTop (𝓝 (Q_mark j ω).point.2) ∧
            Tendsto (fun n =>
              let k := ks (sub n)
              let oQ := extQ_x n 0 (j + 1) ω
              let z := mainOrb n 0 (j + 1) ω oQ
              let s := (F.sec k).action (h_mult k) z
              let B_in := if pOnLeft then actionFrame s * reversalFrame else actionFrame s
              Real.exp (mainH n 0 (j + 1) ω oQ + x_off n ω) •
                matApp B_in⁻¹ (mainVec n 0 (j + 1) ω oQ))
              atTop (𝓝 (Q_mark j ω).E)) ∧
        ∃ (C_B c_vel : ℝ) (n₀ : ℕ), 1 ≤ C_B ∧ 0 < c_vel ∧ ∀ n ≥ n₀,
          M_idx < arrSize n ∧
          1 ≤ D_band n ω ∧ D_band n ω ≤ b_edge n ω ∧ b_edge n ω < 2 * D_band n ω ∧
          (1 / 32 : ℝ) * D_band n ω ≤ min (x_off n ω) (b_edge n ω - x_off n ω) ∧
          norm2 (axisP n ω) = 1 ∧ norm2 (axisQ n ω) = 1 ∧
          (∀ r ≤ M_idx, t_move n r 0 ω = 0) ∧
          (∀ c ≤ M_idx, s_move n 0 c ω = 0) ∧
          (∀ r ≤ M_idx, ∀ c ≤ M_idx,
            let k := ks (sub n)
            let orb := mainOrb n r c ω
            let h := mainH n r c ω
            let e := mainVec n r c ω
            let tP := dateP n r c ω
            let tQ := dateQ n r c ω
            let oP := extP_x n r c ω
            let oQ := extQ_x n r c ω
            let aP := extP_X n r c ω
            let aQ := extQ_X n r c ω
            let X_off := (99 / 100 : ℝ) * x_off n ω
            let ℓ_n := b_edge n ω - x_off n ω
            let W_zP : ℝ × ℝ :=
              matApp (transferMat ((F.sec k).returnDeriv) orb tP 0)
                ((Real.exp (-(h tP)) / det2 (e tP) (axisP n ω)) • axisP n ω)
            let W_zQ : ℝ × ℝ :=
              matApp (transferMat ((F.sec k).returnDeriv) orb tQ 0)
                ((Real.exp (-(h tQ)) / det2 (e tQ) (axisQ n ω)) • axisQ n ω)
            let orb00 := mainOrb n 0 0 ω
            let h00 := mainH n 0 0 ω
            let e00 := mainVec n 0 0 ω
            let tP00 := dateP n 0 0 ω
            let tQ00 := dateQ n 0 0 ω
            let W_zP00 : ℝ × ℝ :=
              matApp (transferMat ((F.sec k).returnDeriv) orb00 tP00 0)
                ((Real.exp (-(h00 tP00)) / det2 (e00 tP00) (axisP n ω)) • axisP n ω)
            let W_zQ00 : ℝ × ℝ :=
              matApp (transferMat ((F.sec k).returnDeriv) orb00 tQ00 0)
                ((Real.exp (-(h00 tQ00)) / det2 (e00 tQ00) (axisQ n ω)) • axisQ n ω)
            IsConsistentSectionOrbit F k orb h e ∧
            tQ = tQ00 ∧
            (if pOnLeft then oP < aP ∧ aP < tP ∧ tP < 0 ∧ 0 < tQ ∧ tQ < aQ ∧ aQ < oQ
              else oQ < aQ ∧ aQ < tQ ∧ tQ < 0 ∧ 0 < tP ∧ tP < aP ∧ aP < oP) ∧
            |h tQ - b_edge n ω| ≤ (D_band n ω)⁻¹ ∧
            h tQ ≤ h tP ∧
            (1 / Real.sqrt 2 : ℝ) ≤ det2 (e tP) (axisP n ω) ∧
            (1 / Real.sqrt 2 : ℝ) ≤ det2 (e tQ) (axisQ n ω) ∧
            |det2 (e tP) (axisP n ω) - det2 (mainVec n r 0 ω (dateP n r 0 ω)) (axisP n ω)| ≤
              (D_band n ω)⁻¹ ∧
            |h tP - mainH n r 0 ω (dateP n r 0 ω)| ≤ (D_band n ω)⁻¹ ∧
            |det2 (e tQ) (axisQ n ω) - det2 (mainVec n 0 c ω tQ) (axisQ n ω)| ≤ (D_band n ω)⁻¹ ∧
            |h tQ - mainH n 0 c ω tQ| ≤ (D_band n ω)⁻¹ ∧
            -- Valley compatibility and common tag bounds (`R17` L35 & L52, `R21` L35–36)
            (F.sec k).sheet (orb 0) = (F.sec k).sheet (orb00 0) ∧
            (∃ m_val : ℤ,
              norm2 ((F.phaseLift k (orb 0) + (m_val : ℝ) - F.phaseLift k (orb00 0),
                (F.sec k).energy (orb 0) - (F.sec k).energy (orb00 0))) ≤ (D_band n ω)⁻¹) ∧
            norm2 (e 0 - e00 0) ≤ C_B * Real.exp (-Real.sqrt (D_band n ω)) ∧
            norm2 (W_zP - W_zP00) ≤ C_B * Real.exp (-Real.sqrt (D_band n ω)) ∧
            norm2 (W_zQ - W_zQ00) ≤ C_B * Real.exp (-Real.sqrt (D_band n ω)) ∧
            det2 W_zP W_zQ ≠ 0 ∧
            |Real.log (|det2 W_zP W_zQ|)| ≤ x_off n ω / (M_idx + 1000 : ℝ) + C_B ∧
            -- Exterior heights, running minima, and bounded exterior date shifts (`R17`, `R22` item 1)
            |h oP + x_off n ω| ≤ C_B ∧ |h oQ + x_off n ω| ≤ C_B ∧
            |h aP + X_off| ≤ C_B ∧ |h aQ + X_off| ≤ C_B ∧
            (∀ s : ℤ, min tP oP ≤ s → s ≤ max tP oP → h oP ≤ h s) ∧
            (∀ s : ℤ, min tQ oQ ≤ s → s ≤ max tQ oQ → h oQ ≤ h s) ∧
            (∀ s : ℤ, min tP aP ≤ s → s ≤ max tP aP → h aP ≤ h s) ∧
            (∀ s : ℤ, min tQ aQ ≤ s → s ≤ max tQ aQ → h aQ ≤ h s) ∧
            |(oP - extP_x n r 0 ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
            |(oQ - extQ_x n 0 c ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
            |(aP - extP_X n r 0 ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
            |(aQ - extQ_X n 0 c ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
            -- Step bounds relative to both `(oP, oQ)` and `(aP, aQ)` (`R17` L29, `R22` item 1)
            (∀ t : ℤ,
              (F.sec k).stepBound (orb t) ≤
                C_B * (2 + (min (t - oP).natAbs (t - oQ).natAbs : ℝ)) ^ C_B ∧
              (F.sec k).stepBound (orb t) ≤
                C_B * (2 + (min (t - aP).natAbs (t - aQ).natAbs : ℝ)) ^ C_B) ∧
            -- Shape (`1 ≤ lam < 2`), inner `[0, J]`, and end `(4/5)` bounds at both `x` and `X`
            (∀ t : ℤ, min (min 0 tP) oP ≤ t → t ≤ max (max 0 tP) oP →
              h t ≤ h tP + C_B ∧
              (∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
                x_off n ω + h t ≤ lam * (x_off n ω + h s) + C_B)) ∧
            (∀ t : ℤ, min (min 0 tQ) oQ ≤ t → t ≤ max (max 0 tQ) oQ →
              h t ≤ h tQ + C_B ∧
              (∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
                x_off n ω + h t ≤ lam * (x_off n ω + h s) + C_B)) ∧
            (∀ t : ℤ, min (min 0 tP) aP ≤ t → t ≤ max (max 0 tP) aP →
              h t ≤ h tP + C_B ∧
              (∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
                X_off + h t ≤ lam * (X_off + h s) + C_B)) ∧
            (∀ t : ℤ, min (min 0 tQ) aQ ≤ t → t ≤ max (max 0 tQ) aQ →
              h t ≤ h tQ + C_B ∧
              (∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
                X_off + h t ≤ lam * (X_off + h s) + C_B)) ∧
            (∀ t : ℤ, min 0 tP ≤ t → t ≤ max 0 tP →
              0 ≤ h t ∧ ∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
                h t ≤ 2 * h s + x_off n ω / 12 + C_B) ∧
            (∀ t : ℤ, min 0 tQ ≤ t → t ≤ max 0 tQ →
              0 ≤ h t ∧ ∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
                h t ≤ 2 * h s + x_off n ω / 12 + C_B) ∧
            (∀ t : ℤ, min oP oQ ≤ t → t ≤ max oP oQ →
              ((min (t - oP).natAbs (t - oQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
                x_off n ω + h t) ∧
            (∀ t : ℤ, min aP aQ ≤ t → t ≤ max aP aQ →
              ((min (t - aP).natAbs (t - aQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
                X_off + h t) ∧
            -- Scale-`m` analytic displacement transfer disks near all four exteriors (`R22` item 1)
            HasScaleTransferDisks F k orb oP ((M_idx + 1 : ℕ) : ℝ) C_B ∧
            HasScaleTransferDisks F k orb oQ ((M_idx + 1 : ℕ) : ℝ) C_B ∧
            HasScaleTransferDisks F k orb aP ((M_idx + 1 : ℕ) : ℝ) C_B ∧
            HasScaleTransferDisks F k orb aQ ((M_idx + 1 : ℕ) : ℝ) C_B ∧
            -- Exact row `P`-move & `O(e^{-196 D})` rounded column `Q`-move in section charts (`R16`/`R17`)
            (let zP := orb tP
             let zP0 := mainOrb n r 0 ω (dateP n r 0 ω)
             dateP n r 0 ω = tP ∧
             (F.sec k).sheet zP = (F.sec k).sheet zP0 ∧
             ∃ m_turn : ℤ,
               let dP := det2 (mainVec n r 0 ω tP) (axisP n ω)
               let disp := (Real.exp (-(mainH n r 0 ω tP) - x_off n ω) *
                 t_move n r c ω / dP) • axisP n ω
               (F.phaseLift k zP + (m_turn : ℝ) - F.phaseLift k zP0,
                (F.sec k).energy zP - (F.sec k).energy zP0) = disp) ∧
            (let zQ := orb tQ
             let zQ0 := mainOrb n 0 c ω tQ
             (F.sec k).sheet zQ = (F.sec k).sheet zQ0 ∧
             ∃ m_turn : ℤ,
               let dQ := det2 (mainVec n 0 c ω tQ) (axisQ n ω)
               let disp := (Real.exp (-(mainH n 0 c ω tQ) - x_off n ω) *
                 s_move n r c ω / dQ) • axisQ n ω
               norm2 ((F.phaseLift k zQ + (m_turn : ℝ) - F.phaseLift k zQ0,
                 (F.sec k).energy zQ - (F.sec k).energy zQ0) - disp) ≤
                 C_B * Real.exp (-196 * D_band n ω)) ∧
            -- `X`-probes (`u ≤ M_idx`) and `216` tiny `P`-probes (`R17` bullet 2, `R21` L34–43)
            (∀ u ≤ M_idx,
              let pOrbP := probeOrbP_X n r c u ω
              let pHP := probeHP_X n r c u ω
              let pVecP := probeVecP_X n r c u ω
              let pExtP := probeExtP_X n r c u ω
              let pOrbQ := probeOrbQ_X n r c u ω
              let pHQ := probeHQ_X n r c u ω
              let pVecQ := probeVecQ_X n r c u ω
              let pExtQ := probeExtQ_X n r c u ω
              IsConsistentSectionOrbit F k pOrbP pHP pVecP ∧
              IsConsistentSectionOrbit F k pOrbQ pHQ pVecQ ∧
              |pHP tP - h tP| ≤ (D_band n ω)⁻¹ ∧
              |det2 (pVecP tP) (axisP n ω) - det2 (e tP) (axisP n ω)| ≤ (D_band n ω)⁻¹ ∧
              |(pExtP - aP : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
              |pHP pExtP + X_off| ≤ C_B ∧ |pHP aP + X_off| ≤ C_B ∧
              |pHQ tQ - h tQ| ≤ (D_band n ω)⁻¹ ∧
              |det2 (pVecQ tQ) (axisQ n ω) - det2 (e tQ) (axisQ n ω)| ≤ (D_band n ω)⁻¹ ∧
              |(pExtQ - aQ : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
              |pHQ pExtQ + X_off| ≤ C_B ∧ |pHQ aQ + X_off| ≤ C_B ∧
              (F.sec k).sheet (pOrbP tP) = (F.sec k).sheet (orb tP) ∧
              (F.sec k).sheet (pOrbQ tQ) = (F.sec k).sheet (orb tQ) ∧
              (∃ m_turn : ℤ,
                let dP := det2 (e tP) (axisP n ω)
                let disp := (Real.exp (-(h tP) - X_off) * probeParamP_X n r c u ω / dP) • axisP n ω
                (F.phaseLift k (pOrbP tP) + (m_turn : ℝ) - F.phaseLift k (orb tP),
                 (F.sec k).energy (pOrbP tP) - (F.sec k).energy (orb tP)) = disp) ∧
              (∃ m_turn : ℤ,
                let dQ := det2 (e tQ) (axisQ n ω)
                let disp := (Real.exp (-(h tQ) - X_off) * probeParamQ_X n r c u ω / dQ) • axisQ n ω
                (F.phaseLift k (pOrbQ tQ) + (m_turn : ℝ) - F.phaseLift k (orb tQ),
                 (F.sec k).energy (pOrbQ tQ) - (F.sec k).energy (orb tQ)) = disp)) ∧
            (∀ l : Fin 216,
              let tOrb := tinyOrbP n r c l ω
              let th := tinyH n r c l ω
              let te := tinyVecP n r c l ω
              let toP := tinyExtP n r c l ω
              let toQ := tinyExtQ n r c l ω
              IsConsistentSectionOrbit F k tOrb th te ∧
              Real.exp (-1.8 * ℓ_n) ≤ |tinyParam n r c l ω| ∧
              |tinyParam n r c l ω| ≤ Real.exp (-1.6 * ℓ_n) ∧
              |th tP - h tP| ≤ (D_band n ω)⁻¹ ∧
              |det2 (te tP) (axisP n ω) - det2 (e tP) (axisP n ω)| ≤ (D_band n ω)⁻¹ ∧
              |th tQ - h tQ| ≤ (D_band n ω)⁻¹ ∧
              |det2 (te tQ) (axisQ n ω) - det2 (e tQ) (axisQ n ω)| ≤ (D_band n ω)⁻¹ ∧
              |(toP - oP : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
              |(toQ - oQ : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
              |th toP + x_off n ω| ≤ C_B ∧ |th toQ + x_off n ω| ≤ C_B ∧
              norm2 (te 0 - e 0) ≤ C_B * Real.exp (-Real.sqrt (D_band n ω)) ∧
              (∀ t : ℤ,
                (F.sec k).stepBound (tOrb t) ≤
                  C_B * (2 + (min (t - toP).natAbs (t - toQ).natAbs : ℝ)) ^ C_B) ∧
              (∀ t : ℤ, min (min 0 tP) toP ≤ t → t ≤ max (max 0 tP) toP →
                th t ≤ th tP + C_B ∧
                (∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
                  x_off n ω + th t ≤ lam * (x_off n ω + th s) + C_B)) ∧
              (∀ t : ℤ, min (min 0 tQ) toQ ≤ t → t ≤ max (max 0 tQ) toQ →
                th t ≤ th tQ + C_B ∧
                (∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
                  x_off n ω + th t ≤ lam * (x_off n ω + th s) + C_B)) ∧
              (∀ t : ℤ, min toP toQ ≤ t → t ≤ max toP toQ →
                ((min (t - toP).natAbs (t - toQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
                  x_off n ω + th t) ∧
              (F.sec k).sheet (tOrb tP) = (F.sec k).sheet (orb tP) ∧
              (∃ m_turn : ℤ,
                let dP := det2 (e tP) (axisP n ω)
                let disp := (Real.exp (-(h tP) - x_off n ω) *
                  tinyParam n r c l ω / dP) • axisP n ω
                (F.phaseLift k (tOrb tP) + (m_turn : ℝ) - F.phaseLift k (orb tP),
                 (F.sec k).energy (tOrb tP) - (F.sec k).energy (orb tP)) = disp) ∧
              (∀ t : ℤ, min tQ toQ ≤ t → t ≤ max tQ toQ →
                let dQ := det2 (te tQ) (axisQ n ω)
                let T_Qt := transferMat ((F.sec k).returnDeriv) tOrb tQ t
                norm2 (matApp T_Qt ((Real.exp (-(th tQ) - x_off n ω) / dQ) • axisQ n ω)) ≤
                  C_B * Real.exp (-c_vel * (x_off n ω + th t))) ∧
              IsOutwardRecordAt F k tOrb (te toP) toP pOnLeft ℓ_n C_B ∧
              IsOutwardRecordAt F k tOrb (te toQ) toQ (!pOnLeft) ℓ_n C_B ∧
              IsOutwardRecordAt F k tOrb (te oP) oP pOnLeft ℓ_n C_B ∧
              IsOutwardRecordAt F k tOrb (te oQ) oQ (!pOnLeft) ℓ_n C_B) ∧
            -- Outward records from both `oP` and `oQ` reaching `[0.97 ℓ_n, 1.02 ℓ_n]` (`R17` bullet 3)
            IsOutwardRecordAt F k orb (e oP) oP pOnLeft ℓ_n C_B ∧
            IsOutwardRecordAt F k orb (e oQ) oQ (!pOnLeft) ℓ_n C_B)

/-- `R18` (`d4658535e9cf25ae`): under `SplittingHypothesis`, `UniformSaddleDataProp`,
`FixedScheduleCurveTestProp`, `RegularProfilesProp`, and `VariableLabelRigidityProp`,
strict loss `L_{k_n} → ℓ < L_*` at the one-third resonance with distinct positive limiting
strengths `0 < D_+ < D_-` produces a genuine `TwoPeakArrayRealization`. -/
def StrictLossTwoPeakArraysProp : Prop :=
  UniformSaddleDataProp →
  FixedScheduleCurveTestProp →
  RegularProfilesProp →
  VariableLabelRigidityProp →
  ∀ (d_plus d_minus h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (ks : ℕ → ℝ) (D_plus D_minus ℓ : ℝ),
    SplittingHypothesis d_plus d_minus h_mult b →
    0 < C → 0 < D_plus → D_plus < D_minus →
    (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
    Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
    Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
    Tendsto (fun n => (F.sec (ks n)).meanExponent) atTop (𝓝 (ENNReal.ofReal ℓ)) →
    0 ≤ ℓ → ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C →
    Nonempty (TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)

/-! ## 11. Track 8 (`SmallParameterStandardMap/Convergence/`): `R19`–`R22`, `R25`–`R28` -/

/-- An exchangeable marked profile grid of polynomial degree `m ≥ 4` satisfying the hypotheses
of `R27` (`21e61dbd7a0debde`) outside a countable scale exclusion set `D_exc ⊆ (0, ∞)`. -/
structure MarkedProfileGrid (γ : ℝ) (D_exc : Set ℝ) where
  m : ℕ
  m_ge_four : 4 ≤ m
  R_bound : ℝ
  R_pos : 0 < R_bound
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  π : Measure Ω
  isProb : IsProbabilityMeasure π
  P_mark : ℕ → Ω → LabeledCrossing γ
  Q_mark : ℕ → Ω → LabeledCrossing γ
  s_pos : ℕ → Ω → ℝ
  t_pos : ℕ → Ω → ℝ
  X : Ω → LabeledCrossing γ
  Z : Ω → LabeledCrossing γ
  /-- Countable real-analytic invertible frame family `frameFamily k A` on `A ∈ (0, ∞)` and
  per-mark measurable frame indices `frameIdxP i`, `frameIdxQ j` (`R27` L13). -/
  frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  frameFamily_analytic :
    ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0)
  frameFamily_det_ne_zero : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0
  frameIdxP : ℕ → Ω → ℕ
  frameIdxQ : ℕ → Ω → ℕ
  aL : Ω → ℝ
  bL : Ω → ℝ
  aR : Ω → ℝ
  bR : Ω → ℝ
  meas_P : ∀ i, MeasurableCrossingRV (P_mark i)
  meas_Q : ∀ j, MeasurableCrossingRV (Q_mark j)
  meas_s : ∀ i, Measurable (s_pos i)
  meas_t : ∀ j, Measurable (t_pos j)
  meas_X : MeasurableCrossingRV X
  meas_Z : MeasurableCrossingRV Z
  meas_frameIdxP : ∀ i, Measurable (frameIdxP i)
  meas_frameIdxQ : ∀ j, Measurable (frameIdxQ j)
  meas_intervals : Measurable aL ∧ Measurable bL ∧ Measurable aR ∧ Measurable bR
  intervals_sub :
    ∀ᵐ ω ∂π, -R_bound ≤ aL ω ∧ aL ω < bL ω ∧ bL ω ≤ R_bound ∧
      -R_bound ≤ aR ω ∧ aR ω < bR ω ∧ bR ω ≤ R_bound ∧
      (∀ i, s_pos i ω ∈ Ioo (aL ω) (bL ω)) ∧
      (∀ j, t_pos j ω ∈ Ioo (aR ω) (bR ω))
  ac_P : ∀ i, IsCrossingVolumeAC π (P_mark i)
  ac_Q : ∀ j, IsCrossingVolumeAC π (Q_mark j)
  ac_X : IsCrossingVolumeAC π X
  ac_Z : IsCrossingVolumeAC π Z
  regular_and_scale :
    ∀ᵐ ω ∂π,
      (P_mark 0 ω).label = (X ω).label ∧
      (Q_mark 0 ω).label = (Z ω).label ∧
      (∀ i, (P_mark i ω).label.scale ∉ D_exc ∧
        (frameFamily (frameIdxP i ω) (P_mark i ω).label.scale).det =
          (P_mark i ω).label.multiplier ∧
        ∃ χ : ℝ, IsScheduleRegular (P_mark i ω).label.scale (P_mark i ω).label.schedule
          (P_mark i ω).point (P_mark i ω).E (P_mark i ω).Y χ) ∧
      (∀ j, (Q_mark j ω).label.scale ∉ D_exc ∧
        (frameFamily (frameIdxQ j ω) (Q_mark j ω).label.scale).det =
          (Q_mark j ω).label.multiplier ∧
        ∃ χ : ℝ, IsScheduleRegular (Q_mark j ω).label.scale (Q_mark j ω).label.schedule
          (Q_mark j ω).point (Q_mark j ω).E (Q_mark j ω).Y χ) ∧
      IsCanonicalRecentering (P_mark 0 ω) (X ω) (t_pos 0 ω) ∧
      IsCanonicalRecentering (Q_mark 0 ω) (Z ω) (s_pos 0 ω)
  height_inv :
    ∀ (r : ℝ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet γ S →
      π { ω | (((X ω).heightShift r).encode, ((Z ω).heightShift r).encode) ∈ S } =
        π { ω | ((X ω).encode, (Z ω).encode) ∈ S }
  /-- Conditional on the common interval data `(aL, bL, aR, bR)`, `(s_pos i)` and `(t_pos j)`
  are independent uniform lists on `(aL, bL)` and `(aR, bR)` (`R25` L17, `R27` L31). -/
  positions_cond_uniform :
    ∀ (N : ℕ) (φ : ℝ × ℝ × ℝ × ℝ → ℝ)
      (ψ_s ψ_t : (Fin N → ℝ) → ℝ),
      Measurable φ → Measurable ψ_s → Measurable ψ_t →
      (∃ B_0 : ℝ, ∀ iv, |φ iv| ≤ B_0) →
      (∃ B_1 : ℝ, ∀ xs, |ψ_s xs| ≤ B_1 ∧ |ψ_t xs| ≤ B_1) →
      ∫ ω, φ (aL ω, bL ω, aR ω, bR ω) *
          ψ_s (fun i => s_pos i.val ω) * ψ_t (fun j => t_pos j.val ω) ∂π =
        ∫ ω, φ (aL ω, bL ω, aR ω, bR ω) *
          ((bL ω - aL ω) ^ (-(N : ℤ)) *
            ∫ xs in Set.pi Set.univ (fun _ : Fin N => Ioo (aL ω) (bL ω)), ψ_s xs) *
          ((bR ω - aR ω) ^ (-(N : ℤ)) *
            ∫ xt in Set.pi Set.univ (fun _ : Fin N => Ioo (aR ω) (bR ω)), ψ_t xt) ∂π
  /-- Separate finite-permutation exchangeability of the marked lists (including per-mark frame
  indices) jointly with `(aL, bL, aR, bR)`. -/
  exchangeable_marks :
    ∀ (N : ℕ) (σ τ : Equiv.Perm (Fin N))
      (S : Set ((ℝ × ℝ × ℝ × ℝ) ×
        (Fin N → ℝ × ℕ × CrossingCode) × (Fin N → ℝ × ℕ × CrossingCode))),
      MeasurableSet S →
      π { ω | ((aL ω, bL ω, aR ω, bR ω),
        (fun i => (s_pos (σ i).val ω, frameIdxP (σ i).val ω, (P_mark (σ i).val ω).encode)),
        (fun j => (t_pos (τ j).val ω, frameIdxQ (τ j).val ω, (Q_mark (τ j).val ω).encode))) ∈ S } =
      π { ω | ((aL ω, bL ω, aR ω, bR ω),
        (fun i => (s_pos i.val ω, frameIdxP i.val ω, (P_mark i.val ω).encode)),
        (fun j => (t_pos j.val ω, frameIdxQ j.val ω, (Q_mark j.val ω).encode))) ∈ S }
  profileP : ℕ → Ω → ℝ → ℝ
  profileDerivP : ℕ → Ω → ℝ → ℝ
  profileQ : ℕ → Ω → ℝ → ℝ
  profileDerivQ : ℕ → Ω → ℝ → ℝ
  meas_profileP : ∀ i, Measurable (fun p : Ω × ℝ => profileP i p.1 p.2)
  meas_profileDerivP : ∀ i, Measurable (fun p : Ω × ℝ => profileDerivP i p.1 p.2)
  meas_profileQ : ∀ j, Measurable (fun p : Ω × ℝ => profileQ j p.1 p.2)
  meas_profileDerivQ : ∀ j, Measurable (fun p : Ω × ℝ => profileDerivQ j p.1 p.2)
  markProfile : (ℕ × CrossingCode) → ℝ → ℝ
  markProfileDeriv : (ℕ × CrossingCode) → ℝ → ℝ
  meas_markProfile : Measurable (fun p : (ℕ × CrossingCode) × ℝ => markProfile p.1 p.2)
  meas_markProfileDeriv : Measurable (fun p : (ℕ × CrossingCode) × ℝ => markProfileDeriv p.1 p.2)
  profile_from_mark :
    ∀ ω,
      (∀ i t, profileP i ω t = markProfile (frameIdxP i ω, (P_mark i ω).encode) t ∧
        profileDerivP i ω t = markProfileDeriv (frameIdxP i ω, (P_mark i ω).encode) t) ∧
      (∀ j s, profileQ j ω s = markProfile (frameIdxQ j ω, (Q_mark j ω).encode) s ∧
        profileDerivQ j ω s = markProfileDeriv (frameIdxQ j ω, (Q_mark j ω).encode) s)
  profile_is_canonical :
    ∀ᵐ ω ∂π,
      (∀ i, ∃ (z_lift : ℝ × ℝ)
        (C_i : CanonicalStableCurve (P_mark i ω).label.scale (P_mark i ω).label.schedule
          (P_mark i ω).point.1.val z_lift (P_mark i ω).E (P_mark i ω).Y
          (P_mark i ω).label.multiplier),
        let B_L := frameFamily (frameIdxP i ω) (P_mark i ω).label.scale
        radianLiftProj z_lift = (P_mark i ω).point.2 ∧
        ∀ᵐ t ∂(volume : Measure ℝ),
          HasApproxDerivAt (profileP i ω) (profileDerivP i ω t) t ∧
          ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
            B_L.det * det2 E_t (deriv (C_i.Γ 0) t) = 1 ∧
            IsScheduleRegular (P_mark i ω).label.scale (P_mark i ω).label.schedule
              ((P_mark i ω).point.1, radianLiftProj (C_i.Γ 0 t)) E_t (deriv (C_i.Γ 0) t) χ_t ∧
            profileP i ω t =
              B_L.det * det2 (curveCompSeq B_L C_i 0 t) E_t + curveShearSeries B_L C_i t) ∧
      (∀ j, ∃ (z_lift : ℝ × ℝ)
        (C_j : CanonicalStableCurve (Q_mark j ω).label.scale (Q_mark j ω).label.schedule
          (Q_mark j ω).point.1.val z_lift (Q_mark j ω).E (Q_mark j ω).Y
          (Q_mark j ω).label.multiplier),
        let B_R := frameFamily (frameIdxQ j ω) (Q_mark j ω).label.scale
        radianLiftProj z_lift = (Q_mark j ω).point.2 ∧
        ∀ᵐ s ∂(volume : Measure ℝ),
          HasApproxDerivAt (profileQ j ω) (profileDerivQ j ω s) s ∧
          ∃ (E_s : ℝ × ℝ) (χ_s : ℝ),
            B_R.det * det2 E_s (deriv (C_j.Γ 0) s) = 1 ∧
            IsScheduleRegular (Q_mark j ω).label.scale (Q_mark j ω).label.schedule
              ((Q_mark j ω).point.1, radianLiftProj (C_j.Γ 0 s)) E_s (deriv (C_j.Γ 0) s) χ_s ∧
            profileQ j ω s =
              B_R.det * det2 (curveCompSeq B_R C_j 0 s) E_s + curveShearSeries B_R C_j s)
  grid_polynomial_eq :
    ∀ᵐ ω ∂π,
      ∃ (p_poly q_poly L_poly : Fin (m + 2) → Polynomial ℝ),
        (∀ i, (p_poly i).natDegree ≤ m ∧ (q_poly i).natDegree ≤ m ∧ (L_poly i).natDegree ≤ m) ∧
        ∀ i j : Fin (m + 2),
          profileP i.val ω (t_pos j.val ω) + (p_poly i).eval (t_pos j.val ω) =
            profileQ j.val ω (s_pos i.val ω) + (q_poly j).eval (s_pos i.val ω) ∧
          profileDerivP i.val ω (t_pos j.val ω) +
              (Polynomial.derivative (p_poly i)).eval (t_pos j.val ω) =
            profileDerivQ j.val ω (s_pos i.val ω) +
              (Polynomial.derivative (q_poly j)).eval (s_pos i.val ω) +
              (L_poly j).eval (s_pos i.val ω)

/-- `R22` (`30f2d9e1504c6aea`, combining `R19`–`R21` and `R23`): central block disks and single-arm
analytic motions upgrade any `TwoPeakArrayRealization` (outside any countable scale exclusion set
`D_all ⊆ (0, ∞)`) to a degree-`m` (`m ≥ 4`) `MarkedProfileGrid`. -/
def CentralDiskProfileJetsProp : Prop :=
  RegularProfilesProp →
  ∀ (d_plus d_minus h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (ks : ℕ → ℝ) (D_plus D_minus ℓ : ℝ),
    SplittingHypothesis d_plus d_minus h_mult b →
    0 < C → 0 < D_plus → D_plus < D_minus →
    (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
    Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
    Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
    ∀ (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
      (D_all : Set ℝ),
      D_all.Countable → D_all ⊆ Ioi 0 →
      ∃ (G : MarkedProfileGrid (D_minus / D_plus) D_all) (f : T.Ω → G.Ω),
        @Measurable T.Ω G.Ω T.mΩ G.mΩ f ∧
        @MeasurePreserving T.Ω G.Ω T.mΩ G.mΩ f T.π G.π ∧
        ∀ ω, G.X (f ω) = T.X ω ∧ G.Z (f ω) = T.Z ω

/-- `R27` (`21e61dbd7a0debde`): assuming `UniformSaddleDataProp`, `FixedScheduleCurveTestProp`,
`RegularProfilesProp`, and `ScaleResponseObstructionProp`, for every `γ > 1` there is a countable
scale exclusion set `D_exc ⊆ (0, ∞)` such that every `G : MarkedProfileGrid γ D_all` (`D_exc ⊆ D_all`)
upgrades `(G.X, G.Z)` under `G.π` to a simultaneous `(Φ_r, S_x)`-invariant `CrossingMatchLaw`. -/
def TwoPeakGridMatchingProp : Prop :=
  UniformSaddleDataProp →
  FixedScheduleCurveTestProp →
  RegularProfilesProp →
  ScaleResponseObstructionProp →
  ∀ (γ : ℝ), 1 < γ →
    ∃ D_exc : Set ℝ, D_exc.Countable ∧ D_exc ⊆ Ioi 0 ∧
      ∀ (D_all : Set ℝ), D_exc ⊆ D_all →
        ∀ (G : MarkedProfileGrid γ D_all),
          ∃ (M : CrossingMatchLaw γ D_all) (f : G.Ω → M.Ω),
            @Measurable G.Ω M.Ω G.mΩ M.mΩ f ∧
            @MeasurePreserving G.Ω M.Ω G.mΩ M.mΩ f G.π M.π ∧
            ∀ ω, M.X₁ (f ω) = G.X ω ∧ M.X₂ (f ω) = G.Z ω

/-- `R28` (`acdbbff48b1571fa`): convergence of the mean return exponent
`lim_{n → ∞} L_{k_n} = L_*(D_+, D_-, C)` along every sequence `k_n ↓ 0` with
distinct positive limiting strengths `0 < D_+ < D_-`. -/
def MeanReturnExponentConvergenceProp : Prop :=
  FiniteWindowLimsupProp →
  UniformSaddleDataProp →
  FixedScheduleCurveTestProp →
  RegularProfilesProp →
  ScaleResponseObstructionProp →
  VariableLabelRigidityProp →
  StrictLossTwoPeakArraysProp →
  CentralDiskProfileJetsProp →
  TwoPeakGridMatchingProp →
  ∀ (d_plus d_minus h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (ks : ℕ → ℝ) (D_plus D_minus : ℝ),
    SplittingHypothesis d_plus d_minus h_mult b →
    0 < C → 0 < D_plus → D_plus < D_minus →
    (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
    Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
    Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
    Tendsto (fun n => (F.sec (ks n)).meanExponent) atTop
      (𝓝 (limitingMeanExponent D_plus D_minus C))

end SmallParameterStandardMap
