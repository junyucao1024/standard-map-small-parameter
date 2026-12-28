module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4b1a, `≤ 600` lines): Degree-3 Polynomial Jet Algebra & Extraction

Provides the degree-`≤ 3` polynomial jet framework for `R08` L153–161:
1. `Poly3` / `Jet3`: degree-`≤ 3` polynomial maps `ℝ × ℝ → ℝ × ℝ` vanishing at `0`, with evaluation,
   Jacobian matrix `jac`, truncated degree-3 composition `comp3`, `O(‖z‖⁴)` uniqueness
   (`Jet3.eq_of_O4`), `Jet3.comp3_eval_O4`, and associativity `Jet3.comp3_assoc`.
2. `exists_jet3_of_analyticAt`: for any `AnalyticAt ℝ F 0` with `F 0 = 0`, extracts `J : Jet3`
   approximating `F` to `O(‖z‖⁴)` and `fderiv ℝ F` to `O(‖z‖³)` via `HasFPowerSeriesOnBall.fderiv`
   and `FormalMultilinearSeries.derivSeries_eq_zero`.
3. `fderiv_sub_O3_of_eval_O4`: if two analytic maps fixing `0` agree to `O(‖z‖⁴)`, their
   derivatives agree to `O(‖z‖³)`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology
open scoped NNReal ENNReal

section Jet3Algebra

private lemma abs_add6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_add_le (a + b + c + d + e) f, abs_add_le (a + b + c + d) e,
    abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_add7_le (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  linarith [abs_add_le (a + b + c + d + e + f) g, abs_add6_le a b c d e f]

private lemma abs_add9_le (a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) :
    |a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9| ≤
      |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| + |a9| := by
  linarith [abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) a9,
    abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7) a8, abs_add7_le a1 a2 a3 a4 a5 a6 a7]

/-- Scalar 1-variable vanishing lemma: if `|a * t^k| ≤ B * |t|^(k+1)` near `0`, then `a = 0`. -/
lemma eq_zero_of_pow_O_succ {k : ℕ} {a B : ℝ}
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), |a * t ^ k| ≤ B * |t| ^ (k + 1)) : a = 0 := by
  by_contra ha
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let M := |B| + 1
  have hM : 0 < M := by positivity
  let t := min (δ / 2) (|a| / (2 * M))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos (abs_pos.mpr ha) (by positivity))
  have ht_lt : |t| < δ := by
    rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hb := hball (by simpa [dist_zero_right, Real.norm_eq_abs] using ht_lt)
  rw [abs_mul, abs_pow, abs_of_pos ht_pos] at hb
  have h1 : |a| * t ^ k ≤ M * t ^ (k + 1) :=
    hb.trans (mul_le_mul_of_nonneg_right ((le_abs_self B).trans (by dsimp only [M]; linarith))
      (pow_nonneg ht_pos.le (k + 1)))
  have h2 : |a| ≤ t * M := (mul_le_mul_iff_left₀ (pow_pos ht_pos k)).mp (by
    rw [pow_succ'] at h1; linarith)
  have htM : t * M ≤ |a| / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq (by field_simp [hM.ne'])
  linarith [abs_pos.mpr ha]

/-- Scalar polynomial of degree `≤ 3` on `ℝ × ℝ` vanishing at `(0, 0)`. -/
@[ext]
structure Poly3 where
  c10 : ℝ
  c01 : ℝ
  c20 : ℝ
  c11 : ℝ
  c02 : ℝ
  c30 : ℝ
  c21 : ℝ
  c12 : ℝ
  c03 : ℝ

namespace Poly3

def zero : Poly3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def coord1 : Poly3 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩
def coord2 : Poly3 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩

def add (p q : Poly3) : Poly3 :=
  ⟨p.c10 + q.c10, p.c01 + q.c01, p.c20 + q.c20, p.c11 + q.c11, p.c02 + q.c02,
   p.c30 + q.c30, p.c21 + q.c21, p.c12 + q.c12, p.c03 + q.c03⟩

def neg (p : Poly3) : Poly3 :=
  ⟨-p.c10, -p.c01, -p.c20, -p.c11, -p.c02, -p.c30, -p.c21, -p.c12, -p.c03⟩

def sub (p q : Poly3) : Poly3 := p.add q.neg

def smul (a : ℝ) (p : Poly3) : Poly3 :=
  ⟨a * p.c10, a * p.c01, a * p.c20, a * p.c11, a * p.c02,
   a * p.c30, a * p.c21, a * p.c12, a * p.c03⟩

/-- Product of two `Poly3` polynomials truncated to degree `≤ 3`. -/
def mul3 (p q : Poly3) : Poly3 :=
  ⟨0, 0,
   p.c10 * q.c10, p.c10 * q.c01 + p.c01 * q.c10, p.c01 * q.c01,
   p.c10 * q.c20 + p.c20 * q.c10,
   p.c10 * q.c11 + p.c01 * q.c20 + p.c20 * q.c01 + p.c11 * q.c10,
   p.c10 * q.c02 + p.c01 * q.c11 + p.c11 * q.c01 + p.c02 * q.c10,
   p.c01 * q.c02 + p.c02 * q.c01⟩

def eval (p : Poly3) (z : ℝ × ℝ) : ℝ :=
  p.c10 * z.1 + p.c01 * z.2 +
  p.c20 * z.1 ^ 2 + p.c11 * z.1 * z.2 + p.c02 * z.2 ^ 2 +
  p.c30 * z.1 ^ 3 + p.c21 * z.1 ^ 2 * z.2 + p.c12 * z.1 * z.2 ^ 2 + p.c03 * z.2 ^ 3

def dx (p : Poly3) (z : ℝ × ℝ) : ℝ :=
  p.c10 + 2 * p.c20 * z.1 + p.c11 * z.2 +
  3 * p.c30 * z.1 ^ 2 + 2 * p.c21 * z.1 * z.2 + p.c12 * z.2 ^ 2

def dy (p : Poly3) (z : ℝ × ℝ) : ℝ :=
  p.c01 + p.c11 * z.1 + 2 * p.c02 * z.2 +
  p.c21 * z.1 ^ 2 + 2 * p.c12 * z.1 * z.2 + 3 * p.c03 * z.2 ^ 2

@[simp] lemma eval_zero (p : Poly3) : p.eval (0, 0) = 0 := by simp [eval]

lemma add_eval (p q : Poly3) (z : ℝ × ℝ) : (p.add q).eval z = p.eval z + q.eval z := by
  simp only [add, eval]; ring

lemma sub_eval (p q : Poly3) (z : ℝ × ℝ) : (p.sub q).eval z = p.eval z - q.eval z := by
  simp only [sub, add, neg, eval]; ring

lemma smul_eval (a : ℝ) (p : Poly3) (z : ℝ × ℝ) : (p.smul a).eval z = a * p.eval z := by
  simp only [smul, eval]; ring

lemma analyticAt_eval (p : Poly3) (z₀ : ℝ × ℝ) : AnalyticAt ℝ p.eval z₀ := by
  unfold eval
  have h1 : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) z₀ := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) z₀ := analyticAt_snd
  fun_prop

lemma hasFDerivAt_eval (p : Poly3) (z : ℝ × ℝ) :
    HasFDerivAt p.eval
      ((p.dx z) • ContinuousLinearMap.fst ℝ ℝ ℝ + (p.dy z) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h1_sq : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2) ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    convert h1.fun_mul h1 using 1
    · ext w; ring
    · exact ContinuousLinearMap.ext fun v => by simp; ring
  have h2_sq : HasFDerivAt (fun w : ℝ × ℝ => w.2 ^ 2) ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert h2.fun_mul h2 using 1
    · ext w; ring
    · exact ContinuousLinearMap.ext fun v => by simp; ring
  have h12 : HasFDerivAt (fun w : ℝ × ℝ => w.1 * w.2)
      (z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert h1.fun_mul h2 using 1
    exact ContinuousLinearMap.ext fun v => by simp; ring
  have h1_cu : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 3) ((3 * z.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    convert h1_sq.fun_mul h1 using 1
    · ext w; ring
    · exact ContinuousLinearMap.ext fun v => by simp; ring
  have h2_cu : HasFDerivAt (fun w : ℝ × ℝ => w.2 ^ 3) ((3 * z.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert h2_sq.fun_mul h2 using 1
    · ext w; ring
    · exact ContinuousLinearMap.ext fun v => by simp; ring
  have h21 : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2 * w.2)
      ((2 * z.1 * z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (z.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert h1_sq.fun_mul h2 using 1
    exact ContinuousLinearMap.ext fun v => by simp; ring
  have h12_sq : HasFDerivAt (fun w : ℝ × ℝ => w.1 * w.2 ^ 2)
      ((z.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * z.1 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert h1.fun_mul h2_sq using 1
    exact ContinuousLinearMap.ext fun v => by simp; ring
  have hall :=
    (((((((h1.const_mul p.c10).fun_add (h2.const_mul p.c01)).fun_add (h1_sq.const_mul p.c20)).fun_add
      (h12.const_mul p.c11)).fun_add (h2_sq.const_mul p.c02)).fun_add (h1_cu.const_mul p.c30)).fun_add
      (h21.const_mul p.c21)).fun_add ((h12_sq.const_mul p.c12).fun_add (h2_cu.const_mul p.c03))
  convert hall using 1
  · ext w; simp only [eval]; ring
  · exact ContinuousLinearMap.ext fun v => by simp [dx, dy]; ring

/-- Elementary bound `|p.eval z| ≤ C * ‖z‖` for `‖z‖ ≤ 1`. -/
lemma abs_eval_le_linear (p : Poly3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 → |p.eval z| ≤ C * ‖z‖ := by
  let C := |p.c10| + |p.c01| + |p.c20| + |p.c11| + |p.c02| + |p.c30| + |p.c21| + |p.c12| + |p.c03|
  refine ⟨C, by positivity, fun z hz => ?_⟩
  have h1 : |z.1| ≤ ‖z‖ := Real.norm_eq_abs z.1 ▸ norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := Real.norm_eq_abs z.2 ▸ norm_snd_le z
  have ha1 : 0 ≤ |z.1| := abs_nonneg z.1; have ha2 : 0 ≤ |z.2| := abs_nonneg z.2
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have h1s : |z.1| ^ 2 ≤ ‖z‖ := by nlinarith
  have h2s : |z.2| ^ 2 ≤ ‖z‖ := by nlinarith
  have h12 : |z.1| * |z.2| ≤ ‖z‖ := by nlinarith
  have h1c : |z.1| ^ 3 ≤ ‖z‖ := by nlinarith
  have h2c : |z.2| ^ 3 ≤ ‖z‖ := by nlinarith
  have h21 : |z.1| ^ 2 * |z.2| ≤ ‖z‖ := by nlinarith
  have h12s : |z.1| * |z.2| ^ 2 ≤ ‖z‖ := by nlinarith
  have htri : |p.eval z| ≤ |p.c10| * |z.1| + |p.c01| * |z.2| + |p.c20| * |z.1| ^ 2 +
      |p.c11| * (|z.1| * |z.2|) + |p.c02| * |z.2| ^ 2 + |p.c30| * |z.1| ^ 3 +
      |p.c21| * (|z.1| ^ 2 * |z.2|) + |p.c12| * (|z.1| * |z.2| ^ 2) + |p.c03| * |z.2| ^ 3 := by
    have h0 := abs_add9_le (p.c10 * z.1) (p.c01 * z.2) (p.c20 * z.1 ^ 2) (p.c11 * z.1 * z.2)
      (p.c02 * z.2 ^ 2) (p.c30 * z.1 ^ 3) (p.c21 * z.1 ^ 2 * z.2) (p.c12 * z.1 * z.2 ^ 2) (p.c03 * z.2 ^ 3)
    refine h0.trans_eq ?_; simp only [abs_mul, abs_pow, mul_assoc]
  have hle : |p.c10| * |z.1| + |p.c01| * |z.2| + |p.c20| * |z.1| ^ 2 + |p.c11| * (|z.1| * |z.2|) +
      |p.c02| * |z.2| ^ 2 + |p.c30| * |z.1| ^ 3 + |p.c21| * (|z.1| ^ 2 * |z.2|) +
      |p.c12| * (|z.1| * |z.2| ^ 2) + |p.c03| * |z.2| ^ 3 ≤
      |p.c10| * ‖z‖ + |p.c01| * ‖z‖ + |p.c20| * ‖z‖ + |p.c11| * ‖z‖ + |p.c02| * ‖z‖ +
      |p.c30| * ‖z‖ + |p.c21| * ‖z‖ + |p.c12| * ‖z‖ + |p.c03| * ‖z‖ := by gcongr
  exact (htri.trans hle).trans_eq (by dsimp only [C]; ring)

/-- Truncated multiplication matches ordinary multiplication up to `O(‖z‖⁴)`. -/
lemma mul3_eval_O4 (p q : Poly3) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), |(p.mul3 q).eval z - p.eval z * q.eval z| ≤ C * ‖z‖ ^ 4 := by
  let Lp := |p.c10| + |p.c01|; let Qp := |p.c20| + |p.c11| + |p.c02|
  let Cp := |p.c30| + |p.c21| + |p.c12| + |p.c03|
  let Lq := |q.c10| + |q.c01|; let Qq := |q.c20| + |q.c11| + |q.c02|
  let Cq := |q.c30| + |q.c21| + |q.c12| + |q.c03|
  refine ⟨Lp * Cq + Qp * Qq + Qp * Cq + Cp * Lq + Cp * Qq + Cp * Cq, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) zero_lt_one] with z hz
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have h1 : |z.1| ≤ ‖z‖ := Real.norm_eq_abs z.1 ▸ norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := Real.norm_eq_abs z.2 ▸ norm_snd_le z
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have hlin : ∀ a b : ℝ, |a * z.1 + b * z.2| ≤ (|a| + |b|) * ‖z‖ := fun a b => by
    have h0 : |a * z.1 + b * z.2| ≤ |a| * |z.1| + |b| * |z.2| := by
      simpa only [abs_mul] using abs_add_le (a * z.1) (b * z.2)
    have hle : |a| * |z.1| + |b| * |z.2| ≤ |a| * ‖z‖ + |b| * ‖z‖ := by gcongr
    linarith
  have hquad : ∀ a b c : ℝ, |a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2| ≤ (|a| + |b| + |c|) * ‖z‖ ^ 2 :=
    fun a b c => by
      have h0 : |a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2| ≤
          |a| * |z.1| ^ 2 + |b| * (|z.1| * |z.2|) + |c| * |z.2| ^ 2 := by
        calc _ ≤ |a * z.1 ^ 2 + b * z.1 * z.2| + |c * z.2 ^ 2| := abs_add_le _ _
          _ ≤ |a * z.1 ^ 2| + |b * z.1 * z.2| + |c * z.2 ^ 2| := by gcongr; exact abs_add_le _ _
          _ = _ := by simp only [abs_mul, abs_pow, mul_assoc]
      have hle : |a| * |z.1| ^ 2 + |b| * (|z.1| * |z.2|) + |c| * |z.2| ^ 2 ≤
          |a| * ‖z‖ ^ 2 + |b| * (‖z‖ * ‖z‖) + |c| * ‖z‖ ^ 2 := by gcongr
      exact (h0.trans hle).trans_eq (by ring)
  have hcub : ∀ a b c d : ℝ,
      |a * z.1 ^ 3 + b * z.1 ^ 2 * z.2 + c * z.1 * z.2 ^ 2 + d * z.2 ^ 3| ≤
        (|a| + |b| + |c| + |d|) * ‖z‖ ^ 3 := fun a b c d => by
    have h0 : |a * z.1 ^ 3 + b * z.1 ^ 2 * z.2 + c * z.1 * z.2 ^ 2 + d * z.2 ^ 3| ≤
        |a| * |z.1| ^ 3 + |b| * (|z.1| ^ 2 * |z.2|) + |c| * (|z.1| * |z.2| ^ 2) + |d| * |z.2| ^ 3 := by
      calc _ ≤ |a * z.1 ^ 3 + b * z.1 ^ 2 * z.2 + c * z.1 * z.2 ^ 2| + |d * z.2 ^ 3| := abs_add_le _ _
        _ ≤ |a * z.1 ^ 3 + b * z.1 ^ 2 * z.2| + |c * z.1 * z.2 ^ 2| + |d * z.2 ^ 3| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |a * z.1 ^ 3| + |b * z.1 ^ 2 * z.2| + |c * z.1 * z.2 ^ 2| + |d * z.2 ^ 3| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by simp only [abs_mul, abs_pow, mul_assoc]
    have hle : |a| * |z.1| ^ 3 + |b| * (|z.1| ^ 2 * |z.2|) + |c| * (|z.1| * |z.2| ^ 2) + |d| * |z.2| ^ 3 ≤
        |a| * ‖z‖ ^ 3 + |b| * (‖z‖ ^ 2 * ‖z‖) + |c| * (‖z‖ * ‖z‖ ^ 2) + |d| * ‖z‖ ^ 3 := by gcongr
    exact (h0.trans hle).trans_eq (by ring)
  set lpz := p.c10 * z.1 + p.c01 * z.2
  set qpz := p.c20 * z.1 ^ 2 + p.c11 * z.1 * z.2 + p.c02 * z.2 ^ 2
  set cpz := p.c30 * z.1 ^ 3 + p.c21 * z.1 ^ 2 * z.2 + p.c12 * z.1 * z.2 ^ 2 + p.c03 * z.2 ^ 3
  set lqz := q.c10 * z.1 + q.c01 * z.2
  set qqz := q.c20 * z.1 ^ 2 + q.c11 * z.1 * z.2 + q.c02 * z.2 ^ 2
  set cqz := q.c30 * z.1 ^ 3 + q.c21 * z.1 ^ 2 * z.2 + q.c12 * z.1 * z.2 ^ 2 + q.c03 * z.2 ^ 3
  have hid : (p.mul3 q).eval z - p.eval z * q.eval z =
      -(lpz * cqz + qpz * qqz + qpz * cqz + cpz * lqz + cpz * qqz + cpz * cqz) := by
    simp only [mul3, eval, lpz, qpz, cpz, lqz, qqz, cqz]; ring
  have hmul : ∀ {x y A B : ℝ} {i j : ℕ}, 4 ≤ i + j → 0 ≤ A → 0 ≤ B →
      |x| ≤ A * ‖z‖ ^ i → |y| ≤ B * ‖z‖ ^ j → |x * y| ≤ A * B * ‖z‖ ^ 4 := by
    intro x y A B i j hij hA hB hx hy
    have hpow : ‖z‖ ^ (i + j) ≤ ‖z‖ ^ 4 := pow_le_pow_of_le_one hn hzn hij
    calc |x * y| = |x| * |y| := abs_mul x y
      _ ≤ (A * ‖z‖ ^ i) * (B * ‖z‖ ^ j) := mul_le_mul hx hy (abs_nonneg y) (by positivity)
      _ = A * B * ‖z‖ ^ (i + j) := by rw [pow_add]; ring
      _ ≤ A * B * ‖z‖ ^ 4 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hB)
  have hlp : |lpz| ≤ Lp * ‖z‖ ^ 1 := by rw [pow_one]; exact hlin p.c10 p.c01
  have hlq : |lqz| ≤ Lq * ‖z‖ ^ 1 := by rw [pow_one]; exact hlin q.c10 q.c01
  have hqp : |qpz| ≤ Qp * ‖z‖ ^ 2 := hquad p.c20 p.c11 p.c02
  have hqq : |qqz| ≤ Qq * ‖z‖ ^ 2 := hquad q.c20 q.c11 q.c02
  have hcp : |cpz| ≤ Cp * ‖z‖ ^ 3 := hcub p.c30 p.c21 p.c12 p.c03
  have hcq : |cqz| ≤ Cq * ‖z‖ ^ 3 := hcub q.c30 q.c21 q.c12 q.c03
  have hm1 := hmul (by omega : 4 ≤ 1 + 3) (by positivity) (by positivity) hlp hcq
  have hm2 := hmul (by omega : 4 ≤ 2 + 2) (by positivity) (by positivity) hqp hqq
  have hm3 := hmul (by omega : 4 ≤ 2 + 3) (by positivity) (by positivity) hqp hcq
  have hm4 := hmul (by omega : 4 ≤ 3 + 1) (by positivity) (by positivity) hcp hlq
  have hm5 := hmul (by omega : 4 ≤ 3 + 2) (by positivity) (by positivity) hcp hqq
  have hm6 := hmul (by omega : 4 ≤ 3 + 3) (by positivity) (by positivity) hcp hcq
  rw [hid, abs_neg]
  have h6 := abs_add6_le (lpz * cqz) (qpz * qqz) (qpz * cqz) (cpz * lqz) (cpz * qqz) (cpz * cqz)
  linarith only [h6, hm1, hm2, hm3, hm4, hm5, hm6]

/-- Uniqueness of `Poly3` from an `O(‖z‖⁴)` bound at `0`. -/
lemma eq_zero_of_O4 (p : Poly3)
    (hO : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), |p.eval z| ≤ C * ‖z‖ ^ 4) : p = Poly3.zero := by
  obtain ⟨C, hC⟩ := hO
  have hray : ∀ (u v : ℝ),
      p.c10 * u + p.c01 * v = 0 ∧
      p.c20 * u ^ 2 + p.c11 * u * v + p.c02 * v ^ 2 = 0 ∧
      p.c30 * u ^ 3 + p.c21 * u ^ 2 * v + p.c12 * u * v ^ 2 + p.c03 * v ^ 3 = 0 := by
    intro u v
    set L := p.c10 * u + p.c01 * v
    set Q := p.c20 * u ^ 2 + p.c11 * u * v + p.c02 * v ^ 2
    set K := p.c30 * u ^ 3 + p.c21 * u ^ 2 * v + p.c12 * u * v ^ 2 + p.c03 * v ^ 3
    have hcont : ContinuousAt (fun t : ℝ => (t * u, t * v)) 0 := by fun_prop
    have htend : Tendsto (fun t : ℝ => (t * u, t * v)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
      simpa [Prod.zero_eq_mk] using hcont.tendsto
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t * L + t ^ 2 * Q + t ^ 3 * K| ≤ (C * ‖(u, v)‖ ^ 4) * |t| ^ 4 := by
      filter_upwards [htend.eventually hC] with t ht
      have heval : p.eval (t * u, t * v) = t * L + t ^ 2 * Q + t ^ 3 * K := by
        simp only [eval, L, Q, K]; ring
      have hnorm : ‖(t * u, t * v)‖ = |t| * ‖(u, v)‖ := by
        rw [show (t * u, t * v) = t • (u, v) from rfl, norm_smul, Real.norm_eq_abs]
      rw [heval, hnorm, mul_pow] at ht; linarith
    have hL : L = 0 := eq_zero_of_pow_O_succ (k := 1) (B := |Q| + |K| + |C * ‖(u, v)‖ ^ 4|) (by
      filter_upwards [hev, Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with t ht h1
      have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h1
      have htri : |L * t ^ 1| ≤ |t * L + t ^ 2 * Q + t ^ 3 * K| + |t| ^ 2 * |Q| + |t| ^ 3 * |K| := by
        rw [show L * t ^ 1 = (t * L + t ^ 2 * Q + t ^ 3 * K) - (t ^ 2 * Q + t ^ 3 * K) by ring]
        calc _ ≤ |t * L + t ^ 2 * Q + t ^ 3 * K| + |t ^ 2 * Q + t ^ 3 * K| := abs_sub _ _
          _ ≤ |t * L + t ^ 2 * Q + t ^ 3 * K| + (|t ^ 2 * Q| + |t ^ 3 * K|) := by
              gcongr; exact abs_add_le _ _
          _ = _ := by simp only [abs_mul, abs_pow]; ring
      have ht3 : |t| ^ 3 ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht1 (by omega)
      have ht4 : |t| ^ 4 ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht1 (by omega)
      have hC_le : C * ‖(u, v)‖ ^ 4 * |t| ^ 4 ≤ |C * ‖(u, v)‖ ^ 4| * |t| ^ 2 := by
        calc _ ≤ |C * ‖(u, v)‖ ^ 4| * |t| ^ 4 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (abs_nonneg t) 4)
          _ ≤ |C * ‖(u, v)‖ ^ 4| * |t| ^ 2 := mul_le_mul_of_nonneg_left ht4 (abs_nonneg _)
      have hK_le : |t| ^ 3 * |K| ≤ |t| ^ 2 * |K| := mul_le_mul_of_nonneg_right ht3 (abs_nonneg K)
      rw [show (1 : ℕ) + 1 = 2 from rfl]; linarith only [htri, ht, hC_le, hK_le])
    have hQ : Q = 0 := eq_zero_of_pow_O_succ (k := 2) (B := |K| + |C * ‖(u, v)‖ ^ 4|) (by
      filter_upwards [hev, Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with t ht h1
      have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h1
      rw [hL, mul_zero, zero_add] at ht
      have htri : |Q * t ^ 2| ≤ |t ^ 2 * Q + t ^ 3 * K| + |t| ^ 3 * |K| := by
        rw [show Q * t ^ 2 = (t ^ 2 * Q + t ^ 3 * K) - t ^ 3 * K by ring]
        exact (abs_sub _ _).trans_eq (by simp only [abs_mul, abs_pow])
      have ht4 : |t| ^ 4 ≤ |t| ^ 3 := pow_le_pow_of_le_one (abs_nonneg t) ht1 (by omega)
      have hC_le : C * ‖(u, v)‖ ^ 4 * |t| ^ 4 ≤ |C * ‖(u, v)‖ ^ 4| * |t| ^ 3 :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (abs_nonneg t) 4)).trans
          (mul_le_mul_of_nonneg_left ht4 (abs_nonneg _))
      rw [show (2 : ℕ) + 1 = 3 from rfl]; linarith only [htri, ht, hC_le])
    have hK : K = 0 := eq_zero_of_pow_O_succ (k := 3) (B := C * ‖(u, v)‖ ^ 4) (by
      filter_upwards [hev] with t ht
      rw [hL, hQ, mul_zero, mul_zero, zero_add, zero_add, mul_comm] at ht; exact ht)
    exact ⟨hL, hQ, hK⟩
  have h10 := hray 1 0; have h01 := hray 0 1; have h11 := hray 1 1; have h1m := hray 1 (-1)
  ext <;> dsimp only [Poly3.zero] <;> linarith

end Poly3

/-- Pair of degree-`≤ 3` polynomials representing a map `ℝ × ℝ → ℝ × ℝ` fixing `(0, 0)`. -/
@[ext]
structure Jet3 where
  p1 : Poly3
  p2 : Poly3

namespace Jet3

def id : Jet3 := ⟨Poly3.coord1, Poly3.coord2⟩
def eval (J : Jet3) (z : ℝ × ℝ) : ℝ × ℝ := (J.p1.eval z, J.p2.eval z)
def jac (J : Jet3) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![J.p1.dx z, J.p1.dy z; J.p2.dx z, J.p2.dy z]

@[simp] lemma eval_zero (J : Jet3) : J.eval (0, 0) = (0, 0) := by simp [eval]

lemma analyticAt_eval (J : Jet3) (z₀ : ℝ × ℝ) : AnalyticAt ℝ J.eval z₀ :=
  (J.p1.analyticAt_eval z₀).prod (J.p2.analyticAt_eval z₀)

lemma fderiv_eval_apply (J : Jet3) (z v : ℝ × ℝ) :
    fderiv ℝ J.eval z v = matApp (J.jac z) v := by
  have h : HasFDerivAt J.eval
      (((J.p1.dx z) • ContinuousLinearMap.fst ℝ ℝ ℝ + (J.p1.dy z) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((J.p2.dx z) • ContinuousLinearMap.fst ℝ ℝ ℝ + (J.p2.dy z) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (J.p1.hasFDerivAt_eval z).prodMk (J.p2.hasFDerivAt_eval z)
  rw [h.fderiv]; rfl

/-- Substitute `B : Jet3` into `p : Poly3`, truncating to degree `≤ 3`. -/
def substPoly3 (p : Poly3) (B : Jet3) : Poly3 :=
  let u := B.p1; let v := B.p2
  let u2 := u.mul3 u; let uv := u.mul3 v; let v2 := v.mul3 v
  let u3 := u.mul3 u2; let u2v := u.mul3 uv; let uv2 := u.mul3 v2; let v3 := v.mul3 v2
  ((((((((u.smul p.c10).add (v.smul p.c01)).add (u2.smul p.c20)).add (uv.smul p.c11)).add
    (v2.smul p.c02)).add (u3.smul p.c30)).add (u2v.smul p.c21)).add (uv2.smul p.c12)).add (v3.smul p.c03)

/-- Truncated degree-3 composition `A ∘ B`. -/
def comp3 (A B : Jet3) : Jet3 := ⟨substPoly3 A.p1 B, substPoly3 A.p2 B⟩

lemma eq_of_O4 {J₁ J₂ : Jet3}
    (hO : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖J₁.eval z - J₂.eval z‖ ≤ C * ‖z‖ ^ 4) : J₁ = J₂ := by
  obtain ⟨C, hC⟩ := hO
  have h1 : J₁.p1.sub J₂.p1 = Poly3.zero := Poly3.eq_zero_of_O4 _ ⟨C, by
    filter_upwards [hC] with z hz
    rw [Poly3.sub_eval]
    exact (Real.norm_eq_abs _ ▸ norm_fst_le (J₁.eval z - J₂.eval z)).trans hz⟩
  have h2 : J₁.p2.sub J₂.p2 = Poly3.zero := Poly3.eq_zero_of_O4 _ ⟨C, by
    filter_upwards [hC] with z hz
    rw [Poly3.sub_eval]
    exact (Real.norm_eq_abs _ ▸ norm_snd_le (J₁.eval z - J₂.eval z)).trans hz⟩
  have hsub_eq : ∀ p q : Poly3, p.sub q = Poly3.zero → p = q := fun p q h => by
    ext
    · have := congrArg Poly3.c10 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
    · have := congrArg Poly3.c01 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
    · have := congrArg Poly3.c20 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
    · have := congrArg Poly3.c11 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
    · have := congrArg Poly3.c02 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
    · have := congrArg Poly3.c30 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
    · have := congrArg Poly3.c21 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
    · have := congrArg Poly3.c12 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
    · have := congrArg Poly3.c03 h; simp only [Poly3.sub, Poly3.add, Poly3.neg, Poly3.zero] at this; linarith
  exact Jet3.ext (hsub_eq _ _ h1) (hsub_eq _ _ h2)

lemma substPoly3_eval_O4 (p : Poly3) (B : Jet3) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), |(substPoly3 p B).eval z - p.eval (B.eval z)| ≤ C * ‖z‖ ^ 4 := by
  let u := B.p1; let v := B.p2
  obtain ⟨Cu, hCu0, hCu⟩ := u.abs_eval_le_linear; obtain ⟨Cv, hCv0, hCv⟩ := v.abs_eval_le_linear
  obtain ⟨C20, h20⟩ := u.mul3_eval_O4 u; obtain ⟨C11, h11⟩ := u.mul3_eval_O4 v
  obtain ⟨C02, h02⟩ := v.mul3_eval_O4 v; obtain ⟨C30, h30⟩ := u.mul3_eval_O4 (u.mul3 u)
  obtain ⟨C21, h21⟩ := u.mul3_eval_O4 (u.mul3 v); obtain ⟨C12, h12⟩ := u.mul3_eval_O4 (v.mul3 v)
  obtain ⟨C03, h03⟩ := v.mul3_eval_O4 (v.mul3 v)
  let K := |p.c20| * |C20| + |p.c11| * |C11| + |p.c02| * |C02| +
    |p.c30| * (|C30| + Cu * |C20|) + |p.c21| * (|C21| + Cu * |C11|) +
    |p.c12| * (|C12| + Cu * |C02|) + |p.c03| * (|C03| + Cv * |C02|)
  refine ⟨K, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) zero_lt_one,
    h20, h11, h02, h30, h21, h12, h03] with z hz b20 b11 b02 b30 b21 b12 b03
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have h1u : |u.eval z| ≤ Cu := (hCu z hzn).trans (mul_le_of_le_one_right hCu0 hzn)
  have h1v : |v.eval z| ≤ Cv := (hCv z hzn).trans (mul_le_of_le_one_right hCv0 hzn)
  set d20 := (u.mul3 u).eval z - u.eval z * u.eval z
  set d11 := (u.mul3 v).eval z - u.eval z * v.eval z
  set d02 := (v.mul3 v).eval z - v.eval z * v.eval z
  set d30 := ((u.mul3 (u.mul3 u)).eval z - u.eval z * (u.mul3 u).eval z) + u.eval z * d20
  set d21 := ((u.mul3 (u.mul3 v)).eval z - u.eval z * (u.mul3 v).eval z) + u.eval z * d11
  set d12 := ((u.mul3 (v.mul3 v)).eval z - u.eval z * (v.mul3 v).eval z) + u.eval z * d02
  set d03 := ((v.mul3 (v.mul3 v)).eval z - v.eval z * (v.mul3 v).eval z) + v.eval z * d02
  have hdiff : (substPoly3 p B).eval z - p.eval (B.eval z) =
      p.c20 * d20 + p.c11 * d11 + p.c02 * d02 +
      p.c30 * d30 + p.c21 * d21 + p.c12 * d12 + p.c03 * d03 := by
    change (substPoly3 p B).eval z - (p.c10 * u.eval z + p.c01 * v.eval z +
      p.c20 * u.eval z ^ 2 + p.c11 * u.eval z * v.eval z + p.c02 * v.eval z ^ 2 +
      p.c30 * u.eval z ^ 3 + p.c21 * u.eval z ^ 2 * v.eval z +
      p.c12 * u.eval z * v.eval z ^ 2 + p.c03 * v.eval z ^ 3) = _
    simp only [substPoly3, Poly3.add_eval, Poly3.smul_eval, d20, d11, d02, d30, d21, d12, d03, u, v]
    ring
  rw [hdiff]
  have hn4 : 0 ≤ ‖z‖ ^ 4 := pow_nonneg (norm_nonneg z) 4
  have hcomb3 : ∀ {x y a Ca Cb Cw : ℝ}, |x| ≤ Ca * ‖z‖ ^ 4 → |y| ≤ Cb * ‖z‖ ^ 4 → |a| ≤ Cw →
      0 ≤ Cw → |x + a * y| ≤ (|Ca| + Cw * |Cb|) * ‖z‖ ^ 4 := by
    intro x y a Ca Cb Cw hx hy ha hCw
    have hx' := hx.trans (mul_le_mul_of_nonneg_right (le_abs_self Ca) hn4)
    have hy' := hy.trans (mul_le_mul_of_nonneg_right (le_abs_self Cb) hn4)
    calc |x + a * y| ≤ |x| + |a| * |y| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ |Ca| * ‖z‖ ^ 4 + Cw * (|Cb| * ‖z‖ ^ 4) := by gcongr
      _ = _ := by ring
  have e20 : |d20| ≤ |C20| * ‖z‖ ^ 4 := b20.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn4)
  have e11 : |d11| ≤ |C11| * ‖z‖ ^ 4 := b11.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn4)
  have e02 : |d02| ≤ |C02| * ‖z‖ ^ 4 := b02.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn4)
  have e30 : |d30| ≤ (|C30| + Cu * |C20|) * ‖z‖ ^ 4 := hcomb3 b30 b20 h1u hCu0
  have e21 : |d21| ≤ (|C21| + Cu * |C11|) * ‖z‖ ^ 4 := hcomb3 b21 b11 h1u hCu0
  have e12 : |d12| ≤ (|C12| + Cu * |C02|) * ‖z‖ ^ 4 := hcomb3 b12 b02 h1u hCu0
  have e03 : |d03| ≤ (|C03| + Cv * |C02|) * ‖z‖ ^ 4 := hcomb3 b03 b02 h1v hCv0
  have htri : |p.c20 * d20 + p.c11 * d11 + p.c02 * d02 + p.c30 * d30 +
      p.c21 * d21 + p.c12 * d12 + p.c03 * d03| ≤
      |p.c20| * |d20| + |p.c11| * |d11| + |p.c02| * |d02| + |p.c30| * |d30| +
      |p.c21| * |d21| + |p.c12| * |d12| + |p.c03| * |d03| :=
    (abs_add7_le _ _ _ _ _ _ _).trans_eq (by simp only [abs_mul])
  have hle : |p.c20| * |d20| + |p.c11| * |d11| + |p.c02| * |d02| + |p.c30| * |d30| +
      |p.c21| * |d21| + |p.c12| * |d12| + |p.c03| * |d03| ≤
      |p.c20| * (|C20| * ‖z‖ ^ 4) + |p.c11| * (|C11| * ‖z‖ ^ 4) + |p.c02| * (|C02| * ‖z‖ ^ 4) +
      |p.c30| * ((|C30| + Cu * |C20|) * ‖z‖ ^ 4) + |p.c21| * ((|C21| + Cu * |C11|) * ‖z‖ ^ 4) +
      |p.c12| * ((|C12| + Cu * |C02|) * ‖z‖ ^ 4) + |p.c03| * ((|C03| + Cv * |C02|) * ‖z‖ ^ 4) := by
    gcongr
  exact (htri.trans hle).trans_eq (by dsimp only [K]; ring)

lemma comp3_eval_O4 (A B : Jet3) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖(A.comp3 B).eval z - A.eval (B.eval z)‖ ≤ C * ‖z‖ ^ 4 := by
  obtain ⟨C1, h1⟩ := substPoly3_eval_O4 A.p1 B
  obtain ⟨C2, h2⟩ := substPoly3_eval_O4 A.p2 B
  refine ⟨max C1 C2, ?_⟩
  filter_upwards [h1, h2] with z hz1 hz2
  rw [Prod.norm_def]
  exact max_le
    ((Real.norm_eq_abs _ ▸ hz1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg z) 4)))
    ((Real.norm_eq_abs _ ▸ hz2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg z) 4)))

lemma comp3_id_left (A : Jet3) : Jet3.id.comp3 A = A := by
  ext <;> simp [Jet3.comp3, Jet3.substPoly3, Jet3.id, Poly3.coord1, Poly3.coord2,
    Poly3.add, Poly3.smul, Poly3.mul3]

lemma comp3_id_right (A : Jet3) : A.comp3 Jet3.id = A := by
  ext <;> simp [Jet3.comp3, Jet3.substPoly3, Jet3.id, Poly3.coord1, Poly3.coord2,
    Poly3.add, Poly3.smul, Poly3.mul3]

lemma comp3_assoc (A B C : Jet3) : (A.comp3 B).comp3 C = A.comp3 (B.comp3 C) := by
  apply Jet3.eq_of_O4
  obtain ⟨C1, h1⟩ := (A.comp3 B).comp3_eval_O4 C; obtain ⟨C2, h2⟩ := A.comp3_eval_O4 B
  obtain ⟨C3, h3⟩ := A.comp3_eval_O4 (B.comp3 C); obtain ⟨C4, h4⟩ := B.comp3_eval_O4 C
  obtain ⟨LA, sA, hsA, hLA_lip⟩ := ((A.analyticAt_eval 0).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨rA, hrA, hsubA⟩ := Metric.mem_nhds_iff.mp hsA
  obtain ⟨KC1, _, hKC1⟩ := C.p1.abs_eval_le_linear; obtain ⟨KC2, _, hKC2⟩ := C.p2.abs_eval_le_linear
  let KC := max KC1 KC2
  have hC_t : Tendsto C.eval (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    simpa [Prod.zero_eq_mk] using (C.analyticAt_eval 0).continuousAt.tendsto
  have hBC_t : Tendsto (B.comp3 C).eval (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    simpa [Prod.zero_eq_mk] using ((B.comp3 C).analyticAt_eval 0).continuousAt.tendsto
  have hBoC_t : Tendsto (fun z => B.eval (C.eval z)) (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) :=
    (by simpa [Prod.zero_eq_mk] using (B.analyticAt_eval 0).continuousAt.tendsto :
      Tendsto B.eval (𝓝 0) (𝓝 0)).comp hC_t
  refine ⟨C1 + |C2| * KC ^ 4 + C3 + (LA : ℝ) * |C4|, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) zero_lt_one,
    h1, hC_t.eventually h2, h3, h4,
    hBC_t.eventually (Metric.ball_mem_nhds 0 hrA),
    hBoC_t.eventually (Metric.ball_mem_nhds 0 hrA)] with z hz b1 b2 b3 b4 hmem1 hmem2
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hCz : ‖C.eval z‖ ≤ KC * ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le
      ((hKC1 z hzn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)))
      ((hKC2 z hzn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)))
  have hb2' : ‖(A.comp3 B).eval (C.eval z) - A.eval (B.eval (C.eval z))‖ ≤ |C2| * KC ^ 4 * ‖z‖ ^ 4 := by
    calc _ ≤ C2 * ‖C.eval z‖ ^ 4 := b2
      _ ≤ |C2| * (KC * ‖z‖) ^ 4 :=
          (mul_le_mul_of_nonneg_right (le_abs_self C2) (pow_nonneg (norm_nonneg _) 4)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hCz 4) (abs_nonneg C2))
      _ = _ := by ring
  have hbLA' : ‖A.eval ((B.comp3 C).eval z) - A.eval (B.eval (C.eval z))‖ ≤ (LA : ℝ) * |C4| * ‖z‖ ^ 4 := by
    have hlip : ‖A.eval ((B.comp3 C).eval z) - A.eval (B.eval (C.eval z))‖ ≤
        (LA : ℝ) * ‖(B.comp3 C).eval z - B.eval (C.eval z)‖ := by
      simpa [dist_eq_norm] using hLA_lip.dist_le_mul _ (hsubA hmem1) _ (hsubA hmem2)
    exact (hlip.trans (mul_le_mul_of_nonneg_left
      (b4.trans (mul_le_mul_of_nonneg_right (le_abs_self C4) (pow_nonneg (norm_nonneg z) 4)))
      LA.coe_nonneg)).trans_eq (by ring)
  have h1' := norm_sub_le
    (((A.comp3 B).comp3 C).eval z - (A.comp3 B).eval (C.eval z) +
      ((A.comp3 B).eval (C.eval z) - A.eval (B.eval (C.eval z))) -
      ((A.comp3 (B.comp3 C)).eval z - A.eval ((B.comp3 C).eval z)))
    (A.eval ((B.comp3 C).eval z) - A.eval (B.eval (C.eval z)))
  have h2' := norm_sub_le
    (((A.comp3 B).comp3 C).eval z - (A.comp3 B).eval (C.eval z) +
      ((A.comp3 B).eval (C.eval z) - A.eval (B.eval (C.eval z))))
    ((A.comp3 (B.comp3 C)).eval z - A.eval ((B.comp3 C).eval z))
  have h3' := norm_add_le
    (((A.comp3 B).comp3 C).eval z - (A.comp3 B).eval (C.eval z))
    ((A.comp3 B).eval (C.eval z) - A.eval (B.eval (C.eval z)))
  have heq : ((A.comp3 B).comp3 C).eval z - (A.comp3 (B.comp3 C)).eval z =
      (((A.comp3 B).comp3 C).eval z - (A.comp3 B).eval (C.eval z) +
        ((A.comp3 B).eval (C.eval z) - A.eval (B.eval (C.eval z))) -
        ((A.comp3 (B.comp3 C)).eval z - A.eval ((B.comp3 C).eval z))) -
      (A.eval ((B.comp3 C).eval z) - A.eval (B.eval (C.eval z))) := by abel
  rw [heq]; linarith only [h1', h2', h3', b1, hb2', b3, hbLA']

end Jet3

end Jet3Algebra

section AnalyticJetExtraction

private lemma multilinear_split {n : ℕ}
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) (ℝ × ℝ))
    (f : Fin n → ℝ × ℝ) (k : Fin n) (z : ℝ × ℝ) :
    m (Function.update f k z) =
      z.1 • m (Function.update f k (1, 0)) + z.2 • m (Function.update f k (0, 1)) := by
  have hz : z = z.1 • ((1 : ℝ), 0) + z.2 • (0, (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hz]
  rw [m.map_update_add, m.map_update_smul, m.map_update_smul]

private lemma expand_multilinear_1 (m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ) (ℝ × ℝ))
    (z : ℝ × ℝ) :
    m (fun _ => z) = z.1 • m ![((1 : ℝ), 0)] + z.2 • m ![(0, (1 : ℝ))] := by
  have h0 : (fun _ : Fin 1 => z) = Function.update ![((1 : ℝ), 0)] 0 z := by
    funext i; fin_cases i; rfl
  rw [h0, multilinear_split]
  congr 2 <;> congr 1 <;> (funext i; fin_cases i; rfl)

private lemma expand_multilinear_2 (m : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) (ℝ × ℝ))
    (z : ℝ × ℝ) :
    m (fun _ => z) =
      (z.1 ^ 2) • m ![((1 : ℝ), 0), (1, 0)] +
      (z.1 * z.2) • (m ![((1 : ℝ), 0), (0, 1)] + m ![(0, (1 : ℝ)), (1, 0)]) +
      (z.2 ^ 2) • m ![(0, (1 : ℝ)), (0, 1)] := by
  set e1 : ℝ × ℝ := (1, 0); set e2 : ℝ × ℝ := (0, 1)
  have hs0 : m (fun _ => z) = z.1 • m ![e1, z] + z.2 • m ![e2, z] := by
    have h0 : (fun _ : Fin 2 => z) = Function.update ![e1, z] 0 z := by funext i; fin_cases i <;> rfl
    rw [h0, multilinear_split]; congr 2 <;> congr 1 <;> (funext i; fin_cases i <;> rfl)
  have hs1 : ∀ a : ℝ × ℝ, m ![a, z] = z.1 • m ![a, e1] + z.2 • m ![a, e2] := fun a => by
    have h1 : ![a, z] = Function.update ![a, e1] 1 z := by funext i; fin_cases i <;> rfl
    rw [h1, multilinear_split]; congr 2 <;> congr 1 <;> (funext i; fin_cases i <;> rfl)
  rw [hs0, hs1 e1, hs1 e2]; ext <;> simp <;> ring

private lemma expand_multilinear_3 (m : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℝ × ℝ) (ℝ × ℝ))
    (z : ℝ × ℝ) :
    m (fun _ => z) =
      (z.1 ^ 3) • m ![((1 : ℝ), 0), (1, 0), (1, 0)] +
      (z.1 ^ 2 * z.2) • (m ![((1 : ℝ), 0), (1, 0), (0, 1)] + m ![((1 : ℝ), 0), (0, 1), (1, 0)] +
        m ![(0, (1 : ℝ)), (1, 0), (1, 0)]) +
      (z.1 * z.2 ^ 2) • (m ![((1 : ℝ), 0), (0, 1), (0, 1)] + m ![(0, (1 : ℝ)), (1, 0), (0, 1)] +
        m ![(0, (1 : ℝ)), (0, 1), (1, 0)]) +
      (z.2 ^ 3) • m ![(0, (1 : ℝ)), (0, 1), (0, 1)] := by
  set e1 : ℝ × ℝ := (1, 0); set e2 : ℝ × ℝ := (0, 1)
  have hs0 : m (fun _ => z) = z.1 • m ![e1, z, z] + z.2 • m ![e2, z, z] := by
    have h0 : (fun _ : Fin 3 => z) = Function.update ![e1, z, z] 0 z := by funext i; fin_cases i <;> rfl
    rw [h0, multilinear_split]; congr 2 <;> congr 1 <;> (funext i; fin_cases i <;> rfl)
  have hs1 : ∀ a : ℝ × ℝ, m ![a, z, z] = z.1 • m ![a, e1, z] + z.2 • m ![a, e2, z] := fun a => by
    have h1 : ![a, z, z] = Function.update ![a, e1, z] 1 z := by funext i; fin_cases i <;> rfl
    rw [h1, multilinear_split]; congr 2 <;> congr 1 <;> (funext i; fin_cases i <;> rfl)
  have hs2 : ∀ a b : ℝ × ℝ, m ![a, b, z] = z.1 • m ![a, b, e1] + z.2 • m ![a, b, e2] := fun a b => by
    have h2 : ![a, b, z] = Function.update ![a, b, e1] 2 z := by funext i; fin_cases i <;> rfl
    rw [h2, multilinear_split]; congr 2 <;> congr 1 <;> (funext i; fin_cases i <;> rfl)
  rw [hs0, hs1 e1, hs1 e2, hs2 e1 e1, hs2 e1 e2, hs2 e2 e1, hs2 e2 e2]
  ext <;> simp <;> ring

/-- **Analytic Degree-3 Jet Extraction**: any `AnalyticAt ℝ F 0` with `F 0 = 0` admits a unique
`J : Jet3` approximating `F` to `O(‖z‖⁴)` and `fderiv ℝ F` to `O(‖z‖³)`. -/
theorem exists_jet3_of_analyticAt {F : ℝ × ℝ → ℝ × ℝ} (hF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0) :
    ∃ J : Jet3,
      (∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖F z - J.eval z‖ ≤ C * ‖z‖ ^ 4) ∧
      (∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ v : ℝ × ℝ,
        ‖fderiv ℝ F z v - matApp (J.jac z) v‖ ≤ C * ‖z‖ ^ 3 * ‖v‖) := by
  obtain ⟨p, r, hp⟩ := hF
  set e1 : ℝ × ℝ := (1, 0); set e2 : ℝ × ℝ := (0, 1)
  have hp0 : p 0 (fun _ => 0) = 0 := by
    have := hp.coeff_zero (fun _ => 0); simpa [hF0] using this
  let v10 := p 1 ![e1]; let v01 := p 1 ![e2]
  let v20 := p 2 ![e1, e1]; let v11 := p 2 ![e1, e2] + p 2 ![e2, e1]; let v02 := p 2 ![e2, e2]
  let v30 := p 3 ![e1, e1, e1]
  let v21 := p 3 ![e1, e1, e2] + p 3 ![e1, e2, e1] + p 3 ![e2, e1, e1]
  let v12 := p 3 ![e1, e2, e2] + p 3 ![e2, e1, e2] + p 3 ![e2, e2, e1]
  let v03 := p 3 ![e2, e2, e2]
  let J : Jet3 :=
    ⟨⟨v10.1, v01.1, v20.1, v11.1, v02.1, v30.1, v21.1, v12.1, v03.1⟩,
     ⟨v10.2, v01.2, v20.2, v11.2, v02.2, v30.2, v21.2, v12.2, v03.2⟩⟩
  have hpart : ∀ z : ℝ × ℝ, p.partialSum 4 z = J.eval z := by
    intro z
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have h0 : p 0 (fun _ => z) = 0 := by
      have heq : (fun _ : Fin 0 => z) = (fun _ : Fin 0 => 0) := funext fun i => Fin.elim0 i
      rw [heq, hp0]
    rw [h0, zero_add, expand_multilinear_1 (p 1) z, expand_multilinear_2 (p 2) z,
      expand_multilinear_3 (p 3) z]
    ext <;> simp only [J, Jet3.eval, Poly3.eval, v10, v01, v20, v11, v02, v30, v21, v12, v03,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  obtain ⟨r', hr'0, hr'_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr'pos : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr'0)
  obtain ⟨a, _, C, _, happrox⟩ := hp.uniform_geometric_approx' hr'_lt
  have hO4 : ∃ C₁ : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖F z - J.eval z‖ ≤ C₁ * ‖z‖ ^ 4 := by
    refine ⟨C * (a / (r' : ℝ)) ^ 4, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr'pos] with z hz
    have hb := happrox z hz 4; rw [zero_add, hpart z] at hb
    calc ‖F z - J.eval z‖ ≤ C * (a * (‖z‖ / (r' : ℝ))) ^ 4 := hb
      _ = C * (a / (r' : ℝ)) ^ 4 * ‖z‖ ^ 4 := by ring
  let p_tail : FormalMultilinearSeries ℝ (ℝ × ℝ) (ℝ × ℝ) := fun k => if k < 4 then 0 else p k
  have hrad : p.radius ≤ p_tail.radius :=
    FormalMultilinearSeries.radius_le_of_le fun k => by
      dsimp only [p_tail]; split_ifs
      · simp
      · exact le_rfl
  have hp_tail : HasFPowerSeriesOnBall (fun z => F z - J.eval z) p_tail 0 r :=
    { r_le := hp.r_le.trans hrad
      r_pos := hp.r_pos
      hasSum := fun {y} hy => by
        rw [zero_add]
        have hsum_all := hp.hasSum hy; rw [zero_add] at hsum_all
        have hsum_fin : HasSum (fun k => (if k < 4 then p k else 0) (fun _ => y)) (J.eval y) := by
          have hJ_eq : J.eval y = ∑ k ∈ Finset.range 4, (if k < 4 then p k else 0) (fun _ => y) := by
            rw [← hpart y, FormalMultilinearSeries.partialSum]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [ite_eq_left (Finset.mem_range.mp hk)]
          rw [hJ_eq]
          exact hasSum_sum_of_ne_finset_zero fun k hk => by
            have hge : ¬ k < 4 := by simpa [Finset.mem_range] using hk
            rw [ite_eq_right hge]; rfl
        have hsub := hsum_all.sub hsum_fin
        have hfn : (fun k => p_tail k (fun _ => y)) =
            (fun k => p k (fun _ => y) - (if k < 4 then p k else 0) (fun _ => y)) := by
          funext k; dsimp only [p_tail]; split_ifs <;> simp
        rwa [hfn] }
  have hp_der : HasFPowerSeriesOnBall (fderiv ℝ (fun z => F z - J.eval z)) p_tail.derivSeries 0 r :=
    hp_tail.fderiv
  have hpart_der : ∀ z : ℝ × ℝ, p_tail.derivSeries.partialSum 3 z = 0 := by
    intro z
    simp only [FormalMultilinearSeries.partialSum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk3 : k < 3 := Finset.mem_range.mp hk
    have h0 : p_tail (k + 1) = 0 := by dsimp only [p_tail]; rw [ite_eq_left (by omega)]
    rw [FormalMultilinearSeries.derivSeries_eq_zero p_tail h0]; simp
  obtain ⟨a', _, C', _, happrox_d⟩ := hp_der.uniform_geometric_approx' hr'_lt
  have hO3 : ∃ C₂ : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ v : ℝ × ℝ,
      ‖fderiv ℝ F z v - matApp (J.jac z) v‖ ≤ C₂ * ‖z‖ ^ 3 * ‖v‖ := by
    refine ⟨C' * (a' / (r' : ℝ)) ^ 3, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr'pos] with z hz v
    have hz_eball : z ∈ Metric.eball (0 : ℝ × ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_eball, edist_zero_right]
      have hnn : ‖z‖₊ < r' := NNReal.coe_lt_coe.mp hz
      exact (ENNReal.coe_lt_coe.mpr hnn).trans hr'_lt
    have hdiffF : DifferentiableAt ℝ F z := (hp.analyticAt_of_mem hz_eball).differentiableAt
    have hdiffJ : DifferentiableAt ℝ J.eval z := (J.analyticAt_eval z).differentiableAt
    have hfsub : fderiv ℝ (fun w => F w - J.eval w) z = fderiv ℝ F z - fderiv ℝ J.eval z :=
      fderiv_sub hdiffF hdiffJ
    have hbd := happrox_d z hz 3
    rw [zero_add, hpart_der z, sub_zero, hfsub] at hbd
    have hv := ContinuousLinearMap.le_opNorm (fderiv ℝ F z - fderiv ℝ J.eval z) v
    rw [FunLike.coe_sub, Pi.sub_apply, J.fderiv_eval_apply z v] at hv
    calc ‖fderiv ℝ F z v - matApp (J.jac z) v‖
        ≤ ‖fderiv ℝ F z - fderiv ℝ J.eval z‖ * ‖v‖ := hv
      _ ≤ (C' * (a' * (‖z‖ / (r' : ℝ))) ^ 3) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
      _ = C' * (a' / (r' : ℝ)) ^ 3 * ‖z‖ ^ 3 * ‖v‖ := by ring
  exact ⟨J, hO4, hO3⟩

/-- If two analytic maps fixing `0` agree to `O(‖z‖⁴)`, their derivatives agree to `O(‖z‖³)`. -/
lemma fderiv_sub_O3_of_eval_O4 {F G : ℝ × ℝ → ℝ × ℝ}
    (hF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hG : AnalyticAt ℝ G 0) (hG0 : G 0 = 0)
    (hO4 : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖F z - G z‖ ≤ C * ‖z‖ ^ 4) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ v : ℝ × ℝ,
      ‖fderiv ℝ F z v - fderiv ℝ G z v‖ ≤ C * ‖z‖ ^ 3 * ‖v‖ := by
  obtain ⟨JF, ⟨CF, hCF⟩, ⟨CF', hCF'⟩⟩ := exists_jet3_of_analyticAt hF hF0
  obtain ⟨JG, ⟨CG, hCG⟩, ⟨CG', hCG'⟩⟩ := exists_jet3_of_analyticAt hG hG0
  obtain ⟨C0, hC0⟩ := hO4
  have hJeq : JF = JG := Jet3.eq_of_O4 ⟨CF + C0 + CG, by
    filter_upwards [hCF, hC0, hCG] with z h1 h2 h3
    calc ‖JF.eval z - JG.eval z‖
        = ‖-(F z - JF.eval z) + (F z - G z) + (G z - JG.eval z)‖ := by congr 1; abel
      _ ≤ ‖-(F z - JF.eval z) + (F z - G z)‖ + ‖G z - JG.eval z‖ := norm_add_le _ _
      _ ≤ ‖F z - JF.eval z‖ + ‖F z - G z‖ + ‖G z - JG.eval z‖ := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ _ := by linarith⟩
  subst hJeq
  refine ⟨CF' + CG', ?_⟩
  filter_upwards [hCF', hCG'] with z h1 h2 v
  calc ‖fderiv ℝ F z v - fderiv ℝ G z v‖
      = ‖(fderiv ℝ F z v - matApp (JF.jac z) v) - (fderiv ℝ G z v - matApp (JF.jac z) v)‖ := by
          congr 1; abel
    _ ≤ ‖fderiv ℝ F z v - matApp (JF.jac z) v‖ + ‖fderiv ℝ G z v - matApp (JF.jac z) v‖ :=
          norm_sub_le _ _
    _ ≤ _ := by linarith [h1 v, h2 v]

end AnalyticJetExtraction

end SmallParameterStandardMap.Rigidity.R08
