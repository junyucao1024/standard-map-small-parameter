module

public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# `R01` / `R02` Stage 3: `ZMod 3` Cubic Mean Cancellation and Complex Sine Taylor Bounds

Self-contained algebraic and holomorphic Taylor foundations for the mean cubic cancellation in
`R01` Part 2 (`eq. (6)`) and `R02` Sec 2 (`L125–130`), using targeted `Mathlib.*` imports only:

1. `ZMod 3` triple average `avg3`, zero-mean projection `projP` (`B(0)`), and skew derivative
   operator `skewQ eps` (`-i B'(0)`), with symmetry of `projP`, skew-symmetry of `skewQ`, and
   exact operator cancellation of the degree-2 and degree-3 `w'` terms (`R01` L106–111).
2. Exact trigonometric cancellation of degrees 1, 2, and 4 in `K`, and the exact degree-3 cubic
   coefficient `-sin(3 w) / 24` (`R01` L101–105, `R02` L127–128).
3. Quantitative complex-strip bounds (`|Im z| ≤ 2`), Lipschitz bound, and 3rd-order Taylor
   remainder `16 * ‖δ‖ ^ 4` for `Complex.sin` on `|Im θ| ≤ 1`, `‖δ‖ ≤ 1`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set

/-! ## 1. `ZMod 3` triple operators and exact degree-1..4 + `Q`-skewness cancellation -/

/-- One-third resonance frequency `ω = 2π / 3`. -/
noncomputable def omega3 : ℝ := 2 * Real.pi / 3

/-- Normalized three-term mean of a `ZMod 3` complex triple. -/
noncomputable def avg3 (u : ZMod 3 → ℂ) : ℂ := (u 0 + u 1 + u 2) / 3

/-- Constant-frequency multiplier `P = B(0)` projecting off the mean and dividing by `3`. -/
noncomputable def projP (u : ZMod 3 → ℂ) (r : ZMod 3) : ℂ := (u r - avg3 u) / 3

/-- First-derivative multiplier `Q = -i B'(0)` (`(Q u)_r = (eps / 9) (u_{r+1} - u_{r-1})`). -/
noncomputable def skewQ (eps : ℝ) (u : ZMod 3 → ℂ) (r : ZMod 3) : ℂ :=
  ((eps : ℂ) / 9) * (u (r + 1) - u (r - 1))

-- Pass sums and scalar factors through these operators before expanding
-- the Taylor coefficients, which themselves contain projections.
lemma avg3_add (u v : ZMod 3 → ℂ) :
    avg3 (fun r => u r + v r) = avg3 u + avg3 v := by
  dsimp [avg3]
  rw [add_add_add_comm (u 0), add_add_add_comm, add_div]

lemma avg3_sub (u v : ZMod 3 → ℂ) :
    avg3 (fun r => u r - v r) = avg3 u - avg3 v := by
  dsimp [avg3]
  rw [sub_add_sub_comm, sub_add_sub_comm, sub_div]

lemma avg3_const_mul (a : ℂ) (u : ZMod 3 → ℂ) :
    avg3 (fun r => a * u r) = a * avg3 u := by
  dsimp [avg3]
  rw [← mul_add, ← mul_add, mul_div_assoc]

lemma projP_add (u v : ZMod 3 → ℂ) (r : ZMod 3) :
    projP (fun s => u s + v s) r = projP u r + projP v r := by
  rw [projP, avg3_add, projP, projP, add_sub_add_comm, add_div]

lemma projP_sub (u v : ZMod 3 → ℂ) (r : ZMod 3) :
    projP (fun s => u s - v s) r = projP u r - projP v r := by
  rw [projP, avg3_sub, projP, projP, sub_sub_sub_comm, sub_div]

lemma projP_const_mul (a : ℂ) (u : ZMod 3 → ℂ) (r : ZMod 3) :
    projP (fun s => a * u s) r = a * projP u r := by
  rw [projP, avg3_const_mul, projP, ← mul_sub, mul_div_assoc]

lemma skewQ_const_mul (eps : ℝ) (a : ℂ) (u : ZMod 3 → ℂ) (r : ZMod 3) :
    skewQ eps (fun s => a * u s) r = a * skewQ eps u r := by
  rw [skewQ, skewQ, ← mul_sub, mul_left_comm]

lemma zmod3_cases (P : ZMod 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ r, P r := by
  intro r; fin_cases r; exacts [h0, h1, h2]

lemma avg3_projP (u : ZMod 3 → ℂ) : avg3 (projP u) = 0 := by
  dsimp [avg3, projP]; ring

lemma projP_symm (u v : ZMod 3 → ℂ) :
    avg3 (fun r => u r * projP v r) = avg3 (fun r => projP u r * v r) := by
  dsimp [avg3, projP]; ring

lemma avg3_skewQ (eps : ℝ) (u : ZMod 3 → ℂ) : avg3 (skewQ eps u) = 0 := by
  have h01 : (0 : ZMod 3) + 1 = 1 := by decide
  have h0m : (0 : ZMod 3) - 1 = 2 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h1m : (1 : ZMod 3) - 1 = 0 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have h2m : (2 : ZMod 3) - 1 = 1 := by decide
  dsimp [avg3, skewQ]; rw [h01, h0m, h11, h1m, h21, h2m]; ring

lemma skewQ_skew (eps : ℝ) (u v : ZMod 3 → ℂ) :
    avg3 (fun r => u r * skewQ eps v r) = -avg3 (fun r => skewQ eps u r * v r) := by
  have h01 : (0 : ZMod 3) + 1 = 1 := by decide
  have h0m : (0 : ZMod 3) - 1 = 2 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h1m : (1 : ZMod 3) - 1 = 0 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have h2m : (2 : ZMod 3) - 1 = 1 := by decide
  dsimp [avg3, skewQ]; rw [h01, h0m, h11, h1m, h21, h2m]; ring

lemma skewQ_self_orth (eps : ℝ) (u : ZMod 3 → ℂ) :
    avg3 (fun r => u r * skewQ eps u r) = 0 := by
  have h := skewQ_skew eps u u
  have h2 : (2 : ℂ) * avg3 (fun r => u r * skewQ eps u r) = 0 := by
    have hc : ∀ r, skewQ eps u r * u r = u r * skewQ eps u r := fun _ => mul_comm _ _
    simp_rw [hc] at h; linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Pure operator cancellation of the degree-3 `w'` term in `R01` L108–111 for any triples. -/
theorem skew_projP_degree3_cancel (eps : ℝ) (a0 a1 a2 : ZMod 3 → ℂ) :
    avg3 (fun r =>
      a1 r * skewQ eps (fun s => a2 s * projP a0 s + a1 s * projP a1 s) r +
      a1 r * projP (fun s => a1 s * skewQ eps a1 s) r +
      a2 r * projP a0 r * skewQ eps a1 r) = 0 := by
  let H : ZMod 3 → ℂ := fun s => a2 s * projP a0 s + a1 s * projP a1 s
  have hsplit : avg3 (fun r =>
      a1 r * skewQ eps H r + a1 r * projP (fun s => a1 s * skewQ eps a1 s) r +
      a2 r * projP a0 r * skewQ eps a1 r) =
      avg3 (fun r => a1 r * skewQ eps H r) +
      avg3 (fun r => a1 r * projP (fun s => a1 s * skewQ eps a1 s) r) +
      avg3 (fun r => a2 r * projP a0 r * skewQ eps a1 r) := by
    dsimp [avg3]; ring
  change avg3 (fun r =>
    a1 r * skewQ eps H r + a1 r * projP (fun s => a1 s * skewQ eps a1 s) r +
    a2 r * projP a0 r * skewQ eps a1 r) = 0
  rw [hsplit, skewQ_skew eps a1 H, projP_symm a1 (fun s => a1 s * skewQ eps a1 s)]
  dsimp [avg3, H]; ring

/-- Shifted phase `r ω + w` (`r ∈ ZMod 3`). -/
noncomputable def phase3 (r : ZMod 3) (w : ℂ) : ℂ := (((r.val : ℝ) * omega3 : ℝ) : ℂ) + w

noncomputable def g0 (w : ℂ) (r : ZMod 3) : ℂ := -Complex.sin (phase3 r w)
noncomputable def g1 (w : ℂ) (r : ZMod 3) : ℂ := -Complex.cos (phase3 r w)
noncomputable def g2 (w : ℂ) (r : ZMod 3) : ℂ := Complex.sin (phase3 r w)
noncomputable def g3 (w : ℂ) (r : ZMod 3) : ℂ := Complex.cos (phase3 r w)

lemma sin_cos_phase3 (w : ℂ) :
    let rt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    Complex.sin (phase3 0 w) = Complex.sin w ∧
    Complex.cos (phase3 0 w) = Complex.cos w ∧
    Complex.sin (phase3 1 w) = -(1 / 2 : ℂ) * Complex.sin w + (rt3 / 2) * Complex.cos w ∧
    Complex.cos (phase3 1 w) = -(1 / 2 : ℂ) * Complex.cos w - (rt3 / 2) * Complex.sin w ∧
    Complex.sin (phase3 2 w) = -(1 / 2 : ℂ) * Complex.sin w - (rt3 / 2) * Complex.cos w ∧
    Complex.cos (phase3 2 w) = -(1 / 2 : ℂ) * Complex.cos w + (rt3 / 2) * Complex.sin w := by
  intro rt3
  have hv0 : ((0 : ZMod 3).val : ℝ) = 0 := by exact_mod_cast (by decide : (0 : ZMod 3).val = 0)
  have hv1 : ((1 : ZMod 3).val : ℝ) = 1 := by exact_mod_cast (by decide : (1 : ZMod 3).val = 1)
  have hv2 : ((2 : ZMod 3).val : ℝ) = 2 := by exact_mod_cast (by decide : (2 : ZMod 3).val = 2)
  have hs1 : Real.sin omega3 = Real.sqrt 3 / 2 := by
    unfold omega3
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc1 : Real.cos omega3 = -(1 / 2 : ℝ) := by
    unfold omega3
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * omega3) = -(Real.sqrt 3 / 2) := by
    unfold omega3
    rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
  have hc2 : Real.cos (2 * omega3) = -(1 / 2 : ℝ) := by
    unfold omega3
    rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold phase3; rw [hv0, zero_mul, Complex.ofReal_zero, zero_add]
  · unfold phase3; rw [hv0, zero_mul, Complex.ofReal_zero, zero_add]
  · unfold phase3; rw [hv1, one_mul, Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      hs1, hc1]; dsimp [rt3]; push_cast; ring
  · unfold phase3; rw [hv1, one_mul, Complex.cos_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      hs1, hc1]; dsimp [rt3]; push_cast; ring
  · unfold phase3; rw [hv2, Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      hs2, hc2]; dsimp [rt3]; push_cast; ring
  · unfold phase3; rw [hv2, Complex.cos_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      hs2, hc2]; dsimp [rt3]; push_cast; ring

/-- First three formal `K`-expansion coefficients of `v = -P N(w + v)`. -/
noncomputable def vCoeff1 (w : ℂ) : ZMod 3 → ℂ := fun r => -projP (g0 w) r
noncomputable def vCoeff2 (w : ℂ) : ZMod 3 → ℂ := fun r => -projP (fun s => g1 w s * vCoeff1 w s) r
noncomputable def vCoeff3 (w : ℂ) : ZMod 3 → ℂ :=
  fun r => -projP (fun s => g1 w s * vCoeff2 w s + (1 / 2 : ℂ) * g2 w s * (vCoeff1 w s) ^ 2) r

/-- Complete frozen mean-cancellation theorem (`R01` Part 2 L101–105 & `R02` Sec 2 L125–130):
degrees 1, 2, and 4 vanish identically, while degree 3 equals `-sin(3 w) / 24`. -/
theorem frozen_mean_cancellations (w : ℂ) :
    avg3 (g0 w) = 0 ∧
    (∀ r, vCoeff1 w r = Complex.sin (phase3 r w) / 3) ∧
    avg3 (fun r => g1 w r * vCoeff1 w r) = 0 ∧
    avg3 (fun r => g1 w r * vCoeff2 w r + (1 / 2 : ℂ) * g2 w r * (vCoeff1 w r) ^ 2) =
      -Complex.sin (3 * w) / 24 ∧
    avg3 (fun r => g1 w r * vCoeff3 w r + g2 w r * vCoeff1 w r * vCoeff2 w r +
      (1 / 6 : ℂ) * g3 w r * (vCoeff1 w r) ^ 3) = 0 := by
  obtain ⟨hs0, hc0, hs1, hc1, hs2, hc2⟩ := sin_cos_phase3 w
  set rt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hrt3 : rt3 ^ 2 = 3 := by
    dsimp [rt3]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hrt3_4 : rt3 ^ 4 = 9 := by
    calc rt3 ^ 4 = (rt3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hrt3]; norm_num
  have hsc : (Complex.sin w) ^ 2 + (Complex.cos w) ^ 2 = 1 := Complex.sin_sq_add_cos_sq w
  have hsin3 : Complex.sin (3 * w) = 3 * Complex.sin w - 4 * (Complex.sin w) ^ 3 :=
    Complex.sin_three_mul w
  have hdeg1 : avg3 (g0 w) = 0 := by
    dsimp [avg3, g0]; rw [hs0, hs1, hs2]; ring
  have hv1 : ∀ r, vCoeff1 w r = Complex.sin (phase3 r w) / 3 := by
    intro r; dsimp [vCoeff1, projP]; rw [hdeg1]; dsimp [g0]; ring
  have hdeg2 : avg3 (fun r => g1 w r * vCoeff1 w r) = 0 := by
    simp_rw [hv1]; dsimp [avg3, g1]; rw [hs0, hc0, hs1, hc1, hs2, hc2]
    linear_combination ((1 / 18 : ℂ) * Complex.cos w * Complex.sin w) * hrt3
  have hv2 : ∀ r, vCoeff2 w r = Complex.cos (phase3 r w) * Complex.sin (phase3 r w) / 9 := by
    intro r; dsimp [vCoeff2, projP]; rw [hdeg2, hv1 r]; dsimp [g1]; ring
  have hdeg3 : avg3 (fun r => g1 w r * vCoeff2 w r + (1 / 2 : ℂ) * g2 w r * (vCoeff1 w r) ^ 2) =
      -Complex.sin (3 * w) / 24 := by
    simp_rw [hv1, hv2]; dsimp [avg3, g1, g2]
    rw [hs0, hc0, hs1, hc1, hs2, hc2, hsin3]
    ring_nf; simp only [hrt3]
    linear_combination (-(1 / 8 : ℂ) * Complex.sin w) * hsc
  have hv3 : ∀ r, vCoeff3 w r =
      -((g1 w r * vCoeff2 w r + (1 / 2 : ℂ) * g2 w r * (vCoeff1 w r) ^ 2) +
        Complex.sin (3 * w) / 24) / 3 := by
    intro r; dsimp [vCoeff3, projP]; rw [hdeg3]; ring
  refine ⟨hdeg1, hv1, hdeg2, hdeg3, ?_⟩
  simp_rw [hv3, hv1, hv2]; dsimp [avg3, g1, g2, g3]
  rw [hs0, hc0, hs1, hc1, hs2, hc2, hsin3]
  ring_nf
  simp only [hrt3, hrt3_4]
  ring

/-! ## 2. Complex sine strip bounds, Lipschitz bound, and 3rd-order Taylor remainder -/

lemma norm_complex_sin_cos_le_16 {z : ℂ} (hz : |z.im| ≤ 2) :
    ‖Complex.sin z‖ ≤ 16 ∧ ‖Complex.cos z‖ ≤ 16 := by
  have he_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have he1_le4 : Real.exp 1 ≤ 4 := by
    have hprod : Real.exp 1 * (Real.exp (-1 / 2)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add,
        show (1 : ℝ) + (-1 / 2 + -1 / 2) = 0 by ring, Real.exp_zero]
    have hsq : (1 / 4 : ℝ) ≤ (Real.exp (-1 / 2)) ^ 2 := by nlinarith
    nlinarith [Real.exp_pos 1]
  have he2_le16 : Real.exp 2 ≤ 16 := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  rw [abs_le] at hz
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ 16 := by
    rw [Complex.norm_exp, show (z * Complex.I).re = -z.im by simp]
    exact (Real.exp_le_exp.mpr (by linarith)).trans he2_le16
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ 16 := by
    rw [Complex.norm_exp, show (-z * Complex.I).re = z.im by simp]
    exact (Real.exp_le_exp.mpr hz.2).trans he2_le16
  constructor
  · rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have hsub := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
    linarith
  · rw [Complex.cos, norm_div, Complex.norm_ofNat]
    have hadd := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
    linarith

/-- Radial complex MVT bound along the segment `[0, z]`. -/
lemma norm_apply_le_of_radial_deriv {g g' : ℂ → ℂ} {z : ℂ} {M : ℝ} (hg0 : g 0 = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' ((t : ℂ) * z)) ((t : ℂ) * z))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' ((t : ℂ) * z)‖ ≤ M) :
    ‖g z‖ ≤ M * ‖z‖ := by
  let f : ℝ → ℂ := fun t => g ((t : ℂ) * z)
  have hdf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (z * g' ((t : ℂ) * z)) (Icc 0 1) t := by
    intro t ht
    have hi : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hcomp := (hd t ht).scomp t hi
    rw [smul_eq_mul] at hcomp
    exact hcomp.hasDerivWithinAt
  have hbf : ∀ t ∈ Icc (0 : ℝ) 1, ‖z * g' ((t : ℂ) * z)‖ ≤ M * ‖z‖ := fun t ht => by
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg z)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdf hbf ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f, hg0] using hmvt

lemma complex_sin_lipschitz_strip {θ δ₁ δ₂ : ℂ} (hθ : |θ.im| ≤ 1)
    (h1 : ‖δ₁‖ ≤ 1) (h2 : ‖δ₂‖ ≤ 1) :
    ‖Complex.sin (θ + δ₁) - Complex.sin (θ + δ₂)‖ ≤ 16 * ‖δ₁ - δ₂‖ := by
  let g : ℂ → ℂ := fun z => Complex.sin (θ + δ₂ + z) - Complex.sin (θ + δ₂)
  have h := norm_apply_le_of_radial_deriv (g := g)
    (g' := fun z => Complex.cos (θ + δ₂ + z)) (z := δ₁ - δ₂) (M := 16)
    (by simp [g])
    (fun t _ => by
      have h1 := ((hasDerivAt_id ((t : ℂ) * (δ₁ - δ₂))).const_add (θ + δ₂)).csin.sub_const
        (Complex.sin (θ + δ₂))
      convert h1 using 1
      · rfl
      · simp)
    (fun t ⟨ht0, ht1⟩ => by
      have hcomb : θ + δ₂ + (t : ℂ) * (δ₁ - δ₂) = θ + (((1 - t : ℝ) : ℂ) * δ₂ + (t : ℂ) * δ₁) := by
        push_cast; ring
      have him : |(θ + δ₂ + (t : ℂ) * (δ₁ - δ₂)).im| ≤ 2 := by
        rw [hcomb]
        have hδ : |(((1 - t : ℝ) : ℂ) * δ₂ + (t : ℂ) * δ₁).im| ≤ 1 := by
          refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
          nlinarith
        have hadd := (abs_add_le θ.im (((1 - t : ℝ) : ℂ) * δ₂ + (t : ℂ) * δ₁).im).trans
          (add_le_add hθ hδ)
        simpa [Complex.add_im] using hadd.trans_eq (by norm_num)
      exact (norm_complex_sin_cos_le_16 him).2)
  have hgoal : g (δ₁ - δ₂) = Complex.sin (θ + δ₁) - Complex.sin (θ + δ₂) := by
    dsimp [g]; congr 2; ring
  rwa [hgoal] at h

/-- Third-order complex Taylor remainder for `sin(θ + δ)` on `|Im θ| ≤ 1`, `‖δ‖ ≤ 1`. -/
theorem complex_sin_taylor3_strip {θ δ : ℂ} (hθ : |θ.im| ≤ 1) (hδ : ‖δ‖ ≤ 1) :
    ‖Complex.sin (θ + δ) - (Complex.sin θ + Complex.cos θ * δ -
      (1 / 2 : ℂ) * Complex.sin θ * δ ^ 2 - (1 / 6 : ℂ) * Complex.cos θ * δ ^ 3)‖ ≤
      16 * ‖δ‖ ^ 4 := by
  let g1c : ℂ → ℂ := fun z => Complex.cos (θ + z) - Complex.cos θ
  let g2s : ℂ → ℂ := fun z => Complex.sin (θ + z) - (Complex.sin θ + Complex.cos θ * z)
  let g3c : ℂ → ℂ := fun z => Complex.cos (θ + z) -
    (Complex.cos θ - Complex.sin θ * z - (1 / 2 : ℂ) * Complex.cos θ * z ^ 2)
  let g4f : ℂ → ℂ := fun z => Complex.sin (θ + z) -
    (Complex.sin θ + Complex.cos θ * z - (1 / 2 : ℂ) * Complex.sin θ * z ^ 2 -
      (1 / 6 : ℂ) * Complex.cos θ * z ^ 3)
  have hb1c : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g1c z‖ ≤ 16 * ‖z‖ := fun z hz =>
    norm_apply_le_of_radial_deriv (g := g1c) (g' := fun w => -Complex.sin (θ + w)) (z := z) (M := 16)
      (by simp [g1c])
      (fun t _ => by
        let w := (t : ℂ) * z
        convert ((hasDerivAt_id w).const_add θ).ccos.sub_const (Complex.cos θ) using 1
        · rfl
        · simp [w])
      (fun t ⟨ht0, ht1⟩ => by
        rw [norm_neg]
        have him : |(θ + (t : ℂ) * z).im| ≤ 2 := by
          have hz_im : |((t : ℂ) * z).im| ≤ 1 := by
            refine (Complex.abs_im_le_norm _).trans ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]; nlinarith [norm_nonneg z]
          exact ((abs_add_le θ.im _).trans (add_le_add hθ hz_im)).trans_eq (by norm_num)
        exact (norm_complex_sin_cos_le_16 him).1)
  have hb2s : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g2s z‖ ≤ 16 * ‖z‖ ^ 2 := fun z hz => by
    have h := norm_apply_le_of_radial_deriv (g := g2s) (g' := g1c) (z := z)
      (M := 16 * ‖z‖) (by simp [g2s])
      (fun t _ => by
        let w := (t : ℂ) * z
        convert ((hasDerivAt_id w).const_add θ).csin.sub
          ((hasDerivAt_const w (Complex.sin θ)).add
            ((hasDerivAt_id w).const_mul (Complex.cos θ))) using 1
        · ext x; dsimp [g2s]
        · dsimp [g1c, w]; ring)
      (fun t ⟨ht0, ht1⟩ => by
        have htz : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
          exact mul_le_of_le_one_left (norm_nonneg z) ht1
        exact (hb1c _ (htz.trans hz)).trans (by nlinarith))
    exact h.trans_eq (by ring)
  have hb3c : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g3c z‖ ≤ 16 * ‖z‖ ^ 3 := fun z hz => by
    have h := norm_apply_le_of_radial_deriv (g := g3c) (g' := fun w => -g2s w) (z := z)
      (M := 16 * ‖z‖ ^ 2) (by simp [g3c])
      (fun t _ => by
        let w := (t : ℂ) * z
        convert ((hasDerivAt_id w).const_add θ).ccos.sub
          (((hasDerivAt_const w (Complex.cos θ)).sub
            ((hasDerivAt_id w).const_mul (Complex.sin θ))).sub
            (((hasDerivAt_pow 2 w).const_mul ((1 / 2 : ℂ) * Complex.cos θ)))) using 1
        · ext x; dsimp [g3c]
        · dsimp [g2s, w]; ring)
      (fun t ⟨ht0, ht1⟩ => by
        have htz : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
          exact mul_le_of_le_one_left (norm_nonneg z) ht1
        rw [norm_neg]
        exact (hb2s _ (htz.trans hz)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htz 2) (by norm_num)))
    exact h.trans_eq (by ring)
  have h := norm_apply_le_of_radial_deriv (g := g4f) (g' := g3c) (z := δ)
    (M := 16 * ‖δ‖ ^ 3) (by simp [g4f])
    (fun t _ => by
      let w := (t : ℂ) * δ
      convert ((hasDerivAt_id w).const_add θ).csin.sub
        ((((hasDerivAt_const w (Complex.sin θ)).add
          ((hasDerivAt_id w).const_mul (Complex.cos θ))).sub
          ((hasDerivAt_pow 2 w).const_mul ((1 / 2 : ℂ) * Complex.sin θ))).sub
          ((hasDerivAt_pow 3 w).const_mul ((1 / 6 : ℂ) * Complex.cos θ))) using 1
      · ext x; dsimp [g4f]
      · dsimp [g3c, w]; ring)
    (fun t ⟨ht0, ht1⟩ => by
      have htd : ‖(t : ℂ) * δ‖ ≤ ‖δ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg δ) ht1
      exact (hb3c _ (htd.trans hδ)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htd 3) (by norm_num)))
  exact h.trans_eq (by ring)

end R01
end Splitting
end SmallParameterStandardMap
