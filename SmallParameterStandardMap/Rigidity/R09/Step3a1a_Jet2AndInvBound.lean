module

public import SmallParameterStandardMap.Rigidity.R24.Step2b1_VStarExpComparison

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a1a): 2-Jet Calculus, `SL₂` Inverse Operator Bound, & Jet Series Definitions

Provides:
1. `Jet2` & `HasJet2`: algebraic 2-jet triple `(a₀, a₁, a₂)` at `0` with closure under `const`,
   `add`, `smul`, `sub`, `mul`, `div`, and `cosComp`.
2. `norm2_cocycleStep_inv_le` and `matNorm2_cocycleStep_back_one_le`: sharp `SL₂` inverse
   operator-norm bounds (`R09` L148).
3. `jetQuadTerm`, `jetQuadCoeff`, `jetCubTerm`, `jetCubCoeff` and their homogeneity (`c²`, `c³`).
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.TwoPeak.R18
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 1. 2-Jet Calculus at `0` -/

/-- Taylor 2-jet `(c0, c1, c2)` representing `c0 + c1 t + c2 t² + O(t³)` at `0`. -/
structure Jet2 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ

/-- `f : ℝ → ℝ` is twice differentiable at `0` with 2-jet `J = (f 0, f' 0, f'' 0 / 2)`. -/
def HasJet2 (f : ℝ → ℝ) (J : Jet2) : Prop :=
  (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t) ∧
  DifferentiableAt ℝ (deriv f) 0 ∧
  f 0 = J.c0 ∧ deriv f 0 = J.c1 ∧ iteratedDeriv 2 f 0 / 2 = J.c2

namespace Jet2

def const (c : ℝ) : Jet2 := ⟨c, 0, 0⟩
def add (a b : Jet2) : Jet2 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
def sub (a b : Jet2) : Jet2 := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
def smul (c : ℝ) (a : Jet2) : Jet2 := ⟨c * a.c0, c * a.c1, c * a.c2⟩
def mul (a b : Jet2) : Jet2 :=
  ⟨a.c0 * b.c0, a.c1 * b.c0 + a.c0 * b.c1, a.c2 * b.c0 + a.c1 * b.c1 + a.c0 * b.c2⟩
def div (a b : Jet2) : Jet2 :=
  ⟨a.c0 / b.c0, (a.c1 * b.c0 - a.c0 * b.c1) / b.c0 ^ 2,
   (a.c2 * b.c0 ^ 2 - a.c1 * b.c0 * b.c1 + a.c0 * (b.c1 ^ 2 - b.c0 * b.c2)) / b.c0 ^ 3⟩
def cosComp (a : Jet2) : Jet2 :=
  ⟨Real.cos a.c0, -Real.sin a.c0 * a.c1,
   -Real.sin a.c0 * a.c2 - (1 / 2 : ℝ) * Real.cos a.c0 * a.c1 ^ 2⟩

end Jet2

private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) :
    iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma hasJet2_const (c : ℝ) : HasJet2 (fun _ => c) (Jet2.const c) := by
  have hd : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := funext fun x => deriv_const x c
  refine ⟨Eventually.of_forall fun _ => differentiableAt_const c, by rw [hd]; exact differentiableAt_const 0,
    rfl, deriv_const 0 c, ?_⟩
  rw [iteratedDeriv_two_eq]; simp [Jet2.const]

lemma hasJet2_add {f g : ℝ → ℝ} {a b : Jet2} (hf : HasJet2 f a) (hg : HasJet2 g b) :
    HasJet2 (fun t => f t + g t) (Jet2.add a b) := by
  have hev : deriv (fun t => f t + g t) =ᶠ[𝓝 0] fun t => deriv f t + deriv g t := by
    filter_upwards [hf.1, hg.1] with t hft hgt
    exact (hft.hasDerivAt.add hgt.hasDerivAt).deriv
  have hd_sum : HasDerivAt (fun t => deriv f t + deriv g t) (deriv (deriv f) 0 + deriv (deriv g) 0) 0 :=
    hf.2.1.hasDerivAt.add hg.2.1.hasDerivAt
  refine ⟨by filter_upwards [hf.1, hg.1] with t h1 h2; exact h1.add h2,
    (Filter.EventuallyEq.differentiableAt_iff hev).mpr hd_sum.differentiableAt,
    by simp [Jet2.add, hf.2.2.1, hg.2.2.1], ?_, ?_⟩
  · rw [hev.self_of_nhds]; dsimp only; rw [hf.2.2.2.1, hg.2.2.2.1]; rfl
  · rw [iteratedDeriv_two_eq, hev.deriv_eq, hd_sum.deriv, ← iteratedDeriv_two_eq f,
      ← iteratedDeriv_two_eq g, add_div, hf.2.2.2.2, hg.2.2.2.2]; rfl

lemma hasJet2_smul (c : ℝ) {f : ℝ → ℝ} {a : Jet2} (hf : HasJet2 f a) :
    HasJet2 (fun t => c * f t) (Jet2.smul c a) := by
  have hev : deriv (fun t => c * f t) =ᶠ[𝓝 0] fun t => c * deriv f t := by
    filter_upwards [hf.1] with t hft
    exact (hft.hasDerivAt.const_mul c).deriv
  have hd_sm : HasDerivAt (fun t => c * deriv f t) (c * deriv (deriv f) 0) 0 :=
    hf.2.1.hasDerivAt.const_mul c
  refine ⟨by filter_upwards [hf.1] with t h1; exact h1.const_mul c,
    (Filter.EventuallyEq.differentiableAt_iff hev).mpr hd_sm.differentiableAt,
    by simp [Jet2.smul, hf.2.2.1], ?_, ?_⟩
  · rw [hev.self_of_nhds]; dsimp only; rw [hf.2.2.2.1]; rfl
  · rw [iteratedDeriv_two_eq, hev.deriv_eq, hd_sm.deriv, ← iteratedDeriv_two_eq f,
      mul_div_assoc, hf.2.2.2.2]; rfl

lemma hasJet2_sub {f g : ℝ → ℝ} {a b : Jet2} (hf : HasJet2 f a) (hg : HasJet2 g b) :
    HasJet2 (fun t => f t - g t) (Jet2.sub a b) := by
  have h := hasJet2_add hf (hasJet2_smul (-1) hg)
  have hfun : (fun t => f t + (-1) * g t) = (fun t => f t - g t) := funext fun t => by ring
  rw [hfun] at h
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · rw [h.2.2.1]; simp only [Jet2.sub, Jet2.add, Jet2.smul]; ring
  · rw [h.2.2.2.1]; simp only [Jet2.sub, Jet2.add, Jet2.smul]; ring
  · rw [h.2.2.2.2]; simp only [Jet2.sub, Jet2.add, Jet2.smul]; ring

lemma hasJet2_mul {f g : ℝ → ℝ} {a b : Jet2} (hf : HasJet2 f a) (hg : HasJet2 g b) :
    HasJet2 (fun t => f t * g t) (Jet2.mul a b) := by
  have hev : deriv (fun t => f t * g t) =ᶠ[𝓝 0] fun t => deriv f t * g t + f t * deriv g t := by
    filter_upwards [hf.1, hg.1] with t hft hgt
    exact (hft.hasDerivAt.mul hgt.hasDerivAt).deriv
  have hf0 := hf.1.self_of_nhds.hasDerivAt
  have hg0 := hg.1.self_of_nhds.hasDerivAt
  have hprod : HasDerivAt (fun t => deriv f t * g t + f t * deriv g t)
      ((deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0) +
       (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0)) 0 :=
    (hf.2.1.hasDerivAt.mul hg0).add (hf0.mul hg.2.1.hasDerivAt)
  refine ⟨by filter_upwards [hf.1, hg.1] with t h1 h2; exact h1.mul h2,
    (Filter.EventuallyEq.differentiableAt_iff hev).mpr hprod.differentiableAt,
    by simp [Jet2.mul, hf.2.2.1, hg.2.2.1], ?_, ?_⟩
  · rw [hev.self_of_nhds]; dsimp only; rw [hf.2.2.1, hg.2.2.1, hf.2.2.2.1, hg.2.2.2.1]; rfl
  · rw [iteratedDeriv_two_eq, hev.deriv_eq, hprod.deriv, ← iteratedDeriv_two_eq f,
      ← iteratedDeriv_two_eq g]
    have hfa2 : iteratedDeriv 2 f 0 = 2 * a.c2 := by linarith [hf.2.2.2.2]
    have hgb2 : iteratedDeriv 2 g 0 = 2 * b.c2 := by linarith [hg.2.2.2.2]
    dsimp only [Jet2.mul]; rw [hf.2.2.1, hg.2.2.1, hf.2.2.2.1, hg.2.2.2.1, hfa2, hgb2]; ring

lemma hasJet2_div {f g : ℝ → ℝ} {a b : Jet2} (hf : HasJet2 f a) (hg : HasJet2 g b)
    (hb0 : b.c0 ≠ 0) : HasJet2 (fun t => f t / g t) (Jet2.div a b) := by
  have hg0_ne : g 0 ≠ 0 := by rwa [hg.2.2.1]
  have hne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≠ 0 := hg.1.self_of_nhds.continuousAt.eventually_ne hg0_ne
  have hev : deriv (fun t => f t / g t) =ᶠ[𝓝 0] fun t => (deriv f t * g t - f t * deriv g t) / g t ^ 2 := by
    filter_upwards [hf.1, hg.1, hne_ev] with t hft hgt hne
    exact (hft.hasDerivAt.div hgt.hasDerivAt hne).deriv
  have hf0 := hf.1.self_of_nhds.hasDerivAt
  have hg0 := hg.1.self_of_nhds.hasDerivAt
  have hnum := (hf.2.1.hasDerivAt.mul hg0).sub (hf0.mul hg.2.1.hasDerivAt)
  have hden := hg0.pow 2
  have hq := hnum.div hden (pow_ne_zero 2 hg0_ne)
  refine ⟨by filter_upwards [hf.1, hg.1, hne_ev] with t h1 h2 hne; exact h1.div h2 hne,
    (Filter.EventuallyEq.differentiableAt_iff hev).mpr hq.differentiableAt,
    by simp [Jet2.div, hf.2.2.1, hg.2.2.1], ?_, ?_⟩
  · rw [hev.self_of_nhds]; dsimp only; rw [hf.2.2.1, hg.2.2.1, hf.2.2.2.1, hg.2.2.2.1]; rfl
  · rw [iteratedDeriv_two_eq, hev.deriv_eq]
    have hq_d : deriv (fun t => (deriv f t * g t - f t * deriv g t) / g t ^ 2) 0 =
        (((deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0 - (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0)) *
          g 0 ^ 2 - (deriv f 0 * g 0 - f 0 * deriv g 0) * ((2 : ℕ) * g 0 ^ (2 - 1) * deriv g 0)) /
          (g 0 ^ 2) ^ 2) := hq.deriv
    rw [hq_d, ← iteratedDeriv_two_eq f, ← iteratedDeriv_two_eq g]
    have hfa2 : iteratedDeriv 2 f 0 = 2 * a.c2 := by linarith [hf.2.2.2.2]
    have hgb2 : iteratedDeriv 2 g 0 = 2 * b.c2 := by linarith [hg.2.2.2.2]
    dsimp only [Jet2.div]
    rw [hf.2.2.1, hg.2.2.1, hf.2.2.2.1, hg.2.2.2.1, hfa2, hgb2]
    field_simp [hb0]; ring

lemma hasJet2_cosComp {f : ℝ → ℝ} {a : Jet2} (hf : HasJet2 f a) :
    HasJet2 (fun t => Real.cos (f t)) (Jet2.cosComp a) := by
  have hev : deriv (fun t => Real.cos (f t)) =ᶠ[𝓝 0] fun t => -Real.sin (f t) * deriv f t := by
    filter_upwards [hf.1] with t hft
    exact hft.hasDerivAt.cos.deriv
  have hf0 := hf.1.self_of_nhds.hasDerivAt
  have hnsin : HasDerivAt (fun t => -Real.sin (f t)) (-(Real.cos (f 0) * deriv f 0)) 0 :=
    hf0.sin.neg
  have hm := hnsin.mul hf.2.1.hasDerivAt
  refine ⟨by filter_upwards [hf.1] with t h1; exact h1.cos,
    (Filter.EventuallyEq.differentiableAt_iff hev).mpr hm.differentiableAt,
    by simp [Jet2.cosComp, hf.2.2.1], ?_, ?_⟩
  · rw [hev.self_of_nhds]; dsimp only; rw [hf.2.2.1, hf.2.2.2.1]; rfl
  · rw [iteratedDeriv_two_eq, hev.deriv_eq]
    have hm_d : deriv (fun t => -Real.sin (f t) * deriv f t) 0 =
        -(Real.cos (f 0) * deriv f 0) * deriv f 0 + -Real.sin (f 0) * deriv (deriv f) 0 := hm.deriv
    rw [hm_d, ← iteratedDeriv_two_eq f]
    have hfa2 : iteratedDeriv 2 f 0 = 2 * a.c2 := by linarith [hf.2.2.2.2]
    dsimp only [Jet2.cosComp]
    rw [hf.2.2.1, hf.2.2.2.1, hfa2]; ring

/-! ### 2. `SL₂` inverse operator-norm bounds (`R09` L148) -/

lemma norm2_cocycleStep_inv_le {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} (hw : w ∈ scheduleRegSet A d) {l k : ℤ}
    (x : ℝ × ℝ) :
    let a := norm2 (matApp (cocycleStep A d w l k) (unitS A d (orbitAt A d w l)))
    norm2 (matApp (cocycleStep A d w k l) x) ≤
      (a * |det2 (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l))|⁻¹ +
       a⁻¹ * |det2 (unitU A d (orbitAt A d w k)) (unitS A d (orbitAt A d w k))|⁻¹) * norm2 x := by
  intro a
  have hwl := scheduleRegSet_orbitAt hw l
  have hwk := scheduleRegSet_orbitAt hw k
  set u_l := unitU A d (orbitAt A d w l)
  set s_l := unitS A d (orbitAt A d w l)
  set u_k := unitU A d (orbitAt A d w k)
  set s_k := unitS A d (orbitAt A d w k)
  set T := cocycleStep A d w l k
  set Tinv := cocycleStep A d w k l
  have hTinv_mul : Tinv * T = 1 := by rw [cocycleStep_comp, cocycleStep_self]
  have hT_det : T.det = 1 := cocycleStep_det_one A d w l k
  have hdet_l : det2 u_l s_l ≠ 0 := (unitU_unitS_spec hwl).2.2.1
  have hdet_k : det2 u_k s_k ≠ 0 := (unitU_unitS_spec hwk).2.2.1
  have hcol_s := cocycleStep_unitS_collinear hw l k
  have hcol_u := cocycleStep_unitU_collinear hw l k
  have hs_k_ne : s_k ≠ 0 := fun h0 => by
    have h1 : norm2 s_k = 1 := (unitU_unitS_spec hwk).2.1
    rw [h0] at h1; simp [norm2, normSq2] at h1
  have hu_k_ne : u_k ≠ 0 := fun h0 => by
    have h1 : norm2 u_k = 1 := (unitU_unitS_spec hwk).1
    rw [h0] at h1; simp [norm2, normSq2] at h1
  obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_k_ne hcol_s
  obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_k_ne hcol_u
  have ha_eq : a = |cs| := by
    dsimp only [a]; rw [hcs, norm2_smul', (unitU_unitS_spec hwk).2.1, mul_one]
  have hdet_rel : cu * cs * det2 u_k s_k = det2 u_l s_l := by
    have h1 := det2_matApp T u_l s_l
    rw [hT_det, one_mul, hcu, hcs] at h1
    rw [show det2 (cu • u_k) (cs • s_k) = cu * cs * det2 u_k s_k by unfold det2; simp; ring] at h1
    exact h1
  have hcs_ne : cs ≠ 0 := fun h0 => by rw [h0, mul_zero, zero_mul] at hdet_rel; exact hdet_l hdet_rel.symm
  have hcu_ne : cu ≠ 0 := fun h0 => by rw [h0, zero_mul, zero_mul] at hdet_rel; exact hdet_l hdet_rel.symm
  have hTinv_s : matApp Tinv s_k = cs⁻¹ • s_l := by
    have h1 := congrArg (matApp Tinv) hcs
    rw [← matApp_mul_eq', hTinv_mul, matApp_one, matApp_smul] at h1
    have h2 := congrArg (cs⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hcs_ne, one_smul] at h2; exact h2.symm
  have hTinv_u : matApp Tinv u_k = cu⁻¹ • u_l := by
    have h1 := congrArg (matApp Tinv) hcu
    rw [← matApp_mul_eq', hTinv_mul, matApp_one, matApp_smul] at h1
    have h2 := congrArg (cu⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hcu_ne, one_smul] at h2; exact h2.symm
  have hcu_inv : |cu|⁻¹ = a * |det2 u_k s_k| * |det2 u_l s_l|⁻¹ := by
    have habs := congrArg abs hdet_rel
    rw [abs_mul, abs_mul, ← ha_eq] at habs
    have hdl_pos : 0 < |det2 u_l s_l| := abs_pos.mpr hdet_l
    have hcu_pos : 0 < |cu| := abs_pos.mpr hcu_ne
    field_simp [hdl_pos.ne', hcu_pos.ne']
    linarith only [habs]
  have hdec := frame_decomp hdet_k x
  have hx_app : matApp Tinv x =
      (uCoord u_k s_k x * cu⁻¹) • u_l + (sCoord u_k s_k x * cs⁻¹) • s_l := by
    conv_lhs => rw [hdec]
    rw [matApp_add, matApp_smul, matApp_smul, hTinv_u, hTinv_s, smul_smul, smul_smul]
  have hcs_det : ∀ u v : ℝ × ℝ, |det2 u v| ≤ norm2 u * norm2 v := fun u v => by
    unfold norm2
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by unfold normSq2; positivity)]
    exact Real.sqrt_le_sqrt (by unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)])
  have hu_le : |uCoord u_k s_k x| ≤ |det2 u_k s_k|⁻¹ * norm2 x := by
    unfold uCoord; rw [abs_div, div_eq_inv_mul]
    have hdet_bd : |det2 x s_k| ≤ norm2 x * norm2 s_k := hcs_det x s_k
    rw [(unitU_unitS_spec hwk).2.1, mul_one] at hdet_bd
    exact mul_le_mul_of_nonneg_left hdet_bd (inv_nonneg.mpr (abs_nonneg _))
  have hs_le : |sCoord u_k s_k x| ≤ |det2 u_k s_k|⁻¹ * norm2 x := by
    unfold sCoord; rw [abs_div, div_eq_inv_mul]
    have hdet_bd : |det2 u_k x| ≤ norm2 u_k * norm2 x := hcs_det u_k x
    rw [(unitU_unitS_spec hwk).1, one_mul] at hdet_bd
    exact mul_le_mul_of_nonneg_left hdet_bd (inv_nonneg.mpr (abs_nonneg _))
  rw [hx_app]
  refine (norm2_add_le' _ _).trans ?_
  rw [norm2_smul', norm2_smul', (unitU_unitS_spec hwl).1, (unitU_unitS_spec hwl).2.1, mul_one, mul_one,
    abs_mul, abs_mul, abs_inv, abs_inv, ← ha_eq]
  have h1 : |uCoord u_k s_k x| * |cu|⁻¹ ≤ a * |det2 u_l s_l|⁻¹ * norm2 x := by
    calc |uCoord u_k s_k x| * |cu|⁻¹
        ≤ (|det2 u_k s_k|⁻¹ * norm2 x) * (a * |det2 u_k s_k| * |det2 u_l s_l|⁻¹) := by
          rw [← hcu_inv]; exact mul_le_mul_of_nonneg_right hu_le (inv_nonneg.mpr (abs_nonneg _))
      _ = a * |det2 u_l s_l|⁻¹ * norm2 x := by
          have hdk_pos : |det2 u_k s_k| ≠ 0 := (abs_pos.mpr hdet_k).ne'
          field_simp [hdk_pos]
  have h2 : |sCoord u_k s_k x| * a⁻¹ ≤ a⁻¹ * |det2 u_k s_k|⁻¹ * norm2 x := by
    calc |sCoord u_k s_k x| * a⁻¹
        ≤ (|det2 u_k s_k|⁻¹ * norm2 x) * a⁻¹ :=
          mul_le_mul_of_nonneg_right hs_le (inv_nonneg.mpr (norm2_nonneg' _))
      _ = a⁻¹ * |det2 u_k s_k|⁻¹ * norm2 x := by ring
  linarith only [h1, h2]

lemma matNorm2_cocycleStep_back_one_le (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (k : ℕ) :
    matNorm2 (cocycleStep A d z ((k + 1 : ℕ) : ℤ) (k : ℤ)) ≤ 4 + |A| * scheduleMaxK d := by
  have hmul := cocycleStep_add_one_right A d z ((k + 1 : ℕ) : ℤ) (k : ℤ)
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, cocycleStep_self] at hmul
  set M := scheduleDerivMat A d (orbitAt A d z (k : ℤ))
  have hdet : M.det = 1 := by simp [M, scheduleDerivMat, Matrix.det_fin_two]
  have hcoc_eq : cocycleStep A d z ((k + 1 : ℕ) : ℤ) (k : ℤ) = Matrix.adjugate M := by
    calc _ = 1 * _ := (Matrix.one_mul _).symm
      _ = (Matrix.adjugate M * M) * _ := by rw [Matrix.adjugate_mul, hdet, one_smul]
      _ = Matrix.adjugate M * (M * _) := Matrix.mul_assoc _ _ _
      _ = Matrix.adjugate M := by rw [← hmul, Matrix.mul_one]
  rw [hcoc_eq]
  have hadj : Matrix.adjugate M = !![0, 1; -1, 2 + A * d.entry (orbitAt A d z (k : ℤ)).1.val *
      cosRad (orbitAt A d z (k : ℤ)).2.1] := by
    rw [Matrix.adjugate_fin_two]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [M, scheduleDerivMat]
  rw [hadj]; unfold matNorm2
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_zero, abs_one, abs_neg]
  have hcos : |cosRad (orbitAt A d z (k : ℤ)).2.1| ≤ 1 := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (orbitAt A d z (k : ℤ)).2.1
    rw [← hx, R10.cosRad_coe]; exact Real.abs_cos_le_one x
  have hdk : |d.entry (orbitAt A d z (k : ℤ)).1.val| ≤ scheduleMaxK d :=
    abs_entry_le_scheduleMaxK d _
  have habs : |2 + A * d.entry (orbitAt A d z (k : ℤ)).1.val * cosRad (orbitAt A d z (k : ℤ)).2.1| ≤
      2 + |A| * scheduleMaxK d := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_mul]
    have h2 : |A| * |d.entry (orbitAt A d z (k : ℤ)).1.val| * |cosRad (orbitAt A d z (k : ℤ)).2.1| ≤
        |A| * scheduleMaxK d :=
      (mul_le_of_le_one_right (by positivity) hcos).trans (mul_le_mul_of_nonneg_left hdk (abs_nonneg _))
    linarith
  linarith

/-! ### 3. Exact Quadratic & Cubic Jet Series `jetQuadCoeff`, `jetCubCoeff` -/

/-- `k`-th quadratic forcing term transported back to time `0`. -/
def jetQuadTerm (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (v : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  let zk := orbitAt A d z (k : ℤ)
  let vk := matApp (cocycleStep A d z 0 (k : ℤ)) v
  matApp (cocycleStep A d z ((k + 1 : ℕ) : ℤ) 0)
    (-(1 / 2 : ℝ) * A * d.entry zk.1.val * sineRad zk.2.1 * vk.1 ^ 2, 0)

/-- Exact quadratic Taylor coefficient `Γ_0''(0) / 2` along initial velocity `v`. -/
def jetQuadCoeff (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-(∑' k : ℕ, (jetQuadTerm A d z v k).1), -(∑' k : ℕ, (jetQuadTerm A d z v k).2))

/-- `k`-th cubic forcing term transported back to time `0`. -/
def jetCubTerm (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (v : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  let zk := orbitAt A d z (k : ℤ)
  let vk := matApp (cocycleStep A d z 0 (k : ℤ)) v
  let Qk := jetQuadCoeff A d zk vk
  matApp (cocycleStep A d z ((k + 1 : ℕ) : ℤ) 0)
    (-(A * d.entry zk.1.val * (sineRad zk.2.1 * vk.1 * Qk.1 + (1 / 6 : ℝ) * cosRad zk.2.1 * vk.1 ^ 3)), 0)

/-- Exact cubic Taylor coefficient `Γ_0'''(0) / 6` along initial velocity `v`. -/
def jetCubCoeff (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-(∑' k : ℕ, (jetCubTerm A d z v k).1), -(∑' k : ℕ, (jetCubTerm A d z v k).2))

lemma jetQuadTerm_smul (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (c : ℝ) (v : ℝ × ℝ) (k : ℕ) :
    jetQuadTerm A d z (c • v) k = (c ^ 2) • jetQuadTerm A d z v k := by
  unfold jetQuadTerm; dsimp only
  rw [matApp_smul, Prod.smul_fst, smul_eq_mul, mul_pow]
  have h1 : (-(1 / 2 : ℝ) * A * d.entry (orbitAt A d z ↑k).1.val * sineRad (orbitAt A d z ↑k).2.1 *
      (c ^ 2 * (matApp (cocycleStep A d z 0 ↑k) v).1 ^ 2), (0 : ℝ)) =
      c ^ 2 • (-(1 / 2 : ℝ) * A * d.entry (orbitAt A d z ↑k).1.val * sineRad (orbitAt A d z ↑k).2.1 *
        (matApp (cocycleStep A d z 0 ↑k) v).1 ^ 2, (0 : ℝ)) := by
    apply Prod.ext
    · simp; ring
    · simp
  rw [h1, matApp_smul]

lemma jetQuadCoeff_smul (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (c : ℝ) (v : ℝ × ℝ) :
    jetQuadCoeff A d z (c • v) = (c ^ 2) • jetQuadCoeff A d z v := by
  unfold jetQuadCoeff
  simp_rw [jetQuadTerm_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, tsum_mul_left]
  apply Prod.ext <;> simp

lemma jetCubTerm_smul (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (c : ℝ) (v : ℝ × ℝ) (k : ℕ) :
    jetCubTerm A d z (c • v) k = (c ^ 3) • jetCubTerm A d z v k := by
  unfold jetCubTerm; dsimp only
  rw [matApp_smul, jetQuadCoeff_smul, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul]
  have h1 : (-(A * d.entry (orbitAt A d z ↑k).1.val *
      (sineRad (orbitAt A d z ↑k).2.1 * (c * (matApp (cocycleStep A d z 0 ↑k) v).1) *
        (c ^ 2 * (jetQuadCoeff A d (orbitAt A d z ↑k) (matApp (cocycleStep A d z 0 ↑k) v)).1) +
        (1 / 6 : ℝ) * cosRad (orbitAt A d z ↑k).2.1 * (c * (matApp (cocycleStep A d z 0 ↑k) v).1) ^ 3)), (0 : ℝ)) =
      c ^ 3 • (-(A * d.entry (orbitAt A d z ↑k).1.val *
      (sineRad (orbitAt A d z ↑k).2.1 * (matApp (cocycleStep A d z 0 ↑k) v).1 *
        (jetQuadCoeff A d (orbitAt A d z ↑k) (matApp (cocycleStep A d z 0 ↑k) v)).1 +
        (1 / 6 : ℝ) * cosRad (orbitAt A d z ↑k).2.1 * (matApp (cocycleStep A d z 0 ↑k) v).1 ^ 3)), (0 : ℝ)) := by
    apply Prod.ext
    · simp; ring
    · simp
  rw [h1, matApp_smul]

lemma jetCubCoeff_smul (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (c : ℝ) (v : ℝ × ℝ) :
    jetCubCoeff A d z (c • v) = (c ^ 3) • jetCubCoeff A d z v := by
  unfold jetCubCoeff
  simp_rw [jetCubTerm_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, tsum_mul_left]
  apply Prod.ext <;> simp

end SmallParameterStandardMap.Rigidity.R09
