module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2a1_MoserRealAndDiff

@[expose] public section

/-!
# `R02` Stage 2c2a2: Pointwise Evaluation of the Moser Fixed-Point Equations

Evaluates the Moser fixed-point equations pointwise (`moser_eval_with_B`), showing that on
`ball (0 : ℂ × ℂ) r₁` (`r₁ = min (r / 4) (r ^ 2 / 80)`):
- `(saddleConjugated K (Φ(u, v))).1 = (Φ(σ_h(u, v))).1`, and
- `(saddleConjugated K (Φ(u, v))).2 = (Φ(σ_h(u, v))).2 + v * B(u * v)`
for an explicit holomorphic discrepancy `B` on `ball (0 : ℂ) (r ^ 2)` with `B(0) = 0`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators

/-! ## 3. Pointwise evaluation of the Moser fixed-point equations -/

/-- Moser coordinate map `Φ(u, v) = (u + U₁(u, v), v + U₂(u, v))`. -/
noncomputable def moserPhi (U₁ U₂ : ℕ × ℕ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 + s2Eval U₁ z.1 z.2, z.2 + s2Eval U₂ z.1 z.2)

/-- Moser frequency function `A(I) = 1 + zA(I)`. -/
noncomputable def moserA (zA : ℕ × ℕ → ℂ) (I : ℂ) : ℂ :=
  1 + iSeries1D zA I

/-- Moser hyperbolic normal form map `σ_h(u, v) = (e^{h A(uv)} u, e^{-h A(uv)} v)`. -/
noncomputable def moserSigma (h : ℝ) (zA : ℕ × ℕ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp ((h : ℂ) * moserA zA (z.1 * z.2)) * z.1,
   Complex.exp (-((h : ℂ) * moserA zA (z.1 * z.2))) * z.2)

/-- Second-component `l = -1` discrepancy `B(I) = e^{-h} - e^{-h A(I)} + h ∑ Q₂(k, k + 1) I^k`. -/
noncomputable def moserB (h : ℝ) (zA Q₂ : ℕ × ℕ → ℂ) (I : ℂ) : ℂ :=
  Complex.exp (-(h : ℂ)) - Complex.exp (-((h : ℂ) * moserA zA I)) +
    (h : ℂ) * ∑' k : ℕ, Q₂ (k, k + 1) * I ^ k

private lemma s2Eval_tsum_groups {r : ℝ} (hr : 0 < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c)
    {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    Summable (fun l : ℤ => s2Eval (s2Group l c) u v) ∧
    s2Eval c u v = ∑' l : ℤ, s2Eval (s2Group l c) u v := by
  have hs := summable_s2Eval hr.le hc hu hv
  let f : ℕ × ℕ → ℂ := fun p => c p * u ^ p.1 * v ^ p.2
  have hsig : Summable (fun x : Σ l : ℤ, {p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l} => f x.2.1) :=
    (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))).summable_iff.mpr hs
  have hfib : ∀ l : ℤ, s2Eval (s2Group l c) u v =
      ∑' p : {p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l}, f p.1 := fun l => by
    unfold s2Eval s2Group
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = l}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne
      exact hp (by dsimp only; simp only [hne, ↓reduceIte, zero_mul]))]
    congr 1; funext ⟨p, hp⟩; simp only [Set.mem_ofPred_eq] at hp; dsimp only [f]; simp only [hp, ↓reduceIte]
  have hsum_l : Summable (fun l : ℤ => s2Eval (s2Group l c) u v) := by
    simp_rw [hfib]
    exact hsig.sigma
  refine ⟨hsum_l, ?_⟩
  simp_rw [hfib]
  unfold s2Eval
  rw [← (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))).tsum_eq f]
  exact hsig.tsum_sigma' (fun l => hsig.comp_injective sigma_mk_injective)

private lemma s2Eval_group_scale {l : ℤ} {c : ℕ × ℕ → ℂ} {lam u v : ℂ} (hlam : lam ≠ 0) :
    s2Eval (s2Group l c) (lam * u) (lam⁻¹ * v) = lam ^ l * s2Eval (s2Group l c) u v := by
  unfold s2Eval s2Group
  rw [← tsum_mul_left]; congr 1; funext p
  split_ifs with hp
  · rw [mul_pow, mul_pow, inv_pow, ← zpow_natCast lam p.1, ← zpow_natCast lam p.2]
    have hz : lam ^ (p.1 : ℤ) * (lam ^ (p.2 : ℤ))⁻¹ = lam ^ l := by
      rw [← zpow_neg, ← zpow_add₀ hlam, ← sub_eq_add_neg, hp]
    calc c p * (lam ^ (p.1 : ℤ) * u ^ p.1) * ((lam ^ (p.2 : ℤ))⁻¹ * v ^ p.2)
        = (lam ^ (p.1 : ℤ) * (lam ^ (p.2 : ℤ))⁻¹) * (c p * u ^ p.1 * v ^ p.2) := by ring
      _ = lam ^ l * (c p * u ^ p.1 * v ^ p.2) := by rw [hz]
  · simp

private lemma moserB_diff_and_zero {h r : ℝ} (hr : 0 < r) {zA Q₂ : ℕ × ℕ → ℂ}
    (hzA : HasS2Norm r zA) (hiA : IsISeries zA) (hA0 : zA (0, 0) = 0)
    (hQ2 : HasS2Norm r Q₂) (hoQ2 : HasOrderGe 2 Q₂) :
    let divV : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then Q₂ (p.1, p.2 + 1) else 0
    (∀ I : ℂ, moserB h zA Q₂ I =
      Complex.exp (-(h : ℂ)) - Complex.exp (-((h : ℂ) * moserA zA I)) + (h : ℂ) * iSeries1D divV I) ∧
    DifferentiableOn ℂ (moserB h zA Q₂) (ball (0 : ℂ) (r ^ 2)) ∧
    moserB h zA Q₂ 0 = 0 := by
  intro divV
  have hA_spec := iSeries1D_spec hr hzA hiA
  have hdivV_i : IsISeries divV := fun p hp => by simp [divV, hp]
  have hdivV_norm : HasS2Norm r divV := by
    have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2 + 1)) := fun a b h => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
      ((hQ2.comp_injective hinj).mul_right r⁻¹)
    by_cases hp : p.1 = p.2
    · simp only [divV, hp, ↓reduceIte, Function.comp_apply]
      rw [show p.2 + (p.2 + 1) = (p.2 + p.2) + 1 by omega, pow_succ, mul_assoc, mul_assoc,
        mul_inv_cancel₀ hr.ne', mul_one]
    · simp only [divV, hp, ↓reduceIte, norm_zero, zero_mul, Function.comp_apply]; positivity
  have hdivV_spec := iSeries1D_spec hr hdivV_norm hdivV_i
  have hB_eq : ∀ I : ℂ, moserB h zA Q₂ I =
      Complex.exp (-(h : ℂ)) - Complex.exp (-((h : ℂ) * moserA zA I)) + (h : ℂ) * iSeries1D divV I := fun I => by
    unfold moserB iSeries1D; congr 1; congr 1; congr 1; funext k; simp [divV]
  have hB_diff : DifferentiableOn ℂ (moserB h zA Q₂) (ball (0 : ℂ) (r ^ 2)) := by
    have hfun : moserB h zA Q₂ = fun I =>
        Complex.exp (-(h : ℂ)) - Complex.exp (-((h : ℂ) * (1 + iSeries1D zA I))) + (h : ℂ) * iSeries1D divV I := by
      funext I; exact hB_eq I
    rw [hfun]
    exact ((differentiableOn_const _).sub
      (Complex.differentiable_exp.comp_differentiableOn
        ((((differentiableOn_const (1 : ℂ)).add hA_spec.1).const_mul (h : ℂ)).neg))).add
      (hdivV_spec.1.const_mul (h : ℂ))
  have hB_zero : moserB h zA Q₂ 0 = 0 := by
    have hzA0 : iSeries1D zA 0 = 0 := by
      unfold iSeries1D
      have h0 : ∀ k : ℕ, zA (k, k) * (0 : ℂ) ^ k = 0 := fun k => by
        cases k with | zero => simp [hA0] | succ k => simp
      simp_rw [h0, tsum_zero]
    have hQ2_01 : Q₂ (0, 1) = 0 := hoQ2 (0, 1) (by norm_num)
    have hdiv0 : iSeries1D divV 0 = 0 := by
      unfold iSeries1D
      have h0 : ∀ k : ℕ, divV (k, k) * (0 : ℂ) ^ k = 0 := fun k => by
        cases k with | zero => simp [divV, hQ2_01] | succ k => simp
      simp_rw [h0, tsum_zero]
    rw [hB_eq, moserA, hzA0, hdiv0]; simp
  exact ⟨hB_eq, hB_diff, hB_zero⟩

private lemma moser_comp_eval_identity {h r : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hr : 0 < r)
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) {U Q zA : ℕ × ℕ → ℂ}
    (hU : HasS2Norm r U) (hQ : HasS2Norm r Q) (hzA : HasS2Norm r zA) (hiA : IsISeries zA)
    (hleA : s2Norm r zA ≤ 1 / 8) (hU_eq : U = moserCompUpdate h δ zA Q)
    {u v : ℂ} (hu_r : ‖u‖ ≤ r) (hv_r : ‖v‖ ≤ r)
    {lam : ℂ} (hlam_eq : lam = Complex.exp ((h : ℂ) * moserA zA (u * v)))
    (hsig1_r : ‖lam * u‖ ≤ r) (hsig2_r : ‖lam⁻¹ * v‖ ≤ r) :
    s2Eval U (lam * u) (lam⁻¹ * v) - Complex.exp ((h : ℂ) * (δ : ℂ)) * s2Eval U u v =
      (h : ℂ) * (s2Eval Q u v - s2Eval (s2Group δ Q) u v) := by
  have hlam_ne : lam ≠ 0 := by rw [hlam_eq]; exact Complex.exp_ne_zero _
  have hA_spec := iSeries1D_spec hr hzA hiA
  obtain ⟨hsum_U_sig, heq_U_sig⟩ := s2Eval_tsum_groups hr hU hsig1_r hsig2_r
  obtain ⟨hsum_U, heq_U⟩ := s2Eval_tsum_groups hr hU hu_r hv_r
  obtain ⟨hsum_Q, heq_Q⟩ := s2Eval_tsum_groups hr hQ hu_r hv_r
  rw [heq_U_sig, heq_U, heq_Q, ← tsum_mul_left, ← hsum_U_sig.tsum_sub (hsum_U.mul_left _)]
  have hterm : ∀ l : ℤ,
      s2Eval (s2Group l U) (lam * u) (lam⁻¹ * v) - Complex.exp ((h : ℂ) * (δ : ℂ)) * s2Eval (s2Group l U) u v =
        if l = δ then 0 else (h : ℂ) * s2Eval (s2Group l Q) u v := by
    intro l
    rw [s2Eval_group_scale hlam_ne, ← sub_mul, hU_eq, s2Group_moserCompUpdate]
    split_ifs with hld
    · simp [s2Eval]
    · have hm := moserMult_s2Comp1_spec hr hh0 hh1 hδ hld hzA hleA
      rw [s2Mul_iSeries_group (isISeries_comp1 _ hiA),
        s2Eval_mul hr.le hm.1 (hasS2Norm_group hr.le hQ l) hu_r hv_r, hm.2.2 hu_r hv_r]
      have hdenom_eq : lam ^ l - Complex.exp ((h : ℂ) * (δ : ℂ)) =
          moserDenom h l δ (s2Eval zA u v) := by
        unfold moserDenom; congr 1
        rw [hlam_eq, moserA, ← Complex.exp_intCast_mul, hA_spec.2.1 hu_r hv_r]; congr 1; ring
      have hdenom_ne : moserDenom h l δ (s2Eval zA u v) ≠ 0 := by
        intro h0
        have hge := moserDenom_norm_ge hh0 hh1 hδ hld ((norm_s2Eval_le hr.le hzA hu_r hv_r).trans (by linarith))
        rw [h0, norm_zero] at hge; linarith
      unfold moserMult; rw [hdenom_eq]; field_simp [hdenom_ne]
  simp_rw [hterm]
  have hsum_rhs : Summable (fun l : ℤ => if l = δ then (0 : ℂ) else (h : ℂ) * s2Eval (s2Group l Q) u v) := by
    refine Summable.of_norm_bounded (hsum_Q.norm.mul_left ‖(h : ℂ)‖) fun l => ?_
    split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul]
  have hdiff_δ : ∑' l : ℤ, (if l = δ then (0 : ℂ) else (h : ℂ) * s2Eval (s2Group l Q) u v) =
      ∑' l : ℤ, (h : ℂ) * s2Eval (s2Group l Q) u v - (h : ℂ) * s2Eval (s2Group δ Q) u v := by
    have hs_single : Summable (Pi.single (M := fun _ : ℤ => ℂ) δ ((h : ℂ) * s2Eval (s2Group δ Q) u v)) :=
      summable_of_ne_finset_zero (s := {δ}) fun l hl =>
        Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hl) _
    have hadd := hsum_rhs.tsum_add hs_single
    have hpt : (fun l : ℤ => (if l = δ then (0 : ℂ) else (h : ℂ) * s2Eval (s2Group l Q) u v) +
        Pi.single (M := fun _ : ℤ => ℂ) δ ((h : ℂ) * s2Eval (s2Group δ Q) u v) l) =
        fun l : ℤ => (h : ℂ) * s2Eval (s2Group l Q) u v := by
      funext l; by_cases hld : l = δ <;> simp [hld]
    rw [hpt, tsum_pi_single] at hadd; linear_combination -hadd
  rw [hdiff_δ, tsum_mul_left, mul_sub]

private lemma s2Eval_divU_mul_u (Q : ℕ × ℕ → ℂ) (u v : ℂ) :
    u * s2Eval (s2DivU Q) u v = s2Eval (s2Group 1 Q) u v := by
  unfold s2Eval s2DivU s2Group; rw [← tsum_mul_left]
  have hsub1 : ∑' p : ℕ × ℕ, (if (p.1 : ℤ) - (p.2 : ℤ) = 1 then Q p else 0) * u ^ p.1 * v ^ p.2 =
      ∑' k : ℕ, Q (k + 1, k) * u ^ (k + 1) * v ^ k := by
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = 1}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne
      exact hp (by dsimp only; simp only [hne, ↓reduceIte, zero_mul]))]
    let e : ℕ ≃ {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = 1} :=
      { toFun := fun k => ⟨(k + 1, k), by change ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1; push_cast; ring⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext (by dsimp only; simp only [Set.mem_ofPred_eq] at hab; omega) rfl) }
    rw [← e.tsum_eq]; congr 1; funext k
    have h1 : ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1 := by push_cast; ring
    simp only [e, Equiv.coe_fn_mk, h1, ↓reduceIte]
  have hsub2 : ∑' p : ℕ × ℕ, u * ((if p.1 = p.2 then Q (p.1 + 1, p.2) else 0) * u ^ p.1 * v ^ p.2) =
      ∑' k : ℕ, Q (k + 1, k) * u ^ (k + 1) * v ^ k := by
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.1 = p.2}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne
      exact hp (by dsimp only; simp only [hne, ↓reduceIte, zero_mul, mul_zero]))]
    let e : ℕ ≃ {p : ℕ × ℕ | p.1 = p.2} :=
      { toFun := fun k => ⟨(k, k), rfl⟩
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext rfl hab) }
    rw [← e.tsum_eq]; congr 1; funext k
    simp only [e, Equiv.coe_fn_mk, ↓reduceIte, pow_succ']; ring
  rw [hsub1, hsub2]

private lemma s2Eval_divV_mul_v (Q : ℕ × ℕ → ℂ) (u v : ℂ) :
    v * iSeries1D (fun p => if p.1 = p.2 then Q (p.1, p.2 + 1) else 0) (u * v) =
      s2Eval (s2Group (-1) Q) u v := by
  unfold s2Eval s2Group iSeries1D; rw [← tsum_mul_left]
  have hsub1 : ∑' p : ℕ × ℕ, (if (p.1 : ℤ) - (p.2 : ℤ) = -1 then Q p else 0) * u ^ p.1 * v ^ p.2 =
      ∑' k : ℕ, Q (k, k + 1) * u ^ k * v ^ (k + 1) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = -1}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne
      exact hp (by dsimp only; simp only [hne, ↓reduceIte, zero_mul]))]
    let e : ℕ ≃ {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = -1} :=
      { toFun := fun k => ⟨(k, k + 1), by change (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1; push_cast; ring⟩
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext rfl (by dsimp only; simp only [Set.mem_ofPred_eq] at hab; omega)) }
    rw [← e.tsum_eq]; congr 1; funext k
    have h1 : (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 := by push_cast; ring
    simp only [e, Equiv.coe_fn_mk, h1, ↓reduceIte]
  rw [hsub1]; congr 1; funext k; simp only [↓reduceIte, mul_pow, pow_succ']; ring

lemma moser_lam_bounds {h r : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hr : 0 < r)
    {zA : ℕ × ℕ → ℂ} (hzA : HasS2Norm r zA) (hiA : IsISeries zA) (hleA : s2Norm r zA ≤ 1 / 8)
    {I : ℂ} (hI : ‖I‖ ≤ r ^ 2) :
    let lam := Complex.exp ((h : ℂ) * moserA zA I)
    ‖lam‖ ≤ 2 ∧ ‖lam⁻¹‖ ≤ 1 := by
  intro lam
  have hA_spec := iSeries1D_spec hr hzA hiA
  have hzA_le : ‖iSeries1D zA I‖ ≤ 1 / 8 := (hA_spec.2.2.1 hI).trans hleA
  have hAre : 7 / 8 ≤ (moserA zA I).re ∧ (moserA zA I).re ≤ 9 / 8 := by
    have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hzA_le)
    dsimp only [moserA]; rw [Complex.add_re, Complex.one_re]; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · dsimp [lam]; rw [Complex.norm_exp, show ((h : ℂ) * moserA zA I).re = h * (moserA zA I).re by simp]
    have h1 : h * (moserA zA I).re ≤ 9 / 16 := by nlinarith
    have h2 : Real.exp (9 / 16) ≤ 2 := by
      have hsq : Real.exp (9 / 16) ^ 2 ≤ 4 := by
        rw [← Real.exp_natCast_mul]; norm_num
        have h1' : Real.exp (9 / 8 : ℝ) ≤ Real.exp 1 * Real.exp (1 / 8) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
        have he8 : Real.exp (1 / 8 : ℝ) ≤ 4 / 3 := by
          have h' := Real.add_one_le_exp (-(1 / 8 : ℝ))
          have hp : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          nlinarith [Real.exp_pos (1 / 8 : ℝ)]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 8 : ℝ)]
      nlinarith [Real.exp_pos (9 / 16 : ℝ)]
    exact (Real.exp_le_exp.mpr h1).trans h2
  · rw [show lam⁻¹ = Complex.exp (-((h : ℂ) * moserA zA I)) from (Complex.exp_neg _).symm,
      Complex.norm_exp, show (-((h : ℂ) * moserA zA I)).re = -(h * (moserA zA I).re) by simp]
    exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma moser_lam_log_identity {h r : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hr : 0 < r)
    {Q₁ zA : ℕ × ℕ → ℂ} (hQ1 : HasS2Norm r Q₁) (hoQ1 : HasOrderGe 2 Q₁) (hQ1_le20 : s2Norm r Q₁ ≤ 20)
    (hzA : HasS2Norm r zA) (hiA : IsISeries zA)
    (hzA_eq : zA = s2Comp1 (logShiftCoeff h) (s2DivU Q₁))
    {u v : ℂ} (hu1 : ‖u‖ ≤ min (r / 4) (r ^ 2 / 80)) (hv1 : ‖v‖ ≤ min (r / 4) (r ^ 2 / 80)) :
    Complex.exp ((h : ℂ) * moserA zA (u * v)) = Complex.exp (h : ℂ) + (h : ℂ) * s2Eval (s2DivU Q₁) u v := by
  set r₁ : ℝ := min (r / 4) (r ^ 2 / 80)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁_le_r : r₁ ≤ r := (min_le_left _ _).trans (by linarith)
  have hu_r : ‖u‖ ≤ r := hu1.trans hr₁_le_r
  have hv_r : ‖v‖ ≤ r := hv1.trans hr₁_le_r
  have hQ1_r₁ : HasS2Norm r₁ Q₁ := hasS2Norm_mono hr₁_pos.le hr₁_le_r hQ1
  have hdivU_r₁ := hasS2Norm_divU_and_eq hr₁_pos hQ1_r₁
  have hQ1_r₁_le : s2Norm r₁ Q₁ ≤ (r₁ / r) ^ 2 * s2Norm r Q₁ := by
    unfold s2Norm; rw [← tsum_mul_left]
    refine hQ1_r₁.tsum_le_tsum (fun p => ?_) (hQ1.mul_left _)
    by_cases hp : p.1 + p.2 < 2
    · rw [hoQ1 p hp, norm_zero, zero_mul, zero_mul, mul_zero]
    · have hratio : (r₁ / r) ^ (p.1 + p.2) ≤ (r₁ / r) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hr).mpr hr₁_le_r) (by omega)
      have hpow : r₁ ^ (p.1 + p.2) = (r₁ / r) ^ (p.1 + p.2) * r ^ (p.1 + p.2) := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
      rw [hpow]
      calc ‖Q₁ p‖ * ((r₁ / r) ^ (p.1 + p.2) * r ^ (p.1 + p.2))
          = (r₁ / r) ^ (p.1 + p.2) * (‖Q₁ p‖ * r ^ (p.1 + p.2)) := by ring
        _ ≤ (r₁ / r) ^ 2 * (‖Q₁ p‖ * r ^ (p.1 + p.2)) := mul_le_mul_of_nonneg_right hratio (by positivity)
  have hg_le : s2Norm r₁ (s2DivU Q₁) ≤ 1 / 2 := by
    rw [hdivU_r₁.2]
    have h1 : s2Norm r₁ (s2Group 1 Q₁) ≤ s2Norm r₁ Q₁ := s2Norm_group_le hr₁_pos.le hQ1_r₁ 1
    have h2 : r₁ ≤ r ^ 2 / 80 := min_le_right _ _
    have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    calc r₁⁻¹ * s2Norm r₁ (s2Group 1 Q₁)
        ≤ r₁⁻¹ * ((r₁ / r) ^ 2 * 20) := mul_le_mul_of_nonneg_left (h1.trans (hQ1_r₁_le.trans
            (mul_le_mul_of_nonneg_left hQ1_le20 (by positivity)))) (by positivity)
      _ = 20 * r₁ / r ^ 2 := by
          rw [div_pow, show r₁⁻¹ * (r₁ ^ 2 / r ^ 2 * 20) = (r₁⁻¹ * r₁) * (20 * r₁ / r ^ 2) by ring,
            inv_mul_cancel₀ hr₁_pos.ne', one_mul]
      _ ≤ 20 * (r ^ 2 / 80) / r ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
      _ = 1 / 4 := by rw [show 20 * (r ^ 2 / 80) = (1 / 4 : ℝ) * r ^ 2 by ring, mul_div_cancel_right₀ _ hr2_ne]
      _ ≤ 1 / 2 := by norm_num
  have hlog := (logShift_s2Comp1_spec hr₁_pos hh0 hh1 hdivU_r₁.1 hg_le).2.2 hu1 hv1
  have hA_spec := iSeries1D_spec hr hzA hiA
  dsimp only [moserA]
  rw [← hA_spec.2.1 hu_r hv_r, hzA_eq]
  exact hlog

/-- Pointwise evaluation of the Moser fixed point on `ball (0 : ℂ × ℂ) r₁`,
yielding exact conjugacy in component 1 and pure `v * B(u * v)` discrepancy in component 2. -/
theorem moser_eval_with_B {K r : ℝ} (hr : 0 < r) (hr48 : r ≤ 1 / 48)
    (hh0 : 0 < Splitting.R01.hSaddle K) (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2)
    {U₁ U₂ zA : ℕ × ℕ → ℂ}
    (hU1 : HasS2Norm r U₁) (hU2 : HasS2Norm r U₂) (hzA : HasS2Norm r zA)
    (hoU1 : HasOrderGe 2 U₁) (hoU2 : HasOrderGe 2 U₂)
    (hiA : IsISeries zA) (hA0 : zA (0, 0) = 0)
    (hsum : s2Norm r U₁ + s2Norm r U₂ ≤ r ^ ((3 : ℝ) / 2))
    (hleA : s2Norm r zA ≤ 1 / 8)
    (hfix : (U₁, U₂) = moserUpdate (Splitting.R01.hSaddle K) (saddlePertS1 K) (saddlePertS2 K) (U₁, U₂))
    (hzA_eq : zA = moserZA (Splitting.R01.hSaddle K) (saddlePertS1 K) (U₁, U₂))
    (hP1 : HasS2Norm (1 / 12) (saddlePertS1 K)) (hP2 : HasS2Norm (1 / 12) (saddlePertS2 K))
    (hP1_norm : s2Norm (1 / 12) (saddlePertS1 K) ≤ 20)
    (hoP1 : HasOrderGe 2 (saddlePertS1 K)) (hoP2 : HasOrderGe 2 (saddlePertS2 K))
    (hP_eval : ∀ {u v : ℂ}, ‖u‖ ≤ 1 / 12 → ‖v‖ ≤ 1 / 12 →
      s2Eval (saddlePertS1 K) u v = (saddlePert K (u, v)).1 ∧
      s2Eval (saddlePertS2 K) u v = (saddlePert K (u, v)).2) :
    let h := Splitting.R01.hSaddle K
    let Q₂ := s2Comp2 (saddlePertS2 K) (s2U + U₁) (s2V + U₂)
    let r₁ := min (r / 4) (r ^ 2 / 80)
    DifferentiableOn ℂ (moserB h zA Q₂) (ball (0 : ℂ) (r ^ 2)) ∧
    moserB h zA Q₂ 0 = 0 ∧
    ∀ {u v : ℂ}, ‖u‖ ≤ r₁ → ‖v‖ ≤ r₁ →
      ‖(moserPhi U₁ U₂ (u, v)).1‖ ≤ 1 / 12 ∧ ‖(moserPhi U₁ U₂ (u, v)).2‖ ≤ 1 / 12 ∧
      ‖(moserSigma h zA (u, v)).1‖ ≤ r / 2 ∧ ‖(moserSigma h zA (u, v)).2‖ ≤ r / 2 ∧
      (saddleConjugated K (moserPhi U₁ U₂ (u, v))).1 = (moserPhi U₁ U₂ (moserSigma h zA (u, v))).1 ∧
      (saddleConjugated K (moserPhi U₁ U₂ (u, v))).2 =
        (moserPhi U₁ U₂ (moserSigma h zA (u, v))).2 + v * moserB h zA Q₂ (u * v) := by
  intro h Q₂ r₁
  set Q₁ := s2Comp2 (saddlePertS1 K) (s2U + U₁) (s2V + U₂)
  have hr_q : r ≤ 1 / 4 := by linarith
  have hr32_le : r ^ ((3 : ℝ) / 2) ≤ r / 2 := by
    have hr32 : r ^ ((3 : ℝ) / 2) = r * Real.sqrt r := by
      rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hr, Real.rpow_one, Real.sqrt_eq_rpow]
    have hsq : Real.sqrt r ≤ 1 / 2 := by
      calc Real.sqrt r ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hr_q
        _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hr32]; nlinarith
  have hU1_le : s2Norm r U₁ ≤ r / 2 := by linarith [s2Norm_nonneg hr.le U₂]
  have hU2_le : s2Norm r U₂ ≤ r / 2 := by linarith [s2Norm_nonneg hr.le U₁]
  have hphi_u_norm : s2Norm r (s2U + U₁) ≤ 2 * r := by
    have := s2Norm_add_le hr.le (hasS2Norm_u r) hU1; rw [s2Norm_u] at this; linarith
  have hphi_v_norm : s2Norm r (s2V + U₂) ≤ 2 * r := by
    have := s2Norm_add_le hr.le (hasS2Norm_v r) hU2; rw [s2Norm_v] at this; linarith
  have hc1 := s2Comp2_spec hr (by positivity : 0 ≤ 2 * r) (by linarith : 2 * r ≤ 1 / 12) hP1
    (hasS2Norm_add hr.le (hasS2Norm_u r) hU1) (hasS2Norm_add hr.le (hasS2Norm_v r) hU2) hphi_u_norm hphi_v_norm
  have hc2 := s2Comp2_spec hr (by positivity : 0 ≤ 2 * r) (by linarith : 2 * r ≤ 1 / 12) hP2
    (hasS2Norm_add hr.le (hasS2Norm_u r) hU1) (hasS2Norm_add hr.le (hasS2Norm_v r) hU2) hphi_u_norm hphi_v_norm
  have ho_u : HasOrderGe 1 (s2U + U₁) := fun p hp => by
    rcases p with ⟨m, n⟩; dsimp only at hp
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [s2U, hoU1 (0, 0) (by norm_num)]
  have ho_v : HasOrderGe 1 (s2V + U₂) := fun p hp => by
    rcases p with ⟨m, n⟩; dsimp only at hp
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [s2V, hoU2 (0, 0) (by norm_num)]
  have hoQ2 : HasOrderGe 2 Q₂ := hasOrderGe_comp2 hoP2 ho_u ho_v
  have hA_spec := iSeries1D_spec hr hzA hiA
  obtain ⟨hB_eq, hB_diff, hB_zero⟩ := moserB_diff_and_zero (h := h) hr hzA hiA hA0 hc2.1 hoQ2
  let divV : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then Q₂ (p.1, p.2 + 1) else 0
  refine ⟨hB_diff, hB_zero, ?_⟩
  intro u v hu1 hv1
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁_le_r4 : r₁ ≤ r / 4 := min_le_left _ _
  have hr₁_le_r : r₁ ≤ r := by linarith
  have hu : ‖u‖ ≤ r / 4 := hu1.trans hr₁_le_r4
  have hv : ‖v‖ ≤ r / 4 := hv1.trans hr₁_le_r4
  have hu_r : ‖u‖ ≤ r := by linarith
  have hv_r : ‖v‖ ≤ r := by linarith
  have hphi1_n : ‖(moserPhi U₁ U₂ (u, v)).1‖ ≤ 1 / 12 := by
    unfold moserPhi; dsimp only
    have h1 := norm_s2Eval_le hr.le hU1 hu_r hv_r
    have htri := norm_add_le u (s2Eval U₁ u v); linarith
  have hphi2_n : ‖(moserPhi U₁ U₂ (u, v)).2‖ ≤ 1 / 12 := by
    unfold moserPhi; dsimp only
    have h1 := norm_s2Eval_le hr.le hU2 hu_r hv_r
    have htri := norm_add_le v (s2Eval U₂ u v); linarith
  set A_uv : ℂ := moserA zA (u * v)
  set lam : ℂ := Complex.exp ((h : ℂ) * A_uv)
  have hlam_inv : lam⁻¹ = Complex.exp (-((h : ℂ) * A_uv)) := (Complex.exp_neg _).symm
  have hI_le : ‖u * v‖ ≤ r ^ 2 := by
    rw [norm_mul, sq]; exact mul_le_mul hu_r hv_r (norm_nonneg _) hr.le
  obtain ⟨hlam_norm, hlaminv_norm⟩ := moser_lam_bounds hh0 hh1 hr hzA hiA hleA hI_le
  have hsig1_n : ‖(moserSigma h zA (u, v)).1‖ ≤ r / 2 := by
    unfold moserSigma; dsimp only; rw [norm_mul]; nlinarith [norm_nonneg u]
  have hsig2_n : ‖(moserSigma h zA (u, v)).2‖ ≤ r / 2 := by
    unfold moserSigma; dsimp only; rw [← hlam_inv, norm_mul]; nlinarith [norm_nonneg v]
  have hsig1_r : ‖lam * u‖ ≤ r := by
    have h1 : ‖lam * u‖ ≤ r / 2 := by simpa [moserSigma, lam, A_uv] using hsig1_n
    linarith
  have hsig2_r : ‖lam⁻¹ * v‖ ≤ r := by
    have h2 : ‖lam⁻¹ * v‖ ≤ r / 2 := by simpa [moserSigma, hlam_inv, A_uv] using hsig2_n
    linarith
  have hphi_eval_u : s2Eval (s2U + U₁) u v = (moserPhi U₁ U₂ (u, v)).1 := by
    rw [s2Eval_add hr.le (hasS2Norm_u r) hU1 hu_r hv_r, s2Eval_u]; rfl
  have hphi_eval_v : s2Eval (s2V + U₂) u v = (moserPhi U₁ U₂ (u, v)).2 := by
    rw [s2Eval_add hr.le (hasS2Norm_v r) hU2 hu_r hv_r, s2Eval_v]; rfl
  have hQ1_eval : s2Eval Q₁ u v = (saddlePert K (moserPhi U₁ U₂ (u, v))).1 := by
    rw [hc1.2.2 hu_r hv_r, hphi_eval_u, hphi_eval_v]; exact (hP_eval hphi1_n hphi2_n).1
  have hQ2_eval : s2Eval Q₂ u v = (saddlePert K (moserPhi U₁ U₂ (u, v))).2 := by
    rw [hc2.2.2 hu_r hv_r, hphi_eval_u, hphi_eval_v]; exact (hP_eval hphi1_n hphi2_n).2
  have hoQ1 : HasOrderGe 2 Q₁ := hasOrderGe_comp2 hoP1 ho_u ho_v
  have hQ1_r_le20 : s2Norm r Q₁ ≤ 20 :=
    hc1.2.1.trans ((s2Norm_mono (by positivity) (by linarith) hP1).trans hP1_norm)
  have hlam_id : lam = Complex.exp (h : ℂ) + (h : ℂ) * s2Eval (s2DivU Q₁) u v :=
    moser_lam_log_identity hh0 hh1 hr hc1.1 hoQ1 hQ1_r_le20 hzA hiA hzA_eq hu1 hv1
  refine ⟨hphi1_n, hphi2_n, hsig1_n, hsig2_n, ?_, ?_⟩
  · have h1 := moser_comp_eval_identity hh0 hh1 hr (Or.inl rfl) hU1 hc1.1 hzA hiA hleA
      (by rw [hzA_eq]; exact congrArg Prod.fst hfix) hu_r hv_r rfl hsig1_r hsig2_r
    have hdiv1 := s2Eval_divU_mul_u Q₁ u v
    have hconj1 : (saddleConjugated K (moserPhi U₁ U₂ (u, v))).1 =
        Complex.exp (h : ℂ) * (moserPhi U₁ U₂ (u, v)).1 + (h : ℂ) * s2Eval Q₁ u v := by
      rw [hQ1_eval]; unfold saddlePert; dsimp only [h]
      have hhne : ((Splitting.R01.hSaddle K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hhne, one_mul]; ring
    rw [hconj1]; unfold moserPhi moserSigma; dsimp only
    rw [← hlam_inv]; simp only [Int.cast_one, mul_one] at h1
    change Complex.exp (h : ℂ) * (u + s2Eval U₁ u v) + (h : ℂ) * s2Eval Q₁ u v =
      lam * u + s2Eval U₁ (lam * u) (lam⁻¹ * v)
    change s2Eval U₁ (lam * u) (lam⁻¹ * v) - Complex.exp (h : ℂ) * s2Eval U₁ u v =
      (h : ℂ) * (s2Eval Q₁ u v - s2Eval (s2Group 1 Q₁) u v) at h1
    linear_combination -h1 + u * (-hlam_id) - (h : ℂ) * hdiv1
  · have h2 := moser_comp_eval_identity hh0 hh1 hr (Or.inr rfl) hU2 hc2.1 hzA hiA hleA
      (by rw [hzA_eq]; exact congrArg Prod.snd hfix) hu_r hv_r rfl hsig1_r hsig2_r
    have hdiv2 := s2Eval_divV_mul_v Q₂ u v
    have hconj2 : (saddleConjugated K (moserPhi U₁ U₂ (u, v))).2 =
        Complex.exp (-(h : ℂ)) * (moserPhi U₁ U₂ (u, v)).2 + (h : ℂ) * s2Eval Q₂ u v := by
      rw [hQ2_eval]; unfold saddlePert; dsimp only [h]
      have hhne : ((Splitting.R01.hSaddle K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hhne, one_mul]; ring
    rw [hconj2, hB_eq]; unfold moserPhi moserSigma; dsimp only
    rw [← hlam_inv]; simp only [Int.cast_neg, Int.cast_one, mul_neg_one] at h2
    change Complex.exp (-(h : ℂ)) * (v + s2Eval U₂ u v) + (h : ℂ) * s2Eval Q₂ u v =
      lam⁻¹ * v + s2Eval U₂ (lam * u) (lam⁻¹ * v) +
        v * (Complex.exp (-(h : ℂ)) - lam⁻¹ + (h : ℂ) * iSeries1D divV (u * v))
    change s2Eval U₂ (lam * u) (lam⁻¹ * v) - Complex.exp (-(h : ℂ)) * s2Eval U₂ u v =
      (h : ℂ) * (s2Eval Q₂ u v - s2Eval (s2Group (-1) Q₂) u v) at h2
    linear_combination -h2 + (h : ℂ) * (-hdiv2)

end SmallParameterStandardMap.ReturnGeom.R02
