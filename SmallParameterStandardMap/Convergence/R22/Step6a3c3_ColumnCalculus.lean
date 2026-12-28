module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c1_ColumnJetDefs

@[expose] public section

/-!
# R22 Step 6a3c3. Spatial differentiation in column peak coordinates

Write the peak-to-valley map as a composition through the intermediate date.
The first derivative is the transfer times the derivative to that date.
Differentiating this identity gives both the diagonal and the mixed terms.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}

namespace ColumnJet

open Real

local notation "V" => ℂ × ℂ
local notation "Lin" => (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)

variable {Ω : Set ℂ} {U : Set V} {A Z f : V → V} {p d q : ℂ → V} {L : ℂ → Lin}


private lemma diff_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} {M : E → Lin}
    (h : ∀ w : V, DifferentiableOn ℂ (fun t => M t w) W) :
    DifferentiableOn ℂ M W := by
  let B := ContinuousLinearMap.smulRightL ℂ ℂ ℂ V V
  have h₁ := (B (ContinuousLinearMap.fst ℂ ℂ ℂ)).differentiable.comp_differentiableOn (h (1,0))
  have h₂ := (B (ContinuousLinearMap.snd ℂ ℂ ℂ)).differentiable.comp_differentiableOn (h (0,1))
  refine (h₁.add h₂).congr fun t _ => ContinuousLinearMap.ext fun w => ?_
  have hw : w = w.1 • ((1,0) : V) + w.2 • ((0,1) : V) := by ext <;> simp
  change M t w = w.1 • M t (1,0) + w.2 • M t (0,1)
  rw [← map_smul,← map_smul,← map_add,← hw]

/-- Holomorphicity of the Jacobian as a continuous-linear-map valued function. -/
lemma diff_jac (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U :=
  diff_lin (differentiableOn_fderiv_apply_pair hu hf)

lemma diff_adj (hL : DifferentiableOn ℂ L Ω) :
    DifferentiableOn ℂ (fun t => clm2C_adj (L t)) Ω := by
  apply diff_lin
  intro w
  simp only [clm2C_adj_apply]
  have h₁ := hL.clm_apply (differentiableOn_const ((1,0) : V))
  have h₂ := hL.clm_apply (differentiableOn_const ((0,1) : V))
  exact ((h₂.snd.mul_const _).sub (h₂.fst.mul_const _)).prodMk
    ((h₁.snd.neg.mul_const _).add (h₁.fst.mul_const _))

lemma real_adj {B : Lin} {w : V} (hB : ∀ v, realPair v → realPair (B v)) (hw : realPair w) :
    realPair (clm2C_adj B w) := by
  have h₁ := hB (1,0) ⟨rfl,rfl⟩
  have h₂ := hB (0,1) ⟨rfl,rfl⟩
  simp [clm2C_adj_apply,realPair,h₁.1,h₁.2,h₂.1,h₂.2,hw.1,hw.2]

lemma jac_eval (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : V} (hz : z ∈ U) (v w : V) :
    fderiv ℂ (fun y => fderiv ℂ f y w) z v = fderiv ℂ (fderiv ℂ f) z v w := by
  have h := (diff_jac hu hf).differentiableAt (hu.mem_nhds hz)
  exact congrArg (fun M : Lin => M v)
    (((ContinuousLinearMap.apply ℂ (V) w).hasFDerivAt.comp z h.hasFDerivAt).fderiv)

lemma hessian_diff (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hp : DifferentiableOn ℂ p Ω) (hm : MapsTo p Ω U) (hq : DifferentiableOn ℂ q Ω) :
    DifferentiableOn ℂ (fun t => fderiv ℂ (fderiv ℂ f) (p t) (q t) (q t)) Ω := by
  refine DifferentiableOn.clm_apply (diff_lin fun w => ?_) hq
  have hd := diff_jac hu (differentiableOn_fderiv_apply_pair hu hf w)
  exact ((hd.comp hp hm).clm_apply hq).congr fun t ht => (jac_eval hu hf (hm ht) _ _).symm

lemma jac_real (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hr : ∀ z ∈ U, realPair z → realPair (f z)) {z : V} (hz : z ∈ U) (hzr : realPair z)
    (w : V) (hw : realPair w) : realPair (fderiv ℂ f z w) :=
  fderiv_real_axis_im_zero hu hf (fun _ _ huv => hr _ huv ⟨rfl,rfl⟩) hz hzr hw

lemma hessian_real (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hr : ∀ z ∈ U, realPair z → realPair (f z)) {z : V} (hz : z ∈ U) (hzr : realPair z)
    {w : V} (hw : realPair w) : realPair (fderiv ℂ (fderiv ℂ f) z w w) := by
  rw [← jac_eval hu hf hz]
  exact jac_real hu (differentiableOn_fderiv_apply_pair hu hf w)
    (fun _ hy hyr => jac_real hu hf hr hy hyr w hw) hz hzr w hw

/-- Change of variables for the second spatial derivative evaluated twice on `d`. -/
def diagonal (A Z : V → V) (z : V) (L : Lin) (d : V) : V :=
  let q := clm2C_adj (fderiv ℂ A z) d
  fderiv ℂ (fderiv ℂ Z) z q q - L (fderiv ℂ (fderiv ℂ A) z q q)

lemma diagonal_diff (hu : IsOpen U) (ha : DifferentiableOn ℂ A U) (hz : DifferentiableOn ℂ Z U)
    (hp : DifferentiableOn ℂ p Ω) (hm : MapsTo p Ω U)
    (hL : DifferentiableOn ℂ L Ω) (hd : DifferentiableOn ℂ d Ω) :
    DifferentiableOn ℂ (fun t => diagonal A Z (p t) (L t) (d t)) Ω := by
  have hq := (diff_adj ((diff_jac hu ha).comp hp hm)).clm_apply hd
  exact (hessian_diff hu hz hp hm hq).sub (hL.clm_apply (hessian_diff hu ha hp hm hq))

lemma diagonal_real (hu : IsOpen U) (ha : DifferentiableOn ℂ A U) (hz : DifferentiableOn ℂ Z U)
    (har : ∀ z ∈ U, realPair z → realPair (A z)) (hzr : ∀ z ∈ U, realPair z → realPair (Z z))
    {z : V} {B : Lin} {w : V} (hm : z ∈ U) (hp : realPair z)
    (hB : ∀ v, realPair v → realPair (B v)) (hw : realPair w) :
    realPair (diagonal A Z z B w) := by
  have hq := real_adj (jac_real hu ha har hm hp) hw
  have h₁ := hessian_real hu hz hzr hm hp hq
  have h₂ := hB _ (hessian_real hu ha har hm hp hq)
  simp only [diagonal,realPair,Prod.fst_sub,Prod.snd_sub,Complex.sub_im,h₁.1,h₁.2,h₂.1,h₂.2,
    sub_zero,and_self]

/-- Differentiate the transfer identity with the peak direction held fixed. -/
lemma mixed {s : ℂ} {v w : V} {N : ℂ → V} (hu : IsOpen U)
    (ha : DifferentiableOn ℂ A U) (hz : DifferentiableOn ℂ Z U)
    (hp : HasDerivAt p v s) (hm : p s ∈ U)
    (hL : DifferentiableAt ℂ L s) (hd : DifferentiableAt ℂ d s)
    (hN : ∀ᶠ t in 𝓝 s, N t = L t (d t))
    (he : ∀ᶠ t in 𝓝 s, (L t).comp (fderiv ℂ A (p t)) = fderiv ℂ Z (p t))
    (hw : fderiv ℂ A (p s) w = d s) :
    deriv N s - L s (deriv d s) =
      fderiv ℂ (fderiv ℂ Z) (p s) v w - L s (fderiv ℂ (fderiv ℂ A) (p s) v w) := by
  have h₁ := ((diff_jac hu ha).differentiableAt (hu.mem_nhds hm)).hasFDerivAt.comp_hasDerivAt s hp
  have h₂ := ((diff_jac hu hz).differentiableAt (hu.mem_nhds hm)).hasFDerivAt.comp_hasDerivAt s hp
  have hc := (hL.hasDerivAt.clm_comp h₁).unique (h₂.congr_of_eventuallyEq he)
  have hn := (hL.hasDerivAt.clm_apply hd.hasDerivAt).congr_of_eventuallyEq hN
  have heq := congrArg (fun M : Lin => M w) hc
  simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,hw] at heq
  rw [hn.deriv,add_sub_cancel_right,← heq,add_sub_cancel_right]

/-- Two Cauchy estimates with respect to the spatial variables. -/
lemma spatial_bounds {r x : ℝ} (hx : 100 ≤ x) (hr : exp (-66*x) ≤ r)
    (hf : DifferentiableOn ℂ f (ball (0 : V) r))
    (h : ∀ z ∈ ball (0 : V) r, norm2C (f z) ≤ 1)
    {z : V} (hz : norm2C z < r/4) (w : V) :
    norm2C (fderiv ℂ f z w) ≤ exp (70*x) * norm2C w ∧
    norm2C (fderiv ℂ (fderiv ℂ f) z w w) ≤ exp (140*x) * norm2C w * norm2C w := by
  have hr0 := (exp_pos _).trans_le hr
  have h₁ {p : V} (hp : norm2C p < r/2) :
      norm2C (fderiv ℂ f p w) ≤ exp (70*x) * norm2C w := by
    refine (norm2C_fderiv_le_of_ball hr0 zero_le_one hf
      (fun y hy => (Step2.norm_le_norm2C _).trans (h y hy)) hp w).trans
      (mul_le_mul_of_nonneg_right ?_ (norm2C_nonneg _))
    rw [div_le_iff₀ hr0]
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (exp_pos _).le)
    rw [← exp_add]
    linarith only [hx, add_one_le_exp (70*x + -66*x)]
  refine ⟨h₁ (by linarith),?_⟩
  have hhalf (y : V) (hy : y ∈ ball (0 : V) (r/8)) : norm2C (z+y) < r/2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have hy' := (norm2C_le_sqrt2_norm y).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg y))
    exact (norm2C_add_le _ _).trans_lt (by linarith only [hz,hy',mem_ball_zero_iff.mp hy])
  let G := fun p => fderiv ℂ f p w
  have hG := differentiableOn_fderiv_apply_pair isOpen_ball hf w
  have hsub : MapsTo (fun y => z+y) (ball (0 : V) (r/8)) (ball 0 r) := fun y hy =>
    mem_ball_zero_iff.mpr ((Step2.norm_le_norm2C _).trans_lt ((hhalf y hy).trans (by linarith)))
  have hzm : z ∈ ball (0 : V) r := mem_ball_zero_iff.mpr
    ((Step2.norm_le_norm2C _).trans_lt (by linarith))
  have he : fderiv ℂ (fun y => G (z+y)) 0 = fderiv ℂ G z := by
    have hh : DifferentiableAt ℂ G (z+0) := by
      rw [add_zero]; exact hG.differentiableAt (isOpen_ball.mem_nhds hzm)
    have h0 := (hh.hasFDerivAt.comp 0 ((hasFDerivAt_id (𝕜 := ℂ) (0 : V)).const_add z)).fderiv
    rw [add_zero,ContinuousLinearMap.comp_id] at h0
    exact h0
  have hw := norm2C_nonneg w
  have hb := norm2C_fderiv_le_of_ball (show 0 < r/8 by positivity)
    (show 0 ≤ exp (70*x) * norm2C w by positivity)
    (hG.comp (differentiableOn_id.const_add z) hsub)
    (fun y hy => (Step2.norm_le_norm2C _).trans (h₁ (hhalf y hy)))
    (ζ₀ := 0) (by rw [norm2C_zero]; positivity) w
  rw [← jac_eval isOpen_ball hf hzm,← show fderiv ℂ (fun y => G (z+y)) 0 =
    fderiv ℂ (fun y => fderiv ℂ f y w) z from he]
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ hw
  rw [show 32 * (exp (70*x) * norm2C w) / (r/8) = 256 * exp (70*x) / r * norm2C w by ring]
  apply mul_le_mul_of_nonneg_right _ hw
  rw [div_le_iff₀ hr0]
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (exp_pos _).le)
  rw [← exp_add,← le_div_iff₀ (exp_pos _), ← exp_sub]
  linarith only [hx,add_one_le_exp (140*x + -66*x - 70*x)]

lemma diagonal_bound {r x : ℝ} (hx : 100 ≤ x) (hr : exp (-66*x) ≤ r)
    (ha : DifferentiableOn ℂ A (ball (0 : V) r)) (hz : DifferentiableOn ℂ Z (ball (0 : V) r))
    (ha' : ∀ z ∈ ball (0 : V) r, norm2C (A z) ≤ 1)
    (hz' : ∀ z ∈ ball (0 : V) r, norm2C (Z z) ≤ 1)
    {z : V} {w : V} {B : Lin} (hm : norm2C z < r/4)
    (hb : B = (fderiv ℂ Z z).comp (clm2C_adj (fderiv ℂ A z)))
    (hw : norm2C w ≤ exp ((45/1000 : ℝ)*x)) : norm2C (diagonal A Z z B w) ≤ exp (704*x) := by
  let q := clm2C_adj (fderiv ℂ A z) w
  have hadj (v : V) : norm2C (clm2C_adj (fderiv ℂ A z) v) ≤ exp (71*x) * norm2C v := by
    refine (clm2C_adj_norm2C_le (exp_pos _).le (fun v => (spatial_bounds hx hr ha ha' hm v).1) v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm2C_nonneg _))
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
    linarith only [hx,add_one_le_exp (71*x-70*x)]
  have hq : norm2C q ≤ exp (72*x) := by
    apply (hadj w).trans
    apply (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith
  have hh : exp (140*x) * norm2C q * norm2C q ≤ exp (284*x) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hq (exp_pos _).le) hq
      (norm2C_nonneg _) (by positivity)).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]; linarith
  have h₁ := ((spatial_bounds hx hr hz hz' hm q).2.trans hh)
  have h₂ := ((spatial_bounds hx hr ha ha' hm q).2.trans hh)
  have h₃ := ((spatial_bounds hx hr hz hz' hm (clm2C_adj (fderiv ℂ A z)
    (fderiv ℂ (fderiv ℂ A) z q q))).1.trans
    (mul_le_mul_of_nonneg_left ((hadj _).trans (mul_le_mul_of_nonneg_left h₂
      (exp_pos _).le)) (exp_pos _).le))
  rw [← exp_add,← exp_add] at h₃
  have h₄ : 2 * exp (70*x+(71*x+284*x)) ≤ exp (704*x) := by
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
    linarith only [hx,add_one_le_exp (704*x-(70*x+(71*x+284*x)))]
  have he := exp_le_exp.mpr (show 284*x ≤ 70*x+(71*x+284*x) by linarith)
  rw [hb]
  exact (norm2C_sub_le _ _).trans ((add_le_add h₁ h₃).trans (by linarith only [he,h₄]))

end ColumnJet

end

end SmallParameterStandardMap.R22.Step6
