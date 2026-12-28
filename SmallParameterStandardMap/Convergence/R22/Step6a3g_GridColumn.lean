module

public import SmallParameterStandardMap.Convergence.R22.Step6b1_GridInputs
public import SmallParameterStandardMap.Convergence.R22.Step6a3c1_ColumnJetDefs
public import SmallParameterStandardMap.Convergence.R22.Step5b_CurvedArrayTransverse

@[expose] public section

/-!
# Analytic transverse data for a column of the grid

The frame determinant has subexponential growth because both transferred
velocities have polynomial growth. This allows the use of the strict
degree inequality for the column, with no fixed loss in the exponent.

On the column disk the scaled normal vector is close to the unit vector at
the valley. The scalar denominator stays away from zero after scaling, and
the normalized transverse velocity converges to the difference of the two
coordinate vectors.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}


namespace ColumnBounds

private lemma polynomial_le_exp (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, A * (2 + x) ^ A ≤ Real.exp (δ * x) := by
  have h : Tendsto (fun x : ℝ => A * (2 + x) ^ A / Real.exp (δ*x)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A δ hδ).comp
      (tendsto_atTop_add_const_left atTop 2 tendsto_id)
    have h0 := ht.const_mul (A * Real.exp (δ*2))
    rw [mul_zero] at h0
    refine h0.congr fun x => ?_
    simp only [Function.comp_def,id,div_eq_mul_inv,← Real.exp_neg]
    calc
      _ = A * (2+x)^A * (Real.exp (δ*2) * Real.exp (-δ * (2+x))) := by ring
      _ = _ := by rw [← Real.exp_add,show δ*2 + -δ * (2+x) = -(δ*x) by ring]
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with x hx
  exact (div_le_one (Real.exp_pos _)).mp (le_of_lt hx)

/-- Use the two polynomial estimates separately so that the exponential
rate in the determinant bound can be arbitrarily small. -/
lemma sigma_subexponential
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, |valleySigma T ω n| ≤ Real.exp (δ * T.x_off n ω) := by
  obtain ⟨A,_,_,_,_,_,_,_,_,hP⟩ :=
    inner_arm_B_z_bounds T hks_pos hks_lim hω (Nat.zero_le M_idx) (Nat.zero_le M_idx) true
  obtain ⟨B,_,_,_,_,_,_,_,_,hQ⟩ :=
    inner_arm_B_z_bounds T hks_pos hks_lim hω (Nat.zero_le M_idx) (Nat.zero_le M_idx) false
  have ht := (goodOmega_x_off_top hω).1
  filter_upwards [hP,hQ,ht.eventually (polynomial_le_exp A (half_pos hδ)),
    ht.eventually (polynomial_le_exp B (half_pos hδ))] with n hp hq ha hb
  have h₁ : norm2 (valleyWP T ω n 0 0) ≤ Real.exp (δ/2 * T.x_off n ω) := hp.1.trans ha
  have h₂ : norm2 (valleyWQ T ω n 0 0) ≤ Real.exp (δ/2 * T.x_off n ω) := hq.1.trans hb
  have h := Step3.norm_det2C_le (ofReal2 (valleyWP T ω n 0 0)) (ofReal2 (valleyWQ T ω n 0 0))
  rw [Step3.det2C_ofReal2,Complex.norm_real,Real.norm_eq_abs,norm2C_ofReal2,norm2C_ofReal2] at h
  refine h.trans ((mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,← add_mul,add_halves]

private lemma det_at_valley {k : ℝ} {orb : ℤ → Torus} {h : ℤ → ℝ}
    {e : ℤ → ℝ × ℝ} {J : ℤ} {v : ℝ × ℝ} (hc : IsConsistentSectionOrbit F k orb h e)
    (hd : 1 / Real.sqrt 2 ≤ det2 (e J) v) :
    det2 (e 0) (matApp (transferMat (F.sec k).returnDeriv orb J 0)
      ((Real.exp (-(h J)) / det2 (e J) v) • v)) = 1 := by
  have hne := (lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / Real.sqrt 2) hd).ne'
  have hdet := fun s => (hc.2 s).2.2.2.1
  have he := transferMat_unit_vec hdet (fun s => (hc.2 s).2.2.2.2.2.1) J 0
  rw [hc.1,zero_sub] at he
  have h := det2_matApp (transferMat (F.sec k).returnDeriv orb J 0)
    (e J) ((Real.exp (-(h J)) / det2 (e J) v) • v)
  rw [he,det2_smul_left,transferMat_det hdet,one_mul,det2_smul_right,div_mul_cancel₀ _ hne] at h
  exact mul_left_cancel₀ (Real.exp_pos _).ne' (h.trans (mul_one _).symm)

lemma frame_identity {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) :
    ∀ᶠ n in atTop, norm2 (valleyE0 T ω n) = 1 ∧
      valleySigma T ω n • matApp (valleyU T ω n)⁻¹ (valleyE0 T ω n) = (1,-1) := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h := (hlaw n hn).2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  refine ⟨(h.1.2 0).2.2.2.2.1,valleyU_inv_e0 T ?_ ?_ ?_⟩
  · exact det_at_valley h.1 h.2.2.2.2.2.1
  · exact det_at_valley h.1 h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

section Degrees

variable {lam : ℝ} (deg : R22Degrees lam)

/-- Half the slack between the scalar growth rate and the column degree. -/
def slack : ℝ := (((deg.m_col:ℝ)+1)*deg.c_col - 703) / 2

lemma slack_pos : 0 < slack deg := by
  have h := (le_max_right _ _).trans_lt deg.hmcol_rate
  rw [deg.hCstar_eq] at h
  unfold slack
  linarith

def bound (x : ℝ) : ℝ :=
  8 * Real.exp ((703 + slack deg) * x) +
    4 * (Real.exp (2*x) + Real.exp ((deg.n_deg:ℝ)*deg.c_disk*x))

lemma bound_nonneg (x : ℝ) : 0 ≤ bound deg x := by unfold bound; positivity

private lemma exp_over_radius {a : ℝ} (ha : a < ((deg.m_col:ℝ)+1)*deg.c_col) :
    Tendsto (fun x => Real.exp (a*x) / (Real.exp (deg.c_col*x)/2)^(deg.m_col+1))
      atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (sub_pos.mpr ha) tendsto_id)).mul_const ((2:ℝ)^(deg.m_col+1))
  rw [zero_mul] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_def,id,div_pow,← Real.exp_natCast_mul,Nat.cast_add,Nat.cast_one]
  rw [div_div_eq_mul_div, mul_div_right_comm,← Real.exp_sub]
  congr 2
  ring

lemma bound_zero :
    Tendsto (fun x => bound deg x / (Real.exp (deg.c_col*x)/2)^(deg.m_col+1))
      atTop (𝓝 0) := by
  have ha : 703 + slack deg < ((deg.m_col:ℝ)+1)*deg.c_col := by
    have h := slack_pos deg
    unfold slack at *
    linarith
  have hb := (le_max_left _ _).trans_lt deg.hmcol_rate
  have h := ((exp_over_radius deg ha).const_mul 8).add
    (((exp_over_radius deg ((le_max_left _ _).trans_lt hb)).add
      (exp_over_radius deg ((le_max_right _ _).trans_lt hb))).const_mul 4)
  simpa only [bound,add_div,mul_div_assoc,mul_zero,add_zero] using h

end Degrees

section Estimates

variable {x σ : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ} {E : ℝ × ℝ} {N J : ℂ × ℂ}

/-- The vector in the transverse direction, expressed in the valley basis. -/
def velocity (x σ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (N : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.exp (-x) * σ : ℝ) : ℂ) • matAppComplex A N

/-- The second directional derivative term divided by the squared frame
normalization. -/
def scalar (σ : ℝ) (E : ℝ × ℝ) (N J : ℂ × ℂ) : ℂ :=
  (σ : ℂ) * Step3.det2C N J / (dot2C (ofReal2 E) N) ^ 2

private lemma exp_close (hx : 1000 ≤ x) :
    Real.exp (-(8 / 1000 : ℝ) * x) ≤ 1 / 2 := by
  rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [Real.add_one_le_exp ((8/1000:ℝ)*x),hx]

/-- The scaled denominator is within one half of one. -/
lemma normal_bounds (hx : 1000 ≤ x) (he : norm2 E = 1)
    (hN : norm2C ((Real.exp (-x) : ℂ) • N - ofReal2 E) ≤ Real.exp (-(8/1000:ℝ)*x)) :
    norm2C N ≤ 2 * Real.exp x ∧ Real.exp x / 2 ≤ ‖dot2C (ofReal2 E) N‖ := by
  let V := (Real.exp (-x) : ℂ) • N
  have hv : norm2C (V - ofReal2 E) ≤ 1/2 := hN.trans (exp_close hx)
  have hE : norm2C (ofReal2 E) = 1 := (norm2C_ofReal2 E).trans he
  have hn := norm2C_add_le (V - ofReal2 E) (ofReal2 E)
  rw [sub_add_cancel,hE] at hn
  have hnv : norm2C V ≤ 2 := by linarith
  have hunit : dot2C (ofReal2 E) (ofReal2 E) = 1 := by
    have h := congrArg (· ^ 2) he
    rw [norm2,Real.sq_sqrt (normSq2_nonneg _),one_pow] at h
    rw [dot2C_ofReal2,show dot2 E E = 1 by simpa [dot2,normSq2,sq] using h,Complex.ofReal_one]
  have hclose := norm_dot2C_le (ofReal2 E) (V - ofReal2 E)
  have hsub : dot2C (ofReal2 E) (V - ofReal2 E) =
      dot2C (ofReal2 E) V - dot2C (ofReal2 E) (ofReal2 E) := by
    simp only [dot2C,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hsub,hunit,hE,one_mul] at hclose
  have hl := norm_sub_norm_le (1:ℂ) (dot2C (ofReal2 E) V)
  rw [norm_one,norm_sub_rev] at hl
  have hden : 1/2 ≤ ‖dot2C (ofReal2 E) V‖ := by linarith
  have heq : dot2C (ofReal2 E) V = (Real.exp (-x) : ℂ) * dot2C (ofReal2 E) N := by
    simp only [dot2C,V,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [heq,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg,inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos _)] at hden
  unfold V at hnv
  rw [norm2C_smul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)] at hnv
  exact ⟨hnv,by linarith⟩

lemma scalar_bound {δ : ℝ} (hs : |σ| ≤ Real.exp (δ*x))
    (hN : norm2C N ≤ 2 * Real.exp x)
    (hd : Real.exp x / 2 ≤ ‖dot2C (ofReal2 E) N‖)
    (hJ : norm2C J ≤ Real.exp (704*x)) :
    ‖scalar σ E N J‖ ≤ 8 * Real.exp ((703 + δ)*x) := by
  have hpos := (half_pos (Real.exp_pos x)).trans_le hd
  rw [scalar,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    div_le_iff₀ (pow_pos hpos 2)]
  calc
    _ ≤ Real.exp (δ*x) * (2 * Real.exp x * Real.exp (704*x)) :=
      mul_le_mul hs ((Step3.norm_det2C_le _ _).trans
        (mul_le_mul hN hJ (norm2C_nonneg _) (by positivity))) (norm_nonneg _) (Real.exp_pos _).le
    _ = 8 * Real.exp ((703 + δ)*x) * (Real.exp x / 2)^2 := by
      rw [show (703 + δ)*x = δ*x + 704*x - x by ring,Real.exp_sub,Real.exp_add]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by positivity)

lemma velocity_close (hσ : |σ| ≤ Real.exp (x / 500)) (hA : eucOpNorm A ≤ Real.exp (x/400))
    (hE : σ • matApp A E = (1,-1))
    (hN : norm2C ((Real.exp (-x) : ℂ) • N - ofReal2 E) ≤ Real.exp (-(8/1000:ℝ)*x)) :
    norm2C (velocity x σ A N - ofReal2 (1,-1)) ≤ 2 * Real.exp (-(7/2000:ℝ)*x) := by
  have he : ofReal2 (1,-1) = (σ : ℂ) • matAppComplex A (ofReal2 E) := by
    rw [← hE,Step6.matAppComplex_ofReal2]
    ext <;> simp [ofReal2]
  have heq : velocity x σ A N - ofReal2 (1,-1) =
      (σ : ℂ) • matAppComplex A ((Real.exp (-x) : ℂ) • N - ofReal2 E) := by
    rw [he,matAppComplex_sub,matAppComplex_smul,smul_sub,smul_smul,velocity,
      Complex.ofReal_mul,mul_comm (σ : ℂ)]
  rw [heq,norm2C_smul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ Real.exp (x/500) * (2 * Real.exp (x/400) * Real.exp (-(8/1000:ℝ)*x)) := by
      refine mul_le_mul hσ ((norm2C_matAppComplex_le _ _).trans ?_) (norm2C_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) hA
        (eucOpNorm_nonneg _) (by norm_num)) hN (norm2C_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc (2:ℝ),mul_left_comm _ (2:ℝ),← Real.exp_add,← Real.exp_add]
      congr 2
      ring

lemma velocity_bound (hx : 1000 ≤ x)
    (hv : norm2C (velocity x σ A N - ofReal2 (1,-1)) ≤ 2 * Real.exp (-(7/2000:ℝ)*x)) :
    norm2C (velocity x σ A N) ≤ 4 := by
  have h1 := norm2C_add_le (velocity x σ A N - ofReal2 (1,-1)) (ofReal2 (1,-1))
  rw [sub_add_cancel,norm2C_ofReal2] at h1
  have h2 : norm2 ((1,-1):ℝ × ℝ) ≤ 2 := by rw [norm2,Real.sqrt_le_iff]; norm_num [normSq2]
  have h3 : Real.exp (-(7/2000:ℝ)*x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma full_bound {lam : ℝ} (deg : R22Degrees lam) (hx : 1000 ≤ x)
    (hv : norm2C (velocity x σ A N) ≤ 4)
    (hk : ‖scalar σ E N J‖ ≤ 8 * Real.exp ((703 + slack deg)*x)) :
    ‖scalar σ E N J‖ +
      (max 1 (Real.exp (2*x)) + (Real.exp (deg.c_disk*x)/2)^deg.n_deg) *
        norm2C (velocity x σ A N) ≤ bound deg x := by
  have hp : (Real.exp (deg.c_disk*x)/2)^deg.n_deg ≤
      Real.exp ((deg.n_deg:ℝ)*deg.c_disk*x) := by
    rw [mul_assoc,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (half_le_self (by positivity)) _
  rw [max_eq_right (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ 2*x)),bound,
    mul_comm (4:ℝ)]
  exact add_le_add hk (mul_le_mul (add_le_add le_rfl hp) hv (norm2C_nonneg _) (by positivity))

end Estimates

section Analytic

lemma velocity_diff {Ω : Set ℂ} {N : ℂ → ℂ × ℂ} (hN : DifferentiableOn ℂ N Ω)
    (x σ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    DifferentiableOn ℂ (fun z => velocity x σ A (N z)) Ω := by
  have h : DifferentiableOn ℂ (fun z => matAppComplex A (N z)) Ω := by
    refine DifferentiableOn.prodMk ?_ ?_
    · exact ((differentiableOn_const _).mul hN.fst).add ((differentiableOn_const _).mul hN.snd)
    · exact ((differentiableOn_const _).mul hN.fst).add ((differentiableOn_const _).mul hN.snd)
  exact h.const_smul ((Real.exp (-x) * σ : ℝ) : ℂ)

lemma scalar_diff {Ω : Set ℂ} {N J : ℂ → ℂ × ℂ} (hN : DifferentiableOn ℂ N Ω)
    (hJ : DifferentiableOn ℂ J Ω) (σ : ℝ) (E : ℝ × ℝ)
    (hden : ∀ z ∈ Ω, 0 < ‖dot2C (ofReal2 E) (N z)‖) :
    DifferentiableOn ℂ (fun z => scalar σ E (N z) (J z)) Ω := by
  have hd : DifferentiableOn ℂ (fun z => dot2C (ofReal2 E) (N z)) Ω :=
    ((differentiableOn_const _).mul hN.fst).add ((differentiableOn_const _).mul hN.snd)
  have hdet : DifferentiableOn ℂ (fun z => Step3.det2C (N z) (J z)) Ω :=
    (hN.fst.mul hJ.snd).sub (hN.snd.mul hJ.fst)
  exact ((differentiableOn_const (σ:ℂ)).mul hdet).div (hd.pow 2)
    (fun z hz => pow_ne_zero 2 (norm_pos_iff.mp (hden z hz)))

lemma velocity_real {N : ℂ × ℂ} (hN : realPair N) (x σ : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : realPair (velocity x σ A N) := by
  rw [velocity,← hN.coe,Step6.matAppComplex_ofReal2]
  simp only [realPair,ofReal2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← Complex.ofReal_mul,
    Complex.ofReal_im,and_self]

lemma scalar_real {N J : ℂ × ℂ} (hN : realPair N) (hJ : realPair J)
    (σ : ℝ) (E : ℝ × ℝ) : (scalar σ E N J).im = 0 := by
  rw [scalar,← hN.coe,← hJ.coe,Step3.det2C_ofReal2,dot2C_ofReal2,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_im]

/-- Uniform control on a single column disk. The last estimate also
controls all its moving samples. -/
theorem on_disk {lam : ℝ} (deg : R22Degrees lam) {x σ : ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {E : ℝ × ℝ} {N J : ℂ → ℂ × ℂ}
    (hx : 1000 ≤ x) (hσ : |σ| ≤ Real.exp (x/500)) (hs : |σ| ≤ Real.exp (slack deg * x))
    (hA : eucOpNorm A ≤ Real.exp (x/400)) (he : norm2 E = 1) (hE : σ • matApp A E = (1,-1))
    (hN : DifferentiableOn ℂ N (ball 0 (Real.exp (deg.c_disk*x))))
    (hrN : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) (Real.exp (deg.c_disk*x)) → realPair (N t))
    (hn : ∀ t ∈ ball (0:ℂ) (Real.exp (deg.c_disk*x)),
      norm2C ((Real.exp (-x) : ℂ) • N t - ofReal2 E) ≤ Real.exp (-(8/1000:ℝ)*x))
    (hJ : DifferentiableOn ℂ J (ball 0 (Real.exp (deg.c_col*x))))
    (hj : ∀ t ∈ ball (0:ℂ) (Real.exp (deg.c_col*x)), norm2C (J t) ≤ Real.exp (704*x))
    (hrJ : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) (Real.exp (deg.c_col*x)) → realPair (J t)) :
    let Ω := ball (0:ℂ) (Real.exp (deg.c_col*x))
    let R := Real.exp (deg.c_col*x) / 2
    let V := fun z => velocity x σ A (N z)
    let K := fun z => scalar σ E (N z) (J z)
    DifferentiableOn ℂ V Ω ∧ DifferentiableOn ℂ K Ω ∧
    (∀ t : ℝ, |t| ≤ R → realPair (V t)) ∧
    (∀ t : ℝ, |t| ≤ R → (K t).im = 0) ∧
    (∀ z ∈ closedBall (0:ℂ) R,
      ‖K z‖ + (max 1 (Real.exp (2*x)) + (Real.exp (deg.c_disk*x)/2)^deg.n_deg) *
        norm2C (V z) ≤ bound deg x) ∧
    (∀ z ∈ Ω, norm2C (V z - ofReal2 (1,-1)) ≤ 2 * Real.exp (-(7/2000:ℝ)*x)) := by
  intro Ω R V K
  have hsub : Ω ⊆ ball (0:ℂ) (Real.exp (deg.c_disk*x)) :=
    ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      deg.hccol_lt_c.le (by linarith)))
  have hr : closedBall (0:ℂ) R ⊆ Ω :=
    closedBall_subset_ball (half_lt_self (Real.exp_pos _))
  have hr' (t : ℝ) (ht : |t| ≤ R) : (t:ℂ) ∈ Ω := hr (by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]; exact ht)
  have hnormal := fun z (hz : z ∈ Ω) => normal_bounds hx he (hn z (hsub hz))
  have hv := fun z (hz : z ∈ Ω) => velocity_close hσ hA hE (hn z (hsub hz))
  refine ⟨velocity_diff (hN.mono hsub) x σ A,
    scalar_diff (hN.mono hsub) hJ σ E (fun z hz =>
      (half_pos (Real.exp_pos _)).trans_le (hnormal z hz).2),
    fun t ht => velocity_real (hrN t (hsub (hr' t ht))) _ _ _,
    fun t ht => scalar_real (hrN t (hsub (hr' t ht))) (hrJ t (hr' t ht)) _ _,
    ?_,hv⟩
  intro z hz
  obtain ⟨hn₁,hn₂⟩ := hnormal z (hr hz)
  exact full_bound deg hx (velocity_bound hx (hv z (hr hz)))
    (scalar_bound hs hn₁ hn₂ (hj z (hr hz)))

end Analytic

lemma sample_convergence {v : ℕ → ℂ × ℂ} {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hv : ∀ᶠ n in atTop, norm2C (v n - ofReal2 (1,-1)) ≤ 2 * Real.exp (-(7/2000:ℝ)*x n))
    {a b : ℕ → ℝ × ℝ} (ha : Tendsto a atTop (𝓝 (1,0))) (hb : Tendsto b atTop (𝓝 (0,1))) :
    Tendsto (fun n => rePair (v n) - (a n - b n)) atTop (𝓝 (0,0)) := by
  have hrate : Tendsto (fun n => 2 * Real.exp (-(7/2000:ℝ)*x n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hx.const_mul_atTop
        (by norm_num : (0:ℝ) < 7/2000))).const_mul 2
  have ht : Tendsto v atTop (𝓝 (ofReal2 (1,-1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hv.mono fun n hn => (Step2.norm_le_norm2C _).trans hn) hrate
  have hc : Continuous rePair :=
    (Complex.continuous_re.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd)
  have h := ((hc.tendsto _).comp ht).sub (ha.sub hb)
  change Tendsto _ atTop (𝓝 (0 : ℝ × ℝ))
  simpa [Function.comp_def,rePair,ofReal2,Prod.mk_sub_mk] using h

end ColumnBounds

open ColumnBounds

/-- One pair of analytic transverse functions for the entire column,
including every row sample in the finite array. -/
theorem build_grid_column
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {idx : ℕ} (hidx : idx < M_idx) (Q : AnchorArcData T deg M_idx ω idx false) (jet : ColumnJet Q) :
    ∃ U : GridColumnData Q,
      (∀ n s, U.V_col n s = ((Real.exp (-T.x_off n ω) * valleySigma T ω n : ℝ) : ℂ) •
        matAppComplex (valleyU T ω n)⁻¹ (Q.N_vec n s)) ∧
      (∀ n s, U.K_col n s = (valleySigma T ω n : ℂ) * Step3.det2C (Q.N_vec n s) (jet.J n s) /
        (Step5.dot2C (ofReal2 (valleyE0 T ω n)) (Q.N_vec n s)) ^ 2) ∧
      ∀ m, 1 ≤ m → m ≤ M_idx → Tendsto (fun n =>
        let s := T.s_move n m (idx+1) ω
        rePair (U.V_col n s) - (valleyV T ω n m (idx+1) - valleyW T ω n m (idx+1)))
        atTop (𝓝 (0, 0)) := by
  let V := fun n t => velocity (T.x_off n ω) (valleySigma T ω n)
    (valleyU T ω n)⁻¹ (Q.N_vec n t)
  let K := fun n t => scalar (valleySigma T ω n) (valleyE0 T ω n) (Q.N_vec n t) (jet.J n t)
  have hx := (goodOmega_x_off_top hω).1
  obtain ⟨hframe,hlim⟩ :=
    valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
  have hs := sigma_subexponential hks_pos hks_lim hω (slack_pos deg)
  have hr : ∀ᶠ n in atTop, (4:ℝ) < Real.exp (deg.c_col*T.x_off n ω) :=
    (Real.tendsto_exp_atTop.comp (hx.const_mul_atTop deg.hccol_pos)).eventually
      (eventually_gt_atTop _)
  have hall : ∀ᶠ n in atTop,
      let x := T.x_off n ω
      let Ω := ball (0:ℂ) (Real.exp (deg.c_col*x))
      let R := Real.exp (deg.c_col*x) / 2
      DifferentiableOn ℂ (V n) Ω ∧ DifferentiableOn ℂ (K n) Ω ∧
      (∀ t : ℝ, |t| ≤ R → realPair (V n t)) ∧
      (∀ t : ℝ, |t| ≤ R → (K n t).im = 0) ∧
      (∀ z ∈ closedBall (0:ℂ) R,
        ‖K n z‖ + (max 1 (Real.exp (2*x)) + (Real.exp (deg.c_disk*x)/2)^deg.n_deg) *
          norm2C (V n z) ≤ bound deg x) ∧
      (∀ m, 1 ≤ m → m ≤ M_idx →
        norm2C (V n (T.s_move n m (idx+1) ω) - ofReal2 (1,-1)) ≤
          2 * Real.exp (-(7/2000:ℝ)*x)) := by
    filter_upwards [Q.hmain_ev,jet.hmain,jet.hframe,hframe,hs,frame_identity hω,hr,
      hx.eventually (eventually_ge_atTop 1000)] with n hQ hj hf hv hs' he hr' hx'
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn,_,hsamp⟩ := hQ
    have h := on_disk deg hx' hv.2.1 hs' hv.2.2.2.2.1 he.1 he.2 hf.2.2.2.1
      (fun t ht => (hf.2.2.2.2.2.1 t ht).2.2.2.1)
      (fun t ht => (hn t ht).2.2.2.2.2.1) hj.1 hj.2.1 hj.2.2
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
    intro m hm hm'
    apply h.2.2.2.2.2
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact (hsamp m hm hm').1.trans_lt hr'
  let U : GridColumnData Q := {
    V_col := V
    K_col := K
    B_tr := fun n => bound deg (T.x_off n ω)
    hBtr_nn := fun _ => bound_nonneg _ _
    hBtr_zero := (bound_zero deg).comp hx
    hmain := hall.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  }
  refine ⟨U,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro m hm hm'
  have hmoves := hlim m hm' (idx+1) hidx
  exact sample_convergence (v := fun n => V n (T.s_move n m (idx+1) ω)) hx
    (hall.mono fun _ h => h.2.2.2.2.2 m hm hm') hmoves.1 hmoves.2.1

end

end SmallParameterStandardMap.R22.Step6
