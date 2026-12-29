module

public import SmallParameterStandardMap.Convergence.R20
public import SmallParameterStandardMap.Convergence.R22.Step5b_CurvedArrayTransverse
public import SmallParameterStandardMap.Convergence.R22.Step6a3b1a2_SparsePInterface
public import SmallParameterStandardMap.Convergence.R22.Step6a3b2b_SparseQMotion

@[expose] public section

/-!
# R22 Step 6a3e. The sparse comparison at the valley

For the 216 exact small moves, the P and Q vectors are nearly parallel to
the same unit vector. The determinant is analytic on the entire disk. The
quotient slopes only need nonzero projections at zero. This proves the
derivative limit in R21 (14) and the subsequent test using R20 (2).

For the allowed x ≤ 63 ℓ, use the closed disk of radius exp (-1.011 ℓ)
inside the open disk of radius exp (-1.01 ℓ). The product in R20 gains
216 × 0.5885 ℓ, exceeding the possible loss of (126 + 1.011) ℓ.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Classical

noncomputable section

namespace SparseTest

variable {x l K : ℝ} {τ : Fin 216 → ℂ} {e v : ℝ × ℝ} {P Q : ℂ → ℂ × ℂ}

private lemma ratio_bound (hl : 2000 ≤ l) {z : ℂ} (hz : ‖z‖ ≤ exp (-1.6*l)) :
    ‖z‖ ≤ exp (-1.011*l) / 2 ∧
    ‖z‖ / (exp (-1.011*l) - ‖z‖) ≤ exp (-0.5885*l) := by
  have h2 : 2 ≤ exp (0.0005*l) := by linarith only [hl,Real.add_one_le_exp (0.0005*l)]
  have h : 2 * (‖z‖ / exp (-1.011*l)) ≤ exp (-0.5885*l) := by
    calc
      _ ≤ exp (0.0005*l) * (exp (-1.6*l) / exp (-1.011*l)) := by gcongr
      _ = _ := by rw [← exp_sub,← exp_add]; congr 1; ring
  have h' := h.trans (Real.exp_le_one_iff.mpr (by linarith))
  rw [← mul_div_assoc,div_le_iff₀ (exp_pos _),one_mul] at h'
  refine ⟨by linarith,?_⟩
  calc
    _ ≤ ‖z‖ / (exp (-1.011*l) / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)
    _ = 2 * (‖z‖ / exp (-1.011*l)) := by ring
    _ ≤ _ := h

/-- Quantitative application of R20. Keeping the exponential decay explicit
lets us apply it directly on the eventual set of good arrays. -/
lemma derivative_bound {f : ℂ → ℂ} (hl : 2000 ≤ l) (hx : x ≤ 63*l) (hK : 0 ≤ K)
    (hd : DifferentiableOn ℂ f (ball 0 (exp (-1.01*l)))) (h0 : f 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) (exp (-1.01*l)), ‖f z‖ ≤ K * exp (2*x))
    (hτ : ∀ i, 0 < ‖τ i‖ ∧ ‖τ i‖ ≤ exp (-1.6*l))
    (hsep : ∀ i j : Fin 216, i.val + 1 = j.val → ‖τ j‖ ≤ 1/2 * ‖τ i‖)
    (ht : ∀ i, ‖f (τ i)‖ ≤ K * exp (-0.005*l) * ‖τ i‖) :
    ‖deriv f 0‖ ≤ (216*K*((1-1/2)⁻¹)^(216-1 : ℕ) + K) * exp (-0.005*l) := by
  let ρ := exp (-1.011*l)
  have hs : closedBall (0 : ℂ) ρ ⊆ ball 0 (exp (-1.01*l)) :=
    closedBall_subset_ball (exp_lt_exp.mpr (by linarith))
  have hp := fun i => ratio_bound hl (hτ i).2
  refine (norm_deriv_zero_sparse_test_le isOpen_ball (exp_pos _) (mul_nonneg hK (exp_pos _).le)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hs hd h0 (fun w hw => hb w (hs hw)) τ
    (fun i => (hτ i).1) (fun i => (hp i).1) hsep).trans ?_
  rw [add_mul]
  apply add_le_add
  · have hsum : (∑ i, ‖f (τ i) / τ i‖) ≤ 216 * (K * exp (-0.005*l)) := by
      have hm : ∀ i, ‖f (τ i) / τ i‖ ≤ K * exp (-0.005*l) :=
        fun i => by rw [norm_div]; exact (div_le_iff₀ (hτ i).1).mpr (ht i)
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := univ) (fun i _ => hm i)
    rw [mul_right_comm (216*K),mul_assoc 216 K]
    exact mul_le_mul_of_nonneg_right hsum (by positivity)
  · have hprod : (∏ i, ‖τ i‖ / (ρ - ‖τ i‖)) ≤ exp (-0.5885*l) ^ (216:ℕ) := by
      have hnn : ∀ i, 0 ≤ ‖τ i‖ / (ρ - ‖τ i‖) := by
        intro i
        exact div_nonneg (norm_nonneg _) (by unfold ρ; linarith [(hp i).1,(hτ i).1])
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := univ) (fun i _ => hnn i) (fun i _ => (hp i).2)
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    rw [mul_div_assoc,mul_assoc,← exp_sub,← exp_nat_mul,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hK
    push_cast; linarith

private lemma unit_sq (he : norm2 e = 1) : e.1 ^ 2 + e.2 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) he
  rwa [norm2,Real.sq_sqrt (normSq2_nonneg _),one_pow] at h

/-- A complex determinant resolved along a real unit direction. -/
lemma cross (he : norm2 e = 1) (u w : ℂ × ℂ) :
    Step3.det2C u w = Step3.det2C (ofReal2 e) w * dot2C (ofReal2 e) u -
      Step3.det2C (ofReal2 e) u * dot2C (ofReal2 e) w := by
  have h : (e.1 : ℂ) ^ 2 + (e.2 : ℂ) ^ 2 = 1 := by exact_mod_cast unit_sq he
  unfold Step3.det2C dot2C ofReal2
  dsimp only
  linear_combination -(u.1 * w.2 - u.2 * w.1) * h

/-- R21 (14). Only projective accuracy of the two transported lines is required. -/
lemma det_bound {u w : ℂ × ℂ} {a M : ℝ} (he : norm2 e = 1)
    (hu : norm2C u ≤ M) (hw : norm2C w ≤ M)
    (hu' : ‖Step3.det2C u (ofReal2 e)‖ ≤ a) (hw' : ‖Step3.det2C w (ofReal2 e)‖ ≤ a) :
    ‖Step3.det2C u w‖ ≤ 2 * M * a := by
  have hn := (norm_nonneg _).trans hu'
  have h {b : ℂ × ℂ} (hb : norm2C b ≤ M) : ‖dot2C (ofReal2 e) b‖ ≤ M := by
    apply (norm_dot2C_le _ _).trans
    rw [norm2C_ofReal2,he,one_mul]; exact hb
  rw [cross he,Step3.det2C_swap (ofReal2 e) w,Step3.det2C_swap (ofReal2 e) u]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,norm_neg]
  exact (add_le_add (mul_le_mul hw' (h hu) (norm_nonneg _) hn)
    (mul_le_mul hu' (h hw) (norm_nonneg _) hn)).trans_eq (by ring)

/-- Lower bound for the two center projections, using the positive factors at the valley. -/
lemma projection_bound {B y : ℝ} (he : norm2 e = 1) (hv : norm2 v = 1)
    (hclose : norm2 (v-e) ≤ 1) (hy : -B ≤ y) :
    exp (-B) / 2 ≤ ‖dot2C (ofReal2 e) ((exp y : ℂ) • ofReal2 v)‖ := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hclose 2
  rw [Real.sq_sqrt (normSq2_nonneg _)] at hsq
  have hdot : 1/2 ≤ dot2 e v := by
    simp only [normSq2,Prod.fst_sub,Prod.snd_sub] at hsq
    unfold dot2; linarith [unit_sq he,unit_sq hv]
  rw [show dot2C (ofReal2 e) ((exp y : ℂ) • ofReal2 v) =
    (exp y : ℂ) * dot2C (ofReal2 e) (ofReal2 v) by simp [dot2C]; ring,
    dot2C_ofReal2,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_eq_abs,div_eq_mul_one_div]
  exact mul_le_mul (exp_le_exp.mpr hy) (hdot.trans (le_abs_self _)) (by norm_num) (exp_pos _).le

def test (x : ℝ) (P Q : ℂ → ℂ × ℂ) (z : ℂ) : ℂ :=
  (exp (2*x) : ℂ) * Step3.det2C (Q z) (P z)

lemma test_diff {s : Set ℂ} (hp : DifferentiableOn ℂ P s) (hq : DifferentiableOn ℂ Q s) :
    DifferentiableOn ℂ (test x P Q) s := by
  unfold test Step3.det2C
  fun_prop

lemma ratio_diff (hp : DifferentiableAt ℂ P 0)
    (hproj : dot2C (ofReal2 e) (P 0) ≠ 0) :
    DifferentiableAt ℂ (fun z => F_C_ratio e (P z)) 0 := by
  unfold F_C_ratio Step3.det2C
  apply DifferentiableAt.div
  · fun_prop
  · fun_prop
  · exact hproj

/-- The moving projections occur only in a neighborhood of zero. The numerator
vanishes there, so its derivative is divided by the two center projections. -/
lemma ratio_deriv (he : norm2 e = 1) (hp : DifferentiableAt ℂ P 0) (hq : DifferentiableAt ℂ Q 0)
    (hP : dot2C (ofReal2 e) (P 0) ≠ 0) (hQ : dot2C (ofReal2 e) (Q 0) ≠ 0)
    (h0 : test x P Q 0 = 0) :
    deriv (fun z => (exp (2*x) : ℂ) * (F_C_ratio e (P z) - F_C_ratio e (Q z))) 0 =
      deriv (test x P Q) 0 / (dot2C (ofReal2 e) (Q 0) * dot2C (ofReal2 e) (P 0)) := by
  let a := fun z => dot2C (ofReal2 e) (P z)
  let b := fun z => dot2C (ofReal2 e) (Q z)
  have ha : DifferentiableAt ℂ a 0 := by unfold a dot2C; fun_prop
  have hb : DifferentiableAt ℂ b 0 := by unfold b dot2C; fun_prop
  have hd : DifferentiableAt ℂ (test x P Q) 0 := by unfold test Step3.det2C; fun_prop
  have hd' : DifferentiableAt ℂ (fun z => b z * a z) 0 := hb.mul ha
  have hn : b 0 * a 0 ≠ 0 := mul_ne_zero hQ hP
  have hev : (fun z => (exp (2*x) : ℂ) * (F_C_ratio e (P z) - F_C_ratio e (Q z))) =ᶠ[𝓝 0]
      fun z => test x P Q z / (b z * a z) := by
    filter_upwards [ha.continuousAt.eventually_ne hP,hb.continuousAt.eventually_ne hQ] with z h₁ h₂
    change _ * (Step3.det2C _ (P z) / a z - Step3.det2C _ (Q z) / b z) = _
    rw [div_sub_div _ _ h₁ h₂,mul_comm (a z),test,cross he (Q z) (P z),mul_div_assoc]
    simp only [a,b,mul_comm]
  rw [hev.deriv_eq,deriv_fun_div hd hd' hn,h0,zero_mul,sub_zero]
  change _ = _ / (b 0 * a 0)
  field_simp

end SparseTest

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx n r c : ℕ} {ω : T.Ω}

/-- Common input supplied by either exterior transport. Both use the same tiny
P-orbit's marked vector at the valley, even for the Q-side transport. -/
structure SparseLineAt
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) (isP : Bool) (K : ℝ) (L : ℂ → ℂ × ℂ) : Prop where
  diff : DifferentiableOn ℂ L (ball 0 (exp (-1.01*(T.b_edge n ω - T.x_off n ω))))
  bound : ∀ z ∈ ball (0 : ℂ) (exp (-1.01*(T.b_edge n ω - T.x_off n ω))), norm2C (L z) ≤ K
  zero : L 0 = (exp (-T.x_off n ω - T.mainH n r c ω (mainExterior T ω isP r c n)) : ℂ) •
    ofReal2 (T.mainVec n r c ω 0)
  tiny : ∀ i : Fin 216, let τ := T.tinyParam n r c i ω
    ‖Step3.det2C (L τ) (ofReal2 (T.tinyVecP n r c i ω 0))‖ ≤
      exp (-2*T.x_off n ω - 0.005*(T.b_edge n ω - T.x_off n ω)) * |τ|

lemma SparsePAt.sparseLineAt {deg : R22Degrees T.lam} {idx K : ℕ}
    {anc : AnchorArcData T deg M_idx ω idx true} {extZ : AnchorExtZData T deg M_idx ω idx true anc K}
    {em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c}
    {hω : GoodTwoPeakOmega T D_exc M_idx ω} {R M : ℝ} {Z L : ℂ → ℂ × ℂ}
    (h : SparsePAt hω em n R M Z L) (hR : exp (-1.01*(T.b_edge n ω - T.x_off n ω)) ≤ R) :
    SparseLineAt T ω n (idx+1) c true M L := by
  refine ⟨h.diff.mono (ball_subset_ball hR),fun z hz => h.bound z (ball_subset_ball hR hz),?_,h.tiny⟩
  rw [h.zero,jetHeight,neg_add_rev,sub_eq_add_neg]
  rfl

namespace SparseTest

/-- The scale and spacing information used by the interpolation bound. -/
structure Samples (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) (B : ℝ) : Prop where
  large : 2000 ≤ T.b_edge n ω - T.x_off n ω
  scale : T.x_off n ω ≤ 63 * (T.b_edge n ω - T.x_off n ω)
  unit₀ : norm2 (valleyE0 T ω n) = 1
  unit : norm2 (T.mainVec n r c ω 0) = 1
  close : norm2 (T.mainVec n r c ω 0 - valleyE0 T ω n) ≤ 1
  heights : ∀ isP, -B ≤ -T.x_off n ω - T.mainH n r c ω (mainExterior T ω isP r c n)
  tiny_unit : ∀ i, norm2 (T.tinyVecP n r c i ω 0) = 1
  size : ∀ i, 0 < |T.tinyParam n r c i ω| ∧
    |T.tinyParam n r c i ω| ≤ exp (-1.6*(T.b_edge n ω - T.x_off n ω))
  sep : ∀ i j : Fin 216, i.val + 1 = j.val →
    |T.tinyParam n r c j ω| ≤ 1/2 * |T.tinyParam n r c i ω|

lemma samples (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    ∃ B, ∀ᶠ n in atTop, Samples T ω n r c B := by
  obtain ⟨B,_,n₀,_,_,hlaw⟩ := hω.array_laws
  have hclose : Tendsto (fun n => B * exp (-Real.sqrt (T.D_band n ω))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp hω.D_top)).const_mul B
  have hsteps := (hω.moves r hr c hc).2.2.2.2
  have hsep := Filter.eventually_all.mpr fun i => (hsteps i).eventually (eventually_ge_atTop 2)
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop n₀,(goodOmega_x_off_top hω).2.eventually (eventually_ge_atTop 2000),
    hclose.eventually (gt_mem_nhds zero_lt_one),hsep] with n hn hl he hgap
  have hL := hlaw n hn
  have h00 := (hL.cell 0 (Nat.zero_le _) 0 (Nat.zero_le _)).consistent
  have hcell := hL.cell r hr c hc
  have ho := hcell.consistent
  have hdir := hcell.vector_close
  have hP := hcell.outerP_height
  have hQ := hcell.outerQ_height
  have htiny := hcell.tiny
  have ht : ∀ i, 0 < |T.tinyParam n r c i ω| :=
    fun i => (exp_pos _).trans_le (htiny i).param_lower
  refine ⟨hl,?_,(h00.2 0).2.2.2.2.1,(ho.2 0).2.2.2.2.1,hdir.trans he.le,?_,
    fun i => ((htiny i).consistent.2 0).2.2.2.2.1,fun i => ⟨ht i,(htiny i).param_upper⟩,?_⟩
  · linarith only [hL.edge_upper,hL.width.trans (min_le_right _ _)]
  · intro isP
    cases isP <;> simp only [mainExterior,Bool.false_eq_true,↓reduceIte] <;>
      linarith only [(abs_le.mp hP).2,(abs_le.mp hQ).2]
  · intro i j hij
    let k : Fin 215 := ⟨i.val,by omega⟩
    have h := hgap k
    rw [show (⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ : Fin 216) = j from Fin.ext hij] at h
    have h' : 2 ≤ |T.tinyParam n r c i ω| / |T.tinyParam n r c j ω| := h
    linarith only [(le_div_iff₀ (ht j)).mp h']

variable {KP KQ B : ℝ} {P Q : ℂ → ℂ × ℂ}

lemma Samples.projection (s : Samples T ω n r c B) {b : Bool} {K : ℝ} {L : ℂ → ℂ × ℂ}
    (h : SparseLineAt T ω n r c b K L) :
    exp (-B) / 2 ≤ ‖dot2C (ofReal2 (valleyE0 T ω n)) (L 0)‖ := by
  rw [h.zero]
  exact projection_bound s.unit₀ s.unit s.close (s.heights b)

lemma Samples.ratio (s : Samples T ω n r c B) {b : Bool} {K : ℝ} {L : ℂ → ℂ × ℂ}
    (h : SparseLineAt T ω n r c b K L) :
    dot2C (ofReal2 (valleyE0 T ω n)) (L 0) ≠ 0 ∧
    DifferentiableAt ℂ (fun z => F_C_ratio (valleyE0 T ω n) (L z)) 0 := by
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (s.projection h))
  exact ⟨hn,ratio_diff (h.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (exp_pos _)))) hn⟩

lemma test_zero (hp : SparseLineAt T ω n r c true KP P) (hq : SparseLineAt T ω n r c false KQ Q) :
    test (T.x_off n ω) P Q 0 = 0 := by
  rw [test,hp.zero,hq.zero,Step3.det2C_smul_left,Step3.det2C_smul_right,Step3.det2C_self]
  simp only [mul_zero]

/-- Both the uniform test bound and the sample bound can use M² as prefactor. -/
lemma Samples.test_bound (s : Samples T ω n r c B)
    (hp : SparseLineAt T ω n r c true KP P) (hq : SparseLineAt T ω n r c false KQ Q)
    {M : ℝ} (h2 : 2 ≤ M) (hP : KP ≤ M) (hQ : KQ ≤ M) :
    ‖deriv (test (T.x_off n ω) P Q) 0‖ ≤
      (216*M^2*((1-1/2)⁻¹)^(216-1 : ℕ) + M^2) * exp (-0.005*(T.b_edge n ω - T.x_off n ω)) := by
  let x := T.x_off n ω
  let l := T.b_edge n ω - x
  let τ := fun i => T.tinyParam n r c i ω
  refine derivative_bound (τ := fun i => (τ i : ℂ)) s.large s.scale (sq_nonneg M)
    (test_diff hp.diff hq.diff) (test_zero hp hq) ?_ ?_ ?_ ?_
  · intro z hz
    rw [test,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,mul_comm (M^2),sq]
    exact mul_le_mul_of_nonneg_left ((Step3.norm_det2C_le _ _).trans
      (mul_le_mul ((hq.bound _ hz).trans hQ) ((hp.bound _ hz).trans hP) (norm2C_nonneg _) (by linarith)))
      (exp_pos _).le
  · intro i; rw [Complex.norm_real,Real.norm_eq_abs]; exact s.size i
  · intro i j hij
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact s.sep i j hij
  · intro i
    have hmem : (τ i : ℂ) ∈ ball (0:ℂ) (exp (-1.01*l)) := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
      have hl : 2000 ≤ l := s.large
      exact (s.size i).2.trans_lt (exp_lt_exp.mpr (by change -1.6*l < _; linarith))
    have hd := det_bound (s.tiny_unit i) ((hq.bound _ hmem).trans hQ) ((hp.bound _ hmem).trans hP)
      (hq.tiny i) (hp.tiny i)
    rw [test,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans ?_
    calc
      _ = (2*M) * (exp (2*x) * exp (-2*x - 0.005*l)) * |τ i| := by unfold x l τ; ring
      _ = (2*M) * exp (-0.005*l) * |τ i| := by
        rw [← exp_add,show 2*x + (-2*x - 0.005*l) = -0.005*l by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le)
        (abs_nonneg _)

lemma Samples.quotient_bound (s : Samples T ω n r c B)
    (hp : SparseLineAt T ω n r c true KP P) (hq : SparseLineAt T ω n r c false KQ Q)
    {M : ℝ} (h2 : 2 ≤ M) (hP : KP ≤ M) (hQ : KQ ≤ M) :
    ‖deriv (fun z => (exp (2*T.x_off n ω) : ℂ) *
      (F_C_ratio (valleyE0 T ω n) (P z) - F_C_ratio (valleyE0 T ω n) (Q z))) 0‖ ≤
    (216*M^2*((1-1/2)⁻¹)^(216-1 : ℕ) + M^2) * exp (-0.005*(T.b_edge n ω - T.x_off n ω)) /
      (exp (-B)/2)^2 := by
  have hh := isOpen_ball.mem_nhds
    (mem_ball_self (x := (0:ℂ)) (exp_pos (-1.01*(T.b_edge n ω - T.x_off n ω))))
  rw [ratio_deriv s.unit₀ (hp.diff.differentiableAt hh) (hq.diff.differentiableAt hh)
    (s.ratio hp).1 (s.ratio hq).1 (test_zero hp hq),norm_div,norm_mul,sq (exp (-B)/2)]
  have hb := s.test_bound hp hq h2 hP hQ
  exact div_le_div₀ ((norm_nonneg _).trans hb) hb (by positivity)
    (mul_le_mul (s.projection hq) (s.projection hp) (by positivity) (norm_nonneg _))

end SparseTest

/-- The sparse derivative condition of R20 (2) for the area-scaled quotient
difference. The two projections are nonzero eventually at the center. -/
theorem sparse_test (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hr : r ≤ M_idx) (hc : c ≤ M_idx)
    {KP KQ : ℝ} {LP LQ : ℕ → ℂ → ℂ × ℂ}
    (hP : ∀ᶠ n in atTop, SparseLineAt T ω n r c true KP (LP n))
    (hQ : ∀ᶠ n in atTop, SparseLineAt T ω n r c false KQ (LQ n)) :
    Tendsto (fun n => deriv (fun z => (exp (2*T.x_off n ω) : ℂ) *
      (F_C_ratio (valleyE0 T ω n) (LP n z) - F_C_ratio (valleyE0 T ω n) (LQ n z))) 0)
      atTop (𝓝 0) ∧
    ∀ᶠ n in atTop,
      dot2C (ofReal2 (valleyE0 T ω n)) (LP n 0) ≠ 0 ∧
      dot2C (ofReal2 (valleyE0 T ω n)) (LQ n 0) ≠ 0 ∧
      DifferentiableAt ℂ (fun z => F_C_ratio (valleyE0 T ω n) (LP n z)) 0 ∧
      DifferentiableAt ℂ (fun z => F_C_ratio (valleyE0 T ω n) (LQ n z)) 0 := by
  obtain ⟨B,hs⟩ := SparseTest.samples hω hr hc
  constructor
  · let M := max 2 (max KP KQ)
    have h2 : 2 ≤ M := le_max_left _ _
    have hm : max KP KQ ≤ M := le_max_right _ _
    have htop := (goodOmega_x_off_top hω).2
    have ht := Real.tendsto_exp_atBot.comp (htop.const_mul_atTop_of_neg (by norm_num : (-0.005:ℝ) < 0))
    have hu := (ht.const_mul (216*M^2*((1-1/2)⁻¹)^(216-1 : ℕ) + M^2)).div_const ((exp (-B)/2)^2)
    rw [mul_zero,zero_div] at hu
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [hs,hP,hQ] with n s hp hq
    exact s.quotient_bound hp hq h2 ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)
  · filter_upwards [hs,hP,hQ] with n s hp hq
    exact ⟨(s.ratio hp).1,(s.ratio hq).1,(s.ratio hp).2,(s.ratio hq).2⟩

lemma SparseQMotionAt.sparseLineAt {hω : GoodTwoPeakOmega T D_exc M_idx ω}
    {Z : ℂ → ℂ × ℂ} {K : ℝ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ}
    (h : SparseQMotionAt hω n r c Z K Φ) :
    SparseLineAt T ω n r c false K (sparseLQ hω n r c Φ Z) :=
  ⟨h.diff,h.bound,h.zero,h.tiny⟩

/-- Direct form for a fixed-radius row motion and the associated Q motion. -/
theorem sparse_test_of_motions {deg : R22Degrees T.lam} {idx K : ℕ}
    {anc : AnchorArcData T deg M_idx ω idx true} {extZ : AnchorExtZData T deg M_idx ω idx true anc K}
    {em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx) (hc : c ≤ M_idx)
    {R M KQ : ℝ} {Z LP : ℕ → ℂ → ℂ × ℂ} {Φ : ℕ → ℤ → ℂ × ℂ → ℂ × ℂ}
    (hR : 0 < R)
    (hP : ∀ᶠ n in atTop, SparsePAt hω em n R M (Z n) (LP n))
    (hQ : ∀ᶠ n in atTop, SparseQMotionAt hω n (idx+1) c (Z n) KQ (Φ n)) :
    let LQ := fun n => sparseLQ hω n (idx+1) c (Φ n) (Z n)
    Tendsto (fun n => deriv (fun z => (exp (2*T.x_off n ω) : ℂ) *
      (F_C_ratio (valleyE0 T ω n) (LP n z) - F_C_ratio (valleyE0 T ω n) (LQ n z))) 0)
      atTop (𝓝 0) ∧
    ∀ᶠ n in atTop,
      dot2C (ofReal2 (valleyE0 T ω n)) (LP n 0) ≠ 0 ∧
      dot2C (ofReal2 (valleyE0 T ω n)) (LQ n 0) ≠ 0 ∧
      DifferentiableAt ℂ (fun z => F_C_ratio (valleyE0 T ω n) (LP n z)) 0 ∧
      DifferentiableAt ℂ (fun z => F_C_ratio (valleyE0 T ω n) (LQ n z)) 0 := by
  intro LQ
  refine sparse_test hω hi hc (KP := M) (KQ := KQ) ?_ (hQ.mono fun _ h => h.sparseLineAt)
  have ht := Real.tendsto_exp_atBot.comp ((goodOmega_x_off_top hω).2.const_mul_atTop_of_neg
    (by norm_num : (-1.01:ℝ) < 0))
  filter_upwards [hP,ht.eventually (gt_mem_nhds hR)] with n h h₀
  exact h.sparseLineAt h₀.le

end

end SmallParameterStandardMap.R22.Step6
