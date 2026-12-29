module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1a_SparsePDefs

@[expose] public section

/-!
# R22 Step 6a3b1b1. Exact matching on a deep portion of either arm

On a block disk the source of each step already lies in the analytic germ.
Its image is bounded by the derivative estimate on that germ. Applying
Schwarz's lemma to the two endpoint curves puts both in the smaller disk
for backward comparison. This argument works for any deep-arm witness.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}

variable {k M₀ C₁ : ℝ} {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ} {e e' : ℤ → ℝ × ℝ}

private lemma sparse_step_bound (hc : IsConsistentSectionOrbit F k orb h e)
    {i : ℤ} {ζ : ℂ × ℂ} (hζ : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2) :
    norm2C (centeredSectionLiftStep F k (orb i) ζ) ≤ 2 := by
  let B := (F.sec k).stepBound (orb i)
  let U := {z : ℂ × ℂ | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < B⁻¹ ^ 2}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨hB,_,_,g,_,hd,_,he,h0,_,_,_,hb,_⟩ := (hc.2 i).2.2.2.2.2.2
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_two hB
  have hζ' : norm2C ζ < B⁻¹ := (Real.sqrt_lt' (inv_pos.mpr hB')).mpr hζ
  let f := fun t : ℂ => g (t • ζ)
  have hf (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) 1) :
      DifferentiableAt ℂ f t ∧ ‖deriv f t‖ ≤ 1 := by
    have hm : t • ζ ∈ U := by
      apply (Real.sqrt_lt' (inv_pos.mpr hB')).mp
      change norm2C (t • ζ) < B⁻¹
      rw [norm2C_smul]
      exact (mul_le_of_le_one_left (norm2C_nonneg _) (mem_closedBall_zero_iff.mp ht)).trans_lt hζ'
    have hlin : HasDerivAt (fun z : ℂ => z • ζ) ζ t := by
      simpa using (hasDerivAt_id' t).smul_const ζ
    have hdf : HasDerivAt f (fderiv ℂ g (t • ζ) ζ) t :=
      (hd.differentiableAt (ho.mem_nhds hm)).hasFDerivAt.comp_hasDerivAt t hlin
    refine ⟨hdf.differentiableAt,?_⟩
    rw [hdf.deriv]
    exact ((ContinuousLinearMap.le_of_opNorm_le _ (hb _ hm).1 _).trans
      (mul_le_mul_of_nonneg_left ((Step2.norm_le_norm2C ζ).trans hζ'.le) hB'.le)).trans_eq
        (mul_inv_cancel₀ hB'.ne')
  have hmv := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hf t ht).1) (fun t ht => (hf t ht).2)
    (mem_closedBall_self (by norm_num)) (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp)
  have hn : ‖g ζ‖ ≤ 1 := by
    have h0' : g 0 = 0 := h0
    simpa [f,h0'] using hmv
  rw [show centeredSectionLiftStep F k (orb i) ζ = g ζ from (he _ hζ).symm]
  exact (Step2.norm2C_le_sqrt2_norm _).trans ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hn).trans
    (by nlinarith [Real.sq_sqrt zero_le_two,Real.sqrt_nonneg 2]))

/-- The step polynomial on a block, measured at the larger scale needed by the inner arm. -/
def sparseBlockBound (B m : ℝ) :=
  6 * B * (2 + (6 * B * (2 * m + 2 * (6 * B))) ^ (5 / 4 : ℝ)) ^ (6 * B)

private lemma sparse_block_step_le {B m x H d b : ℝ}
    (hB : 1 ≤ B) (hd : 0 ≤ d)
    (hend : d ^ (4 / 5 : ℝ) / B - B ≤ x + H) (hsh : x + H ≤ 12 * m + B)
    (hb : b ≤ B * (2 + d) ^ B) : b ≤ sparseBlockBound B m := by
  have hBp : 0 < B := by linarith
  have h1 : d ^ (4 / 5 : ℝ) ≤ 6 * B * (2 * m + 2 * (6 * B)) := by
    have h := (div_le_iff₀ hBp).mp (show d ^ (4 / 5 : ℝ) / B ≤ 12 * m + 2 * B by linarith)
    nlinarith only [h,sq_nonneg B]
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hd _) h1 (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [← Real.rpow_mul hd,show (4/5 : ℝ)*(5/4)=1 by norm_num,Real.rpow_one] at h2
  refine hb.trans (mul_le_mul (by linarith : B ≤ 6 * B) ?_
    (Real.rpow_nonneg (by linarith) _) (by linarith))
  exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2 + d by linarith)
    (show B ≤ 6 * B by linarith)).trans
      (Real.rpow_le_rpow (by linarith) (add_le_add_right h2 2) (by linarith))

private lemma sparse_step_small (hc : IsConsistentSectionOrbit F k orb h e)
    {i : ℤ} {R R' : ℝ} (hR : 0 < R) (hR' : R < R')
    (hRB : 160 * ((F.sec k).stepBound (orb i)) ^ 2 < R)
    {u v : ℂ → ℂ × ℂ}
    (hu : DifferentiableOn ℂ u (ball 0 R')) (hu0 : u 0 = (0,0))
    (hv : DifferentiableOn ℂ v (ball 0 R')) (hv0 : v 0 = (0,0))
    (hs : ∀ w ∈ ball (0 : ℂ) R',
      ‖(u w).1‖ ^ 2 + ‖(u w).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
      v w = centeredSectionLiftStep F k (orb i) (u w))
    {t : ℂ} (ht : ‖t‖ ≤ 4) :
    norm2C (u t) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
    norm2C (v t) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
    v t = centeredSectionLiftStep F k (orb i) (u t) := by
  let B := (F.sec k).stepBound (orb i)
  have hB : 2 ≤ B := (hc.2 i).2.2.2.2.2.2.1
  have hBp : 0 < B := by linarith
  change 160 * B ^ 2 < R at hRB
  have htR : t ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr (by nlinarith)
  have hsch {f : ℂ → ℂ × ℂ} (hd : DifferentiableOn ℂ f (ball 0 R')) (h0 : f 0 = (0,0))
      (hb : ∀ w ∈ closedBall (0 : ℂ) R, norm2C (f w) ≤ 2) :
      norm2C (f t) < (2 * B ^ 2)⁻¹ := by
    refine (norm2C_le_schwarz_of_ball hR hR' zero_le_two hd h0 hb t htR).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * 2 / R)).trans_lt ?_
    rw [div_mul_eq_mul_div,inv_eq_one_div,div_lt_div_iff₀ hR (by positivity)]
    nlinarith only [hRB,sq_nonneg B]
  refine ⟨hsch hu hu0 ?_,hsch hv hv0 ?_,(hs t (closedBall_subset_ball hR' htR)).2⟩
  · intro w hw
    have hlt : norm2C (u w) < B⁻¹ :=
      (Real.sqrt_lt' (inv_pos.mpr hBp)).mpr (hs w (closedBall_subset_ball hR' hw)).1
    exact hlt.le.trans ((inv_le_one_of_one_le₀ (by linarith : 1 ≤ B)).trans (by norm_num))
  · intro w hw
    obtain ⟨hm,he⟩ := hs w (closedBall_subset_ball hR' hw)
    rw [he]
    exact sparse_step_bound hc hm

/-- One threshold for the inner normalisation and for the outer segment down to `a`. -/
def SparseDeepThreshold (B lam x : ℝ) : Prop :=
  1000 * (B + 1) ≤ x ∧ ∀ m : ℝ, x / 200 ≤ m →
    5 ≤ Real.exp (2 * ((2 - lam) / 1000) * m) ∧
    160 * (sparseBlockBound B m) ^ 2 < Real.exp (4 * ((2 - lam) / 1000) * m)

lemma eventually_sparseDeepThreshold {B lam : ℝ} (hB : 1 ≤ B) (hl : 1 ≤ lam) (hl' : lam < 2) :
    ∀ᶠ x : ℝ in atTop, SparseDeepThreshold B lam x := by
  have hb : 1 ≤ 6 * B := by linarith
  filter_upwards [(row_col_thresholds (C_adj_out := 1) (C_adj_in := 1)
    (R_mv := 5) 0 hl hl' hb zero_le_one zero_le_one (by norm_num)).2] with x hx
  refine ⟨by linarith only [hx.1,hB],fun m hm => ?_⟩
  have hp := hx.2.2.2.2.2.1 m hm
  exact ⟨hp.1,by rw [show (160 : ℝ) = 32 * 5 by norm_num]; exact hp.2.1⟩

set_option maxHeartbeats 900000 in
/-- Matching an exact peak displacement on any segment that stays deep. The step
derivatives match on the whole segment, in the forward time convention. -/
lemma sparse_deep_match {x shift lam B Ct Ca M : ℝ} {oP oQ J a : ℤ}
    {goNeg : Bool} {L splitIdx : ℕ} {v : ℝ × ℝ} {d : ℝ}
    (R : LiftRules F k M₀ C₁)
    (hc : IsConsistentSectionOrbit F k orb h e)
    (hc' : IsConsistentSectionOrbit F k orb' h' e')
    (hl₁ : 1 ≤ lam) (hl : lam < 2) (hB : 1 ≤ B) (hth : SparseDeepThreshold B lam x)
    (hsb : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      B * (2 + min ((t-oP).natAbs : ℝ) ((t-oQ).natAbs : ℝ)) ^ B)
    (hend : ∀ t : ℤ, min oP oQ ≤ t → t ≤ max oP oQ →
      min ((t-oP).natAbs : ℝ) ((t-oQ).natAbs : ℝ) ^ (4/5 : ℝ) / B - B ≤ x + h t)
    (hshape : ∀ t : ℤ, min (min 0 J) oP ≤ t → t ≤ max (max 0 J) oP →
      ∀ s : ℤ, min J t ≤ s → s ≤ max J t → x + h t ≤ lam * (x + h s) + B)
    (hsub : min oP oQ ≤ min J a ∧ max J a ≤ max oP oQ ∧
      min (min 0 J) oP ≤ min J a ∧ max J a ≤ max (max 0 J) oP)
    (out : DeepArmMotionOutput F k orb (fun t => h t + shift) J goNeg
      L splitIdx v d ((2-lam)/1000) Ct Ca M)
    (s : Fin (out.numBlocks + 1))
    (ha : (if goNeg then J - (out.idx s : ℤ) else J + (out.idx s : ℤ)) = a)
    (hm : x / 200 ≤ h a + shift) (hshift : x - shift ≤ 5 * (h a + shift))
    {t : ℝ} (ht : |t| < 4)
    (hi : LiftMatch F k (orb J) (orb' J) (out.u_arm J t) 0) :
    LiftMatch F k (orb a) (orb' a) (out.u_arm a t) 0 ∧
      ∀ i : ℤ, min J a ≤ i → i < max J a → ∀ w : ℂ × ℂ,
        fderiv ℂ (centeredSectionLiftStep F k (orb i)) (out.u_arm i t) w =
          matAppComplex ((F.sec k).returnDeriv (orb' i)) w := by
  let κ := (2 - lam) / 1000
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hx : 0 < x := by linarith only [hB,hth.1]
  have h5 : 5 ≤ Real.exp (8 * κ * (h a + shift)) :=
    (hth.2 _ hm).1.trans (Real.exp_le_exp.mpr (by
      change 2 * κ * (h a + shift) ≤ _
      nlinarith only [hm,hκ,hx]))
  have hu := deepArm_u_arm_holo_and_step_on_subrange out 0 s (Nat.zero_le _) hκ
    (show 5 ≤ Real.exp (8 * κ * ((fun j => h j + shift)
      (if goNeg then J - (out.idx s : ℤ) else J + (out.idx s : ℤ)))) by rw [ha]; exact h5)
  simp only [out.idx_zero, Nat.cast_zero, sub_zero,add_zero,ite_self,ha] at hu
  have hsmall (i : ℤ) (hi1 : min J a ≤ i) (hi2 : i < max J a) :
      norm2C (out.u_arm i t) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (out.u_arm (i+1) t) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      out.u_arm (i+1) t = centeredSectionLiftStep F k (orb i) (out.u_arm i t) := by
    have hk : (if goNeg then (J - (i+1)).toNat else (i-J).toNat) < out.idx s := by
      split at ha <;> split <;> omega
    obtain ⟨r,hr,h1,h2⟩ := exists_block_covering_idx out.idx_zero out.idx_strictMono s hk
    let u := if goNeg then J - (out.idx r.castSucc : ℤ) else J + (out.idx r.castSucc : ℤ)
    let u' := if goNeg then J - (out.idx r.succ : ℤ) else J + (out.idx r.succ : ℤ)
    let m := h u + shift
    have hmi : min u u' ≤ i ∧ i < max u u' ∧ min J i ≤ u ∧ u ≤ max J i := by
      have hle := out.idx_strictMono.monotone (Fin.castSucc_le_succ r)
      dsimp only [u,u']
      by_cases hgo : goNeg = true <;> simp only [hgo,Bool.false_eq_true,↓reduceIte] at ha h1 h2 ⊢ <;> omega
    have hma : h a + shift ≤ m := by
      have hh := out.boundary_running_min s (out.idx r.castSucc) (out.idx_strictMono.monotone hr.le)
      rw [ha] at hh
      exact hh
    have hm0 : 0 < m := by linarith only [hma,hm,hx]
    have h5m := hth.2 m (hm.trans hma)
    have hxi : x + h i ≤ 12 * m + B := by
      have hsh := hshape i (by omega) (by omega) u hmi.2.2.1 hmi.2.2.2
      have hh : x + h u ≤ 6 * m := by dsimp only [m] at hma ⊢; linarith only [hshift,hma]
      have hl0 : 0 ≤ lam := zero_le_one.trans hl₁
      nlinarith only [hsh,hh,hl0,hl,hm0]
    have hb : (F.sec k).stepBound (orb i) ≤ sparseBlockBound B m :=
      sparse_block_step_le hB (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (hend i (by omega) (by omega)) hxi (hsb i)
    have hB2 := (hc.2 i).2.2.2.2.2.2.1
    have hRB := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (le_trans zero_le_two hB2) hb 2) (by norm_num : (0 : ℝ) ≤ 160)).trans_lt h5m.2
    have hblk := out.block_bounds r
    have hji := hblk.1 i (Finset.mem_Icc.mpr ⟨hmi.1,hmi.2.1.le⟩)
    have hji' := hblk.1 (i+1) (Finset.mem_Icc.mpr ⟨by exact hmi.1.trans (by omega),hmi.2.1⟩)
    exact sparse_step_small hc (Real.exp_pos (4 * κ * m))
      (Real.exp_lt_exp.mpr (show 4 * κ * m < 8 * κ * m by nlinarith only [hκ,hm0])) hRB
      hji.2.1 hji.1 hji'.2.1 hji'.1 (hblk.2 i hmi.1 hmi.2.1)
      (by rw [Complex.norm_real,Real.norm_eq_abs]; exact ht.le)
  obtain ⟨hp,hd⟩ := R.mixed_match (orb₁ := orb) (orb₂ := orb')
    (u₁ := fun i => out.u_arm i t) (u₂ := fun _ => 0) (min_le_left J a) (le_max_left J a)
    (fun i => ⟨(hc.2 i).1,(hc.2 i).2.2.1⟩) (fun i => ⟨(hc'.2 i).1,(hc'.2 i).2.2.1⟩)
    (fun i hi => (hu.1 i hi).2.2 t (by linarith)) (fun _ _ => ⟨rfl,rfl⟩)
    (fun i h1 h2 => (hsmall i h1 h2).2.2) (fun _ _ _ => by simp [centeredSectionLiftStep]; rfl)
    (fun i h1 h2 => by
      have hB2 := (hc'.2 i).2.2.2.2.2.2.1
      have hs := hsmall i h1 h2
      left
      simp only [norm2C_zero,add_zero]
      exact ⟨hs.1,hs.2.1,by positivity,by positivity⟩) hi
  refine ⟨hp a ⟨min_le_right _ _,le_max_right _ _⟩,fun i h₁ h₂ w => ?_⟩
  rw [hd i h₁ h₂]
  exact R.hfd _ (hc'.2 i).1 w

private lemma sparse_chain_transfer
    {i j : ℤ} {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {A : ℤ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hc : IsConsistentSectionOrbit F k orb h e)
    (hs : ∀ u, min i j ≤ u → u < max i j → ∀ w,
      A u w = matAppComplex ((F.sec k).returnDeriv (orb u)) w)
    (hL : if i ≤ j then blockCompCLM (fun r => A (i + (r : ℤ))) (j-i).toNat = L
      else (blockCompCLM (fun r => A (j + (r : ℤ))) (i-j).toNat).comp L =
        ContinuousLinearMap.id ℂ (ℂ × ℂ)) :
    ∀ w, L w = matAppComplex (transferMat (F.sec k).returnDeriv orb i j) w := by
  split at hL
  · rw [← hL]
    exact blockCompCLM_eq_transferMat (by assumption) (fun r hr => hs _ (by omega) (by omega))
  · have hdet := fun t => (hc.2 t).2.2.2.1
    rw [← transferMat_inv hdet j i]
    apply clm_eq_matAppComplex_of_comp_inv _ _ hL
    · rw [transferMat_det hdet]; exact one_ne_zero
    · exact blockCompCLM_eq_transferMat (by omega) (fun r hr => hs _ (by omega) (by omega))

/-- The centering velocity at the peak based on the first entry of the row. -/
def sparsePeakVelocity (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r : ℕ) : ℝ × ℝ :=
  let J := T.dateP n r 0 ω
  centralVel (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r 0 ω)
    (fun t => T.mainH n r 0 ω t + T.x_off n ω) J (T.axisP n ω)
    (det2 (T.mainVec n r 0 ω J) (T.axisP n ω)) J

private lemma sparse_rescale_peak (DR : Torus → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → Torus) (h : ℤ → ℝ) (x t : ℝ) (J : ℤ) (v : ℝ × ℝ) (d : ℝ) :
    ((Real.exp (-(5/6 : ℝ)*x) * t : ℝ) : ℂ) •
        ofReal2 (centralVel DR orb (fun i => h i + x/6) J v d J) =
      (t : ℂ) • ofReal2 (centralVel DR orb (fun i => h i + x) J v d J) := by
  have hs : Real.exp (-(h J + x)) =
      Real.exp (-(5/6 : ℝ)*x) * Real.exp (-(h J + x/6)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [centralVel,transferMat_self,matApp_one,hs]
  ext <;> simp [ofReal2] <;> ring


variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}

-- Both pieces of the row lie between the two outer dates and on
-- the same side of the valley. Only their order matters here.
private lemma row_ranges {oP oQ J a : ℤ} {p : Bool}
    (h : if p then oP < a ∧ a < J ∧ J < 0 ∧ 0 < oQ
         else oQ < 0 ∧ 0 < J ∧ J < a ∧ a < oP) :
    let inside := fun u => min oP oQ ≤ min J u ∧ max J u ≤ max oP oQ ∧
      min (min 0 J) oP ≤ min J u ∧ max J u ≤ max (max 0 J) oP
    inside a ∧ inside 0 := by
  dsimp only
  split at h <;> omega

private lemma row_date {J a : ℤ} {n : ℕ} {p : Bool}
    (h : if p then a < J else J < a) (hn : n = (J-a).natAbs) :
    (if p then J - (n : ℤ) else J + (n : ℤ)) = a := by
  cases p <;> simp at h ⊢ <;> omega

set_option maxHeartbeats 1500000 in
/-- Exact row comparison through the peak, from the intermediate exterior to the valley.
The target is any consistent orbit with the prescribed peak displacement. -/
theorem eventually_row_inner_motion (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (anc : AnchorArcData T deg M_idx ω idx true) :
    ∀ᶠ n in atTop,
      let k := ks (T.sub n)
      let r := idx + 1
      let orb₀ := T.mainOrb n r 0 ω
      let J := T.dateP n r 0 ω
      let a := T.extP_X n r 0 ω
      ∀ {M₀ C₁ : ℝ}, LiftRules F k M₀ C₁ →
      ∀ {orb h e}, IsConsistentSectionOrbit F k orb h e →
      ∀ t : ℝ, |t| ≤ 7/2 →
        LiftMatch F k (orb₀ J) (orb J) ((t : ℂ) • ofReal2 (sparsePeakVelocity T ω n r)) 0 →
        LiftMatch F k (orb₀ 0) (orb 0) (anc.Z_in n t) 0 ∧
        ∀ w : ℂ × ℂ, anc.T_az n t w = matAppComplex (transferMat (F.sec k).returnDeriv orb a 0) w := by
  obtain ⟨B,_,n₀,hB,_,hlaw⟩ := hω.array_laws
  have hth := (goodOmega_x_off_top hω).1.eventually
    (eventually_sparseDeepThreshold hB T.lam_ge_one T.lam_lt_two)
  filter_upwards [eventually_ge_atTop n₀,hth,anc.hmain_ev] with n hn hx hanc
  intro k r orb₀ J a
  let oP := T.extP_x n r 0 ω
  let oQ := T.extQ_x n r 0 ω
  let H := T.mainH n r 0 ω
  let x := T.x_off n ω
  have hx0 : 0 < x := by linarith only [hx.1,hB]
  have hrc := (hlaw n hn).cell r hi 0 (Nat.zero_le _)
  have hco := hrc.consistent
  have hord : if T.pOnLeft then oP < a ∧ a < J ∧ J < 0 ∧ 0 < oQ
                else oQ < 0 ∧ 0 < J ∧ J < a ∧ a < oP := by
    have ho := hrc.order
    dsimp only [oP,oQ,J,a]
    split at ho <;> rename_i hp
    · rw [ite_eq_left hp]
      exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1.trans (ho.2.2.2.2.1.trans ho.2.2.2.2.2)⟩
    · rw [ite_eq_right hp]
      exact ⟨ho.1.trans (ho.2.1.trans ho.2.2.1), ho.2.2.2⟩
  have hrange := row_ranges hord
  have ha : |H a + 99/100*x| ≤ B := hrc.innerP_height
  have hsb : ∀ i, (F.sec k).stepBound (orb₀ i) ≤
      B * (2 + min ((i-oP).natAbs : ℝ) ((i-oQ).natAbs : ℝ)) ^ B :=
    fun i => (hrc.step_bounds i).1
  have hend : ∀ i : ℤ, min oP oQ ≤ i → i ≤ max oP oQ →
      min ((i-oP).natAbs : ℝ) ((i-oQ).natAbs : ℝ) ^ (4/5 : ℝ) / B - B ≤ x + H i :=
    hrc.outer_ends
  have hshape : ∀ i : ℤ, min (min 0 J) oP ≤ i → i ≤ max (max 0 J) oP →
      ∀ j : ℤ, min J i ≤ j → j ≤ max J i → x + H i ≤ T.lam * (x + H j) + B :=
    fun i h₁ h₂ => (hrc.outerP_shape i h₁ h₂).2
  have hb : 4 ≤ Real.exp (deg.c_disk*x)/2 := hanc.radius
  have blocks := hanc.blocks
  simp only [↓reduceIte] at blocks
  obtain ⟨out,sa,inn,La,Lz,hsa,hlast,_,hZ,hT,hblk⟩ := blocks
  intro M₀ C₁ R orb h e hc t ht hpeak
  have hsa' : (if T.pOnLeft then J - (out.idx sa : ℤ) else J + (out.idx sa : ℤ)) = a := by
    apply row_date _ hsa
    split at hord <;> rename_i hp
    · rw [ite_eq_left hp]
      exact hord.2.1
    · rw [ite_eq_right hp]
      exact hord.2.2.1
  have hlast' : (if !T.pOnLeft then J - (inn.idx (Fin.last inn.numBlocks) : ℤ)
        else J + (inn.idx (Fin.last inn.numBlocks) : ℤ)) = 0 := by
    apply row_date _ (by rw [sub_zero]; exact hlast)
    rcases (Bool.eq_false_or_eq_true T.pOnLeft).symm with hp | hp <;>
      simp only [hp,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at hord ⊢
    · exact hord.2.1
    · exact hord.2.2.1
  have hm : x / 200 ≤ H a + x := by linarith only [(abs_le.mp ha).1,hx.1,hB]
  have ho := sparse_deep_match R hco hc T.lam_ge_one T.lam_lt_two hB hx hsb hend hshape
    (a := a) hrange.1 out sa hsa' hm (by linarith only [hm,hx0])
    (t := t) (by linarith only [ht]) (by erw [out.u_arm_peak];exact hpeak)
  let p := Real.exp (-(5/6 : ℝ)*x)
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx0])
  have hpt : |p*t| < 4 := by
    rw [abs_mul,abs_of_pos (show 0 < p from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg t) hp1).trans_lt (by linarith only [ht])
  have hinner := sparse_deep_match R hco hc T.lam_ge_one T.lam_lt_two hB hx hsb hend hshape
    (a := 0) hrange.2 inn (Fin.last inn.numBlocks) hlast'
    (by rw [hco.1]; linarith only [hx0]) (by rw [hco.1]; linarith only [hx0]) hpt
    (by erw [inn.u_arm_peak,sparse_rescale_peak]; exact hpeak)
  have hp_cast : ((p*t : ℝ) : ℂ) = (p : ℂ) * (t : ℂ) := Complex.ofReal_mul _ _
  rw [hp_cast] at hinner
  have hmem : (t : ℂ) ∈ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x)) := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_lt_of_le (show |t| < Real.exp (deg.c_disk*x) by linarith only [ht,hb])
      (Real.exp_le_exp.mpr (by nlinarith only [hx0,deg.hc_pos]))
  obtain ⟨hLa,hLz⟩ := hblk t hmem
  have hLa' : ∀ w, La t w = matAppComplex (transferMat (F.sec k).returnDeriv orb a J) w := by
    refine sparse_chain_transfer (A := fun i => fderiv ℂ (centeredSectionLiftStep F k (orb₀ i))
      (out.u_arm i t)) hc (fun i h₁ h₂ => ho.2 i (by rwa [min_comm]) (by rwa [max_comm])) ?_
    rcases (Bool.eq_false_or_eq_true T.pOnLeft).symm with hp | hp
    · simp only [hp,Bool.false_eq_true,↓reduceIte] at hord hLa
      rw [ite_eq_right (not_le.mpr hord.2.2.1)]
      exact hLa
    · simp only [hp,↓reduceIte] at hord hLa
      rw [ite_eq_left hord.2.1.le]
      exact hLa
  have hLz' : ∀ w, Lz t w = matAppComplex (transferMat (F.sec k).returnDeriv orb J 0) w := by
    refine sparse_chain_transfer (A := fun i => fderiv ℂ (centeredSectionLiftStep F k (orb₀ i))
      (inn.u_arm i ((p : ℂ)*t))) hc hinner.2 ?_
    rcases (Bool.eq_false_or_eq_true T.pOnLeft).symm with hp | hp
    · simp only [hp,Bool.not_false,↓reduceIte,Bool.false_eq_true] at hord hLz
      rw [ite_eq_right (not_le.mpr hord.2.1)]
      simpa only [zero_add,sub_zero] using hLz
    · simp only [hp,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hord hLz
      rw [ite_eq_left hord.2.2.1.le, zero_sub]
      exact hLz.symm
  rw [hZ,hT]
  refine ⟨hinner.1,fun w => ?_⟩
  rw [ContinuousLinearMap.comp_apply,hLa',hLz',← matAppComplex_mul,
    ← transferMat_comp (fun i => (hc.2 i).2.2.2.1) a J 0]

end

end SmallParameterStandardMap.R22.Step6
