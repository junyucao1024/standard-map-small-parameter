module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c2b4_LimitsAnd7a

@[expose] public section

/-!
# `R18` Step 7c3a1: Height-Frame Vectors, Transverse Determinant `σ` & Polynomial Bounds (`R12` L127–135)

1. Elementary `2 × 2` linear algebra (`peakCoordAxis`, `abs_det2_le_norm2_mul`,
   `det2_matApp_of_det_one`, `eucOpNorm_le_of_bound`, `eucOpNorm_le_add_cols`, `eucOpNorm_mul_le'`).
2. `heightFrameVec` (`W_i^J`), `valleyTransverseDet` (`σ = det2 W_0^P W_0^Q`), measurability
   (`measurable_transferMat_entry`, `measurable_heightFrameVec`, `measurable_valleyTransverseDet`),
   and the exact transport identity `W_i^P = W_i^Q + (σ * exp(h_i)) • e_i` (`R12` L129, L135, L151).
3. `unifTriConst`, `heightFrameVec_norm_le_of_triangle`, and `valleyTransverseDet_poly_bound`:
   `‖W_i^J‖ ≤ √2 * C_T * (2 + |m_h + q.2|)^{C_T} * exp(h_i - 2 m_h)` and
   `|σ| ≤ 2 * C_T^2 * (2 + b₀)^{2 C_T}` (`R12` L131–135).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Elementary `2 × 2` Linear Algebra & Height-Frame Vectors (`R12` L127–135) -/

/-- Coordinate axis maximally transverse to `e`: `(1, 0)` if `|e.1| ≤ |e.2|`, else `(0, 1)`. -/
def peakCoordAxis (e : ℝ × ℝ) : ℝ × ℝ :=
  if |e.1| ≤ |e.2| then (1, 0) else (0, 1)

lemma norm2_peakCoordAxis (e : ℝ × ℝ) : norm2 (peakCoordAxis e) = 1 := by
  unfold peakCoordAxis norm2 normSq2; split_ifs <;> simp

lemma abs_det2_peakCoordAxis_ge {e : ℝ × ℝ} (he : normSq2 e = 1) :
    (1 / Real.sqrt 2 : ℝ) ≤ |det2 e (peakCoordAxis e)| := by
  have hsq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
  unfold peakCoordAxis det2
  split_ifs with h
  · dsimp only; rw [mul_zero, mul_one, zero_sub, abs_neg]
    have hge : (1 / 2 : ℝ) ≤ e.2 ^ 2 := by
      have h1 : e.1 ^ 2 ≤ e.2 ^ 2 := by nlinarith [sq_abs e.1, sq_abs e.2, abs_nonneg e.1, abs_nonneg e.2]
      linarith
    have hrt := Real.sqrt_le_sqrt hge
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt
    exact hrt
  · push Not at h; dsimp only; rw [mul_one, mul_zero, sub_zero]
    have hge : (1 / 2 : ℝ) ≤ e.1 ^ 2 := by
      have h1 : e.2 ^ 2 ≤ e.1 ^ 2 := by nlinarith [sq_abs e.1, sq_abs e.2, abs_nonneg e.1, abs_nonneg e.2]
      linarith
    have hrt := Real.sqrt_le_sqrt hge
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt
    exact hrt

lemma abs_det2_le_norm2_mul (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1
  exact h1

lemma det2_matApp_of_det_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = det2 u v := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  unfold det2 matApp; dsimp only
  calc (M 0 0 * u.1 + M 0 1 * u.2) * (M 1 0 * v.1 + M 1 1 * v.2) -
        (M 1 0 * u.1 + M 1 1 * u.2) * (M 0 0 * v.1 + M 0 1 * v.2)
      = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (u.1 * v.2 - u.2 * v.1) := by ring
    _ = u.1 * v.2 - u.2 * v.1 := by rw [hd, one_mul]

lemma eucOpNorm_le_of_bound (M : Matrix (Fin 2) (Fin 2) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u : ℝ × ℝ, norm2 (matApp M u) ≤ K * norm2 u) : eucOpNorm M ≤ K := by
  unfold eucOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  let u : ℝ × ℝ := (x.ofLp 0, x.ofLp 1)
  have hx : ‖x‖ = norm2 u := by
    rw [EuclideanSpace.norm_eq]; unfold norm2 normSq2; congr 1
    rw [Fin.sum_univ_two]; simp [u, Real.norm_eq_abs, sq_abs]
  have hLx : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x‖ = norm2 (matApp M u) := by
    rw [EuclideanSpace.norm_eq]; unfold norm2 normSq2 matApp; congr 1
    rw [Fin.sum_univ_two]
    have h0 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x).ofLp 0 = M 0 0 * u.1 + M 0 1 * u.2 := by
      simp [Matrix.toEuclideanLin, u]
    have h1 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x).ofLp 1 = M 1 0 * u.1 + M 1 1 * u.2 := by
      simp [Matrix.toEuclideanLin, u]
    rw [h0, h1]; simp [Real.norm_eq_abs, sq_abs]
  rw [hLx, hx]; exact h u

lemma norm2_smul_eq (c : ℝ) (v : ℝ × ℝ) : norm2 (c • v) = |c| * norm2 v := by
  unfold norm2 normSq2
  rw [show (c • v).1 ^ 2 + (c • v).2 ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by simp [smul_eq_mul]; ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma norm2_add_le (a b : ℝ × ℝ) : norm2 (a + b) ≤ norm2 a + norm2 b := by
  have hcs : a.1 * b.1 + a.2 * b.2 ≤ norm2 a * norm2 b := by
    have hsq : (a.1 * b.1 + a.2 * b.2) ^ 2 ≤ normSq2 a * normSq2 b := by
      unfold normSq2; nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1
    exact (le_abs_self _).trans h1
  have hsq : normSq2 (a + b) ≤ (norm2 a + norm2 b) ^ 2 := by
    have ha : norm2 a ^ 2 = normSq2 a := Real.sq_sqrt (by unfold normSq2; positivity)
    have hb : norm2 b ^ 2 = normSq2 b := Real.sq_sqrt (by unfold normSq2; positivity)
    have : normSq2 (a + b) = normSq2 a + normSq2 b + 2 * (a.1 * b.1 + a.2 * b.2) := by
      unfold normSq2; simp only [Prod.fst_add, Prod.snd_add]; ring
    nlinarith
  have hnn : 0 ≤ norm2 a + norm2 b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn)

lemma eucOpNorm_le_add_cols (M : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm M ≤ norm2 (matApp M (1, 0)) + norm2 (matApp M (0, 1)) := by
  refine eucOpNorm_le_of_bound M (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun v => ?_
  have hv1 : |v.1| ≤ norm2 v := by
    have h := Real.sqrt_le_sqrt (show v.1 ^ 2 ≤ normSq2 v by unfold normSq2; nlinarith [sq_nonneg v.2])
    rwa [Real.sqrt_sq_eq_abs] at h
  have hv2 : |v.2| ≤ norm2 v := by
    have h := Real.sqrt_le_sqrt (show v.2 ^ 2 ≤ normSq2 v by unfold normSq2; nlinarith [sq_nonneg v.1])
    rwa [Real.sqrt_sq_eq_abs] at h
  have hsplit : matApp M v = v.1 • matApp M (1, 0) + v.2 • matApp M (0, 1) := by
    ext <;> simp [matApp] <;> ring
  rw [hsplit]
  calc norm2 (v.1 • matApp M (1, 0) + v.2 • matApp M (0, 1))
      ≤ norm2 (v.1 • matApp M (1, 0)) + norm2 (v.2 • matApp M (0, 1)) := norm2_add_le _ _
    _ = |v.1| * norm2 (matApp M (1, 0)) + |v.2| * norm2 (matApp M (0, 1)) := by rw [norm2_smul_eq, norm2_smul_eq]
    _ ≤ norm2 v * norm2 (matApp M (1, 0)) + norm2 v * norm2 (matApp M (0, 1)) :=
        add_le_add (mul_le_mul_of_nonneg_right hv1 (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hv2 (Real.sqrt_nonneg _))
    _ = (norm2 (matApp M (1, 0)) + norm2 (matApp M (0, 1))) * norm2 v := by ring

lemma eucOpNorm_mul_le' (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm (A * B) ≤ eucOpNorm A * eucOpNorm B := by
  refine eucOpNorm_le_of_bound (A * B) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  have h1 : matApp (A * B) v = matApp A (matApp B v) := sl2MatApp_mul A B v
  rw [h1, mul_assoc]
  exact (norm2_matApp_le_eucOpNorm A _).trans (mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm B v) (norm_nonneg _))

/-- Height-frame vector `W_i^J` centered at `z = 0` (`R12` L128–130): transported from peak `J`
starting at `(exp(-h_J) / det2(e_J, v_J)) • v_J`. -/
def heightFrameVec {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (x : LiftState Torus) (J i : ℤ) : ℝ × ℝ :=
  let vJ := peakCoordAxis (x.2.1 J)
  let dJ := det2 (x.2.1 J) vJ
  matApp (transferMat (F.sec k).returnDeriv x.1 J i) ((Real.exp (-SL.H x J) / dJ) • vJ)

/-- Transverse determinant `σ = det2 W_0^P W_0^Q` at the valley root `z = 0` (`R12` L135). -/
def valleyTransverseDet {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (x : LiftState Torus) : ℝ :=
  det2 (heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0)
    (heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0)

lemma measurable_transferMat_entry {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (_SL : SectionStationaryLift h_mult b C F C₂ k) (a b' : ℤ) (r c : Fin 2) :
    Measurable fun x : LiftState Torus => transferMat (F.sec k).returnDeriv x.1 a b' r c := by
  have hm_step : ∀ (t : ℤ) (i j : Fin 2), Measurable fun x : LiftState Torus => (F.sec k).returnDeriv (x.1 t) i j :=
    fun t i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((F.sec k).measurable_returnDeriv.comp ((measurable_pi_apply t).comp measurable_fst)))
  have hm_fwd : ∀ (s : ℤ) (n : ℕ) (i j : Fin 2), Measurable fun x : LiftState Torus =>
      forwardTransfer (F.sec k).returnDeriv x.1 s n i j := fun s n => by
    induction n with
    | zero => intro i j; exact measurable_const
    | succ m ih =>
      intro i j
      have hmul : ∀ x : LiftState Torus, forwardTransfer (F.sec k).returnDeriv x.1 s (m + 1) i j =
          (F.sec k).returnDeriv (x.1 (s + (m : ℤ))) i 0 * forwardTransfer (F.sec k).returnDeriv x.1 s m 0 j +
          (F.sec k).returnDeriv (x.1 (s + (m : ℤ))) i 1 * forwardTransfer (F.sec k).returnDeriv x.1 s m 1 j := fun x => by
        change ((F.sec k).returnDeriv (x.1 (s + (m : ℤ))) * forwardTransfer (F.sec k).returnDeriv x.1 s m) i j = _
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      simp_rw [hmul]
      exact ((hm_step _ i 0).mul (ih 0 j)).add ((hm_step _ i 1).mul (ih 1 j))
  unfold transferMat
  split_ifs
  · exact hm_fwd a (b' - a).toNat r c
  · -- Entrywise formula for `M⁻¹ = (M.det)⁻¹ • M.adjugate` on `Fin 2`:
    have hinv_eq : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ),
        M⁻¹ r c = (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * (M.adjugate r c) := fun M => by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two, Ring.inverse_eq_inv']
    simp_rw [hinv_eq]
    have hdet_m : Measurable fun x : LiftState Torus =>
        (forwardTransfer (F.sec k).returnDeriv x.1 b' (a - b').toNat 0 0 *
          forwardTransfer (F.sec k).returnDeriv x.1 b' (a - b').toNat 1 1 -
         forwardTransfer (F.sec k).returnDeriv x.1 b' (a - b').toNat 0 1 *
          forwardTransfer (F.sec k).returnDeriv x.1 b' (a - b').toNat 1 0)⁻¹ :=
      (((hm_fwd b' _ 0 0).mul (hm_fwd b' _ 1 1)).sub ((hm_fwd b' _ 0 1).mul (hm_fwd b' _ 1 0))).inv
    refine hdet_m.mul ?_
    fin_cases r <;> fin_cases c <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    · exact hm_fwd b' _ 1 1
    · exact (hm_fwd b' _ 0 1).neg
    · exact (hm_fwd b' _ 1 0).neg
    · exact hm_fwd b' _ 0 0

lemma measurable_heightFrameVec {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J i : ℤ) :
    Measurable fun x : LiftState Torus => heightFrameVec SL x J i := by
  have hm_e : Measurable fun x : LiftState Torus => x.2.1 J :=
    (measurable_pi_apply J).comp (measurable_fst.comp measurable_snd)
  have hm_vJ : Measurable fun x : LiftState Torus => peakCoordAxis (x.2.1 J) := by
    unfold peakCoordAxis
    exact Measurable.ite (measurableSet_le (measurable_abs.comp (measurable_fst.comp hm_e))
      (measurable_abs.comp (measurable_snd.comp hm_e))) measurable_const measurable_const
  have hm_dJ : Measurable fun x : LiftState Torus => det2 (x.2.1 J) (peakCoordAxis (x.2.1 J)) :=
    ((measurable_fst.comp hm_e).mul (measurable_snd.comp hm_vJ)).sub
      ((measurable_snd.comp hm_e).mul (measurable_fst.comp hm_vJ))
  have hm_sc : Measurable fun x : LiftState Torus => Real.exp (-SL.H x J) / det2 (x.2.1 J) (peakCoordAxis (x.2.1 J)) :=
    (Real.measurable_exp.comp (SL.measurable_H J).neg).div hm_dJ
  have hm_vec : Measurable fun x : LiftState Torus =>
      (Real.exp (-SL.H x J) / det2 (x.2.1 J) (peakCoordAxis (x.2.1 J))) • peakCoordAxis (x.2.1 J) :=
    (hm_sc.mul (measurable_fst.comp hm_vJ)).prodMk (hm_sc.mul (measurable_snd.comp hm_vJ))
  have hm_ent : ∀ r c : Fin 2, Measurable fun x : LiftState Torus =>
      transferMat (F.sec k).returnDeriv x.1 J i r c := measurable_transferMat_entry SL J i
  unfold heightFrameVec matApp; dsimp only
  exact (((hm_ent 0 0).mul (measurable_fst.comp hm_vec)).add ((hm_ent 0 1).mul (measurable_snd.comp hm_vec))).prodMk
    (((hm_ent 1 0).mul (measurable_fst.comp hm_vec)).add ((hm_ent 1 1).mul (measurable_snd.comp hm_vec)))

lemma measurable_valleyTransverseDet {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun x : LiftState Torus => valleyTransverseDet SL x := by
  have hm_vec_dyn : ∀ {f : LiftState Torus → ℤ}, Measurable f →
      Measurable fun x : LiftState Torus => heightFrameVec SL x (f x) 0 := fun {f} hf => by
    intro S hS
    have heq : (fun x : LiftState Torus => heightFrameVec SL x (f x) 0) ⁻¹' S =
        ⋃ J : ℤ, (f ⁻¹' {J}) ∩ ((fun x => heightFrameVec SL x J 0) ⁻¹' S) := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun hx => ⟨f x, rfl, hx⟩, fun ⟨J, hJ, hx⟩ => hJ ▸ hx⟩
    rw [heq]
    exact MeasurableSet.iUnion fun J => (hf (measurableSet_singleton J)).inter (measurable_heightFrameVec SL J 0 hS)
  have hmP := hm_vec_dyn (measurable_valleyPDate SL)
  have hmQ := hm_vec_dyn (measurable_valleyQDate SL)
  unfold valleyTransverseDet det2
  exact ((measurable_fst.comp hmP).mul (measurable_snd.comp hmQ)).sub
    ((measurable_snd.comp hmP).mul (measurable_fst.comp hmQ))

/-! ## 2. Exact Height-Frame Identities & Polynomial Bounds (`R12` L129–135, L151) -/

/-- Exact unit determinant `det2 (e_i) (exp(h_i) • W_i^J) = 1` and transport identity
`W_i^P = W_i^Q + (σ * exp(h_i)) • e_i` (`R12` L129, L135, L151). -/
lemma heightFrameVec_det_and_diff {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {x : LiftState Torus}
    (hcons : IsConsistentSectionOrbit F k x.1 (SL.H x) x.2.1) :
    (∀ J i : ℤ, det2 (x.2.1 i) (Real.exp (SL.H x i) • heightFrameVec SL x J i) = 1) ∧
    (∀ i : ℤ, heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) i =
      heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) i +
      (valleyTransverseDet SL x * Real.exp (SL.H x i)) • x.2.1 i) := by
  have hdet_all : ∀ t : ℤ, ((F.sec k).returnDeriv (x.1 t)).det = 1 := fun t => (hcons.2 t).2.2.2.1
  have he_sq : ∀ t : ℤ, normSq2 (x.2.1 t) = 1 := fun t => by
    have hn1 := (hcons.2 t).2.2.2.2.1
    have hsq := congrArg (· ^ 2) hn1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
  have hdet_W : ∀ J i : ℤ, det2 (x.2.1 i) (Real.exp (SL.H x i) • heightFrameVec SL x J i) = 1 := by
    intro J i
    have hte := transferMat_app_e hcons J i
    have hdetT : (transferMat (F.sec k).returnDeriv x.1 J i).det = 1 := transferMat_det_one hdet_all J i
    have h1 : det2 (matApp (transferMat (F.sec k).returnDeriv x.1 J i) (x.2.1 J))
        (heightFrameVec SL x J i) = Real.exp (-SL.H x J) := by
      unfold heightFrameVec; dsimp only
      rw [det2_matApp_of_det_one hdetT]
      have hd_ne : det2 (x.2.1 J) (peakCoordAxis (x.2.1 J)) ≠ 0 := by
        have hge := abs_det2_peakCoordAxis_ge (he_sq J)
        have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
        exact abs_pos.mp (lt_of_lt_of_le hpos hge)
      have hsc : ∀ (c : ℝ) (u v : ℝ × ℝ), det2 u (c • v) = c * det2 u v := fun c u v => by
        unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsc, div_mul_cancel₀ _ hd_ne]
    rw [hte] at h1
    have hsc1 : ∀ (c : ℝ) (u v : ℝ × ℝ), det2 (c • u) v = c * det2 u v := fun c u v => by
      unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hsc2 : ∀ (c : ℝ) (u v : ℝ × ℝ), det2 u (c • v) = c * det2 u v := fun c u v => by
      unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hsc1] at h1
    rw [hsc2]
    have h2 := congrArg (fun r => Real.exp (SL.H x J) * r) h1
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      show SL.H x J + (SL.H x i - SL.H x J) = SL.H x i by ring] at h2
    exact h2
  refine ⟨hdet_W, fun i => ?_⟩
  have hP0 : det2 (x.2.1 0) (heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0) = 1 := by
    have := hdet_W (valleyPDate (SL.H x) x.2.2) 0
    rwa [SL.H_zero, Real.exp_zero, one_smul] at this
  have hQ0 : det2 (x.2.1 0) (heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0) = 1 := by
    have := hdet_W (valleyQDate (SL.H x) x.2.2) 0
    rwa [SL.H_zero, Real.exp_zero, one_smul] at this
  have hdiff0 := (height_frame_transverse_diff (he_sq 0) hP0 hQ0).2.2
  have hW0 : heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0 =
      heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0 + valleyTransverseDet SL x • x.2.1 0 := by
    unfold valleyTransverseDet; rw [← hdiff0]; ext <;> simp
  have htrans : ∀ J : ℤ, heightFrameVec SL x J i =
      matApp (transferMat (F.sec k).returnDeriv x.1 0 i) (heightFrameVec SL x J 0) := fun J => by
    unfold heightFrameVec; dsimp only
    change matApp _ _ = sl2MatApp _ (sl2MatApp _ _)
    rw [← sl2MatApp_mul, transferMat_mul_of_det_one hdet_all J 0 i]; rfl
  have hmat_add : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ), matApp M (u + v) = matApp M u + matApp M v :=
    fun M u v => by ext <;> simp [matApp] <;> ring
  rw [htrans (valleyPDate (SL.H x) x.2.2), htrans (valleyQDate (SL.H x) x.2.2), hW0, hmat_add,
    show matApp (transferMat (F.sec k).returnDeriv x.1 0 i) (valleyTransverseDet SL x • x.2.1 0) =
      valleyTransverseDet SL x • matApp (transferMat (F.sec k).returnDeriv x.1 0 i) (x.2.1 0) from
      sl2MatApp_smul _ _ _, transferMat_app_e hcons 0 i, SL.H_zero, sub_zero, smul_smul]

/-- Stage-independent triangle transfer constant `C_T ≥ 2` for `max 6 C_B`. -/
def unifTriConst {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (M₀ M_area C₁ C₂ C_B : ℝ) : ℝ :=
  (unif_triangle_bound_symm (F := F) (M₀ := M₀) (M_area := M_area) (C₁ := C₁) (C₂ := C₂)
    ((by norm_num : (2 : ℝ) ≤ 6).trans (le_max_left 6 C_B))).choose

lemma unifTriConst_ge_two {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (M₀ M_area C₁ C₂ C_B : ℝ) :
    2 ≤ unifTriConst F M₀ M_area C₁ C₂ C_B :=
  (unif_triangle_bound_symm (F := F) (M₀ := M₀) (M_area := M_area) (C₁ := C₁) (C₂ := C₂)
    ((by norm_num : (2 : ℝ) ≤ 6).trans (le_max_left 6 C_B))).choose_spec.1

/-- Shifting consistency from `lowerPairMap SL q` back to `q.1`. -/
lemma isConsistentSectionOrbit_of_lowerPair {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_B : ℝ}
    {B_torus GoodDisk : Set Torus} {q : LiftState Torus × ℝ}
    (hgood : lowerPairMap SL q ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B) :
    IsConsistentSectionOrbit F k_s q.1.1 (SL.H q.1) q.1.2.1 := by
  set l := firstDropSide (SL.H q.1) (-1) q.2
  have hcons_p : IsConsistentSectionOrbit F k_s (lowerPairMap SL q).1.1 (SL.H (lowerPairMap SL q).1)
      (lowerPairMap SL q).1.2.1 := BaseGoodPairSet.hcons hgood
  refine ⟨SL.H_zero q.1, fun t => ?_⟩
  have ht := hcons_p.2 (t + (l : ℤ))
  have horb : (lowerPairMap SL q).1.1 (t + (l : ℤ)) = q.1.1 t := by
    change q.1.1 (t + (l : ℤ) + -(l : ℤ)) = q.1.1 t; rw [add_neg_cancel_right]
  have horb1 : (lowerPairMap SL q).1.1 (t + (l : ℤ) + 1) = q.1.1 (t + 1) := by
    change q.1.1 (t + (l : ℤ) + 1 + -(l : ℤ)) = q.1.1 (t + 1); exact congrArg q.1.1 (by ring)
  have he0 : (lowerPairMap SL q).1.2.1 (t + (l : ℤ)) = q.1.2.1 t := by
    change q.1.2.1 (t + (l : ℤ) + -(l : ℤ)) = q.1.2.1 t; rw [add_neg_cancel_right]
  have he1 : (lowerPairMap SL q).1.2.1 (t + (l : ℤ) + 1) = q.1.2.1 (t + 1) := by
    change q.1.2.1 (t + (l : ℤ) + 1 + -(l : ℤ)) = q.1.2.1 (t + 1); exact congrArg q.1.2.1 (by ring)
  have hHdiff : SL.H (lowerPairMap SL q).1 (t + (l : ℤ) + 1) - SL.H (lowerPairMap SL q).1 (t + (l : ℤ)) =
      SL.H q.1 (t + 1) - SL.H q.1 t := by
    change SL.H (liftShiftZ (-(l : ℤ)) q.1) (t + (l : ℤ) + 1) -
      SL.H (liftShiftZ (-(l : ℤ)) q.1) (t + (l : ℤ)) = _
    rw [H_shiftZ, H_shiftZ, show t + (l : ℤ) + 1 + -(l : ℤ) = t + 1 by ring, add_neg_cancel_right]
    ring
  rw [horb, horb1, he0, he1, hHdiff] at ht
  exact ht

/-- Uniform height-frame norm bound from `unif_triangle_bound_symm` (`R12` L131–135):
on a `BaseGoodPairSet` lower pair `p = lowerPairMap SL q`, for any `J, i` in `(0, lag)` with
`m_h ≤ h_t` on the segment between `J` and `i`,
`‖W_i^J‖ ≤ √2 * C_T * (2 + |m_h + q.2|)^{C_T} * exp(h_i - 2 m_h)`. -/
lemma heightFrameVec_norm_le_of_triangle {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_B D : ℝ} (hCB : 6 ≤ C_B) (hD : 0 ≤ D)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hfin : lowerPairFinite SL q)
    (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    {B_torus GoodDisk : Set Torus}
    (hgood : lowerPairMap SL q ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B)
    {iJ ii : ℕ} (hiJ : iJ ≤ pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2)
    (hii : ii ≤ pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2)
    {m_h : ℝ} (hmin : ∀ t : ℕ, min iJ ii ≤ t → t ≤ max iJ ii →
      m_h ≤ SL.H q.1 ((t : ℤ) - (firstDropSide (SL.H q.1) (-1) q.2 : ℤ))) :
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let C_T := unifTriConst F M₀ M_area C₁ C₂ C_B
    norm2 (heightFrameVec SL q.1 ((iJ : ℤ) - (l : ℤ)) ((ii : ℤ) - (l : ℤ))) ≤
      Real.sqrt 2 * C_T * (2 + |m_h + q.2|) ^ C_T *
        Real.exp (SL.H q.1 ((ii : ℤ) - (l : ℤ)) - 2 * m_h) := by
  intro l C_T
  set p := lowerPairMap SL q
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hcons_p : IsConsistentSectionOrbit F k_s p.1.1 (SL.H p.1) p.1.2.1 := BaseGoodPairSet.hcons hgood
  have hcons_q : IsConsistentSectionOrbit F k_s q.1.1 (SL.H q.1) q.1.2.1 :=
    isConsistentSectionOrbit_of_lowerPair SL hgood
  have he_sq_J : normSq2 (q.1.2.1 ((iJ : ℤ) - (l : ℤ))) = 1 := by
    have hn1 := (hcons_q.2 ((iJ : ℤ) - (l : ℤ))).2.2.2.2.1
    have hsq := congrArg (· ^ 2) hn1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
  have hCT_sp := (unif_triangle_bound_symm (F := F) (M₀ := M₀) (M_area := M_area) (C₁ := C₁) (C₂ := C₂)
    ((by norm_num : (2 : ℝ) ≤ 6).trans (le_max_left 6 C_B))).choose_spec
  have hmax_CB : max 6 C_B = C_B := max_eq_right hCB
  have hH_rel : ∀ t : ℕ, SL.H p.1 (t : ℤ) - p.2 = SL.H q.1 ((t : ℤ) - (l : ℤ)) + q.2 := fun t => by
    simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
  have htri := hCT_sp.2 SD hcons_p
    (by simpa only [hmax_CB] using hgood.2.2.2.2.2.2.2.2.1)
    (fun t ht => by simpa only [hmax_CB] using hgood.2.2.2.2.2.2.2.2.2 t ht) hiJ hii
    (m := m_h + q.2)
    (fun t hlo hhi => by rw [hH_rel t]; linarith [hmin t hlo hhi])
  have hT_eq : transferMat (F.sec k_s).returnDeriv q.1.1 ((iJ : ℤ) - (l : ℤ)) ((ii : ℤ) - (l : ℤ)) =
      transferMat (F.sec k_s).returnDeriv p.1.1 (iJ : ℤ) (ii : ℤ) := by
    have hsh := transferMat_shift (F.sec k_s).returnDeriv q.1.1 (-(l : ℤ)) (iJ : ℤ) (ii : ℤ)
    have horb_eq : (fun s : ℤ => q.1.1 (-(l : ℤ) + s)) = p.1.1 := funext fun s => by
      change q.1.1 (-(l : ℤ) + s) = q.1.1 (s + -(l : ℤ)); rw [add_comm]
    rw [horb_eq, add_comm (-(l : ℤ)) (iJ : ℤ), add_comm (-(l : ℤ)) (ii : ℤ)] at hsh
    rw [sub_eq_add_neg, sub_eq_add_neg, ← hsh]
  have hW_le : norm2 (heightFrameVec SL q.1 ((iJ : ℤ) - (l : ℤ)) ((ii : ℤ) - (l : ℤ))) ≤
      eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (iJ : ℤ) (ii : ℤ)) *
        (Real.sqrt 2 * Real.exp (-SL.H q.1 ((iJ : ℤ) - (l : ℤ)))) := by
    unfold heightFrameVec; dsimp only; rw [hT_eq]
    refine (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm2_smul_eq, norm2_peakCoordAxis, mul_one, abs_div, abs_of_pos (Real.exp_pos _)]
    have hd_ge := abs_det2_peakCoordAxis_ge he_sq_J
    have hrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hd_ge)]
    calc Real.exp (-SL.H q.1 ((iJ : ℤ) - (l : ℤ)))
        = Real.sqrt 2 * Real.exp (-SL.H q.1 ((iJ : ℤ) - (l : ℤ))) * (1 / Real.sqrt 2) := by
            field_simp [hrt_pos.ne']
      _ ≤ Real.sqrt 2 * Real.exp (-SL.H q.1 ((iJ : ℤ) - (l : ℤ))) *
            |det2 (q.1.2.1 ((iJ : ℤ) - (l : ℤ))) (peakCoordAxis (q.1.2.1 ((iJ : ℤ) - (l : ℤ))))| :=
          mul_le_mul_of_nonneg_left hd_ge (by positivity)
  refine hW_le.trans ?_
  have h1 := mul_le_mul_of_nonneg_right htri (by positivity : 0 ≤ Real.sqrt 2 * Real.exp (-SL.H q.1 ((iJ : ℤ) - (l : ℤ))))
  refine h1.trans_eq ?_
  rw [hH_rel iJ, hH_rel ii]
  have hexp : Real.exp (SL.H q.1 ((iJ : ℤ) - (l : ℤ)) + q.2 + (SL.H q.1 ((ii : ℤ) - (l : ℤ)) + q.2) - 2 * (m_h + q.2)) *
      Real.exp (-SL.H q.1 ((iJ : ℤ) - (l : ℤ))) = Real.exp (SL.H q.1 ((ii : ℤ) - (l : ℤ)) - 2 * m_h) := by
    rw [← Real.exp_add]; congr 1; ring
  calc C_T * (2 + |m_h + q.2|) ^ C_T *
          Real.exp (SL.H q.1 ((iJ : ℤ) - (l : ℤ)) + q.2 + (SL.H q.1 ((ii : ℤ) - (l : ℤ)) + q.2) - 2 * (m_h + q.2)) *
        (Real.sqrt 2 * Real.exp (-SL.H q.1 ((iJ : ℤ) - (l : ℤ))))
      = Real.sqrt 2 * C_T * (2 + |m_h + q.2|) ^ C_T *
          (Real.exp (SL.H q.1 ((iJ : ℤ) - (l : ℤ)) + q.2 + (SL.H q.1 ((ii : ℤ) - (l : ℤ)) + q.2) - 2 * (m_h + q.2)) *
            Real.exp (-SL.H q.1 ((iJ : ℤ) - (l : ℤ)))) := by ring
    _ = Real.sqrt 2 * C_T * (2 + |m_h + q.2|) ^ C_T * Real.exp (SL.H q.1 ((ii : ℤ) - (l : ℤ)) - 2 * m_h) := by rw [hexp]

/-- Polynomial upper bound on `|σ|` (`R12` L135): on any `BaseGoodPairSet` saturated lower pair,
`|valleyTransverseDet SL q.1| ≤ 2 * C_T^2 * (2 + b₀)^{2 * C_T}`. -/
theorem valleyTransverseDet_poly_bound {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_B D : ℝ} (hCB : 6 ≤ C_B) (hD : 0 ≤ D)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin_b : valleySmallerRise (SL.H q.1) q.1.2.2 ≠ ⊤)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL q) = 1)
    {B_torus GoodDisk : Set Torus}
    (hgood : lowerPairMap SL q ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B) :
    let C_T := unifTriConst F M₀ M_area C₁ C₂ C_B
    let b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
    |valleyTransverseDet SL q.1| ≤ 2 * C_T ^ 2 * (2 + b₀) ^ (2 * C_T) := by
  intro C_T b₀
  have hpk := lowerPair_peaks_and_piece_shape SL hD hq hrinj hfin hno hN1
  dsimp only at hpk
  set l := firstDropSide (SL.H q.1) (-1) q.2
  have hb_eq : valleySmallerRise (SL.H q.1) q.1.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hfin_b).symm
  have hq2_lt : q.2 < b₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq.2.1.le).mp (hb_eq ▸ hq.2.2)
  have hCT_ge2 : 2 ≤ C_T := unifTriConst_ge_two F M₀ M_area C₁ C₂ C_B
  -- Bound `‖W_0^{sidePeak dir}‖ ≤ √2 * C_T * (2 + b₀)^{C_T}` for both `dir = -1, 1`!
  have hW0_le : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
      norm2 (heightFrameVec SL q.1 (sidePeakDate (SL.H q.1) q.1.2.2 dir) 0) ≤
        Real.sqrt 2 * C_T * (2 + b₀) ^ C_T := by
    intro dir hdir
    let iJ : ℕ := if dir = -1 then l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs
      else l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs
    have hiJ_rel : (iJ : ℤ) - (l : ℤ) = sidePeakDate (SL.H q.1) q.1.2.2 dir := by
      rcases hdir with rfl | rfl
      · simpa only [iJ, ↓reduceIte] using hpk.2.2.1.2.2.1
      · simpa only [iJ, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] using hpk.2.2.2.1.2.2.1
    have hiJ_le : iJ ≤ pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 := by
      rcases hdir with rfl | rfl
      · have := hpk.2.2.1.2.1; have := hpk.2.2.2.1.1; have := hpk.2.2.2.1.2.1; dsimp only [iJ]; simp; omega
      · have := hpk.2.2.2.1.2.1; dsimp only [iJ]; simp; omega
    have hl_le : l ≤ pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 := by
      have := hpk.2.2.2.1.1; have := hpk.2.2.2.1.2.1; omega
    have hmin0 : ∀ t : ℕ, min iJ l ≤ t → t ≤ max iJ l → 0 ≤ SL.H q.1 ((t : ℤ) - (l : ℤ)) := by
      intro t hlo hhi
      by_cases htl : t = l
      · rw [htl, sub_self, SL.H_zero]
      · have hd_spec := firstLowerDist_spec (rfl : firstLowerDist (SL.H q.1) q.1.2.2 dir = _)
          (by rcases hdir with rfl | rfl <;> [have := hpk.1.1; have := hpk.2.1.1] <;> omega)
        have hpk_sp := sidePeakDate_spec hdir hrinj (SL.H_zero q.1)
          (by rcases hdir with rfl | rfl; exact hpk.1.1; exact hpk.2.1.1)
        obtain ⟨s0, hs01, hs0lt, hs0eq⟩ := hpk_sp.1
        have ht_in : ∃ m : ℕ, 1 ≤ m ∧ m < firstLowerDist (SL.H q.1) q.1.2.2 dir ∧
            (t : ℤ) - (l : ℤ) = dir * (m : ℤ) := by
          rcases hdir with rfl | rfl
          · have : (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs = s0 := by rw [hs0eq]; simp
            have hiJ_eq : iJ = l - s0 := by dsimp only [iJ]; simp [this]
            rw [hiJ_eq] at hlo hhi
            exact ⟨l - t, by omega, by omega, by omega⟩
          · have : (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs = s0 := by rw [hs0eq]; simp
            have hiJ_eq : iJ = l + s0 := by dsimp only [iJ]; simp [this]
            rw [hiJ_eq] at hlo hhi
            exact ⟨t - l, by omega, by omega, by omega⟩
        obtain ⟨m, hm1, hmlt, hmeq⟩ := ht_in
        rw [hmeq]
        have hnot := hd_spec.2 m hm1 hmlt
        by_contra hneg; push Not at hneg
        exact hnot (Or.inl (by rwa [SL.H_zero]))
    have hbd := heightFrameVec_norm_le_of_triangle SL hCB hD hq hfin hno hgood hiJ_le hl_le hmin0
    dsimp only at hbd
    rw [hiJ_rel, sub_self, SL.H_zero, zero_add, mul_zero, sub_zero, Real.exp_zero, mul_one,
      abs_of_pos hq.2.1] at hbd
    refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow (by linarith [hq.2.1]) (by linarith) (by linarith)
  have hP := hW0_le (valleyPDir (SL.H q.1) q.1.2.2) (valleyPDir_eq_neg_one_or_one _ _)
  have hQ := hW0_le (valleyQDir (SL.H q.1) q.1.2.2) (valleyQDir_eq_neg_one_or_one _ _)
  have hdet := abs_det2_le_norm2_mul
    (heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) 0)
    (heightFrameVec SL q.1 (valleyQDate (SL.H q.1) q.1.2.2) 0)
  calc |valleyTransverseDet SL q.1|
      ≤ norm2 (heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) 0) *
          norm2 (heightFrameVec SL q.1 (valleyQDate (SL.H q.1) q.1.2.2) 0) := hdet
    _ ≤ (Real.sqrt 2 * C_T * (2 + b₀) ^ C_T) * (Real.sqrt 2 * C_T * (2 + b₀) ^ C_T) :=
        mul_le_mul hP hQ (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * C_T ^ 2 * (2 + b₀) ^ (2 * C_T) := by
        have hrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have hrp : (2 + b₀) ^ C_T * (2 + b₀) ^ C_T = (2 + b₀) ^ (2 * C_T) := by
          rw [← Real.rpow_add (by linarith [hq.2.1, hq2_lt]), two_mul]
        calc (Real.sqrt 2 * C_T * (2 + b₀) ^ C_T) * (Real.sqrt 2 * C_T * (2 + b₀) ^ C_T)
            = (Real.sqrt 2 * Real.sqrt 2) * C_T ^ 2 * ((2 + b₀) ^ C_T * (2 + b₀) ^ C_T) := by ring
          _ = 2 * C_T ^ 2 * (2 + b₀) ^ (2 * C_T) := by rw [hrt2, hrp]

end

end SmallParameterStandardMap.TwoPeak.R18
