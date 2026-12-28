module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c1b2b_ValleyPosDir

@[expose] public section

/-!
# R22 Step 6a2c1c: Valley Velocity & Determinant Comparison (`R21` L150–155)

1. `valley_vel_diff_from_stop`: linear-algebraic bound converting stopping-date valley velocity
   norms `‖W_{a_*}^J‖, ‖W'_{a_*}^{J'}‖ ≤ δ_W`, transfer closeness `‖T'(0, a_*) - T(0, a_*)‖ ≤ δ_T`,
   and unit direction closeness `‖e' 0 - e 0‖ ≤ δ_e` into `‖W'_z - W_z‖`.
2. `all_entries_valley_comparison`: full-sequence all-entries valley comparison (`R21` L148–155):
   eventually for all `r, c ≤ M_idx`:
   - sheet match `(F.sec k).sheet (orb_{r,c} 0) = (F.sec k).sheet (orb_{0,0} 0)`,
   - valley displacement `ΔZ_z ≤ exp (-0.999 * x)`,
   - unit direction `Δe_z ≤ exp (-0.0092 * x)`,
   - both valley velocities `ΔW_z^P, ΔW_z^Q ≤ exp (-0.0085 * x)`,
   - valley determinant `|det2 W_z^P W_z^Q - det2 W_{0,0}^P W_{0,0}^Q| ≤ exp (-0.008 * x)`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Linear Algebra, Stopping Date & Distance-to-`oQ` Helpers -/

private lemma abs_det2_le_mul_norm2 (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
    rw [mul_pow, norm2, norm2, Real.sq_sqrt (normSq2_nonneg u), Real.sq_sqrt (normSq2_nonneg v)]
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have hnn : 0 ≤ norm2 u * norm2 v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnn] at h1

private lemma det2_matApp (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  unfold det2 matApp; rw [Matrix.det_fin_two]; ring

private lemma cramer_expand_det2 {a b u : ℝ × ℝ} (hab : det2 a b = 1) :
    u = (det2 u b) • a + (det2 a u) • b := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    unfold det2 at hab ⊢
  · linear_combination -u.1 * hab
  · linear_combination -u.2 * hab

lemma valley_vel_diff_from_stop {e0 e'0 Wz W'z Wa W'a : ℝ × ℝ} {T0a T'0a : Matrix (Fin 2) (Fin 2) ℝ}
    {δ_e δ_T δ_W M_W : ℝ}
    (he0 : norm2 e0 = 1) (hdet : det2 e0 Wz = 1) (hdet' : det2 e'0 W'z = 1) (hTdet : T0a.det = 1)
    (hWa : matApp T0a Wz = Wa) (hW'a : matApp T'0a W'z = W'a)
    (hδe : norm2 (e'0 - e0) ≤ δ_e) (hδT : eucOpNorm (T'0a - T0a) ≤ δ_T)
    (hWa_le : norm2 Wa ≤ δ_W) (hW'a_le : norm2 W'a ≤ δ_W)
    (hWz_le : norm2 Wz ≤ M_W) (hW'z_le : norm2 W'z ≤ M_W)
    (hδT_nn : 0 ≤ δ_T) (hδW_nn : 0 ≤ δ_W) (hMW_nn : 0 ≤ M_W) :
    norm2 (W'z - Wz) ≤ δ_W ^ 2 + δ_W * δ_T * M_W + δ_e * M_W ^ 2 := by
  have hTW'_eq : matApp T0a W'z = W'a - matApp (T'0a - T0a) W'z := by
    rw [← hW'a]; ext <;> simp [matApp, Matrix.sub_apply] <;> ring
  have hdet_WW : |det2 W'z Wz| ≤ δ_W ^ 2 + δ_W * δ_T * M_W := by
    have h1 : det2 W'z Wz = det2 (matApp T0a W'z) (matApp T0a Wz) := by
      rw [det2_matApp, hTdet, one_mul]
    rw [h1, hWa, hTW'_eq]
    have hsub : det2 (W'a - matApp (T'0a - T0a) W'z) Wa = det2 W'a Wa - det2 (matApp (T'0a - T0a) W'z) Wa := by
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [hsub]
    have htri := abs_sub (det2 W'a Wa) (det2 (matApp (T'0a - T0a) W'z) Wa)
    have hterm1 : |det2 W'a Wa| ≤ δ_W ^ 2 :=
      (abs_det2_le_mul_norm2 W'a Wa).trans (by rw [sq]; exact mul_le_mul hW'a_le hWa_le (Real.sqrt_nonneg _) hδW_nn)
    have hterm2 : |det2 (matApp (T'0a - T0a) W'z) Wa| ≤ δ_W * δ_T * M_W := by
      have hn := (norm2_matApp_le_eucOpNorm (T'0a - T0a) W'z).trans
        (mul_le_mul hδT hW'z_le (Real.sqrt_nonneg _) hδT_nn)
      have h2 := (abs_det2_le_mul_norm2 _ Wa).trans (mul_le_mul hn hWa_le (Real.sqrt_nonneg _) (mul_nonneg hδT_nn hMW_nn))
      linarith only [h2]
    linarith only [htri, hterm1, hterm2]
  have hdet_eW : |det2 e0 W'z - 1| ≤ δ_e * M_W := by
    have h1 : det2 e0 W'z - 1 = det2 (e0 - e'0) W'z := by
      rw [← hdet']; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [h1]
    have hcomm : norm2 (e0 - e'0) = norm2 (e'0 - e0) := norm2_sub_comm e0 e'0
    exact (abs_det2_le_mul_norm2 _ _).trans (mul_le_mul (by rwa [hcomm]) hW'z_le (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans hδe))
  have hexp : W'z - Wz = (det2 W'z Wz) • e0 + (det2 e0 W'z - 1) • Wz := by
    have hcr := cramer_expand_det2 hdet (u := W'z)
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · have := congrArg Prod.fst hcr; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this; linarith only [this]
    · have := congrArg Prod.snd hcr; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this; linarith only [this]
  rw [hexp]
  have htri := norm2_add_le ((det2 W'z Wz) • e0) ((det2 e0 W'z - 1) • Wz)
  rw [norm2_smul, norm2_smul, he0, mul_one] at htri
  have hm2 : |det2 e0 W'z - 1| * norm2 Wz ≤ δ_e * M_W ^ 2 := by
    have h1 := mul_le_mul hdet_eW hWz_le (Real.sqrt_nonneg _) (mul_nonneg ((Real.sqrt_nonneg _).trans hδe) hMW_nn)
    rw [sq]; linarith only [h1]
  linarith only [htri, hdet_WW, hm2]

private lemma exists_height_stop {h : ℤ → ℝ} {J : ℤ} {x : ℝ}
    (hx_pos : 0 < x) (hJ_ne : J ≠ 0) (h0 : h 0 = 0) (hJ_gt : x / 6 < h J) :
    ∃ a_s : ℤ, min 0 J ≤ a_s ∧ a_s ≤ max 0 J ∧ a_s ≠ J ∧ h a_s ≤ x / 6 ∧
      ∀ s : ℤ, min a_s J ≤ s → s ≤ max a_s J → s ≠ a_s → x / 6 < h s := by
  by_cases hJpos : 0 < J
  · let S : Finset ℤ := (Finset.Icc 0 J).filter (fun s => h s ≤ x / 6)
    have h0S : (0 : ℤ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hJpos.le⟩, by linarith only [h0, hx_pos]⟩
    have hneS : S.Nonempty := ⟨0, h0S⟩
    set a_s : ℤ := S.max' hneS
    have haS := Finset.mem_filter.mp (Finset.max'_mem S hneS)
    have haI := Finset.mem_Icc.mp haS.1
    refine ⟨a_s, by rw [min_eq_left hJpos.le]; exact haI.1, by rw [max_eq_right hJpos.le]; exact haI.2,
      fun heq => by have hle : h a_s ≤ x / 6 := haS.2; rw [heq] at hle; linarith only [hle, hJ_gt],
      haS.2, fun s hs1 hs2 hne => ?_⟩
    by_contra hle; push Not at hle
    have hsI : s ∈ Finset.Icc 0 J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hsI, hle⟩
    have hle_max := Finset.le_max' S s hsS
    have : a_s ≤ s := by rw [min_eq_left haI.2] at hs1; exact hs1
    omega
  · have hJneg : J < 0 := by omega
    let S : Finset ℤ := (Finset.Icc J 0).filter (fun s => h s ≤ x / 6)
    have h0S : (0 : ℤ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hJneg.le, le_rfl⟩, by linarith only [h0, hx_pos]⟩
    have hneS : S.Nonempty := ⟨0, h0S⟩
    set a_s : ℤ := S.min' hneS
    have haS := Finset.mem_filter.mp (Finset.min'_mem S hneS)
    have haI := Finset.mem_Icc.mp haS.1
    refine ⟨a_s, by rw [min_eq_right hJneg.le]; exact haI.1, by rw [max_eq_left hJneg.le]; exact haI.2,
      fun heq => by have hle : h a_s ≤ x / 6 := haS.2; rw [heq] at hle; linarith only [hle, hJ_gt],
      haS.2, fun s hs1 hs2 hne => ?_⟩
    by_contra hle; push Not at hle
    have hsI : s ∈ Finset.Icc J 0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hsI, hle⟩
    have hmin_le := Finset.min'_le S s hsS
    have : s ≤ a_s := by rw [max_eq_left haI.1] at hs2; exact hs2
    omega

private lemma dist_to_oQ_on_stop_seg {oP oQ a_s : ℤ} {K_Q K_seg : ℕ}
    (hord : (oP < 0 ∧ 0 < oQ) ∨ (oQ < 0 ∧ 0 < oP))
    (ha_btwn : min oP oQ ≤ a_s ∧ a_s ≤ max oP oQ)
    (h0Q : (0 - oQ).natAbs ≤ K_Q)
    (hseg : ∀ s : ℤ, min 0 a_s ≤ s → s ≤ max 0 a_s → min (s - oP).natAbs (s - oQ).natAbs ≤ K_seg) :
    ∀ s : ℤ, min 0 a_s ≤ s → s ≤ max 0 a_s → (s - oQ).natAbs ≤ K_Q + 2 * K_seg + 1 := by
  have ha_bd : (a_s - oQ).natAbs ≤ K_Q + 2 * K_seg + 1 := by
    by_cases hsame : (0 ≤ a_s ∧ 0 < oQ) ∨ (a_s ≤ 0 ∧ oQ < 0)
    · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hord with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · by_cases hsmall : (a_s - 0).natAbs ≤ K_seg
      · omega
      · rcases hord with ⟨hoP, hoQ⟩ | ⟨hoQ, hoP⟩
        · have ha_neg : a_s < 0 := by omega
          let u : ℤ := -((K_seg + 1 : ℕ) : ℤ)
          have hu_in : min 0 a_s ≤ u ∧ u ≤ max 0 a_s := by dsimp [u]; omega
          have hm := hseg u hu_in.1 hu_in.2
          have huQ : K_seg < (u - oQ).natAbs := by dsimp [u]; omega
          have huP : (u - oP).natAbs ≤ K_seg := by omega
          dsimp [u] at huP; omega
        · have ha_pos : 0 < a_s := by omega
          let u : ℤ := ((K_seg + 1 : ℕ) : ℤ)
          have hu_in : min 0 a_s ≤ u ∧ u ≤ max 0 a_s := by dsimp [u]; omega
          have hm := hseg u hu_in.1 hu_in.2
          have huQ : K_seg < (u - oQ).natAbs := by dsimp [u]; omega
          have huP : (u - oP).natAbs ≤ K_seg := by omega
          dsimp [u] at huP; omega
  intro s hs1 hs2; omega

private lemma transferMat_vel_det2_eq_one {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {J : ℤ} {v : ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e) (hdv : det2 (e J) v ≠ 0) :
    det2 (e 0) (matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v) • v)) = 1 := by
  have he0 : e 0 = matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (h J)) • e J) := by
    have h1 := transferMat_e_eq hcons J 0
    rw [hcons.1, zero_sub] at h1
    rw [matApp_smul, h1, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [he0, det2_matApp, transferMat_det (fun t => (hcons.2 t).2.2.2.1), one_mul]
  unfold det2 at hdv ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hex : Real.exp (h J) * Real.exp (-(h J)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hre : Real.exp (h J) * (e J).1 * (Real.exp (-h J) / ((e J).1 * v.2 - (e J).2 * v.1) * v.2) -
      Real.exp (h J) * (e J).2 * (Real.exp (-h J) / ((e J).1 * v.2 - (e J).2 * v.1) * v.1) =
      (Real.exp (h J) * Real.exp (-h J)) * (((e J).1 * v.2 - (e J).2 * v.1) / ((e J).1 * v.2 - (e J).2 * v.1)) := by ring
  rw [hre, hex, one_mul, div_self hdv]

private lemma D_re_eq_transferMat_of_step {DR : Torus → Matrix (Fin 2) (Fin 2) ℝ}
    {orb' : ℤ → Torus} {D_re : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {t₁ t₂ : ℤ}
    (ht1 : t₁ ≤ 0) (ht2 : 0 ≤ t₂) (hdet : ∀ i : ℤ, (DR (orb' i)).det = 1)
    (hD0 : D_re 0 = 1) (hstep : ∀ i : ℤ, t₁ ≤ i → i < t₂ → D_re (i + 1) = DR (orb' i) * D_re i) :
    ∀ t : ℤ, t₁ ≤ t → t ≤ t₂ → D_re t = transferMat DR orb' 0 t := by
  have htr_step : ∀ m : ℤ, transferMat DR orb' 0 (m + 1) = DR (orb' m) * transferMat DR orb' 0 m := fun m => by
    rw [← transferMat_comp hdet 0 m (m + 1), transferMat_step_fwd]
  intro t hlt1 hlt2
  by_cases ht0 : 0 ≤ t
  · have hind : ∀ n : ℕ, (n : ℤ) ≤ t₂ → D_re (n : ℤ) = transferMat DR orb' 0 (n : ℤ) := by
      intro n; induction n with
      | zero => intro _; rw [Nat.cast_zero, hD0, transferMat_self]
      | succ d ih =>
        intro hd
        have hs := hstep (d : ℤ) (by omega) (by omega)
        rw [Nat.cast_succ, hs, ih (by omega), htr_step (d : ℤ)]
    have h := hind t.toNat (by omega)
    rwa [Int.toNat_of_nonneg ht0] at h
  · have hind : ∀ n : ℕ, t₁ ≤ -(n : ℤ) → D_re (-(n : ℤ)) = transferMat DR orb' 0 (-(n : ℤ)) := by
      intro n; induction n with
      | zero => intro _; simp [hD0, transferMat_self]
      | succ d ih =>
        intro hd
        have hmul_inv : ∀ (A B C : Matrix (Fin 2) (Fin 2) ℝ), A.det = 1 → B = A * C → C = A⁻¹ * B := fun A B C hA hB => by
          rw [hB, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hA]; exact one_ne_zero)), Matrix.one_mul]
        have hs := hstep (-(d : ℤ) - 1) (by omega) (by omega)
        have h1 : (-(d : ℤ) - 1) + 1 = -(d : ℤ) := by omega
        rw [h1] at hs
        have htr_b := htr_step (-(d : ℤ) - 1); rw [h1] at htr_b
        rw [show -((d + 1 : ℕ) : ℤ) = -(d : ℤ) - 1 by push_cast; ring,
          hmul_inv _ _ _ (hdet _) hs, ih (by omega), ← hmul_inv _ _ _ (hdet _) htr_b]
    have h := hind (-t).toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega), neg_neg] at h

private lemma valley_vel_poly_norm_bound {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k x C_B C_tr1 : ℝ}
    {orb0 : ℤ → Torus} {h0 : ℤ → ℝ} {e0 : ℤ → ℝ × ℝ} {J0 oP0 oQ0 : ℤ} {v0 : ℝ × ℝ}
    (hCB1 : 1 ≤ C_B) (hx_pos : 0 < x)
    (hc0 : IsConsistentSectionOrbit F k orb0 h0 e0) (hv0 : norm2 v0 = 1) (hdv0 : 1 / Real.sqrt 2 ≤ det2 (e0 J0) v0)
    (hJ01 : min oP0 oQ0 ≤ J0) (hJ02 : J0 ≤ max oP0 oQ0) (hord0 : (oP0 < 0 ∧ 0 < oQ0) ∨ (oQ0 < 0 ∧ 0 < oP0))
    (hnn0 : ∀ t : ℤ, min 0 J0 ≤ t → t ≤ max 0 J0 → 0 ≤ h0 t)
    (hsb0 : ∀ t : ℤ, (F.sec k).stepBound (orb0 t) ≤ C_B * (2 + min ((t - oP0).natAbs : ℝ) ((t - oQ0).natAbs : ℝ)) ^ C_B)
    (hend0 : ∀ t : ℤ, min oP0 oQ0 ≤ t → t ≤ max oP0 oQ0 →
      (min ((t - oP0).natAbs : ℝ) ((t - oQ0).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h0 t)
    (htr1 : ∀ (orb : ℤ → Torus) (H : ℤ → ℝ) (e : ℤ → ℝ × ℝ) (o1 o2 u1 u2 : ℤ) (m : ℝ), u1 ≤ u2 →
      (∀ t ∈ Set.Icc u1 u2, ((F.sec k).returnDeriv (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
        matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1)) →
      (∀ t ∈ Set.Icc u1 u2, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
        (2 * C_B) * (2 + (min (t - o1).natAbs (t - o2).natAbs : ℝ)) ^ (2 * C_B)) →
      (∀ t ∈ Set.Icc u1 u2, ((min (t - o1).natAbs (t - o2).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 1 * H t) →
      (∀ t ∈ Set.Icc u1 u2, m ≤ H t) →
      ∀ i ∈ Set.Icc u1 u2, ∀ j ∈ Set.Icc u1 u2,
        eucOpNorm (transferMat (F.sec k).returnDeriv orb i j) ≤ C_tr1 * (2 + |m|) ^ C_tr1 * Real.exp (H i + H j - 2 * m)) :
    norm2 (matApp (transferMat (F.sec k).returnDeriv orb0 J0 0) ((Real.exp (-(h0 J0)) / det2 (e0 J0) v0) • v0)) ≤
      Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1 := by
  have htr := htr1 orb0 (fun s => h0 s + x) e0 oP0 oQ0 (min 0 J0) (max 0 J0) x min_le_max
    (fun s _ => ⟨(hc0.2 s).2.2.2.1, (hc0.2 s).2.2.2.2.1, by
      have := (hc0.2 s).2.2.2.2.2.1; rwa [show (h0 (s + 1) + x) - (h0 s + x) = h0 (s + 1) - h0 s by ring]⟩)
    (fun s _ => by
      have hmn : 0 ≤ min ((s - oP0).natAbs : ℝ) ((s - oQ0).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hp := Real.rpow_le_rpow_of_exponent_le (by linarith only [hmn] : (1 : ℝ) ≤ 2 + _) (by linarith only [hCB1] : C_B ≤ 2 * C_B)
      have h1 := (eucOpNorm_returnDeriv_le_two_mul_stepBound hc0 s).trans (mul_le_mul_of_nonneg_left (hsb0 s) zero_le_two)
      rw [← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hp (by linarith only [hCB1])))
    (fun s hs => by
      simp only [Set.mem_Icc] at hs
      have hs' : min oP0 oQ0 ≤ s ∧ s ≤ max oP0 oQ0 := by rcases hord0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      linarith only [hend0 s hs'.1 hs'.2])
    (fun s hs => by linarith only [hnn0 s hs.1 hs.2])
    J0 ⟨min_le_right _ _, le_max_right _ _⟩ 0 ⟨min_le_left _ _, le_max_left _ _⟩
  rw [abs_of_pos hx_pos, hc0.1] at htr
  rw [matApp_smul, norm2_smul]
  have hdv_pos : 0 < det2 (e0 J0) v0 := lt_of_lt_of_le (by positivity) hdv0
  have hinv_le : (det2 (e0 J0) v0)⁻¹ ≤ Real.sqrt 2 := by
    have h1 := inv_anti₀ (by positivity) hdv0; rwa [one_div, inv_inv] at h1
  have hcoef : |Real.exp (-(h0 J0)) / det2 (e0 J0) v0| ≤ Real.sqrt 2 * Real.exp (-(h0 J0)) := by
    rw [abs_of_pos (div_pos (Real.exp_pos _) hdv_pos), div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos (-(h0 J0))).le; linarith only [this]
  have hnorm_v := ((norm2_matApp_le_eucOpNorm (transferMat (F.sec k).returnDeriv orb0 J0 0) v0).trans_eq
    (by rw [hv0, mul_one])).trans htr
  have hex : Real.exp (-(h0 J0)) * Real.exp (h0 J0 + x + (0 + x) - 2 * x) = 1 := by
    rw [← Real.exp_add, show -(h0 J0) + (h0 J0 + x + (0 + x) - 2 * x) = 0 by ring, Real.exp_zero]
  calc |Real.exp (-(h0 J0)) / det2 (e0 J0) v0| * norm2 (matApp (transferMat (F.sec k).returnDeriv orb0 J0 0) v0)
      ≤ (Real.sqrt 2 * Real.exp (-(h0 J0))) * (C_tr1 * (2 + x) ^ C_tr1 * Real.exp (h0 J0 + x + (0 + x) - 2 * x)) :=
        mul_le_mul hcoef hnorm_v (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1 * (Real.exp (-(h0 J0)) * Real.exp (h0 J0 + x + (0 + x) - 2 * x)) := by ring
    _ = Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1 := by rw [hex, mul_one]

/-! ## 2. One-Sided Stopping-Date Valley Velocity Comparison (`R21` L150–155) -/

private lemma valley_vel_one_side_of_stop_ge {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    {k x C_B M₀ C₁ W_const C_tr1 C_tr8 : ℝ}
    {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ} {e e' : ℤ → ℝ × ℝ}
    {J J' oP oQ oP' oQ' a₁ a₂ : ℤ} {v : ℝ × ℝ} {goNeg : Bool}
    (hC : 0 < C) (hh1 : 0 < h_mult k) (hh2 : h_mult k < 1) (hh3 : (M₀ + 2) * h_mult k < C / 4)
    (hC₁ : 2 ≤ C₁) (hCB1 : 1 ≤ C_B) (hW1 : 1 ≤ W_const) (hCtr1 : 1 ≤ C_tr1) (hCtr8 : 1 ≤ C_tr8)
    (hx_pos : 1000 ≤ x)
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x0 w0 : ℝ, |h_mult k * w0| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x0 + 1 : ℝ) : ℂ), (w0 : ℂ)) =
          ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1 + 1, (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2)))
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    (hsb_gc : ∀ z ∈ F.goodCarrier k,
      let s := (F.sec k).action (h_mult k) z; let s' := (F.sec k).action (h_mult k) ((F.sec k).returnMap z)
      s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹))
    (hback_deep : ∀ z₀ ∈ F.goodCarrier k, ∀ z₀' ∈ F.goodCarrier k,
      let z₁ := (F.sec k).returnMap z₀; let z₁' := (F.sec k).returnMap z₀'; let Bz := (F.sec k).stepBound z₀
      (F.sec k).sheet z₁' = (F.sec k).sheet z₁ → ∀ (m₁ : ℤ) (du' dv' : ℝ),
        F.phaseLift k z₁' + (m₁ : ℝ) = F.phaseLift k z₁ + du' → (F.sec k).energy z₁' = (F.sec k).energy z₁ + dv' →
        du' ^ 2 + dv' ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 →
        ∃ ζ : ℂ × ℂ, ζ.1.im = 0 ∧ ζ.2.im = 0 ∧ ζ.1.re ^ 2 + ζ.2.re ^ 2 < Bz⁻¹ ^ 2 ∧
          centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) ∧ (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
          (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧ ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re)
    (hgerm_gc : ∀ z ∈ F.goodCarrier k,
      let Bz := (F.sec k).stepBound z; let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ, F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ, let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z; let dv := (F.sec k).energy z' - (F.sec k).energy z
        du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
        ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r)
    (hfd_zero_rc : ∀ t : ℤ, ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F k (orb' t)) (0, 0) w = matAppComplex ((F.sec k).returnDeriv (orb' t)) w)
    (hcons : IsConsistentSectionOrbit F k orb h e) (hcons' : IsConsistentSectionOrbit F k orb' h' e')
    (hv1 : norm2 v = 1) (hdv : 1 / Real.sqrt 2 ≤ det2 (e J) v) (hdv' : 1 / Real.sqrt 2 ≤ det2 (e' J') v)
    (hord : (oP < 0 ∧ 0 < oQ) ∨ (oQ < 0 ∧ 0 < oP)) (hord' : (oP' < 0 ∧ 0 < oQ') ∨ (oQ' < 0 ∧ 0 < oP'))
    (hJ_btwn : min oP oQ ≤ J ∧ J ≤ max oP oQ) (hJ'_btwn : min oP' oQ' ≤ J' ∧ J' ≤ max oP' oQ')
    (hJ_sign : if goNeg then J < 0 ∧ J' < 0 else 0 < J ∧ 0 < J')
    (hJ'_hi : x ≤ h' J')
    (hinner : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → 0 ≤ h t ∧ ∀ s : ℤ, min J t ≤ s → s ≤ max J t → h t ≤ 2 * h s + x / 12 + C_B)
    (hinner' : ∀ t : ℤ, min 0 J' ≤ t → t ≤ max 0 J' → 0 ≤ h' t)
    (hQ_hi : ∀ s : ℤ, min oQ 0 ≤ s → s ≤ max oQ 0 → h s + x ≤ 66 * x + 2 * C_B)
    (hsb : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ C_B * (2 + min ((t - oP).natAbs : ℝ) ((t - oQ).natAbs : ℝ)) ^ C_B)
    (hsb' : ∀ t : ℤ, (F.sec k).stepBound (orb' t) ≤ C_B * (2 + min ((t - oP').natAbs : ℝ) ((t - oQ').natAbs : ℝ)) ^ C_B)
    (hend : ∀ t : ℤ, min oP oQ ≤ t → t ≤ max oP oQ →
      (min ((t - oP).natAbs : ℝ) ((t - oQ).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h t)
    (hend' : ∀ t : ℤ, min oP' oQ' ≤ t → t ≤ max oP' oQ' →
      (min ((t - oP').natAbs : ℝ) ((t - oQ').natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h' t)
    (hdisk_oQ : HasScaleTransferDisks F k orb oQ W_const C_B)
    (htr1 : ∀ (orb0 : ℤ → Torus) (H0 : ℤ → ℝ) (e0 : ℤ → ℝ × ℝ) (o1 o2 u1 u2 : ℤ) (m : ℝ), u1 ≤ u2 →
      (∀ t ∈ Set.Icc u1 u2, ((F.sec k).returnDeriv (orb0 t)).det = 1 ∧ norm2 (e0 t) = 1 ∧
        matApp ((F.sec k).returnDeriv (orb0 t)) (e0 t) = Real.exp (H0 (t + 1) - H0 t) • e0 (t + 1)) →
      (∀ t ∈ Set.Icc u1 u2, eucOpNorm ((F.sec k).returnDeriv (orb0 t)) ≤
        (2 * C_B) * (2 + (min (t - o1).natAbs (t - o2).natAbs : ℝ)) ^ (2 * C_B)) →
      (∀ t ∈ Set.Icc u1 u2, ((min (t - o1).natAbs (t - o2).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 1 * H0 t) →
      (∀ t ∈ Set.Icc u1 u2, m ≤ H0 t) →
      ∀ i ∈ Set.Icc u1 u2, ∀ j ∈ Set.Icc u1 u2,
        eucOpNorm (transferMat (F.sec k).returnDeriv orb0 i j) ≤ C_tr1 * (2 + |m|) ^ C_tr1 * Real.exp (H0 i + H0 j - 2 * m))
    (htr8 : ∀ (orb0 : ℤ → Torus) (H0 : ℤ → ℝ) (e0 : ℤ → ℝ × ℝ) (o1 o2 u1 u2 : ℤ) (m : ℝ), u1 ≤ u2 →
      (∀ t ∈ Set.Icc u1 u2, ((F.sec k).returnDeriv (orb0 t)).det = 1 ∧ norm2 (e0 t) = 1 ∧
        matApp ((F.sec k).returnDeriv (orb0 t)) (e0 t) = Real.exp (H0 (t + 1) - H0 t) • e0 (t + 1)) →
      (∀ t ∈ Set.Icc u1 u2, eucOpNorm ((F.sec k).returnDeriv (orb0 t)) ≤
        (2 * C_B) * (2 + (min (t - o1).natAbs (t - o2).natAbs : ℝ)) ^ (2 * C_B)) →
      (∀ t ∈ Set.Icc u1 u2, ((min (t - o1).natAbs (t - o2).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 8 * H0 t) →
      (∀ t ∈ Set.Icc u1 u2, m ≤ H0 t) →
      ∀ i ∈ Set.Icc u1 u2, ∀ j ∈ Set.Icc u1 u2,
        eucOpNorm (transferMat (F.sec k).returnDeriv orb0 i j) ≤ C_tr8 * (2 + |m|) ^ C_tr8 * Real.exp (H0 i + H0 j - 2 * m))
    (ha₁_in : min 0 J ≤ a₁ ∧ a₁ ≤ max 0 J ∧ a₁ ≠ J ∧ h a₁ ≤ x / 6 ∧
      ∀ s : ℤ, min a₁ J ≤ s → s ≤ max a₁ J → s ≠ a₁ → x / 6 < h s)
    (ha₂_in : min 0 J' ≤ a₂ ∧ a₂ ≤ max 0 J' ∧ a₂ ≠ J' ∧ h' a₂ ≤ x / 6 ∧
      ∀ s : ℤ, min a₂ J' ≤ s → s ≤ max a₂ J' → s ≠ a₂ → x / 6 < h' s)
    (hfar : if goNeg then a₁ ≤ a₂ else a₂ ≤ a₁)
    (hsh_0 : (F.sec k).sheet (orb' 0) = (F.sec k).sheet (orb 0))
    (hpos_0 : ∃ m_z : ℤ, norm2 (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
      (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) ≤ Real.exp (-(999 / 1000 : ℝ) * x))
    (hdir_0 : norm2 (e' 0 - e 0) ≤ Real.exp (-(92 / 10000 : ℝ) * x))
    (hx_th :
      10 * C_B ≤ x ∧
      (2 * ((C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ) + 1) + 1 + 2 * ((C_B * (2 * x + 2 * C_B)) ^ (5 / 4 : ℝ) + 1) + 1 ≤
        x ^ (4 / 3 : ℝ)) ∧
      C_tr1 * (2 + x) ^ C_tr1 * Real.exp (C_B) ≤ Real.exp ((1 / 100 : ℝ) * x) ∧
      x ^ (9 / 10 : ℝ) ≤ (1 / 100 : ℝ) * x ∧
      Real.exp (-(999 / 1000 : ℝ) * x) < Real.exp (-(1 / 100 : ℝ) * x) / (4 * Real.exp ((43 / 100 : ℝ) * x)) ∧
      2 * Real.exp ((43 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x) <
        (2 * (C_B * (2 + x ^ (4 / 3 : ℝ)) ^ C_B) ^ 2)⁻¹ ∧
      4 * (Real.exp ((43 / 100 : ℝ) * x)) ^ 2 * Real.exp ((1 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x) ≤
        Real.exp (-(12 / 100 : ℝ) * x) ∧
      C_tr1 * (2 + x) ^ C_tr1 * Real.exp (-(92 / 10000 : ℝ) * x) + Real.exp (-(12 / 100 : ℝ) * x) ≤ 1 / 2 ∧
      Real.log (4 * (C_B * (3 + x ^ (4 / 3 : ℝ)) ^ C_B)) ≤ (1 / 1000 : ℝ) * x ∧
      2 * Real.sqrt 2 * C_tr8 * (2 + x) ^ C_tr8 * Real.exp (-(161 / 1000 : ℝ) * x) ≤ Real.exp (-(16 / 100 : ℝ) * x) ∧
      (Real.exp (-(16 / 100 : ℝ) * x)) ^ 2 +
        Real.exp (-(16 / 100 : ℝ) * x) * Real.exp (-(12 / 100 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) +
        Real.exp (-(92 / 10000 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) ^ 2 ≤
          Real.exp (-(85 / 10000 : ℝ) * x)) :
    let Wz := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v) • v)
    let W'z := matApp (transferMat (F.sec k).returnDeriv orb' J' 0) ((Real.exp (-(h' J')) / det2 (e' J') v) • v)
    norm2 (W'z - Wz) ≤ Real.exp (-(85 / 10000 : ℝ) * x) := by
  intro Wz W'z
  rcases hx_th with ⟨hCB_x, hK_x43, hCtr1_exp, hx_910, hp0_rad, hΦ_q, hDΦ_12, hht_half, hlog1, hWa_exp, hfinal_x⟩
  have hM_ge1 : 1 ≤ Real.exp ((43 / 100 : ℝ) * x) := Real.one_le_exp (by linarith only [hx_pos])
  -- Step 1: Height bound `0 ≤ h t ≤ (5/12)*x + C_B` on `[min 0 a₁, max 0 a₁]` and transfer bound
  have hh_seg : ∀ t : ℤ, min 0 a₁ ≤ t → t ≤ max 0 a₁ → 0 ≤ h t ∧ h t ≤ (5 / 12 : ℝ) * x + C_B := fun t ht1 ht2 => by
    have htJ : min 0 J ≤ t ∧ t ≤ max 0 J := by rcases ha₁_in with ⟨h1, h2, _⟩; omega
    have ha_btwn : min J t ≤ a₁ ∧ a₁ ≤ max J t := by
      rcases ha₁_in with ⟨h1, h2, _⟩
      rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hJ_sign <;> omega
    have hi := hinner t htJ.1 htJ.2
    exact ⟨hi.1, (hi.2 a₁ ha_btwn.1 ha_btwn.2).trans (by linarith only [ha₁_in.2.2.2.1])⟩
  have htr_seg : ∀ t : ℤ, min 0 a₁ ≤ t → t ≤ max 0 a₁ →
      eucOpNorm (transferMat (F.sec k).returnDeriv orb 0 t) ≤ C_tr1 * (2 + x) ^ C_tr1 * Real.exp (h t) := fun t ht1 ht2 => by
    have htr_val := htr1 orb (fun s => h s + x) e oP oQ (min 0 a₁) (max 0 a₁) x min_le_max
      (fun s _ => ⟨(hcons.2 s).2.2.2.1, (hcons.2 s).2.2.2.2.1, by
        have := (hcons.2 s).2.2.2.2.2.1; rwa [show (h (s + 1) + x) - (h s + x) = h (s + 1) - h s by ring]⟩)
      (fun s _ => by
        have hmn : 0 ≤ min ((s - oP).natAbs : ℝ) ((s - oQ).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hp := Real.rpow_le_rpow_of_exponent_le (by linarith only [hmn] : (1 : ℝ) ≤ 2 + _) (by linarith only [hCB1] : C_B ≤ 2 * C_B)
        have h1 := (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons s).trans (mul_le_mul_of_nonneg_left (hsb s) zero_le_two)
        rw [← mul_assoc] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hp (by linarith only [hCB1])))
      (fun s hs => by
        have hs' : min oP oQ ≤ s ∧ s ≤ max oP oQ := by rcases ha₁_in with ⟨h1, h2, _⟩; simp only [Set.mem_Icc] at hs; omega
        linarith only [hend s hs'.1 hs'.2])
      (fun s hs => by simp only [Set.mem_Icc] at hs; linarith only [(hh_seg s hs.1 hs.2).1])
      0 ⟨min_le_left _ _, le_max_left _ _⟩ t ⟨ht1, ht2⟩
    rw [abs_of_pos (by linarith only [hx_pos]), hcons.1, show (0 + x) + (h t + x) - 2 * x = h t by ring] at htr_val
    exact htr_val
  have htr_M : ∀ t : ℤ, min 0 a₁ ≤ t → t ≤ max 0 a₁ →
      eucOpNorm (transferMat (F.sec k).returnDeriv orb 0 t) ≤ Real.exp ((43 / 100 : ℝ) * x) := fun t ht1 ht2 => by
    have h1 := (htr_seg t ht1 ht2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hh_seg t ht1 ht2).2) (by positivity))
    rw [Real.exp_add] at h1
    calc eucOpNorm (transferMat (F.sec k).returnDeriv orb 0 t)
        ≤ (C_tr1 * (2 + x) ^ C_tr1 * Real.exp C_B) * Real.exp ((5 / 12 : ℝ) * x) := by linarith only [h1]
      _ ≤ Real.exp ((1 / 100 : ℝ) * x) * Real.exp ((5 / 12 : ℝ) * x) := mul_le_mul_of_nonneg_right hCtr1_exp (Real.exp_pos _).le
      _ ≤ Real.exp ((43 / 100 : ℝ) * x) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx_pos])
  -- Step 2: Distance `|s - oQ| ≤ x^(4/3)` on `[min 0 a₁, max 0 a₁]` and `HasScaleTransferDisks` at `oQ`
  let K_Q : ℕ := 2 * ⌈(C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ)⌉₊ + 1
  let K_seg : ℕ := ⌈(C_B * (2 * x + 2 * C_B)) ^ (5 / 4 : ℝ)⌉₊
  have h0Q : (0 - oQ).natAbs ≤ K_Q := by
    refine qSide_dist_le_two_K (oP' := oP) (oQ' := oQ) (t := 0) (K := ⌈(C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ)⌉₊)
      (by rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1, h2, le_rfl, h2.le⟩; exact Or.inr ⟨h1, h2, h1.le, le_rfl⟩)
      fun s hs1 hs2 => ?_
    set dm : ℕ := min (s - oP).natAbs (s - oQ).natAbs
    have hcast : (dm : ℝ) = min ((s - oP).natAbs : ℝ) ((s - oQ).natAbs : ℝ) := by exact_mod_cast Nat.cast_min _ _
    have h1 : (dm : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 66 * x + 3 * C_B := by
      rw [hcast]; linarith only [hend s (by rcases hord with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hord with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), hQ_hi s hs1 hs2]
    have hrp : (dm : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (66 * x + 3 * C_B) := ((div_le_iff₀ (by linarith only [hCB1])).mp h1).trans_eq (by ring)
    have hle : (dm : ℝ) ≤ (C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ) := by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg dm) _) hrp (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rwa [← Real.rpow_mul (Nat.cast_nonneg dm), show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h2
    exact (Nat.cast_le (α := ℝ)).mp (hle.trans (Nat.le_ceil _))
  have hseg_K : ∀ s : ℤ, min 0 a₁ ≤ s → s ≤ max 0 a₁ → min (s - oP).natAbs (s - oQ).natAbs ≤ K_seg := fun s hs1 hs2 => by
    set dm : ℕ := min (s - oP).natAbs (s - oQ).natAbs
    have hcast : (dm : ℝ) = min ((s - oP).natAbs : ℝ) ((s - oQ).natAbs : ℝ) := by exact_mod_cast Nat.cast_min _ _
    have hs_btwn : min oP oQ ≤ s ∧ s ≤ max oP oQ := by rcases ha₁_in with ⟨_, _, _⟩; omega
    have h1 : (dm : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 2 * x + 2 * C_B := by
      rw [hcast]; linarith only [hend s hs_btwn.1 hs_btwn.2, (hh_seg s hs1 hs2).2, hx_pos]
    have hrp : (dm : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (2 * x + 2 * C_B) := ((div_le_iff₀ (by linarith only [hCB1])).mp h1).trans_eq (by ring)
    have hle : (dm : ℝ) ≤ (C_B * (2 * x + 2 * C_B)) ^ (5 / 4 : ℝ) := by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg dm) _) hrp (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rwa [← Real.rpow_mul (Nat.cast_nonneg dm), show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h2
    exact (Nat.cast_le (α := ℝ)).mp (hle.trans (Nat.le_ceil _))
  have hdist_oQ : ∀ s : ℤ, min 0 a₁ ≤ s → s ≤ max 0 a₁ → ((s - oQ).natAbs : ℝ) ≤ x ^ (4 / 3 : ℝ) := fun s hs1 hs2 => by
    have hn := dist_to_oQ_on_stop_seg hord (by rcases ha₁_in with ⟨_, _, _⟩; omega) h0Q hseg_K s hs1 hs2
    have hc : ((s - oQ).natAbs : ℝ) ≤ (K_Q : ℝ) + 2 * (K_seg : ℝ) + 1 := by exact_mod_cast hn
    have hKQc : (K_Q : ℝ) ≤ 2 * ((C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ) + 1) + 1 := by
      have h1 : (⌈(C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ)⌉₊ : ℝ) ≤ (C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)).le
      dsimp [K_Q]; push_cast; linarith only [h1]
    have hKsc : (K_seg : ℝ) ≤ (C_B * (2 * x + 2 * C_B)) ^ (5 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)).le
    linarith only [hc, hKQc, hKsc, hK_x43]
  have hd_W : ∀ s : ℤ, min 0 a₁ ≤ s → s ≤ max 0 a₁ → ((s - oQ).natAbs : ℝ) ≤ W_const * x ^ (4 / 3 : ℝ) :=
    fun s hs1 hs2 => (hdist_oQ s hs1 hs2).trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [hx_pos]) _) hW1)
  obtain ⟨Φ, DΦ, hΦ_0, hΦ_reg, hΦ_step, hΦ_err⟩ := hdisk_oQ x (by linarith only [hCB_x, hCB1]) (min 0 a₁) (max 0 a₁) 0
    (min_le_left _ _) (le_max_left _ _) (hd_W _ le_rfl min_le_max) (hd_W _ min_le_max le_rfl)
  -- Step 3: `shortOuter_peak_perturbation_bounds` + `shifted_real_orbit_match` + `D_re_eq_transferMat_of_step`
  obtain ⟨m_z, hp0_le⟩ := hpos_0
  let p₀ : ℝ × ℝ := (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
    (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0))
  let I_s : Finset ℤ := Finset.Icc (min 0 a₁) (max 0 a₁)
  have hne : I_s.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩⟩
  let M_max := I_s.sup' hne fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb 0 i)
  have hMmax_ge1 : 1 ≤ M_max := by
    have h1 := Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb 0 i))
      (Finset.mem_Icc.mpr ⟨min_le_left 0 a₁, le_max_left 0 a₁⟩)
    rw [transferMat_self] at h1
    have h1_ge : (1 : ℝ) ≤ eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0); simpa [matApp, norm2, normSq2] using this
    exact h1_ge.trans h1
  have hMmax_le : M_max ≤ Real.exp ((43 / 100 : ℝ) * x) :=
    Finset.sup'_le hne _ fun i hi => htr_M i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  let rad_s := Real.exp (-(x ^ (9 / 10 : ℝ))) / Real.exp ((43 / 100 : ℝ) * x)
  let U_s : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_s ^ 2 }
  have hU_s_open : IsOpen U_s :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hrad_le : rad_s ≤ Real.exp (-(x ^ (9 / 10 : ℝ))) / M_max :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith only [hMmax_ge1]) hMmax_le
  have hU_sub : U_s ⊆ { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(x ^ (9 / 10 : ℝ))) / M_max) ^ 2 } :=
    fun ζ hζ => lt_of_lt_of_le hζ (pow_le_pow_left₀ (by dsimp [rad_s]; positivity) hrad_le 2)
  have hp0_lt : norm2 p₀ < Real.exp (-(x ^ (9 / 10 : ℝ))) / (4 * Real.exp ((43 / 100 : ℝ) * x)) := by
    have h1 : Real.exp (-(1 / 100 : ℝ) * x) ≤ Real.exp (-(x ^ (9 / 10 : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hx_910])
    exact (hp0_le.trans_lt hp0_rad).trans_le (div_le_div_of_nonneg_right h1 (by positivity))
  have hp0_U : ofReal2 p₀ ∈ U_s := by
    show ‖(p₀.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ)‖ ^ 2 < rad_s ^ 2
    have hlt : norm2 p₀ < rad_s := hp0_lt.trans_le (by
      dsimp [rad_s]; rw [show Real.exp (-(x ^ (9 / 10 : ℝ))) / (4 * Real.exp ((43 / 100 : ℝ) * x)) =
        (Real.exp (-(x ^ (9 / 10 : ℝ))) / Real.exp ((43 / 100 : ℝ) * x)) / 4 by ring]
      linarith [div_pos (Real.exp_pos (-(x ^ (9 / 10 : ℝ)))) (Real.exp_pos ((43 / 100 : ℝ) * x))])
    have hsq : p₀.1 ^ 2 + p₀.2 ^ 2 = (norm2 p₀) ^ 2 := by rw [norm2, Real.sq_sqrt (normSq2_nonneg p₀)]; rfl
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq]
    exact pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num)
  let D_re (i : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun p q => (DΦ i (ofReal2 p₀) p q).re
  have hΦ_bd : ∀ i ∈ I_s,
      norm2C (Φ i (ofReal2 p₀)) ≤ 2 * Real.exp ((43 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x) ∧
      eucOpNorm (D_re i - transferMat (F.sec k).returnDeriv orb 0 i) ≤ Real.exp (-(12 / 100 : ℝ) * x) := fun i hi => by
    have him := (hΦ_reg i hi).2.2.1 p₀.1 p₀.2 (hU_sub hp0_U)
    have hpert := shortOuter_peak_perturbation_bounds (m_Q := x) (M_Q := Real.exp ((43 / 100 : ℝ) * x))
      (by linarith only [hx_pos]) hM_ge1 (htr_M i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
      (hΦ_reg i hi).1 ((hΦ_reg i hi).2.1.mono hU_sub)
      (fun u v huv => (hΦ_reg i hi).2.2.1 u v (hU_sub huv))
      (fun ζ hζ => (hΦ_reg i hi).2.2.2 ζ (hU_sub hζ))
      (fun ζ hζ p q => (hΦ_err i hi ζ (hU_sub hζ) p q).trans <|
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMmax_le (Real.exp_pos _).le) (Real.sqrt_nonneg _))
          (eucOpNorm_nonneg _))
      hp0_lt
    refine ⟨?_, ?_⟩
    · rw [show ofReal2 p₀ = ((p₀.1 : ℂ), (p₀.2 : ℂ)) from rfl, norm2C_eq_norm2_re him.1 him.2]
      exact hpert.1.trans (mul_le_mul_of_nonneg_left hp0_le (by positivity))
    · refine hpert.2.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_910) (by positivity))
        hp0_le (Real.sqrt_nonneg _) (by positivity)).trans hDΦ_12)
  have hD0_eq1 : D_re 0 = 1 := by
    have hda : HasFDerivAt (Φ 0) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (ofReal2 p₀) := by
      have hev : Φ 0 =ᶠ[𝓝 (ofReal2 p₀)] id := Filter.eventually_of_mem (hU_s_open.mem_nhds hp0_U) fun ζ hζ => hΦ_0 ζ (hU_sub hζ)
      exact (hasFDerivAt_id (ofReal2 p₀)).congr_of_eventuallyEq hev
    have hfd := hda.fderiv; ext a' b'
    have hw := (hΦ_reg 0 (Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)).2.2.2 (ofReal2 p₀) (hU_sub hp0_U)
      (if b' = 0 then (1, 0) else (0, 1))
    rw [hfd] at hw
    fin_cases a' <;> fin_cases b' <;>
      [simpa [D_re] using (congrArg (fun p : ℂ × ℂ => p.1.re) hw).symm;
       simpa [D_re] using (congrArg (fun p : ℂ × ℂ => p.1.re) hw).symm;
       simpa [D_re] using (congrArg (fun p : ℂ × ℂ => p.2.re) hw).symm;
       simpa [D_re] using (congrArg (fun p : ℂ × ℂ => p.2.re) hw).symm]
  have hsb_seg : ∀ i ∈ I_s, (F.sec k).stepBound (orb i) ≤ C_B * (2 + x ^ (4 / 3 : ℝ)) ^ C_B := fun i hi => by
    have hi' := Finset.mem_Icc.mp hi
    have hmn : 0 ≤ min ((i - oP).natAbs : ℝ) ((i - oQ).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (hsb i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hmn])
      (by linarith only [min_le_right ((i - oP).natAbs : ℝ) ((i - oQ).natAbs : ℝ), hdist_oQ i hi'.1 hi'.2]) (by linarith only [hCB1])) (by linarith only [hCB1]))
  have hstep0 : ∀ i : ℤ, ((0 : ℂ), (0 : ℂ)) = centeredSectionLiftStep F k (orb' i) (0, 0) := fun i => by simp [centeredSectionLiftStep]
  have hm_all := shifted_real_orbit_match F (t₁ := min 0 a₁) (t₂ := max 0 a₁) (t₀ := 0)
    (u₁ := fun i => Φ i (ofReal2 p₀)) (u₂ := fun _ => (0, 0))
    (min_le_left _ _) (le_max_left _ _) hC hh1 hh2 hh3 hC₁ hgc_emb hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
    (fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩) (fun i => ⟨(hcons'.2 i).1, (hcons'.2 i).2.2.1⟩)
    (fun i hi => (hΦ_reg i (Finset.mem_Icc.mpr hi)).2.2.1 p₀.1 p₀.2 (hU_sub hp0_U)) (fun _ _ => ⟨rfl, rfl⟩)
    (fun i hi1 hi2 => (hΦ_step i hi1 hi2 _ (hU_sub hp0_U)).2) (fun i _ _ => hstep0 i)
    (fun i hi1 hi2 => by
      have h0 : norm2C ((0 : ℂ), (0 : ℂ)) = 0 := by simp [norm2C]
      have hB1 : 0 < (F.sec k).stepBound (orb i) := by linarith [(hgerm_gc _ (hcons.2 i).1).2.1]
      have hB2 : 0 < (F.sec k).stepBound (orb' i) := by linarith [(hgerm_gc _ (hcons'.2 i).1).2.1]
      have hinv : (2 * (C_B * (2 + x ^ (4 / 3 : ℝ)) ^ C_B) ^ 2)⁻¹ ≤ (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB1.le (hsb_seg i (Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩)) 2) (by norm_num))
      simp only [h0, add_zero]
      exact ⟨((hΦ_bd i (Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩)).1.trans_lt hΦ_q).trans_le hinv,
        ((hΦ_bd (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hi2⟩)).1.trans_lt hΦ_q).trans_le hinv, by positivity, by positivity⟩)
    hsh_0.symm ⟨m_z, by rw [hΦ_0 _ (hU_sub hp0_U)]; simp [ofReal2, p₀], by rw [hΦ_0 _ (hU_sub hp0_U)]; simp [ofReal2, p₀]⟩
  have hD_step : ∀ i : ℤ, min 0 a₁ ≤ i → i < max 0 a₁ → D_re (i + 1) = (F.sec k).returnDeriv (orb' i) * D_re i := by
    intro i hi1 hi2
    have hiI : i ∈ I_s := Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩
    have hi1I : i + 1 ∈ I_s := Finset.mem_Icc.mpr ⟨by omega, hi2⟩
    have hfd_eq : fderiv ℂ (Φ (i + 1)) (ofReal2 p₀) =
        (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (Φ i (ofReal2 p₀))).comp (fderiv ℂ (Φ i) (ofReal2 p₀)) := by
      have hda_Φi : DifferentiableAt ℂ (Φ i) (ofReal2 p₀) :=
        ((hΦ_reg i hiI).2.1.mono hU_sub).differentiableAt (hU_s_open.mem_nhds hp0_U)
      have hU_r_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } :=
        isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
      have hda_step : DifferentiableAt ℂ (centeredSectionLiftStep F k (orb i)) (Φ i (ofReal2 p₀)) :=
        (hgerm_gc (orb i) (hcons.2 i).1).2.2.2.2.2.differentiableAt
          (hU_r_open.mem_nhds (hΦ_step i hi1 hi2 (ofReal2 p₀) (hU_sub hp0_U)).1)
      have hev : Φ (i + 1) =ᶠ[𝓝 (ofReal2 p₀)] (centeredSectionLiftStep F k (orb i)) ∘ Φ i :=
        Filter.eventually_of_mem (hU_s_open.mem_nhds hp0_U) fun ζ hζ => (hΦ_step i hi1 hi2 ζ (hU_sub hζ)).2
      exact (hev.fderiv_eq).trans (fderiv_comp (ofReal2 p₀) hda_step hda_Φi)
    have hD_im : ∀ j ∈ I_s, ∀ w : ℂ × ℂ, fderiv ℂ (Φ j) (ofReal2 p₀) w = matAppComplex (D_re j) w := fun j hj w =>
      (fderiv_real_im_zero_of_real_preserving hU_s_open hp0_U ((hΦ_reg j hj).2.1.mono hU_sub)
        (fun p hp => (hΦ_reg j hj).2.2.1 p.1 p.2 (hU_sub hp)) ((hΦ_reg j hj).2.2.2 (ofReal2 p₀) (hU_sub hp0_U))).2 w
    ext a' b'
    have hw := congrArg (fun L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => L (if b' = 0 then (1, 0) else (0, 1))) hfd_eq
    rw [ContinuousLinearMap.comp_apply, hD_im (i + 1) hi1I, hD_im i hiI, hm_all.2.1 i hi1 hi2, hfd_zero_rc i, ← matAppComplex_mul] at hw
    fin_cases a' <;> fin_cases b' <;>
      [simpa [matAppComplex] using congrArg (fun p : ℂ × ℂ => p.1.re) hw;
       simpa [matAppComplex] using congrArg (fun p : ℂ × ℂ => p.1.re) hw;
       simpa [matAppComplex] using congrArg (fun p : ℂ × ℂ => p.2.re) hw;
       simpa [matAppComplex] using congrArg (fun p : ℂ × ℂ => p.2.re) hw]
  have hD_eq_T' := D_re_eq_transferMat_of_step (min_le_left 0 a₁) (le_max_left 0 a₁)
    (fun i => (hcons'.2 i).2.2.2.1) hD0_eq1 hD_step
  have hT_close : ∀ t : ℤ, min 0 a₁ ≤ t → t ≤ max 0 a₁ →
      eucOpNorm (transferMat (F.sec k).returnDeriv orb' 0 t - transferMat (F.sec k).returnDeriv orb 0 t) ≤
        Real.exp (-(12 / 100 : ℝ) * x) := fun t ht1 ht2 => by
    rw [← hD_eq_T' t ht1 ht2]; exact (hΦ_bd t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)).2
  -- Step 4: Height comparison `|h' t - h t| ≤ log 2` on `[min 0 a₁, max 0 a₁]`, hence `a₁ ∈ [min 0 J', max 0 J']`
  have hh_close : ∀ t : ℤ, min 0 a₁ ≤ t → t ≤ max 0 a₁ → |h' t - h t| ≤ Real.log 2 := fun t ht1 ht2 => by
    have hTe : matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0) = Real.exp (h t) • e t := by
      have h1 := transferMat_e_eq hcons 0 t; rwa [hcons.1, sub_zero] at h1
    have hTe' : matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0) = Real.exp (h' t) • e' t := by
      have h1 := transferMat_e_eq hcons' 0 t; rwa [hcons'.1, sub_zero] at h1
    have hdiff_v : matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0) -
        matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0) =
        matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e' 0 - e 0) +
        matApp (transferMat (F.sec k).returnDeriv orb' 0 t - transferMat (F.sec k).returnDeriv orb 0 t) (e' 0) := by
      ext <;> simp [matApp, Matrix.sub_apply] <;> ring
    have hnorm_diff : norm2 (matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0) -
        matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0)) ≤ (1 / 2 : ℝ) * Real.exp (h t) := by
      rw [hdiff_v]
      have h1 := (norm2_matApp_le_eucOpNorm _ (e' 0 - e 0)).trans
        (mul_le_mul (htr_seg t ht1 ht2) hdir_0 (Real.sqrt_nonneg _) (by positivity))
      have h2 := (norm2_matApp_le_eucOpNorm _ (e' 0)).trans
        (mul_le_mul_of_nonneg_right (hT_close t ht1 ht2) (Real.sqrt_nonneg _))
      rw [(hcons'.2 0).2.2.2.2.1, mul_one] at h2
      have hge1 : (1 : ℝ) ≤ Real.exp (h t) := Real.one_le_exp (hh_seg t ht1 ht2).1
      have htri := (norm2_add_le _ _).trans (add_le_add h1 h2)
      have hmul : (C_tr1 * (2 + x) ^ C_tr1 * Real.exp (-(92 / 10000 : ℝ) * x) + Real.exp (-(12 / 100 : ℝ) * x)) *
          Real.exp (h t) ≤ (1 / 2 : ℝ) * Real.exp (h t) :=
        mul_le_mul_of_nonneg_right hht_half (Real.exp_pos _).le
      nlinarith only [htri, hmul, hge1, Real.exp_pos (-(12 / 100 : ℝ) * x)]
    have hn1 : norm2 (matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0)) = Real.exp (h t) := by
      rw [hTe, norm2_smul, abs_of_pos (Real.exp_pos _), (hcons.2 t).2.2.2.2.1, mul_one]
    have hn2 : norm2 (matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0)) = Real.exp (h' t) := by
      rw [hTe', norm2_smul, abs_of_pos (Real.exp_pos _), (hcons'.2 t).2.2.2.2.1, mul_one]
    have habs_e : |Real.exp (h' t) - Real.exp (h t)| ≤ (1 / 2 : ℝ) * Real.exp (h t) := by
      have h1 : Real.exp (h' t) - Real.exp (h t) ≤
          norm2 (matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0) - matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0)) := by
        rw [← hn1, ← hn2]
        have h := norm2_add_le (matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0) - matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0))
          (matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0))
        rw [sub_add_cancel] at h; linarith only [h]
      have h2 : Real.exp (h t) - Real.exp (h' t) ≤
          norm2 (matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0) - matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0)) := by
        rw [← hn1, ← hn2]
        have h := norm2_add_le (matApp (transferMat (F.sec k).returnDeriv orb 0 t) (e 0) - matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0))
          (matApp (transferMat (F.sec k).returnDeriv orb' 0 t) (e' 0))
        rw [sub_add_cancel, norm2_sub_comm] at h; linarith only [h]
      exact abs_le.mpr ⟨by linarith only [h2, hnorm_diff], by linarith only [h1, hnorm_diff]⟩
    have hlo : Real.exp (h t - Real.log 2) ≤ Real.exp (h' t) := by
      rw [Real.exp_sub, Real.exp_log zero_lt_two]; linarith only [(abs_le.mp habs_e).1, Real.exp_pos (h t)]
    have hhi : Real.exp (h' t) ≤ Real.exp (h t + Real.log 2) := by
      rw [Real.exp_add, Real.exp_log zero_lt_two]; linarith only [(abs_le.mp habs_e).2, Real.exp_pos (h t)]
    exact abs_le.mpr ⟨by linarith only [Real.exp_le_exp.mp hlo], by linarith only [Real.exp_le_exp.mp hhi]⟩
  have hlog2_lt : Real.log 2 < 1 := by
    rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]; linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have ha₁_in_J' : min 0 J' ≤ a₁ ∧ a₁ ≤ max 0 J' := by
    by_contra hnot
    have hJ'_in : min 0 a₁ ≤ J' ∧ J' ≤ max 0 a₁ := by
      rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hJ_sign <;> omega
    linarith only [(abs_le.mp (hh_close J' hJ'_in.1 hJ'_in.2)).2, (hh_seg J' hJ'_in.1 hJ'_in.2).2, hJ'_hi, hCB_x, hx_pos, hlog2_lt]
  -- Step 5: Stopping-date height bounds & `transferMat_height_bound` on `[a₁, J]`, `[a₁, J']`
  have ha₁_lo : x / 6 - (1 / 1000 : ℝ) * x ≤ h a₁ := by
    let a_next : ℤ := if goNeg then a₁ - 1 else a₁ + 1
    have han_in : min a₁ J ≤ a_next ∧ a_next ≤ max a₁ J ∧ a_next ≠ a₁ := by
      rcases ha₁_in with ⟨h1, h2, h3, _⟩
      rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [a_next, hg, Bool.false_eq_true, ↓reduceIte] at hJ_sign ⊢ <;> omega
    have hgt := ha₁_in.2.2.2.2 a_next han_in.1 han_in.2.1 han_in.2.2
    have hB_ge1 : 1 ≤ C_B * (3 + x ^ (4 / 3 : ℝ)) ^ C_B := by
      have h1 : (1 : ℝ) ≤ (3 + x ^ (4 / 3 : ℝ)) ^ C_B :=
        Real.one_le_rpow (by linarith [Real.rpow_nonneg (by linarith only [hx_pos] : (0 : ℝ) ≤ x) (4 / 3 : ℝ)]) (by linarith only [hCB1])
      nlinarith only [hCB1, h1]
    have hhd := height_shift_bounded_steps hcons hB_ge1 (K := 1) (a₁ := a_next) (a₂ := a₁)
      (by dsimp only [a_next]; rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp [hg])
      fun t ht1 ht2 => by
        have ht_d : ((t - oQ).natAbs : ℝ) ≤ x ^ (4 / 3 : ℝ) + 1 := by
          have ha_d := hdist_oQ a₁ (min_le_right _ _) (le_max_right _ _)
          have htd : (t - oQ).natAbs ≤ (a₁ - oQ).natAbs + 1 := by
            dsimp only [a_next] at ht1 ht2
            rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at ht1 ht2 <;> omega
          have hc : ((t - oQ).natAbs : ℝ) ≤ ((a₁ - oQ).natAbs : ℝ) + 1 := by exact_mod_cast htd
          linarith only [hc, ha_d]
        have hmn : 0 ≤ min ((t - oP).natAbs : ℝ) ((t - oQ).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact (hsb t).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hmn])
          (by linarith only [min_le_right ((t - oP).natAbs : ℝ) ((t - oQ).natAbs : ℝ), ht_d]) (by linarith only [hCB1])) (by linarith only [hCB1]))
    have hhd' := (abs_le.mp hhd).2; simp only [Nat.cast_one, one_mul] at hhd'; linarith only [hgt, hhd', hlog1]
  have hlog2_x : Real.log 2 ≤ (1 / 1000 : ℝ) * x := by linarith only [hlog2_lt, hx_pos]
  have hWa_bound : ∀ (orb0 : ℤ → Torus) (h0 : ℤ → ℝ) (e0 : ℤ → ℝ × ℝ) (J0 oP0 oQ0 : ℤ),
      IsConsistentSectionOrbit F k orb0 h0 e0 → 1 / Real.sqrt 2 ≤ det2 (e0 J0) v →
      min oP0 oQ0 ≤ J0 → J0 ≤ max oP0 oQ0 → min 0 J0 ≤ a₁ → a₁ ≤ max 0 J0 →
      (∀ t : ℤ, (F.sec k).stepBound (orb0 t) ≤ C_B * (2 + min ((t - oP0).natAbs : ℝ) ((t - oQ0).natAbs : ℝ)) ^ C_B) →
      (∀ t : ℤ, min oP0 oQ0 ≤ t → t ≤ max oP0 oQ0 →
        (min ((t - oP0).natAbs : ℝ) ((t - oQ0).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h0 t) →
      ((oP0 < 0 ∧ 0 < oQ0) ∨ (oQ0 < 0 ∧ 0 < oP0)) →
      h0 a₁ ≤ x / 6 + (1 / 1000 : ℝ) * x →
      (∀ s : ℤ, min a₁ J0 ≤ s → s ≤ max a₁ J0 → x / 6 - (2 / 1000 : ℝ) * x ≤ h0 s) →
      norm2 (matApp (transferMat (F.sec k).returnDeriv orb0 J0 a₁) ((Real.exp (-(h0 J0)) / det2 (e0 J0) v) • v)) ≤
        Real.exp (-(16 / 100 : ℝ) * x) := by
    intro orb0 h0 e0 J0 oP0 oQ0 hc0 hdv0 hJ01 hJ02 ha01 ha02 hsb0 hend0 hord0 ha_hi hseg_lo
    let m0 : ℝ := x / 6 - (2 / 1000 : ℝ) * x
    have hm0_pos : 0 < m0 := by dsimp [m0]; linarith only [hx_pos]
    have htr := htr8 orb0 h0 e0 oP0 oQ0 (min a₁ J0) (max a₁ J0) m0 min_le_max
      (fun s _ => ⟨(hc0.2 s).2.2.2.1, (hc0.2 s).2.2.2.2.1, (hc0.2 s).2.2.2.2.2.1⟩)
      (fun s _ => by
        have hmn : 0 ≤ min ((s - oP0).natAbs : ℝ) ((s - oQ0).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hp := Real.rpow_le_rpow_of_exponent_le (by linarith only [hmn] : (1 : ℝ) ≤ 2 + _) (by linarith only [hCB1] : C_B ≤ 2 * C_B)
        have h1 := (eucOpNorm_returnDeriv_le_two_mul_stepBound hc0 s).trans (mul_le_mul_of_nonneg_left (hsb0 s) zero_le_two)
        rw [← mul_assoc] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hp (by linarith only [hCB1])))
      (fun s hs => by
        simp only [Set.mem_Icc] at hs
        have hs' : min oP0 oQ0 ≤ s ∧ s ≤ max oP0 oQ0 := by rcases hord0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hlo := hseg_lo s hs.1 hs.2
        linarith only [hend0 s hs'.1 hs'.2, hlo, hx_pos])
      (fun s hs => hseg_lo s hs.1 hs.2)
      J0 ⟨min_le_right _ _, le_max_right _ _⟩ a₁ ⟨min_le_left _ _, le_max_left _ _⟩
    rw [matApp_smul, norm2_smul]
    have hdv_pos : 0 < det2 (e0 J0) v := lt_of_lt_of_le (by positivity) hdv0
    have hinv_le : (det2 (e0 J0) v)⁻¹ ≤ Real.sqrt 2 := by
      have h1 := inv_anti₀ (by positivity) hdv0; rwa [one_div, inv_inv] at h1
    have hcoef : |Real.exp (-(h0 J0)) / det2 (e0 J0) v| ≤ Real.sqrt 2 * Real.exp (-(h0 J0)) := by
      rw [abs_of_pos (div_pos (Real.exp_pos _) hdv_pos), div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos (-(h0 J0))).le; linarith only [this]
    have hnorm_v := ((norm2_matApp_le_eucOpNorm (transferMat (F.sec k).returnDeriv orb0 J0 a₁) v).trans_eq
      (by rw [hv1, mul_one])).trans htr
    have hm_abs : 2 + |m0| ≤ 2 + x := by rw [abs_of_pos hm0_pos]; dsimp [m0]; linarith only [hx_pos]
    have hpow : (2 + |m0|) ^ C_tr8 ≤ (2 + x) ^ C_tr8 := Real.rpow_le_rpow (by positivity) hm_abs (by linarith only [hCtr8])
    have hex_comb : Real.exp (-(h0 J0)) * Real.exp (h0 J0 + h0 a₁ - 2 * m0) ≤ Real.exp (-(161 / 1000 : ℝ) * x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [m0]; linarith only [ha_hi, hx_pos])
    calc |Real.exp (-(h0 J0)) / det2 (e0 J0) v| * norm2 (matApp (transferMat (F.sec k).returnDeriv orb0 J0 a₁) v)
        ≤ (Real.sqrt 2 * Real.exp (-(h0 J0))) * (C_tr8 * (2 + |m0|) ^ C_tr8 * Real.exp (h0 J0 + h0 a₁ - 2 * m0)) :=
          mul_le_mul hcoef hnorm_v (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * C_tr8 * (2 + |m0|) ^ C_tr8) * (Real.exp (-(h0 J0)) * Real.exp (h0 J0 + h0 a₁ - 2 * m0)) := by ring
      _ ≤ (2 * Real.sqrt 2 * C_tr8 * (2 + x) ^ C_tr8) * Real.exp (-(161 / 1000 : ℝ) * x) := by
          have h1 : Real.sqrt 2 * C_tr8 * (2 + |m0|) ^ C_tr8 ≤ 2 * Real.sqrt 2 * C_tr8 * (2 + x) ^ C_tr8 := by
            have h' := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ Real.sqrt 2 * C_tr8)
            have h0' : 0 ≤ Real.sqrt 2 * C_tr8 * (2 + x) ^ C_tr8 := by positivity
            linarith only [h', h0']
          exact mul_le_mul h1 hex_comb (by positivity) (by positivity)
      _ ≤ Real.exp (-(16 / 100 : ℝ) * x) := hWa_exp
  -- Step 6: Conclude via `valley_vel_diff_from_stop`
  have hWa_le := hWa_bound orb h e J oP oQ hcons hdv hJ_btwn.1 hJ_btwn.2 ha₁_in.1 ha₁_in.2.1 hsb hend hord
    (by linarith only [ha₁_in.2.2.2.1, hx_pos]) fun s hs1 hs2 => by
      by_cases hsa : s = a₁
      · rw [hsa]; linarith only [ha₁_lo, hx_pos]
      · linarith only [ha₁_in.2.2.2.2 s hs1 hs2 hsa, hx_pos]
  have hW'a_le := hWa_bound orb' h' e' J' oP' oQ' hcons' hdv' hJ'_btwn.1 hJ'_btwn.2 ha₁_in_J'.1 ha₁_in_J'.2 hsb' hend' hord'
    (by linarith only [(abs_le.mp (hh_close a₁ (min_le_right _ _) (le_max_right _ _))).2, ha₁_in.2.2.2.1, hlog2_x])
    fun s hs1 hs2 => by
      by_cases hsa : s = a₁
      · rw [hsa]; linarith only [(abs_le.mp (hh_close a₁ (min_le_right _ _) (le_max_right _ _))).1, ha₁_lo, hlog2_x]
      · have hs_in2 : min a₂ J' ≤ s ∧ s ≤ max a₂ J' ∧ s ≠ a₂ := by
          rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hJ_sign hfar <;> omega
        linarith only [ha₂_in.2.2.2.2 s hs_in2.1 hs_in2.2.1 hs_in2.2.2, hx_pos]
  have hWz_le := valley_vel_poly_norm_bound hCB1 (by linarith only [hx_pos]) hcons hv1 hdv hJ_btwn.1 hJ_btwn.2 hord
    (fun t ht1 ht2 => (hinner t ht1 ht2).1) hsb hend htr1
  have hW'z_le := valley_vel_poly_norm_bound hCB1 (by linarith only [hx_pos]) hcons' hv1 hdv' hJ'_btwn.1 hJ'_btwn.2 hord'
    hinner' hsb' hend' htr1
  have hWa_eq : matApp (transferMat (F.sec k).returnDeriv orb 0 a₁) Wz =
      matApp (transferMat (F.sec k).returnDeriv orb J a₁) ((Real.exp (-(h J)) / det2 (e J) v) • v) := by
    dsimp [Wz]; rw [← matApp_mul, transferMat_comp (fun t => (hcons.2 t).2.2.2.1)]
  have hW'a_eq : matApp (transferMat (F.sec k).returnDeriv orb' 0 a₁) W'z =
      matApp (transferMat (F.sec k).returnDeriv orb' J' a₁) ((Real.exp (-(h' J')) / det2 (e' J') v) • v) := by
    dsimp [W'z]; rw [← matApp_mul, transferMat_comp (fun t => (hcons'.2 t).2.2.2.1)]
  exact (valley_vel_diff_from_stop (hcons.2 0).2.2.2.2.1
    (transferMat_vel_det2_eq_one hcons (lt_of_lt_of_le (by positivity) hdv).ne')
    (transferMat_vel_det2_eq_one hcons' (lt_of_lt_of_le (by positivity) hdv').ne')
    (transferMat_det (fun t => (hcons.2 t).2.2.2.1) 0 a₁)
    hWa_eq hW'a_eq hdir_0 (hT_close a₁ (min_le_right _ _) (le_max_right _ _))
    hWa_le hW'a_le hWz_le hW'z_le (Real.exp_pos _).le (Real.exp_pos _).le (by positivity)).trans hfinal_x

/-! ## 3. Full-Sequence All-Entries Valley Comparison (`R21` L148–155) -/

private lemma valley_vel_thresholds {C_B C_tr1 C_tr8 : ℝ} (hCB1 : 1 ≤ C_B) (hCtr1 : 1 ≤ C_tr1) (hCtr8 : 1 ≤ C_tr8) :
    ∀ᶠ x : ℝ in atTop,
      1000 ≤ x ∧ 10 * C_B ≤ x ∧
      (2 * ((C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ) + 1) + 1 + 2 * ((C_B * (2 * x + 2 * C_B)) ^ (5 / 4 : ℝ) + 1) + 1 ≤
        x ^ (4 / 3 : ℝ)) ∧
      C_tr1 * (2 + x) ^ C_tr1 * Real.exp (C_B) ≤ Real.exp ((1 / 100 : ℝ) * x) ∧
      x ^ (9 / 10 : ℝ) ≤ (1 / 100 : ℝ) * x ∧
      Real.exp (-(999 / 1000 : ℝ) * x) < Real.exp (-(1 / 100 : ℝ) * x) / (4 * Real.exp ((43 / 100 : ℝ) * x)) ∧
      2 * Real.exp ((43 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x) <
        (2 * (C_B * (2 + x ^ (4 / 3 : ℝ)) ^ C_B) ^ 2)⁻¹ ∧
      4 * (Real.exp ((43 / 100 : ℝ) * x)) ^ 2 * Real.exp ((1 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x) ≤
        Real.exp (-(12 / 100 : ℝ) * x) ∧
      C_tr1 * (2 + x) ^ C_tr1 * Real.exp (-(92 / 10000 : ℝ) * x) + Real.exp (-(12 / 100 : ℝ) * x) ≤ 1 / 2 ∧
      Real.log (4 * (C_B * (3 + x ^ (4 / 3 : ℝ)) ^ C_B)) ≤ (1 / 1000 : ℝ) * x ∧
      2 * Real.sqrt 2 * C_tr8 * (2 + x) ^ C_tr8 * Real.exp (-(161 / 1000 : ℝ) * x) ≤ Real.exp (-(16 / 100 : ℝ) * x) ∧
      (Real.exp (-(16 / 100 : ℝ) * x)) ^ 2 +
        Real.exp (-(16 / 100 : ℝ) * x) * Real.exp (-(12 / 100 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) +
        Real.exp (-(92 / 10000 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) ^ 2 ≤
          Real.exp (-(85 / 10000 : ℝ) * x) ∧
      2 * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) * Real.exp (-(85 / 10000 : ℝ) * x) ≤ Real.exp (-(8 / 1000 : ℝ) * x) := by
  have hpoly_zero : ∀ (c p : ℝ), 0 < c → 0 ≤ p →
      Tendsto (fun m : ℝ => (2 + m) ^ p * Real.exp (-c * m)) atTop (𝓝 0) := fun c p hc hp => by
    have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)).const_mul (Real.exp (2 * c))
    rw [mul_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨0, fun m _ => ?_⟩)
    simp only [Function.comp_def, id]
    rw [← mul_assoc, mul_comm (Real.exp (2 * c)), mul_assoc, ← Real.exp_add]; congr 2; ring
  have h1 : ∀ᶠ x : ℝ in atTop,
      2 * ((C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ) + 1) + 1 + 2 * ((C_B * (2 * x + 2 * C_B)) ^ (5 / 4 : ℝ) + 1) + 1 ≤
        x ^ (4 / 3 : ℝ) := by
    let C_d : ℝ := 4 * (69 * C_B) ^ (5 / 4 : ℝ) + 6
    have hCdp : 0 < C_d := by dsimp [C_d]; positivity
    have ht : Tendsto (fun x : ℝ => x ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop (max 1 C_B), ht.eventually (gt_mem_nhds (div_pos one_pos hCdp))] with x hx hlt
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx; have hCBx : C_B ≤ x := le_trans (le_max_right _ _) hx
    have ha : (C_B * (66 * x + 3 * C_B)) ^ (5 / 4 : ℝ) ≤ (69 * C_B) ^ (5 / 4 : ℝ) * x ^ (5 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hCB1, hCBx]) (by norm_num)
    have hb : (C_B * (2 * x + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ (69 * C_B) ^ (5 / 4 : ℝ) * x ^ (5 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hCB1, hCBx]) (by norm_num)
    have hpow1 : (1 : ℝ) ≤ x ^ (5 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hmul : C_d * x ^ (-(1 / 12 : ℝ)) ≤ 1 := ((lt_div_iff₀' hCdp).mp hlt).le
    have hsp : x ^ (5 / 4 : ℝ) = x ^ (-(1 / 12 : ℝ)) * x ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add (by linarith only [hx1])]; norm_num
    have h3 : C_d * x ^ (5 / 4 : ℝ) ≤ x ^ (4 / 3 : ℝ) := by
      rw [hsp, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (by linarith only [hx1]) _)).trans_eq (one_mul _)
    dsimp [C_d] at h3; nlinarith only [ha, hb, hpow1, h3]
  have h2 : ∀ᶠ x : ℝ in atTop, C_tr1 * (2 + x) ^ C_tr1 * Real.exp C_B ≤ Real.exp ((1 / 100 : ℝ) * x) := by
    have ht := (hpoly_zero (1 / 100) C_tr1 (by norm_num) (by positivity)).const_mul (C_tr1 * Real.exp C_B)
    filter_upwards [ht.eventually (gt_mem_nhds (by simp : C_tr1 * Real.exp C_B * (0 : ℝ) < 1))] with x hlt
    have hle : C_tr1 * (2 + x) ^ C_tr1 * Real.exp C_B * Real.exp (-(1 / 100 : ℝ) * x) ≤ 1 := by
      have h' : (C_tr1 * Real.exp C_B) * ((2 + x) ^ C_tr1 * Real.exp (-(1 / 100 : ℝ) * x)) ≤ 1 := by
        simpa [show -((1 / 100 : ℝ)) * x = -(1 / 100 : ℝ) * x by ring] using hlt.le
      linarith only [h']
    have := mul_le_mul_of_nonneg_right hle (Real.exp_pos ((1 / 100 : ℝ) * x)).le
    rw [mul_assoc _ (Real.exp (-(1 / 100 : ℝ) * x)), ← Real.exp_add, show -(1 / 100 : ℝ) * x + (1 / 100 : ℝ) * x = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at this
    exact this
  have h3 : ∀ᶠ x : ℝ in atTop, x ^ (9 / 10 : ℝ) ≤ (1 / 100 : ℝ) * x := by
    have ht : Tendsto (fun x : ℝ => x ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with x hx hlt
    have hsp : x ^ (9 / 10 : ℝ) = x ^ (-(1 / 10 : ℝ)) * x := by
      conv_rhs => arg 2; rw [← Real.rpow_one x]
      rw [← Real.rpow_add (by linarith only [hx])]; norm_num
    rw [hsp]; nlinarith only [hx, hlt]
  have h4 : ∀ᶠ x : ℝ in atTop,
      Real.exp (-(999 / 1000 : ℝ) * x) < Real.exp (-(1 / 100 : ℝ) * x) / (4 * Real.exp ((43 / 100 : ℝ) * x)) ∧
      4 * (Real.exp ((43 / 100 : ℝ) * x)) ^ 2 * Real.exp ((1 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x) ≤
        Real.exp (-(12 / 100 : ℝ) * x) := by
    filter_upwards [eventually_ge_atTop (1000 : ℝ)] with x hx
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      have h4e : (4 : ℝ) < Real.exp ((1 / 2 : ℝ) * x) := by have := Real.add_one_le_exp ((1 / 2 : ℝ) * x); linarith only [this, hx]
      calc Real.exp (-(999 / 1000 : ℝ) * x) * (4 * Real.exp ((43 / 100 : ℝ) * x))
          = 4 * Real.exp (-(569 / 1000 : ℝ) * x) := by
            rw [show Real.exp (-(999 / 1000 : ℝ) * x) * (4 * Real.exp ((43 / 100 : ℝ) * x)) =
              4 * (Real.exp (-(999 / 1000 : ℝ) * x) * Real.exp ((43 / 100 : ℝ) * x)) by ring, ← Real.exp_add]; congr 2; ring
        _ < Real.exp ((1 / 2 : ℝ) * x) * Real.exp (-(569 / 1000 : ℝ) * x) := mul_lt_mul_of_pos_right h4e (Real.exp_pos _)
        _ < Real.exp (-(1 / 100 : ℝ) * x) := by rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith only [hx])
    · have h4e : (4 : ℝ) ≤ Real.exp ((9 / 1000 : ℝ) * x) := by have := Real.add_one_le_exp ((9 / 1000 : ℝ) * x); linarith only [this, hx]
      have hsq : (Real.exp ((43 / 100 : ℝ) * x)) ^ 2 = Real.exp ((86 / 100 : ℝ) * x) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]
      calc 4 * Real.exp ((86 / 100 : ℝ) * x) * Real.exp ((1 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x)
          = 4 * Real.exp (-(129 / 1000 : ℝ) * x) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp ((9 / 1000 : ℝ) * x) * Real.exp (-(129 / 1000 : ℝ) * x) := mul_le_mul_of_nonneg_right h4e (Real.exp_pos _).le
        _ = Real.exp (-(12 / 100 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring
  have h5 : ∀ᶠ x : ℝ in atTop,
      2 * Real.exp ((43 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x) <
        (2 * (C_B * (2 + x ^ (4 / 3 : ℝ)) ^ C_B) ^ 2)⁻¹ ∧
      Real.log (4 * (C_B * (3 + x ^ (4 / 3 : ℝ)) ^ C_B)) ≤ (1 / 1000 : ℝ) * x := by
    have ht1 := (hpoly_zero (1 / 2) (4 * C_B) (by norm_num) (by positivity)).const_mul (4 * C_B ^ 2)
    have ht2 := (hpoly_zero (1 / 1000) (2 * C_B) (by norm_num) (by positivity)).const_mul (4 * C_B * 2 ^ C_B)
    filter_upwards [eventually_ge_atTop (1000 : ℝ),
      ht1.eventually (gt_mem_nhds (by simp : 4 * C_B ^ 2 * (0 : ℝ) < 1)),
      ht2.eventually (gt_mem_nhds (by simp : 4 * C_B * 2 ^ C_B * (0 : ℝ) < 1))] with x hx hlt1 hlt2
    have hpow2 : 2 + x ^ (4 / 3 : ℝ) ≤ (2 + x) ^ 2 := by
      have h1 : x ^ (4 / 3 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num)
      rw [Real.rpow_two] at h1; nlinarith only [h1, hx]
    have hpow3 : 3 + x ^ (4 / 3 : ℝ) ≤ 2 * (2 + x) ^ 2 := by nlinarith only [hpow2, hx]
    refine ⟨?_, ?_⟩
    · rw [lt_inv_comm₀ (by positivity) (by positivity), inv_eq_one_div, lt_div_iff₀ (by positivity)]
      have hbase : (2 + x ^ (4 / 3 : ℝ)) ^ C_B ≤ (2 + x) ^ (2 * C_B) := by
        have h1 := Real.rpow_le_rpow (by positivity) hpow2 (by linarith only [hCB1])
        rwa [← Real.rpow_natCast (2 + x) 2, ← Real.rpow_mul (by linarith only [hx]), Nat.cast_ofNat] at h1
      have hsq : ((2 + x ^ (4 / 3 : ℝ)) ^ C_B) ^ 2 ≤ (2 + x) ^ (4 * C_B) := by
        refine (pow_le_pow_left₀ (by positivity) hbase 2).trans_eq ?_
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith only [hx]), Nat.cast_ofNat]; ring_nf
      have hex : Real.exp ((43 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x) ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx])
      calc 2 * (C_B * (2 + x ^ (4 / 3 : ℝ)) ^ C_B) ^ 2 * (2 * Real.exp ((43 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x))
          = 4 * C_B ^ 2 * (((2 + x ^ (4 / 3 : ℝ)) ^ C_B) ^ 2 * (Real.exp ((43 / 100 : ℝ) * x) * Real.exp (-(999 / 1000 : ℝ) * x))) := by ring
        _ ≤ 4 * C_B ^ 2 * ((2 + x) ^ (4 * C_B) * Real.exp (-(1 / 2 : ℝ) * x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq hex (by positivity) (by positivity)) (by positivity)
        _ < 1 := by simpa [show -((1 / 2 : ℝ)) * x = -(1 / 2 : ℝ) * x by ring] using hlt1
    · rw [Real.log_le_iff_le_exp (by positivity)]
      have hbase : (3 + x ^ (4 / 3 : ℝ)) ^ C_B ≤ 2 ^ C_B * (2 + x) ^ (2 * C_B) := by
        have h1 := Real.rpow_le_rpow (by positivity) hpow3 (by linarith only [hCB1])
        rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast (2 + x) 2,
          ← Real.rpow_mul (by linarith only [hx]), Nat.cast_ofNat] at h1
        exact h1
      have hle : 4 * (C_B * (3 + x ^ (4 / 3 : ℝ)) ^ C_B) * Real.exp (-(1 / 1000 : ℝ) * x) ≤ 1 := by
        calc 4 * (C_B * (3 + x ^ (4 / 3 : ℝ)) ^ C_B) * Real.exp (-(1 / 1000 : ℝ) * x)
            ≤ 4 * (C_B * (2 ^ C_B * (2 + x) ^ (2 * C_B))) * Real.exp (-(1 / 1000 : ℝ) * x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase (by positivity)) zero_le_four) (Real.exp_pos _).le
          _ = (4 * C_B * 2 ^ C_B) * ((2 + x) ^ (2 * C_B) * Real.exp (-(1 / 1000 : ℝ) * x)) := by ring
          _ ≤ 1 := by simpa [show -((1 / 1000 : ℝ)) * x = -(1 / 1000 : ℝ) * x by ring] using hlt2.le
      have := mul_le_mul_of_nonneg_right hle (Real.exp_pos ((1 / 1000 : ℝ) * x)).le
      rw [mul_assoc _ (Real.exp (-(1 / 1000 : ℝ) * x)), ← Real.exp_add, show -(1 / 1000 : ℝ) * x + (1 / 1000 : ℝ) * x = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at this
      exact this
  have h6 : ∀ᶠ x : ℝ in atTop,
      C_tr1 * (2 + x) ^ C_tr1 * Real.exp (-(92 / 10000 : ℝ) * x) + Real.exp (-(12 / 100 : ℝ) * x) ≤ 1 / 2 ∧
      2 * Real.sqrt 2 * C_tr8 * (2 + x) ^ C_tr8 * Real.exp (-(161 / 1000 : ℝ) * x) ≤ Real.exp (-(16 / 100 : ℝ) * x) ∧
      (Real.exp (-(16 / 100 : ℝ) * x)) ^ 2 +
        Real.exp (-(16 / 100 : ℝ) * x) * Real.exp (-(12 / 100 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) +
        Real.exp (-(92 / 10000 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) ^ 2 ≤
          Real.exp (-(85 / 10000 : ℝ) * x) ∧
      2 * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) * Real.exp (-(85 / 10000 : ℝ) * x) ≤ Real.exp (-(8 / 1000 : ℝ) * x) := by
    have htA := (hpoly_zero (92 / 10000) C_tr1 (by norm_num) (by positivity)).const_mul C_tr1
    have htB := (hpoly_zero (1 / 1000) C_tr8 (by norm_num) (by positivity)).const_mul (2 * Real.sqrt 2 * C_tr8)
    have htC := (hpoly_zero (7 / 10000) (2 * C_tr1) (by norm_num) (by positivity)).const_mul (2 + 2 * Real.sqrt 2 * C_tr1 + 2 * C_tr1 ^ 2)
    have htD := (hpoly_zero (5 / 10000) C_tr1 (by norm_num) (by positivity)).const_mul (2 * Real.sqrt 2 * C_tr1)
    filter_upwards [eventually_ge_atTop (1000 : ℝ),
      htA.eventually (gt_mem_nhds (by simp : C_tr1 * (0 : ℝ) < 1 / 4)),
      htB.eventually (gt_mem_nhds (by simp : 2 * Real.sqrt 2 * C_tr8 * (0 : ℝ) < 1)),
      htC.eventually (gt_mem_nhds (by simp : (2 + 2 * Real.sqrt 2 * C_tr1 + 2 * C_tr1 ^ 2) * (0 : ℝ) < 1)),
      htD.eventually (gt_mem_nhds (by simp : 2 * Real.sqrt 2 * C_tr1 * (0 : ℝ) < 1))] with x hx hA hB hC' hD'
    have hpow_ge1 : (1 : ℝ) ≤ (2 + x) ^ C_tr1 := Real.one_le_rpow (by linarith only [hx]) (by linarith only [hCtr1])
    have hpow2_ge : (2 + x) ^ C_tr1 ≤ (2 + x) ^ (2 * C_tr1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by linarith only [hCtr1])
    have hpow_sq : ((2 + x) ^ C_tr1) ^ 2 = (2 + x) ^ (2 * C_tr1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith only [hx]), Nat.cast_ofNat]; ring_nf
    refine ⟨?_, ?_, ?_, ?_⟩
    · have he12 : Real.exp (-(12 / 100 : ℝ) * x) ≤ 1 / 4 := by
        have h := Real.add_one_le_exp ((12 / 100 : ℝ) * x)
        rw [show -(12 / 100 : ℝ) * x = -((12 / 100 : ℝ) * x) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        linarith only [h, hx]
      have hA' : C_tr1 * (2 + x) ^ C_tr1 * Real.exp (-(92 / 10000 : ℝ) * x) ≤ 1 / 4 := by
        have : C_tr1 * ((2 + x) ^ C_tr1 * Real.exp (-(92 / 10000 : ℝ) * x)) ≤ 1 / 4 := by
          simpa [show -((92 / 10000 : ℝ)) * x = -(92 / 10000 : ℝ) * x by ring] using hA.le
        linarith only [this]
      linarith only [hA', he12]
    · have hex : Real.exp (-(161 / 1000 : ℝ) * x) = Real.exp (-(1 / 1000 : ℝ) * x) * Real.exp (-(16 / 100 : ℝ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex, ← mul_assoc]
      have hB' : 2 * Real.sqrt 2 * C_tr8 * (2 + x) ^ C_tr8 * Real.exp (-(1 / 1000 : ℝ) * x) ≤ 1 := by
        have : 2 * Real.sqrt 2 * C_tr8 * ((2 + x) ^ C_tr8 * Real.exp (-(1 / 1000 : ℝ) * x)) ≤ 1 := by
          simpa [show -((1 / 1000 : ℝ)) * x = -(1 / 1000 : ℝ) * x by ring] using hB.le
        linarith only [this]
      exact (mul_le_mul_of_nonneg_right hB' (Real.exp_pos _).le).trans_eq (one_mul _)
    · have he1 : (Real.exp (-(16 / 100 : ℝ) * x)) ^ 2 ≤ Real.exp (-(92 / 10000 : ℝ) * x) := by
        rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx])
      have he2 : Real.exp (-(16 / 100 : ℝ) * x) * Real.exp (-(12 / 100 : ℝ) * x) ≤ Real.exp (-(92 / 10000 : ℝ) * x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx])
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hsum : (Real.exp (-(16 / 100 : ℝ) * x)) ^ 2 +
          Real.exp (-(16 / 100 : ℝ) * x) * Real.exp (-(12 / 100 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) +
          Real.exp (-(92 / 10000 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) ^ 2 ≤
          (2 + 2 * Real.sqrt 2 * C_tr1 + 2 * C_tr1 ^ 2) * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) := by
        have ht1 : (Real.exp (-(16 / 100 : ℝ) * x)) ^ 2 ≤ 2 * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) := by
          nlinarith only [he1, hpow_ge1, hpow2_ge, Real.exp_pos (-(92 / 10000 : ℝ) * x)]
        have ht2 : Real.exp (-(16 / 100 : ℝ) * x) * Real.exp (-(12 / 100 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) ≤
            2 * Real.sqrt 2 * C_tr1 * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) := by
          have h1 := mul_le_mul_of_nonneg_right he2 (by positivity : 0 ≤ Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1)
          have h2 := mul_le_mul_of_nonneg_left hpow2_ge (by positivity : 0 ≤ Real.sqrt 2 * C_tr1 * Real.exp (-(92 / 10000 : ℝ) * x))
          have h3 : 0 ≤ Real.sqrt 2 * C_tr1 * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) := by positivity
          linarith only [h1, h2, h3]
        have ht3 : Real.exp (-(92 / 10000 : ℝ) * x) * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) ^ 2 =
            2 * C_tr1 ^ 2 * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) := by
          rw [mul_pow, mul_pow, hsq2, hpow_sq]; ring
        have heq_rhs : (2 + 2 * Real.sqrt 2 * C_tr1 + 2 * C_tr1 ^ 2) * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) =
            2 * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) +
            2 * Real.sqrt 2 * C_tr1 * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) +
            2 * C_tr1 ^ 2 * (2 + x) ^ (2 * C_tr1) * Real.exp (-(92 / 10000 : ℝ) * x) := by ring
        linarith only [ht1, ht2, ht3, heq_rhs]
      have hex : Real.exp (-(92 / 10000 : ℝ) * x) = Real.exp (-(7 / 10000 : ℝ) * x) * Real.exp (-(85 / 10000 : ℝ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      refine hsum.trans ?_
      rw [hex]
      have hC'' : (2 + 2 * Real.sqrt 2 * C_tr1 + 2 * C_tr1 ^ 2) * ((2 + x) ^ (2 * C_tr1) * Real.exp (-(7 / 10000 : ℝ) * x)) ≤ 1 := by
        simpa [show -((7 / 10000 : ℝ)) * x = -(7 / 10000 : ℝ) * x by ring] using hC'.le
      calc (2 + 2 * Real.sqrt 2 * C_tr1 + 2 * C_tr1 ^ 2) * (2 + x) ^ (2 * C_tr1) *
            (Real.exp (-(7 / 10000 : ℝ) * x) * Real.exp (-(85 / 10000 : ℝ) * x))
          = ((2 + 2 * Real.sqrt 2 * C_tr1 + 2 * C_tr1 ^ 2) * ((2 + x) ^ (2 * C_tr1) * Real.exp (-(7 / 10000 : ℝ) * x))) *
              Real.exp (-(85 / 10000 : ℝ) * x) := by ring
        _ ≤ 1 * Real.exp (-(85 / 10000 : ℝ) * x) := mul_le_mul_of_nonneg_right hC'' (Real.exp_pos _).le
        _ = Real.exp (-(85 / 10000 : ℝ) * x) := one_mul _
    · have hex : Real.exp (-(85 / 10000 : ℝ) * x) = Real.exp (-(5 / 10000 : ℝ) * x) * Real.exp (-(8 / 1000 : ℝ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex]
      have hD'' : 2 * Real.sqrt 2 * C_tr1 * ((2 + x) ^ C_tr1 * Real.exp (-(5 / 10000 : ℝ) * x)) ≤ 1 := by
        simpa [show -((5 / 10000 : ℝ)) * x = -(5 / 10000 : ℝ) * x by ring] using hD'.le
      calc 2 * (Real.sqrt 2 * C_tr1 * (2 + x) ^ C_tr1) * (Real.exp (-(5 / 10000 : ℝ) * x) * Real.exp (-(8 / 1000 : ℝ) * x))
          = (2 * Real.sqrt 2 * C_tr1 * ((2 + x) ^ C_tr1 * Real.exp (-(5 / 10000 : ℝ) * x))) * Real.exp (-(8 / 1000 : ℝ) * x) := by ring
        _ ≤ 1 * Real.exp (-(8 / 1000 : ℝ) * x) := mul_le_mul_of_nonneg_right hD'' (Real.exp_pos _).le
        _ = Real.exp (-(8 / 1000 : ℝ) * x) := one_mul _
  filter_upwards [eventually_ge_atTop (1000 : ℝ), eventually_ge_atTop (10 * C_B), h1, h2, h3, h4, h5, h6] with
    x hx0 hxCB ha hb hc hd he hf
  exact ⟨hx0, hxCB, ha, hb, hc, hd.1, he.1, hd.2, hf.1, he.2, hf.2.1, hf.2.2.1, hf.2.2.2⟩

theorem all_entries_valley_comparison {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx) :
    ∀ᶠ n in atTop,
      let k := ks (T.sub n); let x := T.x_off n ω
      let orb0 := T.mainOrb n 0 0 ω; let h0 := T.mainH n 0 0 ω; let e0 := T.mainVec n 0 0 ω
      let W0P := matApp (transferMat (F.sec k).returnDeriv orb0 (T.dateP n 0 0 ω) 0)
        ((Real.exp (-(h0 (T.dateP n 0 0 ω))) / det2 (e0 (T.dateP n 0 0 ω)) (T.axisP n ω)) • T.axisP n ω)
      let W0Q := matApp (transferMat (F.sec k).returnDeriv orb0 (T.dateQ n 0 0 ω) 0)
        ((Real.exp (-(h0 (T.dateQ n 0 0 ω))) / det2 (e0 (T.dateQ n 0 0 ω)) (T.axisQ n ω)) • T.axisQ n ω)
      ∀ r ≤ M_idx, ∀ c ≤ M_idx,
        let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
        let WP := matApp (transferMat (F.sec k).returnDeriv orb (T.dateP n r c ω) 0)
          ((Real.exp (-(h (T.dateP n r c ω))) / det2 (e (T.dateP n r c ω)) (T.axisP n ω)) • T.axisP n ω)
        let WQ := matApp (transferMat (F.sec k).returnDeriv orb (T.dateQ n r c ω) 0)
          ((Real.exp (-(h (T.dateQ n r c ω))) / det2 (e (T.dateQ n r c ω)) (T.axisQ n ω)) • T.axisQ n ω)
        (F.sec k).sheet (orb 0) = (F.sec k).sheet (orb0 0) ∧
        (∃ m_z : ℤ,
          norm2 (F.phaseLift k (orb 0) + (m_z : ℝ) - F.phaseLift k (orb0 0),
            (F.sec k).energy (orb 0) - (F.sec k).energy (orb0 0)) ≤ Real.exp (-(999 / 1000 : ℝ) * x)) ∧
        norm2 (e 0 - e0 0) ≤ Real.exp (-(92 / 10000 : ℝ) * x) ∧
        norm2 (WP - W0P) ≤ Real.exp (-(85 / 10000 : ℝ) * x) ∧
        norm2 (WQ - W0Q) ≤ Real.exp (-(85 / 10000 : ℝ) * x) ∧
        |det2 WP WQ - det2 W0P W0Q| ≤ Real.exp (-(8 / 1000 : ℝ) * x) := by
  obtain ⟨C_B, _, n₀, hCB1, _, hlaw⟩ := hω.array_laws
  obtain ⟨C_tr1, hCtr1, htr1_all⟩ := transferMat_height_bound (by linarith only [hCB1] : (1 : ℝ) ≤ 2 * C_B) hCB1 (le_rfl : (1 : ℝ) ≤ 1)
  obtain ⟨C_tr8, hCtr8, htr8_all⟩ := transferMat_height_bound (by linarith only [hCB1] : (1 : ℝ) ≤ 2 * C_B) hCB1 (by norm_num : (1 : ℝ) ≤ 8)
  have hpos_dir_ev := all_entries_valley_pos_and_dir_comparison hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
  have hks_sub_pos : ∀ n, 0 < ks (T.sub n) := fun n => hks_pos (T.sub n)
  have hks_sub_lim0 : Tendsto (fun n => ks (T.sub n)) atTop (𝓝 0) := hks_lim.comp T.strictMono_sub.tendsto_atTop
  have hks_sub_lim : Tendsto (fun n => ks (T.sub n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_sub_lim0 (Eventually.of_forall hks_sub_pos)
  have hDp_sub : Tendsto (fun n => normSlope d_plus b (ks (T.sub n))) atTop (𝓝 D_plus) := hDp.comp T.strictMono_sub.tendsto_atTop
  have hDm_sub : Tendsto (fun n => normSlope d_minus b (ks (T.sub n))) atTop (𝓝 D_minus) := hDm.comp T.strictMono_sub.tendsto_atTop
  obtain ⟨M₀, _, hfc_ev⟩ := F.flat_chart
  obtain ⟨C₁, _, hC₁, _, hsb_ev⟩ := F.stepBound_tail
  obtain ⟨_, _, _, _, _, hgerm_ev⟩ := F.analytic_germs
  have hback_ev := real_orbit_step_backward hSplit hC F hks_sub_pos hks_sub_lim0 hDp_sub hDm_sub
  have hh_zero : Tendsto (fun n => h_mult (ks (T.sub n))) atTop (𝓝 0) := (h_mult_tendsto_zero hSplit).comp hks_sub_lim
  have hh_ev : ∀ᶠ n in atTop,
      0 < h_mult (ks (T.sub n)) ∧ h_mult (ks (T.sub n)) < 1 ∧ (M₀ + 2) * h_mult (ks (T.sub n)) < C / 4 := by
    have hM_lt := (hh_zero.const_mul (max (M₀ + 2) 1)).eventually
      (gt_mem_nhds (by rw [mul_zero]; positivity : max (M₀ + 2) 1 * (0 : ℝ) < C / 4))
    filter_upwards [hks_sub_lim.eventually hSplit.pos_h, hh_zero.eventually (gt_mem_nhds zero_lt_one), hM_lt] with n hp h1 hm
    exact ⟨hp, h1, (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le).trans_lt hm⟩
  filter_upwards [eventually_ge_atTop n₀, hpos_dir_ev,
    hks_sub_lim.eventually hfc_ev, hks_sub_lim.eventually hsb_ev, hks_sub_lim.eventually hgerm_ev,
    hback_ev, hh_ev, (goodOmega_x_off_top hω).1.eventually (valley_vel_thresholds hCB1 hCtr1 hCtr8)] with
    n hn hpd hfc hsb_m hgerm_m hback_deep hh hx_t
  rcases hx_t with ⟨hx1000, hCB_x, hK_x43, hCtr1_exp, hx_910, hp0_rad, hΦ_q, hDΦ_12, hht_half, hlog1, hWa_exp, hfinal_x, hdet_x⟩
  have hL := hlaw n hn
  obtain ⟨_, _, _, _, _, hgc_emb, _, _, _⟩ := hfc
  obtain ⟨hsb_gc, _, _⟩ := hsb_m
  obtain ⟨_, _, hper_cyl, hinj_cyl, _, hgerm_raw⟩ := hgerm_m
  have hgerm_gc : ∀ z ∈ F.goodCarrier (ks (T.sub n)),
      let k := ks (T.sub n); let Bz := (F.sec k).stepBound z; let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ, F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ, let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z; let dv := (F.sec k).energy z' - (F.sec k).energy z
        du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
        ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r := fun z hz => by
    rcases hgerm_raw z hz with ⟨_, _, hri, _, _, _, hBz2, he2, hmstep, hstep_z, germFwd, _, hg_d, _, hg_eq, _⟩
    exact ⟨hri, hBz2, he2, hmstep, hstep_z, hg_d.congr fun ζ hζ => (hg_eq ζ hζ).symm⟩
  have hfd_zero_all : ∀ z ∈ F.goodCarrier (ks (T.sub n)), ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F (ks (T.sub n)) z) (0, 0) w = matAppComplex ((F.sec (ks (T.sub n))).returnDeriv z) w :=
    fun z hz => fderiv_centeredSectionLiftStep_zero F (by
      rcases hgerm_raw z hz with ⟨_, _, _, _, _, _, hBz2, _, _, _, germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩
      exact ⟨hBz2, germFwd, hg_d, hg_eq, hg_fd⟩)
  have hD_le_32x : T.D_band n ω ≤ 32 * T.x_off n ω := by
    have := hL.2.2.2.2.1; linarith only [this, min_le_left (T.x_off n ω) (T.b_edge n ω - T.x_off n ω)]
  have hb_ge_x : T.x_off n ω + (T.D_band n ω)⁻¹ ≤ T.b_edge n ω := by
    have hD_ge : T.x_off n ω / 2 ≤ T.D_band n ω := by
      have := hL.2.2.2.1; linarith only [this, min_le_right (T.x_off n ω) (T.b_edge n ω - T.x_off n ω), hL.2.2.2.2.1, hL.2.1]
    have hDinv : (T.D_band n ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL.2.1
    linarith only [hL.2.2.2.2.1, min_le_right (T.x_off n ω) (T.b_edge n ω - T.x_off n ω), hD_ge, hDinv, hx1000]
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  have h00_law := hL.2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rcases h00_law with
    ⟨hcons0, _, hord0_raw, hhtQ0, hPQ0, hdvP0, hdvQ0, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, hsb0_raw, _, hshQ0, _, _, hinP0, hinQ0, hend0_raw, _, _, hdisk0Q, _, _, _, _, _, _, _, _⟩
  dsimp only; intro r hr c hc
  have hpd_rc := hpd r hr c hc
  rcases hL.2.2.2.2.2.2.2.2.2 r hr c hc with
    ⟨hcons, _, hord_raw, hhtQ, hPQ, hdvP, hdvQ, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, hsb_raw, _, hshQ, _, _, hinP, hinQ, hend_raw, _, _, hdiskQ, _, _, _, _, _, _, _, _⟩
  have hord0 : (T.extP_x n 0 0 ω < 0 ∧ 0 < T.extQ_x n 0 0 ω) ∨ (T.extQ_x n 0 0 ω < 0 ∧ 0 < T.extP_x n 0 0 ω) := by
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord0_raw
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hord : (T.extP_x n r c ω < 0 ∧ 0 < T.extQ_x n r c ω) ∨ (T.extQ_x n r c ω < 0 ∧ 0 < T.extP_x n r c ω) := by
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_raw
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hside : ∀ (isP : Bool),
      let k := ks (T.sub n); let v := if isP then T.axisP n ω else T.axisQ n ω
      let J0 := if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω
      let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
      let W0 := matApp (transferMat (F.sec k).returnDeriv (T.mainOrb n 0 0 ω) J0 0)
        ((Real.exp (-(T.mainH n 0 0 ω J0)) / det2 (T.mainVec n 0 0 ω J0) v) • v)
      let W := matApp (transferMat (F.sec k).returnDeriv (T.mainOrb n r c ω) J 0)
        ((Real.exp (-(T.mainH n r c ω J)) / det2 (T.mainVec n r c ω J) v) • v)
      norm2 (W - W0) ≤ Real.exp (-(85 / 10000 : ℝ) * T.x_off n ω) := fun isP => by
    let goNeg : Bool := if isP then T.pOnLeft else !T.pOnLeft
    let J0 := if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω
    let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
    let v := if isP then T.axisP n ω else T.axisQ n ω
    have hv1 : norm2 v = 1 := by
      dsimp only [v]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
      · exact hL.2.2.2.2.2.1
      · exact hL.2.2.2.2.2.2.1
    have hJ0_hi : T.x_off n ω ≤ T.mainH n 0 0 ω J0 := by
      dsimp only [J0]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
      · linarith only [(abs_le.mp hhtQ0).1, hPQ0, hb_ge_x]
      · linarith only [(abs_le.mp hhtQ0).1, hb_ge_x]
    have hJ_hi : T.x_off n ω ≤ T.mainH n r c ω J := by
      dsimp only [J]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
      · linarith only [(abs_le.mp hhtQ).1, hPQ, hb_ge_x]
      · linarith only [(abs_le.mp hhtQ).1, hb_ge_x]
    have hJ_sign : if goNeg then J0 < 0 ∧ J < 0 else 0 < J0 ∧ 0 < J := by
      dsimp only [goNeg, J0, J]
      rcases Bool.eq_false_or_eq_true isP with hp | hp <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
        simp only [hp, hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord0_raw hord_raw ⊢ <;> omega
    have hJ0_ne : J0 ≠ 0 := by rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hJ_sign <;> omega
    have hJ_ne : J ≠ 0 := by rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hJ_sign <;> omega
    obtain ⟨a0, ha0⟩ := exists_height_stop (by linarith only [hx1000]) hJ0_ne hcons0.1 (by linarith only [hJ0_hi, hx1000])
    obtain ⟨a1, ha1⟩ := exists_height_stop (by linarith only [hx1000]) hJ_ne hcons.1 (by linarith only [hJ_hi, hx1000])
    have hJ0_bt : min (T.extP_x n 0 0 ω) (T.extQ_x n 0 0 ω) ≤ J0 ∧ J0 ≤ max (T.extP_x n 0 0 ω) (T.extQ_x n 0 0 ω) := by
      dsimp only [J0]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
        simp only [hp, hpo, Bool.false_eq_true, ↓reduceIte] at hord0_raw ⊢ <;> omega
    have hJ_bt : min (T.extP_x n r c ω) (T.extQ_x n r c ω) ≤ J ∧ J ≤ max (T.extP_x n r c ω) (T.extQ_x n r c ω) := by
      dsimp only [J]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
        simp only [hp, hpo, Bool.false_eq_true, ↓reduceIte] at hord_raw ⊢ <;> omega
    have hdv0 : 1 / Real.sqrt 2 ≤ det2 (T.mainVec n 0 0 ω J0) v := by
      dsimp only [J0, v]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact hdvP0; exact hdvQ0
    have hdv1 : 1 / Real.sqrt 2 ≤ det2 (T.mainVec n r c ω J) v := by
      dsimp only [J, v]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact hdvP; exact hdvQ
    have hin0 : ∀ t : ℤ, min 0 J0 ≤ t → t ≤ max 0 J0 → 0 ≤ T.mainH n 0 0 ω t ∧
        ∀ s : ℤ, min J0 t ≤ s → s ≤ max J0 t → T.mainH n 0 0 ω t ≤ 2 * T.mainH n 0 0 ω s + T.x_off n ω / 12 + C_B := by
      dsimp only [J0]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact hinP0; exact hinQ0
    have hin1 : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → 0 ≤ T.mainH n r c ω t ∧
        ∀ s : ℤ, min J t ≤ s → s ≤ max J t → T.mainH n r c ω t ≤ 2 * T.mainH n r c ω s + T.x_off n ω / 12 + C_B := by
      dsimp only [J]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact hinP; exact hinQ
    have hDinv : (T.D_band n ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL.2.1
    have hQ0_hi : ∀ s : ℤ, min (T.extQ_x n 0 0 ω) 0 ≤ s → s ≤ max (T.extQ_x n 0 0 ω) 0 →
        T.mainH n 0 0 ω s + T.x_off n ω ≤ 66 * T.x_off n ω + 2 * C_B := fun s hs1 hs2 => by
      have hsh := (hshQ0 s (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord0_raw <;> omega)
        (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord0_raw <;> omega)).1
      linarith only [hsh, (abs_le.mp hhtQ0).2, hL.2.2.2.1, hD_le_32x, hDinv, hCB1, hx1000]
    have hQ1_hi : ∀ s : ℤ, min (T.extQ_x n r c ω) 0 ≤ s → s ≤ max (T.extQ_x n r c ω) 0 →
        T.mainH n r c ω s + T.x_off n ω ≤ 66 * T.x_off n ω + 2 * C_B := fun s hs1 hs2 => by
      have hsh := (hshQ s (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_raw <;> omega)
        (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_raw <;> omega)).1
      linarith only [hsh, (abs_le.mp hhtQ).2, hL.2.2.2.1, hD_le_32x, hDinv, hCB1, hx1000]
    by_cases hfar : if goNeg then a0 ≤ a1 else a1 ≤ a0
    · exact valley_vel_one_side_of_stop_ge F (x := T.x_off n ω) (C_B := C_B) (W_const := ((M_idx + 1 : ℕ) : ℝ))
        (C_tr1 := C_tr1) (C_tr8 := C_tr8) (goNeg := goNeg) hC hh.1 hh.2.1 hh.2.2 hC₁ hCB1 hW1 hCtr1 hCtr8 hx1000
        (fun z hz => (hgc_emb z hz).1) hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
        (fun t => hfd_zero_all _ (hcons.2 t).1) hcons0 hcons hv1 hdv0 hdv1 hord0 hord hJ0_bt hJ_bt hJ_sign hJ_hi
        hin0 (fun t ht1 ht2 => (hin1 t ht1 ht2).1) hQ0_hi (fun t => (hsb0_raw t).1) (fun t => (hsb_raw t).1)
        hend0_raw hend_raw hdisk0Q (fun orb0 H0 e0 o1 o2 u1 u2 m hu => htr1_all _ orb0 H0 e0 o1 o2 u1 u2 m hu)
        (fun orb0 H0 e0 o1 o2 u1 u2 m hu => htr8_all _ orb0 H0 e0 o1 o2 u1 u2 m hu)
        ha0 ha1 hfar hpd_rc.1 hpd_rc.2.1 hpd_rc.2.2
        ⟨hCB_x, hK_x43, hCtr1_exp, hx_910, hp0_rad, hΦ_q, hDΦ_12, hht_half, hlog1, hWa_exp, hfinal_x⟩
    · have hfar' : if goNeg then a1 ≤ a0 else a0 ≤ a1 := by
        rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hfar ⊢ <;> omega
      have hJ_sign' : if goNeg then J < 0 ∧ J0 < 0 else 0 < J ∧ 0 < J0 := by
        rcases Bool.eq_false_or_eq_true goNeg with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hJ_sign ⊢ <;> exact hJ_sign.symm
      have hpos' : ∃ m_z : ℤ, norm2 (F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0) + (m_z : ℝ) -
          F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0),
          (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0) - (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0)) ≤
          Real.exp (-(999 / 1000 : ℝ) * T.x_off n ω) := by
        obtain ⟨m_z, hm⟩ := hpd_rc.2.1; refine ⟨-m_z, ?_⟩; rw [← norm2_neg_eq]
        convert hm using 2; ext <;> simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] <;> ring
      have hres := valley_vel_one_side_of_stop_ge F (x := T.x_off n ω) (C_B := C_B) (W_const := ((M_idx + 1 : ℕ) : ℝ))
        (C_tr1 := C_tr1) (C_tr8 := C_tr8) (goNeg := goNeg) hC hh.1 hh.2.1 hh.2.2 hC₁ hCB1 hW1 hCtr1 hCtr8 hx1000
        (fun z hz => (hgc_emb z hz).1) hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
        (fun t => hfd_zero_all _ (hcons0.2 t).1) hcons hcons0 hv1 hdv1 hdv0 hord hord0 hJ_bt hJ0_bt hJ_sign' hJ0_hi
        hin1 (fun t ht1 ht2 => (hin0 t ht1 ht2).1) hQ1_hi (fun t => (hsb_raw t).1) (fun t => (hsb0_raw t).1)
        hend_raw hend0_raw hdiskQ (fun orb0 H0 e0 o1 o2 u1 u2 m hu => htr1_all _ orb0 H0 e0 o1 o2 u1 u2 m hu)
        (fun orb0 H0 e0 o1 o2 u1 u2 m hu => htr8_all _ orb0 H0 e0 o1 o2 u1 u2 m hu)
        ha1 ha0 hfar' hpd_rc.1.symm hpos' (by rw [norm2_sub_comm]; exact hpd_rc.2.2)
        ⟨hCB_x, hK_x43, hCtr1_exp, hx_910, hp0_rad, hΦ_q, hDΦ_12, hht_half, hlog1, hWa_exp, hfinal_x⟩
      dsimp only at hres ⊢; rwa [norm2_sub_comm]
  have hWP_diff := hside true; have hWQ_diff := hside false
  simp only [Bool.false_eq_true, ↓reduceIte] at hWP_diff hWQ_diff
  have hWQ_bd := valley_vel_poly_norm_bound hCB1 (by linarith only [hx1000]) hcons hL.2.2.2.2.2.2.1 hdvQ
    (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_raw <;> omega)
    (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_raw <;> omega)
    hord (fun t ht1 ht2 => (hinQ t ht1 ht2).1) (fun t => (hsb_raw t).1) hend_raw
    (fun orb0 H0 e0 o1 o2 u1 u2 m hu => htr1_all _ orb0 H0 e0 o1 o2 u1 u2 m hu)
  have hW0P_bd := valley_vel_poly_norm_bound hCB1 (by linarith only [hx1000]) hcons0 hL.2.2.2.2.2.1 hdvP0
    (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord0_raw <;> omega)
    (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord0_raw <;> omega)
    hord0 (fun t ht1 ht2 => (hinP0 t ht1 ht2).1) (fun t => (hsb0_raw t).1) hend0_raw
    (fun orb0 H0 e0 o1 o2 u1 u2 m hu => htr1_all _ orb0 H0 e0 o1 o2 u1 u2 m hu)
  refine ⟨hpd_rc.1, hpd_rc.2.1, hpd_rc.2.2, hWP_diff, hWQ_diff, ?_⟩
  have hsplit : ∀ a b c d : ℝ × ℝ, det2 a b - det2 c d = det2 (a - c) b + det2 c (b - d) := fun a b c d => by
    unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  rw [hsplit]
  have ht1 := (abs_det2_le_mul_norm2 _ _).trans (mul_le_mul hWP_diff hWQ_bd (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  have ht2 := (abs_det2_le_mul_norm2 _ _).trans (mul_le_mul hW0P_bd hWQ_diff (Real.sqrt_nonneg _) (by positivity))
  refine (abs_add_le _ _).trans ?_
  linarith only [ht1, ht2, hdet_x]

end

end SmallParameterStandardMap.R22.Step6
