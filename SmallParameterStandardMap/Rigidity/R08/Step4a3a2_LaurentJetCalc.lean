module

public import SmallParameterStandardMap.Rigidity.R08.Step4a3a1_LaurentCF

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4a3a2, `≤ 600` lines): Formal Laurent `coeff 2` of `jetScalar`

Proves `exists_laurent_jetScalar_coeff_two` (`R08` L131–151): for any `n > 0`, field `F` of
characteristic zero, and formal Laurent series `m_i = α_i X⁻¹ + 2 + O(X)`, `g_i = O(1)`,
`j_i = -α_i X⁻¹ + 0 + O(X)` with `α_i ≠ 0`, there exist formal Laurent eigenvalue `lam`
(`ord = n`) and normalized eigen-solutions `(y, w)` whose `jetScalar` has
`coeff 2 = ∑ i : Fin n, 2 / (α i) ^ 2`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Matrix HahnSeries
open scoped BigOperators LaurentSeries

section FormalJetScalar

private lemma prev_succ_eq_n_iff {n : ℕ} (hn : 0 < n) (k : Fin n) :
    ((finNext hn).symm k).val + 1 = n ↔ k.val = 0 := by
  by_cases hk : k.val = 0
  · simp [finNext, hk, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  · simp only [hk, iff_false, finNext, Equiv.coe_fn_symm_mk]
    rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k.val - 1 < n)]
    omega

private lemma coeff_two_inv_eq_C {F : Type*} [Field F] :
    ((2 : F⸨X⸩)⁻¹) = HahnSeries.C ((2 : F)⁻¹) := by
  rw [show (2 : F⸨X⸩) = HahnSeries.C (2 : F) from (map_ofNat (HahnSeries.C : F →+* F⸨X⸩) 2).symm,
    ← map_inv₀ (HahnSeries.C : F →+* F⸨X⸩)]

/-- Main formal Laurent series theorem (`R08` L131–151). -/
theorem exists_laurent_jetScalar_coeff_two {n : ℕ} (hn : 0 < n)
    {F : Type*} [Field F] [CharZero F]
    (m g j : Fin n → F⸨X⸩) (α : Fin n → F) (hα : ∀ i, α i ≠ 0)
    (hm_ord : ∀ i, HasOrderGe (m i) (-1))
    (hm_m1 : ∀ i, (m i).coeff (-1) = α i)
    (hm_0 : ∀ i, (m i).coeff 0 = 2)
    (hg_ord : ∀ i, HasOrderGe (g i) 0)
    (hj_ord : ∀ i, HasOrderGe (j i) (-1))
    (hj_m1 : ∀ i, (j i).coeff (-1) = -(α i))
    (hj_0 : ∀ i, (j i).coeff 0 = 0) :
    ∃ (lam : F⸨X⸩) (y w : Fin n → F⸨X⸩),
      lam ≠ 0 ∧ lam ≠ lam⁻¹ ∧
      lam + lam⁻¹ = (cyclicMonodromy m).trace ∧
      (cyclicOp hn m 1).det ≠ 0 ∧
      (cyclicOp hn m (lam ^ 2)).det ≠ 0 ∧
      cyclicOp hn m lam *ᵥ y = 0 ∧
      cyclicOp hn m lam⁻¹ *ᵥ w = 0 ∧
      cyclicState hn lam⁻¹ w ⟨0, hn⟩ 0 * cyclicState hn lam y ⟨0, hn⟩ 1 -
        cyclicState hn lam⁻¹ w ⟨0, hn⟩ 1 * cyclicState hn lam y ⟨0, hn⟩ 0 = 1 ∧
      (jetScalar hn m g j lam y w).coeff 2 = ∑ i : Fin n, 2 / (α i) ^ 2 := by
  -- 1. Solve `r_i * (m_i - r_{i+1}) = 1` and `s_i * (m_i - s_{i-1}) = 1`
  obtain ⟨r, hr_ord, hr_c1, hr_c2, hr_eq⟩ :=
    exists_continued_fraction_series (finNext hn) m α hα hm_ord hm_m1 hm_0
  obtain ⟨s, hs_ord, hs_c1, _, hs_eq⟩ :=
    exists_continued_fraction_series (finNext hn).symm m α hα hm_ord hm_m1 hm_0
  have hr_ne : ∀ i, r i ≠ 0 := fun i =>
    hasOrderGe_ne_zero_of_coeff_ne (by rw [hr_c1 i]; exact inv_ne_zero (hα i))
  have hs_ne : ∀ i, s i ≠ 0 := fun i =>
    hasOrderGe_ne_zero_of_coeff_ne (by rw [hs_c1 i]; exact inv_ne_zero (hα i))
  -- 2. Define `lam = ∏ r_i`, `lam_s = ∏ s_i`, and eigen-vectors `y`, `w_raw`
  let lam : F⸨X⸩ := ∏ i : Fin n, r i
  let lam_s : F⸨X⸩ := ∏ i : Fin n, s i
  have hlam_ord := hasOrderGe_finset_prod Finset.univ r (fun _ => (1 : ℤ)) (fun i _ => hr_ord i)
  have hlams_ord := hasOrderGe_finset_prod Finset.univ s (fun _ => (1 : ℤ)) (fun i _ => hs_ord i)
  have hsum1 : ∑ _i : Fin n, (1 : ℤ) = (n : ℤ) := by simp
  rw [hsum1] at hlam_ord hlams_ord
  have hlam_lead_ne : lam.coeff (n : ℤ) ≠ 0 := by
    rw [hlam_ord.2]; exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [hr_c1 i]; exact inv_ne_zero (hα i)
  have hlams_lead_ne : lam_s.coeff (n : ℤ) ≠ 0 := by
    rw [hlams_ord.2]; exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [hs_c1 i]; exact inv_ne_zero (hα i)
  have hlam_ne : lam ≠ 0 := hasOrderGe_ne_zero_of_coeff_ne hlam_lead_ne
  have hlams_ne : lam_s ≠ 0 := hasOrderGe_ne_zero_of_coeff_ne hlams_lead_ne
  have hlam_inv_ord := hasOrderGe_inv hlam_ord.1 hlam_lead_ne
  have hlam_ne_inv : lam ≠ lam⁻¹ := fun h => by
    have h0 : lam.coeff (-(n : ℤ)) = 0 := hlam_ord.1 (-(n : ℤ)) (by omega)
    rw [h, hlam_inv_ord.2] at h0
    exact inv_ne_zero hlam_lead_ne h0
  let y : Fin n → F⸨X⸩ := fun k =>
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ k.val), r j
  have hy_ne : ∀ k, y k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr fun j _ => hr_ne j
  have hy_next : ∀ k : Fin n,
      (if k.val + 1 = n then lam else 1) * y (finNext hn k) = r (finNext hn k) * y k := fun k => by
    by_cases hlast : k.val + 1 = n
    · have hfn : finNext hn k = ⟨0, hn⟩ := Fin.ext (by simp [finNext, hlast])
      rw [ite_eq_left hlast, hfn]
      have hy0 : y ⟨0, hn⟩ = 1 := by
        dsimp only [y]
        have : Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ 0) = ∅ := by
          ext j; simp; omega
        rw [this, Finset.prod_empty]
      have hsplit : (Finset.univ : Finset (Fin n)) =
          insert ⟨0, hn⟩ (Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ k.val)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases hj0 : j.val = 0
        · left; exact Fin.ext hj0
        · right; omega
      rw [hy0, mul_one]; dsimp only [lam, y]
      conv_lhs => rw [hsplit]
      rw [Finset.prod_insert (by simp)]
    · have hfn : (finNext hn k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right hlast, one_mul]
      have hsplit : Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ (finNext hn k).val) =
          insert (finNext hn k) (Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ k.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hfn]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hje : j.val = k.val + 1
          · left; exact Fin.ext (by omega)
          · right; omega
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by omega, by rw [hfn]⟩
          · exact ⟨h1, by omega⟩
      dsimp only [y]
      rw [hsplit, Finset.prod_insert (by simp [Fin.lt_def, hfn])]
  have hy_prev : ∀ k : Fin n,
      (if k.val = 0 then lam⁻¹ else 1) * y ((finNext hn).symm k) = (r k)⁻¹ * y k := fun k => by
    have h := hy_next ((finNext hn).symm k)
    rw [Equiv.apply_symm_apply] at h
    by_cases hk0 : k.val = 0
    · have hlast : ((finNext hn).symm k).val + 1 = n := (prev_succ_eq_n_iff hn k).mpr hk0
      rw [ite_eq_left hlast] at h; rw [ite_eq_left hk0]
      have hlam_c : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne
      have hr_c : r k * (r k)⁻¹ = 1 := mul_inv_cancel₀ (hr_ne k)
      linear_combination -(r k)⁻¹ * lam⁻¹ * h - y ((finNext hn).symm k) * lam⁻¹ * hr_c +
        y k * (r k)⁻¹ * hlam_c
    · have hlast : ¬ ((finNext hn).symm k).val + 1 = n := fun hc => hk0 ((prev_succ_eq_n_iff hn k).mp hc)
      rw [ite_eq_right hlast, one_mul] at h; rw [ite_eq_right hk0, one_mul]
      have hr_c : (r k)⁻¹ * r k = 1 := inv_mul_cancel₀ (hr_ne k)
      linear_combination -(r k)⁻¹ * h - y ((finNext hn).symm k) * hr_c
  have hy_ker : cyclicOp hn m lam *ᵥ y = 0 := funext fun k => by
    rw [cyclicOp_mulVec, hy_next k, hy_prev k]; simp only [Pi.zero_apply]
    have hinv : (r k)⁻¹ = m k - r (finNext hn k) := inv_eq_of_mul_eq_one_right (hr_eq k)
    rw [hinv]; ring
  -- 3. Construct `w_raw` with multiplier `lam_s⁻¹` and prove `lam_s = lam`
  let w_raw : Fin n → F⸨X⸩ := fun k => ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), (s j)⁻¹
  have hw_raw_next : ∀ k : Fin n,
      (if k.val + 1 = n then lam_s⁻¹ else 1) * w_raw (finNext hn k) = (s k)⁻¹ * w_raw k := fun k => by
    by_cases hlast : k.val + 1 = n
    · have hfn : finNext hn k = ⟨0, hn⟩ := Fin.ext (by simp [finNext, hlast])
      rw [ite_eq_left hlast, hfn]
      have hw0 : w_raw ⟨0, hn⟩ = 1 := by
        dsimp only [w_raw]
        have : Finset.univ.filter (fun j : Fin n => j.val < 0) = ∅ := by ext j; simp
        rw [this, Finset.prod_empty]
      have hsplit : (Finset.univ : Finset (Fin n)) =
          insert k (Finset.univ.filter (fun j : Fin n => j.val < k.val)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases hjk : j.val = k.val
        · left; exact Fin.ext hjk
        · right; omega
      rw [hw0, mul_one]; dsimp only [lam_s, w_raw]
      rw [← Finset.prod_inv_distrib]
      conv_lhs => rw [hsplit]
      rw [Finset.prod_insert (by simp)]
    · have hfn : (finNext hn k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right hlast, one_mul]
      have hsplit : Finset.univ.filter (fun j : Fin n => j.val < (finNext hn k).val) =
          insert k (Finset.univ.filter (fun j : Fin n => j.val < k.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hfn]
        constructor
        · intro hlt
          by_cases hjk : j.val = k.val
          · left; exact Fin.ext hjk
          · right; omega
        · rintro (rfl | hlt) <;> omega
      dsimp only [w_raw]
      rw [hsplit, Finset.prod_insert (by simp)]
  have hw_raw_prev : ∀ k : Fin n,
      (if k.val = 0 then lam_s else 1) * w_raw ((finNext hn).symm k) =
        s ((finNext hn).symm k) * w_raw k := fun k => by
    have h := hw_raw_next ((finNext hn).symm k)
    rw [Equiv.apply_symm_apply] at h
    by_cases hk0 : k.val = 0
    · have hlast : ((finNext hn).symm k).val + 1 = n := (prev_succ_eq_n_iff hn k).mpr hk0
      rw [ite_eq_left hlast] at h; rw [ite_eq_left hk0]
      have hl_c : lam_s * lam_s⁻¹ = 1 := mul_inv_cancel₀ hlams_ne
      have hs_c : s ((finNext hn).symm k) * (s ((finNext hn).symm k))⁻¹ = 1 :=
        mul_inv_cancel₀ (hs_ne _)
      linear_combination -lam_s * s ((finNext hn).symm k) * h -
        w_raw ((finNext hn).symm k) * lam_s * hs_c + w_raw k * s ((finNext hn).symm k) * hl_c
    · have hlast : ¬ ((finNext hn).symm k).val + 1 = n := fun hc => hk0 ((prev_succ_eq_n_iff hn k).mp hc)
      rw [ite_eq_right hlast, one_mul] at h; rw [ite_eq_right hk0, one_mul]
      have hs_c : s ((finNext hn).symm k) * (s ((finNext hn).symm k))⁻¹ = 1 :=
        mul_inv_cancel₀ (hs_ne _)
      linear_combination -s ((finNext hn).symm k) * h - w_raw ((finNext hn).symm k) * hs_c
  have hw_raw_ker : cyclicOp hn m lam_s⁻¹ *ᵥ w_raw = 0 := funext fun k => by
    rw [cyclicOp_mulVec, hw_raw_next k, inv_inv, hw_raw_prev k]; simp only [Pi.zero_apply]
    have hinv : (s k)⁻¹ = m k - s ((finNext hn).symm k) := inv_eq_of_mul_eq_one_right (hs_eq k)
    rw [hinv]; ring
  -- 4. Compute trace `lam + lam⁻¹ = (cyclicMonodromy m).trace` and deduce `lam_s = lam`
  have hM_det : (cyclicMonodromy m).det = 1 := by
    have hpre : ∀ k : ℕ, (hk : k ≤ n) → (cyclicMonoPrefix m k hk).det = 1 := by
      intro k; induction k with
      | zero => intro _; simp [cyclicMonoPrefix]
      | succ k ih =>
        intro hk; rw [cyclicMonoPrefix, Matrix.det_mul, ih (Nat.le_of_succ_le hk), mul_one,
          Matrix.det_fin_two]; simp [stepMat]
    exact hpre n le_rfl
  have heig_tr : ∀ (μ : F⸨X⸩) (v : Fin 2 → F⸨X⸩), μ ≠ 0 → v ≠ 0 →
      cyclicMonodromy m *ᵥ v = μ • v → μ + μ⁻¹ = (cyclicMonodromy m).trace := by
    intro μ v hμ0 hv0 hv
    have hchar : (cyclicMonodromy m - μ • 1).det = 0 := by
      by_contra hdet
      have h0 : (cyclicMonodromy m - μ • 1) *ᵥ v = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
      have hv_eq : v = 0 := by
        have := congrArg ((cyclicMonodromy m - μ • 1)⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      exact hv0 hv_eq
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [Matrix.det_fin_two] at hchar
    rw [Matrix.det_fin_two] at hM_det
    rw [Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, h01, h10, mul_zero, mul_one, sub_zero] at hchar
    have h1 : μ ^ 2 - (cyclicMonodromy m 0 0 + cyclicMonodromy m 1 1) * μ + 1 = 0 := by
      linear_combination hchar - hM_det
    have h2 : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0
    have h3 : (μ + μ⁻¹ - (cyclicMonodromy m 0 0 + cyclicMonodromy m 1 1)) * μ = 0 := by
      linear_combination h1 + h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hμ0)
  have hy_ev := (cyclicOp_ker_to_eigenvector hn m hlam_ne hy_ker).2
  have hw_raw_ev := (cyclicOp_ker_to_eigenvector hn m (inv_ne_zero hlams_ne) hw_raw_ker).2
  have hy_st_ne : cyclicState hn lam y ⟨0, hn⟩ ≠ 0 := fun h0 => by
    have h := congrFun h0 0
    simp only [cyclicState, Matrix.cons_val_zero, Pi.zero_apply] at h
    exact hy_ne ⟨0, hn⟩ h
  have hw_st_ne : cyclicState hn lam_s⁻¹ w_raw ⟨0, hn⟩ ≠ 0 := fun h0 => by
    have h := congrFun h0 0
    simp only [cyclicState, Matrix.cons_val_zero, Pi.zero_apply] at h
    have hw0 : w_raw ⟨0, hn⟩ = 1 := by
      dsimp only [w_raw]
      have : Finset.univ.filter (fun j : Fin n => j.val < 0) = ∅ := by ext j; simp
      rw [this, Finset.prod_empty]
    rw [hw0] at h; exact one_ne_zero h
  have htr_lam : lam + lam⁻¹ = (cyclicMonodromy m).trace :=
    heig_tr lam _ hlam_ne hy_st_ne hy_ev
  have htr_lams : lam_s⁻¹ + lam_s = (cyclicMonodromy m).trace := by
    simpa only [inv_inv] using heig_tr lam_s⁻¹ _ (inv_ne_zero hlams_ne) hw_st_ne hw_raw_ev
  have hlams_eq : lam_s = lam := by
    have hfac : (lam_s - lam) * (lam_s - lam⁻¹) = 0 := by
      have h1 : lam_s + lam_s⁻¹ = lam + lam⁻¹ := by linear_combination htr_lams - htr_lam
      have h2 := congrArg (· * lam_s) h1
      rw [add_mul, inv_mul_cancel₀ hlams_ne] at h2
      have h3 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne
      linear_combination h2 + h3
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have heq : lam_s = lam⁻¹ := sub_eq_zero.mp h
      have h0 : lam_s.coeff (-(n : ℤ)) = 0 := hlams_ord.1 (-(n : ℤ)) (by omega)
      rw [heq, hlam_inv_ord.2] at h0
      exact inv_ne_zero hlam_lead_ne h0
  rw [hlams_eq] at hw_raw_ker hw_raw_next hw_raw_prev
  -- 5. Normalize `w := c_w • w_raw` so the Wronskian is `1` and compute `p_k = y_k * w_k`
  let oneSubRS : Fin n → F⸨X⸩ := fun k => 1 - r k * s ((finNext hn).symm k)
  have honeSubRS_props : ∀ k, HasOrderGe (oneSubRS k) 0 ∧ (oneSubRS k).coeff 0 = 1 ∧ (oneSubRS k).coeff 1 = 0 := fun k => by
    have hprod : HasOrderGe (r k * s ((finNext hn).symm k)) 2 :=
      hasOrderGe_mul (hr_ord k) (hs_ord ((finNext hn).symm k))
    refine ⟨hasOrderGe_sub hasOrderGe_one (hasOrderGe_mono hprod (by omega)), ?_, ?_⟩
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl, hprod 0 (by omega), sub_zero]
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_right (by omega : (1 : ℤ) ≠ 0),
        hprod 1 (by omega), sub_zero]
  have honeSubRS_ne : ∀ k, oneSubRS k ≠ 0 := fun k =>
    hasOrderGe_ne_zero_of_coeff_ne (by rw [(honeSubRS_props k).2.1]; exact one_ne_zero)
  let c_w : F⸨X⸩ := r ⟨0, hn⟩ * (oneSubRS ⟨0, hn⟩)⁻¹
  let w : Fin n → F⸨X⸩ := fun k => c_w * w_raw k
  have hw_ker : cyclicOp hn m lam⁻¹ *ᵥ w = 0 := by
    change cyclicOp hn m lam⁻¹ *ᵥ (c_w • w_raw) = 0
    rw [Matrix.mulVec_smul, hw_raw_ker, smul_zero]
  have hw_prev : ∀ k : Fin n, (if k.val = 0 then lam else 1) * w ((finNext hn).symm k) =
      s ((finNext hn).symm k) * w k := fun k => by
    dsimp only [w]; linear_combination c_w * hw_raw_prev k
  have hwr0 : cyclicState hn lam⁻¹ w ⟨0, hn⟩ 0 * cyclicState hn lam y ⟨0, hn⟩ 1 -
      cyclicState hn lam⁻¹ w ⟨0, hn⟩ 1 * cyclicState hn lam y ⟨0, hn⟩ 0 = 1 := by
    have hy0 : y ⟨0, hn⟩ = 1 := by
      dsimp only [y]
      have : Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ 0) = ∅ := by ext j; simp; omega
      rw [this, Finset.prod_empty]
    have hw0 : w_raw ⟨0, hn⟩ = 1 := by
      dsimp only [w_raw]
      have : Finset.univ.filter (fun j : Fin n => j.val < 0) = ∅ := by ext j; simp
      rw [this, Finset.prod_empty]
    have hpy0 := hy_prev ⟨0, hn⟩; simp only [↓reduceIte, hy0, mul_one] at hpy0
    have hpw0 := hw_prev ⟨0, hn⟩; simp only [↓reduceIte] at hpw0
    simp only [cyclicState, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, inv_inv]
    rw [hpy0, hpw0, hy0]; dsimp only [w]; rw [hw0, mul_one]
    have h1 : c_w * (r ⟨0, hn⟩)⁻¹ - s ((finNext hn).symm ⟨0, hn⟩) * c_w * 1 =
        (oneSubRS ⟨0, hn⟩)⁻¹ * (oneSubRS ⟨0, hn⟩) := by
      dsimp only [c_w, oneSubRS]
      have hrc : r ⟨0, hn⟩ * (r ⟨0, hn⟩)⁻¹ = 1 := mul_inv_cancel₀ (hr_ne ⟨0, hn⟩)
      linear_combination (oneSubRS ⟨0, hn⟩)⁻¹ * hrc
    rw [h1, inv_mul_cancel₀ (honeSubRS_ne ⟨0, hn⟩)]
  -- 6. Wronskian invariance along the orbit gives `p_k = y_k * w_k = r_k * (1 - r_k s_{k-1})⁻¹`
  have hp_eq : ∀ k : Fin n, y k * w k = r k * (oneSubRS k)⁻¹ := fun k => by
    have hwy_k : cyclicState hn lam⁻¹ w k 0 * cyclicState hn lam y k 1 -
        cyclicState hn lam⁻¹ w k 1 * cyclicState hn lam y k 0 = 1 := by
      have hpy : cyclicMonoPrefix m k.val (le_of_lt k.isLt) *ᵥ cyclicState hn lam y ⟨0, hn⟩ =
          cyclicState hn lam y k := by
        simpa using (cyclicOp_ker_to_eigenvector hn m hlam_ne hy_ker).1 k.val k.isLt
      have hpw : cyclicMonoPrefix m k.val (le_of_lt k.isLt) *ᵥ cyclicState hn lam⁻¹ w ⟨0, hn⟩ =
          cyclicState hn lam⁻¹ w k := by
        simpa using (cyclicOp_ker_to_eigenvector hn m (inv_ne_zero hlam_ne) hw_ker).1 k.val k.isLt
      have hpre_det : (cyclicMonoPrefix m k.val (le_of_lt k.isLt)).det = 1 := by
        have hgen : ∀ l : ℕ, (hl : l ≤ n) → (cyclicMonoPrefix m l hl).det = 1 := by
          intro l; induction l with
          | zero => intro _; simp [cyclicMonoPrefix]
          | succ l ih =>
            intro hl; rw [cyclicMonoPrefix, Matrix.det_mul, ih (Nat.le_of_succ_le hl), mul_one,
              Matrix.det_fin_two]; simp [stepMat]
        exact hgen k.val (le_of_lt k.isLt)
      set P := cyclicMonoPrefix m k.val (le_of_lt k.isLt)
      set v0 := cyclicState hn lam y ⟨0, hn⟩
      set z0 := cyclicState hn lam⁻¹ w ⟨0, hn⟩
      rw [← hpy, ← hpw]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [Matrix.det_fin_two] at hpre_det
      linear_combination (z0 0 * v0 1 - z0 1 * v0 0) * hpre_det + hwr0
    have hst_y : cyclicState hn lam y k 0 = y k ∧ cyclicState hn lam y k 1 = (r k)⁻¹ * y k := by
      refine ⟨rfl, ?_⟩
      simp only [cyclicState, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hy_prev k
    have hst_w : cyclicState hn lam⁻¹ w k 0 = w k ∧ cyclicState hn lam⁻¹ w k 1 = s ((finNext hn).symm k) * w k := by
      refine ⟨rfl, ?_⟩
      simp only [cyclicState, Matrix.cons_val_one, Matrix.cons_val_zero, inv_inv]
      exact hw_prev k
    rw [hst_y.1, hst_y.2, hst_w.1, hst_w.2] at hwy_k
    have hfac : y k * w k * (oneSubRS k) = r k := by
      dsimp only [oneSubRS]
      have hrc : r k * (r k)⁻¹ = 1 := mul_inv_cancel₀ (hr_ne k)
      linear_combination r k * hwy_k - y k * w k * hrc
    have := congrArg (· * (oneSubRS k)⁻¹) hfac
    rw [mul_assoc, mul_inv_cancel₀ (honeSubRS_ne k), mul_one] at this
    exact this
  let p : Fin n → F⸨X⸩ := fun k => y k * w k
  have hp_ord : ∀ k, HasOrderGe (p k) 1 ∧ (p k).coeff 1 = (α k)⁻¹ ∧ (p k).coeff 2 = -2 * (α k)⁻¹ ^ 2 := fun k => by
    have hinv := hasOrderGe_inv_unit_one_zero (honeSubRS_props k).1 (honeSubRS_props k).2.1 (honeSubRS_props k).2.2
    have hpe : p k = r k * (oneSubRS k)⁻¹ := hp_eq k
    rw [hpe]
    refine ⟨by simpa using hasOrderGe_mul (hr_ord k) hinv.1, ?_, ?_⟩
    · have h := laurent_coeff_mul_leading (hr_ord k) hinv.1
      rw [add_zero, hr_c1 k, hinv.2.1, mul_one] at h; exact h
    · have h := laurent_coeff_mul_subleading (hr_ord k) hinv.1
      rw [show (1 : ℤ) + 0 + 1 = 2 by omega, show (0 : ℤ) + 1 = 1 by omega,
        show (1 : ℤ) + 1 = 2 by omega, hinv.2.1, hinv.2.2, hr_c2 k, mul_zero, zero_add, mul_one] at h
      exact h
  -- 7. Invertibility of `cyclicOp 1` and `cyclicOp (lam^2)`
  have hlam_ne1 : lam ≠ 1 := fun h1 => by
    have h0 : lam.coeff 0 = 0 := hlam_ord.1 0 (by omega)
    rw [h1, HahnSeries.coeff_one, ite_eq_left rfl] at h0; exact one_ne_zero h0
  have hlam_sq : lam ^ 2 + lam + 1 ≠ 0 := fun h => by
    have h2 : HasOrderGe (lam ^ 2) (2 * (n : ℤ)) := by
      rw [sq]; simpa [two_mul] using hasOrderGe_mul hlam_ord.1 hlam_ord.1
    have h0 := congrArg (fun f : F⸨X⸩ => f.coeff 0) h
    have hlam0 : lam.coeff 0 = 0 := hlam_ord.1 0 (by omega)
    have h20 : (lam ^ 2).coeff 0 = 0 := h2 0 (by omega)
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, h20, hlam0,
      HahnSeries.coeff_one, ite_eq_left rfl, zero_add, zero_add, HahnSeries.coeff_zero] at h0
    exact one_ne_zero h0
  have hdet12 := cyclicOp_one_and_sq_det_ne_zero hn m hlam_ne htr_lam.symm hlam_ne1 hlam_sq
  -- 8. Order bounds `ord(u_i) ≥ 2` and `ord(h_i) ≥ 2` (`h_i = a_i / y_i^2`)
  let u : Fin n → F⸨X⸩ := (cyclicOp hn m 1)⁻¹ *ᵥ (fun k => g k * p k)
  let a : Fin n → F⸨X⸩ := (cyclicOp hn m (lam ^ 2))⁻¹ *ᵥ (fun k => g k * y k ^ 2 / 2)
  have hu_eq : cyclicOp hn m 1 *ᵥ u = fun k => g k * p k := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet12.1),
      Matrix.one_mulVec]
  have ha_eq : cyclicOp hn m (lam ^ 2) *ᵥ a = fun k => g k * y k ^ 2 / 2 := by
    dsimp only [a]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet12.2),
      Matrix.one_mulVec]
  have hu_ord : ∀ i, HasOrderGe (u i) 2 := by
    by_contra hnot
    obtain ⟨k, hk2, hall, i₀, hi₀⟩ := exists_min_order_lt u 2 hnot
    have heq := congrFun hu_eq i₀
    rw [cyclicOp_mulVec] at heq
    have hcoeff := congrArg (fun f : F⸨X⸩ => f.coeff (k - 1)) heq
    simp only [ite_self, one_mul, inv_one, HahnSeries.coeff_sub, HahnSeries.coeff_add] at hcoeff
    have h1 : (u (finNext hn i₀)).coeff (k - 1) = 0 := hall (finNext hn i₀) (k - 1) (by omega)
    have h2 : (u ((finNext hn).symm i₀)).coeff (k - 1) = 0 := hall ((finNext hn).symm i₀) (k - 1) (by omega)
    have h3 : (m i₀ * u i₀).coeff (k - 1) = α i₀ * (u i₀).coeff k := by
      have h := laurent_coeff_mul_leading (hm_ord i₀) (hall i₀)
      rw [show (-1 : ℤ) + k = k - 1 by omega, hm_m1 i₀] at h; exact h
    have h4 : (g i₀ * p i₀).coeff (k - 1) = 0 := by
      have hgp : HasOrderGe (g i₀ * p i₀) 1 := by simpa using hasOrderGe_mul (hg_ord i₀) (hp_ord i₀).1
      exact hgp (k - 1) (by omega)
    rw [h1, h2, h3, h4] at hcoeff
    have hprod0 : α i₀ * (u i₀).coeff k = 0 := by linear_combination -hcoeff
    exact hi₀ ((mul_eq_zero.mp hprod0).resolve_left (hα i₀))
  let h : Fin n → F⸨X⸩ := fun i => a i * (y i ^ 2)⁻¹
  have hh_eq : ∀ i : Fin n, h ((finNext hn).symm i) - m i * (r i) ^ 2 * h i +
      (r i) ^ 2 * (r (finNext hn i)) ^ 2 * h (finNext hn i) = g i * (r i) ^ 2 / 2 := fun i => by
    have heq := congrFun ha_eq i
    rw [cyclicOp_mulVec] at heq
    have hyn : (if i.val + 1 = n then lam ^ 2 else 1) * (y (finNext hn i)) ^ 2 =
        (r (finNext hn i)) ^ 2 * (y i) ^ 2 := by
      have h2 := congrArg (· ^ 2) (hy_next i)
      rw [mul_pow, mul_pow] at h2
      have hite : (if i.val + 1 = n then lam else 1) ^ 2 = if i.val + 1 = n then lam ^ 2 else 1 := by
        split_ifs <;> ring
      rw [hite] at h2; exact h2
    have hyp : (if i.val = 0 then (lam ^ 2)⁻¹ else 1) * (y ((finNext hn).symm i)) ^ 2 =
        ((r i)⁻¹) ^ 2 * (y i) ^ 2 := by
      have h2 := congrArg (· ^ 2) (hy_prev i)
      rw [mul_pow, mul_pow] at h2
      have hite : (if i.val = 0 then lam⁻¹ else 1) ^ 2 = if i.val = 0 then (lam ^ 2)⁻¹ else 1 := by
        split_ifs <;> simp [inv_pow]
      rw [hite] at h2; exact h2
    have ha_rep : ∀ j, a j = h j * (y j) ^ 2 := fun j => by
      dsimp only [h]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hy_ne j)), mul_one]
    rw [ha_rep (finNext hn i), ha_rep ((finNext hn).symm i), ha_rep i] at heq
    have hmul : (r i) ^ 2 * ((y i) ^ 2)⁻¹ *
        ((if i.val + 1 = n then lam ^ 2 else 1) * (h (finNext hn i) * y (finNext hn i) ^ 2) +
          (if i.val = 0 then (lam ^ 2)⁻¹ else 1) * (h ((finNext hn).symm i) * y ((finNext hn).symm i) ^ 2) -
          m i * (h i * y i ^ 2)) =
        (r i) ^ 2 * ((y i) ^ 2)⁻¹ * (g i * y i ^ 2 / 2) := congrArg _ heq
    have hyi_c : (y i) ^ 2 * ((y i) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 (hy_ne i))
    have hri_c : (r i) ^ 2 * ((r i)⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ (hr_ne i), one_pow]
    linear_combination hmul +
      (r i) ^ 2 * ((y i) ^ 2)⁻¹ * (h (finNext hn i) * (-hyn) + h ((finNext hn).symm i) * (-hyp)) +
      (h ((finNext hn).symm i) * (r i) ^ 2 * ((r i)⁻¹) ^ 2 -
        m i * (r i) ^ 2 * h i + (r i) ^ 2 * (r (finNext hn i)) ^ 2 * h (finNext hn i) -
        g i * (r i) ^ 2 / 2) * (-hyi_c) +
      h ((finNext hn).symm i) * (-hri_c)
  have hh_ord : ∀ i, HasOrderGe (h i) 2 := by
    by_contra hnot
    obtain ⟨k, hk2, hall, i₀, hi₀⟩ := exists_min_order_lt h 2 hnot
    let i := finNext hn i₀
    have heq := hh_eq i
    rw [Equiv.symm_apply_apply] at heq
    have hcoeff := congrArg (fun f : F⸨X⸩ => f.coeff k) heq
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub] at hcoeff
    have hr2 : HasOrderGe ((r i) ^ 2) 2 := by rw [sq]; simpa using hasOrderGe_mul (hr_ord i) (hr_ord i)
    have hr2' : HasOrderGe ((r (finNext hn i)) ^ 2) 2 := by
      rw [sq]; simpa using hasOrderGe_mul (hr_ord (finNext hn i)) (hr_ord (finNext hn i))
    have h1 : (m i * (r i) ^ 2 * h i).coeff k = 0 := by
      have ho : HasOrderGe (m i * (r i) ^ 2 * h i) (1 + k) := by
        have hmr : HasOrderGe (m i * (r i) ^ 2) 1 := by simpa using hasOrderGe_mul (hm_ord i) hr2
        exact hasOrderGe_mul hmr (hall i)
      exact ho k (by omega)
    have h2 : ((r i) ^ 2 * (r (finNext hn i)) ^ 2 * h (finNext hn i)).coeff k = 0 := by
      have ho : HasOrderGe ((r i) ^ 2 * (r (finNext hn i)) ^ 2 * h (finNext hn i)) (4 + k) :=
        hasOrderGe_mul (by simpa using hasOrderGe_mul hr2 hr2') (hall (finNext hn i))
      exact ho k (by omega)
    have h3 : (g i * (r i) ^ 2 / 2).coeff k = 0 := by
      have ho : HasOrderGe (g i * (r i) ^ 2 * HahnSeries.C ((2 : F)⁻¹)) 2 := by
        simpa using hasOrderGe_mul (by simpa using hasOrderGe_mul (hg_ord i) hr2) (hasOrderGe_C ((2 : F)⁻¹))
      rw [div_eq_mul_inv, coeff_two_inv_eq_C]; exact ho k hk2
    rw [h1, h2, h3, sub_zero, add_zero] at hcoeff
    exact hi₀ hcoeff
  -- 9. Compute `(jetScalar hn m g j lam y w).coeff 2`
  refine ⟨lam, y, w, hlam_ne, hlam_ne_inv, htr_lam, hdet12.1, hdet12.2, hy_ker, hw_ker, hwr0, ?_⟩
  dsimp only [jetScalar]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht1 : (g i * (p i * u i)).coeff 2 = 0 := by
    have ho : HasOrderGe (g i * (p i * u i)) 3 := by
      simpa using hasOrderGe_mul (hg_ord i) (hasOrderGe_mul (hp_ord i).1 (hu_ord i))
    exact ho 2 (by omega)
  have ht2 : (g i * (w i ^ 2 * a i)).coeff 2 = 0 := by
    have hwa : w i ^ 2 * a i = p i ^ 2 * h i := by
      dsimp only [p, h]
      have hyc : y i ^ 2 * (y i ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 (hy_ne i))
      linear_combination w i ^ 2 * a i * (-hyc)
    rw [hwa]
    have hp2 : HasOrderGe (p i ^ 2) 2 := by rw [sq]; simpa using hasOrderGe_mul (hp_ord i).1 (hp_ord i).1
    have ho : HasOrderGe (g i * (p i ^ 2 * h i)) 4 := by
      simpa using hasOrderGe_mul (hg_ord i) (hasOrderGe_mul hp2 (hh_ord i))
    exact ho 2 (by omega)
  have ht3 : (j i * p i ^ 2 / 2).coeff 2 = 2 / (α i) ^ 2 := by
    have hp2_ord : HasOrderGe (p i ^ 2) 2 := by rw [sq]; simpa using hasOrderGe_mul (hp_ord i).1 (hp_ord i).1
    have hp2_c3 : (p i ^ 2).coeff 3 = -4 * (α i)⁻¹ ^ 3 := by
      rw [sq]; have h := laurent_coeff_mul_subleading (hp_ord i).1 (hp_ord i).1
      rw [show (1 : ℤ) + 1 + 1 = 3 by omega, show (1 : ℤ) + 1 = 2 by omega,
        (hp_ord i).2.1, (hp_ord i).2.2] at h
      rw [h]; ring
    have hjp2 : (j i * p i ^ 2).coeff 2 = 4 / (α i) ^ 2 := by
      have h := laurent_coeff_mul_subleading (hj_ord i) hp2_ord
      rw [show (-1 : ℤ) + 2 + 1 = 2 by omega, show (2 : ℤ) + 1 = 3 by omega,
        show (-1 : ℤ) + 1 = 0 by omega, hj_m1 i, hj_0 i, hp2_c3, zero_mul, add_zero] at h
      rw [h]; have hαi := hα i; field_simp [hαi]
    rw [div_eq_mul_inv, coeff_two_inv_eq_C, mul_comm, HahnSeries.C_apply,
      show (2 : ℤ) = 2 + 0 from (add_zero 2).symm, HahnSeries.coeff_single_mul_add, hjp2]; ring
  change (g i * (p i * u i + w i ^ 2 * a i) + j i * p i ^ 2 / 2).coeff 2 = 2 / (α i) ^ 2
  rw [mul_add, HahnSeries.coeff_add, HahnSeries.coeff_add, ht1, ht2, ht3, zero_add, zero_add]

end FormalJetScalar
end SmallParameterStandardMap.Rigidity.R08
