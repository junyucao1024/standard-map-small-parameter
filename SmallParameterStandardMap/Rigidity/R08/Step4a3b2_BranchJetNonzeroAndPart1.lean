module

public import SmallParameterStandardMap.Rigidity.R08.Step4a2b2_MeroGermJetScalar
public import SmallParameterStandardMap.Rigidity.R08.Step4a3a2_LaurentJetCalc
public import SmallParameterStandardMap.Rigidity.R08.Step4a3b1_QuadExtAndEigen
public import SmallParameterStandardMap.Rigidity.R08.Step3b1b_ExclusionD1

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4a3b2, `≤ 600` lines): Nonvanishing of `SC` & Proof of `UniformSaddleDataProp` Part (1)

1. `jetScalar_ne_zero_of_laurent_embed`: polymorphic over abstract fields `(F, L)` — avoids any
   `MeroGerm` `whnf`/`isDefEq` overhead when transporting `jetScalar` across `φ : K →+* F⸨X⸩`.
2. `saddleBranch_jetScalar_not_identically_zero`: proves `∃ z ∈ Metric.ball (b.A₀ : ℂ) r₁, SC z ≠ 0`
   on every `SaddleBranch d` with positive schedule entries (`R08` L131–151).
3. `D_exc_2_R08` & `uniformSaddleData_part1_of_not_mem_D_exc_2`: excludes the isolated real zeros
   of `SC` over a countable `JetChart` cover, proving **`UniformSaddleDataProp` Part (1)** (`R08` L151)!
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology Matrix HahnSeries
open scoped BigOperators LaurentSeries

/-! ### 1. Polymorphic Laurent-transport nonvanishing criterion -/

section PolyLaurentTransport

private lemma jetScalar_ne_zero_of_laurent_embed {F L : Type*} [Field F] [CharZero F] [Field L]
    {n : ℕ} (hn : 0 < n) (K : Subfield L) (φ : K →+* F⸨X⸩)
    (C_K : Fin n → K) (L_F : Fin n → F)
    (m_K g_K j_K : Fin n → K) (α : Fin n → F) (hα : ∀ i, α i ≠ 0)
    (hm_eq : ∀ i, φ (m_K i) = 2 + φ (C_K i))
    (hg_eq : ∀ i, φ (g_K i) = -HahnSeries.C (L_F i))
    (hj_eq : ∀ i, φ (j_K i) = -φ (C_K i))
    (hC_lt : ∀ i, ∀ d : ℤ, d < -1 → (φ (C_K i)).coeff d = 0)
    (hC_m1 : ∀ i, (φ (C_K i)).coeff (-1) = α i)
    (hC_0 : ∀ i, (φ (C_K i)).coeff 0 = 0)
    (hsum_ne : (∑ i : Fin n, 2 / (α i) ^ 2 : F) ≠ 0)
    (lam : L) (y w : Fin n → L)
    (hlam0 : lam ≠ 0)
    (hy_ker : cyclicOp hn (fun i => (m_K i : L)) lam *ᵥ y = 0)
    (hw_ker : cyclicOp hn (fun i => (m_K i : L)) lam⁻¹ *ᵥ w = 0)
    (hd1 : (cyclicOp hn (fun i => (m_K i : L)) 1).det ≠ 0)
    (hd2 : (cyclicOp hn (fun i => (m_K i : L)) (lam ^ 2)).det ≠ 0)
    (hwr : cyclicState hn lam⁻¹ w ⟨0, hn⟩ 0 * cyclicState hn lam y ⟨0, hn⟩ 1 -
      cyclicState hn lam⁻¹ w ⟨0, hn⟩ 1 * cyclicState hn lam y ⟨0, hn⟩ 0 = 1) :
    jetScalar hn (fun i => (m_K i : L)) (fun i => (g_K i : L)) (fun i => (j_K i : L)) lam y w ≠ 0 := by
  have h2_coeff : ∀ d : ℤ, (2 : F⸨X⸩).coeff d = if d = 0 then (2 : F) else 0 := fun d => by
    rw [show (2 : F⸨X⸩) = HahnSeries.C (2 : F) from
      (map_ofNat (HahnSeries.C : F →+* F⸨X⸩) 2).symm, HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hd0 : d = 0 <;> simp [hd0]
  have hm_ord : ∀ i, HasOrderGe (φ (m_K i)) (-1) := fun i d hd => by
    rw [hm_eq i, HahnSeries.coeff_add, h2_coeff d, ite_eq_right (by omega), zero_add, hC_lt i d hd]
  have hm_m1 : ∀ i, (φ (m_K i)).coeff (-1) = α i := fun i => by
    rw [hm_eq i, HahnSeries.coeff_add, h2_coeff (-1), ite_eq_right (by omega), zero_add, hC_m1 i]
  have hm_0 : ∀ i, (φ (m_K i)).coeff 0 = 2 := fun i => by
    rw [hm_eq i, HahnSeries.coeff_add, h2_coeff 0, ite_eq_left rfl, hC_0 i, add_zero]
  have hg_ord : ∀ i, HasOrderGe (φ (g_K i)) 0 := fun i => by
    rw [hg_eq i]; exact hasOrderGe_neg (hasOrderGe_C _)
  have hj_ord : ∀ i, HasOrderGe (φ (j_K i)) (-1) := fun i d hd => by
    rw [hj_eq i, HahnSeries.coeff_neg, hC_lt i d hd, neg_zero]
  have hj_m1 : ∀ i, (φ (j_K i)).coeff (-1) = -(α i) := fun i => by
    rw [hj_eq i, HahnSeries.coeff_neg, hC_m1 i]
  have hj_0 : ∀ i, (φ (j_K i)).coeff 0 = 0 := fun i => by
    rw [hj_eq i, HahnSeries.coeff_neg, hC_0 i, neg_zero]
  let m_L : Fin n → L := fun i => (m_K i : L)
  let g_L : Fin n → L := fun i => (g_K i : L)
  let j_L : Fin n → L := fun i => (j_K i : L)
  obtain ⟨lam_F, y_F, w_F, hlamF0, hlamF_ne, htrF, _, _, hyF_ker, hwF_ker, hwrF, hcoeff2⟩ :=
    exists_laurent_jetScalar_coeff_two hn (φ ∘ m_K) (φ ∘ g_K) (φ ∘ j_K) α hα
      hm_ord hm_m1 hm_0 hg_ord hj_ord hj_m1 hj_0
  have hy_st_ne : cyclicState hn lam y ⟨0, hn⟩ ≠ 0 := fun h0 => by
    have h00 := congrFun h0 0; have h01 := congrFun h0 1
    simp only [Pi.zero_apply] at h00 h01
    rw [h00, h01, mul_zero, mul_zero, sub_self] at hwr; exact zero_ne_one hwr
  have htr_m : lam + lam⁻¹ = (cyclicMonodromy m_L).trace :=
    eig_trace_of_sl2 (cyclicMonodromy m_L) (cyclicMonodromy_det_one m_L) lam hlam0 _ hy_st_ne
      (cyclicOp_ker_to_eigenvector hn m_L hlam0 hy_ker).2
  let tr_K : K := (cyclicMonodromy m_K).trace
  have htr_K_coe : (tr_K : L) = (cyclicMonodromy m_L).trace := by
    change K.subtype (cyclicMonodromy m_K).trace = _
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    have hm_map := cyclicMonodromy_map K.subtype m_K
    have h00 := congrFun (congrFun hm_map 0) 0
    have h11 := congrFun (congrFun hm_map 1) 1
    simpa [Matrix.map_apply, Function.comp_def, m_L] using congrArg₂ (· + ·) h00 h11
  have hφ_tr : φ tr_K = (cyclicMonodromy (φ ∘ m_K)).trace := by
    dsimp only [tr_K]; rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    have hm_map := cyclicMonodromy_map φ m_K
    have h00 := congrFun (congrFun hm_map 0) 0
    have h11 := congrFun (congrFun hm_map 1) 1
    simpa [Matrix.map_apply] using congrArg₂ (· + ·) h00 h11
  have hlam_quad : lam ^ 2 - (tr_K : L) * lam + 1 = 0 := by
    rw [htr_K_coe, ← htr_m]; have hc : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0
    linear_combination -hc
  have hlamF_quad : lam_F ^ 2 - φ tr_K * lam_F + 1 = 0 := by
    rw [hφ_tr, ← htrF]; have hc : lam_F * lam_F⁻¹ = 1 := mul_inv_cancel₀ hlamF0
    linear_combination -hc
  obtain ⟨E, Φ, hK_le, hlam_E, hΦ_ext, hΦ_lam⟩ :=
    exists_quad_extension_hom K φ tr_K lam hlam_quad lam_F hlamF0 hlamF_quad
  let m_E : Fin n → E := fun k => ⟨m_K k, hK_le (m_K k).2⟩
  let g_E : Fin n → E := fun k => ⟨g_K k, hK_le (g_K k).2⟩
  let j_E : Fin n → E := fun k => ⟨j_K k, hK_le (j_K k).2⟩
  let lam_E : E := ⟨lam, hlam_E⟩
  have hlamE0 : lam_E ≠ 0 := fun h0 => hlam0 (congrArg Subtype.val h0)
  have hΦ_m : Φ ∘ m_E = φ ∘ m_K := funext fun k => hΦ_ext (m_K k) (hK_le (m_K k).2)
  have hΦ_g : Φ ∘ g_E = φ ∘ g_K := funext fun k => hΦ_ext (g_K k) (hK_le (g_K k).2)
  have hΦ_j : Φ ∘ j_E = φ ∘ j_K := funext fun k => hΦ_ext (j_K k) (hK_le (j_K k).2)
  have hlamE_ne : lam_E ≠ lam_E⁻¹ := fun h => by
    have h1 := congrArg Φ h; rw [map_inv₀] at h1
    rcases hΦ_lam hlam_E with hμ | hμ
    · rw [hμ] at h1; exact hlamF_ne h1
    · rw [hμ, inv_inv] at h1; exact hlamF_ne h1.symm
  have htr_E : lam_E + lam_E⁻¹ = (cyclicMonodromy m_E).trace := by
    apply Subtype.ext
    change lam + lam⁻¹ = E.subtype (cyclicMonodromy m_E).trace
    rw [htr_m, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    have hm_map := cyclicMonodromy_map E.subtype m_E
    have h00 := congrFun (congrFun hm_map 0) 0
    have h11 := congrFun (congrFun hm_map 1) 1
    simpa [Matrix.map_apply, Function.comp_def, m_E, m_L] using (congrArg₂ (· + ·) h00 h11).symm
  obtain ⟨y_E, w_E, hyE_ker, hwE_ker, hwrE⟩ :=
    exists_normalized_eigen_of_trace hn m_E lam_E hlamE0 hlamE_ne htr_E
  have hdetE1 : (cyclicOp hn m_E 1).det ≠ 0 := fun h0 => by
    have h1 := congrArg E.subtype h0
    rw [map_zero, RingHom.map_det, show E.subtype.mapMatrix (cyclicOp hn m_E 1) =
        cyclicOp hn m_L 1 from Matrix.ext fun i r => by
          simpa [cyclicOp, m_E, m_L] using (by split_ifs <;> simp)] at h1
    exact hd1 h1
  have hdetE2 : (cyclicOp hn m_E (lam_E ^ 2)).det ≠ 0 := fun h0 => by
    have h1 := congrArg E.subtype h0
    rw [map_zero, RingHom.map_det, show E.subtype.mapMatrix (cyclicOp hn m_E (lam_E ^ 2)) =
        cyclicOp hn m_L (lam ^ 2) from Matrix.ext fun i r => by
          simpa [cyclicOp, m_E, m_L, lam_E] using (by split_ifs <;> simp)] at h1
    exact hd2 h1
  have hS_E_eq : jetScalar hn m_L g_L j_L lam y w =
      E.subtype (jetScalar hn m_E g_E j_E lam_E y_E w_E) := by
    rw [jetScalar_map E.subtype hn m_E g_E j_E lam_E y_E w_E hdetE1 hdetE2]
    have hyE_m : cyclicOp hn m_L lam *ᵥ (E.subtype ∘ y_E) = 0 := funext fun k => by
      have h1 := congrArg E.subtype (congrFun hyE_ker k)
      simpa only [cyclicOp_mulVec, Function.comp_apply, Pi.zero_apply, map_sub, map_add, map_mul,
        apply_ite E.subtype, map_one, map_inv₀, map_zero, Subfield.coe_subtype, m_E, lam_E] using h1
    have hwE_m : cyclicOp hn m_L lam⁻¹ *ᵥ (E.subtype ∘ w_E) = 0 := funext fun k => by
      have h1 := congrArg E.subtype (congrFun hwE_ker k)
      simpa only [cyclicOp_mulVec, Function.comp_apply, Pi.zero_apply, map_sub, map_add, map_mul,
        apply_ite E.subtype, map_one, map_inv₀, map_zero, Subfield.coe_subtype, m_E, lam_E] using h1
    have hwrE_m : cyclicState hn lam⁻¹ (E.subtype ∘ w_E) ⟨0, hn⟩ 0 *
        cyclicState hn lam (E.subtype ∘ y_E) ⟨0, hn⟩ 1 -
        cyclicState hn lam⁻¹ (E.subtype ∘ w_E) ⟨0, hn⟩ 1 *
        cyclicState hn lam (E.subtype ∘ y_E) ⟨0, hn⟩ 0 = 1 := by
      have h1 := congrArg E.subtype hwrE
      simpa only [cyclicState, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        Function.comp_apply, map_sub, map_mul, map_inv₀, map_one, Subfield.coe_subtype, lam_E] using h1
    have hlam_ne : lam ≠ lam⁻¹ := fun h => hlamE_ne (Subtype.ext h)
    exact jetScalar_eq_of_normalized hn m_L g_L j_L hlam0 hlam_ne
      hyE_m hwE_m hy_ker hw_ker hwrE_m hwr
  have hΦ_S : Φ (jetScalar hn m_E g_E j_E lam_E y_E w_E) =
      jetScalar hn (φ ∘ m_K) (φ ∘ g_K) (φ ∘ j_K) lam_F y_F w_F := by
    rw [jetScalar_map Φ hn m_E g_E j_E lam_E y_E w_E hdetE1 hdetE2, hΦ_m, hΦ_g, hΦ_j]
    have hΦm_k : ∀ k, Φ (m_E k) = φ (m_K k) := fun k => congrFun hΦ_m k
    have hyΦ : cyclicOp hn (φ ∘ m_K) (Φ lam_E) *ᵥ (Φ ∘ y_E) = 0 := funext fun k => by
      have h1 := congrArg Φ (congrFun hyE_ker k)
      simpa only [cyclicOp_mulVec, Function.comp_apply, Pi.zero_apply, map_sub, map_add, map_mul,
        apply_ite Φ, map_one, map_inv₀, map_zero, hΦm_k k] using h1
    have hwΦ : cyclicOp hn (φ ∘ m_K) (Φ lam_E)⁻¹ *ᵥ (Φ ∘ w_E) = 0 := funext fun k => by
      have h1 := congrArg Φ (congrFun hwE_ker k)
      simpa only [cyclicOp_mulVec, Function.comp_apply, Pi.zero_apply, map_sub, map_add, map_mul,
        apply_ite Φ, map_one, map_inv₀, map_zero, hΦm_k k] using h1
    have hwrΦ : cyclicState hn (Φ lam_E)⁻¹ (Φ ∘ w_E) ⟨0, hn⟩ 0 *
        cyclicState hn (Φ lam_E) (Φ ∘ y_E) ⟨0, hn⟩ 1 -
        cyclicState hn (Φ lam_E)⁻¹ (Φ ∘ w_E) ⟨0, hn⟩ 1 *
        cyclicState hn (Φ lam_E) (Φ ∘ y_E) ⟨0, hn⟩ 0 = 1 := by
      have h1 := congrArg Φ hwrE
      simpa only [cyclicState, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        Function.comp_apply, map_sub, map_mul, map_inv₀, map_one] using h1
    rcases hΦ_lam hlam_E with hμ | hμ
    · rw [hμ] at hyΦ hwΦ hwrΦ ⊢
      exact jetScalar_eq_of_normalized hn (φ ∘ m_K) (φ ∘ g_K) (φ ∘ j_K) hlamF0 hlamF_ne
        hyF_ker hwF_ker hyΦ hwΦ hwrF hwrΦ
    · rw [hμ] at hyΦ hwΦ hwrΦ ⊢
      rw [← jetScalar_swap_inv hn (φ ∘ m_K) (φ ∘ g_K) (φ ∘ j_K) lam_F y_F w_F]
      have hneg_wr : cyclicState hn lam_F⁻¹⁻¹ (fun i => -(y_F i)) ⟨0, hn⟩ 0 *
          cyclicState hn lam_F⁻¹ w_F ⟨0, hn⟩ 1 -
          cyclicState hn lam_F⁻¹⁻¹ (fun i => -(y_F i)) ⟨0, hn⟩ 1 *
          cyclicState hn lam_F⁻¹ w_F ⟨0, hn⟩ 0 = 1 := by
        simp only [inv_inv, cyclicState, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at hwrF ⊢
        linear_combination hwrF
      have hneg_ker : cyclicOp hn (φ ∘ m_K) lam_F⁻¹⁻¹ *ᵥ (fun i => -(y_F i)) = 0 := by
        rw [inv_inv, show (fun i => -(y_F i)) = -y_F from rfl, Matrix.mulVec_neg, hyF_ker, neg_zero]
      exact jetScalar_eq_of_normalized hn (φ ∘ m_K) (φ ∘ g_K) (φ ∘ j_K)
        (inv_ne_zero hlamF0) (by rw [inv_inv]; exact hlamF_ne.symm)
        hwF_ker hneg_ker hyΦ hwΦ hneg_wr hwrΦ
  intro h0
  rw [hS_E_eq] at h0
  have hE0 : jetScalar hn m_E g_E j_E lam_E y_E w_E = 0 := E.subtype.injective (by simpa using h0)
  have hF0 := congrArg Φ hE0
  rw [hΦ_S, map_zero] at hF0
  have hc0 := congrArg (fun f : F⸨X⸩ => f.coeff 2) hF0
  rw [hcoeff2, HahnSeries.coeff_zero] at hc0
  exact hsum_ne hc0

end PolyLaurentTransport

/-! ### 2. Nonvanishing of `SC` on every `SaddleBranch` with positive schedule entries -/

section BranchJetNonzero

/-- On any holomorphic `SaddleBranch d` with positive schedule entries (`∀ k, 0 < d.entry k`),
the holomorphic `jetScalar` `SC` constructed by `exists_holo_jetScalar_on_branch` is NOT
identically zero on `Metric.ball (b.A₀ : ℂ) r₁` (`R08` L131–151). -/
theorem saddleBranch_jetScalar_not_identically_zero {d : SineSchedule} (b : SaddleBranch d)
    (hd_pos : ∀ k : ℕ, 0 < d.entry k)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    {lamC : ℂ → ℂ} {yC wC : ℂ → Fin b.n → ℂ} {SC : ℂ → ℂ}
    (hlam_an : AnalyticOnNhd ℂ lamC (Metric.ball (b.A₀ : ℂ) r₁))
    (hy_an : ∀ k, AnalyticOnNhd ℂ (fun z => yC z k) (Metric.ball (b.A₀ : ℂ) r₁))
    (hw_an : ∀ k, AnalyticOnNhd ℂ (fun z => wC z k) (Metric.ball (b.A₀ : ℂ) r₁))
    (hSC_an : AnalyticOnNhd ℂ SC (Metric.ball (b.A₀ : ℂ) r₁))
    (hprops : ∀ z ∈ Metric.ball (b.A₀ : ℂ) r₁,
      lamC z ≠ 0 ∧ lamC z ≠ 1 ∧ lamC z ^ 2 + lamC z + 1 ≠ 0 ∧
      lamC z + (lamC z)⁻¹ = b.cTrace z ∧
      cyclicOp b.hn (b.cM z) (lamC z) *ᵥ yC z = 0 ∧
      cyclicOp b.hn (b.cM z) (lamC z)⁻¹ *ᵥ wC z = 0 ∧
      (cyclicOp b.hn (b.cM z) 1).det ≠ 0 ∧
      (cyclicOp b.hn (b.cM z) (lamC z ^ 2)).det ≠ 0 ∧
      cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 0 *
        cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 1 -
      cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 1 *
        cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 0 = 1 ∧
      SC z = jetScalar b.hn (b.cM z) (b.cG z) (b.cJ z) (lamC z) (yC z) (wC z)) :
    ∃ z ∈ Metric.ball (b.A₀ : ℂ) r₁, SC z ≠ 0 := by
  have hz₀_r1 : (b.A₀ : ℂ) ∈ Metric.ball (b.A₀ : ℂ) r₁ := by simp [hr₁]
  have hz₀_r : (b.A₀ : ℂ) ∈ Metric.ball (b.A₀ : ℂ) b.r := by simp [b.hr]
  obtain ⟨hlam_m0, _, hy_ker_m, hw_ker_m, hd1_m, hd2_m, hwr_m, hSC_m⟩ :=
    meroGerm_jetScalar_eq b hr₁ hlam_an hy_an hw_an hSC_an hprops
  let z₀ : ℂ := (b.A₀ : ℂ)
  let x : Fin b.n → HoloGerm z₀ := fun k => mkHoloGerm (b.cPhase k) (b.cPhase_analyticAt k hz₀_r)
  let d_val : Fin b.n → ℂ := fun k => (d.entry (b.i₀.val + k.val) : ℂ)
  have hd_ne : ∀ k, d_val k ≠ 0 := fun k => Complex.ofReal_ne_zero.mpr (ne_of_gt (hd_pos _))
  obtain ⟨F_u, K_AC, φ, hFu_le, _, hC_mem, _, hL_Fu, hφFu, _, hφC⟩ :=
    singleScale_laurent_of_cyclic_system x d_val hd_ne (saddleBranch_holoGerm_rec b)
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let A_m := ι (holoGermVar z₀)
  let C_m : Fin b.n → MeroGerm z₀ := fun k =>
    A_m * algebraMap ℂ (MeroGerm z₀) (d_val k) * ι (holoGermCos (x k))
  let L_m : Fin b.n → MeroGerm z₀ := fun k =>
    A_m * algebraMap ℂ (MeroGerm z₀) (d_val k) * ι (holoGermSin (x k))
  have hm_eq_C : ∀ k, toMeroGerm (fun z => b.cM z k) (b.cM_analyticAt k hz₀_r) = 2 + C_m k := fun k => by
    dsimp only [C_m, A_m, toMeroGerm, ι, x, d_val]
    rw [holoGermCos_mk, show (2 : MeroGerm z₀) = algebraMap (HoloGerm z₀) (MeroGerm z₀) 2 from (map_ofNat _ 2).symm,
      IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀), ← map_mul, ← map_mul, ← map_add]
    congr 1
  have hg_eq_L : ∀ k, toMeroGerm (fun z => b.cG z k) (b.cG_analyticAt k hz₀_r) = -(L_m k) := fun k => by
    dsimp only [L_m, A_m, toMeroGerm, ι, x, d_val]
    rw [holoGermSin_mk, IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
      ← map_mul, ← map_mul, ← map_neg]
    congr 1
  have hj_eq_C : ∀ k, toMeroGerm (fun z => b.cJ z k) (b.cJ_analyticAt k hz₀_r) = -(C_m k) := fun k => by
    dsimp only [C_m, A_m, toMeroGerm, ι, x, d_val]
    rw [holoGermCos_mk, IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
      ← map_mul, ← map_mul, ← map_neg]
    congr 1
  have hm_mem : ∀ k, toMeroGerm (fun z => b.cM z k) (b.cM_analyticAt k hz₀_r) ∈ K_AC := fun k => by
    rw [hm_eq_C k, show (2 : MeroGerm z₀) = algebraMap ℂ (MeroGerm z₀) 2 from (map_ofNat _ 2).symm]
    exact K_AC.add_mem (K_AC.algebraMap_mem 2) (hC_mem k)
  have hg_mem : ∀ k, toMeroGerm (fun z => b.cG z k) (b.cG_analyticAt k hz₀_r) ∈ K_AC := fun k => by
    rw [hg_eq_L k]; exact K_AC.neg_mem (hFu_le (hL_Fu k))
  have hj_mem : ∀ k, toMeroGerm (fun z => b.cJ z k) (b.cJ_analyticAt k hz₀_r) ∈ K_AC := fun k => by
    rw [hj_eq_C k]; exact K_AC.neg_mem (hC_mem k)
  let C_K : Fin b.n → K_AC.toSubfield := fun k => ⟨C_m k, hC_mem k⟩
  let L_F : Fin b.n → F_u := fun k => ⟨L_m k, hL_Fu k⟩
  let m_K : Fin b.n → K_AC.toSubfield := fun k => ⟨_, hm_mem k⟩
  let g_K : Fin b.n → K_AC.toSubfield := fun k => ⟨_, hg_mem k⟩
  let j_K : Fin b.n → K_AC.toSubfield := fun k => ⟨_, hj_mem k⟩
  choose σ hσ_pm hC_lt hC_m1 hC_0 using fun k => hφC k (hC_mem k)
  let α : Fin b.n → F_u := fun k => (σ k : F_u) * algebraMap ℂ F_u (d_val k)
  have hα_ne : ∀ k, α k ≠ 0 := fun k => by
    have hσ0 : (σ k : F_u) ≠ 0 := by rcases hσ_pm k with h | h <;> simp [h]
    exact mul_ne_zero hσ0 ((map_ne_zero_iff _ (RingHom.injective _)).mpr (hd_ne k))
  let φ' : K_AC.toSubfield →+* (F_u)⸨X⸩ := φ
  have hφm_eq : ∀ k, φ' (m_K k) = 2 + φ' (C_K k) := fun k => by
    have h1 : (m_K k : K_AC) = (1 + 1) + (C_K k : K_AC) :=
      Subtype.ext (by change toMeroGerm (fun z => b.cM z k) (b.cM_analyticAt k hz₀_r) = 1 + 1 + C_m k; rw [hm_eq_C k, one_add_one_eq_two])
    exact (congrArg φ h1).trans (by rw [φ.map_add, φ.map_add, φ.map_one, one_add_one_eq_two])
  have hφg_eq : ∀ k, φ' (g_K k) = -HahnSeries.C (L_F k) := fun k => by
    have h1 : (g_K k : K_AC) = -⟨L_m k, hFu_le (hL_Fu k)⟩ := Subtype.ext (hg_eq_L k)
    exact (congrArg φ h1).trans (by rw [φ.map_neg, hφFu (L_F k) (hFu_le (hL_Fu k))])
  have hφj_eq : ∀ k, φ' (j_K k) = -φ' (C_K k) := fun k => by
    have h1 : (j_K k : K_AC) = -(C_K k : K_AC) := Subtype.ext (hj_eq_C k)
    exact (congrArg φ h1).trans (φ.map_neg _)
  have hsum_pos : (0 : ℝ) < ∑ k : Fin b.n, 2 / (d.entry (b.i₀.val + k.val)) ^ 2 :=
    Finset.sum_pos (fun k _ => div_pos zero_lt_two (sq_pos_of_pos (hd_pos _)))
      ⟨⟨0, b.hn⟩, Finset.mem_univ _⟩
  have hsum_ne : (∑ k : Fin b.n, 2 / (α k) ^ 2 : F_u) ≠ 0 := by
    have heq : (∑ k : Fin b.n, 2 / (α k) ^ 2 : F_u) =
        algebraMap ℂ F_u ((∑ k : Fin b.n, 2 / (d.entry (b.i₀.val + k.val)) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hσ2 : (σ k : F_u) ^ 2 = 1 := by rcases hσ_pm k with h | h <;> simp [h]
      simp only [α, d_val, mul_pow, hσ2, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_pow, map_div₀, map_ofNat, map_pow]
    rw [heq]
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hsum_pos))
  have hcz : CharZero F_u := charZero_of_injective_algebraMap (algebraMap ℂ F_u).injective
  have hSC_germ_ne : toMeroGerm SC (hSC_an z₀ hz₀_r1) ≠ 0 := by
    rw [hSC_m]
    exact @jetScalar_ne_zero_of_laurent_embed F_u (MeroGerm z₀) _ hcz _ b.n b.hn
      K_AC.toSubfield φ' C_K L_F m_K g_K j_K α hα_ne hφm_eq hφg_eq hφj_eq hC_lt hC_m1 hC_0
      hsum_ne _ _ _ hlam_m0 hy_ker_m hw_ker_m hd1_m hd2_m hwr_m
  by_contra hall; push Not at hall
  apply hSC_germ_ne
  rw [show (0 : MeroGerm z₀) = toMeroGerm (fun _ => 0) analyticAt_const from
    (map_zero (algebraMap ℂ (MeroGerm z₀))).symm]
  exact toMeroGerm_eq_of_eventuallyEq _ _
    (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz₀_r1) fun z hz => hall z hz)

end BranchJetNonzero

/-! ### 3. Countable exclusion set `D_exc_2_R08` & Proof of `UniformSaddleDataProp` Part (1) -/

section UniformSaddlePart1

structure JetChart (d : SineSchedule) where
  b : SaddleBranch d
  r₁ : ℝ
  hr₁ : 0 < r₁
  hr₁_le : r₁ ≤ b.r
  lamC : ℂ → ℂ
  yC : ℂ → Fin b.n → ℂ
  wC : ℂ → Fin b.n → ℂ
  SC : ℂ → ℂ
  hlam_an : AnalyticOnNhd ℂ lamC (Metric.ball (b.A₀ : ℂ) r₁)
  hy_an : ∀ k, AnalyticOnNhd ℂ (fun z => yC z k) (Metric.ball (b.A₀ : ℂ) r₁)
  hw_an : ∀ k, AnalyticOnNhd ℂ (fun z => wC z k) (Metric.ball (b.A₀ : ℂ) r₁)
  hSC_an : AnalyticOnNhd ℂ SC (Metric.ball (b.A₀ : ℂ) r₁)
  hprops : ∀ z ∈ Metric.ball (b.A₀ : ℂ) r₁,
    lamC z ≠ 0 ∧ lamC z ≠ 1 ∧ lamC z ^ 2 + lamC z + 1 ≠ 0 ∧
    lamC z + (lamC z)⁻¹ = b.cTrace z ∧
    cyclicOp b.hn (b.cM z) (lamC z) *ᵥ yC z = 0 ∧
    cyclicOp b.hn (b.cM z) (lamC z)⁻¹ *ᵥ wC z = 0 ∧
    (cyclicOp b.hn (b.cM z) 1).det ≠ 0 ∧
    (cyclicOp b.hn (b.cM z) (lamC z ^ 2)).det ≠ 0 ∧
    cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 0 *
      cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 1 -
    cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 1 *
      cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 0 = 1 ∧
    SC z = jetScalar b.hn (b.cM z) (b.cG z) (b.cJ z) (lamC z) (yC z) (wC z)
  hreal : ∀ A ∈ Ioo (b.A₀ - r₁) (b.A₀ + r₁), ∀ (lam : ℝ) (y w : Fin b.n → ℝ),
    |lam| < 1 → lam + lam⁻¹ = b.rTrace A →
    let mR : Fin b.n → ℝ := fun k =>
      2 + A * d.entry (b.i₀.val + k.val) *
        Real.cos (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1
    let gR : Fin b.n → ℝ := fun k =>
      -(A * d.entry (b.i₀.val + k.val) *
        Real.sin (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1)
    let jR : Fin b.n → ℝ := fun k =>
      -(A * d.entry (b.i₀.val + k.val) *
        Real.cos (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1)
    cyclicOp b.hn mR lam *ᵥ y = 0 →
    cyclicOp b.hn mR lam⁻¹ *ᵥ w = 0 →
    cyclicState b.hn lam⁻¹ w ⟨0, b.hn⟩ 0 * cyclicState b.hn lam y ⟨0, b.hn⟩ 1 -
      cyclicState b.hn lam⁻¹ w ⟨0, b.hn⟩ 1 * cyclicState b.hn lam y ⟨0, b.hn⟩ 0 = 1 →
    SC (A : ℂ) = ((jetScalar b.hn mR gR jR lam y w : ℝ) : ℂ)

lemma exists_countable_jetChartCover (d : SineSchedule) :
    ∃ 𝓒 : Set (JetChart d), 𝓒.Countable ∧
      ∀ (A : ℝ), 0 < A → ∀ (i₀ : Fin d.period) (z_lift : ℝ × ℝ) (n : ℕ), 0 < n → d.period ∣ n →
        ∀ (k_q k_p : ℤ),
          scheduleLiftIter A d i₀.val n z_lift =
            (z_lift.1 + k_q * (2 * Real.pi), z_lift.2 + k_p * (2 * Real.pi)) →
          2 < |(scheduleLiftDerivIter A d i₀.val n z_lift).trace| →
          ∃ c ∈ 𝓒, c.b.i₀ = i₀ ∧ c.b.n = n ∧ c.b.k_q = k_q ∧ c.b.k_p = k_p ∧
            A ∈ Ioo (c.b.A₀ - c.r₁) (c.b.A₀ + c.r₁) ∧ c.b.zR A = z_lift := by
  let Key := Fin d.period × ℕ × ℤ × ℤ
  have hKey : ∀ key : Key,
      ∃ 𝓒_k : Set (JetChart d), 𝓒_k.Countable ∧
        ∀ (A : ℝ), 0 < A → ∀ (z_lift : ℝ × ℝ), 0 < key.2.1 → d.period ∣ key.2.1 →
          scheduleLiftIter A d key.1.val key.2.1 z_lift =
            (z_lift.1 + key.2.2.1 * (2 * Real.pi), z_lift.2 + key.2.2.2 * (2 * Real.pi)) →
          2 < |(scheduleLiftDerivIter A d key.1.val key.2.1 z_lift).trace| →
          ∃ c ∈ 𝓒_k, c.b.i₀ = key.1 ∧ c.b.n = key.2.1 ∧ c.b.k_q = key.2.2.1 ∧ c.b.k_p = key.2.2.2 ∧
            A ∈ Ioo (c.b.A₀ - c.r₁) (c.b.A₀ + c.r₁) ∧ c.b.zR A = z_lift := fun key => by
    let Sub := { c : JetChart d // c.b.i₀ = key.1 ∧ c.b.n = key.2.1 ∧ c.b.k_q = key.2.2.1 ∧ c.b.k_p = key.2.2.2 }
    let U : Sub → Set (ℝ × (ℝ × ℝ)) := fun c =>
      Ioo (c.1.b.A₀ - c.1.r₁) (c.1.b.A₀ + c.1.r₁) ×ˢ Metric.ball (c.1.b.zR c.1.b.A₀) c.1.b.ε
    obtain ⟨t, ht_cnt, ht_eq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_Ioo.prod Metric.isOpen_ball)
    refine ⟨Subtype.val '' t, ht_cnt.image _, fun A hA z_lift hn hdvd hper hhyp => ?_⟩
    obtain ⟨b₀, hb₀_A, hb₀_i, hb₀_n, hb₀_kq, hb₀_kp, hb₀_z⟩ :=
      exists_holomorphic_saddle_branch d A hA key.1 z_lift key.2.1 hn hdvd key.2.2.1 key.2.2.2 hper hhyp
    obtain ⟨r₁, hr₁, hr₁_le, lamC, yC, wC, SC, hlam_an, hy_an, hw_an, hSC_an, hprops, hreal⟩ :=
      exists_holo_jetScalar_on_branch b₀
    let c₀ : Sub := ⟨⟨b₀, r₁, hr₁, hr₁_le, lamC, yC, wC, SC, hlam_an, hy_an, hw_an, hSC_an, hprops, hreal⟩,
      hb₀_i, hb₀_n, hb₀_kq, hb₀_kp⟩
    have hmem : (A, z_lift) ∈ ⋃ c : Sub, U c := mem_iUnion.mpr ⟨c₀,
      ⟨by rw [hb₀_A]; linarith [hr₁], by rw [hb₀_A]; linarith [hr₁]⟩,
      by rw [hb₀_A, hb₀_z]; exact Metric.mem_ball_self b₀.hε⟩
    rw [← ht_eq, mem_iUnion₂] at hmem
    obtain ⟨c, hc_t, hA_c, hz_c⟩ := hmem
    refine ⟨c.1, ⟨c, hc_t, rfl⟩, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2, hA_c, ?_⟩
    have hA_b : A ∈ Ioo (c.1.b.A₀ - c.1.b.r) (c.1.b.A₀ + c.1.b.r) :=
      ⟨by linarith [hA_c.1, c.1.hr₁_le], by linarith [hA_c.2, c.1.hr₁_le]⟩
    have hper_c : scheduleLiftIter A d c.1.b.i₀.val c.1.b.n z_lift =
        (z_lift.1 + c.1.b.k_q * (2 * Real.pi), z_lift.2 + c.1.b.k_p * (2 * Real.pi)) := by
      rw [c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2]; exact hper
    exact (c.1.b.h_uniq A hA_b z_lift hz_c hper_c).symm
  choose 𝓒_k h𝓒_cnt h𝓒_cov using hKey
  refine ⟨⋃ key : Key, 𝓒_k key, Set.countable_iUnion h𝓒_cnt,
    fun A hA i₀ z_lift n hn hdvd k_q k_p hper hhyp => ?_⟩
  obtain ⟨c, hc, hrest⟩ := h𝓒_cov (i₀, n, k_q, k_p) A hA z_lift hn hdvd hper hhyp
  exact ⟨c, Set.mem_iUnion.mpr ⟨(i₀, n, k_q, k_p), hc⟩, hrest⟩

def scheduleJetZeroSet (d : SineSchedule) : Set ℝ :=
  ⋃ c : { c : JetChart d // c ∈ Classical.choose (exists_countable_jetChartCover d) },
    { A : ℝ | A ∈ Ioo (c.1.b.A₀ - c.1.r₁) (c.1.b.A₀ + c.1.r₁) ∧ c.1.SC (A : ℂ) = 0 }

private lemma scheduleJetZeroSet_countable (d : SineSchedule) (hd_pos : ∀ k, 0 < d.entry k) :
    (scheduleJetZeroSet d).Countable := by
  unfold scheduleJetZeroSet
  have hcnt : (Classical.choose (exists_countable_jetChartCover d)).Countable :=
    (Classical.choose_spec (exists_countable_jetChartCover d)).1
  have : Countable { c : JetChart d // c ∈ Classical.choose (exists_countable_jetChartCover d) } :=
    Set.countable_coe_iff.mpr hcnt
  exact Set.countable_iUnion fun c =>
    countable_real_zeros_of_analyticOnNhd c.1.hSC_an
      (saddleBranch_jetScalar_not_identically_zero c.1.b hd_pos c.1.hr₁
        c.1.hlam_an c.1.hy_an c.1.hw_an c.1.hSC_an c.1.hprops)

/-- **Countable exclusion set `D_exc_2_R08` for `UniformSaddleDataProp` Part (1)**. -/
def D_exc_2_R08 (γ : ℝ) (_hγ : 1 < γ) : Set ℝ :=
  scheduleJetZeroSet SineSchedule.constant ∪ scheduleJetZeroSet (SineSchedule.alternating γ)

lemma D_exc_2_R08_countable {γ : ℝ} (hγ : 1 < γ) : (D_exc_2_R08 γ hγ).Countable :=
  (scheduleJetZeroSet_countable SineSchedule.constant (schedule_entry_pos_of_mem hγ (Or.inl rfl))).union
    (scheduleJetZeroSet_countable (SineSchedule.alternating γ) (schedule_entry_pos_of_mem hγ (Or.inr rfl)))

private lemma uniformSaddleData_part1_of_not_mem_scheduleJetZeroSet
    {A : ℝ} (hA : 0 < A) {d : SineSchedule} (hA_not : A ∉ scheduleJetZeroSet d)
    (z : Fin d.period × RadianTorus) (z_lift : ℝ × ℝ) (n : ℕ) (hn : 0 < n)
    (hzl : radianLiftProj z_lift = z.2)
    (hz_per : (scheduleMap A d)^[n] z = z)
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace|)
    (lam : ℝ) (hlam_lt : |lam| < 1)
    (hlam_tr : lam + lam⁻¹ = (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace)
    (y a W0 W1 W2 : ℝ × ℝ) (hdet : det2 W0 y = 1)
    (hO1 : ∃ C₁ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (scheduleLiftIter A d z.1.val n (z_lift + t • y + (t ^ 2) • a) -
        (scheduleLiftIter A d z.1.val n z_lift + (lam * t) • y + ((lam * t) ^ 2) • a)) ≤
        C₁ * |t| ^ 3)
    (hO2 : ∃ C₂ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (matApp (scheduleLiftDerivIter A d z.1.val n (z_lift + t • y + (t ^ 2) • a))
          (W0 + t • W1 + (t ^ 2) • W2) -
        lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)) ≤
        C₂ * |t| ^ 3) : False := by
  obtain ⟨y_fin, w_fin, _, _, hy_ker, hw_ker, hwr, hjet0⟩ :=
    jetScalar_eq_zero_of_real_jets z z_lift hn hzl hz_per hhyp hlam_lt hlam_tr
      y a W0 W1 W2 hdet hO1 hO2
  obtain ⟨hdvd, k_q, k_p, hlift_per, hder_eq⟩ := exists_saddleLift_of_periodic A d z z_lift hzl n hz_per
  have hhyp_lift : 2 < |(scheduleLiftDerivIter A d z.1.val n z_lift).trace| := by
    rw [hder_eq]; exact hhyp
  obtain ⟨c, hc_mem, hc_i, hc_n, _, _, hA_c, hz_c⟩ :=
    (Classical.choose_spec (exists_countable_jetChartCover d)).2 A hA z.1 z_lift n hn hdvd
      k_q k_p hlift_per hhyp_lift
  apply hA_not
  refine Set.mem_iUnion.mpr ⟨⟨c, hc_mem⟩, hA_c, ?_⟩
  have hcb_tr : lam + lam⁻¹ = c.b.rTrace A := by
    rw [SaddleBranch.rTrace, hc_i, hc_n, hz_c, hder_eq]; exact hlam_tr
  have hgo : ∀ (n' : ℕ) (hn' : 0 < n') (i₀' : Fin d.period) (zL : ℝ × ℝ),
      c.b.n = n' → c.b.i₀ = i₀' → c.b.zR A = zL →
      ∀ (y' w' : Fin n' → ℝ),
      let mR' : Fin n' → ℝ := fun k => 2 + A * d.entry (i₀'.val + k.val) *
        Real.cos (scheduleLiftIter A d i₀'.val k.val zL).1
      let gR' : Fin n' → ℝ := fun k => -(A * d.entry (i₀'.val + k.val) *
        Real.sin (scheduleLiftIter A d i₀'.val k.val zL).1)
      let jR' : Fin n' → ℝ := fun k => -(A * d.entry (i₀'.val + k.val) *
        Real.cos (scheduleLiftIter A d i₀'.val k.val zL).1)
      cyclicOp hn' mR' lam *ᵥ y' = 0 →
      cyclicOp hn' mR' lam⁻¹ *ᵥ w' = 0 →
      cyclicState hn' lam⁻¹ w' ⟨0, hn'⟩ 0 * cyclicState hn' lam y' ⟨0, hn'⟩ 1 -
        cyclicState hn' lam⁻¹ w' ⟨0, hn'⟩ 1 * cyclicState hn' lam y' ⟨0, hn'⟩ 0 = 1 →
      jetScalar hn' mR' gR' jR' lam y' w' = 0 →
      c.SC (A : ℂ) = 0 := by
    rintro _ _ _ _ rfl rfl rfl y' w' mR' gR' jR' hy' hw' hwr' hj'
    rw [c.hreal A hA_c lam y' w' hlam_lt hcb_tr hy' hw' hwr', hj', Complex.ofReal_zero]
  exact hgo n hn z.1 z_lift hc_n hc_i hz_c y_fin w_fin hy_ker hw_ker hwr hjet0

/-- **`UniformSaddleDataProp` Part (1) outside `D_exc_2_R08` (`R08` L112–151)**. -/
theorem uniformSaddleData_part1_of_not_mem_D_exc_2 {γ : ℝ} (hγ : 1 < γ)
    {A : ℝ} (hA : 0 < A) (hA_not : A ∉ D_exc_2_R08 γ hγ)
    {d : SineSchedule} (hd : d = SineSchedule.constant ∨ d = SineSchedule.alternating γ)
    (z : Fin d.period × RadianTorus) (z_lift : ℝ × ℝ) (n : ℕ) (hn : 0 < n)
    (hzl : radianLiftProj z_lift = z.2)
    (hz_per : (scheduleMap A d)^[n] z = z)
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace|)
    (lam : ℝ) (hlam_lt : |lam| < 1)
    (hlam_tr : lam + lam⁻¹ = (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace)
    (y a W0 W1 W2 : ℝ × ℝ) (hdet : det2 W0 y = 1)
    (hO1 : ∃ C₁ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (scheduleLiftIter A d z.1.val n (z_lift + t • y + (t ^ 2) • a) -
        (scheduleLiftIter A d z.1.val n z_lift + (lam * t) • y + ((lam * t) ^ 2) • a)) ≤
        C₁ * |t| ^ 3)
    (hO2 : ∃ C₂ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      norm2 (matApp (scheduleLiftDerivIter A d z.1.val n (z_lift + t • y + (t ^ 2) • a))
          (W0 + t • W1 + (t ^ 2) • W2) -
        lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)) ≤
        C₂ * |t| ^ 3) : False := by
  rcases hd with rfl | rfl
  · exact uniformSaddleData_part1_of_not_mem_scheduleJetZeroSet hA
      (fun h => hA_not (Or.inl h)) z z_lift n hn hzl hz_per hhyp lam hlam_lt hlam_tr
      y a W0 W1 W2 hdet hO1 hO2
  · exact uniformSaddleData_part1_of_not_mem_scheduleJetZeroSet hA
      (fun h => hA_not (Or.inr h)) z z_lift n hn hzl hz_per hhyp lam hlam_lt hlam_tr
      y a W0 W1 W2 hdet hO1 hO2

end UniformSaddlePart1
end SmallParameterStandardMap.Rigidity.R08
