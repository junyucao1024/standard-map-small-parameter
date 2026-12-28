module

public import SmallParameterStandardMap.Convergence.R27.Step4c_TightSubseq

@[expose] public section

/-!
# R27 Step 4d (`R25` Part 2a Secant Determinant Limits): Analytic Frame Matrix & `W`-Form Limits

Formalizes the two Lebesgue convergence-in-measure limits of `[E_0, E_m] / ρ_m` on `Ioo a₂ b₂`
(`R25` Proof L118–126) and the 2nd-order holomorphic jet vanishing lemma at `0`:
1. `jet_zero_of_holo_limit_zero` & `deriv_Φ_sec_formulas`.
2. `limitFrameMat` & `secant_det_close_to_frame_mat` (`[E_0, E_m] / ρ_m → [E_0, N E_0]`).
3. `secant_det_close_to_W_form` (`[E_0, E_m] / ρ_m → W(V, a_*)`).
-/

namespace SmallParameterStandardMap.R27.Step4

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset Polynomial
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3

/-- If `Ψ` is holomorphic on `openComplexBox R (r_k / 2)` (`0 < R`, `0 < r_k`) and its first two
real parts vanish on `Ioo a₂ b₂ ⊆ Ioo (-R - r_k / 2) (R + r_k / 2)` (`a₂ < b₂`), then the real
parts of `Ψ 0`, `deriv Ψ 0`, and `deriv (deriv Ψ) 0` in coordinates `0, 1` all vanish. -/
lemma jet_zero_of_holo_limit_zero {R r_k a₂ b₂ : ℝ}
    (hR : 0 < R) (hrk : 0 < r_k) (hab₂ : a₂ < b₂)
    (hIoo_sub : Ioo a₂ b₂ ⊆ Ioo (-R - r_k / 2) (R + r_k / 2))
    {Ψ : ℂ → (Fin 5 → ℂ)} (hΨ_holo : DifferentiableOn ℂ Ψ (openComplexBox R (r_k / 2)))
    (hV_ab : ∀ t ∈ Ioo a₂ b₂, ((Ψ (t : ℂ) 0).re, (Ψ (t : ℂ) 1).re) = (0, 0)) :
    ∀ idx : Fin 2,
      (Ψ 0 ⟨idx.val, by omega⟩).re = 0 ∧
      (deriv Ψ 0 ⟨idx.val, by omega⟩).re = 0 ∧
      (deriv (deriv Ψ) 0 ⟨idx.val, by omega⟩).re = 0 := by
  let J_big := Ioo (-R - r_k / 2) (R + r_k / 2)
  have h0_J : (0 : ℝ) ∈ J_big := ⟨by linarith, by linarith⟩
  have hdΨ_holo : DifferentiableOn ℂ (deriv Ψ) (openComplexBox R (r_k / 2)) :=
    (hΨ_holo.analyticOnNhd (isOpen_openComplexBox R _)).deriv.differentiableOn
  intro idx
  let j : Fin 5 := ⟨idx.val, by omega⟩
  let π_j : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j
  have hAn0 := analyticOnNhd_re_of_differentiableOn_box (half_pos hrk)
    (differentiableOn_pi.mp hΨ_holo j)
  have hAn1 := analyticOnNhd_re_of_differentiableOn_box (half_pos hrk)
    (differentiableOn_pi.mp hdΨ_holo j)
  have hV_J : ∀ t ∈ J_big, (Ψ (t : ℂ) j).re = 0 := by
    refine analyticOnNhd_eq_zero_of_eq_zero_on_sub_Ioo hab₂ hIoo_sub hAn0.1 fun t ht => ?_
    fin_cases idx
    · exact congrArg Prod.fst (hV_ab t ht)
    · exact congrArg Prod.snd (hV_ab t ht)
  have hd1_J : ∀ t ∈ J_big, (deriv Ψ (t : ℂ) j).re = 0 := fun t ht => by
    have hU2 : (t : ℂ) ∈ openComplexBox R (r_k / 2) := ofReal_mem_openComplexBox (half_pos hrk) ht
    have hproj : deriv (fun w => Ψ w j) (t : ℂ) = deriv Ψ (t : ℂ) j :=
      (π_j.hasFDerivAt.comp_hasDerivAt (t : ℂ)
        (hΨ_holo.differentiableAt ((isOpen_openComplexBox R _).mem_nhds hU2)).hasDerivAt).deriv
    rw [← hproj, ← hAn0.2 t ht]
    have hev : (fun s : ℝ => (Ψ (s : ℂ) j).re) =ᶠ[𝓝 t] (0 : ℝ → ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hV_J s hs
    rw [hev.deriv_eq]; simp
  have hd2_0 : (deriv (deriv Ψ) 0 j).re = 0 := by
    have hU2_0 : (0 : ℂ) ∈ openComplexBox R (r_k / 2) :=
      zero_mem_openComplexBox hR (half_pos hrk)
    have hproj : deriv (fun w => deriv Ψ w j) 0 = deriv (deriv Ψ) 0 j :=
      (π_j.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
        (hdΨ_holo.differentiableAt ((isOpen_openComplexBox R _).mem_nhds hU2_0)).hasDerivAt).deriv
    have h0_coe := hAn1.2 0 h0_J; simp only [Complex.ofReal_zero] at h0_coe
    rw [← hproj, ← h0_coe]
    have hev : (fun s : ℝ => (deriv Ψ (s : ℂ) j).re) =ᶠ[𝓝 (0 : ℝ)] (0 : ℝ → ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_J) fun s hs => hd1_J s hs
    rw [hev.deriv_eq]; simp
  exact ⟨by simpa using hV_J 0 h0_J, by simpa using hd1_J 0 h0_J, hd2_0⟩

/-- Complex first and second derivative formulas for `Φ_sec n w = (ρ n)⁻¹ • (Φ_C u_n w - Φ_C u₀ w)`. -/
lemma deriv_Φ_sec_formulas {α₁ : Type*} [MeasurableSpace α₁] {R : ℝ} {k : ℕ}
    (hR : 0 < R) (C₁ : R25ChartSystem R α₁) {u₀ : α₁} (hu₀ : u₀ ∈ C₁.GoodMark)
    (hk₀ : C₁.chartIdx u₀ = k) {u_seq : ℕ → α₁} {ρ : ℕ → ℝ}
    (hu_seq : ∀ n, u_seq n ∈ C₁.GoodMark ∧ C₁.chartIdx (u_seq n) = k) :
    (∀ n, ∀ w ∈ openComplexBox R (C₁.r_chart k),
      deriv (fun z => ((ρ n : ℂ))⁻¹ • (C₁.Φ_C (u_seq n) z - C₁.Φ_C u₀ z)) w =
        ((ρ n : ℂ))⁻¹ • (deriv (C₁.Φ_C (u_seq n)) w - deriv (C₁.Φ_C u₀) w)) ∧
    (∀ n, deriv (deriv (fun z => ((ρ n : ℂ))⁻¹ • (C₁.Φ_C (u_seq n) z - C₁.Φ_C u₀ z))) 0 =
      ((ρ n : ℂ))⁻¹ • (deriv (deriv (C₁.Φ_C (u_seq n))) 0 - deriv (deriv (C₁.Φ_C u₀)) 0)) := by
  set r_k := C₁.r_chart k
  have hrk : 0 < r_k := C₁.r_chart_pos k
  have hΦ₀_Uk : DifferentiableOn ℂ (C₁.Φ_C u₀) (openComplexBox R r_k) := by
    simpa [r_k, hk₀] using C₁.Φ_holo u₀ hu₀
  have hd1 : ∀ n, ∀ w ∈ openComplexBox R r_k,
      deriv (fun z => ((ρ n : ℂ))⁻¹ • (C₁.Φ_C (u_seq n) z - C₁.Φ_C u₀ z)) w =
        ((ρ n : ℂ))⁻¹ • (deriv (C₁.Φ_C (u_seq n)) w - deriv (C₁.Φ_C u₀) w) := by
    intro n w hw
    rcases hu_seq n with ⟨hun, hkn⟩
    have h1 := ((by simpa [r_k, hkn] using C₁.Φ_holo _ hun :
      DifferentiableOn ℂ _ (openComplexBox R r_k))).differentiableAt
      ((isOpen_openComplexBox R r_k).mem_nhds hw)
    have h0 := hΦ₀_Uk.differentiableAt ((isOpen_openComplexBox R r_k).mem_nhds hw)
    exact ((h1.hasDerivAt.fun_sub h0.hasDerivAt).const_smul ((ρ n : ℂ)⁻¹)).deriv
  refine ⟨hd1, fun n => ?_⟩
  rcases hu_seq n with ⟨hun, hkn⟩
  have h0_mem : (0 : ℂ) ∈ openComplexBox R r_k := zero_mem_openComplexBox hR hrk
  have heq : EqOn (deriv (fun z => ((ρ n : ℂ))⁻¹ • (C₁.Φ_C (u_seq n) z - C₁.Φ_C u₀ z)))
      (fun w => ((ρ n : ℂ))⁻¹ • (deriv (C₁.Φ_C (u_seq n)) w - deriv (C₁.Φ_C u₀) w))
      (openComplexBox R r_k) := fun w hw => hd1 n w hw
  rw [heq.deriv (isOpen_openComplexBox R r_k) h0_mem]
  have h1 := (((by simpa [r_k, hkn] using C₁.Φ_holo _ hun :
    DifferentiableOn ℂ _ (openComplexBox R r_k))).analyticOnNhd
    (isOpen_openComplexBox R r_k)).deriv.differentiableOn.differentiableAt
    ((isOpen_openComplexBox R r_k).mem_nhds h0_mem)
  have h0 := (hΦ₀_Uk.analyticOnNhd
    (isOpen_openComplexBox R r_k)).deriv.differentiableOn.differentiableAt
    ((isOpen_openComplexBox R r_k).mem_nhds h0_mem)
  exact ((h1.hasDerivAt.fun_sub h0.hasDerivAt).const_smul ((ρ n : ℂ)⁻¹)).deriv

/-- Real-analytic frame matrix `N(t)` defined by `N Y_0 = V'` and `N D_0 = D_dot + H_* Y_0`
(`R25` Proof L118–122). -/
noncomputable def limitFrameMat {α₁ : Type*} [MeasurableSpace α₁] {R : ℝ} {q : ℕ}
    (C₁ : R25ChartSystem R α₁) (u₀ : α₁) (Ψ : ℂ → (Fin 5 → ℂ))
    (c_star : Fin (q + 1) → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D₀_raw : ℝ × ℝ := ((C₁.Φ_C u₀ (t : ℂ) 2).re, (C₁.Φ_C u₀ (t : ℂ) 3).re)
  let Y₀_raw : ℝ × ℝ := ((deriv (C₁.Φ_C u₀) (t : ℂ) 0).re, (deriv (C₁.Φ_C u₀) (t : ℂ) 1).re)
  let D_dot : ℝ × ℝ := ((Ψ (t : ℂ) 2).re, (Ψ (t : ℂ) 3).re)
  let deriv_V : ℝ × ℝ := ((deriv Ψ (t : ℂ) 0).re, (deriv Ψ (t : ℂ) 1).re)
  let H_star : ℝ := - (polyOfCoeffs c_star).eval t - (Ψ (t : ℂ) 4).re
  matrixOfFrameR D₀_raw Y₀_raw (D_dot + H_star • Y₀_raw) deriv_V

/-- Convergence in Lebesgue measure on `Ioo a₂ b₂` of `[E_0, E_m] / ρ_m` to `[E_0, N E_0]`
(`R25` Proof L118–123). -/
lemma secant_det_close_to_frame_mat
    {α₁ : Type*} [MeasurableSpace α₁] {R a₂ b₂ : ℝ} {q k : ℕ}
    (C₁ : R25ChartSystem R α₁)
    (ha₂_lo : -R ≤ a₂) (hab₂ : a₂ < b₂) (hb₂_hi : b₂ ≤ R)
    {u₀ : α₁} (hu₀ : u₀ ∈ C₁.GoodMark) (hk₀ : C₁.chartIdx u₀ = k)
    {u_seq : ℕ → α₁} {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ)
    (hu_seq : ∀ m, u_seq m ∈ C₁.GoodMark ∧ C₁.chartIdx (u_seq m) = k)
    (hρ_pos : ∀ m, 0 < ‖C₁.jet (u_seq m) - C₁.jet u₀‖)
    (hρ_tend : Tendsto (fun m => ‖C₁.jet (u_seq m) - C₁.jet u₀‖) atTop (𝓝 0))
    {c_m : ℕ → Fin (q + 1) → ℝ} {c_star : Fin (q + 1) → ℝ}
    (hc_tend : Tendsto c_m atTop (𝓝 c_star))
    {Ψ : ℂ → (Fin 5 → ℂ)}
    (hΨ_bd : ∀ w ∈ complexBox R (C₁.r_chart k / 2), ‖Ψ w‖ ≤ C₁.L_chart k)
    (hunif_Ψ : TendstoUniformlyOn
      (fun m w => ((‖C₁.jet (u_seq m) - C₁.jet u₀‖ : ℂ))⁻¹ • (C₁.Φ_C (u_seq m) w - C₁.Φ_C u₀ w))
      Ψ atTop (complexBox R (C₁.r_chart k / 2)))
    (hunif_d1Ψ : TendstoUniformlyOn
      (fun m w => ((‖C₁.jet (u_seq m) - C₁.jet u₀‖ : ℂ))⁻¹ •
        (deriv (C₁.Φ_C (u_seq m)) w - deriv (C₁.Φ_C u₀) w))
      (deriv Ψ) atTop (complexBox R (C₁.r_chart k / 3)))
    (hsub_vol : ∀ ε : ℝ, 0 < ε → ∃ C_lip : ℝ, 0 ≤ C_lip ∧ ∀ m : ℕ,
      volume { t ∈ Ioo a₂ b₂ | C_lip / ((ψ m : ℝ) + 1) <
        |(C₁.F_val (u_seq m) t - C₁.F_val u₀ t) / ‖C₁.jet (u_seq m) - C₁.jet u₀‖ +
          (polyOfCoeffs (c_m m)).eval t| } ≤ ENNReal.ofReal ε) :
    ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀,
      volume { t ∈ Ioo a₂ b₂ | δ ≤
        |det2R (C₁.E_vec u₀ t) (C₁.E_vec (u_seq m) t) / ‖C₁.jet (u_seq m) - C₁.jet u₀‖ -
          (if t ∈ Ioo a₂ b₂ then
            det2R (C₁.E_vec u₀ t) (matAppR (limitFrameMat C₁ u₀ Ψ c_star t) (C₁.E_vec u₀ t))
          else 0)| } ≤ ENNReal.ofReal ε := by
  have hR_pos : 0 < R := by linarith
  set r_k := C₁.r_chart k
  have hrk : 0 < r_k := C₁.r_chart_pos k
  set L_k := C₁.L_chart k
  let ρ_seq : ℕ → ℝ := fun m => ‖C₁.jet (u_seq m) - C₁.jet u₀‖
  let D_dot : ℝ → ℝ × ℝ := fun t => ((Ψ (t : ℂ) 2).re, (Ψ (t : ℂ) 3).re)
  let deriv_V : ℝ → ℝ × ℝ := fun t => ((deriv Ψ (t : ℂ) 0).re, (deriv Ψ (t : ℂ) 1).re)
  let G_dot : ℝ → ℝ := fun t => (Ψ (t : ℂ) 4).re
  let H_star : ℝ → ℝ := fun t => - (polyOfCoeffs c_star).eval t - G_dot t
  intro δ ε hδ hε
  have hex_Kc : ∃ K_c : ℝ, 1 ≤ K_c ∧
      volume { t ∈ Ioo a₂ b₂ | K_c < |C₁.c_coeff u₀ t| + ‖C₁.E_vec u₀ t‖ } ≤
        ENNReal.ofReal (ε / 2) := by
    let g_c : ℝ → ℝ := fun t => |C₁.c_coeff u₀ t| + ‖C₁.E_vec u₀ t‖
    have hg_meas : Measurable g_c :=
      (continuous_abs.measurable.comp (C₁.meas_c_coeff.comp (measurable_const.prodMk measurable_id))).add
        (continuous_norm.measurable.comp (C₁.measurable_E_vec.comp (measurable_const.prodMk measurable_id)))
    let A_seq : ℕ → Set ℝ := fun M => { t ∈ Ioo a₂ b₂ | ((M + 1 : ℕ) : ℝ) < g_c t }
    have hA_empty : (⋂ M : ℕ, A_seq M) = ∅ := by
      ext t; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨M, hM⟩ := exists_nat_gt (g_c t)
      have hlt : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self M
      exact ⟨M, fun h => not_lt.mpr (lt_trans hM hlt).le h.2⟩
    have hA0_fin : volume (A_seq 0) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
    have htend := tendsto_measure_iInter_atTop (μ := volume) (s := A_seq)
      (fun M => (measurableSet_Ioo.inter (measurableSet_lt measurable_const hg_meas)).nullMeasurableSet)
      (fun _ _ h _ (ht : _ ∈ A_seq _) =>
        ⟨ht.1, lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_right h 1) ht.2⟩) ⟨0, hA0_fin⟩
    rw [hA_empty, measure_empty] at htend
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε))))
    exact ⟨((M + 1 : ℕ) : ℝ), by exact_mod_cast Nat.le_add_left 1 M, (hM M le_rfl).le⟩
  obtain ⟨K_c, hKc1, hKc_vol⟩ := hex_Kc
  have hKc_pos : 0 < K_c := lt_of_lt_of_le zero_lt_one hKc1
  let M_Y : ℝ := L_k / (r_k / 2) + 1
  have hMY_pos : 0 < M_Y := add_pos_of_nonneg_of_pos
    (div_nonneg (C₁.L_chart_nonneg k) (half_pos hrk).le) zero_lt_one
  have h3MY_pos : 0 < 3 * M_Y := mul_pos (by norm_num) hMY_pos
  let M_H : ℝ := ((q + 1 : ℝ) * (R + 1) ^ q) * ‖c_star‖ + L_k + 1
  have hMH_pos : 0 < M_H := by have := C₁.L_chart_nonneg k; dsimp [M_H]; positivity
  have hH_bd : ∀ t ∈ Icc (-R) R, |H_star t| ≤ M_H := fun t ht => by
    have hp_bd : |(polyOfCoeffs c_star).eval t| ≤ ((q + 1 : ℝ) * (R + 1) ^ q) * ‖c_star‖ := by
      simpa [polyOfCoeffs] using abs_eval_polyOfCoeffs_sub_coeff_le hR_pos.le 0 c_star ht
    have hG_bd : |G_dot t| ≤ L_k := (Complex.abs_re_le_norm _).trans
      ((norm_le_pi_norm (Ψ (t : ℂ)) (4 : Fin 5)).trans
        (hΨ_bd (t : ℂ) (ofReal_mem_complexBox (half_pos hrk).le ht)))
    dsimp [H_star, M_H]
    have htri := abs_add_le (- (polyOfCoeffs c_star).eval t) (- G_dot t)
    rw [abs_neg, abs_neg, ← sub_eq_add_neg] at htri; linarith
  let η : ℝ := δ / (8 * K_c + 1)
  have hη : 0 < η := div_pos hδ (by linarith)
  obtain ⟨C_lip, hClip_nn, hSc_vol_all⟩ := hsub_vol (ε / 2) (half_pos hε)
  have h1_ev : ∀ᶠ m in atTop, ∀ w ∈ complexBox R (r_k / 2),
      ‖((ρ_seq m : ℂ))⁻¹ • (C₁.Φ_C (u_seq m) w - C₁.Φ_C u₀ w) - Ψ w‖ < min η (η / (3 * M_Y)) :=
    (Metric.tendstoUniformlyOn_iff.mp hunif_Ψ _ (lt_min hη (div_pos hη h3MY_pos))).mono
      fun m hm w hw => by have h := hm w hw; rw [dist_comm, dist_eq_norm] at h; exact h
  have h2_ev : ∀ᶠ m in atTop, ∀ w ∈ complexBox R (r_k / 3),
      ‖((ρ_seq m : ℂ))⁻¹ • (deriv (C₁.Φ_C (u_seq m)) w - deriv (C₁.Φ_C u₀) w) - deriv Ψ w‖ <
        η / K_c :=
    (Metric.tendstoUniformlyOn_iff.mp hunif_d1Ψ _ (div_pos hη hKc_pos)).mono
      fun m hm w hw => by have h := hm w hw; rw [dist_comm, dist_eq_norm] at h; exact h
  have h3_ev : ∀ᶠ m in atTop, ((q + 1 : ℝ) * (R + 1) ^ q) * ‖c_m m - c_star‖ < η / (3 * M_Y) := by
    have hK1_pos : 0 < (q + 1 : ℝ) * (R + 1) ^ q := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hc_tend ((η / (3 * M_Y)) / ((q + 1 : ℝ) * (R + 1) ^ q))
      (div_pos (div_pos hη h3MY_pos) hK1_pos)] with m hm
    rw [dist_eq_norm] at hm
    simpa [mul_div_cancel₀ _ hK1_pos.ne'] using mul_lt_mul_of_pos_left hm hK1_pos
  have h4_ev : ∀ᶠ m in atTop, C_lip / ((ψ m : ℝ) + 1) < η / (3 * M_Y) := by
    have ht0 : Tendsto (fun m : ℕ => C_lip / ((ψ m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [mul_zero, div_eq_mul_inv, one_div] using tendsto_const_nhds.mul
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ_mono.tendsto_atTop)
    filter_upwards [Metric.tendsto_nhds.mp ht0 _ (div_pos hη h3MY_pos)] with m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hClip_nn (by positivity))] at hm
  have h5_ev : ∀ᶠ m in atTop, M_H * (M_Y * ρ_seq m) < η := by
    have ht0 : Tendsto (fun m => M_H * (M_Y * ρ_seq m)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hρ_tend)
    filter_upwards [Metric.tendsto_nhds.mp ht0 η hη] with m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hMH_pos.le (mul_nonneg hMY_pos.le (hρ_pos _).le))] at hm
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h1_ev.and (h2_ev.and (h3_ev.and (h4_ev.and h5_ev))))
  refine ⟨N₀, fun m hm => ?_⟩
  rcases hN₀ m hm with ⟨hb1, hb2, hb3, hb4, hb5⟩
  let S_c_bad : Set ℝ := { t ∈ Ioo a₂ b₂ | C_lip / ((ψ m : ℝ) + 1) <
    |(C₁.F_val (u_seq m) t - C₁.F_val u₀ t) / ρ_seq m + (polyOfCoeffs (c_m m)).eval t| }
  have hsub_bad : { t ∈ Ioo a₂ b₂ | δ ≤
      |det2R (C₁.E_vec u₀ t) (C₁.E_vec (u_seq m) t) / ρ_seq m -
        (if t ∈ Ioo a₂ b₂ then
          det2R (C₁.E_vec u₀ t) (matAppR (limitFrameMat C₁ u₀ Ψ c_star t) (C₁.E_vec u₀ t))
        else 0)| } ⊆
      { t ∈ Ioo a₂ b₂ | K_c < |C₁.c_coeff u₀ t| + ‖C₁.E_vec u₀ t‖ } ∪ S_c_bad := by
    intro t ⟨ht_Ioo, hge_δ⟩
    by_cases hkc : K_c < |C₁.c_coeff u₀ t| + ‖C₁.E_vec u₀ t‖; · exact Or.inl ⟨ht_Ioo, hkc⟩
    by_cases hsc : t ∈ S_c_bad; · exact Or.inr hsc
    push Not at hkc
    have hsc_le : |(C₁.F_val (u_seq m) t - C₁.F_val u₀ t) / ρ_seq m +
        (polyOfCoeffs (c_m m)).eval t| ≤ C_lip / ((ψ m : ℝ) + 1) :=
      not_lt.mp fun hlt => hsc ⟨ht_Ioo, hlt⟩
    have ht_Icc : t ∈ Icc (-R) R := ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    rcases hu_seq m with ⟨hum, hkm⟩
    have ht_K2 : (t : ℂ) ∈ complexBox R (r_k / 2) := ofReal_mem_complexBox (half_pos hrk).le ht_Icc
    have ht_K3 : (t : ℂ) ∈ complexBox R (r_k / 3) := ofReal_mem_complexBox (by positivity) ht_Icc
    have ht_U2 : (t : ℂ) ∈ openComplexBox R (r_k / 2) :=
      ofReal_mem_openComplexBox (half_pos hrk) ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    have hN_app : matAppR (limitFrameMat C₁ u₀ Ψ c_star t) (C₁.E_vec u₀ t) =
        (D_dot t + H_star t • C₁.Y_R u₀ t) + C₁.c_coeff u₀ t • deriv_V t := by
      have hdet := C₁.frame_det_ne u₀ hu₀ t ht_Icc
      have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) (c : ℝ),
          matAppR M (u + c • v) = matAppR M u + c • matAppR M v := fun M u v c => by
        ext <;> simp [matAppR] <;> ring
      rw [R25ChartSystem.E_vec, hlin]; dsimp [limitFrameMat]
      rw [C₁.D_R_eq hu₀ ht_Icc, C₁.Y_R_eq hu₀ ht_Icc]
      rw [matrixOfFrameR_app_left hdet, matrixOfFrameR_app_right hdet]; rfl
    have hvec_decomp : (ρ_seq m)⁻¹ • (C₁.E_vec (u_seq m) t - C₁.E_vec u₀ t) -
        matAppR (limitFrameMat C₁ u₀ Ψ c_star t) (C₁.E_vec u₀ t) =
        (((ρ_seq m)⁻¹ • (C₁.D_R (u_seq m) t - C₁.D_R u₀ t) - D_dot t) +
          (((C₁.c_coeff (u_seq m) t - C₁.c_coeff u₀ t) / ρ_seq m - H_star t) • C₁.Y_R (u_seq m) t)) +
        ((H_star t • (C₁.Y_R (u_seq m) t - C₁.Y_R u₀ t)) +
          (C₁.c_coeff u₀ t • ((ρ_seq m)⁻¹ • (C₁.Y_R (u_seq m) t - C₁.Y_R u₀ t) - deriv_V t))) := by
      rw [hN_app]; dsimp [R25ChartSystem.E_vec]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul, div_eq_inv_mul] <;> ring
    have hΦ_m := hb1 (t : ℂ) ht_K2
    have hv1 : ‖(ρ_seq m)⁻¹ • (C₁.D_R (u_seq m) t - C₁.D_R u₀ t) - D_dot t‖ < η := by
      rw [C₁.D_R_eq hum ht_Icc, C₁.D_R_eq hu₀ ht_Icc, Prod.norm_def, max_lt_iff]
      refine ⟨?_, ?_⟩
      · have hre : (((ρ_seq m)⁻¹ • (((C₁.Φ_C (u_seq m) (t : ℂ) 2).re,
            (C₁.Φ_C (u_seq m) (t : ℂ) 3).re) - ((C₁.Φ_C u₀ (t : ℂ) 2).re,
            (C₁.Φ_C u₀ (t : ℂ) 3).re)) - D_dot t)).1 =
            ((((ρ_seq m : ℂ))⁻¹ • (C₁.Φ_C (u_seq m) (t : ℂ) - C₁.Φ_C u₀ (t : ℂ)) -
              Ψ (t : ℂ)) 2).re := by dsimp [D_dot]; simp
        rw [Real.norm_eq_abs, hre]
        exact lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ (2 : Fin 5)))
          (lt_of_lt_of_le hΦ_m (min_le_left _ _))
      · have hre : (((ρ_seq m)⁻¹ • (((C₁.Φ_C (u_seq m) (t : ℂ) 2).re,
            (C₁.Φ_C (u_seq m) (t : ℂ) 3).re) - ((C₁.Φ_C u₀ (t : ℂ) 2).re,
            (C₁.Φ_C u₀ (t : ℂ) 3).re)) - D_dot t)).2 =
            ((((ρ_seq m : ℂ))⁻¹ • (C₁.Φ_C (u_seq m) (t : ℂ) - C₁.Φ_C u₀ (t : ℂ)) -
              Ψ (t : ℂ)) 3).re := by dsimp [D_dot]; simp
        rw [Real.norm_eq_abs, hre]
        exact lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ (3 : Fin 5)))
          (lt_of_lt_of_le hΦ_m (min_le_left _ _))
    have hY_bd : ‖C₁.Y_R (u_seq m) t‖ ≤ M_Y := by
      have h1 := C₁.norm_deriv_Φ_C_le hum hkm ht_U2
      rw [C₁.Y_R_eq hum ht_Icc, Prod.norm_def, max_le_iff]
      exact ⟨((Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ (0 : Fin 5)).trans h1)).trans
          (by dsimp [M_Y, L_k, r_k]; linarith),
        ((Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ (1 : Fin 5)).trans h1)).trans
          (by dsimp [M_Y, L_k, r_k]; linarith)⟩
    have hv2 : ‖((C₁.c_coeff (u_seq m) t - C₁.c_coeff u₀ t) / ρ_seq m - H_star t) •
        C₁.Y_R (u_seq m) t‖ < η := by
      have hG_err : |(C₁.G_R (u_seq m) t - C₁.G_R u₀ t) / ρ_seq m - G_dot t| < η / (3 * M_Y) := by
        have hre4 : (C₁.G_R (u_seq m) t - C₁.G_R u₀ t) / ρ_seq m - G_dot t =
            ((((ρ_seq m : ℂ))⁻¹ • (C₁.Φ_C (u_seq m) (t : ℂ) - C₁.Φ_C u₀ (t : ℂ)) -
              Ψ (t : ℂ)) 4).re := by
          rw [C₁.G_R_eq hum ht_Icc, C₁.G_R_eq hu₀ ht_Icc, div_eq_inv_mul]; dsimp [G_dot]; simp
        rw [hre4]
        exact lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ (4 : Fin 5)))
          (lt_of_lt_of_le hΦ_m (min_le_right _ _))
      have hP_err : |(polyOfCoeffs (c_m m)).eval t - (polyOfCoeffs c_star).eval t| <
          η / (3 * M_Y) :=
        lt_of_le_of_lt (abs_eval_polyOfCoeffs_sub_coeff_le hR_pos.le c_star (c_m m) ht_Icc) hb3
      have hc_id : (C₁.c_coeff (u_seq m) t - C₁.c_coeff u₀ t) / ρ_seq m - H_star t =
          ((C₁.F_val (u_seq m) t - C₁.F_val u₀ t) / ρ_seq m + (polyOfCoeffs (c_m m)).eval t) -
          ((polyOfCoeffs (c_m m)).eval t - (polyOfCoeffs c_star).eval t) -
          ((C₁.G_R (u_seq m) t - C₁.G_R u₀ t) / ρ_seq m - G_dot t) := by
        dsimp [R25ChartSystem.F_val, H_star]; simp only [div_eq_mul_inv]; ring
      have hc_err : |(C₁.c_coeff (u_seq m) t - C₁.c_coeff u₀ t) / ρ_seq m - H_star t| <
          η / M_Y := by
        rw [hc_id]
        have htri1 := abs_sub (((C₁.F_val (u_seq m) t - C₁.F_val u₀ t) / ρ_seq m +
            (polyOfCoeffs (c_m m)).eval t) -
            ((polyOfCoeffs (c_m m)).eval t - (polyOfCoeffs c_star).eval t))
          ((C₁.G_R (u_seq m) t - C₁.G_R u₀ t) / ρ_seq m - G_dot t)
        have htri2 := abs_sub ((C₁.F_val (u_seq m) t - C₁.F_val u₀ t) / ρ_seq m +
            (polyOfCoeffs (c_m m)).eval t)
          ((polyOfCoeffs (c_m m)).eval t - (polyOfCoeffs c_star).eval t)
        have h3eq : η / (3 * M_Y) + η / (3 * M_Y) + η / (3 * M_Y) = η / M_Y := by
          have : M_Y ≠ 0 := hMY_pos.ne'; field_simp; ring
        linarith
      rw [norm_smul, Real.norm_eq_abs]
      calc |(C₁.c_coeff (u_seq m) t - C₁.c_coeff u₀ t) / ρ_seq m - H_star t| * ‖C₁.Y_R (u_seq m) t‖
          ≤ |(C₁.c_coeff (u_seq m) t - C₁.c_coeff u₀ t) / ρ_seq m - H_star t| * M_Y :=
            mul_le_mul_of_nonneg_left hY_bd (abs_nonneg _)
        _ < (η / M_Y) * M_Y := mul_lt_mul_of_pos_right hc_err hMY_pos
        _ = η := div_mul_cancel₀ η hMY_pos.ne'
    have hv3 : ‖H_star t • (C₁.Y_R (u_seq m) t - C₁.Y_R u₀ t)‖ < η := by
      have h1 := C₁.norm_deriv_Φ_C_sub_le hu₀ hum hk₀ hkm ht_U2
      have hY_sub : ‖C₁.Y_R (u_seq m) t - C₁.Y_R u₀ t‖ ≤ M_Y * ρ_seq m := by
        rw [C₁.Y_R_eq hum ht_Icc, C₁.Y_R_eq hu₀ ht_Icc, Prod.norm_def, max_le_iff]
        exact ⟨((Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ (0 : Fin 5)).trans h1)).trans
            (mul_le_mul_of_nonneg_right (by dsimp [M_Y, L_k, r_k]; linarith) (hρ_pos _).le),
          ((Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ (1 : Fin 5)).trans h1)).trans
            (mul_le_mul_of_nonneg_right (by dsimp [M_Y, L_k, r_k]; linarith) (hρ_pos _).le)⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact lt_of_le_of_lt (mul_le_mul (hH_bd t ht_Icc) hY_sub (norm_nonneg _) hMH_pos.le) hb5
    have hv4 : ‖C₁.c_coeff u₀ t •
        ((ρ_seq m)⁻¹ • (C₁.Y_R (u_seq m) t - C₁.Y_R u₀ t) - deriv_V t)‖ < η := by
      have hd_m := hb2 (t : ℂ) ht_K3
      have hY_err : ‖(ρ_seq m)⁻¹ • (C₁.Y_R (u_seq m) t - C₁.Y_R u₀ t) - deriv_V t‖ < η / K_c := by
        rw [C₁.Y_R_eq hum ht_Icc, C₁.Y_R_eq hu₀ ht_Icc, Prod.norm_def, max_lt_iff]
        refine ⟨?_, ?_⟩
        · have hc0 : ((ρ_seq m)⁻¹ • (((deriv (C₁.Φ_C (u_seq m)) (t : ℂ) 0).re,
              (deriv (C₁.Φ_C (u_seq m)) (t : ℂ) 1).re) - ((deriv (C₁.Φ_C u₀) (t : ℂ) 0).re,
              (deriv (C₁.Φ_C u₀) (t : ℂ) 1).re)) - deriv_V t).1 =
              ((((ρ_seq m : ℂ))⁻¹ • (deriv (C₁.Φ_C (u_seq m)) (t : ℂ) - deriv (C₁.Φ_C u₀) (t : ℂ)) -
                deriv Ψ (t : ℂ)) 0).re := by dsimp [deriv_V]; simp
          rw [Real.norm_eq_abs, hc0]
          exact lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ (0 : Fin 5))) hd_m
        · have hc1 : ((ρ_seq m)⁻¹ • (((deriv (C₁.Φ_C (u_seq m)) (t : ℂ) 0).re,
              (deriv (C₁.Φ_C (u_seq m)) (t : ℂ) 1).re) - ((deriv (C₁.Φ_C u₀) (t : ℂ) 0).re,
              (deriv (C₁.Φ_C u₀) (t : ℂ) 1).re)) - deriv_V t).2 =
              ((((ρ_seq m : ℂ))⁻¹ • (deriv (C₁.Φ_C (u_seq m)) (t : ℂ) - deriv (C₁.Φ_C u₀) (t : ℂ)) -
                deriv Ψ (t : ℂ)) 1).re := by dsimp [deriv_V]; simp
          rw [Real.norm_eq_abs, hc1]
          exact lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ (1 : Fin 5))) hd_m
      have hc0_le : |C₁.c_coeff u₀ t| ≤ K_c := by linarith [norm_nonneg (C₁.E_vec u₀ t)]
      rw [norm_smul, Real.norm_eq_abs]
      calc |C₁.c_coeff u₀ t| * ‖(ρ_seq m)⁻¹ • (C₁.Y_R (u_seq m) t - C₁.Y_R u₀ t) - deriv_V t‖
          ≤ K_c * ‖(ρ_seq m)⁻¹ • (C₁.Y_R (u_seq m) t - C₁.Y_R u₀ t) - deriv_V t‖ :=
            mul_le_mul_of_nonneg_right hc0_le (norm_nonneg _)
        _ < K_c * (η / K_c) := mul_lt_mul_of_pos_left hY_err hKc_pos
        _ = η := mul_div_cancel₀ η hKc_pos.ne'
    have htot_norm : ‖(ρ_seq m)⁻¹ • (C₁.E_vec (u_seq m) t - C₁.E_vec u₀ t) -
        matAppR (limitFrameMat C₁ u₀ Ψ c_star t) (C₁.E_vec u₀ t)‖ < 4 * η := by
      rw [hvec_decomp]
      calc ‖_‖ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ < (η + η) + (η + η) := add_lt_add (add_lt_add hv1 hv2) (add_lt_add hv3 hv4)
        _ = 4 * η := by ring
    have hE0_le : ‖C₁.E_vec u₀ t‖ ≤ K_c := by linarith [abs_nonneg (C₁.c_coeff u₀ t)]
    have hlt_δ : |det2R (C₁.E_vec u₀ t) (C₁.E_vec (u_seq m) t) / ρ_seq m -
        (if t ∈ Ioo a₂ b₂ then
          det2R (C₁.E_vec u₀ t) (matAppR (limitFrameMat C₁ u₀ Ψ c_star t) (C₁.E_vec u₀ t))
        else 0)| < δ := by
      simp only [ht_Ioo, ↓reduceIte]
      rw [det2R_div_eq_sub_smul _ _ (hρ_pos _).ne']
      have hle1 : |det2R (C₁.E_vec u₀ t) ((ρ_seq m)⁻¹ • (C₁.E_vec (u_seq m) t - C₁.E_vec u₀ t)) -
          det2R (C₁.E_vec u₀ t) (matAppR (limitFrameMat C₁ u₀ Ψ c_star t) (C₁.E_vec u₀ t))| ≤
          8 * K_c * η := by
        calc |det2R (C₁.E_vec u₀ t) _ - det2R (C₁.E_vec u₀ t) _|
            ≤ 2 * ‖C₁.E_vec u₀ t‖ * ‖_‖ := abs_det2R_sub_le _ _ _
          _ ≤ 2 * K_c * (4 * η) := mul_le_mul (mul_le_mul_of_nonneg_left hE0_le zero_le_two)
              htot_norm.le (norm_nonneg _) (by positivity)
          _ = 8 * K_c * η := by ring
      have hlt2 : 8 * K_c * η < δ := by
        dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      exact lt_of_le_of_lt hle1 hlt2
    exact False.elim (not_lt_of_ge hge_δ hlt_δ)
  calc volume _ ≤ volume { t ∈ Ioo a₂ b₂ | K_c < |C₁.c_coeff u₀ t| + ‖C₁.E_vec u₀ t‖ } +
          volume S_c_bad := (measure_mono hsub_bad).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hKc_vol (hSc_vol_all m)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Convergence in Lebesgue measure on `Ioo a₂ b₂` of `[E_0, E_m] / ρ_m` to `W(V, a_*)`
(`R25` Proof L124–126). -/
lemma secant_det_close_to_W_form
    {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂] {R a₂ b₂ : ℝ} {k : ℕ}
    (ν₂ : Measure (ℝ × α₂)) [IsProbabilityMeasure ν₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    (ha₂_lo : -R ≤ a₂) (hab₂ : a₂ < b₂) (hb₂_hi : b₂ ≤ R)
    (hν₂_unif : ν₂.map Prod.fst = unifIooMeasure a₂ b₂)
    {M_l : ℕ → ℕ} {r : ℝ × α₁} (hu₀ : r.2 ∈ C₁.GoodMark) (hk₀ : C₁.chartIdx r.2 = k)
    (hcut₀ : ∀ l, ν₂ { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1))
    {r_sub : ℕ → ℝ × α₁}
    (hr_sub : ∀ m, (r_sub m).2 ∈ C₁.GoodMark ∧ C₁.chartIdx (r_sub m).2 = k ∧
      ∀ l, ν₂ { b | (r_sub m, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1))
    (hρ_pos : ∀ m, 0 < ‖C₁.jet (r_sub m).2 - C₁.jet r.2‖)
    (hρ_tend : Tendsto (fun m => ‖C₁.jet (r_sub m).2 - C₁.jet r.2‖) atTop (𝓝 0))
    {Ψ : ℂ → (Fin 5 → ℂ)} {a_star : ℝ}
    (hunif_Ψ : TendstoUniformlyOn
      (fun m w => ((‖C₁.jet (r_sub m).2 - C₁.jet r.2‖ : ℂ))⁻¹ •
        (C₁.Φ_C (r_sub m).2 w - C₁.Φ_C r.2 w))
      Ψ atTop (complexBox R (C₁.r_chart k / 2)))
    (ha_tend_all : Tendsto (fun m => (C₁.k_scale (r_sub m).2 - C₁.k_scale r.2) /
        (C₁.k_scale r.2 * ‖C₁.jet (r_sub m).2 - C₁.jet r.2‖)) atTop (𝓝 a_star))
    {f₂ : ℝ → ℝ} (hf₂_meas : Measurable f₂)
    (hf₂_eq : ∀ t ∈ Ioo a₂ b₂, f₂ t =
      C₁.W_form r.2 t (((Ψ (t : ℂ) 0).re, (Ψ (t : ℂ) 1).re), a_star)) :
    ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀,
      volume { t ∈ Ioo a₂ b₂ | δ ≤
        |det2R (C₁.E_vec r.2 t) (C₁.E_vec (r_sub m).2 t) /
          ‖C₁.jet (r_sub m).2 - C₁.jet r.2‖ - f₂ t| } ≤ ENNReal.ofReal ε := by
  set r_k := C₁.r_chart k
  have hrk : 0 < r_k := C₁.r_chart_pos k
  let ρ_sub : ℕ → ℝ := fun m => ‖C₁.jet (r_sub m).2 - C₁.jet r.2‖
  let X_sec : ℕ → ℝ → ℝ := fun m t => det2R (C₁.E_vec r.2 t) (C₁.E_vec (r_sub m).2 t) / ρ_sub m
  have hIoo_sub_Icc : Ioo a₂ b₂ ⊆ Icc (-R) R := fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  intro δ ε hδ hε
  have htend_dyad : Tendsto (fun l : ℕ => (b₂ - a₂) * (2 * (1 / 2 : ℝ) ^ (l + 1))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)))
  obtain ⟨l, hl_ev⟩ := eventually_atTop.mp (htend_dyad.eventually (gt_mem_nhds (half_pos hε)))
  have hl : (b₂ - a₂) * (2 * (1 / 2 : ℝ) ^ (l + 1)) ≤ ε / 2 := (hl_ev l le_rfl).le
  let Cut : ℕ → Set ℝ := fun m =>
    { t ∈ Ioo a₂ b₂ | (r.2, t) ∈ C₁.GoodEval ∧ ((r_sub m).2, t) ∈ C₁.GoodEval ∧
      C₁.m_cut r.2 t ≤ M_l l ∧ C₁.m_cut (r_sub m).2 t ≤ M_l l }
  have hCut_meas : ∀ m, MeasurableSet (Cut m) := fun m => measurableSet_Ioo.inter <|
    ((measurable_const.prodMk measurable_id) C₁.meas_goodEval).inter <|
    ((measurable_const.prodMk measurable_id) C₁.meas_goodEval).inter <|
    (measurableSet_le (C₁.meas_m_cut.comp (measurable_const.prodMk measurable_id))
      measurable_const).inter
    (measurableSet_le (C₁.meas_m_cut.comp (measurable_const.prodMk measurable_id))
      measurable_const)
  have hCut_compl_vol : ∀ m, volume (Ioo a₂ b₂ \ Cut m) ≤ ENNReal.ofReal (ε / 2) := fun m => by
    have hcutn := (hr_sub m).2.2
    have hpre : Prod.fst ⁻¹' (Ioo a₂ b₂ \ Cut m) ⊆
        { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ∪
        { b | (r_sub m, b) ∉ GoodPairCut C₁ C₂ (M_l l) } := by
      intro b ⟨hb_Ioo, hnot_cut⟩
      by_cases hg0 : (r, b) ∉ GoodPairCut C₁ C₂ (M_l l); · exact Or.inl hg0
      by_cases hgn : (r_sub m, b) ∉ GoodPairCut C₁ C₂ (M_l l); · exact Or.inr hgn
      push Not at hg0 hgn
      rcases hg0 with ⟨_, _, _, _, he1_0, _, hm1_0, _, _⟩
      rcases hgn with ⟨_, _, _, _, he1_n, _, hm1_n, _, _⟩
      exact False.elim (hnot_cut ⟨hb_Ioo, he1_0, he1_n, hm1_0, hm1_n⟩)
    have hν_le : ν₂ (Prod.fst ⁻¹' (Ioo a₂ b₂ \ Cut m)) ≤
        (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (l + 1) := by
      calc ν₂ _ ≤ ν₂ _ + ν₂ _ := (measure_mono hpre).trans (measure_union_le _ _)
        _ ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1) + (1 / 2 : ℝ≥0∞) ^ (l + 1) := add_le_add (hcut₀ l) (hcutn l)
        _ = (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (l + 1) := (two_mul _).symm
    have h2eq : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (l + 1) =
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (l + 1)) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (by positivity), one_div, one_div,
        ENNReal.ofReal_inv_of_pos zero_lt_two, ← h2]
    have hle1 : volume (Ioo a₂ b₂ \ Cut m) ≤
        ENNReal.ofReal ((b₂ - a₂) * (2 * (1 / 2 : ℝ) ^ (l + 1))) := by
      rw [volume_eq_mul_unifIoo_preimage hab₂ hν₂_unif
          (measurableSet_Ioo.diff (hCut_meas m)) Set.sdiff_subset,
        ENNReal.ofReal_mul (sub_pos.mpr hab₂).le, ← h2eq]
      exact mul_le_mul_of_nonneg_left hν_le (by positivity)
    exact hle1.trans (ENNReal.ofReal_le_ofReal hl)
  let BadCut : ℕ → Set ℝ := fun m => { t ∈ Cut m | δ ≤ |X_sec m t - f₂ t| }
  have hX_meas : ∀ m, Measurable (X_sec m) := fun m => by
    have hE0 : Measurable (fun t : ℝ => C₁.E_vec r.2 t) :=
      C₁.measurable_E_vec.comp (measurable_const.prodMk measurable_id)
    have hEm : Measurable (fun t : ℝ => C₁.E_vec (r_sub m).2 t) :=
      C₁.measurable_E_vec.comp (measurable_const.prodMk measurable_id)
    exact ((hE0.fst.mul hEm.snd).sub (hE0.snd.mul hEm.fst)).div_const _
  have hBadCut_meas : ∀ m, MeasurableSet (BadCut m) := fun m =>
    (hCut_meas m).inter (measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hX_meas m).sub hf₂_meas)))
  let Tail : ℕ → Set ℝ := fun N => ⋃ m ≥ N, BadCut m
  have hTail_meas : ∀ N, MeasurableSet (Tail N) := fun N =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hBadCut_meas m
  have hTail_empty : (⋂ N : ℕ, Tail N) = ∅ := by
    ext t; simp only [Set.mem_empty_iff_false, iff_false]; intro hmem
    have hfreq : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ t ∈ BadCut m := fun N => by
      have h1 := Set.mem_iInter.mp hmem N
      simp only [Tail, Set.mem_iUnion, exists_prop] at h1; exact h1
    let τ : ℕ → ℕ := fun j => Nat.rec (Classical.choose (hfreq 0))
      (fun _ prev => Classical.choose (hfreq (prev + 1))) j
    have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun j =>
      Nat.lt_of_succ_le (Classical.choose_spec (hfreq (τ j + 1))).1
    have hτ_bad : ∀ j : ℕ, t ∈ BadCut (τ j) := fun j => by
      cases j with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ j => exact (Classical.choose_spec (hfreq (τ j + 1))).2
    rcases (hτ_bad 0).1 with ⟨ht_Ioo, he0, _, hm0, _⟩
    have ht_Icc : t ∈ Icc (-R) R := hIoo_sub_Icc ht_Ioo
    have ht_K2 : (t : ℂ) ∈ complexBox R (r_k / 2) := ofReal_mem_complexBox (half_pos hrk).le ht_Icc
    have hV_tend : Tendsto (fun j => (ρ_sub (τ j))⁻¹ •
        (((C₁.Φ_C (r_sub (τ j)).2 (t : ℂ) 0).re, (C₁.Φ_C (r_sub (τ j)).2 (t : ℂ) 1).re) -
          ((C₁.Φ_C r.2 (t : ℂ) 0).re, (C₁.Φ_C r.2 (t : ℂ) 1).re))) atTop
        (𝓝 ((Ψ (t : ℂ) 0).re, (Ψ (t : ℂ) 1).re)) := by
      have hun := (hunif_Ψ.tendsto_at ht_K2).comp hτ_mono.tendsto_atTop
      have hc0 := (Complex.reCLM.continuous.tendsto _).comp ((tendsto_pi_nhds.mp hun) 0)
      have hc1 := (Complex.reCLM.continuous.tendsto _).comp ((tendsto_pi_nhds.mp hun) 1)
      exact (hc0.prodMk_nhds hc1).congr fun j => by dsimp [ρ_sub, Function.comp_def]; ext <;> simp
    have hsec := C₁.secant_test hu₀ he0 ht_Icc hk₀ hm0
      (fun j => (r_sub (τ j)).2) (fun _ => t) (fun j => ρ_sub (τ j))
      ((Ψ (t : ℂ) 0).re, (Ψ (t : ℂ) 1).re) a_star 1
      (fun j => by
        rcases hr_sub (τ j) with ⟨huj, hkj, _⟩
        rcases (hτ_bad j).1 with ⟨_, _, hej, _, hmj⟩
        exact ⟨huj, hej, ht_Icc, (hρ_pos _).ne', hkj, hmj, by
          rw [sub_self, abs_zero, add_zero, one_mul, abs_of_pos (hρ_pos _)]⟩)
      (hρ_tend.comp hτ_mono.tendsto_atTop) hV_tend (ha_tend_all.comp hτ_mono.tendsto_atTop)
    have hsec' : Tendsto (fun j => X_sec (τ j) t) atTop (𝓝 (f₂ t)) := by
      rw [hf₂_eq t ht_Ioo]
      refine hsec.congr fun j => ?_
      rcases hr_sub (τ j) with ⟨huj, _, _⟩
      change det2R _ _ / ρ_sub (τ j) = det2R (C₁.E_vec r.2 t) (C₁.E_vec (r_sub (τ j)).2 t) / ρ_sub (τ j)
      rw [C₁.E_vec_eq hu₀ ht_Icc, C₁.E_vec_eq huj ht_Icc]
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsec' δ hδ)
    have hlt := hJ J le_rfl; rw [Real.dist_eq] at hlt
    exact not_lt_of_ge (hτ_bad J).2 hlt
  have hT0_fin : volume (Tail 0) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun t ht => by
      simp only [Tail, Set.mem_iUnion, exists_prop] at ht
      rcases ht with ⟨m, _, hm⟩; exact hm.1.1)
  have htend := tendsto_measure_iInter_atTop (μ := volume) (s := Tail)
    (fun N => (hTail_meas N).nullMeasurableSet)
    (fun N₁ N₂ h t ht => by
      simp only [Tail, Set.mem_iUnion, exists_prop] at ht ⊢
      rcases ht with ⟨m, hm, hb⟩; exact ⟨m, h.trans hm, hb⟩) ⟨0, hT0_fin⟩
  rw [hTail_empty, measure_empty] at htend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε))))
  refine ⟨N₀, fun m hm => ?_⟩
  have hsub : { t ∈ Ioo a₂ b₂ | δ ≤ |X_sec m t - f₂ t| } ⊆ (Ioo a₂ b₂ \ Cut m) ∪ Tail N₀ :=
    fun t ⟨ht, hge⟩ => by
      by_cases hc : t ∈ Cut m
      · exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, hc, hge⟩⟩)
      · exact Or.inl ⟨ht, hc⟩
  calc volume { t ∈ Ioo a₂ b₂ | δ ≤ |X_sec m t - f₂ t| }
      ≤ volume (Ioo a₂ b₂ \ Cut m) + volume (Tail N₀) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (hCut_compl_vol m) (hN₀ N₀ le_rfl).le
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end SmallParameterStandardMap.R27.Step4
