module

public import SmallParameterStandardMap.Convergence.R27.Step4f_PartSystem

@[expose] public section

/-!
# R27 Step 4 (`R25` Part 2 Assembly): Holomorphic Position Derivatives Along Disjoint Parts

Completes `R25` Part 2a and Part 2b (excluding unit column speed, proved in `Step5a_UnitColumnSpeed`):
- `R25PartSystem.HasPartDerivs`: almost-everywhere holomorphic secant derivatives `Φ_dot_C` on
  `openComplexBox R (r_k / 2)` agreeing with the jointly measurable `Φ_dot_R` and `deriv_Φ_dot_R`
  on `[-R, R]` and satisfying uniform first-order Taylor bounds on `complexBox R (r_k / 3)`.
- `build_r25_part_system` & `build_r25_col_part_system`: symmetric row and column constructors
  (`R25` Proof L128–132).
-/

namespace SmallParameterStandardMap.R27.Step4

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3

/-- Pointwise holomorphic Taylor/secant derivative specification at `(h, r)` on `P.Part p`
(`R25` Part 2 & Part 3, L64–70, L130–132). -/
def R25PartSystem.HasPartDerivsAt {H α : Type*} [MeasurableSpace H] [MeasurableSpace α]
    {R : ℝ} {C : R25ChartSystem R α} {a b : H → ℝ}
    (P : R25PartSystem H R α C a b) (h : H) (r : ℝ × α) : Prop :=
  ∀ p : ℕ, (h, r) ∈ P.Part p →
    let k := P.chart_part p
    let r_k := C.r_chart k
    ∃ Φ_dot_C : ℂ → (Fin 5 → ℂ),
      DifferentiableOn ℂ Φ_dot_C (openComplexBox R (r_k / 2)) ∧
      (∀ w ∈ complexBox R (r_k / 2), ‖Φ_dot_C w‖ ≤ C.L_chart k * P.lip_part p) ∧
      (∀ x ∈ Icc (-R) R, P.Φ_dot_R (h, r) x = fun j => (Φ_dot_C (x : ℂ) j).re) ∧
      (∀ x ∈ Icc (-R) R, P.deriv_Φ_dot_R (h, r) x = fun j => (deriv Φ_dot_C (x : ℂ) j).re) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r' : ℝ × α,
        (h, r') ∈ P.Part p → |r'.1 - r.1| < δ →
          |C.k_scale r'.2 - C.k_scale r.2 - P.k_dot (h, r) * (r'.1 - r.1)| ≤
            ε * |r'.1 - r.1| ∧
          (∀ w ∈ complexBox R (r_k / 3),
            ‖C.Φ_C r'.2 w - C.Φ_C r.2 w - ((r'.1 - r.1 : ℝ) : ℂ) • Φ_dot_C w‖ ≤
              ε * |r'.1 - r.1|) ∧
          (∀ w ∈ complexBox R (r_k / 3),
            ‖deriv (C.Φ_C r'.2) w - deriv (C.Φ_C r.2) w -
                ((r'.1 - r.1 : ℝ) : ℂ) • deriv Φ_dot_C w‖ ≤
              ε * |r'.1 - r.1|))

/-- Equips a disjoint measurable Lipschitz-jet partition `(Part, chart_part, lip_part)` with
jointly measurable position derivatives `(k_dot, Φ_dot_R, deriv_Φ_dot_R)` formed by `joinDisjoint`
of kernel annulus difference-quotient limits (`R25` Proof L132). -/
noncomputable def mkPartSystemWithAnnDerivs
    {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (C₁ : R25ChartSystem R α₁) {a₁ b₁ : H → ℝ}
    (Part : ℕ → Set (H × (ℝ × α₁))) (chart_part : ℕ → ℕ) (lip_part : ℕ → ℝ)
    (hPart_meas : ∀ p, MeasurableSet (Part p))
    (hPart_disj : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (Part p₁) (Part p₂))
    (hlip_nn : ∀ p, 0 ≤ lip_part p)
    (hPart_mem : ∀ {p : ℕ} {h : H} {r : ℝ × α₁}, (h, r) ∈ Part p →
      r.2 ∈ C₁.GoodMark ∧ r.1 ∈ Ioo (a₁ h) (b₁ h) ∧ C₁.chartIdx r.2 = chart_part p)
    (hPart_lip : ∀ {p : ℕ} {h : H} {r r' : ℝ × α₁}, (h, r) ∈ Part p → (h, r') ∈ Part p →
      ‖C₁.jet r'.2 - C₁.jet r.2‖ ≤ lip_part p * |r'.1 - r.1|) :
    R25PartSystem H R α₁ C₁ a₁ b₁ :=
  let Δk : (H × (ℝ × α₁)) × (ℝ × α₁) → ℝ :=
    fun qr' => C₁.k_scale qr'.2.2 - C₁.k_scale qr'.1.2.2
  let PartX : ℕ → Set ((H × (ℝ × α₁)) × ℝ) := fun p => Prod.fst ⁻¹' Part p
  let ΔΦ : Fin 5 → (((H × (ℝ × α₁)) × ℝ) × (ℝ × α₁)) → ℝ := fun j qr' =>
    (C₁.Φ_Icc qr'.2.2 qr'.1.2 j).re - (C₁.Φ_Icc qr'.1.1.2.2 qr'.1.2 j).re
  let ΔdΦ : Fin 5 → (((H × (ℝ × α₁)) × ℝ) × (ℝ × α₁)) → ℝ := fun j qr' =>
    (C₁.deriv_Φ_Icc qr'.2.2 qr'.1.2 j).re - (C₁.deriv_Φ_Icc qr'.1.1.2.2 qr'.1.2 j).re
  { Part := Part
    meas_part := hPart_meas
    disjoint_part := hPart_disj
    chart_part := chart_part
    lip_part := lip_part
    lip_part_nonneg := hlip_nn
    part_mem := hPart_mem
    part_jet_lip := hPart_lip
    k_dot := joinDisjoint Part (fun p => annLim κ₁ (Part p) Prod.fst Prod.snd Δk)
    meas_k_dot := measurable_joinDisjoint hPart_meas fun p =>
      measurable_annLim κ₁ (hPart_meas p) measurable_fst measurable_snd
        ((C₁.meas_k_scale.comp (measurable_snd.comp measurable_snd)).sub
          (C₁.meas_k_scale.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    Φ_dot_R := fun hr x j => joinDisjoint PartX
      (fun p => annLim κ₁ (Part p) (fun z => z.1.1) (fun z => z.1.2) (ΔΦ j)) (hr, x)
    meas_Φ_dot_R := Measurable.of_eval fun j =>
      measurable_joinDisjoint (fun p => measurable_fst (hPart_meas p)) fun p =>
        measurable_annLim κ₁ (hPart_meas p)
          (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
          ((Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp
            (C₁.meas_Φ_C_Icc.comp ((measurable_snd.comp measurable_snd).prodMk
              (measurable_snd.comp measurable_fst))))).sub
          (Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp
            (C₁.meas_Φ_C_Icc.comp ((measurable_snd.comp (measurable_snd.comp
              (measurable_fst.comp measurable_fst))).prodMk
                (measurable_snd.comp measurable_fst))))))
    deriv_Φ_dot_R := fun hr x j => joinDisjoint PartX
      (fun p => annLim κ₁ (Part p) (fun z => z.1.1) (fun z => z.1.2) (ΔdΦ j)) (hr, x)
    meas_deriv_Φ_dot_R := Measurable.of_eval fun j =>
      measurable_joinDisjoint (fun p => measurable_fst (hPart_meas p)) fun p =>
        measurable_annLim κ₁ (hPart_meas p)
          (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
          ((Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp
            (C₁.meas_deriv_Φ_C_Icc.comp ((measurable_snd.comp measurable_snd).prodMk
              (measurable_snd.comp measurable_fst))))).sub
          (Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp
            (C₁.meas_deriv_Φ_C_Icc.comp ((measurable_snd.comp (measurable_snd.comp
              (measurable_fst.comp measurable_fst))).prodMk
                (measurable_snd.comp measurable_fst)))))) }

/-- **Holomorphic Taylor/Secant Derivatives Along `mkPartSystemWithAnnDerivs` (`R25` L130–132)**:
On any fiber `h` where `(κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h)` (`-R ≤ a₁ h < b₁ h ≤ R`),
`(κ₁ h)`-almost every `r` satisfies `HasPartDerivsAt h r`. -/
theorem ae_hasPartDerivsAt_mkPartSystem
    {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (C₁ : R25ChartSystem R α₁) {a₁ b₁ : H → ℝ}
    (Part : ℕ → Set (H × (ℝ × α₁))) (chart_part : ℕ → ℕ) (lip_part : ℕ → ℝ)
    (hPart_meas : ∀ p, MeasurableSet (Part p))
    (hPart_disj : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (Part p₁) (Part p₂))
    (hlip_nn : ∀ p, 0 ≤ lip_part p)
    (hPart_mem : ∀ {p : ℕ} {h : H} {r : ℝ × α₁}, (h, r) ∈ Part p →
      r.2 ∈ C₁.GoodMark ∧ r.1 ∈ Ioo (a₁ h) (b₁ h) ∧ C₁.chartIdx r.2 = chart_part p)
    (hPart_lip : ∀ {p : ℕ} {h : H} {r r' : ℝ × α₁}, (h, r) ∈ Part p → (h, r') ∈ Part p →
      ‖C₁.jet r'.2 - C₁.jet r.2‖ ≤ lip_part p * |r'.1 - r.1|)
    {h : H} (ha₁_lo : -R ≤ a₁ h) (hab₁ : a₁ h < b₁ h) (hb₁_hi : b₁ h ≤ R)
    (hκ₁_unif : (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h)) :
    ∀ᵐ r ∂(κ₁ h),
      (mkPartSystemWithAnnDerivs κ₁ C₁ Part chart_part lip_part
        hPart_meas hPart_disj hlip_nn hPart_mem hPart_lip).HasPartDerivsAt h r := by
  have hR_pos : 0 < R := by linarith
  have hPartX_disj : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ →
      Disjoint (Prod.fst ⁻¹' Part p₁ : Set ((H × (ℝ × α₁)) × ℝ)) (Prod.fst ⁻¹' Part p₂) :=
    fun hne => (hPart_disj hne).preimage Prod.fst
  have hΦ_Icc_m : Measurable (fun p : α₁ × ℝ => C₁.Φ_Icc p.1 p.2) := C₁.meas_Φ_C_Icc
  have hdΦ_Icc_m : Measurable (fun p : α₁ × ℝ => C₁.deriv_Φ_Icc p.1 p.2) := C₁.meas_deriv_Φ_C_Icc
  refine ae_all_iff.mpr fun p => ?_
  set k := chart_part p
  set r_k := C₁.r_chart k
  have hrk : 0 < r_k := C₁.r_chart_pos k
  set K_p := lip_part p
  have hKp_nn : 0 ≤ K_p := hlip_nn p
  let E : Set (ℝ × α₁) := { r | (h, r) ∈ Part p }
  by_cases hE_ne : E.Nonempty
  · obtain ⟨r_def, _⟩ := hE_ne
    let S : Set ℝ := Prod.fst '' E
    obtain ⟨rep, hrep_mem⟩ : ∃ rep : ℝ → α₁, ∀ s ∈ S, (h, (s, rep s)) ∈ Part p := by
      refine ⟨fun s => if hs : ∃ u : α₁, (h, (s, u)) ∈ Part p then Classical.choose hs else r_def.2,
        ?_⟩
      rintro s ⟨⟨s', u'⟩, hr', rfl⟩
      have hex : ∃ u : α₁, (h, (s', u)) ∈ Part p := ⟨u', hr'⟩
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hjet_eq_rep : ∀ r ∈ E, C₁.jet r.2 = C₁.jet (rep r.1) := fun r hr => by
      have hlip0 := hPart_lip (hrep_mem r.1 ⟨r, hr, rfl⟩) hr
      rw [sub_self, abs_zero, mul_zero] at hlip0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hlip0)
    have hΦ_eq_rep : ∀ r ∈ E, ∀ w ∈ openComplexBox R r_k,
        C₁.Φ_C r.2 w = C₁.Φ_C (rep r.1) w := fun r hr w hw => by
      have hr_rep := hrep_mem r.1 ⟨r, hr, rfl⟩
      have h1 := C₁.Φ_lip (rep r.1) (hPart_mem hr_rep).1 r.2 (hPart_mem hr).1
        ((hPart_mem hr).2.2.trans (hPart_mem hr_rep).2.2.symm) w
        (by simpa [r_k, k, (hPart_mem hr_rep).2.2] using hw)
      rw [hjet_eq_rep r hr, sub_self, norm_zero, mul_zero] at h1
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    have hdΦ_eq_rep : ∀ r ∈ E, ∀ w ∈ openComplexBox R (r_k / 2),
        deriv (C₁.Φ_C r.2) w = deriv (C₁.Φ_C (rep r.1)) w := fun r hr w hw => by
      have hr_rep := hrep_mem r.1 ⟨r, hr, rfl⟩
      have h1 := C₁.norm_deriv_Φ_C_sub_le (hPart_mem hr_rep).1 (hPart_mem hr).1
        (hPart_mem hr_rep).2.2 (hPart_mem hr).2.2 hw
      rw [hjet_eq_rep r hr, sub_self, norm_zero, mul_zero] at h1
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    let Kp_nn : ℝ≥0 := ⟨K_p, hKp_nn⟩
    have hfk_lip : LipschitzOnWith Kp_nn (fun s : ℝ => C₁.k_scale (rep s)) S := by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
      simp only [Real.dist_eq]; change |C₁.k_scale (rep s₁) - C₁.k_scale (rep s₂)| ≤ K_p * |s₁ - s₂|
      have h1 := hrep_mem s₁ hs₁; have h2 := hrep_mem s₂ hs₂
      rw [← (C₁.jet_eq _ (hPart_mem h1).1).1, ← (C₁.jet_eq _ (hPart_mem h2).1).1]
      exact (norm_le_pi_norm (C₁.jet (rep s₁) - C₁.jet (rep s₂)) 0).trans (hPart_lip h2 h1)
    obtain ⟨g_k, hgk_lip, hgk_eq⟩ := hfk_lip.extend_real
    let LΦ : ℝ := C₁.L_chart k * K_p
    have hLΦ_nn : 0 ≤ LΦ := mul_nonneg (C₁.L_chart_nonneg k) hKp_nn
    let LΦ_nn : ℝ≥0 := ⟨LΦ, hLΦ_nn⟩
    have hΦ_rep_lip : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ w ∈ openComplexBox R r_k,
        ‖C₁.Φ_C (rep s₂) w - C₁.Φ_C (rep s₁) w‖ ≤ LΦ * |s₂ - s₁| := by
      intro s₁ hs₁ s₂ hs₂ w hw
      have h1 := hrep_mem s₁ hs₁; have h2 := hrep_mem s₂ hs₂
      calc ‖C₁.Φ_C (rep s₂) w - C₁.Φ_C (rep s₁) w‖
          ≤ C₁.L_chart k * ‖C₁.jet (rep s₂) - C₁.jet (rep s₁)‖ := by
            simpa [k, (hPart_mem h1).2.2] using C₁.Φ_lip _ (hPart_mem h1).1 _ (hPart_mem h2).1
              ((hPart_mem h2).2.2.trans (hPart_mem h1).2.2.symm) w
              (by simpa [r_k, k, (hPart_mem h1).2.2] using hw)
        _ ≤ C₁.L_chart k * (K_p * |s₂ - s₁|) :=
            mul_le_mul_of_nonneg_left (hPart_lip h1 h2) (C₁.L_chart_nonneg k)
        _ = LΦ * |s₂ - s₁| := (mul_assoc _ _ _).symm
    have hex_gΦ : ∀ qj : ℚ × Fin 5, ∃ g : ℝ → ℝ, LipschitzWith LΦ_nn g ∧
        ((qj.1 : ℝ) ∈ Icc (-R) R →
          EqOn (fun s : ℝ => (C₁.Φ_C (rep s) (qj.1 : ℂ) qj.2).re) g S) := fun ⟨q_rat, j⟩ => by
      by_cases hq : (q_rat : ℝ) ∈ Icc (-R) R
      · have hq_U : (q_rat : ℂ) ∈ openComplexBox R r_k := by
          simpa using (complexBox_subset_openComplexBox hrk) (ofReal_mem_complexBox le_rfl hq)
        have hlip_qj : LipschitzOnWith LΦ_nn
            (fun s : ℝ => (C₁.Φ_C (rep s) (q_rat : ℂ) j).re) S := by
          refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
          simp only [Real.dist_eq]
          change |(C₁.Φ_C (rep s₁) (q_rat : ℂ) j).re - (C₁.Φ_C (rep s₂) (q_rat : ℂ) j).re| ≤
            LΦ * |s₁ - s₂|
          rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm _).trans
            ((norm_le_pi_norm (C₁.Φ_C (rep s₁) (q_rat : ℂ) - C₁.Φ_C (rep s₂) (q_rat : ℂ)) j).trans
              (hΦ_rep_lip s₂ hs₂ s₁ hs₁ (q_rat : ℂ) hq_U))
        obtain ⟨g, hg_lip, hg_eq⟩ := hlip_qj.extend_real
        exact ⟨g, hg_lip, fun _ => hg_eq⟩
      · exact ⟨fun _ => 0, (LipschitzWith.const 0).weaken (zero_le (a := LΦ_nn)),
          fun h => False.elim (hq h)⟩
    choose g_Φ hgΦ_lip hgΦ_eq using hex_gΦ
    have hae_vol : ∀ᵐ s ∂(volume : Measure ℝ),
        HasDerivAt g_k (deriv g_k s) s ∧
        ∀ qj : ℚ × Fin 5, HasDerivAt (g_Φ qj) (deriv (g_Φ qj) s) s :=
      (ae_hasDerivAt_of_lipschitzWith_real hgk_lip).and
        (ae_all_iff.mpr fun qj => ae_hasDerivAt_of_lipschitzWith_real (hgΦ_lip qj))
    filter_upwards [ae_ann_pos_and_neBot hab₁ hκ₁_unif E,
      ae_unifIoo_of_ae_volume hab₁ hκ₁_unif hae_vol] with r hann ⟨hdk_r, hdΦ_r⟩ hr_mem
    rcases hann hr_mem with ⟨hann_pos, hneBot⟩
    set s₀ := r.1
    have hs₀_S : s₀ ∈ S := ⟨r, hr_mem, rfl⟩
    have hk_sec : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r' : ℝ × α₁,
        (h, r') ∈ Part p → |r'.1 - s₀| < δ →
          |C₁.k_scale r'.2 - C₁.k_scale r.2 - deriv g_k s₀ * (r'.1 - s₀)| ≤ ε * |r'.1 - s₀| := by
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hdk_r.hasFDerivAt.isLittleO.bound hε)
      refine ⟨δ, hδ_pos, fun r' hr' hlt => ?_⟩
      have hs'_S : r'.1 ∈ S := ⟨r', hr', rfl⟩
      have hk1 : C₁.k_scale r'.2 = g_k r'.1 := by
        rw [(C₁.jet_eq _ (hPart_mem hr').1).1.symm, hjet_eq_rep r' hr',
          (C₁.jet_eq _ (hPart_mem (hrep_mem r'.1 hs'_S)).1).1]
        exact hgk_eq hs'_S
      have hk0 : C₁.k_scale r.2 = g_k s₀ := by
        rw [(C₁.jet_eq _ (hPart_mem hr_mem).1).1.symm, hjet_eq_rep r hr_mem,
          (C₁.jet_eq _ (hPart_mem (hrep_mem s₀ hs₀_S)).1).1]
        exact hgk_eq hs₀_S
      rw [hk1, hk0]
      simpa [ContinuousLinearMap.smulRight_apply, mul_comm, Real.dist_eq] using
        hδ (by rwa [Real.dist_eq])
    have hk_dot_eq :
        (mkPartSystemWithAnnDerivs κ₁ C₁ Part chart_part lip_part
          hPart_meas hPart_disj hlip_nn hPart_mem hPart_lip).k_dot (h, r) = deriv g_k s₀ := by
      change joinDisjoint Part _ (h, r) = _
      rw [joinDisjoint_eq_of_mem hPart_disj _ hr_mem]
      have hΔk_r : Measurable (fun r' : ℝ × α₁ => C₁.k_scale r'.2 - C₁.k_scale r.2) :=
        (C₁.meas_k_scale.comp measurable_snd).sub measurable_const
      refine annLim_eq_of_secant κ₁ (hPart_meas p) Prod.fst Prod.snd
        (fun qr' : (H × (ℝ × α₁)) × (ℝ × α₁) => C₁.k_scale qr'.2.2 - C₁.k_scale qr'.1.2.2)
        (z := (h, r)) hΔk_r hann_pos fun ε hε => ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := hk_sec ε hε
      refine ⟨δ, hδ_pos, fun r' hr' hpos hlt => ?_⟩
      have hne0 : r'.1 - s₀ ≠ 0 := abs_pos.mp hpos
      have hrew : (C₁.k_scale r'.2 - C₁.k_scale r.2) / (r'.1 - s₀) - deriv g_k s₀ =
          (C₁.k_scale r'.2 - C₁.k_scale r.2 - deriv g_k s₀ * (r'.1 - s₀)) / (r'.1 - s₀) := by
        rw [eq_div_iff hne0, sub_mul, div_mul_cancel₀ _ hne0]
      rw [hrew, abs_div, div_le_iff₀ hpos]
      exact hδ r' hr' hlt
    have hrat_tend : ∀ q_rat : ℚ, (q_rat : ℝ) ∈ Icc (-R) R →
        ∃ v_q : Fin 5 → ℂ, Tendsto
          (fun s : ℝ => ((s - s₀ : ℝ) : ℂ)⁻¹ • (C₁.Φ_C (rep s) (q_rat : ℂ) -
            C₁.Φ_C (rep s₀) (q_rat : ℂ)))
          (𝓝[S \ {s₀}] s₀) (𝓝 v_q) := by
      intro q_rat hq
      refine ⟨fun j => ((deriv (g_Φ (q_rat, j)) s₀ : ℝ) : ℂ), tendsto_pi_nhds.mpr fun j => ?_⟩
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        ((hdΦ_r (q_rat, j)).hasFDerivAt.isLittleO.bound (half_pos hε))
      filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds s₀ hδ_pos)]
        with s ⟨⟨hsS, hs_ne⟩, hs_b⟩
      have hne0 : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
      have hreal_eq : ∀ t ∈ S, C₁.Φ_C (rep t) (q_rat : ℂ) j = ((g_Φ (q_rat, j) t : ℝ) : ℂ) := by
        intro t ht
        have hu_t := (hPart_mem (hrep_mem t ht)).1
        have hk_t := (hPart_mem (hrep_mem t ht)).2.2
        have him0 := C₁.Φ_real (rep t) hu_t (q_rat : ℝ)
          ⟨by rw [hk_t]; linarith [hq.1], by rw [hk_t]; linarith [hq.2]⟩ j
        apply Complex.ext
        · simpa using hgΦ_eq (q_rat, j) hq ht
        · simpa using him0
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hreal_eq s hsS, hreal_eq s₀ hs₀_S]
      have hce : (((s - s₀ : ℝ) : ℂ)⁻¹ * (((g_Φ (q_rat, j) s : ℝ) : ℂ) -
          ((g_Φ (q_rat, j) s₀ : ℝ) : ℂ))) =
          (((g_Φ (q_rat, j) s - g_Φ (q_rat, j) s₀) / (s - s₀) : ℝ) : ℂ) := by
        push_cast; rw [inv_mul_eq_div]
      rw [hce, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hbd : |g_Φ (q_rat, j) s - g_Φ (q_rat, j) s₀ -
          deriv (g_Φ (q_rat, j)) s₀ * (s - s₀)| ≤ (ε / 2) * |s - s₀| := by
        simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using hδ hs_b
      have hdiv_le : |(g_Φ (q_rat, j) s - g_Φ (q_rat, j) s₀) / (s - s₀) -
          deriv (g_Φ (q_rat, j)) s₀| ≤ ε / 2 := by
        rw [← div_le_iff₀ (abs_pos.mpr hne0)] at hbd
        have hrew : (g_Φ (q_rat, j) s - g_Φ (q_rat, j) s₀) / (s - s₀) -
            deriv (g_Φ (q_rat, j)) s₀ =
            (g_Φ (q_rat, j) s - g_Φ (q_rat, j) s₀ -
              deriv (g_Φ (q_rat, j)) s₀ * (s - s₀)) / (s - s₀) := by
          rw [eq_div_iff hne0, sub_mul, div_mul_cancel₀ _ hne0]
        rwa [hrew, abs_div]
      exact lt_of_le_of_lt hdiv_le (half_lt_self hε)
    obtain ⟨Φ_dot_C, hΦ_holo, hΦ_bd, hunif0, hunif1⟩ :=
      holomorphic_box_secant_tendsto_of_rat_limits hR_pos hrk hLΦ_nn hs₀_S hneBot
        (fun s hs => by
          have hm := hPart_mem (hrep_mem s hs)
          simpa [r_k, k, hm.2.2] using C₁.Φ_holo (rep s) hm.1)
        hΦ_rep_lip hrat_tend
    have hK3_in_U2 : complexBox R (r_k / 3) ⊆ openComplexBox R (r_k / 2) :=
      complexBox_subset_openComplexBox (by linarith)
    have hK3_in_Uk : complexBox R (r_k / 3) ⊆ openComplexBox R r_k :=
      complexBox_subset_openComplexBox (by linarith)
    have hΦ_sec_unif : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r' : ℝ × α₁,
        (h, r') ∈ Part p → |r'.1 - s₀| < δ →
          (∀ w ∈ complexBox R (r_k / 3),
            ‖C₁.Φ_C r'.2 w - C₁.Φ_C r.2 w - ((r'.1 - s₀ : ℝ) : ℂ) • Φ_dot_C w‖ ≤
              ε * |r'.1 - s₀|) ∧
          (∀ w ∈ complexBox R (r_k / 3),
            ‖deriv (C₁.Φ_C r'.2) w - deriv (C₁.Φ_C r.2) w -
                ((r'.1 - s₀ : ℝ) : ℂ) • deriv Φ_dot_C w‖ ≤
              ε * |r'.1 - s₀|) := by
      intro ε hε
      have h01 := (Metric.tendstoUniformlyOn_iff.mp hunif0 ε hε).and
        (Metric.tendstoUniformlyOn_iff.mp hunif1 ε hε)
      obtain ⟨U, hU_open, hs₀U, hUT⟩ := mem_nhdsWithin.mp h01
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open s₀ hs₀U
      refine ⟨δ, hδ_pos, fun r' hr' hlt => ?_⟩
      by_cases heq : r'.1 = s₀
      · refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · have h0 : C₁.Φ_C r'.2 w = C₁.Φ_C r.2 w := by
            rw [hΦ_eq_rep r' hr' w (hK3_in_Uk hw), hΦ_eq_rep r hr_mem w (hK3_in_Uk hw), heq]
          simp [heq, h0]
        · have h0 : deriv (C₁.Φ_C r'.2) w = deriv (C₁.Φ_C r.2) w := by
            rw [hdΦ_eq_rep r' hr' w (hK3_in_U2 hw), hdΦ_eq_rep r hr_mem w (hK3_in_U2 hw), heq]
          simp [heq, h0]
      · have hs'_mem : r'.1 ∈ U ∩ (S \ {s₀}) :=
          ⟨hball (by rwa [mem_ball, Real.dist_eq]), ⟨r', hr', rfl⟩,
            Set.mem_compl_singleton_iff.mpr heq⟩
        rcases hUT hs'_mem with ⟨hb0, hb1⟩
        have hc_ne : ((r'.1 - s₀ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr heq)
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · have hw0 := hb0 w hw
          rw [dist_comm, dist_eq_norm, ← hΦ_eq_rep r' hr' w (hK3_in_Uk hw),
            ← hΦ_eq_rep r hr_mem w (hK3_in_Uk hw)] at hw0
          have hid_w : C₁.Φ_C r'.2 w - C₁.Φ_C r.2 w - ((r'.1 - s₀ : ℝ) : ℂ) • Φ_dot_C w =
              ((r'.1 - s₀ : ℝ) : ℂ) •
                ((((r'.1 - s₀ : ℝ) : ℂ)⁻¹ • (C₁.Φ_C r'.2 w - C₁.Φ_C r.2 w)) - Φ_dot_C w) := by
            rw [smul_sub, smul_inv_smul₀ hc_ne]
          rw [hid_w, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right hw0.le (abs_nonneg _)
        · have hw1 := hb1 w hw
          rw [dist_comm, dist_eq_norm, ← hdΦ_eq_rep r' hr' w (hK3_in_U2 hw),
            ← hdΦ_eq_rep r hr_mem w (hK3_in_U2 hw)] at hw1
          have hid_w : deriv (C₁.Φ_C r'.2) w - deriv (C₁.Φ_C r.2) w -
              ((r'.1 - s₀ : ℝ) : ℂ) • deriv Φ_dot_C w =
              ((r'.1 - s₀ : ℝ) : ℂ) •
                ((((r'.1 - s₀ : ℝ) : ℂ)⁻¹ • (deriv (C₁.Φ_C r'.2) w - deriv (C₁.Φ_C r.2) w)) -
                  deriv Φ_dot_C w) := by
            rw [smul_sub, smul_inv_smul₀ hc_ne]
          rw [hid_w, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right hw1.le (abs_nonneg _)
    refine ⟨Φ_dot_C, hΦ_holo, hΦ_bd, fun x hx => ?_, fun x hx => ?_, fun ε hε => ?_⟩
    · ext j
      change joinDisjoint (fun p => Prod.fst ⁻¹' Part p) _ ((h, r), x) = (Φ_dot_C (x : ℂ) j).re
      rw [joinDisjoint_eq_of_mem hPartX_disj _ hr_mem]
      have hΔΦ_rx : Measurable
          (fun r' : ℝ × α₁ => (C₁.Φ_Icc r'.2 x j).re - (C₁.Φ_Icc r.2 x j).re) :=
        (Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp
          (hΦ_Icc_m.comp (measurable_snd.prodMk measurable_const)))).sub measurable_const
      refine annLim_eq_of_secant κ₁ (hPart_meas p) (fun z => z.1.1) (fun z => z.1.2)
        (fun qr' : ((H × (ℝ × α₁)) × ℝ) × (ℝ × α₁) =>
          (C₁.Φ_Icc qr'.2.2 qr'.1.2 j).re - (C₁.Φ_Icc qr'.1.1.2.2 qr'.1.2 j).re)
        (z := ((h, r), x)) hΔΦ_rx hann_pos fun ε hε => ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := hΦ_sec_unif ε hε
      refine ⟨δ, hδ_pos, fun r' hr' hpos hlt => ?_⟩
      have hx_K3 : (x : ℂ) ∈ complexBox R (r_k / 3) := ofReal_mem_complexBox (by positivity) hx
      have hne0 : r'.1 - s₀ ≠ 0 := abs_pos.mp hpos
      have hbd := (Complex.abs_re_le_norm _).trans
        ((norm_le_pi_norm _ j).trans ((hδ r' hr' hlt).1 (x : ℂ) hx_K3))
      have hrew : ((C₁.Φ_Icc r'.2 x j).re - (C₁.Φ_Icc r.2 x j).re) / (r'.1 - s₀) -
          (Φ_dot_C (x : ℂ) j).re =
          (((C₁.Φ_C r'.2 (x : ℂ) - C₁.Φ_C r.2 (x : ℂ) -
            ((r'.1 - s₀ : ℝ) : ℂ) • Φ_dot_C (x : ℂ)) j).re) / (r'.1 - s₀) := by
        simp only [R25ChartSystem.Φ_Icc, (hPart_mem hr').1, (hPart_mem hr_mem).1, hx, and_self,
          ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [eq_div_iff hne0, sub_mul, div_mul_cancel₀ _ hne0]; ring
      rw [hrew, abs_div, div_le_iff₀ hpos]; exact hbd
    · ext j
      change joinDisjoint (fun p => Prod.fst ⁻¹' Part p) _ ((h, r), x) =
        (deriv Φ_dot_C (x : ℂ) j).re
      rw [joinDisjoint_eq_of_mem hPartX_disj _ hr_mem]
      have hΔdΦ_rx : Measurable
          (fun r' : ℝ × α₁ => (C₁.deriv_Φ_Icc r'.2 x j).re - (C₁.deriv_Φ_Icc r.2 x j).re) :=
        (Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp
          (hdΦ_Icc_m.comp (measurable_snd.prodMk measurable_const)))).sub measurable_const
      refine annLim_eq_of_secant κ₁ (hPart_meas p) (fun z => z.1.1) (fun z => z.1.2)
        (fun qr' : ((H × (ℝ × α₁)) × ℝ) × (ℝ × α₁) =>
          (C₁.deriv_Φ_Icc qr'.2.2 qr'.1.2 j).re - (C₁.deriv_Φ_Icc qr'.1.1.2.2 qr'.1.2 j).re)
        (z := ((h, r), x)) hΔdΦ_rx hann_pos fun ε hε => ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := hΦ_sec_unif ε hε
      refine ⟨δ, hδ_pos, fun r' hr' hpos hlt => ?_⟩
      have hx_K3 : (x : ℂ) ∈ complexBox R (r_k / 3) := ofReal_mem_complexBox (by positivity) hx
      have hne0 : r'.1 - s₀ ≠ 0 := abs_pos.mp hpos
      have hbd := (Complex.abs_re_le_norm _).trans
        ((norm_le_pi_norm _ j).trans ((hδ r' hr' hlt).2 (x : ℂ) hx_K3))
      have hrew : ((C₁.deriv_Φ_Icc r'.2 x j).re - (C₁.deriv_Φ_Icc r.2 x j).re) / (r'.1 - s₀) -
          (deriv Φ_dot_C (x : ℂ) j).re =
          (((deriv (C₁.Φ_C r'.2) (x : ℂ) - deriv (C₁.Φ_C r.2) (x : ℂ) -
            ((r'.1 - s₀ : ℝ) : ℂ) • deriv Φ_dot_C (x : ℂ)) j).re) / (r'.1 - s₀) := by
        simp only [R25ChartSystem.deriv_Φ_Icc, (hPart_mem hr').1, (hPart_mem hr_mem).1, hx,
          and_self, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [eq_div_iff hne0, sub_mul, div_mul_cancel₀ _ hne0]; ring
      rw [hrew, abs_div, div_le_iff₀ hpos]; exact hbd
    · obtain ⟨δ₁, hδ₁, hk₁⟩ := hk_sec ε hε
      obtain ⟨δ₂, hδ₂, hΦ₂⟩ := hΦ_sec_unif ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r' hr' hlt => ?_⟩
      rw [hk_dot_eq]
      exact ⟨hk₁ r' hr' (lt_of_lt_of_le hlt (min_le_left _ _)),
        (hΦ₂ r' hr' (lt_of_lt_of_le hlt (min_le_right _ _))).1,
        (hΦ₂ r' hr' (lt_of_lt_of_le hlt (min_le_right _ _))).2⟩
  · exact Eventually.of_forall fun r hr => False.elim (hE_ne ⟨r, hr⟩)

/-- **Full `R25` Part 2 Partition & Holomorphic Position-Derivative Theorem (`R25` L128–132)**:
Constructs `P : R25PartSystem H R α₁ C₁ a₁ b₁` with full conditional exhaustion and almost-everywhere
holomorphic Taylor/secant position derivatives `HasPartDerivsAt`. -/
theorem build_r25_part_system
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} {q : ℕ}
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    {a₁ b₁ a₂ b₂ : H → ℝ} (ha₁ : Measurable a₁) (hb₁ : Measurable b₁)
    {p₁ : H → ℝ × α₁ → Fin (q + 1) → ℝ} {p₂ : H → ℝ × α₂ → Fin (q + 1) → ℝ}
    (hp₁ : ∀ h, Measurable (p₁ h)) (hp₂ : ∀ h, Measurable (p₂ h))
    (hiv : ∀ᵐ h ∂P_H, -R ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ R ∧ -R ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ R ∧
      (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h) ∧
      (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h) ∧
      (∀ᵐ r ∂(κ₁ h), r.2 ∈ C₁.GoodMark) ∧ (∀ᵐ b ∂(κ₂ h), b.2 ∈ C₂.GoodMark))
    (hid : ∀ᵐ h ∂P_H, ∀ᵐ rb ∂((κ₁ h).prod (κ₂ h)),
      C₁.F_val rb.1.2 rb.2.1 + (polyOfCoeffs (p₁ h rb.1)).eval rb.2.1 =
        C₂.F_val rb.2.2 rb.1.1 + (polyOfCoeffs (p₂ h rb.2)).eval rb.1.1) :
    ∃ P : R25PartSystem H R α₁ C₁ a₁ b₁,
      (∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), ∃ p : ℕ, (h, r) ∈ P.Part p) ∧
      (∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), P.HasPartDerivsAt h r) := by
  obtain ⟨Part, chart_part, lip_part, hPart_meas, hPart_disj, hlip_nn,
      hPart_mem, hPart_lip, hae_exh⟩ :=
    exists_disjoint_lip_parts P_H κ₁ κ₂ C₁ C₂ ha₁ hb₁ hp₁ hp₂ hiv hid
  refine ⟨mkPartSystemWithAnnDerivs κ₁ C₁ Part chart_part lip_part
    hPart_meas hPart_disj hlip_nn hPart_mem hPart_lip, hae_exh, ?_⟩
  filter_upwards [hiv] with h ⟨ha₁_lo, hab₁, hb₁_hi, _, _, _, hκ₁_unif, _, _, _⟩
  exact ae_hasPartDerivsAt_mkPartSystem κ₁ C₁ Part chart_part lip_part
    hPart_meas hPart_disj hlip_nn hPart_mem hPart_lip ha₁_lo hab₁ hb₁_hi hκ₁_unif

/-- Symmetric column wrapper of `build_r25_part_system` constructing `P_col : R25PartSystem H R α₂ C₂ a₂ b₂`. -/
theorem build_r25_col_part_system
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} {q : ℕ}
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    {a₁ b₁ a₂ b₂ : H → ℝ} (ha₂ : Measurable a₂) (hb₂ : Measurable b₂)
    {p₁ : H → ℝ × α₁ → Fin (q + 1) → ℝ} {p₂ : H → ℝ × α₂ → Fin (q + 1) → ℝ}
    (hp₁ : ∀ h, Measurable (p₁ h)) (hp₂ : ∀ h, Measurable (p₂ h))
    (hiv : ∀ᵐ h ∂P_H, -R ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ R ∧ -R ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ R ∧
      (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h) ∧
      (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h) ∧
      (∀ᵐ r ∂(κ₁ h), r.2 ∈ C₁.GoodMark) ∧ (∀ᵐ b ∂(κ₂ h), b.2 ∈ C₂.GoodMark))
    (hid : ∀ᵐ h ∂P_H, ∀ᵐ rb ∂((κ₁ h).prod (κ₂ h)),
      C₁.F_val rb.1.2 rb.2.1 + (polyOfCoeffs (p₁ h rb.1)).eval rb.2.1 =
        C₂.F_val rb.2.2 rb.1.1 + (polyOfCoeffs (p₂ h rb.2)).eval rb.1.1) :
    ∃ P : R25PartSystem H R α₂ C₂ a₂ b₂,
      (∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), ∃ p : ℕ, (h, b) ∈ P.Part p) ∧
      (∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), P.HasPartDerivsAt h b) := by
  refine build_r25_part_system P_H κ₂ κ₁ C₂ C₁ ha₂ hb₂ hp₂ hp₁
    (hiv.mono fun h ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
      ⟨h4, h5, h6, h1, h2, h3, h8, h7, h10, h9⟩)
    (hid.mono fun h hid_h => ?_)
  have hbr := (ae_prod_swap_poly_id κ₁ κ₂ C₁ C₂ hp₁ hp₂ hid_h).2
  let IdSym : Set ((ℝ × α₂) × (ℝ × α₁)) :=
    { br | C₂.F_val br.1.2 br.2.1 + (polyOfCoeffs (p₂ h br.1)).eval br.2.1 =
      C₁.F_val br.2.2 br.1.1 + (polyOfCoeffs (p₁ h br.2)).eval br.1.1 }
  have hIdSym_m : MeasurableSet IdSym :=
    measurableSet_eq_fun
      ((C₂.measurable_F_val.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).add
        (measurable_eval_polyOfCoeffs ((hp₂ h).comp measurable_fst)
          (measurable_fst.comp measurable_snd)))
      ((C₁.measurable_F_val.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))).add
        (measurable_eval_polyOfCoeffs ((hp₁ h).comp measurable_snd)
          (measurable_fst.comp measurable_fst)))
  rw [ae_iff]
  change ((κ₂ h).prod (κ₁ h)) IdSymᶜ = 0
  rw [Measure.prod_apply hIdSym_m.compl,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hIdSym_m.compl)]
  change ∀ᵐ b ∂(κ₂ h), (κ₁ h) (Prod.mk b ⁻¹' IdSymᶜ) = 0
  filter_upwards [hbr] with b hb
  have hb' : ∀ᵐ r ∂(κ₁ h), (b, r) ∈ IdSym := hb.mono fun r hr => hr.symm
  exact ae_iff.mp hb'

end SmallParameterStandardMap.R27.Step4
