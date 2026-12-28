module

public import SmallParameterStandardMap.Rigidity.R08.Step4b1b_BirkhoffNormalForm

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4b1c, `≤ 600` lines): Birkhoff Determinant-or-Flat-Jet Dichotomy

Combines `exists_birkhoff_normal_form`, `birkhoff_area_preserving`, and `birkhoff_nf_conj_det`
from `Step4b1b_BirkhoffNormalForm` to prove `birkhoff_jet3_det_eq_or_flat` (`R08` L153–161):
for a diagonalized area-preserving jet `H` (`DH(0) = diag(lam, lam⁻¹)`, `0 < |lam| < 1`) and a
conjugacy (`f = 0`) or reverser (`f = 1`) jet `Φ` with `det DΦ(0) ≠ 0`, either
`(Φ.jac 0).det = (-1)^f`, or `H` admits a flat transverse 2-jet contradicting `R08` Part (1).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology

section BirkhoffDetTest

/-- **Birkhoff Normal Form Determinant Test (`R08` L153–161)**:
For a diagonalized area-preserving jet `H` (`DH(0) = diag(lam, lam⁻¹)`, `0 < |lam| < 1`) and a
conjugacy (`f = 0`) or reverser (`f = 1`) jet `Φ` with `det DΦ(0) ≠ 0`, either
`det DΦ(0) = (-1)^f`, or `H` admits a flat transverse 2-jet contradicting `R08` Part (1). -/
theorem birkhoff_jet3_det_eq_or_flat (H Φ : Jet3) {lam : ℝ}
    (hlam0 : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hH_lin : H.p1.c10 = lam ∧ H.p1.c01 = 0 ∧ H.p2.c10 = 0 ∧ H.p2.c01 = lam⁻¹)
    (hH_det : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), |(H.jac z).det - 1| ≤ C * ‖z‖ ^ 3)
    (hΦ_det : (Φ.jac 0).det ≠ 0)
    (f : Fin 2)
    (hinter : (f = 0 → Φ.comp3 H = H.comp3 Φ) ∧ (f = 1 → H.comp3 (Φ.comp3 H) = Φ)) :
    (Φ.jac 0).det = (-1 : ℝ) ^ f.val ∨
    ∃ (y a W0 W1 W2 : ℝ × ℝ), det2 W0 y ≠ 0 ∧
      (∃ C₁ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
        ‖H.eval (t • y + (t ^ 2) • a) - ((lam * t) • y + ((lam * t) ^ 2) • a)‖ ≤ C₁ * |t| ^ 3) ∧
      (∃ C₂ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
        ‖matApp (H.jac (t • y + (t ^ 2) • a)) (W0 + t • W1 + (t ^ 2) • W2) -
          lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)‖ ≤ C₂ * |t| ^ 3) := by
  obtain ⟨T, Tinv, c1, c2, hT10, hT01, hT20, hT21, hTTi, hTiT, hconj⟩ :=
    exists_birkhoff_normal_form H hlam0 hlam_lt hH_lin
  let Hnf : Jet3 := ⟨⟨lam, 0, 0, 0, 0, 0, c1, 0, 0⟩, ⟨0, lam⁻¹, 0, 0, 0, 0, 0, c2, 0⟩⟩
  have harea : lam⁻¹ * c1 + lam * c2 = 0 :=
    birkhoff_area_preserving hlam0 hlam_lt hH_lin ⟨hT10, hT01, hT20, hT21⟩ hH_det hconj
  have hTi_lin : Tinv.p1.c10 = 1 ∧ Tinv.p1.c01 = 0 ∧ Tinv.p2.c10 = 0 ∧ Tinv.p2.c01 = 1 := by
    have h1 := congrArg (fun J : Jet3 => J.p1.c10) hTTi
    have h2 := congrArg (fun J : Jet3 => J.p1.c01) hTTi
    have h3 := congrArg (fun J : Jet3 => J.p2.c10) hTTi
    have h4 := congrArg (fun J : Jet3 => J.p2.c01) hTTi
    simp only [Jet3.comp3, Jet3.substPoly3, Jet3.id, Poly3.coord1, Poly3.coord2,
      Poly3.add, Poly3.smul, Poly3.mul3, hT10, hT01, hT20, hT21] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  by_cases hc1 : c1 = 0
  · right
    have hc2 : c2 = 0 := by
      rw [hc1, mul_zero, zero_add] at harea
      exact (mul_eq_zero.mp harea).resolve_left hlam0
    have hHnf_lin : ∀ z : ℝ × ℝ, Hnf.eval z = (lam * z.1, lam⁻¹ * z.2) := fun z => by
      simp [Hnf, Jet3.eval, Poly3.eval, hc1, hc2]
    let y : ℝ × ℝ := (1, 0)
    let a : ℝ × ℝ := (Tinv.p1.c20, Tinv.p2.c20)
    let b : ℝ × ℝ := (Tinv.p1.c30, Tinv.p2.c30)
    let Γ2 : ℝ → ℝ × ℝ := fun t => t • y + (t ^ 2) • a
    let Γ3 : ℝ → ℝ × ℝ := fun t => t • y + (t ^ 2) • a + (t ^ 3) • b
    have hΓ3_eq : ∀ t : ℝ, Γ3 t = Tinv.eval (t, 0) := fun t => by
      ext <;> simp [Γ3, y, a, b, Jet3.eval, Poly3.eval, hTi_lin.1, hTi_lin.2.2.1] <;> ring
    have hconj_inv : H.comp3 Tinv = Tinv.comp3 Hnf := by
      calc H.comp3 Tinv = (Jet3.id.comp3 H).comp3 Tinv := by rw [Jet3.comp3_id_left]
        _ = ((Tinv.comp3 T).comp3 H).comp3 Tinv := by rw [hTiT]
        _ = (Tinv.comp3 (T.comp3 H)).comp3 Tinv := by rw [Jet3.comp3_assoc Tinv T H]
        _ = (Tinv.comp3 (Hnf.comp3 T)).comp3 Tinv := by rw [hconj]
        _ = ((Tinv.comp3 Hnf).comp3 T).comp3 Tinv := by rw [← Jet3.comp3_assoc Tinv Hnf T]
        _ = (Tinv.comp3 Hnf).comp3 (T.comp3 Tinv) := Jet3.comp3_assoc _ _ _
        _ = (Tinv.comp3 Hnf).comp3 Jet3.id := by rw [hTTi]
        _ = Tinv.comp3 Hnf := Jet3.comp3_id_right _
    have hinv_O4 : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
        ‖H.eval (Tinv.eval z) - Tinv.eval (Hnf.eval z)‖ ≤ C * ‖z‖ ^ 4 := by
      obtain ⟨C1, h1⟩ := H.comp3_eval_O4 Tinv
      obtain ⟨C2, h2⟩ := Tinv.comp3_eval_O4 Hnf
      refine ⟨C1 + C2, ?_⟩
      filter_upwards [h1, h2] with z hz1 hz2
      calc ‖H.eval (Tinv.eval z) - Tinv.eval (Hnf.eval z)‖
          = ‖-((H.comp3 Tinv).eval z - H.eval (Tinv.eval z)) +
              ((Tinv.comp3 Hnf).eval z - Tinv.eval (Hnf.eval z))‖ := by rw [hconj_inv]; congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
    have hHTi_an : AnalyticAt ℝ (fun z => H.eval (Tinv.eval z)) 0 :=
      (show AnalyticAt ℝ H.eval (Tinv.eval 0) by rw [show Tinv.eval 0 = 0 from Tinv.eval_zero]; exact H.analyticAt_eval 0).comp
        (Tinv.analyticAt_eval 0)
    have hTiH_an : AnalyticAt ℝ (fun z => Tinv.eval (Hnf.eval z)) 0 :=
      (show AnalyticAt ℝ Tinv.eval (Hnf.eval 0) by rw [show Hnf.eval 0 = 0 from Hnf.eval_zero]; exact Tinv.analyticAt_eval 0).comp
        (Hnf.analyticAt_eval 0)
    obtain ⟨Cd, hCd⟩ := fderiv_sub_O3_of_eval_O4 hHTi_an (by simp [Prod.zero_eq_mk])
      hTiH_an (by simp [Prod.zero_eq_mk]) hinv_O4
    let W0 : ℝ × ℝ := (0, -1)
    let W1 : ℝ × ℝ := (-Tinv.p1.c11, -Tinv.p2.c11)
    let W2 : ℝ × ℝ := (-Tinv.p1.c21, -Tinv.p2.c21)
    have hW_eq : ∀ t : ℝ, W0 + t • W1 + (t ^ 2) • W2 = matApp (Tinv.jac (t, 0)) (0, -1) := fun t => by
      ext <;> simp [W0, W1, W2, Jet3.jac, matApp, Poly3.dy, hTi_lin.2.1, hTi_lin.2.2.2] <;> ring
    have htend0 : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
      simpa [Prod.zero_eq_mk] using (show ContinuousAt (fun t : ℝ => (t, (0 : ℝ))) 0 by fun_prop).tendsto
    refine ⟨y, a, W0, W1, W2, by simp [det2, W0, y], ?_, ?_⟩
    · obtain ⟨Ch, hCh⟩ := hinv_O4
      obtain ⟨LH, sH, hsH, hLH_lip⟩ := ((H.analyticAt_eval 0).contDiffAt (n := 1)).exists_lipschitzOnWith
      obtain ⟨rH, hrH, hsubH⟩ := Metric.mem_nhds_iff.mp hsH
      have hΓ2_t : Tendsto Γ2 (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
        simpa [Γ2, Prod.zero_eq_mk] using (show ContinuousAt Γ2 0 by dsimp only [Γ2]; fun_prop).tendsto
      have hΓ3_t : Tendsto Γ3 (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
        simpa [Γ3, Prod.zero_eq_mk] using (show ContinuousAt Γ3 0 by dsimp only [Γ3]; fun_prop).tendsto
      refine ⟨(LH : ℝ) * ‖b‖ + |Ch| + |lam| ^ 3 * ‖b‖, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one, htend0.eventually hCh,
        hΓ2_t.eventually (Metric.ball_mem_nhds 0 hrH),
        hΓ3_t.eventually (Metric.ball_mem_nhds 0 hrH)] with t ht hCh_t hm2 hm3
      have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
      have h1 : ‖H.eval (Γ2 t) - H.eval (Γ3 t)‖ ≤ (LH : ℝ) * ‖b‖ * |t| ^ 3 := by
        have hsub : Γ2 t - Γ3 t = -(t ^ 3) • b := by dsimp only [Γ2, Γ3]; ext <;> simp
        have hlip : ‖H.eval (Γ2 t) - H.eval (Γ3 t)‖ ≤ (LH : ℝ) * ‖Γ2 t - Γ3 t‖ := by
          simpa [dist_eq_norm] using hLH_lip.dist_le_mul _ (hsubH hm2) _ (hsubH hm3)
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_pow] at hlip; linarith
      have h2 : ‖H.eval (Γ3 t) - Γ3 (lam * t)‖ ≤ |Ch| * |t| ^ 3 := by
        rw [hΓ3_eq t, hΓ3_eq (lam * t), show (lam * t, (0 : ℝ)) = Hnf.eval (t, 0) by rw [hHnf_lin]; simp]
        have hn : ‖(t, (0 : ℝ))‖ = |t| := by simp [Prod.norm_def, Real.norm_eq_abs]
        rw [hn] at hCh_t
        have ht4 : |t| ^ 4 ≤ |t| ^ 3 := pow_le_pow_of_le_one (abs_nonneg t) ht1 (by omega)
        exact (hCh_t.trans (mul_le_mul_of_nonneg_right (le_abs_self Ch) (pow_nonneg (abs_nonneg t) 4))).trans
          (mul_le_mul_of_nonneg_left ht4 (abs_nonneg Ch))
      have h3 : ‖Γ3 (lam * t) - Γ2 (lam * t)‖ ≤ |lam| ^ 3 * ‖b‖ * |t| ^ 3 := by
        have hsub : Γ3 (lam * t) - Γ2 (lam * t) = ((lam * t) ^ 3) • b := by
          dsimp only [Γ2, Γ3]; ext <;> simp
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_pow, abs_mul, mul_pow]; ring_nf; exact le_rfl
      calc ‖H.eval (Γ2 t) - Γ2 (lam * t)‖
          = ‖(H.eval (Γ2 t) - H.eval (Γ3 t)) + (H.eval (Γ3 t) - Γ3 (lam * t)) +
              (Γ3 (lam * t) - Γ2 (lam * t))‖ := by congr 1; abel
        _ ≤ ‖H.eval (Γ2 t) - H.eval (Γ3 t)‖ + ‖H.eval (Γ3 t) - Γ3 (lam * t)‖ +
            ‖Γ3 (lam * t) - Γ2 (lam * t)‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ _ := by linarith
    · let W : ℝ → ℝ × ℝ := fun t => W0 + t • W1 + (t ^ 2) • W2
      let fjac : ℝ → ℝ × ℝ := fun t => matApp (H.jac (Γ2 t)) (W t) - matApp (H.jac (Γ3 t)) (W t)
      have hfjac_O3 : ∃ Cj : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ‖fjac t‖ ≤ Cj * |t| ^ 3 := by
        have hlip_entry : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ 1 f →
            ∃ (L r : ℝ), 0 ≤ L ∧ 0 < r ∧ ∀ u ∈ Metric.ball (0 : ℝ × ℝ) r,
              ∀ v ∈ Metric.ball (0 : ℝ × ℝ) r, |f u - f v| ≤ L * ‖u - v‖ := by
          intro f hf
          obtain ⟨L, s, hs, hL⟩ := (hf.contDiffAt (x := 0)).exists_lipschitzOnWith
          obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
          exact ⟨L, r, L.coe_nonneg, hr, fun u hu v hv => by
            simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul u (hsub hu) v (hsub hv)⟩
        have hcd00 : ContDiff ℝ 1 (fun z : ℝ × ℝ => H.p1.dx z) := by unfold Poly3.dx; fun_prop
        have hcd01 : ContDiff ℝ 1 (fun z : ℝ × ℝ => H.p1.dy z) := by unfold Poly3.dy; fun_prop
        have hcd10 : ContDiff ℝ 1 (fun z : ℝ × ℝ => H.p2.dx z) := by unfold Poly3.dx; fun_prop
        have hcd11 : ContDiff ℝ 1 (fun z : ℝ × ℝ => H.p2.dy z) := by unfold Poly3.dy; fun_prop
        obtain ⟨L00, r00, _, hr00, h00⟩ := hlip_entry _ hcd00
        obtain ⟨L01, r01, _, hr01, h01⟩ := hlip_entry _ hcd01
        obtain ⟨L10, r10, _, hr10, h10⟩ := hlip_entry _ hcd10
        obtain ⟨L11, r11, _, hr11, h11⟩ := hlip_entry _ hcd11
        let rJ := min (min r00 r01) (min r10 r11)
        have hrJ : 0 < rJ := lt_min (lt_min hr00 hr01) (lt_min hr10 hr11)
        let LJ : ℝ := max (L00 + L01) (L10 + L11)
        have hΓ2_t : Tendsto Γ2 (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
          simpa [Γ2, Prod.zero_eq_mk] using (show ContinuousAt Γ2 0 by dsimp only [Γ2]; fun_prop).tendsto
        have hΓ3_t : Tendsto Γ3 (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
          simpa [Γ3, Prod.zero_eq_mk] using (show ContinuousAt Γ3 0 by dsimp only [Γ3]; fun_prop).tendsto
        let M_W := ‖W0‖ + ‖W1‖ + ‖W2‖
        refine ⟨LJ * ‖b‖ * M_W, ?_⟩
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one,
          hΓ2_t.eventually (Metric.ball_mem_nhds 0 hrJ),
          hΓ3_t.eventually (Metric.ball_mem_nhds 0 hrJ)] with t ht hm2 hm3
        have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
        have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
        have hW_bd : ‖W t‖ ≤ M_W := by
          calc ‖W0 + t • W1 + (t ^ 2) • W2‖
              ≤ ‖W0‖ + ‖t • W1‖ + ‖(t ^ 2) • W2‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
            _ = ‖W0‖ + |t| * ‖W1‖ + |t| ^ 2 * ‖W2‖ := by simp [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖W0‖ + 1 * ‖W1‖ + 1 * ‖W2‖ := by nlinarith [norm_nonneg W1, norm_nonneg W2]
            _ = M_W := by ring
        have hsub_n : ‖Γ2 t - Γ3 t‖ = ‖b‖ * |t| ^ 3 := by
          have hsub : Γ2 t - Γ3 t = -(t ^ 3) • b := by dsimp only [Γ2, Γ3]; ext <;> simp
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_pow]; ring
        have hw1 : |(W t).1| ≤ M_W := (Real.norm_eq_abs _ ▸ norm_fst_le (W t)).trans hW_bd
        have hw2 : |(W t).2| ≤ M_W := (Real.norm_eq_abs _ ▸ norm_snd_le (W t)).trans hW_bd
        have hb00 := h00 (Γ2 t) (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hm2)
          (Γ3 t) (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hm3)
        have hb01 := h01 (Γ2 t) (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hm2)
          (Γ3 t) (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hm3)
        have hb10 := h10 (Γ2 t) (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hm2)
          (Γ3 t) (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hm3)
        have hb11 := h11 (Γ2 t) (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hm2)
          (Γ3 t) (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hm3)
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        refine max_le ?_ ?_
        · have hf1 : (fjac t).1 = (H.p1.dx (Γ2 t) - H.p1.dx (Γ3 t)) * (W t).1 +
              (H.p1.dy (Γ2 t) - H.p1.dy (Γ3 t)) * (W t).2 := by
            dsimp only [fjac, matApp, Jet3.jac]; simp; ring
          rw [hf1]
          have htri1 : |(H.p1.dx (Γ2 t) - H.p1.dx (Γ3 t)) * (W t).1 +
              (H.p1.dy (Γ2 t) - H.p1.dy (Γ3 t)) * (W t).2| ≤
              |H.p1.dx (Γ2 t) - H.p1.dx (Γ3 t)| * |(W t).1| +
              |H.p1.dy (Γ2 t) - H.p1.dy (Γ3 t)| * |(W t).2| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          calc _ ≤ _ := htri1
            _ ≤ (L00 * ‖Γ2 t - Γ3 t‖) * M_W + (L01 * ‖Γ2 t - Γ3 t‖) * M_W := by gcongr
            _ = (L00 + L01) * (‖b‖ * |t| ^ 3) * M_W := by rw [hsub_n]; ring
            _ ≤ LJ * (‖b‖ * |t| ^ 3) * M_W := by gcongr; exact le_max_left _ _
            _ = LJ * ‖b‖ * M_W * |t| ^ 3 := by ring
        · have hf2 : (fjac t).2 = (H.p2.dx (Γ2 t) - H.p2.dx (Γ3 t)) * (W t).1 +
              (H.p2.dy (Γ2 t) - H.p2.dy (Γ3 t)) * (W t).2 := by
            dsimp only [fjac, matApp, Jet3.jac]; simp; ring
          rw [hf2]
          have htri2 : |(H.p2.dx (Γ2 t) - H.p2.dx (Γ3 t)) * (W t).1 +
              (H.p2.dy (Γ2 t) - H.p2.dy (Γ3 t)) * (W t).2| ≤
              |H.p2.dx (Γ2 t) - H.p2.dx (Γ3 t)| * |(W t).1| +
              |H.p2.dy (Γ2 t) - H.p2.dy (Γ3 t)| * |(W t).2| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          calc _ ≤ _ := htri2
            _ ≤ (L10 * ‖Γ2 t - Γ3 t‖) * M_W + (L11 * ‖Γ2 t - Γ3 t‖) * M_W := by gcongr
            _ = (L10 + L11) * (‖b‖ * |t| ^ 3) * M_W := by rw [hsub_n]; ring
            _ ≤ LJ * (‖b‖ * |t| ^ 3) * M_W := by gcongr; exact le_max_right _ _
            _ = LJ * ‖b‖ * M_W * |t| ^ 3 := by ring
      obtain ⟨Cj, hCj⟩ := hfjac_O3
      refine ⟨Cj + |Cd|, ?_⟩
      filter_upwards [hCj, htend0.eventually hCd] with t hjt hdt
      have hdt_v := hdt (0, -1)
      have hchain1 : fderiv ℝ (fun w => H.eval (Tinv.eval w)) (t, 0) (0, -1) =
          matApp (H.jac (Γ3 t)) (W t) := by
        have hfd := ((H.analyticAt_eval _).differentiableAt.hasFDerivAt.comp (t, 0)
          (Tinv.analyticAt_eval _).differentiableAt.hasFDerivAt).fderiv
        change fderiv ℝ (H.eval ∘ Tinv.eval) (t, 0) (0, -1) = _
        rw [hfd, ContinuousLinearMap.comp_apply, Tinv.fderiv_eval_apply, H.fderiv_eval_apply,
          ← hΓ3_eq t, ← hW_eq t]
      have hchain2 : fderiv ℝ (fun w => Tinv.eval (Hnf.eval w)) (t, 0) (0, -1) =
          lam⁻¹ • W (lam * t) := by
        have hfd := ((Tinv.analyticAt_eval _).differentiableAt.hasFDerivAt.comp (t, 0)
          (Hnf.analyticAt_eval _).differentiableAt.hasFDerivAt).fderiv
        change fderiv ℝ (Tinv.eval ∘ Hnf.eval) (t, 0) (0, -1) = _
        rw [hfd, ContinuousLinearMap.comp_apply, Hnf.fderiv_eval_apply, Tinv.fderiv_eval_apply,
          show Hnf.eval (t, 0) = (lam * t, 0) by rw [hHnf_lin]; simp,
          show matApp (Hnf.jac (t, 0)) (0, -1) = lam⁻¹ • ((0 : ℝ), -1) by
            ext <;> simp [Hnf, Jet3.jac, matApp, Poly3.dx, Poly3.dy, hc1, hc2]]
        have hlin_T : matApp (Tinv.jac (lam * t, 0)) (lam⁻¹ • ((0 : ℝ), -1)) =
            lam⁻¹ • matApp (Tinv.jac (lam * t, 0)) (0, -1) := by
          ext <;> simp [matApp] <;> ring
        rw [hlin_T, ← hW_eq (lam * t)]
      rw [hchain1, hchain2] at hdt_v
      have hn1 : ‖(t, (0 : ℝ))‖ = |t| := by simp [Prod.norm_def, Real.norm_eq_abs]
      have hn2 : ‖((0 : ℝ), (-1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hn1, hn2, mul_one] at hdt_v
      calc ‖matApp (H.jac (Γ2 t)) (W t) - lam⁻¹ • W (lam * t)‖
          = ‖fjac t + (matApp (H.jac (Γ3 t)) (W t) - lam⁻¹ • W (lam * t))‖ := by
              dsimp only [fjac]; congr 1; abel
        _ ≤ ‖fjac t‖ + ‖matApp (H.jac (Γ3 t)) (W t) - lam⁻¹ • W (lam * t)‖ := norm_add_le _ _
        _ ≤ Cj * |t| ^ 3 + |Cd| * |t| ^ 3 := by
            have := hdt_v.trans (mul_le_mul_of_nonneg_right (le_abs_self Cd) (pow_nonneg (abs_nonneg t) 3))
            linarith
        _ = (Cj + |Cd|) * |t| ^ 3 := by ring
  · left
    let Q := (T.comp3 Φ).comp3 Tinv
    have hQ_det : (Q.jac 0).det = (Φ.jac 0).det := by
      rw [show Q = (T.comp3 Φ).comp3 Tinv from rfl, jac_comp3_zero, jac_comp3_zero,
        Matrix.det_mul, Matrix.det_mul]
      have hTd : (T.jac 0).det = 1 := by
        simp [Jet3.jac, Matrix.det_fin_two, Poly3.dx, Poly3.dy, hT10, hT01, hT20, hT21]
      have hTid : (Tinv.jac 0).det = 1 := by
        simp [Jet3.jac, Matrix.det_fin_two, Poly3.dx, Poly3.dy, hTi_lin.1, hTi_lin.2.1, hTi_lin.2.2.1, hTi_lin.2.2.2]
      rw [hTd, hTid, one_mul, mul_one]
    have hT_H_Ti : (T.comp3 H).comp3 Tinv = Hnf := by
      rw [hconj, Jet3.comp3_assoc, hTTi, Jet3.comp3_id_right]
    have hrel : (f = 0 → Q.comp3 Hnf = Hnf.comp3 Q) ∧ (f = 1 → Hnf.comp3 (Q.comp3 Hnf) = Q) := by
      refine ⟨fun hf0 => ?_, fun hf1 => ?_⟩
      · calc Q.comp3 Hnf = ((T.comp3 Φ).comp3 Tinv).comp3 ((T.comp3 H).comp3 Tinv) := by rw [hT_H_Ti]
          _ = (T.comp3 Φ).comp3 ((Tinv.comp3 T).comp3 (H.comp3 Tinv)) := by simp only [Jet3.comp3_assoc]
          _ = (T.comp3 (Φ.comp3 H)).comp3 Tinv := by
              rw [hTiT, Jet3.comp3_id_left]; simp only [Jet3.comp3_assoc]
          _ = (T.comp3 (H.comp3 Φ)).comp3 Tinv := by rw [hinter.1 hf0]
          _ = ((T.comp3 H).comp3 Φ).comp3 Tinv := by rw [← Jet3.comp3_assoc T H Φ]
          _ = ((Hnf.comp3 T).comp3 Φ).comp3 Tinv := by rw [hconj]
          _ = Hnf.comp3 ((T.comp3 Φ).comp3 Tinv) := by simp only [Jet3.comp3_assoc]
      · calc Hnf.comp3 (Q.comp3 Hnf)
            = ((T.comp3 H).comp3 Tinv).comp3 (((T.comp3 Φ).comp3 Tinv).comp3 ((T.comp3 H).comp3 Tinv)) := by
                rw [hT_H_Ti]
          _ = (T.comp3 H).comp3 ((Tinv.comp3 T).comp3 (Φ.comp3 ((Tinv.comp3 T).comp3 (H.comp3 Tinv)))) := by
                simp only [Jet3.comp3_assoc]
          _ = (T.comp3 (H.comp3 (Φ.comp3 H))).comp3 Tinv := by
                rw [hTiT, Jet3.comp3_id_left, Jet3.comp3_id_left]; simp only [Jet3.comp3_assoc]
          _ = (T.comp3 Φ).comp3 Tinv := by rw [hinter.2 hf1]
    rw [← hQ_det]
    exact birkhoff_nf_conj_det Q hlam0 hlam_lt hc1 harea (hQ_det.symm ▸ hΦ_det) f hrel

end BirkhoffDetTest

end SmallParameterStandardMap.Rigidity.R08
