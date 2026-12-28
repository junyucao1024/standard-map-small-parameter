module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c2b_CanonicalArea

@[expose] public section

/-!
# `R02` Stage 2c2c2c1: `σ_{h, can}`-Invariance, Scaling Determinant, and Reverser Invariant `I`

Provides the three modular building blocks for Step B of `R02` Sec 3 (line 158):
1. `sigmaCan_invariant_is_fn_of_I`: pulls back any `sigmaCan h A_can`-invariant holomorphic
   function via `T` to apply `moser_jac_isISeries`, yielding `F z = iSeries1D c (ηInv (z.1 * z.2))`.
2. `scale_chart_det_one`: proves `S(u, v) = (s(uv) u, s(uv)⁻¹ v)` has `det (jacMat S z) = 1`
   and `jacMat S 0 = 1`.
3. `rev_involution_preserves_I`: inverts `Φ_can` via `holo_inv_2d`, constructs
   `R̃ = Φ_inv ∘ Prod.swap ∘ Φ_can`, and proves `R̃ ∘ R̃ = id`, `σ ∘ R̃ ∘ σ = R̃`, realness,
   and `(R̃ z).1 * (R̃ z).2 = z.1 * z.2` via `holo_involution_eq_id`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Pullback `σ_{h, can}`-invariance lemma -/

/-- Any holomorphic `F` on `ball 0 ρ` invariant under `sigmaCan h A_can` on `ball 0 (ρ / 2)`
equals `iSeries1D c (ηInv (z.1 * z.2))` on `ball 0 (ρ / 16)` for an `IsISeries` `c`. -/
lemma sigmaCan_invariant_is_fn_of_I {r h Rη ρCan ρ M : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ_le : ρ ≤ ρCan) (hρCan_le_r : ρCan ≤ r / 4) (hρCan_le_Rη : ρCan ≤ Rη / 8)
    (hρCan_lt1 : ρCan < 1) (hM : 0 ≤ M)
    {zA : ℕ × ℕ → ℂ} (hzA : HasS2Norm r zA) (hiA : IsISeries zA)
    (hA0 : zA (0, 0) = 0) (hleA : s2Norm r zA ≤ 1 / 8)
    {G ηInv A_can : ℂ → ℂ} {T TInv : ℂ × ℂ → ℂ × ℂ} {F : ℂ × ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) Rη))
    (hG_sub : ∀ I ∈ ball (0 : ℂ) Rη, ‖G I - 1‖ ≤ 1 / 2 ∧ G I ≠ 0)
    (hT_eq : ∀ z : ℂ × ℂ, T z = (z.1, z.2 * G (z.1 * z.2)))
    (hTInv_eq : ∀ z : ℂ × ℂ, TInv z = (z.1, z.2 * (G (ηInv (z.1 * z.2)))⁻¹))
    (hηInv_spec : ∀ I' ∈ closedBall (0 : ℂ) (Rη / 4),
      ηInv I' ∈ closedBall (0 : ℂ) (Rη / 2) ∧ ‖ηInv I'‖ ≤ 2 * ‖I'‖ ∧ I' = ηInv I' * G (ηInv I'))
    (hTInv_props : ∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
      T (TInv z) = z ∧ (TInv z).1 * (TInv z).2 = ηInv (z.1 * z.2))
    (hT_conj : ∀ z ∈ ball (0 : ℂ × ℂ) (ρCan / 4),
      T (moserSigma h zA z) = sigmaCan h A_can (T z))
    (hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ × ℂ) ρ))
    (hF_bd : ∀ z ∈ ball (0 : ℂ × ℂ) ρ, ‖F z‖ ≤ M)
    (hF_inv : ∀ z ∈ ball (0 : ℂ × ℂ) (ρ / 2), F (sigmaCan h A_can z) = F z) :
    ∃ c : ℕ × ℕ → ℂ,
      HasS2Norm (ρ / 8) c ∧ IsISeries c ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) (ρ / 16), F z = iSeries1D c (ηInv (z.1 * z.2))) ∧
      (((∀ x : ℝ, |x| < Rη → (G (x : ℂ)).im = 0) ∧
        (∀ x y : ℝ, |x| < ρ → |y| < ρ → (F (x, y)).im = 0)) → IsRealS2 c) := by
  have hG_bd : ∀ I ∈ ball (0 : ℂ) Rη, ‖G I‖ ≤ 3 / 2 := fun I hI => by
    have htri := norm_add_le (G I - 1) 1; rw [sub_add_cancel, norm_one] at htri; linarith [(hG_sub I hI).1]
  have hG_inv_bd : ∀ I ∈ ball (0 : ℂ) Rη, ‖(G I)⁻¹‖ ≤ 2 := fun I hI => by
    have htri := norm_add_le (G I) (1 - G I); rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (by linarith [(hG_sub I hI).1])).mpr
      (by linarith [(hG_sub I hI).1])
  have hT_maps : ∀ z ∈ ball (0 : ℂ × ℂ) (ρ / 4), T z ∈ ball (0 : ℂ × ℂ) (ρ / 2) := by
    intro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have hu_lt := (le_max_left _ _).trans_lt hz_lt; have hv_lt := (le_max_right _ _).trans_lt hz_lt
    have huv_b : u * v ∈ ball (0 : ℂ) Rη := by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖u‖ * ‖v‖ < (ρ / 4) * (ρ / 4) := mul_lt_mul'' hu_lt hv_lt (norm_nonneg _) (norm_nonneg _)
        _ ≤ ρCan * 1 := by nlinarith
        _ < Rη := by linarith
    rw [mem_ball_zero_iff, hT_eq, Prod.norm_def]
    refine max_lt (by linarith) ?_; rw [norm_mul]
    calc ‖v‖ * ‖G (u * v)‖ ≤ (ρ / 4) * (3 / 2) :=
          mul_le_mul hv_lt.le (hG_bd _ huv_b) (norm_nonneg _) (by positivity)
      _ < ρ / 2 := by linarith
  have hT_diff : DifferentiableOn ℂ T (ball (0 : ℂ × ℂ) (ρ / 4)) := by
    intro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have huv_b : u * v ∈ ball (0 : ℂ) Rη := by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖u‖ * ‖v‖ < (ρ / 4) * (ρ / 4) := mul_lt_mul'' ((le_max_left _ _).trans_lt hz_lt)
            ((le_max_right _ _).trans_lt hz_lt) (norm_nonneg _) (norm_nonneg _)
        _ ≤ ρCan * 1 := by nlinarith
        _ < Rη := by linarith
    have hprod_d : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.1 * z.2) (u, v) :=
      differentiableAt_fst.mul differentiableAt_snd
    have hG_at := (hG_diff.differentiableAt (isOpen_ball.mem_nhds huv_b)).comp (u, v) hprod_d
    have h2 := differentiableAt_snd.mul hG_at
    have hT_fun : T = fun z : ℂ × ℂ => (z.1, z.2 * G (z.1 * z.2)) := funext hT_eq
    rw [hT_fun]; exact (differentiableAt_fst.prodMk h2).differentiableWithinAt
  let FT : ℂ × ℂ → ℂ := fun z => F (T z)
  have hFT_diff : DifferentiableOn ℂ FT (ball (0 : ℂ × ℂ) (ρ / 4)) :=
    hF_diff.comp hT_diff fun z hz => ball_subset_ball (by linarith) (hT_maps z hz)
  have ht := taylor2_spec (f := FT) (R₀ := ρ / 4) (R₁ := ρ / 6) (R := ρ / 8) (M := M)
    (by positivity) (by linarith) (by linarith) hM
    (fun v hv => hFT_diff.comp (differentiableOn_id.prodMk (differentiableOn_const v))
      (fun u hu => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu => hFT_diff.comp ((differentiableOn_const u).prodMk differentiableOn_id)
      (fun v hv => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu v hv => hF_bd (T (u, v))
      (ball_subset_ball (by linarith) (hT_maps (u, v) (by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))))
  set c := taylor2 FT
  have hρ4_le_r : ρ / 4 ≤ r := by linarith
  have hzA_ρ4 : HasS2Norm (ρ / 4) zA := hasS2Norm_mono (by positivity) hρ4_le_r hzA
  have hleA_ρ4 : s2Norm (ρ / 4) zA ≤ 1 / 8 := (s2Norm_mono (by positivity) hρ4_le_r hzA).trans hleA
  have hinv_c : ∀ z ∈ ball (0 : ℂ × ℂ) (ρ / 16),
      s2Eval c z.1 z.2 = s2Eval c (moserSigma h zA z).1 (moserSigma h zA z).2 := by
    intro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have hu_lt := (le_max_left _ _).trans_lt hz_lt; have hv_lt := (le_max_right _ _).trans_lt hz_lt
    have hI_le : ‖u * v‖ ≤ (ρ / 4) ^ 2 := by
      rw [norm_mul]; calc ‖u‖ * ‖v‖ ≤ (ρ / 16) * (ρ / 16) := mul_le_mul hu_lt.le hv_lt.le (norm_nonneg _) (by positivity)
        _ ≤ (ρ / 4) ^ 2 := by nlinarith
    have hlam := moser_lam_bounds hh0 hh1 (by positivity : 0 < ρ / 4) hzA_ρ4 hiA hleA_ρ4 hI_le
    have hsig1 : ‖(moserSigma h zA (u, v)).1‖ ≤ ρ / 8 := by
      dsimp only [moserSigma]; rw [norm_mul]
      calc ‖Complex.exp ((h : ℂ) * moserA zA (u * v))‖ * ‖u‖ ≤ 2 * (ρ / 16) :=
            mul_le_mul hlam.1 hu_lt.le (norm_nonneg _) (by norm_num)
        _ = ρ / 8 := by ring
    have hsig2 : ‖(moserSigma h zA (u, v)).2‖ ≤ ρ / 8 := by
      dsimp only [moserSigma]; rw [norm_mul, Complex.exp_neg]
      calc ‖(Complex.exp ((h : ℂ) * moserA zA (u * v)))⁻¹‖ * ‖v‖ ≤ 1 * (ρ / 16) :=
            mul_le_mul hlam.2 hv_lt.le (norm_nonneg _) zero_le_one
        _ ≤ ρ / 8 := by linarith
    rw [ht.2.2.2 (hu_lt.le.trans (by linarith)) (hv_lt.le.trans (by linarith)),
      ht.2.2.2 hsig1 hsig2]
    dsimp only [FT]
    rw [hT_conj (u, v) (ball_subset_ball (by linarith) hz)]
    exact (hF_inv (T (u, v)) (hT_maps (u, v) (ball_subset_ball (by linarith) hz))).symm
  have hi_c : IsISeries c :=
    moser_jac_isISeries hh0 hh1 (by positivity : 0 < ρ / 4) (by positivity : 0 < ρ / 16)
      (by linarith) (by simpa [show ρ / 4 / 2 = ρ / 8 by ring] using ht.2.1)
      hzA_ρ4 hiA hA0 hleA_ρ4 hinv_c
  have hc_spec := iSeries1D_spec (by positivity : 0 < ρ / 8) ht.2.1 hi_c
  refine ⟨c, ht.2.1, hi_c, ?_, ?_⟩
  · intro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have hu_lt := (le_max_left _ _).trans_lt hz_lt; have hv_lt := (le_max_right _ _).trans_lt hz_lt
    have huv_c4 : u * v ∈ closedBall (0 : ℂ) (Rη / 4) := by
      rw [mem_closedBall_zero_iff, norm_mul]
      calc ‖u‖ * ‖v‖ ≤ (ρ / 16) * (ρ / 16) := mul_le_mul hu_lt.le hv_lt.le (norm_nonneg _) (by positivity)
        _ ≤ ρCan * 1 := by nlinarith
        _ ≤ Rη / 4 := by linarith
    have hηu_b : ηInv (u * v) ∈ ball (0 : ℂ) Rη :=
      closedBall_subset_ball (by linarith) (hηInv_spec _ huv_c4).1
    have hTInv1 : ‖(TInv (u, v)).1‖ ≤ ρ / 8 := by rw [hTInv_eq]; exact hu_lt.le.trans (by linarith)
    have hTInv2 : ‖(TInv (u, v)).2‖ ≤ ρ / 8 := by
      rw [hTInv_eq]; dsimp only; rw [norm_mul]
      calc ‖v‖ * ‖(G (ηInv (u * v)))⁻¹‖ ≤ (ρ / 16) * 2 :=
            mul_le_mul hv_lt.le (hG_inv_bd _ hηu_b) (norm_nonneg _) (by positivity)
        _ = ρ / 8 := by ring
    have hTp := hTInv_props (u, v) (ball_subset_ball (by linarith) hz)
    have hev := ht.2.2.2 hTInv1 hTInv2
    dsimp only [FT] at hev; rw [hTp.1] at hev
    rw [← hev, hc_spec.2.1 hTInv1 hTInv2, hTp.2]
  · rintro ⟨hG_real, hF_real⟩
    refine taylor2_isReal (R₀ := ρ / 4) (M := M) (by positivity) hM
      (fun v hv => hFT_diff.comp (differentiableOn_id.prodMk (differentiableOn_const v))
        (fun u hu => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
      (fun u hu => hFT_diff.comp ((differentiableOn_const u).prodMk differentiableOn_id)
        (fun v hv => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
      (fun u hu v hv => hF_bd (T (u, v))
        (ball_subset_ball (by linarith) (hT_maps (u, v) (by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))))
      fun x y hx hy => ?_
    dsimp only [FT]; rw [hT_eq]
    have hxy_lt : |x * y| < Rη := by
      rw [abs_mul]; calc |x| * |y| < (ρ / 4) * (ρ / 4) := mul_lt_mul'' hx hy (abs_nonneg _) (abs_nonneg _)
        _ ≤ ρCan * 1 := by nlinarith
        _ < Rη := by linarith
    have hG_im : (G ((x : ℂ) * (y : ℂ))).im = 0 := by rw [← Complex.ofReal_mul]; exact hG_real (x * y) hxy_lt
    have hG_eq : G ((x : ℂ) * (y : ℂ)) = ((G ((x : ℂ) * (y : ℂ))).re : ℂ) := Complex.ext rfl (by simp [hG_im])
    set y' : ℝ := y * (G ((x : ℂ) * (y : ℂ))).re
    have hy'_eq : (y : ℂ) * G ((x : ℂ) * (y : ℂ)) = (y' : ℂ) := by rw [hG_eq, ← Complex.ofReal_mul]
    have hy'_lt : |y'| < ρ := by
      have hxy_b : ((x : ℂ), (y : ℂ)) ∈ ball (0 : ℂ × ℂ) (ρ / 4) := by
        rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt hx hy
      have h2 := (le_max_right _ _).trans_lt (mem_ball_zero_iff.mp (hT_maps _ hxy_b))
      rw [hT_eq] at h2; dsimp only at h2; rw [hy'_eq, Complex.norm_real, Real.norm_eq_abs] at h2; linarith
    rw [hy'_eq]; exact hF_real x y' (by linarith) hy'_lt

/-! ## 2. Area-preserving diagonal scaling `S(u, v) = (s(uv) u, s(uv)⁻¹ v)` -/

/-- Area-preserving diagonal scaling `S(u, v) = (s(uv) u, s(uv)⁻¹ v)` has `det (jacMat S z) = 1`
and `jacMat S 0 = 1` whenever `s` is holomorphic, nonvanishing, and `s 0 = 1`. -/
lemma scale_chart_det_one {Rs ρS : ℝ} (hρS : 0 < ρS) (hρS_sq : ρS ^ 2 ≤ Rs)
    {s : ℂ → ℂ} (hs_diff : DifferentiableOn ℂ s (ball (0 : ℂ) Rs)) (hs0 : s 0 = 1)
    (hs_ne : ∀ I ∈ ball (0 : ℂ) Rs, s I ≠ 0) :
    let S : ℂ × ℂ → ℂ × ℂ := fun z => (s (z.1 * z.2) * z.1, (s (z.1 * z.2))⁻¹ * z.2)
    DifferentiableOn ℂ S (ball (0 : ℂ × ℂ) ρS) ∧
    S 0 = 0 ∧ jacMat S 0 = 1 ∧
    ∀ z ∈ ball (0 : ℂ × ℂ) ρS, (jacMat S z).det = 1 := by
  let S : ℂ × ℂ → ℂ × ℂ := fun z => (s (z.1 * z.2) * z.1, (s (z.1 * z.2))⁻¹ * z.2)
  have huv_mem : ∀ z ∈ ball (0 : ℂ × ℂ) ρS, z.1 * z.2 ∈ ball (0 : ℂ) Rs := fun ⟨u, v⟩ hz => by
    have hz_lt := mem_ball_zero_iff.mp hz; rw [mem_ball_zero_iff, norm_mul]
    calc ‖u‖ * ‖v‖ < ρS * ρS := mul_lt_mul'' ((le_max_left _ _).trans_lt hz_lt)
          ((le_max_right _ _).trans_lt hz_lt) (norm_nonneg _) (norm_nonneg _)
      _ = ρS ^ 2 := (sq ρS).symm
      _ ≤ Rs := hρS_sq
  have hS_fderiv : ∀ z ∈ ball (0 : ℂ × ℂ) ρS,
      let sv := s (z.1 * z.2); let sd := deriv s (z.1 * z.2)
      HasFDerivAt S
        (((sv + z.1 * z.2 * sd) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            (z.1 * z.1 * sd) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
          ((-(sv ^ 2)⁻¹ * sd * z.2 * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            (sv⁻¹ - z.1 * z.2 * (sv ^ 2)⁻¹ * sd) • ContinuousLinearMap.snd ℂ ℂ ℂ)) z := by
    intro ⟨u, v⟩ hz
    have huv := huv_mem (u, v) hz
    have hs_at : HasDerivAt s (deriv s (u * v)) (u * v) :=
      (hs_diff.differentiableAt (isOpen_ball.mem_nhds huv)).hasDerivAt
    have hprod_fd : HasFDerivAt (fun w : ℂ × ℂ => w.1 * w.2)
        (v • ContinuousLinearMap.fst ℂ ℂ ℂ + u • ContinuousLinearMap.snd ℂ ℂ ℂ) (u, v) := by
      have h1 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (u, v))).mul (hasFDerivAt_snd (𝕜 := ℂ) (p := (u, v)))
      convert h1 using 1; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [add_comm]
    have hs_comp : HasFDerivAt (fun w : ℂ × ℂ => s (w.1 * w.2))
        ((deriv s (u * v) * v) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (deriv s (u * v) * u) • ContinuousLinearMap.snd ℂ ℂ ℂ) (u, v) := by
      have hc := hs_at.hasFDerivAt.comp (u, v) hprod_fd
      refine hc.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
    have h1 : HasFDerivAt (fun w : ℂ × ℂ => s (w.1 * w.2) * w.1)
        ((s (u * v) + u * v * deriv s (u * v)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (u * u * deriv s (u * v)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (u, v) := by
      have hm := hs_comp.mul (hasFDerivAt_fst (𝕜 := ℂ) (p := (u, v)))
      refine hm.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
    have hsinv_comp : HasFDerivAt (fun w : ℂ × ℂ => (s (w.1 * w.2))⁻¹)
        ((-(s (u * v) ^ 2)⁻¹ * deriv s (u * v) * v) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (-(s (u * v) ^ 2)⁻¹ * deriv s (u * v) * u) • ContinuousLinearMap.snd ℂ ℂ ℂ) (u, v) := by
      have hi := (hasDerivAt_inv (hs_ne _ huv)).hasFDerivAt.comp (u, v) hs_comp
      refine hi.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
    have h2 : HasFDerivAt (fun w : ℂ × ℂ => (s (w.1 * w.2))⁻¹ * w.2)
        ((-(s (u * v) ^ 2)⁻¹ * deriv s (u * v) * v * v) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          ((s (u * v))⁻¹ - u * v * (s (u * v) ^ 2)⁻¹ * deriv s (u * v)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (u, v) := by
      have hm := hsinv_comp.mul (hasFDerivAt_snd (𝕜 := ℂ) (p := (u, v)))
      refine hm.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
    exact (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine ⟨fun z hz => (hS_fderiv z hz).differentiableAt.differentiableWithinAt,
    by simp [Prod.zero_eq_mk], ?_, ?_⟩
  · have hfd0 := hS_fderiv 0 (Metric.mem_ball_self hρS)
    have hjac0 : jacMat S 0 = !![1, 0; 0, 1] := by
      refine jacMat_eq_of_hasFDerivAt hfd0 ?_ ?_ <;> (ext <;> simp [hs0])
    rw [hjac0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro ⟨u, v⟩ hz
    have hfd := hS_fderiv (u, v) hz
    set sv := s (u * v); set sd := deriv s (u * v)
    have hne : sv ≠ 0 := hs_ne _ (huv_mem (u, v) hz)
    have hjac : jacMat S (u, v) = !![sv + u * v * sd, u * u * sd;
        -(sv ^ 2)⁻¹ * sd * v * v, sv⁻¹ - u * v * (sv ^ 2)⁻¹ * sd] := by
      refine jacMat_eq_of_hasFDerivAt hfd ?_ ?_ <;> (ext <;> simp [sv, sd])
    rw [hjac, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne]; ring

/-! ## 3. Pullback reverser `R̃ = Φ_can⁻¹ ∘ swap ∘ Φ_can` preserves `I = u v` -/

lemma sigmaCan_prod_eq (h : ℝ) (A : ℂ → ℂ) (w : ℂ × ℂ) :
    (sigmaCan h A w).1 * (sigmaCan h A w).2 = w.1 * w.2 := by
  dsimp only [sigmaCan]
  rw [show Complex.exp ((h : ℂ) * A (w.1 * w.2)) * w.1 *
        (Complex.exp (-((h : ℂ) * A (w.1 * w.2))) * w.2) =
      (Complex.exp ((h : ℂ) * A (w.1 * w.2)) *
        Complex.exp (-((h : ℂ) * A (w.1 * w.2)))) * (w.1 * w.2) by ring,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Constructs the pulled-back reverser `R̃ = Φ_can⁻¹ ∘ Prod.swap ∘ Φ_can` and proves
`R̃ (R̃ z) = z`, `σ (R̃ (σ z)) = R̃ z`, realness, and `(R̃ z).1 * (R̃ z).2 = z.1 * z.2`. -/
lemma rev_involution_preserves_I {r h Rη ρCan ρInv : ℝ}
    (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hρCan_pos : 0 < ρCan) (hρInv_pos : 0 < ρInv)
    (hρCan_le_r4 : ρCan ≤ r / 4) (hρCan_le_Rη : ρCan ≤ Rη / 8)
    (hρCan_lt1 : ρCan < 1) (hρInv_le : ρInv ≤ ρCan / 8) (hRη_le_sq : Rη / 2 ≤ r ^ 2)
    {zA : ℕ × ℕ → ℂ} (hzA : HasS2Norm r zA) (hiA : IsISeries zA)
    (hA0 : zA (0, 0) = 0) (hleA : s2Norm r zA ≤ 1 / 8)
    {G ηInv A_can : ℂ → ℂ} {T TInv Φ_can F : ℂ × ℂ → ℂ × ℂ}
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) Rη))
    (hG_sub : ∀ I ∈ ball (0 : ℂ) Rη, ‖G I - 1‖ ≤ 1 / 2 ∧ G I ≠ 0)
    (hηInv_spec : ∀ I' ∈ closedBall (0 : ℂ) (Rη / 4),
      ηInv I' ∈ closedBall (0 : ℂ) (Rη / 2) ∧ ‖ηInv I'‖ ≤ 2 * ‖I'‖ ∧ I' = ηInv I' * G (ηInv I'))
    (hT_eq : ∀ z : ℂ × ℂ, T z = (z.1, z.2 * G (z.1 * z.2)))
    (hTInv_eq : ∀ z : ℂ × ℂ, TInv z = (z.1, z.2 * (G (ηInv (z.1 * z.2)))⁻¹))
    (hAcan_eq : ∀ I' : ℂ, A_can I' = moserA zA (ηInv I'))
    (hTInv_props : ∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
      T (TInv z) = z ∧ (TInv z).1 * (TInv z).2 = ηInv (z.1 * z.2))
    (hT_conj : ∀ z ∈ ball (0 : ℂ × ℂ) (ρCan / 4),
      T (moserSigma h zA z) = sigmaCan h A_can (T z))
    (hΦcan_diff : DifferentiableOn ℂ Φ_can (ball (0 : ℂ × ℂ) ρCan))
    (hΦcan0 : Φ_can 0 = 0) (hjac_Φcan0 : jacMat Φ_can 0 = 1)
    (hΦcan_conj : ∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
      ‖(Φ_can z).1‖ ≤ 1 / 12 ∧ ‖(Φ_can z).2‖ ≤ 1 / 12 ∧
      F (Φ_can z) = Φ_can (sigmaCan h A_can z))
    (hΦcan_fderiv : ∀ z ∈ ball (0 : ℂ × ℂ) ρInv,
      ‖fderiv ℂ Φ_can z - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 1 / 2)
    (hΦcan_real : ∀ x y : ℝ, |x| < ρCan → |y| < ρCan →
      (Φ_can (x, y)).1.im = 0 ∧ (Φ_can (x, y)).2.im = 0)
    (hF_rev : ∀ w ∈ ball (0 : ℂ × ℂ) (1 / 10), Prod.swap (F (Prod.swap (F w))) = w)
    (hηInv_diff : DifferentiableOn ℂ ηInv (ball (0 : ℂ) (Rη / 4))) :
    let ρR : ℝ := ρInv / 8
    ∃ Rtilde : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ Rtilde (ball (0 : ℂ × ℂ) ρR) ∧
      Rtilde 0 = 0 ∧ jacMat Rtilde 0 = !![0, 1; 1, 0] ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) ρR,
        Φ_can (Rtilde z) = Prod.swap (Φ_can z) ∧ ‖Rtilde z‖ ≤ 3 * ‖z‖) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) (ρR / 16),
        Rtilde (Rtilde z) = z ∧ sigmaCan h A_can (Rtilde (sigmaCan h A_can z)) = Rtilde z) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) (ρR / 256), (Rtilde z).1 * (Rtilde z).2 = z.1 * z.2) ∧
      (∀ x y : ℝ, |x| < ρR → |y| < ρR →
        (Rtilde (x, y)).1.im = 0 ∧ (Rtilde (x, y)).2.im = 0) := by
  set ρR : ℝ := ρInv / 8
  have hρR_pos : 0 < ρR := by dsimp [ρR]; positivity
  obtain ⟨Φ_inv, hΦinv_spec, hΦinv_left, _, hΦinv_diff, hΦinv_jac, hΦinv0, hΦinv_real_imp⟩ :=
    holo_inv_2d hρInv_pos (hΦcan_diff.mono (ball_subset_ball (by linarith)))
      (by simpa [Prod.zero_eq_mk] using hΦcan0) hΦcan_fderiv
  have hΦinv_real : ∀ x y : ℝ, |x| ≤ ρInv / 4 → |y| ≤ ρInv / 4 →
      (Φ_inv (x, y)).1.im = 0 ∧ (Φ_inv (x, y)).2.im = 0 :=
    hΦinv_real_imp fun x y hx hy => hΦcan_real x y (by linarith) (by linarith)
  have hΦcan_norm : ∀ z ∈ ball (0 : ℂ × ℂ) ρInv, ‖Φ_can z‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
    intro z hz
    have hfd : ∀ w ∈ ball (0 : ℂ × ℂ) ρInv,
        ‖fderivWithin ℂ (fun u => Φ_can u - u) (ball 0 ρInv) w‖ ≤ 1 / 2 := fun w hw => by
      have h1 : HasFDerivAt (fun u => Φ_can u - u)
          (fderiv ℂ Φ_can w - ContinuousLinearMap.id ℂ (ℂ × ℂ)) w :=
        ((hΦcan_diff.mono (ball_subset_ball (by linarith))).differentiableAt
          (isOpen_ball.mem_nhds hw)).hasFDerivAt.sub (hasFDerivAt_id w)
      rw [h1.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn w hw)]; exact hΦcan_fderiv w hw
    have hmvt := (convex_ball (0 : ℂ × ℂ) ρInv).norm_image_sub_le_of_norm_fderivWithin_le
      ((hΦcan_diff.mono (ball_subset_ball (by linarith))).sub differentiableOn_id) hfd
      (Metric.mem_ball_self hρInv_pos) hz
    simp only [Pi.sub_apply, id_eq, hΦcan0, sub_zero] at hmvt
    have htri := norm_add_le (Φ_can z - z) z; rw [sub_add_cancel] at htri; linarith
  let Rtilde : ℂ × ℂ → ℂ × ℂ := fun z => Φ_inv (Prod.swap (Φ_can z))
  have hswap_norm : ∀ w : ℂ × ℂ, ‖Prod.swap w‖ = ‖w‖ := fun ⟨a, b⟩ => by simp [Prod.norm_def, max_comm]
  have hR_maps : ∀ z ∈ ball (0 : ℂ × ℂ) ρR,
      Prod.swap (Φ_can z) ∈ ball (0 : ℂ × ℂ) (ρInv / 4) ∧
      Φ_can (Rtilde z) = Prod.swap (Φ_can z) ∧ ‖Rtilde z‖ ≤ 3 * ‖z‖ := by
    intro z hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have hsw_b : Prod.swap (Φ_can z) ∈ ball (0 : ℂ × ℂ) (ρInv / 4) := by
      rw [mem_ball_zero_iff, hswap_norm]
      have h1 := hΦcan_norm z (ball_subset_ball (by dsimp [ρR]; linarith) hz); dsimp [ρR] at hz_lt; linarith
    have hsp := hΦinv_spec _ (ball_subset_closedBall hsw_b)
    refine ⟨hsw_b, hsp.2.2, ?_⟩
    have h1 := hΦcan_norm z (ball_subset_ball (by dsimp [ρR]; linarith) hz)
    have h2 : ‖Rtilde z‖ ≤ 2 * ‖Prod.swap (Φ_can z)‖ := hsp.2.1
    rw [hswap_norm] at h2; linarith
  have hR_diff : DifferentiableOn ℂ Rtilde (ball (0 : ℂ × ℂ) ρR) := by
    have hΦsub : DifferentiableOn ℂ Φ_can (ball (0 : ℂ × ℂ) ρR) :=
      hΦcan_diff.mono (ball_subset_ball (by dsimp [ρR]; linarith))
    have hsw : DifferentiableOn ℂ (fun w : ℂ × ℂ => Prod.swap (Φ_can w)) (ball (0 : ℂ × ℂ) ρR) :=
      (differentiable_snd.comp_differentiableOn hΦsub).prodMk
        (differentiable_fst.comp_differentiableOn hΦsub)
    exact hΦinv_diff.comp hsw fun z hz => (hR_maps z hz).1
  have hR0 : Rtilde 0 = 0 := by dsimp [Rtilde]; rw [hΦcan0]; simpa [Prod.zero_eq_mk] using hΦinv0
  have hR_jac0 : jacMat Rtilde 0 = !![0, 1; 1, 0] := by
    have hPhi_at := hΦcan_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρCan_pos))
    have hInv_at := hΦinv_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    have hsw_at : DifferentiableAt ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) 0 := differentiableAt_snd.prodMk differentiableAt_fst
    have hjac_inv0 : jacMat Φ_inv 0 = 1 := by
      have h1 := hΦinv_jac 0 (Metric.mem_ball_self (by positivity))
      rw [show Φ_inv 0 = 0 by simpa [Prod.zero_eq_mk] using hΦinv0, hjac_Φcan0, one_mul] at h1; exact h1
    have hjac_sw0 : jacMat (Prod.swap : ℂ × ℂ → ℂ × ℂ) 0 = !![0, 1; 1, 0] :=
      jacMat_eq_of_hasFDerivAt ((hasFDerivAt_snd (𝕜 := ℂ)).prodMk (hasFDerivAt_fst (𝕜 := ℂ)))
        (by ext <;> simp) (by ext <;> simp)
    have hsw0 : Prod.swap (0 : ℂ × ℂ) = 0 := by simp [Prod.zero_eq_mk]
    have hsw_at' : DifferentiableAt ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) (Φ_can 0) := by rw [hΦcan0]; exact hsw_at
    have hInv_at' : DifferentiableAt ℂ Φ_inv ((Prod.swap ∘ Φ_can) 0) := by
      simp only [Function.comp_apply, hΦcan0, hsw0]; exact hInv_at
    have hc1 := jacMat_comp (g := Φ_inv) (f := Prod.swap ∘ Φ_can) hInv_at' (hsw_at'.comp 0 hPhi_at)
    have hc2 := jacMat_comp (g := Prod.swap) (f := Φ_can) hsw_at' hPhi_at
    change jacMat (Φ_inv ∘ (Prod.swap ∘ Φ_can)) 0 = !![0, 1; 1, 0]
    rw [hc1, hc2]
    simp only [Function.comp_apply, hΦcan0, hsw0, hjac_inv0, hjac_sw0, hjac_Φcan0, one_mul, mul_one]
  have hlam_can : ∀ I ∈ ball (0 : ℂ) (Rη / 4),
      ‖Complex.exp ((h : ℂ) * A_can I)‖ ≤ 2 ∧ ‖(Complex.exp ((h : ℂ) * A_can I))⁻¹‖ ≤ 1 := fun I hI => by
    rw [hAcan_eq]
    exact moser_lam_bounds hh0 hh1 hr hzA hiA hleA
      ((mem_closedBall_zero_iff.mp (hηInv_spec I (ball_subset_closedBall hI)).1).trans hRη_le_sq)
  have hR_inv_conj : ∀ z ∈ ball (0 : ℂ × ℂ) (ρR / 16),
      Rtilde (Rtilde z) = z ∧ sigmaCan h A_can (Rtilde (sigmaCan h A_can z)) = Rtilde z := by
    intro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have hRz_b : Rtilde (u, v) ∈ ball (0 : ℂ × ℂ) ρR := by
      rw [mem_ball_zero_iff]; linarith [(hR_maps (u, v) (ball_subset_ball (by linarith) hz)).2.2]
    have hRRz_c : Rtilde (Rtilde (u, v)) ∈ closedBall (0 : ℂ × ℂ) (ρInv / 8) := by
      rw [mem_closedBall_zero_iff]
      have h1 := (hR_maps _ hRz_b).2.2; have h2 := (hR_maps (u, v) (ball_subset_ball (by linarith) hz)).2.2
      have h3 : ‖Rtilde (Rtilde (u, v))‖ ≤ ρR := by linarith
      exact h3
    have hinv_eq : Rtilde (Rtilde (u, v)) = (u, v) := by
      have h1 : Φ_can (Rtilde (Rtilde (u, v))) = Φ_can (u, v) := by
        rw [(hR_maps _ hRz_b).2.1, (hR_maps (u, v) (ball_subset_ball (by linarith) hz)).2.1, Prod.swap_swap]
      have h2 := congrArg Φ_inv h1
      rw [hΦinv_left _ hRRz_c, hΦinv_left _ (ball_subset_closedBall (ball_subset_ball (by dsimp [ρR]; linarith) hz))] at h2
      exact h2
    have huv_b : u * v ∈ ball (0 : ℂ) (Rη / 4) := by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖u‖ * ‖v‖ < (ρR / 16) * (ρR / 16) := mul_lt_mul'' ((le_max_left _ _).trans_lt hz_lt)
            ((le_max_right _ _).trans_lt hz_lt) (norm_nonneg _) (norm_nonneg _)
        _ ≤ ρCan * 1 := by dsimp [ρR]; nlinarith
        _ < Rη / 4 := by linarith
    have hlam := hlam_can _ huv_b
    have hsig_b : sigmaCan h A_can (u, v) ∈ ball (0 : ℂ × ℂ) (ρR / 8) := by
      rw [mem_ball_zero_iff, sigmaCan, Prod.norm_def, norm_mul, norm_mul, Complex.exp_neg]
      have hu_lt : ‖u‖ < ρR / 16 := (le_max_left _ _).trans_lt hz_lt
      have hv_lt : ‖v‖ < ρR / 16 := (le_max_right _ _).trans_lt hz_lt
      exact max_lt (by linarith [mul_le_mul_of_nonneg_right hlam.1 (norm_nonneg u)])
        (by linarith [mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg v)])
    have hRsig_b : Rtilde (sigmaCan h A_can (u, v)) ∈ ball (0 : ℂ × ℂ) (3 * ρR / 8) := by
      rw [mem_ball_zero_iff]
      have h1 := (hR_maps _ (ball_subset_ball (by linarith) hsig_b)).2.2
      have h2 := mem_ball_zero_iff.mp hsig_b; linarith
    have hprod_Rsig : (Rtilde (sigmaCan h A_can (u, v))).1 * (Rtilde (sigmaCan h A_can (u, v))).2 ∈ ball (0 : ℂ) (Rη / 4) := by
      rw [mem_ball_zero_iff, norm_mul]; have h1 := mem_ball_zero_iff.mp hRsig_b
      calc _ < (3 * ρR / 8) * (3 * ρR / 8) := mul_lt_mul'' ((le_max_left _ _).trans_lt h1)
            ((le_max_right _ _).trans_lt h1) (norm_nonneg _) (norm_nonneg _)
        _ ≤ ρCan * 1 := by dsimp [ρR]; nlinarith
        _ < Rη / 4 := by linarith
    have hlam2 := hlam_can _ hprod_Rsig
    have hsRs_c : sigmaCan h A_can (Rtilde (sigmaCan h A_can (u, v))) ∈ closedBall (0 : ℂ × ℂ) (ρInv / 8) := by
      rw [mem_closedBall_zero_iff, sigmaCan, Prod.norm_def, norm_mul, norm_mul, Complex.exp_neg]
      have h1 := mem_ball_zero_iff.mp hRsig_b
      refine max_le ?_ ?_
      · calc _ ≤ 2 * (3 * ρR / 8) := mul_le_mul hlam2.1 ((le_max_left _ _).trans_lt h1).le (norm_nonneg _) (by norm_num)
          _ ≤ ρInv / 8 := by dsimp [ρR]; linarith
      · calc _ ≤ 1 * (3 * ρR / 8) := mul_le_mul hlam2.2 ((le_max_right _ _).trans_lt h1).le (norm_nonneg _) zero_le_one
          _ ≤ ρInv / 8 := by dsimp [ρR]; linarith
    have hconj_eq : Φ_can (sigmaCan h A_can (Rtilde (sigmaCan h A_can (u, v)))) = Φ_can (Rtilde (u, v)) := by
      have h1 := (hΦcan_conj _ (ball_subset_ball (by dsimp [ρR]; linarith) hRsig_b)).2.2
      have h2 := (hR_maps _ (ball_subset_ball (by linarith) hsig_b)).2.1
      have h3 := (hΦcan_conj (u, v) (ball_subset_ball (by dsimp [ρR]; linarith) hz)).2.2
      have h4 := (hR_maps (u, v) (ball_subset_ball (by linarith) hz)).2.1
      have hΦz_10 : Φ_can (u, v) ∈ ball (0 : ℂ × ℂ) (1 / 10) := by
        have hc := hΦcan_conj (u, v) (ball_subset_ball (by dsimp [ρR]; linarith) hz)
        rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt (by linarith [hc.1]) (by linarith [hc.2.1])
      have hrev := congrArg Prod.swap (hF_rev (Φ_can (u, v)) hΦz_10)
      rw [Prod.swap_swap] at hrev; rw [← h1, h2, ← h3, hrev, h4]
    have hconj_final := congrArg Φ_inv hconj_eq
    rw [hΦinv_left _ hsRs_c, hΦinv_left _ (ball_subset_closedBall (by simpa [ρR] using hRz_b))] at hconj_final
    exact ⟨hinv_eq, hconj_final⟩
  -- Prove `(R̃ z).1 * (R̃ z).2 = z.1 * z.2` via `sigmaCan_invariant_is_fn_of_I` + `holo_involution_eq_id`
  have hIR_eq : ∀ z ∈ ball (0 : ℂ × ℂ) (ρR / 256), (Rtilde z).1 * (Rtilde z).2 = z.1 * z.2 := by
    let IR : ℂ × ℂ → ℂ := fun z => (Rtilde z).1 * (Rtilde z).2
    have hIR_diff : DifferentiableOn ℂ IR (ball (0 : ℂ × ℂ) (ρR / 8)) :=
      ((differentiable_fst.comp_differentiableOn hR_diff).mul
        (differentiable_snd.comp_differentiableOn hR_diff)).mono (ball_subset_ball (by linarith))
    have hIR_bd : ∀ z ∈ ball (0 : ℂ × ℂ) (ρR / 8), ‖IR z‖ ≤ 1 := fun z hz => by
      dsimp only [IR]; rw [norm_mul]
      have h1 := (hR_maps z (ball_subset_ball (by linarith) hz)).2.2
      have h2 := mem_ball_zero_iff.mp hz
      have h3 : ‖Rtilde z‖ ≤ 1 := by dsimp [ρR] at h2 ⊢; linarith
      exact (mul_le_mul ((le_max_left _ _).trans h3) ((le_max_right _ _).trans h3) (norm_nonneg _) zero_le_one).trans (by norm_num)
    obtain ⟨cI, hcI, hiI, hcI_eval, _⟩ := sigmaCan_invariant_is_fn_of_I hh0 hh1
      (ρ := ρR / 8) (M := 1) (by positivity) (by dsimp [ρR]; linarith) hρCan_le_r4 hρCan_le_Rη
      hρCan_lt1 zero_le_one hzA hiA hA0 hleA hG_diff hG_sub hT_eq hTInv_eq hηInv_spec
      hTInv_props hT_conj hIR_diff hIR_bd (fun z hz => by
        dsimp only [IR]
        have h1 := (hR_inv_conj z (by simpa [show ρR / 8 / 2 = ρR / 16 by ring] using hz)).2
        rw [← sigmaCan_prod_eq h A_can (Rtilde (sigmaCan h A_can z)), h1])
    let f : ℂ → ℂ := fun I' => iSeries1D cI (ηInv I')
    set Rf : ℝ := (ρR / 256) ^ 2
    have hRf_pos : 0 < Rf := by dsimp [Rf]; positivity
    have hRf_le : Rf ≤ Rη / 4 := by dsimp [Rf, ρR]; nlinarith
    have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) Rf) := by
      refine (iSeries1D_spec (by positivity : 0 < ρR / 8 / 8) hcI hiI).1.comp
        (hηInv_diff.mono (ball_subset_ball hRf_le)) fun I' hI' => ?_
      have h1 := (hηInv_spec I' (ball_subset_closedBall (ball_subset_ball hRf_le hI'))).2.1
      have h2 := mem_ball_zero_iff.mp hI'; rw [mem_ball_zero_iff]; dsimp [Rf] at h2; nlinarith
    have hf0 : f 0 = 0 := by
      have h0 := hcI_eval 0 (Metric.mem_ball_self (by positivity))
      simp only [IR, hR0, Prod.fst_zero, Prod.snd_zero, mul_zero] at h0; exact h0.symm
    have hfd0 : deriv f 0 = 1 := by
      have hf_at := (hf_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hRf_pos))).hasDerivAt
      have hslope_f : Tendsto (fun w : ℂ => f w / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f 0)) := by
        simpa [hf0, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hf_at
      have hsq_punct : Tendsto (fun t : ℂ => t ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht; exact pow_ne_zero 2 ht
      have hlim1 : Tendsto (fun t : ℂ => f (t ^ 2) / t ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f 0)) := hslope_f.comp hsq_punct
      have hR_at := (hR_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρR_pos))).hasFDerivAt
      have hdiag : HasDerivAt (fun t : ℂ => Rtilde (t, t)) (fderiv ℂ Rtilde 0 (1, 1)) 0 := by
        have hpair : HasFDerivAt (fun t : ℂ => (t, t))
            (ContinuousLinearMap.toSpanSingleton ℂ ((1 : ℂ), (1 : ℂ))) 0 :=
          ((hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_id' (0 : ℂ))).hasFDerivAt
        have hR0' : HasFDerivAt Rtilde (fderiv ℂ Rtilde 0) ((0 : ℂ), (0 : ℂ)) := by
          rw [← Prod.zero_eq_mk]; exact hR_at
        have hc := HasFDerivAt.comp (g := Rtilde) (f := fun t : ℂ => (t, t)) (0 : ℂ) hR0' hpair
        exact hc.hasDerivAt.congr_deriv (by simp [ContinuousLinearMap.comp_apply])
      have hR11 : fderiv ℂ Rtilde 0 (1, 1) = (1, 1) := by
        have hdecomp : ((1 : ℂ), (1 : ℂ)) = (1, 0) + (0, 1) := by ext <;> simp
        have h00 := congrFun (congrFun hR_jac0 0) 0; have h10 := congrFun (congrFun hR_jac0 1) 0
        have h01 := congrFun (congrFun hR_jac0 0) 1; have h11 := congrFun (congrFun hR_jac0 1) 1
        simp only [jacMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h01 h11
        rw [hdecomp, map_add]; ext <;> simp [h00, h10, h01, h11]
      rw [hR11] at hdiag
      have hd1 : HasDerivAt (fun t : ℂ => (Rtilde (t, t)).1) 1 0 :=
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp (0 : ℂ) hdiag.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
      have hd2 : HasDerivAt (fun t : ℂ => (Rtilde (t, t)).2) 1 0 :=
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp (0 : ℂ) hdiag.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
      have hsl1 : Tendsto (fun t : ℂ => (Rtilde (t, t)).1 / t) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        simpa [show (Rtilde (0, 0)).1 = 0 by simpa [Prod.zero_eq_mk] using congrArg Prod.fst hR0,
          div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd1
      have hsl2 : Tendsto (fun t : ℂ => (Rtilde (t, t)).2 / t) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        simpa [show (Rtilde (0, 0)).2 = 0 by simpa [Prod.zero_eq_mk] using congrArg Prod.snd hR0,
          div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd2
      have hlim2 : Tendsto (fun t : ℂ => f (t ^ 2) / t ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        refine (by simpa using hsl1.mul hsl2 : Tendsto (fun t : ℂ => ((Rtilde (t, t)).1 / t) * ((Rtilde (t, t)).2 / t))
          (𝓝[≠] (0 : ℂ)) (𝓝 1)).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ρR / 256)),
          self_mem_nhdsWithin] with t ht _
        have htt : (t, t) ∈ ball (0 : ℂ × ℂ) (ρR / 8 / 16) := by
          rw [mem_ball_zero_iff, Prod.norm_def, max_self]; exact (mem_ball_zero_iff.mp ht).trans_le (by linarith)
        have heq := hcI_eval (t, t) htt; dsimp only [IR] at heq
        change ((Rtilde (t, t)).1 / t) * ((Rtilde (t, t)).2 / t) = f (t ^ 2) / t ^ 2
        rw [div_mul_div_comm, ← sq, heq, sq]
      exact tendsto_nhds_unique hlim1 hlim2
    have hff : ∀ᶠ I' in 𝓝 (0 : ℂ), f (f I') = I' := by
      set δ : ℝ := ρR / 1024; have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < δ ^ 2)] with I' hI'
      have hI'_lt := mem_ball_zero_iff.mp hI'
      let u : ℂ := I' / (δ : ℂ); let v : ℂ := (δ : ℂ)
      have huv_m : (u, v) ∈ ball (0 : ℂ × ℂ) (ρR / 512) := by
        rw [mem_ball_zero_iff, Prod.norm_def]
        refine max_lt ?_ (by dsimp [v, δ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
        dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos, div_lt_iff₀ hδ_pos]
        have h1 : ‖I'‖ < δ * δ := by rwa [sq] at hI'_lt
        have h2 : δ < ρR / 512 := by dsimp [δ]; linarith
        nlinarith
      have huv_eq : u * v = I' := div_mul_cancel₀ I' (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
      have hRuv_m : Rtilde (u, v) ∈ ball (0 : ℂ × ℂ) (ρR / 8 / 16) := by
        rw [mem_ball_zero_iff]
        have h1 := (hR_maps (u, v) (ball_subset_ball (by linarith) huv_m)).2.2
        have h2 := mem_ball_zero_iff.mp huv_m; linarith
      have h1 := hcI_eval (u, v) (ball_subset_ball (by linarith) huv_m)
      have h2 := hcI_eval (Rtilde (u, v)) hRuv_m
      have hinv := (hR_inv_conj (u, v) (ball_subset_ball (by linarith) huv_m)).1
      dsimp only [IR] at h1 h2; rw [huv_eq] at h1; rw [hinv, huv_eq] at h2
      dsimp only [f]; rw [← h1, ← h2]
    have hf_id := holo_involution_eq_id hRf_pos hf_diff hf0 hfd0 hff
    intro z hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have hprod_Rf : z.1 * z.2 ∈ ball (0 : ℂ) Rf := by
      rw [mem_ball_zero_iff, norm_mul, show Rf = (ρR / 256) * (ρR / 256) by dsimp [Rf]; ring]
      exact mul_lt_mul'' ((le_max_left _ _).trans_lt hz_lt) ((le_max_right _ _).trans_lt hz_lt)
        (norm_nonneg _) (norm_nonneg _)
    exact (hcI_eval z (ball_subset_ball (by linarith) hz)).trans (hf_id _ hprod_Rf)
  refine ⟨Rtilde, hR_diff, hR0, hR_jac0, fun z hz => ⟨(hR_maps z hz).2.1, (hR_maps z hz).2.2⟩,
    hR_inv_conj, hIR_eq, ?_⟩
  intro x y hx hy
  have hΦr := hΦcan_real x y (by dsimp [ρR] at hx; linarith) (by dsimp [ρR] at hy; linarith)
  have hxy_b : ((x : ℂ), (y : ℂ)) ∈ ball (0 : ℂ × ℂ) ρR := by
    rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt hx hy
  have hsw_lt := mem_ball_zero_iff.mp (hR_maps _ hxy_b).1
  set a : ℝ := (Φ_can (x, y)).1.re; set b : ℝ := (Φ_can (x, y)).2.re
  have hΦ_eq : Φ_can (x, y) = ((a : ℂ), (b : ℂ)) :=
    Prod.ext (Complex.ext rfl (by simp [a, hΦr.1])) (Complex.ext rfl (by simp [b, hΦr.2]))
  have hsw_eq : Prod.swap (Φ_can (x, y)) = ((b : ℂ), (a : ℂ)) := by rw [hΦ_eq]; rfl
  rw [hsw_eq, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hsw_lt
  dsimp only [Rtilde]; rw [hsw_eq]
  exact hΦinv_real b a ((le_max_left _ _).trans_lt hsw_lt).le ((le_max_right _ _).trans_lt hsw_lt).le

end SmallParameterStandardMap.ReturnGeom.R02
