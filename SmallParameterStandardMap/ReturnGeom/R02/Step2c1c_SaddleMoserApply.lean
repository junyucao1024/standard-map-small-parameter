module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c1b2_SaddleEigenbasis

@[expose] public section

/-!
# `R02` Stage 2c1c: Conjugated 3-Step Saddle Map, Uniform Perturbation Limit, and Moser Fixed Point

1. Conjugates `slowStep3 K` by the reverser-symmetric symplectic eigenbasis `eigLin K`:
   `saddleConjugated K = eigLinInv K ∘ slowStep3 K ∘ eigLin K = D_h + h P_K`, verifying
   holomorphy, `det = 1`, exact swap-reversibility, realness, and `DF̃_K(0) = diag(e^h, e^{-h})`.
2. Proves uniform convergence `saddlePert K z → saddlePertLim z` on `ball (0 : ℂ × ℂ) (1 / 5)` as
   `K → 0⁺`, yielding uniform `s2Norm` bounds and `HasOrderGe 2` + `IsRealS2` for `(P₁ K, P₂ K)`.
3. Applies `taylor2_spec` and `exists_moser_fixedPoint` to obtain the uniform `K`-independent
   radius `r > 0` and Moser fixed point `(U₁ K, U₂ K, zA K)` for all `0 < K ≤ K₀`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Conjugated 3-step map `F̃_K`, normalized perturbation `P_K`, and limiting `P_lim` -/

/-- Three-step slow map conjugated into the reverser-symmetric symplectic eigenbasis `(u, v)`. -/
noncomputable def saddleConjugated (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  eigLinInv K (slowStep3 K (eigLin K z))

/-- Normalized nonlinear perturbation `P_K(u, v) = h⁻¹ (F̃_K(u, v) - (e^h u, e^{-h} v))`. -/
noncomputable def saddlePert (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  let h := Splitting.R01.hSaddle K
  ((h : ℂ)⁻¹ * ((saddleConjugated K z).1 - Complex.exp (h : ℂ) * z.1),
   (h : ℂ)⁻¹ * ((saddleConjugated K z).2 - Complex.exp (-(h : ℂ)) * z.2))

/-- Limiting perturbation `P_lim(u, v) = (g(u - v), g(u - v))` where
`g(w) = (sin(3 w / √2) - 3 w / √2) / (3 √2)`. -/
noncomputable def saddlePertLim (z : ℂ × ℂ) : ℂ × ℂ :=
  let w : ℂ := 3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ)
  let g : ℂ := (Complex.sin w - w) / (3 * (Real.sqrt 2 : ℂ))
  (g, g)

lemma eigLin_hasFDerivAt (K : ℝ) (z : ℂ × ℂ) :
    DifferentiableAt ℂ (eigLin K) z ∧ jacMat (eigLin K) z = (eigMat K).map Complex.ofReal := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_mul (eigMat K 0 0 : ℂ)).add
    ((hasFDerivAt_snd (𝕜 := ℂ) (p := z)).const_mul (eigMat K 0 1 : ℂ))
  have h2 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_mul (eigMat K 1 0 : ℂ)).add
    ((hasFDerivAt_snd (𝕜 := ℂ) (p := z)).const_mul (eigMat K 1 1 : ℂ))
  have h := h1.prodMk h2
  refine ⟨h.differentiableAt, jacMat_eq_of_hasFDerivAt h (by simp) (by simp)⟩

lemma eigLinInv_hasFDerivAt (K : ℝ) (z : ℂ × ℂ) :
    DifferentiableAt ℂ (eigLinInv K) z ∧ jacMat (eigLinInv K) z = (eigMatInv K).map Complex.ofReal := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_mul (eigMatInv K 0 0 : ℂ)).add
    ((hasFDerivAt_snd (𝕜 := ℂ) (p := z)).const_mul (eigMatInv K 0 1 : ℂ))
  have h2 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_mul (eigMatInv K 1 0 : ℂ)).add
    ((hasFDerivAt_snd (𝕜 := ℂ) (p := z)).const_mul (eigMatInv K 1 1 : ℂ))
  have h := h1.prodMk h2
  refine ⟨h.differentiableAt, jacMat_eq_of_hasFDerivAt h (by simp) (by simp)⟩

private lemma sqrt_two_gt : (1.4 : ℝ) < Real.sqrt 2 := by
  have h1 : (1.4 : ℝ) ^ 2 < 2 := by norm_num
  calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) h1

lemma eigLin_norm_le {K : ℝ} (hs1 : 4 / 5 ≤ saddleScale K) (hs2 : saddleScale K ≤ 5 / 4)
    (z : ℂ × ℂ) : ‖eigLin K z‖ ≤ 2 * ‖z‖ ∧ ‖eigLinInv K z‖ ≤ 2 * ‖z‖ := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := sqrt_two_gt
  have hs_pos : 0 < saddleScale K := by linarith
  have h_s : saddleScale K / Real.sqrt 2 ≤ 1 := by rw [div_le_one hsq2_pos]; linarith
  have h_si : 1 / (saddleScale K * Real.sqrt 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hlin : ∀ (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 → ‖(a : ℂ) * z.1 + (b : ℂ) * z.2‖ ≤ 2 * ‖z‖ := by
    intro a b ha hb
    have htri := norm_add_le ((a : ℂ) * z.1) ((b : ℂ) * z.2)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri
    have hz1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
    have hz2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
    nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have ha1 : |saddleScale K / Real.sqrt 2| ≤ 1 := by rwa [abs_of_pos (by positivity)]
  have ha2 : |-(saddleScale K / Real.sqrt 2)| ≤ 1 := by rwa [abs_neg]
  have ha3 : |1 / (saddleScale K * Real.sqrt 2)| ≤ 1 := by rwa [abs_of_pos (by positivity)]
  have ha4 : |-(1 / (saddleScale K * Real.sqrt 2))| ≤ 1 := by rwa [abs_neg]
  refine ⟨max_le ?_ ?_, max_le ?_ ?_⟩
  · simpa [eigLin, eigMat, neg_div] using hlin _ _ ha1 ha2
  · simpa [eigLin, eigMat] using hlin _ _ ha3 ha3
  · simpa [eigLinInv, eigMatInv] using hlin _ _ ha3 ha1
  · simpa [eigLinInv, eigMatInv, neg_div] using hlin _ _ ha4 ha1

lemma eigLinInv_sub (K : ℝ) (w₁ w₂ : ℂ × ℂ) :
    eigLinInv K (w₁ - w₂) = eigLinInv K w₁ - eigLinInv K w₂ := by
  rcases w₁ with ⟨a₁, b₁⟩; rcases w₂ with ⟨a₂, b₂⟩
  unfold eigLinInv; ext <;> dsimp <;> ring

private lemma abs_exp_sub_one_sub_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    |Real.exp h - 1 - h| ≤ 2 * h ^ 2 ∧ |Real.exp (-h) - 1 + h| ≤ 2 * h ^ 2 := by
  have h1 : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have h2 : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
  have hprod : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_le : Real.exp h ≤ 1 + h + 2 * h ^ 2 := by
    have hmul : Real.exp h * (1 - h) ≤ 1 := by
      calc Real.exp h * (1 - h) ≤ Real.exp h * Real.exp (-h) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos h).le
        _ = 1 := hprod
    nlinarith
  have hexp_neg_le : Real.exp (-h) ≤ 1 - h + 2 * h ^ 2 := by
    have hmul : Real.exp (-h) * (1 + h) ≤ 1 := by
      calc Real.exp (-h) * (1 + h) ≤ Real.exp (-h) * Real.exp h :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-h)).le
        _ = 1 := by rw [mul_comm, hprod]
    nlinarith
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ## 2. Local structure and uniform convergence of `saddleConjugated` and `saddlePert` -/

/-- Local holomorphy, `det = 1`, swap-reversibility, realness, and linearization of `saddleConjugated K`. -/
theorem saddleConjugated_local_props :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        0 < h ∧ h ≤ 1 / 2 ∧
        DifferentiableOn ℂ (saddleConjugated K) (ball (0 : ℂ × ℂ) (1 / 5)) ∧
        (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5), (jacMat (saddleConjugated K) z).det = 1) ∧
        (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 10),
          Prod.swap (saddleConjugated K (Prod.swap (saddleConjugated K z))) = z) ∧
        (∀ x y : ℝ, |x| < 1 / 5 → |y| < 1 / 5 →
          (saddleConjugated K (x, y)).1.im = 0 ∧ (saddleConjugated K (x, y)).2.im = 0) ∧
        saddleConjugated K (0, 0) = (0, 0) ∧
        jacMat (saddleConjugated K) (0, 0) = !![Complex.exp (h : ℂ), 0; 0, Complex.exp (-(h : ℂ))] := by
  obtain ⟨K₁, hK₁, hK₁_inv5, hholo⟩ := slowStep3_holo_det_rev
  obtain ⟨K₂, C_lin, hK₂, _, _, hjac⟩ := slowStep3_jac_structure
  obtain ⟨K₃, C_s, hK₃, hC_s, heig⟩ := saddle_eigenbasis_spec
  let K₀ : ℝ := min (min K₁ K₂) (min K₃ (1 / (5 * (C_s + 1))))
  refine ⟨K₀, by dsimp [K₀]; positivity, ?_⟩
  intro K hK0 hKK₀
  have hKK₁ : K ≤ K₁ := hKK₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKK₂ : K ≤ K₂ := hKK₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKK₃ : K ≤ K₃ := hKK₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hK_cs : K ≤ 1 / (5 * (C_s + 1)) := hKK₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hdiff3, hdet3, _, hrev3, hreal3⟩ := hholo hK0 hKK₁
  obtain ⟨hM_im, _, _, _, _, _⟩ := hjac hK0 hKK₂
  obtain ⟨hh0, hh1, hs_pos, hs_err, hdiag⟩ := heig hK0 hKK₃
  have hCsK : C_s * K ≤ 1 / 5 := by
    have := (le_div_iff₀ (by positivity : 0 < 5 * (C_s + 1))).mp hK_cs; nlinarith
  have hs1 : 4 / 5 ≤ saddleScale K := by rw [abs_le] at hs_err; linarith
  have hs2 : saddleScale K ≤ 5 / 4 := by rw [abs_le] at hs_err; linarith
  have hp := eigMat_props_of_pos hs_pos
  have hmaps : ∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5), eigLin K z ∈ ball (0 : ℂ × ℂ) (1 / 2) := fun z hz => by
    rw [mem_ball, dist_zero_right] at hz ⊢
    calc ‖eigLin K z‖ ≤ 2 * ‖z‖ := (eigLin_norm_le hs1 hs2 z).1
      _ < 1 / 2 := by linarith
  have hmaps10 : ∀ z ∈ ball (0 : ℂ × ℂ) (1 / 10), eigLin K z ∈ ball (0 : ℂ × ℂ) (1 / 4) := fun z hz => by
    rw [mem_ball, dist_zero_right] at hz ⊢
    calc ‖eigLin K z‖ ≤ 2 * ‖z‖ := (eigLin_norm_le hs1 hs2 z).1
      _ < 1 / 4 := by linarith
  have hdiff_c : DifferentiableOn ℂ (saddleConjugated K) (ball (0 : ℂ × ℂ) (1 / 5)) := fun z hz => by
    have hd1 := (eigLin_hasFDerivAt K z).1
    have hd2 := hdiff3.differentiableAt (isOpen_ball.mem_nhds (hmaps z hz))
    have hd3 := (eigLinInv_hasFDerivAt K (slowStep3 K (eigLin K z))).1
    exact (hd3.comp z (hd2.comp z hd1)).differentiableWithinAt
  have hjac_c : ∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5),
      jacMat (saddleConjugated K) z =
        (eigMatInv K).map Complex.ofReal * jacMat (slowStep3 K) (eigLin K z) * (eigMat K).map Complex.ofReal := by
    intro z hz
    have hd1 := eigLin_hasFDerivAt K z
    have hd2 := hdiff3.differentiableAt (isOpen_ball.mem_nhds (hmaps z hz))
    have hd3 := eigLinInv_hasFDerivAt K (slowStep3 K (eigLin K z))
    have hc1 : DifferentiableAt ℂ (slowStep3 K ∘ eigLin K) z :=
      DifferentiableAt.comp (g := slowStep3 K) (f := eigLin K) z hd2 hd1.1
    change jacMat (eigLinInv K ∘ (slowStep3 K ∘ eigLin K)) z = _
    rw [jacMat_comp (g := eigLinInv K) (f := slowStep3 K ∘ eigLin K) hd3.1 hc1,
      jacMat_comp (g := slowStep3 K) (f := eigLin K) hd2 hd1.1]
    dsimp only [Function.comp_apply]
    rw [hd3.2, hd1.2, Matrix.mul_assoc]
  have hdet_map : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (M.map Complex.ofReal).det = (M.det : ℂ) := fun M => by
    simp [Matrix.det_fin_two]
  have hdet_E : ((eigMat K).map Complex.ofReal).det = 1 := by rw [hdet_map, hp.1, Complex.ofReal_one]
  have hdet_Ei : ((eigMatInv K).map Complex.ofReal).det = 1 := by
    have h1 : (eigMat K).det * (eigMatInv K).det = 1 := by rw [← Matrix.det_mul, hp.2.1, Matrix.det_one]
    rw [hp.1, one_mul] at h1
    rw [hdet_map, h1, Complex.ofReal_one]
  have h0_lin : eigLin K (0, 0) = (0, 0) := by unfold eigLin; simp
  have h0_inv : eigLinInv K (0, 0) = (0, 0) := by unfold eigLinInv; simp
  have hKinv1 : K ≤ kMaxInv 1 := (hKK₁.trans hK₁_inv5).trans (by unfold kMaxInv; gcongr; norm_num)
  have h0_fix : slowStep3 K (0, 0) = (0, 0) := (slowStep_zero_cycle hK0 hKinv1).2.2.2
  refine ⟨hh0, hh1, hdiff_c, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hjac_c z hz, Matrix.det_mul, Matrix.det_mul, hdet_Ei, hdet3 _ (hmaps z hz), hdet_E, mul_one, mul_one]
  · intro z hz
    unfold saddleConjugated
    have hswap : ∀ w : ℂ × ℂ, eigLin K (Prod.swap (eigLinInv K w)) = slowRev w := fun w => by
      have h1 := hp.2.2.2.2.2 (eigLinInv K w)
      rw [hp.2.2.2.2.1 w] at h1; exact h1
    have hswap_inv : ∀ w : ℂ × ℂ, Prod.swap (eigLinInv K w) = eigLinInv K (slowRev w) := fun w => by
      rw [← hswap w, hp.2.2.2.1]
    rw [hswap_inv, hswap, hrev3 (eigLin K z) (hmaps10 z hz), hp.2.2.2.1]
  · intro x y hx hy
    have hz_mem : ((x : ℂ), (y : ℂ)) ∈ ball (0 : ℂ × ℂ) (1 / 5) := by
      rw [mem_ball, dist_zero_right, Prod.norm_def, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt hx hy
    have he_mem := hmaps ((x : ℂ), (y : ℂ)) hz_mem
    rw [mem_ball, dist_zero_right, Prod.norm_def] at he_mem
    set q := eigMat K 0 0 * x + eigMat K 0 1 * y
    set Y := eigMat K 1 0 * x + eigMat K 1 1 * y
    have hlin_re : eigLin K ((x : ℂ), (y : ℂ)) = ((q : ℂ), (Y : ℂ)) := by
      unfold eigLin; ext <;> simp [q, Y]
    have hq_lt : |q| < 1 / 2 := by
      have h := (le_max_left _ _).trans_lt he_mem
      rw [hlin_re] at h; simpa [Complex.norm_real, Real.norm_eq_abs] using h
    have hY_lt : |Y| < 1 / 2 := by
      have h := (le_max_right _ _).trans_lt he_mem
      rw [hlin_re] at h; simpa [Complex.norm_real, Real.norm_eq_abs] using h
    obtain ⟨h1, h2⟩ := hreal3 q Y hq_lt hY_lt
    unfold saddleConjugated eigLinInv; rw [hlin_re]; dsimp only
    simp [h1, h2]
  · unfold saddleConjugated; rw [h0_lin, h0_fix, h0_inv]
  · rw [hjac_c (0, 0) (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 5)), h0_lin]
    have hM_eq : jacMat (slowStep3 K) (0, 0) = (slowStep3Jac K).map Complex.ofReal := by
      ext i j; simp [slowStep3Jac, Complex.ext_iff, hM_im i j]
    rw [hM_eq]
    have hmul : (eigMatInv K).map Complex.ofReal * (slowStep3Jac K).map Complex.ofReal * (eigMat K).map Complex.ofReal =
        (eigMatInv K * slowStep3Jac K * eigMat K).map Complex.ofReal := by
      change (eigMatInv K).map Complex.ofRealHom * (slowStep3Jac K).map Complex.ofRealHom *
          (eigMat K).map Complex.ofRealHom = (eigMatInv K * slowStep3Jac K * eigMat K).map Complex.ofRealHom
      rw [← Matrix.map_mul, ← Matrix.map_mul]
    rw [hmul, hdiag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ofReal_exp]

private lemma saddlePert_disp_err {K δ C_3 : ℝ} {z : ℂ × ℂ}
    (hK0 : 0 < K) (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hh0 : 0 < Splitting.R01.hSaddle K)
    (hrat_err : |3 * aOfK K / Splitting.R01.hSaddle K - 1| < δ)
    (hs_pos : 0 < saddleScale K) (hs_d : |saddleScale K - 1| ≤ δ / 20)
    (hC3K : C_3 * K ≤ δ / 20) (hz : z ∈ ball (0 : ℂ × ℂ) (1 / 5))
    (hr1 : ‖(slowStep3 K (eigLin K z)).1 - ((eigLin K z).1 + 3 * (aOfK K : ℂ) * (eigLin K z).2)‖ ≤
      C_3 * K * aOfK K)
    (hr2 : ‖(slowStep3 K (eigLin K z)).2 - ((eigLin K z).2 + (aOfK K : ℂ) * Complex.sin (3 * (eigLin K z).1))‖ ≤
      C_3 * K * aOfK K) :
    let h := Splitting.R01.hSaddle K
    let sq2 : ℝ := Real.sqrt 2
    let q₀ : ℂ := (z.1 - z.2) / (sq2 : ℂ)
    let Y₀ : ℂ := (z.1 + z.2) / (sq2 : ℂ)
    let d₁ : ℂ := (slowStep3 K (eigLin K z)).1 - (eigLin K z).1
    let d₂ : ℂ := (slowStep3 K (eigLin K z)).2 - (eigLin K z).2
    ‖(h : ℂ)⁻¹ * d₁ - Y₀‖ ≤ 2 * δ ∧
    ‖(h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3‖ ≤ 5 * δ ∧
    ‖Y₀‖ ≤ 1 ∧ ‖Complex.sin (3 * q₀) / 3‖ ≤ 3 := by
  intro h sq2 q₀ Y₀ d₁ d₂
  set a := aOfK K; set s := saddleScale K
  have hrat_le2 : 3 * a / h ≤ 2 := by rw [abs_lt] at hrat_err; linarith
  have hs1 : 4 / 5 ≤ s := by rw [abs_le] at hs_d; linarith
  have hs2 : s ≤ 5 / 4 := by rw [abs_le] at hs_d; linarith
  have hz_norm : ‖z‖ < 1 / 5 := by simpa [mem_ball, dist_zero_right] using hz
  have hz1 : ‖z.1‖ ≤ 1 / 5 := ((le_max_left _ _).trans_lt hz_norm).le
  have hz2 : ‖z.2‖ ≤ 1 / 5 := ((le_max_right _ _).trans_lt hz_norm).le
  set q := (eigLin K z).1; set Y := (eigLin K z).2
  have hq_norm : ‖q‖ ≤ 2 / 5 := ((le_max_left _ _).trans (eigLin_norm_le hs1 hs2 z).1).trans (by linarith)
  have hY_norm : ‖Y‖ ≤ 2 / 5 := ((le_max_right _ _).trans (eigLin_norm_le hs1 hs2 z).1).trans (by linarith)
  have hsq2_gt : (1.4 : ℝ) < sq2 := sqrt_two_gt
  have hsq2_pos : 0 < sq2 := by linarith
  have hq_diff : ‖q - q₀‖ ≤ δ / 20 := by
    have hrew : q - q₀ = (((s - 1) / sq2 : ℝ) : ℂ) * (z.1 - z.2) := by
      dsimp [q, q₀, eigLin, eigMat, sq2, s]; push_cast; ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hsq2_pos]
    have h1 : ‖z.1 - z.2‖ ≤ 2 / 5 := (norm_sub_le _ _).trans (by linarith)
    have h2 : |s - 1| / sq2 ≤ δ / 20 := by rw [div_le_iff₀ hsq2_pos]; nlinarith
    exact (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans (by linarith)
  have hY_diff : ‖Y - Y₀‖ ≤ δ / 10 := by
    have hrew : Y - Y₀ = (((1 - s) / (s * sq2) : ℝ) : ℂ) * (z.1 + z.2) := by
      change ((1 / (s * sq2) : ℝ) : ℂ) * z.1 + ((1 / (s * sq2) : ℝ) : ℂ) * z.2 - (z.1 + z.2) / (sq2 : ℂ) =
        (((1 - s) / (s * sq2) : ℝ) : ℂ) * (z.1 + z.2)
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne', Complex.ofReal_ne_zero.mpr hsq2_pos.ne']
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < s * sq2)]
    have h1 : ‖z.1 + z.2‖ ≤ 2 / 5 := (norm_add_le _ _).trans (by linarith)
    have h2 : |1 - s| / (s * sq2) ≤ δ / 10 := by
      rw [abs_sub_comm, div_le_iff₀ (by positivity : 0 < s * sq2)]
      have hssq : 1 ≤ s * sq2 := by nlinarith
      nlinarith
    exact (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans (by linarith)
  have hq0_n : ‖q₀‖ ≤ 2 / 5 := by
    dsimp [q₀]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq2_pos, div_le_iff₀ hsq2_pos]
    linarith [norm_sub_le z.1 z.2]
  have him2 : |(3 * q₀).im| ≤ 2 := by
    have h : |(3 * q₀).im| = 3 * |q₀.im| := by simp [abs_mul]
    rw [h]; linarith [Complex.abs_im_le_norm q₀]
  have he2 : Real.exp 2 ≤ 8 := by
    have h1' : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]; nlinarith [Real.exp_pos 1]
  have hsin_diff : ‖Complex.sin (3 * q) / 3 - Complex.sin (3 * q₀) / 3‖ ≤ 8 * (δ / 20) := by
    have hrew : Complex.sin (3 * q) / 3 - Complex.sin (3 * q₀) / 3 = (Complex.sin (3 * q) - Complex.sin (3 * q₀)) / 3 := by ring
    rw [hrew, norm_div, Complex.norm_ofNat]
    have him1 : |(3 * q).im| ≤ 2 := by
      have h : |(3 * q).im| = 3 * |q.im| := by simp [abs_mul]
      rw [h]; linarith [Complex.abs_im_le_norm q]
    have hs := norm_csin_sub_le him1 him2
    rw [← mul_sub, norm_mul, Complex.norm_ofNat] at hs
    have h24 : Real.exp 2 * (3 * ‖q - q₀‖) ≤ 24 * (δ / 20) := by
      calc Real.exp 2 * (3 * ‖q - q₀‖) ≤ 8 * (3 * (δ / 20)) :=
            mul_le_mul he2 (by linarith) (by positivity) (by norm_num)
        _ = 24 * (δ / 20) := by ring
    linarith
  have hY0_norm : ‖Y₀‖ ≤ 1 := by
    dsimp [Y₀]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq2_pos, div_le_one hsq2_pos]
    linarith [norm_add_le z.1 z.2]
  have hsin0_norm : ‖Complex.sin (3 * q₀) / 3‖ ≤ 3 := by
    rw [norm_div, Complex.norm_ofNat]
    have hs := (norm_csin_le_exp_abs_im (3 * q₀)).trans (Real.exp_le_exp.mpr him2)
    linarith
  have ha0 : 0 < a := aOfK_pos hK0
  have hC3_nn : 0 ≤ C_3 * K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hr1) ha0
  have hd1_err : ‖(h : ℂ)⁻¹ * d₁ - Y₀‖ ≤ 2 * δ := by
    have hrew : (h : ℂ)⁻¹ * d₁ - Y₀ =
        (h : ℂ)⁻¹ * ((slowStep3 K (q, Y)).1 - (q + 3 * (a : ℂ) * Y)) +
        ((3 * a / h - 1 : ℝ) : ℂ) * Y + (Y - Y₀) := by
      dsimp [d₁]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh0.ne']; ring
    rw [hrew]
    have t1 : ‖(h : ℂ)⁻¹ * ((slowStep3 K (q, Y)).1 - (q + 3 * (a : ℂ) * Y))‖ ≤ δ / 20 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      calc h⁻¹ * ‖(slowStep3 K (q, Y)).1 - (q + 3 * (a : ℂ) * Y)‖
          ≤ h⁻¹ * (C_3 * K * a) := mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = (C_3 * K) * ((3 * a / h) / 3) := by field_simp [hh0.ne']
        _ ≤ (δ / 20) * (2 / 3) := mul_le_mul hC3K (by linarith) (by positivity) (by positivity)
        _ ≤ δ / 20 := by linarith
    have t2 : ‖((3 * a / h - 1 : ℝ) : ℂ) * Y‖ ≤ δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hrat_err.le hY_norm (norm_nonneg _) hδ.le).trans (by linarith)
    have htri := norm_add_le ((h : ℂ)⁻¹ * ((slowStep3 K (q, Y)).1 - (q + 3 * (a : ℂ) * Y)) + ((3 * a / h - 1 : ℝ) : ℂ) * Y) (Y - Y₀)
    have htri2 := norm_add_le ((h : ℂ)⁻¹ * ((slowStep3 K (q, Y)).1 - (q + 3 * (a : ℂ) * Y))) (((3 * a / h - 1 : ℝ) : ℂ) * Y)
    linarith
  have hd2_err : ‖(h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3‖ ≤ 5 * δ := by
    have hrew : (h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3 =
        (h : ℂ)⁻¹ * ((slowStep3 K (q, Y)).2 - (Y + (a : ℂ) * Complex.sin (3 * q))) +
        ((3 * a / h - 1 : ℝ) : ℂ) * (Complex.sin (3 * q) / 3) +
        (Complex.sin (3 * q) / 3 - Complex.sin (3 * q₀) / 3) := by
      dsimp [d₂]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh0.ne']; ring
    rw [hrew]
    have t1 : ‖(h : ℂ)⁻¹ * ((slowStep3 K (q, Y)).2 - (Y + (a : ℂ) * Complex.sin (3 * q)))‖ ≤ δ / 20 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      calc h⁻¹ * ‖(slowStep3 K (q, Y)).2 - (Y + (a : ℂ) * Complex.sin (3 * q))‖
          ≤ h⁻¹ * (C_3 * K * a) := mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = (C_3 * K) * ((3 * a / h) / 3) := by field_simp [hh0.ne']
        _ ≤ (δ / 20) * (2 / 3) := mul_le_mul hC3K (by linarith) (by positivity) (by positivity)
        _ ≤ δ / 20 := by linarith
    have hsinq_norm : ‖Complex.sin (3 * q) / 3‖ ≤ 4 := by
      have := norm_add_le (Complex.sin (3 * q) / 3 - Complex.sin (3 * q₀) / 3) (Complex.sin (3 * q₀) / 3)
      rw [sub_add_cancel] at this; linarith
    have t2 : ‖((3 * a / h - 1 : ℝ) : ℂ) * (Complex.sin (3 * q) / 3)‖ ≤ 4 * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hrat_err.le hsinq_norm (norm_nonneg _) hδ.le).trans (by linarith)
    have htri := norm_add_le ((h : ℂ)⁻¹ * ((slowStep3 K (q, Y)).2 - (Y + (a : ℂ) * Complex.sin (3 * q))) +
        ((3 * a / h - 1 : ℝ) : ℂ) * (Complex.sin (3 * q) / 3))
      (Complex.sin (3 * q) / 3 - Complex.sin (3 * q₀) / 3)
    have htri2 := norm_add_le ((h : ℂ)⁻¹ * ((slowStep3 K (q, Y)).2 - (Y + (a : ℂ) * Complex.sin (3 * q))))
      (((3 * a / h - 1 : ℝ) : ℂ) * (Complex.sin (3 * q) / 3))
    linarith
  exact ⟨hd1_err, hd2_err, hY0_norm, hsin0_norm⟩

private lemma saddlePert_pointwise_err {K δ C_3 : ℝ} {z : ℂ × ℂ}
    (hK0 : 0 < K) (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hh0 : 0 < Splitting.R01.hSaddle K) (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2)
    (hh_lt : Splitting.R01.hSaddle K < δ)
    (hrat_err : |3 * aOfK K / Splitting.R01.hSaddle K - 1| < δ)
    (hs_pos : 0 < saddleScale K) (hs_d : |saddleScale K - 1| ≤ δ / 20)
    (hC3K : C_3 * K ≤ δ / 20) (hz : z ∈ ball (0 : ℂ × ℂ) (1 / 5))
    (hr1 : ‖(slowStep3 K (eigLin K z)).1 - ((eigLin K z).1 + 3 * (aOfK K : ℂ) * (eigLin K z).2)‖ ≤
      C_3 * K * aOfK K)
    (hr2 : ‖(slowStep3 K (eigLin K z)).2 - ((eigLin K z).2 + (aOfK K : ℂ) * Complex.sin (3 * (eigLin K z).1))‖ ≤
      C_3 * K * aOfK K) :
    ‖(saddlePert K z).1 - (saddlePertLim z).1‖ ≤ 100 * δ ∧
    ‖(saddlePert K z).2 - (saddlePertLim z).2‖ ≤ 100 * δ := by
  obtain ⟨hd1_err, hd2_err, hY0_norm, hsin0_norm⟩ :=
    saddlePert_disp_err hK0 hδ hδ10 hh0 hrat_err hs_pos hs_d hC3K hz hr1 hr2
  set h := Splitting.R01.hSaddle K; set s := saddleScale K; set sq2 : ℝ := Real.sqrt 2
  set q₀ : ℂ := (z.1 - z.2) / (sq2 : ℂ); set Y₀ : ℂ := (z.1 + z.2) / (sq2 : ℂ)
  set d₁ : ℂ := (slowStep3 K (eigLin K z)).1 - (eigLin K z).1
  set d₂ : ℂ := (slowStep3 K (eigLin K z)).2 - (eigLin K z).2
  have hs1 : 4 / 5 ≤ s := by rw [abs_le] at hs_d; linarith
  have hp := eigMat_props_of_pos hs_pos
  have hz_norm : ‖z‖ < 1 / 5 := by simpa [mem_ball, dist_zero_right] using hz
  have hz1 : ‖z.1‖ ≤ 1 / 5 := ((le_max_left _ _).trans_lt hz_norm).le
  have hz2 : ‖z.2‖ ≤ 1 / 5 := ((le_max_right _ _).trans_lt hz_norm).le
  have hsq2_gt : (1.4 : ℝ) < sq2 := sqrt_two_gt
  have hsq2_pos : 0 < sq2 := by linarith
  have hconj_sub : saddleConjugated K z - z = eigLinInv K (slowStep3 K (eigLin K z) - eigLin K z) := by
    unfold saddleConjugated; rw [eigLinInv_sub, hp.2.2.2.1]
  have hexp_err := abs_exp_sub_one_sub_le hh0 hh1
  have hsq2c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2c_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq2_pos.ne'
  have hlim_eq1 : (saddlePertLim z).1 = (Y₀ + Complex.sin (3 * q₀) / 3) / (sq2 : ℂ) - z.1 := by
    unfold saddlePertLim; dsimp only [q₀, Y₀, sq2]
    rw [show 3 * ((z.1 - z.2) / (Real.sqrt 2 : ℂ)) = 3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ) by ring]
    field_simp [hsq2c_ne]; linear_combination (3 * z.1) * hsq2c
  have hlim_eq2 : (saddlePertLim z).2 = (-Y₀ + Complex.sin (3 * q₀) / 3) / (sq2 : ℂ) + z.2 := by
    unfold saddlePertLim; dsimp only [q₀, Y₀, sq2]
    rw [show 3 * ((z.1 - z.2) / (Real.sqrt 2 : ℂ)) = 3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ) by ring]
    field_simp [hsq2c_ne]; linear_combination (-3 * z.2) * hsq2c
  have hc1_eq : (saddleConjugated K z).1 - z.1 =
      (eigMatInv K 0 0 : ℂ) * d₁ + (eigMatInv K 0 1 : ℂ) * d₂ := by
    have := congrArg Prod.fst hconj_sub; simpa [eigLinInv, d₁, d₂] using this
  have hc2_eq : (saddleConjugated K z).2 - z.2 =
      (eigMatInv K 1 0 : ℂ) * d₁ + (eigMatInv K 1 1 : ℂ) * d₂ := by
    have := congrArg Prod.snd hconj_sub; simpa [eigLinInv, d₁, d₂] using this
  have ha_inv_err : |1 / (s * sq2) - 1 / sq2| ≤ δ / 10 := by
    rw [show 1 / (s * sq2) - 1 / sq2 = (1 - s) / (s * sq2) by field_simp [hs_pos.ne', hsq2_pos.ne'],
      abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < s * sq2), div_le_iff₀ (by positivity : 0 < s * sq2)]
    have hssq : 1 ≤ s * sq2 := by
      calc (1 : ℝ) ≤ (4 / 5) * 1.4 := by norm_num
        _ ≤ s * sq2 := mul_le_mul hs1 hsq2_gt.le (by norm_num) hs_pos.le
    calc |s - 1| ≤ δ / 20 := hs_d
      _ ≤ (δ / 10) * 1 := by linarith
      _ ≤ (δ / 10) * (s * sq2) := mul_le_mul_of_nonneg_left hssq (by positivity)
  have ha_s_err : |s / sq2 - 1 / sq2| ≤ δ / 20 := by
    rw [show s / sq2 - 1 / sq2 = (s - 1) / sq2 by ring, abs_div, abs_of_pos hsq2_pos, div_le_iff₀ hsq2_pos]
    calc |s - 1| ≤ δ / 20 := hs_d
      _ = (δ / 20) * 1 := (mul_one _).symm
      _ ≤ (δ / 20) * sq2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd1_n : ‖(h : ℂ)⁻¹ * d₁‖ ≤ 2 := by
    have := norm_add_le ((h : ℂ)⁻¹ * d₁ - Y₀) Y₀; rw [sub_add_cancel] at this; linarith
  have hd2_n : ‖(h : ℂ)⁻¹ * d₂‖ ≤ 4 := by
    have := norm_add_le ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3) (Complex.sin (3 * q₀) / 3)
    rw [sub_add_cancel] at this; linarith
  have htri4 : ∀ u₁ u₂ u₃ u₄ : ℂ, ‖u₁ + u₂ + u₃ + u₄‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ := fun u₁ u₂ u₃ u₄ => by
    have := norm_add_le (u₁ + u₂ + u₃) u₄; have := norm_add_le (u₁ + u₂) u₃; have := norm_add_le u₁ u₂; linarith
  refine ⟨?_, ?_⟩
  · rw [hlim_eq1]
    have hrew : (saddlePert K z).1 - ((Y₀ + Complex.sin (3 * q₀) / 3) / (sq2 : ℂ) - z.1) =
        (((1 / (s * sq2) - 1 / sq2 : ℝ) : ℂ) * ((h : ℂ)⁻¹ * d₁) +
         ((s / sq2 - 1 / sq2 : ℝ) : ℂ) * ((h : ℂ)⁻¹ * d₂) +
         ((1 / sq2 : ℝ) : ℂ) * (((h : ℂ)⁻¹ * d₁ - Y₀) + ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3))) +
        (-((Real.exp h - 1 - h) / h : ℝ) : ℂ) * z.1 := by
      have hp1 : (saddlePert K z).1 = (h : ℂ)⁻¹ * ((saddleConjugated K z).1 - Complex.exp (h : ℂ) * z.1) := rfl
      have h00 : (eigMatInv K 0 0 : ℂ) = ((1 / (s * sq2) : ℝ) : ℂ) := by rfl
      have h01 : (eigMatInv K 0 1 : ℂ) = ((s / sq2 : ℝ) : ℂ) := by rfl
      rw [hp1, show (saddleConjugated K z).1 - Complex.exp (h : ℂ) * z.1 =
          ((saddleConjugated K z).1 - z.1) - (Complex.exp (h : ℂ) - 1) * z.1 by ring, hc1_eq, h00, h01,
        ← Complex.ofReal_exp]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hh0.ne', Complex.ofReal_ne_zero.mpr hs_pos.ne',
        Complex.ofReal_ne_zero.mpr hsq2_pos.ne']
      ring
    rw [hrew]
    have h1 : ‖((1 / (s * sq2) - 1 / sq2 : ℝ) : ℂ) * ((h : ℂ)⁻¹ * d₁)‖ ≤ δ / 5 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul ha_inv_err hd1_n (norm_nonneg _) (by positivity)).trans (by linarith)
    have h2 : ‖((s / sq2 - 1 / sq2 : ℝ) : ℂ) * ((h : ℂ)⁻¹ * d₂)‖ ≤ δ / 5 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul ha_s_err hd2_n (norm_nonneg _) (by positivity)).trans (by linarith)
    have h3 : ‖((1 / sq2 : ℝ) : ℂ) * (((h : ℂ)⁻¹ * d₁ - Y₀) + ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3))‖ ≤ 7 * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1sq : 1 / sq2 ≤ 1 := by rw [div_le_one hsq2_pos]; linarith
      have hsum : ‖((h : ℂ)⁻¹ * d₁ - Y₀) + ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3)‖ ≤ 7 * δ :=
        (norm_add_le ((h : ℂ)⁻¹ * d₁ - Y₀) ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3)).trans (by linarith)
      exact (mul_le_mul h1sq hsum (norm_nonneg _) (by norm_num)).trans (by linarith)
    have h4 : ‖(-((Real.exp h - 1 - h) / h : ℝ) : ℂ) * z.1‖ ≤ 2 * δ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh0]
      have hdiv : |Real.exp h - 1 - h| / h ≤ 2 * h := by
        rw [div_le_iff₀ hh0]; exact hexp_err.1.trans_eq (by ring)
      exact (mul_le_mul (hdiv.trans (by linarith : 2 * h ≤ 2 * δ)) hz1 (norm_nonneg _) (by positivity)).trans (by linarith)
    exact (htri4 _ _ _ _).trans (by linarith)
  · rw [hlim_eq2]
    have hrew : (saddlePert K z).2 - ((-Y₀ + Complex.sin (3 * q₀) / 3) / (sq2 : ℂ) + z.2) =
        ((-((1 / (s * sq2) - 1 / sq2 : ℝ) : ℂ)) * ((h : ℂ)⁻¹ * d₁) +
         ((s / sq2 - 1 / sq2 : ℝ) : ℂ) * ((h : ℂ)⁻¹ * d₂) +
         ((1 / sq2 : ℝ) : ℂ) * (-((h : ℂ)⁻¹ * d₁ - Y₀) + ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3))) +
        (-((Real.exp (-h) - 1 + h) / h : ℝ) : ℂ) * z.2 := by
      have hp2 : (saddlePert K z).2 = (h : ℂ)⁻¹ * ((saddleConjugated K z).2 - Complex.exp (-(h : ℂ)) * z.2) := rfl
      have h10 : (eigMatInv K 1 0 : ℂ) = ((-1 / (s * sq2) : ℝ) : ℂ) := by rfl
      have h11 : (eigMatInv K 1 1 : ℂ) = ((s / sq2 : ℝ) : ℂ) := by rfl
      rw [hp2, show (saddleConjugated K z).2 - Complex.exp (-(h : ℂ)) * z.2 =
          ((saddleConjugated K z).2 - z.2) - (Complex.exp (-(h : ℂ)) - 1) * z.2 by ring, hc2_eq, h10, h11,
        ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hh0.ne', Complex.ofReal_ne_zero.mpr hs_pos.ne',
        Complex.ofReal_ne_zero.mpr hsq2_pos.ne']
      ring
    rw [hrew]
    have h1 : ‖(-((1 / (s * sq2) - 1 / sq2 : ℝ) : ℂ)) * ((h : ℂ)⁻¹ * d₁)‖ ≤ δ / 5 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul ha_inv_err hd1_n (norm_nonneg _) (by positivity)).trans (by linarith)
    have h2 : ‖((s / sq2 - 1 / sq2 : ℝ) : ℂ) * ((h : ℂ)⁻¹ * d₂)‖ ≤ δ / 5 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul ha_s_err hd2_n (norm_nonneg _) (by positivity)).trans (by linarith)
    have h3 : ‖((1 / sq2 : ℝ) : ℂ) * (-((h : ℂ)⁻¹ * d₁ - Y₀) + ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3))‖ ≤ 7 * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1sq : 1 / sq2 ≤ 1 := by rw [div_le_one hsq2_pos]; linarith
      have hsum : ‖-((h : ℂ)⁻¹ * d₁ - Y₀) + ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3)‖ ≤ 7 * δ := by
        have := norm_add_le (-((h : ℂ)⁻¹ * d₁ - Y₀)) ((h : ℂ)⁻¹ * d₂ - Complex.sin (3 * q₀) / 3)
        rw [norm_neg] at this; linarith
      exact (mul_le_mul h1sq hsum (norm_nonneg _) (by norm_num)).trans (by linarith)
    have h4 : ‖(-((Real.exp (-h) - 1 + h) / h : ℝ) : ℂ) * z.2‖ ≤ 2 * δ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh0]
      have hdiv : |Real.exp (-h) - 1 + h| / h ≤ 2 * h := by
        rw [div_le_iff₀ hh0]; exact hexp_err.2.trans_eq (by ring)
      exact (mul_le_mul (hdiv.trans (by linarith : 2 * h ≤ 2 * δ)) hz2 (norm_nonneg _) (by positivity)).trans (by linarith)
    exact (htri4 _ _ _ _).trans (by linarith)

private lemma saddlePert_unif_conv :
    ∃ K_base : ℝ, 0 < K_base ∧
      ∀ ε : ℝ, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧ K_ε ≤ K_base ∧
        ∀ {K : ℝ}, 0 < K → K ≤ K_ε → ∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5),
          ‖(saddlePert K z).1 - (saddlePertLim z).1‖ ≤ ε ∧
          ‖(saddlePert K z).2 - (saddlePertLim z).2‖ ≤ ε := by
  obtain ⟨K_c, hK_c, _⟩ := saddleConjugated_local_props
  obtain ⟨K_e, C_s, hK_e, _, heig⟩ := saddle_eigenbasis_spec
  obtain ⟨K_3, C_3, hK_3, _, hstep3⟩ := slowStep3_asymp (ρ := 1) (R := 1) (by norm_num) (by norm_num)
  have hratio : Tendsto (fun K : ℝ => 3 * aOfK K / Splitting.R01.hSaddle K) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 := (Splitting.R01.tendsto_hSaddle_div_scale.inv₀ one_ne_zero)
    rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K _
    rw [inv_div]; rfl
  refine ⟨min K_c (min K_e K_3), by positivity, ?_⟩
  intro ε hε
  let δ : ℝ := min (ε / 100) (1 / 10)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ10 : δ ≤ 1 / 10 := min_le_right _ _
  have hδ_ε : 100 * δ ≤ ε := by
    have : δ ≤ ε / 100 := min_le_left _ _
    linarith
  obtain ⟨K_r, hKr_pos, hKr⟩ := Metric.mem_nhdsWithin_iff.mp (hratio.eventually (Metric.ball_mem_nhds 1 hδ))
  obtain ⟨K_h, hKh_pos, hKh⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds hδ))
  let K_ε : ℝ := min (min (min K_c K_e) K_3)
    (min (min (K_r / 2) (K_h / 2)) (δ / (20 * (C_s + C_3 + 10))))
  have hKε_pos : 0 < K_ε := by dsimp [K_ε]; positivity
  refine ⟨K_ε, hKε_pos, by
    have h1 : K_ε ≤ min (min K_c K_e) K_3 := min_le_left _ _
    exact le_min (h1.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (le_min (h1.trans ((min_le_left _ _).trans (min_le_right _ _))) (h1.trans (min_le_right _ _))), ?_⟩
  intro K hK0 hKK z hz
  have hKKe : K ≤ K_e := hKK.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hKK3 : K ≤ K_3 := hKK.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hK_lt_Kr : K < K_r := by
    have : K ≤ K_r / 2 := hKK.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    linarith
  have hK_lt_Kh : K < K_h := by
    have : K ≤ K_h / 2 := hKK.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith
  have hK_sm : K ≤ δ / (20 * (C_s + C_3 + 10)) := hKK.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hh0, hh1, hs_pos, hs_err, _⟩ := heig hK0 hKKe
  have hh_lt : Splitting.R01.hSaddle K < δ :=
    hKh ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt_Kh, hK0⟩
  have hrat_err : |3 * aOfK K / Splitting.R01.hSaddle K - 1| < δ := by
    have := hKr ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt_Kr, hK0⟩
    simpa [Real.dist_eq] using this
  have hCsK : C_s * K ≤ δ / 20 := by
    have := (le_div_iff₀ (by positivity : 0 < 20 * (C_s + C_3 + 10))).mp hK_sm; nlinarith
  have hC3K : C_3 * K ≤ δ / 20 := by
    have := (le_div_iff₀ (by positivity : 0 < 20 * (C_s + C_3 + 10))).mp hK_sm; nlinarith
  have hs_d : |saddleScale K - 1| ≤ δ / 20 := hs_err.trans hCsK
  have hs1 : 4 / 5 ≤ saddleScale K := by rw [abs_le] at hs_d; linarith
  have hs2 : saddleScale K ≤ 5 / 4 := by rw [abs_le] at hs_d; linarith
  have hz_norm : ‖z‖ < 1 / 5 := by simpa [mem_ball, dist_zero_right] using hz
  have hq_norm : ‖(eigLin K z).1‖ ≤ 2 / 5 := ((le_max_left _ _).trans (eigLin_norm_le hs1 hs2 z).1).trans (by linarith)
  have hY_norm : ‖(eigLin K z).2‖ ≤ 2 / 5 := ((le_max_right _ _).trans (eigLin_norm_le hs1 hs2 z).1).trans (by linarith)
  obtain ⟨hr1, hr2⟩ := hstep3 hK0 hKK3 (q := (eigLin K z).1) (Y := (eigLin K z).2)
    ((Complex.abs_im_le_norm _).trans (by linarith)) (by linarith)
  obtain ⟨e1, e2⟩ := saddlePert_pointwise_err hK0 hδ hδ10 hh0 hh1 hh_lt hrat_err hs_pos hs_d hC3K hz hr1 hr2
  exact ⟨e1.trans hδ_ε, e2.trans hδ_ε⟩

/-- Uniform convergence `saddlePert K z → saddlePertLim z` on `ball (0 : ℂ × ℂ) (1 / 5)` as `K → 0⁺`,
with uniform bound `M_P`, order `≥ 2`, and realness. -/
theorem saddlePert_uniform_and_limit :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      (∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        DifferentiableOn ℂ (saddlePert K) (ball (0 : ℂ × ℂ) (1 / 5)) ∧
        (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5), ‖(saddlePert K z).1‖ ≤ 5 ∧ ‖(saddlePert K z).2‖ ≤ 5) ∧
        (saddlePert K (0, 0) = (0, 0)) ∧
        (deriv (fun u => (saddlePert K (u, 0)).1) 0 = 0 ∧ deriv (fun v => (saddlePert K (0, v)).1) 0 = 0) ∧
        (deriv (fun u => (saddlePert K (u, 0)).2) 0 = 0 ∧ deriv (fun v => (saddlePert K (0, v)).2) 0 = 0) ∧
        (∀ x y : ℝ, |x| < 1 / 5 → |y| < 1 / 5 →
          (saddlePert K (x, y)).1.im = 0 ∧ (saddlePert K (x, y)).2.im = 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
        ∀ {K : ℝ}, 0 < K → K ≤ K_ε → ∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5),
          ‖(saddlePert K z).1 - (saddlePertLim z).1‖ ≤ ε ∧
          ‖(saddlePert K z).2 - (saddlePertLim z).2‖ ≤ ε) := by
  obtain ⟨K_c, hK_c, hconj⟩ := saddleConjugated_local_props
  obtain ⟨_, _, hconv⟩ := saddlePert_unif_conv
  obtain ⟨K₁, hK₁_pos, _, hconv1⟩ := hconv 1 zero_lt_one
  refine ⟨min K_c K₁, by positivity, ?_, fun ε hε => by
    obtain ⟨K_ε, hKε, _, h⟩ := hconv ε hε; exact ⟨K_ε, hKε, h⟩⟩
  intro K hK0 hKK₀
  have hKKc : K ≤ K_c := hKK₀.trans (min_le_left _ _)
  have hKK₁ : K ≤ K₁ := hKK₀.trans (min_le_right _ _)
  obtain ⟨hh0, hh1, hdiff_c, _, _, hreal_c, h0_c, hjac_c⟩ := hconj hK0 hKKc
  set h := Splitting.R01.hSaddle K
  have hdiff_p : DifferentiableOn ℂ (saddlePert K) (ball (0 : ℂ × ℂ) (1 / 5)) :=
    (((differentiable_fst.comp_differentiableOn hdiff_c).sub (differentiableOn_fst.const_mul _)).const_mul _).prodMk
      (((differentiable_snd.comp_differentiableOn hdiff_c).sub (differentiableOn_snd.const_mul _)).const_mul _)
  have hbd : ∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5), ‖(saddlePert K z).1‖ ≤ 5 ∧ ‖(saddlePert K z).2‖ ≤ 5 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hconv1 hK0 hKK₁ z hz
    have hlim_bd : ‖(saddlePertLim z).1‖ ≤ 4 := by
      unfold saddlePertLim; dsimp only
      have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := sqrt_two_gt
      have hsq2_pos : 0 < Real.sqrt 2 := by linarith
      have hz_n : ‖z‖ < 1 / 5 := by simpa [mem_ball, dist_zero_right] using hz
      have hw_n : ‖3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq2_pos,
          div_le_one hsq2_pos]
        have hsub := norm_sub_le z.1 z.2
        have hz1 : ‖z.1‖ < 1 / 5 := (le_max_left ‖z.1‖ ‖z.2‖).trans_lt hz_n
        have hz2 : ‖z.2‖ < 1 / 5 := (le_max_right ‖z.1‖ ‖z.2‖).trans_lt hz_n
        linarith
      have hsin_n : ‖Complex.sin (3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ))‖ ≤ 3 := by
        have := (norm_csin_le_exp_abs_im (3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ))).trans
          (Real.exp_le_exp.mpr ((Complex.abs_im_le_norm _).trans hw_n))
        linarith [Real.exp_one_lt_d9]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq2_pos,
        div_le_iff₀ (by positivity)]
      linarith [norm_sub_le (Complex.sin (3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ))) (3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ))]
    have htri1 := norm_add_le ((saddlePert K z).1 - (saddlePertLim z).1) (saddlePertLim z).1
    have htri2 := norm_add_le ((saddlePert K z).2 - (saddlePertLim z).2) (saddlePertLim z).2
    rw [sub_add_cancel] at htri1 htri2
    have hlim_eq : (saddlePertLim z).2 = (saddlePertLim z).1 := rfl
    exact ⟨by linarith, by rw [hlim_eq] at h2 htri2; linarith⟩
  have h0_p : saddlePert K (0, 0) = (0, 0) := by unfold saddlePert; rw [h0_c]; simp
  have hd0 : DifferentiableAt ℂ (saddleConjugated K) ((0 : ℂ), (0 : ℂ)) :=
    hdiff_c.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 5)))
  have hcol10 : HasDerivAt (fun u : ℂ => (saddleConjugated K (u, 0)).1) (Complex.exp (h : ℂ)) 0 ∧
      HasDerivAt (fun u : ℂ => (saddleConjugated K (u, 0)).2) 0 0 := by
    have hgu : HasDerivAt (fun u : ℂ => (u, (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
      (hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
    have hcomp := hd0.hasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (u, (0 : ℂ))) 0 hgu
    have h00 := congrFun (congrFun hjac_c 0) 0; have h10 := congrFun (congrFun hjac_c 1) 0
    simp [jacMat] at h00 h10
    exact ⟨by simpa [Function.comp_def, h00] using (hasFDerivAt_fst (𝕜 := ℂ) (p := saddleConjugated K (0, 0))).comp_hasDerivAt 0 hcomp,
           by simpa [Function.comp_def, h10] using (hasFDerivAt_snd (𝕜 := ℂ) (p := saddleConjugated K (0, 0))).comp_hasDerivAt 0 hcomp⟩
  have hcol01 : HasDerivAt (fun v : ℂ => (saddleConjugated K (0, v)).1) 0 0 ∧
      HasDerivAt (fun v : ℂ => (saddleConjugated K (0, v)).2) (Complex.exp (-(h : ℂ))) 0 := by
    have hgv : HasDerivAt (fun v : ℂ => ((0 : ℂ), v)) ((0 : ℂ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id' (0 : ℂ))
    have hcomp := hd0.hasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((0 : ℂ), v)) 0 hgv
    have h01 := congrFun (congrFun hjac_c 0) 1; have h11 := congrFun (congrFun hjac_c 1) 1
    simp [jacMat] at h01 h11
    exact ⟨by simpa [Function.comp_def, h01] using (hasFDerivAt_fst (𝕜 := ℂ) (p := saddleConjugated K (0, 0))).comp_hasDerivAt 0 hcomp,
           by simpa [Function.comp_def, h11] using (hasFDerivAt_snd (𝕜 := ℂ) (p := saddleConjugated K (0, 0))).comp_hasDerivAt 0 hcomp⟩
  refine ⟨hdiff_p, hbd, h0_p, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have h1 := (hcol10.1.sub (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Complex.exp (h : ℂ)))).const_mul (h : ℂ)⁻¹
    simpa [saddlePert] using h1.deriv
  · have h1 := (hcol01.1.sub (hasDerivAt_const (0 : ℂ) (Complex.exp (h : ℂ) * 0))).const_mul (h : ℂ)⁻¹
    simpa [saddlePert] using h1.deriv
  · have h1 := (hcol10.2.sub (hasDerivAt_const (0 : ℂ) (Complex.exp (-(h : ℂ)) * 0))).const_mul (h : ℂ)⁻¹
    simpa [saddlePert] using h1.deriv
  · have h1 := (hcol01.2.sub (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Complex.exp (-(h : ℂ))))).const_mul (h : ℂ)⁻¹
    simpa [saddlePert] using h1.deriv
  · intro x y hx hy
    obtain ⟨h1, h2⟩ := hreal_c x y hx hy
    unfold saddlePert; dsimp only
    have h1' : (saddleConjugated K ((x : ℂ), (y : ℂ))).1 = ((saddleConjugated K ((x : ℂ), (y : ℂ))).1.re : ℂ) :=
      Complex.ext rfl h1
    have h2' : (saddleConjugated K ((x : ℂ), (y : ℂ))).2 = ((saddleConjugated K ((x : ℂ), (y : ℂ))).2.re : ℂ) :=
      Complex.ext rfl h2
    rw [h1', h2', ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

/-! ## 3. Uniform `K`-independent Moser fixed point for `saddlePert K` -/

/-- Taylor series of the two components of `saddlePert K`. -/
noncomputable def saddlePertS1 (K : ℝ) : ℕ × ℕ → ℂ := taylor2 (fun z => (saddlePert K z).1)
noncomputable def saddlePertS2 (K : ℝ) : ℕ × ℕ → ℂ := taylor2 (fun z => (saddlePert K z).2)

/-- Uniform `K`-independent Moser saddle normal form fixed point (`R02` Sec 3, lines 146–157). -/
theorem exists_saddle_moser_fixedPoint :
    ∃ K₀ r : ℝ, 0 < K₀ ∧ 0 < r ∧ r ≤ 1 / 48 ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        ∃ U₁ U₂ zA : ℕ × ℕ → ℂ,
          HasS2Norm r U₁ ∧ HasS2Norm r U₂ ∧ HasS2Norm r zA ∧
          HasOrderGe 2 U₁ ∧ HasOrderGe 2 U₂ ∧
          IsISeries zA ∧ zA (0, 0) = 0 ∧
          s2Group 1 U₁ = 0 ∧ s2Group (-1) U₂ = 0 ∧
          s2Norm r U₁ + s2Norm r U₂ ≤ r ^ ((3 : ℝ) / 2) ∧
          s2Norm r zA ≤ 1 / 8 ∧
          (U₁, U₂) = moserUpdate h (saddlePertS1 K) (saddlePertS2 K) (U₁, U₂) ∧
          zA = moserZA h (saddlePertS1 K) (U₁, U₂) ∧
          HasS2Norm (1 / 12) (saddlePertS1 K) ∧ HasS2Norm (1 / 12) (saddlePertS2 K) ∧
          s2Norm (1 / 12) (saddlePertS1 K) ≤ 20 ∧
          HasOrderGe 2 (saddlePertS1 K) ∧ HasOrderGe 2 (saddlePertS2 K) ∧
          (∀ {u v : ℂ}, ‖u‖ ≤ 1 / 12 → ‖v‖ ≤ 1 / 12 →
            s2Eval (saddlePertS1 K) u v = (saddlePert K (u, v)).1 ∧
            s2Eval (saddlePertS2 K) u v = (saddlePert K (u, v)).2) ∧
          IsRealS2 (saddlePertS1 K) ∧ IsRealS2 (saddlePertS2 K) := by
  obtain ⟨K_c, hK_c, hconj⟩ := saddleConjugated_local_props
  obtain ⟨K_p, hK_p, hpert, _⟩ := saddlePert_uniform_and_limit
  obtain ⟨r, hr_pos, hr_R4, _, hmoser⟩ := exists_moser_fixedPoint (1 / 12) 20 (by norm_num) (by norm_num)
  refine ⟨min K_c K_p, r, by positivity, hr_pos, by linarith, ?_⟩
  intro K hK0 hKK
  obtain ⟨hh0, hh1, _, _, _, _, _, _⟩ := hconj hK0 (hKK.trans (min_le_left _ _))
  obtain ⟨hdiff_p, hbd_p, h0_p, ⟨hd1u, hd1v⟩, ⟨hd2u, hd2v⟩, hreal_p⟩ := hpert hK0 (hKK.trans (min_le_right _ _))
  have hmem : ∀ u v : ℂ, u ∈ ball (0 : ℂ) (1 / 5) → v ∈ ball (0 : ℂ) (1 / 5) →
      (u, v) ∈ ball (0 : ℂ × ℂ) (1 / 5) := fun u v hu hv => by
    rw [mem_ball, dist_zero_right] at hu hv ⊢; exact max_lt hu hv
  have hdiff1u : ∀ v ∈ ball (0 : ℂ) (1 / 5), DifferentiableOn ℂ (fun u => (saddlePert K (u, v)).1) (ball 0 (1 / 5)) :=
    fun v hv => (differentiable_fst.comp_differentiableOn hdiff_p).comp
      (differentiableOn_id.prodMk (differentiableOn_const v)) (fun u hu => hmem u v hu hv)
  have hdiff1v : ∀ u ∈ ball (0 : ℂ) (1 / 5), DifferentiableOn ℂ (fun v => (saddlePert K (u, v)).1) (ball 0 (1 / 5)) :=
    fun u hu => (differentiable_fst.comp_differentiableOn hdiff_p).comp
      ((differentiableOn_const u).prodMk differentiableOn_id) (fun v hv => hmem u v hu hv)
  have hdiff2u : ∀ v ∈ ball (0 : ℂ) (1 / 5), DifferentiableOn ℂ (fun u => (saddlePert K (u, v)).2) (ball 0 (1 / 5)) :=
    fun v hv => (differentiable_snd.comp_differentiableOn hdiff_p).comp
      (differentiableOn_id.prodMk (differentiableOn_const v)) (fun u hu => hmem u v hu hv)
  have hdiff2v : ∀ u ∈ ball (0 : ℂ) (1 / 5), DifferentiableOn ℂ (fun v => (saddlePert K (u, v)).2) (ball 0 (1 / 5)) :=
    fun u hu => (differentiable_snd.comp_differentiableOn hdiff_p).comp
      ((differentiableOn_const u).prodMk differentiableOn_id) (fun v hv => hmem u v hu hv)
  have ht1 := taylor2_spec (f := fun z => (saddlePert K z).1) (R₀ := 1 / 5) (R₁ := 1 / 6) (R := 1 / 12) (M := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdiff1u hdiff1v
    (fun u hu v hv => (hbd_p (u, v) (hmem u v hu hv)).1)
  have ht2 := taylor2_spec (f := fun z => (saddlePert K z).2) (R₀ := 1 / 5) (R₁ := 1 / 6) (R := 1 / 12) (M := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdiff2u hdiff2v
    (fun u hu v hv => (hbd_p (u, v) (hmem u v hu hv)).2)
  have hord1 : HasOrderGe 2 (saddlePertS1 K) := taylor2_hasOrderGe2 (congrArg Prod.fst h0_p) hd1u hd1v
  have hord2 : HasOrderGe 2 (saddlePertS2 K) := taylor2_hasOrderGe2 (congrArg Prod.snd h0_p) hd2u hd2v
  have hnorm1 : s2Norm (1 / 12) (saddlePertS1 K) ≤ 20 := by
    have h := ht1.2.2.1; norm_num at h; exact h
  have hnorm2 : s2Norm (1 / 12) (saddlePertS2 K) ≤ 20 := by
    have h := ht2.2.2.1; norm_num at h; exact h
  obtain ⟨U₁, U₂, zA, hU1, hU2, hzA, ho1, ho2, hiA, hA0, hg1, hg2, hsum, hleA, hfix, hzA_eq⟩ :=
    hmoser hh0 hh1 ht1.2.1 ht2.2.1 hord1 hord2 hnorm1 hnorm2
  have hr1 : IsRealS2 (saddlePertS1 K) :=
    taylor2_isReal (by norm_num) (by norm_num) hdiff1u hdiff1v
      (fun u hu v hv => (hbd_p (u, v) (hmem u v hu hv)).1) (fun x y hx hy => (hreal_p x y hx hy).1)
  have hr2 : IsRealS2 (saddlePertS2 K) :=
    taylor2_isReal (by norm_num) (by norm_num) hdiff2u hdiff2v
      (fun u hu v hv => (hbd_p (u, v) (hmem u v hu hv)).2) (fun x y hx hy => (hreal_p x y hx hy).2)
  exact ⟨U₁, U₂, zA, hU1, hU2, hzA, ho1, ho2, hiA, hA0, hg1, hg2, hsum, hleA, hfix, hzA_eq,
    ht1.2.1, ht2.2.1, hnorm1, hord1, hord2,
    fun hu hv => ⟨ht1.2.2.2 hu hv, ht2.2.2.2 hu hv⟩, hr1, hr2⟩

end SmallParameterStandardMap.ReturnGeom.R02
