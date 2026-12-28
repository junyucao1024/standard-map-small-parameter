module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c2c1_RevHelpers
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# `R02` Stage 2c2c2c2: Exact Swap-Reversible Canonical Saddle Chart (`Φ_sym`)

Completes Step B of `R02` Sec 3 (line 158):
1. `rev_extract_B1`: from `Rtilde` preserving `I = u v` (`rev_involution_preserves_I`),
   applies `sigmaCan_invariant_is_fn_of_I` to `Q1 z = z.1 * (Rtilde z).1`, shifts out the
   zero constant term to build holomorphic `B₁(I') = (G (ηInv I'))⁻¹ * iSeries1D cQ1 (ηInv I')`,
   and proves `(Rtilde (u, v)).1 = v * B₁ (u * v)`, `B₁ 0 = 1`, `‖B₁ I' - 1‖ ≤ 1 / 2`, and
   realness of `B₁` on `ℝ`.
2. `moser_canonical_sym_chart`: sets `s(I) = exp ((1 / 2) * log (B₁ I))`,
   `S(u, v) = (s(uv) u, s(uv)⁻¹ v)`, and `Φ_sym = Φ_can ∘ S`, achieving exact swap-reversibility
   `Φ_sym (Prod.swap z) = Prod.swap (Φ_sym z)`, `det (jacMat Φ_sym z) = 1`, and
   `F (Φ_sym z) = Φ_sym (sigmaCan h A_can z)` on a uniform `r`-only ball.
3. `exists_saddle_canonical_sym_chart`: packages everything uniformly for all `0 < K ≤ K₀`
   with `F = saddleConjugated K`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Extraction of the real-analytic multiplier `B₁(I)` with `R̃₁(u, v) = v B₁(u v)` -/

lemma rev_extract_B1 {r h Rη ρCan ρInv : ℝ}
    (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hρCan_pos : 0 < ρCan) (hρInv_pos : 0 < ρInv)
    (hρCan_le_r4 : ρCan ≤ r / 4) (hρCan_le_Rη : ρCan ≤ Rη / 8)
    (hρCan_lt1 : ρCan < 1) (hρInv_le : ρInv ≤ ρCan / 8) (hRη_le_sq : Rη / 2 ≤ r ^ 2)
    {zA : ℕ × ℕ → ℂ} (hzA : HasS2Norm r zA) (hiA : IsISeries zA)
    (hA0 : zA (0, 0) = 0) (hleA : s2Norm r zA ≤ 1 / 8)
    {G ηInv A_can : ℂ → ℂ} {T TInv Rtilde : ℂ × ℂ → ℂ × ℂ}
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) Rη))
    (hG_sub : ∀ I ∈ ball (0 : ℂ) Rη, ‖G I - 1‖ ≤ 1 / 2 ∧ G I ≠ 0)
    (hG_real : ∀ x : ℝ, |x| < Rη → (G (x : ℂ)).im = 0)
    (hηInv_spec : ∀ I' ∈ closedBall (0 : ℂ) (Rη / 4),
      ηInv I' ∈ closedBall (0 : ℂ) (Rη / 2) ∧ ‖ηInv I'‖ ≤ 2 * ‖I'‖ ∧ I' = ηInv I' * G (ηInv I'))
    (hηInv_diff : DifferentiableOn ℂ ηInv (ball (0 : ℂ) (Rη / 4)))
    (hηInv0 : ηInv 0 = 0)
    (hηInv_real : ∀ x : ℝ, |x| ≤ Rη / 4 → (ηInv (x : ℂ)).im = 0)
    (hT_eq : ∀ z : ℂ × ℂ, T z = (z.1, z.2 * G (z.1 * z.2)))
    (hTInv_eq : ∀ z : ℂ × ℂ, TInv z = (z.1, z.2 * (G (ηInv (z.1 * z.2)))⁻¹))
    (hAcan_eq : ∀ I' : ℂ, A_can I' = moserA zA (ηInv I'))
    (hTInv_props : ∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
      T (TInv z) = z ∧ (TInv z).1 * (TInv z).2 = ηInv (z.1 * z.2))
    (hT_conj : ∀ z ∈ ball (0 : ℂ × ℂ) (ρCan / 4),
      T (moserSigma h zA z) = sigmaCan h A_can (T z))
    (hR_diff : DifferentiableOn ℂ Rtilde (ball (0 : ℂ × ℂ) (ρInv / 8)))
    (hR_jac0 : jacMat Rtilde 0 = !![0, 1; 1, 0])
    (hR_norm : ∀ z ∈ ball (0 : ℂ × ℂ) (ρInv / 8), ‖Rtilde z‖ ≤ 3 * ‖z‖)
    (hR_conj : ∀ z ∈ ball (0 : ℂ × ℂ) (ρInv / 8 / 16),
      sigmaCan h A_can (Rtilde (sigmaCan h A_can z)) = Rtilde z)
    (hIR_eq : ∀ z ∈ ball (0 : ℂ × ℂ) (ρInv / 8 / 256), (Rtilde z).1 * (Rtilde z).2 = z.1 * z.2)
    (hR_real : ∀ x y : ℝ, |x| < ρInv / 8 → |y| < ρInv / 8 →
      (Rtilde (x, y)).1.im = 0 ∧ (Rtilde (x, y)).2.im = 0) :
    let ρQ : ℝ := ρInv / 65536
    let Rs : ℝ := ρQ ^ 2 / 3072
    ∃ B1 : ℂ → ℂ,
      DifferentiableOn ℂ B1 (ball (0 : ℂ) Rs) ∧
      B1 0 = 1 ∧
      (∀ I' ∈ ball (0 : ℂ) Rs, ‖B1 I' - 1‖ ≤ 1 / 2) ∧
      (∀ u v : ℂ, ‖u‖ < ρQ / 2 → ‖v‖ < ρQ / 2 → (Rtilde (u, v)).1 = v * B1 (u * v)) ∧
      (∀ x : ℝ, |x| < Rs → (B1 (x : ℂ)).im = 0) := by
  set ρR : ℝ := ρInv / 8
  set ρQ : ℝ := ρInv / 65536
  set Rs : ℝ := ρQ ^ 2 / 3072
  have hρR_pos : 0 < ρR := by dsimp [ρR]; positivity
  have hρQ_pos : 0 < ρQ := by dsimp [ρQ]; positivity
  have hRs_pos : 0 < Rs := by dsimp [Rs]; positivity
  have hρQ_eq : ρQ = ρR / 512 / 16 := by dsimp [ρQ, ρR]; ring
  have hlam_can : ∀ I ∈ ball (0 : ℂ) (Rη / 4),
      ‖Complex.exp ((h : ℂ) * A_can I)‖ ≤ 2 ∧ ‖(Complex.exp ((h : ℂ) * A_can I))⁻¹‖ ≤ 1 := fun I hI => by
    rw [hAcan_eq]
    exact moser_lam_bounds hh0 hh1 hr hzA hiA hleA
      ((mem_closedBall_zero_iff.mp (hηInv_spec I (ball_subset_closedBall hI)).1).trans hRη_le_sq)
  let Q1 : ℂ × ℂ → ℂ := fun z => z.1 * (Rtilde z).1
  have hQ1_diff : DifferentiableOn ℂ Q1 (ball (0 : ℂ × ℂ) (ρR / 512)) :=
    (differentiableOn_fst.mul (differentiable_fst.comp_differentiableOn hR_diff)).mono (ball_subset_ball (by linarith))
  have hQ1_bd : ∀ z ∈ ball (0 : ℂ × ℂ) (ρR / 512), ‖Q1 z‖ ≤ 1 := fun z hz => by
    dsimp only [Q1]; rw [norm_mul]
    have h1 := hR_norm z (ball_subset_ball (by linarith) hz); have h2 := mem_ball_zero_iff.mp hz
    have h3 : ‖z.1‖ ≤ 1 := ((le_max_left _ _).trans_lt h2).le.trans (by dsimp [ρR]; linarith)
    have h4 : ‖(Rtilde z).1‖ ≤ 1 := (le_max_left _ _).trans (show ‖Rtilde z‖ ≤ 1 by dsimp [ρR] at h2 ⊢; linarith)
    exact (mul_le_mul h3 h4 (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hQ1_inv : ∀ z ∈ ball (0 : ℂ × ℂ) (ρR / 512 / 2), Q1 (sigmaCan h A_can z) = Q1 z := by
    intro ⟨u, v⟩ hz
    have hsig_m : sigmaCan h A_can (u, v) ∈ ball (0 : ℂ × ℂ) (ρR / 256) := by
      have huv_b : u * v ∈ ball (0 : ℂ) (Rη / 4) := by
        rw [mem_ball_zero_iff, norm_mul]; have h1 := mem_ball_zero_iff.mp hz
        calc _ < (ρR / 512 / 2) * (ρR / 512 / 2) := mul_lt_mul'' ((le_max_left _ _).trans_lt h1)
              ((le_max_right _ _).trans_lt h1) (norm_nonneg _) (norm_nonneg _)
          _ ≤ ρCan * 1 := by dsimp [ρR]; nlinarith
          _ < Rη / 4 := by linarith
      have hlam := hlam_can _ huv_b; have h1 := mem_ball_zero_iff.mp hz
      rw [mem_ball_zero_iff, sigmaCan, Prod.norm_def, norm_mul, norm_mul, Complex.exp_neg]
      exact max_lt (by linarith [mul_le_mul hlam.1 ((le_max_left _ _).trans_lt h1).le (norm_nonneg _) (by norm_num)])
        (by linarith [mul_le_mul hlam.2 ((le_max_right _ _).trans_lt h1).le (norm_nonneg _) zero_le_one])
    have hprod_Rsig : (Rtilde (sigmaCan h A_can (u, v))).1 * (Rtilde (sigmaCan h A_can (u, v))).2 = u * v := by
      rw [hIR_eq _ hsig_m, sigmaCan_prod_eq]
    have hconj1 : Complex.exp ((h : ℂ) * A_can ((Rtilde (sigmaCan h A_can (u, v))).1 *
        (Rtilde (sigmaCan h A_can (u, v))).2)) * (Rtilde (sigmaCan h A_can (u, v))).1 = (Rtilde (u, v)).1 :=
      congrArg Prod.fst (hR_conj (u, v) (ball_subset_ball (by linarith) hz))
    rw [hprod_Rsig] at hconj1
    dsimp only [Q1, sigmaCan]
    calc Complex.exp ((h : ℂ) * A_can (u * v)) * u * (Rtilde (sigmaCan h A_can (u, v))).1
        = u * (Complex.exp ((h : ℂ) * A_can (u * v)) * (Rtilde (sigmaCan h A_can (u, v))).1) := by ring
      _ = u * (Rtilde (u, v)).1 := by rw [hconj1]
  obtain ⟨cQ, hcQ, hiQ, hcQ_eval, hcQ_real_imp⟩ := sigmaCan_invariant_is_fn_of_I hh0 hh1
    (ρ := ρR / 512) (M := 1) (by positivity) (by dsimp [ρR]; linarith) hρCan_le_r4 hρCan_le_Rη
    hρCan_lt1 zero_le_one hzA hiA hA0 hleA hG_diff hG_sub hT_eq hTInv_eq hηInv_spec
    hTInv_props hT_conj hQ1_diff hQ1_bd hQ1_inv
  have hrQ : IsRealS2 cQ := hcQ_real_imp ⟨hG_real, fun x y hx hy => by
    dsimp only [Q1]; simp [Complex.mul_im, (hR_real x y (by linarith) (by linarith)).1]⟩
  have hcQ0 : cQ (0, 0) = 0 := by
    have h0 := hcQ_eval 0 (Metric.mem_ball_self (by positivity))
    simp only [Q1, Prod.fst_zero, Prod.snd_zero, zero_mul, hηInv0] at h0
    have hi0 : iSeries1D cQ 0 = cQ (0, 0) := by
      unfold iSeries1D; rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]; simp
    rw [hi0] at h0; exact h0.symm
  let cQ1 : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then cQ (p.1 + 1, p.1 + 1) else 0
  have hiQ1 : IsISeries cQ1 := fun p hne => by dsimp [cQ1]; simp [hne]
  have hcQ1 : HasS2Norm (ρR / 512 / 8) cQ1 := by
    set rQ : ℝ := ρR / 512 / 8; have hrQ_pos : 0 < rQ := by dsimp [rQ]; positivity
    have hsum_k : Summable (fun k : ℕ => ‖cQ (k + 1, k + 1)‖ * rQ ^ ((k + 1) + (k + 1))) :=
      hcQ.comp_injective (fun a b (h : (a + 1, a + 1) = (b + 1, b + 1)) => by have := (Prod.mk.inj h).1; omega)
    let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 = p.2}
    let e : ℕ ≃ S :=
      { toFun := fun k => ⟨(k, k), rfl⟩, invFun := fun x => x.1.1, left_inv := fun _ => rfl,
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext rfl hab) }
    have hind : (fun p : ℕ × ℕ => ‖cQ1 p‖ * rQ ^ (p.1 + p.2)) =
        S.indicator (fun p : ℕ × ℕ => ‖cQ1 p‖ * rQ ^ (p.1 + p.2)) := by
      funext p; by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; simp only [S, Set.mem_ofPred_eq] at hp; dsimp [cQ1]; simp [hp]
    rw [HasS2Norm, hind, ← summable_subtype_iff_indicator, ← e.summable_iff]
    refine Summable.of_nonneg_of_le (fun k => by change 0 ≤ ‖cQ1 (k, k)‖ * rQ ^ (k + k); positivity)
      (fun k => ?_) (hsum_k.mul_left (rQ ^ 2)⁻¹)
    change ‖cQ1 (k, k)‖ * rQ ^ (k + k) ≤ (rQ ^ 2)⁻¹ * (‖cQ (k + 1, k + 1)‖ * rQ ^ (k + 1 + (k + 1)))
    dsimp only [cQ1]; simp only [↓reduceIte]
    exact le_of_eq (by
      have h1 : rQ ^ (k + 1 + (k + 1)) = rQ ^ (k + k) * rQ ^ 2 := by
        rw [show k + 1 + (k + 1) = (k + k) + 2 by omega, pow_add]
      rw [h1, mul_comm (rQ ^ 2)⁻¹, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hrQ_pos.ne'), mul_one])
  have hrQ1 : IsRealS2 cQ1 := fun p => by dsimp [cQ1]; split_ifs <;> [exact hrQ _; simp]
  have hcQ_factor : ∀ I ∈ ball (0 : ℂ) ((ρR / 512 / 8) ^ 2), iSeries1D cQ I = I * iSeries1D cQ1 I := by
    intro I hI; have hI_lt : ‖I‖ < (ρR / 512 / 8) ^ 2 := mem_ball_zero_iff.mp hI
    have hsum_k : Summable (fun k : ℕ => cQ (k, k) * I ^ k) := by
      have hs := hcQ.comp_injective (fun a b (h : (a, a) = (b, b)) => (Prod.mk.inj h).1)
      refine Summable.of_norm_bounded hs fun k => ?_
      change ‖cQ (k, k) * I ^ k‖ ≤ ‖cQ (k, k)‖ * (ρR / 512 / 8) ^ (k + k)
      have hk2 : (ρR / 512 / 8) ^ (k + k) = ((ρR / 512 / 8) ^ 2) ^ k := by rw [← pow_mul, two_mul]
      rw [norm_mul, norm_pow, hk2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hI_lt.le k) (norm_nonneg _)
    unfold iSeries1D; rw [hsum_k.tsum_eq_zero_add, hcQ0, zero_mul, zero_add, ← tsum_mul_left]
    congr 1; funext k; dsimp only [cQ1]; simp only [↓reduceIte, pow_succ']; ring
  let B1 : ℂ → ℂ := fun I' => (G (ηInv I'))⁻¹ * iSeries1D cQ1 (ηInv I')
  have hB1_diff : DifferentiableOn ℂ B1 (ball (0 : ℂ) (ρQ ^ 2 / 4)) := by
    have hball_le : ρQ ^ 2 / 4 ≤ Rη / 4 := by dsimp [ρQ, ρR]; nlinarith
    have hη_maps1 : ∀ I' ∈ ball (0 : ℂ) (ρQ ^ 2 / 4), ηInv I' ∈ ball (0 : ℂ) Rη := fun I' hI' =>
      closedBall_subset_ball (by linarith) (hηInv_spec I' (ball_subset_closedBall (ball_subset_ball hball_le hI'))).1
    have hη_maps2 : ∀ I' ∈ ball (0 : ℂ) (ρQ ^ 2 / 4), ηInv I' ∈ ball (0 : ℂ) ((ρR / 512 / 8) ^ 2) := fun I' hI' => by
      have h1 := (hηInv_spec I' (ball_subset_closedBall (ball_subset_ball hball_le hI'))).2.1
      have h2 := mem_ball_zero_iff.mp hI'; rw [mem_ball_zero_iff]; rw [hρQ_eq] at h2; nlinarith
    exact ((hG_diff.comp (hηInv_diff.mono (ball_subset_ball hball_le)) hη_maps1).inv
        (fun I' hI' => (hG_sub _ (hη_maps1 I' hI')).2)).mul
      ((iSeries1D_spec (by positivity : 0 < ρR / 512 / 8) hcQ1 hiQ1).1.comp
        (hηInv_diff.mono (ball_subset_ball hball_le)) hη_maps2)
  have hR1_eq : ∀ u v : ℂ, ‖u‖ < ρQ / 2 → ‖v‖ < ρQ / 2 → (Rtilde (u, v)).1 = v * B1 (u * v) := by
    have hnonzero : ∀ u v : ℂ, u ≠ 0 → ‖u‖ < ρQ / 2 → ‖v‖ < ρQ / 2 → (Rtilde (u, v)).1 = v * B1 (u * v) := by
      intro u v hu0 hu hv
      have huv_m : (u, v) ∈ ball (0 : ℂ × ℂ) (ρR / 512 / 16) := by
        rw [mem_ball_zero_iff, Prod.norm_def, ← hρQ_eq]; exact max_lt (by linarith) (by linarith)
      have hev := hcQ_eval (u, v) huv_m; dsimp only [Q1] at hev
      have huv_c4 : u * v ∈ closedBall (0 : ℂ) (Rη / 4) := by
        rw [mem_closedBall_zero_iff, norm_mul]
        calc _ ≤ (ρQ / 2) * (ρQ / 2) := mul_le_mul hu.le hv.le (norm_nonneg _) (by positivity)
          _ ≤ ρCan * 1 := by dsimp [ρQ, ρR]; nlinarith
          _ ≤ Rη / 4 := by linarith
      have hηu_b2 : ηInv (u * v) ∈ ball (0 : ℂ) ((ρR / 512 / 8) ^ 2) := by
        have h1 := (hηInv_spec _ huv_c4).2.1; rw [mem_ball_zero_iff]; rw [norm_mul] at h1
        have h2 : ‖u‖ * ‖v‖ ≤ (ρQ / 2) ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg v]
        rw [hρQ_eq] at h2; nlinarith
      rw [hcQ_factor _ hηu_b2] at hev
      have hηu_b : ηInv (u * v) ∈ ball (0 : ℂ) Rη := closedBall_subset_ball (by linarith) (hηInv_spec _ huv_c4).1
      have hη_div : ηInv (u * v) = u * v * (G (ηInv (u * v)))⁻¹ := by
        have hηeq : u * v = ηInv (u * v) * G (ηInv (u * v)) := (hηInv_spec _ huv_c4).2.2
        calc ηInv (u * v) = ηInv (u * v) * G (ηInv (u * v)) * (G (ηInv (u * v)))⁻¹ :=
              (mul_inv_cancel_right₀ (hG_sub _ hηu_b).2 (ηInv (u * v))).symm
          _ = u * v * (G (ηInv (u * v)))⁻¹ := by rw [← hηeq]
      have hfac : u * (Rtilde (u, v)).1 = u * (v * B1 (u * v)) := by
        calc u * (Rtilde (u, v)).1 = ηInv (u * v) * iSeries1D cQ1 (ηInv (u * v)) := hev
          _ = (u * v * (G (ηInv (u * v)))⁻¹) * iSeries1D cQ1 (ηInv (u * v)) :=
              congrArg (· * iSeries1D cQ1 (ηInv (u * v))) hη_div
          _ = u * (v * B1 (u * v)) := by dsimp only [B1]; ring
      exact mul_left_cancel₀ hu0 hfac
    intro u v hu hv
    by_cases hu0 : u = 0
    · subst hu0
      have hc1 : ContinuousAt (fun w : ℂ => (Rtilde (w, v)).1) 0 := by
        have hpair : ContinuousAt (fun w : ℂ => (w, v)) 0 := continuous_id.continuousAt.prodMk continuousAt_const
        have hmem0v : ((0 : ℂ), v) ∈ ball (0 : ℂ × ℂ) ρR := by
          rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]
          exact max_lt hρR_pos (by dsimp [ρQ, ρR] at hv ⊢; linarith)
        have hR1_at : ContinuousAt (fun z : ℂ × ℂ => (Rtilde z).1) ((0 : ℂ), v) :=
          ((differentiable_fst.comp_differentiableOn hR_diff).differentiableAt (isOpen_ball.mem_nhds hmem0v)).continuousAt
        exact ContinuousAt.comp (g := fun z : ℂ × ℂ => (Rtilde z).1) (f := fun w : ℂ => (w, v)) hR1_at hpair
      have hc2 : ContinuousAt (fun w : ℂ => v * B1 (w * v)) 0 := by
        have hmul0 : ContinuousAt (fun w : ℂ => w * v) 0 := continuous_id.continuousAt.mul continuousAt_const
        have hB_at : ContinuousAt B1 ((0 : ℂ) * v) := by
          rw [zero_mul]
          exact (hB1_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).continuousAt
        exact continuousAt_const.mul (ContinuousAt.comp (g := B1) (f := fun w : ℂ => w * v) hB_at hmul0)
      have hev : (fun w : ℂ => (Rtilde (w, v)).1) =ᶠ[𝓝[≠] (0 : ℂ)] (fun w : ℂ => v * B1 (w * v)) := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ρQ / 2)),
          self_mem_nhdsWithin] with w hw hw0
        exact hnonzero w v hw0 (mem_ball_zero_iff.mp hw) hv
      exact tendsto_nhds_unique ((hc1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
        (hc2.tendsto.mono_left nhdsWithin_le_nhds)
    · exact hnonzero u v hu0 hu hv
  have hB1_0 : B1 0 = 1 := by
    have hR_at := (hR_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρR_pos))).hasFDerivAt
    have hd1 : HasDerivAt (fun v : ℂ => (Rtilde (0, v)).1) (fderiv ℂ Rtilde 0 (0, 1)).1 0 := by
      have hpair : HasFDerivAt (fun v : ℂ => ((0 : ℂ), v))
          (ContinuousLinearMap.toSpanSingleton ℂ ((0 : ℂ), (1 : ℂ))) 0 :=
        ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id' (0 : ℂ))).hasFDerivAt
      have hR0' : HasFDerivAt Rtilde (fderiv ℂ Rtilde 0) ((0 : ℂ), (0 : ℂ)) := by
        rw [← Prod.zero_eq_mk]; exact hR_at
      have hc := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ((0 : ℂ), (0 : ℂ)) hR0').comp (0 : ℂ) hpair
      exact hc.hasDerivAt.congr_deriv (by simp [ContinuousLinearMap.comp_apply])
    have h01 : (fderiv ℂ Rtilde 0 (0, 1)).1 = 1 := by simpa [jacMat] using congrFun (congrFun hR_jac0 0) 1
    rw [h01] at hd1
    have hd2 : HasDerivAt (fun v : ℂ => v * B1 0) (B1 0) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).mul_const (B1 0)).congr_deriv (one_mul _)
    have hev : (fun v : ℂ => (Rtilde (0, v)).1) =ᶠ[𝓝 (0 : ℂ)] (fun v : ℂ => v * B1 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ρQ / 2)] with v hv
      simpa [zero_mul] using hR1_eq 0 v (by simp; positivity) (mem_ball_zero_iff.mp hv)
    exact (hd1.unique (hd2.congr_of_eventuallyEq hev)).symm
  have hB1_bd3 : ∀ I' ∈ ball (0 : ℂ) (ρQ ^ 2 / 16), ‖B1 I'‖ ≤ 3 := by
    intro I' hI'; have hI'_lt := mem_ball_zero_iff.mp hI'
    set v₀ : ℝ := ρQ / 4; have hv₀_pos : 0 < v₀ := by dsimp [v₀]; positivity
    let u : ℂ := I' / (v₀ : ℂ); let v : ℂ := (v₀ : ℂ)
    have hu_lt : ‖u‖ < ρQ / 2 := by
      dsimp [u, v₀]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_lt_iff₀ (by positivity)]; nlinarith
    have hv_lt : ‖v‖ < ρQ / 2 := by dsimp [v, v₀]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    have huv_eq : u * v = I' := div_mul_cancel₀ I' (Complex.ofReal_ne_zero.mpr hv₀_pos.ne')
    have h1 := hR1_eq u v hu_lt hv_lt; rw [huv_eq] at h1
    have hnorm := congrArg norm h1; rw [norm_mul] at hnorm
    have hRbd := hR_norm (u, v) (by rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt (by dsimp [ρQ, ρR] at hu_lt ⊢; linarith) (by dsimp [ρQ, ρR] at hv_lt ⊢; linarith))
    have huv_norm : ‖(u, v)‖ ≤ v₀ := by
      rw [Prod.norm_def]; refine max_le ?_ (by dsimp [v]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀_pos])
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀_pos, div_le_iff₀ hv₀_pos]
      dsimp [v₀]; nlinarith
    have hv_norm : ‖v‖ = v₀ := by dsimp [v]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀_pos]
    rw [hv_norm] at hnorm
    have hle : v₀ * ‖B1 I'‖ ≤ 3 * v₀ := by rw [← hnorm]; exact (le_max_left _ _).trans (hRbd.trans (by linarith))
    nlinarith
  have hB1_sub : ∀ I' ∈ ball (0 : ℂ) Rs, ‖B1 I' - 1‖ ≤ 1 / 2 := by
    have h1 := holo_sub_one_le_half (R := ρQ ^ 2 / 16) (M := 3) (by positivity) (by norm_num)
      (hB1_diff.mono (ball_subset_ball (by nlinarith))) hB1_0 hB1_bd3
    have hRs_le : Rs ≤ ρQ ^ 2 / 16 / (64 * 3) := by dsimp [Rs]; nlinarith
    exact fun I' hI' => h1 I' (ball_subset_ball hRs_le hI')
  refine ⟨B1, hB1_diff.mono (ball_subset_ball (by nlinarith)), hB1_0, hB1_sub, hR1_eq, ?_⟩
  intro x hx
  have hx_le : |x| ≤ Rη / 4 := by dsimp [Rs, ρQ, ρR] at hx ⊢; nlinarith
  have hη_eq : ηInv (x : ℂ) = ((ηInv (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hηInv_real x hx_le])
  have hη_abs_Rη : |(ηInv (x : ℂ)).re| < Rη := by
    have h1 := Complex.abs_re_le_norm (ηInv (x : ℂ))
    have h2 := mem_closedBall_zero_iff.mp (hηInv_spec (x : ℂ) (by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx_le)).1
    linarith
  have hη_abs_rQ : |(ηInv (x : ℂ)).re| ≤ (ρR / 512 / 8) ^ 2 := by
    have h1 := Complex.abs_re_le_norm (ηInv (x : ℂ))
    have h2 := (hηInv_spec (x : ℂ) (by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx_le)).2.1
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 : |x| < Rs := hx
    dsimp only [Rs] at h3; rw [hρQ_eq] at h3; nlinarith
  have hG_im : (G (ηInv (x : ℂ))).im = 0 := by rw [hη_eq]; exact hG_real _ hη_abs_Rη
  have hQ1_im : (iSeries1D cQ1 (ηInv (x : ℂ))).im = 0 := by
    rw [hη_eq]; exact (iSeries1D_spec (by positivity : 0 < ρR / 512 / 8) hcQ1 hiQ1).2.2.2 hrQ1 _ hη_abs_rQ
  dsimp only [B1]
  set gRe : ℝ := (G (ηInv (x : ℂ))).re
  have hG_eq : G (ηInv (x : ℂ)) = (gRe : ℂ) := Complex.ext rfl (by simp [gRe, hG_im])
  rw [hG_eq, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, hQ1_im, mul_zero, zero_mul, add_zero]

/-! ## 2. Exact swap-reversible canonical saddle chart (`Φ_sym`) -/

/-- Step B of `R02` Sec 3 (line 158): constructs the area-preserving, swap-reversible,
real-analytic chart `Φ_sym` and `A_can` on a uniform `r`-only ball. -/
theorem moser_canonical_sym_chart {r h : ℝ} (hr : 0 < r) (hr48 : r ≤ 1 / 48)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {F : ℂ × ℂ → ℂ × ℂ} {U₁ U₂ zA cJ : ℕ × ℕ → ℂ}
    (hU1 : HasS2Norm r U₁) (hU2 : HasS2Norm r U₂) (hzA : HasS2Norm r zA) (hcJ : HasS2Norm (r / 2) cJ)
    (hoU1 : HasOrderGe 2 U₁) (hoU2 : HasOrderGe 2 U₂)
    (hiA : IsISeries zA) (hA0 : zA (0, 0) = 0)
    (hiJ : IsISeries cJ) (hcJ0 : cJ (0, 0) = 1)
    (hrU1 : IsRealS2 U₁) (hrU2 : IsRealS2 U₂) (hrzA : IsRealS2 zA) (hrcJ : IsRealS2 cJ)
    (hsum : s2Norm r U₁ + s2Norm r U₂ ≤ r ^ ((3 : ℝ) / 2))
    (hleA : s2Norm r zA ≤ 1 / 8)
    (hconj : ∀ z ∈ ball (0 : ℂ × ℂ) (min (r / 4) (r ^ 2 / 80)),
      ‖(moserPhi U₁ U₂ z).1‖ ≤ 1 / 12 ∧ ‖(moserPhi U₁ U₂ z).2‖ ≤ 1 / 12 ∧
      F (moserPhi U₁ U₂ z) = moserPhi U₁ U₂ (moserSigma h zA z))
    (hdet : ∀ z ∈ ball (0 : ℂ × ℂ) (r / 2),
      (jacMat (moserPhi U₁ U₂) z).det = iSeries1D cJ (z.1 * z.2))
    (hF_rev : ∀ w ∈ ball (0 : ℂ × ℂ) (1 / 10), Prod.swap (F (Prod.swap (F w))) = w) :
    let Rη : ℝ := r ^ 2 / 2048
    let ρCan : ℝ := min (min (r / 4) (r ^ 2 / 80) / 4) (Rη / 8)
    let ρInv : ℝ := min (ρCan / 8) (ρCan ^ 2 / (2048 * (1 + ρCan)))
    let ρQ : ℝ := ρInv / 65536
    let Rs : ℝ := ρQ ^ 2 / 3072
    let ρSym : ℝ := min (ρQ / 4) (Rs / 4)
    ∃ A_can : ℂ → ℂ, ∃ Φ_sym : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ Φ_sym (ball (0 : ℂ × ℂ) ρSym) ∧
      DifferentiableOn ℂ A_can (ball (0 : ℂ) (Rη / 4)) ∧
      A_can 0 = 1 ∧
      (∀ I ∈ ball (0 : ℂ) (Rη / 4), ‖A_can I - 1‖ ≤ 1 / 8) ∧
      (∀ x : ℝ, |x| ≤ Rη / 4 → (A_can (x : ℂ)).im = 0) ∧
      Φ_sym 0 = 0 ∧ jacMat Φ_sym 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) ρSym,
        ‖(Φ_sym z).1‖ ≤ 1 / 12 ∧ ‖(Φ_sym z).2‖ ≤ 1 / 12 ∧
        (jacMat Φ_sym z).det = 1 ∧
        Φ_sym (Prod.swap z) = Prod.swap (Φ_sym z) ∧
        F (Φ_sym z) = Φ_sym (sigmaCan h A_can z)) ∧
      (∀ x y : ℝ, |x| < ρSym → |y| < ρSym →
        (Φ_sym (x, y)).1.im = 0 ∧ (Φ_sym (x, y)).2.im = 0) := by
  set Rη : ℝ := r ^ 2 / 2048
  set ρCan : ℝ := min (min (r / 4) (r ^ 2 / 80) / 4) (Rη / 8)
  set ρInv : ℝ := min (ρCan / 8) (ρCan ^ 2 / (2048 * (1 + ρCan)))
  set ρQ : ℝ := ρInv / 65536
  set Rs : ℝ := ρQ ^ 2 / 3072
  set ρSym : ℝ := min (ρQ / 4) (Rs / 4)
  have hRη_pos : 0 < Rη := by dsimp [Rη]; positivity
  have hρCan_pos : 0 < ρCan := by dsimp [ρCan]; positivity
  have hρInv_pos : 0 < ρInv := by dsimp [ρInv]; positivity
  have hρQ_pos : 0 < ρQ := by dsimp [ρQ]; positivity
  have hRs_pos : 0 < Rs := by dsimp [Rs]; positivity
  have hρSym_pos : 0 < ρSym := by dsimp [ρSym]; positivity
  have hρCan_le_r4 : ρCan ≤ r / 4 := (min_le_left _ _).trans (by linarith [min_le_left (r / 4) (r ^ 2 / 80)])
  have hρCan_le_Rη : ρCan ≤ Rη / 8 := min_le_right _ _
  have hρCan_lt1 : ρCan < 1 := by dsimp [Rη] at hρCan_le_Rη; nlinarith
  have hρInv_le : ρInv ≤ ρCan / 8 := min_le_left _ _
  have hRη_le_sq : Rη / 2 ≤ r ^ 2 := by dsimp [Rη]; nlinarith [sq_pos_of_pos hr]
  obtain ⟨G, η, ηInv, A_can, T, TInv, Φ_can,
    hη_eq, hG_diff, hG_sub, hG_real, hηInv_spec, _, hηInv_diff, hηInv0, hηInv_real,
    hT_eq, hTInv_eq, hAcan_eq, _,
    hTInv_props, hT_props, hΦcan_diff, hAcan_diff, hAcan0, hAcan_bd, hAcan_real,
    hΦcan0, hjac_Φcan0, hΦcan_conj, hΦcan_fderiv, hΦcan_real⟩ :=
    moser_canonical_chart hr hr48 hU1 hU2 hzA hcJ hoU1 hoU2 hiA hA0 hiJ hcJ0 hrU1 hrU2 hrzA hrcJ
      hsum hleA hconj hdet
  have hηInv_sp' : ∀ I' ∈ closedBall (0 : ℂ) (Rη / 4),
      ηInv I' ∈ closedBall (0 : ℂ) (Rη / 2) ∧ ‖ηInv I'‖ ≤ 2 * ‖I'‖ ∧ I' = ηInv I' * G (ηInv I') :=
    fun I' hI' => ⟨(hηInv_spec I' hI').1, (hηInv_spec I' hI').2.1,
      by simpa [hη_eq] using (hηInv_spec I' hI').2.2.symm⟩
  obtain ⟨Rtilde, hR_diff, _, hR_jac0, hR_maps, hR_inv_conj, hIR_eq, hR_real⟩ :=
    rev_involution_preserves_I hr hh0 hh1 hρCan_pos hρInv_pos hρCan_le_r4 hρCan_le_Rη
      hρCan_lt1 hρInv_le hRη_le_sq hzA hiA hA0 hleA hG_diff hG_sub hηInv_sp' hT_eq hTInv_eq hAcan_eq
      (fun z hz => ⟨(hTInv_props z hz).2.1, (hTInv_props z hz).2.2⟩) (fun z hz => (hT_props z hz).2.2)
      hΦcan_diff hΦcan0 hjac_Φcan0 (fun z hz => ⟨(hΦcan_conj z hz).1, (hΦcan_conj z hz).2.1, (hΦcan_conj z hz).2.2.2⟩)
      hΦcan_fderiv hΦcan_real hF_rev hηInv_diff
  obtain ⟨B1, hB1_diff, hB1_0, hB1_sub, hR1_eq, hB1_real⟩ :=
    rev_extract_B1 hr hh0 hh1 hρCan_pos hρInv_pos hρCan_le_r4 hρCan_le_Rη hρCan_lt1
      hρInv_le hRη_le_sq hzA hiA hA0 hleA hG_diff hG_sub hG_real hηInv_sp' hηInv_diff hηInv0 hηInv_real
      hT_eq hTInv_eq hAcan_eq (fun z hz => ⟨(hTInv_props z hz).2.1, (hTInv_props z hz).2.2⟩)
      (fun z hz => (hT_props z hz).2.2) hR_diff hR_jac0 (fun z hz => (hR_maps z hz).2)
      (fun z hz => (hR_inv_conj z hz).2) hIR_eq hR_real
  -- Square root `s(I) = exp ((1 / 2) * log (B₁ I))` and symmetric scaling `S`, `Φ_sym = Φ_can ∘ S`
  have hB1_slit : ∀ I' ∈ ball (0 : ℂ) Rs, B1 I' ∈ Complex.slitPlane := fun I' hI' => by
    left; have hre := (Complex.abs_re_le_norm (B1 I' - 1)).trans (hB1_sub I' hI')
    rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
  let s : ℂ → ℂ := fun I' => Complex.exp ((1 / 2 : ℂ) * Complex.log (B1 I'))
  have hs_diff : DifferentiableOn ℂ s (ball (0 : ℂ) Rs) := fun I' hI' =>
    ((((Complex.hasDerivAt_log (hB1_slit I' hI')).differentiableAt.comp I'
      (hB1_diff.differentiableAt (isOpen_ball.mem_nhds hI'))).const_mul (1 / 2 : ℂ)).cexp).differentiableWithinAt
  have hs0 : s 0 = 1 := by simp [s, hB1_0, Complex.log_one]
  have hs_ne : ∀ I' ∈ ball (0 : ℂ) Rs, s I' ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have hs_sq : ∀ I' ∈ ball (0 : ℂ) Rs, s I' * s I' = B1 I' := fun I' hI' => by
    dsimp only [s]; rw [← Complex.exp_add]
    have h1 : (1 / 2 : ℂ) * Complex.log (B1 I') + (1 / 2 : ℂ) * Complex.log (B1 I') = Complex.log (B1 I') := by ring
    rw [h1, Complex.exp_log (Complex.slitPlane_ne_zero (hB1_slit I' hI'))]
  have hs_bd : ∀ I' ∈ ball (0 : ℂ) Rs, ‖s I'‖ ≤ 2 ∧ ‖(s I')⁻¹‖ ≤ 2 := fun I' hI' => by
    have h1 := hB1_sub I' hI'
    have hge : 1 / 2 ≤ ‖B1 I'‖ := by
      have htri := norm_add_le (B1 I') (1 - B1 I'); rw [add_sub_cancel, norm_one, norm_sub_rev] at htri; linarith
    have hle : ‖B1 I'‖ ≤ 3 / 2 := by
      have htri := norm_add_le (B1 I' - 1) 1; rw [sub_add_cancel, norm_one] at htri; linarith
    have hsq : ‖s I'‖ ^ 2 = ‖B1 I'‖ := by rw [sq, ← norm_mul, hs_sq I' hI']
    refine ⟨by nlinarith [norm_nonneg (s I')], ?_⟩
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hs_ne I' hI'))).mpr (by nlinarith [norm_nonneg (s I')])
  let S : ℂ × ℂ → ℂ × ℂ := fun z => (s (z.1 * z.2) * z.1, (s (z.1 * z.2))⁻¹ * z.2)
  let Φ_sym : ℂ × ℂ → ℂ × ℂ := fun z => Φ_can (S z)
  have hρSym_sq : ρSym ^ 2 ≤ Rs := by
    have h1 : ρSym ≤ Rs / 4 := min_le_right _ _
    have hRs_lt1 : Rs < 1 := by dsimp [Rs, ρQ]; nlinarith
    nlinarith
  obtain ⟨hS_diff, hS0, hjac_S0, hS_det⟩ := scale_chart_det_one hρSym_pos hρSym_sq hs_diff hs0 hs_ne
  have huv_Rs : ∀ z ∈ ball (0 : ℂ × ℂ) ρSym, z.1 * z.2 ∈ ball (0 : ℂ) Rs := fun ⟨u, v⟩ hz => by
    have hz_lt := mem_ball_zero_iff.mp hz; rw [mem_ball_zero_iff, norm_mul]
    calc ‖u‖ * ‖v‖ < ρSym * ρSym := mul_lt_mul'' ((le_max_left _ _).trans_lt hz_lt)
          ((le_max_right _ _).trans_lt hz_lt) (norm_nonneg _) (norm_nonneg _)
      _ = ρSym ^ 2 := (sq ρSym).symm
      _ ≤ Rs := hρSym_sq
  have hS_maps : ∀ z ∈ ball (0 : ℂ × ℂ) ρSym, S z ∈ ball (0 : ℂ × ℂ) (ρQ / 2) := fun ⟨u, v⟩ hz => by
    have hz_lt := mem_ball_zero_iff.mp hz; have hsb := hs_bd _ (huv_Rs (u, v) hz)
    have hle : ρSym ≤ ρQ / 4 := min_le_left _ _
    have hu_lt : ‖u‖ < ρSym := (le_max_left _ _).trans_lt hz_lt
    have hv_lt : ‖v‖ < ρSym := (le_max_right _ _).trans_lt hz_lt
    rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only [S]; rw [norm_mul, norm_mul]
    exact max_lt (by linarith [mul_le_mul_of_nonneg_right hsb.1 (norm_nonneg u)])
      (by linarith [mul_le_mul_of_nonneg_right hsb.2 (norm_nonneg v)])
  have hS_prod : ∀ z ∈ ball (0 : ℂ × ℂ) ρSym, (S z).1 * (S z).2 = z.1 * z.2 := fun ⟨u, v⟩ hz => by
    dsimp only [S]
    rw [show s (u * v) * u * ((s (u * v))⁻¹ * v) = (s (u * v) * (s (u * v))⁻¹) * (u * v) by ring,
      mul_inv_cancel₀ (hs_ne _ (huv_Rs (u, v) hz)), one_mul]
  have hR_S_swap : ∀ z ∈ ball (0 : ℂ × ℂ) ρSym, Rtilde (S z) = S (Prod.swap z) := by
    intro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz; have huv := huv_Rs (u, v) hz
    have hSz_m := hS_maps (u, v) hz; have hSz_lt := mem_ball_zero_iff.mp hSz_m
    have h1 : (Rtilde (S (u, v))).1 = (S (v, u)).1 := by
      rw [hR1_eq _ _ ((le_max_left _ _).trans_lt hSz_lt) ((le_max_right _ _).trans_lt hSz_lt), hS_prod (u, v) hz]
      dsimp only [S]; rw [mul_comm v u, ← hs_sq _ huv]; field_simp [hs_ne _ huv]
    have h2 : (Rtilde (S (u, v))).2 = (S (v, u)).2 := by
      by_cases hv0 : v = 0
      · have hc1 : ContinuousAt (fun w : ℂ => (Rtilde (S (u, w))).2) 0 := by
          have hz0 : (u, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρSym := by rw [← hv0]; exact hz
          have hS0_m : S (u, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (ρInv / 8) :=
            ball_subset_ball (by dsimp [ρQ]; linarith) (hS_maps (u, 0) hz0)
          have hS_at : ContinuousAt S (u, (0 : ℂ)) :=
            (hS_diff.differentiableAt (isOpen_ball.mem_nhds hz0)).continuousAt
          have hR_at : ContinuousAt (fun z : ℂ × ℂ => (Rtilde z).2) (S (u, (0 : ℂ))) :=
            ((differentiable_snd.comp_differentiableOn hR_diff).differentiableAt (isOpen_ball.mem_nhds hS0_m)).continuousAt
          have hpair : ContinuousAt (fun w : ℂ => (u, w)) 0 := continuousAt_const.prodMk continuous_id.continuousAt
          exact ContinuousAt.comp (g := fun z : ℂ × ℂ => (Rtilde (S z)).2) (f := fun w : ℂ => (u, w))
            (ContinuousAt.comp (g := fun z : ℂ × ℂ => (Rtilde z).2) (f := S) hR_at hS_at) hpair
        have hc2 : ContinuousAt (fun w : ℂ => (S (w, u)).2) 0 := by
          have hvu : ((0 : ℂ), u) ∈ ball (0 : ℂ × ℂ) ρSym := by
            rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]; exact max_lt hρSym_pos ((le_max_left _ _).trans_lt hz_lt)
          have hpair : ContinuousAt (fun w : ℂ => (w, u)) 0 := continuous_id.continuousAt.prodMk continuousAt_const
          have hS2_at : ContinuousAt (fun z : ℂ × ℂ => (S z).2) ((0 : ℂ), u) :=
            ((differentiable_snd.comp_differentiableOn hS_diff).differentiableAt (isOpen_ball.mem_nhds hvu)).continuousAt
          exact ContinuousAt.comp (g := fun z : ℂ × ℂ => (S z).2) (f := fun w : ℂ => (w, u)) hS2_at hpair
        have hev : (fun w : ℂ => (Rtilde (S (u, w))).2) =ᶠ[𝓝[≠] (0 : ℂ)] (fun w : ℂ => (S (w, u)).2) := by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hρSym_pos),
            self_mem_nhdsWithin] with w hw hw0
          have huw : (u, w) ∈ ball (0 : ℂ × ℂ) ρSym := by
            rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt ((le_max_left _ _).trans_lt hz_lt) (mem_ball_zero_iff.mp hw)
          have hSw := hS_maps (u, w) huw; have hSw_lt := mem_ball_zero_iff.mp hSw
          have hprod_w := hIR_eq (S (u, w)) (ball_subset_ball (by dsimp [ρQ]; linarith) hSw)
          rw [hS_prod (u, w) huw] at hprod_w
          have huw_Rs := huv_Rs (u, w) huw
          have h1w : (Rtilde (S (u, w))).1 = s (u * w) * w := by
            rw [hR1_eq _ _ ((le_max_left _ _).trans_lt hSw_lt) ((le_max_right _ _).trans_lt hSw_lt), hS_prod (u, w) huw]
            dsimp only [S]; rw [← hs_sq _ huw_Rs]; field_simp [hs_ne _ huw_Rs]
          rw [h1w] at hprod_w; dsimp only [S]; rw [mul_comm w u]
          exact mul_left_cancel₀ (mul_ne_zero (hs_ne _ huw_Rs) hw0)
            (by rw [hprod_w]; field_simp [hs_ne _ huw_Rs])
        subst hv0
        exact tendsto_nhds_unique ((hc1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
          (hc2.tendsto.mono_left nhdsWithin_le_nhds)
      · have hprod := hIR_eq (S (u, v)) (ball_subset_ball (by dsimp [ρQ]; linarith) hSz_m)
        rw [hS_prod (u, v) hz, h1] at hprod; dsimp only [S] at hprod ⊢; rw [mul_comm v u] at hprod ⊢
        exact mul_left_cancel₀ (mul_ne_zero (hs_ne _ huv) hv0)
          (by rw [hprod]; field_simp [hs_ne _ huv])
    exact Prod.ext h1 h2
  have hS0' : S 0 = 0 := hS0
  have hjac_S0' : jacMat S 0 = 1 := hjac_S0
  refine ⟨A_can, Φ_sym,
    hΦcan_diff.comp hS_diff (fun z hz => ball_subset_ball (by dsimp [ρQ]; linarith) (hS_maps z hz)),
    hAcan_diff, hAcan0, hAcan_bd, hAcan_real, by dsimp [Φ_sym]; rw [hS0', hΦcan0], ?_, ?_, ?_⟩
  · have hS_at : DifferentiableAt ℂ S 0 := hS_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρSym_pos))
    have hΦ_at : DifferentiableAt ℂ Φ_can (S 0) := by
      rw [hS0']; exact hΦcan_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρCan_pos))
    rw [show Φ_sym = Φ_can ∘ S from rfl, jacMat_comp hΦ_at hS_at, hS0', hjac_Φcan0, hjac_S0', mul_one]
  · intro ⟨u, v⟩ hz
    have hSz := hS_maps (u, v) hz
    have hSz_can : S (u, v) ∈ ball (0 : ℂ × ℂ) ρCan := ball_subset_ball (by dsimp [ρQ]; linarith) hSz
    have hc := hΦcan_conj (S (u, v)) hSz_can
    have hS_at := hS_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hΦ_at := hΦcan_diff.differentiableAt (isOpen_ball.mem_nhds hSz_can)
    refine ⟨hc.1, hc.2.1, ?_, ?_, ?_⟩
    · rw [show Φ_sym = Φ_can ∘ S from rfl, jacMat_comp hΦ_at hS_at, Matrix.det_mul,
        hc.2.2.1, hS_det (u, v) hz, mul_one]
    · dsimp only [Φ_sym]; rw [← hR_S_swap (u, v) hz]
      exact (hR_maps (S (u, v)) (ball_subset_ball (by dsimp [ρQ]; linarith) hSz)).1
    · dsimp only [Φ_sym]; rw [hc.2.2.2]; congr 1
      dsimp only [sigmaCan]; rw [hS_prod (u, v) hz]; dsimp only [S]
      have hpr := sigmaCan_prod_eq h A_can (u, v); dsimp only [sigmaCan] at hpr
      rw [hpr]; apply Prod.ext <;> ring
  · intro x y hx hy
    have hxy_Rs : |x * y| < Rs := by
      rw [abs_mul]; calc |x| * |y| < ρSym * ρSym := mul_lt_mul'' hx hy (abs_nonneg _) (abs_nonneg _)
        _ = ρSym ^ 2 := (sq ρSym).symm
        _ ≤ Rs := hρSym_sq
    have hB1_pos : 0 < (B1 ((x * y : ℝ) : ℂ)).re := by
      have hre := (Complex.abs_re_le_norm (B1 ((x * y : ℝ) : ℂ) - 1)).trans
        (hB1_sub ((x * y : ℝ) : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hxy_Rs))
      rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
    have hs_im : (s ((x : ℂ) * (y : ℂ))).im = 0 := by
      dsimp only [s]; rw [← Complex.ofReal_mul]
      have hB_eq : B1 ((x * y : ℝ) : ℂ) = ((B1 ((x * y : ℝ) : ℂ)).re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact hB1_real (x * y) hxy_Rs)
      rw [hB_eq, ← Complex.ofReal_log hB1_pos.le,
        show (1 / 2 : ℂ) * (Real.log (B1 ((x * y : ℝ) : ℂ)).re : ℂ) =
          (((1 / 2 : ℝ) * Real.log (B1 ((x * y : ℝ) : ℂ)).re : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_exp, Complex.ofReal_im]
    set sR : ℝ := (s ((x : ℂ) * (y : ℂ))).re
    have hs_eq : s ((x : ℂ) * (y : ℂ)) = (sR : ℂ) := Complex.ext rfl (by simp [sR, hs_im])
    have hS_eq : S (x, y) = (((sR * x : ℝ) : ℂ), ((sR⁻¹ * y : ℝ) : ℂ)) := by
      dsimp only [S]; rw [hs_eq]; ext <;> push_cast <;> rfl
    have hS_m := mem_ball_zero_iff.mp (hS_maps (x, y) (by
      rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt hx hy))
    rw [hS_eq, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hS_m
    dsimp only [Φ_sym]; rw [hS_eq]
    exact hΦcan_real (sR * x) (sR⁻¹ * y)
      (((le_max_left _ _).trans_lt hS_m).trans (by dsimp [ρQ]; linarith))
      (((le_max_right _ _).trans_lt hS_m).trans (by dsimp [ρQ]; linarith))

/-- Uniform `K`-independent area-preserving swap-reversible saddle chart for `saddleConjugated K`. -/
theorem exists_saddle_canonical_sym_chart :
    ∃ K₀ ρ₀ RA : ℝ, 0 < K₀ ∧ 0 < ρ₀ ∧ 0 < RA ∧ ρ₀ ^ 2 ≤ RA ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        0 < h ∧ h ≤ 1 / 2 ∧
        ∃ A_can : ℂ → ℂ, ∃ Φ_sym : ℂ × ℂ → ℂ × ℂ,
          DifferentiableOn ℂ Φ_sym (ball (0 : ℂ × ℂ) ρ₀) ∧
          DifferentiableOn ℂ A_can (ball (0 : ℂ) RA) ∧
          A_can 0 = 1 ∧
          (∀ I ∈ ball (0 : ℂ) RA, ‖A_can I - 1‖ ≤ 1 / 8) ∧
          (∀ x : ℝ, |x| ≤ RA → (A_can (x : ℂ)).im = 0) ∧
          Φ_sym 0 = 0 ∧ jacMat Φ_sym 0 = 1 ∧
          (∀ z ∈ ball (0 : ℂ × ℂ) ρ₀,
            ‖(Φ_sym z).1‖ ≤ 1 / 12 ∧ ‖(Φ_sym z).2‖ ≤ 1 / 12 ∧
            (jacMat Φ_sym z).det = 1 ∧
            Φ_sym (Prod.swap z) = Prod.swap (Φ_sym z) ∧
            saddleConjugated K (Φ_sym z) = Φ_sym (sigmaCan h A_can z)) ∧
          (∀ x y : ℝ, |x| < ρ₀ → |y| < ρ₀ →
            (Φ_sym (x, y)).1.im = 0 ∧ (Φ_sym (x, y)).2.im = 0) := by
  obtain ⟨K₁, hK₁, hloc⟩ := saddleConjugated_local_props
  obtain ⟨K₂, r, hK₂, hr, hr48, hmos⟩ := exists_saddle_moser_conjugacy
  set Rη : ℝ := r ^ 2 / 2048
  set ρCan : ℝ := min (min (r / 4) (r ^ 2 / 80) / 4) (Rη / 8)
  set ρInv : ℝ := min (ρCan / 8) (ρCan ^ 2 / (2048 * (1 + ρCan)))
  set ρQ : ℝ := ρInv / 65536
  set Rs : ℝ := ρQ ^ 2 / 3072
  set ρSym : ℝ := min (ρQ / 4) (Rs / 4)
  have hρSym_pos : 0 < ρSym := by dsimp [ρSym, Rs, ρQ, ρInv, ρCan, Rη]; positivity
  have hRA_pos : 0 < Rη / 4 := by dsimp [Rη]; positivity
  have hsq : ρSym ^ 2 ≤ Rη / 4 := by
    have h1 : ρSym ≤ ρQ / 4 := min_le_left _ _
    have h2 : ρInv ≤ ρCan / 8 := min_le_left _ _
    have h3 : ρCan ≤ Rη / 8 := min_le_right _ _
    have hR_lt1 : Rη < 1 := by dsimp [Rη]; nlinarith
    dsimp [ρQ] at h1; nlinarith
  refine ⟨min K₁ K₂, ρSym, Rη / 4, by positivity, hρSym_pos, hRA_pos, hsq, ?_⟩
  intro K hK0 hKK
  obtain ⟨hh0, hh1, _, _, hF_rev, _, _, _⟩ := hloc hK0 (hKK.trans (min_le_left _ _))
  obtain ⟨_, _, U₁, U₂, zA, cJ, hU1, hU2, hzA, hcJ, hoU1, hoU2, hiA, hA0, hiJ, hcJ0,
    hrU1, hrU2, hrzA, hrcJ, hsum, hleA, hconj, hdet⟩ := hmos hK0 (hKK.trans (min_le_right _ _))
  refine ⟨hh0, hh1, ?_⟩
  exact moser_canonical_sym_chart hr hr48 hh0 hh1 hU1 hU2 hzA hcJ hoU1 hoU2 hiA hA0 hiJ hcJ0
    hrU1 hrU2 hrzA hrcJ hsum hleA (fun z hz => ⟨(hconj z hz).1, (hconj z hz).2.1, (hconj z hz).2.2.2.2⟩)
    hdet hF_rev

end SmallParameterStandardMap.ReturnGeom.R02
