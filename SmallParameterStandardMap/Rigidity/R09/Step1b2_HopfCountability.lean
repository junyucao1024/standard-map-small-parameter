module

public import SmallParameterStandardMap.Rigidity.R09.Step1b1_RefinedPieces

@[expose] public section

/-!
# Track 5 (`R09`, Stage 1b2): Local Hopf Product & Essential Countability (`R09` Part 1)

Proves `essential_countability_of_invariant` (`R09` Part 1): every area-measurable
`scheduleMap`-invariant real function is essentially countably valued on `scheduleRegSet A d`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10

/-! ### 4. Local Hopf intersection & essential countability (`R09` Part 1) -/

private lemma hopf_intersection_antilip {A : ℝ} {d : SineSchedule} (P : RefinedPieceData A d) :
    ∃ (K_anti : ℝ≥0) (sol : (Fin d.period × RadianTorus) → (Fin d.period × RadianTorus) → ℝ × ℝ),
      (∀ z ∈ P.piece, ∀ z' ∈ P.piece,
        |(sol z z').1| ≤ P.δ₀ ∧ |(sol z z').2| ≤ P.δ₀ ∧
        borelProjGamma A d P.m z (sol z z').1 =
          borelProjUnstable A d P.m' z' (sol z z').2) ∧
      (∀ z₁ ∈ P.piece, ∀ z₁' ∈ P.piece, ∀ z₂ ∈ P.piece, ∀ z₂' ∈ P.piece,
        let w₁ := borelProjGamma A d P.m z₁ (sol z₁ z₁').1
        let w₂ := borelProjGamma A d P.m z₂ (sol z₂ z₂').1
        dist (torusCanonLift z₁.2, torusCanonLift z₁'.2) (torusCanonLift z₂.2, torusCanonLift z₂'.2) ≤
          (K_anti : ℝ) * dist (w₁, sol z₁ z₁') (w₂, sol z₂ z₂')) := by
  classical
  set C_inv : ℝ := (norm2 P.v₀ + norm2 P.w₀ + 1) / |det2 P.v₀ P.w₀|
  have hCinv_pos : 0 < C_inv :=
    div_pos (by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]) (abs_pos.mpr P.hdet)
  -- For any `z, z' ∈ P.piece`, solve `S_z(s) = U_{z'}(t)` by 2D contraction on `[-δ₀, δ₀]²`
  have hex : ∀ z ∈ P.piece, ∀ z' ∈ P.piece,
      ∃ p : ℝ × ℝ, |p.1| ≤ P.δ₀ ∧ |p.2| ≤ P.δ₀ ∧
        borelProjGamma A d P.m z p.1 = borelProjUnstable A d P.m' z' p.2 := by
    intro z hz z' hz'
    let Linv : ℝ × ℝ → ℝ × ℝ := fun b => (det2 b P.w₀ / det2 P.v₀ P.w₀, det2 b P.v₀ / det2 P.v₀ P.w₀)
    let F : ℝ × ℝ → ℝ × ℝ := fun p =>
      p - Linv (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2)
    have hF_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ P.δ₀ → |p.2| ≤ P.δ₀ → |q.1| ≤ P.δ₀ → |q.2| ≤ P.δ₀ →
        max |(F p).1 - (F q).1| |(F p).2 - (F q).2| ≤ (1 / 4 : ℝ) * max |p.1 - q.1| |p.2 - q.2| := by
      intro p q hp1 hp2 hq1 hq2
      have hlin_pq : (p.1 - q.1) • P.v₀ - (p.2 - q.2) • P.w₀ =
          (p.1 - q.1) • P.v₀ - (p.2 - q.2) • P.w₀ := rfl
      have hLinv_lin : ∀ a b : ℝ × ℝ, Linv (a - b) = Linv a - Linv b := fun a b => by
        ext <;> dsimp only [Linv, det2, Prod.fst_sub, Prod.snd_sub] <;> ring
      have hLinv_id : Linv ((p.1 - q.1) • P.v₀ - (p.2 - q.2) • P.w₀) = p - q := by
        have hdet' : P.v₀.1 * P.w₀.2 - P.v₀.2 * P.w₀.1 ≠ 0 := P.hdet
        ext
        · dsimp only [Linv, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [div_eq_iff hdet']; ring
        · dsimp only [Linv, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [div_eq_iff hdet']; ring
      let err : ℝ × ℝ :=
        ((borelProjGamma A d P.m z p.1 - borelProjGamma A d P.m z q.1) - (p.1 - q.1) • P.v₀) -
        ((borelProjUnstable A d P.m' z' p.2 - borelProjUnstable A d P.m' z' q.2) - (p.2 - q.2) • P.w₀)
      have hF_diff : F p - F q = -Linv err := by
        have hrew : (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2) -
            (borelProjGamma A d P.m z q.1 - borelProjUnstable A d P.m' z' q.2) =
            ((p.1 - q.1) • P.v₀ - (p.2 - q.2) • P.w₀) + err := by
          dsimp only [err]; abel
        have h1 : F p - F q = (p - q) -
            Linv ((borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2) -
              (borelProjGamma A d P.m z q.1 - borelProjUnstable A d P.m' z' q.2)) := by
          rw [hLinv_lin]; dsimp only [F]; abel
        have hLinv_add : ∀ a b : ℝ × ℝ, Linv (a + b) = Linv a + Linv b := fun a b => by
          ext <;> dsimp only [Linv, det2, Prod.fst_add, Prod.snd_add] <;> ring
        rw [h1, hrew, hLinv_add, hLinv_id]; abel
      have herr_bd : norm2 err ≤ (2 / (32 * (C_inv + 1))) * max |p.1 - q.1| |p.2 - q.2| := by
        have hS := P.hS_c1 z hz q.1 (abs_le.mp hq1) p.1 (abs_le.mp hp1)
        have hU := P.hU_c1 z' hz' q.2 (abs_le.mp hq2) p.2 (abs_le.mp hp2)
        have hsub : err = ((borelProjGamma A d P.m z p.1 - borelProjGamma A d P.m z q.1) - (p.1 - q.1) • P.v₀) +
            -((borelProjUnstable A d P.m' z' p.2 - borelProjUnstable A d P.m' z' q.2) - (p.2 - q.2) • P.w₀) := by
          dsimp only [err]; abel
        rw [hsub]
        have hneg : ∀ w : ℝ × ℝ, norm2 (-w) = norm2 w := fun w => by
          simpa using norm2_smul' (-1 : ℝ) w
        calc norm2 _ ≤ norm2 _ + norm2 (-_) := norm2_add_le' _ _
          _ = norm2 _ + norm2 _ := by rw [hneg]
          _ ≤ (1 / (32 * (C_inv + 1))) * |p.1 - q.1| + (1 / (32 * (C_inv + 1))) * |p.2 - q.2| :=
              add_le_add hS hU
          _ ≤ (1 / (32 * (C_inv + 1))) * max |p.1 - q.1| |p.2 - q.2| +
              (1 / (32 * (C_inv + 1))) * max |p.1 - q.1| |p.2 - q.2| :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
          _ = (2 / (32 * (C_inv + 1))) * max |p.1 - q.1| |p.2 - q.2| := by ring
      have hLbd := (linear_frame_solve P.v₀ P.w₀ err P.hdet).2
      have hmax_eq : max |(F p).1 - (F q).1| |(F p).2 - (F q).2| = max |(Linv err).1| |(Linv err).2| := by
        have h1 : (F p).1 - (F q).1 = -(Linv err).1 := congrArg Prod.fst hF_diff
        have h2 : (F p).2 - (F q).2 = -(Linv err).2 := congrArg Prod.snd hF_diff
        rw [h1, h2, abs_neg, abs_neg]
      rw [hmax_eq]
      have hfac : C_inv * (2 / (32 * (C_inv + 1))) ≤ 1 / 4 := by
        have hC1 : C_inv / (C_inv + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
        calc C_inv * (2 / (32 * (C_inv + 1))) = (C_inv / (C_inv + 1)) * (1 / 16) := by field_simp; ring
          _ ≤ 1 * (1 / 16) := mul_le_mul_of_nonneg_right hC1 (by norm_num)
          _ ≤ 1 / 4 := by norm_num
      calc max |(Linv err).1| |(Linv err).2| ≤ C_inv * norm2 err := hLbd
        _ ≤ C_inv * ((2 / (32 * (C_inv + 1))) * max |p.1 - q.1| |p.2 - q.2|) :=
            mul_le_mul_of_nonneg_left herr_bd hCinv_pos.le
        _ = (C_inv * (2 / (32 * (C_inv + 1)))) * max |p.1 - q.1| |p.2 - q.2| := by ring
        _ ≤ (1 / 4 : ℝ) * max |p.1 - q.1| |p.2 - q.2| :=
            mul_le_mul_of_nonneg_right hfac (le_max_of_le_left (abs_nonneg _))
    have hF0 : max |(F (0, 0)).1| |(F (0, 0)).2| ≤ P.δ₀ / 4 := by
      have hdiff0 : torusCanonLift z.2 - torusCanonLift z'.2 =
          (torusCanonLift z.2 - P.c₀) + -(torusCanonLift z'.2 - P.c₀) := by abel
      have hneg : norm2 (-(torusCanonLift z'.2 - P.c₀)) = norm2 (torusCanonLift z'.2 - P.c₀) := by
        simpa using norm2_smul' (-1 : ℝ) (torusCanonLift z'.2 - P.c₀)
      have hn0 : norm2 (torusCanonLift z.2 - torusCanonLift z'.2) ≤ 2 * P.ρ := by
        rw [hdiff0]
        calc norm2 _ ≤ norm2 (torusCanonLift z.2 - P.c₀) + norm2 (-(torusCanonLift z'.2 - P.c₀)) :=
              norm2_add_le' _ _
          _ = norm2 (torusCanonLift z.2 - P.c₀) + norm2 (torusCanonLift z'.2 - P.c₀) := by rw [hneg]
          _ ≤ P.ρ + P.ρ := add_le_add (P.hball z hz) (P.hball z' hz')
          _ = 2 * P.ρ := by ring
      have hF0_eq : F (0, 0) = -Linv (torusCanonLift z.2 - torusCanonLift z'.2) := by
        dsimp only [F]; rw [P.hS0 z hz, P.hU0 z' hz']; ext <;> simp
      rw [hF0_eq]; simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]
      exact ((linear_frame_solve P.v₀ P.w₀ _ P.hdet).2).trans
        ((mul_le_mul_of_nonneg_left hn0 hCinv_pos.le).trans P.hρ_small)
    have hmaps : ∀ p : ℝ × ℝ, |p.1| ≤ P.δ₀ → |p.2| ≤ P.δ₀ → |(F p).1| ≤ P.δ₀ ∧ |(F p).2| ≤ P.δ₀ := by
      intro p hp1 hp2
      have hL := hF_lip p (0, 0) hp1 hp2 (by simp [P.hδ₀_pos.le]) (by simp [P.hδ₀_pos.le])
      simp only [sub_zero] at hL
      have hbd : max |(F p).1 - (F (0, 0)).1| |(F p).2 - (F (0, 0)).2| ≤ (1 / 4 : ℝ) * P.δ₀ :=
        hL.trans (mul_le_mul_of_nonneg_left (max_le hp1 hp2) (by norm_num))
      constructor
      · have ht : |(F p).1| ≤ |(F p).1 - (F (0, 0)).1| + |(F (0, 0)).1| := by
          simpa [sub_add_cancel] using abs_add_le ((F p).1 - (F (0, 0)).1) (F (0, 0)).1
        linarith only [ht, le_max_left |(F p).1 - (F (0, 0)).1| |(F p).2 - (F (0, 0)).2|,
          le_max_left |(F (0, 0)).1| |(F (0, 0)).2|, hbd, hF0, P.hδ₀_pos]
      · have ht : |(F p).2| ≤ |(F p).2 - (F (0, 0)).2| + |(F (0, 0)).2| := by
          simpa [sub_add_cancel] using abs_add_le ((F p).2 - (F (0, 0)).2) (F (0, 0)).2
        linarith only [ht, le_max_right |(F p).1 - (F (0, 0)).1| |(F p).2 - (F (0, 0)).2|,
          le_max_right |(F (0, 0)).1| |(F (0, 0)).2|, hbd, hF0, P.hδ₀_pos]
    obtain ⟨p, hp1, hp2, hp_fix⟩ := exists_fixedPoint_box P.hδ₀_pos hmaps hF_lip
    have hLinv0 : Linv (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2) = 0 := by
      have h1 : p - Linv (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2) = p := hp_fix
      calc Linv (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2)
          = p - (p - Linv (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2)) := by abel
        _ = p - p := by rw [h1]
        _ = 0 := sub_self p
    have heq : borelProjGamma A d P.m z p.1 = borelProjUnstable A d P.m' z' p.2 := by
      have hsol := (linear_frame_solve P.v₀ P.w₀
        (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2) P.hdet).1
      have h1 : (Linv (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2)).1 = 0 :=
        congrArg Prod.fst hLinv0
      have h2 : (Linv (borelProjGamma A d P.m z p.1 - borelProjUnstable A d P.m' z' p.2)).2 = 0 :=
        congrArg Prod.snd hLinv0
      dsimp only [Linv] at h1 h2
      rw [h1, h2, zero_smul, zero_smul, sub_self] at hsol
      exact sub_eq_zero.mp hsol.symm
    exact ⟨p, hp1, hp2, heq⟩
  let sol : (Fin d.period × RadianTorus) → (Fin d.period × RadianTorus) → ℝ × ℝ := fun z z' =>
    if h : z ∈ P.piece ∧ z' ∈ P.piece then Classical.choose (hex z h.1 z' h.2) else (0, 0)
  have hsol_spec : ∀ z ∈ P.piece, ∀ z' ∈ P.piece,
      |(sol z z').1| ≤ P.δ₀ ∧ |(sol z z').2| ≤ P.δ₀ ∧
      borelProjGamma A d P.m z (sol z z').1 = borelProjUnstable A d P.m' z' (sol z z').2 :=
    fun z hz z' hz' => by
      have hmem : z ∈ P.piece ∧ z' ∈ P.piece := ⟨hz, hz'⟩
      simp only [sol, hmem]; exact Classical.choose_spec (hex z hz z' hz')
  let K_r : ℝ := 4 * (2 + norm2 P.v₀ + norm2 P.w₀ + 1)
  have hKr_nn : 0 ≤ K_r := by
    have hv := norm2_nonneg' P.v₀; have hw := norm2_nonneg' P.w₀; dsimp only [K_r]; linarith
  refine ⟨⟨K_r, hKr_nn⟩, sol, hsol_spec, ?_⟩
  intro z₁ hz₁ z₁' hz₁' z₂ hz₂ z₂' hz₂' w₁ w₂
  obtain ⟨hs1_le, ht1_le, hw1_eq⟩ := hsol_spec z₁ hz₁ z₁' hz₁'
  obtain ⟨hs2_le, ht2_le, hw2_eq⟩ := hsol_spec z₂ hz₂ z₂' hz₂'
  set s₁ := (sol z₁ z₁').1; set t₁ := (sol z₁ z₁').2
  set s₂ := (sol z₂ z₂').1; set t₂ := (sol z₂ z₂').2
  have hL_half : P.L_tot * P.δ₀ ≤ 1 / 2 := P.hL_small.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith only [hCinv_pos])
  -- Bound `norm2 (z₁_l - z₂_l)` from `w₁ - w₂` and `s₁ - s₂`
  have hS_step : norm2 (torusCanonLift z₁.2 - torusCanonLift z₂.2) ≤
      2 * (norm2 (w₁ - w₂) + (norm2 P.v₀ + 1) * |s₁ - s₂|) := by
    have hsplit : torusCanonLift z₁.2 - torusCanonLift z₂.2 =
        (w₁ - w₂) -
        ((borelProjGamma A d P.m z₁ s₁ - borelProjGamma A d P.m z₁ s₂) - (s₁ - s₂) • P.v₀) -
        (s₁ - s₂) • P.v₀ -
        ((borelProjGamma A d P.m z₁ s₂ - torusCanonLift z₁.2) -
          (borelProjGamma A d P.m z₂ s₂ - torusCanonLift z₂.2)) := by
      dsimp only [w₁, w₂]; abel
    have hc1 := P.hS_c1 z₁ hz₁ s₂ (abs_le.mp hs2_le) s₁ (abs_le.mp hs1_le)
    have hc1_le : 1 / (32 * (C_inv + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hCinv_pos]
    have hlip := P.hS_lip_z z₂ hz₂ z₁ hz₁ s₂ (abs_le.mp hs2_le)
    have hlip_le : P.L_tot * |s₂| ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hs2_le P.hL_nn).trans hL_half
    have hneg_norm : ∀ u : ℝ × ℝ, norm2 (-u) = norm2 u := fun u => by
      simpa using norm2_smul' (-1 : ℝ) u
    have htri : norm2 (torusCanonLift z₁.2 - torusCanonLift z₂.2) ≤
        norm2 (w₁ - w₂) +
        norm2 ((borelProjGamma A d P.m z₁ s₁ - borelProjGamma A d P.m z₁ s₂) - (s₁ - s₂) • P.v₀) +
        norm2 ((s₁ - s₂) • P.v₀) +
        norm2 ((borelProjGamma A d P.m z₁ s₂ - torusCanonLift z₁.2) -
          (borelProjGamma A d P.m z₂ s₂ - torusCanonLift z₂.2)) := by
      rw [hsplit]
      have hsub1 : ∀ a b : ℝ × ℝ, norm2 (a - b) ≤ norm2 a + norm2 b := fun a b => by
        rw [sub_eq_add_neg]; exact (norm2_add_le' a (-b)).trans_eq (by rw [hneg_norm])
      exact (hsub1 _ _).trans (add_le_add ((hsub1 _ _).trans (add_le_add (hsub1 _ _) le_rfl)) le_rfl)
    rw [norm2_smul'] at htri
    have hlip2 : norm2 ((borelProjGamma A d P.m z₁ s₂ - torusCanonLift z₁.2) -
        (borelProjGamma A d P.m z₂ s₂ - torusCanonLift z₂.2)) ≤
        (1 / 2) * norm2 (torusCanonLift z₁.2 - torusCanonLift z₂.2) :=
      hlip.trans (mul_le_mul_of_nonneg_right hlip_le (norm2_nonneg' _))
    have hc1' : norm2 ((borelProjGamma A d P.m z₁ s₁ - borelProjGamma A d P.m z₁ s₂) - (s₁ - s₂) • P.v₀) ≤
        |s₁ - s₂| := hc1.trans ((mul_le_mul_of_nonneg_right hc1_le (abs_nonneg _)).trans_eq (one_mul _))
    linarith only [htri, hlip2, hc1']
  -- Symmetrically bound `norm2 (z₁'_l - z₂'_l)` from `w₁ - w₂` and `t₁ - t₂`
  have hU_step : norm2 (torusCanonLift z₁'.2 - torusCanonLift z₂'.2) ≤
      2 * (norm2 (w₁ - w₂) + (norm2 P.w₀ + 1) * |t₁ - t₂|) := by
    have hsplit : torusCanonLift z₁'.2 - torusCanonLift z₂'.2 =
        (w₁ - w₂) -
        ((borelProjUnstable A d P.m' z₁' t₁ - borelProjUnstable A d P.m' z₁' t₂) - (t₁ - t₂) • P.w₀) -
        (t₁ - t₂) • P.w₀ -
        ((borelProjUnstable A d P.m' z₁' t₂ - torusCanonLift z₁'.2) -
          (borelProjUnstable A d P.m' z₂' t₂ - torusCanonLift z₂'.2)) := by
      dsimp only [w₁, w₂]; rw [hw1_eq, hw2_eq]; abel
    have hc1 := P.hU_c1 z₁' hz₁' t₂ (abs_le.mp ht2_le) t₁ (abs_le.mp ht1_le)
    have hc1_le : 1 / (32 * (C_inv + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hCinv_pos]
    have hlip := P.hU_lip_z z₂' hz₂' z₁' hz₁' t₂ (abs_le.mp ht2_le)
    have hlip_le : P.L_tot * |t₂| ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ht2_le P.hL_nn).trans hL_half
    have hneg_norm : ∀ u : ℝ × ℝ, norm2 (-u) = norm2 u := fun u => by
      simpa using norm2_smul' (-1 : ℝ) u
    have htri : norm2 (torusCanonLift z₁'.2 - torusCanonLift z₂'.2) ≤
        norm2 (w₁ - w₂) +
        norm2 ((borelProjUnstable A d P.m' z₁' t₁ - borelProjUnstable A d P.m' z₁' t₂) - (t₁ - t₂) • P.w₀) +
        norm2 ((t₁ - t₂) • P.w₀) +
        norm2 ((borelProjUnstable A d P.m' z₁' t₂ - torusCanonLift z₁'.2) -
          (borelProjUnstable A d P.m' z₂' t₂ - torusCanonLift z₂'.2)) := by
      rw [hsplit]
      have hsub1 : ∀ a b : ℝ × ℝ, norm2 (a - b) ≤ norm2 a + norm2 b := fun a b => by
        rw [sub_eq_add_neg]; exact (norm2_add_le' a (-b)).trans_eq (by rw [hneg_norm])
      exact (hsub1 _ _).trans (add_le_add ((hsub1 _ _).trans (add_le_add (hsub1 _ _) le_rfl)) le_rfl)
    rw [norm2_smul'] at htri
    have hlip2 : norm2 ((borelProjUnstable A d P.m' z₁' t₂ - torusCanonLift z₁'.2) -
        (borelProjUnstable A d P.m' z₂' t₂ - torusCanonLift z₂'.2)) ≤
        (1 / 2) * norm2 (torusCanonLift z₁'.2 - torusCanonLift z₂'.2) :=
      hlip.trans (mul_le_mul_of_nonneg_right hlip_le (norm2_nonneg' _))
    have hc1' : norm2 ((borelProjUnstable A d P.m' z₁' t₁ - borelProjUnstable A d P.m' z₁' t₂) - (t₁ - t₂) • P.w₀) ≤
        |t₁ - t₂| := hc1.trans ((mul_le_mul_of_nonneg_right hc1_le (abs_nonneg _)).trans_eq (one_mul _))
    linarith only [htri, hlip2, hc1']
  -- Combine into `dist` on `(ℝ × ℝ) × (ℝ × ℝ)`
  have hdist_le_n2 : ∀ a b : ℝ × ℝ, dist a b ≤ norm2 (a - b) := fun a b => by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨?_, ?_⟩ <;> rw [norm2, ← Real.sqrt_sq_eq_abs] <;>
      exact Real.sqrt_le_sqrt (by
        unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
        nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)])
  have hn2_le_2dist : ∀ a b : ℝ × ℝ, norm2 (a - b) ≤ 2 * dist a b := fun a b => by
    have h1 : |a.1 - b.1| ≤ dist a b := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have h2 : |a.2 - b.2| ≤ dist a b := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hs1 : (a.1 - b.1) ^ 2 ≤ (dist a b) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : (a.2 - b.2) ^ 2 ≤ (dist a b) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    unfold norm2 normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
    exact (Real.sqrt_le_sqrt (by nlinarith [dist_nonneg (x := a) (y := b)])).trans_eq
      (Real.sqrt_sq (by linarith [dist_nonneg (x := a) (y := b)]))
  set D_rhs := dist (w₁, sol z₁ z₁') (w₂, sol z₂ z₂')
  have hD_nn : 0 ≤ D_rhs := dist_nonneg
  have hw_D : dist w₁ w₂ ≤ D_rhs := le_max_left _ _
  have hs_D : |s₁ - s₂| ≤ D_rhs := by
    have h1 : dist (sol z₁ z₁') (sol z₂ z₂') ≤ D_rhs := le_max_right _ _
    have h2 : |s₁ - s₂| ≤ dist (sol z₁ z₁') (sol z₂ z₂') := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    exact h2.trans h1
  have ht_D : |t₁ - t₂| ≤ D_rhs := by
    have h1 : dist (sol z₁ z₁') (sol z₂ z₂') ≤ D_rhs := le_max_right _ _
    have h2 : |t₁ - t₂| ≤ dist (sol z₁ z₁') (sol z₂ z₂') := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    exact h2.trans h1
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · calc dist (torusCanonLift z₁.2) (torusCanonLift z₂.2)
        ≤ norm2 (torusCanonLift z₁.2 - torusCanonLift z₂.2) := hdist_le_n2 _ _
      _ ≤ 2 * (norm2 (w₁ - w₂) + (norm2 P.v₀ + 1) * |s₁ - s₂|) := hS_step
      _ ≤ 2 * (2 * D_rhs + (norm2 P.v₀ + 1) * D_rhs) := by
          have h1 := (hn2_le_2dist w₁ w₂).trans (mul_le_mul_of_nonneg_left hw_D zero_le_two)
          have h2 := mul_le_mul_of_nonneg_left hs_D (show 0 ≤ norm2 P.v₀ + 1 by linarith [norm2_nonneg' P.v₀])
          exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) zero_le_two
      _ ≤ K_r * D_rhs := by
          dsimp only [K_r]
          nlinarith only [hD_nn, norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]
  · calc dist (torusCanonLift z₁'.2) (torusCanonLift z₂'.2)
        ≤ norm2 (torusCanonLift z₁'.2 - torusCanonLift z₂'.2) := hdist_le_n2 _ _
      _ ≤ 2 * (norm2 (w₁ - w₂) + (norm2 P.w₀ + 1) * |t₁ - t₂|) := hU_step
      _ ≤ 2 * (2 * D_rhs + (norm2 P.w₀ + 1) * D_rhs) := by
          have h1 := (hn2_le_2dist w₁ w₂).trans (mul_le_mul_of_nonneg_left hw_D zero_le_two)
          have h2 := mul_le_mul_of_nonneg_left ht_D (show 0 ≤ norm2 P.w₀ + 1 by linarith [norm2_nonneg' P.w₀])
          exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) zero_le_two
      _ ≤ K_r * D_rhs := by
          dsimp only [K_r]
          nlinarith only [hD_nn, norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]

/-- **Theorem (`R09` Part 1)**: Every area-measurable `scheduleMap`-invariant real function is
essentially countably valued on `scheduleRegSet A d`. -/
theorem essential_countability_of_invariant {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {g : (Fin d.period × RadianTorus) → ℝ} (hg : Measurable g)
    (hinv : ∀ᵐ z ∂scheduleArea d, g (scheduleMap A d z) = g z) :
    ∃ S_val : Set ℝ, S_val.Countable ∧
      ∀ᵐ z ∂scheduleArea d,
        (∃ E Y : ℝ × ℝ, ∃ χ : ℝ, IsScheduleRegular A d z E Y χ) → g z ∈ S_val := by
  classical
  -- Step 1: Build the strictly invariant asymptotic full set `T` for `g`
  let N_inv : Set (Fin d.period × RadianTorus) := { z | g (scheduleMap A d z) ≠ g z }
  have hN_meas : MeasurableSet N_inv :=
    (measurableSet_eq_fun (hg.comp (measurable_scheduleMap A d)) hg).compl
  have hN_null : scheduleArea d N_inv = 0 := by rwa [ae_iff] at hinv
  obtain ⟨r, T, _hr_mono, hT_meas, hT_null, hT_notN, hT_fwd, hT_bwd, hT_asym_fwd, hT_asym_bwd⟩ :=
    exists_asymptotic_tail_full_set A d hN_meas hN_null hg hg
  have hg_iter_fwd : ∀ z ∈ T, ∀ k : ℕ, g ((scheduleMap A d)^[k] z) = g z := fun z hz k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_mem : (scheduleMap A d)^[k] z ∈ T := by
        clear ih; induction k with
        | zero => exact hz
        | succ k ih2 => rw [Function.iterate_succ_apply']; exact (hT_fwd _).mpr ih2
      rw [Function.iterate_succ_apply']
      have hstep : g (scheduleMap A d ((scheduleMap A d)^[k] z)) = g ((scheduleMap A d)^[k] z) :=
        Classical.not_not.mp (hT_notN _ hk_mem)
      rw [hstep, ih]
  have hg_iter_bwd : ∀ z ∈ T, ∀ k : ℕ, g ((scheduleInvMap A d)^[k] z) = g z := fun z hz k => by
    have hk_mem : (scheduleInvMap A d)^[k] z ∈ T := by
      induction k with
      | zero => exact hz
      | succ k ih => rw [Function.iterate_succ_apply']; exact (hT_bwd _).mpr ih
    have hback : (scheduleMap A d)^[k] ((scheduleInvMap A d)^[k] z) = z := by
      clear hk_mem
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          R08.scheduleMap_scheduleInvMap]
        exact ih
    have h1 := hg_iter_fwd ((scheduleInvMap A d)^[k] z) hk_mem k
    rw [hback] at h1; exact h1.symm
  -- Step 2: On each refined piece `P i`, `g` is a.e. constant on `(P i).piece ∩ T`
  obtain ⟨ι, hι_cnt, P, hP_cov⟩ := exists_countable_refinedPiece_cover hA d
  have hconst_on_piece : ∀ i : ι, ∃ c : ℝ,
      ∀ᵐ z ∂scheduleArea d, z ∈ (P i).piece ∩ T → g z = c := fun i => by
    let Q := (P i).piece ∩ T
    by_cases hQ0 : scheduleArea d Q = 0
    · refine ⟨0, ?_⟩
      rw [ae_iff]
      exact measure_mono_null (fun z hz => (Classical.not_imp.mp hz).1) hQ0
    · obtain ⟨K_anti, sol, hsol_spec, hanti⟩ := hopf_intersection_antilip (P i)
      let i₀ := (P i).i₀
      -- Lift `Tᶜ` on sheet `i₀` to a null set in `ℝ × ℝ`
      let Bad_sh : Set RadianTorus := { x | (i₀, x) ∈ Tᶜ }
      have hBad_meas : MeasurableSet Bad_sh :=
        hT_meas.compl.preimage (measurable_const.prodMk measurable_id)
      have hBad_null : radianArea Bad_sh = 0 := by
        have hsub : ({i₀} : Set (Fin d.period)) ×ˢ Bad_sh ⊆ Tᶜ := by
          rintro ⟨j, x⟩ ⟨hj, hx⟩
          have hj' : j = i₀ := mem_singleton_iff.mp hj
          subst hj'; exact hx
        have h0 : scheduleArea d (({i₀} : Set (Fin d.period)) ×ˢ Bad_sh) = 0 :=
          measure_mono_null hsub hT_null
        change ((scheduleSheetMeasure d).prod radianArea) (({i₀} : Set (Fin d.period)) ×ˢ Bad_sh) = 0 at h0
        rw [Measure.prod_prod, mul_eq_zero] at h0
        have hsh_ne : scheduleSheetMeasure d {i₀} ≠ 0 := by
          simp [scheduleSheetMeasure, ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d.period)]
        exact h0.resolve_left hsh_ne
      have hBad_lift_null : (volume : Measure (ℝ × ℝ)) (radianLiftProj ⁻¹' Bad_sh) = 0 :=
        volume_preimage_radianLiftProj_null hBad_meas hBad_null
      -- 4D null set `(radianLiftProj ⁻¹' Bad_sh) ×ˢ univ`
      have hU4_null : ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))
          ((radianLiftProj ⁻¹' Bad_sh) ×ˢ (univ : Set (ℝ × ℝ))) = 0 := by
        rw [Measure.prod_prod, hBad_lift_null, zero_mul]
      let Q_tor : Set RadianTorus := { x | (i₀, x) ∈ Q }
      have hQ_tor_meas : MeasurableSet Q_tor :=
        ((P i).hmeas.inter hT_meas).preimage (measurable_const.prodMk measurable_id)
      have hQ_prod : Q = ({i₀} : Set (Fin d.period)) ×ˢ Q_tor := by
        ext ⟨j, x⟩; simp only [Q, Q_tor, mem_prod, mem_singleton_iff, mem_ofPred_eq]
        constructor
        · intro h; have hj : j = i₀ := (P i).hsh (j, x) h.1; subst hj; exact ⟨rfl, h⟩
        · rintro ⟨rfl, h⟩; exact h
      have hQ_tor_pos : 0 < radianArea Q_tor := by
        by_contra h0
        have hr0 : radianArea Q_tor = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        apply hQ0; rw [hQ_prod]
        change ((scheduleSheetMeasure d).prod radianArea) (({i₀} : Set (Fin d.period)) ×ˢ Q_tor) = 0
        rw [Measure.prod_prod, hr0, mul_zero]
      let S_lift : Set (ℝ × ℝ) := torusCanonLift '' Q_tor
      let Φ : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := fun p =>
        let z := (i₀, radianLiftProj p.1)
        let z' := (i₀, radianLiftProj p.2)
        (borelProjGamma A d (P i).m z (sol z z').1, sol z z')
      have hanti' : ∀ x ∈ S_lift ×ˢ S_lift, ∀ y ∈ S_lift ×ˢ S_lift,
          dist x y ≤ (K_anti : ℝ) * dist (Φ x) (Φ y) := by
        rintro ⟨_, _⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₁', hx₁', rfl⟩⟩ ⟨_, _⟩ ⟨⟨x₂, hx₂, rfl⟩, ⟨x₂', hx₂', rfl⟩⟩
        dsimp only [Φ]
        rw [radianLiftProj_torusCanonLift, radianLiftProj_torusCanonLift,
          radianLiftProj_torusCanonLift, radianLiftProj_torusCanonLift]
        exact hanti (i₀, x₁) hx₁.1 (i₀, x₁') hx₁'.1 (i₀, x₂) hx₂.1 (i₀, x₂') hx₂'.1
      have hBad4 : ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))
          ((S_lift ×ˢ S_lift) ∩ Φ ⁻¹' ((radianLiftProj ⁻¹' Bad_sh) ×ˢ univ)) = 0 :=
        volume_prod_eq_zero_of_antilipschitz hanti' hU4_null
      -- Therefore `g (i₀, x) = g (i₀, x')` for `(volume × volume)`-a.e. `(u, v) ∈ S_lift × S_lift`
      -- Pick a measurable superset of the bad set to apply Fubini (`Measure.measure_prod_null`)
      obtain ⟨B4, hB4_sub, hB4_meas, hB4_null⟩ := exists_measurable_superset_of_null hBad4
      have hS_lift_pos : 0 < (volume : Measure (ℝ × ℝ)) S_lift := by
        by_contra h0
        have hv0 : (volume : Measure (ℝ × ℝ)) S_lift = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        exact hQ_tor_pos.ne' ((radianArea_eq_zero_iff_volume_lift hQ_tor_meas).mpr hv0)
      have hae_u := (Measure.measure_prod_null hB4_meas).mp hB4_null
      -- There exists `u₀ ∈ S_lift` whose slice `{ v | (u₀, v) ∈ B4 }` has `volume = 0`!
      have hex_u0 : ∃ u₀ ∈ S_lift, (volume : Measure (ℝ × ℝ)) { v | (u₀, v) ∈ B4 } = 0 := by
        by_contra hall; push Not at hall
        have hsub : S_lift ⊆ { u | (volume : Measure (ℝ × ℝ)) { v | (u, v) ∈ B4 } ≠ 0 } := hall
        have h0' : (volume : Measure (ℝ × ℝ)) S_lift = 0 :=
          measure_mono_null hsub (ae_iff.mp hae_u)
        exact hS_lift_pos.ne' h0'
      obtain ⟨u₀, ⟨x₀, hx₀, rfl⟩, hu₀_null⟩ := hex_u0
      refine ⟨g (i₀, x₀), ?_⟩
      -- Show `{ x ∈ Q_tor | g (i₀, x) ≠ g (i₀, x₀) }` has `radianArea = 0`
      let Diff_tor : Set RadianTorus := { x ∈ Q_tor | g (i₀, x) ≠ g (i₀, x₀) }
      have hDiff_meas : MeasurableSet Diff_tor :=
        hQ_tor_meas.inter ((measurableSet_eq_fun (hg.comp (measurable_const.prodMk measurable_id))
          measurable_const).compl)
      have hDiff_sub : torusCanonLift '' Diff_tor ⊆ { v | (torusCanonLift x₀, v) ∈ B4 } := by
        rintro _ ⟨x, ⟨hxQ, hne⟩, rfl⟩
        apply hB4_sub
        refine ⟨⟨⟨x₀, hx₀, rfl⟩, ⟨x, hxQ, rfl⟩⟩, ?_, trivial⟩
        -- If `w = (i₀, radianLiftProj (Φ ...).1) ∈ T`, then `g (i₀, x₀) = g w = g (i₀, x)`, contradiction!
        show (i₀, radianLiftProj (borelProjGamma A d (P i).m
          (i₀, radianLiftProj (torusCanonLift x₀))
          (sol (i₀, radianLiftProj (torusCanonLift x₀)) (i₀, radianLiftProj (torusCanonLift x))).1)) ∈ Tᶜ
        rw [radianLiftProj_torusCanonLift, radianLiftProj_torusCanonLift]
        intro hwT
        set z₀ := (i₀, x₀); set z := (i₀, x)
        obtain ⟨hs_le, ht_le, hw_eq⟩ := hsol_spec z₀ hx₀.1 z hxQ.1
        set w : Fin d.period × RadianTorus :=
          (i₀, radianLiftProj (borelProjGamma A d (P i).m z₀ (sol z₀ z).1))
        have hgw_z0 : g w = g z₀ := by
          have hlim := (hT_asym_fwd hwT hx₀.2 rfl
            ((P i).hS_decay z₀ hx₀.1 (sol z₀ z).1 (abs_le.mp hs_le))).1
          have hconst : (fun l => g ((scheduleMap A d)^[r l] w) - g ((scheduleMap A d)^[r l] z₀)) =
              fun _ => g w - g z₀ := funext fun l => by
            rw [hg_iter_fwd w hwT (r l), hg_iter_fwd z₀ hx₀.2 (r l)]
          rw [hconst] at hlim
          exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)
        have hgw_z : g w = g z := by
          have hw_eq' : w = (i₀, radianLiftProj (borelProjUnstable A d (P i).m' z (sol z₀ z).2)) := by
            dsimp only [w]; rw [hw_eq]
          have hdec := (P i).hU_decay z hxQ.1 (sol z₀ z).2 (abs_le.mp ht_le)
          rw [← hw_eq'] at hdec
          have hlim := (hT_asym_bwd hwT hxQ.2 rfl hdec).1
          have hconst : (fun l => g ((scheduleInvMap A d)^[r l] w) - g ((scheduleInvMap A d)^[r l] z)) =
              fun _ => g w - g z := funext fun l => by
            rw [hg_iter_bwd w hwT (r l), hg_iter_bwd z hxQ.2 (r l)]
          rw [hconst] at hlim
          exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)
        exact hne (hgw_z.symm.trans hgw_z0)
      have hDiff_rad0 : radianArea Diff_tor = 0 :=
        (radianArea_eq_zero_iff_volume_lift hDiff_meas).mpr (measure_mono_null hDiff_sub hu₀_null)
      rw [ae_iff]
      have hsub_tot : { z | ¬ (z ∈ Q → g z = g (i₀, x₀)) } ⊆ ({i₀} : Set (Fin d.period)) ×ˢ Diff_tor := by
        intro z hz
        obtain ⟨hzQ, hne⟩ := Classical.not_imp.mp hz
        have hj : z.1 = i₀ := (P i).hsh z hzQ.1
        refine ⟨mem_singleton_iff.mpr hj, ?_, ?_⟩
        · show (i₀, z.2) ∈ Q; rw [show (i₀, z.2) = z from Prod.ext hj.symm rfl]; exact hzQ
        · show g (i₀, z.2) ≠ g (i₀, x₀); rw [show (i₀, z.2) = z from Prod.ext hj.symm rfl]; exact hne
      refine measure_mono_null hsub_tot ?_
      change ((scheduleSheetMeasure d).prod radianArea) (({i₀} : Set (Fin d.period)) ×ˢ Diff_tor) = 0
      rw [Measure.prod_prod, hDiff_rad0, mul_zero]
  -- Step 3: Collect the countable set `S_val = Set.range c_of`
  choose c_of hc_ae using hconst_on_piece
  refine ⟨Set.range c_of, Set.countable_range c_of, ?_⟩
  have : Countable ι := hι_cnt
  have hae_all : ∀ᵐ z ∂scheduleArea d, z ∈ T ∧ ∀ i : ι, z ∈ (P i).piece ∩ T → g z = c_of i :=
    (ae_iff.mpr hT_null).and (ae_all_iff.mpr hc_ae)
  filter_upwards [hae_all] with z ⟨hzT, hzi⟩ hzreg
  have hz_in : z ∈ ⋃ i : ι, (P i).piece := hP_cov.symm ▸ hzreg
  obtain ⟨i, hzi_mem⟩ := mem_iUnion.mp hz_in
  exact ⟨i, (hzi i ⟨hzi_mem, hzT⟩).symm⟩

end SmallParameterStandardMap.Rigidity.R09
