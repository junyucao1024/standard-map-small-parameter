module

public import SmallParameterStandardMap.Convergence.R22.Step2a2a_MotionThresholds

@[expose] public section

/-!
# R22 Step 2a2b: Inductive Deep-Block Holomorphic Motion (`R22` eq. (2)–(3), L69–95)

Formalizes the inductive complex-analytic propagation along a chain of `L` deep blocks:
1. `blockChainBoundary`: recursive boundary displacement maps `u_bd s : ℂ → ℂ × ℂ` (`s : Fin (L + 1)`).
2. `deep_block_chain_boundaries`: proves boundary holomorphy on `ball 0 (exp(8 κ m_s))`,
   vanishing at `0`, real-valuedness on `ℝ`, telescoping error
   `norm2C (u_bd s t - t • V₀ (u s)) ≤ ‖t‖ * exp(-m_s - 19 κ m_s)`, majorant
   `A_maj * (2 + m_s)^{A_maj} * exp(-m_s) * ‖t‖`, and Cauchy derivative bound (`R22` eq. (2))
   `norm2C (deriv (u_bd s) t - V₀ (u s)) ≤ exp(-m_s - 15 κ m_s)` on `closedBall 0 (exp(4 κ m_s))`.
3. `deep_block_chain_intermediate`: deduces intermediate-date holomorphy, displacement error,
   and derivative bounds (`R22` eq. (3)) on `closedBall 0 (exp(4 κ m_r))` for every date `i` in block `r`.
-/

namespace SmallParameterStandardMap.R22.Step2

open Set Metric Real Filter Finset
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1

noncomputable def blockChainBoundaryAux {L : ℕ} (u : Fin (L + 1) → ℤ)
    (Φ : Fin L → ℤ → ℂ × ℂ → ℂ × ℂ) (V_start : ℂ × ℂ) :
    (k : ℕ) → k < L + 1 → ℂ → ℂ × ℂ
  | 0, _, t => t • V_start
  | r + 1, hr, t =>
      Φ ⟨r, Nat.lt_of_succ_lt_succ hr⟩ (u ⟨r + 1, hr⟩)
        (blockChainBoundaryAux u Φ V_start r (Nat.lt_trans (Nat.lt_succ_self r) hr) t)

/-- Recursive boundary propagation along a chain of `L` deep blocks using local scale-transfer maps `Φ_r`. -/
noncomputable def blockChainBoundary {L : ℕ} (u : Fin (L + 1) → ℤ)
    (Φ : Fin L → ℤ → ℂ × ℂ → ℂ × ℂ) (V_start : ℂ × ℂ) (s : Fin (L + 1)) (t : ℂ) : ℂ × ℂ :=
  blockChainBoundaryAux u Φ V_start s.val s.isLt t

private lemma blockChainBoundary_zero {L : ℕ} (u : Fin (L + 1) → ℤ)
    (Φ : Fin L → ℤ → ℂ × ℂ → ℂ × ℂ) (V_start : ℂ × ℂ) (t : ℂ) :
    blockChainBoundary u Φ V_start 0 t = t • V_start := rfl

private lemma blockChainBoundary_succ {L : ℕ} (u : Fin (L + 1) → ℤ)
    (Φ : Fin L → ℤ → ℂ × ℂ → ℂ × ℂ) (V_start : ℂ × ℂ) (r : Fin L) (t : ℂ) :
    blockChainBoundary u Φ V_start r.succ t =
      Φ r (u r.succ) (blockChainBoundary u Φ V_start r.castSucc t) := rfl

/-- Exact telescoping identity expressing the nonlinear deviation `u_bd s t - t • V₀ (u s)` as
linearly transported block discrepancies (`R22` L78–83). -/
private lemma blockChainBoundary_telescope {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} (hdet : ∀ t : ℤ, (DR (orb t)).det = 1)
    {L : ℕ} (u : Fin (L + 1) → ℤ) (Φ : Fin L → ℤ → ℂ × ℂ → ℂ × ℂ)
    (V₀ : ℤ → ℝ × ℝ) (hV₀ : ∀ i j : ℤ, matApp (transferMat DR orb i j) (V₀ i) = V₀ j)
    (t : ℂ) :
    ∀ s : Fin (L + 1),
      blockChainBoundary u Φ (ofReal2 (V₀ (u 0))) s t - t • ofReal2 (V₀ (u s)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s.val),
          matAppC (transferMat DR orb (u r.succ) (u s))
            (blockChainBoundary u Φ (ofReal2 (V₀ (u 0))) r.succ t -
              matAppC (transferMat DR orb (u r.castSucc) (u r.succ))
                (blockChainBoundary u Φ (ofReal2 (V₀ (u 0))) r.castSucc t)) := by
  intro ⟨s, hs⟩
  induction s with
  | zero =>
    have hz : (⟨0, hs⟩ : Fin (L + 1)) = 0 := rfl
    have hempty : Finset.univ.filter (fun r : Fin L => r.val < (0 : Fin (L + 1)).val) = ∅ := by
      ext r; simp
    rw [hz, hempty, Finset.sum_empty, blockChainBoundary_zero]
    exact sub_self _
  | succ s ih =>
    have hs_lt : s < L + 1 := Nat.lt_trans (Nat.lt_succ_self s) hs
    have ih' := ih hs_lt
    let s_fin : Fin L := ⟨s, Nat.lt_of_succ_lt_succ hs⟩
    have hcs : s_fin.castSucc = ⟨s, hs_lt⟩ := rfl
    have hsc : s_fin.succ = ⟨s + 1, hs⟩ := rfl
    have hsplit : Finset.univ.filter (fun r : Fin L => r.val < s + 1) =
        insert s_fin (Finset.univ.filter (fun r : Fin L => r.val < s)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s_fin, Fin.ext_iff]
      omega
    have hnotmem : s_fin ∉ Finset.univ.filter (fun r : Fin L => r.val < s) := by simp [s_fin]
    rw [hsplit, Finset.sum_insert hnotmem, ← hsc, transferMat_self, matAppC_one]
    have hsum_trans :
        ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s),
            matAppC (transferMat DR orb (u r.succ) (u s_fin.succ))
              (blockChainBoundary u Φ (ofReal2 (V₀ (u 0))) r.succ t -
                matAppC (transferMat DR orb (u r.castSucc) (u r.succ))
                  (blockChainBoundary u Φ (ofReal2 (V₀ (u 0))) r.castSucc t)) =
          matAppC (transferMat DR orb (u s_fin.castSucc) (u s_fin.succ))
            (blockChainBoundary u Φ (ofReal2 (V₀ (u 0))) s_fin.castSucc t - t • ofReal2 (V₀ (u s_fin.castSucc))) := by
      rw [hcs, ih']
      have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (S : Finset (Fin L)) (f : Fin L → ℂ × ℂ),
          matAppC M (∑ r ∈ S, f r) = ∑ r ∈ S, matAppC M (f r) := by
        intro M S f
        induction S using Finset.cons_induction with
        | empty => simp [matAppC]
        | cons a S ha ihS => rw [Finset.sum_cons, Finset.sum_cons, matAppC_add, ihS]
      rw [hlin]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← matAppC_mul, ← hcs, transferMat_comp hdet (u r.succ) (u s_fin.castSucc) (u s_fin.succ)]
    rw [hsum_trans, matAppC_sub, matAppC_smul, matAppC_ofReal2, hV₀ (u s_fin.castSucc) (u s_fin.succ)]
    abel

/-- **Part 1 of Inductive Deep-Block Motion (`R22` eq. (2), L69–86):**
Proves boundary holomorphy, vanishing at `0`, real-valuedness, telescoping error, majorant,
and Cauchy derivative bound (`R22` eq. (2)) at every boundary `s : Fin (L + 1)`. -/
theorem deep_block_chain_boundaries {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {v_J : ℝ × ℝ} {d_J C_tr C_adj C_sep κ : ℝ}
    (hdet : ∀ t : ℤ, (DR (orb t)).det = 1)
    (hv : norm2 v_J = 1) (hd : 1 / Real.sqrt 2 ≤ d_J)
    (hCtr : 1 ≤ C_tr) (hCadj : 1 ≤ C_adj) (hCsep : 1 ≤ C_sep) (hκ : 0 < κ)
    {L : ℕ} (u : Fin (L + 1) → ℤ)
    (t₁ t₂ : Fin L → ℤ) (M_max : Fin L → ℝ)
    (Φ : Fin L → ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : Fin L → ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hM_mot : ∀ (r : Fin (L + 1)), (deep_motion_thresholds hCtr hCadj hCsep hκ).choose ≤ H (u r))
    (hdrop : ∀ r : Fin L, H (u r.castSucc) - 2 - C_adj * Real.log (2 + H (u r.castSucc)) ≤ H (u r.succ) ∧
      H (u r.succ) ≤ H (u r.castSucc))
    (hM_bd : ∀ r : Fin L, 1 ≤ M_max r ∧ M_max r ≤ Real.exp ((1 - 35 * κ) * H (u r.castSucc)))
    (hseg : ∀ r : Fin L, t₁ r ≤ u r.castSucc ∧ u r.castSucc ≤ t₂ r ∧ t₁ r ≤ u r.succ ∧ u r.succ ≤ t₂ r)
    (hΦ_spec : ∀ r : Fin L,
      let rad := Real.exp (-(H (u r.castSucc) ^ (9 / 10 : ℝ))) / M_max r
      ∀ i ∈ Finset.Icc (t₁ r) (t₂ r),
        Φ r i (0, 0) = (0, 0) ∧
        DifferentiableOn ℂ (Φ r i) { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 } ∧
        (∀ x y : ℝ, ‖(x : ℂ)‖ ^ 2 + ‖(y : ℂ)‖ ^ 2 < rad ^ 2 →
          (Φ r i (x, y)).1.im = 0 ∧ (Φ r i (x, y)).2.im = 0) ∧
        (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ w : ℂ × ℂ,
          fderiv ℂ (Φ r i) ζ w =
            (DΦ r i ζ 0 0 * w.1 + DΦ r i ζ 0 1 * w.2,
             DΦ r i ζ 1 0 * w.1 + DΦ r i ζ 1 1 * w.2)) ∧
        (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ p q : Fin 2,
          ‖DΦ r i ζ p q - (transferMat DR orb (u r.castSucc) i p q : ℂ)‖ ≤
            eucOpNorm (transferMat DR orb (u r.castSucc) i) *
              (Real.exp (H (u r.castSucc) ^ (9 / 10 : ℝ)) * M_max r * norm2C ζ)))
    (hT_run : ∀ r s : Fin (L + 1), r ≤ s →
      eucOpNorm (transferMat DR orb (u r) (u s)) ≤
        C_tr * (2 + |H (u s)|) ^ C_tr * Real.exp (H (u r) - H (u s)))
    (hsep : ∀ s : Fin (L + 1),
      ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s.val),
          Real.exp (-22 * κ * H (u r.castSucc)) ≤
        C_sep * Real.exp (-22 * κ * H (u s))) :
    let V₀ := centralVel DR orb H (u 0) v_J d_J
    let u_bd := blockChainBoundary u Φ (ofReal2 (V₀ (u 0)))
    let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
    ∀ s : Fin (L + 1),
      let m_s := H (u s)
      u_bd s 0 = (0, 0) ∧
      DifferentiableOn ℂ (u_bd s) (ball (0 : ℂ) (Real.exp (8 * κ * m_s))) ∧
      (∀ x : ℝ, |x| < Real.exp (8 * κ * m_s) → (u_bd s x).1.im = 0 ∧ (u_bd s x).2.im = 0) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_s)),
        norm2C (u_bd s t - t • ofReal2 (V₀ (u s))) ≤ ‖t‖ * Real.exp (-m_s - 19 * κ * m_s) ∧
        norm2C (u_bd s t) ≤ A_maj * (2 + m_s) ^ A_maj * Real.exp (-m_s) * ‖t‖) ∧
      (∀ t ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_s)),
        norm2C (deriv (u_bd s) t - ofReal2 (V₀ (u s))) ≤ Real.exp (-m_s - 15 * κ * m_s)) := by
  intro V₀ u_bd A_maj
  have hth_spec := (deep_motion_thresholds hCtr hCadj hCsep hκ).choose_spec
  set M_mot := (deep_motion_thresholds hCtr hCadj hCsep hκ).choose
  have hM_ge2 : 2 ≤ M_mot := hth_spec.1
  have hA_nn : 0 ≤ A_maj := by linarith [le_max_right (4 * Real.sqrt 2 * C_tr) C_tr]
  have hV₀_bd : ∀ s : Fin (L + 1),
      norm2 (V₀ (u s)) ≤ Real.sqrt 2 * C_tr * (2 + H (u s)) ^ C_tr * Real.exp (-H (u s)) := by
    intro s
    have hms_nn : 0 ≤ H (u s) := by linarith [hM_mot s]
    have hT := hT_run 0 s (Fin.zero_le s)
    have h1 := norm2_centralVel_le_of_transfer (J := u 0) (u := u s) hv hd hT
    rwa [abs_of_nonneg hms_nn] at h1
  have hA_dom_V₀ : ∀ s : Fin (L + 1),
      norm2 (V₀ (u s)) ≤ (1 / 2) * A_maj * (2 + H (u s)) ^ A_maj * Real.exp (-H (u s)) := by
    intro s
    have hms_nn : 0 ≤ H (u s) := by linarith [hM_mot s]
    have hc1 : Real.sqrt 2 * C_tr ≤ (1 / 2) * A_maj := by
      have : 4 * Real.sqrt 2 * C_tr ≤ A_maj := by linarith [le_max_left (4 * Real.sqrt 2 * C_tr) C_tr]
      linarith
    have hc2 : C_tr ≤ A_maj := by linarith [le_max_right (4 * Real.sqrt 2 * C_tr) C_tr]
    have hpow : (2 + H (u s)) ^ C_tr ≤ (2 + H (u s)) ^ A_maj :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hc2
    calc norm2 (V₀ (u s)) ≤ Real.sqrt 2 * C_tr * (2 + H (u s)) ^ C_tr * Real.exp (-H (u s)) := hV₀_bd s
      _ ≤ ((1 / 2) * A_maj) * (2 + H (u s)) ^ A_maj * Real.exp (-H (u s)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hc1 hpow (Real.rpow_nonneg (by linarith) _) (by linarith)) (Real.exp_pos _).le
      _ = (1 / 2) * A_maj * (2 + H (u s)) ^ A_maj * Real.exp (-H (u s)) := by ring
  have hmain : ∀ s : Fin (L + 1),
      let m_s := H (u s)
      (u_bd s 0 = (0, 0) ∧
       DifferentiableOn ℂ (u_bd s) (ball (0 : ℂ) (Real.exp (8 * κ * m_s))) ∧
       (∀ x : ℝ, |x| < Real.exp (8 * κ * m_s) → (u_bd s x).1.im = 0 ∧ (u_bd s x).2.im = 0) ∧
       (∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_s)),
         norm2C (u_bd s t - t • ofReal2 (V₀ (u s))) ≤ ‖t‖ * Real.exp (-m_s - 19 * κ * m_s) ∧
         norm2C (u_bd s t) ≤ A_maj * (2 + m_s) ^ A_maj * Real.exp (-m_s) * ‖t‖)) ∧
      (∀ r : Fin L, r.val < s.val → ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_s)),
        norm2C (u_bd r.succ t - matAppC (transferMat DR orb (u r.castSucc) (u r.succ)) (u_bd r.castSucc t)) ≤
          ‖t‖ * Real.exp (-H (u r.succ) - 22 * κ * H (u r.castSucc))) := by
    intro ⟨s, hs⟩
    induction s with
    | zero =>
      have hz : (⟨0, hs⟩ : Fin (L + 1)) = 0 := rfl
      have hu0 : u_bd 0 = fun t => t • ofReal2 (V₀ (u 0)) := by
        funext t; exact blockChainBoundary_zero u Φ (ofReal2 (V₀ (u 0))) t
      refine ⟨⟨by rw [hz, hu0]; simp; rfl, ?_, ?_, ?_⟩,
        fun r hr => by change r.val < 0 at hr; omega⟩
      · rw [hz, hu0]
        exact (differentiableOn_id (s := ball (0 : ℂ) (Real.exp (8 * κ * H (u 0))))).smul
          (differentiableOn_const _)
      · intro x _; rw [hz, hu0]; simp [ofReal2]
      · intro t _; rw [hz, hu0]
        have hdiff0 : t • ofReal2 (V₀ (u 0)) - t • ofReal2 (V₀ (u 0)) = 0 := sub_self _
        refine ⟨by rw [hdiff0, norm2C_zero]; positivity, ?_⟩
        rw [norm2C_smul, norm2C_ofReal2]
        have h1 := hA_dom_V₀ 0
        have hpos : 0 ≤ A_maj * (2 + H (u 0)) ^ A_maj * Real.exp (-H (u 0)) := by
          have : 0 ≤ H (u 0) := by linarith [hM_mot 0]
          exact mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
        calc ‖t‖ * norm2 (V₀ (u 0))
            ≤ ‖t‖ * ((1 / 2) * A_maj * (2 + H (u 0)) ^ A_maj * Real.exp (-H (u 0))) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg t)
          _ ≤ ‖t‖ * (A_maj * (2 + H (u 0)) ^ A_maj * Real.exp (-H (u 0))) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
          _ = A_maj * (2 + H (u 0)) ^ A_maj * Real.exp (-H (u 0)) * ‖t‖ := by ring
    | succ s ih =>
      have hs_lt : s < L + 1 := Nat.lt_trans (Nat.lt_succ_self s) hs
      obtain ⟨⟨h0_s, hdiff_s, hreal_s, hbd_s⟩, hdisc_prev⟩ := ih hs_lt
      let r₀ : Fin L := ⟨s, Nat.lt_of_succ_lt_succ hs⟩
      have hcs : r₀.castSucc = ⟨s, hs_lt⟩ := rfl
      have hsc : r₀.succ = ⟨s + 1, hs⟩ := rfl
      set m_r := H (u r₀.castSucc)
      set m_next := H (u r₀.succ)
      have hth_r := hth_spec.2 (hM_mot r₀.castSucc) (hdrop r₀).1 (hdrop r₀).2
      have hth_next := hth_spec.2 (hM_mot r₀.succ) (by
        have hln : 0 ≤ Real.log (2 + m_next) := Real.log_nonneg (by linarith [hM_mot r₀.succ])
        nlinarith) le_rfl
      have hrad_sub : ball (0 : ℂ) (Real.exp (8 * κ * m_next)) ⊆ ball (0 : ℂ) (Real.exp (8 * κ * m_r)) :=
        ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith [(hdrop r₀).2]))
      have hrad_in : ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
          norm2C (u_bd r₀.castSucc t) < Real.exp (-(m_r ^ (9 / 10 : ℝ))) / M_max r₀ ∧
          M_max r₀ * norm2C (u_bd r₀.castSucc t) * Real.exp (m_r ^ (9 / 10 : ℝ)) ≤
            Real.exp (-24 * κ * m_r) := by
        intro t ht
        have ht_lt : ‖t‖ < Real.exp (8 * κ * m_r) := mem_ball_zero_iff.mp ht
        have hu_le := (hbd_s t ht).2
        have hM_pos : 0 < M_max r₀ := by linarith [(hM_bd r₀).1]
        have hprod : M_max r₀ * norm2C (u_bd r₀.castSucc t) * Real.exp (m_r ^ (9 / 10 : ℝ)) ≤
            Real.exp (-24 * κ * m_r) := by
          calc M_max r₀ * norm2C (u_bd r₀.castSucc t) * Real.exp (m_r ^ (9 / 10 : ℝ))
              ≤ Real.exp ((1 - 35 * κ) * m_r) *
                  (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * Real.exp (8 * κ * m_r)) *
                  Real.exp (m_r ^ (9 / 10 : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                refine mul_le_mul (hM_bd r₀).2 ?_ (norm2C_nonneg _) (Real.exp_pos _).le
                refine le_trans hu_le (mul_le_mul_of_nonneg_left ht_lt.le ?_)
                have : 0 ≤ H (u ⟨s, hs_lt⟩) := by linarith [hM_mot ⟨s, hs_lt⟩]
                exact mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
            _ ≤ Real.exp (-24 * κ * m_r) := hth_r.1
        refine ⟨?_, hprod⟩
        rw [lt_div_iff₀ hM_pos, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
        linarith [hth_r.2.1]
      have hΦ_r := hΦ_spec r₀ (u r₀.succ) (Finset.mem_Icc.mpr ⟨(hseg r₀).2.2.1, (hseg r₀).2.2.2⟩)
      have hdisc_r₀ : ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
          norm2C (u_bd r₀.succ t - matAppC (transferMat DR orb (u r₀.castSucc) (u r₀.succ)) (u_bd r₀.castSucc t)) ≤
            ‖t‖ * Real.exp (-m_next - 22 * κ * m_r) := by
        intro t ht
        have hrad_t := hrad_in t ht
        have herr_t := scaleTransferDisk_integrated_error (by linarith [(hM_bd r₀).1])
          (div_pos (Real.exp_pos _) (by linarith [(hM_bd r₀).1]))
          hΦ_r.1 hΦ_r.2.1 hΦ_r.2.2.2.1 hΦ_r.2.2.2.2 hrad_t.1
        have hT_r := hT_run r₀.castSucc r₀.succ (Fin.castSucc_le_succ r₀)
        have hu_le := (hbd_s t ht).2
        have h2 : 4 * eucOpNorm (transferMat DR orb (u r₀.castSucc) (u r₀.succ)) *
              Real.exp (m_r ^ (9 / 10 : ℝ)) * M_max r₀ * (norm2C (u_bd r₀.castSucc t)) ^ 2 ≤
            ‖t‖ * Real.exp (-m_next - 22 * κ * m_r) := by
          have hfac_nn : 0 ≤ 4 * (C_tr * (2 + |m_next|) ^ C_tr * Real.exp (m_r - m_next)) *
              Real.exp (-24 * κ * m_r) := by positivity
          have hM_nn : 0 ≤ M_max r₀ := by linarith [(hM_bd r₀).1]
          have h4T_nn : 0 ≤ 4 * (C_tr * (2 + |m_next|) ^ C_tr * Real.exp (m_r - m_next)) := by positivity
          have hprod_nn : 0 ≤ M_max r₀ * norm2C (u_bd r₀.castSucc t) * Real.exp (m_r ^ (9 / 10 : ℝ)) :=
            mul_nonneg (mul_nonneg hM_nn (norm2C_nonneg _)) (Real.exp_pos _).le
          calc 4 * eucOpNorm (transferMat DR orb (u r₀.castSucc) (u r₀.succ)) *
                Real.exp (m_r ^ (9 / 10 : ℝ)) * M_max r₀ * (norm2C (u_bd r₀.castSucc t)) ^ 2
              = 4 * eucOpNorm (transferMat DR orb (u r₀.castSucc) (u r₀.succ)) *
                  (M_max r₀ * norm2C (u_bd r₀.castSucc t) * Real.exp (m_r ^ (9 / 10 : ℝ))) *
                  norm2C (u_bd r₀.castSucc t) := by ring
            _ ≤ 4 * (C_tr * (2 + |m_next|) ^ C_tr * Real.exp (m_r - m_next)) *
                  Real.exp (-24 * κ * m_r) * (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * ‖t‖) := by
                refine mul_le_mul ?_ hu_le (norm2C_nonneg _) hfac_nn
                refine mul_le_mul ?_ hrad_t.2 hprod_nn h4T_nn
                exact mul_le_mul_of_nonneg_left hT_r (by norm_num)
            _ = (4 * (C_tr * (2 + |m_next|) ^ C_tr * Real.exp (m_r - m_next)) *
                  Real.exp (-24 * κ * m_r) * (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r))) * ‖t‖ := by ring
            _ ≤ Real.exp (-m_next - 22 * κ * m_r) * ‖t‖ :=
                mul_le_mul_of_nonneg_right hth_r.2.2.1 (norm_nonneg t)
            _ = ‖t‖ * Real.exp (-m_next - 22 * κ * m_r) := by ring
        have hsucc_eq : u_bd r₀.succ t = Φ r₀ (u r₀.succ) (u_bd r₀.castSucc t) :=
          blockChainBoundary_succ u Φ (ofReal2 (V₀ (u 0))) r₀ t
        rw [hsucc_eq]
        exact le_trans herr_t h2
      have hdisc_all : ∀ r : Fin L, r.val < s + 1 → ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_next)),
          norm2C (u_bd r.succ t - matAppC (transferMat DR orb (u r.castSucc) (u r.succ)) (u_bd r.castSucc t)) ≤
            ‖t‖ * Real.exp (-H (u r.succ) - 22 * κ * H (u r.castSucc)) := by
        intro r hr t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact hdisc_prev r hlt t (hrad_sub ht)
        · have hr_eq : r = r₀ := Fin.ext heq
          subst hr_eq; exact hdisc_r₀ t (hrad_sub ht)
      have htele_bd : ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_next)),
          norm2C (u_bd r₀.succ t - t • ofReal2 (V₀ (u r₀.succ))) ≤
            ‖t‖ * Real.exp (-m_next - 19 * κ * m_next) := by
        intro t ht
        rw [blockChainBoundary_telescope hdet u Φ V₀ (centralVel_transport hdet) t r₀.succ]
        have hsum_tri : ∀ (S : Finset (Fin L)) (f : Fin L → ℂ × ℂ),
            norm2C (∑ r ∈ S, f r) ≤ ∑ r ∈ S, norm2C (f r) := by
          intro S f
          induction S using Finset.cons_induction with
          | empty => simp [norm2C_zero]
          | cons a S ha ihS =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact le_trans (norm2C_add_le _ _) (add_le_add le_rfl ihS)
        have hm_next_nn : 0 ≤ m_next := by linarith [hM_mot r₀.succ]
        have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s + 1),
            norm2C (matAppC (transferMat DR orb (u r.succ) (u r₀.succ))
              (u_bd r.succ t - matAppC (transferMat DR orb (u r.castSucc) (u r.succ)) (u_bd r.castSucc t))) ≤
            (C_tr * (2 + m_next) ^ C_tr * ‖t‖ * Real.exp (-m_next)) *
              Real.exp (-22 * κ * H (u r.castSucc)) := by
          intro r hr
          have hr_lt : r.val < s + 1 := (Finset.mem_filter.mp hr).2
          have hr_le : r.succ ≤ r₀.succ := by change r.val + 1 ≤ s + 1; omega
          have hT := hT_run r.succ r₀.succ hr_le
          rw [abs_of_nonneg hm_next_nn] at hT
          have hd_r := hdisc_all r hr_lt t ht
          have hexp : Real.exp (H (u r.succ) - m_next) * Real.exp (-H (u r.succ) - 22 * κ * H (u r.castSucc)) =
              Real.exp (-m_next) * Real.exp (-22 * κ * H (u r.castSucc)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc norm2C (matAppC (transferMat DR orb (u r.succ) (u r₀.succ)) _)
              ≤ eucOpNorm (transferMat DR orb (u r.succ) (u r₀.succ)) * norm2C _ := norm2C_matAppC_le _ _
            _ ≤ (C_tr * (2 + m_next) ^ C_tr * Real.exp (H (u r.succ) - m_next)) *
                  (‖t‖ * Real.exp (-H (u r.succ) - 22 * κ * H (u r.castSucc))) :=
                mul_le_mul hT hd_r (norm2C_nonneg _) (by positivity)
            _ = (C_tr * (2 + m_next) ^ C_tr * ‖t‖) *
                  (Real.exp (H (u r.succ) - m_next) * Real.exp (-H (u r.succ) - 22 * κ * H (u r.castSucc))) := by ring
            _ = (C_tr * (2 + m_next) ^ C_tr * ‖t‖ * Real.exp (-m_next)) *
                  Real.exp (-22 * κ * H (u r.castSucc)) := by rw [hexp]; ring
        have hr₀_val : r₀.succ.val = s + 1 := rfl
        rw [hr₀_val]
        calc norm2C (∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s + 1), _)
            ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s + 1), norm2C _ := hsum_tri _ _
          _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s + 1),
                (C_tr * (2 + m_next) ^ C_tr * ‖t‖ * Real.exp (-m_next)) *
                  Real.exp (-22 * κ * H (u r.castSucc)) := Finset.sum_le_sum hterm
          _ = (C_tr * (2 + m_next) ^ C_tr * ‖t‖ * Real.exp (-m_next)) *
                ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s + 1),
                  Real.exp (-22 * κ * H (u r.castSucc)) := by rw [← Finset.mul_sum]
          _ ≤ (C_tr * (2 + m_next) ^ C_tr * ‖t‖ * Real.exp (-m_next)) *
                (C_sep * Real.exp (-22 * κ * m_next)) :=
              mul_le_mul_of_nonneg_left (hsep r₀.succ) (by positivity)
          _ = (C_tr * (2 + m_next) ^ C_tr * C_sep * Real.exp (-22 * κ * m_next)) *
                (‖t‖ * Real.exp (-m_next)) := by ring
          _ ≤ Real.exp (-19 * κ * m_next) * (‖t‖ * Real.exp (-m_next)) :=
              mul_le_mul_of_nonneg_right hth_next.2.2.2.1 (by positivity)
          _ = ‖t‖ * Real.exp (-m_next - 19 * κ * m_next) := by
              rw [show Real.exp (-19 * κ * m_next) * (‖t‖ * Real.exp (-m_next)) =
                ‖t‖ * (Real.exp (-m_next) * Real.exp (-19 * κ * m_next)) by ring, ← Real.exp_add]
              congr 2; ring
      have hu_succ_fn : u_bd r₀.succ = fun t => Φ r₀ (u r₀.succ) (u_bd r₀.castSucc t) := by
        funext t; exact blockChainBoundary_succ u Φ (ofReal2 (V₀ (u 0))) r₀ t
      rw [← hsc]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, hdisc_all⟩
      · rw [hu_succ_fn]; dsimp only; rw [hcs, h0_s]; exact hΦ_r.1
      · rw [hu_succ_fn]
        refine hΦ_r.2.1.comp (hdiff_s.mono hrad_sub) fun t ht => ?_
        have hlt := (hrad_in t (hrad_sub ht)).1
        show ‖(u_bd r₀.castSucc t).1‖ ^ 2 + ‖(u_bd r₀.castSucc t).2‖ ^ 2 < _
        rw [← norm2C_sq]; exact pow_lt_pow_left₀ hlt (norm2C_nonneg _) two_ne_zero
      · intro x hx
        have hmem : (x : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)) :=
          hrad_sub (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx)
        have hre := hreal_s x (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hmem; exact hmem)
        have hu_eq : u_bd r₀.castSucc x = (((u_bd r₀.castSucc x).1.re : ℂ), ((u_bd r₀.castSucc x).2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl hre.1) (Complex.ext rfl hre.2)
        have hlt_sq : ‖((u_bd r₀.castSucc x).1.re : ℂ)‖ ^ 2 + ‖((u_bd r₀.castSucc x).2.re : ℂ)‖ ^ 2 <
            (Real.exp (-(m_r ^ (9 / 10 : ℝ))) / M_max r₀) ^ 2 := by
          have h1 := pow_lt_pow_left₀ (hrad_in x hmem).1 (norm2C_nonneg _) two_ne_zero
          rw [norm2C_sq, hu_eq] at h1; exact h1
        rw [hu_succ_fn]; dsimp only
        rw [hu_eq]; exact hΦ_r.2.2.1 _ _ hlt_sq
      · intro t ht
        have h1 := htele_bd t ht
        refine ⟨h1, ?_⟩
        have htri : norm2C (u_bd r₀.succ t) ≤
            norm2C (u_bd r₀.succ t - t • ofReal2 (V₀ (u r₀.succ))) + norm2C (t • ofReal2 (V₀ (u r₀.succ))) := by
          simpa [sub_add_cancel] using norm2C_add_le (u_bd r₀.succ t - t • ofReal2 (V₀ (u r₀.succ)))
            (t • ofReal2 (V₀ (u r₀.succ)))
        rw [norm2C_smul, norm2C_ofReal2] at htri
        have h2 := hA_dom_V₀ r₀.succ
        have h3 : Real.exp (-m_next - 19 * κ * m_next) ≤
            (1 / 2) * A_maj * (2 + m_next) ^ A_maj * Real.exp (-m_next) := by
          rw [show -m_next - 19 * κ * m_next = -19 * κ * m_next + -m_next by ring, Real.exp_add]
          exact mul_le_mul_of_nonneg_right hth_next.2.2.2.2.1 (Real.exp_pos _).le
        have h4 : ‖t‖ * norm2 (V₀ (u r₀.succ)) ≤
            ‖t‖ * ((1 / 2) * A_maj * (2 + m_next) ^ A_maj * Real.exp (-m_next)) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg t)
        have h5 : ‖t‖ * Real.exp (-m_next - 19 * κ * m_next) ≤
            ‖t‖ * ((1 / 2) * A_maj * (2 + m_next) ^ A_maj * Real.exp (-m_next)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg t)
        calc norm2C (u_bd r₀.succ t)
            ≤ ‖t‖ * Real.exp (-m_next - 19 * κ * m_next) +
                ‖t‖ * ((1 / 2) * A_maj * (2 + m_next) ^ A_maj * Real.exp (-m_next)) :=
              le_trans htri (add_le_add h1 h4)
          _ ≤ ‖t‖ * ((1 / 2) * A_maj * (2 + m_next) ^ A_maj * Real.exp (-m_next)) +
                ‖t‖ * ((1 / 2) * A_maj * (2 + m_next) ^ A_maj * Real.exp (-m_next)) :=
              add_le_add h5 le_rfl
          _ = A_maj * (2 + m_next) ^ A_maj * Real.exp (-m_next) * ‖t‖ := by ring
  intro s
  obtain ⟨h0, hdiff, hreal, hbd⟩ := (hmain s).1
  have hth_s := hth_spec.2 (hM_mot s) (by
    have : 0 ≤ Real.log (2 + H (u s)) := Real.log_nonneg (by linarith [hM_mot s])
    nlinarith) le_rfl
  refine ⟨h0, hdiff, hreal, hbd, fun t ht => ?_⟩
  have hc := norm2C_deriv_sub_linear_le_of_ball (Real.exp_pos _).le (Real.exp_pos _)
    hth_s.2.2.2.2.2.1 (Real.exp_pos _).le hdiff (fun w hw => (hbd w hw).1) t ht
  have hrew : 4 * Real.sqrt 2 * Real.exp (-H (u s) - 19 * κ * H (u s)) ≤
      Real.exp (-H (u s) - 15 * κ * H (u s)) := by
    rw [show -H (u s) - 19 * κ * H (u s) = -H (u s) + -19 * κ * H (u s) by ring,
      show -H (u s) - 15 * κ * H (u s) = -H (u s) + -15 * κ * H (u s) by ring,
      Real.exp_add, Real.exp_add]
    calc 4 * Real.sqrt 2 * (Real.exp (-H (u s)) * Real.exp (-19 * κ * H (u s)))
        = Real.exp (-H (u s)) * (4 * Real.sqrt 2 * Real.exp (-19 * κ * H (u s))) := by ring
      _ ≤ Real.exp (-H (u s)) * Real.exp (-15 * κ * H (u s)) :=
          mul_le_mul_of_nonneg_left hth_s.2.2.2.2.2.2 (Real.exp_pos _).le
  exact le_trans hc hrew

/-- **Part 2 of Inductive Deep-Block Motion (`R22` eq. (3), L88–95):**
Propagates the boundary bounds from `deep_block_chain_boundaries` to every intermediate date `i`
in block `r`, giving holomorphy, linear-approximation error, displacement bound, and Cauchy
derivative bound on `closedBall 0 (exp(4 κ m_r))`. -/
theorem deep_block_chain_intermediate {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {v_J : ℝ × ℝ} {d_J C_tr C_adj C_sep κ : ℝ}
    (hdet : ∀ t : ℤ, (DR (orb t)).det = 1)
    (hCtr : 1 ≤ C_tr) (hCadj : 1 ≤ C_adj) (hCsep : 1 ≤ C_sep) (hκ : 0 < κ)
    {u_start : ℤ} {u_b i : ℤ} {M_max : ℝ}
    {u_in : ℂ → ℂ × ℂ} {Φ_i : ℂ × ℂ → ℂ × ℂ} {DΦ_i : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM_mot : (deep_motion_thresholds hCtr hCadj hCsep hκ).choose ≤ H u_b)
    (hM_bd : 1 ≤ M_max ∧ M_max ≤ Real.exp ((1 - 35 * κ) * H u_b))
    (hdiff_in : DifferentiableOn ℂ u_in (ball (0 : ℂ) (Real.exp (8 * κ * H u_b))))
    (hbd_in : ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * H u_b)),
      let V₀ := centralVel DR orb H u_start v_J d_J
      let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
      norm2C (u_in t - t • ofReal2 (V₀ u_b)) ≤ ‖t‖ * Real.exp (-H u_b - 19 * κ * H u_b) ∧
      norm2C (u_in t) ≤ A_maj * (2 + H u_b) ^ A_maj * Real.exp (-H u_b) * ‖t‖)
    (hΦ_i :
      let rad := Real.exp (-(H u_b ^ (9 / 10 : ℝ))) / M_max
      Φ_i (0, 0) = (0, 0) ∧
      DifferentiableOn ℂ Φ_i { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 } ∧
      (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ w : ℂ × ℂ,
        fderiv ℂ Φ_i ζ w =
          (DΦ_i ζ 0 0 * w.1 + DΦ_i ζ 0 1 * w.2,
           DΦ_i ζ 1 0 * w.1 + DΦ_i ζ 1 1 * w.2)) ∧
      (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ p q : Fin 2,
        ‖DΦ_i ζ p q - (transferMat DR orb u_b i p q : ℂ)‖ ≤
          eucOpNorm (transferMat DR orb u_b i) *
            (Real.exp (H u_b ^ (9 / 10 : ℝ)) * M_max * norm2C ζ))) :
    let m_r := H u_b
    let V₀ := centralVel DR orb H u_start v_J d_J
    let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
    let f_i : ℂ → ℂ × ℂ := fun t => Φ_i (u_in t)
    let T_ri := transferMat DR orb u_b i
    DifferentiableOn ℂ f_i (ball (0 : ℂ) (Real.exp (8 * κ * m_r))) ∧
    (∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
      norm2C (u_in t) < Real.exp (-(m_r ^ (9 / 10 : ℝ))) / M_max ∧
      norm2C (f_i t - t • ofReal2 (V₀ i)) ≤
        eucOpNorm T_ri * (‖t‖ * Real.exp (-m_r - 19 * κ * m_r) +
          4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖t‖) ∧
      norm2C (f_i t) ≤ 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r) * ‖t‖) ∧
    (∀ t ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_r)),
      norm2C (deriv f_i t) ≤
        8 * Real.sqrt 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r)) := by
  intro m_r V₀ A_maj f_i T_ri
  have hth_spec := (deep_motion_thresholds hCtr hCadj hCsep hκ).choose_spec
  have hM_ge2 : 2 ≤ (deep_motion_thresholds hCtr hCadj hCsep hκ).choose := hth_spec.1
  have hA_nn : 0 ≤ A_maj := by linarith [le_max_right (4 * Real.sqrt 2 * C_tr) C_tr]
  have hm_nn : 0 ≤ m_r := by linarith [hM_mot]
  have hth_r := hth_spec.2 hM_mot (by
    have : 0 ≤ Real.log (2 + m_r) := Real.log_nonneg (by linarith)
    nlinarith) le_rfl
  have hrad_in : ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
      norm2C (u_in t) < Real.exp (-(m_r ^ (9 / 10 : ℝ))) / M_max ∧
      M_max * norm2C (u_in t) * Real.exp (m_r ^ (9 / 10 : ℝ)) ≤ Real.exp (-24 * κ * m_r) := by
    intro t ht
    have ht_lt : ‖t‖ < Real.exp (8 * κ * m_r) := mem_ball_zero_iff.mp ht
    have hu_le := (hbd_in t ht).2
    have hM_pos : 0 < M_max := by linarith [hM_bd.1]
    have hprod : M_max * norm2C (u_in t) * Real.exp (m_r ^ (9 / 10 : ℝ)) ≤ Real.exp (-24 * κ * m_r) := by
      calc M_max * norm2C (u_in t) * Real.exp (m_r ^ (9 / 10 : ℝ))
          ≤ Real.exp ((1 - 35 * κ) * m_r) *
              (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * Real.exp (8 * κ * m_r)) *
              Real.exp (m_r ^ (9 / 10 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine mul_le_mul hM_bd.2 ?_ (norm2C_nonneg _) (Real.exp_pos _).le
            exact le_trans hu_le (mul_le_mul_of_nonneg_left ht_lt.le
              (mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le))
        _ ≤ Real.exp (-24 * κ * m_r) := hth_r.1
    refine ⟨?_, hprod⟩
    rw [lt_div_iff₀ hM_pos, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
    linarith [hth_r.2.1]
  have hf_diff : DifferentiableOn ℂ f_i (ball (0 : ℂ) (Real.exp (8 * κ * m_r))) :=
    hΦ_i.2.1.comp hdiff_in fun t ht => by
      show ‖(u_in t).1‖ ^ 2 + ‖(u_in t).2‖ ^ 2 < _
      rw [← norm2C_sq]; exact pow_lt_pow_left₀ (hrad_in t ht).1 (norm2C_nonneg _) two_ne_zero
  have hf_bds : ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
      norm2C (u_in t) < Real.exp (-(m_r ^ (9 / 10 : ℝ))) / M_max ∧
      norm2C (f_i t - t • ofReal2 (V₀ i)) ≤
        eucOpNorm T_ri * (‖t‖ * Real.exp (-m_r - 19 * κ * m_r) +
          4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖t‖) ∧
      norm2C (f_i t) ≤ 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r) * ‖t‖ := by
    intro t ht
    have hrad_t := hrad_in t ht
    have herr_i := scaleTransferDisk_integrated_error (by linarith [hM_bd.1])
      (div_pos (Real.exp_pos _) (by linarith [hM_bd.1]))
      hΦ_i.1 hΦ_i.2.1 hΦ_i.2.2.1 hΦ_i.2.2.2 hrad_t.1
    have hnonlin : norm2C (f_i t - matAppC T_ri (u_in t)) ≤
        eucOpNorm T_ri * (4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖t‖) := by
      have hu_le := (hbd_in t ht).2
      have hexp : Real.exp (-24 * κ * m_r) * Real.exp (-m_r) = Real.exp (-m_r - 24 * κ * m_r) := by
        rw [← Real.exp_add]; congr 1; ring
      calc norm2C (f_i t - matAppC T_ri (u_in t))
          ≤ 4 * eucOpNorm T_ri * (M_max * norm2C (u_in t) * Real.exp (m_r ^ (9 / 10 : ℝ))) *
              norm2C (u_in t) := by linarith
        _ ≤ 4 * eucOpNorm T_ri * Real.exp (-24 * κ * m_r) * (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * ‖t‖) := by
            refine mul_le_mul ?_ hu_le (norm2C_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) (eucOpNorm_nonneg _)) (Real.exp_pos _).le)
            exact mul_le_mul_of_nonneg_left hrad_t.2 (mul_nonneg (by norm_num) (eucOpNorm_nonneg _))
        _ = eucOpNorm T_ri * (4 * A_maj * (2 + m_r) ^ A_maj * (Real.exp (-24 * κ * m_r) * Real.exp (-m_r)) * ‖t‖) := by ring
        _ = _ := by rw [hexp]
    refine ⟨hrad_t.1, ?_, ?_⟩
    · have hsplit : f_i t - t • ofReal2 (V₀ i) =
          (f_i t - matAppC T_ri (u_in t)) + matAppC T_ri (u_in t - t • ofReal2 (V₀ u_b)) := by
        rw [matAppC_sub, matAppC_smul, matAppC_ofReal2, centralVel_transport hdet]
        abel
      rw [hsplit]
      have hlin : norm2C (matAppC T_ri (u_in t - t • ofReal2 (V₀ u_b))) ≤
          eucOpNorm T_ri * (‖t‖ * Real.exp (-m_r - 19 * κ * m_r)) :=
        le_trans (norm2C_matAppC_le _ _) (mul_le_mul_of_nonneg_left (hbd_in t ht).1 (eucOpNorm_nonneg _))
      calc norm2C _ ≤ norm2C _ + norm2C _ := norm2C_add_le _ _
        _ ≤ eucOpNorm T_ri * (4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖t‖) +
            eucOpNorm T_ri * (‖t‖ * Real.exp (-m_r - 19 * κ * m_r)) := add_le_add hnonlin hlin
        _ = _ := by ring
    · have hsplit : f_i t = (f_i t - matAppC T_ri (u_in t)) + matAppC T_ri (u_in t) := by abel
      rw [hsplit]
      have hlin : norm2C (matAppC T_ri (u_in t)) ≤
          eucOpNorm T_ri * (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * ‖t‖) :=
        le_trans (norm2C_matAppC_le _ _) (mul_le_mul_of_nonneg_left (hbd_in t ht).2 (eucOpNorm_nonneg _))
      have h4exp : 4 * Real.exp (-m_r - 24 * κ * m_r) ≤ Real.exp (-m_r) := by
        rw [show -m_r - 24 * κ * m_r = -m_r + -24 * κ * m_r by ring, Real.exp_add]
        have h1 : 4 * Real.exp (-24 * κ * m_r) ≤ 1 := by linarith [hth_r.2.1]
        nlinarith [Real.exp_pos (-m_r)]
      have hnonlin2 : eucOpNorm T_ri * (4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖t‖) ≤
          eucOpNorm T_ri * (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * ‖t‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (eucOpNorm_nonneg _)
        have hnn : 0 ≤ A_maj * (2 + m_r) ^ A_maj * ‖t‖ :=
          mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (by linarith) _)) (norm_nonneg t)
        calc 4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖t‖
            = (A_maj * (2 + m_r) ^ A_maj * ‖t‖) * (4 * Real.exp (-m_r - 24 * κ * m_r)) := by ring
          _ ≤ (A_maj * (2 + m_r) ^ A_maj * ‖t‖) * Real.exp (-m_r) := mul_le_mul_of_nonneg_left h4exp hnn
          _ = A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * ‖t‖ := by ring
      calc norm2C _ ≤ norm2C _ + norm2C _ := norm2C_add_le _ _
        _ ≤ eucOpNorm T_ri * (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * ‖t‖) +
            eucOpNorm T_ri * (A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r) * ‖t‖) :=
          add_le_add (le_trans hnonlin hnonlin2) hlin
        _ = 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r) * ‖t‖ := by ring
  refine ⟨hf_diff, hf_bds, fun t ht => ?_⟩
  set B := 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r) * Real.exp (8 * κ * m_r)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA_nn)
      (Real.rpow_nonneg (by linarith) _)) (eucOpNorm_nonneg _)) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hball_bd : ∀ w ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)), norm2C (f_i w) ≤ B := fun w hw => by
    refine le_trans (hf_bds w hw).2.2 (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA_nn)
      (Real.rpow_nonneg (by linarith) _)) (eucOpNorm_nonneg _)) (Real.exp_pos _).le
  have hc := norm2C_deriv_le_of_ball (Real.exp_pos _).le
    (by linarith [hth_r.2.2.2.2.2.1, Real.exp_pos (8 * κ * m_r)]) hB_nn hf_diff hball_bd t ht
  have hden : Real.exp (8 * κ * m_r) / 2 ≤ Real.exp (8 * κ * m_r) - Real.exp (4 * κ * m_r) := by
    linarith [hth_r.2.2.2.2.2.1]
  calc norm2C (deriv f_i t) ≤ 2 * Real.sqrt 2 * B / (Real.exp (8 * κ * m_r) - Real.exp (4 * κ * m_r)) := hc
    _ ≤ 2 * Real.sqrt 2 * B / (Real.exp (8 * κ * m_r) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 8 * Real.sqrt 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r) := by
        dsimp [B]; field_simp [(Real.exp_pos (8 * κ * m_r)).ne']; ring

end SmallParameterStandardMap.R22.Step2
