module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4a1_GreedyChain
public import SmallParameterStandardMap.TwoPeak.R18.Step7c1b1_ValleyCount

@[expose] public section

/-!
# `R18` Step 7c2a1: Valley Shape Bounds & Ordinary Block-Norm Estimates (`R12` Eq. (3))

1. `valleyCountPred_eq_zero_iff`, `valleyCountPred_pos_iff`, `exists_lexMin_finset`.
2. `uncut_shape_of_valleyCount_zero`: deduces `R12` eq. (3) (`Δ_i ≤ (1 + 1 / a) m_i + d`) on both
   arms whenever `valleyCount SL a d p = 0`.
3. `shapeBlockCutoff`, `ordinary_block_norm_of_shape`, and `hasArmBlockChain_of_shape_bound`:
   converts any `(lam, A_add)` shape bound (`1 ≤ lam < 2`) on a `BaseGoodPairSet` orbit into the
   per-block norm bound `eucOpNorm (ctx.T a' i) ≤ exp ((1 - κ) * Δ a')` and `HasArmBlockChain`
   (reused for both `R12` Exclusion 1 and all ordinary blocks of `R12` Exclusion 2).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Lex-Minimum & Shape Bound from `N_{a, d} = 0` (`R12` L98) -/

/-- Characterization of `valleyCountPred SL P_val a p = 0` without `DecidablePred` mismatch. -/
lemma valleyCountPred_eq_zero_iff {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    (P_val : LiftState Torus → Prop) (a : ℝ) (p : LiftState Torus × ℝ) :
    valleyCountPred SL P_val a p = 0 ↔
      ∀ z : ℕ, 1 ≤ z → z < pairLag (SL.H p.1) p.2 →
        ¬ (P_val (liftShiftZ (z : ℤ) p.1) ∧
          ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ)) := by
  classical
  unfold valleyCountPred
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h z hz1 hz2; exact h (Finset.mem_Ioo.mpr ⟨hz1, hz2⟩)
  · intro h z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_Ioo.mp hz; exact h z hz1 hz2

/-- Characterization of `0 < valleyCountPred SL P_val a p` without `DecidablePred` mismatch. -/
lemma valleyCountPred_pos_iff {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    (P_val : LiftState Torus → Prop) (a : ℝ) (p : LiftState Torus × ℝ) :
    0 < valleyCountPred SL P_val a p ↔
      ∃ z : ℕ, 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
        P_val (liftShiftZ (z : ℤ) p.1) ∧
        ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, valleyCountPred_eq_zero_iff]
  push Not; rfl

/-- Existence of the unique lex-minimum on any nonempty `Finset ℕ` when tie marks are injective. -/
lemma exists_lexMin_finset {H r : ℤ → ℝ} (hr : Function.Injective r) {S : Finset ℕ} (hSne : S.Nonempty) :
    ∃ w ∈ S, ∀ s ∈ S, s ≠ w → lexLt H r (w : ℤ) (s : ℤ) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hSne Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨w₀, hw0S, hw0min⟩ := ih hS
      have hne_aw : (a : ℤ) ≠ (w₀ : ℤ) := fun h => ha ((show a = w₀ by omega) ▸ hw0S)
      rcases lexLt_trichotomous hr hne_aw with hlt | hlt
      · refine ⟨a, Finset.mem_insert_self _ _, fun s hs hne => ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact absurd rfl hne
        · by_cases hsw : s = w₀
          · exact hsw ▸ hlt
          · exact lexLt_trans hlt (hw0min s hsS hsw)
      · refine ⟨w₀, Finset.mem_insert_of_mem hw0S, fun s hs hne => ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact hlt
        · exact hw0min s hsS hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
      exact ⟨a, Finset.mem_singleton_self a, fun s hs hne => absurd (Finset.mem_singleton.mp hs) hne⟩

/-- Uncut shape deduction (`R12` eq. (3) & L98): on any finite pair `p` with injective tie marks
and `valleyCount SL a d p = 0` (`1 < a`, `0 ≤ d`), every date `i ≤ pairLag` with positive depth
`0 < Δ_i` satisfies `Δ_i ≤ (1 + 1 / a) * Δ_s + d` for every `s ∈ inSeg pk i`. -/
theorem uncut_shape_of_valleyCount_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {p : LiftState Torus × ℝ} (hlag : 2 ≤ pairLag (SL.H p.1) p.2) (hr : Function.Injective p.1.2.2)
    {a d : ℝ} (ha : 1 < a) (hd : 0 ≤ d) (huncut : valleyCount SL a d p = 0) :
    let pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
    let Δ (t : ℕ) := SL.H p.1 (t : ℤ) - p.2
    ∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 → 0 < Δ i →
      ∀ s : ℕ, inSeg pk i s → Δ i ≤ (1 + 1 / a) * Δ s + d := by
  classical
  intro pk Δ i hij hΔi_pos s hs_seg
  have hfp := isFinitePair_pairLag hlag
  have hi_pos : 1 ≤ i := by
    by_contra h0; have hi0 : i = 0 := by omega
    have hH0 : SL.H p.1 0 = 0 := SL.H_zero p.1
    dsimp only [Δ] at hΔi_pos; rw [hi0, Nat.cast_zero, hH0] at hΔi_pos; linarith [hfp.2.1]
  have hi_lt : i < pairLag (SL.H p.1) p.2 := by
    by_contra hge; have heq : i = pairLag (SL.H p.1) p.2 := by omega
    dsimp only [Δ] at hΔi_pos; rw [heq] at hΔi_pos; linarith [hfp.2.2.1]
  have hpk_pos : 1 ≤ pk := by dsimp only [pk, pairPeakIdx]; simp only [hlag, ↓reduceIte]; omega
  have hpk_lt : pk < pairLag (SL.H p.1) p.2 := by
    dsimp only [pk, pairPeakIdx]; simp only [hlag, ↓reduceIte]
    have := lexMaxIdx_le (SL.H p.1) p.1.2.2 1 (pairLag (SL.H p.1) p.2 - 2); omega
  let I : Finset ℕ := Finset.Icc (min pk i) (max pk i)
  have hIne : I.Nonempty := ⟨i, Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩⟩
  obtain ⟨w, hwI, hw_min⟩ := exists_lexMin_finset (H := SL.H p.1) hr hIne
  have hwI' := Finset.mem_Icc.mp hwI
  have hw_le_s : Δ w ≤ Δ s := by
    by_cases hsw : s = w
    · rw [hsw]
    · have hlt := hw_min s (Finset.mem_Icc.mpr hs_seg) hsw
      dsimp only [Δ]; rcases hlt with h | ⟨h, _⟩ <;> linarith
  have hw1 : 1 ≤ w := le_trans (le_min hpk_pos hi_pos) hwI'.1
  have hw_lt : w < pairLag (SL.H p.1) p.2 := lt_of_le_of_lt hwI'.2 (max_lt hpk_lt hi_lt)
  have hΔw_pos : 0 < Δ w := sub_pos.mpr (hfp.2.2.2 w hw1 hw_lt)
  suffices hΔi_w : Δ i ≤ (1 + 1 / a) * Δ w + d by
    have hlam_pos : 0 ≤ 1 + 1 / a := by positivity
    nlinarith
  by_cases hwi : w = i
  · rw [hwi]
    have : 0 ≤ (1 / a) * Δ i := by positivity
    linarith
  · have hwpk : w ≠ pk := by
      intro heq
      have hlt_pk := hw_min i (Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩) (Ne.symm hwi)
      rw [heq] at hlt_pk
      have hpk_max : ∀ t : ℕ, 1 ≤ t → t < pairLag (SL.H p.1) p.2 → t ≠ pk →
          lexLt (SL.H p.1) p.1.2.2 (t : ℤ) (pk : ℤ) := fun t ht1 htlt htne => by
        have hspec := lexMaxIdx_spec (H := SL.H p.1) hr 1 (pairLag (SL.H p.1) p.2 - 2)
        have hpk_def : pk = 1 + lexMaxIdx (SL.H p.1) p.1.2.2 1 (pairLag (SL.H p.1) p.2 - 2) := by
          dsimp only [pk, pairPeakIdx]; simp only [hlag, ↓reduceIte]
        have h1 := hspec (t - 1) (by omega) (by omega)
        have hcast1 : (1 : ℤ) + ((t - 1 : ℕ) : ℤ) = (t : ℤ) := by omega
        have hcast2 : (1 : ℤ) + (lexMaxIdx (SL.H p.1) p.1.2.2 1 (pairLag (SL.H p.1) p.2 - 2) : ℤ) = (pk : ℤ) := by omega
        rwa [hcast1, hcast2] at h1
      exact lexLt_irrefl _ _ (pk : ℤ) (lexLt_trans hlt_pk (hpk_max i hi_pos hi_lt (Ne.symm (heq ▸ hwi))))
    -- Both `pk` and `i` lie on opposite sides of `w`, and every date between `w` and `pk` or `i` has rank `> w`!
    have hside_ge : ∀ (target : ℕ) (dir : ℤ), (dir = -1 ∨ dir = 1) →
        target ∈ I → (∃ s_t : ℕ, 1 ≤ s_t ∧ (w : ℤ) + dir * (s_t : ℤ) = (target : ℤ)) →
        ENNReal.ofReal (Δ target - Δ w) ≤
          sideRise (SL.H (liftShiftZ (w : ℤ) p.1)) (liftShiftZ (w : ℤ) p.1).2.2 dir := by
      intro target dir hdir htI ⟨s_t, hst1, hst_eq⟩
      unfold sideRise
      set d_w := firstLowerDist (SL.H (liftShiftZ (w : ℤ) p.1)) (liftShiftZ (w : ℤ) p.1).2.2 dir
      by_cases hd0 : d_w = 0
      · simp only [hd0, ↓reduceIte]; exact le_top
      · simp only [hd0, ↓reduceIte]
        have hd_gt : s_t < d_w := by
          by_contra hle; push Not at hle
          have hfirst := firstLowerDist_spec (rfl : firstLowerDist _ _ _ = d_w) (by omega)
          have hsh := (lexLt_shiftZ SL (w : ℤ) (dir * (d_w : ℤ)) 0 p.1).mp hfirst.1
          rw [zero_add] at hsh
          have htI' := Finset.mem_Icc.mp htI
          let t_d : ℕ := (dir * (d_w : ℤ) + (w : ℤ)).toNat
          have htd_cast : (t_d : ℤ) = dir * (d_w : ℤ) + (w : ℤ) := by rcases hdir with rfl | rfl <;> omega
          have htd_I : t_d ∈ I := Finset.mem_Icc.mpr (by rcases hdir with rfl | rfl <;> omega)
          have htd_ne : t_d ≠ w := by rcases hdir with rfl | rfl <;> omega
          have hmin := hw_min t_d htd_I htd_ne
          rw [htd_cast] at hmin
          exact lexLt_irrefl _ _ (w : ℤ) (lexLt_trans hmin hsh)
        refine le_iSup₂_of_le s_t (Finset.mem_Ioo.mpr ⟨by omega, hd_gt⟩) ?_
        rw [H_shiftZ, add_comm, hst_eq]; exact ENNReal.ofReal_le_ofReal (by dsimp only [Δ]; linarith)
    have hΔi_le_pk : Δ i ≤ Δ pk := by
      by_cases hipk : i = pk
      · rw [hipk]
      · have hspec := lexMaxIdx_spec (H := SL.H p.1) hr 1 (pairLag (SL.H p.1) p.2 - 2)
        have hpk_def : pk = 1 + lexMaxIdx (SL.H p.1) p.1.2.2 1 (pairLag (SL.H p.1) p.2 - 2) := by
          dsimp only [pk, pairPeakIdx]; simp only [hlag, ↓reduceIte]
        have h1 := hspec (i - 1) (by omega) (by omega)
        have hcast1 : (1 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) := by omega
        have hcast2 : (1 : ℤ) + (lexMaxIdx (SL.H p.1) p.1.2.2 1 (pairLag (SL.H p.1) p.2 - 2) : ℤ) = (pk : ℤ) := by omega
        rw [hcast1, hcast2] at h1
        dsimp only [Δ]
        rcases h1 with h | ⟨h, _⟩ <;> linarith
    have hbw_ge : ENNReal.ofReal (Δ i - Δ w) ≤ valleyRiseAt SL p.1 (w : ℤ) := by
      unfold valleyRiseAt valleySmallerRise
      rcases lt_or_gt_of_ne hwpk with hw_lt_pk | hpk_lt_w
      · have hi_lt_w : i < w := by omega
        exact le_min
          (hside_ge i (-1) (Or.inl rfl) (Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩) ⟨w - i, by omega, by omega⟩)
          ((ENNReal.ofReal_le_ofReal (by linarith)).trans
            (hside_ge pk 1 (Or.inr rfl) (Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩) ⟨pk - w, by omega, by omega⟩))
      · have hw_lt_i : w < i := by omega
        exact le_min
          ((ENNReal.ofReal_le_ofReal (by linarith)).trans
            (hside_ge pk (-1) (Or.inl rfl) (Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩) ⟨w - pk, by omega, by omega⟩))
          (hside_ge i 1 (Or.inr rfl) (Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩) ⟨i - w, by omega, by omega⟩)
    -- Since `valleyCount SL a d p = 0`, `w` is NOT counted!
    have hw_not_cnt : ¬ (ENNReal.ofReal d < valleyRiseAt SL p.1 (w : ℤ) ∧
        ENNReal.ofReal (Δ w) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (w : ℤ)) :=
      (valleyCountPred_eq_zero_iff SL _ a p).mp huncut w hw1 hw_lt
    have hcases : Δ i - Δ w ≤ d ∨ a * (Δ i - Δ w) < Δ w := by
      rw [not_and_or, not_lt, not_le] at hw_not_cnt
      rcases hw_not_cnt with hle_d | hlt_m
      · left
        have h1 : ENNReal.ofReal (Δ i - Δ w) ≤ ENNReal.ofReal d := hbw_ge.trans hle_d
        exact (ENNReal.ofReal_le_ofReal_iff hd).mp h1
      · right
        have h1 : ENNReal.ofReal (a * (Δ i - Δ w)) < ENNReal.ofReal (Δ w) := by
          rw [ENNReal.ofReal_mul (by linarith : 0 ≤ a)]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbw_ge bot_le) hlt_m
        exact (ENNReal.ofReal_lt_ofReal_iff hΔw_pos).mp h1
    exact (uncut_valley_shape_bound ha hd hΔw_pos.le le_rfl hcases).2.2

/-! ## 2. Shape-Bound Cutoff & Per-Block Operator Norm Bound -/

/-- Explicit cutoff `m_cut` above which a `(lam, A_add)` shape bound (`1 ≤ lam < 2`) on a
`C_B`-tight pair implies the greedy 1-separated block-norm bound with exponent `1 - κ`. -/
def shapeBlockCutoff (C_B A_add κ : ℝ) : ℝ :=
  let P : ℝ := (5 / 4 : ℝ) * C_B
  let A_step : ℝ := 2 * C_B * (6 * C_B ^ 2) ^ P
  max (max 4 (A_add / κ + 1)) (max (polyExpThresh A_step P (1 / 4)) 8)

/-- Per-block operator norm estimate from a `(lam, A_add)` shape bound (`R12` eq. (3) + `R07`):
reused for BOTH Exclusion 1 (all blocks) and Exclusion 2 (all ordinary blocks before `r_0` and
after `r_1`). -/
theorem ordinary_block_norm_of_shape {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {ctx : ArmBlockCtx SD} {x : LiftState Torus} (hx_orb : ctx.orb = x.1) (hx_H : ctx.H = SL.H x)
    (hCB6 : 6 ≤ ctx.C_B)
    (hstep : ∀ t : ℤ, (F.sec k_s).stepBound (ctx.orb t) ≤
      ctx.C_B * (2 + (min t.natAbs (t - (ctx.j : ℤ)).natAbs : ℝ)) ^ ctx.C_B)
    {lam A_add : ℝ} (hA_nn : 0 ≤ A_add)
    (hκ_le_quarter : ctx.κ ≤ 1 / 4) (hlam_le : lam ≤ 2 - 4 * ctx.κ)
    (hmcut_ge : shapeBlockCutoff ctx.C_B A_add ctx.κ ≤ ctx.m_cut)
    {a c : ℕ} (ha : a ≤ ctx.j) (hc : c ≤ ctx.j)
    (hcut : ctx.M_cut ≤ ctx.Δ a) (hdrop : ctx.Δ c ≤ ctx.Δ a - 1)
    (hfirst : ∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ a - 1 < ctx.Δ i)
    (hshape : ∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ i ≤ lam * ctx.Δ a + A_add) :
    ∀ i : ℕ, inSeg a c i → eucOpNorm (ctx.T a i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a) := by
  have hm_ge_mcut : ctx.m_cut ≤ ctx.Δ a :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hcut
  have hm_ge_shape : shapeBlockCutoff ctx.C_B A_add ctx.κ ≤ ctx.Δ a := hmcut_ge.trans hm_ge_mcut
  have hΔa_ge8 : 8 ≤ ctx.Δ a := (le_max_right _ _).trans ((le_max_right _ _).trans hm_ge_shape)
  have hA_le : A_add ≤ ctx.κ * ctx.Δ a := by
    have h1 : A_add / ctx.κ ≤ ctx.Δ a := by
      have := (le_max_right (4 : ℝ) (A_add / ctx.κ + 1)).trans ((le_max_left _ _).trans hm_ge_shape)
      linarith
    have := (div_le_iff₀ ctx.hκ_pos).mp h1; linarith
  have hhi : ∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ i ≤ (2 - (3 / 2 : ℝ) * ctx.κ) * ctx.Δ a := fun i hi hic => by
    have h1 := hshape i hi hic
    have h2 : lam * ctx.Δ a ≤ (2 - 4 * ctx.κ) * ctx.Δ a := mul_le_mul_of_nonneg_right hlam_le (by linarith)
    nlinarith [ctx.hκ_pos]
  have hmin_c : ∀ i : ℕ, inSeg a c i → ctx.Δ c ≤ ctx.Δ i := fun i hi => by
    by_cases hic : i = c
    · rw [hic]
    · exact hdrop.trans (hfirst i hi hic).le
  -- Bound `Δ c` from below using the single step from `c_prev` (adjacent to `c` inside `inSeg a c`)!
  have hlo : (3 / 2 : ℝ) * ctx.κ * ctx.Δ a ≤ ctx.Δ c := by
    have hac_ne : a ≠ c := fun h => by rw [h] at hdrop; linarith
    let c_prev : ℕ := if a < c then c - 1 else c + 1
    have hc_prev_in : inSeg a c c_prev := by dsimp only [inSeg, c_prev]; split_ifs <;> omega
    have hc_prev_ne : c_prev ≠ c := by dsimp only [c_prev]; split_ifs <;> omega
    have hc_prev_j : c_prev ≤ ctx.j := hc_prev_in.2.trans (max_le ha hc)
    have hΔprev_gt : ctx.Δ a - 1 < ctx.Δ c_prev := hfirst c_prev hc_prev_in hc_prev_ne
    have hΔprev_hi : ctx.Δ c_prev ≤ 2 * ctx.Δ a := by
      have := hhi c_prev hc_prev_in hc_prev_ne; nlinarith [ctx.hκ_pos]
    -- One-step height jump from `SL.H_step_le`:
    let t_step : ℕ := min c c_prev
    have ht_step_eq : (c_prev : ℤ) = (t_step : ℤ) + 1 ∧ (c : ℤ) = (t_step : ℤ) ∨
        (c : ℤ) = (t_step : ℤ) + 1 ∧ (c_prev : ℤ) = (t_step : ℤ) := by
      dsimp only [t_step, c_prev]; split_ifs <;> omega
    have hstep_H : |ctx.Δ c - ctx.Δ c_prev| ≤ Real.log (max 2 (2 * (F.sec k_s).stepBound (ctx.orb (t_step : ℤ)))) := by
      have h1 := SL.H_step_le x (t_step : ℤ)
      rw [← hx_orb, ← hx_H] at h1
      rcases ht_step_eq with ⟨hcp, hc0⟩ | ⟨hc1, hcp0⟩
      · have : |ctx.Δ c - ctx.Δ c_prev| = |ctx.H ((t_step : ℤ) + 1) - ctx.H (t_step : ℤ)| := by
          dsimp only [ArmBlockCtx.Δ]; rw [hcp, hc0, abs_sub_comm]; congr 1; ring
        rwa [this]
      · have : |ctx.Δ c - ctx.Δ c_prev| = |ctx.H ((t_step : ℤ) + 1) - ctx.H (t_step : ℤ)| := by
          dsimp only [ArmBlockCtx.Δ]; rw [hc1, hcp0]; congr 1; ring
        rwa [this]
    -- Bound `min t_step (j - t_step)` via `min c_prev (j - c_prev) + 1`!
    let d_prev : ℕ := min c_prev (ctx.j - c_prev)
    have hdt_le : min ((t_step : ℤ).natAbs : ℕ) (((t_step : ℤ) - (ctx.j : ℤ)).natAbs : ℕ) ≤ d_prev + 1 := by
      dsimp only [t_step, c_prev, d_prev]; split_ifs <;> omega
    have hd_rpow : (d_prev : ℝ) ^ (4 / 5 : ℝ) ≤ ctx.C_B * (2 * ctx.Δ a + ctx.C_B) := by
      have hd1 := ctx.hdepth c_prev hc_prev_j
      have hcast : min (c_prev : ℝ) ((ctx.j : ℝ) - (c_prev : ℝ)) = (d_prev : ℝ) := by
        dsimp only [d_prev]; rw [Nat.cast_min, Nat.cast_sub hc_prev_j]
      rw [hcast] at hd1
      have hdiv : (d_prev : ℝ) ^ (4 / 5 : ℝ) / ctx.C_B ≤ 2 * ctx.Δ a + ctx.C_B := by
        change _ ≤ ctx.Δ c_prev at hd1; linarith
      exact ((div_le_iff₀ (by linarith : 0 < ctx.C_B)).mp hdiv).trans_eq (by ring)
    have hbase_le : 2 + ((d_prev + 1 : ℕ) : ℝ) ≤ (6 * ctx.C_B ^ 2 * (2 + ctx.Δ a)) ^ (5 / 4 : ℝ) := by
      have h1 : 2 * ctx.Δ a + ctx.C_B ≤ ctx.C_B * (2 + ctx.Δ a) := by nlinarith
      have h2 : (d_prev : ℝ) ^ (4 / 5 : ℝ) ≤ ctx.C_B ^ 2 * (2 + ctx.Δ a) :=
        hd_rpow.trans (by nlinarith)
      have hd_le : (d_prev : ℝ) ≤ (ctx.C_B ^ 2 * (2 + ctx.Δ a)) ^ (5 / 4 : ℝ) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg d_prev) _) h2 (by norm_num : (0 : ℝ) ≤ 5 / 4)
        rw [← Real.rpow_mul (Nat.cast_nonneg d_prev), show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
        exact hpow
      have h6_ge : (6 : ℝ) ≤ (6 : ℝ) ^ (5 / 4 : ℝ) := by
        calc (6 : ℝ) = (6 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 6).symm
          _ ≤ (6 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hpow_ge1 : (1 : ℝ) ≤ (ctx.C_B ^ 2 * (2 + ctx.Δ a)) ^ (5 / 4 : ℝ) :=
        Real.one_le_rpow (by nlinarith) (by norm_num)
      have hsplit : (6 * ctx.C_B ^ 2 * (2 + ctx.Δ a)) ^ (5 / 4 : ℝ) =
          (6 : ℝ) ^ (5 / 4 : ℝ) * (ctx.C_B ^ 2 * (2 + ctx.Δ a)) ^ (5 / 4 : ℝ) := by
        rw [show 6 * ctx.C_B ^ 2 * (2 + ctx.Δ a) = 6 * (ctx.C_B ^ 2 * (2 + ctx.Δ a)) by ring,
          Real.mul_rpow (by norm_num) (by positivity)]
      push_cast; nlinarith
    have hstep_exp : max 2 (2 * (F.sec k_s).stepBound (ctx.orb (t_step : ℤ))) ≤ Real.exp ((1 / 4 : ℝ) * ctx.Δ a) := by
      have hst := hstep (t_step : ℤ)
      have hmin_cast : min (((t_step : ℤ).natAbs : ℕ) : ℝ) ((((t_step : ℤ) - (ctx.j : ℤ)).natAbs : ℕ) : ℝ) ≤
          ((d_prev + 1 : ℕ) : ℝ) := by rw [← Nat.cast_min]; exact_mod_cast hdt_le
      have hsb_le : 2 * (F.sec k_s).stepBound (ctx.orb (t_step : ℤ)) ≤
          2 * ctx.C_B * (6 * ctx.C_B ^ 2) ^ ((5 / 4 : ℝ) * ctx.C_B) * (2 + ctx.Δ a) ^ ((5 / 4 : ℝ) * ctx.C_B) := by
        calc 2 * (F.sec k_s).stepBound (ctx.orb (t_step : ℤ))
            ≤ 2 * (ctx.C_B * (2 + ((d_prev + 1 : ℕ) : ℝ)) ^ ctx.C_B) :=
              mul_le_mul_of_nonneg_left (hst.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith))) zero_le_two
          _ ≤ 2 * (ctx.C_B * ((6 * ctx.C_B ^ 2 * (2 + ctx.Δ a)) ^ (5 / 4 : ℝ)) ^ ctx.C_B) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hbase_le (by linarith)) (by linarith)) zero_le_two
          _ = 2 * ctx.C_B * (6 * ctx.C_B ^ 2 * (2 + ctx.Δ a)) ^ ((5 / 4 : ℝ) * ctx.C_B) := by
              rw [← Real.rpow_mul (by positivity), ← mul_assoc]
          _ = 2 * ctx.C_B * (6 * ctx.C_B ^ 2) ^ ((5 / 4 : ℝ) * ctx.C_B) * (2 + ctx.Δ a) ^ ((5 / 4 : ℝ) * ctx.C_B) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
      have hpoly := poly_le_exp_of_ge (A := 2 * ctx.C_B * (6 * ctx.C_B ^ 2) ^ ((5 / 4 : ℝ) * ctx.C_B))
        (P := (5 / 4 : ℝ) * ctx.C_B) (c := 1 / 4) (by positivity) (by positivity) (by norm_num)
        ((le_max_left _ _).trans ((le_max_right _ _).trans hm_ge_shape))
      refine max_le ?_ (hsb_le.trans hpoly)
      linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * ctx.Δ a)]
    have hlog_le : Real.log (max 2 (2 * (F.sec k_s).stepBound (ctx.orb (t_step : ℤ)))) ≤ (1 / 4 : ℝ) * ctx.Δ a := by
      calc Real.log (max 2 (2 * (F.sec k_s).stepBound (ctx.orb (t_step : ℤ))))
          ≤ Real.log (Real.exp ((1 / 4 : ℝ) * ctx.Δ a)) := Real.log_le_log (by positivity) hstep_exp
        _ = (1 / 4 : ℝ) * ctx.Δ a := Real.log_exp _
    have habs_le : ctx.Δ c_prev - ctx.Δ c ≤ (1 / 4 : ℝ) * ctx.Δ a := by
      have := (abs_le.mp (hstep_H.trans hlog_le)).1; linarith
    nlinarith
  exact block_norm_of_depth_bracket ha hc hcut hdrop hmin_c hfirst hhi hlo

/-- Build `HasArmBlockChain` on both arms of a `BaseGoodPairSet` pair whenever the `(lam, A_add)`
shape bound holds on every positive-depth date (`R12` Exclusion 1). -/
lemma hasArmBlockChain_of_shape_bound {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {ctx : ArmBlockCtx SD} {x : LiftState Torus} (hx_orb : ctx.orb = x.1) (hx_H : ctx.H = SL.H x)
    (hCB6 : 6 ≤ ctx.C_B)
    (hstep : ∀ t : ℤ, (F.sec k_s).stepBound (ctx.orb t) ≤
      ctx.C_B * (2 + (min t.natAbs (t - (ctx.j : ℤ)).natAbs : ℝ)) ^ ctx.C_B)
    {lam A_add : ℝ} (hA_nn : 0 ≤ A_add)
    (hκ_le_quarter : ctx.κ ≤ 1 / 4) (hlam_le : lam ≤ 2 - 4 * ctx.κ)
    (hmcut_ge : shapeBlockCutoff ctx.C_B A_add ctx.κ ≤ ctx.m_cut)
    (hshape_all : ∀ i : ℕ, i ≤ ctx.j → 0 < ctx.Δ i → ∀ s : ℕ, inSeg ctx.p i s → ctx.Δ i ≤ lam * ctx.Δ s + A_add)
    (isLeft : Bool) :
    HasArmBlockChain ctx.Δ ctx.T ctx.j ctx.p (if isLeft then 0 else ctx.j) ctx.κ ctx.M_cut := by
  have hbj : (if isLeft then 0 else ctx.j) ≤ ctx.j := by cases isLeft <;> simp
  refine hasArmBlockChain_of_greedy ctx hbj fun a c ha hc _ hcut hdrop hfirst => ?_
  have haj : a ≤ ctx.j := ha.2.trans (max_le ctx.hpj hbj)
  have hcj : c ≤ ctx.j := hc.2.trans (max_le haj hbj)
  refine ordinary_block_norm_of_shape SL hx_orb hx_H hCB6 hstep hA_nn hκ_le_quarter hlam_le hmcut_ge
    haj hcj hcut hdrop hfirst fun i hi hic => ?_
  have hij : i ≤ ctx.j := hi.2.trans (max_le haj hcj)
  have hΔa2 : 2 ≤ ctx.Δ a := ctx.M_cut_ge_two.trans hcut
  have hΔi_pos : 0 < ctx.Δ i := by linarith [hfirst i hi hic]
  have ha_in_pi : inSeg ctx.p i a := by dsimp only [inSeg] at ha hc hi ⊢; omega
  exact hshape_all i hij hΔi_pos a ha_in_pi

end

end SmallParameterStandardMap.TwoPeak.R18
