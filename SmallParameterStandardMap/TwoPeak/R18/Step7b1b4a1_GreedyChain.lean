module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b3b1_ArmRealMatch

@[expose] public section

/-!
# `R18` Step 7b1b4a: Greedy 1-Separated Block Chain & Asymptotic Target Decay/Bracket (`R07` L55–137)

1. `block_norm_of_depth_bracket`: derives `eucOpNorm (ctx.T a i) ≤ exp ((1 - κ) * Δ a)` on a
   single 1-separated running-minimum block `[a, c]` from the depth bracket
   `3/2 * κ * Δ a ≤ Δ c` and `Δ i ≤ (2 - 3/2 * κ) * Δ a` (`i ≠ c`).
2. `exists_greedy_largeBlockChain`: builds a monotone 1-separated `LargeBlockChain ctx` from `ctx.p`
   toward any target `b_end ≤ ctx.j` stopping at cutoff `M_stop ≥ ctx.M_cut` or when no drop of
   size `≥ 1` remains before `b_end`.
3. `arm_target_decay_and_bracket`: combines `LargeBlockPropData` up to `z = ch.b (Fin.last ch.K)`
   with one `HasScaleTransferDisks` + `single_block_holomorphic_error` step across `inSeg z r`
   (where `m_min ≤ Δ i ≤ (1 + ε / 4) * m_min`) to obtain real branch matching at `r`, exponential
   decay `norm2 ζ_r ≤ |t₀| * exp (-(1 - 16 ε) * m_min)`, and asymptotic bracket
   `|det2 (ctx.E r) ζ_r - t₀| ≤ (|t₀| + 2 * |t₀|^2) * exp (-3 ε * m_min)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Depth-Bracket Operator Norm Bound & Greedy 1-Separated Block Chain -/

/-- Sufficient depth-bracket criterion for the single-block operator-norm bound
`eucOpNorm (ctx.T a i) ≤ exp ((1 - κ) * Δ a)` on a 1-separated running-minimum block `[a, c]`. -/
lemma block_norm_of_depth_bracket {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {a c : ℕ} (ha : a ≤ ctx.j) (hc : c ≤ ctx.j)
    (hm_cut : ctx.M_cut ≤ ctx.Δ a) (hdrop : ctx.Δ c ≤ ctx.Δ a - 1)
    (hmin_c : ∀ i : ℕ, inSeg a c i → ctx.Δ c ≤ ctx.Δ i)
    (hfirst : ∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ a - 1 < ctx.Δ i)
    (hhi : ∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ i ≤ (2 - (3 / 2 : ℝ) * ctx.κ) * ctx.Δ a)
    (hlo : (3 / 2 : ℝ) * ctx.κ * ctx.Δ a ≤ ctx.Δ c) :
    ∀ i : ℕ, inSeg a c i → eucOpNorm (ctx.T a i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a) := by
  set m := ctx.Δ a
  have hm2 : 2 ≤ m := ctx.M_cut_ge_two.trans hm_cut
  have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two]
  have hCT_le_C5 : ctx.C_T ≤ ctx.C_5 := ctx.C_T_le_C_4.trans (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two])
  have hp4 : 12 * ctx.C_5 * (2 + m) ^ ctx.C_5 ≤ Real.exp ((ctx.κ / 2) * m) :=
    poly_le_exp_of_ge (by positivity) (by linarith) (half_pos ctx.hκ_pos) (ctx.M_cut_ge_p4.trans hm_cut)
  have he2_lt12 : Real.exp 2 ≤ 12 := by
    have h1 : Real.exp (1 : ℝ) ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos (1 : ℝ)]
  intro i hi
  have hij : i ≤ ctx.j := hi.2.trans (max_le ha hc)
  by_cases hic : i = c
  · rw [hic]
    have hT := ctx.htri ha hc (fun u hu1 hu2 => hmin_c u ⟨hu1, hu2⟩)
    have hΔc_nn : 0 ≤ ctx.Δ c := by nlinarith [ctx.hκ_pos]
    have hΔc_le : |ctx.Δ c| ≤ m := by rw [abs_of_nonneg hΔc_nn]; linarith
    have hpow : ctx.C_T * (2 + |ctx.Δ c|) ^ ctx.C_T ≤ Real.exp ((ctx.κ / 2) * m) := by
      have h1 : (2 + |ctx.Δ c|) ^ ctx.C_T ≤ (2 + m) ^ ctx.C_5 :=
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith [ctx.hCT])).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hCT_le_C5)
      calc ctx.C_T * (2 + |ctx.Δ c|) ^ ctx.C_T
          ≤ (12 * ctx.C_5) * (2 + m) ^ ctx.C_5 :=
            mul_le_mul (by linarith) h1 (by positivity) (by positivity)
        _ ≤ Real.exp ((ctx.κ / 2) * m) := hp4
    calc eucOpNorm (ctx.T a c)
        ≤ ctx.C_T * (2 + |ctx.Δ c|) ^ ctx.C_T * Real.exp (m + ctx.Δ c - 2 * ctx.Δ c) := hT
      _ ≤ Real.exp ((ctx.κ / 2) * m) * Real.exp (m - ctx.Δ c) := by
          rw [show m + ctx.Δ c - 2 * ctx.Δ c = m - ctx.Δ c by ring]
          exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((ctx.κ / 2) * m + (m - ctx.Δ c)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((1 - ctx.κ) * m) := Real.exp_le_exp.mpr (by linarith)
  · have hmin_i : ∀ u : ℕ, min a i ≤ u → u ≤ max a i → m - 1 ≤ ctx.Δ u := fun u hu1 hu2 => by
      have hu_ac : inSeg a c u := ⟨(min_le_min_left a hi.1).trans hu1 |>.trans_eq rfl |> fun _ => by
        dsimp only [inSeg] at hi; omega, by dsimp only [inSeg] at hi; omega⟩
      have huc : u ≠ c := by
        intro heq; rw [heq] at hu1 hu2; dsimp only [inSeg] at hi
        rcases le_total a c with hac | hca <;> omega
      exact (hfirst u hu_ac huc).le
    have hT := ctx.htri ha hij hmin_i
    have habs : |m - 1| ≤ m := by rw [abs_of_nonneg (by linarith)]; linarith
    have hpow : ctx.C_T * (2 + |m - 1|) ^ ctx.C_T * Real.exp 2 ≤ Real.exp ((ctx.κ / 2) * m) := by
      have h1 : (2 + |m - 1|) ^ ctx.C_T ≤ (2 + m) ^ ctx.C_5 :=
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith [ctx.hCT])).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hCT_le_C5)
      calc ctx.C_T * (2 + |m - 1|) ^ ctx.C_T * Real.exp 2
          = (ctx.C_T * Real.exp 2) * (2 + |m - 1|) ^ ctx.C_T := by ring
        _ ≤ (12 * ctx.C_5) * (2 + m) ^ ctx.C_5 :=
            mul_le_mul (by nlinarith [ctx.hCT]) h1 (by positivity) (by positivity)
        _ ≤ Real.exp ((ctx.κ / 2) * m) := hp4
    have hexp_split : Real.exp (m + ctx.Δ i - 2 * (m - 1)) = Real.exp 2 * Real.exp (ctx.Δ i - m) := by
      rw [← Real.exp_add]; congr 1; ring
    calc eucOpNorm (ctx.T a i)
        ≤ ctx.C_T * (2 + |m - 1|) ^ ctx.C_T * Real.exp (m + ctx.Δ i - 2 * (m - 1)) := hT
      _ = (ctx.C_T * (2 + |m - 1|) ^ ctx.C_T * Real.exp 2) * Real.exp (ctx.Δ i - m) := by rw [hexp_split]; ring
      _ ≤ Real.exp ((ctx.κ / 2) * m) * Real.exp (ctx.Δ i - m) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((ctx.κ / 2) * m + (ctx.Δ i - m)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((1 - ctx.κ) * m) := Real.exp_le_exp.mpr (by linarith [hhi i hi hic])

/-- Append one more 1-separated block `[ch.b (Fin.last ch.K), c]` to an existing `LargeBlockChain`
moving monotonically toward `b_end`. -/
def appendBlock {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} (ch : ArmBlockCtx.LargeBlockChain ctx)
    (c : ℕ) (hcj : c ≤ ctx.j)
    (hmono : ((∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) ∧ ch.b (Fin.last ch.K) ≤ c) ∨
             ((∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) ∧ c ≤ ch.b (Fin.last ch.K)))
    (hrun : ∀ i : ℕ, inSeg ctx.p c i → ctx.Δ c ≤ ctx.Δ i)
    (hdrop : ctx.Δ c ≤ ctx.Δ (ch.b (Fin.last ch.K)) - 1)
    (hnorm : ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) c i →
      eucOpNorm (ctx.T (ch.b (Fin.last ch.K)) i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b (Fin.last ch.K))))
    (hcut : ctx.M_cut ≤ ctx.Δ (ch.b (Fin.last ch.K))) :
    ArmBlockCtx.LargeBlockChain ctx where
  K := ch.K + 1
  b := fun r => if hr : r.val < ch.K + 1 then ch.b ⟨r.val, hr⟩ else c
  b_zero := by simp [ch.b_zero]
  b_le_j := fun r => by by_cases hr : r.val < ch.K + 1 <;> simp [hr, ch.b_le_j, hcj]
  monotone_arm := hmono.elim
    (fun ⟨hinc, hlc⟩ => Or.inl fun k => by
      have hk1 : k.castSucc.val < ch.K + 1 := by simp only [Fin.val_castSucc]; omega
      by_cases hk : k.val < ch.K
      · have hk2 : k.succ.val < ch.K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hk1, hk2, ↓reduceDIte]; exact hinc ⟨k.val, hk⟩
      · have hk2 : ¬ k.succ.val < ch.K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hk1, hk2, ↓reduceDIte]
        have hlast : (⟨k.castSucc.val, hk1⟩ : Fin (ch.K + 1)) = Fin.last ch.K :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        rwa [hlast])
    (fun ⟨hdec, hcl⟩ => Or.inr fun k => by
      have hk1 : k.castSucc.val < ch.K + 1 := by simp only [Fin.val_castSucc]; omega
      by_cases hk : k.val < ch.K
      · have hk2 : k.succ.val < ch.K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hk1, hk2, ↓reduceDIte]; exact hdec ⟨k.val, hk⟩
      · have hk2 : ¬ k.succ.val < ch.K + 1 := by simp only [Fin.val_succ]; omega
        simp only [hk1, hk2, ↓reduceDIte]
        have hlast : (⟨k.castSucc.val, hk1⟩ : Fin (ch.K + 1)) = Fin.last ch.K :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        rwa [hlast])
  running_min := fun r => by
    by_cases hr : r.val < ch.K + 1
    · simp only [hr, ↓reduceDIte]; exact ch.running_min ⟨r.val, hr⟩
    · simp only [hr, ↓reduceDIte]; exact hrun
  depth_drop := fun k => by
    have hk1 : k.castSucc.val < ch.K + 1 := by simp only [Fin.val_castSucc]; omega
    by_cases hk : k.val < ch.K
    · have hk2 : k.succ.val < ch.K + 1 := by simp only [Fin.val_succ]; omega
      simp only [hk1, hk2, ↓reduceDIte]; exact ch.depth_drop ⟨k.val, hk⟩
    · have hk2 : ¬ k.succ.val < ch.K + 1 := by simp only [Fin.val_succ]; omega
      simp only [hk1, hk2, ↓reduceDIte]
      have hlast : (⟨k.castSucc.val, hk1⟩ : Fin (ch.K + 1)) = Fin.last ch.K :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
      rwa [hlast]
  block_norm := fun k => by
    have hk1 : k.castSucc.val < ch.K + 1 := by simp only [Fin.val_castSucc]; omega
    by_cases hk : k.val < ch.K
    · have hk2 : k.succ.val < ch.K + 1 := by simp only [Fin.val_succ]; omega
      simp only [hk1, hk2, ↓reduceDIte]; exact ch.block_norm ⟨k.val, hk⟩
    · have hk2 : ¬ k.succ.val < ch.K + 1 := by simp only [Fin.val_succ]; omega
      simp only [hk1, hk2, ↓reduceDIte]
      have hlast : (⟨k.castSucc.val, hk1⟩ : Fin (ch.K + 1)) = Fin.last ch.K :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
      rwa [hlast]
  depth_ge_cut := fun k => by
    have hk1 : k.castSucc.val < ch.K + 1 := by simp only [Fin.val_castSucc]; omega
    simp only [hk1, ↓reduceDIte]
    by_cases hk : k.val < ch.K
    · exact ch.depth_ge_cut ⟨k.val, hk⟩
    · have hlast : (⟨k.castSucc.val, hk1⟩ : Fin (ch.K + 1)) = Fin.last ch.K :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
      rwa [hlast]

/-- Greedy construction of a monotone 1-separated `LargeBlockChain` from `ctx.p` toward any target
`b_end ≤ ctx.j`, stopping as soon as `ctx.Δ ≤ M_stop` or no further drop of size `≥ 1` exists before
`b_end`. -/
theorem exists_greedy_largeBlockChain {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (ctx : ArmBlockCtx SD) {b_end : ℕ} (hbj : b_end ≤ ctx.j)
    {M_stop : ℝ} (hM_stop : ctx.M_cut ≤ M_stop)
    (hblk : ∀ a c : ℕ, inSeg ctx.p b_end a → inSeg a b_end c →
      (∀ i : ℕ, inSeg ctx.p a i → ctx.Δ a ≤ ctx.Δ i) →
      ctx.M_cut ≤ ctx.Δ a → ctx.Δ c ≤ ctx.Δ a - 1 →
      (∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ a - 1 < ctx.Δ i) →
      ∀ i : ℕ, inSeg a c i → eucOpNorm (ctx.T a i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a)) :
    ∃ ch : ArmBlockCtx.LargeBlockChain ctx,
      (b_end ≤ ctx.p → ∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) ∧
      (ctx.p ≤ b_end → ∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) ∧
      inSeg ctx.p b_end (ch.b (Fin.last ch.K)) ∧
      (ctx.Δ (ch.b (Fin.last ch.K)) ≤ M_stop ∨
        ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) b_end i → ctx.Δ (ch.b (Fin.last ch.K)) - 1 < ctx.Δ i) := by
  classical
  -- Strong induction on the remaining distance `d` from `ch.b (Fin.last ch.K)` to `b_end`.
  have hstep : ∀ d : ℕ, ∀ ch : ArmBlockCtx.LargeBlockChain ctx,
      (b_end ≤ ctx.p → ∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) →
      (ctx.p ≤ b_end → ∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) →
      inSeg ctx.p b_end (ch.b (Fin.last ch.K)) →
      (if b_end ≤ ctx.p then ch.b (Fin.last ch.K) - b_end else b_end - ch.b (Fin.last ch.K)) ≤ d →
      ∃ ch' : ArmBlockCtx.LargeBlockChain ctx,
        (b_end ≤ ctx.p → ∀ k : Fin ch'.K, ch'.b k.succ ≤ ch'.b k.castSucc) ∧
        (ctx.p ≤ b_end → ∀ k : Fin ch'.K, ch'.b k.castSucc ≤ ch'.b k.succ) ∧
        inSeg ctx.p b_end (ch'.b (Fin.last ch'.K)) ∧
        (ctx.Δ (ch'.b (Fin.last ch'.K)) ≤ M_stop ∨
          ∀ i : ℕ, inSeg (ch'.b (Fin.last ch'.K)) b_end i → ctx.Δ (ch'.b (Fin.last ch'.K)) - 1 < ctx.Δ i) := by
    intro d
    induction d with
    | zero =>
      intro ch hdec hinc hseg hdist
      refine ⟨ch, hdec, hinc, hseg, Or.inr fun i hi => ?_⟩
      have heq : ch.b (Fin.last ch.K) = b_end := by
        dsimp only [inSeg] at hseg; split_ifs at hdist <;> omega
      have hieq : i = ch.b (Fin.last ch.K) := by
        dsimp only [inSeg] at hi; rw [heq, min_self, max_self] at hi; omega
      rw [hieq]; linarith
    | succ d ih =>
      intro ch hdec hinc hseg hdist
      set a := ch.b (Fin.last ch.K)
      by_cases hle : ctx.Δ a ≤ M_stop
      · exact ⟨ch, hdec, hinc, hseg, Or.inl hle⟩
      · push Not at hle
        have ha_cut : ctx.M_cut ≤ ctx.Δ a := hM_stop.trans hle.le
        by_cases hex : ∃ c : ℕ, inSeg a b_end c ∧ ctx.Δ c ≤ ctx.Δ a - 1
        · -- Pick the first `c` moving from `a` toward `b_end` where `Δ c ≤ Δ a - 1`.
          let S : Finset ℕ := (Finset.Icc (min a b_end) (max a b_end)).filter (fun c => ctx.Δ c ≤ ctx.Δ a - 1)
          have hS_ne : S.Nonempty := by
            rcases hex with ⟨c, hc1, hc2⟩
            exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hc1, hc2⟩⟩
          let c : ℕ := if b_end ≤ ctx.p then S.max' hS_ne else S.min' hS_ne
          have hc_mem : c ∈ S := by
            dsimp only [c]; split_ifs
            · exact Finset.max'_mem S hS_ne
            · exact Finset.min'_mem S hS_ne
          have hc_seg : inSeg a b_end c := Finset.mem_Icc.mp (Finset.mem_filter.mp hc_mem).1
          have hc_drop : ctx.Δ c ≤ ctx.Δ a - 1 := (Finset.mem_filter.mp hc_mem).2
          have hc_ne : c ≠ a := fun heq => by rw [heq] at hc_drop; linarith
          have hc_j : c ≤ ctx.j := hc_seg.2.trans (max_le (ch.b_le_j (Fin.last ch.K)) hbj)
          have hc_pseg : inSeg ctx.p b_end c := by
            dsimp only [inSeg] at hseg hc_seg ⊢; omega
          have hc_first : ∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ a - 1 < ctx.Δ i := fun i hi hic => by
            by_contra hle'
            push Not at hle'
            have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by
              dsimp only [inSeg] at hseg hc_seg hi ⊢; omega), hle'⟩
            dsimp only [inSeg] at hseg hc_seg hi
            by_cases hdir : b_end ≤ ctx.p
            · have hle_c : i ≤ c := by simp only [c, hdir, ↓reduceIte]; exact Finset.le_max' S i hi_mem
              omega
            · have hc_le : c ≤ i := by simp only [c, hdir, ↓reduceIte]; exact Finset.min'_le S i hi_mem
              omega
          have hc_run : ∀ i : ℕ, inSeg ctx.p c i → ctx.Δ c ≤ ctx.Δ i := fun i hi => by
            by_cases hi_pa : inSeg ctx.p a i
            · exact hc_drop.trans (by linarith [ch.running_min (Fin.last ch.K) i hi_pa])
            · by_cases hic : i = c
              · rw [hic]
              · have hi_ac : inSeg a c i := by dsimp only [inSeg] at hseg hc_seg hi hi_pa ⊢; omega
                exact hc_drop.trans (hc_first i hi_ac hic).le
          have hc_norm := hblk a c hseg hc_seg (ch.running_min (Fin.last ch.K)) ha_cut hc_drop hc_first
          have hmono_new : ((∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) ∧ a ≤ c) ∨
              ((∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) ∧ c ≤ a) := by
            dsimp only [inSeg] at hseg hc_seg
            by_cases hdir : b_end ≤ ctx.p
            · exact Or.inr ⟨hdec hdir, by omega⟩
            · exact Or.inl ⟨hinc (by omega), by omega⟩
          let ch1 := appendBlock ch c hc_j hmono_new hc_run hc_drop hc_norm ha_cut
          have hch1_last : ch1.b (Fin.last ch1.K) = c := by simp [ch1, appendBlock]
          have hdec1 : b_end ≤ ctx.p → ∀ k : Fin ch1.K, ch1.b k.succ ≤ ch1.b k.castSucc := fun hdir k => by
            rcases ch1.monotone_arm with hinc' | hdec'
            · exfalso
              let kL : Fin ch1.K := ⟨ch.K, Nat.lt_succ_self ch.K⟩
              have h1 := hinc' kL
              have h2 : ch1.b kL.castSucc = a := by
                change (if hr : ch.K < ch.K + 1 then ch.b ⟨ch.K, hr⟩ else c) = a
                simp [a, Fin.last]
              have h3 : ch1.b kL.succ = c := by
                change (if hr : ch.K + 1 < ch.K + 1 then ch.b ⟨ch.K + 1, hr⟩ else c) = c
                simp
              rw [h2, h3] at h1; dsimp only [inSeg] at hseg hc_seg; omega
            · exact hdec' k
          have hinc1 : ctx.p ≤ b_end → ∀ k : Fin ch1.K, ch1.b k.castSucc ≤ ch1.b k.succ := fun hdir k => by
            rcases ch1.monotone_arm with hinc' | hdec'
            · exact hinc' k
            · exfalso
              let kL : Fin ch1.K := ⟨ch.K, Nat.lt_succ_self ch.K⟩
              have h1 := hdec' kL
              have h2 : ch1.b kL.castSucc = a := by
                change (if hr : ch.K < ch.K + 1 then ch.b ⟨ch.K, hr⟩ else c) = a
                simp [a, Fin.last]
              have h3 : ch1.b kL.succ = c := by
                change (if hr : ch.K + 1 < ch.K + 1 then ch.b ⟨ch.K + 1, hr⟩ else c) = c
                simp
              rw [h2, h3] at h1; dsimp only [inSeg] at hseg hc_seg; omega
          have hdist1 : (if b_end ≤ ctx.p then ch1.b (Fin.last ch1.K) - b_end else b_end - ch1.b (Fin.last ch1.K)) ≤ d := by
            rw [hch1_last]; dsimp only [inSeg] at hseg hc_seg; split_ifs at hdist ⊢ <;> omega
          exact ih ch1 hdec1 hinc1 (hch1_last ▸ hc_pseg) hdist1
        · refine ⟨ch, hdec, hinc, hseg, Or.inr fun i hi => ?_⟩
          by_contra hle'; push Not at hle'; exact hex ⟨i, hi, hle'⟩
  -- Start from the trivial length-0 chain anchored at `ctx.p`.
  let ch0 : ArmBlockCtx.LargeBlockChain ctx :=
    { K := 0
      b := fun _ => ctx.p
      b_zero := rfl
      b_le_j := fun _ => ctx.hpj
      monotone_arm := Or.inl fun k => absurd k.isLt (by omega)
      running_min := fun _ i hi => by
        dsimp only [inSeg] at hi; rw [min_self, max_self] at hi; rw [show i = ctx.p by omega]
      depth_drop := fun k => absurd k.isLt (by omega)
      block_norm := fun k => absurd k.isLt (by omega)
      depth_ge_cut := fun k => absurd k.isLt (by omega) }
  exact hstep (if b_end ≤ ctx.p then ctx.p - b_end else b_end - ctx.p) ch0
    (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k)
    ⟨min_le_left _ _, le_max_left _ _⟩ le_rfl

/-- Continue an existing monotone 1-separated `LargeBlockChain` greedily from its last endpoint
toward `b_end`, stopping as soon as `ctx.Δ ≤ M_stop` or no further drop of size `≥ 1` exists. -/
theorem exists_greedy_largeBlockChain_from {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (ctx : ArmBlockCtx SD) {b_end : ℕ} (hbj : b_end ≤ ctx.j)
    {M_stop : ℝ} (hM_stop : ctx.M_cut ≤ M_stop)
    (ch0 : ArmBlockCtx.LargeBlockChain ctx)
    (hdec0 : b_end ≤ ctx.p → ∀ k : Fin ch0.K, ch0.b k.succ ≤ ch0.b k.castSucc)
    (hinc0 : ctx.p ≤ b_end → ∀ k : Fin ch0.K, ch0.b k.castSucc ≤ ch0.b k.succ)
    (hseg0 : inSeg ctx.p b_end (ch0.b (Fin.last ch0.K)))
    (hblk : ∀ a c : ℕ, inSeg (ch0.b (Fin.last ch0.K)) b_end a → inSeg a b_end c →
      (∀ i : ℕ, inSeg ctx.p a i → ctx.Δ a ≤ ctx.Δ i) →
      M_stop < ctx.Δ a → ctx.Δ c ≤ ctx.Δ a - 1 →
      (∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ a - 1 < ctx.Δ i) →
      ∀ i : ℕ, inSeg a c i → eucOpNorm (ctx.T a i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a)) :
    ∃ ch : ArmBlockCtx.LargeBlockChain ctx,
      (b_end ≤ ctx.p → ∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) ∧
      (ctx.p ≤ b_end → ∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) ∧
      inSeg ctx.p b_end (ch.b (Fin.last ch.K)) ∧
      (ctx.Δ (ch.b (Fin.last ch.K)) ≤ M_stop ∨
        ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) b_end i → ctx.Δ (ch.b (Fin.last ch.K)) - 1 < ctx.Δ i) := by
  classical
  set start := ch0.b (Fin.last ch0.K)
  have hstep : ∀ d : ℕ, ∀ ch : ArmBlockCtx.LargeBlockChain ctx,
      (b_end ≤ ctx.p → ∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) →
      (ctx.p ≤ b_end → ∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) →
      inSeg start b_end (ch.b (Fin.last ch.K)) →
      (if b_end ≤ ctx.p then ch.b (Fin.last ch.K) - b_end else b_end - ch.b (Fin.last ch.K)) ≤ d →
      ∃ ch' : ArmBlockCtx.LargeBlockChain ctx,
        (b_end ≤ ctx.p → ∀ k : Fin ch'.K, ch'.b k.succ ≤ ch'.b k.castSucc) ∧
        (ctx.p ≤ b_end → ∀ k : Fin ch'.K, ch'.b k.castSucc ≤ ch'.b k.succ) ∧
        inSeg ctx.p b_end (ch'.b (Fin.last ch'.K)) ∧
        (ctx.Δ (ch'.b (Fin.last ch'.K)) ≤ M_stop ∨
          ∀ i : ℕ, inSeg (ch'.b (Fin.last ch'.K)) b_end i → ctx.Δ (ch'.b (Fin.last ch'.K)) - 1 < ctx.Δ i) := by
    intro d
    induction d with
    | zero =>
      intro ch hdec hinc hseg hdist
      have hpseg : inSeg ctx.p b_end (ch.b (Fin.last ch.K)) := by
        dsimp only [inSeg] at hseg0 hseg ⊢; omega
      refine ⟨ch, hdec, hinc, hpseg, Or.inr fun i hi => ?_⟩
      have heq : ch.b (Fin.last ch.K) = b_end := by
        dsimp only [inSeg] at hseg0 hseg; split_ifs at hdist <;> omega
      have hieq : i = ch.b (Fin.last ch.K) := by
        dsimp only [inSeg] at hi; rw [heq, min_self, max_self] at hi; omega
      rw [hieq]; linarith
    | succ d ih =>
      intro ch hdec hinc hseg hdist
      set a := ch.b (Fin.last ch.K)
      have hpseg_a : inSeg ctx.p b_end a := by dsimp only [inSeg] at hseg0 hseg ⊢; omega
      by_cases hle : ctx.Δ a ≤ M_stop
      · exact ⟨ch, hdec, hinc, hpseg_a, Or.inl hle⟩
      · push Not at hle
        have ha_cut : ctx.M_cut ≤ ctx.Δ a := hM_stop.trans hle.le
        by_cases hex : ∃ c : ℕ, inSeg a b_end c ∧ ctx.Δ c ≤ ctx.Δ a - 1
        · let S : Finset ℕ := (Finset.Icc (min a b_end) (max a b_end)).filter (fun c => ctx.Δ c ≤ ctx.Δ a - 1)
          have hS_ne : S.Nonempty := by
            rcases hex with ⟨c, hc1, hc2⟩
            exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hc1, hc2⟩⟩
          let c : ℕ := if b_end ≤ ctx.p then S.max' hS_ne else S.min' hS_ne
          have hc_mem : c ∈ S := by
            dsimp only [c]; split_ifs
            · exact Finset.max'_mem S hS_ne
            · exact Finset.min'_mem S hS_ne
          have hc_seg : inSeg a b_end c := Finset.mem_Icc.mp (Finset.mem_filter.mp hc_mem).1
          have hc_drop : ctx.Δ c ≤ ctx.Δ a - 1 := (Finset.mem_filter.mp hc_mem).2
          have hca_ne : c ≠ a := fun heq => by rw [heq] at hc_drop; linarith
          have hc_first : ∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ a - 1 < ctx.Δ i := fun i hi hic => by
            by_contra hle'; push Not at hle'
            have hi_ab : inSeg a b_end i := by dsimp only [inSeg] at hi hc_seg ⊢; omega
            have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hi_ab, hle'⟩
            dsimp only [c] at hi hic hc_seg
            split_ifs at hi hic hc_seg with hdir
            · have hle_max := Finset.le_max' S i hiS
              dsimp only [inSeg] at hseg0 hseg hi hc_seg; omega
            · have hmin_le := Finset.min'_le S i hiS
              dsimp only [inSeg] at hseg0 hseg hi hc_seg; omega
          have hc_run : ∀ i : ℕ, inSeg ctx.p c i → ctx.Δ c ≤ ctx.Δ i := fun i hi => by
            by_cases hia : inSeg ctx.p a i
            · exact hc_drop.trans (by linarith [ch.running_min (Fin.last ch.K) i hia])
            · have hiac : inSeg a c i := by dsimp only [inSeg] at hseg0 hseg hc_seg hi hia ⊢; omega
              by_cases hic : i = c
              · rw [hic]
              · exact hc_drop.trans (hc_first i hiac hic).le
          have hcj : c ≤ ctx.j := hc_seg.2.trans (max_le (ch.b_le_j (Fin.last ch.K)) hbj)
          have hmono1 : ((∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) ∧ a ≤ c) ∨
              ((∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) ∧ c ≤ a) := by
            by_cases hdir : b_end ≤ ctx.p
            · exact Or.inr ⟨hdec hdir, by dsimp only [inSeg] at hseg0 hseg hc_seg; omega⟩
            · exact Or.inl ⟨hinc (by omega), by dsimp only [inSeg] at hseg0 hseg hc_seg; omega⟩
          have hc_norm := hblk a c hseg hc_seg (ch.running_min (Fin.last ch.K)) hle hc_drop hc_first
          let ch1 := appendBlock ch c hcj hmono1 hc_run hc_drop hc_norm ha_cut
          have hch1_last : ch1.b (Fin.last ch1.K) = c := by
            change (if hr : ch.K + 1 < ch.K + 1 then ch.b ⟨ch.K + 1, hr⟩ else c) = c; simp
          have hc_sseg : inSeg start b_end c := by dsimp only [inSeg] at hseg0 hseg hc_seg ⊢; omega
          have hdec1 : b_end ≤ ctx.p → ∀ k : Fin ch1.K, ch1.b k.succ ≤ ch1.b k.castSucc := fun hdir k => by
            rcases ch1.monotone_arm with hinc' | hdec'
            · exfalso
              let kL : Fin ch1.K := ⟨ch.K, Nat.lt_succ_self ch.K⟩
              have h1 := hinc' kL
              have h2 : ch1.b kL.castSucc = a := by
                change (if hr : ch.K < ch.K + 1 then ch.b ⟨ch.K, hr⟩ else c) = a; simp [a, Fin.last]
              have h3 : ch1.b kL.succ = c := by
                change (if hr : ch.K + 1 < ch.K + 1 then ch.b ⟨ch.K + 1, hr⟩ else c) = c; simp
              rw [h2, h3] at h1; dsimp only [inSeg] at hseg0 hseg hc_seg; omega
            · exact hdec' k
          have hinc1 : ctx.p ≤ b_end → ∀ k : Fin ch1.K, ch1.b k.castSucc ≤ ch1.b k.succ := fun hdir k => by
            rcases ch1.monotone_arm with hinc' | hdec'
            · exact hinc' k
            · exfalso
              let kL : Fin ch1.K := ⟨ch.K, Nat.lt_succ_self ch.K⟩
              have h1 := hdec' kL
              have h2 : ch1.b kL.castSucc = a := by
                change (if hr : ch.K < ch.K + 1 then ch.b ⟨ch.K, hr⟩ else c) = a; simp [a, Fin.last]
              have h3 : ch1.b kL.succ = c := by
                change (if hr : ch.K + 1 < ch.K + 1 then ch.b ⟨ch.K + 1, hr⟩ else c) = c; simp
              rw [h2, h3] at h1; dsimp only [inSeg] at hseg0 hseg hc_seg; omega
          have hdist1 : (if b_end ≤ ctx.p then ch1.b (Fin.last ch1.K) - b_end else b_end - ch1.b (Fin.last ch1.K)) ≤ d := by
            rw [hch1_last]; dsimp only [inSeg] at hseg0 hseg hc_seg; split_ifs at hdist ⊢ <;> omega
          exact ih ch1 hdec1 hinc1 (hch1_last ▸ hc_sseg) hdist1
        · refine ⟨ch, hdec, hinc, hpseg_a, Or.inr fun i hi => ?_⟩
          by_contra hle'; push Not at hle'; exact hex ⟨i, hi, hle'⟩
  exact hstep (if b_end ≤ ctx.p then start - b_end else b_end - start) ch0 hdec0 hinc0
    ⟨min_le_left _ _, le_max_left _ _⟩ le_rfl

/-- Existence of a 1-separated monotone running-minimum block chain from `p` toward `b_end`
stopping at `≤ M_cut` or when no further drop of size `≥ 1` exists before `b_end`.
Covers both purely greedy chains (`R12` Exclusion 1) and chains with an exceptional block
(`R12` Exclusion 2, eq. (5)). -/
def HasArmBlockChain (Δ : ℕ → ℝ) (T : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (j p b_end : ℕ) (κ M_cut : ℝ) : Prop :=
  ∃ (K : ℕ) (b : Fin (K + 1) → ℕ),
    b 0 = p ∧
    (∀ r, b r ≤ j) ∧
    (b_end ≤ p → ∀ k : Fin K, b k.succ ≤ b k.castSucc) ∧
    (p ≤ b_end → ∀ k : Fin K, b k.castSucc ≤ b k.succ) ∧
    inSeg p b_end (b (Fin.last K)) ∧
    (∀ r, ∀ i : ℕ, inSeg p (b r) i → Δ (b r) ≤ Δ i) ∧
    (∀ k : Fin K, Δ (b k.succ) ≤ Δ (b k.castSucc) - 1) ∧
    (∀ k : Fin K, ∀ i : ℕ, inSeg (b k.castSucc) (b k.succ) i →
      eucOpNorm (T (b k.castSucc) i) ≤ Real.exp ((1 - κ) * Δ (b k.castSucc))) ∧
    (∀ k : Fin K, M_cut ≤ Δ (b k.castSucc)) ∧
    (Δ (b (Fin.last K)) ≤ M_cut ∨
      ∀ i : ℕ, inSeg (b (Fin.last K)) b_end i → Δ (b (Fin.last K)) - 1 < Δ i)

/-- Raising the cutoff `M_cut ≤ M_stop` preserves `HasArmBlockChain` by truncating the chain at
the first index where `Δ ≤ M_stop`. -/
theorem HasArmBlockChain.mono_cutoff {Δ : ℕ → ℝ} {T : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {j p b_end : ℕ} {κ M_cut M_stop : ℝ}
    (h : HasArmBlockChain Δ T j p b_end κ M_cut) (hM : M_cut ≤ M_stop) :
    HasArmBlockChain Δ T j p b_end κ M_stop := by
  classical
  rcases h with ⟨K, b, hb0, hbj, hdec, hinc, hseg, hrun, hdrop, hnorm, hcut, hstop⟩
  let S : Finset (Fin (K + 1)) := Finset.univ.filter (fun r => Δ (b r) ≤ M_stop)
  by_cases hSne : S.Nonempty
  · let r0 : Fin (K + 1) := S.min' hSne
    have hr0_le : Δ (b r0) ≤ M_stop := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt_gt : ∀ r : Fin (K + 1), r.val < r0.val → M_stop < Δ (b r) := fun r hr => by
      by_contra hle; push Not at hle
      have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have := Finset.min'_le S r hmem
      exact absurd hr (not_lt.mpr this)
    let K' : ℕ := r0.val
    let emb : Fin (K' + 1) → Fin (K + 1) := fun r => ⟨r.val, by omega⟩
    have hseg_r0 : inSeg p b_end (b r0) := by
      have hmono_le : ∀ r : Fin (K + 1), (b_end ≤ p → b (Fin.last K) ≤ b r ∧ b r ≤ p) ∧
          (p ≤ b_end → p ≤ b r ∧ b r ≤ b (Fin.last K)) := fun r => by
        constructor
        · intro hdir
          have hstep_dec : ∀ m : ℕ, ∀ hm : m ≤ K, b ⟨m, Nat.lt_succ_of_le hm⟩ ≤ p := by
            intro m; induction m with
            | zero => intro _; rw [show (⟨0, _⟩ : Fin (K + 1)) = 0 from rfl, hb0]
            | succ m ih =>
              intro hm
              have h1 := hdec hdir ⟨m, by omega⟩
              exact h1.trans (ih (by omega))
          have hstep_end : ∀ m : ℕ, ∀ hm : m ≤ K, b (Fin.last K) ≤ b ⟨K - m, by omega⟩ := by
            intro m; induction m with
            | zero => intro _; simp [Fin.last]
            | succ m ih =>
              intro hm
              have h1 := hdec hdir ⟨K - (m + 1), by omega⟩
              have h2 : (⟨K - (m + 1), by omega⟩ : Fin K).succ = ⟨K - m, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [h2] at h1
              exact (ih (by omega)).trans h1
          refine ⟨?_, hstep_dec r.val (Nat.le_of_lt_succ r.isLt)⟩
          have hsub := hstep_end (K - r.val) (Nat.sub_le _ _)
          have heq : (⟨K - (K - r.val), by omega⟩ : Fin (K + 1)) = r := Fin.ext (by dsimp; omega)
          rwa [heq] at hsub
        · intro hdir
          have hstep_inc : ∀ m : ℕ, ∀ hm : m ≤ K, p ≤ b ⟨m, Nat.lt_succ_of_le hm⟩ := by
            intro m; induction m with
            | zero => intro _; rw [show (⟨0, _⟩ : Fin (K + 1)) = 0 from rfl, hb0]
            | succ m ih =>
              intro hm
              have h1 := hinc hdir ⟨m, by omega⟩
              exact (ih (by omega)).trans h1
          have hstep_end : ∀ m : ℕ, ∀ hm : m ≤ K, b ⟨K - m, by omega⟩ ≤ b (Fin.last K) := by
            intro m; induction m with
            | zero => intro _; simp [Fin.last]
            | succ m ih =>
              intro hm
              have h1 := hinc hdir ⟨K - (m + 1), by omega⟩
              have h2 : (⟨K - (m + 1), by omega⟩ : Fin K).succ = ⟨K - m, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [h2] at h1
              exact h1.trans (ih (by omega))
          refine ⟨hstep_inc r.val (Nat.le_of_lt_succ r.isLt), ?_⟩
          have hsub := hstep_end (K - r.val) (Nat.sub_le _ _)
          have heq : (⟨K - (K - r.val), by omega⟩ : Fin (K + 1)) = r := Fin.ext (by dsimp; omega)
          rwa [heq] at hsub
      rcases le_total b_end p with hdir | hdir
      · have h1 := (hmono_le r0).1 hdir; dsimp only [inSeg] at hseg ⊢; omega
      · have h1 := (hmono_le r0).2 hdir; dsimp only [inSeg] at hseg ⊢; omega
    refine ⟨K', fun r => b (emb r), ?_, fun r => hbj (emb r),
      fun hdir k => hdec hdir ⟨k.val, by omega⟩, fun hdir k => hinc hdir ⟨k.val, by omega⟩,
      ?_, fun r => hrun (emb r), fun k => hdrop ⟨k.val, by omega⟩, fun k => hnorm ⟨k.val, by omega⟩,
      fun k => (hlt_gt (emb k.castSucc) k.isLt).le, Or.inl ?_⟩
    · exact hb0
    · dsimp only; have hlast : emb (Fin.last K') = r0 := Fin.ext rfl
      rw [hlast]; exact hseg_r0
    · dsimp only; have hlast : emb (Fin.last K') = r0 := Fin.ext rfl
      rw [hlast]; exact hr0_le
  · refine ⟨K, b, hb0, hbj, hdec, hinc, hseg, hrun, hdrop, hnorm, fun k => ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      exact hSne ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩⟩
    · rcases hstop with hle | hno
      · exact Or.inl (hle.trans hM)
      · exact Or.inr hno

/-- Convert `HasArmBlockChain` on `ctx` into an `ArmBlockCtx.LargeBlockChain ctx`. -/
theorem HasArmBlockChain.toLargeBlockChain {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (ctx : ArmBlockCtx SD) {b_end : ℕ}
    (h : HasArmBlockChain ctx.Δ ctx.T ctx.j ctx.p b_end ctx.κ ctx.M_cut) :
    ∃ ch : ArmBlockCtx.LargeBlockChain ctx,
      (b_end ≤ ctx.p → ∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) ∧
      (ctx.p ≤ b_end → ∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) ∧
      inSeg ctx.p b_end (ch.b (Fin.last ch.K)) ∧
      (ctx.Δ (ch.b (Fin.last ch.K)) ≤ ctx.M_cut ∨
        ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) b_end i → ctx.Δ (ch.b (Fin.last ch.K)) - 1 < ctx.Δ i) := by
  rcases h with ⟨K, b, hb0, hbj, hdec, hinc, hseg, hrun, hdrop, hnorm, hcut, hstop⟩
  let ch : ArmBlockCtx.LargeBlockChain ctx :=
    { K := K
      b := b
      b_zero := hb0
      b_le_j := hbj
      monotone_arm := (le_total ctx.p b_end).elim (fun h1 => Or.inl (hinc h1)) (fun h2 => Or.inr (hdec h2))
      running_min := hrun
      depth_drop := hdrop
      block_norm := hnorm
      depth_ge_cut := hcut }
  exact ⟨ch, hdec, hinc, hseg, hstop⟩

/-- Build `HasArmBlockChain` from a `LargeBlockChain ctx` stopping at `ctx.M_cut`. -/
theorem hasArmBlockChain_of_largeBlockChain {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (ctx : ArmBlockCtx SD) {b_end : ℕ} (ch : ArmBlockCtx.LargeBlockChain ctx)
    (hdec : b_end ≤ ctx.p → ∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc)
    (hinc : ctx.p ≤ b_end → ∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ)
    (hseg : inSeg ctx.p b_end (ch.b (Fin.last ch.K)))
    (hstop : ctx.Δ (ch.b (Fin.last ch.K)) ≤ ctx.M_cut ∨
      ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) b_end i → ctx.Δ (ch.b (Fin.last ch.K)) - 1 < ctx.Δ i) :
    HasArmBlockChain ctx.Δ ctx.T ctx.j ctx.p b_end ctx.κ ctx.M_cut :=
  ⟨ch.K, ch.b, ch.b_zero, ch.b_le_j, hdec, hinc, hseg, ch.running_min, ch.depth_drop,
    ch.block_norm, ch.depth_ge_cut, hstop⟩

/-- Build `HasArmBlockChain` from the greedy 1-separated block-norm hypothesis (`R12` Exclusion 1). -/
theorem hasArmBlockChain_of_greedy {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (ctx : ArmBlockCtx SD) {b_end : ℕ} (hbj : b_end ≤ ctx.j)
    (hblk : ∀ a c : ℕ, inSeg ctx.p b_end a → inSeg a b_end c →
      (∀ i : ℕ, inSeg ctx.p a i → ctx.Δ a ≤ ctx.Δ i) →
      ctx.M_cut ≤ ctx.Δ a → ctx.Δ c ≤ ctx.Δ a - 1 →
      (∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ a - 1 < ctx.Δ i) →
      ∀ i : ℕ, inSeg a c i → eucOpNorm (ctx.T a i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a)) :
    HasArmBlockChain ctx.Δ ctx.T ctx.j ctx.p b_end ctx.κ ctx.M_cut := by
  obtain ⟨ch, hdec, hinc, hseg, hstop⟩ := exists_greedy_largeBlockChain ctx hbj le_rfl hblk
  exact hasArmBlockChain_of_largeBlockChain ctx ch hdec hinc hseg hstop

end

end SmallParameterStandardMap.TwoPeak.R18
