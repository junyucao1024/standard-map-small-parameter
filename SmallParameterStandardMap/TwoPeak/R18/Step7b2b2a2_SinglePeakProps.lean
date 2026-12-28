module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b1a3_NodeGermMatch
public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b2a1_RecenterMeas

@[expose] public section

/-!
# `R18` Step 7b2b2a2: Single-Peak `S_t` Invariance & Fixed-`τ` Analytic Germ Matching (`R07` L147–159)

Combines `Step7b2b1b_MultiCopyCoupling`, `Step7b2b2a1_RecenterMeas`, and `Step7b2b1a3_NodeGermMatch`
to prove on the `GermIndSpace` selection limit `CS`:
1. `SinglePeakArmHyp.toHighGoodFamily`: refines `toGoodFamily` to include `J_seq n ≤ pairHeight`.
2. `stage_end_tendsto_of_goodEndRec`: extracts all endpoint coordinate limits and `hp_top`/`hjp_top`/`hΔp_top`
   divergence along any `SinglePeakGoodPair` sequence converging in `EndRecSpace` to `e ∈ GoodEndRecSet`.
3. `singlePeak_stable_inv_all`: proves exact `S_τ` recentering validity and date-invariant pair-law
   invariance on `CS` for EVERY `τ : ℝ` (via `N = 1` multi-copy coupling and `k' → ∞`).
4. `singlePeak_fixed_tau_germ_match`: on each indicator stratum `Ω_good k` (`|τ| < r_k`), proves
   `0 < g.1`, two-sided `CanonRecenterValid`, `(evalGerm g τ).det = 1`, and `L(τ)`-transport of
   both `E` and `Y` almost surely (via `N = armShearDeg κ + 2` multi-copy coupling and `k' → ∞`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. High-Excursion Good Family & Deterministic Endpoint Extraction -/

private lemma lexMaxIdx_H_ge_uncond (H r : ℤ → ℝ) (a : ℤ) :
    ∀ (n i : ℕ), i ≤ n → H (a + (i : ℤ)) ≤ H (a + (lexMaxIdx H r a n : ℤ))
  | 0, i, hi => by rw [Nat.eq_zero_of_le_zero hi]; exact le_rfl
  | n + 1, i, hi => by
    dsimp only [lexMaxIdx]; split_ifs with hlt
    · have hbest : H (a + (lexMaxIdx H r a n : ℤ)) ≤ H (a + ((n + 1 : ℕ) : ℤ)) := by
        rcases hlt with h | ⟨h, _⟩; exact h.le; exact h.le
      by_cases hin : i = n + 1
      · subst hin; exact le_rfl
      · exact (lexMaxIdx_H_ge_uncond H r a n i (by omega)).trans hbest
    · have hle_best : H (a + ((n + 1 : ℕ) : ℤ)) ≤ H (a + (lexMaxIdx H r a n : ℤ)) := by
        by_contra hgt; push Not at hgt; exact hlt (Or.inl hgt)
      by_cases hin : i = n + 1
      · subst hin; exact hle_best
      · exact lexMaxIdx_H_ge_uncond H r a n i (by omega)

private lemma pairHeight_le_peak_sub {H r : ℤ → ℝ} {u : ℝ} (hlag : 2 ≤ pairLag H u) :
    pairHeight H u ≤ H (pairPeakIdx H r u : ℤ) - u := by
  dsimp only [pairHeight, pairPeakIdx]; simp only [hlag, ↓reduceDIte, ↓reduceIte]
  refine Finset.sup'_le _ _ fun i hi => ?_
  rw [Finset.mem_Ioo] at hi
  have hge := lexMaxIdx_H_ge_uncond H r 1 (pairLag H u - 2) (i - 1) (by omega)
  have h1 : (1 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) := by omega
  have h2 : (1 : ℤ) + (lexMaxIdx H r 1 (pairLag H u - 2) : ℤ) =
      ((1 + lexMaxIdx H r 1 (pairLag H u - 2) : ℕ) : ℤ) := by omega
  rw [h1, h2] at hge; linarith

/-- High-excursion refinement of `SinglePeakArmHyp.toGoodFamily` whose good sets additionally
enforce `J_seq n ≤ pairHeight`. -/
def SinglePeakArmHyp.toHighGoodFamily {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel) : SinglePeakGoodFamily H :=
  let GF := H.toGoodFamily
  { C_B := GF.C_B, C_T := GF.C_T, W_const := GF.W_const, m_cut := GF.m_cut,
    B_term := GF.B_term, M_end := GF.M_end, L_max := GF.L_max,
    G := fun k n => GF.G k n ∩ { p : LiftState Torus × ℝ | J_seq n ≤ pairHeight ((L.SL (sub' n)).H p.1) p.2 },
    hCB := GF.hCB, hCT := GF.hCT, hW1 := GF.hW1, hB2 := GF.hB2, hM_nn := GF.hM_nn,
    hL_ge := GF.hL_ge, hM_ge := GF.hM_ge,
    hG_m := fun k n => (GF.hG_m k n).inter (measurableSet_le measurable_const (measurable_pairHeight _)),
    hG_good := fun k n p hp => GF.hG_good k n p hp.1,
    hG_mass := fun k => (GF.hG_mass k).mono fun n hn => by
      let μ := normSelMeas (L.SL (sub' n)) (J_seq n) (Sel n)
      have h0 : μ { p : LiftState Torus × ℝ | J_seq n ≤ pairHeight ((L.SL (sub' n)).H p.1) p.2 }ᶜ = 0 := by
        dsimp only [μ, normSelMeas]; rw [Measure.smul_apply, smul_eq_mul]
        have h1 : ((highPairMeas (L.SL (sub' n)) (J_seq n)).restrict (Sel n))
            { p : LiftState Torus × ℝ | J_seq n ≤ pairHeight ((L.SL (sub' n)).H p.1) p.2 }ᶜ ≤
            highPairMeas (L.SL (sub' n)) (J_seq n)
              { p : LiftState Torus × ℝ | J_seq n ≤ pairHeight ((L.SL (sub' n)).H p.1) p.2 }ᶜ :=
          Measure.restrict_apply_le _ _
        have h2 : highPairMeas (L.SL (sub' n)) (J_seq n)
            { p : LiftState Torus × ℝ | J_seq n ≤ pairHeight ((L.SL (sub' n)).H p.1) p.2 }ᶜ = 0 := by
          unfold highPairMeas
          rw [Measure.restrict_apply (measurableSet_le measurable_const (measurable_pairHeight _)).compl]
          have hemp : { p : LiftState Torus × ℝ | J_seq n ≤ pairHeight ((L.SL (sub' n)).H p.1) p.2 }ᶜ ∩
              { p | 2 ≤ pairLag ((L.SL (sub' n)).H p.1) p.2 ∧ J_seq n ≤ pairHeight ((L.SL (sub' n)).H p.1) p.2 } = ∅ := by
            ext p; simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨hnot, _, hge⟩; exact hnot hge
          rw [hemp, measure_empty]
        rw [nonpos_iff_eq_zero.mp (h1.trans_eq h2), mul_zero]
      rw [Set.compl_inter]
      exact (measure_union_le _ _).trans (by rw [h0, add_zero]; exact hn) }

lemma mem_toHighGoodFamily_height {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel) {k n : ℕ} {p : LiftState Torus × ℝ}
    (hp : p ∈ H.toHighGoodFamily.G k n) :
    J_seq n ≤ (L.SL (sub' n)).H p.1 (pairPeakIdx ((L.SL (sub' n)).H p.1) p.1.2.2 p.2 : ℤ) - p.2 :=
  hp.2.trans (pairHeight_le_peak_sub (H.toHighGoodFamily.hG_good k n p hp).hj2)

/-- Extract a strictly monotone subsequence from a `∃ᶠ m in atTop` witness. -/
lemma exists_subseq_of_frequently {P : ℕ → Prop} (h : ∃ᶠ m in atTop, P m) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n, P (σ n) := by
  have hall : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ P m := Filter.frequently_atTop.mp h
  let σ : ℕ → ℕ := fun n => Nat.recOn n (Classical.choose (hall 0))
    (fun _ prev => Classical.choose (hall (prev + 1)))
  refine ⟨σ, strictMono_nat_of_lt_succ fun n => (Classical.choose_spec (hall (σ n + 1))).1, fun n => ?_⟩
  cases n with
  | zero => exact (Classical.choose_spec (hall 0)).2
  | succ r => exact (Classical.choose_spec (hall (σ r + 1))).2

/-- From convergence `stageEndRec → e ∈ GoodEndRecSet` along a strictly monotone stage index `idx`
for `SinglePeakGoodPair` elements with `J_seq (idx n) ≤ H(pk) - u`, extract all coordinate limits
(`hfast`, `hH`, `he`, `huL`, `huR`) and the divergence properties `hp_top`, `hjp_top`, `hΔp_top`. -/
lemma stage_end_tendsto_of_goodEndRec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    {sub' : ℕ → ℕ} (hsub'_mono : StrictMono sub')
    {J_seq : ℕ → ℝ} (hJ_top : Tendsto J_seq atTop atTop)
    {idx : ℕ → ℕ} (hidx_mono : StrictMono idx)
    {p : ℕ → LiftState Torus × ℝ}
    (hcons : ∀ n, IsConsistentSectionOrbit F (ks (L.sub (sub' (idx n)))) (p n).1.1
      ((L.SL (sub' (idx n))).H (p n).1) (p n).1.2.1)
    (hht : ∀ n, J_seq (idx n) ≤ (L.SL (sub' (idx n))).H (p n).1
      (pairPeakIdx ((L.SL (sub' (idx n))).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) - (p n).2)
    {e : EndRecSpace} (he : e ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (htend : Tendsto (fun n => stageEndRec L sub' (idx n) (p n)) atTop (𝓝 e)) :
    let SLn (n : ℕ) := L.SL (sub' (idx n))
    let ksn (n : ℕ) := ks (L.sub (sub' (idx n)))
    let wL := e.1.1
    let uL := unsquashReal (e.1.2 : ℝ)
    let wR := e.2.1
    let uR := unsquashReal (e.2.2 : ℝ)
    (∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ksn n) ((p n).1.1 i)) atTop (𝓝 (limX wL i))) ∧
    (∀ i : ℤ, Tendsto (fun n => (SLn n).H (p n).1 i - (p n).2) atTop (𝓝 (limH D_plus D_minus L.C₁ wL i - uL))) ∧
    (∀ i : ℤ, Tendsto (fun n => (p n).1.2.1 i) atTop (𝓝 (limE wL i))) ∧
    Tendsto (fun n => (p n).2) atTop (𝓝 uL) ∧
    (∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ksn n) ((p n).1.1 ((pairLag ((SLn n).H (p n).1) (p n).2 : ℤ) + i))) atTop (𝓝 (limX wR i))) ∧
    (∀ i : ℤ, Tendsto (fun n => (SLn n).H (p n).1 ((pairLag ((SLn n).H (p n).1) (p n).2 : ℤ) + i) - (p n).2) atTop (𝓝 (limH D_plus D_minus L.C₁ wR i - uR))) ∧
    (∀ i : ℤ, Tendsto (fun n => (p n).1.2.1 ((pairLag ((SLn n).H (p n).1) (p n).2 : ℤ) + i)) atTop (𝓝 (limE wR i))) ∧
    Tendsto (fun n => (p n).2 - (SLn n).H (p n).1 (pairLag ((SLn n).H (p n).1) (p n).2 : ℤ)) atTop (𝓝 uR) ∧
    Tendsto (fun n => pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2) atTop atTop ∧
    Tendsto (fun n => pairLag ((SLn n).H (p n).1) (p n).2 - pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2) atTop atTop ∧
    Tendsto (fun n => (SLn n).H (p n).1 (pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) - (p n).2) atTop atTop := by
  intro SLn ksn wL uL wR uR
  obtain ⟨huL_lt, huR_lt, hgL, _, _, hcanL, hgR, _, _, _, hcanR⟩ := he
  have hcomp_mono : StrictMono (L.sub ∘ sub' ∘ idx) := L.sub_mono.comp (hsub'_mono.comp hidx_mono)
  have hL_lim : Tendsto (fun n => liftToKLim h_mult F (ksn n) (p n).1) atTop (𝓝 wL) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp htend
  have hR_lim : Tendsto (fun n => liftToKLim h_mult F (ksn n) (toRightEnd (SLn n) (p n)).1) atTop (𝓝 wR) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htend
  have huL_lim : Tendsto (fun n => (p n).2) atTop (𝓝 uL) :=
    ((continuousAt_unsquashReal huL_lt).tendsto.comp
      ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).continuousAt.tendsto.comp htend)).congr
      fun n => unsquashReal_squashToI1 _
  have huR_lim : Tendsto (fun n => (p n).2 - (SLn n).H (p n).1 (pairLag ((SLn n).H (p n).1) (p n).2 : ℤ)) atTop (𝓝 uR) :=
    ((continuousAt_unsquashReal huR_lt).tendsto.comp
      ((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp htend)).congr
      fun n => unsquashReal_squashToI1 _
  have hconsR : ∀ n, IsConsistentSectionOrbit F (ksn n) (toRightEnd (SLn n) (p n)).1.1
      ((SLn n).H (toRightEnd (SLn n) (p n)).1) (toRightEnd (SLn n) (p n)).1.2.1 := fun n => by
    refine ⟨(SLn n).H_zero _, fun t => ?_⟩
    have ht := (hcons n).2 (t + (pairLag ((SLn n).H (p n).1) (p n).2 : ℤ))
    have hidx : (t + 1) + (pairLag ((SLn n).H (p n).1) (p n).2 : ℤ) =
        (t + (pairLag ((SLn n).H (p n).1) (p n).2 : ℤ)) + 1 := by ring
    refine ⟨ht.1, ht.2.1, ?_, ht.2.2.2.1, ht.2.2.2.2.1, ?_, ?_⟩
    · change (p n).1.1 ((t + 1) + _) = _; rw [hidx]; exact ht.2.2.1
    · change matApp ((F.sec (ksn n)).returnDeriv ((p n).1.1 (t + _))) ((p n).1.2.1 (t + _)) =
        Real.exp ((SLn n).H (liftShiftZ _ (p n).1) (t + 1) - (SLn n).H (liftShiftZ _ (p n).1) t) • (p n).1.2.1 ((t + 1) + _)
      rw [H_shiftZ, H_shiftZ, hidx]
      simpa only [sub_sub_sub_cancel_right] using ht.2.2.2.2.2.1
    · have hgerm := ht.2.2.2.2.2.2
      dsimp only [toRightEnd, reroot, liftShiftZ] at ⊢
      rwa [hidx]
  have hfast_of : ∀ {z : ℕ → LiftState Torus} {w : KLimPath},
      (∀ t : ℤ, (w t).1.1 = sqFast (limX w t)) →
      Tendsto (fun n => liftToKLim h_mult F (ksn n) (z n)) atTop (𝓝 w) →
      ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ksn n) ((z n).1 i)) atTop (𝓝 (limX w i)) :=
    fun {z w} hcan hlim i => by
      have h1 := ((continuous_fst.comp continuous_fst).comp (continuous_apply i)).continuousAt.tendsto.comp hlim
      have h2 : ContinuousAt unsqFast (w i).1.1 := by rw [hcan i]; exact continuousAt_unsqFast_sqFast (limX w i)
      exact (h2.tendsto.comp h1).congr fun n => unsqFast_sqFast _
  have he_of : ∀ {z : ℕ → LiftState Torus} {H_s : ℕ → ℤ → ℝ} {w : KLimPath},
      (∀ n, IsConsistentSectionOrbit F (ksn n) (z n).1 (H_s n) (z n).2.1) →
      Tendsto (fun n => liftToKLim h_mult F (ksn n) (z n)) atTop (𝓝 w) →
      ∀ i : ℤ, Tendsto (fun n => (z n).2.1 i) atTop (𝓝 (limE w i)) :=
    fun {z H_s w} hc hlim i => by
      have h1 := ((continuous_snd.comp continuous_fst).comp (continuous_apply i)).continuousAt.tendsto.comp hlim
      refine (continuous_unboxVec.continuousAt.tendsto.comp h1).congr fun n => ?_
      have hunit : normSq2 ((z n).2.1 i) = 1 := by
        have hn := ((hc n).2 i).2.2.2.2.1
        have hsq := congrArg (· ^ 2) hn; dsimp only [norm2] at hsq
        rwa [Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
      dsimp only [normSq2] at hunit
      have h1x : |((z n).2.1 i).1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ((z n).2.1 i).1, sq_nonneg ((z n).2.1 i).2, hunit],
        by nlinarith [sq_nonneg ((z n).2.1 i).1, sq_nonneg ((z n).2.1 i).2, hunit]⟩
      have h2x : |((z n).2.1 i).2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ((z n).2.1 i).1, sq_nonneg ((z n).2.1 i).2, hunit],
        by nlinarith [sq_nonneg ((z n).2.1 i).1, sq_nonneg ((z n).2.1 i).2, hunit]⟩
      exact Prod.ext
        (show max (-1 : ℝ) (min 1 ((z n).2.1 i).1) = ((z n).2.1 i).1 by rw [min_eq_right (abs_le.mp h1x).2, max_eq_right (abs_le.mp h1x).1])
        (show max (-1 : ℝ) (min 1 ((z n).2.1 i).2) = ((z n).2.1 i).2 by rw [min_eq_right (abs_le.mp h2x).2, max_eq_right (abs_le.mp h2x).1])
  have hHL := stage_H_tendsto_limH hC (fun n => hks_pos _) (hks_lim.comp hcomp_mono.tendsto_atTop)
    (hDp_lim.comp hcomp_mono.tendsto_atTop) (hDm_lim.comp hcomp_mono.tendsto_atTop)
    (fun n => L.SD (sub' (idx n))) hcons hgL hcanL hL_lim
  have hHR := stage_H_tendsto_limH hC (fun n => hks_pos _) (hks_lim.comp hcomp_mono.tendsto_atTop)
    (hDp_lim.comp hcomp_mono.tendsto_atTop) (hDm_lim.comp hcomp_mono.tendsto_atTop)
    (fun n => L.SD (sub' (idx n))) hconsR hgR hcanR hR_lim
  have hH_L_sub : ∀ i : ℤ, Tendsto (fun n => (SLn n).H (p n).1 i - (p n).2) atTop (𝓝 (limH D_plus D_minus L.C₁ wL i - uL)) :=
    fun i => (hHL i).sub huL_lim
  have hH_R_sub : ∀ i : ℤ, Tendsto (fun n => (SLn n).H (p n).1 ((pairLag ((SLn n).H (p n).1) (p n).2 : ℤ) + i) - (p n).2) atTop
      (𝓝 (limH D_plus D_minus L.C₁ wR i - uR)) := fun i =>
    ((hHR i).sub huR_lim).congr fun n => by
      change (SLn n).H (liftShiftZ _ (p n).1) i - ((p n).2 - (SLn n).H (p n).1 _) = _
      rw [H_shiftZ, add_comm i]; ring
  have hΔp_top : Tendsto (fun n => (SLn n).H (p n).1 (pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) - (p n).2) atTop atTop :=
    tendsto_atTop_mono hht (hJ_top.comp hidx_mono.tendsto_atTop)
  have hdiv_nat : ∀ (f : ℕ → ℕ) (g : ℕ → ℝ),
      (∀ r : ℕ, Tendsto (fun n => if f n = r then (SLn n).H (p n).1 (pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) - (p n).2 else g r) atTop (𝓝 (g r))) →
      Tendsto f atTop atTop := fun f g hlim_r => by
    rw [tendsto_atTop_atTop]; intro B
    by_contra hnot; push Not at hnot
    have hfreq : ∃ᶠ n in atTop, f n < B := Filter.frequently_atTop.mpr fun N => by
      obtain ⟨n, hn, hlt⟩ := hnot N; exact ⟨n, hn, hlt⟩
    have hex_r : ∃ r ∈ Finset.range B, ∃ᶠ n in atTop, f n = r := by
      by_contra hall; push Not at hall
      have hev : ∀ᶠ n in atTop, ∀ r ∈ Finset.range B, f n ≠ r :=
        (Filter.eventually_all_finset (Finset.range B)).mpr fun r hr => hall r hr
      obtain ⟨n, hlt, hne⟩ := (hfreq.and_eventually hev).exists
      exact hne (f n) (Finset.mem_range.mpr hlt) rfl
    obtain ⟨r, _, hfr⟩ := hex_r
    obtain ⟨σ, hσ_mono, hσ_eq⟩ := exists_subseq_of_frequently hfr
    have h1 : Tendsto (fun m => (SLn (σ m)).H (p (σ m)).1
        (pairPeakIdx ((SLn (σ m)).H (p (σ m)).1) (p (σ m)).1.2.2 (p (σ m)).2 : ℤ) - (p (σ m)).2) atTop (𝓝 (g r)) :=
      ((hlim_r r).comp hσ_mono.tendsto_atTop).congr fun m => by simp only [Function.comp_apply, hσ_eq m, ↓reduceIte]
    have h2 := hΔp_top.comp hσ_mono.tendsto_atTop
    obtain ⟨m, hlt_m, hgt_m⟩ := ((h1.eventually (Iio_mem_nhds (lt_add_one (g r)))).and
      (h2.eventually (Ioi_mem_atTop (g r + 1)))).exists
    exact lt_asymm hlt_m hgt_m
  have hp_top : Tendsto (fun n => pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2) atTop atTop :=
    hdiv_nat _ (fun r => limH D_plus D_minus L.C₁ wL (r : ℤ) - uL) fun r => by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hH_L_sub (r : ℤ)) ε hε] with n hn
      split_ifs with heq
      · rwa [heq]
      · simpa only [dist_self] using hε
  have hjp_top : Tendsto (fun n => pairLag ((SLn n).H (p n).1) (p n).2 - pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2) atTop atTop :=
    hdiv_nat _ (fun r => limH D_plus D_minus L.C₁ wR (-(r : ℤ)) - uR) fun r => by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hH_R_sub (-(r : ℤ))) ε hε] with n hn
      split_ifs with heq
      · have hle : pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2 ≤ pairLag ((SLn n).H (p n).1) (p n).2 := by
          dsimp only [pairPeakIdx]; split_ifs with hlag
          · have := lexMaxIdx_le ((SLn n).H (p n).1) (p n).1.2.2 1 (pairLag ((SLn n).H (p n).1) (p n).2 - 2); omega
          · exact Nat.zero_le _
        have hz : (pairPeakIdx ((SLn n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) =
            (pairLag ((SLn n).H (p n).1) (p n).2 : ℤ) + (-(r : ℤ)) := by omega
        rwa [hz]
      · simpa only [dist_self] using hε
  exact ⟨hfast_of hcanL hL_lim, hH_L_sub, he_of hcons hL_lim, huL_lim,
    fun i => (hfast_of hcanR hR_lim i).congr fun n => congrArg (fastLiftOf h_mult F (ksn n)) (congrArg (p n).1.1 (add_comm _ _)),
    hH_R_sub,
    fun i => (he_of hconsR hR_lim i).congr fun n => congrArg (p n).1.2.1 (add_comm _ _),
    huR_lim, hp_top, hjp_top, hΔp_top⟩

/-! ## 2. Polymorphic Recenter Helpers & Exact `S_τ` Invariance for Every `τ : ℝ` -/

lemma measurableCrossingRV_canonRecenter_fixed {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) (τ : ℝ) :
    MeasurableCrossingRV (fun ω => canonRecenter τ (X ω)) :=
  (measurable_canonRecenter_uncurry hX).comp (measurable_id.prodMk measurable_const)

lemma measurableSet_canonRecenterValid_fixed {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) (τ : ℝ) :
    MeasurableSet { ω : Ω | CanonRecenterValid (X ω) τ } :=
  (measurableSet_canonRecenterValid hX).preimage (measurable_id.prodMk measurable_const)

lemma measurable_crossing_E {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) :
    Measurable (fun ω => (X ω).E) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX)))))

lemma measurable_crossing_Y {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) :
    Measurable (fun ω => (X ω).Y) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX)))))

lemma measurable_matApp_rv {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Fin 2) (Fin 2) ℝ} {v : Ω → ℝ × ℝ}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun ω => matApp (M ω) (v ω)) :=
  (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hM)).mul hv.fst).add
    ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hM)).mul hv.snd)).prodMk
  (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hM)).mul hv.fst).add
    ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hM)).mul hv.snd))

private lemma singlePeak_stable_inv_coupling_ae {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hRP : RegularProfilesProp)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel)
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel H.δ₀
      GermIndSpace (germIndAuxRec H.toHighGoodFamily))
    {τ : ℝ} {ψ : ℕ → ℕ} {δ_seq : ℕ → ℝ}
    (hψ_mono : StrictMono ψ) (hδ_bds : ∀ m, 0 < δ_seq m ∧ δ_seq m ≤ 1 / 4)
    (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    {stg : ℕ → (LiftState Torus × ℝ) × (Fin 1 → LiftState Torus × ℝ)}
    {e0 : FullRecSpace} {e1 : EndRecSpace}
    (ht0 : Tendsto (fun m => stageFullRec H.toHighGoodFamily (CS.sub_s (ψ m)) (stg m).1) atTop (𝓝 e0))
    (ht1 : Tendsto (fun m => stageEndRec L sub' (CS.sub_s (ψ m)) ((stg m).2 0)) atTop (𝓝 e1))
    (hg0 : (e0.1, e0.2.1) ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (hg1 : e1 ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    {k' : ℕ} (hfreq : ∃ᶠ m in atTop,
      (stg m).1 ∈ H.toHighGoodFamily.G k' (CS.sub_s (ψ m)) ∧
      (stg m).2 0 ∈ H.toHighGoodFamily.G k' (CS.sub_s (ψ m)) ∧
      PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) τ (δ_seq m) (δ_seq m) (stg m).1 ((stg m).2 0)) :
    let e0_end : EndRecSpace := (e0.1, e0.2.1)
    IsCanonicalRecentering (endCrossing hDp hDm hC true e0_end) (endCrossing hDp hDm hC true e1) τ ∧
    IsCanonicalRecentering (endCrossing hDp hDm hC false e0_end) (endCrossing hDp hDm hC false e1) τ ∧
    CanonRecenterValid (endCrossing hDp hDm hC true e0_end) τ ∧
    CanonRecenterValid (endCrossing hDp hDm hC false e0_end) τ := by
  let GF := H.toHighGoodFamily
  obtain ⟨σ, hσ_mono, hσ_mem⟩ := exists_subseq_of_frequently hfreq
  let idx (n : ℕ) : ℕ := CS.sub_s (ψ (σ n))
  have hidx_mono : StrictMono idx := CS.strictMono_sub_s.comp (hψ_mono.comp hσ_mono)
  have hcomp_mono : StrictMono (L.sub ∘ sub' ∘ idx) := L.sub_mono.comp (H.strictMono_sub'.comp hidx_mono)
  have hp0 : ∀ n, SinglePeakGoodPair (H.SD (idx n)) (L.SL (sub' (idx n))) (H.B_torus (idx n))
      (GF.C_B k') (GF.C_T k') H.κ (GF.W_const k') (GF.m_cut k') (GF.L_max k') (GF.B_term k') (GF.M_end k')
      (stg (σ n)).1 := fun n => GF.hG_good k' _ _ (hσ_mem n).1
  have hp1 : ∀ n, SinglePeakGoodPair (H.SD (idx n)) (L.SL (sub' (idx n))) (H.B_torus (idx n))
      (GF.C_B k') (GF.C_T k') H.κ (GF.W_const k') (GF.m_cut k') (GF.L_max k') (GF.B_term k') (GF.M_end k')
      ((stg (σ n)).2 0) := fun n => GF.hG_good k' _ _ (hσ_mem n).2.1
  have ht0_end : Tendsto (fun n => stageEndRec L sub' (idx n) (stg (σ n)).1) atTop (𝓝 (e0.1, e0.2.1)) :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp ht0).comp hσ_mono.tendsto_atTop
  have ht1_end : Tendsto (fun n => stageEndRec L sub' (idx n) ((stg (σ n)).2 0)) atTop (𝓝 e1) :=
    ht1.comp hσ_mono.tendsto_atTop
  obtain ⟨hfL0, hHL0, heL0, _, hfR0, hHR0, heR0, _, hp0_top, hjp0_top, _⟩ :=
    stage_end_tendsto_of_goodEndRec hks_pos hks_lim hDp_lim hDm_lim L H.strictMono_sub' H.hJ_top hidx_mono
      (fun n => (hp0 n).hcons) (fun n => mem_toHighGoodFamily_height H (hσ_mem n).1) hg0 ht0_end
  obtain ⟨hfL1, hHL1, heL1, huL1, hfR1, hHR1, heR1, huR1, hp1_top, hjp1_top, _⟩ :=
    stage_end_tendsto_of_goodEndRec hks_pos hks_lim hDp_lim hDm_lim L H.strictMono_sub' H.hJ_top hidx_mono
      (fun n => (hp1 n).hcons) (fun n => mem_toHighGoodFamily_height H (hσ_mem n).2.1) hg1 ht1_end
  obtain ⟨⟨χL0, hregL0⟩, hXEL0, ⟨χR0, hregR0⟩, hXER0, ⟨CL0⟩, ⟨CR0⟩⟩ := goodEndRec_crossing_props hDp hDm hC hRP hg0
  obtain ⟨⟨χL1, hregL1⟩, hXEL1, ⟨χR1, hregR1⟩, hXER1, _, _⟩ := goodEndRec_crossing_props hDp hDm hC hRP hg1
  obtain ⟨hrecL, hrecR, _⟩ := pair_recenter_and_end_vel_of_match hDp hDm hC
    (fun n => hks_pos _) (hks_lim.comp hcomp_mono.tendsto_atTop) (hh_lim.comp hcomp_mono.tendsto_atTop)
    (hDp_lim.comp hcomp_mono.tendsto_atTop) (hDm_lim.comp hcomp_mono.tendsto_atTop)
    (fun n => H.SD (idx n)) (fun n => L.SL (sub' (idx n)))
    (fun n => H.hB0 (idx n)) (fun n => H.hB_step (idx n)) (fun n => H.hB_avoid (idx n))
    (GF.hCB k') (GF.hCT k') H.hκ_pos H.hκ_lt1 (GF.hW1 k') (GF.hM_nn k')
    (GF.hCB k') (GF.hCT k') (GF.hW1 k') (GF.hM_nn k') hp0 hp1
    (fun n => (hδ_bds (σ n)).2) (hδ_lim.comp hσ_mono.tendsto_atTop)
    (fun n => (hσ_mem n).2.2) hp0_top hjp0_top hp1_top hjp1_top
    hg0.2.2.1 hg0.2.2.2.2.2.2.1 hg1.2.2.1 hg1.2.2.2.2.2.2.1
    hfL0 hHL0 heL0 hfR0 hHR0 heR0 hfL1 hHL1 (heL1 0) huL1 hfR1 hHR1
    ((heR1 0).congr fun n => by simp only [add_zero]) huR1
    (radianLiftProj_radianTorusLift _) (radianLiftProj_radianTorusLift _)
    hregL0 hXEL0 hregR0 hXER0 hregL1 hXEL1 hregR1 hXER1 CL0 CR0
  exact ⟨hrecL, hrecR, canonRecenterValid_of_recentering hregL0 CL0 hrecL,
    canonRecenterValid_of_recentering hregR0 CR0 hrecR⟩

/-- For EVERY `τ : ℝ`, `canonRecenter τ` produces valid regular recenterings of `(X_L, X_R)` on
`CS` preserving every date-invariant pair set. -/
theorem singlePeak_stable_inv_all {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (hRP : RegularProfilesProp)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel)
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel H.δ₀
      GermIndSpace (germIndAuxRec H.toHighGoodFamily)) (τ : ℝ) :
    let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
    let X_L : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω => limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω)
    let X_R : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω => limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω)
    (∀ᵐ ω ∂CS.ℙ_s, IsCanonicalRecentering (X_L ω) (canonRecenter τ (X_L ω)) τ ∧
      IsCanonicalRecentering (X_R ω) (canonRecenter τ (X_R ω)) τ) ∧
    ∀ (S : Set (CrossingCode × CrossingCode)), MeasurableSet S → IsDateInvariantPairSet (D_minus / D_plus) S →
      CS.ℙ_s { ω | ((canonRecenter τ (X_L ω)).encode, (canonRecenter τ (X_R ω)).encode) ∈ S } =
        CS.ℙ_s { ω | ((X_L ω).encode, (X_R ω).encode) ∈ S } := by
  let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
  have _ : IsProbabilityMeasure CS.ℙ_s := CS.isProb_s
  let GF := H.toHighGoodFamily
  obtain ⟨ψ, δ_seq, Ω_c, mΩ_c, ℙ_c, stg_c, lim0, limN, hψ_mono, hδ_bds, hδ_lim, hℙ_c_prob,
    hstg_m, hlim0_m, hlimN_m, hlaw0, hlawN, hae_c, _, hio_full⟩ :=
    exists_coupled_multi_peak_limit L H GF CS (N := 1) (fun _ => τ)
  let _ : MeasurableSpace Ω_c := mΩ_c
  let CS_end : CS.Ω_s → EndRecSpace := fun ω => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))
  have hCS_end_m : Measurable CS_end :=
    (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
      (CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R))
  let lim0_end : Ω_c → EndRecSpace := fun ω => ((lim0 ω).1, (lim0 ω).2.1)
  have hlim0_end_m : Measurable lim0_end := (measurable_fst.comp hlim0_m).prodMk (measurable_fst.comp (measurable_snd.comp hlim0_m))
  have hlaw0_end : Measure.map lim0_end ℙ_c = Measure.map CS_end CS.ℙ_s := by
    let proj : FullRecSpace → EndRecSpace := fun z => (z.1, z.2.1)
    have hproj_m : Measurable proj := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hCS_full_m : Measurable (fun ω : CS.Ω_s => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)), CS.z_aux ω)) :=
      (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
        ((CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R)).prodMk CS.measurable_z_aux)
    rw [show lim0_end = proj ∘ lim0 from rfl, ← Measure.map_map hproj_m hlim0_m, hlaw0, Measure.map_map hproj_m hCS_full_m]; rfl
  have hae_CS_good := ae_mem_GoodEndRecSet hDp hDm L hℓ_nn hℓ_lt CS
  have hGood_m := measurableSet_GoodEndRecSet D_plus D_minus L.C₁ hC
  have hae_c0_good : ∀ᵐ ω ∂ℙ_c, lim0_end ω ∈ GoodEndRecSet D_plus D_minus L.C₁ hC := by
    rw [ae_iff, show { a | lim0_end a ∉ GoodEndRecSet D_plus D_minus L.C₁ hC } = lim0_end ⁻¹' (GoodEndRecSet D_plus D_minus L.C₁ hC)ᶜ from rfl,
      ← Measure.map_apply hlim0_end_m hGood_m.compl, hlaw0_end, Measure.map_apply hCS_end_m hGood_m.compl]
    exact ae_iff.mp hae_CS_good
  have hae_c1_good : ∀ᵐ ω ∂ℙ_c, limN ω 0 ∈ GoodEndRecSet D_plus D_minus L.C₁ hC := by
    have hm1 : Measurable (fun ω => limN ω 0) :=
      (@measurable_pi_apply (Fin 1) (fun _ => EndRecSpace) (fun _ => inferInstance) 0).comp hlimN_m
    rw [ae_iff, show { a | limN a 0 ∉ GoodEndRecSet D_plus D_minus L.C₁ hC } = (fun ω => limN ω 0) ⁻¹' (GoodEndRecSet D_plus D_minus L.C₁ hC)ᶜ from rfl,
      ← Measure.map_apply hm1 hGood_m.compl, hlawN 0, Measure.map_apply hCS_end_m hGood_m.compl]
    exact ae_iff.mp hae_CS_good
  have hio_ae : ∀ᵐ ω ∂ℙ_c, ∃ k' : ℕ, ∃ᶠ m in atTop,
      (stg_c m ω).1 ∈ GF.G k' (CS.sub_s (ψ m)) ∧
      (stg_c m ω).2 0 ∈ GF.G k' (CS.sub_s (ψ m)) ∧
      PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) τ (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 0) := by
    rw [ae_iff]
    refine le_antisymm ?_ zero_le
    have hle : ∀ k' : ℕ, ℙ_c { ω : Ω_c | ¬ ∃ k' : ℕ, ∃ᶠ m in atTop,
        (stg_c m ω).1 ∈ GF.G k' (CS.sub_s (ψ m)) ∧ (stg_c m ω).2 0 ∈ GF.G k' (CS.sub_s (ψ m)) ∧
        PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) τ (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 0) } ≤
        ENNReal.ofReal (((1 + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) := fun k' =>
      (measure_mono fun ω hω => by
        intro hfreq; exact hω ⟨k', hfreq.mono fun m hm => ⟨hm.1, (hm.2 0).1, (hm.2 0).2⟩⟩).trans (hio_full k')
    have hlim0 : Tendsto (fun k' : ℕ => ENNReal.ofReal (((1 + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    exact ge_of_tendsto hlim0 (Eventually.of_forall hle)
  have hae_rec_c : ∀ᵐ ω ∂ℙ_c,
      IsCanonicalRecentering (endCrossing hDp hDm hC true (lim0_end ω)) (endCrossing hDp hDm hC true (limN ω 0)) τ ∧
      IsCanonicalRecentering (endCrossing hDp hDm hC false (lim0_end ω)) (endCrossing hDp hDm hC false (limN ω 0)) τ ∧
      CanonRecenterValid (endCrossing hDp hDm hC true (lim0_end ω)) τ ∧
      CanonRecenterValid (endCrossing hDp hDm hC false (lim0_end ω)) τ := by
    filter_upwards [hae_c, hae_c0_good, hae_c1_good, hio_ae] with ω htc hg0 hg1 ⟨k', hfreq⟩
    exact singlePeak_stable_inv_coupling_ae hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim L hRP H CS
      hψ_mono hδ_bds hδ_lim htc.1 (htc.2 0) hg0 hg1 hfreq
  have hval_m : MeasurableSet { e : EndRecSpace |
      CanonRecenterValid (endCrossing hDp hDm hC true e) τ ∧
      CanonRecenterValid (endCrossing hDp hDm hC false e) τ } :=
    (measurableSet_canonRecenterValid_fixed (measurableCrossingRV_endCrossing hDp hDm hC true) τ).inter
      (measurableSet_canonRecenterValid_fixed (measurableCrossingRV_endCrossing hDp hDm hC false) τ)
  have hae_val_CS : ∀ᵐ ω ∂CS.ℙ_s,
      CanonRecenterValid (endCrossing hDp hDm hC true (CS_end ω)) τ ∧
      CanonRecenterValid (endCrossing hDp hDm hC false (CS_end ω)) τ := by
    rw [ae_iff, show { a | ¬ (CanonRecenterValid (endCrossing hDp hDm hC true (CS_end a)) τ ∧
        CanonRecenterValid (endCrossing hDp hDm hC false (CS_end a)) τ) } = CS_end ⁻¹' { e : EndRecSpace |
        CanonRecenterValid (endCrossing hDp hDm hC true e) τ ∧ CanonRecenterValid (endCrossing hDp hDm hC false e) τ }ᶜ from rfl,
      ← Measure.map_apply hCS_end_m hval_m.compl, ← hlaw0_end, Measure.map_apply hlim0_end_m hval_m.compl]
    exact ae_iff.mp (hae_rec_c.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
  have hX_eq : ∀ ω : CS.Ω_s,
      endCrossing hDp hDm hC true (CS_end ω) = limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω) ∧
      endCrossing hDp hDm hC false (CS_end ω) = limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω) := fun ω => by
    simp only [endCrossing, CS_end, ↓reduceIte, Bool.false_eq_true, unsquashReal_squashToI1, and_self]
  refine ⟨?_, fun S hSm hSinv => ?_⟩
  · filter_upwards [hae_CS_good, hae_val_CS] with ω hG hV
    obtain ⟨⟨χL, hregL⟩, _, ⟨χR, hregR⟩, _, ⟨CL⟩, ⟨CR⟩⟩ := goodEndRec_crossing_props hDp hDm hC hRP hG
    rw [← (hX_eq ω).1, ← (hX_eq ω).2]
    exact ⟨(isCanonicalRecentering_of_canonRecenterValid hregL CL hV.1).1,
      (isCanonicalRecentering_of_canonRecenterValid hregR CR hV.2).1⟩
  · let A_rec : Set EndRecSpace := { e | ((canonRecenter τ (endCrossing hDp hDm hC true e)).encode,
      (canonRecenter τ (endCrossing hDp hDm hC false e)).encode) ∈ S }
    let A_id : Set EndRecSpace := { e | ((endCrossing hDp hDm hC true e).encode,
      (endCrossing hDp hDm hC false e).encode) ∈ S }
    have hA_rec_m : MeasurableSet A_rec := hSm.preimage <|
      (measurableCrossingRV_canonRecenter_fixed (measurableCrossingRV_endCrossing hDp hDm hC true) τ).prodMk
      (measurableCrossingRV_canonRecenter_fixed (measurableCrossingRV_endCrossing hDp hDm hC false) τ)
    have hA_id_m : MeasurableSet A_id := hSm.preimage <|
      (measurableCrossingRV_endCrossing hDp hDm hC true).prodMk (measurableCrossingRV_endCrossing hDp hDm hC false)
    have h1 : CS.ℙ_s { ω | ((canonRecenter τ (limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω))).encode,
          (canonRecenter τ (limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω))).encode) ∈ S } =
        ℙ_c (lim0_end ⁻¹' A_rec) := by
      have hpre : { ω : CS.Ω_s | ((canonRecenter τ (limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω))).encode,
            (canonRecenter τ (limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω))).encode) ∈ S } =
          CS_end ⁻¹' A_rec := by ext ω; simp only [A_rec, mem_preimage, mem_ofPred_eq, (hX_eq ω).1, (hX_eq ω).2]
      rw [hpre, ← Measure.map_apply hCS_end_m hA_rec_m, ← hlaw0_end, Measure.map_apply hlim0_end_m hA_rec_m]
    have h2 : CS.ℙ_s { ω | ((limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω)).encode,
          (limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω)).encode) ∈ S } =
        ℙ_c ((fun ω => limN ω 0) ⁻¹' A_id) := by
      have hm1 : Measurable (fun ω => limN ω 0) :=
        (@measurable_pi_apply (Fin 1) (fun _ => EndRecSpace) (fun _ => inferInstance) 0).comp hlimN_m
      have hpre : { ω : CS.Ω_s | ((limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω)).encode,
            (limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω)).encode) ∈ S } =
          CS_end ⁻¹' A_id := by ext ω; simp only [A_id, mem_preimage, mem_ofPred_eq, (hX_eq ω).1, (hX_eq ω).2]
      rw [hpre, ← Measure.map_apply hCS_end_m hA_id_m, ← hlawN 0, Measure.map_apply hm1 hA_id_m]
    rw [h1, h2]
    refine measure_congr ?_
    filter_upwards [hae_rec_c] with ω hrec
    change (lim0_end ω ∈ A_rec) ↔ (limN ω 0 ∈ A_id)
    obtain ⟨nL, hnL⟩ := (canonRecenter_spec_of_recentering hrec.1).2.1
    obtain ⟨nR, hnR⟩ := (canonRecenter_spec_of_recentering hrec.2.1).2.1
    dsimp only [A_rec, A_id, mem_ofPred_eq]
    rw [hnL, hnR]
    exact (hSinv _ _ nL nR).symm

end

end SmallParameterStandardMap.TwoPeak.R18
