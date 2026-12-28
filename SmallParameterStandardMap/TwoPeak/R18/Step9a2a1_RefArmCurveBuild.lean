module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a1_R15Selection
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2b1b_ArmChainPackage
public import SmallParameterStandardMap.TwoPeak.R15

@[expose] public section

/-!
# `R18` Step 9a2a1: Reference Arm Holomorphic Curve Construction (`R15` L83–103, Part 1)

Constructs the holomorphic, real-preserving displacement family `Φ_arm : ℤ → ℂ → ℂ × ℂ` on
`ball 0 2` (in `t = exp x₀ * s` units) along either arm `[J, 0]` of a selected valley
`x ∈ R15ValleySelection` by gluing `exists_greedy_largeBlockChain` + `arm_large_block_propagation`
across `[p_J, z_last]` with one final `HasScaleTransferDisks` step `[z_last, l_ref]`.

Exports:
- `refArmDepthThresh` and `refArmDepthThresh_ge_Mcut`
- `RefArmCurveData` and `exists_refArmCurveData` (all holomorphic, boundary, error, real-preserving,
  `stepBound⁻¹`, and `sectionLiftStep` properties ready for `Step9a2a_RefArmCurve.lean`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Depth Threshold & Step-Bound Helpers -/

/-- Explicit depth threshold `refArmDepthThresh` above which the greedy chain from `p_J` to `l_ref`
plus one final `HasScaleTransferDisks` step closes with valley error `≤ (1/6) exp(-x₀ - 2 ε x₀)`
on `ball 0 2` and `cBall (stepBound⁻¹)` containment on `|t| ≤ 1`. -/
def refArmDepthThresh (C_B C_T d_shape a_ref : ℝ) (L_cut : ℕ) : ℝ :=
  let lam₀ : ℝ := 1 + 1 / a_ref
  let κ : ℝ := (2 - lam₀) / 4
  let ε : ℝ := armPropEps κ
  let m_cut : ℝ := max (L_cut : ℝ) (shapeBlockCutoff C_B d_shape κ)
  let M_cut : ℝ := armPropCutoff κ C_B C_T (1 / Real.sqrt 2) m_cut
  let C_4 : ℝ := C_T * max 1 (1 / Real.sqrt 2)⁻¹
  let C_5 : ℝ := 2 * C_4
  max (max (M_cut + 2) (max (10 / ε) (4 * (d_shape + 2) / κ)))
    (max (max (polyExpThresh (8 * C_T * C_5) (C_T + C_5) (2 * ε))
              (polyExpThresh (8 * C_T ^ 2 * C_5 ^ 2 * Real.exp 2) (2 * C_T + 2 * C_5) (3 * ε)))
         (max (polyExpThresh (C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B)) ((5 / 4 : ℝ) * C_B) (ε / 2))
              (polyExpThresh (16 * C_T * Real.exp 2) C_T (κ / 2))))

lemma refArmDepthThresh_ge_Mcut (C_B C_T d_shape a_ref : ℝ) (L_cut : ℕ) :
    let lam₀ : ℝ := 1 + 1 / a_ref
    let κ : ℝ := (2 - lam₀) / 4
    let m_cut : ℝ := max (L_cut : ℝ) (shapeBlockCutoff C_B d_shape κ)
    armPropCutoff κ C_B C_T (1 / Real.sqrt 2) m_cut + 2 ≤
      refArmDepthThresh C_B C_T d_shape a_ref L_cut :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- Polynomial step-bound estimate from `h (i : ℤ) - u ≤ 2 * R`:
`stepBound (orb i) ≤ C_B * (3 * C_B ^ 2) ^ ((5 / 4) * C_B) * (2 + R) ^ ((5 / 4) * C_B)`. -/
private lemma stepBound_le_of_depth_le {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {u C_B : ℝ} {j : ℕ} (hCB : 6 ≤ C_B)
    (hstep : ∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
      C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B)
    (hdepth : ∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u)
    {i : ℕ} (hij : i ≤ j) {R : ℝ} (hR2 : 2 ≤ R) (hΔ : h (i : ℤ) - u ≤ 2 * R) :
    (F.sec k_s).stepBound (orb (i : ℤ)) ≤
      C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * (2 + R) ^ ((5 / 4 : ℝ) * C_B) := by
  let d_i : ℕ := min i (j - i)
  have hcast_min : min (i : ℝ) ((j : ℝ) - (i : ℝ)) = (d_i : ℝ) := by
    dsimp only [d_i]; rw [Nat.cast_min, Nat.cast_sub hij]
  have hd_rpow : (d_i : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (2 * R + C_B) := by
    have hd1 := hdepth i hij; rw [hcast_min] at hd1
    have hdiv : (d_i : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 2 * R + C_B := by linarith
    exact ((div_le_iff₀ (by linarith : 0 < C_B)).mp hdiv).trans_eq (by ring)
  have hlin : C_B * (2 * R + C_B) ≤ C_B ^ 2 * (2 + R) := by
    nlinarith only [hCB, hR2, mul_nonneg (by linarith only [hCB] : (0 : ℝ) ≤ C_B - 2) (by linarith only [hR2] : (0 : ℝ) ≤ R)]
  have hd_le : (d_i : ℝ) ≤ (C_B ^ 2 * (2 + R)) ^ (5 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg d_i) _) (hd_rpow.trans hlin)
      (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [← Real.rpow_mul (Nat.cast_nonneg d_i), show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    exact hpow
  have hpow1 : (1 : ℝ) ≤ (C_B ^ 2 * (2 + R)) ^ (5 / 4 : ℝ) :=
    Real.one_le_rpow (by nlinarith only [hCB, hR2]) (by norm_num)
  have h3ge : (3 : ℝ) ≤ (3 : ℝ) ^ (5 / 4 : ℝ) := by
    calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ ≤ (3 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2d : 2 + (d_i : ℝ) ≤ (3 * C_B ^ 2 * (2 + R)) ^ (5 / 4 : ℝ) := by
    rw [show 3 * C_B ^ 2 * (2 + R) = 3 * (C_B ^ 2 * (2 + R)) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    nlinarith only [hd_le, hpow1, h3ge]
  have hnat_eq : min ((i : ℤ).natAbs : ℝ) (((i : ℤ) - (j : ℤ)).natAbs : ℝ) = (d_i : ℝ) := by
    have h1 : (i : ℤ).natAbs = i := Int.natAbs_natCast i
    have h2 : ((i : ℤ) - (j : ℤ)).natAbs = j - i := by omega
    rw [h1, h2, ← Nat.cast_min]
  calc (F.sec k_s).stepBound (orb (i : ℤ))
      ≤ C_B * (2 + (d_i : ℝ)) ^ C_B := by simpa only [hnat_eq] using hstep (i : ℤ)
    _ ≤ C_B * ((3 * C_B ^ 2 * (2 + R)) ^ (5 / 4 : ℝ)) ^ C_B :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2d (by linarith)) (by linarith)
    _ = C_B * (3 * C_B ^ 2 * (2 + R)) ^ ((5 / 4 : ℝ) * C_B) := by
        rw [← Real.rpow_mul (by positivity)]
    _ = C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * (2 + R) ^ ((5 / 4 : ℝ) * C_B) := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]

/-! ## 2. Packaged Reference-Arm Holomorphic Curve Data -/

/-- Packaged holomorphic real-preserving arm curve `Φ_arm : ℤ → ℂ → ℂ × ℂ` on `ball 0 2`
along `[min J 0, max J 0]`, carrying all bounds needed for velocity estimates and real matching. -/
structure RefArmCurveData {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ} (k_s : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (orb : ℤ → Torus) (J : ℤ) (B_J x₀ d_J : ℝ) (v_J W_J : ℝ × ℝ) (ε : ℝ) where
  Φ : ℤ → ℂ → ℂ × ℂ
  diff : ∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → DifferentiableOn ℂ (Φ i) (ball 0 2)
  zero : ∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → Φ i 0 = (0, 0)
  at_J : ∀ t ∈ ball (0 : ℂ) 2,
    Φ J t = t • (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ),
                 ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ))
  real : ∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → ∀ t : ℝ, |t| < 2 →
    (Φ i (t : ℂ)).1.im = 0 ∧ (Φ i (t : ℂ)).2.im = 0
  val_err : ∀ t ∈ ball (0 : ℂ) 2,
    cNorm (Φ 0 t - t • (((Real.exp (-x₀) * W_J.1 : ℝ) : ℂ), ((Real.exp (-x₀) * W_J.2 : ℝ) : ℂ))) ≤
      (1 / 6 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀)
  step_small : ∀ t : ℝ, |t| ≤ 1 → ∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 →
    (Φ i (t : ℂ)).1.re ^ 2 + (Φ i (t : ℂ)).2.re ^ 2 < ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2
  step_rec : ∀ t ∈ ball (0 : ℂ) 2, ∀ i : ℤ, min J 0 ≤ i → i < max J 0 →
    let x₀c : ℂ := (F.phaseLift k_s (orb i) : ℂ)
    let w₀c : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
    let sh₀ : Bool := (F.sec k_s).sheet (orb i)
    let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
    let shifted := F.sectionLiftStep k_s sh₀ (x₀c + (Φ i t).1, w₀c + (Φ i t).2)
    Φ (i + 1) t = (shifted.1 - base.1, shifted.2 - base.2)

/-! ## 3. Construction of `RefArmCurveData` from `R15ValleySelection` -/

theorem exists_refArmCurveData {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_torus GoodDisk : Set Torus}
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)) {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    {dir : ℤ} (hdir : dir = -1 ∨ dir = 1)
    {v_J : ℝ × ℝ} (hv_norm : norm2 v_J ≤ 1)
    (hd_ge : 1 / Real.sqrt 2 ≤ det2 (x.2.1 (sidePeakDate (SL.H x) x.2.2 dir)) v_J)
    (hx₀_big : refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤
      ρ * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) :
    let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    let x₀ := ρ * dyadicBand b₀
    let J := sidePeakDate (SL.H x) x.2.2 dir
    let B_J := SL.H x J
    let d_J := det2 (x.2.1 J) v_J
    let W_J : ℝ × ℝ := matApp (transferMat (F.sec k_s).returnDeriv x.1 J 0)
      ((Real.exp (-B_J) / d_J) • v_J)
    let ε : ℝ := armPropEps ((2 - (1 + 1 / a_ref)) / 4)
    Nonempty (RefArmCurveData k_s F x.1 J B_J x₀ d_J v_J W_J ε) := by
  classical
  intro b₀ x₀ J B_J d_J W_J ε
  have hsh := r15Valley_ref_shape hD ha hd_nn hd_le hρ hx
  dsimp only at hsh
  have hdir_sh := hsh.2.2.2.2 dir hdir
  obtain ⟨ctx, hctx_orb, hctx_H, _hctx_e, _hctx_j, hctx_p, hctx_u, hctx_v, hctx_d, hctx_dmin,
      _hctx_CB, hctx_CT, hctx_κ, _hctx_W, hctx_mcut, hl_le_j, hstep_all, hblk⟩ :=
    r15Valley_ref_armCtx hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all hx hdir hv_norm hd_ge
  let l_ref := firstDropSide (SL.H x) (-1) x₀
  let p_J : ℕ := (J + (l_ref : ℤ)).toNat
  let lam₀ : ℝ := 1 + 1 / a_ref
  let κ : ℝ := (2 - lam₀) / 4
  have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
  have hlam₀_lt2 : lam₀ < 2 := by
    dsimp only [lam₀]; have : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha; linarith
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hε_pos : 0 < ε := by dsimp only [ε, armPropEps]; linarith
  have h25 : 25 * ε = κ := by dsimp only [ε, armPropEps]; ring
  have hε_lt : ε < 1 / 25 := by
    have : κ < 1 := by dsimp only [κ]; linarith only [hlam₀_pos, hlam₀_lt2]
    linarith only [h25, this]
  have hctx_ε : ctx.ε = ε := by dsimp only [ArmBlockCtx.ε, ε, κ, lam₀]; rw [hctx_κ]
  have hx₀_ge_ref : refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤ x₀ := hx₀_big
  have hx₀_ge_step : polyExpThresh (C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B)) ((5 / 4 : ℝ) * C_B) (ε / 2) ≤ x₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hx₀_ge_ref)
  have h10_ex : 10 ≤ ε * x₀ := by
    have := (div_le_iff₀ hε_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx₀_ge_ref))
    linarith only [this]
  have h12_exp : Real.exp (-3 : ℝ) ≤ 1 / 12 := by
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by rw [h3]; nlinarith only [Real.exp_one_gt_d9])
  have hx₀_ge_Mcut : ctx.M_cut + 2 ≤ x₀ := by
    have h1 := refArmDepthThresh_ge_Mcut C_B C_T d_shape a_ref L_cut
    dsimp only [ArmBlockCtx.M_cut]; rw [hctx_κ, _hctx_CB, hctx_CT, hctx_dmin, hctx_mcut]
    exact h1.trans hx₀_ge_ref
  have hx₀_ge2 : 2 ≤ x₀ := by linarith only [hx₀_ge_Mcut, ctx.M_cut_ge_two]
  have hΔ_ge_x₀ : ∀ i : ℕ, inSeg ctx.p l_ref i → x₀ ≤ ctx.Δ i := fun i hi => by
    rw [hctx_p] at hi; change x₀ ≤ ctx.H (i : ℤ) - ctx.u
    rw [hctx_H, hctx_u]; exact hdir_sh.2.2.2.2.1 i hi
  have hΔ_lref : ctx.Δ l_ref = x₀ := by
    change ctx.H (l_ref : ℤ) - ctx.u = x₀; rw [hctx_H, hctx_u]
    have hsub := lowerPairMap_H_sub SL (x, x₀) (l_ref : ℤ)
    rw [sub_self, SL.H_zero, zero_add] at hsub; exact hsub
  have h0_nn : 0 ≤ ctx.Δ ctx.p := by
    linarith only [hx₀_ge2, hΔ_ge_x₀ ctx.p ⟨min_le_left _ _, le_max_left _ _⟩]
  -- 1. Greedy chain `ch` from `ctx.p` toward `l_ref` with `M_stop := ctx.M_cut`
  obtain ⟨ch, _hdec, _hinc, hlast_seg, hstop⟩ :=
    exists_greedy_largeBlockChain ctx hl_le_j (M_stop := ctx.M_cut) le_rfl hblk
  set z_last : ℕ := ch.b (Fin.last ch.K)
  change inSeg ctx.p l_ref z_last at hlast_seg
  have hctx_p' : ctx.p = p_J := hctx_p
  have hΔ_zlast_ge : x₀ ≤ ctx.Δ z_last := hΔ_ge_x₀ z_last hlast_seg
  have hno_drop : ∀ i : ℕ, inSeg z_last l_ref i → ctx.Δ z_last - 1 < ctx.Δ i := by
    rcases hstop with hle | hnd
    · linarith only [hle, hx₀_ge_Mcut, hΔ_zlast_ge]
    · exact hnd
  have hΔ_zlast_lt : ctx.Δ z_last < x₀ + 1 := by
    have h1 := hno_drop l_ref ⟨min_le_right _ _, le_max_right _ _⟩
    rw [hΔ_lref] at h1; linarith only [h1]
  -- 2. Propagate holomorphically across `ch` via `arm_large_block_propagation`
  obtain ⟨P⟩ := ArmBlockCtx.arm_large_block_propagation ch h0_nn
  have h2_lt_expM : (2 : ℝ) < Real.exp (ctx.ε * ctx.M_cut) := by
    have h8 : 8 ≤ ctx.ε * ctx.M_cut := by
      have := mul_le_mul_of_nonneg_left ctx.M_cut_ge_eight_div_eps ctx.ε_pos.le
      rwa [mul_div_cancel₀ _ ctx.ε_pos.ne'] at this
    linarith only [h8, Real.add_one_le_exp (ctx.ε * ctx.M_cut)]
  have hball2_sub : ball (0 : ℂ) 2 ⊆ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) :=
    ball_subset_ball h2_lt_expM.le
  have hZlast_diff : DifferentiableOn ℂ (P.Z_bdry (Fin.last ch.K)) (ball 0 2) := by
    have hsub : ball (0 : ℂ) 2 ⊆ ball (0 : ℂ) (Real.exp (ctx.ε * (if _hk : (Fin.last ch.K).val = 0 then ctx.M_cut
        else ctx.Δ (ch.b ⟨(Fin.last ch.K).val - 1, by omega⟩)))) := by
      refine ball_subset_ball (h2_lt_expM.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ctx.ε_pos.le)))
      split_ifs with h0
      · exact le_rfl
      · exact ch.depth_ge_cut ⟨(Fin.last ch.K).val - 1, by simp at h0 ⊢; omega⟩
    exact (P.Z_bdry_diff (Fin.last ch.K)).mono hsub
  have hZlast_err : ∀ t ∈ ball (0 : ℂ) 2,
      cNorm (P.Z_bdry (Fin.last ch.K) t - t • ctx.X₀_c z_last) ≤
        ‖t‖ * Real.exp (-x₀ - 6 * ε * x₀) := fun t ht => by
    by_cases hK0 : ch.K = 0
    · have hfl0 : Fin.last ch.K = 0 := Fin.ext (by simp [hK0])
      have hz_eq : z_last = ctx.p := by dsimp only [z_last]; rw [hfl0, ch.b_zero]
      rw [hfl0, P.Z_zero_eq, hz_eq, sub_self, show (0 : ℂ × ℂ) = (0, 0) from rfl, cNorm_zero]
      positivity
    · let k_prev : Fin ch.K := ⟨ch.K - 1, by omega⟩
      have hsucc : k_prev.succ = Fin.last ch.K := Fin.ext (by simp [k_prev]; omega)
      have hprev_ge : x₀ ≤ ctx.Δ (ch.b k_prev.castSucc) := by
        have hdrop := ch.depth_drop k_prev; rw [hsucc] at hdrop
        change ctx.Δ z_last ≤ ctx.Δ (ch.b k_prev.castSucc) - 1 at hdrop
        linarith only [hΔ_zlast_ge, hdrop]
      have ht_prev : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k_prev.castSucc))) :=
        ball_subset_ball (h2_lt_expM.le.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k_prev) ctx.ε_pos.le))) ht
      have herr := P.Z_bdry_err_le k_prev t ht_prev
      rw [hsucc] at herr
      refine herr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg t))
      rw [hctx_ε] at *; nlinarith only [hΔ_zlast_ge, hprev_ge, hε_pos]
  set m_tail : ℝ := x₀ + 1
  have hC5_nn : 0 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith only [ctx.C_4_ge_two]
  have hZlast_norm : ∀ t ∈ ball (0 : ℂ) 2,
      cNorm (P.Z_bdry (Fin.last ch.K) t) ≤
        ctx.C_5 * (2 + m_tail) ^ ctx.C_5 * ‖t‖ * Real.exp (-x₀) := fun t ht => by
    have ht_dom : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * (if _hk : (Fin.last ch.K).val = 0 then ctx.M_cut
        else ctx.Δ (ch.b ⟨(Fin.last ch.K).val - 1, by omega⟩)))) := by
      refine ball_subset_ball (h2_lt_expM.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ctx.ε_pos.le))) ht
      split_ifs with h0
      · exact le_rfl
      · exact ch.depth_ge_cut ⟨(Fin.last ch.K).val - 1, by simp at h0 ⊢; omega⟩
    have hbd := P.Z_bdry_le (Fin.last ch.K) t ht_dom
    calc cNorm (P.Z_bdry (Fin.last ch.K) t)
        ≤ ctx.C_5 * (2 + ctx.Δ z_last) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.Δ z_last) := hbd
      _ ≤ ctx.C_5 * (2 + m_tail) ^ ctx.C_5 * ‖t‖ * Real.exp (-x₀) := by
          have hpow := Real.rpow_le_rpow (by linarith only [hx₀_ge2, hΔ_zlast_ge])
            (by linarith only [hΔ_zlast_lt] : 2 + ctx.Δ z_last ≤ 2 + m_tail) hC5_nn
          have hexp := Real.exp_le_exp.mpr (by linarith only [hΔ_zlast_ge] : -ctx.Δ z_last ≤ -x₀)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC5_nn) (norm_nonneg t))
            hexp (Real.exp_pos _).le (by positivity)
  -- 3. Final single `HasScaleTransferDisks` step from `z_last` to `l_ref`!
  have hm_tail_ge : ctx.M_cut ≤ m_tail := by linarith only [hx₀_ge_Mcut]
  have hm_tail_win : blockWinThreshold ctx.C_B ≤ m_tail := ctx.M_cut_ge_win.trans hm_tail_ge
  have htail_depth : ∀ i : ℕ, inSeg z_last l_ref i →
      x₀ ≤ ctx.Δ i ∧ ctx.Δ i ≤ (2 - 2 * κ) * m_tail := fun i hi => by
    have hi_pl : inSeg ctx.p l_ref i := by dsimp only [inSeg] at hlast_seg hi ⊢; omega
    refine ⟨hΔ_ge_x₀ i hi_pl, ?_⟩
    have hi_piece : if dir = -1 then 1 ≤ i ∧ i ≤ l_ref else l_ref ≤ i ∧ i < l_ref + firstDropSide (SL.H x) 1 x₀ := by
      have hpJ_side := hdir_sh.2.2.2.1; have hpJ_1 := hdir_sh.2.1; have hpJ_2 := hdir_sh.2.2.1
      rw [hctx_p'] at hi_pl; dsimp only [inSeg] at hi_pl
      rcases hdir with rfl | rfl
      · simp only [↓reduceIte] at hpJ_side ⊢
        change p_J < l_ref at hpJ_side; change 1 ≤ p_J at hpJ_1; omega
      · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hpJ_side ⊢
        change l_ref < p_J at hpJ_side; change p_J < l_ref + firstDropSide (SL.H x) 1 x₀ at hpJ_2; omega
    have hz_in : inSeg p_J i z_last := by
      rw [hctx_p'] at hlast_seg hi_pl; dsimp only [inSeg] at hlast_seg hi hi_pl ⊢; omega
    have hshape_i : ctx.Δ i ≤ lam₀ * ctx.Δ z_last + d_shape := by
      change ctx.H (i : ℤ) - ctx.u ≤ lam₀ * (ctx.H (z_last : ℤ) - ctx.u) + d_shape
      rw [hctx_H, hctx_u]; exact hdir_sh.2.2.2.2.2 i hi_piece z_last hz_in
    have hds_le : d_shape ≤ 2 * κ * m_tail := by
      have h1 : 4 * (d_shape + 2) / κ ≤ x₀ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx₀_ge_ref)
      have h2 := (div_le_iff₀ hκ_pos).mp h1
      linarith only [h2, hκ_pos, hd_nn]
    have hlam_eq : lam₀ = 2 - 4 * κ := by dsimp only [κ]; ring
    have hmul : lam₀ * ctx.Δ z_last < lam₀ * m_tail := mul_lt_mul_of_pos_left hΔ_zlast_lt hlam₀_pos
    rw [hlam_eq] at hmul hshape_i; linarith only [hmul, hshape_i, hds_le]
  have htail_T : ∀ i : ℕ, inSeg z_last l_ref i →
      eucOpNorm (ctx.T z_last i) ≤ Real.exp ((1 - κ) * m_tail) := fun i hi => by
    have hij : i ≤ ctx.j := hi.2.trans (max_le (ch.b_le_j (Fin.last ch.K)) hl_le_j)
    have htr := ctx.htri (ch.b_le_j (Fin.last ch.K)) hij
      (fun u hu1 hu2 => (htail_depth u (by dsimp only [inSeg] at hi ⊢; omega)).1)
    have hpow : ctx.C_T * (2 + |x₀|) ^ ctx.C_T * Real.exp 2 ≤ Real.exp ((κ / 2) * m_tail) := by
      rw [abs_of_nonneg (by linarith only [hx₀_ge2] : 0 ≤ x₀)]
      have h1 : 16 * ctx.C_T * Real.exp 2 * (2 + m_tail) ^ ctx.C_T ≤ Real.exp ((κ / 2) * m_tail) := by
        have hth : polyExpThresh (16 * C_T * Real.exp 2) C_T (κ / 2) ≤ m_tail := by
          have := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hx₀_ge_ref)
          linarith only [this]
        rw [hctx_CT]
        exact poly_le_exp_of_ge (by positivity) (by linarith only [hCT2]) (half_pos hκ_pos) hth
      have h2 : (2 + x₀) ^ ctx.C_T ≤ (2 + m_tail) ^ ctx.C_T :=
        Real.rpow_le_rpow (by linarith only [hx₀_ge2]) (by linarith only) (by linarith only [ctx.hCT])
      calc ctx.C_T * (2 + x₀) ^ ctx.C_T * Real.exp 2
          ≤ ctx.C_T * (2 + m_tail) ^ ctx.C_T * Real.exp 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith only [ctx.hCT])) (Real.exp_pos 2).le
        _ ≤ 16 * ctx.C_T * Real.exp 2 * (2 + m_tail) ^ ctx.C_T := by
            have hnn : 0 ≤ ctx.C_T * Real.exp 2 * (2 + m_tail) ^ ctx.C_T := by
              have := ctx.hCT; positivity
            linarith only [hnn]
        _ ≤ Real.exp ((κ / 2) * m_tail) := h1
    have hexp_rew : Real.exp (ctx.Δ z_last + ctx.Δ i - 2 * x₀) ≤ Real.exp 2 * Real.exp ((1 - 2 * κ) * m_tail) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hi_hi := (htail_depth i hi).2; linarith only [hΔ_zlast_lt, hi_hi]
    calc eucOpNorm (ctx.T z_last i)
        ≤ ctx.C_T * (2 + |x₀|) ^ ctx.C_T * Real.exp (ctx.Δ z_last + ctx.Δ i - 2 * x₀) := htr
      _ ≤ ctx.C_T * (2 + |x₀|) ^ ctx.C_T * (Real.exp 2 * Real.exp ((1 - 2 * κ) * m_tail)) :=
          mul_le_mul_of_nonneg_left hexp_rew (by have := ctx.hCT; positivity)
      _ = (ctx.C_T * (2 + |x₀|) ^ ctx.C_T * Real.exp 2) * Real.exp ((1 - 2 * κ) * m_tail) := by ring
      _ ≤ Real.exp ((κ / 2) * m_tail) * Real.exp ((1 - 2 * κ) * m_tail) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((1 - (3 / 2 : ℝ) * κ) * m_tail) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((1 - κ) * m_tail) := Real.exp_le_exp.mpr (by nlinarith only [hκ_pos, hx₀_ge2])
  let a_t : ℕ := min z_last l_ref
  let b_t : ℕ := max z_last l_ref
  have hwin := block_within_end_window ctx.hCB (a := a_t) (b := b_t) min_le_max
    (max_le (ch.b_le_j (Fin.last ch.K)) hl_le_j) ctx.hdepth hm_tail_win
    (fun i hi1 hi2 => (htail_depth i ⟨hi1, hi2⟩).2.trans (by nlinarith only [hκ_pos, hx₀_ge2]))
  have hdisk_tail : ∃ (Φ_t : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ_t : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      let I_t : Finset ℤ := Finset.Icc (a_t : ℤ) (b_t : ℤ)
      let M_t : ℝ := Finset.sup' I_t ⟨(z_last : ℤ), Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩⟩
        (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z_last : ℤ) i))
      let rad_t : ℝ := Real.exp (-(m_tail ^ (9 / 10 : ℝ))) / M_t
      (∀ ζ ∈ cBall rad_t, Φ_t (z_last : ℤ) ζ = ζ) ∧
      (∀ i ∈ I_t, Φ_t i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_t i) (cBall rad_t) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall rad_t → (Φ_t i (u, v)).1.im = 0 ∧ (Φ_t i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ cBall rad_t, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_t i) ζ w = cMatApp (DΦ_t i ζ) w)) ∧
      (∀ i : ℤ, (a_t : ℤ) ≤ i → i < (b_t : ℤ) → ∀ ζ ∈ cBall rad_t,
        ‖(Φ_t i ζ).1‖ ^ 2 + ‖(Φ_t i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
        let x₀c : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
        let w₀c : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
        let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + (Φ_t i ζ).1, w₀c + (Φ_t i ζ).2)
        Φ_t (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ i ∈ I_t, ∀ ζ ∈ cBall rad_t,
        let T_ai := transferMat (F.sec k_s).returnDeriv ctx.orb (z_last : ℤ) i
        ∀ p q : Fin 2, ‖DΦ_t i ζ p q - (T_ai p q : ℂ)‖ ≤
          eucOpNorm T_ai * (Real.exp (m_tail ^ (9 / 10 : ℝ)) * M_t * cNorm ζ)) := by
    have h1 : (a_t : ℤ) ≤ (z_last : ℤ) := by exact_mod_cast min_le_left z_last l_ref
    have h2 : (z_last : ℤ) ≤ (b_t : ℤ) := by exact_mod_cast le_max_left z_last l_ref
    rcases hwin with hL | hR
    · have ha_w : (((a_t : ℤ) - 0).natAbs : ℝ) ≤ ctx.W_const * m_tail ^ (4 / 3 : ℝ) := by
        rw [sub_zero, Int.natAbs_natCast]
        exact (hL a_t le_rfl min_le_max).trans (le_mul_of_one_le_left (by positivity) ctx.hW1)
      have hb_w : (((b_t : ℤ) - 0).natAbs : ℝ) ≤ ctx.W_const * m_tail ^ (4 / 3 : ℝ) := by
        rw [sub_zero, Int.natAbs_natCast]
        exact (hL b_t min_le_max le_rfl).trans (le_mul_of_one_le_left (by positivity) ctx.hW1)
      exact ctx.hdisk0 m_tail (ctx.M_cut_ge_m_cut.trans hm_tail_ge) (a_t : ℤ) (b_t : ℤ) (z_last : ℤ) h1 h2 ha_w hb_w
    · have ha_w : (((a_t : ℤ) - (ctx.j : ℤ)).natAbs : ℝ) ≤ ctx.W_const * m_tail ^ (4 / 3 : ℝ) := by
        have heq : ((a_t : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - a_t := by
          have := (min_le_max : a_t ≤ b_t).trans (max_le (ch.b_le_j (Fin.last ch.K)) hl_le_j); omega
        rw [heq]; exact (hR a_t le_rfl min_le_max).trans (le_mul_of_one_le_left (by positivity) ctx.hW1)
      have hb_w : (((b_t : ℤ) - (ctx.j : ℤ)).natAbs : ℝ) ≤ ctx.W_const * m_tail ^ (4 / 3 : ℝ) := by
        have heq : ((b_t : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - b_t := by
          have := max_le (ch.b_le_j (Fin.last ch.K)) hl_le_j; omega
        rw [heq]; exact (hR b_t min_le_max le_rfl).trans (le_mul_of_one_le_left (by positivity) ctx.hW1)
      exact ctx.hdiskj m_tail (ctx.M_cut_ge_m_cut.trans hm_tail_ge) (a_t : ℤ) (b_t : ℤ) (z_last : ℤ) h1 h2 ha_w hb_w
  obtain ⟨Φ_t, DΦ_t, hΦt_a, hΦt_reg, hΦt_step, hΦt_der⟩ := hdisk_tail
  let I_t : Finset ℤ := Finset.Icc (a_t : ℤ) (b_t : ℤ)
  let M_t : ℝ := Finset.sup' I_t ⟨(z_last : ℤ), Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩⟩
    (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z_last : ℤ) i))
  let rad_t : ℝ := Real.exp (-(m_tail ^ (9 / 10 : ℝ))) / M_t
  have hMt_ge1 : 1 ≤ M_t := by
    have h1 := Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z_last : ℤ) i))
      (Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩ : (z_last : ℤ) ∈ I_t)
    rw [show transferMat (F.sec k_s).returnDeriv ctx.orb (z_last : ℤ) (z_last : ℤ) = 1 by simp [transferMat, forwardTransfer]] at h1
    have hone : (1 : ℝ) ≤ eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0)
      have hn : norm2 (1, 0) = 1 := by simp [norm2, normSq2]
      rwa [show matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0) = (1, 0) by simp [matApp], hn, mul_one] at h
    exact hone.trans h1
  have hMt_le : M_t ≤ Real.exp ((1 - κ) * m_tail) :=
    Finset.sup'_le _ _ fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      let n_i : ℕ := i.toNat
      have hn_eq : (n_i : ℤ) = i := Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) hi1)
      rw [← hn_eq]; exact htail_T n_i ⟨by omega, by omega⟩
  have hrad_t_pos : 0 < rad_t := div_pos (Real.exp_pos _) (by linarith only [hMt_ge1])
  have hm910 : m_tail ^ (9 / 10 : ℝ) ≤ ε * m_tail := by
    have h1 : ctx.ε⁻¹ ^ (10 : ℕ) ≤ m_tail := ctx.M_cut_ge_rpow.trans hm_tail_ge
    rw [hctx_ε] at h1
    exact rpow_nine_tenths_le_mul hε_pos (by linarith only [hx₀_ge2]) h1
  have hpoly_mt : 8 * ctx.C_T * ctx.C_5 * (2 + m_tail) ^ (ctx.C_T + ctx.C_5) ≤ Real.exp (2 * ε * m_tail) := by
    have hth : polyExpThresh (8 * C_T * (2 * (C_T * max 1 (1 / Real.sqrt 2)⁻¹)))
        (C_T + 2 * (C_T * max 1 (1 / Real.sqrt 2)⁻¹)) (2 * ε) ≤ m_tail := by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hx₀_ge_ref)
      linarith only [this]
    have hC5_eq : ctx.C_5 = 2 * (C_T * max 1 (1 / Real.sqrt 2)⁻¹) := by
      dsimp only [ArmBlockCtx.C_5, ArmBlockCtx.C_4]; rw [hctx_CT, hctx_dmin]
    rw [hctx_CT, hC5_eq]
    exact poly_le_exp_of_ge (by positivity) (by positivity) (by positivity) hth
  have hZlast_in_rad : ∀ t ∈ ball (0 : ℂ) 2, P.Z_bdry (Fin.last ch.K) t ∈ cBall rad_t ∧
      Real.exp (m_tail ^ (9 / 10 : ℝ)) * M_t * cNorm (P.Z_bdry (Fin.last ch.K) t) ≤
        Real.exp (-10 * ε * x₀) := fun t ht => by
    have ht2 : ‖t‖ < 2 := by rwa [mem_ball, dist_zero_right] at ht
    have hC5_le : 2 * ctx.C_5 * (2 + m_tail) ^ ctx.C_5 ≤ Real.exp (2 * ε * m_tail) := by
      have hpow1 : (1 : ℝ) ≤ (2 + m_tail) ^ ctx.C_T := Real.one_le_rpow (by linarith only [hx₀_ge2]) (by linarith only [ctx.hCT])
      have hsplit : (2 + m_tail) ^ (ctx.C_T + ctx.C_5) = (2 + m_tail) ^ ctx.C_T * (2 + m_tail) ^ ctx.C_5 :=
        Real.rpow_add (by linarith only [hx₀_ge2]) _ _
      have hct : 2 ≤ ctx.C_T := ctx.hCT
      have hp5 : 0 ≤ (2 + m_tail) ^ ctx.C_5 := Real.rpow_nonneg (by linarith only [hx₀_ge2]) ctx.C_5
      rw [hsplit] at hpoly_mt
      have h1 : 2 * ctx.C_5 * (2 + m_tail) ^ ctx.C_5 ≤
          8 * ctx.C_T * ctx.C_5 * ((2 + m_tail) ^ ctx.C_T * (2 + m_tail) ^ ctx.C_5) := by
        have h2 : 2 * ctx.C_5 ≤ 8 * ctx.C_T * ctx.C_5 := by nlinarith only [hct, hC5_nn]
        have h3 : (2 + m_tail) ^ ctx.C_5 ≤ (2 + m_tail) ^ ctx.C_T * (2 + m_tail) ^ ctx.C_5 :=
          le_mul_of_one_le_left hp5 hpow1
        exact mul_le_mul h2 h3 hp5 (by positivity)
      exact h1.trans hpoly_mt
    have hprod : Real.exp (m_tail ^ (9 / 10 : ℝ)) * M_t * cNorm (P.Z_bdry (Fin.last ch.K) t) ≤
        Real.exp (-10 * ε * x₀) := by
      calc Real.exp (m_tail ^ (9 / 10 : ℝ)) * M_t * cNorm (P.Z_bdry (Fin.last ch.K) t)
          ≤ Real.exp (ε * m_tail) * Real.exp ((1 - κ) * m_tail) *
              (ctx.C_5 * (2 + m_tail) ^ ctx.C_5 * 2 * Real.exp (-x₀)) := by
              refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hm910) hMt_le (by linarith only [hMt_ge1]) (Real.exp_pos _).le)
                ((hZlast_norm t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2.le (by positivity))
                  (Real.exp_pos _).le)) (cNorm_nonneg _) (by positivity)
        _ = (2 * ctx.C_5 * (2 + m_tail) ^ ctx.C_5) *
              (Real.exp (ε * m_tail) * Real.exp ((1 - κ) * m_tail) * Real.exp (-x₀)) := by ring
        _ ≤ Real.exp (2 * ε * m_tail) *
              (Real.exp (ε * m_tail) * Real.exp ((1 - κ) * m_tail) * Real.exp (-x₀)) :=
              mul_le_mul_of_nonneg_right hC5_le (by positivity)
        _ = Real.exp ((1 + 3 * ε - κ) * m_tail - x₀) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-10 * ε * x₀) := Real.exp_le_exp.mpr (by nlinarith only [h25, hε_pos, h10_ex])
    refine ⟨(mem_cBall_iff hrad_t_pos).mpr ?_, hprod⟩
    dsimp only [rad_t]
    rw [lt_div_iff₀ (by linarith only [hMt_ge1] : 0 < M_t), mul_comm, Real.exp_neg, ← one_div,
      lt_div_iff₀ (Real.exp_pos _)]
    have hlt1 : Real.exp (m_tail ^ (9 / 10 : ℝ)) * M_t * cNorm (P.Z_bdry (Fin.last ch.K) t) < 1 :=
      hprod.trans_lt (Real.exp_lt_one_iff.mpr (by nlinarith only [hε_pos, hx₀_ge2]))
    linarith only [hlt1]
  -- 4. Define the glued curve `Φ_arm` in `x`'s coordinates (shifted by `l_ref`)
  let Φ_raw : ℤ → ℂ → ℂ × ℂ := fun k t =>
    if inSeg ctx.p z_last k.toNat ∧ 0 ≤ k then glueArmZ P t k
    else Φ_t k (P.Z_bdry (Fin.last ch.K) t)
  let Φ_arm : ℤ → ℂ → ℂ × ℂ := fun i t => Φ_raw (i + (l_ref : ℤ)) t
  have hΦ_raw_zlast : ∀ t ∈ ball (0 : ℂ) 2, Φ_raw (z_last : ℤ) t = P.Z_bdry (Fin.last ch.K) t := fun t ht => by
    have hin : inSeg ctx.p z_last (z_last : ℤ).toNat ∧ (0 : ℤ) ≤ (z_last : ℤ) :=
      ⟨by rw [Int.toNat_natCast]; exact ⟨min_le_right _ _, le_max_right _ _⟩, Int.natCast_nonneg _⟩
    dsimp only [Φ_raw]; rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
    exact (glueArmZ_spec P (hball2_sub ht)).2.1 (Fin.last ch.K)
  have hΦ_raw_tail : ∀ k : ℕ, inSeg z_last l_ref k → ∀ t ∈ ball (0 : ℂ) 2,
      Φ_raw (k : ℤ) t = Φ_t (k : ℤ) (P.Z_bdry (Fin.last ch.K) t) := fun k hk t ht => by
    by_cases hkz : k = z_last
    · subst hkz; rw [hΦ_raw_zlast t ht, hΦt_a _ (hZlast_in_rad t ht).1]
    · have hnotin : ¬ (inSeg ctx.p z_last (k : ℤ).toNat ∧ (0 : ℤ) ≤ (k : ℤ)) := fun ⟨h1, _⟩ => by
        rw [Int.toNat_natCast] at h1; dsimp only [inSeg] at hlast_seg hk h1; omega
      dsimp only [Φ_raw]; rw [ite_eq_right_iff.mpr (fun h => absurd h hnotin)]
  -- 5. Valley error on `ball 0 2` and identification `exp (-x₀) • W_J = ctx.X₀ l_ref`
  have hpJ_cast : (p_J : ℤ) = J + (l_ref : ℤ) := hdir_sh.1
  have hΔp_eq : ctx.Δ ctx.p = B_J + x₀ := by
    change ctx.H (ctx.p : ℤ) - ctx.u = B_J + x₀
    rw [hctx_H, hctx_u, hctx_p']
    have hsub := lowerPairMap_H_sub SL (x, x₀) (p_J : ℤ)
    rw [show (p_J : ℤ) - (l_ref : ℤ) = J by omega] at hsub; exact hsub
  have hWJ_eq : Real.exp x₀ • ctx.X₀ l_ref = W_J := by
    have htr_sh : transferMat (F.sec k_s).returnDeriv ctx.orb (ctx.p : ℤ) (l_ref : ℤ) =
        transferMat (F.sec k_s).returnDeriv x.1 J 0 := by
      rw [hctx_orb, hctx_p']
      have hsh_orb : (lowerPairMap SL (x, x₀)).1.1 = fun s : ℤ => x.1 (-(l_ref : ℤ) + s) :=
        funext fun s => by change x.1 (s + -(l_ref : ℤ)) = _; rw [add_comm]
      rw [hsh_orb, transferMat_shift (F.sec k_s).returnDeriv x.1 (-(l_ref : ℤ)) (p_J : ℤ) (l_ref : ℤ)]
      congr 1 <;> omega
    dsimp only [ArmBlockCtx.X₀, ArmBlockCtx.T, W_J]
    rw [htr_sh, hΔp_eq, hctx_d, hctx_v]
    have hvec : Real.exp x₀ • (Real.exp (-(B_J + x₀)) • d_J⁻¹ • v_J) = (Real.exp (-B_J) / d_J) • v_J := by
      rw [smul_smul, smul_smul, div_eq_mul_inv]; congr 1
      rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [← hvec]; ext <;> simp [matApp] <;> ring
  have hX0_lref_eq : ctx.X₀_c l_ref =
      (((Real.exp (-x₀) * W_J.1 : ℝ) : ℂ), ((Real.exp (-x₀) * W_J.2 : ℝ) : ℂ)) := by
    have h1 : ctx.X₀ l_ref = Real.exp (-x₀) • W_J := by
      rw [← hWJ_eq, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    dsimp only [ArmBlockCtx.X₀_c]; rw [h1]; rfl
  have hval_err_ball : ∀ t ∈ ball (0 : ℂ) 2,
      cNorm (Φ_arm 0 t - t • ctx.X₀_c l_ref) ≤ (1 / 6 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀) := fun t ht => by
    have ht2 : ‖t‖ < 2 := by rwa [mem_ball, dist_zero_right] at ht
    have h0_eq : Φ_arm 0 t = Φ_t (l_ref : ℤ) (P.Z_bdry (Fin.last ch.K) t) := by
      dsimp only [Φ_arm]; rw [zero_add]
      exact hΦ_raw_tail l_ref ⟨min_le_right _ _, le_max_right _ _⟩ t ht
    rw [h0_eq]
    have hl_mem : (l_ref : ℤ) ∈ I_t :=
      Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right _ _, by exact_mod_cast le_max_right _ _⟩
    have hreg := hΦt_reg (l_ref : ℤ) hl_mem
    have hsb := single_block_holomorphic_error hrad_t_pos (by linarith only [hMt_ge1] : 0 ≤ M_t) hreg.1 hreg.2.1
      hreg.2.2.2 (hΦt_der (l_ref : ℤ) hl_mem) (hZlast_in_rad t ht).1
    have hT_lref : eucOpNorm (ctx.T z_last l_ref) ≤ ctx.C_T * (2 + x₀) ^ ctx.C_T * Real.exp 1 := by
      have htr := ctx.htri (ch.b_le_j (Fin.last ch.K)) hl_le_j (fun u hu1 hu2 => (htail_depth u ⟨hu1, hu2⟩).1)
      change eucOpNorm (ctx.T z_last l_ref) ≤
        ctx.C_T * (2 + |x₀|) ^ ctx.C_T * Real.exp (ctx.Δ z_last + ctx.Δ l_ref - 2 * x₀) at htr
      rw [abs_of_nonneg (by linarith only [hx₀_ge2] : 0 ≤ x₀), hΔ_lref] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hΔ_zlast_lt]))
        (by have := ctx.hCT; positivity))
    have hdecomp : Φ_t (l_ref : ℤ) (P.Z_bdry (Fin.last ch.K) t) - t • ctx.X₀_c l_ref =
        (Φ_t (l_ref : ℤ) (P.Z_bdry (Fin.last ch.K) t) - cMatApp (cMatOfReal (ctx.T z_last l_ref)) (P.Z_bdry (Fin.last ch.K) t)) +
        cMatApp (cMatOfReal (ctx.T z_last l_ref)) (P.Z_bdry (Fin.last ch.K) t - t • ctx.X₀_c z_last) := by
      rw [cMatApp_sub, cMatApp_smul, ctx.X₀_c_trans]; abel
    have htri1 := (congrArg cNorm hdecomp).trans_le (cNorm_triangle _ _)
    have h1 : cNorm (Φ_t (l_ref : ℤ) (P.Z_bdry (Fin.last ch.K) t) -
          cMatApp (cMatOfReal (ctx.T z_last l_ref)) (P.Z_bdry (Fin.last ch.K) t)) ≤
        (1 / 12 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀) := by
      have hpow_le : (2 + x₀) ^ ctx.C_T * (2 + m_tail) ^ ctx.C_5 ≤ (2 + m_tail) ^ (ctx.C_T + ctx.C_5) := by
        rw [Real.rpow_add (by linarith only [hx₀_ge2])]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by linarith only [hx₀_ge2]) (by linarith only) (by linarith only [ctx.hCT])) (by positivity)
      have hsmall : Real.exp 1 * Real.exp (2 * ε * m_tail) * Real.exp (-10 * ε * x₀) ≤
          (1 / 12 : ℝ) * Real.exp (-2 * ε * x₀) := by
        rw [← Real.exp_add, ← Real.exp_add]
        calc Real.exp (1 + 2 * ε * m_tail + -10 * ε * x₀)
            ≤ Real.exp (-3 + -2 * ε * x₀) := Real.exp_le_exp.mpr (by nlinarith only [h10_ex, hε_lt])
          _ = Real.exp (-3) * Real.exp (-2 * ε * x₀) := Real.exp_add _ _
          _ ≤ (1 / 12 : ℝ) * Real.exp (-2 * ε * x₀) := mul_le_mul_of_nonneg_right h12_exp (Real.exp_pos _).le
      calc cNorm (Φ_t (l_ref : ℤ) (P.Z_bdry (Fin.last ch.K) t) -
              cMatApp (cMatOfReal (ctx.T z_last l_ref)) (P.Z_bdry (Fin.last ch.K) t))
          ≤ 2 * eucOpNorm (ctx.T z_last l_ref) *
              (Real.exp (m_tail ^ (9 / 10 : ℝ)) * M_t * cNorm (P.Z_bdry (Fin.last ch.K) t)) *
              cNorm (P.Z_bdry (Fin.last ch.K) t) := hsb.1
        _ ≤ 2 * (ctx.C_T * (2 + x₀) ^ ctx.C_T * Real.exp 1) * Real.exp (-10 * ε * x₀) *
              (ctx.C_5 * (2 + m_tail) ^ ctx.C_5 * 2 * Real.exp (-x₀)) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hT_lref zero_le_two) (hZlast_in_rad t ht).2
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith only [hMt_ge1])) (cNorm_nonneg _))
                (by have := ctx.hCT; positivity))
                ((hZlast_norm t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2.le (by positivity))
                  (Real.exp_pos _).le)) (cNorm_nonneg _) (by have := ctx.hCT; positivity)
        _ ≤ (8 * ctx.C_T * ctx.C_5 * (2 + m_tail) ^ (ctx.C_T + ctx.C_5)) *
              (Real.exp 1 * Real.exp (-10 * ε * x₀) * Real.exp (-x₀)) := by
              have hmul : 4 * ctx.C_T * ctx.C_5 * ((2 + x₀) ^ ctx.C_T * (2 + m_tail) ^ ctx.C_5) ≤
                  8 * ctx.C_T * ctx.C_5 * (2 + m_tail) ^ (ctx.C_T + ctx.C_5) := by
                have hct : 0 ≤ ctx.C_T := by linarith only [ctx.hCT]
                have h1 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 4 * ctx.C_T * ctx.C_5)
                have hnn : 0 ≤ ctx.C_T * ctx.C_5 * (2 + m_tail) ^ (ctx.C_T + ctx.C_5) := by positivity
                linarith only [h1, hnn]
              calc 2 * (ctx.C_T * (2 + x₀) ^ ctx.C_T * Real.exp 1) * Real.exp (-10 * ε * x₀) *
                    (ctx.C_5 * (2 + m_tail) ^ ctx.C_5 * 2 * Real.exp (-x₀))
                  = (4 * ctx.C_T * ctx.C_5 * ((2 + x₀) ^ ctx.C_T * (2 + m_tail) ^ ctx.C_5)) *
                      (Real.exp 1 * Real.exp (-10 * ε * x₀) * Real.exp (-x₀)) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hmul (by positivity)
        _ ≤ Real.exp (2 * ε * m_tail) * (Real.exp 1 * Real.exp (-10 * ε * x₀) * Real.exp (-x₀)) :=
              mul_le_mul_of_nonneg_right hpoly_mt (by positivity)
        _ = (Real.exp 1 * Real.exp (2 * ε * m_tail) * Real.exp (-10 * ε * x₀)) * Real.exp (-x₀) := by ring
        _ ≤ ((1 / 12 : ℝ) * Real.exp (-2 * ε * x₀)) * Real.exp (-x₀) :=
              mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
        _ = (1 / 12 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : cNorm (cMatApp (cMatOfReal (ctx.T z_last l_ref)) (P.Z_bdry (Fin.last ch.K) t - t • ctx.X₀_c z_last)) ≤
        (1 / 12 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀) := by
      have hCT_le : 2 * ctx.C_T * (2 + x₀) ^ ctx.C_T ≤ Real.exp (2 * ε * m_tail) := by
        have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith only [ctx.C_4_ge_two]
        have hpow1 : (1 : ℝ) ≤ (2 + m_tail) ^ ctx.C_5 := Real.one_le_rpow (by linarith only [hx₀_ge2]) hC5_nn
        have hpow2 : (2 + x₀) ^ ctx.C_T ≤ (2 + m_tail) ^ ctx.C_T :=
          Real.rpow_le_rpow (by linarith only [hx₀_ge2]) (by linarith only) (by linarith only [ctx.hCT])
        have hsplit : (2 + m_tail) ^ (ctx.C_T + ctx.C_5) = (2 + m_tail) ^ ctx.C_T * (2 + m_tail) ^ ctx.C_5 :=
          Real.rpow_add (by linarith only [hx₀_ge2]) _ _
        rw [hsplit] at hpoly_mt
        have hct : 0 ≤ ctx.C_T := by linarith only [ctx.hCT]
        have hpT : 0 ≤ (2 + m_tail) ^ ctx.C_T := Real.rpow_nonneg (by linarith only [hx₀_ge2]) ctx.C_T
        have h1 : 2 * ctx.C_T * (2 + x₀) ^ ctx.C_T ≤ 8 * ctx.C_T * ctx.C_5 * ((2 + m_tail) ^ ctx.C_T * (2 + m_tail) ^ ctx.C_5) :=
          mul_le_mul (by nlinarith only [hct, hC5_ge4]) (hpow2.trans (le_mul_of_one_le_right hpT hpow1)) (by positivity) (by positivity)
        exact h1.trans hpoly_mt
      have hsmall : Real.exp 1 * Real.exp (2 * ε * m_tail) * Real.exp (-6 * ε * x₀) ≤
          (1 / 12 : ℝ) * Real.exp (-2 * ε * x₀) := by
        rw [← Real.exp_add, ← Real.exp_add]
        calc Real.exp (1 + 2 * ε * m_tail + -6 * ε * x₀)
            ≤ Real.exp (-3 + -2 * ε * x₀) := Real.exp_le_exp.mpr (by nlinarith only [h10_ex, hε_lt])
          _ = Real.exp (-3) * Real.exp (-2 * ε * x₀) := Real.exp_add _ _
          _ ≤ (1 / 12 : ℝ) * Real.exp (-2 * ε * x₀) := mul_le_mul_of_nonneg_right h12_exp (Real.exp_pos _).le
      calc cNorm (cMatApp (cMatOfReal (ctx.T z_last l_ref)) (P.Z_bdry (Fin.last ch.K) t - t • ctx.X₀_c z_last))
          ≤ eucOpNorm (ctx.T z_last l_ref) * cNorm (P.Z_bdry (Fin.last ch.K) t - t • ctx.X₀_c z_last) :=
            cNorm_cMatOfReal_app_le _ _
        _ ≤ (ctx.C_T * (2 + x₀) ^ ctx.C_T * Real.exp 1) * (2 * Real.exp (-x₀ - 6 * ε * x₀)) :=
            mul_le_mul hT_lref ((hZlast_err t ht).trans (mul_le_mul_of_nonneg_right ht2.le (Real.exp_pos _).le))
              (cNorm_nonneg _) (by have := ctx.hCT; positivity)
        _ = (2 * ctx.C_T * (2 + x₀) ^ ctx.C_T) * (Real.exp 1 * Real.exp (-6 * ε * x₀) * Real.exp (-x₀)) := by
            rw [show -x₀ - 6 * ε * x₀ = -6 * ε * x₀ + -x₀ by ring, Real.exp_add]; ring
        _ ≤ Real.exp (2 * ε * m_tail) * (Real.exp 1 * Real.exp (-6 * ε * x₀) * Real.exp (-x₀)) :=
            mul_le_mul_of_nonneg_right hCT_le (by positivity)
        _ = (Real.exp 1 * Real.exp (2 * ε * m_tail) * Real.exp (-6 * ε * x₀)) * Real.exp (-x₀) := by ring
        _ ≤ ((1 / 12 : ℝ) * Real.exp (-2 * ε * x₀)) * Real.exp (-x₀) :=
            mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
        _ = (1 / 12 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith only [htri1, h1, h2]
  -- 6. Prove `RefArmCurveData` fields cleanly
  have hex_blk : ch.K ≠ 0 → ∀ k : ℕ, inSeg ctx.p z_last k →
      ∃ kb : Fin ch.K, inSeg (ch.b kb.castSucc) (ch.b kb.succ) k := fun hK0 k hkz => by
    suffices ∀ r : ℕ, (hr : r ≤ ch.K) → inSeg (ch.b 0) (ch.b ⟨r, Nat.lt_succ_of_le hr⟩) k →
        k = ch.b 0 ∨ ∃ kb : Fin ch.K, inSeg (ch.b kb.castSucc) (ch.b kb.succ) k by
      have hz_fin : z_last = ch.b ⟨ch.K, Nat.lt_succ_self ch.K⟩ := rfl
      rw [← ch.b_zero, hz_fin] at hkz
      rcases this ch.K le_rfl hkz with rfl | hex
      · exact ⟨⟨0, Nat.pos_of_ne_zero hK0⟩, min_le_left _ _, le_max_left _ _⟩
      · exact hex
    intro r
    induction r with
    | zero =>
      intro _ hk0
      have h0eq : (⟨0, Nat.lt_succ_of_le (Nat.zero_le ch.K)⟩ : Fin (ch.K + 1)) = 0 := rfl
      rw [h0eq] at hk0; left; dsimp only [inSeg] at hk0; omega
    | succ m ih =>
      intro hm hk1
      by_cases hm_in : inSeg (ch.b 0) (ch.b ⟨m, by omega⟩) k
      · exact ih (by omega) hm_in
      · right; refine ⟨⟨m, hm⟩, ?_⟩
        have hcs : ch.b (⟨m, hm⟩ : Fin ch.K).castSucc = ch.b ⟨m, by omega⟩ := rfl
        have hsc : ch.b (⟨m, hm⟩ : Fin ch.K).succ = ch.b ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        rw [hcs, hsc]; dsimp only [inSeg] at hk1 hm_in ⊢; omega
  have hΦ_diff : ∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → DifferentiableOn ℂ (Φ_arm i) (ball 0 2) := fun i hi1 hi2 => by
    have hk_nn : 0 ≤ i + (l_ref : ℤ) := by have := hdir_sh.2.1; omega
    let k : ℕ := (i + (l_ref : ℤ)).toNat
    have hk_eq : (k : ℤ) = i + (l_ref : ℤ) := Int.toNat_of_nonneg hk_nn
    have hk_pl : inSeg ctx.p l_ref k := by rw [hctx_p']; dsimp only [inSeg]; omega
    by_cases hkz : inSeg ctx.p z_last k
    · have hcongr : ∀ t ∈ ball (0 : ℂ) 2, Φ_arm i t = glueArmZ P t (k : ℤ) := fun t _ => by
        dsimp only [Φ_arm, Φ_raw]; rw [← hk_eq, Int.toNat_natCast]
        simp only [hkz, Int.natCast_nonneg, and_self, ↓reduceIte]
      have hd_g : DifferentiableOn ℂ (fun t => glueArmZ P t (k : ℤ)) (ball 0 2) := by
        by_cases hK0 : ch.K = 0
        · have hz_p : z_last = ctx.p := by dsimp only [z_last]; rw [show Fin.last ch.K = 0 from Fin.ext (by simp [hK0]), ch.b_zero]
          have hkp : k = ctx.p := by dsimp only [inSeg] at hkz; rw [hz_p, min_self, max_self] at hkz; omega
          rw [hkp]
          refine (differentiable_id.smul_const (ctx.X₀_c ctx.p)).differentiableOn.congr fun t ht => ?_
          have h1 := (glueArmZ_spec P (hball2_sub ht)).2.1 0
          rw [ch.b_zero, P.Z_zero_eq] at h1; exact h1
        · obtain ⟨kb, hkb⟩ := hex_blk hK0 k hkz
          have hsub_kb : ball (0 : ℂ) 2 ⊆ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b kb.castSucc))) :=
            ball_subset_ball (h2_lt_expM.le.trans (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (ch.depth_ge_cut kb) ctx.ε_pos.le)))
          exact ((P.Z_blk_diff kb k hkb).mono hsub_kb).congr fun t ht => (glueArmZ_spec P (hball2_sub ht)).1 kb k hkb
      exact hd_g.congr hcongr
    · have hk_tl : inSeg z_last l_ref k := by dsimp only [inSeg] at hlast_seg hk_pl hkz ⊢; omega
      have hk_mem : (k : ℤ) ∈ I_t := Finset.mem_Icc.mpr ⟨by exact_mod_cast hk_tl.1, by exact_mod_cast hk_tl.2⟩
      have hcomp := (hΦt_reg (k : ℤ) hk_mem).2.1.comp hZlast_diff fun t ht => (hZlast_in_rad t ht).1
      exact hcomp.congr fun t ht => by dsimp only [Φ_arm]; rw [← hk_eq]; exact hΦ_raw_tail k hk_tl t ht
  have hΦ_zero : ∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → Φ_arm i 0 = (0, 0) := fun i hi1 hi2 => by
    have hk_nn : 0 ≤ i + (l_ref : ℤ) := by have := hdir_sh.2.1; omega
    let k : ℕ := (i + (l_ref : ℤ)).toNat
    have hk_eq : (k : ℤ) = i + (l_ref : ℤ) := Int.toNat_of_nonneg hk_nn
    have hk_pl : inSeg ctx.p l_ref k := by rw [hctx_p']; dsimp only [inSeg]; omega
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 2 := by simp
    by_cases hkz : inSeg ctx.p z_last k
    · dsimp only [Φ_arm, Φ_raw]; rw [← hk_eq, Int.toNat_natCast]
      simp only [hkz, Int.natCast_nonneg, and_self, ↓reduceIte]
      by_cases hK0 : ch.K = 0
      · have hz_p : z_last = ctx.p := by dsimp only [z_last]; rw [show Fin.last ch.K = 0 from Fin.ext (by simp [hK0]), ch.b_zero]
        have hkp : k = ctx.p := by dsimp only [inSeg] at hkz; rw [hz_p, min_self, max_self] at hkz; omega
        rw [hkp]
        have h1 := (glueArmZ_spec P (hball2_sub h0_mem)).2.1 0
        rw [ch.b_zero, P.Z_bdry_zero] at h1; exact h1
      · obtain ⟨kb, hkb⟩ := hex_blk hK0 k hkz
        rw [(glueArmZ_spec P (hball2_sub h0_mem)).1 kb k hkb]
        have h0_kb : (0 : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b kb.castSucc))) := by
          rw [mem_ball, dist_self]; exact Real.exp_pos _
        have hnorm0 := P.Z_blk_le kb k hkb 0 h0_kb
        rw [norm_zero, mul_zero, zero_mul] at hnorm0
        have h0c : cNorm (P.Z_blk kb (k : ℤ) 0) = 0 := le_antisymm hnorm0 (cNorm_nonneg _)
        unfold cNorm cNormSq at h0c
        have hsq0 : ‖(P.Z_blk kb (k : ℤ) 0).1‖ ^ 2 + ‖(P.Z_blk kb (k : ℤ) 0).2‖ ^ 2 = 0 := by
          have := congrArg (· ^ 2) h0c
          rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
        exact Prod.ext
          (norm_eq_zero.mp (by nlinarith only [hsq0, norm_nonneg (P.Z_blk kb (k : ℤ) 0).1, norm_nonneg (P.Z_blk kb (k : ℤ) 0).2]))
          (norm_eq_zero.mp (by nlinarith only [hsq0, norm_nonneg (P.Z_blk kb (k : ℤ) 0).1, norm_nonneg (P.Z_blk kb (k : ℤ) 0).2]))
    · have hk_tl : inSeg z_last l_ref k := by dsimp only [inSeg] at hlast_seg hk_pl hkz ⊢; omega
      have hk_mem : (k : ℤ) ∈ I_t := Finset.mem_Icc.mpr ⟨by exact_mod_cast hk_tl.1, by exact_mod_cast hk_tl.2⟩
      dsimp only [Φ_arm]; rw [← hk_eq, hΦ_raw_tail k hk_tl 0 h0_mem, P.Z_bdry_zero]
      exact (hΦt_reg (k : ℤ) hk_mem).1
  have hΦ_J : ∀ t ∈ ball (0 : ℂ) 2,
      Φ_arm J t = t • (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ),
                       ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ)) := fun t ht => by
    dsimp only [Φ_arm, Φ_raw]; rw [← hpJ_cast, Int.toNat_natCast]
    have hin : inSeg ctx.p z_last p_J ∧ (0 : ℤ) ≤ (p_J : ℤ) :=
      ⟨by rw [hctx_p']; exact ⟨min_le_left _ _, le_max_left _ _⟩, Int.natCast_nonneg _⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
    have h0 := (glueArmZ_spec P (hball2_sub ht)).2.1 0
    rw [ch.b_zero, P.Z_zero_eq] at h0; rw [← hctx_p', h0]
    have hTp : ctx.T ctx.p ctx.p = 1 := by simp [ArmBlockCtx.T, transferMat, forwardTransfer]
    congr 1; dsimp only [ArmBlockCtx.X₀_c, ArmBlockCtx.X₀]
    rw [hTp, show matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) _ = _ from sl2MatApp_one _,
      hΔp_eq, hctx_d, hctx_v, show -(B_J + x₀) = -B_J - x₀ by ring]
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> push_cast <;> ring
  have hΦ_real : ∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → ∀ t : ℝ, |t| < 2 →
      (Φ_arm i (t : ℂ)).1.im = 0 ∧ (Φ_arm i (t : ℂ)).2.im = 0 := fun i hi1 hi2 t ht => by
    have hk_nn : 0 ≤ i + (l_ref : ℤ) := by have := hdir_sh.2.1; omega
    let k : ℕ := (i + (l_ref : ℤ)).toNat
    have hk_eq : (k : ℤ) = i + (l_ref : ℤ) := Int.toNat_of_nonneg hk_nn
    have hk_pl : inSeg ctx.p l_ref k := by rw [hctx_p']; dsimp only [inSeg]; omega
    have ht_b : (t : ℂ) ∈ ball (0 : ℂ) 2 := by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
    by_cases hkz : inSeg ctx.p z_last k
    · dsimp only [Φ_arm, Φ_raw]; rw [← hk_eq, Int.toNat_natCast]
      simp only [hkz, Int.natCast_nonneg, and_self, ↓reduceIte]
      exact glueArmZ_real_all P (ht.trans h2_lt_expM) (k : ℤ)
    · have hk_tl : inSeg z_last l_ref k := by dsimp only [inSeg] at hlast_seg hk_pl hkz ⊢; omega
      have hk_mem : (k : ℤ) ∈ I_t := Finset.mem_Icc.mpr ⟨by exact_mod_cast hk_tl.1, by exact_mod_cast hk_tl.2⟩
      dsimp only [Φ_arm]; rw [← hk_eq, hΦ_raw_tail k hk_tl (t : ℂ) ht_b]
      have hre_z := P.Z_bdry_real (Fin.last ch.K) t (ht.trans h2_lt_expM)
      have hz_eq : P.Z_bdry (Fin.last ch.K) (t : ℂ) =
          (((P.Z_bdry (Fin.last ch.K) (t : ℂ)).1.re : ℂ), ((P.Z_bdry (Fin.last ch.K) (t : ℂ)).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl hre_z.1) (Complex.ext rfl hre_z.2)
      have hmem := (hZlast_in_rad (t : ℂ) ht_b).1
      rw [hz_eq] at hmem ⊢; exact (hΦt_reg (k : ℤ) hk_mem).2.2.1 _ _ hmem
  have hctx_orb_eq : ∀ k : ℤ, ctx.orb k = x.1 (k - (l_ref : ℤ)) := fun k => by
    rw [hctx_orb]; change x.1 (k + -(l_ref : ℤ)) = x.1 (k - (l_ref : ℤ)); rw [sub_eq_add_neg]
  have hstep_small : ∀ t : ℝ, |t| ≤ 1 → ∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 →
      (Φ_arm i (t : ℂ)).1.re ^ 2 + (Φ_arm i (t : ℂ)).2.re ^ 2 < ((F.sec k_s).stepBound (x.1 i))⁻¹ ^ 2 := fun t ht i hi1 hi2 => by
    let k : ℤ := i + (l_ref : ℤ)
    have hk_nn : 0 ≤ k := by have := hdir_sh.2.1; omega
    let kn : ℕ := k.toNat; have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk_nn
    have ht_b2 : (t : ℂ) ∈ ball (0 : ℂ) 2 := by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [ht]
    have hre := hΦ_real i hi1 hi2 t (by linarith only [ht])
    have horb_ki : ctx.orb k = x.1 i := by rw [hctx_orb_eq]; exact congrArg x.1 (add_sub_cancel_right i (l_ref : ℤ))
    rw [← horb_ki]
    have hsmall_cNorm : cNorm (Φ_arm i (t : ℂ)) < ((F.sec k_s).stepBound (ctx.orb k))⁻¹ →
        (Φ_arm i (t : ℂ)).1.re ^ 2 + (Φ_arm i (t : ℂ)).2.re ^ 2 < ((F.sec k_s).stepBound (ctx.orb k))⁻¹ ^ 2 := fun hlt => by
      have hsq := pow_lt_pow_left₀ hlt (cNorm_nonneg _) two_ne_zero
      rw [cNorm_sq] at hsq; unfold cNormSq at hsq
      rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hsq
      linarith only [hsq]
    by_cases hkz_in : inSeg ctx.p z_last kn ∧ kn < max ctx.p z_last
    · have hst := ((glueArmZ_spec P (hball2_sub ht_b2)).2.2 k (by rw [← hkn]; exact_mod_cast hkz_in.1.1)
        (by rw [← hkn]; exact_mod_cast hkz_in.2)).1
      have hraw_eq : Φ_arm i (t : ℂ) = glueArmZ P (t : ℂ) k := by
        change Φ_raw k (t : ℂ) = _; dsimp only [Φ_raw]
        exact ite_eq_left_iff.mpr (fun h => absurd ⟨hkz_in.1, hk_nn⟩ h)
      rw [hraw_eq] at hre ⊢
      rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hst
      linarith only [hst]
    · by_cases hkt_in : inSeg z_last l_ref kn ∧ kn < b_t
      · have hst := (hΦt_step k (by rw [← hkn]; exact_mod_cast hkt_in.1.1)
          (by rw [← hkn]; exact_mod_cast hkt_in.2) _ (hZlast_in_rad _ ht_b2).1).1
        have hraw_eq : Φ_arm i (t : ℂ) = Φ_t k (P.Z_bdry (Fin.last ch.K) (t : ℂ)) := by
          change Φ_raw k (t : ℂ) = _; rw [← hkn]; exact hΦ_raw_tail kn hkt_in.1 (t : ℂ) ht_b2
        rw [hraw_eq] at hre ⊢
        rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hst
        linarith only [hst]
      · refine hsmall_cNorm ?_
        have hB_pos : 0 < (F.sec k_s).stepBound (ctx.orb k) := by
          have := (SD.germ_spec (ctx.hcons.2 k).1).1; linarith only [this]
        by_cases hkp : kn = p_J
        · have hraw_p : Φ_arm i (t : ℂ) = (t : ℂ) • ctx.X₀_c ctx.p := by
            change Φ_raw k (t : ℂ) = _; rw [← hkn, hkp]; dsimp only [Φ_raw]
            have hin : inSeg ctx.p z_last (p_J : ℤ).toNat ∧ (0 : ℤ) ≤ (p_J : ℤ) :=
              ⟨by rw [Int.toNat_natCast, hctx_p']; exact ⟨min_le_left _ _, le_max_left _ _⟩, Int.natCast_nonneg _⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
            have h1 := (glueArmZ_spec P (hball2_sub ht_b2)).2.1 0
            rw [ch.b_zero, P.Z_zero_eq] at h1; rwa [← hctx_p']
          rw [hraw_p, cNorm_smul, Complex.norm_real, Real.norm_eq_abs]
          have hX0_p : cNorm (ctx.X₀_c ctx.p) ≤ Real.sqrt 2 * Real.exp (-ctx.Δ ctx.p) := by
            rw [ctx.cNorm_X₀_c_eq]
            have hTp : ctx.T ctx.p ctx.p = 1 := by simp [ArmBlockCtx.T, transferMat, forwardTransfer]
            dsimp only [ArmBlockCtx.X₀]; rw [hTp, show matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) _ = _ from sl2MatApp_one _,
              norm2_smul_eq, norm2_smul_eq, abs_of_pos (Real.exp_pos _), abs_inv]
            have hd_inv : |ctx.d|⁻¹ ≤ Real.sqrt 2 := by
              rw [hctx_d]; have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) (hd_ge.trans (le_abs_self _))
              simpa [one_div] using h1
            calc Real.exp (-ctx.Δ ctx.p) * (|ctx.d|⁻¹ * norm2 ctx.v)
                ≤ Real.exp (-ctx.Δ ctx.p) * (Real.sqrt 2 * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hd_inv ctx.hv (Real.sqrt_nonneg _) (by positivity)) (Real.exp_pos _).le
              _ = Real.sqrt 2 * Real.exp (-ctx.Δ ctx.p) := by ring
          have hΔp_ge : x₀ ≤ ctx.Δ ctx.p := hΔ_ge_x₀ ctx.p ⟨min_le_left _ _, le_max_left _ _⟩
          have hdepth_CB : ∀ i : ℕ, i ≤ ctx.j → ((min i (ctx.j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ ctx.H (i : ℤ) - ctx.u := by
            have := ctx.hdepth; rwa [_hctx_CB] at this
          have hsb_p : (F.sec k_s).stepBound (ctx.orb k) ≤ Real.exp ((ε / 2) * ctx.Δ ctx.p) := by
            rw [← hkn, hkp, ← hctx_p']
            have h1 := stepBound_le_of_depth_le hCB6 hstep_all hdepth_CB ctx.hpj (by linarith only [hx₀_ge2, hΔp_ge])
              (by linarith only [hx₀_ge2, hΔp_ge] : ctx.Δ ctx.p ≤ 2 * ctx.Δ ctx.p)
            exact h1.trans (poly_le_exp_of_ge (by positivity) (by positivity) (half_pos hε_pos) (hx₀_ge_step.trans hΔp_ge))
          have hinv_gt : Real.exp (-(ε / 2) * ctx.Δ ctx.p) ≤ ((F.sec k_s).stepBound (ctx.orb k))⁻¹ := by
            rw [show -(ε / 2) * ctx.Δ ctx.p = -((ε / 2) * ctx.Δ ctx.p) by ring, Real.exp_neg]
            exact inv_anti₀ hB_pos hsb_p
          have h10p : 10 ≤ ε * ctx.Δ ctx.p := by nlinarith only [h10_ex, hΔp_ge, hε_pos]
          calc |t| * cNorm (ctx.X₀_c ctx.p)
              ≤ 1 * (Real.sqrt 2 * Real.exp (-ctx.Δ ctx.p)) := mul_le_mul ht hX0_p (cNorm_nonneg _) zero_le_one
            _ < Real.exp 1 * Real.exp (-ctx.Δ ctx.p) := by
                rw [one_mul]; refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
                have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
                linarith only [h2, Real.exp_one_gt_d9]
            _ = Real.exp (1 - ctx.Δ ctx.p) := by rw [← Real.exp_add, sub_eq_add_neg]
            _ < Real.exp (-(ε / 2) * ctx.Δ ctx.p) := Real.exp_lt_exp.mpr (by nlinarith only [h10p, hε_lt, hε_pos])
            _ ≤ ((F.sec k_s).stepBound (ctx.orb k))⁻¹ := hinv_gt
        · have hkl : kn = l_ref := by
            have hpl : inSeg ctx.p l_ref kn := by rw [hctx_p']; dsimp only [inSeg]; omega
            dsimp only [inSeg, b_t] at hlast_seg hpl hkz_in hkt_in ⊢; omega
          have hdepth_CB : ∀ i : ℕ, i ≤ ctx.j → ((min i (ctx.j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ ctx.H (i : ℤ) - ctx.u := by
            have := ctx.hdepth; rwa [_hctx_CB] at this
          have hsb_l : (F.sec k_s).stepBound (ctx.orb k) ≤ Real.exp ((ε / 2) * x₀) := by
            rw [← hkn, hkl]
            have h1 := stepBound_le_of_depth_le hCB6 hstep_all hdepth_CB hl_le_j hx₀_ge2
              (by change ctx.Δ l_ref ≤ 2 * x₀; rw [hΔ_lref]; linarith only [hx₀_ge2])
            exact h1.trans (poly_le_exp_of_ge (by positivity) (by positivity) (half_pos hε_pos) hx₀_ge_step)
          have hinv_gt : Real.exp (-(ε / 2) * x₀) ≤ ((F.sec k_s).stepBound (ctx.orb k))⁻¹ := by
            rw [show -(ε / 2) * x₀ = -((ε / 2) * x₀) by ring, Real.exp_neg]
            exact inv_anti₀ hB_pos hsb_l
          have hi0 : i = 0 := by omega
          rw [hi0]
          have hX0_l : cNorm (ctx.X₀_c l_ref) ≤ ctx.C_4 * (2 + x₀) ^ ctx.C_4 * Real.exp (-x₀) := by
            rw [ctx.cNorm_X₀_c_eq]
            have := ctx.norm2_X₀_le hl_le_j (fun u hu => by rw [hΔ_lref]; exact hΔ_ge_x₀ u hu)
            rwa [hΔ_lref, abs_of_nonneg (by linarith only [hx₀_ge2] : 0 ≤ x₀)] at this
          have hC4_le : ctx.C_4 * (2 + x₀) ^ ctx.C_4 ≤ Real.exp (2 * ε * m_tail) := by
            have hpow1 : (2 + x₀) ^ ctx.C_4 ≤ (2 + m_tail) ^ (ctx.C_T + ctx.C_5) :=
              (Real.rpow_le_rpow (by linarith only [hx₀_ge2]) (by linarith only) (by linarith only [ctx.C_4_ge_two])).trans
                (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx₀_ge2])
                  (by dsimp only [ArmBlockCtx.C_5]; linarith only [ctx.hCT, ctx.C_4_ge_two]))
            have hC4_le8 : ctx.C_4 ≤ 8 * ctx.C_T * ctx.C_5 := by
              dsimp only [ArmBlockCtx.C_5]; nlinarith only [ctx.hCT, ctx.C_4_ge_two]
            exact (mul_le_mul hC4_le8 hpow1 (by positivity) (by have := ctx.hCT; positivity)).trans hpoly_mt
          have htri_l : cNorm (Φ_arm 0 (t : ℂ)) ≤
              cNorm (Φ_arm 0 (t : ℂ) - (t : ℂ) • ctx.X₀_c l_ref) + cNorm ((t : ℂ) • ctx.X₀_c l_ref) := by
            simpa only [sub_add_cancel] using cNorm_triangle (Φ_arm 0 (t : ℂ) - (t : ℂ) • ctx.X₀_c l_ref) ((t : ℂ) • ctx.X₀_c l_ref)
          have hhalf : Real.exp (-1 : ℝ) < 1 / 2 := by
            rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ two_pos (by linarith only [Real.exp_one_gt_d9])
          calc cNorm (Φ_arm 0 (t : ℂ))
              ≤ (1 / 6 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀) + 1 * (Real.exp (2 * ε * m_tail) * Real.exp (-x₀)) := by
                refine htri_l.trans (add_le_add (hval_err_ball (t : ℂ) ht_b2) ?_)
                rw [cNorm_smul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul ht (hX0_l.trans (mul_le_mul_of_nonneg_right hC4_le (Real.exp_pos _).le))
                  (cNorm_nonneg _) zero_le_one
            _ ≤ Real.exp (-x₀) + Real.exp (2 * ε * m_tail - x₀) := by
                rw [one_mul, ← Real.exp_add]
                refine add_le_add ?_ (le_of_eq (by rw [sub_eq_add_neg]))
                have : Real.exp (-x₀ - 2 * ε * x₀) ≤ Real.exp (-x₀) := Real.exp_le_exp.mpr (by nlinarith only [hε_pos, hx₀_ge2])
                linarith only [this, Real.exp_pos (-x₀)]
            _ < Real.exp (-(ε / 2) * x₀) := by
                have h1 : Real.exp (-x₀) < (1 / 2 : ℝ) * Real.exp (-(ε / 2) * x₀) :=
                  calc Real.exp (-x₀) ≤ Real.exp (-1 + -(ε / 2) * x₀) := Real.exp_le_exp.mpr (by nlinarith only [h10_ex, hε_lt, hε_pos])
                    _ = Real.exp (-1) * Real.exp (-(ε / 2) * x₀) := Real.exp_add _ _
                    _ < (1 / 2 : ℝ) * Real.exp (-(ε / 2) * x₀) := mul_lt_mul_of_pos_right hhalf (Real.exp_pos _)
                have h2 : Real.exp (2 * ε * m_tail - x₀) < (1 / 2 : ℝ) * Real.exp (-(ε / 2) * x₀) :=
                  calc Real.exp (2 * ε * m_tail - x₀) ≤ Real.exp (-1 + -(ε / 2) * x₀) :=
                        Real.exp_le_exp.mpr (by nlinarith only [h10_ex, hε_lt, hε_pos])
                    _ = Real.exp (-1) * Real.exp (-(ε / 2) * x₀) := Real.exp_add _ _
                    _ < (1 / 2 : ℝ) * Real.exp (-(ε / 2) * x₀) := mul_lt_mul_of_pos_right hhalf (Real.exp_pos _)
                linarith only [h1, h2]
            _ ≤ ((F.sec k_s).stepBound (ctx.orb k))⁻¹ := hinv_gt
  have hstep_rec : ∀ t ∈ ball (0 : ℂ) 2, ∀ i : ℤ, min J 0 ≤ i → i < max J 0 →
      let x₀c : ℂ := (F.phaseLift k_s (x.1 i) : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy (x.1 i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (x.1 i)
      let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀c + (Φ_arm i t).1, w₀c + (Φ_arm i t).2)
      Φ_arm (i + 1) t = (shifted.1 - base.1, shifted.2 - base.2) := fun t ht i hi1 hi2 => by
    let k : ℤ := i + (l_ref : ℤ)
    have hk_nn : 0 ≤ k := by have := hdir_sh.2.1; omega
    let kn : ℕ := k.toNat; have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk_nn
    have horb_ki : ctx.orb k = x.1 i := by rw [hctx_orb_eq]; exact congrArg x.1 (add_sub_cancel_right i (l_ref : ℤ))
    have hrew : i + 1 + (l_ref : ℤ) = k + 1 := by dsimp only [k]; omega
    dsimp only [Φ_arm]; rw [hrew, ← horb_ki]
    by_cases hkz : inSeg ctx.p z_last kn ∧ kn < max ctx.p z_last
    · have hk1_in : inSeg ctx.p z_last (kn + 1) := by dsimp only [inSeg] at hkz ⊢; omega
      have h1 : Φ_raw k t = glueArmZ P t k := by dsimp only [Φ_raw]; exact ite_eq_left_iff.mpr (fun h => absurd ⟨hkz.1, hk_nn⟩ h)
      have h2 : Φ_raw (k + 1) t = glueArmZ P t (k + 1) := by
        dsimp only [Φ_raw]; exact ite_eq_left_iff.mpr (fun h => absurd ⟨by rw [show (k + 1).toNat = kn + 1 by omega]; exact hk1_in, by omega⟩ h)
      rw [h1, h2]
      exact ((glueArmZ_spec P (hball2_sub ht)).2.2 k (by rw [← hkn]; exact_mod_cast hkz.1.1)
        (by rw [← hkn]; exact_mod_cast hkz.2)).2
    · have hkt : inSeg z_last l_ref kn ∧ kn < b_t := by
        dsimp only [inSeg, b_t] at hlast_seg hkz ⊢; rw [hctx_p'] at hlast_seg hkz; omega
      have h1 : Φ_raw k t = Φ_t k (P.Z_bdry (Fin.last ch.K) t) := by rw [← hkn]; exact hΦ_raw_tail kn hkt.1 t ht
      have h2 : Φ_raw (k + 1) t = Φ_t (k + 1) (P.Z_bdry (Fin.last ch.K) t) := by
        have hk1_eq : ((kn + 1 : ℕ) : ℤ) = k + 1 := by omega
        rw [← hk1_eq]; exact hΦ_raw_tail (kn + 1) ⟨by dsimp only [inSeg] at hkt ⊢; omega, hkt.2⟩ t ht
      rw [h1, h2]
      exact (hΦt_step k (by rw [← hkn]; exact_mod_cast hkt.1.1) (by rw [← hkn]; exact_mod_cast hkt.2)
        _ (hZlast_in_rad t ht).1).2
  exact ⟨⟨Φ_arm, hΦ_diff, hΦ_zero, hΦ_J, hΦ_real,
    fun t ht => hX0_lref_eq ▸ hval_err_ball t ht, hstep_small, hstep_rec⟩⟩

end

end SmallParameterStandardMap.TwoPeak.R18
