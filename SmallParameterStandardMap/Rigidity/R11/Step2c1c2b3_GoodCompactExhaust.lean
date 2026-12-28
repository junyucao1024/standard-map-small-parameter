module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1c2b2_OuterAndInnerBins

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1c2b3): Countable Exhaustion of `C.σ_fin` by Global-Lipschitz Compact Pieces

Completes Stage 2c1 of `R11` by proving `exhaust_sigmaFin_by_goodCompactPieces`:
for any `C : CompensatedMatchLaw γ L₁ L₂ F` (with `1 < γ`, `L₂.scale ∉ D_exc_R08 γ hγ`),
there exist a countable family `P : ℕ → GoodCompactPiece C` and constants `C_lip : ℕ → ℝ` such that:
- `C.σ_fin (⋃ n : ℕ, (P n).K)ᶜ = 0`, and
- on each compact piece `(P n).K`, `projJetDist (P n) x x' ≤ C_lip n * norm2 ((P n).z₁ x' - (P n).z₁ x)`
  holds globally for all `x, x' ∈ (P n).K`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Borel space helper and empty fallback piece -/

private lemma borelSpace_compSpace (d : SineSchedule) :
    BorelSpace (((Fin d.period × RadianTorus) × Bool) × CrossingCode) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : SecondCountableTopology RadianCircle := inferInstance
  have : BorelSpace RadianCircle := inferInstance
  have : BorelSpace RadianTorus := inferInstance
  have : BorelSpace (Fin d.period × RadianTorus) := inferInstance
  have : BorelSpace ((Fin d.period × RadianTorus) × Bool) := inferInstance
  have : BorelSpace ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace CrossingCode := inferInstance
  exact inferInstance

private def mkEmptyPiece {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) : GoodCompactPiece C where
  K := ∅
  K_compact := isCompact_empty
  i₁ := ⟨0, L₁.schedule.period_pos⟩
  o₁ := false
  k₁ := 0
  i₂ := ⟨0, L₂.schedule.period_pos⟩
  B_max := 0
  r_0 := 1 / 4
  r_1 := 1 / 20
  L_γ₁ := 0
  L_G₁ := 0
  L_γ₂ := 0
  L_G₂ := 0
  η_y := 1
  χ_p1 := 1
  χ_p2 := 1
  K_p := 1
  hBmax := le_rfl
  hr0_pos := by norm_num
  hr0_half := by norm_num
  h4Br0 := by norm_num
  hr1_pos := by norm_num
  hr1_lt := by norm_num
  hLγ₁ := le_rfl
  hLG₁ := le_rfl
  hLγ₂ := le_rfl
  hLG₂ := le_rfl
  hηy_pos := zero_lt_one
  hχp1 := zero_lt_one
  hχp2 := zero_lt_one
  hKp := le_rfl
  z₁ := fun _ => (0, 0)
  z₂ := fun _ => (0, 0)
  E₁ := fun _ => (0, 0)
  Y₁ := fun _ => (0, 0)
  b₁ := fun _ => 0
  w2₂_0 := fun _ => (0, 0)
  z₁_cont := continuousOn_empty _
  z₂_cont := continuousOn_empty _
  E₁_cont := continuousOn_empty _
  Y₁_cont := continuousOn_empty _
  b₁_cont := continuousOn_empty _
  w2₂_0_cont := continuousOn_empty _
  γ₁_C := fun _ _ => (0, 0)
  G₁_C := fun _ _ => 0
  γ₂_C := fun _ _ => (0, 0)
  G₂_C := fun _ _ => 0
  mem_spec := fun _ hx => False.elim hx
  source_lip := fun _ hx => False.elim hx
  target_lip := fun _ hx => False.elim hx
  curve_spec := fun _ hx => False.elim hx

/-! ### 2. Building a `GoodCompactPiece` from a Lusin compact subset of `InnerBinSet` -/

private def mkPieceOfCompact {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    {G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hG_m : MeasurableSet G_full) (hG_sub : ∀ x ∈ G_full, IsFullGood C x)
    {idx : OuterIdx L₁.schedule L₂.schedule} (O : OuterBinBounds L₁ L₂ idx) (k_r k_η m_p : ℕ)
    {K : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ InnerBinSet G_full idx O.r_0 k_r k_η m_p)
    (hcont : ContinuousOn (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
      (torusCanonLift x.1.1.2, torusCanonLift x.2.2.2.2.2.1,
        normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1,
        normStableVel L₁.scale L₁.schedule x.1,
        projParamB L₁.scale L₁.schedule x.1,
        w2TargetRaw L₂ idx.2.2.2.1 x.2)) K) :
    GoodCompactPiece C := by
  let i₁ := idx.1; let o₁ := idx.2.1; let k₁ := idx.2.2.1; let i₂ := idx.2.2.2.1
  let χ₁ : ℝ := (idx.2.2.2.2.1.1 : ℝ); let K_f1 : ℝ := (idx.2.2.2.2.2.1 : ℝ) + 1
  let χ₂ : ℝ := (idx.2.2.2.2.2.2.1.1 : ℝ); let K_f2 : ℝ := (idx.2.2.2.2.2.2.2 : ℝ) + 1
  have hχ₁ : 0 < χ₁ := Rat.cast_pos.mpr idx.2.2.2.2.1.2
  have hKf1 : 1 ≤ K_f1 := by dsimp [K_f1]; linarith [Nat.cast_nonneg (α := ℝ) idx.2.2.2.2.2.1]
  have hχ₂ : 0 < χ₂ := Rat.cast_pos.mpr idx.2.2.2.2.2.2.1.2
  have hKf2 : 1 ≤ K_f2 := by dsimp [K_f2]; linarith [Nat.cast_nonneg (α := ℝ) idx.2.2.2.2.2.2.2]
  let r_1 : ℝ := O.r_0 / (5 * ((k_r : ℝ) + 1))
  let η_y : ℝ := 1 / ((k_η : ℝ) + 1)
  let K_p : ℝ := (m_p : ℝ) + 1
  have hr₁_pos : 0 < r_1 := div_pos O.hr0_pos (by positivity)
  have hr₁_lt : r_1 < O.r_0 / 4 := by
    dsimp only [r_1]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [O.hr0_pos, Nat.cast_nonneg (α := ℝ) k_r]
  have hB₁_ne : (B_orth L₁.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L₁.multiplier_ne_zero
  have hB₂_ne : (B_orth L₂.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L₂.multiplier_ne_zero
  -- Extract canonical regularity on `OuterBinSet G_full idx`
  have hreg_out : ∀ x ∈ OuterBinSet G_full idx,
      (B_orth L₁.multiplier).det * det2 (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1)
        (normStableVel L₁.scale L₁.schedule x.1) = 1 ∧
      (B_orth L₂.multiplier).det * det2 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 = 1 ∧
      (∃ χ₁_x, IsScheduleRegular L₁.scale L₁.schedule (i₁, x.1.1.2)
        (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) (normStableVel L₁.scale L₁.schedule x.1) χ₁_x) ∧
      (∃ χ₂_x, IsScheduleRegular L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1)
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 χ₂_x) := fun x hx => by
    have ⟨⟨⟨⟨⟨⟨hxG, hi₁⟩, _⟩, _⟩, hi₂⟩, _⟩, _⟩ := hx
    obtain ⟨hbr₁, hbr₂, χ₁_x, χ₂_x, hr₁, hr₂⟩ := extract_fullGood_coords (hG_sub x hxG) hi₁ hi₂
    exact ⟨hbr₁, hbr₂, ⟨χ₁_x, hr₁⟩, ⟨χ₂_x, hr₂⟩⟩
  have hreg₁_lift : ∀ x (hx : x ∈ OuterBinSet G_full idx),
      IsScheduleRegular L₁.scale L₁.schedule (i₁, radianLiftProj (torusCanonLift x.1.1.2))
        (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) (normStableVel L₁.scale L₁.schedule x.1)
        (hreg_out x hx).2.2.1.choose := fun x hx => by
    rw [radianLiftProj_torusCanonLift]; exact (hreg_out x hx).2.2.1.choose_spec
  have hreg₂_lift : ∀ x (hx : x ∈ OuterBinSet G_full idx),
      IsScheduleRegular L₂.scale L₂.schedule (i₂, radianLiftProj (torusCanonLift x.2.2.2.2.2.1))
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (hreg_out x hx).2.2.2.choose := fun x hx => by
    rw [radianLiftProj_torusCanonLift]; exact (hreg_out x hx).2.2.2.choose_spec
  let D₁_of : ∀ x, x ∈ OuterBinSet G_full idx → RegularOrbitData := fun x hx =>
    mkRegularOrbitData L₁.scale_pos hB₁_ne rfl (hreg₁_lift x hx) (hreg_out x hx).1
  let D₂_of : ∀ x, x ∈ OuterBinSet G_full idx → RegularOrbitData := fun x hx =>
    mkRegularOrbitData L₂.scale_pos hB₂_ne rfl (hreg₂_lift x hx) (hreg_out x hx).2.1
  let C₁_of : ∀ x, x ∈ OuterBinSet G_full idx → CanonicalStableCurve L₁.scale L₁.schedule i₁.val
      (torusCanonLift x.1.1.2) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1)
      (normStableVel L₁.scale L₁.schedule x.1) (B_orth L₁.multiplier).det := fun x hx =>
    mkCanonicalCurve L₁.scale_pos hB₁_ne rfl (hreg₁_lift x hx) (hreg_out x hx).1
  let C₂_of : ∀ x, x ∈ OuterBinSet G_full idx → CanonicalStableCurve L₂.scale L₂.schedule i₂.val
      (torusCanonLift x.2.2.2.2.2.1) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det := fun x hx =>
    mkCanonicalCurve L₂.scale_pos hB₂_ne rfl (hreg₂_lift x hx) (hreg_out x hx).2.1
  have hfwd₁_w : ∀ x ∈ OuterBinSet G_full idx,
      FwdExpWide L₁.scale L₁.schedule i₁ χ₁ K_f1 (torusCanonLift x.1.1.2)
        (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) (normStableVel L₁.scale L₁.schedule x.1) :=
    fun x hx => fwdExpWide_of_tight hχ₁ hKf1 hx.1.2
  have hfwd₂_w : ∀ x ∈ OuterBinSet G_full idx,
      FwdExpWide L₂.scale L₂.schedule i₂ χ₂ K_f2 (torusCanonLift x.2.2.2.2.2.1)
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 :=
    fun x hx => fwdExpWide_of_tight hχ₂ hKf2 hx.2
  have hb₁_out : ∀ x (hx : x ∈ OuterBinSet G_full idx),
      projParamB L₁.scale L₁.schedule x.1 = -projCoord k₁ ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => ((C₁_of x hx).Γ 0 s).1) 0,
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => ((C₁_of x hx).Γ 0 s).2) 0) ∧
      |projParamB L₁.scale L₁.schedule x.1| ≤ O.B_max := fun x hx => by
    have ⟨⟨⟨⟨⟨⟨_, hi₁⟩, _⟩, hk₁⟩, _⟩, _⟩, _⟩ := hx
    have hb_eq := projParamB_eq_neg_projCoord_w2 L₁.scale_pos L₁.multiplier_ne_zero hi₁ hk₁
      (hreg_out x hx).2.2.1.choose_spec (hreg_out x hx).1 (C₁_of x hx)
    have hY1c : projCoord k₁ (normStableVel L₁.scale L₁.schedule x.1) = 1 := by
      dsimp only [k₁]; rw [← hk₁]; exact projCoord_normStableVel L₁.scale L₁.schedule x.1
    have hle := (O.hsrc_bin (torusCanonLift x.1.1.2) _ _ _ (hreg₁_lift x hx)
      (hreg_out x hx).1 hY1c (C₁_of x hx) (hfwd₁_w x hx)).1
    exact ⟨hb_eq, by rwa [hb_eq]⟩
  exact
    { K := K, K_compact := hK_comp
      i₁ := i₁, o₁ := o₁, k₁ := k₁, i₂ := i₂
      B_max := O.B_max, r_0 := O.r_0, r_1 := r_1
      L_γ₁ := O.L_γ₁, L_G₁ := O.L_G₁, L_γ₂ := O.L_γ₂, L_G₂ := O.L_G₂
      η_y := η_y, χ_p1 := χ₁, χ_p2 := χ₂, K_p := K_p
      hBmax := O.hBmax, hr0_pos := O.hr0_pos, hr0_half := O.hr0_half, h4Br0 := O.h4Br0
      hr1_pos := hr₁_pos, hr1_lt := hr₁_lt
      hLγ₁ := O.hLγ₁, hLG₁ := O.hLG₁, hLγ₂ := O.hLγ₂, hLG₂ := O.hLG₂
      hηy_pos := by positivity, hχp1 := hχ₁, hχp2 := hχ₂
      hKp := by dsimp [K_p]; linarith [Nat.cast_nonneg (α := ℝ) m_p]
      z₁ := fun x => torusCanonLift x.1.1.2
      z₂ := fun x => torusCanonLift x.2.2.2.2.2.1
      E₁ := fun x => normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1
      Y₁ := fun x => normStableVel L₁.scale L₁.schedule x.1
      b₁ := fun x => projParamB L₁.scale L₁.schedule x.1
      w2₂_0 := fun x => w2TargetRaw L₂ i₂ x.2
      z₁_cont := continuous_fst.comp_continuousOn hcont
      z₂_cont := (continuous_fst.comp continuous_snd).comp_continuousOn hcont
      E₁_cont := (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hcont
      Y₁_cont := (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp_continuousOn hcont
      b₁_cont := (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).comp_continuousOn hcont
      w2₂_0_cont := (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).comp_continuousOn hcont
      γ₁_C := fun x ζ => if hx : x ∈ OuterBinSet G_full idx then (D₁_of x hx).Γ_C 0 (projParam (projParamB L₁.scale L₁.schedule x.1) ζ) else (0, 0)
      G₁_C := fun x ζ => if hx : x ∈ OuterBinSet G_full idx then projShearSeriesC (B_orth L₁.multiplier) (D₁_of x hx) (projParamB L₁.scale L₁.schedule x.1) ζ else 0
      γ₂_C := fun x ζ => if hx : x ∈ OuterBinSet G_full idx then (D₂_of x hx).Γ_C 0 (projParam (projParamB L₁.scale L₁.schedule x.1) ζ) else (0, 0)
      G₂_C := fun x ζ => if hx : x ∈ OuterBinSet G_full idx then projShearSeriesC (B_orth L₂.multiplier) (D₂_of x hx) (projParamB L₁.scale L₁.schedule x.1) ζ else 0
      mem_spec := fun x hxK => by
        have hxO : x ∈ OuterBinSet G_full idx := (hK_sub hxK).1.1
        have ⟨⟨⟨⟨⟨⟨hxG, hi₁⟩, ho₁⟩, hk₁⟩, hi₂⟩, _⟩, _⟩ := hxO
        have hY1c : projCoord k₁ (normStableVel L₁.scale L₁.schedule x.1) = 1 := by
          dsimp only [k₁]; rw [← hk₁]; exact projCoord_normStableVel L₁.scale L₁.schedule x.1
        have hh1 := O.hholo₁ (torusCanonLift x.1.1.2) _ _ _ (hreg₁_lift x hxO)
          (hreg_out x hxO).1 (C₁_of x hxO) (hfwd₁_w x hxO) _ (hb₁_out x hxO).2
        have hh2 := O.hholo₂ (torusCanonLift x.2.2.2.2.2.1) _ _ _ (hreg₂_lift x hxO)
          (hreg_out x hxO).2.1 (C₂_of x hxO) (hfwd₂_w x hxO) _ (hb₁_out x hxO).2
        refine ⟨hi₁, ho₁, (hG_sub x hxG).1.2.1, hi₂,
          radianLiftProj_torusCanonLift _, radianLiftProj_torusCanonLift _,
          (hb₁_out x hxO).2, hY1c, (hreg_out x hxO).1, (hreg_out x hxO).2.1,
          (hreg_out x hxO).2.2.1, (hreg_out x hxO).2.2.2, ?_, ?_, ?_, ?_⟩
        · simpa only [hxO, ↓reduceDIte] using hh1.1
        · simpa only [hxO, ↓reduceDIte] using hh1.2.1
        · simpa only [hxO, ↓reduceDIte] using hh2.1
        · simpa only [hxO, ↓reduceDIte] using hh2.2.1
      source_lip := fun x hxK x' hx'K ζ hζ => by
        have hxO : x ∈ OuterBinSet G_full idx := (hK_sub hxK).1.1
        have hx'O : x' ∈ OuterBinSet G_full idx := (hK_sub hx'K).1.1
        have hY1c : projCoord k₁ (normStableVel L₁.scale L₁.schedule x.1) = 1 := by
          dsimp only [k₁]; rw [← hxO.1.1.1.2]; exact projCoord_normStableVel L₁.scale L₁.schedule x.1
        have hY1c' : projCoord k₁ (normStableVel L₁.scale L₁.schedule x'.1) = 1 := by
          dsimp only [k₁]; rw [← hx'O.1.1.1.2]; exact projCoord_normStableVel L₁.scale L₁.schedule x'.1
        have hsb := (O.hsrc_bin (torusCanonLift x.1.1.2) _ _ _ (hreg₁_lift x hxO)
          (hreg_out x hxO).1 hY1c (C₁_of x hxO) (hfwd₁_w x hxO)).2
          (torusCanonLift x'.1.1.2) _ _ _ (hreg₁_lift x' hx'O)
          (hreg_out x' hx'O).1 hY1c' (C₁_of x' hx'O) (hfwd₁_w x' hx'O)
        have hlip_eps : ∀ Δ > 0, norm2 (torusCanonLift x'.1.1.2 - torusCanonLift x.1.1.2) ≤ Δ →
            ‖(D₁_of x' hx'O).Γ_C 0 (projParam (projParamB L₁.scale L₁.schedule x'.1) ζ) -
              (D₁_of x hxO).Γ_C 0 (projParam (projParamB L₁.scale L₁.schedule x.1) ζ)‖ ≤ O.L_γ₁ * Δ ∧
            ‖projShearSeriesC (B_orth L₁.multiplier) (D₁_of x' hx'O) (projParamB L₁.scale L₁.schedule x'.1) ζ -
              projShearSeriesC (B_orth L₁.multiplier) (D₁_of x hxO) (projParamB L₁.scale L₁.schedule x.1) ζ‖ ≤ O.L_G₁ * Δ :=
          fun Δ hΔ hle => by
            refine O.hholo₁_lip (torusCanonLift x.1.1.2) _ _ _ (hreg₁_lift x hxO)
              (hreg_out x hxO).1 (C₁_of x hxO) (hfwd₁_w x hxO) _ (hb₁_out x hxO).2
              (torusCanonLift x'.1.1.2) _ _ _ (hreg₁_lift x' hx'O)
              (hreg_out x' hx'O).1 (C₁_of x' hx'O) (hfwd₁_w x' hx'O) _ (hb₁_out x' hx'O).2
              Δ hΔ hle (hsb.1.trans (mul_le_mul_of_nonneg_left hle O.hCY1)) ?_ ζ hζ
            rw [(hb₁_out x hxO).1, (hb₁_out x' hx'O).1]
            exact hsb.2.trans (mul_le_mul_of_nonneg_left hle O.hCw01)
        simp only [hxO, hx'O, ↓reduceDIte]
        by_cases h0 : norm2 (torusCanonLift x'.1.1.2 - torusCanonLift x.1.1.2) = 0
        · rw [h0, mul_zero, mul_zero]
          constructor
          · exact le_of_forall_pos_le_add fun ε hε => by
              have hδp : 0 < ε / (O.L_γ₁ + 1) := div_pos hε (by linarith [O.hLγ₁])
              have h := (hlip_eps (ε / (O.L_γ₁ + 1)) hδp (by rw [h0]; exact hδp.le)).1
              have h1 : O.L_γ₁ * (ε / (O.L_γ₁ + 1)) ≤ ε := by
                rw [mul_div_assoc', div_le_iff₀ (by linarith [O.hLγ₁])]; nlinarith [O.hLγ₁, hε]
              linarith
          · exact le_of_forall_pos_le_add fun ε hε => by
              have hδp : 0 < ε / (O.L_G₁ + 1) := div_pos hε (by linarith [O.hLG₁])
              have h := (hlip_eps (ε / (O.L_G₁ + 1)) hδp (by rw [h0]; exact hδp.le)).2
              have h1 : O.L_G₁ * (ε / (O.L_G₁ + 1)) ≤ ε := by
                rw [mul_div_assoc', div_le_iff₀ (by linarith [O.hLG₁])]; nlinarith [O.hLG₁, hε]
              linarith
        · exact hlip_eps _ (lt_of_le_of_ne (norm2_nonneg_r11 _) (Ne.symm h0)) le_rfl
      target_lip := fun x hxK x' hx'K Δ_s hΔ_s hdist ζ hζ => by
        have hxO : x ∈ OuterBinSet G_full idx := (hK_sub hxK).1.1
        have hx'O : x' ∈ OuterBinSet G_full idx := (hK_sub hx'K).1.1
        have hw2_x : w2TargetRaw L₂ i₂ x.2 =
            ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => ((C₂_of x hxO).Γ 0 s).1) 0,
             (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => ((C₂_of x hxO).Γ 0 s).2) 0) :=
          w2TargetRaw_eq (hreg_out x hxO).2.2.2.choose_spec (hreg_out x hxO).2.1 (C₂_of x hxO)
        have hw2_x' : w2TargetRaw L₂ i₂ x'.2 =
            ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => ((C₂_of x' hx'O).Γ 0 s).1) 0,
             (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => ((C₂_of x' hx'O).Γ 0 s).2) 0) :=
          w2TargetRaw_eq (hreg_out x' hx'O).2.2.2.choose_spec (hreg_out x' hx'O).2.1 (C₂_of x' hx'O)
        have hz_le : norm2 (torusCanonLift x'.2.2.2.2.2.1 - torusCanonLift x.2.2.2.2.2.1) ≤ Δ_s := by
          linarith [hdist, norm2_nonneg_r11 (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2),
            norm2_nonneg_r11 ((2 : ℝ) • (w2TargetRaw L₂ i₂ x'.2 + projParamB L₁.scale L₁.schedule x'.1 • x'.2.2.2.2.2.2.2) -
              (2 : ℝ) • (w2TargetRaw L₂ i₂ x.2 + projParamB L₁.scale L₁.schedule x.1 • x.2.2.2.2.2.2.2))]
        have hY_le : norm2 (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2) ≤ 1 * Δ_s := by
          linarith [hdist, norm2_nonneg_r11 (torusCanonLift x'.2.2.2.2.2.1 - torusCanonLift x.2.2.2.2.2.1),
            norm2_nonneg_r11 ((2 : ℝ) • (w2TargetRaw L₂ i₂ x'.2 + projParamB L₁.scale L₁.schedule x'.1 • x'.2.2.2.2.2.2.2) -
              (2 : ℝ) • (w2TargetRaw L₂ i₂ x.2 + projParamB L₁.scale L₁.schedule x.1 • x.2.2.2.2.2.2.2))]
        have hjet_le : norm2 ((2 : ℝ) • (w2TargetRaw L₂ i₂ x'.2 + projParamB L₁.scale L₁.schedule x'.1 • x'.2.2.2.2.2.2.2) -
            (2 : ℝ) • (w2TargetRaw L₂ i₂ x.2 + projParamB L₁.scale L₁.schedule x.1 • x.2.2.2.2.2.2.2)) ≤ Δ_s := by
          linarith [hdist, norm2_nonneg_r11 (torusCanonLift x'.2.2.2.2.2.1 - torusCanonLift x.2.2.2.2.2.1),
            norm2_nonneg_r11 (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2)]
        have hw0_le : norm2 ((w2TargetRaw L₂ i₂ x'.2 +
              (projParamB L₁.scale L₁.schedule x'.1 - projParamB L₁.scale L₁.schedule x.1) • x'.2.2.2.2.2.2.2) -
            w2TargetRaw L₂ i₂ x.2) ≤ (1 / 2 + O.B_max) * Δ_s := by
          have hid : (w2TargetRaw L₂ i₂ x'.2 +
                (projParamB L₁.scale L₁.schedule x'.1 - projParamB L₁.scale L₁.schedule x.1) • x'.2.2.2.2.2.2.2) -
              w2TargetRaw L₂ i₂ x.2 =
              (1 / 2 : ℝ) • ((2 : ℝ) • (w2TargetRaw L₂ i₂ x'.2 + projParamB L₁.scale L₁.schedule x'.1 • x'.2.2.2.2.2.2.2) -
                (2 : ℝ) • (w2TargetRaw L₂ i₂ x.2 + projParamB L₁.scale L₁.schedule x.1 • x.2.2.2.2.2.2.2)) +
              (-projParamB L₁.scale L₁.schedule x.1) • (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2) := by
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          rw [hid]
          calc norm2 _ ≤ norm2 ((1 / 2 : ℝ) • _) + norm2 ((-projParamB L₁.scale L₁.schedule x.1) • _) := norm2_add_le _ _
            _ = (1 / 2 : ℝ) * norm2 _ + |projParamB L₁.scale L₁.schedule x.1| * norm2 (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2) := by
                rw [norm2_smul, norm2_smul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            _ ≤ (1 / 2 : ℝ) * Δ_s + O.B_max * Δ_s :=
                add_le_add (mul_le_mul_of_nonneg_left hjet_le (by norm_num))
                  (mul_le_mul (hb₁_out x hxO).2 (by linarith only [hY_le]) (norm2_nonneg_r11 _) O.hBmax)
            _ = (1 / 2 + O.B_max) * Δ_s := by ring
        simp only [hxO, hx'O, ↓reduceDIte]
        exact O.hholo₂_lip (torusCanonLift x.2.2.2.2.2.1) _ _ _ (hreg₂_lift x hxO)
          (hreg_out x hxO).2.1 (C₂_of x hxO) (hfwd₂_w x hxO) _ (hb₁_out x hxO).2
          (torusCanonLift x'.2.2.2.2.2.1) _ _ _ (hreg₂_lift x' hx'O)
          (hreg_out x' hx'O).2.1 (C₂_of x' hx'O) (hfwd₂_w x' hx'O) _ (hb₁_out x' hx'O).2
          Δ_s hΔ_s hz_le hY_le (by rwa [← hw2_x, ← hw2_x']) ζ hζ
      curve_spec := fun x hxK C₁ C₂ => by
        have hxIn := hK_sub hxK
        have hxO : x ∈ OuterBinSet G_full idx := hxIn.1.1
        have ⟨⟨⟨⟨⟨⟨hxG, hi₁⟩, _⟩, _⟩, hi₂⟩, _⟩, _⟩ := hxO
        have hg := hG_sub x hxG
        have hC₁_eq : ∀ k t, C₁.Γ k t = (C₁_of x hxO).Γ k t :=
          canonicalCurve_unique L₁.scale_pos hB₁_ne rfl (hreg₁_lift x hxO) (hreg_out x hxO).1 C₁ (C₁_of x hxO)
        have hC₂_eq : ∀ k t, C₂.Γ k t = (C₂_of x hxO).Γ k t :=
          canonicalCurve_unique L₂.scale_pos hB₂_ne rfl (hreg₂_lift x hxO) (hreg_out x hxO).2.1 C₂ (C₂_of x hxO)
        have hC₁_D₁ : C₁.Γ 0 = (D₁_of x hxO).Γ 0 := funext fun t => hC₁_eq 0 t
        have hC₂_D₂ : C₂.Γ 0 = (D₂_of x hxO).Γ 0 := funext fun t => hC₂_eq 0 t
        have hw2_eq : w2TargetRaw L₂ i₂ x.2 =
            ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂.Γ 0 s).1) 0,
             (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂.Γ 0 s).2) 0) :=
          w2TargetRaw_eq (hreg_out x hxO).2.2.2.choose_spec (hreg_out x hxO).2.1 C₂
        have hh1 := (O.hholo₁ (torusCanonLift x.1.1.2) _ _ _ (hreg₁_lift x hxO)
          (hreg_out x hxO).1 C₁ (hfwd₁_w x hxO) _ (hb₁_out x hxO).2).2.2
        have hh2 := (O.hholo₂ (torusCanonLift x.2.2.2.2.2.1) _ _ _ (hreg₂_lift x hxO)
          (hreg_out x hxO).2.1 C₂ (hfwd₂_w x hxO) _ (hb₁_out x hxO).2).2.2
        refine ⟨hw2_eq, fun t => by rw [hC₂_D₂]; exact (D₂_of x hxO).deriv_Γ_ne_zero t,
          fun s hs => by
            simp only [hxO, ↓reduceDIte]
            exact ⟨(hh1 s hs).1, (hh1 s hs).2, (hh2 s hs).1, (hh2 s hs).2⟩, ?_, ?_, ?_⟩
        · -- `R09` linear analytic test on `C₂`
          obtain ⟨i₂', hi₂', hR09⟩ := hg.2.2
          have hi_eq : i₂' = i₂ := Fin.ext (hi₂'.symm.trans hi₂)
          subst hi_eq
          exact hR09 (torusCanonLift x.2.2.2.2.2.1) (hreg_out x hxO).2.2.2.choose (radianLiftProj_torusCanonLift _)
            (hreg_out x hxO).2.2.2.choose_spec (hreg_out x hxO).2.1 C₂
        · -- Velocity lower bound on `Ioo (-r_1) r_1` from dense rationals
          intro s hs
          let b := projParamB L₁.scale L₁.schedule x.1
          have hbr₁ : |b| * r_1 < 1 / 2 := by
            have h1 : |b| * r_1 ≤ O.B_max * (O.r_0 / 4) :=
              mul_le_mul (hb₁_out x hxO).2 hr₁_lt.le hr₁_pos.le O.hBmax
            nlinarith [O.h4Br0, O.hr0_pos, O.hBmax]
          have hden_pos : ∀ u ∈ Ioo (-r_1) r_1, 0 < 1 - b * u := fun u hu => by
            have habs : |b * u| < 1 / 2 := by
              rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_lt.mpr hu).le (abs_nonneg _)) hbr₁
            linarith [(abs_lt.mp habs).2]
          have hder_eq : ∀ u ∈ Ioo (-r_1) r_1,
              deriv (fun v => C₁.Γ 0 (projParamR b v)) u = ((1 - b * u) ^ 2)⁻¹ • deriv (C₁.Γ 0) (projParamR b u) ∧
              deriv (fun v => C₂.Γ 0 (projParamR b v)) u = ((1 - b * u) ^ 2)⁻¹ • deriv (C₂.Γ 0) (projParamR b u) := fun u hu => by
            have hne := (hden_pos u hu).ne'
            have hφ_der : HasDerivAt (projParamR b) ((1 - b * u) ^ 2)⁻¹ u := by
              have h1 := (hasDerivAt_id' u).fun_div
                ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul b)) hne
              rwa [show (1 * (1 - b * u) - u * (0 - b * 1)) / (1 - b * u) ^ 2 = ((1 - b * u) ^ 2)⁻¹ by field_simp [hne]; ring] at h1
            exact ⟨((C₁.analytic 0 _ (mem_univ _)).differentiableAt.hasDerivAt.scomp u hφ_der).deriv,
              ((C₂.analytic 0 _ (mem_univ _)).differentiableAt.hasDerivAt.scomp u hφ_der).deriv⟩
          have hvel_rat : ∀ q : ℚ, (q : ℝ) ∈ Ioo (-r_1) r_1 →
              η_y ≤ norm2 (deriv (fun v => C₁.Γ 0 (projParamR b v)) (q : ℝ)) ∧
              η_y ≤ norm2 (deriv (fun v => C₂.Γ 0 (projParamR b v)) (q : ℝ)) := fun q hq => by
            have hq_v := hxIn.1.2 q hq
            have hv1 : vel0Raw (scheduleKickSeq L₁.scale L₁.schedule i₁.val) (torusCanonLift x.1.1.2)
                (normStableVel L₁.scale L₁.schedule x.1) (projParamR b (q : ℝ)) = deriv (C₁.Γ 0) (projParamR b (q : ℝ)) := by
              rw [hC₁_D₁]; exact vel0Raw_eq_deriv_Γ (D₁_of x hxO) _
            have hv2 : vel0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val) (torusCanonLift x.2.2.2.2.2.1)
                x.2.2.2.2.2.2.2 (projParamR b (q : ℝ)) = deriv (C₂.Γ 0) (projParamR b (q : ℝ)) := by
              rw [hC₂_D₂]; exact vel0Raw_eq_deriv_Γ (D₂_of x hxO) _
            dsimp only at hq_v
            rw [hv1, hv2, ← (hder_eq (q : ℝ) hq).1, ← (hder_eq (q : ℝ) hq).2] at hq_v
            exact hq_v
          have hcont_at : ContinuousAt (fun u => norm2 (deriv (fun v => C₁.Γ 0 (projParamR b v)) u)) s ∧
              ContinuousAt (fun u => norm2 (deriv (fun v => C₂.Γ 0 (projParamR b v)) u)) s := by
            have hn2_c : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
            have hφ_c : ContinuousAt (projParamR b) s :=
              continuousAt_id.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (hden_pos s hs).ne'
            have hαi_c : ContinuousAt (fun u => ((1 - b * u) ^ 2)⁻¹) s :=
              ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2).inv₀ (pow_ne_zero 2 (hden_pos s hs).ne')
            have hd1_c : Continuous (deriv (C₁.Γ 0)) := continuousOn_univ.mp (C₁.analytic 0).deriv.continuousOn
            have hd2_c : Continuous (deriv (C₂.Γ 0)) := continuousOn_univ.mp (C₂.analytic 0).deriv.continuousOn
            have hev1 : (fun u => norm2 (deriv (fun v => C₁.Γ 0 (projParamR b v)) u)) =ᶠ[𝓝 s]
                fun u => norm2 (((1 - b * u) ^ 2)⁻¹ • deriv (C₁.Γ 0) (projParamR b u)) :=
              Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu => by dsimp only; rw [(hder_eq u hu).1]
            have hev2 : (fun u => norm2 (deriv (fun v => C₂.Γ 0 (projParamR b v)) u)) =ᶠ[𝓝 s]
                fun u => norm2 (((1 - b * u) ^ 2)⁻¹ • deriv (C₂.Γ 0) (projParamR b u)) :=
              Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu => by dsimp only; rw [(hder_eq u hu).2]
            exact ⟨(hn2_c.continuousAt.comp (hαi_c.smul (hd1_c.continuousAt.comp hφ_c))).congr hev1.symm,
              (hn2_c.continuousAt.comp (hαi_c.smul (hd2_c.continuousAt.comp hφ_c))).congr hev2.symm⟩
          have hclose : ∀ {f : ℝ → ℝ}, ContinuousAt f s →
              (∀ q : ℚ, (q : ℝ) ∈ Ioo (-r_1) r_1 → η_y ≤ f (q : ℝ)) → η_y ≤ f s := fun {f} hcf hfq => by
            by_contra hlt; push Not at hlt
            have hnhds : ∀ᶠ u in 𝓝 s, u ∈ Ioo (-r_1) r_1 ∧ f u < η_y :=
              Filter.Eventually.and (isOpen_Ioo.mem_nhds hs) (hcf.tendsto.eventually (gt_mem_nhds hlt))
            obtain ⟨δ_s, hδ_s, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
            obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show s < s + δ_s / 2 by linarith)
            have hdist : dist (q : ℝ) s < δ_s := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
            have ⟨hqI, hqlt⟩ := hball hdist
            linarith [hfq q hqI]
          exact ⟨hclose hcont_at.1 fun q hq => (hvel_rat q hq).1, hclose hcont_at.2 fun q hq => (hvel_rat q hq).2⟩
        · -- `Q := projPoly4 b (poly4Of L₁ L₂ x)` and `A := { s | (x, s) ∈ InnerGoodPair G_full idx r_1 K_p }`
          let b := projParamB L₁.scale L₁.schedule x.1
          let A : Set ℝ := { s : ℝ | (x, s) ∈ InnerGoodPair G_full idx r_1 K_p }
          have hGP_m := measurableSet_innerGoodPair hG_m hG_sub idx r_1 K_p
          have hA_m : MeasurableSet A := hGP_m.preimage (measurable_const.prodMk measurable_id)
          refine ⟨projPoly4 b (poly4Of L₁ L₂ x), A, natDegree_projPoly4_le b (poly4Of L₁ L₂ x), hA_m,
            fun s hs => hs.1, hxIn.2, fun s hs => ?_⟩
          obtain ⟨hsI, hr1, hr2, hp1, hp2, hp3, hp4, hcalC_eq⟩ := hs
          let t := projParamR b s
          let α := (1 - b * s) ^ 2
          have hbr₁ : |b| * r_1 < 1 / 2 := by
            have h1 : |b| * r_1 ≤ O.B_max * (O.r_0 / 4) :=
              mul_le_mul (hb₁_out x hxO).2 hr₁_lt.le hr₁_pos.le O.hBmax
            nlinarith [O.h4Br0, O.hr0_pos, O.hBmax]
          have hden_ne : 1 - b * s ≠ 0 := by
            have habs : |b * s| < 1 / 2 := by
              rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_lt.mpr hsI).le (abs_nonneg _)) hbr₁
            linarith [(abs_lt.mp habs).2]
          have hα_pos : 0 < α := sq_pos_of_ne_zero hden_ne
          obtain ⟨X₁, X₂, χ₁', χ₂', hreg₁', hreg₂', hL₁, hL₂, henc₁, henc₂, _⟩ := hg.2.1
          have henc₁' : X₁.encode = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier, i₁.val, x.1.1.2,
              normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1, normStableVel L₁.scale L₁.schedule x.1) := by
            rw [henc₁]; unfold normCrossingCode coordToCode; dsimp only; rw [hi₁]; rfl
          have henc₂' : X₂.encode = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier, i₂.val,
              x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2) := by
            rw [henc₂]
            have hlbl := hg.1.2.1
            have h1a : x.2.1 = L₂.schedule.isAlternating := congrArg Prod.fst hlbl
            have h2a : x.2.2.1 = L₂.scale := congrArg (fun u => u.2.1) hlbl
            have h3a : x.2.2.2.1 = L₂.multiplier := congrArg (fun u => u.2.2) hlbl
            have h4a : x.2.2.2.2.1 = i₂.val := hi₂
            ext <;> simp only [h1a, h2a, h3a, h4a]
          have htr₁ := mkCurveB_eq_and_regular_at_t_of_encode hreg₁' hL₁ henc₁' C₁
          have htr₂ := mkCurveB_eq_and_regular_at_t_of_encode hreg₂' hL₂ henc₂' C₂
          have h1t := htr₁.2.2 t (by rwa [henc₁])
          have h2t := htr₂.2.2 t (by rwa [henc₂])
          obtain ⟨χ₁_s, hreg₁_s'⟩ := h1t.2.1
          obtain ⟨χ₂_s, hreg₂_s'⟩ := h2t.2.1
          have hsc₁ := proj_calC_scale_eq L₁.multiplier_ne_zero C₁ hden_ne h1t.1 hreg₁_s'
          have hsc₂ := proj_calC_scale_eq L₂.multiplier_ne_zero C₂ hden_ne h2t.1 hreg₂_s'
          have hcurv1 : curve0Raw (scheduleKickSeq L₁.scale L₁.schedule i₁.val) (torusCanonLift x.1.1.2)
              (normStableVel L₁.scale L₁.schedule x.1) t = C₁.Γ 0 t := by rw [hC₁_D₁]; exact curve0Raw_eq_Γ (D₁_of x hxO) t
          have hvel1 : vel0Raw (scheduleKickSeq L₁.scale L₁.schedule i₁.val) (torusCanonLift x.1.1.2)
              (normStableVel L₁.scale L₁.schedule x.1) t = deriv (C₁.Γ 0) t := by rw [hC₁_D₁]; exact vel0Raw_eq_deriv_Γ (D₁_of x hxO) t
          have hcurv2 : curve0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val) (torusCanonLift x.2.2.2.2.2.1)
              x.2.2.2.2.2.2.2 t = C₂.Γ 0 t := by rw [hC₂_D₂]; exact curve0Raw_eq_Γ (D₂_of x hxO) t
          have hvel2 : vel0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val) (torusCanonLift x.2.2.2.2.2.1)
              x.2.2.2.2.2.2.2 t = deriv (C₂.Γ 0) t := by rw [hC₂_D₂]; exact vel0Raw_eq_deriv_Γ (D₂_of x hxO) t
          refine ⟨α • (stableShiftRaw γ t X₁.encode).2.2.2.2.2.1, α • (stableShiftRaw γ t X₂.encode).2.2.2.2.2.1,
            χ₁_s, χ₂_s, hsc₁.2.1, hsc₂.2.1,
            by rw [hsc₁.1]; exact isScheduleRegular_smul_b2 hreg₁_s' hα_pos.ne' (inv_ne_zero hα_pos.ne'),
            by rw [hsc₂.1]; exact isScheduleRegular_smul_b2 hreg₂_s' hα_pos.ne' (inv_ne_zero hα_pos.ne'),
            fun l => by have h := hp1 l; dsimp only at h; rwa [hcurv1, ← henc₁] at h,
            fun l => by have h := hp2 l; dsimp only at h; rwa [hcurv1, hvel1, ← hsc₁.1] at h,
            fun l => by
              have h := hp3 l; dsimp only at h
              have he2 : (stableShiftRaw γ t X₂.encode).2.2.2.2.2.1 = (stableShiftRaw γ t x.2).2.2.2.2.2.1 :=
                congrArg (fun c => (stableShiftRaw γ t c).2.2.2.2.2.1) henc₂
              rw [he2]; rwa [hcurv2] at h,
            fun l => by have h := hp4 l; dsimp only at h; rwa [hcurv2, hvel2, ← hsc₂.1] at h, ?_⟩
          rw [hsc₁.2.2, hsc₂.2.2, eval_projPoly4 (natDegree_poly4Of_le L₁ L₂ x) hden_ne]
          dsimp only at hcalC_eq; simp only [hxG, ↓reduceIte] at hcalC_eq
          have hG1_eq : curveShearSeriesRaw L₁ (normCrossingCode L₁ x.1) t =
              curveShearSeries (B_orth L₁.multiplier) C₁ t := by
            have h := htr₁.2.1 t; rwa [henc₁] at h
          have hG2_eq : curveShearSeriesRaw L₂ x.2 t =
              curveShearSeries (B_orth L₂.multiplier) C₂ t := by
            have h := htr₂.2.1 t; rwa [henc₂] at h
          have horth_eq : orthShearDiff γ (normCrossingCode L₁ x.1, x.2) t =
              curveC (B_orth L₂.multiplier) C₂ t - curveC (B_orth L₁.multiplier) C₁ t := by
            have h1o := h1t.2.2; rw [henc₁] at h1o
            have h2o := h2t.2.2; rw [henc₂] at h2o
            unfold orthShearDiff; dsimp only; rw [h1o, h2o]
          rw [hG1_eq, hG2_eq, horth_eq] at hcalC_eq
          linear_combination (1 - b * s) ^ 4 * hcalC_eq }

/-! ### 3. Main Stage 2c1 exhaustion theorem -/

/-- **Stage 2c1 main theorem**: `C.σ_fin` is exhausted up to a null set by a countable family of
`GoodCompactPiece C`s on each of which `projJetDist` is globally Lipschitz in `norm2 (z₁ x' - z₁ x)`. -/
theorem exhaust_sigmaFin_by_goodCompactPieces {γ : ℝ} (hγ : 1 < γ)
    {L₁ L₂ : RigidityLabel γ} (hA₂_not : L₂.scale ∉ D_exc_R08 γ hγ)
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) :
    ∃ (P : ℕ → GoodCompactPiece C) (C_lip : ℕ → ℝ),
      C.σ_fin (⋃ n : ℕ, (P n).K)ᶜ = 0 ∧
      (∀ n : ℕ, 0 ≤ C_lip n ∧
        ∀ x ∈ (P n).K, ∀ x' ∈ (P n).K,
          projJetDist (P n) x x' ≤ C_lip n * norm2 ((P n).z₁ x' - (P n).z₁ x)) ∧
      (∀ n : ℕ, ∀ x ∈ (P n).K,
        (P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
        (P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1) := by
  let X := ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode
  have : PolishSpace X := polishSpace_compSpace L₁.schedule
  have : BorelSpace X := borelSpace_compSpace L₁.schedule
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  obtain ⟨G_full, hG_m, hG_null, hG_sub⟩ := exists_fullGood_set hγ hA₂_not C
  let O_of : ∀ idx : OuterIdx L₁.schedule L₂.schedule, OuterBinBounds L₁ L₂ idx :=
    fun idx => mkOuterBinBounds L₁ L₂ idx
  let AllIdx := OuterIdx L₁.schedule L₂.schedule × ℕ × ℕ × ℕ
  let E_bin : AllIdx → Set X := fun a => InnerBinSet G_full a.1 (O_of a.1).r_0 a.2.1 a.2.2.1 a.2.2.2
  have hE_bin_m : ∀ a : AllIdx, MeasurableSet (E_bin a) := fun a =>
    measurableSet_innerBin hG_m hG_sub a.1 (O_of a.1).r_0 a.2.1 a.2.2.1 a.2.2.2
  have hG_cov : G_full ⊆ ⋃ a : AllIdx, E_bin a := fun x hxG => by
    have hg := hG_sub x hxG
    obtain ⟨i₂, hi₂, _⟩ := hg.2.2
    obtain ⟨_, _, χ₁_x, χ₂_x, hreg₁_x, hreg₂_x⟩ := extract_fullGood_coords hg rfl hi₂
    obtain ⟨q₁, n₁, hfwd₁⟩ := exists_tight_forward_exp_bin_of_regular
      (by rw [radianLiftProj_torusCanonLift]; exact hreg₁_x)
    obtain ⟨q₂, n₂, hfwd₂⟩ := exists_tight_forward_exp_bin_of_regular
      (by rw [radianLiftProj_torusCanonLift]; exact hreg₂_x)
    let outer : OuterIdx L₁.schedule L₂.schedule :=
      (x.1.1.1, x.1.2, sourceChart L₁.scale L₁.schedule x.1, i₂, q₁, n₁, q₂, n₂)
    have hx_out : x ∈ OuterBinSet G_full outer := ⟨⟨⟨⟨⟨⟨hxG, rfl⟩, rfl⟩, rfl⟩, hi₂⟩, hfwd₁⟩, hfwd₂⟩
    obtain ⟨k_r, k_η, m_p, hx_in⟩ := exists_innerBin_mem hG_m hG_sub (O_of outer) hx_out
    exact mem_iUnion.mpr ⟨(outer, k_r, k_η, m_p), hx_in⟩
  -- For each `a : AllIdx`, Lusin-exhaust `E_bin a` by compacts on which the 6-tuple is continuous
  let f_of : AllIdx → X → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) := fun a x =>
    (torusCanonLift x.1.1.2, torusCanonLift x.2.2.2.2.2.1,
      normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1,
      normStableVel L₁.scale L₁.schedule x.1,
      projParamB L₁.scale L₁.schedule x.1,
      w2TargetRaw L₂ a.1.2.2.2.1 x.2)
  have hf_m : ∀ a : AllIdx, Measurable (f_of a) := fun a =>
    (measurable_torusCanonLift.comp (measurable_id (α := X)).fst.fst.snd).prodMk
      ((measurable_torusCanonLift.comp (measurable_id (α := X)).snd.snd.snd.snd.snd.fst).prodMk
        (((measurable_normExpandVel L₁.scale L₁.schedule L₁.multiplier).comp measurable_fst).prodMk
          (((measurable_normStableVel L₁.scale L₁.schedule).comp measurable_fst).prodMk
            (((measurable_projParamB L₁.scale L₁.schedule).comp measurable_fst).prodMk
              ((measurable_w2TargetRaw L₂ a.1.2.2.2.1).comp measurable_snd)))))
  have hlusin : ∀ a : AllIdx, ∃ K_seq : ℕ → Set X,
      (∀ m, K_seq m ⊆ E_bin a ∧ IsCompact (K_seq m) ∧ ContinuousOn (f_of a) (K_seq m)) ∧
      C.σ_fin (E_bin a \ ⋃ m : ℕ, K_seq m) = 0 := fun a =>
    exists_seq_compact_continuousOn_exhaust (hf_m a) (hE_bin_m a)
  choose K_seq hK_prop hK_null using hlusin
  -- Build a `GoodCompactPiece C` for each `(a, m)` and finitely subdivide into global-Lipschitz pieces
  let P0 : AllIdx × ℕ → GoodCompactPiece C := fun p =>
    mkPieceOfCompact hG_m hG_sub (O_of p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2
      (hK_prop p.1 p.2).2.1 (hK_prop p.1 p.2).1 (hK_prop p.1 p.2).2.2
  have hsubdiv : ∀ p : AllIdx × ℕ, ∃ (M : ℕ) (Q : Fin M → GoodCompactPiece C) (c_lip : ℝ),
      0 ≤ c_lip ∧ (P0 p).K = ⋃ j : Fin M, (Q j).K ∧
      (∀ j : Fin M, (Q j).E₁ = (P0 p).E₁ ∧ (Q j).Y₁ = (P0 p).Y₁) ∧
      ∀ j : Fin M, ∀ x ∈ (Q j).K, ∀ x' ∈ (Q j).K,
        projJetDist (Q j) x x' ≤ c_lip * norm2 ((Q j).z₁ x' - (Q j).z₁ x) := fun p => by
    obtain ⟨M, Q, c_lip, hc, hcov, hlip⟩ := subdivide_goodCompactPiece_global_lip (P0 p)
    exact ⟨M, Q, c_lip, hc, hcov, fun j => ⟨(hlip j).2.2.1, (hlip j).2.2.2.1⟩, fun j => (hlip j).2.2.2.2⟩
  choose M_of Q_of clip_of hclip_nn hQ_cov hQ_vel hQ_lip using hsubdiv
  -- Countably enumerate `Option (Σ p : AllIdx × ℕ, Fin (M_of p))` by `ℕ`
  let Idx := Option (Σ p : AllIdx × ℕ, Fin (M_of p))
  have : Countable Idx := inferInstance
  obtain ⟨e, he_surj⟩ := exists_surjective_nat Idx
  let P : ℕ → GoodCompactPiece C := fun n =>
    match e n with
    | none => mkEmptyPiece C
    | some ⟨p, j⟩ => Q_of p j
  let C_lip : ℕ → ℝ := fun n =>
    match e n with
    | none => 0
    | some ⟨p, _⟩ => clip_of p
  refine ⟨P, C_lip, ?_, fun n => ?_, fun n x hx => ?_⟩
  · -- Null complement `C.σ_fin (⋃ n, (P n).K)ᶜ = 0`
    have hcov_all : (⋃ n : ℕ, (P n).K)ᶜ ⊆ G_fullᶜ ∪ ⋃ a : AllIdx, (E_bin a \ ⋃ m : ℕ, K_seq a m) := by
      intro x hx_not
      by_cases hxG : x ∈ G_full
      · right
        obtain ⟨a, ha⟩ := mem_iUnion.mp (hG_cov hxG)
        refine mem_iUnion.mpr ⟨a, ha, fun hxK => hx_not ?_⟩
        obtain ⟨m, hm⟩ := mem_iUnion.mp hxK
        have hmem_P0 : x ∈ (P0 (a, m)).K := hm
        rw [hQ_cov (a, m)] at hmem_P0
        obtain ⟨j, hj⟩ := mem_iUnion.mp hmem_P0
        obtain ⟨n, hn⟩ := he_surj (some ⟨(a, m), j⟩)
        refine mem_iUnion.mpr ⟨n, ?_⟩
        dsimp only [P]; rw [hn]; exact hj
      · exact Or.inl hxG
    refine measure_mono_null hcov_all ?_
    exact le_antisymm ((measure_union_le _ _).trans (by
      rw [hG_null, zero_add, measure_iUnion_null hK_null])) bot_le
  · dsimp only [P, C_lip]
    cases h : e n with
    | none =>
      refine ⟨le_rfl, fun x hx => False.elim hx⟩
    | some s =>
      rcases s with ⟨p, j⟩
      exact ⟨hclip_nn p, hQ_lip p j⟩
  · dsimp only [P] at hx ⊢
    cases h : e n with
    | none => rw [h] at hx; exact False.elim hx
    | some s =>
      rcases s with ⟨p, j⟩
      rw [(hQ_vel p j).1, (hQ_vel p j).2]
      exact ⟨rfl, rfl⟩

end SmallParameterStandardMap.Rigidity.R11
