module

public import SmallParameterStandardMap.Rigidity.R11.Step3b2a_R2RDisintAndCellTV

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3b2b): Perturbed Law `P_δ`, Total Variation Convergence, and Eq. (7)

Given a `GraphDecomp C` satisfying Eq. (6) (`exists_graphDecomp_eq6`), for any fixed `t : ℝ` and
tolerance `η ∈ (0, 1]`, constructs a threshold `δ₀ > 0` such that for every `δ ∈ (0, δ₀)` there
exist a measurable self-map `P : CrossingCode × CrossingCode → CrossingCode × CrossingCode` and
a measurable event `Ω_good` with:
1. Total variation bound: `(F.μ.map P) E ≤ F.μ E + ENNReal.ofReal η` and
   `F.μ E ≤ (F.μ.map P) E + ENNReal.ofReal η` for every measurable `E`.
2. Large probability: `F.μ Ω_goodᶜ ≤ ENNReal.ofReal η`.
3. Simultaneous Eq. (7) on both sides for every `p = (c₁, c₂) ∈ Ω_good` with `p' = (c'₁, c'₂) := P p`,
   keeping the target at its compensated representative `W` with actual-scale vectors
   `codeHeightShift u W`.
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

/-! ### 1. Basic Helpers: `norm2`, Rational Dense Enumeration, and Null-Set Transfer -/

private lemma norm2_nn_3b2b (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

private lemma norm2_add_le_3b2b (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have hsq_u : norm2 u ^ 2 = normSq2 u := Real.sq_sqrt (by unfold normSq2; positivity)
  have hsq_v : norm2 v ^ 2 = normSq2 v := Real.sq_sqrt (by unfold normSq2; positivity)
  have hcs : u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v :=
    le_of_abs_le (abs_le_of_sq_le_sq (by
      rw [mul_pow, hsq_u, hsq_v]; unfold normSq2; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)])
      (mul_nonneg (norm2_nn_3b2b u) (norm2_nn_3b2b v)))
  have hsq : norm2 (u + v) ^ 2 ≤ (norm2 u + norm2 v) ^ 2 := by
    rw [show norm2 (u + v) ^ 2 = normSq2 (u + v) from Real.sq_sqrt (by unfold normSq2; positivity),
      add_sq, hsq_u, hsq_v]
    unfold normSq2; simp; linarith
  exact le_of_abs_le (abs_le_of_sq_le_sq hsq (add_nonneg (norm2_nn_3b2b u) (norm2_nn_3b2b v)))

private lemma norm2_sub_le_3b2b (u v : ℝ × ℝ) : norm2 (u - v) ≤ norm2 u + norm2 v := by
  have hneg : norm2 (-v) = norm2 v := by unfold norm2 normSq2; simp
  simpa [sub_eq_add_neg, hneg] using norm2_add_le_3b2b u (-v)

private lemma norm2_sub_comm_3b2b (u v : ℝ × ℝ) : norm2 (u - v) = norm2 (v - u) := by
  unfold norm2 normSq2; simp; congr 1; ring

private lemma norm2_smul_3b2b (c : ℝ) (v : ℝ × ℝ) : norm2 (c • v) = |c| * norm2 v := by
  unfold norm2 normSq2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm2_le_two_mul_norm_3b2b (v : ℝ × ℝ) : norm2 v ≤ 2 * ‖v‖ := by
  have h1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have hsq : norm2 v ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [show norm2 v ^ 2 = normSq2 v from Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2
    have h1' : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_abs v.1, abs_nonneg v.1, norm_nonneg v]
    have h2' : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_abs v.2, abs_nonneg v.2, norm_nonneg v]
    nlinarith [norm_nonneg v]
  exact le_of_abs_le (abs_le_of_sq_le_sq hsq (by positivity))

private lemma norm_le_norm2_3b2b (v : ℝ × ℝ) : ‖v‖ ≤ norm2 v := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq : norm2 v ^ 2 = normSq2 v := Real.sq_sqrt (by unfold normSq2; positivity)
  refine max_le ?_ ?_
  · exact abs_le_of_sq_le_sq (by rw [hsq]; unfold normSq2; linarith [sq_nonneg v.2]) (norm2_nn_3b2b v)
  · exact abs_le_of_sq_le_sq (by rw [hsq]; unfold normSq2; linarith [sq_nonneg v.1]) (norm2_nn_3b2b v)

private lemma exists_rat_pair_enum :
    ∃ qPair : ℕ → (ℝ × ℝ) × (ℝ × ℝ),
      ∀ (u v : ℝ × ℝ) {r : ℝ}, 0 < r →
        ∃ k : ℕ, norm2 (u - (qPair k).1) < r ∧ norm2 (v - (qPair k).2) < r := by
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℚ × ℚ) × (ℚ × ℚ))
  refine ⟨fun k => ((((e k).1.1 : ℝ), ((e k).1.2 : ℝ)), (((e k).2.1 : ℝ), ((e k).2.2 : ℝ))), ?_⟩
  intro u v r hr
  have hr2 : 0 < r / 2 := by linarith
  obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show u.1 - r / 2 < u.1 + r / 2 by linarith)
  obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (show u.2 - r / 2 < u.2 + r / 2 by linarith)
  obtain ⟨q₃, hq₃1, hq₃2⟩ := exists_rat_btwn (show v.1 - r / 2 < v.1 + r / 2 by linarith)
  obtain ⟨q₄, hq₄1, hq₄2⟩ := exists_rat_btwn (show v.2 - r / 2 < v.2 + r / 2 by linarith)
  obtain ⟨k, hk⟩ := he ((q₁, q₂), (q₃, q₄))
  refine ⟨k, ?_, ?_⟩
  · dsimp only; rw [hk]
    have h1 : |u.1 - (q₁ : ℝ)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h2 : |u.2 - (q₂ : ℝ)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : norm2 (u - ((q₁ : ℝ), (q₂ : ℝ))) ^ 2 < r ^ 2 := by
      unfold norm2; rw [Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; simp
      nlinarith [sq_abs (u.1 - (q₁ : ℝ)), sq_abs (u.2 - (q₂ : ℝ))]
    nlinarith [norm2_nn_3b2b (u - ((q₁ : ℝ), (q₂ : ℝ)))]
  · dsimp only; rw [hk]
    have h1 : |v.1 - (q₃ : ℝ)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h2 : |v.2 - (q₄ : ℝ)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : norm2 (v - ((q₃ : ℝ), (q₄ : ℝ))) ^ 2 < r ^ 2 := by
      unfold norm2; rw [Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; simp
      nlinarith [sq_abs (v.1 - (q₃ : ℝ)), sq_abs (v.2 - (q₄ : ℝ))]
    nlinarith [norm2_nn_3b2b (v - ((q₃ : ℝ), (q₄ : ℝ)))]

/-- Operator norm bound on `matApp (D.L_mat x)` from `HasFDerivAt` of a Lipschitz function. -/
private lemma norm2_matApp_le_of_hasFDerivAt_lip {f : (ℝ × ℝ) → (ℝ × ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {z : ℝ × ℝ} {K : ℝ≥0} (hlip : LipschitzWith K f) (hfd : HasFDerivAt f (matToCLM M) z)
    (v : ℝ × ℝ) :
    norm2 (matApp M v) ≤ 2 * (K : ℝ) * norm2 v := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hcomp : HasDerivAt (fun s : ℝ => f (z + s • v)) (matToCLM M v) 0 := by
    have h0 : z + (0 : ℝ) • v = z := by simp
    exact (by rwa [h0] : HasFDerivAt f (matToCLM M) (z + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).norm
  have hbd : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), ‖s⁻¹ • (f (z + s • v) - f (z + (0 : ℝ) • v))‖ ≤ (K : ℝ) * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [zero_smul, add_zero, norm_smul, norm_inv, Real.norm_eq_abs]
    have hl : ‖f (z + s • v) - f z‖ ≤ (K : ℝ) * ‖s • v‖ := by
      simpa only [dist_eq_norm, add_sub_cancel_left] using hlip.dist_le_mul (z + s • v) z
    rw [norm_smul, Real.norm_eq_abs] at hl
    calc |s|⁻¹ * ‖f (z + s • v) - f z‖ ≤ |s|⁻¹ * ((K : ℝ) * (|s| * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (abs_nonneg s))
      _ = (K : ℝ) * ‖v‖ := by
          have hs0 : |s| ≠ 0 := abs_ne_zero.mpr hs
          field_simp [hs0]
  have hv : ‖matApp M v‖ ≤ (K : ℝ) * ‖v‖ := by
    have hbd' : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), ‖s⁻¹ • (f (z + (0 + s) • v) - f (z + (0 : ℝ) • v))‖ ≤ (K : ℝ) * ‖v‖ := by
      simpa only [zero_add] using hbd
    simpa only [matToCLM_apply] using le_of_tendsto hslope hbd'
  calc norm2 (matApp M v) ≤ 2 * ‖matApp M v‖ := norm2_le_two_mul_norm_3b2b _
    _ ≤ 2 * ((K : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ ≤ 2 * ((K : ℝ) * norm2 v) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_le_norm2_3b2b v) K.coe_nonneg) (by norm_num)
    _ = 2 * (K : ℝ) * norm2 v := by ring

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

private lemma isRegCode_of_mem_P_K_3b2b {n : ℕ}
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode} (hxK : x ∈ (D.P n).K) :
    IsRegCode γ x.2 := by
  have hm := (D.P n).mem_spec x hxK
  obtain ⟨χ₂, hr₂⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
  have hbr₂ : L₂.multiplier * det2 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 = 1 := by
    have := hm.2.2.2.2.2.2.2.2.2.1; rwa [det_B_orth] at this
  let X₂ : LabeledCrossing γ :=
    { label := L₂, point := ((D.P n).i₂, x.2.2.2.2.2.1),
      E := x.2.2.2.2.2.2.1, Y := x.2.2.2.2.2.2.2, bracket_one := hbr₂ }
  have hX₂_enc : X₂.encode = x.2 := by
    rcases x with ⟨q, ⟨b, A, a, k_i, z, E, Y⟩⟩
    dsimp only [LabeledCrossing.encode, X₂, labelCodeOf] at hm ⊢
    have hb : b = L₂.schedule.isAlternating := congrArg Prod.fst hm.2.2.1
    have hA : A = L₂.scale := congrArg (fun p => p.2.1) hm.2.2.1
    have ha : a = L₂.multiplier := congrArg (fun p => p.2.2) hm.2.2.1
    rw [hb, hA, ha, hm.2.2.2.1]
  rw [← hX₂_enc]; exact isRegCode_of_regular X₂ hr₂

private lemma mem_pieceEvent_of_supp_3b2b (n : ℕ) {zu : (ℝ × ℝ) × ℝ}
    (hzu : zu.1 ∈ D.pieceBaseSet n ∧
      (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁) :
    D.codeOfPiece n zu ∈ D.pieceEvent n := by
  rcases hzu.1.1 with ⟨x, hxK, hzx⟩
  have hm := (D.P n).mem_spec x hxK
  have hq_x : D.chartMap n zu.1 = x.1 := by
    refine Prod.ext (Prod.ext hm.1.symm ?_) hm.2.1.symm; rw [← hzx]; exact hm.2.2.2.2.1
  have hreg1_base : (D.chartMap n zu.1).1 ∈ scheduleRegSet L₁.scale L₁.schedule := by
    rw [hq_x, show x.1.1 = ((D.P n).i₁, x.1.1.2) from Prod.ext hm.1 rfl]
    obtain ⟨χ₁, hr₁⟩ := hm.2.2.2.2.2.2.2.2.2.2.1; exact ⟨_, _, χ₁, hr₁⟩
  let p₁ : CrossingCoord L₁.schedule :=
    (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1))
  have hfd1 : (D.codeOfPiece n zu).1 ∈ fundDomCode γ := by
    refine ⟨hzu.2.2.1, fun m => ?_⟩
    change 1 ≤ norm2 ((codeShiftFwd γ)^[m + 1] (coordToCode L₁ p₁)).2.2.2.2.2.1
    have hiter : (codeShiftFwd γ)^[m + 1] (coordToCode L₁ p₁) =
        coordToCode L₁ (dateShiftCoord L₁.scale L₁.schedule ((m + 1 : ℕ) : ℤ) p₁) :=
      codeShift_coordToCode L₁ (p := p₁) hreg1_base ((m + 1 : ℕ) : ℤ)
    have hE_nat := coordE_dateShiftCoord_nat L₁.multiplier_ne_zero (p := p₁) hreg1_base (m + 1)
    rw [hiter]; dsimp only [coordToCode]; rw [hE_nat]; exact hzu.2.2.2 m
  have hΘ_x : D.Θ n (D.chartMap n zu.1) = x.2 := by rw [hq_x]; exact D.Θ_eq n x hxK
  have hreg2 : IsRegCode γ x.2 := D.isRegCode_of_mem_P_K_3b2b hxK
  have hfd2 : x.2 ∈ fundDomCode γ := by rw [← hΘ_x]; exact hzu.1.2.2
  have hsh2 := labelCodeOf_codeToFund_heightShift_2b L₂ hm.2.2.1 hreg2 zu.2
  have hcomp_eq : D.toCompPair (D.codeOfPiece n zu) = x := by
    dsimp only [toCompPair, compMap, codeOfPiece]
    rw [codeToCoord_coordToCode L₁ p₁, add_sub_cancel_right, hΘ_x]
    refine Prod.ext hq_x ?_
    rw [codeToFund_heightShift_comp_2b L₂ hm.2.2.1 hreg2, neg_add_cancel]
    have h0 : codeHeightShift 0 x.2 = x.2 := by rcases x.2 with ⟨b, A, a, k_i, z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact codeToFund_eq_self_of_fundDom L₂ hm.2.2.1 hreg2 hfd2
  exact ⟨rfl, by dsimp only [codeOfPiece]; rw [hΘ_x]; exact hsh2.1,
    isRegCode_coordToCode L₁ hreg1_base, by dsimp only [codeOfPiece]; rw [hΘ_x]; exact hsh2.2.1,
    hfd1, by dsimp only [codeOfPiece]; rw [hΘ_x]; exact hsh2.2.2,
    by rw [hcomp_eq]; exact ⟨by rw [← hq_x]; exact hzu.1.2.1, (D.Θ_eq n x hxK).symm⟩⟩

/-- Null-set transfer from `C.σ_fin` on `D.G n` to `volume.withDensity (D.pieceDensity n)` on `ℝ² × ℝ`. -/
lemma withDensity_pieceDensity_null_of_σ_fin_null (n : ℕ)
    {N_x : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hNm : MeasurableSet N_x) (hN0 : C.σ_fin N_x = 0) :
    ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (D.pieceDensity n))
      { zu | zu.1 ∈ D.pieceBaseSet n ∧ (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1)) ∈ N_x } = 0 := by
  have hσ0 : C.σ N_x = 0 := C.σ_ac_fin hN0
  -- First show `F.μ (D.pieceEvent n ∩ D.toCompPair ⁻¹' N_x) = 0` via `C.product_eq`
  have hF0 : F.μ (D.pieceEvent n ∩ D.toCompPair ⁻¹' N_x) = 0 := by
    let ρ := F.μ.map (Prod.map (codeToCoord L₁) id)
    have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : CrossingCode → CrossingCode)) :=
      (measurable_codeToCoord L₁).prodMap measurable_id
    let S_pair : Set (CrossingCoord L₁.schedule × CrossingCode) :=
      { y | (y.1.1, y.2) ∈ N_x }
    have hSp_m : MeasurableSet S_pair :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hNm
    have hprod_S := congrArg (fun m => m S_pair) C.product_eq
    have hperm_m : Measurable (fun x : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) =>
        ((x.1.1, x.2), x.1.2)) :=
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    rw [Measure.map_apply (measurable_compMap γ L₁) hSp_m,
      Measure.map_apply hperm_m hSp_m] at hprod_S
    have hpre_prod : (fun x : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) =>
        ((x.1.1, x.2), x.1.2)) ⁻¹' S_pair = N_x ×ˢ (univ : Set ℝ) := by
      ext ⟨x, u⟩; simp [S_pair]
    rw [hpre_prod] at hprod_S
    have : SigmaFinite C.σ := C.σ_sf
    rw [Measure.prod_prod, hσ0, zero_mul] at hprod_S
    have hρ_fd : ρ ((fundDomCoord L₁ ×ˢ univ)ᶜ) = 0 := by
      have hm : MeasurableSet (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode))ᶜ :=
        ((measurableSet_fundDomCoord L₁).prod MeasurableSet.univ).compl
      rw [Measure.map_apply hmap_m hm]
      refine measure_mono_null (fun p hp => ?_) F.supp
      intro hS; apply hp
      have hr1 := (regular_of_isRegCode_label hS.1 hS.2.2.1).2.1
      have he1 := (regular_of_isRegCode_label hS.1 hS.2.2.1).2.2.1
      exact ⟨mem_fundDomCoord_of_mem_fundDomCode L₁ hr1 (by dsimp only [Prod.map]; rw [he1]; exact hS.2.2.2.2.1), mem_univ _⟩
    have hρ0 : ρ (compMap γ L₁ ⁻¹' S_pair) = 0 := by
      rw [← dateLift_restrict_fundDom L₁ hρ_fd,
        Measure.restrict_apply ((measurable_compMap γ L₁) hSp_m)]
      exact measure_mono_null inter_subset_left hprod_S
    rw [Measure.map_apply hmap_m ((measurable_compMap γ L₁) hSp_m)] at hρ0
    refine measure_mono_null (fun p hp => ?_) hρ0
    exact hp.2
  -- Push forward via `D.F_restrict_pieceEvent n`
  have hE_m : MeasurableSet (D.toCompPair ⁻¹' N_x) := D.measurable_toCompPair hNm
  have hrest := congrArg (fun m => m (D.toCompPair ⁻¹' N_x)) (D.F_restrict_pieceEvent n)
  rw [Measure.restrict_apply hE_m, Measure.map_apply (D.measurable_codeOfPiece n) hE_m] at hrest
  have hF0' : F.μ (D.toCompPair ⁻¹' N_x ∩ D.pieceEvent n) = 0 := by rwa [inter_comm]
  rw [hF0'] at hrest
  let A_bad : Set ((ℝ × ℝ) × ℝ) :=
    { zu | zu.1 ∈ D.pieceBaseSet n ∧ (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1)) ∈ N_x }
  have hAm : MeasurableSet A_bad :=
    (measurable_fst (D.measurableSet_pieceBaseSet n)).inter
      ((((D.measurable_chartMap n).comp measurable_fst).prodMk
        (((D.Θ_meas n).comp (D.measurable_chartMap n)).comp measurable_fst)) hNm)
  have hsub : A_bad ∩ { zu | (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁ } ⊆
      D.codeOfPiece n ⁻¹' (D.toCompPair ⁻¹' N_x) := by
    rintro zu ⟨⟨hzB, hN⟩, hfd⟩
    simp only [mem_preimage, toCompPair, compMap, codeOfPiece]
    rw [codeToCoord_coordToCode L₁
      (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)),
      add_sub_cancel_right]
    rcases hzB.1 with ⟨x, hxK, hzx⟩
    have hm := (D.P n).mem_spec x hxK
    have hq_x : D.chartMap n zu.1 = x.1 := by
      refine Prod.ext (Prod.ext hm.1.symm ?_) hm.2.1.symm
      rw [← hzx]; exact hm.2.2.2.2.1
    have hΘ_x : D.Θ n (D.chartMap n zu.1) = x.2 := by rw [hq_x]; exact D.Θ_eq n x hxK
    have hlbl2_x : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) := hm.2.2.1
    have hreg2_x : IsRegCode γ x.2 := D.isRegCode_of_mem_P_K_3b2b hxK
    have hfd2_x : x.2 ∈ fundDomCode γ := by rw [← hΘ_x]; exact hzB.2.2
    rw [hΘ_x, codeToFund_heightShift_comp_2b L₂ hlbl2_x hreg2_x, neg_add_cancel]
    have h0 : codeHeightShift 0 x.2 = x.2 := by rcases x.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    rw [h0, codeToFund_eq_self_of_fundDom L₂ hlbl2_x hreg2_x hfd2_x, ← hΘ_x]
    exact hN
  have h1 : ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (D.pieceDensity n)) A_bad =
      ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (D.pieceDensity n))
        (A_bad ∩ { zu | (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁ }) := by
    have hfd_m : MeasurableSet { zu : (ℝ × ℝ) × ℝ |
        (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁ } :=
      (((D.measurable_chartMap n).comp measurable_fst).prodMk
        (measurable_snd.add ((measurable_logNormStableVel L₁.scale L₁.schedule).comp
          ((D.measurable_chartMap n).comp measurable_fst)))) (measurableSet_fundDomCoord L₁)
    rw [withDensity_apply _ hAm, withDensity_apply _ (hAm.inter hfd_m),
      ← lintegral_indicator hAm, ← lintegral_indicator (hAm.inter hfd_m)]
    refine lintegral_congr fun zu => ?_
    by_cases hfd : (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁
    · by_cases hA : zu ∈ A_bad <;> simp [hA, hfd]
    · have h0 : D.pieceDensity n zu = 0 := by dsimp [pieceDensity]; simp [hfd]
      by_cases hA : zu ∈ A_bad <;> simp [hA, hfd, h0]
  rw [h1]
  exact measure_mono_null hsub hrest.symm

/-- Actual-scale source expanding vector on piece `n` at `(z, u)`: equals `(D.codeOfPiece n (z, u)).1.E`. -/
def E1Act (n : ℕ) (zu : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  Real.exp (-zu.2) • normExpandVel L₁.scale L₁.schedule L₁.multiplier (D.chartMap n zu.1)

/-- Actual-scale target expanding vector on piece `n` at `(z, u)`: equals `(codeHeightShift u (D.Θ n q)).E`. -/
def E2Act (n : ℕ) (zu : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  Real.exp (-zu.2) • (D.Θ n (D.chartMap n zu.1)).2.2.2.2.2.1

lemma measurable_E1Act (n : ℕ) : Measurable (D.E1Act n) := by
  have he : Measurable (fun zu : (ℝ × ℝ) × ℝ => Real.exp (-zu.2)) :=
    Real.continuous_exp.measurable.comp measurable_snd.neg
  have hE : Measurable (fun zu : (ℝ × ℝ) × ℝ =>
      normExpandVel L₁.scale L₁.schedule L₁.multiplier (D.chartMap n zu.1)) :=
    (measurable_coordE L₁.scale L₁.schedule L₁.multiplier).comp
      (((D.measurable_chartMap n).comp measurable_fst).prodMk
        ((measurable_logNormStableVel L₁.scale L₁.schedule).comp ((D.measurable_chartMap n).comp measurable_fst)))
  exact (he.mul hE.fst).prodMk (he.mul hE.snd)

lemma measurable_E2Act (n : ℕ) : Measurable (D.E2Act n) := by
  have he : Measurable (fun zu : (ℝ × ℝ) × ℝ => Real.exp (-zu.2)) :=
    Real.continuous_exp.measurable.comp measurable_snd.neg
  have hE : Measurable (fun zu : (ℝ × ℝ) × ℝ => (D.Θ n (D.chartMap n zu.1)).2.2.2.2.2.1) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp ((D.Θ_meas n).comp ((D.measurable_chartMap n).comp measurable_fst))))))))
  exact (he.mul hE.fst).prodMk (he.mul hE.snd)

lemma codeOfPiece_E1_eq (n : ℕ) (zu : (ℝ × ℝ) × ℝ) :
    (D.codeOfPiece n zu).1.2.2.2.2.2.1 = D.E1Act n zu := by
  dsimp only [codeOfPiece, coordToCode, E1Act, normExpandVel]
  rw [coordE_eq_smul_scheduleESel, coordE_eq_smul_scheduleESel, smul_smul]
  congr 1
  rw [neg_add, Real.exp_add]; ring

/-! ### 2. Main Theorem: Perturbed Law `P_δ` with TV Convergence and Simultaneous Eq. (7) -/

/-- For every fixed `t : ℝ` and tolerance `η ∈ (0, 1]`, there exists `δ₀ > 0` such that for
every `δ ∈ (0, δ₀)` there exist a measurable map `P : CrossingCode × CrossingCode → CrossingCode × CrossingCode`
and a measurable event `Ω_good` achieving TV distance `≤ η`, failure probability `≤ η`, and
simultaneous Eq. (7) on both sides (with target at its compensated representative `W` scaled by `u`). -/
theorem exists_perturbed_map_tv_eq7
    (heq6 : ∀ᵐ x ∂C.σ_fin,
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier)
    (t : ℝ) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ (P : CrossingCode × CrossingCode → CrossingCode × CrossingCode)
        (Ω_good : Set (CrossingCode × CrossingCode)),
        Measurable P ∧ MeasurableSet Ω_good ∧
        (∀ E : Set (CrossingCode × CrossingCode), MeasurableSet E →
          (F.μ.map P) E ≤ F.μ E + ENNReal.ofReal η ∧
          F.μ E ≤ (F.μ.map P) E + ENNReal.ofReal η) ∧
        F.μ Ω_goodᶜ ≤ ENNReal.ofReal η ∧
        ∀ p ∈ Ω_good,
          ∃ (n : ℕ) (u : ℝ) (z₁ z'₁ z₂ z'₂ : ℝ × ℝ) (W W' : CrossingCode),
            let p' := P p
            let c₂_act := codeHeightShift u W
            let c'₂_act := codeHeightShift u W'
            p ∈ D.pieceEvent n ∧ p' ∈ D.pieceEvent n ∧
            u = (D.pieceLift n p).2 ∧ W = D.Θ n (D.chartMap n (D.pieceLift n p).1) ∧
            p.1.2.2.2.1 = (D.P n).i₁.val ∧ p'.1.2.2.2.1 = (D.P n).i₁.val ∧
            radianLiftProj z₁ = p.1.2.2.2.2.1 ∧ radianLiftProj z'₁ = p'.1.2.2.2.2.1 ∧
            W.2.2.2.1 = (D.P n).i₂.val ∧ W'.2.2.2.1 = (D.P n).i₂.val ∧
            radianLiftProj z₂ = W.2.2.2.2.1 ∧ radianLiftProj z'₂ = W'.2.2.2.2.1 ∧
            labelCodeOf W = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
            labelCodeOf W' = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
            IsRegCode γ W ∧ IsRegCode γ W' ∧
            W ∈ fundDomCode γ ∧ W' ∈ fundDomCode γ ∧
            p.2 = codeToFund γ c₂_act ∧ p'.2 = codeToFund γ c'₂_act ∧
            norm2 (z'₁ - z₁ - (δ * t) • p.1.2.2.2.2.2.1) ≤ η * δ ∧
            norm2 (p'.1.2.2.2.2.2.1 - p.1.2.2.2.2.2.1) ≤ η ∧
            norm2 (z'₂ - z₂ - (δ * t) • c₂_act.2.2.2.2.2.1) ≤ η * δ ∧
            norm2 (c'₂_act.2.2.2.2.2.1 - c₂_act.2.2.2.2.2.1) ≤ η := by
  have : IsProbabilityMeasure F.μ := F.isProb
  -- Step 1: Finite piece cutoff `N` leaving tail mass `≤ η / 4`
  have hsum_piece : HasSum (fun n : ℕ => ∫⁻ zu : (ℝ × ℝ) × ℝ, D.pieceDensity n zu ∂volume) 1 := by
    rw [← D.tsum_lintegral_pieceDensity]; exact ENNReal.summable.hasSum
  have htail_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ∫⁻ zu, D.pieceDensity n zu ∂volume)
      atTop (𝓝 (1 : ℝ≥0∞)) := hsum_piece.tendsto_sum_nat
  have hlt1 : (1 : ℝ≥0∞) - ENNReal.ofReal (η / 4) < 1 := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 4) := ENNReal.ofReal_pos.mpr (by linarith)
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  obtain ⟨N, hN_ge⟩ := (htail_lim.eventually (Ioi_mem_nhds hlt1)).exists
  -- Step 2: Rational pair enumeration and per-piece cell radius `r_n` + finite cell cutoff `K_n`
  obtain ⟨qPair, hqPair⟩ := exists_rat_pair_enum
  let r_n : ℕ → ℝ := fun n => η / (8 * (|t| + 1) * (2 * D.C_lip n + 2))
  have hrn_pos : ∀ n : ℕ, 0 < r_n n := fun n => by
    have hC := D.hClip_nn n
    dsimp [r_n]; positivity
  let suppSet : ℕ → Set ((ℝ × ℝ) × ℝ) := fun n =>
    { zu | zu.1 ∈ D.pieceBaseSet n ∧
      (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁ }
  have hsupp_m : ∀ n, MeasurableSet (suppSet n) := fun n =>
    (measurable_fst (D.measurableSet_pieceBaseSet n)).inter
      ((((D.measurable_chartMap n).comp measurable_fst).prodMk
        (measurable_snd.add ((measurable_logNormStableVel L₁.scale L₁.schedule).comp
          ((D.measurable_chartMap n).comp measurable_fst)))) (measurableSet_fundDomCoord L₁))
  let rawCell : ℕ → ℕ → Set ((ℝ × ℝ) × ℝ) := fun n k =>
    suppSet n ∩ { zu | norm2 (D.E1Act n zu - (qPair k).1) < r_n n ∧
      norm2 (D.E2Act n zu - (qPair k).2) < r_n n }
  have hraw_m : ∀ n k, MeasurableSet (rawCell n k) := fun n k => by
    have hm1 : Measurable (fun zu : (ℝ × ℝ) × ℝ => norm2 (D.E1Act n zu - (qPair k).1)) := by
      unfold norm2 normSq2
      exact Real.continuous_sqrt.measurable.comp
        ((((D.measurable_E1Act n).fst.sub measurable_const).pow_const 2).add
          (((D.measurable_E1Act n).snd.sub measurable_const).pow_const 2))
    have hm2 : Measurable (fun zu : (ℝ × ℝ) × ℝ => norm2 (D.E2Act n zu - (qPair k).2)) := by
      unfold norm2 normSq2
      exact Real.continuous_sqrt.measurable.comp
        ((((D.measurable_E2Act n).fst.sub measurable_const).pow_const 2).add
          (((D.measurable_E2Act n).snd.sub measurable_const).pow_const 2))
    exact (hsupp_m n).inter ((hm1 measurableSet_Iio).inter (hm2 measurableSet_Iio))
  let cell : ℕ → ℕ → Set ((ℝ × ℝ) × ℝ) := fun n k =>
    rawCell n k \ ⋃ j < k, rawCell n j
  have hcell_m : ∀ n k, MeasurableSet (cell n k) := fun n k =>
    (hraw_m n k).diff (MeasurableSet.biUnion (to_countable _) fun j _ => hraw_m n j)
  have hcell_disj : ∀ n, Pairwise (Disjoint on cell n) := fun n i j hij => by
    change Disjoint (cell n i) (cell n j)
    rw [Set.disjoint_left]
    intro zu hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hi.1⟩⟩)
    · exact hi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, hj.1⟩⟩)
  have hcell_union : ∀ n, ⋃ k : ℕ, cell n k = suppSet n := fun n => by
    ext zu; constructor
    · rintro ⟨_, ⟨k, rfl⟩, hzu⟩; exact hzu.1.1
    · intro hzu
      have hex : ∃ k : ℕ, zu ∈ rawCell n k := by
        obtain ⟨k, hk1, hk2⟩ := hqPair (D.E1Act n zu) (D.E2Act n zu) (hrn_pos n)
        exact ⟨k, hzu, hk1, hk2⟩
      let k₀ := Nat.find hex
      have hk₀ : zu ∈ rawCell n k₀ := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨k₀, hk₀, ?_⟩
      intro hprev
      obtain ⟨j, hj_lt, hj_mem⟩ := mem_iUnion₂.mp hprev
      exact Nat.find_min hex hj_lt hj_mem
  let μ_piece : ℕ → Measure ((ℝ × ℝ) × ℝ) := fun n =>
    (volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (D.pieceDensity n)
  have hμ_piece_fin : ∀ n, IsFiniteMeasure (μ_piece n) := fun n =>
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact D.lintegral_pieceDensity_lt_top n⟩
  -- For each `n < N`, choose `K_n` so that `μ_piece n (suppSet n \ ⋃ k < K_n, cell n k) ≤ η / (4 * (N + 1))`
  have hex_K : ∀ n : ℕ, ∃ K : ℕ,
      μ_piece n ((⋃ k ∈ Finset.range K, cell n k)ᶜ) ≤ ENNReal.ofReal (η / (4 * ((N : ℝ) + 1))) := fun n => by
    have : IsFiniteMeasure (μ_piece n) := hμ_piece_fin n
    have hμ_supp : μ_piece n (suppSet n)ᶜ = 0 := by
      rw [withDensity_apply _ (hsupp_m n).compl, ← lintegral_indicator (hsupp_m n).compl]
      refine (lintegral_eq_zero_iff ((D.measurable_pieceDensity n).indicator (hsupp_m n).compl)).mpr ?_
      refine Eventually.of_forall fun zu => ?_
      by_cases h : zu ∈ suppSet n
      · simp [h]
      · have h0 : D.pieceDensity n zu = 0 := by dsimp [pieceDensity, suppSet] at h ⊢; simp [h]
        simp [h, h0]
    have hlim : Tendsto (fun K : ℕ => μ_piece n (⋃ k ∈ Finset.range K, cell n k))
        atTop (𝓝 (μ_piece n (⋃ k : ℕ, cell n k))) := by
      have hU : ⋃ K : ℕ, (⋃ k ∈ Finset.range K, cell n k) = ⋃ k : ℕ, cell n k := by
        ext zu; simp only [mem_iUnion, Finset.mem_range]; constructor
        · rintro ⟨_, k, _, hk⟩; exact ⟨k, hk⟩
        · rintro ⟨k, hk⟩; exact ⟨k + 1, k, Nat.lt_succ_self k, hk⟩
      rw [← hU]
      exact tendsto_measure_iUnion_atTop (fun a b hab =>
        iUnion₂_mono' fun k hk => ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hab), Subset.rfl⟩)
    rw [hcell_union n] at hlim
    have htot : μ_piece n (suppSet n) = μ_piece n univ := by
      have := measure_add_measure_compl (μ := μ_piece n) (hsupp_m n)
      rw [hμ_supp, add_zero] at this; exact this
    rw [htot] at hlim
    have hcompl_lim : Tendsto (fun K : ℕ => μ_piece n (⋃ k ∈ Finset.range K, cell n k)ᶜ) atTop (𝓝 0) := by
      have hsub : ∀ K : ℕ, μ_piece n (⋃ k ∈ Finset.range K, cell n k)ᶜ =
          μ_piece n univ - μ_piece n (⋃ k ∈ Finset.range K, cell n k) := fun K => by
        rw [measure_compl (Finset.measurableSet_biUnion _ fun k _ => hcell_m n k) (measure_ne_top (μ_piece n) _)]
      simp_rw [hsub]
      have := ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl (measure_ne_top (μ_piece n) univ))
      simpa only [tsub_self] using this
    exact (hcompl_lim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))).exists
  choose K_fn hK_fn using hex_K
  -- Step 3: For each `n < N`, get measurable `C.σ_fin`-null superset `N_x n` of bad differentiability/Eq.(6) points
  have hex_Nx : ∀ n : ℕ, ∃ N_x : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode),
      MeasurableSet N_x ∧ C.σ_fin N_x = 0 ∧
      ∀ x ∈ D.G n, x ∉ N_x →
        HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat x)) ((D.P n).z₁ x) ∧
        matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 := fun n => by
    have hae : ∀ᵐ x ∂C.σ_fin, x ∈ D.G n →
        HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat x)) ((D.P n).z₁ x) ∧
        matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 := by
      filter_upwards [D.hasFDerivAt_liftPosExt_ae n, heq6] with x hfd h6 hxG
      exact ⟨hfd hxG, h6.1⟩
    obtain ⟨N_x, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
    refine ⟨N_x, hNm, hN0, fun x hxG hxN => ?_⟩
    by_contra hnot
    exact hxN (hsub fun h => hnot (h hxG))
  choose N_x hNx_m hNx_0 hNx_good using hex_Nx
  let N_zu : ℕ → Set ((ℝ × ℝ) × ℝ) := fun n =>
    { zu | zu.1 ∈ D.pieceBaseSet n ∧ (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1)) ∈ N_x n }
  have hNzu_m : ∀ n, MeasurableSet (N_zu n) := fun n =>
    (measurable_fst (D.measurableSet_pieceBaseSet n)).inter
      ((((D.measurable_chartMap n).comp measurable_fst).prodMk
        (((D.Θ_meas n).comp (D.measurable_chartMap n)).comp measurable_fst)) (hNx_m n))
  have hNzu_0 : ∀ n, μ_piece n (N_zu n) = 0 := fun n =>
    D.withDensity_pieceDensity_null_of_σ_fin_null n (hNx_m n) (hNx_0 n)
  -- Step 4: Total finite number of active cells `M_tot = ∑ n < N, K_fn n + 1`
  let M_tot : ℕ := (∑ n ∈ Finset.range N, K_fn n) + 1
  have hMtot_pos : (0 : ℝ) < (M_tot : ℝ) := by positivity
  let cellDens : ℕ → ℕ → (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun n k =>
    (cell n k).indicator (D.pieceDensity n)
  have hcellDens_m : ∀ n k, Measurable (cellDens n k) := fun n k =>
    (D.measurable_pieceDensity n).indicator (hcell_m n k)
  have hcellDens_fin : ∀ n k, ∫⁻ zu, cellDens n k zu ∂volume < ⊤ := fun n k =>
    lt_of_le_of_lt (lintegral_mono (indicator_le_self _ _)) (D.lintegral_pieceDensity_lt_top n)
  let Δ_cell : ℕ → ℕ → ℝ → ℝ≥0∞ := fun n k δ =>
    ∫⁻ zu : (ℝ × ℝ) × ℝ,
      ‖(cellDens n k (zu.1 - (δ * t) • (qPair k).1, zu.2)).toReal - (cellDens n k zu).toReal‖ₑ ∂volume
  -- `L¹` translation continuity for each active cell `(n, k)`
  have hΔ_lim : ∀ n k, Tendsto (fun δ : ℝ => Δ_cell n k δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := fun n k => by
    let f_real : (ℝ × ℝ) × ℝ → ℝ := fun zu => (cellDens n k zu).toReal
    have hf_int : Integrable f_real (volume : Measure ((ℝ × ℝ) × ℝ)) := by
      refine ⟨(hcellDens_m n k).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      refine lt_of_le_of_lt (lintegral_mono fun zu => ?_) (hcellDens_fin n k)
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have h0 := lintegral_enorm_sub_translate_tendsto_zero hf_int (qPair k).1
    have hmul : Tendsto (fun δ : ℝ => δ * t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h : Tendsto (fun δ : ℝ => δ * t) (𝓝 (0 : ℝ)) (𝓝 (0 * t)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact h0.comp hmul
  -- Target differentiability bad set for each active cell `(n, k)`
  let BadDiffAt : ℕ → ℕ → ℝ → Set ((ℝ × ℝ) × ℝ) := fun n k δ =>
    cell n k ∩ { zu |
      (η / 2) * δ < norm2 (D.liftPosExt n (zu.1 + (δ * t) • (qPair k).1) - D.liftPosExt n zu.1 -
        (δ * t) • matApp (D.L_mat (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1))) (qPair k).1) }
  have hBadDiff_m : ∀ n k δ, MeasurableSet (BadDiffAt n k δ) := fun n k δ => by
    have hL_m : ∀ i j : Fin 2, Measurable (fun zu : (ℝ × ℝ) × ℝ =>
        D.L_mat (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1)) i j) := fun i j =>
      (D.measurable_L_mat_entry i j).comp (((D.measurable_chartMap n).comp measurable_fst).prodMk
        (((D.Θ_meas n).comp (D.measurable_chartMap n)).comp measurable_fst))
    have hmv_m : Measurable (fun zu : (ℝ × ℝ) × ℝ =>
        matApp (D.L_mat (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1))) (qPair k).1) := by
      unfold matApp
      exact (((hL_m 0 0).mul measurable_const).add ((hL_m 0 1).mul measurable_const)).prodMk
        (((hL_m 1 0).mul measurable_const).add ((hL_m 1 1).mul measurable_const))
    have hlip_m : Measurable (D.liftPosExt n) := (D.lipschitzWith_liftPosExt n).continuous.measurable
    have hdiff_m : Measurable (fun zu : (ℝ × ℝ) × ℝ =>
        D.liftPosExt n (zu.1 + (δ * t) • (qPair k).1) - D.liftPosExt n zu.1 -
          (δ * t) • matApp (D.L_mat (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1))) (qPair k).1) :=
      ((hlip_m.comp (measurable_fst.add measurable_const)).sub (hlip_m.comp measurable_fst)).sub
        ((measurable_const.mul hmv_m.fst).prodMk (measurable_const.mul hmv_m.snd))
    have hn_m : Measurable (fun zu : (ℝ × ℝ) × ℝ =>
        norm2 (D.liftPosExt n (zu.1 + (δ * t) • (qPair k).1) - D.liftPosExt n zu.1 -
          (δ * t) • matApp (D.L_mat (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1))) (qPair k).1)) := by
      unfold norm2 normSq2
      exact Real.continuous_sqrt.measurable.comp ((hdiff_m.fst.pow_const 2).add (hdiff_m.snd.pow_const 2))
    exact (hcell_m n k).inter (hn_m measurableSet_Ioi)
  -- Dominated convergence: `μ_piece n (BadDiffAt n k δ) → 0` as `δ → 0+`
  have hBadDiff_lim : ∀ n k, Tendsto (fun δ : ℝ => μ_piece n (BadDiffAt n k δ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    intro n k
    have heq_int : ∀ δ : ℝ, μ_piece n (BadDiffAt n k δ) =
        ∫⁻ zu, (BadDiffAt n k δ).indicator (fun _ => (1 : ℝ≥0∞)) zu ∂(μ_piece n) := fun δ => by
      rw [lintegral_indicator (hBadDiff_m n k δ), setLIntegral_const, one_mul]
    simp_rw [heq_int]
    have hlim0 : ∫⁻ _ : (ℝ × ℝ) × ℝ, (0 : ℝ≥0∞) ∂(μ_piece n) = 0 := lintegral_zero
    rw [← hlim0]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
      (Eventually.of_forall fun δ => (measurable_const.indicator (hBadDiff_m n k δ)))
      (Eventually.of_forall fun δ => Eventually.of_forall fun zu => indicator_le_self _ _ zu)
      (by simp [measure_ne_top]) ?_
    filter_upwards [compl_mem_ae_iff.mpr (hNzu_0 n)] with zu hzu_notN
    by_cases hzu_c : zu ∈ cell n k
    · -- At `zu ∈ cell n k \ N_zu n`, `D.liftPosExt n` has Fréchet derivative `D.L_mat x` at `zu.1`
      have hzB : zu.1 ∈ D.pieceBaseSet n := hzu_c.1.1.1
      rcases hzB.1 with ⟨x, hxK, hzx⟩
      have hm := (D.P n).mem_spec x hxK
      have hq_x : D.chartMap n zu.1 = x.1 := by
        refine Prod.ext (Prod.ext hm.1.symm ?_) hm.2.1.symm
        rw [← hzx]; exact hm.2.2.2.2.1
      have hΘ_x : D.Θ n (D.chartMap n zu.1) = x.2 := by rw [hq_x]; exact D.Θ_eq n x hxK
      have hxG : x ∈ D.G n := ⟨by rw [← hq_x]; exact hzB.2.1, (D.Θ_eq n x hxK).symm⟩
      have hxN : x ∉ N_x n := fun h => hzu_notN ⟨hzB, by rw [hΘ_x, hq_x]; exact h⟩
      have hfd : HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat x)) zu.1 := by
        rw [← hzx]; exact (hNx_good n x hxG hxN).1
      -- Show `(BadDiffAt n k δ).indicator 1 zu = 0` for all sufficiently small `δ > 0`
      have hev_zero : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
          (BadDiffAt n k δ).indicator (fun _ => (1 : ℝ≥0∞)) zu = 0 := by
        let c_small : ℝ := η / (4 * ((|t| + 1) * (‖(qPair k).1‖ + 1)))
        have hc_pos : 0 < c_small := by dsimp [c_small]; positivity
        have hlo := (hfd.isLittleO.bound hc_pos)
        rw [Metric.eventually_nhds_iff] at hlo
        obtain ⟨ρ_fd, hρ_pos, hρ⟩ := hlo
        let δ_cut : ℝ := ρ_fd / ((|t| + 1) * (‖(qPair k).1‖ + 1))
        have hδc_pos : 0 < δ_cut := by dsimp [δ_cut]; positivity
        filter_upwards [Ioo_mem_nhdsGT hδc_pos] with δ ⟨hδ_pos, hδ_lt⟩
        have hstep_norm : ‖(δ * t) • (qPair k).1‖ < ρ_fd := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
          have h1 : δ * ((|t| + 1) * (‖(qPair k).1‖ + 1)) < ρ_fd := (lt_div_iff₀ (by positivity)).mp hδ_lt
          have h2 : |t| * ‖(qPair k).1‖ ≤ (|t| + 1) * (‖(qPair k).1‖ + 1) := by
            nlinarith [abs_nonneg t, norm_nonneg (qPair k).1]
          nlinarith
        have hbd := hρ (y := zu.1 + (δ * t) • (qPair k).1) (by
          rw [dist_eq_norm, add_sub_cancel_left]; exact hstep_norm)
        simp only [add_sub_cancel_left, map_smul, matToCLM_apply] at hbd
        have hnorm2_le : norm2 (D.liftPosExt n (zu.1 + (δ * t) • (qPair k).1) - D.liftPosExt n zu.1 -
            (δ * t) • matApp (D.L_mat (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1))) (qPair k).1) ≤
            (η / 2) * δ := by
          rw [hΘ_x, hq_x]
          calc norm2 (D.liftPosExt n (zu.1 + (δ * t) • (qPair k).1) - D.liftPosExt n zu.1 -
                (δ * t) • matApp (D.L_mat x) (qPair k).1)
              ≤ 2 * ‖D.liftPosExt n (zu.1 + (δ * t) • (qPair k).1) - D.liftPosExt n zu.1 -
                (δ * t) • matApp (D.L_mat x) (qPair k).1‖ := norm2_le_two_mul_norm_3b2b _
            _ ≤ 2 * (c_small * ‖(δ * t) • (qPair k).1‖) := mul_le_mul_of_nonneg_left hbd (by norm_num)
            _ = 2 * (c_small * (δ * |t| * ‖(qPair k).1‖)) := by
                rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
            _ ≤ 2 * (c_small * (δ * ((|t| + 1) * (‖(qPair k).1‖ + 1)))) := by
                have h2 : |t| * ‖(qPair k).1‖ ≤ (|t| + 1) * (‖(qPair k).1‖ + 1) := by
                  nlinarith only [abs_nonneg t, norm_nonneg (qPair k).1]
                have h3 : δ * (|t| * ‖(qPair k).1‖) ≤ δ * ((|t| + 1) * (‖(qPair k).1‖ + 1)) :=
                  mul_le_mul_of_nonneg_left h2 hδ_pos.le
                have h4 : c_small * (δ * (|t| * ‖(qPair k).1‖)) ≤ c_small * (δ * ((|t| + 1) * (‖(qPair k).1‖ + 1))) :=
                  mul_le_mul_of_nonneg_left h3 hc_pos.le
                linarith only [h4]
            _ = (η / 2) * δ := by
                dsimp [c_small]
                field_simp [show (|t| + 1) * (‖(qPair k).1‖ + 1) ≠ 0 by positivity]
                ring
        have hnot_bad : zu ∉ BadDiffAt n k δ := fun hb => not_lt_of_ge hnorm2_le hb.2
        simp [hnot_bad]
      exact tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm)
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun δ => ?_)
      have hnot : zu ∉ BadDiffAt n k δ := fun hb => hzu_c hb.1
      simp [hnot]
  -- Step 5: Pick uniform `δ₀ > 0` for the finite family `n < N, k < K_fn n`
  have hev_all : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (∀ n ∈ Finset.range N, ∀ k ∈ Finset.range (K_fn n),
        2 * Δ_cell n k δ ≤ ENNReal.ofReal (η / (4 * (M_tot : ℝ))) ∧
        μ_piece n (BadDiffAt n k δ) ≤ ENNReal.ofReal (η / (4 * (M_tot : ℝ)))) := by
    rw [Filter.eventually_all_finset]
    intro n _
    rw [Filter.eventually_all_finset]
    intro k _
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 2 * Δ_cell n k δ ≤ ENNReal.ofReal (η / (4 * (M_tot : ℝ))) := by
      have hlim2 : Tendsto (fun δ => 2 * Δ_cell n k δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hΔ_lim n k) (Or.inr (by norm_num))
      exact hlim2.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), μ_piece n (BadDiffAt n k δ) ≤ ENNReal.ofReal (η / (4 * (M_tot : ℝ))) :=
      (hBadDiff_lim n k).eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
    exact h1.and h2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_lt => ?_⟩
  have hδ_good := hδ₀_spec ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt, hδ_pos⟩
  -- Shared finite piecewise measurability helper
  have hfin_meas : ∀ {α : Type} [MeasurableSpace α] (S : ℕ → Set α) (g : ℕ → α → α) (f : α → α) (M : ℕ),
      (∀ k, MeasurableSet (S k)) → (∀ k, Measurable (g k)) →
      (∀ k ∈ Finset.range M, ∀ a ∈ S k, f a = g k a) →
      (∀ a, (∀ k ∈ Finset.range M, a ∉ S k) → f a = a) → Measurable f := by
    intro α _ S g f M hSm hgm hfg hfid E hE
    have hpre : f ⁻¹' E =
        (⋃ k ∈ Finset.range M, S k ∩ g k ⁻¹' E) ∪ ((⋃ k ∈ Finset.range M, S k)ᶜ ∩ E) := by
      ext a; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      by_cases hex : ∃ k ∈ Finset.range M, a ∈ S k
      · obtain ⟨k, hk, hak⟩ := hex
        constructor
        · intro hfa; left; exact ⟨k, hk, hak, by rwa [← hfg k hk a hak]⟩
        · rintro (⟨j, hj, haj, hgj⟩ | ⟨hno, _⟩)
          · rwa [hfg j hj a haj]
          · exact False.elim (hno ⟨k, hk, hak⟩)
      · have hno : ∀ k ∈ Finset.range M, a ∉ S k := fun k hk hak => hex ⟨k, hk, hak⟩
        constructor
        · intro hfa; right; exact ⟨fun ⟨k, hk, hak⟩ => hno k hk hak, by rwa [← hfid a hno]⟩
        · rintro (⟨j, hj, haj, _⟩ | ⟨_, haE⟩)
          · exact False.elim (hno j hj haj)
          · rwa [hfid a hno]
    rw [hpre]
    exact (Finset.measurableSet_biUnion _ fun k _ => (hSm k).inter (hgm k hE)).union
      ((Finset.measurableSet_biUnion _ fun k _ => hSm k).compl.inter hE)
  -- Step 6: Define the global measurable map `P` and good event `Ω_good` for this `δ`
  let T_piece : ℕ → ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) := fun n zu =>
    if h : ∃ k ∈ Finset.range (K_fn n), zu ∈ cell n k then
      cellTranslate (cell n (Classical.choose h)) ((δ * t) • (qPair (Classical.choose h)).1) zu
    else zu
  have hT_piece_eq : ∀ n k, k ∈ Finset.range (K_fn n) → ∀ zu ∈ cell n k,
      T_piece n zu = cellTranslate (cell n k) ((δ * t) • (qPair k).1) zu := fun n k hk zu hzu => by
    have hex : ∃ j ∈ Finset.range (K_fn n), zu ∈ cell n j := ⟨k, hk, hzu⟩
    dsimp only [T_piece]; simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = k := by
      by_contra hne; exact Set.disjoint_left.mp (hcell_disj n hne) (Classical.choose_spec hex).2 hzu
    rw [hch]
  have hT_piece_outside : ∀ n zu, (∀ k ∈ Finset.range (K_fn n), zu ∉ cell n k) →
      T_piece n zu = zu := fun n zu hout => by
    have hnot : ¬ ∃ k ∈ Finset.range (K_fn n), zu ∈ cell n k := fun ⟨k, hk, hzu⟩ => hout k hk hzu
    dsimp only [T_piece]; simp only [hnot, ↓reduceDIte]
  have hT_piece_m : ∀ n, Measurable (T_piece n) := fun n =>
    hfin_meas (cell n) (fun k => cellTranslate (cell n k) ((δ * t) • (qPair k).1)) (T_piece n) (K_fn n)
      (hcell_m n) (fun k => measurable_cellTranslate (hcell_m n k) _) (hT_piece_eq n) (hT_piece_outside n)
  let P : CrossingCode × CrossingCode → CrossingCode × CrossingCode := fun p =>
    if h : ∃ n ∈ Finset.range N, p ∈ D.pieceEvent n then
      D.codeOfPiece (Classical.choose h) (T_piece (Classical.choose h) (D.pieceLift (Classical.choose h) p))
    else p
  have hP_eq : ∀ n ∈ Finset.range N, ∀ p ∈ D.pieceEvent n,
      P p = D.codeOfPiece n (T_piece n (D.pieceLift n p)) := fun n hn p hp => by
    have hex : ∃ m ∈ Finset.range N, p ∈ D.pieceEvent m := ⟨n, hn, hp⟩
    dsimp only [P]; simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = n := by
      by_contra hne; exact Set.disjoint_left.mp (D.pieceEvent_disjoint hne) (Classical.choose_spec hex).2 hp
    rw [hch]
  have hP_outside : ∀ p, (∀ n ∈ Finset.range N, p ∉ D.pieceEvent n) → P p = p := fun p hout => by
    have hnot : ¬ ∃ n ∈ Finset.range N, p ∈ D.pieceEvent n := fun ⟨n, hn, hp⟩ => hout n hn hp
    dsimp only [P]; simp only [hnot, ↓reduceDIte]
  have hP_m : Measurable P :=
    hfin_meas D.pieceEvent (fun n => D.codeOfPiece n ∘ T_piece n ∘ D.pieceLift n) P N
      D.measurableSet_pieceEvent
      (fun n => (D.measurable_codeOfPiece n).comp ((hT_piece_m n).comp (D.measurable_pieceLift n)))
      hP_eq hP_outside
  -- Step 7: Total variation bound on `F.μ.map P`
  have hTV : ∀ E : Set (CrossingCode × CrossingCode), MeasurableSet E →
      (F.μ.map P) E ≤ F.μ E + ENNReal.ofReal η ∧ F.μ E ≤ (F.μ.map P) E + ENNReal.ofReal η := by
    intro E hE
    let U_act : Set (CrossingCode × CrossingCode) := ⋃ n ∈ Finset.range N, D.pieceEvent n
    have hU_m : MeasurableSet U_act := Finset.measurableSet_biUnion _ fun n _ => D.measurableSet_pieceEvent n
    -- Split `F.μ` into `∑_{n < N} F.μ.restrict (D.pieceEvent n)` + `F.μ.restrict U_actᶜ`
    have hsplit_F : ∀ S : Set (CrossingCode × CrossingCode), MeasurableSet S →
        F.μ S = (∑ n ∈ Finset.range N, (F.μ.restrict (D.pieceEvent n)) S) + (F.μ.restrict U_actᶜ) S := fun S hS => by
      rw [← measure_inter_add_sdiff S hU_m]
      congr 1
      · have hS_eq : S ∩ U_act = ⋃ n ∈ Finset.range N, (S ∩ D.pieceEvent n) := by
          ext p; simp [U_act]
        rw [hS_eq, measure_biUnion_finset (fun i _ j _ hij =>
          (D.pieceEvent_disjoint hij).mono inter_subset_right inter_subset_right)
          (fun n _ => hS.inter (D.measurableSet_pieceEvent n))]
        refine Finset.sum_congr rfl fun n _ => (Measure.restrict_apply hS).symm
      · rw [Measure.restrict_apply hS, Set.sdiff_eq]
    have hsplit_map : (F.μ.map P) E =
        (∑ n ∈ Finset.range N, ((F.μ.restrict (D.pieceEvent n)).map P) E) + (F.μ.restrict U_actᶜ) E := by
      rw [Measure.map_apply hP_m hE, hsplit_F (P ⁻¹' E) (hP_m hE)]
      congr 1
      · refine Finset.sum_congr rfl fun n _ => (Measure.map_apply hP_m hE).symm
      · rw [Measure.restrict_apply (hP_m hE), Measure.restrict_apply hE]
        congr 1; ext p; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, U_act, mem_iUnion]
        constructor
        · rintro ⟨hpE, hnot⟩
          have hpP : P p = p := hP_outside p fun n hn hp => hnot ⟨n, hn, hp⟩
          exact ⟨by rwa [hpP] at hpE, hnot⟩
        · rintro ⟨hpE, hnot⟩
          have hpP : P p = p := hP_outside p fun n hn hp => hnot ⟨n, hn, hp⟩
          exact ⟨by rwa [hpP], hnot⟩
    -- On each piece `n < N`, compare `((F.μ.restrict (D.pieceEvent n)).map P) E` with `(F.μ.restrict (D.pieceEvent n)) E`
    have hpiece_tv : ∀ n ∈ Finset.range N,
        ((F.μ.restrict (D.pieceEvent n)).map P) E ≤
          (F.μ.restrict (D.pieceEvent n)) E + ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ ∧
        (F.μ.restrict (D.pieceEvent n)) E ≤
          ((F.μ.restrict (D.pieceEvent n)).map P) E + ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ := by
      intro n hn
      -- Express `((F.μ.restrict (D.pieceEvent n)).map P) E` via `μ_piece n` and `T_piece n`
      have hmap_n : ((F.μ.restrict (D.pieceEvent n)).map P) E =
          ((μ_piece n).map (T_piece n)) (D.codeOfPiece n ⁻¹' E) := by
        rw [D.F_restrict_pieceEvent n, Measure.map_apply hP_m hE,
          Measure.map_apply (D.measurable_codeOfPiece n) (hP_m hE),
          Measure.map_apply (hT_piece_m n) ((D.measurable_codeOfPiece n) hE)]
        -- Pointwise agreement on `suppSet n`
        have hsupp0 : (μ_piece n) (suppSet n)ᶜ = 0 := by
          rw [withDensity_apply _ (hsupp_m n).compl, ← lintegral_indicator (hsupp_m n).compl]
          refine (lintegral_eq_zero_iff ((D.measurable_pieceDensity n).indicator (hsupp_m n).compl)).mpr ?_
          refine Eventually.of_forall fun zu => ?_
          by_cases h : zu ∈ suppSet n
          · simp [h]
          · have h0 : D.pieceDensity n zu = 0 := by dsimp [pieceDensity, suppSet] at h ⊢; simp [h]
            simp [h, h0]
        have heq_set : (D.codeOfPiece n ⁻¹' (P ⁻¹' E)) ∩ suppSet n =
            (T_piece n ⁻¹' (D.codeOfPiece n ⁻¹' E)) ∩ suppSet n := by
          ext zu; simp only [mem_inter_iff, mem_preimage]
          refine and_congr_left fun hzu => ?_
          have hmem : D.codeOfPiece n zu ∈ D.pieceEvent n := D.mem_pieceEvent_of_supp_3b2b n hzu
          rw [hP_eq n hn _ hmem, D.pieceLift_codeOfPiece hzu.1]
        have hdrop : ∀ S : Set ((ℝ × ℝ) × ℝ), μ_piece n S = μ_piece n (S ∩ suppSet n) := fun S => by
          have := measure_inter_add_sdiff (μ := μ_piece n) S (hsupp_m n)
          have h0 : μ_piece n (S \ suppSet n) = 0 := measure_mono_null (by intro _ h; exact h.2) hsupp0
          rw [h0, add_zero] at this; exact this.symm
        rw [hdrop, heq_set, ← hdrop]
      have horig_n : (F.μ.restrict (D.pieceEvent n)) E = (μ_piece n) (D.codeOfPiece n ⁻¹' E) := by
        rw [D.F_restrict_pieceEvent n, Measure.map_apply (D.measurable_codeOfPiece n) hE]
      rw [hmap_n, horig_n]
      -- Split `μ_piece n` across the finitely many cells `k < K_fn n` + complement
      let F_E := D.codeOfPiece n ⁻¹' E
      have hFE_m : MeasurableSet F_E := (D.measurable_codeOfPiece n) hE
      let V_cells : Set ((ℝ × ℝ) × ℝ) := ⋃ k ∈ Finset.range (K_fn n), cell n k
      have hVc_m : MeasurableSet V_cells := Finset.measurableSet_biUnion _ fun k _ => hcell_m n k
      have hsplit_μ : ∀ S : Set ((ℝ × ℝ) × ℝ), MeasurableSet S →
          μ_piece n S = (∑ k ∈ Finset.range (K_fn n), ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)) S) +
            (μ_piece n).restrict V_cellsᶜ S := fun S hS => by
        rw [← measure_inter_add_sdiff S hVc_m]
        congr 1
        · have hS_eq : S ∩ V_cells = ⋃ k ∈ Finset.range (K_fn n), (S ∩ cell n k) := by
            ext zu; simp [V_cells]
          rw [hS_eq, measure_biUnion_finset (fun i _ j _ hij =>
            (hcell_disj n hij).mono inter_subset_right inter_subset_right)
            (fun k _ => hS.inter (hcell_m n k))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [withDensity_apply _ (hS.inter (hcell_m n k)), withDensity_apply _ hS,
            ← lintegral_indicator (hS.inter (hcell_m n k)), ← lintegral_indicator hS]
          refine lintegral_congr fun zu => ?_
          by_cases h1 : zu ∈ S <;> by_cases h2 : zu ∈ cell n k <;> simp [cellDens, h1, h2]
        · rw [Measure.restrict_apply hS, Set.sdiff_eq]
      have hsplit_T : ((μ_piece n).map (T_piece n)) F_E =
          (∑ k ∈ Finset.range (K_fn n),
            (((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)).map
              (cellTranslate (cell n k) ((δ * t) • (qPair k).1))) F_E) +
          (μ_piece n).restrict V_cellsᶜ F_E := by
        rw [Measure.map_apply (hT_piece_m n) hFE_m, hsplit_μ (T_piece n ⁻¹' F_E) ((hT_piece_m n) hFE_m)]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Measure.map_apply (measurable_cellTranslate (hcell_m n k) _) hFE_m,
            withDensity_apply _ ((hT_piece_m n) hFE_m),
            withDensity_apply _ ((measurable_cellTranslate (hcell_m n k) _) hFE_m),
            ← lintegral_indicator ((hT_piece_m n) hFE_m),
            ← lintegral_indicator ((measurable_cellTranslate (hcell_m n k) _) hFE_m)]
          refine lintegral_congr fun zu => ?_
          by_cases hzk : zu ∈ cell n k
          · have heqT := hT_piece_eq n k hk zu hzk
            by_cases hF : cellTranslate (cell n k) ((δ * t) • (qPair k).1) zu ∈ F_E <;>
              simp [cellDens, hzk, heqT, hF]
          · simp only [cellDens, indicator_of_notMem hzk, Set.indicator_apply, ite_self]
        · rw [Measure.restrict_apply ((hT_piece_m n) hFE_m), Measure.restrict_apply hFE_m]
          congr 1; ext zu; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, V_cells, mem_iUnion]
          constructor
          · rintro ⟨h1, hout⟩
            rw [hT_piece_outside n zu fun k hk hzk => hout ⟨k, hk, hzk⟩] at h1; exact ⟨h1, hout⟩
          · rintro ⟨h1, hout⟩
            rw [hT_piece_outside n zu fun k hk hzk => hout ⟨k, hk, hzk⟩]; exact ⟨h1, hout⟩
      rw [hsplit_T, hsplit_μ F_E hFE_m]
      have hcell_bd : ∀ k ∈ Finset.range (K_fn n),
          (((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)).map
            (cellTranslate (cell n k) ((δ * t) • (qPair k).1))) F_E ≤
            ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)) F_E + 2 * Δ_cell n k δ ∧
          ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)) F_E ≤
            (((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)).map
              (cellTranslate (cell n k) ((δ * t) • (qPair k).1))) F_E + 2 * Δ_cell n k δ := fun k _ =>
        (cellTranslate_tv_le (hcell_m n k) ((δ * t) • (qPair k).1)
          (hcellDens_m n k) (hcellDens_fin n k) (fun zu hnot => by simp [cellDens, hnot])).2 F_E hFE_m
      constructor
      · have hs : ∑ k ∈ Finset.range (K_fn n),
            (((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)).map
              (cellTranslate (cell n k) ((δ * t) • (qPair k).1))) F_E ≤
            ∑ k ∈ Finset.range (K_fn n),
              (((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)) F_E + 2 * Δ_cell n k δ) :=
          Finset.sum_le_sum fun k hk => (hcell_bd k hk).1
        rw [Finset.sum_add_distrib] at hs
        calc _ ≤ ((∑ k ∈ Finset.range (K_fn n), ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)) F_E) +
              ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ) + (μ_piece n).restrict V_cellsᶜ F_E :=
              add_le_add hs le_rfl
          _ = _ := by abel
      · have hs : ∑ k ∈ Finset.range (K_fn n),
            ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)) F_E ≤
            ∑ k ∈ Finset.range (K_fn n),
              ((((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)).map
                (cellTranslate (cell n k) ((δ * t) • (qPair k).1))) F_E + 2 * Δ_cell n k δ) :=
          Finset.sum_le_sum fun k hk => (hcell_bd k hk).2
        rw [Finset.sum_add_distrib] at hs
        calc _ ≤ ((∑ k ∈ Finset.range (K_fn n),
              (((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k)).map
                (cellTranslate (cell n k) ((δ * t) • (qPair k).1))) F_E) +
              ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ) + (μ_piece n).restrict V_cellsᶜ F_E :=
              add_le_add hs le_rfl
          _ = _ := by abel
    have hsum_Δ : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ ≤ ENNReal.ofReal η := by
      calc ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ
          ≤ ∑ n ∈ Finset.range N, ∑ _k ∈ Finset.range (K_fn n), ENNReal.ofReal (η / (4 * (M_tot : ℝ))) :=
            Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun k hk => (hδ_good n hn k hk).1
        _ = ((∑ n ∈ Finset.range N, K_fn n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (η / (4 * (M_tot : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ (M_tot : ℝ≥0∞) * ENNReal.ofReal (η / (4 * (M_tot : ℝ))) := by
            gcongr; exact Nat.le_succ _
        _ = ENNReal.ofReal ((M_tot : ℝ) * (η / (4 * (M_tot : ℝ)))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal η := by
            apply ENNReal.ofReal_le_ofReal
            have : (M_tot : ℝ) * (η / (4 * (M_tot : ℝ))) = η / 4 := by field_simp [hMtot_pos.ne']
            linarith
    rw [hsplit_map, hsplit_F E hE]
    constructor
    · have hs := Finset.sum_le_sum fun n hn => (hpiece_tv n hn).1
      rw [Finset.sum_add_distrib] at hs
      calc _ ≤ ((∑ n ∈ Finset.range N, (F.μ.restrict (D.pieceEvent n)) E) +
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ) + (F.μ.restrict U_actᶜ) E :=
            add_le_add hs le_rfl
        _ = ((∑ n ∈ Finset.range N, (F.μ.restrict (D.pieceEvent n)) E) + (F.μ.restrict U_actᶜ) E) +
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ := by abel
        _ ≤ _ := add_le_add le_rfl hsum_Δ
    · have hs := Finset.sum_le_sum fun n hn => (hpiece_tv n hn).2
      rw [Finset.sum_add_distrib] at hs
      calc _ ≤ ((∑ n ∈ Finset.range N, ((F.μ.restrict (D.pieceEvent n)).map P) E) +
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ) + (F.μ.restrict U_actᶜ) E :=
            add_le_add hs le_rfl
        _ = ((∑ n ∈ Finset.range N, ((F.μ.restrict (D.pieceEvent n)).map P) E) + (F.μ.restrict U_actᶜ) E) +
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (K_fn n), 2 * Δ_cell n k δ := by abel
        _ ≤ _ := add_le_add le_rfl hsum_Δ
  -- Step 8: Define `Ω_good` and verify `F.μ Ω_goodᶜ ≤ ENNReal.ofReal η` and simultaneous Eq. (7)
  let GoodCell : ℕ → ℕ → Set ((ℝ × ℝ) × ℝ) := fun n k =>
    cell n k ∩
    ((fun zu : (ℝ × ℝ) × ℝ => (zu.1 + (δ * t) • (qPair k).1, zu.2)) ⁻¹' cell n k) ∩
    (BadDiffAt n k δ)ᶜ ∩ (N_zu n)ᶜ
  have hGC_m : ∀ n k, MeasurableSet (GoodCell n k) := fun n k =>
    (((hcell_m n k).inter (((measurable_fst.add measurable_const).prodMk measurable_snd) (hcell_m n k))).inter
      (hBadDiff_m n k δ).compl).inter (hNzu_m n).compl
  let Ω_good : Set (CrossingCode × CrossingCode) :=
    ⋃ n ∈ Finset.range N, (D.pieceEvent n ∩ D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k))
  have hΩ_m : MeasurableSet Ω_good :=
    Finset.measurableSet_biUnion _ fun n _ =>
      (D.measurableSet_pieceEvent n).inter
        ((D.measurable_pieceLift n) (Finset.measurableSet_biUnion _ fun k _ => hGC_m n k))
  -- Complement probability bound: `F.μ Ω_goodᶜ ≤ ENNReal.ofReal η`
  have hΩ_compl : F.μ Ω_goodᶜ ≤ ENNReal.ofReal η := by
    let U_act : Set (CrossingCode × CrossingCode) := ⋃ n ∈ Finset.range N, D.pieceEvent n
    have hU_m : MeasurableSet U_act := Finset.measurableSet_biUnion _ fun n _ => D.measurableSet_pieceEvent n
    have hU_compl : F.μ U_actᶜ ≤ ENNReal.ofReal (η / 4) := by
      have hU_eq : F.μ U_act = ∑ n ∈ Finset.range N, ∫⁻ zu, D.pieceDensity n zu ∂volume := by
        rw [measure_biUnion_finset (fun i _ j _ hij => D.pieceEvent_disjoint hij)
          (fun n _ => D.measurableSet_pieceEvent n)]
        refine Finset.sum_congr rfl fun n _ => ?_
        have h := congrArg (fun m => m univ) (D.F_restrict_pieceEvent n)
        simpa only [Measure.restrict_apply_univ,
          Measure.map_apply (D.measurable_codeOfPiece n) MeasurableSet.univ,
          preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
      rw [measure_compl hU_m (measure_ne_top _ _), F.isProb.measure_univ, hU_eq]
      have hle : (1 : ℝ≥0∞) - ENNReal.ofReal (η / 4) ≤ ∑ n ∈ Finset.range N, ∫⁻ zu, D.pieceDensity n zu ∂volume := hN_ge.le
      exact tsub_le_iff_left.mpr (by
        have := tsub_add_cancel_of_le (show ENNReal.ofReal (η / 4) ≤ 1 by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
        calc (1 : ℝ≥0∞) = (1 - ENNReal.ofReal (η / 4)) + ENNReal.ofReal (η / 4) := this.symm
          _ ≤ (∑ n ∈ Finset.range N, ∫⁻ zu, D.pieceDensity n zu ∂volume) + ENNReal.ofReal (η / 4) :=
              add_le_add hle le_rfl)
    have hsub_compl : Ω_goodᶜ ⊆ U_actᶜ ∪
        ⋃ n ∈ Finset.range N, (D.pieceEvent n ∩ (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ)) := by
      intro p hp
      by_cases hU : p ∈ U_act
      · right
        obtain ⟨n, hn, hpn⟩ := mem_iUnion₂.mp hU
        refine mem_iUnion₂.mpr ⟨n, hn, hpn, ?_⟩
        intro hmem; exact hp (mem_iUnion₂.mpr ⟨n, hn, hpn, hmem⟩)
      · left; exact hU
    have hpiece_bad : ∀ n ∈ Finset.range N,
        F.μ (D.pieceEvent n ∩ (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ)) ≤
          ENNReal.ofReal (η / (4 * ((N : ℝ) + 1))) +
          ∑ k ∈ Finset.range (K_fn n), (Δ_cell n k δ + μ_piece n (BadDiffAt n k δ)) := by
      intro n hn
      have hEq : F.μ (D.pieceEvent n ∩ (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ)) =
          μ_piece n (D.codeOfPiece n ⁻¹' (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ)) := by
        have h := congrArg (fun m => m (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ))
          (D.F_restrict_pieceEvent n)
        rw [Measure.restrict_apply ((D.measurable_pieceLift n)
          (Finset.measurableSet_biUnion _ fun k _ => hGC_m n k).compl),
          Measure.map_apply (D.measurable_codeOfPiece n) ((D.measurable_pieceLift n)
          (Finset.measurableSet_biUnion _ fun k _ => hGC_m n k).compl)] at h
        rwa [inter_comm]
      rw [hEq]
      have hbad_sub : D.codeOfPiece n ⁻¹' (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ) ∩ suppSet n ⊆
          (⋃ k ∈ Finset.range (K_fn n), cell n k)ᶜ ∪ N_zu n ∪
            ⋃ k ∈ Finset.range (K_fn n),
              ({ zu | zu ∈ cell n k ∧ (zu.1 + (δ * t) • (qPair k).1, zu.2) ∉ cell n k } ∪ BadDiffAt n k δ) := by
        rintro zu ⟨hnot, hzu⟩
        rw [mem_preimage, mem_preimage, D.pieceLift_codeOfPiece hzu.1] at hnot
        by_cases hVc : zu ∈ ⋃ k ∈ Finset.range (K_fn n), cell n k
        · by_cases hN : zu ∈ N_zu n
          · left; right; exact hN
          · right
            obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hVc
            refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
            by_cases hsh : (zu.1 + (δ * t) • (qPair k).1, zu.2) ∈ cell n k
            · right
              by_contra hnb
              exact hnot (mem_iUnion₂.mpr ⟨k, hk, ⟨⟨⟨hzk, hsh⟩, hnb⟩, hN⟩⟩)
            · left; exact ⟨hzk, hsh⟩
        · left; left; exact hVc
      have hsupp0 : μ_piece n (suppSet n)ᶜ = 0 := by
        rw [withDensity_apply _ (hsupp_m n).compl, ← lintegral_indicator (hsupp_m n).compl]
        refine (lintegral_eq_zero_iff ((D.measurable_pieceDensity n).indicator (hsupp_m n).compl)).mpr ?_
        refine Eventually.of_forall fun zu => ?_
        by_cases h : zu ∈ suppSet n
        · simp [h]
        · have h0 : D.pieceDensity n zu = 0 := by dsimp [pieceDensity, suppSet] at h ⊢; simp [h]
          simp [h, h0]
      have hdrop : μ_piece n (D.codeOfPiece n ⁻¹' (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ)) =
          μ_piece n (D.codeOfPiece n ⁻¹' (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ) ∩ suppSet n) := by
        have := measure_inter_add_sdiff (μ := μ_piece n)
          (D.codeOfPiece n ⁻¹' (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ)) (hsupp_m n)
        have h0 : μ_piece n ((D.codeOfPiece n ⁻¹' (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ)) \ suppSet n) = 0 :=
          measure_mono_null (by intro _ h; exact h.2) hsupp0
        rw [h0, add_zero] at this; exact this.symm
      rw [hdrop]
      refine (measure_mono hbad_sub).trans ?_
      refine (measure_union_le _ _).trans ?_
      have h1 : μ_piece n ((⋃ k ∈ Finset.range (K_fn n), cell n k)ᶜ ∪ N_zu n) ≤
          ENNReal.ofReal (η / (4 * ((N : ℝ) + 1))) := by
        refine (measure_union_le _ _).trans ?_
        rw [hNzu_0 n, add_zero]; exact hK_fn n
      have h2 : μ_piece n (⋃ k ∈ Finset.range (K_fn n),
            ({ zu | zu ∈ cell n k ∧ (zu.1 + (δ * t) • (qPair k).1, zu.2) ∉ cell n k } ∪ BadDiffAt n k δ)) ≤
          ∑ k ∈ Finset.range (K_fn n), (Δ_cell n k δ + μ_piece n (BadDiffAt n k δ)) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        have hfail := (cellTranslate_tv_le (hcell_m n k) ((δ * t) • (qPair k).1)
          (hcellDens_m n k) (hcellDens_fin n k) (fun zu hnot => by simp [cellDens, hnot])).1
        have hfail_m : MeasurableSet { zu : (ℝ × ℝ) × ℝ | zu ∈ cell n k ∧ (zu.1 + (δ * t) • (qPair k).1, zu.2) ∉ cell n k } :=
          (hcell_m n k).inter (((measurable_fst.add measurable_const).prodMk measurable_snd) (hcell_m n k)).compl
        have heq_f : μ_piece n { zu | zu ∈ cell n k ∧ (zu.1 + (δ * t) • (qPair k).1, zu.2) ∉ cell n k } =
            ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (cellDens n k))
              { zu | zu ∈ cell n k ∧ (zu.1 + (δ * t) • (qPair k).1, zu.2) ∉ cell n k } := by
          rw [withDensity_apply _ hfail_m, withDensity_apply _ hfail_m,
            ← lintegral_indicator hfail_m, ← lintegral_indicator hfail_m]
          refine lintegral_congr fun zu => ?_
          by_cases h : zu ∈ cell n k ∧ (zu.1 + (δ * t) • (qPair k).1, zu.2) ∉ cell n k
          · simp [cellDens, h]
          · simp [h]
        rw [heq_f]; exact hfail
      exact add_le_add h1 h2
    refine (measure_mono hsub_compl).trans ((measure_union_le _ _).trans ?_)
    have hsum_bad : F.μ (⋃ n ∈ Finset.range N,
        (D.pieceEvent n ∩ (D.pieceLift n ⁻¹' (⋃ k ∈ Finset.range (K_fn n), GoodCell n k)ᶜ))) ≤
        ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hpiece_bad).trans ?_)
      rw [Finset.sum_add_distrib]
      have hs1 : ∑ _n ∈ Finset.range N, ENNReal.ofReal (η / (4 * ((N : ℝ) + 1))) ≤ ENNReal.ofReal (η / 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        apply ENNReal.ofReal_le_ofReal
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hs2 : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (K_fn n), (Δ_cell n k δ + μ_piece n (BadDiffAt n k δ)) ≤
          ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
        have h1 : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (K_fn n), (Δ_cell n k δ + μ_piece n (BadDiffAt n k δ)) ≤
            ∑ n ∈ Finset.range N, ∑ _k ∈ Finset.range (K_fn n),
              (ENNReal.ofReal (η / (4 * (M_tot : ℝ))) + ENNReal.ofReal (η / (4 * (M_tot : ℝ)))) :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun k hk =>
            add_le_add ((le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (hδ_good n hn k hk).1)
              (hδ_good n hn k hk).2
        refine h1.trans ?_
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul]
        have hbd : (∑ n ∈ Finset.range N, (K_fn n : ℝ≥0∞)) * ENNReal.ofReal (η / (4 * (M_tot : ℝ))) ≤
            ENNReal.ofReal (η / 4) := by
          rw [← Nat.cast_sum]
          calc _ ≤ (M_tot : ℝ≥0∞) * ENNReal.ofReal (η / (4 * (M_tot : ℝ))) := by gcongr; exact Nat.le_succ _
            _ = ENNReal.ofReal ((M_tot : ℝ) * (η / (4 * (M_tot : ℝ)))) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ = ENNReal.ofReal (η / 4) := by congr 1; field_simp [hMtot_pos.ne']
        exact add_le_add hbd hbd
      calc _ ≤ ENNReal.ofReal (η / 4) + (ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4)) := add_le_add hs1 hs2
        _ = _ := by rw [add_assoc]
    calc F.μ U_actᶜ + F.μ (⋃ n ∈ Finset.range N, _)
        ≤ ENNReal.ofReal (η / 4) + (ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4)) :=
          add_le_add hU_compl hsum_bad
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Step 9: Pointwise verification of simultaneous Eq. (7) on `Ω_good`
  refine ⟨P, Ω_good, hP_m, hΩ_m, hTV, hΩ_compl, fun p hp => ?_⟩
  obtain ⟨n, hn, hp_ev, hp_gc⟩ := mem_iUnion₂.mp hp
  obtain ⟨k, hk, ⟨⟨⟨hzu_c, hzu'_c⟩, hzu_ndiff⟩, hzu_nN⟩⟩ := mem_iUnion₂.mp hp_gc
  set zu := D.pieceLift n p
  set v_k := (qPair k).1
  set w_k := (qPair k).2
  set zu' : (ℝ × ℝ) × ℝ := (zu.1 + (δ * t) • v_k, zu.2)
  have hp_eq : D.codeOfPiece n zu = p := D.codeOfPiece_pieceLift hp_ev
  have hp'_eq : P p = D.codeOfPiece n zu' := by
    rw [hP_eq n hn p hp_ev, hT_piece_eq n k hk zu hzu_c]
    have hct : cellTranslate (cell n k) ((δ * t) • v_k) zu = zu' := by
      have hzu'_mem : (zu.1 + (δ * t) • v_k, zu.2) ∈ cell n k := hzu'_c
      dsimp only [cellTranslate, zu']; simp only [hzu_c, hzu'_mem, and_self, ↓reduceIte]
    exact congrArg (D.codeOfPiece n) hct
  -- Extract graph elements `x, x' ∈ (D.P n).K` for `zu, zu'`
  have hzB : zu.1 ∈ D.pieceBaseSet n := hzu_c.1.1.1
  have hz'B : zu'.1 ∈ D.pieceBaseSet n := hzu'_c.1.1.1
  rcases hzB.1 with ⟨x, hxK, hzx⟩
  rcases hz'B.1 with ⟨x', hx'K, hzx'⟩
  have hm := (D.P n).mem_spec x hxK
  have hm' := (D.P n).mem_spec x' hx'K
  have hq_x : D.chartMap n zu.1 = x.1 := by
    refine Prod.ext (Prod.ext hm.1.symm ?_) hm.2.1.symm; rw [← hzx]; exact hm.2.2.2.2.1
  have hq_x' : D.chartMap n zu'.1 = x'.1 := by
    refine Prod.ext (Prod.ext hm'.1.symm ?_) hm'.2.1.symm; rw [← hzx']; exact hm'.2.2.2.2.1
  have hΘ_x : D.Θ n (D.chartMap n zu.1) = x.2 := by rw [hq_x]; exact D.Θ_eq n x hxK
  have hΘ_x' : D.Θ n (D.chartMap n zu'.1) = x'.2 := by rw [hq_x']; exact D.Θ_eq n x' hx'K
  have hxG : x ∈ D.G n := ⟨by rw [← hq_x]; exact hzB.2.1, (D.Θ_eq n x hxK).symm⟩
  have hxN : x ∉ N_x n := fun h => hzu_nN ⟨hzB, by rw [hΘ_x, hq_x]; exact h⟩
  have hgood_x := hNx_good n x hxG hxN
  -- Check `P p ∈ D.pieceEvent n` and target regularity
  have hp'_ev : P p ∈ D.pieceEvent n := by rw [hp'_eq]; exact D.mem_pieceEvent_of_supp_3b2b n hzu'_c.1.1
  have hreg2_x : IsRegCode γ x.2 := D.isRegCode_of_mem_P_K_3b2b hxK
  have hreg2_x' : IsRegCode γ x'.2 := D.isRegCode_of_mem_P_K_3b2b hx'K
  refine ⟨n, zu.2, zu.1, zu'.1, (D.P n).z₂ x, (D.P n).z₂ x', x.2, x'.2, ?_⟩
  dsimp only
  -- Verify all 4 Eq. (7) inequalities!
  have hE1_p : p.1.2.2.2.2.2.1 = D.E1Act n zu := by rw [← hp_eq]; exact D.codeOfPiece_E1_eq n zu
  have hE1_p' : (P p).1.2.2.2.2.2.1 = D.E1Act n zu' := by rw [hp'_eq]; exact D.codeOfPiece_E1_eq n zu'
  have hE2_x : (codeHeightShift zu.2 x.2).2.2.2.2.2.1 = D.E2Act n zu := by
    dsimp [codeHeightShift, E2Act]; rw [hΘ_x]
  have hE2_x' : (codeHeightShift zu.2 x'.2).2.2.2.2.2.1 = D.E2Act n zu' := by
    dsimp [codeHeightShift, E2Act, zu']; rw [hΘ_x']
  have hball1 : norm2 (D.E1Act n zu - v_k) < r_n n := hzu_c.1.2.1
  have hball1' : norm2 (D.E1Act n zu' - v_k) < r_n n := hzu'_c.1.2.1
  have hball2 : norm2 (D.E2Act n zu - w_k) < r_n n := hzu_c.1.2.2
  have hball2' : norm2 (D.E2Act n zu' - w_k) < r_n n := hzu'_c.1.2.2
  have hC_nn := D.hClip_nn n
  have hrn_le_half : r_n n ≤ η / 2 := by
    dsimp [r_n]
    have hden : (2 : ℝ) ≤ 8 * (|t| + 1) * (2 * D.C_lip n + 2) := by nlinarith [abs_nonneg t]
    exact div_le_div_of_nonneg_left hη_pos.le (by norm_num) hden
  have h_eq7_z1 : norm2 (zu'.1 - zu.1 - (δ * t) • p.1.2.2.2.2.2.1) ≤ η * δ := by
    rw [hE1_p, show zu'.1 - zu.1 - (δ * t) • D.E1Act n zu = (δ * t) • (v_k - D.E1Act n zu) by
      dsimp [zu']; rw [add_sub_cancel_left, smul_sub]]
    rw [norm2_smul_3b2b, abs_mul, abs_of_pos hδ_pos, norm2_sub_comm_3b2b]
    have h1 : |t| * r_n n ≤ η := by
      dsimp [r_n]
      have hden_pos : 0 < 8 * (|t| + 1) * (2 * D.C_lip n + 2) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      have h16 : |t| ≤ 8 * (|t| + 1) * (2 * D.C_lip n + 2) := by nlinarith only [abs_nonneg t, hC_nn]
      nlinarith only [h16, hη_pos]
    calc δ * |t| * norm2 (D.E1Act n zu - v_k) ≤ δ * |t| * r_n n :=
          mul_le_mul_of_nonneg_left hball1.le (by positivity)
      _ = (|t| * r_n n) * δ := by ring
      _ ≤ η * δ := mul_le_mul_of_nonneg_right h1 hδ_pos.le
  have h_eq7_E1 : norm2 ((P p).1.2.2.2.2.2.1 - p.1.2.2.2.2.2.1) ≤ η := by
    rw [hE1_p', hE1_p, show D.E1Act n zu' - D.E1Act n zu = (D.E1Act n zu' - v_k) - (D.E1Act n zu - v_k) by abel]
    linarith [norm2_sub_le_3b2b (D.E1Act n zu' - v_k) (D.E1Act n zu - v_k)]
  have h_eq7_E2 : norm2 ((codeHeightShift zu.2 x'.2).2.2.2.2.2.1 - (codeHeightShift zu.2 x.2).2.2.2.2.2.1) ≤ η := by
    rw [hE2_x', hE2_x, show D.E2Act n zu' - D.E2Act n zu = (D.E2Act n zu' - w_k) - (D.E2Act n zu - w_k) by abel]
    linarith [norm2_sub_le_3b2b (D.E2Act n zu' - w_k) (D.E2Act n zu - w_k)]
  have h_eq7_z2 : norm2 ((D.P n).z₂ x' - (D.P n).z₂ x - (δ * t) • (codeHeightShift zu.2 x.2).2.2.2.2.2.1) ≤ η * δ := by
    have hz2_eq : (D.P n).z₂ x = D.liftPosExt n zu.1 := by rw [← hzx, D.liftPosExt_eq n hxK]
    have hz2'_eq : (D.P n).z₂ x' = D.liftPosExt n zu'.1 := by rw [← hzx', D.liftPosExt_eq n hx'K]
    have hL_E1 : matApp (D.L_mat x) (D.E1Act n zu) = D.E2Act n zu := by
      dsimp only [E1Act, E2Act]
      rw [hΘ_x, hq_x]
      have hsm : matApp (D.L_mat x) (Real.exp (-zu.2) • normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) =
          Real.exp (-zu.2) • matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) := by
        ext <;> (simp [matApp, smul_eq_mul]; ring)
      rw [hsm, hgood_x.2]
    have hdiff_bd : norm2 (D.liftPosExt n zu'.1 - D.liftPosExt n zu.1 -
        (δ * t) • matApp (D.L_mat x) v_k) ≤ (η / 2) * δ := by
      have hnot : ¬ (η / 2) * δ < norm2 (D.liftPosExt n zu'.1 - D.liftPosExt n zu.1 -
          (δ * t) • matApp (D.L_mat (D.chartMap n zu.1, D.Θ n (D.chartMap n zu.1))) v_k) :=
        fun hlt => hzu_ndiff ⟨hzu_c, hlt⟩
      rw [hΘ_x, hq_x] at hnot
      exact le_of_not_gt hnot
    have hlip_bd : norm2 ((δ * t) • matApp (D.L_mat x) v_k - (δ * t) • D.E2Act n zu) ≤ (η / 2) * δ := by
      have heq : (δ * t) • matApp (D.L_mat x) v_k - (δ * t) • D.E2Act n zu =
          (δ * t) • matApp (D.L_mat x) (v_k - D.E1Act n zu) := by
        rw [← hL_E1, ← smul_sub]; congr 1
        ext <;> (simp [matApp]; ring)
      rw [heq, norm2_smul_3b2b, abs_mul, abs_of_pos hδ_pos]
      have hfd_zu : HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat x)) zu.1 := by
        rw [← hzx]; exact hgood_x.1
      have hop := norm2_matApp_le_of_hasFDerivAt_lip (D.lipschitzWith_liftPosExt n) hfd_zu (v_k - D.E1Act n zu)
      rw [norm2_sub_comm_3b2b] at hop
      have hcoeff : |t| * (2 * ((D.liftPosLipConst n : ℝ) * r_n n)) ≤ η / 2 := by
        change |t| * (2 * ((2 * D.C_lip n) * r_n n)) ≤ η / 2
        dsimp [r_n]
        have hden_pos : 0 < 8 * (|t| + 1) * (2 * D.C_lip n + 2) := by positivity
        have hmul_eq : |t| * (2 * (2 * D.C_lip n * (η / (8 * (|t| + 1) * (2 * D.C_lip n + 2))))) =
            (|t| * (4 * D.C_lip n) * η) / (8 * (|t| + 1) * (2 * D.C_lip n + 2)) := by ring
        rw [hmul_eq, div_le_div_iff₀ hden_pos (by norm_num)]
        have hbd : |t| * (4 * D.C_lip n) * 2 ≤ 8 * (|t| + 1) * (2 * D.C_lip n + 2) := by
          nlinarith only [abs_nonneg t, hC_nn]
        nlinarith only [hbd, hη_pos]
      calc δ * |t| * norm2 (matApp (D.L_mat x) (v_k - D.E1Act n zu))
          ≤ δ * |t| * (2 * (D.liftPosLipConst n : ℝ) * norm2 (D.E1Act n zu - v_k)) :=
            mul_le_mul_of_nonneg_left hop (by positivity)
        _ ≤ δ * |t| * (2 * (D.liftPosLipConst n : ℝ) * r_n n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hball1.le (by positivity)) (by positivity)
        _ = (|t| * (2 * ((D.liftPosLipConst n : ℝ) * r_n n))) * δ := by ring
        _ ≤ (η / 2) * δ := mul_le_mul_of_nonneg_right hcoeff hδ_pos.le
    rw [hz2_eq, hz2'_eq, hE2_x]
    have htri : D.liftPosExt n zu'.1 - D.liftPosExt n zu.1 - (δ * t) • D.E2Act n zu =
        (D.liftPosExt n zu'.1 - D.liftPosExt n zu.1 - (δ * t) • matApp (D.L_mat x) v_k) +
        ((δ * t) • matApp (D.L_mat x) v_k - (δ * t) • D.E2Act n zu) := by abel
    rw [htri]
    linarith [norm2_add_le_3b2b
      (D.liftPosExt n zu'.1 - D.liftPosExt n zu.1 - (δ * t) • matApp (D.L_mat x) v_k)
      ((δ * t) • matApp (D.L_mat x) v_k - (δ * t) • D.E2Act n zu)]
  refine ⟨hp_ev, hp'_ev, rfl, hΘ_x.symm,
    by rw [← hp_eq]; rfl, by rw [hp'_eq]; rfl,
    by rw [← hp_eq]; rfl, by rw [hp'_eq]; rfl,
    hm.2.2.2.1, hm'.2.2.2.1,
    hm.2.2.2.2.2.1, hm'.2.2.2.2.2.1,
    hm.2.2.1, hm'.2.2.1,
    hreg2_x, hreg2_x',
    by rw [← hΘ_x]; exact hzB.2.2, by rw [← hΘ_x']; exact hz'B.2.2,
    by rw [← hp_eq]; dsimp [codeOfPiece]; rw [hΘ_x],
    by rw [hp'_eq]; dsimp [codeOfPiece, zu']; rw [hΘ_x'],
    h_eq7_z1, h_eq7_E1, h_eq7_z2, h_eq7_E2⟩

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
