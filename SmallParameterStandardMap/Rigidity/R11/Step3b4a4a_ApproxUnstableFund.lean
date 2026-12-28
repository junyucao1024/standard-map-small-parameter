/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Step3b2b_PerturbedLawEq7
public import SmallParameterStandardMap.Rigidity.R11.Step3b4a3_UnstableBinsAndFundDom

@[expose] public section

/-!
# R11 Stage 3b4a4a: Bounded-Window Unstable Approximant & Single-Side Bin Coupling

This module prepares the deterministic and measurability infrastructure for `R_t`-invariance:
* Fixed measurable target active crossing code `GraphDecomp.side2Act` (independent of `δ, r, η`).
* Monotone pair exhaustions `GraphDecomp.InitPair`, `UnstPair`, and boundary `MarginSet`.
* Bounded-window approximant `lastBelowOne` / `approxUnstableFund` and its measurability.
* Compact uniform continuity `exists_codeShift_pe_uc_radius` of `codeShift` on `CrossingCodePE`.
* Single-side combined coupling `single_side_approx_of_bins`, uniting
  `date_ge_and_delta_le_of_initBin`, `single_side_unstable_endpoint`,
  `date_diff_bounded_of_unstableBin`, and `lastBelowOne = k_act`.
-/

noncomputable section

open scoped ENNReal Topology Classical
open MeasureTheory Set Filter

namespace SmallParameterStandardMap.Rigidity.R11

/-! ### 1. Local Elementary Helpers -/

lemma abs_norm2_sub_le_two_dist_3b4a4 (v w : ℝ × ℝ) :
    |norm2 v - norm2 w| ≤ 2 * dist v w := by
  have hnn : ∀ u : ℝ × ℝ, 0 ≤ norm2 u := fun _ => Real.sqrt_nonneg _
  have h1 : norm2 (v - w) ≤ 2 * dist v w := by
    have hd : dist v w = max |v.1 - w.1| |v.2 - w.2| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hx : |v.1 - w.1| ≤ dist v w := hd ▸ le_max_left _ _
    have hy : |v.2 - w.2| ≤ dist v w := hd ▸ le_max_right _ _
    have hsq : normSq2 (v - w) ≤ (2 * dist v w) ^ 2 := by
      dsimp only [normSq2, Prod.fst_sub, Prod.snd_sub]
      have hx2 : (v.1 - w.1) ^ 2 ≤ (dist v w) ^ 2 := by
        rw [← sq_abs (v.1 - w.1)]
        exact sq_le_sq' (by linarith [abs_nonneg (v.1 - w.1), dist_nonneg (x := v) (y := w)]) hx
      have hy2 : (v.2 - w.2) ^ 2 ≤ (dist v w) ^ 2 := by
        rw [← sq_abs (v.2 - w.2)]
        exact sq_le_sq' (by linarith [abs_nonneg (v.2 - w.2), dist_nonneg (x := v) (y := w)]) hy
      nlinarith [sq_nonneg (dist v w)]
    calc norm2 (v - w) = Real.sqrt (normSq2 (v - w)) := rfl
      _ ≤ Real.sqrt ((2 * dist v w) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * dist v w := Real.sqrt_sq (by positivity)
  have htri : ∀ a b : ℝ × ℝ, norm2 a ≤ norm2 (a - b) + norm2 b := fun a b => by
    have ha : a = (a - b) + b := by ext <;> simp
    have hadd : norm2 ((a - b) + b) ≤ norm2 (a - b) + norm2 b := by
      have hsq : normSq2 ((a - b) + b) ≤ (norm2 (a - b) + norm2 b) ^ 2 := by
        have hcs : ((a - b).1 * b.1 + (a - b).2 * b.2) ^ 2 ≤ normSq2 (a - b) * normSq2 b := by
          dsimp only [normSq2]; nlinarith [sq_nonneg ((a - b).1 * b.2 - (a - b).2 * b.1)]
        have hdot : (a - b).1 * b.1 + (a - b).2 * b.2 ≤ norm2 (a - b) * norm2 b := by
          have hmul : norm2 (a - b) * norm2 b = Real.sqrt (normSq2 (a - b) * normSq2 b) :=
            (Real.sqrt_mul (by dsimp [normSq2]; positivity) _).symm
          rw [hmul]; exact Real.le_sqrt_of_sq_le hcs
        have hs1 : norm2 (a - b) ^ 2 = normSq2 (a - b) := Real.sq_sqrt (by dsimp [normSq2]; positivity)
        have hs2 : norm2 b ^ 2 = normSq2 b := Real.sq_sqrt (by dsimp [normSq2]; positivity)
        have hexp : normSq2 ((a - b) + b) = normSq2 (a - b) + normSq2 b + 2 * ((a - b).1 * b.1 + (a - b).2 * b.2) := by
          dsimp only [normSq2, Prod.fst_add, Prod.snd_add]; ring
        nlinarith
      calc norm2 ((a - b) + b) = Real.sqrt (normSq2 ((a - b) + b)) := rfl
        _ ≤ Real.sqrt ((norm2 (a - b) + norm2 b) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = norm2 (a - b) + norm2 b := Real.sqrt_sq (by linarith [hnn (a - b), hnn b])
    simpa only [← ha] using hadd
  have hsym : norm2 (w - v) = norm2 (v - w) := by
    dsimp only [norm2, normSq2, Prod.fst_sub, Prod.snd_sub]; congr 1; ring
  rw [abs_le]; constructor <;> linarith [htri v w, htri w v]

lemma expBin_mono_3b4a4 {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) : expBin k₁ ≤ expBin k₂ := by
  dsimp only [expBin]
  have hb : (1 : ℝ) ≤ binBase := by dsimp [binBase]; norm_num
  exact zpow_le_zpow_right₀ hb h

lemma isRegCode_codeHeightShift_3b4a4 {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hreg : IsRegCode γ c) (u : ℝ) :
    IsRegCode γ (codeHeightShift u c) ∧
    labelCodeOf (codeHeightShift u c) = (L.schedule.isAlternating, L.scale, L.multiplier) := by
  obtain ⟨X, χ, hXL, hX_enc, hX_reg⟩ := crossing_of_isRegCode_label_2b L hlbl hreg
  subst hXL
  rw [← hX_enc, codeHeightShift_encode]
  exact ⟨isRegCode_of_regular (X.heightShift u) (isScheduleRegular_heightShift hX_reg u), rfl⟩

lemma codeShift_codeHeightShift_comm_3b4a4 {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hreg : IsRegCode γ c) (r : ℝ) (k : ℤ) :
    codeHeightShift r (codeShift γ k c) = codeShift γ k (codeHeightShift r c) := by
  obtain ⟨X, _, hXL, hX_enc, _⟩ := crossing_of_isRegCode_label_2b L hlbl hreg
  subst hXL
  rw [← hX_enc, codeShift_encode, codeHeightShift_encode, codeHeightShift_encode, codeShift_encode]
  have hsmul : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (v : ℝ × ℝ),
      matApp M (s • v) = s • matApp M v := fun M s v => by
    ext <;> (simp [matApp, smul_eq_mul]; ring)
  have hcomm : ∀ (W : LabeledCrossing γ), (W.stepFwd).heightShift r = (W.heightShift r).stepFwd := fun W => by
    cases W; dsimp [LabeledCrossing.stepFwd, LabeledCrossing.heightShift]
    congr 1 <;> exact (hsmul _ _ _).symm
  have hcommB : ∀ (W : LabeledCrossing γ), (W.stepBwd).heightShift r = (W.heightShift r).stepBwd := fun W => by
    cases W; dsimp [LabeledCrossing.stepBwd, LabeledCrossing.heightShift]
    congr 1 <;> exact (hsmul _ _ _).symm
  have hf : ∀ m : ℕ, (LabeledCrossing.stepFwd^[m] X).heightShift r = LabeledCrossing.stepFwd^[m] (X.heightShift r) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
  have hb : ∀ m : ℕ, (LabeledCrossing.stepBwd^[m] X).heightShift r = LabeledCrossing.stepBwd^[m] (X.heightShift r) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcommB, ih]
  cases k with
  | ofNat m => exact congrArg LabeledCrossing.encode (hf m)
  | negSucc m => exact congrArg LabeledCrossing.encode (hb (m + 1))

lemma codeToFund_codeHeightShift_codeToFund_3b4a4 {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hreg : IsRegCode γ c) (r : ℝ) :
    codeToFund γ (codeHeightShift r (codeToFund γ c)) = codeToFund γ (codeHeightShift r c) := by
  obtain ⟨X, _, hXL, hX_enc, hX_reg⟩ := crossing_of_isRegCode_label_2b L hlbl hreg
  subst hXL
  obtain ⟨k, hk⟩ := exists_shiftDate_eq_codeToFund X hX_reg
  have hcf : codeToFund γ c = codeShift γ k c := by
    rw [← hX_enc, hk, codeShift_encode]
  rw [hcf, codeShift_codeHeightShift_comm_3b4a4 X.label hlbl hreg r k]
  obtain ⟨hreg_r, hlbl_r⟩ := isRegCode_codeHeightShift_3b4a4 X.label hlbl hreg r
  obtain ⟨Xr, _, hXrL, hXr_enc, hXr_reg⟩ := crossing_of_isRegCode_label_2b X.label hlbl_r hreg_r
  rcases Xr with ⟨Lr, ptr, Er, Yr, brr⟩
  dsimp only at hXrL hXr_enc hXr_reg
  subst hXrL
  let Xr' : LabeledCrossing γ := ⟨X.label, ptr, Er, Yr, brr⟩
  obtain ⟨m, hm⟩ := exists_shiftDate_eq_codeToFund Xr' hXr_reg
  have hfd_m : codeShift γ m (codeHeightShift r c) ∈ fundDomCode γ := by
    rw [← hXr_enc]
    change codeShift γ m Xr'.encode ∈ fundDomCode γ
    rw [codeShift_encode, ← hm, hXr_enc]
    exact (labelCodeOf_codeToFund_heightShift_2b X.label hlbl hreg r).2.2
  have hi : (codeHeightShift r c).2.2.2.1 < (codeSchedule γ (codeHeightShift r c).1).period := by
    have hb : (codeHeightShift r c).1 = X.label.schedule.isAlternating := congrArg Prod.fst hlbl_r
    rw [hb, codeSchedule_eq_of_valid X.label.valid_schedule, ← hXr_enc]; exact ptr.1.isLt
  have hi_k : (codeShift γ k (codeHeightShift r c)).2.2.2.1 <
      (codeSchedule γ (codeShift γ k (codeHeightShift r c)).1).period := codeShift_idx_lt _ hi k
  have hfd_mk : codeShift γ (m - k) (codeShift γ k (codeHeightShift r c)) ∈ fundDomCode γ := by
    rw [← codeShift_add_of_idx_lt _ hi (m - k) k, sub_add_cancel]; exact hfd_m
  have hu1 : ∃! j : ℤ, codeShift γ j (codeShift γ k (codeHeightShift r c)) ∈ fundDomCode γ :=
    ⟨m - k, hfd_mk, fun j hj => codeShift_fundDom_unique hi_k hj hfd_mk⟩
  have hu2 : ∃! j : ℤ, codeShift γ j (codeHeightShift r c) ∈ fundDomCode γ :=
    ⟨m, hfd_m, fun j hj => codeShift_fundDom_unique hi hj hfd_m⟩
  unfold codeToFund
  simp only [hu1, hu2, ↓reduceDIte]
  rw [hu1.unique (Classical.choose_spec hu1.exists) hfd_mk,
    hu2.unique (Classical.choose_spec hu2.exists) hfd_m,
    ← codeShift_add_of_idx_lt _ hi (m - k) k, sub_add_cancel]

lemma schedule_entry_bound_3b4a4 {γ : ℝ} (hγ : 0 ≤ γ) (L : RigidityLabel γ) :
    ∃ M_d : ℝ, 1 ≤ M_d ∧ ∀ k : ℕ, 0 ≤ L.schedule.entry k ∧ L.schedule.entry k ≤ M_d := by
  refine ⟨max 1 (max 1 |γ|), le_max_left _ _, fun k => ?_⟩
  rcases L.valid_schedule with hs | hs
  · rw [hs]; simp [SineSchedule.entry]
  · rw [hs]; dsimp only [SineSchedule.entry]; split_ifs
    · exact ⟨by norm_num, le_max_left _ _⟩
    · exact ⟨hγ, (le_abs_self γ).trans ((le_max_right 1 |γ|).trans (le_max_right _ _))⟩

private lemma rigidityLabel_eq_of_triple {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    (hb : L₁.schedule.isAlternating = L₂.schedule.isAlternating)
    (hA : L₁.scale = L₂.scale) (ha : L₁.multiplier = L₂.multiplier) : L₁ = L₂ := by
  rcases L₁ with ⟨d1, hv1, A1, _, a1, _⟩
  rcases L₂ with ⟨d2, hv2, A2, _, a2, _⟩
  dsimp only at hb hA ha
  subst hA; subst ha
  have hd : d1 = d2 := by
    rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> simp [SineSchedule.isAlternating] at hb ⊢
  subst hd; rfl

/-! ### 2. Fixed Measurable Side-2 Active Code `side2Act` & Bin Exhaustion -/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F}

/-- Fixed measurable side-2 active crossing code `codeHeightShift u W` on each `D.pieceEvent n`
(independent of `δ, r, η`). -/
def side2Act (D : GraphDecomp C) (p : CrossingCode × CrossingCode) : CrossingCode :=
  if h : ∃ n : ℕ, p ∈ D.pieceEvent n then
    let n := Classical.choose h
    codeHeightShift (D.pieceLift n p).2 (D.Θ n (D.chartMap n (D.pieceLift n p).1))
  else p.2

lemma side2Act_eq_of_mem_pieceEvent (D : GraphDecomp C) {n : ℕ}
    {p : CrossingCode × CrossingCode} (hp : p ∈ D.pieceEvent n) :
    D.side2Act p = codeHeightShift (D.pieceLift n p).2 (D.Θ n (D.chartMap n (D.pieceLift n p).1)) := by
  have hex : ∃ m : ℕ, p ∈ D.pieceEvent m := ⟨n, hp⟩
  dsimp only [side2Act]
  simp only [hex, ↓reduceDIte]
  have hm : Classical.choose hex = n := by
    by_contra hne
    exact Set.disjoint_left.mp (D.pieceEvent_disjoint hne) (Classical.choose_spec hex) hp
  rw [hm]

lemma measurable_side2Act (D : GraphDecomp C) : Measurable D.side2Act := by
  intro s hs
  have hU : D.side2Act ⁻¹' s =
      (⋃ n : ℕ, D.pieceEvent n ∩
        ((fun p => codeHeightShift (D.pieceLift n p).2 (D.Θ n (D.chartMap n (D.pieceLift n p).1))) ⁻¹' s)) ∪
      ((⋃ n : ℕ, D.pieceEvent n)ᶜ ∩ (Prod.snd ⁻¹' s)) := by
    ext p; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    by_cases hex : ∃ n : ℕ, p ∈ D.pieceEvent n
    · obtain ⟨n, hn⟩ := hex
      constructor
      · intro h
        refine Or.inl ⟨n, hn, ?_⟩
        rwa [← D.side2Act_eq_of_mem_pieceEvent hn]
      · rintro (⟨m, hm, hms⟩ | ⟨hno, _⟩)
        · rwa [D.side2Act_eq_of_mem_pieceEvent hm]
        · exact absurd ⟨n, hn⟩ hno
    · have heq : D.side2Act p = p.2 := by dsimp only [side2Act]; simp only [hex, ↓reduceDIte]
      rw [heq]
      constructor
      · intro h; exact Or.inr ⟨hex, h⟩
      · rintro (⟨m, hm, _⟩ | ⟨_, hs2⟩)
        · exact absurd ⟨m, hm⟩ hex
        · exact hs2
  rw [hU]
  have hpiece_m : ∀ n : ℕ, Measurable (fun p : CrossingCode × CrossingCode =>
      codeHeightShift (D.pieceLift n p).2 (D.Θ n (D.chartMap n (D.pieceLift n p).1))) := fun n => by
    have hu : Measurable (fun p : CrossingCode × CrossingCode => (D.pieceLift n p).2) :=
      measurable_snd.comp (D.measurable_pieceLift n)
    have hW : Measurable (fun p : CrossingCode × CrossingCode => D.Θ n (D.chartMap n (D.pieceLift n p).1)) :=
      (D.Θ_meas n).comp ((D.measurable_chartMap n).comp (measurable_fst.comp (D.measurable_pieceLift n)))
    exact measurable_codeHeightShift_uncurry.comp (hu.prodMk hW)
  exact (MeasurableSet.iUnion fun n => (D.measurableSet_pieceEvent n).inter (hpiece_m n hs)).union
    ((MeasurableSet.iUnion D.measurableSet_pieceEvent).compl.inter (measurable_snd hs))

lemma side2Act_ae_props (D : GraphDecomp C)
    (heq6 : ∀ᵐ x ∂C.σ_fin,
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier) :
    ∀ᵐ p ∂F.μ,
      labelCodeOf (D.side2Act p) = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ (D.side2Act p) ∧
      p.2 = codeToFund γ (D.side2Act p) := by
  have hstep : ∀ k : ℕ, ∃ Ω : Set (CrossingCode × CrossingCode),
      MeasurableSet Ω ∧ F.μ Ωᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      ∀ p ∈ Ω, labelCodeOf (D.side2Act p) = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ (D.side2Act p) ∧ p.2 = codeToFund γ (D.side2Act p) := fun k => by
    have hη_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hη_le : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨δ₀, hδ₀, hP⟩ := D.exists_perturbed_map_tv_eq7 heq6 0 hη_pos hη_le
    obtain ⟨_, Ω, _, hΩm, _, hΩc, hΩgood⟩ := hP (δ₀ / 2) (by linarith) (by linarith)
    refine ⟨Ω, hΩm, hΩc, fun p hp => ?_⟩
    obtain ⟨n, u, _, _, _, _, W, _, hp_ev, _, hu_eq, hW_eq, _, _, _, _, _, _, _, _, hW_lbl, _, hW_reg, _, _, _, hp2, _⟩ :=
      hΩgood p hp
    have hs2 : D.side2Act p = codeHeightShift u W := by
      rw [D.side2Act_eq_of_mem_pieceEvent hp_ev, hu_eq, hW_eq]
    rw [hs2]
    obtain ⟨hreg_u, hlbl_u⟩ := isRegCode_codeHeightShift_3b4a4 L₂ hW_lbl hW_reg u
    exact ⟨hlbl_u, hreg_u, hp2⟩
  choose Ω hΩm hΩc hΩgood using hstep
  have hcompl_null : F.μ (⋃ k : ℕ, Ω k)ᶜ = 0 := by
    refine le_antisymm ?_ bot_le
    have hle : ∀ k : ℕ, F.μ (⋃ j : ℕ, Ω j)ᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k =>
      (measure_mono (compl_subset_compl.mpr (subset_iUnion Ω k))).trans (hΩc k)
    refine le_of_tendsto_of_tendsto (b := atTop) tendsto_const_nhds ?_ (Eventually.of_forall hle)
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp h0
    simpa only [ENNReal.ofReal_zero] using h1
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) hcompl_null
  intro hu
  obtain ⟨k, hk⟩ := mem_iUnion.mp hu
  exact hp (hΩgood k p hk)

/-- Pair initial-date bin exhaustion set `InitPair D M`. -/
def InitPair (D : GraphDecomp C) (M : ℕ) : Set (CrossingCode × CrossingCode) :=
  ⋃ k₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ k₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    { p | p.1 ∈ InitBin L₁ k₁ M ∧ D.side2Act p ∈ InitBin L₂ k₂ M }

/-- Pair unstable-bin exhaustion set `UnstPair t M`. -/
def UnstPair (γ : ℝ) (L₁ L₂ : RigidityLabel γ) (t : ℝ) (M : ℕ) : Set (CrossingCode × CrossingCode) :=
  ⋃ k₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ k₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    { p | p.1 ∈ UnstableBin L₁ t k₁ M ∧ p.2 ∈ UnstableBin L₂ t k₂ M }

/-- Boundary margin set for shifts `j ∈ [-M₀, M₀]`. -/
def MarginSet (γ : ℝ) (M₀ : ℕ) (τ : ℝ) : Set (CrossingCode × CrossingCode) :=
  ⋂ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
    { p | τ ≤ |norm2 (codeShift γ j p.1).2.2.2.2.2.1 - 1| ∧
      τ ≤ |norm2 (codeShift γ j p.2).2.2.2.2.2.1 - 1| }

lemma measurableSet_initPair (D : GraphDecomp C) (M : ℕ) :
    MeasurableSet (D.InitPair M) :=
  Finset.measurableSet_biUnion _ fun k₁ _ => Finset.measurableSet_biUnion _ fun k₂ _ =>
    (measurable_fst (measurableSet_initBin L₁ k₁ M)).inter (D.measurable_side2Act (measurableSet_initBin L₂ k₂ M))

lemma measurableSet_unstPair (γ : ℝ) (L₁ L₂ : RigidityLabel γ) (t : ℝ) (M : ℕ) :
    MeasurableSet (UnstPair γ L₁ L₂ t M) :=
  Finset.measurableSet_biUnion _ fun k₁ _ => Finset.measurableSet_biUnion _ fun k₂ _ =>
    (measurable_fst (measurableSet_unstableBin L₁ t k₁ M)).inter (measurable_snd (measurableSet_unstableBin L₂ t k₂ M))

lemma measurableSet_marginSet (γ : ℝ) (M₀ : ℕ) (τ : ℝ) :
    MeasurableSet (MarginSet γ M₀ τ) := by
  refine Finset.measurableSet_biInter _ fun j _ => ?_
  have hmE : Measurable (fun c : CrossingCode => |norm2 (codeShift γ j c).2.2.2.2.2.1 - 1|) := by
    have h1 : Measurable (fun c : CrossingCode => (codeShift γ j c).2.2.2.2.2.1) :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_codeShift γ j)
    have h2 : Measurable (fun c : CrossingCode => norm2 (codeShift γ j c).2.2.2.2.2.1) := by
      unfold norm2 normSq2; exact Real.continuous_sqrt.measurable.comp ((h1.fst.pow_const 2).add (h1.snd.pow_const 2))
    exact continuous_abs.measurable.comp (h2.sub measurable_const)
  exact (measurableSet_le measurable_const (hmE.comp measurable_fst)).inter
    (measurableSet_le measurable_const (hmE.comp measurable_snd))

private lemma initBin_mono_K {L : RigidityLabel γ} {k : ℤ} {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    InitBin L k K₁ ⊆ InitBin L k K₂ := by
  rintro c ⟨h0, h1, h2, h3, h4, h5⟩
  have hle : ((K₁ : ℝ) + 1) ≤ ((K₂ : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right h 1
  exact ⟨h0, h1, h2,
    fun m => (h3 m).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
    fun m => (h4 m).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
    fun m => (h5 m).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)⟩

private lemma unstableBin_mono_K {L : RigidityLabel γ} {t : ℝ} {k : ℤ} {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    UnstableBin L t k K₁ ⊆ UnstableBin L t k K₂ := by
  rintro c ⟨h0, h1, h2, h3, h4, h5, h6, ⟨h7a, h7b⟩, h8, h9⟩
  have hle : ((K₁ : ℝ) + 1) ≤ ((K₂ : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right h 1
  have hinv : ((K₂ : ℝ) + 1)⁻¹ ≤ ((K₁ : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hle
  exact ⟨h0, h1, h2, h3,
    fun m => (h4 m).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
    fun m => (h5 m).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
    fun m => (h6 m).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
    ⟨hinv.trans h7a, h7b.trans hle⟩,
    fun m => (h8 m).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
    fun m => (h9 m).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)⟩

lemma initPair_mono (D : GraphDecomp C) : Monotone D.InitPair := by
  intro a b hab p hp
  simp only [InitPair, mem_iUnion, Finset.mem_Icc] at hp ⊢
  obtain ⟨k₁, ⟨h1l, h1u⟩, k₂, ⟨h2l, h2u⟩, hp1, hp2⟩ := hp
  have hab' : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
  exact ⟨k₁, ⟨by omega, by omega⟩, k₂, ⟨by omega, by omega⟩,
    initBin_mono_K hab hp1, initBin_mono_K hab hp2⟩

lemma unstPair_mono (γ : ℝ) (L₁ L₂ : RigidityLabel γ) (t : ℝ) : Monotone (UnstPair γ L₁ L₂ t) := by
  intro a b hab p hp
  simp only [UnstPair, mem_iUnion, Finset.mem_Icc] at hp ⊢
  obtain ⟨k₁, ⟨h1l, h1u⟩, k₂, ⟨h2l, h2u⟩, hp1, hp2⟩ := hp
  have hab' : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
  exact ⟨k₁, ⟨by omega, by omega⟩, k₂, ⟨by omega, by omega⟩,
    unstableBin_mono_K hab hp1, unstableBin_mono_K hab hp2⟩

lemma tendsto_F_initPair_compl_zero (D : GraphDecomp C)
    (heq6 : ∀ᵐ x ∂C.σ_fin,
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier) :
    Tendsto (fun M : ℕ => F.μ (D.InitPair M)ᶜ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure F.μ := F.isProb
  have hunion : F.μ (⋃ M : ℕ, D.InitPair M)ᶜ = 0 := by
    have hae : ∀ᵐ p ∂F.μ, p ∈ ⋃ M : ℕ, D.InitPair M := by
      filter_upwards [ae_iff.mpr F.supp, D.side2Act_ae_props heq6] with p hsupp hs2
      obtain ⟨hl1, _, hr1, _, _, _⟩ := hsupp
      obtain ⟨hl2, hr2, _⟩ := hs2
      obtain ⟨K₁, hK₁⟩ := exists_mem_initBin_of_regular L₁ hl1 hr1
      obtain ⟨K₂, hK₂⟩ := exists_mem_initBin_of_regular L₂ hl2 hr2
      let M : ℕ := max (max K₁ K₂) (max (lyapIdx γ p.1).natAbs (lyapIdx γ (D.side2Act p)).natAbs)
      refine mem_iUnion.mpr ⟨M, ?_⟩
      simp only [InitPair, mem_iUnion, Finset.mem_Icc]
      refine ⟨lyapIdx γ p.1, ⟨by omega, by omega⟩, lyapIdx γ (D.side2Act p), ⟨by omega, by omega⟩,
        initBin_mono_K (by omega) hK₁, initBin_mono_K (by omega) hK₂⟩
    exact ae_iff.mp hae
  have hlim := tendsto_measure_iUnion_atTop (μ := F.μ) D.initPair_mono
  have htot : F.μ (⋃ M : ℕ, D.InitPair M) = F.μ univ := by
    have := measure_add_measure_compl (μ := F.μ) (MeasurableSet.iUnion D.measurableSet_initPair)
    rw [hunion, add_zero] at this; exact this
  rw [htot] at hlim
  have hsub : ∀ M : ℕ, F.μ (D.InitPair M)ᶜ = F.μ univ - F.μ (D.InitPair M) := fun M =>
    measure_compl (D.measurableSet_initPair M) (measure_ne_top F.μ _)
  simp_rw [hsub]
  simpa only [tsub_self, Function.comp_apply] using
    ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl (measure_ne_top F.μ univ))

lemma tendsto_F_unstPair_compl_zero (F : FixedLabelMatchLaw γ L₁ L₂) (t : ℝ) :
    Tendsto (fun M : ℕ => F.μ (UnstPair γ L₁ L₂ t M)ᶜ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure F.μ := F.isProb
  have hunion : F.μ (⋃ M : ℕ, UnstPair γ L₁ L₂ t M)ᶜ = 0 := by
    have hae : ∀ᵐ p ∂F.μ, p ∈ ⋃ M : ℕ, UnstPair γ L₁ L₂ t M := by
      filter_upwards [ae_iff.mpr F.supp] with p hsupp
      obtain ⟨hl1, hl2, hr1, hr2, hfd1, hfd2⟩ := hsupp
      obtain ⟨K₁, hK₁⟩ := exists_mem_unstableBin_of_regular L₁ t hl1 hr1 hfd1
      obtain ⟨K₂, hK₂⟩ := exists_mem_unstableBin_of_regular L₂ t hl2 hr2 hfd2
      let M : ℕ := max (max K₁ K₂) (max (lyapIdx γ p.1).natAbs (lyapIdx γ p.2).natAbs)
      refine mem_iUnion.mpr ⟨M, ?_⟩
      simp only [UnstPair, mem_iUnion, Finset.mem_Icc]
      refine ⟨lyapIdx γ p.1, ⟨by omega, by omega⟩, lyapIdx γ p.2, ⟨by omega, by omega⟩,
        unstableBin_mono_K (by omega) hK₁, unstableBin_mono_K (by omega) hK₂⟩
    exact ae_iff.mp hae
  have hlim := tendsto_measure_iUnion_atTop (μ := F.μ) (unstPair_mono γ L₁ L₂ t)
  have htot : F.μ (⋃ M : ℕ, UnstPair γ L₁ L₂ t M) = F.μ univ := by
    have := measure_add_measure_compl (μ := F.μ) (MeasurableSet.iUnion (measurableSet_unstPair γ L₁ L₂ t))
    rw [hunion, add_zero] at this; exact this
  rw [htot] at hlim
  have hsub : ∀ M : ℕ, F.μ (UnstPair γ L₁ L₂ t M)ᶜ = F.μ univ - F.μ (UnstPair γ L₁ L₂ t M) := fun M =>
    measure_compl (measurableSet_unstPair γ L₁ L₂ t M) (measure_ne_top F.μ _)
  simp_rw [hsub]
  simpa only [tsub_self, Function.comp_apply] using
    ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl (measure_ne_top F.μ univ))

lemma exists_marginSet_compl_le (F : FixedLabelMatchLaw γ L₁ L₂) (M₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ F.μ (MarginSet γ M₀ τ)ᶜ ≤ ENNReal.ofReal ε := by
  have : IsProbabilityMeasure F.μ := F.isProb
  let S : ℕ → Set (CrossingCode × CrossingCode) := fun m => MarginSet γ M₀ (1 / ((m : ℝ) + 1))
  have hmono : Monotone S := fun a b hab p hp => by
    simp only [S, MarginSet, mem_iInter] at hp ⊢
    intro j hj
    have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    exact ⟨hle.trans (hp j hj).1, hle.trans (hp j hj).2⟩
  have hunion : F.μ (⋃ m : ℕ, S m)ᶜ = 0 := by
    have hsub : (⋃ m : ℕ, S m)ᶜ ⊆ { p : CrossingCode × CrossingCode |
        (∃ j : ℤ, norm2 (codeShift γ j p.1).2.2.2.2.2.1 = 1) ∨
        (∃ j : ℤ, norm2 (codeShift γ j p.2).2.2.2.2.2.1 = 1) } := by
      intro p hp
      by_contra hnot
      have hne1 : ∀ j : ℤ, norm2 (codeShift γ j p.1).2.2.2.2.2.1 ≠ 1 := fun j h => hnot (Or.inl ⟨j, h⟩)
      have hne2 : ∀ j : ℤ, norm2 (codeShift γ j p.2).2.2.2.2.2.1 ≠ 1 := fun j h => hnot (Or.inr ⟨j, h⟩)
      have hpos : ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
          0 < min |norm2 (codeShift γ j p.1).2.2.2.2.2.1 - 1| |norm2 (codeShift γ j p.2).2.2.2.2.2.1 - 1| := by
        intro j _
        exact lt_min (abs_pos.mpr (sub_ne_zero.mpr (hne1 j))) (abs_pos.mpr (sub_ne_zero.mpr (hne2 j)))
      have hne : (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let δ := (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).inf' hne fun j =>
        min |norm2 (codeShift γ j p.1).2.2.2.2.2.1 - 1| |norm2 (codeShift γ j p.2).2.2.2.2.2.1 - 1|
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr hpos
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
      refine hp (mem_iUnion.mpr ⟨m, ?_⟩)
      simp only [S, MarginSet, mem_iInter]
      intro j hj
      have hle := Finset.inf'_le (f := fun j =>
        min |norm2 (codeShift γ j p.1).2.2.2.2.2.1 - 1| |norm2 (codeShift γ j p.2).2.2.2.2.2.1 - 1|) hj
      exact ⟨hm.le.trans (hle.trans (min_le_left _ _)), hm.le.trans (hle.trans (min_le_right _ _))⟩
    exact measure_mono_null hsub (F_boundary_null F)
  have hlim := tendsto_measure_iUnion_atTop (μ := F.μ) hmono
  have htot : F.μ (⋃ m : ℕ, S m) = F.μ univ := by
    have := measure_add_measure_compl (μ := F.μ) (MeasurableSet.iUnion fun m : ℕ => measurableSet_marginSet γ M₀ (1 / ((m : ℝ) + 1)))
    rw [hunion, add_zero] at this; exact this
  rw [htot] at hlim
  have hsub : ∀ m : ℕ, F.μ (S m)ᶜ = F.μ univ - F.μ (S m) := fun m =>
    measure_compl (measurableSet_marginSet γ M₀ _) (measure_ne_top F.μ _)
  have hcompl : Tendsto (fun m : ℕ => F.μ (S m)ᶜ) atTop (𝓝 0) := by
    simp_rw [hsub]
    simpa only [tsub_self, Function.comp_apply] using
      ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl (measure_ne_top F.μ univ))
  obtain ⟨m, hm⟩ := (hcompl.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩

/-! ### 3. Bounded-Window Approximant `approxUnstableFund` & Compact Shift Uniform Continuity -/

/-- Last shift index `j ∈ [-M₀, M₀]` where `norm2 (codeShift γ j u).E < 1` (or `0` if none). -/
def lastBelowOne (γ : ℝ) (M₀ : ℕ) (u : CrossingCode) : ℤ :=
  let S := (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).filter fun j =>
    norm2 (codeShift γ j u).2.2.2.2.2.1 < 1
  if h : S.Nonempty then S.max' h else 0

/-- Measurable bounded-window approximant to `unstableShiftFund γ t`. -/
def approxUnstableFund (γ : ℝ) (t : ℝ) (M₀ : ℕ) (c : CrossingCode) : CrossingCode :=
  let u := unstableShiftRaw γ t c
  codeShift γ (lastBelowOne γ M₀ u) u

lemma measurable_lastBelowOne (γ : ℝ) (M₀ : ℕ) : Measurable (lastBelowOne γ M₀) := by
  intro s _
  have hU : lastBelowOne γ M₀ ⁻¹' s = ⋃ k ∈ (s : Set ℤ), lastBelowOne γ M₀ ⁻¹' {k} := by
    ext c; simp
  rw [hU]
  have hs_cnt : (s : Set ℤ).Countable := Set.to_countable (α := ℤ) s
  refine MeasurableSet.biUnion hs_cnt fun k _ => ?_
  have hmE : ∀ j : ℤ, MeasurableSet { u : CrossingCode | norm2 (codeShift γ j u).2.2.2.2.2.1 < 1 } := fun j => by
    have h1 : Measurable (fun u : CrossingCode => (codeShift γ j u).2.2.2.2.2.1) :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_codeShift γ j)
    have h2 : Measurable (fun u : CrossingCode => norm2 (codeShift γ j u).2.2.2.2.2.1) := by
      unfold norm2 normSq2; exact Real.continuous_sqrt.measurable.comp ((h1.fst.pow_const 2).add (h1.snd.pow_const 2))
    exact h2 measurableSet_Iio
  by_cases hk_mem : k ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  · have hA : MeasurableSet { u : CrossingCode | norm2 (codeShift γ k u).2.2.2.2.2.1 < 1 ∧
        ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), k < j → ¬ (norm2 (codeShift γ j u).2.2.2.2.2.1 < 1) } := by
      have hEq : { u : CrossingCode | norm2 (codeShift γ k u).2.2.2.2.2.1 < 1 ∧
          ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), k < j → ¬ (norm2 (codeShift γ j u).2.2.2.2.2.1 < 1) } =
          { u : CrossingCode | norm2 (codeShift γ k u).2.2.2.2.2.1 < 1 } ∩
          ⋂ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), if k < j then { u | ¬ norm2 (codeShift γ j u).2.2.2.2.2.1 < 1 } else univ := by
        ext u; simp only [mem_inter_iff, mem_iInter]
        constructor
        · rintro ⟨hk, hgt⟩; refine ⟨hk, fun j hj => ?_⟩
          by_cases hkj : k < j <;> simp [hkj]
          exact not_lt.mp (hgt j hj hkj)
        · rintro ⟨hk, hgt⟩; refine ⟨hk, fun j hj hkj => ?_⟩
          have := hgt j hj; simp only [hkj, ↓reduceIte] at this; exact this
      rw [hEq]
      refine (hmE k).inter (Finset.measurableSet_biInter _ fun j _ => ?_)
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte]; exact (hmE j).compl
      · simp only [hkj, ↓reduceIte]; exact MeasurableSet.univ
    have hB : MeasurableSet { u : CrossingCode |
        ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ¬ (norm2 (codeShift γ j u).2.2.2.2.2.1 < 1) } := by
      have hEq : { u : CrossingCode |
          ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ¬ (norm2 (codeShift γ j u).2.2.2.2.2.1 < 1) } =
          ⋂ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), { u | ¬ norm2 (codeShift γ j u).2.2.2.2.2.1 < 1 } := by
        ext u; simp
      rw [hEq]; exact Finset.measurableSet_biInter _ fun j _ => (hmE j).compl
    by_cases hk0 : k = 0
    · subst hk0
      have heq : lastBelowOne γ M₀ ⁻¹' {0} =
          { u | norm2 (codeShift γ 0 u).2.2.2.2.2.1 < 1 ∧
            ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), 0 < j → ¬ (norm2 (codeShift γ j u).2.2.2.2.2.1 < 1) } ∪
          { u | ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ¬ (norm2 (codeShift γ j u).2.2.2.2.2.1 < 1) } := by
        ext u; simp only [mem_preimage, mem_singleton_iff, mem_union, lastBelowOne]
        set S := (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).filter fun j => norm2 (codeShift γ j u).2.2.2.2.2.1 < 1
        by_cases hS : S.Nonempty
        · simp only [hS, ↓reduceDIte]
          have hnotB : u ∉ { u | ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ¬ norm2 (codeShift γ j u).2.2.2.2.2.1 < 1 } := by
            intro hall; obtain ⟨j, hj⟩ := hS; rw [Finset.mem_filter] at hj; exact hall j hj.1 hj.2
          simp only [hnotB, or_false]
          constructor
          · intro hmax
            have h0in : (0 : ℤ) ∈ S := hmax ▸ Finset.max'_mem S hS
            refine ⟨(Finset.mem_filter.mp h0in).2, fun j hj hpos hlt => ?_⟩
            have hjle : j ≤ S.max' hS := Finset.le_max' S j (Finset.mem_filter.mpr ⟨hj, hlt⟩)
            omega
          · rintro ⟨h0, hgt⟩
            refine le_antisymm ?_ (Finset.le_max' S 0 (Finset.mem_filter.mpr ⟨hk_mem, h0⟩))
            have hmem := Finset.mem_filter.mp (Finset.max'_mem S hS)
            by_contra hlt; push Not at hlt; exact hgt (S.max' hS) hmem.1 hlt hmem.2
        · simp only [hS, ↓reduceDIte, true_iff]
          right; intro j hj hlt; exact hS ⟨j, Finset.mem_filter.mpr ⟨hj, hlt⟩⟩
      rw [heq]; exact hA.union hB
    · have heq : lastBelowOne γ M₀ ⁻¹' {k} =
          { u | norm2 (codeShift γ k u).2.2.2.2.2.1 < 1 ∧
            ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), k < j → ¬ (norm2 (codeShift γ j u).2.2.2.2.2.1 < 1) } := by
        ext u; simp only [mem_preimage, mem_singleton_iff, lastBelowOne]
        set S := (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).filter fun j => norm2 (codeShift γ j u).2.2.2.2.2.1 < 1
        by_cases hS : S.Nonempty
        · simp only [hS, ↓reduceDIte]
          constructor
          · intro hmax
            have hkin : k ∈ S := hmax ▸ Finset.max'_mem S hS
            refine ⟨(Finset.mem_filter.mp hkin).2, fun j hj hpos hlt => ?_⟩
            have hjle : j ≤ S.max' hS := Finset.le_max' S j (Finset.mem_filter.mpr ⟨hj, hlt⟩)
            omega
          · rintro ⟨hk, hgt⟩
            refine le_antisymm ?_ (Finset.le_max' S k (Finset.mem_filter.mpr ⟨hk_mem, hk⟩))
            have hmem := Finset.mem_filter.mp (Finset.max'_mem S hS)
            by_contra hlt; push Not at hlt; exact hgt (S.max' hS) hmem.1 hlt hmem.2
        · simp only [hS, ↓reduceDIte, eq_comm (a := (0 : ℤ)), hk0, false_iff]
          intro hk; exact hS ⟨k, Finset.mem_filter.mpr ⟨hk_mem, hk.1⟩⟩
      rw [heq]; exact hA
  · have hempty : lastBelowOne γ M₀ ⁻¹' {k} = ∅ := by
      ext u; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, lastBelowOne]
      set S := (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).filter fun j => norm2 (codeShift γ j u).2.2.2.2.2.1 < 1
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceDIte]
        intro h; exact hk_mem (Finset.mem_filter.mp (h ▸ Finset.max'_mem S hS)).1
      · simp only [hS, ↓reduceDIte]
        intro h; exact hk_mem (h ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hempty]; exact MeasurableSet.empty

lemma measurable_approxUnstableFund (γ : ℝ) (t : ℝ) (M₀ : ℕ) :
    Measurable (approxUnstableFund γ t M₀) := by
  have hu : Measurable (unstableShiftRaw γ t) :=
    measurable_unstableShiftRaw_comp_3b γ measurable_const measurable_id
  have hk : Measurable (fun c => lastBelowOne γ M₀ (unstableShiftRaw γ t c)) :=
    (measurable_lastBelowOne γ M₀).comp hu
  intro s hs
  have hU : approxUnstableFund γ t M₀ ⁻¹' s =
      ⋃ j : ℤ, ((fun c => lastBelowOne γ M₀ (unstableShiftRaw γ t c)) ⁻¹' {j}) ∩
        ((fun c => codeShift γ j (unstableShiftRaw γ t c)) ⁻¹' s) := by
    ext c; simp [approxUnstableFund]
  rw [hU]
  exact MeasurableSet.iUnion fun j => (hk (measurableSet_singleton j)).inter
    (((measurable_codeShift γ j).comp hu) hs)

/-- Uniform continuity of `codeShift γ j` on `CrossingCodePE` over `j ∈ [-M₀, 3*M₀]` and `norm2 E ≤ R`. -/
lemma exists_codeShift_pe_uc_radius (L : RigidityLabel γ) (M₀ : ℕ) (R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧
      ∀ (j : ℤ), j ∈ Finset.Icc (-(M₀ : ℤ)) (3 * (M₀ : ℤ)) →
      ∀ (c₁ c₂ : CrossingCode),
        labelCodeOf c₁ = (L.schedule.isAlternating, L.scale, L.multiplier) →
        labelCodeOf c₂ = (L.schedule.isAlternating, L.scale, L.multiplier) →
        c₁.2.2.2.1 < L.schedule.period → c₂.2.2.2.1 < L.schedule.period →
        norm2 c₁.2.2.2.2.2.1 ≤ R → norm2 c₂.2.2.2.2.2.1 ≤ R →
        dist (projPE c₁) (projPE c₂) < κ →
        dist (projPE (codeShift γ j c₁)) (projPE (codeShift γ j c₂)) < σ := by
  let K : Set (RadianTorus × (ℝ × ℝ)) := (univ : Set RadianTorus) ×ˢ Metric.closedBall (0 : ℝ × ℝ) (max 0 R)
  have hK_cpt : IsCompact K := isCompact_univ.prod (isCompact_closedBall (0 : ℝ × ℝ) (max 0 R))
  have huc : ∀ (j : ℤ) (i : Fin L.schedule.period),
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
        dist (codeShiftPE L j (i, x)).2 (codeShiftPE L j (i, y)).2 < σ := fun j i => by
    have hcont : Continuous (fun zE : RadianTorus × (ℝ × ℝ) => (codeShiftPE L j (i, zE)).2) :=
      continuous_snd.comp ((continuous_codeShiftPE L j).comp (continuous_const.prodMk continuous_id))
    have hu := hK_cpt.uniformContinuousOn_of_continuous hcont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hu
    exact hu σ hσ
  choose δ_fn hδ_pos hδ_uc using huc
  let S_pair : Finset (ℤ × Fin L.schedule.period) :=
    (Finset.Icc (-(M₀ : ℤ)) (3 * (M₀ : ℤ))) ×ˢ (Finset.univ : Finset (Fin L.schedule.period))
  have hSne : S_pair.Nonempty := ⟨(0, ⟨0, L.schedule.period_pos⟩),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ _⟩⟩
  let κ : ℝ := min (1 / 2) (S_pair.inf' hSne fun p => δ_fn p.1 p.2)
  have hκ_pos : 0 < κ := lt_min (by norm_num) ((Finset.lt_inf'_iff hSne).mpr fun p _ => hδ_pos p.1 p.2)
  refine ⟨κ, hκ_pos, min_le_left _ _, fun j hj c₁ c₂ hl1 hl2 hi1 hi2 hR1 hR2 hdist => ?_⟩
  have hidx_eq : c₁.2.2.2.1 = c₂.2.2.2.1 := by
    have h1 : |(c₁.2.2.2.1 : ℝ) - (c₂.2.2.2.1 : ℝ)| < 1 := by
      have hle : |(c₁.2.2.2.1 : ℝ) - (c₂.2.2.2.1 : ℝ)| ≤ dist (projPE c₁) (projPE c₂) := by
        dsimp only [projPE]; rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      linarith [min_le_left (1 / 2) (S_pair.inf' hSne fun p => δ_fn p.1 p.2)]
    have hcast : (((c₁.2.2.2.1 : ℤ) - (c₂.2.2.2.1 : ℤ) : ℤ) : ℝ) = (c₁.2.2.2.1 : ℝ) - (c₂.2.2.2.1 : ℝ) := by
      push_cast; rfl
    have h2 : |((c₁.2.2.2.1 : ℤ) - (c₂.2.2.2.1 : ℤ))| < 1 := by
      have h3 : ((|((c₁.2.2.2.1 : ℤ) - (c₂.2.2.2.1 : ℤ))| : ℤ) : ℝ) < (1 : ℝ) := by
        rw [Int.cast_abs, hcast]; exact h1
      exact_mod_cast h3
    have hab := abs_lt.mp h2
    omega
  let i : Fin L.schedule.period := ⟨c₁.2.2.2.1, hi1⟩
  let x : RadianTorus × (ℝ × ℝ) := (c₁.2.2.2.2.1, c₁.2.2.2.2.2.1)
  let y : RadianTorus × (ℝ × ℝ) := (c₂.2.2.2.2.1, c₂.2.2.2.2.2.1)
  have hxK : x ∈ K := by
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : ‖c₁.2.2.2.2.2.1‖ ≤ norm2 c₁.2.2.2.2.2.1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_
      · calc |c₁.2.2.2.2.2.1.1| = Real.sqrt (c₁.2.2.2.2.2.1.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (normSq2 c₁.2.2.2.2.2.1) := Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg c₁.2.2.2.2.2.1.2])
      · calc |c₁.2.2.2.2.2.1.2| = Real.sqrt (c₁.2.2.2.2.2.1.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (normSq2 c₁.2.2.2.2.2.1) := Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg c₁.2.2.2.2.2.1.1])
    exact hd.trans (hR1.trans (le_max_right 0 R))
  have hyK : y ∈ K := by
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : ‖c₂.2.2.2.2.2.1‖ ≤ norm2 c₂.2.2.2.2.2.1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_
      · calc |c₂.2.2.2.2.2.1.1| = Real.sqrt (c₂.2.2.2.2.2.1.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (normSq2 c₂.2.2.2.2.2.1) := Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg c₂.2.2.2.2.2.1.2])
      · calc |c₂.2.2.2.2.2.1.2| = Real.sqrt (c₂.2.2.2.2.2.1.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (normSq2 c₂.2.2.2.2.2.1) := Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg c₂.2.2.2.2.2.1.1])
    exact hd.trans (hR2.trans (le_max_right 0 R))
  have hxy : dist x y < δ_fn j i := by
    have hle : dist x y ≤ dist (projPE c₁) (projPE c₂) := by
      dsimp only [projPE, x, y]; rw [Prod.dist_eq]; exact le_max_right _ _
    have hmem_pair : (j, i) ∈ S_pair := Finset.mem_product.mpr ⟨hj, Finset.mem_univ i⟩
    have hδle : κ ≤ δ_fn j i :=
      (min_le_right _ _).trans (Finset.inf'_le (f := fun p : ℤ × Fin L.schedule.period => δ_fn p.1 p.2) hmem_pair)
    linarith
  have huc_res := hδ_uc j i x hxK y hyK hxy
  have hpe_match : ∀ (c : CrossingCode) (zE : RadianTorus × (ℝ × ℝ)),
      labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) →
      c.2.2.2.1 = i.val → c.2.2.2.2.1 = zE.1 → c.2.2.2.2.2.1 = zE.2 →
      projPE (codeShift γ j c) = (((codeShiftPE L j (i, zE)).1.val : ℝ), (codeShiftPE L j (i, zE)).2) := by
    intro c zE hlc hci hcp hcE
    let c0 : CrossingCode := (L.schedule.isAlternating, L.scale, L.multiplier, i.val, zE.1, zE.2, (0, 0))
    have hpe0 : projPE c = projPE c0 := by
      dsimp only [projPE, c0]; rw [hci, hcp, hcE]
    have hsh := (codeShift_eq_on_PE (γ := γ) hlc hpe0 j).2
    have hlt : (codeShift γ j c0).2.2.2.1 < L.schedule.period := by
      have hi0 : c0.2.2.2.1 < (codeSchedule γ c0.1).period := by
        change i.val < (codeSchedule γ L.schedule.isAlternating).period
        rw [codeSchedule_eq_of_valid L.valid_schedule]; exact i.isLt
      have h1 := codeShift_idx_lt c0 hi0 j
      have hb : (codeShift γ j c0).1 = L.schedule.isAlternating := by
        have hlc_sh : labelCodeOf (codeShift γ j c0) = labelCodeOf c0 := by
          have hf : ∀ m : ℕ, labelCodeOf ((codeShiftFwd γ)^[m] c0) = labelCodeOf c0 := fun m => by
            induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
          have hb' : ∀ m : ℕ, labelCodeOf ((codeShiftBwd γ)^[m] c0) = labelCodeOf c0 := fun m => by
            induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
          cases j with | ofNat m => exact hf m | negSucc m => exact hb' (m + 1)
        exact congrArg Prod.fst hlc_sh
      rwa [hb, codeSchedule_eq_of_valid L.valid_schedule] at h1
    rw [hsh]
    dsimp only [projPE, codeShiftPE]
    rw [Nat.mod_eq_of_lt hlt]
  have hidx_const : ∀ zE₁ zE₂ : RadianTorus × (ℝ × ℝ),
      (codeShiftPE L j (i, zE₁)).1 = (codeShiftPE L j (i, zE₂)).1 := fun zE₁ zE₂ => by
    have hf : ∀ m : ℕ, ∀ w₁ w₂ : CrossingCode, w₁.1 = L.schedule.isAlternating → w₂.1 = L.schedule.isAlternating →
        w₁.2.2.2.1 = w₂.2.2.2.1 → ((codeShiftFwd γ)^[m] w₁).2.2.2.1 = ((codeShiftFwd γ)^[m] w₂).2.2.2.1 ∧
        ((codeShiftFwd γ)^[m] w₁).1 = L.schedule.isAlternating ∧ ((codeShiftFwd γ)^[m] w₂).1 = L.schedule.isAlternating := by
      intro m; induction m with
      | zero => intro w₁ w₂ h1 h2 hi; exact ⟨hi, h1, h2⟩
      | succ m ih =>
        intro w₁ w₂ h1 h2 hi
        obtain ⟨ih_i, ih1, ih2⟩ := ih w₁ w₂ h1 h2 hi
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨?_, ih1, ih2⟩
        dsimp only [codeShiftFwd, codePoint, scheduleMap]; rw [ih1, ih2, ih_i]
    have hb : ∀ m : ℕ, ∀ w₁ w₂ : CrossingCode, w₁.1 = L.schedule.isAlternating → w₂.1 = L.schedule.isAlternating →
        w₁.2.2.2.1 = w₂.2.2.2.1 → ((codeShiftBwd γ)^[m] w₁).2.2.2.1 = ((codeShiftBwd γ)^[m] w₂).2.2.2.1 ∧
        ((codeShiftBwd γ)^[m] w₁).1 = L.schedule.isAlternating ∧ ((codeShiftBwd γ)^[m] w₂).1 = L.schedule.isAlternating := by
      intro m; induction m with
      | zero => intro w₁ w₂ h1 h2 hi; exact ⟨hi, h1, h2⟩
      | succ m ih =>
        intro w₁ w₂ h1 h2 hi
        obtain ⟨ih_i, ih1, ih2⟩ := ih w₁ w₂ h1 h2 hi
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨?_, ih1, ih2⟩
        dsimp only [codeShiftBwd, codePoint, scheduleInvMap, scheduleRev, scheduleMap, revSheet]; rw [ih1, ih2, ih_i]
    apply Fin.ext; dsimp only [codeShiftPE]
    cases j with
    | ofNat m =>
      change ((codeShiftFwd γ)^[m] _).2.2.2.1 % L.schedule.period = ((codeShiftFwd γ)^[m] _).2.2.2.1 % L.schedule.period
      congr 1
      exact (hf m (L.schedule.isAlternating, L.scale, L.multiplier, i.val, zE₁.1, zE₁.2, (0, 0))
        (L.schedule.isAlternating, L.scale, L.multiplier, i.val, zE₂.1, zE₂.2, (0, 0)) rfl rfl rfl).1
    | negSucc m =>
      change ((codeShiftBwd γ)^[m + 1] _).2.2.2.1 % L.schedule.period = ((codeShiftBwd γ)^[m + 1] _).2.2.2.1 % L.schedule.period
      congr 1
      exact (hb (m + 1) (L.schedule.isAlternating, L.scale, L.multiplier, i.val, zE₁.1, zE₁.2, (0, 0))
        (L.schedule.isAlternating, L.scale, L.multiplier, i.val, zE₂.1, zE₂.2, (0, 0)) rfl rfl rfl).1
  rw [hpe_match c₁ x hl1 rfl rfl rfl, hpe_match c₂ y hl2 hidx_eq.symm rfl rfl]
  rw [Prod.dist_eq, hidx_const x y, dist_self, max_eq_right dist_nonneg]
  exact huc_res

/-! ### 4. Single-Side Combined Bin + Eq.(7) + Margin Approximation Lemma -/

private lemma single_side_endpoint_of_bins
    (L : RigidityLabel γ) {t : ℝ} {M M₁ j₁ J : ℕ} {κ η r : ℝ}
    {c₀ c'₀ q_side : CrossingCode} {z₀ z'₀ : ℝ × ℝ} {k₁ k' : ℤ}
    {M_d : ℝ} (hMd_ge : 1 ≤ M_d) (hd : ∀ k : ℕ, 0 ≤ L.schedule.entry k ∧ L.schedule.entry k ≤ M_d)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1) (hj₁J : j₁ ≤ J)
    (hk₁_mem : k₁ ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ))
    (hc₀_init : c₀ ∈ InitBin L k₁ M₁)
    (hq_unst : q_side ∈ UnstableBin L t k' M)
    (hq_eq : q_side = codeToFund γ (codeHeightShift r c₀))
    (hlbl'₀ : labelCodeOf c'₀ = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hreg'₀ : IsRegCode γ c'₀)
    (hidx_eq : c₀.2.2.2.1 = c'₀.2.2.2.1)
    (hz₀ : radianLiftProj z₀ = c₀.2.2.2.2.1) (hz'₀ : radianLiftProj z'₀ = c'₀.2.2.2.2.1)
    (hD_init : norm2 (z'₀ - z₀ - (Real.exp (-r) * t) • c₀.2.2.2.2.2.1) ≤ η * Real.exp (-r))
    (hE_init : norm2 (c'₀.2.2.2.2.2.1 - c₀.2.2.2.2.2.1) ≤ η)
    (hr_small : Real.exp (-r) < (((M₁ : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin (M₁ : ℤ) * ((J : ℝ) + 1)))⁻¹)
    (hj₁_s1 :
      let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
      let K_init : ℝ := (M₁ : ℝ) + 1
      let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      let χ_lo : ℝ := expBin (-(M₁ : ℤ))
      (C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * χ_lo))) * C_1 *
        Real.exp (-(858 / 1000) * χ_lo * (j₁ : ℝ)) ≤ 1 / 2)
    (hj₁_s2 :
      let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
      let K_init : ℝ := (M₁ : ℝ) + 1
      let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      let χ_lo : ℝ := expBin (-(M₁ : ℤ))
      (C_T * (L.scale * M_d) * (C_1 + ((M : ℝ) + 1)) / (1 - Real.exp (-(858 / 1000) * χ_lo))) *
        Real.exp (-(858 / 1000) * χ_lo * (j₁ : ℝ)) ≤ 1 / 2)
    (hJ_small :
      let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
      let K_init : ℝ := (M₁ : ℝ) + 1
      let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      let χ_lo : ℝ := expBin (-(M₁ : ℤ))
      let C_nl : ℝ := C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * χ_lo))
      let L_step : ℝ := (4 + L.scale * M_d) * (1 + ((M : ℝ) + 1))
      L_step ^ j₁ * (2 * C_T) * ((C_nl * C_1 ^ 2 + ((M : ℝ) + 1)) * Real.exp (-(717 / 1000) * χ_lo * (J : ℝ))) < κ / 2)
    (hη_small :
      let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
      let K_init : ℝ := (M₁ : ℝ) + 1
      let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let χ_hi : ℝ := expBin (M₁ : ℤ)
      let L_step : ℝ := (4 + L.scale * M_d) * (1 + ((M : ℝ) + 1))
      L_step ^ j₁ * (2 * C_T) * (2 * C_err * η * Real.exp ((2 / 1000) * χ_hi * (J : ℝ))) < κ / 2) :
    ∃ n : ℕ, J ≤ n ∧ q_side = codeShift γ (n : ℤ) (codeHeightShift r c₀) ∧
      dist (projPE (codeShift γ (n : ℤ) (codeHeightShift r c'₀))) (projPE (unstableShiftRaw γ t q_side)) < κ := by
  have hk₁_lo : expBin (-(M₁ : ℤ)) ≤ expBin k₁ := expBin_mono_3b4a4 (Finset.mem_Icc.mp hk₁_mem).1
  have hk₁_hi : expBin k₁ ≤ expBin (M₁ : ℤ) := expBin_mono_3b4a4 (Finset.mem_Icc.mp hk₁_mem).2
  have hr_k₁ : Real.exp (-r) < (((M₁ : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin k₁ * ((J : ℝ) + 1)))⁻¹ :=
    hr_small.trans_le (inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) J])) (by positivity)))
  obtain ⟨n, hJn, hcn_eq, hδ_le⟩ := date_ge_and_delta_le_of_initBin L hc₀_init hr_k₁
  have hq_cn : q_side = codeShift γ (n : ℤ) (codeHeightShift r c₀) := hq_eq.trans hcn_eq
  have hk'_eq : k' = k₁ := by
    have h1 := hq_unst.2.2.2.1
    rw [hq_eq, lyapIdx_codeToFund_heightShift L hc₀_init.1 hc₀_init.2.1 r, hc₀_init.2.2.1] at h1
    exact h1.symm
  subst k'
  refine ⟨n, hJn, hq_cn, ?_⟩
  let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
  let K_init : ℝ := (M₁ : ℝ) + 1
  let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
  let C_u : ℝ := (M : ℝ) + 1
  let C_u2 : ℝ := (M : ℝ) + 1
  have hKb_ge1 : 1 ≤ K_b := (by linarith [Nat.cast_nonneg (α := ℝ) M] : (1 : ℝ) ≤ (M : ℝ) + 1).trans (le_max_left _ _)
  have hM_le_Kb : (M : ℝ) + 1 ≤ K_b := le_max_left _ _
  have hM₁_le_Kb : (M₁ : ℝ) + 1 ≤ K_b := le_max_right _ _
  have hE0 : norm2 c₀.2.2.2.2.2.1 ≤ K_init := by
    have h0 := hc₀_init.2.2.2.1 0; simpa [codeShift, K_init] using h0
  have hX_n : ∀ k ≤ n, norm2 (codeShift γ (-(k : ℤ)) (codeShift γ n (codeHeightShift r c₀))).2.2.2.2.2.1 ≤
      K_b * Real.exp (-(999 / 1000) * expBin k₁ * (k : ℝ)) := fun k _ => by
    rw [← hq_cn]
    exact (hq_unst.2.2.2.2.1 k).trans (mul_le_mul_of_nonneg_right hM_le_Kb (Real.exp_pos _).le)
  have hYm_n : ∀ k ≤ n, norm2 (codeShift γ (-(k : ℤ)) (codeShift γ n (codeHeightShift r c₀))).2.2.2.2.2.2 ≤
      K_b * Real.exp ((1001 / 1000) * expBin k₁ * (k : ℝ)) := fun k _ => by
    rw [← hq_cn]
    exact (hq_unst.2.2.2.2.2.1 k).trans (mul_le_mul_of_nonneg_right hM_le_Kb (Real.exp_pos _).le)
  have hYa_0 : ∀ k ≤ n, norm2 (codeShift γ (n - k : ℕ) c₀).2.2.2.2.2.2 ≤ K_b := fun k _ => by
    have h1 := hc₀_init.2.2.2.2.1 (n - k)
    have hexp : Real.exp (-(999 / 1000) * expBin k₁ * ((n - k : ℕ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [expBin_pos k₁, Nat.cast_nonneg (α := ℝ) (n - k)])
    exact h1.trans ((mul_le_of_le_one_right (by positivity) hexp).trans hM₁_le_Kb)
  have hcurve_boot : ∀ (X_n : LabeledCrossing γ) (χ_n : ℝ)
      (_hX_enc : X_n.encode = codeShift γ n (codeHeightShift r c₀))
      (hreg_n : IsScheduleRegular X_n.label.scale X_n.label.schedule X_n.point X_n.E X_n.Y χ_n),
      let X_rev := revCrossing X_n
      let C_rev := mkCurveB X_rev (isScheduleRegular_scheduleRev_iff.mpr hreg_n)
      (∀ m : ℕ, m ≤ J →
        norm2 (C_rev.Γ m t - C_rev.Γ m 0) + norm2 (deriv (C_rev.Γ m) t) ≤
          C_u * Real.exp (-(86 / 100) * expBin k₁ * (m : ℝ))) ∧
      norm2 (C_rev.Γ J t - C_rev.Γ J 0 -
          t • matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
            X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) +
        norm2 (deriv (C_rev.Γ J) t -
          matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
            X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) ≤
        C_u2 * Real.exp (-(1718 / 1000) * expBin k₁ * (J : ℝ)) := by
    intro X_n χ_n hX_enc hreg_n
    have hXL : X_n.label = L := by
      have hlbl_q := hq_unst.1
      rw [hq_cn, ← hX_enc] at hlbl_q
      have hlbl_X : labelCodeOf X_n.encode =
          (X_n.label.schedule.isAlternating, X_n.label.scale, X_n.label.multiplier) := rfl
      rw [hlbl_X, Prod.mk.injEq, Prod.mk.injEq] at hlbl_q
      exact rigidityLabel_eq_of_triple X_n.label L hlbl_q.1 hlbl_q.2.1 hlbl_q.2.2
    rcases X_n with ⟨Ln, ptn, En, Yn, brn⟩
    dsimp only at hXL hX_enc hreg_n
    subst Ln
    let Xn' : LabeledCrossing γ := ⟨L, ptn, En, Yn, brn⟩
    constructor
    · intro m _
      have heq := revCurve_eq_mkCurveB (X := Xn') hreg_n t m
      have hb := hq_unst.2.2.2.2.2.2.2.2.1 m
      rw [hq_cn, ← hX_enc] at hb
      change norm2 (revCurveAt L t m Xn'.encode - revBaseAt L m Xn'.encode) + norm2 (revVelAt L t m Xn'.encode) ≤ _ at hb
      rw [heq.1, heq.2.1, heq.2.2.1] at hb; exact hb
    · have heq := revCurve_eq_mkCurveB (X := Xn') hreg_n t J
      have hb := hq_unst.2.2.2.2.2.2.2.2.2 J
      rw [hq_cn, ← hX_enc] at hb
      change norm2 (revCurveAt L t J Xn'.encode - revBaseAt L J Xn'.encode - t • revLinVelAt L J Xn'.encode) +
        norm2 (revVelAt L t J Xn'.encode - revLinVelAt L J Xn'.encode) ≤ _ at hb
      rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2] at hb; exact hb
  have hden1 : 1 - Real.exp (-(719 / 1000) * expBin (-(M₁ : ℤ))) ≤ 1 - Real.exp (-(719 / 1000) * expBin k₁) := by
    have := Real.exp_le_exp.mpr (by nlinarith only [hk₁_lo] : -(719 / 1000) * expBin k₁ ≤ -(719 / 1000) * expBin (-(M₁ : ℤ)))
    linarith only [this]
  have hden2 : 1 - Real.exp (-(858 / 1000) * expBin (-(M₁ : ℤ))) ≤ 1 - Real.exp (-(858 / 1000) * expBin k₁) := by
    have := Real.exp_le_exp.mpr (by nlinarith only [hk₁_lo] : -(858 / 1000) * expBin k₁ ≤ -(858 / 1000) * expBin (-(M₁ : ℤ)))
    linarith only [this]
  have hden1_pos : 0 < 1 - Real.exp (-(719 / 1000) * expBin (-(M₁ : ℤ))) := by
    have hpos := expBin_pos (-(M₁ : ℤ))
    have : Real.exp (-(719 / 1000) * expBin (-(M₁ : ℤ))) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith only [hpos])
    linarith only [this]
  have hden2_pos : 0 < 1 - Real.exp (-(858 / 1000) * expBin (-(M₁ : ℤ))) := by
    have hpos := expBin_pos (-(M₁ : ℤ))
    have : Real.exp (-(858 / 1000) * expBin (-(M₁ : ℤ))) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith only [hpos])
    linarith only [this]
  let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
  let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
  let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
  let L_step : ℝ := (4 + L.scale * M_d) * (1 + C_u)
  have hCT_nn : 0 ≤ C_T := by dsimp [C_T]; positivity
  have hA : 0 ≤ L.scale * M_d := by nlinarith only [L.scale_pos, hMd_ge]
  have hCerr_nn : 0 ≤ C_err := by dsimp [C_err, K_init, K_δ]; positivity
  have hC1_nn : 0 ≤ C_1 := by dsimp [C_1]; positivity
  have hdiv : C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * expBin k₁)) ≤
      C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * expBin (-(M₁ : ℤ)))) :=
    div_le_div_of_nonneg_left (mul_nonneg hCT_nn hA) hden1_pos hden1
  have hexp_j1 : Real.exp (-(858 / 1000) * expBin k₁ * (j₁ : ℝ)) ≤
      Real.exp (-(858 / 1000) * expBin (-(M₁ : ℤ)) * (j₁ : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hk₁_lo, Nat.cast_nonneg (α := ℝ) j₁])
  have hj₁_1 : (C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * expBin k₁))) * C_1 *
      Real.exp (-(858 / 1000) * expBin k₁ * (j₁ : ℝ)) ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hdiv hC1_nn) hexp_j1 (Real.exp_pos _).le (by positivity)).trans hj₁_s1
  have hj₁_2 : (C_T * (L.scale * M_d) * (C_1 + C_u) / (1 - Real.exp (-(858 / 1000) * expBin k₁))) *
      Real.exp (-(858 / 1000) * expBin k₁ * (j₁ : ℝ)) ≤ 1 / 2 := by
    have hdiv2 : C_T * (L.scale * M_d) * (C_1 + C_u) / (1 - Real.exp (-(858 / 1000) * expBin k₁)) ≤
        C_T * (L.scale * M_d) * (C_1 + C_u) / (1 - Real.exp (-(858 / 1000) * expBin (-(M₁ : ℤ)))) :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hCT_nn hA) (add_nonneg hC1_nn (by dsimp [C_u]; positivity))) hden2_pos hden2
    exact (mul_le_mul hdiv2 hexp_j1 (Real.exp_pos _).le (by dsimp [C_u]; positivity)).trans hj₁_s2
  have hend := single_side_unstable_endpoint L hMd_ge hd (expBin_pos k₁) hKb_ge1 (by positivity)
    (by positivity) (by dsimp [C_u]; positivity) (by dsimp [C_u2]; positivity) hη_nn hη_le
    hj₁J hJn hc₀_init.1 hlbl'₀ hc₀_init.2.1 hreg'₀ hidx_eq hz₀ hz'₀ hE0 hδ_le hD_init hE_init
    hX_n hYm_n hYa_0 hcurve_boot hj₁_1 hj₁_2
  rw [← hq_cn] at hend
  have hLstep_nn : 0 ≤ L_step := by positivity
  have hpre_nn : 0 ≤ L_step ^ j₁ * (2 * C_T) := by positivity
  have hexpJ : Real.exp (-(717 / 1000) * expBin k₁ * (J : ℝ)) ≤
      Real.exp (-(717 / 1000) * expBin (-(M₁ : ℤ)) * (J : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hk₁_lo, Nat.cast_nonneg (α := ℝ) J])
  have hexpη : Real.exp ((2 / 1000) * expBin k₁ * (J : ℝ)) ≤
      Real.exp ((2 / 1000) * expBin (M₁ : ℤ) * (J : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hk₁_hi, Nat.cast_nonneg (α := ℝ) J])
  have ht1 : L_step ^ j₁ * (2 * C_T) * (2 * C_err * η * Real.exp ((2 / 1000) * expBin k₁ * (J : ℝ))) < κ / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpη (by positivity)) hpre_nn).trans_lt hη_small
  have ht2 : L_step ^ j₁ * (2 * C_T) *
      ((C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * expBin k₁)) * C_1 ^ 2 + C_u2) *
        Real.exp (-(717 / 1000) * expBin k₁ * (J : ℝ))) < κ / 2 := by
    have hm1 := add_le_add (mul_le_mul_of_nonneg_right hdiv (sq_nonneg C_1)) (le_refl C_u2)
    have hm2 := mul_le_mul hm1 hexpJ (Real.exp_pos _).le (by dsimp [C_u2]; positivity)
    exact (mul_le_mul_of_nonneg_left hm2 hpre_nn).trans_lt hJ_small
  exact hend.trans_lt (by rw [mul_add]; linarith only [ht1, ht2])

lemma single_side_approx_of_bins
    (L : RigidityLabel γ) {t : ℝ} {M M' M₁ M₀ j₁ J : ℕ} {κ σ τ η r : ℝ}
    {c₀ c'₀ q_side q'_side : CrossingCode} {z₀ z'₀ : ℝ × ℝ} {k₁ k' k'' : ℤ}
    {M_d : ℝ} (hMd_ge : 1 ≤ M_d) (hd : ∀ k : ℕ, 0 ≤ L.schedule.entry k ∧ L.schedule.entry k ≤ M_d)
    (hτ_pos : 0 < τ) (_hσ_pos : 0 < σ) (hσ_le : 2 * σ ≤ τ / 2)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1) (hj₁J : j₁ ≤ J)
    (hκ_le_quarter : κ ≤ ((M : ℝ) + 1)⁻¹ / 4)
    (hk₁_mem : k₁ ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ))
    (hk''_mem : k'' ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ))
    (hc₀_init : c₀ ∈ InitBin L k₁ M₁)
    (hq_unst : q_side ∈ UnstableBin L t k' M)
    (hq'_unst : q'_side ∈ UnstableBin L t k'' M')
    (hq_eq : q_side = codeToFund γ (codeHeightShift r c₀))
    (hq'_eq : q'_side = codeToFund γ (codeHeightShift r c'₀))
    (hlbl'₀ : labelCodeOf c'₀ = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hreg'₀ : IsRegCode γ c'₀)
    (hidx_eq : c₀.2.2.2.1 = c'₀.2.2.2.1)
    (hz₀ : radianLiftProj z₀ = c₀.2.2.2.2.1) (hz'₀ : radianLiftProj z'₀ = c'₀.2.2.2.2.1)
    (hD_init : norm2 (z'₀ - z₀ - (Real.exp (-r) * t) • c₀.2.2.2.2.2.1) ≤ η * Real.exp (-r))
    (hE_init : norm2 (c'₀.2.2.2.2.2.1 - c₀.2.2.2.2.2.1) ≤ η)
    (hmargin : ∀ j ∈ Finset.Icc (-(3 * (M₀ : ℤ))) (3 * (M₀ : ℤ)),
      τ ≤ |norm2 (codeShift γ j q'_side).2.2.2.2.2.1 - 1|)
    (huc : ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (3 * (M₀ : ℤ)), ∀ u₁ u₂ : CrossingCode,
      labelCodeOf u₁ = (L.schedule.isAlternating, L.scale, L.multiplier) →
      labelCodeOf u₂ = (L.schedule.isAlternating, L.scale, L.multiplier) →
      u₁.2.2.2.1 < L.schedule.period → u₂.2.2.2.1 < L.schedule.period →
      norm2 u₁.2.2.2.2.2.1 ≤ (M : ℝ) + 2 → norm2 u₂.2.2.2.2.2.1 ≤ (M : ℝ) + 2 →
      dist (projPE u₁) (projPE u₂) < κ →
      dist (projPE (codeShift γ j u₁)) (projPE (codeShift γ j u₂)) < σ)
    (hM₀_pos : ((M' : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (M₀ : ℝ)) < ((M : ℝ) + 1)⁻¹ / 2)
    (hM₀_neg : ((M : ℝ) + 2) * (|L.multiplier| * ((M' : ℝ) + 1)) *
      Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (M₀ : ℝ)) < 1)
    (hr_small : Real.exp (-r) < (((M₁ : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin (M₁ : ℤ) * ((J : ℝ) + 1)))⁻¹)
    (hj₁_s1 :
      let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
      let K_init : ℝ := (M₁ : ℝ) + 1
      let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      let χ_lo : ℝ := expBin (-(M₁ : ℤ))
      (C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * χ_lo))) * C_1 *
        Real.exp (-(858 / 1000) * χ_lo * (j₁ : ℝ)) ≤ 1 / 2)
    (hj₁_s2 :
      let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
      let K_init : ℝ := (M₁ : ℝ) + 1
      let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      let χ_lo : ℝ := expBin (-(M₁ : ℤ))
      (C_T * (L.scale * M_d) * (C_1 + ((M : ℝ) + 1)) / (1 - Real.exp (-(858 / 1000) * χ_lo))) *
        Real.exp (-(858 / 1000) * χ_lo * (j₁ : ℝ)) ≤ 1 / 2)
    (hJ_small :
      let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
      let K_init : ℝ := (M₁ : ℝ) + 1
      let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      let χ_lo : ℝ := expBin (-(M₁ : ℤ))
      let C_nl : ℝ := C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * χ_lo))
      let L_step : ℝ := (4 + L.scale * M_d) * (1 + ((M : ℝ) + 1))
      L_step ^ j₁ * (2 * C_T) * ((C_nl * C_1 ^ 2 + ((M : ℝ) + 1)) * Real.exp (-(717 / 1000) * χ_lo * (J : ℝ))) < κ / 2)
    (hη_small :
      let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
      let K_init : ℝ := (M₁ : ℝ) + 1
      let K_δ : ℝ := |L.multiplier| * ((M₁ : ℝ) + 1)
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let χ_hi : ℝ := expBin (M₁ : ℤ)
      let L_step : ℝ := (4 + L.scale * M_d) * (1 + ((M : ℝ) + 1))
      L_step ^ j₁ * (2 * C_T) * (2 * C_err * η * Real.exp ((2 / 1000) * χ_hi * (J : ℝ))) < κ / 2) :
    dist (projPE (approxUnstableFund γ t M₀ q_side)) (projPE q'_side) < σ := by
  have hk''_lo : expBin (-(M' : ℤ)) ≤ expBin k'' := expBin_mono_3b4a4 (Finset.mem_Icc.mp hk''_mem).1
  obtain ⟨n, _, _, hdist_κ⟩ := single_side_endpoint_of_bins L hMd_ge hd hη_nn hη_le hj₁J
    hk₁_mem hc₀_init hq_unst hq_eq hlbl'₀ hreg'₀ hidx_eq hz₀ hz'₀ hD_init hE_init hr_small
    hj₁_s1 hj₁_s2 hJ_small hη_small
  set c'_align := codeShift γ (n : ℤ) (codeHeightShift r c'₀)
  set u := unstableShiftRaw γ t q_side
  obtain ⟨hreg'_r, hlbl'_r⟩ := isRegCode_codeHeightShift_3b4a4 L hlbl'₀ hreg'₀ r
  obtain ⟨X'r, _, hX'rL, hX'r_enc, hX'r_reg⟩ := crossing_of_isRegCode_label_2b L hlbl'_r hreg'_r
  subst hX'rL
  obtain ⟨n', hn'⟩ := exists_shiftDate_eq_codeToFund X'r hX'r_reg
  have hq'_shift : q'_side = codeShift γ n' (codeHeightShift r c'₀) := by
    rw [hq'_eq, ← hX'r_enc, hn', ← codeShift_encode]
  let k_act : ℤ := n' - (n : ℤ)
  have hi'r : (codeHeightShift r c'₀).2.2.2.1 < (codeSchedule γ (codeHeightShift r c'₀).1).period := by
    have hb : (codeHeightShift r c'₀).1 = X'r.label.schedule.isAlternating := congrArg Prod.fst hlbl'_r
    rw [hb, codeSchedule_eq_of_valid X'r.label.valid_schedule, ← hX'r_enc]; exact X'r.point.1.isLt
  have hc'_eq_sh : c'_align = codeShift γ (-k_act) q'_side := by
    rw [hq'_shift, ← codeShift_add_of_idx_lt _ hi'r (-k_act) n']
    dsimp only [c'_align, k_act]; congr 1; omega
  have hq'_eq_sh : ∀ j : ℤ, codeShift γ j c'_align = codeShift γ (j - k_act) q'_side := fun j => by
    rw [hq'_shift, ← codeShift_add_of_idx_lt _ hi'r (j - k_act) n']
    dsimp only [c'_align]; rw [← codeShift_add_of_idx_lt _ hi'r j (n : ℤ)]
    dsimp only [k_act]; congr 1; omega
  have huE_bd := hq_unst.2.2.2.2.2.2.2.1
  have hE_diff : |norm2 c'_align.2.2.2.2.2.1 - norm2 u.2.2.2.2.2.1| ≤ 2 * κ := by
    have hdE : dist c'_align.2.2.2.2.2.1 u.2.2.2.2.2.1 ≤ dist (projPE c'_align) (projPE u) := by
      dsimp only [projPE]; rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    exact (abs_norm2_sub_le_two_dist_3b4a4 _ _).trans (by linarith only [hdE, hdist_κ])
  have hc'E_lo : ((M : ℝ) + 1)⁻¹ / 2 ≤ norm2 c'_align.2.2.2.2.2.1 := by
    have h1 := (abs_le.mp hE_diff).1
    have h2 : ((M : ℝ) + 1)⁻¹ ≤ norm2 u.2.2.2.2.2.1 := huE_bd.1
    linarith only [h1, h2, hκ_le_quarter]
  have hc'E_hi : norm2 c'_align.2.2.2.2.2.1 ≤ (M : ℝ) + 2 := by
    have h1 := (abs_le.mp hE_diff).2
    have h2 : norm2 u.2.2.2.2.2.1 ≤ (M : ℝ) + 1 := huE_bd.2
    have hκ_le1 : ((M : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])
    linarith only [h1, h2, hκ_le_quarter, hκ_le1]
  have hk_act_bd : |k_act| ≤ (M₀ : ℤ) := by
    have hexp_M0 : Real.exp (-(999 / 1000) * expBin k'' * (M₀ : ℝ)) ≤
        Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (M₀ : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hk''_lo, Nat.cast_nonneg (α := ℝ) M₀])
    refine date_diff_bounded_of_unstableBin X'r.label (ρ_min := ((M : ℝ) + 1)⁻¹ / 2) (ρ_max := (M : ℝ) + 2)
      (by positivity) (by positivity) hq'_unst (hc'_eq_sh ▸ hc'E_lo) (hc'_eq_sh ▸ hc'E_hi) ?_ ?_
    · exact (mul_le_mul_of_nonneg_left hexp_M0 (by positivity)).trans_lt hM₀_pos
    · exact (mul_le_mul_of_nonneg_left hexp_M0 (by positivity)).trans_lt hM₀_neg
  have hc'_lbl : labelCodeOf c'_align = (X'r.label.schedule.isAlternating, X'r.label.scale, X'r.label.multiplier) := by
    have h1 : ∀ m : ℕ, labelCodeOf ((codeShiftFwd γ)^[m] (codeHeightShift r c'₀)) = labelCodeOf (codeHeightShift r c'₀) :=
      fun m => by induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
    exact (h1 n).trans hlbl'_r
  have hu_lbl : labelCodeOf u = (X'r.label.schedule.isAlternating, X'r.label.scale, X'r.label.multiplier) := by
    obtain ⟨Xq, _, hXqL, hXq_enc, _⟩ := crossing_of_isRegCode_label_2b X'r.label hq_unst.1 hq_unst.2.1
    rcases Xq with ⟨Lq, ptq, Eq, Yq, brq⟩
    dsimp only at hXqL hXq_enc
    subst hXqL
    dsimp only [u, unstableShiftRaw]; rw [← hXq_enc]
    rcases X'r.label.valid_schedule with hs | hs <;>
      simp [revCrossingCode, labelCodeOf, stableShiftRaw, stableShiftRawAt, LabeledCrossing.encode, hs, SineSchedule.isAlternating]
  have hc'_idx : c'_align.2.2.2.1 < X'r.label.schedule.period := by
    have h1 := codeShift_idx_lt _ hi'r (n : ℤ)
    have hb : c'_align.1 = X'r.label.schedule.isAlternating := congrArg Prod.fst hc'_lbl
    rwa [hb, codeSchedule_eq_of_valid X'r.label.valid_schedule] at h1
  have hu_idx : u.2.2.2.1 < X'r.label.schedule.period := by
    have hb : u.1 = X'r.label.schedule.isAlternating := congrArg Prod.fst hu_lbl
    have hper : (if (stableShiftRaw γ t (revCrossingCode q_side)).1 then 2 else 1) = X'r.label.schedule.period := by
      have h1 : (stableShiftRaw γ t (revCrossingCode q_side)).1 = X'r.label.schedule.isAlternating := hb
      rw [h1]; rcases X'r.label.valid_schedule with hs | hs <;> simp [hs, SineSchedule.isAlternating, SineSchedule.period]
    change (((stableShiftRaw γ t (revCrossingCode q_side)).2.2.2.1 +
      (if (stableShiftRaw γ t (revCrossingCode q_side)).1 then 2 else 1) - 1) %
      (if (stableShiftRaw γ t (revCrossingCode q_side)).1 then 2 else 1)) < X'r.label.schedule.period
    rw [hper]; exact Nat.mod_lt _ X'r.label.schedule.period_pos
  have huE_hi : norm2 u.2.2.2.2.2.1 ≤ (M : ℝ) + 2 := by
    have h2 : norm2 u.2.2.2.2.2.1 ≤ (M : ℝ) + 1 := huE_bd.2
    linarith only [h2]
  have hsh_dist : ∀ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
      dist (projPE (codeShift γ j c'_align)) (projPE (codeShift γ j u)) < σ := fun j hj =>
    huc j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
      c'_align u hc'_lbl hu_lbl hc'_idx hu_idx hc'E_hi huE_hi hdist_κ
  have hk_act_mem : k_act ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hk_act_bd)
  have hlast_eq : lastBelowOne γ M₀ u = k_act := by
    dsimp only [lastBelowOne]
    set S := (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).filter fun j => norm2 (codeShift γ j u).2.2.2.2.2.1 < 1
    have hk_in : k_act ∈ S := by
      rw [Finset.mem_filter]; refine ⟨hk_act_mem, ?_⟩
      have hd := hsh_dist k_act hk_act_mem
      rw [hq'_eq_sh k_act, sub_self] at hd
      have h0_eq : codeShift γ 0 q'_side = q'_side := rfl
      rw [h0_eq] at hd
      have hq'1 : norm2 q'_side.2.2.2.2.2.1 < 1 := hq'_unst.2.2.1.1
      have hmar0 := hmargin 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [h0_eq, abs_of_neg (by linarith only [hq'1])] at hmar0
      have hdE : dist q'_side.2.2.2.2.2.1 (codeShift γ k_act u).2.2.2.2.2.1 ≤
          dist (projPE q'_side) (projPE (codeShift γ k_act u)) := by
        dsimp only [projPE]; rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
      have hdiff : |norm2 q'_side.2.2.2.2.2.1 - norm2 (codeShift γ k_act u).2.2.2.2.2.1| ≤ 2 * σ :=
        (abs_norm2_sub_le_two_dist_3b4a4 q'_side.2.2.2.2.2.1 (codeShift γ k_act u).2.2.2.2.2.1).trans (by linarith only [hdE, hd])
      have hdiff1 := (abs_le.mp hdiff).1
      linarith only [hdiff1, hmar0, hσ_le, hτ_pos]
    have hSne : S.Nonempty := ⟨k_act, hk_in⟩
    simp only [hSne, ↓reduceDIte]
    refine le_antisymm ?_ (Finset.le_max' S k_act hk_in)
    by_contra hlt; push Not at hlt
    set j := S.max' hSne
    have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hd := hsh_dist j hj_mem.1
    rw [hq'_eq_sh j] at hd
    have hdiff_pos : 0 < j - k_act := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j - k_act = ((m + 1 : ℕ) : ℤ) := ⟨(j - k_act - 1).toNat, by omega⟩
    have hge1 : 1 ≤ norm2 (codeShift γ (j - k_act) q'_side).2.2.2.2.2.1 := by
      rw [hm]; exact hq'_unst.2.2.1.2 m
    have hj_in3 : j - k_act ∈ Finset.Icc (-(3 * (M₀ : ℤ))) (3 * (M₀ : ℤ)) := by
      have h1 := Finset.mem_Icc.mp hj_mem.1
      have h2 := Finset.mem_Icc.mp hk_act_mem
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmar := hmargin (j - k_act) hj_in3
    rw [abs_of_nonneg (by linarith only [hge1])] at hmar
    have hdE : dist (codeShift γ (j - k_act) q'_side).2.2.2.2.2.1 (codeShift γ j u).2.2.2.2.2.1 ≤
        dist (projPE (codeShift γ (j - k_act) q'_side)) (projPE (codeShift γ j u)) := by
      dsimp only [projPE]; rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    have hdiff : |norm2 (codeShift γ (j - k_act) q'_side).2.2.2.2.2.1 - norm2 (codeShift γ j u).2.2.2.2.2.1| ≤ 2 * σ :=
      (abs_norm2_sub_le_two_dist_3b4a4 (codeShift γ (j - k_act) q'_side).2.2.2.2.2.1
        (codeShift γ j u).2.2.2.2.2.1).trans (by linarith only [hdE, hd])
    have hdiff2 := (abs_le.mp hdiff).2
    have hlt1 : norm2 (codeShift γ j u).2.2.2.2.2.1 < 1 := hj_mem.2
    linarith only [hdiff2, hmar, hσ_le, hτ_pos, hlt1]
  have hd_fin := hsh_dist k_act hk_act_mem
  rw [hq'_eq_sh k_act, sub_self] at hd_fin
  have h0_eq : codeShift γ 0 q'_side = q'_side := rfl
  rw [h0_eq, dist_comm] at hd_fin
  change dist (projPE (codeShift γ (lastBelowOne γ M₀ u) u)) (projPE q'_side) < σ
  rwa [hlast_eq]

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
