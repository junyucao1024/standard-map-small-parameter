module

public import SmallParameterStandardMap.Rigidity.R11.Step3a1b_BaseDiffAndExpandingLine
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3a2): Real-Analytic Base Differentials `D₁_mat`, `D₂_mat` and Bi-Lipschitzness

1. `volume_image_eq_zero_of_lipschitzOn` and `volume_preimage_eq_zero_of_bilipschitzOn`:
   maximal-dyadic-cube proof that Lipschitz maps on `ℝ × ℝ` preserve `volume`-null sets, and
   bi-Lipschitz maps pull back `volume`-null sets to `volume`-null sets.
2. `ae_analytic_fderivWithin_of_lip_holo_C` and `ae_analytic_fderivWithin_of_lip_holo_C2`:
   Cauchy power-series coefficient-by-coefficient Rademacher theorem giving real-analytic
   (holomorphic on `ball 0 (3 * r / 4)`) base differentials on `Ioo (-r / 2) (r / 2)`.
3. Application to `D.liftγ₁` and `D.liftγ₂` on each graph piece `D.G n`:
   - Global `(1 / 2, 3 / 2)`-bi-Lipschitzness of `z ↦ D.liftγ₁ n z t` on `D.E_base n` for
     `|t| < D.δ_bilip n`, with null-set pullback `D.volume_preimage_liftγ₁_eq_zero`.
   - `GraphDecomp.ae_analytic_baseDiff_curves`: `C.σ_fin`-a.e. real-analytic `2 × 2` matrix curves
     `D₁_mat`, `D₂_mat` with `D₁_mat 0 = 1`, `D₂_mat 0 = D.L_mat x`, and `(D₁_mat t).det ≠ 0` on
     `Ioo (-D.δ_bilip n) (D.δ_bilip n)`.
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

/-! ### 1. Lipschitz null-set preservation on `ℝ × ℝ` via maximal dyadic cubes -/

/-- Dyadic half-open square `[i / 2^n, (i+1) / 2^n) × [j / 2^n, (j+1) / 2^n)` in `ℝ × ℝ`. -/
private def dyadicCube (q : ℕ × ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico ((q.2.1 : ℝ) / (2 : ℝ) ^ q.1) (((q.2.1 : ℝ) + 1) / (2 : ℝ) ^ q.1) ×ˢ
  Ico ((q.2.2 : ℝ) / (2 : ℝ) ^ q.1) (((q.2.2 : ℝ) + 1) / (2 : ℝ) ^ q.1)

private lemma measurableSet_dyadicCube (q : ℕ × ℤ × ℤ) : MeasurableSet (dyadicCube q) :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma volume_dyadicCube (q : ℕ × ℤ × ℤ) :
    (volume : Measure (ℝ × ℝ)) (dyadicCube q) = ENNReal.ofReal (((2 : ℝ) ^ q.1)⁻¹ ^ 2) := by
  unfold dyadicCube
  have h2 : (0 : ℝ) < (2 : ℝ) ^ q.1 := by positivity
  have hlen1 : (((q.2.1 : ℝ) + 1) / (2 : ℝ) ^ q.1) - ((q.2.1 : ℝ) / (2 : ℝ) ^ q.1) = ((2 : ℝ) ^ q.1)⁻¹ := by
    field_simp [h2.ne']; ring
  have hlen2 : (((q.2.2 : ℝ) + 1) / (2 : ℝ) ^ q.1) - ((q.2.2 : ℝ) / (2 : ℝ) ^ q.1) = ((2 : ℝ) ^ q.1)⁻¹ := by
    field_simp [h2.ne']; ring
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, hlen1, hlen2,
    ← ENNReal.ofReal_mul (by positivity), sq]

private lemma dyadicCube_subset_or_disjoint {q₁ q₂ : ℕ × ℤ × ℤ} (h : q₁.1 ≤ q₂.1) :
    dyadicCube q₂ ⊆ dyadicCube q₁ ∨ Disjoint (dyadicCube q₂) (dyadicCube q₁) := by
  have h1d : ∀ (n₁ n₂ : ℕ) (i₁ i₂ : ℤ), n₁ ≤ n₂ →
      Ico ((i₂ : ℝ) / (2 : ℝ) ^ n₂) (((i₂ : ℝ) + 1) / (2 : ℝ) ^ n₂) ⊆
        Ico ((i₁ : ℝ) / (2 : ℝ) ^ n₁) (((i₁ : ℝ) + 1) / (2 : ℝ) ^ n₁) ∨
      Disjoint
        (Ico ((i₂ : ℝ) / (2 : ℝ) ^ n₂) (((i₂ : ℝ) + 1) / (2 : ℝ) ^ n₂))
        (Ico ((i₁ : ℝ) / (2 : ℝ) ^ n₁) (((i₁ : ℝ) + 1) / (2 : ℝ) ^ n₁)) := by
    intro n₁ n₂ i₁ i₂ hle
    let d : ℕ := n₂ - n₁
    have hn : n₂ = n₁ + d := (Nat.add_sub_of_le hle).symm
    have hpow : (2 : ℝ) ^ n₂ = (2 : ℝ) ^ n₁ * (2 : ℝ) ^ d := by rw [hn, pow_add]
    let m : ℤ := (2 : ℤ) ^ d
    have hm_pos : (0 : ℤ) < m := pow_pos (by norm_num) d
    have hm_r : (m : ℝ) = (2 : ℝ) ^ d := by simp [m]
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
    by_cases hmem : i₁ * m ≤ i₂ ∧ i₂ < (i₁ + 1) * m
    · left
      intro x ⟨hx1, hx2⟩
      have ha : (i₁ : ℝ) / (2 : ℝ) ^ n₁ ≤ (i₂ : ℝ) / (2 : ℝ) ^ n₂ := by
        rw [hpow, ← hm_r, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (i₁ * m : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hmem.1
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n₁ by positivity]
      have hb : ((i₂ : ℝ) + 1) / (2 : ℝ) ^ n₂ ≤ ((i₁ : ℝ) + 1) / (2 : ℝ) ^ n₁ := by
        rw [hpow, ← hm_r, div_le_div_iff₀ (by positivity) (by positivity)]
        have hle' : i₂ + 1 ≤ (i₁ + 1) * m := by omega
        have : ((i₂ : ℝ) + 1) ≤ ((i₁ : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hle'
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n₁ by positivity]
      exact ⟨ha.trans hx1, lt_of_lt_of_le hx2 hb⟩
    · right
      rw [Set.disjoint_left]
      intro x ⟨hx2a, hx2b⟩ ⟨hx1a, hx1b⟩
      have h1 : (i₁ * m : ℝ) < (i₂ : ℝ) + 1 := by
        have := lt_of_le_of_lt hx1a hx2b
        rw [hpow, ← hm_r, div_lt_div_iff₀ (by positivity) (by positivity)] at this
        have h2p : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
        nlinarith
      have h2 : (i₂ : ℝ) < ((i₁ + 1) * m : ℝ) := by
        have := lt_of_le_of_lt hx2a hx1b
        rw [hpow, ← hm_r, div_lt_div_iff₀ (by positivity) (by positivity)] at this
        have h2p : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
        nlinarith
      have hi1 : i₁ * m < i₂ + 1 := by exact_mod_cast h1
      have hi2 : i₂ < (i₁ + 1) * m := by exact_mod_cast h2
      exact hmem ⟨by omega, hi2⟩
  rcases h1d q₁.1 q₂.1 q₁.2.1 q₂.2.1 h with hsub1 | hdisj1
  · rcases h1d q₁.1 q₂.1 q₁.2.2 q₂.2.2 h with hsub2 | hdisj2
    · exact Or.inl (Set.prod_mono hsub1 hsub2)
    · exact Or.inr (Set.disjoint_left.mpr fun z hz2 hz1 => Set.disjoint_left.mp hdisj2 hz2.2 hz1.2)
  · exact Or.inr (Set.disjoint_left.mpr fun z hz2 hz1 => Set.disjoint_left.mp hdisj1 hz2.1 hz1.1)

/-- Lipschitz maps on a subset of `ℝ × ℝ` map `volume`-null sets to `volume`-null sets. -/
lemma volume_image_eq_zero_of_lipschitzOn {K : ℝ≥0} {g : (ℝ × ℝ) → (ℝ × ℝ)} {T : Set (ℝ × ℝ)}
    (hg : LipschitzOnWith K g T) (hT : (volume : Measure (ℝ × ℝ)) T = 0) :
    (volume : Measure (ℝ × ℝ)) (g '' T) = 0 := by
  -- Extend `g` globally to `gExt : ℝ × ℝ → ℝ × ℝ` with the same Lipschitz constant `K`
  have h1 : LipschitzOnWith K (fun z => (g z).1) T := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hg ⊢
    intro x hx y hy; exact (le_max_left _ _).trans (hg x hx y hy)
  have h2 : LipschitzOnWith K (fun z => (g z).2) T := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hg ⊢
    intro x hx y hy; exact (le_max_right _ _).trans (hg x hx y hy)
  obtain ⟨g₁, hg₁_lip, hg₁_eq⟩ := h1.extend_real
  obtain ⟨g₂, hg₂_lip, hg₂_eq⟩ := h2.extend_real
  let gExt : (ℝ × ℝ) → (ℝ × ℝ) := fun z => (g₁ z, g₂ z)
  have hgExt_lip : LipschitzWith K gExt := by
    rw [lipschitzWith_iff_dist_le_mul] at hg₁_lip hg₂_lip ⊢
    intro x y; exact max_le (hg₁_lip x y) (hg₂_lip x y)
  have hgExt_img : g '' T = gExt '' T := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (Prod.ext (hg₁_eq hz) (hg₂_eq hz)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, Prod.ext (hg₁_eq hz) (hg₂_eq hz)⟩
  rw [hgExt_img]
  -- Bound `volume (gExt '' T)` by `ENNReal.ofReal ((2 * K)^2) * ε` for every `ε > 0`
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε →
      (volume : Measure (ℝ × ℝ)) (gExt '' T) ≤ ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * ε := by
    intro ε hε
    obtain ⟨U, hTU, hUo, hU_lt⟩ := T.exists_isOpen_lt_add (μ := (volume : Measure (ℝ × ℝ)))
      (by rw [hT]; exact ENNReal.zero_ne_top) hε.ne'
    rw [hT, zero_add] at hU_lt
    -- Maximal dyadic cubes contained in `U`
    let MaxC : Set (ℕ × ℤ × ℤ) :=
      { q | dyadicCube q ⊆ U ∧ ∀ m < q.1, ∀ i' j', dyadicCube q ⊆ dyadicCube (m, i', j') →
          ¬ dyadicCube (m, i', j') ⊆ U }
    have hcov : U ⊆ ⋃ q ∈ MaxC, dyadicCube q := fun z hzU => by
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
      have hex : ∃ n : ℕ, dyadicCube (n, ⌊z.1 * (2 : ℝ) ^ n⌋, ⌊z.2 * (2 : ℝ) ^ n⌋) ⊆ U := by
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
        refine ⟨n, fun w hw => hball ?_⟩
        have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h2_gt : 1 / δ < (2 : ℝ) ^ n := lt_of_lt_of_le hn (by
          have : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
          exact this)
        have hinv_lt : ((2 : ℝ) ^ n)⁻¹ < δ := by
          rw [inv_lt_comm₀ h2_pos hδ_pos]; rwa [one_div] at h2_gt
        have hz_in : z ∈ dyadicCube (n, ⌊z.1 * (2 : ℝ) ^ n⌋, ⌊z.2 * (2 : ℝ) ^ n⌋) := by
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · rw [div_le_iff₀ h2_pos]; exact Int.floor_le _
          · rw [lt_div_iff₀ h2_pos]; exact Int.lt_floor_add_one _
          · rw [div_le_iff₀ h2_pos]; exact Int.floor_le _
          · rw [lt_div_iff₀ h2_pos]; exact Int.lt_floor_add_one _
        rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
        constructor
        · rw [Prod.fst_sub, Real.norm_eq_abs, abs_lt]
          have hsub : (((⌊z.1 * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) -
              ((⌊z.1 * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) = ((2 : ℝ) ^ n)⁻¹ := by
            field_simp [h2_pos.ne']; ring
          constructor <;> linarith [hw.1.1, hw.1.2, hz_in.1.1, hz_in.1.2, hsub, hinv_lt]
        · rw [Prod.snd_sub, Real.norm_eq_abs, abs_lt]
          have hsub : (((⌊z.2 * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) -
              ((⌊z.2 * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) = ((2 : ℝ) ^ n)⁻¹ := by
            field_simp [h2_pos.ne']; ring
          constructor <;> linarith [hw.2.1, hw.2.2, hz_in.2.1, hz_in.2.2, hsub, hinv_lt]
      let n₀ := Nat.find hex
      let q₀ : ℕ × ℤ × ℤ := (n₀, ⌊z.1 * (2 : ℝ) ^ n₀⌋, ⌊z.2 * (2 : ℝ) ^ n₀⌋)
      have hq₀_sub : dyadicCube q₀ ⊆ U := Nat.find_spec hex
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
      have hz_q₀ : z ∈ dyadicCube q₀ := ⟨⟨(div_le_iff₀ h2_pos).mpr (Int.floor_le _),
          (lt_div_iff₀ h2_pos).mpr (Int.lt_floor_add_one _)⟩,
        ⟨(div_le_iff₀ h2_pos).mpr (Int.floor_le _),
          (lt_div_iff₀ h2_pos).mpr (Int.lt_floor_add_one _)⟩⟩
      refine mem_iUnion₂.mpr ⟨q₀, ⟨hq₀_sub, fun m hm i' j' hsub_m hU_m => ?_⟩, hz_q₀⟩
      have hzm : z ∈ dyadicCube (m, i', j') := hsub_m hz_q₀
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hi' : i' = ⌊z.1 * (2 : ℝ) ^ m⌋ := by
        symm; rw [Int.floor_eq_iff]
        exact ⟨(div_le_iff₀ h2m_pos).mp hzm.1.1, (lt_div_iff₀ h2m_pos).mp hzm.1.2⟩
      have hj' : j' = ⌊z.2 * (2 : ℝ) ^ m⌋ := by
        symm; rw [Int.floor_eq_iff]
        exact ⟨(div_le_iff₀ h2m_pos).mp hzm.2.1, (lt_div_iff₀ h2m_pos).mp hzm.2.2⟩
      subst hi' hj'
      exact Nat.find_min hex hm hU_m
    have hdisj : Pairwise (Disjoint on fun q : MaxC => dyadicCube q.1) := by
      rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hne
      change Disjoint (dyadicCube q₁) (dyadicCube q₂)
      rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
      · rcases dyadicCube_subset_or_disjoint hlt.le with hsub | hdisj
        · exact False.elim (hq₂.2 q₁.1 hlt q₁.2.1 q₁.2.2 hsub hq₁.1)
        · exact hdisj.symm
      · rcases dyadicCube_subset_or_disjoint heq.le with hsub | hdisj
        · exfalso
          have hq1_ne : q₁ ≠ q₂ := fun h => hne (Subtype.ext h)
          have h2_pos : (0 : ℝ) < (2 : ℝ) ^ q₁.1 := by positivity
          have hz_mem : ((q₂.2.1 : ℝ) / (2 : ℝ) ^ q₂.1, (q₂.2.2 : ℝ) / (2 : ℝ) ^ q₂.1) ∈ dyadicCube q₁ :=
            hsub ⟨⟨le_rfl, div_lt_div_of_pos_right (by linarith) (by positivity)⟩,
              ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (by positivity)⟩⟩
          rw [← heq] at hz_mem
          have h1 : q₁.2.1 ≤ q₂.2.1 ∧ q₂.2.1 < q₁.2.1 + 1 := by
            have ha : (q₁.2.1 : ℝ) ≤ (q₂.2.1 : ℝ) := (div_le_div_iff_of_pos_right h2_pos).mp hz_mem.1.1
            have hb : (q₂.2.1 : ℝ) < (q₁.2.1 : ℝ) + 1 := (div_lt_div_iff_of_pos_right h2_pos).mp hz_mem.1.2
            exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
          have h2 : q₁.2.2 ≤ q₂.2.2 ∧ q₂.2.2 < q₁.2.2 + 1 := by
            have ha : (q₁.2.2 : ℝ) ≤ (q₂.2.2 : ℝ) := (div_le_div_iff_of_pos_right h2_pos).mp hz_mem.2.1
            have hb : (q₂.2.2 : ℝ) < (q₁.2.2 : ℝ) + 1 := (div_lt_div_iff_of_pos_right h2_pos).mp hz_mem.2.2
            exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
          exact hq1_ne (Prod.ext heq (Prod.ext (by omega) (by omega)))
        · exact hdisj.symm
      · rcases dyadicCube_subset_or_disjoint hgt.le with hsub | hdisj
        · exact False.elim (hq₁.2 q₂.1 hgt q₂.2.1 q₂.2.2 hsub hq₂.1)
        · exact hdisj
    have himg_cube : ∀ q : ℕ × ℤ × ℤ,
        (volume : Measure (ℝ × ℝ)) (gExt '' dyadicCube q) ≤
          ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * volume (dyadicCube q) := fun q => by
      let c : ℝ × ℝ := ((q.2.1 : ℝ) / (2 : ℝ) ^ q.1, (q.2.2 : ℝ) / (2 : ℝ) ^ q.1)
      have hsub : gExt '' dyadicCube q ⊆ closedBall (gExt c) ((K : ℝ) * ((2 : ℝ) ^ q.1)⁻¹) := by
        rintro _ ⟨w, hw, rfl⟩
        rw [mem_closedBall]
        have hdist := (lipschitzWith_iff_dist_le_mul.mp hgExt_lip) w c
        have hwc : dist w c ≤ ((2 : ℝ) ^ q.1)⁻¹ := by
          have h2_pos : (0 : ℝ) < (2 : ℝ) ^ q.1 := by positivity
          rw [dist_eq_norm, Prod.norm_def, max_le_iff]
          have h1 : (((q.2.1 : ℝ) + 1) / (2 : ℝ) ^ q.1) - ((q.2.1 : ℝ) / (2 : ℝ) ^ q.1) = ((2 : ℝ) ^ q.1)⁻¹ := by
            field_simp [h2_pos.ne']; ring
          have h2 : (((q.2.2 : ℝ) + 1) / (2 : ℝ) ^ q.1) - ((q.2.2 : ℝ) / (2 : ℝ) ^ q.1) = ((2 : ℝ) ^ q.1)⁻¹ := by
            field_simp [h2_pos.ne']; ring
          constructor
          · rw [Prod.fst_sub, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.1.1)]; linarith [hw.1.2, h1]
          · rw [Prod.snd_sub, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.2.1)]; linarith [hw.2.2, h2]
        exact hdist.trans (mul_le_mul_of_nonneg_left hwc K.coe_nonneg)
      calc (volume : Measure (ℝ × ℝ)) (gExt '' dyadicCube q)
          ≤ volume (closedBall (gExt c) ((K : ℝ) * ((2 : ℝ) ^ q.1)⁻¹)) := measure_mono hsub
        _ = ENNReal.ofReal ((2 * ((K : ℝ) * ((2 : ℝ) ^ q.1)⁻¹)) ^ 2) :=
            volume_closedBall_prod (gExt c) (by positivity)
        _ = ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * ENNReal.ofReal (((2 : ℝ) ^ q.1)⁻¹ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ = ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * volume (dyadicCube q) := by
            rw [volume_dyadicCube]
    have hsum_U : (∑' q : MaxC, (volume : Measure (ℝ × ℝ)) (dyadicCube q.1)) ≤ volume U := by
      rw [← measure_iUnion hdisj (fun q => measurableSet_dyadicCube q.1)]
      exact measure_mono (iUnion_subset fun q => q.2.1)
    have hsub_img : gExt '' T ⊆ ⋃ q : MaxC, gExt '' dyadicCube q.1 := by
      rintro _ ⟨z, hzT, rfl⟩
      obtain ⟨q, hqM, hzq⟩ := mem_iUnion₂.mp (hcov (hTU hzT))
      exact mem_iUnion.mpr ⟨⟨q, hqM⟩, z, hzq, rfl⟩
    calc (volume : Measure (ℝ × ℝ)) (gExt '' T)
        ≤ volume (⋃ q : MaxC, gExt '' dyadicCube q.1) := measure_mono hsub_img
      _ ≤ ∑' q : MaxC, volume (gExt '' dyadicCube q.1) := measure_iUnion_le _
      _ ≤ ∑' q : MaxC, ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * volume (dyadicCube q.1) :=
          ENNReal.tsum_le_tsum fun q => himg_cube q.1
      _ = ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * ∑' q : MaxC, volume (dyadicCube q.1) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * volume U := mul_le_mul_of_nonneg_left hsum_U (by simp)
      _ ≤ ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * ε := mul_le_mul_of_nonneg_left hU_lt.le (by simp)
  by_contra hne0
  let C_fac : ℝ := (2 * (K : ℝ)) ^ 2 + 1
  have hC_pos : 0 < C_fac := by positivity
  have hle_all : ∀ n : ℕ, (volume : Measure (ℝ × ℝ)) (gExt '' T) ≤
      ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * ENNReal.ofReal (1 / (C_fac * ((n : ℝ) + 1))) := fun n =>
    hbound _ (ENNReal.ofReal_pos.mpr (by positivity))
  have htend : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((2 * (K : ℝ)) ^ 2) * ENNReal.ofReal (1 / (C_fac * ((n : ℝ) + 1))))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ((2 * (K : ℝ)) ^ 2) * (1 / (C_fac * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (C_fac * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact Tendsto.const_mul_atTop hC_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [mul_zero] using h1.const_mul ((2 * (K : ℝ)) ^ 2)
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rw [ENNReal.ofReal_zero] at hof
    exact hof.congr fun n => ENNReal.ofReal_mul (by positivity)
  have hle0 : (volume : Measure (ℝ × ℝ)) (gExt '' T) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle_all)
  exact hne0 (le_antisymm hle0 (by simp))

/-- Pullback of a `volume`-null set along a lower-Lipschitz map on `E ⊆ ℝ × ℝ` is `volume`-null. -/
lemma volume_preimage_eq_zero_of_bilipschitzOn {c : ℝ} (hc : 0 < c) {f : (ℝ × ℝ) → (ℝ × ℝ)}
    {E N : Set (ℝ × ℝ)}
    (hlow : ∀ z ∈ E, ∀ z' ∈ E, c * ‖z' - z‖ ≤ ‖f z' - f z‖)
    (hN : (volume : Measure (ℝ × ℝ)) N = 0) :
    (volume : Measure (ℝ × ℝ)) { z ∈ E | f z ∈ N } = 0 := by
  let S : Set (ℝ × ℝ) := { z ∈ E | f z ∈ N }
  let T : Set (ℝ × ℝ) := f '' S
  have hT_null : (volume : Measure (ℝ × ℝ)) T = 0 :=
    measure_mono_null (by rintro _ ⟨z, ⟨_, hfz⟩, rfl⟩; exact hfz) hN
  let g : (ℝ × ℝ) → (ℝ × ℝ) := fun w => if h : w ∈ T then Classical.choose h else (0, 0)
  have hg_inv : ∀ z ∈ S, g (f z) = z := fun z hzS => by
    have hmem : f z ∈ T := ⟨z, hzS, rfl⟩
    simp only [g, hmem, ↓reduceDIte]
    have hch := Classical.choose_spec hmem
    have h0 := hlow z hzS.1 (Classical.choose hmem) hch.1.1
    rw [hch.2, sub_self, norm_zero] at h0
    have hn0 : ‖Classical.choose hmem - z‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  let K_inv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have hg_lip : LipschitzOnWith K_inv g T := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    rw [hg_inv z₁ hz₁, hg_inv z₂ hz₂, dist_eq_norm, dist_eq_norm]
    have h1 := hlow z₂ hz₂.1 z₁ hz₁.1
    change ‖z₁ - z₂‖ ≤ c⁻¹ * ‖f z₁ - f z₂‖
    rw [inv_mul_eq_div, le_div_iff₀' hc]
    exact h1
  have hS_sub : S ⊆ g '' T := fun z hzS => ⟨f z, ⟨z, hzS, rfl⟩, hg_inv z hzS⟩
  exact measure_mono_null hS_sub (volume_image_eq_zero_of_lipschitzOn hg_lip hT_null)

/-! ### 2. Cauchy power-series coefficient-by-coefficient Rademacher theorem -/

/-- Operator norm bound for `HasFDerivWithinAt` at a Lebesgue density point of `E`. -/
lemma fderivWithin_norm_le_of_lipschitzOn_density {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℝ} (_hK : 0 ≤ K) {f : (ℝ × ℝ) → F} {L : (ℝ × ℝ) →L[ℝ] F} {E : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hlip : ∀ w ∈ E, ‖f w - f z‖ ≤ K * ‖w - z‖)
    (hfd : HasFDerivWithinAt f L E z) (hd : IsDensityPoint E z) (v : ℝ × ℝ) :
    ‖L v‖ ≤ K * ‖v‖ := by
  by_contra hgt
  push Not at hgt
  let δ := (‖L v‖ - K * ‖v‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hseq : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < ((n : ℝ) + 1)⁻¹ ∧
      (E ∩ closedBall (z + r • v) (((n : ℝ) + 1)⁻¹ * r)).Nonempty := fun n => by
    have hev := (exists_mem_closedBall_of_isDensityPoint hd v (ε := ((n : ℝ) + 1)⁻¹) (by positivity)).and
      ((eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => hr).and
        (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))))
    obtain ⟨r, hne, hr0, hrlt⟩ := hev.exists
    exact ⟨r, hr0, hrlt, hne⟩
  choose r hr0 hrlt hne using hseq
  choose w hwE hwB using hne
  have hw_tend : Tendsto w atTop (𝓝[E] z) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hwE⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hC_pos : 0 < ‖v‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hC_pos)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hB := mem_closedBall.mp (hwB n); rw [dist_eq_norm] at hB
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc ‖w n - z‖ = ‖(w n - (z + r n • v)) + r n • v‖ := by congr 1; abel
      _ ≤ ‖w n - (z + r n • v)‖ + ‖r n • v‖ := norm_add_le _ _
      _ ≤ ((n : ℝ) + 1)⁻¹ * r n + r n * ‖v‖ := by
        gcongr; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 n)]
      _ ≤ 1 * r n + r n * ‖v‖ := by gcongr; exact (hr0 n).le
      _ = (‖v‖ + 1) * r n := by ring
      _ < (‖v‖ + 1) * ((n : ℝ) + 1)⁻¹ := mul_lt_mul_of_pos_left (hrlt n) hC_pos
      _ ≤ (‖v‖ + 1) * ((N : ℝ) + 1)⁻¹ := by gcongr
      _ < (‖v‖ + 1) * (ε / (‖v‖ + 1)) := mul_lt_mul_of_pos_left (by rwa [← one_div]) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hdir_tend : Tendsto (fun n => (r n)⁻¹ • (w n - z)) atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hB := mem_closedBall.mp (hwB n); rw [dist_eq_norm] at hB
    have heq : (r n)⁻¹ • (w n - z) - v = (r n)⁻¹ • (w n - (z + r n • v)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hr0 n).ne', one_smul]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr0 n))]
    calc (r n)⁻¹ * ‖w n - (z + r n • v)‖
        ≤ (r n)⁻¹ * (((n : ℝ) + 1)⁻¹ * r n) := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (hr0 n).le)
      _ = ((n : ℝ) + 1)⁻¹ := by field_simp [(hr0 n).ne']
      _ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
      _ < ε := by rwa [← one_div]
  have hquo_tend : Tendsto (fun n => (r n)⁻¹ • (f (w n) - f z)) atTop (𝓝 (L v)) := by
    have hlo := hfd.isLittleO.bound (show (0 : ℝ) < 1 by norm_num)
    -- Use `HasFDerivWithinAt` definition via `isLittleO.tendsto_div_nhds_zero`
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hL_tend := (L.continuous.tendsto v).comp hdir_tend
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hL_tend) (ε / 2) (half_pos hε)
    have hC_pos : 0 < ‖v‖ + 1 := by positivity
    have hlo' := hw_tend.eventually (hfd.isLittleO.bound (show (0 : ℝ) < ε / (2 * (‖v‖ + 1)) by positivity))
    rw [Filter.eventually_atTop] at hlo'
    obtain ⟨N₂, hN₂⟩ := hlo'
    have hnorm_tend := (continuous_norm.tendsto v).comp hdir_tend
    obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hnorm_tend) 1 zero_lt_one
    refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have h1 : ‖L ((r n)⁻¹ • (w n - z)) - L v‖ < ε / 2 := by simpa [dist_eq_norm] using hN₁ n hn1
    have h2 : ‖f (w n) - f z - L (w n - z)‖ ≤ ε / (2 * (‖v‖ + 1)) * ‖w n - z‖ := hN₂ n hn2
    have h3 : ‖(r n)⁻¹ • (w n - z)‖ < ‖v‖ + 1 := by
      have := hN₃ n hn3; dsimp only [Function.comp_apply] at this; rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    rw [dist_eq_norm]
    have hsplit : (r n)⁻¹ • (f (w n) - f z) - L v =
        (r n)⁻¹ • (f (w n) - f z - L (w n - z)) + (L ((r n)⁻¹ • (w n - z)) - L v) := by
      rw [smul_sub, smul_sub, smul_sub, map_smul]; abel
    rw [hsplit]
    have h4 : ‖(r n)⁻¹ • (f (w n) - f z - L (w n - z))‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr0 n))]
      calc (r n)⁻¹ * ‖f (w n) - f z - L (w n - z)‖
          ≤ (r n)⁻¹ * (ε / (2 * (‖v‖ + 1)) * ‖w n - z‖) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (hr0 n).le)
        _ = ε / (2 * (‖v‖ + 1)) * ((r n)⁻¹ * ‖w n - z‖) := by ring
        _ = ε / (2 * (‖v‖ + 1)) * ‖(r n)⁻¹ • (w n - z)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr0 n))]
        _ < ε / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_left h3 (by positivity)
        _ = ε / 2 := by field_simp [hC_pos.ne']
    calc ‖(r n)⁻¹ • (f (w n) - f z - L (w n - z)) + (L ((r n)⁻¹ • (w n - z)) - L v)‖
        ≤ ‖(r n)⁻¹ • (f (w n) - f z - L (w n - z))‖ + ‖L ((r n)⁻¹ • (w n - z)) - L v‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h4 h1
      _ = ε := add_halves ε
  have hle_lim : ‖L v‖ ≤ K * ‖v‖ := by
    have h_lhs := (continuous_norm.tendsto (L v)).comp hquo_tend
    have h_rhs := ((continuous_norm.tendsto v).comp hdir_tend).const_mul K
    refine le_of_tendsto_of_tendsto' h_lhs h_rhs fun n => ?_
    dsimp only [Function.comp_apply]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr0 n))]
    calc (r n)⁻¹ * ‖f (w n) - f z‖ ≤ (r n)⁻¹ * (K * ‖w n - z‖) :=
          mul_le_mul_of_nonneg_left (hlip (w n) (hwE n)) (inv_nonneg.mpr (hr0 n).le)
      _ = K * ((r n)⁻¹ * ‖w n - z‖) := by ring
  linarith

/-- A complex power series `∑' k, ζ ^ k * a k` with `‖a k‖ ≤ M / r₁ ^ k` is holomorphic on `ball 0 r₁`. -/
private lemma differentiableOn_powerSeries_C {r₁ M : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M)
    {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ M / r₁ ^ k) :
    DifferentiableOn ℂ (fun ζ : ℂ => ∑' k : ℕ, ζ ^ k * a k) (ball (0 : ℂ) r₁) := by
  intro w₀ hw₀
  have hw₀_lt : ‖w₀‖ < r₁ := mem_ball_zero_iff.mp hw₀
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hw₀_lt
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg w₀) hρ_gt
  let ρ_nn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hfps : HasFPowerSeriesOnBall (fun ζ : ℂ => ∑' k : ℕ, ζ ^ k * a k) p 0 (ρ_nn : ℝ≥0∞) :=
    { r_le := FormalMultilinearSeries.le_radius_of_bound p M fun k => by
        have hnp : ‖p k‖ ≤ ‖a k‖ := by
          refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
          simp [p, norm_prod, mul_comm]
        have hρ_val : (ρ_nn : ℝ) = ρ := rfl
        rw [hρ_val]
        calc ‖p k‖ * ρ ^ k ≤ (M / r₁ ^ k) * ρ ^ k :=
              mul_le_mul_of_nonneg_right (hnp.trans (ha k)) (by positivity)
          _ = M * (ρ / r₁) ^ k := by rw [div_pow]; ring
          _ ≤ M := mul_le_of_le_one_right hM (pow_le_one₀ (by positivity) (div_le_one_of_le₀ hρ_lt.le hr₁.le))
      r_pos := ENNReal.coe_pos.2 (show (0 : ℝ≥0) < ρ_nn from hρ_pos)
      hasSum := fun {w} hw => by
        have hw_lt : ‖w‖ < ρ := by
          have hρ_eq : (ρ_nn : ℝ≥0∞) = ENNReal.ofReal ρ := (ENNReal.ofReal_eq_coe_nnreal hρ_pos.le).symm
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, hρ_eq] at hw
          exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hw
        have hsumm : Summable (fun k : ℕ => w ^ k * a k) := by
          refine Summable.of_norm_bounded (g := fun k => M * (ρ / r₁) ^ k)
            ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr₁).mpr hρ_lt)).mul_left M) fun k => ?_
          rw [norm_mul, norm_pow]
          calc ‖w‖ ^ k * ‖a k‖ ≤ ρ ^ k * (M / r₁ ^ k) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw_lt.le k) (ha k) (norm_nonneg _) (by positivity)
            _ = M * (ρ / r₁) ^ k := by rw [div_pow]; ring
        rw [zero_add]
        exact hsumm.hasSum.congr_fun fun k => by
          simp [p, Finset.prod_const, mul_comm] }
  have hw₀_eb : w₀ ∈ Metric.eball (0 : ℂ) (ρ_nn : ℝ≥0∞) := by
    have hρ_eq : (ρ_nn : ℝ≥0∞) = ENNReal.ofReal ρ := (ENNReal.ofReal_eq_coe_nnreal hρ_pos.le).symm
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, hρ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ_gt
  exact (hfps.analyticAt_of_mem hw₀_eb).differentiableAt.differentiableWithinAt

/-- Cauchy power-series coefficient-by-coefficient Rademacher theorem for `Φ : (ℝ × ℝ) → ℂ → ℂ`. -/
lemma ae_analytic_fderivWithin_of_lip_holo_C {E : Set (ℝ × ℝ)} {Φ : (ℝ × ℝ) → ℂ → ℂ}
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hholo : ∀ z ∈ E, DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) r))
    (hlip : ∀ z ∈ E, ∀ z' ∈ E, ∀ ζ ∈ ball (0 : ℂ) r, ‖Φ z' ζ - Φ z ζ‖ ≤ M * ‖z' - z‖) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∈ E →
      ∃ A₁ A₂ : ℂ → ℂ,
        DifferentiableOn ℂ A₁ (ball (0 : ℂ) (3 * r / 4)) ∧
        DifferentiableOn ℂ A₂ (ball (0 : ℂ) (3 * r / 4)) ∧
        ∀ ζ ∈ closedBall (0 : ℂ) (r / 2),
          HasFDerivWithinAt (fun w => Φ w ζ)
            (A₁ ζ • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
             A₂ ζ • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) E z := by
  let r₁ : ℝ := 3 * r / 4
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hrr : r₁ < r := by dsimp [r₁]; linarith
  -- `k`-th Taylor coefficient `c k z = (k!)⁻¹ * iteratedDeriv k (Φ z) 0`
  let c : ℕ → (ℝ × ℝ) → ℂ := fun k z => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (Φ z) 0
  have hiter_sub : ∀ k : ℕ, ∀ z ∈ E, ∀ z' ∈ E,
      iteratedDeriv k (Φ z' - Φ z) 0 =
        iteratedDeriv k (Φ z') 0 - iteratedDeriv k (Φ z) 0 := fun k z hz z' hz' => by
    have hcd1 : ContDiffAt ℂ k (Φ z') 0 :=
      ((hholo z' hz').contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    have hcd2 : ContDiffAt ℂ k (Φ z) 0 :=
      ((hholo z hz).contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    exact iteratedDeriv_sub hcd1 hcd2
  have hc_lip : ∀ k : ℕ, ∀ z ∈ E, ∀ z' ∈ E, ‖c k z' - c k z‖ ≤ (M / r₁ ^ k) * ‖z' - z‖ := by
    intro k z hz z' hz'
    have hcauchy := (cauchy_coeff_bound_and_series hr₁ hrr
      ((hholo z' hz').sub (hholo z hz)) (hlip z hz z' hz')).1 k
    have hdiff_eq : c k z' - c k z = ((k.factorial : ℂ)⁻¹) • iteratedDeriv k (Φ z' - Φ z) 0 := by
      rw [hiter_sub k z hz z' hz', smul_eq_mul, mul_sub]
    rw [hdiff_eq]
    calc ‖((k.factorial : ℂ)⁻¹) • iteratedDeriv k (Φ z' - Φ z) 0‖
        ≤ (M * ‖z' - z‖) / r₁ ^ k := hcauchy
      _ = (M / r₁ ^ k) * ‖z' - z‖ := by ring
  -- Apply Rademacher to every `c k` and intersect with Lebesgue density points of `E`
  have hdens_vol : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∈ E → IsDensityPoint E z := by
    obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_isDensityPoint E))
    rw [Measure.restrict_apply hSm] at hS0
    have hnull : (volume : Measure (ℝ × ℝ)) { z | z ∈ E ∧ ¬ IsDensityPoint E z } = 0 :=
      measure_mono_null (s := { z | z ∈ E ∧ ¬ IsDensityPoint E z }) (t := S ∩ E)
        (fun z ⟨hzE, hnot⟩ => ⟨hsub hnot, hzE⟩) hS0
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz hzE
    by_contra hnot; exact hz ⟨hzE, hnot⟩
  have hrad_all : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      ∀ k : ℕ, z ∈ E → DifferentiableWithinAt ℝ (c k) E z := by
    refine ae_all_iff.mpr fun k => ?_
    let K_k : ℝ≥0 := ⟨M / r₁ ^ k, by positivity⟩
    have hlip_k : LipschitzOnWith K_k (c k) E := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro z' hz' z hz
      rw [dist_eq_norm, dist_eq_norm]
      exact hc_lip k z hz z' hz'
    exact hlip_k.ae_differentiableWithinAt_of_mem
  filter_upwards [hdens_vol, hrad_all] with z hd_imp hdiff_imp hzE
  have hd : IsDensityPoint E z := hd_imp hzE
  have hdiff : ∀ k : ℕ, DifferentiableWithinAt ℝ (c k) E z := fun k => hdiff_imp k hzE
  let L_k : ℕ → (ℝ × ℝ) →L[ℝ] ℂ := fun k => fderivWithin ℝ (c k) E z
  have hL_fd : ∀ k, HasFDerivWithinAt (c k) (L_k k) E z := fun k => (hdiff k).hasFDerivWithinAt
  have hL_bd : ∀ k (v : ℝ × ℝ), ‖L_k k v‖ ≤ (M / r₁ ^ k) * ‖v‖ := fun k v =>
    fderivWithin_norm_le_of_lipschitzOn_density (by positivity) (fun w hw => hc_lip k z hzE w hw) (hL_fd k) hd v
  let A₁ : ℂ → ℂ := fun ζ => ∑' k : ℕ, ζ ^ k * L_k k (1, 0)
  let A₂ : ℂ → ℂ := fun ζ => ∑' k : ℕ, ζ ^ k * L_k k (0, 1)
  have hA1_bd : ∀ k, ‖L_k k (1, 0)‖ ≤ M / r₁ ^ k := fun k => by
    simpa [Prod.norm_def] using hL_bd k (1, 0)
  have hA2_bd : ∀ k, ‖L_k k (0, 1)‖ ≤ M / r₁ ^ k := fun k => by
    simpa [Prod.norm_def] using hL_bd k (0, 1)
  refine ⟨A₁, A₂, differentiableOn_powerSeries_C hr₁ hM hA1_bd,
    differentiableOn_powerSeries_C hr₁ hM hA2_bd, fun ζ hζ => ?_⟩
  let L_ζ : (ℝ × ℝ) →L[ℝ] ℂ :=
    A₁ ζ • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    A₂ ζ • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hζ_norm : ‖ζ‖ ≤ r / 2 := mem_closedBall_zero_iff.mp hζ
  have hζ_ball : ζ ∈ ball (0 : ℂ) r₁ := mem_ball_zero_iff.mpr (lt_of_le_of_lt hζ_norm (by dsimp [r₁]; linarith))
  have hrat : (r / 2) / r₁ = 2 / 3 := by dsimp [r₁]; field_simp [hr.ne']; ring
  have hpow_alg : ∀ (a : ℝ) (k : ℕ), (r / 2) ^ k * (a / r₁ ^ k) = a * ((2 : ℝ) / 3) ^ k := fun a k => by
    have h1 : (r / 2) ^ k / r₁ ^ k = ((r / 2) / r₁) ^ k := (div_pow (r / 2) r₁ k).symm
    calc (r / 2) ^ k * (a / r₁ ^ k) = a * ((r / 2) ^ k / r₁ ^ k) := by ring
      _ = a * ((r / 2) / r₁) ^ k := by rw [h1]
      _ = a * ((2 : ℝ) / 3) ^ k := by rw [hrat]
  have hL_sum : ∀ v : ℝ × ℝ, HasSum (fun k : ℕ => ζ ^ k * L_k k v) (L_ζ v) := fun v => by
    have h1 : HasSum (fun k : ℕ => ζ ^ k * L_k k (1, 0)) (A₁ ζ) := by
      refine (Summable.of_norm_bounded (g := fun k => M * ((2 : ℝ) / 3) ^ k)
        ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M) fun k => ?_).hasSum
      rw [norm_mul, norm_pow]
      calc ‖ζ‖ ^ k * ‖L_k k (1, 0)‖ ≤ (r / 2) ^ k * (M / r₁ ^ k) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg ζ) hζ_norm k) (hA1_bd k) (norm_nonneg _) (by positivity)
        _ = M * ((2 : ℝ) / 3) ^ k := hpow_alg M k
    have h2 : HasSum (fun k : ℕ => ζ ^ k * L_k k (0, 1)) (A₂ ζ) := by
      refine (Summable.of_norm_bounded (g := fun k => M * ((2 : ℝ) / 3) ^ k)
        ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M) fun k => ?_).hasSum
      rw [norm_mul, norm_pow]
      calc ‖ζ‖ ^ k * ‖L_k k (0, 1)‖ ≤ (r / 2) ^ k * (M / r₁ ^ k) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg ζ) hζ_norm k) (hA2_bd k) (norm_nonneg _) (by positivity)
        _ = M * ((2 : ℝ) / 3) ^ k := hpow_alg M k
    have hcomb := (h1.mul_right (v.1 : ℂ)).add (h2.mul_right (v.2 : ℂ))
    have hfun : (fun k : ℕ => ζ ^ k * L_k k (1, 0) * (v.1 : ℂ) + ζ ^ k * L_k k (0, 1) * (v.2 : ℂ)) =
        (fun k : ℕ => ζ ^ k * L_k k v) := funext fun k => by
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hLk : L_k k v = v.1 • L_k k (1, 0) + v.2 • L_k k (0, 1) := by
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
      rw [hLk]; simp only [Complex.real_smul]; ring
    rw [hfun] at hcomb
    convert hcomb using 1
    simp [L_ζ, smul_eq_mul, mul_comm]
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have htail_lim : Tendsto (fun N : ℕ => 6 * M * ((2 : ℝ) / 3) ^ N) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ) / 3 < 1)).const_mul (6 * M)
  obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  have hhead : ∀ k : Fin N, ∀ᶠ w in 𝓝[E] z,
      ‖ζ ^ k.val * (c k.val w - c k.val z - L_k k.val (w - z))‖ ≤
        (ε / (2 * ((N : ℝ) + 1))) * ‖w - z‖ := fun k => by
    have hfactor : 0 < ‖ζ‖ ^ k.val + 1 := by positivity
    have hlo := (hasFDerivWithinAt_iff_isLittleO.mp (hL_fd k.val)).bound
      (show (0 : ℝ) < ε / (2 * ((N : ℝ) + 1) * (‖ζ‖ ^ k.val + 1)) by positivity)
    filter_upwards [hlo] with w hw
    rw [norm_mul, norm_pow]
    calc ‖ζ‖ ^ k.val * ‖c k.val w - c k.val z - L_k k.val (w - z)‖
        ≤ (‖ζ‖ ^ k.val + 1) * (ε / (2 * ((N : ℝ) + 1) * (‖ζ‖ ^ k.val + 1)) * ‖w - z‖) :=
          mul_le_mul (by linarith) hw (norm_nonneg _) hfactor.le
      _ = (ε / (2 * ((N : ℝ) + 1))) * ‖w - z‖ := by field_simp [hfactor.ne']
  have hall_head : ∀ᶠ w in 𝓝[E] z, ∀ k : Fin N,
      ‖ζ ^ k.val * (c k.val w - c k.val z - L_k k.val (w - z))‖ ≤
        (ε / (2 * ((N : ℝ) + 1))) * ‖w - z‖ :=
    Filter.eventually_all.mpr hhead
  filter_upwards [hall_head, self_mem_nhdsWithin] with w hw_head hwE
  -- Power series expansion of `(Φ w ζ - Φ z ζ) - L_ζ (w - z)`
  have hΦ_diff : HasSum (fun k : ℕ => ζ ^ k * (c k w - c k z)) (Φ w ζ - Φ z ζ) := by
    have hs := (cauchy_coeff_bound_and_series hr₁ hrr
      ((hholo w hwE).sub (hholo z hzE)) (hlip z hzE w hwE)).2 ζ hζ_ball
    refine hs.congr_fun fun k => ?_
    rw [hiter_sub k z hzE w hwE, smul_eq_mul, smul_eq_mul, mul_sub]
    dsimp only [c]; ring
  have hrem_sum : HasSum (fun k : ℕ => ζ ^ k * (c k w - c k z - L_k k (w - z)))
      (Φ w ζ - Φ z ζ - L_ζ (w - z)) := by
    refine (hΦ_diff.sub (hL_sum (w - z))).congr_fun fun k => by ring
  let term : ℕ → ℂ := fun k => ζ ^ k * (c k w - c k z - L_k k (w - z))
  have hterm_bd : ∀ k : ℕ, ‖term k‖ ≤ (2 * M * ‖w - z‖) * ((2 : ℝ) / 3) ^ k := fun k => by
    dsimp only [term]
    rw [norm_mul, norm_pow]
    have hdiff_bd : ‖c k w - c k z - L_k k (w - z)‖ ≤ (2 * M / r₁ ^ k) * ‖w - z‖ :=
      calc ‖c k w - c k z - L_k k (w - z)‖
          ≤ ‖c k w - c k z‖ + ‖L_k k (w - z)‖ := norm_sub_le _ _
        _ ≤ (M / r₁ ^ k) * ‖w - z‖ + (M / r₁ ^ k) * ‖w - z‖ := add_le_add (hc_lip k z hzE w hwE) (hL_bd k (w - z))
        _ = (2 * M / r₁ ^ k) * ‖w - z‖ := by ring
    calc ‖ζ‖ ^ k * ‖c k w - c k z - L_k k (w - z)‖
        ≤ (r / 2) ^ k * ((2 * M / r₁ ^ k) * ‖w - z‖) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg ζ) hζ_norm k) hdiff_bd (norm_nonneg _) (by positivity)
      _ = ((r / 2) ^ k * (2 * M / r₁ ^ k)) * ‖w - z‖ := by ring
      _ = (2 * M * ((2 : ℝ) / 3) ^ k) * ‖w - z‖ := by rw [hpow_alg (2 * M) k]
      _ = (2 * M * ‖w - z‖) * ((2 : ℝ) / 3) ^ k := by ring
  have hnorm_summ : Summable (fun k : ℕ => ‖term k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (2 * M * ‖w - z‖))
  have hnorm_le : ‖Φ w ζ - Φ z ζ - L_ζ (w - z)‖ ≤ ∑' k : ℕ, ‖term k‖ := by
    rw [← hrem_sum.tsum_eq]; exact norm_tsum_le_tsum_norm hnorm_summ
  rw [← hnorm_summ.sum_add_tsum_nat_add N] at hnorm_le
  have hhead_sum : ∑ k ∈ Finset.range N, ‖term k‖ ≤ (ε / 2) * ‖w - z‖ := by
    calc ∑ k ∈ Finset.range N, ‖term k‖
        ≤ ∑ _k ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) * ‖w - z‖ :=
          Finset.sum_le_sum fun k hk => hw_head ⟨k, Finset.mem_range.mp hk⟩
      _ = (N : ℝ) * ((ε / (2 * ((N : ℝ) + 1))) * ‖w - z‖) := by simp
      _ ≤ ((N : ℝ) + 1) * ((ε / (2 * ((N : ℝ) + 1))) * ‖w - z‖) := by gcongr; linarith
      _ = (ε / 2) * ‖w - z‖ := by
          have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          field_simp [hNp.ne']
  have htail_sum : ∑' k : ℕ, ‖term (k + N)‖ ≤ (ε / 2) * ‖w - z‖ := by
    have hgeom : Summable (fun k : ℕ => (2 * M * ‖w - z‖ * ((2 : ℝ) / 3) ^ N) * ((2 : ℝ) / 3) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hle_t : ∑' k : ℕ, ‖term (k + N)‖ ≤
        ∑' k : ℕ, (2 * M * ‖w - z‖ * ((2 : ℝ) / 3) ^ N) * ((2 : ℝ) / 3) ^ k :=
      (hnorm_summ.comp_injective (add_left_injective N)).tsum_le_tsum (fun k => by
        calc ‖term (k + N)‖ ≤ (2 * M * ‖w - z‖) * ((2 : ℝ) / 3) ^ (k + N) := hterm_bd (k + N)
          _ = (2 * M * ‖w - z‖ * ((2 : ℝ) / 3) ^ N) * ((2 : ℝ) / 3) ^ k := by rw [pow_add]; ring) hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hle_t
    have hsimp : (2 * M * ‖w - z‖ * ((2 : ℝ) / 3) ^ N) * (1 - (2 : ℝ) / 3)⁻¹ =
        (6 * M * ((2 : ℝ) / 3) ^ N) * ‖w - z‖ := by ring
    rw [hsimp] at hle_t
    exact hle_t.trans (mul_le_mul_of_nonneg_right hN.le (norm_nonneg _))
  linarith

/-- Vector-valued (`ℂ × ℂ`) Cauchy-Rademacher theorem giving real-analytic `2 × 2` matrix
base differentials `D_mat` on `Ioo (-r / 2) (r / 2)`. -/
lemma ae_analytic_fderivWithin_of_lip_holo_C2 {E : Set (ℝ × ℝ)} {Φ : (ℝ × ℝ) → ℂ → ℂ × ℂ}
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hholo : ∀ z ∈ E, DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) r))
    (hlip : ∀ z ∈ E, ∀ z' ∈ E, ∀ ζ ∈ ball (0 : ℂ) r, ‖Φ z' ζ - Φ z ζ‖ ≤ M * ‖z' - z‖) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∈ E →
      ∃ D_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D_mat t i j) (Ioo (-r / 2) (r / 2))) ∧
        (∀ t ∈ Ioo (-r / 2) (r / 2),
          HasFDerivWithinAt (fun w => re2 (Φ w (t : ℂ))) (matToCLM (D_mat t)) E z) := by
  have h1 := ae_analytic_fderivWithin_of_lip_holo_C (E := E) (Φ := fun z ζ => (Φ z ζ).1) hr hM
    (fun z hz => (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn (hholo z hz))
    (fun z hz z' hz' ζ hζ => (le_max_left _ _).trans (hlip z hz z' hz' ζ hζ))
  have h2 := ae_analytic_fderivWithin_of_lip_holo_C (E := E) (Φ := fun z ζ => (Φ z ζ).2) hr hM
    (fun z hz => (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn (hholo z hz))
    (fun z hz z' hz' ζ hζ => (le_max_right _ _).trans (hlip z hz z' hz' ζ hζ))
  filter_upwards [h1, h2] with z hz1 hz2 hzE
  obtain ⟨A₁₁, A₁₂, hA11, hA12, hfd1⟩ := hz1 hzE
  obtain ⟨A₂₁, A₂₂, hA21, hA22, hfd2⟩ := hz2 hzE
  let D_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    !![(A₁₁ (t : ℂ)).re, (A₁₂ (t : ℂ)).re; (A₂₁ (t : ℂ)).re, (A₂₂ (t : ℂ)).re]
  have hsub_Ioo : Ioo (-r / 2) (r / 2) ⊆ Ioo (-(3 * r / 4)) (3 * r / 4) := fun t ⟨ht1, ht2⟩ =>
    ⟨by linarith, by linarith⟩
  refine ⟨D_mat, fun i j => ?_, fun t ht => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (analyticOnNhd_real_of_holo_C hA11).mono hsub_Ioo
    · exact (analyticOnNhd_real_of_holo_C hA12).mono hsub_Ioo
    · exact (analyticOnNhd_real_of_holo_C hA21).mono hsub_Ioo
    · exact (analyticOnNhd_real_of_holo_C hA22).mono hsub_Ioo
  · have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) (r / 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
    have hf1 := Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt z (hfd1 (t : ℂ) ht_cb)
    have hf2 := Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt z (hfd2 (t : ℂ) ht_cb)
    have hprod := hf1.prodMk hf2
    have hfun : (fun w => re2 (Φ w (t : ℂ))) =
        fun w => ((Complex.reCLM ∘ fun y => (Φ y (t : ℂ)).1) w, (Complex.reCLM ∘ fun y => (Φ y (t : ℂ)).2) w) :=
      funext fun _ => rfl
    rw [hfun]
    have hclm : matToCLM (D_mat t) =
        (Complex.reCLM.comp (A₁₁ (t : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          A₁₂ (t : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))).prod
        (Complex.reCLM.comp (A₂₁ (t : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          A₂₂ (t : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) :=
      ContinuousLinearMap.ext fun ⟨u, v⟩ => by
        ext <;> simp [D_mat, matToCLM_apply, matApp, smul_eq_mul]
    rw [hclm]
    exact hprod

/-! ### 3. Application to `D.liftγ₁` and `D.liftγ₂` on each graph piece `D.G n` -/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Lifted complex source curve `z₁ x ↦ (D.P n).γ₁_C x ζ` on `D.E_base n`. -/
def liftγ₁_C (n : ℕ) (z : ℝ × ℝ) (ζ : ℂ) : ℂ × ℂ :=
  if h : z ∈ D.E_base n then (D.P n).γ₁_C (Classical.choose h) ζ else (0, 0)

/-- Lifted complex target curve `z₁ x ↦ (D.P n).γ₂_C x ζ` on `D.E_base n`. -/
def liftγ₂_C (n : ℕ) (z : ℝ × ℝ) (ζ : ℂ) : ℂ × ℂ :=
  if h : z ∈ D.E_base n then (D.P n).γ₂_C (Classical.choose h) ζ else (0, 0)

/-- Lifted real source curve `z₁ x ↦ re2 ((D.P n).γ₁_C x t)` on `D.E_base n`. -/
def liftγ₁ (n : ℕ) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := re2 (D.liftγ₁_C n z (t : ℂ))

/-- Lifted real target curve `z₁ x ↦ re2 ((D.P n).γ₂_C x t)` on `D.E_base n`. -/
def liftγ₂ (n : ℕ) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := re2 (D.liftγ₂_C n z (t : ℂ))

lemma liftγ₁_C_eq (n : ℕ) {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n).K) (ζ : ℂ) : D.liftγ₁_C n ((D.P n).z₁ x) ζ = (D.P n).γ₁_C x ζ := by
  have hmem : (D.P n).z₁ x ∈ D.E_base n := ⟨x, hx, rfl⟩
  simp only [liftγ₁_C, hmem, ↓reduceDIte]
  have hch := Classical.choose_spec hmem
  exact congrArg (fun y => (D.P n).γ₁_C y ζ) (D.z₁_injOn_P_K n hch.1 hx hch.2)

lemma liftγ₂_C_eq (n : ℕ) {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n).K) (ζ : ℂ) : D.liftγ₂_C n ((D.P n).z₁ x) ζ = (D.P n).γ₂_C x ζ := by
  have hmem : (D.P n).z₁ x ∈ D.E_base n := ⟨x, hx, rfl⟩
  simp only [liftγ₂_C, hmem, ↓reduceDIte]
  have hch := Classical.choose_spec hmem
  exact congrArg (fun y => (D.P n).γ₂_C y ζ) (D.z₁_injOn_P_K n hch.1 hx hch.2)

lemma liftγ₁_zero (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ D.E_base n) : D.liftγ₁ n z 0 = z := by
  obtain ⟨x, hx, rfl⟩ := hz
  unfold liftγ₁
  rw [D.liftγ₁_C_eq n hx (0 : ℝ)]
  have hm := (D.P n).mem_spec x hx
  obtain ⟨χ₁, hreg₁⟩ := hm.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨χ₂, hreg₂⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
  let C₁ : CanonicalStableCurve L₁.scale L₁.schedule (D.P n).i₁.val ((D.P n).z₁ x) ((D.P n).E₁ x)
      ((D.P n).Y₁ x) (B_orth L₁.multiplier).det :=
    mkCanonicalCurve (z := ((D.P n).i₁, x.1.1.2)) L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero)
      hm.2.2.2.2.1 hreg₁ hm.2.2.2.2.2.2.2.2.1
  let C₂ : CanonicalStableCurve L₂.scale L₂.schedule (D.P n).i₂.val ((D.P n).z₂ x)
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det :=
    mkCanonicalCurve (z := ((D.P n).i₂, x.2.2.2.2.2.1)) L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero)
      hm.2.2.2.2.2.1 hreg₂ hm.2.2.2.2.2.2.2.2.2.1
  have hspec := (D.P n).curve_spec x hx C₁ C₂
  have h0_mem : (0 : ℝ) ∈ Ioo (-(D.P n).r_0) (D.P n).r_0 := ⟨neg_lt_zero.mpr (D.P n).hr0_pos, (D.P n).hr0_pos⟩
  have hγ0 := (hspec.2.2.1 0 h0_mem).1
  rw [hγ0]
  have hp0 : projParamR ((D.P n).b₁ x) 0 = 0 := by simp [projParamR]
  rw [hp0, C₁.base]
  simp [re2, toC2]

lemma liftγ₂_zero (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ D.E_base n) : D.liftγ₂ n z 0 = D.liftPosExt n z := by
  obtain ⟨x, hx, rfl⟩ := hz
  unfold liftγ₂
  rw [D.liftγ₂_C_eq n hx (0 : ℝ), D.liftPosExt_eq n hx]
  have hm := (D.P n).mem_spec x hx
  obtain ⟨χ₁, hreg₁⟩ := hm.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨χ₂, hreg₂⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
  let C₁ : CanonicalStableCurve L₁.scale L₁.schedule (D.P n).i₁.val ((D.P n).z₁ x) ((D.P n).E₁ x)
      ((D.P n).Y₁ x) (B_orth L₁.multiplier).det :=
    mkCanonicalCurve (z := ((D.P n).i₁, x.1.1.2)) L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero)
      hm.2.2.2.2.1 hreg₁ hm.2.2.2.2.2.2.2.2.1
  let C₂ : CanonicalStableCurve L₂.scale L₂.schedule (D.P n).i₂.val ((D.P n).z₂ x)
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det :=
    mkCanonicalCurve (z := ((D.P n).i₂, x.2.2.2.2.2.1)) L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero)
      hm.2.2.2.2.2.1 hreg₂ hm.2.2.2.2.2.2.2.2.2.1
  have hspec := (D.P n).curve_spec x hx C₁ C₂
  have h0_mem : (0 : ℝ) ∈ Ioo (-(D.P n).r_0) (D.P n).r_0 := ⟨neg_lt_zero.mpr (D.P n).hr0_pos, (D.P n).hr0_pos⟩
  have hγ0 := (hspec.2.2.1 0 h0_mem).2.2.1
  rw [hγ0]
  have hp0 : projParamR ((D.P n).b₁ x) 0 = 0 := by simp [projParamR]
  rw [hp0, C₂.base]
  simp [re2, toC2]

lemma liftγ₁_C_holo (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ D.E_base n) :
    DifferentiableOn ℂ (D.liftγ₁_C n z) (ball (0 : ℂ) (D.P n).r_0) := by
  obtain ⟨x, hx, rfl⟩ := hz
  have heq : D.liftγ₁_C n ((D.P n).z₁ x) = (D.P n).γ₁_C x := funext (D.liftγ₁_C_eq n hx)
  rw [heq]
  exact ((D.P n).mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.1

lemma liftγ₂_C_holo (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ D.E_base n) :
    DifferentiableOn ℂ (D.liftγ₂_C n z) (ball (0 : ℂ) (D.P n).r_0) := by
  obtain ⟨x, hx, rfl⟩ := hz
  have heq : D.liftγ₂_C n ((D.P n).z₁ x) = (D.P n).γ₂_C x := funext (D.liftγ₂_C_eq n hx)
  rw [heq]
  exact ((D.P n).mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma liftγ₁_C_lip (n : ℕ) :
    ∀ z ∈ D.E_base n, ∀ z' ∈ D.E_base n, ∀ ζ ∈ ball (0 : ℂ) (D.P n).r_0,
      ‖D.liftγ₁_C n z' ζ - D.liftγ₁_C n z ζ‖ ≤ (2 * (D.P n).L_γ₁) * ‖z' - z‖ := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ ζ hζ
  rw [D.liftγ₁_C_eq n hx, D.liftγ₁_C_eq n hx']
  have h1 := ((D.P n).source_lip x hx x' hx' ζ hζ).1
  have h2 := norm2_le_two_mul_norm ((D.P n).z₁ x' - (D.P n).z₁ x)
  have hL_nn : 0 ≤ (D.P n).L_γ₁ := (D.P n).hLγ₁
  calc ‖(D.P n).γ₁_C x' ζ - (D.P n).γ₁_C x ζ‖
      ≤ (D.P n).L_γ₁ * norm2 ((D.P n).z₁ x' - (D.P n).z₁ x) := h1
    _ ≤ (D.P n).L_γ₁ * (2 * ‖(D.P n).z₁ x' - (D.P n).z₁ x‖) := mul_le_mul_of_nonneg_left h2 hL_nn
    _ = 2 * (D.P n).L_γ₁ * ‖(D.P n).z₁ x' - (D.P n).z₁ x‖ := by ring

lemma liftγ₂_C_lip (n : ℕ) :
    ∀ z ∈ D.E_base n, ∀ z' ∈ D.E_base n, ∀ ζ ∈ ball (0 : ℂ) (D.P n).r_0,
      ‖D.liftγ₂_C n z' ζ - D.liftγ₂_C n z ζ‖ ≤ (2 * (D.P n).L_γ₂ * D.C_lip n) * ‖z' - z‖ := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ ζ hζ
  rw [D.liftγ₂_C_eq n hx, D.liftγ₂_C_eq n hx']
  have hjet := (D.hP_lip n x hx x' hx').1
  have hL_nn : 0 ≤ (D.P n).L_γ₂ := (D.P n).hLγ₂
  have hC_nn : 0 ≤ D.C_lip n := D.hClip_nn n
  have hbd_eps : ∀ ε > 0, ‖(D.P n).γ₂_C x' ζ - (D.P n).γ₂_C x ζ‖ ≤
      (D.P n).L_γ₂ * (D.C_lip n * norm2 ((D.P n).z₁ x' - (D.P n).z₁ x) + ε) := fun ε hε => by
    have hΔ_pos : 0 < D.C_lip n * norm2 ((D.P n).z₁ x' - (D.P n).z₁ x) + ε :=
      add_pos_of_nonneg_of_pos (mul_nonneg hC_nn (norm2_nonneg_r11 _)) hε
    exact ((D.P n).target_lip x hx x' hx' _ hΔ_pos (hjet.trans (by linarith)) ζ hζ).1
  have hbd : ‖(D.P n).γ₂_C x' ζ - (D.P n).γ₂_C x ζ‖ ≤
      (D.P n).L_γ₂ * (D.C_lip n * norm2 ((D.P n).z₁ x' - (D.P n).z₁ x)) := by
    by_contra hgt; push Not at hgt
    let L_pos := (D.P n).L_γ₂ + 1
    have hLp : 0 < L_pos := by dsimp [L_pos]; linarith
    let ε := (‖(D.P n).γ₂_C x' ζ - (D.P n).γ₂_C x ζ‖ -
      (D.P n).L_γ₂ * (D.C_lip n * norm2 ((D.P n).z₁ x' - (D.P n).z₁ x))) / (2 * L_pos)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have h1 := hbd_eps ε hε
    have h2 : (D.P n).L_γ₂ * ε ≤ L_pos * ε := mul_le_mul_of_nonneg_right (by dsimp [L_pos]; linarith) hε.le
    have h3 : L_pos * ε = (‖(D.P n).γ₂_C x' ζ - (D.P n).γ₂_C x ζ‖ -
        (D.P n).L_γ₂ * (D.C_lip n * norm2 ((D.P n).z₁ x' - (D.P n).z₁ x))) / 2 := by
      dsimp only [ε]; field_simp [hLp.ne']
    linarith
  have h2 := norm2_le_two_mul_norm ((D.P n).z₁ x' - (D.P n).z₁ x)
  calc ‖(D.P n).γ₂_C x' ζ - (D.P n).γ₂_C x ζ‖
      ≤ (D.P n).L_γ₂ * (D.C_lip n * norm2 ((D.P n).z₁ x' - (D.P n).z₁ x)) := hbd
    _ ≤ (D.P n).L_γ₂ * (D.C_lip n * (2 * ‖(D.P n).z₁ x' - (D.P n).z₁ x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC_nn) hL_nn
    _ = 2 * (D.P n).L_γ₂ * D.C_lip n * ‖(D.P n).z₁ x' - (D.P n).z₁ x‖ := by ring

/-- Small radius `δ_bilip n > 0` on which `z ↦ D.liftγ₁ n z t` is globally `(1/2, 3/2)`-bi-Lipschitz
on `D.E_base n`. -/
def δ_bilip (n : ℕ) : ℝ :=
  min ((D.P n).r_0 / 2) ((D.P n).r_0 / (16 * (2 * (D.P n).L_γ₁ + 1)))

lemma δ_bilip_pos (n : ℕ) : 0 < D.δ_bilip n := by
  have hr := (D.P n).hr0_pos
  have hL := (D.P n).hLγ₁
  exact lt_min (by positivity) (by positivity)

lemma δ_bilip_le_half_r0 (n : ℕ) : D.δ_bilip n ≤ (D.P n).r_0 / 2 := min_le_left _ _

/-- For `|t| < D.δ_bilip n`, `z ↦ D.liftγ₁ n z t - z` is `(1 / 2)`-Lipschitz on `D.E_base n`. -/
lemma liftγ₁_sub_id_lip (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-D.δ_bilip n) (D.δ_bilip n))
    {z z' : ℝ × ℝ} (hz : z ∈ D.E_base n) (hz' : z' ∈ D.E_base n) :
    ‖(D.liftγ₁ n z' t - D.liftγ₁ n z t) - (z' - z)‖ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := by
  let r₀ := (D.P n).r_0
  let r₁ := 3 * r₀ / 4
  have hr₀ : 0 < r₀ := (D.P n).hr0_pos
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hrr : r₁ < r₀ := by dsimp [r₁]; linarith
  let M_ψ := (2 * (D.P n).L_γ₁ + 1) * ‖z' - z‖
  let ψ : ℂ → ℂ × ℂ := fun ζ => D.liftγ₁_C n z' ζ - D.liftγ₁_C n z ζ - toC2 (z' - z)
  have hψ_holo : DifferentiableOn ℂ ψ (ball (0 : ℂ) r₀) :=
    ((D.liftγ₁_C_holo n hz').sub (D.liftγ₁_C_holo n hz)).sub (differentiableOn_const _)
  have hψ_bd : ∀ ζ ∈ ball (0 : ℂ) r₀, ‖ψ ζ‖ ≤ M_ψ := fun ζ hζ => by
    have h1 := D.liftγ₁_C_lip n z hz z' hz' ζ hζ
    have h2 : ‖toC2 (z' - z)‖ = ‖z' - z‖ := by
      rw [Prod.norm_def, Prod.norm_def]; simp only [toC2, Complex.norm_real, Real.norm_eq_abs]
    calc ‖ψ ζ‖ ≤ ‖D.liftγ₁_C n z' ζ - D.liftγ₁_C n z ζ‖ + ‖toC2 (z' - z)‖ := norm_sub_le _ _
      _ ≤ 2 * (D.P n).L_γ₁ * ‖z' - z‖ + ‖z' - z‖ := by rw [h2]; linarith
      _ = M_ψ := by dsimp [M_ψ]; ring
  have hψ_0 : ψ 0 = 0 := by
    have hC0 : ∀ w ∈ D.E_base n, D.liftγ₁_C n w 0 = toC2 w := by
      rintro _ ⟨y, hy, rfl⟩
      rw [D.liftγ₁_C_eq n hy]
      have hm := (D.P n).mem_spec y hy
      obtain ⟨χ₁, hreg₁⟩ := hm.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨χ₂, hreg₂⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
      let C₁ : CanonicalStableCurve L₁.scale L₁.schedule (D.P n).i₁.val ((D.P n).z₁ y) ((D.P n).E₁ y)
          ((D.P n).Y₁ y) (B_orth L₁.multiplier).det :=
        mkCanonicalCurve (z := ((D.P n).i₁, y.1.1.2)) L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero)
          hm.2.2.2.2.1 hreg₁ hm.2.2.2.2.2.2.2.2.1
      let C₂ : CanonicalStableCurve L₂.scale L₂.schedule (D.P n).i₂.val ((D.P n).z₂ y)
          y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det :=
        mkCanonicalCurve (z := ((D.P n).i₂, y.2.2.2.2.2.1)) L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero)
          hm.2.2.2.2.2.1 hreg₂ hm.2.2.2.2.2.2.2.2.2.1
      have hspec := (D.P n).curve_spec y hy C₁ C₂
      have h0_mem : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨neg_lt_zero.mpr hr₀, hr₀⟩
      have hγ0 := (hspec.2.2.1 0 h0_mem).1
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hγ0, show projParamR ((D.P n).b₁ y) 0 = 0 by simp [projParamR],
        C₁.base]
    simp [ψ, hC0 z hz, hC0 z' hz', toC2]
  have hcauchy := cauchy_coeff_bound_and_series hr₁ hrr hψ_holo hψ_bd
  have ht_abs : |t| < D.δ_bilip n := abs_lt.mpr ht
  have ht_lt_half : |t| < r₀ / 2 := lt_of_lt_of_le ht_abs (D.δ_bilip_le_half_r0 n)
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) r₁ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; dsimp [r₁]; linarith
  have hsum := hcauchy.2 (t : ℂ) ht_ball
  have hterm0 : ((t : ℂ) ^ 0) • (((Nat.factorial 0 : ℂ)⁻¹) • iteratedDeriv 0 ψ 0) = 0 := by
    simp [hψ_0]
  have hpow_tr : ∀ k : ℕ, |t| ^ k * (M_ψ / r₁ ^ k) = M_ψ * (|t| / r₁) ^ k := fun k => by
    have h1 : |t| ^ k / r₁ ^ k = (|t| / r₁) ^ k := (div_pow |t| r₁ k).symm
    calc |t| ^ k * (M_ψ / r₁ ^ k) = M_ψ * (|t| ^ k / r₁ ^ k) := by ring
      _ = M_ψ * (|t| / r₁) ^ k := by rw [h1]
  have hnorm_summ : Summable (fun k : ℕ => ‖((t : ℂ) ^ k) • (((k.factorial : ℂ)⁻¹) • iteratedDeriv k ψ 0)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) (show |t| / r₁ < 1 by rw [div_lt_one hr₁]; dsimp [r₁]; linarith)).mul_left M_ψ)
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |t| ^ k * ‖((k.factorial : ℂ)⁻¹) • iteratedDeriv k ψ 0‖
        ≤ |t| ^ k * (M_ψ / r₁ ^ k) := mul_le_mul_of_nonneg_left (hcauchy.1 k) (by positivity)
      _ = M_ψ * (|t| / r₁) ^ k := hpow_tr k
  have hψt_le : ‖ψ (t : ℂ)‖ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := by
    have h1 : ‖ψ (t : ℂ)‖ ≤ ∑' k : ℕ, ‖((t : ℂ) ^ k) • (((k.factorial : ℂ)⁻¹) • iteratedDeriv k ψ 0)‖ := by
      rw [← hsum.tsum_eq]; exact norm_tsum_le_tsum_norm hnorm_summ
    rw [← hnorm_summ.sum_add_tsum_nat_add 1, Finset.sum_range_one, hterm0, norm_zero, zero_add] at h1
    have hgeom : Summable (fun k : ℕ => (M_ψ * (|t| / r₁)) * (|t| / r₁) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (show |t| / r₁ < 1 by rw [div_lt_one hr₁]; dsimp [r₁]; linarith)).mul_left _
    have h2 : ∑' k : ℕ, ‖((t : ℂ) ^ (k + 1)) • ((((k + 1).factorial : ℂ)⁻¹) • iteratedDeriv (k + 1) ψ 0)‖ ≤
        ∑' k : ℕ, (M_ψ * (|t| / r₁)) * (|t| / r₁) ^ k :=
      (hnorm_summ.comp_injective (add_left_injective 1)).tsum_le_tsum (fun k => by
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        calc |t| ^ (k + 1) * ‖(((k + 1).factorial : ℂ)⁻¹) • iteratedDeriv (k + 1) ψ 0‖
            ≤ |t| ^ (k + 1) * (M_ψ / r₁ ^ (k + 1)) := mul_le_mul_of_nonneg_left (hcauchy.1 (k + 1)) (by positivity)
          _ = M_ψ * (|t| / r₁) ^ (k + 1) := hpow_tr (k + 1)
          _ = (M_ψ * (|t| / r₁)) * (|t| / r₁) ^ k := by rw [pow_succ]; ring) hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
      (show |t| / r₁ < 1 by rw [div_lt_one hr₁]; dsimp [r₁]; linarith)] at h2
    have hrat_le : |t| / r₁ ≤ 2 / 3 := by
      rw [div_le_iff₀ hr₁]; dsimp [r₁]; linarith
    have hinv_le : (1 - |t| / r₁)⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]; linarith
    have hδ2 : |t| ≤ r₀ / (16 * (2 * (D.P n).L_γ₁ + 1)) := ht_abs.le.trans (min_le_right _ _)
    have hM_nn : 0 ≤ M_ψ := mul_nonneg (by linarith [(D.P n).hLγ₁]) (norm_nonneg _)
    have hprod_le : (M_ψ * (|t| / r₁)) * (1 - |t| / r₁)⁻¹ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := by
      have h3 : (M_ψ * (|t| / r₁)) * (1 - |t| / r₁)⁻¹ ≤ (M_ψ * (|t| / r₁)) * 3 :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      have h4 : |t| / r₁ * 3 = 4 * |t| / r₀ := by dsimp [r₁]; field_simp [hr₀.ne']
      have h5 : (2 * (D.P n).L_γ₁ + 1) * (4 * |t| / r₀) ≤ 1 / 4 := by
        have hpos_L : 0 < 2 * (D.P n).L_γ₁ + 1 := by linarith [(D.P n).hLγ₁]
        have h6 : 16 * (2 * (D.P n).L_γ₁ + 1) * |t| ≤ r₀ := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (2 * (D.P n).L_γ₁ + 1))).mp hδ2
          linarith
        rw [mul_div_assoc', div_le_iff₀ hr₀]
        linarith
      calc (M_ψ * (|t| / r₁)) * (1 - |t| / r₁)⁻¹
          ≤ (M_ψ * (|t| / r₁)) * 3 := h3
        _ = M_ψ * (|t| / r₁ * 3) := by ring
        _ = ((2 * (D.P n).L_γ₁ + 1) * (4 * |t| / r₀)) * ‖z' - z‖ := by rw [h4]; dsimp [M_ψ]; ring
        _ ≤ (1 / 4 : ℝ) * ‖z' - z‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := by linarith [norm_nonneg (z' - z)]
    exact (h1.trans h2).trans hprod_le
  have hre_eq : (D.liftγ₁ n z' t - D.liftγ₁ n z t) - (z' - z) = re2 (ψ (t : ℂ)) := by
    ext <;> simp [liftγ₁, ψ, re2, toC2]
  rw [hre_eq]
  have hre_le : ‖re2 (ψ (t : ℂ))‖ ≤ ‖ψ (t : ℂ)‖ := by
    unfold re2
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only
    exact max_le ((Complex.abs_re_le_norm _).trans (le_max_left _ _))
      ((Complex.abs_re_le_norm _).trans (le_max_right _ _))
  exact hre_le.trans hψt_le

lemma liftγ₁_bilipschitz (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-D.δ_bilip n) (D.δ_bilip n))
    {z z' : ℝ × ℝ} (hz : z ∈ D.E_base n) (hz' : z' ∈ D.E_base n) :
    (1 / 2 : ℝ) * ‖z' - z‖ ≤ ‖D.liftγ₁ n z' t - D.liftγ₁ n z t‖ ∧
    ‖D.liftγ₁ n z' t - D.liftγ₁ n z t‖ ≤ (3 / 2 : ℝ) * ‖z' - z‖ := by
  have h := D.liftγ₁_sub_id_lip n ht hz hz'
  constructor
  · have h1 : ‖z' - z‖ - ‖D.liftγ₁ n z' t - D.liftγ₁ n z t‖ ≤ ‖(z' - z) - (D.liftγ₁ n z' t - D.liftγ₁ n z t)‖ :=
      norm_sub_norm_le _ _
    rw [norm_sub_rev (z' - z)] at h1
    linarith
  · have h2 : ‖D.liftγ₁ n z' t - D.liftγ₁ n z t‖ = ‖((D.liftγ₁ n z' t - D.liftγ₁ n z t) - (z' - z)) + (z' - z)‖ := by
      congr 1; abel
    rw [h2]
    linarith [norm_add_le ((D.liftγ₁ n z' t - D.liftγ₁ n z t) - (z' - z)) (z' - z)]

lemma volume_preimage_liftγ₁_eq_zero (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-D.δ_bilip n) (D.δ_bilip n))
    {N : Set (ℝ × ℝ)} (hN : (volume : Measure (ℝ × ℝ)) N = 0) :
    (volume : Measure (ℝ × ℝ)) { z ∈ D.E_base n | D.liftγ₁ n z t ∈ N } = 0 :=
  volume_preimage_eq_zero_of_bilipschitzOn (by norm_num : (0 : ℝ) < 1 / 2)
    (fun z hz z' hz' => (D.liftγ₁_bilipschitz n ht hz hz').1) hN

/-- Main Stage 3a2 theorem: for every piece `n` and `C.σ_fin`-a.e. `x ∈ D.G n`, the base
differentials of `D.liftγ₁ n` and `D.liftγ₂ n` are real-analytic matrix curves `D₁_mat`, `D₂_mat`
on `Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2)`, with `D₁_mat 0 = 1`, `D₂_mat 0 = D.L_mat x`,
and `(D₁_mat t).det ≠ 0` for `t ∈ Ioo (-D.δ_bilip n) (D.δ_bilip n)`. -/
theorem ae_analytic_baseDiff_curves (n : ℕ) :
    ∀ᵐ x ∂C.σ_fin, x ∈ D.G n →
      ∃ D₁_mat D₂_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D₁_mat t i j) (Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2))) ∧
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D₂_mat t i j) (Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2))) ∧
        (∀ t ∈ Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2),
          HasFDerivWithinAt (fun z => D.liftγ₁ n z t) (matToCLM (D₁_mat t)) (D.E_base n) ((D.P n).z₁ x)) ∧
        (∀ t ∈ Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2),
          HasFDerivWithinAt (fun z => D.liftγ₂ n z t) (matToCLM (D₂_mat t)) (D.E_base n) ((D.P n).z₁ x)) ∧
        D₁_mat 0 = 1 ∧
        D₂_mat 0 = D.L_mat x ∧
        (∀ t ∈ Ioo (-D.δ_bilip n) (D.δ_bilip n), (D₁_mat t).det ≠ 0) := by
  have h1_vol := ae_analytic_fderivWithin_of_lip_holo_C2 (E := D.E_base n) (Φ := D.liftγ₁_C n)
    (D.P n).hr0_pos (mul_nonneg (by norm_num) (D.P n).hLγ₁)
    (fun z hz => D.liftγ₁_C_holo n hz) (D.liftγ₁_C_lip n)
  have h2_vol := ae_analytic_fderivWithin_of_lip_holo_C2 (E := D.E_base n) (Φ := D.liftγ₂_C n)
    (D.P n).hr0_pos (mul_nonneg (mul_nonneg (by norm_num) (D.P n).hLγ₂) (D.hClip_nn n))
    (fun z hz => D.liftγ₂_C_holo n hz) (D.liftγ₂_C_lip n)
  have h1_σ : ∀ᵐ x ∂C.σ_fin, x ∈ D.G n →
      ∃ D₁_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D₁_mat t i j) (Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2))) ∧
        (∀ t ∈ Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2),
          HasFDerivWithinAt (fun w => D.liftγ₁ n w t) (matToCLM (D₁_mat t)) (D.E_base n) ((D.P n).z₁ x)) := by
    have hσ := D.σ_fin_null_of_z₁_mem_null n (ae_iff.mp h1_vol)
    filter_upwards [compl_mem_ae_iff.mpr hσ] with x hx hxG
    have hxK : x ∈ (D.P n).K := by rw [D.G_eq_diff n] at hxG; exact hxG.1
    by_contra hnot
    exact hx ⟨hxG, fun h => hnot (h ⟨x, hxK, rfl⟩)⟩
  have h2_σ : ∀ᵐ x ∂C.σ_fin, x ∈ D.G n →
      ∃ D₂_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D₂_mat t i j) (Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2))) ∧
        (∀ t ∈ Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2),
          HasFDerivWithinAt (fun w => D.liftγ₂ n w t) (matToCLM (D₂_mat t)) (D.E_base n) ((D.P n).z₁ x)) := by
    have hσ := D.σ_fin_null_of_z₁_mem_null n (ae_iff.mp h2_vol)
    filter_upwards [compl_mem_ae_iff.mpr hσ] with x hx hxG
    have hxK : x ∈ (D.P n).K := by rw [D.G_eq_diff n] at hxG; exact hxG.1
    by_contra hnot
    exact hx ⟨hxG, fun h => hnot (h ⟨x, hxK, rfl⟩)⟩
  filter_upwards [h1_σ, h2_σ, D.hasFDerivAt_liftPosExt_ae n, D.isDensityPoint_ae_on_G n (D.E_base n)] with
      x h1 h2 hpos_fd hdens hxG
  have hxK : x ∈ (D.P n).K := by rw [D.G_eq_diff n] at hxG; exact hxG.1
  have hzE : (D.P n).z₁ x ∈ D.E_base n := ⟨x, hxK, rfl⟩
  have hd : IsDensityPoint (D.E_base n) ((D.P n).z₁ x) := hdens hxG hzE
  obtain ⟨D₁_mat, hD1_an, hD1_fd⟩ := h1 hxG
  obtain ⟨D₂_mat, hD2_an, hD2_fd⟩ := h2 hxG
  have h0_mem : (0 : ℝ) ∈ Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2) :=
    ⟨by linarith [(D.P n).hr0_pos], by linarith [(D.P n).hr0_pos]⟩
  have hD1_0 : D₁_mat 0 = 1 := by
    have hclm := fderivWithin_eq_of_eqOn_density (hD1_fd 0 h0_mem)
      ((hasFDerivAt_id ((D.P n).z₁ x)).hasFDerivWithinAt (s := D.E_base n))
      (fun z hz => D.liftγ₁_zero n hz.1)
      ⟨hzE, hzE⟩ (by simpa only [inter_self] using hd)
    have hmat := congrArg clmToMat hclm
    rwa [clmToMat_matToCLM, clmToMat_id] at hmat
  have hD2_0 : D₂_mat 0 = D.L_mat x := by
    have hclm := fderivWithin_eq_of_eqOn_density (hD2_fd 0 h0_mem)
      ((hpos_fd hxG).hasFDerivWithinAt (s := D.E_base n))
      (fun z hz => D.liftγ₂_zero n hz.1)
      ⟨hzE, hzE⟩ (by simpa only [inter_self] using hd)
    have hmat := congrArg clmToMat hclm
    rwa [clmToMat_matToCLM, clmToMat_matToCLM] at hmat
  have hD1_det : ∀ t ∈ Ioo (-D.δ_bilip n) (D.δ_bilip n), (D₁_mat t).det ≠ 0 := by
    intro t ht
    have ht_half : t ∈ Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2) :=
      ⟨by linarith [ht.1, D.δ_bilip_le_half_r0 n], by linarith [ht.2, D.δ_bilip_le_half_r0 n]⟩
    have hsub_fd : HasFDerivWithinAt (fun z => D.liftγ₁ n z t - z)
        (matToCLM (D₁_mat t) - ContinuousLinearMap.id ℝ (ℝ × ℝ)) (D.E_base n) ((D.P n).z₁ x) :=
      (hD1_fd t ht_half).sub (hasFDerivAt_id _).hasFDerivWithinAt
    have hker : ∀ v : ℝ × ℝ, matApp (D₁_mat t) v = 0 → v = 0 := fun v hv => by
      have hbd := fderivWithin_norm_le_of_lipschitzOn_density (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (fun w hw => by
          have := D.liftγ₁_sub_id_lip n ht hzE hw
          convert this using 2; ext <;> simp <;> ring)
        hsub_fd hd v
      simp only [sub_apply, matToCLM_apply, ContinuousLinearMap.id_apply, hv,
        zero_sub, norm_neg] at hbd
      exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
    intro hdet0
    rw [Matrix.det_fin_two] at hdet0
    by_cases hcol : D₁_mat t 0 0 = 0 ∧ D₁_mat t 1 0 = 0
    · have := hker (1, 0) (by ext <;> simp [matApp, hcol.1, hcol.2])
      exact one_ne_zero (congrArg Prod.fst this)
    · by_cases h00 : D₁_mat t 0 0 ≠ 0
      · have h0 := hker (D₁_mat t 0 1, -D₁_mat t 0 0) (by
          ext <;> simp [matApp] <;> linarith)
        exact h00 (neg_eq_zero.mp (congrArg Prod.snd h0))
      · push Not at h00
        have h10 : D₁_mat t 1 0 ≠ 0 := fun h => hcol ⟨h00, h⟩
        have h01 : D₁_mat t 0 1 = 0 := by
          rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_right h10
        have h0 := hker (D₁_mat t 1 1, -D₁_mat t 1 0) (by
          ext <;> (simp [matApp, h00, h01]; try ring))
        exact h10 (neg_eq_zero.mp (congrArg Prod.snd h0))
  exact ⟨D₁_mat, D₂_mat, hD1_an, hD2_an, hD1_fd, hD2_fd, hD1_0, hD2_0, hD1_det⟩

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
