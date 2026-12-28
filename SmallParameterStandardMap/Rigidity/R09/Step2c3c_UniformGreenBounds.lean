module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3b1b_MiddleSegmentLines
public import SmallParameterStandardMap.Rigidity.R09.Step2c3b2c_FuturePastTailLines

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3c): Uniform Inserted-Orbit Bounds & Uniform Green Kernel Estimate

Combines `middle_segment_uniform_lines` (`Step2c3b1b`), `future_tail_uniform_lines`, and
`past_tail_uniform_lines` (`Step2c3b2c`) into a single reusable record
`UniformInsertedOrbitBounds S` providing — uniformly in the insertion length `M ≥ 1` —
1. Three-region shadowing `hshad` against `refOrbit S M j` (`z` on past, `p_tor` on middle, `z` on future).
2. Exponential stable & unstable line agreement `(11)` (`hline`) in all three regions.
3. Global angle bound & forward-stable / backward-unstable contraction `(12)` (`hcon`) across all
   `l, j : ℤ` (multiplying cleanly across the join points `0` and `M * S.n` where `segDist = 0`).
4. Uniform Green kernel bound `(6)` (`hgreen`):
   `matNorm2 (greenKernel A d (w M) j l) ≤ C_ε * exp (-η_G * |j - l| + ε * segDist M S.n l)`.

Used verbatim by BOTH `R09/Step3` (shear pullback truncation) and `R24/Step2` (Green comparison).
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

/-! ### 1. Segment distance, reference distance, and reference orbit -/

/-- Distance from time `j : ℤ` to the inserted middle segment `[0, M * n]`. -/
def segDist (M n : ℕ) (j : ℤ) : ℕ :=
  if j < 0 then (-j).toNat
  else if j ≤ ((M * n : ℕ) : ℤ) then 0
  else (j - ((M * n : ℕ) : ℤ)).toNat

/-- Distance from time `j : ℤ` to the nearest join `{0, M * n}` (interior depth on `[0, M * n]`,
exterior distance on the past and future tails). -/
def refDist (M n : ℕ) (j : ℤ) : ℕ :=
  if j < 0 then (-j).toNat
  else if j ≤ ((M * n : ℕ) : ℤ) then min j.toNat (M * n - j.toNat)
  else (j - ((M * n : ℕ) : ℤ)).toNat

/-- Three-region reference orbit for `w M`: `z` on `j < 0`, `p_tor` on `0 ≤ j ≤ M * S.n`,
and `z` shifted by `M * S.n` on `j > M * S.n`. -/
def refOrbit {A : ℝ} {d : SineSchedule} {X N : Set (Fin d.period × RadianTorus)}
    (S : RepeatedClosingSetup A d X N) (M : ℕ) (j : ℤ) : Fin d.period × RadianTorus :=
  if j < 0 then orbitAt A d S.z j
  else if j ≤ ((M * S.n : ℕ) : ℤ) then orbitAt A d (S.P.i₀, radianLiftProj S.p_lift) j
  else orbitAt A d S.z (j - ((M * S.n : ℕ) : ℤ))

/-- Packaged uniform hyperbolic estimates along the inserted orbits `w M` (`M ≥ 1`). -/
structure UniformInsertedOrbitBounds {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N) where
  C_line : ℝ
  β_line : ℝ
  η_G : ℝ
  hC_line : 0 < C_line
  hβ_line : 0 < β_line
  hη_G : 0 < η_G
  hw_reg : ∀ M : ℕ, 1 ≤ M → (S.P.i₀, radianLiftProj (S.w_lift M)) ∈ scheduleRegSet A d
  hshad : ∀ M : ℕ, 1 ≤ M → ∀ j : ℤ,
    let w := (S.P.i₀, radianLiftProj (S.w_lift M))
    (orbitAt A d w j).1 = (refOrbit S M j).1 ∧
    dist (orbitAt A d w j).2 (refOrbit S M j).2 ≤ S.C_sh * Real.exp (-S.β_sh * (refDist M S.n j : ℝ))
  hline : ∀ M : ℕ, 1 ≤ M → ∀ j : ℤ,
    let w := (S.P.i₀, radianLiftProj (S.w_lift M))
    |det2 (unitS A d (orbitAt A d w j)) (unitS A d (refOrbit S M j))| ≤
      C_line * Real.exp (-β_line * (refDist M S.n j : ℝ)) ∧
    |det2 (unitU A d (orbitAt A d w j)) (unitU A d (refOrbit S M j))| ≤
      C_line * Real.exp (-β_line * (refDist M S.n j : ℝ))
  hcon : ∀ ε : ℝ, 0 < ε → ε ≤ η_G / 4 →
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ M : ℕ, 1 ≤ M →
        let w := (S.P.i₀, radianLiftProj (S.w_lift M))
        (∀ j : ℤ, |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))|⁻¹ ≤
          C_ε * Real.exp (ε * (segDist M S.n j : ℝ))) ∧
        (∀ l j : ℤ, l ≤ j →
          norm2 (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l))) ≤
            C_ε * Real.exp (-(2 * η_G) * ((j - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ))) ∧
        (∀ j l : ℤ, j ≤ l →
          norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) ≤
            C_ε * Real.exp (-(2 * η_G) * ((l - j : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)))
  hgreen : ∀ ε : ℝ, 0 < ε → ε ≤ η_G / 4 →
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ M : ℕ, 1 ≤ M → ∀ j l : ℤ,
        let w := (S.P.i₀, radianLiftProj (S.w_lift M))
        matNorm2 (greenKernel A d w j l) ≤
          C_ε * Real.exp (-η_G * |((j - l : ℤ) : ℝ)| + ε * (segDist M S.n l : ℝ))

/-! ### 2. Green kernel operator norm bound from contraction & angle bounds -/

private lemma matNorm2_le_of_matApp_le {M : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ}
    (h1 : norm2 (matApp M (1, 0)) ≤ B) (h2 : norm2 (matApp M (0, 1)) ≤ B) :
    matNorm2 M ≤ 4 * B := by
  have he1 : |M 0 0| ≤ norm2 (matApp M (1, 0)) := by
    unfold matApp norm2 normSq2; simp only [mul_one, mul_zero, add_zero]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M 1 0)])
  have he2 : |M 1 0| ≤ norm2 (matApp M (1, 0)) := by
    unfold matApp norm2 normSq2; simp only [mul_one, mul_zero, add_zero]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M 0 0)])
  have he3 : |M 0 1| ≤ norm2 (matApp M (0, 1)) := by
    unfold matApp norm2 normSq2; simp only [mul_one, mul_zero, zero_add]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M 1 1)])
  have he4 : |M 1 1| ≤ norm2 (matApp M (0, 1)) := by
    unfold matApp norm2 normSq2; simp only [mul_one, mul_zero, zero_add]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M 0 1)])
  unfold matNorm2; linarith only [he1, he2, he3, he4, h1, h2]

private lemma matNorm2_greenKernel_le {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} (hw : w ∈ scheduleRegSet A d) (j l : ℤ)
    {C_ang C_con : ℝ} (hCang : 0 ≤ C_ang)
    (hang : |det2 (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l))|⁻¹ ≤ C_ang)
    (hs : l ≤ j → norm2 (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l))) ≤ C_con)
    (hu : j < l → norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) ≤ C_con) :
    matNorm2 (greenKernel A d w j l) ≤ 4 * (C_ang * C_con) := by
  have hwl := scheduleRegSet_orbitAt hw l
  have hu1 := (unitU_unitS_spec hwl).1
  have hs1 := (unitU_unitS_spec hwl).2.1
  have hdet_ne := (unitU_unitS_spec hwl).2.2.1
  have hvec : ∀ v : ℝ × ℝ, norm2 v = 1 → norm2 (matApp (greenKernel A d w j l) v) ≤ C_ang * C_con := fun v hv => by
    unfold greenKernel
    split_ifs with hlj
    · rw [matApp_mul_eq']
      have hp : matApp (projMatS A d (orbitAt A d w l)) v =
          sCoord (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l)) v • unitS A d (orbitAt A d w l) := by
        unfold projMatS sCoord; exact matApp_projMatAlong _ _ v
      rw [hp, matApp_smul, norm2_smul']
      have hsc : |sCoord (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l)) v| ≤ C_ang := by
        unfold sCoord; rw [abs_div, div_eq_inv_mul]
        calc |det2 (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l))|⁻¹ *
              |det2 (unitU A d (orbitAt A d w l)) v|
            ≤ C_ang * (norm2 (unitU A d (orbitAt A d w l)) * norm2 v) :=
              mul_le_mul hang (det2_le_norm2_mul _ _) (abs_nonneg _) hCang
          _ = C_ang := by rw [hu1, hv, mul_one, mul_one]
      exact mul_le_mul hsc (hs hlj) (norm2_nonneg' _) hCang
    · have hjlt : j < l := not_le.mp hlj
      have hneg : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, matApp (-M) v = -matApp M v := fun M => by
        ext <;> simp [matApp] <;> ring
      rw [hneg, show norm2 (-matApp _ v) = norm2 (matApp _ v) by
        have := norm2_smul' (-1 : ℝ) (matApp (cocycleStep A d w l j * projMatU A d (orbitAt A d w l)) v)
        simpa using this, matApp_mul_eq']
      have hp : matApp (projMatU A d (orbitAt A d w l)) v =
          sCoord (unitS A d (orbitAt A d w l)) (unitU A d (orbitAt A d w l)) v • unitU A d (orbitAt A d w l) := by
        unfold projMatU sCoord; exact matApp_projMatAlong _ _ v
      rw [hp, matApp_smul, norm2_smul']
      have huc : |sCoord (unitS A d (orbitAt A d w l)) (unitU A d (orbitAt A d w l)) v| ≤ C_ang := by
        unfold sCoord; rw [abs_div, div_eq_inv_mul,
          show det2 (unitS A d (orbitAt A d w l)) (unitU A d (orbitAt A d w l)) =
            -det2 (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l)) by unfold det2; ring, abs_neg]
        calc |det2 (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l))|⁻¹ *
              |det2 (unitS A d (orbitAt A d w l)) v|
            ≤ C_ang * (norm2 (unitS A d (orbitAt A d w l)) * norm2 v) :=
              mul_le_mul hang (det2_le_norm2_mul _ _) (abs_nonneg _) hCang
          _ = C_ang := by rw [hs1, hv, mul_one, mul_one]
      exact mul_le_mul huc (hu hjlt) (norm2_nonneg' _) hCang
  exact matNorm2_le_of_matApp_le
    (hvec (1, 0) (by unfold norm2 normSq2; simp))
    (hvec (0, 1) (by unfold norm2 normSq2; simp))

/-! ### 3. Main existence theorem combining Past + Middle + Future -/

theorem exists_uniform_inserted_orbit_bounds {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N)
    (hsm : HasSmallArcEndpoints S) (hz_reg : S.z ∈ scheduleRegSet A d)
    (hw_reg : ∀ M : ℕ, 1 ≤ M → (S.P.i₀, radianLiftProj (S.w_lift M)) ∈ scheduleRegSet A d) :
    Nonempty (UniformInsertedOrbitBounds S) := by
  set p_tor : Fin d.period × RadianTorus := (S.P.i₀, radianLiftProj S.p_lift)
  have hz_sh : S.z.1 = S.P.i₀ := S.P.hsh S.z S.hz_P
  obtain ⟨c_mid, C_mid, β_mid, C_con_m, χ_mid, hcmid, hCmid, hβmid, hCconm, hχmid, hmid_all⟩ :=
    middle_segment_uniform_lines hA S hsm hw_reg
  obtain ⟨C_fut, β_fut, χ_fut, hCfut, hβfut, hχfut, hfut_lines, hfut_con⟩ :=
    future_tail_uniform_lines hz_reg S.hC_sh S.hβ_sh hcmid
  obtain ⟨C_past, β_past, χ_past, hCpast, hβpast, hχpast, hpast_lines, hpast_con⟩ :=
    past_tail_uniform_lines hz_reg S.hC_sh S.hβ_sh hcmid
  have hsh_end : ∀ M : ℕ, 1 ≤ M → (orbitAt A d (S.P.i₀, radianLiftProj (S.w_lift M)) ((M * S.n : ℕ) : ℤ)).1 = S.z.1 :=
    fun M hM => by
      rw [orbitAt_nat]; obtain ⟨s_M, _, hwS⟩ := S.hw_end_on_S M hM; rw [hwS, hz_sh]
  have hshad_fut_shift : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ,
      dist ((scheduleMap A d)^[k] (orbitAt A d (S.P.i₀, radianLiftProj (S.w_lift M)) ((M * S.n : ℕ) : ℤ))).2
        ((scheduleMap A d)^[k] S.z).2 ≤ S.C_sh * Real.exp (-S.β_sh * (k : ℝ)) := fun M hM k => by
    rw [orbitAt_nat, ← Function.iterate_add_apply, add_comm]; exact S.hshad_fut M hM k
  set C_line : ℝ := max C_mid (max C_fut C_past)
  set β_line : ℝ := min β_mid (min β_fut β_past)
  set η_G : ℝ := min (min (χ_mid / 2) (min (χ_fut / 4) (χ_past / 4))) (S.β_sh / 4)
  have hCline_pos : 0 < C_line := lt_of_lt_of_le hCmid (le_max_left _ _)
  have hβline_pos : 0 < β_line := lt_min hβmid (lt_min hβfut hβpast)
  have hηG_pos : 0 < η_G := lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity))) (by have := S.hβ_sh; positivity)
  have h2η_le_m : 2 * η_G ≤ χ_mid := by
    have : η_G ≤ χ_mid / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith only [this]
  have h4η_le_f : 4 * η_G ≤ χ_fut := by
    have : η_G ≤ χ_fut / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith only [this]
  have h4η_le_p : 4 * η_G ≤ χ_past := by
    have : η_G ≤ χ_past / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith only [this]
  have h4η_le_β : 4 * η_G ≤ S.β_sh := by
    have : η_G ≤ S.β_sh / 4 := min_le_right _ _; linarith only [this]
  -- Prove `hcon` first so `hgreen` follows immediately via `matNorm2_greenKernel_le`
  have hcon_all : ∀ ε : ℝ, 0 < ε → ε ≤ η_G / 4 →
      ∃ C_ε : ℝ, 0 < C_ε ∧
        ∀ M : ℕ, 1 ≤ M →
          let w := (S.P.i₀, radianLiftProj (S.w_lift M))
          (∀ j : ℤ, |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))|⁻¹ ≤
            C_ε * Real.exp (ε * (segDist M S.n j : ℝ))) ∧
          (∀ l j : ℤ, l ≤ j →
            norm2 (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l))) ≤
              C_ε * Real.exp (-(2 * η_G) * ((j - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ))) ∧
          (∀ j l : ℤ, j ≤ l →
            norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) ≤
              C_ε * Real.exp (-(2 * η_G) * ((l - j : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ))) := by
    intro ε hε hε_le
    have hε_f : ε ≤ min (χ_fut / 4) (S.β_sh / 4) := le_min (by linarith only [hε_le, h4η_le_f, hηG_pos]) (by linarith only [hε_le, h4η_le_β, hηG_pos])
    have hε_p : ε ≤ min (χ_past / 4) (S.β_sh / 4) := le_min (by linarith only [hε_le, h4η_le_p, hηG_pos]) (by linarith only [hε_le, h4η_le_β, hηG_pos])
    obtain ⟨C_f, hCf_pos, hCf⟩ := hfut_con ε hε hε_f
    obtain ⟨C_p, hCp_pos, hCp⟩ := hpast_con ε hε hε_p
    set B : ℝ := max (max C_f C_p) (max C_con_m (max c_mid⁻¹ 1))
    have hB_ge1 : 1 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hCf_le : C_f ≤ B := (le_max_left _ _).trans (le_max_left _ _)
    have hCp_le : C_p ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    have hCm_le : C_con_m ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hcm_le : c_mid⁻¹ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hB_le_B3 : B ≤ B ^ 3 := by
      have h1 : B ≤ B * B := le_mul_of_one_le_right (by linarith only [hB_ge1]) hB_ge1
      have h2 : B * B ≤ B * B * B := le_mul_of_one_le_right (by positivity) hB_ge1
      linarith only [h1, h2, show B ^ 3 = B * B * B by ring]
    have hB2_le_B3 : B ^ 2 ≤ B ^ 3 := by
      have h2 : B ^ 2 ≤ B ^ 2 * B := le_mul_of_one_le_right (sq_nonneg B) hB_ge1
      linarith only [h2, show B ^ 3 = B ^ 2 * B by ring]
    have hrate_f : 2 * η_G ≤ χ_fut - ε := by linarith only [h4η_le_f, hε_le, hηG_pos]
    have hrate_p : 2 * η_G ≤ χ_past - ε := by linarith only [h4η_le_p, hε_le, hηG_pos]
    refine ⟨B ^ 3, by positivity, fun M hM => ?_⟩
    intro w
    have hw_r : w ∈ scheduleRegSet A d := hw_reg M hM
    obtain ⟨hang_m, _, hcon_m⟩ := hmid_all M hM
    have hw_end_r : orbitAt A d w ((M * S.n : ℕ) : ℤ) ∈ scheduleRegSet A d :=
      scheduleRegSet_orbitAt hw_r ((M * S.n : ℕ) : ℤ)
    obtain ⟨hang_f, hsf, huf⟩ := hCf hw_end_r (hsh_end M hM) (hshad_fut_shift M hM) (hang_m (M * S.n) le_rfl)
    obtain ⟨hang_p, hsp, hup⟩ := hCp hw_r hz_sh.symm (S.hshad_past M hM) (by simpa [orbitAt_zero] using hang_m 0 (Nat.zero_le _))
    -- Single-region contraction helpers on `(-∞, 0]`, `[0, M*n]`, `[M*n, ∞)`
    have hS_past : ∀ {l j : ℤ}, l ≤ j → j ≤ 0 →
        norm2 (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l))) ≤
          B * Real.exp (-(2 * η_G) * ((j - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) := fun {l j} hlj hj0 => by
      set a := (-l).toNat; set b := (-j).toNat
      have ha : l = -(a : ℤ) := by omega
      have hb : j = -(b : ℤ) := by omega
      have hba : b ≤ a := by omega
      have h1 := hsp a b hba
      rw [← ha, ← hb] at h1
      have hsd : (segDist M S.n l : ℝ) = (a : ℝ) := by
        unfold segDist; split_ifs with hlt hle
        · rfl
        · have : a = 0 := by omega
          simp [this]
        · omega
      refine h1.trans (mul_le_mul hCp_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
      have hab_r : ((a - b : ℕ) : ℝ) = ((j - l : ℤ) : ℝ) := by
        rw [Nat.cast_sub hba]
        have : (a : ℤ) - (b : ℤ) = j - l := by omega
        exact_mod_cast this
      rw [hsd, hab_r]; have hjl_nn : (0 : ℝ) ≤ ((j - l : ℤ) : ℝ) := by exact_mod_cast Int.sub_nonneg.mpr hlj
      nlinarith only [hrate_p, hjl_nn]
    have hS_mid : ∀ {l j : ℤ}, 0 ≤ l → l ≤ j → j ≤ ((M * S.n : ℕ) : ℤ) →
        norm2 (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l))) ≤
          B * Real.exp (-(2 * η_G) * ((j - l : ℤ) : ℝ)) := fun {l j} hl0 hlj hjM => by
      set a := l.toNat; set b := j.toNat
      have ha : l = (a : ℤ) := by omega
      have hb : j = (b : ℤ) := by omega
      have h1 := (hcon_m a b (by omega) (by omega)).1
      rw [← ha, ← hb] at h1
      refine h1.trans (mul_le_mul hCm_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
      have hab_r : ((b - a : ℕ) : ℝ) = ((j - l : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega : a ≤ b)]
        have : (b : ℤ) - (a : ℤ) = j - l := by omega
        exact_mod_cast this
      rw [hab_r]; have hjl_nn : (0 : ℝ) ≤ ((j - l : ℤ) : ℝ) := by exact_mod_cast Int.sub_nonneg.mpr hlj
      nlinarith only [h2η_le_m, hjl_nn]
    have hS_fut : ∀ {l j : ℤ}, ((M * S.n : ℕ) : ℤ) ≤ l → l ≤ j →
        norm2 (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l))) ≤
          B * Real.exp (-(2 * η_G) * ((j - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) := fun {l j} hMl hlj => by
      set a := (l - ((M * S.n : ℕ) : ℤ)).toNat; set b := (j - ((M * S.n : ℕ) : ℤ)).toNat
      have ha : l = ((M * S.n : ℕ) : ℤ) + (a : ℤ) := by omega
      have hb : j = ((M * S.n : ℕ) : ℤ) + (b : ℤ) := by omega
      have hab : a ≤ b := by omega
      have h1 := hsf a b hab
      rw [cocycleStep_shift, ← orbitAt_add, ← ha, ← hb] at h1
      have hsd : (segDist M S.n l : ℝ) = (a : ℝ) := by
        unfold segDist; split_ifs with hlt hle
        · omega
        · have : a = 0 := by omega
          simp [this]
        · rfl
      refine h1.trans (mul_le_mul hCf_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
      have hab_r : ((b - a : ℕ) : ℝ) = ((j - l : ℤ) : ℝ) := by
        rw [Nat.cast_sub hab]
        have : (b : ℤ) - (a : ℤ) = j - l := by omega
        exact_mod_cast this
      rw [hsd, hab_r]; have hjl_nn : (0 : ℝ) ≤ ((j - l : ℤ) : ℝ) := by exact_mod_cast Int.sub_nonneg.mpr hlj
      nlinarith only [hrate_f, hjl_nn]
    have hU_past : ∀ {j l : ℤ}, j ≤ l → l ≤ 0 →
        norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) ≤
          B * Real.exp (-(2 * η_G) * ((l - j : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) := fun {j l} hjl hl0 => by
      set a := (-l).toNat; set b := (-j).toNat
      have ha : l = -(a : ℤ) := by omega
      have hb : j = -(b : ℤ) := by omega
      have hab : a ≤ b := by omega
      have h1 := hup a b hab
      rw [← ha, ← hb] at h1
      have hsd : (segDist M S.n l : ℝ) = (a : ℝ) := by
        unfold segDist; split_ifs with hlt hle
        · rfl
        · have : a = 0 := by omega
          simp [this]
        · omega
      refine h1.trans (mul_le_mul hCp_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
      have hab_r : ((b - a : ℕ) : ℝ) = ((l - j : ℤ) : ℝ) := by
        rw [Nat.cast_sub hab]
        have : (b : ℤ) - (a : ℤ) = l - j := by omega
        exact_mod_cast this
      rw [hsd, hab_r]; have hlj_nn : (0 : ℝ) ≤ ((l - j : ℤ) : ℝ) := by exact_mod_cast Int.sub_nonneg.mpr hjl
      nlinarith only [hrate_p, hlj_nn]
    have hU_mid : ∀ {j l : ℤ}, 0 ≤ j → j ≤ l → l ≤ ((M * S.n : ℕ) : ℤ) →
        norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) ≤
          B * Real.exp (-(2 * η_G) * ((l - j : ℤ) : ℝ)) := fun {j l} hj0 hjl hlM => by
      set a := j.toNat; set b := l.toNat
      have ha : j = (a : ℤ) := by omega
      have hb : l = (b : ℤ) := by omega
      have h1 := (hcon_m a b (by omega) (by omega)).2
      rw [← ha, ← hb] at h1
      refine h1.trans (mul_le_mul hCm_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
      have hab_r : ((b - a : ℕ) : ℝ) = ((l - j : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega : a ≤ b)]
        have : (b : ℤ) - (a : ℤ) = l - j := by omega
        exact_mod_cast this
      rw [hab_r]; have hlj_nn : (0 : ℝ) ≤ ((l - j : ℤ) : ℝ) := by exact_mod_cast Int.sub_nonneg.mpr hjl
      nlinarith only [h2η_le_m, hlj_nn]
    have hU_fut : ∀ {j l : ℤ}, ((M * S.n : ℕ) : ℤ) ≤ j → j ≤ l →
        norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) ≤
          B * Real.exp (-(2 * η_G) * ((l - j : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) := fun {j l} hMj hjl => by
      set a := (j - ((M * S.n : ℕ) : ℤ)).toNat; set b := (l - ((M * S.n : ℕ) : ℤ)).toNat
      have ha : j = ((M * S.n : ℕ) : ℤ) + (a : ℤ) := by omega
      have hb : l = ((M * S.n : ℕ) : ℤ) + (b : ℤ) := by omega
      have hab : a ≤ b := by omega
      have h1 := huf a b hab
      rw [cocycleStep_shift, ← orbitAt_add, ← ha, ← hb] at h1
      have hsd : (segDist M S.n l : ℝ) = (b : ℝ) := by
        unfold segDist; split_ifs with hlt hle
        · omega
        · have : b = 0 := by omega
          simp [this]
        · rfl
      refine h1.trans (mul_le_mul hCf_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
      have hab_r : ((b - a : ℕ) : ℝ) = ((l - j : ℤ) : ℝ) := by
        rw [Nat.cast_sub hab]
        have : (b : ℤ) - (a : ℤ) = l - j := by omega
        exact_mod_cast this
      rw [hsd, hab_r]; have hlj_nn : (0 : ℝ) ≤ ((l - j : ℤ) : ℝ) := by exact_mod_cast Int.sub_nonneg.mpr hjl
      nlinarith only [hrate_f, hlj_nn]
    have hsd0 : segDist M S.n 0 = 0 := by unfold segDist; split_ifs <;> omega
    have hsdM : segDist M S.n ((M * S.n : ℕ) : ℤ) = 0 := by unfold segDist; split_ifs <;> omega
    refine ⟨?_, ?_, ?_⟩
    · -- Angle bound on all `j : ℤ`
      intro j
      by_cases hj0 : j < 0
      · set k := (-j).toNat
        have hk : j = -(k : ℤ) := by omega
        have hsd : segDist M S.n j = k := by unfold segDist; simp [hj0, k]
        have h1 := hang_p k; rw [← hk] at h1
        rw [hsd]; exact h1.trans (mul_le_mul_of_nonneg_right (hCp_le.trans hB_le_B3) (Real.exp_nonneg _))
      · by_cases hjM : j ≤ ((M * S.n : ℕ) : ℤ)
        · set k := j.toNat
          have hk : j = (k : ℤ) := by omega
          have h1 := inv_anti₀ hcmid (hang_m k (by omega))
          rw [← hk] at h1
          have hsd : segDist M S.n j = 0 := by unfold segDist; simp only [hj0, hjM, ↓reduceIte]
          rw [hsd, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          exact h1.trans (hcm_le.trans hB_le_B3)
        · set k := (j - ((M * S.n : ℕ) : ℤ)).toNat
          have hk : j = ((M * S.n : ℕ) : ℤ) + (k : ℤ) := by omega
          have hsd : segDist M S.n j = k := by unfold segDist; simp only [hj0, hjM, ↓reduceIte, k]
          have h1 := hang_f k; rw [← orbitAt_add, ← hk] at h1
          rw [hsd]; exact h1.trans (mul_le_mul_of_nonneg_right (hCf_le.trans hB_le_B3) (Real.exp_nonneg _))
    · -- Global forward-stable contraction `l ≤ j`
      intro l j hlj
      by_cases hl0 : l < 0
      · by_cases hj0 : j ≤ 0
        · exact (hS_past hlj hj0).trans (mul_le_mul_of_nonneg_right hB_le_B3 (Real.exp_nonneg _))
        · by_cases hjM : j ≤ ((M * S.n : ℕ) : ℤ)
          · rw [cocycleStep_unitS_norm_mul hw_r l 0 j]
            calc _ ≤ (B * Real.exp (-(2 * η_G) * ((0 - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ))) *
                    (B * Real.exp (-(2 * η_G) * ((j - 0 : ℤ) : ℝ))) :=
                  mul_le_mul (hS_past (by omega) le_rfl) (hS_mid le_rfl (by omega) hjM) (norm2_nonneg' _) (by positivity)
              _ = B ^ 2 * (Real.exp (-(2 * η_G) * ((0 - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) *
                    Real.exp (-(2 * η_G) * ((j - 0 : ℤ) : ℝ))) := by ring
              _ = B ^ 2 * Real.exp (-(2 * η_G) * ((j - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) := by
                  rw [← Real.exp_add]; congr 2; push_cast; ring
              _ ≤ B ^ 3 * _ := mul_le_mul_of_nonneg_right hB2_le_B3 (Real.exp_nonneg _)
          · rw [cocycleStep_unitS_norm_mul hw_r l ((M * S.n : ℕ) : ℤ) j,
                cocycleStep_unitS_norm_mul hw_r l 0 ((M * S.n : ℕ) : ℤ)]
            have h1 := hS_past (by omega : l ≤ 0) le_rfl
            have h2 := hS_mid le_rfl (Int.natCast_nonneg (M * S.n)) le_rfl
            have h3 := hS_fut le_rfl (by omega : ((M * S.n : ℕ) : ℤ) ≤ j)
            rw [hsdM, Nat.cast_zero, mul_zero, add_zero] at h3
            calc _ ≤ ((B * Real.exp (-(2 * η_G) * ((0 - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ))) *
                    (B * Real.exp (-(2 * η_G) * ((((M * S.n : ℕ) : ℤ) - 0 : ℤ) : ℝ)))) *
                    (B * Real.exp (-(2 * η_G) * ((j - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ))) :=
                  mul_le_mul (mul_le_mul h1 h2 (norm2_nonneg' _) (by positivity)) h3 (norm2_nonneg' _) (by positivity)
              _ = B ^ 3 * (Real.exp (-(2 * η_G) * ((0 - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) *
                    Real.exp (-(2 * η_G) * ((((M * S.n : ℕ) : ℤ) - 0 : ℤ) : ℝ)) *
                    Real.exp (-(2 * η_G) * ((j - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ))) := by ring
              _ = B ^ 3 * Real.exp (-(2 * η_G) * ((j - l : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 2; push_cast; ring
      · by_cases hlM : l ≤ ((M * S.n : ℕ) : ℤ)
        · have hsd_l : segDist M S.n l = 0 := by unfold segDist; simp only [hl0, hlM, ↓reduceIte]
          by_cases hjM : j ≤ ((M * S.n : ℕ) : ℤ)
          · rw [hsd_l, Nat.cast_zero, mul_zero, add_zero]
            exact (hS_mid (by omega) hlj hjM).trans (mul_le_mul_of_nonneg_right hB_le_B3 (Real.exp_nonneg _))
          · rw [hsd_l, Nat.cast_zero, mul_zero, add_zero, cocycleStep_unitS_norm_mul hw_r l ((M * S.n : ℕ) : ℤ) j]
            have h3 := hS_fut le_rfl (by omega : ((M * S.n : ℕ) : ℤ) ≤ j)
            rw [hsdM, Nat.cast_zero, mul_zero, add_zero] at h3
            calc _ ≤ (B * Real.exp (-(2 * η_G) * ((((M * S.n : ℕ) : ℤ) - l : ℤ) : ℝ))) *
                    (B * Real.exp (-(2 * η_G) * ((j - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ))) :=
                  mul_le_mul (hS_mid (by omega) hlM le_rfl) h3 (norm2_nonneg' _) (by positivity)
              _ = B ^ 2 * (Real.exp (-(2 * η_G) * ((((M * S.n : ℕ) : ℤ) - l : ℤ) : ℝ)) *
                    Real.exp (-(2 * η_G) * ((j - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ))) := by ring
              _ = B ^ 2 * Real.exp (-(2 * η_G) * ((j - l : ℤ) : ℝ)) := by
                  rw [← Real.exp_add]; congr 2; push_cast; ring
              _ ≤ B ^ 3 * _ := mul_le_mul_of_nonneg_right hB2_le_B3 (Real.exp_nonneg _)
        · exact (hS_fut (by omega) hlj).trans (mul_le_mul_of_nonneg_right hB_le_B3 (Real.exp_nonneg _))
    · -- Global backward-unstable contraction `j ≤ l`
      intro j l hjl
      by_cases hl0 : l ≤ 0
      · exact (hU_past hjl hl0).trans (mul_le_mul_of_nonneg_right hB_le_B3 (Real.exp_nonneg _))
      · by_cases hlM : l ≤ ((M * S.n : ℕ) : ℤ)
        · have hsd_l : segDist M S.n l = 0 := by unfold segDist; simp only [show ¬ l < 0 by omega, hlM, ↓reduceIte]
          by_cases hj0 : 0 ≤ j
          · rw [hsd_l, Nat.cast_zero, mul_zero, add_zero]
            exact (hU_mid hj0 hjl hlM).trans (mul_le_mul_of_nonneg_right hB_le_B3 (Real.exp_nonneg _))
          · rw [hsd_l, Nat.cast_zero, mul_zero, add_zero, cocycleStep_unitU_norm_mul hw_r l 0 j]
            have h2 := hU_past (by omega : j ≤ 0) le_rfl
            rw [hsd0, Nat.cast_zero, mul_zero, add_zero] at h2
            calc _ ≤ (B * Real.exp (-(2 * η_G) * ((l - 0 : ℤ) : ℝ))) *
                    (B * Real.exp (-(2 * η_G) * ((0 - j : ℤ) : ℝ))) :=
                  mul_le_mul (hU_mid le_rfl (by omega) hlM) h2 (norm2_nonneg' _) (by positivity)
              _ = B ^ 2 * (Real.exp (-(2 * η_G) * ((l - 0 : ℤ) : ℝ)) *
                    Real.exp (-(2 * η_G) * ((0 - j : ℤ) : ℝ))) := by ring
              _ = B ^ 2 * Real.exp (-(2 * η_G) * ((l - j : ℤ) : ℝ)) := by
                  rw [← Real.exp_add]; congr 2; push_cast; ring
              _ ≤ B ^ 3 * _ := mul_le_mul_of_nonneg_right hB2_le_B3 (Real.exp_nonneg _)
        · by_cases hjM : ((M * S.n : ℕ) : ℤ) ≤ j
          · exact (hU_fut hjM hjl).trans (mul_le_mul_of_nonneg_right hB_le_B3 (Real.exp_nonneg _))
          · by_cases hj0 : 0 ≤ j
            · rw [cocycleStep_unitU_norm_mul hw_r l ((M * S.n : ℕ) : ℤ) j]
              calc _ ≤ (B * Real.exp (-(2 * η_G) * ((l - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ))) *
                      (B * Real.exp (-(2 * η_G) * ((((M * S.n : ℕ) : ℤ) - j : ℤ) : ℝ))) :=
                    mul_le_mul (hU_fut le_rfl (by omega)) (hU_mid hj0 (by omega) le_rfl) (norm2_nonneg' _) (by positivity)
                _ = B ^ 2 * (Real.exp (-(2 * η_G) * ((l - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) *
                      Real.exp (-(2 * η_G) * ((((M * S.n : ℕ) : ℤ) - j : ℤ) : ℝ))) := by ring
                _ = B ^ 2 * Real.exp (-(2 * η_G) * ((l - j : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) := by
                    rw [← Real.exp_add]; congr 2; push_cast; ring
                _ ≤ B ^ 3 * _ := mul_le_mul_of_nonneg_right hB2_le_B3 (Real.exp_nonneg _)
            · rw [cocycleStep_unitU_norm_mul hw_r l 0 j,
                  cocycleStep_unitU_norm_mul hw_r l ((M * S.n : ℕ) : ℤ) 0]
              have h1 := hU_fut le_rfl (by omega : ((M * S.n : ℕ) : ℤ) ≤ l)
              have h2 := hU_mid le_rfl (Int.natCast_nonneg (M * S.n)) le_rfl
              have h3 := hU_past (by omega : j ≤ 0) le_rfl
              rw [hsd0, Nat.cast_zero, mul_zero, add_zero] at h3
              calc _ ≤ ((B * Real.exp (-(2 * η_G) * ((l - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ))) *
                      (B * Real.exp (-(2 * η_G) * ((((M * S.n : ℕ) : ℤ) - 0 : ℤ) : ℝ)))) *
                      (B * Real.exp (-(2 * η_G) * ((0 - j : ℤ) : ℝ))) :=
                    mul_le_mul (mul_le_mul h1 h2 (norm2_nonneg' _) (by positivity)) h3 (norm2_nonneg' _) (by positivity)
                _ = B ^ 3 * (Real.exp (-(2 * η_G) * ((l - ((M * S.n : ℕ) : ℤ) : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) *
                      Real.exp (-(2 * η_G) * ((((M * S.n : ℕ) : ℤ) - 0 : ℤ) : ℝ)) *
                      Real.exp (-(2 * η_G) * ((0 - j : ℤ) : ℝ))) := by ring
                _ = B ^ 3 * Real.exp (-(2 * η_G) * ((l - j : ℤ) : ℝ) + ε * (segDist M S.n l : ℝ)) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 2; push_cast; ring
  refine ⟨{
    C_line := C_line, β_line := β_line, η_G := η_G,
    hC_line := hCline_pos, hβ_line := hβline_pos, hη_G := hηG_pos,
    hw_reg := hw_reg,
    hshad := fun M hM j => by
      intro w; unfold refOrbit refDist
      split_ifs with hj0 hjM
      · set k := (-j).toNat
        have hk : j = -(k : ℤ) := by omega
        rw [hk, orbitAt_neg_nat, orbitAt_neg_nat]
        refine ⟨?_, S.hshad_past M hM k⟩
        have hinv_fst : ∀ m : ℕ, ((scheduleInvMap A d)^[m] w).1 = ((scheduleInvMap A d)^[m] S.z).1 := fun m => by
          induction m with
          | zero => exact hz_sh.symm
          | succ m ihm =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            simp only [scheduleInvMap, scheduleRev, scheduleMap, ihm]
        exact hinv_fst k
      · set k := j.toNat
        have hk : j = (k : ℤ) := by omega
        rw [hk, orbitAt_nat, orbitAt_nat]
        refine ⟨by simpa only [orbitAt_nat] using orbitAt_nat_fst_eq A d (show w.1 = p_tor.1 from rfl) k, ?_⟩
        have h := S.hshad_mid M hM k (by omega)
        rwa [Nat.cast_min, Nat.cast_sub (by omega : k ≤ M * S.n), Nat.cast_mul]
      · set k := (j - ((M * S.n : ℕ) : ℤ)).toNat
        have hk : j = ((M * S.n + k : ℕ) : ℤ) := by omega
        have hk' : j - ((M * S.n : ℕ) : ℤ) = (k : ℤ) := by omega
        rw [hk', hk, orbitAt_nat, orbitAt_nat, add_comm (M * S.n), Function.iterate_add_apply]
        have hsh_k := orbitAt_nat_fst_eq A d (hsh_end M hM) k
        rw [orbitAt_nat, orbitAt_nat, orbitAt_nat] at hsh_k
        exact ⟨hsh_k, by rw [← Function.iterate_add_apply, add_comm]; exact S.hshad_fut M hM k⟩
    hline := fun M hM j => by
      intro w
      have hw_r : w ∈ scheduleRegSet A d := hw_reg M hM
      obtain ⟨hang_m, hline_m, _⟩ := hmid_all M hM
      have hw_end_r : orbitAt A d w ((M * S.n : ℕ) : ℤ) ∈ scheduleRegSet A d :=
        scheduleRegSet_orbitAt hw_r ((M * S.n : ℕ) : ℤ)
      unfold refOrbit refDist
      split_ifs with hj0 hjM
      · set k := (-j).toNat
        have hk : j = -(k : ℤ) := by omega
        rw [hk]
        have hp := hpast_lines hw_r hz_sh.symm (S.hshad_past M hM) (by simpa [orbitAt_zero] using hang_m 0 (Nat.zero_le _)) k
        have hCe : C_past * Real.exp (-β_past * (k : ℝ)) ≤ C_line * Real.exp (-β_line * (k : ℝ)) :=
          mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
            (Real.exp_le_exp.mpr (by have : β_line ≤ β_past := (min_le_right _ _).trans (min_le_right _ _); nlinarith only [this, Nat.cast_nonneg (α := ℝ) k]))
            (Real.exp_nonneg _) hCline_pos.le
        exact ⟨hp.1.trans hCe, hp.2.trans hCe⟩
      · set k := j.toNat
        have hk : j = (k : ℤ) := by omega
        rw [hk]
        have hm := hline_m k (by omega)
        have hCe : C_mid * Real.exp (-β_mid * ((min k (M * S.n - k) : ℕ) : ℝ)) ≤
            C_line * Real.exp (-β_line * ((min k (M * S.n - k) : ℕ) : ℝ)) :=
          mul_le_mul (le_max_left _ _)
            (Real.exp_le_exp.mpr (by have : β_line ≤ β_mid := min_le_left _ _; nlinarith only [this, Nat.cast_nonneg (α := ℝ) (min k (M * S.n - k))]))
            (Real.exp_nonneg _) hCline_pos.le
        exact ⟨hm.1.trans hCe, hm.2.trans hCe⟩
      · set k := (j - ((M * S.n : ℕ) : ℤ)).toNat
        have hk : j = ((M * S.n : ℕ) : ℤ) + (k : ℤ) := by omega
        have hk' : j - ((M * S.n : ℕ) : ℤ) = (k : ℤ) := by omega
        rw [hk', hk]
        have hf := hfut_lines hw_end_r (hsh_end M hM) (hshad_fut_shift M hM) (hang_m (M * S.n) le_rfl) k
        rw [← orbitAt_add] at hf
        have hCe : C_fut * Real.exp (-β_fut * (k : ℝ)) ≤ C_line * Real.exp (-β_line * (k : ℝ)) :=
          mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
            (Real.exp_le_exp.mpr (by have : β_line ≤ β_fut := (min_le_right _ _).trans (min_le_left _ _); nlinarith only [this, Nat.cast_nonneg (α := ℝ) k]))
            (Real.exp_nonneg _) hCline_pos.le
        exact ⟨hf.1.trans hCe, hf.2.trans hCe⟩
    hcon := hcon_all,
    hgreen := fun ε hε hε_le => by
      obtain ⟨C_h, hCh_pos, hCh⟩ := hcon_all (ε / 2) (half_pos hε) (by linarith only [hε_le, hε])
      refine ⟨4 * C_h ^ 2, by positivity, fun M hM j l => ?_⟩
      intro w
      obtain ⟨hang, hcs, hcu⟩ := hCh M hM
      have h1 := matNorm2_greenKernel_le (hw_reg M hM) j l
        (C_ang := C_h * Real.exp (ε / 2 * (segDist M S.n l : ℝ)))
        (C_con := C_h * Real.exp (-η_G * |((j - l : ℤ) : ℝ)| + ε / 2 * (segDist M S.n l : ℝ)))
        (mul_nonneg hCh_pos.le (Real.exp_nonneg _))
        (hang l)
        (fun hlj => (hcs l j hlj).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have hnn : (0 : ℝ) ≤ (j : ℝ) - (l : ℝ) := sub_nonneg.mpr (by exact_mod_cast hlj)
          rw [Int.cast_sub, abs_of_nonneg hnn]
          nlinarith only [hηG_pos, hnn])) hCh_pos.le))
        (fun hjlt => (hcu j l hjlt.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have hneg : (j : ℝ) - (l : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hjlt.le)
          rw [Int.cast_sub, Int.cast_sub, abs_of_nonpos hneg]
          nlinarith only [hηG_pos, hneg])) hCh_pos.le))
      refine h1.trans_eq ?_
      calc 4 * (C_h * Real.exp (ε / 2 * (segDist M S.n l : ℝ)) *
              (C_h * Real.exp (-η_G * |((j - l : ℤ) : ℝ)| + ε / 2 * (segDist M S.n l : ℝ))))
          = 4 * C_h ^ 2 * (Real.exp (ε / 2 * (segDist M S.n l : ℝ)) *
              Real.exp (-η_G * |((j - l : ℤ) : ℝ)| + ε / 2 * (segDist M S.n l : ℝ))) := by ring
        _ = 4 * C_h ^ 2 * Real.exp (-η_G * |((j - l : ℤ) : ℝ)| + ε * (segDist M S.n l : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
  }⟩

end SmallParameterStandardMap.Rigidity.R09
