module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e1c_PairTightness
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a2a_ArmContext
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b3a1_GlobalBadBranch

@[expose] public section

/-!
# `R18` Step 7c1a: Stage-Independent Triangle Constant & Universal Tight `BaseGoodPair`

Provides the stage-independent regularity base consumed by both `R12` exclusions:
1. `unif_triangle_bound_symm`: proves a stage-independent `C_T ≥ 2` (depending ONLY on `C_B ≥ 2`)
   for the symmetric triangle transfer bound `‖T_{a, b'}‖ ≤ C_T (2 + |m|)^{C_T} exp(Δ_a + Δ_{b'} - 2 m)`.
2. `BaseGoodPair` & `exists_uniform_baseGoodPair`: bundles all universal tight pair properties
   (`hj2`, `hcons`, `hdense`, `hnotB`, `habs_u`, `habs_uj`, `hstep_poly`, `hdepth`, `htri`,
   `hdisk0`, `hdiskj`, `hstep_L`, `hstep_R`, `hΔ0`, `hΔj`) into a single measurable event whose
   complement in `pairMeas SL` has measure `≤ ε` uniformly across all stages `(SD, SL)`.
3. `BaseGoodPair.hstep_pk_of_large`: derives the peak step-bound inequality `hstep_pk`
   automatically whenever the peak depth `Δ_pk` exceeds an explicit `(C_B, κ)`-threshold.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Stage-Independent Symmetric Triangle Transfer Bound -/

private lemma rpow_depth_poly_bound_unif {C_B m r d : ℝ} (hCB : 2 ≤ C_B)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (h : d ^ (4 / 5 : ℝ) ≤ C_B * (|m| + r + 1 + C_B)) :
    2 + d ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + r)) ^ (5 / 4 : ℝ) := by
  have hm : 0 ≤ |m| := abs_nonneg m
  have h1 : |m| + r + 1 + C_B ≤ C_B * (2 + |m|) * (1 + r) := by
    have hmul : (2 + |m|) * (1 + r) = 2 + |m| + 2 * r + |m| * r := by ring
    nlinarith [mul_nonneg hm hr]
  have h2 : C_B * (|m| + r + 1 + C_B) ≤ C_B ^ 2 * (2 + |m|) * (1 + r) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ C_B)
    linarith
  have hd_le : d ≤ (C_B ^ 2 * (2 + |m|) * (1 + r)) ^ (5 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hd _) (h.trans h2) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [← Real.rpow_mul hd, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    exact hpow
  have hbase_ge1 : (1 : ℝ) ≤ C_B ^ 2 * (2 + |m|) * (1 + r) := by
    have hCB2 : (4 : ℝ) ≤ C_B ^ 2 := by nlinarith
    have hmr : (2 : ℝ) ≤ (2 + |m|) * (1 + r) := by nlinarith [mul_nonneg hm hr]
    nlinarith
  have h3_ge : (3 : ℝ) ≤ (3 : ℝ) ^ (5 / 4 : ℝ) := by
    calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ ≤ (3 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3split : (3 * C_B ^ 2 * (2 + |m|) * (1 + r)) ^ (5 / 4 : ℝ) =
      (3 : ℝ) ^ (5 / 4 : ℝ) * (C_B ^ 2 * (2 + |m|) * (1 + r)) ^ (5 / 4 : ℝ) := by
    rw [show 3 * C_B ^ 2 * (2 + |m|) * (1 + r) = 3 * (C_B ^ 2 * (2 + |m|) * (1 + r)) by ring,
      Real.mul_rpow (by norm_num) (by linarith)]
  have hpow_ge1 : (1 : ℝ) ≤ (C_B ^ 2 * (2 + |m|) * (1 + r)) ^ (5 / 4 : ℝ) :=
    Real.one_le_rpow hbase_ge1 (by norm_num)
  nlinarith

/-- Stage-independent triangle transfer constant `C_T ≥ 2` depending ONLY on `C_B ≥ 2`, valid for
every `k`, every `SectionStageData`, every consistent section orbit, and both directions `a ≤ b'`
and `b' ≤ a`. -/
theorem unif_triangle_bound_symm {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {C_B : ℝ} (hCB : 2 ≤ C_B) :
    ∃ C_T : ℝ, 2 ≤ C_T ∧
      ∀ {k : ℝ} (_SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
        {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
        IsConsistentSectionOrbit F k orb h e →
        (∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
          C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
        (∀ i : ℕ, i ≤ j →
          ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
        ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
          (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
          eucOpNorm (transferMat (F.sec k).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
            C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m) := by
  let p_exp : ℝ := (5 / 4 : ℝ) * (C_B + 1)
  let p_nat : ℕ := ⌈p_exp⌉₊
  have hp_le : p_exp ≤ (p_nat : ℝ) := Nat.le_ceil p_exp
  have hsum_k : Summable fun r : ℕ => ((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ)) := by
    have hgeom : Summable fun r : ℕ => Real.exp (-(1 / 2 : ℝ) * (r : ℝ)) := by
      have h1 : ∀ r : ℕ, Real.exp (-(1 / 2 : ℝ) * (r : ℝ)) = (Real.exp (-(1 / 2 : ℝ))) ^ r := fun r => by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      simp_rw [h1]
      exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_)
      (hgeom.mul_left ((2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp (1 / 2 : ℝ)))
    have hpow_le : (1 + (r : ℝ)) ^ p_nat ≤
        (2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp ((1 / 2 : ℝ) * (1 + (r : ℝ))) := by
      have h1 := Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * (1 + (r : ℝ))) (by positivity) p_nat
      have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p_nat))).mp h1
      rw [mul_pow] at hmul
      have h2p : (2 : ℝ) ^ p_nat * ((1 / 2 : ℝ) ^ p_nat) = 1 := by rw [← mul_pow]; norm_num
      calc (1 + (r : ℝ)) ^ p_nat
          = (2 : ℝ) ^ p_nat * ((1 / 2 : ℝ) ^ p_nat * (1 + (r : ℝ)) ^ p_nat) := by
            rw [← mul_assoc, h2p, one_mul]
        _ ≤ (2 : ℝ) ^ p_nat * (Real.exp ((1 / 2 : ℝ) * (1 + (r : ℝ))) * (p_nat.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp ((1 / 2 : ℝ) * (1 + (r : ℝ))) := by ring
    calc ((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))
        ≤ ((2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp ((1 / 2 : ℝ) * (1 + (r : ℝ)))) *
            Real.exp (-(r : ℝ)) := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = ((2 : ℝ) ^ p_nat * (p_nat.factorial : ℝ) * Real.exp (1 / 2 : ℝ)) *
            Real.exp (-(1 / 2 : ℝ) * (r : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add,
            show (1 / 2 : ℝ) * (1 + (r : ℝ)) + -(r : ℝ) = (1 / 2 : ℝ) + -(1 / 2 : ℝ) * (r : ℝ) by ring,
            Real.exp_add]; ring
  set S_k : ℝ := ∑' r : ℕ, ((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))
  have hSk_nn : 0 ≤ S_k := tsum_nonneg fun _ => by positivity
  set K_pre : ℝ := 16 * C_B * (3 * C_B ^ 2) ^ p_exp
  set C_T : ℝ := max (max 2 (p_nat : ℝ)) (2 + K_pre * S_k)
  have hCT2 : 2 ≤ C_T := (le_max_left 2 _).trans (le_max_left _ _)
  have hCTp : (p_nat : ℝ) ≤ C_T := (le_max_right 2 _).trans (le_max_left _ _)
  have hCT_sum : 2 + K_pre * S_k ≤ C_T := le_max_right _ _
  refine ⟨C_T, hCT2, fun {k} SD {orb h e u j} hcons hstep hdepth {a b'} {m} haj hbj hm => ?_⟩
  -- Prove the forward direction `x ≤ y`, then symmetrize via `eucOpNorm_transferMat_symm`.
  have hfwd : ∀ {x y : ℕ}, x ≤ y → y ≤ j →
      (∀ i : ℕ, x ≤ i → i ≤ y → m ≤ h (i : ℤ) - u) →
      eucOpNorm (transferMat (F.sec k).returnDeriv orb (x : ℤ) (y : ℤ)) ≤
        C_T * (2 + |m|) ^ C_T * Real.exp ((h (x : ℤ) - u) + (h (y : ℤ) - u) - 2 * m) := by
    intro x y hxy hyj hmxy
    let Δ (t : ℤ) : ℝ := h t - u
    have hmain := transferMat_unipotent_shear_sum hcons u (x : ℤ) (y - x)
    rw [show (x : ℤ) + ((y - x : ℕ) : ℤ) = (y : ℤ) by omega] at hmain
    have hmx : m ≤ Δ (x : ℤ) := hmxy x le_rfl hxy
    have hmy : m ≤ Δ (y : ℤ) := hmxy y hxy le_rfl
    have hdiag1 : Real.exp (Δ (y : ℤ) - Δ (x : ℤ)) ≤ Real.exp (Δ (x : ℤ) + Δ (y : ℤ) - 2 * m) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdiag2 : Real.exp (Δ (x : ℤ) - Δ (y : ℤ)) ≤ Real.exp (Δ (x : ℤ) + Δ (y : ℤ) - 2 * m) :=
      Real.exp_le_exp.mpr (by linarith)
    let grp (r : ℕ) : Finset ℕ := (Finset.range (y - x)).filter
      fun s => ⌊Δ ((x + s : ℕ) : ℤ) - m⌋₊ = r
    have hterm_le : ∀ r : ℕ, ∀ s ∈ grp r,
        sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) *
          Real.exp (-Δ ((x : ℤ) + (s : ℤ)) - Δ ((x : ℤ) + (s : ℤ) + 1)) ≤
          (2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
            Real.exp (-2 * m - (r : ℝ)) := fun r s hs => by
      rw [Finset.mem_filter, Finset.mem_range] at hs
      have hi_le : x + s ≤ j := by omega
      have hΔ_ge : m + (r : ℝ) ≤ Δ ((x + s : ℕ) : ℤ) := by
        have hnn : 0 ≤ Δ ((x + s : ℕ) : ℤ) - m := sub_nonneg.mpr (hmxy (x + s) (by omega) (by omega))
        have := Nat.floor_le hnn; rw [hs.2] at this; linarith
      have hΔ_lt : Δ ((x + s : ℕ) : ℤ) < m + (r : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (Δ ((x + s : ℕ) : ℤ) - m); rw [hs.2] at this; linarith
      have hΔ_next : m ≤ Δ ((x + s + 1 : ℕ) : ℤ) := hmxy (x + s + 1) (by omega) (by omega)
      let d_i : ℕ := min (x + s) (j - (x + s))
      have hd_rpow : (d_i : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (|m| + (r : ℝ) + 1 + C_B) := by
        have hd1 := hdepth (x + s) hi_le
        have hcast : min ((x + s : ℕ) : ℝ) ((j : ℝ) - ((x + s : ℕ) : ℝ)) = (d_i : ℝ) := by
          dsimp only [d_i]; rw [Nat.cast_min, Nat.cast_sub hi_le]
        rw [hcast] at hd1
        have hm_le : m ≤ |m| := le_abs_self m
        have hdiv_le : (d_i : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ |m| + (r : ℝ) + 1 + C_B := by
          dsimp only [Δ] at hΔ_lt; linarith
        exact ((div_le_iff₀ (by linarith : 0 < C_B)).mp hdiv_le).trans_eq (by ring)
      have hd_le : 2 + (d_i : ℝ) ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) :=
        rpow_depth_poly_bound_unif hCB (Nat.cast_nonneg r) (Nat.cast_nonneg d_i) hd_rpow
      have hnorm_s : sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) ≤
          2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B) := by
        have h1 : sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) ≤
            2 * (F.sec k).stepBound (orb ((x : ℤ) + (s : ℤ))) :=
          returnDeriv_opNorm_le_two_stepBound SD (hcons.2 ((x : ℤ) + (s : ℤ))).1
        have h2 := hstep ((x : ℤ) + (s : ℤ))
        have hmin_eq : min ((((x : ℤ) + (s : ℤ)).natAbs : ℕ) : ℝ)
            ((((((x : ℤ) + (s : ℤ)) - (j : ℤ)).natAbs : ℕ)) : ℝ) = (d_i : ℝ) := by
          have h1' : ((x : ℤ) + (s : ℤ)).natAbs = x + s := by omega
          have h2' : (((x : ℤ) + (s : ℤ)) - (j : ℤ)).natAbs = j - (x + s) := by omega
          rw [h1', h2', ← Nat.cast_min]
        rw [hmin_eq] at h2
        calc sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ))))
            ≤ 2 * (C_B * (2 + (d_i : ℝ)) ^ C_B) := h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
          _ ≤ 2 * (C_B * ((3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ)) ^ C_B) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hd_le (by linarith)) (by linarith)) zero_le_two
          _ = 2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B) := by
              rw [← Real.rpow_mul (by positivity), ← mul_assoc]
      have hexp_s : Real.exp (-Δ ((x : ℤ) + (s : ℤ)) - Δ ((x : ℤ) + (s : ℤ) + 1)) ≤
          Real.exp (-2 * m - (r : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [show ((x : ℤ) + (s : ℤ)) = ((x + s : ℕ) : ℤ) by omega,
          show ((x + s : ℕ) : ℤ) + 1 = ((x + s + 1 : ℕ) : ℤ) by omega]; linarith
      exact mul_le_mul hnorm_s hexp_s (Real.exp_pos _).le (by positivity)
    have hcard_le : ∀ r : ℕ, ((grp r).card : ℝ) ≤
        4 * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) := fun r => by
      let D_r : ℕ := ⌊(3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ)⌋₊
      have hsub : grp r ⊆ (Finset.range (D_r + 1)).image (fun i => i - x) ∪
          (Finset.range (D_r + 1)).image (fun i => j - i - x) := by
        intro s hs; rw [Finset.mem_filter, Finset.mem_range] at hs
        have hi_le : x + s ≤ j := by omega
        have hΔ_lt : Δ ((x + s : ℕ) : ℤ) < m + (r : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (Δ ((x + s : ℕ) : ℤ) - m); rw [hs.2] at this; linarith
        let d_i : ℕ := min (x + s) (j - (x + s))
        have hd_rpow : (d_i : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (|m| + (r : ℝ) + 1 + C_B) := by
          have hd1 := hdepth (x + s) hi_le
          have hcast : min ((x + s : ℕ) : ℝ) ((j : ℝ) - ((x + s : ℕ) : ℝ)) = (d_i : ℝ) := by
            dsimp only [d_i]; rw [Nat.cast_min, Nat.cast_sub hi_le]
          rw [hcast] at hd1
          have hm_le : m ≤ |m| := le_abs_self m
          have hdiv_le : (d_i : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ |m| + (r : ℝ) + 1 + C_B := by
            dsimp only [Δ] at hΔ_lt; linarith
          exact ((div_le_iff₀ (by linarith : 0 < C_B)).mp hdiv_le).trans_eq (by ring)
        have hd_nat : d_i ≤ D_r := Nat.le_floor (by
          linarith [rpow_depth_poly_bound_unif hCB (Nat.cast_nonneg r) (Nat.cast_nonneg d_i) hd_rpow])
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        by_cases hle : x + s ≤ j - (x + s)
        · left; refine ⟨x + s, Finset.mem_range.mpr ?_, by omega⟩
          have : d_i = x + s := min_eq_left hle; omega
        · right; refine ⟨j - (x + s), Finset.mem_range.mpr ?_, by omega⟩
          have : d_i = j - (x + s) := min_eq_right (le_of_not_ge hle); omega
      have hcard_nat : (grp r).card ≤ 2 * (D_r + 1) :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by rw [Finset.card_range]; ring)))
      have hDr_le : (D_r : ℝ) ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg (by positivity) _)
      have hge1 : (1 : ℝ) ≤ (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) := by
        have h1 : 1 ≤ (2 + |m|) * (1 + (r : ℝ)) := by nlinarith [abs_nonneg m, Nat.cast_nonneg (α := ℝ) r]
        have h2 : 1 ≤ 3 * C_B ^ 2 := by nlinarith
        exact Real.one_le_rpow (by nlinarith) (by norm_num)
      calc ((grp r).card : ℝ) ≤ (2 * (D_r + 1) : ℕ) := by exact_mod_cast hcard_nat
        _ = 2 * ((D_r : ℝ) + 1) := by push_cast; ring
        _ ≤ 4 * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) := by linarith
    let R_max : ℕ := (Finset.range (y - x)).sup (fun s => ⌊Δ ((x + s : ℕ) : ℤ) - m⌋₊) + 1
    have hpart : ∑ s ∈ Finset.range (y - x),
        sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) *
          Real.exp (-Δ ((x : ℤ) + (s : ℤ)) - Δ ((x : ℤ) + (s : ℤ) + 1)) ≤
        K_pre * (2 + |m|) ^ p_nat * S_k * Real.exp (-2 * m) := by
      have hsplit : (∑ s ∈ Finset.range (y - x),
          sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) *
            Real.exp (-Δ ((x : ℤ) + (s : ℤ)) - Δ ((x : ℤ) + (s : ℤ) + 1))) =
          ∑ r ∈ Finset.range R_max, ∑ s ∈ grp r,
            sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) *
              Real.exp (-Δ ((x : ℤ) + (s : ℤ)) - Δ ((x : ℤ) + (s : ℤ) + 1)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => ⌊Δ ((x + s : ℕ) : ℤ) - m⌋₊)
          (t := Finset.range R_max) fun s hs =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun s => ⌊Δ ((x + s : ℕ) : ℤ) - m⌋₊) hs))]
      rw [hsplit]
      have hgrp_le : ∀ r ∈ Finset.range R_max,
          (∑ s ∈ grp r, sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) *
            Real.exp (-Δ ((x : ℤ) + (s : ℤ)) - Δ ((x : ℤ) + (s : ℤ) + 1))) ≤
          (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
            (((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))) := fun r _ => by
        calc (∑ s ∈ grp r, sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) *
                Real.exp (-Δ ((x : ℤ) + (s : ℤ)) - Δ ((x : ℤ) + (s : ℤ) + 1)))
            ≤ ∑ _s ∈ grp r, (2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
                Real.exp (-2 * m - (r : ℝ)) := Finset.sum_le_sum (hterm_le r)
          _ = ((grp r).card : ℝ) * ((2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
                Real.exp (-2 * m - (r : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ)) *
                ((2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
                  Real.exp (-2 * m - (r : ℝ))) :=
              mul_le_mul_of_nonneg_right (hcard_le r) (by positivity)
          _ = (8 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp) *
                (Real.exp (-2 * m) * Real.exp (-(r : ℝ))) := by
              rw [show -2 * m - (r : ℝ) = -2 * m + -(r : ℝ) by ring, Real.exp_add]
              have hpow : (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) *
                  (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B) =
                  (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp := by
                rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [p_exp]; ring
              calc (4 * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ)) *
                    (2 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B) *
                      (Real.exp (-2 * m) * Real.exp (-(r : ℝ))))
                  = 8 * C_B * ((3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ (5 / 4 : ℝ) *
                      (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ ((5 / 4 : ℝ) * C_B)) *
                      (Real.exp (-2 * m) * Real.exp (-(r : ℝ))) := by ring
                _ = (8 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp) *
                      (Real.exp (-2 * m) * Real.exp (-(r : ℝ))) := by rw [hpow]
          _ ≤ (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
                (((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))) := by
              have hfac : (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp ≤
                  (3 * C_B ^ 2) ^ p_exp * (2 + |m|) ^ p_nat * (1 + (r : ℝ)) ^ p_nat := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)]
                have hm_p : (2 + |m|) ^ p_exp ≤ (2 + |m|) ^ p_nat := by
                  rw [← Real.rpow_natCast]
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg m]) hp_le
                have hr_p : (1 + (r : ℝ)) ^ p_exp ≤ (1 + (r : ℝ)) ^ p_nat := by
                  rw [← Real.rpow_natCast]
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) hp_le
                exact mul_le_mul (mul_le_mul_of_nonneg_left hm_p (Real.rpow_nonneg (by positivity) _))
                  hr_p (Real.rpow_nonneg (by positivity) _) (by positivity)
              calc (8 * C_B * (3 * C_B ^ 2 * (2 + |m|) * (1 + (r : ℝ))) ^ p_exp) *
                    (Real.exp (-2 * m) * Real.exp (-(r : ℝ)))
                  ≤ (16 * C_B * ((3 * C_B ^ 2) ^ p_exp * (2 + |m|) ^ p_nat * (1 + (r : ℝ)) ^ p_nat)) *
                    (Real.exp (-2 * m) * Real.exp (-(r : ℝ))) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul (by linarith : 8 * C_B ≤ 16 * C_B) hfac
                        (Real.rpow_nonneg (by positivity) _) (by positivity))
                      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                _ = (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
                    (((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))) := by dsimp only [K_pre]; ring
      calc (∑ r ∈ Finset.range R_max, ∑ s ∈ grp r,
              sl2OpNorm ((F.sec k).returnDeriv (orb ((x : ℤ) + (s : ℤ)))) *
                Real.exp (-Δ ((x : ℤ) + (s : ℤ)) - Δ ((x : ℤ) + (s : ℤ) + 1)))
          ≤ ∑ r ∈ Finset.range R_max, (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
              (((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ))) := Finset.sum_le_sum hgrp_le
        _ = (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) *
              ∑ r ∈ Finset.range R_max, ((1 + (r : ℝ)) ^ p_nat) * Real.exp (-(r : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (K_pre * (2 + |m|) ^ p_nat * Real.exp (-2 * m)) * S_k :=
            mul_le_mul_of_nonneg_left (hsum_k.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
        _ = K_pre * (2 + |m|) ^ p_nat * S_k * Real.exp (-2 * m) := by ring
    have hpow_CT : (2 + |m|) ^ p_nat ≤ (2 + |m|) ^ C_T := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg m]) hCTp
    have h1_le_pow : (1 : ℝ) ≤ (2 + |m|) ^ C_T :=
      Real.one_le_rpow (by linarith [abs_nonneg m]) (by linarith)
    calc eucOpNorm (transferMat (F.sec k).returnDeriv orb (x : ℤ) (y : ℤ))
        ≤ Real.exp (Δ (x : ℤ) + Δ (y : ℤ) - 2 * m) + Real.exp (Δ (x : ℤ) + Δ (y : ℤ) - 2 * m) +
          Real.exp (Δ (x : ℤ) + Δ (y : ℤ)) * (K_pre * (2 + |m|) ^ p_nat * S_k * Real.exp (-2 * m)) :=
          hmain.trans (add_le_add (add_le_add hdiag1 hdiag2)
            (mul_le_mul_of_nonneg_left hpart (Real.exp_pos _).le))
      _ = (2 + K_pre * (2 + |m|) ^ p_nat * S_k) * Real.exp (Δ (x : ℤ) + Δ (y : ℤ) - 2 * m) := by
          rw [show Δ (x : ℤ) + Δ (y : ℤ) - 2 * m = (Δ (x : ℤ) + Δ (y : ℤ)) + (-2 * m) by ring,
            Real.exp_add]; ring
      _ ≤ (C_T * (2 + |m|) ^ C_T) * Real.exp (Δ (x : ℤ) + Δ (y : ℤ) - 2 * m) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hK : K_pre * (2 + |m|) ^ p_nat * S_k ≤ (K_pre * S_k) * (2 + |m|) ^ C_T := by
            have hKS : 0 ≤ K_pre * S_k := by positivity
            calc K_pre * (2 + |m|) ^ p_nat * S_k = (K_pre * S_k) * (2 + |m|) ^ p_nat := by ring
              _ ≤ (K_pre * S_k) * (2 + |m|) ^ C_T := mul_le_mul_of_nonneg_left hpow_CT hKS
          nlinarith [h1_le_pow, hCT_sum, hK]
  rcases le_total a b' with hab | hba
  · exact hfwd hab hbj (fun i hi1 hi2 => hm i (by rw [min_eq_left hab]; exact hi1) (by rw [max_eq_right hab]; exact hi2))
  · rw [eucOpNorm_transferMat_symm (fun t => (hcons.2 t).2.2.2.1)]
    have h1 := hfwd hba haj (fun i hi1 hi2 => hm i (by rw [min_eq_right hba]; exact hi1) (by rw [max_eq_left hba]; exact hi2))
    rwa [add_comm (h (b' : ℤ) - u) (h (a : ℤ) - u)] at h1

/-! ## 2. Universal Tight `BaseGoodPair` Event & Peak Step-Bound Threshold -/

/-- Measurable universal tight base set on `LiftState Torus × ℝ` at stage `(SD, SL)`.
Every pair `p ∈ BaseGoodPairSet` satisfies all universal fields of `SinglePeakGoodPair`
(consistency, `denseGoodCarrier`, `B_torus` avoidance, `C_B`-tight overshoots, polynomial
`stepBound`, `(4/5)` depth bound, `HasScaleTransferDisks` at `0` and `j`, and uniform triangle
bound with `C_T`). -/
def BaseGoodPairSet {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (B_torus GoodDisk : Set Torus) (C_B : ℝ) : Set (LiftState Torus × ℝ) :=
  let ConsMeas : Set (LiftState Torus) :=
    (toMeasurable SL.ν { x : LiftState Torus | ¬ IsConsistentSectionOrbit F k_s x.1 (SL.H x) x.2.1 })ᶜ
  { p : LiftState Torus × ℝ |
    2 ≤ pairLag (SL.H p.1) p.2 ∧
    p.1 ∈ ConsMeas ∧
    (∀ t : ℤ, p.1.1 t ∈ denseGoodCarrier SD) ∧
    (∀ t : ℤ, p.1.1 t ∉ B_torus) ∧
    p.1.1 0 ∈ GoodDisk ∧
    p.1.1 (pairLag (SL.H p.1) p.2 : ℤ) ∈ GoodDisk ∧
    |p.2| ≤ C_B ∧
    |p.2 - SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)| ≤ C_B ∧
    (∀ t : ℤ, (F.sec k_s).stepBound (p.1.1 t) ≤
      C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B) ∧
    (∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
      ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
        SL.H p.1 (i : ℤ) - p.2) }

lemma measurableSet_baseGoodPairSet {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {B_torus GoodDisk : Set Torus} (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    (C_B : ℝ) :
    MeasurableSet (BaseGoodPairSet SD SL B_torus GoodDisk C_B) := by
  have hlag_m : Measurable (fun p : LiftState Torus × ℝ => pairLag (SL.H p.1) p.2) := measurable_pairLag SL
  have hcoord : ∀ t : ℤ, Measurable (fun p : LiftState Torus × ℝ => p.1.1 t) := fun t =>
    (measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp (measurable_fst.comp measurable_fst)
  have hindex : ∀ {β : Type} [MeasurableSpace β] (g : ℕ → LiftState Torus × ℝ → β),
      (∀ n, Measurable (g n)) → Measurable (fun p : LiftState Torus × ℝ => g (pairLag (SL.H p.1) p.2) p) := by
    intro β _ g hg s hs
    have heq : (fun p : LiftState Torus × ℝ => g (pairLag (SL.H p.1) p.2) p) ⁻¹' s =
        ⋃ n : ℕ, ({ p : LiftState Torus × ℝ | pairLag (SL.H p.1) p.2 = n } ∩ g n ⁻¹' s) := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      ((measurableSet_singleton n).preimage hlag_m).inter (hs.preimage (hg n))
  have hHj_m : Measurable (fun p : LiftState Torus × ℝ => SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)) :=
    hindex (fun n p => SL.H p.1 (n : ℤ)) (fun n => (SL.measurable_H (n : ℤ)).comp measurable_fst)
  have hproj_j : Measurable (fun p : LiftState Torus × ℝ => p.1.1 (pairLag (SL.H p.1) p.2 : ℤ)) :=
    hindex (fun n p => p.1.1 (n : ℤ)) (fun n => hcoord (n : ℤ))
  have hm1 : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 } :=
    measurableSet_le measurable_const hlag_m
  have hm2 : MeasurableSet { p : LiftState Torus × ℝ |
      p.1 ∈ (toMeasurable SL.ν { x : LiftState Torus | ¬ IsConsistentSectionOrbit F k_s x.1 (SL.H x) x.2.1 })ᶜ } :=
    ((measurableSet_toMeasurable _ _).compl).preimage measurable_fst
  have hm3 : MeasurableSet { p : LiftState Torus × ℝ | ∀ t : ℤ, p.1.1 t ∈ denseGoodCarrier SD } := by
    have : { p : LiftState Torus × ℝ | ∀ t : ℤ, p.1.1 t ∈ denseGoodCarrier SD } =
        ⋂ t : ℤ, (fun p : LiftState Torus × ℝ => p.1.1 t) ⁻¹' denseGoodCarrier SD := by ext p; simp
    rw [this]; exact MeasurableSet.iInter fun t => (measurableSet_and_prob_denseGoodCarrier SD).1.preimage (hcoord t)
  have hm4 : MeasurableSet { p : LiftState Torus × ℝ | ∀ t : ℤ, p.1.1 t ∉ B_torus } := by
    have : { p : LiftState Torus × ℝ | ∀ t : ℤ, p.1.1 t ∉ B_torus } =
        ⋂ t : ℤ, (fun p : LiftState Torus × ℝ => p.1.1 t) ⁻¹' B_torusᶜ := by ext p; simp
    rw [this]; exact MeasurableSet.iInter fun t => hBm.compl.preimage (hcoord t)
  have hm5 : MeasurableSet { p : LiftState Torus × ℝ | p.1.1 0 ∈ GoodDisk } := hGDm.preimage (hcoord 0)
  have hm6 : MeasurableSet { p : LiftState Torus × ℝ | p.1.1 (pairLag (SL.H p.1) p.2 : ℤ) ∈ GoodDisk } :=
    hGDm.preimage hproj_j
  have hm7 : MeasurableSet { p : LiftState Torus × ℝ | |p.2| ≤ C_B } :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
  have hm8 : MeasurableSet { p : LiftState Torus × ℝ | |p.2 - SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)| ≤ C_B } :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub hHj_m)) measurable_const
  have hm9 : MeasurableSet { p : LiftState Torus × ℝ | ∀ t : ℤ, (F.sec k_s).stepBound (p.1.1 t) ≤
      C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B } := by
    have : { p : LiftState Torus × ℝ | ∀ t : ℤ, (F.sec k_s).stepBound (p.1.1 t) ≤
        C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B } =
        ⋂ t : ℤ, { p : LiftState Torus × ℝ | (F.sec k_s).stepBound (p.1.1 t) ≤
          C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B } := by ext p; simp
    rw [this]
    refine MeasurableSet.iInter fun t => measurableSet_le ((F.sec k_s).measurable_stepBound.comp (hcoord t)) ?_
    have hrhs : Measurable (fun p : LiftState Torus × ℝ =>
        C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B) :=
      (measurable_of_countable (fun j : ℕ =>
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B)).comp hlag_m
    exact hrhs
  have hm10 : MeasurableSet { p : LiftState Torus × ℝ | ∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
      ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ SL.H p.1 (i : ℤ) - p.2 } := by
    have : { p : LiftState Torus × ℝ | ∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
        ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ SL.H p.1 (i : ℤ) - p.2 } =
        ⋂ i : ℕ, ({ p : LiftState Torus × ℝ | i ≤ pairLag (SL.H p.1) p.2 }ᶜ ∪
          { p : LiftState Torus × ℝ | ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
            SL.H p.1 (i : ℤ) - p.2 }) := by
      ext p; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]; exact forall_congr' fun i => imp_iff_not_or
    rw [this]
    refine MeasurableSet.iInter fun i => (measurableSet_le measurable_const hlag_m).compl.union ?_
    refine measurableSet_le ?_ (((SL.measurable_H (i : ℤ)).comp measurable_fst).sub measurable_snd)
    exact (measurable_of_countable (fun j : ℕ => ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B)).comp hlag_m
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm5.inter (hm6.inter (hm7.inter (hm8.inter (hm9.inter hm10))))))))

/-- Pointwise consequence: every `p ∈ BaseGoodPairSet` satisfies `IsConsistentSectionOrbit`. -/
lemma BaseGoodPairSet.hcons {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {B_torus GoodDisk : Set Torus} {C_B : ℝ} {p : LiftState Torus × ℝ}
    (hp : p ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B) :
    IsConsistentSectionOrbit F k_s p.1.1 (SL.H p.1) p.1.2.1 := by
  by_contra hnc
  exact hp.2.1 (subset_toMeasurable SL.ν _ hnc)

/-- Peak step-bound threshold: whenever `p` satisfies `C_B`-tight polynomial step bounds and
`(4/5)` depth bounds, `stepBound (p.1.1 pk) < exp ((1 - 14 * armPropEps κ) * Δ_pk)` holds for all
sufficiently large peak depths `Δ_pk ≥ peakStepThresh C_B κ`. -/
def peakStepThresh (C_B κ : ℝ) : ℝ :=
  let c : ℝ := (1 - 14 * armPropEps κ) / 2
  let P : ℝ := (5 / 4 : ℝ) * C_B
  let A : ℝ := 2 * C_B * (3 * C_B ^ 2) ^ P
  max 2 (polyExpThresh A P c)

lemma stepBound_pk_lt_of_depth {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {H : ℤ → ℝ} {u : ℝ} {j pk : ℕ} {C_B κ : ℝ}
    (hCB : 6 ≤ C_B) (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1)
    (hpk_le : pk ≤ j)
    (hstep : ∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
      C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B)
    (hdepth : ∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ H (i : ℤ) - u)
    (hΔ_ge : peakStepThresh C_B κ ≤ H (pk : ℤ) - u) :
    (F.sec k_s).stepBound (orb (pk : ℤ)) < Real.exp ((1 - 14 * armPropEps κ) * (H (pk : ℤ) - u)) := by
  set Δ_pk : ℝ := H (pk : ℤ) - u
  have hΔ2 : 2 ≤ Δ_pk := (le_max_left _ _).trans hΔ_ge
  have hc_pos : 0 < (1 - 14 * armPropEps κ) / 2 := by dsimp only [armPropEps]; linarith
  let d_pk : ℕ := min pk (j - pk)
  have hd_rpow : (d_pk : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (|Δ_pk| + 0 + 1 + C_B) := by
    have hd1 := hdepth pk hpk_le
    have hcast : min ((pk : ℕ) : ℝ) ((j : ℝ) - ((pk : ℕ) : ℝ)) = (d_pk : ℝ) := by
      dsimp only [d_pk]; rw [Nat.cast_min, Nat.cast_sub hpk_le]
    rw [hcast] at hd1
    have hdiv : (d_pk : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ |Δ_pk| + 0 + 1 + C_B := by
      dsimp only [Δ_pk] at hd1 ⊢; linarith [le_abs_self (H (pk : ℤ) - u)]
    exact ((div_le_iff₀ (by linarith : 0 < C_B)).mp hdiv).trans_eq (by ring)
  have hd_le : 2 + (d_pk : ℝ) ≤ (3 * C_B ^ 2 * (2 + Δ_pk)) ^ (5 / 4 : ℝ) := by
    have h1 := rpow_depth_poly_bound_unif (by linarith : 2 ≤ C_B) le_rfl (Nat.cast_nonneg d_pk) hd_rpow
    rwa [abs_of_nonneg (by linarith : 0 ≤ Δ_pk), add_zero, mul_one] at h1
  have hmin_eq : min (((pk : ℤ).natAbs : ℕ) : ℝ) (((((pk : ℤ) - (j : ℤ)).natAbs : ℕ)) : ℝ) = (d_pk : ℝ) := by
    have h1 : (pk : ℤ).natAbs = pk := by omega
    have h2 : ((pk : ℤ) - (j : ℤ)).natAbs = j - pk := by omega
    rw [h1, h2, ← Nat.cast_min]
  have hst := hstep (pk : ℤ)
  rw [hmin_eq] at hst
  have hP_nn : 0 ≤ (5 / 4 : ℝ) * C_B := by positivity
  have hpoly := poly_le_exp_of_ge (A := 2 * C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B))
    (P := (5 / 4 : ℝ) * C_B) (c := (1 - 14 * armPropEps κ) / 2)
    (by positivity) hP_nn hc_pos ((le_max_right _ _).trans hΔ_ge)
  have hexp_lt : Real.exp (((1 - 14 * armPropEps κ) / 2) * Δ_pk) <
      Real.exp ((1 - 14 * armPropEps κ) * Δ_pk) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  calc (F.sec k_s).stepBound (orb (pk : ℤ))
      ≤ C_B * (2 + (d_pk : ℝ)) ^ C_B := hst
    _ ≤ C_B * ((3 * C_B ^ 2 * (2 + Δ_pk)) ^ (5 / 4 : ℝ)) ^ C_B :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd_le (by linarith)) (by linarith)
    _ = C_B * (3 * C_B ^ 2 * (2 + Δ_pk)) ^ ((5 / 4 : ℝ) * C_B) := by rw [← Real.rpow_mul (by positivity)]
    _ = C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * (2 + Δ_pk) ^ ((5 / 4 : ℝ) * C_B) := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    _ ≤ (2 * C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B)) * (2 + Δ_pk) ^ ((5 / 4 : ℝ) * C_B) := by
        have : 0 ≤ (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * (2 + Δ_pk) ^ ((5 / 4 : ℝ) * C_B) := by positivity
        nlinarith
    _ ≤ Real.exp (((1 - 14 * armPropEps κ) / 2) * Δ_pk) := hpoly
    _ < Real.exp ((1 - 14 * armPropEps κ) * Δ_pk) := hexp_lt

/-- Uniform stage-independent tightness of `BaseGoodPairSet` on `pairMeas SL` (`R04`, `R06`, `R12`):
given `hC₂ > 0`, `W_const ≥ 1`, `m_min ≥ 2`, and `ε > 0`, produces stage-independent `C_B ≥ 6`,
`C_T ≥ 2`, and `L_cut : ℕ` (`m_min ≤ L_cut`) such that at EVERY stage `(SD, SL)` and for EVERY
measurable `prob`-null `B_torus`, there exists a measurable `GoodDisk ⊆ F.goodCarrier k_s` giving
`HasScaleTransferDisks` at `0` and `j`, with `pairMeas SL (BaseGoodPairSet ...)ᶜ ≤ ofReal ε`. -/
theorem exists_uniform_baseGoodPair {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hC₂ : 0 < C₂) {W_const m_min ε : ℝ} (hW1 : 1 ≤ W_const) (hm_min : 2 ≤ m_min) (hε : 0 < ε) :
    ∃ (C_B C_T : ℝ) (L_cut : ℕ),
      6 ≤ C_B ∧ 2 ≤ C_T ∧ m_min ≤ (L_cut : ℝ) ∧
      (∀ {k_s : ℝ} (_SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
         {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
        IsConsistentSectionOrbit F k_s orb h e →
        (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
          C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
        (∀ i : ℕ, i ≤ j →
          ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
        ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
          (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
          eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
            C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m)) ∧
      (∀ {k_s : ℝ} (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
         (SL : SectionStationaryLift h_mult b C F C₂ k_s)
         {B_torus : Set Torus}, MeasurableSet B_torus → (F.sec k_s).prob B_torus = 0 →
        ∃ GoodDisk : Set Torus,
          MeasurableSet GoodDisk ∧ GoodDisk ⊆ F.goodCarrier k_s ∧
          (∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ)) ∧
          pairMeas SL (BaseGoodPairSet SD SL B_torus GoodDisk C_B)ᶜ ≤ ENNReal.ofReal ε) := by
  obtain ⟨C_B, hCB6, htight⟩ := pairMeas_tight_bounds (F := F) (M₀ := M₀) (M_area := M_area) (C₁ := C₁) hC₂
    (show 0 < ε / 2 by linarith)
  obtain ⟨C_T, hCT2, htri_unif⟩ := unif_triangle_bound_symm (F := F) (M₀ := M₀) (M_area := M_area)
    (C₁ := C₁) (C₂ := C₂) (by linarith : 2 ≤ C_B)
  obtain ⟨C_tail, hCtail_pos, hdisk_unif⟩ := exists_measurable_centered_scaleTransferDisks (F := F)
    (M₀ := M₀) (M_area := M_area) (C₁ := C₁) hC₂ (by linarith : 0 < W_const)
  let δ_req : ℝ := (ε / 4) ^ 2 / (4 + 24 * C₂)
  have hδ_pos : 0 < δ_req := by positivity
  let L_cut : ℕ := max (Nat.ceil m_min) (Nat.ceil (C_tail / δ_req) + 1)
  have hL_ge_m : m_min ≤ (L_cut : ℝ) := (Nat.le_ceil m_min).trans (by exact_mod_cast le_max_left _ _)
  have hL_ge1 : 1 ≤ L_cut := by
    have : (1 : ℝ) ≤ (L_cut : ℝ) := by linarith
    exact_mod_cast this
  have hL_tail : C_tail * (L_cut : ℝ) ^ (-15 : ℝ) ≤ δ_req := by
    have hL_ge_rat : C_tail / δ_req ≤ (L_cut : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right _ _))
    have hL_pos : (0 : ℝ) < (L_cut : ℝ) := by linarith
    have h1 : (L_cut : ℝ) ^ (-15 : ℝ) ≤ (L_cut : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc C_tail * (L_cut : ℝ) ^ (-15 : ℝ) ≤ C_tail * (L_cut : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 hCtail_pos.le
      _ = C_tail / (L_cut : ℝ) := (div_eq_mul_inv _ _).symm
      _ ≤ δ_req := (div_le_iff₀ hL_pos).mpr (by
          have hmul := (div_le_iff₀ hδ_pos).mp hL_ge_rat; nlinarith)
  refine ⟨C_B, C_T, L_cut, hCB6, hCT2, hL_ge_m, htri_unif, fun {k_s} SD SL {B_torus} hBm hB0 => ?_⟩
  obtain ⟨GoodDisk, hGDm, hGDsub, hGDprob, hGDdisk⟩ := hdisk_unif SD L_cut hL_ge1
  refine ⟨GoodDisk, hGDm, hGDsub, hGDdisk, ?_⟩
  -- Helper: any `SL.ν`-null measurable path set `E` gives `pairMeas SL { p | p.1 ∈ E } = 0`.
  have hnull_pair : ∀ {E : Set (LiftState Torus)}, MeasurableSet E → SL.ν E = 0 →
      pairMeas SL { p | p.1 ∈ E } = 0 := fun {E} hEm hE0 => by
    have hle := pairMeas_left_event_le SL hC₂ hEm
    rw [hE0, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at hle
    exact le_antisymm hle bot_le
  -- Helper: `SL.ν { x | x.1 t ∈ S } = (F.sec k_s).prob S` by stationarity + `marg_zero`.
  have hmarg_t : ∀ (t : ℤ) {S : Set Torus}, MeasurableSet S →
      SL.ν { x : LiftState Torus | x.1 t ∈ S } = (F.sec k_s).prob S := fun t {S} hSm => by
    have hpre : { x : LiftState Torus | x.1 t ∈ S } =
        liftShiftZ t ⁻¹' ((fun x : LiftState Torus => x.1 0) ⁻¹' S) := by
      ext x; simp [liftShiftZ]
    have h0m : Measurable (fun x : LiftState Torus => x.1 0) :=
      (measurable_pi_apply (X := fun _ : ℤ => Torus) (0 : ℤ)).comp measurable_fst
    rw [hpre, (liftShiftZ_mp SL t).measure_preimage (hSm.preimage h0m).nullMeasurableSet,
      ← Measure.map_apply h0m hSm, SL.marg_zero]
  -- 1. Consistency null set
  let E_cons : Set (LiftState Torus) :=
    toMeasurable SL.ν { x : LiftState Torus | ¬ IsConsistentSectionOrbit F k_s x.1 (SL.H x) x.2.1 }
  have hE_cons_0 : pairMeas SL { p | p.1 ∈ E_cons } = 0 :=
    hnull_pair (measurableSet_toMeasurable _ _) (by
      rw [measure_toMeasurable]
      have h0 : SL.ν { x : LiftState Torus | ¬ IsConsistentSectionOrbit F k_s x.1 (SL.H x) x.2.1 } = 0 :=
        ae_iff.mp (SL.ae_consistent.mono fun x hx => hx.2.1)
      exact h0)
  -- 2. `denseGoodCarrier` null set
  let E_dense : Set (LiftState Torus) := ⋃ t : ℤ, { x : LiftState Torus | x.1 t ∉ denseGoodCarrier SD }
  have hE_dense_0 : pairMeas SL { p | p.1 ∈ E_dense } = 0 := by
    have hdm := (measurableSet_and_prob_denseGoodCarrier SD).1
    have hd0 : (F.sec k_s).prob (denseGoodCarrier SD)ᶜ = 0 := by
      have := SL.isProb
      have h0m : Measurable (fun x : LiftState Torus => x.1 0) :=
        (measurable_pi_apply (X := fun _ : ℤ => Torus) (0 : ℤ)).comp measurable_fst
      have h1 : SL.ν ((fun x : LiftState Torus => x.1 0) ⁻¹' denseGoodCarrier SD) = 1 := by
        rw [← Measure.map_apply h0m hdm, SL.marg_zero, (measurableSet_and_prob_denseGoodCarrier SD).2]
      rw [← SL.marg_zero, Measure.map_apply h0m hdm.compl, preimage_compl,
        prob_compl_eq_one_sub (hdm.preimage h0m), h1, tsub_self]
    refine hnull_pair (MeasurableSet.iUnion fun t =>
      hdm.compl.preimage ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst)) ?_
    exact measure_iUnion_null fun t => by
      change SL.ν { x : LiftState Torus | x.1 t ∈ (denseGoodCarrier SD)ᶜ } = 0
      rw [hmarg_t t hdm.compl, hd0]
  -- 3. `B_torus` null set
  let E_B : Set (LiftState Torus) := ⋃ t : ℤ, { x : LiftState Torus | x.1 t ∈ B_torus }
  have hE_B_0 : pairMeas SL { p | p.1 ∈ E_B } = 0 := by
    refine hnull_pair (MeasurableSet.iUnion fun t =>
      hBm.preimage ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst)) ?_
    exact measure_iUnion_null fun t => by rw [hmarg_t t hBm, hB0]
  -- 4. `GoodDisk` at `0` and at `j` (`≤ ε / 4` each)
  let E_GD : Set (LiftState Torus) := { x : LiftState Torus | x.1 0 ∉ GoodDisk }
  have hE_GD_m : MeasurableSet E_GD :=
    hGDm.compl.preimage ((measurable_pi_apply (X := fun _ : ℤ => Torus) (0 : ℤ)).comp measurable_fst)
  have hE_GD_le : (SL.ν E_GD).toReal ≤ δ_req := by
    have h1 : SL.ν E_GD = (F.sec k_s).prob GoodDiskᶜ := hmarg_t 0 hGDm.compl
    rw [h1]; exact hGDprob.trans hL_tail
  have hsqrt_le : Real.sqrt (4 + 24 * C₂) * Real.sqrt (SL.ν E_GD).toReal ≤ ε / 4 := by
    have h1 : Real.sqrt (SL.ν E_GD).toReal ≤ Real.sqrt δ_req := Real.sqrt_le_sqrt hE_GD_le
    calc Real.sqrt (4 + 24 * C₂) * Real.sqrt (SL.ν E_GD).toReal
        ≤ Real.sqrt (4 + 24 * C₂) * Real.sqrt δ_req :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt ((4 + 24 * C₂) * δ_req) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((ε / 4) ^ 2) := by
          congr 1; dsimp only [δ_req]; field_simp [(by positivity : (4 + 24 * C₂) ≠ 0)]
      _ = ε / 4 := Real.sqrt_sq (by linarith)
  have hGD0 : pairMeas SL { p | p.1.1 0 ∉ GoodDisk } ≤ ENNReal.ofReal (ε / 4) :=
    (pairMeas_left_event_le SL hC₂ hE_GD_m).trans (ENNReal.ofReal_le_ofReal hsqrt_le)
  have hGDj : pairMeas SL { p | p.1.1 (pairLag (SL.H p.1) p.2 : ℤ) ∉ GoodDisk } ≤ ENNReal.ofReal (ε / 4) := by
    have heq : { p : LiftState Torus × ℝ | p.1.1 (pairLag (SL.H p.1) p.2 : ℤ) ∉ GoodDisk } =
        { p : LiftState Torus × ℝ | (toRightEnd SL p).1 ∈ E_GD } := by
      ext p; simp [toRightEnd, reroot, liftShiftZ, E_GD]
    rw [heq]; exact (pairMeas_right_event_le SL hC₂ hE_GD_m).trans (ENNReal.ofReal_le_ofReal hsqrt_le)
  -- 5. Combine all bad pieces via union bound
  let BadTight : Set (LiftState Torus × ℝ) :=
    { p | ¬ (|p.2| ≤ C_B ∧ |p.2 - SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)| ≤ C_B ∧
      (∀ t : ℤ, (F.sec k_s).stepBound (p.1.1 t) ≤
        C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B) ∧
      (∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
        ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ SL.H p.1 (i : ℤ) - p.2)) }
  have hcov : (BaseGoodPairSet SD SL B_torus GoodDisk C_B)ᶜ ∩ { p | 2 ≤ pairLag (SL.H p.1) p.2 } ⊆
      { p | p.1 ∈ E_cons } ∪ { p | p.1 ∈ E_dense } ∪ { p | p.1 ∈ E_B } ∪
      { p | p.1.1 0 ∉ GoodDisk } ∪ { p | p.1.1 (pairLag (SL.H p.1) p.2 : ℤ) ∉ GoodDisk } ∪ BadTight := by
    intro p ⟨hnot, hlag⟩
    by_contra hnone
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, BadTight] at hnone
    rcases hnone with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    apply hnot
    simp only [BaseGoodPairSet, mem_ofPred_eq]
    refine ⟨hlag, h1, ?_, ?_, h4, h5, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2⟩
    · intro t; by_contra hnt; exact h2 (mem_iUnion.mpr ⟨t, hnt⟩)
    · intro t htB; exact h3 (mem_iUnion.mpr ⟨t, htB⟩)
  have hres : pairMeas SL (BaseGoodPairSet SD SL B_torus GoodDisk C_B)ᶜ ≤
      pairMeas SL ({ p | p.1 ∈ E_cons } ∪ { p | p.1 ∈ E_dense } ∪ { p | p.1 ∈ E_B } ∪
        { p | p.1.1 0 ∉ GoodDisk } ∪ { p | p.1.1 (pairLag (SL.H p.1) p.2 : ℤ) ∉ GoodDisk } ∪ BadTight) := by
    rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL)),
      Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL))]
    exact measure_mono fun p ⟨h1, h2⟩ => ⟨hcov ⟨h1, h2⟩, h2⟩
  have hsum_eps : (0 : ℝ≥0∞) + 0 + 0 + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) +
      ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    simp only [zero_add]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact hres.trans (((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (le_of_eq hE_cons_0) (le_of_eq hE_dense_0)))
          (le_of_eq hE_B_0))) hGD0)) hGDj)) (htight k_s SD SL))).trans_eq hsum_eps)

end

end SmallParameterStandardMap.TwoPeak.R18
