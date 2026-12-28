module

public import SmallParameterStandardMap.Convergence.R22.Step6a3o_GridEntry
public import SmallParameterStandardMap.Convergence.R22.Step6b3_GridLimits

@[expose] public section

/-!
# Record R22 (`30f2d9e1504c6aea`): From Central Block Disks to Both Canonical Profile Jets

The main theorem `SmallParameterStandardMap.centralDiskProfileJets_proof` constructs a marked profile grid
for any two-peak realization with the central disk hypotheses. The grid keeps the original
probability space and both recentered crossings. Its degree is chosen from the shape exponent
before taking any limits at the individual samples.

`R22.Step6.build_grid_inputs` chooses the anchor arcs and the analytic column data once per
row or column. At each entry it uses exact row lifts, corrected column lifts, and the sparse
comparison to supply the scalar and directional derivative limits. The passage to the finite
polynomial family and its measurable grid is `R22.Step6.markedProfileGrid_of_anchor_data`.

The following auxiliary results are also available directly in the `SmallParameterStandardMap` namespace.

1. **Unified three-offset deep-block shape bound & maximum transfer exponent (`R22` Proof L53–67):**
   Proves that at the inner auxiliary offset `β₀ = x / 6`, combining `H_i ≤ 2 m - x / 12 + C`
   and `H_i ≤ λ m + (λ - 1)(x - β₀) + C` (`1 ≤ λ < 2`, `0 ≤ x`) yields the uniform shape bound
   `H_i ≤ (2 - (2 - λ) / 24) m + C`, whose excess above `m` is strictly below `(1 - 35 κ) m` for
   `κ = (2 - λ) / 1000` (`35 / 1000 < 1 / 24`).
2. **Central-disk Taylor degree `(q + 1) κ > 4` & deep-block remainder summability (`R22` L19, L112):**
   Selects `q ≥ 4` with `4 < (q + 1) κ` (`κ = (2 - λ) / 1000`), giving deep-block Taylor remainder
   exponent `3 - (q + 1) κ < -1` and geometric summability `∑_{m ≥ 0} exp((3 - (q + 1) κ) m) < ∞`.
3. **Physical complement `frameComp`, directional profile jet `F^{dir}`, and approximate derivative
   identification (`R22` eq. (23)–(28), L40–41, L138–140):**
   Proves `B.det * det2 (frameComp B y) y = 1` for `y ≠ 0` and `B.det ≠ 0`, linearity of
   `HasApproxDerivAt`, `HasDerivAt.hasApproxDerivAt`, the directional formula reduction
   `F^{dir}(t) = G'(t) + c†(t)` when the past sum equals `Λ det2 E(t) E†(t)`, and simultaneous
   anchor Taylor-polynomial `T_q G` absorption on finite rectangles leaving `L_j` invariant.
-/

namespace SmallParameterStandardMap

open Filter Finset MeasureTheory Set Polynomial
open scoped BigOperators Topology Matrix ENNReal

/-! ## 1. Three-offset deep-block shape bound & central-disk degree (`R22` L19, L53–67, L112) -/

/-- **Unified inner-arm shape bound (`R22` Proof L53–58):**
For `1 ≤ lam < 2` and `0 ≤ x`, if `H_i ≤ 2 * m - x / 12 + C` and
`H_i ≤ lam * m + (lam - 1) * (x - x / 6) + C`, then
`H_i ≤ (2 - (2 - lam) / 24) * m + C`, and the block growth rate `1 - (2 - lam) / 24` is strictly
less than `1 - 35 * ((2 - lam) / 1000)`. -/
theorem inner_arm_unified_shape_bound {lam x m H_i C : ℝ}
    (_hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hx : 0 ≤ x)
    (h1 : H_i ≤ 2 * m - x / 12 + C)
    (h2 : H_i ≤ lam * m + (lam - 1) * (x - x / 6) + C) :
    let κ : ℝ := (2 - lam) / 1000
    H_i ≤ (2 - (2 - lam) / 24) * m + C ∧
      (2 - (2 - lam) / 24) - 1 < 1 - 35 * κ := by
  intro κ
  have hgap : 0 < 2 - lam := by linarith
  refine ⟨?_, ?_⟩
  · by_cases hm : m ≤ 2 * x / (2 - lam)
    · have hmul : (2 - lam) * m ≤ 2 * x := by
        have h' := (le_div_iff₀ hgap).mp hm
        linarith
      linarith
    · have hm' : 2 * x / (2 - lam) < m := lt_of_not_ge hm
      have hmul : 2 * x < (2 - lam) * m := by
        have h' := (div_lt_iff₀ hgap).mp hm'
        linarith
      have hlam_le : (lam - 1) * (x - x / 6) ≤ (5 / 6 : ℝ) * x := by
        nlinarith
      linarith
  · dsimp [κ]
    linarith

/-- **Central-disk subtraction degree (`R22` Statement item 3, L19 & Proof L112–113):**
For every `1 ≤ lam < 2`, setting `κ = (2 - lam) / 1000 > 0`, there exists `q : ℕ` with `4 ≤ q`,
`4 < (q + 1) * κ`, `3 - (q + 1) * κ < -1`, and geometric summability of
`m ↦ exp((3 - (q + 1) * κ) * m)`. -/
theorem exists_central_disk_degree (lam : ℝ) (_hlam1 : 1 ≤ lam) (hlam2 : lam < 2) :
    let κ : ℝ := (2 - lam) / 1000
    ∃ q : ℕ, 4 ≤ q ∧ 4 < (q + 1 : ℝ) * κ ∧
      3 - (q + 1 : ℝ) * κ < -1 ∧
      Summable (fun m : ℕ => Real.exp ((3 - (q + 1 : ℝ) * κ) * (m : ℝ))) := by
  intro κ
  have hκ : 0 < κ := by dsimp [κ]; linarith
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (4 / κ)
  let q : ℕ := max 4 q₀
  have hq4 : 4 ≤ q := le_max_left 4 q₀
  have hqκ : 4 < (q + 1 : ℝ) * κ := by
    have hlt : 4 / κ < (q + 1 : ℝ) := by
      calc 4 / κ < (q₀ : ℝ) := hq₀
        _ ≤ (q : ℝ) := Nat.cast_le.mpr (le_max_right 4 q₀)
        _ < (q : ℝ) + 1 := lt_add_one _
    exact (div_lt_iff₀ hκ).mp hlt
  have hneg : 3 - (q + 1 : ℝ) * κ < -1 := by linarith
  refine ⟨q, hq4, hqκ, hneg, ?_⟩
  have hr0 : 0 ≤ Real.exp (3 - (q + 1 : ℝ) * κ) := (Real.exp_pos _).le
  have hr1 : Real.exp (3 - (q + 1 : ℝ) * κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine (summable_geometric_of_lt_one hr0 hr1).congr fun m => ?_
  rw [← Real.exp_natCast_mul, mul_comm (m : ℝ)]

/-! ## 2. Physical complement `frameComp` and directional profile jet (`R22` eq. (23)–(28)) -/

/-- For any invertible `2 × 2` frame `B` (`B.det ≠ 0`) and nonzero velocity `y ≠ 0`,
`matApp B y ≠ 0` and `B.det * det2 (frameComp B y) y = 1` (`R22` L28, `R23` eq. (24), `R27` eq. (22)). -/
theorem frameComp_det2_self {B : Matrix (Fin 2) (Fin 2) ℝ} {y : ℝ × ℝ}
    (hB : B.det ≠ 0) (hy : y ≠ 0) :
    matApp B y ≠ 0 ∧ B.det * det2 (frameComp B y) y = 1 := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hBy : matApp B y ≠ 0 := by
    intro hzero
    apply hy
    have hinv : matApp B⁻¹ (matApp B y) = y := by
      have hm : matApp (B⁻¹ * B) y = matApp B⁻¹ (matApp B y) := by
        ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [← hm, Matrix.nonsing_inv_mul B hu]
      ext <;> simp [matApp]
    rw [hzero] at hinv
    rw [← hinv]
    ext <;> simp [matApp]
  refine ⟨hBy, ?_⟩
  unfold frameComp
  have hpush : det2 (matApp B (matApp B⁻¹ (eucComp (matApp B y)))) (matApp B y) =
      B.det * det2 (matApp B⁻¹ (eucComp (matApp B y))) y := by
    rw [Matrix.det_fin_two]
    unfold det2 matApp
    dsimp only
    ring
  have hcancel : matApp B (matApp B⁻¹ (eucComp (matApp B y))) = eucComp (matApp B y) := by
    have hm : matApp (B * B⁻¹) (eucComp (matApp B y)) =
        matApp B (matApp B⁻¹ (eucComp (matApp B y))) := by
      ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [← hm, Matrix.mul_nonsing_inv B hu]
    ext <;> simp [matApp]
  rw [hcancel] at hpush
  rw [← hpush]
  have heuc : det2 (eucComp (matApp B y)) (matApp B y) = 1 := by
    have hpos : 0 < normSq2 (matApp B y) := by
      unfold normSq2
      by_cases h1 : (matApp B y).1 = 0
      · have h2 : (matApp B y).2 ≠ 0 := fun h2 => hBy (Prod.ext h1 h2)
        linarith [sq_pos_of_ne_zero h2, sq_nonneg (matApp B y).1]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (matApp B y).2]
    have hne : normSq2 (matApp B y) ≠ 0 := hpos.ne'
    unfold det2 eucComp
    dsimp only
    have hnum : (matApp B y).2 / normSq2 (matApp B y) * (matApp B y).2 -
        -(matApp B y).1 / normSq2 (matApp B y) * (matApp B y).1 =
        normSq2 (matApp B y) / normSq2 (matApp B y) := by
      unfold normSq2; ring
    rw [hnum, div_self hne]
  exact heuc

/-- An ordinary Fréchet/1D derivative `HasDerivAt g g' x` implies `HasApproxDerivAt g g' x`
(the outlier set is empty on a sufficiently small interval around `x`). -/
lemma HasDerivAt.hasApproxDerivAt {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasApproxDerivAt g g' x := by
  intro ε hε
  have hsmall : ∀ᶠ t in 𝓝 x, |g t - g x - g' * (t - x)| ≤ (ε / 2) * |t - x| := by
    have hd := hg.hasFDerivAt.isLittleO.bound (show (0 : ℝ) < ε / 2 by linarith)
    filter_upwards [hd] with t ht
    simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using ht
  rw [Metric.eventually_nhds_iff] at hsmall
  obtain ⟨δ, hδ_pos, hδ⟩ := hsmall
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
  have hempty : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g t - g x - g' * (t - x)| } = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    rcases ht with ⟨ht1, ht2⟩
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht1.1, ht1.2, hr.2]
    have hle := hδ hdist
    have habs : 0 ≤ |t - x| := abs_nonneg _
    nlinarith
  change 0 = (volume _).toReal / (2 * r)
  rw [hempty]
  simp

/-- Approximate derivative is additive (`HasApproxDerivAt`). -/
lemma HasApproxDerivAt.add {f g : ℝ → ℝ} {df dg x : ℝ}
    (hf : HasApproxDerivAt f df x) (hg : HasApproxDerivAt g dg x) :
    HasApproxDerivAt (fun t => f t + g t) (df + dg) x := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hf2 := hf (ε / 2) hε2
  have hg2 := hg (ε / 2) hε2
  have hnonneg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ (volume { t ∈ Icc (x - r) (x + r) |
        ε * |t - x| < |(f t + g t) - (f x + g x) - (df + dg) * (t - x)| }).toReal / (2 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  refine squeeze_zero' hnonneg ?_ (by simpa only [add_zero] using hf2.add hg2)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let Sf := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |f t - f x - df * (t - x)| }
  let Sg := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |g t - g x - dg * (t - x)| }
  let Sfg := { t ∈ Icc (x - r) (x + r) |
      ε * |t - x| < |(f t + g t) - (f x + g x) - (df + dg) * (t - x)| }
  have hsub : Sfg ⊆ Sf ∪ Sg := by
    intro t ht
    by_contra hnot
    have hnot1 : t ∉ Sf := fun h => hnot (Or.inl h)
    have hnot2 : t ∉ Sg := fun h => hnot (Or.inr h)
    have h1 : |f t - f x - df * (t - x)| ≤ (ε / 2) * |t - x| :=
      le_of_not_gt fun hgt => hnot1 ⟨ht.1, hgt⟩
    have h2 : |g t - g x - dg * (t - x)| ≤ (ε / 2) * |t - x| :=
      le_of_not_gt fun hgt => hnot2 ⟨ht.1, hgt⟩
    have hrew : (f t + g t) - (f x + g x) - (df + dg) * (t - x) =
        (f t - f x - df * (t - x)) + (g t - g x - dg * (t - x)) := by ring
    have htri : |(f t + g t) - (f x + g x) - (df + dg) * (t - x)| ≤ ε * |t - x| := by
      rw [hrew]
      calc |(f t - f x - df * (t - x)) + (g t - g x - dg * (t - x))|
          ≤ |f t - f x - df * (t - x)| + |g t - g x - dg * (t - x)| := abs_add_le _ _
        _ ≤ (ε / 2) * |t - x| + (ε / 2) * |t - x| := add_le_add h1 h2
        _ = ε * |t - x| := by ring
    linarith [ht.2]
  have hfin_f : volume Sf ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Set.sep_subset (Set.Icc (x - r) (x + r)) _))
  have hfin_g : volume Sg ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Set.sep_subset (Set.Icc (x - r) (x + r)) _))
  have hfin_u : volume (Sf ∪ Sg) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_g⟩) (measure_union_le Sf Sg)
  have hvol_le : (volume Sfg).toReal ≤ (volume Sf).toReal + (volume Sg).toReal := by
    calc (volume Sfg).toReal
        ≤ (volume (Sf ∪ Sg)).toReal := ENNReal.toReal_mono hfin_u (measure_mono hsub)
      _ ≤ (volume Sf + volume Sg).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_g⟩) (measure_union_le Sf Sg)
      _ = (volume Sf).toReal + (volume Sg).toReal := ENNReal.toReal_add hfin_f hfin_g
  calc (volume Sfg).toReal / (2 * r)
      ≤ ((volume Sf).toReal + (volume Sg).toReal) / (2 * r) :=
        div_le_div_of_nonneg_right hvol_le (by positivity)
    _ = (volume Sf).toReal / (2 * r) + (volume Sg).toReal / (2 * r) := add_div _ _ _

/-- **Directional profile jet equals approximate derivative (`R22` L40–41 & Proof L140, `R28` L63):**
Let `E = D₀ + c • y₀` satisfy the physical normalization `Λ * det2 E y₀ = 1` (`Λ ≠ 0`).
If `pastSum = Λ * det2 E E_dag` where `E_dag = D₀' + c • y₀' + c_dag • y₀` (the product-rule
approximate derivative of `D₀ + c y₀`), then
`F_dir := G' + pastSum - Λ * det2 E (D₀' + c • y₀')` equals `G' + c_dag`, and whenever
`HasDerivAt G G' t` and `HasApproxDerivAt cFn c_dag t`, the full canonical profile
`F(s) = G(s) + cFn(s)` satisfies `HasApproxDerivAt (fun s => G s + cFn s) F_dir t`. -/
theorem directional_profile_eq_approxDeriv
    {G cFn : ℝ → ℝ} {t G' c_dag Λ pastSum : ℝ}
    {E _D₀ y₀ D₀' y₀' : ℝ × ℝ}
    (hnorm : Λ * det2 E y₀ = 1)
    (hpast : pastSum = Λ * det2 E ((D₀' + cFn t • y₀') + c_dag • y₀))
    (hG : HasDerivAt G G' t)
    (hc : HasApproxDerivAt cFn c_dag t) :
    let F_dir : ℝ := G' + pastSum - Λ * det2 E (D₀' + cFn t • y₀')
    F_dir = G' + c_dag ∧ HasApproxDerivAt (fun s => G s + cFn s) F_dir t := by
  intro F_dir
  have hdet_split :
      Λ * det2 E ((D₀' + cFn t • y₀') + c_dag • y₀) =
        Λ * det2 E (D₀' + cFn t • y₀') + c_dag := by
    have hlin : det2 E ((D₀' + cFn t • y₀') + c_dag • y₀) =
        det2 E (D₀' + cFn t • y₀') + c_dag * det2 E y₀ := by
      unfold det2
      change E.1 * ((D₀' + cFn t • y₀').2 + c_dag * y₀.2) -
        E.2 * ((D₀' + cFn t • y₀').1 + c_dag * y₀.1) = _
      ring
    rw [hlin, mul_add]
    have hterm : Λ * (c_dag * det2 E y₀) = c_dag * (Λ * det2 E y₀) := by ring
    rw [hterm, hnorm, mul_one]
  have heq : F_dir = G' + c_dag := by
    dsimp [F_dir]
    rw [hpast, hdet_split]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (HasDerivAt.hasApproxDerivAt hG).add hc

/-- **Canonical Taylor subtraction transfer to full profile jets (`R22` eq. (31)–(39) & L140):**
If the finite-orbit evaluated jets converge on an `(r × c)` rectangle to
`(F_A i (t j) - (T_A i).eval (t j), F_A_dir i (t j) - (T_A i)'.eval (t j))` and
`(F_B j (s i) - (T_B j).eval (s i), F_B_dir j (s i) - (T_B j)'.eval (s i))` where the anchor
Taylor polynomials `T_A i, T_B j` have degree `≤ q ≤ m`, and satisfy the `R21` rectangle
equations with polynomials `p₀, q₀, L` of degree `≤ m`, then subtracting `T_A i` from `p₀ i`
and `T_B j` from `q₀ j` yields exact degree-`≤ m` polynomials `(p, q, L)` satisfying
`F_A i (t j) + p_i(t j) = F_B j (s i) + q_j(s i)` and
`F_A_dir i (t j) + p_i'(t j) = F_B_dir j (s i) + q_j'(s i) + L_j(s i)`. -/
theorem canonical_profile_rectangle_from_taylor_subtracted {r c q m : ℕ}
    (hqm : q ≤ m)
    (F_A F_A_dir : Fin r → ℝ → ℝ)
    (F_B F_B_dir : Fin c → ℝ → ℝ)
    (T_A : Fin r → Polynomial ℝ) (T_B : Fin c → Polynomial ℝ)
    (s : Fin r → ℝ) (t : Fin c → ℝ)
    (p₀ : Fin r → Polynomial ℝ) (q₀ L : Fin c → Polynomial ℝ)
    (hTA : ∀ i, (T_A i).natDegree ≤ q) (hTB : ∀ j, (T_B j).natDegree ≤ q)
    (hp₀ : ∀ i, (p₀ i).natDegree ≤ m) (hq₀ : ∀ j, (q₀ j).natDegree ≤ m)
    (hL : ∀ j, (L j).natDegree ≤ m)
    (hval : ∀ (i : Fin r) (j : Fin c),
      (F_A i (t j) - (T_A i).eval (t j)) + (p₀ i).eval (t j) =
        (F_B j (s i) - (T_B j).eval (s i)) + (q₀ j).eval (s i))
    (hder : ∀ (i : Fin r) (j : Fin c),
      (F_A_dir i (t j) - (Polynomial.derivative (T_A i)).eval (t j)) +
          (Polynomial.derivative (p₀ i)).eval (t j) =
        (F_B_dir j (s i) - (Polynomial.derivative (T_B j)).eval (s i)) +
          (Polynomial.derivative (q₀ j)).eval (s i) + (L j).eval (s i)) :
    ∃ (p : Fin r → Polynomial ℝ) (q : Fin c → Polynomial ℝ),
      (∀ i, (p i).natDegree ≤ m) ∧
      (∀ j, (q j).natDegree ≤ m ∧ (L j).natDegree ≤ m) ∧
      ∀ (i : Fin r) (j : Fin c),
        F_A i (t j) + (p i).eval (t j) = F_B j (s i) + (q j).eval (s i) ∧
        F_A_dir i (t j) + (Polynomial.derivative (p i)).eval (t j) =
          F_B_dir j (s i) + (Polynomial.derivative (q j)).eval (s i) + (L j).eval (s i) := by
  refine ⟨fun i => p₀ i - T_A i, fun j => q₀ j - T_B j, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
  · intro i
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hp₀ i) ((hTA i).trans hqm))
  · intro j
    exact ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (hq₀ j) ((hTB j).trans hqm)), hL j⟩
  · have hv := hval i j
    simp only [eval_sub]
    linarith
  · have hd := hder i j
    simp only [derivative_sub, eval_sub]
    linarith

/-! ## 4. Both profile jets on the marked grid -/

/-- R22. The central block disks give a marked profile grid with the original
recentered crossings and a measure-preserving map from the two-peak array. -/
theorem centralDiskProfileJets_proof : CentralDiskProfileJetsProp := by
  intro hR23 d_plus d_minus h_mult b C F ks D_plus D_minus ℓ
    hSplit hC hDp_pos hDm_gt hks_pos hks_lim hDp hDm T D_all hD_cnt _hD_pos
  let deg := R22.Step6.mkR22Degrees T.lam_ge_one T.lam_lt_two
  exact R22.Step6.markedProfileGrid_of_anchor_data hR23 hSplit hC hDp_pos hDm_gt
    hks_pos hks_lim hDp hDm T hD_cnt deg
    (R22.Step6.build_grid_inputs hR23 hSplit hC hDp_pos hDm_gt
      hks_pos hks_lim hDp hDm T deg)

end SmallParameterStandardMap
