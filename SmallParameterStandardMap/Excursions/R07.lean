module

public import SmallParameterStandardMap.Excursions.R04
public import SmallParameterStandardMap.Excursions.R05
public import SmallParameterStandardMap.Excursions.R06

@[expose] public section

/-!
# Record `R07` (`fb54dbeefe4e30d8`): Invariant Analytic Matching from a Single Peak

Core analytical, contraction, Taylor-tail, and rigidity-contradiction theorems from `R07`
(and its direct application in `R18` Sec "The exclusion at one peak"):
1. 1-separated running-minimum block error telescoping (`R07` eqs. (3)–(4) & L86): propagating
   local output errors `|t| e^{-d_k - 8 ε m_k}` by `M_prop e^{d_k - m'}` across 1-separated block
   starts `m_{k+1} ≤ m_k - 1` telescopes to `M_prop |t| e^{-m' - 8 ε m_K} / (1 - e^{-8 ε})`.
2. Canonical stable curve weighted Banach contraction estimate (`R07` eq. (6) & L103–108): for
   `χ > 0`, `α = 3 χ / 4`, and `0 < η < χ / 32`, `e^{χ + η - 2 α} < 1` and the weighted tail
   operator norm decays as `O(e^{-(α - 2 η) N₀}) → 0`.
3. Unipotent block shear Taylor tail summability (`R07` L147–151): for `(q + 1) ε / 2 > 7`,
   `∑_{m ≥ 0} 2 e^{(5 - (q + 1) ε / 2) m} |t|^{q + 1}` converges geometrically on `|t| ≤ 1`.
4. Opposite-sign physical multiplier exclusion (`R07` L39 & `R18` L111): under
   `VariableLabelRigidityProp` (`γ > 1`), no `CrossingMatchLaw γ D_exc` can carry inward
   opposite-sign physical area multipliers `(sgn · s₁, -sgn · s₂)` (`sgn ≠ 0`) with constant
   schedule on `s > 0` and alternating `(1, γ)` schedule on `s < 0`; hence any nonnegative selection
   mass sequence producing such a match along positive-mass subsequences tends to `0`.
-/

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. 1-separated running-minimum block error telescoping (`R07` eqs. (3)–(4), L86) -/

/-- Propagating local block output errors `≤ |t| * exp (-d k - 8 * ε * m k)` by linear transfer
bounds `≤ M_prop * exp (d k - m')` across `K + 1` blocks whose starting depths satisfy
`m (k + 1) ≤ m k - 1` cancels intermediate output depths `d k` and telescopes geometrically to at
most `M_prop * |t| * exp (-m' - 8 * ε * m_last) / (1 - exp (-8 * ε))`. -/
theorem one_separated_block_error_telescope {K : ℕ}
    (m d : Fin (K + 1) → ℝ) {m' ε M_prop t : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M_prop)
    (h_sep : ∀ k : Fin K,
      m ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ ≤ m ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ - 1) :
    let m_last : ℝ := m ⟨K, Nat.lt_succ_self K⟩
    ∑ k : Fin (K + 1), (M_prop * Real.exp (d k - m')) * (|t| * Real.exp (-d k - 8 * ε * m k)) ≤
      M_prop * |t| * Real.exp (-m' - 8 * ε * m_last) / (1 - Real.exp (-8 * ε)) := by
  intro m_last
  have hm_back : ∀ (r : ℕ) (hr : r ≤ K),
      m_last + (r : ℝ) ≤ m ⟨K - r, Nat.lt_succ_of_le (Nat.sub_le K r)⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [m_last]
    | succ r ih =>
      intro hr1
      have hr : r ≤ K := Nat.le_of_succ_le hr1
      have hr_lt : K - (r + 1) < K := by omega
      have hstep := h_sep ⟨K - (r + 1), hr_lt⟩
      have hidx : (⟨K - (r + 1) + 1, Nat.succ_lt_succ hr_lt⟩ : Fin (K + 1)) =
          ⟨K - r, Nat.lt_succ_of_le (Nat.sub_le K r)⟩ := by
        ext; dsimp only; omega
      rw [hidx] at hstep
      have hprev := ih hr
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have hm_ge : ∀ k : Fin (K + 1), m_last + ((K - k.val : ℕ) : ℝ) ≤ m k := by
    intro k
    have hle : k.val ≤ K := Nat.lt_succ_iff.mp k.isLt
    have h := hm_back (K - k.val) (Nat.sub_le K k.val)
    have hk_eq : (⟨K - (K - k.val), Nat.lt_succ_of_le (Nat.sub_le K (K - k.val))⟩ : Fin (K + 1)) = k := by
      ext; dsimp only; omega
    rwa [hk_eq] at h
  let q : ℝ := Real.exp (-8 * ε)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hterm : ∀ k : Fin (K + 1),
      (M_prop * Real.exp (d k - m')) * (|t| * Real.exp (-d k - 8 * ε * m k)) ≤
        M_prop * |t| * Real.exp (-m' - 8 * ε * m_last) * q ^ (K - k.val) := by
    intro k
    have hexp_cancel :
        (M_prop * Real.exp (d k - m')) * (|t| * Real.exp (-d k - 8 * ε * m k)) =
          M_prop * |t| * Real.exp (-m' - 8 * ε * m k) := by
      have : Real.exp (d k - m') * Real.exp (-d k - 8 * ε * m k) =
          Real.exp (-m' - 8 * ε * m k) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (M_prop * Real.exp (d k - m')) * (|t| * Real.exp (-d k - 8 * ε * m k))
          = M_prop * |t| * (Real.exp (d k - m') * Real.exp (-d k - 8 * ε * m k)) := by ring
        _ = M_prop * |t| * Real.exp (-m' - 8 * ε * m k) := by rw [this]
    rw [hexp_cancel]
    have hq_pow : Real.exp (-m' - 8 * ε * m_last) * q ^ (K - k.val) =
        Real.exp (-m' - 8 * ε * (m_last + ((K - k.val : ℕ) : ℝ))) := by
      dsimp only [q]
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc (M_prop * |t|), hq_pow]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hM (abs_nonneg t))
    have hmk := hm_ge k
    nlinarith
  calc ∑ k : Fin (K + 1), (M_prop * Real.exp (d k - m')) * (|t| * Real.exp (-d k - 8 * ε * m k))
      ≤ ∑ k : Fin (K + 1), M_prop * |t| * Real.exp (-m' - 8 * ε * m_last) * q ^ (K - k.val) :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = M_prop * |t| * Real.exp (-m' - 8 * ε * m_last) * ∑ k : Fin (K + 1), q ^ (K - k.val) := by
        rw [← Finset.mul_sum]
    _ ≤ M_prop * |t| * Real.exp (-m' - 8 * ε * m_last) * ((1 - q)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_eq : (∑ k : Fin (K + 1), q ^ (K - k.val)) = ∑ r ∈ Finset.range (K + 1), q ^ r := by
          refine Finset.sum_bij (fun (k : Fin (K + 1)) _ => K - k.val) ?_ ?_ ?_ ?_
          · intro k _; rw [Finset.mem_range]; omega
          · intro k₁ _ k₂ _ hEq; ext; omega
          · intro r hr
            rw [Finset.mem_range] at hr
            exact ⟨⟨K - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
          · intro _ _; rfl
        rw [hsum_eq, geom_sum_eq hq_lt1.ne]
        have hrew : (q ^ (K + 1) - 1) / (q - 1) = (1 - q ^ (K + 1)) / (1 - q) := by
          have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
          field_simp [hq1, h1q_pos.ne']
          ring
        rw [hrew, div_eq_mul_inv]
        have hpow_nn : 0 ≤ q ^ (K + 1) := pow_nonneg hq_pos.le (K + 1)
        exact mul_le_of_le_one_left (inv_nonneg.mpr h1q_pos.le) (by linarith)
    _ = M_prop * |t| * Real.exp (-m' - 8 * ε * m_last) / (1 - q) := by
        rw [div_eq_mul_inv]

/-! ### 2. Canonical stable curve weighted Banach contraction bound (`R07` eq. (6), L103–108) -/

/-- Weighted contraction factor of the canonical curve tail operator
`Z_i = t Y_i - ∑_{j ≥ i} T_{j+1, i} N_j(Z_j)` (`R07` eq. (6)) at weight `α = 3 χ / 4` and
`0 < η < χ / 32`: the geometric ratio `e^{χ + η - 2 α} < 1`, and for all `i ≥ N₀` the `e^{α i}`-weighted
tail factor is bounded by `e^{χ + η - (α - 2 η) N₀} / (1 - e^{χ + η - 2 α}) → 0` as `N₀ → ∞`. -/
theorem canonical_tail_contraction_rate {χ η : ℝ} (hη_pos : 0 < η)
    (hη_hi : η < χ / 32) :
    let α : ℝ := 3 * χ / 4
    0 < α - 2 * η ∧
    Real.exp (χ + η - 2 * α) < 1 ∧
    (∀ (N₀ i : ℕ), N₀ ≤ i →
      Summable (fun k : ℕ =>
        Real.exp (χ * ((k + 1 : ℕ) : ℝ) + η * ((2 * i + k + 1 : ℕ) : ℝ) -
          2 * α * ((i + k : ℕ) : ℝ))) ∧
      Real.exp (α * (i : ℝ)) *
        (∑' k : ℕ, Real.exp (χ * ((k + 1 : ℕ) : ℝ) + η * ((2 * i + k + 1 : ℕ) : ℝ) -
          2 * α * ((i + k : ℕ) : ℝ))) ≤
        Real.exp (χ + η - (α - 2 * η) * (N₀ : ℝ)) / (1 - Real.exp (χ + η - 2 * α))) ∧
    Tendsto (fun N₀ : ℕ =>
      Real.exp (χ + η - (α - 2 * η) * (N₀ : ℝ)) / (1 - Real.exp (χ + η - 2 * α))) atTop (𝓝 0) := by
  intro α
  have hα2η : 0 < α - 2 * η := by dsimp only [α]; linarith
  have hrate_neg : χ + η - 2 * α < 0 := by dsimp only [α]; linarith
  let r : ℝ := Real.exp (χ + η - 2 * α)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr hrate_neg
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  refine ⟨hα2η, hr_lt1, fun N₀ i hNi => ?_, ?_⟩
  · have hterm_eq : ∀ k : ℕ,
        Real.exp (χ * ((k + 1 : ℕ) : ℝ) + η * ((2 * i + k + 1 : ℕ) : ℝ) -
          2 * α * ((i + k : ℕ) : ℝ)) =
        Real.exp (χ + η - (2 * α - 2 * η) * (i : ℝ)) * r ^ k := by
      intro k
      dsimp only [r]
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr_pos.le hr_lt1
    have hsum : Summable (fun k : ℕ =>
        Real.exp (χ * ((k + 1 : ℕ) : ℝ) + η * ((2 * i + k + 1 : ℕ) : ℝ) -
          2 * α * ((i + k : ℕ) : ℝ))) := by
      simp_rw [hterm_eq]
      exact hgeom.mul_left _
    refine ⟨hsum, ?_⟩
    simp_rw [hterm_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    have hcomb :
        Real.exp (α * (i : ℝ)) * (Real.exp (χ + η - (2 * α - 2 * η) * (i : ℝ)) * (1 - r)⁻¹) =
          Real.exp (χ + η - (α - 2 * η) * (i : ℝ)) / (1 - r) := by
      rw [← mul_assoc, ← Real.exp_add, div_eq_mul_inv]
      congr 2
      ring
    rw [hcomb]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) h1r_pos.le
    have hNi_r : (N₀ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hNi
    nlinarith
  · -- Geometric decay `exp(χ + η) * (exp(-(α - 2η)))^N₀ / (1 - r) → 0` as `N₀ → ∞`
    let q : ℝ := Real.exp (-(α - 2 * η))
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hrew : (fun N₀ : ℕ => Real.exp (χ + η - (α - 2 * η) * (N₀ : ℝ)) / (1 - r)) =
        fun N₀ : ℕ => (Real.exp (χ + η) / (1 - r)) * q ^ N₀ := by
      ext N₀
      dsimp only [q]
      have : Real.exp (χ + η - (α - 2 * η) * (N₀ : ℝ)) =
          Real.exp (χ + η) * (Real.exp (-(α - 2 * η))) ^ N₀ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring
      rw [this]
      ring
    rw [hrew]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq_lt1).const_mul
        (Real.exp (χ + η) / (1 - r))

/-! ### 3. Unipotent block shear Taylor tail summability (`R07` L147–151) -/

/-- When `(q + 1) * ε / 2 > 7`, the high-degree Taylor remainder majorant
`2 * exp ((5 - (q + 1) * ε / 2) * m) * |t| ^ (q + 1)` of large-block unipotent shears is summable
over 1-separated integer depth levels `m`, with tail `≤ 2 e^{(5 - (q + 1) ε / 2) M₀} / (1 - e^{...})`
on `|t| ≤ 1`. -/
theorem unipotent_shear_taylor_tail_summable {ε t : ℝ} {q M₀ : ℕ}
    (hq : 7 < ((q + 1 : ℕ) : ℝ) * ε / 2) (ht : |t| ≤ 1) :
    let β : ℝ := 5 - ((q + 1 : ℕ) : ℝ) * ε / 2
    β < -2 ∧
    Summable (fun m : ℕ => 2 * Real.exp (β * (m : ℝ)) * |t| ^ (q + 1)) ∧
    (∑' k : ℕ, 2 * Real.exp (β * ((M₀ + k : ℕ) : ℝ)) * |t| ^ (q + 1)) ≤
      2 * Real.exp (β * (M₀ : ℝ)) / (1 - Real.exp β) := by
  intro β
  have hβ_lt : β < -2 := by dsimp only [β]; linarith
  have hβ_neg : β < 0 := by linarith
  let r : ℝ := Real.exp β
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr hβ_neg
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hgeom : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr_pos.le hr_lt1
  have hpow_eq : ∀ m : ℕ, Real.exp (β * (m : ℝ)) = r ^ m := by
    intro m
    dsimp only [r]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hsum : Summable (fun m : ℕ => 2 * Real.exp (β * (m : ℝ)) * |t| ^ (q + 1)) := by
    have : (fun m : ℕ => 2 * Real.exp (β * (m : ℝ)) * |t| ^ (q + 1)) =
        fun m : ℕ => (2 * |t| ^ (q + 1)) * r ^ m := by
      ext m; rw [hpow_eq]; ring
    rw [this]
    exact hgeom.mul_left _
  refine ⟨hβ_lt, hsum, ?_⟩
  have htail_eq : ∀ k : ℕ,
      2 * Real.exp (β * ((M₀ + k : ℕ) : ℝ)) * |t| ^ (q + 1) =
        (2 * Real.exp (β * (M₀ : ℝ)) * |t| ^ (q + 1)) * r ^ k := by
    intro k
    rw [Nat.cast_add, mul_add, Real.exp_add, hpow_eq k]
    ring
  simp_rw [htail_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  have ht_pow_le1 : |t| ^ (q + 1) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  calc (2 * Real.exp (β * (M₀ : ℝ)) * |t| ^ (q + 1)) * (1 - r)⁻¹
      ≤ (2 * Real.exp (β * (M₀ : ℝ)) * 1) * (1 - r)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr h1r_pos.le)
        exact mul_le_mul_of_nonneg_left ht_pow_le1 (by positivity)
    _ = 2 * Real.exp (β * (M₀ : ℝ)) / (1 - r) := by
        rw [mul_one, div_eq_mul_inv]

/-! ### 4. Single-peak / two-end opposite-sign action-multiplier exclusion (`R07` L39, `R18` L111) -/

/-- Under `VariableLabelRigidityProp` (`1 < γ`), no `M : CrossingMatchLaw γ D_exc` can have inward
opposite-sign action multipliers `(sgn * s₁, -sgn * s₂)` (`sgn ≠ 0`, `s₁ ≠ 0`) together with the
standard one-third schedule assignment (`.constant` on `s > 0`, `.alternating γ` on `s < 0`). -/
theorem opposite_sign_multiplier_label_contradiction
    {γ : ℝ} {D_exc : Set ℝ}
    (hRig : ∀ M : CrossingMatchLaw γ D_exc,
      ∀ᵐ ω ∂M.π,
        (M.X₁ ω).label.schedule = (M.X₂ ω).label.schedule ∧
        (M.X₁ ω).label.scale = (M.X₂ ω).label.scale ∧
        (M.X₁ ω).label.multiplier = (M.X₂ ω).label.multiplier)
    (M : CrossingMatchLaw γ D_exc)
    {sgn : ℝ} (hsgn : sgn ≠ 0)
    (hOpp : ∀ᵐ ω ∂M.π, ∃ s₁ s₂ : ℝ, s₁ ≠ 0 ∧
      (M.X₁ ω).label.multiplier = sgn * s₁ ∧
      (M.X₂ ω).label.multiplier = -sgn * s₂ ∧
      (M.X₁ ω).label.schedule = (if 0 < s₁ then .constant else .alternating γ) ∧
      (M.X₂ ω).label.schedule = (if 0 < s₂ then .constant else .alternating γ)) :
    False := by
  let _ : MeasurableSpace M.Ω := M.mΩ
  have _ : IsProbabilityMeasure M.π := M.isProb
  obtain ⟨ω, ⟨hsched_eq, _, hmult_eq⟩, ⟨s₁, s₂, hs₁_ne, hm₁, hm₂, hsc₁, hsc₂⟩⟩ :=
    ((hRig M).and hOpp).exists
  rw [hm₁, hm₂] at hmult_eq
  have hs₂_eq : s₂ = -s₁ := by
    apply mul_left_cancel₀ hsgn
    linarith
  subst hs₂_eq
  rw [hsc₁, hsc₂] at hsched_eq
  by_cases hs₁_pos : 0 < s₁
  · have hnot : ¬ (0 < -s₁) := by linarith
    simp only [hs₁_pos, hnot, ↓reduceIte] at hsched_eq
    exact SineSchedule.noConfusion hsched_eq
  · have hs₁_neg : s₁ < 0 := lt_of_le_of_ne (not_lt.mp hs₁_pos) hs₁_ne
    have hpos : 0 < -s₁ := by linarith
    simp only [hs₁_pos, hpos, ↓reduceIte] at hsched_eq
    exact SineSchedule.noConfusion hsched_eq

/-- Subsequence exclusion principle (`R07` L39 & L159): if a sequence of nonnegative selection
masses `mass : ℕ → ℝ` produces a `CrossingMatchLaw` contradicting `VariableLabelRigidityProp` along
every strictly monotone subsequence on which `mass` stays bounded away from zero, then
`Tendsto mass atTop (𝓝 0)`. -/
theorem selection_mass_tendsto_zero_of_subseq_exclusion
    (mass : ℕ → ℝ) (hmass_nn : ∀ n, 0 ≤ mass n)
    (h_no_pos_subseq : ∀ (sub : ℕ → ℕ), StrictMono sub →
      (∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ mass (sub k)) → False) :
    Tendsto mass atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ δ ≤ mass n := by
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmass_nn n)] at hdist
    exact ⟨n, hn, hdist⟩
  let sub : ℕ → ℕ := fun k => Nat.recOn k
    (Classical.choose (hfreq' 0))
    (fun _ prev => Classical.choose (hfreq' (prev + 1)))
  have hsub_mono : StrictMono sub := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    exact (Classical.choose_spec (hfreq' (sub k + 1))).1
  have hsub_ge : ∀ k : ℕ, δ ≤ mass (sub k) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hfreq' 0)).2
    | succ k => exact (Classical.choose_spec (hfreq' (sub k + 1))).2
  exact h_no_pos_subseq sub hsub_mono ⟨δ, hδ_pos, hsub_ge⟩

end SmallParameterStandardMap.Excursions
