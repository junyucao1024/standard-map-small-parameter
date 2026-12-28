module

public import SmallParameterStandardMap.Convergence.R22.Step1b_DeepBlocks
public import SmallParameterStandardMap.Convergence.R22.Step2a1_ComplexDiskTools

@[expose] public section

/-!
# R22 Step 2a2a: Central Linear Velocity, One-Separated Sums, Motion Thresholds & `B_z^β` Rescaling

Establishes the quantitative building blocks for the inductive deep-block motion of `R22`
(`30f2d9e1504c6aea`, L69–97):
1. `centralVel`: linear central velocity `V₀ i = T_{Ji} (e^{-H J} v_J / d_J)` along an arm,
   with exact unit determinant `det2 (e^{H i} e_i) (V₀ i) = 1` and running-minimum norm bounds.
2. `sum_exp_neg_of_one_separated`: geometric summation bound `∑ exp(-α m_r) ≤ exp(-α h') / (1 - exp(-α))`.
3. `deep_motion_thresholds`: asymptotic threshold `M_mot` yielding all exponential-vs-polynomial
   inequalities used in the deep-block holomorphic induction.
4. `inner_arm_B_z_rescaled_bound`: rescaling the `β₀ = x / 6` valley bound to `β = x, X`
   proves `norm2C (exp β • deriv u_z^β t) ≤ K` on `‖t‖ ≤ exp(0.7 * β)` (`R22` L97).
-/

namespace SmallParameterStandardMap.R22.Step2

open Set Metric Real Filter Finset
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1

/-! ## 1. Central Linear Velocity & One-Separated Geometric Sum -/

/-- Central linear velocity `V₀ i = T_{Ji} (e^{-H J} / d_J • v_J)` along an arm from peak `J`. -/
noncomputable def centralVel {α : Type*} (DR : α → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → α) (H : ℤ → ℝ) (J : ℤ) (v_J : ℝ × ℝ) (d_J : ℝ) (i : ℤ) : ℝ × ℝ :=
  matApp (transferMat DR orb J i) ((Real.exp (-H J) / d_J) • v_J)

lemma centralVel_transport {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {J : ℤ} {v_J : ℝ × ℝ} {d_J : ℝ}
    (hdet : ∀ t : ℤ, (DR (orb t)).det = 1) (i j : ℤ) :
    matApp (transferMat DR orb i j) (centralVel DR orb H J v_J d_J i) =
      centralVel DR orb H J v_J d_J j := by
  unfold centralVel
  rw [← matApp_mul, transferMat_comp hdet J i j]

lemma det2_centralVel_eq_one {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {J : ℤ} {v_J : ℝ × ℝ} {d_J : ℝ}
    (hdet : ∀ t : ℤ, (DR (orb t)).det = 1)
    (htrans : ∀ t : ℤ, matApp (DR (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1))
    (hd_eq : d_J = det2 (e J) v_J) (hd_ne : d_J ≠ 0) (i : ℤ) :
    det2 (Real.exp (H i) • e i) (centralVel DR orb H J v_J d_J i) = 1 := by
  have he_i : Real.exp (H i) • e i = matApp (transferMat DR orb J i) (Real.exp (H J) • e J) := by
    rw [matApp_smul, transferMat_unit_vec hdet htrans J i, smul_smul, ← Real.exp_add]
    congr 2; ring
  rw [he_i, centralVel, det2_matApp, transferMat_det hdet J i, one_mul,
    det2_smul_left, det2_smul_right, ← hd_eq]
  have hexp : Real.exp (H J) * Real.exp (-H J) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp (H J) * (Real.exp (-H J) / d_J * d_J)
      = (Real.exp (H J) * Real.exp (-H J)) * (d_J / d_J) := by ring
    _ = 1 := by rw [hexp, div_self hd_ne, mul_one]

lemma norm2_centralVel_ge {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {J : ℤ} {v_J : ℝ × ℝ} {d_J : ℝ}
    (hdet : ∀ t : ℤ, (DR (orb t)).det = 1)
    (htrans : ∀ t : ℤ, matApp (DR (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1))
    (hd_eq : d_J = det2 (e J) v_J) (hd_ne : d_J ≠ 0) (i : ℤ) (hei : norm2 (e i) = 1) :
    Real.exp (-H i) ≤ norm2 (centralVel DR orb H J v_J d_J i) := by
  have h1 := det2_centralVel_eq_one hdet htrans hd_eq hd_ne i
  have hcs : |det2 (e i) (centralVel DR orb H J v_J d_J i)| ≤
      norm2 (e i) * norm2 (centralVel DR orb H J v_J d_J i) := by
    set u := e i; set w := centralVel DR orb H J v_J d_J i
    have hsq : (det2 u w) ^ 2 ≤ normSq2 u * normSq2 w := by
      unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * w.1 + u.2 * w.2)]
    calc |det2 u w| = Real.sqrt ((det2 u w) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (normSq2 u * normSq2 w) := Real.sqrt_le_sqrt hsq
      _ = norm2 u * norm2 w := Real.sqrt_mul (by unfold normSq2; positivity) _
  rw [det2_smul_left] at h1
  rw [hei, one_mul] at hcs
  have hdet_ge : Real.exp (-H i) = det2 (e i) (centralVel DR orb H J v_J d_J i) := by
    calc Real.exp (-H i) = Real.exp (-H i) * (Real.exp (H i) * det2 (e i) (centralVel DR orb H J v_J d_J i)) := by
          rw [h1, mul_one]
      _ = (Real.exp (-H i) * Real.exp (H i)) * det2 (e i) (centralVel DR orb H J v_J d_J i) := by ring
      _ = det2 (e i) (centralVel DR orb H J v_J d_J i) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [← hdet_ge, abs_of_pos (Real.exp_pos _)] at hcs
  exact hcs

lemma norm2_centralVel_le_of_transfer {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {J u : ℤ} {v_J : ℝ × ℝ} {d_J C_tr : ℝ}
    (hv : norm2 v_J = 1) (hd : 1 / Real.sqrt 2 ≤ d_J)
    (hT : eucOpNorm (transferMat DR orb J u) ≤ C_tr * (2 + |H u|) ^ C_tr * Real.exp (H J - H u)) :
    norm2 (centralVel DR orb H J v_J d_J u) ≤
      Real.sqrt 2 * C_tr * (2 + |H u|) ^ C_tr * Real.exp (-H u) := by
  have hd_pos : 0 < d_J := lt_of_lt_of_le (by positivity) hd
  have hinv_d : d_J⁻¹ ≤ Real.sqrt 2 := by
    rw [inv_le_comm₀ hd_pos (Real.sqrt_pos.mpr (by norm_num)), ← one_div]; exact hd
  have hv_sq : normSq2 v_J = 1 := by
    have := congrArg (· ^ 2) hv; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
  have hstart : norm2 ((Real.exp (-H J) / d_J) • v_J) = Real.exp (-H J) / d_J := by
    change Real.sqrt (((Real.exp (-H J) / d_J) * v_J.1) ^ 2 + ((Real.exp (-H J) / d_J) * v_J.2) ^ 2) = _
    rw [show ((Real.exp (-H J) / d_J) * v_J.1) ^ 2 + ((Real.exp (-H J) / d_J) * v_J.2) ^ 2 =
      (Real.exp (-H J) / d_J) ^ 2 * normSq2 v_J by unfold normSq2; ring, hv_sq, mul_one,
      Real.sqrt_sq (div_nonneg (Real.exp_pos _).le hd_pos.le)]
  have hexp : Real.exp (H J - H u) * Real.exp (-H J) = Real.exp (-H u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc norm2 (centralVel DR orb H J v_J d_J u)
      ≤ eucOpNorm (transferMat DR orb J u) * norm2 ((Real.exp (-H J) / d_J) • v_J) :=
        norm2_matApp_le_eucOpNorm _ _
    _ = eucOpNorm (transferMat DR orb J u) * (Real.exp (-H J) / d_J) := by rw [hstart]
    _ ≤ (C_tr * (2 + |H u|) ^ C_tr * Real.exp (H J - H u)) * (Real.sqrt 2 * Real.exp (-H J)) := by
        refine mul_le_mul hT ?_ (div_nonneg (Real.exp_pos _).le hd_pos.le)
          (le_trans (eucOpNorm_nonneg _) hT)
        rw [div_eq_mul_inv, mul_comm (Real.sqrt 2)]
        exact mul_le_mul_of_nonneg_left hinv_d (Real.exp_pos _).le
    _ = Real.sqrt 2 * C_tr * (2 + |H u|) ^ C_tr * (Real.exp (H J - H u) * Real.exp (-H J)) := by ring
    _ = Real.sqrt 2 * C_tr * (2 + |H u|) ^ C_tr * Real.exp (-H u) := by rw [hexp]

/-- Geometric summation over a 1-separated decreasing finite height list (`R22` L80–83). -/
lemma sum_exp_neg_of_one_separated {K : ℕ} {h : Fin K → ℝ} {h_min α : ℝ} (hα : 0 < α)
    (hge : ∀ r : Fin K, h_min ≤ h r)
    (hsep : ∀ r₁ r₂ : Fin K, r₁ < r₂ → h r₂ ≤ h r₁ - ((r₂.val - r₁.val : ℕ) : ℝ)) :
    ∑ r : Fin K, Real.exp (-α * h r) ≤ Real.exp (-α * h_min) / (1 - Real.exp (-α)) := by
  have h1m : 0 < 1 - Real.exp (-α) := by
    have : Real.exp (-α) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at this; linarith
  cases K with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact div_nonneg (Real.exp_pos _).le h1m.le
  | succ K' =>
    have hlow : ∀ r : Fin (K' + 1), h_min + ((K' - r.val : ℕ) : ℝ) ≤ h r := by
      intro r
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ r.isLt) with heq | hlt
      · simp [heq, hge r]
      · have h1 := hsep r ⟨K', Nat.lt_succ_self K'⟩ hlt
        have h2 := hge ⟨K', Nat.lt_succ_self K'⟩
        linarith
    have hterm : ∀ r : Fin (K' + 1), Real.exp (-α * h r) ≤
        Real.exp (-α * h_min) * (Real.exp (-α)) ^ (K' - r.val) := by
      intro r
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hlow r])
    have hgeom : ∑ j ∈ Finset.range (K' + 1), (Real.exp (-α)) ^ j ≤ 1 / (1 - Real.exp (-α)) := by
      rw [geom_sum_eq (ne_of_lt (by linarith))]
      have hrew : ((Real.exp (-α)) ^ (K' + 1) - 1) / (Real.exp (-α) - 1) =
          (1 - (Real.exp (-α)) ^ (K' + 1)) / (1 - Real.exp (-α)) := by
        have hne1 : Real.exp (-α) - 1 ≠ 0 := by linarith
        have hne2 : 1 - Real.exp (-α) ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-α)).le (K' + 1)]) h1m.le
    calc ∑ r : Fin (K' + 1), Real.exp (-α * h r)
        ≤ ∑ r : Fin (K' + 1), Real.exp (-α * h_min) * (Real.exp (-α)) ^ (K' - r.val) :=
          Finset.sum_le_sum fun r _ => hterm r
      _ = Real.exp (-α * h_min) * ∑ r : Fin (K' + 1), (Real.exp (-α)) ^ (K' - r.val) := by
          rw [← Finset.mul_sum]
      _ = Real.exp (-α * h_min) * ∑ j ∈ Finset.range (K' + 1), (Real.exp (-α)) ^ j := by
          congr 1
          refine Finset.sum_bij (fun r _ => K' - r.val)
            (fun r _ => Finset.mem_range.mpr (by omega))
            (fun r₁ _ r₂ _ h => Fin.ext (by omega))
            (fun j hj => ⟨⟨K' - j, by rw [Finset.mem_range] at hj; omega⟩, Finset.mem_univ _, by
              rw [Finset.mem_range] at hj; dsimp; omega⟩)
            (fun _ _ => rfl)
      _ ≤ Real.exp (-α * h_min) * (1 / (1 - Real.exp (-α))) :=
          mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = Real.exp (-α * h_min) / (1 - Real.exp (-α)) := by ring

/-! ## 2. Asymptotic Thresholds for Deep-Block Induction (`R22` L74–94) -/

private lemma exists_sublin_rpow_log {ε : ℝ} (hε : 0 < ε) :
    ∃ M ≥ (2 : ℝ), ∀ m ≥ M, m ^ (9 / 10 : ℝ) ≤ ε * m ∧ Real.log (2 + m) ≤ ε * m := by
  have hpow_M : ∀ m ≥ max 2 ((1 / ε) ^ 10), m ^ (9 / 10 : ℝ) ≤ ε * m := by
    intro m hm
    have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
    have h1 : (1 / ε) ≤ m ^ (1 / 10 : ℝ) := by
      have h10 : ((1 / ε) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) = 1 / ε := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [← h10]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact le_trans (le_max_right _ _) hm
    have h2 : 1 ≤ ε * m ^ (1 / 10 : ℝ) := by
      rw [one_div] at h1
      have := mul_le_mul_of_nonneg_left h1 hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at this
    have hprod : m ^ (1 / 10 : ℝ) * m ^ (9 / 10 : ℝ) = m := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc m ^ (9 / 10 : ℝ) = 1 * m ^ (9 / 10 : ℝ) := (one_mul _).symm
      _ ≤ (ε * m ^ (1 / 10 : ℝ)) * m ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith) _)
      _ = ε * m := by rw [mul_assoc, hprod]
  have hlog_M : ∃ M₁ ≥ (2 : ℝ), ∀ m ≥ M₁, Real.log (2 + m) ≤ ε * m := by
    have htend : Tendsto (fun m : ℝ => Real.log (2 + m) / m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := h1.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
      have h3 : Tendsto (fun m : ℝ => (2 + m) / m) atTop (𝓝 1) := by
        have : ∀ᶠ m : ℝ in atTop, (2 + m) / m = 2 / m + 1 := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm; field_simp [hm.ne']
        refine Tendsto.congr' (this.mono fun _ h => h.symm) ?_
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds (x := (1 : ℝ)))
      have h4 := h2.mul h3; rw [zero_mul] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      simp only [Function.comp_def, id_eq]; have h2m : 2 + m ≠ 0 := by linarith
      field_simp [h2m, hm.ne']
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨max M₀ 2, le_max_right _ _, fun m hm => ?_⟩
    have hm_pos : 0 < m := by linarith [le_max_right M₀ 2]
    have hlt := hM₀ m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hm_pos.le)] at hlt
    exact (div_le_iff₀ hm_pos).mp hlt.le
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := hlog_M
  exact ⟨max M₁ (max 2 ((1 / ε) ^ 10)), le_trans hM₁_ge (le_max_left _ _), fun m hm =>
    ⟨hpow_M m (le_trans (le_max_right _ _) hm), hM₁ m (le_trans (le_max_left _ _) hm)⟩⟩

/-- Pure real asymptotic threshold lemma isolating all exponential-vs-polynomial inequalities needed
for the deep-block motion induction (`R22` L74–94). -/
lemma deep_motion_thresholds {C_tr C_adj C_sep κ : ℝ}
    (hCtr : 1 ≤ C_tr) (hCadj : 1 ≤ C_adj) (hCsep : 1 ≤ C_sep) (hκ : 0 < κ) :
    let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
    ∃ M_mot : ℝ, 2 ≤ M_mot ∧
      ∀ {m m' : ℝ}, M_mot ≤ m → m - 2 - C_adj * Real.log (2 + m) ≤ m' → m' ≤ m →
        Real.exp ((1 - 35 * κ) * m) * (A_maj * (2 + m) ^ A_maj * Real.exp (-m) * Real.exp (8 * κ * m)) *
            Real.exp (m ^ (9 / 10 : ℝ)) ≤ Real.exp (-24 * κ * m) ∧
        Real.exp (-24 * κ * m) < 1 / 4 ∧
        4 * (C_tr * (2 + |m'|) ^ C_tr * Real.exp (m - m')) * Real.exp (-24 * κ * m) *
            (A_maj * (2 + m) ^ A_maj * Real.exp (-m)) ≤ Real.exp (-m' - 22 * κ * m) ∧
        C_tr * (2 + m) ^ C_tr * C_sep * Real.exp (-22 * κ * m) ≤ Real.exp (-19 * κ * m) ∧
        Real.exp (-19 * κ * m) ≤ (1 / 2) * A_maj * (2 + m) ^ A_maj ∧
        Real.exp (4 * κ * m) ≤ Real.exp (8 * κ * m) / 2 ∧
        4 * Real.sqrt 2 * Real.exp (-19 * κ * m) ≤ Real.exp (-15 * κ * m) := by
  intro A_maj
  have hA_ge : 4 ≤ A_maj := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : 4 ≤ 4 * Real.sqrt 2 * C_tr := by nlinarith
    linarith [le_max_left (4 * Real.sqrt 2 * C_tr) C_tr]
  let ε : ℝ := min (κ / (4 * A_maj + 4 * C_tr + 4 * C_adj + 4)) (1 / (4 * C_adj))
  have hε_pos : 0 < ε := lt_min (div_pos hκ (by linarith)) (by positivity)
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := exists_sublin_rpow_log hε_pos
  let K_log : ℝ := |Real.log (4 * C_tr * A_maj * C_sep)| + 10
  let M_mot : ℝ := max (max M₁ 10) (max (K_log / κ) (10 / κ))
  refine ⟨M_mot, by linarith [le_max_right M₁ 10, le_max_left (max M₁ 10) (max (K_log / κ) (10 / κ))], ?_⟩
  intro m m' hm hm'_lo hm'_hi
  have hmM₁ : M₁ ≤ m := le_trans (le_max_left M₁ 10) (le_trans (le_max_left _ _) hm)
  have hm10 : 10 ≤ m := le_trans (le_max_right M₁ 10) (le_trans (le_max_left _ _) hm)
  have hκm_ge10 : 10 ≤ κ * m := by
    have h1 : 10 / κ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    linarith [(div_le_iff₀ hκ).mp h1]
  have hKlog_le : K_log ≤ κ * m := by
    have h1 : K_log / κ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    linarith [(div_le_iff₀ hκ).mp h1]
  obtain ⟨hpow9, hlogm⟩ := hM₁ m hmM₁
  have hε_κ : ε ≤ κ / (4 * A_maj + 4 * C_tr + 4 * C_adj + 4) := min_le_left _ _
  have hε_adj : ε ≤ 1 / (4 * C_adj) := min_le_right _ _
  have hε_A : (A_maj + C_tr + 1) * ε ≤ κ / 2 := by
    have h1 : (A_maj + C_tr + 1) * (κ / (4 * A_maj + 4 * C_tr + 4 * C_adj + 4)) ≤ κ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hε_κ (by linarith)) h1
  have hlogm_nn : 0 ≤ Real.log (2 + m) := Real.log_nonneg (by linarith)
  have hm'_pos : 0 ≤ m' := by
    have h1 : C_adj * ε ≤ 1 / 4 := by
      calc C_adj * ε ≤ C_adj * (1 / (4 * C_adj)) := mul_le_mul_of_nonneg_left hε_adj (by linarith)
        _ = 1 / 4 := by field_simp [show C_adj ≠ 0 by linarith]
    have h2 : C_adj * Real.log (2 + m) ≤ C_adj * (ε * m) :=
      mul_le_mul_of_nonneg_left hlogm (by linarith)
    nlinarith
  have habs_m' : |m'| ≤ m := by rw [abs_of_nonneg hm'_pos]; exact hm'_hi
  have hlog_le_K : ∀ x : ℝ, 0 < x → x ≤ 4 * C_tr * A_maj * C_sep → Real.log x ≤ K_log := by
    intro x hx hle
    exact le_trans (Real.log_le_log hx hle)
      (by dsimp [K_log]; linarith [le_abs_self (Real.log (4 * C_tr * A_maj * C_sep))])
  have h4CS : 1 ≤ 4 * C_tr * C_sep := by nlinarith
  have h4CA : 4 * C_tr * A_maj ≤ 4 * C_tr * A_maj * C_sep := by
    have : 0 ≤ 4 * C_tr * A_maj := by positivity
    nlinarith
  have hlogA : Real.log A_maj ≤ K_log := hlog_le_K A_maj (by linarith) (by nlinarith)
  have hlog4CA : Real.log (4 * C_tr * A_maj) ≤ K_log := hlog_le_K _ (by positivity) h4CA
  have hlogCS : Real.log (C_tr * C_sep) ≤ K_log := hlog_le_K _ (by positivity) (by
    have h1 : C_tr * C_sep ≤ 4 * C_tr * C_sep := by nlinarith
    have h2 : 4 * C_tr * C_sep ≤ (4 * C_tr * C_sep) * A_maj := by nlinarith
    linarith)
  have hpowA_pos : 0 < (2 + m) ^ A_maj := Real.rpow_pos_of_pos (by linarith) _
  have hpowC_pos : 0 < (2 + |m'|) ^ C_tr := Real.rpow_pos_of_pos (by linarith [abs_nonneg m']) _
  have hpowCm_pos : 0 < (2 + m) ^ C_tr := Real.rpow_pos_of_pos (by linarith) _
  have h4CA_pos : 0 < 4 * C_tr * A_maj := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hCS_pos : 0 < C_tr * C_sep := mul_pos (by linarith) (by linarith)
  have hA_pos : 0 < A_maj := by linarith
  have hεm_le : (A_maj + C_tr + 1) * (ε * m) ≤ (κ / 2) * m := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hε_A (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < Real.exp ((1 - 35 * κ) * m) *
        (A_maj * (2 + m) ^ A_maj * Real.exp (-m) * Real.exp (8 * κ * m)) * Real.exp (m ^ (9 / 10 : ℝ)) :=
      mul_pos (mul_pos (Real.exp_pos _) (mul_pos (mul_pos (mul_pos hA_pos hpowA_pos) (Real.exp_pos _)) (Real.exp_pos _)))
        (Real.exp_pos _)
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    have hmid_ne : A_maj * (2 + m) ^ A_maj * Real.exp (-m) * Real.exp (8 * κ * m) ≠ 0 :=
      (mul_pos (mul_pos (mul_pos hA_pos hpowA_pos) (Real.exp_pos _)) (Real.exp_pos _)).ne'
    have hmid2_ne : A_maj * (2 + m) ^ A_maj * Real.exp (-m) ≠ 0 :=
      (mul_pos (mul_pos hA_pos hpowA_pos) (Real.exp_pos _)).ne'
    rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' hmid_ne) (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' hmid_ne,
      Real.log_mul hmid2_ne (Real.exp_pos _).ne',
      Real.log_mul (mul_ne_zero hA_pos.ne' hpowA_pos.ne') (Real.exp_pos _).ne',
      Real.log_mul hA_pos.ne' hpowA_pos.ne',
      Real.log_rpow (by linarith), Real.log_exp, Real.log_exp, Real.log_exp, Real.log_exp]
    have h1 : A_maj * Real.log (2 + m) ≤ A_maj * (ε * m) := mul_le_mul_of_nonneg_left hlogm hA_pos.le
    have h2 : 0 ≤ C_tr * (ε * m) := mul_nonneg (by linarith) (mul_nonneg hε_pos.le (by linarith))
    linarith
  · have h1 : Real.exp (-24 * κ * m) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp 2 > 4 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      nlinarith
    have h3 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, lt_div_iff₀ (by norm_num), inv_mul_lt_iff₀ (Real.exp_pos 2)]; linarith
    linarith
  · have hrew : 4 * (C_tr * (2 + |m'|) ^ C_tr * Real.exp (m - m')) * Real.exp (-24 * κ * m) *
        (A_maj * (2 + m) ^ A_maj * Real.exp (-m)) =
        (4 * C_tr * A_maj) * ((2 + |m'|) ^ C_tr * (2 + m) ^ A_maj) * Real.exp (-m' - 24 * κ * m) := by
      have hexp : Real.exp (m - m') * Real.exp (-24 * κ * m) * Real.exp (-m) = Real.exp (-m' - 24 * κ * m) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ = (4 * C_tr * A_maj) * ((2 + |m'|) ^ C_tr * (2 + m) ^ A_maj) *
            (Real.exp (m - m') * Real.exp (-24 * κ * m) * Real.exp (-m)) := by ring
        _ = _ := by rw [hexp]
    rw [hrew]
    have hpos : 0 < (4 * C_tr * A_maj) * ((2 + |m'|) ^ C_tr * (2 + m) ^ A_maj) * Real.exp (-m' - 24 * κ * m) :=
      mul_pos (mul_pos h4CA_pos (mul_pos hpowC_pos hpowA_pos)) (Real.exp_pos _)
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (mul_ne_zero h4CA_pos.ne' (mul_ne_zero hpowC_pos.ne' hpowA_pos.ne')) (Real.exp_pos _).ne',
      Real.log_mul h4CA_pos.ne' (mul_ne_zero hpowC_pos.ne' hpowA_pos.ne'),
      Real.log_mul hpowC_pos.ne' hpowA_pos.ne',
      Real.log_rpow (by linarith [abs_nonneg m']), Real.log_rpow (by linarith), Real.log_exp]
    have hlm' : Real.log (2 + |m'|) ≤ Real.log (2 + m) :=
      Real.log_le_log (by linarith [abs_nonneg m']) (by linarith)
    have h1 : C_tr * Real.log (2 + |m'|) ≤ C_tr * (ε * m) :=
      mul_le_mul_of_nonneg_left (le_trans hlm' hlogm) (by linarith)
    have h2 : A_maj * Real.log (2 + m) ≤ A_maj * (ε * m) := mul_le_mul_of_nonneg_left hlogm hA_pos.le
    have h3 : 0 ≤ ε * m := mul_nonneg hε_pos.le (by linarith)
    linarith
  · have hrew : C_tr * (2 + m) ^ C_tr * C_sep * Real.exp (-22 * κ * m) =
        ((C_tr * C_sep) * (2 + m) ^ C_tr) * Real.exp (-22 * κ * m) := by ring
    rw [hrew]
    have hpos : 0 < ((C_tr * C_sep) * (2 + m) ^ C_tr) * Real.exp (-22 * κ * m) :=
      mul_pos (mul_pos hCS_pos hpowCm_pos) (Real.exp_pos _)
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (mul_ne_zero hCS_pos.ne' hpowCm_pos.ne') (Real.exp_pos _).ne',
      Real.log_mul hCS_pos.ne' hpowCm_pos.ne', Real.log_rpow (by linarith), Real.log_exp]
    have h1 : C_tr * Real.log (2 + m) ≤ C_tr * (ε * m) := mul_le_mul_of_nonneg_left hlogm (by linarith)
    have h2 : 0 ≤ (A_maj + 1) * (ε * m) := mul_nonneg (by linarith) (mul_nonneg hε_pos.le (by linarith))
    linarith
  · have h1 : Real.exp (-19 * κ * m) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) ≤ (2 + m) ^ A_maj := Real.one_le_rpow (by linarith) (by linarith)
    calc Real.exp (-19 * κ * m) ≤ 1 := h1
      _ ≤ (1 / 2) * A_maj * 1 := by linarith
      _ ≤ (1 / 2) * A_maj * (2 + m) ^ A_maj := mul_le_mul_of_nonneg_left h2 (by linarith)
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) ≤ Real.exp (4 * κ * m) := by linarith [Real.add_one_le_exp (4 * κ * m)]
    have hmul : Real.exp (4 * κ * m) * 2 ≤ Real.exp (4 * κ * m) * Real.exp (4 * κ * m) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    rw [← Real.exp_add, show 4 * κ * m + 4 * κ * m = 8 * κ * m by ring] at hmul
    exact hmul
  · have h1 : 4 * Real.sqrt 2 ≤ Real.exp (4 * κ * m) := by
      have hsq : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith [Real.add_one_le_exp (4 * κ * m)]
    calc 4 * Real.sqrt 2 * Real.exp (-19 * κ * m)
        ≤ Real.exp (4 * κ * m) * Real.exp (-19 * κ * m) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-15 * κ * m) := by rw [← Real.exp_add]; congr 1; ring

/-! ## 3. Inner-Arm `β₀ = x / 6` Rescaling for `B_z^β` (`R22` L97) -/

/-- **Rescaled inner-arm valley velocity bound (`R22` L97):**
If `u_aux` is holomorphic on `ball 0 2` with `norm2C (deriv u_aux w) ≤ K * exp (-β₀)` on
`closedBall 0 1` and `β₀ ≤ 0.3 * β`, then `u_β(t) := u_aux (exp (β₀ - β) * t)` is holomorphic
on `ball 0 (2 * exp (β - β₀))` and `B_z^β(t) := exp β • deriv u_β t` satisfies
`norm2C (B_z^β t) ≤ K` throughout `closedBall 0 (exp (0.7 * β))`. -/
lemma inner_arm_B_z_rescaled_bound {u_aux : ℂ → ℂ × ℂ} {β₀ β K : ℝ}
    (hβ : β₀ ≤ (3 / 10 : ℝ) * β)
    (hdiff : DifferentiableOn ℂ u_aux (ball (0 : ℂ) 2))
    (hderiv_bd : ∀ w ∈ closedBall (0 : ℂ) 1, norm2C (deriv u_aux w) ≤ K * Real.exp (-β₀)) :
    let u_β : ℂ → ℂ × ℂ := fun t => u_aux ((Real.exp (β₀ - β) : ℂ) * t)
    DifferentiableOn ℂ u_β (ball (0 : ℂ) (2 * Real.exp (β - β₀))) ∧
    ∀ t ∈ closedBall (0 : ℂ) (Real.exp ((7 / 10 : ℝ) * β)),
      norm2C ((Real.exp β : ℂ) • deriv u_β t) ≤ K := by
  intro u_β
  have hmaps : MapsTo (fun t : ℂ => (Real.exp (β₀ - β) : ℂ) * t)
      (ball (0 : ℂ) (2 * Real.exp (β - β₀))) (ball (0 : ℂ) 2) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (β₀ - β) * (2 * Real.exp (β - β₀)) = 2 := by
      have : Real.exp (β₀ - β) * Real.exp (β - β₀) = 1 := by
        rw [← Real.exp_add, show (β₀ - β) + (β - β₀) = 0 by ring, Real.exp_zero]
      linarith
    calc Real.exp (β₀ - β) * ‖t‖ < Real.exp (β₀ - β) * (2 * Real.exp (β - β₀)) :=
          mul_lt_mul_of_pos_left ht (Real.exp_pos _)
      _ = 2 := hexp
  have hdiff_β : DifferentiableOn ℂ u_β (ball (0 : ℂ) (2 * Real.exp (β - β₀))) :=
    hdiff.comp ((differentiableOn_const _).mul differentiableOn_id) hmaps
  refine ⟨hdiff_β, fun t ht => ?_⟩
  have hmem_cb : (Real.exp (β₀ - β) : ℂ) * t ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (β₀ - β) * ‖t‖ ≤ Real.exp (β₀ - β) * Real.exp ((7 / 10 : ℝ) * β) :=
          mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      _ = Real.exp (β₀ - (3 / 10 : ℝ) * β) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hmem_ball : (Real.exp (β₀ - β) : ℂ) * t ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hmem_cb]
  have hchain : deriv u_β t = (Real.exp (β₀ - β) : ℂ) • deriv u_aux ((Real.exp (β₀ - β) : ℂ) * t) := by
    have h1 : HasDerivAt u_aux (deriv u_aux ((Real.exp (β₀ - β) : ℂ) * t)) ((Real.exp (β₀ - β) : ℂ) * t) :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds hmem_ball)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℂ => (Real.exp (β₀ - β) : ℂ) * s) (Real.exp (β₀ - β) : ℂ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.exp (β₀ - β) : ℂ)
    have hc := h1.hasFDerivAt.comp_hasDerivAt t h2
    have hd := hc.deriv
    simpa [u_β, Function.comp_def, ContinuousLinearMap.smulRight_apply] using hd
  rw [hchain, smul_smul, norm2C_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    ← Real.exp_add, show β + (β₀ - β) = β₀ by ring]
  have hbd := hderiv_bd _ hmem_cb
  calc Real.exp β₀ * norm2C (deriv u_aux ((Real.exp (β₀ - β) : ℂ) * t))
      ≤ Real.exp β₀ * (K * Real.exp (-β₀)) := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = K * (Real.exp β₀ * Real.exp (-β₀)) := by ring
    _ = K := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end SmallParameterStandardMap.R22.Step2
