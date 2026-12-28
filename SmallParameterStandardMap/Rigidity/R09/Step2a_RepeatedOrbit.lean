module

public import SmallParameterStandardMap.Rigidity.R09.Step1d_BoundaryGraphs
public import SmallParameterStandardMap.Rigidity.R10.Step1b3_ClosingSaddle

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2a): `M`-Repeated Closing Orbits & Uniform Exponential Shadowing

Shared foundation for BOTH `R09` (non-coboundary of `P = U_0''(0)/2`) and `R24`
(non-coboundary of `R_resp`):
1. **Uniform exponential tail decay** (`exists_uniform_projGamma_tail_decay`,
   `exists_uniform_projUnstable_tail_decay`): at any fixed `z ∈ P.piece`, the forward iterates
   along `borelProjGamma A d P.m z s` and backward iterates along `borelProjUnstable A d P.m' z t`
   converge exponentially to `z`'s orbit with constants `C_t, β_t > 0` INDEPENDENT of `s, t`.
2. **`(M + 1)`-site Banach contraction & geometric interior decay** (`exists_fixedPoint_pi_box`,
   `repeated_chain_solve`): given a `(1/8)`-Lipschitz return branch `Q` and `(1/8)`-Lipschitz
   boundary graphs `φ, ψ`, solves for every `M ≥ 1` the coupled system
   `(u_l, s_{l+1}) = Q(s_l, u_{l+1})`, `s_0 = φ(u_0)`, `u_M = ψ(s_M)`, and proves geometric
   decay `O((1/4)^{min k (M - 1 - k)})` toward the periodic fixed point `(s_*, u_*)`.
3. **Packaged `RepeatedClosingSetup`** (`exists_repeated_closing_setup`): given a measurable
   positive-area regular set `X ⊆ scheduleRegSet A d` and a null set `N`, produces a single
   typical point `z ∈ X ∩ P.piece`, a return `n ≥ 1` (`d.period ∣ n`), a periodic saddle `p_lift`,
   and for EVERY `M ≥ 1` an inserted orbit `w M ∉ N` starting on the short unstable arc of `z`,
   landing at time `M * n` on the short stable arc of `z`, and exponentially shadowing the
   three-piece reference `(z_j, p_j, z_{j - M*n})` with constants INDEPENDENT of `M`.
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
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 1. Lifted periodic shift & uniform exponential tail decay along short arcs -/

lemma scheduleLift_add_twoPi (A : ℝ) (d : SineSchedule) (j : ℤ) (x : ℝ × ℝ) (kq kp : ℤ) :
    scheduleLift A d j (x + (2 * Real.pi * kq, 2 * Real.pi * kp)) =
      scheduleLift A d j x + (2 * Real.pi * (2 * kq - kp : ℤ), 2 * Real.pi * kq) := by
  have hsin : Real.sin (x.1 + 2 * Real.pi * (kq : ℝ)) = Real.sin x.1 := by
    rw [show 2 * Real.pi * (kq : ℝ) = (kq : ℤ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi x.1 kq
  ext
  · simp only [scheduleLift, Prod.fst_add, Prod.snd_add, hsin, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  · simp only [scheduleLift, Prod.fst_add, Prod.snd_add]

lemma scheduleLiftIter_add_twoPi_exists (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ)
    (x : ℝ × ℝ) (kq kp : ℤ) :
    ∃ kq' kp' : ℤ,
      scheduleLiftIter A d i₀ n (x + (2 * Real.pi * kq, 2 * Real.pi * kp)) =
        scheduleLiftIter A d i₀ n x + (2 * Real.pi * kq', 2 * Real.pi * kp') := by
  induction n with
  | zero => exact ⟨kq, kp, rfl⟩
  | succ n ih =>
    obtain ⟨kq1, kp1, h1⟩ := ih
    refine ⟨2 * kq1 - kp1, kq1, ?_⟩
    simp only [scheduleLiftIter, h1]
    exact scheduleLift_add_twoPi A d (i₀ + n) _ kq1 kp1

lemma scheduleLiftIter_add_twoPi_same (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ)
    (x : ℝ × ℝ) (k : ℤ) :
    scheduleLiftIter A d i₀ n (x + (2 * Real.pi * k, 2 * Real.pi * k)) =
      scheduleLiftIter A d i₀ n x + (2 * Real.pi * k, 2 * Real.pi * k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scheduleLiftIter, ih]
    have h := scheduleLift_add_twoPi A d (i₀ + n) (scheduleLiftIter A d i₀ n x) k k
    have hk : (2 * k - k : ℤ) = k := by omega
    rwa [hk] at h

lemma scheduleLiftIter_add_period (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (m n : ℕ)
    (hm : d.period ∣ m) (x : ℝ × ℝ) :
    scheduleLiftIter A d (i₀ + m) n x = scheduleLiftIter A d i₀ n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scheduleLiftIter, ih]
    have hentry : d.entry (i₀ + m + n).natAbs = d.entry (i₀ + n).natAbs := by
      cases d with
      | constant => rfl
      | alternating γ =>
        obtain ⟨q, hq⟩ := hm
        simp only [SineSchedule.period] at hq
        have hpar : (i₀ + ↑m + ↑n).natAbs % 2 = (i₀ + ↑n).natAbs % 2 := by omega
        simp only [SineSchedule.entry, hpar]
    simp only [scheduleLift, hentry]

lemma scheduleLiftIter_comp (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (m n : ℕ) (x : ℝ × ℝ) :
    scheduleLiftIter A d i₀ (m + n) x =
      scheduleLiftIter A d (i₀ + m) n (scheduleLiftIter A d i₀ m x) := by
  induction n with
  | zero => simp [scheduleLiftIter]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [scheduleLiftIter, ih]
    rw [show i₀ + (m + n : ℕ) = i₀ + m + n by push_cast; ring]

/-- Integer-lattice shift under `scheduleLiftIter` is independent of the base point `x`. -/
def liftLatticeShift : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n + 1, p => let q := liftLatticeShift n p; (2 * q.1 - q.2, q.1)

lemma scheduleLiftIter_add_twoPi_exact (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ)
    (x : ℝ × ℝ) (p : ℤ × ℤ) :
    scheduleLiftIter A d i₀ n (x + (2 * Real.pi * p.1, 2 * Real.pi * p.2)) =
      scheduleLiftIter A d i₀ n x +
        (2 * Real.pi * (liftLatticeShift n p).1, 2 * Real.pi * (liftLatticeShift n p).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scheduleLiftIter, ih, liftLatticeShift]
    exact scheduleLift_add_twoPi A d (i₀ + n) _ (liftLatticeShift n p).1 (liftLatticeShift n p).2

lemma exists_uniform_projGamma_tail_decay {A : ℝ} (hA : 0 < A) {d : SineSchedule} {m : ℕ}
    {z : Fin d.period × RadianTorus} (hz : z ∈ projPiece A d m) :
    ∃ (δ_u C_t β_t : ℝ), 0 < δ_u ∧ 0 < C_t ∧ 0 < β_t ∧
      (∀ u ∈ Icc (-δ_u) δ_u, ∀ k : ℕ,
        norm2 (scheduleLiftIter A d z.1.val k (borelProjGamma A d m z u) -
          scheduleLiftIter A d z.1.val k (torusCanonLift z.2)) ≤ C_t * Real.exp (-β_t * (k : ℝ))) := by
  obtain ⟨δ₀, B_m, _, hδ₀_pos, hδ₀_le1, hBm_nn, _, h4Bδ, _, hb_bd, hΓ_bor, _, _⟩ :=
    exists_projPiece_shortArc_lip hA d m
  let idx : Bool := decodeIdx m
  have hidx : decodeIdx m = idx := rfl
  obtain ⟨k_bin, i_sh, idx_n, a_box, b_box, hdec⟩ :
      ∃ k_bin i_sh idx_n a_box b_box, decodePiece m = (k_bin, i_sh, idx_n, a_box, b_box) :=
    ⟨_, _, _, _, _, rfl⟩
  obtain ⟨a, q_χ, m_f, m_Q, hcode⟩ :
      ∃ a q_χ m_f m_Q, (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm k_bin = (a, q_χ, m_f, m_Q) :=
    ⟨_, _, _, _, rfl⟩
  obtain ⟨_, _, _, _, hbr, _, hreg_l, _⟩ := unpack_projPiece_code hA hidx hdec hcode hz
  let D := mkRegularOrbitData hA one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
    rfl hreg_l hbr
  let C_curv : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE idx A d z) (normY idx A d z) 1 :=
    mkCanonicalCurve hA (d₀ := 1) one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
      rfl hreg_l hbr
  -- For `|t| ≤ 10`, `D.Γ k t` decays uniformly as `C_t * exp (-D.mu * k)`
  set N := D.radAnchor 10
  have hR1 : (1 : ℝ) ≤ (10 : ℕ) + 2 := by norm_num
  have hcut : D.cutoff ((10 : ℕ) + 2) hR1 ≤ N := D.cutoff_le_radAnchor 10
  have hcont_k : ∀ k : ℕ, Continuous (fun t : ℝ => norm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)) := fun k => by
    have hΓk : Continuous (fun t : ℝ => D.Γ k t) := by
      have hc : Continuous (fun t : ℝ => D.Γ_C k (t : ℂ)) :=
        (D.differentiable_Γ_C k).continuous.comp Complex.continuous_ofReal
      exact ((Complex.continuous_re.comp (continuous_fst.comp hc)).prodMk
        (Complex.continuous_re.comp (continuous_snd.comp hc)))
    exact continuous_norm2.comp (hΓk.sub continuous_const)
  have hfin_bd : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ t ∈ Icc (-10 : ℝ) 10, norm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k) ≤ M_k := fun k => by
    obtain ⟨M_k, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_k k).continuousOn
    refine ⟨max 0 M_k, le_max_left _ _, fun t ht => ?_⟩
    have h1 := hMk t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm2_nonneg' _)] at h1
    exact h1.trans (le_max_right _ _)
  choose M_of hM_nn hM_bd using hfin_bd
  set C_t : ℝ := 2 + ∑ k ∈ Finset.range N, M_of k * Real.exp (D.mu * (k : ℝ))
  have hCt_ge2 : 2 ≤ C_t := by
    have : 0 ≤ ∑ k ∈ Finset.range N, M_of k * Real.exp (D.mu * (k : ℝ)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hM_nn k) (Real.exp_nonneg _)
    dsimp only [C_t]; linarith
  refine ⟨δ₀, C_t, D.mu, hδ₀_pos, by linarith only [hCt_ge2], D.mu_pos, ?_⟩
  intro u hu k
  have hC_eq : borelProjGamma A d m z u =
      D.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u) :=
    hΓ_bor z hz u hu C_curv
  set t := projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u
  have ht_abs : |t| ≤ 2 := by
    have hb := hb_bd z hz
    have hu_abs : |u| ≤ δ₀ := abs_le.mpr hu
    have hbu : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| * |u| ≤ 1 / 2 := by
      have h1 : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| * |u| ≤ B_m * δ₀ :=
        mul_le_mul hb hu_abs (abs_nonneg _) hBm_nn
      have h2 : B_m * δ₀ ≤ (B_m + 1) * δ₀ := mul_le_mul_of_nonneg_right (by linarith) hδ₀_pos.le
      linarith only [h1, h2, h4Bδ]
    have hden : 1 / 2 ≤ 1 - borelProjB (decodeIdx m) A d (decodePiece m).1 z * u := by
      have habs : |borelProjB (decodeIdx m) A d (decodePiece m).1 z * u| ≤ 1 / 2 := by
        rw [abs_mul]; exact hbu
      linarith only [(abs_le.mp habs).2]
    dsimp only [t, projParamR]
    rw [abs_div, abs_of_pos (by linarith only [hden] : 0 < 1 - borelProjB (decodeIdx m) A d (decodePiece m).1 z * u)]
    rw [div_le_iff₀ (by linarith only [hden])]
    linarith only [hu_abs, hδ₀_le1, hden]
  have ht_icc : t ∈ Icc (-10 : ℝ) 10 := by
    have := abs_le.mp ht_abs; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have htr : ∀ s : ℝ, scheduleLiftIter A d z.1.val k (D.Γ 0 s) = D.Γ k s := fun s => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [scheduleLiftIter, ih]
      exact (C_curv.transport k s).symm
  have horb : scheduleLiftIter A d z.1.val k (torusCanonLift z.2) = sineOrbit D.K_seq D.z₀ k := by
    have h0 : D.Γ 0 0 = torusCanonLift z.2 := C_curv.base
    rw [← h0, htr 0]
    have h1 := (D.Γ_C_zero_at_nat k).1
    have h2 : re2 (D.Γ_C (k : ℤ) 0) = re2 (toC2 (sineOrbit D.K_seq D.z₀ k)) := congrArg re2 h1
    simpa [RegularOrbitData.Γ, re2_toC2] using h2
  rw [hC_eq, htr t, horb]
  by_cases hk : k < N
  · have hterm_le : M_of k * Real.exp (D.mu * (k : ℝ)) ≤ C_t := by
      have hs := Finset.single_le_sum (f := fun j => M_of j * Real.exp (D.mu * (j : ℝ)))
        (fun j _ => mul_nonneg (hM_nn j) (Real.exp_nonneg _)) (Finset.mem_range.mpr hk)
      dsimp only [C_t]; linarith
    have hexp0 : D.mu * (k : ℝ) + -D.mu * (k : ℝ) = 0 := by ring
    calc norm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)
        ≤ M_of k := hM_bd k t ht_icc
      _ = (M_of k * Real.exp (D.mu * (k : ℝ))) * Real.exp (-D.mu * (k : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
      _ ≤ C_t * Real.exp (-D.mu * (k : ℝ)) := mul_le_mul_of_nonneg_right hterm_le (Real.exp_nonneg _)
  · have hkN : N ≤ k := not_lt.mp hk
    have htR : (t : ℂ) ∈ ball (0 : ℂ) ((10 : ℕ) + 2 : ℝ) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; push_cast; linarith only [ht_abs]
    have hEqC : toC2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k) = D.Z_lim k (t : ℂ) := by
      have h1 : toC2 (D.Γ k t) = toC2 (sineOrbit D.K_seq D.z₀ k) + D.Z_lim k (t : ℂ) := by
        rw [D.toC2_Γ k t, D.Γ_C_eq_anchorCurve 10 k htR]
        exact D.anchorCurve_nat_ge hR1 hcut hkN htR
      rw [toC2_sub, h1, add_sub_cancel_left]
    have hnorm : ‖toC2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)‖ ≤ Real.exp (-D.mu * (k : ℝ)) := by
      rw [hEqC]
      exact (D.norm_Z_lim_le hR1 (le_trans hcut hkN) htR).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 _))
    calc norm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)
        ≤ 2 * ‖toC2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)‖ := eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * Real.exp (-D.mu * (k : ℝ)) := mul_le_mul_of_nonneg_left hnorm zero_le_two
      _ ≤ C_t * Real.exp (-D.mu * (k : ℝ)) := mul_le_mul_of_nonneg_right hCt_ge2 (Real.exp_nonneg _)

/-! ### 2. `(M + 1)`-site Banach contraction & geometric interior decay -/

lemma exists_fixedPoint_pi_box {M : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {T : (Fin (M + 1) → ℝ × ℝ) → (Fin (M + 1) → ℝ × ℝ)}
    (hmaps : ∀ x : Fin (M + 1) → ℝ × ℝ,
      (∀ l, |(x l).1| ≤ r₀ ∧ |(x l).2| ≤ r₀) → (∀ l, |(T x l).1| ≤ r₀ ∧ |(T x l).2| ≤ r₀))
    (hlip : ∀ x y : Fin (M + 1) → ℝ × ℝ,
      (∀ l, |(x l).1| ≤ r₀ ∧ |(x l).2| ≤ r₀) →
      (∀ l, |(y l).1| ≤ r₀ ∧ |(y l).2| ≤ r₀) →
      dist (T x) (T y) ≤ (1 / 8 : ℝ) * dist x y) :
    ∃ x : Fin (M + 1) → ℝ × ℝ, (∀ l, |(x l).1| ≤ r₀ ∧ |(x l).2| ≤ r₀) ∧ T x = x := by
  let S : Set (Fin (M + 1) → ℝ × ℝ) := Metric.closedBall 0 r₀
  have hmem_iff : ∀ x : Fin (M + 1) → ℝ × ℝ, x ∈ S ↔ ∀ l, |(x l).1| ≤ r₀ ∧ |(x l).2| ≤ r₀ := by
    intro x
    simp only [S, Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg hr₀.le]
    refine forall_congr' fun l => ?_
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  have hS_closed : IsClosed S := Metric.isClosed_closedBall
  have h0_mem : (0 : Fin (M + 1) → ℝ × ℝ) ∈ S := (hmem_iff 0).mpr fun _ => ⟨by simp [hr₀.le], by simp [hr₀.le]⟩
  let seq : ℕ → Fin (M + 1) → ℝ × ℝ := fun k => T^[k] 0
  have hseq_mem : ∀ k, seq k ∈ S := fun k => by
    induction k with
    | zero => exact h0_mem
    | succ k ih =>
      rw [show seq (k + 1) = T (seq k) from Function.iterate_succ_apply' T k 0, hmem_iff]
      exact hmaps _ ((hmem_iff _).mp ih)
  have hstep : ∀ k, dist (seq (k + 1)) (seq k) ≤ (1 / 8 : ℝ) ^ k * dist (T 0) 0 := fun k => by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      rw [show seq (k + 2) = T (seq (k + 1)) from Function.iterate_succ_apply' T (k + 1) 0,
        show seq (k + 1) = T (seq k) from Function.iterate_succ_apply' T k 0]
      have hL := hlip _ _ ((hmem_iff _).mp (hseq_mem (k + 1))) ((hmem_iff _).mp (hseq_mem k))
      rw [show T (T (seq k)) = T (seq (k + 1)) from by
        rw [show seq (k + 1) = T (seq k) from Function.iterate_succ_apply' T k 0]]
      calc dist (T (seq (k + 1))) (T (seq k))
          ≤ (1 / 8 : ℝ) * dist (seq (k + 1)) (seq k) := hL
        _ ≤ (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ k * dist (T 0) 0) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 8 : ℝ) ^ (k + 1) * dist (T 0) 0 := by rw [pow_succ']; ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 8 : ℝ) (dist (T 0) 0) (by norm_num) (fun k => by
      rw [dist_comm]; simpa only [mul_comm (dist (T 0) 0)] using hstep k)
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_mem : x ∈ S := hS_closed.mem_of_tendsto hx_lim (Eventually.of_forall hseq_mem)
  have hT_lim : Tendsto (fun k => T (seq k)) atTop (𝓝 (T x)) := by
    rw [Metric.tendsto_atTop] at hx_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx_lim ε hε
    exact ⟨N, fun k hk => (hlip _ _ ((hmem_iff _).mp (hseq_mem k)) ((hmem_iff _).mp hx_mem)).trans_lt
      (by linarith only [hN k hk, dist_nonneg (x := seq k) (y := x)])⟩
  have hshift_lim : Tendsto (fun k => T (seq k)) atTop (𝓝 x) := by
    have h1 : (fun k => T (seq k)) = fun k => seq (k + 1) :=
      funext fun k => (Function.iterate_succ_apply' T k 0).symm
    rw [h1]
    exact hx_lim.comp (tendsto_add_atTop_nat 1)
  exact ⟨x, (hmem_iff x).mp hx_mem, tendsto_nhds_unique hT_lim hshift_lim⟩

/-- Given a `(1/8)`-Lipschitz return branch `Q` and `(1/8)`-Lipschitz boundary graphs `φ, ψ`
on `[-r_eff, r_eff]`, solves the periodic fixed point `(s_*, u_*)` AND for every `M ≥ 1`
solves the `(M + 1)`-site chain with geometric interior decay `2 * r_eff * (1/4)^{min k (M-1-k)}`. -/
lemma repeated_chain_solve {r_eff : ℝ} (hr : 0 < r_eff)
    {Q : ℝ × ℝ → ℝ × ℝ} {φ ψ : ℝ → ℝ}
    (hQ0 : max |(Q (0, 0)).1| |(Q (0, 0)).2| ≤ r_eff / 2)
    (hQ_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff → |q.1| ≤ r_eff → |q.2| ≤ r_eff →
      max |(Q p).1 - (Q q).1| |(Q p).2 - (Q q).2| ≤ (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2|)
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ_lip : ∀ u₁ u₂ : ℝ, |u₁| ≤ r_eff → |u₂| ≤ r_eff → |φ u₁ - φ u₂| ≤ (1 / 8 : ℝ) * |u₁ - u₂|)
    (hψ_lip : ∀ s₁ s₂ : ℝ, |s₁| ≤ r_eff → |s₂| ≤ r_eff → |ψ s₁ - ψ s₂| ≤ (1 / 8 : ℝ) * |s₁ - s₂|) :
    ∃ p_star : ℝ × ℝ,
      |p_star.1| ≤ r_eff ∧ |p_star.2| ≤ r_eff ∧
      (Q p_star).1 = p_star.2 ∧ (Q p_star).2 = p_star.1 ∧
      ∀ M : ℕ, 1 ≤ M →
        ∃ x : Fin (M + 1) → ℝ × ℝ,
          (∀ l, |(x l).1| ≤ r_eff ∧ |(x l).2| ≤ r_eff) ∧
          (x ⟨0, Nat.zero_lt_succ M⟩).1 = φ (x ⟨0, Nat.zero_lt_succ M⟩).2 ∧
          (x ⟨M, Nat.lt_succ_self M⟩).2 = ψ (x ⟨M, Nat.lt_succ_self M⟩).1 ∧
          (∀ k : Fin M,
            (Q ((x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1, (x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2)).1 =
              (x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).2 ∧
            (Q ((x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1, (x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2)).2 =
              (x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).1) ∧
          (∀ k : Fin M,
            max |(x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1 - p_star.1|
                |(x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2 - p_star.2| ≤
              2 * r_eff * (1 / 4 : ℝ) ^ (min k.val (M - 1 - k.val))) := by
  -- Helper: `Q` maps `[-r_eff, r_eff]²` into `[-r_eff, r_eff]²`
  have hQ_maps : ∀ p : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff → |(Q p).1| ≤ r_eff ∧ |(Q p).2| ≤ r_eff := by
    intro p hp1 hp2
    have hL := hQ_lip p (0, 0) hp1 hp2 (by simp [hr.le]) (by simp [hr.le])
    simp only [sub_zero] at hL
    have hbd : max |(Q p).1 - (Q (0, 0)).1| |(Q p).2 - (Q (0, 0)).2| ≤ (1 / 8 : ℝ) * r_eff :=
      hL.trans (mul_le_mul_of_nonneg_left (max_le hp1 hp2) (by norm_num))
    constructor
    · have ht := abs_add_le ((Q p).1 - (Q (0, 0)).1) (Q (0, 0)).1
      rw [sub_add_cancel] at ht
      linarith only [ht, le_max_left |(Q p).1 - (Q (0, 0)).1| |(Q p).2 - (Q (0, 0)).2|,
        le_max_left |(Q (0, 0)).1| |(Q (0, 0)).2|, hbd, hQ0, hr]
    · have ht := abs_add_le ((Q p).2 - (Q (0, 0)).2) (Q (0, 0)).2
      rw [sub_add_cancel] at ht
      linarith only [ht, le_max_right |(Q p).1 - (Q (0, 0)).1| |(Q p).2 - (Q (0, 0)).2|,
        le_max_right |(Q (0, 0)).1| |(Q (0, 0)).2|, hbd, hQ0, hr]
  -- Step 1: Solve the periodic fixed point `R (s, u) = ((Q (s, u)).2, (Q (s, u)).1)`
  let R_per : ℝ × ℝ → ℝ × ℝ := fun p => ((Q p).2, (Q p).1)
  have hR_maps : ∀ p : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff → |(R_per p).1| ≤ r_eff ∧ |(R_per p).2| ≤ r_eff :=
    fun p hp1 hp2 => ⟨(hQ_maps p hp1 hp2).2, (hQ_maps p hp1 hp2).1⟩
  have hR_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff → |q.1| ≤ r_eff → |q.2| ≤ r_eff →
      max |(R_per p).1 - (R_per q).1| |(R_per p).2 - (R_per q).2| ≤ (1 / 4 : ℝ) * max |p.1 - q.1| |p.2 - q.2| := by
    intro p q hp1 hp2 hq1 hq2
    dsimp only [R_per]
    rw [max_comm]
    exact (hQ_lip p q hp1 hp2 hq1 hq2).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (le_max_of_le_left (abs_nonneg _)))
  obtain ⟨p_star, hps1, hps2, hps_fix⟩ := exists_fixedPoint_box hr hR_maps hR_lip
  have hQ_star1 : (Q p_star).1 = p_star.2 := congrArg Prod.snd hps_fix
  have hQ_star2 : (Q p_star).2 = p_star.1 := congrArg Prod.fst hps_fix
  refine ⟨p_star, hps1, hps2, hQ_star1, hQ_star2, ?_⟩
  -- Step 2: For any `M ≥ 1`, solve the `(M + 1)`-site coupled contraction `T_M`
  intro M hM
  let T_M : (Fin (M + 1) → ℝ × ℝ) → (Fin (M + 1) → ℝ × ℝ) := fun x l =>
    (if h0 : l.val = 0 then φ (x l).2
     else (Q ((x ⟨l.val - 1, by omega⟩).1, (x l).2)).2,
     if hM' : l.val < M then (Q ((x l).1, (x ⟨l.val + 1, by omega⟩).2)).1
     else ψ (x l).1)
  have hTM_maps : ∀ x : Fin (M + 1) → ℝ × ℝ,
      (∀ l, |(x l).1| ≤ r_eff ∧ |(x l).2| ≤ r_eff) →
      (∀ l, |(T_M x l).1| ≤ r_eff ∧ |(T_M x l).2| ≤ r_eff) := by
    intro x hx l
    dsimp only [T_M]
    constructor
    · split_ifs with h0
      · have h1 := hφ_lip (x l).2 0 (hx l).2 (by simp [hr.le])
        rw [hφ0, sub_zero, sub_zero] at h1; linarith only [h1, (hx l).2, hr]
      · exact (hQ_maps ((x ⟨l.val - 1, by omega⟩).1, (x l).2) (hx ⟨l.val - 1, by omega⟩).1 (hx l).2).2
    · split_ifs with hM'
      · exact (hQ_maps ((x l).1, (x ⟨l.val + 1, by omega⟩).2) (hx l).1 (hx ⟨l.val + 1, by omega⟩).2).1
      · have h1 := hψ_lip (x l).1 0 (hx l).1 (by simp [hr.le])
        rw [hψ0, sub_zero, sub_zero] at h1; linarith only [h1, (hx l).1, hr]
  have hTM_lip : ∀ x y : Fin (M + 1) → ℝ × ℝ,
      (∀ l, |(x l).1| ≤ r_eff ∧ |(x l).2| ≤ r_eff) →
      (∀ l, |(y l).1| ≤ r_eff ∧ |(y l).2| ≤ r_eff) →
      dist (T_M x) (T_M y) ≤ (1 / 8 : ℝ) * dist x y := by
    intro x y hx hy
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
    intro l
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    have hcoord_le : ∀ j : Fin (M + 1), |(x j).1 - (y j).1| ≤ dist x y ∧ |(x j).2 - (y j).2| ≤ dist x y := fun j => by
      have hj : dist (x j) (y j) ≤ dist x y := dist_le_pi_dist x y j
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hj
      exact hj
    dsimp only [T_M]
    constructor
    · split_ifs with h0
      · exact (hφ_lip _ _ (hx l).2 (hy l).2).trans
          (mul_le_mul_of_nonneg_left (hcoord_le l).2 (by norm_num))
      · let lp : Fin (M + 1) := ⟨l.val - 1, by omega⟩
        have hL := (le_max_right _ _).trans
          (hQ_lip ((x lp).1, (x l).2) ((y lp).1, (y l).2) (hx lp).1 (hx l).2 (hy lp).1 (hy l).2)
        exact hL.trans (mul_le_mul_of_nonneg_left (max_le (hcoord_le lp).1 (hcoord_le l).2) (by norm_num))
    · split_ifs with hM'
      · let ln : Fin (M + 1) := ⟨l.val + 1, by omega⟩
        have hL := (le_max_left _ _).trans
          (hQ_lip ((x l).1, (x ln).2) ((y l).1, (y ln).2) (hx l).1 (hx ln).2 (hy l).1 (hy ln).2)
        exact hL.trans (mul_le_mul_of_nonneg_left (max_le (hcoord_le l).1 (hcoord_le ln).2) (by norm_num))
      · exact (hψ_lip _ _ (hx l).1 (hy l).1).trans
          (mul_le_mul_of_nonneg_left (hcoord_le l).1 (by norm_num))
  obtain ⟨x, hx_box, hx_fix⟩ := exists_fixedPoint_pi_box hr hTM_maps hTM_lip
  have hleft : (x ⟨0, Nat.zero_lt_succ M⟩).1 = φ (x ⟨0, Nat.zero_lt_succ M⟩).2 := by
    have h := congrArg (fun f => (f ⟨0, Nat.zero_lt_succ M⟩).1) hx_fix
    simpa [T_M] using h.symm
  have hright : (x ⟨M, Nat.lt_succ_self M⟩).2 = ψ (x ⟨M, Nat.lt_succ_self M⟩).1 := by
    have h := congrArg (fun f => (f ⟨M, Nat.lt_succ_self M⟩).2) hx_fix
    simpa [T_M] using h.symm
  have hblock : ∀ k : Fin M,
      (Q ((x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1, (x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2)).1 =
        (x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).2 ∧
      (Q ((x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1, (x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2)).2 =
        (x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).1 := fun k => by
    constructor
    · have h := congrArg (fun f => (f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).2) hx_fix
      simpa [T_M, k.isLt] using h
    · have h := congrArg (fun f => (f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).1) hx_fix
      simpa [T_M] using h
  refine ⟨x, hx_box, hleft, hright, hblock, ?_⟩
  -- Step 3: Geometric interior decay via discrete maximum principle on weighted errors
  let d_blk : Fin M → ℝ := fun k =>
    max |(x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1 - p_star.1|
        |(x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2 - p_star.2|
  let μ : Fin M → ℝ := fun k => (1 / 4 : ℝ) ^ (min k.val (M - 1 - k.val))
  have hμ_pos : ∀ k : Fin M, 0 < μ k := fun k => pow_pos (by norm_num) _
  have hd_bd2r : ∀ k : Fin M, d_blk k ≤ 2 * r_eff := fun k => by
    refine max_le ?_ ?_
    · exact (abs_sub _ _).trans (by linarith only [(hx_box ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1, hps1])
    · exact (abs_sub _ _).trans (by linarith only [(hx_box ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2, hps2])
  -- Interior inequality: for `0 < k.val` and `k.val + 1 < M`, `d_blk k ≤ (1/8) * max (d_blk (k-1)) (d_blk (k+1))`
  have hd_int : ∀ (k : Fin M) (hk0 : 0 < k.val) (hkM : k.val + 1 < M),
      d_blk k ≤ (1 / 8 : ℝ) * max (d_blk ⟨k.val - 1, by omega⟩) (d_blk ⟨k.val + 1, by omega⟩) := by
    intro k hk0 hkM
    let kprev : Fin M := ⟨k.val - 1, by omega⟩
    let knext : Fin M := ⟨k.val + 1, by omega⟩
    have h1 : |(x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1 - p_star.1| ≤ (1 / 8 : ℝ) * d_blk kprev := by
      have heq1 : (x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1 =
          (Q ((x ⟨kprev.val, Nat.lt_succ_of_lt kprev.isLt⟩).1,
              (x ⟨kprev.val + 1, Nat.succ_lt_succ kprev.isLt⟩).2)).2 := by
        have h := (hblock kprev).2
        have hidx_eq : (⟨kprev.val + 1, Nat.succ_lt_succ kprev.isLt⟩ : Fin (M + 1)) =
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext (by dsimp [kprev]; omega)
        rw [← hidx_eq]; exact h.symm
      rw [heq1, ← hQ_star2]
      exact (le_max_right _ _).trans (hQ_lip _ p_star
        (hx_box ⟨kprev.val, Nat.lt_succ_of_lt kprev.isLt⟩).1
        (hx_box ⟨kprev.val + 1, Nat.succ_lt_succ kprev.isLt⟩).2 hps1 hps2)
    have h2 : |(x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2 - p_star.2| ≤ (1 / 8 : ℝ) * d_blk knext := by
      have heq2 : (x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2 =
          (Q ((x ⟨knext.val, Nat.lt_succ_of_lt knext.isLt⟩).1,
              (x ⟨knext.val + 1, Nat.succ_lt_succ knext.isLt⟩).2)).1 := by
        have h := (hblock knext).1
        have hidx_eq : (⟨knext.val, Nat.lt_succ_of_lt knext.isLt⟩ : Fin (M + 1)) =
            ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := Fin.ext rfl
        rw [← hidx_eq]; exact h.symm
      rw [heq2, ← hQ_star1]
      exact (le_max_left _ _).trans (hQ_lip _ p_star
        (hx_box ⟨knext.val, Nat.lt_succ_of_lt knext.isLt⟩).1
        (hx_box ⟨knext.val + 1, Nat.succ_lt_succ knext.isLt⟩).2 hps1 hps2)
    exact max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  -- Maximize `w k := d_blk k / μ k` over the nonempty finite type `Fin M`
  let w : Fin M → ℝ := fun k => d_blk k / μ k
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨k_max, _, hk_max⟩ := Finset.exists_max_image Finset.univ w hne
  have hB_le : w k_max ≤ 2 * r_eff := by
    by_cases h0 : k_max.val = 0
    · have hμ1 : μ k_max = 1 := by simp [μ, h0]
      dsimp only [w]; rw [hμ1, div_one]; exact hd_bd2r k_max
    · by_cases hEnd : k_max.val + 1 = M
      · have hμ1 : μ k_max = 1 := by simp [μ, show M - 1 - k_max.val = 0 by omega]
        dsimp only [w]; rw [hμ1, div_one]; exact hd_bd2r k_max
      · have hk0 : 0 < k_max.val := by omega
        have hkM : k_max.val + 1 < M := by omega
        let kprev : Fin M := ⟨k_max.val - 1, by omega⟩
        let knext : Fin M := ⟨k_max.val + 1, by omega⟩
        have hμ_prev : μ kprev ≤ 4 * μ k_max := by
          have hexp : min k_max.val (M - 1 - k_max.val) ≤ min kprev.val (M - 1 - kprev.val) + 1 := by
            dsimp [kprev]; omega
          have hpow : (1 / 4 : ℝ) ^ (min kprev.val (M - 1 - kprev.val) + 1) ≤
              (1 / 4 : ℝ) ^ (min k_max.val (M - 1 - k_max.val)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
          rw [pow_succ] at hpow
          dsimp only [μ]; linarith only [hpow]
        have hμ_next : μ knext ≤ 4 * μ k_max := by
          have hexp : min k_max.val (M - 1 - k_max.val) ≤ min knext.val (M - 1 - knext.val) + 1 := by
            dsimp [knext]; omega
          have hpow : (1 / 4 : ℝ) ^ (min knext.val (M - 1 - knext.val) + 1) ≤
              (1 / 4 : ℝ) ^ (min k_max.val (M - 1 - k_max.val)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
          rw [pow_succ] at hpow
          dsimp only [μ]; linarith only [hpow]
        have hw_nn : 0 ≤ w k_max :=
          div_nonneg (le_max_of_le_left (abs_nonneg _)) (hμ_pos k_max).le
        have hdp : d_blk kprev ≤ w k_max * (4 * μ k_max) := by
          have h1 : d_blk kprev = w kprev * μ kprev := (div_mul_cancel₀ _ (hμ_pos kprev).ne').symm
          rw [h1]
          exact (mul_le_mul_of_nonneg_right (hk_max kprev (Finset.mem_univ _)) (hμ_pos kprev).le).trans
            (mul_le_mul_of_nonneg_left hμ_prev hw_nn)
        have hdn : d_blk knext ≤ w k_max * (4 * μ k_max) := by
          have h1 : d_blk knext = w knext * μ knext := (div_mul_cancel₀ _ (hμ_pos knext).ne').symm
          rw [h1]
          exact (mul_le_mul_of_nonneg_right (hk_max knext (Finset.mem_univ _)) (hμ_pos knext).le).trans
            (mul_le_mul_of_nonneg_left hμ_next hw_nn)
        have hstep := (hd_int k_max hk0 hkM).trans
          (mul_le_mul_of_nonneg_left (max_le hdp hdn) (by norm_num))
        have hw_half : w k_max ≤ (1 / 2 : ℝ) * w k_max := by
          dsimp only [w]; rw [div_le_iff₀ (hμ_pos k_max)]
          linarith only [hstep]
        linarith only [hw_half, hw_nn, hr]
  intro k
  have hk_le : d_blk k / μ k ≤ 2 * r_eff := (hk_max k (Finset.mem_univ _)).trans hB_le
  exact (div_le_iff₀ (hμ_pos k)).mp hk_le

/-! ### 3. 10-line Poincaré recurrence & packaged `RepeatedClosingSetup` -/

lemma exists_poincare_return_meas {A : ℝ} {d : SineSchedule}
    {S : Set (Fin d.period × RadianTorus)} (hS_meas : MeasurableSet S)
    (hS_pos : 0 < scheduleArea d S) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ z ∈ S, ∃ n : ℕ, N₀ ≤ n ∧ d.period ∣ n ∧ (scheduleMap A d)^[n] z ∈ S := by
  let step : ℕ := N₀ * d.period
  have hstep_pos : 0 < step := Nat.mul_pos hN₀ d.period_pos
  let T := (scheduleMap A d)^[step]
  have hT_mp : MeasurePreserving T (scheduleArea d) (scheduleArea d) :=
    (measurePreserving_scheduleMap A d).iterate step
  have hnot_disj : ¬ Pairwise (fun k₁ k₂ : ℕ => Disjoint (T^[k₁] ⁻¹' S) (T^[k₂] ⁻¹' S)) := by
    intro hdisj
    have hsum := measure_iUnion (μ := scheduleArea d) hdisj
      (fun k => hS_meas.preimage (hT_mp.iterate k).measurable)
    have hmeas_k : ∀ k : ℕ, scheduleArea d (T^[k] ⁻¹' S) = scheduleArea d S :=
      fun k => (hT_mp.iterate k).measure_preimage hS_meas.nullMeasurableSet
    simp_rw [hmeas_k] at hsum
    have htop : ∑' (_ : ℕ), scheduleArea d S = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hS_pos.ne'
    have hle : scheduleArea d (⋃ k : ℕ, T^[k] ⁻¹' S) ≤ scheduleArea d univ :=
      measure_mono (subset_univ _)
    have hprob : scheduleArea d univ = 1 := measure_univ
    rw [hsum, htop, hprob] at hle
    exact not_le_of_gt ENNReal.one_lt_top hle
  rw [Pairwise] at hnot_disj
  push Not at hnot_disj
  obtain ⟨k₁, k₂, hne, hnd⟩ := hnot_disj
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨x, hx1, hx2⟩ := hnd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨T^[k₁] x, hx1, (k₂ - k₁) * step, ?_, ?_, ?_⟩
    · have h1 : 1 ≤ k₂ - k₁ := by omega
      have h2 : N₀ ≤ step := Nat.le_mul_of_pos_right N₀ d.period_pos
      exact h2.trans (Nat.le_mul_of_pos_left step h1)
    · exact dvd_mul_of_dvd_right (dvd_mul_left d.period N₀) (k₂ - k₁)
    · have hiter : (scheduleMap A d)^[(k₂ - k₁) * step] (T^[k₁] x) = T^[k₂] x := by
        dsimp only [T]
        rw [← Function.iterate_mul, ← Function.iterate_add_apply,
          show (k₂ - k₁) * step + step * k₁ = step * k₂ by
            rw [mul_comm (k₂ - k₁) step, ← mul_add, Nat.sub_add_cancel hlt.le]]
        rw [Function.iterate_mul]
      rw [hiter]; exact hx2
  · refine ⟨T^[k₂] x, hx2, (k₁ - k₂) * step, ?_, ?_, ?_⟩
    · have h1 : 1 ≤ k₁ - k₂ := by omega
      have h2 : N₀ ≤ step := Nat.le_mul_of_pos_right N₀ d.period_pos
      exact h2.trans (Nat.le_mul_of_pos_left step h1)
    · exact dvd_mul_of_dvd_right (dvd_mul_left d.period N₀) (k₁ - k₂)
    · have hiter : (scheduleMap A d)^[(k₁ - k₂) * step] (T^[k₂] x) = T^[k₁] x := by
        dsimp only [T]
        rw [← Function.iterate_mul, ← Function.iterate_add_apply,
          show (k₁ - k₂) * step + step * k₂ = step * k₁ by
            rw [mul_comm (k₁ - k₂) step, ← mul_add, Nat.sub_add_cancel hgt.le]]
        rw [Function.iterate_mul]
      rw [hiter]; exact hx1

/-- Packaged data for the `M`-repeated saddle insertion (`R09` & `R24`). -/
structure RepeatedClosingSetup (A : ℝ) (d : SineSchedule)
    (X N : Set (Fin d.period × RadianTorus)) where
  P : RefinedPieceData A d
  χ₀ : ℝ
  C : ℝ
  hχ₀ : 0 < χ₀
  hC : 1 ≤ C
  z : Fin d.period × RadianTorus
  hz_X : z ∈ X
  hz_P : z ∈ P.piece
  E₀ : ℝ × ℝ
  Y₀ : ℝ × ℝ
  E_n : ℝ × ℝ
  Y_n : ℝ × ℝ
  n : ℕ
  hn_pos : 1 ≤ n
  hn_per : d.period ∣ n
  hE_col : det2 (unstableVelOf A d P.m' z) E₀ = 0
  hY_col : det2 (normY (decodeIdx P.m) A d z) Y₀ = 0
  hTup0 : (z, E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C
  hTupn : ((scheduleMap A d)^[n] z, E_n, Y_n) ∈ PesinTuple A d χ₀ (χ₀ / 40) C
  k_q : ℤ
  k_p : ℤ
  r_eff : ℝ
  hr_eff : 0 < r_eff
  branch : ℝ × ℝ → Fin (n + 1) → ℝ × ℝ
  hbranch_orb : ∀ p : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff →
    ∀ j : Fin (n + 1),
      scheduleLiftIter A d P.i₀.val j.val (torusCanonLift z.2 + branch p ⟨0, Nat.zero_lt_succ n⟩) =
        scheduleLiftIter A d P.i₀.val j.val (torusCanonLift z.2) + branch p j
  hbranch_coords : ∀ p : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff →
    let Δ := scheduleLiftIter A d P.i₀.val n (torusCanonLift z.2) -
      (2 * Real.pi * k_q, 2 * Real.pi * k_p) - torusCanonLift z.2
    sCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩) = p.1 ∧
    uCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ) = p.2
  hQ_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff → |q.1| ≤ r_eff → |q.2| ≤ r_eff →
    let Δ := scheduleLiftIter A d P.i₀.val n (torusCanonLift z.2) -
      (2 * Real.pi * k_q, 2 * Real.pi * k_p) - torusCanonLift z.2
    max |uCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩) - uCoord E₀ Y₀ (branch q ⟨0, Nat.zero_lt_succ n⟩)|
        |sCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ) - sCoord E₀ Y₀ (branch q ⟨n, Nat.lt_succ_self n⟩ + Δ)| ≤
      (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2|
  p_star : ℝ × ℝ
  hp_star_box : |p_star.1| ≤ r_eff / 2 ∧ |p_star.2| ≤ r_eff / 2
  p_lift : ℝ × ℝ
  hp_lift_def : p_lift = torusCanonLift z.2 + branch p_star ⟨0, Nat.zero_lt_succ n⟩
  hp_per : scheduleLiftIter A d P.i₀.val n p_lift =
    p_lift + (2 * Real.pi * k_q, 2 * Real.pi * k_p)
  C_sh : ℝ
  β_sh : ℝ
  hC_sh : 0 < C_sh
  hβ_sh : 0 < β_sh
  w_lift : ℕ → ℝ × ℝ
  x_chain : ∀ M : ℕ, Fin (M + 1) → ℝ × ℝ
  hx_chain_box : ∀ M : ℕ, 1 ≤ M → ∀ l : Fin (M + 1),
    |(x_chain M l).1| ≤ r_eff / 2 ∧ |(x_chain M l).2| ≤ r_eff / 2
  hw_not_N : ∀ M : ℕ, 1 ≤ M → (P.i₀, radianLiftProj (w_lift M)) ∉ N
  hw_on_U : ∀ M : ℕ, 1 ≤ M → ∃ t₀ ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
    w_lift M = borelProjUnstable A d P.m' z t₀
  hw_end_on_S : ∀ M : ℕ, 1 ≤ M → ∃ s_M ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
    ((scheduleMap A d)^[M * n] (P.i₀, radianLiftProj (w_lift M))) =
      (P.i₀, radianLiftProj (borelProjGamma A d P.m z s_M))
  hw_block_lift : ∀ M : ℕ, 1 ≤ M → ∀ k : Fin M, ∀ r : Fin (n + 1),
    ((scheduleMap A d)^[k.val * n + r.val] (P.i₀, radianLiftProj (w_lift M))) =
      (⟨(P.i₀.val + r.val) % d.period, Nat.mod_lt _ d.period_pos⟩,
       radianLiftProj (scheduleLiftIter A d P.i₀.val r.val
         (torusCanonLift z.2 + branch ((x_chain M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1,
           (x_chain M ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2) ⟨0, Nat.zero_lt_succ n⟩)))
  hshad_past : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ,
    dist ((scheduleInvMap A d)^[k] (P.i₀, radianLiftProj (w_lift M))).2
      ((scheduleInvMap A d)^[k] z).2 ≤ C_sh * Real.exp (-β_sh * (k : ℝ))
  hshad_mid : ∀ M : ℕ, 1 ≤ M → ∀ j : ℕ, j ≤ M * n →
    dist ((scheduleMap A d)^[j] (P.i₀, radianLiftProj (w_lift M))).2
      ((scheduleMap A d)^[j] (P.i₀, radianLiftProj p_lift)).2 ≤
      C_sh * Real.exp (-β_sh * (min j (M * n - j) : ℝ))
  hshad_fut : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ,
    dist ((scheduleMap A d)^[M * n + k] (P.i₀, radianLiftProj (w_lift M))).2
      ((scheduleMap A d)^[k] z).2 ≤ C_sh * Real.exp (-β_sh * (k : ℝ))

end SmallParameterStandardMap.Rigidity.R09
