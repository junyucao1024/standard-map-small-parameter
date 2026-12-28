module

public import SmallParameterStandardMap.Rigidity.R09.Step2b1_PesinAlignAndTail

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2b): Assembly of `RepeatedClosingSetup`

Assembles `exists_repeated_closing_setup` from `exists_aligned_close_return`
(`Step2b1_PesinAlignAndTail`) and `repeated_chain_solve` (`Step2a_RepeatedOrbit`), verifying
block-by-block gluing, null avoidance, and uniform exponential shadowing on all three regions
(past tail, middle `M`-block segment, and future tail).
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

/-- Small-arc projective parameter control for the start (`t₀`) and end (`s_M`) points
of an `M`-repeated closing orbit, ensuring `projParamR` stays inside `[-2, 2]` so
`borelProjGamma = C.Γ 0 ∘ projParamR` and `projGamma_deriv_decay_at` apply uniformly. -/
def HasSmallArcEndpoints {A : ℝ} {d : SineSchedule} {X N : Set (Fin d.period × RadianTorus)}
    (S : RepeatedClosingSetup A d X N) : Prop :=
  (∃ δ_f : ℝ, 0 < δ_f ∧ δ_f ≤ 1 ∧
    4 * (|borelProjB (decodeIdx S.P.m) A d (decodePiece S.P.m).1 S.z| + 1) * δ_f ≤ 1 ∧
    ∀ M : ℕ, 1 ≤ M → ∃ s_M ∈ Icc (-δ_f) δ_f, s_M ∈ Icc (-(returnSubRadius S.P)) (returnSubRadius S.P) ∧
      ((scheduleMap A d)^[M * S.n] (S.P.i₀, radianLiftProj (S.w_lift M))) =
        (S.P.i₀, radianLiftProj (borelProjGamma A d S.P.m S.z s_M))) ∧
  (∃ δ_p : ℝ, 0 < δ_p ∧ δ_p ≤ 1 ∧
    4 * (|borelProjB (decodeIdx S.P.m') A d (decodePiece S.P.m').1 (scheduleRev d S.z)| + 1) * δ_p ≤ 1 ∧
    ∀ M : ℕ, 1 ≤ M → ∃ t₀ ∈ Icc (-δ_p) δ_p, t₀ ∈ Icc (-(returnSubRadius S.P)) (returnSubRadius S.P) ∧
      S.w_lift M = borelProjUnstable A d S.P.m' S.z t₀)

theorem exists_repeated_closing_setup_with_small_arcs {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)}
    (hX_meas : MeasurableSet X) (hX_reg : X ⊆ scheduleRegSet A d)
    (hX_pos : 0 < scheduleArea d X) (hN_null : scheduleArea d N = 0) :
    ∃ S : RepeatedClosingSetup A d X N, HasSmallArcEndpoints S := by
  classical
  obtain ⟨R⟩ := exists_aligned_close_return hA hX_meas hX_reg hX_pos hN_null
  set P := R.P; set z := R.z; set E₀ := R.E₀; set Y₀ := R.Y₀
  set n := R.n; set k_q := R.k_q; set k_p := R.k_p
  set z_lift := torusCanonLift z.2
  set Δ : ℝ × ℝ := scheduleLiftIter A d P.i₀.val n z_lift - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift
  set r_half : ℝ := R.r_eff / 2
  have hrhalf_pos : 0 < r_half := div_pos R.hr_eff two_pos
  have hrhalf_le : r_half ≤ R.r_eff := by dsimp only [r_half]; linarith only [R.hr_eff]
  have hz_sh : z.1 = P.i₀ := P.hsh z R.hz_P
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one R.hn_pos
  let Q : ℝ × ℝ → ℝ × ℝ := fun p =>
    (uCoord E₀ Y₀ (R.branch p ⟨0, Nat.zero_lt_succ n⟩),
     sCoord E₀ Y₀ (R.branch p ⟨n, Nat.lt_succ_self n⟩ + Δ))
  obtain ⟨p_star, hps1, hps2, hQs1, hQs2, hchain_ex⟩ :=
    repeated_chain_solve (Q := Q) hrhalf_pos R.hQ0_half
      (fun p q hp1 hp2 hq1 hq2 => R.hQ_lip p q (hp1.trans hrhalf_le) (hp2.trans hrhalf_le)
        (hq1.trans hrhalf_le) (hq2.trans hrhalf_le))
      R.hφ0 R.hψ0
      (fun u₁ u₂ hu₁ hu₂ => R.hφ_lip u₁ u₂ (hu₁.trans hrhalf_le) (hu₂.trans hrhalf_le))
      (fun s₁ s₂ hs₁ hs₂ => R.hψ_lip s₁ s₂ (hs₁.trans hrhalf_le) (hs₂.trans hrhalf_le))
  have hdet0 : det2 E₀ Y₀ ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one R.hC)) R.hTup0.2.2.1)
  have hbranch_eq_frame : ∀ p : ℝ × ℝ, |p.1| ≤ R.r_eff → |p.2| ≤ R.r_eff →
      R.branch p ⟨0, Nat.zero_lt_succ n⟩ = (Q p).1 • E₀ + p.1 • Y₀ ∧
      R.branch p ⟨n, Nat.lt_succ_self n⟩ + Δ = p.2 • E₀ + (Q p).2 • Y₀ := fun p hp1 hp2 => by
    have hsp := R.hbranch_coords p hp1 hp2
    constructor
    · conv_lhs => rw [frame_decomp hdet0 (R.branch p ⟨0, Nat.zero_lt_succ n⟩)]
      rw [hsp.1]
    · conv_lhs => rw [frame_decomp hdet0 (R.branch p ⟨n, Nat.lt_succ_self n⟩ + Δ)]
      rw [hsp.2]
  set p_lift := z_lift + R.branch p_star ⟨0, Nat.zero_lt_succ n⟩
  have hp_per : scheduleLiftIter A d P.i₀.val n p_lift =
      p_lift + (2 * Real.pi * k_q, 2 * Real.pi * k_p) := by
    have horb := R.hbranch_orb p_star (hps1.trans hrhalf_le) (hps2.trans hrhalf_le) ⟨n, Nat.lt_succ_self n⟩
    have hfr := hbranch_eq_frame p_star (hps1.trans hrhalf_le) (hps2.trans hrhalf_le)
    have hbr_eq : R.branch p_star ⟨n, Nat.lt_succ_self n⟩ + Δ = R.branch p_star ⟨0, Nat.zero_lt_succ n⟩ := by
      rw [hfr.1, hfr.2, hQs1, hQs2]
    dsimp only [p_lift]
    rw [horb]
    have hsub : scheduleLiftIter A d P.i₀.val n z_lift + R.branch p_star ⟨n, Nat.lt_succ_self n⟩ =
        z_lift + (R.branch p_star ⟨n, Nat.lt_succ_self n⟩ + Δ) + (2 * Real.pi * k_q, 2 * Real.pi * k_p) := by
      dsimp only [Δ]; abel
    rw [hsub, hbr_eq]
  let x_chain : ∀ M : ℕ, Fin (M + 1) → ℝ × ℝ := fun M =>
    if hM : 1 ≤ M then Classical.choose (hchain_ex M hM) else fun _ => (0, 0)
  have hx_spec : ∀ M : ℕ, 1 ≤ M →
      (∀ l, |(x_chain M l).1| ≤ r_half ∧ |(x_chain M l).2| ≤ r_half) ∧
      (x_chain M ⟨0, Nat.zero_lt_succ M⟩).1 = R.φ (x_chain M ⟨0, Nat.zero_lt_succ M⟩).2 ∧
      (x_chain M ⟨M, Nat.lt_succ_self M⟩).2 = R.ψ (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 ∧
      (∀ k : Fin M,
        (Q ((x_chain M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1,
            (x_chain M ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2)).1 =
          (x_chain M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).2 ∧
        (Q ((x_chain M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1,
            (x_chain M ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2)).2 =
          (x_chain M ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).1) ∧
      (∀ k : Fin M,
        max |(x_chain M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1 - p_star.1|
            |(x_chain M ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2 - p_star.2| ≤
          2 * r_half * (1 / 4 : ℝ) ^ (min k.val (M - 1 - k.val))) := fun M hM => by
    simp only [x_chain, hM]; exact Classical.choose_spec (hchain_ex M hM)
  let blkIn (M : ℕ) (k : Fin M) : ℝ × ℝ :=
    ((x_chain M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1, (x_chain M ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).2)
  let w_lift : ℕ → ℝ × ℝ := fun M =>
    if hM : 1 ≤ M then z_lift + R.branch (blkIn M ⟨0, hM⟩) ⟨0, Nat.zero_lt_succ n⟩ else z_lift
  have hw_on_U : ∀ M : ℕ, 1 ≤ M → ∃ t₀ ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
      w_lift M = borelProjUnstable A d P.m' z t₀ := by
    intro M hM
    obtain ⟨hbox, hleft, _, hblk, _⟩ := hx_spec M hM
    have h0 := hbox ⟨0, Nat.zero_lt_succ M⟩; have h1 := hbox ⟨1, Nat.succ_lt_succ hM⟩
    obtain ⟨t₀, ht₀, hU_eq⟩ := R.hφ_onU (x_chain M ⟨0, Nat.zero_lt_succ M⟩).2 (h0.2.trans hrhalf_le)
    refine ⟨t₀, ht₀, ?_⟩
    simp only [w_lift, hM, ↓reduceDIte]
    have hfr := (hbranch_eq_frame (blkIn M ⟨0, hM⟩) (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le)).1
    rw [hU_eq, hfr, (hblk ⟨0, hM⟩).1, ← hleft]; dsimp only [blkIn, z_lift]; abel
  have hw_block_start : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ, (hk : k ≤ M) →
      (scheduleMap A d)^[k * n] (P.i₀, radianLiftProj (w_lift M)) =
        (P.i₀, radianLiftProj (z_lift + (x_chain M ⟨k, Nat.lt_succ_of_le hk⟩).2 • E₀ +
          (x_chain M ⟨k, Nat.lt_succ_of_le hk⟩).1 • Y₀)) := by
    intro M hM k hk
    obtain ⟨hbox, _, _, hblk, _⟩ := hx_spec M hM
    induction k with
    | zero =>
      simp only [Nat.zero_mul, Function.iterate_zero_apply, w_lift, hM, ↓reduceDIte]
      have h0 := hbox ⟨0, Nat.zero_lt_succ M⟩; have h1 := hbox ⟨1, Nat.succ_lt_succ hM⟩
      have hfr := (hbranch_eq_frame (blkIn M ⟨0, hM⟩) (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le)).1
      rw [hfr, (hblk ⟨0, hM⟩).1]; dsimp only [blkIn]; congr 2; abel
    | succ k ih =>
      have hk_lt : k < M := by omega
      have hprev := ih (Nat.le_of_lt hk_lt)
      rw [show (k + 1) * n = n + k * n by ring, Function.iterate_add_apply, hprev]
      let kf : Fin M := ⟨k, hk_lt⟩
      have h0 := hbox ⟨k, Nat.lt_succ_of_lt hk_lt⟩; have h1 := hbox ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
      have hfr := hbranch_eq_frame (blkIn M kf) (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le)
      have hstart_eq : z_lift + (x_chain M ⟨k, Nat.lt_succ_of_lt hk_lt⟩).2 • E₀ +
          (x_chain M ⟨k, Nat.lt_succ_of_lt hk_lt⟩).1 • Y₀ =
          z_lift + R.branch (blkIn M kf) ⟨0, Nat.zero_lt_succ n⟩ := by
        rw [hfr.1, (hblk kf).1]; dsimp only [blkIn, kf]; abel
      rw [hstart_eq, scheduleLiftIter_proj A d P.i₀ n _]
      have hsh_eq : (⟨(P.i₀.val + n) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period) = P.i₀ := by
        apply Fin.ext; obtain ⟨q, hq⟩ := R.hn_per; have hq' : n = d.period * q := hq
        dsimp only; rw [hq', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt P.i₀.isLt]
      refine Prod.ext hsh_eq ?_
      have horb := R.hbranch_orb (blkIn M kf) (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le) ⟨n, Nat.lt_succ_self n⟩
      rw [horb]
      have hsub : scheduleLiftIter A d P.i₀.val n z_lift + R.branch (blkIn M kf) ⟨n, Nat.lt_succ_self n⟩ =
          (z_lift + (R.branch (blkIn M kf) ⟨n, Nat.lt_succ_self n⟩ + Δ)) + (2 * Real.pi * k_q, 2 * Real.pi * k_p) := by
        dsimp only [Δ]; abel
      rw [hsub]
      have hrad_shift : ∀ u : ℝ × ℝ, radianLiftProj (u + (2 * Real.pi * k_q, 2 * Real.pi * k_p)) =
          radianLiftProj u := fun u => by
        ext
        · dsimp only [radianLiftProj, Prod.fst_add]
          rw [QuotientAddGroup.eq]; refine ⟨-k_q, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
        · dsimp only [radianLiftProj, Prod.snd_add]
          rw [QuotientAddGroup.eq]; refine ⟨-k_p, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
      rw [hrad_shift, hfr.2, (hblk kf).2]; dsimp only [blkIn, kf]; congr 1; abel
  have hw_block_lift : ∀ M : ℕ, 1 ≤ M → ∀ k : Fin M, ∀ r : Fin (n + 1),
      ((scheduleMap A d)^[k.val * n + r.val] (P.i₀, radianLiftProj (w_lift M))) =
        (⟨(P.i₀.val + r.val) % d.period, Nat.mod_lt _ d.period_pos⟩,
         radianLiftProj (scheduleLiftIter A d P.i₀.val r.val
           (z_lift + R.branch (blkIn M k) ⟨0, Nat.zero_lt_succ n⟩))) := by
    intro M hM k r
    obtain ⟨hbox, _, _, hblk, _⟩ := hx_spec M hM
    rw [add_comm, Function.iterate_add_apply, hw_block_start M hM k.val (Nat.le_of_lt k.isLt)]
    have h0 := hbox ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩; have h1 := hbox ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    have hfr := (hbranch_eq_frame (blkIn M k) (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le)).1
    have hstart_eq : z_lift + (x_chain M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).2 • E₀ +
        (x_chain M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1 • Y₀ =
        z_lift + R.branch (blkIn M k) ⟨0, Nat.zero_lt_succ n⟩ := by
      rw [hfr, (hblk k).1]; dsimp only [blkIn]; abel
    rw [hstart_eq]
    exact scheduleLiftIter_proj A d P.i₀ r.val _
  have hw_end_on_S : ∀ M : ℕ, 1 ≤ M → ∃ s_M ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
      ((scheduleMap A d)^[M * n] (P.i₀, radianLiftProj (w_lift M))) =
        (P.i₀, radianLiftProj (borelProjGamma A d P.m z s_M)) := by
    intro M hM
    obtain ⟨hbox, _, hright, _, _⟩ := hx_spec M hM
    have hM_bd := hbox ⟨M, Nat.lt_succ_self M⟩
    obtain ⟨s_M, hs_M, hS_eq⟩ := R.hψ_onS (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 (hM_bd.1.trans hrhalf_le)
    refine ⟨s_M, hs_M, ?_⟩
    rw [hw_block_start M hM M le_rfl, hright, hS_eq]
  have hw_not_N : ∀ M : ℕ, 1 ≤ M → (P.i₀, radianLiftProj (w_lift M)) ∉ N := by
    intro M hM
    obtain ⟨t₀, ht₀, hU_eq⟩ := hw_on_U M hM
    obtain ⟨s_M, hs_M, hS_eq⟩ := hw_end_on_S M hM
    have hmn_pos : 0 < M * n := Nat.mul_pos (by omega) hn_pos
    rw [hU_eq] at hS_eq ⊢
    exact R.hret_good (M * n) hmn_pos t₀ ht₀ s_M hs_M hS_eq
  -- Shadowing constants
  set β_mid : ℝ := Real.log 4 / (n : ℝ)
  have hβmid_pos : 0 < β_mid := div_pos (Real.log_pos (by norm_num)) (Nat.cast_pos.mpr hn_pos)
  set β_sh : ℝ := min (min R.β_fut R.β_past) β_mid
  have hβsh_pos : 0 < β_sh := lt_min (lt_min R.hβf R.hβp) hβmid_pos
  set C_sh : ℝ := max (max R.C_fut R.C_past) (8 * R.C_out * r_half + 1)
  have hCsh_pos : 0 < C_sh := lt_of_lt_of_le (by have := R.hC_out; positivity) (le_max_right _ _)
  have hper_map : (scheduleMap A d)^[n] (P.i₀, radianLiftProj p_lift) = (P.i₀, radianLiftProj p_lift) := by
    rw [scheduleLiftIter_proj A d P.i₀ n p_lift, hp_per]
    refine Prod.ext (Fin.ext ?_) ?_
    · obtain ⟨q, hq⟩ := R.hn_per; have hq' : n = d.period * q := hq
      dsimp only; rw [hq', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt P.i₀.isLt]
    · ext
      · dsimp only [radianLiftProj, Prod.fst_add]
        rw [QuotientAddGroup.eq]; refine ⟨-k_q, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
      · dsimp only [radianLiftProj, Prod.snd_add]
        rw [QuotientAddGroup.eq]; refine ⟨-k_p, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
  have hshad_mid : ∀ M : ℕ, 1 ≤ M → ∀ j : ℕ, j ≤ M * n →
      dist ((scheduleMap A d)^[j] (P.i₀, radianLiftProj (w_lift M))).2
        ((scheduleMap A d)^[j] (P.i₀, radianLiftProj p_lift)).2 ≤
        C_sh * Real.exp (-β_sh * (min j (M * n - j) : ℝ)) := by
    intro M hM j hj
    by_cases hj_end : j = M * n
    · subst hj_end
      have hmin0' : min ((M : ℝ) * (n : ℝ)) ((M : ℝ) * (n : ℝ) - (M : ℝ) * (n : ℝ)) = 0 := by
        rw [sub_self, min_eq_right (by positivity)]
      rw [Nat.cast_mul, hmin0', mul_zero, Real.exp_zero, mul_one]
      let kf : Fin M := ⟨M - 1, by omega⟩
      have hkj : kf.val * n + n = M * n := by
        dsimp only [kf]; rw [← Nat.add_one_mul, Nat.sub_add_cancel hM]
      have hwj := hw_block_lift M hM kf ⟨n, Nat.lt_succ_self n⟩
      rw [hkj] at hwj
      have hpj : ((scheduleMap A d)^[M * n] (P.i₀, radianLiftProj p_lift)).2 =
          radianLiftProj (scheduleLiftIter A d P.i₀.val n p_lift) := by
        have hMn_map : (scheduleMap A d)^[M * n] (P.i₀, radianLiftProj p_lift) = (P.i₀, radianLiftProj p_lift) := by
          rw [mul_comm, Function.iterate_mul]; exact Function.IsFixedPt.iterate hper_map M
        rw [hMn_map, ← hper_map, scheduleLiftIter_proj A d P.i₀ n p_lift]
      rw [congrArg Prod.snd hwj, hpj]
      obtain ⟨hbox, _, _, _, hdec⟩ := hx_spec M hM
      have h0 := hbox ⟨kf.val, Nat.lt_succ_of_lt kf.isLt⟩
      have h1 := hbox ⟨kf.val + 1, Nat.succ_lt_succ kf.isLt⟩
      have horb_w := R.hbranch_orb (blkIn M kf) (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le) ⟨n, Nat.lt_succ_self n⟩
      have horb_p := R.hbranch_orb p_star (hps1.trans hrhalf_le) (hps2.trans hrhalf_le) ⟨n, Nat.lt_succ_self n⟩
      rw [horb_w, show scheduleLiftIter A d P.i₀.val n p_lift =
        scheduleLiftIter A d P.i₀.val n z_lift + R.branch p_star ⟨n, Nat.lt_succ_self n⟩ from horb_p]
      have hdiff_eq : (scheduleLiftIter A d P.i₀.val n z_lift + R.branch (blkIn M kf) ⟨n, Nat.lt_succ_self n⟩) -
          (scheduleLiftIter A d P.i₀.val n z_lift + R.branch p_star ⟨n, Nat.lt_succ_self n⟩) =
          (R.branch (blkIn M kf) - R.branch p_star) ⟨n, Nat.lt_succ_self n⟩ := by
        simp only [Pi.sub_apply]; abel
      have hwn := R.hbranch_lip (blkIn M kf) p_star (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le)
        (hps1.trans hrhalf_le) (hps2.trans hrhalf_le)
      have hpt : norm2 ((R.branch (blkIn M kf) - R.branch p_star) ⟨n, Nat.lt_succ_self n⟩) ≤
          wNorm n ((R.χ₀ - R.χ₀ / 80) / 3) (R.branch (blkIn M kf) - R.branch p_star) := by
        have h1' := le_wNorm n ((R.χ₀ - R.χ₀ / 80) / 3) (R.branch (blkIn M kf) - R.branch p_star) ⟨n, Nat.lt_succ_self n⟩
        have he : edgeDist n n = 0 := by unfold edgeDist; simp
        simpa only [he, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using h1'
      have hpow1 : (1 / 4 : ℝ) ^ (min kf.val (M - 1 - kf.val)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc dist _ _ ≤ norm2 ((scheduleLiftIter A d P.i₀.val n z_lift + R.branch (blkIn M kf) ⟨n, Nat.lt_succ_self n⟩) -
              (scheduleLiftIter A d P.i₀.val n z_lift + R.branch p_star ⟨n, Nat.lt_succ_self n⟩)) :=
            dist_radianLiftProj_le_norm2 _ _
        _ = norm2 ((R.branch (blkIn M kf) - R.branch p_star) ⟨n, Nat.lt_succ_self n⟩) := by rw [hdiff_eq]
        _ ≤ R.C_out * max |(blkIn M kf).1 - p_star.1| |(blkIn M kf).2 - p_star.2| := hpt.trans hwn
        _ ≤ R.C_out * (2 * r_half * 1) := mul_le_mul_of_nonneg_left
            ((hdec kf).trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))) R.hC_out.le
        _ ≤ C_sh := (by nlinarith only [R.hC_out, hrhalf_pos] : R.C_out * (2 * r_half * 1) ≤ 8 * R.C_out * r_half + 1).trans
            (le_max_right _ _)
    · have hj_lt : j < M * n := lt_of_le_of_ne hj hj_end
      let k : ℕ := j / n; let r : ℕ := j % n
      have hk_lt : k < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr_lt : r < n := Nat.mod_lt j hn_pos
      have hj_eq : k * n + r = j := by rw [mul_comm]; exact Nat.div_add_mod j n
      let kf : Fin M := ⟨k, hk_lt⟩; let rf : Fin (n + 1) := ⟨r, Nat.lt_succ_of_lt hr_lt⟩
      have hwj := hw_block_lift M hM kf rf
      rw [show kf.val * n + rf.val = j from hj_eq] at hwj
      have hpj : ((scheduleMap A d)^[j] (P.i₀, radianLiftProj p_lift)).2 =
          radianLiftProj (scheduleLiftIter A d P.i₀.val r p_lift) := by
        rw [← hj_eq, add_comm, Function.iterate_add_apply, mul_comm k n, Function.iterate_mul,
          Function.IsFixedPt.iterate hper_map k, scheduleLiftIter_proj A d P.i₀ r p_lift]
      rw [congrArg Prod.snd hwj, hpj]
      obtain ⟨hbox, _, _, _, hdec⟩ := hx_spec M hM
      have h0 := hbox ⟨kf.val, Nat.lt_succ_of_lt kf.isLt⟩
      have h1 := hbox ⟨kf.val + 1, Nat.succ_lt_succ kf.isLt⟩
      have horb_w := R.hbranch_orb (blkIn M kf) (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le) rf
      have horb_p := R.hbranch_orb p_star (hps1.trans hrhalf_le) (hps2.trans hrhalf_le) rf
      rw [horb_w, show scheduleLiftIter A d P.i₀.val r p_lift =
        scheduleLiftIter A d P.i₀.val r z_lift + R.branch p_star rf from horb_p]
      have hdiff_eq : (scheduleLiftIter A d P.i₀.val r z_lift + R.branch (blkIn M kf) rf) -
          (scheduleLiftIter A d P.i₀.val r z_lift + R.branch p_star rf) =
          (R.branch (blkIn M kf) - R.branch p_star) rf := by simp only [Pi.sub_apply]; abel
      have hwn := R.hbranch_lip (blkIn M kf) p_star (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le)
        (hps1.trans hrhalf_le) (hps2.trans hrhalf_le)
      have hpt : norm2 ((R.branch (blkIn M kf) - R.branch p_star) rf) ≤
          wNorm n ((R.χ₀ - R.χ₀ / 80) / 3) (R.branch (blkIn M kf) - R.branch p_star) := by
        have h1' := le_wNorm n ((R.χ₀ - R.χ₀ / 80) / 3) (R.branch (blkIn M kf) - R.branch p_star) rf
        have hexp1 : 1 ≤ Real.exp (((R.χ₀ - R.χ₀ / 80) / 3) * (edgeDist n r : ℝ)) :=
          Real.one_le_exp (mul_nonneg (by linarith only [R.hχ₀]) (Nat.cast_nonneg _))
        exact (le_mul_of_one_le_left (norm2_nonneg' _) hexp1).trans h1'
      have hmin_nn : 0 ≤ min (j : ℝ) ((M : ℝ) * (n : ℝ) - (j : ℝ)) := by
        refine le_min (Nat.cast_nonneg _) ?_
        have hj' : (j : ℝ) ≤ (M : ℝ) * (n : ℝ) := by exact_mod_cast hj
        linarith only [hj']
      have hmin_le : min (j : ℝ) ((M : ℝ) * (n : ℝ) - (j : ℝ)) ≤ ((min k (M - 1 - k) + 1 : ℕ) : ℝ) * (n : ℝ) := by
        have hnat : min j (M * n - j) ≤ (min k (M - 1 - k) + 1) * n := by
          rw [min_le_iff]
          by_cases hkm : k ≤ M - 1 - k
          · left; rw [min_eq_left hkm, Nat.succ_mul]; omega
          · right; rw [min_eq_right (by omega), show M - 1 - k + 1 = M - k by omega]
            have hle : (M - k) * n = M * n - k * n := Nat.sub_mul M k n
            omega
        have hcast : ((min j (M * n - j) : ℕ) : ℝ) ≤ ((min k (M - 1 - k) + 1 : ℕ) : ℝ) * (n : ℝ) := by
          exact_mod_cast hnat
        have hmin_eq : ((min j (M * n - j) : ℕ) : ℝ) = min (j : ℝ) ((M : ℝ) * (n : ℝ) - (j : ℝ)) := by
          rw [Nat.cast_min, Nat.cast_sub hj, Nat.cast_mul]
        rwa [hmin_eq] at hcast
      have hpow_exp : (1 / 4 : ℝ) ^ (min k (M - 1 - k)) ≤
          4 * Real.exp (-β_sh * min (j : ℝ) ((M : ℝ) * (n : ℝ) - (j : ℝ))) := by
        have h4 : (1 / 4 : ℝ) ^ (min k (M - 1 - k)) =
            4 * Real.exp (-(Real.log 4) * ((min k (M - 1 - k) + 1 : ℕ) : ℝ)) := by
          calc (1 / 4 : ℝ) ^ (min k (M - 1 - k))
              = (Real.exp (-Real.log 4)) ^ (min k (M - 1 - k)) := by
                rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
            _ = Real.exp ((min k (M - 1 - k) : ℕ) * (-Real.log 4)) := (Real.exp_natCast_mul _ _).symm
            _ = Real.exp (Real.log 4 + -(Real.log 4) * ((min k (M - 1 - k) + 1 : ℕ) : ℝ)) := by
                congr 1; push_cast; ring
            _ = 4 * Real.exp (-(Real.log 4) * ((min k (M - 1 - k) + 1 : ℕ) : ℝ)) := by
                rw [Real.exp_add, Real.exp_log (by norm_num)]
        rw [h4]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hβle : β_sh ≤ β_mid := min_le_right _ _
        have h1' : β_sh * min (j : ℝ) ((M : ℝ) * (n : ℝ) - (j : ℝ)) ≤
            β_mid * min (j : ℝ) ((M : ℝ) * (n : ℝ) - (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hβle hmin_nn
        have h2' : β_mid * min (j : ℝ) ((M : ℝ) * (n : ℝ) - (j : ℝ)) ≤
            Real.log 4 * ((min k (M - 1 - k) + 1 : ℕ) : ℝ) := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc β_mid * min (j : ℝ) ((M : ℝ) * (n : ℝ) - (j : ℝ))
              ≤ β_mid * (((min k (M - 1 - k) + 1 : ℕ) : ℝ) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hmin_le hβmid_pos.le
            _ = Real.log 4 * ((min k (M - 1 - k) + 1 : ℕ) : ℝ) := by dsimp only [β_mid]; field_simp [hn_ne]
        linarith only [h1', h2']
      calc dist _ _ ≤ norm2 ((scheduleLiftIter A d P.i₀.val r z_lift + R.branch (blkIn M kf) rf) -
              (scheduleLiftIter A d P.i₀.val r z_lift + R.branch p_star rf)) :=
            dist_radianLiftProj_le_norm2 _ _
        _ = norm2 ((R.branch (blkIn M kf) - R.branch p_star) rf) := by rw [hdiff_eq]
        _ ≤ R.C_out * max |(blkIn M kf).1 - p_star.1| |(blkIn M kf).2 - p_star.2| := hpt.trans hwn
        _ ≤ R.C_out * (2 * r_half * (1 / 4 : ℝ) ^ (min k (M - 1 - k))) :=
            mul_le_mul_of_nonneg_left (hdec kf) R.hC_out.le
        _ ≤ R.C_out * (2 * r_half * (4 * Real.exp (-β_sh * (min j (M * n - j) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_exp (by positivity)) R.hC_out.le
        _ = (8 * R.C_out * r_half) * Real.exp (-β_sh * (min j (M * n - j) : ℝ)) := by ring
        _ ≤ C_sh * Real.exp (-β_sh * (min j (M * n - j) : ℝ)) :=
            mul_le_mul_of_nonneg_right
              ((by linarith only [] : 8 * R.C_out * r_half ≤ 8 * R.C_out * r_half + 1).trans (le_max_right _ _))
              (Real.exp_nonneg _)
  -- Future and past tail shadowing
  set C_inv : ℝ := (norm2 P.v₀ + norm2 P.w₀ + 1) / |det2 P.v₀ P.w₀|
  have hCinv_pos : 0 < C_inv :=
    div_pos (by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]) (abs_pos.mpr P.hdet)
  have hcs_det : |det2 P.v₀ P.w₀| ≤ norm2 P.v₀ * norm2 P.w₀ := by
    have hsq : (det2 P.v₀ P.w₀) ^ 2 ≤ normSq2 P.v₀ * normSq2 P.w₀ := by
      unfold det2 normSq2; nlinarith [sq_nonneg (P.v₀.1 * P.w₀.1 + P.v₀.2 * P.w₀.2)]
    rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul (by unfold normSq2; positivity)]
    exact Real.sqrt_le_sqrt hsq
  have hv0_lo : C_inv⁻¹ ≤ norm2 P.v₀ := by
    have hden_pos : 0 < norm2 P.v₀ + norm2 P.w₀ + 1 := by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]
    have hmul : |det2 P.v₀ P.w₀| ≤ norm2 P.v₀ * (norm2 P.v₀ + norm2 P.w₀ + 1) :=
      hcs_det.trans (mul_le_mul_of_nonneg_left (by linarith [norm2_nonneg' P.v₀]) (norm2_nonneg' _))
    dsimp only [C_inv]; rw [inv_div, div_le_iff₀ hden_pos]; linarith only [hmul]
  have hw0_lo : C_inv⁻¹ ≤ norm2 P.w₀ := by
    have hden_pos : 0 < norm2 P.v₀ + norm2 P.w₀ + 1 := by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]
    have hmul : |det2 P.v₀ P.w₀| ≤ norm2 P.w₀ * (norm2 P.v₀ + norm2 P.w₀ + 1) := by
      calc |det2 P.v₀ P.w₀| ≤ norm2 P.v₀ * norm2 P.w₀ := hcs_det
        _ = norm2 P.w₀ * norm2 P.v₀ := mul_comm _ _
        _ ≤ norm2 P.w₀ * (norm2 P.v₀ + norm2 P.w₀ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [norm2_nonneg' P.w₀]) (norm2_nonneg' _)
    dsimp only [C_inv]; rw [inv_div, div_le_iff₀ hden_pos]; linarith only [hmul]
  have hinv_le : 1 / (32 * (C_inv + 1)) ≤ C_inv⁻¹ / 2 := by
    rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    have : C_inv⁻¹ / 2 * (32 * (C_inv + 1)) = 16 + 16 * C_inv⁻¹ := by field_simp [hCinv_pos.ne']; ring
    rw [this]; have : 0 < C_inv⁻¹ := inv_pos.mpr hCinv_pos; linarith only [this]
  have hshad_fut : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ,
      dist ((scheduleMap A d)^[M * n + k] (P.i₀, radianLiftProj (w_lift M))).2
        ((scheduleMap A d)^[k] z).2 ≤ C_sh * Real.exp (-β_sh * (k : ℝ)) := by
    intro M hM k
    obtain ⟨hbox, _, hright, _, _⟩ := hx_spec M hM
    have hM_bd := hbox ⟨M, Nat.lt_succ_self M⟩
    obtain ⟨s_M, hs_M, hS_eq⟩ := R.hψ_onS (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 (hM_bd.1.trans hrhalf_le)
    have hsM_δ₀ : s_M ∈ Icc (-P.δ₀) P.δ₀ :=
      ⟨by linarith [hs_M.1, returnSubRadius_le P], by linarith [hs_M.2, returnSubRadius_le P]⟩
    have hsM_le : |s_M| ≤ R.δ_f0 := by
      have hc1 := P.hS_c1 z R.hz_P 0 ⟨by linarith [P.hδ₀_pos], P.hδ₀_pos.le⟩ s_M hsM_δ₀
      rw [P.hS0 z R.hz_P, sub_zero] at hc1
      have hdisp_le : norm2 (borelProjGamma A d P.m z s_M - z_lift) ≤ 2 * r_half := by
        have heq : borelProjGamma A d P.m z s_M - z_lift =
            R.ψ (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 • E₀ + (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 • Y₀ := by
          rw [hS_eq]; dsimp only [z_lift]; abel
        rw [heq]; refine (norm2_add_le' _ _).trans ?_
        rw [norm2_smul', norm2_smul', R.hTup0.1, R.hTup0.2.1, mul_one, mul_one, ← hright]
        linarith only [hM_bd.1, hM_bd.2]
      have htri : |s_M| * norm2 P.v₀ ≤ norm2 (borelProjGamma A d P.m z s_M - z_lift) +
          norm2 ((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀) := by
        have hsp : s_M • P.v₀ = (borelProjGamma A d P.m z s_M - z_lift) +
            -((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀) := by abel
        have hneg : norm2 (-((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀)) =
            norm2 ((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀) := by
          have h := norm2_smul' (-1 : ℝ) ((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀)
          rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h
        calc |s_M| * norm2 P.v₀ = norm2 (s_M • P.v₀) := (norm2_smul' _ _).symm
          _ = norm2 ((borelProjGamma A d P.m z s_M - z_lift) +
                -((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀)) := congrArg norm2 hsp
          _ ≤ _ := (norm2_add_le' _ _).trans_eq (by rw [hneg])
      have hhalf : (C_inv⁻¹ / 2) * |s_M| ≤ 2 * r_half := by
        have h1' : |s_M| * C_inv⁻¹ ≤ |s_M| * norm2 P.v₀ := mul_le_mul_of_nonneg_left hv0_lo (abs_nonneg _)
        have h2' : (1 / (32 * (C_inv + 1))) * |s_M| ≤ (C_inv⁻¹ / 2) * |s_M| :=
          mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
        linarith only [htri, hdisp_le, hc1, h1', h2']
      have hsM_4 : |s_M| ≤ 4 * C_inv * r_half := by
        have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * C_inv by positivity)
        have hl : 2 * C_inv * (C_inv⁻¹ / 2 * |s_M|) = |s_M| := by field_simp [hCinv_pos.ne']
        have hr' : 2 * C_inv * (2 * r_half) = 4 * C_inv * r_half := by ring
        rwa [hl, hr'] at hmul
      calc |s_M| ≤ 4 * C_inv * r_half := hsM_4
        _ ≤ 4 * (C_inv + 1) * (R.r_eff / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hCinv_pos]) hrhalf_pos.le
        _ ≤ 4 * (C_inv + 1) * ((min R.δ_f0 R.δ_p0 / (8 * (C_inv + 1))) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right R.hreff_tail zero_le_two) (by positivity)
        _ = min R.δ_f0 R.δ_p0 / 4 := by field_simp [show C_inv + 1 ≠ 0 by linarith only [hCinv_pos]]; ring
        _ ≤ R.δ_f0 := (by linarith only [lt_min R.hδf0 R.hδp0] : min R.δ_f0 R.δ_p0 / 4 ≤ min R.δ_f0 R.δ_p0).trans
            (min_le_left _ _)
    rw [add_comm, Function.iterate_add_apply, hw_block_start M hM M le_rfl, hright]
    rw [show z_lift + R.ψ (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 • E₀ +
        (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 • Y₀ = borelProjGamma A d P.m z s_M from hS_eq.symm]
    have hiter_w : ((scheduleMap A d)^[k] (P.i₀, radianLiftProj (borelProjGamma A d P.m z s_M))).2 =
        radianLiftProj (scheduleLiftIter A d z.1.val k (borelProjGamma A d P.m z s_M)) := by
      rw [← hz_sh]; exact congrArg Prod.snd (scheduleLiftIter_proj A d z.1 k _)
    have hiter_z : ((scheduleMap A d)^[k] z).2 =
        radianLiftProj (scheduleLiftIter A d z.1.val k (torusCanonLift z.2)) := by
      have hp := scheduleLiftIter_proj A d z.1 k (torusCanonLift z.2)
      rw [show (z.1, radianLiftProj (torusCanonLift z.2)) = z from
        Prod.ext rfl (radianLiftProj_torusCanonLift z.2)] at hp
      exact congrArg Prod.snd hp
    rw [hiter_w, hiter_z]
    calc dist _ _ ≤ norm2 (scheduleLiftIter A d z.1.val k (borelProjGamma A d P.m z s_M) -
            scheduleLiftIter A d z.1.val k (torusCanonLift z.2)) := dist_radianLiftProj_le_norm2 _ _
      _ ≤ R.C_fut * Real.exp (-R.β_fut * (k : ℝ)) := R.hfut_dec s_M (abs_le.mp hsM_le) k
      _ ≤ C_sh * Real.exp (-β_sh * (k : ℝ)) := by
          refine mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
            (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hCsh_pos.le
          have hβle : β_sh ≤ R.β_fut := (min_le_left _ _).trans (min_le_left _ _)
          nlinarith only [hβle, Nat.cast_nonneg (α := ℝ) k]
  have hshad_past : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ,
      dist ((scheduleInvMap A d)^[k] (P.i₀, radianLiftProj (w_lift M))).2
        ((scheduleInvMap A d)^[k] z).2 ≤ C_sh * Real.exp (-β_sh * (k : ℝ)) := by
    intro M hM k
    obtain ⟨hbox, hleft, _, hblk, _⟩ := hx_spec M hM
    have h0 := hbox ⟨0, Nat.zero_lt_succ M⟩; have h1 := hbox ⟨1, Nat.succ_lt_succ hM⟩
    obtain ⟨t₀, ht₀, hU_eq⟩ := R.hφ_onU (x_chain M ⟨0, Nat.zero_lt_succ M⟩).2 (h0.2.trans hrhalf_le)
    have hw_eq_U : w_lift M = borelProjUnstable A d P.m' z t₀ := by
      simp only [w_lift, hM, ↓reduceDIte]
      have hfr := (hbranch_eq_frame (blkIn M ⟨0, hM⟩) (h0.1.trans hrhalf_le) (h1.2.trans hrhalf_le)).1
      rw [hU_eq, hfr, (hblk ⟨0, hM⟩).1, ← hleft]; dsimp only [blkIn, z_lift]; abel
    have ht₀_δ₀ : t₀ ∈ Icc (-P.δ₀) P.δ₀ :=
      ⟨by linarith [ht₀.1, returnSubRadius_le P], by linarith [ht₀.2, returnSubRadius_le P]⟩
    have ht₀_le : |t₀| ≤ R.δ_p0 := by
      have hc1 := P.hU_c1 z R.hz_P 0 ⟨by linarith [P.hδ₀_pos], P.hδ₀_pos.le⟩ t₀ ht₀_δ₀
      rw [P.hU0 z R.hz_P, sub_zero] at hc1
      have hdisp_le : norm2 (borelProjUnstable A d P.m' z t₀ - z_lift) ≤ 2 * r_half := by
        have heq : borelProjUnstable A d P.m' z t₀ - z_lift =
            (x_chain M ⟨0, Nat.zero_lt_succ M⟩).2 • E₀ + R.φ (x_chain M ⟨0, Nat.zero_lt_succ M⟩).2 • Y₀ := by
          rw [hU_eq]; dsimp only [z_lift]; abel
        rw [heq]; refine (norm2_add_le' _ _).trans ?_
        rw [norm2_smul', norm2_smul', R.hTup0.1, R.hTup0.2.1, mul_one, mul_one, ← hleft]
        linarith only [h0.1, h0.2]
      have htri : |t₀| * norm2 P.w₀ ≤ norm2 (borelProjUnstable A d P.m' z t₀ - z_lift) +
          norm2 ((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀) := by
        have hsp : t₀ • P.w₀ = (borelProjUnstable A d P.m' z t₀ - z_lift) +
            -((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀) := by abel
        have hneg : norm2 (-((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀)) =
            norm2 ((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀) := by
          have h := norm2_smul' (-1 : ℝ) ((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀)
          rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h
        calc |t₀| * norm2 P.w₀ = norm2 (t₀ • P.w₀) := (norm2_smul' _ _).symm
          _ = norm2 ((borelProjUnstable A d P.m' z t₀ - z_lift) +
                -((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀)) := congrArg norm2 hsp
          _ ≤ _ := (norm2_add_le' _ _).trans_eq (by rw [hneg])
      have hhalf : (C_inv⁻¹ / 2) * |t₀| ≤ 2 * r_half := by
        have h1' : |t₀| * C_inv⁻¹ ≤ |t₀| * norm2 P.w₀ := mul_le_mul_of_nonneg_left hw0_lo (abs_nonneg _)
        have h2' : (1 / (32 * (C_inv + 1))) * |t₀| ≤ (C_inv⁻¹ / 2) * |t₀| :=
          mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
        linarith only [htri, hdisp_le, hc1, h1', h2']
      have ht₀_4 : |t₀| ≤ 4 * C_inv * r_half := by
        have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * C_inv by positivity)
        have hl : 2 * C_inv * (C_inv⁻¹ / 2 * |t₀|) = |t₀| := by field_simp [hCinv_pos.ne']
        have hr' : 2 * C_inv * (2 * r_half) = 4 * C_inv * r_half := by ring
        rwa [hl, hr'] at hmul
      calc |t₀| ≤ 4 * C_inv * r_half := ht₀_4
        _ ≤ 4 * (C_inv + 1) * (R.r_eff / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hCinv_pos]) hrhalf_pos.le
        _ ≤ 4 * (C_inv + 1) * ((min R.δ_f0 R.δ_p0 / (8 * (C_inv + 1))) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right R.hreff_tail zero_le_two) (by positivity)
        _ = min R.δ_f0 R.δ_p0 / 4 := by field_simp [show C_inv + 1 ≠ 0 by linarith only [hCinv_pos]]; ring
        _ ≤ R.δ_p0 := (by linarith only [lt_min R.hδf0 R.hδp0] : min R.δ_f0 R.δ_p0 / 4 ≤ min R.δ_f0 R.δ_p0).trans
            (min_le_right _ _)
    have hdist_swap : ∀ a b : Fin d.period × RadianTorus, dist a.2 b.2 = dist (scheduleRev d a).2 (scheduleRev d b).2 := by
      intro a b; simp [scheduleRev, Prod.dist_eq, max_comm]
    rw [hdist_swap, ← scheduleMap_iterate_scheduleRev, ← scheduleMap_iterate_scheduleRev, hw_eq_U]
    have hrev_w : scheduleRev d (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t₀)) =
        ((scheduleRev d z).1, radianLiftProj (borelProjGamma A d P.m' (scheduleRev d z) t₀)) := by
      refine Prod.ext (by simp [scheduleRev, hz_sh]) ?_
      ext <;> simp [scheduleRev, borelProjUnstable, revLift, radianLiftProj]
    rw [hrev_w]
    have hiter_w : ((scheduleMap A d)^[k] ((scheduleRev d z).1,
        radianLiftProj (borelProjGamma A d P.m' (scheduleRev d z) t₀))).2 =
        radianLiftProj (scheduleLiftIter A d (scheduleRev d z).1.val k (borelProjGamma A d P.m' (scheduleRev d z) t₀)) :=
      congrArg Prod.snd (scheduleLiftIter_proj A d (scheduleRev d z).1 k _)
    have hiter_z : ((scheduleMap A d)^[k] (scheduleRev d z)).2 =
        radianLiftProj (scheduleLiftIter A d (scheduleRev d z).1.val k (torusCanonLift (scheduleRev d z).2)) := by
      have hp := scheduleLiftIter_proj A d (scheduleRev d z).1 k (torusCanonLift (scheduleRev d z).2)
      rw [show ((scheduleRev d z).1, radianLiftProj (torusCanonLift (scheduleRev d z).2)) = scheduleRev d z from
        Prod.ext rfl (radianLiftProj_torusCanonLift _)] at hp
      exact congrArg Prod.snd hp
    rw [hiter_w, hiter_z]
    calc dist _ _ ≤ norm2 (scheduleLiftIter A d (scheduleRev d z).1.val k (borelProjGamma A d P.m' (scheduleRev d z) t₀) -
            scheduleLiftIter A d (scheduleRev d z).1.val k (torusCanonLift (scheduleRev d z).2)) :=
          dist_radianLiftProj_le_norm2 _ _
      _ ≤ R.C_past * Real.exp (-R.β_past * (k : ℝ)) := R.hpast_dec t₀ (abs_le.mp ht₀_le) k
      _ ≤ C_sh * Real.exp (-β_sh * (k : ℝ)) := by
          refine mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
            (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hCsh_pos.le
          have hβle : β_sh ≤ R.β_past := (min_le_left _ _).trans (min_le_right _ _)
          nlinarith only [hβle, Nat.cast_nonneg (α := ℝ) k]
  refine ⟨{
    P := P, χ₀ := R.χ₀, C := R.C, hχ₀ := R.hχ₀, hC := R.hC,
    z := z, hz_X := R.hz_X, hz_P := R.hz_P,
    E₀ := E₀, Y₀ := Y₀, E_n := R.E_n, Y_n := R.Y_n,
    n := n, hn_pos := R.hn_pos, hn_per := R.hn_per,
    hE_col := R.hE_col, hY_col := R.hY_col,
    hTup0 := R.hTup0, hTupn := R.hTupn,
    k_q := k_q, k_p := k_p, r_eff := R.r_eff, hr_eff := R.hr_eff,
    branch := R.branch, hbranch_orb := R.hbranch_orb,
    hbranch_coords := R.hbranch_coords, hQ_lip := R.hQ_lip,
    p_star := p_star, hp_star_box := ⟨hps1, hps2⟩,
    p_lift := p_lift, hp_lift_def := rfl, hp_per := hp_per,
    C_sh := C_sh, β_sh := β_sh, hC_sh := hCsh_pos, hβ_sh := hβsh_pos,
    w_lift := w_lift, x_chain := x_chain,
    hx_chain_box := fun M hM => (hx_spec M hM).1,
    hw_not_N := hw_not_N, hw_on_U := hw_on_U, hw_end_on_S := hw_end_on_S,
    hw_block_lift := hw_block_lift,
    hshad_past := hshad_past, hshad_mid := hshad_mid, hshad_fut := hshad_fut }, ?_⟩
  refine ⟨⟨R.δ_f0, R.hδf0, R.hδf0_le1, R.hbf_small, fun M hM => ?_⟩,
          ⟨R.δ_p0, R.hδp0, R.hδp0_le1, R.hbp_small, fun M hM => ?_⟩⟩
  · obtain ⟨hbox, _, hright, _, _⟩ := hx_spec M hM
    have hM_bd := hbox ⟨M, Nat.lt_succ_self M⟩
    obtain ⟨s_M, hs_M, hS_eq⟩ := R.hψ_onS (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 (hM_bd.1.trans hrhalf_le)
    have hsM_δ₀ : s_M ∈ Icc (-P.δ₀) P.δ₀ :=
      ⟨by linarith [hs_M.1, returnSubRadius_le P], by linarith [hs_M.2, returnSubRadius_le P]⟩
    have hc1 := P.hS_c1 z R.hz_P 0 ⟨by linarith [P.hδ₀_pos], P.hδ₀_pos.le⟩ s_M hsM_δ₀
    rw [P.hS0 z R.hz_P, sub_zero] at hc1
    have hdisp_le : norm2 (borelProjGamma A d P.m z s_M - z_lift) ≤ 2 * r_half := by
      have heq : borelProjGamma A d P.m z s_M - z_lift =
          R.ψ (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 • E₀ + (x_chain M ⟨M, Nat.lt_succ_self M⟩).1 • Y₀ := by
        rw [hS_eq]; dsimp only [z_lift]; abel
      rw [heq]; refine (norm2_add_le' _ _).trans ?_
      rw [norm2_smul', norm2_smul', R.hTup0.1, R.hTup0.2.1, mul_one, mul_one, ← hright]
      linarith only [hM_bd.1, hM_bd.2]
    have htri : |s_M| * norm2 P.v₀ ≤ norm2 (borelProjGamma A d P.m z s_M - z_lift) +
        norm2 ((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀) := by
      have hsp : s_M • P.v₀ = (borelProjGamma A d P.m z s_M - z_lift) +
          -((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀) := by abel
      have hneg : norm2 (-((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀)) =
          norm2 ((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀) := by
        have h := norm2_smul' (-1 : ℝ) ((borelProjGamma A d P.m z s_M - z_lift) - s_M • P.v₀)
        simpa using h
      conv_lhs => rw [← norm2_smul', hsp]
      exact (norm2_add_le' _ _).trans_eq (by rw [hneg])
    have hhalf : (C_inv⁻¹ / 2) * |s_M| ≤ 2 * r_half := by
      have h1 : C_inv⁻¹ * |s_M| ≤ |s_M| * norm2 P.v₀ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hv0_lo (abs_nonneg _)
      have h2 : (1 / (32 * (C_inv + 1))) * |s_M| ≤ (C_inv⁻¹ / 2) * |s_M| :=
        mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
      linarith only [h1, htri, hdisp_le, hc1, h2]
    have hsM_4 : |s_M| ≤ 4 * C_inv * r_half := by
      have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * C_inv by positivity)
      have hl : 2 * C_inv * (C_inv⁻¹ / 2 * |s_M|) = |s_M| := by field_simp [hCinv_pos.ne']
      have hr' : 2 * C_inv * (2 * r_half) = 4 * C_inv * r_half := by ring
      rwa [hl, hr'] at hmul
    have hsM_le : |s_M| ≤ R.δ_f0 := by
      calc |s_M| ≤ 4 * C_inv * r_half := hsM_4
        _ ≤ 4 * (C_inv + 1) * (R.r_eff / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hCinv_pos]) hrhalf_pos.le
        _ ≤ 4 * (C_inv + 1) * ((min R.δ_f0 R.δ_p0 / (8 * (C_inv + 1))) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right R.hreff_tail zero_le_two) (by positivity)
        _ = min R.δ_f0 R.δ_p0 / 4 := by field_simp [show C_inv + 1 ≠ 0 by linarith only [hCinv_pos]]; ring
        _ ≤ R.δ_f0 := (by linarith only [lt_min R.hδf0 R.hδp0] : min R.δ_f0 R.δ_p0 / 4 ≤ min R.δ_f0 R.δ_p0).trans
            (min_le_left _ _)
    refine ⟨s_M, abs_le.mp hsM_le, hs_M, ?_⟩
    rw [hw_block_start M hM M le_rfl, hright, hS_eq]
  · obtain ⟨hbox, hleft, _, hblk, _⟩ := hx_spec M hM
    have h0_bd := hbox ⟨0, Nat.zero_lt_succ M⟩
    obtain ⟨t₀, ht₀, hU_eq⟩ := R.hφ_onU (x_chain M ⟨0, Nat.zero_lt_succ M⟩).2 (h0_bd.2.trans hrhalf_le)
    have ht₀_δ₀ : t₀ ∈ Icc (-P.δ₀) P.δ₀ :=
      ⟨by linarith [ht₀.1, returnSubRadius_le P], by linarith [ht₀.2, returnSubRadius_le P]⟩
    have hc1 := P.hU_c1 z R.hz_P 0 ⟨by linarith [P.hδ₀_pos], P.hδ₀_pos.le⟩ t₀ ht₀_δ₀
    rw [P.hU0 z R.hz_P, sub_zero] at hc1
    have hdisp_le : norm2 (borelProjUnstable A d P.m' z t₀ - z_lift) ≤ 2 * r_half := by
      have heq : borelProjUnstable A d P.m' z t₀ - z_lift =
          (x_chain M ⟨0, Nat.zero_lt_succ M⟩).2 • E₀ + R.φ (x_chain M ⟨0, Nat.zero_lt_succ M⟩).2 • Y₀ := by
        rw [hU_eq]; dsimp only [z_lift]; abel
      rw [heq]; refine (norm2_add_le' _ _).trans ?_
      rw [norm2_smul', norm2_smul', R.hTup0.1, R.hTup0.2.1, mul_one, mul_one, ← hleft]
      linarith only [h0_bd.1, h0_bd.2]
    have htri : |t₀| * norm2 P.w₀ ≤ norm2 (borelProjUnstable A d P.m' z t₀ - z_lift) +
        norm2 ((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀) := by
      have hsp : t₀ • P.w₀ = (borelProjUnstable A d P.m' z t₀ - z_lift) +
          -((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀) := by abel
      have hneg : norm2 (-((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀)) =
          norm2 ((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀) := by
        have h := norm2_smul' (-1 : ℝ) ((borelProjUnstable A d P.m' z t₀ - z_lift) - t₀ • P.w₀)
        simpa using h
      conv_lhs => rw [← norm2_smul', hsp]
      exact (norm2_add_le' _ _).trans_eq (by rw [hneg])
    have hhalf : (C_inv⁻¹ / 2) * |t₀| ≤ 2 * r_half := by
      have h1 : C_inv⁻¹ * |t₀| ≤ |t₀| * norm2 P.w₀ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hw0_lo (abs_nonneg _)
      have h2 : (1 / (32 * (C_inv + 1))) * |t₀| ≤ (C_inv⁻¹ / 2) * |t₀| :=
        mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
      linarith only [h1, htri, hdisp_le, hc1, h2]
    have ht₀_4 : |t₀| ≤ 4 * C_inv * r_half := by
      have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * C_inv by positivity)
      have hl : 2 * C_inv * (C_inv⁻¹ / 2 * |t₀|) = |t₀| := by field_simp [hCinv_pos.ne']
      have hr' : 2 * C_inv * (2 * r_half) = 4 * C_inv * r_half := by ring
      rwa [hl, hr'] at hmul
    have ht₀_le : |t₀| ≤ R.δ_p0 := by
      calc |t₀| ≤ 4 * C_inv * r_half := ht₀_4
        _ ≤ 4 * (C_inv + 1) * (R.r_eff / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hCinv_pos]) hrhalf_pos.le
        _ ≤ 4 * (C_inv + 1) * ((min R.δ_f0 R.δ_p0 / (8 * (C_inv + 1))) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right R.hreff_tail zero_le_two) (by positivity)
        _ = min R.δ_f0 R.δ_p0 / 4 := by field_simp [show C_inv + 1 ≠ 0 by linarith only [hCinv_pos]]; ring
        _ ≤ R.δ_p0 := (by linarith only [lt_min R.hδf0 R.hδp0] : min R.δ_f0 R.δ_p0 / 4 ≤ min R.δ_f0 R.δ_p0).trans
            (min_le_right _ _)
    refine ⟨t₀, abs_le.mp ht₀_le, ht₀, ?_⟩
    have h1_bd := hbox ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)⟩
    have hfr := (hbranch_eq_frame (blkIn M ⟨0, hM⟩) (h0_bd.1.trans hrhalf_le) (h1_bd.2.trans hrhalf_le)).1
    dsimp only [w_lift]; simp only [hM, ↓reduceDIte]
    rw [hfr, (hblk ⟨0, hM⟩).1, show (blkIn M ⟨0, hM⟩).1 = (x_chain M ⟨0, Nat.zero_lt_succ M⟩).1 from rfl, hleft, hU_eq]
    dsimp only [z_lift]; abel

theorem exists_repeated_closing_setup {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)}
    (hX_meas : MeasurableSet X) (hX_reg : X ⊆ scheduleRegSet A d)
    (hX_pos : 0 < scheduleArea d X) (hN_null : scheduleArea d N = 0) :
    Nonempty (RepeatedClosingSetup A d X N) :=
  let ⟨S, _⟩ := exists_repeated_closing_setup_with_small_arcs hA hX_meas hX_reg hX_pos hN_null
  ⟨S⟩

end SmallParameterStandardMap.Rigidity.R09
