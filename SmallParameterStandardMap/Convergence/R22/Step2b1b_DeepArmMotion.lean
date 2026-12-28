module

public import SmallParameterStandardMap.Convergence.R22.Step2b1a_SplitStopsAndSymmAdj

@[expose] public section

/-!
# R22 Step 2b1b: Unified Deep-Arm Holomorphic Motion (`R22` L53–95)

Wires `Step1a` (`transferMat_height_bound`), `Step1b` (`discrete_interval_near_one_of_two`,
`deep_block_estimates`), `Step2a2a` (`deep_motion_thresholds`), `Step2a2b`
(`deep_block_chain_boundaries`, `deep_block_chain_intermediate`), and `Step2b1a`
(`adj_height_bound_symm`, `splitGreedyDeepStops_spec`) into `deep_arm_motion`:
uniform constants `(C_tr, C_adj, M_arm_cut)` depending only on `(C_s, C_e, K_end, C_sh, lam,
m_disk_cut)` yielding piecewise holomorphic deep-arm motion `u_arm` with `R22` eq. (2)–(3) and
exact `sectionLiftStep` consistency across all deep blocks (both forward/backward and unsplit/split).
-/

namespace SmallParameterStandardMap.R22.Step2

open Set Metric Real Filter Finset
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1

/-- Output of the deep-block holomorphic motion along an arm from `J_peak` toward `o_end`
(optionally split at a running-minimum index `splitIdx`). -/
structure DeepArmMotionOutput {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (H : ℤ → ℝ) (J_peak : ℤ) (goNeg : Bool) (armLen splitIdx : ℕ)
    (v_J : ℝ × ℝ) (d_J κ C_tr C_adj M_cut : ℝ) where
  numBlocks : ℕ
  idx : Fin (numBlocks + 1) → ℕ
  idx_zero : idx 0 = 0
  idx_strictMono : StrictMono idx
  idx_le : ∀ s, idx s ≤ armLen
  u_arm : ℤ → ℂ → ℂ × ℂ
  boundary_running_min : ∀ s : Fin (numBlocks + 1), ∀ j ≤ idx s,
    H (if goNeg then J_peak - (idx s : ℤ) else J_peak + (idx s : ℤ)) ≤
      H (if goNeg then J_peak - (j : ℤ) else J_peak + (j : ℤ))
  boundary_deep : ∀ r : Fin numBlocks,
    M_cut < H (if goNeg then J_peak - (idx r.castSucc : ℤ) else J_peak + (idx r.castSucc : ℤ))
  boundary_drop : ∀ r : Fin numBlocks,
    let u_r := if goNeg then J_peak - (idx r.castSucc : ℤ) else J_peak + (idx r.castSucc : ℤ)
    let u_next := if goNeg then J_peak - (idx r.succ : ℤ) else J_peak + (idx r.succ : ℤ)
    H u_r - 2 - C_adj * Real.log (2 + H u_r) ≤ H u_next ∧ H u_next ≤ H u_r
  last_stop : idx (Fin.last numBlocks) = armLen ∨
    H (if goNeg then J_peak - (idx (Fin.last numBlocks) : ℤ) else J_peak + (idx (Fin.last numBlocks) : ℤ)) ≤ M_cut
  split_mem : M_cut < H (if goNeg then J_peak - (splitIdx : ℤ) else J_peak + (splitIdx : ℤ)) →
    ∃ s : Fin (numBlocks + 1), idx s = splitIdx
  u_arm_peak : ∀ t : ℂ, u_arm J_peak t =
    t • ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J J_peak)
  boundary_bounds : ∀ s : Fin (numBlocks + 1),
    let u_s := if goNeg then J_peak - (idx s : ℤ) else J_peak + (idx s : ℤ)
    let m_s := H u_s
    let V₀ := centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J
    let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
    u_arm u_s 0 = (0, 0) ∧
    DifferentiableOn ℂ (u_arm u_s) (ball (0 : ℂ) (Real.exp (8 * κ * m_s))) ∧
    (∀ x : ℝ, |x| < Real.exp (8 * κ * m_s) → (u_arm u_s x).1.im = 0 ∧ (u_arm u_s x).2.im = 0) ∧
    (∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_s)),
      norm2C (u_arm u_s t - t • ofReal2 (V₀ u_s)) ≤ ‖t‖ * Real.exp (-m_s - 19 * κ * m_s) ∧
      norm2C (u_arm u_s t) ≤ A_maj * (2 + m_s) ^ A_maj * Real.exp (-m_s) * ‖t‖) ∧
    (∀ t ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_s)),
      norm2C (deriv (u_arm u_s) t - ofReal2 (V₀ u_s)) ≤ Real.exp (-m_s - 15 * κ * m_s))
  block_bounds : ∀ r : Fin numBlocks,
    let u_r := if goNeg then J_peak - (idx r.castSucc : ℤ) else J_peak + (idx r.castSucc : ℤ)
    let u_next := if goNeg then J_peak - (idx r.succ : ℤ) else J_peak + (idx r.succ : ℤ)
    let m_r := H u_r
    let t₁ := min u_r u_next
    let t₂ := max u_r u_next
    let V₀ := centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J
    let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
    (∀ i ∈ Finset.Icc t₁ t₂,
      let T_ri := transferMat (F.sec k).returnDeriv orb u_r i
      u_arm i 0 = (0, 0) ∧
      DifferentiableOn ℂ (u_arm i) (ball (0 : ℂ) (Real.exp (8 * κ * m_r))) ∧
      (∀ x : ℝ, |x| < Real.exp (8 * κ * m_r) → (u_arm i x).1.im = 0 ∧ (u_arm i x).2.im = 0) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
        norm2C (u_arm i t - t • ofReal2 (V₀ i)) ≤
          eucOpNorm T_ri * (‖t‖ * Real.exp (-m_r - 19 * κ * m_r) +
            4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖t‖) ∧
        norm2C (u_arm i t) ≤ 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r) * ‖t‖) ∧
      (∀ t ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_r)),
        norm2C (deriv (u_arm i) t) ≤
          8 * Real.sqrt 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r))) ∧
    (∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
      let x₀ : ℂ := (F.phaseLift k (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k).sheet (orb i)
      ‖(u_arm i t).1‖ ^ 2 + ‖(u_arm i t).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
      let base := F.sectionLiftStep k sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k sh₀ (x₀ + (u_arm i t).1, w₀ + (u_arm i t).2)
      u_arm (i + 1) t = (shifted.1 - base.1, shifted.2 - base.2))

/-- Clean piecewise assembly of `u_arm` from boundary chain `u_bd` and block transfer maps `Φ r`. -/
private lemma piecewise_arm_motion_of_blocks
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (H : ℤ → ℝ) (J_peak : ℤ) (goNeg : Bool) {L : ℕ} (idx : Fin (L + 1) → ℕ)
    (v_J : ℝ × ℝ) {d_J κ C_tr C_adj C_sep : ℝ}
    (hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1)
    (hCtr1 : 1 ≤ C_tr) (hCadj1 : 1 ≤ C_adj) (hCsep1 : 1 ≤ C_sep) (hκ : 0 < κ)
    (hidx0 : idx 0 = 0) (hidx_mono : StrictMono idx)
    (M_max : Fin L → ℝ) (Φ : Fin L → ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : Fin L → ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hM_mot : ∀ s : Fin (L + 1),
      (deep_motion_thresholds hCtr1 hCadj1 hCsep1 hκ).choose ≤
        H (if goNeg then J_peak - (idx s : ℤ) else J_peak + (idx s : ℤ)))
    (hM_bd : ∀ r : Fin L,
      let u_r := if goNeg then J_peak - (idx r.castSucc : ℤ) else J_peak + (idx r.castSucc : ℤ)
      1 ≤ M_max r ∧ M_max r ≤ Real.exp ((1 - 35 * κ) * H u_r))
    (hbd_chain :
      let u : Fin (L + 1) → ℤ := fun s => if goNeg then J_peak - (idx s : ℤ) else J_peak + (idx s : ℤ)
      let V₀ := centralVel (F.sec k).returnDeriv orb H (u 0) v_J d_J
      let u_bd := blockChainBoundary u Φ (ofReal2 (V₀ (u 0)))
      let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
      ∀ s : Fin (L + 1),
        let m_s := H (u s)
        u_bd s 0 = (0, 0) ∧
        DifferentiableOn ℂ (u_bd s) (ball (0 : ℂ) (Real.exp (8 * κ * m_s))) ∧
        (∀ x : ℝ, |x| < Real.exp (8 * κ * m_s) → (u_bd s x).1.im = 0 ∧ (u_bd s x).2.im = 0) ∧
        (∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_s)),
          norm2C (u_bd s t - t • ofReal2 (V₀ (u s))) ≤ ‖t‖ * Real.exp (-m_s - 19 * κ * m_s) ∧
          norm2C (u_bd s t) ≤ A_maj * (2 + m_s) ^ A_maj * Real.exp (-m_s) * ‖t‖) ∧
        (∀ t ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_s)),
          norm2C (deriv (u_bd s) t - ofReal2 (V₀ (u s))) ≤ Real.exp (-m_s - 15 * κ * m_s)))
    (hΦ_all : ∀ r : Fin L,
      let u_r := if goNeg then J_peak - (idx r.castSucc : ℤ) else J_peak + (idx r.castSucc : ℤ)
      let u_next := if goNeg then J_peak - (idx r.succ : ℤ) else J_peak + (idx r.succ : ℤ)
      let t₁ := min u_r u_next
      let t₂ := max u_r u_next
      let rad := Real.exp (-(H u_r ^ (9 / 10 : ℝ))) / M_max r
      let U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
      (∀ ζ ∈ U_disk, Φ r u_r ζ = ζ) ∧
      (∀ i ∈ Finset.Icc t₁ t₂,
        Φ r i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ r i) U_disk ∧
        (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ U_disk → (Φ r i (x, y)).1.im = 0 ∧ (Φ r i (x, y)).2.im = 0) ∧
        (∀ ζ ∈ U_disk, ∀ w : ℂ × ℂ, fderiv ℂ (Φ r i) ζ w =
          (DΦ r i ζ 0 0 * w.1 + DΦ r i ζ 0 1 * w.2, DΦ r i ζ 1 0 * w.1 + DΦ r i ζ 1 1 * w.2))) ∧
      (∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U_disk,
        ‖(Φ r i ζ).1‖ ^ 2 + ‖(Φ r i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        let x₀ : ℂ := (F.phaseLift k (orb i) : ℂ)
        let w₀ : ℂ := ((F.sec k).energy (orb i) : ℂ)
        let sh₀ : Bool := (F.sec k).sheet (orb i)
        let base := F.sectionLiftStep k sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k sh₀ (x₀ + (Φ r i ζ).1, w₀ + (Φ r i ζ).2)
        Φ r (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ i ∈ Finset.Icc t₁ t₂, ∀ ζ ∈ U_disk,
        let T_ai := transferMat (F.sec k).returnDeriv orb u_r i
        ∀ p q : Fin 2, ‖DΦ r i ζ p q - (T_ai p q : ℂ)‖ ≤
          eucOpNorm T_ai * (Real.exp (H u_r ^ (9 / 10 : ℝ)) * M_max r * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)))) :
    let u : Fin (L + 1) → ℤ := fun s => if goNeg then J_peak - (idx s : ℤ) else J_peak + (idx s : ℤ)
    let V₀ := centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J
    let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
    ∃ u_arm : ℤ → ℂ → ℂ × ℂ,
      (∀ t : ℂ, u_arm J_peak t = t • ofReal2 (V₀ J_peak)) ∧
      (∀ s : Fin (L + 1),
        let m_s := H (u s)
        u_arm (u s) 0 = (0, 0) ∧
        DifferentiableOn ℂ (u_arm (u s)) (ball (0 : ℂ) (Real.exp (8 * κ * m_s))) ∧
        (∀ x : ℝ, |x| < Real.exp (8 * κ * m_s) → (u_arm (u s) x).1.im = 0 ∧ (u_arm (u s) x).2.im = 0) ∧
        (∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_s)),
          norm2C (u_arm (u s) t - t • ofReal2 (V₀ (u s))) ≤ ‖t‖ * Real.exp (-m_s - 19 * κ * m_s) ∧
          norm2C (u_arm (u s) t) ≤ A_maj * (2 + m_s) ^ A_maj * Real.exp (-m_s) * ‖t‖) ∧
        (∀ t ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_s)),
          norm2C (deriv (u_arm (u s)) t - ofReal2 (V₀ (u s))) ≤ Real.exp (-m_s - 15 * κ * m_s))) ∧
      (∀ r : Fin L,
        let m_r := H (u r.castSucc)
        let t₁ := min (u r.castSucc) (u r.succ)
        let t₂ := max (u r.castSucc) (u r.succ)
        (∀ i ∈ Finset.Icc t₁ t₂,
          let T_ri := transferMat (F.sec k).returnDeriv orb (u r.castSucc) i
          u_arm i 0 = (0, 0) ∧
          DifferentiableOn ℂ (u_arm i) (ball (0 : ℂ) (Real.exp (8 * κ * m_r))) ∧
          (∀ x : ℝ, |x| < Real.exp (8 * κ * m_r) → (u_arm i x).1.im = 0 ∧ (u_arm i x).2.im = 0) ∧
          (∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
            norm2C (u_arm i t - t • ofReal2 (V₀ i)) ≤
              eucOpNorm T_ri * (‖t‖ * Real.exp (-m_r - 19 * κ * m_r) +
                4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖t‖) ∧
            norm2C (u_arm i t) ≤ 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r) * ‖t‖) ∧
          (∀ t ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_r)),
            norm2C (deriv (u_arm i) t) ≤
              8 * Real.sqrt 2 * A_maj * (2 + m_r) ^ A_maj * eucOpNorm T_ri * Real.exp (-m_r))) ∧
        (∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)),
          let x₀ : ℂ := (F.phaseLift k (orb i) : ℂ)
          let w₀ : ℂ := ((F.sec k).energy (orb i) : ℂ)
          let sh₀ : Bool := (F.sec k).sheet (orb i)
          ‖(u_arm i t).1‖ ^ 2 + ‖(u_arm i t).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          let base := F.sectionLiftStep k sh₀ (x₀, w₀)
          let shifted := F.sectionLiftStep k sh₀ (x₀ + (u_arm i t).1, w₀ + (u_arm i t).2)
          u_arm (i + 1) t = (shifted.1 - base.1, shifted.2 - base.2))) := by
  intro u V₀ A_maj
  have hu0_eq : u 0 = J_peak := by dsimp [u]; rw [hidx0]; cases goNeg <;> simp
  let t₁ : Fin L → ℤ := fun r => min (u r.castSucc) (u r.succ)
  let t₂ : Fin L → ℤ := fun r => max (u r.castSucc) (u r.succ)
  let u_bd := blockChainBoundary u Φ (ofReal2 (centralVel (F.sec k).returnDeriv orb H (u 0) v_J d_J (u 0)))
  have hu_inj : Function.Injective u := fun a b hab => by
    have hidx_eq : idx a = idx b := by
      dsimp only [u] at hab; cases hgn : goNeg <;> simp only [hgn, ↓reduceIte, Bool.false_eq_true] at hab <;> omega
    exact hidx_mono.injective hidx_eq
  let u_arm : ℤ → ℂ → ℂ × ℂ := fun i t =>
    if hs : ∃ s : Fin (L + 1), u s = i then u_bd hs.choose t
    else if hr : ∃ r : Fin L, t₁ r < i ∧ i < t₂ r then Φ hr.choose i (u_bd hr.choose.castSucc t)
    else (0, 0)
  have hu_arm_bd : ∀ s : Fin (L + 1), ∀ t : ℂ, u_arm (u s) t = u_bd s t := fun s t => by
    have hs : ∃ s' : Fin (L + 1), u s' = u s := ⟨s, rfl⟩
    have h1 : u_arm (u s) t = u_bd hs.choose t := dite_eq_left hs
    rw [h1, hu_inj hs.choose_spec]
  have hu_arm_bd_fn : ∀ s : Fin (L + 1), u_arm (u s) = u_bd s := fun s => funext (hu_arm_bd s)
  have hstrict_only : ∀ (r : Fin L) (i : ℤ), t₁ r < i → i < t₂ r →
      (¬ ∃ s : Fin (L + 1), u s = i) ∧ (∀ r' : Fin L, t₁ r' < i ∧ i < t₂ r' → r' = r) := by
    intro r i hi1 hi2
    have hlt_r : idx r.castSucc < idx r.succ := hidx_mono Fin.castSucc_lt_succ
    have hstrict_ord : ∀ s : Fin (L + 1), u s ≠ i := by
      intro s heq
      have hmid : idx r.castSucc < idx s ∧ idx s < idx r.succ := by
        subst heq; dsimp [t₁, t₂, u] at hi1 hi2
        cases hgn : goNeg <;> simp only [hgn, ↓reduceIte, Bool.false_eq_true] at hi1 hi2
        · rw [min_eq_left (by omega : J_peak + (idx r.castSucc : ℤ) ≤ J_peak + (idx r.succ : ℤ))] at hi1
          rw [max_eq_right (by omega : J_peak + (idx r.castSucc : ℤ) ≤ J_peak + (idx r.succ : ℤ))] at hi2
          omega
        · rw [min_eq_right (by omega : J_peak - (idx r.succ : ℤ) ≤ J_peak - (idx r.castSucc : ℤ))] at hi1
          rw [max_eq_left (by omega : J_peak - (idx r.succ : ℤ) ≤ J_peak - (idx r.castSucc : ℤ))] at hi2
          omega
      have hs1 : r.castSucc < s := hidx_mono.lt_iff_lt.mp hmid.1
      have hs2 : s < r.succ := hidx_mono.lt_iff_lt.mp hmid.2
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hs1 hs2; omega
    refine ⟨by rintro ⟨s, hs⟩; exact hstrict_ord s hs, fun r' ⟨hr1', hr2'⟩ => ?_⟩
    by_contra hne
    have hdisj : ∀ a b : Fin L, a < b → t₂ a ≤ t₁ b ∨ t₂ b ≤ t₁ a := fun a b hab => by
      have ha1 : idx a.succ ≤ idx b.castSucc := hidx_mono.monotone (by simp [Fin.le_def]; omega)
      have ha0 : idx a.castSucc < idx a.succ := hidx_mono Fin.castSucc_lt_succ
      have hb0 : idx b.castSucc < idx b.succ := hidx_mono Fin.castSucc_lt_succ
      dsimp [t₁, t₂, u]; cases goNeg <;> simp only [↓reduceIte, Bool.false_eq_true]
      · left
        rw [max_eq_right (by omega : J_peak + (idx a.castSucc : ℤ) ≤ J_peak + (idx a.succ : ℤ)),
          min_eq_left (by omega : J_peak + (idx b.castSucc : ℤ) ≤ J_peak + (idx b.succ : ℤ))]
        omega
      · right
        rw [max_eq_left (by omega : J_peak - (idx b.succ : ℤ) ≤ J_peak - (idx b.castSucc : ℤ)),
          min_eq_right (by omega : J_peak - (idx a.succ : ℤ) ≤ J_peak - (idx a.castSucc : ℤ))]
        omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hdisj r' r hlt with h1 | h2 <;> omega
    · rcases hdisj r r' hgt with h1 | h2 <;> omega
  have hMmot_ge2 : 2 ≤ (deep_motion_thresholds hCtr1 hCadj1 hCsep1 hκ).choose :=
    (deep_motion_thresholds hCtr1 hCadj1 hCsep1 hκ).choose_spec.1
  have hblock_int : ∀ r : Fin L, ∀ i ∈ Finset.Icc (t₁ r) (t₂ r),
      ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * κ * H (u r.castSucc))),
        norm2C (u_bd r.castSucc t) < Real.exp (-(H (u r.castSucc) ^ (9 / 10 : ℝ))) / M_max r ∧
        u_arm i t = Φ r i (u_bd r.castSucc t) := by
    intro r i hi
    have hinter := deep_block_chain_intermediate hdet hCtr1 hCadj1 hCsep1 hκ
      (u_start := u 0) (u_b := u r.castSucc) (i := i) (M_max := M_max r)
      (u_in := u_bd r.castSucc) (Φ_i := Φ r i) (DΦ_i := DΦ r i)
      (hM_mot r.castSucc) (hM_bd r) (hbd_chain r.castSucc).2.1 (hbd_chain r.castSucc).2.2.2.1
      (let h := (hΦ_all r).2.1 i hi; let hd_err := (hΦ_all r).2.2.2 i hi
       ⟨h.1, h.2.1, fun ζ hζ => h.2.2.2 ζ hζ, fun ζ hζ p q => by simpa [norm2C] using hd_err ζ hζ p q⟩)
    intro t ht
    have hrad := (hinter.2.1 t ht).1
    refine ⟨hrad, ?_⟩
    by_cases heq1 : i = u r.castSucc
    · subst heq1; rw [hu_arm_bd]
      have hmem : u_bd r.castSucc t ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(H (u r.castSucc) ^ (9 / 10 : ℝ))) / M_max r) ^ 2 } := by
        show ‖(u_bd r.castSucc t).1‖ ^ 2 + ‖(u_bd r.castSucc t).2‖ ^ 2 < _
        rw [← norm2C_sq]; exact pow_lt_pow_left₀ hrad (norm2C_nonneg _) two_ne_zero
      exact ((hΦ_all r).1 _ hmem).symm
    · by_cases heq2 : i = u r.succ
      · subst heq2; rw [hu_arm_bd]; rfl
      · have hi' := Finset.mem_Icc.mp hi
        have hstrict : t₁ r < i ∧ i < t₂ r := by
          dsimp [t₁, t₂] at hi' ⊢
          rcases le_total (u r.castSucc) (u r.succ) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hi' ⊢; omega
          · rw [min_eq_right hle, max_eq_left hle] at hi' ⊢; omega
        have ⟨hno_bd, huniq⟩ := hstrict_only r i hstrict.1 hstrict.2
        have hhex : ∃ r' : Fin L, t₁ r' < i ∧ i < t₂ r' := ⟨r, hstrict⟩
        have h1 : u_arm i t = Φ hhex.choose i (u_bd hhex.choose.castSucc t) := by
          dsimp only [u_arm]; rw [dite_eq_right hno_bd, dite_eq_left hhex]
        rw [h1, huniq hhex.choose hhex.choose_spec]
  refine ⟨u_arm, fun t => by rw [← hu0_eq, hu_arm_bd]; dsimp only [u_bd, V₀]; rw [← hu0_eq]; rfl,
    fun s => by rw [hu_arm_bd_fn s]; dsimp only [V₀]; rw [← hu0_eq]; exact hbd_chain s, fun r => ⟨?_, ?_⟩⟩
  · intro i hi
    have hinter := deep_block_chain_intermediate hdet hCtr1 hCadj1 hCsep1 hκ
      (u_start := u 0) (u_b := u r.castSucc) (i := i) (M_max := M_max r)
      (u_in := u_bd r.castSucc) (Φ_i := Φ r i) (DΦ_i := DΦ r i)
      (hM_mot r.castSucc) (hM_bd r) (hbd_chain r.castSucc).2.1 (hbd_chain r.castSucc).2.2.2.1
      (let h := (hΦ_all r).2.1 i hi; let hd_err := (hΦ_all r).2.2.2 i hi
       ⟨h.1, h.2.1, fun ζ hζ => h.2.2.2 ζ hζ, fun ζ hζ p q => by simpa [norm2C] using hd_err ζ hζ p q⟩)
    have heq_ball : Set.EqOn (u_arm i) (fun t => Φ r i (u_bd r.castSucc t))
        (ball (0 : ℂ) (Real.exp (8 * κ * H (u r.castSucc)))) := fun t ht => (hblock_int r i hi t ht).2
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * H (u r.castSucc))) := mem_ball_self (Real.exp_pos _)
    have hcb_sub : closedBall (0 : ℂ) (Real.exp (4 * κ * H (u r.castSucc))) ⊆
        ball (0 : ℂ) (Real.exp (8 * κ * H (u r.castSucc))) := fun t ht => by
      rw [mem_closedBall_zero_iff] at ht; rw [mem_ball_zero_iff]
      have hm_pos : 0 < H (u r.castSucc) := by linarith [hM_mot r.castSucc, hMmot_ge2]
      exact lt_of_le_of_lt ht (Real.exp_lt_exp.mpr (by nlinarith))
    have hbd0 : u_bd r.castSucc 0 = (0, 0) := (hbd_chain r.castSucc).1
    refine ⟨by rw [heq_ball h0_mem]; dsimp only; rw [hbd0, ((hΦ_all r).2.1 i hi).1],
      hinter.1.congr heq_ball, fun x hx => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have hx_mem : (x : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * H (u r.castSucc))) := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx
      rw [heq_ball hx_mem]; dsimp only
      have hrim : (u_bd r.castSucc x).1.im = 0 ∧ (u_bd r.castSucc x).2.im = 0 := (hbd_chain r.castSucc).2.2.1 x hx
      have hrad := (hblock_int r i hi (x : ℂ) hx_mem).1
      have hpt : u_bd r.castSucc x = (((u_bd r.castSucc x).1.re : ℂ), ((u_bd r.castSucc x).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl hrim.1) (Complex.ext rfl hrim.2)
      have hmem_u : (((u_bd r.castSucc x).1.re : ℂ), ((u_bd r.castSucc x).2.re : ℂ)) ∈
          { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(H (u r.castSucc) ^ (9 / 10 : ℝ))) / M_max r) ^ 2 } := by
        show ‖((u_bd r.castSucc x).1.re : ℂ)‖ ^ 2 + ‖((u_bd r.castSucc x).2.re : ℂ)‖ ^ 2 < _
        have h1 : ((u_bd r.castSucc x).1.re : ℂ) = (u_bd r.castSucc x).1 := Complex.ext rfl hrim.1.symm
        have h2 : ((u_bd r.castSucc x).2.re : ℂ) = (u_bd r.castSucc x).2 := Complex.ext rfl hrim.2.symm
        rw [h1, h2, ← norm2C_sq]; exact pow_lt_pow_left₀ hrad (norm2C_nonneg _) two_ne_zero
      rw [hpt]; exact ((hΦ_all r).2.1 i hi).2.2.1 _ _ hmem_u
    · rw [heq_ball ht]; dsimp only [V₀]; rw [← hu0_eq]; exact ⟨(hinter.2.1 t ht).2.1, (hinter.2.1 t ht).2.2⟩
    · have hder_eq : deriv (u_arm i) t = deriv (fun z => Φ r i (u_bd r.castSucc z)) t :=
        Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hcb_sub ht)) heq_ball)
      rw [hder_eq]; exact hinter.2.2 t ht
  · intro i hi1 hi2 t ht
    have h1 := hblock_int r i (Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩) t ht
    have h2 := hblock_int r (i + 1) (Finset.mem_Icc.mpr ⟨by dsimp only [t₁]; omega, by dsimp only [t₂]; omega⟩) t ht
    have hmem_u : u_bd r.castSucc t ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(H (u r.castSucc) ^ (9 / 10 : ℝ))) / M_max r) ^ 2 } := by
      show ‖(u_bd r.castSucc t).1‖ ^ 2 + ‖(u_bd r.castSucc t).2‖ ^ 2 < _
      rw [← norm2C_sq]; exact pow_lt_pow_left₀ h1.1 (norm2C_nonneg _) two_ne_zero
    rw [h1.2, h2.2]; exact (hΦ_all r).2.2.1 i hi1 hi2 (u_bd r.castSucc t) hmem_u

/-- **Unified Deep-Arm Motion Theorem (`R22` L53–95):**
Produces uniform constants `(C_tr, C_adj, M_arm_cut)` depending ONLY on `(C_s, C_e, K_end, C_sh, lam,
m_disk_cut)` such that for ANY arm `[J_peak, o_end]` (forward or backward, optionally split at
`splitIdx`) and ANY cutoff `M_cut ≥ M_arm_cut`, the greedy deep-block chain defines a piecewise
holomorphic motion `u_arm` satisfying `R22` eq. (2)–(3) and exact `sectionLiftStep` consistency across
all deep blocks. -/
theorem deep_arm_motion
    {C_s C_e K_end C_sh lam W_const m_disk_cut : ℝ}
    (hCs : 1 ≤ C_s) (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) (hCsh : 0 ≤ C_sh)
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hW : 1 ≤ W_const) :
    let κ : ℝ := (2 - lam) / 1000
    ∃ C_tr C_adj M_arm_cut : ℝ,
      1 ≤ C_tr ∧ 1 ≤ C_adj ∧ 2 ≤ M_arm_cut ∧
      ∀ {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
        (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
        (H : ℤ → ℝ) (e : ℤ → ℝ × ℝ) (e₁ e₂ J_peak : ℤ) (goNeg : Bool)
        (armLen splitIdx : ℕ) (v_J : ℝ × ℝ) (d_J M_cut : ℝ),
        let dateOf (j : ℕ) : ℤ := if goNeg then J_peak - (j : ℤ) else J_peak + (j : ℤ)
        let d_lo : ℤ := min J_peak (dateOf armLen)
        let d_hi : ℤ := max J_peak (dateOf armLen)
        splitIdx ≤ armLen → M_arm_cut ≤ M_cut →
        norm2 v_J = 1 → 1 / Real.sqrt 2 ≤ d_J →
        (∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1) →
        (∀ t ∈ Set.Icc d_lo d_hi, norm2 (e t) = 1 ∧
          matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1)) →
        (∀ t ∈ Set.Icc d_lo d_hi,
          eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
            C_s * (2 + (min (t - e₁).natAbs (t - e₂).natAbs : ℝ)) ^ C_s) →
        (∀ t ∈ Set.Icc d_lo d_hi,
          ((min (t - e₁).natAbs (t - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t) →
        (∀ j ≤ armLen, ∀ l ≤ j, H (dateOf j) ≤ (2 - (2 - lam) / 24) * H (dateOf l) + C_sh) →
        (∀ j ≤ splitIdx, H (dateOf splitIdx) ≤ H (dateOf j)) →
        (∀ j ≤ armLen, H (dateOf armLen) ≤ H (dateOf j)) →
        M_cut ≤ H J_peak →
        HasScaleTransferDisks F k orb e₁ W_const m_disk_cut →
        HasScaleTransferDisks F k orb e₂ W_const m_disk_cut →
        Nonempty (DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J d_J κ C_tr C_adj M_cut) := by
  intro κ
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  obtain ⟨C_tr, hCtr1, hT_unif⟩ := transferMat_height_bound hCs hCe hKend
  obtain ⟨C_adj0, hCadj0, hadj_unif⟩ := adj_height_bound_symm hCs hCe hKend
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_adj : ℝ := C_adj0 * (Real.log (2 + C_sh) / Real.log 2 + 2)
  have hCadj1 : 1 ≤ C_adj := by
    have h1 : 0 ≤ Real.log (2 + C_sh) / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
    dsimp [C_adj]; nlinarith
  set C_sep : ℝ := max 1 (2 / (1 - Real.exp (-22 * κ)))
  have hCsep1 : 1 ≤ C_sep := le_max_left _ _
  obtain ⟨M_blk, hMblk2, hblk_est⟩ := deep_block_estimates hCe hKend hCtr1 hCadj1 hCsh hlam1 hlam2
  set M_mot : ℝ := (deep_motion_thresholds hCtr1 hCadj1 hCsep1 hκ_pos).choose
  obtain ⟨M_half, _, hhalf⟩ := exists_log_half_threshold hCadj1
  set M_base : ℝ := max M_blk (max M_mot (max m_disk_cut 2))
  have hMbase2 : 2 ≤ M_base := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set M_arm_cut : ℝ := max M_half (2 * M_base)
  have hMarm2 : 2 ≤ M_arm_cut := by linarith [le_max_right M_half (2 * M_base)]
  refine ⟨C_tr, C_adj, M_arm_cut, hCtr1, hCadj1, hMarm2, ?_⟩
  intro d_plus d_minus h_mult b C F k orb H e e₁ e₂ J_peak goNeg armLen splitIdx v_J d_J M_cut
    dateOf d_lo d_hi hsplit hMcut hv hd hdet hcons hstep hend hshape hsplit_min hend_min hJ_deep hd1 hd2
  set H_arm : ℕ → ℝ := fun j => H (dateOf j)
  set L_list := splitGreedyDeepStops H_arm armLen splitIdx M_cut
  have hne : L_list ≠ [] := splitGreedyDeepStops_ne_nil H_arm armLen splitIdx M_cut hsplit_min
  have hspec : L_list[0]'(List.length_pos_of_ne_nil hne) = 0 ∧
      (∀ x ∈ L_list, x ≤ armLen ∧ ∀ k ≤ x, H_arm x ≤ H_arm k) ∧
      (∀ r : ℕ, (hr : r + 1 < L_list.length) →
        L_list[r]'(Nat.lt_of_succ_lt hr) < L_list[r + 1]'hr ∧ M_cut < H_arm (L_list[r]'(Nat.lt_of_succ_lt hr)) ∧
        (∀ k ∈ Set.Ico (L_list[r]'(Nat.lt_of_succ_lt hr)) (L_list[r + 1]'hr),
          H_arm (L_list[r]'(Nat.lt_of_succ_lt hr)) - 1 ≤ H_arm k) ∧
        H_arm (L_list[r + 1]'hr) ≤ H_arm (L_list[r]'(Nat.lt_of_succ_lt hr))) ∧
      (L_list.getLast hne = armLen ∨ H_arm (L_list.getLast hne) ≤ M_cut) ∧
      (M_cut < H_arm splitIdx → splitIdx ∈ L_list) ∧
      (∀ (α : ℝ), 0 < α → ∀ s : Fin L_list.length,
        ∑ r ∈ Finset.univ.filter (fun r : Fin (L_list.length - 1) => r.val < s.val),
          Real.exp (-α * H_arm (L_list[r.val]'(by omega))) ≤
        (2 / (1 - Real.exp (-α))) * Real.exp (-α * H_arm (L_list[s.val]'s.isLt))) :=
    splitGreedyDeepStops_spec H_arm armLen splitIdx hsplit M_cut hsplit_min hend_min
  set L : ℕ := L_list.length - 1
  have hL_len : L_list.length = L + 1 := by have := List.length_pos_of_ne_nil hne; omega
  let idx : Fin (L + 1) → ℕ := fun s => L_list[s.val]'(by omega)
  let u : Fin (L + 1) → ℤ := fun s => dateOf (idx s)
  have hidx_zero : idx 0 = 0 := hspec.1
  have hidx_le : ∀ s : Fin (L + 1), idx s ≤ armLen := fun s => (hspec.2.1 _ (List.getElem_mem _)).1
  have hidx_smono : StrictMono idx := by
    intro a b hab
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_lt hab
    have hstep_idx : ∀ m : ℕ, (hm : m + 1 < L + 1) → idx ⟨m, by omega⟩ < idx ⟨m + 1, hm⟩ :=
      fun m hm => (hspec.2.2.1 m (by omega)).1
    have hgoal : ∀ d : ℕ, (hd : a.val + d + 1 < L + 1) → idx a < idx ⟨a.val + d + 1, hd⟩ := by
      intro d; induction d with
      | zero => intro hd; exact hstep_idx a.val hd
      | succ d ih => intro hd; exact lt_trans (ih (by omega)) (hstep_idx (a.val + d + 1) hd)
    have hb_eq : b = ⟨a.val + d + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb_eq]; exact hgoal d (by omega)
  have hu_in_arm : ∀ j ≤ armLen, dateOf j ∈ Set.Icc d_lo d_hi := fun j hj => by
    dsimp [d_lo, d_hi, dateOf]; cases goNeg <;> simp <;> omega
  have hblk_spec : ∀ r : Fin L,
      idx r.castSucc < idx r.succ ∧ M_cut < H (u r.castSucc) ∧
      (∀ k ∈ Set.Ico (idx r.castSucc) (idx r.succ), H (u r.castSucc) - 1 ≤ H (dateOf k)) ∧
      H (u r.succ) ≤ H (u r.castSucc) := fun r => hspec.2.2.1 r.val (by omega)
  have hrun_min : ∀ s : Fin (L + 1), ∀ l ≤ idx s, H (u s) ≤ H (dateOf l) :=
    fun s l hl => (hspec.2.1 _ (List.getElem_mem (show s.val < L_list.length by omega))).2 l hl
  have hblock_in_arm : ∀ r : Fin L, ∀ i ∈ Finset.Icc (min (u r.castSucc) (u r.succ)) (max (u r.castSucc) (u r.succ)),
      ∃ j : ℕ, idx r.castSucc ≤ j ∧ j ≤ idx r.succ ∧ i = dateOf j := by
    intro r i hi
    have hi' := Finset.mem_Icc.mp hi
    have hlt : idx r.castSucc < idx r.succ := (hblk_spec r).1
    dsimp [u, dateOf] at hi' ⊢
    cases hgn : goNeg <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hi' ⊢
    · rw [min_eq_left (by omega : J_peak + (idx r.castSucc : ℤ) ≤ J_peak + (idx r.succ : ℤ)),
        max_eq_right (by omega : J_peak + (idx r.castSucc : ℤ) ≤ J_peak + (idx r.succ : ℤ))] at hi'
      exact ⟨(i - J_peak).toNat, by omega, by omega, by omega⟩
    · rw [min_eq_right (by omega : J_peak - (idx r.succ : ℤ) ≤ J_peak - (idx r.castSucc : ℤ)),
        max_eq_left (by omega : J_peak - (idx r.succ : ℤ) ≤ J_peak - (idx r.castSucc : ℤ))] at hi'
      exact ⟨(J_peak - i).toNat, by omega, by omega, by omega⟩
  have hblk_shape : ∀ r : Fin L, ∀ j : ℕ, idx r.castSucc ≤ j → j ≤ idx r.succ →
      H (dateOf j) ≤ (2 - (2 - lam) / 24) * H (u r.castSucc) + C_sh :=
    fun r j hj1 hj2 => hshape j (le_trans hj2 (hidx_le r.succ)) (idx r.castSucc) hj1
  have hdrop : ∀ r : Fin L,
      H (u r.castSucc) - 2 - C_adj * Real.log (2 + H (u r.castSucc)) ≤ H (u r.succ) ∧
      H (u r.succ) ≤ H (u r.castSucc) := by
    intro r
    have hblk := hblk_spec r
    refine ⟨?_, hblk.2.2.2⟩
    set a := idx r.castSucc; set b := idx r.succ; set m := H (u r.castSucc)
    have hab : a < b := hblk.1
    have hm_ge2 : 2 ≤ m := by linarith [hblk.2.1, hMarm2, hMcut]
    have hbm1_ge : m - 1 ≤ H (dateOf (b - 1)) := hblk.2.2.1 (b - 1) ⟨by omega, by omega⟩
    have hbm1_le : H (dateOf (b - 1)) ≤ (2 - (2 - lam) / 24) * m + C_sh :=
      hblk_shape r (b - 1) (by omega) (by omega)
    have habs_bm1 : 2 + |H (dateOf (b - 1))| ≤ (2 + C_sh) * (2 + m) := by
      rw [abs_of_nonneg (by linarith)]; nlinarith
    have hlog_bm1 : Real.log (2 + |H (dateOf (b - 1))|) ≤ (Real.log (2 + C_sh) / Real.log 2 + 2) * Real.log (2 + m) := by
      have h1 := Real.log_le_log (by linarith [abs_nonneg (H (dateOf (b - 1)))]) habs_bm1
      rw [Real.log_mul (by linarith) (by linarith)] at h1
      have hlog_ge : Real.log 2 ≤ Real.log (2 + m) := Real.log_le_log (by norm_num) (by linarith)
      have h2 : Real.log (2 + C_sh) ≤ (Real.log (2 + C_sh) / Real.log 2) * Real.log (2 + m) := by
        calc Real.log (2 + C_sh) = (Real.log (2 + C_sh) / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
          _ ≤ (Real.log (2 + C_sh) / Real.log 2) * Real.log (2 + m) :=
              mul_le_mul_of_nonneg_left hlog_ge (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
      linarith
    have hstep_diff : |H (dateOf b) - H (dateOf (b - 1))| ≤ C_adj0 * Real.log (2 + |H (dateOf (b - 1))|) := by
      have hb_le : b ≤ armLen := hidx_le r.succ
      cases hgn : goNeg
      · have heq : dateOf b = dateOf (b - 1) + 1 := by
          dsimp [dateOf]; simp only [hgn, Bool.false_eq_true, ↓reduceIte]; omega
        rw [heq]
        have hmem1 := hu_in_arm (b - 1) (by omega)
        have hmem2 : dateOf (b - 1) + 1 ∈ Set.Icc d_lo d_hi := heq ▸ hu_in_arm b hb_le
        exact (hadj_unif (F.sec k).returnDeriv orb H e e₁ e₂ (dateOf (b - 1)) (hdet _)
          (hcons _ hmem1).1 (hcons _ hmem2).1 (hcons _ hmem1).2 (hstep _ hmem1) (hend _ hmem1) (hend _ hmem2)).1
      · have heq : dateOf (b - 1) = dateOf b + 1 := by
          dsimp [dateOf]; simp only [hgn, ↓reduceIte]; omega
        rw [abs_sub_comm, heq]
        have hmem1 := hu_in_arm b hb_le
        have hmem2 : dateOf b + 1 ∈ Set.Icc d_lo d_hi := heq ▸ hu_in_arm (b - 1) (by omega)
        exact (hadj_unif (F.sec k).returnDeriv orb H e e₁ e₂ (dateOf b) (hdet _)
          (hcons _ hmem1).1 (hcons _ hmem2).1 (hcons _ hmem1).2 (hstep _ hmem1) (hend _ hmem1) (hend _ hmem2)).2
    have hCadj_step : |H (dateOf b) - H (dateOf (b - 1))| ≤ C_adj * Real.log (2 + m) :=
      hstep_diff.trans (by
        calc C_adj0 * Real.log (2 + |H (dateOf (b - 1))|)
            ≤ C_adj0 * ((Real.log (2 + C_sh) / Real.log 2 + 2) * Real.log (2 + m)) :=
              mul_le_mul_of_nonneg_left hlog_bm1 (by linarith)
          _ = C_adj * Real.log (2 + m) := by dsimp [C_adj]; ring)
    have hle_diff := neg_abs_le (H (dateOf b) - H (dateOf (b - 1)))
    dsimp only [u, m] at hCadj_step hbm1_ge ⊢; linarith
  have hM_all : ∀ s : Fin (L + 1), M_base ≤ H (u s) := by
    intro s
    by_cases hs : s.val < L
    · linarith [(hspec.2.2.1 s.val (by omega)).2.1, hMcut, le_max_right M_half (2 * M_base), hMbase2]
    · by_cases hL0 : L = 0
      · have hs0 : s = 0 := Fin.ext (by omega)
        rw [hs0]; dsimp only [u]; rw [hidx_zero]
        have hJ_eq : dateOf 0 = J_peak := by dsimp [dateOf]; cases goNeg <;> simp
        rw [hJ_eq]; linarith [hJ_deep, hMcut, le_max_right M_half (2 * M_base), hMbase2]
      · let r_last : Fin L := ⟨L - 1, by omega⟩
        have hs_eq : s = r_last.succ := Fin.ext (by dsimp [r_last]; omega)
        rw [hs_eq]
        have hdeep : M_arm_cut ≤ H (u r_last.castSucc) := le_trans hMcut (hspec.2.2.1 r_last.val (by omega)).2.1.le
        have h1 := (hdrop r_last).1
        have h2 := hhalf (H (u r_last.castSucc)) (le_trans (le_max_left _ _) hdeep)
        have h3 : 2 * M_base ≤ H (u r_last.castSucc) := le_trans (le_max_right _ _) hdeep
        linarith
  have hM_mot_all : ∀ s : Fin (L + 1), M_mot ≤ H (u s) := fun s =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hM_all s)
  have hT_run : ∀ r s : Fin (L + 1), r ≤ s →
      eucOpNorm (transferMat (F.sec k).returnDeriv orb (u r) (u s)) ≤
        C_tr * (2 + |H (u s)|) ^ C_tr * Real.exp (H (u r) - H (u s)) := by
    intro r s hrs
    set a_int := min (u 0) (u s); set b_int := max (u 0) (u s)
    have hsub_arm : Set.Icc a_int b_int ⊆ Set.Icc d_lo d_hi := fun i hi => by
      have h0 := hu_in_arm (idx 0) (hidx_le 0); have hs := hu_in_arm (idx s) (hidx_le s)
      exact ⟨le_trans (le_min h0.1 hs.1) hi.1, le_trans hi.2 (max_le h0.2 hs.2)⟩
    have hm_le : ∀ t ∈ Set.Icc a_int b_int, H (u s) ≤ H t := fun t ht => by
      have ht_j : ∃ j ≤ idx s, t = dateOf j := by
        dsimp [a_int, b_int, u, dateOf] at ht ⊢; rw [hidx_zero] at ht
        cases hgn : goNeg <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero, sub_zero] at ht ⊢
        · rw [min_eq_left (by omega : J_peak ≤ J_peak + (idx s : ℤ)),
            max_eq_right (by omega : J_peak ≤ J_peak + (idx s : ℤ))] at ht
          have ⟨ht1, ht2⟩ := ht; exact ⟨(t - J_peak).toNat, by omega, by omega⟩
        · rw [min_eq_right (by omega : J_peak - (idx s : ℤ) ≤ J_peak),
            max_eq_left (by omega : J_peak - (idx s : ℤ) ≤ J_peak)] at ht
          have ⟨ht1, ht2⟩ := ht; exact ⟨(J_peak - t).toNat, by omega, by omega⟩
      obtain ⟨j, hj, rfl⟩ := ht_j
      exact (hspec.2.1 _ (List.getElem_mem (show s.val < L_list.length by omega))).2 j hj
    have hr_mem : u r ∈ Set.Icc a_int b_int := by
      have hr0 : idx 0 ≤ idx r := by rw [hidx_zero]; exact Nat.zero_le _
      have hrs' : idx r ≤ idx s := hidx_smono.monotone hrs
      dsimp [a_int, b_int, u, dateOf]; cases goNeg <;> simp <;> constructor <;> omega
    have hT := hT_unif (F.sec k).returnDeriv orb H e e₁ e₂ a_int b_int (H (u s)) (min_le_max)
      (fun t ht => ⟨hdet t, (hcons t (hsub_arm ht)).1, (hcons t (hsub_arm ht)).2⟩)
      (fun t ht => hstep t (hsub_arm ht)) (fun t ht => hend t (hsub_arm ht)) hm_le
      (u r) hr_mem (u s) ⟨min_le_right _ _, le_max_right _ _⟩
    simpa [show H (u r) + H (u s) - 2 * H (u s) = H (u r) - H (u s) by ring] using hT
  let t₁ : Fin L → ℤ := fun r => min (u r.castSucc) (u r.succ)
  let t₂ : Fin L → ℤ := fun r => max (u r.castSucc) (u r.succ)
  let M_max : Fin L → ℝ := fun r =>
    Finset.sup' (Finset.Icc (t₁ r) (t₂ r)) ⟨u r.castSucc, Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩⟩
      (fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb (u r.castSucc) i))
  have hM_bd : ∀ r : Fin L, 1 ≤ M_max r ∧ M_max r ≤ Real.exp ((1 - 35 * κ) * H (u r.castSucc)) := by
    intro r
    have ha_mem : u r.castSucc ∈ Finset.Icc (t₁ r) (t₂ r) := Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩
    refine ⟨le_trans (by simpa [transferMat_self] using eucOpNorm_one_ge_one)
      (Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb (u r.castSucc) i)) ha_mem),
      Finset.sup'_le _ _ fun i hi => ?_⟩
    have hm_blk : M_blk ≤ H (u r.castSucc) := le_trans (le_max_left _ _) (hM_all r.castSucc)
    have hsub_arm : Set.Icc (t₁ r) (t₂ r) ⊆ Set.Icc d_lo d_hi := fun x hx => by
      have hx1 := hu_in_arm (idx r.castSucc) (hidx_le r.castSucc)
      have hx2 := hu_in_arm (idx r.succ) (hidx_le r.succ)
      exact ⟨le_trans (le_min hx1.1 hx2.1) hx.1, le_trans hx.2 (max_le hx1.2 hx2.2)⟩
    have hmin_r : ∀ x ∈ Set.Icc (t₁ r) (t₂ r), H (u r.succ) ≤ H x := fun x hx => by
      obtain ⟨j, _, hj2, rfl⟩ := hblock_in_arm r x (Finset.mem_Icc.mpr hx)
      exact (hspec.2.1 _ (List.getElem_mem (show r.succ.val < L_list.length by omega))).2 j hj2
    have hT := hT_unif (F.sec k).returnDeriv orb H e e₁ e₂ (t₁ r) (t₂ r) (H (u r.succ)) (min_le_max)
      (fun x hx => ⟨hdet x, (hcons x (hsub_arm hx)).1, (hcons x (hsub_arm hx)).2⟩)
      (fun x hx => hstep x (hsub_arm hx)) (fun x hx => hend x (hsub_arm hx)) hmin_r
      (u r.castSucc) ⟨min_le_left _ _, le_max_left _ _⟩ i (Finset.mem_Icc.mp hi)
    obtain ⟨j, hj1, hj2, rfl⟩ := hblock_in_arm r i hi
    exact hT.trans ((hblk_est hm_blk (hdrop r).1 (hdrop r).2).1 (H (dateOf j)) (hblk_shape r j hj1 hj2))
  have hdisks : ∀ r : Fin L,
      let rad := Real.exp (-(H (u r.castSucc) ^ (9 / 10 : ℝ))) / M_max r
      let U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
      ∃ (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ ζ ∈ U_disk, Φ (u r.castSucc) ζ = ζ) ∧
        (∀ i ∈ Finset.Icc (t₁ r) (t₂ r),
          Φ i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ i) U_disk ∧
          (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ U_disk → (Φ i (x, y)).1.im = 0 ∧ (Φ i (x, y)).2.im = 0) ∧
          (∀ ζ ∈ U_disk, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w =
            (DΦ i ζ 0 0 * w.1 + DΦ i ζ 0 1 * w.2, DΦ i ζ 1 0 * w.1 + DΦ i ζ 1 1 * w.2))) ∧
        (∀ i : ℤ, t₁ r ≤ i → i < t₂ r → ∀ ζ ∈ U_disk,
          ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          let x₀ : ℂ := (F.phaseLift k (orb i) : ℂ)
          let w₀ : ℂ := ((F.sec k).energy (orb i) : ℂ)
          let sh₀ : Bool := (F.sec k).sheet (orb i)
          let base := F.sectionLiftStep k sh₀ (x₀, w₀)
          let shifted := F.sectionLiftStep k sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
          Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
        (∀ i ∈ Finset.Icc (t₁ r) (t₂ r), ∀ ζ ∈ U_disk,
          let T_ai := transferMat (F.sec k).returnDeriv orb (u r.castSucc) i
          ∀ p q : Fin 2, ‖DΦ i ζ p q - (T_ai p q : ℂ)‖ ≤
            eucOpNorm T_ai * (Real.exp (H (u r.castSucc) ^ (9 / 10 : ℝ)) * M_max r * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2))) := by
    intro r
    set m := H (u r.castSucc)
    have hm_blk : M_blk ≤ m := le_trans (le_max_left _ _) (hM_all r.castSucc)
    have hm_disk : m_disk_cut ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (hM_all r.castSucc)
    have hm_ge2 : 2 ≤ m := le_trans hMblk2 hm_blk
    set R_real : ℝ := (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ)
    have hR_nn : 0 ≤ R_real := Real.rpow_nonneg
      (mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith))) _
    set R_nat : ℕ := Nat.floor R_real
    have hcov : ∀ t ∈ Set.Icc (t₁ r) (t₂ r), min (t - e₁).natAbs (t - e₂).natAbs ≤ R_nat := by
      intro t ht
      have ht_arm : t ∈ Set.Icc d_lo d_hi := by
        have hx1 := hu_in_arm (idx r.castSucc) (hidx_le r.castSucc)
        have hx2 := hu_in_arm (idx r.succ) (hidx_le r.succ)
        exact ⟨le_trans (le_min hx1.1 hx2.1) ht.1, le_trans ht.2 (max_le hx1.2 hx2.2)⟩
      obtain ⟨j, hj1, hj2, rfl⟩ := hblock_in_arm r t (Finset.mem_Icc.mpr ht)
      have hHt_shape : H (dateOf j) ≤ (2 - (2 - lam) / 24) * m + C_sh := hblk_shape r j hj1 hj2
      set d_nat : ℕ := min (dateOf j - e₁).natAbs (dateOf j - e₂).natAbs
      have hd45 : (d_nat : ℝ) ^ (4 / 5 : ℝ) ≤ C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e) := by
        have hend_j := hend (dateOf j) ht_arm
        have hd_cast : (d_nat : ℝ) = min ((dateOf j - e₁).natAbs : ℝ) ((dateOf j - e₂).natAbs : ℝ) :=
          Nat.cast_min _ _
        rw [← hd_cast] at hend_j
        have h1 : (d_nat : ℝ) ^ (4 / 5 : ℝ) ≤ (K_end * H (dateOf j) + C_e) * C_e :=
          (div_le_iff₀ (by linarith : 0 < C_e)).mp (by linarith)
        have hKH : K_end * H (dateOf j) ≤ K_end * ((2 - (2 - lam) / 24) * m + C_sh) :=
          mul_le_mul_of_nonneg_left hHt_shape (by linarith)
        nlinarith
      have hreal_le : (d_nat : ℝ) ≤ R_real := by
        have h54 : ((d_nat : ℝ) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = (d_nat : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [← h54]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hd45 (by norm_num)
      exact Nat.le_floor hreal_le
    have hwin_bound : ((3 * R_nat + 1 : ℕ) : ℝ) ≤ W_const * m ^ (4 / 3 : ℝ) := by
      have hfl : (R_nat : ℝ) ≤ R_real := Nat.floor_le hR_nn
      have h3 : 3 * R_real + 1 ≤ m ^ (4 / 3 : ℝ) := (hblk_est hm_blk (hdrop r).1 (hdrop r).2).2
      have hW_mul : m ^ (4 / 3 : ℝ) ≤ W_const * m ^ (4 / 3 : ℝ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hW
      push_cast; linarith
    rcases discrete_interval_near_one_of_two (min_le_max : t₁ r ≤ t₂ r) hcov with hc1 | hc2
    · exact hd1 m hm_disk (t₁ r) (t₂ r) (u r.castSucc) (min_le_left _ _) (le_max_left _ _)
        (le_trans (by exact_mod_cast hc1 (t₁ r) ⟨le_rfl, min_le_max⟩) hwin_bound)
        (le_trans (by exact_mod_cast hc1 (t₂ r) ⟨min_le_max, le_rfl⟩) hwin_bound)
    · exact hd2 m hm_disk (t₁ r) (t₂ r) (u r.castSucc) (min_le_left _ _) (le_max_left _ _)
        (le_trans (by exact_mod_cast hc2 (t₁ r) ⟨le_rfl, min_le_max⟩) hwin_bound)
        (le_trans (by exact_mod_cast hc2 (t₂ r) ⟨min_le_max, le_rfl⟩) hwin_bound)
  let Φ : Fin L → ℤ → ℂ × ℂ → ℂ × ℂ := fun r => (hdisks r).choose
  let DΦ : Fin L → ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun r => (hdisks r).choose_spec.choose
  have hΦ_all : ∀ r : Fin L, _ := fun r => (hdisks r).choose_spec.choose_spec
  have hsep_fin : ∀ s : Fin (L + 1),
      ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s.val),
          Real.exp (-22 * κ * H (u r.castSucc)) ≤ C_sep * Real.exp (-22 * κ * H (u s)) := by
    intro s
    have hs_sum := hspec.2.2.2.2.2 (22 * κ) (by linarith) ⟨s.val, by omega⟩
    have hrew : ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < s.val),
          Real.exp (-22 * κ * H (u r.castSucc)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (L_list.length - 1) => r.val < s.val),
          Real.exp (-(22 * κ) * H_arm (L_list[r.val]'(by omega))) := by
      refine Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩)
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r hr => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, rfl⟩)
        (fun r _ => by congr 1; dsimp only [H_arm, u, idx, Fin.val_castSucc]; ring)
    rw [hrew]
    have hCsep_ge : 2 / (1 - Real.exp (-(22 * κ))) ≤ C_sep := by
      rw [show -(22 * κ) = -22 * κ by ring]; exact le_max_right _ _
    have hmul : (2 / (1 - Real.exp (-(22 * κ)))) * Real.exp (-(22 * κ) * H (u s)) ≤
        C_sep * Real.exp (-22 * κ * H (u s)) := by
      rw [show -(22 * κ) * H (u s) = -22 * κ * H (u s) by ring]
      exact mul_le_mul_of_nonneg_right hCsep_ge (Real.exp_pos _).le
    exact hs_sum.trans hmul
  have hbd_chain := deep_block_chain_boundaries hdet hv hd hCtr1 hCadj1 hCsep1 hκ_pos u t₁ t₂ M_max Φ DΦ
    hM_mot_all hdrop hM_bd (fun r => ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩)
    (fun r i hi =>
      let h := (hΦ_all r).2.1 i hi
      let hd_err := (hΦ_all r).2.2.2 i hi
      ⟨h.1, h.2.1, fun x y hxy => h.2.2.1 x y hxy, fun ζ hζ => h.2.2.2 ζ hζ,
        fun ζ hζ p q => by simpa [norm2C] using hd_err ζ hζ p q⟩)
    hT_run hsep_fin
  obtain ⟨u_arm, hpeak, hbd_out, hblk_out⟩ := piecewise_arm_motion_of_blocks F k orb H J_peak goNeg idx v_J
    hdet hCtr1 hCadj1 hCsep1 hκ_pos hidx_zero hidx_smono M_max Φ DΦ hM_mot_all hM_bd hbd_chain hΦ_all
  refine ⟨⟨L, idx, hidx_zero, hidx_smono, hidx_le, u_arm, ?_, ?_, hdrop, ?_, ?_, hpeak, hbd_out, hblk_out⟩⟩
  · intro s j hj; exact (hspec.2.1 _ (List.getElem_mem (show s.val < L_list.length by omega))).2 j hj
  · intro r; exact (hspec.2.2.1 r.val (by omega)).2.1
  · have hlast_eq : L_list.getLast hne = idx (Fin.last L) := by
      rw [List.getLast_eq_getElem hne]; rfl
    have h4 := hspec.2.2.2.1; rw [hlast_eq] at h4; exact h4
  · intro hsp_deep
    obtain ⟨s_nat, hs_lt, hs_eq⟩ := List.getElem_of_mem (hspec.2.2.2.2.1 hsp_deep)
    exact ⟨⟨s_nat, by omega⟩, hs_eq⟩

end SmallParameterStandardMap.R22.Step2
