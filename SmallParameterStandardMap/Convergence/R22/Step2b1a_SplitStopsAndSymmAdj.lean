module

public import SmallParameterStandardMap.Convergence.R22.Step2a2b_BlockMotionInduction

@[expose] public section

/-!
# R22 Step 2b1a: Uniform Symmetric Adjacent-Height Bound & Split Greedy Deep-Block Stops (`R22` L51, L60–61)

Provides the clean combinatorial & height-step foundation for `Step2b1b_DeepArmMotion`:
1. `eucOpNorm_one_ge_one`: `1 ≤ eucOpNorm 1`.
2. `adj_height_bound_symm`: uniform constant `C_adj ≥ 1` depending only on `(C_s, C_e, K_end)`
   bounding `|H (t + 1) - H t|` by both `C_adj * log (2 + |H t|)` and `C_adj * log (2 + |H (t + 1)|)`.
3. `splitGreedyDeepStops` and `splitGreedyDeepStops_spec`: greedy deep-block partition with
   optional forced running-minimum split at `splitIdx` (for the `x`-outer arm split at `a_J`)
   and 2-list geometric summation bound `(2 / (1 - exp (-α))) * exp (-α * H (L[s]))`.
4. `exists_log_half_threshold`: `m / 2 ≤ m - 2 - C_adj * log (2 + m)` for all large `m`.
-/

namespace SmallParameterStandardMap.R22.Step2

open Set Metric Real Filter Finset
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1

/-! ## 1. Operator Norm of Identity & Uniform Symmetric Adjacent-Height Bound -/

lemma eucOpNorm_one_ge_one : (1 : ℝ) ≤ eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0)
  have h1 : matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0) = (1, 0) := by simp [matApp]
  have h2 : norm2 (1, 0) = 1 := by simp [norm2, normSq2]
  rw [h1, h2, mul_one] at h; exact h

private lemma log_step_bound_of_dist {C_s C_e K_end d_t d_ref h_ref norm_M : ℝ}
    (hCs : 1 ≤ C_s) (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end)
    (hdt_nn : 0 ≤ d_t) (hdref_nn : 0 ≤ d_ref) (hdt_le : d_t ≤ d_ref + 1)
    (hnorm_pos : 0 < Real.sqrt 2 * norm_M) (hnorm_nn : 0 ≤ norm_M)
    (hstep : norm_M ≤ C_s * (2 + d_t) ^ C_s)
    (hend : d_ref ^ (4 / 5 : ℝ) / C_e - C_e ≤ K_end * h_ref) :
    let q : ℕ := Nat.ceil C_s
    let B₀ : ℝ := C_e * (K_end + C_e)
    let K_c : ℝ := 2 * C_s * (3 + B₀ ^ 2) ^ q
    Real.log (Real.sqrt 2 * norm_M) ≤
      max 1 (Real.log K_c / Real.log 2 + 2 * (q : ℝ)) * Real.log (2 + |h_ref|) := by
  intro q B₀ K_c
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB₀_ge : 1 ≤ B₀ := by dsimp [B₀]; nlinarith
  have hd_45 : d_ref ^ (4 / 5 : ℝ) ≤ B₀ * (2 + |h_ref|) := by
    have h1 : d_ref ^ (4 / 5 : ℝ) ≤ C_e * (K_end * h_ref + C_e) := by
      have := (div_le_iff₀ (by linarith : 0 < C_e)).mp
        (show d_ref ^ (4 / 5 : ℝ) / C_e ≤ K_end * h_ref + C_e by linarith)
      linarith
    have h2 : K_end * h_ref + C_e ≤ (K_end + C_e) * (2 + |h_ref|) := by
      nlinarith [le_abs_self h_ref, abs_nonneg h_ref]
    calc d_ref ^ (4 / 5 : ℝ) ≤ C_e * (K_end * h_ref + C_e) := h1
      _ ≤ C_e * ((K_end + C_e) * (2 + |h_ref|)) := by gcongr
      _ = B₀ * (2 + |h_ref|) := by dsimp [B₀]; ring
  have hdref_le : d_ref ≤ B₀ ^ 2 * (2 + |h_ref|) ^ 2 := by
    have h54 : (d_ref ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = d_ref := by
      rw [← Real.rpow_mul hdref_nn]; norm_num
    rw [← h54]
    calc (d_ref ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ)
        ≤ (B₀ * (2 + |h_ref|)) ^ (5 / 4 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hdref_nn _) hd_45 (by norm_num)
      _ ≤ (B₀ * (2 + |h_ref|)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg h_ref]) (by norm_num)
      _ = B₀ ^ 2 * (2 + |h_ref|) ^ 2 := by rw [Real.rpow_two, mul_pow]
  have hnorm_le : Real.sqrt 2 * norm_M ≤ K_c * (2 + |h_ref|) ^ (2 * q) := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2d : 2 + d_t ≤ (3 + B₀ ^ 2) * (2 + |h_ref|) ^ 2 := by nlinarith [abs_nonneg h_ref]
    have hpow : (2 + d_t) ^ C_s ≤ ((3 + B₀ ^ 2) * (2 + |h_ref|) ^ 2) ^ q := by
      calc (2 + d_t) ^ C_s ≤ (2 + d_t) ^ (q : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C_s)
        _ = (2 + d_t) ^ q := Real.rpow_natCast _ _
        _ ≤ ((3 + B₀ ^ 2) * (2 + |h_ref|) ^ 2) ^ q := pow_le_pow_left₀ (by positivity) h2d q
    calc Real.sqrt 2 * norm_M
        ≤ 2 * (C_s * (2 + d_t) ^ C_s) := mul_le_mul hsqrt2 hstep hnorm_nn (by norm_num)
      _ ≤ 2 * (C_s * ((3 + B₀ ^ 2) * (2 + |h_ref|) ^ 2) ^ q) := by gcongr
      _ = K_c * (2 + |h_ref|) ^ (2 * q) := by dsimp [K_c]; rw [mul_pow, ← pow_mul]; ring
  have hK_ge1 : 1 ≤ K_c := by
    dsimp [K_c]; have : (1 : ℝ) ≤ (3 + B₀ ^ 2) ^ q := one_le_pow₀ (by nlinarith); nlinarith
  have hlog_rhs : Real.log (K_c * (2 + |h_ref|) ^ (2 * q)) =
      Real.log K_c + (2 * q : ℕ) * Real.log (2 + |h_ref|) := by
    rw [Real.log_mul (by linarith) (pow_ne_zero _ (by linarith [abs_nonneg h_ref])), Real.log_pow]
  have hlog_le : Real.log (Real.sqrt 2 * norm_M) ≤ Real.log K_c + (2 * q : ℕ) * Real.log (2 + |h_ref|) :=
    hlog_rhs ▸ Real.log_le_log hnorm_pos hnorm_le
  have hlog_ge : Real.log 2 ≤ Real.log (2 + |h_ref|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg h_ref])
  have hterm1 : Real.log K_c ≤ (Real.log K_c / Real.log 2) * Real.log (2 + |h_ref|) := by
    calc Real.log K_c = (Real.log K_c / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (Real.log K_c / Real.log 2) * Real.log (2 + |h_ref|) :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg (Real.log_nonneg hK_ge1) hlog2_pos.le)
  calc Real.log (Real.sqrt 2 * norm_M)
      ≤ Real.log K_c + (2 * q : ℕ) * Real.log (2 + |h_ref|) := hlog_le
    _ ≤ (Real.log K_c / Real.log 2 + 2 * (q : ℝ)) * Real.log (2 + |h_ref|) := by push_cast; linarith
    _ ≤ max 1 (Real.log K_c / Real.log 2 + 2 * (q : ℝ)) * Real.log (2 + |h_ref|) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans hlog2_pos.le hlog_ge)

/-- Uniform symmetric adjacent-height bound (`R22` L51): produces a constant `C_adj ≥ 1` depending
ONLY on `(C_s, C_e, K_end)` bounding `|H (t + 1) - H t|` by both `C_adj * log (2 + |H t|)` and
`C_adj * log (2 + |H (t + 1)|)`. -/
theorem adj_height_bound_symm {C_s C_e K_end : ℝ} (hCs : 1 ≤ C_s) (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) :
    ∃ C_adj : ℝ, 1 ≤ C_adj ∧
      ∀ {α : Type*} (DR : α → Matrix (Fin 2) (Fin 2) ℝ)
        (orb : ℤ → α) (H : ℤ → ℝ) (e : ℤ → ℝ × ℝ) (o₁ o₂ t : ℤ),
        (DR (orb t)).det = 1 → norm2 (e t) = 1 → norm2 (e (t + 1)) = 1 →
        matApp (DR (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1) →
        eucOpNorm (DR (orb t)) ≤ C_s * (2 + (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)) ^ C_s →
        ((min (t - o₁).natAbs (t - o₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t →
        ((min (t + 1 - o₁).natAbs (t + 1 - o₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H (t + 1) →
        |H (t + 1) - H t| ≤ C_adj * Real.log (2 + |H t|) ∧
        |H (t + 1) - H t| ≤ C_adj * Real.log (2 + |H (t + 1)|) := by
  let q : ℕ := Nat.ceil C_s
  let B₀ : ℝ := C_e * (K_end + C_e)
  let K_c : ℝ := 2 * C_s * (3 + B₀ ^ 2) ^ q
  let C_adj : ℝ := max 1 (Real.log K_c / Real.log 2 + 2 * (q : ℝ))
  refine ⟨C_adj, le_max_left _ _, fun {α} DR orb H e o₁ o₂ t hdet he1 he2 htrans hstep hend1 hend2 => ?_⟩
  have hnorm_pos : 0 < Real.sqrt 2 * eucOpNorm (DR (orb t)) := by
    have h1 := norm2_matApp_le_eucOpNorm (DR (orb t)) (e t)
    rw [htrans, he1, mul_one] at h1
    have he2_sq : normSq2 (e (t + 1)) = 1 := by
      have := congrArg (· ^ 2) he2; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
    have hsm : norm2 (Real.exp (H (t + 1) - H t) • e (t + 1)) = Real.exp (H (t + 1) - H t) := by
      change Real.sqrt ((Real.exp (H (t + 1) - H t) * (e (t + 1)).1) ^ 2 +
        (Real.exp (H (t + 1) - H t) * (e (t + 1)).2) ^ 2) = _
      rw [show (Real.exp (H (t + 1) - H t) * (e (t + 1)).1) ^ 2 +
        (Real.exp (H (t + 1) - H t) * (e (t + 1)).2) ^ 2 =
        (Real.exp (H (t + 1) - H t)) ^ 2 * normSq2 (e (t + 1)) by unfold normSq2; ring,
        he2_sq, mul_one, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hsm] at h1
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (lt_of_lt_of_le (Real.exp_pos _) h1)
  have hbase := abs_sub_height_le_log_eucOpNorm hdet he1 he2 htrans
  set d_t : ℝ := (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)
  set d_next : ℝ := (min (t + 1 - o₁).natAbs (t + 1 - o₂).natAbs : ℝ)
  have hdt_nn : 0 ≤ d_t := by dsimp [d_t]; positivity
  have hdnext_nn : 0 ≤ d_next := by dsimp [d_next]; positivity
  have hdt_le_next : d_t ≤ d_next + 1 := by
    dsimp [d_t, d_next]
    have hnat : min (t - o₁).natAbs (t - o₂).natAbs ≤ min (t + 1 - o₁).natAbs (t + 1 - o₂).natAbs + 1 := by
      have h1 : (t - o₁).natAbs ≤ (t + 1 - o₁).natAbs + 1 := by omega
      have h2 : (t - o₂).natAbs ≤ (t + 1 - o₂).natAbs + 1 := by omega
      rcases min_choice (t + 1 - o₁).natAbs (t + 1 - o₂).natAbs with hm | hm <;>
        rw [hm] <;> [exact le_trans (min_le_left _ _) h1; exact le_trans (min_le_right _ _) h2]
    exact_mod_cast hnat
  exact ⟨hbase.trans (log_step_bound_of_dist hCs hCe hKend hdt_nn hdt_nn
      (by linarith) hnorm_pos (eucOpNorm_nonneg _) hstep hend1),
    hbase.trans (log_step_bound_of_dist hCs hCe hKend hdt_nn hdnext_nn
      hdt_le_next hnorm_pos (eucOpNorm_nonneg _) hstep hend2)⟩

/-! ## 2. Split Greedy Deep-Block Partition (`R22` L60–61) -/

/-- Greedy deep-block stops on `0 .. armLen` with optional forced running-minimum split at `splitIdx`
(set `splitIdx = armLen` for an unsplit arm). -/
noncomputable def splitGreedyDeepStops (H_arm : ℕ → ℝ) (armLen splitIdx : ℕ) (M_cut : ℝ) : List ℕ :=
  let L₁ := greedyDeepStops H_arm splitIdx M_cut
  let L₂ := (greedyDeepStops (fun k => H_arm (splitIdx + k)) (armLen - splitIdx) M_cut).map (splitIdx + ·)
  if M_cut < H_arm splitIdx ∧ splitIdx < armLen then L₁ ++ L₂.tail else L₁

lemma splitGreedyDeepStops_ne_nil (H_arm : ℕ → ℝ) (armLen splitIdx : ℕ) (M_cut : ℝ)
    (hsplit_min : ∀ k ≤ splitIdx, H_arm splitIdx ≤ H_arm k) :
    splitGreedyDeepStops H_arm armLen splitIdx M_cut ≠ [] := by
  have h1 := (greedyDeepStopsAux_spec H_arm splitIdx M_cut hsplit_min splitIdx 0 (Nat.zero_le _) le_rfl
    (fun k hk => by rw [Nat.le_zero.mp hk])).1
  unfold splitGreedyDeepStops; split_ifs
  · exact List.append_ne_nil_of_left_ne_nil h1 _
  · exact h1

/-- Complete structural and 2-list geometric-summation specification of `splitGreedyDeepStops`. -/
lemma splitGreedyDeepStops_spec (H_arm : ℕ → ℝ) (armLen splitIdx : ℕ) (hsplit : splitIdx ≤ armLen)
    (M_cut : ℝ)
    (hsplit_min : ∀ k ≤ splitIdx, H_arm splitIdx ≤ H_arm k)
    (hend_min : ∀ k ≤ armLen, H_arm armLen ≤ H_arm k) :
    let L := splitGreedyDeepStops H_arm armLen splitIdx M_cut
    let hne : L ≠ [] := splitGreedyDeepStops_ne_nil H_arm armLen splitIdx M_cut hsplit_min
    L[0]'(List.length_pos_of_ne_nil hne) = 0 ∧
    (∀ x ∈ L, x ≤ armLen ∧ ∀ k ≤ x, H_arm x ≤ H_arm k) ∧
    (∀ r : ℕ, (hr : r + 1 < L.length) →
      let a := L[r]'(Nat.lt_of_succ_lt hr)
      let b := L[r + 1]'hr
      a < b ∧ M_cut < H_arm a ∧ (∀ k ∈ Set.Ico a b, H_arm a - 1 ≤ H_arm k) ∧ H_arm b ≤ H_arm a) ∧
    (L.getLast hne = armLen ∨ H_arm (L.getLast hne) ≤ M_cut) ∧
    (M_cut < H_arm splitIdx → splitIdx ∈ L) ∧
    (∀ (α : ℝ), 0 < α → ∀ s : Fin L.length,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (L.length - 1) => r.val < s.val),
        Real.exp (-α * H_arm (L[r.val]'(by omega))) ≤
      (2 / (1 - Real.exp (-α))) * Real.exp (-α * H_arm (L[s.val]'s.isLt))) := by
  intro L hne
  set L₁ := greedyDeepStops H_arm splitIdx M_cut
  set H₂ : ℕ → ℝ := fun k => H_arm (splitIdx + k)
  set L₂_raw := greedyDeepStops H₂ (armLen - splitIdx) M_cut
  set L₂ := L₂_raw.map (splitIdx + ·)
  have h1 : L₁ ≠ [] ∧ L₁.head? = some 0 ∧
      (∀ x ∈ L₁, x ≤ splitIdx ∧ ∀ k ≤ x, H_arm x ≤ H_arm k) ∧
      (∀ r : ℕ, (hr : r + 1 < L₁.length) →
        L₁[r]'(Nat.lt_of_succ_lt hr) < L₁[r + 1]'hr ∧ M_cut < H_arm (L₁[r]'(Nat.lt_of_succ_lt hr)) ∧
        (∀ k ∈ Set.Ico (L₁[r]'(Nat.lt_of_succ_lt hr)) (L₁[r + 1]'hr), H_arm (L₁[r]'(Nat.lt_of_succ_lt hr)) - 1 ≤ H_arm k) ∧
        H_arm (L₁[r + 1]'hr) ≤ H_arm (L₁[r]'(Nat.lt_of_succ_lt hr)) ∧
        (L₁[r + 1]'hr < splitIdx → H_arm (L₁[r + 1]'hr) < H_arm (L₁[r]'(Nat.lt_of_succ_lt hr)) - 1)) ∧
      (∀ hne₁ : L₁ ≠ [], L₁.getLast hne₁ = splitIdx ∨ H_arm (L₁.getLast hne₁) ≤ M_cut) :=
    greedyDeepStopsAux_spec H_arm splitIdx M_cut hsplit_min splitIdx 0 (Nat.zero_le _) le_rfl
      (fun k hk => by rw [Nat.le_zero.mp hk])
  have h2_min : ∀ k ≤ armLen - splitIdx, H₂ (armLen - splitIdx) ≤ H₂ k := fun k hk => by
    dsimp [H₂]; rw [show splitIdx + (armLen - splitIdx) = armLen by omega]
    exact hend_min (splitIdx + k) (by omega)
  have h2 : L₂_raw ≠ [] ∧ L₂_raw.head? = some 0 ∧
      (∀ x ∈ L₂_raw, x ≤ armLen - splitIdx ∧ ∀ k ≤ x, H₂ x ≤ H₂ k) ∧
      (∀ r : ℕ, (hr : r + 1 < L₂_raw.length) →
        L₂_raw[r]'(Nat.lt_of_succ_lt hr) < L₂_raw[r + 1]'hr ∧ M_cut < H₂ (L₂_raw[r]'(Nat.lt_of_succ_lt hr)) ∧
        (∀ k ∈ Set.Ico (L₂_raw[r]'(Nat.lt_of_succ_lt hr)) (L₂_raw[r + 1]'hr), H₂ (L₂_raw[r]'(Nat.lt_of_succ_lt hr)) - 1 ≤ H₂ k) ∧
        H₂ (L₂_raw[r + 1]'hr) ≤ H₂ (L₂_raw[r]'(Nat.lt_of_succ_lt hr)) ∧
        (L₂_raw[r + 1]'hr < armLen - splitIdx → H₂ (L₂_raw[r + 1]'hr) < H₂ (L₂_raw[r]'(Nat.lt_of_succ_lt hr)) - 1)) ∧
      (∀ hne₂ : L₂_raw ≠ [], L₂_raw.getLast hne₂ = armLen - splitIdx ∨ H₂ (L₂_raw.getLast hne₂) ≤ M_cut) :=
    greedyDeepStopsAux_spec H₂ (armLen - splitIdx) M_cut h2_min (armLen - splitIdx) 0
      (Nat.zero_le _) le_rfl (fun k hk => by rw [Nat.le_zero.mp hk])
  have hL1_pos : 0 < L₁.length := List.length_pos_of_ne_nil h1.1
  have hL2_pos : 0 < L₂_raw.length := List.length_pos_of_ne_nil h2.1
  have hL1_zero : L₁[0]'hL1_pos = 0 := by
    have hh : L₁.head? = some 0 := h1.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL1_pos] at hh
    exact Option.some.inj hh
  have hL2_zero : L₂_raw[0]'hL2_pos = 0 := by
    have hh : L₂_raw.head? = some 0 := h2.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL2_pos] at hh
    exact Option.some.inj hh
  have hsep1 : ∀ r₁ r₂ : ℕ, (hr₁ : r₁ < r₂) → (hr₂ : r₂ + 1 < L₁.length) →
      H_arm (L₁[r₂]'(Nat.lt_of_succ_lt hr₂)) <
        H_arm (L₁[r₁]'(Nat.lt_trans hr₁ (Nat.lt_of_succ_lt hr₂))) - ((r₂ - r₁ : ℕ) : ℝ) :=
    greedyDeepStops_one_separated H_arm splitIdx M_cut hsplit_min
  have hsep2 : ∀ r₁ r₂ : ℕ, (hr₁ : r₁ < r₂) → (hr₂ : r₂ + 1 < L₂_raw.length) →
      H₂ (L₂_raw[r₂]'(Nat.lt_of_succ_lt hr₂)) <
        H₂ (L₂_raw[r₁]'(Nat.lt_trans hr₁ (Nat.lt_of_succ_lt hr₂))) - ((r₂ - r₁ : ℕ) : ℝ) :=
    greedyDeepStops_one_separated H₂ (armLen - splitIdx) M_cut h2_min
  by_cases hcond : M_cut < H_arm splitIdx ∧ splitIdx < armLen
  · have hL_eq : L = L₁ ++ L₂.tail := by
      show splitGreedyDeepStops H_arm armLen splitIdx M_cut = L₁ ++ L₂.tail
      unfold splitGreedyDeepStops; exact ite_eq_left hcond
    have hL1_last : L₁.getLast h1.1 = splitIdx := by
      rcases h1.2.2.2.2 h1.1 with heq | hle
      · exact heq
      · exfalso
        have hmem := h1.2.2.1 _ (List.getLast_mem h1.1)
        linarith [hsplit_min _ hmem.1, hcond.1]
    have hL1_last_get : L₁[L₁.length - 1]'(by omega) = splitIdx := by
      rw [← List.getLast_eq_getElem h1.1]; exact hL1_last
    have hL2_tail_len : L₂.tail.length = L₂_raw.length - 1 := by simp [L₂]
    have hL_len : L.length = L₁.length + (L₂_raw.length - 1) := by
      rw [hL_eq, List.length_append, hL2_tail_len]
    have hget_left : ∀ (i : ℕ) (hi : i < L₁.length), L[i]'(by omega) = L₁[i]'hi := by
      intro i hi
      have : (L₁ ++ L₂.tail)[i]'(by rw [List.length_append, hL2_tail_len]; omega) = L₁[i]'hi :=
        List.getElem_append_left hi
      simpa only [hL_eq] using this
    have hget_right : ∀ (i : ℕ) (hi1 : L₁.length - 1 ≤ i) (hi2 : i < L.length),
        L[i]'hi2 = splitIdx + L₂_raw[i - (L₁.length - 1)]'(by omega) := by
      intro i hi1 hi2
      by_cases heq : i = L₁.length - 1
      · subst heq
        have hz : L₁.length - 1 - (L₁.length - 1) = 0 := Nat.sub_self _
        rw [hget_left (L₁.length - 1) (by omega), hL1_last_get]
        simp only [hz, hL2_zero, add_zero]
      · have hgt : L₁.length ≤ i := by omega
        have hi' : i < (L₁ ++ L₂.tail).length := by rwa [← hL_eq]
        have h1' : (L₁ ++ L₂.tail)[i]'hi' = L₂.tail[i - L₁.length]'(by rw [List.length_append] at hi'; omega) :=
          List.getElem_append_right hgt
        have h2' : L₂.tail[i - L₁.length]'(by rw [hL2_tail_len]; omega) =
            splitIdx + L₂_raw[i - L₁.length + 1]'(by omega) := by
          simp [L₂]
        have hidx : i - L₁.length + 1 = i - (L₁.length - 1) := by omega
        calc L[i]'hi2 = (L₁ ++ L₂.tail)[i]'hi' := by simp only [hL_eq]
          _ = L₂.tail[i - L₁.length]'(by rw [hL2_tail_len]; omega) := h1'
          _ = splitIdx + L₂_raw[i - L₁.length + 1]'(by omega) := h2'
          _ = splitIdx + L₂_raw[i - (L₁.length - 1)]'(by omega) := by simp only [hidx]
    have hmem_all : ∀ x ∈ L, x ≤ armLen ∧ ∀ k ≤ x, H_arm x ≤ H_arm k := by
      intro x hx
      rw [hL_eq, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · have hm := h1.2.2.1 x hx1; exact ⟨le_trans hm.1 hsplit, hm.2⟩
      · have hx2' : x ∈ L₂ := List.mem_of_mem_tail hx2
        rcases List.mem_map.mp hx2' with ⟨y, hy, rfl⟩
        have hm := h2.2.2.1 y hy
        refine ⟨by omega, fun k hk => ?_⟩
        by_cases hk_le : k ≤ splitIdx
        · exact le_trans (hm.2 0 (Nat.zero_le _)) (by simpa [H₂] using hsplit_min k hk_le)
        · simpa [H₂, show splitIdx + (k - splitIdx) = k by omega] using hm.2 (k - splitIdx) (by omega)
    have hstep_all : ∀ r : ℕ, (hr : r + 1 < L.length) →
        L[r]'(Nat.lt_of_succ_lt hr) < L[r + 1]'hr ∧ M_cut < H_arm (L[r]'(Nat.lt_of_succ_lt hr)) ∧
        (∀ k ∈ Set.Ico (L[r]'(Nat.lt_of_succ_lt hr)) (L[r + 1]'hr),
          H_arm (L[r]'(Nat.lt_of_succ_lt hr)) - 1 ≤ H_arm k) ∧
        H_arm (L[r + 1]'hr) ≤ H_arm (L[r]'(Nat.lt_of_succ_lt hr)) := by
      intro r hr
      by_cases hr1 : r + 1 < L₁.length
      · rw [hget_left r (by omega), hget_left (r + 1) hr1]
        have hs := h1.2.2.2.1 r hr1
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
      · have hge : L₁.length - 1 ≤ r := by omega
        rw [hget_right r hge (by omega), hget_right (r + 1) (by omega) hr]
        have hr2 : (r - (L₁.length - 1)) + 1 < L₂_raw.length := by omega
        have hidx : r + 1 - (L₁.length - 1) = (r - (L₁.length - 1)) + 1 := by omega
        simp only [hidx]
        have hs := h2.2.2.2.1 (r - (L₁.length - 1)) hr2
        refine ⟨by omega, hs.2.1, fun k hk => ?_, hs.2.2.2.1⟩
        have ⟨hk1, hk2⟩ := hk
        have hk' : k - splitIdx ∈ Set.Ico (L₂_raw[r - (L₁.length - 1)]'(by omega))
            (L₂_raw[(r - (L₁.length - 1)) + 1]'hr2) := ⟨by omega, by omega⟩
        simpa [H₂, show splitIdx + (k - splitIdx) = k by omega] using hs.2.2.1 (k - splitIdx) hk'
    refine ⟨by rw [hget_left 0 hL1_pos, hL1_zero], hmem_all, hstep_all, ?_, ?_, ?_⟩
    · have hlast_eq : L.getLast hne = splitIdx + L₂_raw.getLast h2.1 := by
        rw [List.getLast_eq_getElem hne, hget_right (L.length - 1) (by omega) (by omega),
          List.getLast_eq_getElem h2.1]
        have hidx : L.length - 1 - (L₁.length - 1) = L₂_raw.length - 1 := by omega
        simp only [hidx]
      rw [hlast_eq]
      rcases h2.2.2.2.2 h2.1 with heq | hle
      · left; omega
      · right; exact hle
    · intro _; rw [hL_eq]; exact List.mem_append_left _ (by rw [← hL1_last]; exact List.getLast_mem h1.1)
    · intro α hα s
      have h1m : 0 < 1 - Real.exp (-α) := by
        linarith [Real.exp_lt_exp.mpr (show -α < 0 by linarith), Real.exp_zero]
      set S_all := Finset.univ.filter (fun r : Fin (L.length - 1) => r.val < s.val)
      set S₁ := S_all.filter (fun r : Fin (L.length - 1) => r.val < L₁.length - 1)
      set S₂ := S_all.filter (fun r : Fin (L.length - 1) => ¬ r.val < L₁.length - 1)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h ha => ha h
      have hunion : S₁ ∪ S₂ = S_all := by
        ext r; simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]; tauto
      rw [← hunion, Finset.sum_union hdisj]
      have hmin_s : ∀ r : Fin (L.length - 1), r.val < s.val →
          H_arm (L[s.val]'s.isLt) ≤ H_arm (L[r.val]'(by omega)) := by
        intro r hrs
        have hms := (hmem_all _ (List.getElem_mem s.isLt)).2
        have hmono : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < L.length) → L[a]'(by omega) ≤ L[b]'hb := by
          intro a b hab hb
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => simp
          | succ d ih =>
            have hprev := ih (by omega) (by omega)
            have hst := (hstep_all (a + d) (by omega)).1
            have hassoc : a + (d + 1) = a + d + 1 := by omega
            simp only [hassoc]; omega
        exact hms (L[r.val]'(by omega)) (hmono r.val s.val hrs.le s.isLt)
      have hpart1 : ∑ r ∈ S₁, Real.exp (-α * H_arm (L[r.val]'(by omega))) ≤
          Real.exp (-α * H_arm (L[s.val]'s.isLt)) / (1 - Real.exp (-α)) := by
        set K₁ : ℕ := min s.val (L₁.length - 1)
        have hbij : ∑ r ∈ S₁, Real.exp (-α * H_arm (L[r.val]'(by omega))) =
            ∑ k : Fin K₁, Real.exp (-α * H_arm (L₁[k.val]'(by omega))) := by
          refine Finset.sum_bij (fun r hr => ⟨r.val, by
              have h1' := (Finset.mem_filter.mp hr).1
              have h2' := (Finset.mem_filter.mp hr).2
              have h3' := (Finset.mem_filter.mp h1').2
              omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩, by simp⟩)
            (fun r hr => by
              have h2' := (Finset.mem_filter.mp hr).2
              dsimp only; rw [hget_left r.val (by omega)])
        rw [hbij]
        exact sum_exp_neg_of_one_separated hα
          (fun k => by
            have hk := hmin_s ⟨k.val, by omega⟩ (by dsimp only; omega)
            rwa [hget_left k.val (by omega)] at hk)
          (fun k₁ k₂ hlt => (hsep1 k₁.val k₂.val hlt (by omega)).le)
      have hpart2 : ∑ r ∈ S₂, Real.exp (-α * H_arm (L[r.val]'(by omega))) ≤
          Real.exp (-α * H_arm (L[s.val]'s.isLt)) / (1 - Real.exp (-α)) := by
        set K₂ : ℕ := s.val - (L₁.length - 1)
        have hbij : ∑ r ∈ S₂, Real.exp (-α * H_arm (L[r.val]'(by omega))) =
            ∑ k : Fin K₂, Real.exp (-α * H₂ (L₂_raw[k.val]'(by omega))) := by
          refine Finset.sum_bij (fun r hr => ⟨r.val - (L₁.length - 1), by
              have h1' := (Finset.mem_filter.mp hr).1
              have h2' := (Finset.mem_filter.mp hr).2
              have h3' := (Finset.mem_filter.mp h1').2
              omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ hr₁ r₂ hr₂ h => by
              have ha := (Finset.mem_filter.mp hr₁).2
              have hb := (Finset.mem_filter.mp hr₂).2
              have hval := congrArg Fin.val h; dsimp at hval; exact Fin.ext (by omega))
            (fun k _ => ⟨⟨k.val + (L₁.length - 1), by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩, by simp⟩)
            (fun r hr => by
              have h2' := (Finset.mem_filter.mp hr).2
              dsimp only [H₂]; rw [hget_right r.val (by omega) (by omega)])
        rw [hbij]
        exact sum_exp_neg_of_one_separated hα
          (fun k => by
            have hk := hmin_s ⟨k.val + (L₁.length - 1), by omega⟩ (by dsimp only; omega)
            rw [hget_right (k.val + (L₁.length - 1)) (by omega) (by omega)] at hk
            simp only [Nat.add_sub_cancel] at hk
            exact hk)
          (fun k₁ k₂ hlt => (hsep2 k₁.val k₂.val hlt (by omega)).le)
      linarith [show 2 / (1 - Real.exp (-α)) * Real.exp (-α * H_arm (L[s.val]'s.isLt)) =
        Real.exp (-α * H_arm (L[s.val]'s.isLt)) / (1 - Real.exp (-α)) +
        Real.exp (-α * H_arm (L[s.val]'s.isLt)) / (1 - Real.exp (-α)) by ring]
  · have hL_eq : L = L₁ := by
      show splitGreedyDeepStops H_arm armLen splitIdx M_cut = L₁
      unfold splitGreedyDeepStops; exact ite_eq_right hcond
    have hL_len : L.length = L₁.length := congrArg List.length hL_eq
    have hget : ∀ (i : ℕ) (hi : i < L.length), L[i]'hi = L₁[i]'(by omega) := fun i hi => by
      simp only [hL_eq]
    refine ⟨by rw [hget 0 (List.length_pos_of_ne_nil hne), hL1_zero],
      fun x hx => by
        rw [hL_eq] at hx; have hm := h1.2.2.1 x hx; exact ⟨le_trans hm.1 hsplit, hm.2⟩,
      fun r hr => by
        rw [hget r (by omega), hget (r + 1) hr]
        have hs := h1.2.2.2.1 r (by omega); exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩, ?_, ?_, ?_⟩
    · have hlast_eq : L.getLast hne = L₁.getLast h1.1 := by simp only [hL_eq]
      rw [hlast_eq]
      rcases h1.2.2.2.2 h1.1 with heq | hle
      · by_cases hsp_eq : splitIdx = armLen
        · left; omega
        · right; rw [heq]; exact not_lt.mp (fun hlt => hcond ⟨hlt, by omega⟩)
      · right; exact hle
    · intro hlt
      have hsp_eq : splitIdx = armLen := by by_contra hne_sp; exact hcond ⟨hlt, by omega⟩
      have hL1_last : L₁.getLast h1.1 = splitIdx := by
        rcases h1.2.2.2.2 h1.1 with heq | hle
        · exact heq
        · exfalso; linarith [hsplit_min _ (h1.2.2.1 _ (List.getLast_mem h1.1)).1]
      rw [hL_eq, ← hL1_last]; exact List.getLast_mem h1.1
    · intro α hα s
      have h1m : 0 < 1 - Real.exp (-α) := by
        linarith [Real.exp_lt_exp.mpr (show -α < 0 by linarith), Real.exp_zero]
      have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin (L.length - 1) => r.val < s.val),
          Real.exp (-α * H_arm (L[r.val]'(by omega))) =
          ∑ k : Fin s.val, Real.exp (-α * H_arm (L₁[k.val]'(by omega))) := by
        refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, by simp⟩)
          (fun r _ => by dsimp only; rw [hget r.val (by omega)])
      rw [hbij]
      have hge_s : ∀ k : Fin s.val, H_arm (L[s.val]'s.isLt) ≤ H_arm (L₁[k.val]'(by omega)) := by
        intro k
        have hms := (h1.2.2.1 (L₁[s.val]'(by omega)) (List.getElem_mem (by omega))).2
        rw [hget s.val s.isLt]
        have hmono : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < L₁.length) → L₁[a]'(by omega) ≤ L₁[b]'hb := by
          intro a b hab hb
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => simp
          | succ d ih =>
            have hst := (h1.2.2.2.1 (a + d) (by omega)).1
            have hprev := ih (by omega) (by omega)
            have hassoc : a + (d + 1) = a + d + 1 := by omega
            simp only [hassoc]; omega
        exact hms _ (hmono k.val s.val k.isLt.le (by omega))
      have hsum := sum_exp_neg_of_one_separated hα hge_s
        (fun k₁ k₂ hlt => (hsep1 k₁.val k₂.val hlt (by omega)).le)
      have hnn : 0 ≤ Real.exp (-α * H_arm (L[s.val]'s.isLt)) / (1 - Real.exp (-α)) :=
        div_nonneg (Real.exp_pos _).le h1m.le
      calc ∑ k : Fin s.val, Real.exp (-α * H_arm (L₁[k.val]'(by omega)))
          ≤ Real.exp (-α * H_arm (L[s.val]'s.isLt)) / (1 - Real.exp (-α)) := hsum
        _ ≤ (2 / (1 - Real.exp (-α))) * Real.exp (-α * H_arm (L[s.val]'s.isLt)) := by
            rw [show (2 / (1 - Real.exp (-α))) * Real.exp (-α * H_arm (L[s.val]'s.isLt)) =
              2 * (Real.exp (-α * H_arm (L[s.val]'s.isLt)) / (1 - Real.exp (-α))) by ring]; linarith

/-! ## 3. Asymptotic Half-Height Threshold -/

lemma exists_log_half_threshold {C_adj : ℝ} (hCadj : 1 ≤ C_adj) :
    ∃ M₀ : ℝ, 4 ≤ M₀ ∧ ∀ m : ℝ, M₀ ≤ m → m / 2 ≤ m - 2 - C_adj * Real.log (2 + m) := by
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
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend (1 / (4 * C_adj)) (by positivity)
  refine ⟨max M₁ 8, le_trans (by norm_num) (le_max_right _ _), fun m hm => ?_⟩
  have hm8 : 8 ≤ m := le_trans (le_max_right _ _) hm
  have hlt := hM₁ m (le_trans (le_max_left _ _) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))] at hlt
  have hlog : Real.log (2 + m) ≤ m / (4 * C_adj) := by
    have := (div_le_iff₀ (by linarith : 0 < m)).mp hlt.le
    linarith [show 1 / (4 * C_adj) * m = m / (4 * C_adj) by ring]
  have hClog : C_adj * Real.log (2 + m) ≤ m / 4 := by
    calc C_adj * Real.log (2 + m) ≤ C_adj * (m / (4 * C_adj)) := mul_le_mul_of_nonneg_left hlog (by linarith)
      _ = m / 4 := by field_simp [(by linarith : C_adj ≠ 0)]
  linarith

end SmallParameterStandardMap.R22.Step2
