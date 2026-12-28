module

public import SmallParameterStandardMap.Convergence.R22.Step1a_TransferBounds

@[expose] public section

/-!
# R22 Step 1b: Discrete Connectedness & Greedy 1-Separated Deep-Block Partition

Establishes the discrete interval connectedness lemma and the greedy 1-separated deep-block
partition along an arm from a peak toward an exterior or valley (`R22` L60–68):
1. `discrete_interval_near_one_of_two`: an integer interval covered by two `R`-balls around
   `(o₁, o₂)` lies inside a single `(3 R + 1)`-ball around `o₁` or `o₂`.
2. `greedyDeepStops` and `greedyDeepStopsAux_spec` / `greedyDeepStops_one_separated`: constructs
   the greedy running-minimum stopping list with strict 1-separation of block starting heights.
3. `deep_block_estimates`: proves `M ≤ exp ((1 - 35 * κ) * m)` and single-exterior `m^{4/3}`
   window containment (`HasScaleTransferDisks`) for all sufficiently large starting heights `m`.
-/

namespace SmallParameterStandardMap.R22.Step1

open Set Real Filter
open scoped BigOperators Topology Classical

/-- **Adjacent height step bound (`R22` L51):** `|H (t + 1) - H t| ≤ C_adj * log (2 + |H t|)`. -/
theorem adj_height_bound {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {o₁ o₂ : ℤ}
    {C_s C_e K_end : ℝ} (hCs : 1 ≤ C_s) (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) :
    ∃ C_adj : ℝ, 1 ≤ C_adj ∧
      ∀ (t : ℤ),
        (DR (orb t)).det = 1 → norm2 (e t) = 1 → norm2 (e (t + 1)) = 1 →
        matApp (DR (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1) →
        eucOpNorm (DR (orb t)) ≤ C_s * (2 + (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)) ^ C_s →
        ((min (t - o₁).natAbs (t - o₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t →
        |H (t + 1) - H t| ≤ C_adj * Real.log (2 + |H t|) := by
  let q : ℕ := Nat.ceil C_s
  let B₀ : ℝ := C_e * (K_end + C_e)
  let K_const : ℝ := 2 * C_s * (2 + B₀ ^ 2) ^ q
  let C_adj : ℝ := max 1 (Real.log K_const / Real.log 2 + 2 * (q : ℝ))
  refine ⟨C_adj, le_max_left _ _, fun t hdet he1 he2 htrans hstep hend => ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (2 + |H t|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg (H t)])
  set d_t : ℝ := (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)
  have hdt_nn : 0 ≤ d_t := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB₀_ge : 1 ≤ B₀ := by dsimp [B₀]; nlinarith
  have hd_45 : d_t ^ (4 / 5 : ℝ) ≤ B₀ * (2 + |H t|) := by
    have h1 : d_t ^ (4 / 5 : ℝ) ≤ C_e * (K_end * H t + C_e) := by
      have := (div_le_iff₀ (by linarith : 0 < C_e)).mp
        (show d_t ^ (4 / 5 : ℝ) / C_e ≤ K_end * H t + C_e by linarith)
      linarith
    have h2 : K_end * H t + C_e ≤ (K_end + C_e) * (2 + |H t|) := by nlinarith [le_abs_self (H t), abs_nonneg (H t)]
    calc d_t ^ (4 / 5 : ℝ) ≤ C_e * (K_end * H t + C_e) := h1
      _ ≤ C_e * ((K_end + C_e) * (2 + |H t|)) := by gcongr
      _ = B₀ * (2 + |H t|) := by dsimp [B₀]; ring
  have hd_le : d_t ≤ B₀ ^ 2 * (2 + |H t|) ^ 2 := by
    have h54 : (d_t ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = d_t := by
      rw [← Real.rpow_mul hdt_nn]; norm_num
    rw [← h54]
    calc (d_t ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ)
        ≤ (B₀ * (2 + |H t|)) ^ (5 / 4 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hdt_nn _) hd_45 (by norm_num)
      _ ≤ (B₀ * (2 + |H t|)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg (H t)]) (by norm_num)
      _ = B₀ ^ 2 * (2 + |H t|) ^ 2 := by rw [Real.rpow_two, mul_pow]
  have hnorm_le : Real.sqrt 2 * eucOpNorm (DR (orb t)) ≤ K_const * (2 + |H t|) ^ (2 * q) := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2d : 2 + d_t ≤ (2 + B₀ ^ 2) * (2 + |H t|) ^ 2 := by nlinarith [abs_nonneg (H t)]
    have hpow : (2 + d_t) ^ C_s ≤ ((2 + B₀ ^ 2) * (2 + |H t|) ^ 2) ^ q := by
      calc (2 + d_t) ^ C_s ≤ (2 + d_t) ^ (q : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C_s)
        _ = (2 + d_t) ^ q := Real.rpow_natCast _ _
        _ ≤ ((2 + B₀ ^ 2) * (2 + |H t|) ^ 2) ^ q := pow_le_pow_left₀ (by positivity) h2d q
    calc Real.sqrt 2 * eucOpNorm (DR (orb t))
        ≤ 2 * (C_s * (2 + d_t) ^ C_s) := mul_le_mul hsqrt2 hstep (eucOpNorm_nonneg _) (by norm_num)
      _ ≤ 2 * (C_s * ((2 + B₀ ^ 2) * (2 + |H t|) ^ 2) ^ q) := by gcongr
      _ = K_const * (2 + |H t|) ^ (2 * q) := by dsimp [K_const]; rw [mul_pow, ← pow_mul]; ring
  have hK_pos : 0 < K_const := by dsimp [K_const]; positivity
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
  have hlog_le := Real.log_le_log hnorm_pos hnorm_le
  rw [Real.log_mul hK_pos.ne' (by positivity), Real.log_pow] at hlog_le
  have hK_ge1 : 1 ≤ K_const := by
    dsimp [K_const]; have : (1 : ℝ) ≤ (2 + B₀ ^ 2) ^ q := one_le_pow₀ (by nlinarith); nlinarith
  have hlogK_nn : 0 ≤ Real.log K_const := Real.log_nonneg hK_ge1
  have hterm1 : Real.log K_const ≤ (Real.log K_const / Real.log 2) * Real.log (2 + |H t|) := by
    calc Real.log K_const = (Real.log K_const / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (Real.log K_const / Real.log 2) * Real.log (2 + |H t|) :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hlogK_nn hlog2_pos.le)
  have hCadj_ge : Real.log K_const / Real.log 2 + 2 * (q : ℝ) ≤ C_adj := le_max_right _ _
  calc |H (t + 1) - H t| ≤ Real.log (Real.sqrt 2 * eucOpNorm (DR (orb t))) :=
        abs_sub_height_le_log_eucOpNorm hdet he1 he2 htrans
    _ ≤ Real.log K_const + (2 * q : ℕ) * Real.log (2 + |H t|) := hlog_le
    _ ≤ (Real.log K_const / Real.log 2 + 2 * (q : ℝ)) * Real.log (2 + |H t|) := by push_cast; linarith
    _ ≤ C_adj * Real.log (2 + |H t|) :=
        mul_le_mul_of_nonneg_right hCadj_ge (le_trans hlog2_pos.le hlog_ge)

/-- Discrete connectedness (`R22` L67): an integer interval `[t₁, t₂]` covered by two `R`-balls
around `o₁, o₂` lies entirely inside the `(3 * R + 1)`-ball around one of `o₁` or `o₂`. -/
lemma discrete_interval_near_one_of_two {t₁ t₂ o₁ o₂ : ℤ} {R : ℕ} (hle : t₁ ≤ t₂)
    (hcov : ∀ t ∈ Set.Icc t₁ t₂, min (t - o₁).natAbs (t - o₂).natAbs ≤ R) :
    (∀ t ∈ Set.Icc t₁ t₂, (t - o₁).natAbs ≤ 3 * R + 1) ∨
    (∀ t ∈ Set.Icc t₁ t₂, (t - o₂).natAbs ≤ 3 * R + 1) := by
  by_cases hclose : (o₁ - o₂).natAbs ≤ 2 * R + 1
  · left; intro t ht
    have h1 := hcov t ht
    rcases min_choice (t - o₁).natAbs (t - o₂).natAbs with heq | heq <;> rw [heq] at h1 <;> omega
  · have hsep : ∀ t ∈ Set.Icc t₁ t₂, t + 1 ∈ Set.Icc t₁ t₂ →
        ((t - o₁).natAbs ≤ R → (t + 1 - o₁).natAbs ≤ R) ∧
        ((t - o₂).natAbs ≤ R → (t + 1 - o₂).natAbs ≤ R) := by
      intro t _ ht1
      have hnext := hcov (t + 1) ht1
      constructor <;> intro hcur
      · rcases min_choice (t + 1 - o₁).natAbs (t + 1 - o₂).natAbs with heq | heq
        · rwa [heq] at hnext
        · rw [heq] at hnext; omega
      · rcases min_choice (t + 1 - o₁).natAbs (t + 1 - o₂).natAbs with heq | heq
        · rw [heq] at hnext; omega
        · rwa [heq] at hnext
    have h0 := hcov t₁ ⟨le_rfl, hle⟩
    rcases min_choice (t₁ - o₁).natAbs (t₁ - o₂).natAbs with heq | heq
    · left; rw [heq] at h0
      have hall : ∀ n : ℕ, t₁ + (n : ℤ) ≤ t₂ → (t₁ + (n : ℤ) - o₁).natAbs ≤ R := by
        intro n; induction n with
        | zero => intro _; simpa using h0
        | succ n ih =>
          intro hle'
          have hprev := ih (by omega)
          have h1 := (hsep (t₁ + (n : ℤ)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).1 hprev
          simpa [Nat.cast_add, add_assoc] using h1
      intro t ht
      have ht1 : t₁ ≤ t := ht.1; have ht2 : t ≤ t₂ := ht.2
      have h1 := hall (t - t₁).toNat (by omega)
      have heq' : t₁ + ((t - t₁).toNat : ℤ) = t := by omega
      rw [heq'] at h1; omega
    · right; rw [heq] at h0
      have hall : ∀ n : ℕ, t₁ + (n : ℤ) ≤ t₂ → (t₁ + (n : ℤ) - o₂).natAbs ≤ R := by
        intro n; induction n with
        | zero => intro _; simpa using h0
        | succ n ih =>
          intro hle'
          have hprev := ih (by omega)
          have h1 := (hsep (t₁ + (n : ℤ)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).2 hprev
          simpa [Nat.cast_add, add_assoc] using h1
      intro t ht
      have ht1 : t₁ ≤ t := ht.1; have ht2 : t ≤ t₂ := ht.2
      have h1 := hall (t - t₁).toNat (by omega)
      have heq' : t₁ + ((t - t₁).toNat : ℤ) = t := by omega
      rw [heq'] at h1; omega

/-- Greedy running-minimum deep-block boundary list on `0 .. N` stopping at first drop `> 1`
until `H u ≤ M_cut` or `u = N` (`R22` L60–61). -/
noncomputable def greedyDeepStopsAux (H : ℕ → ℝ) (N : ℕ) (M_cut : ℝ) : ℕ → ℕ → List ℕ
  | 0, u => [u]
  | fuel + 1, u =>
    if u < N ∧ M_cut < H u then
      let S := (Finset.Ioc u N).filter (fun k => H k < H u - 1)
      let v := if hS : S.Nonempty then S.min' hS else N
      u :: greedyDeepStopsAux H N M_cut fuel v
    else [u]

/-- Greedy 1-separated deep-block stops starting at `0` on `0 .. N`. -/
noncomputable def greedyDeepStops (H : ℕ → ℝ) (N : ℕ) (M_cut : ℝ) : List ℕ :=
  greedyDeepStopsAux H N M_cut N 0

/-- Complete structural specification of `greedyDeepStopsAux` (`R22` L60–66). -/
lemma greedyDeepStopsAux_spec (H : ℕ → ℝ) (N : ℕ) (M_cut : ℝ)
    (hN_min : ∀ k ≤ N, H N ≤ H k) :
    ∀ (fuel u : ℕ), u ≤ N → N - u ≤ fuel → (∀ k ≤ u, H u ≤ H k) →
      let L := greedyDeepStopsAux H N M_cut fuel u
      L ≠ [] ∧ L.head? = some u ∧
      (∀ x ∈ L, x ≤ N ∧ ∀ k ≤ x, H x ≤ H k) ∧
      (∀ r : ℕ, (hr : r + 1 < L.length) →
        let a := L[r]'(Nat.lt_of_succ_lt hr)
        let b := L[r + 1]'hr
        a < b ∧ M_cut < H a ∧ (∀ k ∈ Set.Ico a b, H a - 1 ≤ H k) ∧
        H b ≤ H a ∧ (b < N → H b < H a - 1)) ∧
      (∀ hne : L ≠ [], L.getLast hne = N ∨ H (L.getLast hne) ≤ M_cut) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu hfuel hmin
    have huN : u = N := by omega
    refine ⟨List.cons_ne_nil _ _, rfl, ?_, fun r hr => by simp [greedyDeepStopsAux] at hr, ?_⟩
    · intro x hx; simp only [greedyDeepStopsAux, List.mem_singleton] at hx; subst hx; exact ⟨hu, hmin⟩
    · intro _; left; simp [greedyDeepStopsAux, huN]
  | succ fuel ih =>
    intro u hu hfuel hmin
    by_cases hgo : u < N ∧ M_cut < H u
    · set S := (Finset.Ioc u N).filter (fun k => H k < H u - 1)
      set v := if hS : S.Nonempty then S.min' hS else N
      have huv : u < v ∧ v ≤ N := by
        dsimp [v]; split_ifs with hS
        · exact Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1
        · exact ⟨hgo.1, le_rfl⟩
      have hIco : ∀ k ∈ Set.Ico u v, H u - 1 ≤ H k := by
        intro k ⟨huk, hkv⟩
        by_cases heq : k = u
        · subst heq; linarith
        · by_contra hlt; push Not at hlt
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hlt⟩
          have hS : S.Nonempty := ⟨k, hkS⟩
          have hv_eq : v = S.min' hS := by simp [v, hS]
          have hle := Finset.min'_le S k hkS
          omega
      have hv_drop : v < N → H v < H u - 1 := by
        intro hvN
        by_cases hS : S.Nonempty
        · have hv_eq : v = S.min' hS := by simp [v, hS]
          rw [hv_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        · have hv_eq : v = N := by simp [v, hS]
          omega
      have hv_min : ∀ k ≤ v, H v ≤ H k := by
        by_cases hS : S.Nonempty
        · have hv_eq : v = S.min' hS := by simp [v, hS]
          have hHv : H v < H u - 1 := by rw [hv_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
          intro k hkv
          rcases eq_or_lt_of_le hkv with rfl | hklt
          · exact le_rfl
          · by_cases hku : k ≤ u
            · linarith [hmin k hku]
            · linarith [hIco k ⟨by omega, hklt⟩]
        · have hv_eq : v = N := by simp [v, hS]
          rw [hv_eq]; exact fun k hk => hN_min k hk
      have htail := ih v huv.2 (by omega) hv_min
      have hL_eq : greedyDeepStopsAux H N M_cut (fuel + 1) u =
          u :: greedyDeepStopsAux H N M_cut fuel v := by
        simp [greedyDeepStopsAux, hgo, S, v]
      dsimp only
      rw [hL_eq]
      refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact ⟨hu, hmin⟩
        · exact htail.2.2.1 x hxt
      · intro r hr
        cases r with
        | zero =>
          have hv_head : (greedyDeepStopsAux H N M_cut fuel v)[0]'(List.length_pos_of_ne_nil htail.1) = v := by
            have hh : (greedyDeepStopsAux H N M_cut fuel v).head? = some v := htail.2.1
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil htail.1)] at hh
            exact Option.some.inj hh
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, hv_head]
          exact ⟨huv.1, hgo.2, hIco, hv_min u huv.1.le, hv_drop⟩
        | succ r' =>
          simp only [List.getElem_cons_succ]
          exact htail.2.2.2.1 r' (by simpa [List.length_cons] using hr)
      · intro _
        simp only [List.getLast_cons htail.1]
        exact htail.2.2.2.2 htail.1
    · have hL_eq : greedyDeepStopsAux H N M_cut (fuel + 1) u = [u] := by
        simp [greedyDeepStopsAux, hgo]
      dsimp only
      rw [hL_eq]
      refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
      · intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ⟨hu, hmin⟩
      · intro r hr; simp at hr
      · intro _; simp only [List.getLast_singleton]
        by_cases huN : u = N
        · exact Or.inl huN
        · right; push Not at hgo; exact hgo (by omega)

/-- Strict 1-separation of all block starting heights in `greedyDeepStops`: for every `r₁ < r₂`
indexing deep blocks `(u_r, v_r)`, `H u_{r₂} < H u_{r₁} - (r₂ - r₁)`. -/
lemma greedyDeepStops_one_separated (H : ℕ → ℝ) (N : ℕ) (M_cut : ℝ)
    (hN_min : ∀ k ≤ N, H N ≤ H k) :
    let L := greedyDeepStops H N M_cut
    ∀ r₁ r₂ : ℕ, (hr₁ : r₁ < r₂) → (hr₂ : r₂ + 1 < L.length) →
      H (L[r₂]'(Nat.lt_of_succ_lt hr₂)) <
        H (L[r₁]'(Nat.lt_trans hr₁ (Nat.lt_of_succ_lt hr₂))) - ((r₂ - r₁ : ℕ) : ℝ) := by
  intro L r₁ r₂ hr₁ hr₂
  have hspec := greedyDeepStopsAux_spec H N M_cut hN_min N 0 (Nat.zero_le N) le_rfl (fun k hk => by
    have : k = 0 := Nat.le_zero.mp hk; subst this; exact le_rfl)
  have hstep : ∀ r : ℕ, (hr : r + 2 < L.length) →
      H (L[r + 1]'(Nat.lt_of_succ_lt hr)) < H (L[r]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr))) - 1 := by
    intro r hr
    have h1 := hspec.2.2.2.1 r (Nat.lt_of_succ_lt hr)
    have h2 := hspec.2.2.2.1 (r + 1) hr
    have hltN : L[r + 1]'(Nat.lt_of_succ_lt hr) < N :=
      lt_of_lt_of_le h2.1 (hspec.2.2.1 _ (List.getElem_mem hr)).1
    exact h1.2.2.2.2 hltN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hr₁
  induction d with
  | zero =>
    simpa [Nat.add_sub_cancel_left] using hstep r₁ hr₂
  | succ d ih =>
    have hprev := ih (by omega) (Nat.lt_of_succ_lt hr₂)
    have hnext := hstep (r₁ + d + 1) (by simpa [add_assoc] using hr₂)
    have hsub : ((r₁ + d + 1 + 1 - r₁ : ℕ) : ℝ) = ((r₁ + d + 1 - r₁ : ℕ) : ℝ) + 1 := by
      have : r₁ + d + 1 + 1 - r₁ = (r₁ + d + 1 - r₁) + 1 := by omega
      rw [this]; push_cast; ring
    have hidx : r₁ + (d + 1) + 1 = r₁ + d + 1 + 1 := by omega
    simp only [hidx]
    rw [hsub]; linarith

/-- **Deep-block transfer and `m^{4/3}` single-exterior window theorem (`R22` L62–67):**
For `1 ≤ lam < 2` and `κ = (2 - lam) / 1000`, there exists a threshold `M_cut_0 ≥ 2` such that on
any deep block with starting height `m ≥ M_cut_0` and ending height `m' ∈ [m - 2 - C_adj log(2+m), m]`:
1. `C_tr * (2 + |m'|) ^ C_tr * exp (m + H_k - 2 * m') ≤ exp ((1 - 35 * κ) * m)` whenever
   `H_k ≤ (2 - (2 - lam) / 24) * m + C_sh`,
2. `3 * (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4) + 1 ≤ m ^ (4 / 3)`. -/
theorem deep_block_estimates
    {C_e K_end C_tr C_adj C_sh lam : ℝ}
    (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) (hCtr : 1 ≤ C_tr) (hCadj : 1 ≤ C_adj)
    (hCsh : 0 ≤ C_sh) (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) :
    let κ : ℝ := (2 - lam) / 1000
    ∃ M_cut_0 : ℝ, 2 ≤ M_cut_0 ∧
      ∀ {m m' : ℝ}, M_cut_0 ≤ m → m - 2 - C_adj * Real.log (2 + m) ≤ m' → m' ≤ m →
        (∀ H_k : ℝ, H_k ≤ (2 - (2 - lam) / 24) * m + C_sh →
          C_tr * (2 + |m'|) ^ C_tr * Real.exp (m + H_k - 2 * m') ≤ Real.exp ((1 - 35 * κ) * m)) ∧
        (3 * (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ) + 1 ≤
          m ^ (4 / 3 : ℝ)) := by
  intro κ
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hgap_pos : 0 < (2 - lam) / 24 - 35 * κ := by dsimp [κ]; linarith
  have hlog_small : ∀ ε > 0, ∃ M ≥ (2 : ℝ), ∀ m ≥ M, Real.log (2 + m) ≤ ε * m := by
    intro ε hε
    have htend : Filter.Tendsto (fun m : ℝ => Real.log (2 + m) / m) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := h1.comp (Filter.tendsto_atTop_add_const_left Filter.atTop (2 : ℝ) Filter.tendsto_id)
      have h3 : Filter.Tendsto (fun m : ℝ => (2 + m) / m) Filter.atTop (nhds 1) := by
        have : ∀ᶠ m : ℝ in Filter.atTop, (2 + m) / m = 2 / m + 1 := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm; field_simp [hm.ne']
        refine Filter.Tendsto.congr' (this.mono fun _ h => h.symm) ?_
        simpa using (tendsto_const_nhds.div_atTop Filter.tendsto_id).add (tendsto_const_nhds (x := (1 : ℝ)))
      have h4 := h2.mul h3
      rw [zero_mul] at h4
      refine h4.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
      simp only [Function.comp_def, id_eq]
      have h2m : 2 + m ≠ 0 := by linarith
      field_simp [h2m, hm.ne']
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M₀, hM₀⟩ := htend ε hε
    refine ⟨max M₀ 2, le_max_right _ _, fun m hm => ?_⟩
    have hm_pos : 0 < m := by linarith [le_max_right M₀ 2]
    have hlt := hM₀ m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hm_pos.le)] at hlt
    exact (div_le_iff₀ hm_pos).mp hlt.le
  let ε₁ : ℝ := ((2 - lam) / 24 - 35 * κ) / (4 * C_tr + 4 * C_adj + 2)
  have hε₁_pos : 0 < ε₁ := div_pos hgap_pos (by linarith)
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := hlog_small ε₁ hε₁_pos
  let K_w : ℝ := 4 * (C_e * (K_end * (2 + C_sh) + C_e)) ^ (5 / 4 : ℝ) + 1
  have hKw_pos : 0 < K_w := by dsimp [K_w]; positivity
  let M₂ : ℝ := max 2 (K_w ^ 12)
  let M₃ : ℝ := max (max M₁ M₂) ((Real.log C_tr + C_sh + 4) / (((2 - lam) / 24 - 35 * κ) / 4) + 10)
  refine ⟨max M₃ (4 * C_adj / ε₁ + 10), by
    have : 2 ≤ M₂ := le_max_left _ _
    have : M₂ ≤ M₃ := le_trans (le_max_right M₁ M₂) (le_max_left _ _)
    linarith [le_max_left M₃ (4 * C_adj / ε₁ + 10)], ?_⟩
  intro m m' hm hm'_lo hm'_hi
  have hm2 : 2 ≤ m := by
    have : 2 ≤ M₂ := le_max_left _ _
    have : M₂ ≤ M₃ := le_trans (le_max_right M₁ M₂) (le_max_left _ _)
    linarith [le_max_left M₃ (4 * C_adj / ε₁ + 10)]
  have hmM₁ : M₁ ≤ m := le_trans (le_trans (le_max_left M₁ M₂) (le_max_left _ _)) (le_trans (le_max_left _ _) hm)
  have hmM₂ : M₂ ≤ m := le_trans (le_trans (le_max_right M₁ M₂) (le_max_left _ _)) (le_trans (le_max_left _ _) hm)
  have hlog_m : Real.log (2 + m) ≤ ε₁ * m := hM₁ m hmM₁
  have hm10 : 10 ≤ m := by
    have hdiv_nn : 0 ≤ 4 * C_adj / ε₁ := div_nonneg (by linarith) hε₁_pos.le
    linarith [le_max_right M₃ (4 * C_adj / ε₁ + 10)]
  have hm'_pos : 0 ≤ m' := by
    have h1 : C_adj * Real.log (2 + m) ≤ C_adj * ε₁ * m := by nlinarith
    have h2 : C_adj * ε₁ ≤ 1 / 4 := by
      dsimp [ε₁]
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 4 * C_tr + 4 * C_adj + 2)]
      have : (2 - lam) / 24 - 35 * κ < 1 := by dsimp [κ]; linarith
      nlinarith
    nlinarith
  have habs_m' : |m'| ≤ m := by rw [abs_of_nonneg hm'_pos]; exact hm'_hi
  constructor
  · intro H_k hHk
    have hlog_lhs : Real.log (C_tr * (2 + |m'|) ^ C_tr * Real.exp (m + H_k - 2 * m')) ≤ (1 - 35 * κ) * m := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by linarith) (by positivity), Real.log_rpow (by linarith [abs_nonneg m']),
        Real.log_exp]
      have hlog_m' : Real.log (2 + |m'|) ≤ Real.log (2 + m) :=
        Real.log_le_log (by linarith [abs_nonneg m']) (by linarith)
      have hconst_le : Real.log C_tr + C_sh + 4 ≤ (((2 - lam) / 24 - 35 * κ) / 4) * m := by
        have hm3 : (Real.log C_tr + C_sh + 4) / (((2 - lam) / 24 - 35 * κ) / 4) + 10 ≤ m :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
        have hpos4 : 0 < ((2 - lam) / 24 - 35 * κ) / 4 := by linarith
        have h1 := (div_le_iff₀ hpos4).mp
          (show (Real.log C_tr + C_sh + 4) / (((2 - lam) / 24 - 35 * κ) / 4) ≤ m by linarith)
        linarith
      have hlog_term : (C_tr + 2 * C_adj) * Real.log (2 + m) ≤ (((2 - lam) / 24 - 35 * κ) / 2) * m := by
        have hmul_le : (C_tr + 2 * C_adj) * ε₁ ≤ ((2 - lam) / 24 - 35 * κ) / 2 := by
          dsimp [ε₁]
          rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith
        nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + m)]
      have hC_log : C_tr * Real.log (2 + |m'|) ≤ C_tr * Real.log (2 + m) :=
        mul_le_mul_of_nonneg_left hlog_m' (by linarith)
      have hrem : m + H_k - 2 * m' ≤ (1 - (2 - lam) / 24) * m + C_sh + 4 + 2 * C_adj * Real.log (2 + m) := by
        linarith [hHk, hm'_lo]
      have hgap_m : (1 - (2 - lam) / 24) * m + (((2 - lam) / 24 - 35 * κ) / 4) * m +
          (((2 - lam) / 24 - 35 * κ) / 2) * m ≤ (1 - 35 * κ) * m := by nlinarith
      linarith
    have hpos_lhs : 0 < C_tr * (2 + |m'|) ^ C_tr * Real.exp (m + H_k - 2 * m') := by positivity
    rw [← Real.exp_log hpos_lhs]
    exact Real.exp_le_exp.mpr hlog_lhs
  · have hlin_le : C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e) ≤
        C_e * (K_end * (2 + C_sh) + C_e) * m := by
      have h1 : (2 - (2 - lam) / 24) * m + C_sh ≤ (2 + C_sh) * m := by nlinarith
      have h2 : K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e ≤ (K_end * (2 + C_sh) + C_e) * m := by
        nlinarith
      nlinarith
    have hbase_nn : 0 ≤ C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e) := by
      have h1 : 0 ≤ (2 - (2 - lam) / 24) * m + C_sh := by nlinarith
      have h2 : 0 ≤ K_end * ((2 - (2 - lam) / 24) * m + C_sh) := mul_nonneg (by linarith) h1
      exact mul_nonneg (by linarith) (by linarith)
    have h54 : (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ) ≤
        (C_e * (K_end * (2 + C_sh) + C_e)) ^ (5 / 4 : ℝ) * m ^ (5 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow hbase_nn hlin_le (by norm_num)
    have hm12 : K_w ≤ m ^ (1 / 12 : ℝ) := by
      have hmK : K_w ^ (12 : ℝ) ≤ m := by
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact le_trans (le_max_right 2 (K_w ^ 12)) hmM₂
      have h1 : (K_w ^ (12 : ℝ)) ^ (1 / 12 : ℝ) = K_w := by
        rw [← Real.rpow_mul hKw_pos.le]; norm_num
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) hmK (by norm_num)
    have hprod : m ^ (1 / 12 : ℝ) * m ^ (5 / 4 : ℝ) = m ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hm54_ge1 : (1 : ℝ) ≤ m ^ (5 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc 3 * (C_e * (K_end * ((2 - (2 - lam) / 24) * m + C_sh) + C_e)) ^ (5 / 4 : ℝ) + 1
        ≤ 3 * ((C_e * (K_end * (2 + C_sh) + C_e)) ^ (5 / 4 : ℝ) * m ^ (5 / 4 : ℝ)) + 1 * m ^ (5 / 4 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left h54 (by norm_num)) (by linarith)
      _ ≤ K_w * m ^ (5 / 4 : ℝ) := by
          have hcoef : 3 * (C_e * (K_end * (2 + C_sh) + C_e)) ^ (5 / 4 : ℝ) + 1 ≤ K_w := by
            dsimp [K_w]
            linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ C_e * (K_end * (2 + C_sh) + C_e)) (5 / 4 : ℝ)]
          calc 3 * ((C_e * (K_end * (2 + C_sh) + C_e)) ^ (5 / 4 : ℝ) * m ^ (5 / 4 : ℝ)) + 1 * m ^ (5 / 4 : ℝ)
              = (3 * (C_e * (K_end * (2 + C_sh) + C_e)) ^ (5 / 4 : ℝ) + 1) * m ^ (5 / 4 : ℝ) := by ring
            _ ≤ K_w * m ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_right hcoef (by linarith)
      _ ≤ m ^ (1 / 12 : ℝ) * m ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_right hm12 (by linarith)
      _ = m ^ (4 / 3 : ℝ) := hprod

end SmallParameterStandardMap.R22.Step1
