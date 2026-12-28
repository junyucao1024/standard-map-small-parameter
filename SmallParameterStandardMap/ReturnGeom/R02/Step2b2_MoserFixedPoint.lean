module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2b1_MoserMultiplier

@[expose] public section

/-!
# `R02` Stage 2b2: Uniform Moser Saddle Normal Form Contraction (`R02` Sec 3)

Proves the uniform `h`-independent Banach contraction for Moser's saddle normal form (`R02` Sec 3,
lines 146–158): given order-`≥ 2` 2-variable series `P₁, P₂` with `s2Norm R Pᵢ ≤ M_P` (`R > 0`),
there exists a fixed radius `r > 0` (independent of `h ∈ (0, 1/2]`) such that for every
`h ∈ (0, 1/2]` there exist `U₁, U₂` (`HasOrderGe 2`, `s2Norm r U₁ + s2Norm r U₂ ≤ r^(3/2)`,
`s2Group 1 U₁ = 0`, `s2Group (-1) U₂ = 0`) and an `I`-series `zA` (`s2Norm r zA ≤ 1/8`,
`zA (0, 0) = 0`) solving the conjugacy equation `(D + h P) ∘ Φ = Φ ∘ σ_h` identically in
component 1 and up to a pure `l = -1` discrepancy `(0, v B(I))` in component 2.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric
open scoped Topology BigOperators

/-! ## 1. Order-2 helper lemmas for `s2Mul`, `s2Comp2`, and `s2Group` -/

lemma hasOrderGe_mul {d₁ d₂ : ℕ} {a b : ℕ × ℕ → ℂ}
    (ha : HasOrderGe d₁ a) (hb : HasOrderGe d₂ b) : HasOrderGe (d₁ + d₂) (s2Mul a b) := by
  rintro ⟨m, n⟩ hlt; unfold s2Mul
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases h1 : i + j < d₁
  · rw [ha (i, j) h1, zero_mul]
  · have h2 : (m - i) + (n - j) < d₂ := by omega
    rw [hb (m - i, n - j) h2, mul_zero]

lemma hasOrderGe_one_pow {a : ℕ × ℕ → ℂ} (ha : HasOrderGe 1 a) (k : ℕ) :
    HasOrderGe k (s2Pow a k) := by
  induction k with
  | zero => intro _ hlt; omega
  | succ k ih => exact hasOrderGe_mul ih ha

lemma hasOrderGe_comp2 {d : ℕ} {P f g : ℕ × ℕ → ℂ}
    (hP : HasOrderGe d P) (hf : HasOrderGe 1 f) (hg : HasOrderGe 1 g) :
    HasOrderGe d (s2Comp2 P f g) := by
  intro p hlt; unfold s2Comp2
  have hz : ∀ q : ℕ × ℕ, P q * s2Mul (s2Pow f q.1) (s2Pow g q.2) p = 0 := by
    intro q
    by_cases hq : q.1 + q.2 < d
    · rw [hP q hq, zero_mul]
    · have hord := hasOrderGe_mul (hasOrderGe_one_pow hf q.1) (hasOrderGe_one_pow hg q.2)
      rw [hord p (by omega), mul_zero]
  simp_rw [hz, tsum_zero]

lemma s2Mul_iSeries_group {l : ℤ} {a c : ℕ × ℕ → ℂ} (ha : IsISeries a) :
    s2Group l (s2Mul a (s2Group l c)) = s2Mul a (s2Group l c) := by
  funext ⟨m, n⟩; unfold s2Group
  split_ifs with h
  · rfl
  · symm; unfold s2Mul
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : ((m - i : ℕ) : ℤ) - ((n - i : ℕ) : ℤ) ≠ l := by omega
      simp [hne]
    · rw [ha (i, j) hij, zero_mul]

/-- Sharp `O(ρ / R²)` Lipschitz bound for `s2Comp2 P f g` when `P` has order `≥ 2` and `ρ ≤ R / 2`. -/
theorem s2Comp2_lipschitz_order2 {r ρ R : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hR : 0 < R) (hρR : ρ ≤ R / 2)
    {P f₁ g₁ f₂ g₂ : ℕ × ℕ → ℂ} (hP : HasS2Norm R P) (hord : HasOrderGe 2 P)
    (hf₁ : HasS2Norm r f₁) (hg₁ : HasS2Norm r g₁) (hf₂ : HasS2Norm r f₂) (hg₂ : HasS2Norm r g₂)
    (h1f : s2Norm r f₁ ≤ ρ) (h1g : s2Norm r g₁ ≤ ρ) (h2f : s2Norm r f₂ ≤ ρ) (h2g : s2Norm r g₂ ≤ ρ) :
    s2Norm r (s2Comp2 P f₁ g₁ - s2Comp2 P f₂ g₂) ≤
      (4 * ρ / R ^ 2) * s2Norm R P * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) := by
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let d : ℕ → ℕ × ℕ → ℂ := fun k =>
    P (e k) • (s2Mul (s2Pow f₁ (e k).1) (s2Pow g₁ (e k).2) - s2Mul (s2Pow f₂ (e k).1) (s2Pow g₂ (e k).2))
  have hpow2_all : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      push_cast at ih ⊢; rw [pow_succ]; linarith
  have hscalar : ∀ N : ℕ, 2 ≤ N → (N : ℝ) * ρ ^ (N - 1) ≤ (4 * ρ / R ^ 2) * R ^ N := by
    intro N hN
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    have hpow2 : ((k + 2 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ k := hpow2_all k
    have hrat : (ρ / R) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (div_nonneg hρ hR.le) ((div_le_iff₀ hR).mpr (by linarith)) k
    have h1 : ((k + 2 : ℕ) : ℝ) * (ρ / R) ^ k ≤ 4 := by
      calc ((k + 2 : ℕ) : ℝ) * (ρ / R) ^ k ≤ (4 * (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul hpow2 hrat (pow_nonneg (div_nonneg hρ hR.le) k) (by positivity)
        _ = 4 * ((2 : ℝ) * (1 / 2 : ℝ)) ^ k := by rw [mul_pow]; ring
        _ = 4 := by norm_num
    have hexp : k + 2 - 1 = k + 1 := by omega
    rw [hexp, pow_succ]
    have hR2 : 4 * ρ / R ^ 2 * R ^ (k + 2) = 4 * ρ * R ^ k := by
      rw [pow_add]; field_simp [hR.ne']
    rw [hR2]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hR.le k)) hρ
    have hlhs : ((k + 2 : ℕ) : ℝ) * (ρ / R) ^ k * R ^ k * ρ = ((k + 2 : ℕ) : ℝ) * (ρ ^ k * ρ) := by
      rw [mul_assoc ((k + 2 : ℕ) : ℝ), div_pow, div_mul_cancel₀ _ (pow_ne_zero k hR.ne')]; ring
    have hrhs : 4 * R ^ k * ρ = 4 * ρ * R ^ k := by ring
    rw [hlhs, hrhs] at hmul; exact hmul
  have hq_bd : ∀ q : ℕ × ℕ,
      s2Norm r (s2Mul (s2Pow f₁ q.1) (s2Pow g₁ q.2) - s2Mul (s2Pow f₂ q.1) (s2Pow g₂ q.2)) ≤
        ((q.1 + q.2 : ℕ) : ℝ) * ρ ^ (q.1 + q.2 - 1) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) := by
    rintro ⟨m, n⟩
    have hrew : s2Mul (s2Pow f₁ m) (s2Pow g₁ n) - s2Mul (s2Pow f₂ m) (s2Pow g₂ n) =
        s2Mul (s2Pow f₁ m - s2Pow f₂ m) (s2Pow g₁ n) + s2Mul (s2Pow f₂ m) (s2Pow g₁ n - s2Pow g₂ n) := by
      rw [s2Mul_sub_left, s2Mul_sub_right]; abel
    rw [hrew]
    have hp1f := hasS2Norm_pow_and_le hr.le hf₁ m
    have hp2f := hasS2Norm_pow_and_le hr.le hf₂ m
    have hp1g := hasS2Norm_pow_and_le hr.le hg₁ n
    have hp2g := hasS2Norm_pow_and_le hr.le hg₂ n
    have hma := hasS2Norm_mul_and_le hr.le (hasS2Norm_sub hr.le hp1f.1 hp2f.1) hp1g.1
    have hmb := hasS2Norm_mul_and_le hr.le hp2f.1 (hasS2Norm_sub hr.le hp1g.1 hp2g.1)
    have hA : s2Norm r (s2Mul (s2Pow f₁ m - s2Pow f₂ m) (s2Pow g₁ n)) ≤
        (m : ℝ) * ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂) := by
      cases m with
      | zero =>
        have hz : s2Mul (s2Pow f₁ 0 - s2Pow f₂ 0) (s2Pow g₁ n) = 0 := by
          funext ⟨i, j⟩; unfold s2Mul s2Pow; simp
        simp [hz, s2Norm_zero]
      | succ m' =>
        have h1 := s2Pow_sub_bound hr.le hf₁ hf₂ h1f h2f (m' + 1)
        have h2 := hp1g.2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le g₁) h1g n)
        have hexp : m' + n = m' + 1 + n - 1 := by omega
        calc _ ≤ s2Norm r (s2Pow f₁ (m' + 1) - s2Pow f₂ (m' + 1)) * s2Norm r (s2Pow g₁ n) := hma.2
          _ ≤ (((m' + 1 : ℕ) : ℝ) * ρ ^ m' * s2Norm r (f₁ - f₂)) * ρ ^ n :=
              mul_le_mul h1 h2 (s2Norm_nonneg hr.le _)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ _)) (s2Norm_nonneg hr.le _))
          _ = ((m' + 1 : ℕ) : ℝ) * ρ ^ (m' + 1 + n - 1) * s2Norm r (f₁ - f₂) := by rw [← hexp, pow_add]; ring
    have hB : s2Norm r (s2Mul (s2Pow f₂ m) (s2Pow g₁ n - s2Pow g₂ n)) ≤
        (n : ℝ) * ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂) := by
      cases n with
      | zero =>
        have hz : s2Mul (s2Pow f₂ m) (s2Pow g₁ 0 - s2Pow g₂ 0) = 0 := by
          funext ⟨i, j⟩; unfold s2Mul s2Pow; simp
        simp [hz, s2Norm_zero]
      | succ n' =>
        have h1 := s2Pow_sub_bound hr.le hg₁ hg₂ h1g h2g (n' + 1)
        have h2 := hp2f.2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le f₂) h2f m)
        have hexp : m + n' = m + (n' + 1) - 1 := by omega
        calc _ ≤ s2Norm r (s2Pow f₂ m) * s2Norm r (s2Pow g₁ (n' + 1) - s2Pow g₂ (n' + 1)) := hmb.2
          _ ≤ ρ ^ m * (((n' + 1 : ℕ) : ℝ) * ρ ^ n' * s2Norm r (g₁ - g₂)) :=
              mul_le_mul h2 h1 (s2Norm_nonneg hr.le _) (pow_nonneg hρ _)
          _ = ((n' + 1 : ℕ) : ℝ) * ρ ^ (m + (n' + 1) - 1) * s2Norm r (g₁ - g₂) := by rw [← hexp, pow_add]; ring
    have hadd := s2Norm_add_le hr.le hma.1 hmb.1
    have hmn1 : (m : ℝ) * ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂) ≤
        ((m + n : ℕ) : ℝ) * ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂) := by
      have hm_le : (m : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m n
      have hA0 : 0 ≤ ρ ^ (m + n - 1) * s2Norm r (f₁ - f₂) := mul_nonneg (pow_nonneg hρ _) (s2Norm_nonneg hr.le _)
      have := mul_le_mul_of_nonneg_right hm_le hA0; linarith
    have hmn2 : (n : ℝ) * ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂) ≤
        ((m + n : ℕ) : ℝ) * ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂) := by
      have hn_le : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n m
      have hB0 : 0 ≤ ρ ^ (m + n - 1) * s2Norm r (g₁ - g₂) := mul_nonneg (pow_nonneg hρ _) (s2Norm_nonneg hr.le _)
      have := mul_le_mul_of_nonneg_right hn_le hB0; linarith
    linarith
  have hd : ∀ k, HasS2Norm r (d k) := fun k =>
    hasS2Norm_smul _ (hasS2Norm_sub hr.le
      (hasS2Norm_mul_and_le hr.le (hasS2Norm_pow_and_le hr.le hf₁ _).1 (hasS2Norm_pow_and_le hr.le hg₁ _).1).1
      (hasS2Norm_mul_and_le hr.le (hasS2Norm_pow_and_le hr.le hf₂ _).1 (hasS2Norm_pow_and_le hr.le hg₂ _).1).1)
  have hd_le : ∀ k, s2Norm r (d k) ≤
      (4 * ρ / R ^ 2) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) *
        (‖P (e k)‖ * R ^ ((e k).1 + (e k).2)) := fun k => by
    rw [s2Norm_smul]
    by_cases hlt : (e k).1 + (e k).2 < 2
    · rw [hord (e k) hlt, norm_zero, zero_mul, zero_mul, mul_zero]
    · push Not at hlt
      have h1 := hq_bd (e k)
      have h2 := hscalar ((e k).1 + (e k).2) hlt
      have hnn : 0 ≤ s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂) := add_nonneg (s2Norm_nonneg hr.le _) (s2Norm_nonneg hr.le _)
      have h3 := mul_le_mul_of_nonneg_right h2 hnn
      calc ‖P (e k)‖ * s2Norm r _ ≤ ‖P (e k)‖ * ((4 * ρ / R ^ 2) * R ^ ((e k).1 + (e k).2) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂))) :=
            mul_le_mul_of_nonneg_left (h1.trans h3) (norm_nonneg _)
        _ = (4 * ρ / R ^ 2) * (s2Norm r (f₁ - f₂) + s2Norm r (g₁ - g₂)) * (‖P (e k)‖ * R ^ ((e k).1 + (e k).2)) := by ring
  have hsum_e : Summable (fun k => ‖P (e k)‖ * R ^ ((e k).1 + (e k).2)) :=
    (e.summable_iff (f := fun q : ℕ × ℕ => ‖P q‖ * R ^ (q.1 + q.2))).mpr hP
  have hsum_d : Summable (fun k => s2Norm r (d k)) :=
    Summable.of_nonneg_of_le (fun k => s2Norm_nonneg hr.le (d k)) hd_le (hsum_e.mul_left _)
  obtain ⟨_, _, hle, _⟩ := hasS2Norm_tsum_and_le hr hd hsum_d
  have hdiff_eq : s2Comp2 P f₁ g₁ - s2Comp2 P f₂ g₂ = fun p => ∑' k, d k p := by
    funext p
    have hPρ : HasS2Norm ρ P := hasS2Norm_mono hρ (by linarith) hP
    have hterm_s : ∀ f g, HasS2Norm r f → HasS2Norm r g → s2Norm r f ≤ ρ → s2Norm r g ≤ ρ →
        Summable (fun q : ℕ × ℕ => P q * s2Mul (s2Pow f q.1) (s2Pow g q.2) p) := by
      intro f g hf hg hfl hgl
      have hrp : 0 < r ^ (p.1 + p.2) := pow_pos hr _
      refine Summable.of_norm_bounded (hPρ.mul_right (r ^ (p.1 + p.2))⁻¹) fun q => ?_
      rw [norm_mul]
      have hm := hasS2Norm_mul_and_le hr.le (hasS2Norm_pow_and_le hr.le hf q.1).1 (hasS2Norm_pow_and_le hr.le hg q.2).1
      have hc := (le_mul_inv_iff₀ hrp).mpr (norm_coeff_mul_pow_le hr.le hm.1 p)
      have h1 := (hasS2Norm_pow_and_le hr.le hf q.1).2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le f) hfl _)
      have h2 := (hasS2Norm_pow_and_le hr.le hg q.2).2.trans (pow_le_pow_left₀ (s2Norm_nonneg hr.le g) hgl _)
      have hprod : s2Norm r (s2Mul (s2Pow f q.1) (s2Pow g q.2)) ≤ ρ ^ (q.1 + q.2) := by
        rw [pow_add]; exact hm.2.trans (mul_le_mul h1 h2 (s2Norm_nonneg hr.le _) (pow_nonneg hρ _))
      calc ‖P q‖ * ‖s2Mul (s2Pow f q.1) (s2Pow g q.2) p‖
          ≤ ‖P q‖ * (ρ ^ (q.1 + q.2) * (r ^ (p.1 + p.2))⁻¹) :=
            mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hprod (by positivity))) (norm_nonneg _)
        _ = ‖P q‖ * ρ ^ (q.1 + q.2) * (r ^ (p.1 + p.2))⁻¹ := by ring
    dsimp only [Pi.sub_apply, s2Comp2, d, Pi.smul_apply, smul_eq_mul]
    rw [← (hterm_s f₁ g₁ hf₁ hg₁ h1f h1g).tsum_sub (hterm_s f₂ g₂ hf₂ hg₂ h2f h2g)]
    symm
    convert e.tsum_eq (fun q : ℕ × ℕ => P q * (s2Mul (s2Pow f₁ q.1) (s2Pow g₁ q.2) p -
        s2Mul (s2Pow f₂ q.1) (s2Pow g₂ q.2) p)) using 2
    funext q; ring
  rw [hdiff_eq]
  refine hle.trans ((hsum_d.tsum_le_tsum hd_le (hsum_e.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, e.tsum_eq (fun q : ℕ × ℕ => ‖P q‖ * R ^ (q.1 + q.2))]
  unfold s2Norm; ring

/-! ## 2. The Moser update operator and its uniform contraction -/

/-- Frequency shift `zA(U) = A(I) - 1 = h⁻¹ log(1 + h e^{-h} Q_{1,1}/u)`. -/
noncomputable def moserZA (h : ℝ) (P₁ : ℕ × ℕ → ℂ) (U : (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)) : ℕ × ℕ → ℂ :=
  s2Comp1 (logShiftCoeff h) (s2DivU (s2Comp2 P₁ (s2U + U.1) (s2V + U.2)))

/-- Single-component nonresonant Moser update `U'_{b', l} = h Q_{b', l} / (e^{h l A} - e^{h δ})` for `l ≠ δ`,
and `0` for `l = δ`. -/
noncomputable def moserCompUpdate (h : ℝ) (δ : ℤ) (zA Q : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  let l : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
  if l = δ then 0 else s2Mul (s2Comp1 (moserMultCoeff h l δ) zA) (s2Group l Q) p

/-- Full two-component Moser update operator `U ↦ (U₁', U₂')` (`R02` Sec 3, line 153). -/
noncomputable def moserUpdate (h : ℝ) (P₁ P₂ : ℕ × ℕ → ℂ)
    (U : (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)) : (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ) :=
  let Q₁ := s2Comp2 P₁ (s2U + U.1) (s2V + U.2)
  let Q₂ := s2Comp2 P₂ (s2U + U.1) (s2V + U.2)
  let zA := s2Comp1 (logShiftCoeff h) (s2DivU Q₁)
  (moserCompUpdate h 1 zA Q₁, moserCompUpdate h (-1) zA Q₂)

lemma s2Group_moserCompUpdate (h : ℝ) (δ l : ℤ) (zA Q : ℕ × ℕ → ℂ) :
    s2Group l (moserCompUpdate h δ zA Q) =
      if l = δ then 0 else s2Group l (s2Mul (s2Comp1 (moserMultCoeff h l δ) zA) (s2Group l Q)) := by
  funext p
  by_cases hpl : (p.1 : ℤ) - (p.2 : ℤ) = l
  · subst hpl
    by_cases hld : (p.1 : ℤ) - (p.2 : ℤ) = δ
    · simp only [s2Group, moserCompUpdate, hld, ↓reduceIte, Pi.zero_apply]
    · simp only [s2Group, moserCompUpdate, hld, ↓reduceIte]
  · by_cases hld : l = δ
    · subst hld; simp only [s2Group, hpl, ↓reduceIte, Pi.zero_apply]
    · simp only [s2Group, hpl, hld, ↓reduceIte]

lemma moserCompUpdate_hasOrderGe2 {h : ℝ} {δ : ℤ} {zA Q : ℕ × ℕ → ℂ} (hQ : HasOrderGe 2 Q) :
    HasOrderGe 2 (moserCompUpdate h δ zA Q) := by
  intro p hlt; unfold moserCompUpdate; dsimp only
  split_ifs
  · rfl
  · have hord_g : HasOrderGe 2 (s2Group ((p.1 : ℤ) - (p.2 : ℤ)) Q) := fun q hq => by
      unfold s2Group; split_ifs; exact hQ q hq; rfl
    exact hasOrderGe_mul (d₁ := 0) (d₂ := 2) (fun _ h => by omega) hord_g p (by omega)

lemma moserCompUpdate_norm_le {r h : ℝ} {δ : ℤ} (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hδ : δ = 1 ∨ δ = -1) {zA Q : ℕ × ℕ → ℂ}
    (hzA : HasS2Norm r zA) (hzA_le : s2Norm r zA ≤ 1 / 8) (hQ : HasS2Norm r Q) :
    HasS2Norm r (moserCompUpdate h δ zA Q) ∧
    s2Norm r (moserCompUpdate h δ zA Q) ≤ 16 * s2Norm r Q := by
  -- Bound each `l`-fiber by `16 * s2Norm r (s2Group l Q)` and sum over `l : ℤ`
  have hfib : ∀ l : ℤ, HasS2Norm r (s2Group l (moserCompUpdate h δ zA Q)) ∧
      s2Norm r (s2Group l (moserCompUpdate h δ zA Q)) ≤ 16 * s2Norm r (s2Group l Q) := by
    intro l
    rw [s2Group_moserCompUpdate]
    by_cases hld : l = δ
    · subst hld; simp only [↓reduceIte, hasS2Norm_zero, s2Norm_zero, true_and]
      exact mul_nonneg (by norm_num) (s2Norm_nonneg hr.le _)
    · simp only [hld, ↓reduceIte]
      have hM := moserMult_s2Comp1_spec hr hh0 hh1 hδ hld hzA hzA_le
      have hQl := hasS2Norm_group hr.le hQ l
      have hmul := hasS2Norm_mul_and_le hr.le hM.1 hQl
      refine ⟨hasS2Norm_group hr.le hmul.1 l, ?_⟩
      calc s2Norm r (s2Group l (s2Mul (s2Comp1 (moserMultCoeff h l δ) zA) (s2Group l Q)))
          ≤ s2Norm r (s2Mul (s2Comp1 (moserMultCoeff h l δ) zA) (s2Group l Q)) := s2Norm_group_le hr.le hmul.1 l
        _ ≤ s2Norm r (s2Comp1 (moserMultCoeff h l δ) zA) * s2Norm r (s2Group l Q) := hmul.2
        _ ≤ 16 * s2Norm r (s2Group l Q) := mul_le_mul_of_nonneg_right hM.2.1 (s2Norm_nonneg hr.le _)
  -- Reassemble from fibers via `Equiv.sigmaFiberEquiv`
  have hQ_grp := s2Norm_tsum_groups hQ
  let e : (Σ l : ℤ, { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l }) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
  have hfac : ∀ l : ℤ, Summable (fun p : { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l } =>
      ‖moserCompUpdate h δ zA Q p.1‖ * r ^ (p.1.1 + p.1.2)) := fun l => by
    have h1 := (hfib l).1
    refine (h1.subtype _).congr fun ⟨p, hp⟩ => ?_
    have hp' : (p.1 : ℤ) - (p.2 : ℤ) = l := hp
    simp [s2Group, hp']
  have hfib_eq : ∀ l : ℤ, ∑' p : { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l },
      ‖moserCompUpdate h δ zA Q p.1‖ * r ^ (p.1.1 + p.1.2) =
      s2Norm r (s2Group l (moserCompUpdate h δ zA Q)) := fun l => by
    unfold s2Norm s2Group
    rw [← tsum_subtype_eq_of_support_subset (s := { p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = l })]
    · congr 1; funext ⟨p, hp⟩; have hp' : (p.1 : ℤ) - (p.2 : ℤ) = l := hp; simp [hp']
    · intro p hp; simp only [Function.mem_support, ne_eq] at hp
      change (p.1 : ℤ) - (p.2 : ℤ) = l; by_contra hne; simp [hne] at hp
  have houter : Summable (fun l : ℤ => ∑' p : { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l },
      ‖moserCompUpdate h δ zA Q p.1‖ * r ^ (p.1.1 + p.1.2)) := by
    simp_rw [hfib_eq]
    exact Summable.of_nonneg_of_le (fun l => s2Norm_nonneg hr.le _) (fun l => (hfib l).2) (hQ_grp.1.mul_left 16)
  have hsig : Summable (fun x : Σ l : ℤ, { p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l } =>
      ‖moserCompUpdate h δ zA Q x.2.1‖ * r ^ (x.2.1.1 + x.2.1.2)) :=
    (summable_sigma_of_nonneg fun _ => by positivity).mpr ⟨hfac, houter⟩
  have hS : HasS2Norm r (moserCompUpdate h δ zA Q) :=
    (e.summable_iff (f := fun p : ℕ × ℕ => ‖moserCompUpdate h δ zA Q p‖ * r ^ (p.1 + p.2))).mp hsig
  refine ⟨hS, ?_⟩
  have hgrp_u := s2Norm_tsum_groups hS
  rw [← hgrp_u.2, ← hQ_grp.2, ← tsum_mul_left]
  exact hgrp_u.1.tsum_le_tsum (fun l => (hfib l).2) (hQ_grp.1.mul_left 16)

lemma moserCompUpdate_sub_le {r h : ℝ} {δ : ℤ} (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hδ : δ = 1 ∨ δ = -1) {zA₁ zA₂ Q₁ Q₂ : ℕ × ℕ → ℂ}
    (hz1 : HasS2Norm r zA₁) (hz2 : HasS2Norm r zA₂)
    (hm1 : s2Norm r zA₁ ≤ 1 / 8) (hm2 : s2Norm r zA₂ ≤ 1 / 8)
    (hQ1 : HasS2Norm r Q₁) (hQ2 : HasS2Norm r Q₂) :
    s2Norm r (moserCompUpdate h δ zA₁ Q₁ - moserCompUpdate h δ zA₂ Q₂) ≤
      128 * s2Norm r (zA₁ - zA₂) * s2Norm r Q₁ + 16 * s2Norm r (Q₁ - Q₂) := by
  have hS1 := (moserCompUpdate_norm_le hr hh0 hh1 hδ hz1 hm1 hQ1).1
  have hS2 := (moserCompUpdate_norm_le hr hh0 hh1 hδ hz2 hm2 hQ2).1
  have hSd := hasS2Norm_sub hr.le hS1 hS2
  have hgrp_d := s2Norm_tsum_groups hSd
  have hgrp_Q1 := s2Norm_tsum_groups hQ1
  have hgrp_Qd := s2Norm_tsum_groups (hasS2Norm_sub hr.le hQ1 hQ2)
  have hfib : ∀ l : ℤ, s2Norm r (s2Group l (moserCompUpdate h δ zA₁ Q₁ - moserCompUpdate h δ zA₂ Q₂)) ≤
      128 * s2Norm r (zA₁ - zA₂) * s2Norm r (s2Group l Q₁) + 16 * s2Norm r (s2Group l (Q₁ - Q₂)) := by
    intro l
    have hgl_sub : s2Group l (moserCompUpdate h δ zA₁ Q₁ - moserCompUpdate h δ zA₂ Q₂) =
        s2Group l (moserCompUpdate h δ zA₁ Q₁) - s2Group l (moserCompUpdate h δ zA₂ Q₂) := by
      funext p; dsimp only [Pi.sub_apply, s2Group]; split_ifs <;> simp
    rw [hgl_sub, s2Group_moserCompUpdate, s2Group_moserCompUpdate]
    by_cases hld : l = δ
    · subst hld; simp only [↓reduceIte, sub_self, s2Norm_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (s2Norm_nonneg hr.le _)) (s2Norm_nonneg hr.le _))
        (mul_nonneg (by norm_num) (s2Norm_nonneg hr.le _))
    · simp only [hld, ↓reduceIte]
      have hM1 := moserMult_s2Comp1_spec hr hh0 hh1 hδ hld hz1 hm1
      have hM2 := moserMult_s2Comp1_spec hr hh0 hh1 hδ hld hz2 hm2
      have hMlip := moserMult_s2Comp1_lipschitz hr hh0 hh1 hδ hld hz1 hz2 hm1 hm2
      have hQl1 := hasS2Norm_group hr.le hQ1 l
      have hQl2 := hasS2Norm_group hr.le hQ2 l
      have hQld_eq : s2Group l Q₁ - s2Group l Q₂ = s2Group l (Q₁ - Q₂) := by
        funext p; dsimp only [Pi.sub_apply, s2Group]; split_ifs <;> simp
      have hsplit : s2Group l (s2Mul (s2Comp1 (moserMultCoeff h l δ) zA₁) (s2Group l Q₁)) -
          s2Group l (s2Mul (s2Comp1 (moserMultCoeff h l δ) zA₂) (s2Group l Q₂)) =
          s2Group l (s2Mul (s2Comp1 (moserMultCoeff h l δ) zA₁ - s2Comp1 (moserMultCoeff h l δ) zA₂) (s2Group l Q₁) +
            s2Mul (s2Comp1 (moserMultCoeff h l δ) zA₂) (s2Group l (Q₁ - Q₂))) := by
        have halg : s2Mul (s2Comp1 (moserMultCoeff h l δ) zA₁) (s2Group l Q₁) -
            s2Mul (s2Comp1 (moserMultCoeff h l δ) zA₂) (s2Group l Q₂) =
            s2Mul (s2Comp1 (moserMultCoeff h l δ) zA₁ - s2Comp1 (moserMultCoeff h l δ) zA₂) (s2Group l Q₁) +
            s2Mul (s2Comp1 (moserMultCoeff h l δ) zA₂) (s2Group l (Q₁ - Q₂)) := by
          rw [← hQld_eq, s2Mul_sub_left, s2Mul_sub_right]; abel
        rw [← halg]
        funext p; dsimp only [Pi.sub_apply, s2Group]; split_ifs <;> simp
      rw [hsplit]
      have hmA := hasS2Norm_mul_and_le hr.le (hasS2Norm_sub hr.le hM1.1 hM2.1) hQl1
      have hmB := hasS2Norm_mul_and_le hr.le hM2.1 (hasS2Norm_group hr.le (hasS2Norm_sub hr.le hQ1 hQ2) l)
      have hAB := hasS2Norm_add hr.le hmA.1 hmB.1
      calc s2Norm r (s2Group l _) ≤ s2Norm r _ := s2Norm_group_le hr.le hAB l
        _ ≤ s2Norm r (s2Mul _ (s2Group l Q₁)) + s2Norm r (s2Mul _ (s2Group l (Q₁ - Q₂))) :=
            s2Norm_add_le hr.le hmA.1 hmB.1
        _ ≤ s2Norm r (s2Comp1 (moserMultCoeff h l δ) zA₁ - s2Comp1 (moserMultCoeff h l δ) zA₂) *
              s2Norm r (s2Group l Q₁) +
            s2Norm r (s2Comp1 (moserMultCoeff h l δ) zA₂) * s2Norm r (s2Group l (Q₁ - Q₂)) :=
            add_le_add hmA.2 hmB.2
        _ ≤ 128 * s2Norm r (zA₁ - zA₂) * s2Norm r (s2Group l Q₁) + 16 * s2Norm r (s2Group l (Q₁ - Q₂)) :=
            add_le_add (mul_le_mul_of_nonneg_right hMlip (s2Norm_nonneg hr.le _))
              (mul_le_mul_of_nonneg_right hM2.2.1 (s2Norm_nonneg hr.le _))
  rw [← hgrp_d.2, ← hgrp_Q1.2, ← hgrp_Qd.2, ← tsum_mul_left, ← tsum_mul_left,
    ← (hgrp_Q1.1.mul_left _).tsum_add (hgrp_Qd.1.mul_left _)]
  exact hgrp_d.1.tsum_le_tsum hfib ((hgrp_Q1.1.mul_left _).add (hgrp_Qd.1.mul_left _))

/-! ## 3. Uniform Moser fixed point theorem (`R02` Sec 3) -/

/-- Closed `r^(3/2)`-ball of order-`≥ 2` pairs `(U₁, U₂)` in `ℓ¹_r`. -/
def MoserInBall (r : ℝ) (U : (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)) : Prop :=
  HasS2Norm r U.1 ∧ HasS2Norm r U.2 ∧ HasOrderGe 2 U.1 ∧ HasOrderGe 2 U.2 ∧
  s2Norm r U.1 + s2Norm r U.2 ≤ r ^ ((3 : ℝ) / 2)

private lemma moser_r_sqrt_le (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 4) :
    r ≤ Real.sqrt r ∧ Real.sqrt r ≤ 1 ∧ r ^ ((3 : ℝ) / 2) = r * Real.sqrt r := by
  have h1 : r ≤ Real.sqrt r := by
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt r ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show r ≤ 1 by linarith)
  have h3 : r ^ ((3 : ℝ) / 2) = r * Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add hr, Real.rpow_one]
  exact ⟨h1, h2, h3⟩

private lemma moserInBall_coord_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 4)
    {U : (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)} (hU : MoserInBall r U) :
    s2Norm r (s2U + U.1) ≤ 2 * r ∧ s2Norm r (s2V + U.2) ≤ 2 * r := by
  have ⟨_, hsq1, hr32⟩ := moser_r_sqrt_le r hr hr1
  have h1 := s2Norm_add_le hr.le (hasS2Norm_u r) hU.1; rw [s2Norm_u r] at h1
  have h2 := s2Norm_add_le hr.le (hasS2Norm_v r) hU.2.1; rw [s2Norm_v r] at h2
  have hu1 : s2Norm r U.1 ≤ r := by
    have := s2Norm_nonneg hr.le U.2; have := hU.2.2.2.2; rw [hr32] at this; nlinarith
  have hu2 : s2Norm r U.2 ≤ r := by
    have := s2Norm_nonneg hr.le U.1; have := hU.2.2.2.2; rw [hr32] at this; nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma moserUpdate_q_info {R M r h : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hr : 0 < r) (hr_R4 : r ≤ R / 4) (hr_q : r ≤ 1 / 4)
    (hr_sqrt : Real.sqrt r ≤ R ^ 2 / (2048 * M)) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {P₁ P₂ : ℕ × ℕ → ℂ} (hP1 : HasS2Norm R P₁) (hP2 : HasS2Norm R P₂)
    (hord1 : HasOrderGe 2 P₁) (hord2 : HasOrderGe 2 P₂)
    (hM1 : s2Norm R P₁ ≤ M) (hM2 : s2Norm R P₂ ≤ M)
    {U : (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)} (hU : MoserInBall r U) :
    let Q₁ := s2Comp2 P₁ (s2U + U.1) (s2V + U.2)
    let Q₂ := s2Comp2 P₂ (s2U + U.1) (s2V + U.2)
    let g := s2DivU Q₁
    let zA := s2Comp1 (logShiftCoeff h) g
    HasS2Norm r Q₁ ∧ HasS2Norm r Q₂ ∧ HasOrderGe 2 Q₁ ∧ HasOrderGe 2 Q₂ ∧
    s2Norm r Q₁ ≤ 4 * M * r ^ 2 / R ^ 2 ∧ s2Norm r Q₂ ≤ 4 * M * r ^ 2 / R ^ 2 ∧
    HasS2Norm r g ∧ s2Norm r g ≤ 4 * M * r / R ^ 2 ∧ s2Norm r g ≤ 1 / 2 ∧
    HasS2Norm r zA ∧ s2Norm r zA ≤ 1 / 8 := by
  have ⟨hr_le_sq, _, _⟩ := moser_r_sqrt_le r hr hr_q
  have ⟨hle1, hle2⟩ := moserInBall_coord_le hr hr_q hU
  have hf1 : HasS2Norm r (s2U + U.1) := hasS2Norm_add hr.le (hasS2Norm_u r) hU.1
  have hf2 : HasS2Norm r (s2V + U.2) := hasS2Norm_add hr.le (hasS2Norm_v r) hU.2.1
  have h2rR : 2 * r ≤ R := by linarith
  have hc1 := s2Comp2_spec hr (by positivity : 0 ≤ 2 * r) h2rR hP1 hf1 hf2 hle1 hle2
  have hc2 := s2Comp2_spec hr (by positivity : 0 ≤ 2 * r) h2rR hP2 hf1 hf2 hle1 hle2
  have ho_u : HasOrderGe 1 (s2U + U.1) := fun p hp => by
    have hp0 : p = (0, 0) := Prod.ext (by omega) (by omega)
    subst hp0; simp [s2U, hU.2.2.1 (0, 0) (by omega)]
  have ho_v : HasOrderGe 1 (s2V + U.2) := fun p hp => by
    have hp0 : p = (0, 0) := Prod.ext (by omega) (by omega)
    subst hp0; simp [s2V, hU.2.2.2.1 (0, 0) (by omega)]
  have hQ1_bd : s2Norm r (s2Comp2 P₁ (s2U + U.1) (s2V + U.2)) ≤ 4 * M * r ^ 2 / R ^ 2 := by
    have h1 := s2Norm_le_of_order (r₁ := 2 * r) (r₂ := R) (d := 2) (by positivity) hR h2rR hP1 hord1
    have h2 := mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ (2 * r / R) ^ 2)
    calc _ ≤ s2Norm (2 * r) P₁ := hc1.2.1
      _ ≤ (2 * r / R) ^ 2 * M := h1.trans h2
      _ = 4 * M * r ^ 2 / R ^ 2 := by ring
  have hQ2_bd : s2Norm r (s2Comp2 P₂ (s2U + U.1) (s2V + U.2)) ≤ 4 * M * r ^ 2 / R ^ 2 := by
    have h1 := s2Norm_le_of_order (r₁ := 2 * r) (r₂ := R) (d := 2) (by positivity) hR h2rR hP2 hord2
    have h2 := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ (2 * r / R) ^ 2)
    calc _ ≤ s2Norm (2 * r) P₂ := hc2.2.1
      _ ≤ (2 * r / R) ^ 2 * M := h1.trans h2
      _ = 4 * M * r ^ 2 / R ^ 2 := by ring
  have hg := hasS2Norm_divU_and_eq hr hc1.1
  have hg_bd : s2Norm r (s2DivU (s2Comp2 P₁ (s2U + U.1) (s2V + U.2))) ≤ 4 * M * r / R ^ 2 := by
    rw [hg.2]
    calc r⁻¹ * s2Norm r (s2Group 1 _) ≤ r⁻¹ * s2Norm r (s2Comp2 P₁ (s2U + U.1) (s2V + U.2)) :=
          mul_le_mul_of_nonneg_left (s2Norm_group_le hr.le hc1.1 1) (by positivity)
      _ ≤ r⁻¹ * (4 * M * r ^ 2 / R ^ 2) := mul_le_mul_of_nonneg_left hQ1_bd (by positivity)
      _ = 4 * M * r / R ^ 2 := by field_simp [hr.ne']
  have hMr_small : 4 * M * r / R ^ 2 ≤ 1 / 16 := by
    have h1 : 4 * M * Real.sqrt r / R ^ 2 ≤ 1 / 512 := by
      rw [div_le_iff₀ (sq_pos_of_pos hR)]
      have h2 := (le_div_iff₀ (by positivity : 0 < 2048 * M)).mp hr_sqrt
      nlinarith
    have h3 : 4 * M * r / R ^ 2 ≤ 4 * M * Real.sqrt r / R ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le_sq (by positivity)) (sq_nonneg R)
    linarith
  have hg_half : s2Norm r (s2DivU (s2Comp2 P₁ (s2U + U.1) (s2V + U.2))) ≤ 1 / 2 := by linarith
  have hzA := logShift_s2Comp1_spec hr hh0 hh1 hg.1 hg_half
  exact ⟨hc1.1, hc2.1, hasOrderGe_comp2 hord1 ho_u ho_v, hasOrderGe_comp2 hord2 ho_u ho_v,
    hQ1_bd, hQ2_bd, hg.1, hg_bd, hg_half, hzA.1, by linarith⟩

private lemma moserUpdate_mapsTo {R M r h : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hr : 0 < r) (hr_R4 : r ≤ R / 4) (hr_q : r ≤ 1 / 4)
    (hr_sqrt : Real.sqrt r ≤ R ^ 2 / (2048 * M)) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {P₁ P₂ : ℕ × ℕ → ℂ} (hP1 : HasS2Norm R P₁) (hP2 : HasS2Norm R P₂)
    (hord1 : HasOrderGe 2 P₁) (hord2 : HasOrderGe 2 P₂)
    (hM1 : s2Norm R P₁ ≤ M) (hM2 : s2Norm R P₂ ≤ M)
    {U : (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)} (hU : MoserInBall r U) :
    MoserInBall r (moserUpdate h P₁ P₂ U) := by
  have ⟨_, _, hr32⟩ := moser_r_sqrt_le r hr hr_q
  obtain ⟨hQ1, hQ2, hoQ1, hoQ2, hQ1b, hQ2b, _, _, _, hzA, hzAb⟩ :=
    moserUpdate_q_info hR hM hr hr_R4 hr_q hr_sqrt hh0 hh1 hP1 hP2 hord1 hord2 hM1 hM2 hU
  have hm1 := moserCompUpdate_norm_le hr hh0 hh1 (Or.inl rfl) hzA hzAb hQ1
  have hm2 := moserCompUpdate_norm_le hr hh0 hh1 (Or.inr rfl) hzA hzAb hQ2
  refine ⟨hm1.1, hm2.1, moserCompUpdate_hasOrderGe2 hoQ1, moserCompUpdate_hasOrderGe2 hoQ2, ?_⟩
  rw [hr32]; dsimp only [moserUpdate]
  have hsum_le : s2Norm r (moserUpdate h P₁ P₂ U).1 + s2Norm r (moserUpdate h P₁ P₂ U).2 ≤
      128 * M * r ^ 2 / R ^ 2 := by
    dsimp only [moserUpdate]
    calc _ ≤ 16 * s2Norm r (s2Comp2 P₁ (s2U + U.1) (s2V + U.2)) +
          16 * s2Norm r (s2Comp2 P₂ (s2U + U.1) (s2V + U.2)) := add_le_add hm1.2 hm2.2
      _ ≤ 16 * (4 * M * r ^ 2 / R ^ 2) + 16 * (4 * M * r ^ 2 / R ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hQ1b (by norm_num))
            (mul_le_mul_of_nonneg_left hQ2b (by norm_num))
      _ = 128 * M * r ^ 2 / R ^ 2 := by ring
  have hcoeff : 128 * M * Real.sqrt r / R ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hR)]
    have h2 := (le_div_iff₀ (by positivity : 0 < 2048 * M)).mp hr_sqrt
    nlinarith
  have hmul : 128 * M * r ^ 2 / R ^ 2 ≤ r * Real.sqrt r := by
    have h1 : 128 * M * r ^ 2 / R ^ 2 = (128 * M * Real.sqrt r / R ^ 2) * (r * Real.sqrt r) := by
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
      calc 128 * M * r ^ 2 / R ^ 2 = 128 * M * (r * (Real.sqrt r * Real.sqrt r)) / R ^ 2 := by rw [hsq, sq]
        _ = (128 * M * Real.sqrt r / R ^ 2) * (r * Real.sqrt r) := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (one_mul _)
  exact hsum_le.trans hmul

private lemma moserUpdate_const_le {R M r : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hr : 0 < r) (hr_q : r ≤ 1 / 4)
    (hr_sqrt : Real.sqrt r ≤ R ^ 2 / (2048 * M))
    (hr_lin : r ≤ R ^ 4 / (200000 * M ^ 2)) :
    16384 * M ^ 2 * r ^ 2 / R ^ 4 + 256 * M * r / R ^ 2 ≤ 1 / 2 := by
  have ⟨hr_le_sq, _, _⟩ := moser_r_sqrt_le r hr hr_q
  have hA : 16384 * M ^ 2 * r / R ^ 4 ≤ 1 / 4 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 200000 * M ^ 2)).mp hr_lin
    rw [div_le_iff₀ (pow_pos hR 4)]; nlinarith
  have hAr : 16384 * M ^ 2 * r ^ 2 / R ^ 4 ≤ 1 / 4 := by
    have h1 : r ^ 2 ≤ r := by nlinarith
    have h2 : 16384 * M ^ 2 * r ^ 2 / R ^ 4 ≤ 16384 * M ^ 2 * r / R ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (pow_nonneg hR.le 4)
    linarith
  have hB : 256 * M * r / R ^ 2 ≤ 1 / 4 := by
    have h2 := (le_div_iff₀ (by positivity : 0 < 2048 * M)).mp hr_sqrt
    rw [div_le_iff₀ (sq_pos_of_pos hR)]; nlinarith
  linarith

private lemma moserUpdate_lipschitz {R M r h : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hr : 0 < r) (hr_R4 : r ≤ R / 4) (hr_q : r ≤ 1 / 4)
    (hr_sqrt : Real.sqrt r ≤ R ^ 2 / (2048 * M))
    (hr_lin : r ≤ R ^ 4 / (200000 * M ^ 2)) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {P₁ P₂ : ℕ × ℕ → ℂ} (hP1 : HasS2Norm R P₁) (hP2 : HasS2Norm R P₂)
    (hord1 : HasOrderGe 2 P₁) (hord2 : HasOrderGe 2 P₂)
    (hM1 : s2Norm R P₁ ≤ M) (hM2 : s2Norm R P₂ ≤ M)
    {U V : (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)} (hU : MoserInBall r U) (hV : MoserInBall r V) :
    s2Norm r ((moserUpdate h P₁ P₂ U).1 - (moserUpdate h P₁ P₂ V).1) +
    s2Norm r ((moserUpdate h P₁ P₂ U).2 - (moserUpdate h P₁ P₂ V).2) ≤
      (1 / 2 : ℝ) * (s2Norm r (U.1 - V.1) + s2Norm r (U.2 - V.2)) := by
  obtain ⟨hQ1U, hQ2U, _, _, hQ1Ub, hQ2Ub, hgU, _, hgUh, hzAU, hzAUb⟩ :=
    moserUpdate_q_info hR hM hr hr_R4 hr_q hr_sqrt hh0 hh1 hP1 hP2 hord1 hord2 hM1 hM2 hU
  obtain ⟨hQ1V, hQ2V, _, _, _, _, hgV, _, hgVh, hzAV, hzAVb⟩ :=
    moserUpdate_q_info hR hM hr hr_R4 hr_q hr_sqrt hh0 hh1 hP1 hP2 hord1 hord2 hM1 hM2 hV
  have hU_le := moserInBall_coord_le hr hr_q hU
  have hV_le := moserInBall_coord_le hr hr_q hV
  set dUV : ℝ := s2Norm r (U.1 - V.1) + s2Norm r (U.2 - V.2)
  have hdUV0 : 0 ≤ dUV := add_nonneg (s2Norm_nonneg hr.le _) (s2Norm_nonneg hr.le _)
  have hQ_lip : ∀ {P : ℕ × ℕ → ℂ}, HasS2Norm R P → HasOrderGe 2 P → s2Norm R P ≤ M →
      s2Norm r (s2Comp2 P (s2U + U.1) (s2V + U.2) - s2Comp2 P (s2U + V.1) (s2V + V.2)) ≤
        (8 * M * r / R ^ 2) * dUV := fun {P} hP hord hMP => by
    have h := s2Comp2_lipschitz_order2 hr (by positivity : 0 ≤ 2 * r) hR (by linarith) hP hord
      (hasS2Norm_add hr.le (hasS2Norm_u r) hU.1) (hasS2Norm_add hr.le (hasS2Norm_v r) hU.2.1)
      (hasS2Norm_add hr.le (hasS2Norm_u r) hV.1) (hasS2Norm_add hr.le (hasS2Norm_v r) hV.2.1)
      hU_le.1 hU_le.2 hV_le.1 hV_le.2
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at h
    have h1 : 4 * (2 * r) / R ^ 2 * s2Norm R P ≤ 8 * M * r / R ^ 2 := by
      calc 4 * (2 * r) / R ^ 2 * s2Norm R P ≤ 4 * (2 * r) / R ^ 2 * M :=
            mul_le_mul_of_nonneg_left hMP (by positivity)
        _ = 8 * M * r / R ^ 2 := by ring
    exact h.trans (mul_le_mul_of_nonneg_right h1 hdUV0)
  have hQ1_lip := hQ_lip hP1 hord1 hM1
  have hQ2_lip := hQ_lip hP2 hord2 hM2
  have hg_lip : s2Norm r (s2DivU (s2Comp2 P₁ (s2U + U.1) (s2V + U.2)) -
      s2DivU (s2Comp2 P₁ (s2U + V.1) (s2V + V.2))) ≤ (8 * M / R ^ 2) * dUV := by
    have hdiv_sub : s2DivU (s2Comp2 P₁ (s2U + U.1) (s2V + U.2)) -
        s2DivU (s2Comp2 P₁ (s2U + V.1) (s2V + V.2)) =
        s2DivU (s2Comp2 P₁ (s2U + U.1) (s2V + U.2) - s2Comp2 P₁ (s2U + V.1) (s2V + V.2)) := by
      funext p; dsimp only [Pi.sub_apply, s2DivU]; split_ifs <;> simp
    rw [hdiv_sub, (hasS2Norm_divU_and_eq hr (hasS2Norm_sub hr.le hQ1U hQ1V)).2]
    calc r⁻¹ * s2Norm r (s2Group 1 _) ≤ r⁻¹ * s2Norm r (_ - _) :=
          mul_le_mul_of_nonneg_left (s2Norm_group_le hr.le (hasS2Norm_sub hr.le hQ1U hQ1V) 1) (by positivity)
      _ ≤ r⁻¹ * ((8 * M * r / R ^ 2) * dUV) := mul_le_mul_of_nonneg_left hQ1_lip (by positivity)
      _ = (8 * M / R ^ 2) * dUV := by field_simp [hr.ne']
  have hzA_lip : s2Norm r (moserZA h P₁ U - moserZA h P₁ V) ≤ (16 * M / R ^ 2) * dUV := by
    have h := logShift_s2Comp1_lipschitz hr hh0 hh1 hgU hgV hgUh hgVh
    calc _ ≤ 2 * ((8 * M / R ^ 2) * dUV) := h.trans (mul_le_mul_of_nonneg_left hg_lip (by norm_num))
      _ = (16 * M / R ^ 2) * dUV := by ring
  have hc1 := moserCompUpdate_sub_le hr hh0 hh1 (Or.inl rfl) hzAU hzAV hzAUb hzAVb hQ1U hQ1V
  have hc2 := moserCompUpdate_sub_le hr hh0 hh1 (Or.inr rfl) hzAU hzAV hzAUb hzAVb hQ2U hQ2V
  have hterm1 : 128 * s2Norm r (moserZA h P₁ U - moserZA h P₁ V) * s2Norm r (s2Comp2 P₁ (s2U + U.1) (s2V + U.2)) ≤
      (8192 * M ^ 2 * r ^ 2 / R ^ 4) * dUV := by
    calc _ ≤ 128 * ((16 * M / R ^ 2) * dUV) * (4 * M * r ^ 2 / R ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzA_lip (by norm_num)) hQ1Ub (s2Norm_nonneg hr.le _) (by positivity)
      _ = (8192 * M ^ 2 * r ^ 2 / R ^ 4) * dUV := by ring
  have hterm2 : 128 * s2Norm r (moserZA h P₁ U - moserZA h P₁ V) * s2Norm r (s2Comp2 P₂ (s2U + U.1) (s2V + U.2)) ≤
      (8192 * M ^ 2 * r ^ 2 / R ^ 4) * dUV := by
    calc _ ≤ 128 * ((16 * M / R ^ 2) * dUV) * (4 * M * r ^ 2 / R ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzA_lip (by norm_num)) hQ2Ub (s2Norm_nonneg hr.le _) (by positivity)
      _ = (8192 * M ^ 2 * r ^ 2 / R ^ 4) * dUV := by ring
  have hconst := moserUpdate_const_le hR hM hr hr_q hr_sqrt hr_lin
  have hsum_step : s2Norm r ((moserUpdate h P₁ P₂ U).1 - (moserUpdate h P₁ P₂ V).1) +
      s2Norm r ((moserUpdate h P₁ P₂ U).2 - (moserUpdate h P₁ P₂ V).2) ≤
      (16384 * M ^ 2 * r ^ 2 / R ^ 4 + 256 * M * r / R ^ 2) * dUV := by
    have hq1_16 := mul_le_mul_of_nonneg_left hQ1_lip (by norm_num : (0 : ℝ) ≤ 16)
    have hq2_16 := mul_le_mul_of_nonneg_left hQ2_lip (by norm_num : (0 : ℝ) ≤ 16)
    dsimp only [moserUpdate, moserZA] at hterm1 hterm2 ⊢
    calc _ ≤ ((8192 * M ^ 2 * r ^ 2 / R ^ 4) * dUV + 16 * ((8 * M * r / R ^ 2) * dUV)) +
          ((8192 * M ^ 2 * r ^ 2 / R ^ 4) * dUV + 16 * ((8 * M * r / R ^ 2) * dUV)) := by
          linarith [hc1, hc2, hterm1, hterm2, hq1_16, hq2_16]
      _ = (16384 * M ^ 2 * r ^ 2 / R ^ 4 + 256 * M * r / R ^ 2) * dUV := by ring
  exact hsum_step.trans (mul_le_mul_of_nonneg_right hconst hdUV0)

private lemma moser_banach_fixedPoint {r : ℝ} (hr_pos : 0 < r)
    (T : ((ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)) → ((ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ)))
    (hmaps : ∀ U, MoserInBall r U → MoserInBall r (T U))
    (hlip : ∀ U V, MoserInBall r U → MoserInBall r V →
      s2Norm r ((T U).1 - (T V).1) + s2Norm r ((T U).2 - (T V).2) ≤
        (1 / 2 : ℝ) * (s2Norm r (U.1 - V.1) + s2Norm r (U.2 - V.2))) :
    ∃ U₁ U₂ : ℕ × ℕ → ℂ, MoserInBall r (U₁, U₂) ∧ (U₁, U₂) = T (U₁, U₂) := by
  let iter : ℕ → (ℕ × ℕ → ℂ) × (ℕ × ℕ → ℂ) := fun n => T^[n] (0, 0)
  have hiter_in : ∀ n, MoserInBall r (iter n) := fun n => by
    induction n with
    | zero => exact ⟨hasS2Norm_zero r, hasS2Norm_zero r, fun _ _ => rfl, fun _ _ => rfl,
        by simp only [iter, Function.iterate_zero_apply, s2Norm_zero, add_zero]; positivity⟩
    | succ n ih => simpa only [iter, Function.iterate_succ_apply'] using hmaps (iter n) ih
  have hiter_step : ∀ n, s2Norm r ((iter (n + 1)).1 - (iter n).1) + s2Norm r ((iter (n + 1)).2 - (iter n).2) ≤
      (1 / 2 : ℝ) ^ n * r ^ ((3 : ℝ) / 2) := fun n => by
    induction n with
    | zero => simpa [iter] using (hiter_in 1).2.2.2.2
    | succ n ih =>
      have h := hlip (iter (n + 1)) (iter n) (hiter_in (n + 1)) (hiter_in n)
      have h1 : iter (n + 2) = T (iter (n + 1)) := Function.iterate_succ_apply' T (n + 1) (0, 0)
      have h2 : iter (n + 1) = T (iter n) := Function.iterate_succ_apply' T n (0, 0)
      rw [← h1, ← h2] at h
      calc _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * r ^ ((3 : ℝ) / 2)) := h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = (1 / 2 : ℝ) ^ (n + 1) * r ^ ((3 : ℝ) / 2) := by rw [pow_succ]; ring
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * r ^ ((3 : ℝ) / 2)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hs1 : Summable (fun n => s2Norm r ((iter (n + 1)).1 - (iter n).1)) :=
    Summable.of_nonneg_of_le (fun _ => s2Norm_nonneg hr_pos.le _)
      (fun n => (le_add_of_nonneg_right (s2Norm_nonneg hr_pos.le _)).trans (hiter_step n)) hgeom
  have hs2 : Summable (fun n => s2Norm r ((iter (n + 1)).2 - (iter n).2)) :=
    Summable.of_nonneg_of_le (fun _ => s2Norm_nonneg hr_pos.le _)
      (fun n => (le_add_of_nonneg_left (s2Norm_nonneg hr_pos.le _)).trans (hiter_step n)) hgeom
  obtain ⟨hpt1, hU1_s, _, _⟩ := hasS2Norm_tsum_and_le hr_pos
    (fun n => hasS2Norm_sub hr_pos.le (hiter_in (n + 1)).1 (hiter_in n).1) hs1
  obtain ⟨hpt2, hU2_s, _, _⟩ := hasS2Norm_tsum_and_le hr_pos
    (fun n => hasS2Norm_sub hr_pos.le (hiter_in (n + 1)).2.1 (hiter_in n).2.1) hs2
  let U₁ : ℕ × ℕ → ℂ := fun p => ∑' n, ((iter (n + 1)).1 - (iter n).1) p
  let U₂ : ℕ × ℕ → ℂ := fun p => ∑' n, ((iter (n + 1)).2 - (iter n).2) p
  have htail : ∀ N, s2Norm r (U₁ - (iter N).1) + s2Norm r (U₂ - (iter N).2) ≤
      2 * (1 / 2 : ℝ) ^ N * r ^ ((3 : ℝ) / 2) := by
    intro N
    have heq1 : U₁ - (iter N).1 = fun p => ∑' k, ((iter (k + N + 1)).1 - (iter (k + N)).1) p := by
      funext p
      have htel : (iter N).1 p = ∑ k ∈ Finset.range N, ((iter (k + 1)).1 - (iter k).1) p := by
        simpa [iter] using (Finset.sum_range_sub (fun k => (iter k).1 p) N).symm
      change (∑' n, ((iter (n + 1)).1 - (iter n).1) p) - (iter N).1 p = _
      rw [htel, ← (hpt1 p).sum_add_tsum_nat_add N, add_sub_cancel_left]
    have heq2 : U₂ - (iter N).2 = fun p => ∑' k, ((iter (k + N + 1)).2 - (iter (k + N)).2) p := by
      funext p
      have htel : (iter N).2 p = ∑ k ∈ Finset.range N, ((iter (k + 1)).2 - (iter k).2) p := by
        simpa [iter] using (Finset.sum_range_sub (fun k => (iter k).2 p) N).symm
      change (∑' n, ((iter (n + 1)).2 - (iter n).2) p) - (iter N).2 p = _
      rw [htel, ← (hpt2 p).sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hs1N : Summable (fun k => s2Norm r ((iter (k + N + 1)).1 - (iter (k + N)).1)) :=
      (summable_nat_add_iff (f := fun n => s2Norm r ((iter (n + 1)).1 - (iter n).1)) N).mpr hs1
    have hs2N : Summable (fun k => s2Norm r ((iter (k + N + 1)).2 - (iter (k + N)).2)) :=
      (summable_nat_add_iff (f := fun n => s2Norm r ((iter (n + 1)).2 - (iter n).2)) N).mpr hs2
    have h1 := (hasS2Norm_tsum_and_le hr_pos (fun k => hasS2Norm_sub hr_pos.le (hiter_in (k + N + 1)).1 (hiter_in (k + N)).1) hs1N).2.2.1
    have h2 := (hasS2Norm_tsum_and_le hr_pos (fun k => hasS2Norm_sub hr_pos.le (hiter_in (k + N + 1)).2.1 (hiter_in (k + N)).2.1) hs2N).2.2.1
    rw [heq1, heq2]
    have hsum_add := (hs1N.tsum_add hs2N).symm
    have hgeomN : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N) * r ^ ((3 : ℝ) / 2)) := by
      simp_rw [pow_add, mul_assoc]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hle_g := (hs1N.add hs2N).tsum_le_tsum (fun k => hiter_step (k + N)) hgeomN
    have hval : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N) * r ^ ((3 : ℝ) / 2) = 2 * (1 / 2 : ℝ) ^ N * r ^ ((3 : ℝ) / 2) := by
      simp_rw [pow_add, mul_assoc, tsum_mul_right,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
      ring
    linarith
  have hU_in : MoserInBall r (U₁, U₂) := by
    refine ⟨hU1_s, hU2_s, ?_, ?_, ?_⟩
    · intro p hp
      exact (tsum_congr fun n => by
        dsimp [Pi.sub_apply]; rw [(hiter_in (n + 1)).2.2.1 p hp, (hiter_in n).2.2.1 p hp, sub_self]).trans tsum_zero
    · intro p hp
      exact (tsum_congr fun n => by
        dsimp [Pi.sub_apply]; rw [(hiter_in (n + 1)).2.2.2.1 p hp, (hiter_in n).2.2.2.1 p hp, sub_self]).trans tsum_zero
    · by_contra hgt; push Not at hgt
      let ε := s2Norm r U₁ + s2Norm r U₂ - r ^ ((3 : ℝ) / 2)
      have hε : 0 < ε := by dsimp [ε]; linarith
      have htend : Tendsto (fun N : ℕ => 2 * (1 / 2 : ℝ) ^ N * r ^ ((3 : ℝ) / 2)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2).mul_const (r ^ ((3 : ℝ) / 2))
        simpa [mul_assoc] using this
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
      have htri1 : s2Norm r U₁ ≤ s2Norm r (U₁ - (iter N).1) + s2Norm r (iter N).1 := by
        have := s2Norm_add_le hr_pos.le (hasS2Norm_sub hr_pos.le hU1_s (hiter_in N).1) (hiter_in N).1
        rwa [sub_add_cancel] at this
      have htri2 : s2Norm r U₂ ≤ s2Norm r (U₂ - (iter N).2) + s2Norm r (iter N).2 := by
        have := s2Norm_add_le hr_pos.le (hasS2Norm_sub hr_pos.le hU2_s (hiter_in N).2.1) (hiter_in N).2.1
        rwa [sub_add_cancel] at this
      linarith [htail N, (hiter_in N).2.2.2.2]
  have hfix_norm : s2Norm r ((T (U₁, U₂)).1 - U₁) + s2Norm r ((T (U₁, U₂)).2 - U₂) = 0 := by
    refine le_antisymm ?_ (add_nonneg (s2Norm_nonneg hr_pos.le _) (s2Norm_nonneg hr_pos.le _))
    by_contra hpos; push Not at hpos
    have htend : Tendsto (fun N : ℕ => 4 * (1 / 2 : ℝ) ^ N * r ^ ((3 : ℝ) / 2)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4).mul_const (r ^ ((3 : ℝ) / 2))
      simpa [mul_assoc] using this
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
    have hU' := hmaps (U₁, U₂) hU_in
    have htri1 : s2Norm r ((T (U₁, U₂)).1 - U₁) ≤
        s2Norm r ((T (U₁, U₂)).1 - (iter (N + 1)).1) + s2Norm r ((iter (N + 1)).1 - U₁) := by
      have := s2Norm_add_le hr_pos.le (hasS2Norm_sub hr_pos.le hU'.1 (hiter_in (N + 1)).1)
        (hasS2Norm_sub hr_pos.le (hiter_in (N + 1)).1 hU1_s)
      rwa [sub_add_sub_cancel] at this
    have htri2 : s2Norm r ((T (U₁, U₂)).2 - U₂) ≤
        s2Norm r ((T (U₁, U₂)).2 - (iter (N + 1)).2) + s2Norm r ((iter (N + 1)).2 - U₂) := by
      have := s2Norm_add_le hr_pos.le (hasS2Norm_sub hr_pos.le hU'.2.1 (hiter_in (N + 1)).2.1)
        (hasS2Norm_sub hr_pos.le (hiter_in (N + 1)).2.1 hU2_s)
      rwa [sub_add_sub_cancel] at this
    have hlipN := hlip (U₁, U₂) (iter N) hU_in (hiter_in N)
    have hstepN : iter (N + 1) = T (iter N) := Function.iterate_succ_apply' T N (0, 0)
    rw [← hstepN] at hlipN
    have hsym1 : s2Norm r ((iter (N + 1)).1 - U₁) = s2Norm r (U₁ - (iter (N + 1)).1) := by
      rw [← s2Norm_neg, neg_sub]
    have hsym2 : s2Norm r ((iter (N + 1)).2 - U₂) = s2Norm r (U₂ - (iter (N + 1)).2) := by
      rw [← s2Norm_neg, neg_sub]
    have htN := htail N
    have htN1 := htail (N + 1)
    rw [pow_succ] at htN1
    linarith
  have hU' := hmaps (U₁, U₂) hU_in
  have h01 : s2Norm r ((T (U₁, U₂)).1 - U₁) = 0 :=
    le_antisymm (by linarith [s2Norm_nonneg hr_pos.le ((T (U₁, U₂)).2 - U₂)]) (s2Norm_nonneg hr_pos.le _)
  have h02 : s2Norm r ((T (U₁, U₂)).2 - U₂) = 0 :=
    le_antisymm (by linarith [s2Norm_nonneg hr_pos.le ((T (U₁, U₂)).1 - U₁)]) (s2Norm_nonneg hr_pos.le _)
  have heq_of_norm0 : ∀ {c : ℕ × ℕ → ℂ}, HasS2Norm r c → s2Norm r c = 0 → c = 0 := fun hc h0 => by
    funext p
    have hle := norm_coeff_mul_pow_le hr_pos.le hc p
    rw [h0] at hle
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left hle (pow_pos hr_pos _)) (norm_nonneg _))
  have h1 := sub_eq_zero.mp (heq_of_norm0 (hasS2Norm_sub hr_pos.le hU'.1 hU1_s) h01)
  have h2 := sub_eq_zero.mp (heq_of_norm0 (hasS2Norm_sub hr_pos.le hU'.2.1 hU2_s) h02)
  exact ⟨U₁, U₂, hU_in, Prod.ext h1.symm h2.symm⟩

/-- Uniform Moser saddle normal form fixed point (`R02` Sec 3, lines 146–158):
for any fixed `R > 0`, `M_P ≥ 0`, there exists a fixed `r > 0` (independent of `h ∈ (0, 1/2]`)
such that every order-`≥ 2` perturbation `(P₁, P₂)` with `s2Norm R Pᵢ ≤ M_P` has a
fixed point `(U₁, U₂)` in the `r^(3/2)`-ball solving `(D + h P) ∘ Φ = Φ ∘ σ_h` in component 1
and up to a pure `l = -1` discrepancy in component 2. -/
theorem exists_moser_fixedPoint (R M_P : ℝ) (hR : 0 < R) (hMP : 0 ≤ M_P) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R / 4 ∧ r ≤ 1 / 4 ∧
      ∀ {h : ℝ}, 0 < h → h ≤ 1 / 2 →
        ∀ {P₁ P₂ : ℕ × ℕ → ℂ},
          HasS2Norm R P₁ → HasS2Norm R P₂ →
          HasOrderGe 2 P₁ → HasOrderGe 2 P₂ →
          s2Norm R P₁ ≤ M_P → s2Norm R P₂ ≤ M_P →
          ∃ U₁ U₂ zA : ℕ × ℕ → ℂ,
            HasS2Norm r U₁ ∧ HasS2Norm r U₂ ∧ HasS2Norm r zA ∧
            HasOrderGe 2 U₁ ∧ HasOrderGe 2 U₂ ∧
            IsISeries zA ∧ zA (0, 0) = 0 ∧
            s2Group 1 U₁ = 0 ∧ s2Group (-1) U₂ = 0 ∧
            s2Norm r U₁ + s2Norm r U₂ ≤ r ^ ((3 : ℝ) / 2) ∧
            s2Norm r zA ≤ 1 / 8 ∧
            (U₁, U₂) = moserUpdate h P₁ P₂ (U₁, U₂) ∧
            zA = moserZA h P₁ (U₁, U₂) := by
  let M : ℝ := M_P + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith
  let r : ℝ := min (min (R / 4) (1 / 4)) (min ((R ^ 2 / (2048 * M)) ^ 2) (R ^ 4 / (200000 * M ^ 2)))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_R4 : r ≤ R / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_q : r ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_sq : r ≤ (R ^ 2 / (2048 * M)) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_lin : r ≤ R ^ 4 / (200000 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hr_sqrt_le : Real.sqrt r ≤ R ^ 2 / (2048 * M) := by
    have h1 := Real.sqrt_le_sqrt hr_sq
    rwa [Real.sqrt_sq (by positivity)] at h1
  refine ⟨r, hr_pos, hr_R4, hr_q, ?_⟩
  intro h hh0 hh1 P₁ P₂ hP1 hP2 hord1 hord2 hM1 hM2
  have hM1' : s2Norm R P₁ ≤ M := by dsimp [M]; linarith
  have hM2' : s2Norm R P₂ ≤ M := by dsimp [M]; linarith
  obtain ⟨U₁, U₂, hU_in, hfix⟩ := moser_banach_fixedPoint hr_pos (moserUpdate h P₁ P₂)
    (fun _ hU => moserUpdate_mapsTo hR hM hr_pos hr_R4 hr_q hr_sqrt_le hh0 hh1 hP1 hP2 hord1 hord2 hM1' hM2' hU)
    (fun _ _ hU hV => moserUpdate_lipschitz hR hM hr_pos hr_R4 hr_q hr_sqrt_le hr_lin hh0 hh1 hP1 hP2 hord1 hord2 hM1' hM2' hU hV)
  obtain ⟨_, _, hoQ1, _, _, _, _, _, _, hzA_s, hzA_le⟩ :=
    moserUpdate_q_info hR hM hr_pos hr_R4 hr_q hr_sqrt_le hh0 hh1 hP1 hP2 hord1 hord2 hM1' hM2' hU_in
  let zA := moserZA h P₁ (U₁, U₂)
  have hzA_isI : IsISeries zA := isISeries_comp1 (logShiftCoeff h) (isISeries_s2DivU _)
  have hzA_00 : zA (0, 0) = 0 := by
    have hg00 : s2DivU (s2Comp2 P₁ (s2U + U₁) (s2V + U₂)) (0, 0) = 0 := by
      simp [s2DivU, hoQ1 (1, 0) (by omega)]
    have hpow00 : ∀ k : ℕ, 1 ≤ k → s2Pow (s2DivU (s2Comp2 P₁ (s2U + U₁) (s2V + U₂))) k (0, 0) = 0 := fun k hk => by
      cases k with
      | zero => omega
      | succ k => simp [s2Pow, s2Mul, hg00]
    unfold zA moserZA s2Comp1
    have hz : ∀ k : ℕ, logShiftCoeff h k * s2Pow (s2DivU (s2Comp2 P₁ (s2U + U₁) (s2V + U₂))) k (0, 0) = 0 := by
      intro k; cases k with
      | zero => simp [logShiftCoeff]
      | succ k => rw [hpow00 (k + 1) (by omega), mul_zero]
    simp_rw [hz, tsum_zero]
  have hg1 : s2Group 1 U₁ = 0 := by
    have h1 : U₁ = (moserUpdate h P₁ P₂ (U₁, U₂)).1 := congrArg Prod.fst hfix
    rw [h1]; exact (s2Group_moserCompUpdate h 1 1 _ _).trans (by simp)
  have hg2 : s2Group (-1) U₂ = 0 := by
    have h2 : U₂ = (moserUpdate h P₁ P₂ (U₁, U₂)).2 := congrArg Prod.snd hfix
    rw [h2]; exact (s2Group_moserCompUpdate h (-1) (-1) _ _).trans (by simp)
  exact ⟨U₁, U₂, zA, hU_in.1, hU_in.2.1, hzA_s, hU_in.2.2.1, hU_in.2.2.2.1, hzA_isI, hzA_00,
    hg1, hg2, hU_in.2.2.2.2, hzA_le, hfix, rfl⟩

end SmallParameterStandardMap.ReturnGeom.R02
