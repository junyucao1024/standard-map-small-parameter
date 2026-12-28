module

public import SmallParameterStandardMap.Rigidity.R08.Step2b2_LaplacianGroups
public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Track 5 (`R08`, Stage 2b3b, `≤ 600` lines): Adjacent Kick Test & 4-Phase Orbit Identification

1. **Single-scale rational independence** (`distinct_active_reps_ratIndep`, `R08` L85).
2. **Triple Neighbor Test** (`triple_neighbor_test`, `R08` L97): recovers center kick `K t₂ = K s₂`
   and synchronized neighbor groups/signs (forward or reversed) from eq. `(3)`.
3. **Schedule & Scale Recovery** (`schedule_and_scale_eq_of_adjacent_kicks`, `R08` L99): recovers
   `d' = d ∧ B = A` from matching adjacent kick pairs for `γ > 1`.
4. **Symmetry Algebra & Orbit Identification** (`orbit_match_of_synchronized_state`, `R08` L99):
   proves `w = N^e (J^f (F^l z))` from any synchronized forward or reversed orbit state.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open scoped BigOperators

section AdjacentKickAndOrbitMatch

/-- **Single-scale rational independence (`R08` L85)**: if every active group indicator lies in
`im_ℚ P`, then the active representative rows `P (rep j)` are `ℚ`-linearly independent. -/
theorem distinct_active_reps_ratIndep {N r g : ℕ}
    (P : Fin N → Fin r → ℚ) (rep : Fin g → Fin N) (grp : Fin N → Option (Fin g)) (ε : Fin N → ℚ)
    (hrep_grp : ∀ j, grp (rep j) = some j) (hrep_ε : ∀ j, ε (rep j) ≠ 0)
    (he_mem : ∀ j₀ : Fin g, ∃ y : Fin r → ℚ, ∀ i : Fin N,
      (if grp i = some j₀ then ε i else 0) = ∑ l : Fin r, P i l * y l) :
    LinearIndependent ℚ (fun j : Fin g => fun l : Fin r => P (rep j) l) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j₀
  obtain ⟨y, hy⟩ := he_mem j₀
  have h0 : ∑ l : Fin r, (∑ j : Fin g, c j * P (rep j) l) * y l = 0 :=
    Finset.sum_eq_zero fun l _ => by
      have hcl := congrFun hc l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcl
      rw [hcl, zero_mul]
  have hcalc : ∑ l : Fin r, (∑ j : Fin g, c j * P (rep j) l) * y l = c j₀ * ε (rep j₀) := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j₀]
    · rw [← Finset.mul_sum, ← hy (rep j₀), hrep_grp j₀, ite_eq_left rfl]
    · intro j _ hj
      rw [← Finset.mul_sum, ← hy (rep j), hrep_grp j, ite_eq_right (by simpa using hj), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  rw [hcalc] at h0
  exact (mul_eq_zero.mp h0).resolve_right (hrep_ε j₀)

/-- **Triple Neighbor Test (`R08` L97)**:
If `s₁, s₂, s₃` are consecutive sites (`s₂ = next s₁`, `s₃ = next s₂`) in three pairwise distinct
active groups `g₁, g₂, g₃`, and `t₂` is any site in group `g₂`, then eq. `(3)` for the signed
indicators of `g₁` and `g₃` forces `K t₂ = K s₂` and matches `{next.symm t₂, next t₂}` to
`(g₁, g₃)` (forward or reversed) with a single common sign `σ = ε t₂ * ε s₂ ∈ {±1}`. -/
theorem triple_neighbor_test {N g : ℕ} (next : Equiv.Perm (Fin N))
    (K : Fin N → ℝ) (hK : ∀ i, 0 < K i)
    (grp : Fin N → Option (Fin g)) (ε : Fin N → ℤ)
    (hε_act : ∀ i j, grp i = some j → ε i = 1 ∨ ε i = -1)
    (heq3 : ∀ (j₀ j₁ : Fin g) (a b : Fin N), grp a = some j₀ → grp b = some j₀ →
      ((ε a : ℝ) * ((cyclicLap next (fun i => if grp i = some j₁ then (ε i : ℚ) else 0) a : ℚ) : ℝ)) / K a =
      ((ε b : ℝ) * ((cyclicLap next (fun i => if grp i = some j₁ then (ε i : ℚ) else 0) b : ℚ) : ℝ)) / K b)
    {s₁ s₂ s₃ t₂ : Fin N} {g₁ g₂ g₃ : Fin g}
    (hs₂ : s₂ = next s₁) (hs₃ : s₃ = next s₂)
    (hgs₁ : grp s₁ = some g₁) (hgs₂ : grp s₂ = some g₂) (hgs₃ : grp s₃ = some g₃)
    (hgt₂ : grp t₂ = some g₂) (h12 : g₁ ≠ g₂) (h23 : g₂ ≠ g₃) (h13 : g₁ ≠ g₃) :
    K t₂ = K s₂ ∧
    let σ : ℤ := ε t₂ * ε s₂
    (σ = 1 ∨ σ = -1) ∧
    ((grp (next.symm t₂) = some g₁ ∧ grp (next t₂) = some g₃ ∧
        ε (next.symm t₂) = σ * ε s₁ ∧ ε (next t₂) = σ * ε s₃) ∨
     (grp (next t₂) = some g₁ ∧ grp (next.symm t₂) = some g₃ ∧
        ε (next t₂) = σ * ε s₁ ∧ ε (next.symm t₂) = σ * ε s₃)) := by
  have hs₁_prev : next.symm s₂ = s₁ := by rw [hs₂, Equiv.symm_apply_apply]
  have hlap_s : ∀ (g₀ : Fin g), g₀ ≠ g₂ →
      ((cyclicLap next (fun i => if grp i = some g₀ then (ε i : ℚ) else 0) s₂ : ℚ) : ℝ) =
        (if g₃ = g₀ then (ε s₃ : ℝ) else 0) + (if g₁ = g₀ then (ε s₁ : ℝ) else 0) := fun g₀ hg0 => by
    dsimp only [cyclicLap]
    rw [← hs₃, hs₁_prev, hgs₃, hgs₁, hgs₂]
    have hne : (some g₂ : Option (Fin g)) ≠ some g₀ := fun h => hg0 (Option.some.inj h).symm
    rw [ite_eq_right hne, mul_zero, sub_zero, Rat.cast_add]
    congr 1 <;> split_ifs <;> simp_all
  have hlap_t : ∀ (g₀ : Fin g), g₀ ≠ g₂ →
      ((cyclicLap next (fun i => if grp i = some g₀ then (ε i : ℚ) else 0) t₂ : ℚ) : ℝ) =
        (if grp (next t₂) = some g₀ then (ε (next t₂) : ℝ) else 0) +
        (if grp (next.symm t₂) = some g₀ then (ε (next.symm t₂) : ℝ) else 0) := fun g₀ hg0 => by
    dsimp only [cyclicLap]
    rw [hgt₂]
    have hne : (some g₂ : Option (Fin g)) ≠ some g₀ := fun h => hg0 (Option.some.inj h).symm
    rw [ite_eq_right hne, mul_zero, sub_zero, Rat.cast_add]
    congr 1 <;> split_ifs <;> simp
  have h1 := heq3 g₂ g₁ t₂ s₂ hgt₂ hgs₂
  have h3 := heq3 g₂ g₃ t₂ s₂ hgt₂ hgs₂
  rw [hlap_s g₁ h12, hlap_t g₁ h12, ite_eq_right h13.symm, ite_eq_left rfl, zero_add] at h1
  rw [hlap_s g₃ h23.symm, hlap_t g₃ h23.symm, ite_eq_left rfl, ite_eq_right h13, add_zero] at h3
  have hε_sq : ∀ i j, grp i = some j → (ε i : ℝ) * (ε i : ℝ) = 1 ∧ (ε i : ℝ) ≠ 0 := fun i j hij => by
    rcases hε_act i j hij with h | h <;> simp [h]
  have hσ_pm : ε t₂ * ε s₂ = 1 ∨ ε t₂ * ε s₂ = -1 := by
    rcases hε_act t₂ g₂ hgt₂ with h | h <;> rcases hε_act s₂ g₂ hgs₂ with h' | h' <;> simp [h, h']
  have h1_ne : ((if grp (next t₂) = some g₁ then (ε (next t₂) : ℝ) else 0) +
      (if grp (next.symm t₂) = some g₁ then (ε (next.symm t₂) : ℝ) else 0)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div] at h1
    have hnum := (div_eq_zero_iff.mp h1.symm).resolve_right (hK s₂).ne'
    exact mul_ne_zero (hε_sq s₂ g₂ hgs₂).2 (hε_sq s₁ g₁ hgs₁).2 hnum
  have h3_ne : ((if grp (next t₂) = some g₃ then (ε (next t₂) : ℝ) else 0) +
      (if grp (next.symm t₂) = some g₃ then (ε (next.symm t₂) : ℝ) else 0)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div] at h3
    have hnum := (div_eq_zero_iff.mp h3.symm).resolve_right (hK s₂).ne'
    exact mul_ne_zero (hε_sq s₂ g₂ hgs₂).2 (hε_sq s₃ g₃ hgs₃).2 hnum
  have hcases : (grp (next.symm t₂) = some g₁ ∧ grp (next t₂) = some g₃) ∨
      (grp (next t₂) = some g₁ ∧ grp (next.symm t₂) = some g₃) := by
    by_cases hp1 : grp (next.symm t₂) = some g₁
    · left; refine ⟨hp1, ?_⟩
      by_contra hn3
      have hp3 : grp (next.symm t₂) ≠ some g₃ := by rw [hp1]; simp [h13]
      exact h3_ne (by simp [hn3, hp3])
    · right
      have hn1 : grp (next t₂) = some g₁ := by
        by_contra hn1; exact h1_ne (by simp [hn1, hp1])
      refine ⟨hn1, ?_⟩
      by_contra hp3
      have hn3 : grp (next t₂) ≠ some g₃ := by rw [hn1]; simp [h13]
      exact h3_ne (by simp [hn3, hp3])
  have hsol : ∀ {a b : Fin N} (hga : grp a = some g₁) (hgb : grp b = some g₃)
      (heq1 : (ε t₂ : ℝ) * (ε a : ℝ) / K t₂ = (ε s₂ : ℝ) * (ε s₁ : ℝ) / K s₂)
      (heq3 : (ε t₂ : ℝ) * (ε b : ℝ) / K t₂ = (ε s₂ : ℝ) * (ε s₃ : ℝ) / K s₂),
      K t₂ = K s₂ ∧ ε a = ε t₂ * ε s₂ * ε s₁ ∧ ε b = ε t₂ * ε s₂ * ε s₃ := by
    intro a b hga hgb heq1 heq3
    have habs : |((ε t₂ : ℝ) * (ε a : ℝ)) / K t₂| = |((ε s₂ : ℝ) * (ε s₁ : ℝ)) / K s₂| :=
      congrArg abs heq1
    have hε_abs : ∀ i j, grp i = some j → |(ε i : ℝ)| = 1 := fun i j hij => by
      rcases hε_act i j hij with h | h <;> simp [h]
    rw [abs_div, abs_div, abs_mul, abs_mul, hε_abs t₂ g₂ hgt₂, hε_abs a g₁ hga,
      hε_abs s₂ g₂ hgs₂, hε_abs s₁ g₁ hgs₁, abs_of_pos (hK t₂), abs_of_pos (hK s₂),
      one_mul] at habs
    have hKeq : K t₂ = K s₂ := inv_injective (by simpa [one_div] using habs)
    rw [hKeq] at heq1 heq3
    have hnum1 : (ε t₂ : ℝ) * (ε a : ℝ) = (ε s₂ : ℝ) * (ε s₁ : ℝ) :=
      (div_left_inj₀ (hK s₂).ne').mp heq1
    have hnum3 : (ε t₂ : ℝ) * (ε b : ℝ) = (ε s₂ : ℝ) * (ε s₃ : ℝ) :=
      (div_left_inj₀ (hK s₂).ne').mp heq3
    have ha_eq : ε a = ε t₂ * ε s₂ * ε s₁ := by
      have hR : (ε a : ℝ) = (ε t₂ : ℝ) * (ε s₂ : ℝ) * (ε s₁ : ℝ) := by
        calc (ε a : ℝ) = ((ε t₂ : ℝ) * (ε t₂ : ℝ)) * (ε a : ℝ) := by rw [(hε_sq t₂ g₂ hgt₂).1, one_mul]
          _ = (ε t₂ : ℝ) * ((ε t₂ : ℝ) * (ε a : ℝ)) := by ring
          _ = (ε t₂ : ℝ) * ((ε s₂ : ℝ) * (ε s₁ : ℝ)) := by rw [hnum1]
          _ = _ := by ring
      exact_mod_cast hR
    have hb_eq : ε b = ε t₂ * ε s₂ * ε s₃ := by
      have hR : (ε b : ℝ) = (ε t₂ : ℝ) * (ε s₂ : ℝ) * (ε s₃ : ℝ) := by
        calc (ε b : ℝ) = ((ε t₂ : ℝ) * (ε t₂ : ℝ)) * (ε b : ℝ) := by rw [(hε_sq t₂ g₂ hgt₂).1, one_mul]
          _ = (ε t₂ : ℝ) * ((ε t₂ : ℝ) * (ε b : ℝ)) := by ring
          _ = (ε t₂ : ℝ) * ((ε s₂ : ℝ) * (ε s₃ : ℝ)) := by rw [hnum3]
          _ = _ := by ring
      exact_mod_cast hR
    exact ⟨hKeq, ha_eq, hb_eq⟩
  rcases hcases with ⟨hp1, hn3⟩ | ⟨hn1, hp3⟩
  · have hn1 : grp (next t₂) ≠ some g₁ := by rw [hn3]; simp [h13.symm]
    have hp3 : grp (next.symm t₂) ≠ some g₃ := by rw [hp1]; simp [h13]
    rw [ite_eq_right hn1, ite_eq_left hp1, zero_add] at h1
    rw [ite_eq_left hn3, ite_eq_right hp3, add_zero] at h3
    obtain ⟨hKeq, ha, hb⟩ := hsol hp1 hn3 h1 h3
    exact ⟨hKeq, hσ_pm, Or.inl ⟨hp1, hn3, ha, hb⟩⟩
  · have hp1 : grp (next.symm t₂) ≠ some g₁ := by rw [hp3]; simp [h13.symm]
    have hn3 : grp (next t₂) ≠ some g₃ := by rw [hn1]; simp [h13]
    rw [ite_eq_left hn1, ite_eq_right hp1, add_zero] at h1
    rw [ite_eq_right hn3, ite_eq_left hp3, zero_add] at h3
    obtain ⟨hKeq, ha, hb⟩ := hsol hn1 hp3 h1 h3
    exact ⟨hKeq, hσ_pm, Or.inr ⟨hn1, hp3, ha, hb⟩⟩

/-- **Schedule & Scale Recovery from Adjacent Kicks (`R08` L99)**:
If `γ > 1`, `A, B > 0`, `d, d' ∈ {.constant, .alternating γ}`, and an adjacent pair of kicks on
`d` matches an adjacent pair of kicks on `d'` (in either order), then `d' = d ∧ B = A`. -/
theorem schedule_and_scale_eq_of_adjacent_kicks {γ A B : ℝ} (hγ : 1 < γ) (hA : 0 < A) (hB : 0 < B)
    {d d' : SineSchedule} (hd : d = .constant ∨ d = .alternating γ)
    (hd' : d' = .constant ∨ d' = .alternating γ) {i j : ℕ}
    (hkicks : (A * d.entry i = B * d'.entry j ∧ A * d.entry (i + 1) = B * d'.entry (j + 1)) ∨
              (A * d.entry i = B * d'.entry (j + 1) ∧ A * d.entry (i + 1) = B * d'.entry j)) :
    d' = d ∧ B = A := by
  have halt_pair : ∀ k : ℕ, ((SineSchedule.alternating γ).entry k = 1 ∧
      (SineSchedule.alternating γ).entry (k + 1) = γ) ∨
      ((SineSchedule.alternating γ).entry k = γ ∧
      (SineSchedule.alternating γ).entry (k + 1) = 1) := fun k => by
    simp only [SineSchedule.entry]
    by_cases h : k % 2 = 0
    · left; refine ⟨by simp [h], by simp [show (k + 1) % 2 ≠ 0 by omega]⟩
    · right; refine ⟨by simp [h], by simp [show (k + 1) % 2 = 0 by omega]⟩
  rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
  · simp only [SineSchedule.entry, mul_one] at hkicks
    exact ⟨rfl, by rcases hkicks with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith⟩
  · have hconst : ∀ k, SineSchedule.constant.entry k = 1 := fun _ => rfl
    rcases halt_pair j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hkicks with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [hconst, h1, h2] at ha hb <;> nlinarith
  · have hconst : ∀ k, SineSchedule.constant.entry k = 1 := fun _ => rfl
    rcases halt_pair i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hkicks with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [hconst, h1, h2] at ha hb <;> nlinarith
  · refine ⟨rfl, ?_⟩
    rcases halt_pair i with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
    rcases halt_pair j with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;>
    rcases hkicks with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [hi1, hi2, hj1, hj2] at ha hb <;> nlinarith

/-! ### Symmetry algebra & 4-phase orbit identification (`R08` L99) -/

lemma scheduleNeg_involutive (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleNeg d (scheduleNeg d x) = x := by
  rcases x with ⟨i, q, p⟩; simp [scheduleNeg]

lemma scheduleRev_involutive (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleRev d (scheduleRev d x) = x := by
  rcases x with ⟨i, q, p⟩
  refine Prod.ext ?_ rfl
  apply Fin.ext
  cases d <;> simp only [scheduleRev, SineSchedule.period] <;> omega

lemma scheduleMap_comm_scheduleNeg (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleMap A d (scheduleNeg d x) = scheduleNeg d (scheduleMap A d x) := by
  rcases x with ⟨i, q, p⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (-q) + (-q) - (-p) + ((A * d.entry i.val * sineRad (-q) : ℝ) : RadianCircle) =
    -(q + q - p + ((A * d.entry i.val * sineRad q : ℝ) : RadianCircle))
  have hsin : sineRad (-q) = -sineRad q := by
    induction q using QuotientAddGroup.induction_on with
    | H r => change Real.sin (-r) = -Real.sin r; exact Real.sin_neg r
  rw [hsin, mul_neg, QuotientAddGroup.mk_neg]; abel

lemma scheduleNeg_comm_scheduleRev (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleNeg d (scheduleRev d x) = scheduleRev d (scheduleNeg d x) := by
  rcases x with ⟨i, q, p⟩; simp [scheduleNeg, scheduleRev]

lemma scheduleMap_scheduleInvMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleMap A d (scheduleInvMap A d x) = x := by
  rcases x with ⟨i, q, p⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply Fin.ext
    cases d <;> simp only [scheduleInvMap, scheduleRev, scheduleMap, SineSchedule.period] <;> omega
  · dsimp only [scheduleInvMap, scheduleRev, scheduleMap]
    have hent : d.entry ((i.val + d.period - 1) % d.period) =
        d.entry ((((i.val + d.period - 1) % d.period + 1) % d.period + d.period - 1) % d.period) := by
      congr 1; cases d <;> simp only [SineSchedule.period] <;> omega
    rw [← hent]; abel

lemma scheduleInvMap_scheduleMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleInvMap A d (scheduleMap A d x) = x := by
  have h1 := scheduleMap_scheduleInvMap A d (scheduleRev d x)
  have h2 := congrArg (scheduleRev d) h1
  simpa [scheduleInvMap, scheduleRev_involutive] using h2

/-- **Orbit Identification (`R08` L99)**:
If `z` is `n`-periodic (`n > 0`) and `w` is `m`-periodic (`m > 0`) under `F = scheduleMap A d`,
and at some dates `s, r` the states `F^r w` or `J (F^{r+1} w)` agree with `N^e (F^s z)`, then
`w = N^e (J^f (F^l z))` for some `f : Fin 2` and `l : ℕ`. -/
theorem orbit_match_of_synchronized_state {A : ℝ} {d : SineSchedule}
    {z w : Fin d.period × RadianTorus} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hz : (scheduleMap A d)^[n] z = z) (hw : (scheduleMap A d)^[m] w = w)
    {s r : ℕ} {e : Fin 2}
    (hmatch :
      (scheduleMap A d)^[r] w = (scheduleNeg d)^[e.val] ((scheduleMap A d)^[s] z) ∨
      scheduleRev d ((scheduleMap A d)^[r + 1] w) =
        (scheduleNeg d)^[e.val] ((scheduleMap A d)^[s] z)) :
    ∃ (f : Fin 2) (l : ℕ),
      w = (scheduleNeg d)^[e.val] ((scheduleRev d)^[f.val] ((scheduleMap A d)^[l] z)) := by
  have hF_iter_N : ∀ (k : ℕ) (x : Fin d.period × RadianTorus),
      (scheduleMap A d)^[k] ((scheduleNeg d)^[e.val] x) =
        (scheduleNeg d)^[e.val] ((scheduleMap A d)^[k] x) := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      fin_cases e
      · rfl
      · exact scheduleMap_comm_scheduleNeg A d _
  have hF_iter_J : ∀ (k : ℕ) (x : Fin d.period × RadianTorus),
      (scheduleMap A d)^[k] (scheduleRev d x) =
        scheduleRev d ((scheduleInvMap A d)^[k] x) := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [scheduleInvMap, scheduleRev_involutive]
  have hFinv_iter : ∀ (k : ℕ) (x : Fin d.period × RadianTorus),
      (scheduleInvMap A d)^[k] ((scheduleMap A d)^[k] x) = x := fun k x => by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', scheduleInvMap_scheduleMap, ih]
  have hw_mul : ∀ (q : ℕ), (scheduleMap A d)^[q * m] w = w := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hw, ih]
  have hz_mul : ∀ (q : ℕ), (scheduleMap A d)^[q * n] z = z := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hz, ih]
  rcases hmatch with hfwd | hrev
  · let k := (r + 1) * m - r
    have hkr : k + r = (r + 1) * m := by
      have : r ≤ (r + 1) * m := le_trans (Nat.le_succ r) (Nat.le_mul_of_pos_right _ hm)
      omega
    refine ⟨0, k + s, ?_⟩
    have h1 := congrArg ((scheduleMap A d)^[k]) hfwd
    rw [← Function.iterate_add_apply, hkr, hw_mul (r + 1), hF_iter_N,
      ← Function.iterate_add_apply] at h1
    simpa using h1
  · have hstep := congrArg (scheduleRev d) hrev
    rw [scheduleRev_involutive] at hstep
    let k := (r + 2) * m - (r + 1)
    have hkr : k + (r + 1) = (r + 2) * m := by
      have : r + 1 ≤ (r + 2) * m := le_trans (Nat.le_succ (r + 1)) (Nat.le_mul_of_pos_right _ hm)
      omega
    have h1 := congrArg ((scheduleMap A d)^[k]) hstep
    rw [← Function.iterate_add_apply, hkr, hw_mul (r + 2)] at h1
    have hcomm_NJ : scheduleRev d ((scheduleNeg d)^[e.val] ((scheduleMap A d)^[s] z)) =
        (scheduleNeg d)^[e.val] (scheduleRev d ((scheduleMap A d)^[s] z)) := by
      fin_cases e
      · rfl
      · exact (scheduleNeg_comm_scheduleRev d _).symm
    rw [hcomm_NJ, hF_iter_N, hF_iter_J] at h1
    let q := k + 1
    let l := q * n + s - k
    have hl : k + l = q * n + s := by
      have : k ≤ q * n := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right q hn)
      omega
    have hinv_eq : (scheduleInvMap A d)^[k] ((scheduleMap A d)^[s] z) = (scheduleMap A d)^[l] z := by
      have hzs : (scheduleMap A d)^[s] z = (scheduleMap A d)^[k] ((scheduleMap A d)^[l] z) := by
        rw [← Function.iterate_add_apply, hl, add_comm, Function.iterate_add_apply, hz_mul q]
      rw [hzs, hFinv_iter]
    refine ⟨1, l, ?_⟩
    simpa [hinv_eq] using h1

end AdjacentKickAndOrbitMatch

end SmallParameterStandardMap.Rigidity.R08
