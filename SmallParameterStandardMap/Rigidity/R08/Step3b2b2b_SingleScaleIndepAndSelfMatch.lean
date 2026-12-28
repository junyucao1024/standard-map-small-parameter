module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b2a_SingleScaleCRS

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b2b, `≤ 600` lines): Single-Scale Independence & 4-Phase Self-Match

1. Canonical exclusion set `D_exc_1_R08 γ hγ` with projection lemmas (`countable`, `subset`,
   `deriv_ne_zero`, `common_germ`, `period_eq`).
2. `singleScale_four_phase_all_active` (`R08` L81, L85): any saddle branch with `4 ≤ b.n`
   whose first 4 phases avoid `{0, π}` and are pairwise sign-distinct has all 4 sites active
   (`holoGermDeriv L ≠ 0`).
3. `singleScale_nonconst_L_ratIndep` (`R08` L85): any finite collection of active single-scale
   sites at `A₀` with pairwise sign-distinct phases is `ℚ`-linearly independent modulo `ℂ`.
4. `fourPhase_self_match_orbit_id` (`R08` L99): at `A ∈ Ioi 0 \ D_exc_1_R08 γ hγ`, equal
   saddle return traces with 4 nondegenerate phases on `z` force `n = m` and
   `w = N^e (J^f (F^l z))` (exported for `Step4b` and `R10`).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators Topology

section CanonicalDExc1

/-- Canonical first-stage countable exclusion set `D_exc_1_R08 γ hγ ⊆ Ioi 0`. -/
def D_exc_1_R08 (γ : ℝ) (hγ : 1 < γ) : Set ℝ :=
  (exists_D_exc_1 γ hγ).choose

lemma D_exc_1_R08_countable {γ : ℝ} (hγ : 1 < γ) : (D_exc_1_R08 γ hγ).Countable :=
  (exists_D_exc_1 γ hγ).choose_spec.1

lemma D_exc_1_R08_subset {γ : ℝ} (hγ : 1 < γ) : D_exc_1_R08 γ hγ ⊆ Ioi 0 :=
  (exists_D_exc_1 γ hγ).choose_spec.2.1

lemma D_exc_1_R08_deriv_ne_zero {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) (b : SaddleBranch d) {A : ℝ}
    (hA : 0 < A) (hnot : A ∉ D_exc_1_R08 γ hγ) (hIoo : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    deriv b.rTrace A ≠ 0 :=
  (exists_D_exc_1 γ hγ).choose_spec.2.2.1 d hd b A hA hnot hIoo

lemma D_exc_1_R08_common_germ {γ : ℝ} (hγ : 1 < γ) {A B : ℝ}
    (hA : 0 < A) (hnot : A ∉ D_exc_1_R08 γ hγ) (hB : 0 < B)
    (hex : ∃ (d₁ d₂ : SineSchedule), (d₁ = .constant ∨ d₁ = .alternating γ) ∧
      (d₂ = .constant ∨ d₂ = .alternating γ) ∧
      ∃ (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂),
        A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) ∧ B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) ∧
        b₁.rTrace A = b₂.rTrace B) :
    ∃ (φ : ℂ → ℂ), AnalyticAt ℂ φ (A : ℂ) ∧ φ (A : ℂ) = (B : ℂ) ∧ deriv φ (A : ℂ) ≠ 0 ∧
      (B = A → φ =ᶠ[𝓝 (A : ℂ)] id) ∧
      ∀ (d₁ d₂ : SineSchedule), (d₁ = .constant ∨ d₁ = .alternating γ) →
        (d₂ = .constant ∨ d₂ = .alternating γ) →
        ∀ (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂),
          A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) → B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) →
          b₁.rTrace A = b₂.rTrace B →
          (fun z => b₂.cTrace (φ z)) =ᶠ[𝓝 (A : ℂ)] b₁.cTrace :=
  (exists_D_exc_1 γ hγ).choose_spec.2.2.2.1 A B hA hnot hB hex

lemma D_exc_1_R08_period_eq {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) {A : ℝ}
    (hA : 0 < A) (hnot : A ∉ D_exc_1_R08 γ hγ)
    {z w : Fin d.period × RadianTorus} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hz : (scheduleMap A d)^[n] z = z) (hw : (scheduleMap A d)^[m] w = w)
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace|)
    (htr : (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
      (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) w m).trace) :
    n = m :=
  (exists_D_exc_1 γ hγ).choose_spec.2.2.2.2 d hd A hA hnot z w n m hn hm hz hw hhyp htr

end CanonicalDExc1

section SingleScaleIndep

private lemma saddleBranch_cyclic_holoGerm_at {d : SineSchedule} (b : SaddleBranch d)
    {A₀ : ℝ} (hA : b.A₀ = A₀) :
    ∃ c_shift : Fin b.n → ℂ,
      let z₀ : ℂ := (A₀ : ℂ)
      let x : Fin b.n → HoloGerm z₀ :=
        fun j => mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (hA ▸ Metric.mem_ball_self b.hr))
      ∀ j : Fin b.n,
        x (finNext b.hn j) + x ((finNext b.hn).symm j) - (2 : ℤ) • x j +
          algebraMap ℂ (HoloGerm z₀) (c_shift j) =
          (holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d.entry (b.i₀.val + j.val) : ℂ)) *
            holoGermSin (x j) := by
  subst hA; exact saddleBranch_cyclic_holoGerm b

/-- **Single-Scale 4-Phase Activity (`R08` L81, L85)**:
On any saddle branch `b` with `4 ≤ b.n` whose first 4 phases avoid `{0, π}` and are pairwise
distinct up to sign mod `2π`, all 4 sites have nonconstant `L_m = A * d_m * sin(x_m)`. -/
theorem singleScale_four_phase_all_active {d : SineSchedule} (hd : ∀ k, 0 < d.entry k)
    (b : SaddleBranch d) (h4 : 4 ≤ b.n)
    (havoid : ∀ m : Fin 4,
      ((b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) ≠ 0 ∧
      ((b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) ≠ (Real.pi : RadianCircle))
    (hdist : ∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ →
      ((b.cPhase ⟨m₁.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) ≠
        ((b.cPhase ⟨m₂.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) ∧
      ((b.cPhase ⟨m₁.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) ≠
        -((b.cPhase ⟨m₂.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle)) :
    ∀ m : Fin 4,
      holoGermDeriv (b.A₀ : ℂ)
        (holoGermVar (b.A₀ : ℂ) * algebraMap ℂ (HoloGerm (b.A₀ : ℂ)) (d.entry (b.i₀.val + m.val) : ℂ) *
          holoGermSin (mkHoloGerm (b.cPhase ⟨m.val, by omega⟩)
            (b.cPhase_analyticAt _ (Metric.mem_ball_self b.hr)))) ≠ 0 := by
  let z₀ : ℂ := (b.A₀ : ℂ)
  let x : Fin b.n → HoloGerm z₀ :=
    fun j => mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (Metric.mem_ball_self b.hr))
  let d_val : Fin b.n → ℂ := fun j => (d.entry (b.i₀.val + j.val) : ℂ)
  have hd_ne : ∀ j, d_val j ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hd _).ne'
  obtain ⟨c_shift, hrec0⟩ := saddleBranch_cyclic_holoGerm b
  have hrec : ∀ j : Fin b.n,
      x (finNext b.hn j) + x ((finNext b.hn).symm j) - (2 : ℤ) • x j +
        algebraMap ℂ (HoloGerm z₀) (c_shift j) =
        holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val j) * holoGermSin (x j) := hrec0
  obtain ⟨r, u, P, c, hu_ind_mod, hu_algInd, hEu_alg, hx_eq, hconst_sin⟩ :=
    singleScale_crs_data (finNext b.hn) x d_val hd_ne c_shift hrec
  let S : CyclicRelativeSystem z₀ :=
    { N := b.n, next := finNext b.hn, x := x
      hx_real := fun j => by
        change (b.cPhase j (b.A₀ : ℂ)).im = 0; rw [saddleBranch_cPhase_real_at_A0 b j, Complex.ofReal_im]
      K_holo := fun j => holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val j)
      K_real := fun j => b.A₀ * d.entry (b.i₀.val + j.val)
      hK_pos := fun j => mul_pos b.hA₀_pos (hd _)
      hK_eval := fun j => by
        simp only [map_mul]; change (b.A₀ : ℂ) * (d.entry (b.i₀.val + j.val) : ℂ) = _
        rw [Complex.ofReal_mul]
      c_shift := c_shift, hrec := hrec
      k := IntermediateField.adjoin ℂ ({algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermVar z₀)} : Set _)
      hK_mem := fun j => by
        simp only [map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.mul_mem _ (IntermediateField.subset_adjoin ℂ _ rfl)
          (IntermediateField.algebraMap_mem _ _)
      r := r, u := u, hu_ind := hu_algInd, hEu_alg := hEu_alg
      P := P, x₀ := fun j => algebraMap ℂ (HoloGerm z₀) (c j)
      hx₀_mem := fun j => by
        rw [← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.algebraMap_mem _ _
      hEx₀_mem := fun j => by
        rw [holoGermExpI_const, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.algebraMap_mem _ _
      hx_decomp := hx_eq }
  obtain ⟨AG⟩ := classify_active_groups S
  have : CharZero S.k := charZero_of_injective_algebraMap (algebraMap ℂ S.k).injective
  have hP_ne : ∀ m : Fin 4, ∃ l : Fin r, P ⟨m.val, by omega⟩ l ≠ 0 := fun m => by
    by_contra hall; push Not at hall
    have hs0 := hconst_sin ⟨m.val, by omega⟩ hall
    have hre : evalHoloGerm z₀ (x ⟨m.val, by omega⟩) =
        (((b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ)).re : ℝ) : ℂ) := by
      change b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ) = _
      rw [saddleBranch_cPhase_real_at_A0 b _, Complex.ofReal_re]
    rw [hre] at hs0
    rcases real_sin_zero_imp_zero_or_pi hs0 with h0 | hpi
    · exact (havoid m).1 h0
    · exact (havoid m).2 hpi
  have hact_ex : ∃ i_act : Fin b.n, AG.grp i_act ≠ none := by
    by_contra hall; push Not at hall
    have hlap0 : ∀ (l : Fin r) (i : Fin b.n), cyclicLap (finNext b.hn) (fun j => (P j l : ℚ)) i = 0 :=
      fun l i => by
        have ha0 := congrFun ((AG.hgrp_none i).mp (hall i)) l
        exact Rat.cast_eq_zero.mp ((div_eq_zero_iff.mp ha0).resolve_right (S.Kval_ne_zero i))
    have hP_const : ∀ (i : Fin b.n) (l : Fin r), P i l = P ⟨0, by omega⟩ l := fun i l => by
      have hconst := eq_next_of_mul_cyclicLap_eq_zero (finNext b.hn) (fun j => (P j l : ℚ))
        (fun j => by rw [hlap0 l j, mul_zero])
      have hstep : ∀ k : ℕ, (P ((finNext b.hn)^[k] ⟨0, by omega⟩) l : ℚ) = P ⟨0, by omega⟩ l := fun k => by
        induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', hconst, ih]
      have hiter : ∀ k : ℕ, ((finNext b.hn)^[k] ⟨0, by omega⟩).val = k % b.n := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply']; change (((finNext b.hn)^[k] ⟨0, by omega⟩).val + 1) % b.n = _
          rw [ih, Nat.mod_add_mod]
      have hhi : (finNext b.hn)^[i.val] ⟨0, by omega⟩ = i :=
        Fin.ext (by rw [hiter i.val, Nat.mod_eq_of_lt i.isLt])
      have hq := hstep i.val; rw [hhi] at hq; exact_mod_cast hq
    have hL_const : ∀ j : Fin b.n, ∃ Lc : ℂ,
        holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val j) * holoGermSin (x j) =
          algebraMap ℂ (HoloGerm z₀) Lc := fun j => by
      refine ⟨c (finNext b.hn j) + c ((finNext b.hn).symm j) - 2 * c j + c_shift j, ?_⟩
      rw [← hrec j, hx_eq (finNext b.hn j), hx_eq ((finNext b.hn).symm j), hx_eq j]
      have h1 : (∑ l, P (finNext b.hn j) l • u l) = ∑ l, P j l • u l :=
        Finset.sum_congr rfl fun l _ => by rw [hP_const _ l, hP_const j l]
      have h2 : (∑ l, P ((finNext b.hn).symm j) l • u l) = ∑ l, P j l • u l :=
        Finset.sum_congr rfl fun l _ => by rw [hP_const _ l, hP_const j l]
      rw [h1, h2, map_add, map_sub, map_add, map_mul, map_ofNat]
      simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    have hdiff_pi : ∀ m : Fin 4,
        ((b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) =
          ((b.cPhase ⟨0, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) ∨
        ((b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) =
          ((b.cPhase ⟨0, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) + (Real.pi : RadianCircle) := fun m => by
      obtain ⟨L₁, hL₁⟩ := hL_const ⟨m.val, by omega⟩
      obtain ⟨L₂, hL₂⟩ := hL_const ⟨0, by omega⟩
      have hdiff : x ⟨m.val, by omega⟩ - x ⟨0, by omega⟩ =
          algebraMap ℂ (HoloGerm z₀) (c ⟨m.val, by omega⟩ - c ⟨0, by omega⟩) := by
        rw [hx_eq _, hx_eq _, map_sub]
        have hs : (∑ l, P ⟨m.val, by omega⟩ l • u l) = ∑ l, P ⟨0, by omega⟩ l • u l :=
          Finset.sum_congr rfl fun l _ => by rw [hP_const _ l]
        rw [hs]; ring
      have hs0 := sin_diff_zero_of_const_L_and_diff (hd_ne _) (hd_ne _) hdiff hL₁ hL₂
      have hre : evalHoloGerm z₀ (x ⟨m.val, by omega⟩) - evalHoloGerm z₀ (x ⟨0, by omega⟩) =
          (((b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ)).re -
            (b.cPhase ⟨0, by omega⟩ (b.A₀ : ℂ)).re : ℝ) : ℂ) := by
        change b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ) - b.cPhase ⟨0, by omega⟩ (b.A₀ : ℂ) = _
        rw [saddleBranch_cPhase_real_at_A0 b _, saddleBranch_cPhase_real_at_A0 b _,
          Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_sub]
      rw [hre] at hs0
      have hsub_eq : (((b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ)).re -
          (b.cPhase ⟨0, by omega⟩ (b.A₀ : ℂ)).re : ℝ) : RadianCircle) =
          ((b.cPhase ⟨m.val, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) -
            ((b.cPhase ⟨0, by omega⟩ (b.A₀ : ℂ)).re : RadianCircle) :=
        map_sub (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) _ _
      rcases real_sin_zero_imp_zero_or_pi hs0 with h0 | hpi
      · left; rw [hsub_eq] at h0; exact sub_eq_zero.mp h0
      · right; rw [hsub_eq] at hpi; exact eq_add_of_sub_eq' hpi
    have h1 := (hdiff_pi 1).resolve_left (hdist 1 0 (by decide)).1
    have h2 := (hdiff_pi 2).resolve_left (hdist 2 0 (by decide)).1
    exact (hdist 1 2 (by decide)).1 (h1.trans h2.symm)
  obtain ⟨i_act, hi_act⟩ := hact_ex
  intro m hder0
  have hm_lt : m.val < b.n := by omega
  have hgm_ne : AG.grp ⟨m.val, hm_lt⟩ ≠ none := fun hnone => by
    obtain ⟨l₀, hl₀⟩ := hP_ne m
    have hsame : ∃ t : ℕ, (finNext b.hn)^[t] i_act = ⟨m.val, hm_lt⟩ := by
      let t := (m.val + b.n - i_act.val) % b.n
      refine ⟨t, Fin.ext ?_⟩
      have hiter : ∀ k : ℕ, ((finNext b.hn)^[k] i_act).val = (i_act.val + k) % b.n := fun k => by
        induction k with
        | zero => simp [Nat.mod_eq_of_lt i_act.isLt]
        | succ k ih =>
          rw [Function.iterate_succ_apply']; change (((finNext b.hn)^[k] i_act).val + 1) % b.n = _
          rw [ih, Nat.mod_add_mod, Nat.add_assoc]
      rw [hiter t]; dsimp only [t]
      rw [Nat.add_mod_mod, show i_act.val + (m.val + b.n - i_act.val) = m.val + b.n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
    have h0 := inactive_rows_zero_on_active_block S.next (fun i l => (S.P i l : ℚ))
      AG.rep AG.grp (fun i => (AG.ε i : ℚ))
      (fun i j hij l => by exact_mod_cast AG.hactive_row i j hij l)
      (fun i hi l => by
        have ha0 := congrFun ((AG.hgrp_none i).mp hi) l
        exact Rat.cast_eq_zero.mp ((div_eq_zero_iff.mp ha0).resolve_right (S.Kval_ne_zero i)))
      (fun j₀ => by
        obtain ⟨y, hy⟩ := AG.he_mem j₀
        exact ⟨y, fun i => by have := hy i; split_ifs at this ⊢ <;> simpa using this⟩)
      hi_act hnone hsame l₀
    exact hl₀ (by exact_mod_cast h0)
  have hL_sum : holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val ⟨m.val, hm_lt⟩) *
      holoGermSin (x ⟨m.val, hm_lt⟩) =
      (∑ l : Fin r, (P (finNext b.hn ⟨m.val, hm_lt⟩) l +
        P ((finNext b.hn).symm ⟨m.val, hm_lt⟩) l - 2 * P ⟨m.val, hm_lt⟩ l) • u l) +
      algebraMap ℂ (HoloGerm z₀) (c (finNext b.hn ⟨m.val, hm_lt⟩) +
        c ((finNext b.hn).symm ⟨m.val, hm_lt⟩) - 2 * c ⟨m.val, hm_lt⟩ +
        c_shift ⟨m.val, hm_lt⟩) := by
    rw [← hrec _, hx_eq _, hx_eq _, hx_eq _, map_add, map_sub, map_add, map_mul, map_ofNat]
    have hsum_comb : (∑ l, P (finNext b.hn ⟨m.val, hm_lt⟩) l • u l) +
        (∑ l, P ((finNext b.hn).symm ⟨m.val, hm_lt⟩) l • u l) -
        (2 : ℤ) • (∑ l, P ⟨m.val, hm_lt⟩ l • u l) =
        ∑ l : Fin r, (P (finNext b.hn ⟨m.val, hm_lt⟩) l +
          P ((finNext b.hn).symm ⟨m.val, hm_lt⟩) l - 2 * P ⟨m.val, hm_lt⟩ l) • u l := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by
        simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
    rw [← hsum_comb]; simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  have hder0' : holoGermDeriv z₀ (holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val ⟨m.val, hm_lt⟩) *
      holoGermSin (x ⟨m.val, hm_lt⟩)) = 0 := hder0
  rw [hL_sum, map_add, (holoGermDeriv z₀).map_algebraMap, add_zero] at hder0'
  have hcoeff0 : (fun l : Fin r => P (finNext b.hn ⟨m.val, hm_lt⟩) l +
      P ((finNext b.hn).symm ⟨m.val, hm_lt⟩) l - 2 * P ⟨m.val, hm_lt⟩ l) = 0 := by
    by_contra hne; exact hu_ind_mod _ hne hder0'
  have ha0 : S.aCoeff ⟨m.val, hm_lt⟩ = 0 := funext fun l => by
    have hl := congrFun hcoeff0 l; simp only [Pi.zero_apply] at hl
    have hlap : cyclicLap (finNext b.hn) (fun j => (P j l : ℚ)) ⟨m.val, hm_lt⟩ = 0 := by
      dsimp only [cyclicLap]; exact_mod_cast hl
    change ((cyclicLap (finNext b.hn) (fun j => (P j l : ℚ)) ⟨m.val, hm_lt⟩ : ℚ) : S.k) /
      S.Kval _ = 0
    rw [hlap, Rat.cast_zero, zero_div]
  exact hgm_ne ((AG.hgrp_none _).mpr ha0)

/-- **Single-Scale Active Independence (`R08` L85)**:
Given any finite family of single-scale branches `b : Fin M → SaddleBranch d` at the same `A₀ > 0`
and sites `site m : Fin (b m).n` with nonconstant `L`-germs (`holoGermDeriv L ≠ 0`) and pairwise
distinct real phases up to sign modulo `2π`, the phase germs are `ℚ`-linearly independent mod `ℂ`. -/
theorem singleScale_nonconst_L_ratIndep {d : SineSchedule} (hd : ∀ k, 0 < d.entry k)
    {A₀ : ℝ} (hA₀ : 0 < A₀) {M : ℕ}
    (b : Fin M → SaddleBranch d) (hA : ∀ m : Fin M, (b m).A₀ = A₀)
    (site : ∀ m : Fin M, Fin (b m).n)
    (hL_nc : ∀ m : Fin M,
      holoGermDeriv (A₀ : ℂ)
        (holoGermVar (A₀ : ℂ) * algebraMap ℂ (HoloGerm (A₀ : ℂ)) (d.entry ((b m).i₀.val + (site m).val) : ℂ) *
          holoGermSin (mkHoloGerm ((b m).cPhase (site m))
            ((b m).cPhase_analyticAt (site m) (by rw [hA m]; exact Metric.mem_ball_self (b m).hr)))) ≠ 0)
    (hdist : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ →
      (((b m₁).cPhase (site m₁) (A₀ : ℂ)).re : RadianCircle) ≠
        (((b m₂).cPhase (site m₂) (A₀ : ℂ)).re : RadianCircle) ∧
      (((b m₁).cPhase (site m₁) (A₀ : ℂ)).re : RadianCircle) ≠
        -(((b m₂).cPhase (site m₂) (A₀ : ℂ)).re : RadianCircle))
    (q : Fin M → ℚ) (c₀ : ℂ)
    (hrel : ∑ m : Fin M, algebraMap ℂ (MeroGerm (A₀ : ℂ)) (q m : ℂ) *
        algebraMap (HoloGerm (A₀ : ℂ)) (MeroGerm (A₀ : ℂ))
          (mkHoloGerm ((b m).cPhase (site m))
            ((b m).cPhase_analyticAt (site m) (by rw [hA m]; exact Metric.mem_ball_self (b m).hr))) =
        algebraMap ℂ (MeroGerm (A₀ : ℂ)) c₀) :
    ∀ m : Fin M, q m = 0 := by
  let z₀ : ℂ := (A₀ : ℂ)
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let N := Fintype.card ((m : Fin M) × Fin (b m).n)
  let e : ((m : Fin M) × Fin (b m).n) ≃ Fin N := Fintype.equivFin _
  let next : Equiv.Perm (Fin N) :=
    e.symm.trans ((Equiv.sigmaCongrRight fun m => finNext (b m).hn).trans e)
  have hnext_apply : ∀ (m : Fin M) (j : Fin (b m).n),
      next (e ⟨m, j⟩) = e ⟨m, finNext (b m).hn j⟩ := fun m j => by simp [next]
  have hnext_symm : ∀ (m : Fin M) (j : Fin (b m).n),
      next.symm (e ⟨m, j⟩) = e ⟨m, (finNext (b m).hn).symm j⟩ := fun m j => by simp [next]
  let x : Fin N → HoloGerm z₀ := fun s =>
    let p := e.symm s
    mkHoloGerm ((b p.1).cPhase p.2)
      ((b p.1).cPhase_analyticAt p.2 (by rw [hA p.1]; exact Metric.mem_ball_self (b p.1).hr))
  let d_val : Fin N → ℂ := fun s => let p := e.symm s; (d.entry ((b p.1).i₀.val + p.2.val) : ℂ)
  have hd_ne : ∀ s, d_val s ≠ 0 := fun s => Complex.ofReal_ne_zero.mpr (hd _).ne'
  choose c_b hc_b using fun m : Fin M => saddleBranch_cyclic_holoGerm_at (b m) (hA m)
  let c_shift : Fin N → ℂ := fun s => let p := e.symm s; c_b p.1 p.2
  have hrec : ∀ s : Fin N,
      x (next s) + x (next.symm s) - (2 : ℤ) • x s + algebraMap ℂ (HoloGerm z₀) (c_shift s) =
        holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val s) * holoGermSin (x s) := fun s => by
    obtain ⟨⟨m, j⟩, rfl⟩ := e.surjective s
    rw [hnext_apply, hnext_symm]
    have hx_ev : ∀ j' : Fin (b m).n, x (e ⟨m, j'⟩) =
        mkHoloGerm ((b m).cPhase j')
          ((b m).cPhase_analyticAt j' (by rw [hA m]; exact Metric.mem_ball_self (b m).hr)) :=
      fun j' => by dsimp only [x]; rw [Equiv.symm_apply_apply]
    have hd_ev : d_val (e ⟨m, j⟩) = (d.entry ((b m).i₀.val + j.val) : ℂ) := by
      dsimp only [d_val]; rw [Equiv.symm_apply_apply]
    have hc_ev : c_shift (e ⟨m, j⟩) = c_b m j := by dsimp only [c_shift]; rw [Equiv.symm_apply_apply]
    rw [hx_ev, hx_ev, hx_ev, hd_ev, hc_ev]; exact hc_b m j
  obtain ⟨r, u, P, c, hu_ind_mod, hu_algInd, hEu_alg, hx_eq, _⟩ :=
    singleScale_crs_data next x d_val hd_ne c_shift hrec
  let S : CyclicRelativeSystem z₀ :=
    { N := N, next := next, x := x
      hx_real := fun s => by
        obtain ⟨⟨m, j⟩, rfl⟩ := e.surjective s
        have hx_ev : x (e ⟨m, j⟩) = mkHoloGerm ((b m).cPhase j)
            ((b m).cPhase_analyticAt j (by rw [hA m]; exact Metric.mem_ball_self (b m).hr)) := by
          dsimp only [x]; rw [Equiv.symm_apply_apply]
        rw [hx_ev]; change ((b m).cPhase j (A₀ : ℂ)).im = 0
        rw [← hA m, saddleBranch_cPhase_real_at_A0 (b m) j, Complex.ofReal_im]
      K_holo := fun s => holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val s)
      K_real := fun s => let p := e.symm s; A₀ * d.entry ((b p.1).i₀.val + p.2.val)
      hK_pos := fun s => mul_pos hA₀ (hd _)
      hK_eval := fun s => by
        simp only [map_mul]; change (A₀ : ℂ) * d_val s = _; dsimp only [d_val]; rw [Complex.ofReal_mul]
      c_shift := c_shift, hrec := hrec
      k := IntermediateField.adjoin ℂ ({ι (holoGermVar z₀)} : Set _)
      hK_mem := fun s => by
        simp only [map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.mul_mem _ (IntermediateField.subset_adjoin ℂ _ rfl)
          (IntermediateField.algebraMap_mem _ _)
      r := r, u := u, hu_ind := hu_algInd, hEu_alg := hEu_alg
      P := P, x₀ := fun s => algebraMap ℂ (HoloGerm z₀) (c s)
      hx₀_mem := fun s => by
        rw [← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.algebraMap_mem _ _
      hEx₀_mem := fun s => by
        rw [holoGermExpI_const, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
        exact IntermediateField.algebraMap_mem _ _
      hx_decomp := hx_eq }
  obtain ⟨AG⟩ := classify_active_groups S
  have : CharZero S.k := charZero_of_injective_algebraMap (algebraMap ℂ S.k).injective
  let sm : Fin M → Fin N := fun m => e ⟨m, site m⟩
  have hsm_x : ∀ m : Fin M, x (sm m) = mkHoloGerm ((b m).cPhase (site m))
      ((b m).cPhase_analyticAt (site m) (by rw [hA m]; exact Metric.mem_ball_self (b m).hr)) :=
    fun m => by dsimp only [x, sm]; rw [Equiv.symm_apply_apply]
  have hsm_d : ∀ m : Fin M, d_val (sm m) = (d.entry ((b m).i₀.val + (site m).val) : ℂ) :=
    fun m => by dsimp only [d_val, sm]; rw [Equiv.symm_apply_apply]
  have hact : ∀ m : Fin M, ∃ g_m : Fin AG.g, AG.grp (sm m) = some g_m := fun m => by
    cases hg : AG.grp (sm m) with
    | some g_m => exact ⟨g_m, rfl⟩
    | none =>
      exfalso
      have ha0 := (AG.hgrp_none (sm m)).mp hg
      have hlap0 : ∀ l : Fin r, P (next (sm m)) l + P (next.symm (sm m)) l - 2 * P (sm m) l = 0 := fun l => by
        have hl := congrFun ha0 l
        have hq : cyclicLap next (fun j => (P j l : ℚ)) (sm m) = 0 :=
          Rat.cast_eq_zero.mp ((div_eq_zero_iff.mp hl).resolve_right (S.Kval_ne_zero (sm m)))
        dsimp only [cyclicLap] at hq; exact_mod_cast hq
      have hL_const : holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val (sm m)) * holoGermSin (x (sm m)) =
          algebraMap ℂ (HoloGerm z₀) (c (next (sm m)) + c (next.symm (sm m)) - 2 * c (sm m) + c_shift (sm m)) := by
        rw [← hrec (sm m), hx_eq _, hx_eq _, hx_eq _, map_add, map_sub, map_add, map_mul, map_ofNat]
        have hsum0 : (∑ l, P (next (sm m)) l • u l) + (∑ l, P (next.symm (sm m)) l • u l) -
            (2 : ℤ) • (∑ l, P (sm m) l • u l) = 0 := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun l _ => ?_
          have := hlap0 l
          calc P (next (sm m)) l • u l + P (next.symm (sm m)) l • u l - (2 : ℤ) • P (sm m) l • u l
              = (P (next (sm m)) l + P (next.symm (sm m)) l - 2 * P (sm m) l) • u l := by
                simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
            _ = 0 := by rw [this, zero_zsmul]
        linear_combination hsum0
      have hder := congrArg (holoGermDeriv z₀) hL_const
      rw [(holoGermDeriv z₀).map_algebraMap, hsm_x m, hsm_d m] at hder
      exact hL_nc m hder
  choose g_m hg_m using hact
  have hg_inj : Function.Injective g_m := fun m₁ m₂ heq => by
    by_contra hne
    have hp1 := AG.hphase_sync (sm m₁) (g_m m₁) (hg_m m₁)
    have hp2 := AG.hphase_sync (sm m₂) (g_m m₁) (heq ▸ hg_m m₂)
    have hε1 := AG.hε_act (sm m₁) (g_m m₁) (hg_m m₁)
    have hε2 := AG.hε_act (sm m₂) (g_m m₁) (heq ▸ hg_m m₂)
    have hre : ∀ m : Fin M, ((evalHoloGerm z₀ (S.x (sm m))).re : RadianCircle) =
        (((b m).cPhase (site m) (A₀ : ℂ)).re : RadianCircle) := fun m => by
      change ((evalHoloGerm z₀ (x (sm m))).re : RadianCircle) = _
      rw [hsm_x m]; rfl
    rw [hre m₁] at hp1; rw [hre m₂] at hp2
    rcases hε1 with h1 | h1 <;> rcases hε2 with h2 | h2
    · rw [h1, one_zsmul] at hp1; rw [h2, one_zsmul] at hp2; exact (hdist m₁ m₂ hne).1 (hp1.trans hp2.symm)
    · rw [h1, one_zsmul] at hp1; rw [h2, neg_one_zsmul] at hp2; exact (hdist m₁ m₂ hne).2 (hp1.trans (by rw [hp2, neg_neg]))
    · rw [h1, neg_one_zsmul] at hp1; rw [h2, one_zsmul] at hp2; exact (hdist m₁ m₂ hne).2 (hp1.trans (by rw [hp2]))
    · rw [h1, neg_one_zsmul] at hp1; rw [h2, neg_one_zsmul] at hp2; exact (hdist m₁ m₂ hne).1 (hp1.trans hp2.symm)
  have hrow_rel : ∀ l : Fin r, ∑ m : Fin M, q m * (P (sm m) l : ℚ) = 0 := by
    let Dq : ℕ := ∏ m : Fin M, (q m).den
    have hDq_pos : 0 < Dq := Finset.prod_pos fun m _ => (q m).pos
    have hDq_ne : (Dq : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDq_pos.ne'
    let qi : Fin M → ℤ := fun m => (q m).num * ((Dq / (q m).den : ℕ) : ℤ)
    have hqi_eq : ∀ m : Fin M, (qi m : ℚ) = (Dq : ℚ) * q m := fun m => by
      have hdvd : (q m).den ∣ Dq := Finset.dvd_prod_of_mem (fun m' => (q m').den) (Finset.mem_univ m)
      have hmul : ((Dq / (q m).den : ℕ) : ℚ) * ((q m).den : ℚ) = (Dq : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hqc : (qi m : ℚ) = ((q m).num : ℚ) * ((Dq / (q m).den : ℕ) : ℚ) := by
        dsimp only [qi]; rw [Int.cast_mul, Int.cast_natCast]
      rw [hqc, ← hmul]; linear_combination ((Dq / (q m).den : ℕ) : ℚ) * (Rat.mul_den_eq_num (q m)).symm
    have hholo_const : ∑ l : Fin r, (∑ m : Fin M, qi m * P (sm m) l) • u l =
        algebraMap ℂ (HoloGerm z₀) ((Dq : ℂ) * c₀ - ∑ m : Fin M, (qi m : ℂ) * c (sm m)) := by
      apply IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
      have hscaled := congrArg (fun w => algebraMap ℂ (MeroGerm z₀) (Dq : ℂ) * w) hrel
      rw [Finset.mul_sum, ← map_mul] at hscaled
      have hlhs_eq : ∑ m : Fin M, algebraMap ℂ (MeroGerm z₀) (Dq : ℂ) *
          (algebraMap ℂ (MeroGerm z₀) (q m : ℂ) * ι (x (sm m))) =
          ι (∑ l : Fin r, (∑ m : Fin M, qi m * P (sm m) l) • u l) +
          algebraMap ℂ (MeroGerm z₀) (∑ m : Fin M, (qi m : ℂ) * c (sm m)) := by
        have hstep : ∀ m : Fin M, algebraMap ℂ (MeroGerm z₀) (Dq : ℂ) *
            (algebraMap ℂ (MeroGerm z₀) (q m : ℂ) * ι (x (sm m))) =
            (∑ l : Fin r, (qi m * P (sm m) l : ℤ) • ι (u l)) +
              algebraMap ℂ (MeroGerm z₀) ((qi m : ℂ) * c (sm m)) := fun m => by
          rw [← mul_assoc, ← map_mul, show (Dq : ℂ) * (q m : ℂ) = (qi m : ℂ) by exact_mod_cast (hqi_eq m).symm,
            hx_eq (sm m), map_add, map_sum, mul_add, Finset.mul_sum,
            ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀), ← map_mul]
          congr 1; refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, map_intCast]; push_cast; ring
        rw [Finset.sum_congr rfl fun m _ => hstep m, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · rw [map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_zsmul, zsmul_eq_mul, Int.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => by rw [zsmul_eq_mul]
        · rw [map_sum]
      have hscaled' : ∑ m : Fin M, algebraMap ℂ (MeroGerm z₀) (Dq : ℂ) *
          (algebraMap ℂ (MeroGerm z₀) (q m : ℂ) * ι (x (sm m))) =
          algebraMap ℂ (MeroGerm z₀) ((Dq : ℂ) * c₀) := by
        simpa only [hsm_x] using hscaled
      rw [hlhs_eq] at hscaled'
      rw [← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀), map_sub]
      linear_combination hscaled'
    have hder0 : holoGermDeriv z₀ (∑ l : Fin r, (∑ m : Fin M, qi m * P (sm m) l) • u l) = 0 := by
      rw [hholo_const, (holoGermDeriv z₀).map_algebraMap]
    have hall0 : (fun l : Fin r => ∑ m : Fin M, qi m * P (sm m) l) = 0 := by
      by_contra hne; exact hu_ind_mod _ hne hder0
    intro l
    have hl := congrFun hall0 l; simp only [Pi.zero_apply] at hl
    have hl0 : ((∑ m : Fin M, qi m * P (sm m) l : ℤ) : ℚ) = 0 := by rw [hl, Int.cast_zero]
    have hmul0 : (Dq : ℚ) * ∑ m : Fin M, q m * (P (sm m) l : ℚ) = 0 := by
      rw [Finset.mul_sum]; rw [Int.cast_sum] at hl0
      rw [← hl0]; exact Finset.sum_congr rfl fun m _ => by rw [Int.cast_mul, hqi_eq m]; ring
    exact (mul_eq_zero.mp hmul0).resolve_left hDq_ne
  have hli : LinearIndependent ℚ (fun m : Fin M => fun l : Fin r => (P (AG.rep (g_m m)) l : ℚ)) :=
    AG.hreps_indep.comp g_m hg_inj
  have hcomb : ∑ m : Fin M, (q m * (AG.ε (sm m) : ℚ)) • (fun l : Fin r => (P (AG.rep (g_m m)) l : ℚ)) = 0 := by
    ext l; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hrow_rel l]; refine Finset.sum_congr rfl fun m _ => ?_
    have hP := AG.hactive_row (sm m) (g_m m) (hg_m m) l
    have hPq : (P (sm m) l : ℚ) = (AG.ε (sm m) : ℚ) * (P (AG.rep (g_m m)) l : ℚ) := by exact_mod_cast hP
    rw [hPq]; ring
  intro m
  have h0 := Fintype.linearIndependent_iff.mp hli (fun m => q m * (AG.ε (sm m) : ℚ)) hcomb m
  have hε_ne : (AG.ε (sm m) : ℚ) ≠ 0 := by
    rcases AG.hε_act (sm m) (g_m m) (hg_m m) with h | h <;> rw [h] <;> norm_num
  exact (mul_eq_zero.mp h0).resolve_right hε_ne

/-- **4-Phase Self-Match Orbit Identification (`R08` L99, exported for `Step4b` and `R10`)**:
At `A ∈ Ioi 0 \ D_exc_1_R08 γ hγ`, if saddle periodic points `z, w` of `scheduleMap A d` have
equal return trace and the first 4 phases of `z` avoid `{0, π}` and are pairwise distinct up to
sign modulo `2π`, then `n = m` and `w = N^e (J^f (F^l z))`. -/
theorem fourPhase_self_match_orbit_id {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) {A : ℝ}
    (hA : 0 < A) (hnot : A ∉ D_exc_1_R08 γ hγ)
    {z w : Fin d.period × RadianTorus} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hz_per : (scheduleMap A d)^[n] z = z) (hw_per : (scheduleMap A d)^[m] w = w)
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace|)
    (htr_eq : (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
      (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) w m).trace)
    (havoid : ∀ j : Fin 4,
      ((scheduleMap A d)^[j.val] z).2.1 ≠ 0 ∧
      ((scheduleMap A d)^[j.val] z).2.1 ≠ (Real.pi : RadianCircle))
    (hdist : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      ((scheduleMap A d)^[j₁.val] z).2.1 ≠ ((scheduleMap A d)^[j₂.val] z).2.1 ∧
      ((scheduleMap A d)^[j₁.val] z).2.1 ≠ -((scheduleMap A d)^[j₂.val] z).2.1) :
    n = m ∧ ∃ (e f : Fin 2) (l : ℕ),
      w = (scheduleNeg d)^[e.val] ((scheduleRev d)^[f.val] ((scheduleMap A d)^[l] z)) := by
  have hnm : n = m := D_exc_1_R08_period_eq hγ hd hA hnot hn hm hz_per hw_per hhyp htr_eq
  have h4 : 4 ≤ n := by
    by_contra hlt; push Not at hlt
    have hne : (⟨n, hlt⟩ : Fin 4) ≠ 0 := fun h => hn.ne' (congrArg Fin.val h)
    exact (hdist ⟨n, hlt⟩ 0 hne).1 (by simp [hz_per])
  obtain ⟨q₁, hq₁⟩ := Quotient.exists_rep z.2.1; obtain ⟨p₁, hp₁⟩ := Quotient.exists_rep z.2.2
  obtain ⟨q₂, hq₂⟩ := Quotient.exists_rep w.2.1; obtain ⟨p₂, hp₂⟩ := Quotient.exists_rep w.2.2
  have hzl₁ : radianLiftProj (q₁, p₁) = z.2 := Prod.ext hq₁ hp₁
  have hzl₂ : radianLiftProj (q₂, p₂) = w.2 := Prod.ext hq₂ hp₂
  obtain ⟨hdvd₁, kq₁, kp₁, hper₁, hder₁⟩ := exists_saddleLift_of_periodic A d z (q₁, p₁) hzl₁ n hz_per
  obtain ⟨hdvd₂, kq₂, kp₂, hper₂, hder₂⟩ := exists_saddleLift_of_periodic A d w (q₂, p₂) hzl₂ m hw_per
  obtain ⟨b₁, hb₁_A, hb₁_i, hb₁_n, _, _, hb₁_z⟩ := exists_holomorphic_saddle_branch d A hA z.1 (q₁, p₁)
    n hn hdvd₁ kq₁ kp₁ hper₁ (hder₁ ▸ hhyp)
  obtain ⟨b₂, hb₂_A, hb₂_i, hb₂_n, _, _, hb₂_z⟩ := exists_holomorphic_saddle_branch d A hA w.1 (q₂, p₂)
    m hm hdvd₂ kq₂ kp₂ hper₂ (hder₂ ▸ htr_eq ▸ hhyp)
  have hA_b₁ : A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) := by rw [hb₁_A]; exact ⟨by linarith [b₁.hr], by linarith [b₁.hr]⟩
  have hA_b₂ : A ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) := by rw [hb₂_A]; exact ⟨by linarith [b₂.hr], by linarith [b₂.hr]⟩
  have hm_rtr : b₁.rTrace A = b₂.rTrace A := by
    simp only [SaddleBranch.rTrace, hb₁_i, hb₁_n, hb₁_z, hb₂_i, hb₂_n, hb₂_z, hder₁, hder₂]; exact htr_eq
  obtain ⟨φ, _, _, _, hφ_id, hφ_all⟩ := D_exc_1_R08_common_germ hγ hA hnot hA
    ⟨d, d, hd, hd, b₁, b₂, hA_b₁, hA_b₂, hm_rtr⟩
  have htr_id : (fun u => b₂.cTrace (id u)) =ᶠ[𝓝 (b₁.A₀ : ℂ)] b₁.cTrace := by
    rw [hb₁_A]
    filter_upwards [hφ_id rfl, hφ_all d d hd hd b₁ b₂ hA_b₁ hA_b₂ hm_rtr] with u hu htr
    rw [← htr, hu]
  have hd_pos : ∀ k, 0 < d.entry k := schedule_entry_pos_of_mem hγ hd
  let z₀ : ℂ := (b₁.A₀ : ℂ)
  have hA_eq : b₂.A₀ = b₁.A₀ := hb₂_A.trans hb₁_A.symm
  have hid_an : AnalyticAt ℂ (_root_.id : ℂ → ℂ) z₀ := analyticAt_id
  have hid_val : (_root_.id : ℂ → ℂ) z₀ = (b₂.A₀ : ℂ) := by dsimp only [z₀, _root_.id]; rw [hA_eq]
  have hdid : deriv (_root_.id : ℂ → ℂ) z₀ ≠ 0 := by simp
  obtain ⟨c₁, hc₁⟩ := saddleBranch_cyclic_holoGerm b₁
  obtain ⟨c₂, hc₂⟩ := saddleBranch_cyclic_holoGerm b₂
  let x_pair : Fin (b₁.n + b₂.n) → HoloGerm z₀ := fun s =>
    match finSumFinEquiv.symm s with
    | Sum.inl i => mkHoloGerm (b₁.cPhase i) (b₁.cPhase_analyticAt i (Metric.mem_ball_self b₁.hr))
    | Sum.inr j => holoGermCompAt hid_an hid_val
        (mkHoloGerm (b₂.cPhase j) (b₂.cPhase_analyticAt j (Metric.mem_ball_self b₂.hr)))
  let d_pair : Fin (b₁.n + b₂.n) → ℂ := fun s =>
    match finSumFinEquiv.symm s with
    | Sum.inl i => (d.entry (b₁.i₀.val + i.val) : ℂ)
    | Sum.inr j => (d.entry (b₂.i₀.val + j.val) : ℂ)
  let c_pair : Fin (b₁.n + b₂.n) → ℂ := fun s =>
    match finSumFinEquiv.symm s with | Sum.inl i => c₁ i | Sum.inr j => c₂ j
  have hrec_pair : ∀ s : Fin (b₁.n + b₂.n),
      x_pair (pairNext b₁.hn b₂.hn s) + x_pair ((pairNext b₁.hn b₂.hn).symm s) - (2 : ℤ) • x_pair s +
        algebraMap ℂ (HoloGerm z₀) (c_pair s) =
        holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_pair s) * holoGermSin (x_pair s) := fun s => by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s
    · simp only [x_pair, d_pair, c_pair, pairNext_inl, pairNext_symm_inl, Equiv.symm_apply_apply]; exact hc₁ i
    · simp only [x_pair, d_pair, c_pair, pairNext_inr, pairNext_symm_inr, Equiv.symm_apply_apply]
      have hpull := congrArg (holoGermCompAt hid_an hid_val) (hc₂ j)
      have hvar_id : mkHoloGerm (_root_.id : ℂ → ℂ) hid_an = holoGermVar z₀ := rfl
      simpa only [map_add, map_sub, map_zsmul, map_mul, holoGermCompAt_algebraMap, holoGermCompAt_var,
        holoGermCompAt_sin, hvar_id] using hpull
  obtain ⟨r, u, P, c, _, hu_algInd, hEu_alg, hx_eq, hconst_sin⟩ :=
    singleScale_crs_data (pairNext b₁.hn b₂.hn) x_pair d_pair
      (fun s => by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s <;>
          (simp only [d_pair, Equiv.symm_apply_apply]; exact Complex.ofReal_ne_zero.mpr (hd_pos _).ne'))
      c_pair hrec_pair
  have hb₁_zT : (b₁.i₀, radianLiftProj (b₁.zR b₁.A₀)) = z := by
    refine Prod.ext hb₁_i ?_; rw [hb₁_A, hb₁_z, hzl₁]
  have hb₂_zT : (b₂.i₀, radianLiftProj (b₂.zR b₂.A₀)) = w := by
    refine Prod.ext hb₂_i ?_; rw [hb₂_A, hb₂_z, hzl₂]
  have hphase_eq : ∀ j : Fin 4,
      ((b₁.cPhase ⟨j.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) =
        ((scheduleMap A d)^[j.val] z).2.1 := fun j => by
    rw [← saddleBranch_iter_phase_eq b₁ ⟨j.val, by omega⟩, hb₁_zT, hb₁_A]
  have havoid_b : ∀ j : Fin 4,
      ((b₁.cPhase ⟨j.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠ 0 ∧
      ((b₁.cPhase ⟨j.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠ (Real.pi : RadianCircle) :=
    fun j => by rw [hphase_eq j]; exact havoid j
  have hdist_b : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      ((b₁.cPhase ⟨j₁.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠
        ((b₁.cPhase ⟨j₂.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ∧
      ((b₁.cPhase ⟨j₁.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠
        -((b₁.cPhase ⟨j₂.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) :=
    fun j₁ j₂ hne => by rw [hphase_eq j₁, hphase_eq j₂]; exact hdist j₁ j₂ hne
  have hrow_ne : ∀ j : Fin 4, ∃ l : Fin r, P (finSumFinEquiv (Sum.inl ⟨j.val, by omega⟩)) l ≠ 0 :=
    fun j => by
      by_contra hall; push Not at hall
      have hs0 := hconst_sin (finSumFinEquiv (Sum.inl ⟨j.val, by omega⟩)) hall
      have hre : evalHoloGerm z₀ (x_pair (finSumFinEquiv (Sum.inl ⟨j.val, by omega⟩))) =
          (((b₁.cPhase ⟨j.val, by omega⟩ (b₁.A₀ : ℂ)).re : ℝ) : ℂ) := by
        simp only [x_pair, Equiv.symm_apply_apply]
        change b₁.cPhase ⟨j.val, by omega⟩ (b₁.A₀ : ℂ) = _
        rw [saddleBranch_cPhase_real_at_A0 b₁ _, Complex.ofReal_re]
      rw [hre] at hs0
      rcases real_sin_zero_imp_zero_or_pi hs0 with h0 | hpi
      · exact (havoid_b j).1 h0
      · exact (havoid_b j).2 hpi
  have hrow_01 : ∃ l : Fin r,
      P (finSumFinEquiv (Sum.inl ⟨1, by omega⟩)) l ≠ P (finSumFinEquiv (Sum.inl ⟨0, by omega⟩)) l := by
    by_contra hall; push Not at hall
    have hact := singleScale_four_phase_all_active hd_pos b₁ (by omega) havoid_b hdist_b
    have hdiff_c : x_pair (finSumFinEquiv (Sum.inl ⟨1, by omega⟩)) -
        x_pair (finSumFinEquiv (Sum.inl ⟨0, by omega⟩)) =
        algebraMap ℂ (HoloGerm z₀) (c (finSumFinEquiv (Sum.inl ⟨1, by omega⟩)) -
          c (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))) := by
      rw [hx_eq _, hx_eq _, map_sub]
      have hs : (∑ l, P (finSumFinEquiv (Sum.inl ⟨1, by omega⟩)) l • u l) =
          ∑ l, P (finSumFinEquiv (Sum.inl ⟨0, by omega⟩)) l • u l :=
        Finset.sum_congr rfl fun l _ => by rw [hall l]
      rw [hs]; ring
    have hrel0 : ∑ j : Fin 2, algebraMap ℂ (MeroGerm z₀) ((![(1 : ℚ), -1] j : ℚ) : ℂ) *
        algebraMap (HoloGerm z₀) (MeroGerm z₀)
          (mkHoloGerm (b₁.cPhase (![⟨1, by omega⟩, ⟨0, by omega⟩] j))
            (b₁.cPhase_analyticAt _ (Metric.mem_ball_self b₁.hr))) =
        algebraMap ℂ (MeroGerm z₀) (c (finSumFinEquiv (Sum.inl ⟨1, by omega⟩)) -
          c (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))) := by
      rw [Fin.sum_univ_two]
      have hsub_m := congrArg (algebraMap (HoloGerm z₀) (MeroGerm z₀)) hdiff_c
      simp only [x_pair, Equiv.symm_apply_apply, map_sub,
        ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at hsub_m
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Rat.cast_one, Rat.cast_neg, map_one, map_neg, one_mul, neg_mul, map_sub]
      linear_combination hsub_m
    have hq0 := singleScale_nonconst_L_ratIndep hd_pos b₁.hA₀_pos
      (fun _ : Fin 2 => b₁) (fun _ => rfl) (![⟨1, by omega⟩, ⟨0, by omega⟩])
      (fun j => by fin_cases j; exact hact 1; exact hact 0)
      (fun j₁ j₂ hne => by
        fin_cases j₁ <;> fin_cases j₂
        · exact (hne rfl).elim
        · exact hdist_b 1 0 (by decide)
        · exact hdist_b 0 1 (by decide)
        · exact (hne rfl).elim)
      ![1, -1] _ hrel0 0
    norm_num at hq0
  let k_A : IntermediateField ℂ (MeroGerm z₀) :=
    IntermediateField.adjoin ℂ ({algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermVar z₀)} : Set (MeroGerm z₀))
  have hrig := matched_block_rigidity hγ hd hd b₁ b₂ (by omega) hid_an hid_val hdid htr_id (k := k_A)
    (IntermediateField.subset_adjoin ℂ _ rfl)
    (show algebraMap (HoloGerm z₀) (MeroGerm z₀) (mkHoloGerm _root_.id hid_an) ∈ k_A from
      IntermediateField.subset_adjoin ℂ _ rfl)
    u hu_algInd hEu_alg P (fun s => algebraMap ℂ (HoloGerm z₀) (c s))
    (fun s => by
      rw [← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun s => by
      rw [holoGermExpI_const, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun i => by simpa only [x_pair, Equiv.symm_apply_apply] using hx_eq (finSumFinEquiv (Sum.inl i)))
    (fun j => by simpa only [x_pair, Equiv.symm_apply_apply] using hx_eq (finSumFinEquiv (Sum.inr j)))
    hrow_ne hrow_01 hdist_b
  obtain ⟨e, f, l, hw_eq⟩ := hrig.2.2 rfl
  refine ⟨hnm, e, f, l, ?_⟩
  rw [← hb₂_zT, ← hb₁_zT, ← hb₁_A]; exact hw_eq

end SingleScaleIndep

end SmallParameterStandardMap.Rigidity.R08
