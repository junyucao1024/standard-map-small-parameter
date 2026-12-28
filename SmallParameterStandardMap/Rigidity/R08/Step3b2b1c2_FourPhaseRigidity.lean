module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b1c1_MatchedGroupSharing

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b1c2, `≤ 600` lines): 4-Phase Matched-Block Rigidity

Proves `matched_block_rigidity` (`R08` L97–99, L110): for a trace-matched pair `(b₁, b₂ ∘ φ)`
with `4 ≤ b₁.n` whose first 4 source phases have nonzero rows in `P`, distinct rows at dates `0, 1`,
and pairwise distinct real phases up to sign modulo `2π`:
1. All 4 sites lie in pairwise distinct active groups (`inactive_rows_zero_on_active_block` +
   `AG.hphase_sync`).
2. Group sharing (`group_sharing_of_matched_branches`) + `triple_neighbor_test` at dates `1` and `2`
   recover two adjacent matching kicks ⇒ `d₂ = d₁ ∧ b₂.A₀ = b₁.A₀`
   (`schedule_and_scale_eq_of_adjacent_kicks`).
3. Synchronized adjacent phases + matching sheet ⇒ exact symmetry-orbit identification
   `w = N^e (J^f (F^l z))` (`orbit_match_of_synchronized_state`).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators Topology

section FourPhaseRigidity

private lemma schedule_entry_eq_of_finNext {d : SineSchedule} {n : ℕ} (hn : 0 < n)
    (hdvd : d.period ∣ n) (i₀ : ℕ) (j : Fin n) :
    d.entry (i₀ + (finNext hn j).val) = d.entry (i₀ + j.val + 1) ∧
    d.entry (i₀ + ((finNext hn).symm j).val + 1) = d.entry (i₀ + j.val) := by
  have hmod1 : (i₀ + (j.val + 1) % n) % d.period = (i₀ + j.val + 1) % d.period := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod, Nat.add_assoc]
  have hmod2 : (i₀ + (j.val + n - 1) % n + 1) % d.period = (i₀ + j.val) % d.period := by
    obtain ⟨q, hq⟩ := hdvd
    have h1 : ((j.val + n - 1) % n) % d.period = (j.val + n - 1) % d.period :=
      Nat.mod_mod_of_dvd _ ⟨q, hq⟩
    have h2 : (i₀ + (j.val + n - 1) % n + 1) % d.period =
        (i₀ + (j.val + n - 1) + 1) % d.period := by
      rw [Nat.add_mod _ 1, Nat.add_mod i₀, h1, ← Nat.add_mod i₀, ← Nat.add_mod _ 1]
    rw [h2, show i₀ + (j.val + n - 1) + 1 = i₀ + j.val + d.period * q by omega,
      Nat.add_mul_mod_self_left]
  exact ⟨by
      change d.entry (i₀ + (j.val + 1) % n) = d.entry (i₀ + j.val + 1)
      rw [← SineSchedule.entry_mod_period, hmod1, SineSchedule.entry_mod_period],
    by
      change d.entry (i₀ + (j.val + n - 1) % n + 1) = d.entry (i₀ + j.val)
      rw [← SineSchedule.entry_mod_period, hmod2, SineSchedule.entry_mod_period]⟩

private lemma sheet_eq_of_kick_eq {γ A : ℝ} (hγ : 1 < γ) (hA : 0 < A) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) {k₁ k₂ : ℕ}
    (hk : A * d.entry k₁ = A * d.entry k₂) :
    (⟨k₁ % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period) =
      ⟨k₂ % d.period, Nat.mod_lt _ d.period_pos⟩ := by
  have hent : d.entry k₁ = d.entry k₂ := mul_left_cancel₀ hA.ne' hk
  rcases hd with rfl | rfl
  · apply Fin.ext; simp [SineSchedule.period, Nat.mod_one]
  · apply Fin.ext; simp only [SineSchedule.period]
    simp only [SineSchedule.entry] at hent
    by_cases h1 : k₁ % 2 = 0 <;> by_cases h2 : k₂ % 2 = 0
    · omega
    · simp [h1, h2] at hent; linarith
    · simp [h1, h2] at hent; linarith
    · omega

lemma saddleBranch_iter_phase_eq {d : SineSchedule} (b : SaddleBranch d) (j : Fin b.n) :
    ((scheduleMap b.A₀ d)^[j.val] (b.i₀, radianLiftProj (b.zR b.A₀))).2.1 =
      ((b.cPhase j (b.A₀ : ℂ)).re : RadianCircle) := by
  rw [scheduleMap_iterate_proj b.A₀ d b.i₀ (b.zR b.A₀) j.val,
    saddleBranch_cPhase_real_at_A0 b j, Complex.ofReal_re]; rfl

lemma saddleBranch_torus_periodic {d : SineSchedule} (b : SaddleBranch d) :
    (scheduleMap b.A₀ d)^[b.n] (b.i₀, radianLiftProj (b.zR b.A₀)) =
      (b.i₀, radianLiftProj (b.zR b.A₀)) := by
  rw [scheduleMap_iterate_proj]
  refine Prod.ext (Fin.ext ?_) ?_
  · dsimp only; obtain ⟨q, hq⟩ := b.hper_dvd
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.i₀.isLt]
  · rw [b.h_per_real ⟨by linarith [b.hr], by linarith [b.hr]⟩]
    refine Prod.ext ?_ ?_ <;> (simp only [radianLiftProj]; rw [QuotientAddGroup.eq_iff_sub_mem])
    · exact ⟨b.k_q, by simp only [zsmul_eq_mul]; ring⟩
    · exact ⟨b.k_p, by simp only [zsmul_eq_mul]; ring⟩

/-- **4-Phase Matched-Block Rigidity (`R08` L97–99, L110)**:
Given a matched pair `(b₁, b₂ ∘ φ)` with `4 ≤ b₁.n` whose first 4 source phases have nonzero rows
in `P`, distinct rows at `0, 1`, and pairwise distinct real phases up to sign mod `2π`, we obtain
`d₂ = d₁`, `b₂.A₀ = b₁.A₀`, and exact orbit identification `w = N^e (J^f (F^l z))`. -/
theorem matched_block_rigidity {γ : ℝ} (hγ : 1 < γ)
    {d₁ d₂ : SineSchedule} (hd₁ : d₁ = .constant ∨ d₁ = .alternating γ)
    (hd₂ : d₂ = .constant ∨ d₂ = .alternating γ)
    (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂) (h4 : 4 ≤ b₁.n)
    {φ : ℂ → ℂ} (hφ_an : AnalyticAt ℂ φ (b₁.A₀ : ℂ)) (hφ_val : φ (b₁.A₀ : ℂ) = (b₂.A₀ : ℂ))
    (hdφ : deriv φ (b₁.A₀ : ℂ) ≠ 0)
    (hφ_tr : (fun z => b₂.cTrace (φ z)) =ᶠ[𝓝 (b₁.A₀ : ℂ)] b₁.cTrace)
    {k : IntermediateField ℂ (MeroGerm (b₁.A₀ : ℂ))}
    (hA_mem : algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermVar (b₁.A₀ : ℂ)) ∈ k)
    (hB_mem : algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (mkHoloGerm φ hφ_an) ∈ k)
    {r : ℕ} (u : Fin r → HoloGerm (b₁.A₀ : ℂ))
    (hu_ind : AlgebraicIndependent k
      (fun l : Fin r => algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (u l)))
    (hEu_alg : ∀ l : Fin r,
      IsAlgebraic (IntermediateField.adjoin k (Set.range fun j : Fin r =>
        algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (u j)))
        (algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermExpI (u l))))
    (P : Fin (b₁.n + b₂.n) → Fin r → ℤ) (x₀ : Fin (b₁.n + b₂.n) → HoloGerm (b₁.A₀ : ℂ))
    (hx₀_mem : ∀ i, algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (x₀ i) ∈ k)
    (hEx₀_mem : ∀ i,
      algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermExpI (x₀ i)) ∈ k)
    (hx_src : ∀ i : Fin b₁.n,
      mkHoloGerm (b₁.cPhase i) (b₁.cPhase_analyticAt i (Metric.mem_ball_self b₁.hr)) =
        (∑ l : Fin r, P (finSumFinEquiv (Sum.inl i)) l • u l) + x₀ (finSumFinEquiv (Sum.inl i)))
    (hx_tgt : ∀ j : Fin b₂.n,
      holoGermCompAt hφ_an hφ_val
        (mkHoloGerm (b₂.cPhase j) (b₂.cPhase_analyticAt j (Metric.mem_ball_self b₂.hr))) =
        (∑ l : Fin r, P (finSumFinEquiv (Sum.inr j)) l • u l) +
          x₀ (finSumFinEquiv (Sum.inr j)))
    (hrow_ne : ∀ m : Fin 4, ∃ l : Fin r, P (finSumFinEquiv (Sum.inl ⟨m.val, by omega⟩)) l ≠ 0)
    (hrow_01 : ∃ l : Fin r,
      P (finSumFinEquiv (Sum.inl ⟨1, by omega⟩)) l ≠ P (finSumFinEquiv (Sum.inl ⟨0, by omega⟩)) l)
    (hphase_dist : ∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ →
      ((b₁.cPhase ⟨m₁.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠
        ((b₁.cPhase ⟨m₂.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ∧
      ((b₁.cPhase ⟨m₁.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) ≠
        -((b₁.cPhase ⟨m₂.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle)) :
    d₂ = d₁ ∧ b₂.A₀ = b₁.A₀ ∧
      ∀ hdeq : d₂ = d₁, ∃ (e f : Fin 2) (l : ℕ),
        (hdeq ▸ (b₂.i₀, radianLiftProj (b₂.zR b₂.A₀)) : Fin d₁.period × RadianTorus) =
          (scheduleNeg d₁)^[e.val] ((scheduleRev d₁)^[f.val]
            ((scheduleMap b₁.A₀ d₁)^[l] (b₁.i₀, radianLiftProj (b₁.zR b₁.A₀)))) := by
  have hd₁_pos : ∀ k, 0 < d₁.entry k := schedule_entry_pos_of_mem hγ hd₁
  have hd₂_pos : ∀ k, 0 < d₂.entry k := schedule_entry_pos_of_mem hγ hd₂
  let S := matchedPairCRS b₁ b₂ hd₁_pos hd₂_pos hφ_an hφ_val hA_mem hB_mem
    u hu_ind hEu_alg P x₀ hx₀_mem hEx₀_mem hx_src hx_tgt
  obtain ⟨AG⟩ := classify_active_groups S
  have : CharZero S.k := charZero_of_injective_algebraMap (algebraMap ℂ S.k).injective
  let src : Fin 4 → Fin S.N := fun m => finSumFinEquiv (Sum.inl ⟨m.val, by omega⟩)
  -- Step 1: Source block has at least one active site (from `hrow_01`)
  have hsrc_act_ex : ∃ i_act : Fin b₁.n, AG.grp (finSumFinEquiv (Sum.inl i_act)) ≠ none := by
    by_contra hall; push Not at hall
    obtain ⟨l₀, hl₀⟩ := hrow_01
    have hlap0 : ∀ i : Fin b₁.n,
        cyclicLap (finNext b₁.hn) (fun k => (S.P (finSumFinEquiv (Sum.inl k)) l₀ : ℚ)) i = 0 := fun i => by
      have ha0 := congrFun ((AG.hgrp_none _).mp (hall i)) l₀
      have hq : cyclicLap S.next (fun s => (S.P s l₀ : ℚ)) (finSumFinEquiv (Sum.inl i)) = 0 :=
        Rat.cast_eq_zero.mp ((div_eq_zero_iff.mp ha0).resolve_right (S.Kval_ne_zero _))
      dsimp only [cyclicLap, S, matchedPairCRS] at hq
      rw [pairNext_inl, pairNext_symm_inl] at hq; exact hq
    have hconst := eq_next_of_mul_cyclicLap_eq_zero (finNext b₁.hn)
      (fun k => (S.P (finSumFinEquiv (Sum.inl k)) l₀ : ℚ)) (fun i => by rw [hlap0 i, mul_zero])
    have h01 := hconst ⟨0, by omega⟩
    have hnext0 : finNext b₁.hn ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
      Fin.ext (by simp [finNext, Nat.mod_eq_of_lt (by omega : 1 < b₁.n)])
    rw [hnext0] at h01; exact hl₀ (by exact_mod_cast h01)
  obtain ⟨i_act, hi_act⟩ := hsrc_act_ex
  -- Step 2: All 4 sites `src 0..3` are active (by `inactive_rows_zero_on_active_block`)
  have hsrc_active : ∀ m : Fin 4, ∃ g_m : Fin AG.g, AG.grp (src m) = some g_m := fun m => by
    cases hg : AG.grp (src m) with
    | some g_m => exact ⟨g_m, rfl⟩
    | none =>
      exfalso; obtain ⟨l₀, hl₀⟩ := hrow_ne m
      have hsame : ∃ t : ℕ, S.next^[t] (finSumFinEquiv (Sum.inl i_act)) = src m := by
        let t := (m.val + b₁.n - i_act.val) % b₁.n
        refine ⟨t, ?_⟩
        have hiter : ∀ k : ℕ, S.next^[k] (finSumFinEquiv (Sum.inl i_act)) =
            finSumFinEquiv (Sum.inl ((finNext b₁.hn)^[k] i_act)) := fun k => by
          induction k with
          | zero => rfl
          | succ k ih =>
            change (pairNext b₁.hn b₂.hn)^[k + 1] (finSumFinEquiv (Sum.inl i_act)) = _
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            rw [show (pairNext b₁.hn b₂.hn)^[k] (finSumFinEquiv (Sum.inl i_act)) =
              finSumFinEquiv (Sum.inl ((finNext b₁.hn)^[k] i_act)) from ih]
            exact pairNext_inl ..
        have hval : ∀ k : ℕ, ((finNext b₁.hn)^[k] i_act).val = (i_act.val + k) % b₁.n := fun k => by
          induction k with
          | zero => simp [Nat.mod_eq_of_lt i_act.isLt]
          | succ k ih =>
            rw [Function.iterate_succ_apply']; change (((finNext b₁.hn)^[k] i_act).val + 1) % b₁.n = _
            rw [ih, Nat.mod_add_mod, Nat.add_assoc]
        rw [hiter t]; congr 1; congr 1; apply Fin.ext; rw [hval t]; dsimp only [t]
        rw [Nat.add_mod_mod, show i_act.val + (m.val + b₁.n - i_act.val) = m.val + b₁.n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hzero := inactive_rows_zero_on_active_block S.next (fun i l => (S.P i l : ℚ))
        AG.rep AG.grp (fun i => (AG.ε i : ℚ))
        (fun i j hij l => by exact_mod_cast AG.hactive_row i j hij l)
        (fun i hi l => by
          have ha0 := congrFun ((AG.hgrp_none i).mp hi) l
          exact Rat.cast_eq_zero.mp ((div_eq_zero_iff.mp ha0).resolve_right (S.Kval_ne_zero i)))
        (fun j₀ => by
          obtain ⟨y, hy⟩ := AG.he_mem j₀
          exact ⟨y, fun i => by have := hy i; split_ifs at this ⊢ <;> simpa using this⟩)
        hi_act hg hsame l₀
      exact hl₀ (by exact_mod_cast hzero)
  choose g_m hg_m using hsrc_active
  -- Step 3: Groups `g_m 0..3` are pairwise distinct (from `AG.hphase_sync` and `hphase_dist`)
  have hg_dist : ∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ → g_m m₁ ≠ g_m m₂ := fun m₁ m₂ hne heq => by
    have hp1 := AG.hphase_sync (src m₁) (g_m m₁) (hg_m m₁)
    have hp2 := AG.hphase_sync (src m₂) (g_m m₁) (heq ▸ hg_m m₂)
    have hε1 := AG.hε_act (src m₁) (g_m m₁) (hg_m m₁)
    have hε2 := AG.hε_act (src m₂) (g_m m₁) (heq ▸ hg_m m₂)
    have hre : ∀ m : Fin 4, ((evalHoloGerm (b₁.A₀ : ℂ) (S.x (src m))).re : RadianCircle) =
        ((b₁.cPhase ⟨m.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) := fun m => by
      simp only [S, matchedPairCRS, src, Equiv.symm_apply_apply]; rfl
    rw [hre m₁] at hp1; rw [hre m₂] at hp2
    rcases hε1 with h1 | h1 <;> rcases hε2 with h2 | h2
    · rw [h1, one_zsmul] at hp1; rw [h2, one_zsmul] at hp2
      exact (hphase_dist m₁ m₂ hne).1 (hp1.trans hp2.symm)
    · rw [h1, one_zsmul] at hp1; rw [h2, neg_one_zsmul] at hp2
      exact (hphase_dist m₁ m₂ hne).2 (hp1.trans (by rw [hp2, neg_neg]))
    · rw [h1, neg_one_zsmul] at hp1; rw [h2, one_zsmul] at hp2
      exact (hphase_dist m₁ m₂ hne).2 (hp1.trans (by rw [hp2]))
    · rw [h1, neg_one_zsmul] at hp1; rw [h2, neg_one_zsmul] at hp2
      exact (hphase_dist m₁ m₂ hne).1 (hp1.trans hp2.symm)
  -- Step 4: Group sharing gives a target site `t₁ = inr j₁` in group `g_m 1`
  obtain ⟨j₁, hj₁⟩ := group_sharing_of_matched_branches b₁ b₂ hd₁_pos hd₂_pos hφ_an hφ_val hdφ hφ_tr
    hA_mem hB_mem u hu_ind hEu_alg P x₀ hx₀_mem hEx₀_mem hx_src hx_tgt AG ⟨⟨1, by omega⟩, hg_m 1⟩
  -- Step 5: Triple neighbor test at `(src 0, src 1, src 2)` and `(src 1, src 2, src 3)`
  have hs_step : ∀ (a : ℕ) (ha : a + 1 < 4),
      src ⟨a + 1, ha⟩ = S.next (src ⟨a, by omega⟩) := fun a ha => by
    change finSumFinEquiv (Sum.inl ⟨a + 1, by omega⟩) =
      pairNext b₁.hn b₂.hn (finSumFinEquiv (Sum.inl ⟨a, by omega⟩))
    rw [pairNext_inl]; congr 1; congr 1; apply Fin.ext
    simp [finNext, Nat.mod_eq_of_lt (by omega : a + 1 < b₁.n)]
  obtain ⟨hK1, hσ_pm, hcases⟩ := triple_neighbor_test S.next S.K_real S.hK_pos AG.grp AG.ε AG.hε_act
    AG.heq3 (hs_step 0 (by omega)) (hs_step 1 (by omega)) (hg_m 0) (hg_m 1) (hg_m 2) hj₁
    (hg_dist 0 1 (by decide)) (hg_dist 1 2 (by decide)) (hg_dist 0 2 (by decide))
  set σ : ℤ := AG.ε (finSumFinEquiv (Sum.inr j₁)) * AG.ε (src 1)
  have hK1_eq : b₁.A₀ * d₁.entry (b₁.i₀.val + 1) = b₂.A₀ * d₂.entry (b₂.i₀.val + j₁.val) := by
    have h := hK1.symm; simp only [S, matchedPairCRS, src, Equiv.symm_apply_apply] at h; exact h
  have hsync : (d₂ = d₁ ∧ b₂.A₀ = b₁.A₀) ∧
      ((b₁.A₀ * d₁.entry (b₁.i₀.val + 2) = b₂.A₀ * d₂.entry (b₂.i₀.val + (finNext b₂.hn j₁).val) ∧
          AG.grp (finSumFinEquiv (Sum.inr (finNext b₂.hn j₁))) = some (g_m 2) ∧
          AG.ε (finSumFinEquiv (Sum.inr (finNext b₂.hn j₁))) = σ * AG.ε (src 2)) ∨
       (b₁.A₀ * d₁.entry (b₁.i₀.val + 2) = b₂.A₀ * d₂.entry (b₂.i₀.val + ((finNext b₂.hn).symm j₁).val) ∧
          AG.grp (finSumFinEquiv (Sum.inr ((finNext b₂.hn).symm j₁))) = some (g_m 2) ∧
          AG.ε (finSumFinEquiv (Sum.inr ((finNext b₂.hn).symm j₁))) = σ * AG.ε (src 2))) := by
    rcases hcases with ⟨_, hgn2, _, hεn2⟩ | ⟨_, hgp2, _, hεp2⟩
    · have ht2_eq : S.next (finSumFinEquiv (Sum.inr j₁)) = finSumFinEquiv (Sum.inr (finNext b₂.hn j₁)) :=
        pairNext_inr ..
      obtain ⟨hK2, _, _⟩ := triple_neighbor_test S.next S.K_real S.hK_pos AG.grp AG.ε AG.hε_act
        AG.heq3 (hs_step 1 (by omega)) (hs_step 2 (by omega)) (hg_m 1) (hg_m 2) (hg_m 3) hgn2
        (hg_dist 1 2 (by decide)) (hg_dist 2 3 (by decide)) (hg_dist 1 3 (by decide))
      rw [ht2_eq] at hK2 hgn2 hεn2
      have hK2_eq : b₁.A₀ * d₁.entry (b₁.i₀.val + 2) =
          b₂.A₀ * d₂.entry (b₂.i₀.val + (finNext b₂.hn j₁).val) := by
        have h := hK2.symm; simp only [S, matchedPairCRS, src, Equiv.symm_apply_apply] at h; exact h
      have hent2 := (schedule_entry_eq_of_finNext b₂.hn b₂.hper_dvd b₂.i₀.val j₁).1
      have hdA := schedule_and_scale_eq_of_adjacent_kicks hγ b₁.hA₀_pos b₂.hA₀_pos hd₁ hd₂
        (i := b₁.i₀.val + 1) (j := b₂.i₀.val + j₁.val)
        (Or.inl ⟨hK1_eq, by rw [← hent2]; exact hK2_eq⟩)
      exact ⟨hdA, Or.inl ⟨hK2_eq, hgn2, hεn2⟩⟩
    · have ht2_eq : S.next.symm (finSumFinEquiv (Sum.inr j₁)) =
          finSumFinEquiv (Sum.inr ((finNext b₂.hn).symm j₁)) := pairNext_symm_inr ..
      obtain ⟨hK2, _, _⟩ := triple_neighbor_test S.next S.K_real S.hK_pos AG.grp AG.ε AG.hε_act
        AG.heq3 (hs_step 1 (by omega)) (hs_step 2 (by omega)) (hg_m 1) (hg_m 2) (hg_m 3) hgp2
        (hg_dist 1 2 (by decide)) (hg_dist 2 3 (by decide)) (hg_dist 1 3 (by decide))
      rw [ht2_eq] at hK2 hgp2 hεp2
      have hK2_eq : b₁.A₀ * d₁.entry (b₁.i₀.val + 2) =
          b₂.A₀ * d₂.entry (b₂.i₀.val + ((finNext b₂.hn).symm j₁).val) := by
        have h := hK2.symm; simp only [S, matchedPairCRS, src, Equiv.symm_apply_apply] at h; exact h
      have hent2 := (schedule_entry_eq_of_finNext b₂.hn b₂.hper_dvd b₂.i₀.val j₁).2
      have hdA := schedule_and_scale_eq_of_adjacent_kicks hγ b₁.hA₀_pos b₂.hA₀_pos hd₁ hd₂
        (i := b₁.i₀.val + 1) (j := b₂.i₀.val + ((finNext b₂.hn).symm j₁).val)
        (Or.inr ⟨by rw [hent2]; exact hK1_eq, hK2_eq⟩)
      exact ⟨hdA, Or.inr ⟨hK2_eq, hgp2, hεp2⟩⟩
  refine ⟨hsync.1.1, hsync.1.2, fun hdeq => ?_⟩
  -- Step 6: Orbit identification via `orbit_match_of_synchronized_state`
  subst hdeq
  have hAeq : b₂.A₀ = b₁.A₀ := hsync.1.2
  let e : Fin 2 := if σ = 1 then 0 else 1
  have hphase_match : ∀ (j : Fin b₂.n) (m : Fin 4),
      AG.grp (finSumFinEquiv (Sum.inr j)) = some (g_m m) →
      AG.ε (finSumFinEquiv (Sum.inr j)) = σ * AG.ε (src m) →
      ((b₂.cPhase j (b₂.A₀ : ℂ)).re : RadianCircle) =
        σ • ((b₁.cPhase ⟨m.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) := fun j m hgj hεj => by
    have hp_t := AG.hphase_sync (finSumFinEquiv (Sum.inr j)) (g_m m) hgj
    have hp_s := AG.hphase_sync (src m) (g_m m) (hg_m m)
    have hre_t : ((evalHoloGerm (b₁.A₀ : ℂ) (S.x (finSumFinEquiv (Sum.inr j)))).re : RadianCircle) =
        ((b₂.cPhase j (b₂.A₀ : ℂ)).re : RadianCircle) := by
      simp only [S, matchedPairCRS, Equiv.symm_apply_apply, holoGermCompAt_eval]; rfl
    have hre_s : ((evalHoloGerm (b₁.A₀ : ℂ) (S.x (src m))).re : RadianCircle) =
        ((b₁.cPhase ⟨m.val, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) := by
      simp only [S, matchedPairCRS, src, Equiv.symm_apply_apply]; rfl
    rw [hre_t] at hp_t; rw [hre_s] at hp_s
    rw [hp_t, hεj, mul_zsmul, ← hp_s]
  have hq1_match : ((b₂.cPhase j₁ (b₂.A₀ : ℂ)).re : RadianCircle) =
      σ • ((b₁.cPhase ⟨1, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle) :=
    hphase_match j₁ 1 hj₁ (by
      have hsq : AG.ε (src 1) * AG.ε (src 1) = 1 := by
        rcases AG.hε_act (src 1) (g_m 1) (hg_m 1) with h | h <;> simp [h]
      dsimp only [σ]; rw [mul_assoc, hsq, mul_one])
  let zT : Fin d₂.period × RadianTorus := (b₁.i₀, radianLiftProj (b₁.zR b₁.A₀))
  let wT : Fin d₂.period × RadianTorus := (b₂.i₀, radianLiftProj (b₂.zR b₂.A₀))
  have hz_per : (scheduleMap b₁.A₀ d₂)^[b₁.n] zT = zT := saddleBranch_torus_periodic b₁
  have hw_per : (scheduleMap b₁.A₀ d₂)^[b₂.n] wT = wT := by
    rw [← hAeq]; exact saddleBranch_torus_periodic b₂
  have hiter_snd : ∀ (k : ℕ) (x : Fin d₂.period × RadianTorus),
      ((scheduleMap b₁.A₀ d₂)^[k + 1] x).2.2 = ((scheduleMap b₁.A₀ d₂)^[k] x).2.1 := fun k x => by
    rw [Function.iterate_succ_apply']; rfl
  have hFz2 : (scheduleMap b₁.A₀ d₂)^[2] zT =
      (⟨(b₁.i₀.val + 2) % d₂.period, Nat.mod_lt _ d₂.period_pos⟩,
        ((b₁.cPhase ⟨2, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle),
        ((b₁.cPhase ⟨1, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [scheduleMap_iterate_proj]
    · exact saddleBranch_iter_phase_eq b₁ ⟨2, by omega⟩
    · rw [hiter_snd 1 zT]; exact saddleBranch_iter_phase_eq b₁ ⟨1, by omega⟩
  have hNe_Fz2 : (scheduleNeg d₂)^[e.val] ((scheduleMap b₁.A₀ d₂)^[2] zT) =
      (⟨(b₁.i₀.val + 2) % d₂.period, Nat.mod_lt _ d₂.period_pos⟩,
        σ • ((b₁.cPhase ⟨2, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle),
        σ • ((b₁.cPhase ⟨1, by omega⟩ (b₁.A₀ : ℂ)).re : RadianCircle)) := by
    rw [hFz2]
    have hσ_pm' : σ = 1 ∨ σ = -1 := hσ_pm
    rcases hσ_pm' with h1 | h1
    · rw [show e.val = 0 by dsimp only [e]; rw [h1]; rfl, h1]; simp
    · rw [show e.val = 1 by dsimp only [e]; rw [h1]; decide, h1]; simp [scheduleNeg]
  have hw_phase : ∀ (k : ℕ), ((scheduleMap b₁.A₀ d₂)^[k] wT).2.1 =
      ((b₂.cPhase ⟨k % b₂.n, Nat.mod_lt _ b₂.hn⟩ (b₂.A₀ : ℂ)).re : RadianCircle) := fun k => by
    have hq_mod : (scheduleMap b₁.A₀ d₂)^[k] wT = (scheduleMap b₁.A₀ d₂)^[k % b₂.n] wT := by
      have hdiv : k = k % b₂.n + b₂.n * (k / b₂.n) := by rw [add_comm]; exact (Nat.div_add_mod k b₂.n).symm
      have hmul : ∀ q : ℕ, (scheduleMap b₁.A₀ d₂)^[b₂.n * q] wT = wT := fun q => by
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hw_per, ih]
      conv_lhs => rw [hdiv, Function.iterate_add_apply, hmul]
    rw [hq_mod, ← hAeq]; exact saddleBranch_iter_phase_eq b₂ ⟨k % b₂.n, Nat.mod_lt _ b₂.hn⟩
  refine ⟨e, ?_⟩
  rcases hsync.2 with ⟨hK2, hgn2, hεn2⟩ | ⟨hK2, hgp2, hεp2⟩
  · refine orbit_match_of_synchronized_state b₁.hn b₂.hn hz_per hw_per (s := 2) (r := j₁.val + 1)
      (e := e) (Or.inl ?_)
    rw [hNe_Fz2]; refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [scheduleMap_iterate_proj]
      exact (sheet_eq_of_kick_eq hγ b₁.hA₀_pos hd₁ (k₁ := b₁.i₀.val + 2)
        (k₂ := b₂.i₀.val + (j₁.val + 1))
        (by rw [← Nat.add_assoc, ← (schedule_entry_eq_of_finNext b₂.hn b₂.hper_dvd b₂.i₀.val j₁).1]
            rw [hAeq] at hK2; exact hK2)).symm
    · rw [hw_phase (j₁.val + 1)]; exact hphase_match (finNext b₂.hn j₁) 2 hgn2 hεn2
    · rw [hiter_snd j₁.val wT, hw_phase j₁.val]
      have hmod : (⟨j₁.val % b₂.n, Nat.mod_lt _ b₂.hn⟩ : Fin b₂.n) = j₁ :=
        Fin.ext (Nat.mod_eq_of_lt j₁.isLt)
      rw [hmod]; exact hq1_match
  · refine orbit_match_of_synchronized_state b₁.hn b₂.hn hz_per hw_per
      (s := 2) (r := j₁.val + b₂.n - 1) (e := e) (Or.inr ?_)
    have hr1 : j₁.val + b₂.n - 1 + 1 = j₁.val + b₂.n := by omega
    rw [hNe_Fz2, hr1]; refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [scheduleMap_iterate_proj]; dsimp only [scheduleRev]
      have hsh1 : (⟨((b₂.i₀.val + (j₁.val + b₂.n)) % d₂.period + d₂.period - 1) % d₂.period,
          Nat.mod_lt _ d₂.period_pos⟩ : Fin d₂.period) =
          ⟨(b₂.i₀.val + ((finNext b₂.hn).symm j₁).val) % d₂.period, Nat.mod_lt _ d₂.period_pos⟩ := by
        apply Fin.ext
        change ((b₂.i₀.val + (j₁.val + b₂.n)) % d₂.period + d₂.period - 1) % d₂.period =
          (b₂.i₀.val + (j₁.val + b₂.n - 1) % b₂.n) % d₂.period
        obtain ⟨q, hq⟩ := b₂.hper_dvd
        have h1 : (b₂.i₀.val + (j₁.val + b₂.n - 1) % b₂.n) % d₂.period =
            (b₂.i₀.val + (j₁.val + b₂.n - 1)) % d₂.period := by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨q, hq⟩, ← Nat.add_mod]
        rw [h1]
        have h2 : (b₂.i₀.val + (j₁.val + b₂.n)) % d₂.period =
            ((b₂.i₀.val + (j₁.val + b₂.n - 1)) % d₂.period + 1) % d₂.period := by
          rw [show b₂.i₀.val + (j₁.val + b₂.n) = (b₂.i₀.val + (j₁.val + b₂.n - 1)) + 1 by omega,
            Nat.mod_add_mod]
        cases hd₁ with
        | inl h => subst h; simp [SineSchedule.period, Nat.mod_one]
        | inr h => subst h; simp only [SineSchedule.period]; omega
      rw [hsh1]
      exact (sheet_eq_of_kick_eq hγ b₁.hA₀_pos hd₁ (by rw [hAeq] at hK2; exact hK2)).symm
    · dsimp only [scheduleRev]
      rw [← hr1, hiter_snd (j₁.val + b₂.n - 1) wT, hw_phase (j₁.val + b₂.n - 1)]
      exact hphase_match ((finNext b₂.hn).symm j₁) 2 hgp2 hεp2
    · dsimp only [scheduleRev]
      rw [hw_phase (j₁.val + b₂.n)]
      have hmod : (⟨(j₁.val + b₂.n) % b₂.n, Nat.mod_lt _ b₂.hn⟩ : Fin b₂.n) = j₁ :=
        Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j₁.isLt])
      rw [hmod]; exact hq1_match

end FourPhaseRigidity

end SmallParameterStandardMap.Rigidity.R08
