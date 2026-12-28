module

public import SmallParameterStandardMap.Rigidity.R08.Step3a2b_BranchTraceOrder

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b1a, `≤ 600` lines): Real Zero Countability, Lifts, Branch & Graph Covers

1. `countable_real_zeros_of_analyticOnNhd`: any non-identically-zero holomorphic function on a
   real-centered ball has countably many real zeros on `(A₀ - r, A₀ + r)`.
2. `scheduleMap_iterate_proj`, `cocycleProdGen_eq_scheduleLiftDerivIter`, `radianLiftProj_eq_iff`,
   and `exists_saddleLift_of_periodic`: lifts torus saddle periodic orbits to `scheduleLiftIter`.
3. `saddleBranch_eq_eventually_of_eq_at`: any two `SaddleBranch`es agreeing at `A > 0` agree on a
   real and complex neighborhood of `A`.
4. `exists_countable_branchCover`: countable cover `𝓑 d` of all saddle periodic lifts.
5. `TraceGraph`, `exists_traceGraph`, `exists_countable_graphCover`: countable cover of all
   non-critical trace matches by local holomorphic graphs `B = φ(A)` with `deriv φ ≠ 0`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set
open scoped Topology

section RealZerosAndLift

/-- A holomorphic function on `Metric.ball (A₀ : ℂ) r` (`r > 0`) that is not identically zero
has countably many real zeros on `Ioo (A₀ - r) (A₀ + r)`. -/
lemma countable_real_zeros_of_analyticOnNhd {f : ℂ → ℂ} {A₀ r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (A₀ : ℂ) r))
    (hne : ∃ z ∈ Metric.ball (A₀ : ℂ) r, f z ≠ 0) :
    { t : ℝ | t ∈ Ioo (A₀ - r) (A₀ + r) ∧ f (t : ℂ) = 0 }.Countable := by
  let Z : Set ℝ := { t : ℝ | t ∈ Ioo (A₀ - r) (A₀ + r) ∧ f (t : ℂ) = 0 }
  have hisol : ∀ t ∈ Z, ∃ δ > 0, ∀ s ∈ Z, |s - t| < δ → s = t := fun t ht => by
    have ht_ball : (t : ℂ) ∈ Metric.ball (A₀ : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_lt_iff]
      exact ⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩
    have hnot_freq : ¬ ∃ᶠ z in 𝓝[≠] (t : ℂ), f z = 0 := fun hfreq => by
      obtain ⟨z, hz_ball, hfz⟩ := hne
      have hzero := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (A₀ : ℂ) r).isPreconnected ht_ball hfreq
      exact hfz (hzero hz_ball)
    rw [Filter.not_frequently] at hnot_freq
    obtain ⟨V, hV_open, htV, hVU⟩ := mem_nhdsWithin.mp hnot_freq
    obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV_open (t : ℂ) htV
    refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
    by_contra hst
    have hs_ball : (s : ℂ) ∈ Metric.ball (t : ℂ) δ := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]; exact hdist
    have hs_ne : (s : ℂ) ≠ (t : ℂ) := fun h => hst (Complex.ofReal_injective h)
    exact hVU ⟨hδV hs_ball, hs_ne⟩ hs.2
  have hrat : ∀ t : Z, ∃ pq : ℚ × ℚ, (pq.1 : ℝ) < t.1 ∧ (t.1 : ℝ) < (pq.2 : ℝ) ∧
      ∀ s ∈ Z, (pq.1 : ℝ) < s → s < (pq.2 : ℝ) → s = t.1 := fun t => by
    obtain ⟨δ, hδ_pos, hδ⟩ := hisol t.1 t.2
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show t.1 - δ < t.1 by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t.1 < t.1 + δ by linarith)
    refine ⟨(p, q), hp2, hq1, fun s hs hps hsq => hδ s hs (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  choose g hg1 hg2 hguniq using hrat
  have hinj : Function.Injective g := fun t₁ t₂ heq => by
    apply Subtype.ext
    have h1 := hg1 t₂; have h2 := hg2 t₂; rw [← heq] at h1 h2
    exact (hguniq t₁ t₂.1 t₂.2 h1 h2).symm
  exact Set.countable_coe_iff.mp (hinj.countable)

/-- Derivative of `b.cTrace` on the real interval equals `((deriv b.rTrace A) : ℂ)`. -/
lemma SaddleBranch.deriv_cTrace_ofReal {d : SineSchedule} (b : SaddleBranch d) {A : ℝ}
    (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    deriv b.cTrace (A : ℂ) = ((deriv b.rTrace A : ℝ) : ℂ) := by
  have hball : (A : ℂ) ∈ Metric.ball (b.A₀ : ℂ) b.r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hA.2], by linarith [hA.1]⟩
  have hc : HasDerivAt b.cTrace (deriv b.cTrace (A : ℂ)) (A : ℂ) :=
    (b.cTrace_analyticAt hball).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => b.cTrace (t : ℂ)) (deriv b.cTrace (A : ℂ)) A :=
    hc.comp_ofReal
  have heq : (fun t : ℝ => b.cTrace (t : ℂ)) =ᶠ[𝓝 A] (fun t : ℝ => (b.rTrace t : ℂ)) := by
    filter_upwards [Ioo_mem_nhds hA.1 hA.2] with t ht; exact b.cTrace_ofReal ht
  have hreal : HasDerivAt (fun t : ℝ => (b.rTrace t : ℂ)) (deriv b.cTrace (A : ℂ)) A :=
    hcomp.congr_of_eventuallyEq heq.symm
  have hre : HasDerivAt b.rTrace (deriv b.cTrace (A : ℂ)).re A :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt A hreal).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp)
  have him : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv b.cTrace (A : ℂ)).im A :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt A hreal).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp)
  exact Complex.ext hre.deriv.symm (by simpa using him.deriv.symm)

lemma SineSchedule.entry_mod_period (d : SineSchedule) (k : ℕ) :
    d.entry (k % d.period) = d.entry k := by
  cases d with
  | constant => rfl
  | alternating γ =>
    simp only [SineSchedule.period, SineSchedule.entry, Nat.mod_mod]

lemma scheduleMap_iterate_proj (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z_lift : ℝ × ℝ) (n : ℕ) :
    (scheduleMap A d)^[n] (i₀, radianLiftProj z_lift) =
      (⟨(i₀.val + n) % d.period, Nat.mod_lt _ d.period_pos⟩,
        radianLiftProj (scheduleLiftIter A d i₀.val n z_lift)) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero, scheduleLiftIter]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i₀.isLt).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, scheduleLiftIter]
    have hnat : ((i₀.val : ℤ) + (n : ℤ)).natAbs = i₀.val + n := by omega
    simp only [scheduleMap, scheduleLift, radianLiftProj, hnat, SineSchedule.entry_mod_period]
    refine Prod.ext (Fin.ext (by simp [Nat.add_assoc])) (Prod.ext ?_ rfl)
    have hsin : sineRad ((scheduleLiftIter A d (i₀.val : ℤ) n z_lift).1 : RadianCircle) =
        Real.sin (scheduleLiftIter A d (i₀.val : ℤ) n z_lift).1 :=
      Real.sin_periodic.lift_coe _
    rw [hsin]
    have hcoe : ∀ x y : ℝ, ((x : RadianCircle) + (y : RadianCircle)) = ((x + y : ℝ) : RadianCircle) :=
      fun _ _ => rfl
    have hcoe_sub : ∀ x y : ℝ, ((x : RadianCircle) - (y : RadianCircle)) = ((x - y : ℝ) : RadianCircle) :=
      fun _ _ => rfl
    rw [hcoe, hcoe_sub, hcoe]
    exact congrArg (fun x : ℝ => (x : RadianCircle)) (by ring)

lemma cocycleProdGen_eq_scheduleLiftDerivIter (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z_lift : ℝ × ℝ) (n : ℕ) :
    cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj z_lift) n =
      scheduleLiftDerivIter A d i₀.val n z_lift := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cocycleProdGen, scheduleLiftDerivIter, ih, scheduleMap_iterate_proj]
    congr 1
    have hnat : ((i₀.val : ℤ) + (n : ℤ)).natAbs = i₀.val + n := by omega
    have hcos : cosRad ((scheduleLiftIter A d (i₀.val : ℤ) n z_lift).1 : RadianCircle) =
        Real.cos (scheduleLiftIter A d (i₀.val : ℤ) n z_lift).1 :=
      Real.cos_periodic.lift_coe _
    simp only [scheduleDerivMat, scheduleLiftDeriv, radianLiftProj, hnat,
      SineSchedule.entry_mod_period, hcos]

lemma radianLiftProj_eq_iff (w z : ℝ × ℝ) :
    radianLiftProj w = radianLiftProj z ↔
      ∃ k_q k_p : ℤ, w = (z.1 + k_q * (2 * Real.pi), z.2 + k_p * (2 * Real.pi)) := by
  have h1 : ∀ a b : ℝ, ((a : RadianCircle) = (b : RadianCircle)) ↔
      ∃ k : ℤ, a = b + k * (2 * Real.pi) := fun a b => by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul] at hk; linarith
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul]; linarith
  simp only [radianLiftProj, Prod.mk.injEq, h1]
  constructor
  · rintro ⟨⟨k_q, hq⟩, ⟨k_p, hp⟩⟩; exact ⟨k_q, k_p, Prod.ext hq hp⟩
  · rintro ⟨k_q, k_p, h⟩; exact ⟨⟨k_q, congrArg Prod.fst h⟩, ⟨k_p, congrArg Prod.snd h⟩⟩

lemma exists_saddleLift_of_periodic (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (z_lift : ℝ × ℝ) (hz : radianLiftProj z_lift = z.2)
    (n : ℕ) (hper : (scheduleMap A d)^[n] z = z) :
    d.period ∣ n ∧
    ∃ k_q k_p : ℤ,
      scheduleLiftIter A d z.1.val n z_lift =
        (z_lift.1 + k_q * (2 * Real.pi), z_lift.2 + k_p * (2 * Real.pi)) ∧
      scheduleLiftDerivIter A d z.1.val n z_lift =
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n := by
  have hz_eq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz.symm
  have hiter := scheduleMap_iterate_proj A d z.1 z_lift n
  rw [← hz_eq, hper] at hiter
  have h1 : z.1.val = (z.1.val + n) % d.period := congrArg (fun x => x.1.val) hiter
  have hdvd : d.period ∣ n := by
    have hmod : (z.1.val + n) % d.period = (z.1.val + 0) % d.period := by
      rw [← h1, add_zero, Nat.mod_eq_of_lt z.1.isLt]
    have h0 := (Nat.ModEq.add_left_cancel' z.1.val hmod).symm
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h0.symm)
  have h2 : radianLiftProj (scheduleLiftIter A d z.1.val n z_lift) = radianLiftProj z_lift := by
    rw [hz]; exact (congrArg Prod.snd hiter).symm
  obtain ⟨k_q, k_p, hk⟩ := (radianLiftProj_eq_iff _ _).mp h2
  have hder : scheduleLiftDerivIter A d z.1.val n z_lift =
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n := by
    rw [hz_eq]; exact (cocycleProdGen_eq_scheduleLiftDerivIter A d z.1 z_lift n).symm
  exact ⟨hdvd, k_q, k_p, hk, hder⟩

end RealZerosAndLift

section CountableCoverAndGraphs

lemma SaddleBranch.h_per_real {d : SineSchedule} (b : SaddleBranch d) {A : ℝ}
    (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    scheduleLiftIter A d b.i₀.val b.n (b.zR A) =
      ((b.zR A).1 + b.k_q * (2 * Real.pi), (b.zR A).2 + b.k_p * (2 * Real.pi)) := by
  have hA_ball : (A : ℂ) ∈ Metric.ball (b.A₀ : ℂ) b.r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hA.2], by linarith [hA.1]⟩
  have hp := b.h_per (A : ℂ) hA_ball
  rw [b.zC_eq_ofReal hA, cScheduleLiftIter_ofReal] at hp
  exact Prod.ext (Complex.ofReal_injective (by simpa using congrArg Prod.fst hp))
    (Complex.ofReal_injective (by simpa using congrArg Prod.snd hp))

lemma SaddleBranch.continuousAt_zR {d : SineSchedule} (b : SaddleBranch d) {A : ℝ}
    (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) : ContinuousAt b.zR A := by
  have hA_ball : (A : ℂ) ∈ Metric.ball (b.A₀ : ℂ) b.r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hA.2], by linarith [hA.1]⟩
  have h1 := (b.h_an (A : ℂ) hA_ball).1.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have h2 := (b.h_an (A : ℂ) hA_ball).2.continuousAt.comp Complex.continuous_ofReal.continuousAt
  exact (Complex.reCLM.continuous.continuousAt.comp h1).prodMk
    (Complex.reCLM.continuous.continuousAt.comp h2)

/-- Any two `SaddleBranch`es with the same `(i₀, n, k_q, k_p)` agreeing at `A > 0` agree on a
neighborhood of `A` (both real and complex). -/
lemma saddleBranch_eq_eventually_of_eq_at {d : SineSchedule}
    (b₁ b₂ : SaddleBranch d) {A : ℝ} (hA : 0 < A)
    (hi : b₁.i₀ = b₂.i₀) (hn : b₁.n = b₂.n) (hkq : b₁.k_q = b₂.k_q) (hkp : b₁.k_p = b₂.k_p)
    (hA₁ : A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r))
    (hA₂ : A ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r))
    (hz : b₁.zR A = b₂.zR A) :
    b₁.zR =ᶠ[𝓝 A] b₂.zR ∧ b₁.rTrace =ᶠ[𝓝 A] b₂.rTrace ∧ b₁.cTrace =ᶠ[𝓝 (A : ℂ)] b₂.cTrace := by
  obtain ⟨b₃, hb₃_A, hb₃_i, hb₃_n, hb₃_kq, hb₃_kp, hb₃_z⟩ :=
    exists_holomorphic_saddle_branch d A hA b₁.i₀ (b₁.zR A) b₁.n b₁.hn b₁.hper_dvd
      b₁.k_q b₁.k_p (b₁.h_per_real hA₁) (b₁.h_hyp A hA₁)
  have hdist₁ : ∀ᶠ t in 𝓝 A, dist (b₁.zR t) (b₃.zR b₃.A₀) < b₃.ε := by
    have h0 : dist (b₁.zR A) (b₃.zR b₃.A₀) < b₃.ε := by rw [hb₃_A, hb₃_z, dist_self]; exact b₃.hε
    exact ((continuous_id.dist continuous_const).continuousAt.comp (b₁.continuousAt_zR hA₁)).eventually
      (isOpen_Iio.mem_nhds h0)
  have hdist₂ : ∀ᶠ t in 𝓝 A, dist (b₂.zR t) (b₃.zR b₃.A₀) < b₃.ε := by
    have h0 : dist (b₂.zR A) (b₃.zR b₃.A₀) < b₃.ε := by rw [hb₃_A, hb₃_z, hz, dist_self]; exact b₃.hε
    exact ((continuous_id.dist continuous_const).continuousAt.comp (b₂.continuousAt_zR hA₂)).eventually
      (isOpen_Iio.mem_nhds h0)
  have hz_ev : b₁.zR =ᶠ[𝓝 A] b₂.zR := by
    filter_upwards [Ioo_mem_nhds hA₁.1 hA₁.2, Ioo_mem_nhds hA₂.1 hA₂.2,
      Ioo_mem_nhds (a := b₃.A₀ - b₃.r) (b := b₃.A₀ + b₃.r)
        (by rw [hb₃_A]; linarith [b₃.hr]) (by rw [hb₃_A]; linarith [b₃.hr]),
      hdist₁, hdist₂] with t ht₁ ht₂ ht₃ hd₁ hd₂
    have heq₁ : b₁.zR t = b₃.zR t :=
      b₃.h_uniq t ht₃ (b₁.zR t) hd₁ (by rw [hb₃_i, hb₃_n, hb₃_kq, hb₃_kp]; exact b₁.h_per_real ht₁)
    have heq₂ : b₂.zR t = b₃.zR t :=
      b₃.h_uniq t ht₃ (b₂.zR t) hd₂ (by rw [hb₃_i, hb₃_n, hb₃_kq, hb₃_kp, hi, hn, hkq, hkp]; exact b₂.h_per_real ht₂)
    exact heq₁.trans heq₂.symm
  have hr_ev : b₁.rTrace =ᶠ[𝓝 A] b₂.rTrace := by
    filter_upwards [hz_ev] with t ht
    simp only [SaddleBranch.rTrace, hi, hn, ht]
  have hA₁_ball : (A : ℂ) ∈ Metric.ball (b₁.A₀ : ℂ) b₁.r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hA₁.2], by linarith [hA₁.1]⟩
  have hA₂_ball : (A : ℂ) ∈ Metric.ball (b₂.A₀ : ℂ) b₂.r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hA₂.2], by linarith [hA₂.1]⟩
  have hc_ev : b₁.cTrace =ᶠ[𝓝 (A : ℂ)] b₂.cTrace := by
    have h0 := analyticAt_eventually_zero_of_real_nhds
      (f := fun z : ℂ => b₁.cTrace z - b₂.cTrace z)
      ((b₁.cTrace_analyticAt hA₁_ball).sub (b₂.cTrace_analyticAt hA₂_ball))
      (by
        filter_upwards [hr_ev, Ioo_mem_nhds hA₁.1 hA₁.2, Ioo_mem_nhds hA₂.1 hA₂.2] with t ht ht₁ ht₂
        rw [b₁.cTrace_ofReal ht₁, b₂.cTrace_ofReal ht₂, ht, sub_self])
    exact h0.mono fun z hz => sub_eq_zero.mp hz
  exact ⟨hz_ev, hr_ev, hc_ev⟩

/-- Countable family of `SaddleBranch d` charts covering every saddle periodic lift of `d`. -/
lemma exists_countable_branchCover (d : SineSchedule) :
    ∃ 𝓑 : Set (SaddleBranch d), 𝓑.Countable ∧
      ∀ (A : ℝ), 0 < A → ∀ (i₀ : Fin d.period) (z_lift : ℝ × ℝ) (n : ℕ), 0 < n → d.period ∣ n →
        ∀ (k_q k_p : ℤ),
          scheduleLiftIter A d i₀.val n z_lift =
            (z_lift.1 + k_q * (2 * Real.pi), z_lift.2 + k_p * (2 * Real.pi)) →
          2 < |(scheduleLiftDerivIter A d i₀.val n z_lift).trace| →
          ∃ b ∈ 𝓑, b.i₀ = i₀ ∧ b.n = n ∧ b.k_q = k_q ∧ b.k_p = k_p ∧
            A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r) ∧ b.zR A = z_lift := by
  let Key := Fin d.period × ℕ × ℤ × ℤ
  have hKey_cover : ∀ key : Key,
      ∃ 𝓑_k : Set (SaddleBranch d), 𝓑_k.Countable ∧
        ∀ (A : ℝ), 0 < A → ∀ (z_lift : ℝ × ℝ), 0 < key.2.1 → d.period ∣ key.2.1 →
          scheduleLiftIter A d key.1.val key.2.1 z_lift =
            (z_lift.1 + key.2.2.1 * (2 * Real.pi), z_lift.2 + key.2.2.2 * (2 * Real.pi)) →
          2 < |(scheduleLiftDerivIter A d key.1.val key.2.1 z_lift).trace| →
          ∃ b ∈ 𝓑_k, b.i₀ = key.1 ∧ b.n = key.2.1 ∧ b.k_q = key.2.2.1 ∧ b.k_p = key.2.2.2 ∧
            A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r) ∧ b.zR A = z_lift := fun key => by
    let Sub := { b : SaddleBranch d // b.i₀ = key.1 ∧ b.n = key.2.1 ∧ b.k_q = key.2.2.1 ∧ b.k_p = key.2.2.2 }
    let U : Sub → Set (ℝ × (ℝ × ℝ)) := fun b =>
      Ioo (b.1.A₀ - b.1.r) (b.1.A₀ + b.1.r) ×ˢ Metric.ball (b.1.zR b.1.A₀) b.1.ε
    obtain ⟨t, ht_cnt, ht_eq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_Ioo.prod Metric.isOpen_ball)
    refine ⟨Subtype.val '' t, ht_cnt.image _, fun A hA z_lift hn hdvd hper hhyp => ?_⟩
    obtain ⟨b₀, hb₀_A, hb₀_i, hb₀_n, hb₀_kq, hb₀_kp, hb₀_z⟩ :=
      exists_holomorphic_saddle_branch d A hA key.1 z_lift key.2.1 hn hdvd key.2.2.1 key.2.2.2 hper hhyp
    let b₀' : Sub := ⟨b₀, hb₀_i, hb₀_n, hb₀_kq, hb₀_kp⟩
    have hmem : (A, z_lift) ∈ ⋃ b : Sub, U b := mem_iUnion.mpr ⟨b₀',
      ⟨by rw [hb₀_A]; linarith [b₀.hr], by rw [hb₀_A]; linarith [b₀.hr]⟩,
      by rw [hb₀_A, hb₀_z]; exact Metric.mem_ball_self b₀.hε⟩
    rw [← ht_eq, mem_iUnion₂] at hmem
    obtain ⟨b, hb_t, hA_b, hz_b⟩ := hmem
    refine ⟨b.1, ⟨b, hb_t, rfl⟩, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2, hA_b, ?_⟩
    have hper_b : scheduleLiftIter A d b.1.i₀.val b.1.n z_lift =
        (z_lift.1 + b.1.k_q * (2 * Real.pi), z_lift.2 + b.1.k_p * (2 * Real.pi)) := by
      rw [b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2]; exact hper
    exact (b.1.h_uniq A hA_b z_lift hz_b hper_b).symm
  choose 𝓑_k h𝓑_cnt h𝓑_cov using hKey_cover
  refine ⟨⋃ key : Key, 𝓑_k key, Set.countable_iUnion h𝓑_cnt,
    fun A hA i₀ z_lift n hn hdvd k_q k_p hper hhyp => ?_⟩
  obtain ⟨b, hb, hrest⟩ := h𝓑_cov (i₀, n, k_q, k_p) A hA z_lift hn hdvd hper hhyp
  exact ⟨b, Set.mem_iUnion.mpr ⟨(i₀, n, k_q, k_p), hb⟩, hrest⟩

/-- A local holomorphic graph `B = φ(A)` equating `b₂.cTrace (φ z) = b₁.cTrace z` with `deriv φ ≠ 0`. -/
structure TraceGraph (d₁ d₂ : SineSchedule) (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂) where
  A₀ : ℝ
  B₀ : ℝ
  r : ℝ
  δ : ℝ
  hr : 0 < r
  hδ : 0 < δ
  hA₀_sub : Ioo (A₀ - r) (A₀ + r) ⊆ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r)
  hB₀_sub : Ioo (B₀ - δ) (B₀ + δ) ⊆ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r)
  hball_sub : Metric.ball (A₀ : ℂ) r ⊆ Metric.ball (b₁.A₀ : ℂ) b₁.r
  φ : ℂ → ℂ
  h_an : AnalyticOnNhd ℂ φ (Metric.ball (A₀ : ℂ) r)
  h_A₀ : φ (A₀ : ℂ) = (B₀ : ℂ)
  h_ball : ∀ z ∈ Metric.ball (A₀ : ℂ) r, φ z ∈ Metric.ball (b₂.A₀ : ℂ) b₂.r
  h_real : ∀ A ∈ Ioo (A₀ - r) (A₀ + r),
    (φ (A : ℂ)).im = 0 ∧ (φ (A : ℂ)).re ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r)
  h_match : ∀ z ∈ Metric.ball (A₀ : ℂ) r, b₂.cTrace (φ z) = b₁.cTrace z
  h_deriv : ∀ z ∈ Metric.ball (A₀ : ℂ) r, deriv φ z ≠ 0
  h_uniq : ∀ A ∈ Ioo (A₀ - r) (A₀ + r), ∀ B ∈ Ioo (B₀ - δ) (B₀ + δ),
    b₂.rTrace B = b₁.rTrace A → B = (φ (A : ℂ)).re

private def scalarCLE (𝕜 : Type*) [NontriviallyNormedField 𝕜] (c : 𝕜) (hc : c ≠ 0) : 𝕜 ≃L[𝕜] 𝕜 :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.toSpanSingleton 𝕜 c)
    (ContinuousLinearMap.toSpanSingleton 𝕜 c⁻¹)
    (fun x => by simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; field_simp [hc])
    (fun x => by simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; field_simp [hc])

/-- Complex 1D IFT + real 1D IFT yields a `TraceGraph` at any non-critical trace match `(A₀, B₀)`. -/
lemma exists_traceGraph {d₁ d₂ : SineSchedule} (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂)
    {A₀ B₀ : ℝ}
    (hA₀ : A₀ ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r))
    (hB₀ : B₀ ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r))
    (hmatch : b₁.rTrace A₀ = b₂.rTrace B₀)
    (hd₁ : deriv b₁.rTrace A₀ ≠ 0) (hd₂ : deriv b₂.rTrace B₀ ≠ 0) :
    ∃ g : TraceGraph d₁ d₂ b₁ b₂, g.A₀ = A₀ ∧ g.B₀ = B₀ := by
  have hA₀_ball : (A₀ : ℂ) ∈ Metric.ball (b₁.A₀ : ℂ) b₁.r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hA₀.2], by linarith [hA₀.1]⟩
  have hB₀_ball : (B₀ : ℂ) ∈ Metric.ball (b₂.A₀ : ℂ) b₂.r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hB₀.2], by linarith [hB₀.1]⟩
  have hc₁_an : AnalyticAt ℂ b₁.cTrace (A₀ : ℂ) := b₁.cTrace_analyticAt hA₀_ball
  have hc₂_an : AnalyticAt ℂ b₂.cTrace (B₀ : ℂ) := b₂.cTrace_analyticAt hB₀_ball
  have hc₁_d : deriv b₁.cTrace (A₀ : ℂ) ≠ 0 := by
    rw [b₁.deriv_cTrace_ofReal hA₀]; exact Complex.ofReal_ne_zero.mpr hd₁
  have hc₂_d : deriv b₂.cTrace (B₀ : ℂ) ≠ 0 := by
    rw [b₂.deriv_cTrace_ofReal hB₀]; exact Complex.ofReal_ne_zero.mpr hd₂
  have hc₂_strict : HasStrictDerivAt b₂.cTrace (deriv b₂.cTrace (B₀ : ℂ)) (B₀ : ℂ) :=
    (hc₂_an.contDiffAt (n := (1 : ℕ))).hasStrictDerivAt_deriv one_ne_zero
  have hc₂_sf : HasStrictFDerivAt b₂.cTrace
      (scalarCLE ℂ (deriv b₂.cTrace (B₀ : ℂ)) hc₂_d : ℂ →L[ℂ] ℂ) (B₀ : ℂ) := hc₂_strict
  let e := hc₂_sf.toOpenPartialHomeomorph b₂.cTrace
  have hB₀_src : (B₀ : ℂ) ∈ e.source := hc₂_sf.mem_toOpenPartialHomeomorph_source
  have hval_eq : b₁.cTrace (A₀ : ℂ) = b₂.cTrace (B₀ : ℂ) := by
    rw [b₁.cTrace_ofReal hA₀, b₂.cTrace_ofReal hB₀, hmatch]
  have hval_tgt : b₁.cTrace (A₀ : ℂ) ∈ e.target := by rw [hval_eq]; exact e.map_source hB₀_src
  have hr₂_an : ∀ B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r), HasDerivAt b₂.rTrace (deriv b₂.rTrace B) B :=
    fun B hB => by
      have hB_ball : (B : ℂ) ∈ Metric.ball (b₂.A₀ : ℂ) b₂.r := by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_lt_iff]
        exact ⟨by linarith [hB.2], by linarith [hB.1]⟩
      have hcomp := (b₂.cTrace_analyticAt hB_ball).differentiableAt.hasDerivAt.comp_ofReal
      have hev : (fun t : ℝ => b₂.cTrace (t : ℂ)) =ᶠ[𝓝 B] (fun t : ℝ => (b₂.rTrace t : ℂ)) := by
        filter_upwards [Ioo_mem_nhds hB.1 hB.2] with t ht; exact b₂.cTrace_ofReal ht
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt B (hcomp.congr_of_eventuallyEq hev.symm)
      have hre' : HasDerivAt b₂.rTrace (deriv b₂.cTrace (B : ℂ)).re B :=
        hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp)
      simpa [b₂.deriv_cTrace_ofReal hB] using hre'
  have hr₂_strict : HasStrictDerivAt b₂.rTrace (deriv b₂.rTrace B₀) B₀ := by
    have hcont : ContinuousAt (fun B => deriv b₂.rTrace B) B₀ := by
      have hc_cont : ContinuousAt (fun t : ℝ => (deriv b₂.cTrace (t : ℂ)).re) B₀ :=
        Complex.reCLM.continuous.continuousAt.comp
          ((hc₂_an.deriv.continuousAt).comp Complex.continuous_ofReal.continuousAt)
      refine hc_cont.congr ?_
      filter_upwards [Ioo_mem_nhds hB₀.1 hB₀.2] with t ht
      rw [b₂.deriv_cTrace_ofReal ht]; rfl
    exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Filter.eventually_of_mem (Ioo_mem_nhds hB₀.1 hB₀.2) hr₂_an) hcont
  have hr₂_sf : HasStrictFDerivAt b₂.rTrace
      (scalarCLE ℝ (deriv b₂.rTrace B₀) hd₂ : ℝ →L[ℝ] ℝ) B₀ := hr₂_strict
  let eR := hr₂_sf.toOpenPartialHomeomorph b₂.rTrace
  have hB₀_srcR : B₀ ∈ eR.source := hr₂_sf.mem_toOpenPartialHomeomorph_source
  have hsrc_open : IsOpen (eR.source ∩ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r) ∩
      (Complex.ofReal ⁻¹' (e.source ∩ Metric.ball (b₂.A₀ : ℂ) b₂.r))) :=
    (eR.open_source.inter isOpen_Ioo).inter
      ((e.open_source.inter Metric.isOpen_ball).preimage Complex.continuous_ofReal)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hsrc_open B₀
    ⟨⟨hB₀_srcR, hB₀⟩, hB₀_src, hB₀_ball⟩
  let φ : ℂ → ℂ := fun z => e.symm (b₁.cTrace z)
  have he_symm_an : AnalyticAt ℂ e.symm (b₁.cTrace (A₀ : ℂ)) := by
    have hcs : ContinuousAt e.symm (b₁.cTrace (A₀ : ℂ)) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hval_tgt)
    have hsymm0 : e.symm (b₁.cTrace (A₀ : ℂ)) = (B₀ : ℂ) := by
      rw [hval_eq]; exact e.left_inv hB₀_src
    have hopen : ∀ᶠ w in 𝓝 (b₁.cTrace (A₀ : ℂ)),
        w ∈ e.target ∧ e.symm w ∈ Metric.ball (b₂.A₀ : ℂ) b₂.r ∧
        deriv b₂.cTrace (e.symm w) ≠ 0 := by
      refine Filter.Eventually.and (e.open_target.mem_nhds hval_tgt) ?_
      refine Filter.Eventually.and
        (hcs.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hsymm0.symm ▸ hB₀_ball))) ?_
      have hc₂_dcont : ContinuousAt (fun w => deriv b₂.cTrace (e.symm w)) (b₁.cTrace (A₀ : ℂ)) :=
        ContinuousAt.comp (g := deriv b₂.cTrace) (by rw [hsymm0]; exact hc₂_an.deriv.continuousAt) hcs
      exact hc₂_dcont.eventually_ne (by rw [hsymm0]; exact hc₂_d)
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    filter_upwards [hopen] with w ⟨hw_tgt, hw_ball, hdw_ne⟩
    have hw_an : AnalyticAt ℂ b₂.cTrace (e.symm w) := b₂.cTrace_analyticAt hw_ball
    have hw_strict : HasStrictDerivAt b₂.cTrace (deriv b₂.cTrace (e.symm w)) (e.symm w) :=
      (hw_an.contDiffAt (n := (1 : ℕ))).hasStrictDerivAt_deriv one_ne_zero
    exact (hw_strict.of_local_left_inverse
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw_tgt)) hdw_ne
      (Filter.eventually_of_mem (e.open_target.mem_nhds hw_tgt) fun _ hu => e.right_inv hu)).hasDerivAt.differentiableAt
  have hφ_an_at : AnalyticAt ℂ φ (A₀ : ℂ) := he_symm_an.comp hc₁_an
  have hφ_A₀ : φ (A₀ : ℂ) = (B₀ : ℂ) := by
    dsimp only [φ]; rw [hval_eq]; exact e.left_inv hB₀_src
  have hcond_ev : ∀ᶠ z in 𝓝 (A₀ : ℂ),
      z ∈ Metric.ball (b₁.A₀ : ℂ) b₁.r ∧
      b₁.cTrace z ∈ e.target ∧
      φ z ∈ Metric.ball (b₂.A₀ : ℂ) b₂.r ∧
      AnalyticAt ℂ φ z ∧
      deriv b₁.cTrace z ≠ 0 :=
    Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hA₀_ball)
      (Filter.Eventually.and (hc₁_an.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hval_tgt))
        (Filter.Eventually.and
          (hφ_an_at.continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (hφ_A₀.symm ▸ hB₀_ball)))
          (Filter.Eventually.and hφ_an_at.eventually_analyticAt
            (hc₁_an.deriv.continuousAt.eventually_ne hc₁_d))))
  have hreal_ev : ∀ᶠ A : ℝ in 𝓝 A₀,
      A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r) ∧
      b₁.rTrace A ∈ eR.target ∧
      eR.symm (b₁.rTrace A) ∈ Metric.ball B₀ δ := by
    have hr₁_cont : ContinuousAt b₁.rTrace A₀ := by
      have h1 : ContinuousAt (fun t : ℝ => (b₁.cTrace (t : ℂ)).re) A₀ :=
        Complex.reCLM.continuous.continuousAt.comp
          (hc₁_an.continuousAt.comp Complex.continuous_ofReal.continuousAt)
      refine h1.congr ?_
      filter_upwards [Ioo_mem_nhds hA₀.1 hA₀.2] with t ht; rw [b₁.cTrace_ofReal ht]; rfl
    have hvalR_tgt : b₁.rTrace A₀ ∈ eR.target := by rw [hmatch]; exact eR.map_source hB₀_srcR
    have heR_symm_cont : ContinuousAt (fun A => eR.symm (b₁.rTrace A)) A₀ :=
      (eR.continuousOn_symm.continuousAt (eR.open_target.mem_nhds hvalR_tgt)).comp hr₁_cont
    have heR0 : eR.symm (b₁.rTrace A₀) = B₀ := by rw [hmatch]; exact eR.left_inv hB₀_srcR
    exact Filter.Eventually.and (Ioo_mem_nhds hA₀.1 hA₀.2)
      (Filter.Eventually.and (hr₁_cont.preimage_mem_nhds (eR.open_target.mem_nhds hvalR_tgt))
        (heR_symm_cont.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by rw [heR0]; exact Metric.mem_ball_self hδ_pos))))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hcond_ev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp hreal_ev
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hreal_eq : ∀ A ∈ Ioo (A₀ - r) (A₀ + r), φ (A : ℂ) = (eR.symm (b₁.rTrace A) : ℂ) := fun A hA => by
    have hdist : dist A A₀ < r₂ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hA.2, min_le_right r₁ r₂], by linarith [hA.1, min_le_right r₁ r₂]⟩
    obtain ⟨hA_Ioo, hA_tgtR, hA_ballR⟩ := hr₂ hdist
    have hmem_src := hδ_sub hA_ballR
    have he_eq : e (eR.symm (b₁.rTrace A) : ℂ) = b₁.cTrace (A : ℂ) := by
      change b₂.cTrace (eR.symm (b₁.rTrace A) : ℂ) = b₁.cTrace (A : ℂ)
      rw [b₂.cTrace_ofReal hmem_src.1.2, b₁.cTrace_ofReal hA_Ioo]
      exact congrArg Complex.ofReal (eR.right_inv hA_tgtR)
    dsimp only [φ]; rw [← he_eq, e.left_inv hmem_src.2.1]
  refine ⟨{
    A₀ := A₀, B₀ := B₀, r := r, δ := δ, hr := hr_pos, hδ := hδ_pos,
    hA₀_sub := fun A hA => (hr₂ (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hA.2, min_le_right r₁ r₂], by linarith [hA.1, min_le_right r₁ r₂]⟩)).1,
    hB₀_sub := fun B hB => (hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hB.2], by linarith [hB.1]⟩)).1.2,
    hball_sub := fun z hz => (hr₁ ((Metric.mem_ball.mp hz).trans_le (min_le_left r₁ r₂))).1,
    φ := φ,
    h_an := fun z hz => (hr₁ ((Metric.mem_ball.mp hz).trans_le (min_le_left r₁ r₂))).2.2.2.1,
    h_A₀ := hφ_A₀,
    h_ball := fun z hz => (hr₁ ((Metric.mem_ball.mp hz).trans_le (min_le_left r₁ r₂))).2.2.1,
    h_real := fun A hA => by
      have hdist : dist A A₀ < r₂ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hA.2, min_le_right r₁ r₂], by linarith [hA.1, min_le_right r₁ r₂]⟩
      rw [hreal_eq A hA]
      exact ⟨Complex.ofReal_im _, by simpa using (hδ_sub (hr₂ hdist).2.2).1.2⟩,
    h_match := fun z hz => e.right_inv (hr₁ ((Metric.mem_ball.mp hz).trans_le (min_le_left r₁ r₂))).2.1,
    h_deriv := fun z hz => by
      have hcond := hr₁ ((Metric.mem_ball.mp hz).trans_le (min_le_left r₁ r₂))
      have hev : (fun w => b₂.cTrace (φ w)) =ᶠ[𝓝 z] b₁.cTrace := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact e.right_inv (hr₁ ((Metric.mem_ball.mp hw).trans_le (min_le_left r₁ r₂))).2.1
      have hchain : deriv b₁.cTrace z = deriv b₂.cTrace (φ z) * deriv φ z := by
        rw [← hev.deriv_eq]
        exact ((b₂.cTrace_analyticAt hcond.2.2.1).differentiableAt.hasDerivAt.comp z
          hcond.2.2.2.1.differentiableAt.hasDerivAt).deriv
      intro h0; rw [h0, mul_zero] at hchain; exact hcond.2.2.2.2 hchain
    h_uniq := fun A hA B hB hB_eq => by
      have hB_src : B ∈ eR.source := (hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hB.2], by linarith [hB.1]⟩)).1.1
      rw [hreal_eq A hA, Complex.ofReal_re, ← hB_eq]
      exact (eR.left_inv hB_src).symm
  }, rfl, rfl⟩

/-- Countable family of `TraceGraph`s covering all non-critical trace matches of `(b₁, b₂)`. -/
lemma exists_countable_graphCover {d₁ d₂ : SineSchedule}
    (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂) :
    ∃ 𝓖 : Set (TraceGraph d₁ d₂ b₁ b₂), 𝓖.Countable ∧
      ∀ A ∈ Ioo (b₁.A₀ - b₁.r) (b₁.A₀ + b₁.r), ∀ B ∈ Ioo (b₂.A₀ - b₂.r) (b₂.A₀ + b₂.r),
        b₁.rTrace A = b₂.rTrace B → deriv b₁.rTrace A ≠ 0 → deriv b₂.rTrace B ≠ 0 →
        ∃ g ∈ 𝓖, A ∈ Ioo (g.A₀ - g.r) (g.A₀ + g.r) ∧ g.φ (A : ℂ) = (B : ℂ) := by
  let U : TraceGraph d₁ d₂ b₁ b₂ → Set (ℝ × ℝ) :=
    fun g => Ioo (g.A₀ - g.r) (g.A₀ + g.r) ×ˢ Ioo (g.B₀ - g.δ) (g.B₀ + g.δ)
  obtain ⟨t, ht_cnt, ht_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_Ioo.prod isOpen_Ioo)
  refine ⟨t, ht_cnt, fun A hA B hB hmatch hd₁ hd₂ => ?_⟩
  obtain ⟨g₀, hg₀_A, hg₀_B⟩ := exists_traceGraph b₁ b₂ hA hB hmatch hd₁ hd₂
  have hmem : (A, B) ∈ ⋃ g, U g := mem_iUnion.mpr ⟨g₀,
    ⟨by rw [hg₀_A]; linarith [g₀.hr], by rw [hg₀_A]; linarith [g₀.hr]⟩,
    ⟨by rw [hg₀_B]; linarith [g₀.hδ], by rw [hg₀_B]; linarith [g₀.hδ]⟩⟩
  rw [← ht_eq, mem_iUnion₂] at hmem
  obtain ⟨g, hg_t, hA_g, hB_g⟩ := hmem
  refine ⟨g, hg_t, hA_g, ?_⟩
  have hre := g.h_uniq A hA_g B hB_g hmatch.symm
  exact Complex.ext hre.symm (g.h_real A hA_g).1

end CountableCoverAndGraphs

end SmallParameterStandardMap.Rigidity.R08
