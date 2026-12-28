module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b1b_MultiCopyCoupling

@[expose] public section

/-!
# `R18` Step 7b2b2a1: Measurable Regularity, `CanonRecenterValid`, and `GoodEndRecSet`

Provides the Borel-measurable predicates that bridge coupled multi-copy limits back to `CS.ℙ_s`:
1. `measurableSet_isScheduleRegular`: for any `MeasurableCrossingRV X`, `{ ω | ∃ χ, IsScheduleRegular ... }`
   is Borel measurable (via countable Cauchy/limit quantifiers).
2. `measurable_canonLiftPoint_uncurry` & `measurable_canonLiftDeriv_uncurry`.
3. `CanonRecenterValid`, `measurableSet_canonRecenterValid`, `canonRecenterValid_of_recentering`,
   and `isCanonicalRecentering_of_canonRecenterValid`.
4. `endCrossing`, `GoodEndRecSet`, `measurableSet_GoodEndRecSet`, `ae_mem_GoodEndRecSet`, and
   `goodEndRec_crossing_props` (extracting regular crossings and canonical curves via `hRP`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Borel Measurability of `IsScheduleRegular` and `canonLiftPoint`/`canonLiftDeriv` -/

private lemma measurable_matMul2_sp {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Fin 2) (Fin 2) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => A x * B x) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have heq : (fun x => (A x * B x) i j) = fun x => A x i 0 * B x 0 j + A x i 1 * B x 1 j := funext fun x => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact (((measurable_pi_apply 0 |>.comp (measurable_pi_apply i |>.comp hA)).mul
    (measurable_pi_apply j |>.comp (measurable_pi_apply 0 |>.comp hB))).add
    ((measurable_pi_apply 1 |>.comp (measurable_pi_apply i |>.comp hA)).mul
    (measurable_pi_apply j |>.comp (measurable_pi_apply 1 |>.comp hB))))

private lemma measurable_schedule_cocycles (d : SineSchedule) :
    ∀ n : ℕ,
      Measurable (fun q : ℝ × (Fin d.period × RadianTorus) =>
        cocycleProdGen (scheduleMap q.1 d) (scheduleDerivMat q.1 d) q.2 n) ∧
      Measurable (fun q : ℝ × (Fin d.period × RadianTorus) =>
        cocycleProdGen (scheduleInvMap q.1 d) (scheduleInvDerivMat q.1 d) q.2 n) := by
  have hcoe_m : Measurable (fun x : ℝ => (x : RadianCircle)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  have hrev : Measurable (scheduleRev d) := by
    unfold scheduleRev
    exact ((measurable_of_finite (fun j : Fin d.period => (⟨(j.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hmap : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleMap q.1 d q.2) := by
    unfold scheduleMap
    have hidx : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) =>
        (⟨(q.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
      (measurable_of_finite (fun j : Fin d.period => (⟨(j.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
        (measurable_fst.comp measurable_snd)
    have hq : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => q.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hp : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => q.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hent : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => d.entry q.2.1.val) :=
      (measurable_of_finite (fun j : Fin d.period => d.entry j.val)).comp (measurable_fst.comp measurable_snd)
    exact hidx.prodMk ((((hq.add hq).sub hp).add
      (hcoe_m.comp ((measurable_fst.mul hent).mul (continuous_sineRad.measurable.comp hq)))).prodMk hq)
  have hinv1 : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap q.1 d q.2) :=
    hrev.comp (hmap.comp (measurable_fst.prodMk (hrev.comp measurable_snd)))
  have hfwd_it : ∀ k : ℕ, Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => (scheduleMap q.1 d)^[k] q.2) := fun k => by
    induction k with
    | zero => exact measurable_snd
    | succ r ih =>
      have h := hmap.comp (measurable_fst.prodMk ih)
      convert h using 1; exact funext fun q => Function.iterate_succ_apply' (scheduleMap q.1 d) r q.2
  have hinv_it : ∀ k : ℕ, Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => (scheduleInvMap q.1 d)^[k] q.2) := fun k => by
    induction k with
    | zero => exact measurable_snd
    | succ r ih =>
      have h := hinv1.comp (measurable_fst.prodMk ih)
      convert h using 1; exact funext fun q => Function.iterate_succ_apply' (scheduleInvMap q.1 d) r q.2
  have hdmat_fwd : ∀ {g : ℝ × (Fin d.period × RadianTorus) → Fin d.period × RadianTorus}, Measurable g →
      Measurable (fun q => scheduleDerivMat q.1 d (g q)) := fun {g} hg => by
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
    have hent : Measurable (fun q => d.entry (g q).1.val) :=
      (measurable_of_finite (fun j : Fin d.period => d.entry j.val)).comp (measurable_fst.comp hg)
    have hcos : Measurable (fun q => cosRad (g q).2.1) :=
      continuous_cosRad.measurable.comp (measurable_fst.comp (measurable_snd.comp hg))
    fin_cases a <;> fin_cases b <;> dsimp [scheduleDerivMat]
    · exact measurable_const.add ((measurable_fst.mul hent).mul hcos)
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
  have hdmat_inv : ∀ {g : ℝ × (Fin d.period × RadianTorus) → Fin d.period × RadianTorus}, Measurable g →
      Measurable (fun q => scheduleInvDerivMat q.1 d (g q)) := fun {g} hg => by
    have hprev := hinv1.comp (measurable_fst.prodMk hg)
    have hent : Measurable (fun q => d.entry (scheduleInvMap q.1 d (g q)).1.val) :=
      (measurable_of_finite (fun j : Fin d.period => d.entry j.val)).comp (measurable_fst.comp hprev)
    have hcos : Measurable (fun q => cosRad (scheduleInvMap q.1 d (g q)).2.1) :=
      continuous_cosRad.measurable.comp (measurable_fst.comp (measurable_snd.comp hprev))
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
    have hM_eq : ∀ q : ℝ × (Fin d.period × RadianTorus),
        scheduleInvDerivMat q.1 d (g q) =
          !![0, 1; -1, 2 + q.1 * d.entry (scheduleInvMap q.1 d (g q)).1.val * cosRad (scheduleInvMap q.1 d (g q)).2.1] := fun q => by
      unfold scheduleInvDerivMat scheduleDerivMat
      rw [Matrix.inv_def, show (!![2 + q.1 * d.entry (scheduleInvMap q.1 d (g q)).1.val *
        cosRad (scheduleInvMap q.1 d (g q)).2.1, (-1 : ℝ); 1, 0]).det = 1 by simp [Matrix.det_fin_two],
        Ring.inverse_one, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    simp_rw [hM_eq]
    fin_cases a <;> fin_cases b <;> dsimp
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const.add ((measurable_fst.mul hent).mul hcos)
  intro n; induction n with
  | zero => exact ⟨measurable_const, measurable_const⟩
  | succ r ih =>
    exact ⟨measurable_matMul2_sp (hdmat_fwd (hfwd_it r)) ih.1,
      measurable_matMul2_sp (hdmat_inv (hinv_it r)) ih.2⟩

private lemma measurableSet_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {u : ℕ → Ω → ℝ} (hu : ∀ n, Measurable (u n)) :
    MeasurableSet { ω : Ω | Tendsto (fun n => u n ω) atTop (𝓝 0) } := by
  have hEq : { ω : Ω | Tendsto (fun n => u n ω) atTop (𝓝 0) } =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, { ω : Ω | |u n ω| < 1 / ((k : ℝ) + 1) } := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, Real.dist_eq, sub_zero]
    constructor
    · intro h k; exact h _ (by positivity)
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun n hn => (hN n hn).trans hk⟩
  rw [hEq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hu n).abs measurable_const

private lemma measurableSet_exists_pos_limit_quad {Ω : Type*} [MeasurableSpace Ω]
    {u₁ u₂ u₃ u₄ : ℕ → Ω → ℝ}
    (h1 : ∀ n, Measurable (u₁ n)) (h2 : ∀ n, Measurable (u₂ n))
    (h3 : ∀ n, Measurable (u₃ n)) (h4 : ∀ n, Measurable (u₄ n)) :
    MeasurableSet { ω : Ω | ∃ χ : ℝ, 0 < χ ∧
      Tendsto (fun n => u₁ n ω) atTop (𝓝 χ) ∧ Tendsto (fun n => u₂ n ω) atTop (𝓝 (-χ)) ∧
      Tendsto (fun n => u₃ n ω) atTop (𝓝 (-χ)) ∧ Tendsto (fun n => u₄ n ω) atTop (𝓝 χ) } := by
  have hEq : { ω : Ω | ∃ χ : ℝ, 0 < χ ∧
      Tendsto (fun n => u₁ n ω) atTop (𝓝 χ) ∧ Tendsto (fun n => u₂ n ω) atTop (𝓝 (-χ)) ∧
      Tendsto (fun n => u₃ n ω) atTop (𝓝 (-χ)) ∧ Tendsto (fun n => u₄ n ω) atTop (𝓝 χ) } =
      (⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N, { ω : Ω | |u₁ m ω - u₁ n ω| < 1 / ((k : ℝ) + 1) }) ∩
      (⋃ m : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, { ω : Ω | 1 / ((m : ℝ) + 1) ≤ u₁ n ω }) ∩
      { ω : Ω | Tendsto (fun n => u₂ n ω + u₁ n ω) atTop (𝓝 0) } ∩
      { ω : Ω | Tendsto (fun n => u₃ n ω + u₁ n ω) atTop (𝓝 0) } ∩
      { ω : Ω | Tendsto (fun n => u₄ n ω - u₁ n ω) atTop (𝓝 0) } := by
    ext ω; simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨χ, hχ, ht1, ht2, ht3, ht4⟩
      refine ⟨⟨⟨⟨fun k => ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht1.cauchySeq (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨N, fun m hm n hn => by simpa only [Real.dist_eq] using hN m hm n hn⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hχ
        obtain ⟨N, hN⟩ := eventually_atTop.mp (ht1.eventually (Ioi_mem_nhds hm))
        exact ⟨m, N, fun n hn => (hN n hn).le⟩
      · simpa only [neg_add_cancel] using ht2.add ht1
      · simpa only [neg_add_cancel] using ht3.add ht1
      · simpa only [sub_self] using ht4.sub ht1
    · rintro ⟨⟨⟨⟨hcau, m, N, hpos⟩, ht21⟩, ht31⟩, ht41⟩
      have hcs : CauchySeq (fun n => u₁ n ω) := Metric.cauchySeq_iff.mpr fun ε hε => by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N₀, hN₀⟩ := hcau k
        exact ⟨N₀, fun a ha b hb => by rw [Real.dist_eq]; exact (hN₀ a ha b hb).trans hk⟩
      obtain ⟨χ, ht1⟩ := cauchySeq_tendsto_of_complete hcs
      have hχ : 0 < χ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
        (ge_of_tendsto ht1 (eventually_atTop.mpr ⟨N, hpos⟩))
      refine ⟨χ, hχ, ht1, ?_, ?_, ?_⟩
      · simpa only [zero_sub] using (ht21.sub ht1).congr fun n => by ring
      · simpa only [zero_sub] using (ht31.sub ht1).congr fun n => by ring
      · simpa only [zero_add] using (ht41.add ht1).congr fun n => by ring
  rw [hEq]
  refine ((((MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((h1 m).sub (h1 n)).abs measurable_const).inter
    (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (h1 n))).inter
    (measurableSet_tendsto_zero fun n => (h2 n).add (h1 n))).inter
    (measurableSet_tendsto_zero fun n => (h3 n).add (h1 n))).inter
    (measurableSet_tendsto_zero fun n => (h4 n).sub (h1 n))

private lemma measurable_crossing_cocycle_gen {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X)
    (F_coc : ∀ (d : SineSchedule), ℝ × (Fin d.period × RadianTorus) → Matrix (Fin 2) (Fin 2) ℝ)
    (hF_alt : Measurable (F_coc (.alternating γ))) (hF_con : Measurable (F_coc .constant)) :
    Measurable (fun ω => F_coc (X ω).label.schedule ((X ω).label.scale, (X ω).point)) := by
  have hb_m : Measurable (fun ω => (X ω).label.schedule.isAlternating) := measurable_fst.comp hX
  have hA_m : Measurable (fun ω => (X ω).label.scale) := measurable_fst.comp (measurable_snd.comp hX)
  have hi0_m : Measurable (fun ω => (X ω).point.1.val) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX)))
  have hpt2_m : Measurable (fun ω => (X ω).point.2) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX))))
  have hidx2 : Measurable (fun ω => (⟨(X ω).point.1.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin (SineSchedule.alternating γ).period)) :=
    (measurable_of_countable (fun j : ℕ => (⟨j % 2, Nat.mod_lt _ (by decide)⟩ : Fin (SineSchedule.alternating γ).period))).comp hi0_m
  have hq_alt : Measurable (fun ω => ((X ω).label.scale, ((⟨(X ω).point.1.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin (SineSchedule.alternating γ).period), (X ω).point.2))) :=
    hA_m.prodMk (hidx2.prodMk hpt2_m)
  have hq_con : Measurable (fun ω => ((X ω).label.scale, ((⟨0, Nat.zero_lt_one⟩ : Fin SineSchedule.constant.period), (X ω).point.2))) :=
    hA_m.prodMk (measurable_const.prodMk hpt2_m)
  have hmb : MeasurableSet { ω : Ω | (X ω).label.schedule.isAlternating = true } :=
    hb_m (measurableSet_singleton true)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have h1 : (fun ω => F_coc (X ω).label.schedule ((X ω).label.scale, (X ω).point) i j) =
      fun ω => if (X ω).label.schedule.isAlternating = true then
        F_coc (.alternating γ) ((X ω).label.scale, (⟨(X ω).point.1.val % 2, Nat.mod_lt _ (by decide)⟩, (X ω).point.2)) i j
      else
        F_coc .constant ((X ω).label.scale, (⟨0, Nat.zero_lt_one⟩, (X ω).point.2)) i j := funext fun ω => by
    cases hXeq : X ω with | mk lbl pt E Y hbr =>
    cases lbl with | mk sch hvs sc hsp mult hmn =>
    rcases hvs with rfl | rfl
    · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte]
      have h0 : pt = (⟨0, Nat.zero_lt_one⟩, pt.2) := Prod.ext (Fin.ext (by
        have hlt : pt.1.val < 1 := pt.1.isLt; change pt.1.val = 0; omega)) rfl
      exact congrArg (fun z => F_coc .constant (sc, z) i j) h0
    · simp only [SineSchedule.isAlternating, ↓reduceIte]
      have hmod : pt = (⟨pt.1.val % 2, Nat.mod_lt _ (by decide)⟩, pt.2) := Prod.ext (Fin.ext (by
        have hlt : pt.1.val < 2 := pt.1.isLt; change pt.1.val = pt.1.val % 2; exact (Nat.mod_eq_of_lt hlt).symm)) rfl
      exact congrArg (fun z => F_coc (.alternating γ) (sc, z) i j) hmod
  rw [h1]
  have ha_ij : Measurable (fun q => F_coc (.alternating γ) q i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF_alt)
  have hc_ij : Measurable (fun q => F_coc .constant q i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF_con)
  exact Measurable.ite hmb (ha_ij.comp hq_alt) (hc_ij.comp hq_con)

private lemma measurable_crossing_cocycles {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) (n : ℕ) :
    Measurable (fun ω => cocycleProdGen (scheduleMap (X ω).label.scale (X ω).label.schedule)
      (scheduleDerivMat (X ω).label.scale (X ω).label.schedule) (X ω).point n) ∧
    Measurable (fun ω => cocycleProdGen (scheduleInvMap (X ω).label.scale (X ω).label.schedule)
      (scheduleInvDerivMat (X ω).label.scale (X ω).label.schedule) (X ω).point n) :=
  ⟨measurable_crossing_cocycle_gen hX (fun d q => cocycleProdGen (scheduleMap q.1 d) (scheduleDerivMat q.1 d) q.2 n)
      (measurable_schedule_cocycles (.alternating γ) n).1 (measurable_schedule_cocycles .constant n).1,
   measurable_crossing_cocycle_gen hX (fun d q => cocycleProdGen (scheduleInvMap q.1 d) (scheduleInvDerivMat q.1 d) q.2 n)
      (measurable_schedule_cocycles (.alternating γ) n).2 (measurable_schedule_cocycles .constant n).2⟩

/-- For any `MeasurableCrossingRV X`, the set of outcomes where `X ω` is schedule-regular is
Borel measurable. -/
theorem measurableSet_isScheduleRegular {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) :
    MeasurableSet { ω : Ω | ∃ χ : ℝ, IsScheduleRegular (X ω).label.scale (X ω).label.schedule
      (X ω).point (X ω).E (X ω).Y χ } := by
  have hE_m : Measurable (fun ω => (X ω).E) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX)))))
  have hY_m : Measurable (fun ω => (X ω).Y) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX)))))
  have hlog_norm : ∀ {f : Ω → ℝ × ℝ}, Measurable f → ∀ n : ℕ,
      Measurable (fun ω => Real.log (norm2 (f ω)) / (n : ℝ)) := fun {f} hf n =>
    (Real.measurable_log.comp (((hf.fst.pow_const 2).add (hf.snd.pow_const 2)).sqrt)).div measurable_const
  have happ : ∀ {M : Ω → Matrix (Fin 2) (Fin 2) ℝ} {v : Ω → ℝ × ℝ}, Measurable M → Measurable v →
      Measurable (fun ω => matApp (M ω) (v ω)) := fun hM hv =>
    (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hM)).mul hv.fst).add
      ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hM)).mul hv.snd)).prodMk
    (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hM)).mul hv.fst).add
      ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hM)).mul hv.snd))
  have hcoc_m := measurable_crossing_cocycles hX
  have hdet_m : MeasurableSet { ω : Ω | det2 (X ω).E (X ω).Y ≠ 0 } :=
    (((hE_m.fst.mul hY_m.snd).sub (hE_m.snd.mul hY_m.fst)) (measurableSet_singleton 0)).compl
  have hquad := measurableSet_exists_pos_limit_quad
    (fun n => hlog_norm (happ (hcoc_m n).1 hE_m) n)
    (fun n => hlog_norm (happ (hcoc_m n).1 hY_m) n)
    (fun n => hlog_norm (happ (hcoc_m n).2 hE_m) n)
    (fun n => hlog_norm (happ (hcoc_m n).2 hY_m) n)
  have hEq : { ω : Ω | ∃ χ : ℝ, IsScheduleRegular (X ω).label.scale (X ω).label.schedule
      (X ω).point (X ω).E (X ω).Y χ } =
      { ω : Ω | det2 (X ω).E (X ω).Y ≠ 0 } ∩
      { ω : Ω | ∃ χ : ℝ, 0 < χ ∧
        Tendsto (fun n => Real.log (norm2 (matApp (cocycleProdGen (scheduleMap (X ω).label.scale (X ω).label.schedule) (scheduleDerivMat (X ω).label.scale (X ω).label.schedule) (X ω).point n) (X ω).E)) / (n : ℝ)) atTop (𝓝 χ) ∧
        Tendsto (fun n => Real.log (norm2 (matApp (cocycleProdGen (scheduleMap (X ω).label.scale (X ω).label.schedule) (scheduleDerivMat (X ω).label.scale (X ω).label.schedule) (X ω).point n) (X ω).Y)) / (n : ℝ)) atTop (𝓝 (-χ)) ∧
        Tendsto (fun n => Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap (X ω).label.scale (X ω).label.schedule) (scheduleInvDerivMat (X ω).label.scale (X ω).label.schedule) (X ω).point n) (X ω).E)) / (n : ℝ)) atTop (𝓝 (-χ)) ∧
        Tendsto (fun n => Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap (X ω).label.scale (X ω).label.schedule) (scheduleInvDerivMat (X ω).label.scale (X ω).label.schedule) (X ω).point n) (X ω).Y)) / (n : ℝ)) atTop (𝓝 χ) } := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, IsScheduleRegular]
    exact ⟨fun ⟨χ, hχ, hd, h1, h2, h3, h4⟩ => ⟨hd, χ, hχ, h1, h2, h3, h4⟩,
      fun ⟨hd, χ, hχ, h1, h2, h3, h4⟩ => ⟨χ, hχ, hd, h1, h2, h3, h4⟩⟩
  rw [hEq]; exact hdet_m.inter hquad

lemma measurable_canonLiftPoint_and_deriv_uncurry {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) :
    Measurable (fun p : Ω × ℝ => canonLiftPoint (X p.1).label.scale (X p.1).label.schedule
      (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) ∧
    Measurable (fun p : Ω × ℝ => canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule
      (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) := by
  have hcode : Measurable (fun p : Ω × ℝ => (X p.1).encode) := hX.comp measurable_fst
  have hb_m : Measurable (fun p : Ω × ℝ => (X p.1).label.schedule.isAlternating) := measurable_fst.comp hcode
  have hA_m : Measurable (fun p : Ω × ℝ => (X p.1).label.scale) := measurable_fst.comp (measurable_snd.comp hcode)
  have hi0_m : Measurable (fun p : Ω × ℝ => (X p.1).point.1.val) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hcode)))
  have hpt2_m : Measurable (fun p : Ω × ℝ => (X p.1).point.2) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hcode))))
  have hY_m : Measurable (fun p : Ω × ℝ => (X p.1).Y) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hcode)))))
  have hz0_m : Measurable (fun p : Ω × ℝ => radianTorusLift (X p.1).point.2) := measurable_radianTorusLift.comp hpt2_m
  have happrox_fixed : ∀ (d : SineSchedule) (n : ℕ),
      Measurable (fun q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        canonPointApprox q.1.1 d (q.1.2.1 : ℤ) q.1.2.2.1 q.1.2.2.2 q.2 n) := fun d n => by
    have hlift_m : ∀ (k : ℕ), Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => scheduleLiftIter q.1 d (q.2.1 : ℤ) k q.2.2) := fun k => by
      induction k with
      | zero => exact measurable_snd.comp measurable_snd
      | succ r ih =>
        have hent : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => d.entry ((q.2.1 : ℤ) + (r : ℤ)).natAbs) :=
          (measurable_of_countable (fun j : ℕ => d.entry ((j : ℤ) + (r : ℤ)).natAbs)).comp (measurable_fst.comp measurable_snd)
        exact (((ih.fst.const_mul 2).add ((measurable_fst.mul hent).mul (Real.continuous_sin.measurable.comp ih.fst))).sub ih.snd).prodMk ih.fst
    have hderiv_m : ∀ (k : ℕ), Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => scheduleLiftDerivIter q.1 d (q.2.1 : ℤ) k q.2.2) := fun k => by
      induction k with
      | zero => exact measurable_const
      | succ r ih =>
        have hent : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => d.entry ((q.2.1 : ℤ) + (r : ℤ)).natAbs) :=
          (measurable_of_countable (fun j : ℕ => d.entry ((j : ℤ) + (r : ℤ)).natAbs)).comp (measurable_fst.comp measurable_snd)
        have hstep : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) =>
            scheduleLiftDeriv q.1 d ((q.2.1 : ℤ) + (r : ℤ)) (scheduleLiftIter q.1 d (q.2.1 : ℤ) r q.2.2)) := by
          refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
          fin_cases a <;> fin_cases b <;> dsimp [scheduleLiftDeriv]
          · exact measurable_const.add ((measurable_fst.mul hent).mul (Real.continuous_cos.measurable.comp (hlift_m r).fst))
          · exact measurable_const
          · exact measurable_const
          · exact measurable_const
        exact measurable_matMul2_sp hstep ih
    have hinv_m : ∀ (k : ℕ), Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => scheduleLiftInvIter q.1 d (q.2.1 : ℤ) k q.2.2) := fun k => by
      induction k with
      | zero => exact measurable_snd.comp measurable_snd
      | succ r ih =>
        have hi : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => q.2.1) := measurable_fst.comp measurable_snd
        have hw : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => q.2.2) := measurable_snd.comp measurable_snd
        have hent : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => d.entry ((q.2.1 : ℤ) + (r : ℤ)).natAbs) :=
          (measurable_of_countable (fun j : ℕ => d.entry ((j : ℤ) + (r : ℤ)).natAbs)).comp hi
        have hstep : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => scheduleLiftInv q.1 d ((q.2.1 : ℤ) + (r : ℤ)) q.2.2) :=
          hw.snd.prodMk (((hw.snd.const_mul 2).add ((measurable_fst.mul hent).mul (Real.continuous_sin.measurable.comp hw.snd))).sub hw.fst)
        exact ih.comp (measurable_fst.prodMk (hi.prodMk hstep))
    let base_q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ × ℕ × (ℝ × ℝ) := fun q => (q.1.1, q.1.2.1, q.1.2.2.1)
    have hbase_m : Measurable base_q := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hD_m := (hderiv_m n).comp hbase_m
    have hY_q : Measurable (fun q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ => q.1.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hDY_m : Measurable (fun q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ => matApp (scheduleLiftDerivIter q.1.1 d (q.1.2.1 : ℤ) n q.1.2.2.1) q.1.2.2.2) :=
      (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hD_m)).mul hY_q.fst).add
        ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hD_m)).mul hY_q.snd)).prodMk
      (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hD_m)).mul hY_q.fst).add
        ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hD_m)).mul hY_q.snd))
    exact (hinv_m n).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (((hlift_m n).comp hbase_m).add (measurable_snd.smul hDY_m))))
  have hpt_m : Measurable (fun p : Ω × ℝ => canonLiftPoint (X p.1).label.scale (X p.1).label.schedule
      (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) := by
    have hq_m : Measurable (fun p : Ω × ℝ => (((X p.1).label.scale, (X p.1).point.1.val, radianTorusLift (X p.1).point.2, (X p.1).Y), p.2)) :=
      (hA_m.prodMk (hi0_m.prodMk (hz0_m.prodMk hY_m))).prodMk measurable_snd
    refine measurable_cauchyLim2 fun n => ?_
    have heq : (fun p : Ω × ℝ => canonPointApprox (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 n) =
        fun p => if (X p.1).label.schedule.isAlternating then
          canonPointApprox (X p.1).label.scale (.alternating γ) (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 n
        else
          canonPointApprox (X p.1).label.scale .constant (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 n := funext fun p => by
      cases hXeq : X p.1 with | mk lbl pt E Y hbr =>
      cases lbl with | mk sch hvs sc hsp mult hmn =>
      rcases hvs with rfl | rfl <;> simp [SineSchedule.isAlternating]
    rw [heq]
    exact Measurable.ite (hb_m (measurableSet_singleton true))
      ((happrox_fixed (.alternating γ) n).comp hq_m) ((happrox_fixed .constant n).comp hq_m)
  have hY_t_m : Measurable (fun p : Ω × ℝ => canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule
      (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) := by
    refine measurable_cauchyLim2 fun m => ?_
    have hsh : Measurable (fun p : Ω × ℝ => (p.1, p.2 + (((m + 1 : ℕ) : ℝ)⁻¹))) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact (measurable_const (a := ((m + 1 : ℕ) : ℝ))).smul ((hpt_m.comp hsh).sub hpt_m)
  exact ⟨hpt_m, hY_t_m⟩

/-! ## 2. Borel `CanonRecenterValid` Predicate -/

/-- Borel-measurable certificate that `canonRecenter t X` is a genuine regular canonical-curve
recentering of `X` at parameter `t`. -/
def CanonRecenterValid {γ : ℝ} (X : LabeledCrossing γ) (t : ℝ) : Prop :=
  (canonRecenter t X).point.2 = radianLiftProj (canonLiftPoint X.label.scale X.label.schedule
      X.point.1.val (radianTorusLift X.point.2) X.Y t) ∧
  (canonRecenter t X).Y = canonLiftDeriv X.label.scale X.label.schedule
      X.point.1.val (radianTorusLift X.point.2) X.Y t ∧
  ∃ χ_t : ℝ, IsScheduleRegular X.label.scale X.label.schedule
      (canonRecenter t X).point (canonRecenter t X).E (canonRecenter t X).Y χ_t

theorem measurableSet_canonRecenterValid {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) :
    MeasurableSet { p : Ω × ℝ | CanonRecenterValid (X p.1) p.2 } := by
  have hrec_m : MeasurableCrossingRV (fun p : Ω × ℝ => canonRecenter p.2 (X p.1)) :=
    measurable_canonRecenter_uncurry hX
  obtain ⟨hpt_m, hY_t_m⟩ := measurable_canonLiftPoint_and_deriv_uncurry hX
  have hcoe_m : Measurable (fun x : ℝ => (x : RadianCircle)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  have hpt_rad_m : Measurable (fun p : Ω × ℝ => radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule
      (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2)) :=
    (hcoe_m.comp hpt_m.fst).prodMk (hcoe_m.comp hpt_m.snd)
  have hrec_pt2_m : Measurable (fun p : Ω × ℝ => (canonRecenter p.2 (X p.1)).point.2) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hrec_m))))
  have hrec_Y_m : Measurable (fun p : Ω × ℝ => (canonRecenter p.2 (X p.1)).Y) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hrec_m)))))
  have h1 : MeasurableSet { p : Ω × ℝ | (canonRecenter p.2 (X p.1)).point.2 =
      radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule
        (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) } :=
    measurableSet_eq_fun hrec_pt2_m hpt_rad_m
  have h2 : MeasurableSet { p : Ω × ℝ | (canonRecenter p.2 (X p.1)).Y =
      canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule
        (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 } :=
    measurableSet_eq_fun hrec_Y_m hY_t_m
  have h3 : MeasurableSet { p : Ω × ℝ | ∃ χ_t : ℝ, IsScheduleRegular (X p.1).label.scale (X p.1).label.schedule
      (canonRecenter p.2 (X p.1)).point (canonRecenter p.2 (X p.1)).E (canonRecenter p.2 (X p.1)).Y χ_t } :=
    measurableSet_isScheduleRegular hrec_m
  have hEq : { p : Ω × ℝ | CanonRecenterValid (X p.1) p.2 } =
      ({ p : Ω × ℝ | (canonRecenter p.2 (X p.1)).point.2 =
        radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule
          (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) } ∩
      { p : Ω × ℝ | (canonRecenter p.2 (X p.1)).Y =
        canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule
          (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 }) ∩
      { p : Ω × ℝ | ∃ χ_t : ℝ, IsScheduleRegular (X p.1).label.scale (X p.1).label.schedule
        (canonRecenter p.2 (X p.1)).point (canonRecenter p.2 (X p.1)).E (canonRecenter p.2 (X p.1)).Y χ_t } := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq, CanonRecenterValid]; tauto
  rw [hEq]
  exact (h1.inter h2).inter h3

lemma canonLiftPoint_and_deriv_eq_of_curve {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (radianTorusLift X.point.2) X.E X.Y X.label.multiplier) (t : ℝ) :
    canonLiftPoint X.label.scale X.label.schedule X.point.1.val (radianTorusLift X.point.2) X.Y t = C.Γ 0 t ∧
    canonLiftDeriv X.label.scale X.label.schedule X.point.1.val (radianTorusLift X.point.2) X.Y t = deriv (C.Γ 0) t := by
  have hz₀ : radianLiftProj (radianTorusLift X.point.2) = X.point.2 := radianLiftProj_radianTorusLift X.point.2
  have hpt : ∀ s : ℝ, canonLiftPoint X.label.scale X.label.schedule X.point.1.val
      (radianTorusLift X.point.2) X.Y s = C.Γ 0 s := fun s =>
    cauchyLim2_eq_of_tendsto (tendsto_canonPointApprox hz₀ hreg X.bracket_one C s)
  refine ⟨hpt t, cauchyLim2_eq_of_tendsto ?_⟩
  have hseq : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
      Eventually.of_forall fun m => Set.mem_Ioi.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))⟩
  exact (((((C.analytic 0 t (mem_univ _)).differentiableAt).hasDerivAt).tendsto_slope_zero_right).comp hseq).congr fun m => by
    dsimp only [Function.comp_apply]; rw [inv_inv, hpt, hpt]

lemma canonRecenterValid_of_recentering {γ : ℝ} {X X' : LabeledCrossing γ} {t χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (radianTorusLift X.point.2) X.E X.Y X.label.multiplier)
    (hrec : IsCanonicalRecentering X X' t) :
    CanonRecenterValid X t := by
  obtain ⟨hpt, hder⟩ := canonLiftPoint_and_deriv_eq_of_curve hreg C t
  obtain ⟨hpt_c, hY_c, hreg_c⟩ := (canonRecenter_spec_of_recentering hrec).2.2
    (radianTorusLift X.point.2) C (radianLiftProj_radianTorusLift X.point.2)
  exact ⟨by rw [hpt, hpt_c], by rw [hder, hY_c], hreg_c⟩

lemma isCanonicalRecentering_of_canonRecenterValid {γ : ℝ} {X : LabeledCrossing γ} {t χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (radianTorusLift X.point.2) X.E X.Y X.label.multiplier)
    (hv : CanonRecenterValid X t) :
    IsCanonicalRecentering X (canonRecenter t X) t ∧
    (canonRecenter t X).point = (X.point.1, radianLiftProj (C.Γ 0 t)) ∧
    (canonRecenter t X).Y = deriv (C.Γ 0) t ∧
    ∃ χ_t : ℝ, IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 t)) (canonRecenter t X).E (deriv (C.Γ 0) t) χ_t := by
  obtain ⟨hpt_eq, hder_eq⟩ := canonLiftPoint_and_deriv_eq_of_curve hreg C t
  have hpt1 : (canonRecenter t X).point.1 = X.point.1 := by unfold canonRecenter; dsimp only; split_ifs <;> rfl
  have hpt : (canonRecenter t X).point = (X.point.1, radianLiftProj (C.Γ 0 t)) :=
    Prod.ext hpt1 (by rw [← hpt_eq]; exact hv.1)
  have hY : (canonRecenter t X).Y = deriv (C.Γ 0) t := by rw [← hder_eq]; exact hv.2.1
  obtain ⟨χ_t, hreg_t⟩ := hv.2.2
  rw [hpt, hY] at hreg_t
  have hbr : X.label.multiplier * det2 (canonRecenter t X).E (deriv (C.Γ 0) t) = 1 := by
    rw [← hY]; exact (canonRecenter t X).bracket_one
  have hrec_eq : canonRecenter t X =
      { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)),
        E := (canonRecenter t X).E, Y := deriv (C.Γ 0) t, bracket_one := hbr } :=
    (show ∀ (pt : Fin X.label.schedule.period × RadianTorus) (Ev Yv : ℝ × ℝ)
        (hb₁ : X.label.multiplier * det2 Ev Yv = 1) (hb₂ : X.label.multiplier * det2 Ev (deriv (C.Γ 0) t) = 1),
        pt = (X.point.1, radianLiftProj (C.Γ 0 t)) → Yv = deriv (C.Γ 0) t →
        ({ label := X.label, point := pt, E := Ev, Y := Yv, bracket_one := hb₁ } : LabeledCrossing γ) =
        { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)), E := Ev, Y := deriv (C.Γ 0) t, bracket_one := hb₂ } from by
      rintro _ _ _ _ _ rfl rfl; rfl) _ _ _ _ hbr hpt hY
  refine ⟨⟨radianTorusLift X.point.2, (canonRecenter t X).E, χ, χ_t, C, hbr,
    radianLiftProj_radianTorusLift X.point.2, hreg, hreg_t, ⟨0, hrec_eq⟩⟩,
    hpt, hY, χ_t, hreg_t⟩

/-! ## 3. Measurable `GoodEndRecSet` and Canonical Curve Extraction -/

/-- Canonical inward crossing extracted from an `EndRecSpace` record. -/
def endCrossing {D_plus D_minus C : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) (e : EndRecSpace) : LabeledCrossing (D_minus / D_plus) :=
  if isLeft then limInwardCrossing hDp hDm hC true e.1.1 (unsquashReal (e.1.2 : ℝ))
  else limInwardCrossing hDp hDm hC false e.2.1 (unsquashReal (e.2.2 : ℝ))

lemma measurableCrossingRV_endCrossing {D_plus D_minus C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C) (isLeft : Bool) :
    MeasurableCrossingRV (endCrossing hDp hDm hC isLeft) := by
  cases isLeft
  · exact measurableCrossingRV_limInwardCrossing hDp hDm hC false
      (W := fun e : EndRecSpace => e.2.1) (U := fun e : EndRecSpace => unsquashReal (e.2.2 : ℝ))
      (measurable_fst.comp measurable_snd)
      (measurable_unsquashReal.comp (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)))
  · exact measurableCrossingRV_limInwardCrossing hDp hDm hC true
      (W := fun e : EndRecSpace => e.1.1) (U := fun e : EndRecSpace => unsquashReal (e.1.2 : ℝ))
      (measurable_fst.comp measurable_fst)
      (measurable_unsquashReal.comp (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)))

/-- Borel set of well-formed endpoint records in `EndRecSpace` carrying regular inward crossings
and canonical `sqFast` coordinates. -/
def GoodEndRecSet (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) : Set EndRecSpace :=
  let S := limSys D_plus D_minus hC
  { e : EndRecSpace |
    |(e.1.2 : ℝ)| < 1 ∧ |(e.2.2 : ℝ)| < 1 ∧
    e.1.1 ∈ GoodLim D_plus D_minus C₁ hC ∧ 0 < S.chi (limX e.1.1 0) ∧
    (sl2UnitStep (actionFrame (limX e.1.1 0).1)⁻¹ (limE e.1.1 0) = S.E_dir (limX e.1.1 0) ∨
      sl2UnitStep (actionFrame (limX e.1.1 0).1)⁻¹ (limE e.1.1 0) = -S.E_dir (limX e.1.1 0)) ∧
    (∀ t : ℤ, (e.1.1 t).1.1 = sqFast (limX e.1.1 t)) ∧
    e.2.1 ∈ GoodLim D_plus D_minus C₁ hC ∧ limitingRightRev (limX e.2.1 0) ∈ S.oseledetsSet ∧
    0 < S.chi (limX e.2.1 0) ∧
    (sl2UnitStep (actionFrame (limX e.2.1 0).1)⁻¹ (limE e.2.1 0) = S.Y_dir (limX e.2.1 0) ∨
      sl2UnitStep (actionFrame (limX e.2.1 0).1)⁻¹ (limE e.2.1 0) = -S.Y_dir (limX e.2.1 0)) ∧
    (∀ t : ℤ, (e.2.1 t).1.1 = sqFast (limX e.2.1 t)) }

private lemma measurable_unitStep_actionFrameInv_sp :
    Measurable fun w : KLimPath => sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) := by
  have hM0 : Measurable fun w : KLimPath => sl2MatApp (actionFrame 0)⁻¹ (limE w 0) :=
    ((measurable_const.mul (measurable_limE 0).fst).add (measurable_const.mul (measurable_limE 0).snd)).prodMk
      ((measurable_const.mul (measurable_limE 0).fst).add (measurable_const.mul (measurable_limE 0).snd))
  have hV : Measurable fun w : KLimPath => sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0) := by
    have heqV : (fun w : KLimPath => sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)) =
        fun w => if (limX w 0).1 = 0 then sl2MatApp (actionFrame 0)⁻¹ (limE w 0)
        else sl2MatApp (limInwardFrameInv true (limX w 0).1) (limE w 0) := funext fun w => by
      by_cases h0 : (limX w 0).1 = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte, limInwardFrameInv_eq h0, limInwardFrame]
    rw [heqV]
    exact Measurable.ite ((measurable_fst.comp (measurable_limX 0)) (measurableSet_singleton 0))
      hM0 (measurable_limInwardFrameInv_apply true)
  have hN : Measurable fun w : KLimPath => (sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)))⁻¹ :=
    ((by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable.comp hV).inv
  exact (hN.mul hV.fst).prodMk (hN.mul hV.snd)

theorem measurableSet_GoodEndRecSet (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) :
    MeasurableSet (GoodEndRecSet D_plus D_minus C₁ hC) := by
  let S := limSys D_plus D_minus hC
  have : BorelSpace KFast := inferInstance
  have : SecondCountableTopology KFast := inferInstance
  have hcan_m : MeasurableSet { w : KLimPath | ∀ t : ℤ, (w t).1.1 = sqFast (limX w t) } := by
    have hEq : { w : KLimPath | ∀ t : ℤ, (w t).1.1 = sqFast (limX w t) } =
        ⋂ t : ℤ, { w : KLimPath | (w t).1.1 = sqFast (limX w t) } := by ext w; simp
    rw [hEq]
    exact MeasurableSet.iInter fun t =>
      ((measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (continuous_sqFast.measurable.comp (measurable_limX t))) isClosed_diagonal.measurableSet
  have hwL_m : Measurable (fun e : EndRecSpace => e.1.1) := measurable_fst.comp measurable_fst
  have hwR_m : Measurable (fun e : EndRecSpace => e.2.1) := measurable_fst.comp measurable_snd
  have huL_m : Measurable (fun e : EndRecSpace => (e.1.2 : ℝ)) := measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
  have huR_m : Measurable (fun e : EndRecSpace => (e.2.2 : ℝ)) := measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  have hL_set : MeasurableSet { w : KLimPath | w ∈ GoodLim D_plus D_minus C₁ hC ∧ 0 < S.chi (limX w 0) ∧
      (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.E_dir (limX w 0) ∨
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.E_dir (limX w 0)) ∧
      (∀ t : ℤ, (w t).1.1 = sqFast (limX w t)) } :=
    (measurableSet_GoodLim D_plus D_minus C₁ hC).inter <|
      (measurableSet_lt measurable_const (S.measurable_chi.comp (measurable_limX 0))).inter <|
        ((measurableSet_eq_fun measurable_unitStep_actionFrameInv_sp (S.measurable_E_dir.comp (measurable_limX 0))).union
          (measurableSet_eq_fun measurable_unitStep_actionFrameInv_sp (S.measurable_E_dir.comp (measurable_limX 0)).neg)).inter hcan_m
  have hR_set : MeasurableSet { w : KLimPath | w ∈ GoodLim D_plus D_minus C₁ hC ∧
      limitingRightRev (limX w 0) ∈ S.oseledetsSet ∧ 0 < S.chi (limX w 0) ∧
      (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.Y_dir (limX w 0) ∨
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.Y_dir (limX w 0)) ∧
      (∀ t : ℤ, (w t).1.1 = sqFast (limX w t)) } :=
    (measurableSet_GoodLim D_plus D_minus C₁ hC).inter <|
      (S.measurableSet_oseledetsSet.preimage (measurable_limitingRightRev.comp (measurable_limX 0))).inter <|
        (measurableSet_lt measurable_const (S.measurable_chi.comp (measurable_limX 0))).inter <|
          ((measurableSet_eq_fun measurable_unitStep_actionFrameInv_sp (S.measurable_Y_dir.comp (measurable_limX 0))).union
            (measurableSet_eq_fun measurable_unitStep_actionFrameInv_sp (S.measurable_Y_dir.comp (measurable_limX 0)).neg)).inter hcan_m
  have hEq : GoodEndRecSet D_plus D_minus C₁ hC =
      ({ e : EndRecSpace | |(e.1.2 : ℝ)| < 1 } ∩ { e : EndRecSpace | |(e.2.2 : ℝ)| < 1 }) ∩
      (((fun e : EndRecSpace => e.1.1) ⁻¹' { w | w ∈ GoodLim D_plus D_minus C₁ hC ∧ 0 < S.chi (limX w 0) ∧
        (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.E_dir (limX w 0) ∨
          sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.E_dir (limX w 0)) ∧
        (∀ t : ℤ, (w t).1.1 = sqFast (limX w t)) }) ∩
      ((fun e : EndRecSpace => e.2.1) ⁻¹' { w | w ∈ GoodLim D_plus D_minus C₁ hC ∧
        limitingRightRev (limX w 0) ∈ S.oseledetsSet ∧ 0 < S.chi (limX w 0) ∧
        (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.Y_dir (limX w 0) ∨
          sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.Y_dir (limX w 0)) ∧
        (∀ t : ℤ, (w t).1.1 = sqFast (limX w t)) })) := by
    ext e; simp only [GoodEndRecSet, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
      exact ⟨⟨a1, a2⟩, ⟨a3, a4, a5, a6⟩, ⟨a7, a8, a9, a10, a11⟩⟩
    · rintro ⟨⟨a1, a2⟩, ⟨a3, a4, a5, a6⟩, ⟨a7, a8, a9, a10, a11⟩⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  rw [hEq]
  exact ((measurableSet_lt huL_m.abs measurable_const).inter (measurableSet_lt huR_m.abs measurable_const)).inter
    ((hL_set.preimage hwL_m).inter (hR_set.preimage hwR_m))

/-- On any `CoupledSelectionLimit` with strict loss, `((CS.w_L, squash u_L), (CS.w_R, squash u_R))`
lies in `GoodEndRecSet` almost surely. -/
theorem ae_mem_GoodEndRecSet {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)} {δ₀ : ℝ}
    {K_aux : Type*} [MetricSpace K_aux] [CompactSpace K_aux] [MeasurableSpace K_aux] [BorelSpace K_aux]
    {auxRec : ℕ → LiftState Torus × ℝ → K_aux}
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel δ₀ K_aux auxRec) :
    let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
    ∀ᵐ ω ∂CS.ℙ_s, ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω))) ∈
      GoodEndRecSet D_plus D_minus L.C₁ hC := by
  let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
  have _ : IsProbabilityMeasure CS.ℙ_s := CS.isProb_s
  have _ : IsProbabilityMeasure L.μ_K := L.isProb_K
  obtain ⟨_, _, _, _, _, _, hae_good⟩ := coupledSelectionLimit_crossings hDp hDm L hℓ_nn hℓ_lt CS
    (D_exc := ∅) countable_empty
  have hcanon_ae : (∀ᵐ ω ∂CS.ℙ_s, ∀ t : ℤ, (CS.w_L ω t).1.1 = sqFast (limX (CS.w_L ω) t)) ∧
      (∀ᵐ ω ∂CS.ℙ_s, ∀ t : ℤ, (CS.w_R ω t).1.1 = sqFast (limX (CS.w_R ω) t)) := by
    let E_can : Set KLimPath := { w | ∀ t : ℤ, (w t).1.1 = sqFast (limX w t) }
    have : BorelSpace KFast := inferInstance
    have : SecondCountableTopology KFast := inferInstance
    have hE_m : MeasurableSet E_can := by
      have hEq : E_can = ⋂ t : ℤ, { w : KLimPath | (w t).1.1 = sqFast (limX w t) } := by ext w; simp [E_can]
      rw [hEq]; exact MeasurableSet.iInter fun t =>
        ((measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
          (continuous_sqFast.measurable.comp (measurable_limX t))) isClosed_diagonal.measurableSet
    have hKc_zero : (Measure.map canonKLim L.μ_K) E_canᶜ = 0 := by
      rw [Measure.map_apply measurable_canonKLim hE_m.compl]
      have hemp : canonKLim ⁻¹' E_canᶜ = ∅ := by
        ext w; simp only [mem_preimage, mem_compl_iff, E_can, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        intro t; dsimp only [canonKLim, limX]; rw [unsqFast_sqFast]
      rw [hemp, measure_empty]
    have hside : ∀ {w_rec : CS.Ω_s → KLimPath} {u_rec : CS.Ω_s → ℝ} {W : KLimPath → ℝ},
        Measurable w_rec → Measurable u_rec →
        Measure.map (fun ω => (w_rec ω, u_rec ω)) CS.ℙ_s ≤
          ENNReal.ofReal δ₀⁻¹ • (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
            { q | 0 < q.2 ∧ q.2 < W q.1 }) →
        ∀ᵐ ω ∂CS.ℙ_s, w_rec ω ∈ E_can := fun {w_rec u_rec W} hw_m hu_m hdom => by
      rw [ae_iff]; have h1 := hdom (E_canᶜ ×ˢ univ)
      rw [Measure.map_apply (hw_m.prodMk hu_m) (hE_m.compl.prod MeasurableSet.univ)] at h1
      have h2 : (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
          { q | 0 < q.2 ∧ q.2 < W q.1 }) (E_canᶜ ×ˢ univ) = 0 := by
        refine nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq ?_)
        rw [Measure.prod_prod, hKc_zero, zero_mul]
      rw [Measure.smul_apply, smul_eq_mul, h2, mul_zero] at h1
      have hset : (fun a => (w_rec a, u_rec a)) ⁻¹' (E_canᶜ ×ˢ univ) = { a | w_rec a ∉ E_can } := by ext; simp
      rw [hset] at h1; exact nonpos_iff_eq_zero.mp h1
    exact ⟨hside CS.measurable_w_L CS.measurable_u_L CS.left_dom,
      hside CS.measurable_w_R CS.measurable_u_R CS.right_dom⟩
  have hsq_lt : ∀ x : ℝ, |(squashToI1 x : ℝ)| < 1 := fun x => by
    dsimp only [squashToI1]
    have hpos : 0 < 1 + |x| := by positivity
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]; linarith
  filter_upwards [hae_good, hcanon_ae.1, hcanon_ae.2] with ω hG hcL hcR
  exact ⟨hsq_lt _, hsq_lt _, hG.1, hG.2.1, hG.2.2.2.1, hcL,
    hG.2.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.1, hcR⟩

/-- Deterministic extraction of schedule regularity, inward vector identity, and canonical stable
curves (from `RegularProfilesProp`) for any `e ∈ GoodEndRecSet`. -/
lemma goodEndRec_crossing_props {D_plus D_minus C₁ C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (hRP : RegularProfilesProp) {e : EndRecSpace}
    (he : e ∈ GoodEndRecSet D_plus D_minus C₁ hC) :
    let X_L := endCrossing hDp hDm hC true e
    let X_R := endCrossing hDp hDm hC false e
    (∃ χL : ℝ, IsScheduleRegular X_L.label.scale X_L.label.schedule X_L.point X_L.E X_L.Y χL) ∧
    X_L.E = limInwardVec true e.1.1 (unsquashReal (e.1.2 : ℝ)) ∧
    (∃ χR : ℝ, IsScheduleRegular X_R.label.scale X_R.label.schedule X_R.point X_R.E X_R.Y χR) ∧
    X_R.E = limInwardVec false e.2.1 (unsquashReal (e.2.2 : ℝ)) ∧
    Nonempty (CanonicalStableCurve X_L.label.scale X_L.label.schedule X_L.point.1.val
      (radianTorusLift X_L.point.2) X_L.E X_L.Y X_L.label.multiplier) ∧
    Nonempty (CanonicalStableCurve X_R.label.scale X_R.label.schedule X_R.point.1.val
      (radianTorusLift X_R.point.2) X_R.E X_R.Y X_R.label.multiplier) := by
  intro X_L X_R
  obtain ⟨_, _, hgL, hχL, hdirL, _, hgR, hrevR, hχR, hdirR, _⟩ := he
  let S := limSys D_plus D_minus hC
  obtain ⟨_, sgnL, hvL⟩ := limInwardVec_align_eq hC true hgL (fun h => Bool.noConfusion h) hχL hdirL (unsquashReal (e.1.2 : ℝ))
  obtain ⟨_, sgnR, hvR⟩ := limInwardVec_align_eq hC false hgR (fun _ => hrevR) hχR hdirR (unsquashReal (e.2.2 : ℝ))
  have hmL := mkLimitingCrossing_regular hDp hDm hC true (E := limInwardVec true e.1.1 (unsquashReal (e.1.2 : ℝ)))
    hgL.1 hχL (mul_ne_zero (Real.exp_ne_zero _) (show (if sgnL = true then (1 : ℝ) else -1) ≠ 0 by cases sgnL <;> norm_num))
    (by simp only [limInwardState, ↓reduceIte] at hvL; exact hvL.trans (smul_smul _ _ _))
  have hχR_rev : 0 < S.chi (limitingRightRev (limX e.2.1 0)) := by
    rw [(limSys_rightRev_splitting hC hgR.1 hrevR).1]; exact hχR
  have hmR := mkLimitingCrossing_regular hDp hDm hC false (E := limInwardVec false e.2.1 (unsquashReal (e.2.2 : ℝ)))
    hrevR hχR_rev (mul_ne_zero (Real.exp_ne_zero _) (show (if sgnR = true then (1 : ℝ) else -1) ≠ 0 by cases sgnR <;> norm_num))
    (by simp only [limInwardState, Bool.false_eq_true, ↓reduceIte] at hvR; exact hvR.trans (smul_smul _ _ _))
  have hmkCurve : ∀ (X : LabeledCrossing (D_minus / D_plus)) (χ : ℝ),
      IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ →
      Nonempty (CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
        (radianTorusLift X.point.2) X.E X.Y X.label.multiplier) := fun X χ hreg => by
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![X.label.multiplier, 0; 0, 1]
    have hB_det : B.det = X.label.multiplier := by simp [B, Matrix.det_fin_two]
    have hB_ne : B.det ≠ 0 := hB_det ▸ X.label.multiplier_ne_zero
    obtain ⟨⟨C_cur, _⟩, _, _, _⟩ := (hRP.1 X.label.schedule X.label.scale B X.label.scale_pos hB_ne).1
      X.point (radianTorusLift X.point.2) X.E X.Y χ (radianLiftProj_radianTorusLift X.point.2) hreg
      (by rw [hB_det]; exact X.bracket_one)
    exact ⟨hB_det ▸ C_cur⟩
  exact ⟨⟨_, hmL.2.2⟩, hmL.1, ⟨_, hmR.2.2⟩, hmR.1, hmkCurve X_L _ hmL.2.2, hmkCurve X_R _ hmR.2.2⟩

end

end SmallParameterStandardMap.TwoPeak.R18
