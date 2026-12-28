module

public import SmallParameterStandardMap.Convergence.R27.Step0_FiniteDifferences

@[expose] public section

namespace SmallParameterStandardMap

open MeasureTheory Filter Topology Set Metric Polynomial ProbabilityTheory
open scoped ENNReal BigOperators Matrix NNReal

namespace R27

/-! ## 3. Explicit Borel canonical data, dyadic approximate tests, and variable-scale rigidity -/

/-- Pointwise `limUnder atTop` of measurable functions into any complete second-countable metric
space is Borel measurable. -/
theorem measurable_limUnder_complete {α E : Type*} [MeasurableSpace α]
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E] {f : ℕ → α → E}
    (hf : ∀ n : ℕ, Measurable (f n)) :
    Measurable (fun x => limUnder atTop (fun n => f n x)) := by
  let S : Set α := { x | CauchySeq (fun n => f n x) }
  have hS_eq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ n : ℕ, ⋂ (_ : N ≤ n),
      { x : α | dist (f m x) (f n x) < 1 / ((k + 1 : ℕ) : ℝ) } := by
    ext x
    change CauchySeq (fun n => f n x) ↔ _
    simp only [mem_iInter, mem_iUnion]
    rw [Metric.cauchySeq_iff]
    constructor
    · intro hc k
      exact hc (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
    · intro hc ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hk1 : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have hlt : 1 / ε < ((k + 1 : ℕ) : ℝ) := lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
        have hm := (div_lt_iff₀ hε).mp hlt
        linarith
      obtain ⟨N, hN⟩ := hc k
      exact ⟨N, fun m hm n hn => lt_trans (hN m hm n hn) hk1⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (continuous_dist.measurable.comp ((hf m).prodMk (hf n))) measurable_const
  classical
  let c_def : E := Classical.epsilon (fun _ : E => False)
  let g : ℕ → α → E := fun n => S.piecewise (f n) (fun _ => c_def)
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
    Measurable.piecewise hS_meas (hf n) measurable_const
  have hg_tend : ∀ x : α, Tendsto (fun n => g n x) atTop (𝓝 (limUnder atTop (fun n => f n x))) := by
    intro x
    by_cases hx : x ∈ S
    · have hgx : (fun n => g n x) = (fun n => f n x) :=
        funext fun n => Set.piecewise_eq_of_mem _ _ _ hx
      rw [hgx]
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hx
      rw [hL.limUnder_eq]
      exact hL
    · have hgx : (fun n => g n x) = (fun _ => c_def) :=
        funext fun n => Set.piecewise_eq_of_notMem _ _ _ hx
      rw [hgx]
      have hno : ∀ a : E, ¬ Tendsto (fun n => f n x) atTop (𝓝 a) :=
        fun a ha => hx ha.cauchySeq
      have hdef : limUnder atTop (fun n => f n x) = c_def := by
        unfold Filter.limUnder Filter.lim
        dsimp only [c_def]
        congr 1
        funext a
        exact propext ⟨fun ha => hno a ha, False.elim⟩
      rw [hdef]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr hg_tend)

/-- Kick sequence `K_j = A * d.entry (i₀ + j).natAbs` for `CanonicalCurve`. -/
def schedKickSeq (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (j : ℤ) : ℝ :=
  A * d.entry (i₀ + j).natAbs

/-- Maximum entry bound `max 1 |γ|` of a `SineSchedule`. -/
def schedMaxEntry : SineSchedule → ℝ
  | .constant => 1
  | .alternating γ => max 1 |γ|

lemma abs_entry_le_schedMaxEntry (d : SineSchedule) (n : ℕ) :
    |d.entry n| ≤ schedMaxEntry d := by
  cases d with
  | constant => simp [SineSchedule.entry, schedMaxEntry]
  | alternating γ =>
      dsimp [SineSchedule.entry, schedMaxEntry]
      split_ifs
      · rw [abs_one]; exact le_max_left _ _
      · exact le_max_right _ _

lemma sineOrbit_eq_scheduleLiftIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (n : ℕ) :
    SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit (schedKickSeq A d i₀) z₀ n =
      scheduleLiftIter A d i₀ n z₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit, scheduleLiftIter, ih]
      rfl

lemma sineDerivProd_eq_scheduleLiftDerivIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z₀ : ℝ × ℝ) (n : ℕ) :
    SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd (schedKickSeq A d i₀) z₀ n =
      scheduleLiftDerivIter A d i₀ n z₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd, scheduleLiftDerivIter,
        sineOrbit_eq_scheduleLiftIter, ih]
      rfl

lemma scheduleMap_iterate_lift (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (z₀ : ℝ × ℝ) (n : ℕ) :
    ((scheduleMap A d)^[n] (i₀, radianLiftProj z₀)) =
      (⟨(i₀.val + n) % d.period, Nat.mod_lt _ d.period_pos⟩,
        radianLiftProj (scheduleLiftIter A d i₀.val n z₀)) := by
  induction n with
  | zero =>
      apply Prod.ext
      · apply Fin.ext; simp [Nat.mod_eq_of_lt i₀.isLt]
      · rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hentry : d.entry ((i₀.val + n) % d.period) =
          d.entry ((i₀.val : ℤ) + (n : ℤ)).natAbs := by
        have hnat : ((i₀.val : ℤ) + (n : ℤ)).natAbs = i₀.val + n := by omega
        rw [hnat]
        cases d with
        | constant => rfl
        | alternating γ =>
            dsimp [SineSchedule.entry, SineSchedule.period]
            rw [Nat.mod_mod]
      apply Prod.ext
      · apply Fin.ext
        dsimp [scheduleMap]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      · apply Prod.ext
        · dsimp [scheduleMap, scheduleLiftIter, scheduleLift, radianLiftProj]
          set z_n := scheduleLiftIter A d i₀.val n z₀
          have hsin : sineRad (z_n.1 : RadianCircle) = Real.sin z_n.1 :=
            Real.sin_periodic.lift_coe _
          rw [hsin, hentry]
          have hcoe_add : ∀ x y : ℝ, ((x + y : ℝ) : RadianCircle) = (x : RadianCircle) + (y : RadianCircle) :=
            fun _ _ => rfl
          have hcoe_sub : ∀ x y : ℝ, ((x - y : ℝ) : RadianCircle) = (x : RadianCircle) - (y : RadianCircle) :=
            fun _ _ => rfl
          rw [← hcoe_add, ← hcoe_sub, ← hcoe_add]
          exact congrArg (fun u : ℝ => (u : RadianCircle)) (by ring)
        · rfl

lemma cocycleProdGen_eq_scheduleLiftDerivIter (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z₀ : ℝ × ℝ) (n : ℕ) :
    cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj z₀) n =
      scheduleLiftDerivIter A d i₀.val n z₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change scheduleDerivMat A d ((scheduleMap A d)^[n] (i₀, radianLiftProj z₀)) *
          cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj z₀) n = _
      rw [ih, scheduleMap_iterate_lift]
      congr 1
      have hentry : d.entry ((i₀.val + n) % d.period) =
          d.entry ((i₀.val : ℤ) + (n : ℤ)).natAbs := by
        have hnat : ((i₀.val : ℤ) + (n : ℤ)).natAbs = i₀.val + n := by omega
        rw [hnat]
        cases d with
        | constant => rfl
        | alternating γ =>
            dsimp [SineSchedule.entry, SineSchedule.period]
            rw [Nat.mod_mod]
      have hcos : cosRad ((scheduleLiftIter A d i₀.val n z₀).1 : RadianCircle) =
          Real.cos (scheduleLiftIter A d i₀.val n z₀).1 :=
        Real.cos_periodic.lift_coe _
      dsimp [scheduleDerivMat, scheduleLiftDerivIter, scheduleLiftDeriv, radianLiftProj]
      rw [hentry, hcos]

/-- Build `CanonicalCurve.RegularOrbitData` from `IsScheduleRegular`. -/
noncomputable def mkRegularOrbitData {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hbr : d₀ * det2 E Y = 1)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ) :
    SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData where
  K_seq := schedKickSeq A d i₀.val
  K_max := |A| * schedMaxEntry d
  K_max_nonneg := mul_nonneg (abs_nonneg A)
    (le_trans (abs_nonneg _) (abs_entry_le_schedMaxEntry d 0))
  K_bound := fun j => by
    dsimp [schedKickSeq]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_entry_le_schedMaxEntry d _) (abs_nonneg A)
  z₀ := z₀
  E := E
  Y := Y
  χ := χ
  χ_pos := hreg.1
  d₀ := d₀
  d₀_ne := hd₀
  bracket_one := hbr
  rate_E := by
    refine hreg.2.2.1.congr fun n => ?_
    rw [cocycleProdGen_eq_scheduleLiftDerivIter, ← sineDerivProd_eq_scheduleLiftDerivIter]
    rfl
  rate_Y := by
    refine hreg.2.2.2.1.congr fun n => ?_
    rw [cocycleProdGen_eq_scheduleLiftDerivIter, ← sineDerivProd_eq_scheduleLiftDerivIter]
    rfl

/-- Convert `CanonicalCurve.RegularOrbitData` into `CanonicalStableCurve`. -/
noncomputable def toCanonicalStableCurve {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hbr : d₀ * det2 E Y = 1)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ) :
    CanonicalStableCurve A d i₀.val z₀ E Y d₀ :=
  let D := mkRegularOrbitData hd₀ hbr hreg
  { Γ := D.Γ
    analytic := D.analytic_Γ
    base := D.Γ_zero_zero
    vel0 := D.deriv_Γ_zero
    transport := fun i t => by
      have ht := D.Γ_transport i t
      simpa [D, mkRegularOrbitData, SmallParameterStandardMap.Rigidity.CanonicalCurve.sineStepR,
        schedKickSeq, scheduleLift] using ht
    decay := fun t => by
      obtain ⟨c, hc, C_bd, hbd⟩ := D.Γ_decay t
      refine ⟨c, hc, C_bd, fun n => ?_⟩
      have h1 := hbd n
      rwa [show D.K_seq = schedKickSeq A d i₀.val from rfl,
        sineOrbit_eq_scheduleLiftIter] at h1
    normalization := fun t => by
      refine (D.Γ_normalization t).congr fun n => ?_
      change d₀ * det2 (matApp (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd
        (schedKickSeq A d i₀.val) z₀ n) E)
        (D.Γ n t - SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit
          (schedKickSeq A d i₀.val) z₀ n) = _
      rw [sineDerivProd_eq_scheduleLiftDerivIter, sineOrbit_eq_scheduleLiftIter] }

/-! ### Explicit Borel curve `borelGammaC` and sequential derivatives `borelIterDeriv` -/

noncomputable def borelTBack (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (l i : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let K_seq := schedKickSeq A d i₀
  SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd K_seq z₀ i *
    SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv
      (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd K_seq z₀ l)

noncomputable def borelPicard (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ) :
    ℕ → ℕ → ℂ → ℂ × ℂ
  | 0, _, _ => 0
  | k + 1, i, t =>
      let K_seq := schedKickSeq A d i₀
      t • SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2
          (SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppR
            (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd K_seq z₀ i) Y) -
        limUnder atTop (fun M : ℕ =>
          ∑ m ∈ Finset.range M,
            SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppC (borelTBack A d i₀ z₀ (i + m + 1) i)
              (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineNonlin K_seq z₀ (i + m)
                (borelPicard A d i₀ z₀ Y k (i + m) t)))

noncomputable def borelZLim (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ)
    (N : ℕ) (t : ℂ) : ℂ × ℂ :=
  limUnder atTop (fun K : ℕ => borelPicard A d i₀ z₀ Y K N t)

noncomputable def borelAnchorC (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ)
    (N : ℕ) (i : ℤ) (t : ℂ) : ℂ × ℂ :=
  let K_seq := schedKickSeq A d i₀
  SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.propagateFromC K_seq N i
    (SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2
      (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit K_seq z₀ N) +
      borelZLim A d i₀ z₀ Y N t)

noncomputable def borelGammaC (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ)
    (i : ℤ) (t : ℂ) : ℂ × ℂ :=
  limUnder atTop (fun N : ℕ => borelAnchorC A d i₀ z₀ Y N i t)

noncomputable def borelGamma (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ)
    (i : ℤ) (t : ℝ) : ℝ × ℝ :=
  SmallParameterStandardMap.Rigidity.CanonicalCurve.re2 (borelGammaC A d i₀ z₀ Y i (t : ℂ))

private lemma continuous_sineOrbit (d : SineSchedule) (i₀ : ℤ) (n : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) =>
      SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit (schedKickSeq p.1 d i₀) p.2 n) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
      dsimp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit,
        SmallParameterStandardMap.Rigidity.CanonicalCurve.sineStepR, schedKickSeq]
      refine Continuous.prodMk ?_ ih.fst
      exact ((continuous_const.mul ih.fst).add
        ((continuous_fst.mul continuous_const).mul (Real.continuous_sin.comp ih.fst))).sub ih.snd

private lemma continuous_sineDerivProd_entry (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (u v : Fin 2) :
    Continuous (fun p : ℝ × (ℝ × ℝ) =>
      SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd (schedKickSeq p.1 d i₀) p.2 n u v) := by
  induction n generalizing u v with
  | zero =>
      fin_cases u <;> fin_cases v <;> exact continuous_const
  | succ n ih =>
      simp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd, Matrix.mul_apply,
        Fin.sum_univ_two]
      have hM : ∀ a b : Fin 2, Continuous (fun p : ℝ × (ℝ × ℝ) =>
          SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivMat (schedKickSeq p.1 d i₀) n
            (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit (schedKickSeq p.1 d i₀) p.2 n) a b) := by
        intro a b
        have horb := continuous_sineOrbit d i₀ n
        fin_cases a <;> fin_cases b
        · dsimp [SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivMat, schedKickSeq]
          exact continuous_const.add
            ((continuous_fst.mul continuous_const).mul (Real.continuous_cos.comp horb.fst))
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
      exact ((hM u 0).mul (ih 0 v)).add ((hM u 1).mul (ih 1 v))

private lemma continuous_propagateFromC (d : SineSchedule) (i₀ : ℤ) (N : ℕ) (i : ℤ) :
    Continuous (fun p : ℝ × (ℂ × ℂ) =>
      SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.propagateFromC
        (schedKickSeq p.1 d i₀) N i p.2) := by
  by_cases h : (N : ℤ) ≤ i
  · simp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.propagateFromC, h, ↓reduceIte]
    generalize (i - (N : ℤ)).toNat = k
    induction k with
    | zero => exact continuous_snd
    | succ k ih =>
        dsimp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.forwardStepsC,
          SmallParameterStandardMap.Rigidity.CanonicalCurve.sineStepC, schedKickSeq]
        have hK : Continuous (fun p : ℝ × (ℂ × ℂ) =>
            ((p.1 * d.entry (i₀ + ((N : ℤ) + (k : ℤ))).natAbs : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)
        exact (((continuous_const.mul ih.fst).add
          (hK.mul (Complex.continuous_sin.comp ih.fst))).sub ih.snd).prodMk ih.fst
  · simp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.propagateFromC, h, ↓reduceIte]
    generalize ((N : ℤ) - i).toNat = k
    induction k with
    | zero => exact continuous_snd
    | succ k ih =>
        dsimp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.backwardStepsC,
          SmallParameterStandardMap.Rigidity.CanonicalCurve.sineStepInvC, schedKickSeq]
        have hK : Continuous (fun p : ℝ × (ℂ × ℂ) =>
            ((p.1 * d.entry (i₀ + ((N : ℤ) - ((k + 1 : ℕ) : ℤ))).natAbs : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)
        exact ih.snd.prodMk (((continuous_const.mul ih.snd).add
          (hK.mul (Complex.continuous_sin.comp ih.snd))).sub ih.fst)

theorem measurable_borelGammaC {α : Type*} [MeasurableSpace α]
    {fA : α → ℝ} {fz fY : α → ℝ × ℝ} {ft : α → ℂ}
    (hA : Measurable fA) (hz : Measurable fz) (hY : Measurable fY) (ht : Measurable ft)
    (d : SineSchedule) (i₀ i : ℤ) :
    Measurable (fun ω => borelGammaC (fA ω) d i₀ (fz ω) (fY ω) i (ft ω)) := by
  have hp_orb : ∀ n : ℕ, Measurable (fun ω =>
      SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit (schedKickSeq (fA ω) d i₀) (fz ω) n) :=
    fun n => (continuous_sineOrbit d i₀ n).measurable.comp (hA.prodMk hz)
  have hp_dp : ∀ (n : ℕ) (u v : Fin 2), Measurable (fun ω =>
      SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd (schedKickSeq (fA ω) d i₀) (fz ω) n u v) :=
    fun n u v => (continuous_sineDerivProd_entry d i₀ n u v).measurable.comp (hA.prodMk hz)
  have hp_tb : ∀ (l j : ℕ) (u v : Fin 2), Measurable (fun ω =>
      borelTBack (fA ω) d i₀ (fz ω) l j u v) := by
    intro l j u v
    have hinv : ∀ a b : Fin 2, Measurable (fun ω =>
        SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv
          (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd
            (schedKickSeq (fA ω) d i₀) (fz ω) l) a b) := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · exact hp_dp l 1 1
      · exact (hp_dp l 0 1).neg
      · exact (hp_dp l 1 0).neg
      · exact hp_dp l 0 0
    simp only [borelTBack, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hp_dp j u 0).mul (hinv 0 v)).add ((hp_dp j u 1).mul (hinv 1 v))
  have hpic : ∀ (k j : ℕ), Measurable (fun ω =>
      borelPicard (fA ω) d i₀ (fz ω) (fY ω) k j (ft ω)) := by
    intro k
    induction k with
    | zero => intro j; exact measurable_const
    | succ k ih =>
        intro j
        have hlin : Measurable (fun ω => (ft ω) • SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2
            (SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppR
              (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd
                (schedKickSeq (fA ω) d i₀) (fz ω) j) (fY ω))) := by
          have hyj : Measurable (fun ω =>
              SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppR
                (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd
                  (schedKickSeq (fA ω) d i₀) (fz ω) j) (fY ω)) := by
            dsimp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppR]
            exact ((((hp_dp j 0 0).mul hY.fst).add ((hp_dp j 0 1).mul hY.snd))).prodMk
              ((((hp_dp j 1 0).mul hY.fst).add ((hp_dp j 1 1).mul hY.snd)))
          have htoC : Measurable (fun ω =>
              SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2
                (SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppR
                  (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivProd
                    (schedKickSeq (fA ω) d i₀) (fz ω) j) (fY ω))) :=
            (Complex.continuous_ofReal.measurable.comp hyj.fst).prodMk
              (Complex.continuous_ofReal.measurable.comp hyj.snd)
          exact (ht.mul htoC.fst).prodMk (ht.mul htoC.snd)
        have hlim : Measurable (fun ω => limUnder atTop (fun M : ℕ =>
            ∑ m ∈ Finset.range M,
              SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppC
                (borelTBack (fA ω) d i₀ (fz ω) (j + m + 1) j)
                (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineNonlin (schedKickSeq (fA ω) d i₀)
                  (fz ω) (j + m) (borelPicard (fA ω) d i₀ (fz ω) (fY ω) k (j + m) (ft ω))))) := by
          refine measurable_limUnder_complete fun M => Finset.measurable_sum _ fun m _ => ?_
          have hpk := ih (j + m)
          have horb := hp_orb (j + m)
          have hrem : Measurable (fun ω =>
              SmallParameterStandardMap.Rigidity.CanonicalCurve.sinRem
                (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit
                  (schedKickSeq (fA ω) d i₀) (fz ω) (j + m)).1
                (borelPicard (fA ω) d i₀ (fz ω) (fY ω) k (j + m) (ft ω)).1) := by
            dsimp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.sinRem]
            have hqC := Complex.continuous_ofReal.measurable.comp horb.fst
            have hw1 := hpk.fst
            exact ((Complex.continuous_sin.measurable.comp (hqC.add hw1)).sub
              (Complex.continuous_sin.measurable.comp hqC)).sub
              ((Complex.continuous_cos.measurable.comp hqC).mul hw1)
          have hnl1 : Measurable (fun ω =>
              ((schedKickSeq (fA ω) d i₀ (j + m) : ℝ) : ℂ) *
                SmallParameterStandardMap.Rigidity.CanonicalCurve.sinRem
                  (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit
                    (schedKickSeq (fA ω) d i₀) (fz ω) (j + m)).1
                  (borelPicard (fA ω) d i₀ (fz ω) (fY ω) k (j + m) (ft ω)).1) :=
            (Complex.continuous_ofReal.measurable.comp (hA.mul measurable_const)).mul hrem
          dsimp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppC,
            SmallParameterStandardMap.Rigidity.CanonicalCurve.sineNonlin]
          refine (((Complex.continuous_ofReal.measurable.comp (hp_tb (j + m + 1) j 0 0)).mul hnl1).add
            ((Complex.continuous_ofReal.measurable.comp (hp_tb (j + m + 1) j 0 1)).mul measurable_const)).prodMk
            (((Complex.continuous_ofReal.measurable.comp (hp_tb (j + m + 1) j 1 0)).mul hnl1).add
              ((Complex.continuous_ofReal.measurable.comp (hp_tb (j + m + 1) j 1 1)).mul measurable_const))
        exact hlin.sub hlim
  have hZ : ∀ N : ℕ, Measurable (fun ω => borelZLim (fA ω) d i₀ (fz ω) (fY ω) N (ft ω)) :=
    fun N => measurable_limUnder_complete fun K => hpic K N
  have hanc : ∀ N : ℕ, Measurable (fun ω =>
      borelAnchorC (fA ω) d i₀ (fz ω) (fY ω) N i (ft ω)) := by
    intro N
    have hbase : Measurable (fun ω =>
        SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2
          (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit (schedKickSeq (fA ω) d i₀) (fz ω) N) +
        borelZLim (fA ω) d i₀ (fz ω) (fY ω) N (ft ω)) :=
      ((Complex.continuous_ofReal.measurable.comp (hp_orb N).fst).prodMk
        (Complex.continuous_ofReal.measurable.comp (hp_orb N).snd)).add (hZ N)
    exact (continuous_propagateFromC d i₀ N i).measurable.comp (hA.prodMk hbase)
  exact measurable_limUnder_complete hanc

theorem measurable_borelGamma {α : Type*} [MeasurableSpace α]
    {fA : α → ℝ} {fz fY : α → ℝ × ℝ} {ft : α → ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (hY : Measurable fY) (ht : Measurable ft)
    (d : SineSchedule) (i₀ i : ℤ) :
    Measurable (fun ω => borelGamma (fA ω) d i₀ (fz ω) (fY ω) i (ft ω)) := by
  have hC := measurable_borelGammaC hA hz hY (Complex.continuous_ofReal.measurable.comp ht) d i₀ i
  exact (Complex.continuous_re.measurable.comp hC.fst).prodMk
    (Complex.continuous_re.measurable.comp hC.snd)

/-- At any regular datum `(A, d, i₀, z₀, E, Y, χ, d₀)`, `borelGammaC` equals the entire complex
canonical curve `(mkRegularOrbitData hd₀ hbr hreg).Γ_C`, and `borelGamma` equals `C.Γ` for every
`C : CanonicalStableCurve A d i₀.val z₀ E Y d₀` (`hR23` uniqueness). -/
theorem borelGamma_eq_of_regular {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hR23 : RegularProfilesProp) (hA : 0 < A) (hd₀ : d₀ ≠ 0)
    (hbr : d₀ * det2 E Y = 1)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ) :
    let D := mkRegularOrbitData hd₀ hbr hreg
    (∀ (i : ℤ) (w : ℂ), borelGammaC A d i₀.val z₀ Y i w = D.Γ_C i w) ∧
    (∀ (C : CanonicalStableCurve A d i₀.val z₀ E Y d₀) (i : ℤ) (t : ℝ),
      borelGamma A d i₀.val z₀ Y i t = C.Γ i t) := by
  intro D
  have hpic_eq : ∀ {R : ℝ} (hR : 1 ≤ R) (k j : ℕ), D.cutoff R hR ≤ j → ∀ w ∈ ball (0 : ℂ) R,
      borelPicard A d i₀.val z₀ Y k j w = D.picard k j w := by
    intro R hR k
    induction k with
    | zero => intro j _ w _; rfl
    | succ k ih =>
        intro j hj w hw
        dsimp only [borelPicard, SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.picard]
        congr 1
        have hterm_eq : ∀ m : ℕ,
            SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppC (borelTBack A d i₀.val z₀ (j + m + 1) j)
              (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineNonlin (schedKickSeq A d i₀.val) z₀ (j + m)
                (borelPicard A d i₀.val z₀ Y k (j + m) w)) =
            SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppC (D.T_back (j + m + 1) j)
              (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineNonlin D.K_seq D.z₀ (j + m)
                (D.picard k (j + m) w)) := by
          intro m
          rw [ih (j + m) (le_trans hj (Nat.le_add_right j m)) w hw]
          rfl
        simp_rw [hterm_eq]
        let C_u := D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
          Real.exp (-(96 / 100) * D.χ * (j : ℝ)) * Real.exp (-D.mu * (j : ℝ))
        have hsum : Summable (fun m : ℕ =>
            SmallParameterStandardMap.Rigidity.CanonicalCurve.matAppC (D.T_back (j + m + 1) j)
              (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineNonlin D.K_seq D.z₀ (j + m)
                (D.picard k (j + m) w))) :=
          Summable.of_norm_bounded (D.summable_geomRatio.mul_left C_u) fun m =>
            D.norm_tail_term_le j m (((D.picard_properties hR k).1 (j + m)
              (le_trans hj (Nat.le_add_right j m)) w hw).trans
              (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖w‖)))
        exact hsum.hasSum.tendsto_sum_nat.limUnder_eq
  have hC_eq : ∀ (i : ℤ) (w : ℂ), borelGammaC A d i₀.val z₀ Y i w = D.Γ_C i w := by
    intro i w
    set m := ⌈‖w‖⌉₊
    have hR1 : (1 : ℝ) ≤ (m : ℝ) + 2 :=
      SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.one_le_nat_add_two m
    have hw_ball : w ∈ ball (0 : ℂ) ((m : ℝ) + 2) := by
      rw [mem_ball, dist_zero_right]; linarith [Nat.le_ceil ‖w‖]
    have hanc_ev : ∀ᶠ N : ℕ in atTop, borelAnchorC A d i₀.val z₀ Y N i w = D.Γ_C i w := by
      filter_upwards [eventually_ge_atTop (D.radAnchor m)] with N hN
      have hcutN : D.cutoff ((m : ℝ) + 2) hR1 ≤ N :=
        le_trans (D.cutoff_le_radAnchor m) hN
      have hZ_eq : borelZLim A d i₀.val z₀ Y N w = D.Z_lim N w := by
        unfold borelZLim
        have hp_congr : (fun K : ℕ => borelPicard A d i₀.val z₀ Y K N w) =
            (fun K : ℕ => D.picard K N w) :=
          funext fun K => hpic_eq hR1 K N hcutN w hw_ball
        rw [hp_congr]
        exact (D.tendsto_picard_Z_lim hR1 hcutN hw_ball).limUnder_eq
      dsimp only [borelAnchorC]
      rw [hZ_eq]
      change D.anchorCurve N i w = D.Γ_C i w
      rw [D.Γ_C_eq_anchorCurve m i hw_ball]
      exact D.anchorCurve_eq_of_ge hR1 (D.cutoff_le_radAnchor m) hN i hw_ball
    exact ((tendsto_const_nhds (x := D.Γ_C i w)).congr' (hanc_ev.mono fun _ h => h.symm)).limUnder_eq
  refine ⟨hC_eq, fun C i t => ?_⟩
  unfold borelGamma
  rw [hC_eq i (t : ℂ)]
  change D.Γ i t = C.Γ i t
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![d₀, 0; 0, 1]
  have hB₀_det : B₀.det = d₀ := by simp [B₀, Matrix.det_fin_two]
  have hB₀_ne : B₀.det ≠ 0 := by rw [hB₀_det]; exact hd₀
  have hbr_B₀ : B₀.det * det2 E Y = 1 := by rwa [hB₀_det]
  let C₀ := toCanonicalStableCurve hd₀ hbr hreg
  let C_D : CanonicalStableCurve A d i₀.val z₀ E Y B₀.det :=
    { Γ := C₀.Γ
      analytic := C₀.analytic
      base := C₀.base
      vel0 := C₀.vel0
      transport := C₀.transport
      decay := C₀.decay
      normalization := fun s => by rw [hB₀_det]; exact C₀.normalization s }
  let C' : CanonicalStableCurve A d i₀.val z₀ E Y B₀.det :=
    { Γ := C.Γ
      analytic := C.analytic
      base := C.base
      vel0 := C.vel0
      transport := C.transport
      decay := C.decay
      normalization := fun s => by rw [hB₀_det]; exact C.normalization s }
  exact ((hR23.1 d A B₀ hA hB₀_ne).1 (i₀, radianLiftProj z₀) z₀ E Y χ rfl hreg hbr_B₀).2.1
    C_D C' i t

/-! ### Sequential Borel derivatives `borelDerivVec`, `borelDerivReal`, `borelIterDeriv` -/

noncomputable def borelDerivVec (g : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  limUnder atTop (fun n : ℕ =>
    ((n + 1 : ℕ) : ℝ) • (g (t + (((n + 1 : ℕ) : ℝ))⁻¹) - g t))

noncomputable def borelDerivReal (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ =>
    ((n + 1 : ℕ) : ℝ) * (g (t + (((n + 1 : ℕ) : ℝ))⁻¹) - g t))

noncomputable def borelIterDeriv : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g, t => g t
  | k + 1, g, t => borelDerivReal (borelIterDeriv k g) t

lemma tendsto_inv_succ_nhdsNE_zero :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity)))
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)
  simpa only [one_div] using h0

lemma borelDerivVec_eq_of_hasDerivAt {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) :
    borelDerivVec g t = v := by
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hg).comp tendsto_inv_succ_nhdsNE_zero
  have hcongr : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) • (g (t + (((n + 1 : ℕ) : ℝ))⁻¹) - g t)) =
      ((fun h : ℝ => h⁻¹ • (g (t + h) - g t)) ∘ fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) := by
    funext n
    simp only [Function.comp_apply, inv_inv]
  unfold borelDerivVec
  rw [hcongr]
  exact hsl.limUnder_eq

lemma borelDerivReal_eq_of_hasDerivAt {g : ℝ → ℝ} {d : ℝ} {t : ℝ}
    (hg : HasDerivAt g d t) :
    borelDerivReal g t = d := by
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hg).comp tendsto_inv_succ_nhdsNE_zero
  have hcongr : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (g (t + (((n + 1 : ℕ) : ℝ))⁻¹) - g t)) =
      ((fun h : ℝ => h⁻¹ • (g (t + h) - g t)) ∘ fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) := by
    funext n
    simp only [Function.comp_apply, inv_inv, smul_eq_mul]
  unfold borelDerivReal
  rw [hcongr]
  exact hsl.limUnder_eq

lemma borelIterDeriv_eq_iteratedDeriv {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g univ) :
    ∀ (k : ℕ) (t : ℝ), borelIterDeriv k g t = iteratedDeriv k g t := by
  have hcd : ContDiff ℝ (⊤ : WithTop ℕ∞) g := hg.contDiff
  intro k
  induction k with
  | zero => intro t; simp [borelIterDeriv]
  | succ k ih =>
      intro t
      change borelDerivReal (borelIterDeriv k g) t = iteratedDeriv (k + 1) g t
      have hfun : borelIterDeriv k g = iteratedDeriv k g := funext ih
      rw [hfun, iteratedDeriv_succ]
      have hdiff : Differentiable ℝ (iteratedDeriv k g) :=
        hcd.differentiable_iteratedDeriv k (by simp)
      exact borelDerivReal_eq_of_hasDerivAt (hdiff t).hasDerivAt

lemma measurable_borelDerivVec {α : Type*} [MeasurableSpace α] {g : α → ℝ → ℝ × ℝ}
    (hg : Measurable (fun p : α × ℝ => g p.1 p.2)) :
    Measurable (fun p : α × ℝ => borelDerivVec (g p.1) p.2) := by
  refine measurable_limUnder_complete fun n => ?_
  have h1 : Measurable (fun p : α × ℝ => g p.1 (p.2 + (((n + 1 : ℕ) : ℝ))⁻¹)) :=
    hg.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  exact (measurable_const : Measurable fun _ : α × ℝ => ((n + 1 : ℕ) : ℝ)).smul (h1.sub hg)

lemma measurable_borelDerivReal {α : Type*} [MeasurableSpace α] {g : α → ℝ → ℝ}
    (hg : Measurable (fun p : α × ℝ => g p.1 p.2)) :
    Measurable (fun p : α × ℝ => borelDerivReal (g p.1) p.2) := by
  refine measurable_limUnder_complete fun n => ?_
  have h1 : Measurable (fun p : α × ℝ => g p.1 (p.2 + (((n + 1 : ℕ) : ℝ))⁻¹)) :=
    hg.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  exact measurable_const.mul (h1.sub hg)

lemma measurable_borelIterDeriv {α : Type*} [MeasurableSpace α] {g : α → ℝ → ℝ}
    (hg : Measurable (fun p : α × ℝ => g p.1 p.2)) (k : ℕ) :
    Measurable (fun p : α × ℝ => borelIterDeriv k (g p.1) p.2) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
      exact measurable_borelDerivReal (g := fun a t => borelIterDeriv k (g a) t) ih

/-! ### Explicit Borel shear series, profile, signed secant, `c_dag`, and `V_star` -/

noncomputable def borelGammaDeriv (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ)
    (i : ℤ) (t : ℝ) : ℝ × ℝ :=
  borelDerivVec (borelGamma A d i₀ z₀ Y i) t

noncomputable def borelGammaDeriv2 (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ) : ℝ × ℝ :=
  (borelIterDeriv 2 (fun s => (borelGamma A d i₀ z₀ Y 0 s).1) 0,
    borelIterDeriv 2 (fun s => (borelGamma A d i₀ z₀ Y 0 s).2) 0)

noncomputable def borelCompSeq (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (i₀ : ℤ) (z₀ Y : ℝ × ℝ) (i : ℤ) (t : ℝ) : ℝ × ℝ :=
  frameComp B (borelGammaDeriv A d i₀ z₀ Y i t)

noncomputable def borelShearStep (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (i₀ : ℤ) (z₀ Y : ℝ × ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  B.det * det2 (borelCompSeq B A d i₀ z₀ Y ((m : ℤ) + 1) t)
    (matApp (scheduleLiftDeriv A d (i₀ + (m : ℤ)) (borelGamma A d i₀ z₀ Y (m : ℤ) t))
      (borelCompSeq B A d i₀ z₀ Y (m : ℤ) t))

noncomputable def borelTay4 (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 5, (borelIterDeriv k u 0 / (Nat.factorial k : ℝ)) * t ^ k

noncomputable def borelShearSeries (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (i₀ : ℤ) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ :=
  limUnder atTop (fun M : ℕ =>
    ∑ m ∈ Finset.range M,
      (borelShearStep B A d i₀ z₀ Y m t - borelTay4 (borelShearStep B A d i₀ z₀ Y m) t))

noncomputable def borelCurveCoeffC (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ :=
  borelCoeffC B A d (i₀, radianLiftProj (borelGamma A d i₀.val z₀ Y 0 t))
    (borelGammaDeriv A d i₀.val z₀ Y 0 t)

noncomputable def borelCurveE (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  borelExpandingE B A d (i₀, radianLiftProj (borelGamma A d i₀.val z₀ Y 0 t))
    (borelGammaDeriv A d i₀.val z₀ Y 0 t)

noncomputable def borelProfile (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ :=
  borelCurveCoeffC B A d i₀ z₀ Y t + borelShearSeries B A d i₀.val z₀ Y t

noncomputable def borelSignedSecant (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z₀ e₀ V₀ : ℝ × ℝ) (a : ℝ) : ℝ :=
  limUnder atTop (fun M : ℕ =>
    ∑ k ∈ Finset.range M, scheduleSecantTerm A d i₀ z₀ e₀ V₀ a k)

/-- Explicit Borel formula for `V_star z` at any regular `(z, E_std, Y_std)` with
`det2 E_std Y_std = 1` via forward and backward telescoping determinants (`R24` item 1). -/
noncomputable def borelVStar (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (E_std Y_std : ℝ × ℝ) : ℝ × ℝ :=
  let c_E : ℝ := -limUnder atTop (fun N : ℕ =>
    ∑ j ∈ Finset.range N,
      let z_j := (scheduleMap A d)^[j] z
      let b_j : ℝ × ℝ := (A * d.entry z_j.1.val * sineRad z_j.2.1, 0)
      let Y_j1 := matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (j + 1)) Y_std
      det2 b_j Y_j1)
  let c_Y : ℝ := limUnder atTop (fun N : ℕ =>
    ∑ k ∈ Finset.range N,
      let z_bk1 := (scheduleInvMap A d)^[k + 1] z
      let b_bk1 : ℝ × ℝ := (A * d.entry z_bk1.1.val * sineRad z_bk1.2.1, 0)
      let E_bk := matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) E_std
      det2 E_bk b_bk1)
  c_E • E_std + c_Y • Y_std

theorem borelVStar_eq_of_regular {γ A : ℝ} {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) (hA : 0 < A)
    {V_star : (Fin d.period × RadianTorus) → ℝ × ℝ}
    (hV_rec : ∀ (z : Fin d.period × RadianTorus) (E Y : ℝ × ℝ) (χ : ℝ),
      IsScheduleRegular A d z E Y χ →
      V_star (scheduleMap A d z) =
        matApp (scheduleDerivMat A d z) (V_star z) + (A * d.entry z.1.val * sineRad z.2.1, 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
        norm2 (V_star ((scheduleMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
        norm2 (V_star ((scheduleInvMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ)))
    {z : Fin d.period × RadianTorus} {E_std Y_std : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d z E_std Y_std χ)
    (hdet : det2 E_std Y_std = 1) :
    borelVStar A d z E_std Y_std = V_star z := by
  have hχ_pos : 0 < χ := hreg.1
  obtain ⟨_, hsubexp⟩ := hV_rec z E_std Y_std χ hreg
  obtain ⟨C_v, hCv⟩ := hsubexp (χ / 3) (by linarith)
  let L₀ : RigidityLabel γ :=
    { schedule := d
      valid_schedule := hd
      scale := A
      scale_pos := hA
      multiplier := 1
      multiplier_ne_zero := one_ne_zero }
  have hdet_fwd : ∀ j : ℕ,
      det2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) E_std)
        (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) Y_std) = 1 := by
    intro j
    induction j with
    | zero => simpa [cocycleProdGen, matApp_one_eq] using hdet
    | succ j ih =>
        change det2
          (matApp (scheduleDerivMat A d ((scheduleMap A d)^[j] z) *
            cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) E_std)
          (matApp (scheduleDerivMat A d ((scheduleMap A d)^[j] z) *
            cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) Y_std) = 1
        rw [matApp_mul_eq, matApp_mul_eq]
        have hp : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ),
            det2 (matApp M u) (matApp M v) = M.det * det2 u v := fun M u v => by
          rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
        rw [hp, scheduleDerivMat_det, one_mul, ih]
  have hdet_bwd : ∀ k : ℕ,
      det2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) E_std)
        (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) Y_std) = 1 := by
    intro k
    induction k with
    | zero => simpa [cocycleProdGen, matApp_one_eq] using hdet
    | succ k ih =>
        change det2
          (matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[k] z) *
            cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) E_std)
          (matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[k] z) *
            cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) Y_std) = 1
        rw [matApp_mul_eq, matApp_mul_eq]
        have hp : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ),
            det2 (matApp M u) (matApp M v) = M.det * det2 u v := fun M u v => by
          rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
        rw [hp, scheduleInvDerivMat_det, one_mul, ih]
  have hreg_fwd : ∀ j : ℕ,
      IsScheduleRegular A d ((scheduleMap A d)^[j] z)
        (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) E_std)
        (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) Y_std) χ := by
    intro j
    induction j with
    | zero => simpa [cocycleProdGen, matApp_one_eq] using hreg
    | succ j ih =>
        let X_j : LabeledCrossing γ :=
          { label := L₀
            point := (scheduleMap A d)^[j] z
            E := matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) E_std
            Y := matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) Y_std
            bracket_one := by dsimp [L₀]; rw [one_mul]; exact hdet_fwd j }
        have hs := isScheduleRegular_stepFwd (X := X_j) ih
        change IsScheduleRegular A d (scheduleMap A d ((scheduleMap A d)^[j] z))
          (matApp (scheduleDerivMat A d ((scheduleMap A d)^[j] z)) X_j.E)
          (matApp (scheduleDerivMat A d ((scheduleMap A d)^[j] z)) X_j.Y) χ at hs
        rw [← Function.iterate_succ_apply' (scheduleMap A d) j z,
          ← matApp_mul_eq, ← matApp_mul_eq] at hs
        exact hs
  have hreg_bwd : ∀ k : ℕ,
      IsScheduleRegular A d ((scheduleInvMap A d)^[k] z)
        (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) E_std)
        (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) Y_std) χ := by
    intro k
    induction k with
    | zero => simpa [cocycleProdGen, matApp_one_eq] using hreg
    | succ k ih =>
        let X_k : LabeledCrossing γ :=
          { label := L₀
            point := (scheduleInvMap A d)^[k] z
            E := matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) E_std
            Y := matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) Y_std
            bracket_one := by dsimp [L₀]; rw [one_mul]; exact hdet_bwd k }
        have hs := isScheduleRegular_stepBwd (X := X_k) ih
        change IsScheduleRegular A d (scheduleInvMap A d ((scheduleInvMap A d)^[k] z))
          (matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[k] z)) X_k.E)
          (matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[k] z)) X_k.Y) χ at hs
        rw [← Function.iterate_succ_apply' (scheduleInvMap A d) k z,
          ← matApp_mul_eq, ← matApp_mul_eq] at hs
        exact hs
  -- Forward telescoping sum
  let Y_f : ℕ → ℝ × ℝ := fun j =>
    matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z j) Y_std
  let z_f : ℕ → Fin d.period × RadianTorus := fun j => (scheduleMap A d)^[j] z
  have hfwd_step : ∀ j : ℕ,
      det2 (A * d.entry (z_f j).1.val * sineRad (z_f j).2.1, 0) (Y_f (j + 1)) =
        det2 (V_star (z_f (j + 1))) (Y_f (j + 1)) - det2 (V_star (z_f j)) (Y_f j) := by
    intro j
    have hv := (hV_rec (z_f j) _ _ χ (hreg_fwd j)).1
    have hz1 : z_f (j + 1) = scheduleMap A d (z_f j) := Function.iterate_succ_apply' _ j z
    have hY1 : Y_f (j + 1) = matApp (scheduleDerivMat A d (z_f j)) (Y_f j) := by
      dsimp [Y_f, z_f]
      rw [← matApp_mul_eq]
      rfl
    rw [hz1, hv, hY1]
    set M_j := scheduleDerivMat A d (z_f j)
    set b_j : ℝ × ℝ := (A * d.entry (z_f j).1.val * sineRad (z_f j).2.1, 0)
    have hadd : det2 (matApp M_j (V_star (z_f j)) + b_j) (matApp M_j (Y_f j)) =
        det2 (matApp M_j (V_star (z_f j))) (matApp M_j (Y_f j)) +
          det2 b_j (matApp M_j (Y_f j)) := by
      simp [det2]; ring
    have hpush : det2 (matApp M_j (V_star (z_f j))) (matApp M_j (Y_f j)) =
        M_j.det * det2 (V_star (z_f j)) (Y_f j) := by
      rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
    rw [hadd, hpush, scheduleDerivMat_det, one_mul]
    ring
  have hfwd_decay : Tendsto (fun N : ℕ => det2 (V_star (z_f N)) (Y_f N)) atTop (𝓝 0) := by
    have hY_lt := hreg.2.2.2.1.eventually (gt_mem_nhds (by linarith : -(2 * χ / 3) > -χ))
    have hbd : ∀ᶠ N : ℕ in atTop,
        |det2 (V_star (z_f N)) (Y_f N)| ≤ (2 * max C_v 0) * Real.exp (-(χ / 3) * (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hY_lt] with N hN hYN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hYn_le : norm2 (Y_f N) ≤ Real.exp (-(2 * χ / 3) * (N : ℝ)) := by
        by_cases h0 : norm2 (Y_f N) = 0
        · rw [h0]; exact Real.exp_nonneg _
        · have hpos : 0 < norm2 (Y_f N) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          rw [← Real.exp_log hpos]
          exact Real.exp_le_exp.mpr ((div_lt_iff₀ hN_pos).mp hYN).le
      have hVn_le : norm2 (V_star (z_f N)) ≤ max C_v 0 * Real.exp ((χ / 3) * (N : ℝ)) :=
        ((hCv N).1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
      calc |det2 (V_star (z_f N)) (Y_f N)|
          ≤ 2 * norm2 (V_star (z_f N)) * norm2 (Y_f N) :=
            SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _
        _ ≤ 2 * (max C_v 0 * Real.exp ((χ / 3) * (N : ℝ))) *
              Real.exp (-(2 * χ / 3) * (N : ℝ)) := by
            have h1 := mul_le_mul hVn_le hYn_le (Real.sqrt_nonneg _)
              (mul_nonneg (le_max_right _ _) (Real.exp_nonneg _))
            nlinarith
        _ = (2 * max C_v 0) * (Real.exp ((χ / 3) * (N : ℝ)) *
              Real.exp (-(2 * χ / 3) * (N : ℝ))) := by ring
        _ = (2 * max C_v 0) * Real.exp (-(χ / 3) * (N : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hexp0 : Tendsto (fun N : ℕ => (2 * max C_v 0) * Real.exp (-(χ / 3) * (N : ℝ)))
        atTop (𝓝 0) := by
      simpa using (SmallParameterStandardMap.Rigidity.CanonicalCurve.tendsto_exp_neg_mul_nat
        (c := χ / 3) (by linarith)).const_mul (2 * max C_v 0)
    exact squeeze_zero_norm' hbd hexp0
  have hfwd_lim : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range N,
        det2 (A * d.entry (z_f j).1.val * sineRad (z_f j).2.1, 0) (Y_f (j + 1)))
      atTop (𝓝 (-det2 (V_star z) Y_std)) := by
    have hrew : ∀ N : ℕ,
        (∑ j ∈ Finset.range N,
          det2 (A * d.entry (z_f j).1.val * sineRad (z_f j).2.1, 0) (Y_f (j + 1))) =
        det2 (V_star (z_f N)) (Y_f N) - det2 (V_star z) Y_std := by
      intro N
      induction N with
      | zero =>
          dsimp [z_f, Y_f, cocycleProdGen]
          rw [matApp_one_eq, sub_self]
      | succ N ih =>
          rw [Finset.sum_range_succ, ih, hfwd_step N]
          ring
    simp_rw [hrew]
    simpa only [zero_sub] using hfwd_decay.sub_const (det2 (V_star z) Y_std)
  -- Backward telescoping sum
  let E_b : ℕ → ℝ × ℝ := fun k =>
    matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) E_std
  let z_b : ℕ → Fin d.period × RadianTorus := fun k => (scheduleInvMap A d)^[k] z
  have hbwd_step : ∀ k : ℕ,
      det2 (E_b k) (A * d.entry (z_b (k + 1)).1.val * sineRad (z_b (k + 1)).2.1, 0) =
        det2 (E_b k) (V_star (z_b k)) - det2 (E_b (k + 1)) (V_star (z_b (k + 1))) := by
    intro k
    have hv := (hV_rec (z_b (k + 1)) _ _ χ (hreg_bwd (k + 1))).1
    have hzk1 : z_b (k + 1) = scheduleInvMap A d (z_b k) :=
      Function.iterate_succ_apply' (scheduleInvMap A d) k z
    have hzk : scheduleMap A d (z_b (k + 1)) = z_b k := by
      rw [hzk1, scheduleMap_scheduleInvMap]
    rw [hzk] at hv
    have hEk : matApp (scheduleDerivMat A d (z_b (k + 1))) (E_b (k + 1)) = E_b k := by
      have hEb1 : E_b (k + 1) = matApp (scheduleInvDerivMat A d (z_b k)) (E_b k) := by
        dsimp [E_b, z_b]
        rw [← matApp_mul_eq]
        rfl
      rw [hEb1, hzk1]
      unfold scheduleInvDerivMat
      rw [← matApp_mul_eq]
      have hu : IsUnit (scheduleDerivMat A d (scheduleInvMap A d (z_b k))).det := by
        rw [scheduleDerivMat_det]; exact isUnit_one
      rw [Matrix.mul_nonsing_inv _ hu, matApp_one_eq]
    set M_bk := scheduleDerivMat A d (z_b (k + 1))
    set b_bk : ℝ × ℝ := (A * d.entry (z_b (k + 1)).1.val * sineRad (z_b (k + 1)).2.1, 0)
    have h1 : det2 (E_b k) (V_star (z_b k)) =
        det2 (matApp M_bk (E_b (k + 1))) (matApp M_bk (V_star (z_b (k + 1))) + b_bk) := by
      rw [hv, ← hEk]
    have hadd : det2 (matApp M_bk (E_b (k + 1))) (matApp M_bk (V_star (z_b (k + 1))) + b_bk) =
        det2 (matApp M_bk (E_b (k + 1))) (matApp M_bk (V_star (z_b (k + 1)))) +
          det2 (E_b k) b_bk := by
      conv_rhs => rw [← hEk]
      simp [det2]; ring
    have hpush : det2 (matApp M_bk (E_b (k + 1))) (matApp M_bk (V_star (z_b (k + 1)))) =
        M_bk.det * det2 (E_b (k + 1)) (V_star (z_b (k + 1))) := by
      rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
    rw [h1, hadd, hpush, scheduleDerivMat_det, one_mul]
    ring
  have hbwd_decay : Tendsto (fun N : ℕ => det2 (E_b N) (V_star (z_b N))) atTop (𝓝 0) := by
    have hE_lt := hreg.2.2.2.2.1.eventually (gt_mem_nhds (by linarith : -(2 * χ / 3) > -χ))
    have hbd : ∀ᶠ N : ℕ in atTop,
        |det2 (E_b N) (V_star (z_b N))| ≤ (2 * max C_v 0) * Real.exp (-(χ / 3) * (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hE_lt] with N hN hEN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hEn_le : norm2 (E_b N) ≤ Real.exp (-(2 * χ / 3) * (N : ℝ)) := by
        by_cases h0 : norm2 (E_b N) = 0
        · rw [h0]; exact Real.exp_nonneg _
        · have hpos : 0 < norm2 (E_b N) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          rw [← Real.exp_log hpos]
          exact Real.exp_le_exp.mpr ((div_lt_iff₀ hN_pos).mp hEN).le
      have hVn_le : norm2 (V_star (z_b N)) ≤ max C_v 0 * Real.exp ((χ / 3) * (N : ℝ)) :=
        ((hCv N).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
      calc |det2 (E_b N) (V_star (z_b N))|
          ≤ 2 * norm2 (E_b N) * norm2 (V_star (z_b N)) :=
            SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _
        _ ≤ 2 * Real.exp (-(2 * χ / 3) * (N : ℝ)) *
              (max C_v 0 * Real.exp ((χ / 3) * (N : ℝ))) := by
            have h1 := mul_le_mul hEn_le hVn_le (Real.sqrt_nonneg _) (Real.exp_nonneg _)
            nlinarith
        _ = (2 * max C_v 0) * (Real.exp (-(2 * χ / 3) * (N : ℝ)) *
              Real.exp ((χ / 3) * (N : ℝ))) := by ring
        _ = (2 * max C_v 0) * Real.exp (-(χ / 3) * (N : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hexp0 : Tendsto (fun N : ℕ => (2 * max C_v 0) * Real.exp (-(χ / 3) * (N : ℝ)))
        atTop (𝓝 0) := by
      simpa using (SmallParameterStandardMap.Rigidity.CanonicalCurve.tendsto_exp_neg_mul_nat
        (c := χ / 3) (by linarith)).const_mul (2 * max C_v 0)
    exact squeeze_zero_norm' hbd hexp0
  have hbwd_lim : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N,
        det2 (E_b k) (A * d.entry (z_b (k + 1)).1.val * sineRad (z_b (k + 1)).2.1, 0))
      atTop (𝓝 (det2 E_std (V_star z))) := by
    have hrew : ∀ N : ℕ,
        (∑ k ∈ Finset.range N,
          det2 (E_b k) (A * d.entry (z_b (k + 1)).1.val * sineRad (z_b (k + 1)).2.1, 0)) =
        det2 E_std (V_star z) - det2 (E_b N) (V_star (z_b N)) := by
      intro N
      induction N with
      | zero =>
          dsimp [E_b, z_b, cocycleProdGen]
          rw [matApp_one_eq, sub_self]
      | succ N ih =>
          rw [Finset.sum_range_succ, ih, hbwd_step N]
          ring
    simp_rw [hrew]
    simpa only [sub_zero] using tendsto_const_nhds.sub hbwd_decay
  unfold borelVStar
  change (-limUnder atTop (fun N : ℕ =>
      ∑ j ∈ Finset.range N,
        det2 (A * d.entry (z_f j).1.val * sineRad (z_f j).2.1, 0) (Y_f (j + 1)))) • E_std +
    (limUnder atTop (fun N : ℕ =>
      ∑ k ∈ Finset.range N,
        det2 (E_b k) (A * d.entry (z_b (k + 1)).1.val * sineRad (z_b (k + 1)).2.1, 0))) • Y_std =
    V_star z
  rw [hfwd_lim.limUnder_eq, neg_neg, hbwd_lim.limUnder_eq]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    unfold det2 at hdet ⊢
    linear_combination (V_star z).1 * hdet
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    unfold det2 at hdet ⊢
    linear_combination (V_star z).2 * hdet

/-! ### Dyadic relative-length Borel tests for `HasApproxContAt`, `HasApproxDerivAt`,
and `HasApproxLinearExpAt` (`R27` Proof L63) -/

/-- Dyadic radius `2^{-k}` (`k : ℕ`). -/
noncomputable def dyadRad (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹

lemma dyadRad_pos (k : ℕ) : 0 < dyadRad k := by
  unfold dyadRad; positivity

lemma tendsto_dyadRad : Tendsto dyadRad atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall dyadRad_pos)
  have h1 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine h1.congr fun k => ?_
  unfold dyadRad
  rw [one_div, inv_pow]

/-- Monotone relative-length equivalence: for any family of sets `E : ℝ → Set ℝ` with
`r₁ ≤ r₂ → E r₁ ⊆ E r₂` and `E r ⊆ Icc (x - r) (x + r)`, `(volume (E r)).toReal / (2 * r) → 0`
as `r ↓ 0` iff `(volume (E (dyadRad k))).toReal / (2 * dyadRad k) → 0` as `k → ∞`. -/
lemma tendsto_relLen_zero_iff_dyadic (x : ℝ) (E : ℝ → Set ℝ)
    (hmono : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → E r₁ ⊆ E r₂)
    (hsub : ∀ {r : ℝ}, 0 < r → E r ⊆ Icc (x - r) (x + r)) :
    Tendsto (fun r : ℝ => (volume (E r)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun k : ℕ => (volume (E (dyadRad k))).toReal / (2 * dyadRad k)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact h.comp tendsto_dyadRad
  · intro hdyad
    rw [Metric.tendsto_nhds] at hdyad ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hdyad (ε / 2) (half_pos hε))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (dyadRad_pos K))]
      with r (hr_pos : 0 < r) hr_lt
    rw [Real.dist_eq, sub_zero]
    have hnn : 0 ≤ (volume (E r)).toReal / (2 * r) :=
      div_nonneg ENNReal.toReal_nonneg (by linarith)
    rw [abs_of_nonneg hnn]
    -- Find largest `k ≥ K` with `r ≤ dyadRad k`, or use `k = ⌊-log₂ r⌋₊`!
    -- Since `(2 : ℝ) ^ k → ∞`, `{ k : ℕ | dyadRad k < r }` is nonempty (`r > 0`) and bounded below!
    have hex_gt : ∃ m : ℕ, dyadRad m < r := by
      have ht0 : Tendsto dyadRad atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin tendsto_dyadRad
      exact (ht0.eventually (gt_mem_nhds hr_pos)).exists
    let m₀ := Nat.find hex_gt
    have hm₀_lt : dyadRad m₀ < r := Nat.find_spec hex_gt
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      rw [hm0] at hm₀_lt
      have hK_le1 : dyadRad K ≤ dyadRad 0 := by
        unfold dyadRad
        exact inv_anti₀ zero_lt_one (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      linarith
    set k := m₀ - 1
    have hk_succ : k + 1 = m₀ := by omega
    have hr_le_k : r ≤ dyadRad k := by
      by_contra hnot
      have hlt : dyadRad k < r := not_le.mp hnot
      have hfind := Nat.find_min hex_gt (m := k) (by omega)
      exact hfind hlt
    have hk_ge_K : K ≤ k := by
      by_contra hlt_K
      have hle_m : k + 1 ≤ K := by omega
      have hanti : dyadRad K ≤ dyadRad (k + 1) := by
        unfold dyadRad
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle_m)
      rw [hk_succ] at hanti
      linarith
    have hfin_k : volume (E (dyadRad k)) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono (hsub (dyadRad_pos k)))
    have hvol_le : (volume (E r)).toReal ≤ (volume (E (dyadRad k))).toReal :=
      ENNReal.toReal_mono hfin_k (measure_mono (hmono hr_pos hr_le_k))
    have h2r_gt : dyadRad k < 2 * r := by
      have hrel : dyadRad m₀ = dyadRad k / 2 := by
        rw [← hk_succ]; unfold dyadRad; rw [pow_succ]; field_simp
      linarith
    have hdiv_le : (volume (E r)).toReal / (2 * r) ≤
        2 * ((volume (E (dyadRad k))).toReal / (2 * dyadRad k)) := by
      calc (volume (E r)).toReal / (2 * r)
          ≤ (volume (E (dyadRad k))).toReal / (2 * r) :=
            div_le_div_of_nonneg_right hvol_le (by linarith)
        _ ≤ (volume (E (dyadRad k))).toReal / (dyadRad k) :=
            div_le_div_of_nonneg_left ENNReal.toReal_nonneg (dyadRad_pos k) h2r_gt.le
        _ = 2 * ((volume (E (dyadRad k))).toReal / (2 * dyadRad k)) := by
            have hne : dyadRad k ≠ 0 := (dyadRad_pos k).ne'
            field_simp
    have hk_bd := hK k hk_ge_K
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg ENNReal.toReal_nonneg (by linarith [dyadRad_pos k]))] at hk_bd
    linarith

lemma hasApproxContAt_iff_dyadic (f : ℝ → ℝ) (x : ℝ) :
    HasApproxContAt f x ↔
      ∀ m : ℕ, Tendsto (fun k : ℕ =>
        (volume { t ∈ Icc (x - dyadRad k) (x + dyadRad k) |
          (((m + 1 : ℕ) : ℝ))⁻¹ < |f t - f x| }).toReal / (2 * dyadRad k)) atTop (𝓝 0) := by
  constructor
  · intro h m
    exact (h (((m + 1 : ℕ) : ℝ))⁻¹ (by positivity)).comp tendsto_dyadRad
  · intro hdyad ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_lt : (((m + 1 : ℕ) : ℝ))⁻¹ < ε := by
      rw [← one_div]
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 / ε < ((m + 1 : ℕ) : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
      linarith [(div_lt_iff₀ hε).mp h1]
    have hm_full : Tendsto (fun r : ℝ =>
        (volume { t ∈ Icc (x - r) (x + r) |
          (((m + 1 : ℕ) : ℝ))⁻¹ < |f t - f x| }).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_relLen_zero_iff_dyadic x
        (fun r => { t ∈ Icc (x - r) (x + r) | (((m + 1 : ℕ) : ℝ))⁻¹ < |f t - f x| })
        (fun _ hle t ht => ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩)
        (fun _ _ ht => ht.1)).mpr (hdyad m)
    have hnn_c : ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 ≤ (volume { t ∈ Icc (x - r) (x + r) | ε < |f t - f x| }).toReal / (2 * r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_nonneg ENNReal.toReal_nonneg (by linarith)
    refine squeeze_zero' hnn_c ?_ hm_full
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ ht => ht.1))
      (measure_mono fun t ht => ⟨ht.1, lt_trans hm_lt ht.2⟩)

/-- Explicit Borel recovery of an approximate limit `L` of `u` at `t` via `Real.tan` of the
dyadic `Real.arctan` averages. -/
noncomputable def borelDensityLim (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.tan (limUnder atTop (fun k : ℕ =>
    (2 * dyadRad k)⁻¹ *
      ∫ s, Set.indicator (Icc (t - dyadRad k) (t + dyadRad k))
        (fun s => Real.arctan (u s)) s ∂(volume : Measure ℝ)))

theorem borelDensityLim_eq {u : ℝ → ℝ} {t L : ℝ} (hu_meas : Measurable u)
    (hlim : ∀ m : ℕ, Tendsto (fun k : ℕ =>
      (volume { s ∈ Icc (t - dyadRad k) (t + dyadRad k) |
        (((m + 1 : ℕ) : ℝ))⁻¹ < |u s - L| }).toReal / (2 * dyadRad k)) atTop (𝓝 0)) :
    borelDensityLim u t = L := by
  suffices htend : Tendsto (fun k : ℕ =>
      (2 * dyadRad k)⁻¹ *
        ∫ s, Set.indicator (Icc (t - dyadRad k) (t + dyadRad k))
          (fun s => Real.arctan (u s)) s ∂(volume : Measure ℝ))
      atTop (𝓝 (Real.arctan L)) by
    unfold borelDensityLim
    rw [htend.limUnder_eq, Real.tan_arctan]
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont := Metric.continuousAt_iff.mp (Real.continuous_arctan.continuousAt (x := L))
    (η / 2) (half_pos hη)
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_lt : (((m + 1 : ℕ) : ℝ))⁻¹ < δ := by
    rw [← one_div]
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 / δ < ((m + 1 : ℕ) : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hpi_pos : 0 < (η / 2) / Real.pi := div_pos (half_pos hη) Real.pi_pos
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hlim m)) ((η / 2) / Real.pi) hpi_pos
  refine ⟨K, fun k hk => ?_⟩
  set r_k := dyadRad k
  have hr_pos : 0 < r_k := dyadRad_pos k
  set I_k := Icc (t - r_k) (t + r_k)
  set B_k := { s ∈ I_k | (((m + 1 : ℕ) : ℝ))⁻¹ < |u s - L| }
  have hB_meas : MeasurableSet B_k :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const (hu_meas.sub measurable_const).abs)
  have hint_ind : ∫ s, Set.indicator I_k (fun s => Real.arctan (u s)) s ∂(volume : Measure ℝ) =
      ∫ s in I_k, Real.arctan (u s) ∂(volume : Measure ℝ) :=
    integral_indicator measurableSet_Icc
  have hconst_L : Real.arctan L =
      (2 * r_k)⁻¹ * ∫ _s in I_k, Real.arctan L ∂(volume : Measure ℝ) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
    have hlen : t + r_k - (t - r_k) = 2 * r_k := by ring
    rw [hlen, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [Real.dist_eq, hint_ind]
  conv_lhs => rw [hconst_L]
  have hint1 : IntegrableOn (fun s => Real.arctan (u s)) I_k volume := by
    refine MeasureTheory.Integrable.mono'
      (integrableOn_const (C := Real.pi / 2) (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne)
      (Real.continuous_arctan.measurable.comp hu_meas).aestronglyMeasurable ?_
    exact Eventually.of_forall fun s =>
      (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
  have hint2 : IntegrableOn (fun _ => Real.arctan L) I_k volume :=
    integrableOn_const (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
  rw [← mul_sub, ← integral_sub hint1 hint2, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
  -- Bound `|Real.arctan (u s) - Real.arctan L| ≤ η / 2 + Real.pi * B_k.indicator 1 s` on `I_k`!
  have hpt : ∀ s ∈ I_k, |Real.arctan (u s) - Real.arctan L| ≤
      η / 2 + Real.pi * Set.indicator B_k (fun _ => (1 : ℝ)) s := by
    intro s hs
    by_cases hsB : s ∈ B_k
    · rw [Set.indicator_of_mem hsB]
      have h1 := Real.neg_pi_div_two_lt_arctan (u s)
      have h2 := Real.arctan_lt_pi_div_two (u s)
      have h3 := Real.neg_pi_div_two_lt_arctan L
      have h4 := Real.arctan_lt_pi_div_two L
      rw [abs_le]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hsB, mul_zero, add_zero]
      have hle_m : |u s - L| ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := not_lt.mp fun hgt => hsB ⟨hs, hgt⟩
      have hlt_δ : dist (u s) L < δ := by
        rw [Real.dist_eq]; exact lt_of_le_of_lt hle_m hm_lt
      have hd_arc := hδ hlt_δ
      rw [Real.dist_eq] at hd_arc
      exact hd_arc.le
  have hB_ind_int : IntegrableOn (fun s => Real.pi * Set.indicator B_k (fun _ => (1 : ℝ)) s)
      I_k volume := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I_k volume :=
      integrableOn_const (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
    exact (h1.indicator hB_meas).const_mul Real.pi
  have hint_maj : IntegrableOn (fun s => η / 2 + Real.pi * Set.indicator B_k (fun _ => (1 : ℝ)) s)
      I_k volume :=
    (integrableOn_const (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne).add hB_ind_int
  have hint_le : |∫ s in I_k, (Real.arctan (u s) - Real.arctan L)| ≤
      (η / 2) * (2 * r_k) + Real.pi * (volume B_k).toReal := by
    calc |∫ s in I_k, (Real.arctan (u s) - Real.arctan L)|
        ≤ ∫ s in I_k, |Real.arctan (u s) - Real.arctan L| := abs_integral_le_integral_abs
      _ ≤ ∫ s in I_k, (η / 2 + Real.pi * Set.indicator B_k (fun _ => (1 : ℝ)) s) :=
          setIntegral_mono_on (hint1.sub hint2).abs hint_maj measurableSet_Icc hpt
      _ = (∫ _s in I_k, (η / 2)) +
            ∫ s in I_k, Real.pi * Set.indicator B_k (fun _ => (1 : ℝ)) s :=
          integral_add (integrableOn_const (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne)
            hB_ind_int
      _ = (η / 2) * (2 * r_k) + Real.pi * (volume B_k).toReal := by
          congr 1
          · rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
            have hlen : t + r_k - (t - r_k) = 2 * r_k := by ring
            rw [hlen, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
          · rw [integral_const_mul]
            congr 1
            have hsub_B : B_k ⊆ I_k := fun _ h => h.1
            rw [setIntegral_indicator hB_meas, inter_eq_self_of_subset_right hsub_B,
              setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
  have hk_bd := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg ENNReal.toReal_nonneg (by linarith))] at hk_bd
  have hpi_lt : Real.pi * ((volume B_k).toReal / (2 * r_k)) < η / 2 := by
    have hm_pi := mul_lt_mul_of_pos_left hk_bd Real.pi_pos
    rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at hm_pi
  calc (2 * r_k)⁻¹ * |∫ s in I_k, (Real.arctan (u s) - Real.arctan L)|
      ≤ (2 * r_k)⁻¹ * ((η / 2) * (2 * r_k) + Real.pi * (volume B_k).toReal) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by linarith))
    _ = η / 2 + Real.pi * ((volume B_k).toReal / (2 * r_k)) := by
        have hne : 2 * r_k ≠ 0 := by positivity
        field_simp
    _ < η := by linarith

lemma measurable_borelDensityLim {α : Type*} [MeasurableSpace α] {u : α → ℝ → ℝ}
    (hu : Measurable (fun p : α × ℝ => u p.1 p.2)) :
    Measurable (fun p : α × ℝ => borelDensityLim (u p.1) p.2) := by
  have htan_meas : Measurable Real.tan := by
    have hrew : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [hrew]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine htan_meas.comp (measurable_limUnder_complete fun k => ?_)
  refine measurable_const.mul ?_
  let F_k : (α × ℝ) × ℝ → ℝ := fun q =>
    if q.1.2 - dyadRad k ≤ q.2 ∧ q.2 ≤ q.1.2 + dyadRad k then
      Real.arctan (u q.1.1 q.2)
    else 0
  have hFk_meas : Measurable F_k := by
    have hS : MeasurableSet { q : (α × ℝ) × ℝ |
        q.1.2 - dyadRad k ≤ q.2 ∧ q.2 ≤ q.1.2 + dyadRad k } :=
      (measurableSet_le (measurable_fst.snd.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.snd.add measurable_const))
    exact Measurable.ite hS
      (Real.continuous_arctan.measurable.comp (hu.comp (measurable_fst.fst.prodMk measurable_snd)))
      measurable_const
  have hrew : (fun p : α × ℝ =>
      ∫ s, Set.indicator (Icc (p.2 - dyadRad k) (p.2 + dyadRad k))
        (fun s => Real.arctan (u p.1 s)) s ∂(volume : Measure ℝ)) =
      (fun p : α × ℝ => ∫ s, F_k (p, s) ∂(volume : Measure ℝ)) := by
    funext p
    congr 1
    funext s
    dsimp [F_k]
    by_cases hs : s ∈ Icc (p.2 - dyadRad k) (p.2 + dyadRad k)
    · rw [Set.indicator_of_mem hs]
      change _ = if p.2 - dyadRad k ≤ s ∧ s ≤ p.2 + dyadRad k then _ else 0
      simp only [mem_Icc.mp hs, and_self, ↓reduceIte]
    · rw [Set.indicator_of_notMem hs]
      change _ = if p.2 - dyadRad k ≤ s ∧ s ≤ p.2 + dyadRad k then _ else 0
      have hnot : ¬ (p.2 - dyadRad k ≤ s ∧ s ≤ p.2 + dyadRad k) := fun h => hs h
      simp only [hnot, ↓reduceIte]
  rw [hrew]
  exact (hFk_meas.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

/-- Explicit Borel approximate derivative candidate of `f` at `t`. -/
noncomputable def borelApproxDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  borelDensityLim (fun s => (f s - f t) / (s - t)) t

lemma hasApproxDerivAt_iff_dyadic (f : ℝ → ℝ) (d x : ℝ) :
    HasApproxDerivAt f d x ↔
      ∀ m : ℕ, Tendsto (fun k : ℕ =>
        (volume { t ∈ Icc (x - dyadRad k) (x + dyadRad k) |
          (((m + 1 : ℕ) : ℝ))⁻¹ * |t - x| < |f t - f x - d * (t - x)| }).toReal /
          (2 * dyadRad k)) atTop (𝓝 0) := by
  constructor
  · intro h m
    exact (h (((m + 1 : ℕ) : ℝ))⁻¹ (by positivity)).comp tendsto_dyadRad
  · intro hdyad ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_lt : (((m + 1 : ℕ) : ℝ))⁻¹ < ε := by
      rw [← one_div]
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 / ε < ((m + 1 : ℕ) : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
      linarith [(div_lt_iff₀ hε).mp h1]
    have hm_full : Tendsto (fun r : ℝ =>
        (volume { t ∈ Icc (x - r) (x + r) |
          (((m + 1 : ℕ) : ℝ))⁻¹ * |t - x| < |f t - f x - d * (t - x)| }).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) :=
      (tendsto_relLen_zero_iff_dyadic x
        (fun r => { t ∈ Icc (x - r) (x + r) |
          (((m + 1 : ℕ) : ℝ))⁻¹ * |t - x| < |f t - f x - d * (t - x)| })
        (fun _ hle t ht => ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩)
        (fun _ _ ht => ht.1)).mpr (hdyad m)
    have hnn_d : ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 ≤ (volume { t ∈ Icc (x - r) (x + r) |
          ε * |t - x| < |f t - f x - d * (t - x)| }).toReal / (2 * r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_nonneg ENNReal.toReal_nonneg (by linarith)
    refine squeeze_zero' hnn_d ?_ hm_full
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ ht => ht.1))
      (measure_mono fun t ht => ⟨ht.1, ?_⟩)
    by_cases h0 : |t - x| = 0
    · have hb := ht.2
      rwa [h0, mul_zero] at hb ⊢
    · exact lt_trans (mul_lt_mul_of_pos_right hm_lt (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))) ht.2

theorem exists_hasApproxDerivAt_iff_borel {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    (∃ d : ℝ, HasApproxDerivAt f d x) ↔ HasApproxDerivAt f (borelApproxDeriv f x) x := by
  constructor
  · rintro ⟨d, hd⟩
    have hd_eq : borelApproxDeriv f x = d := by
      apply borelDensityLim_eq ((hf.sub measurable_const).div (measurable_id.sub measurable_const))
      intro m
      have hm := (hasApproxDerivAt_iff_dyadic f d x).mp hd m
      refine squeeze_zero (fun k => div_nonneg ENNReal.toReal_nonneg
        (by linarith [dyadRad_pos k])) (fun k => ?_) hm
      refine div_le_div_of_nonneg_right ?_ (by linarith [dyadRad_pos k])
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono fun _ ht => ht.1)) ?_
      have hsub : { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
          (((m + 1 : ℕ) : ℝ))⁻¹ < |(f s - f x) / (s - x) - d| } ⊆
          {x} ∪ { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
            (((m + 1 : ℕ) : ℝ))⁻¹ * |s - x| < |f s - f x - d * (s - x)| } := by
        intro s hs
        by_cases hsx : s = x
        · exact Or.inl hsx
        · refine Or.inr ⟨hs.1, ?_⟩
          have hne : s - x ≠ 0 := sub_ne_zero.mpr hsx
          have hpos : 0 < |s - x| := abs_pos.mpr hne
          have hmul := mul_lt_mul_of_pos_right hs.2 hpos
          have hrew : |(f s - f x) / (s - x) - d| * |s - x| = |f s - f x - d * (s - x)| := by
            rw [← abs_mul]
            congr 1
            field_simp
          rwa [hrew] at hmul
      calc volume { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
              (((m + 1 : ℕ) : ℝ))⁻¹ < |(f s - f x) / (s - x) - d| }
          ≤ volume ({x} : Set ℝ) + volume { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
              (((m + 1 : ℕ) : ℝ))⁻¹ * |s - x| < |f s - f x - d * (s - x)| } :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = volume { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
              (((m + 1 : ℕ) : ℝ))⁻¹ * |s - x| < |f s - f x - d * (s - x)| } := by
            rw [Real.volume_singleton, zero_add]
    rwa [hd_eq]
  · intro h
    exact ⟨borelApproxDeriv f x, h⟩

/-- Explicit Borel intercept `c₀` and slope `c₁` of an approximate first-order expansion of `g` at `x`. -/
noncomputable def borelLinC0 (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  borelDensityLim g x

noncomputable def borelLinC1 (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  borelDensityLim (fun s => (g s - borelLinC0 g x) / (s - x)) x

theorem hasApproxLinearExpAt_iff_dyadic {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) :
    HasApproxLinearExpAt g x ↔
      ∀ m : ℕ, Tendsto (fun k : ℕ =>
        (volume { t ∈ Icc (x - dyadRad k) (x + dyadRad k) |
          (((m + 1 : ℕ) : ℝ))⁻¹ * |t - x| <
            |g t - borelLinC0 g x - borelLinC1 g x * (t - x)| }).toReal /
          (2 * dyadRad k)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨c₀, c₁, hexp⟩
    have hc0_eq : borelLinC0 g x = c₀ := by
      apply borelDensityLim_eq hg
      intro m
      have h1 := (hexp 1 zero_lt_one).comp tendsto_dyadRad
      have hrad0 : Tendsto dyadRad atTop (𝓝 0) :=
        tendsto_nhds_of_tendsto_nhdsWithin tendsto_dyadRad
      have hsmall : ∀ᶠ k : ℕ in atTop, (|c₁| + 1) * dyadRad k ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by
        have ht : Tendsto (fun k => (|c₁| + 1) * dyadRad k) atTop (𝓝 0) := by
          simpa using hrad0.const_mul (|c₁| + 1)
        exact (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (((m + 1 : ℕ) : ℝ))⁻¹))).mono
          fun _ h => h.le
      refine squeeze_zero' (Eventually.of_forall fun k =>
        div_nonneg ENNReal.toReal_nonneg (by linarith [dyadRad_pos k])) ?_ h1
      filter_upwards [hsmall] with k hk
      refine div_le_div_of_nonneg_right ?_ (by linarith [dyadRad_pos k])
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono fun _ ht => ht.1))
        (measure_mono fun s hs => ⟨hs.1, ?_⟩)
      by_contra hle1
      have h1_le : |g s - c₀ - c₁ * (s - x)| ≤ 1 * |s - x| := not_lt.mp hle1
      have hsx : |s - x| ≤ dyadRad k := by
        rw [abs_le]; constructor <;> linarith [hs.1.1, hs.1.2]
      have htri : |g s - c₀| ≤ (|c₁| + 1) * dyadRad k := by
        calc |g s - c₀| = |(g s - c₀ - c₁ * (s - x)) + c₁ * (s - x)| := by ring_nf
          _ ≤ |g s - c₀ - c₁ * (s - x)| + |c₁ * (s - x)| := abs_add_le _ _
          _ ≤ 1 * |s - x| + |c₁| * |s - x| := by
              rw [abs_mul]; linarith
          _ = (|c₁| + 1) * |s - x| := by ring
          _ ≤ (|c₁| + 1) * dyadRad k := mul_le_mul_of_nonneg_left hsx (by positivity)
      exact not_lt_of_ge (htri.trans hk) hs.2
    have hc1_eq : borelLinC1 g x = c₁ := by
      unfold borelLinC1
      rw [hc0_eq]
      apply borelDensityLim_eq ((hg.sub measurable_const).div (measurable_id.sub measurable_const))
      intro m
      have hm := (hexp (((m + 1 : ℕ) : ℝ))⁻¹ (by positivity)).comp tendsto_dyadRad
      refine squeeze_zero (fun k => div_nonneg ENNReal.toReal_nonneg (by linarith [dyadRad_pos k]))
        (fun k => ?_) hm
      refine div_le_div_of_nonneg_right ?_ (by linarith [dyadRad_pos k])
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono fun _ ht => ht.1)) ?_
      have hsub : { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
          (((m + 1 : ℕ) : ℝ))⁻¹ < |(g s - c₀) / (s - x) - c₁| } ⊆
          {x} ∪ { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
            (((m + 1 : ℕ) : ℝ))⁻¹ * |s - x| < |g s - c₀ - c₁ * (s - x)| } := by
        intro s hs
        by_cases hsx : s = x
        · exact Or.inl hsx
        · refine Or.inr ⟨hs.1, ?_⟩
          have hne : s - x ≠ 0 := sub_ne_zero.mpr hsx
          have hmul := mul_lt_mul_of_pos_right hs.2 (abs_pos.mpr hne)
          have hrew : |(g s - c₀) / (s - x) - c₁| * |s - x| = |g s - c₀ - c₁ * (s - x)| := by
            rw [← abs_mul]; congr 1; field_simp
          rwa [hrew] at hmul
      calc volume { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
              (((m + 1 : ℕ) : ℝ))⁻¹ < |(g s - c₀) / (s - x) - c₁| }
          ≤ volume ({x} : Set ℝ) + volume { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
              (((m + 1 : ℕ) : ℝ))⁻¹ * |s - x| < |g s - c₀ - c₁ * (s - x)| } :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = volume { s ∈ Icc (x - dyadRad k) (x + dyadRad k) |
              (((m + 1 : ℕ) : ℝ))⁻¹ * |s - x| < |g s - c₀ - c₁ * (s - x)| } := by
            rw [Real.volume_singleton, zero_add]
    rw [hc0_eq, hc1_eq]
    intro m
    exact (hexp (((m + 1 : ℕ) : ℝ))⁻¹ (by positivity)).comp tendsto_dyadRad
  · intro hdyad
    refine ⟨borelLinC0 g x, borelLinC1 g x, fun ε hε => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_lt : (((m + 1 : ℕ) : ℝ))⁻¹ < ε := by
      rw [← one_div]
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 / ε < ((m + 1 : ℕ) : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
      linarith [(div_lt_iff₀ hε).mp h1]
    have hm_full : Tendsto (fun r : ℝ =>
        (volume { t ∈ Icc (x - r) (x + r) |
          (((m + 1 : ℕ) : ℝ))⁻¹ * |t - x| <
            |g t - borelLinC0 g x - borelLinC1 g x * (t - x)| }).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) :=
      (tendsto_relLen_zero_iff_dyadic x
        (fun r => { t ∈ Icc (x - r) (x + r) |
          (((m + 1 : ℕ) : ℝ))⁻¹ * |t - x| <
            |g t - borelLinC0 g x - borelLinC1 g x * (t - x)| })
        (fun _ hle t ht => ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩)
        (fun _ _ ht => ht.1)).mpr (hdyad m)
    have hnn_l : ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 ≤ (volume { t ∈ Icc (x - r) (x + r) |
          ε * |t - x| < |g t - borelLinC0 g x - borelLinC1 g x * (t - x)| }).toReal /
          (2 * r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_nonneg ENNReal.toReal_nonneg (by linarith)
    refine squeeze_zero' hnn_l ?_ hm_full
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ ht => ht.1))
      (measure_mono fun t ht => ⟨ht.1, ?_⟩)
    by_cases h0 : |t - x| = 0
    · have hb := ht.2
      rwa [h0, mul_zero] at hb ⊢
    · exact lt_trans (mul_lt_mul_of_pos_right hm_lt (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))) ht.2

end R27

end SmallParameterStandardMap
