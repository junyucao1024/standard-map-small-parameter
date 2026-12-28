module

public import SmallParameterStandardMap.Convergence.R27.Step0_BorelTests

@[expose] public section

namespace SmallParameterStandardMap

open MeasureTheory Filter Topology Set Metric Polynomial ProbabilityTheory
open scoped ENNReal BigOperators Matrix NNReal

namespace R27

/-! ### Area preservation of `scheduleMap`, stable-line Borel candidates `candY`,
and `IsCrossingVolumeAC` full-set transfer (`R27` Proof L61–66, L104) -/

lemma continuous_sineRad : Continuous sineRad :=
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr
    Real.continuous_sin

lemma continuous_cosRad : Continuous cosRad :=
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr
    Real.continuous_cos

private instance radianHaar_isProb : IsProbabilityMeasure radianHaar := by
  refine ⟨?_⟩
  unfold radianHaar
  simp only [Measure.smul_apply, smul_eq_mul, AddCircle.measure_univ]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

private instance radianArea_isProb : IsProbabilityMeasure radianArea := by
  unfold radianArea
  infer_instance

private instance finUniform_isProb (d : SineSchedule) :
    IsProbabilityMeasure ((d.period : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d.period))) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _)]
  have hfinset : (Set.toFinite (Set.univ : Set (Fin d.period))).toFinset = Finset.univ := by
    ext i; simp
  rw [hfinset, Finset.card_fin]
  exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr d.period_pos.ne') (ENNReal.natCast_ne_top d.period)

private instance scheduleArea_isProb (d : SineSchedule) :
    IsProbabilityMeasure (scheduleArea d) := by
  unfold scheduleArea
  infer_instance

lemma measurePreserving_radianStep (c : ℝ) :
    MeasurePreserving
      (fun z : RadianTorus => (z.1 + z.1 - z.2 + ((c * sineRad z.1 : ℝ) : RadianCircle), z.1))
      radianArea radianArea := by
  unfold radianArea
  have hneg : MeasurePreserving (fun p : RadianCircle => -p) radianHaar radianHaar := by
    refine ⟨measurable_neg, ?_⟩
    unfold radianHaar
    ext E hE
    rw [Measure.map_apply measurable_neg hE, Measure.smul_apply, Measure.smul_apply,
      ← Measure.map_apply measurable_neg hE,
      Measure.map_neg_eq_self (volume : Measure RadianCircle)]
  have hprod_neg : MeasurePreserving (fun z : RadianTorus => (z.1, -z.2))
      (radianHaar.prod radianHaar) (radianHaar.prod radianHaar) :=
    (MeasurePreserving.id radianHaar).prod hneg
  let g : RadianCircle → RadianCircle → RadianCircle :=
    fun q p => p + (q + q + ((c * sineRad q : ℝ) : RadianCircle))
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp [Function.uncurry, g]
    have hcoe : Continuous (fun x : ℝ => (x : RadianCircle)) :=
      AddCircle.continuous_mk' (2 * Real.pi)
    exact measurable_snd.add ((measurable_fst.add measurable_fst).add
      (hcoe.measurable.comp (measurable_const.mul (continuous_sineRad.measurable.comp measurable_fst))))
  have hg_map : ∀ q : RadianCircle, Measure.map (g q) radianHaar = radianHaar := by
    intro q
    have hgq : Measurable (g q) := measurable_id.add measurable_const
    ext E hE
    unfold radianHaar
    rw [Measure.map_apply hgq hE, Measure.smul_apply, Measure.smul_apply,
      ← Measure.map_apply hgq hE]
    congr 1
    exact congrArg (fun ν => ν E) (map_add_right_eq_self (volume : Measure RadianCircle) _)
  have hskew : MeasurePreserving (fun z : RadianTorus => (z.1, g z.1 z.2))
      (radianHaar.prod radianHaar) (radianHaar.prod radianHaar) :=
    (MeasurePreserving.id radianHaar).skew_product hg_meas (Eventually.of_forall hg_map)
  have hcomp := (Measure.measurePreserving_swap (μ := radianHaar) (ν := radianHaar)).comp
    (hskew.comp hprod_neg)
  have hfun : (Prod.swap ∘ (fun z : RadianTorus => (z.1, g z.1 z.2)) ∘
      (fun z : RadianTorus => (z.1, -z.2))) =
      (fun z : RadianTorus => (z.1 + z.1 - z.2 + ((c * sineRad z.1 : ℝ) : RadianCircle), z.1)) := by
    funext z
    simp only [Function.comp_apply, Prod.swap, g]
    congr 1
    abel
  simpa only [hfun] using hcomp

private lemma measurePreserving_finShift (d : SineSchedule) (shift : ℕ) :
    let μ_fin : Measure (Fin d.period) :=
      (d.period : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d.period))
    MeasurePreserving
      (fun i : Fin d.period => (⟨(i.val + shift) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))
      μ_fin μ_fin := by
  intro μ_fin
  let e : Fin d.period ≃ Fin d.period :=
    { toFun := fun i => ⟨(i.val + shift) % d.period, Nat.mod_lt _ d.period_pos⟩
      invFun := fun j =>
        ⟨(j.val + d.period - shift % d.period) % d.period, Nat.mod_lt _ d.period_pos⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext; dsimp
        have hp : 0 < d.period := d.period_pos
        have hlt : shift % d.period < d.period := Nat.mod_lt shift hp
        cases d with
        | constant => simp only [SineSchedule.period] at hi hlt ⊢; omega
        | alternating _ => simp only [SineSchedule.period] at hi hlt ⊢; omega
      right_inv := fun ⟨j, hj⟩ => by
        apply Fin.ext; dsimp
        have hp : 0 < d.period := d.period_pos
        have hlt : shift % d.period < d.period := Nat.mod_lt shift hp
        cases d with
        | constant => simp only [SineSchedule.period] at hj hlt ⊢; omega
        | alternating _ => simp only [SineSchedule.period] at hj hlt ⊢; omega }
  refine ⟨measurable_of_finite e, ?_⟩
  ext S hS
  change (Measure.map e μ_fin) S = μ_fin S
  dsimp [μ_fin]
  rw [Measure.map_apply (measurable_of_finite e) hS, Measure.smul_apply, smul_eq_mul]
  congr 1
  change Measure.count (e ⁻¹' S) = Measure.count S
  rw [Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi; simpa using hi
  · intro i₁ _ i₂ _ h; exact e.injective h
  · intro j hj; exact ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩

lemma measurePreserving_scheduleMap (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (scheduleMap A d) (scheduleArea d) (scheduleArea d) := by
  unfold scheduleArea
  let μ_i : Measure (Fin d.period) :=
    (d.period : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d.period))
  let g : Fin d.period → RadianTorus → RadianTorus := fun i z =>
    (z.1 + z.1 - z.2 + ((A * d.entry i.val * sineRad z.1 : ℝ) : RadianCircle), z.1)
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp [Function.uncurry, g]
    have hcoe : Continuous (fun x : ℝ => (x : RadianCircle)) :=
      AddCircle.continuous_mk' (2 * Real.pi)
    have hentry : Measurable (fun p : Fin d.period × RadianTorus => d.entry p.1.val) :=
      (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp measurable_fst
    exact ((measurable_snd.fst.add measurable_snd.fst).sub measurable_snd.snd |>.add
      (hcoe.measurable.comp ((measurable_const.mul hentry).mul
        (continuous_sineRad.measurable.comp measurable_snd.fst)))).prodMk measurable_snd.fst
  have hskew : MeasurePreserving (fun x : Fin d.period × RadianTorus => (x.1, g x.1 x.2))
      (μ_i.prod radianArea) (μ_i.prod radianArea) :=
    (MeasurePreserving.id μ_i).skew_product hg_meas
      (Eventually.of_forall fun i => (measurePreserving_radianStep (A * d.entry i.val)).map_eq)
  have hshift : MeasurePreserving
      (fun x : Fin d.period × RadianTorus =>
        ((⟨(x.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), x.2))
      (μ_i.prod radianArea) (μ_i.prod radianArea) :=
    (measurePreserving_finShift d 1).prod (MeasurePreserving.id radianArea)
  exact hshift.comp hskew

lemma measurePreserving_scheduleRev (d : SineSchedule) :
    MeasurePreserving (scheduleRev d) (scheduleArea d) (scheduleArea d) := by
  unfold scheduleArea
  have hswap : MeasurePreserving (fun z : RadianTorus => (z.2, z.1)) radianArea radianArea := by
    unfold radianArea
    exact Measure.measurePreserving_swap
  have hfin := measurePreserving_finShift d (d.period - 1)
  have hcomp := hfin.prod hswap
  have hfun : Prod.map
      (fun i : Fin d.period =>
        (⟨(i.val + (d.period - 1)) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))
      (fun z : RadianTorus => (z.2, z.1)) = scheduleRev d := by
    funext ⟨⟨i, hi⟩, q, p⟩
    apply Prod.ext
    · apply Fin.ext
      dsimp [scheduleRev, Prod.map]
      have hp : 0 < d.period := d.period_pos
      have h1 : i + (d.period - 1) = i + d.period - 1 := by omega
      rw [h1]
    · rfl
  simpa only [hfun] using hcomp

lemma measurePreserving_scheduleInvMap (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (scheduleInvMap A d) (scheduleArea d) (scheduleArea d) :=
  (measurePreserving_scheduleRev d).comp
    ((measurePreserving_scheduleMap A d).comp (measurePreserving_scheduleRev d))

/-! ### Four Borel unit stable-line candidates `candUnitStab` and `candY` -/

def candSeedVec : Fin 4 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (0, 1)

def candSeedSign : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1

noncomputable def candGramMat (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let N := SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv
    (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
  N * N.transpose

noncomputable def candUnitStab (k : Fin 4) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  limUnder atTop (fun n : ℕ =>
    let w := matApp (candGramMat A d z n) (candSeedVec k)
    (candSeedSign k / norm2 w) • w)

noncomputable def candY (k : Fin 4) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (r : ℝ) : ℝ × ℝ :=
  Real.exp r • candUnitStab k A d z

private lemma measurable_scheduleMap_uncurry (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleMap p.1 d p.2) := by
  have hnext : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      (⟨(p.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
    (measurable_of_finite fun i : Fin d.period =>
      (⟨(i.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)).comp measurable_snd.fst
  have hentry : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
    (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp measurable_snd.fst
  have hcoe : Continuous (fun x : ℝ => (x : RadianCircle)) :=
    AddCircle.continuous_mk' (2 * Real.pi)
  have hq' : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      p.2.2.1 + p.2.2.1 - p.2.2.2 +
        ((p.1 * d.entry p.2.1.val * sineRad p.2.2.1 : ℝ) : RadianCircle)) :=
    ((measurable_snd.snd.fst.add measurable_snd.snd.fst).sub measurable_snd.snd.snd).add
      (hcoe.measurable.comp ((measurable_fst.mul hentry).mul
        (continuous_sineRad.measurable.comp measurable_snd.snd.fst)))
  exact hnext.prodMk (hq'.prodMk measurable_snd.snd.fst)

private lemma measurable_scheduleInvMap_uncurry (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap p.1 d p.2) := by
  have hrev : Measurable (scheduleRev d) := by
    have hprev : Measurable (fun x : Fin d.period × RadianTorus =>
        (⟨(x.1.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
      (measurable_of_finite fun i : Fin d.period =>
        (⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)).comp
        measurable_fst
    exact hprev.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  exact hrev.comp ((measurable_scheduleMap_uncurry d).comp (measurable_fst.prodMk (hrev.comp measurable_snd)))

private lemma measurable_iterate_uncurry {α : Type*} [MeasurableSpace α]
    {f : ℝ → α → α} (hf : Measurable (fun p : ℝ × α => f p.1 p.2)) (n : ℕ) :
    Measurable (fun p : ℝ × α => (f p.1)^[n] p.2) := by
  induction n with
  | zero => exact measurable_snd
  | succ m ihm =>
      have hrew : (fun p : ℝ × α => (f p.1)^[m + 1] p.2) =
          (fun p => f p.1 ((f p.1)^[m] p.2)) :=
        funext fun p => Function.iterate_succ_apply' _ m p.2
      rw [hrew]
      exact hf.comp (measurable_fst.prodMk ihm)

private lemma scheduleDerivMat_inv_eq_sl2Inv (A : ℝ) (d : SineSchedule)
    (w : Fin d.period × RadianTorus) :
    (scheduleDerivMat A d w)⁻¹ =
      SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv (scheduleDerivMat A d w) := by
  have hu : IsUnit (scheduleDerivMat A d w).det := by
    rw [scheduleDerivMat_det]; exact isUnit_one
  have hmul := SmallParameterStandardMap.Rigidity.CanonicalCurve.mul_sl2Inv (scheduleDerivMat_det A d w)
  have h1 := congrArg (fun M => (scheduleDerivMat A d w)⁻¹ * M) hmul
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
    Matrix.mul_one] using h1.symm

private lemma measurable_scheduleDerivMat_uncurry (d : SineSchedule) (a b : Fin 2) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleDerivMat p.1 d p.2 a b) := by
  have hentry : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
    (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp measurable_snd.fst
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, scheduleDerivMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact measurable_const.add ((measurable_fst.mul hentry).mul
      (continuous_cosRad.measurable.comp measurable_snd.snd.fst))
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

private lemma measurable_scheduleInvDerivMat_uncurry (d : SineSchedule) (a b : Fin 2) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      scheduleInvDerivMat p.1 d p.2 a b) := by
  have hm := measurable_scheduleInvMap_uncurry d
  have hentry : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      d.entry ((scheduleInvMap p.1 d p.2).1.val)) :=
    (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp hm.fst
  have hrew : (fun p : ℝ × (Fin d.period × RadianTorus) =>
      scheduleInvDerivMat p.1 d p.2 a b) =
      (fun p => SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv
        (scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2)) a b) := by
    funext p; unfold scheduleInvDerivMat; rw [scheduleDerivMat_inv_eq_sl2Inv]
  rw [hrew]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv,
      scheduleDerivMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const.add ((measurable_fst.mul hentry).mul
      (continuous_cosRad.measurable.comp hm.snd.fst))

private lemma measurable_cocycleFwd_entry (d : SineSchedule) (n : ℕ) (u v : Fin 2) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      cocycleProdGen (scheduleMap p.1 d) (scheduleDerivMat p.1 d) p.2 n u v) := by
  induction n generalizing u v with
  | zero => fin_cases u <;> fin_cases v <;> exact measurable_const
  | succ n ih =>
      have hit := measurable_iterate_uncurry (f := fun A z => scheduleMap A d z)
        (measurable_scheduleMap_uncurry d) n
      have hM : ∀ a b : Fin 2, Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
          scheduleDerivMat p.1 d ((scheduleMap p.1 d)^[n] p.2) a b) := fun a b =>
        (measurable_scheduleDerivMat_uncurry d a b).comp (measurable_fst.prodMk hit)
      change Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
        (scheduleDerivMat p.1 d ((scheduleMap p.1 d)^[n] p.2) *
          cocycleProdGen (scheduleMap p.1 d) (scheduleDerivMat p.1 d) p.2 n) u v)
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hM u 0).mul (ih 0 v)).add ((hM u 1).mul (ih 1 v))

lemma measurable_cocycleBwd_entry (d : SineSchedule) (n : ℕ) (u v : Fin 2) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      cocycleProdGen (scheduleInvMap p.1 d) (scheduleInvDerivMat p.1 d) p.2 n u v) := by
  induction n generalizing u v with
  | zero => fin_cases u <;> fin_cases v <;> exact measurable_const
  | succ n ih =>
      have hit := measurable_iterate_uncurry (f := fun A z => scheduleInvMap A d z)
        (measurable_scheduleInvMap_uncurry d) n
      have hM := fun a b : Fin 2 =>
        (measurable_scheduleInvDerivMat_uncurry d a b).comp (measurable_fst.prodMk hit)
      have hsum := ((hM u 0).mul (ih 0 v)).add ((hM u 1).mul (ih 1 v))
      simpa only [cocycleProdGen, Matrix.mul_apply, Fin.sum_univ_two, Pi.add_def,
        Pi.mul_def, Function.comp_apply] using hsum

lemma measurable_norm2 : Measurable norm2 := by
  unfold norm2 normSq2
  exact Real.continuous_sqrt.measurable.comp
    ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))

lemma measurable_candUnitStab (k : Fin 4) (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => candUnitStab k p.1 d p.2) := by
  refine measurable_limUnder_complete fun n => ?_
  have hN : ∀ a b : Fin 2, Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv
        (cocycleProdGen (scheduleMap p.1 d) (scheduleDerivMat p.1 d) p.2 n) a b) := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact measurable_cocycleFwd_entry d n 1 1
    · exact (measurable_cocycleFwd_entry d n 0 1).neg
    · exact (measurable_cocycleFwd_entry d n 1 0).neg
    · exact measurable_cocycleFwd_entry d n 0 0
  have hK : ∀ a b : Fin 2, Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      candGramMat p.1 d p.2 n a b) := by
    intro a b
    dsimp only [candGramMat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact ((hN a 0).mul (hN b 0)).add ((hN a 1).mul (hN b 1))
  have hw : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      matApp (candGramMat p.1 d p.2 n) (candSeedVec k)) := by
    dsimp only [matApp]
    exact (((hK 0 0).mul measurable_const).add ((hK 0 1).mul measurable_const)).prodMk
      (((hK 1 0).mul measurable_const).add ((hK 1 1).mul measurable_const))
  have hsc : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      candSeedSign k / norm2 (matApp (candGramMat p.1 d p.2 n) (candSeedVec k))) :=
    measurable_const.div (measurable_norm2.comp hw)
  exact (hsc.mul hw.fst).prodMk (hsc.mul hw.snd)

/-- Pure algebraic Gram decomposition: for ANY `2 × 2` matrix `M` and vectors `E, Y, v`,
letting `c₀ = det2 E Y`, `E_n = matApp M E`, `Y_n = matApp M Y`, and `N = sl2Inv M`,
`c₀² • matApp (N * Nᵀ) v` expands in `(E, Y)` with leading `Y`-coefficient `normSq2 E_n * (Y · v)`. -/
private lemma gram_sl2Inv_decomp (M : Matrix (Fin 2) (Fin 2) ℝ) (E Y v : ℝ × ℝ) :
    let c₀ := det2 E Y
    let E_n := matApp M E
    let Y_n := matApp M Y
    let N := SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv M
    (c₀ ^ 2) • matApp (N * N.transpose) v =
      (normSq2 Y_n * (E.1 * v.1 + E.2 * v.2) -
          (E_n.1 * Y_n.1 + E_n.2 * Y_n.2) * (Y.1 * v.1 + Y.2 * v.2)) • E +
        (normSq2 E_n * (Y.1 * v.1 + Y.2 * v.2) -
          (E_n.1 * Y_n.1 + E_n.2 * Y_n.2) * (E.1 * v.1 + E.2 * v.2)) • Y := by
  intro c₀ E_n Y_n N
  dsimp [c₀, E_n, Y_n, N, SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv]
  unfold det2 normSq2 matApp
  ext <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Function.swap, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

private lemma norm2_nonneg (u : ℝ × ℝ) : 0 ≤ norm2 u :=
  Real.sqrt_nonneg _

/-- At every regular `(z, E, Y, χ)` of `(A, d)`, one of the four Borel candidates `candUnitStab k`
equals `(norm2 Y)⁻¹ • Y` and `candY k A d z (Real.log (norm2 Y)) = Y`. -/
theorem exists_candY_eq_of_regular {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) :
    ∃ k : Fin 4,
      candUnitStab k A d z = (norm2 Y)⁻¹ • Y ∧
      candY k A d z (Real.log (norm2 Y)) = Y := by
  rcases hreg with ⟨hχ, hdet, hEf, hYf, _hEb, _hYb⟩
  have hY_ne : Y ≠ (0, 0) := by
    rintro rfl; exact hdet (by simp [det2])
  have hY_pos : 0 < norm2 Y := by
    unfold norm2 normSq2
    apply Real.sqrt_pos.mpr
    by_cases h1 : Y.1 = 0
    · have h2 : Y.2 ≠ 0 := fun h2 => hY_ne (Prod.ext h1 h2)
      linarith [sq_pos_of_ne_zero h2, sq_nonneg Y.1]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg Y.2]
  -- Either `Y · (1, 0) = Y.1 ≠ 0` or `Y · (0, 1) = Y.2 ≠ 0`
  have hv_choice : ∃ b_idx : Bool,
      let v : ℝ × ℝ := if b_idx then (1, 0) else (0, 1)
      Y.1 * v.1 + Y.2 * v.2 ≠ 0 := by
    by_cases h1 : Y.1 ≠ 0
    · refine ⟨true, ?_⟩; dsimp; simpa using h1
    · refine ⟨false, ?_⟩
      push Not at h1
      have h2 : Y.2 ≠ 0 := fun h2 => hY_ne (Prod.ext h1 h2)
      dsimp; simpa using h2
  obtain ⟨b_idx, hv_dot⟩ := hv_choice
  set v : ℝ × ℝ := if b_idx then (1, 0) else (0, 1)
  set γ_v : ℝ := Y.1 * v.1 + Y.2 * v.2
  set α_v : ℝ := E.1 * v.1 + E.2 * v.2
  let k : Fin 4 :=
    if b_idx then (if 0 < γ_v then 0 else 1) else (if 0 < γ_v then 2 else 3)
  have hk_vec : candSeedVec k = v := by
    dsimp [k, v]; split_ifs <;> rfl
  have hk_sgn : candSeedSign k * (γ_v / |γ_v|) = 1 := by
    dsimp [k]
    cases b_idx <;> by_cases hpos : 0 < γ_v
    · simp only [Bool.false_eq_true, hpos, ↓reduceIte, candSeedSign, abs_of_pos hpos,
        div_self hpos.ne', mul_one]
    · have hneg : γ_v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv_dot
      simp only [Bool.false_eq_true, hpos, ↓reduceIte, candSeedSign, abs_of_neg hneg]
      field_simp [hneg.ne]
    · simp only [hpos, ↓reduceIte, candSeedSign, abs_of_pos hpos, div_self hpos.ne', mul_one]
    · have hneg : γ_v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv_dot
      simp only [hpos, ↓reduceIte, candSeedSign, abs_of_neg hneg]
      field_simp [hneg.ne]
  let M_f : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z
  let E_n : ℕ → ℝ × ℝ := fun n => matApp (M_f n) E
  let Y_n : ℕ → ℝ × ℝ := fun n => matApp (M_f n) Y
  -- `norm2 (Y_n n) / norm2 (E_n n) → 0` and `0 < normSq2 (E_n n)` eventually
  have hE_ev := hEf.eventually (lt_mem_nhds (by linarith : χ / 2 < χ))
  have hY_ev := hYf.eventually (gt_mem_nhds (by linarith : -(χ / 2) > -χ))
  have hEn_pos : ∀ᶠ n : ℕ in atTop, 0 < norm2 (E_n n) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hE_ev] with n hn hEn
    by_contra hle
    have h0 : norm2 (E_n n) = 0 := le_antisymm (not_lt.mp hle) (norm2_nonneg _)
    rw [h0, Real.log_zero, zero_div] at hEn
    linarith
  have hrat_zero : Tendsto (fun n : ℕ => norm2 (Y_n n) / norm2 (E_n n)) atTop (𝓝 0) := by
    have hbd : ∀ᶠ n : ℕ in atTop,
        |norm2 (Y_n n) / norm2 (E_n n)| ≤ Real.exp (-χ * (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hE_ev, hY_ev, hEn_pos] with n hn hEn hYn hEp
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hEn_ge : Real.exp ((χ / 2) * (n : ℝ)) ≤ norm2 (E_n n) := by
        rw [← Real.exp_log hEp]
        exact Real.exp_le_exp.mpr ((lt_div_iff₀ hn_pos).mp hEn).le
      have hYn_le : norm2 (Y_n n) ≤ Real.exp (-(χ / 2) * (n : ℝ)) := by
        by_cases h0 : norm2 (Y_n n) = 0
        · rw [h0]; exact Real.exp_nonneg _
        · have hpos : 0 < norm2 (Y_n n) := lt_of_le_of_ne (norm2_nonneg _) (Ne.symm h0)
          rw [← Real.exp_log hpos]
          exact Real.exp_le_exp.mpr ((div_lt_iff₀ hn_pos).mp hYn).le
      rw [abs_of_nonneg (div_nonneg (norm2_nonneg _) hEp.le)]
      calc norm2 (Y_n n) / norm2 (E_n n)
          ≤ Real.exp (-(χ / 2) * (n : ℝ)) / Real.exp ((χ / 2) * (n : ℝ)) :=
            div_le_div₀ (Real.exp_nonneg _) hYn_le (Real.exp_pos _) hEn_ge
        _ = Real.exp (-χ * (n : ℝ)) := by rw [← Real.exp_sub]; congr 1; ring
    exact squeeze_zero_norm' hbd
      (SmallParameterStandardMap.Rigidity.CanonicalCurve.tendsto_exp_neg_mul_nat hχ)
  have hdot_rat_zero : Tendsto (fun n : ℕ =>
      ((E_n n).1 * (Y_n n).1 + (E_n n).2 * (Y_n n).2) / normSq2 (E_n n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrat_zero
    filter_upwards [hEn_pos] with n hEp
    have hsq : normSq2 (E_n n) = norm2 (E_n n) * norm2 (E_n n) := by
      rw [← sq]; unfold norm2; exact (Real.sq_sqrt (by unfold normSq2; positivity)).symm
    have hcs : |(E_n n).1 * (Y_n n).1 + (E_n n).2 * (Y_n n).2| ≤ norm2 (E_n n) * norm2 (Y_n n) := by
      have h1 : ((E_n n).1 * (Y_n n).1 + (E_n n).2 * (Y_n n).2) ^ 2 ≤
          (norm2 (E_n n) * norm2 (Y_n n)) ^ 2 := by
        rw [mul_pow]
        have hs1 : (norm2 (E_n n)) ^ 2 = normSq2 (E_n n) := by
          unfold norm2; exact Real.sq_sqrt (by unfold normSq2; positivity)
        have hs2 : (norm2 (Y_n n)) ^ 2 = normSq2 (Y_n n) := by
          unfold norm2; exact Real.sq_sqrt (by unfold normSq2; positivity)
        rw [hs1, hs2]; unfold normSq2
        nlinarith [sq_nonneg ((E_n n).1 * (Y_n n).2 - (E_n n).2 * (Y_n n).1)]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq_eq_abs,
        Real.sqrt_sq (mul_nonneg (norm2_nonneg _) (norm2_nonneg _))] at h2
      exact h2
    have hsq_pos : 0 < normSq2 (E_n n) := by rw [hsq]; exact mul_pos hEp hEp
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hsq_pos]
    calc |(E_n n).1 * (Y_n n).1 + (E_n n).2 * (Y_n n).2| / normSq2 (E_n n)
        ≤ (norm2 (E_n n) * norm2 (Y_n n)) / (norm2 (E_n n) * norm2 (E_n n)) := by
          rw [hsq]; exact div_le_div_of_nonneg_right hcs (by positivity)
      _ = norm2 (Y_n n) / norm2 (E_n n) := by
          have hne : norm2 (E_n n) ≠ 0 := hEp.ne'
          field_simp
  have hsq_rat_zero : Tendsto (fun n : ℕ => normSq2 (Y_n n) / normSq2 (E_n n)) atTop (𝓝 0) := by
    have hmul := hrat_zero.mul hrat_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hEn_pos] with n _
    have hs1 : normSq2 (Y_n n) = norm2 (Y_n n) * norm2 (Y_n n) := by
      rw [← sq]; unfold norm2; exact (Real.sq_sqrt (by unfold normSq2; positivity)).symm
    have hs2 : normSq2 (E_n n) = norm2 (E_n n) * norm2 (E_n n) := by
      rw [← sq]; unfold norm2; exact (Real.sq_sqrt (by unfold normSq2; positivity)).symm
    rw [hs1, hs2, mul_div_mul_comm]
  -- Rescaled sequence `u_n = ((det2 E Y)^2 / normSq2 (E_n n)) • matApp (candGramMat A d z n) v`
  let u_seq : ℕ → ℝ × ℝ := fun n =>
    ((det2 E Y) ^ 2 / normSq2 (E_n n)) • matApp (candGramMat A d z n) v
  have hu_lim : Tendsto u_seq atTop (𝓝 (γ_v • Y)) := by
    have hc1 : Tendsto (fun n : ℕ =>
        (normSq2 (Y_n n) / normSq2 (E_n n)) * α_v -
          (((E_n n).1 * (Y_n n).1 + (E_n n).2 * (Y_n n).2) / normSq2 (E_n n)) * γ_v)
        atTop (𝓝 0) := by
      simpa using (hsq_rat_zero.mul_const α_v).sub (hdot_rat_zero.mul_const γ_v)
    have hc2 : Tendsto (fun n : ℕ =>
        γ_v - (((E_n n).1 * (Y_n n).1 + (E_n n).2 * (Y_n n).2) / normSq2 (E_n n)) * α_v)
        atTop (𝓝 γ_v) := by
      simpa using tendsto_const_nhds.sub (hdot_rat_zero.mul_const α_v)
    have hcomb : Tendsto (fun n : ℕ =>
        ((normSq2 (Y_n n) / normSq2 (E_n n)) * α_v -
          (((E_n n).1 * (Y_n n).1 + (E_n n).2 * (Y_n n).2) / normSq2 (E_n n)) * γ_v) • E +
        (γ_v - (((E_n n).1 * (Y_n n).1 + (E_n n).2 * (Y_n n).2) / normSq2 (E_n n)) * α_v) • Y)
        atTop (𝓝 ((0 : ℝ) • E + γ_v • Y)) :=
      (hc1.smul_const E).add (hc2.smul_const Y)
    rw [zero_smul, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hEn_pos] with n hEp
    have hsq_pos : 0 < normSq2 (E_n n) := by
      have hs : (norm2 (E_n n)) ^ 2 = normSq2 (E_n n) := by
        unfold norm2; exact Real.sq_sqrt (by unfold normSq2; positivity)
      rw [← hs]; exact sq_pos_of_pos hEp
    have hgram := gram_sl2Inv_decomp (M_f n) E Y v
    have hu_eq : u_seq n =
        (normSq2 (E_n n))⁻¹ • ((det2 E Y) ^ 2 • matApp (candGramMat A d z n) v) := by
      dsimp only [u_seq]
      rw [div_eq_inv_mul, mul_smul]
    change _ = u_seq n
    rw [hu_eq]
    dsimp only [candGramMat, M_f, E_n, Y_n] at hgram ⊢
    rw [hgram]
    have hne : normSq2 (E_n n) ≠ 0 := hsq_pos.ne'
    dsimp only [E_n, Y_n, M_f] at hne
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      dsimp only [α_v, γ_v] <;> field_simp [hne]
  -- Continuity of `u ↦ (candSeedSign k / norm2 u) • u` at `γ_v • Y` (`norm2 (γ_v • Y) > 0`)
  have hnorm_cont : Continuous norm2 := by
    unfold norm2 normSq2
    exact Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hnorm_smul : ∀ (c : ℝ) (w : ℝ × ℝ), norm2 (c • w) = |c| * norm2 w := by
    intro c w
    unfold norm2 normSq2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : (c * w.1) ^ 2 + (c * w.2) ^ 2 = c ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hnorm_γY_ne : norm2 (γ_v • Y) ≠ 0 := by
    rw [hnorm_smul]
    exact mul_ne_zero (abs_ne_zero.mpr hv_dot) hY_pos.ne'
  have hunit_lim : Tendsto (fun n : ℕ => (candSeedSign k / norm2 (u_seq n)) • u_seq n)
      atTop (𝓝 ((candSeedSign k / norm2 (γ_v • Y)) • (γ_v • Y))) := by
    have hsc_lim : Tendsto (fun n : ℕ => candSeedSign k / norm2 (u_seq n))
        atTop (𝓝 (candSeedSign k / norm2 (γ_v • Y))) :=
      tendsto_const_nhds.div (hnorm_cont.continuousAt.tendsto.comp hu_lim) hnorm_γY_ne
    exact hsc_lim.smul hu_lim
  have htarget_eq : (candSeedSign k / norm2 (γ_v • Y)) • (γ_v • Y) = (norm2 Y)⁻¹ • Y := by
    rw [hnorm_smul, smul_smul]
    congr 1
    have h1 : candSeedSign k / (|γ_v| * norm2 Y) * γ_v =
        (candSeedSign k * (γ_v / |γ_v|)) * (norm2 Y)⁻¹ := by
      have ha : |γ_v| ≠ 0 := abs_ne_zero.mpr hv_dot
      have hy : norm2 Y ≠ 0 := hY_pos.ne'
      field_simp
    rw [h1, hk_sgn, one_mul]
  rw [htarget_eq] at hunit_lim
  have hcand_lim : Tendsto (fun n : ℕ =>
      let w := matApp (candGramMat A d z n) (candSeedVec k)
      (candSeedSign k / norm2 w) • w) atTop (𝓝 ((norm2 Y)⁻¹ • Y)) := by
    have hrew : (fun n : ℕ =>
        let w := matApp (candGramMat A d z n) (candSeedVec k)
        (candSeedSign k / norm2 w) • w) =
        (fun n : ℕ =>
          let w := matApp (candGramMat A d z n) v
          (candSeedSign k / norm2 w) • w) := by
      funext n; rw [hk_vec]
    rw [hrew]
    refine hunit_lim.congr' ?_
    filter_upwards [hEn_pos] with n hEp
    have hsq_pos : 0 < normSq2 (E_n n) := by
      have hs : (norm2 (E_n n)) ^ 2 = normSq2 (E_n n) := by
        unfold norm2; exact Real.sq_sqrt (by unfold normSq2; positivity)
      rw [← hs]; exact sq_pos_of_pos hEp
    set lam_n : ℝ := (det2 E Y) ^ 2 / normSq2 (E_n n)
    have hlam_pos : 0 < lam_n := div_pos (sq_pos_of_ne_zero hdet) hsq_pos
    set w_n := matApp (candGramMat A d z n) v
    change (candSeedSign k / norm2 (lam_n • w_n)) • (lam_n • w_n) =
      (candSeedSign k / norm2 w_n) • w_n
    rw [hnorm_smul, abs_of_pos hlam_pos, smul_smul]
    congr 1
    have hlam_ne : lam_n ≠ 0 := hlam_pos.ne'
    field_simp
  have hunit_eq : candUnitStab k A d z = (norm2 Y)⁻¹ • Y := hcand_lim.limUnder_eq
  refine ⟨k, hunit_eq, ?_⟩
  unfold candY
  rw [hunit_eq, Real.exp_log hY_pos, smul_smul, mul_inv_cancel₀ hY_pos.ne', one_smul]

/-! ### Integer date shifts under `IsCrossingVolumeAC`: `norm2 Y_m ≠ 1` and full-set transfer -/

noncomputable def scheduleShiftPoint (A : ℝ) (d : SineSchedule) :
    ℤ → Fin d.period × RadianTorus → Fin d.period × RadianTorus
  | Int.ofNat m, z => (scheduleMap A d)^[m] z
  | Int.negSucc m, z => (scheduleInvMap A d)^[m + 1] z

noncomputable def scheduleShiftMat (A : ℝ) (d : SineSchedule) :
    ℤ → Fin d.period × RadianTorus → Matrix (Fin 2) (Fin 2) ℝ
  | Int.ofNat m, z => cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z m
  | Int.negSucc m, z => cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z (m + 1)

lemma shiftDate_label {γ : ℝ} (X : LabeledCrossing γ) (m : ℤ) :
    (X.shiftDate m).label = X.label := by
  cases m with
  | ofNat k =>
      change ((LabeledCrossing.stepFwd^[k]) X).label = X.label
      induction k generalizing X with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl
  | negSucc k =>
      change ((LabeledCrossing.stepBwd^[k + 1]) X).label = X.label
      induction k generalizing X with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

lemma shiftDate_point_and_Y_encode {γ : ℝ} (X : LabeledCrossing γ) (m : ℤ) :
    let A := X.label.scale
    let d := X.label.schedule
    let z' := scheduleShiftPoint A d m X.point
    (X.shiftDate m).point.1.val = z'.1.val ∧
      (X.shiftDate m).point.2 = z'.2 ∧
      (X.shiftDate m).E = matApp (scheduleShiftMat A d m X.point) X.E ∧
      (X.shiftDate m).Y = matApp (scheduleShiftMat A d m X.point) X.Y := by
  let L₀ := X.label
  let A := L₀.scale
  let d := L₀.schedule
  cases m with
  | ofNat k =>
      suffices h : ∀ (k : ℕ) (W : LabeledCrossing γ) (hL : W.label = L₀),
          let z_W : Fin d.period × RadianTorus :=
            (⟨W.point.1.val, by
              have hds : W.label.schedule = d := congrArg RigidityLabel.schedule hL
              rw [← hds]; exact W.point.1.isLt⟩, W.point.2)
          let z' := (scheduleMap A d)^[k] z_W
          ((LabeledCrossing.stepFwd^[k]) W).point.1.val = z'.1.val ∧
            ((LabeledCrossing.stepFwd^[k]) W).point.2 = z'.2 ∧
            ((LabeledCrossing.stepFwd^[k]) W).E =
              matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z_W k) W.E ∧
            ((LabeledCrossing.stepFwd^[k]) W).Y =
              matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z_W k) W.Y by
        exact h k X rfl
      intro k
      induction k with
      | zero =>
          intro W _
          simp [cocycleProdGen, matApp_one_eq]
      | succ k ih =>
          intro W hL
          rw [Function.iterate_succ_apply]
          have hLW : W.stepFwd.label = L₀ := hL
          have hstep := ih W.stepFwd hLW
          dsimp only at hstep
          set z_W : Fin d.period × RadianTorus :=
            (⟨W.point.1.val, by
              have hds : W.label.schedule = d := congrArg RigidityLabel.schedule hL
              rw [← hds]; exact W.point.1.isLt⟩, W.point.2)
          have hz_eq : (⟨W.stepFwd.point.1.val, by
              have hds : W.stepFwd.label.schedule = d := congrArg RigidityLabel.schedule hLW
              rw [← hds]; exact W.stepFwd.point.1.isLt⟩,
              W.stepFwd.point.2) = scheduleMap A d z_W := by
            rcases W with ⟨lbl, pt, Ew, Yw, hbr⟩
            dsimp at hL
            subst hL
            rfl
          have hD_eq : scheduleDerivMat W.label.scale W.label.schedule W.point =
              scheduleDerivMat A d z_W := by
            rcases W with ⟨lbl, pt, Ew, Yw, hbr⟩
            dsimp at hL
            subst hL
            rfl
          rw [hz_eq] at hstep
          have hit_eq : (scheduleMap A d)^[k] (scheduleMap A d z_W) =
              (scheduleMap A d)^[k + 1] z_W :=
            (Function.iterate_succ_apply (scheduleMap A d) k z_W).symm
          refine ⟨by rw [← hit_eq]; exact hstep.1, by rw [← hit_eq]; exact hstep.2.1, ?_, ?_⟩
          · rw [hstep.2.2.1]
            change matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
              (scheduleMap A d z_W) k)
              (matApp (scheduleDerivMat W.label.scale W.label.schedule W.point) W.E) = _
            rw [hD_eq, ← matApp_mul_eq, cocycleProdGen_succ_right]
          · rw [hstep.2.2.2]
            change matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
              (scheduleMap A d z_W) k)
              (matApp (scheduleDerivMat W.label.scale W.label.schedule W.point) W.Y) = _
            rw [hD_eq, ← matApp_mul_eq, cocycleProdGen_succ_right]
  | negSucc k =>
      suffices h : ∀ (m : ℕ) (W : LabeledCrossing γ) (hL : W.label = L₀),
          let z_W : Fin d.period × RadianTorus :=
            (⟨W.point.1.val, by
              have hds : W.label.schedule = d := congrArg RigidityLabel.schedule hL
              rw [← hds]; exact W.point.1.isLt⟩, W.point.2)
          let z' := (scheduleInvMap A d)^[m] z_W
          ((LabeledCrossing.stepBwd^[m]) W).point.1.val = z'.1.val ∧
            ((LabeledCrossing.stepBwd^[m]) W).point.2 = z'.2 ∧
            ((LabeledCrossing.stepBwd^[m]) W).E =
              matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z_W m) W.E ∧
            ((LabeledCrossing.stepBwd^[m]) W).Y =
              matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z_W m) W.Y by
        exact h (k + 1) X rfl
      intro m
      induction m with
      | zero =>
          intro W _
          simp [cocycleProdGen, matApp_one_eq]
      | succ m ih =>
          intro W hL
          rw [Function.iterate_succ_apply]
          have hLW : W.stepBwd.label = L₀ := hL
          have hstep := ih W.stepBwd hLW
          dsimp only at hstep
          set z_W : Fin d.period × RadianTorus :=
            (⟨W.point.1.val, by
              have hds : W.label.schedule = d := congrArg RigidityLabel.schedule hL
              rw [← hds]; exact W.point.1.isLt⟩, W.point.2)
          have hz_eq : (⟨W.stepBwd.point.1.val, by
              have hds : W.stepBwd.label.schedule = d := congrArg RigidityLabel.schedule hLW
              rw [← hds]; exact W.stepBwd.point.1.isLt⟩,
              W.stepBwd.point.2) = scheduleInvMap A d z_W := by
            rcases W with ⟨lbl, pt, Ew, Yw, hbr⟩
            dsimp at hL
            subst hL
            rfl
          have hD_eq : scheduleInvDerivMat W.label.scale W.label.schedule W.point =
              scheduleInvDerivMat A d z_W := by
            rcases W with ⟨lbl, pt, Ew, Yw, hbr⟩
            dsimp at hL
            subst hL
            rfl
          rw [hz_eq] at hstep
          have hit_eq : (scheduleInvMap A d)^[m] (scheduleInvMap A d z_W) =
              (scheduleInvMap A d)^[m + 1] z_W :=
            (Function.iterate_succ_apply (scheduleInvMap A d) m z_W).symm
          refine ⟨by rw [← hit_eq]; exact hstep.1, by rw [← hit_eq]; exact hstep.2.1, ?_, ?_⟩
          · rw [hstep.2.2.1]
            change matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
              (scheduleInvMap A d z_W) m)
              (matApp (scheduleInvDerivMat W.label.scale W.label.schedule W.point) W.E) = _
            rw [hD_eq, ← matApp_mul_eq, cocycleProdGen_succ_right]
          · rw [hstep.2.2.2]
            change matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
              (scheduleInvMap A d z_W) m)
              (matApp (scheduleInvDerivMat W.label.scale W.label.schedule W.point) W.Y) = _
            rw [hD_eq, ← matApp_mul_eq, cocycleProdGen_succ_right]

lemma measurePreserving_scheduleShiftPoint (A : ℝ) (d : SineSchedule) (m : ℤ) :
    MeasurePreserving (scheduleShiftPoint A d m) (scheduleArea d) (scheduleArea d) := by
  cases m with
  | ofNat k =>
      exact (measurePreserving_scheduleMap A d).iterate k
  | negSucc k =>
      exact (measurePreserving_scheduleInvMap A d).iterate (k + 1)

private lemma measurable_scheduleShiftPoint_uncurry (d : SineSchedule) (m : ℤ) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleShiftPoint p.1 d m p.2) := by
  cases m with
  | ofNat k =>
      exact measurable_iterate_uncurry (f := fun A z => scheduleMap A d z)
        (measurable_scheduleMap_uncurry d) k
  | negSucc k =>
      exact measurable_iterate_uncurry (f := fun A z => scheduleInvMap A d z)
        (measurable_scheduleInvMap_uncurry d) (k + 1)

private lemma measurable_scheduleShiftMat_entry (d : SineSchedule) (m : ℤ) (u v : Fin 2) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      scheduleShiftMat p.1 d m p.2 u v) := by
  cases m with
  | ofNat k => exact measurable_cocycleFwd_entry d k u v
  | negSucc k => exact measurable_cocycleBwd_entry d (k + 1) u v

private lemma measurableSet_shiftDate_piece (d : SineSchedule) (b : Bool)
    (i : Fin d.period) (k : Fin 4) (m : ℤ)
    {N : Set (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ)} (hN_meas : MeasurableSet N) :
    MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ |
      q.1 = b ∧ q.2.2.2.1 = i.val ∧
        let z : Fin d.period × RadianTorus := (i, q.2.2.2.2.1)
        let z' := scheduleShiftPoint q.2.1 d m z
        let w := matApp (scheduleShiftMat q.2.1 d m z) (candUnitStab k q.2.1 d z)
        let r' := q.2.2.2.2.2 + Real.log (norm2 w)
        (b, q.2.1, q.2.2.1, z'.1.val, z'.2, r') ∈ N } := by
  have h1 : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | q.1 = b } :=
    measurable_fst (measurableSet_singleton b)
  have h2 : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | q.2.2.2.1 = i.val } :=
    measurable_snd.snd.snd.fst (measurableSet_singleton i.val)
  rw [Set.ofPred_and, Set.ofPred_and]
  refine h1.inter (h2.inter ?_)
  have hz_meas : Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ =>
      (q.2.1, ((i, q.2.2.2.2.1) : Fin d.period × RadianTorus))) :=
    measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd.snd.snd.fst)
  have hz'_meas := (measurable_scheduleShiftPoint_uncurry d m).comp hz_meas
  have hcand := (measurable_candUnitStab k d).comp hz_meas
  have hm00 := (measurable_scheduleShiftMat_entry d m 0 0).comp hz_meas
  have hm01 := (measurable_scheduleShiftMat_entry d m 0 1).comp hz_meas
  have hm10 := (measurable_scheduleShiftMat_entry d m 1 0).comp hz_meas
  have hm11 := (measurable_scheduleShiftMat_entry d m 1 1).comp hz_meas
  have hw_meas :=
    (((hm00.mul hcand.fst).add (hm01.mul hcand.snd))).prodMk
      (((hm10.mul hcand.fst).add (hm11.mul hcand.snd)))
  have hr'_meas :=
    measurable_snd.snd.snd.snd.snd.add (Real.measurable_log.comp (measurable_norm2.comp hw_meas))
  have htuple :=
    (measurable_const : Measurable (fun _ : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => b)).prodMk
      (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
        (((measurable_of_finite Fin.val).comp hz'_meas.fst).prodMk (hz'_meas.snd.prodMk hr'_meas))))
  exact htuple hN_meas

/-- **Full-set transfer under `IsCrossingVolumeAC` across any integer date shift `m : ℤ`:**
If `N` is a Borel set with `((scheduleArea d).prod volume)`-null fibers for every `(b, A, a)`,
then for any `X_rv` with `IsCrossingVolumeAC π X_rv` that is `π`-a.s. regular, and any `m : ℤ`,
`((X_rv ω).shiftDate m)` avoids `N` for `π`-a.e. `ω`. -/
theorem ae_shiftDate_avoid_of_crossingVolumeAC {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} {γ : ℝ} {X_rv : Ω → LabeledCrossing γ}
    (hAC : IsCrossingVolumeAC π X_rv)
    (hreg : ∀ᵐ ω ∂π, ∃ χ : ℝ, IsScheduleRegular (X_rv ω).label.scale
      (X_rv ω).label.schedule (X_rv ω).point (X_rv ω).E (X_rv ω).Y χ)
    {N : Set (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ)} (hN_meas : MeasurableSet N)
    (hN_null : ∀ (b : Bool) (A a : ℝ),
      let d : SineSchedule := if b then .alternating γ else .constant
      ((scheduleArea d).prod (volume : Measure ℝ))
        { p : (Fin d.period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = 0)
    (m : ℤ) :
    ∀ᵐ ω ∂π,
      let Xm := (X_rv ω).shiftDate m
      (Xm.label.schedule.isAlternating, Xm.label.scale, Xm.label.multiplier,
        Xm.point.1.val, Xm.point.2, Real.log (norm2 Xm.Y)) ∉ N := by
  let d_of : Bool → SineSchedule := fun b => if b then .alternating γ else .constant
  let N_m : Set (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) :=
    { q | ∃ (hi : q.2.2.2.1 < (d_of q.1).period) (k : Fin 4),
        let d := d_of q.1
        let z : Fin d.period × RadianTorus := (⟨q.2.2.2.1, hi⟩, q.2.2.2.2.1)
        let z' := scheduleShiftPoint q.2.1 d m z
        let w := matApp (scheduleShiftMat q.2.1 d m z) (candUnitStab k q.2.1 d z)
        let r' := q.2.2.2.2.2 + Real.log (norm2 w)
        (q.1, q.2.1, q.2.2.1, z'.1.val, z'.2, r') ∈ N }
  have hNm_meas : MeasurableSet N_m := by
    have hsplit : N_m = ⋃ (b : Bool) (i : Fin (d_of b).period) (k : Fin 4),
        { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ |
          q.1 = b ∧ q.2.2.2.1 = i.val ∧
            let z : Fin (d_of b).period × RadianTorus := (i, q.2.2.2.2.1)
            let z' := scheduleShiftPoint q.2.1 (d_of b) m z
            let w := matApp (scheduleShiftMat q.2.1 (d_of b) m z) (candUnitStab k q.2.1 (d_of b) z)
            let r' := q.2.2.2.2.2 + Real.log (norm2 w)
            (b, q.2.1, q.2.2.1, z'.1.val, z'.2, r') ∈ N } := by
      ext ⟨b₀, A, a, i₀, qp, r⟩
      simp only [N_m, mem_iUnion]
      constructor
      · rintro ⟨hi, k, hmem⟩
        exact ⟨b₀, ⟨i₀, hi⟩, k, rfl, rfl, hmem⟩
      · rintro ⟨b, i, k, hb_eq, hi_eq, hmem⟩
        dsimp only at hb_eq hi_eq hmem
        subst b
        subst i₀
        exact ⟨i.isLt, k, hmem⟩
    rw [hsplit]
    exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun k => measurableSet_shiftDate_piece (d_of b) b i k m hN_meas
  have hNm_null : ∀ (b : Bool) (A a : ℝ),
      let d : SineSchedule := if b then .alternating γ else .constant
      ((scheduleArea d).prod (volume : Measure ℝ))
        { p : (Fin d.period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N_m } = 0 := by
    intro b A a d
    let F_set : Set ((Fin d.period × RadianTorus) × ℝ) :=
      { p | (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N }
    have hF_meas : MeasurableSet F_set := by
      have ht : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ =>
          (b, A, a, p.1.1.val, p.1.2, p.2)) :=
        measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
          (((measurable_of_finite Fin.val).comp measurable_fst.fst).prodMk
            (measurable_fst.snd.prodMk measurable_snd))))
      exact ht hN_meas
    have hF_zero : ((scheduleArea d).prod (volume : Measure ℝ)) F_set = 0 := hN_null b A a
    let Φ : Fin 4 → (Fin d.period × RadianTorus) × ℝ → (Fin d.period × RadianTorus) × ℝ :=
      fun k p =>
        let z := p.1
        let w := matApp (scheduleShiftMat A d m z) (candUnitStab k A d z)
        (scheduleShiftPoint A d m z, p.2 + Real.log (norm2 w))
    have hΦ_mp : ∀ k : Fin 4,
        MeasurePreserving (Φ k) ((scheduleArea d).prod volume) ((scheduleArea d).prod volume) := by
      intro k
      let φ_k : Fin d.period × RadianTorus → ℝ := fun z =>
        Real.log (norm2 (matApp (scheduleShiftMat A d m z) (candUnitStab k A d z)))
      have hφ_meas : Measurable φ_k := by
        have hzA : Measurable (fun z : Fin d.period × RadianTorus => (A, z)) :=
          measurable_const.prodMk measurable_id
        have hc := (measurable_candUnitStab k d).comp hzA
        have hm00 := (measurable_scheduleShiftMat_entry d m 0 0).comp hzA
        have hm01 := (measurable_scheduleShiftMat_entry d m 0 1).comp hzA
        have hm10 := (measurable_scheduleShiftMat_entry d m 1 0).comp hzA
        have hm11 := (measurable_scheduleShiftMat_entry d m 1 1).comp hzA
        have hw : Measurable (fun z => matApp (scheduleShiftMat A d m z) (candUnitStab k A d z)) :=
          (((hm00.mul hc.fst).add (hm01.mul hc.snd))).prodMk
            (((hm10.mul hc.fst).add (hm11.mul hc.snd)))
        exact Real.measurable_log.comp (measurable_norm2.comp hw)
      have hstep1 : MeasurePreserving (fun p : (Fin d.period × RadianTorus) × ℝ =>
          (p.1, p.2 + φ_k p.1))
          ((scheduleArea d).prod volume) ((scheduleArea d).prod volume) :=
        (MeasurePreserving.id (scheduleArea d)).skew_product
          (measurable_snd.add (hφ_meas.comp measurable_fst))
          (Eventually.of_forall fun z => (measurePreserving_add_right volume (φ_k z)).map_eq)
      have hstep2 : MeasurePreserving (fun p : (Fin d.period × RadianTorus) × ℝ =>
          (scheduleShiftPoint A d m p.1, p.2))
          ((scheduleArea d).prod volume) ((scheduleArea d).prod volume) :=
        (measurePreserving_scheduleShiftPoint A d m).prod (MeasurePreserving.id volume)
      exact hstep2.comp hstep1
    have hsub_union : { p : (Fin d.period × RadianTorus) × ℝ |
        (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N_m } ⊆ ⋃ k : Fin 4, (Φ k) ⁻¹' F_set := by
      intro p hp
      rcases hp with ⟨hi, k, hmem⟩
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have hpt : ((⟨p.1.1.val, hi⟩ : Fin d.period), p.1.2) = p.1 :=
        Prod.ext (Fin.ext rfl) rfl
      change (b, A, a, (scheduleShiftPoint A d m p.1).1.val,
        (scheduleShiftPoint A d m p.1).2,
        p.2 + Real.log (norm2 (matApp (scheduleShiftMat A d m p.1) (candUnitStab k A d p.1)))) ∈ N
      dsimp only [N_m, d_of] at hmem
      dsimp only [d] at hpt ⊢
      rwa [hpt] at hmem
    refine measure_mono_null hsub_union ?_
    refine measure_iUnion_null fun k => ?_
    rw [← Measure.map_apply (hΦ_mp k).measurable hF_meas, (hΦ_mp k).map_eq]
    exact hF_zero
  have hπ_zero : π { ω | ((X_rv ω).label.schedule.isAlternating, (X_rv ω).label.scale,
      (X_rv ω).label.multiplier, (X_rv ω).point.1.val, (X_rv ω).point.2,
      Real.log (norm2 (X_rv ω).Y)) ∈ N_m } = 0 :=
    hAC N_m hNm_meas hNm_null
  have hae_not_Nm : ∀ᵐ ω ∂π, ((X_rv ω).label.schedule.isAlternating, (X_rv ω).label.scale,
      (X_rv ω).label.multiplier, (X_rv ω).point.1.val, (X_rv ω).point.2,
      Real.log (norm2 (X_rv ω).Y)) ∉ N_m := by
    rw [ae_iff]; simpa only [not_not] using hπ_zero
  filter_upwards [hreg, hae_not_Nm] with ω ⟨χ, hreg_ω⟩ hnot_ω
  intro Xm hmem_m
  apply hnot_ω
  dsimp only [Xm] at hmem_m
  generalize hX_eq : X_rv ω = X₀ at hreg_ω hnot_ω hmem_m ⊢
  -- Match `X₀.label.schedule` with `d_of X₀.label.schedule.isAlternating`
  have hd_eq : d_of X₀.label.schedule.isAlternating = X₀.label.schedule := by
    rcases X₀.label.valid_schedule with h | h <;> simp [d_of, h, SineSchedule.isAlternating]
  obtain ⟨k, hk_unit, hk_Y⟩ := exists_candY_eq_of_regular hreg_ω
  have hsh := shiftDate_point_and_Y_encode X₀ m
  have hlbl := shiftDate_label X₀ m
  have hreg_m := isScheduleRegular_shiftDate (X := X₀) hreg_ω m
  have hYm_pos : 0 < norm2 (X₀.shiftDate m).Y := by
    have hne : (X₀.shiftDate m).Y ≠ (0, 0) := by
      rintro h0
      have hd0 : det2 (X₀.shiftDate m).E (X₀.shiftDate m).Y = 0 := by
        rw [h0]; simp [det2]
      exact hreg_m.2.1 hd0
    unfold norm2 normSq2
    apply Real.sqrt_pos.mpr
    by_cases h1 : (X₀.shiftDate m).Y.1 = 0
    · have h2 : (X₀.shiftDate m).Y.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
      linarith [sq_pos_of_ne_zero h2, sq_nonneg (X₀.shiftDate m).Y.1]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (X₀.shiftDate m).Y.2]
  have hY_pos : 0 < norm2 X₀.Y := by
    have hne : X₀.Y ≠ (0, 0) := by
      rintro h0
      exact hreg_ω.2.1 (by rw [h0]; simp [det2])
    unfold norm2 normSq2
    apply Real.sqrt_pos.mpr
    by_cases h1 : X₀.Y.1 = 0
    · have h2 : X₀.Y.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
      linarith [sq_pos_of_ne_zero h2, sq_nonneg X₀.Y.1]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg X₀.Y.2]
  let M_sh := scheduleShiftMat X₀.label.scale X₀.label.schedule m X₀.point
  let w_k := matApp M_sh (candUnitStab k X₀.label.scale X₀.label.schedule X₀.point)
  have hYm_eq : (X₀.shiftDate m).Y = norm2 X₀.Y • w_k := by
    rw [hsh.2.2.2]
    dsimp only [w_k, M_sh]
    rw [hk_unit]
    have hsm : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (u : ℝ × ℝ),
        matApp M (c • u) = c • matApp M u := by
      intro M c u; ext <;> simp [matApp] <;> ring
    rw [hsm, smul_smul, mul_inv_cancel₀ hY_pos.ne', one_smul]
  have hnorm_smul : ∀ (c : ℝ) (u : ℝ × ℝ), norm2 (c • u) = |c| * norm2 u := by
    intro c u
    unfold norm2 normSq2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hlog_Ym : Real.log (norm2 (X₀.shiftDate m).Y) =
      Real.log (norm2 X₀.Y) + Real.log (norm2 w_k) := by
    have hnm : norm2 (X₀.shiftDate m).Y = norm2 X₀.Y * norm2 w_k := by
      rw [hYm_eq, hnorm_smul, abs_of_pos hY_pos]
    have hwk_ne : norm2 w_k ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hnm
      exact hYm_pos.ne' hnm
    rw [hnm, Real.log_mul hY_pos.ne' hwk_ne]
  -- Cast through `hd_eq`
  rw [hsh.1, hsh.2.1, hlog_Ym, hlbl] at hmem_m
  rcases X₀ with ⟨⟨sched, hvalid, sc, hsc, mult, hmult⟩, pt, E_ω, Y_ω, hbr_ω⟩
  dsimp only [w_k, M_sh] at hmem_m ⊢
  rcases hvalid with rfl | rfl
  · refine ⟨pt.1.isLt, k, ?_⟩
    simpa [d_of, SineSchedule.isAlternating] using hmem_m
  · refine ⟨pt.1.isLt, k, ?_⟩
    simpa [d_of, SineSchedule.isAlternating] using hmem_m

/-- **`R27` Proof L104: Under `IsCrossingVolumeAC`, `|Y_m| ≠ 1` at every integer date `m : ℤ` a.s.** -/
theorem ae_norm2_shiftDate_ne_one {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} {γ : ℝ} {X_rv : Ω → LabeledCrossing γ}
    (hAC : IsCrossingVolumeAC π X_rv)
    (hreg : ∀ᵐ ω ∂π, ∃ χ : ℝ, IsScheduleRegular (X_rv ω).label.scale
      (X_rv ω).label.schedule (X_rv ω).point (X_rv ω).E (X_rv ω).Y χ) :
    ∀ᵐ ω ∂π, ∀ m : ℤ, norm2 (((X_rv ω).shiftDate m).Y) ≠ 1 := by
  rw [ae_all_iff]
  intro m
  let N_zero : Set (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) :=
    { q | q.2.2.2.2.2 = 0 }
  have hN_meas : MeasurableSet N_zero :=
    measurable_snd.snd.snd.snd.snd (measurableSet_singleton (0 : ℝ))
  have hN_null : ∀ (b : Bool) (A a : ℝ),
      let d : SineSchedule := if b then .alternating γ else .constant
      ((scheduleArea d).prod (volume : Measure ℝ))
        { p : (Fin d.period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N_zero } = 0 := by
    intro b A a d
    have hset : { p : (Fin d.period × RadianTorus) × ℝ |
        (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N_zero } = Set.univ ×ˢ ({0} : Set ℝ) := by
      ext p; simp [N_zero]
    rw [hset, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae := ae_shiftDate_avoid_of_crossingVolumeAC hAC hreg hN_meas hN_null m
  filter_upwards [hae] with ω hω hnorm1
  apply hω
  change Real.log (norm2 ((X_rv ω).shiftDate m).Y) = 0
  rw [hnorm1, Real.log_one]

/-! ### Non-polynomiality and degree-`≤ 2` analytic polynomial non-relation (`R27` Proof L61–63) -/

/-- Any function `c_fn : ℝ → ℝ` with a.e. `HasApproxDerivAt c_fn (c_dag t) t` and
`¬ HasApproxLinearExpAt c_dag t` cannot agree with a real-analytic function `φ` on a
positive-measure subset `S` of an open set `U`. -/
theorem not_analytic_eq_on_pos_vol {c_fn c_dag φ : ℝ → ℝ} {U S : Set ℝ}
    (_hU : IsOpen U) (hSU : S ⊆ U) (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S)
    (hφ : AnalyticOnNhd ℝ φ U) (hc_dag_meas : Measurable c_dag)
    (hc : ∀ᵐ t ∂(volume : Measure ℝ),
      HasApproxDerivAt c_fn (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t)
    (heq : ∀ t ∈ S, c_fn t = φ t) :
    False := by
  have hd_S : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ S →
      Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) :=
    (ae_restrict_iff' hS_meas).mp (ae_rel_compl_tendsto_zero hS_meas)
  have hφ_hd1 : ∀ t ∈ U, HasDerivAt φ (deriv φ t) t := fun t ht =>
    (hφ t ht).differentiableAt.hasDerivAt
  have hφ_hd2 : ∀ t ∈ U, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t ht =>
    (hφ t ht).deriv.differentiableAt.hasDerivAt
  -- For a.e. `t ∈ S`, `c_dag t = deriv φ t`!
  have hae_dag_eq : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ S → c_dag t = deriv φ t ∧ ¬ HasApproxLinearExpAt c_dag t := by
    filter_upwards [hc, hd_S] with t ⟨hc_der, hc_noexp⟩ ht_dens htS
    refine ⟨?_, hc_noexp⟩
    have hdiff0 : HasApproxDerivAt (fun s => c_fn s - φ s) 0 t :=
      hasApproxDerivAt_zero_of_density_one
        (by rw [heq t htS, sub_self])
        (fun s hs => by rw [heq s hs, sub_self])
        (ht_dens htS)
    have hφ_ap : HasApproxDerivAt φ (deriv φ t) t := by
      intro ε hε
      have hsmall : ∀ᶠ s in 𝓝 t, |φ s - φ t - deriv φ t * (s - t)| ≤ (ε / 2) * |s - t| := by
        have hd := (hφ_hd1 t (hSU htS)).hasFDerivAt.isLittleO.bound (half_pos hε)
        filter_upwards [hd] with s hs
        simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using hs
      rw [Metric.eventually_nhds_iff] at hsmall
      obtain ⟨δ, hδ_pos, hδ⟩ := hsmall
      have hempty : ∀ᶠ r : ℝ in 𝓝[>] 0,
          (volume { s ∈ Icc (t - r) (t + r) |
            ε * |s - t| < |φ s - φ t - deriv φ t * (s - t)| }).toReal / (2 * r) = 0 := by
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hδ_pos))]
          with r (_hr_pos : 0 < r) hr_lt
        have hset0 : { s ∈ Icc (t - r) (t + r) |
            ε * |s - t| < |φ s - φ t - deriv φ t * (s - t)| } = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr fun s hs => ?_
          have hdist : dist s t < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hs.1.1, hs.1.2]
          nlinarith [hδ hdist, abs_nonneg (s - t), hs.2]
        rw [hset0, measure_empty, ENNReal.toReal_zero, zero_div]
      exact tendsto_const_nhds.congr' (hempty.mono fun _ h => h.symm)
    -- `c_fn = (c_fn - φ) + φ`, so `HasApproxDerivAt c_fn (0 + deriv φ t) t`!
    have hc_phi : HasApproxDerivAt c_fn (deriv φ t) t := by
      intro ε hε
      have hsum0 : Tendsto (fun r : ℝ =>
          (volume { s ∈ Icc (t - r) (t + r) |
            (ε / 2) * |s - t| < |(c_fn s - φ s) - (c_fn t - φ t) - 0 * (s - t)| }).toReal /
            (2 * r) +
          (volume { s ∈ Icc (t - r) (t + r) |
            (ε / 2) * |s - t| < |φ s - φ t - deriv φ t * (s - t)| }).toReal /
            (2 * r)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hdiff0 (ε / 2) (half_pos hε)).add (hφ_ap (ε / 2) (half_pos hε))
      refine squeeze_zero' ?_ ?_ hsum0
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact div_nonneg ENNReal.toReal_nonneg (by linarith)
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        let A₁ := { s ∈ Icc (t - r) (t + r) |
          (ε / 2) * |s - t| < |(c_fn s - φ s) - (c_fn t - φ t) - 0 * (s - t)| }
        let A₂ := { s ∈ Icc (t - r) (t + r) |
          (ε / 2) * |s - t| < |φ s - φ t - deriv φ t * (s - t)| }
        have hsub : { s ∈ Icc (t - r) (t + r) |
            ε * |s - t| < |c_fn s - c_fn t - deriv φ t * (s - t)| } ⊆ A₁ ∪ A₂ := by
          intro s hs
          by_contra hnot
          have h1 : |(c_fn s - φ s) - (c_fn t - φ t) - 0 * (s - t)| ≤ (ε / 2) * |s - t| :=
            not_lt.mp fun hg => hnot (Or.inl ⟨hs.1, hg⟩)
          have h2 : |φ s - φ t - deriv φ t * (s - t)| ≤ (ε / 2) * |s - t| :=
            not_lt.mp fun hg => hnot (Or.inr ⟨hs.1, hg⟩)
          have htri : |c_fn s - c_fn t - deriv φ t * (s - t)| ≤ ε * |s - t| := by
            calc |c_fn s - c_fn t - deriv φ t * (s - t)|
                = |((c_fn s - φ s) - (c_fn t - φ t) - 0 * (s - t)) +
                    (φ s - φ t - deriv φ t * (s - t))| := by ring_nf
              _ ≤ |(c_fn s - φ s) - (c_fn t - φ t) - 0 * (s - t)| +
                    |φ s - φ t - deriv φ t * (s - t)| := abs_add_le _ _
              _ ≤ ε * |s - t| := by linarith
          exact not_lt_of_ge htri hs.2
        have hf1 : volume A₁ ≠ ⊤ :=
          ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
            (measure_mono fun _ h => h.1)
        have hf2 : volume A₂ ≠ ⊤ :=
          ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
            (measure_mono fun _ h => h.1)
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        calc (volume { s ∈ Icc (t - r) (t + r) |
                ε * |s - t| < |c_fn s - c_fn t - deriv φ t * (s - t)| }).toReal
            ≤ (volume (A₁ ∪ A₂)).toReal :=
              ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩)
                (measure_union_le A₁ A₂)) (measure_mono hsub)
          _ ≤ (volume A₁ + volume A₂).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (measure_union_le A₁ A₂)
          _ = (volume A₁).toReal + (volume A₂).toReal := ENNReal.toReal_add hf1 hf2
    exact hc_der.unique hc_phi
  -- Form the measurable set `S₁ = { t ∈ S | c_dag t = deriv φ t }` (`volume S₁ = volume S > 0`)!
  let S₁ : Set ℝ := { t ∈ S | c_dag t = deriv φ t }
  have hS₁_meas : MeasurableSet S₁ := by
    have hd_cont : Continuous (U.domRestrict (deriv φ)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (fun t ht => (hφ t ht).deriv.continuousAt.continuousWithinAt)
    have hsub_meas : MeasurableSet { x : U | c_dag x.val = deriv φ x.val } :=
      measurableSet_eq_fun (hc_dag_meas.comp measurable_subtypeVal) hd_cont.measurable
    have himg : MeasurableSet ((Subtype.val : U → ℝ) '' { x : U | c_dag x.val = deriv φ x.val }) :=
      (MeasurableEmbedding.subtypeVal _hU.measurableSet).measurableSet_image.mpr hsub_meas
    have heq_S₁ : S₁ = S ∩ ((Subtype.val : U → ℝ) '' { x : U | c_dag x.val = deriv φ x.val }) := by
      ext t
      constructor
      · rintro ⟨htS, hEq⟩
        exact ⟨htS, ⟨t, hSU htS⟩, hEq, rfl⟩
      · rintro ⟨htS, ⟨_, _⟩, hEq, rfl⟩
        exact ⟨htS, hEq⟩
    rw [heq_S₁]
    exact hS_meas.inter himg
  have hS_diff_null : volume (S \ S₁) = 0 := by
    refine measure_mono_null (fun t ht => ?_) hae_dag_eq
    intro hgood
    exact ht.2 ⟨ht.1, (hgood ht.1).1⟩
  have hS₁_pos : 0 < volume S₁ := by
    have hcov : S ⊆ S₁ ∪ (S \ S₁) := fun t ht =>
      by_cases (fun h : t ∈ S₁ => Or.inl h) (fun h => Or.inr ⟨ht, h⟩)
    have hle : volume S ≤ volume S₁ + volume (S \ S₁) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [hS_diff_null, add_zero] at hle
    exact lt_of_lt_of_le hS_pos hle
  have hd_S₁ : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ S₁ →
      Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₁)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) :=
    (ae_restrict_iff' hS₁_meas).mp (ae_rel_compl_tendsto_zero hS₁_meas)
  -- Pick `t₀ ∈ S₁` satisfying `hd_S₁` and `¬ HasApproxLinearExpAt c_dag t₀`!
  have hae_comb : ∀ᵐ t ∂(volume : Measure ℝ),
      (t ∈ S → c_dag t = deriv φ t ∧ ¬ HasApproxLinearExpAt c_dag t) ∧
      (t ∈ S₁ → Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₁)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0)) :=
    hae_dag_eq.and hd_S₁
  have hpos_good : 0 < volume (S₁ ∩ { t | (t ∈ S → c_dag t = deriv φ t ∧ ¬ HasApproxLinearExpAt c_dag t) ∧
      (t ∈ S₁ → Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₁)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0)) }) := by
    set E_good := { t | (t ∈ S → c_dag t = deriv φ t ∧ ¬ HasApproxLinearExpAt c_dag t) ∧
      (t ∈ S₁ → Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₁)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0)) }
    have hcov : S₁ ⊆ (S₁ ∩ E_good) ∪ E_goodᶜ := fun t ht =>
      by_cases (fun h : t ∈ E_good => Or.inl ⟨ht, h⟩) (fun h => Or.inr h)
    have hle : volume S₁ ≤ volume (S₁ ∩ E_good) + volume E_goodᶜ :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hc0 : volume E_goodᶜ = 0 := hae_comb
    rw [hc0, add_zero] at hle
    exact lt_of_lt_of_le hS₁_pos hle
  obtain ⟨t₀, ht₀_S₁, ht₀_good⟩ := nonempty_of_measure_ne_zero hpos_good.ne'
  have ht₀_noexp : ¬ HasApproxLinearExpAt c_dag t₀ := (ht₀_good.1 ht₀_S₁.1).2
  have ht₀_dens := ht₀_good.2 ht₀_S₁
  apply ht₀_noexp
  -- Show `HasApproxLinearExpAt c_dag t₀` with `c₀ = deriv φ t₀`, `c₁ = deriv (deriv φ) t₀`!
  refine ⟨deriv φ t₀, deriv (deriv φ) t₀, fun ε hε => ?_⟩
  have hsmall : ∀ᶠ s in 𝓝 t₀,
      |deriv φ s - deriv φ t₀ - deriv (deriv φ) t₀ * (s - t₀)| ≤ ε * |s - t₀| := by
    have hd := (hφ_hd2 t₀ (hSU ht₀_S₁.1)).hasFDerivAt.isLittleO.bound hε
    filter_upwards [hd] with s hs
    simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using hs
  rw [Metric.eventually_nhds_iff] at hsmall
  obtain ⟨δ, hδ_pos, hδ⟩ := hsmall
  refine squeeze_zero' ?_ ?_ ht₀_dens
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hδ_pos))]
      with r (hr : 0 < r) hr_lt
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono Set.sdiff_subset))
      (measure_mono fun s hs => ⟨hs.1, fun hs_S₁ => ?_⟩)
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1.1, hs.1.2]
    have hle := hδ hdist
    rw [← hs_S₁.2] at hle
    exact not_lt_of_ge hle hs.2

/-- A real-analytic function `f` on a connected open interval `Ioo α β` that is not identically
zero on `Ioo α β` has Lebesgue-null zero set `{ t ∈ Ioo α β | f t = 0 }`. -/
lemma analytic_zero_set_null {α β : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo α β))
    (hne : ∃ t₁ ∈ Ioo α β, f t₁ ≠ 0) :
    volume { t ∈ Ioo α β | f t = 0 } = 0 := by
  by_contra hpos_ne
  have hpos : 0 < volume { t ∈ Ioo α β | f t = 0 } := pos_iff_ne_zero.mpr hpos_ne
  set Z := { t ∈ Ioo α β | f t = 0 }
  have hZ_meas : MeasurableSet Z := by
    have hf_cont : Continuous ((Ioo α β).domRestrict f) :=
      continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
    have himg : MeasurableSet ((Subtype.val : Ioo α β → ℝ) '' { x : Ioo α β | f x.val = 0 }) :=
      (MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr
        (hf_cont.measurable (measurableSet_singleton 0))
    have heq_Z : Z = (Subtype.val : Ioo α β → ℝ) '' { x : Ioo α β | f x.val = 0 } := by
      ext t
      constructor
      · rintro ⟨ht, h0⟩; exact ⟨⟨t, ht⟩, h0, rfl⟩
      · rintro ⟨⟨_, ht⟩, h0, rfl⟩; exact ⟨ht, h0⟩
    rwa [heq_Z]
  have hd_Z : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Z →
      Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ Z)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) :=
    (ae_restrict_iff' hZ_meas).mp (ae_rel_compl_tendsto_zero hZ_meas)
  have hpos_inter : 0 < volume (Z ∩ { t | t ∈ Z →
      Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ Z)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) }) := by
    set E_d := { t | t ∈ Z →
      Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ Z)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) }
    have hcov : Z ⊆ (Z ∩ E_d) ∪ E_dᶜ := fun t ht =>
      by_cases (fun h : t ∈ E_d => Or.inl ⟨ht, h⟩) (fun h => Or.inr h)
    have hle : volume Z ≤ volume (Z ∩ E_d) + volume E_dᶜ :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hc0 : volume E_dᶜ = 0 := hd_Z
    rw [hc0, add_zero] at hle
    exact lt_of_lt_of_le hpos hle
  obtain ⟨x₀, hx₀_Z, hx₀_d⟩ := nonempty_of_measure_ne_zero hpos_inter.ne'
  have hdens := hx₀_d hx₀_Z
  -- `x₀ ∈ Ioo α β` is a non-isolated zero (`∃ᶠ x in 𝓝[≠] x₀, f x = 0`)!
  have hfreq : ∃ᶠ x in 𝓝[≠] x₀, f x = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, hx₀_W, hW_sub⟩ := hV
    obtain ⟨δ, hδ_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀_W
    have hev := hdens.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ_pos)
    have hpos_r : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr_pos, hr_lt_half, hr_lt_δ⟩ := (hpos_r.and (hev.and hsmall)).exists
    change 0 < r at hr_pos
    -- `volume ((Icc (x₀ - r) (x₀ + r) ∩ Z) \ {x₀}) > 0`
    set I_r := Icc (x₀ - r) (x₀ + r)
    have hIr_vol : (volume I_r).toReal = 2 * r := by
      dsimp [I_r]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hcomp_lt : (volume (I_r \ Z)).toReal < r := by
      have hne : 2 * r ≠ 0 := by linarith
      have hmul := mul_lt_mul_of_pos_right hr_lt_half (by linarith : 0 < 2 * r)
      rw [div_mul_cancel₀ _ hne] at hmul
      linarith
    have hIZ_pos : volume ((I_r ∩ Z) \ {x₀}) ≠ 0 := by
      intro h0
      have hcov : I_r ⊆ ((I_r ∩ Z) \ {x₀}) ∪ {x₀} ∪ (I_r \ Z) := by
        intro x hx
        by_cases hxZ : x ∈ Z
        · by_cases hxx : x = x₀
          · exact Or.inl (Or.inr hxx)
          · exact Or.inl (Or.inl ⟨⟨hx, hxZ⟩, hxx⟩)
        · exact Or.inr ⟨hx, hxZ⟩
      have hle : volume I_r ≤ volume ((I_r ∩ Z) \ {x₀}) + volume ({x₀} : Set ℝ) + volume (I_r \ Z) := by
        calc volume I_r ≤ volume (((I_r ∩ Z) \ {x₀}) ∪ {x₀}) + volume (I_r \ Z) :=
              (measure_mono hcov).trans (measure_union_le _ _)
          _ ≤ volume ((I_r ∩ Z) \ {x₀}) + volume ({x₀} : Set ℝ) + volume (I_r \ Z) :=
              add_le_add (measure_union_le _ _) le_rfl
      rw [h0, Real.volume_singleton, add_zero, zero_add] at hle
      have htr := ENNReal.toReal_mono
        (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono Set.sdiff_subset)) hle
      rw [hIr_vol] at htr
      linarith
    obtain ⟨x, ⟨hx_Ir, hx_Z⟩, hx_ne⟩ := nonempty_of_measure_ne_zero hIZ_pos
    have hx_ball : x ∈ ball x₀ δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx_Ir.1, hx_Ir.2]
    exact ⟨x, hW_sub ⟨hball_W hx_ball, hx_ne⟩, hx_Z.2⟩
  have hzero_all := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo hx₀_Z.1 hfreq
  obtain ⟨t₁, ht₁_mem, ht₁_ne⟩ := hne
  exact ht₁_ne (hzero_all ht₁_mem)

/-- **`R27` Proof L63: Degree-`≤ 2` analytic polynomial non-relation derived directly from
`HasApproxDerivAt c_fn (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t` a.e.** -/
theorem quad_nonrelation_of_no_approxLinearExp {c_fn c_dag : ℝ → ℝ}
    (hc_meas : Measurable c_fn) (hc_dag_meas : Measurable c_dag)
    (hc : ∀ᵐ t ∂(volume : Measure ℝ),
      HasApproxDerivAt c_fn (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t)
    {α β : ℝ} {S : Set ℝ} {a₀ a₁ a₂ : ℝ → ℝ}
    (_hαβ : α < β) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioo α β) (hS_pos : 0 < volume S)
    (ha₀ : AnalyticOnNhd ℝ a₀ (Ioo α β))
    (ha₁ : AnalyticOnNhd ℝ a₁ (Ioo α β))
    (ha₂ : AnalyticOnNhd ℝ a₂ (Ioo α β))
    (hrel : ∀ t ∈ S, a₂ t * (c_fn t) ^ 2 + a₁ t * c_fn t + a₀ t = 0) :
    ∀ t ∈ Ioo α β, a₂ t = 0 ∧ a₁ t = 0 ∧ a₀ t = 0 := by
  by_cases ha₂_all : ∀ t ∈ Ioo α β, a₂ t = 0
  · by_cases ha₁_all : ∀ t ∈ Ioo α β, a₁ t = 0
    · -- Both `a₂` and `a₁` vanish on `Ioo α β`, so `a₀ = 0` on `S` (`volume S > 0`)!
      have ha₀_all : ∀ t ∈ Ioo α β, a₀ t = 0 := by
        by_contra hnot
        push Not at hnot
        have hnull := analytic_zero_set_null ha₀ hnot
        have hsub : S ⊆ { t ∈ Ioo α β | a₀ t = 0 } := fun t ht => by
          refine ⟨hS_sub ht, ?_⟩
          have hr := hrel t ht
          rw [ha₂_all t (hS_sub ht), ha₁_all t (hS_sub ht)] at hr
          linarith
        exact hS_pos.ne' (measure_mono_null hsub hnull)
      exact fun t ht => ⟨ha₂_all t ht, ha₁_all t ht, ha₀_all t ht⟩
    · -- `a₂ ≡ 0` and `a₁ ≢ 0` on `Ioo α β`
      push Not at ha₁_all
      have hZ₁_null := analytic_zero_set_null ha₁ ha₁_all
      let U₁ : Set ℝ := { t ∈ Ioo α β | a₁ t ≠ 0 }
      have hU₁_open : IsOpen U₁ :=
        ha₁.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
      let S₁ : Set ℝ := S ∩ U₁
      have hS₁_meas : MeasurableSet S₁ := hS_meas.inter hU₁_open.measurableSet
      have hS₁_pos : 0 < volume S₁ := by
        have hcov : S ⊆ S₁ ∪ { t ∈ Ioo α β | a₁ t = 0 } := fun t ht => by
          by_cases h0 : a₁ t = 0
          · exact Or.inr ⟨hS_sub ht, h0⟩
          · exact Or.inl ⟨ht, hS_sub ht, h0⟩
        have hle : volume S ≤ volume S₁ + volume { t ∈ Ioo α β | a₁ t = 0 } :=
          (measure_mono hcov).trans (measure_union_le _ _)
        rw [hZ₁_null, add_zero] at hle
        exact lt_of_lt_of_le hS_pos hle
      have hφ_ana : AnalyticOnNhd ℝ (fun t => -a₀ t / a₁ t) U₁ :=
        fun t ht => (ha₀ t ht.1).neg.div (ha₁ t ht.1) ht.2
      have hφ_eq : ∀ t ∈ S₁, c_fn t = -a₀ t / a₁ t := by
        intro t ⟨htS, _htI, ht1⟩
        have hr := hrel t htS
        rw [ha₂_all t (hS_sub htS), zero_mul, zero_add] at hr
        rw [eq_div_iff ht1]
        linarith
      exact False.elim (not_analytic_eq_on_pos_vol hU₁_open Set.inter_subset_right
        hS₁_meas hS₁_pos hφ_ana hc_dag_meas hc hφ_eq)
  · -- `a₂ ≢ 0` on `Ioo α β`
    push Not at ha₂_all
    have hZ₂_null := analytic_zero_set_null ha₂ ha₂_all
    let Δ : ℝ → ℝ := fun t => (a₁ t) ^ 2 - 4 * a₂ t * a₀ t
    have hΔ_ana : AnalyticOnNhd ℝ Δ (Ioo α β) :=
      fun t ht => ((ha₁ t ht).pow 2).sub ((analyticAt_const.mul (ha₂ t ht)).mul (ha₀ t ht))
    by_cases hΔ_all : ∀ t ∈ Ioo α β, Δ t = 0
    · let U₂ : Set ℝ := { t ∈ Ioo α β | a₂ t ≠ 0 }
      have hU₂_open : IsOpen U₂ :=
        ha₂.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
      let S₂ : Set ℝ := S ∩ U₂
      have hS₂_meas : MeasurableSet S₂ := hS_meas.inter hU₂_open.measurableSet
      have hS₂_pos : 0 < volume S₂ := by
        have hcov : S ⊆ S₂ ∪ { t ∈ Ioo α β | a₂ t = 0 } := fun t ht => by
          by_cases h0 : a₂ t = 0
          · exact Or.inr ⟨hS_sub ht, h0⟩
          · exact Or.inl ⟨ht, hS_sub ht, h0⟩
        have hle : volume S ≤ volume S₂ + volume { t ∈ Ioo α β | a₂ t = 0 } :=
          (measure_mono hcov).trans (measure_union_le _ _)
        rw [hZ₂_null, add_zero] at hle
        exact lt_of_lt_of_le hS_pos hle
      have hφ_ana : AnalyticOnNhd ℝ (fun t => -a₁ t / (2 * a₂ t)) U₂ :=
        fun t ht => (ha₁ t ht.1).neg.div (analyticAt_const.mul (ha₂ t ht.1))
          (mul_ne_zero two_ne_zero ht.2)
      have hφ_eq : ∀ t ∈ S₂, c_fn t = -a₁ t / (2 * a₂ t) := by
        intro t ⟨htS, htI, ht2⟩
        have hr := hrel t htS
        have hsq : (2 * a₂ t * c_fn t + a₁ t) ^ 2 = Δ t := by
          dsimp [Δ]; linear_combination 4 * a₂ t * hr
        rw [hΔ_all t htI] at hsq
        have hlin : 2 * a₂ t * c_fn t + a₁ t = 0 := sq_eq_zero_iff.mp hsq
        rw [eq_div_iff (mul_ne_zero two_ne_zero ht2)]
        linarith
      exact False.elim (not_analytic_eq_on_pos_vol hU₂_open Set.inter_subset_right
        hS₂_meas hS₂_pos hφ_ana hc_dag_meas hc hφ_eq)
    · -- Neither `a₂` nor `Δ` vanishes identically on `Ioo α β`!
      push Not at hΔ_all
      have hZΔ_null := analytic_zero_set_null hΔ_ana hΔ_all
      let U₃ : Set ℝ := { t ∈ Ioo α β | a₂ t ≠ 0 } ∩ { t ∈ Ioo α β | 0 < Δ t }
      have hU₃_open : IsOpen U₃ :=
        (ha₂.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton).inter
          (hΔ_ana.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi)
      let S₃ : Set ℝ := S ∩ U₃
      have hS₃_meas : MeasurableSet S₃ := hS_meas.inter hU₃_open.measurableSet
      have hS₃_pos : 0 < volume S₃ := by
        have hcov : S ⊆ S₃ ∪ ({ t ∈ Ioo α β | a₂ t = 0 } ∪ { t ∈ Ioo α β | Δ t = 0 }) := by
          intro t ht
          have hr := hrel t ht
          have hΔ_nn : 0 ≤ Δ t := by
            have hsq : (2 * a₂ t * c_fn t + a₁ t) ^ 2 = Δ t := by
              dsimp [Δ]; linear_combination 4 * a₂ t * hr
            rw [← hsq]; exact sq_nonneg _
          by_cases h2 : a₂ t = 0
          · exact Or.inr (Or.inl ⟨hS_sub ht, h2⟩)
          · by_cases h0 : Δ t = 0
            · exact Or.inr (Or.inr ⟨hS_sub ht, h0⟩)
            · exact Or.inl ⟨ht, ⟨hS_sub ht, h2⟩, ⟨hS_sub ht, lt_of_le_of_ne hΔ_nn (Ne.symm h0)⟩⟩
        have hnull_u : volume ({ t ∈ Ioo α β | a₂ t = 0 } ∪ { t ∈ Ioo α β | Δ t = 0 }) = 0 :=
          measure_union_null hZ₂_null hZΔ_null
        have hle : volume S ≤
            volume S₃ + volume ({ t ∈ Ioo α β | a₂ t = 0 } ∪ { t ∈ Ioo α β | Δ t = 0 }) :=
          (measure_mono hcov).trans (measure_union_le _ _)
        rw [hnull_u, add_zero] at hle
        exact lt_of_lt_of_le hS_pos hle
      -- Analytic square root `sqrtΔ t = Real.exp ((1 / 2) * Real.log (Δ t))` on `U₃`!
      have hsqrt_ana : AnalyticOnNhd ℝ (fun t => Real.sqrt (Δ t)) U₃ := by
        intro t ht
        have hΔ_pos : 0 < Δ t := ht.2.2
        have hloc_eq : (fun s => Real.sqrt (Δ s)) =ᶠ[𝓝 t]
            (fun s => Real.exp ((1 / 2 : ℝ) * Real.log (Δ s))) := by
          filter_upwards [hU₃_open.mem_nhds ht] with s hs
          have hs_pos : 0 < Δ s := hs.2.2
          refine (Real.sqrt_eq_iff_mul_self_eq hs_pos.le (Real.exp_nonneg _)).mpr ?_
          rw [← Real.exp_add]
          have : (1 / 2 : ℝ) * Real.log (Δ s) + (1 / 2 : ℝ) * Real.log (Δ s) =
              Real.log (Δ s) := by ring
          rw [this, Real.exp_log hs_pos]
        have hexp_ana : AnalyticAt ℝ (fun s => Real.exp ((1 / 2 : ℝ) * Real.log (Δ s))) t :=
          analyticAt_rexp.comp
            (analyticAt_const.mul ((analyticAt_log hΔ_pos).comp (hΔ_ana t ht.1.1)))
        exact hexp_ana.congr hloc_eq.symm
      let φ_plus : ℝ → ℝ := fun t => (-a₁ t + Real.sqrt (Δ t)) / (2 * a₂ t)
      let φ_minus : ℝ → ℝ := fun t => (-a₁ t - Real.sqrt (Δ t)) / (2 * a₂ t)
      have hφp_ana : AnalyticOnNhd ℝ φ_plus U₃ := fun t ht =>
        ((ha₁ t ht.1.1).neg.add (hsqrt_ana t ht)).div
          (analyticAt_const.mul (ha₂ t ht.1.1)) (mul_ne_zero two_ne_zero ht.1.2)
      have hφm_ana : AnalyticOnNhd ℝ φ_minus U₃ := fun t ht =>
        ((ha₁ t ht.1.1).neg.sub (hsqrt_ana t ht)).div
          (analyticAt_const.mul (ha₂ t ht.1.1)) (mul_ne_zero two_ne_zero ht.1.2)
      let S_plus : Set ℝ := { t ∈ S₃ | c_fn t = φ_plus t }
      let S_minus : Set ℝ := { t ∈ S₃ | c_fn t = φ_minus t }
      have hSp_meas : MeasurableSet S_plus := by
        have hp_cont : Continuous (U₃.domRestrict φ_plus) :=
          continuousOn_iff_continuous_domRestrict.mp hφp_ana.continuousOn
        have himg : MeasurableSet ((Subtype.val : U₃ → ℝ) '' { x : U₃ | c_fn x.val = φ_plus x.val }) :=
          (MeasurableEmbedding.subtypeVal hU₃_open.measurableSet).measurableSet_image.mpr
            (measurableSet_eq_fun (hc_meas.comp measurable_subtypeVal) hp_cont.measurable)
        have heq_Sp : S_plus = S₃ ∩ ((Subtype.val : U₃ → ℝ) '' { x : U₃ | c_fn x.val = φ_plus x.val }) := by
          ext t
          constructor
          · rintro ⟨ht, hEq⟩; exact ⟨ht, ⟨t, ht.2⟩, hEq, rfl⟩
          · rintro ⟨ht, ⟨_, _⟩, hEq, rfl⟩; exact ⟨ht, hEq⟩
        rw [heq_Sp]
        exact hS₃_meas.inter himg
      have hSm_meas : MeasurableSet S_minus := by
        have hm_cont : Continuous (U₃.domRestrict φ_minus) :=
          continuousOn_iff_continuous_domRestrict.mp hφm_ana.continuousOn
        have himg : MeasurableSet ((Subtype.val : U₃ → ℝ) '' { x : U₃ | c_fn x.val = φ_minus x.val }) :=
          (MeasurableEmbedding.subtypeVal hU₃_open.measurableSet).measurableSet_image.mpr
            (measurableSet_eq_fun (hc_meas.comp measurable_subtypeVal) hm_cont.measurable)
        have heq_Sm : S_minus = S₃ ∩ ((Subtype.val : U₃ → ℝ) '' { x : U₃ | c_fn x.val = φ_minus x.val }) := by
          ext t
          constructor
          · rintro ⟨ht, hEq⟩; exact ⟨ht, ⟨t, ht.2⟩, hEq, rfl⟩
          · rintro ⟨ht, ⟨_, _⟩, hEq, rfl⟩; exact ⟨ht, hEq⟩
        rw [heq_Sm]
        exact hS₃_meas.inter himg
      have hS₃_cov : S₃ ⊆ S_plus ∪ S_minus := by
        intro t ht
        have hr := hrel t ht.1
        have h2_ne : 2 * a₂ t ≠ 0 := mul_ne_zero two_ne_zero ht.2.1.2
        have hΔ_pos : 0 < Δ t := ht.2.2.2
        have hsq : (2 * a₂ t * c_fn t + a₁ t) ^ 2 = (Real.sqrt (Δ t)) ^ 2 := by
          rw [Real.sq_sqrt hΔ_pos.le]
          dsimp [Δ]; linear_combination 4 * a₂ t * hr
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · refine Or.inl ⟨ht, ?_⟩
          dsimp [φ_plus]; rw [eq_div_iff h2_ne]; linarith
        · refine Or.inr ⟨ht, ?_⟩
          dsimp [φ_minus]; rw [eq_div_iff h2_ne]; linarith
      have hsum_pos : 0 < volume S_plus + volume S_minus :=
        lt_of_lt_of_le hS₃_pos ((measure_mono hS₃_cov).trans (measure_union_le _ _))
      by_cases hSp_pos : 0 < volume S_plus
      · exact False.elim (not_analytic_eq_on_pos_vol hU₃_open
          (fun t (h : t ∈ S_plus) => h.1.2) hSp_meas hSp_pos hφp_ana hc_dag_meas hc (fun _ h => h.2))
      · have hSp0 : volume S_plus = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hSp_pos)
        rw [hSp0, zero_add] at hsum_pos
        exact False.elim (not_analytic_eq_on_pos_vol hU₃_open
          (fun t (h : t ∈ S_minus) => h.1.2) hSm_meas hsum_pos hφm_ana hc_dag_meas hc (fun _ h => h.2))

/-! ## 3.2b. `BorelGoodCurve` full-set transfer, non-polynomiality, and Formula (10)
(`R27` Proof L61–73) -/

/-- Explicit `2 × 2` inverse formula valid for all `M : Matrix (Fin 2) (Fin 2) ℝ`
(even when `M.det = 0`, since `(0 : ℝ)⁻¹ = 0`). -/
lemma matrix_fin2_inv_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M⁻¹ = (M.det)⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  by_cases h : M.det = 0
  · have hnu : ¬ IsUnit M.det := by rw [h]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit M hnu, h, inv_zero, zero_smul]
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
    have hadj : M * !![M 1 1, -M 0 1; -M 1 0, M 0 0] = M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    have hmul : M * ((M.det)⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0]) = 1 := by
      rw [Matrix.mul_smul, hadj, smul_smul, inv_mul_cancel₀ h, one_smul]
    have h1 := congrArg (fun X => M⁻¹ * X) hmul
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hu, Matrix.one_mul,
      Matrix.mul_one] using h1.symm

lemma measurable_frameComp {α : Type*} [MeasurableSpace α]
    {B : α → Matrix (Fin 2) (Fin 2) ℝ} {y : α → ℝ × ℝ}
    (hB : ∀ i j : Fin 2, Measurable (fun a => B a i j)) (hy : Measurable y) :
    Measurable (fun a => frameComp (B a) (y a)) := by
  have hdet : Measurable (fun a => (B a).det) := by
    have hrew : (fun a => (B a).det) = (fun a => B a 0 0 * B a 1 1 - B a 0 1 * B a 1 0) :=
      funext fun a => Matrix.det_fin_two (B a)
    rw [hrew]
    exact ((hB 0 0).mul (hB 1 1)).sub ((hB 0 1).mul (hB 1 0))
  have hBy : Measurable (fun a => matApp (B a) (y a)) :=
    (((hB 0 0).mul hy.fst).add ((hB 0 1).mul hy.snd)).prodMk
      (((hB 1 0).mul hy.fst).add ((hB 1 1).mul hy.snd))
  have hnsq : Measurable (fun a => normSq2 (matApp (B a) (y a))) :=
    (hBy.fst.pow_const 2).add (hBy.snd.pow_const 2)
  have heuc : Measurable (fun a => eucComp (matApp (B a) (y a))) :=
    (hBy.snd.div hnsq).prodMk (hBy.fst.neg.div hnsq)
  have hinv : ∀ i j : Fin 2, Measurable (fun a => (B a)⁻¹ i j) := by
    intro i j
    have hrew : (fun a => (B a)⁻¹ i j) =
        (fun a => ((B a).det)⁻¹ * (!![B a 1 1, -B a 0 1; -B a 1 0, B a 0 0] :
          Matrix (Fin 2) (Fin 2) ℝ) i j) := by
      funext a
      rw [matrix_fin2_inv_eq (B a), Matrix.smul_apply, smul_eq_mul]
    rw [hrew]
    refine hdet.inv.mul ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact hB 1 1
    · exact (hB 0 1).neg
    · exact (hB 1 0).neg
    · exact hB 0 0
  unfold frameComp
  exact (((hinv 0 0).mul heuc.fst).add ((hinv 0 1).mul heuc.snd)).prodMk
    (((hinv 1 0).mul heuc.fst).add ((hinv 1 1).mul heuc.snd))

/-- Borel measurability of `{ x | Tendsto (fun n => u n x) atTop (𝓝 (L x)) }` in `ℝ`. -/
lemma measurableSet_tendsto_real {α : Type*} [MeasurableSpace α]
    {u : ℕ → α → ℝ} {L : α → ℝ} (hu : ∀ n, Measurable (u n)) (hL : Measurable L) :
    MeasurableSet { x : α | Tendsto (fun n => u n x) atTop (𝓝 (L x)) } := by
  have heq : { x : α | Tendsto (fun n => u n x) atTop (𝓝 (L x)) } =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n),
        { x : α | |u n x - L x| < (((m + 1 : ℕ) : ℝ))⁻¹ } := by
    ext x
    change Tendsto (fun n => u n x) atTop (𝓝 (L x)) ↔ _
    simp only [mem_iInter, mem_iUnion]
    rw [Metric.tendsto_atTop]
    constructor
    · intro h m
      obtain ⟨N, hN⟩ := h (((m + 1 : ℕ) : ℝ))⁻¹ (by positivity)
      exact ⟨N, fun n hn => by
        show |u n x - L x| < (((m + 1 : ℕ) : ℝ))⁻¹
        simpa only [Real.dist_eq] using hN n hn⟩
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hm_lt : (((m + 1 : ℕ) : ℝ))⁻¹ < ε := by
        rw [← one_div, div_lt_iff₀ (by positivity)]
        have h1 : 1 / ε < ((m + 1 : ℕ) : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
        linarith [(div_lt_iff₀ hε).mp h1]
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact lt_trans (hN n hn) hm_lt⟩
  rw [heq]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((hu n).sub hL).abs measurable_const

/-- Explicit Borel Lyapunov rate recovery from forward growth of `E`. -/
noncomputable def borelChi (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (E : ℝ × ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ =>
    Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) E)) /
      (n : ℝ))

lemma exists_isScheduleRegular_iff_borelChi (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (E Y : ℝ × ℝ) :
    (∃ χ : ℝ, IsScheduleRegular A d z E Y χ) ↔
      IsScheduleRegular A d z E Y (borelChi A d z E) := by
  constructor
  · rintro ⟨χ, hreg⟩
    have hχ : borelChi A d z E = χ := hreg.2.2.1.limUnder_eq
    rwa [hχ]
  · intro h
    exact ⟨borelChi A d z E, h⟩

lemma measurable_borelChi {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fA : α → ℝ} {fz : α → Fin d.period × RadianTorus} {fE : α → ℝ × ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (hE : Measurable fE) :
    Measurable (fun a => borelChi (fA a) d (fz a) (fE a)) := by
  refine measurable_limUnder_complete fun n => ?_
  have hp := hA.prodMk hz
  have hm00 := (measurable_cocycleFwd_entry d n 0 0).comp hp
  have hm01 := (measurable_cocycleFwd_entry d n 0 1).comp hp
  have hm10 := (measurable_cocycleFwd_entry d n 1 0).comp hp
  have hm11 := (measurable_cocycleFwd_entry d n 1 1).comp hp
  have hv := (((hm00.mul hE.fst).add (hm01.mul hE.snd))).prodMk
    (((hm10.mul hE.fst).add (hm11.mul hE.snd)))
  exact (Real.measurable_log.comp (measurable_norm2.comp hv)).div measurable_const

lemma measurableSet_exists_isScheduleRegular {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fA : α → ℝ} {fz : α → Fin d.period × RadianTorus} {fE fY : α → ℝ × ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (hE : Measurable fE) (hY : Measurable fY) :
    MeasurableSet { a : α | ∃ χ : ℝ, IsScheduleRegular (fA a) d (fz a) (fE a) (fY a) χ } := by
  have heq : { a : α | ∃ χ : ℝ, IsScheduleRegular (fA a) d (fz a) (fE a) (fY a) χ } =
      { a : α | IsScheduleRegular (fA a) d (fz a) (fE a) (fY a)
        (borelChi (fA a) d (fz a) (fE a)) } := by
    ext a; exact exists_isScheduleRegular_iff_borelChi _ _ _ _ _
  rw [heq]
  have hχ := measurable_borelChi hA hz hE
  have hp := hA.prodMk hz
  have hrate_f : ∀ fv : α → ℝ × ℝ, Measurable fv → ∀ n : ℕ,
      Measurable (fun a => Real.log (norm2 (matApp
        (cocycleProdGen (scheduleMap (fA a) d) (scheduleDerivMat (fA a) d) (fz a) n) (fv a))) /
          (n : ℝ)) := by
    intro fv hfv n
    have hm00 := (measurable_cocycleFwd_entry d n 0 0).comp hp
    have hm01 := (measurable_cocycleFwd_entry d n 0 1).comp hp
    have hm10 := (measurable_cocycleFwd_entry d n 1 0).comp hp
    have hm11 := (measurable_cocycleFwd_entry d n 1 1).comp hp
    have hv := (((hm00.mul hfv.fst).add (hm01.mul hfv.snd))).prodMk
      (((hm10.mul hfv.fst).add (hm11.mul hfv.snd)))
    exact (Real.measurable_log.comp (measurable_norm2.comp hv)).div measurable_const
  have hrate_b : ∀ fv : α → ℝ × ℝ, Measurable fv → ∀ n : ℕ,
      Measurable (fun a => Real.log (norm2 (matApp
        (cocycleProdGen (scheduleInvMap (fA a) d) (scheduleInvDerivMat (fA a) d) (fz a) n) (fv a))) /
          (n : ℝ)) := by
    intro fv hfv n
    have hm00 := (measurable_cocycleBwd_entry d n 0 0).comp hp
    have hm01 := (measurable_cocycleBwd_entry d n 0 1).comp hp
    have hm10 := (measurable_cocycleBwd_entry d n 1 0).comp hp
    have hm11 := (measurable_cocycleBwd_entry d n 1 1).comp hp
    have hv := (((hm00.mul hfv.fst).add (hm01.mul hfv.snd))).prodMk
      (((hm10.mul hfv.fst).add (hm11.mul hfv.snd)))
    exact (Real.measurable_log.comp (measurable_norm2.comp hv)).div measurable_const
  have h1 : MeasurableSet { a : α | 0 < borelChi (fA a) d (fz a) (fE a) } :=
    measurableSet_lt measurable_const hχ
  have h2 : MeasurableSet { a : α | det2 (fE a) (fY a) ≠ 0 } :=
    (measurableSet_eq_fun ((hE.fst.mul hY.snd).sub (hE.snd.mul hY.fst)) measurable_const).compl
  have h3 := measurableSet_tendsto_real (hrate_f fE hE) hχ
  have h4 := measurableSet_tendsto_real (hrate_f fY hY) hχ.neg
  have h5 := measurableSet_tendsto_real (hrate_b fE hE) hχ.neg
  have h6 := measurableSet_tendsto_real (hrate_b fY hY) hχ
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

lemma measurable_borelCoeffC {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fz : α → Fin d.period × RadianTorus} {fy : α → ℝ × ℝ}
    (hB : ∀ i j : Fin 2, Measurable (fun a => fB a i j))
    (hA : Measurable fA) (hz : Measurable fz) (hy : Measurable fy) :
    Measurable (fun a => borelCoeffC (fB a) (fA a) d (fz a) (fy a)) := by
  refine measurable_limUnder_complete fun n => ?_
  have hp := hA.prodMk hz
  have hD := measurable_frameComp hB hy
  have hm00 := (measurable_cocycleBwd_entry d n 0 0).comp hp
  have hm01 := (measurable_cocycleBwd_entry d n 0 1).comp hp
  have hm10 := (measurable_cocycleBwd_entry d n 1 0).comp hp
  have hm11 := (measurable_cocycleBwd_entry d n 1 1).comp hp
  have hvn := (((hm00.mul hD.fst).add (hm01.mul hD.snd))).prodMk
    (((hm10.mul hD.fst).add (hm11.mul hD.snd)))
  have hwn := (((hm00.mul hy.fst).add (hm01.mul hy.snd))).prodMk
    (((hm10.mul hy.fst).add (hm11.mul hy.snd)))
  have hnum := (hvn.fst.mul hwn.fst).add (hvn.snd.mul hwn.snd)
  have hden := (hwn.fst.pow_const 2).add (hwn.snd.pow_const 2)
  exact (hnum.div hden).neg

lemma measurable_borelExpandingE {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fz : α → Fin d.period × RadianTorus} {fy : α → ℝ × ℝ}
    (hB : ∀ i j : Fin 2, Measurable (fun a => fB a i j))
    (hA : Measurable fA) (hz : Measurable fz) (hy : Measurable fy) :
    Measurable (fun a => borelExpandingE (fB a) (fA a) d (fz a) (fy a)) :=
  (measurable_frameComp hB hy).add ((measurable_borelCoeffC hB hA hz hy).smul hy)

lemma measurable_radianLiftProj : Measurable radianLiftProj := by
  have hcoe : Continuous (fun x : ℝ => (x : RadianCircle)) :=
    AddCircle.continuous_mk' (2 * Real.pi)
  exact (hcoe.measurable.comp measurable_fst).prodMk (hcoe.measurable.comp measurable_snd)

lemma measurable_borelGammaDeriv {α : Type*} [MeasurableSpace α]
    {fA : α → ℝ} {fz fY : α → ℝ × ℝ} {ft : α → ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (hY : Measurable fY) (ht : Measurable ft)
    (d : SineSchedule) (i₀ i : ℤ) :
    Measurable (fun a => borelGammaDeriv (fA a) d i₀ (fz a) (fY a) i (ft a)) := by
  have h1 : Measurable (fun p : α × ℝ =>
      borelGamma (fA p.1) d i₀ (fz p.1) (fY p.1) i p.2) :=
    measurable_borelGamma (hA.comp measurable_fst) (hz.comp measurable_fst)
      (hY.comp measurable_fst) measurable_snd d i₀ i
  have h2 := measurable_borelDerivVec
    (g := fun a s => borelGamma (fA a) d i₀ (fz a) (fY a) i s) h1
  have h3 := h2.comp ((measurable_id : Measurable (id : α → α)).prodMk ht)
  simpa only [borelGammaDeriv, Function.comp_def, id_eq] using h3

lemma measurable_borelGammaDeriv2 {α : Type*} [MeasurableSpace α]
    {fA : α → ℝ} {fz fY : α → ℝ × ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (hY : Measurable fY)
    (d : SineSchedule) (i₀ : ℤ) :
    Measurable (fun a => borelGammaDeriv2 (fA a) d i₀ (fz a) (fY a)) := by
  have hΓ : Measurable (fun p : α × ℝ =>
      borelGamma (fA p.1) d i₀ (fz p.1) (fY p.1) 0 p.2) :=
    measurable_borelGamma (hA.comp measurable_fst) (hz.comp measurable_fst)
      (hY.comp measurable_fst) measurable_snd d i₀ 0
  have hid0 : Measurable (fun a : α => (a, (0 : ℝ))) :=
    (measurable_id : Measurable (id : α → α)).prodMk measurable_const
  have h1 := (measurable_borelIterDeriv
    (g := fun a s => (borelGamma (fA a) d i₀ (fz a) (fY a) 0 s).1) hΓ.fst 2).comp hid0
  have h2 := (measurable_borelIterDeriv
    (g := fun a s => (borelGamma (fA a) d i₀ (fz a) (fY a) 0 s).2) hΓ.snd 2).comp hid0
  exact h1.prodMk h2

lemma measurable_borelCurveCoeffC {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fz₀ fY : α → ℝ × ℝ} {ft : α → ℝ}
    (hB : ∀ u v : Fin 2, Measurable (fun a => fB a u v))
    (hA : Measurable fA) (hz₀ : Measurable fz₀) (hY : Measurable fY) (ht : Measurable ft)
    (i₀ : Fin d.period) :
    Measurable (fun a => borelCurveCoeffC (fB a) (fA a) d i₀ (fz₀ a) (fY a) (ft a)) := by
  have hΓ := measurable_borelGamma hA hz₀ hY ht d i₀.val 0
  have hy := measurable_borelGammaDeriv hA hz₀ hY ht d i₀.val 0
  have hzc : Measurable (fun a => (i₀, radianLiftProj (borelGamma (fA a) d i₀.val (fz₀ a) (fY a) 0 (ft a)))) :=
    (measurable_const : Measurable fun _ : α => i₀).prodMk (measurable_radianLiftProj.comp hΓ)
  exact measurable_borelCoeffC hB hA hzc hy

lemma measurable_borelCurveE {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fz₀ fY : α → ℝ × ℝ} {ft : α → ℝ}
    (hB : ∀ u v : Fin 2, Measurable (fun a => fB a u v))
    (hA : Measurable fA) (hz₀ : Measurable fz₀) (hY : Measurable fY) (ht : Measurable ft)
    (i₀ : Fin d.period) :
    Measurable (fun a => borelCurveE (fB a) (fA a) d i₀ (fz₀ a) (fY a) (ft a)) := by
  have hΓ := measurable_borelGamma hA hz₀ hY ht d i₀.val 0
  have hy := measurable_borelGammaDeriv hA hz₀ hY ht d i₀.val 0
  have hzc : Measurable (fun a => (i₀, radianLiftProj (borelGamma (fA a) d i₀.val (fz₀ a) (fY a) 0 (ft a)))) :=
    (measurable_const : Measurable fun _ : α => i₀).prodMk (measurable_radianLiftProj.comp hΓ)
  exact measurable_borelExpandingE hB hA hzc hy

lemma measurable_borelShearStep {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fz₀ fY : α → ℝ × ℝ} {ft : α → ℝ}
    (hB : ∀ u v : Fin 2, Measurable (fun a => fB a u v))
    (hA : Measurable fA) (hz₀ : Measurable fz₀) (hY : Measurable fY) (ht : Measurable ft)
    (i₀ : ℤ) (m : ℕ) :
    Measurable (fun a => borelShearStep (fB a) (fA a) d i₀ (fz₀ a) (fY a) m (ft a)) := by
  have hdet : Measurable (fun a => (fB a).det) := by
    have hrew : (fun a => (fB a).det) = (fun a => fB a 0 0 * fB a 1 1 - fB a 0 1 * fB a 1 0) :=
      funext fun a => Matrix.det_fin_two (fB a)
    rw [hrew]
    exact ((hB 0 0).mul (hB 1 1)).sub ((hB 0 1).mul (hB 1 0))
  have hy_m := measurable_borelGammaDeriv hA hz₀ hY ht d i₀ (m : ℤ)
  have hy_m1 := measurable_borelGammaDeriv hA hz₀ hY ht d i₀ ((m : ℤ) + 1)
  have hD_m := measurable_frameComp hB hy_m
  have hD_m1 := measurable_frameComp hB hy_m1
  have hΓ_m := measurable_borelGamma hA hz₀ hY ht d i₀ (m : ℤ)
  have hMD : Measurable (fun a =>
      matApp (scheduleLiftDeriv (fA a) d (i₀ + (m : ℤ))
        (borelGamma (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a)))
        (borelCompSeq (fB a) (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a))) := by
    have hc : Measurable (fun a =>
        2 + fA a * d.entry (i₀ + (m : ℤ)).natAbs *
          Real.cos (borelGamma (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a)).1) :=
      measurable_const.add ((hA.mul measurable_const).mul
        (Real.continuous_cos.measurable.comp hΓ_m.fst))
    have hfst := (hc.mul hD_m.fst).sub hD_m.snd
    have hrew : (fun a =>
        matApp (scheduleLiftDeriv (fA a) d (i₀ + (m : ℤ))
          (borelGamma (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a)))
          (borelCompSeq (fB a) (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a))) =
        (fun a =>
          ((2 + fA a * d.entry (i₀ + (m : ℤ)).natAbs *
              Real.cos (borelGamma (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a)).1) *
            (frameComp (fB a) (borelGammaDeriv (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a))).1 -
            (frameComp (fB a) (borelGammaDeriv (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a))).2,
           (frameComp (fB a) (borelGammaDeriv (fA a) d i₀ (fz₀ a) (fY a) (m : ℤ) (ft a))).1)) := by
      funext a
      simp [scheduleLiftDeriv, borelCompSeq, matApp]; ring
    rw [hrew]
    exact hfst.prodMk hD_m.fst
  exact hdet.mul ((hD_m1.fst.mul hMD.snd).sub (hD_m1.snd.mul hMD.fst))

lemma measurable_borelShearSeries {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fz₀ fY : α → ℝ × ℝ} {ft : α → ℝ}
    (hB : ∀ u v : Fin 2, Measurable (fun a => fB a u v))
    (hA : Measurable fA) (hz₀ : Measurable fz₀) (hY : Measurable fY) (ht : Measurable ft)
    (i₀ : ℤ) :
    Measurable (fun a => borelShearSeries (fB a) (fA a) d i₀ (fz₀ a) (fY a) (ft a)) := by
  refine measurable_limUnder_complete fun M => ?_
  refine Finset.measurable_sum (Finset.range M) fun m _ => ?_
  have hstep := measurable_borelShearStep (d := d) hB hA hz₀ hY ht i₀ m
  have hstep_p : Measurable (fun p : α × ℝ =>
      borelShearStep (fB p.1) (fA p.1) d i₀ (fz₀ p.1) (fY p.1) m p.2) :=
    measurable_borelShearStep (d := d) (fun u v => (hB u v).comp measurable_fst)
      (hA.comp measurable_fst) (hz₀.comp measurable_fst) (hY.comp measurable_fst)
      measurable_snd i₀ m
  have hid0 : Measurable (fun a : α => (a, (0 : ℝ))) :=
    (measurable_id : Measurable (id : α → α)).prodMk measurable_const
  have htay : Measurable (fun a =>
      borelTay4 (borelShearStep (fB a) (fA a) d i₀ (fz₀ a) (fY a) m) (ft a)) := by
    refine Finset.measurable_sum (Finset.range 5) fun k _ => ?_
    have hk := (measurable_borelIterDeriv
      (g := fun a s => borelShearStep (fB a) (fA a) d i₀ (fz₀ a) (fY a) m s) hstep_p k).comp hid0
    exact (hk.div measurable_const).mul (ht.pow_const k)
  exact hstep.sub htay

lemma measurable_borelProfile {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fz₀ fY : α → ℝ × ℝ} {ft : α → ℝ}
    (hB : ∀ u v : Fin 2, Measurable (fun a => fB a u v))
    (hA : Measurable fA) (hz₀ : Measurable fz₀) (hY : Measurable fY) (ht : Measurable ft)
    (i₀ : Fin d.period) :
    Measurable (fun a => borelProfile (fB a) (fA a) d i₀ (fz₀ a) (fY a) (ft a)) :=
  (measurable_borelCurveCoeffC hB hA hz₀ hY ht i₀).add
    (measurable_borelShearSeries hB hA hz₀ hY ht i₀.val)

lemma measurable_borelVStar {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fA : α → ℝ} {fz : α → Fin d.period × RadianTorus} {fE fY : α → ℝ × ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (hE : Measurable fE) (hY : Measurable fY) :
    Measurable (fun a => borelVStar (fA a) d (fz a) (fE a) (fY a)) := by
  have hp := hA.prodMk hz
  have hcE : Measurable (fun a => -limUnder atTop (fun N : ℕ =>
      ∑ j ∈ Finset.range N,
        let z_j := (scheduleMap (fA a) d)^[j] (fz a)
        let b_j : ℝ × ℝ := (fA a * d.entry z_j.1.val * sineRad z_j.2.1, 0)
        let Y_j1 := matApp (cocycleProdGen (scheduleMap (fA a) d)
          (scheduleDerivMat (fA a) d) (fz a) (j + 1)) (fY a)
        det2 b_j Y_j1)) := by
    refine (measurable_limUnder_complete fun N => ?_).neg
    refine Finset.measurable_sum (Finset.range N) fun j _ => ?_
    have hit := (measurable_iterate_uncurry (f := fun A z => scheduleMap A d z)
      (measurable_scheduleMap_uncurry d) j).comp hp
    have hentry := (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp hit.fst
    have hbj1 := (hA.mul hentry).mul (continuous_sineRad.measurable.comp hit.snd.fst)
    have hm10 := (measurable_cocycleFwd_entry d (j + 1) 1 0).comp hp
    have hm11 := (measurable_cocycleFwd_entry d (j + 1) 1 1).comp hp
    have hY2 := (hm10.mul hY.fst).add (hm11.mul hY.snd)
    have hrew : (fun a => det2 (fA a * d.entry (((scheduleMap (fA a) d)^[j] (fz a)).1.val) *
        sineRad (((scheduleMap (fA a) d)^[j] (fz a)).2.1), 0)
        (matApp (cocycleProdGen (scheduleMap (fA a) d) (scheduleDerivMat (fA a) d) (fz a) (j + 1))
          (fY a))) =
        (fun a => (fA a * d.entry (((scheduleMap (fA a) d)^[j] (fz a)).1.val) *
          sineRad (((scheduleMap (fA a) d)^[j] (fz a)).2.1)) *
          (cocycleProdGen (scheduleMap (fA a) d) (scheduleDerivMat (fA a) d) (fz a) (j + 1) 1 0 *
            (fY a).1 +
           cocycleProdGen (scheduleMap (fA a) d) (scheduleDerivMat (fA a) d) (fz a) (j + 1) 1 1 *
            (fY a).2)) := by
      funext a; simp [det2, matApp]
    rw [hrew]
    exact hbj1.mul hY2
  have hcY : Measurable (fun a => limUnder atTop (fun N : ℕ =>
      ∑ k ∈ Finset.range N,
        let z_bk1 := (scheduleInvMap (fA a) d)^[k + 1] (fz a)
        let b_bk1 : ℝ × ℝ := (fA a * d.entry z_bk1.1.val * sineRad z_bk1.2.1, 0)
        let E_bk := matApp (cocycleProdGen (scheduleInvMap (fA a) d)
          (scheduleInvDerivMat (fA a) d) (fz a) k) (fE a)
        det2 E_bk b_bk1)) := by
    refine measurable_limUnder_complete fun N => ?_
    refine Finset.measurable_sum (Finset.range N) fun k _ => ?_
    have hit := (measurable_iterate_uncurry (f := fun A z => scheduleInvMap A d z)
      (measurable_scheduleInvMap_uncurry d) (k + 1)).comp hp
    have hentry := (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp hit.fst
    have hbk1 := (hA.mul hentry).mul (continuous_sineRad.measurable.comp hit.snd.fst)
    have hm10 := (measurable_cocycleBwd_entry d k 1 0).comp hp
    have hm11 := (measurable_cocycleBwd_entry d k 1 1).comp hp
    have hE2 := (hm10.mul hE.fst).add (hm11.mul hE.snd)
    have hrew : (fun a => det2
        (matApp (cocycleProdGen (scheduleInvMap (fA a) d) (scheduleInvDerivMat (fA a) d) (fz a) k)
          (fE a))
        (fA a * d.entry (((scheduleInvMap (fA a) d)^[k + 1] (fz a)).1.val) *
          sineRad (((scheduleInvMap (fA a) d)^[k + 1] (fz a)).2.1), 0)) =
        (fun a => -((cocycleProdGen (scheduleInvMap (fA a) d) (scheduleInvDerivMat (fA a) d)
            (fz a) k 1 0 * (fE a).1 +
          cocycleProdGen (scheduleInvMap (fA a) d) (scheduleInvDerivMat (fA a) d)
            (fz a) k 1 1 * (fE a).2) *
          (fA a * d.entry (((scheduleInvMap (fA a) d)^[k + 1] (fz a)).1.val) *
            sineRad (((scheduleInvMap (fA a) d)^[k + 1] (fz a)).2.1)))) := by
      funext a; simp [det2, matApp]
    rw [hrew]
    exact (hE2.mul hbk1).neg
  exact (hcE.smul hE).add (hcY.smul hY)

/-- At regular data, `borelShearSeries` and `borelProfile` agree identically with `curveShearSeries`
and `B.det * det2 (curveCompSeq B C 0 t) E_t + curveShearSeries B C t`. -/
lemma borelShearSeries_eq_of_regular {B : Matrix (Fin 2) (Fin 2) ℝ} {A : ℝ} {d : SineSchedule}
    {i₀ : Fin d.period} {z₀ E Y : ℝ × ℝ} {χ : ℝ}
    (hR23 : RegularProfilesProp) (hA : 0 < A) (hB : B.det ≠ 0)
    (hbr : B.det * det2 E Y = 1)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ)
    (C : CanonicalStableCurve A d i₀.val z₀ E Y B.det) :
    (∀ (i : ℤ) (t : ℝ), borelGammaDeriv A d i₀.val z₀ Y i t = deriv (C.Γ i) t) ∧
    (∀ (i : ℤ) (t : ℝ), borelCompSeq B A d i₀.val z₀ Y i t = curveCompSeq B C i t) ∧
    (∀ t : ℝ, borelShearSeries B A d i₀.val z₀ Y t = curveShearSeries B C t) := by
  have hΓ_eq := (borelGamma_eq_of_regular hR23 hA hB hbr hreg).2 C
  have hy_eq : ∀ (i : ℤ) (t : ℝ), borelGammaDeriv A d i₀.val z₀ Y i t = deriv (C.Γ i) t := by
    intro i t
    unfold borelGammaDeriv
    have hfun : borelGamma A d i₀.val z₀ Y i = C.Γ i := funext (hΓ_eq i)
    rw [hfun]
    exact borelDerivVec_eq_of_hasDerivAt ((C.analytic i t trivial).differentiableAt.hasDerivAt)
  have hD_eq : ∀ (i : ℤ) (t : ℝ), borelCompSeq B A d i₀.val z₀ Y i t = curveCompSeq B C i t := by
    intro i t
    unfold borelCompSeq curveCompSeq
    rw [hy_eq i t]
  have hstep_eq : ∀ (m : ℕ) (t : ℝ),
      borelShearStep B A d i₀.val z₀ Y m t = curveShearStep B C m t := by
    intro m t
    unfold borelShearStep curveShearStep
    rw [hD_eq ((m : ℤ) + 1) t, hD_eq (m : ℤ) t, hΓ_eq (m : ℤ) t]
  obtain ⟨⟨C₀, hC₀_sum, _hC₀_ana⟩, hC_uniq, _, _⟩ :=
    (hR23.1 d A B hA hB).1 (i₀, radianLiftProj z₀) z₀ E Y χ rfl hreg hbr
  have hC_eq_C₀ : ∀ i : ℤ, C.Γ i = C₀.Γ i := fun i => funext (hC_uniq C C₀ i)
  have hstep_ana : ∀ m : ℕ, AnalyticOnNhd ℝ (curveShearStep B C m) univ := by
    intro m t _
    have hy_ne : ∀ j : ℤ, deriv (C.Γ j) t ≠ 0 := by
      intro j
      -- `deriv (C.Γ 0) t ≠ 0` by `hC₀_sum` (`C.Γ = C₀.Γ`), and `scheduleLiftDeriv` is invertible!
      let D := mkRegularOrbitData hB hbr hreg
      have hCD : ∀ s : ℝ, C.Γ j s = D.Γ j s := by
        intro s
        have h1 := (borelGamma_eq_of_regular hR23 hA hB hbr hreg).2 C j s
        have h2 := (borelGamma_eq_of_regular hR23 hA hB hbr hreg).1 j (s : ℂ)
        rw [← h1]
        unfold borelGamma
        rw [h2]
        rfl
      have hfun_j : C.Γ j = D.Γ j := funext hCD
      rw [hfun_j]
      -- If `deriv (D.Γ j) t = 0`, stepping forward/backward to `0` contradicts `D.deriv_Γ_ne_zero t`!
      intro h0
      have h0_C : deriv (D.Γ_C j) (t : ℂ) = 0 := by
        rw [← D.toC2_deriv_Γ j t, h0]; simp [SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2]
      have hstep_z : ∀ l : ℤ, deriv (D.Γ_C l) (t : ℂ) = 0 ↔ deriv (D.Γ_C (l + 1)) (t : ℂ) = 0 := by
        intro l
        have hdl := (D.differentiable_Γ_C l (t : ℂ)).hasDerivAt
        have hds := SmallParameterStandardMap.Rigidity.CanonicalCurve.hasDerivAt_comp_sineStepC D.K_seq l hdl
        have hf : D.Γ_C (l + 1) = fun w =>
            SmallParameterStandardMap.Rigidity.CanonicalCurve.sineStepC D.K_seq l (D.Γ_C l w) :=
          funext (D.Γ_C_step l)
        rw [hf, hds.deriv, SmallParameterStandardMap.Rigidity.CanonicalCurve.sineDerivAppC_eq_zero_iff]
      have h0_zero : deriv (D.Γ_C 0) (t : ℂ) = 0 := by
        cases j with
        | ofNat k =>
            have hk : ∀ n : ℕ, deriv (D.Γ_C (n : ℤ)) (t : ℂ) = 0 →
                deriv (D.Γ_C 0) (t : ℂ) = 0 := by
              intro n; induction n with
              | zero => exact id
              | succ n ih =>
                  intro hn1
                  have hc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
                  rw [hc] at hn1
                  exact ih ((hstep_z (n : ℤ)).mpr hn1)
            exact hk k h0_C
        | negSucc k =>
            have hk : ∀ n : ℕ, deriv (D.Γ_C (-(n : ℤ))) (t : ℂ) = 0 →
                deriv (D.Γ_C 0) (t : ℂ) = 0 := by
              intro n; induction n with
              | zero => simp
              | succ n ih =>
                  intro hn1
                  have hc : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
                  have hnext := (hstep_z (-((n + 1 : ℕ) : ℤ))).mp hn1
                  rw [hc] at hnext
                  exact ih hnext
            have hc : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
            rw [hc] at h0_C
            exact hk (k + 1) h0_C
      have hreal0 : deriv (D.Γ 0) t = 0 := by
        rw [D.deriv_Γ_eq_re2 0 t, h0_zero]; simp [SmallParameterStandardMap.Rigidity.CanonicalCurve.re2]
      exact D.deriv_Γ_ne_zero t hreal0
    -- Now `curveCompSeq B C j` is real-analytic at `t` because `deriv (C.Γ j)` is analytic and `≠ 0`!
    have hcomp_ana : ∀ j : ℤ, AnalyticAt ℝ (curveCompSeq B C j) t := by
      intro j
      have hy_an : AnalyticAt ℝ (deriv (C.Γ j)) t := (C.analytic j t trivial).deriv
      have hBy_ne : matApp B (deriv (C.Γ j) t) ≠ 0 := by
        intro h0
        have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
        have hm : matApp (B⁻¹ * B) (deriv (C.Γ j) t) = matApp B⁻¹ (matApp B (deriv (C.Γ j) t)) :=
          matApp_mul_eq _ _ _
        rw [Matrix.nonsing_inv_mul B hu, matApp_one_eq, h0] at hm
        apply hy_ne j
        rw [hm]; simp [matApp]
      have hnsq_pos : 0 < normSq2 (matApp B (deriv (C.Γ j) t)) := by
        unfold normSq2
        by_cases h1 : (matApp B (deriv (C.Γ j) t)).1 = 0
        · have h2 : (matApp B (deriv (C.Γ j) t)).2 ≠ 0 := fun h2 => hBy_ne (Prod.ext h1 h2)
          linarith [sq_pos_of_ne_zero h2, sq_nonneg (matApp B (deriv (C.Γ j) t)).1]
        · linarith [sq_pos_of_ne_zero h1, sq_nonneg (matApp B (deriv (C.Γ j) t)).2]
      let L_B : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        ((B 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((B 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      let L_Binv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        ((B⁻¹ 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B⁻¹ 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((B⁻¹ 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B⁻¹ 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hBy_an : AnalyticAt ℝ (fun s => matApp B (deriv (C.Γ j) s)) t := by
        have hf : (fun s => matApp B (deriv (C.Γ j) s)) = (fun s => L_B (deriv (C.Γ j) s)) := by
          funext s; ext <;> simp [matApp, L_B]
        rw [hf]; exact (L_B.analyticAt _).comp hy_an
      have hBy1 : AnalyticAt ℝ (fun s => (matApp B (deriv (C.Γ j) s)).1) t :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hBy_an
      have hBy2 : AnalyticAt ℝ (fun s => (matApp B (deriv (C.Γ j) s)).2) t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hBy_an
      have hnsq_an : AnalyticAt ℝ (fun s => normSq2 (matApp B (deriv (C.Γ j) s))) t :=
        (hBy1.pow 2).add (hBy2.pow 2)
      have heuc_an : AnalyticAt ℝ (fun s => eucComp (matApp B (deriv (C.Γ j) s))) t :=
        (hBy2.div hnsq_an hnsq_pos.ne').prod (hBy1.neg.div hnsq_an hnsq_pos.ne')
      have hf2 : curveCompSeq B C j = fun s => L_Binv (eucComp (matApp B (deriv (C.Γ j) s))) := by
        funext s; ext <;> simp [curveCompSeq, frameComp, matApp, L_Binv]
      rw [hf2]
      exact (L_Binv.analyticAt _).comp heuc_an
    have hD_m := hcomp_ana (m : ℤ)
    have hD_m1 := hcomp_ana ((m : ℤ) + 1)
    have hΓ_m : AnalyticAt ℝ (C.Γ (m : ℤ)) t := C.analytic (m : ℤ) t trivial
    have hΓ_m1 : AnalyticAt ℝ (fun s => (C.Γ (m : ℤ) s).1) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := C.Γ (m : ℤ)) hΓ_m
    have hcos_an : AnalyticAt ℝ (fun s => Real.cos (C.Γ (m : ℤ) s).1) t := by
      have hcC : AnalyticAt ℂ Complex.cos (((C.Γ (m : ℤ) t).1 : ℝ) : ℂ) :=
        Complex.differentiable_cos.differentiableOn.analyticOnNhd isOpen_univ _ trivial
      have hcR : AnalyticAt ℝ (fun x : ℝ => (Complex.cos (x : ℂ)).re) (C.Γ (m : ℤ) t).1 :=
        (Complex.reCLM.analyticAt _).comp (hcC.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
      have heq_cos : (fun x : ℝ => (Complex.cos (x : ℂ)).re) = Real.cos := by
        funext x; rw [← Complex.ofReal_cos, Complex.ofReal_re]
      rw [heq_cos] at hcR
      exact hcR.comp (f := fun s => (C.Γ (m : ℤ) s).1) hΓ_m1
    have hDm1_1 : AnalyticAt ℝ (fun s => (curveCompSeq B C ((m : ℤ) + 1) s).1) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := curveCompSeq B C ((m : ℤ) + 1)) hD_m1
    have hDm1_2 : AnalyticAt ℝ (fun s => (curveCompSeq B C ((m : ℤ) + 1) s).2) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := curveCompSeq B C ((m : ℤ) + 1)) hD_m1
    have hDm_1 : AnalyticAt ℝ (fun s => (curveCompSeq B C (m : ℤ) s).1) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := curveCompSeq B C (m : ℤ)) hD_m
    have hDm_2 : AnalyticAt ℝ (fun s => (curveCompSeq B C (m : ℤ) s).2) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := curveCompSeq B C (m : ℤ)) hD_m
    have hMD_1 : AnalyticAt ℝ (fun s =>
        (2 + A * d.entry (i₀.val + (m : ℤ)).natAbs * Real.cos (C.Γ (m : ℤ) s).1) *
          (curveCompSeq B C (m : ℤ) s).1 - (curveCompSeq B C (m : ℤ) s).2) t :=
      ((analyticAt_const.add (analyticAt_const.mul hcos_an)).mul hDm_1).sub hDm_2
    have hrew_step : curveShearStep B C m = fun s =>
        B.det * ((curveCompSeq B C ((m : ℤ) + 1) s).1 * (curveCompSeq B C (m : ℤ) s).1 -
          (curveCompSeq B C ((m : ℤ) + 1) s).2 *
            ((2 + A * d.entry (i₀.val + (m : ℤ)).natAbs * Real.cos (C.Γ (m : ℤ) s).1) *
              (curveCompSeq B C (m : ℤ) s).1 - (curveCompSeq B C (m : ℤ) s).2)) := by
      funext s; simp only [curveShearStep, scheduleLiftDeriv, det2, matApp, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hrew_step]
    exact analyticAt_const.mul ((hDm1_1.mul hDm_1).sub (hDm1_2.mul hMD_1))
  refine ⟨hy_eq, hD_eq, fun t => ?_⟩
  have htay_eq : ∀ m : ℕ,
      borelTay4 (borelShearStep B A d i₀.val z₀ Y m) t = tay4 (curveShearStep B C m) t := by
    intro m
    have hf : borelShearStep B A d i₀.val z₀ Y m = curveShearStep B C m := funext (hstep_eq m)
    rw [hf]
    unfold borelTay4 tay4
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [borelIterDeriv_eq_iteratedDeriv (hstep_ana m) k 0]
  have hsum_C : Summable (fun m : ℕ => curveShearStep B C m t - tay4 (curveShearStep B C m) t) := by
    have hstep_C₀ : ∀ m : ℕ, curveShearStep B C m = curveShearStep B C₀ m := by
      intro m; funext s
      simp only [curveShearStep, curveCompSeq, hC_eq_C₀]
    simp_rw [hstep_C₀]
    exact (hC₀_sum t).2
  unfold borelShearSeries curveShearSeries
  have hterm_congr : (fun M : ℕ => ∑ m ∈ Finset.range M,
      (borelShearStep B A d i₀.val z₀ Y m t -
        borelTay4 (borelShearStep B A d i₀.val z₀ Y m) t)) =
      (fun M : ℕ => ∑ m ∈ Finset.range M,
        (curveShearStep B C m t - tay4 (curveShearStep B C m) t)) := by
    funext M
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hstep_eq m t, htay_eq m]
  rw [hterm_congr]
  exact hsum_C.hasSum.tendsto_sum_nat.limUnder_eq

/-- Period-translation invariance `(2π m₁, 2π m₂)` of `CanonicalStableCurve`, `curveCompSeq`,
`curveShearSeries`, and `scheduleSignedSecant`. -/
lemma canonicalStableCurve_shift_period {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ z₀' E Y : ℝ × ℝ} {d₀ : ℝ}
    (hproj : radianLiftProj z₀' = radianLiftProj z₀)
    (C : CanonicalStableCurve A d i₀.val z₀ E Y d₀) :
    ∃ (C' : CanonicalStableCurve A d i₀.val z₀' E Y d₀) (k₁ k₂ : ℤ → ℤ),
      (∀ (i : ℤ) (t : ℝ),
        C'.Γ i t = C.Γ i t +
          (((k₁ i : ℤ) : ℝ) * (2 * Real.pi), ((k₂ i : ℤ) : ℝ) * (2 * Real.pi))) ∧
      (∀ (i : ℤ) (t : ℝ), deriv (C'.Γ i) t = deriv (C.Γ i) t) ∧
      (∀ (i : ℤ) (t : ℝ), radianLiftProj (C'.Γ i t) = radianLiftProj (C.Γ i t)) := by
  have hq : ((z₀'.1 : ℝ) : RadianCircle) = (z₀.1 : RadianCircle) := congrArg Prod.fst hproj
  have hp : ((z₀'.2 : ℝ) : RadianCircle) = (z₀.2 : RadianCircle) := congrArg Prod.snd hproj
  obtain ⟨m₁, hm₁⟩ := (QuotientAddGroup.eq_iff_sub_mem).mp hq
  obtain ⟨m₂, hm₂⟩ := (QuotientAddGroup.eq_iff_sub_mem).mp hp
  dsimp only at hm₁ hm₂
  rw [zsmul_eq_mul] at hm₁ hm₂
  have hz1 : z₀'.1 = z₀.1 + (m₁ : ℝ) * (2 * Real.pi) := by linarith
  have hz2 : z₀'.2 = z₀.2 + (m₂ : ℝ) * (2 * Real.pi) := by linarith
  let k₁ : ℤ → ℤ := fun i => m₁ + i * (m₁ - m₂)
  let k₂ : ℤ → ℤ := fun i => m₂ + i * (m₁ - m₂)
  let Δ_orb : ℤ → ℝ × ℝ := fun i =>
    (((k₁ i : ℤ) : ℝ) * (2 * Real.pi), ((k₂ i : ℤ) : ℝ) * (2 * Real.pi))
  have hΔ0 : z₀ + Δ_orb 0 = z₀' := by
    ext
    · dsimp [Δ_orb, k₁]; simp only [zero_mul, add_zero]; exact hz1.symm
    · dsimp [Δ_orb, k₂]; simp only [zero_mul, add_zero]; exact hz2.symm
  have hstep_lift : ∀ (i : ℤ) (w : ℝ × ℝ),
      scheduleLift A d (i₀.val + i) (w + Δ_orb i) =
        scheduleLift A d (i₀.val + i) w + Δ_orb (i + 1) := by
    intro i w
    have hsin : Real.sin (w.1 + ((k₁ i : ℤ) : ℝ) * (2 * Real.pi)) = Real.sin w.1 :=
      (Real.sin_periodic.int_mul (k₁ i)) w.1
    ext
    · dsimp [scheduleLift, Δ_orb, k₁, k₂]
      rw [hsin]; push_cast; ring
    · dsimp [scheduleLift, Δ_orb, k₁, k₂]
      push_cast; ring
  have hiter_eq : ∀ n : ℕ,
      scheduleLiftIter A d i₀.val n z₀' =
        scheduleLiftIter A d i₀.val n z₀ + Δ_orb (n : ℤ) := by
    intro n
    induction n with
    | zero => simpa [scheduleLiftIter] using hΔ0.symm
    | succ n ih =>
        dsimp [scheduleLiftIter]
        rw [ih, hstep_lift (n : ℤ)]
  have hderiv_iter_eq : ∀ n : ℕ,
      scheduleLiftDerivIter A d i₀.val n z₀' =
        scheduleLiftDerivIter A d i₀.val n z₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        dsimp [scheduleLiftDerivIter]
        rw [ih, hiter_eq n]
        congr 1
        dsimp [scheduleLiftDeriv, Δ_orb]
        rw [(Real.cos_periodic.int_mul (k₁ n)) (scheduleLiftIter A d i₀.val n z₀).1]
  let Γ' : ℤ → ℝ → ℝ × ℝ := fun i t => C.Γ i t + Δ_orb i
  have hder_eq : ∀ (i : ℤ) (t : ℝ), deriv (Γ' i) t = deriv (C.Γ i) t := by
    intro i t
    have hd : HasDerivAt (Γ' i) (deriv (C.Γ i) t + 0) t :=
      ((C.analytic i t trivial).differentiableAt.hasDerivAt).add (hasDerivAt_const t (Δ_orb i))
    rw [add_zero] at hd
    exact hd.deriv
  let C' : CanonicalStableCurve A d i₀.val z₀' E Y d₀ :=
    { Γ := Γ'
      analytic := fun i t _ => (C.analytic i t trivial).add analyticAt_const
      base := by dsimp [Γ']; rw [C.base, hΔ0]
      vel0 := by rw [hder_eq 0 0, C.vel0]
      transport := fun i t => by
        dsimp [Γ']
        rw [C.transport i t, hstep_lift i (C.Γ i t)]
      decay := fun t => by
        obtain ⟨c, hc_pos, C_bd, hbd⟩ := C.decay t
        refine ⟨c, hc_pos, C_bd, fun n => ?_⟩
        have hdiff : Γ' n t - scheduleLiftIter A d i₀.val n z₀' =
            C.Γ n t - scheduleLiftIter A d i₀.val n z₀ := by
          dsimp [Γ']; rw [hiter_eq n]; abel
        rw [hdiff]
        exact hbd n
      normalization := fun t => by
        refine (C.normalization t).congr fun n => ?_
        have hdiff : Γ' n t - scheduleLiftIter A d i₀.val n z₀' =
            C.Γ n t - scheduleLiftIter A d i₀.val n z₀ := by
          dsimp [Γ']; rw [hiter_eq n]; abel
        rw [hderiv_iter_eq n, hdiff] }
  refine ⟨C', k₁, k₂, fun _ _ => rfl, hder_eq, fun i t => ?_⟩
  dsimp [C', Γ', radianLiftProj, Δ_orb]
  have hcoe_int : ∀ (x : ℝ) (k : ℤ),
      ((x + (k : ℝ) * (2 * Real.pi) : ℝ) : RadianCircle) = (x : RadianCircle) := by
    intro x k
    apply (QuotientAddGroup.eq_iff_sub_mem).mpr
    refine ⟨k, ?_⟩
    dsimp only
    rw [zsmul_eq_mul]; ring
  exact Prod.ext (hcoe_int _ _) (hcoe_int _ _)

/-- Approximate derivatives are invariant under `=ᵐ[volume]` modification when the basepoint
values agree (`f₁ x = f₂ x`). -/
lemma hasApproxDerivAt_congr_ae {f₁ f₂ : ℝ → ℝ} {d x : ℝ}
    (hae : f₁ =ᵐ[volume] f₂) (hx : f₁ x = f₂ x) :
    HasApproxDerivAt f₁ d x ↔ HasApproxDerivAt f₂ d x := by
  have haux : ∀ {g₁ g₂ : ℝ → ℝ}, g₁ =ᵐ[volume] g₂ → g₁ x = g₂ x →
      HasApproxDerivAt g₁ d x → HasApproxDerivAt g₂ d x := by
    intro g₁ g₂ h12 hx12 hg₁ ε hε
    have hnull : volume { t : ℝ | g₁ t ≠ g₂ t } = 0 := h12
    refine (hg₁ ε hε).congr fun r => ?_
    congr 2
    have hle1 : volume { t ∈ Icc (x - r) (x + r) |
        ε * |t - x| < |g₂ t - g₂ x - d * (t - x)| } ≤
        volume { t ∈ Icc (x - r) (x + r) |
          ε * |t - x| < |g₁ t - g₁ x - d * (t - x)| } := by
      have hsub : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g₂ t - g₂ x - d * (t - x)| } ⊆
          { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g₁ t - g₁ x - d * (t - x)| } ∪
            { t : ℝ | g₁ t ≠ g₂ t } := by
        intro t ht
        by_cases hEq : g₁ t = g₂ t
        · refine Or.inl ⟨ht.1, ?_⟩
          rw [hEq, hx12]; exact ht.2
        · exact Or.inr hEq
      calc volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g₂ t - g₂ x - d * (t - x)| }
          ≤ volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g₁ t - g₁ x - d * (t - x)| } +
              volume { t : ℝ | g₁ t ≠ g₂ t } :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = _ := by rw [hnull, add_zero]
    have hle2 : volume { t ∈ Icc (x - r) (x + r) |
        ε * |t - x| < |g₁ t - g₁ x - d * (t - x)| } ≤
        volume { t ∈ Icc (x - r) (x + r) |
          ε * |t - x| < |g₂ t - g₂ x - d * (t - x)| } := by
      have hsub : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g₁ t - g₁ x - d * (t - x)| } ⊆
          { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g₂ t - g₂ x - d * (t - x)| } ∪
            { t : ℝ | g₁ t ≠ g₂ t } := by
        intro t ht
        by_cases hEq : g₁ t = g₂ t
        · refine Or.inl ⟨ht.1, ?_⟩
          rw [← hEq, ← hx12]; exact ht.2
        · exact Or.inr hEq
      calc volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g₁ t - g₁ x - d * (t - x)| }
          ≤ volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g₂ t - g₂ x - d * (t - x)| } +
              volume { t : ℝ | g₁ t ≠ g₂ t } :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = _ := by rw [hnull, add_zero]
    exact le_antisymm hle2 hle1
  exact ⟨haux hae hx, haux hae.symm hx.symm⟩

/-- Joint Borel measurability of `{ p : β × ℝ | HasApproxDerivAt (f p.1) (df p) p.2 }`. -/
lemma measurableSet_hasApproxDerivAt {β : Type*} [MeasurableSpace β]
    {f : β → ℝ → ℝ} {df : β × ℝ → ℝ}
    (hf : Measurable (fun p : β × ℝ => f p.1 p.2)) (hdf : Measurable df) :
    MeasurableSet { p : β × ℝ | HasApproxDerivAt (f p.1) (df p) p.2 } := by
  have heq : { p : β × ℝ | HasApproxDerivAt (f p.1) (df p) p.2 } =
      ⋂ m : ℕ, { p : β × ℝ | Tendsto (fun k : ℕ =>
        (volume (Prod.mk p ⁻¹' { q : (β × ℝ) × ℝ |
          q.1.2 - dyadRad k ≤ q.2 ∧ q.2 ≤ q.1.2 + dyadRad k ∧
            (((m + 1 : ℕ) : ℝ))⁻¹ * |q.2 - q.1.2| <
              |f q.1.1 q.2 - f q.1.1 q.1.2 - df q.1 * (q.2 - q.1.2)| })).toReal /
          (2 * dyadRad k)) atTop (𝓝 0) } := by
    ext p
    change HasApproxDerivAt (f p.1) (df p) p.2 ↔ _
    rw [hasApproxDerivAt_iff_dyadic]
    simp only [mem_iInter]
    refine forall_congr' fun m => ?_
    have hset : ∀ k : ℕ,
        { t : ℝ | t ∈ Icc (p.2 - dyadRad k) (p.2 + dyadRad k) ∧
          (((m + 1 : ℕ) : ℝ))⁻¹ * |t - p.2| < |f p.1 t - f p.1 p.2 - df p * (t - p.2)| } =
        Prod.mk p ⁻¹' { q : (β × ℝ) × ℝ |
          q.1.2 - dyadRad k ≤ q.2 ∧ q.2 ≤ q.1.2 + dyadRad k ∧
            (((m + 1 : ℕ) : ℝ))⁻¹ * |q.2 - q.1.2| <
              |f q.1.1 q.2 - f q.1.1 q.1.2 - df q.1 * (q.2 - q.1.2)| } := by
      intro k; ext t; simp [Icc, and_assoc]
    simp_rw [hset]
    rfl
  rw [heq]
  refine MeasurableSet.iInter fun m => measurableSet_tendsto_real (fun k => ?_) measurable_const
  have hB : MeasurableSet { q : (β × ℝ) × ℝ |
      q.1.2 - dyadRad k ≤ q.2 ∧ q.2 ≤ q.1.2 + dyadRad k ∧
        (((m + 1 : ℕ) : ℝ))⁻¹ * |q.2 - q.1.2| <
          |f q.1.1 q.2 - f q.1.1 q.1.2 - df q.1 * (q.2 - q.1.2)| } := by
    have hq1 : Measurable (Prod.fst : (β × ℝ) × ℝ → β × ℝ) := measurable_fst
    have hq2 : Measurable (Prod.snd : (β × ℝ) × ℝ → ℝ) := measurable_snd
    have hrad : Measurable (fun _ : (β × ℝ) × ℝ => dyadRad k) := measurable_const
    have hinv : Measurable (fun _ : (β × ℝ) × ℝ => (((m + 1 : ℕ) : ℝ))⁻¹) := measurable_const
    have h1 := measurableSet_le (hq1.snd.sub hrad) hq2
    have h2 := measurableSet_le hq2 (hq1.snd.add hrad)
    have hfs := hf.comp (hq1.fst.prodMk hq2)
    have hfx := hf.comp hq1
    have h3 := measurableSet_lt
      (hinv.mul (hq2.sub hq1.snd).abs)
      ((hfs.sub hfx).sub ((hdf.comp hq1).mul (hq2.sub hq1.snd))).abs
    exact h1.inter (h2.inter h3)
  exact ((measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hB).ennreal_toReal).div
    measurable_const

/-- Joint Borel measurability of `{ p : β × ℝ | HasApproxLinearExpAt (g p.1) p.2 }`. -/
lemma measurableSet_hasApproxLinearExpAt {β : Type*} [MeasurableSpace β]
    {g : β → ℝ → ℝ} (hg : Measurable (fun p : β × ℝ => g p.1 p.2)) :
    MeasurableSet { p : β × ℝ | HasApproxLinearExpAt (g p.1) p.2 } := by
  have hc0 : Measurable (fun p : β × ℝ => borelLinC0 (g p.1) p.2) :=
    measurable_borelDensityLim hg
  have hq1 : Measurable (Prod.fst : (β × ℝ) × ℝ → β × ℝ) := measurable_fst
  have hq2 : Measurable (Prod.snd : (β × ℝ) × ℝ → ℝ) := measurable_snd
  have hc1 : Measurable (fun p : β × ℝ => borelLinC1 (g p.1) p.2) := by
    have hquot : Measurable (fun q : (β × ℝ) × ℝ =>
        (g q.1.1 q.2 - borelLinC0 (g q.1.1) q.1.2) / (q.2 - q.1.2)) :=
      ((hg.comp (hq1.fst.prodMk hq2)).sub (hc0.comp hq1)).div (hq2.sub hq1.snd)
    have hlim := (measurable_borelDensityLim (α := β × ℝ)
      (u := fun p : β × ℝ => fun s => (g p.1 s - borelLinC0 (g p.1) p.2) / (s - p.2))
      hquot).comp ((measurable_id : Measurable (id : β × ℝ → β × ℝ)).prodMk measurable_snd)
    simpa only [borelLinC1, Function.comp_def, id_eq] using hlim
  have heq : { p : β × ℝ | HasApproxLinearExpAt (g p.1) p.2 } =
      ⋂ m : ℕ, { p : β × ℝ | Tendsto (fun k : ℕ =>
        (volume (Prod.mk p ⁻¹' { q : (β × ℝ) × ℝ |
          q.1.2 - dyadRad k ≤ q.2 ∧ q.2 ≤ q.1.2 + dyadRad k ∧
            (((m + 1 : ℕ) : ℝ))⁻¹ * |q.2 - q.1.2| <
              |g q.1.1 q.2 - borelLinC0 (g q.1.1) q.1.2 -
                borelLinC1 (g q.1.1) q.1.2 * (q.2 - q.1.2)| })).toReal /
          (2 * dyadRad k)) atTop (𝓝 0) } := by
    ext p
    change HasApproxLinearExpAt (g p.1) p.2 ↔ _
    have hgb : Measurable (g p.1) :=
      hg.comp ((measurable_const : Measurable fun _ : ℝ => p.1).prodMk measurable_id)
    rw [hasApproxLinearExpAt_iff_dyadic hgb p.2]
    simp only [mem_iInter]
    refine forall_congr' fun m => ?_
    have hset : ∀ k : ℕ,
        { t : ℝ | t ∈ Icc (p.2 - dyadRad k) (p.2 + dyadRad k) ∧
          (((m + 1 : ℕ) : ℝ))⁻¹ * |t - p.2| <
            |g p.1 t - borelLinC0 (g p.1) p.2 - borelLinC1 (g p.1) p.2 * (t - p.2)| } =
        Prod.mk p ⁻¹' { q : (β × ℝ) × ℝ |
          q.1.2 - dyadRad k ≤ q.2 ∧ q.2 ≤ q.1.2 + dyadRad k ∧
            (((m + 1 : ℕ) : ℝ))⁻¹ * |q.2 - q.1.2| <
              |g q.1.1 q.2 - borelLinC0 (g q.1.1) q.1.2 -
                borelLinC1 (g q.1.1) q.1.2 * (q.2 - q.1.2)| } := by
      intro k; ext t; simp [Icc, and_assoc]
    simp_rw [hset]
    rfl
  rw [heq]
  refine MeasurableSet.iInter fun m => measurableSet_tendsto_real (fun k => ?_) measurable_const
  have hB : MeasurableSet { q : (β × ℝ) × ℝ |
      q.1.2 - dyadRad k ≤ q.2 ∧ q.2 ≤ q.1.2 + dyadRad k ∧
        (((m + 1 : ℕ) : ℝ))⁻¹ * |q.2 - q.1.2| <
          |g q.1.1 q.2 - borelLinC0 (g q.1.1) q.1.2 -
            borelLinC1 (g q.1.1) q.1.2 * (q.2 - q.1.2)| } := by
    have hrad : Measurable (fun _ : (β × ℝ) × ℝ => dyadRad k) := measurable_const
    have hinv : Measurable (fun _ : (β × ℝ) × ℝ => (((m + 1 : ℕ) : ℝ))⁻¹) := measurable_const
    have h1 := measurableSet_le (hq1.snd.sub hrad) hq2
    have h2 := measurableSet_le hq2 (hq1.snd.add hrad)
    have hgs := hg.comp (hq1.fst.prodMk hq2)
    have h3 := measurableSet_lt
      (hinv.mul (hq2.sub hq1.snd).abs)
      ((hgs.sub (hc0.comp hq1)).sub ((hc1.comp hq1).mul (hq2.sub hq1.snd))).abs
    exact h1.inter (h2.inter h3)
  exact ((measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hB).ennreal_toReal).div
    measurable_const

lemma measurable_borelApproxDeriv {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → ℝ} (hf : Measurable (fun p : α × ℝ => f p.1 p.2)) :
    Measurable (fun p : α × ℝ => borelApproxDeriv (f p.1) p.2) := by
  have hq1 : Measurable (Prod.fst : (α × ℝ) × ℝ → α × ℝ) := measurable_fst
  have hq2 : Measurable (Prod.snd : (α × ℝ) × ℝ → ℝ) := measurable_snd
  have hq : Measurable (fun q : (α × ℝ) × ℝ =>
      (f q.1.1 q.2 - f q.1.1 q.1.2) / (q.2 - q.1.2)) :=
    ((hf.comp (hq1.fst.prodMk hq2)).sub (hf.comp hq1)).div (hq2.sub hq1.snd)
  have hlim := (measurable_borelDensityLim (α := α × ℝ)
    (u := fun p : α × ℝ => fun s => (f p.1 s - f p.1 p.2) / (s - p.2)) hq).comp
    ((measurable_id : Measurable (id : α × ℝ → α × ℝ)).prodMk measurable_snd)
  simpa only [borelApproxDeriv, Function.comp_def, id_eq] using hlim

/-- **Concrete Borel curve properties (`R27` Proof L61–65)** transferred from fixed-label full sets
to varying labels via `IsCrossingVolumeAC`:
1. Center & full-length argument regularity along the canonical stable curve;
2. Actual approximate continuity of `c` at `0`;
3. Full-length `HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t`;
4. Full-length non-approximate-differentiability of `borelVStar` along the curve. -/
def BorelGoodCurve (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (Y : ℝ × ℝ) : Prop :=
  let z₀ := canonicalRadianLift z.2
  let E := borelExpandingE B A d z Y
  let Γ₀ := borelGamma A d z.1.val z₀ Y 0
  let y_fn := borelGammaDeriv A d z.1.val z₀ Y 0
  let z_c : ℝ → Fin d.period × RadianTorus := fun t => (z.1, radianLiftProj (Γ₀ t))
  let e_fn := borelCurveE B A d z.1 z₀ Y
  let c_fn := borelCurveCoeffC B A d z.1 z₀ Y
  let c_dag := borelApproxDeriv c_fn
  let vstar_fn : ℝ → ℝ × ℝ := fun t => borelVStar A d (z_c t) (B.det • e_fn t) (y_fn t)
  (B.det * det2 E Y = 1 ∧ ∃ χ₀ : ℝ, IsScheduleRegular A d z E Y χ₀) ∧
  (∀ᵐ t ∂(volume : Measure ℝ),
    B.det * det2 (e_fn t) (y_fn t) = 1 ∧
    ∃ χ_t : ℝ, IsScheduleRegular A d (z_c t) (e_fn t) (y_fn t) χ_t) ∧
  HasApproxContAt c_fn 0 ∧
  (∀ᵐ t ∂(volume : Measure ℝ),
    HasApproxDerivAt c_fn (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t) ∧
  (∀ᵐ t ∂(volume : Measure ℝ),
    ¬ (HasApproxDerivAt (fun s => (vstar_fn s).1)
        (borelApproxDeriv (fun s => (vstar_fn s).1) t) t ∧
      HasApproxDerivAt (fun s => (vstar_fn s).2)
        (borelApproxDeriv (fun s => (vstar_fn s).2) t) t))

lemma measurableSet_borelGoodCurve_sheet {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    (i₀ : Fin d.period)
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fqp : α → RadianTorus} {fY : α → ℝ × ℝ}
    (hB : ∀ u v : Fin 2, Measurable (fun a => fB a u v))
    (hA : Measurable fA) (hqp : Measurable fqp) (hY : Measurable fY) :
    MeasurableSet { a : α | BorelGoodCurve (fB a) (fA a) d (i₀, fqp a) (fY a) } := by
  have hdet : Measurable (fun a => (fB a).det) := by
    have hrew : (fun a => (fB a).det) = (fun a => fB a 0 0 * fB a 1 1 - fB a 0 1 * fB a 1 0) :=
      funext fun a => Matrix.det_fin_two (fB a)
    rw [hrew]
    exact ((hB 0 0).mul (hB 1 1)).sub ((hB 0 1).mul (hB 1 0))
  have hz : Measurable (fun a => (i₀, fqp a)) :=
    (measurable_const : Measurable fun _ : α => i₀).prodMk hqp
  have hz₀ : Measurable (fun a => canonicalRadianLift (fqp a)) :=
    measurable_canonicalRadianLift.comp hqp
  have hE := measurable_borelExpandingE hB hA hz hY
  -- Conjunct 1: center regularity
  have hC1 : MeasurableSet { a : α |
      (fB a).det * det2 (borelExpandingE (fB a) (fA a) d (i₀, fqp a) (fY a)) (fY a) = 1 ∧
      ∃ χ₀ : ℝ, IsScheduleRegular (fA a) d (i₀, fqp a)
        (borelExpandingE (fB a) (fA a) d (i₀, fqp a) (fY a)) (fY a) χ₀ } :=
    (measurableSet_eq_fun (hdet.mul ((hE.fst.mul hY.snd).sub (hE.snd.mul hY.fst)))
      measurable_const).inter (measurableSet_exists_isScheduleRegular hA hz hE hY)
  -- Joint measurable functions on `p : α × ℝ`
  have hf_fst : Measurable (Prod.fst : α × ℝ → α) := measurable_fst
  have hB_p : ∀ u v : Fin 2, Measurable (fun p : α × ℝ => fB p.1 u v) :=
    fun u v => (hB u v).comp hf_fst
  have hA_p := hA.comp hf_fst
  have hz₀_p := hz₀.comp hf_fst
  have hY_p := hY.comp hf_fst
  have hdet_p := hdet.comp hf_fst
  have hΓ_p := measurable_borelGamma hA_p hz₀_p hY_p measurable_snd d i₀.val 0
  have hy_p := measurable_borelGammaDeriv hA_p hz₀_p hY_p measurable_snd d i₀.val 0
  have hzc_p : Measurable (fun p : α × ℝ =>
      (i₀, radianLiftProj (borelGamma (fA p.1) d i₀.val (canonicalRadianLift (fqp p.1))
        (fY p.1) 0 p.2))) :=
    (measurable_const : Measurable fun _ : α × ℝ => i₀).prodMk
      (measurable_radianLiftProj.comp hΓ_p)
  have he_p := measurable_borelCurveE hB_p hA_p hz₀_p hY_p measurable_snd i₀
  have hc_p := measurable_borelCurveCoeffC hB_p hA_p hz₀_p hY_p measurable_snd i₀
  -- Conjunct 2: full-length argument regularity
  have hS2_p : MeasurableSet { p : α × ℝ |
      (fB p.1).det * det2 (borelCurveE (fB p.1) (fA p.1) d i₀
        (canonicalRadianLift (fqp p.1)) (fY p.1) p.2)
        (borelGammaDeriv (fA p.1) d i₀.val (canonicalRadianLift (fqp p.1)) (fY p.1) 0 p.2) = 1 ∧
      ∃ χ_t : ℝ, IsScheduleRegular (fA p.1) d
        (i₀, radianLiftProj (borelGamma (fA p.1) d i₀.val
          (canonicalRadianLift (fqp p.1)) (fY p.1) 0 p.2))
        (borelCurveE (fB p.1) (fA p.1) d i₀ (canonicalRadianLift (fqp p.1)) (fY p.1) p.2)
        (borelGammaDeriv (fA p.1) d i₀.val (canonicalRadianLift (fqp p.1)) (fY p.1) 0 p.2)
        χ_t } :=
    (measurableSet_eq_fun (hdet_p.mul ((he_p.fst.mul hy_p.snd).sub (he_p.snd.mul hy_p.fst)))
      measurable_const).inter
      (measurableSet_exists_isScheduleRegular hA_p hzc_p he_p hy_p)
  have hC2 : MeasurableSet { a : α | ∀ᵐ t ∂(volume : Measure ℝ),
      (fB a).det * det2 (borelCurveE (fB a) (fA a) d i₀
        (canonicalRadianLift (fqp a)) (fY a) t)
        (borelGammaDeriv (fA a) d i₀.val (canonicalRadianLift (fqp a)) (fY a) 0 t) = 1 ∧
      ∃ χ_t : ℝ, IsScheduleRegular (fA a) d
        (i₀, radianLiftProj (borelGamma (fA a) d i₀.val
          (canonicalRadianLift (fqp a)) (fY a) 0 t))
        (borelCurveE (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a) t)
        (borelGammaDeriv (fA a) d i₀.val (canonicalRadianLift (fqp a)) (fY a) 0 t)
        χ_t } := by
    have hrew : { a : α | ∀ᵐ t ∂(volume : Measure ℝ),
        (fB a).det * det2 (borelCurveE (fB a) (fA a) d i₀
          (canonicalRadianLift (fqp a)) (fY a) t)
          (borelGammaDeriv (fA a) d i₀.val (canonicalRadianLift (fqp a)) (fY a) 0 t) = 1 ∧
        ∃ χ_t : ℝ, IsScheduleRegular (fA a) d
          (i₀, radianLiftProj (borelGamma (fA a) d i₀.val
            (canonicalRadianLift (fqp a)) (fY a) 0 t))
          (borelCurveE (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a) t)
          (borelGammaDeriv (fA a) d i₀.val (canonicalRadianLift (fqp a)) (fY a) 0 t) χ_t } =
        (fun a : α => (volume : Measure ℝ) (Prod.mk a ⁻¹' { p : α × ℝ |
          (fB p.1).det * det2 (borelCurveE (fB p.1) (fA p.1) d i₀
            (canonicalRadianLift (fqp p.1)) (fY p.1) p.2)
            (borelGammaDeriv (fA p.1) d i₀.val (canonicalRadianLift (fqp p.1)) (fY p.1) 0 p.2) = 1 ∧
          ∃ χ_t : ℝ, IsScheduleRegular (fA p.1) d
            (i₀, radianLiftProj (borelGamma (fA p.1) d i₀.val
              (canonicalRadianLift (fqp p.1)) (fY p.1) 0 p.2))
            (borelCurveE (fB p.1) (fA p.1) d i₀ (canonicalRadianLift (fqp p.1)) (fY p.1) p.2)
            (borelGammaDeriv (fA p.1) d i₀.val (canonicalRadianLift (fqp p.1)) (fY p.1) 0 p.2)
            χ_t }ᶜ)) ⁻¹' {0} := by
      ext a; change (∀ᵐ t ∂(volume : Measure ℝ), _) ↔ (volume : Measure ℝ) _ = 0; exact ae_iff
    rw [hrew]
    exact (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS2_p.compl)
      (measurableSet_singleton 0)
  -- Conjunct 3: `HasApproxContAt c_fn 0`
  have hc0_a := measurable_borelCurveCoeffC hB hA hz₀ hY
    (measurable_const : Measurable fun _ : α => (0 : ℝ)) i₀
  have hC3 : MeasurableSet { a : α | HasApproxContAt
      (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a)) 0 } := by
    have heq : { a : α | HasApproxContAt
        (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a)) 0 } =
        ⋂ m : ℕ, { a : α | Tendsto (fun k : ℕ =>
          (volume (Prod.mk a ⁻¹' { p : α × ℝ |
            0 - dyadRad k ≤ p.2 ∧ p.2 ≤ 0 + dyadRad k ∧
              (((m + 1 : ℕ) : ℝ))⁻¹ <
                |borelCurveCoeffC (fB p.1) (fA p.1) d i₀
                  (canonicalRadianLift (fqp p.1)) (fY p.1) p.2 -
                 borelCurveCoeffC (fB p.1) (fA p.1) d i₀
                  (canonicalRadianLift (fqp p.1)) (fY p.1) 0| })).toReal /
            (2 * dyadRad k)) atTop (𝓝 0) } := by
      ext a
      change HasApproxContAt _ 0 ↔ _
      rw [hasApproxContAt_iff_dyadic]
      simp only [mem_iInter]
      refine forall_congr' fun m => ?_
      have hset : ∀ k : ℕ,
          { t : ℝ | t ∈ Icc (0 - dyadRad k) (0 + dyadRad k) ∧
            (((m + 1 : ℕ) : ℝ))⁻¹ <
              |borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a) t -
                borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a) 0| } =
          Prod.mk a ⁻¹' { p : α × ℝ |
            0 - dyadRad k ≤ p.2 ∧ p.2 ≤ 0 + dyadRad k ∧
              (((m + 1 : ℕ) : ℝ))⁻¹ <
                |borelCurveCoeffC (fB p.1) (fA p.1) d i₀
                  (canonicalRadianLift (fqp p.1)) (fY p.1) p.2 -
                 borelCurveCoeffC (fB p.1) (fA p.1) d i₀
                  (canonicalRadianLift (fqp p.1)) (fY p.1) 0| } := by
        intro k; ext t; simp [Icc, and_assoc]
      simp_rw [hset]
      rfl
    rw [heq]
    refine MeasurableSet.iInter fun m => measurableSet_tendsto_real (fun k => ?_) measurable_const
    have hB_mk : MeasurableSet { p : α × ℝ |
        0 - dyadRad k ≤ p.2 ∧ p.2 ≤ 0 + dyadRad k ∧
          (((m + 1 : ℕ) : ℝ))⁻¹ <
            |borelCurveCoeffC (fB p.1) (fA p.1) d i₀
              (canonicalRadianLift (fqp p.1)) (fY p.1) p.2 -
             borelCurveCoeffC (fB p.1) (fA p.1) d i₀
              (canonicalRadianLift (fqp p.1)) (fY p.1) 0| } :=
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_lt measurable_const (hc_p.sub (hc0_a.comp measurable_fst)).abs))
    exact ((measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hB_mk).ennreal_toReal).div
      measurable_const
  -- Conjunct 4: `∀ᵐ t, HasApproxDerivAt c_fn (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t`
  have hcdag_p := measurable_borelApproxDeriv
    (f := fun a t => borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a) t)
    hc_p
  have hS4_p : MeasurableSet { p : α × ℝ |
      HasApproxDerivAt
        (borelCurveCoeffC (fB p.1) (fA p.1) d i₀ (canonicalRadianLift (fqp p.1)) (fY p.1))
        (borelApproxDeriv
          (borelCurveCoeffC (fB p.1) (fA p.1) d i₀ (canonicalRadianLift (fqp p.1)) (fY p.1)) p.2)
        p.2 ∧
      ¬ HasApproxLinearExpAt
        (borelApproxDeriv
          (borelCurveCoeffC (fB p.1) (fA p.1) d i₀ (canonicalRadianLift (fqp p.1)) (fY p.1)))
        p.2 } :=
    (measurableSet_hasApproxDerivAt
      (f := fun a t => borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a) t)
      hc_p hcdag_p).inter
      (measurableSet_hasApproxLinearExpAt
        (g := fun a t => borelApproxDeriv
          (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a)) t)
        hcdag_p).compl
  have hC4 : MeasurableSet { a : α | ∀ᵐ t ∂(volume : Measure ℝ),
      HasApproxDerivAt
        (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a))
        (borelApproxDeriv
          (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a)) t) t ∧
      ¬ HasApproxLinearExpAt
        (borelApproxDeriv
          (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a))) t } := by
    have hrew : { a : α | ∀ᵐ t ∂(volume : Measure ℝ),
        HasApproxDerivAt
          (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a))
          (borelApproxDeriv
            (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a)) t) t ∧
        ¬ HasApproxLinearExpAt
          (borelApproxDeriv
            (borelCurveCoeffC (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a))) t } =
        (fun a : α => (volume : Measure ℝ) (Prod.mk a ⁻¹' { p : α × ℝ |
          HasApproxDerivAt
            (borelCurveCoeffC (fB p.1) (fA p.1) d i₀ (canonicalRadianLift (fqp p.1)) (fY p.1))
            (borelApproxDeriv
              (borelCurveCoeffC (fB p.1) (fA p.1) d i₀ (canonicalRadianLift (fqp p.1)) (fY p.1))
              p.2) p.2 ∧
          ¬ HasApproxLinearExpAt
            (borelApproxDeriv
              (borelCurveCoeffC (fB p.1) (fA p.1) d i₀ (canonicalRadianLift (fqp p.1)) (fY p.1)))
            p.2 }ᶜ)) ⁻¹' {0} := by
      ext a; change (∀ᵐ t ∂(volume : Measure ℝ), _) ↔ (volume : Measure ℝ) _ = 0; exact ae_iff
    rw [hrew]
    exact (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS4_p.compl)
      (measurableSet_singleton 0)
  -- Conjunct 5: `∀ᵐ t, ¬ (HasApproxDerivAt vstar_1 ... ∧ HasApproxDerivAt vstar_2 ...)`
  let vstar_fn : α → ℝ → ℝ × ℝ := fun a t =>
    borelVStar (fA a) d
      (i₀, radianLiftProj (borelGamma (fA a) d i₀.val (canonicalRadianLift (fqp a)) (fY a) 0 t))
      ((fB a).det • borelCurveE (fB a) (fA a) d i₀ (canonicalRadianLift (fqp a)) (fY a) t)
      (borelGammaDeriv (fA a) d i₀.val (canonicalRadianLift (fqp a)) (fY a) 0 t)
  have hvstar_p : Measurable (fun p : α × ℝ => vstar_fn p.1 p.2) :=
    measurable_borelVStar hA_p hzc_p (hdet_p.smul he_p) hy_p
  have hv1_dag := measurable_borelApproxDeriv (f := fun a s => (vstar_fn a s).1) hvstar_p.fst
  have hv2_dag := measurable_borelApproxDeriv (f := fun a s => (vstar_fn a s).2) hvstar_p.snd
  have hS5_p : MeasurableSet { p : α × ℝ |
      ¬ (HasApproxDerivAt (fun s => (vstar_fn p.1 s).1)
          (borelApproxDeriv (fun s => (vstar_fn p.1 s).1) p.2) p.2 ∧
        HasApproxDerivAt (fun s => (vstar_fn p.1 s).2)
          (borelApproxDeriv (fun s => (vstar_fn p.1 s).2) p.2) p.2) } :=
    ((measurableSet_hasApproxDerivAt (f := fun a s => (vstar_fn a s).1) hvstar_p.fst hv1_dag).inter
      (measurableSet_hasApproxDerivAt (f := fun a s => (vstar_fn a s).2) hvstar_p.snd hv2_dag)).compl
  have hC5 : MeasurableSet { a : α | ∀ᵐ t ∂(volume : Measure ℝ),
      ¬ (HasApproxDerivAt (fun s => (vstar_fn a s).1)
          (borelApproxDeriv (fun s => (vstar_fn a s).1) t) t ∧
        HasApproxDerivAt (fun s => (vstar_fn a s).2)
          (borelApproxDeriv (fun s => (vstar_fn a s).2) t) t) } := by
    have hrew : { a : α | ∀ᵐ t ∂(volume : Measure ℝ),
        ¬ (HasApproxDerivAt (fun s => (vstar_fn a s).1)
            (borelApproxDeriv (fun s => (vstar_fn a s).1) t) t ∧
          HasApproxDerivAt (fun s => (vstar_fn a s).2)
            (borelApproxDeriv (fun s => (vstar_fn a s).2) t) t) } =
        (fun a : α => (volume : Measure ℝ) (Prod.mk a ⁻¹' { p : α × ℝ |
          ¬ (HasApproxDerivAt (fun s => (vstar_fn p.1 s).1)
              (borelApproxDeriv (fun s => (vstar_fn p.1 s).1) p.2) p.2 ∧
            HasApproxDerivAt (fun s => (vstar_fn p.1 s).2)
              (borelApproxDeriv (fun s => (vstar_fn p.1 s).2) p.2) p.2) }ᶜ)) ⁻¹' {0} := by
      ext a; change (∀ᵐ t ∂(volume : Measure ℝ), _) ↔ (volume : Measure ℝ) _ = 0; exact ae_iff
    rw [hrew]
    exact (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS5_p.compl)
      (measurableSet_singleton 0)
  exact hC1.inter (hC2.inter (hC3.inter (hC4.inter hC5)))

/-- Scaling `(E : ℝ × ℝ)` by any nonzero scalar `λ` preserves `IsScheduleRegular`. -/
lemma isScheduleRegular_smul_E {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ lam : ℝ}
    (hlam : lam ≠ 0) (hreg : IsScheduleRegular A d z E Y χ) :
    IsScheduleRegular A d z (lam • E) Y χ := by
  rcases hreg with ⟨hχ, hdet, hEf, hYf, hEb, hYb⟩
  have hnorm_sm : ∀ (c : ℝ) (u : ℝ × ℝ), norm2 (c • u) = |c| * norm2 u := by
    intro c u
    unfold norm2 normSq2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hmat_sm : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (u : ℝ × ℝ),
      matApp M (c • u) = c • matApp M u := by
    intro M c u; ext <;> simp [matApp] <;> ring
  have hlog_shift : ∀ {u : ℕ → ℝ × ℝ} {L : ℝ},
      (∀ᶠ n : ℕ in atTop, norm2 (u n) ≠ 0) →
      Tendsto (fun n : ℕ => Real.log (norm2 (u n)) / (n : ℝ)) atTop (𝓝 L) →
      Tendsto (fun n : ℕ => Real.log (norm2 (lam • u n)) / (n : ℝ)) atTop (𝓝 L) := by
    intro u L hne hu
    have h0 : Tendsto (fun n : ℕ => Real.log |lam| / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := Real.log |lam|)).div_atTop tendsto_natCast_atTop_atTop
    have hsum := h0.add hu
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hne] with n hun
    rw [hnorm_sm, Real.log_mul (abs_ne_zero.mpr hlam) hun, add_div]
  have hEf_ne : ∀ᶠ n : ℕ in atTop,
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) E) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hEf.eventually (lt_mem_nhds (by linarith : χ / 2 < χ))] with n hn hlt h0
    rw [h0, Real.log_zero, zero_div] at hlt
    linarith
  have hEb_ne : ∀ᶠ n : ℕ in atTop,
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E) ≠ 0 := by
    filter_upwards with n h0
    -- `det (M_{-n}) = 1`, so `det2 (M_{-n} E) (M_{-n} Y) = det2 E Y ≠ 0`!
    apply hdet
    have hp : det2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E)
        (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) Y) =
        det2 E Y := by
      clear h0
      induction n with
      | zero => simp [cocycleProdGen, matApp_one_eq]
      | succ m ih =>
          change det2
            (matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[m] z) *
              cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z m) E)
            (matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[m] z) *
              cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z m) Y) = _
          have hpush : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ),
              det2 (matApp M u) (matApp M v) = M.det * det2 u v := fun M u v => by
            rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
          rw [matApp_mul_eq, matApp_mul_eq, hpush, scheduleInvDerivMat_det, one_mul, ih]
    have hv0 : matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E = (0, 0) := by
      set v := matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E
      have hsq : v.1 ^ 2 + v.2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp h0
      exact Prod.ext (by nlinarith) (by nlinarith)
    rw [← hp, hv0]
    simp [det2]
  refine ⟨hχ, ?_, ?_, hYf, ?_, hYb⟩
  · have : det2 (lam • E) Y = lam * det2 E Y := by simp [det2]; ring
    rw [this]; exact mul_ne_zero hlam hdet
  · simp_rw [hmat_sm]; exact hlog_shift hEf_ne hEf
  · simp_rw [hmat_sm]; exact hlog_shift hEb_ne hEb

/-- **Fixed-label full-set theorem (`R27` Proof L61–65)**: for `0 < A`, `A ∉ D_09 ∪ D_24`,
`d ∈ {.constant, .alternating γ}`, and `B.det ≠ 0`, at `(scheduleArea d)`-a.e. `z`,
`BorelGoodCurve B A d z Y` holds simultaneously for EVERY `Y` that admits an `(E, χ)` with
`B.det * det2 E Y = 1` and `IsScheduleRegular A d z E Y χ`. -/
theorem ae_borelGoodCurve_fixed_label {γ : ℝ}
    {D_09 D_24 : Set ℝ}
    (h09 : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ A : ℝ, 0 < A → A ∉ D_09 →
        ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.det ≠ 0 →
          ∀ᵐ z ∂scheduleArea d,
            ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
              radianLiftProj z_lift = z.2 →
              IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
              Nonempty (CanonicalStableCurve A d z.1.val z_lift E Y B.det) ∧
              ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
                ∀ c : ℝ → ℝ, Measurable c →
                  c 0 = B.det * det2 (curveCompSeq B C 0 0) E →
                  (∀ᵐ t ∂(volume : Measure ℝ),
                    ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
                      B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
                      IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t))
                        E_t (deriv (C.Γ 0) t) χ_t ∧
                      c t = B.det * det2 (curveCompSeq B C 0 t) E_t) →
                  HasApproxContAt c 0 ∧
                  ∃ c_dag : ℝ → ℝ, Measurable c_dag ∧
                    ∀ᵐ t ∂(volume : Measure ℝ),
                      HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t)
    (hR23 : RegularProfilesProp)
    (h24 : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ A : ℝ, 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          Measurable V_star ∧
          (∀ (z : Fin d.period × RadianTorus) (E Y : ℝ × ℝ) (χ : ℝ),
            IsScheduleRegular A d z E Y χ →
            V_star (scheduleMap A d z) =
              matApp (scheduleDerivMat A d z) (V_star z) +
                (A * d.entry z.1.val * sineRad z.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ))) ∧
          (∀ᵐ z ∂scheduleArea d,
            ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
              radianLiftProj z_lift = z.2 →
              IsScheduleRegular A d z E Y χ → det2 E Y = 1 →
              ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y 1,
                ∀ᵐ t ∂(volume : Measure ℝ),
                  ¬ ∃ w : ℝ × ℝ,
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 t ∧
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 t))
    {d : SineSchedule} (hd : d = .constant ∨ d = .alternating γ)
    {A : ℝ} (hA : 0 < A) (hA_09 : A ∉ D_09) (hA_24 : A ∉ D_24)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    ∀ᵐ z ∂scheduleArea d,
      ∀ (E Y : ℝ × ℝ) (χ : ℝ),
        IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
        BorelGoodCurve B A d z Y := by
  have hae_09 := h09 d hd A hA hA_09 B hB
  have hae_23 := (hR23.1 d A B hA hB).2 ∅ Set.univ MeasurableSet.empty (measure_empty)
    MeasurableSet.univ (Eventually.of_forall fun _ => by simp)
  obtain ⟨V_star, _hV_meas, hV_rec, hae_24⟩ := h24 d hd A hA hA_24
  filter_upwards [hae_09, hae_23, hae_24] with z hz_09 hz_23 hz_24
  intro E Y χ hreg hbr
  set z₀ := canonicalRadianLift z.2
  have hz₀_proj : radianLiftProj z₀ = z.2 := radianLiftProj_canonicalRadianLift z.2
  have hE_eq : borelExpandingE B A d z Y = E :=
    (borelExpandingE_eq_of_regular hB hreg hbr).2.2
  obtain ⟨⟨C, _, _⟩, _, _, _⟩ := (hR23.1 d A B hA hB).1 z z₀ E Y χ hz₀_proj hreg hbr
  have hreg_z₀ : IsScheduleRegular A d (z.1, radianLiftProj z₀) E Y χ := by
    rwa [hz₀_proj, Prod.mk.eta]
  have hΓ_eq := (borelGamma_eq_of_regular hR23 hA hB hbr hreg_z₀).2 C
  have hsh_eq := borelShearSeries_eq_of_regular hR23 hA hB hbr hreg_z₀ C
  -- Full-length regularity from `hz_23`
  have hae_reg_C := hz_23 z₀ E Y χ hz₀_proj hreg hbr C
  let Γ₀ := borelGamma A d z.1.val z₀ Y 0
  let y_fn := borelGammaDeriv A d z.1.val z₀ Y 0
  let z_c : ℝ → Fin d.period × RadianTorus := fun t => (z.1, radianLiftProj (Γ₀ t))
  let e_fn := borelCurveE B A d z.1 z₀ Y
  let c_fn := borelCurveCoeffC B A d z.1 z₀ Y
  have hΓ₀_eq : ∀ t : ℝ, Γ₀ t = C.Γ 0 t := hΓ_eq 0
  have hy_eq : ∀ t : ℝ, y_fn t = deriv (C.Γ 0) t := hsh_eq.1 0
  have hae_reg_borel : ∀ᵐ t ∂(volume : Measure ℝ),
      B.det * det2 (e_fn t) (y_fn t) = 1 ∧
      ∃ χ_t : ℝ, IsScheduleRegular A d (z_c t) (e_fn t) (y_fn t) χ_t ∧
        c_fn t = B.det * det2 (curveCompSeq B C 0 t) (e_fn t) := by
    filter_upwards [hae_reg_C] with t ⟨_, _, E_t, χ_t, hbr_t, hreg_t⟩
    have hzc_eq : z_c t = (z.1, radianLiftProj (C.Γ 0 t)) := by
      dsimp [z_c]; rw [hΓ₀_eq t]
    have he_eq : e_fn t = E_t := by
      dsimp [e_fn, borelCurveE]
      rw [hΓ_eq 0 t, hsh_eq.1 0 t]
      exact (borelExpandingE_eq_of_regular hB hreg_t hbr_t).2.2
    have hc_eq : c_fn t = B.det * det2 (curveCompSeq B C 0 t) E_t := by
      dsimp [c_fn, borelCurveCoeffC]
      rw [hΓ_eq 0 t, hsh_eq.1 0 t]
      exact (borelExpandingE_eq_of_regular hB hreg_t hbr_t).2.1
    rw [hzc_eq.symm] at hreg_t
    rw [hy_eq t, he_eq]
    exact ⟨hbr_t, χ_t, hreg_t, hc_eq⟩
  -- Measurability & `c 0` value of `c_fn` for `hz_09`
  have hc_meas : Measurable c_fn :=
    measurable_borelCurveCoeffC (fB := fun _ => B) (fA := fun _ => A)
      (fz₀ := fun _ => z₀) (fY := fun _ => Y)
      (fun _ _ => measurable_const) measurable_const
      measurable_const measurable_const measurable_id z.1
  have hc0_val : c_fn 0 = B.det * det2 (curveCompSeq B C 0 0) E := by
    dsimp [c_fn, borelCurveCoeffC]
    rw [hΓ_eq 0 0, C.base, hz₀_proj, Prod.mk.eta, hsh_eq.1 0 0, C.vel0]
    unfold curveCompSeq
    rw [C.vel0]
    exact (borelExpandingE_eq_of_regular hB hreg hbr).2.1
  have h09_app := (hz_09 z₀ E Y χ hz₀_proj hreg hbr).2 C c_fn hc_meas hc0_val
    (hae_reg_borel.mono fun t ⟨hbr_t, χ_t, hreg_t, hc_t⟩ =>
      ⟨e_fn t, χ_t, by rw [← hy_eq t]; exact hbr_t,
        by rw [← hy_eq t]; dsimp [z_c] at hreg_t; rwa [hΓ₀_eq t] at hreg_t, hc_t⟩)
  obtain ⟨hc_cont0, c_dag_09, _hcdag_meas, hae_cdag⟩ := h09_app
  have hae_cdag_borel : ∀ᵐ t ∂(volume : Measure ℝ),
      HasApproxDerivAt c_fn (borelApproxDeriv c_fn t) t ∧
      ¬ HasApproxLinearExpAt (borelApproxDeriv c_fn) t := by
    -- First, `borelApproxDeriv c_fn =ᵐ[volume] c_dag_09`!
    have hcdag_ae_eq : borelApproxDeriv c_fn =ᵐ[volume] c_dag_09 := by
      filter_upwards [hae_cdag] with t ⟨hder, _⟩
      have hb := (exists_hasApproxDerivAt_iff_borel hc_meas t).mp ⟨c_dag_09 t, hder⟩
      exact hb.unique hder
    have hnull_eq : volume { t : ℝ | borelApproxDeriv c_fn t ≠ c_dag_09 t } = 0 := hcdag_ae_eq
    filter_upwards [hae_cdag, hcdag_ae_eq] with t ⟨hder, hnoexp⟩ hEq_t
    refine ⟨by rwa [hEq_t], fun hexp_b => hnoexp ?_⟩
    rcases hexp_b with ⟨a₀, a₁, hlim⟩
    refine ⟨a₀, a₁, fun ε hε => (hlim ε hε).congr fun r => ?_⟩
    congr 2
    have hsub1 : { s ∈ Icc (t - r) (t + r) |
        ε * |s - t| < |c_dag_09 s - a₀ - a₁ * (s - t)| } ⊆
        { s ∈ Icc (t - r) (t + r) |
          ε * |s - t| < |borelApproxDeriv c_fn s - a₀ - a₁ * (s - t)| } ∪
          { s : ℝ | borelApproxDeriv c_fn s ≠ c_dag_09 s } := by
      intro s hs
      by_cases hs_eq : borelApproxDeriv c_fn s = c_dag_09 s
      · refine Or.inl ⟨hs.1, ?_⟩
        have hs2 := hs.2; rwa [← hs_eq] at hs2
      · exact Or.inr hs_eq
    have hsub2 : { s ∈ Icc (t - r) (t + r) |
        ε * |s - t| < |borelApproxDeriv c_fn s - a₀ - a₁ * (s - t)| } ⊆
        { s ∈ Icc (t - r) (t + r) |
          ε * |s - t| < |c_dag_09 s - a₀ - a₁ * (s - t)| } ∪
          { s : ℝ | borelApproxDeriv c_fn s ≠ c_dag_09 s } := by
      intro s hs
      by_cases hs_eq : borelApproxDeriv c_fn s = c_dag_09 s
      · refine Or.inl ⟨hs.1, ?_⟩
        have hs2 := hs.2; rwa [hs_eq] at hs2
      · exact Or.inr hs_eq
    apply le_antisymm
    · calc _ ≤ _ + volume { s : ℝ | borelApproxDeriv c_fn s ≠ c_dag_09 s } :=
            (measure_mono hsub2).trans (measure_union_le _ _)
        _ = _ := by rw [hnull_eq, add_zero]
    · calc _ ≤ _ + volume { s : ℝ | borelApproxDeriv c_fn s ≠ c_dag_09 s } :=
            (measure_mono hsub1).trans (measure_union_le _ _)
        _ = _ := by rw [hnull_eq, add_zero]
  -- Apply `hz_24` via `C_1 : CanonicalStableCurve A d z.1.val z₀ (B.det • E) Y 1`
  let C_1 : CanonicalStableCurve A d z.1.val z₀ (B.det • E) Y 1 :=
    { Γ := C.Γ
      analytic := C.analytic
      base := C.base
      vel0 := C.vel0
      transport := C.transport
      decay := C.decay
      normalization := fun s => by
        refine (C.normalization s).congr fun n => ?_
        have hsm : matApp (scheduleLiftDerivIter A d z.1.val n z₀) (B.det • E) =
            B.det • matApp (scheduleLiftDerivIter A d z.1.val n z₀) E := by
          ext <;> simp [matApp] <;> ring
        rw [one_mul, hsm]
        simp [det2]; ring }
  have hdet_1 : det2 (B.det • E) Y = 1 := by
    have : det2 (B.det • E) Y = B.det * det2 E Y := by simp [det2]; ring
    rw [this, hbr]
  have hae_vstar_C := hz_24 z₀ (B.det • E) Y χ hz₀_proj (isScheduleRegular_smul_E hB hreg) hdet_1 C_1
  let vstar_fn : ℝ → ℝ × ℝ := fun t => borelVStar A d (z_c t) (B.det • e_fn t) (y_fn t)
  have hvstar_ae_eq : vstar_fn =ᵐ[volume] fun t => V_star (z.1, radianLiftProj (C.Γ 0 t)) := by
    filter_upwards [hae_reg_borel] with t ⟨hbr_t, χ_t, hreg_t, _⟩
    have hreg_1 := isScheduleRegular_smul_E hB hreg_t
    have hdet_t : det2 (B.det • e_fn t) (y_fn t) = 1 := by
      have : det2 (B.det • e_fn t) (y_fn t) = B.det * det2 (e_fn t) (y_fn t) := by
        simp [det2]; ring
      rw [this, hbr_t]
    dsimp [vstar_fn]
    rw [borelVStar_eq_of_regular hd hA hV_rec hreg_1 hdet_t]
    dsimp [z_c]; rw [hΓ₀_eq t]
  have hv1_ae : (fun s => (vstar_fn s).1) =ᵐ[volume]
      (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).1) :=
    hvstar_ae_eq.mono fun _ h => congrArg Prod.fst h
  have hv2_ae : (fun s => (vstar_fn s).2) =ᵐ[volume]
      (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).2) :=
    hvstar_ae_eq.mono fun _ h => congrArg Prod.snd h
  have hae_vstar_borel : ∀ᵐ t ∂(volume : Measure ℝ),
      ¬ (HasApproxDerivAt (fun s => (vstar_fn s).1)
          (borelApproxDeriv (fun s => (vstar_fn s).1) t) t ∧
        HasApproxDerivAt (fun s => (vstar_fn s).2)
          (borelApproxDeriv (fun s => (vstar_fn s).2) t) t) := by
    filter_upwards [hae_vstar_C, hvstar_ae_eq] with t hno h_eq_t ⟨h1, h2⟩
    apply hno
    exact ⟨(borelApproxDeriv (fun s => (vstar_fn s).1) t,
      borelApproxDeriv (fun s => (vstar_fn s).2) t),
      (hasApproxDerivAt_congr_ae hv1_ae (congrArg Prod.fst h_eq_t)).mp h1,
      (hasApproxDerivAt_congr_ae hv2_ae (congrArg Prod.snd h_eq_t)).mp h2⟩
  refine ⟨⟨by rw [hE_eq]; exact hbr, χ, by rw [hE_eq]; exact hreg⟩,
    hae_reg_borel.mono fun t ⟨h1, χ_t, h2, _⟩ => ⟨h1, χ_t, h2⟩,
    hc_cont0, hae_cdag_borel, hae_vstar_borel⟩

/-- **Varying-label full-set transfer (`R27` Proof L63–66, L104)**:
Under `IsCrossingVolumeAC π X_rv`, for any real-analytic invertible frame family `B_fam` on `Ioi 0`
and any integer date shift `m : ℤ`, `BorelGoodCurve` holds at `π`-a.e. `ω` whenever
`(B_fam (X_rv ω).label.scale).det = (X_rv ω).label.multiplier`. -/
theorem ae_borelGoodCurve_of_crossingVolumeAC {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} {γ : ℝ} {D_09 D_24 : Set ℝ}
    (hD09_cnt : D_09.Countable) (hD24_cnt : D_24.Countable)
    (h09 : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ A : ℝ, 0 < A → A ∉ D_09 →
        ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.det ≠ 0 →
          ∀ᵐ z ∂scheduleArea d,
            ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
              radianLiftProj z_lift = z.2 →
              IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
              Nonempty (CanonicalStableCurve A d z.1.val z_lift E Y B.det) ∧
              ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
                ∀ c : ℝ → ℝ, Measurable c →
                  c 0 = B.det * det2 (curveCompSeq B C 0 0) E →
                  (∀ᵐ t ∂(volume : Measure ℝ),
                    ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
                      B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
                      IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t))
                        E_t (deriv (C.Γ 0) t) χ_t ∧
                      c t = B.det * det2 (curveCompSeq B C 0 t) E_t) →
                  HasApproxContAt c 0 ∧
                  ∃ c_dag : ℝ → ℝ, Measurable c_dag ∧
                    ∀ᵐ t ∂(volume : Measure ℝ),
                      HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t)
    (hR23 : RegularProfilesProp)
    (h24 : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ A : ℝ, 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          Measurable V_star ∧
          (∀ (z : Fin d.period × RadianTorus) (E Y : ℝ × ℝ) (χ : ℝ),
            IsScheduleRegular A d z E Y χ →
            V_star (scheduleMap A d z) =
              matApp (scheduleDerivMat A d z) (V_star z) +
                (A * d.entry z.1.val * sineRad z.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ))) ∧
          (∀ᵐ z ∂scheduleArea d,
            ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
              radianLiftProj z_lift = z.2 →
              IsScheduleRegular A d z E Y χ → det2 E Y = 1 →
              ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y 1,
                ∀ᵐ t ∂(volume : Measure ℝ),
                  ¬ ∃ w : ℝ × ℝ,
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 t ∧
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 t))
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {X_rv : Ω → LabeledCrossing γ}
    (hAC : IsCrossingVolumeAC π X_rv)
    (hreg : ∀ᵐ ω ∂π,
      (X_rv ω).label.scale ∉ D_09 ∪ D_24 ∧
      ∃ χ : ℝ, IsScheduleRegular (X_rv ω).label.scale
        (X_rv ω).label.schedule (X_rv ω).point (X_rv ω).E (X_rv ω).Y χ)
    (m : ℤ) :
    ∀ᵐ ω ∂π,
      let Xm := (X_rv ω).shiftDate m
      (B_fam Xm.label.scale).det = Xm.label.multiplier →
      BorelGoodCurve (B_fam Xm.label.scale) Xm.label.scale Xm.label.schedule Xm.point Xm.Y := by
  let B_meas : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun A => if 0 < A then B_fam A else 1
  have hBm_entry : ∀ u v : Fin 2, Measurable (fun A : ℝ => B_meas A u v) := by
    intro u v
    have hcont : Continuous ((Ioi (0 : ℝ)).domRestrict (fun A => B_fam A u v)) :=
      continuousOn_iff_continuous_domRestrict.mp (hB_ana u v).continuousOn
    let clampPos : ℝ → Ioi (0 : ℝ) := fun A =>
      ⟨if 0 < A then A else (1 : ℝ), by split_ifs with h; exact h; norm_num⟩
    have hclamp : Measurable clampPos :=
      Measurable.subtype_mk (Measurable.ite measurableSet_Ioi measurable_id measurable_const)
    have hrew : (fun A : ℝ => B_meas A u v) =
        (fun A : ℝ => if 0 < A then ((Ioi (0 : ℝ)).domRestrict (fun x => B_fam x u v)) (clampPos A)
          else (1 : Matrix (Fin 2) (Fin 2) ℝ) u v) := by
      funext A; dsimp [B_meas, clampPos]
      by_cases hA : 0 < A <;> simp [hA]
    rw [hrew]
    exact Measurable.ite measurableSet_Ioi (hcont.measurable.comp hclamp) measurable_const
  let d_of : Bool → SineSchedule := fun b => if b then .alternating γ else .constant
  let N : Set (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) :=
    { q | 0 < q.2.1 ∧ q.2.1 ∉ (D_09 ∪ D_24) ∧ q.2.2.1 = (B_meas q.2.1).det ∧
        ∃ (hi : q.2.2.2.1 < (d_of q.1).period) (k : Fin 4),
          let d := d_of q.1
          let z : Fin d.period × RadianTorus := (⟨q.2.2.2.1, hi⟩, q.2.2.2.2.1)
          let Y := candY k q.2.1 d z q.2.2.2.2.2
          let E := borelExpandingE (B_meas q.2.1) q.2.1 d z Y
          (B_meas q.2.1).det * det2 E Y = 1 ∧
          (∃ χ : ℝ, IsScheduleRegular q.2.1 d z E Y χ) ∧
          ¬ BorelGoodCurve (B_meas q.2.1) q.2.1 d z Y }
  have hN_meas : MeasurableSet N := by
    have hsplit : N = ⋃ (b : Bool) (i : Fin (d_of b).period) (k : Fin 4),
        { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ |
          q.1 = b ∧ q.2.2.2.1 = i.val ∧
          0 < q.2.1 ∧ q.2.1 ∉ (D_09 ∪ D_24) ∧ q.2.2.1 = (B_meas q.2.1).det ∧
            let z : Fin (d_of b).period × RadianTorus := (i, q.2.2.2.2.1)
            let Y := candY k q.2.1 (d_of b) z q.2.2.2.2.2
            let E := borelExpandingE (B_meas q.2.1) q.2.1 (d_of b) z Y
            (B_meas q.2.1).det * det2 E Y = 1 ∧
            (∃ χ : ℝ, IsScheduleRegular q.2.1 (d_of b) z E Y χ) ∧
            ¬ BorelGoodCurve (B_meas q.2.1) q.2.1 (d_of b) z Y } := by
      ext ⟨b₀, A, a, i₀, qp, r⟩
      simp only [N, mem_iUnion]
      constructor
      · rintro ⟨hA, hnotD, ha_eq, hi, k, h1, h2, h3⟩
        exact ⟨b₀, ⟨i₀, hi⟩, k, rfl, rfl, hA, hnotD, ha_eq, h1, h2, h3⟩
      · rintro ⟨b, i, k, hb_eq, hi_eq, hA, hnotD, ha_eq, h1, h2, h3⟩
        dsimp only at hb_eq hi_eq hA hnotD ha_eq h1 h2 h3
        subst b; subst i₀
        exact ⟨hA, hnotD, ha_eq, i.isLt, k, h1, h2, h3⟩
    rw [hsplit]
    refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun k => ?_
    have hm_b : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | q.1 = b } :=
      measurable_fst (measurableSet_singleton b)
    have hm_i : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | q.2.2.2.1 = i.val } :=
      measurable_snd.snd.snd.fst (measurableSet_singleton i.val)
    have hm_pos : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | 0 < q.2.1 } :=
      measurableSet_lt measurable_const measurable_snd.fst
    have hm_D : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ | q.2.1 ∉ D_09 ∪ D_24 } :=
      (measurable_snd.fst (hD09_cnt.union hD24_cnt).measurableSet).compl
    have hBq : ∀ u v : Fin 2,
        Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => B_meas q.2.1 u v) :=
      fun u v => by simpa only [Function.comp_def] using (hBm_entry u v).comp measurable_snd.fst
    have hdet_q : Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => (B_meas q.2.1).det) := by
      have hrew : (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => (B_meas q.2.1).det) =
          (fun q => B_meas q.2.1 0 0 * B_meas q.2.1 1 1 - B_meas q.2.1 0 1 * B_meas q.2.1 1 0) :=
        funext fun q => Matrix.det_fin_two (B_meas q.2.1)
      rw [hrew]
      exact ((hBq 0 0).mul (hBq 1 1)).sub ((hBq 0 1).mul (hBq 1 0))
    have hm_a : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ |
        q.2.2.1 = (B_meas q.2.1).det } :=
      measurableSet_eq_fun measurable_snd.snd.fst hdet_q
    have hz_q : Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ =>
        ((i, q.2.2.2.2.1) : Fin (d_of b).period × RadianTorus)) :=
      (measurable_const : Measurable fun _ : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => i).prodMk
        measurable_snd.snd.snd.snd.fst
    have hexp_q := Real.continuous_exp.measurable.comp
      (measurable_snd.snd.snd.snd.snd : Measurable fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => q.2.2.2.2.2)
    have hustab_q := (measurable_candUnitStab k (d_of b)).comp
      ((measurable_snd.fst : Measurable fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => q.2.1).prodMk hz_q)
    have hY_raw := (hexp_q.mul hustab_q.fst).prodMk (hexp_q.mul hustab_q.snd)
    have hY_rew : (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ =>
        candY k q.2.1 (d_of b) (i, q.2.2.2.2.1) q.2.2.2.2.2) =
        (fun q => (((Real.exp ∘ fun a : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => a.2.2.2.2.2) q *
          (((fun p : ℝ × (Fin (d_of b).period × RadianTorus) =>
              candUnitStab k p.1 (d_of b) p.2) ∘
            fun a : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => (a.2.1, i, a.2.2.2.2.1)) q).1),
          ((Real.exp ∘ fun a : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => a.2.2.2.2.2) q *
          (((fun p : ℝ × (Fin (d_of b).period × RadianTorus) =>
              candUnitStab k p.1 (d_of b) p.2) ∘
            fun a : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => (a.2.1, i, a.2.2.2.2.1)) q).2))) := rfl
    have hY_q : Measurable (fun q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ =>
        candY k q.2.1 (d_of b) (i, q.2.2.2.2.1) q.2.2.2.2.2) := by
      rw [hY_rew]; exact hY_raw
    have hE_q := measurable_borelExpandingE hBq measurable_snd.fst hz_q hY_q
    have hm_br : MeasurableSet { q : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ |
        (B_meas q.2.1).det * det2
          (borelExpandingE (B_meas q.2.1) q.2.1 (d_of b) (i, q.2.2.2.2.1)
            (candY k q.2.1 (d_of b) (i, q.2.2.2.2.1) q.2.2.2.2.2))
          (candY k q.2.1 (d_of b) (i, q.2.2.2.2.1) q.2.2.2.2.2) = 1 } :=
      measurableSet_eq_fun (hdet_q.mul ((hE_q.fst.mul hY_q.snd).sub (hE_q.snd.mul hY_q.fst)))
        measurable_const
    have hm_reg := measurableSet_exists_isScheduleRegular measurable_snd.fst hz_q hE_q hY_q
    have hm_good := (measurableSet_borelGoodCurve_sheet i hBq measurable_snd.fst
      measurable_snd.snd.snd.snd.fst hY_q).compl
    exact hm_b.inter (hm_i.inter (hm_pos.inter (hm_D.inter (hm_a.inter
      (hm_br.inter (hm_reg.inter hm_good))))))
  have hN_null : ∀ (b : Bool) (A a : ℝ),
      let d : SineSchedule := if b then .alternating γ else .constant
      ((scheduleArea d).prod (volume : Measure ℝ))
        { p : (Fin d.period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = 0 := by
    intro b A a d
    by_cases hcond : 0 < A ∧ A ∉ D_09 ∪ D_24 ∧ a = (B_meas A).det
    · rcases hcond with ⟨hA, hnotD, ha_eq⟩
      have hBm_eq : B_meas A = B_fam A := by simp [B_meas, hA]
      have hd_valid : d = .constant ∨ d = .alternating γ := by
        cases b <;> simp [d]
      have hae_z := ae_borelGoodCurve_fixed_label h09 hR23 h24 hd_valid hA
        (fun h => hnotD (Or.inl h)) (fun h => hnotD (Or.inr h)) (hB_det A hA)
      let Z_bad : Set (Fin d.period × RadianTorus) :=
        { z | ¬ ∀ (E Y : ℝ × ℝ) (χ : ℝ),
            IsScheduleRegular A d z E Y χ → (B_fam A).det * det2 E Y = 1 →
            BorelGoodCurve (B_fam A) A d z Y }
      have hZ_null : scheduleArea d Z_bad = 0 := by
        rw [ae_iff] at hae_z; exact hae_z
      have hsub : { p : (Fin d.period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } ⊆ Z_bad ×ˢ Set.univ := by
        intro p hp
        rcases hp with ⟨_, _, _, hi, k, hbr_p, ⟨χ, hreg_p⟩, hnot_good⟩
        refine ⟨fun hgood_all => ?_, trivial⟩
        have hpt : ((⟨p.1.1.val, hi⟩ : Fin d.period), p.1.2) = p.1 :=
          Prod.ext (Fin.ext rfl) rfl
        dsimp only [d_of] at hbr_p hreg_p hnot_good
        dsimp only [d] at hpt hgood_all
        rw [hBm_eq] at hbr_p hreg_p hnot_good
        rw [hpt] at hbr_p hreg_p hnot_good
        exact hnot_good (hgood_all _ _ χ hreg_p hbr_p)
      refine nonpos_iff_eq_zero.mp ?_
      calc ((scheduleArea d).prod (volume : Measure ℝ))
              { p : (Fin d.period × RadianTorus) × ℝ | (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N }
          ≤ ((scheduleArea d).prod (volume : Measure ℝ)) (Z_bad ×ˢ Set.univ) :=
            measure_mono hsub
        _ = scheduleArea d Z_bad * (volume : Measure ℝ) Set.univ := Measure.prod_prod _ _
        _ = 0 := by rw [hZ_null, zero_mul]
    · have hempty : { p : (Fin d.period × RadianTorus) × ℝ |
          (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        exact hcond ⟨hp.1, hp.2.1, hp.2.2.1⟩
      rw [hempty, measure_empty]
  have hae_avoid := ae_shiftDate_avoid_of_crossingVolumeAC hAC
    (hreg.mono fun _ h => h.2) hN_meas hN_null m
  filter_upwards [hreg, hae_avoid] with ω ⟨hnotD_ω, χ, hreg_ω⟩ havoid_ω
  intro Xm hB_det_eq
  by_contra hnot_good
  apply havoid_ω
  change (Xm.label.schedule.isAlternating, Xm.label.scale, Xm.label.multiplier,
    Xm.point.1.val, Xm.point.2, Real.log (norm2 Xm.Y)) ∈ N
  have hlbl := shiftDate_label (X_rv ω) m
  have hA_pos : 0 < Xm.label.scale := Xm.label.scale_pos
  have hnotD_m : Xm.label.scale ∉ D_09 ∪ D_24 := by
    dsimp [Xm]; rwa [hlbl]
  have hreg_m := isScheduleRegular_shiftDate (X := X_rv ω) hreg_ω m
  change IsScheduleRegular Xm.label.scale Xm.label.schedule Xm.point Xm.E Xm.Y χ at hreg_m
  obtain ⟨k, _, hk_Y⟩ := exists_candY_eq_of_regular hreg_m
  have hBm_eq : B_meas Xm.label.scale = B_fam Xm.label.scale := by simp [B_meas, hA_pos]
  have hbr_m : (B_fam Xm.label.scale).det * det2 Xm.E Xm.Y = 1 := by
    rw [hB_det_eq]; exact Xm.bracket_one
  have hE_eq : borelExpandingE (B_fam Xm.label.scale) Xm.label.scale Xm.label.schedule
      Xm.point Xm.Y = Xm.E :=
    (borelExpandingE_eq_of_regular (hB_det Xm.label.scale hA_pos) hreg_m hbr_m).2.2
  generalize hXm_eq : Xm = W at hA_pos hnotD_m hreg_m hk_Y hBm_eq hbr_m hE_eq hB_det_eq hnot_good ⊢
  rcases W with ⟨⟨sched, hvalid, sc, hsc, mult, hmult⟩, pt, E_w, Y_w, hbr_w⟩
  dsimp only at hA_pos hnotD_m hreg_m hk_Y hBm_eq hbr_m hE_eq hB_det_eq hnot_good ⊢
  rcases hvalid with rfl | rfl
  · refine ⟨hA_pos, hnotD_m, by rw [hBm_eq, hB_det_eq], pt.1.isLt, k, ?_⟩
    have hpt : ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2) = pt :=
      Prod.ext (Fin.ext rfl) rfl
    change (B_meas sc).det * det2
        (borelExpandingE (B_meas sc) sc SineSchedule.constant
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
          (candY k sc SineSchedule.constant
            ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
            (Real.log (norm2 Y_w))))
        (candY k sc SineSchedule.constant
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
          (Real.log (norm2 Y_w))) = 1 ∧
      (∃ χ' : ℝ, IsScheduleRegular sc SineSchedule.constant
        ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
        (borelExpandingE (B_meas sc) sc SineSchedule.constant
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
          (candY k sc SineSchedule.constant
            ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
            (Real.log (norm2 Y_w))))
        (candY k sc SineSchedule.constant
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
          (Real.log (norm2 Y_w))) χ') ∧
      ¬ BorelGoodCurve (B_meas sc) sc SineSchedule.constant
        ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
        (candY k sc SineSchedule.constant
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin SineSchedule.constant.period), pt.2)
          (Real.log (norm2 Y_w)))
    rw [hpt, hBm_eq, hk_Y, hE_eq]
    exact ⟨hbr_m, ⟨χ, hreg_m⟩, hnot_good⟩
  · refine ⟨hA_pos, hnotD_m, by rw [hBm_eq, hB_det_eq], pt.1.isLt, k, ?_⟩
    have hpt : ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2) = pt :=
      Prod.ext (Fin.ext rfl) rfl
    change (B_meas sc).det * det2
        (borelExpandingE (B_meas sc) sc (SineSchedule.alternating γ)
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
          (candY k sc (SineSchedule.alternating γ)
            ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
            (Real.log (norm2 Y_w))))
        (candY k sc (SineSchedule.alternating γ)
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
          (Real.log (norm2 Y_w))) = 1 ∧
      (∃ χ' : ℝ, IsScheduleRegular sc (SineSchedule.alternating γ)
        ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
        (borelExpandingE (B_meas sc) sc (SineSchedule.alternating γ)
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
          (candY k sc (SineSchedule.alternating γ)
            ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
            (Real.log (norm2 Y_w))))
        (candY k sc (SineSchedule.alternating γ)
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
          (Real.log (norm2 Y_w))) χ') ∧
      ¬ BorelGoodCurve (B_meas sc) sc (SineSchedule.alternating γ)
        ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
        (candY k sc (SineSchedule.alternating γ)
          ((⟨pt.1.val, pt.1.isLt⟩ : Fin (SineSchedule.alternating γ).period), pt.2)
          (Real.log (norm2 Y_w)))
    rw [hpt, hBm_eq, hk_Y, hE_eq]
    exact ⟨hbr_m, ⟨χ, hreg_m⟩, hnot_good⟩

/-- Adding a function continuous at `x` preserves `HasApproxContAt · x` (`R27` Proof L65). -/
lemma HasApproxContAt.add_continuousAt {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasApproxContAt f x) (hg : ContinuousAt g x) :
    HasApproxContAt (fun t => f t + g t) x := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg (ε / 2) (half_pos hε)
  refine squeeze_zero' ?_ ?_ (hf (ε / 2) (half_pos hε))
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hδ_pos))]
      with r (hr : 0 < r) hr_lt
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1))
      (measure_mono fun t ht => ⟨ht.1, ?_⟩)
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1.1, ht.1.2]
    have hg_lt := hδ hdist
    rw [Real.dist_eq] at hg_lt
    by_contra hle
    have hf_le : |f t - f x| ≤ ε / 2 := not_lt.mp hle
    have htri : |(f t + g t) - (f x + g x)| < ε := by
      calc |(f t + g t) - (f x + g x)|
          = |(f t - f x) + (g t - g x)| := by ring_nf
        _ ≤ |f t - f x| + |g t - g x| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hf_le hg_lt
        _ = ε := add_halves ε
    exact not_lt_of_ge htri.le ht.2

/-- **`R27` Proof L65**: At every `BorelGoodCurve` datum (`0 < A`, `B.det ≠ 0`),
`borelProfile B A d z.1 (canonicalRadianLift z.2) Y` is approximately continuous at `0`. -/
lemma profile_hasApproxContAt_zero {B : Matrix (Fin 2) (Fin 2) ℝ} {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {Y : ℝ × ℝ}
    (hR23 : RegularProfilesProp) (hA : 0 < A) (hB : B.det ≠ 0)
    (hgood : BorelGoodCurve B A d z Y) :
    HasApproxContAt (borelProfile B A d z.1 (canonicalRadianLift z.2) Y) 0 := by
  rcases hgood with ⟨⟨hbr, χ₀, hreg₀⟩, _, hc_cont0, _, _⟩
  set z₀ := canonicalRadianLift z.2
  have hz₀_proj : radianLiftProj z₀ = z.2 := radianLiftProj_canonicalRadianLift z.2
  obtain ⟨⟨C, _, hG_ana⟩, _, _, _⟩ :=
    (hR23.1 d A B hA hB).1 z z₀ (borelExpandingE B A d z Y) Y χ₀ hz₀_proj hreg₀ hbr
  have hreg_z₀ : IsScheduleRegular A d (z.1, radianLiftProj z₀) (borelExpandingE B A d z Y) Y χ₀ := by
    rwa [hz₀_proj, Prod.mk.eta]
  have hG_eq : borelShearSeries B A d z.1.val z₀ Y = curveShearSeries B C :=
    funext (borelShearSeries_eq_of_regular hR23 hA hB hbr hreg_z₀ C).2.2
  unfold borelProfile
  change HasApproxContAt (fun t =>
    borelCurveCoeffC B A d z.1 z₀ Y t + borelShearSeries B A d z.1.val z₀ Y t) 0
  rw [hG_eq]
  exact HasApproxContAt.add_continuousAt hc_cont0 (hG_ana 0 trivial).continuousAt

/-- **`R27` Proof L61**: At every `BorelGoodCurve` datum (`0 < A`, `B.det ≠ 0`),
`borelProfile` cannot agree a.e. on any nonempty open interval `Ioo α β` with any polynomial `P`. -/
theorem profile_not_ae_eq_poly {B : Matrix (Fin 2) (Fin 2) ℝ} {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {Y : ℝ × ℝ}
    (hR23 : RegularProfilesProp) (hA : 0 < A) (hB : B.det ≠ 0)
    (hgood : BorelGoodCurve B A d z Y)
    {α β : ℝ} (hαβ : α < β) (P : Polynomial ℝ) :
    ¬ (∀ᵐ t ∂(volume.restrict (Ioo α β)),
      borelProfile B A d z.1 (canonicalRadianLift z.2) Y t = P.eval t) := by
  intro hae_eq
  rcases hgood with ⟨⟨hbr, χ₀, hreg₀⟩, _, _, hae_cdag, _⟩
  set z₀ := canonicalRadianLift z.2
  have hz₀_proj : radianLiftProj z₀ = z.2 := radianLiftProj_canonicalRadianLift z.2
  obtain ⟨⟨C, _, hG_ana⟩, _, _, _⟩ :=
    (hR23.1 d A B hA hB).1 z z₀ (borelExpandingE B A d z Y) Y χ₀ hz₀_proj hreg₀ hbr
  have hreg_z₀ : IsScheduleRegular A d (z.1, radianLiftProj z₀) (borelExpandingE B A d z Y) Y χ₀ := by
    rwa [hz₀_proj, Prod.mk.eta]
  have hG_eq := (borelShearSeries_eq_of_regular hR23 hA hB hbr hreg_z₀ C).2.2
  let c_fn := borelCurveCoeffC B A d z.1 z₀ Y
  let c_dag := borelApproxDeriv c_fn
  let φ : ℝ → ℝ := fun t => P.eval t - curveShearSeries B C t
  have hP_ana : ∀ Q : Polynomial ℝ, AnalyticOnNhd ℝ (fun t => Q.eval t) univ := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
        intro t _
        have : (fun s => (p + q).eval s) = (fun s => p.eval s + q.eval s) :=
          funext fun s => Polynomial.eval_add
        rw [this]; exact (ihp t trivial).add (ihq t trivial)
    | monomial n a =>
        intro t _
        have : (fun s => (Polynomial.monomial n a).eval s) = (fun s => a * s ^ n) :=
          funext fun s => Polynomial.eval_monomial
        rw [this]; exact analyticAt_const.mul (analyticAt_id.pow n)
  have hφ_ana : AnalyticOnNhd ℝ φ (Ioo α β) := fun t _ =>
    (hP_ana P t trivial).sub (hG_ana t trivial)
  have hc_meas : Measurable c_fn :=
    measurable_borelCurveCoeffC (fB := fun _ => B) (fA := fun _ => A)
      (fz₀ := fun _ => z₀) (fY := fun _ => Y)
      (fun _ _ => measurable_const) measurable_const
      measurable_const measurable_const measurable_id z.1
  have hcdag_meas : Measurable c_dag := by
    have hm1 := measurable_borelApproxDeriv (α := Unit) (f := fun _ => c_fn)
      (hc_meas.comp measurable_snd)
    have hm2 := hm1.comp ((measurable_const : Measurable fun _ : ℝ => ()).prodMk measurable_id)
    simpa only [c_dag, Function.comp_def, id_eq] using hm2
  let S : Set ℝ := { t ∈ Ioo α β | c_fn t = φ t }
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.inter (measurableSet_eq_fun hc_meas
      ((P.continuous.measurable).sub (continuousOn_univ.mp hG_ana.continuousOn).measurable))
  have hdiff_null : volume (Ioo α β \ S) = 0 := by
    have hae_un := (ae_restrict_iff' measurableSet_Ioo).mp hae_eq
    refine measure_mono_null (fun t ht => ?_) hae_un
    intro hgood_t
    apply ht.2
    refine ⟨ht.1, ?_⟩
    have h1 := hgood_t ht.1
    unfold borelProfile at h1
    rw [hG_eq t] at h1
    dsimp [c_fn, φ] at h1 ⊢
    linarith
  have hS_pos : 0 < volume S := by
    have hI_pos : 0 < volume (Ioo α β) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hcov : Ioo α β ⊆ S ∪ (Ioo α β \ S) := fun t ht =>
      by_cases (fun h : t ∈ S => Or.inl h) (fun h => Or.inr ⟨ht, h⟩)
    have hle : volume (Ioo α β) ≤ volume S + volume (Ioo α β \ S) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [hdiff_null, add_zero] at hle
    exact lt_of_lt_of_le hI_pos hle
  exact not_analytic_eq_on_pos_vol isOpen_Ioo (fun t (h : t ∈ S) => h.1) hS_meas hS_pos hφ_ana
    hcdag_meas hae_cdag (fun _ h => h.2)

/-- **Formula (10) (`R27` Proof L69–72)**:
Along any `BorelGoodCurve` canonical curve `C` on `Icc (-R) R`, for Lebesgue-a.e. `x ∈ Icc (-R) R`,
`W_x(y(x), 0) = det2 e(x) (D₀'(x) + c(x) • y'(x)) + (B.det)⁻¹ * c†(x)`. -/
theorem signedSecant_vel_zero_ae {d : SineSchedule} {R A : ℝ}
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR23 : RegularProfilesProp) (hR : 0 < R)
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A' => B_fam A' u v) (Ioi 0))
    (hB_det : ∀ A' : ℝ, 0 < A' → (B_fam A').det ≠ 0)
    (hA : 0 < A) {z : Fin d.period × RadianTorus} {Y : ℝ × ℝ}
    (hgood : BorelGoodCurve (B_fam A) A d z Y)
    (C : CanonicalStableCurve A d z.1.val (canonicalRadianLift z.2)
      (borelExpandingE (B_fam A) A d z Y) Y (B_fam A).det) :
    let B := B_fam A
    let z₀ := canonicalRadianLift z.2
    let e_fn := borelCurveE B A d z.1 z₀ Y
    let c_fn := borelCurveCoeffC B A d z.1 z₀ Y
    let c_dag := borelApproxDeriv c_fn
    let y_fn := deriv (C.Γ 0)
    let D₀_fn := curveCompSeq B C 0
    ∀ᵐ x ∂(volume.restrict (Icc (-R) R)),
      scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (y_fn x) 0 =
        det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x) + (B.det)⁻¹ * c_dag x := by
  intro B z₀ e_fn c_fn c_dag y_fn D₀_fn
  have hB : B.det ≠ 0 := hB_det A hA
  rcases hgood with ⟨⟨hbr₀, χ₀, hreg₀⟩, hae_reg, _, hae_cdag, _⟩
  have hz₀_proj : radianLiftProj z₀ = z.2 := radianLiftProj_canonicalRadianLift z.2
  have hreg_z₀ : IsScheduleRegular A d (z.1, radianLiftProj z₀)
      (borelExpandingE B A d z Y) Y χ₀ := by
    rwa [hz₀_proj, Prod.mk.eta]
  have hΓ₀_eq := (borelGamma_eq_of_regular hR23 hA hB hbr₀ hreg_z₀).2 C 0
  have hsh_eq := borelShearSeries_eq_of_regular hR23 hA hB hbr₀ hreg_z₀ C
  obtain ⟨chartIdx, _L_chart, m_cut, _L_past, _hchart_meas, hmcut_meas, _, hsec_all⟩ :=
    hR23.2 d R B_fam hR hB_ana hB_det
  set k_chart := chartIdx (A, z.1, z₀, borelExpandingE B A d z Y, Y)
  have hy_ana : AnalyticOnNhd ℝ y_fn univ := fun x _ => (C.analytic 0 x trivial).deriv
  have hD₀_ana : AnalyticOnNhd ℝ D₀_fn univ := by
    intro x _
    let D_dat := mkRegularOrbitData hB hbr₀ hreg_z₀
    have hCD : C.Γ 0 = D_dat.Γ 0 := by
      funext s
      rw [← hΓ₀_eq s]
      unfold borelGamma
      rw [(borelGamma_eq_of_regular hR23 hA hB hbr₀ hreg_z₀).1 0 (s : ℂ)]
      rfl
    have hy_ne : y_fn x ≠ 0 := by
      dsimp [y_fn]; rw [hCD]; exact D_dat.deriv_Γ_ne_zero x
    have hBy_ne : matApp B (y_fn x) ≠ 0 := by
      intro h0
      have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
      have hm : matApp (B⁻¹ * B) (y_fn x) = matApp B⁻¹ (matApp B (y_fn x)) := matApp_mul_eq _ _ _
      rw [Matrix.nonsing_inv_mul B hu, matApp_one_eq, h0] at hm
      apply hy_ne; rw [hm]; simp [matApp]
    have hnsq_pos : 0 < normSq2 (matApp B (y_fn x)) := by
      unfold normSq2
      by_cases h1 : (matApp B (y_fn x)).1 = 0
      · have h2 : (matApp B (y_fn x)).2 ≠ 0 := fun h2 => hBy_ne (Prod.ext h1 h2)
        linarith [sq_pos_of_ne_zero h2, sq_nonneg (matApp B (y_fn x)).1]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (matApp B (y_fn x)).2]
    let L_B : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((B 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((B 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let L_Binv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((B⁻¹ 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B⁻¹ 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((B⁻¹ 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B⁻¹ 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hBy_an : AnalyticAt ℝ (fun s => matApp B (y_fn s)) x := by
      have hf : (fun s => matApp B (y_fn s)) = (fun s => L_B (y_fn s)) := by
        funext s; ext <;> simp [matApp, L_B]
      rw [hf]; exact (L_B.analyticAt _).comp (hy_ana x trivial)
    have hBy1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hBy_an
    have hBy2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hBy_an
    have hnsq_an := (hBy1.pow 2).add (hBy2.pow 2)
    have heuc_an : AnalyticAt ℝ (fun s => eucComp (matApp B (y_fn s))) x :=
      (hBy2.div hnsq_an hnsq_pos.ne').prod (hBy1.neg.div hnsq_an hnsq_pos.ne')
    have hf2 : D₀_fn = fun s => L_Binv (eucComp (matApp B (y_fn s))) := by
      funext s; ext <;> simp [D₀_fn, curveCompSeq, frameComp, matApp, L_Binv, y_fn]
    rw [hf2]
    exact (L_Binv.analyticAt _).comp heuc_an
  let RegSet : Set ℝ :=
    { x : ℝ | B.det * det2 (e_fn x) (y_fn x) = 1 ∧
        ∃ χ_x : ℝ, IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x) (y_fn x) χ_x }
  have hReg_meas : MeasurableSet RegSet := by
    have he_m : Measurable e_fn :=
      measurable_borelCurveE (fB := fun _ => B) (fA := fun _ => A)
        (fz₀ := fun _ => z₀) (fY := fun _ => Y)
        (fun _ _ => measurable_const) measurable_const
        measurable_const measurable_const measurable_id z.1
    have hy_m : Measurable y_fn := (continuousOn_univ.mp hy_ana.continuousOn).measurable
    have hzc_m : Measurable (fun x : ℝ => (z.1, radianLiftProj (C.Γ 0 x))) :=
      (measurable_const : Measurable fun _ : ℝ => z.1).prodMk
        (measurable_radianLiftProj.comp ((continuousOn_univ.mp (C.analytic 0).continuousOn).measurable))
    exact (measurableSet_eq_fun (measurable_const.mul
      ((he_m.fst.mul hy_m.snd).sub (he_m.snd.mul hy_m.fst))) measurable_const).inter
      (measurableSet_exists_isScheduleRegular (fA := fun _ => A)
        measurable_const hzc_m he_m hy_m)
  have hae_Reg : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ RegSet := by
    filter_upwards [hae_reg] with x ⟨hbr_x, χ_x, hreg_x⟩
    rw [hsh_eq.1 0 x] at hbr_x hreg_x
    rw [hΓ₀_eq x] at hreg_x
    exact ⟨hbr_x, χ_x, hreg_x⟩
  let S_cut : ℕ → Set ℝ := fun M =>
    { x ∈ Icc (-R) R | x ∈ RegSet ∧ m_cut ((A, z.1, z₀, borelExpandingE B A d z Y, Y), x) ≤ M }
  have hScut_meas : ∀ M : ℕ, MeasurableSet (S_cut M) := fun M =>
    measurableSet_Icc.inter (hReg_meas.inter
      (measurableSet_le (hmcut_meas.comp (measurable_const.prodMk measurable_id)) measurable_const))
  have hd_Scut : ∀ᵐ x ∂(volume : Measure ℝ), ∀ M : ℕ, x ∈ S_cut M →
      Tendsto (fun r : ℝ => (volume (Icc (x - r) (x + r) \ S_cut M)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) := by
    rw [ae_all_iff]
    intro M
    exact (ae_restrict_iff' (hScut_meas M)).mp (ae_rel_compl_tendsto_zero (hScut_meas M))
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae_Reg, hae_cdag, hd_Scut] with x hx_reg ⟨hc_der, _⟩ hx_dens hx_Icc
  set M := m_cut ((A, z.1, z₀, borelExpandingE B A d z Y, Y), x)
  have hx_SM : x ∈ S_cut M := ⟨hx_Icc, hx_reg, le_rfl⟩
  have hdens_x := hx_dens M hx_SM
  have hex_seq : ∀ n : ℕ, ∃ x' ∈ S_cut M, x' ≠ x ∧
      |x' - x| ≤ (((n + 1 : ℕ) : ℝ))⁻¹ ∧
      |c_fn x' - c_fn x - c_dag x * (x' - x)| ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * |x' - x| := by
    intro n
    have hεn : (0 : ℝ) < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
    have hev1 := hdens_x.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hev2 := (hc_der (((n + 1 : ℕ) : ℝ))⁻¹ hεn).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hev3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < (((n + 1 : ℕ) : ℝ))⁻¹ :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hεn)
    have hpos_r : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr_pos, hr1, hr2, hr3⟩ := (hpos_r.and (hev1.and (hev2.and hev3))).exists
    set I_r := Icc (x - r) (x + r)
    let B₁ := I_r \ S_cut M
    let B₂ := { s ∈ I_r | (((n + 1 : ℕ) : ℝ))⁻¹ * |s - x| < |c_fn s - c_fn x - c_dag x * (s - x)| }
    let G_r := (I_r ∩ S_cut M) \ (B₂ ∪ {x})
    have hGr_ne : volume G_r ≠ 0 := by
      intro h0
      have hcov : I_r ⊆ G_r ∪ B₁ ∪ B₂ ∪ {x} := by
        intro s hs
        by_cases hsM : s ∈ S_cut M
        · by_cases hsB2 : s ∈ B₂
          · exact Or.inl (Or.inr hsB2)
          · by_cases hsx : s = x
            · exact Or.inr hsx
            · exact Or.inl (Or.inl (Or.inl ⟨⟨hs, hsM⟩, fun hu => hu.elim hsB2 hsx⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hs, hsM⟩))
      have hle : volume I_r ≤ volume G_r + volume B₁ + volume B₂ + volume ({x} : Set ℝ) := by
        calc volume I_r ≤ volume (G_r ∪ B₁ ∪ B₂) + volume ({x} : Set ℝ) :=
              (measure_mono hcov).trans (measure_union_le _ _)
          _ ≤ (volume (G_r ∪ B₁) + volume B₂) + volume ({x} : Set ℝ) :=
              add_le_add (measure_union_le _ _) le_rfl
          _ ≤ (volume G_r + volume B₁ + volume B₂) + volume ({x} : Set ℝ) :=
              add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      rw [h0, zero_add, Real.volume_singleton, add_zero] at hle
      have hf1 : volume B₁ ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono Set.sdiff_subset)
      have hf2 : volume B₂ ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono fun _ h => h.1)
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hle
      rw [ENNReal.toReal_add hf1 hf2] at htr
      have hIr : (volume I_r).toReal = 2 * r := by
        dsimp [I_r]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      rw [hIr] at htr
      have h2r_ne : 2 * r ≠ 0 := by linarith
      have hm1 := mul_lt_mul_of_pos_right hr1 (by linarith : 0 < 2 * r)
      have hm2 := mul_lt_mul_of_pos_right hr2 (by linarith : 0 < 2 * r)
      rw [div_mul_cancel₀ _ h2r_ne] at hm1 hm2
      linarith
    obtain ⟨x', ⟨⟨hx'_Ir, hx'_SM⟩, hx'_not⟩⟩ := nonempty_of_measure_ne_zero hGr_ne
    have hx'_ne : x' ≠ x := fun h => hx'_not (Or.inr h)
    have hx'_le_r : |x' - x| ≤ r := by
      rw [abs_le]; constructor <;> linarith [hx'_Ir.1, hx'_Ir.2]
    have hx'_c : |c_fn x' - c_fn x - c_dag x * (x' - x)| ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * |x' - x| :=
      not_lt.mp fun hgt => hx'_not (Or.inl ⟨hx'_Ir, hgt⟩)
    exact ⟨x', hx'_SM, hx'_ne, hx'_le_r.trans hr3.le, hx'_c⟩
  choose x_seq hx_SM_seq hx_ne_seq hx_dist_seq hx_c_seq using hex_seq
  let ρ_seq : ℕ → ℝ := fun n => x_seq n - x
  have hρ_ne : ∀ n, ρ_seq n ≠ 0 := fun n => sub_ne_zero.mpr (hx_ne_seq n)
  have hρ_tend : Tendsto ρ_seq atTop (𝓝 0) := by
    have hnorm_le : ∀ n : ℕ, ‖ρ_seq n‖ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := fun n => by
      rw [Real.norm_eq_abs]; exact hx_dist_seq n
    refine squeeze_zero_norm hnorm_le ?_
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
        (tendsto_add_atTop_nat 1)
    exact h0.congr fun n => one_div (((n + 1 : ℕ) : ℝ))
  have hρ_nhdsNE : Tendsto ρ_seq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tend
      (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hρ_ne n))
  obtain ⟨hbr_x, χ_x, hreg_x⟩ := hx_reg
  choose χx_seq hreg_xseq using fun n => (hx_SM_seq n).2.1.2
  have hΓ_slope : Tendsto (fun n => (ρ_seq n)⁻¹ • (C.Γ 0 (x_seq n) - C.Γ 0 x))
      atTop (𝓝 (y_fn x)) := by
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp
      ((C.analytic 0 x trivial).differentiableAt.hasDerivAt)).comp hρ_nhdsNE
    refine hd.congr fun n => ?_
    simp only [Function.comp_apply, ρ_seq, add_sub_cancel]
  have ha_tend0 : Tendsto (fun n : ℕ => (A - A) / (A * ρ_seq n)) atTop (𝓝 0) := by
    simp only [sub_self, zero_div]; exact tendsto_const_nhds
  have hsec_lim := (hsec_all k_chart M A z.1 z₀ (borelExpandingE B A d z Y) Y χ₀ C x
    (e_fn x) χ_x hA hx_Icc hreg_z₀ hbr₀ rfl hreg_x hbr_x).2.2.2 le_rfl
    (fun _ => A) (fun _ => z₀) (fun _ => borelExpandingE B A d z Y) (fun _ => Y)
    (fun _ => χ₀) (fun _ => C) x_seq ρ_seq (fun n => e_fn (x_seq n)) χx_seq (y_fn x) 0 1
    (fun n => ⟨hA, (hx_SM_seq n).1, hρ_ne n, hreg_z₀, hbr₀, rfl, (hx_SM_seq n).2.2,
      hreg_xseq n, (hx_SM_seq n).2.1.1, by simp [ρ_seq, norm2, normSq2]⟩)
    hρ_tend hΓ_slope ha_tend0
  have he_decomp : ∀ s : ℝ, e_fn s = D₀_fn s + (c_fn s) • y_fn s := by
    intro s
    unfold e_fn borelCurveE borelExpandingE
    dsimp only [D₀_fn, curveCompSeq, y_fn, c_fn, borelCurveCoeffC]
    rw [hsh_eq.1 0 s]
  have hc_quot : Tendsto (fun n => (c_fn (x_seq n) - c_fn x) / ρ_seq n) atTop (𝓝 (c_dag x)) := by
    have hdiff0 : Tendsto (fun n => (c_fn (x_seq n) - c_fn x) / ρ_seq n - c_dag x) atTop (𝓝 0) := by
      have hquot_le : ∀ n : ℕ, ‖(c_fn (x_seq n) - c_fn x) / ρ_seq n - c_dag x‖ ≤
          (((n + 1 : ℕ) : ℝ))⁻¹ := fun n => by
        have hne : ρ_seq n ≠ 0 := hρ_ne n
        have hpos : 0 < |ρ_seq n| := abs_pos.mpr hne
        have h1 : |(c_fn (x_seq n) - c_fn x) / ρ_seq n - c_dag x| * |ρ_seq n| =
            |c_fn (x_seq n) - c_fn x - c_dag x * ρ_seq n| := by
          rw [← abs_mul]; congr 1; field_simp
        rw [Real.norm_eq_abs]
        have hb := hx_c_seq n
        change |c_fn (x_seq n) - c_fn x - c_dag x * ρ_seq n| ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * |ρ_seq n| at hb
        rw [← h1] at hb
        exact le_of_mul_le_mul_right hb hpos
      refine squeeze_zero_norm hquot_le ?_
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
          (tendsto_add_atTop_nat 1)
      exact h0.congr fun n => one_div (((n + 1 : ℕ) : ℝ))
    simpa using hdiff0.add_const (c_dag x)
  have hc_val_tend : Tendsto (fun n => c_fn (x_seq n)) atTop (𝓝 (c_fn x)) := by
    have hmul := hc_quot.mul hρ_tend
    rw [mul_zero] at hmul
    have hcongr : (fun n => c_fn (x_seq n)) =
        (fun n => ((c_fn (x_seq n) - c_fn x) / ρ_seq n) * ρ_seq n + c_fn x) := by
      funext n
      have hne := hρ_ne n
      field_simp
      ring
    rw [hcongr]
    simpa using hmul.add_const (c_fn x)
  have hD_slope : Tendsto (fun n => (ρ_seq n)⁻¹ • (D₀_fn (x_seq n) - D₀_fn x))
      atTop (𝓝 (deriv D₀_fn x)) := by
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp
      ((hD₀_ana x trivial).differentiableAt.hasDerivAt)).comp hρ_nhdsNE
    refine hd.congr fun n => ?_
    simp only [Function.comp_apply, ρ_seq, add_sub_cancel]
  have hy_slope : Tendsto (fun n => (ρ_seq n)⁻¹ • (y_fn (x_seq n) - y_fn x))
      atTop (𝓝 (deriv y_fn x)) := by
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp
      ((hy_ana x trivial).differentiableAt.hasDerivAt)).comp hρ_nhdsNE
    refine hd.congr fun n => ?_
    simp only [Function.comp_apply, ρ_seq, add_sub_cancel]
  have hdet2_cont : Continuous (fun v : ℝ × ℝ => det2 (e_fn x) v) := by
    unfold det2; fun_prop
  have hrhs_lim : Tendsto (fun n => det2 (e_fn x) (e_fn (x_seq n)) / ρ_seq n) atTop
      (𝓝 (det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x) + (B.det)⁻¹ * c_dag x)) := by
    have h1 : Tendsto (fun n => det2 (e_fn x) ((ρ_seq n)⁻¹ • (D₀_fn (x_seq n) - D₀_fn x)))
        atTop (𝓝 (det2 (e_fn x) (deriv D₀_fn x))) :=
      (hdet2_cont.continuousAt.tendsto).comp hD_slope
    have h2 : Tendsto (fun n => c_fn (x_seq n) *
        det2 (e_fn x) ((ρ_seq n)⁻¹ • (y_fn (x_seq n) - y_fn x)))
        atTop (𝓝 (c_fn x * det2 (e_fn x) (deriv y_fn x))) :=
      hc_val_tend.mul ((hdet2_cont.continuousAt.tendsto).comp hy_slope)
    have h3 : Tendsto (fun n => ((c_fn (x_seq n) - c_fn x) / ρ_seq n) * det2 (e_fn x) (y_fn x))
        atTop (𝓝 (c_dag x * det2 (e_fn x) (y_fn x))) :=
      hc_quot.mul_const _
    have hsum := (h1.add h2).add h3
    have htarget : det2 (e_fn x) (deriv D₀_fn x) + c_fn x * det2 (e_fn x) (deriv y_fn x) +
        c_dag x * det2 (e_fn x) (y_fn x) =
        det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x) + (B.det)⁻¹ * c_dag x := by
      have hdet_ey : det2 (e_fn x) (y_fn x) = (B.det)⁻¹ := eq_inv_of_mul_eq_one_right hbr_x
      rw [hdet_ey]
      simp [det2]; ring
    rw [htarget] at hsum
    refine hsum.congr fun n => ?_
    have hne := hρ_ne n
    have hsub_e : det2 (e_fn x) (e_fn (x_seq n)) =
        det2 (e_fn x) (e_fn (x_seq n) - e_fn x) := by
      simp [det2]; ring
    rw [hsub_e]
    have hdiff_e : e_fn (x_seq n) - e_fn x =
        (D₀_fn (x_seq n) - D₀_fn x) + c_fn (x_seq n) • (y_fn (x_seq n) - y_fn x) +
          (c_fn (x_seq n) - c_fn x) • y_fn x := by
      rw [he_decomp (x_seq n), he_decomp x]
      ext <;> simp <;> ring
    rw [hdiff_e]
    simp only [det2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [hne]
    ring
  exact tendsto_nhds_unique hsec_lim hrhs_lim

end R27

end SmallParameterStandardMap
