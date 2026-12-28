module

public import SmallParameterStandardMap.Rigidity.R23.Step2_RegularSelectors
public import SmallParameterStandardMap.Rigidity.R08.Step3b2a_ZeroSetNullity

@[expose] public section

/-!
# Track 5 (`R10`, Stage 1a0, `≤ 600` lines): Lifted Schedule Continuity & Cocycle Helpers

Shared foundation for `R10`, `R09`, and `R24`:
1. Continuity of `scheduleInvMap`, `scheduleDerivMat`, `scheduleInvDerivMat`, `cocycleProdGen`,
   `norm2`, `det2`, `matApp`.
2. Compactness of `RadianCircle`, `Fin d.period × RadianTorus`, and the unit circle in `ℝ × ℝ`.
3. Algebraic helpers for `norm2`, `det2`, `matApp`, Cramer decomposition, `cocycleProdGen_add`,
   `cocycleProdGen_inv_mul_fwd`, `scheduleLiftIter_proj`, and
   `scheduleLiftDerivIter_eq_cocycleProdGen`.
-/
set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open Filter Set MeasureTheory Topology
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

lemma continuous_scheduleInvMap (A : ℝ) (d : SineSchedule) :
    Continuous (scheduleInvMap A d) := by
  have hrev : Continuous (scheduleRev d) := by
    unfold scheduleRev
    have hidx : Continuous (fun x : Fin d.period × RadianTorus =>
        (⟨(x.1.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
      (continuous_of_discreteTopology (f := fun i : Fin d.period =>
        (⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
          continuous_fst
    exact hidx.prodMk
      ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))
  exact hrev.comp ((continuous_scheduleMap A d).comp hrev)

lemma continuous_scheduleDerivMat (A : ℝ) (d : SineSchedule) :
    Continuous (scheduleDerivMat A d) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hcos : Continuous cosRad :=
    (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr Real.continuous_cos
  have hent : Continuous (fun x : Fin d.period × RadianTorus => d.entry x.1.val) :=
    (continuous_of_discreteTopology (f := fun i : Fin d.period => d.entry i.val)).comp
      continuous_fst
  fin_cases i <;> fin_cases j <;> simp only [scheduleDerivMat, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  · exact continuous_const.add
      ((continuous_const.mul hent).mul (hcos.comp (continuous_fst.comp continuous_snd)))
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma continuous_scheduleInvDerivMat (A : ℝ) (d : SineSchedule) :
    Continuous (scheduleInvDerivMat A d) := by
  have heq : scheduleInvDerivMat A d =
      fun w =>
        let M := scheduleDerivMat A d (scheduleInvMap A d w)
        !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
    funext w
    rw [scheduleInvDerivMat_eq_sl2DetInv]
    set M := scheduleDerivMat A d (scheduleInvMap A d w)
    have hdet : M.det = 1 := scheduleDerivMat_det A d _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SmallParameterStandardMap.TwoPeak.R18.sl2DetInv, hdet]
  rw [heq]
  have hM : Continuous (fun w => scheduleDerivMat A d (scheduleInvMap A d w)) :=
    (continuous_scheduleDerivMat A d).comp (continuous_scheduleInvMap A d)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  · exact (continuous_apply 1).comp ((continuous_apply 1).comp hM)
  · exact ((continuous_apply 1).comp ((continuous_apply 0).comp hM)).neg
  · exact ((continuous_apply 0).comp ((continuous_apply 1).comp hM)).neg
  · exact (continuous_apply 0).comp ((continuous_apply 0).comp hM)

lemma continuous_cocycleProdGen {α : Type*} [TopologicalSpace α]
    {F : α → α} {M : α → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : Continuous F) (hM : Continuous M) (m : ℕ) :
    Continuous (fun z => cocycleProdGen F M z m) := by
  induction m with
  | zero =>
    simpa [cocycleProdGen] using continuous_const
  | succ m ih =>
    have h1 : Continuous (fun z => M (F^[m] z)) := hM.comp (hF.iterate m)
    exact continuous_mul.comp (h1.prodMk ih)

lemma continuous_norm2 : Continuous norm2 := by
  unfold norm2 normSq2
  exact ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt

lemma continuous_det2 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2) := by
  unfold det2
  exact ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_snd)).sub
    ((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_snd))

lemma continuous_matApp_pair :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => matApp p.1 p.2) := by
  unfold matApp
  have hm : ∀ i j : Fin 2, Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => p.1 i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hv1 : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hv2 : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => p.2.2) :=
    continuous_snd.comp continuous_snd
  exact (((hm 0 0).mul hv1).add ((hm 0 1).mul hv2)).prodMk
    (((hm 1 0).mul hv1).add ((hm 1 1).mul hv2))

lemma isCompact_radianCircle_univ : IsCompact (univ : Set RadianCircle) := by
  have hcont : Continuous (fun x : ℝ => (x : RadianCircle)) :=
    AddCircle.continuous_mk' (2 * Real.pi)
  have hsurj : (fun x : ℝ => (x : RadianCircle)) '' Icc 0 (2 * Real.pi) = univ := by
    ext y
    simp only [mem_image, mem_Icc, mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    refine ⟨x - (k : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * Real.pi)))
      linarith
    · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      linarith
    · rw [QuotientAddGroup.eq]
      change -(x - (k : ℝ) * (2 * Real.pi)) + x ∈ AddSubgroup.zmultiples (2 * Real.pi)
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul]
      ring
  rw [← hsurj]
  exact isCompact_Icc.image hcont

lemma isCompact_phaseSpace_univ (d : SineSchedule) :
    IsCompact (univ : Set (Fin d.period × RadianTorus)) := by
  have htor : IsCompact (univ : Set RadianTorus) := by
    rw [← univ_prod_univ]
    exact isCompact_radianCircle_univ.prod isCompact_radianCircle_univ
  rw [← univ_prod_univ]
  exact isCompact_univ.prod htor

lemma isCompact_unitCircle2 : IsCompact { v : ℝ × ℝ | norm2 v = 1 } := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq continuous_norm2 continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
  refine ⟨1, fun v hv => ?_⟩
  change norm2 v = 1 at hv
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have hsq : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hv
    rw [norm2, normSq2, Real.sq_sqrt (by positivity), one_pow] at this
    exact this
  have h1 : ‖v.1‖ ≤ 1 := by rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg v.2]
  have h2 : ‖v.2‖ ≤ 1 := by rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg v.1]
  exact max_le h1 h2

lemma norm2_nonneg' (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

lemma norm2_smul' (c : ℝ) (v : ℝ × ℝ) : norm2 (c • v) = |c| * norm2 v := by
  unfold norm2 normSq2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma norm2_add_le' (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have hnn : 0 ≤ norm2 u + norm2 v := add_nonneg (norm2_nonneg' u) (norm2_nonneg' v)
  rw [← Real.sqrt_sq hnn]
  unfold norm2 normSq2
  refine Real.sqrt_le_sqrt ?_
  have hu : Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hv : Real.sqrt (v.1 ^ 2 + v.2 ^ 2) ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : u.1 * v.1 + u.2 * v.2 ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
    have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤
        (Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sqrt (v.1 ^ 2 + v.2 ^ 2)) ^ 2 := by
      rw [mul_pow, hu, hv]
      nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simp only [Prod.fst_add, Prod.snd_add]
  nlinarith

lemma norm2_eq_zero_iff' (v : ℝ × ℝ) : norm2 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : v.1 ^ 2 + v.2 ^ 2 = 0 := by
      have := congrArg (· ^ 2) h
      rw [norm2, normSq2, Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      exact this
    ext
    · simp only [Prod.fst_zero]; nlinarith [sq_nonneg v.2]
    · simp only [Prod.snd_zero]; nlinarith [sq_nonneg v.1]
  · rintro rfl; simp [norm2, normSq2]

lemma det2_abs_le (u v : ℝ × ℝ) : |det2 u v| ≤ 2 * norm2 u * norm2 v := by
  have hcomp : ∀ w : ℝ × ℝ, |w.1| ≤ norm2 w ∧ |w.2| ≤ norm2 w := fun w => by
    constructor
    · rw [norm2, normSq2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.2])
    · rw [norm2, normSq2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1])
  obtain ⟨hu1, hu2⟩ := hcomp u
  obtain ⟨hv1, hv2⟩ := hcomp v
  unfold det2
  calc |u.1 * v.2 - u.2 * v.1| ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
    _ = |u.1| * |v.2| + |u.2| * |v.1| := by rw [abs_mul, abs_mul]
    _ ≤ norm2 u * norm2 v + norm2 u * norm2 v :=
        add_le_add (mul_le_mul hu1 hv2 (abs_nonneg _) (norm2_nonneg' _))
          (mul_le_mul hu2 hv1 (abs_nonneg _) (norm2_nonneg' _))
    _ = 2 * norm2 u * norm2 v := by ring

lemma det2_matApp_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  simp only [det2, matApp, Matrix.det_fin_two]; ring

lemma cramer_decomp {E Y : ℝ × ℝ} (hdet : det2 E Y ≠ 0) (v : ℝ × ℝ) :
    v = (det2 v Y / det2 E Y) • E + (det2 E v / det2 E Y) • Y := by
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    refine (eq_div_iff hdet).mpr ?_; dsimp [det2]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    refine (eq_div_iff hdet).mpr ?_; dsimp [det2]; ring

lemma matApp_add (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    matApp M (u + v) = matApp M u + matApp M v := by
  ext <;> simp [matApp] <;> ring

lemma matApp_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ) :
    matApp M (c • v) = c • matApp M v := by
  ext <;> simp [matApp] <;> ring

lemma matApp_mul_eq' (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp (M * N) v = matApp M (matApp N v) := by
  ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma cocycleProdGen_add {α : Type*} (F : α → α) (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (z : α) (m k : ℕ) :
    cocycleProdGen F M z (m + k) = cocycleProdGen F M (F^[m] z) k * cocycleProdGen F M z m := by
  induction k with
  | zero => simp [cocycleProdGen]
  | succ k ih =>
    rw [← Nat.add_assoc, cocycleProdGen, cocycleProdGen, ih, Matrix.mul_assoc,
      Nat.add_comm m k, Function.iterate_add_apply]

lemma cocycleProdGen_inv_mul_fwd (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (k : ℕ) :
    cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) ((scheduleMap A d)^[k] z) k *
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z k = 1 := by
  induction k generalizing z with
  | zero => simp [cocycleProdGen]
  | succ k ih =>
    have hstep_inv :
        cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
          ((scheduleMap A d)^[k + 1] z) (k + 1) =
        cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
          ((scheduleMap A d)^[k] z) k *
        scheduleInvDerivMat A d ((scheduleMap A d)^[k + 1] z) := by
      have h1 := cocycleProdGen_add (scheduleInvMap A d) (scheduleInvDerivMat A d)
        ((scheduleMap A d)^[k + 1] z) 1 k
      rw [Nat.add_comm 1 k] at h1
      rw [h1]
      have hback : (scheduleInvMap A d)^[1] ((scheduleMap A d)^[k + 1] z) =
          (scheduleMap A d)^[k] z := by
        rw [Function.iterate_one, Function.iterate_succ_apply', R23.scheduleInvMap_scheduleMap]
      rw [hback, cocycleProdGen, cocycleProdGen, Matrix.mul_one, Function.iterate_zero_apply]
    rw [hstep_inv, cocycleProdGen, Matrix.mul_assoc]
    have hmid : scheduleInvDerivMat A d ((scheduleMap A d)^[k + 1] z) *
        (scheduleDerivMat A d ((scheduleMap A d)^[k] z) *
          cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z k) =
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z k := by
      rw [← Matrix.mul_assoc]
      have hcancel : scheduleInvDerivMat A d ((scheduleMap A d)^[k + 1] z) *
          scheduleDerivMat A d ((scheduleMap A d)^[k] z) = 1 := by
        rw [scheduleInvDerivMat, Function.iterate_succ_apply', R23.scheduleInvMap_scheduleMap]
        exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
      rw [hcancel, Matrix.one_mul]
    rw [hmid]
    exact ih z

lemma cocycleProdGen_scheduleMap_det (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (k : ℕ) :
    (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z k).det = 1 := by
  induction k with
  | zero => simp [cocycleProdGen]
  | succ k ih =>
    rw [cocycleProdGen, Matrix.det_mul, scheduleDerivMat_det, ih, one_mul]

lemma sineRad_coe (x : ℝ) : sineRad (x : RadianCircle) = Real.sin x := rfl

lemma cosRad_coe (x : ℝ) : cosRad (x : RadianCircle) = Real.cos x := rfl

lemma scheduleLiftIter_proj (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (n : ℕ)
    (z_lift : ℝ × ℝ) :
    ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift)) =
      (⟨(i₀.val + n) % d.period, Nat.mod_lt _ d.period_pos⟩,
        radianLiftProj (scheduleLiftIter A d i₀.val n z_lift)) := by
  induction n with
  | zero =>
    ext <;> simp [scheduleLiftIter, Nat.mod_eq_of_lt i₀.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, scheduleLiftIter]
    simp only [scheduleMap, scheduleLift, radianLiftProj]
    have hent : d.entry ((i₀.val + n) % d.period) = d.entry (i₀.val + (n : ℤ)).natAbs := by
      have hcast : (i₀.val + (n : ℤ)).natAbs = i₀.val + n := by omega
      rw [hcast]
      exact SineSchedule.entry_mod_period d (i₀.val + n)
    refine Prod.ext (Fin.ext (by simp [Nat.add_assoc])) (Prod.ext ?_ rfl)
    rw [sineRad_coe, hent]
    set q := (scheduleLiftIter A d (↑↑i₀) n z_lift).1
    set p := (scheduleLiftIter A d (↑↑i₀) n z_lift).2
    set c := A * d.entry (↑↑i₀ + (n : ℤ)).natAbs * Real.sin q
    have hq2 : (2 * q + c - p : ℝ) = q + q - p + c := by ring
    rw [hq2]
    change (q : RadianCircle) + (q : RadianCircle) - (p : RadianCircle) + (c : RadianCircle) =
      ((q + q - p + c : ℝ) : RadianCircle)
    simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub]

lemma scheduleLiftDerivIter_eq_cocycleProdGen (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (n : ℕ) (z_lift : ℝ × ℝ) :
    scheduleLiftDerivIter A d i₀.val n z_lift =
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj z_lift) n := by
  induction n with
  | zero => simp [scheduleLiftDerivIter, cocycleProdGen]
  | succ n ih =>
    rw [scheduleLiftDerivIter, cocycleProdGen, ih, scheduleLiftIter_proj]
    congr 1
    simp only [scheduleLiftDeriv, scheduleDerivMat, radianLiftProj]
    have hent : d.entry ((i₀.val + n) % d.period) = d.entry (i₀.val + (n : ℤ)).natAbs := by
      have hcast : (i₀.val + (n : ℤ)).natAbs = i₀.val + n := by omega
      rw [hcast]
      exact SineSchedule.entry_mod_period d (i₀.val + n)
    rw [cosRad_coe, hent]

end SmallParameterStandardMap.Rigidity.R10
