module

public import SmallParameterStandardMap.Convergence.R27.Step8a1b2c_MarkedChartSystem

@[expose] public section

/-!
# R27 Step 8a2a1 (`R27` 2π-Lift Invariance & Measurable Crossing Evaluator `evalMark`)

Constructs the 2π-lift invariance of `CanonicalStableCurve` and the jointly measurable
crossing evaluator `evalMark : MarkCode → ℝ → LabeledCrossing γ`:
1. `radianLiftProj_eq_iff_exists_two_pi_int`, `canonicalStableCurve_shift_two_pi`, and
   `canonicalStableCurve_shift_two_pi_props`: shifting `z_lift` by `(2π m₁, 2π m₂)` shifts
   `C.Γ j t` by `(2π (m₁ + j (m₁ - m₂)), 2π (m₂ + j (m₁ - m₂)))`, preserving torus projection,
   all derivatives, `curveCompSeq`, and `curveShearSeries`.
2. `defaultCrossing`, `evalMark`, `evalMark_eq_of_goodMark`, and `measurable_evalMark_encode`.
3. `evalMark_align`: verifies all 8 alignment clauses of `R26SamplingBridge.evalRow_align` /
   `evalCol_align` on `mkMarkedChartSystem`.
4. `evalMark_sameCrossingClass_of_isCanonicalRecentering`: `evalMark` agrees modulo integer
   date shift with `IsCanonicalRecentering`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.Rigidity.R23

/-! ## 1. 2π-lift shift invariance of `CanonicalStableCurve` -/

lemma radianLiftProj_eq_iff_exists_two_pi_int (z₁ z₂ : ℝ × ℝ) :
    radianLiftProj z₁ = radianLiftProj z₂ ↔
      ∃ m₁ m₂ : ℤ, z₂ = (z₁.1 + (m₁ : ℝ) * (2 * Real.pi), z₁.2 + (m₂ : ℝ) * (2 * Real.pi)) := by
  have hcircle : ∀ a b : ℝ,
      (QuotientAddGroup.mk a : RadianCircle) = QuotientAddGroup.mk b ↔
        ∃ m : ℤ, b = a + (m : ℝ) * (2 * Real.pi) := fun a b => by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 : (m : ℝ) * (2 * Real.pi) = -a + b := by simpa [zsmul_eq_mul] using hm
      linarith
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      simp [zsmul_eq_mul]
  constructor
  · intro h
    obtain ⟨m₁, hm₁⟩ := (hcircle z₁.1 z₂.1).mp (congrArg Prod.fst h)
    obtain ⟨m₂, hm₂⟩ := (hcircle z₁.2 z₂.2).mp (congrArg Prod.snd h)
    exact ⟨m₁, m₂, Prod.ext hm₁ hm₂⟩
  · rintro ⟨m₁, m₂, rfl⟩
    exact Prod.ext ((hcircle z₁.1 _).mpr ⟨m₁, rfl⟩) ((hcircle z₁.2 _).mpr ⟨m₂, rfl⟩)

private lemma scheduleLift_add_two_pi (A : ℝ) (d : SineSchedule) (k : ℤ)
    (z : ℝ × ℝ) (a b : ℤ) :
    scheduleLift A d k (z.1 + (a : ℝ) * (2 * Real.pi), z.2 + (b : ℝ) * (2 * Real.pi)) =
      ((scheduleLift A d k z).1 + ((2 * a - b : ℤ) : ℝ) * (2 * Real.pi),
       (scheduleLift A d k z).2 + (a : ℝ) * (2 * Real.pi)) := by
  have hsin : Real.sin (z.1 + (a : ℝ) * (2 * Real.pi)) = Real.sin z.1 :=
    Real.sin_add_int_mul_two_pi z.1 a
  apply Prod.ext
  · dsimp [scheduleLift]; rw [hsin]; push_cast; ring
  · dsimp [scheduleLift]

private lemma scheduleLiftDeriv_add_two_pi (A : ℝ) (d : SineSchedule) (k : ℤ)
    (z : ℝ × ℝ) (a b : ℤ) :
    scheduleLiftDeriv A d k (z.1 + (a : ℝ) * (2 * Real.pi), z.2 + (b : ℝ) * (2 * Real.pi)) =
      scheduleLiftDeriv A d k z := by
  have hcos : Real.cos (z.1 + (a : ℝ) * (2 * Real.pi)) = Real.cos z.1 :=
    Real.cos_add_int_mul_two_pi z.1 a
  unfold scheduleLiftDeriv
  rw [hcos]

private lemma scheduleLiftIter_add_two_pi (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z : ℝ × ℝ) (m₁ m₂ : ℤ) :
    ∀ n : ℕ,
      scheduleLiftIter A d i₀ n (z.1 + (m₁ : ℝ) * (2 * Real.pi), z.2 + (m₂ : ℝ) * (2 * Real.pi)) =
        ((scheduleLiftIter A d i₀ n z).1 + ((m₁ + (n : ℤ) * (m₁ - m₂) : ℤ) : ℝ) * (2 * Real.pi),
         (scheduleLiftIter A d i₀ n z).2 + ((m₂ + (n : ℤ) * (m₁ - m₂) : ℤ) : ℝ) * (2 * Real.pi))
  | 0 => by simp [scheduleLiftIter]
  | n + 1 => by
      simp only [scheduleLiftIter, scheduleLiftIter_add_two_pi A d i₀ z m₁ m₂ n]
      rw [scheduleLift_add_two_pi]
      apply Prod.ext <;> push_cast <;> ring

private lemma scheduleLiftDerivIter_add_two_pi (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z : ℝ × ℝ) (m₁ m₂ : ℤ) :
    ∀ n : ℕ,
      scheduleLiftDerivIter A d i₀ n
        (z.1 + (m₁ : ℝ) * (2 * Real.pi), z.2 + (m₂ : ℝ) * (2 * Real.pi)) =
      scheduleLiftDerivIter A d i₀ n z
  | 0 => rfl
  | n + 1 => by
      simp only [scheduleLiftDerivIter,
        scheduleLiftIter_add_two_pi A d i₀ z m₁ m₂ n,
        scheduleLiftDeriv_add_two_pi,
        scheduleLiftDerivIter_add_two_pi A d i₀ z m₁ m₂ n]

/-- Shifting the lift basepoint `z_lift` of a `CanonicalStableCurve` to any `z₀` with the same
torus projection `radianLiftProj z₀ = radianLiftProj z_lift` yields a `CanonicalStableCurve` at
`z₀` with identical torus projection, all derivatives, complement sequence, and shear series. -/
noncomputable def canonicalStableCurve_shift_two_pi {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z_lift z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z_lift E Y d₀)
    (hz : radianLiftProj z_lift = radianLiftProj z₀) :
    CanonicalStableCurve A d i₀ z₀ E Y d₀ := by
  let h_ex := (radianLiftProj_eq_iff_exists_two_pi_int z_lift z₀).mp hz
  let m₁ : ℤ := h_ex.choose
  let m₂ : ℤ := h_ex.choose_spec.choose
  have hz₀ : z₀ = (z_lift.1 + (m₁ : ℝ) * (2 * Real.pi), z_lift.2 + (m₂ : ℝ) * (2 * Real.pi)) :=
    h_ex.choose_spec.choose_spec
  let sh : ℤ → ℝ × ℝ := fun j =>
    (((m₁ + j * (m₁ - m₂) : ℤ) : ℝ) * (2 * Real.pi),
     ((m₂ + j * (m₁ - m₂) : ℤ) : ℝ) * (2 * Real.pi))
  refine
    { Γ := fun j t => C.Γ j t + sh j
      analytic := fun j => (C.analytic j).add analyticOnNhd_const
      base := by
        simp only [C.base, sh, zero_mul, add_zero]
        exact hz₀.symm
      vel0 := by
        have hd : deriv (fun t => C.Γ 0 t + sh 0) 0 = deriv (C.Γ 0) 0 :=
          (((C.analytic 0 0 trivial).differentiableAt.hasDerivAt).add_const (sh 0)).deriv
        rw [hd, C.vel0]
      transport := fun j t => by
        have htr := C.transport j t
        have hstep := scheduleLift_add_two_pi A d (i₀ + j) (C.Γ j t)
          (m₁ + j * (m₁ - m₂)) (m₂ + j * (m₁ - m₂))
        change C.Γ (j + 1) t + sh (j + 1) = scheduleLift A d (i₀ + j) (C.Γ j t + sh j)
        rw [htr]
        have heq_in : C.Γ j t + sh j =
            ((C.Γ j t).1 + ((m₁ + j * (m₁ - m₂) : ℤ) : ℝ) * (2 * Real.pi),
             (C.Γ j t).2 + ((m₂ + j * (m₁ - m₂) : ℤ) : ℝ) * (2 * Real.pi)) := rfl
        rw [heq_in, hstep]
        apply Prod.ext
        · dsimp only [sh, Prod.fst_add]; push_cast; ring
        · dsimp only [sh, Prod.snd_add]; push_cast; ring
      decay := fun t => by
        obtain ⟨c, hc, K, hK⟩ := C.decay t
        refine ⟨c, hc, K, fun n => ?_⟩
        have hdiff : (C.Γ (n : ℤ) t + sh (n : ℤ)) - scheduleLiftIter A d i₀ n z₀ =
            C.Γ (n : ℤ) t - scheduleLiftIter A d i₀ n z_lift := by
          rw [hz₀, scheduleLiftIter_add_two_pi]
          apply Prod.ext <;> dsimp [sh] <;> ring
        rw [hdiff]; exact hK n
      normalization := fun t => by
        refine (C.normalization t).congr fun n => ?_
        have hdiff : (C.Γ (n : ℤ) t + sh (n : ℤ)) - scheduleLiftIter A d i₀ n z₀ =
            C.Γ (n : ℤ) t - scheduleLiftIter A d i₀ n z_lift := by
          rw [hz₀, scheduleLiftIter_add_two_pi]
          apply Prod.ext <;> dsimp [sh] <;> ring
        have hder : scheduleLiftDerivIter A d i₀ n z₀ = scheduleLiftDerivIter A d i₀ n z_lift := by
          rw [hz₀]; exact scheduleLiftDerivIter_add_two_pi A d i₀ z_lift m₁ m₂ n
        rw [hdiff, hder] }

lemma canonicalStableCurve_shift_two_pi_props {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z_lift z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z_lift E Y d₀)
    (hz : radianLiftProj z_lift = radianLiftProj z₀) :
    let C' := canonicalStableCurve_shift_two_pi C hz
    (∀ t, radianLiftProj (C'.Γ 0 t) = radianLiftProj (C.Γ 0 t)) ∧
    (∀ j t, deriv (C'.Γ j) t = deriv (C.Γ j) t) ∧
    (∀ B j t, curveCompSeq B C' j t = curveCompSeq B C j t) ∧
    (∀ B t, curveShearSeries B C' t = curveShearSeries B C t) := by
  dsimp only [canonicalStableCurve_shift_two_pi]
  set h_ex := (radianLiftProj_eq_iff_exists_two_pi_int z_lift z₀).mp hz
  set m₁ : ℤ := h_ex.choose
  set m₂ : ℤ := h_ex.choose_spec.choose
  set sh : ℤ → ℝ × ℝ := fun j =>
    (((m₁ + j * (m₁ - m₂) : ℤ) : ℝ) * (2 * Real.pi),
     ((m₂ + j * (m₁ - m₂) : ℤ) : ℝ) * (2 * Real.pi))
  have hproj : ∀ t, radianLiftProj (C.Γ 0 t + sh 0) = radianLiftProj (C.Γ 0 t) := fun t =>
    ((radianLiftProj_eq_iff_exists_two_pi_int (C.Γ 0 t) (C.Γ 0 t + sh 0)).mpr
      ⟨m₁, m₂, by apply Prod.ext <;> simp [sh]⟩).symm
  have hderiv : ∀ j t, deriv (fun s => C.Γ j s + sh j) t = deriv (C.Γ j) t := fun j t =>
    (((C.analytic j t trivial).differentiableAt.hasDerivAt).add_const (sh j)).deriv
  have hcomp : ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (j : ℤ) (t : ℝ),
      curveCompSeq B (canonicalStableCurve_shift_two_pi C hz) j t = curveCompSeq B C j t :=
    fun B j t => by
      dsimp only [curveCompSeq, canonicalStableCurve_shift_two_pi]
      rw [hderiv j t]
  have hshear : ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
      curveShearSeries B (canonicalStableCurve_shift_two_pi C hz) t = curveShearSeries B C t := by
    intro B t
    have hstep : ∀ (i : ℕ) (s : ℝ),
        curveShearStep B (canonicalStableCurve_shift_two_pi C hz) i s = curveShearStep B C i s := by
      intro i s
      unfold curveShearStep
      rw [hcomp B ((i : ℤ) + 1) s, hcomp B (i : ℤ) s]
      have hM : scheduleLiftDeriv A d (i₀ + (i : ℤ))
          ((canonicalStableCurve_shift_two_pi C hz).Γ (i : ℤ) s) =
          scheduleLiftDeriv A d (i₀ + (i : ℤ)) (C.Γ (i : ℤ) s) :=
        scheduleLiftDeriv_add_two_pi A d (i₀ + (i : ℤ)) (C.Γ (i : ℤ) s)
          (m₁ + (i : ℤ) * (m₁ - m₂)) (m₂ + (i : ℤ) * (m₁ - m₂))
      rw [hM]
    unfold curveShearSeries
    congr 1; funext i
    rw [show curveShearStep B (canonicalStableCurve_shift_two_pi C hz) i = curveShearStep B C i from
      funext (hstep i)]
  exact ⟨hproj, hderiv, hcomp, hshear⟩

/-! ## 2. Measurable crossing evaluator `evalMark` and alignment on `mkMarkedChartSystem` -/

/-- Default fallback `LabeledCrossing γ` used outside `markGoodMark`. -/
noncomputable def defaultCrossing (γ : ℝ) : LabeledCrossing γ where
  label :=
    { schedule := .constant
      scale := 1
      multiplier := 1
      valid_schedule := Or.inl rfl
      scale_pos := one_pos
      multiplier_ne_zero := one_ne_zero }
  point := (⟨0, by simp [SineSchedule.period]⟩, (0, 0))
  E := (1, 0)
  Y := (0, 1)
  bracket_one := by simp [det2]

/-- Crossing evaluator `evalMark u x : LabeledCrossing γ` recentering mark `u` at canonical
parameter `x : ℝ` using `frameFamily (markFIdx u) (markA u)`. -/
noncomputable def evalMark (γ : ℝ) (D_24 : Set ℝ)
    (frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (u : MarkCode) (x : ℝ) : LabeledCrossing γ :=
  if hu : u ∈ markGoodMark γ D_24 frameFamily then
    let hph := hu.2.2.choose
    let d := markSched γ (markIsAlt u)
    let i₀ : Fin d.period := ⟨markPhase u, hph⟩
    let z₀ := canonicalRadianLift (markQP u)
    let B := frameFamily (markFIdx u) (markA u)
    let z_x : Fin d.period × RadianTorus :=
      (i₀, radianLiftProj (borelGamma (markA u) d i₀.val z₀ (markY u) 0 x))
    let Y_x := borelGammaDeriv (markA u) d i₀.val z₀ (markY u) 0 x
    let E_x := borelCurveE B (markA u) d i₀ z₀ (markY u) x
    if hbr : markMul u * det2 E_x Y_x = 1 then
      { label :=
          { schedule := d
            scale := markA u
            multiplier := markMul u
            valid_schedule := markSched_valid γ (markIsAlt u)
            scale_pos := hu.1
            multiplier_ne_zero := by
              intro h0; rw [h0, zero_mul] at hbr; exact zero_ne_one hbr }
        point := z_x
        E := E_x
        Y := Y_x
        bracket_one := hbr }
    else defaultCrossing γ
  else defaultCrossing γ

lemma evalMark_bracket_one_of_goodMark {γ : ℝ} {D_24 : Set ℝ}
    {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (hR23 : RegularProfilesProp)
    {u : MarkCode} (hu : u ∈ markGoodMark γ D_24 frameFamily) (x : ℝ) :
    let hph := hu.2.2.choose
    let d := markSched γ (markIsAlt u)
    let i₀ : Fin d.period := ⟨markPhase u, hph⟩
    let z₀ := canonicalRadianLift (markQP u)
    let B := frameFamily (markFIdx u) (markA u)
    let Y_x := borelGammaDeriv (markA u) d i₀.val z₀ (markY u) 0 x
    let E_x := borelCurveE B (markA u) d i₀ z₀ (markY u) x
    markMul u * det2 E_x Y_x = 1 := by
  intro hph d i₀ z₀ B Y_x E_x
  have hA := hu.1
  have hBdet_ne := hB_det (markFIdx u) (markA u) hA
  have hBdet_eq : B.det = markMul u := hu.2.2.choose_spec.1
  have hE_eq := hu.2.2.choose_spec.2.1
  have hgood := hu.2.2.choose_spec.2.2
  let χ₀ : ℝ := hgood.1.2.choose
  have hreg : IsScheduleRegular (markA u) d (i₀, radianLiftProj z₀) (markE u) (markY u) χ₀ := by
    rw [radianLiftProj_canonicalRadianLift]
    exact (congrArg (fun e => IsScheduleRegular (markA u) d (i₀, markQP u) e (markY u) χ₀)
      hE_eq).mpr hgood.1.2.choose_spec
  have hbr : B.det * det2 (markE u) (markY u) = 1 :=
    (congrArg (fun e => B.det * det2 e (markY u) = 1) hE_eq).mpr hgood.1.1
  obtain ⟨⟨C, hC_sum, _⟩, _, _, _⟩ :=
    (hR23.1 d (markA u) B hA hBdet_ne).1 (i₀, radianLiftProj z₀) z₀ (markE u) (markY u) χ₀ rfl hreg hbr
  have hY_eq : Y_x = deriv (C.Γ 0) x :=
    (borelShearSeries_eq_of_regular hR23 hA hBdet_ne hbr hreg C).1 0 x
  have hY_ne : Y_x ≠ 0 := by rw [hY_eq]; exact (hC_sum x).1
  have hfc : B.det * det2 (frameComp B Y_x) Y_x = 1 := frameComp_bracket_one hBdet_ne hY_ne
  dsimp only [E_x, borelCurveE]
  change markMul u * det2 (frameComp B Y_x +
    borelCurveCoeffC B (markA u) d i₀ z₀ (markY u) x • Y_x) Y_x = 1
  have hdet_add : det2 (frameComp B Y_x +
      borelCurveCoeffC B (markA u) d i₀ z₀ (markY u) x • Y_x) Y_x =
      det2 (frameComp B Y_x) Y_x := by
    dsimp [det2]; ring
  rw [hdet_add, ← hBdet_eq]
  exact hfc

lemma evalMark_eq_of_goodMark {γ : ℝ} {D_24 : Set ℝ}
    {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (hR23 : RegularProfilesProp)
    {u : MarkCode} (hu : u ∈ markGoodMark γ D_24 frameFamily) (x : ℝ) :
    let hph := hu.2.2.choose
    let d := markSched γ (markIsAlt u)
    let i₀ : Fin d.period := ⟨markPhase u, hph⟩
    let z₀ := canonicalRadianLift (markQP u)
    let B := frameFamily (markFIdx u) (markA u)
    (evalMark γ D_24 frameFamily u x).label.schedule = d ∧
    (evalMark γ D_24 frameFamily u x).label.scale = markA u ∧
    (evalMark γ D_24 frameFamily u x).label.multiplier = markMul u ∧
    (evalMark γ D_24 frameFamily u x).point.1.val = markPhase u ∧
    (evalMark γ D_24 frameFamily u x).point.2 =
      radianLiftProj (borelGamma (markA u) d i₀.val z₀ (markY u) 0 x) ∧
    (evalMark γ D_24 frameFamily u x).E = borelCurveE B (markA u) d i₀ z₀ (markY u) x ∧
    (evalMark γ D_24 frameFamily u x).Y = borelGammaDeriv (markA u) d i₀.val z₀ (markY u) 0 x := by
  intro hph d i₀ z₀ B
  have hbr' : markMul u * det2 (borelCurveE B (markA u) d i₀ z₀ (markY u) x)
      (borelGammaDeriv (markA u) d i₀.val z₀ (markY u) 0 x) = 1 :=
    evalMark_bracket_one_of_goodMark hB_det hR23 hu x
  have hev : evalMark γ D_24 frameFamily u x =
      { label :=
          { schedule := d
            scale := markA u
            multiplier := markMul u
            valid_schedule := markSched_valid γ (markIsAlt u)
            scale_pos := hu.1
            multiplier_ne_zero := by
              intro h0; rw [h0, zero_mul] at hbr'; exact zero_ne_one hbr' }
        point := (i₀, radianLiftProj (borelGamma (markA u) d i₀.val z₀ (markY u) 0 x))
        E := borelCurveE B (markA u) d i₀ z₀ (markY u) x
        Y := borelGammaDeriv (markA u) d i₀.val z₀ (markY u) 0 x
        bracket_one := hbr' } := by
    unfold evalMark
    simp only [hu, ↓reduceDIte]
    dsimp only [d, i₀, z₀, B] at hbr' ⊢
    simp only [hbr', ↓reduceDIte]
  rw [hev]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma measurable_evalMark_encode {γ : ℝ} {D_24 : Set ℝ}
    {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (hD24 : D_24.Countable) :
    Measurable (fun p : MarkCode × ℝ => (evalMark γ D_24 frameFamily p.1 p.2).encode) := by
  refine measurable_of_mark_fiber_prod fun fIdx isAlt ph => ?_
  set d := markSched γ isAlt
  by_cases hph : ph < d.period
  · set i₀ : Fin d.period := ⟨ph, hph⟩
    let S_good : Set (MarkCode × ℝ) := Prod.fst ⁻¹' markGoodMark γ D_24 frameFamily
    have hS_good : MeasurableSet S_good :=
      measurable_fst (measurableSet_markGoodMark γ D_24 frameFamily hB_ana hD24)
    have hA_m : Measurable (fun p : MarkCode × ℝ => markA p.1) := measurable_markA.comp measurable_fst
    have hmul_m : Measurable (fun p : MarkCode × ℝ => markMul p.1) := measurable_markMul.comp measurable_fst
    have hz₀_m : Measurable (fun p : MarkCode × ℝ => canonicalRadianLift (markQP p.1)) :=
      measurable_canonicalRadianLift.comp (measurable_markQP.comp measurable_fst)
    have hY_m : Measurable (fun p : MarkCode × ℝ => markY p.1) := measurable_markY.comp measurable_fst
    have hB_m : ∀ r c : Fin 2, Measurable (fun p : MarkCode × ℝ => safeBFam (frameFamily fIdx) (markA p.1) r c) :=
      fun r c => (measurable_safeBFam_entry (hB_ana fIdx) r c).comp hA_m
    have hΓ_m : Measurable (fun p : MarkCode × ℝ =>
        borelGamma (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2) :=
      measurable_borelGamma hA_m hz₀_m hY_m measurable_snd d i₀.val 0
    have hYx_m : Measurable (fun p : MarkCode × ℝ =>
        borelGammaDeriv (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2) :=
      measurable_borelGammaDeriv hA_m hz₀_m hY_m measurable_snd d i₀.val 0
    have hc_m : Measurable (fun p : MarkCode × ℝ =>
        borelCurveCoeffC (safeBFam (frameFamily fIdx) (markA p.1)) (markA p.1) d i₀
          (canonicalRadianLift (markQP p.1)) (markY p.1) p.2) :=
      measurable_borelCurveCoeffC hB_m hA_m hz₀_m hY_m measurable_snd i₀
    have hEx_m : Measurable (fun p : MarkCode × ℝ =>
        borelCurveE (safeBFam (frameFamily fIdx) (markA p.1)) (markA p.1) d i₀
          (canonicalRadianLift (markQP p.1)) (markY p.1) p.2) := by
      have hfc_m : Measurable (fun p : MarkCode × ℝ =>
          frameComp (safeBFam (frameFamily fIdx) (markA p.1))
            (borelGammaDeriv (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2)) :=
        measurable_frameComp hB_m hYx_m
      exact hfc_m.add (hc_m.smul hYx_m)
    let br_fn : MarkCode × ℝ → ℝ := fun p =>
      markMul p.1 * det2
        (borelCurveE (safeBFam (frameFamily fIdx) (markA p.1)) (markA p.1) d i₀
          (canonicalRadianLift (markQP p.1)) (markY p.1) p.2)
        (borelGammaDeriv (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2)
    have hbr_m : Measurable br_fn :=
      hmul_m.mul (((measurable_fst.comp hEx_m).mul (measurable_snd.comp hYx_m)).sub
        ((measurable_snd.comp hEx_m).mul (measurable_fst.comp hYx_m)))
    let raw_enc : MarkCode × ℝ → CrossingCode := fun p =>
      (d.isAlternating, markA p.1, markMul p.1, ph,
        radianLiftProj (borelGamma (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2),
        borelCurveE (safeBFam (frameFamily fIdx) (markA p.1)) (markA p.1) d i₀
          (canonicalRadianLift (markQP p.1)) (markY p.1) p.2,
        borelGammaDeriv (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2)
    have hraw_m : Measurable raw_enc :=
      measurable_const.prodMk (hA_m.prodMk (hmul_m.prodMk (measurable_const.prodMk
        ((measurable_radianLiftProj.comp hΓ_m).prodMk (hEx_m.prodMk hYx_m)))))
    refine ⟨fun p => if p ∈ S_good ∧ br_fn p = 1 then raw_enc p else (defaultCrossing γ).encode,
      Measurable.ite (hS_good.inter (measurableSet_eq_fun hbr_m measurable_const)) hraw_m measurable_const, ?_⟩
    rintro ⟨⟨fIdx', isAlt', A', a_m', ph', qp', E', Y'⟩, x⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    rcases h1 with rfl; rcases h2 with rfl; rcases h3 with rfl
    unfold evalMark
    by_cases hu : (fIdx', isAlt', A', a_m', ph', qp', E', Y') ∈ markGoodMark γ D_24 frameFamily
    · have hsf : safeBFam (frameFamily fIdx') A' = frameFamily fIdx' A' := by
        dsimp [safeBFam]; split_ifs with hA; rfl; exact False.elim (hA hu.1)
      simp only [hu, ↓reduceDIte, S_good, Set.mem_preimage, true_and, br_fn, raw_enc,
        markFIdx, markIsAlt, markA, markMul, markPhase, markQP, markY, hsf]
      dsimp only [d, i₀]
      split_ifs with h
      · simp only [h, ↓reduceDIte]; rfl
      · simp only [h, ↓reduceDIte]
    · simp only [hu, ↓reduceDIte, S_good, Set.mem_preimage, false_and, ↓reduceIte]
  · refine ⟨fun _ => (defaultCrossing γ).encode, measurable_const, ?_⟩
    rintro ⟨u, x⟩ _ h2 h3
    have hnot : u ∉ markGoodMark γ D_24 frameFamily := fun hu =>
      hph (by rw [← h3]; dsimp [d]; rw [← h2]; exact hu.2.2.choose)
    simp [evalMark, hnot]

/-- Alignment of `evalMark` with `mkMarkedChartSystem` (`R26SamplingBridge.evalRow_align`). -/
theorem evalMark_align {γ R : ℝ} {D_24 : Set ℝ}
    {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (hR : 0 < R) (hD24 : D_24.Countable) (hR23 : RegularProfilesProp)
    (hV_star : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ (A : ℝ), 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
            IsScheduleRegular A d w E_w Y_w χ_w →
            V_star (scheduleMap A d w) =
              matApp (scheduleDerivMat A d w) (V_star w) + (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)))
    {u u' : MarkCode} {x x' : ℝ}
    (hu : u ∈ (mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star).GoodMark)
    (hu' : u' ∈ (mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star).GoodMark)
    (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R)
    (hchart : (mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star).chartIdx u' =
      (mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star).chartIdx u) :
    let C := mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star
    let ev := evalMark γ D_24 frameFamily
    (ev u' x').label.schedule = (ev u x).label.schedule ∧
    (ev u' x').point.1.val = (ev u x).point.1.val ∧
    (ev u x).point.2 + radianLiftProj (C.Γ_R u' x' - C.Γ_R u x) = (ev u' x').point.2 ∧
    (ev u x).label.scale = C.k_scale u ∧
    (ev u' x').label.scale = C.k_scale u' ∧
    (ev u x).Y = C.Y_R u x ∧
    (ev u' x').Y = C.Y_R u' x' ∧
    |(ev u' x').label.multiplier - (ev u x).label.multiplier| ≤
      markFrameDetLip frameFamily hB_ana hB_det (C.chartIdx u) *
        |C.k_scale u' - C.k_scale u| := by
  intro C ev
  have hev := evalMark_eq_of_goodMark hB_det hR23 hu x
  have hev' := evalMark_eq_of_goodMark hB_det hR23 hu' x'
  obtain ⟨halt, hph_eq, _⟩ := same_markChartIdx_eq hB_ana hB_det hu.2.2.choose hu'.2.2.choose hchart
  have hΓ_Y : ∀ {v : MarkCode} (hv : v ∈ markGoodMark γ D_24 frameFamily) {s : ℝ} (hs : s ∈ Icc (-R) R),
      let hph := hv.2.2.choose
      let d := markSched γ (markIsAlt v)
      let i₀ : Fin d.period := ⟨markPhase v, hph⟩
      let z₀ := canonicalRadianLift (markQP v)
      C.Γ_R v s = borelGamma (markA v) d i₀.val z₀ (markY v) 0 s ∧
      C.Y_R v s = borelGammaDeriv (markA v) d i₀.val z₀ (markY v) 0 s := by
    intro v hv s hs
    dsimp only
    have hA := hv.1
    have hBdet := hB_det (markFIdx v) (markA v) hA
    have hgood := hv.2.2.choose_spec.2.2; have hE_eq := hv.2.2.choose_spec.2.1
    let χ₀ : ℝ := hgood.1.2.choose
    have hreg : IsScheduleRegular (markA v) (markSched γ (markIsAlt v))
        (⟨markPhase v, hv.2.2.choose⟩, radianLiftProj (canonicalRadianLift (markQP v)))
        (markE v) (markY v) χ₀ := by
      rw [radianLiftProj_canonicalRadianLift]
      exact (congrArg (fun e => IsScheduleRegular (markA v) (markSched γ (markIsAlt v))
        (⟨markPhase v, hv.2.2.choose⟩, markQP v) e (markY v) χ₀) hE_eq).mpr hgood.1.2.choose_spec
    have hbr : (frameFamily (markFIdx v) (markA v)).det * det2 (markE v) (markY v) = 1 :=
      (congrArg (fun e => (frameFamily (markFIdx v) (markA v)).det * det2 e (markY v) = 1)
        hE_eq).mpr hgood.1.1
    obtain ⟨C_v, _, _, _, _, hIcc, _, _⟩ := markPhiC_single_curve_props hB_ana hB_det hR hR23 hv
    have hΓC := (borelGamma_eq_of_regular hR23 hA hBdet hbr hreg).2 C_v 0 s
    have hYC := (borelShearSeries_eq_of_regular hR23 hA hBdet hbr hreg C_v).1 0 s
    refine ⟨?_, ?_⟩
    · rw [C.Γ_R_eq hv hs, hΓC]; exact (hIcc s hs).1
    · rw [C.Y_R_eq hv hs, hYC]; exact (hIcc s hs).2.1
  obtain ⟨hΓ_u, hY_u⟩ := hΓ_Y hu hx
  obtain ⟨hΓ_u', hY_u'⟩ := hΓ_Y hu' hx'
  have hrad_add : ∀ a b : ℝ × ℝ,
      radianLiftProj a + radianLiftProj (b - a) = radianLiftProj b := fun a b => by
    ext
    · change (QuotientAddGroup.mk a.1 : RadianCircle) + QuotientAddGroup.mk (b.1 - a.1) =
        QuotientAddGroup.mk b.1
      rw [← QuotientAddGroup.mk_add, add_sub_cancel]
    · change (QuotientAddGroup.mk a.2 : RadianCircle) + QuotientAddGroup.mk (b.2 - a.2) =
        QuotientAddGroup.mk b.2
      rw [← QuotientAddGroup.mk_add, add_sub_cancel]
  have hmul_lip := mkMarkedChartSystem_frameDet_lip hB_ana hB_det hR hu hu' hchart
  refine ⟨?_, ?_, ?_, hev.2.1, hev'.2.1, ?_, ?_, ?_⟩
  · rw [hev'.1, hev.1, halt]
  · rw [hev'.2.2.2.1, hev.2.2.2.1, hph_eq]
  · rw [hev.2.2.2.2.1, hev'.2.2.2.2.1, ← hΓ_u, ← hΓ_u', hrad_add]
  · rw [hev.2.2.2.2.2.2, hY_u]
  · rw [hev'.2.2.2.2.2.2, hY_u']
  · rw [hev'.2.2.1, hev.2.2.1]; exact hmul_lip

/-- If `u = (fIdx, X₀.encode) ∈ markGoodMark` and `IsCanonicalRecentering X₀ W t`, then
`SameCrossingClass (evalMark ... u t) W` (and `evalMark ... u t` is regular). -/
lemma evalMark_sameCrossingClass_of_isCanonicalRecentering {γ : ℝ} {D_24 : Set ℝ}
    {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (hR23 : RegularProfilesProp)
    {fIdx : ℕ} {X₀ W : LabeledCrossing γ} {t : ℝ}
    (hu : (fIdx, X₀.encode) ∈ markGoodMark γ D_24 frameFamily)
    (hrec : IsCanonicalRecentering X₀ W t) :
    SameCrossingClass (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t) W ∧
    ∃ χ_t : ℝ, IsScheduleRegular
      (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).label.scale
      (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).label.schedule
      (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).point
      (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).E
      (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).Y χ_t := by
  rcases hrec with ⟨z_lift, E_raw, χ₀, χ_t, C_raw, hbr_t, hz_lift, hreg₀, hreg_t, hsame⟩
  have hd_eq : markSched γ (markIsAlt (fIdx, X₀.encode)) = X₀.label.schedule := by
    rcases X₀.label.valid_schedule with h | h <;>
      simp [markSched, markIsAlt, LabeledCrossing.encode, h, SineSchedule.isAlternating]
  set B := frameFamily fIdx X₀.label.scale
  have hBdet_eq : B.det = X₀.label.multiplier := hu.2.2.choose_spec.1
  have hBdet_ne : B.det ≠ 0 := hB_det fIdx X₀.label.scale X₀.label.scale_pos
  set z₀ := canonicalRadianLift X₀.point.2
  have hz_proj : radianLiftProj z_lift = radianLiftProj z₀ := by
    rw [hz_lift, radianLiftProj_canonicalRadianLift]
  let C_sh := canonicalStableCurve_shift_two_pi C_raw hz_proj
  have hsh_props := canonicalStableCurve_shift_two_pi_props C_raw hz_proj
  let C_can : CanonicalStableCurve X₀.label.scale X₀.label.schedule X₀.point.1.val z₀
      X₀.E X₀.Y B.det :=
    { Γ := C_sh.Γ, analytic := C_sh.analytic, base := C_sh.base, vel0 := C_sh.vel0,
      transport := C_sh.transport, decay := C_sh.decay,
      normalization := fun s => by rw [hBdet_eq]; exact C_sh.normalization s }
  have hbr₀ : B.det * det2 X₀.E X₀.Y = 1 := by rw [hBdet_eq]; exact X₀.bracket_one
  have hreg₀' : IsScheduleRegular X₀.label.scale X₀.label.schedule
      (X₀.point.1, radianLiftProj z₀) X₀.E X₀.Y χ₀ := by
    rwa [radianLiftProj_canonicalRadianLift]
  have hΓ_t : borelGamma X₀.label.scale X₀.label.schedule X₀.point.1.val z₀ X₀.Y 0 t = C_can.Γ 0 t :=
    (borelGamma_eq_of_regular hR23 X₀.label.scale_pos hBdet_ne hbr₀ hreg₀').2 C_can 0 t
  have hY_t : borelGammaDeriv X₀.label.scale X₀.label.schedule X₀.point.1.val z₀ X₀.Y 0 t =
      deriv (C_raw.Γ 0) t := by
    have h1 := (borelShearSeries_eq_of_regular hR23 X₀.label.scale_pos hBdet_ne hbr₀ hreg₀' C_can).1 0 t
    exact h1.trans (hsh_props.2.1 0 t)
  have hrad_t : radianLiftProj (C_can.Γ 0 t) = radianLiftProj (C_raw.Γ 0 t) := hsh_props.1 t
  have hE_t : borelCurveE B X₀.label.scale X₀.label.schedule X₀.point.1 z₀ X₀.Y t = E_raw := by
    have h1 := (borelExpandingE_eq_of_regular hBdet_ne hreg_t (by rw [hBdet_eq]; exact hbr_t)).2.2
    have h2 : borelCurveE B X₀.label.scale X₀.label.schedule X₀.point.1 z₀ X₀.Y t =
        borelExpandingE B X₀.label.scale X₀.label.schedule
          (X₀.point.1, radianLiftProj (C_raw.Γ 0 t)) (deriv (C_raw.Γ 0) t) := by
      unfold borelCurveE
      rw [hΓ_t, hrad_t, hY_t]
    exact h2.trans h1
  let W_raw : LabeledCrossing γ :=
    { label := X₀.label
      point := (X₀.point.1, radianLiftProj (C_raw.Γ 0 t))
      E := E_raw
      Y := deriv (C_raw.Γ 0) t
      bracket_one := hbr_t }
  have hev_eq : evalMark γ D_24 frameFamily (fIdx, X₀.encode) t = W_raw := by
    have hprops := evalMark_eq_of_goodMark hB_det hR23 hu t
    have hgen : ∀ (d₁ d₂ : SineSchedule) (hd : d₁ = d₂) (i : Fin d₂.period)
        (hi : i.val < d₁.period) (A : ℝ) (z Y : ℝ × ℝ),
        borelGamma A d₁ i.val z Y 0 t = borelGamma A d₂ i.val z Y 0 t ∧
        borelGammaDeriv A d₁ i.val z Y 0 t = borelGammaDeriv A d₂ i.val z Y 0 t ∧
        borelCurveE B A d₁ ⟨i.val, hi⟩ z Y t = borelCurveE B A d₂ i z Y t := by
      intro d₁ d₂ hd i hi A z Y; subst hd; exact ⟨rfl, rfl, rfl⟩
    have hg := hgen _ X₀.label.schedule hd_eq X₀.point.1 hu.2.2.choose X₀.label.scale z₀ X₀.Y
    have hlab : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).label = X₀.label := by
      have hs : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).label.schedule = X₀.label.schedule :=
        hprops.1.trans hd_eq
      have hA : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).label.scale = X₀.label.scale :=
        hprops.2.1
      have hm : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).label.multiplier = X₀.label.multiplier :=
        hprops.2.2.1
      cases hL1 : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).label
      cases hL2 : X₀.label
      rw [hL1, hL2] at hs hA hm
      dsimp only at hs hA hm
      congr
    have hev_E : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).E = E_raw :=
      hprops.2.2.2.2.2.1.trans (hg.2.2.trans hE_t)
    have hev_Y : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).Y = deriv (C_raw.Γ 0) t :=
      hprops.2.2.2.2.2.2.trans (hg.2.1.trans hY_t)
    have hev_pt2 : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).point.2 =
        radianLiftProj (C_raw.Γ 0 t) := by
      have h1 : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).point.2 =
          radianLiftProj (borelGamma X₀.label.scale (markSched γ (markIsAlt (fIdx, X₀.encode)))
            X₀.point.1.val z₀ X₀.Y 0 t) := hprops.2.2.2.2.1
      rw [h1, hg.1, hΓ_t, hrad_t]
    have hev_pt1 : (evalMark γ D_24 frameFamily (fIdx, X₀.encode) t).point.1.val = X₀.point.1.val :=
      hprops.2.2.2.1
    cases hEv : evalMark γ D_24 frameFamily (fIdx, X₀.encode) t with
    | mk lab pt E Y br =>
      rw [hEv] at hlab hev_E hev_Y hev_pt2 hev_pt1
      have hlab' : lab = X₀.label := hlab
      subst hlab'
      have hpt : pt = (X₀.point.1, radianLiftProj (C_raw.Γ 0 t)) :=
        Prod.ext (Fin.ext hev_pt1) hev_pt2
      subst hpt; subst hev_E; subst hev_Y
      rfl
  rw [hev_eq]
  exact ⟨hsame, χ_t, hreg_t⟩

end SmallParameterStandardMap.R27.Step8
