module

public import SmallParameterStandardMap.Rigidity.R08.Step1b_AxDifferential
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section

/-!
# Track 5 (`R08`, Stage 1c, `≤ 600` lines): Holomorphic/Meromorphic Germs & Ax Corollaries

Builds the differential field `(MeroGerm z₀, meroGermDeriv z₀)` of meromorphic germs at `z₀ : ℂ`
with constant field `ℂ`, instantiates the one-variable Ax exponential inequality (`R08` L32–44),
and proves the single-scale and relative two-scale algebraic independence corollaries (`R08`
L53–62, L101–107).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra Filter IntermediateField Topology
open scoped BigOperators Cardinal IntermediateField.algebraAdjoinAdjoin Polynomial

/-! ### 1. Holomorphic and meromorphic germs at `z₀ : ℂ` -/

section HoloMeroGerms

/-- The subring of holomorphic function germs at `z₀ : ℂ` inside `Filter.Germ (𝓝 z₀) ℂ`. -/
def HoloGerm (z₀ : ℂ) : Subring (Filter.Germ (𝓝 z₀) ℂ) where
  carrier := { g | ∃ f : ℂ → ℂ, AnalyticAt ℂ f z₀ ∧ (f : Filter.Germ (𝓝 z₀) ℂ) = g }
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    exact ⟨fun z => f₁ z + f₂ z, hf₁.add hf₂, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun z => -f z, hf.neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    exact ⟨fun z => f₁ z * f₂ z, hf₁.mul hf₂, rfl⟩

/-- Construct a holomorphic germ from a function analytic at `z₀`. -/
def mkHoloGerm {z₀ : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀) : HoloGerm z₀ :=
  ⟨(f : Filter.Germ (𝓝 z₀) ℂ), f, hf, rfl⟩

lemma mkHoloGerm_eq_iff {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    mkHoloGerm f hf = mkHoloGerm g hg ↔ f =ᶠ[𝓝 z₀] g := by
  simp [mkHoloGerm, Subtype.ext_iff, Filter.Germ.coe_eq]

/-- Evaluation of a holomorphic germ at its center `z₀`. -/
def evalHoloGerm (z₀ : ℂ) : HoloGerm z₀ →+* ℂ where
  toFun g := g.1.liftOn (fun f => f z₀) (fun _ _ h => h.eq_of_nhds)
  map_one' := rfl
  map_mul' a b := by rcases a with ⟨_, f, hf, rfl⟩; rcases b with ⟨_, g, hg, rfl⟩; rfl
  map_zero' := rfl
  map_add' a b := by rcases a with ⟨_, f, hf, rfl⟩; rcases b with ⟨_, g, hg, rfl⟩; rfl

@[simp]
lemma evalHoloGerm_mk {z₀ : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀) :
    evalHoloGerm z₀ (mkHoloGerm f hf) = f z₀ := rfl

instance instAlgebraComplexHoloGerm (z₀ : ℂ) : Algebra ℂ (HoloGerm z₀) :=
  RingHom.toAlgebra
    { toFun := fun c => mkHoloGerm (fun _ => c) analyticAt_const
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma algebraMap_holoGerm (z₀ c : ℂ) :
    algebraMap ℂ (HoloGerm z₀) c = mkHoloGerm (fun _ => c) analyticAt_const := rfl

instance instNontrivialHoloGerm (z₀ : ℂ) : Nontrivial (HoloGerm z₀) :=
  ⟨⟨0, 1, fun h => (zero_ne_one (α := ℂ)) (by simpa using congrArg (evalHoloGerm z₀) h)⟩⟩

instance instNoZeroDivisorsHoloGerm (z₀ : ℂ) : NoZeroDivisors (HoloGerm z₀) :=
  ⟨fun {a b} hab => by
    rcases a with ⟨_, f, hf, rfl⟩; rcases b with ⟨_, g, hg, rfl⟩
    have hmul : (fun z => f z * g z) =ᶠ[𝓝 z₀] (fun _ => (0 : ℂ)) :=
      (mkHoloGerm_eq_iff (hf.mul hg) analyticAt_const).mp hab
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with hf0 | hfne
    · exact Or.inl ((mkHoloGerm_eq_iff hf analyticAt_const).mpr hf0)
    · right
      have hg0_punct : ∀ᶠ z in 𝓝[≠] z₀, g z = 0 := by
        filter_upwards [hfne, hmul.filter_mono nhdsWithin_le_nhds] with z hfz hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz
      have hg0 : ∀ᶠ z in 𝓝 z₀, g z = 0 :=
        hg.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun hgne => by
          have hfalse : ∀ᶠ z in 𝓝[≠] z₀, False := by
            filter_upwards [hg0_punct, hgne] with z h0 hne; exact hne h0
          have hne : (𝓝[≠] z₀).NeBot := inferInstance
          exact hne.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
      exact (mkHoloGerm_eq_iff hg analyticAt_const).mpr hg0⟩

instance instIsDomainHoloGerm (z₀ : ℂ) : IsDomain (HoloGerm z₀) :=
  NoZeroDivisors.to_isDomain _

/-- Complex differentiation on `HoloGerm z₀` as a `ℂ`-derivation. -/
def holoGermDeriv (z₀ : ℂ) : Derivation ℂ (HoloGerm z₀) (HoloGerm z₀) where
  toFun g :=
    ⟨g.1.liftOn (fun f => (deriv f : Filter.Germ (𝓝 z₀) ℂ))
        (fun _ _ h => Filter.Germ.coe_eq.mpr h.deriv),
      by rcases g with ⟨_, f, hf, rfl⟩; exact ⟨deriv f, hf.deriv, rfl⟩⟩
  map_add' a b := by
    rcases a with ⟨_, f, hf, rfl⟩; rcases b with ⟨_, g, hg, rfl⟩
    apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    exact deriv_add hfz.differentiableAt hgz.differentiableAt
  map_smul' c a := by
    rcases a with ⟨_, f, hf, rfl⟩
    apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
    change deriv (fun z => c * f z) =ᶠ[𝓝 z₀] fun z => c * deriv f z
    filter_upwards [hf.eventually_analyticAt] with z hfz
    exact deriv_const_mul c hfz.differentiableAt
  map_one_eq_zero' := by
    apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z => deriv_const z (1 : ℂ)
  leibniz' a b := by
    rcases a with ⟨_, f, hf, rfl⟩; rcases b with ⟨_, g, hg, rfl⟩
    apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
    change deriv (fun z => f z * g z) =ᶠ[𝓝 z₀] fun z => f z * deriv g z + g z * deriv f z
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    rw [deriv_fun_mul hfz.differentiableAt hgz.differentiableAt]; ring

@[simp]
lemma holoGermDeriv_mk {z₀ : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀) :
    holoGermDeriv z₀ (mkHoloGerm f hf) = mkHoloGerm (deriv f) hf.deriv := rfl

/-- The field of meromorphic germs at `z₀ : ℂ`. -/
abbrev MeroGerm (z₀ : ℂ) := FractionRing (HoloGerm z₀)

/-- Complex differentiation extended uniquely to `MeroGerm z₀`. -/
def meroGermDeriv (z₀ : ℂ) : Derivation ℂ (MeroGerm z₀) (MeroGerm z₀) :=
  have : Algebra.FormallyEtale (HoloGerm z₀) (MeroGerm z₀) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (HoloGerm z₀))
  extendDerivationOfFormallyEtale ((Algebra.linearMap (HoloGerm z₀) (MeroGerm z₀)).compDer (holoGermDeriv z₀))

@[simp]
lemma meroGermDeriv_algebraMap (z₀ : ℂ) (a : HoloGerm z₀) :
    meroGermDeriv z₀ (algebraMap (HoloGerm z₀) (MeroGerm z₀) a) =
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermDeriv z₀ a) := by
  have : Algebra.FormallyEtale (HoloGerm z₀) (MeroGerm z₀) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (HoloGerm z₀))
  exact extendDerivationOfFormallyEtale_algebraMap
    ((Algebra.linearMap (HoloGerm z₀) (MeroGerm z₀)).compDer (holoGermDeriv z₀)) a

/-- Every meromorphic germ with zero derivative is constant (`ker (meroGermDeriv z₀) = ℂ`). -/
theorem meroGermDeriv_eq_zero_iff (z₀ : ℂ) (x : MeroGerm z₀) :
    meroGermDeriv z₀ x = 0 → ∃ c : ℂ, x = algebraMap ℂ (MeroGerm z₀) c := by
  intro hx0
  obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective (A := HoloGerm z₀) x
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hb_M : algebraMap (HoloGerm z₀) (MeroGerm z₀) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀))).mpr hb_ne
  rw [derivation_div (meroGermDeriv z₀) _ hb_M, div_eq_zero_iff] at hx0
  have hnum0 : algebraMap (HoloGerm z₀) (MeroGerm z₀)
      (b * holoGermDeriv z₀ a - a * holoGermDeriv z₀ b) = 0 := by
    simpa [map_sub, map_mul, meroGermDeriv_algebraMap] using hx0.resolve_right (pow_ne_zero 2 hb_M)
  have hab_der : b * holoGermDeriv z₀ a - a * holoGermDeriv z₀ b = 0 :=
    (IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)) (by simpa using hnum0)
  rcases a with ⟨_, f, hf, rfl⟩; rcases b with ⟨_, g, hg, rfl⟩
  have hfg_der : (fun z => g z * deriv f z - f z * deriv g z) =ᶠ[𝓝 z₀] (fun _ => (0 : ℂ)) :=
    (mkHoloGerm_eq_iff ((hg.mul hf.deriv).sub (hf.mul hg.deriv)) analyticAt_const).mp hab_der
  have hball_ev : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      g z * deriv f z - f z * deriv g z = 0 := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt, hfg_der] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hball_ev
  have hf_on : AnalyticOnNhd ℂ f (Metric.ball z₀ r) := fun z hz => (hball hz).1
  have hg_on : AnalyticOnNhd ℂ g (Metric.ball z₀ r) := fun z hz => (hball hz).2.1
  obtain ⟨w₀, hw₀_mem, hgw₀_ne⟩ : ∃ w₀ ∈ Metric.ball z₀ r, g w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hb_ne ((mkHoloGerm_eq_iff hg analyticAt_const).mpr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr_pos) hall))
  have hopen_nz : IsOpen { z ∈ Metric.ball z₀ r | g z ≠ 0 } :=
    hg_on.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_nz w₀ ⟨hw₀_mem, hgw₀_ne⟩
  have hquot_diff : DifferentiableOn ℂ (fun z => f z / g z) (Metric.ball w₀ δ) := fun z hz => by
    have hzm := hδ_sub hz
    exact ((hf_on z hzm.1).differentiableAt.div (hg_on z hzm.1).differentiableAt hzm.2).differentiableWithinAt
  have hquot_der0 : ∀ z ∈ Metric.ball w₀ δ, deriv (fun z => f z / g z) z = 0 := fun z hz => by
    have hzm := hδ_sub hz
    rw [deriv_fun_div (hf_on z hzm.1).differentiableAt (hg_on z hzm.1).differentiableAt hzm.2]
    have hnum : deriv f z * g z - f z * deriv g z = 0 := by linear_combination (hball hzm.1).2.2
    rw [hnum, zero_div]
  obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball w₀ δ).isPreconnected hquot_diff hquot_der0
  have heq_sub : (fun z => f z - c * g z) =ᶠ[𝓝 w₀] 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hδ_pos) fun z hz => ?_
    have hmul := (div_eq_iff (hδ_sub hz).2).mp (hc z hz)
    change f z - c * g z = 0; linear_combination hmul
  have heq_ball : Set.EqOn (fun z => f z - c * g z) 0 (Metric.ball z₀ r) :=
    (hf_on.sub (analyticOnNhd_const.mul hg_on)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z₀ r).isPreconnected hw₀_mem heq_sub
  have hab_c : mkHoloGerm f hf = algebraMap ℂ (HoloGerm z₀) c * mkHoloGerm g hg :=
    (mkHoloGerm_eq_iff hf (analyticAt_const.mul hg)).mpr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr_pos) fun z hz => sub_eq_zero.mp (heq_ball hz))
  refine ⟨c, ?_⟩
  change algebraMap (HoloGerm z₀) (MeroGerm z₀) (mkHoloGerm g hg) ≠ 0 at hb_M
  change algebraMap (HoloGerm z₀) (MeroGerm z₀) (mkHoloGerm f hf) /
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (mkHoloGerm g hg) = _
  rw [hab_c, map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀),
    mul_div_cancel_right₀ _ hb_M]

/-- Coordinate germ `z ↦ z` at `z₀`. -/
def holoGermVar (z₀ : ℂ) : HoloGerm z₀ := mkHoloGerm id analyticAt_id

@[simp]
lemma holoGermDeriv_var (z₀ : ℂ) : holoGermDeriv z₀ (holoGermVar z₀) = 1 := by
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun z => congrFun deriv_id'' z

/-- Exponential germ `exp(i u)` of a holomorphic germ `u`. -/
def holoGermExpI {z₀ : ℂ} (u : HoloGerm z₀) : HoloGerm z₀ :=
  ⟨u.1.liftOn (fun f => (fun z => Complex.exp (Complex.I * f z) : Filter.Germ (𝓝 z₀) ℂ))
      (fun _ _ h => Filter.Germ.coe_eq.mpr (h.mono fun z hz => by simp [hz])),
    by
      rcases u with ⟨_, f, hf, rfl⟩
      exact ⟨fun z => Complex.exp (Complex.I * f z),
        analyticAt_cexp.comp (analyticAt_const.mul hf), rfl⟩⟩

lemma holoGermExpI_ne_zero {z₀ : ℂ} (u : HoloGerm z₀) : holoGermExpI u ≠ 0 := by
  rcases u with ⟨_, f, hf, rfl⟩
  intro h0
  exact Complex.exp_ne_zero (Complex.I * f z₀) (congrArg (evalHoloGerm z₀) h0)

lemma holoGermExpI_add {z₀ : ℂ} (u v : HoloGerm z₀) :
    holoGermExpI (u + v) = holoGermExpI u * holoGermExpI v := by
  rcases u with ⟨_, f, hf, rfl⟩; rcases v with ⟨_, g, hg, rfl⟩
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  refine Filter.Eventually.of_forall fun z => ?_
  change Complex.exp (Complex.I * (f z + g z)) =
    Complex.exp (Complex.I * f z) * Complex.exp (Complex.I * g z)
  rw [mul_add, Complex.exp_add]

lemma holoGermExpI_zero (z₀ : ℂ) : holoGermExpI (0 : HoloGerm z₀) = 1 := by
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun z => by simp

lemma holoGermExpI_neg_mul {z₀ : ℂ} (u : HoloGerm z₀) :
    holoGermExpI (-u) * holoGermExpI u = 1 := by
  rw [← holoGermExpI_add, neg_add_cancel, holoGermExpI_zero]

lemma holoGermExpI_const (z₀ c : ℂ) :
    holoGermExpI (algebraMap ℂ (HoloGerm z₀) c) =
      algebraMap ℂ (HoloGerm z₀) (Complex.exp (Complex.I * c)) := rfl

lemma holoGermExpI_zsmul {z₀ : ℂ} (u : HoloGerm z₀) (m : ℤ) :
    algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (m • u)) =
      (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI u)) ^ m := by
  have hnat : ∀ n : ℕ, holoGermExpI (n • u) = (holoGermExpI u) ^ n := fun n => by
    induction n with
    | zero => simp [holoGermExpI_zero]
    | succ n ih => rw [add_nsmul, one_nsmul, holoGermExpI_add, ih, pow_succ]
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, hnat n, zpow_natCast, map_pow]
  | negSucc n =>
    simp only [negSucc_zsmul, zpow_negSucc]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_pow, ← map_mul, ← hnat (n + 1), ← holoGermExpI_add, neg_add_cancel,
      holoGermExpI_zero, map_one]

lemma holoGermDeriv_expI {z₀ : ℂ} (u : HoloGerm z₀) :
    holoGermDeriv z₀ (holoGermExpI u) =
      algebraMap ℂ (HoloGerm z₀) Complex.I * holoGermDeriv z₀ u * holoGermExpI u := by
  rcases u with ⟨_, f, hf, rfl⟩
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt] with z hfz
  have hd : HasDerivAt (fun w => Complex.exp (Complex.I * f w))
      (Complex.exp (Complex.I * f z) * (Complex.I * deriv f z)) z :=
    (hfz.differentiableAt.hasDerivAt.const_mul Complex.I).cexp
  rw [hd.deriv]; ring

/-- Sine and cosine germs defined algebraically via `holoGermExpI`. -/
def holoGermSin {z₀ : ℂ} (u : HoloGerm z₀) : HoloGerm z₀ :=
  algebraMap ℂ (HoloGerm z₀) (2 * Complex.I)⁻¹ * (holoGermExpI u - holoGermExpI (-u))

def holoGermCos {z₀ : ℂ} (u : HoloGerm z₀) : HoloGerm z₀ :=
  algebraMap ℂ (HoloGerm z₀) (2 : ℂ)⁻¹ * (holoGermExpI u + holoGermExpI (-u))

lemma holoGermExpI_quadratic {z₀ : ℂ} (u : HoloGerm z₀) :
    (holoGermExpI u) ^ 2 -
      algebraMap ℂ (HoloGerm z₀) (2 * Complex.I) * holoGermSin u * holoGermExpI u - 1 = 0 := by
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hmul : algebraMap ℂ (HoloGerm z₀) (2 * Complex.I) * holoGermSin u =
      holoGermExpI u - holoGermExpI (-u) := by
    rw [holoGermSin, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h2I, map_one, one_mul]
  rw [hmul]; linear_combination holoGermExpI_neg_mul u

lemma evalHoloGerm_sin {z₀ : ℂ} (u : HoloGerm z₀) :
    evalHoloGerm z₀ (holoGermSin u) = Complex.sin (evalHoloGerm z₀ u) := by
  rcases u with ⟨_, f, hf, rfl⟩
  change (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * f z₀) - Complex.exp (Complex.I * -f z₀)) =
    Complex.sin (f z₀)
  rw [Complex.sin, mul_inv, Complex.inv_I,
    show Complex.I * -f z₀ = -f z₀ * Complex.I by ring,
    show Complex.I * f z₀ = f z₀ * Complex.I by ring]; ring

lemma evalHoloGerm_cos {z₀ : ℂ} (u : HoloGerm z₀) :
    evalHoloGerm z₀ (holoGermCos u) = Complex.cos (evalHoloGerm z₀ u) := by
  rcases u with ⟨_, f, hf, rfl⟩
  change (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * f z₀) + Complex.exp (Complex.I * -f z₀)) =
    Complex.cos (f z₀)
  rw [Complex.cos,
    show Complex.I * -f z₀ = -f z₀ * Complex.I by ring,
    show Complex.I * f z₀ = f z₀ * Complex.I by ring]; ring

end HoloMeroGerms

/-! ### 2. Holomorphic Ax exponential inequality and algebraic independence corollaries -/

section AxCorollaries

/-- **One-Variable Holomorphic Ax Exponential Inequality** (`R08` L32–44):
For `r > 0` holomorphic germs `u_1, ..., u_r` at `z₀`, `ℚ`-linearly independent modulo `ℂ`,
`trdeg ℂ ℂ(u, exp(i u)) ≥ r + 1`. -/
theorem holoGerm_ax_trdeg_ge {z₀ : ℂ} {r : ℕ} (hr : 0 < r) (u : Fin r → HoloGerm z₀)
    (hind : ∀ m : Fin r → ℤ, m ≠ 0 → holoGermDeriv z₀ (∑ j : Fin r, m j • u j) ≠ 0) :
    ((r + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ
        (Set.range (fun j => algebraMap (HoloGerm z₀) (MeroGerm z₀) (u j)) ∪
          Set.range (fun j => algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (u j))))) := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀)
  refine ax_exponential_trdeg_ge (meroGermDeriv z₀) (meroGermDeriv_eq_zero_iff z₀)
    Complex.I_ne_zero hr (fun j => ι (u j)) (fun j => ι (holoGermExpI (u j)))
    (fun j => (map_ne_zero_iff _ hι_inj).mpr (holoGermExpI_ne_zero (u j)))
    (fun j => by
      rw [meroGermDeriv_algebraMap, meroGermDeriv_algebraMap, holoGermDeriv_expI,
        map_mul, map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)])
    (fun m hm => by
      have hsum : (∑ j : Fin r, (m j : MeroGerm z₀) * ι (u j)) = ι (∑ j : Fin r, m j • u j) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [zsmul_eq_mul]
      rw [hsum, meroGermDeriv_algebraMap]
      exact (map_ne_zero_iff _ hι_inj).mpr (hind m hm))

private lemma isAlgebraic_of_adjoin_eq_top {F K : Type*} [Field F] [Field K] [Algebra F K]
    (S : Set K) (hS : ∀ y ∈ S, IsAlgebraic F y) (htop : IntermediateField.adjoin F S = ⊤) :
    Algebra.IsAlgebraic F K := by
  have : Algebra.IsAlgebraic F (IntermediateField.adjoin F S) :=
    IntermediateField.isAlgebraic_adjoin fun y hy => (hS y hy).isIntegral
  refine ⟨fun y => ?_⟩
  obtain ⟨P, hP_ne, hP0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F)
    (⟨y, htop.symm ▸ trivial⟩ : IntermediateField.adjoin F S)
  have h1 := congrArg (algebraMap (IntermediateField.adjoin F S) K) hP0
  rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at h1
  exact ⟨P, hP_ne, h1⟩

/-- If every element of `K` is algebraic over `k(u_1, ..., u_r)` and `trdeg k K ≥ r`, then `u` is
algebraically independent over `k` (`R08` L61). -/
theorem algebraicIndependent_of_trdeg_ge_of_algebraic
    {k M : Type*} [Field k] [Field M] [Algebra k M] {r : ℕ}
    (u : Fin r → M) (K : IntermediateField k M) (huK : ∀ j, u j ∈ K)
    (halg : ∀ x ∈ K, IsAlgebraic (IntermediateField.adjoin k (Set.range u)) x)
    (htr : (r : Cardinal) ≤ Algebra.trdeg k K) :
    AlgebraicIndependent k u := by
  classical
  let F := IntermediateField.adjoin k (Set.range u)
  have hFK : F ≤ K := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact huK j)
  let _ : Algebra F K := (IntermediateField.inclusion hFK).toRingHom.toAlgebra
  have : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hFK_alg : Algebra.IsAlgebraic F K := ⟨fun x => by
    obtain ⟨P, hP_ne, hP0⟩ := halg x.1 x.2
    refine ⟨P, hP_ne, (algebraMap K M).injective ?_⟩
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]; exact hP0⟩
  have htr_F : (r : Cardinal) ≤ Algebra.trdeg k F := by
    have hadd := trdeg_add_eq (A := K) k F
    rw [trdeg_eq_zero_iff.mpr hFK_alg, add_zero] at hadd; exact hadd.symm ▸ htr
  let R₀ := Algebra.adjoin k (Set.range u)
  have hR₀F : Algebra.IsAlgebraic R₀ F := IsLocalization.isAlgebraic _ (nonZeroDivisors R₀)
  have htr_R₀ : (r : Cardinal) ≤ Algebra.trdeg k R₀ := by
    have hadd := trdeg_add_eq (A := F) k R₀
    rw [trdeg_eq_zero_iff.mpr hR₀F, add_zero] at hadd; exact hadd.symm ▸ htr_F
  let uR : Fin r → R₀ := fun j => ⟨u j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range uR) = ⊤ := eq_top_iff.mpr fun x _ => by
    have hsub : R₀ ≤ (Algebra.adjoin k (Set.range uR)).map R₀.val :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact ⟨uR j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩)
    obtain ⟨y, hy, hyx⟩ := hsub x.2
    exact Subtype.ext hyx ▸ hy
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range uR)) R₀ :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x, htop.symm ▸ trivial⟩ : Algebra.adjoin k (Set.range uR))⟩
  obtain ⟨B, hB_sub, hB_tb⟩ := exists_isTranscendenceBasis_subset (R := k) (A := R₀) (Set.range uR)
  have hB_fin : B.Finite := (Set.finite_range uR).subset hB_sub
  let SB : Finset R₀ := hB_fin.toFinset
  let SU : Finset R₀ := Finset.univ.image uR
  have hSB_sub : SB ⊆ SU := fun x hx => by
    obtain ⟨j, rfl⟩ := hB_sub (hB_fin.mem_toFinset.mp hx)
    exact Finset.mem_image_of_mem uR (Finset.mem_univ j)
  have hcard_ge : r ≤ SB.card := by
    have hmk : #B = (SB.card : Cardinal) := by
      rw [← Cardinal.mk_coe_finset (s := SB)]
      exact Cardinal.mk_congr
        { toFun := fun x => ⟨x.1, hB_fin.mem_toFinset.mpr x.2⟩
          invFun := fun x => ⟨x.1, hB_fin.mem_toFinset.mp x.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have htr_B : (SB.card : Cardinal) = Algebra.trdeg k R₀ := by
      rw [← hmk, hB_tb.cardinalMk_eq_trdeg]
    exact_mod_cast (htr_B ▸ htr_R₀)
  have hcard_le : SU.card ≤ r := by
    simpa [SU] using Finset.card_image_le (f := uR) (s := Finset.univ)
  have hSB_le_SU : SB.card ≤ SU.card := Finset.card_le_card hSB_sub
  have hSB_eq_SU : SB = SU := Finset.eq_of_subset_of_card_le hSB_sub (by omega)
  have huR_inj : Function.Injective uR := by
    have h := Finset.card_image_iff.mp (show (Finset.univ.image uR).card = (Finset.univ : Finset (Fin r)).card by
      rw [Finset.card_fin]; exact show SU.card = r by omega)
    intro i j hij; exact h (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hB_eq : B = Set.range uR := by
    ext x; rw [← hB_fin.mem_toFinset]; change x ∈ SB ↔ _; rw [hSB_eq_SU]; simp [SU]
  let e : Fin r ≃ B := Equiv.ofBijective (fun j => ⟨uR j, hB_eq ▸ ⟨j, rfl⟩⟩)
    ⟨fun i j h => huR_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨j, rfl⟩ := hB_eq ▸ hx; exact ⟨j, rfl⟩⟩
  have huR_ind : AlgebraicIndependent k uR := hB_tb.1.comp e e.injective
  exact huR_ind.map' (f := R₀.val) Subtype.val_injective

/-- If `sin u ∈ F`, then `exp(i u)` is algebraic of degree `≤ 2` over `F` (`R08` L61). -/
lemma isAlgebraic_expI_of_sin_mem {z₀ : ℂ} (F : IntermediateField ℂ (MeroGerm z₀))
    (u : HoloGerm z₀)
    (hsin : algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermSin u) ∈ F) :
    IsAlgebraic F (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI u)) := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let sF : F := ⟨algebraMap ℂ (MeroGerm z₀) (2 * Complex.I) * ι (holoGermSin u),
    F.mul_mem (F.algebraMap_mem (2 * Complex.I)) hsin⟩
  let P : F[X] := Polynomial.X ^ 2 - Polynomial.C sF * Polynomial.X - 1
  refine ⟨P, fun hP0 => by simpa [P, Polynomial.coeff_one] using congrArg (fun q : F[X] => q.coeff 2) hP0, ?_⟩
  have hq := congrArg ι (holoGermExpI_quadratic u)
  simp only [ι, map_sub, map_pow, map_mul, map_one, map_zero,
    ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at hq
  simp only [P, sF, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
  exact hq

private lemma trdeg_tower (K L : Type) [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L] :
    Algebra.trdeg ℂ K + Algebra.trdeg K L = Algebra.trdeg ℂ L :=
  trdeg_add_eq (A := L) ℂ K

/-- If `u_1, ..., u_r` are `ℚ`-linear combinations modulo `ℂ` of `x_1, ..., x_N`, then
`ℂ(u, exp(i u))` is algebraic over `ℂ(x, exp(i x))` (`R08` L61). -/
theorem single_scale_trdeg_ge {z₀ : ℂ} {N r : ℕ} (hr : 0 < r)
    (x : Fin N → HoloGerm z₀) (u : Fin r → HoloGerm z₀)
    (hind : ∀ m : Fin r → ℤ, m ≠ 0 → holoGermDeriv z₀ (∑ l : Fin r, m l • u l) ≠ 0)
    (hspan : ∃ D : ℕ, 0 < D ∧ ∀ l : Fin r, ∃ (Q : Fin N → ℤ) (c : ℂ),
      (D : ℕ) • u l = (∑ i : Fin N, Q i • x i) + algebraMap ℂ (HoloGerm z₀) c) :
    ((r + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ
        (Set.range (fun i => algebraMap (HoloGerm z₀) (MeroGerm z₀) (x i)) ∪
          Set.range (fun i => algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermExpI (x i))))) := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let Kx := IntermediateField.adjoin ℂ
    (Set.range (fun i => ι (x i)) ∪ Set.range (fun i => ι (holoGermExpI (x i))))
  let Ku := IntermediateField.adjoin ℂ
    (Set.range (fun l => ι (u l)) ∪ Set.range (fun l => ι (holoGermExpI (u l))))
  let Kjoin : IntermediateField ℂ (MeroGerm z₀) := Kx ⊔ Ku
  have hKx_le : Kx ≤ Kjoin := le_sup_left
  have hKu_le : Ku ≤ Kjoin := le_sup_right
  let _ : Algebra Kx Kjoin := (IntermediateField.inclusion hKx_le).toRingHom.toAlgebra
  let _ : Algebra Ku Kjoin := (IntermediateField.inclusion hKu_le).toRingHom.toAlgebra
  have : IsScalarTower ℂ Kx Kjoin := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ Ku Kjoin := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨D, hD_pos, hD⟩ := hspan
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hu_mem : ∀ l : Fin r, ι (u l) ∈ Kx := fun l => by
    obtain ⟨Q, c, hQl⟩ := hD l
    have h1 := congrArg ι hQl
    rw [map_nsmul, map_add, map_sum, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)] at h1
    have hrhs : (∑ i : Fin N, ι (Q i • x i)) + algebraMap ℂ (MeroGerm z₀) c ∈ Kx := by
      refine Kx.add_mem (Kx.sum_mem fun i _ => ?_) (Kx.algebraMap_mem c)
      rw [map_zsmul, zsmul_eq_mul]
      exact Kx.mul_mem (by rw [← map_intCast (algebraMap ℂ (MeroGerm z₀))]; exact Kx.algebraMap_mem _)
        (IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i, rfl⟩))
    rw [nsmul_eq_mul, ← map_natCast (algebraMap ℂ (MeroGerm z₀))] at h1
    have hinv : algebraMap ℂ (MeroGerm z₀) (D : ℂ)⁻¹ *
        (algebraMap ℂ (MeroGerm z₀) (D : ℂ) * ι (u l)) = ι (u l) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul]
    rw [← hinv, h1]; exact Kx.mul_mem (Kx.algebraMap_mem _) hrhs
  have hexp_alg : ∀ l : Fin r, IsAlgebraic Kx (⟨ι (holoGermExpI (u l)),
      hKu_le (IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨l, rfl⟩))⟩ : Kjoin) := fun l => by
    obtain ⟨Q, c, hQl⟩ := hD l
    have hpow : (ι (holoGermExpI (u l))) ^ D =
        algebraMap ℂ (MeroGerm z₀) (Complex.exp (Complex.I * c)) *
          ∏ i : Fin N, (ι (holoGermExpI (x i))) ^ (Q i) := by
      have hexp_sum : ∀ s : Finset (Fin N),
          holoGermExpI (∑ i ∈ s, Q i • x i) = ∏ i ∈ s, holoGermExpI (Q i • x i) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [holoGermExpI_zero]
        | insert a s has ih =>
          rw [Finset.sum_insert has, Finset.prod_insert has, holoGermExpI_add, ih]
      have h1 : ι (holoGermExpI ((D : ℕ) • u l)) = (ι (holoGermExpI (u l))) ^ D := by
        simpa [natCast_zsmul] using holoGermExpI_zsmul (u l) (D : ℤ)
      rw [← h1, hQl, holoGermExpI_add, holoGermExpI_const, hexp_sum, map_mul, map_prod,
        ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀), mul_comm]
      congr 1; exact Finset.prod_congr rfl fun i _ => holoGermExpI_zsmul (x i) (Q i)
    have hprod_mem : algebraMap ℂ (MeroGerm z₀) (Complex.exp (Complex.I * c)) *
        ∏ i : Fin N, (ι (holoGermExpI (x i))) ^ (Q i) ∈ Kx :=
      Kx.mul_mem (Kx.algebraMap_mem _) (Kx.prod_mem fun i _ =>
        Kx.toSubfield.zpow_mem (IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)) (Q i))
    let aKx : Kx := ⟨_, hprod_mem⟩
    let P : Kx[X] := Polynomial.X ^ D - Polynomial.C aKx
    refine ⟨P, fun hP0 => by
        simpa [P, Polynomial.coeff_C, hD_pos.ne'] using congrArg (fun q : Kx[X] => q.coeff D) hP0, ?_⟩
    apply Subtype.ext
    simp only [P, aKx, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change ι (holoGermExpI (u l)) ^ D - aKx.1 = 0
    rw [hpow]; exact sub_self _
  have hKx_alg : Algebra.IsAlgebraic Kx Kjoin := by
    let S : Set Kjoin :=
      Set.range (fun l => ⟨ι (u l), hKu_le (IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨l, rfl⟩))⟩) ∪
      Set.range (fun l => ⟨ι (holoGermExpI (u l)), hKu_le (IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨l, rfl⟩))⟩)
    have hS_alg : ∀ y ∈ S, IsAlgebraic Kx y := by
      rintro y (⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact isAlgebraic_algebraMap (⟨ι (u l), hu_mem l⟩ : Kx)
      · exact hexp_alg l
    have htop : IntermediateField.adjoin Kx S = ⊤ := eq_top_iff.mpr fun y _ => by
      let T : IntermediateField ℂ (MeroGerm z₀) :=
        ((IntermediateField.adjoin Kx S).restrictScalars ℂ).map Kjoin.val
      have hle : Kjoin ≤ T := sup_le
        (fun a ha => ⟨algebraMap Kx Kjoin ⟨a, ha⟩,
          IntermediateField.algebraMap_mem (IntermediateField.adjoin Kx S) ⟨a, ha⟩, rfl⟩)
        (IntermediateField.adjoin_le_iff.mpr <| by
          rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
          · exact ⟨_, IntermediateField.subset_adjoin Kx S (Or.inl ⟨l, rfl⟩), rfl⟩
          · exact ⟨_, IntermediateField.subset_adjoin Kx S (Or.inr ⟨l, rfl⟩), rfl⟩)
      obtain ⟨z, hz, hzy⟩ := hle y.2
      exact Subtype.ext hzy ▸ hz
    exact isAlgebraic_of_adjoin_eq_top S hS_alg htop
  have htr_Kx : Algebra.trdeg ℂ Kx = Algebra.trdeg ℂ Kjoin := by
    have hadd := trdeg_tower Kx Kjoin
    rw [trdeg_eq_zero_iff.mpr hKx_alg, add_zero] at hadd; exact hadd
  have htr_Ku_le : Algebra.trdeg ℂ Ku ≤ Algebra.trdeg ℂ Kjoin := by
    rw [← trdeg_tower Ku Kjoin]; exact le_self_add
  exact (holoGerm_ax_trdeg_ge hr u hind).trans (htr_Ku_le.trans_eq htr_Kx.symm)

/-- Passing from a base field `K₁` to any algebraic overfield `k_alg` inside an overfield `Ω`
preserves the transcendence degree of `K₂ / K₁` (`R08` L53, L106). -/
theorem trdeg_adjoin_eq_of_isAlgebraic_base
    {K₁ Ω : Type*} [Field K₁] [Field Ω] [Algebra K₁ Ω]
    (K₂ k_alg : IntermediateField K₁ Ω) [Algebra.IsAlgebraic K₁ k_alg] :
    Algebra.trdeg k_alg (IntermediateField.adjoin k_alg (K₂ : Set Ω)) =
      Algebra.trdeg K₁ K₂ := by
  let Kjoin : IntermediateField K₁ Ω :=
    (IntermediateField.adjoin k_alg (K₂ : Set Ω)).restrictScalars K₁
  have hK₂_le : K₂ ≤ Kjoin := fun x hx => IntermediateField.subset_adjoin k_alg (K₂ : Set Ω) hx
  have hk_le : k_alg ≤ Kjoin := fun x hx =>
    IntermediateField.algebraMap_mem (IntermediateField.adjoin k_alg (K₂ : Set Ω)) ⟨x, hx⟩
  let _ : Algebra K₂ Kjoin := (IntermediateField.inclusion hK₂_le).toRingHom.toAlgebra
  let _ : Algebra k_alg Kjoin := (IntermediateField.inclusion hk_le).toRingHom.toAlgebra
  have : IsScalarTower K₁ K₂ Kjoin := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K₁ k_alg Kjoin := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK₂_alg : Algebra.IsAlgebraic K₂ Kjoin := by
    let Sk : Set Kjoin := Set.range (fun a : k_alg => (⟨a.1, hk_le a.2⟩ : Kjoin))
    have hSk_alg : ∀ y ∈ Sk, IsAlgebraic K₂ y := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨P, hP_mon, hP0⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K₁) a).isIntegral
      have ha' : IsIntegral K₁ (⟨a.1, hk_le a.2⟩ : Kjoin) :=
        ⟨P, hP_mon, by
          rw [← Polynomial.aeval_def] at hP0 ⊢
          have h1 := congrArg (algebraMap k_alg Kjoin) hP0
          rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at h1; exact h1⟩
      exact (ha'.tower_top (A := K₂)).isAlgebraic
    have htop : IntermediateField.adjoin K₂ Sk = ⊤ := eq_top_iff.mpr fun y _ => by
      let T₀ : IntermediateField K₁ Ω :=
        ((IntermediateField.adjoin K₂ Sk).restrictScalars K₁).map Kjoin.val
      let T : IntermediateField k_alg Ω :=
        T₀.toSubfield.toIntermediateField fun a =>
          ⟨⟨a.1, hk_le a.2⟩, IntermediateField.subset_adjoin K₂ Sk ⟨a, rfl⟩, rfl⟩
      have hle : IntermediateField.adjoin k_alg (K₂ : Set Ω) ≤ T :=
        IntermediateField.adjoin_le_iff.mpr fun x hx =>
          ⟨algebraMap K₂ Kjoin ⟨x, hx⟩,
            IntermediateField.algebraMap_mem (IntermediateField.adjoin K₂ Sk) ⟨x, hx⟩, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hle y.2
      exact Subtype.ext hzy ▸ hz
    exact isAlgebraic_of_adjoin_eq_top Sk hSk_alg htop
  have h1 := trdeg_add_eq (A := Kjoin) K₁ K₂
  rw [trdeg_eq_zero_iff.mpr hK₂_alg, add_zero] at h1
  have h2 := trdeg_add_eq (A := Kjoin) K₁ k_alg
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic K₁ k_alg), zero_add] at h2
  exact h2.trans h1.symm

/-- Tower lower bound for the relative two-scale setting (`R08` L101–107). -/
theorem relative_trdeg_ge_of_add_le
    {M : Type*} [Field M] [Algebra ℂ M]
    (K_old K_all : IntermediateField ℂ M) (hle : K_old ≤ K_all) [FinTrdeg ℂ K_old]
    {r : ℕ} (hadd : Algebra.trdeg ℂ K_old + (r : Cardinal) ≤ Algebra.trdeg ℂ K_all) :
    let _ : Algebra K_old K_all := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    (r : Cardinal) ≤ Algebra.trdeg K_old K_all := by
  let _ : Algebra K_old K_all := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower ℂ K_old K_all := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℂ K_old)
  rw [← trdeg_add_eq (A := K_all) ℂ K_old, hd] at hadd
  by_contra hnot
  have hlt_r : Algebra.trdeg K_old K_all < (r : Cardinal) := not_le.mp hnot
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.mp (hlt_r.trans (Cardinal.natCast_lt_aleph0))
  rw [he] at hadd hlt_r
  have h1 : d + r ≤ d + e := by exact_mod_cast hadd
  have h2 : e < r := by exact_mod_cast hlt_r
  omega

end AxCorollaries

end SmallParameterStandardMap.Rigidity.R08
