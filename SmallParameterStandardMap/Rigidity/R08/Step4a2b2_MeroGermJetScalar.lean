module

public import SmallParameterStandardMap.Rigidity.R08.Step4a2b1_HoloBranchJetScalar

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4a2b2, `≤ 600` lines): Meromorphic Germ Identification of `jetScalar`

Identifies the holomorphic `jetScalar` constructed on a `SaddleBranch d` in `Step4a2b1` with the
algebraic `jetScalar` evaluated in the meromorphic germ field `MeroGerm (b.A₀ : ℂ)` at `z₀ = b.A₀`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology Matrix
open scoped BigOperators

section MeroGermHelpers

/-- Embed an analytic function at `z₀` into `MeroGerm z₀`. -/
def toMeroGerm {z₀ : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀) : MeroGerm z₀ :=
  algebraMap (HoloGerm z₀) (MeroGerm z₀) (mkHoloGerm f hf)

lemma toMeroGerm_add {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    toMeroGerm (fun z => f z + g z) (hf.add hg) = toMeroGerm f hf + toMeroGerm g hg := by
  simp only [toMeroGerm, ← map_add]; rfl

lemma toMeroGerm_sub {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    toMeroGerm (fun z => f z - g z) (hf.sub hg) = toMeroGerm f hf - toMeroGerm g hg := by
  simp only [toMeroGerm, ← map_sub]; rfl

lemma toMeroGerm_mul {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    toMeroGerm (fun z => f z * g z) (hf.mul hg) = toMeroGerm f hf * toMeroGerm g hg := by
  simp only [toMeroGerm, ← map_mul]; rfl

lemma toMeroGerm_pow_two {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    toMeroGerm (fun z => f z ^ 2) (hf.pow 2) = toMeroGerm f hf ^ 2 := by
  have heq : (fun z => f z ^ 2) = fun z => f z * f z := funext fun z => sq (f z)
  rw [sq, ← toMeroGerm_mul hf hf]; congr 1

lemma toMeroGerm_neg {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    toMeroGerm (fun z => -f z) hf.neg = -toMeroGerm f hf := by
  simp only [toMeroGerm, ← map_neg]; rfl

lemma toMeroGerm_const {z₀ : ℂ} (c : ℂ) :
    toMeroGerm (fun _ => c) analyticAt_const = algebraMap ℂ (MeroGerm z₀) c := rfl

lemma toMeroGerm_eq_of_eventuallyEq {z₀ : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) (heq : f =ᶠ[𝓝 z₀] g) :
    toMeroGerm f hf = toMeroGerm g hg := by
  simp only [toMeroGerm, (mkHoloGerm_eq_iff hf hg).mpr heq]

lemma toMeroGerm_ne_zero_of_eval_ne {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (h0 : f z₀ ≠ 0) : toMeroGerm f hf ≠ 0 := by
  intro h
  have h1 : mkHoloGerm f hf = 0 :=
    IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀) (by simpa [toMeroGerm] using h)
  have h2 := congrArg (evalHoloGerm z₀) h1
  simp only [evalHoloGerm_mk, map_zero] at h2
  exact h0 h2

lemma toMeroGerm_inv {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (h0 : f z₀ ≠ 0) :
    toMeroGerm (fun z => (f z)⁻¹) (hf.inv h0) = (toMeroGerm f hf)⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_left
  rw [← toMeroGerm_mul]
  have hev : (fun z => (f z)⁻¹ * f z) =ᶠ[𝓝 z₀] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
    exact inv_mul_cancel₀ hz
  have h1 : mkHoloGerm (fun z => (f z)⁻¹ * f z) ((hf.inv h0).mul hf) = 1 :=
    (mkHoloGerm_eq_iff ((hf.inv h0).mul hf) analyticAt_const).mpr hev
  simp only [toMeroGerm, h1, map_one]

lemma toMeroGerm_div_two {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    toMeroGerm (fun z => f z / 2) (hf.div analyticAt_const two_ne_zero) = toMeroGerm f hf / 2 := by
  have h2eq : (2 : MeroGerm z₀) = algebraMap ℂ (MeroGerm z₀) 2 :=
    (map_ofNat (algebraMap ℂ (MeroGerm z₀)) 2).symm
  have h2ne : (2 : MeroGerm z₀) ≠ 0 := by
    rw [h2eq]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr two_ne_zero
  apply (eq_div_iff h2ne).mpr
  rw [show (2 : MeroGerm z₀) = toMeroGerm (fun _ => 2) analyticAt_const from h2eq,
    ← toMeroGerm_mul]
  exact toMeroGerm_eq_of_eventuallyEq _ _ (Eventually.of_forall fun z => div_mul_cancel₀ _ two_ne_zero)

lemma toMeroGerm_finset_sum {ι : Type*} {z₀ : ℂ} (s : Finset ι)
    {f : ι → ℂ → ℂ} (hf : ∀ i : ι, AnalyticAt ℂ (f i) z₀) :
    toMeroGerm (fun z => ∑ i ∈ s, f i z) (analyticAt_finset_sum fun i _ => hf i) =
      ∑ i ∈ s, toMeroGerm (f i) (hf i) := by
  have h : mkHoloGerm (fun z => ∑ i ∈ s, f i z) (analyticAt_finset_sum fun i _ => hf i) =
      ∑ i ∈ s, mkHoloGerm (f i) (hf i) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      apply (mkHoloGerm_eq_iff _ analyticAt_const).mpr
      exact Eventually.of_forall fun _ => Finset.sum_empty
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih]
      apply (mkHoloGerm_eq_iff _ ((hf a).add (analyticAt_finset_sum fun i _ => hf i))).mpr
      exact Eventually.of_forall fun z => Finset.sum_insert ha
  simp only [toMeroGerm, h, map_sum]

lemma toMeroGerm_finset_prod {ι : Type*} {z₀ : ℂ} (s : Finset ι)
    {f : ι → ℂ → ℂ} (hf : ∀ i : ι, AnalyticAt ℂ (f i) z₀) :
    toMeroGerm (fun z => ∏ i ∈ s, f i z) (analyticAt_finset_prod fun i _ => hf i) =
      ∏ i ∈ s, toMeroGerm (f i) (hf i) := by
  have h : mkHoloGerm (fun z => ∏ i ∈ s, f i z) (analyticAt_finset_prod fun i _ => hf i) =
      ∏ i ∈ s, mkHoloGerm (f i) (hf i) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      apply (mkHoloGerm_eq_iff _ analyticAt_const).mpr
      exact Eventually.of_forall fun _ => Finset.prod_empty
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih]
      apply (mkHoloGerm_eq_iff _ ((hf a).mul (analyticAt_finset_prod fun i _ => hf i))).mpr
      exact Eventually.of_forall fun z => Finset.prod_insert ha
  simp only [toMeroGerm, h, map_prod]

lemma toMeroGerm_matrix_det {n : ℕ} {z₀ : ℂ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j : Fin n, AnalyticAt ℂ (fun z => M z i j) z₀) :
    (Matrix.of fun i j => toMeroGerm (fun z => M z i j) (hM i j)).det =
      toMeroGerm (fun z => (M z).det) (analyticAt_matrix_det hM) := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ∏ i : Fin n, toMeroGerm (fun z => M z (σ i) i) (hM (σ i) i) =
      toMeroGerm (fun z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M z (σ i) i)
        (analyticAt_const.mul (analyticAt_finset_prod fun i _ => hM (σ i) i)) := fun σ => by
    rw [← toMeroGerm_finset_prod Finset.univ (fun i => hM (σ i) i), Units.smul_def, zsmul_eq_mul,
      show ((Equiv.Perm.sign σ : ℤ) : MeroGerm z₀) =
        toMeroGerm (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) analyticAt_const from by
        simp [toMeroGerm_const],
      ← toMeroGerm_mul]
  have hsum : ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n,
      (Matrix.of fun r c => toMeroGerm (fun z => M z r c) (hM r c)) (σ i) i =
      ∑ σ : Equiv.Perm (Fin n), toMeroGerm (fun z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M z (σ i) i)
        (analyticAt_const.mul (analyticAt_finset_prod fun i _ => hM (σ i) i)) :=
    Finset.sum_congr rfl fun σ _ => hterm σ
  rw [hsum, ← toMeroGerm_finset_sum Finset.univ]
  apply toMeroGerm_eq_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

lemma toMeroGerm_inv_mulVec {n : ℕ} {z₀ : ℂ}
    {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {v : ℂ → Fin n → ℂ}
    (hM : ∀ i j : Fin n, AnalyticAt ℂ (fun z => M z i j) z₀)
    (hv : ∀ i : Fin n, AnalyticAt ℂ (fun z => v z i) z₀)
    (hdet : (M z₀).det ≠ 0) :
    let M_m : Matrix (Fin n) (Fin n) (MeroGerm z₀) := fun i j => toMeroGerm (fun z => M z i j) (hM i j)
    let v_m : Fin n → MeroGerm z₀ := fun i => toMeroGerm (fun z => v z i) (hv i)
    M_m.det ≠ 0 ∧
    (∀ i : Fin n,
      toMeroGerm (fun z => ((M z)⁻¹ *ᵥ v z) i) (analyticAt_matrix_inv_mulVec hM hv hdet i) =
        (M_m⁻¹ *ᵥ v_m) i) := by
  intro M_m v_m
  have hdet_m : M_m.det ≠ 0 := by
    rw [show M_m = Matrix.of (fun i j => toMeroGerm (fun z => M z i j) (hM i j)) from rfl,
      toMeroGerm_matrix_det hM]
    exact toMeroGerm_ne_zero_of_eval_ne _ hdet
  refine ⟨hdet_m, ?_⟩
  let u_m : Fin n → MeroGerm z₀ := fun i =>
    toMeroGerm (fun z => ((M z)⁻¹ *ᵥ v z) i) (analyticAt_matrix_inv_mulVec hM hv hdet i)
  have hMu : M_m *ᵥ u_m = v_m := funext fun i => by
    rw [Matrix.mulVec, dotProduct]
    have hu_an := analyticAt_matrix_inv_mulVec hM hv hdet
    have hsum : ∑ j : Fin n, M_m i j * u_m j =
        toMeroGerm (fun z => ∑ j : Fin n, M z i j * ((M z)⁻¹ *ᵥ v z) j)
          (analyticAt_finset_sum fun j _ => (hM i j).mul (hu_an j)) := by
      rw [toMeroGerm_finset_sum Finset.univ (f := fun j z => M z i j * ((M z)⁻¹ *ᵥ v z) j)
        (fun j => (hM i j).mul (hu_an j))]
      refine Finset.sum_congr rfl fun j _ => (toMeroGerm_mul (hM i j) (hu_an j)).symm
    rw [hsum]
    apply toMeroGerm_eq_of_eventuallyEq
    filter_upwards [(analyticAt_matrix_det hM).continuousAt.eventually_ne hdet] with z hdz
    have hinv : M z *ᵥ ((M z)⁻¹ *ᵥ v z) = v z := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdz), Matrix.one_mulVec]
    exact congrFun hinv i
  have hsol : u_m = M_m⁻¹ *ᵥ v_m := by
    rw [← hMu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_m), Matrix.one_mulVec]
  intro i; exact congrFun hsol i

lemma toMeroGerm_cyclicOp_entry {n : ℕ} (hn : 0 < n) {z₀ : ℂ}
    {m : ℂ → Fin n → ℂ} {θ : ℂ → ℂ}
    (hm : ∀ k, AnalyticAt ℂ (fun z => m z k) z₀)
    (hθ : AnalyticAt ℂ θ z₀) (hθ0 : θ z₀ ≠ 0) (i j : Fin n) :
    toMeroGerm (fun z => cyclicOp hn (m z) (θ z) i j)
      (analyticAt_cyclicOp_entry hn hm hθ hθ0 i j) =
    cyclicOp hn (fun k => toMeroGerm (fun z => m z k) (hm k)) (toMeroGerm θ hθ) i j := by
  have h1a : AnalyticAt ℂ (fun z => if j = finNext hn i then (if i.val + 1 = n then θ z else 1) else 0) z₀ := by
    by_cases h1 : j = finNext hn i
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val + 1 = n <;> simp only [h2, ↓reduceIte]
      · exact hθ
      · exact analyticAt_const
    · simp only [h1, ↓reduceIte]; exact analyticAt_const
  have h2a : AnalyticAt ℂ (fun z => if j = (finNext hn).symm i then (if i.val = 0 then (θ z)⁻¹ else 1) else 0) z₀ := by
    by_cases h1 : j = (finNext hn).symm i
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val = 0 <;> simp only [h2, ↓reduceIte]
      · exact hθ.inv hθ0
      · exact analyticAt_const
    · simp only [h1, ↓reduceIte]; exact analyticAt_const
  have h3a : AnalyticAt ℂ (fun z => if j = i then m z i else 0) z₀ := by
    by_cases h1 : j = i <;> simp only [h1, ↓reduceIte]
    · exact hm i
    · exact analyticAt_const
  have h1 : toMeroGerm _ h1a =
      (if j = finNext hn i then (if i.val + 1 = n then toMeroGerm θ hθ else 1) else 0) := by
    split_ifs <;> simp [toMeroGerm_const]
  have h2 : toMeroGerm _ h2a =
      (if j = (finNext hn).symm i then (if i.val = 0 then (toMeroGerm θ hθ)⁻¹ else 1) else 0) := by
    split_ifs
    · exact toMeroGerm_inv hθ hθ0
    · simp [toMeroGerm_const]
    · simp [toMeroGerm_const]
  have h3 : toMeroGerm _ h3a = (if j = i then toMeroGerm (fun z => m z i) (hm i) else 0) := by
    split_ifs <;> simp [toMeroGerm_const]
  have h12a : AnalyticAt ℂ (fun z =>
      (if j = finNext hn i then (if i.val + 1 = n then θ z else 1) else 0) +
      (if j = (finNext hn).symm i then (if i.val = 0 then (θ z)⁻¹ else 1) else 0)) z₀ := h1a.add h2a
  have hcomb : toMeroGerm (fun z => cyclicOp hn (m z) (θ z) i j) (analyticAt_cyclicOp_entry hn hm hθ hθ0 i j) =
      toMeroGerm _ h1a + toMeroGerm _ h2a - toMeroGerm _ h3a := by
    rw [← toMeroGerm_add h1a h2a, ← toMeroGerm_sub h12a h3a]
    exact toMeroGerm_eq_of_eventuallyEq _ _ (Eventually.of_forall fun _ => rfl)
  rw [hcomb, h1, h2, h3]; rfl

end MeroGermHelpers

/-! ### Meromorphic-germ identification of `SC` on a `SaddleBranch` -/

section BranchMeroGerm

theorem meroGerm_jetScalar_eq {d : SineSchedule} (b : SaddleBranch d)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    {lamC : ℂ → ℂ} {yC wC : ℂ → Fin b.n → ℂ} {SC : ℂ → ℂ}
    (hlam_an : AnalyticOnNhd ℂ lamC (Metric.ball (b.A₀ : ℂ) r₁))
    (hy_an : ∀ k, AnalyticOnNhd ℂ (fun z => yC z k) (Metric.ball (b.A₀ : ℂ) r₁))
    (hw_an : ∀ k, AnalyticOnNhd ℂ (fun z => wC z k) (Metric.ball (b.A₀ : ℂ) r₁))
    (hSC_an : AnalyticOnNhd ℂ SC (Metric.ball (b.A₀ : ℂ) r₁))
    (hprops : ∀ z ∈ Metric.ball (b.A₀ : ℂ) r₁,
      lamC z ≠ 0 ∧ lamC z ≠ 1 ∧ lamC z ^ 2 + lamC z + 1 ≠ 0 ∧
      lamC z + (lamC z)⁻¹ = b.cTrace z ∧
      cyclicOp b.hn (b.cM z) (lamC z) *ᵥ yC z = 0 ∧
      cyclicOp b.hn (b.cM z) (lamC z)⁻¹ *ᵥ wC z = 0 ∧
      (cyclicOp b.hn (b.cM z) 1).det ≠ 0 ∧
      (cyclicOp b.hn (b.cM z) (lamC z ^ 2)).det ≠ 0 ∧
      cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 0 *
        cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 1 -
      cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 1 *
        cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 0 = 1 ∧
      SC z = jetScalar b.hn (b.cM z) (b.cG z) (b.cJ z) (lamC z) (yC z) (wC z)) :
    let hz₀_r1 : (b.A₀ : ℂ) ∈ Metric.ball (b.A₀ : ℂ) r₁ := by simp [hr₁]
    let hz₀_r : (b.A₀ : ℂ) ∈ Metric.ball (b.A₀ : ℂ) b.r := by simp [b.hr]
    let m_m : Fin b.n → MeroGerm (b.A₀ : ℂ) := fun k => toMeroGerm (fun z => b.cM z k) (b.cM_analyticAt k hz₀_r)
    let g_m : Fin b.n → MeroGerm (b.A₀ : ℂ) := fun k => toMeroGerm (fun z => b.cG z k) (b.cG_analyticAt k hz₀_r)
    let j_m : Fin b.n → MeroGerm (b.A₀ : ℂ) := fun k => toMeroGerm (fun z => b.cJ z k) (b.cJ_analyticAt k hz₀_r)
    let lam_m : MeroGerm (b.A₀ : ℂ) := toMeroGerm lamC (hlam_an (b.A₀ : ℂ) hz₀_r1)
    let y_m : Fin b.n → MeroGerm (b.A₀ : ℂ) := fun k => toMeroGerm (fun z => yC z k) (hy_an k (b.A₀ : ℂ) hz₀_r1)
    let w_m : Fin b.n → MeroGerm (b.A₀ : ℂ) := fun k => toMeroGerm (fun z => wC z k) (hw_an k (b.A₀ : ℂ) hz₀_r1)
    lam_m ≠ 0 ∧
    lam_m + lam_m⁻¹ = toMeroGerm b.cTrace (b.cTrace_analyticAt hz₀_r) ∧
    cyclicOp b.hn m_m lam_m *ᵥ y_m = 0 ∧
    cyclicOp b.hn m_m lam_m⁻¹ *ᵥ w_m = 0 ∧
    (cyclicOp b.hn m_m 1).det ≠ 0 ∧
    (cyclicOp b.hn m_m (lam_m ^ 2)).det ≠ 0 ∧
    cyclicState b.hn lam_m⁻¹ w_m ⟨0, b.hn⟩ 0 * cyclicState b.hn lam_m y_m ⟨0, b.hn⟩ 1 -
      cyclicState b.hn lam_m⁻¹ w_m ⟨0, b.hn⟩ 1 * cyclicState b.hn lam_m y_m ⟨0, b.hn⟩ 0 = 1 ∧
    toMeroGerm SC (hSC_an (b.A₀ : ℂ) hz₀_r1) = jetScalar b.hn m_m g_m j_m lam_m y_m w_m := by
  intro hz₀_r1 hz₀_r m_m g_m j_m lam_m y_m w_m
  have hball : ∀ᶠ z in 𝓝 (b.A₀ : ℂ), z ∈ Metric.ball (b.A₀ : ℂ) r₁ := Metric.isOpen_ball.mem_nhds hz₀_r1
  obtain ⟨hne0, _, _, _, _, _, hd1_0, hd2_0, _, _⟩ := hprops (b.A₀ : ℂ) hz₀_r1
  have hm_an : ∀ k, AnalyticAt ℂ (fun z => b.cM z k) (b.A₀ : ℂ) := fun k => b.cM_analyticAt k hz₀_r
  have hg_an : ∀ k, AnalyticAt ℂ (fun z => b.cG z k) (b.A₀ : ℂ) := fun k => b.cG_analyticAt k hz₀_r
  have hj_an : ∀ k, AnalyticAt ℂ (fun z => b.cJ z k) (b.A₀ : ℂ) := fun k => b.cJ_analyticAt k hz₀_r
  have hlam0 : AnalyticAt ℂ lamC (b.A₀ : ℂ) := hlam_an (b.A₀ : ℂ) hz₀_r1
  have hy0 : ∀ k, AnalyticAt ℂ (fun z => yC z k) (b.A₀ : ℂ) := fun k => hy_an k (b.A₀ : ℂ) hz₀_r1
  have hw0 : ∀ k, AnalyticAt ℂ (fun z => wC z k) (b.A₀ : ℂ) := fun k => hw_an k (b.A₀ : ℂ) hz₀_r1
  have hlam_m_ne0 : lam_m ≠ 0 := toMeroGerm_ne_zero_of_eval_ne hlam0 hne0
  have hlam_inv : toMeroGerm (fun z => (lamC z)⁻¹) (hlam0.inv hne0) = lam_m⁻¹ := toMeroGerm_inv hlam0 hne0
  have htr_m : lam_m + lam_m⁻¹ = toMeroGerm b.cTrace (b.cTrace_analyticAt hz₀_r) := by
    rw [← hlam_inv, ← toMeroGerm_add]
    exact toMeroGerm_eq_of_eventuallyEq _ _ (hball.mono fun z hz => (hprops z hz).2.2.2.1)
  have h0_eq : (0 : MeroGerm (b.A₀ : ℂ)) = toMeroGerm (fun _ => 0) analyticAt_const :=
    (map_zero (algebraMap ℂ (MeroGerm (b.A₀ : ℂ)))).symm
  have h1_eq : (1 : MeroGerm (b.A₀ : ℂ)) = toMeroGerm (fun _ => 1) analyticAt_const :=
    (map_one (algebraMap ℂ (MeroGerm (b.A₀ : ℂ)))).symm
  have hy_ker_m : cyclicOp b.hn m_m lam_m *ᵥ y_m = 0 := funext fun k => by
    have hM := analyticAt_cyclicOp_entry b.hn hm_an hlam0 hne0
    have h0 : toMeroGerm (fun z => ∑ j : Fin b.n, cyclicOp b.hn (b.cM z) (lamC z) k j * yC z j)
        (analyticAt_finset_sum fun j _ => (hM k j).mul (hy0 j)) = 0 := by
      rw [h0_eq]
      exact toMeroGerm_eq_of_eventuallyEq _ _ (hball.mono fun z hz => congrFun (hprops z hz).2.2.2.2.1 k)
    change ∑ j : Fin b.n, cyclicOp b.hn m_m lam_m k j * y_m j = 0
    rw [← h0, toMeroGerm_finset_sum Finset.univ
      (f := fun j z => cyclicOp b.hn (b.cM z) (lamC z) k j * yC z j)
      (fun j => (hM k j).mul (hy0 j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toMeroGerm_mul (hM k j) (hy0 j), toMeroGerm_cyclicOp_entry b.hn hm_an hlam0 hne0 k j]
  have hw_ker_m : cyclicOp b.hn m_m lam_m⁻¹ *ᵥ w_m = 0 := funext fun k => by
    have hlam_inv_an : AnalyticAt ℂ (fun z => (lamC z)⁻¹) (b.A₀ : ℂ) := hlam0.inv hne0
    have hM : ∀ i j, AnalyticAt ℂ (fun z => cyclicOp b.hn (b.cM z) (lamC z)⁻¹ i j) (b.A₀ : ℂ) :=
      analyticAt_cyclicOp_entry b.hn hm_an hlam_inv_an (inv_ne_zero hne0)
    have h0 : toMeroGerm (fun z => ∑ j : Fin b.n, cyclicOp b.hn (b.cM z) (lamC z)⁻¹ k j * wC z j)
        (analyticAt_finset_sum fun j _ => (hM k j).mul (hw0 j)) = 0 := by
      rw [h0_eq]
      exact toMeroGerm_eq_of_eventuallyEq _ _ (hball.mono fun z hz => congrFun (hprops z hz).2.2.2.2.2.1 k)
    change ∑ j : Fin b.n, cyclicOp b.hn m_m lam_m⁻¹ k j * w_m j = 0
    rw [← h0, toMeroGerm_finset_sum Finset.univ
      (f := fun j z => cyclicOp b.hn (b.cM z) (lamC z)⁻¹ k j * wC z j)
      (fun j => (hM k j).mul (hw0 j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toMeroGerm_mul (hM k j) (hw0 j), toMeroGerm_cyclicOp_entry b.hn hm_an hlam_inv_an (inv_ne_zero hne0) k j, hlam_inv]
  have hA1_an : ∀ i j, AnalyticAt ℂ (fun z => cyclicOp b.hn (b.cM z) 1 i j) (b.A₀ : ℂ) :=
    analyticAt_cyclicOp_entry b.hn hm_an analyticAt_const one_ne_zero
  have hA2_an : ∀ i j, AnalyticAt ℂ (fun z => cyclicOp b.hn (b.cM z) (lamC z ^ 2) i j) (b.A₀ : ℂ) :=
    analyticAt_cyclicOp_entry b.hn hm_an (hlam0.pow 2) (pow_ne_zero 2 hne0)
  have hA1_eq : (fun i j => toMeroGerm (fun z => cyclicOp b.hn (b.cM z) 1 i j) (hA1_an i j)) =
      cyclicOp b.hn m_m 1 := Matrix.ext fun i j => by
    simpa [toMeroGerm_const] using toMeroGerm_cyclicOp_entry b.hn hm_an analyticAt_const one_ne_zero i j
  have hA2_eq : (fun i j => toMeroGerm (fun z => cyclicOp b.hn (b.cM z) (lamC z ^ 2) i j) (hA2_an i j)) =
      cyclicOp b.hn m_m (lam_m ^ 2) := Matrix.ext fun i j => by
    rw [← toMeroGerm_pow_two hlam0]
    exact toMeroGerm_cyclicOp_entry b.hn hm_an (hlam0.pow 2) (pow_ne_zero 2 hne0) i j
  have hv1_an : ∀ j, AnalyticAt ℂ (fun z => b.cG z j * (yC z j * wC z j)) (b.A₀ : ℂ) :=
    fun j => (hg_an j).mul ((hy0 j).mul (hw0 j))
  have hv2_an : ∀ j, AnalyticAt ℂ (fun z => b.cG z j * yC z j ^ 2 / 2) (b.A₀ : ℂ) :=
    fun j => ((hg_an j).mul ((hy0 j).pow 2)).div analyticAt_const two_ne_zero
  have hinv1 := toMeroGerm_inv_mulVec hA1_an hv1_an hd1_0
  have hinv2 := toMeroGerm_inv_mulVec hA2_an hv2_an hd2_0
  rw [hA1_eq] at hinv1
  rw [hA2_eq] at hinv2
  have hwr_m : cyclicState b.hn lam_m⁻¹ w_m ⟨0, b.hn⟩ 0 * cyclicState b.hn lam_m y_m ⟨0, b.hn⟩ 1 -
      cyclicState b.hn lam_m⁻¹ w_m ⟨0, b.hn⟩ 1 * cyclicState b.hn lam_m y_m ⟨0, b.hn⟩ 0 = 1 := by
    simp only [cyclicState, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, inv_inv]
    have h1a : AnalyticAt ℂ (fun z => wC z ⟨0, b.hn⟩ * ((lamC z)⁻¹ * yC z ((finNext b.hn).symm ⟨0, b.hn⟩))) (b.A₀ : ℂ) :=
      (hw0 ⟨0, b.hn⟩).mul ((hlam0.inv hne0).mul (hy0 ((finNext b.hn).symm ⟨0, b.hn⟩)))
    have h2a : AnalyticAt ℂ (fun z => lamC z * wC z ((finNext b.hn).symm ⟨0, b.hn⟩) * yC z ⟨0, b.hn⟩) (b.A₀ : ℂ) :=
      (hlam0.mul (hw0 ((finNext b.hn).symm ⟨0, b.hn⟩))).mul (hy0 ⟨0, b.hn⟩)
    have h1 : toMeroGerm (fun z => wC z ⟨0, b.hn⟩ * ((lamC z)⁻¹ * yC z ((finNext b.hn).symm ⟨0, b.hn⟩)) -
        lamC z * wC z ((finNext b.hn).symm ⟨0, b.hn⟩) * yC z ⟨0, b.hn⟩) (h1a.sub h2a) = 1 := by
      rw [h1_eq]
      exact toMeroGerm_eq_of_eventuallyEq _ _ (hball.mono fun z hz => by
        have h := (hprops z hz).2.2.2.2.2.2.2.2.1
        simp only [cyclicState, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, inv_inv] at h
        exact h)
    have hlam_inv_a : AnalyticAt ℂ (fun z => (lamC z)⁻¹) (b.A₀ : ℂ) := hlam0.inv hne0
    have h1b : AnalyticAt ℂ (fun z => (lamC z)⁻¹ * yC z ((finNext b.hn).symm ⟨0, b.hn⟩)) (b.A₀ : ℂ) :=
      hlam_inv_a.mul (hy0 ((finNext b.hn).symm ⟨0, b.hn⟩))
    have h2b : AnalyticAt ℂ (fun z => lamC z * wC z ((finNext b.hn).symm ⟨0, b.hn⟩)) (b.A₀ : ℂ) :=
      hlam0.mul (hw0 ((finNext b.hn).symm ⟨0, b.hn⟩))
    rw [← h1, toMeroGerm_sub h1a h2a, toMeroGerm_mul (hw0 _) h1b, toMeroGerm_mul hlam_inv_a (hy0 _),
      toMeroGerm_mul h2b (hy0 _), toMeroGerm_mul hlam0 (hw0 _), hlam_inv]
  have hSC_m : toMeroGerm SC (hSC_an (b.A₀ : ℂ) hz₀_r1) = jetScalar b.hn m_m g_m j_m lam_m y_m w_m := by
    let uF : ℂ → Fin b.n → ℂ := fun z => (cyclicOp b.hn (b.cM z) 1)⁻¹ *ᵥ (fun j => b.cG z j * (yC z j * wC z j))
    let aF : ℂ → Fin b.n → ℂ := fun z => (cyclicOp b.hn (b.cM z) (lamC z ^ 2))⁻¹ *ᵥ (fun j => b.cG z j * yC z j ^ 2 / 2)
    have hu_an : ∀ k, AnalyticAt ℂ (fun z => uF z k) (b.A₀ : ℂ) := analyticAt_matrix_inv_mulVec hA1_an hv1_an hd1_0
    have ha_an : ∀ k, AnalyticAt ℂ (fun z => aF z k) (b.A₀ : ℂ) := analyticAt_matrix_inv_mulVec hA2_an hv2_an hd2_0
    have hterm_an : ∀ k : Fin b.n, AnalyticAt ℂ (fun z =>
        b.cG z k * (yC z k * wC z k * uF z k + wC z k ^ 2 * aF z k) +
          b.cJ z k * (yC z k * wC z k) ^ 2 / 2) (b.A₀ : ℂ) := fun k =>
      ((hg_an k).mul ((((hy0 k).mul (hw0 k)).mul (hu_an k)).add (((hw0 k).pow 2).mul (ha_an k)))).add
        (((hj_an k).mul (((hy0 k).mul (hw0 k)).pow 2)).div analyticAt_const two_ne_zero)
    have hSC_sum : toMeroGerm SC (hSC_an (b.A₀ : ℂ) hz₀_r1) =
        toMeroGerm (fun z => ∑ k : Fin b.n,
          (b.cG z k * (yC z k * wC z k * uF z k + wC z k ^ 2 * aF z k) +
            b.cJ z k * (yC z k * wC z k) ^ 2 / 2))
          (analyticAt_finset_sum fun k _ => hterm_an k) :=
      toMeroGerm_eq_of_eventuallyEq _ _ (hball.mono fun z hz => (hprops z hz).2.2.2.2.2.2.2.2.2)
    have hv1_eq : (fun j => toMeroGerm (fun z => b.cG z j * (yC z j * wC z j)) (hv1_an j)) =
        fun j => g_m j * (y_m j * w_m j) := funext fun j => by
      have hyw : AnalyticAt ℂ (fun z => yC z j * wC z j) (b.A₀ : ℂ) := (hy0 j).mul (hw0 j)
      rw [toMeroGerm_mul (hg_an j) hyw, toMeroGerm_mul (hy0 j) (hw0 j)]
    have hv2_eq : (fun j => toMeroGerm (fun z => b.cG z j * yC z j ^ 2 / 2) (hv2_an j)) =
        fun j => g_m j * y_m j ^ 2 / 2 := funext fun j => by
      have hy2 : AnalyticAt ℂ (fun z => yC z j ^ 2) (b.A₀ : ℂ) := (hy0 j).pow 2
      have hgy2 : AnalyticAt ℂ (fun z => b.cG z j * yC z j ^ 2) (b.A₀ : ℂ) := (hg_an j).mul hy2
      rw [toMeroGerm_div_two hgy2, toMeroGerm_mul (hg_an j) hy2, toMeroGerm_pow_two (hy0 j)]
    rw [hSC_sum, toMeroGerm_finset_sum Finset.univ
      (f := fun k z => b.cG z k * (yC z k * wC z k * uF z k + wC z k ^ 2 * aF z k) +
        b.cJ z k * (yC z k * wC z k) ^ 2 / 2) hterm_an]
    dsimp only [jetScalar]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hyw : AnalyticAt ℂ (fun z => yC z k * wC z k) (b.A₀ : ℂ) := (hy0 k).mul (hw0 k)
    have hw2 : AnalyticAt ℂ (fun z => wC z k ^ 2) (b.A₀ : ℂ) := (hw0 k).pow 2
    have ht1 : AnalyticAt ℂ (fun z => yC z k * wC z k * uF z k) (b.A₀ : ℂ) := hyw.mul (hu_an k)
    have ht2 : AnalyticAt ℂ (fun z => wC z k ^ 2 * aF z k) (b.A₀ : ℂ) := hw2.mul (ha_an k)
    have ht12 : AnalyticAt ℂ (fun z => yC z k * wC z k * uF z k + wC z k ^ 2 * aF z k) (b.A₀ : ℂ) := ht1.add ht2
    have hA : AnalyticAt ℂ (fun z => b.cG z k * (yC z k * wC z k * uF z k + wC z k ^ 2 * aF z k)) (b.A₀ : ℂ) :=
      (hg_an k).mul ht12
    have hyw2 : AnalyticAt ℂ (fun z => (yC z k * wC z k) ^ 2) (b.A₀ : ℂ) := hyw.pow 2
    have hJy : AnalyticAt ℂ (fun z => b.cJ z k * (yC z k * wC z k) ^ 2) (b.A₀ : ℂ) := (hj_an k).mul hyw2
    have hB : AnalyticAt ℂ (fun z => b.cJ z k * (yC z k * wC z k) ^ 2 / 2) (b.A₀ : ℂ) :=
      hJy.div analyticAt_const two_ne_zero
    rw [toMeroGerm_add hA hB, toMeroGerm_mul (hg_an k) ht12, toMeroGerm_add ht1 ht2,
      toMeroGerm_mul hyw (hu_an k), toMeroGerm_mul (hy0 k) (hw0 k),
      toMeroGerm_mul hw2 (ha_an k), toMeroGerm_pow_two (hw0 k),
      hinv1.2 k, hinv2.2 k, hv1_eq, hv2_eq,
      toMeroGerm_div_two hJy, toMeroGerm_mul (hj_an k) hyw2, toMeroGerm_pow_two hyw,
      toMeroGerm_mul (hy0 k) (hw0 k)]
  exact ⟨hlam_m_ne0, htr_m, hy_ker_m, hw_ker_m, hinv1.1, hinv2.1, hwr_m, hSC_m⟩

end BranchMeroGerm
end SmallParameterStandardMap.Rigidity.R08
