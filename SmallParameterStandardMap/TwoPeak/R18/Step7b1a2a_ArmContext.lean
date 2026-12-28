module

public import SmallParameterStandardMap.Excursions.R07
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a1b_GermDetOne

@[expose] public section

/-!
# `R18` Step 7b1a2a: Arm Block Context, Cutoffs & Propagation Interface (`R07` eqs. (2)–(5))

Defines the deterministic good-bounds context `ArmBlockCtx`, the 1-separated large-block chain
`LargeBlockChain`, the explicit depth threshold `armPropCutoff`, elementary polynomial-vs-exponential
dominance `poly_le_exp_of_ge`, Cauchy derivative helper `cNorm_deriv_le_of_ball`, and the
`LargeBlockPropData` witness structure consumed by `Step7b1a2b_ArmProp` and `Step7b1a2c_ArmShear`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Elementary Exponential Dominance & Thresholds -/

/-- Explicit threshold above which `A * (2 + m) ^ P ≤ exp (c * m)`. -/
def polyExpThresh (A P c : ℝ) : ℝ :=
  let n : ℕ := Nat.ceil P + 1
  max 2 ((A * (2 : ℝ) ^ n) / (c / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))

lemma poly_le_exp_of_ge {A P c m : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hc : 0 < c)
    (hm : polyExpThresh A P c ≤ m) :
    A * (2 + m) ^ P ≤ Real.exp (c * m) := by
  set n : ℕ := Nat.ceil P + 1
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hm_pos : 0 < m := by linarith
  have h2m_ge1 : (1 : ℝ) ≤ 2 * m := by linarith
  have hPn : P ≤ (n : ℝ) := (Nat.le_ceil P).trans (by exact_mod_cast Nat.le_succ (Nat.ceil P))
  have hpow_le : (2 + m) ^ P ≤ (2 : ℝ) ^ n * m ^ n := by
    calc (2 + m) ^ P ≤ (2 * m) ^ P := Real.rpow_le_rpow (by linarith) (by linarith) hP
      _ ≤ (2 * m) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le h2m_ge1 hPn
      _ = (2 * m) ^ n := Real.rpow_natCast _ n
      _ = (2 : ℝ) ^ n * m ^ n := mul_pow 2 m n
  have hq_pos : 0 < c / ((n + 1 : ℕ) : ℝ) := div_pos hc (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hm_ge_rat : (A * (2 : ℝ) ^ n) / (c / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ m :=
    (le_max_right _ _).trans hm
  have hmul_le : A * (2 : ℝ) ^ n ≤ (c / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) * m := by
    rw [div_le_iff₀ (pow_pos hq_pos (n + 1))] at hm_ge_rat; linarith
  have hexp_lb : ((c / ((n + 1 : ℕ) : ℝ)) * m) ^ (n + 1) ≤ Real.exp (c * m) := by
    have h1 : (c / ((n + 1 : ℕ) : ℝ)) * m ≤ Real.exp ((c / ((n + 1 : ℕ) : ℝ)) * m) := by
      linarith [Real.add_one_le_exp ((c / ((n + 1 : ℕ) : ℝ)) * m)]
    have hpow := pow_le_pow_left₀ (by positivity) h1 (n + 1)
    rw [← Real.exp_natCast_mul] at hpow
    have hcast : ((n + 1 : ℕ) : ℝ) * (c / ((n + 1 : ℕ) : ℝ) * m) = c * m := by
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hne]
    rwa [hcast] at hpow
  calc A * (2 + m) ^ P ≤ A * ((2 : ℝ) ^ n * m ^ n) := mul_le_mul_of_nonneg_left hpow_le hA
    _ = (A * (2 : ℝ) ^ n) * m ^ n := by ring
    _ ≤ ((c / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) * m) * m ^ n :=
        mul_le_mul_of_nonneg_right hmul_le (pow_nonneg hm_pos.le n)
    _ = ((c / ((n + 1 : ℕ) : ℝ)) * m) ^ (n + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ Real.exp (c * m) := hexp_lb

/-- Small parameter `ε = κ / 25` for large-block arm propagation (`R07` L76). -/
def armPropEps (κ : ℝ) : ℝ := κ / 25

/-- Explicit depth threshold `M_cut` above which large-block propagation `(4)`–`(5)` closes. -/
def armPropCutoff (κ C_B C_T d_min m_cut : ℝ) : ℝ :=
  let ε := armPropEps κ
  let C_4 := C_T * max 1 d_min⁻¹
  let C_5 := 2 * C_4
  max (max (max m_cut (blockWinThreshold C_B)) (max (ε⁻¹ ^ (10 : ℕ)) (8 / ε)))
    (max (max (polyExpThresh (2 * C_5) C_5 (13 * ε))
              (polyExpThresh (2 * C_4 * C_5 ^ 2) (C_4 + 2 * C_5) (15 * ε)))
         (max (polyExpThresh (C_4 / (1 - Real.exp (-8 * ε))) C_4 (2 * ε))
              (polyExpThresh (12 * C_5) C_5 (κ / 2))))

lemma rpow_nine_tenths_le_mul {ε m : ℝ} (hε : 0 < ε) (hm1 : 1 ≤ m) (hm : ε⁻¹ ^ (10 : ℕ) ≤ m) :
    m ^ (9 / 10 : ℝ) ≤ ε * m := by
  have hm_pos : 0 < m := by linarith
  have h10 : ε⁻¹ ≤ m ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hm (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hmul : 1 ≤ ε * m ^ (1 / 10 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h10 hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at this
  have hsplit : m ^ (9 / 10 : ℝ) * m ^ (1 / 10 : ℝ) = m := by
    rw [← Real.rpow_add hm_pos, show (9 / 10 : ℝ) + (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]
  calc m ^ (9 / 10 : ℝ) = m ^ (9 / 10 : ℝ) * 1 := (mul_one _).symm
    _ ≤ m ^ (9 / 10 : ℝ) * (ε * m ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = ε * (m ^ (9 / 10 : ℝ) * m ^ (1 / 10 : ℝ)) := by ring
    _ = ε * m := by rw [hsplit]

/-! ## 2. Arm Context & Large-Block Chain Definitions -/

/-- Closed integer interval between `a` and `b'` in either order (`min a b' ≤ i ≤ max a b'`). -/
def inSeg (a b' i : ℕ) : Prop := min a b' ≤ i ∧ i ≤ max a b'

/-- All deterministic good-bounds data for propagating the peak displacement curve on a single
true pair `[0, j]` with peak `p`. -/
structure ArmBlockCtx {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) where
  orb : ℤ → Torus
  H : ℤ → ℝ
  e : ℤ → ℝ × ℝ
  hcons : IsConsistentSectionOrbit F k_s orb H e
  j : ℕ
  hj2 : 2 ≤ j
  p : ℕ
  hpj : p ≤ j
  hdense : ∀ i : ℤ, 0 ≤ i → i ≤ (j : ℤ) → orb i ∈ denseGoodCarrier SD
  u : ℝ
  v : ℝ × ℝ
  hv : norm2 v ≤ 1
  d : ℝ
  d_min : ℝ
  hd_min_pos : 0 < d_min
  hd_ge : d_min ≤ |d|
  hdet_pk : det2 (e (p : ℤ)) v = d
  C_B : ℝ
  hCB : 2 ≤ C_B
  C_T : ℝ
  hCT : 2 ≤ C_T
  htri : ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
    (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ H (i : ℤ) - u) →
    eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
      C_T * (2 + |m|) ^ C_T * Real.exp ((H (a : ℤ) - u) + (H (b' : ℤ) - u) - 2 * m)
  hdepth : ∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ H (i : ℤ) - u
  κ : ℝ
  hκ_pos : 0 < κ
  hκ_lt1 : κ < 1
  W_const : ℝ
  hW1 : 1 ≤ W_const
  m_cut : ℝ
  hdisk0 : HasScaleTransferDisks F k_s orb 0 W_const m_cut
  hdiskj : HasScaleTransferDisks F k_s orb (j : ℤ) W_const m_cut

namespace ArmBlockCtx

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C}
  {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}

def Δ (ctx : ArmBlockCtx SD) (i : ℕ) : ℝ := ctx.H (i : ℤ) - ctx.u

def T (ctx : ArmBlockCtx SD) (a c : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  transferMat (F.sec k_s).returnDeriv ctx.orb (a : ℤ) (c : ℤ)

def E (ctx : ArmBlockCtx SD) (i : ℕ) : ℝ × ℝ := Real.exp (ctx.Δ i) • ctx.e (i : ℤ)

def E_c (ctx : ArmBlockCtx SD) (i : ℕ) : ℂ × ℂ := ((ctx.E i).1, (ctx.E i).2)

def X₀ (ctx : ArmBlockCtx SD) (i : ℕ) : ℝ × ℝ :=
  matApp (ctx.T ctx.p i) (Real.exp (-(ctx.Δ ctx.p)) • (ctx.d⁻¹ • ctx.v))

def X₀_c (ctx : ArmBlockCtx SD) (i : ℕ) : ℂ × ℂ := ((ctx.X₀ i).1, (ctx.X₀ i).2)

def C_4 (ctx : ArmBlockCtx SD) : ℝ := ctx.C_T * max 1 ctx.d_min⁻¹
def C_5 (ctx : ArmBlockCtx SD) : ℝ := 2 * ctx.C_4
def ε (ctx : ArmBlockCtx SD) : ℝ := armPropEps ctx.κ
def M_cut (ctx : ArmBlockCtx SD) : ℝ := armPropCutoff ctx.κ ctx.C_B ctx.C_T ctx.d_min ctx.m_cut

lemma C_4_ge_two (ctx : ArmBlockCtx SD) : 2 ≤ ctx.C_4 := by
  dsimp only [C_4]; nlinarith [ctx.hCT, le_max_left (1 : ℝ) ctx.d_min⁻¹]

lemma C_T_le_C_4 (ctx : ArmBlockCtx SD) : ctx.C_T ≤ ctx.C_4 := by
  dsimp only [C_4]; nlinarith [ctx.hCT, le_max_left (1 : ℝ) ctx.d_min⁻¹]

lemma ε_pos (ctx : ArmBlockCtx SD) : 0 < ctx.ε := by
  dsimp only [ε, armPropEps]; linarith [ctx.hκ_pos]

lemma M_cut_ge_m_cut (ctx : ArmBlockCtx SD) : ctx.m_cut ≤ ctx.M_cut := by
  dsimp only [M_cut, armPropCutoff]
  exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma M_cut_ge_win (ctx : ArmBlockCtx SD) : blockWinThreshold ctx.C_B ≤ ctx.M_cut := by
  dsimp only [M_cut, armPropCutoff]
  exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma M_cut_ge_two (ctx : ArmBlockCtx SD) : 2 ≤ ctx.M_cut :=
  (blockWinThreshold_ge_two ctx.C_B).trans ctx.M_cut_ge_win

lemma M_cut_ge_rpow (ctx : ArmBlockCtx SD) : ctx.ε⁻¹ ^ (10 : ℕ) ≤ ctx.M_cut := by
  dsimp only [M_cut, armPropCutoff, ε]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

lemma M_cut_ge_eight_div_eps (ctx : ArmBlockCtx SD) : 8 / ctx.ε ≤ ctx.M_cut := by
  dsimp only [M_cut, armPropCutoff, ε]
  exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

lemma M_cut_ge_p1 (ctx : ArmBlockCtx SD) :
    polyExpThresh (2 * ctx.C_5) ctx.C_5 (13 * ctx.ε) ≤ ctx.M_cut := by
  dsimp only [M_cut, armPropCutoff, C_5, C_4, ε]
  exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma M_cut_ge_p2 (ctx : ArmBlockCtx SD) :
    polyExpThresh (2 * ctx.C_4 * ctx.C_5 ^ 2) (ctx.C_4 + 2 * ctx.C_5) (15 * ctx.ε) ≤ ctx.M_cut := by
  dsimp only [M_cut, armPropCutoff, C_5, C_4, ε]
  exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma M_cut_ge_p3 (ctx : ArmBlockCtx SD) :
    polyExpThresh (ctx.C_4 / (1 - Real.exp (-8 * ctx.ε))) ctx.C_4 (2 * ctx.ε) ≤ ctx.M_cut := by
  dsimp only [M_cut, armPropCutoff, C_4, ε]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma M_cut_ge_p4 (ctx : ArmBlockCtx SD) :
    polyExpThresh (12 * ctx.C_5) ctx.C_5 (ctx.κ / 2) ≤ ctx.M_cut := by
  dsimp only [M_cut, armPropCutoff, C_5, C_4]
  exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma det_T (ctx : ArmBlockCtx SD) (a c : ℕ) : (ctx.T a c).det = 1 :=
  transferMat_det_one (fun t => (ctx.hcons.2 t).2.2.2.1) (a : ℤ) (c : ℤ)

lemma T_mul (ctx : ArmBlockCtx SD) (a c d' : ℕ) : ctx.T c d' * ctx.T a c = ctx.T a d' :=
  transferMat_mul_of_det_one (fun t => (ctx.hcons.2 t).2.2.2.1) (a : ℤ) (c : ℤ) (d' : ℤ)

lemma X₀_trans (ctx : ArmBlockCtx SD) (a c : ℕ) : matApp (ctx.T a c) (ctx.X₀ a) = ctx.X₀ c := by
  dsimp only [X₀]
  change sl2MatApp (ctx.T a c) (sl2MatApp (ctx.T ctx.p a) _) = sl2MatApp (ctx.T ctx.p c) _
  rw [← sl2MatApp_mul, ctx.T_mul]

lemma X₀_c_trans (ctx : ArmBlockCtx SD) (a c : ℕ) :
    cMatApp (cMatOfReal (ctx.T a c)) (ctx.X₀_c a) = ctx.X₀_c c := by
  have h := ctx.X₀_trans a c
  ext <;> simp only [cMatApp, cMatOfReal, X₀_c, Matrix.map_apply, ← h, matApp] <;> push_cast <;> rfl

lemma det2_E_X₀ (ctx : ArmBlockCtx SD) (i : ℕ) : det2 (ctx.E i) (ctx.X₀ i) = 1 := by
  have hd_ne : ctx.d ≠ 0 := by
    intro h0; have hge := ctx.hd_ge; rw [h0, abs_zero] at hge; linarith [ctx.hd_min_pos]
  have hEp : det2 (ctx.E ctx.p) (ctx.X₀ ctx.p) = 1 := by
    have hTp : ctx.T ctx.p ctx.p = 1 := by simp [T, transferMat, forwardTransfer]
    dsimp only [E, X₀]; rw [hTp]
    have hm1 : matApp (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Real.exp (-ctx.Δ ctx.p) • (ctx.d⁻¹ • ctx.v)) =
        Real.exp (-ctx.Δ ctx.p) • (ctx.d⁻¹ • ctx.v) := sl2MatApp_one _
    rw [hm1]
    have hlin : det2 (Real.exp (ctx.Δ ctx.p) • ctx.e (ctx.p : ℤ))
        (Real.exp (-ctx.Δ ctx.p) • (ctx.d⁻¹ • ctx.v)) =
        (Real.exp (ctx.Δ ctx.p) * Real.exp (-ctx.Δ ctx.p)) * ctx.d⁻¹ * det2 (ctx.e (ctx.p : ℤ)) ctx.v := by
      simp [det2]; ring
    rw [hlin, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ctx.hdet_pk, inv_mul_cancel₀ hd_ne]
  have hE_tr : matApp (ctx.T ctx.p i) (ctx.E ctx.p) = ctx.E i := by
    dsimp only [E, T, Δ]
    change sl2MatApp _ (_ • _) = _
    rw [sl2MatApp_smul, show sl2MatApp (transferMat (F.sec k_s).returnDeriv ctx.orb (ctx.p : ℤ) (i : ℤ)) (ctx.e (ctx.p : ℤ)) =
      matApp (transferMat (F.sec k_s).returnDeriv ctx.orb (ctx.p : ℤ) (i : ℤ)) (ctx.e (ctx.p : ℤ)) from rfl,
      transferMat_app_e ctx.hcons (ctx.p : ℤ) (i : ℤ), smul_smul, ← Real.exp_add]
    congr 2; ring
  rw [← hE_tr, show ctx.X₀ i = matApp (ctx.T ctx.p i) (ctx.X₀ ctx.p) from (ctx.X₀_trans ctx.p i).symm]
  have hdet_map : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u w : ℝ × ℝ),
      det2 (matApp M u) (matApp M w) = M.det * det2 u w := fun M u w => by
    simp [det2, matApp, Matrix.det_fin_two]; ring
  rw [hdet_map, ctx.det_T, one_mul, hEp]

lemma cNorm_E_c (ctx : ArmBlockCtx SD) (i : ℕ) : cNorm (ctx.E_c i) = Real.exp (ctx.Δ i) := by
  have he1 : norm2 (ctx.e (i : ℤ)) = 1 := (ctx.hcons.2 (i : ℤ)).2.2.2.2.1
  unfold cNorm cNormSq E_c E
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [show (Real.exp (ctx.Δ i) * (ctx.e (i : ℤ)).1) ^ 2 + (Real.exp (ctx.Δ i) * (ctx.e (i : ℤ)).2) ^ 2 =
      Real.exp (ctx.Δ i) ^ 2 * ((ctx.e (i : ℤ)).1 ^ 2 + (ctx.e (i : ℤ)).2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hsq1 : Real.sqrt ((ctx.e (i : ℤ)).1 ^ 2 + (ctx.e (i : ℤ)).2 ^ 2) = 1 := he1
  rw [hsq1, mul_one]

lemma norm2_X₀_le (ctx : ArmBlockCtx SD) {r : ℕ} (hrj : r ≤ ctx.j)
    (hmin : ∀ i : ℕ, inSeg ctx.p r i → ctx.Δ r ≤ ctx.Δ i) :
    norm2 (ctx.X₀ r) ≤ ctx.C_4 * (2 + |ctx.Δ r|) ^ ctx.C_4 * Real.exp (-ctx.Δ r) := by
  have hT := ctx.htri ctx.hpj hrj (fun i hi1 hi2 => hmin i ⟨hi1, hi2⟩)
  have hv0 : norm2 (Real.exp (-ctx.Δ ctx.p) • (ctx.d⁻¹ • ctx.v)) ≤ Real.exp (-ctx.Δ ctx.p) * ctx.d_min⁻¹ := by
    have hsm : ∀ (c : ℝ) (w : ℝ × ℝ), norm2 (c • w) = |c| * norm2 w := fun c w => by
      unfold norm2 normSq2
      rw [show (c • w).1 ^ 2 + (c • w).2 ^ 2 = c ^ 2 * (w.1 ^ 2 + w.2 ^ 2) by simp; ring,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rw [hsm, hsm, abs_of_pos (Real.exp_pos _), abs_inv]
    calc Real.exp (-ctx.Δ ctx.p) * (|ctx.d|⁻¹ * norm2 ctx.v)
        ≤ Real.exp (-ctx.Δ ctx.p) * (ctx.d_min⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ ctx.hd_min_pos ctx.hd_ge) ctx.hv
            (Real.sqrt_nonneg _) (inv_nonneg.mpr ctx.hd_min_pos.le)) (Real.exp_pos _).le
      _ = Real.exp (-ctx.Δ ctx.p) * ctx.d_min⁻¹ := by ring
  have h2ge1 : (1 : ℝ) ≤ 2 + |ctx.Δ r| := by linarith [abs_nonneg (ctx.Δ r)]
  have hCT_pos : 0 ≤ ctx.C_T := by linarith [ctx.hCT]
  calc norm2 (ctx.X₀ r)
      ≤ eucOpNorm (ctx.T ctx.p r) * norm2 (Real.exp (-ctx.Δ ctx.p) • (ctx.d⁻¹ • ctx.v)) :=
        norm2_matApp_le_eucOpNorm _ _
    _ ≤ (ctx.C_T * (2 + |ctx.Δ r|) ^ ctx.C_T * Real.exp (ctx.Δ ctx.p + ctx.Δ r - 2 * ctx.Δ r)) *
          (Real.exp (-ctx.Δ ctx.p) * ctx.d_min⁻¹) :=
        mul_le_mul hT hv0 (Real.sqrt_nonneg _) (by positivity)
    _ = (ctx.C_T * ctx.d_min⁻¹) * (2 + |ctx.Δ r|) ^ ctx.C_T * Real.exp (-ctx.Δ r) := by
        have hexp : Real.exp (ctx.Δ ctx.p + ctx.Δ r - 2 * ctx.Δ r) * Real.exp (-ctx.Δ ctx.p) =
            Real.exp (-ctx.Δ r) := by rw [← Real.exp_add]; congr 1; ring
        calc _ = (ctx.C_T * ctx.d_min⁻¹) * (2 + |ctx.Δ r|) ^ ctx.C_T *
              (Real.exp (ctx.Δ ctx.p + ctx.Δ r - 2 * ctx.Δ r) * Real.exp (-ctx.Δ ctx.p)) := by ring
          _ = _ := by rw [hexp]
    _ ≤ ctx.C_4 * (2 + |ctx.Δ r|) ^ ctx.C_4 * Real.exp (-ctx.Δ r) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le h2ge1 ctx.C_T_le_C_4)
          (by positivity) (by linarith [ctx.C_4_ge_two])) (Real.exp_pos _).le
        dsimp only [C_4]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [ctx.hCT])

/-- A 1-separated chain of `K` large running-minimum blocks starting at `b 0 = p`. -/
structure LargeBlockChain (ctx : ArmBlockCtx SD) where
  K : ℕ
  b : Fin (K + 1) → ℕ
  b_zero : b 0 = ctx.p
  b_le_j : ∀ k : Fin (K + 1), b k ≤ ctx.j
  monotone_arm : (∀ k : Fin K, b k.castSucc ≤ b k.succ) ∨ (∀ k : Fin K, b k.succ ≤ b k.castSucc)
  running_min : ∀ k : Fin (K + 1), ∀ i : ℕ, inSeg ctx.p (b k) i → ctx.Δ (b k) ≤ ctx.Δ i
  depth_drop : ∀ k : Fin K, ctx.Δ (b k.succ) ≤ ctx.Δ (b k.castSucc) - 1
  block_norm : ∀ k : Fin K, ∀ i : ℕ, inSeg (b k.castSucc) (b k.succ) i →
    eucOpNorm (ctx.T (b k.castSucc) i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ (b k.castSucc))
  depth_ge_cut : ∀ k : Fin K, ctx.M_cut ≤ ctx.Δ (b k.castSucc)

lemma LargeBlockChain.inSeg_mono {ctx : ArmBlockCtx SD} (ch : LargeBlockChain ctx)
    {r s : Fin (ch.K + 1)} (hrs : r ≤ s) {i : ℕ} (hi : inSeg (ch.b r) (ch.b s) i) :
    inSeg ctx.p (ch.b s) i := by
  rcases ch.monotone_arm with hinc | hdec
  · have hmono : ∀ a c : Fin (ch.K + 1), a ≤ c → ch.b a ≤ ch.b c := fun a c hac => by
      have hfin : ∀ n : ℕ, ∀ h : a.val + n < ch.K + 1, ch.b a ≤ ch.b ⟨a.val + n, h⟩ := fun n => by
        induction n with
        | zero => intro _; exact le_rfl
        | succ m ih =>
          intro h; exact (ih (by omega)).trans (hinc ⟨a.val + m, by omega⟩)
      have hres := hfin (c.val - a.val) (by omega)
      convert hres using 2; ext; dsimp only; omega
    have hpr : ctx.p ≤ ch.b r := by rw [← ch.b_zero]; exact hmono 0 r (Fin.zero_le r)
    have hrb : ch.b r ≤ ch.b s := hmono r s hrs
    dsimp only [inSeg] at hi ⊢; omega
  · have hmono : ∀ a c : Fin (ch.K + 1), a ≤ c → ch.b c ≤ ch.b a := fun a c hac => by
      have hfin : ∀ n : ℕ, ∀ h : a.val + n < ch.K + 1, ch.b ⟨a.val + n, h⟩ ≤ ch.b a := fun n => by
        induction n with
        | zero => intro _; exact le_rfl
        | succ m ih =>
          intro h; exact (hdec ⟨a.val + m, by omega⟩).trans (ih (by omega))
      have hres := hfin (c.val - a.val) (by omega)
      convert hres using 2; ext; dsimp only; omega
    have hrp : ch.b r ≤ ctx.p := by rw [← ch.b_zero]; exact hmono 0 r (Fin.zero_le r)
    have hsr : ch.b s ≤ ch.b r := hmono r s hrs
    dsimp only [inSeg] at hi ⊢; omega

lemma LargeBlockChain.depth_nonneg {ctx : ArmBlockCtx SD} (ch : LargeBlockChain ctx)
    (k : Fin (ch.K + 1)) (h0_nn : 0 ≤ ctx.Δ ctx.p) : 0 ≤ ctx.Δ (ch.b k) := by
  by_cases hk : k.val = 0
  · have : k = 0 := Fin.ext hk; rw [this, ch.b_zero]; exact h0_nn
  · have hk' : k.val - 1 < ch.K := by omega
    let prev : Fin ch.K := ⟨k.val - 1, hk'⟩
    have hsucc : prev.succ = k := Fin.ext (by simp only [Fin.val_succ, prev]; omega)
    have hbn := ch.block_norm prev (ch.b k) (by rw [← hsucc]; exact ⟨min_le_right _ _, le_max_right _ _⟩)
    have hbd := block_depth_bounds ctx.hcons rfl hbn
    have hm_pos : 0 < ctx.Δ (ch.b prev.castSucc) := by
      linarith [ctx.M_cut_ge_two, ch.depth_ge_cut prev]
    exact (mul_nonneg ctx.hκ_pos.le hm_pos.le).trans hbd.1

lemma LargeBlockChain.depth_antitone {ctx : ArmBlockCtx SD} (ch : LargeBlockChain ctx)
    {r s : Fin (ch.K + 1)} (hrs : r ≤ s) : ctx.Δ (ch.b s) ≤ ctx.Δ (ch.b r) :=
  ch.running_min s (ch.b r) (ch.inSeg_mono hrs ⟨min_le_left _ _, le_max_left _ _⟩)

/-! ## 3. Large-Block Propagation Witness & Cauchy Helper -/

/-- Bundled holomorphic propagation witness across a `LargeBlockChain`. -/
structure LargeBlockPropData {ctx : ArmBlockCtx SD} (ch : LargeBlockChain ctx) where
  Z_bdry : Fin (ch.K + 1) → ℂ → ℂ × ℂ
  Z_blk : Fin ch.K → ℤ → ℂ → ℂ × ℂ
  M_blk : Fin ch.K → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  err : Fin ch.K → ℂ → ℂ × ℂ
  Z_zero_eq : ∀ t : ℂ, Z_bdry 0 t = t • ctx.X₀_c ctx.p
  Z_bdry_zero : ∀ k : Fin (ch.K + 1), Z_bdry k 0 = (0, 0)
  Z_bdry_real : ∀ (k : Fin (ch.K + 1)) (t : ℝ),
    |t| < Real.exp (ctx.ε * ctx.M_cut) →
    (Z_bdry k (t : ℂ)).1.im = 0 ∧ (Z_bdry k (t : ℂ)).2.im = 0
  Z_bdry_diff : ∀ k : Fin (ch.K + 1),
    DifferentiableOn ℂ (Z_bdry k) (ball 0 (Real.exp (ctx.ε * (if _hk : k.val = 0 then ctx.M_cut
      else ctx.Δ (ch.b ⟨k.val - 1, by omega⟩)))))
  Z_blk_diff : ∀ (k : Fin ch.K) (i : ℕ), inSeg (ch.b k.castSucc) (ch.b k.succ) i →
    DifferentiableOn ℂ (Z_blk k (i : ℤ)) (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))))
  Z_blk_start : ∀ (k : Fin ch.K) (t : ℂ), t ∈ ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) →
    Z_blk k (ch.b k.castSucc : ℤ) t = Z_bdry k.castSucc t
  Z_blk_end : ∀ (k : Fin ch.K) (t : ℂ), t ∈ ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) →
    Z_blk k (ch.b k.succ : ℤ) t = Z_bdry k.succ t
  Z_blk_real : ∀ (k : Fin ch.K) (i : ℕ), inSeg (ch.b k.castSucc) (ch.b k.succ) i →
    ∀ t : ℝ, |t| < Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc)) →
      (Z_blk k (i : ℤ) (t : ℂ)).1.im = 0 ∧ (Z_blk k (i : ℤ) (t : ℂ)).2.im = 0
  Z_blk_step : ∀ (k : Fin ch.K) (i : ℕ),
    min (ch.b k.castSucc) (ch.b k.succ) ≤ i → i < max (ch.b k.castSucc) (ch.b k.succ) →
    ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      ‖(Z_blk k (i : ℤ) t).1‖ ^ 2 + ‖(Z_blk k (i : ℤ) t).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb (i : ℤ)))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (ctx.orb (i : ℤ)) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb (i : ℤ)) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb (i : ℤ))
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_blk k (i : ℤ) t).1, w₀ + (Z_blk k (i : ℤ) t).2)
      Z_blk k ((i : ℤ) + 1) t = (shifted.1 - base.1, shifted.2 - base.2)
  M_blk_diff : ∀ (k : Fin ch.K) (p q : Fin 2),
    DifferentiableOn ℂ (fun t => M_blk k t p q) (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))))
  M_blk_det : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
    (M_blk k t).det = 1
  M_blk_deriv : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
    deriv (Z_bdry k.succ) t = cMatApp (M_blk k t) (deriv (Z_bdry k.castSucc) t)
  M_blk_entry_le : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
    ∀ p q : Fin 2, ‖M_blk k t p q‖ ≤ 2 * Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc))
  err_le : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
    cNorm (err k t) ≤ ‖t‖ * Real.exp (-ctx.Δ (ch.b k.succ) - 8 * ctx.ε * ctx.Δ (ch.b k.castSucc))
  telescope_eq : ∀ (k : Fin (ch.K + 1)),
    ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * (if _hk : k.val = 0 then ctx.M_cut
      else ctx.Δ (ch.b ⟨k.val - 1, by omega⟩)))),
      Z_bdry k t - t • ctx.X₀_c (ch.b k) =
        ∑ r : Fin k.val, cMatApp (cMatOfReal (ctx.T (ch.b ⟨r.val + 1, by omega⟩) (ch.b k)))
          (err ⟨r.val, by omega⟩ t)
  Z_bdry_err_le : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
    cNorm (Z_bdry k.succ t - t • ctx.X₀_c (ch.b k.succ)) ≤
      ‖t‖ * Real.exp (-ctx.Δ (ch.b k.succ) - 6 * ctx.ε * ctx.Δ (ch.b k.castSucc))
  Z_bdry_le : ∀ (k : Fin (ch.K + 1)),
    ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * (if _hk : k.val = 0 then ctx.M_cut
      else ctx.Δ (ch.b ⟨k.val - 1, by omega⟩)))),
      cNorm (Z_bdry k t) ≤
        ctx.C_5 * (2 + ctx.Δ (ch.b k)) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.Δ (ch.b k))
  Z_blk_le : ∀ (k : Fin ch.K) (i : ℕ), inSeg (ch.b k.castSucc) (ch.b k.succ) i →
    ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      cNorm (Z_blk k (i : ℤ) t) ≤
        2 * ctx.C_5 * (2 + ctx.Δ (ch.b k.castSucc)) ^ ctx.C_5 * ‖t‖ *
          Real.exp (-ctx.κ * ctx.Δ (ch.b k.castSucc))
  X_blk_le : ∀ (k : Fin ch.K) (i : ℕ), inSeg (ch.b k.castSucc) (ch.b k.succ) i →
    ∀ t ∈ closedBall (0 : ℂ) (2 * Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc) / 2)),
      cNorm (deriv (Z_blk k (i : ℤ)) t) ≤ Real.exp (-ctx.κ * ctx.Δ (ch.b k.castSucc) / 2)
  X_bdry_err_le : ∀ (k : Fin ch.K),
    ∀ t ∈ closedBall (0 : ℂ) (2 * Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc) / 2)),
      cNorm (deriv (Z_bdry k.castSucc) t - ctx.X₀_c (ch.b k.castSucc)) ≤
        Real.exp (-ctx.Δ (ch.b k.castSucc) - 4 * ctx.ε * ctx.Δ (ch.b k.castSucc)) ∧
      cNorm (deriv (Z_bdry k.succ) t - ctx.X₀_c (ch.b k.succ)) ≤
        Real.exp (-ctx.Δ (ch.b k.succ) - 4 * ctx.ε * ctx.Δ (ch.b k.castSucc))

/-- Cauchy first-derivative bound in `cNorm` on `closedBall 0 (2 * exp (ε m / 2))` from a uniform
`cNorm` bound on `ball 0 (exp (ε m))`. -/
lemma cNorm_deriv_le_of_ball {g : ℂ → ℂ × ℂ} {ε m B : ℝ}
    (h4 : 4 ≤ Real.exp (ε * m / 2))
    (hg : DifferentiableOn ℂ g (ball 0 (Real.exp (ε * m))))
    (hgb : ∀ s ∈ ball (0 : ℂ) (Real.exp (ε * m)), cNorm (g s) ≤ B)
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) (2 * Real.exp (ε * m / 2))) :
    cNorm (deriv g t) ≤ 6 * B / Real.exp (ε * m) := by
  have he_pos : 0 < Real.exp (ε * m) := Real.exp_pos _
  have hsq : Real.exp (ε * m / 2) * Real.exp (ε * m / 2) = Real.exp (ε * m) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2le : 2 * Real.exp (ε * m / 2) ≤ (1 / 2 : ℝ) * Real.exp (ε * m) := by nlinarith
  set R_c : ℝ := (1 / 3 : ℝ) * Real.exp (ε * m)
  have hRc_pos : 0 < R_c := by dsimp only [R_c]; positivity
  have hsub : closedBall t R_c ⊆ ball 0 (Real.exp (ε * m)) := fun s hs => by
    rw [mem_closedBall, dist_eq_norm] at hs ht
    rw [mem_ball, dist_zero_right]
    calc ‖s‖ = ‖(s - t) + t‖ := by abel_nf
      _ ≤ ‖s - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ R_c + 2 * Real.exp (ε * m / 2) := add_le_add hs (by simpa using ht)
      _ < Real.exp (ε * m) := by dsimp only [R_c]; linarith
  have hnb : ∀ s ∈ closedBall t R_c, ‖g s‖ ≤ B := fun s hs =>
    (norm_le_cNorm (g s)).trans (hgb s (hsub hs))
  have hcauchy := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hg hRc_pos hsub hnb
  have h2 : cNorm (deriv g t) ≤ 2 * ‖deriv g t‖ :=
    (cNorm_le_sqrt_two_mul_norm _).trans (mul_le_mul_of_nonneg_right
      (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (norm_nonneg _))
  calc cNorm (deriv g t) ≤ 2 * (B / R_c) := h2.trans (mul_le_mul_of_nonneg_left hcauchy zero_le_two)
    _ = 6 * B / Real.exp (ε * m) := by dsimp only [R_c]; field_simp [he_pos.ne']; ring

end ArmBlockCtx

end

end SmallParameterStandardMap.TwoPeak.R18
