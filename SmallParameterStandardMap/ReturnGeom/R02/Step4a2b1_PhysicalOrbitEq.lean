module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2a2_SectionEmbArea

@[expose] public section

/-!
# `R02` Stage 4a2b1: Exact Physical Return Orbit Identity

Builds on `Step4a2a2_SectionEmbArea` to define the saddle waiting step count `physWaitSteps` and
total physical return time `physReturnTime`, and prove the exact torus return-orbit identity:
1. `fin3Shift` and `arrIdx_fin3Shift_waitSteps`: mod-3 chart index transition across all four sheet pairs.
2. `standardMap_radianToTorus_slowToRad`, `standardMap_iter3_slowToRad`, and `psiChart_iter_one_step`:
   exact torus-orbit identities connecting iterates of `SmallParameterStandardMap.standardMap k` with `slowStep3 K`
   and `Ψ_j ∘ sigmaCan`.
3. `arrUV_wait_eq_depUV` and `physOrbit_return_eq`: exact physical orbit identity
   `(standardMap k)^[physReturnTime ...] (sectionEmb i (x, w)) = sectionEmb j (X_out - ⌊X_out⌋, w')`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Waiting step count, physical return time, and `Fin 3` step arithmetic -/

/-- Exact integer saddle waiting step count `r = (sgn_i + sgn_j) - 3 * ⌊X_out⌋`. -/
noncomputable def physWaitSteps (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℝ × ℝ) : ℤ :=
  let w_out := kickMap pack ρ₂_s loc K (sheetSign i) b_k ((p.1 : ℂ), (p.2 : ℂ))
  let x' := w_out.1.re
  let w' := w_out.2.re
  let j : Bool := if 0 < w' then i else !i
  let X_out := x' + delayReal pack ρ₂_s loc K b_k i w'
  (if i then (1 : ℤ) else -1) + (if j then (1 : ℤ) else -1) - 3 * ⌊X_out⌋

/-- Total physical first-return time `τ = 3 * N + r.toNat` (`R02` Sec 5). -/
noncomputable def physReturnTime (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℝ × ℝ) : ℕ :=
  3 * flightSteps loc.H K + (physWaitSteps pack ρ₂_s loc K b_k i p).toNat

/-- Cyclic shift `(j + m) mod 3` in `Fin 3`. -/
def fin3Shift (j : Fin 3) (m : ℕ) : Fin 3 :=
  ⟨(j.val + m) % 3, Nat.mod_lt _ (by norm_num)⟩

lemma fin3Shift_zero (j : Fin 3) : fin3Shift j 0 = j := by
  ext; simp [fin3Shift, Nat.mod_eq_of_lt j.isLt]

lemma fin3Shift_succ (j : Fin 3) (m : ℕ) : fin3Shift j (m + 1) = fin3Shift (fin3Shift j m) 1 := by
  ext; dsimp [fin3Shift]; omega

lemma arrIdx_fin3Shift_waitSteps (i j : Bool) {r : ℤ} (hr0 : 0 ≤ r)
    (hmod : ∃ m : ℤ, r = (if i then (1 : ℤ) else -1) + (if j then (1 : ℤ) else -1) - 3 * m) :
    fin3Shift (arrIdx (sheetSign i)) r.toNat = depIdx (sheetSign j) := by
  obtain ⟨m, hm⟩ := hmod
  have hrt : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hval : ((arrIdx (sheetSign i)).val + r.toNat) % 3 = (depIdx (sheetSign j)).val := by
    have h1 : (((arrIdx (sheetSign i)).val : ℤ) + r) % 3 = ((depIdx (sheetSign j)).val : ℤ) := by
      cases i <;> cases j <;>
        simp only [sheetSign, arrIdx, depIdx, Bool.false_eq_true, ↓reduceIte,
          show (-1 : ℝ) ≠ 1 by norm_num, Fin.val_one, Fin.val_two] at hm ⊢ <;> omega
    omega
  ext; exact hval

/-! ## 2. Torus orbit lemmas for `slowToRad`, `slowStep`, `slowStep3`, and `psiChart` -/

lemma radianToTorus_add_two_pi_fst (X p : ℝ) :
    SmallParameterStandardMap.radianToTorus (X + 2 * Real.pi, p) = SmallParameterStandardMap.radianToTorus (X, p) := by
  unfold SmallParameterStandardMap.radianToTorus
  refine Prod.ext ?_ rfl
  have h1 : (X + 2 * Real.pi) / (2 * Real.pi) = X / (2 * Real.pi) + 1 := by
    field_simp [Real.two_pi_pos.ne']
  rw [h1, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

lemma radianToTorus_sub_two_pi_fst (X p : ℝ) :
    SmallParameterStandardMap.radianToTorus (X - 2 * Real.pi, p) = SmallParameterStandardMap.radianToTorus (X, p) := by
  have h := radianToTorus_add_two_pi_fst (X - 2 * Real.pi) p
  rw [sub_add_cancel] at h; exact h.symm

lemma slowToRad_add_two_pi_fst {K : ℝ} {z : ℂ × ℂ} (hz : |z.1.im| < 1) (hK : |K| ≤ kMaxSlow 1) :
    slowToRad K (z.1 + 2 * (Real.pi : ℂ), z.2) =
      ((slowToRad K z).1 + 2 * (Real.pi : ℂ), (slowToRad K z).2) := by
  unfold slowToRad; dsimp only
  rw [φSlow_add_two_pi hz.le hK, LSlow_add_two_pi hz.le hK, deriv_φSlow_add_two_pi hz hK]

lemma slowToRad_sub_two_pi_fst {K : ℝ} {z : ℂ × ℂ} (hz : |z.1.im| < 1) (hK : |K| ≤ kMaxSlow 1) :
    slowToRad K (z.1 - 2 * (Real.pi : ℂ), z.2) =
      ((slowToRad K z).1 - 2 * (Real.pi : ℂ), (slowToRad K z).2) := by
  have h := slowToRad_add_two_pi_fst (K := K) (z := (z.1 - 2 * (Real.pi : ℂ), z.2)) (by simpa using hz) hK
  have h1 : z.1 - 2 * (Real.pi : ℂ) + 2 * (Real.pi : ℂ) = z.1 := by ring
  rw [h1] at h
  exact Prod.ext (by have := congrArg Prod.fst h; dsimp only at this; linear_combination -this)
    (congrArg Prod.snd h).symm

lemma standardMap_radianToTorus_slowToRad {k : ℝ} (hk0 : 0 < k)
    (hKinv : |SmallParameterStandardMap.K k| ≤ kMaxInv 1) {z : ℂ × ℂ} (hz1 : z.1.im = 0) (hz2 : z.2.im = 0) :
    let K := SmallParameterStandardMap.K k
    (slowStep K z).1.im = 0 ∧ (slowStep K z).2.im = 0 ∧
    SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.radianToTorus ((slowToRad K z).1.re, (slowToRad K z).2.re)) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K (slowStep K z)).1.re, (slowToRad K (slowStep K z)).2.re) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKinv0 : |K| ≤ kMaxInv 0 := hKinv.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKs1 : |K| ≤ kMaxSlow 1 :=
    (hKinv.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 1))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hz_eq : z = ((z.1.re : ℂ), (z.2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl hz1) (Complex.ext rfl hz2)
  have hrad_im : (slowToRad K z).1.im = 0 ∧ (slowToRad K z).2.im = 0 := by
    rw [hz_eq]; exact slowToRad_real_im hKs1
  set w_rad : ℝ × ℝ := ((slowToRad K z).1.re, (slowToRad K z).2.re)
  have hto_eq : slowToRad K z = ((w_rad.1 : ℂ), (w_rad.2 : ℂ)) :=
    Prod.ext (Complex.ext rfl hrad_im.1) (Complex.ext rfl hrad_im.2)
  have hstep_rad : radianStepC K (slowToRad K z) =
      (((Splitting.R01.radianStep K w_rad).1 : ℂ), ((Splitting.R01.radianStep K w_rad).2 : ℂ)) := by
    rw [hto_eq]; unfold radianStepC Splitting.R01.radianStep; dsimp only
    refine Prod.ext ?_ ?_ <;> (push_cast; rfl)
  have hstep_slow_im : (slowStep K z).1.im = 0 ∧ (slowStep K z).2.im = 0 := by
    unfold slowStep; rw [hstep_rad]
    set wr1 := Splitting.R01.radianStep K w_rad
    have hq_im : (φSlowInv K (wr1.1 : ℂ)).im = 0 := φSlowInv_real_im hKinv0
    set qr : ℝ := (φSlowInv K (wr1.1 : ℂ)).re
    have hq_eq : φSlowInv K (wr1.1 : ℂ) = (qr : ℂ) := Complex.ext rfl hq_im
    refine ⟨hq_im, ?_⟩
    unfold radToSlow; dsimp only; rw [hq_eq]
    have hL_im : (LSlow K (qr : ℂ)).im = 0 :=
      LSlow_real_im (hKs1.trans (by unfold kMaxSlow; gcongr; norm_num))
    have hφ'_im : (deriv (φSlow K) (qr : ℂ)).im = 0 := by
      have hmem : (qr : ℂ) ∈ strip 1 := by simp [mem_strip]
      have hd := (φSlow_differentiableOn hKs1).differentiableAt ((isOpen_strip 1).mem_nhds hmem)
      exact (hasDerivAt_re_and_im_zero_of_real (δ := 1) (by norm_num) hd.hasDerivAt fun x _ =>
        φSlow_real_im (hKs1.trans (by unfold kMaxSlow; gcongr; norm_num))).2
    have hL_eq : LSlow K (qr : ℂ) = ((LSlow K (qr : ℂ)).re : ℂ) := Complex.ext rfl hL_im
    have hφ'_eq : deriv (φSlow K) (qr : ℂ) = ((deriv (φSlow K) (qr : ℂ)).re : ℂ) := Complex.ext rfl hφ'_im
    rw [hL_eq, hφ'_eq, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  have hback : slowToRad K (slowStep K z) = radianStepC K (slowToRad K z) := by
    unfold slowStep
    exact slowToRad_radToSlow (ρ := 0) le_rfl hK0 (by rw [hstep_rad]; simp) hKinv0
  refine ⟨hstep_slow_im.1, hstep_slow_im.2, ?_⟩
  rw [standardMap_radianToTorus, hback, hstep_rad]; rfl

lemma standardMap_iter3_slowToRad {k : ℝ} (hk0 : 0 < k)
    (hKinv : |SmallParameterStandardMap.K k| ≤ kMaxInv 1) {z : ℂ × ℂ} (hz1 : z.1.im = 0) (hz2 : z.2.im = 0) (m : ℕ) :
    let K := SmallParameterStandardMap.K k
    ((slowStep3 K)^[m] z).1.im = 0 ∧ ((slowStep3 K)^[m] z).2.im = 0 ∧
    (SmallParameterStandardMap.standardMap k)^[3 * m] (SmallParameterStandardMap.radianToTorus ((slowToRad K z).1.re, (slowToRad K z).2.re)) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K ((slowStep3 K)^[m] z)).1.re, (slowToRad K ((slowStep3 K)^[m] z)).2.re) := by
  set K := SmallParameterStandardMap.K k
  have hKs1 : |K| ≤ kMaxSlow 1 :=
    (hKinv.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 1))).trans (by unfold kMaxSlow; gcongr; norm_num)
  induction m with
  | zero => exact ⟨hz1, hz2, rfl⟩
  | succ m ih =>
    obtain ⟨hm1, hm2, hm_eq⟩ := ih
    set zm := (slowStep3 K)^[m] z
    have hs1 := standardMap_radianToTorus_slowToRad hk0 hKinv hm1 hm2
    have hs2 := standardMap_radianToTorus_slowToRad hk0 hKinv hs1.1 hs1.2.1
    have hs3 := standardMap_radianToTorus_slowToRad hk0 hKinv hs2.1 hs2.2.1
    set z3 := (slowStep K)^[3] zm
    have hz3_im : z3.1.im = 0 ∧ z3.2.im = 0 := ⟨hs3.1, hs3.2.1⟩
    have hstep3_eq : (slowStep3 K)^[m + 1] z = (z3.1 - 2 * (Real.pi : ℂ), z3.2) := by
      rw [Function.iterate_succ_apply']; rfl
    refine ⟨by rw [hstep3_eq]; simp [hz3_im.1], by rw [hstep3_eq]; exact hz3_im.2, ?_⟩
    rw [show 3 * (m + 1) = 3 + 3 * m by ring, Function.iterate_add_apply, hm_eq]
    change SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.standardMap k _)) = _
    rw [hs1.2.2, hs2.2.2, hs3.2.2, hstep3_eq,
      slowToRad_sub_two_pi_fst (by rw [hz3_im.1, abs_zero]; norm_num) hKs1]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
    exact (radianToTorus_sub_two_pi_fst _ _).symm

lemma sigmaCan_real_im {pack : SaddleChartsPack} {K τ : ℝ} {u : ℂ × ℂ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hu1 : u.1.im = 0) (hu2 : u.2.im = 0)
    (hprod : |u.1.re * u.2.re| ≤ pack.RA) :
    (sigmaCan τ (pack.A_can K) u).1.im = 0 ∧ (sigmaCan τ (pack.A_can K) u).2.im = 0 := by
  have hu_eq : u.1 * u.2 = ((u.1.re * u.2.re : ℝ) : ℂ) := by
    rw [Complex.ext_iff]; simp [hu1, hu2]
  have hA_im : (pack.A_can K (u.1 * u.2)).im = 0 := by rw [hu_eq]; exact pack.A_real hK0 hKK₀ _ hprod
  set Ar : ℝ := (pack.A_can K (u.1 * u.2)).re
  have hA_eq : pack.A_can K (u.1 * u.2) = (Ar : ℂ) := Complex.ext rfl hA_im
  have hu1_eq : u.1 = (u.1.re : ℂ) := Complex.ext rfl hu1
  have hu2_eq : u.2 = (u.2.re : ℂ) := Complex.ext rfl hu2
  unfold sigmaCan; dsimp only; rw [hA_eq]
  constructor
  · rw [hu1_eq]
    have h1 : Complex.exp ((τ : ℂ) * (Ar : ℂ)) * (u.1.re : ℂ) = ((Real.exp (τ * Ar) * u.1.re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.ofReal_im]
  · rw [hu2_eq]
    have h2 : Complex.exp (-((τ : ℂ) * (Ar : ℂ))) * (u.2.re : ℂ) = ((Real.exp (-(τ * Ar)) * u.2.re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h2, Complex.ofReal_im]

/-- Iterated 1-step torus orbit inside the 3-periodic saddle charts `Ψ₀, Ψ₁, Ψ₂`. -/
theorem psiChart_iter_one_step {pack : SaddleChartsPack} {k : ℝ}
    (hk0 : 0 < k) (hKK₀ : SmallParameterStandardMap.K k ≤ pack.K₀) (hKinv : |SmallParameterStandardMap.K k| ≤ kMaxInv 1)
    (j : Fin 3) {u : ℂ × ℂ} (hu1 : u.1.im = 0) (hu2 : u.2.im = 0) (m : ℕ)
    (hball : ∀ l ≤ m, sigmaCan ((l : ℝ) * (Splitting.R01.hSaddle (SmallParameterStandardMap.K k) / 3)) (pack.A_can (SmallParameterStandardMap.K k)) u ∈
      ball (0 : ℂ × ℂ) pack.ρ₂) :
    let K := SmallParameterStandardMap.K k
    let h := Splitting.R01.hSaddle K
    let u_m := sigmaCan ((m : ℝ) * (h / 3)) (pack.A_can K) u
    let z_0 := psiChart K (pack.Φ_sym K) (pack.A_can K) j u
    let z_m := psiChart K (pack.Φ_sym K) (pack.A_can K) (fin3Shift j m) u_m
    (SmallParameterStandardMap.standardMap k)^[m] (SmallParameterStandardMap.radianToTorus ((slowToRad K z_0).1.re, (slowToRad K z_0).2.re)) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K z_m).1.re, (slowToRad K z_m).2.re) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  set h := Splitting.R01.hSaddle K
  have hKs1 : |K| ≤ kMaxSlow 1 :=
    (hKinv.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 1))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hu_prod : |u.1.re * u.2.re| ≤ pack.RA := by
    have h0 := mem_ball_zero_iff.mp (hball 0 (Nat.zero_le m))
    have hs0 : sigmaCan ((0 : ℕ) * (h / 3)) (pack.A_can K) u = u := by unfold sigmaCan; simp
    rw [hs0, Prod.norm_def] at h0
    have h1 : |u.1.re| < pack.ρ₂ := (Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt h0)
    have h2 : |u.2.re| < pack.ρ₂ := (Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt h0)
    rw [abs_mul]
    calc |u.1.re| * |u.2.re| ≤ pack.ρ₂ * pack.ρ₂ := mul_le_mul h1.le h2.le (abs_nonneg _) pack.hρ₂.le
      _ = pack.ρ₂ ^ 2 := by ring
      _ ≤ pack.RA := pack.hρ₂_sq
  induction m with
  | zero =>
    have hs0 : sigmaCan ((0 : ℕ) * (h / 3)) (pack.A_can K) u = u := by unfold sigmaCan; simp
    dsimp only; rw [hs0, fin3Shift_zero]; rfl
  | succ m ih =>
    have ihm := ih (fun l hl => hball l (hl.trans (Nat.le_succ m)))
    set um := sigmaCan ((m : ℝ) * (h / 3)) (pack.A_can K) u
    set um1 := sigmaCan (((m + 1 : ℕ) : ℝ) * (h / 3)) (pack.A_can K) u
    have hum1_eq : sigmaCan (h / 3) (pack.A_can K) um = um1 := by
      dsimp only [um, um1]; rw [sigmaCan_add]; congr 1; push_cast; ring
    have hum_in : um ∈ ball (0 : ℂ × ℂ) pack.ρ₂ := hball m (Nat.le_succ m)
    have hum_im := sigmaCan_real_im hK0 hKK₀ hu1 hu2 hu_prod (τ := (m : ℝ) * (h / 3))
    have hum1_im := sigmaCan_real_im hK0 hKK₀ hu1 hu2 hu_prod (τ := ((m + 1 : ℕ) : ℝ) * (h / 3))
    have hΨ_real_of : ∀ (idx : Fin 3) {v : ℂ × ℂ}, v ∈ ball (0 : ℂ × ℂ) pack.ρ₂ → v.1.im = 0 → v.2.im = 0 →
        (psiChart K (pack.Φ_sym K) (pack.A_can K) idx v).1.im = 0 ∧
        (psiChart K (pack.Φ_sym K) (pack.A_can K) idx v).2.im = 0 := fun idx v hv hv1 hv2 => by
      have hv_eq : v = ((v.1.re : ℂ), (v.2.re : ℂ)) := Prod.ext (Complex.ext rfl hv1) (Complex.ext rfl hv2)
      have hn := mem_ball_zero_iff.mp hv; rw [Prod.norm_def] at hn
      rw [hv_eq]
      exact pack.Ψ_real hK0 hKK₀ idx _ _ ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))
    have hzm_im := hΨ_real_of (fin3Shift j m) hum_in hum_im.1 hum_im.2
    have hstep := (standardMap_radianToTorus_slowToRad hk0 hKinv hzm_im.1 hzm_im.2).2.2
    have hone := pack.Ψ_one_step hK0 hKK₀ um hum_in
    dsimp only at ihm ⊢
    rw [Function.iterate_succ_apply', ihm, hstep, fin3Shift_succ]
    have hcases : fin3Shift j m = 0 ∨ fin3Shift j m = 1 ∨ fin3Shift j m = 2 := by
      match hval : (fin3Shift j m).val with
      | 0 => left; exact Fin.ext hval
      | 1 => right; left; exact Fin.ext hval
      | 2 => right; right; exact Fin.ext hval
      | n + 3 => have := (fin3Shift j m).isLt; omega
    rcases hcases with hk0' | hk1' | hk2'
    · rw [hk0', show fin3Shift 0 1 = 1 from rfl, hone.1, hum1_eq]
    · rw [hk1', show fin3Shift 1 1 = 2 from rfl, hone.2.1, hum1_eq]
    · rw [hk2', show fin3Shift 2 1 = 0 from rfl, hone.2.2, hum1_eq]
      have hzm1_im := hΨ_real_of 0 (hball (m + 1) le_rfl) hum1_im.1 hum1_im.2
      rw [slowToRad_add_two_pi_fst (by rw [hzm1_im.1, abs_zero]; norm_num) hKs1]
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
        Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
      exact radianToTorus_add_two_pi_fst _ _

/-! ## 3. Exact saddle waiting bridge and physical orbit return identity -/

/-- Exact coordinate bridge in the saddle chart: advancing `arrUV sgn_i (T, b w')` by `r` steps
of `sigmaCan (h/3)` lands exactly on `depUV sgn_j (t_next, b w')` for both `w' > 0` and `w' < 0`. -/
lemma arrUV_wait_eq_depUV {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K b_k T w' t_next : ℝ} {r : ℕ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hb0 : 0 < b_k) (hw'_ne : w' ≠ 0)
    (hbw' : |b_k * w'| ≤ pack.RA / 32) (i : Bool)
    (hwait_eq : T + (r : ℝ) * (Splitting.R01.hSaddle K / 3) - t_next =
      (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re) :
    let j : Bool := if 0 < w' then i else !i
    let h := Splitting.R01.hSaddle K
    sigmaCan ((r : ℝ) * (h / 3)) (pack.A_can K)
      (arrUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d ((T : ℂ), ((b_k * w' : ℝ) : ℂ))) =
    depUV (pack.A_can K) (pack.I_of_E K) (sheetSign j) loc.d ((t_next : ℂ), ((b_k * w' : ℝ) : ℂ)) := by
  set h := Splitting.R01.hSaddle K
  set σ : ℝ := if 0 < w' then 1 else -1
  set j : Bool := if 0 < w' then i else !i
  have hsgn_i2 : (sheetSign i) ^ 2 = 1 := by cases i <;> simp [sheetSign]
  have hsgn_mul : sheetSign i * σ = sheetSign j := by
    cases i <;> by_cases hw : 0 < w' <;> simp [σ, j, sheetSign, hw]
  have hσ2 : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσw'_pos : 0 < σ * w' := by
    dsimp [σ]; split_ifs with hw
    · linarith
    · have : w' < 0 := lt_of_le_of_ne (not_lt.mp hw) hw'_ne; linarith
  have hI_im : (pack.I_of_E K ((b_k * w' : ℝ) : ℂ)).im = 0 := pack.I_real hK0 hKK₀ _ (by linarith [pack.hRA])
  set Ir : ℝ := (pack.I_of_E K ((b_k * w' : ℝ) : ℂ)).re
  have hI_eq : pack.I_of_E K ((b_k * w' : ℝ) : ℂ) = (Ir : ℂ) := Complex.ext rfl hI_im
  have hσIr_pos : 0 < σ * Ir := by
    have hI_sub := I_sub_id_le pack hK0 hKK₀ (e := ((b_k * w' : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw')
    rw [Complex.norm_real, Real.norm_eq_abs] at hI_sub
    have h1 : |Ir - b_k * w'| ≤ (1 / 32) * |b_k * w'| := by
      have hre := (Complex.abs_re_le_norm (pack.I_of_E K ((b_k * w' : ℝ) : ℂ) - ((b_k * w' : ℝ) : ℂ))).trans hI_sub
      rw [Complex.sub_re, Complex.ofReal_re] at hre
      calc |Ir - b_k * w'| ≤ (1 / pack.RA) * |b_k * w'| ^ 2 := hre
        _ = (|b_k * w'| / pack.RA) * |b_k * w'| := by ring
        _ ≤ (1 / 32) * |b_k * w'| := mul_le_mul_of_nonneg_right ((div_le_iff₀ pack.hRA).mpr (by linarith)) (abs_nonneg _)
    have hbw_abs : |b_k * w'| = b_k * (σ * w') := by
      rw [abs_mul, abs_of_pos hb0]; dsimp [σ]; split_ifs with hw
      · rw [abs_of_pos hw]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hw) hw'_ne)]; ring
    have h2 : |σ * Ir - σ * (b_k * w')| ≤ (1 / 32) * (b_k * (σ * w')) := by
      rw [← mul_sub, abs_mul, hσ_abs, one_mul, ← hbw_abs]; exact h1
    linarith [(abs_le.mp h2).1, mul_pos hb0 hσw'_pos]
  have hI_in := (pack.I_inv hK0 hKK₀ ((b_k * w' : ℝ) : ℂ)
    (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [pack.hRA]))).1
  have hA_im : (pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).im = 0 := by
    rw [hI_eq]; exact pack.A_real hK0 hKK₀ _ ((Complex.abs_re_le_norm _).trans ((mem_closedBall_zero_iff.mp hI_in).trans (by linarith [pack.hRA])))
  set Ar : ℝ := (pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).re
  have hA_eq : pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ)) = (Ar : ℂ) := Complex.ext rfl hA_im
  have hA_pos : 0 < Ar := by
    have hbd := pack.A_bd hK0 hKK₀ _ (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hI_in).trans_lt (by linarith [pack.hRA])))
    have hre := (Complex.abs_re_le_norm _).trans hbd
    rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
  have hwait_re : (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re = Real.log (loc.d ^ 2 / (σ * Ir)) / Ar := by
    unfold delayWaitHolo; dsimp only
    have hσ_c : (if (0 : ℝ) < (w' : ℂ).re then (1 : ℝ) else -1) = σ := by simp [σ]
    rw [hσ_c, ← Complex.ofReal_mul, hA_eq, hI_eq]
    have harg_pos : 0 < loc.d ^ 2 / (σ * Ir) := div_pos (sq_pos_of_pos loc.hd_pos) hσIr_pos
    have harg_eq : (loc.d : ℂ) ^ 2 / ((σ : ℂ) * (Ir : ℂ)) = ((loc.d ^ 2 / (σ * Ir) : ℝ) : ℂ) := by push_cast; rfl
    rw [harg_eq, ← Complex.ofReal_log harg_pos.le, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hwait_re] at hwait_eq
  have hexp_diff : Real.exp ((T + (r : ℝ) * (h / 3) - t_next) * Ar) = loc.d ^ 2 / (σ * Ir) := by
    rw [hwait_eq, div_mul_cancel₀ _ hA_pos.ne', Real.exp_log (div_pos (sq_pos_of_pos loc.hd_pos) hσIr_pos)]
  have hexp_pos_eq : Real.exp ((T + (r : ℝ) * (h / 3)) * Ar) = (loc.d ^ 2 / (σ * Ir)) * Real.exp (t_next * Ar) := by
    rw [← hexp_diff, ← Real.exp_add]; congr 1; ring
  have hexp_neg_eq : Real.exp (-((T + (r : ℝ) * (h / 3)) * Ar)) = ((σ * Ir) / loc.d ^ 2) * Real.exp (-(t_next * Ar)) := by
    have h1 : Real.exp (-((T + (r : ℝ) * (h / 3) - t_next) * Ar)) = (σ * Ir) / loc.d ^ 2 := by
      rw [Real.exp_neg, hexp_diff, inv_div]
    rw [← h1, ← Real.exp_add]; congr 1; ring
  dsimp only
  rw [sigmaCan_arrUV _ _ _ hsgn_i2 loc.hd_pos.ne']
  unfold arrUV depUV; dsimp only
  rw [hA_eq, hI_eq]
  have hd_ne : loc.d ≠ 0 := loc.hd_pos.ne'
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hIr_ne : Ir ≠ 0 := fun h0 => by rw [h0, mul_zero] at hσIr_pos; linarith
  refine Prod.ext ?_ ?_
  · dsimp only
    have hL : (sheetSign i : ℂ) * ((Ir : ℂ) / (loc.d : ℂ)) * Complex.exp (((T : ℂ) + ((r : ℝ) * (h / 3) : ℝ)) * (Ar : ℂ)) =
        ((sheetSign i * (Ir / loc.d) * Real.exp ((T + (r : ℝ) * (h / 3)) * Ar) : ℝ) : ℂ) := by push_cast; rfl
    have hR : (sheetSign j : ℂ) * (loc.d : ℂ) * Complex.exp ((t_next : ℂ) * (Ar : ℂ)) =
        ((sheetSign j * loc.d * Real.exp (t_next * Ar) : ℝ) : ℂ) := by push_cast; rfl
    rw [hL, hR]; congr 1
    rw [hexp_pos_eq, ← hsgn_mul]
    have h1 : Ir / loc.d * (loc.d ^ 2 / (σ * Ir)) = σ * loc.d := by
      field_simp [hd_ne, hσ_ne, hIr_ne]; linear_combination -hσ2
    calc sheetSign i * (Ir / loc.d) * (loc.d ^ 2 / (σ * Ir) * Real.exp (t_next * Ar))
        = sheetSign i * (Ir / loc.d * (loc.d ^ 2 / (σ * Ir))) * Real.exp (t_next * Ar) := by ring
      _ = sheetSign i * (σ * loc.d) * Real.exp (t_next * Ar) := by rw [h1]
      _ = sheetSign i * σ * loc.d * Real.exp (t_next * Ar) := by ring
  · dsimp only
    have hL : (sheetSign i : ℂ) * (loc.d : ℂ) * Complex.exp (-(((T : ℂ) + ((r : ℝ) * (h / 3) : ℝ)) * (Ar : ℂ))) =
        ((sheetSign i * loc.d * Real.exp (-((T + (r : ℝ) * (h / 3)) * Ar)) : ℝ) : ℂ) := by push_cast; rfl
    have hR : (sheetSign j : ℂ) * ((Ir : ℂ) / (loc.d : ℂ)) * Complex.exp (-((t_next : ℂ) * (Ar : ℂ))) =
        ((sheetSign j * (Ir / loc.d) * Real.exp (-(t_next * Ar)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hL, hR]; congr 1
    rw [hexp_neg_eq, ← hsgn_mul]
    field_simp [hd_ne]

/-- Exact physical return orbit identity:
`(standardMap k)^[physReturnTime ... i (x, w)] (sectionEmb i (x, w)) = sectionEmb j (X_out - ⌊X_out⌋, w')`. -/
theorem physOrbit_return_eq {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {k b_k : ℝ}
    (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4)
    (hb0 : 0 < b_k) (hKinv : |SmallParameterStandardMap.K k| ≤ kMaxInv 1)
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4)
    (i : Bool) {x w : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hbw : |b_k * w| < loc.r_E)
    (hw'_ne : (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re ≠ 0)
    (hbw' : |b_k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re| < loc.r_E)
    (hr_pos : 0 < physWaitSteps pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i (x, w)) :
    let K := SmallParameterStandardMap.K k
    let w_out := kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))
    let w' := w_out.2.re
    let j : Bool := if 0 < w' then i else !i
    let X_out := w_out.1.re + delayReal pack ρ₂_s loc K b_k i w'
    (SmallParameterStandardMap.standardMap k)^[physReturnTime pack ρ₂_s loc K b_k i (x, w)]
      (sectionEmb pack ρ₂_s loc K b_k i (x, w)) =
      sectionEmb pack ρ₂_s loc K b_k j (X_out - (⌊X_out⌋ : ℝ), w') := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  set sgn_i := sheetSign i
  have hsgn_i : sgn_i = 1 ∨ sgn_i = -1 := by cases i <;> simp [sgn_i, sheetSign]
  have hsgn_i2 : sgn_i ^ 2 = 1 := by rcases hsgn_i with h' | h' <;> rw [h'] <;> norm_num
  set t₀_i := symCrossingTime pack ρ₂_s loc K sgn_i
  set t_red : ℝ := t₀_i + h * (x - 1 / 2)
  set S := flightMapRaw pack K sgn_i loc.d (flightSteps loc.H K)
  have hfl_x : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hx.2⟩
  have ht_lt : |t_red| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]; have : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    nlinarith [ht₀ i, hh14])
  have hloc_p := loc.hloc hK0 hKK' sgn_i hsgn_i ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))
    (by simpa using ht_lt.trans (by norm_num)) (by simpa using hρ_pos)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw)
  have hreal_S := loc.hreal hK0 hKK' sgn_i hsgn_i t_red (b_k * w) (ht_lt.trans (by norm_num)) hbw
  set w_out := kickMap pack ρ₂_s loc K sgn_i b_k ((x : ℂ), (w : ℂ))
  set x' : ℝ := w_out.1.re
  set w' : ℝ := w_out.2.re
  set j : Bool := if 0 < w' then i else !i
  set sgn_j := sheetSign j
  have hsgn_j : sgn_j = 1 ∨ sgn_j = -1 := by dsimp [sgn_j, sheetSign]; split_ifs <;> simp
  set t₀_j := symCrossingTime pack ρ₂_s loc K sgn_j
  set X_out : ℝ := x' + delayReal pack ρ₂_s loc K b_k i w'
  set x_next : ℝ := X_out - (⌊X_out⌋ : ℝ)
  set t_next : ℝ := t₀_j + h * (x_next - 1 / 2)
  set r_int : ℤ := physWaitSteps pack ρ₂_s loc K b_k i (x, w)
  set r : ℕ := r_int.toNat
  set N : ℕ := flightSteps loc.H K
  have hr_cast : (r : ℝ) = (r_int : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr_pos.le
  have hw_out_eq : w_out = (((S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).1 + (t₀_i : ℂ)) / (h : ℂ) + 1 / 2,
      (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).2 / (b_k : ℂ)) := by
    unfold w_out kickMap; dsimp only
    rw [Complex.ofReal_re, hfl_x]; push_cast
    have hte : (t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 0 - 1 / 2) = (t_red : ℂ) := by dsimp [t_red]; push_cast; ring
    rw [hte, zero_add]
  set T_r : ℝ := (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).1.re
  have hS_eq : S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ)) = ((T_r : ℂ), ((b_k * w' : ℝ) : ℂ)) := by
    refine Prod.ext (Complex.ext rfl hreal_S.1) ?_
    have hw'_eq : w' = (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).2.re / b_k := by
      dsimp only [w']; rw [hw_out_eq, Complex.div_ofReal_re]
    have hre2 : (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).2.re = b_k * w' := by
      rw [hw'_eq, mul_div_cancel₀ _ hb0.ne']
    exact Complex.ext (by simpa using hre2) hreal_S.2
  have hx'_eq : x' = (T_r + t₀_i) / h + 1 / 2 := by
    dsimp only [x']; rw [hw_out_eq]
    have h1 : ((S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).1 + (t₀_i : ℂ)) = ((T_r + t₀_i : ℝ) : ℂ) := by
      rw [hS_eq]; push_cast; rfl
    rw [h1, ← Complex.ofReal_div, Complex.add_re, Complex.ofReal_re]; norm_num
  have hwait_eq : T_r + (r : ℝ) * (h / 3) - t_next = (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re := by
    have hdel_re : delayReal pack ρ₂_s loc K b_k i w' =
        ((-t₀_i + -t₀_j) - (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re) / h + (sgn_i + sgn_j) / 3 := by
      unfold delayReal delayHolo; dsimp only
      have hjc : (if (0 : ℝ) < (w' : ℂ).re then i else !i) = j := by simp [j]
      rw [hjc, Complex.add_re, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    have hr_def : (r_int : ℝ) = sgn_i + sgn_j - 3 * (⌊X_out⌋ : ℝ) := by
      dsimp only [r_int, physWaitSteps, sgn_i, sgn_j, sheetSign]
      change (((if i then (1 : ℤ) else -1) + (if j then (1 : ℤ) else -1) - 3 * ⌊X_out⌋ : ℤ) : ℝ) = _
      cases i <;> by_cases hw : 0 < w' <;> simp [j, hw] <;> ring
    have hX_val : X_out = (T_r + t₀_i) / h + 1 / 2 +
        ((-t₀_i + -t₀_j) - (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re) / h + (sgn_i + sgn_j) / 3 := by
      dsimp only [X_out]; rw [hx'_eq, hdel_re]; ring
    dsimp only [t_next, x_next]
    rw [hr_cast, hr_def]
    calc T_r + (sgn_i + sgn_j - 3 * (⌊X_out⌋ : ℝ)) * (h / 3) - (t₀_j + h * (X_out - (⌊X_out⌋ : ℝ) - 1 / 2))
        = T_r + (sgn_i + sgn_j) * (h / 3) - t₀_j - h * X_out + h / 2 := by ring
      _ = (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re := by rw [hX_val]; field_simp [hh0.ne']; ring
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i) u_dep
  set w_arr := arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((T_r : ℂ), ((b_k * w' : ℝ) : ℂ))
  have hwa_eq : w_arr = psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn_i) ((slowStep3 K)^[N] z₀) := by
    have hwa : arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))) =
        psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn_i) ((slowStep3 K)^[N] z₀) :=
      hloc_p.2.2.2.2.2.2.1
    rw [hS_eq] at hwa; exact hwa
  have hzN_eq : (slowStep3 K)^[N] z₀ = psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn_i) w_arr := by
    have hinv_z := hloc_p.2.2.1
    rw [hwa_eq]
    unfold arrIdx at hinv_z ⊢
    rcases hsgn_i with hs1 | hs1
    · rw [hs1] at hinv_z ⊢; simp only [↓reduceIte] at hinv_z ⊢
      have h1 : (slowStep3 K)^[N] z₀ ∈ ball (2 * (ω : ℂ), (0 : ℂ)) (pack.r_inv / 2) := by
        simpa [arrCenter, z₀, u_dep, hs1] using hinv_z
      exact (pack.Ψinv2_props hK0 hKK₀ _ (by rw [mem_ball] at h1 ⊢; exact h1.trans (by linarith [pack.hr_inv]))).2.2.2.symm
    · rw [hs1] at hinv_z ⊢; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hinv_z ⊢
      have h1 : (slowStep3 K)^[N] z₀ ∈ ball ((ω : ℂ), (0 : ℂ)) (pack.r_inv / 2) := by
        simpa [arrCenter, z₀, u_dep, hs1, show (-1 : ℝ) ≠ 1 by norm_num] using hinv_z
      exact (pack.Ψinv1_props hK0 hKK₀ _ (by rw [mem_ball] at h1 ⊢; exact h1.trans (by linarith [pack.hr_inv]))).2.2.2.symm
  have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 := depUV_real_im pack hK0 hKK₀ (hbw.le.trans loc.hrE_le)
  have hz₀_im : z₀.1.im = 0 ∧ z₀.2.im = 0 := by
    have hu_eq : u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) := Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)
    have hn : ‖u_dep‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    rw [Prod.norm_def] at hn; dsimp [z₀]; rw [hu_eq]
    exact pack.Ψ_real hK0 hKK₀ (depIdx sgn_i) _ _ ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hwarr_im : w_arr.1.im = 0 ∧ w_arr.2.im = 0 := by
    have hsw : w_arr = Prod.swap (depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d (((-T_r : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ))) := by
      dsimp [w_arr]; rw [swap_depUV]; push_cast; rw [neg_neg]
    have hd := depUV_real_im pack hK0 hKK₀ (hbw'.le.trans loc.hrE_le) (sgn := sgn_i) (d := loc.d) (t := -T_r)
    rw [hsw]; exact ⟨hd.2, hd.1⟩
  have ht_next_lt : |t_next| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]
    have hx_n : |x_next - 1 / 2| ≤ 1 / 2 := by
      have h1 := Int.floor_le X_out; have h2 := Int.lt_floor_add_one X_out
      rw [abs_le]; constructor <;> linarith
    nlinarith [ht₀ j, hh14])
  have hloc_next := loc.hloc hK0 hKK' sgn_j hsgn_j ((t_next : ℂ), ((b_k * w' : ℝ) : ℂ))
    (by simpa using ht_next_lt.trans (by norm_num)) (by simpa using hρ_pos)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw')
  have hwait_end := arrUV_wait_eq_depUV loc hK0 hKK₀ hb0 hw'_ne (hbw'.le.trans loc.hrE_le) i hwait_eq
  have hball_wait : ∀ l ≤ r, sigmaCan ((l : ℝ) * (h / 3)) (pack.A_can K) w_arr ∈ ball (0 : ℂ × ℂ) pack.ρ₂ := by
    intro l hl
    have hI_in := (pack.I_inv hK0 hKK₀ ((b_k * w' : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hbw', loc.hrE_le, pack.hRA]))).1
    have hI_im := pack.I_real hK0 hKK₀ (b_k * w') (by linarith [hbw', loc.hrE_le, pack.hRA])
    have hI_c : pack.I_of_E K ((b_k * w' : ℝ) : ℂ) = ((pack.I_of_E K ((b_k * w' : ℝ) : ℂ)).re : ℂ) := Complex.ext rfl hI_im
    have hA_im : (pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).im = 0 := by
      rw [hI_c]; exact pack.A_real hK0 hKK₀ _ ((Complex.abs_re_le_norm _).trans ((mem_closedBall_zero_iff.mp hI_in).trans (by linarith [pack.hRA])))
    set Ar : ℝ := (pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).re
    have hA_c : pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ)) = (Ar : ℂ) := Complex.ext rfl hA_im
    have hA_pos : 0 < Ar := by
      have hbd := pack.A_bd hK0 hKK₀ _ (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hI_in).trans_lt (by linarith [pack.hRA])))
      have hre := (Complex.abs_re_le_norm _).trans hbd; rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
    have h0_in : ‖w_arr‖ < pack.ρ₂ := by
      have hwn := mem_ball_zero_iff.mp hloc_p.2.2.2.1; rw [← hwa_eq] at hwn
      exact hwn.trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    have hr_in : ‖sigmaCan ((r : ℝ) * (h / 3)) (pack.A_can K) w_arr‖ < pack.ρ₂ := by
      rw [hwait_end]
      exact (mem_ball_zero_iff.mp hloc_next.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    have hpr : w_arr.1 * w_arr.2 = pack.I_of_E K ((b_k * w' : ℝ) : ℂ) :=
      arrUV_prod_eq (pack.A_can K) (pack.I_of_E K) hsgn_i2 loc.hd_pos.ne' _
    have hnorm_sc : ∀ τ : ℝ, ‖(sigmaCan τ (pack.A_can K) w_arr).1‖ = Real.exp (τ * Ar) * ‖w_arr.1‖ ∧
        ‖(sigmaCan τ (pack.A_can K) w_arr).2‖ = Real.exp (-(τ * Ar)) * ‖w_arr.2‖ := fun τ => by
      unfold sigmaCan; dsimp only; rw [hpr, hA_c, norm_mul, norm_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.norm_exp, Complex.norm_exp,
        Complex.ofReal_re, Complex.ofReal_re]; exact ⟨rfl, rfl⟩
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine max_lt ?_ ?_
    · rw [(hnorm_sc _).1]
      have hle : Real.exp ((l : ℝ) * (h / 3) * Ar) ≤ Real.exp ((r : ℝ) * (h / 3) * Ar) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)) hA_pos.le)
      calc Real.exp ((l : ℝ) * (h / 3) * Ar) * ‖w_arr.1‖
          ≤ Real.exp ((r : ℝ) * (h / 3) * Ar) * ‖w_arr.1‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ‖(sigmaCan ((r : ℝ) * (h / 3)) (pack.A_can K) w_arr).1‖ := ((hnorm_sc _).1).symm
        _ < pack.ρ₂ := (le_max_left _ _).trans_lt hr_in
    · rw [(hnorm_sc _).2]
      have hle : Real.exp (-((l : ℝ) * (h / 3) * Ar)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc Real.exp (-((l : ℝ) * (h / 3) * Ar)) * ‖w_arr.2‖
          ≤ 1 * ‖w_arr.2‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ‖w_arr.2‖ := one_mul _
        _ < pack.ρ₂ := (le_max_right _ _).trans_lt h0_in
  have hstart : sectionEmb pack ρ₂_s loc K b_k i (x, w) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K z₀).1.re, (slowToRad K z₀).2.re) := by
    unfold sectionEmb sectionEmbRaw sectionEmbHoloUnshifted
    simp only [hbw, ↓reduceIte, hfl_x, Int.cast_zero, sub_zero]
    have hte : (t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2) = (t_red : ℂ) := by dsimp [t_red]; push_cast; ring
    have hwe : (b_k : ℂ) * (w : ℂ) = ((b_k * w : ℝ) : ℂ) := by push_cast; rfl
    change SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2), (b_k : ℂ) * (w : ℂ))))).1.re, _) = _
    rw [hte, hwe]
  have hend : sectionEmb pack ρ₂_s loc K b_k j (x_next, w') =
      SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_j)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn_j loc.d ((t_next : ℂ), ((b_k * w' : ℝ) : ℂ))))).1.re,
        (slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_j)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn_j loc.d ((t_next : ℂ), ((b_k * w' : ℝ) : ℂ))))).2.re) := by
    unfold sectionEmb sectionEmbRaw sectionEmbHoloUnshifted
    have hfl_n : ⌊x_next⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg X_out, Int.fract_lt_one X_out⟩
    simp only [hbw', ↓reduceIte, hfl_n, Int.cast_zero, sub_zero]
    have hte : (t₀_j : ℂ) + (h : ℂ) * ((x_next : ℂ) - 1 / 2) = (t_next : ℂ) := by dsimp [t_next]; push_cast; ring
    have hwe : (b_k : ℂ) * (w' : ℂ) = ((b_k * w' : ℝ) : ℂ) := by push_cast; rfl
    change SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_j)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn_j loc.d ((t₀_j : ℂ) + (h : ℂ) * ((x_next : ℂ) - 1 / 2), (b_k : ℂ) * (w' : ℂ))))).1.re, _) = _
    rw [hte, hwe]
  dsimp only
  change (SmallParameterStandardMap.standardMap k)^[3 * N + r] (sectionEmb pack ρ₂_s loc K b_k i (x, w)) =
    sectionEmb pack ρ₂_s loc K b_k j (x_next, w')
  rw [add_comm, Function.iterate_add_apply, hstart,
    (standardMap_iter3_slowToRad hk0 hKinv hz₀_im.1 hz₀_im.2 N).2.2, hzN_eq,
    psiChart_iter_one_step hk0 hKK₀ hKinv (arrIdx sgn_i) hwarr_im.1 hwarr_im.2 r hball_wait,
    arrIdx_fin3Shift_waitSteps i j hr_pos.le ⟨⌊X_out⌋, rfl⟩, hwait_end, hend]

end SmallParameterStandardMap.ReturnGeom.R02
