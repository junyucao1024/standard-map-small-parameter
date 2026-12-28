module

public import SmallParameterStandardMap.Rigidity.R09.Step2c2_OrbitCocycleAndGreen

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3a1): Matrix Norm, `scheduleDerivMat` Bounds & Regular Direction Transport

Provides:
1. Submultiplicative entrywise `ℓ¹` matrix norm `matNorm2`, uniform bounds for `scheduleDerivMat`
   and `scheduleInvDerivMat`, and `RadianTorus` Lipschitz bound for `scheduleDerivMat`.
2. Invariance of `scheduleRegSet`, `unitU`, `unitS` along `orbitAt` and `scheduleRev`,
   bounded-orbit characterization of `unitS`/`unitU`, and multiplicativity of `norm2` along the
   1D invariant bundles.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10

/-! ### 1. Matrix norm `matNorm2` and `scheduleDerivMat` bounds -/

/-- Entrywise `ℓ¹` norm on `2×2` real matrices (submultiplicative and controls `norm2`). -/
def matNorm2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|

lemma matNorm2_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ matNorm2 M := by
  unfold matNorm2; positivity

lemma matNorm2_add_le (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    matNorm2 (M + N) ≤ matNorm2 M + matNorm2 N := by
  unfold matNorm2
  simp only [Matrix.add_apply]
  linarith [abs_add_le (M 0 0) (N 0 0), abs_add_le (M 0 1) (N 0 1),
    abs_add_le (M 1 0) (N 1 0), abs_add_le (M 1 1) (N 1 1)]

lemma matNorm2_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : matNorm2 (-M) = matNorm2 M := by
  unfold matNorm2; simp [abs_neg]

lemma matNorm2_sub_le (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    matNorm2 (M - N) ≤ matNorm2 M + matNorm2 N := by
  rw [sub_eq_add_neg]; exact (matNorm2_add_le M (-N)).trans_eq (by rw [matNorm2_neg])

lemma matNorm2_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matNorm2 (c • M) = |c| * matNorm2 M := by
  unfold matNorm2; simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]; ring

lemma matNorm2_one : matNorm2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  unfold matNorm2; norm_num

lemma matNorm2_J_rev : matNorm2 J_rev = 2 := by
  unfold matNorm2 J_rev; norm_num

lemma matNorm2_mul_le (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    matNorm2 (M * N) ≤ matNorm2 M * matNorm2 N := by
  unfold matNorm2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : |M 0 0 * N 0 0 + M 0 1 * N 1 0| ≤ |M 0 0| * |N 0 0| + |M 0 1| * |N 1 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have h01 : |M 0 0 * N 0 1 + M 0 1 * N 1 1| ≤ |M 0 0| * |N 0 1| + |M 0 1| * |N 1 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have h10 : |M 1 0 * N 0 0 + M 1 1 * N 1 0| ≤ |M 1 0| * |N 0 0| + |M 1 1| * |N 1 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have h11 : |M 1 0 * N 0 1 + M 1 1 * N 1 1| ≤ |M 1 0| * |N 0 1| + |M 1 1| * |N 1 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  nlinarith [abs_nonneg (M 0 0), abs_nonneg (M 0 1), abs_nonneg (M 1 0), abs_nonneg (M 1 1),
    abs_nonneg (N 0 0), abs_nonneg (N 0 1), abs_nonneg (N 1 0), abs_nonneg (N 1 1)]

lemma norm2_matApp_le (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    norm2 (matApp M v) ≤ matNorm2 M * norm2 v := by
  have hv1 : |v.1| ≤ norm2 v := by
    rw [← Real.sqrt_sq_eq_abs]; unfold norm2 normSq2
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.2])
  have hv2 : |v.2| ≤ norm2 v := by
    rw [← Real.sqrt_sq_eq_abs]; unfold norm2 normSq2
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.1])
  have hle_sum : ∀ a b : ℝ, Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := fun a b => by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |a| + |b|)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b])
  have h1 : |M 0 0 * v.1 + M 0 1 * v.2| ≤ (|M 0 0| + |M 0 1|) * norm2 v := by
    calc |M 0 0 * v.1 + M 0 1 * v.2|
        ≤ |M 0 0| * |v.1| + |M 0 1| * |v.2| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |M 0 0| * norm2 v + |M 0 1| * norm2 v :=
          add_le_add (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _))
      _ = (|M 0 0| + |M 0 1|) * norm2 v := by ring
  have h2 : |M 1 0 * v.1 + M 1 1 * v.2| ≤ (|M 1 0| + |M 1 1|) * norm2 v := by
    calc |M 1 0 * v.1 + M 1 1 * v.2|
        ≤ |M 1 0| * |v.1| + |M 1 1| * |v.2| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |M 1 0| * norm2 v + |M 1 1| * norm2 v :=
          add_le_add (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _))
      _ = (|M 1 0| + |M 1 1|) * norm2 v := by ring
  have hres : norm2 (matApp M v) ≤ (|M 0 0| + |M 0 1|) * norm2 v + (|M 1 0| + |M 1 1|) * norm2 v := by
    unfold norm2 normSq2 matApp; dsimp only
    exact (hle_sum _ _).trans (add_le_add h1 h2)
  exact hres.trans_eq (by unfold matNorm2; ring)

lemma matNorm2_le_of_norm2_le {M : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ}
    (hC : ∀ v : ℝ × ℝ, norm2 (matApp M v) ≤ C * norm2 v) :
    matNorm2 M ≤ 4 * C := by
  have he1 : norm2 (1, (0 : ℝ)) = 1 := by unfold norm2 normSq2; norm_num
  have he2 : norm2 ((0 : ℝ), 1) = 1 := by unfold norm2 normSq2; norm_num
  have h1 := hC (1, 0); rw [he1, mul_one] at h1
  have h2 := hC (0, 1); rw [he2, mul_one] at h2
  have ha : ∀ a b : ℝ, |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) := fun a b => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  have hb : ∀ a b : ℝ, |b| ≤ Real.sqrt (a ^ 2 + b ^ 2) := fun a b => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have h00 : |M 0 0| ≤ C := (ha (M 0 0) (M 1 0)).trans (by simpa [matApp, norm2, normSq2] using h1)
  have h10 : |M 1 0| ≤ C := (hb (M 0 0) (M 1 0)).trans (by simpa [matApp, norm2, normSq2] using h1)
  have h01 : |M 0 1| ≤ C := (ha (M 0 1) (M 1 1)).trans (by simpa [matApp, norm2, normSq2] using h2)
  have h11 : |M 1 1| ≤ C := (hb (M 0 1) (M 1 1)).trans (by simpa [matApp, norm2, normSq2] using h2)
  unfold matNorm2; linarith only [h00, h01, h10, h11]

/-- Uniform bound on `|d.entry k|`. -/
def scheduleMaxK (d : SineSchedule) : ℝ :=
  match d with
  | .constant => 1
  | .alternating γ => max 1 |γ|

lemma one_le_scheduleMaxK (d : SineSchedule) : 1 ≤ scheduleMaxK d := by
  cases d with
  | constant => exact le_rfl
  | alternating γ => exact le_max_left 1 |γ|

lemma abs_entry_le_scheduleMaxK (d : SineSchedule) (k : ℕ) : |d.entry k| ≤ scheduleMaxK d := by
  cases d with
  | constant => simp [SineSchedule.entry, scheduleMaxK]
  | alternating γ =>
    simp only [SineSchedule.entry, scheduleMaxK]
    split_ifs
    · rw [abs_one]; exact le_max_left 1 |γ|
    · exact le_max_right 1 |γ|

lemma abs_cosRad_sub_le_dist (q₁ q₂ : RadianCircle) :
    |cosRad q₁ - cosRad q₂| ≤ dist q₁ q₂ := by
  induction q₁ using QuotientAddGroup.induction_on with
  | H x₁ =>
    induction q₂ using QuotientAddGroup.induction_on with
    | H x₂ =>
      change |cosRad (x₁ : RadianCircle) - cosRad (x₂ : RadianCircle)| ≤
        dist (x₁ : RadianCircle) (x₂ : RadianCircle)
      rw [R10.cosRad_coe, R10.cosRad_coe, dist_eq_norm, ← QuotientAddGroup.mk_sub,
        QuotientAddGroup.norm_mk]
      refine (Metric.le_infDist ⟨0, (AddSubgroup.zmultiples (2 * Real.pi)).zero_mem⟩).mpr ?_
      rintro s ⟨k, rfl⟩
      dsimp only
      rw [Real.dist_eq, zsmul_eq_mul]
      have hcos : Real.cos (x₂ + (k : ℝ) * (2 * Real.pi)) = Real.cos x₂ := by
        simpa [mul_comm] using Real.cos_add_int_mul_two_pi x₂ k
      rw [← hcos]
      calc |Real.cos x₁ - Real.cos (x₂ + (k : ℝ) * (2 * Real.pi))|
          ≤ |x₁ - (x₂ + (k : ℝ) * (2 * Real.pi))| := Real.abs_cos_sub_cos_le _ _
        _ = |x₁ - x₂ - (k : ℝ) * (2 * Real.pi)| := by ring_nf

lemma matNorm2_scheduleDerivMat_le (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    matNorm2 (scheduleDerivMat A d z) ≤ 4 + |A| * scheduleMaxK d := by
  have hcos : |cosRad z.2.1| ≤ 1 := by
    rcases QuotientAddGroup.mk_surjective z.2.1 with ⟨x, hx⟩
    rw [← hx, R10.cosRad_coe]; exact Real.abs_cos_le_one x
  have h00 : |2 + A * d.entry z.1.val * cosRad z.2.1| ≤ 2 + |A| * scheduleMaxK d := by
    calc |2 + A * d.entry z.1.val * cosRad z.2.1|
        ≤ |(2 : ℝ)| + |A * d.entry z.1.val * cosRad z.2.1| := abs_add_le _ _
      _ = 2 + |A| * |d.entry z.1.val| * |cosRad z.2.1| := by rw [abs_of_pos two_pos, abs_mul, abs_mul]
      _ ≤ 2 + |A| * scheduleMaxK d * 1 := by
          have h1 : |A| * |d.entry z.1.val| ≤ |A| * scheduleMaxK d :=
            mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d z.1.val) (abs_nonneg _)
          have h2 : |A| * |d.entry z.1.val| * |cosRad z.2.1| ≤ |A| * scheduleMaxK d * 1 :=
            mul_le_mul h1 hcos (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)
          linarith only [h2]
      _ = 2 + |A| * scheduleMaxK d := by ring
  unfold matNorm2 scheduleDerivMat
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_neg, abs_one, abs_zero]
  linarith only [h00]

lemma matNorm2_scheduleInvDerivMat_le (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    matNorm2 (scheduleInvDerivMat A d z) ≤ 4 * (4 + |A| * scheduleMaxK d) := by
  have h := scheduleDerivMat_scheduleRev A d z
  have heq : scheduleInvDerivMat A d z = J_rev * scheduleDerivMat A d (scheduleRev d z) * J_rev := by
    rw [h]; simp only [Matrix.mul_assoc, J_rev_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc, J_rev_mul_self, Matrix.one_mul]
  rw [heq]
  calc matNorm2 (J_rev * scheduleDerivMat A d (scheduleRev d z) * J_rev)
      ≤ matNorm2 (J_rev * scheduleDerivMat A d (scheduleRev d z)) * matNorm2 J_rev := matNorm2_mul_le _ _
    _ ≤ (matNorm2 J_rev * matNorm2 (scheduleDerivMat A d (scheduleRev d z))) * matNorm2 J_rev :=
        mul_le_mul_of_nonneg_right (matNorm2_mul_le _ _) (matNorm2_nonneg _)
    _ = 4 * matNorm2 (scheduleDerivMat A d (scheduleRev d z)) := by rw [matNorm2_J_rev]; ring
    _ ≤ 4 * (4 + |A| * scheduleMaxK d) :=
        mul_le_mul_of_nonneg_left (matNorm2_scheduleDerivMat_le A d _) (by norm_num)

lemma matNorm2_scheduleDerivMat_sub_le (A : ℝ) (d : SineSchedule)
    {z₁ z₂ : Fin d.period × RadianTorus} (hsh : z₁.1 = z₂.1) :
    matNorm2 (scheduleDerivMat A d z₁ - scheduleDerivMat A d z₂) ≤
      |A| * scheduleMaxK d * dist z₁.2 z₂.2 := by
  have hdiff : matNorm2 (scheduleDerivMat A d z₁ - scheduleDerivMat A d z₂) =
      |A * d.entry z₁.1.val * (cosRad z₁.2.1 - cosRad z₂.2.1)| := by
    unfold matNorm2 scheduleDerivMat
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, hsh, sub_self, abs_zero, add_zero]
    congr 1; ring
  rw [hdiff, abs_mul, abs_mul]
  have hq : dist z₁.2.1 z₂.2.1 ≤ dist z₁.2 z₂.2 := le_max_left _ _
  calc |A| * |d.entry z₁.1.val| * |cosRad z₁.2.1 - cosRad z₂.2.1|
      ≤ |A| * scheduleMaxK d * dist z₁.2.1 z₂.2.1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg _))
          (abs_cosRad_sub_le_dist _ _) (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)
    _ ≤ |A| * scheduleMaxK d * dist z₁.2 z₂.2 :=
        mul_le_mul_of_nonneg_left hq (by have := one_le_scheduleMaxK d; positivity)

/-! ### 2. Regularity & direction invariance along `orbitAt` and `scheduleRev` -/

lemma orbitAt_scheduleRev (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (j : ℤ) :
    orbitAt A d (scheduleRev d w) j = scheduleRev d (orbitAt A d w (-j)) := by
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    rw [orbitAt_nat, orbitAt_neg_nat, scheduleMap_iterate_scheduleRev]
  · have hneg : 0 ≤ -j := by omega
    lift -j to ℕ using hneg with k hk
    have hj_eq : j = -(k : ℤ) := by omega
    rw [hj_eq, orbitAt_neg_nat, orbitAt_nat, scheduleInvMap_iterate_scheduleRev]

lemma cocycleStep_scheduleRev (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) (l j : ℤ) :
    cocycleStep A d (scheduleRev d w) l j = J_rev * cocycleStep A d w (-l) (-j) * J_rev := by
  unfold cocycleStep
  rw [orbitAt_scheduleRev]
  by_cases hlj : l ≤ j
  · by_cases heq : l = j
    · subst heq
      simp only [le_refl, ↓reduceIte, sub_self, Int.toNat_zero, cocycleProdGen, Matrix.mul_one, J_rev_mul_self]
    · have hlt : ¬ -l ≤ -j := by omega
      simp only [hlj, hlt, ↓reduceIte]
      have hsub : (-l - -j).toNat = (j - l).toNat := by omega
      rw [hsub, cocycleProdGen_scheduleRev_fwd]
  · have hge : -l ≤ -j := by omega
    simp only [hlj, hge, ↓reduceIte]
    have hsub : (-j - -l).toNat = (l - j).toNat := by omega
    rw [hsub, cocycleProdGen_scheduleRev_inv]

/-- Forward/backward regularity is strictly invariant along `orbitAt`. -/
lemma isScheduleRegular_orbitAt {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d w E Y χ) (s : ℤ) :
    IsScheduleRegular A d (orbitAt A d w s)
      (matApp (cocycleStep A d w 0 s) E) (matApp (cocycleStep A d w 0 s) Y) χ := by
  have hstep_fwd : ∀ (z : Fin d.period × RadianTorus) (u v : ℝ × ℝ),
      IsScheduleRegular A d z u v χ →
      IsScheduleRegular A d (scheduleMap A d z)
        (matApp (scheduleDerivMat A d z) u) (matApp (scheduleDerivMat A d z) v) χ := by
    intro z u v hr
    have hdet : det2 (matApp (scheduleDerivMat A d z) u) (matApp (scheduleDerivMat A d z) v) ≠ 0 := by
      rw [det2_matApp_eq, show (scheduleDerivMat A d z).det = 1 by
        unfold scheduleDerivMat; simp [Matrix.det_fin_two], one_mul]
      exact hr.2.1
    have hlim_shift : ∀ {f : ℕ → ℝ} {L : ℝ},
        Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 L) →
        Tendsto (fun n : ℕ => f (n + 1) / (n : ℝ)) atTop (𝓝 L) := fun {f L} hlim => by
      have h1 : Tendsto (fun n : ℕ => f (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      have hrat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
            fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn0]
        simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).congr' hrew.symm
      have hmul : Tendsto (fun n : ℕ => (f (n + 1) / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
          atTop (𝓝 (L * 1)) := h1.mul hrat
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
      have h1ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [h1ne]
    have hlim_unshift : ∀ {f : ℕ → ℝ} {L : ℝ},
        Tendsto (fun n : ℕ => f (n + 1) / (n : ℝ)) atTop (𝓝 L) →
        Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 L) := fun {f L} hlim => by
      have h1 : Tendsto (fun n : ℕ => f ((n - 1) + 1) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
        hlim.comp (tendsto_sub_atTop_nat 1)
      have hrat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
            fun n : ℕ => 1 - (1 : ℝ) / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0]
        simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).congr' hrew.symm
      have hmul := h1.mul hrat
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have h1ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      field_simp [h1ne]
    have hfwd_eq : ∀ (x : ℝ × ℝ) (n : ℕ),
        matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleMap A d z) n)
          (matApp (scheduleDerivMat A d z) x) =
        matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (n + 1)) x := fun x n => by
      rw [← matApp_mul_eq']; congr 1
      have h1 := cocycleStep_comp A d z 0 1 (n + 1)
      have h2 : cocycleStep A d z 1 (n + 1) =
          cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleMap A d z) n := by
        have hle : (1 : ℤ) ≤ (n + 1 : ℤ) := by omega
        simp only [cocycleStep, hle, ↓reduceIte, show ((n + 1 : ℤ) - 1).toNat = n by omega,
          show orbitAt A d z 1 = scheduleMap A d z by rw [show (1 : ℤ) = 0 + 1 by rfl, orbitAt_add_one, orbitAt_zero]]
      have h3 : cocycleStep A d z 0 1 = scheduleDerivMat A d z := by
        simpa [orbitAt_zero] using cocycleStep_succ A d z 0
      have h4 : cocycleStep A d z 0 (n + 1) =
          cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (n + 1) := by
        have hle : (0 : ℤ) ≤ (n + 1 : ℤ) := by omega
        simp only [cocycleStep, hle, ↓reduceIte, sub_zero, show ((n + 1 : ℤ)).toNat = n + 1 by omega, orbitAt_zero]
      rw [← h2, ← h3, h1, h4]
    have hbwd_eq : ∀ (x : ℝ × ℝ) (n : ℕ),
        matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleMap A d z) (n + 1))
          (matApp (scheduleDerivMat A d z) x) =
        matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) x := fun x n => by
      rw [← matApp_mul_eq']; congr 1
      have h1 := cocycleStep_comp A d z 0 1 (-(n : ℤ))
      have h2 : cocycleStep A d z 1 (-(n : ℤ)) =
          cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleMap A d z) (n + 1) := by
        have hlt : ¬ (1 : ℤ) ≤ -(n : ℤ) := by omega
        simp only [cocycleStep, hlt, ↓reduceIte, show (1 - -(n : ℤ)).toNat = n + 1 by omega,
          show orbitAt A d z 1 = scheduleMap A d z by rw [show (1 : ℤ) = 0 + 1 by rfl, orbitAt_add_one, orbitAt_zero]]
      have h3 : cocycleStep A d z 0 1 = scheduleDerivMat A d z := by
        simpa [orbitAt_zero] using cocycleStep_succ A d z 0
      have h4 : cocycleStep A d z 0 (-(n : ℤ)) =
          cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n := by
        cases n with
        | zero => simp [cocycleStep, cocycleProdGen]
        | succ m =>
          have hlt : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
          simp only [cocycleStep, hlt, ↓reduceIte, sub_neg_eq_add, zero_add, Int.toNat_natCast, orbitAt_zero]
      rw [← h2, ← h3, h1, h4]
    refine ⟨hr.1, hdet, ?_, ?_, ?_, ?_⟩
    · simp_rw [hfwd_eq]; exact hlim_shift hr.2.2.1
    · simp_rw [hfwd_eq]; exact hlim_shift hr.2.2.2.1
    · exact hlim_unshift (by simp_rw [hbwd_eq]; exact hr.2.2.2.2.1)
    · exact hlim_unshift (by simp_rw [hbwd_eq]; exact hr.2.2.2.2.2)
  have hstep_bwd : ∀ (z : Fin d.period × RadianTorus) (u v : ℝ × ℝ),
      IsScheduleRegular A d z u v χ →
      IsScheduleRegular A d (scheduleInvMap A d z)
        (matApp (scheduleInvDerivMat A d z) u) (matApp (scheduleInvDerivMat A d z) v) χ := by
    intro z u v hr
    have h1 := isScheduleRegular_scheduleRev hr
    have h2 := hstep_fwd (scheduleRev d z) (revLift v) (revLift u) h1
    have h3 := isScheduleRegular_scheduleRev h2
    have horb : scheduleRev d (scheduleMap A d (scheduleRev d z)) = scheduleInvMap A d z := by
      have := scheduleMap_iterate_scheduleRev A d 1 z
      simp only [Function.iterate_one] at this
      rw [this, R08.scheduleRev_involutive]
    have hvec : ∀ x : ℝ × ℝ,
        revLift (matApp (scheduleDerivMat A d (scheduleRev d z)) (revLift x)) =
          matApp (scheduleInvDerivMat A d z) x := fun x => by
      rw [← matApp_J_rev, ← matApp_J_rev, scheduleDerivMat_scheduleRev,
        ← matApp_mul_eq', ← matApp_mul_eq']
      congr 1
      simp only [Matrix.mul_assoc, J_rev_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc, J_rev_mul_self, Matrix.one_mul]
    rw [horb, hvec u, hvec v] at h3
    exact h3
  induction s using Int.induction_on with
  | zero => simpa [orbitAt_zero, cocycleStep_self, matApp_one] using hreg
  | succ m ih =>
    rw [orbitAt_add_one, cocycleStep_add_one_right, matApp_mul_eq', matApp_mul_eq']
    exact hstep_fwd _ _ _ ih
  | pred m ih =>
    rw [orbitAt_sub_one, cocycleStep_sub_one_right, matApp_mul_eq', matApp_mul_eq']
    exact hstep_bwd _ _ _ ih

lemma scheduleRegSet_orbitAt {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) (s : ℤ) :
    orbitAt A d w s ∈ scheduleRegSet A d := by
  obtain ⟨E, Y, χ, hreg⟩ := hw
  exact ⟨_, _, χ, isScheduleRegular_orbitAt hreg s⟩

/-- Helper: negative Lyapunov limit implies a nonnegative sequence is uniformly bounded. -/
lemma bounded_of_neg_lyap {a : ℕ → ℝ} {L : ℝ} (ha : ∀ k, 0 ≤ a k) (hL : L < 0)
    (hlim : Tendsto (fun k : ℕ => Real.log (a k) / (k : ℝ)) atTop (𝓝 L)) :
    ∃ C : ℝ, ∀ k : ℕ, a k ≤ C := by
  have hev := (hlim.eventually (gt_mem_nhds hL)).and (eventually_ge_atTop (1 : ℕ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨1 + ∑ j ∈ Finset.range N₀, a j, fun k => ?_⟩
  by_cases hk : k < N₀
  · linarith [Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_range.mpr hk)]
  · obtain ⟨hlt, hk1⟩ := hN₀ k (not_lt.mp hk)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, a j := Finset.sum_nonneg fun j _ => ha j
    by_cases h0 : a k = 0
    · rw [h0]; linarith
    · have hpos : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm h0)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : Real.log (a k) < 0 := by have := (div_lt_iff₀ hk_pos).mp hlt; linarith only [this]
      have hle1 : a k ≤ 1 := by rw [← Real.exp_log hpos]; exact Real.exp_le_one_iff.mpr hlog.le
      linarith

/-- Any vector whose forward orbit is bounded must be collinear with `unitS`. -/
lemma collinear_unitS_of_fwd_bounded {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) {v : ℝ × ℝ} {C : ℝ}
    (hbd : ∀ k : ℕ, norm2 (matApp (cocycleStep A d w 0 k) v) ≤ C) :
    det2 v (unitS A d w) = 0 := by
  obtain ⟨_, _, hdet_ne, χ, hreg⟩ := unitU_unitS_spec hw
  by_contra hne
  set α := uCoord (unitU A d w) (unitS A d w) v
  set β := sCoord (unitU A d w) (unitS A d w) v
  have hα_ne : α ≠ 0 := div_ne_zero hne hdet_ne
  have hdecomp : v = α • unitU A d w + β • unitS A d w := frame_decomp hdet_ne v
  have hχ : 0 < χ := hreg.1
  have hU_ev := hreg.2.2.1.eventually (lt_mem_nhds (show χ / 2 < χ by linarith only [hχ]))
  have hS_ev := hreg.2.2.2.1.eventually (gt_mem_nhds (show -χ < -(χ / 2) by linarith only [hχ]))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hU_ev.and hS_ev).and (eventually_ge_atTop (1 : ℕ)))
  have hgrow : ∀ k ≥ N₀, |α| * Real.exp (χ / 2 * (k : ℝ)) - |β| * Real.exp (-(χ / 2) * (k : ℝ)) ≤ C := by
    intro k hk
    obtain ⟨⟨hUk, hSk⟩, hk1⟩ := hN₀ k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hUk' : χ / 2 * (k : ℝ) < Real.log (norm2 (matApp (cocycleStep A d w 0 k) (unitU A d w))) := by
      simpa [cocycleStep, orbitAt_zero] using (lt_div_iff₀ hk_pos).mp hUk
    have hSk' : Real.log (norm2 (matApp (cocycleStep A d w 0 k) (unitS A d w))) < -(χ / 2) * (k : ℝ) := by
      simpa [cocycleStep, orbitAt_zero] using (div_lt_iff₀ hk_pos).mp hSk
    have hUn_pos : 0 < norm2 (matApp (cocycleStep A d w 0 k) (unitU A d w)) := by
      by_contra hle; push Not at hle
      have h0 : norm2 (matApp (cocycleStep A d w 0 k) (unitU A d w)) = 0 :=
        le_antisymm hle (norm2_nonneg' _)
      rw [h0, Real.log_zero] at hUk'; linarith [mul_pos (half_pos hχ) hk_pos]
    have hU_lb : Real.exp (χ / 2 * (k : ℝ)) ≤ norm2 (matApp (cocycleStep A d w 0 k) (unitU A d w)) := by
      rw [← Real.exp_log hUn_pos]; exact Real.exp_le_exp.mpr hUk'.le
    have hS_ub : norm2 (matApp (cocycleStep A d w 0 k) (unitS A d w)) ≤ Real.exp (-(χ / 2) * (k : ℝ)) := by
      by_cases h0 : norm2 (matApp (cocycleStep A d w 0 k) (unitS A d w)) = 0
      · rw [h0]; exact Real.exp_nonneg _
      · rw [← Real.exp_log (lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm h0))]
        exact Real.exp_le_exp.mpr hSk'.le
    have htri : |α| * norm2 (matApp (cocycleStep A d w 0 k) (unitU A d w)) ≤
        norm2 (matApp (cocycleStep A d w 0 k) v) +
        |β| * norm2 (matApp (cocycleStep A d w 0 k) (unitS A d w)) := by
      have hsp : α • matApp (cocycleStep A d w 0 k) (unitU A d w) =
          matApp (cocycleStep A d w 0 k) v + (-β) • matApp (cocycleStep A d w 0 k) (unitS A d w) := by
        rw [hdecomp, matApp_add, matApp_smul, matApp_smul, neg_smul]; abel
      rw [← norm2_smul', hsp]
      exact (norm2_add_le' _ _).trans_eq (by rw [norm2_smul', abs_neg])
    linarith only [mul_le_mul_of_nonneg_left hU_lb (abs_nonneg α),
      mul_le_mul_of_nonneg_left hS_ub (abs_nonneg β), htri, hbd k]
  have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
  obtain ⟨K, hK⟩ := exists_nat_gt ((max 0 C + |β| + 1) / (|α| * (χ / 2)))
  set k := max N₀ K
  have h1 := hgrow k (le_max_left _ _)
  have hexp_ge : χ / 2 * (k : ℝ) + 1 ≤ Real.exp (χ / 2 * (k : ℝ)) := Real.add_one_le_exp _
  have hexp_le1 : Real.exp (-(χ / 2) * (k : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hχ, Nat.cast_nonneg (α := ℝ) k])
  have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N₀ K
  have hgt : max 0 C + |β| + 1 < |α| * (χ / 2 * (k : ℝ)) := by
    have h := (div_lt_iff₀ (mul_pos hα_pos (half_pos hχ))).mp hK
    have h2 : (K : ℝ) * (|α| * (χ / 2)) ≤ (k : ℝ) * (|α| * (χ / 2)) :=
      mul_le_mul_of_nonneg_right hk_ge (mul_pos hα_pos (half_pos hχ)).le
    linarith only [h, h2]
  nlinarith only [h1, hexp_ge, hexp_le1, hgt, le_max_right 0 C, hα_pos, abs_nonneg β]

lemma det2_eq_zero_of_collinear_nz {u v s : ℝ × ℝ} (hs : s ≠ 0)
    (h1 : det2 u s = 0) (h2 : det2 v s = 0) : det2 u v = 0 := by
  by_cases hs1 : s.1 ≠ 0
  · have heq : s.1 * det2 u v = v.1 * det2 u s - u.1 * det2 v s := by unfold det2; ring
    rw [h1, h2, mul_zero, mul_zero, sub_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hs1
  · push Not at hs1
    have hs2 : s.2 ≠ 0 := fun h0 => hs (Prod.ext hs1 h0)
    have heq : s.2 * det2 u v = v.2 * det2 u s - u.2 * det2 v s := by unfold det2; ring
    rw [h1, h2, mul_zero, mul_zero, sub_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hs2

lemma unitS_scheduleRev_collinear {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) :
    det2 (revLift (unitU A d w)) (unitS A d (scheduleRev d w)) = 0 := by
  have hw_rev : scheduleRev d w ∈ scheduleRegSet A d :=
    (mem_scheduleRegSet_scheduleRev_iff A d w).mpr hw
  obtain ⟨_, _, _, χ, hreg⟩ := unitU_unitS_spec hw
  have hrev_reg := isScheduleRegular_scheduleRev hreg
  obtain ⟨C, hC⟩ := bounded_of_neg_lyap
    (fun k => norm2_nonneg' (matApp (cocycleStep A d (scheduleRev d w) 0 k) (revLift (unitU A d w))))
    (show -χ < 0 by linarith [hrev_reg.1])
    (by simpa [cocycleStep, orbitAt_zero] using hrev_reg.2.2.2.1)
  exact collinear_unitS_of_fwd_bounded hw_rev hC

lemma collinear_unitU_of_bwd_bounded {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) {v : ℝ × ℝ} {C : ℝ}
    (hbd : ∀ k : ℕ, norm2 (matApp (cocycleStep A d w 0 (-(k : ℤ))) v) ≤ C) :
    det2 v (unitU A d w) = 0 := by
  have hw_rev : scheduleRev d w ∈ scheduleRegSet A d :=
    (mem_scheduleRegSet_scheduleRev_iff A d w).mpr hw
  have hbd_rev : ∀ k : ℕ, norm2 (matApp (cocycleStep A d (scheduleRev d w) 0 k) (revLift v)) ≤ C := fun k => by
    rw [cocycleStep_scheduleRev, neg_zero, matApp_mul_eq', matApp_mul_eq', matApp_J_rev, matApp_J_rev,
      show revLift (revLift v) = v by ext <;> simp [revLift], norm2_revLift]
    exact hbd k
  have hcol_rev := collinear_unitS_of_fwd_bounded hw_rev hbd_rev
  have hcol_u := unitS_scheduleRev_collinear hw
  have hS_ne : unitS A d (scheduleRev d w) ≠ 0 := fun h0 => by
    have := (unitU_unitS_spec hw_rev).2.1; rw [h0] at this; simp [norm2, normSq2] at this
  have hdet0 := det2_eq_zero_of_collinear_nz hS_ne hcol_rev hcol_u
  rw [det2_revLift] at hdet0; linarith only [hdet0]

lemma unitU_scheduleRev_collinear {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) :
    det2 (revLift (unitS A d w)) (unitU A d (scheduleRev d w)) = 0 := by
  have hw_rev : scheduleRev d w ∈ scheduleRegSet A d :=
    (mem_scheduleRegSet_scheduleRev_iff A d w).mpr hw
  have h := unitS_scheduleRev_collinear hw_rev
  rw [R08.scheduleRev_involutive] at h
  have h2 := congrArg Neg.neg h
  rw [neg_zero, ← det2_revLift, show revLift (revLift (unitU A d (scheduleRev d w))) =
    unitU A d (scheduleRev d w) by ext <;> simp [revLift]] at h2
  have hsw : det2 (revLift (unitS A d w)) (unitU A d (scheduleRev d w)) =
      -det2 (unitU A d (scheduleRev d w)) (revLift (unitS A d w)) := by unfold det2; ring
  rw [hsw, h2, neg_zero]

lemma cocycleStep_unitS_collinear {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) (l j : ℤ) :
    det2 (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l)))
      (unitS A d (orbitAt A d w j)) = 0 := by
  have hwl := scheduleRegSet_orbitAt hw l
  have hwj := scheduleRegSet_orbitAt hw j
  obtain ⟨_, _, _, χ, hreg_l⟩ := unitU_unitS_spec hwl
  have hreg_j := isScheduleRegular_orbitAt hreg_l (j - l)
  rw [← orbitAt_add, add_sub_cancel, cocycleStep_shift, add_zero, add_sub_cancel] at hreg_j
  obtain ⟨C, hC⟩ := bounded_of_neg_lyap
    (fun k => norm2_nonneg' (matApp (cocycleStep A d (orbitAt A d w j) 0 k)
      (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l)))))
    (show -χ < 0 by linarith [hreg_j.1])
    (by simpa [cocycleStep, orbitAt_zero] using hreg_j.2.2.2.1)
  exact collinear_unitS_of_fwd_bounded hwj hC

lemma cocycleStep_unitU_collinear {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) (l j : ℤ) :
    det2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l)))
      (unitU A d (orbitAt A d w j)) = 0 := by
  have hwl := scheduleRegSet_orbitAt hw l
  have hwj := scheduleRegSet_orbitAt hw j
  obtain ⟨_, _, _, χ, hreg_l⟩ := unitU_unitS_spec hwl
  have hreg_j := isScheduleRegular_orbitAt hreg_l (j - l)
  rw [← orbitAt_add, add_sub_cancel, cocycleStep_shift, add_zero, add_sub_cancel] at hreg_j
  have hlim_bwd : Tendsto (fun k : ℕ => Real.log (norm2 (matApp (cocycleStep A d (orbitAt A d w j) 0 (-(k : ℤ)))
      (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))))) / (k : ℝ)) atTop (𝓝 (-χ)) := by
    refine hreg_j.2.2.2.2.1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : k ≠ 0 := by omega
    simp [cocycleStep, hk0, orbitAt_zero]
  obtain ⟨C, hC⟩ := bounded_of_neg_lyap
    (fun k => norm2_nonneg' (matApp (cocycleStep A d (orbitAt A d w j) 0 (-(k : ℤ)))
      (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l)))))
    (show -χ < 0 by linarith [hreg_j.1]) hlim_bwd
  exact collinear_unitU_of_bwd_bounded hwj hC

lemma exists_smul_of_det2_zero {v u : ℝ × ℝ} (hu : u ≠ 0) (hdet : det2 v u = 0) :
    ∃ c : ℝ, v = c • u := by
  by_cases hu1 : u.1 ≠ 0
  · refine ⟨v.1 / u.1, Prod.ext (by simp [div_mul_cancel₀ _ hu1]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    have hd : v.1 * u.2 = v.2 * u.1 := by unfold det2 at hdet; linarith only [hdet]
    field_simp [hu1]; linarith only [hd]
  · push Not at hu1
    have hu2 : u.2 ≠ 0 := fun h0 => hu (Prod.ext hu1 h0)
    refine ⟨v.2 / u.2, Prod.ext ?_ (by simp [div_mul_cancel₀ _ hu2])⟩
    simp only [Prod.smul_fst, smul_eq_mul, hu1, mul_zero]
    have hd : v.1 * u.2 = 0 := by unfold det2 at hdet; rw [hu1, mul_zero, sub_zero] at hdet; exact hdet
    exact (mul_eq_zero.mp hd).resolve_right hu2

lemma cocycleStep_unitS_norm_mul {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) (l k j : ℤ) :
    norm2 (matApp (cocycleStep A d w l j) (unitS A d (orbitAt A d w l))) =
      norm2 (matApp (cocycleStep A d w l k) (unitS A d (orbitAt A d w l))) *
      norm2 (matApp (cocycleStep A d w k j) (unitS A d (orbitAt A d w k))) := by
  have hwk := scheduleRegSet_orbitAt hw k
  have hk1 := (unitU_unitS_spec hwk).2.1
  have hu_ne : unitS A d (orbitAt A d w k) ≠ 0 := fun h0 => by rw [h0] at hk1; simp [norm2, normSq2] at hk1
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hu_ne (cocycleStep_unitS_collinear hw l k)
  rw [← cocycleStep_comp A d w l k j, matApp_mul_eq', hc, matApp_smul, norm2_smul', norm2_smul', hk1, mul_one]

lemma cocycleStep_unitU_norm_mul {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) (l k j : ℤ) :
    norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) =
      norm2 (matApp (cocycleStep A d w l k) (unitU A d (orbitAt A d w l))) *
      norm2 (matApp (cocycleStep A d w k j) (unitU A d (orbitAt A d w k))) := by
  have hwk := scheduleRegSet_orbitAt hw k
  have hk1 := (unitU_unitS_spec hwk).1
  have hu_ne : unitU A d (orbitAt A d w k) ≠ 0 := fun h0 => by rw [h0] at hk1; simp [norm2, normSq2] at hk1
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hu_ne (cocycleStep_unitU_collinear hw l k)
  rw [← cocycleStep_comp A d w l k j, matApp_mul_eq', hc, matApp_smul, norm2_smul', norm2_smul', hk1, mul_one]

lemma projMatS_cocycleStep_comm {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) (l j : ℤ) :
    cocycleStep A d w l j * projMatS A d (orbitAt A d w l) =
      projMatS A d (orbitAt A d w j) * cocycleStep A d w l j := by
  have hwl := scheduleRegSet_orbitAt hw l
  have hwj := scheduleRegSet_orbitAt hw j
  have hdet1 := cocycleStep_det_one A d w l j
  have hu1 := (unitU_unitS_spec hwj).1
  have hs1 := (unitU_unitS_spec hwj).2.1
  have hu_ne : unitU A d (orbitAt A d w j) ≠ 0 := fun h0 => by rw [h0] at hu1; simp [norm2, normSq2] at hu1
  have hs_ne : unitS A d (orbitAt A d w j) ≠ 0 := fun h0 => by rw [h0] at hs1; simp [norm2, normSq2] at hs1
  obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne (cocycleStep_unitU_collinear hw l j)
  obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne (cocycleStep_unitS_collinear hw l j)
  have hdet_l := (unitU_unitS_spec hwl).2.2.1
  have hcu_ne : cu ≠ 0 := fun h0 => by
    have := det2_matApp_eq (cocycleStep A d w l j) (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l))
    rw [hdet1, one_mul, hcu, h0, zero_smul] at this; simp [det2] at this; exact hdet_l this.symm
  have hcs_ne : cs ≠ 0 := fun h0 => by
    have := det2_matApp_eq (cocycleStep A d w l j) (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l))
    rw [hdet1, one_mul, hcs, h0, zero_smul] at this; simp [det2] at this; exact hdet_l this.symm
  unfold projMatS
  rw [cocycleStep_mul_projMatAlong hdet1, hcu, hcs, projMatAlong_scale_invariant hcu_ne hcs_ne]

lemma projMatU_cocycleStep_comm {A : ℝ} {d : SineSchedule} {w : Fin d.period × RadianTorus}
    (hw : w ∈ scheduleRegSet A d) (l j : ℤ) :
    cocycleStep A d w l j * projMatU A d (orbitAt A d w l) =
      projMatU A d (orbitAt A d w j) * cocycleStep A d w l j := by
  have hwl := scheduleRegSet_orbitAt hw l
  have hwj := scheduleRegSet_orbitAt hw j
  have hdet1 := cocycleStep_det_one A d w l j
  have hu1 := (unitU_unitS_spec hwj).1
  have hs1 := (unitU_unitS_spec hwj).2.1
  have hu_ne : unitU A d (orbitAt A d w j) ≠ 0 := fun h0 => by rw [h0] at hu1; simp [norm2, normSq2] at hu1
  have hs_ne : unitS A d (orbitAt A d w j) ≠ 0 := fun h0 => by rw [h0] at hs1; simp [norm2, normSq2] at hs1
  obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne (cocycleStep_unitU_collinear hw l j)
  obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne (cocycleStep_unitS_collinear hw l j)
  have hdet_l := (unitU_unitS_spec hwl).2.2.1
  have hcu_ne : cu ≠ 0 := fun h0 => by
    have := det2_matApp_eq (cocycleStep A d w l j) (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l))
    rw [hdet1, one_mul, hcu, h0, zero_smul] at this; simp [det2] at this; exact hdet_l this.symm
  have hcs_ne : cs ≠ 0 := fun h0 => by
    have := det2_matApp_eq (cocycleStep A d w l j) (unitU A d (orbitAt A d w l)) (unitS A d (orbitAt A d w l))
    rw [hdet1, one_mul, hcs, h0, zero_smul] at this; simp [det2] at this; exact hdet_l this.symm
  unfold projMatU
  rw [cocycleStep_mul_projMatAlong hdet1, hcu, hcs, projMatAlong_scale_invariant hcs_ne hcu_ne]

end SmallParameterStandardMap.Rigidity.R09
