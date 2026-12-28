module

public import SmallParameterStandardMap.Splitting.R01.Step6c2a1_PeriodizeParseval

@[expose] public section

/-!
# `R01` Stage 6c2a2: Exact Poisson/Parseval Formula for Sampled 3-Mode Products

Exports `tsum_sampled_mode3_mul`: for `eps ∈ {1, -1}` and continuous exponentially decaying
mode transforms `hF, hG : ZMod 3 → ℝ → ℂ`,
```
∑' n : ℤ, Fseq n * Gseq n =
  2π * ∑' m : ℤ, ∑ j : ZMod 3, ∫ ξ : ℝ, hF j ξ * hG (-(epsMod3 eps * m) - j) (m * ω - ξ).
```
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

private lemma eMode3_int_mul_eq (n : ℤ) :
    eMode3 (n : ZMod 3) = Complex.exp (Complex.I * (n : ℂ) * (ω : ℂ)) := by
  have h0 : 0 ≤ n % 3 := Int.emod_nonneg n (by decide)
  have hlt : (n % 3).toNat < 3 := by
    have h1 := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 3); omega
  have hdiv : (3 : ℤ) * (n / 3) + n % 3 = n := by omega
  have hmod : (n : ZMod 3) = ((n % 3).toNat : ZMod 3) := by
    calc (n : ZMod 3) = (((3 : ℤ) * (n / 3) + n % 3 : ℤ) : ZMod 3) := by rw [hdiv]
      _ = ((n % 3 : ℤ) : ZMod 3) := by push_cast; simp [show (3 : ZMod 3) = 0 by decide]
      _ = ((n % 3).toNat : ZMod 3) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hper : Complex.exp (Complex.I * (n : ℂ) * (ω : ℂ)) =
      Complex.exp (Complex.I * (((n % 3).toNat : ℕ) : ℂ) * (ω : ℂ)) := by
    have htn : ((n % 3).toNat : ℤ) = n % 3 := Int.toNat_of_nonneg h0
    have hdiv_c : (n : ℂ) = (((n % 3).toNat : ℕ) : ℂ) + 3 * ((n / 3 : ℤ) : ℂ) := by
      exact_mod_cast (show n = ((n % 3).toNat : ℤ) + 3 * (n / 3) by omega)
    rw [hdiv_c, show Complex.I * ((((n % 3).toNat : ℕ) : ℂ) + 3 * ((n / 3 : ℤ) : ℂ)) * (ω : ℂ) =
        Complex.I * (((n % 3).toNat : ℕ) : ℂ) * (ω : ℂ) + ((n / 3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        unfold ω; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hmod, hper]
  have hcases : (n % 3).toNat = 0 ∨ (n % 3).toNat = 1 ∨ (n % 3).toNat = 2 := by omega
  rcases hcases with hr | hr | hr
  · rw [hr]; simp [eMode3]
  · rw [hr]; unfold eMode3 ω omega3; simp [ZMod.val_one]
  · rw [hr]; unfold eMode3 ω omega3; simp [show (2 : ZMod 3).val = 2 by decide]

private lemma sampled_mode3_eq_r01InvHat {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {h : ZMod 3 → ℝ → ℂ} {M α : ℝ} (_hM : 0 ≤ M) (hα : 0 < α)
    (hh_c : ∀ l, Continuous (h l))
    (hh_bd : ∀ l ξ, ‖h l ξ‖ ≤ M * Real.exp (-α * |ξ|)) (n : ℤ) :
    (∑ l : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * l) * r01InvHat (h l) (n : ℝ)) =
      r01InvHat (fun ν => ∑ l : ZMod 3, h l (ν - eps * (l.val : ℝ) * ω)) (n : ℝ) := by
  let s : ℤ := if eps = 1 then 1 else -1
  have hs_r : (s : ℝ) = eps := by
    rcases heps with rfl | rfl
    · simp [s]
    · simp [s, show (-1 : ℝ) ≠ 1 by norm_num]
  have hs_z : (s : ZMod 3) = epsMod3 eps := by
    rcases heps with rfl | rfl
    · simp [s, epsMod3]
    · simp [s, epsMod3, show (-1 : ℝ) ≠ 1 by norm_num]
  have hi : ∀ l : ZMod 3, Integrable (fun ν : ℝ => h l (ν - eps * (l.val : ℝ) * ω) *
      Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ν : ℂ))) volume := fun l => by
    have hshift : Integrable (fun ν : ℝ => Real.exp (-α * |ν - eps * (l.val : ℝ) * ω|)) volume :=
      (integrable_exp_neg_abs hα).comp_sub_right _
    exact (hshift.const_mul M).mono'
      (((hh_c l).comp (continuous_id.sub continuous_const)).mul
        (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))).aestronglyMeasurable
      (Eventually.of_forall fun ν => by
        rw [norm_mul, show Complex.I * ((n : ℝ) : ℂ) * (ν : ℂ) = ((((n : ℝ) * ν : ℝ)) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hh_bd l _)
  unfold r01InvHat
  rw [show (fun ν : ℝ => (∑ l : ZMod 3, h l (ν - eps * (l.val : ℝ) * ω)) *
      Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ν : ℂ))) =
      fun ν => ∑ l : ZMod 3, h l (ν - eps * (l.val : ℝ) * ω) *
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ν : ℂ)) by ext ν; rw [Finset.sum_mul],
    integral_finsetSum _ fun l _ => hi l]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsh := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun ξ : ℝ => h l ξ * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * ((ξ + eps * (l.val : ℝ) * ω : ℝ) : ℂ)))
    (eps * (l.val : ℝ) * ω)
  have heq_int : (∫ ν : ℝ, h l (ν - eps * (l.val : ℝ) * ω) * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ν : ℂ))) =
      ∫ ξ : ℝ, h l ξ * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * ((ξ + eps * (l.val : ℝ) * ω : ℝ) : ℂ)) := by
    simpa only [sub_add_cancel] using hsh
  rw [heq_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have he : eMode3 ((epsMod3 eps * (n : ZMod 3)) * l) =
      Complex.exp (Complex.I * ((n : ℝ) : ℂ) * ((eps * (l.val : ℝ) * ω : ℝ) : ℂ)) := by
    have hz : (epsMod3 eps * (n : ZMod 3)) * l = ((s * n * (l.val : ℤ) : ℤ) : ZMod 3) := by
      rw [← hs_z]; push_cast; simp
    rw [hz, eMode3_int_mul_eq]; congr 1; rw [← hs_r]; push_cast; ring
  dsimp only
  rw [he, show Complex.I * ((n : ℝ) : ℂ) * ((ξ + eps * (l.val : ℝ) * ω : ℝ) : ℂ) =
      Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ) + Complex.I * ((n : ℝ) : ℂ) * ((eps * (l.val : ℝ) * ω : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add]; ring

private noncomputable def zmod3MulEquiv {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (j : ZMod 3) :
    ℤ × ZMod 3 ≃ ℤ :=
  let s : ℤ := if eps = 1 then 1 else -1
  have hs_z : (s : ZMod 3) = epsMod3 eps := by
    rcases heps with rfl | rfl
    · simp [s, epsMod3]
    · simp [s, epsMod3, show (-1 : ℝ) ≠ 1 by norm_num]
  have hs_zsq : epsMod3 eps * epsMod3 eps = 1 := by
    rcases heps with rfl | rfl
    · simp [epsMod3]
    · simp [epsMod3, show (-1 : ℝ) ≠ 1 by norm_num]
  { toFun := fun p => 3 * p.1 - s * ((j.val : ℤ) + (p.2.val : ℤ))
    invFun := fun m =>
      let k : ZMod 3 := -(epsMod3 eps * (m : ZMod 3)) - j
      ((m + s * ((j.val : ℤ) + (k.val : ℤ))) / 3, k)
    left_inv := fun ⟨q, k⟩ => by
      have hk : -(epsMod3 eps * ((3 * q - s * ((j.val : ℤ) + (k.val : ℤ)) : ℤ) : ZMod 3)) - j = k := by
        push_cast; rw [hs_z]; simp only [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_sub,
          mul_neg, neg_neg, ← mul_assoc, hs_zsq, one_mul, ZMod.natCast_zmod_val]; ring
      ext
      · dsimp only; rw [hk]
        have : 3 * q - s * ((j.val : ℤ) + (k.val : ℤ)) + s * ((j.val : ℤ) + (k.val : ℤ)) = 3 * q := by ring
        rw [this]; omega
      · exact hk
    right_inv := fun m => by
      dsimp only
      set k : ZMod 3 := -(epsMod3 eps * (m : ZMod 3)) - j
      have hdvd : ((3 : ℕ) : ℤ) ∣ m + s * ((j.val : ℤ) + (k.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hs_z, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        dsimp [k]; rw [show j + (-(epsMod3 eps * (m : ZMod 3)) - j) = -(epsMod3 eps * (m : ZMod 3)) by ring,
          mul_neg, ← mul_assoc, hs_zsq, one_mul, add_neg_cancel]
      have hmul := Int.mul_ediv_cancel' (show (3 : ℤ) ∣ m + s * ((j.val : ℤ) + (k.val : ℤ)) from hdvd)
      omega }

private lemma summable_prod_zmod3 {F : ℤ → ZMod 3 → ℂ} (hF : ∀ k : ZMod 3, Summable (fun q : ℤ => F q k)) :
    Summable (fun p : ℤ × ZMod 3 => F p.1 p.2) := by
  have hfib : ∀ k : ZMod 3, Summable (fun p : ℤ × ZMod 3 => if p.2 = k then F p.1 k else 0) := fun k => by
    have hinj : Function.Injective (fun q : ℤ => (q, k)) := fun _ _ h => (Prod.mk.inj h).1
    refine (hinj.summable_iff (f := fun p : ℤ × ZMod 3 => if p.2 = k then F p.1 k else 0) ?_).mp ?_
    · intro ⟨q, r⟩ hne
      have hr : r ≠ k := fun h => hne ⟨q, by rw [h]⟩
      simp [hr]
    · simpa [Function.comp_def] using hF k
  have hsum : Summable (fun p : ℤ × ZMod 3 => ∑ k : ZMod 3, if p.2 = k then F p.1 k else 0) :=
    (hasSum_sum fun k _ => (hfib k).hasSum).summable
  exact hsum.congr fun p => by simp

theorem tsum_sampled_mode3_mul {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {hF hG : ZMod 3 → ℝ → ℂ} {M_F M_G α : ℝ}
    (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G) (hα : 0 < α)
    (hF_c : ∀ l, Continuous (hF l)) (hF_bd : ∀ l ξ, ‖hF l ξ‖ ≤ M_F * Real.exp (-α * |ξ|))
    (hG_c : ∀ l, Continuous (hG l)) (hG_bd : ∀ l ξ, ‖hG l ξ‖ ≤ M_G * Real.exp (-α * |ξ|)) :
    let Fseq : ℤ → ℂ := fun n => ∑ j : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * j) * r01InvHat (hF j) (n : ℝ)
    let Gseq : ℤ → ℂ := fun n => ∑ k : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * k) * r01InvHat (hG k) (n : ℝ)
    Summable (fun n : ℤ => Fseq n * Gseq n) ∧
    (∑' n : ℤ, Fseq n * Gseq n) =
      (2 * Real.pi : ℂ) * ∑' m : ℤ, ∑ j : ZMod 3,
        ∫ ξ : ℝ, hF j ξ * hG (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ) := by
  let A : ℝ → ℂ := fun ν => ∑ j : ZMod 3, hF j (ν - eps * (j.val : ℝ) * ω)
  let G0 : ℝ → ℂ := fun ν => ∑ k : ZMod 3, hG k (ν - eps * (k.val : ℝ) * ω)
  let B : ℝ → ℂ := fun ν => starRingEnd ℂ (G0 (-ν))
  have hshift_bd : ∀ (M : ℝ) (f : ZMod 3 → ℝ → ℂ), 0 ≤ M →
      (∀ l ξ, ‖f l ξ‖ ≤ M * Real.exp (-α * |ξ|)) →
      ∀ ν : ℝ, ‖∑ l : ZMod 3, f l (ν - eps * (l.val : ℝ) * ω)‖ ≤
        (3 * M * Real.exp (2 * α * ω)) * Real.exp (-α * |ν|) := fun M f hM hf ν => by
    have hpt : ∀ l : ZMod 3, ‖f l (ν - eps * (l.val : ℝ) * ω)‖ ≤ (M * Real.exp (2 * α * ω)) * Real.exp (-α * |ν|) := fun l => by
      have hsh : |eps * (l.val : ℝ) * ω| ≤ 2 * ω := by
        have hl : (l.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ l.val_lt
        have he : |eps| = 1 := by rcases heps with rfl | rfl <;> norm_num
        rw [abs_mul, abs_mul, he, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by unfold ω; positivity)]
        nlinarith [show (0 : ℝ) < ω by unfold ω; positivity]
      have htri : |ν| - 2 * ω ≤ |ν - eps * (l.val : ℝ) * ω| := by
        linarith [abs_sub_abs_le_abs_sub ν (eps * (l.val : ℝ) * ω)]
      calc ‖f l (ν - eps * (l.val : ℝ) * ω)‖
          ≤ M * Real.exp (-α * |ν - eps * (l.val : ℝ) * ω|) := hf l _
        _ ≤ M * Real.exp (-α * (|ν| - 2 * ω)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
        _ = (M * Real.exp (2 * α * ω)) * Real.exp (-α * |ν|) := by
            symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc ‖∑ l : ZMod 3, f l (ν - eps * (l.val : ℝ) * ω)‖
        ≤ ∑ l : ZMod 3, ‖f l (ν - eps * (l.val : ℝ) * ω)‖ := norm_sum_le _ _
      _ ≤ ∑ _l : ZMod 3, (M * Real.exp (2 * α * ω)) * Real.exp (-α * |ν|) := Finset.sum_le_sum fun l _ => hpt l
      _ = (3 * M * Real.exp (2 * α * ω)) * Real.exp (-α * |ν|) := by simp; ring
  have hA_c : Continuous A := continuous_finsetSum _ fun j _ => (hF_c j).comp (continuous_id.sub continuous_const)
  have hG0_c : Continuous G0 := continuous_finsetSum _ fun k _ => (hG_c k).comp (continuous_id.sub continuous_const)
  have hB_c : Continuous B := Complex.continuous_conj.comp (hG0_c.comp continuous_neg)
  let MA : ℝ := 3 * M_F * Real.exp (2 * α * ω)
  let MB : ℝ := 3 * M_G * Real.exp (2 * α * ω)
  have hMA : 0 ≤ MA := by positivity
  have hMB : 0 ≤ MB := by positivity
  have hA_bd : ∀ ν, ‖A ν‖ ≤ MA * Real.exp (-α * |ν|) := hshift_bd M_F hF hMF hF_bd
  have hG0_bd : ∀ ν, ‖G0 ν‖ ≤ MB * Real.exp (-α * |ν|) := hshift_bd M_G hG hMG hG_bd
  have hB_bd : ∀ ν, ‖B ν‖ ≤ MB * Real.exp (-α * |ν|) := fun ν => by
    dsimp [B]; rw [RCLike.norm_conj]; simpa [abs_neg] using hG0_bd (-ν)
  have hconj_inv : ∀ n : ℤ, starRingEnd ℂ (r01InvHat B (n : ℝ)) = r01InvHat G0 (n : ℝ) := fun n => by
    unfold r01InvHat
    rw [← integral_conj, ← MeasureTheory.integral_neg_eq_self (fun ν : ℝ => G0 ν * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ν : ℂ)))]
    refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
    dsimp [B]
    rw [map_mul, Complex.conj_conj, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
      map_intCast, Complex.conj_ofReal]
    congr 2; push_cast; ring
  have hpars := tsum_mul_conj_r01InvHat_int hMA hMB hα hA_c hA_bd hB_c hB_bd
  have hF_eq : ∀ n : ℤ, (∑ j : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * j) * r01InvHat (hF j) (n : ℝ)) =
      r01InvHat A (n : ℝ) := sampled_mode3_eq_r01InvHat heps hMF hα hF_c hF_bd
  have hG_eq : ∀ n : ℤ, (∑ k : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * k) * r01InvHat (hG k) (n : ℝ)) =
      starRingEnd ℂ (r01InvHat B (n : ℝ)) := fun n => by
    rw [hconj_inv n]; exact sampled_mode3_eq_r01InvHat heps hMG hα hG_c hG_bd n
  dsimp only
  simp_rw [hF_eq, hG_eq]
  refine ⟨hpars.1, ?_⟩
  rw [hpars.2]; congr 1
  -- Unfold `periodize2Pi A` using `2π`-periodicity of `Φ u = conj (periodize2Pi B u)`
  let Φ : ℝ → ℂ := fun u => starRingEnd ℂ (periodize2Pi B u)
  have hΦ_per : ∀ u : ℝ, ∀ k : ℤ, Φ (u + 2 * Real.pi * (k : ℝ)) = Φ u := fun u k => by
    dsimp [Φ]; rw [periodize2Pi_add_two_pi]
  have hΦ_eq : ∀ u : ℝ, Φ u = ∑' q : ℤ, G0 (2 * Real.pi * (q : ℝ) - u) := fun u => by
    dsimp [Φ, B]; unfold periodize2Pi
    rw [← Complex.conj_tsum, Complex.conj_conj, ← Equiv.tsum_eq (Equiv.neg ℤ) (fun q : ℤ => G0 (2 * Real.pi * (q : ℝ) - u))]
    refine tsum_congr fun q => ?_
    dsimp [Equiv.neg]; congr 1; push_cast; ring
  have hΦ_c : Continuous Φ := Complex.continuous_conj.comp (periodize2Pi_exp_bounds hMB hα hB_c hB_bd).2.1
  let CΦ : ℝ := MB * (2 / (1 - Real.exp (-2 * Real.pi * α)))
  have hCΦ_nn : 0 ≤ CΦ := mul_nonneg hMB (div_nonneg (by norm_num)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * α by positivity]))).le)
  have hΦ_bd : ∀ u : ℝ, ‖Φ u‖ ≤ CΦ := fun u => by
    let k : ℤ := ⌊u / (2 * Real.pi)⌋
    have hmem0 : 0 ≤ u + 2 * Real.pi * ((-k : ℤ) : ℝ) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (u / (2 * Real.pi))); push_cast; linarith
    have hmem2 : u + 2 * Real.pi * ((-k : ℤ) : ℝ) ≤ 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (u / (2 * Real.pi))); push_cast; linarith
    rw [← hΦ_per u (-k)]; dsimp [Φ]; rw [RCLike.norm_conj]
    exact (periodize2Pi_exp_bounds hMB hα hB_c hB_bd).2.2 _ hmem0 hmem2
  have hunfold : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), periodize2Pi A θ * Φ θ) = ∫ u : ℝ, A u * Φ u := by
    have hpe : ∀ θ : ℝ, periodize2Pi A θ * Φ θ = periodize2Pi (fun u => A u * Φ u) θ := fun θ => by
      unfold periodize2Pi; rw [← tsum_mul_right]
      exact tsum_congr fun m => by dsimp only; rw [hΦ_per]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun θ _ => hpe θ)]
    exact integral_Ioc_periodize2Pi (mul_nonneg hMA hCΦ_nn) hα (hA_c.mul hΦ_c) fun u => by
      rw [norm_mul, mul_assoc, mul_comm CΦ, ← mul_assoc]
      exact mul_le_mul (hA_bd u) (hΦ_bd u) (norm_nonneg _) (by positivity)
  rw [hunfold]
  -- Swap `∫ u` and `∑' q`
  have hswap : (∫ u : ℝ, A u * Φ u) = ∑' q : ℤ, ∫ u : ℝ, A u * G0 (2 * Real.pi * (q : ℝ) - u) := by
    have hrew : (fun u : ℝ => A u * Φ u) = fun u => ∑' q : ℤ, A u * G0 (2 * Real.pi * (q : ℝ) - u) :=
      funext fun u => by rw [hΦ_eq u, ← tsum_mul_left]
    rw [hrew]
    have hterm_bd : ∀ (q : ℤ) (u : ℝ), ‖A u * G0 (2 * Real.pi * (q : ℝ) - u)‖ ≤
        (MA * MB * Real.exp (-(Real.pi * α) * |(q : ℝ)|)) * Real.exp (-(α / 2) * |u|) := fun q u => by
      have htri1 : 2 * Real.pi * |(q : ℝ)| ≤ |u| + |2 * Real.pi * (q : ℝ) - u| := by
        have := abs_add_le u (2 * Real.pi * (q : ℝ) - u)
        rw [add_sub_cancel, abs_mul, abs_of_pos Real.two_pi_pos] at this; exact this
      calc ‖A u * G0 (2 * Real.pi * (q : ℝ) - u)‖
          = ‖A u‖ * ‖G0 (2 * Real.pi * (q : ℝ) - u)‖ := norm_mul _ _
        _ ≤ (MA * Real.exp (-α * |u|)) * (MB * Real.exp (-α * |2 * Real.pi * (q : ℝ) - u|)) :=
            mul_le_mul (hA_bd u) (hG0_bd _) (norm_nonneg _) (by positivity)
        _ = MA * MB * Real.exp (-α * (|u| + |2 * Real.pi * (q : ℝ) - u|)) := by
            rw [show (MA * Real.exp (-α * |u|)) * (MB * Real.exp (-α * |2 * Real.pi * (q : ℝ) - u|)) =
              MA * MB * (Real.exp (-α * |u|) * Real.exp (-α * |2 * Real.pi * (q : ℝ) - u|)) by ring,
              ← Real.exp_add]; congr 2; ring
        _ ≤ MA * MB * Real.exp (-(Real.pi * α) * |(q : ℝ)| + -(α / 2) * |u|) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hMA hMB)
            nlinarith [abs_nonneg (2 * Real.pi * (q : ℝ) - u)]
        _ = (MA * MB * Real.exp (-(Real.pi * α) * |(q : ℝ)|)) * Real.exp (-(α / 2) * |u|) := by
            rw [Real.exp_add]; ring
    have hint_q : ∀ q : ℤ, Integrable (fun u => A u * G0 (2 * Real.pi * (q : ℝ) - u)) volume := fun q =>
      ((integrable_exp_neg_abs (half_pos hα)).const_mul _).mono'
        (hA_c.mul (hG0_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun u => hterm_bd q u)
    have hnorm_sum : Summable (fun q : ℤ => ∫ u : ℝ, ‖A u * G0 (2 * Real.pi * (q : ℝ) - u)‖) := by
      have hdom : ∀ q : ℤ, (∫ u : ℝ, ‖A u * G0 (2 * Real.pi * (q : ℝ) - u)‖) ≤
          (MA * MB * ∫ u : ℝ, Real.exp (-(α / 2) * |u|)) * Real.exp (-(Real.pi * α) * |(q : ℝ)|) := fun q => by
        calc ∫ u : ℝ, ‖A u * G0 (2 * Real.pi * (q : ℝ) - u)‖
            ≤ ∫ u : ℝ, (MA * MB * Real.exp (-(Real.pi * α) * |(q : ℝ)|)) * Real.exp (-(α / 2) * |u|) :=
              integral_mono (hint_q q).norm ((integrable_exp_neg_abs (half_pos hα)).const_mul _) (hterm_bd q)
          _ = (MA * MB * ∫ u : ℝ, Real.exp (-(α / 2) * |u|)) * Real.exp (-(Real.pi * α) * |(q : ℝ)|) := by
              rw [integral_const_mul]; ring
      exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        hdom ((summable_exp_neg_abs_int (by positivity : 0 < Real.pi * α)).mul_left _)
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint_q hnorm_sum).symm
  rw [hswap]
  -- Expand `A * G0`, shift `u = ξ + eps * j.val * ω`, and reindex `(q, k) ≃ m`
  have hexpand_q : ∀ q : ℤ,
      (∫ u : ℝ, A u * G0 (2 * Real.pi * (q : ℝ) - u)) =
      ∑ j : ZMod 3, ∑ k : ZMod 3,
        ∫ ξ : ℝ, hF j ξ * hG k (2 * Real.pi * (q : ℝ) - eps * ((j.val : ℝ) + (k.val : ℝ)) * ω - ξ) := fun q => by
    have hij : ∀ j k : ZMod 3, Integrable (fun u : ℝ => hF j (u - eps * (j.val : ℝ) * ω) *
        hG k (2 * Real.pi * (q : ℝ) - u - eps * (k.val : ℝ) * ω)) volume := fun j k => by
      have hdom : Integrable (fun u : ℝ => (M_F * M_G) * Real.exp (-α * |u - eps * (j.val : ℝ) * ω|)) volume :=
        ((integrable_exp_neg_abs hα).comp_sub_right _).const_mul (M_F * M_G)
      exact hdom.mono'
        (((hF_c j).comp (continuous_id.sub continuous_const)).mul
          ((hG_c k).comp ((continuous_const.sub continuous_id).sub continuous_const))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [norm_mul]
          calc ‖hF j (u - eps * (j.val : ℝ) * ω)‖ * ‖hG k (2 * Real.pi * (q : ℝ) - u - eps * (k.val : ℝ) * ω)‖
              ≤ (M_F * Real.exp (-α * |u - eps * (j.val : ℝ) * ω|)) * (M_G * 1) :=
                mul_le_mul (hF_bd j _) ((hG_bd k _).trans (mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (2 * Real.pi * (q : ℝ) - u - eps * (k.val : ℝ) * ω)])) hMG))
                  (norm_nonneg _) (by positivity)
            _ = _ := by ring)
    have hfun : (fun u : ℝ => A u * G0 (2 * Real.pi * (q : ℝ) - u)) =
        fun u => ∑ j : ZMod 3, ∑ k : ZMod 3, hF j (u - eps * (j.val : ℝ) * ω) *
          hG k (2 * Real.pi * (q : ℝ) - u - eps * (k.val : ℝ) * ω) := by
      ext u; dsimp [A, G0]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    rw [hfun, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hij j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hij j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsh := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun ξ : ℝ => hF j ξ * hG k (2 * Real.pi * (q : ℝ) - eps * ((j.val : ℝ) + (k.val : ℝ)) * ω - ξ))
      (eps * (j.val : ℝ) * ω)
    rw [← hsh]
    exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; congr 2; ring)
  simp_rw [hexpand_q]
  have hsum_jk : ∀ j k : ZMod 3, Summable (fun q : ℤ =>
      ∫ ξ : ℝ, hF j ξ * hG k (2 * Real.pi * (q : ℝ) - eps * ((j.val : ℝ) + (k.val : ℝ)) * ω - ξ)) := fun j k => by
    let c_jk : ℝ := eps * ((j.val : ℝ) + (k.val : ℝ)) * ω
    have hdom : ∀ q : ℤ, ‖∫ ξ : ℝ, hF j ξ * hG k (2 * Real.pi * (q : ℝ) - c_jk - ξ)‖ ≤
        (M_F * M_G * Real.exp ((α / 2) * |c_jk|) * ∫ ξ : ℝ, Real.exp (-(α / 2) * |ξ|)) *
          Real.exp (-(Real.pi * α) * |(q : ℝ)|) := fun q => by
      have hpt : ∀ ξ : ℝ, ‖hF j ξ * hG k (2 * Real.pi * (q : ℝ) - c_jk - ξ)‖ ≤
          (M_F * M_G * Real.exp ((α / 2) * |c_jk|) * Real.exp (-(Real.pi * α) * |(q : ℝ)|)) *
            Real.exp (-(α / 2) * |ξ|) := fun ξ => by
        have htri : 2 * Real.pi * |(q : ℝ)| - |c_jk| ≤ |ξ| + |2 * Real.pi * (q : ℝ) - c_jk - ξ| := by
          have h1 := abs_add_le ξ (2 * Real.pi * (q : ℝ) - c_jk - ξ)
          rw [show ξ + (2 * Real.pi * (q : ℝ) - c_jk - ξ) = 2 * Real.pi * (q : ℝ) - c_jk by ring] at h1
          have h2 := abs_sub_abs_le_abs_sub (2 * Real.pi * (q : ℝ)) c_jk
          rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2; linarith
        calc ‖hF j ξ * hG k (2 * Real.pi * (q : ℝ) - c_jk - ξ)‖
            = ‖hF j ξ‖ * ‖hG k (2 * Real.pi * (q : ℝ) - c_jk - ξ)‖ := norm_mul _ _
          _ ≤ (M_F * Real.exp (-α * |ξ|)) * (M_G * Real.exp (-α * |2 * Real.pi * (q : ℝ) - c_jk - ξ|)) :=
              mul_le_mul (hF_bd j ξ) (hG_bd k _) (norm_nonneg _) (by positivity)
          _ = M_F * M_G * Real.exp (-α * (|ξ| + |2 * Real.pi * (q : ℝ) - c_jk - ξ|)) := by
              rw [show (M_F * Real.exp (-α * |ξ|)) * (M_G * Real.exp (-α * |2 * Real.pi * (q : ℝ) - c_jk - ξ|)) =
                M_F * M_G * (Real.exp (-α * |ξ|) * Real.exp (-α * |2 * Real.pi * (q : ℝ) - c_jk - ξ|)) by ring,
                ← Real.exp_add]; congr 2; ring
          _ ≤ M_F * M_G * Real.exp ((α / 2) * |c_jk| + -(Real.pi * α) * |(q : ℝ)| + -(α / 2) * |ξ|) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hMF hMG)
              nlinarith [abs_nonneg (2 * Real.pi * (q : ℝ) - c_jk - ξ)]
          _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
      calc ‖∫ ξ : ℝ, hF j ξ * hG k (2 * Real.pi * (q : ℝ) - c_jk - ξ)‖
          ≤ ∫ ξ : ℝ, ‖hF j ξ * hG k (2 * Real.pi * (q : ℝ) - c_jk - ξ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ξ : ℝ, (M_F * M_G * Real.exp ((α / 2) * |c_jk|) * Real.exp (-(Real.pi * α) * |(q : ℝ)|)) *
              Real.exp (-(α / 2) * |ξ|) :=
            integral_mono (((integrable_exp_neg_abs (half_pos hα)).const_mul _).mono'
              ((hF_c j).mul ((hG_c k).comp (continuous_const.sub continuous_id))).norm.aestronglyMeasurable
              (Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ξ))
              ((integrable_exp_neg_abs (half_pos hα)).const_mul _) hpt
        _ = _ := by rw [integral_const_mul]; ring
    exact Summable.of_norm_bounded ((summable_exp_neg_abs_int (by positivity : 0 < Real.pi * α)).mul_left _) hdom
  let s : ℤ := if eps = 1 then 1 else -1
  have hs_r : (s : ℝ) = eps := by
    rcases heps with rfl | rfl
    · simp [s]
    · simp [s, show (-1 : ℝ) ≠ 1 by norm_num]
  have hem_eq : ∀ (j : ZMod 3) (m : ℤ),
      2 * Real.pi * (((zmod3MulEquiv heps j).symm m).1 : ℝ) -
        eps * ((j.val : ℝ) + (((zmod3MulEquiv heps j).symm m).2.val : ℝ)) * ω = (m : ℝ) * ω := fun j m => by
    have hre : ((zmod3MulEquiv heps j ((zmod3MulEquiv heps j).symm m) : ℤ) : ℝ) = (m : ℝ) := by
      rw [(zmod3MulEquiv heps j).apply_symm_apply]
    have hre' : 3 * (((zmod3MulEquiv heps j).symm m).1 : ℝ) -
        eps * ((j.val : ℝ) + (((zmod3MulEquiv heps j).symm m).2.val : ℝ)) = (m : ℝ) := by
      have hdef : zmod3MulEquiv heps j ((zmod3MulEquiv heps j).symm m) =
          3 * ((zmod3MulEquiv heps j).symm m).1 - s * ((j.val : ℤ) + (((zmod3MulEquiv heps j).symm m).2.val : ℤ)) := rfl
      rw [hdef] at hre; push_cast at hre; rw [hs_r] at hre; exact hre
    calc 2 * Real.pi * (((zmod3MulEquiv heps j).symm m).1 : ℝ) -
          eps * ((j.val : ℝ) + (((zmod3MulEquiv heps j).symm m).2.val : ℝ)) * ω
        = (3 * (((zmod3MulEquiv heps j).symm m).1 : ℝ) -
          eps * ((j.val : ℝ) + (((zmod3MulEquiv heps j).symm m).2.val : ℝ))) * ω := by unfold ω; ring
      _ = (m : ℝ) * ω := by rw [hre']
  have hbij : ∀ j : ZMod 3,
      (∑' q : ℤ, ∑ k : ZMod 3,
        ∫ ξ : ℝ, hF j ξ * hG k (2 * Real.pi * (q : ℝ) - eps * ((j.val : ℝ) + (k.val : ℝ)) * ω - ξ)) =
      ∑' m : ℤ, ∫ ξ : ℝ, hF j ξ * hG (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ) := fun j => by
    have hprod_sum := summable_prod_zmod3 (hsum_jk j)
    have h1 : (∑' q : ℤ, ∑ k : ZMod 3,
        ∫ ξ : ℝ, hF j ξ * hG k (2 * Real.pi * (q : ℝ) - eps * ((j.val : ℝ) + (k.val : ℝ)) * ω - ξ)) =
        ∑' p : ℤ × ZMod 3,
          ∫ ξ : ℝ, hF j ξ * hG p.2 (2 * Real.pi * (p.1 : ℝ) - eps * ((j.val : ℝ) + (p.2.val : ℝ)) * ω - ξ) := by
      rw [hprod_sum.tsum_prod' (fun q => (hasSum_fintype _).summable)]
      exact tsum_congr fun q => (tsum_fintype _).symm
    rw [h1, ← Equiv.tsum_eq (zmod3MulEquiv heps j).symm]
    refine tsum_congr fun m => ?_
    have hk2 : ((zmod3MulEquiv heps j).symm m).2 = -(epsMod3 eps * (m : ZMod 3)) - j := rfl
    rw [hem_eq j m, hk2]
  have hsum_m : ∀ j : ZMod 3, Summable (fun m : ℤ =>
      ∫ ξ : ℝ, hF j ξ * hG (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ)) := fun j => by
    have hprod_sum := summable_prod_zmod3 (hsum_jk j)
    refine (hprod_sum.comp_injective (zmod3MulEquiv heps j).symm.injective).congr fun m => ?_
    have hk2 : ((zmod3MulEquiv heps j).symm m).2 = -(epsMod3 eps * (m : ZMod 3)) - j := rfl
    dsimp only [Function.comp_apply]; rw [hem_eq j m, hk2]
  rw [Summable.tsum_finsetSum fun j _ => (hasSum_sum fun k _ => (hsum_jk j k).hasSum).summable,
    Summable.tsum_finsetSum fun j _ => hsum_m j]
  exact Finset.sum_congr rfl fun j _ => hbij j

end R01
end Splitting
end SmallParameterStandardMap
