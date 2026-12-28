module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b1e2_SplittingIdentity

@[expose] public section

/-!
# `R02` Stage 3b2a: Globally 1-Periodic Normalized Kick `kickMap`, Holomorphy, `det = 1`, and Exact Reversibility

Builds on `Step3b1e2_SplittingIdentity` to define the globally 1-periodic normalized kick map
`kickMap` on the complex strip `{|Im x| < ρ₂_s / h, ‖b w‖ < r_E}` by shifting `x` modulo `ℤ`
into `[0, 1)` and evaluating `flightMapRaw` around the symmetric crossing `t₀`:
1. `kickMap_add_one` / `kickMap_add_int`: exact global `ℤ`-periodicity for all `(x, w) ∈ ℂ × ℂ`.
2. `kickMap_eq_local`: exact agreement with the local unshifted formula on any `x.re ∈ (m₀ - 1/2, m₀ + 3/2)`.
3. `kickMap_diff_det_real`: holomorphy (`DifferentiableAt ℂ`), unit Jacobian determinant `det D(kickMap) = 1`,
   and real-axis invariance on `{|Im x| < ρ₂_s / h, ‖b w‖ < r_E}`.
4. `kickMap_rev`: exact reversibility `revDiag (kickMap (revDiag (kickMap p))) = p` where
   `revDiag (x, w) = (-x, w)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Reversing involution `D_rev(x, w) = (-x, w)` in normalized kick coordinates. -/
def revDiag (p : ℂ × ℂ) : ℂ × ℂ := (-p.1, p.2)

lemma revDiag_invol (p : ℂ × ℂ) : revDiag (revDiag p) = p := by
  unfold revDiag; simp

/-- Globally `1`-periodic normalized kick map `W_i(x, w)` centered at the symmetric crossing `t₀`
with half-turn shift `+1/2` (`R02` Sec 4). -/
noncomputable def kickMap (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K sgn b_k : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  let h := Splitting.R01.hSaddle K
  let t₀ := symCrossingTime pack ρ₂_s loc K sgn
  let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  let m : ℤ := ⌊p.1.re⌋
  let t_red : ℂ := (t₀ : ℂ) + (h : ℂ) * (p.1 - (m : ℂ) - 1 / 2)
  let out := S (t_red, (b_k : ℂ) * p.2)
  ((m : ℂ) + (out.1 + (t₀ : ℂ)) / (h : ℂ) + 1 / 2, out.2 / (b_k : ℂ))

lemma kickMap_add_int (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K sgn b_k : ℝ) (p : ℂ × ℂ) (n : ℤ) :
    kickMap pack ρ₂_s loc K sgn b_k (p.1 + (n : ℂ), p.2) =
      ((kickMap pack ρ₂_s loc K sgn b_k p).1 + (n : ℂ),
       (kickMap pack ρ₂_s loc K sgn b_k p).2) := by
  unfold kickMap
  have hre : (p.1 + (n : ℂ)).re = p.1.re + (n : ℝ) := by simp
  have hfl : ⌊(p.1 + (n : ℂ)).re⌋ = ⌊p.1.re⌋ + n := by rw [hre, Int.floor_add_intCast]
  dsimp only
  rw [hfl]
  have hsub : p.1 + (n : ℂ) - ((⌊p.1.re⌋ + n : ℤ) : ℂ) - 1 / 2 = p.1 - (⌊p.1.re⌋ : ℂ) - 1 / 2 := by
    push_cast; ring
  rw [hsub]
  refine Prod.ext ?_ rfl
  push_cast; ring

lemma kickMap_add_one (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K sgn b_k : ℝ) (p : ℂ × ℂ) :
    kickMap pack ρ₂_s loc K sgn b_k (p.1 + 1, p.2) =
      ((kickMap pack ρ₂_s loc K sgn b_k p).1 + 1,
       (kickMap pack ρ₂_s loc K sgn b_k p).2) := by
  simpa using kickMap_add_int pack ρ₂_s loc K sgn b_k p 1

/-- Local unshifted formula for `kickMap` near any integer `m₀`, valid on `m₀ - 1 < Re x < m₀ + 2`. -/
lemma kickMap_eq_local {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K sgn b_k : ℝ}
    (hK0 : 0 < K) (hKK : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hsgn : sgn = 1 ∨ sgn = -1) (ht₀ : |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 2)
    (m₀ : ℤ) {p : ℂ × ℂ}
    (hx_lo : (m₀ : ℝ) - 1 < p.1.re) (hx_hi : p.1.re < (m₀ : ℝ) + 2)
    (hx_im : |p.1.im| < ρ₂_s / Splitting.R01.hSaddle K)
    (hw_bd : ‖(b_k : ℂ) * p.2‖ < loc.r_E) :
    let h := Splitting.R01.hSaddle K
    let t₀ := symCrossingTime pack ρ₂_s loc K sgn
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    let out := S ((t₀ : ℂ) + (h : ℂ) * (p.1 - (m₀ : ℂ) - 1 / 2), (b_k : ℂ) * p.2)
    kickMap pack ρ₂_s loc K sgn b_k p =
      ((m₀ : ℂ) + (out.1 + (t₀ : ℂ)) / (h : ℂ) + 1 / 2, out.2 / (b_k : ℂ)) := by
  have hKK₀ : K ≤ pack.K₀ := hKK.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hh_ne : (Splitting.R01.hSaddle K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  set h := Splitting.R01.hSaddle K
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  set m : ℤ := ⌊p.1.re⌋
  have hm_lo : m₀ - 1 ≤ m := by
    have : (m₀ - 1 : ℤ) ≤ ⌊p.1.re⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact this
  have hm_hi : m ≤ m₀ + 1 := by
    have : ⌊p.1.re⌋ < m₀ + 2 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  have hcases : m = m₀ - 1 ∨ m = m₀ ∨ m = m₀ + 1 := by omega
  have him_t : ∀ c : ℤ, |((t₀ : ℂ) + (h : ℂ) * (p.1 - (c : ℂ) - 1 / 2)).im| < ρ₂_s := fun c => by
    have heq : ((t₀ : ℂ) + (h : ℂ) * (p.1 - (c : ℂ) - 1 / 2)).im = h * p.1.im := by
      simp [Complex.mul_im, Complex.sub_im]
    rw [heq, abs_mul, abs_of_pos hh0]
    exact (lt_div_iff₀' hh0).mp (by rwa [mul_comm] at * )
  unfold kickMap; dsimp only
  change ((m : ℂ) + ((S ((t₀ : ℂ) + (h : ℂ) * (p.1 - (m : ℂ) - 1 / 2), (b_k : ℂ) * p.2)).1 + (t₀ : ℂ)) / (h : ℂ) + 1 / 2,
      (S ((t₀ : ℂ) + (h : ℂ) * (p.1 - (m : ℂ) - 1 / 2), (b_k : ℂ) * p.2)).2 / (b_k : ℂ)) = _
  rcases hcases with hm_eq | hm_eq | hm_eq
  · rw [hm_eq]
    set t_base : ℂ := (t₀ : ℂ) + (h : ℂ) * (p.1 - (m₀ : ℂ) - 1 / 2)
    have hre_base : |t_base.re| < 2 := by
      have h1 : t_base.re = t₀ + h * (p.1.re - (m₀ : ℝ) - 1 / 2) := by
        simp [t_base, Complex.mul_re, Complex.sub_re]
      rw [h1, abs_lt]; constructor <;> nlinarith [(abs_lt.mp ht₀).1, (abs_lt.mp ht₀).2]
    have hsh := flightMap_shift_h loc hK0 hKK hh14 hsgn (p := (t_base, (b_k : ℂ) * p.2))
      hre_base (him_t m₀) hw_bd
    have harg : (t₀ : ℂ) + (h : ℂ) * (p.1 - ((m₀ - 1 : ℤ) : ℂ) - 1 / 2) = t_base + (h : ℂ) := by
      dsimp only [t_base]; push_cast; ring
    rw [harg, hsh.1, hsh.2]
    refine Prod.ext ?_ rfl
    push_cast; field_simp [hh_ne]; ring
  · rw [hm_eq]
  · rw [hm_eq]
    set t_red : ℂ := (t₀ : ℂ) + (h : ℂ) * (p.1 - ((m₀ + 1 : ℤ) : ℂ) - 1 / 2)
    have hre_red : |t_red.re| < 2 := by
      have h1 : t_red.re = t₀ + h * (p.1.re - ((m₀ : ℝ) + 1) - 1 / 2) := by
        simp [t_red, Complex.mul_re, Complex.sub_re]
      rw [h1, abs_lt]; constructor <;> nlinarith [(abs_lt.mp ht₀).1, (abs_lt.mp ht₀).2]
    have hsh := flightMap_shift_h loc hK0 hKK hh14 hsgn (p := (t_red, (b_k : ℂ) * p.2))
      hre_red (him_t (m₀ + 1)) hw_bd
    dsimp only at hsh
    have harg : t_red + (h : ℂ) = (t₀ : ℂ) + (h : ℂ) * (p.1 - (m₀ : ℂ) - 1 / 2) := by
      dsimp only [t_red]; push_cast; ring
    rw [harg] at hsh
    refine Prod.ext ?_ (by rw [← hsh.2])
    have h1 : (S (t_red, (b_k : ℂ) * p.2)).1 = (S ((t₀ : ℂ) + (h : ℂ) * (p.1 - (m₀ : ℂ) - 1 / 2), (b_k : ℂ) * p.2)).1 - (h : ℂ) := by
      linear_combination -hsh.1
    rw [h1]; push_cast; field_simp [hh_ne]; ring

/-- Exact agreement with the unshifted `m₀ = 0` formula whenever `|Re(t₀ + h(x - 1/2))| < 3/2`. -/
lemma kickMap_eq_unshifted {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K sgn b_k : ℝ}
    (hK0 : 0 < K) (hKK : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hsgn : sgn = 1 ∨ sgn = -1) (ht₀ : |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 2)
    {p : ℂ × ℂ}
    (ht_re : |((symCrossingTime pack ρ₂_s loc K sgn : ℂ) +
        (Splitting.R01.hSaddle K : ℂ) * (p.1 - 1 / 2)).re| < 3 / 2)
    (hx_im : |p.1.im| < ρ₂_s / Splitting.R01.hSaddle K)
    (hw_bd : ‖(b_k : ℂ) * p.2‖ < loc.r_E) :
    let h := Splitting.R01.hSaddle K
    let t₀ := symCrossingTime pack ρ₂_s loc K sgn
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    let out := S ((t₀ : ℂ) + (h : ℂ) * (p.1 - 1 / 2), (b_k : ℂ) * p.2)
    kickMap pack ρ₂_s loc K sgn b_k p =
      ((out.1 + (t₀ : ℂ)) / (h : ℂ) + 1 / 2, out.2 / (b_k : ℂ)) := by
  have hKK₀ : K ≤ pack.K₀ := hKK.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hh_ne : (Splitting.R01.hSaddle K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  set h := Splitting.R01.hSaddle K
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  set m : ℤ := ⌊p.1.re⌋
  set t_red : ℂ := (t₀ : ℂ) + (h : ℂ) * (p.1 - (m : ℂ) - 1 / 2)
  have ht_re' : |t₀ + h * (p.1.re - 1 / 2)| < 3 / 2 := by
    simpa [Complex.add_re, Complex.mul_re, Complex.sub_re] using ht_re
  have htred_re : t_red.re = t₀ + h * (p.1.re - (m : ℝ) - 1 / 2) := by
    simp [t_red, Complex.add_re, Complex.mul_re, Complex.sub_re]
  have htred_im : |t_red.im| < ρ₂_s := by
    have heq : t_red.im = h * p.1.im := by simp [t_red, Complex.mul_im, Complex.sub_im]
    rw [heq, abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀' hh0).mp hx_im
  have hm_lo : (m : ℝ) ≤ p.1.re := Int.floor_le p.1.re
  have hm_hi : p.1.re < (m : ℝ) + 1 := Int.lt_floor_add_one p.1.re
  have htred_bd : |t_red.re| < 3 / 4 := by
    rw [htred_re, abs_lt]; constructor <;> nlinarith [(abs_lt.mp ht₀).1, (abs_lt.mp ht₀).2]
  have hshift_eq : t_red + ((m : ℝ) * h : ℂ) = (t₀ : ℂ) + (h : ℂ) * (p.1 - 1 / 2) := by
    dsimp only [t_red]; push_cast; ring
  have hS_shift : S ((t₀ : ℂ) + (h : ℂ) * (p.1 - 1 / 2), (b_k : ℂ) * p.2) =
      ((S (t_red, (b_k : ℂ) * p.2)).1 + ((m : ℝ) * h : ℂ), (S (t_red, (b_k : ℂ) * p.2)).2) := by
    rw [← hshift_eq]
    rcases le_or_gt (0 : ℤ) m with hm_nn | hm_neg
    · set n : ℕ := m.toNat
      have hm_eq : m = (n : ℤ) := by omega
      rw [hm_eq]
      have hind : ∀ j : ℕ, j ≤ n →
          S (t_red + ((j : ℝ) * h : ℂ), (b_k : ℂ) * p.2) =
            ((S (t_red, (b_k : ℂ) * p.2)).1 + ((j : ℝ) * h : ℂ), (S (t_red, (b_k : ℂ) * p.2)).2) := by
        intro j; induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hjn
          have hjn' : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
          have hj_re : |(t_red + ((j : ℝ) * h : ℂ)).re| < 2 := by
            have h1 : (t_red + ((j : ℝ) * h : ℂ)).re = t_red.re + (j : ℝ) * h := by simp
            have hnh : t_red.re + (n : ℝ) * h = t₀ + h * (p.1.re - 1 / 2) := by
              rw [htred_re, hm_eq]; push_cast; ring
            rw [h1, abs_lt]
            constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j, (abs_lt.mp htred_bd).1, (abs_lt.mp ht_re').2]
          have hj_im : |(t_red + ((j : ℝ) * h : ℂ)).im| < ρ₂_s := by
            simpa using htred_im
          have hsh : (S (t_red + ((j : ℝ) * h : ℂ) + (h : ℂ), (b_k : ℂ) * p.2)).1 =
                (S (t_red + ((j : ℝ) * h : ℂ), (b_k : ℂ) * p.2)).1 + (h : ℂ) ∧
              (S (t_red + ((j : ℝ) * h : ℂ) + (h : ℂ), (b_k : ℂ) * p.2)).2 =
                (S (t_red + ((j : ℝ) * h : ℂ), (b_k : ℂ) * p.2)).2 :=
            flightMap_shift_h loc hK0 hKK hh14 hsgn (p := (t_red + ((j : ℝ) * h : ℂ), (b_k : ℂ) * p.2))
              hj_re hj_im hw_bd
          have harg : t_red + ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ)) = (t_red + ((j : ℝ) * h : ℂ)) + (h : ℂ) := by
            push_cast; ring
          rw [show (((j + 1 : ℕ) : ℝ) * h : ℂ) = ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ)) by push_cast; rfl, harg]
          refine Prod.ext ?_ ?_
          · rw [hsh.1, ih (Nat.le_of_succ_le hjn)]; push_cast; ring
          · rw [hsh.2, ih (Nat.le_of_succ_le hjn)]
      simpa using hind n (le_refl n)
    · set n : ℕ := (-m).toNat
      have hm_eq : m = -(n : ℤ) := by omega
      rw [hm_eq]
      have hind : ∀ j : ℕ, j ≤ n →
          S (t_red - ((j : ℝ) * h : ℂ), (b_k : ℂ) * p.2) =
            ((S (t_red, (b_k : ℂ) * p.2)).1 - ((j : ℝ) * h : ℂ), (S (t_red, (b_k : ℂ) * p.2)).2) := by
        intro j; induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hjn
          have hjn' : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
          have hj_re : |(t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ)).re| < 2 := by
            have h1 : (t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ)).re = t_red.re - ((j : ℝ) + 1) * h := by
              simp [Nat.cast_add]
            have hnh : t_red.re - (n : ℝ) * h = t₀ + h * (p.1.re - 1 / 2) := by
              rw [htred_re, hm_eq]; push_cast; ring
            rw [h1, abs_lt]
            constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j, (abs_lt.mp htred_bd).2, (abs_lt.mp ht_re').1]
          have hj_im : |(t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ)).im| < ρ₂_s := by
            simpa using htred_im
          have hsh : (S (t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) + (h : ℂ), (b_k : ℂ) * p.2)).1 =
                (S (t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ), (b_k : ℂ) * p.2)).1 + (h : ℂ) ∧
              (S (t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) + (h : ℂ), (b_k : ℂ) * p.2)).2 =
                (S (t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ), (b_k : ℂ) * p.2)).2 :=
            flightMap_shift_h loc hK0 hKK hh14 hsgn
              (p := (t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ), (b_k : ℂ) * p.2)) hj_re hj_im hw_bd
          have harg : t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) + (h : ℂ) = t_red - ((j : ℝ) * h : ℂ) := by
            push_cast; ring
          rw [harg] at hsh
          have ihj := ih (Nat.le_of_succ_le hjn)
          have hcast_j : t_red - (((j + 1 : ℕ) : ℝ) * h : ℂ) = t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hcast_j]
          refine Prod.ext ?_ ?_
          · have h1 : (S (t_red - ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ), (b_k : ℂ) * p.2)).1 =
                (S (t_red - ((j : ℝ) * h : ℂ), (b_k : ℂ) * p.2)).1 - (h : ℂ) := by linear_combination -hsh.1
            rw [h1, ihj]; push_cast; ring
          · rw [← hsh.2, ihj]
      have hneg : t_red + (((-(n : ℤ) : ℤ) : ℝ) * h : ℂ) = t_red - ((n : ℝ) * h : ℂ) := by push_cast; ring
      rw [hneg, hind n (le_refl n)]
      refine Prod.ext ?_ rfl; push_cast; ring
  unfold kickMap; dsimp only
  change ((m : ℂ) + ((S (t_red, (b_k : ℂ) * p.2)).1 + (t₀ : ℂ)) / (h : ℂ) + 1 / 2,
      (S (t_red, (b_k : ℂ) * p.2)).2 / (b_k : ℂ)) = _
  rw [hS_shift]
  refine Prod.ext ?_ rfl
  push_cast; field_simp [hh_ne]; ring

private lemma jacMat_diag_affine (a b c d : ℂ) (p : ℂ × ℂ) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => (a + b * q.1, c + d * q.2)) p ∧
    (jacMat (fun q : ℂ × ℂ => (a + b * q.1, c + d * q.2)) p).det = b * d := by
  have ha : HasFDerivAt (fun q : ℂ × ℂ => a + b * q.1) (b • ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
    ((hasFDerivAt_fst (𝕜 := ℂ)).const_mul b).const_add a
  have hb : HasFDerivAt (fun q : ℂ × ℂ => c + d * q.2) (d • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
    ((hasFDerivAt_snd (𝕜 := ℂ)).const_mul d).const_add c
  have h1 := ha.prodMk hb
  refine ⟨h1.differentiableAt, ?_⟩
  rw [jacMat, h1.fderiv, Matrix.det_fin_two]; simp

/-- Holomorphy, unit Jacobian determinant `det D(kickMap) = 1`, and real-axis invariance of
`kickMap` on the entire infinite strip `{|Im x| < ρ₂_s / h, ‖b_k * w‖ < r_E}`. -/
theorem kickMap_diff_det_real {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K sgn b_k : ℝ}
    (hK0 : 0 < K) (hKK : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hsgn : sgn = 1 ∨ sgn = -1) (ht₀ : |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 2)
    (hb_ne : b_k ≠ 0) {p : ℂ × ℂ}
    (hx_im : |p.1.im| < ρ₂_s / Splitting.R01.hSaddle K)
    (hw_bd : ‖(b_k : ℂ) * p.2‖ < loc.r_E) :
    DifferentiableAt ℂ (kickMap pack ρ₂_s loc K sgn b_k) p ∧
    (jacMat (kickMap pack ρ₂_s loc K sgn b_k) p).det = 1 ∧
    (p.1.im = 0 → p.2.im = 0 →
      (kickMap pack ρ₂_s loc K sgn b_k p).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K sgn b_k p).2.im = 0) := by
  have hKK₀ : K ≤ pack.K₀ := hKK.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hh_ne : (Splitting.R01.hSaddle K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  have hb_cne : (b_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_ne
  set h := Splitting.R01.hSaddle K
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  set m₀ : ℤ := ⌊p.1.re⌋
  set L_in : ℂ × ℂ → ℂ × ℂ := fun q => ((t₀ : ℂ) + (h : ℂ) * (q.1 - (m₀ : ℂ) - 1 / 2), (b_k : ℂ) * q.2)
  set L_out : ℂ × ℂ → ℂ × ℂ := fun q => ((m₀ : ℂ) + (q.1 + (t₀ : ℂ)) / (h : ℂ) + 1 / 2, q.2 / (b_k : ℂ))
  have hm0_lo : (m₀ : ℝ) ≤ p.1.re := Int.floor_le p.1.re
  have hm0_hi : p.1.re < (m₀ : ℝ) + 1 := Int.lt_floor_add_one p.1.re
  have hev : kickMap pack ρ₂_s loc K sgn b_k =ᶠ[𝓝 p] L_out ∘ S ∘ L_in := by
    have hU : IsOpen {q : ℂ × ℂ | ((m₀ : ℝ) - 1 < q.1.re ∧ q.1.re < (m₀ : ℝ) + 2) ∧
        |q.1.im| < ρ₂_s / h ∧ ‖(b_k : ℂ) * q.2‖ < loc.r_E} := by
      rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
      refine IsOpen.inter (IsOpen.inter ?_ ?_) (IsOpen.inter ?_ ?_)
      · exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
      · exact isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const
      · exact isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const
      · exact isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_snd)) continuous_const
    have hp_mem : p ∈ {q : ℂ × ℂ | ((m₀ : ℝ) - 1 < q.1.re ∧ q.1.re < (m₀ : ℝ) + 2) ∧
        |q.1.im| < ρ₂_s / h ∧ ‖(b_k : ℂ) * q.2‖ < loc.r_E} :=
      ⟨⟨by linarith, by linarith⟩, hx_im, hw_bd⟩
    filter_upwards [hU.mem_nhds hp_mem] with q hq
    exact kickMap_eq_local loc hK0 hKK hh14 hsgn ht₀ m₀ hq.1.1 hq.1.2 hq.2.1 hq.2.2
  have hLin_re : |(L_in p).1.re| < 3 := by
    have h1 : (L_in p).1.re = t₀ + h * (p.1.re - (m₀ : ℝ) - 1 / 2) := by
      simp [L_in, Complex.add_re, Complex.mul_re, Complex.sub_re]
    rw [h1, abs_lt]; constructor <;> nlinarith [(abs_lt.mp ht₀).1, (abs_lt.mp ht₀).2]
  have hLin_im : |(L_in p).1.im| < ρ₂_s := by
    have h1 : (L_in p).1.im = h * p.1.im := by simp [L_in, Complex.mul_im, Complex.sub_im]
    rw [h1, abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀' hh0).mp hx_im
  have hS_loc := loc.hloc hK0 hKK sgn hsgn (L_in p) hLin_re hLin_im hw_bd
  have hS_diff : DifferentiableAt ℂ S (L_in p) := hS_loc.2.2.2.2.2.2.2.1
  have hS_det : (jacMat S (L_in p)).det = 1 := hS_loc.2.2.2.2.2.2.2.2.1
  have hLin_eq_aff : L_in = fun q : ℂ × ℂ => (((t₀ : ℂ) - (h : ℂ) * ((m₀ : ℂ) + 1 / 2)) + (h : ℂ) * q.1, (0 : ℂ) + (b_k : ℂ) * q.2) := by
    funext q; dsimp only [L_in]; ext <;> ring
  have hLout_eq_aff : L_out = fun q : ℂ × ℂ => (((m₀ : ℂ) + (t₀ : ℂ) / (h : ℂ) + 1 / 2) + (h : ℂ)⁻¹ * q.1, (0 : ℂ) + (b_k : ℂ)⁻¹ * q.2) := by
    funext q; dsimp only [L_out]; ext <;> (field_simp [hh_ne, hb_cne]; ring)
  have hLin_da := jacMat_diag_affine ((t₀ : ℂ) - (h : ℂ) * ((m₀ : ℂ) + 1 / 2)) (h : ℂ) 0 (b_k : ℂ) p
  have hLout_da := jacMat_diag_affine ((m₀ : ℂ) + (t₀ : ℂ) / (h : ℂ) + 1 / 2) (h : ℂ)⁻¹ 0 (b_k : ℂ)⁻¹ (S (L_in p))
  have hLin_diff : DifferentiableAt ℂ L_in p := hLin_eq_aff ▸ hLin_da.1
  have hLout_diff : DifferentiableAt ℂ L_out (S (L_in p)) := hLout_eq_aff ▸ hLout_da.1
  have hcomp_diff : DifferentiableAt ℂ (L_out ∘ S ∘ L_in) p :=
    hLout_diff.comp p (hS_diff.comp p hLin_diff)
  have hW_diff : DifferentiableAt ℂ (kickMap pack ρ₂_s loc K sgn b_k) p :=
    hcomp_diff.congr_of_eventuallyEq hev
  have hLin_jac : (jacMat L_in p).det = (h : ℂ) * (b_k : ℂ) := hLin_eq_aff ▸ hLin_da.2
  have hLout_jac : (jacMat L_out (S (L_in p))).det = ((h : ℂ) * (b_k : ℂ))⁻¹ := by
    rw [hLout_eq_aff, hLout_da.2, mul_inv]
  have hW_det : (jacMat (kickMap pack ρ₂_s loc K sgn b_k) p).det = 1 := by
    have hfd : fderiv ℂ (kickMap pack ρ₂_s loc K sgn b_k) p = fderiv ℂ (L_out ∘ S ∘ L_in) p := hev.fderiv_eq
    have hj : jacMat (kickMap pack ρ₂_s loc K sgn b_k) p = jacMat (L_out ∘ S ∘ L_in) p := by
      unfold jacMat; rw [hfd]
    rw [hj, jacMat_comp (g := L_out) (f := S ∘ L_in) hLout_diff (hS_diff.comp p hLin_diff),
      jacMat_comp (g := S) (f := L_in) hS_diff hLin_diff,
      Matrix.det_mul, Matrix.det_mul]
    dsimp only [Function.comp_apply]
    rw [hLout_jac, hS_det, hLin_jac, one_mul, inv_mul_cancel₀ (mul_ne_zero hh_ne hb_cne)]
  refine ⟨hW_diff, hW_det, fun hp1 hp2 => ?_⟩
  rw [hev.self_of_nhds]
  have hLin_r1 : (L_in p).1.im = 0 := by simp [L_in, hp1]
  have hLin_r2 : (L_in p).2.im = 0 := by simp [L_in, hp2]
  have hLin_eq : L_in p = (((L_in p).1.re : ℂ), ((L_in p).2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl (by simpa using hLin_r1)) (Complex.ext rfl (by simpa using hLin_r2))
  have hE_lt : |(L_in p).2.re| < loc.r_E := by
    have h1 := Complex.abs_re_le_norm (L_in p).2
    have h2 : ‖(L_in p).2‖ < loc.r_E := hw_bd
    linarith
  have hSr : (S (L_in p)).1.im = 0 ∧ (S (L_in p)).2.im = 0 := by
    rw [hLin_eq]; exact loc.hreal hK0 hKK sgn hsgn _ _ hLin_re hE_lt
  obtain ⟨hr1, hr2⟩ := hSr
  refine ⟨?_, ?_⟩
  · dsimp only [Function.comp_apply, L_out]
    simp [Complex.div_ofReal_im, hr1]
  · dsimp only [Function.comp_apply, L_out]
    simp [Complex.div_ofReal_im, hr2]

/-- Exact global reversibility `revDiag (kickMap (revDiag (kickMap p))) = p` whenever `p` and
`kickMap p` lie in the flight strip and the reduced departure output has `|Re T| < 3/2`. -/
theorem kickMap_rev {pack : SaddleChartsPack} {ρ₂_s : ℝ} (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) {K sgn b_k : ℝ}
    (hK0 : 0 < K) (hKK : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hsgn : sgn = 1 ∨ sgn = -1) (ht₀ : |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 2)
    (hb_ne : b_k ≠ 0) {p : ℂ × ℂ}
    (hx_im : |p.1.im| < ρ₂_s / Splitting.R01.hSaddle K)
    (hw_bd : ‖(b_k : ℂ) * p.2‖ < loc.r_E)
    (hT_re : |((flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
        ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) +
          (Splitting.R01.hSaddle K : ℂ) * (p.1 - (⌊p.1.re⌋ : ℂ) - 1 / 2),
         (b_k : ℂ) * p.2)).1).re| < 5 / 4)
    (hT_im : |((flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
        ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) +
          (Splitting.R01.hSaddle K : ℂ) * (p.1 - (⌊p.1.re⌋ : ℂ) - 1 / 2),
         (b_k : ℂ) * p.2)).1).im| < ρ₂_s)
    (hD_bd : ‖(flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
        ((symCrossingTime pack ρ₂_s loc K sgn : ℂ) +
          (Splitting.R01.hSaddle K : ℂ) * (p.1 - (⌊p.1.re⌋ : ℂ) - 1 / 2),
         (b_k : ℂ) * p.2)).2‖ < loc.r_E) :
    revDiag (kickMap pack ρ₂_s loc K sgn b_k (revDiag (kickMap pack ρ₂_s loc K sgn b_k p))) = p := by
  have hKK₀ : K ≤ pack.K₀ := hKK.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hh_ne : (Splitting.R01.hSaddle K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  have hb_cne : (b_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_ne
  set h := Splitting.R01.hSaddle K
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  set m : ℤ := ⌊p.1.re⌋
  set t_red : ℂ := (t₀ : ℂ) + (h : ℂ) * (p.1 - (m : ℂ) - 1 / 2)
  set out := S (t_red, (b_k : ℂ) * p.2)
  have hm_lo : (m : ℝ) ≤ p.1.re := Int.floor_le p.1.re
  have hm_hi : p.1.re < (m : ℝ) + 1 := Int.lt_floor_add_one p.1.re
  have htred_re : |t_red.re| < 3 := by
    have h1 : t_red.re = t₀ + h * (p.1.re - (m : ℝ) - 1 / 2) := by
      simp [t_red, Complex.add_re, Complex.mul_re, Complex.sub_re]
    rw [h1, abs_lt]; constructor <;> nlinarith [(abs_lt.mp ht₀).1, (abs_lt.mp ht₀).2]
  have htred_im : |t_red.im| < ρ₂_s := by
    have h1 : t_red.im = h * p.1.im := by simp [t_red, Complex.mul_im, Complex.sub_im]
    rw [h1, abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀' hh0).mp hx_im
  -- Shift `revDiag (kickMap p)` by `+m` so its first coordinate is `-(out.1 + t₀)/h - 1/2`
  set q : ℂ × ℂ := (-(out.1 + (t₀ : ℂ)) / (h : ℂ) - 1 / 2, out.2 / (b_k : ℂ))
  have hrev_eq : revDiag (kickMap pack ρ₂_s loc K sgn b_k p) = (q.1 + ((-m : ℤ) : ℂ), q.2) := by
    unfold revDiag kickMap; dsimp only [q]
    refine Prod.ext ?_ rfl; push_cast; ring
  rw [hrev_eq, kickMap_add_int]
  have hq_t : (t₀ : ℂ) + (h : ℂ) * (q.1 - 1 / 2) = -out.1 - (h : ℂ) := by
    dsimp only [q]; field_simp [hh_ne]; ring
  have hq_re : |((t₀ : ℂ) + (h : ℂ) * (q.1 - 1 / 2)).re| < 3 / 2 := by
    rw [hq_t]
    have h1 : (-out.1 - (h : ℂ)).re = -out.1.re - h := by simp
    rw [h1, abs_lt]; constructor <;> linarith [(abs_lt.mp hT_re).1, (abs_lt.mp hT_re).2]
  have hq_im : |q.1.im| < ρ₂_s / h := by
    have h1 : q.1.im = -out.1.im / h := by
      dsimp only [q]; simp [Complex.div_ofReal_im]
    rw [h1, abs_div, abs_neg, abs_of_pos hh0]
    exact div_lt_div_of_pos_right hT_im hh0
  have hq_w : ‖(b_k : ℂ) * q.2‖ < loc.r_E := by
    dsimp only [q]; rwa [mul_div_cancel₀ _ hb_cne]
  rw [kickMap_eq_unshifted loc hK0 hKK hh14 hsgn ht₀ hq_re hq_im hq_w, hq_t]
  have hbq2 : (b_k : ℂ) * q.2 = out.2 := mul_div_cancel₀ _ hb_cne
  rw [hbq2]
  -- Combine `flightMap_rev` (`S (-out.1, out.2) = (-t_red, b_k * p.2)`) and `flightMap_shift_h`
  have hS_rev : S (-out.1, out.2) = (-t_red, (b_k : ℂ) * p.2) :=
    flightMap_rev hρ_lt loc hK0 hKK hsgn htred_re htred_im hw_bd
  have hsh : (S (-out.1 - (h : ℂ) + (h : ℂ), out.2)).1 = (S (-out.1 - (h : ℂ), out.2)).1 + (h : ℂ) ∧
      (S (-out.1 - (h : ℂ) + (h : ℂ), out.2)).2 = (S (-out.1 - (h : ℂ), out.2)).2 :=
    flightMap_shift_h loc hK0 hKK hh14 hsgn (p := (-out.1 - (h : ℂ), out.2))
      (by have h1 : (-out.1 - (h : ℂ)).re = -out.1.re - h := by simp
          rw [h1, abs_lt]; constructor <;> linarith [(abs_lt.mp hT_re).1, (abs_lt.mp hT_re).2])
      (by simpa using hT_im) hD_bd
  rw [sub_add_cancel, hS_rev] at hsh
  have hS1 : (S (-out.1 - (h : ℂ), out.2)).1 = -t_red - (h : ℂ) := by linear_combination -hsh.1
  have hS2 : (S (-out.1 - (h : ℂ), out.2)).2 = (b_k : ℂ) * p.2 := hsh.2.symm
  unfold revDiag; dsimp only
  rw [hS1, hS2, mul_div_cancel_left₀ _ hb_cne]
  refine Prod.ext ?_ rfl
  dsimp only [t_red]
  change -((-(↑t₀ + ↑h * (p.1 - ↑m - 1 / 2)) - ↑h + ↑t₀) / ↑h + 1 / 2 + ↑(-m)) = p.1
  push_cast; field_simp [hh_ne]; ring

end SmallParameterStandardMap.ReturnGeom.R02
