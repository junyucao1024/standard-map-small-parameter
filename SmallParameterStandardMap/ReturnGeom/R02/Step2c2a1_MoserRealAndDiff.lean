module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c1c_SaddleMoserApply

@[expose] public section

/-!
# `R02` Stage 2c2a1: Realness and Fréchet Differentiability of the Moser Fixed Point

1. Proves `moser_fixedPoint_isReal`: when `P₁, P₂` have real coefficients (`IsRealS2`), the
   Moser fixed point `(U₁, U₂, zA)` has real coefficients (`IsRealS2 U₁ ∧ IsRealS2 U₂ ∧ IsRealS2 zA`),
   by elementary strong induction on total degree `N = p.1 + p.2`.
2. Proves explicit Fréchet differentiability `s2Eval_hasFDerivAt`, holomorphy of `s2Eval` and its
   coordinate derivatives `s2Eval_partials_spec` on `ball (0 : ℂ × ℂ) r` for
   any `HasS2Norm r c`, plus `iSeries1D_spec` for `IsISeries` series.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators

/-! ## 1. Realness of the Moser fixed point by degree induction -/

/-- All coefficients of total degree `≤ N` are real. -/
def IsRealS2UpTo (N : ℕ) (c : ℕ × ℕ → ℂ) : Prop :=
  ∀ p : ℕ × ℕ, p.1 + p.2 ≤ N → (c p).im = 0

private lemma mul_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a * b).im = 0 := by
  simp [Complex.mul_im, ha, hb]

private lemma sum_im_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, (f i).im = 0) :
    (∑ i ∈ s, f i).im = 0 := by
  rw [Complex.im_sum]; exact Finset.sum_eq_zero hf

private lemma isRealS2UpTo_s2One (N : ℕ) : IsRealS2UpTo N s2One := fun p _ => by
  unfold s2One; split_ifs <;> simp

private lemma isRealS2UpTo_mul_of_orders {d₁ d₂ N₁ N₂ N : ℕ} {a b : ℕ × ℕ → ℂ}
    (ho1 : HasOrderGe d₁ a) (ho2 : HasOrderGe d₂ b)
    (hr1 : IsRealS2UpTo N₁ a) (hr2 : IsRealS2UpTo N₂ b)
    (h1 : N ≤ N₁ + d₂) (h2 : N ≤ N₂ + d₁) :
    IsRealS2UpTo N (s2Mul a b) := by
  rintro ⟨m, n⟩ hmn
  unfold s2Mul
  refine sum_im_zero _ _ fun i hi => sum_im_zero _ _ fun j hj => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hlt1 : i + j < d₁
  · rw [ho1 (i, j) hlt1, zero_mul, Complex.zero_im]
  · by_cases hlt2 : (m - i) + (n - j) < d₂
    · rw [ho2 (m - i, n - j) hlt2, mul_zero, Complex.zero_im]
    · exact mul_im_zero (hr1 (i, j) (by omega)) (hr2 (m - i, n - j) (by omega))

private lemma isRealS2UpTo_pow_of_order1 {N : ℕ} {f : ℕ × ℕ → ℂ}
    (hof : HasOrderGe 1 f) (hrf : IsRealS2UpTo N f) :
    ∀ k : ℕ, 1 ≤ k → IsRealS2UpTo (N + k - 1) (s2Pow f k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : s2Pow f 1 = f := by funext p; simp [s2Pow, s2Mul_one_left]
      rw [h1]; exact fun p hp => hrf p (by omega)
    | succ k' =>
      have ih' := ih (by omega)
      change IsRealS2UpTo (N + (k' + 1 + 1) - 1) (s2Mul (s2Pow f (k' + 1)) f)
      exact isRealS2UpTo_mul_of_orders (hasOrderGe_one_pow hof (k' + 1)) hof ih' hrf (by omega) (by omega)

private lemma isRealS2UpTo_comp2_order2 {N : ℕ} {P f g : ℕ × ℕ → ℂ}
    (hP : IsRealS2 P) (hoP : HasOrderGe 2 P)
    (hof : HasOrderGe 1 f) (hog : HasOrderGe 1 g)
    (hrf : IsRealS2UpTo N f) (hrg : IsRealS2UpTo N g) :
    IsRealS2UpTo (N + 1) (s2Comp2 P f g) := by
  intro p hp
  unfold s2Comp2
  let S : Finset (ℕ × ℕ) := Finset.range (p.1 + p.2 + 1) ×ˢ Finset.range (p.1 + p.2 + 1)
  have hzero : ∀ q : ℕ × ℕ, q ∉ S → P q * s2Mul (s2Pow f q.1) (s2Pow g q.2) p = 0 := by
    intro q hq
    have hgt : p.1 + p.2 < q.1 + q.2 := by
      simp only [S, Finset.mem_product, Finset.mem_range] at hq; omega
    rw [hasOrderGe_mul (hasOrderGe_one_pow hof q.1) (hasOrderGe_one_pow hog q.2) p hgt, mul_zero]
  rw [tsum_eq_sum hzero]
  refine sum_im_zero S _ fun q _ => ?_
  by_cases hq2 : q.1 + q.2 < 2
  · rw [hoP q hq2, zero_mul, Complex.zero_im]
  · refine mul_im_zero (hP q) ?_
    rcases q with ⟨a, b⟩
    dsimp only at hq2 ⊢
    cases a with
    | zero =>
      rw [s2Pow, s2Mul_one_left]
      exact isRealS2UpTo_pow_of_order1 hog hrg b (by omega) p (by omega)
    | succ a' =>
      cases b with
      | zero =>
        rw [s2Pow, s2Mul_one_right]
        exact isRealS2UpTo_pow_of_order1 hof hrf (a' + 1) (by omega) p (by omega)
      | succ b' =>
        exact isRealS2UpTo_mul_of_orders (hasOrderGe_one_pow hof (a' + 1)) (hasOrderGe_one_pow hog (b' + 1))
          (isRealS2UpTo_pow_of_order1 hof hrf (a' + 1) (by omega))
          (isRealS2UpTo_pow_of_order1 hog hrg (b' + 1) (by omega)) (by omega) (by omega) p hp

private lemma isRealS2UpTo_comp1 {N : ℕ} {α : ℕ → ℂ} {g : ℕ × ℕ → ℂ}
    (hα : ∀ k, (α k).im = 0) (hog : HasOrderGe 1 g) (hrg : IsRealS2UpTo N g) :
    IsRealS2UpTo N (s2Comp1 α g) := by
  intro p hp
  unfold s2Comp1
  have hzero : ∀ k : ℕ, k ∉ Finset.range (p.1 + p.2 + 1) → α k * s2Pow g k p = 0 := by
    intro k hk
    rw [hasOrderGe_one_pow hog k p (by simp only [Finset.mem_range] at hk; omega), mul_zero]
  rw [tsum_eq_sum hzero]
  refine sum_im_zero _ _ fun k _ => mul_im_zero (hα k) ?_
  cases k with
  | zero => exact isRealS2UpTo_s2One N p hp
  | succ k' => exact isRealS2UpTo_pow_of_order1 hog hrg (k' + 1) (by omega) p (by omega)

private lemma logShiftCoeff_im_zero (h : ℝ) (k : ℕ) : (logShiftCoeff h k).im = 0 := by
  cases k with
  | zero => simp [logShiftCoeff]
  | succ k =>
    dsimp only [logShiftCoeff]
    have hreal : ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * ((h : ℂ) ^ k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (h : ℂ))) =
        ((((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) * (h ^ k * Real.exp (-((k + 1 : ℕ) : ℝ) * h)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.ofReal_im]

private lemma moserMultCoeff_im_zero {h : ℝ} {l δ : ℤ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) (k : ℕ) : (moserMultCoeff h l δ k).im = 0 := by
  have hdiff : DifferentiableOn ℂ (moserMult h l δ) (ball (0 : ℂ) (1 / 4)) := fun z hz => by
    have hnorm : ‖z‖ ≤ 1 / 4 := (mem_ball_zero_iff.mp hz).le
    have hne0 : moserDenom h l δ z ≠ 0 := by
      intro h0
      have hge := moserDenom_norm_ge hh0 hh1 hδ hne hnorm
      rw [h0, norm_zero] at hge; linarith
    have hd : DifferentiableAt ℂ (moserDenom h l δ) z :=
      ((Complex.differentiable_exp.comp ((differentiable_const _).mul ((differentiable_const 1).add differentiable_id))).sub
        (differentiable_const _)).differentiableAt
    exact ((differentiableAt_const (h : ℂ)).div hd hne0).differentiableWithinAt
  have hreal : ∀ x : ℝ, |x| < 1 / 4 → (moserMult h l δ (x : ℂ)).im = 0 := fun x _ => by
    unfold moserMult moserDenom
    have hre : (h : ℂ) / (Complex.exp ((h : ℂ) * (l : ℂ) * (1 + (x : ℂ))) - Complex.exp ((h : ℂ) * (δ : ℂ))) =
        ((h / (Real.exp (h * (l : ℝ) * (1 + x)) - Real.exp (h * (δ : ℝ))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hre, Complex.ofReal_im]
  have hd_im := iteratedDeriv_real_im_on_ball hdiff hreal k 0 (by norm_num)
  unfold moserMultCoeff
  have hre_id : iteratedDeriv k (moserMult h l δ) 0 = ((iteratedDeriv k (moserMult h l δ) 0).re : ℂ) :=
    Complex.ext rfl hd_im
  have hrew : iteratedDeriv k (moserMult h l δ) 0 / (k.factorial : ℂ) =
      (((iteratedDeriv k (moserMult h l δ) 0).re / (k.factorial : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, ← hre_id]
  rw [hrew, Complex.ofReal_im]

/-- Any Moser fixed point `(U₁, U₂, zA)` for real perturbations `(P₁, P₂)` has real Taylor coefficients. -/
theorem moser_fixedPoint_isReal {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {P₁ P₂ U₁ U₂ zA : ℕ × ℕ → ℂ}
    (hoP1 : HasOrderGe 2 P₁) (hoP2 : HasOrderGe 2 P₂)
    (hrP1 : IsRealS2 P₁) (hrP2 : IsRealS2 P₂)
    (hoU1 : HasOrderGe 2 U₁) (hoU2 : HasOrderGe 2 U₂)
    (hfix : (U₁, U₂) = moserUpdate h P₁ P₂ (U₁, U₂))
    (hzA_eq : zA = moserZA h P₁ (U₁, U₂)) :
    IsRealS2 U₁ ∧ IsRealS2 U₂ ∧ IsRealS2 zA := by
  have ho_u : HasOrderGe 1 (s2U + U₁) := fun p hp => by
    rcases p with ⟨m, n⟩; dsimp only at hp
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [s2U, hoU1 (0, 0) (by norm_num)]
  have ho_v : HasOrderGe 1 (s2V + U₂) := fun p hp => by
    rcases p with ⟨m, n⟩; dsimp only at hp
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [s2V, hoU2 (0, 0) (by norm_num)]
  set Q₁ := s2Comp2 P₁ (s2U + U₁) (s2V + U₂)
  set Q₂ := s2Comp2 P₂ (s2U + U₁) (s2V + U₂)
  have hoQ1 : HasOrderGe 2 Q₁ := hasOrderGe_comp2 hoP1 ho_u ho_v
  have hoQ2 : HasOrderGe 2 Q₂ := hasOrderGe_comp2 hoP2 ho_u ho_v
  have hoDiv : HasOrderGe 1 (s2DivU Q₁) := fun p hp => by
    rcases p with ⟨m, n⟩; dsimp only at hp
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [s2DivU, hoQ1 (1, 0) (by norm_num)]
  have hstep_zA : ∀ N : ℕ, IsRealS2UpTo N U₁ → IsRealS2UpTo N U₂ →
      IsRealS2UpTo (N + 1) Q₁ ∧ IsRealS2UpTo (N + 1) Q₂ ∧ IsRealS2UpTo N zA := fun N hr1 hr2 => by
    have hru : IsRealS2UpTo N (s2U + U₁) := fun p hp => by
      dsimp only [Pi.add_apply]; rw [Complex.add_im, hr1 p hp, add_zero]
      unfold s2U; split_ifs <;> simp
    have hrv : IsRealS2UpTo N (s2V + U₂) := fun p hp => by
      dsimp only [Pi.add_apply]; rw [Complex.add_im, hr2 p hp, add_zero]
      unfold s2V; split_ifs <;> simp
    have hrQ1 : IsRealS2UpTo (N + 1) Q₁ := isRealS2UpTo_comp2_order2 hrP1 hoP1 ho_u ho_v hru hrv
    have hrQ2 : IsRealS2UpTo (N + 1) Q₂ := isRealS2UpTo_comp2_order2 hrP2 hoP2 ho_u ho_v hru hrv
    have hrDiv : IsRealS2UpTo N (s2DivU Q₁) := fun p hp => by
      unfold s2DivU; split_ifs with h
      · exact hrQ1 (p.1 + 1, p.2) (by dsimp; omega)
      · simp
    have hrzA : IsRealS2UpTo N zA := by
      rw [hzA_eq]; exact isRealS2UpTo_comp1 (logShiftCoeff_im_zero h) hoDiv hrDiv
    exact ⟨hrQ1, hrQ2, hrzA⟩
  have hind : ∀ N : ℕ, IsRealS2UpTo N U₁ ∧ IsRealS2UpTo N U₂ := by
    intro N; induction N with
    | zero =>
      exact ⟨fun p hp => by rw [hoU1 p (by omega), Complex.zero_im],
             fun p hp => by rw [hoU2 p (by omega), Complex.zero_im]⟩
    | succ N ih =>
      obtain ⟨hrQ1, hrQ2, hrzA⟩ := hstep_zA N ih.1 ih.2
      have ho_zA : HasOrderGe 1 zA := fun p hp => by
        rcases p with ⟨m, n⟩; dsimp only at hp
        obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
        rw [hzA_eq]; unfold moserZA s2Comp1
        have hzero : ∀ k : ℕ, logShiftCoeff h k * s2Pow (s2DivU Q₁) k (0, 0) = 0 := fun k => by
          cases k with
          | zero => simp [logShiftCoeff]
          | succ k => rw [hasOrderGe_one_pow hoDiv (k + 1) (0, 0) (by norm_num), mul_zero]
        change (∑' k : ℕ, logShiftCoeff h k * s2Pow (s2DivU Q₁) k (0, 0)) = 0
        simp_rw [hzero, tsum_zero]
      have hcomp_real : ∀ {δ : ℤ} {Q : ℕ × ℕ → ℂ}, (δ = 1 ∨ δ = -1) →
          HasOrderGe 2 Q → IsRealS2UpTo (N + 1) Q → IsRealS2UpTo (N + 1) (moserCompUpdate h δ zA Q) := by
        intro δ Q hδ hoQ hrQ p hp
        dsimp only [moserCompUpdate]
        split_ifs with hld
        · simp
        · have hrm := isRealS2UpTo_comp1 (moserMultCoeff_im_zero hh0 hh1 hδ hld) ho_zA hrzA
          have hrg : IsRealS2UpTo (N + 1) (s2Group ((p.1 : ℤ) - (p.2 : ℤ)) Q) := fun q hq => by
            unfold s2Group; split_ifs <;> [exact hrQ q hq; exact Complex.zero_im]
          have hog : HasOrderGe 2 (s2Group ((p.1 : ℤ) - (p.2 : ℤ)) Q) := fun q hq => by
            unfold s2Group; split_ifs <;> [exact hoQ q hq; rfl]
          exact isRealS2UpTo_mul_of_orders (fun _ h => by omega : HasOrderGe 0 _) hog hrm hrg (by omega) (by omega) p hp
      have h1 : U₁ = moserCompUpdate h 1 zA Q₁ := by rw [hzA_eq]; exact congrArg Prod.fst hfix
      have h2 : U₂ = moserCompUpdate h (-1) zA Q₂ := by rw [hzA_eq]; exact congrArg Prod.snd hfix
      exact ⟨by rw [h1]; exact hcomp_real (Or.inl rfl) hoQ1 hrQ1,
             by rw [h2]; exact hcomp_real (Or.inr rfl) hoQ2 hrQ2⟩
  refine ⟨fun p => (hind (p.1 + p.2)).1 p le_rfl, fun p => (hind (p.1 + p.2)).2 p le_rfl, fun p => ?_⟩
  exact (hstep_zA (p.1 + p.2) (hind _).1 (hind _).2).2.2 p le_rfl

/-! ## 2. Fréchet differentiability of `s2Eval` and 1D `iSeries1D` -/

private lemma norm_pow_sub_le {a h : ℂ} {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ ≤ R) (hah : ‖a + h‖ ≤ R) :
    ∀ m : ℕ, ‖(a + h) ^ m - a ^ m‖ ≤ (m : ℝ) * R ^ (m - 1) * ‖h‖ := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    have hrew : (a + h) ^ (m + 1) - a ^ (m + 1) = (a + h) * ((a + h) ^ m - a ^ m) + h * a ^ m := by
      rw [pow_succ', pow_succ']; ring
    rw [hrew]
    have htri := norm_add_le ((a + h) * ((a + h) ^ m - a ^ m)) (h * a ^ m)
    rw [norm_mul, norm_mul, norm_pow] at htri
    cases m with
    | zero => simp
    | succ m' =>
      have h1 : ‖a + h‖ * ‖(a + h) ^ (m' + 1) - a ^ (m' + 1)‖ ≤ ((m' + 1 : ℕ) : ℝ) * R ^ (m' + 1) * ‖h‖ := by
        calc _ ≤ R * (((m' + 1 : ℕ) : ℝ) * R ^ m' * ‖h‖) :=
              mul_le_mul hah ih (norm_nonneg _) hR
          _ = ((m' + 1 : ℕ) : ℝ) * (R * R ^ m') * ‖h‖ := by ring
          _ = ((m' + 1 : ℕ) : ℝ) * R ^ (m' + 1) * ‖h‖ := by rw [pow_succ']
      have h2 : ‖h‖ * ‖a‖ ^ (m' + 1) ≤ R ^ (m' + 1) * ‖h‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha _) (norm_nonneg _)
      have hcast : ((m' + 1 + 1 : ℕ) : ℝ) * R ^ (m' + 1) * ‖h‖ =
          ((m' + 1 : ℕ) : ℝ) * R ^ (m' + 1) * ‖h‖ + R ^ (m' + 1) * ‖h‖ := by push_cast; ring
      rw [Nat.add_sub_cancel]
      linarith

private lemma norm_pow_taylor2_le {a h : ℂ} {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ ≤ R) (hah : ‖a + h‖ ≤ R) :
    ∀ m : ℕ, ‖(a + h) ^ m - a ^ m - (m : ℂ) * a ^ (m - 1) * h‖ ≤ (m : ℝ) ^ 2 * R ^ (m - 2) * ‖h‖ ^ 2 := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [show m' + 1 + 1 - 1 = m' + 1 by omega, show m' + 1 + 1 - 2 = m' by omega]
      have hrew : (a + h) ^ (m' + 1 + 1) - a ^ (m' + 1 + 1) - ((m' + 1 + 1 : ℕ) : ℂ) * a ^ (m' + 1) * h =
          a * ((a + h) ^ (m' + 1) - a ^ (m' + 1) - ((m' + 1 : ℕ) : ℂ) * a ^ m' * h) +
          h * ((a + h) ^ (m' + 1) - a ^ (m' + 1)) := by
        push_cast; rw [pow_succ', pow_succ', pow_succ' a m']; ring
      rw [hrew]
      have htri := norm_add_le
        (a * ((a + h) ^ (m' + 1) - a ^ (m' + 1) - ((m' + 1 : ℕ) : ℂ) * a ^ m' * h))
        (h * ((a + h) ^ (m' + 1) - a ^ (m' + 1)))
      rw [norm_mul, norm_mul] at htri
      have h2 : ‖h‖ * ‖(a + h) ^ (m' + 1) - a ^ (m' + 1)‖ ≤ ((m' + 1 : ℕ) : ℝ) * R ^ m' * ‖h‖ ^ 2 := by
        calc _ ≤ ‖h‖ * (((m' + 1 : ℕ) : ℝ) * R ^ m' * ‖h‖) :=
              mul_le_mul_of_nonneg_left (norm_pow_sub_le hR ha hah (m' + 1)) (norm_nonneg _)
          _ = ((m' + 1 : ℕ) : ℝ) * R ^ m' * ‖h‖ ^ 2 := by ring
      cases m' with
      | zero =>
        simp only [Nat.reduceAdd, Nat.zero_add, pow_zero, mul_one, Nat.cast_ofNat] at htri h2 ⊢
        have h0 : (a + h) ^ 1 - a ^ 1 - 1 * h = 0 := by ring
        rw [Nat.cast_one, h0, norm_zero, mul_zero, zero_add] at htri
        rw [Nat.cast_one, h0]
        norm_num at h2 ⊢; nlinarith
      | succ m'' =>
        have h1 : ‖a‖ * ‖(a + h) ^ (m'' + 2) - a ^ (m'' + 2) - ((m'' + 2 : ℕ) : ℂ) * a ^ (m'' + 1) * h‖ ≤
            ((m'' + 2 : ℕ) : ℝ) ^ 2 * R ^ (m'' + 1) * ‖h‖ ^ 2 := by
          calc _ ≤ R * (((m'' + 2 : ℕ) : ℝ) ^ 2 * R ^ m'' * ‖h‖ ^ 2) :=
                mul_le_mul ha ih (norm_nonneg _) hR
            _ = ((m'' + 2 : ℕ) : ℝ) ^ 2 * (R * R ^ m'') * ‖h‖ ^ 2 := by ring
            _ = ((m'' + 2 : ℕ) : ℝ) ^ 2 * R ^ (m'' + 1) * ‖h‖ ^ 2 := by rw [pow_succ' R m'']
        have hle : ((m'' + 2 : ℕ) : ℝ) ^ 2 + ((m'' + 2 : ℕ) : ℝ) ≤ ((m'' + 3 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        have hcomb : ((m'' + 2 : ℕ) : ℝ) ^ 2 * R ^ (m'' + 1) * ‖h‖ ^ 2 +
            ((m'' + 2 : ℕ) : ℝ) * R ^ (m'' + 1) * ‖h‖ ^ 2 ≤
            ((m'' + 3 : ℕ) : ℝ) ^ 2 * R ^ (m'' + 1) * ‖h‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hle (mul_nonneg (pow_nonneg hR (m'' + 1)) (sq_nonneg ‖h‖))
          linarith
        linarith

private lemma nat_sq_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ 2 * q ^ n ≤ C := by
  have hpos : 0 < 1 - q := by linarith
  refine ⟨6 / (1 - q) ^ 2 + 1, by positivity, fun n => ?_⟩
  cases n with
  | zero => simp; positivity
  | succ n =>
    have hpow_le : ∀ m : ℕ, ((m : ℝ) * (1 - q)) * q ^ m ≤ 1 := fun m => by
      cases m with
      | zero => simp
      | succ m =>
        have hgeo : ∑ j ∈ Finset.range (m + 1), q ^ j ≤ 1 / (1 - q) := by
          rw [geom_sum_eq hq1.ne]
          have hrew : (q ^ (m + 1) - 1) / (q - 1) = (1 - q ^ (m + 1)) / (1 - q) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [hrew]; exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (m + 1)]) hpos.le
        have hterm : ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) ≤ ∑ j ∈ Finset.range (m + 1), q ^ j := by
          calc _ = ∑ _j ∈ Finset.range (m + 1), q ^ (m + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Finset.range (m + 1), q ^ j := Finset.sum_le_sum fun j hj =>
                pow_le_pow_of_le_one hq0 hq1.le (Nat.le_of_lt (Finset.mem_range.mp hj))
        have h1 := (le_div_iff₀ hpos).mp (hterm.trans hgeo)
        linarith
    have hbin : (1 - q) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * q ^ (n + 1)) ≤ 6 := by
      by_cases hn : n = 0
      · subst hn; simp; nlinarith [sq_nonneg (1 - q)]
      · let a : ℕ := (n + 1) / 2
        let b : ℕ := (n + 1) - a
        have hab : a + b = n + 1 := Nat.add_sub_cancel' (Nat.div_le_self _ _)
        have ha_ge : ((n + 1 : ℕ) : ℝ) ≤ 3 * (a : ℝ) := by
          have : n + 1 ≤ 3 * a := by omega
          exact_mod_cast this
        have hb_ge : ((n + 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
          have : n + 1 ≤ 2 * b := by omega
          exact_mod_cast this
        have hprod : ((a : ℝ) * (1 - q) * q ^ a) * ((b : ℝ) * (1 - q) * q ^ b) ≤ 1 :=
          (mul_le_mul (hpow_le a) (hpow_le b) (by positivity) (by norm_num)).trans_eq (mul_one 1)
        have hqab : q ^ a * q ^ b = q ^ (n + 1) := by rw [← pow_add, hab]
        have hmul_ab : (1 - q) ^ 2 * ((a : ℝ) * (b : ℝ) * q ^ (n + 1)) ≤ 1 := by
          calc _ = ((a : ℝ) * (1 - q) * q ^ a) * ((b : ℝ) * (1 - q) * q ^ b) := by rw [← hqab]; ring
            _ ≤ 1 := hprod
        have hle_ab : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 6 * ((a : ℝ) * (b : ℝ)) := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg (1 - q)) (pow_nonneg hq0 (n + 1))]
    have hhalf : ((n + 1 : ℕ) : ℝ) ^ 2 * q ^ (n + 1) ≤ 6 / (1 - q) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hpos)).mpr (by linarith)
    linarith

private lemma s2Eval_taylor2_term_bound {R : ℝ} (hR_pos : 0 < R) {z₀ h : ℂ × ℂ}
    (hz1 : ‖z₀.1‖ ≤ R) (hz2 : ‖z₀.2‖ ≤ R) (hzh1 : ‖z₀.1 + h.1‖ ≤ R) (hzh2 : ‖z₀.2 + h.2‖ ≤ R)
    (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :
    ‖c p * ((z₀.1 + h.1) ^ p.1 * (z₀.2 + h.2) ^ p.2 - z₀.1 ^ p.1 * z₀.2 ^ p.2 -
      (p.1 : ℂ) * z₀.1 ^ (p.1 - 1) * z₀.2 ^ p.2 * h.1 -
      (p.2 : ℂ) * z₀.1 ^ p.1 * z₀.2 ^ (p.2 - 1) * h.2)‖ ≤
    (3 * ‖h‖ ^ 2 / R ^ 2) * (((p.1 + p.2 : ℕ) : ℝ) ^ 2 * ‖c p‖ * R ^ (p.1 + p.2)) := by
  rcases p with ⟨m, n⟩
  by_cases hmn2 : m + n < 2
  · have h0 : (z₀.1 + h.1) ^ m * (z₀.2 + h.2) ^ n - z₀.1 ^ m * z₀.2 ^ n -
        (m : ℂ) * z₀.1 ^ (m - 1) * z₀.2 ^ n * h.1 -
        (n : ℂ) * z₀.1 ^ m * z₀.2 ^ (n - 1) * h.2 = 0 := by
      have hm : m < 2 := by omega
      have hn : n < 2 := by omega
      interval_cases m <;> interval_cases n <;> (try omega) <;> simp
    rw [h0, mul_zero, norm_zero]; positivity
  · have hsplit : (z₀.1 + h.1) ^ m * (z₀.2 + h.2) ^ n - z₀.1 ^ m * z₀.2 ^ n -
        (m : ℂ) * z₀.1 ^ (m - 1) * z₀.2 ^ n * h.1 -
        (n : ℂ) * z₀.1 ^ m * z₀.2 ^ (n - 1) * h.2 =
        ((z₀.1 + h.1) ^ m - z₀.1 ^ m - (m : ℂ) * z₀.1 ^ (m - 1) * h.1) * (z₀.2 + h.2) ^ n +
        (m : ℂ) * z₀.1 ^ (m - 1) * h.1 * ((z₀.2 + h.2) ^ n - z₀.2 ^ n) +
        z₀.1 ^ m * ((z₀.2 + h.2) ^ n - z₀.2 ^ n - (n : ℂ) * z₀.2 ^ (n - 1) * h.2) := by ring
    rw [norm_mul, hsplit]
    have hh1 : ‖h.1‖ ≤ ‖h‖ := le_max_left _ _
    have hh2 : ‖h.2‖ ≤ ‖h‖ := le_max_right _ _
    have t1 : ‖((z₀.1 + h.1) ^ m - z₀.1 ^ m - (m : ℂ) * z₀.1 ^ (m - 1) * h.1) * (z₀.2 + h.2) ^ n‖ ≤
        (m : ℝ) ^ 2 * R ^ (m + n - 2) * ‖h‖ ^ 2 := by
      cases m with
      | zero => simp
      | succ m' =>
        cases m' with
        | zero =>
          have : (z₀.1 + h.1) ^ 1 - z₀.1 ^ 1 - ((1 : ℕ) : ℂ) * z₀.1 ^ (1 - 1) * h.1 = 0 := by simp
          rw [this, zero_mul, norm_zero]; positivity
        | succ m'' =>
          rw [norm_mul, norm_pow]
          have ha := norm_pow_taylor2_le hR_pos.le hz1 hzh1 (m'' + 2)
          have hb : ‖z₀.2 + h.2‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg _) hzh2 n
          have hc' : ‖h.1‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh1 2
          have hexp : m'' + n = m'' + 2 + n - 2 := by omega
          calc _ ≤ (((m'' + 2 : ℕ) : ℝ) ^ 2 * R ^ m'' * ‖h‖ ^ 2) * R ^ n :=
                mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left hc' (by positivity))) hb (by positivity) (by positivity)
            _ = ((m'' + 2 : ℕ) : ℝ) ^ 2 * (R ^ m'' * R ^ n) * ‖h‖ ^ 2 := by ring
            _ = ((m'' + 2 : ℕ) : ℝ) ^ 2 * R ^ (m'' + 2 + n - 2) * ‖h‖ ^ 2 := by rw [← pow_add, hexp]
    have t2 : ‖(m : ℂ) * z₀.1 ^ (m - 1) * h.1 * ((z₀.2 + h.2) ^ n - z₀.2 ^ n)‖ ≤
        (m : ℝ) * (n : ℝ) * R ^ (m + n - 2) * ‖h‖ ^ 2 := by
      cases m with
      | zero => simp
      | succ m' =>
        cases n with
        | zero => simp
        | succ n' =>
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Nat.add_sub_cancel]
          have ha : ‖z₀.1‖ ^ m' ≤ R ^ m' := pow_le_pow_left₀ (norm_nonneg _) hz1 m'
          have hb := norm_pow_sub_le hR_pos.le hz2 hzh2 (n' + 1)
          have hexp : m' + n' = m' + 1 + (n' + 1) - 2 := by omega
          calc _ ≤ (((m' + 1 : ℕ) : ℝ) * R ^ m' * ‖h‖) * (((n' + 1 : ℕ) : ℝ) * R ^ n' * ‖h‖) :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hh1 (norm_nonneg _) (by positivity))
                  (hb.trans (mul_le_mul_of_nonneg_left hh2 (by positivity))) (norm_nonneg _) (by positivity)
            _ = ((m' + 1 : ℕ) : ℝ) * ((n' + 1 : ℕ) : ℝ) * (R ^ m' * R ^ n') * ‖h‖ ^ 2 := by ring
            _ = ((m' + 1 : ℕ) : ℝ) * ((n' + 1 : ℕ) : ℝ) * R ^ (m' + 1 + (n' + 1) - 2) * ‖h‖ ^ 2 := by rw [← pow_add, hexp]
    have t3 : ‖z₀.1 ^ m * ((z₀.2 + h.2) ^ n - z₀.2 ^ n - (n : ℂ) * z₀.2 ^ (n - 1) * h.2)‖ ≤
        (n : ℝ) ^ 2 * R ^ (m + n - 2) * ‖h‖ ^ 2 := by
      cases n with
      | zero => simp
      | succ n' =>
        cases n' with
        | zero =>
          have : (z₀.2 + h.2) ^ 1 - z₀.2 ^ 1 - ((1 : ℕ) : ℂ) * z₀.2 ^ (1 - 1) * h.2 = 0 := by simp
          rw [this, mul_zero, norm_zero]; positivity
        | succ n'' =>
          rw [norm_mul, norm_pow]
          have ha : ‖z₀.1‖ ^ m ≤ R ^ m := pow_le_pow_left₀ (norm_nonneg _) hz1 m
          have hb := norm_pow_taylor2_le hR_pos.le hz2 hzh2 (n'' + 2)
          have hc' : ‖h.2‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh2 2
          have hexp : m + n'' = m + (n'' + 2) - 2 := by omega
          calc _ ≤ R ^ m * (((n'' + 2 : ℕ) : ℝ) ^ 2 * R ^ n'' * ‖h‖ ^ 2) :=
                mul_le_mul ha (hb.trans (mul_le_mul_of_nonneg_left hc' (by positivity))) (norm_nonneg _) (by positivity)
            _ = ((n'' + 2 : ℕ) : ℝ) ^ 2 * (R ^ m * R ^ n'') * ‖h‖ ^ 2 := by ring
            _ = ((n'' + 2 : ℕ) : ℝ) ^ 2 * R ^ (m + (n'' + 2) - 2) * ‖h‖ ^ 2 := by rw [← pow_add, hexp]
    have htri1 := norm_add_le (((z₀.1 + h.1) ^ m - z₀.1 ^ m - (m : ℂ) * z₀.1 ^ (m - 1) * h.1) * (z₀.2 + h.2) ^ n +
      (m : ℂ) * z₀.1 ^ (m - 1) * h.1 * ((z₀.2 + h.2) ^ n - z₀.2 ^ n))
      (z₀.1 ^ m * ((z₀.2 + h.2) ^ n - z₀.2 ^ n - (n : ℂ) * z₀.2 ^ (n - 1) * h.2))
    have htri2 := norm_add_le (((z₀.1 + h.1) ^ m - z₀.1 ^ m - (m : ℂ) * z₀.1 ^ (m - 1) * h.1) * (z₀.2 + h.2) ^ n)
      ((m : ℂ) * z₀.1 ^ (m - 1) * h.1 * ((z₀.2 + h.2) ^ n - z₀.2 ^ n))
    have hpow_eq : R ^ (m + n - 2) = R ^ (m + n) / R ^ 2 := by
      rw [eq_div_iff (sq_pos_of_pos hR_pos).ne', ← pow_add, show m + n - 2 + 2 = m + n by omega]
    have hmn_sq : (m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 ≤ 3 * ((m + n : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have htot : ((m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) * R ^ (m + n - 2) * ‖h‖ ^ 2 ≤
        3 * ((m + n : ℕ) : ℝ) ^ 2 * (R ^ (m + n) / R ^ 2) * ‖h‖ ^ 2 := by
      rw [← hpow_eq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmn_sq (by positivity)) (sq_nonneg _)
    have hsum_le : ‖((z₀.1 + h.1) ^ m - z₀.1 ^ m - (m : ℂ) * z₀.1 ^ (m - 1) * h.1) * (z₀.2 + h.2) ^ n +
        (m : ℂ) * z₀.1 ^ (m - 1) * h.1 * ((z₀.2 + h.2) ^ n - z₀.2 ^ n) +
        z₀.1 ^ m * ((z₀.2 + h.2) ^ n - z₀.2 ^ n - (n : ℂ) * z₀.2 ^ (n - 1) * h.2)‖ ≤
        3 * ((m + n : ℕ) : ℝ) ^ 2 * (R ^ (m + n) / R ^ 2) * ‖h‖ ^ 2 := by linarith
    calc ‖c (m, n)‖ * _ ≤ ‖c (m, n)‖ * (3 * ((m + n : ℕ) : ℝ) ^ 2 * (R ^ (m + n) / R ^ 2) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = (3 * ‖h‖ ^ 2 / R ^ 2) * (((m + n : ℕ) : ℝ) ^ 2 * ‖c (m, n)‖ * R ^ (m + n)) := by ring

/-- Explicit Fréchet derivative of `s2Eval c` at every point `(u₀, v₀) ∈ ball (0 : ℂ × ℂ) r`. -/
theorem s2Eval_hasFDerivAt {r : ℝ} (hr : 0 < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c)
    {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ × ℂ) r) :
    HasFDerivAt (fun z : ℂ × ℂ => s2Eval c z.1 z.2)
      ((∑' p : ℕ × ℕ, (p.1 : ℂ) * c p * z₀.1 ^ (p.1 - 1) * z₀.2 ^ p.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (∑' p : ℕ × ℕ, (p.2 : ℂ) * c p * z₀.1 ^ p.1 * z₀.2 ^ (p.2 - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) z₀ := by
  have hz_lt : ‖z₀‖ < r := by simpa [mem_ball, dist_zero_right] using hz₀
  set R : ℝ := (‖z₀‖ + r) / 2
  have hR_gt : ‖z₀‖ < R := by dsimp [R]; linarith
  have hR_lt : R < r := by dsimp [R]; linarith
  have hR_pos : 0 < R := (norm_nonneg z₀).trans_lt hR_gt
  set δ : ℝ := R - ‖z₀‖
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hC_pos, hC⟩ := nat_sq_mul_pow_le (q := R / r) (by positivity) ((div_lt_one hr).mpr hR_lt)
  have hsum_deg2 : Summable (fun p : ℕ × ℕ => ((p.1 + p.2 : ℕ) : ℝ) ^ 2 * ‖c p‖ * R ^ (p.1 + p.2)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) (hc.mul_left C)
    have hq : (R / r) ^ (p.1 + p.2) * r ^ (p.1 + p.2) = R ^ (p.1 + p.2) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
    rw [← hq]
    calc ((p.1 + p.2 : ℕ) : ℝ) ^ 2 * ‖c p‖ * ((R / r) ^ (p.1 + p.2) * r ^ (p.1 + p.2))
        = (((p.1 + p.2 : ℕ) : ℝ) ^ 2 * (R / r) ^ (p.1 + p.2)) * (‖c p‖ * r ^ (p.1 + p.2)) := by ring
      _ ≤ C * (‖c p‖ * r ^ (p.1 + p.2)) := mul_le_mul_of_nonneg_right (hC (p.1 + p.2)) (by positivity)
  have hsum_u : Summable (fun p : ℕ × ℕ => (p.1 : ℂ) * c p * z₀.1 ^ (p.1 - 1) * z₀.2 ^ p.2) := by
    refine Summable.of_norm_bounded (hsum_deg2.mul_right R⁻¹) fun p => ?_
    cases hp1 : p.1 with
    | zero => simp; positivity
    | succ m =>
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, Nat.add_sub_cancel]
      have h1 : ‖z₀.1‖ ≤ R := (le_max_left _ _).trans hR_gt.le
      have h2 : ‖z₀.2‖ ≤ R := (le_max_right _ _).trans hR_gt.le
      have hp_pow : ‖z₀.1‖ ^ m * ‖z₀.2‖ ^ p.2 ≤ R ^ (m + 1 + p.2) * R⁻¹ := by
        rw [show m + 1 + p.2 = (m + p.2) + 1 by omega, pow_succ, mul_inv_cancel_right₀ hR_pos.ne', pow_add]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + p.2 : ℕ) : ℝ) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ ((m + 1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1 + p.2)
        have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + p.2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right (m + 1) p.2
        nlinarith
      calc ((m + 1 : ℕ) : ℝ) * ‖c p‖ * ‖z₀.1‖ ^ m * ‖z₀.2‖ ^ p.2
          = ((m + 1 : ℕ) : ℝ) * ‖c p‖ * (‖z₀.1‖ ^ m * ‖z₀.2‖ ^ p.2) := by ring
        _ ≤ ((m + 1 + p.2 : ℕ) : ℝ) ^ 2 * ‖c p‖ * (R ^ (m + 1 + p.2) * R⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)) hp_pow (by positivity) (by positivity)
        _ = ((m + 1 + p.2 : ℕ) : ℝ) ^ 2 * ‖c p‖ * R ^ (m + 1 + p.2) * R⁻¹ := by ring
  have hsum_v : Summable (fun p : ℕ × ℕ => (p.2 : ℂ) * c p * z₀.1 ^ p.1 * z₀.2 ^ (p.2 - 1)) := by
    refine Summable.of_norm_bounded (hsum_deg2.mul_right R⁻¹) fun p => ?_
    cases hp2 : p.2 with
    | zero => simp; positivity
    | succ n =>
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, Nat.add_sub_cancel]
      have h1 : ‖z₀.1‖ ≤ R := (le_max_left _ _).trans hR_gt.le
      have h2 : ‖z₀.2‖ ≤ R := (le_max_right _ _).trans hR_gt.le
      have hp_pow : ‖z₀.1‖ ^ p.1 * ‖z₀.2‖ ^ n ≤ R ^ (p.1 + (n + 1)) * R⁻¹ := by
        rw [show p.1 + (n + 1) = (p.1 + n) + 1 by omega, pow_succ, mul_inv_cancel_right₀ hR_pos.ne', pow_add]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)
      have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((p.1 + (n + 1) : ℕ) : ℝ) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ ((p.1 + (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1 + (n + 1))
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((p.1 + (n + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left (n + 1) p.1
        nlinarith
      calc ((n + 1 : ℕ) : ℝ) * ‖c p‖ * ‖z₀.1‖ ^ p.1 * ‖z₀.2‖ ^ n
          = ((n + 1 : ℕ) : ℝ) * ‖c p‖ * (‖z₀.1‖ ^ p.1 * ‖z₀.2‖ ^ n) := by ring
        _ ≤ ((p.1 + (n + 1) : ℕ) : ℝ) ^ 2 * ‖c p‖ * (R ^ (p.1 + (n + 1)) * R⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hn_le (norm_nonneg _)) hp_pow (by positivity) (by positivity)
        _ = ((p.1 + (n + 1) : ℕ) : ℝ) ^ 2 * ‖c p‖ * R ^ (p.1 + (n + 1)) * R⁻¹ := by ring
  set S₂ : ℝ := ∑' p : ℕ × ℕ, ((p.1 + p.2 : ℕ) : ℝ) ^ 2 * ‖c p‖ * R ^ (p.1 + p.2)
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ => by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) (by positivity : (0 : ℝ) < min δ (ε * R ^ 2 / (3 * S₂ + 1)))] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh_lt_δ : ‖h‖ < δ := hh.trans_le (min_le_left _ _)
  have hh_lt_ε : ‖h‖ < ε * R ^ 2 / (3 * S₂ + 1) := hh.trans_le (min_le_right _ _)
  have hz1 : ‖z₀.1‖ ≤ R := (le_max_left _ _).trans hR_gt.le
  have hz2 : ‖z₀.2‖ ≤ R := (le_max_right _ _).trans hR_gt.le
  have hzh1 : ‖z₀.1 + h.1‖ ≤ R := (norm_add_le _ _).trans (by
    have hz1' : ‖z₀.1‖ ≤ ‖z₀‖ := le_max_left _ _
    have hh1' : ‖h.1‖ ≤ ‖h‖ := le_max_left _ _
    dsimp [δ] at hh_lt_δ; linarith)
  have hzh2 : ‖z₀.2 + h.2‖ ≤ R := (norm_add_le _ _).trans (by
    have hz2' : ‖z₀.2‖ ≤ ‖z₀‖ := le_max_right _ _
    have hh2' : ‖h.2‖ ≤ ‖h‖ := le_max_right _ _
    dsimp [δ] at hh_lt_δ; linarith)
  have hs_zh := summable_s2Eval hr.le hc (hzh1.trans hR_lt.le) (hzh2.trans hR_lt.le)
  have hs_z := summable_s2Eval hr.le hc (hz1.trans hR_lt.le) (hz2.trans hR_lt.le)
  have hrem : s2Eval c (z₀ + h).1 (z₀ + h).2 - s2Eval c z₀.1 z₀.2 -
      ((∑' p, (p.1 : ℂ) * c p * z₀.1 ^ (p.1 - 1) * z₀.2 ^ p.2) * h.1 +
       (∑' p, (p.2 : ℂ) * c p * z₀.1 ^ p.1 * z₀.2 ^ (p.2 - 1)) * h.2) =
      ∑' p : ℕ × ℕ, c p * ((z₀.1 + h.1) ^ p.1 * (z₀.2 + h.2) ^ p.2 - z₀.1 ^ p.1 * z₀.2 ^ p.2 -
        (p.1 : ℂ) * z₀.1 ^ (p.1 - 1) * z₀.2 ^ p.2 * h.1 -
        (p.2 : ℂ) * z₀.1 ^ p.1 * z₀.2 ^ (p.2 - 1) * h.2) := by
    unfold s2Eval
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [← tsum_mul_right, ← tsum_mul_right, ← (hsum_u.mul_right h.1).tsum_add (hsum_v.mul_right h.2),
      ← hs_zh.tsum_sub hs_z,
      ← (hs_zh.sub hs_z).tsum_sub ((hsum_u.mul_right h.1).add (hsum_v.mul_right h.2))]
    congr 1; funext p; ring
  have hterm_bd := s2Eval_taylor2_term_bound hR_pos hz1 hz2 hzh1 hzh2 c
  change ‖s2Eval c (z₀ + h).1 (z₀ + h).2 - s2Eval c z₀.1 z₀.2 -
      ((∑' p, (p.1 : ℂ) * c p * z₀.1 ^ (p.1 - 1) * z₀.2 ^ p.2) * h.1 +
       (∑' p, (p.2 : ℂ) * c p * z₀.1 ^ p.1 * z₀.2 ^ (p.2 - 1)) * h.2)‖ ≤ ε * ‖h‖
  rw [hrem]
  have hs_rem : Summable (fun p : ℕ × ℕ => c p * ((z₀.1 + h.1) ^ p.1 * (z₀.2 + h.2) ^ p.2 -
      z₀.1 ^ p.1 * z₀.2 ^ p.2 - (p.1 : ℂ) * z₀.1 ^ (p.1 - 1) * z₀.2 ^ p.2 * h.1 -
      (p.2 : ℂ) * z₀.1 ^ p.1 * z₀.2 ^ (p.2 - 1) * h.2)) :=
    Summable.of_norm_bounded (hsum_deg2.mul_left (3 * ‖h‖ ^ 2 / R ^ 2)) hterm_bd
  have hts := norm_tsum_le_tsum_norm hs_rem.norm
  have hts2 := hs_rem.norm.tsum_le_tsum hterm_bd (hsum_deg2.mul_left _)
  rw [tsum_mul_left] at hts2
  have hfin : (3 * ‖h‖ ^ 2 / R ^ 2) * S₂ ≤ ε * ‖h‖ := by
    have h1 : ‖h‖ * (3 * S₂ + 1) ≤ ε * R ^ 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 3 * S₂ + 1)).mp hh_lt_ε; linarith
    have h2 : 3 * S₂ * ‖h‖ ^ 2 ≤ ε * ‖h‖ * R ^ 2 := by
      calc 3 * S₂ * ‖h‖ ^ 2 ≤ (3 * S₂ + 1) * ‖h‖ * ‖h‖ := by nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
        _ ≤ (ε * R ^ 2) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
        _ = ε * ‖h‖ * R ^ 2 := by ring
    rw [show (3 * ‖h‖ ^ 2 / R ^ 2) * S₂ = (3 * S₂ * ‖h‖ ^ 2) / R ^ 2 by ring, div_le_iff₀ (sq_pos_of_pos hR_pos)]
    exact h2
  exact (hts.trans hts2).trans hfin

lemma s2Eval_differentiableOn {r : ℝ} (hr : 0 < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ => s2Eval c z.1 z.2) (ball (0 : ℂ × ℂ) r) :=
  fun _ hz => (s2Eval_hasFDerivAt hr hc hz).differentiableAt.differentiableWithinAt

/-- 1D power series `∑' k, c (k, k) * w ^ k` associated to an `I = u v` series `c`. -/
noncomputable def iSeries1D (c : ℕ × ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, c (k, k) * w ^ k

lemma iSeries1D_spec {r : ℝ} (hr : 0 < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c) (hi : IsISeries c) :
    DifferentiableOn ℂ (iSeries1D c) (ball (0 : ℂ) (r ^ 2)) ∧
    (∀ {u v : ℂ}, ‖u‖ ≤ r → ‖v‖ ≤ r → s2Eval c u v = iSeries1D c (u * v)) ∧
    (∀ {w : ℂ}, ‖w‖ ≤ r ^ 2 → ‖iSeries1D c w‖ ≤ s2Norm r c) ∧
    (IsRealS2 c → ∀ x : ℝ, |x| ≤ r ^ 2 → (iSeries1D c (x : ℂ)).im = 0) := by
  have hsum_k : Summable (fun k : ℕ => ‖c (k, k)‖ * (r ^ 2) ^ k) := by
    have hcomp := hc.comp_injective (fun a b (h : (a, a) = (b, b)) => (Prod.mk.inj h).1)
    convert hcomp using 1; funext k; rw [← pow_mul, two_mul]; rfl
  have hnorm_k : ∑' k : ℕ, ‖c (k, k)‖ * (r ^ 2) ^ k = s2Norm r c := by
    unfold s2Norm
    have hzero : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → ‖c p‖ * r ^ (p.1 + p.2) = 0 := fun p hp => by
      rw [hi p hp, norm_zero, zero_mul]
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.1 = p.2}) (fun p hp => by
      by_contra hne; exact hp (hzero p hne))]
    let e : ℕ ≃ {p : ℕ × ℕ | p.1 = p.2} :=
      { toFun := fun k => ⟨(k, k), rfl⟩
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext rfl hab) }
    rw [← e.tsum_eq]; congr 1; funext k; dsimp [e]; rw [← pow_mul, two_mul]
  have heval_uv : ∀ {u v : ℂ}, ‖u‖ ≤ r → ‖v‖ ≤ r → s2Eval c u v = iSeries1D c (u * v) := by
    intro u v _ _
    unfold s2Eval iSeries1D
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.1 = p.2}) (fun p hp => by
      by_contra hne; exact hp (by dsimp only; rw [hi p hne, zero_mul, zero_mul]))]
    let e : ℕ ≃ {p : ℕ × ℕ | p.1 = p.2} :=
      { toFun := fun k => ⟨(k, k), rfl⟩
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext rfl hab) }
    rw [← e.tsum_eq]; congr 1; funext k; dsimp [e]; rw [mul_pow, mul_assoc]
  have hdiff : DifferentiableOn ℂ (iSeries1D c) (ball (0 : ℂ) (r ^ 2)) := by
    intro w hw
    have hw_lt : ‖w‖ < r ^ 2 := by simpa [mem_ball, dist_zero_right] using hw
    set r' : ℝ := Real.sqrt ((‖w‖ + r ^ 2) / 2)
    have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg w, sq_pos_of_pos hr])
    have hr'_sq : r' ^ 2 = (‖w‖ + r ^ 2) / 2 := Real.sq_sqrt (by nlinarith [norm_nonneg w, sq_pos_of_pos hr])
    have hr'_lt : r' < r := by
      have : r' ^ 2 < r ^ 2 := by rw [hr'_sq]; linarith
      nlinarith
    have hw_lt_sq : ‖w‖ < r' ^ 2 := by rw [hr'_sq]; linarith
    have hpt : (w / (r' : ℂ), (r' : ℂ)) ∈ ball (0 : ℂ × ℂ) r := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
      refine max_lt ?_ hr'_lt
      rw [div_lt_iff₀ hr'_pos]
      calc ‖w‖ < r' ^ 2 := hw_lt_sq
        _ < r * r' := by nlinarith
    have hcomp : DifferentiableAt ℂ (fun z : ℂ => s2Eval c (z / (r' : ℂ)) (r' : ℂ)) w :=
      DifferentiableAt.comp (g := fun z : ℂ × ℂ => s2Eval c z.1 z.2)
        (f := fun z : ℂ => (z / (r' : ℂ), (r' : ℂ))) w
        (s2Eval_hasFDerivAt hr hc hpt).differentiableAt
        ((differentiableAt_id.div_const (r' : ℂ)).prodMk (differentiableAt_const _))
    have hev : (fun z : ℂ => s2Eval c (z / (r' : ℂ)) (r' : ℂ)) =ᶠ[𝓝 w] iSeries1D c := by
      filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (0 : ℂ) (r' ^ 2) by simpa [mem_ball_zero_iff] using hw_lt_sq)] with z hz
      have hz_lt : ‖z‖ < r' ^ 2 := mem_ball_zero_iff.mp hz
      have hz_div : ‖z / (r' : ℂ)‖ ≤ r := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos, div_le_iff₀ hr'_pos]
        nlinarith
      rw [heval_uv hz_div (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos] using hr'_lt.le),
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr'_pos.ne')]
    exact (hcomp.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  refine ⟨hdiff, heval_uv, ?_, ?_⟩
  · intro w hw
    have hs : Summable (fun k : ℕ => c (k, k) * w ^ k) :=
      Summable.of_norm_bounded hsum_k fun k => by
        rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw k) (norm_nonneg _)
    calc ‖iSeries1D c w‖ ≤ ∑' k, ‖c (k, k) * w ^ k‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' k, ‖c (k, k)‖ * (r ^ 2) ^ k := hs.norm.tsum_le_tsum (fun k => by
          rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw k) (norm_nonneg _)) hsum_k
      _ = s2Norm r c := hnorm_k
  · intro hreal x hx
    have hs : Summable (fun k : ℕ => c (k, k) * (x : ℂ) ^ k) :=
      Summable.of_norm_bounded hsum_k fun k => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) (norm_nonneg _)
    have him := Complex.imCLM.map_tsum hs
    change (∑' k, c (k, k) * (x : ℂ) ^ k).im = 0
    rw [← Complex.imCLM_apply, him]
    have h0 : ∀ k : ℕ, Complex.imCLM (c (k, k) * (x : ℂ) ^ k) = 0 := fun k => by
      change (c (k, k) * (x : ℂ) ^ k).im = 0
      rw [← Complex.ofReal_pow]; exact mul_im_zero (hreal (k, k)) (Complex.ofReal_im _)
    simp_rw [h0, tsum_zero]

/-- Formal `∂/∂u` derivative of a 2-variable power series. -/
def s2DerivU (c : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ :=
  fun p => ((p.1 + 1 : ℕ) : ℂ) * c (p.1 + 1, p.2)

/-- Formal `∂/∂v` derivative of a 2-variable power series. -/
def s2DerivV (c : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ :=
  fun p => ((p.2 + 1 : ℕ) : ℂ) * c (p.1, p.2 + 1)

lemma hasS2Norm_derivU {r r' : ℝ} (hr' : 0 < r') (hlt : r' < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c) :
    HasS2Norm r' (s2DerivU c) := by
  have hr : 0 < r := hr'.trans hlt
  obtain ⟨C, hC_pos, hC⟩ := nat_sq_mul_pow_le (q := r' / r) (by positivity) ((div_lt_one hr).mpr hlt)
  have hshift : Summable (fun p : ℕ × ℕ => ‖c (p.1 + 1, p.2)‖ * r ^ ((p.1 + 1) + p.2)) :=
    hc.comp_injective (fun a b (h : (a.1 + 1, a.2) = (b.1 + 1, b.2)) => by
      cases a; cases b; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) (hshift.mul_left (C * r'⁻¹))
  dsimp only [s2DerivU]
  rw [norm_mul, Complex.norm_natCast]
  have hq : r' ^ (p.1 + p.2) = r'⁻¹ * ((r' / r) ^ (p.1 + 1 + p.2) * r ^ (p.1 + 1 + p.2)) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'), show p.1 + 1 + p.2 = (p.1 + p.2) + 1 by omega,
      pow_succ, ← mul_assoc, mul_comm r'⁻¹, mul_assoc, inv_mul_cancel₀ hr'.ne', mul_one]
  have hm : ((p.1 + 1 : ℕ) : ℝ) ≤ ((p.1 + 1 + p.2 : ℕ) : ℝ) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ ((p.1 + 1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1 + 1 + p.2)
    have hle : ((p.1 + 1 : ℕ) : ℝ) ≤ ((p.1 + 1 + p.2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right (p.1 + 1) p.2
    nlinarith
  rw [hq]
  calc ((p.1 + 1 : ℕ) : ℝ) * ‖c (p.1 + 1, p.2)‖ * (r'⁻¹ * ((r' / r) ^ (p.1 + 1 + p.2) * r ^ (p.1 + 1 + p.2)))
      = (((p.1 + 1 : ℕ) : ℝ) * (r' / r) ^ (p.1 + 1 + p.2)) * r'⁻¹ * (‖c (p.1 + 1, p.2)‖ * r ^ (p.1 + 1 + p.2)) := by ring
    _ ≤ (((p.1 + 1 + p.2 : ℕ) : ℝ) ^ 2 * (r' / r) ^ (p.1 + 1 + p.2)) * r'⁻¹ * (‖c (p.1 + 1, p.2)‖ * r ^ (p.1 + 1 + p.2)) := by
        gcongr
    _ ≤ C * r'⁻¹ * (‖c (p.1 + 1, p.2)‖ * r ^ (p.1 + 1 + p.2)) := by
        have := hC (p.1 + 1 + p.2); gcongr

lemma hasS2Norm_derivV {r r' : ℝ} (hr' : 0 < r') (hlt : r' < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c) :
    HasS2Norm r' (s2DerivV c) := by
  have hr : 0 < r := hr'.trans hlt
  obtain ⟨C, hC_pos, hC⟩ := nat_sq_mul_pow_le (q := r' / r) (by positivity) ((div_lt_one hr).mpr hlt)
  have hshift : Summable (fun p : ℕ × ℕ => ‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1))) :=
    hc.comp_injective (fun a b (h : (a.1, a.2 + 1) = (b.1, b.2 + 1)) => by
      cases a; cases b; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) (hshift.mul_left (C * r'⁻¹))
  dsimp only [s2DerivV]
  rw [norm_mul, Complex.norm_natCast]
  have hq : r' ^ (p.1 + p.2) = r'⁻¹ * ((r' / r) ^ (p.1 + (p.2 + 1)) * r ^ (p.1 + (p.2 + 1))) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'), show p.1 + (p.2 + 1) = (p.1 + p.2) + 1 by omega,
      pow_succ, ← mul_assoc, mul_comm r'⁻¹, mul_assoc, inv_mul_cancel₀ hr'.ne', mul_one]
  have hn : ((p.2 + 1 : ℕ) : ℝ) ≤ ((p.1 + (p.2 + 1) : ℕ) : ℝ) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ ((p.1 + (p.2 + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1 + (p.2 + 1))
    have hle : ((p.2 + 1 : ℕ) : ℝ) ≤ ((p.1 + (p.2 + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left (p.2 + 1) p.1
    nlinarith
  rw [hq]
  calc ((p.2 + 1 : ℕ) : ℝ) * ‖c (p.1, p.2 + 1)‖ * (r'⁻¹ * ((r' / r) ^ (p.1 + (p.2 + 1)) * r ^ (p.1 + (p.2 + 1))))
      = (((p.2 + 1 : ℕ) : ℝ) * (r' / r) ^ (p.1 + (p.2 + 1))) * r'⁻¹ * (‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1))) := by ring
    _ ≤ (((p.1 + (p.2 + 1) : ℕ) : ℝ) ^ 2 * (r' / r) ^ (p.1 + (p.2 + 1))) * r'⁻¹ * (‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1))) := by
        gcongr
    _ ≤ C * r'⁻¹ * (‖c (p.1, p.2 + 1)‖ * r ^ (p.1 + (p.2 + 1))) := by
        have := hC (p.1 + (p.2 + 1)); gcongr

/-- Both coordinate derivatives of `s2Eval c` equal `s2Eval (s2DerivU c)` / `s2Eval (s2DerivV c)`
and are holomorphic on `ball (0 : ℂ × ℂ) r`. -/
lemma s2Eval_partials_spec {r : ℝ} (hr : 0 < r) {c : ℕ × ℕ → ℂ} (hc : HasS2Norm r c) :
    (∀ z ∈ ball (0 : ℂ × ℂ) r, fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z (1, 0) = s2Eval (s2DerivU c) z.1 z.2) ∧
    (∀ z ∈ ball (0 : ℂ × ℂ) r, fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z (0, 1) = s2Eval (s2DerivV c) z.1 z.2) ∧
    DifferentiableOn ℂ (fun z : ℂ × ℂ => fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z (1, 0)) (ball (0 : ℂ × ℂ) r) ∧
    DifferentiableOn ℂ (fun z : ℂ × ℂ => fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z (0, 1)) (ball (0 : ℂ × ℂ) r) := by
  have heqU : ∀ z ∈ ball (0 : ℂ × ℂ) r,
      fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z (1, 0) = s2Eval (s2DerivU c) z.1 z.2 := fun z hz => by
    rw [(s2Eval_hasFDerivAt hr hc hz).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]
    unfold s2Eval s2DerivU
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.1 ≠ 0}) (fun p hp => by
      by_contra h0; simp only [Set.mem_ofPred_eq, not_not] at h0; exact hp (by dsimp only; rw [h0]; simp))]
    let e : ℕ × ℕ ≃ {p : ℕ × ℕ | p.1 ≠ 0} :=
      { toFun := fun q => ⟨(q.1 + 1, q.2), Nat.succ_ne_zero q.1⟩
        invFun := fun x => (x.1.1 - 1, x.1.2)
        left_inv := fun ⟨m, n⟩ => by simp
        right_inv := fun ⟨⟨m, n⟩, hm⟩ =>
          Subtype.ext (Prod.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)) rfl) }
    rw [← e.tsum_eq]; congr 1
  have heqV : ∀ z ∈ ball (0 : ℂ × ℂ) r,
      fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z (0, 1) = s2Eval (s2DerivV c) z.1 z.2 := fun z hz => by
    rw [(s2Eval_hasFDerivAt hr hc hz).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add]
    unfold s2Eval s2DerivV
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.2 ≠ 0}) (fun p hp => by
      by_contra h0; simp only [Set.mem_ofPred_eq, not_not] at h0; exact hp (by dsimp only; rw [h0]; simp))]
    let e : ℕ × ℕ ≃ {p : ℕ × ℕ | p.2 ≠ 0} :=
      { toFun := fun q => ⟨(q.1, q.2 + 1), Nat.succ_ne_zero q.2⟩
        invFun := fun x => (x.1.1, x.1.2 - 1)
        left_inv := fun ⟨m, n⟩ => by simp
        right_inv := fun ⟨⟨m, n⟩, hn⟩ =>
          Subtype.ext (Prod.ext rfl (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn))) }
    rw [← e.tsum_eq]; congr 1
  refine ⟨heqU, heqV, ?_, ?_⟩
  · intro z₀ hz₀
    have hz_lt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
    set r' : ℝ := (‖z₀‖ + r) / 2
    have hr'_pos : 0 < r' := by dsimp [r']; linarith [norm_nonneg z₀]
    have hr'_lt : r' < r := by dsimp [r']; linarith
    have hz₀' : z₀ ∈ ball (0 : ℂ × ℂ) r' := by rw [mem_ball_zero_iff]; dsimp [r']; linarith
    have hd := (s2Eval_hasFDerivAt hr'_pos (hasS2Norm_derivU hr'_pos hr'_lt hc) hz₀').differentiableAt
    have hev : (fun z : ℂ × ℂ => s2Eval (s2DerivU c) z.1 z.2) =ᶠ[𝓝 z₀]
        (fun z : ℂ × ℂ => fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z (1, 0)) := by
      filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
      exact (heqU z hz).symm
    exact (hd.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  · intro z₀ hz₀
    have hz_lt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
    set r' : ℝ := (‖z₀‖ + r) / 2
    have hr'_pos : 0 < r' := by dsimp [r']; linarith [norm_nonneg z₀]
    have hr'_lt : r' < r := by dsimp [r']; linarith
    have hz₀' : z₀ ∈ ball (0 : ℂ × ℂ) r' := by rw [mem_ball_zero_iff]; dsimp [r']; linarith
    have hd := (s2Eval_hasFDerivAt hr'_pos (hasS2Norm_derivV hr'_pos hr'_lt hc) hz₀').differentiableAt
    have hev : (fun z : ℂ × ℂ => s2Eval (s2DerivV c) z.1 z.2) =ᶠ[𝓝 z₀]
        (fun z : ℂ × ℂ => fderiv ℂ (fun w : ℂ × ℂ => s2Eval c w.1 w.2) z (0, 1)) := by
      filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
      exact (heqV z hz).symm
    exact (hd.congr_of_eventuallyEq hev.symm).differentiableWithinAt

end SmallParameterStandardMap.ReturnGeom.R02
