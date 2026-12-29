module

public import SmallParameterStandardMap.Splitting.R01.Step5d3c1_StripVJets

@[expose] public section

/-!
# `R01` Stage 5d (Part 3c2): Mean Cubic Cancellation and `remMean ∈ StarValSpec (10/3)`

For fixed `P : ModifiedKernelPack eps`, `b ≥ b_m`, `0 < a`, `a * b ≤ 1 / 2`, `0 ≤ R_u`,
`R_u * b ^ (-4 / 3) ≤ 1`:
1. Exact cubic mean formula `cubicMain a U t = (i / 6) * (A^3 - B^3)` with vanishing endpoints and
   `opM P (cubicMain a U) - cubicMain a U ∈ StarValSpec (10 / 3)`.
2. Exact algebraic cancellation of degrees 1, 2, 4 and the `skewQ` degree-3 derivative term in
   `forceMean - cubicMain`, proving `forceMean - cubicMain ∈ EndValSpec (10 / 3)` with `0, 0`
   endpoints -> `StarValSpec (10 / 3)` -> `remMean P a ∈ StarValSpec (10 / 3)` plus odd/real
   symmetries.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

/-! ## 1. `EndValSpec` triple combinators and `cubicMain` -/

lemma EndValSpec.congr {a b R_u d C : ℝ} {p q : ℂ} {f g : UJet → ℂ → ℂ}
    (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    (hf : EndValSpec a b R_u d C p q f)
    (heq : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, g U t = f U t) :
    EndValSpec a b R_u d C p q g :=
  ⟨hf.hC, hf.end_pos, hf.end_neg,
    fun {_} hU => (hf.cont hU).congr fun t ht => heq hU t ht,
    fun {_} hU => (hf.holo hU).congr fun t ht => heq hU t ((openStripS_props ha hab).2.2.2.2 ht),
    fun {_} hU t ht => by rw [heq hU t ht]; exact hf.val hU t ht,
    fun {_} hU t ht hat => by rw [heq hU t ht]; exact hf.tail_p hU t ht hat,
    fun {_} hU t ht hat => by rw [heq hU t ht]; exact hf.tail_n hU t ht hat,
    fun {_ _ _} hU₁ hU₂ hM hD t ht => by rw [heq hU₁ t ht, heq hU₂ t ht]; exact hf.var hU₁ hU₂ hM hD t ht⟩

lemma EndValSpec.avg3_spec {a b R_u d C : ℝ} {p q : ZMod 3 → ℂ} {F : UJet → ℂ → ZMod 3 → ℂ}
    (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    (hF : ∀ r, EndValSpec a b R_u d C (p r) (q r) (fun U t => F U t r)) :
    EndValSpec a b R_u d C (avg3 p) (avg3 q) (fun U t => avg3 (F U t)) := by
  have h := (((hF 0).add (hF 1)).add (hF 2)).const_mul ((1 / 3 : ℝ) : ℂ)
  rw [show ‖((1 / 3 : ℝ) : ℂ)‖ = 1 / 3 by norm_num,
    show (1 / 3 : ℝ) * (C + C + C) = C by ring] at h
  have hp : ((1 / 3 : ℝ) : ℂ) * (p 0 + p 1 + p 2) = avg3 p := by dsimp [avg3]; push_cast; ring
  have hq : ((1 / 3 : ℝ) : ℂ) * (q 0 + q 1 + q 2) = avg3 q := by dsimp [avg3]; push_cast; ring
  rw [hp, hq] at h
  exact h.congr ha hab fun {_} _ t _ => by dsimp [avg3]; push_cast; ring

lemma EndValSpec.projP_spec {a b R_u d C : ℝ} {p q : ZMod 3 → ℂ} {F : UJet → ℂ → ZMod 3 → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hF : ∀ r, EndValSpec a b R_u d C (p r) (q r) (fun U t => F U t r)) (r : ZMod 3) :
    EndValSpec a b R_u d C (projP p r) (projP q r) (fun U t => projP (F U t) r) := by
  have h := ((hF r).sub (EndValSpec.avg3_spec ha hab hF)).const_mul ((1 / 3 : ℝ) : ℂ)
  rw [show ‖((1 / 3 : ℝ) : ℂ)‖ = 1 / 3 by norm_num] at h
  have hC : 0 ≤ C := (hF 0).hC
  have hp : ((1 / 3 : ℝ) : ℂ) * (p r - avg3 p) = projP p r := by dsimp [projP]; push_cast; ring
  have hq : ((1 / 3 : ℝ) : ℂ) * (q r - avg3 q) = projP q r := by dsimp [projP]; push_cast; ring
  rw [hp, hq] at h
  exact (h.mono_const ha hb hab (by linarith)).congr ha hab fun {_} _ t _ => by dsimp [projP]; push_cast; ring

lemma EndValSpec.skewQ_spec {eps a b R_u d C : ℝ} {p q : ZMod 3 → ℂ} {F : UJet → ℂ → ZMod 3 → ℂ}
    (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    (hF : ∀ r, EndValSpec a b R_u d C (p r) (q r) (fun U t => F U t r)) (r : ZMod 3) :
    EndValSpec a b R_u d ((|eps| / 9) * (2 * C))
      (skewQ eps p r) (skewQ eps q r) (fun U t => skewQ eps (F U t) r) := by
  have h := ((hF (r + 1)).sub (hF (r - 1))).const_mul ((eps : ℂ) / 9)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show ‖(9 : ℂ)‖ = 9 by norm_num,
    show C + C = 2 * C by ring] at h
  exact h.congr ha hab fun {_} _ t _ => rfl

noncomputable def forceMean {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  avg3 (fun r => forcePair (ampA a U t) (ampB a U t) r (vSol P a U t r))

noncomputable def cubicMain (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  -(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * (fStrip a t + U.1 t))

noncomputable def remMean {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  opM P (forceMean P a U) t - cubicMain a U t

lemma cubicMain_eq_amp {a : ℝ} (ha : 0 < a) (U : UJet) (t : ℂ) :
    cubicMain a U t = (Complex.I / 6) * ((ampA a U t) ^ 3 - (ampB a U t) ^ 3) := by
  have ha3 : (a ^ ((2 : ℝ) / 3)) ^ 3 = a ^ 2 := by
    rw [← Real.rpow_natCast (a ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul ha.le]
    norm_num
  have hA3 : (ampA a U t) ^ 3 = ((a ^ 2 : ℝ) : ℂ) * Complex.exp ((3 * (fStrip a t + U.1 t)) * Complex.I) := by
    unfold ampA expSignF expSignU
    rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      mul_assoc, ← Complex.exp_add]
    have hc : (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) ^ 3 = ((a ^ 2 : ℝ) : ℂ) := by exact_mod_cast ha3
    rw [hc]; congr 2; push_cast; ring
  have hB3 : (ampB a U t) ^ 3 = ((a ^ 2 : ℝ) : ℂ) * Complex.exp (-(3 * (fStrip a t + U.1 t)) * Complex.I) := by
    unfold ampB expSignF expSignU
    rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      mul_assoc, ← Complex.exp_add]
    have hc : (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) ^ 3 = ((a ^ 2 : ℝ) : ℂ) := by exact_mod_cast ha3
    rw [hc]; congr 2; push_cast; ring
  rw [hA3, hB3]; unfold cubicMain; rw [Complex.sin]; push_cast; ring

lemma cubicMain_end_zero (a : ℝ) :
    (Complex.I / 6) * ((endExp 1 a) ^ 3 - (endExp (-1) a) ^ 3) = 0 ∧
    (Complex.I / 6) * ((endExp (-1) a) ^ 3 - (endExp 1 a) ^ 3) = 0 := by
  have heq : (endExp 1 a) ^ 3 = (endExp (-1) a) ^ 3 := by
    unfold endExp
    rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    rw [show (3 : ℕ) * (((1 : ℝ) : ℂ) * Complex.I * ((Real.pi : ℂ) / 3)) = (Real.pi : ℂ) * Complex.I by push_cast; ring,
      show (3 : ℕ) * (((-1 : ℝ) : ℂ) * Complex.I * ((Real.pi : ℂ) / 3)) = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_pi_mul_I, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  exact ⟨by rw [heq, sub_self, mul_zero], by rw [heq, sub_self, mul_zero]⟩

lemma opM_cubicMain_sub_starVal {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ C_cm : ℝ, 0 ≤ C_cm ∧ ∀ {a b R_u : ℝ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ R_u → R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 →
      StarValSpec a b R_u ((10 : ℝ) / 3) C_cm (fun U t => opM P (cubicMain a U) t - cubicMain a U t) := by
  obtain ⟨C_Jc, hCJc_nn, hJT⟩ := Jet2Spec.conv_and_taylor P.rapid_M (by norm_num : (0 : ℝ) ≤ 2)
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  let C_3 : ℝ := (1 / 6 : ℝ) * (8 * (8 * C_amp * C_amp) * C_amp + 8 * (8 * C_amp * C_amp) * C_amp)
  refine ⟨C_Jc * C_3, by positivity, fun {a b R_u} ha ha1 hb hab hRu hsmall => ?_⟩
  obtain ⟨hA, hB⟩ := ampA_ampB_jet2 ha hb hab hRu hsmall
  have hA2 := hA.mul ha hb hab hA; have hB2 := hB.mul ha hb hab hB
  rw [show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num] at hA2 hB2
  have hA3 := hA2.mul ha hb hab hA; have hB3 := hB2.mul ha hb hab hB
  rw [show (4 : ℝ) / 3 + 2 / 3 = 2 by norm_num] at hA3 hB3
  have hcub := (hA3.sub hB3).const_mul (Complex.I / 6)
  rw [norm_div, Complex.norm_I, show ‖(6 : ℂ)‖ = 6 by norm_num] at hcub
  have hcm_eq : (fun U t => (Complex.I / 6) * (ampA a U t * ampA a U t * ampA a U t -
      ampB a U t * ampB a U t * ampB a U t)) = cubicMain a := by
    ext U t; rw [cubicMain_eq_amp ha U t]; ring
  rw [hcm_eq] at hcub
  have ht4 := (hJT ha ha1 hb hab hcub).2.2.2
  rw [P.int_K_M, P.moment1_K_M, neg_zero] at ht4
  have ht4' : StarValSpec a b R_u (2 + 2) (C_Jc * C_3)
      (fun U t => opM P (cubicMain a U) t - cubicMain a U t) := by
    refine ⟨ht4.hC, fun {_} hU => (ht4.cont hU).congr fun t _ => by dsimp [opM]; ring,
      fun {_} hU => (ht4.diff hU).congr fun t _ => by dsimp [opM]; ring,
      fun {_} hU t ht => by
        simpa only [opM, one_mul, zero_mul, sub_zero] using ht4.val hU t ht,
      fun {_ _ _} hU₁ hU₂ hM hD t ht => by
        simpa only [opM, one_mul, zero_mul, sub_zero] using ht4.var hU₁ hU₂ hM hD t ht⟩
  exact ht4'.mono_order ha hb hab (by norm_num)

/-! ## 2. Exact degree 1–4 + `skewQ` cancellation for `forceMean - cubicMain` -/

lemma forceMean_sub_cubicMain_starVal {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_0 C_0 : ℝ, 1024 ≤ b_0 ∧ 1 ≤ C_0 ∧ ∀ {a b R_u : ℝ},
      0 < a → b_0 ≤ b → a * b ≤ 1 / 2 → 0 ≤ R_u → R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 →
      StarValSpec a b R_u ((10 : ℝ) / 3) C_0 (fun U t => forceMean P a U t - cubicMain a U t) := by
  obtain ⟨b_v, C_v, hbv1024, hCv1, hv_all⟩ := vSol_exists_endVal_and_symm P
  obtain ⟨C_J, hCJ1, hJ_all⟩ := vJet123_specs P
  obtain ⟨b_b, _, C_b, hbb1024, _, hCb1, hb_all⟩ := vSol_jet3_bootstrap P
  let b_0 : ℝ := max b_v b_b
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  let Cf : ℝ := 2 * C_amp
  have hCf_nn : 0 ≤ Cf := by positivity
  let Ce : ℝ := |eps| / 9
  have hCe_nn : 0 ≤ Ce := by positivity
  let C_q1 : ℝ := Ce * (2 * Cf)
  let C_dv2 : ℝ := C_J + 2 * Cf * C_J + Ce * (2 * (2 * Cf * C_J + 2 * Cf * C_J))
  let C_dv2a : ℝ := C_J + 2 * Cf * C_J
  let C_dv3 : ℝ := C_J + (2 * Cf * C_dv2a + (1 / 2) * (2 * Cf * (2 * C_J * (C_J + Cf))))
  let C_M : ℝ := 2 * Cf * C_J + 2 * Cf * C_dv2 +
    (1 / 2) * (2 * Cf * (2 * C_q1 * C_q1 + 2 * C_J * (C_J + Cf + C_q1))) +
    2 * Cf * C_dv3 + (2 * Cf * (2 * C_J * C_J) + 2 * Cf * (2 * Cf * C_dv2a)) +
    (1 / 6) * (2 * Cf * (2 * C_J * (2 * C_J * C_J + 2 * C_J * Cf + 2 * Cf * Cf)))
  let C_T : ℝ := 2 * Cf * C_b +
    (1 / 2) * (2 * Cf * (2 * C_b * (C_v + C_J + C_J) + 2 * C_J * C_J)) +
    (1 / 6) * (2 * Cf * (2 * C_b * (2 * C_v * C_v + 2 * C_v * C_J + 2 * C_J * C_J))) + C_b
  let C_0 : ℝ := max 1 (256 * (C_M + C_T))
  refine ⟨b_0, C_0, le_trans hbv1024 (le_max_left _ _), le_max_left _ _, ?_⟩
  intro a b R_u ha hb hab hRu hsmall
  have hbv : b_v ≤ b := (le_max_left _ _).trans hb; have hbb : b_b ≤ b := (le_max_right _ _).trans hb
  have hb1024 : 1024 ≤ b := hbv1024.trans hbv; have hb1 : 1 ≤ b := by linarith
  obtain ⟨ha1, hK64⟩ := a_rpow_small_of_b_ge_1024 ha hb1024 hab
  have hv_ev := (hv_all ha hbv hab hRu hsmall).1
  have hJ := hJ_all ha ha1 hb1 hab hRu hsmall
  obtain ⟨_, hd1, hd2, hd3, hrem4⟩ := hb_all ha hbb hab hRu hsmall
  have hfp := fp_jets ha hb1 hab hRu hsmall
  -- Frozen jet EndValSpecs
  let vf1U : UJet → ℂ → ZMod 3 → ℂ := fun U t r => vf1 (ampA a U t) (ampB a U t) r
  let vf2U : UJet → ℂ → ZMod 3 → ℂ := fun U t r => vf2 (ampA a U t) (ampB a U t) r
  let vf3U : UJet → ℂ → ZMod 3 → ℂ := fun U t r => vf3 (ampA a U t) (ampB a U t) r
  let q1U : UJet → ℂ → ZMod 3 → ℂ := fun U t r => -skewQ eps (fp0U' a U t) r
  let h1'U : UJet → ℂ → ZMod 3 → ℂ := fun U t r =>
    fp1U' a U t r * vf1U U t r + fp1U a U t r * (-projP (fp0U' a U t) r)
  have hneg_ev : ∀ {d C' : ℝ} {p q : ℂ} {f : UJet → ℂ → ℂ},
      EndValSpec a b R_u d C' p q f → EndValSpec a b R_u d C' (-p) (-q) (fun U t => -f U t) :=
    fun {_ _ p q _} hf => by
      have h := hf.const_mul (-1 : ℂ); rw [norm_neg, norm_one, one_mul] at h
      have hp : (-1 : ℂ) * p = -p := by ring
      have hq : (-1 : ℂ) * q = -q := by ring
      rw [hp, hq] at h; exact h.congr ha hab fun {_} _ t _ => by ring
  have hvf1 : ∀ r, EndValSpec a b R_u ((2 : ℝ) / 3) Cf
      (vf1 (endExp 1 a) (endExp (-1) a) r) (vf1 (endExp (-1) a) (endExp 1 a) r) (fun U t => vf1U U t r) :=
    fun r => hneg_ev (EndValSpec.projP_spec ha hb1 hab (fun s => (hfp s).1.toEndVal) r)
  have hfp0' : ∀ r, EndValSpec a b R_u ((5 : ℝ) / 3) Cf 0 0 (fun U t => fp0U' a U t r) := fun r => by
    have h := (hfp r).1.deriv1_toStarVal.toEndVal ha hb1 hab
    rwa [show (2 : ℝ) / 3 + 1 = 5 / 3 by norm_num] at h
  have hfp1' : ∀ r, EndValSpec a b R_u ((5 : ℝ) / 3) Cf 0 0 (fun U t => fp1U' a U t r) := fun r => by
    have h := (hfp r).2.1.deriv1_toStarVal.toEndVal ha hb1 hab
    rwa [show (2 : ℝ) / 3 + 1 = 5 / 3 by norm_num] at h
  have hq1 : ∀ r, EndValSpec a b R_u ((5 : ℝ) / 3) C_q1 0 0 (fun U t => q1U U t r) := fun r => by
    have h := hneg_ev (EndValSpec.skewQ_spec (eps := eps) ha hab hfp0' r)
    have hz : -skewQ eps (fun _ => (0 : ℂ)) r = 0 := by dsimp [skewQ]; ring
    rwa [hz] at h
  have hr1a : ∀ r, EndValSpec a b R_u ((5 : ℝ) / 3) C_J 0 0 (fun U t => vJet1 P a U t r - vf1U U t r) :=
    fun r => (hJ r).2.1.toEndVal ha hb1 hab
  have hr1b : ∀ r, EndValSpec a b R_u ((8 : ℝ) / 3) C_J 0 0
      (fun U t => vJet1 P a U t r - (vf1U U t r + q1U U t r)) := fun r =>
    ((hJ r).2.2.2.1.toEndVal ha hb1 hab).congr ha hab fun {_} _ t _ => by dsimp [vf1U, vf1, q1U, projP, avg3, fp0U]; ring
  have hr1' : ∀ r, EndValSpec a b R_u ((8 : ℝ) / 3) C_J 0 0
      (fun U t => vJet1' P a U t r - (-projP (fp0U' a U t) r)) :=
    fun r => (hJ r).2.2.1.toEndVal ha hb1 hab
  have hdv2 : ∀ r, EndValSpec a b R_u ((8 : ℝ) / 3) C_dv2 0 0
      (fun U t => vJet2 P a U t r - (vf2U U t r - projP (fun s => fp1U a U t s * q1U U t s) r -
        skewQ eps (h1'U U t) r)) := by
    have hfp1_r1b : ∀ s, EndValSpec a b R_u ((10 : ℝ) / 3) (2 * Cf * C_J) 0 0
        (fun U t => fp1U a U t s * (vJet1 P a U t s - (vf1U U t s + q1U U t s))) := fun s => by
      have h := (hfp s).2.1.toEndVal.mul ha hb1 hab (hr1b s)
      rw [show (2 : ℝ) / 3 + 8 / 3 = 10 / 3 by norm_num, mul_zero, mul_zero] at h; exact h
    have hdg1' : ∀ s, EndValSpec a b R_u ((10 : ℝ) / 3) (2 * Cf * C_J + 2 * Cf * C_J) 0 0
        (fun U t => gJet1' P a U t s - h1'U U t s) := fun s => by
      have t1 := (hfp1' s).mul ha hb1 hab (hr1a s)
      rw [show (5 : ℝ) / 3 + 5 / 3 = 10 / 3 by norm_num, mul_zero] at t1
      have t2 := (hfp s).2.1.toEndVal.mul ha hb1 hab (hr1' s)
      rw [show (2 : ℝ) / 3 + 8 / 3 = 10 / 3 by norm_num, mul_zero, mul_zero] at t2
      have hs := t1.add t2; rw [add_zero] at hs
      exact hs.congr ha hab fun {_} _ t _ => by dsimp [gJet1', h1'U]; ring
    intro r
    have hs1 := ((hJ r).2.2.2.2.2.2.1.toEndVal ha hb1 hab).mono_order ha ha1 hb1 hab (by norm_num : (8 : ℝ) / 3 ≤ 10 / 3)
    have hs2 := (hneg_ev (EndValSpec.projP_spec ha hb1 hab hfp1_r1b r)).mono_order ha ha1 hb1 hab (by norm_num : (8 : ℝ) / 3 ≤ 10 / 3)
    have hs3 := (hneg_ev (EndValSpec.skewQ_spec (eps := eps) ha hab hdg1' r)).mono_order ha ha1 hb1 hab (by norm_num : (8 : ℝ) / 3 ≤ 10 / 3)
    have hzP : -projP (fun _ => (0 : ℂ)) r = 0 := by dsimp [projP, avg3]; ring
    have hzQ : -skewQ eps (fun _ => (0 : ℂ)) r = 0 := by dsimp [skewQ]; ring
    rw [hzP] at hs2; rw [hzQ] at hs3
    have hsum := (hs1.add hs2).add hs3; simp only [add_zero] at hsum
    exact hsum.congr ha hab fun {_} _ t _ => by
      dsimp [vf2U, vf2, gJet1, projP, avg3, skewQ, fp1U]; ring
  have hdv2a : ∀ r, EndValSpec a b R_u ((7 : ℝ) / 3) C_dv2a 0 0
      (fun U t => vJet2 P a U t r - vf2U U t r) := by
    have hfp1_r1a : ∀ s, EndValSpec a b R_u ((7 : ℝ) / 3) (2 * Cf * C_J) 0 0
        (fun U t => fp1U a U t s * (vJet1 P a U t s - vf1U U t s)) := fun s => by
      have h := (hfp s).2.1.toEndVal.mul ha hb1 hab (hr1a s)
      rw [show (2 : ℝ) / 3 + 5 / 3 = 7 / 3 by norm_num] at h; simpa only [mul_zero] using h
    intro r
    have hs1 := (hJ r).2.2.2.2.2.1.toEndVal ha hb1 hab
    have hs2 := hneg_ev (EndValSpec.projP_spec ha hb1 hab hfp1_r1a r)
    have hzP : -projP (fun _ => (0 : ℂ)) r = 0 := by dsimp [projP, avg3]; ring
    rw [hzP] at hs2
    have hsum := hs1.add hs2; simp only [add_zero] at hsum
    exact hsum.congr ha hab fun {_} _ t _ => by dsimp [vf2U, vf2, gJet1, projP, avg3, fp1U]; ring
  have hdv3 : ∀ r, EndValSpec a b R_u 3 C_dv3 0 0
      (fun U t => vJet3 P a U t r - vf3U U t r) := by
    have hdg2 : ∀ s, EndValSpec a b R_u 3 (2 * Cf * C_dv2a + (1 / 2) * (2 * Cf * (2 * C_J * (C_J + Cf)))) 0 0
        (fun U t => gJet2 P a U t s - (fp1U a U t s * vf2U U t s + (1 / 2 : ℂ) * fp2U a U t s * (vf1U U t s) ^ 2)) := fun s => by
      have t1 := (hfp s).2.1.toEndVal.mul ha hb1 hab (hdv2a s)
      rw [show (2 : ℝ) / 3 + 7 / 3 = 3 by norm_num] at t1; simp only [mul_zero] at t1
      have hsq := (hr1a s).mul ha hb1 hab ((hJ s).1.toEndVal.add (hvf1 s))
      rw [show (5 : ℝ) / 3 + 2 / 3 = 7 / 3 by norm_num] at hsq; simp only [zero_mul] at hsq
      have t2 := ((hfp s).2.2.1.toEndVal.mul ha hb1 hab hsq).const_mul (1 / 2 : ℂ)
      rw [show (2 : ℝ) / 3 + 7 / 3 = 3 by norm_num, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at t2
      simp only [mul_zero] at t2
      have hs := t1.add t2; simp only [add_zero] at hs
      exact hs.congr ha hab fun {_} _ t _ => by dsimp [gJet2]; ring
    intro r
    have hs1 := (hJ r).2.2.2.2.2.2.2.2.toEndVal ha hb1 hab
    have hs2 := hneg_ev (EndValSpec.projP_spec ha hb1 hab hdg2 r)
    have hzP : -projP (fun _ => (0 : ℂ)) r = 0 := by dsimp [projP, avg3]; ring
    rw [hzP] at hs2
    have hsum := hs1.add hs2; simp only [add_zero] at hsum
    exact hsum.congr ha hab fun {_} _ t _ => by dsimp [vf3U, vf3, projP, avg3, fp1U, fp2U]; ring
  -- Main(r) - Main_frozen_and_skew(r) in EndValSpec (10 / 3) with 0, 0 endpoints
  have hM_spec : EndValSpec a b R_u ((10 : ℝ) / 3) C_M 0 0
      (fun U t => avg3 (fun r => fp0U a U t r + fp1U a U t r * vJet1 P a U t r +
        (fp1U a U t r * vJet2 P a U t r + (1 / 2 : ℂ) * (fp2U a U t r * (vJet1 P a U t r) ^ 2)) +
        (fp1U a U t r * vJet3 P a U t r + fp2U a U t r * vJet1 P a U t r * vJet2 P a U t r +
          (1 / 6 : ℂ) * (fp3U a U t r * (vJet1 P a U t r) ^ 3))) - cubicMain a U t) := by
    have hterm : ∀ r, EndValSpec a b R_u ((10 : ℝ) / 3) C_M 0 0
        (fun U t => fp1U a U t r * (vJet1 P a U t r - (vf1U U t r + q1U U t r)) +
          fp1U a U t r * (vJet2 P a U t r - (vf2U U t r - projP (fun s => fp1U a U t s * q1U U t s) r -
            skewQ eps (h1'U U t) r)) +
          (1 / 2 : ℂ) * (fp2U a U t r * (q1U U t r * q1U U t r +
            (vJet1 P a U t r - (vf1U U t r + q1U U t r)) * (vJet1 P a U t r + vf1U U t r + q1U U t r))) +
          fp1U a U t r * (vJet3 P a U t r - vf3U U t r) +
          (fp2U a U t r * ((vJet1 P a U t r - vf1U U t r) * vJet2 P a U t r) +
            fp2U a U t r * (vf1U U t r * (vJet2 P a U t r - vf2U U t r))) +
          (1 / 6 : ℂ) * (fp3U a U t r * ((vJet1 P a U t r - vf1U U t r) *
            ((vJet1 P a U t r) ^ 2 + vJet1 P a U t r * vf1U U t r + (vf1U U t r) ^ 2)))) := fun r => by
      have p1 := (hfp r).2.1.toEndVal.mul ha hb1 hab (hr1b r)
      rw [show (2 : ℝ) / 3 + 8 / 3 = 10 / 3 by norm_num, mul_zero, mul_zero] at p1
      have p2 := (hfp r).2.1.toEndVal.mul ha hb1 hab (hdv2 r)
      rw [show (2 : ℝ) / 3 + 8 / 3 = 10 / 3 by norm_num, mul_zero, mul_zero] at p2
      have hq1_sq := (hq1 r).mul ha hb1 hab (hq1 r)
      rw [show (5 : ℝ) / 3 + 5 / 3 = 10 / 3 by norm_num, mul_zero] at hq1_sq
      have hv1_sum := ((hJ r).1.toEndVal.add (hvf1 r)).add ((hq1 r).mono_order ha ha1 hb1 hab (by norm_num : (2 : ℝ) / 3 ≤ 5 / 3))
      have hr1b_prod := (hr1b r).mul ha hb1 hab hv1_sum
      rw [show (8 : ℝ) / 3 + 2 / 3 = 10 / 3 by norm_num, zero_mul, zero_mul] at hr1b_prod
      have p3 := (((hfp r).2.2.1.toEndVal.mul ha hb1 hab (hq1_sq.add hr1b_prod)).const_mul (1 / 2 : ℂ)).mono_order
        ha ha1 hb1 hab (by norm_num : (10 : ℝ) / 3 ≤ 2 / 3 + 10 / 3)
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at p3; simp only [add_zero, mul_zero] at p3
      have p4 := ((hfp r).2.1.toEndVal.mul ha hb1 hab (hdv3 r)).mono_order
        ha ha1 hb1 hab (by norm_num : (10 : ℝ) / 3 ≤ 2 / 3 + 3)
      simp only [mul_zero] at p4
      have p5a := ((hfp r).2.2.1.toEndVal.mul ha hb1 hab ((hr1a r).mul ha hb1 hab (hJ r).2.2.2.2.1.toEndVal)).mono_order
        ha ha1 hb1 hab (by norm_num : (10 : ℝ) / 3 ≤ 2 / 3 + (5 / 3 + 4 / 3))
      simp only [zero_mul, mul_zero] at p5a
      have p5b := ((hfp r).2.2.1.toEndVal.mul ha hb1 hab ((hvf1 r).mul ha hb1 hab (hdv2a r))).mono_order
        ha ha1 hb1 hab (by norm_num : (10 : ℝ) / 3 ≤ 2 / 3 + (2 / 3 + 7 / 3))
      simp only [mul_zero] at p5b
      have hsq123 := (((hJ r).1.toEndVal.mul ha hb1 hab (hJ r).1.toEndVal).add
        ((hJ r).1.toEndVal.mul ha hb1 hab (hvf1 r))).add ((hvf1 r).mul ha hb1 hab (hvf1 r))
      have p6 := (((hfp r).2.2.2.mul ha hb1 hab ((hr1a r).mul ha hb1 hab hsq123)).const_mul (1 / 6 : ℂ)).mono_order
        ha ha1 hb1 hab (by norm_num : (10 : ℝ) / 3 ≤ 2 / 3 + (5 / 3 + (2 / 3 + 2 / 3)))
      rw [show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num] at p6; simp only [zero_mul, mul_zero] at p6
      have hall := ((((p1.add p2).add p3).add p4).add (p5a.add p5b)).add p6
      simp only [add_zero] at hall
      exact hall.congr ha hab fun {_} _ t _ => by ring
    have havg := EndValSpec.avg3_spec ha hab hterm
    rw [show avg3 (fun _ => (0 : ℂ)) = 0 by dsimp [avg3]; ring] at havg
    refine havg.congr ha hab fun {U} _ t _ => ?_
    obtain ⟨hc1, -, hc2, hc3, hc4⟩ := forcePair_mean_cancellations (ampA a U t) (ampB a U t)
    have hsk2 := skewQ_self_orth eps (fp1U a U t)
    have hsk3 := skew_projP_degree3_cancel eps (fp0U a U t) (fp1U a U t) (fp2U a U t)
    set s : ℂ := phiStrip a t + U.2.1 t
    have hq1_eq : ∀ r, q1U U t r = -s * skewQ eps (fp1U a U t) r := fun r => by
      change -skewQ eps (fun k => s * fp1U a U t k) r = _
      rw [skewQ_const_mul, neg_mul]
    have hh1'_eq : ∀ r, h1'U U t r =
        -s * (fp2U a U t r * projP (fp0U a U t) r + fp1U a U t r * projP (fp1U a U t) r) := fun r => by
      change s * fp2U a U t r * (-projP (fp0U a U t) r) + fp1U a U t r *
        (-projP (fun k => s * fp1U a U t k) r) = _
      rw [projP_const_mul]
      ring
    have hlin_q1 : avg3 (fun r => fp1U a U t r * q1U U t r) = 0 := by
      have : avg3 (fun r => fp1U a U t r * q1U U t r) = -s * avg3 (fun r => fp1U a U t r * skewQ eps (fp1U a U t) r) := by
        rw [← avg3_const_mul]
        apply congrArg avg3
        funext r
        rw [hq1_eq, mul_left_comm]
      rw [this, hsk2, mul_zero]
    have hlin_deg3 : avg3 (fun r => fp1U a U t r * (-projP (fun k => fp1U a U t k * q1U U t k) r -
          skewQ eps (h1'U U t) r) + (1 / 2 : ℂ) * (fp2U a U t r * (2 * vf1U U t r * q1U U t r))) = 0 := by
      have hfactor : avg3 (fun r => fp1U a U t r * (-projP (fun k => fp1U a U t k * q1U U t k) r -
            skewQ eps (h1'U U t) r) + (1 / 2 : ℂ) * (fp2U a U t r * (2 * vf1U U t r * q1U U t r))) =
          s * avg3 (fun r =>
            fp1U a U t r * skewQ eps (fun k => fp2U a U t k * projP (fp0U a U t) k +
              fp1U a U t k * projP (fp1U a U t) k) r +
            fp1U a U t r * projP (fun k => fp1U a U t k * skewQ eps (fp1U a U t) k) r +
            fp2U a U t r * projP (fp0U a U t) r * skewQ eps (fp1U a U t) r) := by
        rw [← avg3_const_mul]
        apply congrArg avg3
        funext r
        have hq : (fun k => fp1U a U t k * q1U U t k) =
            (fun k => -s * (fp1U a U t k * skewQ eps (fp1U a U t) k)) := by
          funext k
          rw [hq1_eq, mul_left_comm]
        rw [hq, funext hh1'_eq, projP_const_mul, skewQ_const_mul, hq1_eq]
        rw [show vf1U U t r = -projP (fp0U a U t) r from rfl]
        ring
      rw [hfactor, hsk3, mul_zero]
    rw [cubicMain_eq_amp ha U t]
    have hdiff_id : avg3 (fun r => fp0U a U t r + fp1U a U t r * vJet1 P a U t r +
          (fp1U a U t r * vJet2 P a U t r + (1 / 2 : ℂ) * (fp2U a U t r * (vJet1 P a U t r) ^ 2)) +
          (fp1U a U t r * vJet3 P a U t r + fp2U a U t r * vJet1 P a U t r * vJet2 P a U t r +
            (1 / 6 : ℂ) * (fp3U a U t r * (vJet1 P a U t r) ^ 3))) -
        (Complex.I / 6) * ((ampA a U t) ^ 3 - (ampB a U t) ^ 3) -
        avg3 (fun r => fp1U a U t r * (vJet1 P a U t r - (vf1U U t r + q1U U t r)) +
          fp1U a U t r * (vJet2 P a U t r - (vf2U U t r - projP (fun k => fp1U a U t k * q1U U t k) r -
            skewQ eps (h1'U U t) r)) +
          (1 / 2 : ℂ) * (fp2U a U t r * (q1U U t r * q1U U t r +
            (vJet1 P a U t r - (vf1U U t r + q1U U t r)) * (vJet1 P a U t r + vf1U U t r + q1U U t r))) +
          fp1U a U t r * (vJet3 P a U t r - vf3U U t r) +
          (fp2U a U t r * ((vJet1 P a U t r - vf1U U t r) * vJet2 P a U t r) +
            fp2U a U t r * (vf1U U t r * (vJet2 P a U t r - vf2U U t r))) +
          (1 / 6 : ℂ) * (fp3U a U t r * ((vJet1 P a U t r - vf1U U t r) *
            ((vJet1 P a U t r) ^ 2 + vJet1 P a U t r * vf1U U t r + (vf1U U t r) ^ 2)))) =
        avg3 (fp0 (ampA a U t) (ampB a U t)) +
        avg3 (fun r => fp1 (ampA a U t) (ampB a U t) r * vf1 (ampA a U t) (ampB a U t) r) +
        avg3 (fun r => fp1U a U t r * q1U U t r) +
        (avg3 (fun r => fp1 (ampA a U t) (ampB a U t) r * vf2 (ampA a U t) (ampB a U t) r +
          (1 / 2 : ℂ) * fp2 (ampA a U t) (ampB a U t) r * (vf1 (ampA a U t) (ampB a U t) r) ^ 2) -
          (Complex.I / 6) * ((ampA a U t) ^ 3 - (ampB a U t) ^ 3)) +
        avg3 (fun r => fp1U a U t r * (-projP (fun k => fp1U a U t k * q1U U t k) r -
          skewQ eps (h1'U U t) r) + (1 / 2 : ℂ) * (fp2U a U t r * (2 * vf1U U t r * q1U U t r))) +
        avg3 (fun r => fp1 (ampA a U t) (ampB a U t) r * vf3 (ampA a U t) (ampB a U t) r +
          fp2 (ampA a U t) (ampB a U t) r * vf1 (ampA a U t) (ampB a U t) r * vf2 (ampA a U t) (ampB a U t) r +
          (1 / 6 : ℂ) * fp3 (ampA a U t) (ampB a U t) r * (vf1 (ampA a U t) (ampB a U t) r) ^ 3) := by
      rw [sub_right_comm, ← add_sub_assoc, sub_add_eq_add_sub, sub_add_eq_add_sub]
      apply congrArg (· - (Complex.I / 6) * ((ampA a U t) ^ 3 - (ampB a U t) ^ 3))
      simp only [← avg3_sub, ← avg3_add]
      apply congrArg avg3
      funext r
      dsimp only [fp0U, fp1U, fp2U, fp3U, vf1U, vf2U, vf3U]
      ring
    rw [hc1, hc2, hlin_q1, hc3, sub_self, hlin_deg3, hc4] at hdiff_id
    exact sub_eq_zero.mp (by simpa only [add_zero] using hdiff_id)
  -- Tail(r) = forcePair - Main(r) in EndValSpec (10 / 3), with avg3 endpoints = 0
  have hT_r : ∀ r, EndValSpec a b R_u ((10 : ℝ) / 3) C_T
      (forcePair (endExp 1 a) (endExp (-1) a) r (vEndPos a r) -
        (fp0 (endExp 1 a) (endExp (-1) a) r + fp1 (endExp 1 a) (endExp (-1) a) r * vf1 (endExp 1 a) (endExp (-1) a) r +
          (fp1 (endExp 1 a) (endExp (-1) a) r * vf2 (endExp 1 a) (endExp (-1) a) r +
            (1 / 2 : ℂ) * (fp2 (endExp 1 a) (endExp (-1) a) r * (vf1 (endExp 1 a) (endExp (-1) a) r) ^ 2)) +
          (fp1 (endExp 1 a) (endExp (-1) a) r * vf3 (endExp 1 a) (endExp (-1) a) r +
            fp2 (endExp 1 a) (endExp (-1) a) r * vf1 (endExp 1 a) (endExp (-1) a) r * vf2 (endExp 1 a) (endExp (-1) a) r +
            (1 / 6 : ℂ) * (fp3 (endExp 1 a) (endExp (-1) a) r * (vf1 (endExp 1 a) (endExp (-1) a) r) ^ 3))))
      (forcePair (endExp (-1) a) (endExp 1 a) r (vEndNeg a r) -
        (fp0 (endExp (-1) a) (endExp 1 a) r + fp1 (endExp (-1) a) (endExp 1 a) r * vf1 (endExp (-1) a) (endExp 1 a) r +
          (fp1 (endExp (-1) a) (endExp 1 a) r * vf2 (endExp (-1) a) (endExp 1 a) r +
            (1 / 2 : ℂ) * (fp2 (endExp (-1) a) (endExp 1 a) r * (vf1 (endExp (-1) a) (endExp 1 a) r) ^ 2)) +
          (fp1 (endExp (-1) a) (endExp 1 a) r * vf3 (endExp (-1) a) (endExp 1 a) r +
            fp2 (endExp (-1) a) (endExp 1 a) r * vf1 (endExp (-1) a) (endExp 1 a) r * vf2 (endExp (-1) a) (endExp 1 a) r +
            (1 / 6 : ℂ) * (fp3 (endExp (-1) a) (endExp 1 a) r * (vf1 (endExp (-1) a) (endExp 1 a) r) ^ 3))))
      (fun U t => forcePair (ampA a U t) (ampB a U t) r (vSol P a U t r) -
        (fp0U a U t r + fp1U a U t r * vJet1 P a U t r +
          (fp1U a U t r * vJet2 P a U t r + (1 / 2 : ℂ) * (fp2U a U t r * (vJet1 P a U t r) ^ 2)) +
          (fp1U a U t r * vJet3 P a U t r + fp2U a U t r * vJet1 P a U t r * vJet2 P a U t r +
            (1 / 6 : ℂ) * (fp3U a U t r * (vJet1 P a U t r) ^ 3)))) := fun r => by
    have t1 := (hfp r).2.1.toEndVal.mul ha hb1 hab (hd3 r)
    rw [show (2 : ℝ) / 3 + 8 / 3 = 10 / 3 by norm_num] at t1
    have hv_sum2 := ((hv_ev r).add (hJ r).1.toEndVal).add ((hJ r).2.2.2.2.1.toEndVal.mono_order ha ha1 hb1 hab (by norm_num : (2 : ℝ) / 3 ≤ 4 / 3))
    have hsq_a := (hd2 r).mul ha hb1 hab hv_sum2
    have hsq_b := (hJ r).2.2.2.2.1.toEndVal.mul ha hb1 hab (hJ r).2.2.2.2.1.toEndVal
    rw [show (2 : ℝ) + 2 / 3 = 8 / 3 by norm_num] at hsq_a
    rw [show (4 : ℝ) / 3 + 4 / 3 = 8 / 3 by norm_num] at hsq_b
    have hsq_t := hsq_a.add hsq_b
    have t2 := ((hfp r).2.2.1.toEndVal.mul ha hb1 hab hsq_t).const_mul (1 / 2 : ℂ)
    rw [show (2 : ℝ) / 3 + 8 / 3 = 10 / 3 by norm_num, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at t2
    have hvc := (((hv_ev r).mul ha hb1 hab (hv_ev r)).add ((hv_ev r).mul ha hb1 hab (hJ r).1.toEndVal)).add
      ((hJ r).1.toEndVal.mul ha hb1 hab (hJ r).1.toEndVal)
    have hcub_t := (hd1 r).mul ha hb1 hab hvc
    rw [show (4 : ℝ) / 3 + (2 / 3 + 2 / 3) = 8 / 3 by norm_num] at hcub_t
    have t3 := ((hfp r).2.2.2.mul ha hb1 hab hcub_t).const_mul (1 / 6 : ℂ)
    rw [show (2 : ℝ) / 3 + 8 / 3 = 10 / 3 by norm_num, show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num] at t3
    have hall := ((t1.add t2).add t3).add (hrem4 r)
    have hid : ∀ A B w u1 u2 u3 : ℂ,
        fp1 A B r * (w - (u1 + u2 + u3)) +
          (1 / 2 : ℂ) * (fp2 A B r * ((w - (u1 + u2)) * (w + u1 + u2) + u2 * u2)) +
          (1 / 6 : ℂ) * (fp3 A B r * ((w - u1) * (w * w + w * u1 + u1 * u1))) + fpRem4 A B r w =
        forcePair A B r w -
          (fp0 A B r + fp1 A B r * u1 + (fp1 A B r * u2 + (1 / 2 : ℂ) * (fp2 A B r * u1 ^ 2)) +
            (fp1 A B r * u3 + fp2 A B r * u1 * u2 + (1 / 6 : ℂ) * (fp3 A B r * u1 ^ 3))) :=
      fun A B w u1 u2 u3 => by rw [forcePair_eq_taylor3_add_fpRem4]; ring
    rw [hid, hid] at hall
    exact hall.congr ha hab fun {_} _ t _ => (hid _ _ _ _ _ _).symm
  have hT_avg := EndValSpec.avg3_spec ha hab hT_r
  have hT_ends : ∀ (A B : ℂ) (v : ZMod 3 → ℂ),
      avg3 (fun r => forcePair A B r (v r)) = 0 →
      (Complex.I / 6) * (A ^ 3 - B ^ 3) = 0 →
      avg3 (fun r => forcePair A B r (v r) -
        (fp0 A B r + fp1 A B r * vf1 A B r +
          (fp1 A B r * vf2 A B r + (1 / 2 : ℂ) * (fp2 A B r * (vf1 A B r) ^ 2)) +
          (fp1 A B r * vf3 A B r + fp2 A B r * vf1 A B r * vf2 A B r +
            (1 / 6 : ℂ) * (fp3 A B r * (vf1 A B r) ^ 3)))) = 0 := fun A B v hfv hcub => by
    obtain ⟨c1, -, c2, c3, c4⟩ := forcePair_mean_cancellations A B
    have hsp : avg3 (fun r => forcePair A B r (v r) -
          (fp0 A B r + fp1 A B r * vf1 A B r +
            (fp1 A B r * vf2 A B r + (1 / 2 : ℂ) * (fp2 A B r * (vf1 A B r) ^ 2)) +
            (fp1 A B r * vf3 A B r + fp2 A B r * vf1 A B r * vf2 A B r +
              (1 / 6 : ℂ) * (fp3 A B r * (vf1 A B r) ^ 3)))) =
        avg3 (fun r => forcePair A B r (v r)) - avg3 (fp0 A B) - avg3 (fun r => fp1 A B r * vf1 A B r) -
        avg3 (fun r => fp1 A B r * vf2 A B r + (1 / 2 : ℂ) * fp2 A B r * (vf1 A B r) ^ 2) -
        avg3 (fun r => fp1 A B r * vf3 A B r + fp2 A B r * vf1 A B r * vf2 A B r +
          (1 / 6 : ℂ) * fp3 A B r * (vf1 A B r) ^ 3) := by dsimp [avg3]; ring
    rw [hsp, hfv, c1, c2, c3, hcub, c4]; ring
  have hv_fp_p : avg3 (fun r => forcePair (endExp 1 a) (endExp (-1) a) r (vEndPos a r)) = 0 := by
    have heq : (fun r => forcePair (endExp 1 a) (endExp (-1) a) r (vEndPos a r)) =
        frozenForce (2 * a ^ ((2 : ℝ) / 3)) (Real.pi / 3 : ℂ) (vFrozen (2 * a ^ ((2 : ℝ) / 3)) (Real.pi / 3 : ℂ)) := by
      ext r; exact (forcePair_endExp_eq_frozenForce a r (vEndPos a)).1
    rw [heq]; exact (vFrozen_symmetries hK64).2.2.2.1
  have hv_fp_n : avg3 (fun r => forcePair (endExp (-1) a) (endExp 1 a) r (vEndNeg a r)) = 0 := by
    have heq : (fun r => forcePair (endExp (-1) a) (endExp 1 a) r (vEndNeg a r)) =
        frozenForce (2 * a ^ ((2 : ℝ) / 3)) (-(Real.pi / 3 : ℂ)) (vFrozen (2 * a ^ ((2 : ℝ) / 3)) (-(Real.pi / 3 : ℂ))) := by
      ext r; exact (forcePair_endExp_eq_frozenForce a r (vEndNeg a)).2
    rw [heq]; exact (vFrozen_symmetries hK64).2.2.2.2
  rw [hT_ends _ _ _ hv_fp_p (cubicMain_end_zero a).1,
    hT_ends _ _ _ hv_fp_n (cubicMain_end_zero a).2] at hT_avg
  have hMT0 := hM_spec.add hT_avg; rw [add_zero] at hMT0
  have hMT : EndValSpec a b R_u ((10 : ℝ) / 3) (C_M + C_T) 0 0 (fun U t => forceMean P a U t - cubicMain a U t) :=
    hMT0.congr ha hab fun {_} _ t _ => by dsimp [forceMean, avg3]; ring
  have hstar := hMT.toStarVal_of_ends_zero ha hb1 hab
  have hle : 256 * (C_M + C_T) ≤ C_0 := le_max_right _ _
  exact ⟨hstar.hC.trans hle, hstar.cont, hstar.diff,
    fun {_} hU t ht => (hstar.val hU t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (rhoS_pos ha hb1 hab ht).le _)) (tailL_pos ha.le t).le),
    fun {_ _ _} hU₁ hU₂ hM hD t ht => (hstar.var hU₁ hU₂ hM hD t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM)
        (Real.rpow_nonneg (rhoS_pos ha hb1 hab ht).le _)) (tailL_pos ha.le t).le)⟩

/-! ## 3. Main `remMean` theorem (bounds + odd/real symmetries) and real frozen comparison -/

theorem remMean_spec_and_symmetries {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_m C_m : ℝ, 1024 ≤ b_m ∧ 1 ≤ C_m ∧ ∀ {a b R_u : ℝ},
      0 < a → b_m ≤ b → a * b ≤ 1 / 2 → 0 ≤ R_u → R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 →
      StarValSpec a b R_u ((10 : ℝ) / 3) C_m (remMean P a) ∧
      ∀ {U : UJet}, MemUBall a b R_u U →
        (∀ z ∈ stripS a b, U.1 (-z) = -U.1 z) →
        (∀ x : ℝ, starRingEnd ℂ (U.1 (x : ℂ)) = U.1 (x : ℂ)) →
        (∀ t ∈ stripS a b, remMean P a U (-t) = -remMean P a U t) ∧
        (∀ x : ℝ, (remMean P a U (x : ℂ)).im = 0) := by
  obtain ⟨b_v, _, hbv1024, _, hv_all⟩ := vSol_exists_endVal_and_symm P
  obtain ⟨b_0, C_0, hb01024, hC01, hR0⟩ := forceMean_sub_cubicMain_starVal P
  obtain ⟨C_cm, hCcm_nn, hcm⟩ := opM_cubicMain_sub_starVal P
  obtain ⟨C_Ms, hCMs_nn, hMconv⟩ := StarValSpec.conv P.rapid_M (by norm_num : (0 : ℝ) ≤ 10 / 3)
  let b_m : ℝ := max b_v b_0
  let C_m : ℝ := max 1 (C_Ms * C_0 + C_cm)
  refine ⟨b_m, C_m, le_trans hbv1024 (le_max_left _ _), le_max_left _ _, ?_⟩
  intro a b R_u ha hb hab hRu hsmall
  have hbv : b_v ≤ b := (le_max_left _ _).trans hb; have hb0 : b_0 ≤ b := (le_max_right _ _).trans hb
  have hb1024 : 1024 ≤ b := hbv1024.trans hbv; have hb1 : 1 ≤ b := by linarith
  obtain ⟨ha1, _⟩ := a_rpow_small_of_b_ge_1024 ha hb1024 hab
  have hr0 := hR0 ha hb0 hab hRu hsmall
  have hM_r0 := hMconv ha ha1 hb1 hab hr0
  have hM_cm := hcm ha ha1 hb1 hab hRu hsmall
  have hsum := hM_r0.add hM_cm
  have hKn : Integrable (fun τ : ℝ => ‖P.K_M τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow P.rapid_M le_rfl
  have hsplit : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b,
      opM P (fun z => forceMean P a U z - cubicMain a U z) t + (opM P (cubicMain a U) t - cubicMain a U t) =
        remMean P a U t := fun {U} hU t ht => by
    have hcm_c : ContinuousOn (cubicMain a U) (stripS a b) := by
      have hA_c := (ampA_ampB_jet2 ha hb1 hab hRu hsmall).1.cont hU |>.1
      have hB_c := (ampA_ampB_jet2 ha hb1 hab hRu hsmall).2.cont hU |>.1
      exact (((hA_c.pow 3).sub (hB_c.pow 3)).const_mul (Complex.I / 6)).congr fun z _ => cubicMain_eq_amp ha U z
    have hcm_b : ∀ z ∈ stripS a b, ‖cubicMain a U z‖ ≤ 2 * C_amp ^ 3 := fun z hz => by
      have hr1 : 1 ≤ rhoS a z := hb1.trans (b_le_rhoS ha hab hz)
      have hA_b := ((ampA_ampB_jet2 ha hb1 hab hRu hsmall).1.val hU z hz).1.trans
        (mul_le_of_le_one_right (by unfold C_amp; positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
      have hB_b := ((ampA_ampB_jet2 ha hb1 hab hRu hsmall).2.val hU z hz).1.trans
        (mul_le_of_le_one_right (by unfold C_amp; positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
      rw [cubicMain_eq_amp ha U z, norm_mul, norm_div, Complex.norm_I, show ‖(6 : ℂ)‖ = 6 by norm_num]
      have hsub : ‖(ampA a U z) ^ 3 - (ampB a U z) ^ 3‖ ≤ 2 * C_amp ^ 3 := by
        calc ‖(ampA a U z) ^ 3 - (ampB a U z) ^ 3‖
            ≤ ‖(ampA a U z) ^ 3‖ + ‖(ampB a U z) ^ 3‖ := norm_sub_le _ _
          _ = ‖ampA a U z‖ ^ 3 + ‖ampB a U z‖ ^ 3 := by rw [norm_pow, norm_pow]
          _ ≤ C_amp ^ 3 + C_amp ^ 3 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hA_b 3)
              (pow_le_pow_left₀ (norm_nonneg _) hB_b 3)
          _ = 2 * C_amp ^ 3 := by ring
      have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
      linarith [pow_nonneg hCamp_nn 3]
    have hr0_b : ∀ z ∈ stripS a b, ‖forceMean P a U z - cubicMain a U z‖ ≤ C_0 := fun z hz => by
      have hr1 : 1 ≤ rhoS a z := hb1.trans (b_le_rhoS ha hab hz)
      exact ((hr0.val hU z hz).trans (mul_le_mul (mul_le_of_le_one_right hr0.hC
        (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num))) (tailL_le_one ha.le z)
        (tailL_pos ha.le z).le hr0.hC)).trans_eq (mul_one _)
    have hint1 : Integrable (fun τ : ℝ => P.K_M τ * (forceMean P a U (t - (τ : ℂ)) - cubicMain a U (t - (τ : ℂ)))) volume :=
      (hKn.const_mul C_0).mono'
        ((P.rapid_M.1.mul ((hr0.cont hU).comp_continuous (continuous_const.sub Complex.continuous_ofReal)
          fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable)
        (Eventually.of_forall fun τ => by
          rw [norm_mul, mul_comm C_0]; exact mul_le_mul_of_nonneg_left (hr0_b _ (sub_real_mem_stripS ht τ)) (norm_nonneg _))
    have hint2 : Integrable (fun τ : ℝ => P.K_M τ * cubicMain a U (t - (τ : ℂ))) volume :=
      (hKn.const_mul (2 * C_amp ^ 3)).mono'
        ((P.rapid_M.1.mul (hcm_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
          fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable)
        (Eventually.of_forall fun τ => by
          rw [norm_mul, mul_comm (2 * C_amp ^ 3)]; exact mul_le_mul_of_nonneg_left (hcm_b _ (sub_real_mem_stripS ht τ)) (norm_nonneg _))
    have hadd_op : opM P (fun z => forceMean P a U z - cubicMain a U z) t + opM P (cubicMain a U) t =
        opM P (forceMean P a U) t := by
      unfold opM opK; rw [← integral_add hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
    unfold remMean; rw [← hadd_op]; ring
  have hle : C_Ms * C_0 + C_cm ≤ C_m := le_max_right _ _
  refine ⟨⟨hsum.hC.trans hle,
    fun {_} hU => (hsum.cont hU).congr fun t ht => (hsplit hU t ht).symm,
    fun {_} hU => (hsum.diff hU).congr fun t ht => (hsplit hU t ((openStripS_props ha hab).2.2.2.2 ht)).symm,
    fun {_} hU t ht => by
      rw [← hsplit hU t ht]
      exact (hsum.val hU t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (rhoS_pos ha hb1 hab ht).le _)) (tailL_pos ha.le t).le),
    fun {_ _ _} hU₁ hU₂ hM hD t ht => by
      rw [← hsplit hU₁ t ht, ← hsplit hU₂ t ht]
      exact (hsum.var hU₁ hU₂ hM hD t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM)
          (Real.rpow_nonneg (rhoS_pos ha hb1 hab ht).le _)) (tailL_pos ha.le t).le)⟩, ?_⟩
  intro U hU hoddU hrealU
  obtain ⟨hoddA, hrealA, hfp_sin⟩ := ampA_ampB_symmetries ha hb1 hoddU hrealU
  obtain ⟨hoddV, hrealV⟩ := ((hv_all ha hbv hab hRu hsmall).2 hU).2.2.2.2.2 hoddU hrealU
  have hcm_odd : ∀ t ∈ stripS a b, cubicMain a U (-t) = -cubicMain a U t := fun t ht => by
    rw [cubicMain_eq_amp ha U (-t), cubicMain_eq_amp ha U t, (hoddA t ht).1, (hoddA t ht).2]; ring
  have hcm_real : ∀ x : ℝ, (cubicMain a U (x : ℂ)).im = 0 := fun x => by
    apply Complex.conj_eq_iff_im.mp
    rw [cubicMain_eq_amp ha U (x : ℂ)]
    simp only [map_mul, map_div₀, map_sub, map_pow, Complex.conj_I, map_ofNat, (hrealA x).1, (hrealA x).2]
    ring
  have hfm_odd : ∀ z ∈ stripS a b, forceMean P a U (-z) = -forceMean P a U z := fun z hz => by
    have hpt : ∀ r : ZMod 3,
        forcePair (ampA a U (-z)) (ampB a U (-z)) r (vSol P a U (-z) r) =
        -forcePair (ampA a U z) (ampB a U z) (-r) (vSol P a U z (-r)) := fun r => by
      have hv := hoddV z hz (-r); rw [neg_neg] at hv
      rw [(hoddA z hz).1, (hoddA z hz).2, hv]; unfold forcePair
      simp only [mul_neg, neg_mul, neg_neg]; ring
    dsimp [forceMean, avg3]; rw [hpt 0, hpt 1, hpt 2]
    simp only [show (-0 : ZMod 3) = 0 by decide, show (-1 : ZMod 3) = 2 by decide,
      show (-2 : ZMod 3) = 1 by decide]; ring
  have hfm_real : ∀ x : ℝ, (forceMean P a U (x : ℂ)).im = 0 := fun x => by
    have hpt : ∀ r : ZMod 3, (forcePair (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r (vSol P a U (x : ℂ) r)).im = 0 := fun r => by
      rw [hfp_sin x r]
      have hf := fStrip_ofReal a x
      have harg : phase3 r (fStrip a (x : ℂ) + U.1 (x : ℂ)) + vSol P a U (x : ℂ) r =
          (((r.val : ℝ) * omega3 + (4 * Real.arctan (Real.exp (a * x)) - Real.pi) / 3 +
            (U.1 (x : ℂ)).re + (vSol P a U (x : ℂ) r).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [phase3, hf]; ring
        · simp [phase3, hf, Complex.conj_eq_iff_im.mp (hrealU x), hrealV x r]
      rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
      exact Complex.ofReal_im _
    have hdiv3 : ∀ w : ℂ, (w / 3).im = w.im / 3 := fun w => by
      rw [div_eq_mul_inv, show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im]
      simp [div_eq_mul_inv]
    dsimp [forceMean, avg3]; rw [hdiv3, Complex.add_im, Complex.add_im, hpt 0, hpt 1, hpt 2]; norm_num
  exact ⟨fun t ht => by unfold remMean; rw [(opM_symmetries P).2 hfm_odd t ht, hcm_odd t ht]; ring,
    fun x => by unfold remMean; rw [Complex.sub_im, (opM_symmetries (a := a) (b := b) P).1 hfm_real x, hcm_real x, sub_self]⟩

end R01
end Splitting
end SmallParameterStandardMap
