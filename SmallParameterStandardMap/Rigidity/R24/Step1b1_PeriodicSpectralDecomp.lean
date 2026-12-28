module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3b2a_TailGronwall
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# Track 5 (`R24`, Stage 1b1): Periodic Saddle Regularity & Spectral Decomposition

Proves `periodic_saddle_spectral_decomp`: for any periodic saddle return
`(scheduleMap A d)^[n] p_tor = p_tor` with `0 < n` and
`2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace|`,
1. `p_tor ∈ scheduleRegSet A d`, and
2. there exists a stable multiplier `σ` with `0 < |σ| < 1` such that
   `scheduleLiftDerivIter A d i₀.val n p_lift = σ⁻¹ • 1 + (σ - σ⁻¹) • projMatS A d p_tor`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R24

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R09

private lemma exists_sl2_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {μ : ℝ} (hchar : μ ^ 2 - M.trace * μ + 1 = 0) (htr : 2 < |M.trace|) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ matApp M v = μ • v := by
  have htr_eq : M.trace = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact hdet
  by_cases h1 : (M 0 1, μ - M 0 0) ≠ (0, 0)
  · refine ⟨(M 0 1, μ - M 0 0), h1, ?_⟩
    ext <;> simp only [matApp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · ring
    · linear_combination -hdet_eq - hchar - μ * htr_eq
  · push Not at h1
    have h01 : M 0 1 = 0 := congrArg Prod.fst h1
    have h00 : M 0 0 = μ := by linarith [congrArg Prod.snd h1]
    by_cases h2 : (μ - M 1 1, M 1 0) ≠ (0, 0)
    · refine ⟨(μ - M 1 1, M 1 0), h2, ?_⟩
      ext <;> simp only [matApp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [h01, h00]; ring
      · ring
    · push Not at h2
      have h10 : M 1 0 = 0 := congrArg Prod.snd h2
      have h11 : M 1 1 = μ := by linarith [congrArg Prod.fst h2]
      have hlam2 : μ ^ 2 = 1 := by
        have := hdet_eq; rw [h00, h11, h01, h10] at this; linarith
      have htr2 : |M.trace| = 2 := by
        rw [htr_eq, h00, h11, show μ + μ = 2 * μ by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have habs : |μ| = 1 := by
          rcases sq_eq_one_iff.mp hlam2 with rfl | rfl <;> norm_num
        rw [habs, mul_one]
      linarith

private lemma matApp_pow_eig {M : Matrix (Fin 2) (Fin 2) ℝ} {v : ℝ × ℝ} {μ : ℝ}
    (heig : matApp M v = μ • v) (q : ℕ) :
    matApp (M ^ q) v = (μ ^ q) • v := by
  induction q with
  | zero => simp [matApp]
  | succ q ih =>
    rw [pow_succ', matApp_mul_eq', ih, matApp_smul, heig, smul_smul, pow_succ', mul_comm]

theorem periodic_saddle_spectral_decomp {A : ℝ} {d : SineSchedule}
    {i₀ : Fin d.period} {p_lift : ℝ × ℝ} {n : ℕ} (hn : 0 < n)
    (hper_tor : (scheduleMap A d)^[n] (i₀, radianLiftProj p_lift) = (i₀, radianLiftProj p_lift))
    (hhyp : 2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace|) :
    let p_tor := (i₀, radianLiftProj p_lift)
    let M := scheduleLiftDerivIter A d i₀.val n p_lift
    p_tor ∈ scheduleRegSet A d ∧
    ∃ σ : ℝ, 0 < |σ| ∧ |σ| < 1 ∧
      M = σ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (σ - σ⁻¹) • projMatS A d p_tor := by
  set p_tor := (i₀, radianLiftProj p_lift)
  set M := scheduleLiftDerivIter A d i₀.val n p_lift
  have hM_eq : M = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p_tor n :=
    scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ n p_lift
  have hM_det : M.det = 1 := by
    rw [hM_eq]
    have h := cocycleStep_det_one A d p_tor 0 n
    simpa [cocycleStep, orbitAt_zero] using h
  set τ := M.trace
  set s : ℝ := if 0 < τ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_tau : s * τ = |τ| := by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_nonpos (not_lt.mp h)]; ring
  have hdisc_pos : 0 < τ ^ 2 - 4 := by
    have : (2 : ℝ) ^ 2 < |τ| ^ 2 := by nlinarith [abs_nonneg τ, hhyp]
    rw [sq_abs] at this; linarith
  set D := Real.sqrt (τ ^ 2 - 4)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hdisc_pos
  have hD_sq : D ^ 2 = τ ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  set σ := (τ - s * D) / 2
  set σ_u := (τ + s * D) / 2
  have hprod_sig : σ * σ_u = 1 := by
    dsimp only [σ, σ_u]
    have : (τ - s * D) * (τ + s * D) = 4 := by
      calc (τ - s * D) * (τ + s * D) = τ ^ 2 - s ^ 2 * D ^ 2 := by ring
        _ = τ ^ 2 - 1 * (τ ^ 2 - 4) := by rw [hs_sq, hD_sq]
        _ = 4 := by ring
    linarith
  have hsum_sig : σ + σ_u = τ := by dsimp only [σ, σ_u]; ring
  have hsig_ne : σ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod_sig; norm_num at hprod_sig
  have hsigu_eq : σ_u = σ⁻¹ := eq_inv_of_mul_eq_one_right hprod_sig
  have hD_lt_abs : D < |τ| := by
    have h1 : D ^ 2 < |τ| ^ 2 := by rw [hD_sq, sq_abs]; linarith
    nlinarith [hD_pos, abs_nonneg τ]
  have habs_sig_eq : |σ| = (|τ| - D) / 2 := by
    have h1 : s * σ = (|τ| - D) / 2 := by
      dsimp only [σ]
      calc s * ((τ - s * D) / 2) = (s * τ - s ^ 2 * D) / 2 := by ring
        _ = (|τ| - D) / 2 := by rw [hs_tau, hs_sq, one_mul]
    have hpos : 0 < s * σ := by rw [h1]; linarith
    have habs_s : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    rw [← one_mul |σ|, ← habs_s, ← abs_mul, abs_of_pos hpos, h1]
  have habs_sig_pos : 0 < |σ| := abs_pos.mpr hsig_ne
  have habs_sig_lt1 : |σ| < 1 := by
    rw [habs_sig_eq]
    have h2 : |τ| - 2 < D := by
      have : (|τ| - 2) ^ 2 < D ^ 2 := by rw [hD_sq, ← sq_abs τ]; nlinarith [hhyp]
      nlinarith [hhyp, hD_pos]
    linarith
  have hchar_s : σ ^ 2 - τ * σ + 1 = 0 := by linear_combination -hprod_sig - σ * hsum_sig
  have hchar_u : σ_u ^ 2 - τ * σ_u + 1 = 0 := by linear_combination -hprod_sig - σ_u * hsum_sig
  obtain ⟨v_s, hvs_ne, hvs_eig⟩ := exists_sl2_eigenvector hM_det hchar_s hhyp
  obtain ⟨v_u, hvu_ne, hvu_eig⟩ := exists_sl2_eigenvector hM_det hchar_u hhyp
  have hsig_ne_u : σ ≠ σ_u := by
    intro heq
    have h1 : |σ| * |σ_u| = 1 := by rw [← abs_mul, hprod_sig, abs_one]
    rw [← heq] at h1; nlinarith [habs_sig_pos, habs_sig_lt1]
  have hdet_vu_vs : det2 v_u v_s ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hvs_ne h0
    have h1 : σ_u • (c • v_s) = σ • (c • v_s) := by
      calc σ_u • (c • v_s) = σ_u • v_u := by rw [hc]
        _ = matApp M v_u := hvu_eig.symm
        _ = c • matApp M v_s := by rw [hc, matApp_smul]
        _ = c • (σ • v_s) := by rw [hvs_eig]
        _ = σ • (c • v_s) := by rw [smul_smul, smul_smul, mul_comm]
    have h2 : (σ_u - σ) • v_u = 0 := by rw [sub_smul, hc, h1, sub_self]
    rcases smul_eq_zero.mp h2 with hd | hv0
    · exact hsig_ne_u (sub_eq_zero.mp hd).symm
    · exact hvu_ne hv0
  have hper_inv : (scheduleInvMap A d)^[n] p_tor = p_tor := by
    have h := congrArg ((scheduleInvMap A d)^[n]) hper_tor
    have hid : ∀ k z, (scheduleInvMap A d)^[k] ((scheduleMap A d)^[k] z) = z := fun k => by
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
          ih, scheduleInvMap_left_inv]
    rw [hid] at h; exact h.symm
  have hMinv_eq : Matrix.adjugate M =
      cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p_tor n := by
    have h1 : cocycleStep A d p_tor 0 (-(n : ℤ)) =
        cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p_tor n := by
      have hlt : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
      simp only [cocycleStep, hlt, ↓reduceIte, sub_neg_eq_add, zero_add, Int.toNat_natCast, orbitAt_zero]
    have h2 : cocycleStep A d p_tor (-(n : ℤ)) 0 = M := by
      have hle : -(n : ℤ) ≤ (0 : ℤ) := by omega
      have horb : orbitAt A d p_tor (-(n : ℤ)) = p_tor := by
        simp only [orbitAt, show ¬ (0 : ℤ) ≤ -(n : ℤ) by omega, ↓reduceIte, neg_neg, Int.toNat_natCast]
        exact hper_inv
      simp only [cocycleStep, hle, ↓reduceIte, sub_neg_eq_add, zero_add, Int.toNat_natCast, horb, hM_eq]
    have hmul2 : Matrix.adjugate M * M = 1 := by rw [Matrix.adjugate_mul, hM_det, one_smul]
    calc Matrix.adjugate M = Matrix.adjugate M * 1 := (Matrix.mul_one _).symm
      _ = Matrix.adjugate M * (M * cocycleStep A d p_tor 0 (-(n : ℤ))) := by
          have : M * cocycleStep A d p_tor 0 (-(n : ℤ)) = 1 := by
            rw [← h2, cocycleStep_comp, cocycleStep_self]
          rw [this]
      _ = (Matrix.adjugate M * M) * cocycleStep A d p_tor 0 (-(n : ℤ)) := (Matrix.mul_assoc _ _ _).symm
      _ = cocycleStep A d p_tor 0 (-(n : ℤ)) := by rw [hmul2, Matrix.one_mul]
      _ = cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p_tor n := h1
  have hvs_inv_eig : matApp (Matrix.adjugate M) v_s = σ_u • v_s := by
    have hmul : Matrix.adjugate M * M = 1 := by rw [Matrix.adjugate_mul, hM_det, one_smul]
    have h1 := congrArg (matApp (Matrix.adjugate M)) hvs_eig
    rw [← matApp_mul_eq', hmul, matApp_one, matApp_smul] at h1
    have h2 := congrArg (fun w => σ_u • w) h1.symm
    rw [smul_smul, mul_comm σ_u σ, hprod_sig, one_smul] at h2; exact h2
  have hvu_inv_eig : matApp (Matrix.adjugate M) v_u = σ • v_u := by
    have hmul : Matrix.adjugate M * M = 1 := by rw [Matrix.adjugate_mul, hM_det, one_smul]
    have h1 := congrArg (matApp (Matrix.adjugate M)) hvu_eig
    rw [← matApp_mul_eq', hmul, matApp_one, matApp_smul] at h1
    have h2 := congrArg (fun w => σ • w) h1.symm
    rw [smul_smul, hprod_sig, one_smul] at h2; exact h2
  have hrate : ∀ (f : Fin d.period × RadianTorus → Fin d.period × RadianTorus)
      (DM : Fin d.period × RadianTorus → Matrix (Fin 2) (Fin 2) ℝ)
      (P : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) (μ : ℝ),
      f^[n] p_tor = p_tor →
      cocycleProdGen f DM p_tor n = P →
      (∀ z, (DM z).det = 1) →
      v ≠ 0 → μ ≠ 0 → matApp P v = μ • v →
      Tendsto (fun k : ℕ => Real.log (norm2 (matApp (cocycleProdGen f DM p_tor k) v)) / (k : ℝ))
        atTop (𝓝 (Real.log |μ| / (n : ℝ))) := fun f DM P v μ hf hP hdet1 hv_ne hμ_ne heig => by
    have hmul_coc : ∀ a b z, cocycleProdGen f DM z (a + b) =
        cocycleProdGen f DM (f^[a] z) b * cocycleProdGen f DM z a := fun a b z => by
      induction b with
      | zero => simp [cocycleProdGen]
      | succ b ih =>
        rw [Nat.add_succ, cocycleProdGen, cocycleProdGen, ih, ← Matrix.mul_assoc,
          ← Function.iterate_add_apply, Nat.add_comm b a]
    have hpow : ∀ q : ℕ, cocycleProdGen f DM p_tor (q * n) = P ^ q := fun q => by
      induction q with
      | zero => simp [cocycleProdGen]
      | succ q ih =>
        rw [Nat.succ_mul, hmul_coc, ih]
        have hfq : f^[q * n] p_tor = p_tor := by
          clear ih; induction q with
          | zero => simp
          | succ q ihq => rw [Nat.succ_mul, Function.iterate_add_apply, hf, ihq]
        rw [hfq, hP, pow_succ']
    have hdet_coc : ∀ k, (cocycleProdGen f DM p_tor k).det = 1 := fun k => by
      induction k with
      | zero => simp [cocycleProdGen]
      | succ k ih => rw [cocycleProdGen, Matrix.det_mul, hdet1, ih, mul_one]
    have hrem_pos : ∀ r : ℕ, 0 < norm2 (matApp (cocycleProdGen f DM p_tor r) v) := fun r => by
      refine lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm fun h0 => hv_ne ?_)
      have hv0 := (norm2_eq_zero_iff' _).mp h0
      have h1 := matApp_mul_eq' (Matrix.adjugate (cocycleProdGen f DM p_tor r)) (cocycleProdGen f DM p_tor r) v
      rw [Matrix.adjugate_mul, hdet_coc r, one_smul, matApp_one, hv0] at h1
      exact h1.trans (by ext <;> simp [matApp])
    set B := ∑ r ∈ Finset.range n, |Real.log (norm2 (matApp (cocycleProdGen f DM p_tor r) v))|
    have hB_bd : ∀ r < n, |Real.log (norm2 (matApp (cocycleProdGen f DM p_tor r) v))| ≤ B := fun r hr => by
      dsimp only [B]
      exact Finset.single_le_sum (f := fun r => |Real.log (norm2 (matApp (cocycleProdGen f DM p_tor r) v))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr)
    have hnorm_eq : ∀ k : ℕ, norm2 (matApp (cocycleProdGen f DM p_tor k) v) =
        |μ| ^ (k / n) * norm2 (matApp (cocycleProdGen f DM p_tor (k % n)) v) := fun k => by
      have hdiv : k = (k / n) * n + k % n := by rw [mul_comm]; exact (Nat.div_add_mod k n).symm
      have hfq : f^[(k / n) * n] p_tor = p_tor := by
        induction (k / n) with
        | zero => simp
        | succ q ihq => rw [Nat.succ_mul, Function.iterate_add_apply, hf, ihq]
      conv_lhs => rw [hdiv, hmul_coc, hfq, hpow, matApp_mul_eq', matApp_pow_eig heig, matApp_smul,
        norm2_smul', abs_pow]
    have hsub_le : ∀ k : ℕ, 0 < k →
        |Real.log (norm2 (matApp (cocycleProdGen f DM p_tor k) v)) / (k : ℝ) -
          Real.log |μ| / (n : ℝ)| ≤ (B + abs (Real.log |μ|)) / (k : ℝ) := fun k hk => by
      rw [hnorm_eq k, Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr hμ_ne)) (hrem_pos _).ne',
        Real.log_pow]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdivR : ((k / n : ℕ) : ℝ) * (n : ℝ) + ((k % n : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod k n : (k / n) * n + k % n = k)
      have hrew : (((k / n : ℕ) : ℝ) * Real.log |μ| +
          Real.log (norm2 (matApp (cocycleProdGen f DM p_tor (k % n)) v))) / (k : ℝ) -
          Real.log |μ| / (n : ℝ) =
          (Real.log (norm2 (matApp (cocycleProdGen f DM p_tor (k % n)) v)) -
            (((k % n : ℕ) : ℝ) / (n : ℝ)) * Real.log |μ|) / (k : ℝ) := by
        field_simp [hk_pos.ne', hn_pos.ne']; linear_combination Real.log |μ| * hdivR
      rw [hrew, abs_div, abs_of_pos hk_pos]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have hmod_le : ((k % n : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (Nat.mod_lt k hn).le
      have h1 := abs_sub (Real.log (norm2 (matApp (cocycleProdGen f DM p_tor (k % n)) v)))
        ((((k % n : ℕ) : ℝ) / (n : ℝ)) * Real.log |μ|)
      have h2 : abs ((((k % n : ℕ) : ℝ) / (n : ℝ)) * Real.log |μ|) ≤ abs (Real.log |μ|) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right hmod_le (abs_nonneg _)).trans_eq (one_mul _)
      linarith [h1, h2, hB_bd (k % n) (Nat.mod_lt k hn)]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ => (B + abs (Real.log |μ|)) / (k : ℝ)) atTop (𝓝 0)))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    simpa [Real.norm_eq_abs] using hsub_le k (by omega)
  set χ := -Real.log |σ| / (n : ℝ)
  have hχ_pos : 0 < χ := div_pos (neg_pos.mpr (Real.log_neg habs_sig_pos habs_sig_lt1)) (Nat.cast_pos.mpr hn)
  have hlog_inv : Real.log |σ_u| = -Real.log |σ| := by
    rw [hsigu_eq, abs_inv, Real.log_inv]
  have hreg : IsScheduleRegular A d p_tor v_u v_s χ := by
    refine ⟨hχ_pos, hdet_vu_vs, ?_, ?_, ?_, ?_⟩
    · simpa only [hlog_inv] using hrate (scheduleMap A d) (scheduleDerivMat A d) M v_u σ_u hper_tor hM_eq.symm
        (fun z => by simp [scheduleDerivMat, Matrix.det_fin_two]) hvu_ne (by rw [hsigu_eq]; exact inv_ne_zero hsig_ne) hvu_eig
    · simpa only [χ, neg_div, neg_neg] using hrate (scheduleMap A d) (scheduleDerivMat A d) M v_s σ hper_tor hM_eq.symm
        (fun z => by simp [scheduleDerivMat, Matrix.det_fin_two]) hvs_ne hsig_ne hvs_eig
    · simpa only [χ, neg_div, neg_neg] using hrate (scheduleInvMap A d) (scheduleInvDerivMat A d) (Matrix.adjugate M) v_u σ
        hper_inv hMinv_eq.symm (fun z => by simp [scheduleInvDerivMat, scheduleDerivMat, Matrix.det_fin_two]) hvu_ne hsig_ne hvu_inv_eig
    · simpa only [hlog_inv] using hrate (scheduleInvMap A d) (scheduleInvDerivMat A d) (Matrix.adjugate M) v_s σ_u
        hper_inv hMinv_eq.symm (fun z => by simp [scheduleInvDerivMat, scheduleDerivMat, Matrix.det_fin_two]) hvs_ne
        (by rw [hsigu_eq]; exact inv_ne_zero hsig_ne) hvs_inv_eig
  have hp_reg : p_tor ∈ scheduleRegSet A d := ⟨v_u, v_s, χ, hreg⟩
  refine ⟨hp_reg, σ, habs_sig_pos, habs_sig_lt1, ?_⟩
  have hcol_s : det2 v_s (unitS A d p_tor) = 0 := by
    have hsel1 := scheduleSel_spec_of_regular hreg
    have hsel2 := scheduleSel_spec_of_regular (Classical.choose_spec (unitU_unitS_spec hp_reg).2.2.2)
    have hY_ne : scheduleYSel A d p_tor ≠ 0 := fun h0 => by
      have := hsel1.2.2.2.1; rw [h0] at this; simp [det2] at this
    exact det2_eq_zero_of_collinear_nz hY_ne
      (by rw [show det2 v_s _ = -det2 (scheduleYSel A d p_tor) v_s by unfold det2; ring, hsel1.2.1, neg_zero])
      (by rw [show det2 (unitS A d p_tor) _ = -det2 (scheduleYSel A d p_tor) (unitS A d p_tor) by unfold det2; ring,
        hsel2.2.1, neg_zero])
  have hcol_u : det2 v_u (unitU A d p_tor) = 0 := by
    have hsel1 := scheduleSel_spec_of_regular hreg
    have hsel2 := scheduleSel_spec_of_regular (Classical.choose_spec (unitU_unitS_spec hp_reg).2.2.2)
    have hE_ne : scheduleERaw A d p_tor ≠ 0 := fun h0 => by
      have := hsel1.2.2.2.1; rw [h0] at this; simp [det2] at this
    exact det2_eq_zero_of_collinear_nz hE_ne
      (by rw [show det2 v_u _ = -det2 (scheduleERaw A d p_tor) v_u by unfold det2; ring, hsel1.2.2.1, neg_zero])
      (by rw [show det2 (unitU A d p_tor) _ = -det2 (scheduleERaw A d p_tor) (unitU A d p_tor) by unfold det2; ring,
        hsel2.2.2.1, neg_zero])
  obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hvs_ne
    (by rw [show det2 (unitS A d p_tor) v_s = -det2 v_s (unitS A d p_tor) by unfold det2; ring, hcol_s, neg_zero])
  obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hvu_ne
    (by rw [show det2 (unitU A d p_tor) v_u = -det2 v_u (unitU A d p_tor) by unfold det2; ring, hcol_u, neg_zero])
  have hM_u : matApp M (unitU A d p_tor) = σ⁻¹ • unitU A d p_tor := by
    rw [hcu, matApp_smul, hvu_eig, hsigu_eq, smul_smul, smul_smul, mul_comm]
  have hM_s : matApp M (unitS A d p_tor) = σ • unitS A d p_tor := by
    rw [hcs, matApp_smul, hvs_eig, smul_smul, smul_smul, mul_comm]
  have hdet_us : det2 (unitU A d p_tor) (unitS A d p_tor) ≠ 0 := (unitU_unitS_spec hp_reg).2.2.1
  have heq_vec : ∀ w : ℝ × ℝ,
      matApp M w = matApp (σ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (σ - σ⁻¹) • projMatS A d p_tor) w := fun w => by
    have hdec := frame_decomp hdet_us w
    have hlin : ∀ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (x : ℝ × ℝ),
        matApp (a • P + b • Q) x = a • matApp P x + b • matApp Q x := fun P Q a b x => by
      ext <;> simp [matApp] <;> ring
    rw [hdec, matApp_add, matApp_smul, matApp_smul, hM_u, hM_s,
      hlin, matApp_one, matApp_add, matApp_smul, matApp_smul]
    unfold projMatS
    rw [projMatAlong_ker, projMatAlong_self hdet_us, smul_zero, zero_add]
    ext <;> simp <;> ring
  have h10 := heq_vec (1, 0)
  have h01 := heq_vec (0, 1)
  ext r s; fin_cases r <;> fin_cases s
  · simpa [matApp] using congrArg Prod.fst h10
  · simpa [matApp] using congrArg Prod.fst h01
  · simpa [matApp] using congrArg Prod.snd h10
  · simpa [matApp] using congrArg Prod.snd h01

end SmallParameterStandardMap.Rigidity.R24
