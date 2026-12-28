module

public import SmallParameterStandardMap.Rigidity.R10.Step1a0_LiftHelpers
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# Track 5 (`R10`, Stage 1a1, `≤ 600` lines): Compact Pesin Blocks & Frame Continuity

Shared hyperbolic foundation for `R10`, `R09`, and `R24`:
1. `PesinTuple A d χ₀ ε C` and `PesinBlock A d χ₀ ε C`: compact closed hyperbolic Pesin blocks
   defined directly from two-sided cocycle inequalities on unit vectors `(E, Y)`.
2. `pesinTuple_dir_unique` & `pesinTuple_frame_nhds`: uniqueness of stable/unstable unit directions
   up to sign on `PesinTuple`, giving automatic local continuity of oriented frames.
3. `exists_pesinBlock_pos_area`: countable exhaustion of `scheduleRegSet A d` by rational Pesin
   blocks, extracting a positive-area compact Pesin block inside any positive-area regular set.
-/
set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open Filter Set MeasureTheory Topology
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

/-! ### 1. Compact Pesin blocks `PesinTuple` and `PesinBlock` -/

/-- Closed two-sided hyperbolic Pesin tuple `(z, E, Y)` with unit vectors `E, Y`, uniform
transversality `C⁻¹ ≤ |det2 E Y|`, and uniform exponential rates `(χ₀ - ε/2, χ₀ + ε)`. -/
def PesinTuple (A : ℝ) (d : SineSchedule) (χ₀ ε C : ℝ) :
    Set ((Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  { p |
    norm2 p.2.1 = 1 ∧ norm2 p.2.2 = 1 ∧ C⁻¹ ≤ |det2 p.2.1 p.2.2| ∧
    (∀ m : ℕ,
      C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ)) ≤
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.1) ∧
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.1) ≤
        C * Real.exp ((χ₀ + ε) * (m : ℝ))) ∧
    (∀ m : ℕ,
      C⁻¹ * Real.exp (-(χ₀ + ε) * (m : ℝ)) ≤
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.2) ∧
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.2) ≤
        C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ))) ∧
    (∀ m : ℕ,
      C⁻¹ * Real.exp (-(χ₀ + ε) * (m : ℝ)) ≤
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.1) ∧
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.1) ≤
        C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ))) ∧
    (∀ m : ℕ,
      C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ)) ≤
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.2) ∧
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.2) ≤
        C * Real.exp ((χ₀ + ε) * (m : ℝ))) }

/-- Compact Pesin block `PesinBlock A d χ₀ ε C`: projection of `PesinTuple` to phase space. -/
def PesinBlock (A : ℝ) (d : SineSchedule) (χ₀ ε C : ℝ) :
    Set (Fin d.period × RadianTorus) :=
  Prod.fst '' PesinTuple A d χ₀ ε C

lemma isClosed_pesinTuple (A : ℝ) (d : SineSchedule) (χ₀ ε C : ℝ) :
    IsClosed (PesinTuple A d χ₀ ε C) := by
  have hE : Continuous (fun p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hY : Continuous (fun p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hfwd : ∀ m : ℕ, Continuous (fun p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) =>
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) :=
    fun m => (continuous_cocycleProdGen (continuous_scheduleMap A d)
      (continuous_scheduleDerivMat A d) m).comp continuous_fst
  have hbwd : ∀ m : ℕ, Continuous (fun p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) =>
      cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) :=
    fun m => (continuous_cocycleProdGen (continuous_scheduleInvMap A d)
      (continuous_scheduleInvDerivMat A d) m).comp continuous_fst
  have hcl_norm : ∀ {f : ((Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ},
      Continuous f → ∀ lo hi : ℝ, IsClosed { p | lo ≤ norm2 (f p) ∧ norm2 (f p) ≤ hi } :=
    fun hf lo hi => (isClosed_le continuous_const (continuous_norm2.comp hf)).inter
      (isClosed_le (continuous_norm2.comp hf) continuous_const)
  have h1 : IsClosed { p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) | norm2 p.2.1 = 1 } :=
    isClosed_eq (continuous_norm2.comp hE) continuous_const
  have h2 : IsClosed { p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) | norm2 p.2.2 = 1 } :=
    isClosed_eq (continuous_norm2.comp hY) continuous_const
  have h3 : IsClosed { p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) |
      C⁻¹ ≤ |det2 p.2.1 p.2.2| } :=
    isClosed_le continuous_const (continuous_abs.comp (continuous_det2.comp (hE.prodMk hY)))
  have h4 : IsClosed (⋂ m : ℕ, { p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) |
      C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ)) ≤
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.1) ∧
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.1) ≤
        C * Real.exp ((χ₀ + ε) * (m : ℝ)) }) :=
    isClosed_iInter fun m => hcl_norm (continuous_matApp_pair.comp ((hfwd m).prodMk hE)) _ _
  have h5 : IsClosed (⋂ m : ℕ, { p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) |
      C⁻¹ * Real.exp (-(χ₀ + ε) * (m : ℝ)) ≤
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.2) ∧
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.2) ≤
        C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ)) }) :=
    isClosed_iInter fun m => hcl_norm (continuous_matApp_pair.comp ((hfwd m).prodMk hY)) _ _
  have h6 : IsClosed (⋂ m : ℕ, { p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) |
      C⁻¹ * Real.exp (-(χ₀ + ε) * (m : ℝ)) ≤
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.1) ∧
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.1) ≤
        C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ)) }) :=
    isClosed_iInter fun m => hcl_norm (continuous_matApp_pair.comp ((hbwd m).prodMk hE)) _ _
  have h7 : IsClosed (⋂ m : ℕ, { p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) |
      C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ)) ≤
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.2) ∧
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.2) ≤
        C * Real.exp ((χ₀ + ε) * (m : ℝ)) }) :=
    isClosed_iInter fun m => hcl_norm (continuous_matApp_pair.comp ((hbwd m).prodMk hY)) _ _
  have heq : PesinTuple A d χ₀ ε C =
      { p | norm2 p.2.1 = 1 } ∩ ({ p | norm2 p.2.2 = 1 } ∩
      ({ p | C⁻¹ ≤ |det2 p.2.1 p.2.2| } ∩
      ((⋂ m : ℕ, { p | C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ)) ≤
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.1) ∧
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.1) ≤
          C * Real.exp ((χ₀ + ε) * (m : ℝ)) }) ∩
      ((⋂ m : ℕ, { p | C⁻¹ * Real.exp (-(χ₀ + ε) * (m : ℝ)) ≤
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.2) ∧
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1 m) p.2.2) ≤
          C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ)) }) ∩
      ((⋂ m : ℕ, { p | C⁻¹ * Real.exp (-(χ₀ + ε) * (m : ℝ)) ≤
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.1) ∧
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.1) ≤
          C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ)) }) ∩
      (⋂ m : ℕ, { p | C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ)) ≤
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.2) ∧
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1 m) p.2.2) ≤
          C * Real.exp ((χ₀ + ε) * (m : ℝ)) })))))) := by
    ext p; simp only [PesinTuple, mem_inter_iff, mem_iInter]; rfl
  rw [heq]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))

lemma isCompact_pesinTuple (A : ℝ) (d : SineSchedule) (χ₀ ε C : ℝ) :
    IsCompact (PesinTuple A d χ₀ ε C) := by
  have hcomp : IsCompact ((univ : Set (Fin d.period × RadianTorus)) ×ˢ
      ({ v : ℝ × ℝ | norm2 v = 1 } ×ˢ { v : ℝ × ℝ | norm2 v = 1 })) :=
    (isCompact_phaseSpace_univ d).prod (isCompact_unitCircle2.prod isCompact_unitCircle2)
  refine hcomp.of_isClosed_subset (isClosed_pesinTuple A d χ₀ ε C) fun p hp => ?_
  exact ⟨mem_univ _, hp.1, hp.2.1⟩

lemma isCompact_pesinBlock (A : ℝ) (d : SineSchedule) (χ₀ ε C : ℝ) :
    IsCompact (PesinBlock A d χ₀ ε C) :=
  (isCompact_pesinTuple A d χ₀ ε C).image continuous_fst

lemma measurableSet_pesinBlock (A : ℝ) (d : SineSchedule) (χ₀ ε C : ℝ) :
    MeasurableSet (PesinBlock A d χ₀ ε C) :=
  (isCompact_pesinBlock A d χ₀ ε C).isClosed.measurableSet

lemma pesinTuple_sign_flip {A : ℝ} {d : SineSchedule} {χ₀ ε C : ℝ}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ}
    (hp : (z, E, Y) ∈ PesinTuple A d χ₀ ε C) {sE sY : ℝ}
    (hsE : |sE| = 1) (hsY : |sY| = 1) :
    (z, sE • E, sY • Y) ∈ PesinTuple A d χ₀ ε C := by
  rcases hp with ⟨hE1, hY1, hdet, hEf, hYf, hEb, hYb⟩
  refine ⟨by rw [norm2_smul', hsE, one_mul]; exact hE1,
    by rw [norm2_smul', hsY, one_mul]; exact hY1, ?_, ?_, ?_, ?_, ?_⟩
  · have h : det2 (sE • E) (sY • Y) = sE * sY * det2 E Y := by simp [det2]; ring
    rw [h, abs_mul, abs_mul, hsE, hsY, one_mul, one_mul]; exact hdet
  · intro m; rw [matApp_smul, norm2_smul', hsE, one_mul]; exact hEf m
  · intro m; rw [matApp_smul, norm2_smul', hsY, one_mul]; exact hYf m
  · intro m; rw [matApp_smul, norm2_smul', hsE, one_mul]; exact hEb m
  · intro m; rw [matApp_smul, norm2_smul', hsY, one_mul]; exact hYb m

/-! ### 2. Uniqueness of directions and local continuity of frames on `PesinTuple` -/

/-- Exponential growth contradiction helper: if `c_lo * exp(r m) ≤ c_hi * exp(-r m)` for all `m`
with `r > 0` and `c_lo > 0`, then `False`. -/
lemma false_of_exp_le_neg_exp {r c_lo c_hi : ℝ} (hr : 0 < r) (hlo : 0 < c_lo)
    (hall : ∀ m : ℕ, c_lo * Real.exp (r * (m : ℝ)) ≤ c_hi * Real.exp (-r * (m : ℝ))) :
    False := by
  have hgrow : Tendsto (fun m : ℕ => Real.exp ((2 * r) * (m : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop)
  obtain ⟨m, hm⟩ := (hgrow.eventually_gt_atTop (c_hi / c_lo)).exists
  have hmul := mul_le_mul_of_nonneg_right (hall m) (Real.exp_pos (r * (m : ℝ))).le
  have he1 : Real.exp (r * (m : ℝ)) * Real.exp (r * (m : ℝ)) = Real.exp ((2 * r) * (m : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-r * (m : ℝ)) * Real.exp (r * (m : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hle : c_lo * Real.exp ((2 * r) * (m : ℝ)) ≤ c_hi := by
    calc c_lo * Real.exp ((2 * r) * (m : ℝ))
        = c_lo * Real.exp (r * (m : ℝ)) * Real.exp (r * (m : ℝ)) := by rw [← he1]; ring
      _ ≤ c_hi * Real.exp (-r * (m : ℝ)) * Real.exp (r * (m : ℝ)) := hmul
      _ = c_hi := by rw [mul_assoc, he2, mul_one]
  have hgt : c_hi < c_lo * Real.exp ((2 * r) * (m : ℝ)) := by
    have := mul_lt_mul_of_pos_left hm hlo
    rwa [mul_div_cancel₀ _ hlo.ne'] at this
  linarith

/-- On `PesinTuple`, if `0 < ε`, `10 * ε < χ₀`, `0 < C`, then any two tuples at the same point `z`
have parallel unstable and stable unit vectors (`E₂ = ±E₁`, `Y₂ = ±Y₁`). -/
theorem pesinTuple_dir_unique {A : ℝ} {d : SineSchedule} {χ₀ ε C : ℝ}
    (hε : 0 < ε) (hχ : 10 * ε < χ₀) (hC : 0 < C)
    {z : Fin d.period × RadianTorus} {E₁ Y₁ E₂ Y₂ : ℝ × ℝ}
    (h1 : (z, E₁, Y₁) ∈ PesinTuple A d χ₀ ε C)
    (h2 : (z, E₂, Y₂) ∈ PesinTuple A d χ₀ ε C) :
    det2 E₁ E₂ = 0 ∧ det2 Y₁ Y₂ = 0 := by
  have hdet1 : det2 E₁ Y₁ ≠ 0 := by
    intro h0; have := h1.2.2.1; rw [h0, abs_zero] at this
    linarith [inv_pos.mpr hC]
  have hr : 0 < χ₀ - ε / 2 := by linarith
  constructor
  · have hdec := cramer_decomp hdet1 E₂
    set α := det2 E₂ Y₁ / det2 E₁ Y₁
    set β := det2 E₁ E₂ / det2 E₁ Y₁
    suffices hβ : β = 0 by exact (div_eq_zero_iff.mp hβ).resolve_right hdet1
    by_contra hβ
    refine false_of_exp_le_neg_exp hr (mul_pos (abs_pos.mpr hβ) (inv_pos.mpr hC))
      (c_hi := (1 + |α|) * C) fun m => ?_
    let M := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z m
    have happ : matApp M E₂ = α • matApp M E₁ + β • matApp M Y₁ := by
      conv_lhs => rw [hdec]; rw [matApp_add, matApp_smul, matApp_smul]
    have htri : |β| * norm2 (matApp M Y₁) ≤
        norm2 (matApp M E₂) + |α| * norm2 (matApp M E₁) := by
      have hrew : β • matApp M Y₁ = matApp M E₂ + (-α) • matApp M E₁ := by
        rw [happ]; ext <;> simp
      have := norm2_add_le' (matApp M E₂) ((-α) • matApp M E₁)
      rw [← hrew, norm2_smul', norm2_smul', abs_neg] at this; exact this
    calc |β| * C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ))
        = |β| * (C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ))) := by ring
      _ ≤ |β| * norm2 (matApp M Y₁) := mul_le_mul_of_nonneg_left (h1.2.2.2.2.2.2 m).1 (abs_nonneg _)
      _ ≤ norm2 (matApp M E₂) + |α| * norm2 (matApp M E₁) := htri
      _ ≤ C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ)) +
          |α| * (C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ))) :=
          add_le_add (h2.2.2.2.2.2.1 m).2 (mul_le_mul_of_nonneg_left (h1.2.2.2.2.2.1 m).2 (abs_nonneg _))
      _ = (1 + |α|) * C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ)) := by ring
  · have hdec := cramer_decomp hdet1 Y₂
    set α := det2 Y₂ Y₁ / det2 E₁ Y₁
    set β := det2 E₁ Y₂ / det2 E₁ Y₁
    suffices hα : α = 0 by
      have h0 : det2 Y₂ Y₁ = 0 := (div_eq_zero_iff.mp hα).resolve_right hdet1
      have hskew : det2 Y₁ Y₂ = -det2 Y₂ Y₁ := by simp [det2]; ring
      rw [hskew, h0, neg_zero]
    by_contra hα
    refine false_of_exp_le_neg_exp hr (mul_pos (abs_pos.mpr hα) (inv_pos.mpr hC))
      (c_hi := (1 + |β|) * C) fun m => ?_
    let M := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z m
    have happ : matApp M Y₂ = α • matApp M E₁ + β • matApp M Y₁ := by
      conv_lhs => rw [hdec]; rw [matApp_add, matApp_smul, matApp_smul]
    have htri : |α| * norm2 (matApp M E₁) ≤
        norm2 (matApp M Y₂) + |β| * norm2 (matApp M Y₁) := by
      have hrew : α • matApp M E₁ = matApp M Y₂ + (-β) • matApp M Y₁ := by
        rw [happ]; ext <;> simp
      have := norm2_add_le' (matApp M Y₂) ((-β) • matApp M Y₁)
      rw [← hrew, norm2_smul', norm2_smul', abs_neg] at this; exact this
    calc |α| * C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ))
        = |α| * (C⁻¹ * Real.exp ((χ₀ - ε / 2) * (m : ℝ))) := by ring
      _ ≤ |α| * norm2 (matApp M E₁) := mul_le_mul_of_nonneg_left (h1.2.2.2.1 m).1 (abs_nonneg _)
      _ ≤ norm2 (matApp M Y₂) + |β| * norm2 (matApp M Y₁) := htri
      _ ≤ C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ)) +
          |β| * (C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ))) :=
          add_le_add (h2.2.2.2.2.1 m).2 (mul_le_mul_of_nonneg_left (h1.2.2.2.2.1 m).2 (abs_nonneg _))
      _ = (1 + |β|) * C * Real.exp (-(χ₀ - ε / 2) * (m : ℝ)) := by ring

lemma eq_or_eq_neg_of_unit_det2_zero {u v : ℝ × ℝ}
    (hu : norm2 u = 1) (hv : norm2 v = 1) (hdet : det2 u v = 0) :
    v = u ∨ v = -u := by
  have hu2 : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu; rw [norm2, normSq2, Real.sq_sqrt (by positivity), one_pow] at this; exact this
  have hv2 : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hv; rw [norm2, normSq2, Real.sq_sqrt (by positivity), one_pow] at this; exact this
  have hdot2 : (u.1 * v.1 + u.2 * v.2) ^ 2 = 1 := by
    have h0 : u.1 * v.2 - u.2 * v.1 = 0 := hdet
    nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  rcases sq_eq_one_iff.mp hdot2 with hpos | hneg
  · left
    have hsum : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 = 0 := by nlinarith
    ext <;> nlinarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
  · right
    have hsum : (v.1 + u.1) ^ 2 + (v.2 + u.2) ^ 2 = 0 := by nlinarith
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> nlinarith [sq_nonneg (v.1 + u.1), sq_nonneg (v.2 + u.2)]

/-- Local continuity of oriented frames on `PesinBlock`: around any `(z₀, E₀, Y₀) ∈ PesinTuple`,
there is an open neighborhood `V` of `z₀` such that every `z ∈ PesinBlock ∩ V` admits an oriented
tuple `(z, E, Y) ∈ PesinTuple` within `δ` of `(E₀, Y₀)`. -/
theorem pesinTuple_frame_nhds {A : ℝ} {d : SineSchedule} {χ₀ ε C : ℝ}
    (hε : 0 < ε) (hχ : 10 * ε < χ₀) (hC : 0 < C)
    {z₀ : Fin d.period × RadianTorus} {E₀ Y₀ : ℝ × ℝ}
    (hp₀ : (z₀, E₀, Y₀) ∈ PesinTuple A d χ₀ ε C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set (Fin d.period × RadianTorus), IsOpen V ∧ z₀ ∈ V ∧
      ∀ z ∈ PesinBlock A d χ₀ ε C ∩ V,
        ∃ E Y : ℝ × ℝ, (z, E, Y) ∈ PesinTuple A d χ₀ ε C ∧
          norm2 (E - E₀) < δ ∧ norm2 (Y - Y₀) < δ := by
  let Bad : Set ((Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    PesinTuple A d χ₀ ε C ∩
      { p | (δ ≤ norm2 (p.2.1 - E₀) ∧ δ ≤ norm2 (-p.2.1 - E₀)) ∨
            (δ ≤ norm2 (p.2.2 - Y₀) ∧ δ ≤ norm2 (-p.2.2 - Y₀)) }
  have hBad_cl : IsClosed Bad := by
    have hE : Continuous (fun p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hY : Continuous (fun p : (Fin d.period × RadianTorus) × (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) :=
      continuous_snd.comp continuous_snd
    refine (isClosed_pesinTuple A d χ₀ ε C).inter ?_
    exact ((isClosed_le continuous_const (continuous_norm2.comp (hE.sub continuous_const))).inter
      (isClosed_le continuous_const (continuous_norm2.comp (hE.neg.sub continuous_const)))).union
      ((isClosed_le continuous_const (continuous_norm2.comp (hY.sub continuous_const))).inter
      (isClosed_le continuous_const (continuous_norm2.comp (hY.neg.sub continuous_const))))
  have hBad_comp : IsCompact Bad :=
    (isCompact_pesinTuple A d χ₀ ε C).of_isClosed_subset hBad_cl inter_subset_left
  let Kbad : Set (Fin d.period × RadianTorus) := Prod.fst '' Bad
  have hKbad_cl : IsClosed Kbad := (hBad_comp.image continuous_fst).isClosed
  have hz₀_not : z₀ ∉ Kbad := by
    rintro ⟨⟨z, E, Y⟩, ⟨hp, hfar⟩, rfl⟩
    obtain ⟨hEdet, hYdet⟩ := pesinTuple_dir_unique hε hχ hC hp₀ hp
    have hEeq := eq_or_eq_neg_of_unit_det2_zero hp₀.1 hp.1 hEdet
    have hYeq := eq_or_eq_neg_of_unit_det2_zero hp₀.2.1 hp.2.1 hYdet
    rcases hfar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hEeq with hEq | hEq
      · rw [hEq, sub_self, (norm2_eq_zero_iff' 0).mpr rfl] at h1; linarith
      · rw [hEq, neg_neg, sub_self, (norm2_eq_zero_iff' 0).mpr rfl] at h2; linarith
    · rcases hYeq with hEq | hEq
      · rw [hEq, sub_self, (norm2_eq_zero_iff' 0).mpr rfl] at h1; linarith
      · rw [hEq, neg_neg, sub_self, (norm2_eq_zero_iff' 0).mpr rfl] at h2; linarith
  refine ⟨Kbadᶜ, hKbad_cl.isOpen_compl, hz₀_not, fun z ⟨hzP, hzV⟩ => ?_⟩
  obtain ⟨⟨z', E, Y⟩, hp, rfl⟩ := hzP
  have hnot_bad : (z', E, Y) ∉ Bad := fun hb => hzV ⟨(z', E, Y), hb, rfl⟩
  have hnot_far : ¬ ((δ ≤ norm2 (E - E₀) ∧ δ ≤ norm2 (-E - E₀)) ∨
      (δ ≤ norm2 (Y - Y₀) ∧ δ ≤ norm2 (-Y - Y₀))) :=
    fun hf => hnot_bad ⟨hp, hf⟩
  push Not at hnot_far
  rcases hnot_far with ⟨hE_or, hY_or⟩
  obtain ⟨sE, hsE_abs, hsE_lt⟩ : ∃ sE : ℝ, |sE| = 1 ∧ norm2 (sE • E - E₀) < δ := by
    by_cases h : norm2 (E - E₀) < δ
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨-1, by simp, by simpa [neg_one_smul] using hE_or (not_lt.mp h)⟩
  obtain ⟨sY, hsY_abs, hsY_lt⟩ : ∃ sY : ℝ, |sY| = 1 ∧ norm2 (sY • Y - Y₀) < δ := by
    by_cases h : norm2 (Y - Y₀) < δ
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨-1, by simp, by simpa [neg_one_smul] using hY_or (not_lt.mp h)⟩
  exact ⟨sE • E, sY • Y, pesinTuple_sign_flip hp hsE_abs hsY_abs, hsE_lt, hsY_lt⟩

/-! ### 3. Exhaustion of `scheduleRegSet` by countable rational Pesin blocks -/

private lemma exists_const_exp_bounds_of_tendsto_log_div {f : ℕ → ℝ} {L α β : ℝ}
    (hpos : ∀ m, 0 < f m)
    (hlim : Tendsto (fun m : ℕ => Real.log (f m) / (m : ℝ)) atTop (𝓝 L))
    (hα : α < L) (hβ : L < β) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ,
      (M : ℝ)⁻¹ * Real.exp (α * (m : ℝ)) ≤ f m ∧ f m ≤ (M : ℝ) * Real.exp (β * (m : ℝ)) := by
  have hev1 : ∀ᶠ m : ℕ in atTop, α < Real.log (f m) / (m : ℝ) :=
    hlim.eventually (lt_mem_nhds hα)
  have hev2 : ∀ᶠ m : ℕ in atTop, Real.log (f m) / (m : ℝ) < β :=
    hlim.eventually (gt_mem_nhds hβ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hev1.and hev2))
  let S : Finset ℕ := Finset.range N
  have hS0 : 0 ∈ S := by
    simp only [S, Finset.mem_range]
    exact Nat.pos_of_ne_zero (fun h0 => by subst h0; have := (hN 0 le_rfl).1; omega)
  let B_lo : ℝ := S.sup' ⟨0, hS0⟩ (fun m : ℕ => Real.exp (α * (m : ℝ)) / f m)
  let B_hi : ℝ := S.sup' ⟨0, hS0⟩ (fun m : ℕ => f m / Real.exp (β * (m : ℝ)))
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (max B_lo B_hi))
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    exact_mod_cast this.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  refine ⟨M, hM1, fun m => ?_⟩
  by_cases hm : m < N
  · have hmS : m ∈ S := Finset.mem_range.mpr hm
    have h1 : Real.exp (α * (m : ℝ)) / f m ≤ (M : ℝ) :=
      (Finset.le_sup' (f := fun k : ℕ => Real.exp (α * (k : ℝ)) / f k) hmS).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans hM.le))
    have h2 : f m / Real.exp (β * (m : ℝ)) ≤ (M : ℝ) :=
      (Finset.le_sup' (f := fun k : ℕ => f k / Real.exp (β * (k : ℝ))) hmS).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hM.le))
    constructor
    · rw [inv_mul_le_iff₀ hM_pos]
      have := (div_le_iff₀ (hpos m)).mp h1
      linarith
    · exact (div_le_iff₀ (Real.exp_pos _)).mp h2
  · obtain ⟨hm1, hlo, hhi⟩ := hN m (not_lt.mp hm)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hMinv : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hMge1
    constructor
    · have hlt : α * (m : ℝ) < Real.log (f m) := (lt_div_iff₀ hm_pos).mp hlo
      have hexp : Real.exp (α * (m : ℝ)) ≤ f m := by
        rw [← Real.exp_log (hpos m)]; exact (Real.exp_lt_exp.mpr hlt).le
      calc (M : ℝ)⁻¹ * Real.exp (α * (m : ℝ))
          ≤ 1 * Real.exp (α * (m : ℝ)) := mul_le_mul_of_nonneg_right hMinv (Real.exp_pos _).le
        _ = Real.exp (α * (m : ℝ)) := one_mul _
        _ ≤ f m := hexp
    · have hlt : Real.log (f m) < β * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hhi
      have hexp : f m ≤ Real.exp (β * (m : ℝ)) := by
        rw [← Real.exp_log (hpos m)]; exact (Real.exp_lt_exp.mpr hlt).le
      calc f m ≤ Real.exp (β * (m : ℝ)) := hexp
        _ = 1 * Real.exp (β * (m : ℝ)) := (one_mul _).symm
        _ ≤ (M : ℝ) * Real.exp (β * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hMge1 (Real.exp_pos _).le

lemma mem_pesinBlock_of_isScheduleRegular {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) :
    ∃ (q : { q : ℚ // 0 < q }) (M : ℕ), 1 ≤ M ∧
      z ∈ PesinBlock A d (q.1 : ℝ) ((q.1 : ℝ) / 40) (M : ℝ) := by
  rcases hreg with ⟨hχ, hdet, hEf, hYf, hEb, hYb⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (80 / 81 : ℝ) * χ < χ by linarith)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
  set χ₀ : ℝ := (q : ℝ)
  set ε : ℝ := χ₀ / 40
  have hlo : χ₀ - ε / 2 < χ := by dsimp [χ₀, ε]; linarith
  have hhi : χ < χ₀ + ε := by dsimp [χ₀, ε]; linarith
  have hE_ne : E ≠ 0 := fun h0 => hdet (by simp [h0, det2])
  have hY_ne : Y ≠ 0 := fun h0 => hdet (by simp [h0, det2])
  have hEn_pos : 0 < norm2 E := lt_of_le_of_ne (norm2_nonneg' E) (Ne.symm (fun h0 =>
    hE_ne ((norm2_eq_zero_iff' E).mp h0)))
  have hYn_pos : 0 < norm2 Y := lt_of_le_of_ne (norm2_nonneg' Y) (Ne.symm (fun h0 =>
    hY_ne ((norm2_eq_zero_iff' Y).mp h0)))
  let Eu : ℝ × ℝ := (norm2 E)⁻¹ • E
  let Yu : ℝ × ℝ := (norm2 Y)⁻¹ • Y
  have hEu1 : norm2 Eu = 1 := by
    rw [norm2_smul', abs_of_pos (inv_pos.mpr hEn_pos), inv_mul_cancel₀ hEn_pos.ne']
  have hYu1 : norm2 Yu = 1 := by
    rw [norm2_smul', abs_of_pos (inv_pos.mpr hYn_pos), inv_mul_cancel₀ hYn_pos.ne']
  have hdet_u : det2 Eu Yu ≠ 0 := by
    have h : det2 Eu Yu = (norm2 E)⁻¹ * (norm2 Y)⁻¹ * det2 E Y := by simp [Eu, Yu, det2]; ring
    rw [h]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hEn_pos.ne') (inv_ne_zero hYn_pos.ne')) hdet
  have hmat_pos : ∀ (T : ℕ → Matrix (Fin 2) (Fin 2) ℝ), (∀ m, (T m).det = 1) →
      ∀ {v : ℝ × ℝ}, norm2 v = 1 → ∀ m, 0 < norm2 (matApp (T m) v) := by
    intro T hTd v hv m
    refine lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm fun h0 => ?_)
    have hv0 : matApp (T m) v = 0 := (norm2_eq_zero_iff' _).mp h0
    have hinv : (T m)⁻¹ * T m = 1 := Matrix.nonsing_inv_mul _ (by rw [hTd m]; exact isUnit_one)
    have : v = 0 := by
      calc v = matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) v := by ext <;> simp [matApp]
        _ = matApp ((T m)⁻¹ * T m) v := by rw [hinv]
        _ = matApp (T m)⁻¹ (matApp (T m) v) := matApp_mul_eq' _ _ _
        _ = 0 := by rw [hv0]; ext <;> simp [matApp]
    rw [this, (norm2_eq_zero_iff' 0).mpr rfl] at hv; norm_num at hv
  have hscale_lim : ∀ {T : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {v : ℝ × ℝ} {c L : ℝ},
      0 < c → (∀ m, 0 < norm2 (matApp (T m) v)) →
      Tendsto (fun m : ℕ => Real.log (norm2 (matApp (T m) v)) / (m : ℝ)) atTop (𝓝 L) →
      Tendsto (fun m : ℕ => Real.log (norm2 (matApp (T m) (c • v))) / (m : ℝ)) atTop (𝓝 L) := by
    intro T v c L hc hvp hlim
    have heq : (fun m : ℕ => Real.log (norm2 (matApp (T m) (c • v))) / (m : ℝ)) =
        fun m : ℕ => Real.log c / (m : ℝ) + Real.log (norm2 (matApp (T m) v)) / (m : ℝ) := by
      funext m
      rw [matApp_smul, norm2_smul', abs_of_pos hc, Real.log_mul hc.ne' (hvp m).ne', add_div]
    rw [heq]
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hlim
  have hdet_inv : ∀ m, (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z m).det = 1 := by
    intro m; induction m with
    | zero => simp [cocycleProdGen]
    | succ m ih => rw [cocycleProdGen, Matrix.det_mul, scheduleInvDerivMat_det, ih, one_mul]
  have hEf_u := hscale_lim (inv_pos.mpr hEn_pos)
    (fun m => by
      have := hmat_pos _ (cocycleProdGen_scheduleMap_det A d z) hEu1 m
      rwa [show matApp _ Eu = (norm2 E)⁻¹ • matApp _ E from matApp_smul _ _ _,
        norm2_smul', abs_of_pos (inv_pos.mpr hEn_pos), mul_pos_iff_of_pos_left (inv_pos.mpr hEn_pos)] at this)
    hEf
  have hYf_u := hscale_lim (inv_pos.mpr hYn_pos)
    (fun m => by
      have := hmat_pos _ (cocycleProdGen_scheduleMap_det A d z) hYu1 m
      rwa [show matApp _ Yu = (norm2 Y)⁻¹ • matApp _ Y from matApp_smul _ _ _,
        norm2_smul', abs_of_pos (inv_pos.mpr hYn_pos), mul_pos_iff_of_pos_left (inv_pos.mpr hYn_pos)] at this)
    hYf
  have hEb_u := hscale_lim (inv_pos.mpr hEn_pos)
    (fun m => by
      have := hmat_pos _ hdet_inv hEu1 m
      rwa [show matApp _ Eu = (norm2 E)⁻¹ • matApp _ E from matApp_smul _ _ _,
        norm2_smul', abs_of_pos (inv_pos.mpr hEn_pos), mul_pos_iff_of_pos_left (inv_pos.mpr hEn_pos)] at this)
    hEb
  have hYb_u := hscale_lim (inv_pos.mpr hYn_pos)
    (fun m => by
      have := hmat_pos _ hdet_inv hYu1 m
      rwa [show matApp _ Yu = (norm2 Y)⁻¹ • matApp _ Y from matApp_smul _ _ _,
        norm2_smul', abs_of_pos (inv_pos.mpr hYn_pos), mul_pos_iff_of_pos_left (inv_pos.mpr hYn_pos)] at this)
    hYb
  obtain ⟨M1, hM1, hb1⟩ := exists_const_exp_bounds_of_tendsto_log_div
    (α := χ₀ - ε / 2) (β := χ₀ + ε)
    (hmat_pos _ (cocycleProdGen_scheduleMap_det A d z) hEu1) hEf_u hlo hhi
  obtain ⟨M2, hM2, hb2⟩ := exists_const_exp_bounds_of_tendsto_log_div
    (α := -(χ₀ + ε)) (β := -(χ₀ - ε / 2))
    (hmat_pos _ (cocycleProdGen_scheduleMap_det A d z) hYu1) hYf_u (by linarith) (by linarith)
  obtain ⟨M3, hM3, hb3⟩ := exists_const_exp_bounds_of_tendsto_log_div
    (α := -(χ₀ + ε)) (β := -(χ₀ - ε / 2))
    (hmat_pos _ hdet_inv hEu1) hEb_u (by linarith) (by linarith)
  obtain ⟨M4, hM4, hb4⟩ := exists_const_exp_bounds_of_tendsto_log_div
    (α := χ₀ - ε / 2) (β := χ₀ + ε)
    (hmat_pos _ hdet_inv hYu1) hYb_u hlo hhi
  obtain ⟨M5, hM5⟩ := exists_nat_gt (|det2 Eu Yu|⁻¹)
  let M : ℕ := max (max (max M1 M2) (max M3 M4)) (max M5 1)
  have hM_ge : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hle_M : ∀ k, k ≤ M → 1 ≤ k → ((M : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ ∧ (k : ℝ) ≤ (M : ℝ)) := fun k hk hk1 =>
    ⟨inv_anti₀ (by positivity) (by exact_mod_cast hk), by exact_mod_cast hk⟩
  have h1M := hle_M M1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hM1
  have h2M := hle_M M2 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hM2
  have h3M := hle_M M3 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hM3
  have h4M := hle_M M4 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hM4
  refine ⟨⟨q, hq_rat⟩, M, hM_ge, ⟨(z, Eu, Yu), ⟨hEu1, hYu1, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩⟩
  · have hM5_le : (M5 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have hgt : |det2 Eu Yu|⁻¹ < (M : ℝ) := lt_of_lt_of_le hM5 hM5_le
    exact (inv_le_comm₀ hM_pos (abs_pos.mpr hdet_u)).mpr hgt.le
  · intro m; exact ⟨le_trans (mul_le_mul_of_nonneg_right h1M.1 (Real.exp_pos _).le) (hb1 m).1,
      le_trans (hb1 m).2 (mul_le_mul_of_nonneg_right h1M.2 (Real.exp_pos _).le)⟩
  · intro m; exact ⟨le_trans (mul_le_mul_of_nonneg_right h2M.1 (Real.exp_pos _).le) (hb2 m).1,
      le_trans (hb2 m).2 (mul_le_mul_of_nonneg_right h2M.2 (Real.exp_pos _).le)⟩
  · intro m; exact ⟨le_trans (mul_le_mul_of_nonneg_right h3M.1 (Real.exp_pos _).le) (hb3 m).1,
      le_trans (hb3 m).2 (mul_le_mul_of_nonneg_right h3M.2 (Real.exp_pos _).le)⟩
  · intro m; exact ⟨le_trans (mul_le_mul_of_nonneg_right h4M.1 (Real.exp_pos _).le) (hb4 m).1,
      le_trans (hb4 m).2 (mul_le_mul_of_nonneg_right h4M.2 (Real.exp_pos _).le)⟩

/-- Any positive-area subset of the regular set intersects some compact Pesin block
`PesinBlock A d χ₀ (χ₀ / 40) C` in positive area. -/
theorem exists_pesinBlock_pos_area {A : ℝ} {d : SineSchedule}
    {P : Set (Fin d.period × RadianTorus)} (hP_pos : 0 < scheduleArea d P)
    (hP_reg : ∀ z ∈ P, ∃ E Y : ℝ × ℝ, ∃ χ : ℝ, IsScheduleRegular A d z E Y χ) :
    ∃ (χ₀ C : ℝ), 0 < χ₀ ∧ 1 ≤ C ∧
      0 < scheduleArea d (P ∩ PesinBlock A d χ₀ (χ₀ / 40) C) := by
  have hcov : P ⊆ ⋃ (p : { q : ℚ // 0 < q } × { M : ℕ // 1 ≤ M }),
      (P ∩ PesinBlock A d (p.1.1 : ℝ) ((p.1.1 : ℝ) / 40) (p.2.1 : ℝ)) := by
    intro z hz
    obtain ⟨E, Y, χ, hreg⟩ := hP_reg z hz
    obtain ⟨q, M, hM, hmem⟩ := mem_pesinBlock_of_isScheduleRegular hreg
    exact mem_iUnion.mpr ⟨(q, ⟨M, hM⟩), hz, hmem⟩
  by_contra hall
  push Not at hall
  have hnull : scheduleArea d (⋃ (p : { q : ℚ // 0 < q } × { M : ℕ // 1 ≤ M }),
      (P ∩ PesinBlock A d (p.1.1 : ℝ) ((p.1.1 : ℝ) / 40) (p.2.1 : ℝ))) = 0 := by
    refine measure_iUnion_null fun p => le_antisymm ?_ bot_le
    exact hall (p.1.1 : ℝ) (p.2.1 : ℝ) (by exact_mod_cast p.1.2) (by exact_mod_cast p.2.2)
  exact hP_pos.ne' (measure_mono_null hcov hnull)

end SmallParameterStandardMap.Rigidity.R10
