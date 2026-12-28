module

public import SmallParameterStandardMap.Excursions.AnalyticDiskTools
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Relative Analytic Transfer-Disk Reduction (`R06`, `R16` L68–75, `R17` L71)

Full measure-theoretic and holomorphic implementation of `R06` (`062adf3cf486762a`) and the
simultaneous exterior-window scale-`m` transfer-disk construction (`HasScaleTransferDisks`) for
any `ReturnGeomFamily`:

1. Two-sided section orbit `goodOrb F k z : ℤ → Torus` on `F.goodCarrier k`, shift equivariance,
   measurability, and `(F.sec k).prob` measure-preservation.
2. Bundled stage geometry `SectionStageData` along any sequence `ks n → 0` with converging
   normalized slopes, including outer-action backward sheet consistency via `F.centered_germ_limit`
   and sequential compactness.
3. Multi-step holomorphic germ continuation `(Φ, DΦ)` across `[L, R_idx]` (`L ≤ a ≤ R_idx`),
   forward and backward real branch consistency (up to a 2D Lebesgue-null inner-chart set via
   `MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`), and complex
   germ shift identity via `eqOn_cBall_of_real`.
4. One-step radius reduction `(1)` (`one_stage_radius_reduction`) via 2D rotated `(s, τ)` boxes,
   fiberwise Taylor root exclusion + Tonelli integration (`Measure.prod_apply_symm`), and
   `(4 D + 1)`-direction isotropic DFT reconstruction (`dft_isotropic_variation_bound`).
5. `b`-stage `R06` segment theorem (`exists_measurable_segment_transfer_disk`), deterministic
   short-segment continuation, and simultaneous centered `HasScaleTransferDisks`
   (`exists_measurable_centered_scaleTransferDisks`) with polynomial tail `O(L_cut^{-15})`.
-/

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter Metric
open scoped ENNReal BigOperators Topology Matrix

/-! ### 1. Two-sided section orbit `goodOrb` and translation of `HasScaleTransferDisks` -/

/-- Two-sided section orbit on `F.goodCarrier k`, iterating `(F.sec k).returnMap` for `t ≥ 0`
and `F.returnInv k` for `t < 0`. -/
noncomputable def goodOrb {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : Torus) : ℤ → Torus
  | Int.ofNat n => ((F.sec k).returnMap)^[n] z
  | Int.negSucc n => (F.returnInv k)^[n + 1] z

@[simp]
lemma goodOrb_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : Torus) :
    goodOrb F k z 0 = z := rfl

lemma goodOrb_natCast {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : Torus) (n : ℕ) :
    goodOrb F k z (n : ℤ) = ((F.sec k).returnMap)^[n] z := rfl

lemma goodOrb_neg_succ {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : Torus) (n : ℕ) :
    goodOrb F k z (-(n + 1 : ℤ)) = (F.returnInv k)^[n + 1] z := rfl

lemma goodOrb_mem {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hfwd : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap w ∈ F.goodCarrier k)
    (hinv : ∀ w ∈ F.goodCarrier k, F.returnInv k w ∈ F.goodCarrier k)
    {z : Torus} (hz : z ∈ F.goodCarrier k) (t : ℤ) :
    goodOrb F k z t ∈ F.goodCarrier k := by
  cases t with
  | ofNat n =>
    dsimp only [goodOrb]
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hfwd _ ih
  | negSucc n =>
    dsimp only [goodOrb]
    induction n with
    | zero => exact hinv z hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ ih

lemma goodOrb_succ {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hinv : ∀ w ∈ F.goodCarrier k, F.returnInv k w ∈ F.goodCarrier k)
    (hright : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap (F.returnInv k w) = w)
    {z : Torus} (hz : z ∈ F.goodCarrier k) (t : ℤ) :
    goodOrb F k z (t + 1) = (F.sec k).returnMap (goodOrb F k z t) := by
  cases t with
  | ofNat n =>
    have h1 : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
    rw [h1]
    dsimp only [goodOrb]
    exact Function.iterate_succ_apply' ((F.sec k).returnMap) n z
  | negSucc n =>
    cases n with
    | zero =>
      have h1 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h1, goodOrb_zero]
      dsimp only [goodOrb, Function.iterate_one]
      exact (hright z hz).symm
    | succ m =>
      have hm_mem : (F.returnInv k)^[m + 1] z ∈ F.goodCarrier k := by
        induction m with
        | zero => exact hinv z hz
        | succ r ih =>
          rw [Function.iterate_succ_apply']
          exact hinv _ ih
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [h1]
      dsimp only [goodOrb]
      rw [Function.iterate_succ_apply' (F.returnInv k) (m + 1) z]
      exact (hright _ hm_mem).symm

lemma goodOrb_pred {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hfwd : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap w ∈ F.goodCarrier k)
    (hinv : ∀ w ∈ F.goodCarrier k, F.returnInv k w ∈ F.goodCarrier k)
    (hleft : ∀ w ∈ F.goodCarrier k, F.returnInv k ((F.sec k).returnMap w) = w)
    (hright : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap (F.returnInv k w) = w)
    {z : Torus} (hz : z ∈ F.goodCarrier k) (t : ℤ) :
    goodOrb F k z (t - 1) = F.returnInv k (goodOrb F k z t) := by
  have hstep := goodOrb_succ F hinv hright hz (t - 1)
  rw [sub_add_cancel] at hstep
  rw [hstep]
  exact (hleft _ (goodOrb_mem F hfwd hinv hz (t - 1))).symm

lemma goodOrb_add {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hfwd : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap w ∈ F.goodCarrier k)
    (hinv : ∀ w ∈ F.goodCarrier k, F.returnInv k w ∈ F.goodCarrier k)
    (hleft : ∀ w ∈ F.goodCarrier k, F.returnInv k ((F.sec k).returnMap w) = w)
    (hright : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap (F.returnInv k w) = w)
    {z : Torus} (hz : z ∈ F.goodCarrier k) (s t : ℤ) :
    goodOrb F k (goodOrb F k z s) t = goodOrb F k z (s + t) := by
  have hzs : goodOrb F k z s ∈ F.goodCarrier k := goodOrb_mem F hfwd hinv hz s
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, goodOrb_succ F hinv hright hzs, ih,
      goodOrb_succ F hinv hright hz (s + n)]
  | pred n ih =>
    rw [show s + (-(n : ℤ) - 1) = (s + -(n : ℤ)) - 1 by omega,
      goodOrb_pred F hfwd hinv hleft hright hzs, ih,
      goodOrb_pred F hfwd hinv hleft hright hz]

lemma eq_goodOrb_sub_of_step {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hfwd : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap w ∈ F.goodCarrier k)
    (hinv : ∀ w ∈ F.goodCarrier k, F.returnInv k w ∈ F.goodCarrier k)
    (hleft : ∀ w ∈ F.goodCarrier k, F.returnInv k ((F.sec k).returnMap w) = w)
    (hright : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap (F.returnInv k w) = w)
    {orb : ℤ → Torus}
    (hmem : ∀ t : ℤ, orb t ∈ F.goodCarrier k)
    (hstep : ∀ t : ℤ, orb (t + 1) = (F.sec k).returnMap (orb t))
    (e_ext t : ℤ) :
    orb t = goodOrb F k (orb e_ext) (t - e_ext) := by
  suffices hrel : ∀ d : ℤ, orb (e_ext + d) = goodOrb F k (orb e_ext) d by
    have := hrel (t - e_ext)
    rwa [add_sub_cancel] at this
  intro d
  induction d using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, hstep, ih, goodOrb_succ F hinv hright (hmem e_ext)]
  | pred n ih =>
    have h1 : e_ext + (-(n : ℤ) - 1) = (e_ext + -(n : ℤ)) - 1 := by omega
    rw [h1]
    have hpred : orb ((e_ext + -(n : ℤ)) - 1) = F.returnInv k (orb (e_ext + -(n : ℤ))) := by
      have hs := hstep ((e_ext + -(n : ℤ)) - 1)
      rw [sub_add_cancel] at hs
      rw [hs, hleft _ (hmem _)]
    rw [hpred, ih, goodOrb_pred F hfwd hinv hleft hright (hmem e_ext)]

lemma measurePreserving_returnInv {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hmp : MeasurePreserving (F.sec k).returnMap (F.sec k).prob (F.sec k).prob)
    (hprob1 : (F.sec k).prob (F.goodCarrier k) = 1)
    (hfwd : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap w ∈ F.goodCarrier k)
    (_hinv : ∀ w ∈ F.goodCarrier k, F.returnInv k w ∈ F.goodCarrier k)
    (hleft : ∀ w ∈ F.goodCarrier k, F.returnInv k ((F.sec k).returnMap w) = w) :
    MeasurePreserving (F.returnInv k) (F.sec k).prob (F.sec k).prob := by
  have hmeas_inv : Measurable (F.returnInv k) := F.measurable_returnInv k
  have hprob_univ : (F.sec k).prob Set.univ = 1 := by
    dsimp only [ReturnSection.prob]
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    have hlt : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by
      unfold SmallParameterStandardMap.area
      exact measure_lt_top _ _
    exact ENNReal.inv_mul_cancel (F.sec k).area_pos.ne' hlt.ne
  have hcompl0 : (F.sec k).prob (F.goodCarrier k)ᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := (F.sec k).prob) (F.measurable_goodCarrier k)
    rw [hprob1, hprob_univ] at hadd
    have h1 : (1 : ℝ≥0∞) + (F.sec k).prob (F.goodCarrier k)ᶜ = 1 + 0 := by
      rw [add_zero]; exact hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1
  have hinter_eq : ∀ A : Set Torus,
      (F.sec k).prob A = (F.sec k).prob (A ∩ F.goodCarrier k) := by
    intro A
    rw [← measure_inter_add_sdiff A (F.measurable_goodCarrier k)]
    have hdiff0 : (F.sec k).prob (A \ F.goodCarrier k) = 0 :=
      measure_mono_null (fun _ hx => hx.2) hcompl0
    rw [hdiff0, add_zero]
  refine ⟨hmeas_inv, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hmeas_inv hE, hinter_eq (F.returnInv k ⁻¹' E), hinter_eq E]
  have hmeas_inter : MeasurableSet ((F.returnInv k ⁻¹' E) ∩ F.goodCarrier k) :=
    (hmeas_inv hE).inter (F.measurable_goodCarrier k)
  rw [← hmp.measure_preimage hmeas_inter.nullMeasurableSet,
    hinter_eq ((F.sec k).returnMap ⁻¹' ((F.returnInv k ⁻¹' E) ∩ F.goodCarrier k))]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨⟨hzE, _⟩, hzG⟩
    rw [hleft z hzG] at hzE
    exact ⟨hzE, hzG⟩
  · rintro ⟨hzE, hzG⟩
    refine ⟨⟨?_, hfwd z hzG⟩, hzG⟩
    rw [hleft z hzG]
    exact hzE

lemma measurable_goodOrb {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hmeas_ret : Measurable (F.sec k).returnMap) (t : ℤ) :
    Measurable (fun z => goodOrb F k z t) := by
  cases t with
  | ofNat n =>
    dsimp only [goodOrb]
    exact hmeas_ret.iterate n
  | negSucc n =>
    dsimp only [goodOrb]
    exact (F.measurable_returnInv k).iterate (n + 1)

lemma measurePreserving_goodOrb {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hmp : MeasurePreserving (F.sec k).returnMap (F.sec k).prob (F.sec k).prob)
    (hprob1 : (F.sec k).prob (F.goodCarrier k) = 1)
    (hfwd : ∀ w ∈ F.goodCarrier k, (F.sec k).returnMap w ∈ F.goodCarrier k)
    (hinv : ∀ w ∈ F.goodCarrier k, F.returnInv k w ∈ F.goodCarrier k)
    (hleft : ∀ w ∈ F.goodCarrier k, F.returnInv k ((F.sec k).returnMap w) = w)
    (t : ℤ) :
    MeasurePreserving (fun z => goodOrb F k z t) (F.sec k).prob (F.sec k).prob := by
  cases t with
  | ofNat n =>
    dsimp only [goodOrb]
    exact hmp.iterate n
  | negSucc n =>
    dsimp only [goodOrb]
    exact (measurePreserving_returnInv F hmp hprob1 hfwd hinv hleft).iterate (n + 1)

lemma transferMat_shift {α : Type*} (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → α) (e_ext i j : ℤ) :
    transferMat M (fun s => orb (e_ext + s)) i j = transferMat M orb (e_ext + i) (e_ext + j) := by
  have hfwd : ∀ (s : ℤ) (n : ℕ),
      forwardTransfer M (fun r => orb (e_ext + r)) s n = forwardTransfer M orb (e_ext + s) n := by
    intro s n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [forwardTransfer]
      rw [ih, add_assoc]
  dsimp only [transferMat]
  have hle : (i ≤ j) ↔ (e_ext + i ≤ e_ext + j) := by omega
  have hsub1 : (e_ext + j) - (e_ext + i) = j - i := by ring
  have hsub2 : (e_ext + i) - (e_ext + j) = i - j := by ring
  by_cases hij : i ≤ j
  · have hij' : e_ext + i ≤ e_ext + j := hle.mp hij
    simp only [hij, hij', ↓reduceIte, hsub1, hfwd]
  · have hij' : ¬(e_ext + i ≤ e_ext + j) := fun h => hij (hle.mpr h)
    simp only [hij, hij', ↓reduceIte, hsub2, hfwd]

/-- Shifting `HasScaleTransferDisks` at exterior date `e_ext` to date `0` on the recentered
orbit `s ↦ orb (e_ext + s)`. -/
lemma hasScaleTransferDisks_of_centered {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    {orb : ℤ → Torus} {e_ext : ℤ} {W_const m_cut : ℝ}
    (h0 : HasScaleTransferDisks F k (fun s => orb (e_ext + s)) 0 W_const m_cut) :
    HasScaleTransferDisks F k orb e_ext W_const m_cut := by
  intro m hm t₁ t₂ a h₁ h₂ ht₁ ht₂ I_seg h_ne M_max rad U_disk
  let t₁' : ℤ := t₁ - e_ext
  let t₂' : ℤ := t₂ - e_ext
  let a' : ℤ := a - e_ext
  have h₁' : t₁' ≤ a' := by dsimp only [t₁', a']; omega
  have h₂' : a' ≤ t₂' := by dsimp only [t₂', a']; omega
  have ht₁' : ((t₁' - 0).natAbs : ℝ) ≤ W_const * m ^ (4 / 3 : ℝ) := by
    simpa only [t₁', sub_zero] using ht₁
  have ht₂' : ((t₂' - 0).natAbs : ℝ) ≤ W_const * m ^ (4 / 3 : ℝ) := by
    simpa only [t₂', sub_zero] using ht₂
  obtain ⟨Φ', DΦ', hΦ'a, hΦ'reg, hΦ'step, hΦ'der⟩ := h0 m hm t₁' t₂' a' h₁' h₂' ht₁' ht₂'
  let I_seg' : Finset ℤ := Finset.Icc t₁' t₂'
  let h_ne' : I_seg'.Nonempty := ⟨a', Finset.mem_Icc.mpr ⟨h₁', h₂'⟩⟩
  let M_max' : ℝ :=
    Finset.sup' I_seg' h_ne'
      (fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) (fun s => orb (e_ext + s)) a' i))
  have hM_eq : M_max' = M_max := by
    apply le_antisymm
    · refine Finset.sup'_le h_ne' _ (fun i' hi' => ?_)
      rw [transferMat_shift]
      have hmem : e_ext + i' ∈ I_seg := by
        dsimp only [I_seg]
        rw [Finset.mem_Icc] at hi' ⊢
        dsimp only [t₁', t₂'] at hi'
        omega
      have ha_eq : e_ext + a' = a := by dsimp only [a']; omega
      rw [ha_eq]
      exact Finset.le_sup' (fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) orb a i)) hmem
    · refine Finset.sup'_le h_ne _ (fun i hi => ?_)
      have hmem' : i - e_ext ∈ I_seg' := by
        dsimp only [I_seg] at hi
        rw [Finset.mem_Icc] at hi ⊢
        dsimp only [t₁', t₂']
        omega
      have htr := transferMat_shift ((F.sec k).returnDeriv) orb e_ext a' (i - e_ext)
      have ha_eq : e_ext + a' = a := by dsimp only [a']; omega
      have hi_eq : e_ext + (i - e_ext) = i := by omega
      rw [ha_eq, hi_eq] at htr
      rw [← htr]
      exact Finset.le_sup'
        (fun j => eucOpNorm (transferMat ((F.sec k).returnDeriv) (fun s => orb (e_ext + s)) a' j))
        hmem'
  have hU_eq : { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 <
      (Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max') ^ 2 } = U_disk := by
    dsimp only [U_disk, rad]
    rw [hM_eq]
  refine ⟨fun i => Φ' (i - e_ext), fun i => DΦ' (i - e_ext), ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hζ' : ζ ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 <
        (Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max') ^ 2 } := by
      rwa [hU_eq]
    exact hΦ'a ζ hζ'
  · intro i hi
    have hi' : i - e_ext ∈ I_seg' := by
      dsimp only [I_seg] at hi
      rw [Finset.mem_Icc] at hi ⊢
      dsimp only [t₁', t₂']
      omega
    obtain ⟨h00, hdiff, hreal, hfder⟩ := hΦ'reg (i - e_ext) hi'
    refine ⟨h00, ?_, ?_, ?_⟩
    · change DifferentiableOn ℂ (Φ' (i - e_ext))
        { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 <
          (Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max') ^ 2 } at hdiff
      rwa [hU_eq] at hdiff
    · intro u v huv
      apply hreal u v
      change ((u : ℂ), (v : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 <
        (Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max') ^ 2 }
      rwa [hU_eq]
    · intro ζ hζ w
      apply hfder ζ
      change ζ ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 <
        (Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max') ^ 2 }
      rwa [hU_eq]
  · intro i ht₁i hit₂ ζ hζ
    have hζ' : ζ ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 <
        (Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max') ^ 2 } := by
      rwa [hU_eq]
    have h1 : t₁' ≤ i - e_ext := by dsimp only [t₁']; omega
    have h2 : i - e_ext < t₂' := by dsimp only [t₂']; omega
    have hst := hΦ'step (i - e_ext) h1 h2 ζ hζ'
    have hidx : e_ext + (i - e_ext) = i := by omega
    have hnext : i + 1 - e_ext = i - e_ext + 1 := by omega
    dsimp only at hst ⊢
    rw [hidx] at hst
    rw [hnext]
    exact hst
  · intro i hi ζ hζ T_ai ζ_norm p q
    have hζ' : ζ ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 <
        (Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max') ^ 2 } := by
      rwa [hU_eq]
    have hi' : i - e_ext ∈ I_seg' := by
      dsimp only [I_seg] at hi
      rw [Finset.mem_Icc] at hi ⊢
      dsimp only [t₁', t₂']
      omega
    have hd := hΦ'der (i - e_ext) hi' ζ hζ' p q
    change ‖DΦ' (i - e_ext) ζ p q -
        (transferMat (F.sec k).returnDeriv (fun s => orb (e_ext + s)) a' (i - e_ext) p q : ℂ)‖ ≤
      eucOpNorm (transferMat (F.sec k).returnDeriv (fun s => orb (e_ext + s)) a' (i - e_ext)) *
        (Real.exp (m ^ (9 / 10 : ℝ)) * M_max' * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)) at hd
    rw [hM_eq, transferMat_shift] at hd
    have ha_eq : e_ext + a' = a := by dsimp only [a']; omega
    have hi_eq : e_ext + (i - e_ext) = i := by omega
    rw [ha_eq, hi_eq] at hd
    exact hd

/-! ### 2. Bundled stage geometry `SectionStageData` and sequential compactness along `ks n → 0` -/

/-- Bundled geometric, flat-chart, analytic-germ, and outer/inner backward sheet properties of
`ReturnGeomFamily` at a parameter `k > 0`. Constants `M₀, M_area, C₁, C₂` depend only on `F`. -/
structure SectionStageData {d_plus d_minus : ℝ → ℝ} (h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (M₀ M_area C₁ C₂ k : ℝ) where
  hk_pos : 0 < k
  ha_pos : 0 < aScale k
  hh_pos : 0 < h_mult k
  hh_le_one : h_mult k ≤ 1
  hh_small_chart : h_mult k * (M₀ + 2) ≤ C / 12
  hh_small_area : h_mult k * M_area ≤ 2 * C
  hb_pos : 0 < b k
  hC_pos : 0 < C
  hM₀_nn : 0 ≤ M₀
  hM_area_nn : 0 ≤ M_area
  hC₁_ge : 2 ≤ C₁
  hC₂_pos : 0 < C₂
  returnMap_mp : MeasurePreserving (F.sec k).returnMap (F.sec k).prob (F.sec k).prob
  emb : Bool → ℝ × ℝ → Torus
  emb_meas : ∀ i, Measurable (emb i)
  emb_per : ∀ i x w, emb i (x + 1, w) = emb i (x, w)
  emb_inj : Set.InjOn (fun p : Bool × ℝ × ℝ => emb p.1 p.2)
    { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2.2| < 2 * C / h_mult k }
  emb_good : ∀ z ∈ F.goodCarrier k,
    |(F.sec k).energy z| < C / h_mult k + M₀ ∧
    emb ((F.sec k).sheet z) (F.phaseLift k z, (F.sec k).energy z) = z
  emb_inner : ∀ i : Bool,
    ∀ᵐ p ∂(volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀))),
      emb i p ∈ (F.sec k).carrier ∧
      (F.sec k).sheet (emb i p) = i ∧
      F.phaseLift k (emb i p) = p.1 ∧
      (F.sec k).energy (emb i p) = p.2
  area_chart : ∀ (E : Set Torus), MeasurableSet E → E ⊆ (F.sec k).carrier → ∀ i : Bool,
    SmallParameterStandardMap.area (E ∩ { z | (F.sec k).sheet z = i }) =
      ENNReal.ofReal (aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) *
        volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧
          |p.2| < C / h_mult k + M₀ ∧ emb i p ∈ E }
  area_total :
    |((SmallParameterStandardMap.area (F.sec k).carrier).toReal /
        (aScale k * h_mult k * b k / (4 * Real.pi ^ 2))) - 4 * C / h_mult k| ≤ M_area
  stepBound_good : ∀ z ∈ F.goodCarrier k,
    let s := (F.sec k).action (h_mult k) z
    let s' := (F.sec k).action (h_mult k) ((F.sec k).returnMap z)
    s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹)
  stepBound_log_tail : ∀ t : ℝ, 0 ≤ t →
    ((F.sec k).prob { z | t < Real.log ((F.sec k).stepBound z) }).toReal ≤ C₂ * Real.exp (-t)
  lift_per : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
    (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
    ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
      F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
        ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
         (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2))
  lift_inj : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
    |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
    let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
    let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
    out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
    let sh₁ : Bool := if 0 < out₁.2.re then i₁ else !i₁
    let sh₂ : Bool := if 0 < out₂.2.re then i₂ else !i₂
    sh₁ = sh₂ → out₁.2.re = out₂.2.re →
    (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
    i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂
  prob_goodCarrier : (F.sec k).prob (F.goodCarrier k) = 1
  good_germs : ∀ z ∈ F.goodCarrier k,
    (F.sec k).returnMap z ∈ F.goodCarrier k ∧
    F.returnInv k z ∈ F.goodCarrier k ∧
    F.returnInv k ((F.sec k).returnMap z) = z ∧
    (F.sec k).returnMap (F.returnInv k z) = z ∧
    ((F.sec k).returnDeriv z).det = 1 ∧
    (F.sec k).action (h_mult k) z ≠ 0 ∧
    let Bz := (F.sec k).stepBound z
    let r := Bz⁻¹
    let r2 := (2 * Bz ^ 2)⁻¹
    let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
    let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 }
    let x₀ : ℝ := F.phaseLift k z
    let w₀ : ℝ := (F.sec k).energy z
    let sh₀ : Bool := (F.sec k).sheet z
    2 ≤ Bz ∧
    0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
    (∃ m_step : ℤ,
      F.sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
    (∀ z' ∈ F.goodCarrier k,
      (F.sec k).sheet z' = sh₀ →
      0 < (F.sec k).energy ((F.sec k).returnMap z') *
          (F.sec k).energy ((F.sec k).returnMap z) →
      ∀ m₀ : ℤ,
        let du : ℝ := F.phaseLift k z' + (m₀ : ℝ) - x₀
        let dv : ℝ := (F.sec k).energy z' - w₀
        du ^ 2 + dv ^ 2 < r ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
        ∃ m₁ : ℤ,
          F.sectionLiftStep k sh₀ (((x₀ + du : ℝ) : ℂ), ((w₀ + dv : ℝ) : ℂ)) =
            (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
             (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
    ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ germFwd U_r ∧
      DifferentiableOn ℂ germInv U_r ∧
      (∀ ζ ∈ U_r,
        let base := F.sectionLiftStep k sh₀ ((x₀ : ℂ), (w₀ : ℂ))
        let shifted := F.sectionLiftStep k sh₀ ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
        germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      germFwd (0, 0) = (0, 0) ∧
      germInv (0, 0) = (0, 0) ∧
      (∀ ζ ∈ U_r2,
        germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
        germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
        (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ germFwd ζ‖ ≤ Bz ∧ ‖fderiv ℂ germInv ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ,
        let w := matApp ((F.sec k).returnDeriv z) (u, v)
        fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
      (∀ u v : ℝ,
        let w := matApp ((F.sec k).returnDeriv z)⁻¹ (u, v)
        fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ)))
  outer_returnInv_sheet : ∀ z ∈ F.goodCarrier k,
    C / 6 ≤ |(F.sec k).action (h_mult k) z| →
    (F.sec k).sheet (F.returnInv k z) =
      (if 0 < (F.sec k).energy z then (F.sec k).sheet z else !(F.sec k).sheet z)
  inner_returnInv_action : ∀ z ∈ F.goodCarrier k,
    |(F.sec k).action (h_mult k) z| < C / 4 →
    |(F.sec k).action (h_mult k) (F.returnInv k z)| < C / 3

/-- Every real angle `θ : ℝ` admits a representative in `[0, 2π]` projecting to `(θ : RadianCircle)`. -/
private lemma exists_radianCircle_rep_mem_Icc (θ : ℝ) :
    ∃ α ∈ Icc (0 : ℝ) (2 * Real.pi), (α : RadianCircle) = (θ : RadianCircle) := by
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  let α : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hlo : 0 ≤ α := by
    dsimp only [α, m]
    have := Int.floor_le (θ / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right this h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith
  have hhi : α ≤ 2 * Real.pi := by
    dsimp only [α, m]
    have := (Int.lt_floor_add_one (θ / (2 * Real.pi))).le
    have hmul := mul_le_mul_of_nonneg_right this h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith
  refine ⟨α, ⟨hlo, hhi⟩, ?_⟩
  dsimp only [α]
  rw [QuotientAddGroup.eq]
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨m, ?_⟩
  simp only [zsmul_eq_mul]
  ring

/-- Along any sequence `ks n → 0` (`ks n > 0`) with converging normalized slopes under
`SplittingHypothesis`, `SectionStageData` holds for all `n ≥ n₀` with uniform constants
`M₀, M_area, C₁, C₂`. -/
theorem eventually_sectionStageData
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hC : 0 < C)
    {ks : ℕ → ℝ} {D_plus D_minus : ℝ}
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus)) :
    ∃ (M₀ M_area C₁ C₂ : ℝ) (n₀ : ℕ),
      0 ≤ M₀ ∧ 0 ≤ M_area ∧ 2 ≤ C₁ ∧ 0 < C₂ ∧
      ∀ n ≥ n₀, Nonempty (SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n)) := by
  obtain ⟨M₀, hM₀_nn, hflat_ev⟩ := F.flat_chart
  obtain ⟨M_area, hM_area_nn, harea_ev⟩ := F.area_law
  obtain ⟨C₁, C₂, hC₁_ge, hC₂_pos, hstep_ev⟩ := F.stepBound_tail
  obtain ⟨_c_del, _c_exp, _M_del, _, _, hgerms_ev⟩ := F.analytic_germs
  have hks_nhds : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ks hks_lim
      (Eventually.of_forall fun n => hks_pos n)
  have ha_lim : Tendsto (fun n => aScale (ks n)) atTop (𝓝 0) := by
    have hc : Continuous (fun k : ℝ => ((2 * Real.pi * k) ^ 3 / 8) ^ ((1 : ℝ) / 2)) :=
      (((continuous_const.mul continuous_id).pow 3).div_const 8).rpow continuous_const
        (fun _ => Or.inr (by norm_num))
    have h0 : (((2 * Real.pi * (0 : ℝ)) ^ 3 / 8) ^ ((1 : ℝ) / 2) : ℝ) = 0 := by norm_num
    simpa only [aScale, Function.comp_def, h0] using hc.continuousAt.tendsto.comp hks_lim
  have ha_pos : ∀ n, 0 < aScale (ks n) := by
    intro n
    unfold aScale
    apply Real.rpow_pos_of_pos
    have := hks_pos n
    positivity
  have hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0) := by
    have hrat := hsplit.h_asymp.comp hks_nhds
    have hmul : Tendsto (fun n => (h_mult (ks n) / (3 * aScale (ks n))) * (3 * aScale (ks n)))
        atTop (𝓝 (1 * (3 * 0))) :=
      hrat.mul (ha_lim.const_mul 3)
    rw [mul_zero, mul_zero] at hmul
    refine hmul.congr' (Eventually.of_forall fun n => ?_)
    have hne : 3 * aScale (ks n) ≠ 0 := by have := ha_pos n; positivity
    exact div_mul_cancel₀ _ hne
  -- Sequential compactness proof of `outer_returnInv_sheet`
  have houter_ev : ∀ᶠ n in atTop, ∀ z ∈ F.goodCarrier (ks n),
      C / 6 ≤ |(F.sec (ks n)).action (h_mult (ks n)) z| →
      (F.sec (ks n)).sheet (F.returnInv (ks n) z) =
        (if 0 < (F.sec (ks n)).energy z then (F.sec (ks n)).sheet z else !(F.sec (ks n)).sheet z) := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq_flat : ∀ᶠ n in atTop,
        0 < h_mult (ks n) ∧ h_mult (ks n) * M₀ ≤ 1 ∧
        ∀ z ∈ F.goodCarrier (ks n),
          |(F.sec (ks n)).energy z| < C / h_mult (ks n) + M₀ := by
      filter_upwards [hks_nhds.eventually hsplit.pos_h,
        (hh_lim.mul_const M₀).eventually (by
          rw [zero_mul]; exact gt_mem_nhds zero_lt_one),
        hks_nhds.eventually hflat_ev] with n hh1 hh2 hfl
      obtain ⟨_, _, _, _, _, hgood, _, _, _⟩ := hfl
      exact ⟨hh1, hh2.le, fun z hz => (hgood z hz).1⟩
    have hfreq : ∃ᶠ n in atTop,
        0 < h_mult (ks n) ∧ h_mult (ks n) * M₀ ≤ 1 ∧
        (∀ z ∈ F.goodCarrier (ks n), |(F.sec (ks n)).energy z| < C / h_mult (ks n) + M₀) ∧
        ∃ z ∈ F.goodCarrier (ks n),
          C / 6 ≤ |(F.sec (ks n)).action (h_mult (ks n)) z| ∧
          (F.sec (ks n)).sheet (F.returnInv (ks n) z) ≠
            (if 0 < (F.sec (ks n)).energy z then (F.sec (ks n)).sheet z
             else !(F.sec (ks n)).sheet z) := by
      refine hnot.mp (hfreq_flat.mono fun n h1 h2 => ?_)
      push Not at h2
      exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
    obtain ⟨φ₀, hφ₀_mono, hφ₀⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose z₀ hz₀_mem hz₀_act hz₀_bad using fun m => (hφ₀ m).2.2.2
    -- Subsequence 1: fix sheet `i₀ : Bool`
    have hbool_freq : ∃ i₀ : Bool, ∃ᶠ m in atTop, (F.sec (ks (φ₀ m))).sheet (z₀ m) = i₀ := by
      by_contra hall
      push Not at hall
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((hall false).and (hall true))
      cases h1 : (F.sec (ks (φ₀ N))).sheet (z₀ N)
      · exact (hN N le_rfl).1 h1
      · exact (hN N le_rfl).2 h1
    obtain ⟨i₀, hi₀_freq⟩ := hbool_freq
    obtain ⟨φ₁, hφ₁_mono, hφ₁_sh⟩ := Filter.extraction_of_frequently_atTop hi₀_freq
    let idx₁ : ℕ → ℕ := φ₀ ∘ φ₁
    -- Subsequence 2: converge action `s_m ∈ [-(C + 1), C + 1]`
    let s_seq₁ : ℕ → ℝ := fun m =>
      (F.sec (ks (idx₁ m))).action (h_mult (ks (idx₁ m))) (z₀ (φ₁ m))
    have hs_mem : ∀ m, s_seq₁ m ∈ Icc (-(C + 1)) (C + 1) := by
      intro m
      have hhpos := (hφ₀ (φ₁ m)).1
      have hhM := (hφ₀ (φ₁ m)).2.1
      have he := (hφ₀ (φ₁ m)).2.2.1 (z₀ (φ₁ m)) (hz₀_mem (φ₁ m))
      have habs : |s_seq₁ m| ≤ C + 1 := by
        dsimp only [s_seq₁, idx₁, Function.comp_apply, ReturnSection.action]
        rw [abs_mul, abs_of_pos hhpos]
        have hmul := mul_lt_mul_of_pos_left he hhpos
        rw [mul_add, mul_div_cancel₀ _ hhpos.ne'] at hmul
        linarith
      exact abs_le.mp habs
    obtain ⟨s₀, _, φ₂, hφ₂_mono, hs_lim⟩ :=
      isCompact_Icc.tendsto_subseq hs_mem
    -- Subsequence 3 & 4: converge `q_m` and `p_m` via `[0, 2π]` representatives
    let idx₂ : ℕ → ℕ := idx₁ ∘ φ₂
    let z₂ : ℕ → Torus := fun m => z₀ (φ₁ (φ₂ m))
    let q_raw : ℕ → ℝ := fun m =>
      let k := ks (idx₂ m)
      let s := (F.sec k).action (h_mult k) (z₂ m)
      2 * Real.pi * (F.phaseLift k (z₂ m) + if s < 0 then (1 / 2 : ℝ) else 0)
    let p_raw : ℕ → ℝ := fun m =>
      let k := ks (idx₂ m)
      q_raw m - 2 * Real.pi * F.delay k i₀ ((F.sec k).energy (z₂ m))
    choose q_rep hq_mem hq_eq using fun m => exists_radianCircle_rep_mem_Icc (q_raw m)
    choose p_rep hp_mem hp_eq using fun m => exists_radianCircle_rep_mem_Icc (p_raw m)
    obtain ⟨q₀, _, φ₃, hφ₃_mono, hq_lim⟩ := isCompact_Icc.tendsto_subseq hq_mem
    obtain ⟨p₀, _, φ₄, hφ₄_mono, hp_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun m => hp_mem (φ₃ m))
    let ψ : ℕ → ℕ := φ₂ ∘ φ₃ ∘ φ₄
    have hψ_mono : StrictMono ψ := hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono)
    let sub : ℕ → ℕ := φ₀ ∘ φ₁ ∘ ψ
    have hsub_mono : StrictMono sub := hφ₀_mono.comp (hφ₁_mono.comp hψ_mono)
    let zs : ℕ → Torus := fun r => z₀ (φ₁ (ψ r))
    have hs_sub : Tendsto (fun r => (F.sec (ks (sub r))).action (h_mult (ks (sub r))) (zs r))
        atTop (𝓝 s₀) :=
      hs_lim.comp (hφ₃_mono.comp hφ₄_mono).tendsto_atTop
    have hs₀_lo : C / 6 ≤ |s₀| :=
      ge_of_tendsto' hs_sub.abs (fun r => hz₀_act (φ₁ (ψ r)))
    have hs₀_ne : s₀ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hs₀_lo; linarith
    have hs₀_hi : |s₀| ≤ C := by
      have hupper : Tendsto (fun r => C + h_mult (ks (sub r)) * M₀) atTop (𝓝 (C + 0 * M₀)) :=
        tendsto_const_nhds.add ((hh_lim.comp hsub_mono.tendsto_atTop).mul_const M₀)
      rw [zero_mul, add_zero] at hupper
      refine le_of_tendsto_of_tendsto' hs_sub.abs hupper (fun r => ?_)
      have hhpos : 0 < h_mult (ks (φ₀ (φ₁ (ψ r)))) := (hφ₀ (φ₁ (ψ r))).1
      have he : |(F.sec (ks (φ₀ (φ₁ (ψ r))))).energy (zs r)| <
          C / h_mult (ks (φ₀ (φ₁ (ψ r)))) + M₀ :=
        (hφ₀ (φ₁ (ψ r))).2.2.1 (zs r) (hz₀_mem (φ₁ (ψ r)))
      dsimp only [sub, Function.comp_apply, ReturnSection.action]
      rw [abs_mul, abs_of_pos hhpos]
      have hmul := mul_lt_mul_of_pos_left he hhpos
      rw [mul_add, mul_div_cancel₀ _ hhpos.ne'] at hmul
      exact hmul.le
    have hcoe_cont : Continuous (fun x : ℝ => (x : RadianCircle)) :=
      QuotientAddGroup.continuous_mk
    have hq_rad : Tendsto (fun r =>
        let s := (F.sec (ks (sub r))).action (h_mult (ks (sub r))) (zs r)
        ((2 * Real.pi * (F.phaseLift (ks (sub r)) (zs r) +
          if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
        atTop (𝓝 (q₀ : RadianCircle)) := by
      have h1 := (hcoe_cont.tendsto q₀).comp (hq_lim.comp hφ₄_mono.tendsto_atTop)
      refine h1.congr fun r => ?_
      exact hq_eq (φ₃ (φ₄ r))
    have hp_rad : Tendsto (fun r =>
        let s := (F.sec (ks (sub r))).action (h_mult (ks (sub r))) (zs r)
        let qr := 2 * Real.pi * (F.phaseLift (ks (sub r)) (zs r) +
          if s < 0 then (1 / 2 : ℝ) else 0)
        ((qr - 2 * Real.pi * F.delay (ks (sub r)) i₀ ((F.sec (ks (sub r))).energy (zs r)) : ℝ) :
          RadianCircle))
        atTop (𝓝 (p₀ : RadianCircle)) := by
      have h1 := (hcoe_cont.tendsto p₀).comp hp_lim
      refine h1.congr fun r => ?_
      exact hp_eq (φ₃ (φ₄ r))
    have hcg := (F.centered_germ_limit (ks ∘ sub) D_plus D_minus
      (fun r => hks_pos (sub r))
      (hks_lim.comp hsub_mono.tendsto_atTop)
      (hDp.comp hsub_mono.tendsto_atTop)
      (hDm.comp hsub_mono.tendsto_atTop)
      zs s₀ q₀ p₀ i₀ hs₀_ne hs₀_hi
      (fun r => hφ₁_sh (ψ r)) hs_sub hq_rad hp_rad).2 (fun r => hz₀_mem (φ₁ (ψ r)))
    have hsh_ev := hcg.2.2.2.2.1
    have hsgn_ev : ∀ᶠ r in atTop,
        (0 < (F.sec (ks (sub r))).energy (zs r)) ↔ (0 < s₀) := by
      rcases lt_or_gt_of_ne hs₀_ne with hneg | hpos
      · filter_upwards [hs_sub.eventually (gt_mem_nhds hneg)] with r hr
        have hhpos : 0 < h_mult (ks (sub r)) := (hφ₀ (φ₁ (ψ r))).1
        change h_mult (ks (sub r)) * (F.sec (ks (sub r))).energy (zs r) < 0 at hr
        constructor
        · intro he; linarith [mul_pos hhpos he]
        · intro hs; linarith
      · filter_upwards [hs_sub.eventually (lt_mem_nhds hpos)] with r hr
        have hhpos : 0 < h_mult (ks (sub r)) := (hφ₀ (φ₁ (ψ r))).1
        change 0 < h_mult (ks (sub r)) * (F.sec (ks (sub r))).energy (zs r) at hr
        constructor
        · intro _; exact hpos
        · intro _; exact (mul_pos_iff_of_pos_left hhpos).mp hr
    obtain ⟨r, hr_sh, hr_sgn⟩ := (hsh_ev.and hsgn_ev).exists
    have hbad := hz₀_bad (φ₁ (ψ r))
    have hi_eq : (F.sec (ks (sub r))).sheet (zs r) = i₀ := hφ₁_sh (ψ r)
    change (F.sec (ks (sub r))).sheet (F.returnInv (ks (sub r)) (zs r)) ≠
      (if 0 < (F.sec (ks (sub r))).energy (zs r) then (F.sec (ks (sub r))).sheet (zs r)
       else !(F.sec (ks (sub r))).sheet (zs r)) at hbad
    change (F.sec (ks (sub r))).sheet (F.returnInv (ks (sub r)) (zs r)) =
      (if 0 < s₀ then i₀ else !i₀) at hr_sh
    rw [hi_eq, hr_sh] at hbad
    by_cases hs0 : 0 < s₀
    · have he0 : 0 < (F.sec (ks (sub r))).energy (zs r) := hr_sgn.mpr hs0
      simp [hs0, he0] at hbad
    · have he0 : ¬(0 < (F.sec (ks (sub r))).energy (zs r)) := fun h => hs0 (hr_sgn.mp h)
      simp [hs0, he0] at hbad
  -- Sequential compactness proof of `inner_returnInv_action`
  have hinner_ev : ∀ᶠ n in atTop, ∀ z ∈ F.goodCarrier (ks n),
      |(F.sec (ks n)).action (h_mult (ks n)) z| < C / 4 →
      |(F.sec (ks n)).action (h_mult (ks n)) (F.returnInv (ks n) z)| < C / 3 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq_flat : ∀ᶠ n in atTop,
        0 < h_mult (ks n) ∧ h_mult (ks n) * M₀ ≤ 1 ∧
        ∀ z ∈ F.goodCarrier (ks n),
          |(F.sec (ks n)).energy z| < C / h_mult (ks n) + M₀ := by
      filter_upwards [hks_nhds.eventually hsplit.pos_h,
        (hh_lim.mul_const M₀).eventually (by
          rw [zero_mul]; exact gt_mem_nhds zero_lt_one),
        hks_nhds.eventually hflat_ev] with n hh1 hh2 hfl
      obtain ⟨_, _, _, _, _, hgood, _, _, _⟩ := hfl
      exact ⟨hh1, hh2.le, fun z hz => (hgood z hz).1⟩
    have hfreq : ∃ᶠ n in atTop,
        0 < h_mult (ks n) ∧ h_mult (ks n) * M₀ ≤ 1 ∧
        (∀ z ∈ F.goodCarrier (ks n), |(F.sec (ks n)).energy z| < C / h_mult (ks n) + M₀) ∧
        ∃ w ∈ F.goodCarrier (ks n),
          C / 3 ≤ |(F.sec (ks n)).action (h_mult (ks n)) w| ∧
          |(F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap w)| < C / 4 := by
      refine hnot.mp ((hfreq_flat.and (hks_nhds.eventually hgerms_ev)).mono fun n ⟨h1, hg⟩ h2 => ?_)
      push Not at h2
      obtain ⟨z, hz, hz_lt, hz_ge⟩ := h2
      have hzg := hg.2.2.2.2.2 z hz
      refine ⟨h1.1, h1.2.1, h1.2.2, F.returnInv (ks n) z, hzg.2.1, hz_ge, ?_⟩
      rwa [hzg.2.2.2.1]
    obtain ⟨φ₀, hφ₀_mono, hφ₀⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose z₀ hz₀_mem hz₀_act hz₀_bad using fun m => (hφ₀ m).2.2.2
    have hbool_freq : ∃ i₀ : Bool, ∃ᶠ m in atTop, (F.sec (ks (φ₀ m))).sheet (z₀ m) = i₀ := by
      by_contra hall
      push Not at hall
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((hall false).and (hall true))
      cases h1 : (F.sec (ks (φ₀ N))).sheet (z₀ N)
      · exact (hN N le_rfl).1 h1
      · exact (hN N le_rfl).2 h1
    obtain ⟨i₀, hi₀_freq⟩ := hbool_freq
    obtain ⟨φ₁, hφ₁_mono, hφ₁_sh⟩ := Filter.extraction_of_frequently_atTop hi₀_freq
    let idx₁ : ℕ → ℕ := φ₀ ∘ φ₁
    let s_seq₁ : ℕ → ℝ := fun m =>
      (F.sec (ks (idx₁ m))).action (h_mult (ks (idx₁ m))) (z₀ (φ₁ m))
    have hs_mem : ∀ m, s_seq₁ m ∈ Icc (-(C + 1)) (C + 1) := by
      intro m
      have hhpos := (hφ₀ (φ₁ m)).1
      have hhM := (hφ₀ (φ₁ m)).2.1
      have he := (hφ₀ (φ₁ m)).2.2.1 (z₀ (φ₁ m)) (hz₀_mem (φ₁ m))
      have habs : |s_seq₁ m| ≤ C + 1 := by
        dsimp only [s_seq₁, idx₁, Function.comp_apply, ReturnSection.action]
        rw [abs_mul, abs_of_pos hhpos]
        have hmul := mul_lt_mul_of_pos_left he hhpos
        rw [mul_add, mul_div_cancel₀ _ hhpos.ne'] at hmul
        linarith
      exact abs_le.mp habs
    obtain ⟨s₀, _, φ₂, hφ₂_mono, hs_lim⟩ := isCompact_Icc.tendsto_subseq hs_mem
    let idx₂ : ℕ → ℕ := idx₁ ∘ φ₂
    let z₂ : ℕ → Torus := fun m => z₀ (φ₁ (φ₂ m))
    let q_raw : ℕ → ℝ := fun m =>
      let k := ks (idx₂ m)
      let s := (F.sec k).action (h_mult k) (z₂ m)
      2 * Real.pi * (F.phaseLift k (z₂ m) + if s < 0 then (1 / 2 : ℝ) else 0)
    let p_raw : ℕ → ℝ := fun m =>
      let k := ks (idx₂ m)
      q_raw m - 2 * Real.pi * F.delay k i₀ ((F.sec k).energy (z₂ m))
    choose q_rep hq_mem hq_eq using fun m => exists_radianCircle_rep_mem_Icc (q_raw m)
    choose p_rep hp_mem hp_eq using fun m => exists_radianCircle_rep_mem_Icc (p_raw m)
    obtain ⟨q₀, _, φ₃, hφ₃_mono, hq_lim⟩ := isCompact_Icc.tendsto_subseq hq_mem
    obtain ⟨p₀, _, φ₄, hφ₄_mono, hp_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun m => hp_mem (φ₃ m))
    let ψ : ℕ → ℕ := φ₂ ∘ φ₃ ∘ φ₄
    have hψ_mono : StrictMono ψ := hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono)
    let sub : ℕ → ℕ := φ₀ ∘ φ₁ ∘ ψ
    have hsub_mono : StrictMono sub := hφ₀_mono.comp (hφ₁_mono.comp hψ_mono)
    let zs : ℕ → Torus := fun r => z₀ (φ₁ (ψ r))
    have hs_sub : Tendsto (fun r => (F.sec (ks (sub r))).action (h_mult (ks (sub r))) (zs r))
        atTop (𝓝 s₀) :=
      hs_lim.comp (hφ₃_mono.comp hφ₄_mono).tendsto_atTop
    have hs₀_lo : C / 3 ≤ |s₀| :=
      ge_of_tendsto' hs_sub.abs (fun r => hz₀_act (φ₁ (ψ r)))
    have hs₀_ne : s₀ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hs₀_lo; linarith
    have hs₀_hi : |s₀| ≤ C := by
      have hupper : Tendsto (fun r => C + h_mult (ks (sub r)) * M₀) atTop (𝓝 (C + 0 * M₀)) :=
        tendsto_const_nhds.add ((hh_lim.comp hsub_mono.tendsto_atTop).mul_const M₀)
      rw [zero_mul, add_zero] at hupper
      refine le_of_tendsto_of_tendsto' hs_sub.abs hupper (fun r => ?_)
      have hhpos : 0 < h_mult (ks (φ₀ (φ₁ (ψ r)))) := (hφ₀ (φ₁ (ψ r))).1
      have he : |(F.sec (ks (φ₀ (φ₁ (ψ r))))).energy (zs r)| <
          C / h_mult (ks (φ₀ (φ₁ (ψ r)))) + M₀ :=
        (hφ₀ (φ₁ (ψ r))).2.2.1 (zs r) (hz₀_mem (φ₁ (ψ r)))
      dsimp only [sub, Function.comp_apply, ReturnSection.action]
      rw [abs_mul, abs_of_pos hhpos]
      have hmul := mul_lt_mul_of_pos_left he hhpos
      rw [mul_add, mul_div_cancel₀ _ hhpos.ne'] at hmul
      exact hmul.le
    have hcoe_cont : Continuous (fun x : ℝ => (x : RadianCircle)) :=
      QuotientAddGroup.continuous_mk
    have hq_rad : Tendsto (fun r =>
        let s := (F.sec (ks (sub r))).action (h_mult (ks (sub r))) (zs r)
        ((2 * Real.pi * (F.phaseLift (ks (sub r)) (zs r) +
          if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
        atTop (𝓝 (q₀ : RadianCircle)) := by
      have h1 := (hcoe_cont.tendsto q₀).comp (hq_lim.comp hφ₄_mono.tendsto_atTop)
      exact h1.congr fun r => hq_eq (φ₃ (φ₄ r))
    have hp_rad : Tendsto (fun r =>
        let s := (F.sec (ks (sub r))).action (h_mult (ks (sub r))) (zs r)
        let qr := 2 * Real.pi * (F.phaseLift (ks (sub r)) (zs r) +
          if s < 0 then (1 / 2 : ℝ) else 0)
        ((qr - 2 * Real.pi * F.delay (ks (sub r)) i₀ ((F.sec (ks (sub r))).energy (zs r)) : ℝ) :
          RadianCircle))
        atTop (𝓝 (p₀ : RadianCircle)) := by
      have h1 := (hcoe_cont.tendsto p₀).comp hp_lim
      exact h1.congr fun r => hp_eq (φ₃ (φ₄ r))
    have hcg := (F.centered_germ_limit (ks ∘ sub) D_plus D_minus
      (fun r => hks_pos (sub r))
      (hks_lim.comp hsub_mono.tendsto_atTop)
      (hDp.comp hsub_mono.tendsto_atTop)
      (hDm.comp hsub_mono.tendsto_atTop)
      zs s₀ q₀ p₀ i₀ hs₀_ne hs₀_hi
      (fun r => hφ₁_sh (ψ r)) hs_sub hq_rad hp_rad).2 (fun r => hz₀_mem (φ₁ (ψ r)))
    have hs_next := hcg.2.1
    have hs₀_le : |s₀| ≤ C / 4 :=
      le_of_tendsto' hs_next.abs (fun r => (hz₀_bad (φ₁ (ψ r))).le)
    linarith
  -- Combine all eventual properties along `atTop`
  have hall_ev : ∀ᶠ n in atTop,
      Nonempty (SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n)) := by
    have hh_le1 : ∀ᶠ n in atTop, h_mult (ks n) ≤ 1 :=
      (hh_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h
    have hh_chart : ∀ᶠ n in atTop, h_mult (ks n) * (M₀ + 2) ≤ C / 12 := by
      have hpos : (0 : ℝ) < C / 12 := by positivity
      have hev : ∀ᶠ n in atTop, h_mult (ks n) * (M₀ + 2) < C / 12 :=
        (hh_lim.mul_const (M₀ + 2)).eventually (by rw [zero_mul]; exact gt_mem_nhds hpos)
      exact hev.mono fun _ h => le_of_lt h
    have hh_area : ∀ᶠ n in atTop, h_mult (ks n) * M_area ≤ 2 * C := by
      have hpos : (0 : ℝ) < 2 * C := by positivity
      have hev : ∀ᶠ n in atTop, h_mult (ks n) * M_area < 2 * C :=
        (hh_lim.mul_const M_area).eventually (by rw [zero_mul]; exact gt_mem_nhds hpos)
      exact hev.mono fun _ h => le_of_lt h
    filter_upwards [hks_nhds.eventually hsplit.pos_h,
      hks_nhds.eventually hsplit.pos_b,
      hh_le1, hh_chart, hh_area,
      hks_nhds.eventually hflat_ev,
      hks_nhds.eventually harea_ev,
      hks_nhds.eventually hstep_ev,
      hks_nhds.eventually hgerms_ev,
      houter_ev, hinner_ev] with n hh_pos hb_pos hh1 hhc hha hfl har hst hge hout hinn
    obtain ⟨hmp, emb, hemb_meas, hemb_per, hemb_inj, hemb_good, _, hemb_inn, har_chart⟩ := hfl
    exact ⟨{
      hk_pos := hks_pos n
      ha_pos := ha_pos n
      hh_pos := hh_pos
      hh_le_one := hh1
      hh_small_chart := hhc
      hh_small_area := hha
      hb_pos := hb_pos
      hC_pos := hC
      hM₀_nn := hM₀_nn
      hM_area_nn := hM_area_nn
      hC₁_ge := hC₁_ge
      hC₂_pos := hC₂_pos
      returnMap_mp := hmp
      emb := emb
      emb_meas := hemb_meas
      emb_per := hemb_per
      emb_inj := hemb_inj
      emb_good := hemb_good
      emb_inner := hemb_inn
      area_chart := har_chart
      area_total := har
      stepBound_good := hst.1
      stepBound_log_tail := hst.2.2
      lift_per := hge.2.2.1
      lift_inj := hge.2.2.2.1
      prob_goodCarrier := hge.2.2.2.2.1
      good_germs := hge.2.2.2.2.2
      outer_returnInv_sheet := hout
      inner_returnInv_action := hinn
    }⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hall_ev
  exact ⟨M₀, M_area, C₁, C₂, n₀, hM₀_nn, hM_area_nn, hC₁_ge, hC₂_pos, hn₀⟩

end SmallParameterStandardMap.Excursions
