module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b1_ExteriorWindowMatch

@[expose] public section

/-!
# R22 Step 6a2c2b2b2. Mixed deep and exterior orbit comparisons

The two displacement sequences can both be nonzero. On a deep step use the
reciprocal step-bound disk. On a fixed exterior window the displacements can
be large. The signs of the two output energies and the sheet rule there
allow the same lift and derivative comparison on the enlarged cylinder.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}

/-- Local lift properties used repeatedly for comparison on segments. -/
structure LiftRules {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k M₀ C₁ : ℝ) : Prop where
  hC : 0 < C
  hh : 0 < h_mult k
  hsmall : h_mult k < 1
  hM : (M₀ + 2) * h_mult k < C / 4
  hC₁ : 2 ≤ C₁
  hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀
  hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2))
  hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂
  hsb_gc : ∀ z ∈ F.goodCarrier k,
      let s := (F.sec k).action (h_mult k) z
      let s' := (F.sec k).action (h_mult k) ((F.sec k).returnMap z)
      s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹)
  hback_deep : ∀ z₀ ∈ F.goodCarrier k, ∀ z₀' ∈ F.goodCarrier k,
      let z₁ := (F.sec k).returnMap z₀; let z₁' := (F.sec k).returnMap z₀'
      let Bz := (F.sec k).stepBound z₀
      (F.sec k).sheet z₁' = (F.sec k).sheet z₁ →
      ∀ (m₁ : ℤ) (du' dv' : ℝ),
        F.phaseLift k z₁' + (m₁ : ℝ) = F.phaseLift k z₁ + du' →
        (F.sec k).energy z₁' = (F.sec k).energy z₁ + dv' →
        du' ^ 2 + dv' ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 →
        ∃ ζ : ℂ × ℂ, ζ.1.im = 0 ∧ ζ.2.im = 0 ∧ ζ.1.re ^ 2 + ζ.2.re ^ 2 < Bz⁻¹ ^ 2 ∧
          centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) ∧
          (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
          (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧
          ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re
  hgerm_gc : ∀ z ∈ F.goodCarrier k,
      let Bz := (F.sec k).stepBound z
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧
      2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ,
        F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
           (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ,
          let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z
          let dv := (F.sec k).energy z' - (F.sec k).energy z
          du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
          (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
          ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
            (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
            (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
             (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r
  hdet : ∀ z ∈ F.goodCarrier k,
    ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 →
      cJacDet (centeredSectionLiftStep F k z) ζ = 1
  hreal : ∀ z ∈ F.goodCarrier k, ∀ u v : ℝ,
    ‖(u : ℂ)‖ ^ 2 + ‖(v : ℂ)‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 →
      (centeredSectionLiftStep F k z (u,v)).1.im = 0 ∧
      (centeredSectionLiftStep F k z (u,v)).2.im = 0
  hfd : ∀ z ∈ F.goodCarrier k, ∀ w : ℂ × ℂ, fderiv ℂ (centeredSectionLiftStep F k z) (0,0) w =
    matAppComplex ((F.sec k).returnDeriv z) w

theorem eventually_liftRules (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {ks : ℕ → ℝ} {Dp Dm : ℝ} (hk : ∀ n, 0 < ks n) (ht : Tendsto ks atTop (𝓝 0))
    (hp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 Dp))
    (hm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 Dm)) :
    ∃ M₀ C₁, ∀ᶠ n in atTop, LiftRules F (ks n) M₀ C₁ := by
  have hkt := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := Ioi (0 : ℝ)) _ ht (Eventually.of_forall hk)
  obtain ⟨M₀, _, he⟩ := F.flat_chart
  obtain ⟨C₁, _, hC₁, _, hs⟩ := F.stepBound_tail
  obtain ⟨_, _, _, _, _, hg⟩ := F.analytic_germs
  have ht0 := (h_mult_tendsto_zero hSplit).comp hkt
  refine ⟨M₀,C₁,?_⟩
  filter_upwards [hkt.eventually hSplit.pos_h, ht0.eventually (gt_mem_nhds zero_lt_one),
    (ht0.const_mul (M₀ + 2)).eventually (gt_mem_nhds (show (M₀+2)*0 < C/4 by linarith)),
    hkt.eventually he, hkt.eventually hs, hkt.eventually hg,
    real_orbit_step_backward hSplit hC F hk ht hp hm,
    hkt.eventually F.sectionLiftStep_holo_det_one.1] with n hh h1 hM he' hs' hg' hb hd
  obtain ⟨_, _, _, _, _, he₀, _, _, _⟩ := he'
  obtain ⟨_, _, hper, hinj, _, hgr⟩ := hg'
  refine ⟨hC,hh,h1,hM,hC₁,fun z hz => (he₀ z hz).1,hper,hinj,hs'.1,hb,?_,hd,?_,?_⟩
  · intro z hz
    obtain ⟨_, _, hri, _, _, _, hB, hw, hms, hstep, g, _, hg_d, _, hg_eq, _⟩ := hgr z hz
    exact ⟨hri,hB,hw,hms,hstep,hg_d.congr fun ζ hζ => (hg_eq ζ hζ).symm⟩
  · intro z hz u v huv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, g, _, _, _, hg_eq, _, _, _, hg_r, _⟩ := hgr z hz
    rw [show centeredSectionLiftStep F (ks n) z (u,v) = g (u,v) from (hg_eq _ huv).symm]
    exact ⟨(hg_r u v huv).1,(hg_r u v huv).2.1⟩
  · intro z hz
    obtain ⟨_, _, _, _, _, _, hB, _, _, _, g, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩ := hgr z hz
    exact fderiv_centeredSectionLiftStep_zero F ⟨hB,g,hg_d,hg_eq,hg_fd⟩

variable {M₀ C₁ : ℝ}

def realPair (u : ℂ × ℂ) : Prop := u.1.im = 0 ∧ u.2.im = 0

def rePair (u : ℂ × ℂ) : ℝ × ℝ := (u.1.re,u.2.re)

lemma realPair.coe {u : ℂ × ℂ} (h : realPair u) : ofReal2 (rePair u) = u :=
  Prod.ext (Complex.ext rfl h.1.symm) (Complex.ext rfl h.2.symm)

lemma realPair.ofReal (v : ℝ × ℝ) : realPair (ofReal2 v) := ⟨rfl,rfl⟩

/-- The same point in the enlarged cylinder, using displacements based on different orbits. -/
def LiftMatch (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (z₁ z₂ : Torus) (u₁ u₂ : ℂ × ℂ) : Prop :=
  (F.sec k).sheet z₁ = (F.sec k).sheet z₂ ∧ ∃ m : ℤ,
    F.phaseLift k z₁ + u₁.1.re = F.phaseLift k z₂ + (m : ℝ) + u₂.1.re ∧
    (F.sec k).energy z₁ + u₁.2.re = (F.sec k).energy z₂ + u₂.2.re

/-- Conditions for comparison beyond the reciprocal step-bound ball. -/
structure ExteriorStep (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (z w : Torus) (u v : ℂ × ℂ) : Prop where
  sheet : (F.sec k).sheet w =
    if 0 < (F.sec k).energy w + v.2.re then (F.sec k).sheet z else !(F.sec k).sheet z
  cyl : |h_mult k * ((F.sec k).energy z + u.2.re)| < (3 / 2 : ℝ) * C
  ne : (F.sec k).energy w + v.2.re ≠ 0
  diff : DifferentiableAt ℂ (centeredSectionLiftStep F k z) u

lemma LiftRules.exteriorStep {z w : Torus} {u v : ℂ × ℂ} (R : LiftRules F k M₀ C₁)
    (hz : z ∈ F.goodCarrier k)
    (hsh : (F.sec k).sheet w =
      if 0 < (F.sec k).energy w then (F.sec k).sheet z else !(F.sec k).sheet z)
    (hc : |h_mult k * u.2.re| < C/4)
    (hs : |h_mult k * v.2.re| < |(F.sec k).action (h_mult k) w|)
    (hd : DifferentiableAt ℂ (centeredSectionLiftStep F k z) u) :
    ExteriorStep F k z w u v := by
  have h := R.hh
  rw [ReturnSection.action, abs_mul, abs_mul] at hs
  have hs' := (mul_lt_mul_iff_right₀ (abs_pos.mpr h.ne')).mp hs
  have hne : (F.sec k).energy w + v.2.re ≠ 0 ∧
      (0 < (F.sec k).energy w + v.2.re ↔ 0 < (F.sec k).energy w) := by
    rcases le_total 0 ((F.sec k).energy w) with hp | hn
    · rw [abs_of_nonneg hp, abs_lt] at hs'
      constructor
      · linarith
      · constructor <;> intro <;> linarith
    · rw [abs_of_nonpos hn, abs_lt] at hs'
      constructor
      · linarith
      · constructor <;> intro <;> linarith
  refine ⟨by simpa only [hne.2] using hsh,?_,hne.1,hd⟩
  have hb := mul_lt_mul_of_pos_left (R.hgc_emb z hz) h
  rw [mul_add, mul_div_cancel₀ _ h.ne'] at hb
  rw [mul_add]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_of_pos h]
  linarith only [hb,hc,h,R.hM]

lemma LiftRules.action_lower (R : LiftRules F k M₀ C₁) {z : Torus} (hz : z ∈ F.goodCarrier k)
    {B : ℝ} (hb : (F.sec k).stepBound z ≤ B) :
    2 / B ≤ |(F.sec k).action (h_mult k) z| ∧
    2 / B ≤ |(F.sec k).action (h_mult k) ((F.sec k).returnMap z)| := by
  have hp : 0 < B := by linarith only [hb,(R.hgerm_gc z hz).2.1]
  obtain ⟨ha,ha',he⟩ := R.hsb_gc z hz
  have h1 : 2 * |(F.sec k).action (h_mult k) z|⁻¹ ≤ B := by
    rw [he] at hb
    nlinarith [R.hC₁, inv_nonneg.mpr (abs_nonneg ((F.sec k).action (h_mult k) z)),
      inv_nonneg.mpr (abs_nonneg ((F.sec k).action (h_mult k) ((F.sec k).returnMap z)))]
  have h2 : 2 * |(F.sec k).action (h_mult k) ((F.sec k).returnMap z)|⁻¹ ≤ B := by
    rw [he] at hb
    nlinarith [R.hC₁, inv_nonneg.mpr (abs_nonneg ((F.sec k).action (h_mult k) z)),
      inv_nonneg.mpr (abs_nonneg ((F.sec k).action (h_mult k) ((F.sec k).returnMap z)))]
  rw [← div_eq_mul_inv,div_le_iff₀ (abs_pos.mpr ha), mul_comm B] at h1
  rw [← div_eq_mul_inv,div_le_iff₀ (abs_pos.mpr ha'), mul_comm B] at h2
  exact ⟨(div_le_iff₀ hp).mpr h1,(div_le_iff₀ hp).mpr h2⟩


lemma LiftRules.step_eval (R : LiftRules F k M₀ C₁) {z w : Torus} {u v : ℂ × ℂ}
    (hz : z ∈ F.goodCarrier k) (hw : w = (F.sec k).returnMap z)
    (hu : realPair u) (hv : realPair v) (hstep : v = centeredSectionLiftStep F k z u) :
    ∃ m : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
      (((F.phaseLift k z + u.1.re : ℝ) : ℂ), (((F.sec k).energy z + u.2.re : ℝ) : ℂ)) =
      (((F.phaseLift k w + (m : ℝ) + v.1.re : ℝ) : ℂ), (((F.sec k).energy w + v.2.re : ℝ) : ℂ)) := by
  obtain ⟨m,hm⟩ := (R.hgerm_gc z hz).2.2.2.1
  refine ⟨m,?_⟩
  rw [← hw] at hm
  have harg : ((F.phaseLift k z : ℂ) + u.1, ((F.sec k).energy z : ℂ) + u.2) =
      (((F.phaseLift k z + u.1.re : ℝ) : ℂ), (((F.sec k).energy z + u.2.re : ℝ) : ℂ)) := by
    ext <;> apply Complex.ext <;> simp [hu.1,hu.2]
  dsimp only [centeredSectionLiftStep] at hstep
  rw [hm,harg] at hstep
  have h1 := congrArg Prod.fst hstep
  have h2 := congrArg Prod.snd hstep
  dsimp only at h1 h2
  apply Prod.ext <;> dsimp only
  · rw [eq_add_of_sub_eq h1.symm]
    push_cast
    rw [add_comm v.1,show (v.1.re : ℂ) = v.1 from Complex.ext rfl hv.1.symm]
  · rw [eq_add_of_sub_eq h2.symm,Complex.ofReal_add]
    rw [add_comm v.2,show (v.2.re : ℂ) = v.2 from Complex.ext rfl hv.2.symm]

lemma LiftRules.exterior_match (R : LiftRules F k M₀ C₁)
    {z₁ w₁ z₂ w₂ : Torus} {u₁ v₁ u₂ v₂ : ℂ × ℂ}
    (hz₁ : z₁ ∈ F.goodCarrier k) (hw₁ : w₁ = (F.sec k).returnMap z₁)
    (hz₂ : z₂ ∈ F.goodCarrier k) (hw₂ : w₂ = (F.sec k).returnMap z₂)
    (hu₁ : realPair u₁) (hv₁ : realPair v₁) (hu₂ : realPair u₂) (hv₂ : realPair v₂)
    (hs₁ : v₁ = centeredSectionLiftStep F k z₁ u₁) (hs₂ : v₂ = centeredSectionLiftStep F k z₂ u₂)
    (he₁ : ExteriorStep F k z₁ w₁ u₁ v₁) (he₂ : ExteriorStep F k z₂ w₂ u₂ v₂)
    (hi : LiftMatch F k z₁ z₂ u₁ u₂ ∨ LiftMatch F k w₁ w₂ v₁ v₂) :
    LiftMatch F k z₁ z₂ u₁ u₂ ∧ LiftMatch F k w₁ w₂ v₁ v₂ ∧
      fderiv ℂ (centeredSectionLiftStep F k z₁) u₁ =
      fderiv ℂ (centeredSectionLiftStep F k z₂) u₂ := by
  obtain ⟨m₁,h₁⟩ := R.step_eval hz₁ hw₁ hu₁ hv₁ hs₁
  obtain ⟨m₂,h₂⟩ := R.step_eval hz₂ hw₂ hu₂ hv₂ hs₂
  have hn₁ : (F.sectionLiftStep k ((F.sec k).sheet z₁)
      (((F.phaseLift k z₁ + u₁.1.re : ℝ) : ℂ), (((F.sec k).energy z₁ + u₁.2.re : ℝ) : ℂ))).2.re ≠ 0 := by
    rw [h₁]; exact he₁.ne
  have hn₂ : (F.sectionLiftStep k ((F.sec k).sheet z₂)
      (((F.phaseLift k z₂ + u₂.1.re : ℝ) : ℂ), (((F.sec k).energy z₂ + u₂.2.re : ℝ) : ℂ))).2.re ≠ 0 := by
    rw [h₂]; exact he₂.ne
  have hstart : LiftMatch F k z₁ z₂ u₁ u₂ := by
    rcases hi with hm | ⟨hsh,m,hx,hw⟩
    · exact hm
    rw [he₁.sheet,he₂.sheet] at hsh
    obtain ⟨hsh',hw',m',hx'⟩ := R.hinj_cyl _ _ _ _ _ _ he₁.cyl he₂.cyl hn₁ hn₂
      (by rw [h₁,h₂]; exact hsh) (by rw [h₁,h₂]; exact hw)
      ⟨m₂-m₁-m, by rw [h₁,h₂]; simp only [Complex.ofReal_re]; push_cast; linarith⟩
    exact ⟨hsh',-m',by push_cast; linarith,hw'⟩
  refine ⟨hstart,?_⟩
  obtain ⟨hsh,m,hx,hw⟩ := hstart
  refine ⟨?_,fderiv_centeredSectionLiftStep_shifted_eq_at F R.hper_cyl hsh hu₁ hu₂ hx hw
    he₁.diff he₂.diff he₁.cyl hn₁ hn₂⟩
  have hxeq : F.phaseLift k z₂ + u₂.1.re + (m : ℝ) = F.phaseLift k z₁ + u₁.1.re := by linarith
  have hper := sectionLiftStep_add_int_cyl F (k := k) (i := (F.sec k).sheet z₂)
    (x := F.phaseLift k z₂ + u₂.1.re) (w := (F.sec k).energy z₂ + u₂.2.re)
    (fun x hn => ((R.hper_cyl _ x _ he₂.cyl).2 hn).2) m hn₂
    (by rw [hxeq,←hw,←hsh]; exact hn₁)
  rw [h₂,hxeq,←hw,←hsh,h₁] at hper
  have hx' := congrArg (fun p : ℂ × ℂ => p.1.re) hper
  have hw' := congrArg (fun p : ℂ × ℂ => p.2.re) hper
  simp only [Complex.ofReal_re,Complex.add_re,Complex.intCast_re] at hx' hw'
  exact ⟨by rw [he₁.sheet,he₂.sheet,hw',hsh],m₂+m-m₁,by push_cast; linarith,hw'⟩

/-- A step on a matched segment can be deep or in the finite exterior window. -/
def ComparisonStep (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (z₁ w₁ z₂ w₂ : Torus) (u₁ v₁ u₂ v₂ : ℂ × ℂ) : Prop :=
  let B₁ := (F.sec k).stepBound z₁
  let B₂ := (F.sec k).stepBound z₂
  (norm2C u₁ + norm2C u₂ < (2 * B₁ ^ 2)⁻¹ ∧
    norm2C v₁ + norm2C v₂ < (2 * B₁ ^ 2)⁻¹ ∧
    norm2C u₂ < (2 * B₂ ^ 2)⁻¹ ∧ norm2C v₂ < (2 * B₂ ^ 2)⁻¹) ∨
  (ExteriorStep F k z₁ w₁ u₁ v₁ ∧ ExteriorStep F k z₂ w₂ u₂ v₂)

lemma LiftRules.mixed_match (R : LiftRules F k M₀ C₁)
    {orb₁ orb₂ : ℤ → Torus} {u₁ u₂ : ℤ → ℂ × ℂ} {a b t : ℤ}
    (hat : a ≤ t) (htb : t ≤ b)
    (ho₁ : ∀ i, orb₁ i ∈ F.goodCarrier k ∧ orb₁ (i+1) = (F.sec k).returnMap (orb₁ i))
    (ho₂ : ∀ i, orb₂ i ∈ F.goodCarrier k ∧ orb₂ (i+1) = (F.sec k).returnMap (orb₂ i))
    (hr₁ : ∀ i ∈ Set.Icc a b, realPair (u₁ i)) (hr₂ : ∀ i ∈ Set.Icc a b, realPair (u₂ i))
    (hs₁ : ∀ i : ℤ, a ≤ i → i < b → u₁ (i + 1) = centeredSectionLiftStep F k (orb₁ i) (u₁ i))
    (hs₂ : ∀ i : ℤ, a ≤ i → i < b → u₂ (i + 1) = centeredSectionLiftStep F k (orb₂ i) (u₂ i))
    (hs : ∀ i : ℤ, a ≤ i → i < b →
      ComparisonStep F k (orb₁ i) (orb₁ (i+1)) (orb₂ i) (orb₂ (i+1)) (u₁ i) (u₁ (i+1)) (u₂ i) (u₂ (i+1)))
    (hi : LiftMatch F k (orb₁ t) (orb₂ t) (u₁ t) (u₂ t)) :
    (∀ i ∈ Set.Icc a b, LiftMatch F k (orb₁ i) (orb₂ i) (u₁ i) (u₂ i)) ∧
    (∀ i : ℤ, a ≤ i → i < b → fderiv ℂ (centeredSectionLiftStep F k (orb₁ i)) (u₁ i) =
      fderiv ℂ (centeredSectionLiftStep F k (orb₂ i)) (u₂ i)) := by
  let P := fun i => LiftMatch F k (orb₁ i) (orb₂ i) (u₁ i) (u₂ i)
  have hstep : ∀ i : ℤ, a ≤ i → i < b → P i ∨ P (i+1) →
      P i ∧ P (i+1) ∧ fderiv ℂ (centeredSectionLiftStep F k (orb₁ i)) (u₁ i) =
      fderiv ℂ (centeredSectionLiftStep F k (orb₂ i)) (u₂ i) := by
    intro i hai hib hor
    rcases hs i hai hib with hd | ⟨he₁,he₂⟩
    · obtain ⟨j,hij,hji,hj⟩ : ∃ j, i ≤ j ∧ j ≤ i+1 ∧ P j := by
        rcases hor with h | h
        · exact ⟨i,le_rfl,by omega,h⟩
        · exact ⟨i+1,by omega,le_rfl,h⟩
      obtain ⟨h,hd',_⟩ := shifted_real_orbit_match F (u₁ := u₁) (u₂ := u₂) hij hji
        R.hC R.hh R.hsmall R.hM R.hC₁ R.hgc_emb R.hper_cyl R.hinj_cyl R.hsb_gc R.hback_deep R.hgerm_gc
        ho₁ ho₂ (fun l hl => hr₁ l ⟨hai.trans hl.1,hl.2.trans hib⟩)
        (fun l hl => hr₂ l ⟨hai.trans hl.1,hl.2.trans hib⟩)
        (fun l hl hl' => hs₁ l (by omega) (by omega)) (fun l hl hl' => hs₂ l (by omega) (by omega))
        (fun l hl hl' => by rw [show l = i by omega]; exact hd) hj.1 hj.2
      exact ⟨h i ⟨le_rfl,by omega⟩,h (i+1) ⟨by omega,le_rfl⟩,hd' i le_rfl (by omega)⟩
    · exact R.exterior_match (ho₁ i).1 (ho₁ i).2 (ho₂ i).1 (ho₂ i).2
        (hr₁ i ⟨hai,hib.le⟩) (hr₁ (i+1) ⟨by omega,hib⟩)
        (hr₂ i ⟨hai,hib.le⟩) (hr₂ (i+1) ⟨by omega,hib⟩) (hs₁ i hai hib) (hs₂ i hai hib) he₁ he₂ hor
  have hall : ∀ i ∈ Set.Icc a b, P i := by
    intro i h
    obtain ⟨ha,hb⟩ := h
    induction n : (i-t).natAbs generalizing i with
    | zero => rwa [show i = t by omega]
    | succ d ih =>
      rcases le_total i t with hle | hge
      · exact (hstep i ha (by omega) (.inr (ih (i+1) (by omega) (by omega) (by omega)))).1
      · have h := hstep (i-1) (by omega) (by omega) (.inl (ih (i-1) (by omega) (by omega) (by omega)))
        rw [sub_add_cancel] at h
        exact h.2.1
  exact ⟨hall,fun i hai hib => (hstep i hai hib (.inl (hall i ⟨hai,hib.le⟩))).2.2⟩

end

end SmallParameterStandardMap.R22.Step6
