module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b2b2_Eq12FullSeq
public import SmallParameterStandardMap.Convergence.R22.Step6a2b2b_ColShortOuter

@[expose] public section

/-!
# R22 Step 6a2c1a: Shifted Real-Orbit Match & `Δe_z` Determinant Cancellation

1. `clm2C_eq_of_real_eq`, `fderiv_real_im_zero_of_real_preserving`,
   `fderiv_centeredSectionLiftStep_shifted_eq`: real-preserving Jacobian & shifted step derivative.
2. `shifted_real_orbit_match`: propagates exact sheet, lifted coordinate, and step-derivative match
   forward and backward along deep germ segments `[t₁, t₂]` (works for both exact rows `u₂ = 0` and
   corrected columns `u₂ = Φ_Q · p₀`).
3. `blockCompCLM_eq_DΦ_mul_inv`, `blockCompCLM_eq_transferMat`, `matrix_inv_sub_bound`: chain-rule
   evaluation of `blockCompCLM` and `2 × 2` inverse perturbation.
4. `valley_dir_diff_from_eq12`: determinant-cancellation bound deriving `norm2 (e_0 - e_anc)`
   directly from `Eq12` and transfer proximity.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Real-Preserving Jacobians & Shifted Step Derivatives -/

lemma clm2C_eq_of_real_eq {L₁ L₂ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (h : ∀ v : ℝ × ℝ, L₁ (ofReal2 v) = L₂ (ofReal2 v)) : L₁ = L₂ := by
  apply ContinuousLinearMap.ext; intro w
  have hw : w = ofReal2 (w.1.re, w.2.re) + Complex.I • ofReal2 (w.1.im, w.2.im) := by
    ext <;> simp [ofReal2, mul_comm Complex.I, Complex.re_add_im]
  rw [hw, map_add, map_add, map_smul, map_smul, h, h]

lemma fderiv_real_im_zero_of_real_preserving {f : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) {p₀ : ℝ × ℝ} (hp₀ : ofReal2 p₀ ∈ U)
    (hf : DifferentiableOn ℂ f U)
    (hreal : ∀ q : ℝ × ℝ, ofReal2 q ∈ U → (f (ofReal2 q)).1.im = 0 ∧ (f (ofReal2 q)).2.im = 0)
    {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ w : ℂ × ℂ, fderiv ℂ f (ofReal2 p₀) w =
      (M 0 0 * w.1 + M 0 1 * w.2, M 1 0 * w.1 + M 1 1 * w.2)) :
    (∀ a b : Fin 2, (M a b).im = 0) ∧
    (∀ w : ℂ × ℂ, fderiv ℂ f (ofReal2 p₀) w = matAppComplex (Matrix.of fun a b => (M a b).re) w) := by
  have hda : HasFDerivAt f (fderiv ℂ f (ofReal2 p₀)) (ofReal2 p₀) :=
    (hf.differentiableAt (hU.mem_nhds hp₀)).hasFDerivAt
  have hdir : ∀ v : ℝ × ℝ,
      ((fderiv ℂ f (ofReal2 p₀) (ofReal2 v)).1.im = 0 ∧ (fderiv ℂ f (ofReal2 p₀) (ofReal2 v)).2.im = 0) := by
    intro v
    let γ : ℝ → ℂ × ℂ := fun t => ofReal2 (p₀.1 + t * v.1, p₀.2 + t * v.2)
    have hγ_da : HasDerivAt γ (ofReal2 v) (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => ((p₀.1 + t * v.1 : ℝ) : ℂ)) (v.1 : ℂ) (0 : ℝ) := by
        simpa [Function.comp_def, one_mul] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const (0 : ℝ) p₀.1).add ((hasDerivAt_id (0 : ℝ)).mul_const v.1))
      have h2 : HasDerivAt (fun t : ℝ => ((p₀.2 + t * v.2 : ℝ) : ℂ)) (v.2 : ℂ) (0 : ℝ) := by
        simpa [Function.comp_def, one_mul] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const (0 : ℝ) p₀.2).add ((hasDerivAt_id (0 : ℝ)).mul_const v.2))
      exact h1.prodMk h2
    have hγ0 : γ 0 = ofReal2 p₀ := by simp [γ, ofReal2]
    have hda' : HasFDerivAt f ((fderiv ℂ f (ofReal2 p₀)).restrictScalars ℝ) (γ 0) := by
      rw [hγ0]; exact hda.restrictScalars ℝ
    have hcomp := hda'.comp_hasDerivAt (0 : ℝ) hγ_da
    have hmem_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγ_da.continuousAt.eventually (by rw [hγ0]; exact hU.mem_nhds hp₀)
    have him1_da : HasDerivAt (fun t : ℝ => (f (γ t)).1.im) (fderiv ℂ f (ofReal2 p₀) (ofReal2 v)).1.im (0 : ℝ) := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp)
      simpa [Function.comp_def] using h
    have him2_da : HasDerivAt (fun t : ℝ => (f (γ t)).2.im) (fderiv ℂ f (ofReal2 p₀) (ofReal2 v)).2.im (0 : ℝ) := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp)
      simpa [Function.comp_def] using h
    have him1_0 : (fun t : ℝ => (f (γ t)).1.im) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) :=
      hmem_ev.mono fun t ht => (hreal _ ht).1
    have him2_0 : (fun t : ℝ => (f (γ t)).2.im) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) :=
      hmem_ev.mono fun t ht => (hreal _ ht).2
    exact ⟨him1_da.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq him1_0),
      him2_da.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq him2_0)⟩
  have him_all : ∀ a b : Fin 2, (M a b).im = 0 := by
    intro a b
    fin_cases b
    · have h1 := hdir (1, 0); rw [hM (ofReal2 (1, 0))] at h1
      fin_cases a
      · simpa [ofReal2] using h1.1
      · simpa [ofReal2] using h1.2
    · have h1 := hdir (0, 1); rw [hM (ofReal2 (0, 1))] at h1
      fin_cases a
      · simpa [ofReal2] using h1.1
      · simpa [ofReal2] using h1.2
  refine ⟨him_all, fun w => ?_⟩
  rw [hM w]
  have hre_eq : ∀ a b : Fin 2, ((M a b).re : ℂ) = M a b := fun a b => Complex.ext (by simp) (by simp [him_all a b])
  ext <;> simp [matAppComplex, Matrix.of_apply, hre_eq]

private lemma ofReal2_eq_of_im_zero {u : ℂ × ℂ} (h1 : u.1.im = 0) (h2 : u.2.im = 0) :
    u = ofReal2 (u.1.re, u.2.re) := by
  ext
  · exact Complex.ext (by simp [ofReal2]) (by simp [ofReal2, h1])
  · exact Complex.ext (by simp [ofReal2]) (by simp [ofReal2, h2])

private lemma hasDerivAt_real_line (u : ℂ × ℂ) (v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => u + (t : ℂ) • ofReal2 v) (ofReal2 v) (0 : ℝ) := by
  have h1 : HasDerivAt (fun t : ℝ => u.1 + ((t * v.1 : ℝ) : ℂ)) (v.1 : ℂ) (0 : ℝ) := by
    have ht : HasDerivAt (fun t : ℝ => ((t * v.1 : ℝ) : ℂ)) (v.1 : ℂ) (0 : ℝ) := by
      simpa [Function.comp_def, one_mul] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const v.1)
    have hsum := (hasDerivAt_const (0 : ℝ) u.1).add ht
    rwa [zero_add] at hsum
  have h2 : HasDerivAt (fun t : ℝ => u.2 + ((t * v.2 : ℝ) : ℂ)) (v.2 : ℂ) (0 : ℝ) := by
    have ht : HasDerivAt (fun t : ℝ => ((t * v.2 : ℝ) : ℂ)) (v.2 : ℂ) (0 : ℝ) := by
      simpa [Function.comp_def, one_mul] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const v.2)
    have hsum := (hasDerivAt_const (0 : ℝ) u.2).add ht
    rwa [zero_add] at hsum
  have hp := h1.prodMk h2
  convert hp using 1
  · funext t; ext <;> simp [ofReal2]
  · rfl

/-- Shifted-point `fderiv` equality for `centeredSectionLiftStep` along two good centers on the
same sheet whose lifted inputs agree modulo `(m, 0)` with `m : ℤ`. -/
lemma fderiv_centeredSectionLiftStep_shifted_eq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    {z₁ z₂ : Torus} {u₁ u₂ : ℂ × ℂ} {m : ℤ}
    (hsh : (F.sec k).sheet z₁ = (F.sec k).sheet z₂)
    (hu₁_im : u₁.1.im = 0 ∧ u₁.2.im = 0) (hu₂_im : u₂.1.im = 0 ∧ u₂.2.im = 0)
    (hx : F.phaseLift k z₁ + u₁.1.re = F.phaseLift k z₂ + (m : ℝ) + u₂.1.re)
    (hw : (F.sec k).energy z₁ + u₁.2.re = (F.sec k).energy z₂ + u₂.2.re)
    (hU₁ : ‖u₁.1‖ ^ 2 + ‖u₁.2‖ ^ 2 < ((F.sec k).stepBound z₁)⁻¹ ^ 2)
    (hU₂ : ‖u₂.1‖ ^ 2 + ‖u₂.2‖ ^ 2 < ((F.sec k).stepBound z₂)⁻¹ ^ 2)
    (hg₁ : DifferentiableOn ℂ (centeredSectionLiftStep F k z₁)
      { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z₁)⁻¹ ^ 2 })
    (hg₂ : DifferentiableOn ℂ (centeredSectionLiftStep F k z₂)
      { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z₂)⁻¹ ^ 2 })
    (hcyl : |h_mult k * ((F.sec k).energy z₁ + u₁.2.re)| < (3 / 2 : ℝ) * C)
    (hne₁ : (F.sectionLiftStep k ((F.sec k).sheet z₁)
      (((F.phaseLift k z₁ + u₁.1.re : ℝ) : ℂ), (((F.sec k).energy z₁ + u₁.2.re : ℝ) : ℂ))).2.re ≠ 0)
    (hne₂ : (F.sectionLiftStep k ((F.sec k).sheet z₂)
      (((F.phaseLift k z₂ + u₂.1.re : ℝ) : ℂ), (((F.sec k).energy z₂ + u₂.2.re : ℝ) : ℂ))).2.re ≠ 0) :
    fderiv ℂ (centeredSectionLiftStep F k z₁) u₁ = fderiv ℂ (centeredSectionLiftStep F k z₂) u₂ := by
  let g₁ := centeredSectionLiftStep F k z₁
  let g₂ := centeredSectionLiftStep F k z₂
  have hU₁_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z₁)⁻¹ ^ 2 } :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
      continuous_const
  have hU₂_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z₂)⁻¹ ^ 2 } :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
      continuous_const
  have hda₁ : HasFDerivAt g₁ (fderiv ℂ g₁ u₁) u₁ := (hg₁.differentiableAt (hU₁_open.mem_nhds hU₁)).hasFDerivAt
  have hda₂ : HasFDerivAt g₂ (fderiv ℂ g₂ u₂) u₂ := (hg₂.differentiableAt (hU₂_open.mem_nhds hU₂)).hasFDerivAt
  have hu₁_eq := ofReal2_eq_of_im_zero hu₁_im.1 hu₁_im.2
  have hu₂_eq := ofReal2_eq_of_im_zero hu₂_im.1 hu₂_im.2
  apply clm2C_eq_of_real_eq; intro v
  let γ₁ : ℝ → ℂ × ℂ := fun t => u₁ + (t : ℂ) • ofReal2 v
  let γ₂ : ℝ → ℂ × ℂ := fun t => u₂ + (t : ℂ) • ofReal2 v
  have hcomp₁ : HasDerivAt (fun t : ℝ => g₁ (γ₁ t)) (fderiv ℂ g₁ u₁ (ofReal2 v)) (0 : ℝ) := by
    have h0 : γ₁ 0 = u₁ := by simp [γ₁]
    have hda' : HasFDerivAt g₁ ((fderiv ℂ g₁ u₁).restrictScalars ℝ) (γ₁ 0) := by
      rw [h0]; exact hda₁.restrictScalars ℝ
    exact hda'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_real_line u₁ v)
  have hcomp₂ : HasDerivAt (fun t : ℝ => g₂ (γ₂ t)) (fderiv ℂ g₂ u₂ (ofReal2 v)) (0 : ℝ) := by
    have h0 : γ₂ 0 = u₂ := by simp [γ₂]
    have hda' : HasFDerivAt g₂ ((fderiv ℂ g₂ u₂).restrictScalars ℝ) (γ₂ 0) := by
      rw [h0]; exact hda₂.restrictScalars ℝ
    exact hda'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_real_line u₂ v)
  have hcyl_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      |h_mult k * ((F.sec k).energy z₁ + u₁.2.re + t * v.2)| < (3 / 2 : ℝ) * C := by
    have hc : Continuous (fun t : ℝ => |h_mult k * ((F.sec k).energy z₁ + u₁.2.re + t * v.2)|) := by fun_prop
    have h0 : |h_mult k * ((F.sec k).energy z₁ + u₁.2.re + (0 : ℝ) * v.2)| < (3 / 2 : ℝ) * C := by
      simpa using hcyl
    exact hc.continuousAt.eventually (Iio_mem_nhds h0)
  have hne_ev : ∀ (z : Torus) (u : ℂ × ℂ), u = ofReal2 (u.1.re, u.2.re) →
      ContinuousAt (fun t : ℝ => centeredSectionLiftStep F k z (u + (t : ℂ) • ofReal2 v)) (0 : ℝ) →
      (F.sectionLiftStep k ((F.sec k).sheet z)
        (((F.phaseLift k z + u.1.re : ℝ) : ℂ), (((F.sec k).energy z + u.2.re : ℝ) : ℂ))).2.re ≠ 0 →
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        (F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + u.1.re + t * v.1 : ℝ) : ℂ),
           (((F.sec k).energy z + u.2.re + t * v.2 : ℝ) : ℂ))).2.re ≠ 0 := by
    intro z u hu_eq hcont hne
    have hc : ContinuousAt (fun t : ℝ => (centeredSectionLiftStep F k z (u + (t : ℂ) • ofReal2 v)).2.re) (0 : ℝ) :=
      (Complex.reCLM.continuous.continuousAt.comp (continuous_snd.continuousAt.comp hcont))
    have hval : ∀ t : ℝ, (centeredSectionLiftStep F k z (u + (t : ℂ) • ofReal2 v)).2.re +
        (F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ))).2.re =
        (F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + u.1.re + t * v.1 : ℝ) : ℂ),
           (((F.sec k).energy z + u.2.re + t * v.2 : ℝ) : ℂ))).2.re := fun t => by
      dsimp [centeredSectionLiftStep]
      have harg : ((F.phaseLift k z : ℂ) + (u.1 + (t : ℂ) * (ofReal2 v).1),
          ((F.sec k).energy z : ℂ) + (u.2 + (t : ℂ) * (ofReal2 v).2)) =
          (((F.phaseLift k z + u.1.re + t * v.1 : ℝ) : ℂ),
           (((F.sec k).energy z + u.2.re + t * v.2 : ℝ) : ℂ)) := by
        rw [hu_eq]; ext <;> simp [ofReal2] <;> ring
      rw [harg, sub_add_cancel]
    have hcont2 := (hc.add continuousAt_const).congr (Filter.Eventually.of_forall hval)
    exact hcont2.eventually (isOpen_ne.mem_nhds (by simpa using hne))
  have hne₁_ev := hne_ev z₁ u₁ hu₁_eq hcomp₁.continuousAt hne₁
  have hne₂_ev := hne_ev z₂ u₂ hu₂_eq hcomp₂.continuousAt hne₂
  let base₁ := F.sectionLiftStep k ((F.sec k).sheet z₁) ((F.phaseLift k z₁ : ℂ), ((F.sec k).energy z₁ : ℂ))
  let base₂ := F.sectionLiftStep k ((F.sec k).sheet z₂) ((F.phaseLift k z₂ : ℂ), ((F.sec k).energy z₂ : ℂ))
  let c_shift : ℂ × ℂ := ((m : ℂ) + base₂.1 - base₁.1, base₂.2 - base₁.2)
  have hev_eq : (fun t : ℝ => g₁ (γ₁ t)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => g₂ (γ₂ t) + c_shift) := by
    filter_upwards [hcyl_ev, hne₁_ev, hne₂_ev] with t ht_cyl ht_ne1 ht_ne2
    have hshift := sectionLiftStep_add_int_of_ne_zero F (k := k) (i := (F.sec k).sheet z₂)
      (x := F.phaseLift k z₂ + u₂.1.re + t * v.1) (w := (F.sec k).energy z₂ + u₂.2.re + t * v.2)
      (fun x' hne' => (hper_cyl _ x' _ (by rwa [← hw])).2 hne' |>.2) m
      ht_ne2 (by
        have hxeq : F.phaseLift k z₂ + u₂.1.re + t * v.1 + (m : ℝ) = F.phaseLift k z₁ + u₁.1.re + t * v.1 := by linarith
        rw [hxeq, ← hw, ← hsh]; exact ht_ne1)
    have hxeq : (F.phaseLift k z₁ : ℂ) + (γ₁ t).1 = ((F.phaseLift k z₂ + u₂.1.re + t * v.1 + (m : ℝ) : ℝ) : ℂ) := by
      dsimp [γ₁]; rw [hu₁_eq]
      rw [show F.phaseLift k z₂ + u₂.1.re + t * v.1 + (m : ℝ) = F.phaseLift k z₁ + u₁.1.re + t * v.1 by linarith]
      simp [ofReal2]; ring
    have hweq : ((F.sec k).energy z₁ : ℂ) + (γ₁ t).2 = (((F.sec k).energy z₂ + u₂.2.re + t * v.2 : ℝ) : ℂ) := by
      dsimp [γ₁]; rw [hu₁_eq]
      rw [show (F.sec k).energy z₂ + u₂.2.re + t * v.2 = (F.sec k).energy z₁ + u₁.2.re + t * v.2 by linarith]
      simp [ofReal2]; ring
    have hxeq2 : (F.phaseLift k z₂ : ℂ) + (γ₂ t).1 = ((F.phaseLift k z₂ + u₂.1.re + t * v.1 : ℝ) : ℂ) := by
      dsimp [γ₂]; rw [hu₂_eq]; simp [ofReal2]; ring
    have hweq2 : ((F.sec k).energy z₂ : ℂ) + (γ₂ t).2 = (((F.sec k).energy z₂ + u₂.2.re + t * v.2 : ℝ) : ℂ) := by
      dsimp [γ₂]; rw [hu₂_eq]; simp [ofReal2]; ring
    dsimp [g₁, g₂, centeredSectionLiftStep, c_shift, base₁, base₂]
    rw [hxeq, hweq, hsh, hshift, ← hxeq2, ← hweq2]
    ext
    · simp; ring
    · simp
  have hcomp₂' : HasDerivAt (fun t : ℝ => g₂ (γ₂ t) + c_shift) (fderiv ℂ g₂ u₂ (ofReal2 v)) (0 : ℝ) := by
    have h := hcomp₂.add (hasDerivAt_const (0 : ℝ) c_shift); rwa [add_zero] at h
  exact hcomp₁.unique (hcomp₂'.congr_of_eventuallyEq hev_eq)

/-! ## 2. Shifted Real-Orbit Match (Factored Forward & Backward Steps) -/

private lemma norm2C_re_helpers {u : ℂ × ℂ} (h1 : u.1.im = 0) (h2 : u.2.im = 0) :
    u.1.re ^ 2 + u.2.re ^ 2 = (norm2C u) ^ 2 ∧ |u.2.re| ≤ norm2C u := by
  have hn1 : ‖u.1‖ = |u.1.re| := by rw [← Complex.re_add_im u.1, h1]; simp
  have hn2 : ‖u.2‖ = |u.2.re| := by rw [← Complex.re_add_im u.2, h2]; simp
  refine ⟨?_, ?_⟩
  · rw [norm2C_sq, hn1, hn2, sq_abs, sq_abs]
  · rw [← hn2]; unfold norm2C; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u.1‖])

private lemma norm2C_sub_re_sq_le {u v : ℂ × ℂ}
    (hu : u.1.im = 0 ∧ u.2.im = 0) (hv : v.1.im = 0 ∧ v.2.im = 0) :
    (u.1.re - v.1.re) ^ 2 + (u.2.re - v.2.re) ^ 2 ≤ (norm2C u + norm2C v) ^ 2 := by
  have h1 := (norm2C_re_helpers hu.1 hu.2).1
  have h2 := (norm2C_re_helpers hv.1 hv.2).1
  have hcs : (u.1.re * v.1.re + u.2.re * v.2.re) ^ 2 ≤ (norm2C u) ^ 2 * (norm2C v) ^ 2 := by
    rw [← h1, ← h2]; nlinarith [sq_nonneg (u.1.re * v.2.re - u.2.re * v.1.re)]
  have habs : -(norm2C u * norm2C v) ≤ u.1.re * v.1.re + u.2.re * v.2.re := by
    have hle := le_of_sq_le_sq (by rwa [sq_abs, mul_pow] : |u.1.re * v.1.re + u.2.re * v.2.re| ^ 2 ≤ _)
      (mul_nonneg (norm2C_nonneg _) (norm2C_nonneg _))
    linarith [neg_le_abs (u.1.re * v.1.re + u.2.re * v.2.re)]
  nlinarith [h1, h2, habs]

private lemma sectionLiftStep_eval_of_centered_step {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    {z z_next : Torus} {u u_next : ℂ × ℂ} {ms : ℤ}
    (hnext : z_next = (F.sec k).returnMap z)
    (hu : u.1.im = 0 ∧ u.2.im = 0) (hun : u_next.1.im = 0 ∧ u_next.2.im = 0)
    (hstep : u_next = centeredSectionLiftStep F k z u)
    (hbs : F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
      (((F.phaseLift k ((F.sec k).returnMap z) + (ms : ℝ) : ℝ) : ℂ),
       (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) :
    F.sectionLiftStep k ((F.sec k).sheet z)
      (((F.phaseLift k z + u.1.re : ℝ) : ℂ), (((F.sec k).energy z + u.2.re : ℝ) : ℂ)) =
      (((F.phaseLift k z_next + (ms : ℝ) + u_next.1.re : ℝ) : ℂ),
       (((F.sec k).energy z_next + u_next.2.re : ℝ) : ℂ)) := by
  dsimp [centeredSectionLiftStep] at hstep
  rw [hbs, ← hnext, ofReal2_eq_of_im_zero hu.1 hu.2, ofReal2_eq_of_im_zero hun.1 hun.2] at hstep
  have h1 := congrArg Prod.fst hstep; have h2 := congrArg Prod.snd hstep
  dsimp [ofReal2] at h1 h2
  ext
  · calc (F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + u.1.re : ℝ) : ℂ), (((F.sec k).energy z + u.2.re : ℝ) : ℂ))).1
        = (F.sectionLiftStep k ((F.sec k).sheet z)
            ((F.phaseLift k z : ℂ) + (u.1.re : ℂ), ((F.sec k).energy z : ℂ) + (u.2.re : ℂ))).1 := by
          congr 2; push_cast; rfl
      _ = ((F.phaseLift k z_next + (ms : ℝ) : ℝ) : ℂ) + (u_next.1.re : ℂ) := by
          rw [eq_add_of_sub_eq h1.symm]; ring
      _ = (((F.phaseLift k z_next + (ms : ℝ) + u_next.1.re : ℝ) : ℂ)) := by push_cast; ring
  · calc (F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + u.1.re : ℝ) : ℂ), (((F.sec k).energy z + u.2.re : ℝ) : ℂ))).2
        = (F.sectionLiftStep k ((F.sec k).sheet z)
            ((F.phaseLift k z : ℂ) + (u.1.re : ℂ), ((F.sec k).energy z : ℂ) + (u.2.re : ℂ))).2 := by
          congr 2; push_cast; rfl
      _ = (((F.sec k).energy z_next : ℝ) : ℂ) + (u_next.2.re : ℂ) := by
          rw [eq_add_of_sub_eq h2.symm]; ring
      _ = ((((F.sec k).energy z_next + u_next.2.re : ℝ) : ℂ)) := by push_cast; ring

private lemma add_re_ne_zero_and_same_sign {w du : ℝ} (h : |du| < |w|) :
    w + du ≠ 0 ∧ 0 < (w + du) * w := by
  have hw0 : w ≠ 0 := by intro h0; rw [h0, abs_zero] at h; linarith [abs_nonneg du]
  have hpos : 0 < (w + du) * w := by
    rcases lt_or_gt_of_ne hw0 with hneg | hpos
    · rw [abs_of_neg hneg] at h; nlinarith [le_abs_self du, neg_le_abs du]
    · rw [abs_of_pos hpos] at h; nlinarith [le_abs_self du, neg_le_abs du]
  exact ⟨fun h0 => by rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos, hpos⟩

private lemma stepBound_small_ineqs {B : ℝ} (hB : 2 ≤ B) :
    (2 * B ^ 2)⁻¹ < B⁻¹ ∧ (2 * B ^ 2)⁻¹ < 1 ∧ (2 * B ^ 2)⁻¹ < 2 / B := by
  have hB_pos : 0 < B := by linarith only [hB]
  have h1 : (2 * B ^ 2)⁻¹ < B⁻¹ := by rw [inv_lt_inv₀ (by positivity) hB_pos]; nlinarith only [hB]
  have h2 : B⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith only [hB]))
  have h3 : B⁻¹ < 2 / B := by rw [inv_eq_one_div]; exact div_lt_div_of_pos_right (by norm_num) hB_pos
  exact ⟨h1, h1.trans h2, h1.trans h3⟩

/-- **Shifted Real-Orbit Match:** propagates exact sheet + coordinate + `fderiv` match forward and
backward from an anchor `t₀ ∈ [t₁, t₂]` for two real step-preserving displacement sequences
`u₁, u₂` centered on `orb₁, orb₂` inside the deep germ disks `U_r2`. -/
lemma shifted_real_orbit_match {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k M₀ C₁ : ℝ}
    {orb₁ orb₂ : ℤ → Torus} {u₁ u₂ : ℤ → ℂ × ℂ} {t₁ t₂ t₀ : ℤ}
    (ht₀1 : t₁ ≤ t₀) (ht₀2 : t₀ ≤ t₂)
    (hC : 0 < C) (hh_pos : 0 < h_mult k) (hh_lt1 : h_mult k < 1)
    (hM_lt : (M₀ + 2) * h_mult k < C / 4) (hC₁ : 2 ≤ C₁)
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    (hsb_gc : ∀ z ∈ F.goodCarrier k,
      let s := (F.sec k).action (h_mult k) z
      let s' := (F.sec k).action (h_mult k) ((F.sec k).returnMap z)
      s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹))
    (hback_deep : ∀ z₀ ∈ F.goodCarrier k, ∀ z₀' ∈ F.goodCarrier k,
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
          ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re)
    (hgerm_gc : ∀ z ∈ F.goodCarrier k,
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
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r)
    (horb₁ : ∀ i : ℤ, orb₁ i ∈ F.goodCarrier k ∧ orb₁ (i + 1) = (F.sec k).returnMap (orb₁ i))
    (horb₂ : ∀ i : ℤ, orb₂ i ∈ F.goodCarrier k ∧ orb₂ (i + 1) = (F.sec k).returnMap (orb₂ i))
    (hu₁_real : ∀ i ∈ Set.Icc t₁ t₂, (u₁ i).1.im = 0 ∧ (u₁ i).2.im = 0)
    (hu₂_real : ∀ i ∈ Set.Icc t₁ t₂, (u₂ i).1.im = 0 ∧ (u₂ i).2.im = 0)
    (hu₁_step : ∀ i : ℤ, t₁ ≤ i → i < t₂ → u₁ (i + 1) = centeredSectionLiftStep F k (orb₁ i) (u₁ i))
    (hu₂_step : ∀ i : ℤ, t₁ ≤ i → i < t₂ → u₂ (i + 1) = centeredSectionLiftStep F k (orb₂ i) (u₂ i))
    (hsmall : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      let B₁ := (F.sec k).stepBound (orb₁ i); let B₂ := (F.sec k).stepBound (orb₂ i)
      norm2C (u₁ i) + norm2C (u₂ i) < (2 * B₁ ^ 2)⁻¹ ∧
      norm2C (u₁ (i + 1)) + norm2C (u₂ (i + 1)) < (2 * B₁ ^ 2)⁻¹ ∧
      norm2C (u₂ i) < (2 * B₂ ^ 2)⁻¹ ∧ norm2C (u₂ (i + 1)) < (2 * B₂ ^ 2)⁻¹)
    (hsh₀ : (F.sec k).sheet (orb₁ t₀) = (F.sec k).sheet (orb₂ t₀))
    (hpos₀ : ∃ m₀ : ℤ,
      F.phaseLift k (orb₁ t₀) + (u₁ t₀).1.re = F.phaseLift k (orb₂ t₀) + (m₀ : ℝ) + (u₂ t₀).1.re ∧
      (F.sec k).energy (orb₁ t₀) + (u₁ t₀).2.re = (F.sec k).energy (orb₂ t₀) + (u₂ t₀).2.re) :
    (∀ i ∈ Set.Icc t₁ t₂,
      (F.sec k).sheet (orb₁ i) = (F.sec k).sheet (orb₂ i) ∧
      ∃ m : ℤ,
        F.phaseLift k (orb₁ i) + (u₁ i).1.re = F.phaseLift k (orb₂ i) + (m : ℝ) + (u₂ i).1.re ∧
        (F.sec k).energy (orb₁ i) + (u₁ i).2.re = (F.sec k).energy (orb₂ i) + (u₂ i).2.re) ∧
    (∀ i : ℤ, t₁ ≤ i → i < t₂ →
      fderiv ℂ (centeredSectionLiftStep F k (orb₁ i)) (u₁ i) =
        fderiv ℂ (centeredSectionLiftStep F k (orb₂ i)) (u₂ i)) ∧
    blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb₁ (t₁ + (s : ℤ)))) (u₁ (t₁ + (s : ℤ))))
      (t₂ - t₁).toNat =
    blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb₂ (t₁ + (s : ℤ)))) (u₂ (t₁ + (s : ℤ))))
      (t₂ - t₁).toNat := by
  have hw_lb : ∀ z ∈ F.goodCarrier k,
      (2 : ℝ) / (F.sec k).stepBound z ≤ |(F.sec k).energy ((F.sec k).returnMap z)| := fun z hz => by
    have ⟨_, hs'_ne, hsb⟩ := hsb_gc z hz
    have hBz_pos : 0 < (F.sec k).stepBound z := by linarith [(hgerm_gc z hz).2.1]
    have hle : C₁ * |((F.sec k).action (h_mult k) ((F.sec k).returnMap z))|⁻¹ ≤ (F.sec k).stepBound z := by
      rw [hsb]; nlinarith [inv_nonneg.mpr (abs_nonneg ((F.sec k).action (h_mult k) z)), hC₁]
    have hact_lb : C₁ / (F.sec k).stepBound z ≤ |(F.sec k).action (h_mult k) ((F.sec k).returnMap z)| := by
      rw [div_le_iff₀ hBz_pos]
      have h1 := mul_le_mul_of_nonneg_right hle (abs_pos.mpr hs'_ne).le
      rwa [mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hs'_ne).ne', mul_one, mul_comm] at h1
    unfold ReturnSection.action at hact_lb
    rw [abs_mul, abs_of_pos hh_pos] at hact_lb
    have h1 : (2 : ℝ) / (F.sec k).stepBound z ≤ C₁ / (F.sec k).stepBound z :=
      div_le_div_of_nonneg_right hC₁ hBz_pos.le
    have h2 : h_mult k * |(F.sec k).energy ((F.sec k).returnMap z)| ≤ |(F.sec k).energy ((F.sec k).returnMap z)| :=
      mul_le_of_le_one_left (abs_nonneg _) hh_lt1.le
    linarith only [h1, hact_lb, h2]
  have hcyl_of : ∀ (z : Torus) (u : ℂ × ℂ), z ∈ F.goodCarrier k → u.1.im = 0 → u.2.im = 0 →
      norm2C u < 1 → |h_mult k * ((F.sec k).energy z + u.2.re)| < (3 / 2 : ℝ) * C := fun z u hz h1 h2 hu => by
    have he := hgc_emb z hz
    have hu2 : |u.2.re| < 1 := (norm2C_re_helpers h1 h2).2.trans_lt hu
    rw [abs_mul, abs_of_pos hh_pos]
    calc h_mult k * |(F.sec k).energy z + u.2.re|
        ≤ h_mult k * (|(F.sec k).energy z| + |u.2.re|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hh_pos.le
      _ < h_mult k * (C / h_mult k + M₀ + 1) := mul_lt_mul_of_pos_left (by linarith) hh_pos
      _ = C + (M₀ + 1) * h_mult k := by field_simp [hh_pos.ne']; ring
      _ < (3 / 2 : ℝ) * C := by linarith only [hM_lt, hh_pos, hC]
  -- Shared per-step lifted evaluation and nonvanishing on both orbits
  have hstep_vals : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      ∃ ms1 ms2 : ℤ,
        F.sectionLiftStep k ((F.sec k).sheet (orb₁ i))
          (((F.phaseLift k (orb₁ i) + (u₁ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₁ i) + (u₁ i).2.re : ℝ) : ℂ)) =
          (((F.phaseLift k (orb₁ (i + 1)) + (ms1 : ℝ) + (u₁ (i + 1)).1.re : ℝ) : ℂ),
           (((F.sec k).energy (orb₁ (i + 1)) + (u₁ (i + 1)).2.re : ℝ) : ℂ)) ∧
        F.sectionLiftStep k ((F.sec k).sheet (orb₂ i))
          (((F.phaseLift k (orb₂ i) + (u₂ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₂ i) + (u₂ i).2.re : ℝ) : ℂ)) =
          (((F.phaseLift k (orb₂ (i + 1)) + (ms2 : ℝ) + (u₂ (i + 1)).1.re : ℝ) : ℂ),
           (((F.sec k).energy (orb₂ (i + 1)) + (u₂ (i + 1)).2.re : ℝ) : ℂ)) ∧
        (F.sec k).energy (orb₁ (i + 1)) + (u₁ (i + 1)).2.re ≠ 0 ∧
        0 < ((F.sec k).energy (orb₁ (i + 1)) + (u₁ (i + 1)).2.re) * (F.sec k).energy (orb₁ (i + 1)) ∧
        (F.sec k).energy (orb₂ (i + 1)) + (u₂ (i + 1)).2.re ≠ 0 ∧
        0 < ((F.sec k).energy (orb₂ (i + 1)) + (u₂ (i + 1)).2.re) * (F.sec k).energy (orb₂ (i + 1)) := by
    intro i hi1 hi2
    have hg1 := hgerm_gc (orb₁ i) (horb₁ i).1; have hg2 := hgerm_gc (orb₂ i) (horb₂ i).1
    have hsm := hsmall i hi1 hi2
    have hB1 := stepBound_small_ineqs hg1.2.1; have hB2 := stepBound_small_ineqs hg2.2.1
    have hu1i := hu₁_real i ⟨hi1, hi2.le⟩; have hu2i := hu₂_real i ⟨hi1, hi2.le⟩
    have hu1n := hu₁_real (i + 1) ⟨by omega, hi2⟩; have hu2n := hu₂_real (i + 1) ⟨by omega, hi2⟩
    obtain ⟨ms1, hbs1⟩ := hg1.2.2.2.1; obtain ⟨ms2, hbs2⟩ := hg2.2.2.2.1
    have hv1 := sectionLiftStep_eval_of_centered_step F (horb₁ i).2 hu1i hu1n (hu₁_step i hi1 hi2) hbs1
    have hv2 := sectionLiftStep_eval_of_centered_step F (horb₂ i).2 hu2i hu2n (hu₂_step i hi1 hi2) hbs2
    have hw1n : |(u₁ (i + 1)).2.re| < |(F.sec k).energy (orb₁ (i + 1))| := by
      have h1 := hw_lb (orb₁ i) (horb₁ i).1; rw [← (horb₁ i).2] at h1
      exact ((norm2C_re_helpers hu1n.1 hu1n.2).2.trans_lt
        (by linarith [norm2C_nonneg (u₂ (i + 1)), hsm.2.1])).trans (hB1.2.2.trans_le h1)
    have hw2n : |(u₂ (i + 1)).2.re| < |(F.sec k).energy (orb₂ (i + 1))| := by
      have h2 := hw_lb (orb₂ i) (horb₂ i).1; rw [← (horb₂ i).2] at h2
      exact ((norm2C_re_helpers hu2n.1 hu2n.2).2.trans_lt hsm.2.2.2).trans (hB2.2.2.trans_le h2)
    have hs1 := add_re_ne_zero_and_same_sign hw1n
    have hs2 := add_re_ne_zero_and_same_sign hw2n
    exact ⟨ms1, ms2, hv1, hv2, hs1.1, hs1.2, hs2.1, hs2.2⟩
  -- Forward step `i → i + 1`
  have hstep_fwd : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      (F.sec k).sheet (orb₁ i) = (F.sec k).sheet (orb₂ i) →
      (∃ m : ℤ, F.phaseLift k (orb₁ i) + (u₁ i).1.re = F.phaseLift k (orb₂ i) + (m : ℝ) + (u₂ i).1.re ∧
        (F.sec k).energy (orb₁ i) + (u₁ i).2.re = (F.sec k).energy (orb₂ i) + (u₂ i).2.re) →
      (F.sec k).sheet (orb₁ (i + 1)) = (F.sec k).sheet (orb₂ (i + 1)) ∧
      ∃ m' : ℤ, F.phaseLift k (orb₁ (i + 1)) + (u₁ (i + 1)).1.re = F.phaseLift k (orb₂ (i + 1)) + (m' : ℝ) + (u₂ (i + 1)).1.re ∧
        (F.sec k).energy (orb₁ (i + 1)) + (u₁ (i + 1)).2.re = (F.sec k).energy (orb₂ (i + 1)) + (u₂ (i + 1)).2.re := by
    intro i hi1 hi2 hsh ⟨m, hx, hw⟩
    have hg1 := hgerm_gc (orb₁ i) (horb₁ i).1; have hsm := hsmall i hi1 hi2
    have hB1 := stepBound_small_ineqs hg1.2.1
    have hu1i := hu₁_real i ⟨hi1, hi2.le⟩; have hu2i := hu₂_real i ⟨hi1, hi2.le⟩
    have hcyl1 := hcyl_of (orb₁ i) (u₁ i) (horb₁ i).1 hu1i.1 hu1i.2
      (lt_trans (by linarith [norm2C_nonneg (u₂ i), hsm.1]) hB1.2.1)
    obtain ⟨ms1, ms2, hval1, hval2, hne1_r, hpos1, hne2_r, hpos2⟩ := hstep_vals i hi1 hi2
    have hne1 : (F.sectionLiftStep k ((F.sec k).sheet (orb₁ i))
        (((F.phaseLift k (orb₁ i) + (u₁ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₁ i) + (u₁ i).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
      rw [hval1]; simpa using hne1_r
    have hne2 : (F.sectionLiftStep k ((F.sec k).sheet (orb₂ i))
        (((F.phaseLift k (orb₂ i) + (u₂ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₂ i) + (u₂ i).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
      rw [hval2]; simpa using hne2_r
    have hper := sectionLiftStep_add_int_of_ne_zero F (k := k) (i := (F.sec k).sheet (orb₂ i))
      (x := F.phaseLift k (orb₂ i) + (u₂ i).1.re) (w := (F.sec k).energy (orb₂ i) + (u₂ i).2.re)
      (fun x' hne' => (hper_cyl _ x' _ (by rwa [← hw])).2 hne' |>.2) m
      hne2 (by rw [show F.phaseLift k (orb₂ i) + (u₂ i).1.re + (m : ℝ) = F.phaseLift k (orb₁ i) + (u₁ i).1.re by linarith,
        ← hw, ← hsh]; exact hne1)
    rw [hval2, show F.phaseLift k (orb₂ i) + (u₂ i).1.re + (m : ℝ) = F.phaseLift k (orb₁ i) + (u₁ i).1.re by linarith,
      ← hw, ← hsh, hval1] at hper
    have h1 := congrArg (fun p : ℂ × ℂ => p.1.re) hper
    have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hper
    simp only [Complex.ofReal_re, Complex.add_re, Complex.intCast_re] at h1 h2
    have hsgn : 0 < (F.sec k).energy (orb₂ (i + 1)) * (F.sec k).energy (orb₁ (i + 1)) := by
      rw [← h2] at hpos2
      have hprod := mul_pos hpos2 hpos1
      have hsq : 0 < ((F.sec k).energy (orb₁ (i + 1)) + (u₁ (i + 1)).2.re) ^ 2 :=
        sq_pos_of_ne_zero hne1_r
      nlinarith [hprod, hsq]
    have hdu_dv_lt : (F.phaseLift k (orb₂ i) + (m : ℝ) - F.phaseLift k (orb₁ i)) ^ 2 +
        ((F.sec k).energy (orb₂ i) - (F.sec k).energy (orb₁ i)) ^ 2 < ((F.sec k).stepBound (orb₁ i))⁻¹ ^ 2 := by
      rw [show F.phaseLift k (orb₂ i) + (m : ℝ) - F.phaseLift k (orb₁ i) = (u₁ i).1.re - (u₂ i).1.re by linarith,
        show (F.sec k).energy (orb₂ i) - (F.sec k).energy (orb₁ i) = (u₁ i).2.re - (u₂ i).2.re by linarith]
      exact (norm2C_sub_re_sq_le hu1i hu2i).trans_lt
        (pow_lt_pow_left₀ (hsm.1.trans hB1.1) (add_nonneg (norm2C_nonneg _) (norm2C_nonneg _)) (by norm_num))
    have hsh_next := (hg1.2.2.2.2.1 (orb₂ i) (horb₂ i).1 hsh.symm
      (by rw [← (horb₂ i).2, ← (horb₁ i).2]; exact hsgn) m hdu_dv_lt).1
    rw [← (horb₂ i).2, ← (horb₁ i).2] at hsh_next
    exact ⟨hsh_next.symm, ms2 - ms1 + m, by push_cast; linarith, h2⟩
  -- Backward step `i + 1 → i`
  have hstep_bwd : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      (F.sec k).sheet (orb₁ (i + 1)) = (F.sec k).sheet (orb₂ (i + 1)) →
      (∃ m' : ℤ, F.phaseLift k (orb₁ (i + 1)) + (u₁ (i + 1)).1.re = F.phaseLift k (orb₂ (i + 1)) + (m' : ℝ) + (u₂ (i + 1)).1.re ∧
        (F.sec k).energy (orb₁ (i + 1)) + (u₁ (i + 1)).2.re = (F.sec k).energy (orb₂ (i + 1)) + (u₂ (i + 1)).2.re) →
      (F.sec k).sheet (orb₁ i) = (F.sec k).sheet (orb₂ i) ∧
      ∃ m : ℤ, F.phaseLift k (orb₁ i) + (u₁ i).1.re = F.phaseLift k (orb₂ i) + (m : ℝ) + (u₂ i).1.re ∧
        (F.sec k).energy (orb₁ i) + (u₁ i).2.re = (F.sec k).energy (orb₂ i) + (u₂ i).2.re := by
    intro i hi1 hi2 hsh_n ⟨m', hx_n, hw_n⟩
    have hg1 := hgerm_gc (orb₁ i) (horb₁ i).1; have hg2 := hgerm_gc (orb₂ i) (horb₂ i).1
    have hsm := hsmall i hi1 hi2
    have hB1 := stepBound_small_ineqs hg1.2.1; have hB2 := stepBound_small_ineqs hg2.2.1
    have hu1i := hu₁_real i ⟨hi1, hi2.le⟩; have hu2i := hu₂_real i ⟨hi1, hi2.le⟩
    have hu1n := hu₁_real (i + 1) ⟨by omega, hi2⟩; have hu2n := hu₂_real (i + 1) ⟨by omega, hi2⟩
    let du' : ℝ := (u₁ (i + 1)).1.re - (u₂ (i + 1)).1.re
    let dv' : ℝ := (u₁ (i + 1)).2.re - (u₂ (i + 1)).2.re
    have hlt_r2 : du' ^ 2 + dv' ^ 2 < (2 * ((F.sec k).stepBound (orb₁ i)) ^ 2)⁻¹ ^ 2 :=
      (norm2C_sub_re_sq_le hu1n hu2n).trans_lt
        (pow_lt_pow_left₀ hsm.2.1 (add_nonneg (norm2C_nonneg _) (norm2C_nonneg _)) (by norm_num))
    obtain ⟨_, _, _, _, _, hsh_i, _, _, _⟩ :=
      hback_deep (orb₁ i) (horb₁ i).1 (orb₂ i) (horb₂ i).1 (by rw [← (horb₁ i).2, ← (horb₂ i).2]; exact hsh_n.symm)
        m' du' dv' (by rw [← (horb₁ i).2, ← (horb₂ i).2]; dsimp [du']; linarith)
        (by rw [← (horb₁ i).2, ← (horb₂ i).2]; dsimp [dv']; linarith) hlt_r2
    have hcyl1 := hcyl_of (orb₁ i) (u₁ i) (horb₁ i).1 hu1i.1 hu1i.2
      (lt_trans (by linarith [norm2C_nonneg (u₂ i), hsm.1]) hB1.2.1)
    have hcyl2 := hcyl_of (orb₂ i) (u₂ i) (horb₂ i).1 hu2i.1 hu2i.2 (hsm.2.2.1.trans hB2.2.1)
    obtain ⟨ms1, ms2, hval1, hval2, hne1_r, _, hne2_r, _⟩ := hstep_vals i hi1 hi2
    have hne1 : (F.sectionLiftStep k ((F.sec k).sheet (orb₁ i))
        (((F.phaseLift k (orb₁ i) + (u₁ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₁ i) + (u₁ i).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
      rw [hval1]; simpa using hne1_r
    have hne2 : (F.sectionLiftStep k ((F.sec k).sheet (orb₂ i))
        (((F.phaseLift k (orb₂ i) + (u₂ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₂ i) + (u₂ i).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
      rw [hval2]; simpa using hne2_r
    have hout_w : (F.sectionLiftStep k ((F.sec k).sheet (orb₁ i))
        (((F.phaseLift k (orb₁ i) + (u₁ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₁ i) + (u₁ i).2.re : ℝ) : ℂ))).2.re =
      (F.sectionLiftStep k ((F.sec k).sheet (orb₂ i))
        (((F.phaseLift k (orb₂ i) + (u₂ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₂ i) + (u₂ i).2.re : ℝ) : ℂ))).2.re := by
      rw [hval1, hval2]; simpa using hw_n
    have hout_x : ∃ m_out : ℤ, (F.sectionLiftStep k ((F.sec k).sheet (orb₁ i))
        (((F.phaseLift k (orb₁ i) + (u₁ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₁ i) + (u₁ i).2.re : ℝ) : ℂ))).1.re + (m_out : ℝ) =
      (F.sectionLiftStep k ((F.sec k).sheet (orb₂ i))
        (((F.phaseLift k (orb₂ i) + (u₂ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₂ i) + (u₂ i).2.re : ℝ) : ℂ))).1.re := by
      refine ⟨ms2 - ms1 - m', ?_⟩; rw [hval1, hval2]; simp only [Complex.ofReal_re]; push_cast; linarith
    obtain ⟨hsh_eq, hw_eq, m₀, hx_eq⟩ := hinj_cyl ((F.sec k).sheet (orb₁ i)) ((F.sec k).sheet (orb₂ i))
      (F.phaseLift k (orb₁ i) + (u₁ i).1.re) ((F.sec k).energy (orb₁ i) + (u₁ i).2.re)
      (F.phaseLift k (orb₂ i) + (u₂ i).1.re) ((F.sec k).energy (orb₂ i) + (u₂ i).2.re)
      hcyl1 hcyl2 hne1 hne2 (by rw [hout_w, hsh_i]) hout_w hout_x
    exact ⟨hsh_eq, -m₀, by push_cast; linarith, hw_eq⟩
  -- Propagate across `[t₁, t₂]`
  have hmatch_all : ∀ i ∈ Set.Icc t₁ t₂,
      (F.sec k).sheet (orb₁ i) = (F.sec k).sheet (orb₂ i) ∧
      ∃ m : ℤ,
        F.phaseLift k (orb₁ i) + (u₁ i).1.re = F.phaseLift k (orb₂ i) + (m : ℝ) + (u₂ i).1.re ∧
        (F.sec k).energy (orb₁ i) + (u₁ i).2.re = (F.sec k).energy (orb₂ i) + (u₂ i).2.re := by
    have hfwd_ind : ∀ N : ℕ, t₀ + (N : ℤ) ≤ t₂ →
        (F.sec k).sheet (orb₁ (t₀ + (N : ℤ))) = (F.sec k).sheet (orb₂ (t₀ + (N : ℤ))) ∧
        ∃ m : ℤ,
          F.phaseLift k (orb₁ (t₀ + (N : ℤ))) + (u₁ (t₀ + (N : ℤ))).1.re =
            F.phaseLift k (orb₂ (t₀ + (N : ℤ))) + (m : ℝ) + (u₂ (t₀ + (N : ℤ))).1.re ∧
          (F.sec k).energy (orb₁ (t₀ + (N : ℤ))) + (u₁ (t₀ + (N : ℤ))).2.re =
            (F.sec k).energy (orb₂ (t₀ + (N : ℤ))) + (u₂ (t₀ + (N : ℤ))).2.re := by
      intro N; induction N with
      | zero => intro _; simpa using And.intro hsh₀ hpos₀
      | succ d ih =>
        intro hd
        have ⟨hsh_d, hpos_d⟩ := ih (by omega)
        have hidx : t₀ + ((d + 1 : ℕ) : ℤ) = t₀ + (d : ℤ) + 1 := by push_cast; ring
        rw [hidx]; exact hstep_fwd (t₀ + (d : ℤ)) (by omega) (by omega) hsh_d hpos_d
    have hbwd_ind : ∀ N : ℕ, t₁ ≤ t₀ - (N : ℤ) →
        (F.sec k).sheet (orb₁ (t₀ - (N : ℤ))) = (F.sec k).sheet (orb₂ (t₀ - (N : ℤ))) ∧
        ∃ m : ℤ,
          F.phaseLift k (orb₁ (t₀ - (N : ℤ))) + (u₁ (t₀ - (N : ℤ))).1.re =
            F.phaseLift k (orb₂ (t₀ - (N : ℤ))) + (m : ℝ) + (u₂ (t₀ - (N : ℤ))).1.re ∧
          (F.sec k).energy (orb₁ (t₀ - (N : ℤ))) + (u₁ (t₀ - (N : ℤ))).2.re =
            (F.sec k).energy (orb₂ (t₀ - (N : ℤ))) + (u₂ (t₀ - (N : ℤ))).2.re := by
      intro N; induction N with
      | zero => intro _; simpa using And.intro hsh₀ hpos₀
      | succ d ih =>
        intro hd
        have ⟨hsh_d, hpos_d⟩ := ih (by omega)
        have hidx : t₀ - ((d + 1 : ℕ) : ℤ) + 1 = t₀ - (d : ℤ) := by push_cast; ring
        exact hstep_bwd (t₀ - ((d + 1 : ℕ) : ℤ)) (by omega) (by omega) (by rwa [hidx]) (by rwa [hidx])
    intro i ⟨hi1, hi2⟩
    rcases le_total t₀ i with hle | hge
    · have h := hfwd_ind (i - t₀).toNat (by omega)
      rwa [show t₀ + ((i - t₀).toNat : ℤ) = i by omega] at h
    · have h := hbwd_ind (t₀ - i).toNat (by omega)
      rwa [show t₀ - ((t₀ - i).toNat : ℤ) = i by omega] at h
  have hfd_all : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      fderiv ℂ (centeredSectionLiftStep F k (orb₁ i)) (u₁ i) =
        fderiv ℂ (centeredSectionLiftStep F k (orb₂ i)) (u₂ i) := by
    intro i hi1 hi2
    have ⟨hsh_i, m, hx_i, hw_i⟩ := hmatch_all i ⟨hi1, hi2.le⟩
    have hg1 := hgerm_gc (orb₁ i) (horb₁ i).1; have hg2 := hgerm_gc (orb₂ i) (horb₂ i).1
    have hsm := hsmall i hi1 hi2
    have hB1 := stepBound_small_ineqs hg1.2.1; have hB2 := stepBound_small_ineqs hg2.2.1
    have hu1i := hu₁_real i ⟨hi1, hi2.le⟩; have hu2i := hu₂_real i ⟨hi1, hi2.le⟩
    have hU1 : ‖(u₁ i).1‖ ^ 2 + ‖(u₁ i).2‖ ^ 2 < ((F.sec k).stepBound (orb₁ i))⁻¹ ^ 2 := by
      rw [← norm2C_sq]
      exact pow_lt_pow_left₀ ((by linarith [norm2C_nonneg (u₂ i), hsm.1] : norm2C (u₁ i) < _).trans hB1.1)
        (norm2C_nonneg _) (by norm_num)
    have hU2 : ‖(u₂ i).1‖ ^ 2 + ‖(u₂ i).2‖ ^ 2 < ((F.sec k).stepBound (orb₂ i))⁻¹ ^ 2 := by
      rw [← norm2C_sq]; exact pow_lt_pow_left₀ (hsm.2.2.1.trans hB2.1) (norm2C_nonneg _) (by norm_num)
    have hcyl1 := hcyl_of (orb₁ i) (u₁ i) (horb₁ i).1 hu1i.1 hu1i.2
      (lt_trans (by linarith [norm2C_nonneg (u₂ i), hsm.1]) hB1.2.1)
    obtain ⟨_, _, hval1, hval2, hne1_r, _, hne2_r, _⟩ := hstep_vals i hi1 hi2
    have hne1 : (F.sectionLiftStep k ((F.sec k).sheet (orb₁ i))
        (((F.phaseLift k (orb₁ i) + (u₁ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₁ i) + (u₁ i).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
      rw [hval1]; simpa using hne1_r
    have hne2 : (F.sectionLiftStep k ((F.sec k).sheet (orb₂ i))
        (((F.phaseLift k (orb₂ i) + (u₂ i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb₂ i) + (u₂ i).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
      rw [hval2]; simpa using hne2_r
    exact fderiv_centeredSectionLiftStep_shifted_eq F hper_cyl hsh_i hu1i hu2i hx_i hw_i hU1 hU2
      hg1.2.2.2.2.2 hg2.2.2.2.2.2 hcyl1 hne1 hne2
  refine ⟨hmatch_all, hfd_all, ?_⟩
  have hcongr : ∀ N : ℕ, t₁ + (N : ℤ) ≤ t₂ →
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb₁ (t₁ + (s : ℤ)))) (u₁ (t₁ + (s : ℤ)))) N =
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb₂ (t₁ + (s : ℤ)))) (u₂ (t₁ + (s : ℤ)))) N := by
    intro N; induction N with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd; simp only [blockCompCLM]
      rw [ih (by omega), hfd_all (t₁ + (d : ℤ)) (by omega) (by omega)]
  exact hcongr (t₂ - t₁).toNat (by omega)

/-! ## 3. Chain Derivative of `blockCompCLM`, Inverse Perturbation & `Δe_z` from `Eq12` -/

/-- For a real-preserving holomorphic step family `Φ` on `[t₁, t₂]`, `blockCompCLM` of the step
derivatives along `Φ i (ofReal2 p₀)` equals `matAppComplex (DΦ_re t₂ * (DΦ_re t₁)⁻¹)`. -/
lemma blockCompCLM_eq_DΦ_mul_inv {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {p₀ : ℝ × ℝ} (hp₀ : ofReal2 p₀ ∈ U)
    {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂)
    (hreg : ∀ i ∈ Set.Icc t₁ t₂,
      DifferentiableOn ℂ (Φ i) U ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U → (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w =
        (DΦ i ζ 0 0 * w.1 + DΦ i ζ 0 1 * w.2, DΦ i ζ 1 0 * w.1 + DΦ i ζ 1 1 * w.2)))
    (hstep : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U,
      ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
      Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ))
    (hstep_diff : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      DifferentiableOn ℂ (centeredSectionLiftStep F k (orb i))
        { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 })
    (hdet1 : (Matrix.of fun a b => (DΦ t₁ (ofReal2 p₀) a b).re).det ≠ 0) :
    let D_re (i : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b => (DΦ i (ofReal2 p₀) a b).re
    ∀ w : ℂ × ℂ,
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (t₁ + (s : ℤ))))
        (Φ (t₁ + (s : ℤ)) (ofReal2 p₀))) (t₂ - t₁).toNat w =
      matAppComplex (D_re t₂ * (D_re t₁)⁻¹) w := by
  intro D_re
  have hfd_eq : ∀ i ∈ Set.Icc t₁ t₂, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) (ofReal2 p₀) w = matAppComplex (D_re i) w :=
    fun i hi =>
      (fderiv_real_im_zero_of_real_preserving hU hp₀ (hreg i hi).1 (fun q hq => (hreg i hi).2.1 q.1 q.2 hq)
        ((hreg i hi).2.2 _ hp₀)).2
  have hchain : ∀ N : ℕ, t₁ + (N : ℤ) ≤ t₂ →
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (t₁ + (s : ℤ))))
        (Φ (t₁ + (s : ℤ)) (ofReal2 p₀))) N).comp (fderiv ℂ (Φ t₁) (ofReal2 p₀)) =
      fderiv ℂ (Φ (t₁ + (N : ℤ))) (ofReal2 p₀) := by
    intro N; induction N with
    | zero => intro _; simp [blockCompCLM]
    | succ d ih =>
      intro hd
      have hidx : t₁ + ((d + 1 : ℕ) : ℤ) = t₁ + (d : ℤ) + 1 := by push_cast; ring
      rw [hidx]; simp only [blockCompCLM, ContinuousLinearMap.comp_assoc, ih (by omega)]
      have hUi_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb (t₁ + (d : ℤ))))⁻¹ ^ 2 } :=
        isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
          continuous_const
      have hda_g : HasFDerivAt (centeredSectionLiftStep F k (orb (t₁ + (d : ℤ))))
          (fderiv ℂ (centeredSectionLiftStep F k (orb (t₁ + (d : ℤ)))) (Φ (t₁ + (d : ℤ)) (ofReal2 p₀)))
          (Φ (t₁ + (d : ℤ)) (ofReal2 p₀)) :=
        ((hstep_diff (t₁ + (d : ℤ)) (by omega) (by omega)).differentiableAt
          (hUi_open.mem_nhds (hstep (t₁ + (d : ℤ)) (by omega) (by omega) _ hp₀).1)).hasFDerivAt
      have hda_Φ : HasFDerivAt (Φ (t₁ + (d : ℤ))) (fderiv ℂ (Φ (t₁ + (d : ℤ))) (ofReal2 p₀)) (ofReal2 p₀) :=
        ((hreg (t₁ + (d : ℤ)) ⟨by omega, by omega⟩).1.differentiableAt (hU.mem_nhds hp₀)).hasFDerivAt
      have hcomp := hda_g.comp (ofReal2 p₀) hda_Φ
      have hev : (fun ζ => centeredSectionLiftStep F k (orb (t₁ + (d : ℤ))) (Φ (t₁ + (d : ℤ)) ζ)) =ᶠ[𝓝 (ofReal2 p₀)]
          Φ (t₁ + (d : ℤ) + 1) :=
        Filter.eventually_of_mem (hU.mem_nhds hp₀) fun ζ hζ => (hstep (t₁ + (d : ℤ)) (by omega) (by omega) ζ hζ).2.symm
      exact (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
  have hN := hchain (t₂ - t₁).toNat (by omega)
  rw [show t₁ + ((t₂ - t₁).toNat : ℤ) = t₂ by omega] at hN
  have hinv : D_re t₁ * (D_re t₁)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet1)
  intro w
  let v := matAppComplex (D_re t₁)⁻¹ w
  have hv : fderiv ℂ (Φ t₁) (ofReal2 p₀) v = w := by
    rw [hfd_eq t₁ ⟨le_rfl, ht⟩ v, ← matAppComplex_mul, hinv, matAppComplex_one]
  have heval := congrArg (fun L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => L v) hN
  simp only [ContinuousLinearMap.comp_apply, hv] at heval
  rw [heval, hfd_eq t₂ ⟨ht, le_rfl⟩ v, ← matAppComplex_mul]

/-- When every step CLM along `[t₁, t₂]` equals `matAppComplex (returnDeriv (orb i))`, their
`blockCompCLM` composition equals `matAppComplex (transferMat returnDeriv orb t₁ t₂)`. -/
lemma blockCompCLM_eq_transferMat {df : Torus → Matrix (Fin 2) (Fin 2) ℝ} {orb : ℤ → Torus}
    {L : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂)
    (hL : ∀ s : ℕ, t₁ + (s : ℤ) < t₂ → ∀ w : ℂ × ℂ, L s w = matAppComplex (df (orb (t₁ + (s : ℤ)))) w) :
    ∀ w : ℂ × ℂ, blockCompCLM L (t₂ - t₁).toNat w = matAppComplex (transferMat df orb t₁ t₂) w := by
  have hind : ∀ N : ℕ, t₁ + (N : ℤ) ≤ t₂ →
      ∀ w : ℂ × ℂ, blockCompCLM L N w = matAppComplex (transferMat df orb t₁ (t₁ + (N : ℤ))) w := by
    intro N; induction N with
    | zero => intro _ w; simp [blockCompCLM, transferMat_self, matAppComplex_one]
    | succ d ih =>
      intro hd w
      have hidx : t₁ + ((d + 1 : ℕ) : ℤ) = t₁ + (d : ℤ) + 1 := by push_cast; ring
      have hstep_tm : transferMat df orb t₁ (t₁ + ((d + 1 : ℕ) : ℤ)) =
          df (orb (t₁ + (d : ℤ))) * transferMat df orb t₁ (t₁ + (d : ℤ)) := by
        have h1 : t₁ ≤ t₁ + ((d + 1 : ℕ) : ℤ) := by omega
        have h2 : t₁ ≤ t₁ + (d : ℤ) := by omega
        simp only [transferMat, h1, h2, ↓reduceIte, add_sub_cancel_left, Int.toNat_natCast, forwardTransfer]
      rw [blockCompCLM, ContinuousLinearMap.comp_apply, ih (by omega) w, hL d (by omega),
        ← matAppComplex_mul, ← hstep_tm]
  have h := hind (t₂ - t₁).toNat (by omega)
  rwa [show t₁ + ((t₂ - t₁).toNat : ℤ) = t₂ by omega] at h

/-- Perturbation of the inverse of a `2 × 2` matrix close to a `det = 1` matrix `T`. -/
lemma matrix_inv_sub_bound {A T : Matrix (Fin 2) (Fin 2) ℝ} {M δ : ℝ}
    (hM1 : 1 ≤ M) (hδ0 : 0 ≤ δ) (hdetT : T.det = 1) (hTM : eucOpNorm T ≤ M)
    (hdiff : eucOpNorm (A - T) ≤ δ) (hsmall : 8 * M * δ ≤ 1 / 2) :
    A.det ≠ 0 ∧ eucOpNorm (A⁻¹ - T⁻¹) ≤ 64 * M ^ 2 * δ := by
  have hent : ∀ (X : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2), |X a b| ≤ eucOpNorm X := fun X a b => by
    let eb : ℝ × ℝ := if b = 0 then (1, 0) else (0, 1)
    have heb : norm2 eb = 1 := by fin_cases b <;> simp [eb, norm2, normSq2]
    have hle := norm2_matApp_le_eucOpNorm X eb; rw [heb, mul_one] at hle
    have hfst : ∀ u : ℝ × ℝ, |u.1| ≤ norm2 u := fun u => Real.abs_le_sqrt (by unfold normSq2; linarith [sq_nonneg u.2])
    have hsnd : ∀ u : ℝ × ℝ, |u.2| ≤ norm2 u := fun u => Real.abs_le_sqrt (by unfold normSq2; linarith [sq_nonneg u.1])
    fin_cases a <;> fin_cases b <;>
      first | exact (hfst _).trans (by simpa [eb, matApp] using hle)
            | exact (hsnd _).trans (by simpa [eb, matApp] using hle)
  have hAM : eucOpNorm A ≤ 2 * M := by
    have htri := eucOpNorm_add_le (A - T) T; rw [sub_add_cancel] at htri
    nlinarith only [htri, hdiff, hTM, hsmall, hM1]
  have hdet_diff : |A.det - 1| ≤ 8 * M * δ := by
    rw [← hdetT, Matrix.det_fin_two, Matrix.det_fin_two]
    have hrew : (A 0 0 * A 1 1 - A 0 1 * A 1 0) - (T 0 0 * T 1 1 - T 0 1 * T 1 0) =
        (A - T) 0 0 * A 1 1 + T 0 0 * (A - T) 1 1 - (A - T) 0 1 * A 1 0 - T 0 1 * (A - T) 1 0 := by
      simp [Matrix.sub_apply]; ring
    rw [hrew]
    have h1 := (hent (A - T) 0 0).trans hdiff; have h2 := (hent (A - T) 1 1).trans hdiff
    have h3 := (hent (A - T) 0 1).trans hdiff; have h4 := (hent (A - T) 1 0).trans hdiff
    have h5 := (hent A 1 1).trans hAM; have h6 := (hent A 1 0).trans hAM
    have h7 := (hent T 0 0).trans hTM; have h8 := (hent T 0 1).trans hTM
    have habs : |(A - T) 0 0 * A 1 1 + T 0 0 * (A - T) 1 1 - (A - T) 0 1 * A 1 0 - T 0 1 * (A - T) 1 0| ≤
        |(A - T) 0 0| * |A 1 1| + |T 0 0| * |(A - T) 1 1| + |(A - T) 0 1| * |A 1 0| + |T 0 1| * |(A - T) 1 0| := by
      have ha := abs_sub ((A - T) 0 0 * A 1 1 + T 0 0 * (A - T) 1 1 - (A - T) 0 1 * A 1 0) (T 0 1 * (A - T) 1 0)
      have hb := abs_sub ((A - T) 0 0 * A 1 1 + T 0 0 * (A - T) 1 1) ((A - T) 0 1 * A 1 0)
      have hc := abs_add_le ((A - T) 0 0 * A 1 1) (T 0 0 * (A - T) 1 1)
      simp only [abs_mul] at ha hb hc; linarith
    have hp1 : |(A - T) 0 0| * |A 1 1| ≤ δ * (2 * M) := mul_le_mul h1 h5 (abs_nonneg _) hδ0
    have hp2 : |T 0 0| * |(A - T) 1 1| ≤ M * δ := mul_le_mul h7 h2 (abs_nonneg _) (by linarith only [hM1])
    have hp3 : |(A - T) 0 1| * |A 1 0| ≤ δ * (2 * M) := mul_le_mul h3 h6 (abs_nonneg _) hδ0
    have hp4 : |T 0 1| * |(A - T) 1 0| ≤ M * δ := mul_le_mul h8 h4 (abs_nonneg _) (by linarith only [hM1])
    have hMδ : 0 ≤ M * δ := mul_nonneg (by linarith only [hM1]) hδ0
    linarith only [habs, hp1, hp2, hp3, hp4, hMδ]
  have hdet_ge : (1 / 2 : ℝ) ≤ A.det := by linarith only [(abs_le.mp hdet_diff).1, hsmall]
  have hdet_ne : A.det ≠ 0 := by linarith only [hdet_ge]
  refine ⟨hdet_ne, ?_⟩
  have hinvA : A⁻¹ = (A.det)⁻¹ • Matrix.adjugate A := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hinvT : T⁻¹ = Matrix.adjugate T := by rw [Matrix.inv_def, hdetT, Ring.inverse_one, one_smul]
  have hadj_diff : eucOpNorm (Matrix.adjugate A - Matrix.adjugate T) ≤ 4 * δ := by
    refine (eucOpNorm_le_sum_abs_entries _).trans ?_
    have h00 : |(Matrix.adjugate A - Matrix.adjugate T) 0 0| ≤ δ := by
      simpa [Matrix.adjugate_fin_two, Matrix.sub_apply] using (hent (A - T) 1 1).trans hdiff
    have h01 : |(Matrix.adjugate A - Matrix.adjugate T) 0 1| ≤ δ := by
      rw [show (Matrix.adjugate A - Matrix.adjugate T) 0 1 = -((A - T) 0 1) by
        simp [Matrix.adjugate_fin_two, Matrix.sub_apply]; ring, abs_neg]
      exact (hent (A - T) 0 1).trans hdiff
    have h10 : |(Matrix.adjugate A - Matrix.adjugate T) 1 0| ≤ δ := by
      rw [show (Matrix.adjugate A - Matrix.adjugate T) 1 0 = -((A - T) 1 0) by
        simp [Matrix.adjugate_fin_two, Matrix.sub_apply]; ring, abs_neg]
      exact (hent (A - T) 1 0).trans hdiff
    have h11 : |(Matrix.adjugate A - Matrix.adjugate T) 1 1| ≤ δ := by
      simpa [Matrix.adjugate_fin_two, Matrix.sub_apply] using (hent (A - T) 0 0).trans hdiff
    linarith only [h00, h01, h10, h11]
  have hadjT_op : eucOpNorm (Matrix.adjugate T) ≤ 2 * M := by
    rw [← hinvT]
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    exact (eucOpNorm_det_one_inv_le T hdetT).trans (mul_le_mul hsq2 hTM (eucOpNorm_nonneg _) (by norm_num))
  have hdecomp : A⁻¹ - T⁻¹ = (A.det)⁻¹ • (Matrix.adjugate A - Matrix.adjugate T) +
      ((A.det)⁻¹ - 1) • Matrix.adjugate T := by
    rw [hinvA, hinvT, smul_sub, sub_smul, one_smul]; abel
  have hsmul : ∀ (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ), eucOpNorm (c • X) ≤ |c| * eucOpNorm X := fun c X =>
    eucOpNorm_le_of_norm2_le (c • X) (mul_nonneg (abs_nonneg c) (eucOpNorm_nonneg X)) fun v => by
      have heq : matApp (c • X) v = c • matApp X v := by ext <;> simp [matApp] <;> ring
      rw [heq, norm2_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm X v) (abs_nonneg c)
  have hinv_le2 : |(A.det)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith only [hdet_ge]))]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith only [hdet_ge])
  have hinv_sub : |(A.det)⁻¹ - 1| ≤ 16 * M * δ := by
    rw [show (A.det)⁻¹ - 1 = (1 - A.det) / A.det by field_simp [hdet_ne], abs_div, abs_sub_comm,
      abs_of_pos (by linarith only [hdet_ge] : 0 < A.det)]
    have h1 : |A.det - 1| / A.det ≤ |A.det - 1| / (1 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hdet_ge
    linarith only [h1, hdet_diff]
  rw [hdecomp]
  have htri := eucOpNorm_add_le ((A.det)⁻¹ • (Matrix.adjugate A - Matrix.adjugate T))
    (((A.det)⁻¹ - 1) • Matrix.adjugate T)
  have ht1 : eucOpNorm ((A.det)⁻¹ • (Matrix.adjugate A - Matrix.adjugate T)) ≤ 8 * δ :=
    (hsmul _ _).trans ((mul_le_mul hinv_le2 hadj_diff (eucOpNorm_nonneg _) (by norm_num)).trans_eq (by ring))
  have ht2 : eucOpNorm (((A.det)⁻¹ - 1) • Matrix.adjugate T) ≤ 32 * M ^ 2 * δ :=
    (hsmul _ _).trans ((mul_le_mul hinv_sub hadjT_op (eucOpNorm_nonneg _) (by positivity)).trans_eq (by ring))
  have hM2 : 1 ≤ M ^ 2 := by nlinarith only [hM1]
  have h8 : 8 * δ ≤ 32 * M ^ 2 * δ := by nlinarith only [hM2, hδ0]
  linarith only [htri, ht1, ht2, h8]

private lemma norm2_sub_le_sqrt_two_mul_abs_det2_unit {u v : ℝ × ℝ}
    (hu : norm2 u = 1) (hv : norm2 v = 1) (hdot : 0 ≤ dot2 u v) :
    norm2 (u - v) ≤ Real.sqrt 2 * |det2 u v| := by
  have hu2 : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
  have hv2 : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hv; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
  let c : ℝ := u.1 * v.1 + u.2 * v.2
  have hpyth : c ^ 2 + (det2 u v) ^ 2 = 1 := by dsimp [c, det2]; nlinarith only [hu2, hv2]
  have hsq : normSq2 (u - v) ≤ 2 * (det2 u v) ^ 2 := by
    have hd : normSq2 (u - v) = 2 * (1 - c) := by unfold normSq2; dsimp [c]; linarith only [hu2, hv2]
    have hc0 : 0 ≤ c := hdot
    rw [hd]; nlinarith only [hpyth, hc0]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs] at h1

/-- **Determinant-cancellation `Δe_z` bound from `Eq12` (`R21` L148):**
For a consistent orbit's unit vector `e_a` at `a` transported to `e_0` at `0` by `T_true`, and an
arc transfer `T_az` satisfying `Eq12` against anchor valley direction `e_anc`, bounds
`norm2 (e_0 - e_anc)` directly in terms of `|exp(-2x) * U_az|`, `exp(h_a - x)`, and `‖T_az - T_true‖`. -/
lemma valley_dir_diff_from_eq12 {e_a e_0 e_anc B_z D_0 Y : ℝ × ℝ}
    {T_az T_true : Matrix (Fin 2) (Fin 2) ℝ} {x h_a U_az M_D0 δ_T : ℝ}
    (hea : norm2 e_a = 1) (he0 : norm2 e_0 = 1) (heanc : norm2 e_anc = 1)
    (hdot : 0 ≤ dot2 e_0 e_anc) (hdetT : T_az.det = 1)
    (hTtrue : matApp T_true e_a = Real.exp (-h_a) • e_0)
    (hTY : matApp T_az Y = Real.exp (-x) • B_z)
    (hD0Y : det2 D_0 Y = 1) (hD0_bd : norm2 D_0 ≤ M_D0)
    (hEq12 : Real.exp (-x) • matApp T_az D_0 =
      ((det2 e_anc B_z)⁻¹ • e_anc) + ((Real.exp (-2 * x) * U_az) • B_z))
    (hT_err : eucOpNorm (T_az - T_true) ≤ δ_T) :
    norm2 (e_0 - e_anc) ≤
      Real.sqrt 2 * (|Real.exp (-2 * x) * U_az| * (norm2 B_z) ^ 2 +
        M_D0 * Real.exp (h_a - x) * norm2 B_z +
        (1 + |Real.exp (-2 * x) * U_az| * (norm2 B_z) ^ 2) * Real.exp h_a * δ_T) := by
  have habs_det : ∀ u v : ℝ × ℝ, |det2 u v| ≤ norm2 u * norm2 v := fun u v => by
    have hsq : (det2 u v) ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
      rw [mul_pow, norm2, norm2, Real.sq_sqrt (normSq2_nonneg u), Real.sq_sqrt (normSq2_nonneg v)]
      unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
    exact le_of_sq_le_sq (by rwa [sq_abs]) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let α : ℝ := det2 e_a Y
  let β : ℝ := det2 D_0 e_a
  have hea_dec : e_a = α • D_0 + β • Y := by
    have h1 : D_0.1 * Y.2 - D_0.2 * Y.1 = 1 := hD0Y
    ext
    · calc e_a.1 = e_a.1 * (D_0.1 * Y.2 - D_0.2 * Y.1) := by rw [h1, mul_one]
        _ = (α • D_0 + β • Y).1 := by simp only [α, β, det2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · calc e_a.2 = e_a.2 * (D_0.1 * Y.2 - D_0.2 * Y.1) := by rw [h1, mul_one]
        _ = (α • D_0 + β • Y).2 := by simp only [α, β, det2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  let err_v : ℝ × ℝ := matApp (T_az - T_true) e_a
  have herr_v : norm2 err_v ≤ δ_T :=
    (norm2_matApp_le_eucOpNorm _ _).trans (by rw [hea, mul_one]; exact hT_err)
  have hTaz_ea : matApp T_az e_a = Real.exp (-h_a) • e_0 + err_v := by
    have : matApp T_az e_a = matApp T_true e_a + matApp (T_az - T_true) e_a := by
      ext <;> simp [matApp, Matrix.sub_apply] <;> ring
    rw [this, hTtrue]
  have hTaz_dec : matApp T_az e_a = α • matApp T_az D_0 + β • (Real.exp (-x) • B_z) := by
    conv_lhs => rw [hea_dec]
    rw [← hTY]; ext <;> simp [matApp] <;> ring
  have hα_eq : α = Real.exp (-h_a - x) * det2 e_0 B_z + Real.exp (-x) * det2 err_v B_z := by
    have hdet_pres : det2 (matApp T_az e_a) (matApp T_az Y) = T_az.det * det2 e_a Y := by
      unfold det2 matApp; rw [Matrix.det_fin_two]; ring
    rw [hdetT, one_mul] at hdet_pres
    change det2 (matApp T_az e_a) (matApp T_az Y) = α at hdet_pres
    rw [← hdet_pres, hTaz_ea, hTY, show -h_a - x = -h_a + -x by ring, Real.exp_add]
    unfold det2; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hdet_main : Real.exp (-h_a - x) * det2 e_0 e_anc + Real.exp (-x) * det2 err_v e_anc =
      (α * (Real.exp (-2 * x) * U_az) + β * Real.exp (-2 * x)) * det2 B_z e_anc := by
    have hlhs : Real.exp (-x) • matApp T_az e_a = Real.exp (-h_a - x) • e_0 + Real.exp (-x) • err_v := by
      rw [hTaz_ea, smul_add, smul_smul, ← Real.exp_add, show -x + -h_a = -h_a - x by ring]
    have hrhs : Real.exp (-x) • matApp T_az e_a =
        (α * (det2 e_anc B_z)⁻¹) • e_anc + (α * (Real.exp (-2 * x) * U_az) + β * Real.exp (-2 * x)) • B_z := by
      rw [hTaz_dec, smul_add, smul_comm (Real.exp (-x)) α, hEq12, smul_add, smul_smul, smul_smul,
        smul_comm (Real.exp (-x)) β, smul_smul, smul_smul, mul_assoc β, ← Real.exp_add, show -x + -x = -2 * x by ring,
        add_assoc, ← add_smul]
    have heq := congrArg (fun u => det2 u e_anc) (hlhs.symm.trans hrhs)
    have hL : det2 (Real.exp (-h_a - x) • e_0 + Real.exp (-x) • err_v) e_anc =
        Real.exp (-h_a - x) * det2 e_0 e_anc + Real.exp (-x) * det2 err_v e_anc := by
      unfold det2; simp; ring
    have hR : det2 ((α * (det2 e_anc B_z)⁻¹) • e_anc +
        (α * (Real.exp (-2 * x) * U_az) + β * Real.exp (-2 * x)) • B_z) e_anc =
        (α * (Real.exp (-2 * x) * U_az) + β * Real.exp (-2 * x)) * det2 B_z e_anc := by
      unfold det2; simp; ring
    rwa [hL, hR] at heq
  have hdet_iso : det2 e_0 e_anc =
      (Real.exp (-2 * x) * U_az) * det2 e_0 B_z * det2 B_z e_anc +
      β * Real.exp (h_a - x) * det2 B_z e_anc +
      Real.exp h_a * ((Real.exp (-2 * x) * U_az) * det2 err_v B_z * det2 B_z e_anc - det2 err_v e_anc) := by
    have hmul := congrArg (fun z => Real.exp (h_a + x) * z) hdet_main
    have h1 : Real.exp (h_a + x) * Real.exp (-h_a - x) = 1 := by
      rw [← Real.exp_add, show h_a + x + (-h_a - x) = 0 by ring, Real.exp_zero]
    have h2 : Real.exp (h_a + x) * Real.exp (-x) = Real.exp h_a := by
      rw [← Real.exp_add, show h_a + x + -x = h_a by ring]
    have h3 : Real.exp (h_a + x) * Real.exp (-2 * x) = Real.exp (h_a - x) := by
      rw [← Real.exp_add, show h_a + x + -2 * x = h_a - x by ring]
    have hα_mul : Real.exp (h_a + x) * α = det2 e_0 B_z + Real.exp h_a * det2 err_v B_z := by
      rw [hα_eq, mul_add, ← mul_assoc, h1, one_mul, ← mul_assoc, h2]
    have hlhs : Real.exp (h_a + x) * (Real.exp (-h_a - x) * det2 e_0 e_anc + Real.exp (-x) * det2 err_v e_anc) =
        det2 e_0 e_anc + Real.exp h_a * det2 err_v e_anc := by
      rw [mul_add, ← mul_assoc, h1, one_mul, ← mul_assoc, h2]
    have hrhs : Real.exp (h_a + x) * ((α * (Real.exp (-2 * x) * U_az) + β * Real.exp (-2 * x)) * det2 B_z e_anc) =
        ((det2 e_0 B_z + Real.exp h_a * det2 err_v B_z) * (Real.exp (-2 * x) * U_az) + β * Real.exp (h_a - x)) *
          det2 B_z e_anc := by
      calc Real.exp (h_a + x) * ((α * (Real.exp (-2 * x) * U_az) + β * Real.exp (-2 * x)) * det2 B_z e_anc)
          = ((Real.exp (h_a + x) * α) * (Real.exp (-2 * x) * U_az) + β * (Real.exp (h_a + x) * Real.exp (-2 * x))) *
              det2 B_z e_anc := by ring
        _ = _ := by rw [hα_mul, h3]
    rw [hlhs, hrhs] at hmul; linarith only [hmul]
  have hβ_bd : |β| ≤ M_D0 := (habs_det D_0 e_a).trans (by rw [hea, mul_one]; exact hD0_bd)
  have hd0B : |det2 e_0 B_z| ≤ norm2 B_z := by simpa [he0] using habs_det e_0 B_z
  have hdBa : |det2 B_z e_anc| ≤ norm2 B_z := by simpa [heanc] using habs_det B_z e_anc
  have hdeB : |det2 err_v B_z| ≤ δ_T * norm2 B_z :=
    (habs_det err_v B_z).trans (mul_le_mul_of_nonneg_right herr_v (Real.sqrt_nonneg _))
  have hdea : |det2 err_v e_anc| ≤ δ_T := by
    simpa [heanc] using (habs_det err_v e_anc).trans (by rw [heanc, mul_one]; exact herr_v)
  have hdet_abs : |det2 e_0 e_anc| ≤
      |Real.exp (-2 * x) * U_az| * (norm2 B_z) ^ 2 + M_D0 * Real.exp (h_a - x) * norm2 B_z +
        (1 + |Real.exp (-2 * x) * U_az| * (norm2 B_z) ^ 2) * Real.exp h_a * δ_T := by
    rw [hdet_iso]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    have ht1 : |(Real.exp (-2 * x) * U_az) * det2 e_0 B_z * det2 B_z e_anc| ≤
        |Real.exp (-2 * x) * U_az| * (norm2 B_z) ^ 2 := by
      rw [abs_mul, abs_mul, sq]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hd0B (abs_nonneg _)) hdBa (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by ring)
    have ht2 : |β * Real.exp (h_a - x) * det2 B_z e_anc| ≤ M_D0 * Real.exp (h_a - x) * norm2 B_z := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hβ_bd (Real.exp_pos _).le) hdBa (abs_nonneg _)
        (mul_nonneg (le_trans (abs_nonneg β) hβ_bd) (Real.exp_pos _).le)
    have ht3 : |Real.exp h_a * ((Real.exp (-2 * x) * U_az) * det2 err_v B_z * det2 B_z e_anc - det2 err_v e_anc)| ≤
        (1 + |Real.exp (-2 * x) * U_az| * (norm2 B_z) ^ 2) * Real.exp h_a * δ_T := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hin : |(Real.exp (-2 * x) * U_az) * det2 err_v B_z * det2 B_z e_anc - det2 err_v e_anc| ≤
          (1 + |Real.exp (-2 * x) * U_az| * (norm2 B_z) ^ 2) * δ_T := by
        have hs := abs_sub ((Real.exp (-2 * x) * U_az) * det2 err_v B_z * det2 B_z e_anc) (det2 err_v e_anc)
        have hmul : |(Real.exp (-2 * x) * U_az) * det2 err_v B_z * det2 B_z e_anc| ≤
            |Real.exp (-2 * x) * U_az| * (norm2 B_z) ^ 2 * δ_T := by
          rw [abs_mul, abs_mul, sq]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hdeB (abs_nonneg _)) hdBa (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) (mul_nonneg (le_trans (Real.sqrt_nonneg _) herr_v) (Real.sqrt_nonneg _)))).trans_eq
            (by ring)
        linarith only [hs, hmul, hdea]
      exact (mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le).trans_eq (by ring)
    linarith only [ht1, ht2, ht3]
  exact (norm2_sub_le_sqrt_two_mul_abs_det2_unit he0 heanc hdot).trans
    (mul_le_mul_of_nonneg_left hdet_abs (Real.sqrt_nonneg _))

end

end SmallParameterStandardMap.R22.Step6
