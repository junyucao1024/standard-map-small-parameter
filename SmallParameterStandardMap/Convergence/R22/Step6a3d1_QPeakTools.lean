module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b2_MixedOrbitMatch
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section

/-!
# R22 Step 6a3d1. Peak coordinate disks

The step equations in an entry match give a uniformly bounded complex displacement
even at the final date of the interval. This allows Schwarz estimates for both
the transfer and its spatial variations. We also compare a second family of
centered displacements based at the valley with the family based at the peak.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}

/-- Shrink the disk to a polydisk so the Schwarz estimates use the product norm. -/
def qBall (D a : ℝ) : Set (ℂ × ℂ) := ball 0 (Real.exp (-a * D))

lemma qBall_zero (D a : ℝ) : (0 : ℂ × ℂ) ∈ qBall D a := mem_ball_self (exp_pos _)

lemma qBall_mono {D a b : ℝ} (hD : 0 ≤ D) (hab : a ≤ b) : qBall D b ⊆ qBall D a :=
  ball_subset_ball (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hD))

lemma qBall_exp {D a b : ℝ} (hD : 0 < D) (hab : a < b) {p : ℂ × ℂ}
    (hp : ‖p‖ ≤ Real.exp (-b * D)) : p ∈ qBall D a :=
  mem_ball_zero_iff.mpr (hp.trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hab) hD)))

lemma qBall_norm2C (p : ℂ × ℂ) : norm2C p ≤ 2 * ‖p‖ :=
  (norm2C_le_sqrt2_norm p).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [Real.sq_sqrt zero_le_two] : Real.sqrt 2 ≤ 2) (norm_nonneg _))

lemma qBall_gap {D a : ℝ} (hD : 4 ≤ D) :
    2 * Real.exp (-(a+1) * D) ≤ Real.exp (-a * D) := by
  refine (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp D by linarith [Real.add_one_le_exp D])
    (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

section Schwarz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ × ℂ → E} {a b D : ℝ}

/-- Schwarz applied after subtracting the value at the disk center. -/
lemma qBall_variation (hD : 4 ≤ D) (hf : DifferentiableOn ℂ f (qBall D a))
    (hb : ∀ p ∈ qBall D a, ‖f p‖ ≤ Real.exp (b * D)) {p : ℂ × ℂ} (hp : p ∈ qBall D a) :
    ‖f p - f 0‖ ≤ Real.exp ((a + b + 1) * D) * ‖p‖ := by
  have hmaps : MapsTo f (qBall D a) (closedBall (f 0) (2 * Real.exp (b * D))) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb z hz, hb 0 (qBall_zero D a)])
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hmaps hp
  rw [dist_eq_norm, dist_zero_right] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_le_iff₀ (exp_pos _), ← Real.exp_add, show (a+b+1)*D + -a*D = D+b*D by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp D]) (exp_pos _).le

/-- Derivative bound with one extra exponential factor for shrinking the domain. -/
lemma qBall_deriv (hD : 4 ≤ D) (hf : DifferentiableOn ℂ f (qBall D a))
    (hb : ∀ p ∈ qBall D a, ‖f p‖ ≤ Real.exp (b * D)) {p : ℂ × ℂ}
    (hp : p ∈ qBall D (a + 1)) : ‖fderiv ℂ f p‖ ≤ Real.exp ((a + b + 2) * D) := by
  have hsub : ball p (Real.exp (-(a+1) * D)) ⊆ qBall D a := by
    intro z hz
    rw [qBall, mem_ball] at hp ⊢
    exact (dist_triangle z p 0).trans_lt ((add_lt_add (mem_ball.mp hz) hp).trans_le
      (by rw [← two_mul]; exact qBall_gap hD))
  have hmaps : MapsTo f (ball p (Real.exp (-(a+1)*D))) (closedBall (f p) (2 * Real.exp (b*D))) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb z (hsub hz), hb p (hsub (mem_ball_self (exp_pos _)))])
  refine (Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono hsub) hmaps (exp_pos _)).trans ?_
  rw [div_le_iff₀ (exp_pos _), ← Real.exp_add, show (a+b+2)*D + -(a+1)*D = D+b*D by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp D]) (exp_pos _).le

end Schwarz

section Orbit

variable {orb : ℤ → Torus} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
  {D : ℝ} {t₁ t₂ J : ℤ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ}

private lemma qStep_data (hc : IsConsistentSectionOrbit F k orb H e) (i : ℤ) :
    let B := (F.sec k).stepBound (orb i)
    let U := {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < B⁻¹ ^ 2}
    let g := centeredSectionLiftStep F k (orb i)
    (∀ p ∈ U, DifferentiableAt ℂ g p ∧ ‖g p‖ ≤ 1) ∧
    (∀ w, fderiv ℂ g 0 w = matAppComplex ((F.sec k).returnDeriv (orb i)) w) := by
  intro B U g
  obtain ⟨hB,_,_,f,_,hd,_,he,h0,_,_,_,hb,hfd,_⟩ := (hc.2 i).2.2.2.2.2.2
  refine ⟨?_,fderiv_centeredSectionLiftStep_zero F ⟨hB,f,hd,he,hfd⟩⟩
  have hBp : 0 < B := by change 2 ≤ B at hB; linarith
  have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  intro p hp
  refine ⟨(show DifferentiableOn ℂ g U from hd.congr (fun z hz => (he z hz).symm)).differentiableAt (hu.mem_nhds hp),?_⟩
  have hp' : norm2C p < B⁻¹ := (Real.sqrt_lt (by positivity) (by positivity)).mpr hp
  have hseg : segment ℝ 0 p ⊆ U := by
    rw [segment_eq_image']
    rintro _ ⟨a,ha,rfl⟩
    simp only [sub_zero, zero_add]
    have hl : norm2C (a • p) ≤ norm2C p := by
      rw [← Complex.coe_smul, norm2C_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (norm2C_nonneg _) ha.2
    have hs := pow_lt_pow_left₀ (hl.trans_lt hp') (norm2C_nonneg _) (by decide : 2 ≠ 0)
    rwa [norm2C_sq] at hs
  have hm := (convex_segment (0 : ℂ × ℂ) p).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd.differentiableAt (hu.mem_nhds (hseg hz))) (fun z hz => (hb z (hseg hz)).1)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  change f 0 = 0 at h0
  rw [h0, sub_zero, sub_zero] at hm
  have heq : f p = g p := he p hp
  rw [← heq]
  exact hm.trans ((mul_le_mul_of_nonneg_left ((Step2.norm_le_norm2C p).trans hp'.le)
    hBp.le).trans_eq (mul_inv_cancel₀ hBp.ne'))

/-- Centered complex peak motion on the full date interval from an entry match. -/
structure QPeakDisk (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (D : ℝ) (t₁ t₂ J : ℤ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) : Prop where
  large : 4 ≤ D
  peak : J ∈ Finset.Icc t₁ t₂
  id : ∀ p ∈ qBall D 10, Φ J p = p
  zero : ∀ i ∈ Finset.Icc t₁ t₂, Φ i 0 = 0
  diff : ∀ i ∈ Finset.Icc t₁ t₂, DifferentiableOn ℂ (Φ i) (qBall D 10)
  real : ∀ i ∈ Finset.Icc t₁ t₂, ∀ p : ℝ × ℝ, ofReal2 p ∈ qBall D 10 → realPair (Φ i (ofReal2 p))
  step : ∀ i, t₁ ≤ i → i < t₂ → ∀ p ∈ qBall D 10,
    ‖(Φ i p).1‖ ^ 2 + ‖(Φ i p).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
    Φ (i+1) p = centeredSectionLiftStep F k (orb i) (Φ i p)
  step_det : ∀ i, ∀ p : ℂ × ℂ, ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 →
    cJacDet (centeredSectionLiftStep F k (orb i)) p = 1

namespace QPeakDisk

variable (h : QPeakDisk F k orb D t₁ t₂ J Φ)
include h

lemma bound (hc : IsConsistentSectionOrbit F k orb H e) {i : ℤ} (hi : i ∈ Finset.Icc t₁ t₂)
    (p : ℂ × ℂ) (hp : p ∈ qBall D 10) : ‖Φ i p‖ ≤ 1 := by
  have ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
  by_cases ht : i < t₂
  · have hb : 2 ≤ (F.sec k).stepBound (orb i) := (hc.2 i).2.2.2.2.2.2.1
    have hm := (h.step i hl ht p hp).1
    refine (Step2.norm_le_norm2C _).trans ?_
    exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, hm.le.trans
      (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith)) 2)⟩)
  by_cases hb : t₁ < i
  · have hs := h.step (i-1) (by omega) (by omega) p hp
    rw [sub_add_cancel] at hs
    rw [hs.2]
    exact ((qStep_data hc (i-1)).1 _ hs.1).2
  have : i = J := by have := Finset.mem_Icc.mp h.peak; omega
  rw [this, h.id p hp]
  exact (mem_ball_zero_iff.mp hp).le.trans (Real.exp_le_one_iff.mpr (by linarith [h.large]))

lemma deriv_bound (hc : IsConsistentSectionOrbit F k orb H e) {i : ℤ} (hi : i ∈ Finset.Icc t₁ t₂)
    {p : ℂ × ℂ} (hp : p ∈ qBall D 11) : ‖fderiv ℂ (Φ i) p‖ ≤ Real.exp (12 * D) := by
  have hb : ∀ z ∈ qBall D 10, ‖Φ i z‖ ≤ Real.exp (0 * D) := by simpa using h.bound hc hi
  simpa only [show (10 : ℝ) + 0 + 2 = 12 by norm_num] using
    qBall_deriv h.large (h.diff _ hi) hb (p := p) (by norm_num; exact hp)

lemma fd_step (hc : IsConsistentSectionOrbit F k orb H e) {i : ℤ} (hi : t₁ ≤ i) (hj : i < t₂)
    {p : ℂ × ℂ} (hp : p ∈ qBall D 10) :
    fderiv ℂ (Φ (i+1)) p =
      (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (Φ i p)).comp (fderiv ℂ (Φ i) p) := by
  have heq : Φ (i+1) =ᶠ[𝓝 p] centeredSectionLiftStep F k (orb i) ∘ Φ i :=
    eventually_of_mem (isOpen_ball.mem_nhds hp) fun z hz => (h.step i hi hj z hz).2
  rw [heq.fderiv_eq]
  exact fderiv_comp _ ((qStep_data hc i).1 _ (h.step i hi hj p hp).1).1
    ((h.diff i (Finset.mem_Icc.mpr ⟨hi,hj.le⟩)).differentiableAt (isOpen_ball.mem_nhds hp))

lemma fd_peak {p : ℂ × ℂ} (hp : p ∈ qBall D 10) :
    fderiv ℂ (Φ J) p = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  have he : Φ J =ᶠ[𝓝 p] _root_.id := eventually_of_mem (isOpen_ball.mem_nhds hp) h.id
  rw [he.fderiv_eq, fderiv_id]

lemma det (hc : IsConsistentSectionOrbit F k orb H e) {i : ℤ} (hi : i ∈ Finset.Icc t₁ t₂)
    {p : ℂ × ℂ} (hp : p ∈ qBall D 10) :
    Step3.det2C (fderiv ℂ (Φ i) p (1,0)) (fderiv ℂ (Φ i) p (0,1)) = 1 := by
  let δ (j : ℤ) := Step3.det2C (fderiv ℂ (Φ j) p (1,0)) (fderiv ℂ (Φ j) p (0,1))
  have hs : ∀ j, t₁ ≤ j → j < t₂ → δ (j+1) = δ j := by
    intro j hj hk
    dsimp only [δ]
    rw [h.fd_step hc hj hk hp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      det2C_fderiv_of_cJacDet_one (h.step_det j _ (h.step j hj hk p hp).1)]
  change δ i = 1
  have hj := Finset.mem_Icc.mp h.peak
  rw [Finset.mem_Icc] at hi
  induction i using Int.inductionOn' (b := J) with
  | zero => simp [δ, Step3.det2C, h.fd_peak hp]
  | succ i _ ih => rw [hs i (by omega) (by omega)]; exact ih (by omega)
  | pred i _ ih => rw [← hs (i-1) (by omega) (by omega), sub_add_cancel]; exact ih (by omega)


lemma fd_zero (hc : IsConsistentSectionOrbit F k orb H e) {i : ℤ} (hi : i ∈ Finset.Icc t₁ t₂)
    (w : ℂ × ℂ) : fderiv ℂ (Φ i) 0 w = matAppComplex (transferMat (F.sec k).returnDeriv orb J i) w := by
  have hj := Finset.mem_Icc.mp h.peak
  have hd : ∀ j, ((F.sec k).returnDeriv (orb j)).det = 1 := fun j => (hc.2 j).2.2.2.1
  have hs : ∀ j, t₁ ≤ j → j < t₂ →
      fderiv ℂ (Φ (j+1)) 0 w = matAppComplex ((F.sec k).returnDeriv (orb j)) (fderiv ℂ (Φ j) 0 w) := by
    intro j h₁ h₂
    rw [h.fd_step hc h₁ h₂ (qBall_zero _ _), ContinuousLinearMap.comp_apply,
      h.zero j (Finset.mem_Icc.mpr ⟨h₁,h₂.le⟩), (qStep_data hc j).2]
  rw [Finset.mem_Icc] at hi
  induction i using Int.inductionOn' (b := J) with
  | zero => rw [h.fd_peak (qBall_zero _ _), transferMat_self, matAppComplex_one]; rfl
  | succ i _ ih =>
    rw [hs i (by omega) (by omega), ih (by omega), ← transferMat_comp hd J i (i+1),
      transferMat_step_fwd, matAppComplex_mul]
  | pred i _ ih =>
    have hm := hs (i-1) (by omega) (by omega)
    rw [sub_add_cancel, ih (by omega)] at hm
    rw [← transferMat_comp hd J i (i-1), matAppComplex_mul, hm,
      ← matAppComplex_mul, ← transferMat_step_fwd (F.sec k).returnDeriv orb (i-1), sub_add_cancel,
      transferMat_comp hd, transferMat_self, matAppComplex_one]

/-- Compatibility as germs, including a valley-to-exterior disk in the reverse reading. -/
lemma comp_zero (hc : IsConsistentSectionOrbit F k orb H e) {o : ℤ}
    (hz : 0 ∈ Finset.Icc t₁ t₂) (ho : o ∈ Finset.Icc t₁ t₂)
    (G : ℤ → ℂ × ℂ → ℂ × ℂ)
    (hG0 : ∀ i ∈ Set.Icc (min 0 o) (max 0 o), G i 0 = 0)
    (hid : G 0 =ᶠ[𝓝 0] _root_.id)
    (hstep : ∀ i, min 0 o ≤ i → i < max 0 o →
      G (i+1) =ᶠ[𝓝 0] centeredSectionLiftStep F k (orb i) ∘ G i)
    (hGd : ∀ i ∈ Set.Icc (min 0 o) (max 0 o), DifferentiableAt ℂ (G i) 0) :
    Φ o =ᶠ[𝓝 0] G o ∘ Φ 0 := by
  have ht : ∀ i ∈ Finset.Icc t₁ t₂, Tendsto (Φ i) (𝓝 0) (𝓝 0) := by
    intro i hi
    simpa only [h.zero i hi] using
      ((h.diff i hi).differentiableAt (isOpen_ball.mem_nhds (qBall_zero _ _))).continuousAt.tendsto
  have hs : ∀ i, min 0 o ≤ i → i < max 0 o →
      (Φ (i+1) =ᶠ[𝓝 0] G (i+1) ∘ Φ 0 ↔ Φ i =ᶠ[𝓝 0] G i ∘ Φ 0) := by
    intro i hi hj
    have h₁ := Finset.mem_Icc.mp hz
    have h₂ := Finset.mem_Icc.mp ho
    have hm : i ∈ Set.Icc (min 0 o) (max 0 o) := ⟨hi,hj.le⟩
    have hΦ : Φ (i+1) =ᶠ[𝓝 0] centeredSectionLiftStep F k (orb i) ∘ Φ i :=
      eventually_of_mem (ball_mem_nhds _ (exp_pos _)) fun p hp =>
        (h.step i (by omega) (by omega) p hp).2
    have hG := (hstep i hi hj).comp_tendsto (ht _ hz)
    constructor
    · intro he
      obtain ⟨hB,_,_,g,gI,_,_,hg,_,_,hinj,_⟩ := (hc.2 i).2.2.2.2.2.2
      obtain ⟨r,hr,hin⟩ := centeredSectionLiftStep_local_inj (F := F) (k := k) (z := orb i)
        hB ⟨g,gI,hg,fun ζ hζ => (hinj ζ hζ).2.1⟩
      have hu : {p : ℂ × ℂ | ‖p.1‖^2 + ‖p.2‖^2 < r^2} ∈ 𝓝 (0 : ℂ × ℂ) :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp; positivity)
      have htG : Tendsto (G i) (𝓝 0) (𝓝 0) := by
        simpa only [hG0 i hm] using (hGd i hm).continuousAt.tendsto
      filter_upwards [hΦ,he,hG,ht i (Finset.mem_Icc.mpr (by omega)) hu,
        (htG.comp (ht _ hz)) hu] with p h1 h2 h3 h4 h5
      exact hin _ _ h4 h5 (h1.symm.trans (h2.trans h3))
    · intro he
      filter_upwards [hΦ,he,hG] with p h1 h2 h3
      exact h1.trans ((congrArg (centeredSectionLiftStep F k (orb i)) h2).trans h3.symm)
  have hgo : ∀ i : ℤ, min 0 o ≤ i → i ≤ max 0 o → Φ i =ᶠ[𝓝 0] G i ∘ Φ 0 := by
    intro i
    induction i using Int.inductionOn' (b := 0) with
    | zero => exact fun _ _ => (hid.comp_tendsto (ht _ hz)).symm
    | succ i _ ih => intro _ _; exact (hs i (by omega) (by omega)).mpr (ih (by omega) (by omega))
    | pred i _ ih =>
      intro _ _
      apply (hs (i-1) (by omega) (by omega)).mp
      rw [sub_add_cancel]
      exact ih (by omega) (by omega)
  exact hgo o (min_le_right _ _) (le_max_right _ _)

end QPeakDisk
end Orbit


variable {D_plus D_minus ℓ : ℝ} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx K m : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

variable (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m)

def qFirst (_em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (n : ℕ) : ℤ :=
  min (min (T.extQ_x n 0 (idx+1) ω) (T.extQ_x n m (idx+1) ω)) 0

def qLast (_em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (n : ℕ) : ℤ :=
  max (max (T.extQ_x n 0 (idx+1) ω) (T.extQ_x n m (idx+1) ω)) 0

/-- The working subdisk and its actual and corrected samples. -/
structure QEntryDisk (n : ℕ) : Prop where
  cons : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n m (idx+1) ω)
    (T.mainH n m (idx+1) ω) (T.mainVec n m (idx+1) ω)
  disk : QPeakDisk F (ks (T.sub n)) (T.mainOrb n m (idx+1) ω) (T.D_band n ω)
    (qFirst em n) (qLast em n) (T.dateQ n m (idx+1) ω) (em.Φ_Q n)
  hz : 0 ∈ Finset.Icc (qFirst em n) (qLast em n)
  ho : T.extQ_x n m (idx+1) ω ∈ Finset.Icc (qFirst em n) (qLast em n)
  p_small : ‖ofReal2 (em.p₀_Q n)‖ ≤ Real.exp (-190 * T.D_band n ω)
  bar : ofReal2 (valleyCoord T ω n m (idx+1)) +
      (Real.exp (T.x_off n ω) : ℂ) • matAppComplex (valleyU T ω n)⁻¹
        (em.Φ_Q n 0 (ofReal2 (em.p₀_Q n))) = anc.Y_arc n (T.s_move n m (idx+1) ω)
  fd_mat : ∀ i ∈ Finset.Icc (qFirst em n) (qLast em n), ∀ p : ℝ × ℝ,
    ofReal2 p ∈ qBall (T.D_band n ω) 10 → ∀ w : ℂ × ℂ,
      fderiv ℂ (em.Φ_Q n i) (ofReal2 p) w =
        matAppComplex (Matrix.of fun a b => (em.DΦ_Q n i (ofReal2 p) a b).re) w

theorem qPeak_disks (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop, QEntryDisk em n := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  have ht := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := Ioi (0 : ℝ)) _ (hks_lim.comp T.strictMono_sub.tendsto_atTop)
    (Eventually.of_forall (fun n => hks_pos (T.sub n)))
  filter_upwards [eventually_ge_atTop n₀, hω.D_top.eventually (eventually_ge_atTop 4),
    hω.D_top.eventually (eventually_ge_atTop em.C_Q), em.hQ_exact rfl,
    ht.eventually F.sectionLiftStep_holo_det_one.1] with n hn hD hC he hd
  let D := T.D_band n ω
  have hc := ((hlaw n hn).2.2.2.2.2.2.2.2.2 m hm (idx+1) hidx).1
  obtain ⟨hJ,_,_,ho,hz,hrad,hid,hreg,hstep,_,_,hp,hδ,hs⟩ := he
  let U := {z : ℂ × ℂ | ‖z.1‖^2 + ‖z.2‖^2 <
    (Real.exp (-((5*D) ^ (9/10 : ℝ))) / Real.exp (8*D))^2}
  have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hsub : qBall D 10 ⊆ U := by
    intro z hz'
    have hnorm := (qBall_norm2C z).trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz')
      (by norm_num : (0 : ℝ) < 2))
    have hgap := qBall_gap (a := 9) hD
    rw [show (9 : ℝ) + 1 = 10 by norm_num] at hgap
    have hsq := pow_lt_pow_left₀ (hnorm.trans_le (hgap.trans hrad)) (norm2C_nonneg z) (by decide : 2 ≠ 0)
    rwa [norm2C_sq] at hsq
  refine ⟨hc,⟨hD,hJ,fun z h => hid z (hsub h),fun i hi => (hreg i hi).1,
    fun i hi => (hreg i hi).2.1.mono hsub,
    fun i hi p h => (hreg i hi).2.2.1 p.1 p.2 (hsub h),
    fun i hi hj p h => hstep i hi hj p (hsub h),
    fun i p h => hd _ (hc.2 i).1 p h⟩,hz,ho,?_,?_,?_⟩
  · refine (Step2.norm_le_norm2C _).trans ?_
    rw [norm2C_ofReal2]
    refine hp.trans ((mul_le_mul_of_nonneg_right (show em.C_Q ≤ Real.exp (6*D) by
      linarith only [hC, hD, Real.add_one_le_exp (6*D)]) (exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  · have hv := (hs (T.s_move n m (idx+1) ω)
      (Set.mem_Ioo.mpr ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩)).2.2.2.2.1
    simpa only [sub_self, zero_smul, add_zero] using hv
  · intro i hi p h
    have hr := (hreg i hi).2
    exact (fderiv_real_im_zero_of_real_preserving hu (hsub h) hr.1
      (fun q hq => hr.2.1 q.1 q.2 hq) (hr.2.2 _ (hsub h))).2

end

end SmallParameterStandardMap.R22.Step6
