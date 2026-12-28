module

public import SmallParameterStandardMap.Rigidity.R11.Step4a2b_LiftedAgreement
public import SmallParameterStandardMap.Rigidity.R11.SourceArcs.Interface
public import SmallParameterStandardMap.Rigidity.R11.ArcCharts.Interface

@[expose] public section

/-!
# Common target disks and changes of parameter

On a positive-measure subset impose a single forward growth bin in the chosen
time direction. The complex curve bound on this bin also works after applying
the source's common change of parameter. No center regularity of the target
family is needed by the interpolation theorem.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

lemma differentiableOn_turnC (s : Bool) {f : ℂ → ℂ × ℂ} {S : Set ℂ}
    (hf : DifferentiableOn ℂ f S) : DifferentiableOn ℂ (fun t => turnC s (f t)) S := by
  cases s
  · exact hf.snd.prodMk hf.fst
  · exact hf

lemma norm_turn (s : Bool) (z : ℝ × ℝ) : ‖turn s z‖ = ‖z‖ := by
  cases s
  · exact max_comm _ _
  · rfl

lemma norm_toC2_eq_real (z : ℝ × ℝ) : ‖toC2 z‖ = ‖z‖ := by
  simp only [toC2, Prod.norm_def, Complex.norm_real]

lemma turn_smul (s : Bool) (a : ℝ) (z : ℝ × ℝ) : turn s (a • z) = a • turn s z := by
  cases s <;> rfl

lemma turn_sub (s : Bool) (z w : ℝ × ℝ) : turn s (z - w) = turn s z - turn s w := by
  cases s <;> rfl

lemma turnC_sub (s : Bool) (z w : ℂ × ℂ) : turnC s (z - w) = turnC s z - turnC s w := by
  cases s <;> rfl

lemma deriv_turnC (s : Bool) {f : ℂ → ℂ × ℂ} (hf : DifferentiableAt ℂ f 0) :
    deriv (fun t => turnC s (f t)) 0 = turnC s (deriv f 0) := by
  cases s
  · exact (((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt).prodMk
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt)).deriv
  · rfl

/-- A holomorphic extension with a specified uniform bound. -/
def DiskExtension (f : ℝ → ℝ × ℝ) (R M : ℝ) : Prop :=
  ∃ g : ℂ → ℂ × ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
    (∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ M) ∧ ∀ t : ℝ, |t| < R → g t = toC2 (f t)

/-- Tight upper bounds for the two transported columns. -/
def GrowthBin (A : ℝ) (d : SineSchedule) (i : Fin d.period) (K χ : ℝ)
    (z E Y : ℝ × ℝ) : Prop :=
  ∀ l : ℕ,
    norm2 (matApp (sineDerivProd (scheduleKickSeq A d i.val) z l) E) ≤
      K * Real.exp ((10005 / 10000) * χ * (l : ℝ)) ∧
    norm2 (matApp (sineDerivProd (scheduleKickSeq A d i.val) z l) Y) ≤
      K * Real.exp (-(9995 / 10000) * χ * (l : ℝ))

lemma GrowthBin.relax {A : ℝ} {d : SineSchedule} {i : Fin d.period} {K χ : ℝ}
    {z E Y : ℝ × ℝ} (h : GrowthBin A d i K χ z E Y) (hK : 1 ≤ K) (hχ : 0 < χ) (l : ℕ) :
    norm2 (matApp (sineDerivProd (scheduleKickSeq A d i.val) z l) E) ≤
      K * Real.exp ((1001 / 1000) * χ * (l : ℝ)) ∧
    norm2 (matApp (sineDerivProd (scheduleKickSeq A d i.val) z l) Y) ≤
      K * Real.exp (-(999 / 1000) * χ * (l : ℝ)) := by
  have hK' := le_trans zero_le_one hK
  refine ⟨(h l).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK'),
    (h l).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK')⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hχ.le
    norm_num

/-- Uniform disk for any original (non-projected) target motion on one growth bin. -/
lemma target_disk_on_bin {γ : ℝ} (L : RigidityLabel γ) (s : Bool) (i : Fin L.schedule.period)
    {K χ : ℝ} (hK : 1 ≤ K) (hχ : 0 < χ) (Z : ℝ) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧
    ∀ (z : ℝ × ℝ) (c : CrossingCode), ValidLift L i z c → ‖z‖ ≤ Z →
      GrowthBin L.scale L.schedule (arcSheet (d := L.schedule) s i) K χ (turn s z)
        (turn s (arcVel (!s) c)) (turn s (arcVel s c)) →
      DiskExtension (liftedMotion s L i z c) R M := by
  let j := arcSheet (d := L.schedule) s i
  obtain ⟨R,M,_,_,_,hR,_,_,hM,_,_,_,hone,_⟩ :=
    proj_curve_and_shear_holo_lip (A_hi := max 1 L.scale) j L.scale_pos (le_max_right _ _)
      (le_max_left _ _) L.multiplier_ne_zero hχ hK (le_refl 0) (le_refl 0) (le_refl 0)
  refine ⟨R, M + |Z| + 1, hR, by positivity, ?_⟩
  intro z c h hz hbin
  obtain ⟨μ,hreg⟩ := h.reversed_regular s
  have hbr : (B_orth L.multiplier).det *
      det2 (turn s (arcVel (!s) c)) (turn s (arcVel s c)) = 1 := by
    rw [det_B_orth]
    exact h.reversed_bracket s
  have ha : (B_orth L.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L.multiplier_ne_zero
  let C := mkCanonicalCurve L.scale_pos ha rfl hreg hbr
  let U := mkRegularOrbitData L.scale_pos ha rfl hreg hbr
  have hf : directedCurve s L i z c = C.Γ 0 := funext (curve0Raw_eq_Γ U)
  have hu := hone _ _ _ μ hreg hbr C (hbin.relax hK hχ) 0 (by simp)
  let g := fun w => U.Γ_C 0 (projParam 0 w)
  refine ⟨fun w => turnC s (g w), differentiableOn_turnC s hu.1, ?_, ?_⟩
  · intro w hw
    rw [norm_turnC]
    have hsub : ‖g w - toC2 (turn s z)‖ ≤ M := (hu.2.2.1 w hw).1
    have ht := norm_le_norm_sub_add (g w) (toC2 (turn s z))
    rw [norm_toC2_eq_real, norm_turn] at ht
    linarith [le_abs_self Z]
  · intro t ht
    have heq : g t = toC2 (C.Γ 0 (projParamR 0 t)) := (hu.2.2.2 t (abs_lt.mp ht)).1
    change turnC s (g t) = _
    rw [heq, turnC_toC2, liftedMotion, hf, show projParamR 0 t = t by simp [projParamR]]

/-- Apply the bin bound after choosing one bin at positive area. -/
lemma exists_target_disk_patch {γ : ℝ} (L : RigidityLabel γ) (s : Bool)
    (i : Fin L.schedule.period)
    {f : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ → CrossingCode}
    (hf : Continuous f) (hw : Measurable w)
    {E : Set (ℝ × ℝ)} (he : IsCompact E) (hp : 0 < volume E)
    (hv : ∀ z ∈ E, ValidLift L i (f z) (w z)) :
    ∃ (T : Set (ℝ × ℝ)) (R M : ℝ), IsCompact T ∧ 0 < volume T ∧ T ⊆ E ∧ 0 < R ∧ 0 < M ∧
      ∀ z ∈ T, DiskExtension (liftedMotion s L i (f z) (w z)) R M := by
  let p := fun j : {q : ℚ // 0 < q} × ℕ => fun z =>
    GrowthBin L.scale L.schedule (arcSheet (d := L.schedule) s i) (j.2 + 1 : ℝ) j.1.1
      (turn s (f z)) (turn s (arcVel (!s) (w z))) (turn s (arcVel s (w z)))
  have hm : ∀ j, MeasurableSet {z | p j z} := by
    intro j
    exact measurableSet_fwdExpBin L.scale L.schedule (arcSheet (d := L.schedule) s i)
      (j.2 + 1 : ℝ) j.1.1 ((continuous_turn s).measurable.comp hf.measurable)
      ((continuous_turn s).measurable.comp ((measurable_arcVel (!s)).comp hw))
      ((continuous_turn s).measurable.comp ((measurable_arcVel s).comp hw))
  have hcov : ∀ᵐ z ∂volume.restrict E, ∃ j, p j z := by
    filter_upwards [ae_restrict_mem he.measurableSet] with z hz
    obtain ⟨_,hr⟩ := (hv z hz).reversed_regular s
    obtain ⟨q,n,hb⟩ := exists_tight_forward_exp_bin_of_regular hr
    exact ⟨(q,n),hb⟩
  obtain ⟨j,U,hU,hUpos,hUE,hbin⟩ := positive_patch_of_ae_cover he.measurableSet hp hm hcov
  obtain ⟨T,hTU,hT,hTpos⟩ := hU.exists_lt_isCompact hUpos
  obtain ⟨Z,hZ⟩ := hT.exists_bound_of_continuousOn hf.continuousOn
  have hK : 1 ≤ (j.2 + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hχ : 0 < (j.1.1 : ℝ) := by exact_mod_cast j.1.2
  obtain ⟨R,M,hR,hM,hext⟩ := target_disk_on_bin L s i hK hχ Z
  exact ⟨T,R,M,hT,hTpos,hTU.trans hUE,hR,hM,fun z hz =>
    hext _ _ (hv z (hUE (hTU hz))) (hZ z hz) (hbin z (hTU hz))⟩

/-- Scaling followed by a projective change preserves null sets of parameters. -/
lemma ae_scale_proj {b c r : ℝ} (hc : c ≠ 0) (hr : 0 < r) (hb : |b| * r < 1 / 2)
    {p : ℝ → Prop} (hp : ∀ᵐ t ∂(volume : Measure ℝ), p t) :
    ∀ᵐ t ∂(volume : Measure ℝ), |t| < r → p (c * projParamR b t) := by
  have hmul : ∀ᵐ u ∂(volume : Measure ℝ), p (c * u) := by
    rw [ae_iff]
    change volume ((c * ·) ⁻¹' {t | ¬p t}) = 0
    rw [Real.volume_preimage_mul_left hc, ae_iff.mp hp, mul_zero]
  have h := ae_pullback_projParamR hr hb (P := fun u => p (c * u)) (ae_restrict_of_ae hmul)
  rw [ae_restrict_iff' measurableSet_Ioo] at h
  exact h.mono fun _ hu ht => hu (abs_lt.mp ht)

lemma scale_proj_small {b c r B : ℝ} (hr : 0 < r) (hb : |b| * r < 1 / 2) (hc : |c| < B)
    {w : ℂ} (hw : ‖w‖ < r) :
    ‖(c : ℂ) * projParam b w‖ < B * (2 * r) := by
  have hproj := (projParam_disk_bounds
    ((mul_le_mul_of_nonneg_left hw.le (abs_nonneg b)).trans hb.le)).2.2.1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hproj.trans (by linarith : 2 * ‖w‖ ≤ 2 * r))
    (abs_nonneg c)).trans_lt (mul_lt_mul_of_pos_right hc (by positivity))

lemma scale_proj_small_real {b c r B : ℝ} (hr : 0 < r) (hb : |b| * r < 1 / 2) (hc : |c| < B)
    {t : ℝ} (ht : |t| < r) :
    |c * projParamR b t| < B * (2 * r) := by
  have h := scale_proj_small hr hb hc (w := t) (by simpa using ht)
  rw [projParam_ofReal, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma DiskExtension.scale_proj {f : ℝ → ℝ × ℝ} {R M b c r B : ℝ}
    (hf : DiskExtension f R M) (hr : 0 < r) (hb : |b| * r < 1 / 2) (hc : |c| < B)
    (hsmall : B * (2 * r) ≤ R) :
    DiskExtension (fun t => f (c * projParamR b t)) r M := by
  obtain ⟨g, hd, hbound, hreal⟩ := hf
  let φ := fun w : ℂ => (c : ℂ) * projParam b w
  have hmap : MapsTo φ (ball 0 r) (ball 0 R) := fun _ hw =>
    mem_ball_zero_iff.mpr ((scale_proj_small hr hb hc (mem_ball_zero_iff.mp hw)).trans_le hsmall)
  refine ⟨g ∘ φ, hd.comp ((differentiableOn_projParam hb.le).const_mul _) hmap,
    fun w hw => hbound _ (hmap hw), fun t ht => ?_⟩
  change g ((c : ℂ) * projParam b (t : ℂ)) = _
  rw [projParam_ofReal, ← Complex.ofReal_mul]
  exact hreal _ ((scale_proj_small_real hr hb hc ht).trans_le hsmall)

/-- Data in a common parameter disk, with each argument mapping into the
original interval of agreement of the two motions. -/
structure ScaledDisks (E : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ → ℝ × ℝ)
    (b c : ℝ × ℝ → ℝ) (r₀ ρ : ℝ) where
  T : Set (ℝ × ℝ)
  compact : IsCompact T
  pos : 0 < volume T
  sub : T ⊆ E
  r : ℝ
  M : ℝ
  r_pos : 0 < r
  M_pos : 0 < M
  r_le : r ≤ r₀
  small : ∀ z ∈ T, ∀ t : ℝ, |t| < r → |c z * projParamR (b z) t| < ρ
  g : ℝ × ℝ → ℂ → ℂ × ℂ
  diff : ∀ z ∈ T, DifferentiableOn ℂ (g z) (ball 0 r)
  bound : ∀ z ∈ T, ∀ w ∈ ball (0 : ℂ) r, ‖g z w‖ ≤ M
  real : ∀ z ∈ T, ∀ t : ℝ, |t| < r → g z t = toC2 (f z (c z * projParamR (b z) t))

lemma exists_scaledDisks {E : Set (ℝ × ℝ)} (hE : IsCompact E) (hp : 0 < volume E)
    {f : ℝ × ℝ → ℝ → ℝ × ℝ} {R M r₀ ρ : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hext : ∀ z ∈ E, DiskExtension (f z) R M)
    {b c : ℝ × ℝ → ℝ} (hc : Measurable c)
    (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hb : ∀ z ∈ E, |b z| * r₀ < 1 / 2) :
    Nonempty (ScaledDisks E f b c r₀ ρ) := by
  let p := fun n : ℕ => fun z => |c z| < (n + 1 : ℝ)
  have hcov : ∀ᵐ z ∂volume.restrict E, ∃ n, p n z := by
    filter_upwards with z
    obtain ⟨n,hn⟩ := exists_nat_gt |c z|
    exact ⟨n,lt_trans hn (lt_add_one _)⟩
  obtain ⟨n,U,hU,hUpos,hUE,hcU⟩ := positive_patch_of_ae_cover (p := p)
    hE.measurableSet hp (fun _ => measurableSet_lt hc.abs measurable_const) hcov
  obtain ⟨T,hTU,hT,hTpos⟩ := hU.exists_lt_isCompact hUpos
  let B := (n : ℝ) + 1
  have hB : 0 < B := by unfold B; positivity
  let r := min r₀ (min R ρ / (2 * B))
  have hr : 0 < r := lt_min hr₀ (div_pos (lt_min hR hρ) (by positivity))
  have hle : r ≤ r₀ := min_le_left _ _
  have hrB : B * (2 * r) ≤ min R ρ := by
    rw [show B * (2 * r) = r * (2 * B) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2 * B)).mp (min_le_right _ _)
  have hbr : ∀ z ∈ T, |b z| * r < 1 / 2 := fun z hz =>
    (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_lt (hb z (hUE (hTU hz)))
  have hscaled : ∀ z ∈ T, DiskExtension (fun t => f z (c z * projParamR (b z) t)) r M :=
    fun z hz => (hext z (hUE (hTU hz))).scale_proj hr (hbr z hz) (hcU z (hTU hz))
      (hrB.trans (min_le_left _ _))
  unfold DiskExtension at hscaled
  choose! g hd hbnd hreal using hscaled
  exact ⟨⟨T, hT, hTpos, hTU.trans hUE, r, M, hr, hM, hle,
    fun z hz _ ht => (scale_proj_small_real hr (hbr z hz) (hcU z (hTU hz)) ht).trans_le
      (hrB.trans (min_le_right _ _)), g, hd, hbnd, hreal⟩⟩

/-!
## Transverse analytic families on one chart

Project the source curves separately in each time direction. The target uses the
same change of parameter. Restricting once more to the smaller of two disks keeps
both agreements and the determinant of the two source velocities nonzero.
-/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

def directedField (n : ℕ) (s v : Bool) (z : ℝ × ℝ) : ℝ × ℝ :=
  turn s (arcVel v (D.sourceCode n (turn s z)))

lemma measurable_directedField (n : ℕ) (s v : Bool) : Measurable (D.directedField n s v) :=
  (continuous_turn s).measurable.comp ((measurable_arcVel v).comp
    ((D.measurable_sourceCode n).comp (continuous_turn s).measurable))

lemma directedField_eq (n : ℕ) (s v : Bool) (z : ℝ × ℝ) :
    D.directedField n s v (turn s z) = turn s (arcVel v (D.sourceCode n z)) := by
  rw [directedField, turn_turn]

abbrev SourcePiece (n : ℕ) (s : Bool) :=
  SourceArcs.Piece L₁.scale L₁.schedule (arcSheet (d := L₁.schedule) s (D.P n).i₁)
    L₁.multiplier (D.directedField n s (!s)) (D.directedField n s s)

namespace LiftPatch

variable {D} {n : ℕ} (P : D.LiftPatch n)

lemma exists_source_piece (hcover : SourceArcs.Cover) (s : Bool)
    {E : Set (ℝ × ℝ)} (hE : IsCompact E) (hpos : 0 < volume E) (hsub : E ⊆ P.E) :
    ∃ (U : Set (ℝ × ℝ)) (Q : D.SourcePiece n s), IsCompact U ∧ 0 < volume U ∧ U ⊆ E ∧
      ∀ z ∈ U, turn s z ∈ Q.S := by
  obtain ⟨Q,hQ⟩ := hcover (arcSheet (d := L₁.schedule) s (D.P n).i₁) L₁.scale_pos
    L₁.multiplier_ne_zero (D.measurable_directedField n s (!s)) (D.measurable_directedField n s s)
  let p := fun k z => turn s z ∈ (Q k).S
  have hcov : ∀ᵐ z ∂volume.restrict E, ∃ k, p k z := by
    filter_upwards [ae_restrict_mem hE.measurableSet] with z hz
    have hv := P.source_valid (hsub hz)
    obtain ⟨χ,hreg⟩ := hv.reversed_regular s
    refine hQ (turn s z) χ ?_ ?_
    · rw [D.directedField_eq, D.directedField_eq]
      exact hreg
    · rw [D.directedField_eq, D.directedField_eq]
      exact hv.reversed_bracket s
  obtain ⟨k,V,hV,hVp,hVE,hQk⟩ := positive_patch_of_ae_cover (p := p) hE.measurableSet hpos
    (fun k => (continuous_turn s).measurable (Q k).measurable) hcov
  obtain ⟨U,hUV,hU,hUp⟩ := hV.exists_lt_isCompact hVp
  exact ⟨U,Q k,hU,hUp,hUV.trans hVE,fun z hz => hQk z (hUV hz)⟩

lemma source_piece_eq (s : Bool) (Q : D.SourcePiece n s) {z : ℝ × ℝ} (hz : z ∈ P.E)
    (hQ : turn s z ∈ Q.S) (t : ℝ) (ht : |t| < Q.r) :
    turnC s (Q.γ (turn s z) t) =
      toC2 (D.srcMotion n s z (Q.c (turn s z) * projParamR (Q.b (turn s z)) t)) := by
  have hv := P.source_valid hz
  obtain ⟨C₀,hC⟩ := hv.exists_curve s
  have he := Q.eq_real _ hQ
  rw [D.directedField_eq, D.directedField_eq] at he
  rw [he C₀ t ht, turnC_toC2, srcMotion, liftedMotion, hC]

lemma source_piece_deriv (s : Bool) (Q : D.SourcePiece n s) {z : ℝ × ℝ}
    (hQ : turn s z ∈ Q.S) :
    deriv (fun w => turnC s (Q.γ (turn s z) w)) 0 =
      toC2 (Q.c (turn s z) • arcVel s (D.sourceCode n z)) := by
  have hd := (Q.diff _ hQ).differentiableAt (ball_mem_nhds (0 : ℂ) Q.r_pos)
  rw [deriv_turnC s hd, Q.deriv _ hQ, D.directedField_eq, turnC_toC2, turn_smul, turn_turn]

/-- The one-family conclusion, retaining its exact initial velocity. -/
def Represents (s : Bool) {E : Set (ℝ × ℝ)} {R L M : ℝ}
    (A : ArcCharts.Family E (D.liftPosExt n) R L M) : Prop :=
  ∀ z ∈ E, ∃ c : ℝ, c ≠ 0 ∧ A.vel z = c • arcVel s (D.sourceCode n z)

lemma build_family (s : Bool) (Q : D.SourcePiece n s) {U : Set (ℝ × ℝ)} (hU : U ⊆ P.E)
    (hQ : ∀ z ∈ U, turn s z ∈ Q.S) {ρ : ℝ} (hagr : ∀ z ∈ U, P.Agrees s ρ z)
    (T : ScaledDisks U (D.tgtMotion n s) (Q.b ∘ turn s) (Q.c ∘ turn s) Q.r ρ) :
    ∃ A : ArcCharts.Family T.T (D.liftPosExt n) T.r Q.L T.M, Represents (D := D) (n := n) s A := by
  let src := fun z w => turnC s (Q.γ (turn s z) w)
  let vel := fun z => Q.c (turn s z) • arcVel s (D.sourceCode n z)
  have ht : ∀ z ∈ T.T, turn s z ∈ Q.S := fun z hz => hQ z (T.sub hz)
  have htq : ∀ z ∈ T.T, ∀ t : ℝ, |t| < T.r → src z t =
      toC2 (D.srcMotion n s z (Q.c (turn s z) * projParamR (Q.b (turn s z)) t)) :=
    fun z hz t h => P.source_piece_eq s Q (hU (T.sub hz)) (ht z hz) t (h.trans_le T.r_le)
  refine ⟨⟨src,T.g,vel,?_,T.diff,?_,fun z hz => source_piece_deriv s Q (ht z hz),?_,?_,
    T.bound,?_⟩, fun z hz => ⟨_,Q.c_ne _ (ht z hz),rfl⟩⟩
  · intro z hz
    exact differentiableOn_turnC s ((Q.diff _ (ht z hz)).mono (ball_subset_ball T.r_le))
  · intro z hz
    dsimp only [src]
    rw [Q.zero _ (ht z hz), turnC_toC2, turn_turn]
  · intro z hz t h
    rw [htq z hz t h]
    simp [re2,toC2]
  · intro z hz w hw t h
    have h' := Q.lip _ (ht z hz) _ (ht w hw) t (ball_subset_ball T.r_le h)
    rw [← turn_sub, norm_turn] at h'
    dsimp only [src]
    rw [← turnC_sub, norm_turnC]
    exact h'
  · intro z hz
    have hsmall := (mul_le_mul_of_nonneg_left T.r_le
      (abs_nonneg (Q.b (turn s z)))).trans_lt (Q.small _ (ht z hz))
    have ha := ae_scale_proj (Q.c_ne _ (ht z hz)) T.r_pos hsmall (hagr z (T.sub hz))
    filter_upwards [ha] with t ha' hlt hmem
    have hreal := htq z hz t hlt
    have heq : re2 (src z t) =
        D.srcMotion n s z (Q.c (turn s z) * projParamR (Q.b (turn s z)) t) := by
      rw [hreal]
      simp [re2,toC2]
    change re2 (src z t) ∈ T.T at hmem
    have hhit := hU (T.sub hmem)
    rw [heq] at hhit
    have hident := ha' hlt (T.small z hz t hlt) hhit
    change T.g z t = toC2 (D.liftPosExt n (re2 (src z t)))
    rw [heq, T.real z hz t hlt]
    exact congrArg toC2 hident

theorem family_on_subpatch (hcover : SourceArcs.Cover) (s : Bool) {U : Set (ℝ × ℝ)}
    (hu : IsCompact U) (hpos : 0 < volume U) (hU : U ⊆ P.E)
    {ρ : ℝ} (hρ : 0 < ρ) (hagr : ∀ z ∈ U, P.Agrees s ρ z) :
    ∃ (V : Set (ℝ × ℝ)) (R L M : ℝ), IsCompact V ∧ 0 < volume V ∧ V ⊆ U ∧
      0 < R ∧ 0 < L ∧ 0 < M ∧
      ∃ A : ArcCharts.Family V (D.liftPosExt n) R L M, Represents (D := D) (n := n) s A := by
  obtain ⟨W,Q,hw,hwpos,hwU,hQ⟩ := P.exists_source_piece hcover s hu hpos hU
  obtain ⟨W',R,M,hw',hw'pos,hw'W,hR,hM,hext⟩ :=
    exists_target_disk_patch L₂ s (D.P n).i₂ (D.lipschitzWith_liftPosExt n).continuous
      (D.measurable_targetCode n) hw hwpos (fun z hz => P.target_valid (hU (hwU hz)))
  have hmem := hw'W.trans hwU
  obtain ⟨T⟩ := exists_scaledDisks (f := D.tgtMotion n s) (b := Q.b ∘ turn s) hw' hw'pos
    hR hM hext (Q.c_meas.comp (continuous_turn s).measurable) Q.r_pos hρ
    (fun z hz => Q.small _ (hQ z (hw'W hz)))
  exact ⟨T.T,T.r,Q.L,T.M,T.compact,T.pos,T.sub.trans hmem,T.r_pos,Q.L_pos,T.M_pos,
    P.build_family s Q (hmem.trans hU) (fun z hz => hQ z (hw'W hz))
      (fun z hz => hagr z (hmem hz)) T⟩

end LiftPatch
end GraphDecomp

/-- Simultaneously restrict the set of centers and the parameter disk.
All upper bounds can be enlarged independently. -/
def shrink_family {E E' : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {R L M R' L' M' : ℝ}
    (A : ArcCharts.Family E Θ R L M) (hsub : E' ⊆ E)
    (hR : R' ≤ R) (hL : L ≤ L') (hM : M ≤ M') : ArcCharts.Family E' Θ R' L' M' where
  src := A.src
  tgt := A.tgt
  vel := A.vel
  src_diff z hz := (A.src_diff z (hsub hz)).mono (ball_subset_ball hR)
  tgt_diff z hz := (A.tgt_diff z (hsub hz)).mono (ball_subset_ball hR)
  src_zero z hz := A.src_zero z (hsub hz)
  src_deriv z hz := A.src_deriv z (hsub hz)
  src_real z hz t ht := A.src_real z (hsub hz) t (ht.trans_le hR)
  src_lip z hz w hw t ht :=
    (A.src_lip z (hsub hz) w (hsub hw) t (ball_subset_ball hR ht)).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  tgt_bound z hz t ht := (A.tgt_bound z (hsub hz) t (ball_subset_ball hR ht)).trans hM
  agree z hz := (A.agree z (hsub hz)).mono fun _ ht hlt hmem =>
    ht (hlt.trans_le hR) (hsub hmem)

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

namespace LiftPatch

variable {D} {n : ℕ} (P : D.LiftPatch n)

/-- The precise common input to the transverse graph preparation. -/
theorem transverse_families (hcover : SourceArcs.Cover) :
    ∃ (E : Set (ℝ × ℝ)) (R L M : ℝ), IsCompact E ∧ 0 < volume E ∧ E ⊆ P.E ∧
      0 < R ∧ 0 < L ∧ 0 < M ∧
      ∃ A B : ArcCharts.Family E (D.liftPosExt n) R L M,
        ∀ z ∈ E, det2 (A.vel z) (B.vel z) ≠ 0 := by
  obtain ⟨U,ρ,hU,hUp,hUE,hρ,hagr⟩ := P.uniform_agreement
  obtain ⟨V,r₁,L₁',M₁,hV,hVp,hVU,hr₁,hL₁,hM₁,A,hA⟩ :=
    P.family_on_subpatch hcover false hU hUp hUE hρ (hagr false)
  obtain ⟨E,r₂,L₂',M₂,hE,hEp,hEV,hr₂,_,_,B,hB⟩ :=
    P.family_on_subpatch hcover true hV hVp (hVU.trans hUE) hρ (fun z hz => hagr true z (hVU hz))
  have hsub := hEV.trans (hVU.trans hUE)
  refine ⟨E,min r₁ r₂,max L₁' L₂',max M₁ M₂,hE,hEp,hsub,lt_min hr₁ hr₂,
    hL₁.trans_le (le_max_left _ _), hM₁.trans_le (le_max_left _ _),
    shrink_family A hEV (min_le_left _ _) (le_max_left _ _) (le_max_left _ _),
    shrink_family B subset_rfl (min_le_right _ _) (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro z hz
  change det2 (A.vel z) (B.vel z) ≠ 0
  obtain ⟨a,ha,ha'⟩ := hA z (hEV hz)
  obtain ⟨b,hb,hb'⟩ := hB z hz
  obtain ⟨_,hreg⟩ := (P.source_valid (hsub hz)).regular
  rw [ha',hb',show ∀ u v : ℝ × ℝ, det2 (a • u) (b • v) = (a*b)*det2 u v by
    intro u v
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring]
  exact mul_ne_zero (mul_ne_zero ha hb) hreg.2.1

theorem prepared (hcover : SourceArcs.Cover) (hprepare : ArcCharts.Preparation) :
    ∃ (E : Set (ℝ × ℝ)) (C₀ M : ℝ), E ⊆ P.E ∧ 0 < C₀ ∧ 0 < M ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, Nonempty (ArcCharts.Prepared E (D.liftPosExt n) r C₀ M) := by
  obtain ⟨E,_,_,M,hE,hEp,hsub,hR,hL,hM,A,B,hdet⟩ := P.transverse_families hcover
  obtain ⟨C₀,hC₀,h⟩ := hprepare hE hEp (D.lipschitzWith_liftPosExt n).continuous hR hL A B hdet
  exact ⟨E,C₀,M,hsub,hC₀,hM,h⟩

end LiftPatch
end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
