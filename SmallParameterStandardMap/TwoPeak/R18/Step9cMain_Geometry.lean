module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cMain_Frame
public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2a_StageProbeLaw

@[expose] public section

/-!
# R18 Step 9c. Deterministic main array geometry

We recover the common dyadic square from the depth laws, apply the two move
estimates, and record the resulting statements using the tag of the origin.
The limiting estimates hold along every subsequence tending to infinity.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C}

namespace AsymptoticMainArraySeq

variable {M₀ M_area : ℝ} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  (A : AsymptoticMainArraySeq L SD_all S)

section Stage

variable {n : ℕ}

def mainTag (ω : MainOmega n) : R15Tag :=
  r15TagOf (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n)) (ω.2.2 0 0)

def mainTMove (ω : MainOmega n) (r c : Fin (n + 2)) : ℝ :=
  r15RowTMove (L.SL (S.sub' (A.sub₀ n))) (A.mainTag ω) (ω.2.2 r 0) (ω.2.2 r c) ω.2.1

def mainSMove (ω : MainOmega n) (r c : Fin (n + 2)) : ℝ :=
  r15ColSMove (L.SL (S.sub' (A.sub₀ n))) (A.mainTag ω) (ω.2.2 0 c) (ω.2.2 r c) ω.2.1

def mainZT (ω : MainOmega n) (c : Fin (n + 2)) : ℝ :=
  r15MainArrayZ (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n))
    (Nat.succ_pos (n + 1)) ω ⟨c.val, by omega⟩

def mainZS (ω : MainOmega n) (r : Fin (n + 2)) : ℝ :=
  r15MainArrayZ (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n))
    (Nat.succ_pos (n + 1)) ω ⟨n + 2 + r.val, by omega⟩

/-- Deterministic geometric conclusions for every cell of a sampled main array.
The valley vector and column comparisons have constant `2`, and the rounded
column displacement has constant `1`. -/
structure MainGeometry (ω : MainOmega n) : Prop where
  Dgrow : (2 : ℝ) ^ (n + 40) ≤ ω.1
  D1 : 1 ≤ ω.1
  edge_lo : ω.1 ≤ (A.mainTag ω).bHat ω.1
  edge_hi : (A.mainTag ω).bHat ω.1 < 2 * ω.1
  trim : (1 / 32 : ℝ) * ω.1 ≤ min ω.2.1 ((A.mainTag ω).bHat ω.1 - ω.2.1)
  offset : r15OffsetC ω.1 ω.2.1 ∈ Ico (1 : ℝ) 2
  side : (A.mainTag ω).pOnLeft = A.pOnLeft
  axisP : norm2 (unitSectorAxis (A.mainTag ω).s_P) = 1
  axisQ : norm2 (unitSectorAxis (A.mainTag ω).s_Q) = 1
  tag : ∀ r c, r15TagOf (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n)) (ω.2.2 r c) = A.mainTag ω
  band : ∀ r c, dyadicBand (valleySmallerRise
    ((L.SL (S.sub' (A.sub₀ n))).H (ω.2.2 r c)) (ω.2.2 r c).2.2).toReal = ω.1
  sel : ∀ r c, ω.2.2 r c ∈ A.valSel n
  Z_mem : ∀ k, r15MainArrayZ (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n))
    (Nat.succ_pos (n + 1)) ω k ∈ Icc (0 : ℝ) 1
  t_zero : ∀ r, A.mainTMove ω r 0 = 0
  s_zero : ∀ c, A.mainSMove ω 0 c = 0
  cell : ∀ r c, MainCellGeometry (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n))
    ω.1 (A.mainTag ω) (ω.2.2 r c) (ω.2.2 r 0) (ω.2.2 0 c) (ω.2.2 0 0)
  moveP : ∀ r c,
    let SL := L.SL (S.sub' (A.sub₀ n))
    let k := ks (L.sub (S.sub' (A.sub₀ n)))
    let x := ω.2.2 r c
    let xr := ω.2.2 r 0
    let t := r15DateP SL x
    let z := x.1 t
    let z₀ := xr.1 (r15DateP SL xr)
    let v := unitSectorAxis (A.mainTag ω).s_P
    r15DateP SL xr = t ∧ (F.sec k).sheet z = (F.sec k).sheet z₀ ∧
    ∃ m : ℤ, (F.phaseLift k z + (m : ℝ) - F.phaseLift k z₀,
      (F.sec k).energy z - (F.sec k).energy z₀) =
        (Real.exp (-SL.H xr t - ω.2.1) * A.mainTMove ω r c / det2 (xr.2.1 t) v) • v
  moveQ : ∀ r c,
    let SL := L.SL (S.sub' (A.sub₀ n))
    let k := ks (L.sub (S.sub' (A.sub₀ n)))
    let x := ω.2.2 r c
    let xc := ω.2.2 0 c
    let t := r15DateQ SL x
    let z := x.1 t
    let z₀ := xc.1 t
    let v := unitSectorAxis (A.mainTag ω).s_Q
    (F.sec k).sheet z = (F.sec k).sheet z₀ ∧
    ∃ m : ℤ, norm2 ((F.phaseLift k z + (m : ℝ) - F.phaseLift k z₀,
      (F.sec k).energy z - (F.sec k).energy z₀) -
        (Real.exp (-SL.H xc t - ω.2.1) * A.mainSMove ω r c / det2 (xc.2.1 t) v) • v) ≤
          Real.exp (-196 * ω.1)
  t_approx : ∀ r c, |A.mainTMove ω r c - r15OffsetC ω.1 ω.2.1 * (A.mainZT ω c - A.mainZT ω 0)| ≤
    20 * r15SlopeBound (A.β_seq (A.sub₀ n)) A.a_ref ω.1
  s_approx : ∀ r c, |A.mainSMove ω r c - r15OffsetC ω.1 ω.2.1 * (A.mainZS ω r - A.mainZS ω 0)| ≤
    20 * r15SlopeBound (A.β_seq (A.sub₀ n)) A.a_ref ω.1

local instance : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
local instance : Nonempty (LiftState Torus) := ⟨(fun _ => 0, fun _ => (1, 0), fun _ => 0)⟩

/-- Recover the common square at the actual sampled offset depth before
applying the row and column estimates. -/
lemma mainLaw_common_square (n : ℕ) :
    ∀ᵐ ω ∂A.mainLaw n,
      let k := ks (L.sub (S.sub' (A.sub₀ n)))
      let y := r15TileUnitCoord F k (A.β_seq (A.sub₀ n)) (1 / 128) ω.1 (A.mainTag ω)
      let j := r15OffsetDepth ω.1 ω.2.1
      ∀ r c r' c', dyadicSq j (y (ω.2.2 r c)) = dyadicSq j (y (ω.2.2 r' c')) := by
  dsimp only [mainLaw, r15StageMainArrayLaw]
  rw [ae_iff, Measure.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun idx hi => ?_)
  rw [Measure.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => ?_)
  rw [← ae_iff]
  let G := A.L_fam n idx
  let D := (2 : ℝ) ^ idx.1
  let μ := (Measure.dirac D).prod ((volume.restrict (r15OffsetDepthSlice idx j)).prod
    (G.depthArrayLaw (n + 2) j))
  have hs := A.hI_spec n idx hi
  have hjK : j ≤ G.K := by
    rw [show G.K = r15TileDepth D from hs.2.2.2.2.2.2.1]
    exact (Finset.mem_range.mp hj).le
  have hprops := G.depthArrayLaw_props (m := n + 2) (Nat.succ_pos _) hjK
  have : IsProbabilityMeasure (G.depthArrayLaw (n + 2) j) := hprops.1
  have hd : ∀ᵐ ω ∂μ, ω.1 = D :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ d ∂Measure.dirac D, d = D by simp)
  have ho : ∀ᵐ ω ∂μ, ω.2.1 ∈ r15OffsetDepthSlice idx j :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_r15OffsetDepthSlice idx j)))
  have harr : ∀ᵐ M ∂G.depthArrayLaw (n + 2) j, M 0 0 ∈ G.Sfull ∧
      ∀ r c r' c', G.sqMap j (M r c) = G.sqMap j (M r' c') :=
    hprops.2.2.2.1.mono fun _ h => ⟨h.2.2.1 0 0, h.2.2.2.1⟩
  have ha : ∀ᵐ ω ∂μ, ω.2.2 0 0 ∈ G.Sfull ∧
      ∀ r c r' c', G.sqMap j (ω.2.2 r c) = G.sqMap j (ω.2.2 r' c') :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae harr)
  filter_upwards [hd, ho, ha] with ω hD hoff hM r c r' c'
  have hmem := hM.1
  unfold G at hmem
  rw [hs.2.2.2.2.2.2.2.2.2.2.2.2] at hmem
  have hθ : A.mainTag ω = idx.2.1 := hmem.1.2
  have h := hM.2 r c r' c'
  unfold DyadicLawData.sqMap G at h
  rw [hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1] at h
  rw [hD, hθ, show r15OffsetDepth D ω.2.1 = j from hoff.2]
  exact h

/-- The entire main square satisfies the deterministic geometry simultaneously. -/
theorem mainLaw_ae_geometry (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) (n : ℕ) :
    ∀ᵐ ω ∂A.mainLaw n, A.MainGeometry ω := by
  let SL := L.SL (S.sub' (A.sub₀ n))
  let β := A.β_seq (A.sub₀ n)
  let k := ks (L.sub (S.sub' (A.sub₀ n)))
  filter_upwards [(A.mainLaw_props hℓ_nn hℓ_lt n).2.2.2.2.1, A.mainLaw_common_square n] with ω h hsq
  obtain ⟨idx, hi, hd, htrim, hm, hrow, hcol, hZ, hmem⟩ := h
  let D := (2 : ℝ) ^ idx.1
  let θ := idx.2.1
  have hθ : A.mainTag ω = θ := (hm 0 0).1.2
  have hs := A.hI_spec n idx hi
  have h128 : 128 ≤ D := hs.2.2.1
  have hx := hs.2.2.2.2.1 htrim
  have hdep := A.main_depth hi
  have hrowD : r15RowDepthThresh A.C_B0 A.C_T0 A.d_shape A.a_ref A.L_cut0 ≤ D :=
    (le_max_left _ _).trans hdep.2
  have htile (r c r' c' : Fin (n + 2)) :
      r15TileIdx F k β (1 / 128) D θ (ω.2.2 r c) = r15TileIdx F k β (1 / 128) D θ (ω.2.2 r' c') :=
    Eq.trans (hm r c).2 (Eq.symm (hm r' c').2)
  dsimp only at hsq
  rw [hd, hθ] at hsq
  have hP := fun (r c : Fin (n + 2)) =>
    r15RowTMove_spec (A.hD1 n) (A.hB0 n) (A.hB_step n) (A.hB_avoid n) A.hCB6 A.hCT2 A.hL2
      A.ha (Nat.cast_nonneg _) (A.hds_le n) (A.hρ n) (A.hβ_pos _) (A.hβ_sm n) (A.hβ_arm n)
      le_rfl (A.hGD n) (A.htri_all n) hrowD hx.1 hx.2
      (hm r 0).1.1.1 (hm r c).1.1.1 (hm r 0).1.1.2.1 (hm r c).1.1.2.1
      (hm r 0).1.2 (hm r c).1.2 (hrow r 0 c) (htile r c r 0)
      (congrArg Prod.fst (hsq r c r 0)) (hZ r 0).1 (hZ r c).1
  have hQ := fun (r c : Fin (n + 2)) =>
    r15ColSMove_spec (A.hD1 n) (A.hB0 n) (A.hB_step n) (A.hB_avoid n) (A.hdet_step n)
      A.hCB6 A.hCT2 A.hL2 A.ha (Nat.cast_nonneg _) (A.hds_le n) (A.hρ n) (A.hβ_pos _)
      (A.hβ_sm n) (A.hβ_arm n) le_rfl (A.hGD n) (A.htri_all n) hdep.2 hx.1 hx.2
      (hm 0 c).1.1.1 (hm r c).1.1.1 (hm 0 c).1.1.2.1 (hm r c).1.1.2.1
      (hm 0 c).1.2 (hm r c).1.2 (htile r c 0 c) (hcol r 0 c)
      (congrArg Prod.snd (hsq r c 0 c)) (hZ 0 c).2 (hZ r c).2
  have hg := fun r c => A.mainCellGeometry_of_slice hi (hm r c) (hm r 0) (hm 0 c) (hm 0 0) (hrow r c 0)
  refine ⟨hd.symm ▸ hdep.1, ?_, ?_, ?_, ?_, ?_, ?_, norm2_unitSectorAxis _, norm2_unitSectorAxis _,
    ?_, ?_, fun r c => (hm r c).1.1.1, hmem, fun _ => r15RowTMove_self _ _ _ _,
    fun _ => r15ColSMove_self _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact le_trans (by norm_num) h128
  · rw [hd, hθ]
    exact (hg 0 0).1
  · rw [hd, hθ]
    exact (hg 0 0).2.1
  · rw [hd, hθ]
    exact le_min htrim.1.le (le_sub_comm.mpr htrim.2.le)
  · rw [hd]
    have ho := r15OffsetDepth_spec h128 hx.1 hx.2
    exact ⟨ho.2.1, ho.2.2.1⟩
  · rw [hθ]
    exact hs.2.1
  · intro r c
    rw [hθ]
    exact (hm r c).1.2
  · intro r c
    rw [hd]
    exact (hm r c).1.1.2.1
  · intro r c
    rw [hd, hθ]
    exact (hg r c).2.2
  · intro r c
    obtain ⟨ht, hsh, hdisp, _⟩ := hP r c
    dsimp only [r15DateP, mainTMove]
    rw [hθ, ht]
    exact ⟨rfl, hsh, hdisp⟩
  · intro r c
    obtain ⟨ht, hsh, hdisp, _⟩ := hQ r c
    dsimp only [r15DateQ, mainSMove]
    rw [hd, hθ, ht]
    exact ⟨hsh, hdisp⟩
  · intro r c
    rw [mainTMove, hθ, hd]
    exact (hP r c).2.2.2
  · intro r c
    rw [mainSMove, hθ, hd]
    exact (hQ r c).2.2.2

end Stage

private lemma main_exp_decay {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Real.exp (-a * u n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hu.const_mul_atTop ha))

section Limits

variable {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
  {ω : ∀ n, MainOmega (φ n)} (hω : ∀ᶠ n in atTop, A.MainGeometry (ω n))

include hφ hω

theorem tendsto_mainD : Tendsto (fun n => (ω n).1) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).comp hφ)
  exact hω.mono fun n h => (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.le_add_right (φ n) 40)).trans h.Dgrow

/-- For fixed `M` the logarithmic angle estimate holds for the entire square,
with no additive constant. -/
theorem eventually_mainAngle (M : ℕ) :
    ∀ᶠ n in atTop, ∀ r c,
      let SL := L.SL (S.sub' (A.sub₀ (φ n)))
      let θ := A.mainTag (ω n)
      let x := (ω n).2.2 r c
      |Real.log (|det2 (r15MainWP SL θ x) (r15MainWQ SL θ x)|)| ≤
        (ω n).2.1 / ((M : ℝ) + 1000) := by
  let a := (M : ℝ) + 1000
  have ha : 0 < a := by unfold a; positivity
  have hβ : Tendsto (fun n => A.β_seq (A.sub₀ (φ n))) atTop (𝓝 0) :=
    A.hβ_lim.comp (A.hsub₀_mono.tendsto_atTop.comp hφ)
  filter_upwards [hω, (A.tendsto_mainD hφ hω).eventually_ge_atTop ((8 * a) ^ 2),
    hβ.eventually (gt_mem_nhds (by positivity : 0 < 1 / (8 * a)))] with n h hD hβn r c
  have hnn := le_trans zero_le_one h.D1
  have hr : 8 * a ≤ Real.sqrt (ω n).1 :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hD)
  have h₁ : 8 * a * Real.sqrt (ω n).1 ≤ (ω n).1 :=
    (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hnn)
  have h₂ := mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by positivity)).mp hβn).le hnn
  refine (h.cell r c).angle.trans ((le_div_iff₀ ha).mpr ?_)
  unfold r15LD
  linarith only [h₁, h₂, hnn, h.trim.trans (min_le_left _ _)]

/-- Uniform error in both move comparisons tends to zero along the samples. -/
theorem tendsto_mainMoveError :
    Tendsto (fun n => 20 * r15SlopeBound (A.β_seq (A.sub₀ (φ n))) A.a_ref (ω n).1)
      atTop (𝓝 0) := by
  have hD := A.tendsto_mainD hφ hω
  have hLD : Tendsto (fun n => r15LD (A.β_seq (A.sub₀ (φ n))) (ω n).1) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.comp hD)
    exact hω.mono fun _ h => le_add_of_nonneg_right
      (mul_nonneg (A.hβ_pos _).le (le_trans zero_le_one h.D1))
  have hγ : 0 < armPropEps ((2 - (1 + 1 / A.a_ref)) / 4) := by
    linarith only [A.hβ_pos (A.sub₀ 0), A.hβ_arm 0]
  have h₁ := main_exp_decay hLD (by norm_num : (0 : ℝ) < 1 / 2)
  have h₂ := main_exp_decay ((tendsto_div_const_atTop_of_pos
    (by norm_num : (0 : ℝ) < 512)).mpr hD) hγ
  have h₃ := main_exp_decay hD (by norm_num : (0 : ℝ) < 1 / 2000)
  simpa only [r15SlopeBound, add_zero, mul_zero] using ((h₁.add h₂).add h₃).const_mul 20

/-- The row displacement has the scaled column-coordinate limit, uniformly in
the choice of row. -/
theorem tendsto_mainTMove (r c : ∀ n, Fin (φ n + 2)) {scale z z₀ : ℝ}
    (hs : Tendsto (fun n => r15OffsetC (ω n).1 (ω n).2.1) atTop (𝓝 scale))
    (hz : Tendsto (fun n => A.mainZT (ω n) (c n)) atTop (𝓝 z))
    (hz₀ : Tendsto (fun n => A.mainZT (ω n) 0) atTop (𝓝 z₀)) :
    Tendsto (fun n => A.mainTMove (ω n) (r n) (c n)) atTop (𝓝 (scale * (z - z₀))) := by
  refine (hs.mul (hz.sub hz₀)).congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (A.tendsto_mainMoveError hφ hω))
  filter_upwards [hω] with n h
  rw [dist_comm, Real.dist_eq]
  exact h.t_approx (r n) (c n)

/-- The rounded column displacement has the scaled row-coordinate limit,
uniformly in the choice of column. -/
theorem tendsto_mainSMove (r c : ∀ n, Fin (φ n + 2)) {scale z z₀ : ℝ}
    (hs : Tendsto (fun n => r15OffsetC (ω n).1 (ω n).2.1) atTop (𝓝 scale))
    (hz : Tendsto (fun n => A.mainZS (ω n) (r n)) atTop (𝓝 z))
    (hz₀ : Tendsto (fun n => A.mainZS (ω n) 0) atTop (𝓝 z₀)) :
    Tendsto (fun n => A.mainSMove (ω n) (r n) (c n)) atTop (𝓝 (scale * (z - z₀))) := by
  refine (hs.mul (hz.sub hz₀)).congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (A.tendsto_mainMoveError hφ hω))
  filter_upwards [hω] with n h
  rw [dist_comm, Real.dist_eq]
  exact h.s_approx (r n) (c n)

end Limits

end AsymptoticMainArraySeq

end

end SmallParameterStandardMap.TwoPeak.R18
