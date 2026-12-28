module

public import SmallParameterStandardMap.Rigidity.R11.Step4b2_InterpolationEstimates
public import SmallParameterStandardMap.Rigidity.R11.Bidisk.Prepared
public import SmallParameterStandardMap.Rigidity.R11.JointAnalytic
public import SmallParameterStandardMap.Rigidity.R11.Step3a2_AnalyticBaseDiff
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# A holomorphic limit with positive-measure agreement

On the fixed closed inner bidisk the interpolants form a uniformly convergent
sequence. Separate holomorphy passes to the limit. A positive-measure set of
compatible crossings lies on good rows at infinitely many scales of the grid,
so the limit agrees there with the prescribed data.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open ArcCharts


namespace ArcCharts.Prepared

variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {r C M D K N : ℝ}
    {P : Prepared E Θ r C M}

def Approximations (P : Prepared E Θ r C M) (D K : ℝ) :=
  ∀ n : ℕ, P.Approximation D K (n+1)

/-- All grid sizes can be realized at the same scale with one exponential bound. -/
theorem eventually_approximations (hN : 3 ≤ N) (hD : 1 ≤ D) (hs : GridSupply D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, SmallScale r N D K ∧
      ∀ {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {C M : ℝ} (P : Prepared E Θ r C M),
        C ≤ N → M ≤ N → Nonempty (P.Approximations D K) := by
  obtain ⟨K,hK,h⟩ := Bidisk.interpolate_prepared (by linarith : 1 ≤ N) hD
  refine ⟨K,hK,?_⟩
  filter_upwards [h,SmallScale.eventually_small hN hD hK] with r hr hsmall
  refine ⟨hsmall,?_⟩
  intro E Θ C M P hC hM
  have hex : ∀ n : ℕ, Nonempty (P.Approximation D K (n+1)) := by
    intro n
    obtain ⟨W⟩ := P.exists_grid hs (show 1 ≤ n+1 by omega)
    obtain ⟨L,hL,_,hH,hbound⟩ := hr P hC hM (show 1 ≤ 2*(n+1) by omega) W.sizeA W.sizeB
      W.subA W.subB W.sepA W.sepB W.cross
    exact ⟨⟨W,L,hL,hH,hbound⟩⟩
  exact ⟨fun n => Classical.choice (hex n)⟩

namespace Approximations

variable (L : P.Approximations D K)

private lemma summable_rate (B : ℝ) : Summable fun n : ℕ => B * (1/2:ℝ)^(n+1) := by
  exact ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))).mul_left _

/-- The limit function, given by telescoping relative to the first interpolant. -/
def limit (z : ℂ × ℂ) : ℂ × ℂ :=
  (∑' n : ℕ, ((L (n+1)).f z - (L n).f z)) + (L 0).f z

lemma uniform (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M) :
    TendstoUniformlyOn (fun n => (L n).f) L.limit atTop (closedBall 0 (N*r)) := by
  have hsum := tendstoUniformlyOn_tsum_nat
    (f := fun n z => (L (n+1)).f z - (L n).f z) (s := closedBall 0 (N*r))
    (summable_rate (2*(1+M)+(K^2+1))) (fun n z hz => by
      have h := mem_closedBall_zero_iff.mp hz
      exact (L n).compare (L (n+1)) (by omega) hs S hC hM
        ((norm_fst_le z).trans h) ((norm_snd_le z).trans h))
  have hbase : TendstoUniformlyOn (fun _ : ℕ => (L 0).f) (L 0).f atTop (closedBall 0 (N*r)) :=
    Metric.tendstoUniformlyOn_iff.mpr (fun _ hε => Eventually.of_forall fun _ _ _ => by simpa)
  refine (hsum.add hbase).congr (Eventually.of_forall fun n z _ => ?_)
  change (∑ i ∈ Finset.range n, ((L (i+1)).f z - (L i).f z)) + (L 0).f z = (L n).f z
  rw [Finset.sum_range_sub (fun i => (L i).f z),sub_add_cancel]

private lemma inner_sub (S : SmallScale r N D K) :
    closedBall (0 : ℂ × ℂ) (N*r) ⊆ ball 0 1 :=
  closedBall_subset_ball (S.inner_lt.trans S.sqrt_lt)

lemma continuous (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M) :
    ContinuousOn L.limit (closedBall 0 (N*r)) :=
  (L.uniform hs S hC hM).continuousOn (Frequently.of_forall fun n =>
    ((L n).diff.continuousOn.mono (inner_sub S)))

/-- Holomorphy of the limit along every analytic disk in the inner bidisk. -/
lemma diff_along (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M)
    {g : ℂ → ℂ × ℂ} (hd : DifferentiableOn ℂ g (ball 0 (N*r)))
    (hmap : MapsTo g (ball 0 (N*r)) (closedBall 0 (N*r))) :
    DifferentiableOn ℂ (L.limit ∘ g) (ball 0 (N*r)) :=
  (((L.uniform hs S hC hM).comp g).mono hmap).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (L n).diff.comp hd (hmap.mono_right (inner_sub S))) isOpen_ball

lemma diff_fst (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M)
    (y : ℂ) (hy : ‖y‖ < N*r) :
    DifferentiableOn ℂ (fun x => L.limit (x,y)) (ball 0 (N*r)) := by
  refine L.diff_along hs S hC hM (g := fun x => (x,y))
    (differentiableOn_id.prodMk (differentiableOn_const _)) ?_
  intro x hx
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  exact max_le (mem_ball_zero_iff.mp hx).le hy.le

lemma diff_snd (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M)
    (x : ℂ) (hx : ‖x‖ < N*r) :
    DifferentiableOn ℂ (fun y => L.limit (x,y)) (ball 0 (N*r)) := by
  refine L.diff_along hs S hC hM (g := fun y => (x,y))
    ((differentiableOn_const _).prodMk differentiableOn_id) ?_
  intro y hy
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  exact max_le hx.le (mem_ball_zero_iff.mp hy).le

/-- Infinitely many good rows suffice, since the entire sequence converges. -/
lemma value_at_cross (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M)
    (p : ℝ × ℝ) (hp : p ∈ P.K) (hfreq : ∃ᶠ n in atTop, p.1 ∈ (L n).grid.U) :
    L.limit (toC2 (P.cross p)) = toC2 (Θ (P.T (P.cross p))) := by
  have hm : toC2 (P.cross p) ∈ closedBall (0 : ℂ × ℂ) (N*r) := by
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact max_le (P.cross_fst_le S hp) (P.cross_snd_le S hp)
  have hv := (L.uniform hs S hC hM).tendsto_at hm
  have hu := (summable_rate (1+M)).tendsto_atTop_zero
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto_of_frequently
    (hv.sub (tendsto_const_nhds (x := toC2 (Θ (P.T (P.cross p)))))).norm hu ?_))
  refine hfreq.mono fun n hn => ?_
  have hb := (L n).row_decay S hC hM hn (P.cross_snd_le S hp)
  rw [P.eq_g _ (P.sub hp),P.eq_u _ hp] at hb
  exact hb

lemma agreement (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M) :
    ∃ W : Set (ℝ × ℝ), IsCompact W ∧ 0 < volume W ∧ W ⊆ P.K ∧
      ∀ p ∈ W, L.limit (toC2 (P.cross p)) = toC2 (Θ (P.T (P.cross p))) := by
  obtain ⟨V,hm,hv,hsub,hfreq⟩ := P.frequently_compatible (fun n => (L n).grid.U)
    (fun n => (L n).grid.meas) (fun n => (L n).grid.loss)
  obtain ⟨W,hw,hk,hpos⟩ := hm.exists_lt_isCompact hv
  exact ⟨W,hk,hpos,hw.trans hsub,fun p hp =>
    L.value_at_cross hs S hC hM p (hsub (hw hp)) (hfreq p (hw hp))⟩


lemma analytic (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M) :
    AnalyticOnNhd ℝ (fun z => re2 (L.limit (toC2 z))) (ball 0 (N*r)) := by
  have hc := L.continuous hs S hC hM
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  exact analyticOnNhd_real_of_bidisk_C2 S.inner_pos
    (fun z hz => hB z (ball_subset_closedBall hz)) (hc.mono ball_subset_closedBall)
    (L.diff_fst hs S hC hM) (L.diff_snd hs S hC hM)

end Approximations

/-- A finite-dimensional affine equivalence in its linear-plus-constant form. -/
private lemma frame_eq (T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ) :
    T x = T.linear.toContinuousLinearEquiv x + T 0 := by
  have h := T.map_vadd 0 x
  change T (x + 0) = T.linear x + T 0 at h
  rw [add_zero] at h
  exact h

private lemma frame_analytic (T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ) :
    AnalyticAt ℝ T x := by
  have hfun : ⇑T = (⇑T.linear.toContinuousLinearEquiv + fun _ => T 0) := funext (frame_eq T)
  rw [hfun]
  exact (T.linear.toContinuousLinearEquiv.analyticAt _).add analyticAt_const

private lemma frame_null (T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) {X : Set (ℝ × ℝ)}
    (hX : volume X = 0) : volume (T '' X) = 0 := by
  let A := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
  have h : LipschitzWith ‖A‖₊ T := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [frame_eq T x,frame_eq T y,dist_add_right]
    exact A.lipschitzWith.dist_le_mul x y
  exact volume_image_eq_zero_of_lipschitzOn h.lipschitzOnWith hX

variable (P)

/-- Undoing both the crossing parametrization and the affine coordinate
change preserves positive area. -/
lemma positive_image (hr : 0 < r) {W : Set (ℝ × ℝ)} (hW : W ⊆ P.K)
    (hp : 0 < volume W) : 0 < volume (P.T '' (P.cross '' W)) := by
  refine pos_iff_ne_zero.mpr fun he => hp.ne' ?_
  have hnull : volume (P.cross '' W) = 0 := by
    have h := frame_null P.T.symm he
    refine measure_mono_null ?_ h
    exact fun x hx => ⟨P.T x,mem_image_of_mem P.T hx,P.T.symm_apply_apply x⟩
  have hl : ∀ z ∈ W, ∀ z' ∈ W, r / 4 * ‖z' - z‖ ≤ ‖P.cross z' - P.cross z‖ :=
    fun z hz z' hz' => P.lower z' (P.sub (hW hz')) z (P.sub (hW hz))
  refine measure_mono_null ?_
    (volume_preimage_eq_zero_of_bilipschitzOn (by positivity) hl hnull)
  exact fun z hz => ⟨hz,mem_image_of_mem P.cross hz⟩

lemma compact_image (hr : 0 < r) {W : Set (ℝ × ℝ)} (hW : W ⊆ P.K)
    (hk : IsCompact W) : IsCompact (P.T '' (P.cross '' W)) := by
  have hl : LipschitzOnWith ⟨4*r,by positivity⟩ P.cross W := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact P.upper x (P.sub (hW hx)) y (P.sub (hW hy))
  exact (hk.image_of_continuousOn hl.continuousOn).image P.T.continuous_of_finiteDimensional

end ArcCharts.Prepared

/-- An analytic representative on a neighborhood of a compact positive-area
piece of the original set. -/
structure AnalyticAgreement (E : Set (ℝ × ℝ)) (Θ : ℝ × ℝ → ℝ × ℝ) where
  W : Set (ℝ × ℝ)
  U : Set (ℝ × ℝ)
  Φ : ℝ × ℝ → ℝ × ℝ
  compact : IsCompact W
  pos : 0 < volume W
  sub : W ⊆ E
  op : IsOpen U
  inside : W ⊆ U
  analytic : AnalyticOnNhd ℝ Φ U
  agree : EqOn Φ Θ W

namespace ArcCharts.Prepared

variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {r C M D K N : ℝ}
    {P : Prepared E Θ r C M}

/-- Carry the interpolated map to the original coordinates. -/
theorem Approximations.analyticAgreement (L : P.Approximations D K)
    (hs : GridSupply D) (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M) :
    Nonempty (AnalyticAgreement E Θ) := by
  obtain ⟨W,hk,hp,hw,he⟩ := L.agreement hs S hC hM
  refine ⟨{
    W := P.T '' (P.cross '' W)
    U := P.T.symm ⁻¹' ball 0 (N*r)
    Φ := fun x => re2 (L.limit (toC2 (P.T.symm x)))
    compact := P.compact_image S.hr hw hk
    pos := P.positive_image S.hr hw hp
    sub := ?_
    op := isOpen_ball.preimage P.T.symm.continuous_of_finiteDimensional
    inside := ?_
    analytic := ?_
    agree := ?_
  }⟩
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact P.mem p (hw hp)
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rw [mem_preimage,P.T.symm_apply_apply,mem_ball_zero_iff]
    exact (P.small p (P.sub (hw hp))).trans_lt S.cross_lt
  · intro z hz
    exact (L.analytic hs S hC hM (P.T.symm z) hz).comp (frame_analytic P.T.symm z)
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    simp only [P.T.symm_apply_apply,he p hp,re2_toC2]

/-- The choice of radius is made after fixing all interpolation constants,
including the grid separation bound. -/
theorem analyticAgreement_of_prepared {C M : ℝ} (hnodes : Nodes.Supply)
    (hM : 0 < M) (hprep : ∀ᶠ r : ℝ in 𝓝[>] 0, Nonempty (Prepared E Θ r C M)) :
    Nonempty (AnalyticAgreement E Θ) := by
  obtain ⟨D,hD,hs⟩ := exists_gridSupply hnodes
  let N := max 3 (max C M)
  have hN : 3 ≤ N := le_max_left _ _
  have hC : C ≤ N := (le_max_left C M).trans (le_max_right _ _)
  have hM' : M ≤ N := (le_max_right C M).trans (le_max_right _ _)
  obtain ⟨K,_,h⟩ := eventually_approximations hN hD hs
  obtain ⟨r,⟨P⟩,S,hL⟩ := (hprep.and h).exists
  obtain ⟨L⟩ := hL P hC hM'
  exact L.analyticAgreement hs S hC hM.le

end ArcCharts.Prepared

end SmallParameterStandardMap.Rigidity.R11
