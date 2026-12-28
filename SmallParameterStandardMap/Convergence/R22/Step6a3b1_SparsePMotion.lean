module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1d2_NormalizedTransfer
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b6_RowMotion
public import SmallParameterStandardMap.Convergence.R22.Step6a3b2b_SparseQMotion

@[expose] public section

/-!
# R22 Step 6a3b1. Sparse motion from a P entry

The exterior and deep-arm comparisons have a common target orbit and a
common peak input. Joining them gives the exact transfer at each tiny
parameter. The outward record estimate then measures the angle against
the tiny vector at the valley.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}

open AnchorExtZData

local notation "V" => (ℂ × ℂ)


variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}

variable {anc : AnchorArcData T deg M_idx ω idx true}
  {extZ : AnchorExtZData T deg M_idx ω idx true anc K}

namespace SparseFrame

/-- A position match at both ends, and the corresponding derivative on every vector. -/
structure MatchAt (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c)
    (n : ℕ) (orb : ℤ → Torus) (t : ℝ) : Prop where
  exterior :
    let o := T.extP_x n (idx+1) c ω
    LiftMatch F (ks (T.sub n)) (T.mainOrb n (idx+1) 0 ω o) (orb o)
      (extZ.u_ext_Z n (jetShift em n) t) 0
  valley : LiftMatch F (ks (T.sub n)) (T.mainOrb n (idx+1) 0 ω 0) (orb 0) (anc.Z_in n t) 0
  transfer : ∀ w : V,
    let k := ks (T.sub n)
    let o := T.extP_x n (idx+1) c ω
    anc.T_az n t (clm2C_adj (anc.L_ao n t) (matAppComplex (extZ.M_tr_Z n (jetShift em n) t) w)) =
      matAppComplex (transferMat (F.sec k).returnDeriv orb o 0) w

variable {em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c}
  {n : ℕ} {orb : ℤ → Torus} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {t : ℝ}

private lemma shift_date (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c) (n : ℕ) :
    chartDate (T.extP_x n (idx+1) 0 ω) T.pOnLeft (jetShift em n) = T.extP_x n (idx+1) c ω := by
  have h := jetExterior_eq em n
  rw [anc.hEA_o,anc.hEA_fwd] at h
  exact h.symm

private lemma obtain_match (hcons : IsConsistentSectionOrbit F (ks (T.sub n)) orb H e)
    (hj : |jetShift em n| ≤ (K:ℤ)) (hrow : RowExactAt extZ n orb t)
    (hinner : LiftMatch F (ks (T.sub n)) (T.mainOrb n (idx+1) 0 ω 0) (orb 0) (anc.Z_in n t) 0 ∧
      ∀ w, anc.T_az n t w = matAppComplex (transferMat (F.sec (ks (T.sub n))).returnDeriv
        orb (T.extP_X n (idx+1) 0 ω) 0) w) : MatchAt em n orb t := by
  have he := hrow.1 (jetShift em n) hj
  dsimp only at he
  rw [shift_date] at he
  have hd : ∀ i, ((F.sec (ks (T.sub n))).returnDeriv (orb i)).det = 1 :=
    fun i => (hcons.2 i).2.2.2.1
  refine ⟨he.1,hinner.1,?_⟩
  intro w
  rw [he.2,qAdj_mat hrow.2,adj2_eq_inv_of_det_one (transferMat_det hd _ _),
    transferMat_inv hd,hinner.2,← matAppComplex_mul,← matAppComplex_mul,
    transferMat_comp hd,transferMat_comp hd]

lemma MatchAt.line (h : MatchAt em n orb t) (hω : GoodTwoPeakOmega T D_exc M_idx ω) :
    let k := ks (T.sub n)
    let o := T.extP_x n (idx+1) c ω
    normalized anc n t (ofReal2 (jetLine hω em n t)) =
      (Real.exp (-T.x_off n ω) : ℂ) • ofReal2 (matApp (transferMat (F.sec k).returnDeriv orb o 0)
        (mainLine hω true (idx+1) c n (jetDisp em n t))) := by
  dsimp only [normalized,jetLine]
  rw [← matAppComplex_ofReal2,h.transfer,matAppComplex_ofReal2]
  rfl

private lemma main_line_zero (h : MatchAt em n (T.mainOrb n (idx+1) c ω) (jetParam em n))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hcons : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n (idx+1) c ω)
      (T.mainH n (idx+1) c ω) (T.mainVec n (idx+1) c ω)) :
    normalized anc n (jetParam em n) (ofReal2 (jetLine hω em n (jetParam em n))) =
      (Real.exp (-(jetHeight em n)) : ℂ) • ofReal2 (T.mainVec n (idx+1) c ω 0) := by
  have hv : jetDisp em n (jetParam em n) = 0 := by simp [jetDisp,rePair]
  rw [h.line hω,hv,mainLine_zero]
  let o := T.extP_x n (idx+1) c ω
  let H := T.mainH n (idx+1) c ω
  let v := T.mainVec n (idx+1) c ω 0
  let x := T.x_off n ω
  have hM := transferMat_e_eq hcons o 0
  rw [hcons.1,zero_sub] at hM
  change (Real.exp (-x):ℂ) • ofReal2 (matApp _ (T.mainVec n (idx+1) c ω o)) =
    (Real.exp (-(H o + x)):ℂ) • ofReal2 v
  rw [hM,show -(H o+x) = -x + -(H o) by ring,Real.exp_add,Complex.ofReal_mul,mul_smul]
  congr 1
  ext <;> simp [ofReal2,v,H]

/-- Exact entry and tiny evaluations at the common row parameter. -/
structure Matches (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c) (n : ℕ) : Prop where
  start : MatchAt em n (T.mainOrb n (idx+1) c ω) (jetParam em n)
  tiny : ∀ l : Fin 216, MatchAt em n (T.tinyOrbP n (idx+1) c l ω)
    (jetParam em n + (valleyAlpha T ω n (idx+1) c)⁻¹ * T.tinyParam n (idx+1) c l ω)

private lemma twice_shift {o o' o'' : ℤ} {m : ℕ}
    (h₁ : |o' - o| ≤ (m:ℤ)) (h₂ : |o'' - o'| ≤ (m:ℤ)) :
    |o'' - o| ≤ ((2*m:ℕ):ℤ) := by
  have := abs_le.mp h₁
  have := abs_le.mp h₂
  exact abs_le.mpr ⟨by omega, by omega⟩


set_option maxHeartbeats 1000000 in
/-- Use the same polynomial step bound for the entry and all its tiny matches. -/
theorem eventually_matches
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx) (hc : c ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c) :
    ∀ᶠ n in atTop, ∀ {M₀ C₁ R : ℝ}, LiftRules F (ks (T.sub n)) M₀ C₁ →
      SparseShiftAt T ω n (idx+1) c R → R ≤ 1/8 → Matches em n := by
  obtain ⟨_,n₀,hB,_,hlaw⟩ := hω.array_laws.choose_spec
  let B := hω.array_laws.choose
  let W := shiftBudget B (2*⌈B⌉₊)
  have hW : ∀ d, 0 < W d := shiftBudget_pos hB _
  have hrow := eventually_row_exact_of_bound hSplit hC hks_pos hks_lim hDp hDm hω hi anc extZ W hW
  filter_upwards [eventually_ge_atTop n₀,hrow,eventually_row_inner_motion hω hi anc,
    jetEntry_bounds hω hi hc hK em,main_step_bound hω hi hc] with n hn hr hd he hm
  intro M₀ C₁ R rules hshift hR
  let r := idx+1
  let k := ks (T.sub n)
  let o := T.extP_x n r 0 ω
  let o' := T.extP_x n r c ω
  let J := T.dateP n r 0 ω
  have hrc := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hi c hc
  have hj : |jetShift em n| ≤ (K:ℤ) := he.2.2.2
  have ho : |o' - o| ≤ (⌈B⌉₊:ℤ) := hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have aux {orb : ℤ → Torus} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
      (hco : IsConsistentSectionOrbit F k orb H e)
      (hb : ∀ i, (F.sec k).stepBound (orb i) ≤ W (i-o).natAbs)
      {s : ℝ} (hs : |s| ≤ 7/2)
      (hJ : LiftMatch F k (T.mainOrb n r 0 ω J) (orb J)
        ((s:ℂ) • ofReal2 (sparsePeakVelocity T ω n r)) 0) : MatchAt em n orb s :=
    obtain_match hco hj (hr hco hb s hs hJ) (hd rules hco s hs hJ)
  constructor
  · refine aux hrc.1 ?_ (hshift.ht.le.trans (by norm_num)) hshift.start
    intro i
    exact stepBound_le_shiftBudget hB
      (ho.trans (by exact_mod_cast (show ⌈B⌉₊ ≤ 2*⌈B⌉₊ by omega))) (hm i).1
  · intro l
    have hl := hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l
    obtain ⟨hτ,hpos⟩ := hshift.tiny l
    have ht := sparseArg_real_lt hshift.ht hshift.ha hR hτ
    refine aux hl.1 ?_ ht.le hpos
    intro i
    have hshift' : |T.tinyExtP n r c l ω - o'| ≤ (⌈B⌉₊:ℤ) := hl.2.2.2.2.2.2.2.1
    have hsb := hl.2.2.2.2.2.2.2.2.2.2.2.2.1 i
    have hB₀ := zero_le_one.trans hB
    refine stepBound_le_shiftBudget hB (twice_shift ho hshift') ?_
    exact hsb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (add_nonneg zero_le_two (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (add_le_add le_rfl (min_le_left _ _)) hB₀) hB₀)

variable {hω : GoodTwoPeakOmega T D_exc M_idx ω} {R M : ℝ} {Z L : ℂ → V}

lemma AnalyticAt.zero (h : AnalyticAt hω em n R M L) (hR : 0 < R) (hm : Matches em n)
    (hcons : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n (idx+1) c ω)
      (T.mainH n (idx+1) c ω) (T.mainVec n (idx+1) c ω)) :
    L 0 = (Real.exp (-(jetHeight em n)) : ℂ) • ofReal2 (T.mainVec n (idx+1) c ω 0) := by
  have h₀ := h.eq 0 (by simpa using hR)
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at h₀
  exact h₀.trans (main_line_zero hm.start hω hcons)

lemma AnalyticAt.tiny_exterior (h : AnalyticAt hω em n R M L) (hm : Matches em n)
    (hZ : SparseValleyAt T ω n (idx+1) c R Z) (l : Fin 216) :
    let k := ks (T.sub n)
    let x := T.x_off n ω
    let r := idx + 1
    let o := T.extP_x n r c ω
    let τ := T.tinyParam n r c l ω
    let orb := T.tinyOrbP n r c l ω
    ∃ ζ : ℝ × ℝ,
      LiftMatch F k (T.mainOrb n r c ω o) (orb o) (ofReal2 ζ) 0 ∧
      norm2 ζ ≤ Real.exp (0.01 * (T.b_edge n ω - x)) * |τ| ∧
      L τ = (Real.exp (-x) : ℂ) • ofReal2
        (matApp (transferMat (F.sec k).returnDeriv orb o 0) (mainLine hω true r c n ζ)) := by
  intro k x r o τ orb
  have hτ : |τ| < R := (hZ.tiny l).1
  have ht := hm.tiny l
  have hd := h.disp τ hτ
  refine ⟨_,?_,hd.2,(h.eq τ hτ).trans (ht.line hω)⟩
  rw [hd.1]
  exact sparse_lift_sub hm.start.exterior ht.exterior

end SparseFrame

set_option maxHeartbeats 1000000 in
/-- The sparse P germ has a fixed disk and a uniform bound. The lifted valley
displacement and the transported line use precisely the same peak parameter. -/
theorem build_sparse_P
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hR23 : RegularProfilesProp)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hq_le : deg.q ≤ M_idx)
    (hi : idx < M_idx) (hc1 : 1 ≤ c) (hc : c ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c) :
    ∃ R M : ℝ, 0 < R ∧ 1 ≤ M ∧ ∀ᶠ n in atTop,
      ∃ Z L, SparsePAt hω em n R M Z L := by
  obtain ⟨R,M,hR,hR',hM,han⟩ := SparseFrame.analytic_motion hC hR23 hω hi hc hK em
  obtain ⟨M₀,C₁,hL⟩ := eventually_liftRules F hSplit hC hks_pos hks_lim hDp hDm
  have hshift := eventually_sparse_shift hSplit hC hks_pos hks_lim hDp hDm hω hq_le hi hc1 hc em hR
  have hmatch := SparseFrame.eventually_matches hSplit hC hks_pos hks_lim hDp hDm hω hi hc hK em
  refine ⟨R,M,hR,hM,?_⟩
  filter_upwards [T.strictMono_sub.tendsto_atTop.eventually hL,han,hshift,hmatch,
    eventually_sparse_valley hω hi hc1 hc anc,jetEntry_bounds hω hi hc hK em,
    eventually_sparse_tiny_det hω true hi hc] with n rules han hs hm hv he hd
  have hZ := hv rules hs hR'
  have hev := hm rules hs hR'
  obtain ⟨L,h⟩ := han hs
  have hext := h.tiny_exterior hev hZ
  refine ⟨sparseValley anc n c,L,hZ,h.diff,h.real,h.bound,h.zero hR hev he.1,h.eq,hext,?_⟩
  intro l
  obtain ⟨ζ,hζ,hb,hL⟩ := hext l
  dsimp only
  rw [hL]
  exact hd rules l ζ hζ hb

end

end SmallParameterStandardMap.R22.Step6
