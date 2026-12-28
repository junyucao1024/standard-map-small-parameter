module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b9_ColumnOuter
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b8i_ColumnInner
public import SmallParameterStandardMap.Convergence.R22.Step6a3c4_AnchorRegular

@[expose] public section

/-!
# R22 Step 6a2c2b2b. Entry exterior matching in corrected column coordinates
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


variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}
 {K m n : ℕ} {B : ℝ}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {E : AnchorExtZData T deg M_idx ω idx false anc K}

namespace ColWindow

/-- The identities that must hold in a real interval at the corrected sample. -/
def LocalIdentities (E : AnchorExtZData T deg M_idx ω idx false anc K)
    (w : At T ω idx m n B) (p : ℝ × ℝ) (s : ℝ) : Prop :=
  let s₀ := T.s_move n m (idx+1) ω
  let q := correctionLine p (colPeakVel T ω idx n) s₀ s
  let D := T.D_band n ω
  let x := T.x_off n ω
  let o := T.extQ_x n 0 (idx+1) ω
  let o' := T.extQ_x n m (idx+1) ω
  let a := T.extQ_X n 0 (idx+1) ω
  let j := chartIndex o (!T.pOnLeft) o'
  |s| < 4 ∧ norm2 q ≤ Real.exp (-24*D) ∧ ofReal2 q ∈ domain D ∧
  w.displacement q o' = E.u_ext_Z n j s - E.u_ext_Z n j s₀ + w.displacement p o' ∧
  ofReal2 (valleyCoord T ω n m (idx+1)) +
    (Real.exp x:ℂ) • matAppComplex (valleyU T ω n)⁻¹ (w.displacement q 0) =
      anc.Y_arc n s ∧
  (∀ i ∈ dates o o', (w.differential q i).det = 1) ∧
  E.M_tr_Z n j s = w.differential q o * (w.differential q o')⁻¹ ∧
  (∀ v, anc.L_ao n s v = matAppComplex (w.differential q o * (w.differential q a)⁻¹) v) ∧
  (∀ v, anc.T_az n s v = matAppComplex (w.differential q 0 * (w.differential q a)⁻¹) v)

/-- Local corrected coordinates on a single column. -/
structure Level (E : AnchorExtZData T deg M_idx ω idx false anc K) (m n : ℕ) (B : ℝ) where
  w : At T ω idx m n B
  p : ℝ × ℝ
  δ : ℝ
  pos : 0 < δ
  small : norm2 p ≤ B * Real.exp (-196*T.D_band n ω)
  peak : let c := idx+1
    let J := T.dateQ n 0 c ω
    LiftMatch F (ks (T.sub n)) (T.mainOrb n 0 c ω J) (T.mainOrb n m c ω J)
      ((T.s_move n m c ω:ℂ) • ofReal2 (colPeakVel T ω idx n)) (ofReal2 p)
  base : let c := idx+1
    let o := T.extQ_x n 0 c ω
    LiftMatch F (ks (T.sub n)) (T.mainOrb n 0 c ω o) (T.mainOrb n m c ω o)
      (E.u_ext_Z n 0 (T.s_move n m c ω)) (w.displacement p o)
  nearby : let s₀ := T.s_move n m (idx+1) ω
    ∀ s ∈ Ioo (s₀-δ) (s₀+δ), LocalIdentities E w p s

lemma correction_small {D : ℝ} (hD : 100 ≤ D) (hB : B ≤ D)
    {p : ℝ × ℝ} (hp : norm2 p ≤ B*Real.exp (-196*D)) :
    norm2 p < Real.exp (-24*D) := by
  have hc : B < Real.exp (172*D) := by linarith only [hB,hD,Real.add_one_le_exp (172*D)]
  have hu := hp.trans_lt (mul_lt_mul_of_pos_right hc (Real.exp_pos _))
  rwa [← Real.exp_add,show 172*D + -196*D = -24*D by ring] at hu

lemma correction_small_near {D : ℝ} {p v : ℝ × ℝ}
    (hp : norm2 p < Real.exp (-24*D)) {s₀ : ℝ} (hs₀ : |s₀| < 3) :
    ∀ᶠ s : ℝ in 𝓝 s₀, |s| ≤ 7/2 ∧ norm2 (correctionLine p v s₀ s) < Real.exp (-24*D) := by
  have hc : Continuous norm2 := by unfold norm2 normSq2; fun_prop
  have h := (hc.tendsto _).comp (correctionLine_tendsto p v s₀)
  exact ((continuous_abs.continuousAt (x := s₀)).eventually
    (Iic_mem_nhds (show |s₀| < 7/2 by linarith))).and (h.eventually (gt_mem_nhds hp))

private lemma shifted_lift {o' : ℤ} {j : ℤ}
    (w : At T ω idx m n B) {p v : ℝ × ℝ} {s₀ : ℝ}
    (hp : norm2 p < Real.exp (-24*T.D_band n ω)) (hs₀ : |s₀| < 3)
    (hu : DifferentiableOn ℂ (E.u_ext_Z n j) (ball (0:ℂ) (9/2)))
    (hr : ∀ s : ℝ, |s| < 9/2 → realPair (E.u_ext_Z n j s))
    (ho' : o' ∈ dates (T.extQ_x n 0 (idx+1) ω) (T.extQ_x n m (idx+1) ω))
    (hm : ∀ᶠ s : ℝ in 𝓝 s₀, LiftMatch F (ks (T.sub n)) (T.mainOrb n 0 (idx+1) ω o')
        (T.mainOrb n m (idx+1) ω o') (E.u_ext_Z n j s) (w.displacement (correctionLine p v s₀ s) o')) :
    ∀ᶠ s : ℝ in 𝓝 s₀, w.displacement (correctionLine p v s₀ s) o' =
      E.u_ext_Z n j s - E.u_ext_Z n j s₀ + w.displacement p o' := by
  have h₁ : ContinuousAt (fun s : ℝ => E.u_ext_Z n j s) s₀ :=
    (hu.differentiableAt (isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball] using (show |s₀| < 9/2 by linarith) :
        (s₀:ℂ) ∈ ball (0:ℂ) (9/2)))).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have h₂ : ContinuousAt (fun s : ℝ => w.displacement (correctionLine p v s₀ s) o') s₀ := by
    have hc : Continuous ofReal2 := by unfold ofReal2; fun_prop
    unfold ContinuousAt
    change Tendsto _ _ (𝓝 (w.displacement (correctionLine p v s₀ s₀) o'))
    rw [correctionLine_self]
    exact (w.differentiableAt hp.le ho').continuousAt.tendsto.comp
      ((hc.tendsto p).comp (correctionLine_tendsto p v s₀))
  have h := lift_eq_near (F := F) (k := ks (T.sub n)) (z₀ := T.mainOrb n 0 (idx+1) ω o')
    (z := T.mainOrb n m (idx+1) ω o') h₁ h₂ (by
      filter_upwards [hm,correction_small_near (v := v) hp hs₀] with s h₃ h₄
      exact ⟨h₃,hr s (by linarith [h₄.1]),w.real h₄.2.le ho'⟩)
  rwa [correctionLine_self] at h

lemma valley_velocity_real (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (anc : AnchorArcData T deg M_idx ω idx false) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ 7/2 → realPair (anc.Z_in n s) := by
  filter_upwards [anchor_N_Z_regular T hω deg hi anc, anc.hmain_ev] with n h h' s hs
  exact (h.2.2 s (by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
                     linarith only [hs,h'.1])).1


private lemma small_at_valley {w : At T ω idx m n B} {p : ℝ × ℝ}
    (hp : norm2 p ≤ Real.exp (-24 * T.D_band n ω)) : norm2C (w.displacement p 0) < 1/8 := by
  refine (w.small hp w.hz).trans_lt ?_
  rw [neg_mul,Real.exp_neg,one_div,inv_lt_inv₀ (by positivity) (by norm_num)]
  linarith only [w.large,Real.add_one_le_exp (15*T.D_band n ω)]

set_option maxHeartbeats 1400000 in
theorem level_ev
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (hm₁ : 1 ≤ m) (hm : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K) (anc : AnchorArcData T deg M_idx ω idx false)
    (E : AnchorExtZData T deg M_idx ω idx false anc K) :
    ∀ᶠ n in atTop, Nonempty (Level E m n hω.array_laws.choose) := by
  obtain ⟨M₀,C₁,hR'⟩ := eventually_liftRules F hSplit hC hks_pos hks_lim hDp hDm
  have hR : ∀ᶠ n in atTop, LiftRules F (ks (T.sub n)) M₀ C₁ :=
    T.strictMono_sub.tendsto_atTop.eventually hR'
  obtain ⟨_,N,_,_,hlaw⟩ := hω.array_laws.choose_spec
  have hparam := ((hω.moves _ hm _ hi).1 hm₁).abs.eventually (gt_mem_nhds (col_position_lt hω _))
  have hu := (eventually_all_finset (Finset.Icc (-(K:ℤ)) (K:ℤ))).mpr fun j hj =>
    E.hu_ev j (abs_le.mpr (Finset.mem_Icc.mp hj))
  filter_upwards [eventually_ge_atTop N,hR,ready_ev hω hi hm,correction_ev hω hi hm,
    outer_ev hSplit hC hω hi hm hK anc E hR,column_inner hω hi hm anc hR,
    valley_small hω (Nat.zero_le _) hi,valley_small hω hm hi,valley_velocity_real hω hi anc,
    hparam,hu] with n hn R hw hp hout hin h₀ h₁ hZ hs₀ hu'
  obtain ⟨w⟩ := hw
  obtain ⟨p,hp,hpeak⟩ := hp
  let c := idx+1
  let k := ks (T.sub n)
  let D := T.D_band n ω
  let s₀ := T.s_move n m c ω
  let v := colPeakVel T ω idx n
  let q := correctionLine p v s₀
  let o := T.extQ_x n 0 c ω
  let o' := T.extQ_x n m c ω
  let j := chartIndex o (!T.pOnLeft) o'
  let orb₀ := T.mainOrb n 0 c ω
  let orb := T.mainOrb n m c ω
  have hz := (hlaw n hn).2.2.2.2.2.2.2.2.2 m hm c hi
  have hj : |j| ≤ (K:ℤ) := chartIndex_shift_le (hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (Int.ofNat_le.mpr hK))
  have hu'' := hu' j (Finset.mem_Icc.mpr (abs_le.mp hj))
  have hq₀ := correction_small w.large w.b_le hp
  have hq : ∀ᶠ s : ℝ in 𝓝 s₀, |s| ≤ 7/2 ∧ norm2 (q s) < Real.exp (-24*D) :=
    correction_small_near hq₀ hs₀
  have hmatch : ∀ᶠ s : ℝ in 𝓝 s₀,
      LiftMatch F k (orb₀ o') (orb o') (E.u_ext_Z n j s) (w.displacement (q s) o') := by
    filter_upwards [hq] with s hs
    exact (hout w s hs.1 (q s) hs.2.le (correctionLine_lift hpeak s)).2.1
  have hdisp := shifted_lift w hq₀ hs₀ hu''.1 hu''.2.2 w.ho' hmatch
  have hnear : ∀ᶠ s : ℝ in 𝓝 s₀, LocalIdentities E w p s := by
    filter_upwards [hq,hdisp] with s hs hds
    have he := correctionLine_lift hpeak s
    have houter := hout w s hs.1 (q s) hs.2.le he
    have hinner := hin w.disk w.hrad w.ha s hs.1 (q s) hs.2 he
    refine ⟨by linarith only [hs.1],hs.2.le,w.mem hs.2.le,hds,?_,w.det_one R hz.1 hs.2.le,
      houter.2.2.1,houter.2.2.2,hinner.2.2⟩
    rw [anc.hY_def]
    exact valley_position h₀ h₁ (hZ s hs.1) (w.real hs.2.le w.hz)
      hinner.2.1 (small_at_valley (w := w) hs.2.le) hinner.1
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨⟨w,p,δ,hδ,hp,hpeak,(hout w s₀ (by linarith only [hs₀]) p hq₀.le hpeak).1,?_⟩⟩
  dsimp only
  intro s hs
  exact hball (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    change s ∈ Ioo (s₀-δ) (s₀+δ) at hs
    exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩)


/-- The four unrestricted sequences needed in the public witness. The
mathematical assertions about them hold on the eventual set of good levels. -/
structure MapData where
  Φ : ℤ → ℂ × ℂ → ℂ × ℂ
  DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  p : ℝ × ℝ
  δ : ℝ

instance : Nonempty MapData := ⟨⟨fun _ => id,fun _ _ => 1,0,1⟩⟩

def Level.maps (d : Level E m n B) : MapData :=
  ⟨d.w.disk.Φ_Q,d.w.disk.DΦ_Q,d.p,d.δ⟩

lemma choose_maps (h : ∀ᶠ n in atTop, Nonempty (Level E m n B)) :
    ∃ g : ℕ → MapData, ∀ᶠ n in atTop, ∃ d : Level E m n B, g n = d.maps := by
  refine choose_eventual (p := fun n z => ∃ d : Level E m n B, z = d.maps) ?_
  filter_upwards [h] with n hn
  obtain ⟨d⟩ := hn
  exact ⟨d.maps,d,rfl⟩

lemma map_base_small (hω : GoodTwoPeakOmega T D_exc M_idx ω) (g : ℕ → MapData)
    (hg : ∀ᶠ n in atTop, ∃ d : Level E m n B, g n = d.maps) :
    Tendsto (fun n => rePair ((g n).Φ (T.extQ_x n 0 (idx+1) ω) (ofReal2 (g n).p))) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp
    (hω.D_top.const_mul_atTop_of_neg (show (-187 : ℝ) < 0 by norm_num))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hg] with n hn
  obtain ⟨d,he⟩ := hn
  rw [he]
  have h := (d.w.disk.hΦ_196 d.p d.small _ d.w.ho).1
  apply le_trans _ h
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor <;> rw [← Real.sqrt_sq_eq_abs] <;> apply Real.sqrt_le_sqrt <;>
    simp only [Level.maps,rePair,ofReal2,normSq2] <;>
    first | exact le_add_of_nonneg_right (sq_nonneg _) | exact le_add_of_nonneg_left (sq_nonneg _)

lemma map_fast_state (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (hm₁ : 1 ≤ m) (hm : m ≤ M_idx)
    (g : ℕ → MapData) (hg : ∀ᶠ n in atTop, ∃ d : Level E m n B, g n = d.maps) :
    EntryFastState anc (fun n => T.mainOrb n m (idx+1) ω (anc.EA.S.o_ext n))
      (T.s_pos (m-1) ω) := by
  refine entry_fast_state hSplit E ((hω.moves m hm _ hi).1 hm₁) (col_position_lt hω _)
    (map_base_small hω g hg) ?_
  filter_upwards [hg] with n hn
  obtain ⟨d,he⟩ := hn
  rw [he,anc.hEA_orb,anc.hEA_o]
  exact d.base

end ColWindow

open ColWindow

set_option maxHeartbeats 1200000 in
/-- The corrected column entry has exact lifts at the peak as well as the
analytic identities on an open interval at the sample. -/
theorem build_column_entry
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (hm₁ : 1 ≤ m) (hm : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K) (anc : AnchorArcData T deg M_idx ω idx false)
    (E : AnchorExtZData T deg M_idx ω idx false anc K) :
    ∃ em : EntryExteriorMatch T deg M_idx ω idx false anc K E m, colPeakMatch em := by
  obtain ⟨g,hg⟩ := choose_maps
    (level_ev hSplit hC hks_pos hks_lim hDp hDm hω hi hm₁ hm hK anc E)
  have h := map_fast_state hSplit hω hi hm₁ hm g hg
  obtain ⟨_,N,hB,_,hlaw⟩ := hω.array_laws.choose_spec
  refine ⟨{ hsh_0 := h.sheet, hs_0 := h.action, hq_0 := h.angleQ, hp_0 := h.angleP
            hP_exact := fun h => by cases h
            C_Q := hω.array_laws.choose
            hCQ1 := hB
            Φ_Q := fun n => (g n).Φ
            DΦ_Q := fun n => (g n).DΦ
            p₀_Q := fun n => (g n).p
            δ_Q := fun n => (g n).δ
            hQ_exact := ?_ },?_⟩
  · intro _
    filter_upwards [eventually_ge_atTop N,hg] with n hn hn'
    obtain ⟨d,he⟩ := hn'
    have hL := (hlaw n hn).2.2.2.2.2.2.2.2.2
    have hJ := (hL m hm _ hi).2.1.trans (hL 0 (Nat.zero_le _) _ hi).2.1.symm
    dsimp only
    rw [he,hJ,anc.hEA_fwd]
    exact ⟨d.w.hJ,d.w.ha,d.w.ho,d.w.ho',d.w.hz,d.w.hrad,d.w.disk.hΦ_id,
      d.w.disk.hΦ_reg,d.w.disk.hΦ_step,d.w.disk.hΦ_196,d.w.disk.hΦ_24,d.small,d.pos,d.nearby⟩
  filter_upwards [hg] with n hn
  obtain ⟨d,he⟩ := hn
  dsimp only
  rw [he]
  exact d.peak

end

end SmallParameterStandardMap.R22.Step6
