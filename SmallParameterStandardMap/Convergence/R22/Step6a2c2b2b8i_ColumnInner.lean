module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c6_AnchorPeakChain
public import SmallParameterStandardMap.Convergence.R22.Step6a3d2_QPeakScalar

@[expose] public section

/-!
# R22 Step 6a2c2b2b8i. The inner segment of a column

Compare the two displacements at the common peak and propagate their lift
and Jacobian equalities to the valley. Along the anchor axis this identifies
the inner transfer with the product of the two real matrices from the
actual peak disk.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter Real
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step6.ColumnJet
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k M₀ C₁ : ℝ}

local notation "V" => ℂ × ℂ

private lemma inner_step_radius {B g : ℝ} (hg : 10 ≤ g) (hb : 2 ≤ B) (hb' : B ≤ exp g) :
    2 * exp (-4*g) < (2 * B^2)⁻¹ := by
  have hb0 : 0 < B := by linarith
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ (exp_pos _) (by positivity)]
  calc
    _ ≤ 4 * exp (g+g) := by
      rw [exp_add, ← sq]
      nlinarith only [pow_le_pow_left₀ hb0.le hb' 2]
    _ < 1 * exp (4*g) := by
      rw [one_mul, ← lt_div_iff₀ (exp_pos _), ← exp_sub]
      linarith only [hg,add_one_le_exp (4*g-(g+g))]

/-- Both displacements are deep throughout the inner segment. -/
private lemma inner_peak_match {orb orb' : ℤ → Torus} {J l u : ℤ}
    {Φ Ψ : ℤ → V → V} {U U' : Set V} {p q : V} {g : ℝ}
    (h : PeakFamily F k orb J l u U Φ) (h' : PeakFamily F k orb' J l u U' Ψ)
    (R : LiftRules F k M₀ C₁) (hJ : J ∈ Icc l u)
    (ho : ∀ i, orb i ∈ F.goodCarrier k ∧ orb (i+1) = (F.sec k).returnMap (orb i))
    (ho' : ∀ i, orb' i ∈ F.goodCarrier k ∧ orb' (i+1) = (F.sec k).returnMap (orb' i))
    (hg : 10 ≤ g)
    (hb : ∀ i ∈ Icc l u, (F.sec k).stepBound (orb i) ≤ exp g)
    (hb' : ∀ i ∈ Icc l u, (F.sec k).stepBound (orb' i) ≤ exp g)
    (hs : ∀ i ∈ Icc l u, ∀ z ∈ U, realPair z → norm2C (Φ i z) ≤ exp (-4*g))
    (hs' : ∀ i ∈ Icc l u, ∀ z ∈ U', realPair z → norm2C (Ψ i z) ≤ exp (-4*g))
    (hp : p ∈ U) (hq : q ∈ U') (hr : realPair p) (hr' : realPair q)
    (hm : LiftMatch F k (orb J) (orb' J) p q) :
    ∀ i ∈ Icc l u, LiftMatch F k (orb i) (orb' i) (Φ i p) (Ψ i q) ∧
      fderiv ℂ (Φ i) p = fderiv ℂ (Ψ i) q := by
  have hc (j : ℤ) (hj : l ≤ j) (hk : j < u) : ComparisonStep F k
      (orb j) (orb (j+1)) (orb' j) (orb' (j+1)) (Φ j p) (Φ (j+1) p) (Ψ j q) (Ψ (j+1) q) := by
    have ht := inner_step_radius hg (R.hgerm_gc _ (ho j).1).2.1 (hb j ⟨hj,hk.le⟩)
    have ht' := inner_step_radius hg (R.hgerm_gc _ (ho' j).1).2.1 (hb' j ⟨hj,hk.le⟩)
    have hsum (i) (hi : i ∈ Icc l u) : norm2C (Φ i p) + norm2C (Ψ i q) ≤ 2 * exp (-4*g) :=
      (add_le_add (hs i hi p hp hr) (hs' i hi q hq hr')).trans_eq (two_mul _).symm
    have hright (i) (hi : i ∈ Icc l u) : norm2C (Ψ i q) ≤ 2 * exp (-4*g) :=
      (le_add_of_nonneg_left (norm2C_nonneg _)).trans (hsum i hi)
    have hj' : j+1 ∈ Icc l u := ⟨by omega,hk⟩
    exact Or.inl ⟨(hsum _ ⟨hj,hk.le⟩).trans_lt ht,(hsum _ hj').trans_lt ht,
      (hright _ ⟨hj,hk.le⟩).trans_lt ht',(hright _ hj').trans_lt ht'⟩
  have he := R.mixed_match (u₁ := fun j => Φ j p) (u₂ := fun j => Ψ j q)
    hJ.1 hJ.2 ho ho' (fun j hj => h.real j hj p hp hr) (fun j hj => h'.real j hj q hq hr')
    (fun j hj hk => (h.step j hj hk p hp).2) (fun j hj hk => (h'.step j hj hk q hq).2) hc
    (by rw [h.peak _ hp,h'.peak _ hq]; exact hm)
  exact fun i hi => ⟨he.1 i hi,(peak_match h h' R hJ ho ho' hg hb hb' hs hs'
    hp hq hr hr' hm hi).1⟩

/-- Restrict the disk of the actual orbit to the inner interval. On the
small real shifts the displacement is uniformly bounded, and the real
Jacobian represents the full complex derivative. -/
private lemma inner_actual_disk {D B g : ℝ} {orb : ℤ → Torus} {J o o' a : ℤ}
    (R : LiftRules F k M₀ C₁) (ho : ∀ i, orb i ∈ F.goodCarrier k)
    (W : QDiskWitness F k D B orb J o o')
    (hg : 10 ≤ g) (hgD : g ≤ D)
    (hrad : exp (-9*D) ≤ exp (-((5*D) ^ (9/10 : ℝ))) / exp (8*D))
    (ha : a ∈ Finset.Icc (min (min o o') 0) (max (max o o') 0))
    (hJ : J ∈ Icc (min a 0) (max a 0)) :
    let U := {p : V | ‖p.1‖^2 + ‖p.2‖^2 < exp (-24*D)^2}
    let I := Icc (min a 0) (max a 0)
    PeakFamily F k orb J (min a 0) (max a 0) U W.Φ_Q ∧
    (∀ i ∈ I, ∀ z ∈ U, realPair z → norm2C (W.Φ_Q i z) ≤ exp (-4*g)) ∧
    ∀ q : ℝ × ℝ, ofReal2 q ∈ U →
      let D_re (i : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun α β => (W.DΦ_Q i (ofReal2 q) α β).re
      ∀ i ∈ I, (D_re i).det = 1 ∧ ∀ w, fderiv ℂ (W.Φ_Q i) (ofReal2 q) w = matAppComplex (D_re i) w := by
  intro U I
  let Ω := {p : V | ‖p.1‖^2 + ‖p.2‖^2 < (exp (-((5*D) ^ (9/10 : ℝ))) / exp (8*D))^2}
  have hsub : U ⊆ Ω := fun _ hz => lt_of_lt_of_le hz (pow_le_pow_left₀ (exp_pos _).le
    ((exp_le_exp.mpr (show -24*D ≤ -9*D by linarith)).trans hrad) 2)
  have hI (i) (hi : i ∈ I) : i ∈ Finset.Icc (min (min o o') 0) (max (max o o') 0) := by
    rw [Finset.mem_Icc] at ha ⊢
    change min a 0 ≤ i ∧ i ≤ max a 0 at hi
    omega
  have h : PeakFamily F k orb J (min a 0) (max a 0) U W.Φ_Q := by
    refine ⟨isOpen_eucBallC _,fun z hz => W.hΦ_id z (hsub hz),
      fun i hi => (W.hΦ_reg _ (hI _ hi)).2.1.mono hsub,?_,?_⟩
    · intro i hi z hz hr
      rw [← hr.coe]
      exact (W.hΦ_reg _ (hI _ hi)).2.2.1 _ _ (by change ofReal2 (rePair z) ∈ Ω; rw [hr.coe]; exact hsub hz)
    · intro i hi hj z hz
      have h₀ := Finset.mem_Icc.mp (hI i ⟨hi,hj.le⟩)
      have h₁ := Finset.mem_Icc.mp (hI (i+1) ⟨by omega,hj⟩)
      exact W.hΦ_step _ h₀.1 h₁.2 z (hsub hz)
  refine ⟨h,?_,?_⟩
  · intro i hi z hz hr
    have hh : norm2 (rePair z) ≤ exp (-24*D) := by
      rw [← norm2C_ofReal2,hr.coe,← sq_le_sq₀ (norm2C_nonneg _) (exp_pos _).le,norm2C_sq]
      exact le_of_lt hz
    rw [← (h.real _ hi z hz hr).coe,norm2C_ofReal2,← hr.coe]
    exact (W.hΦ_24 _ hh i (hI i hi)).1.trans (exp_le_exp.mpr (by linarith only [hg,hgD]))
  · intro q hq D_re i hi
    have hu : IsOpen Ω := isOpen_eucBallC _
    have hdet := qDisk_D_re_det_one (F := F) (k := k) (orb := orb) (Φ := W.Φ_Q)
      (DΦ := W.DΦ_Q) hu (hsub hq) (Finset.mem_Icc.mp (hI J hJ)) W.hΦ_id
      (fun j hj => (W.hΦ_reg j hj).2) W.hΦ_step
      (fun j _ _ => ⟨(R.hgerm_gc _ (ho j)).2.2.2.2.2,R.hdet _ (ho j),R.hreal _ (ho j)⟩)
    have hreg := (W.hΦ_reg i (hI i hi)).2
    exact ⟨hdet.1 i (hI i hi),(fderiv_real_im_zero_of_real_preserving hu (hsub hq) hreg.1
      (fun z hz => hreg.2.1 _ _ hz) (hreg.2.2 _ (hsub hq))).2⟩

variable {D_plus D_minus ℓ : ℝ} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx m : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}

/-- When a real shift of the actual peak agrees with a point on the
anchor axis, the valley lifts agree and the inner transfer is exact. -/
theorem column_inner (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (hm : m ≤ M_idx) (anc : AnchorArcData T deg M_idx ω idx false)
    (hR : ∀ᶠ n in atTop, LiftRules F (ks (T.sub n)) M₀ C₁) :
    ∀ᶠ n in atTop,
      let k := ks (T.sub n)
      let D := T.D_band n ω
      let c := idx+1
      let orb := T.mainOrb n m c ω
      let orb0 := T.mainOrb n 0 c ω
      let J := T.dateQ n 0 c ω
      let a := T.extQ_X n 0 c ω
      let o := T.extQ_x n 0 c ω
      let o' := T.extQ_x n m c ω
      ∀ {B : ℝ} (W : QDiskWitness F k D B orb J o o'),
        exp (-9*D) ≤ exp (-((5*D) ^ (9/10 : ℝ))) / exp (8*D) →
        a ∈ Finset.Icc (min (min o o') 0) (max (max o o') 0) →
        ∀ s : ℝ, |s| ≤ 7/2 → ∀ q : ℝ × ℝ, norm2 q < exp (-24*D) →
          LiftMatch F k (orb0 J) (orb J) ((s:ℂ) • ofReal2 (colPeakVel T ω idx n)) (ofReal2 q) →
          let D_re (i : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun α β => (W.DΦ_Q i (ofReal2 q) α β).re
          LiftMatch F k (orb0 0) (orb 0) (anc.Z_in n s) (W.Φ_Q 0 (ofReal2 q)) ∧
          norm2C (anc.Z_in n s) < 1/8 ∧
          ∀ w, anc.T_az n s w = matAppComplex (D_re 0 * (D_re a)⁻¹) w := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop n₀,peak_disks hω deg hi,PeakDisk.onAxis_ev hω hi anc hR,
    hR,anc.hmain_ev] with n hn hd haxis R hmain
  intro k D c orb orb0 J a o o' B W hrad ha s hs q hq hmatch D_re
  obtain ⟨d⟩ := hd
  let g := deg.κ * T.x_off n ω
  let p := (s:ℂ) • ofReal2 (colPeakVel T ω idx n)
  let I := Icc (min a 0) (max a 0)
  have h₀ : (0 : ℤ) ∈ I := ⟨min_le_right _ _,le_max_right _ _⟩
  have ha' : a ∈ I := ⟨min_le_left _ _,le_max_left _ _⟩
  have hJ : J ∈ I := d.date_mem
  have hs' : (s:ℂ) ∈ ball 0 (exp (deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hs,hmain.radius]
  have hp : p ∈ ball 0 d.r := d.mem hs'
  have hq' : ‖(ofReal2 q).1‖^2 + ‖(ofReal2 q).2‖^2 < exp (-24*D)^2 := by
    rw [← norm2C_sq,norm2C_ofReal2]
    exact pow_lt_pow_left₀ hq (show 0 ≤ norm2 q from sqrt_nonneg _) (by decide : 2 ≠ 0)
  have hl := (hlaw n hn).cell
  have horb₀ := (hl 0 (Nat.zero_le _) c hi).consistent
  have horb := (hl m hm c hi).consistent
  obtain ⟨_,hg,hgD,_,_,_,_,h,hsmall,hstep⟩ := d.data
  obtain ⟨h',hsmall',hfd⟩ := inner_actual_disk R (fun i => (horb.2 i).1) W hg hgD hrad ha hJ
  have he := inner_peak_match h h' R hJ (fun j => ⟨(horb₀.2 j).1,(horb₀.2 j).2.2.1⟩)
    (fun j => ⟨(horb.2 j).1,(horb.2 j).2.2.1⟩) hg (hstep 0 (Nat.zero_le _)) (hstep m hm)
    (fun i hi z hz _ => (hsmall i hi).2 z hz) hsmall' hp hq'
    (by simp [p,realPair,ofReal2]) (realPair.ofReal _) hmatch
  obtain ⟨_,hz,ht,_⟩ := haxis d s hs'
  rw [hz,ht]
  refine ⟨(he 0 h₀).1,((hsmall 0 h₀).2 p hp).trans_lt ?_,?_⟩
  · change exp (-4*g) < 1/8
    rw [neg_mul,exp_neg,← one_div,div_lt_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [hg,add_one_le_exp (4*g)]
  · intro w
    have hM := hfd q hq'
    rw [ContinuousLinearMap.comp_apply,(he 0 h₀).2,(he a ha').2,(hM 0 h₀).2,
      qAdj_mat (hM a ha').2,adj2_eq_inv_of_det_one (hM a ha').1,← matAppComplex_mul]

end

end SmallParameterStandardMap.R22.Step6
