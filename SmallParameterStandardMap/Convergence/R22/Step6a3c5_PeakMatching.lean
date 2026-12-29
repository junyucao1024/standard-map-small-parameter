module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c2_ColumnPeakDisk
public import SmallParameterStandardMap.Convergence.R22.Step6a3c3_ColumnCalculus

@[expose] public section

/-!
# R22 Step 6a3c5. Translation of the spatial derivatives between peaks

First compare the Jacobians by propagation in both directions along the
orbit segment. The comparison holds for every small common real shift of
the peaks. Differentiating along these shifts identifies the Hessians.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}

namespace ColumnJet

open Real

local notation "V" => ℂ × ℂ
local notation "Lin" => (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)

variable {k : ℝ} {orb : ℤ → Torus} {J l u : ℤ} {U : Set V} {Φ : ℤ → V → V}


variable {M₀ C₁ : ℝ} {p : V}

namespace PeakFamily

variable (h : PeakFamily F k orb J l u U Φ)
  (R : LiftRules F k M₀ C₁) (ho : ∀ i, orb i ∈ F.goodCarrier k) (hp : p ∈ U)

include h hp in
lemma fd_peak : fderiv ℂ (Φ J) p = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  have he : Φ J =ᶠ[𝓝 p] id := eventually_of_mem (h.op.mem_nhds hp) h.peak
  rw [he.fderiv_eq, fderiv_id]

include h R ho hp in
lemma fd_step {i : ℤ} (hi : l ≤ i) (hj : i < u) :
    fderiv ℂ (Φ (i+1)) p =
      (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (Φ i p)).comp (fderiv ℂ (Φ i) p) := by
  have he : Φ (i+1) =ᶠ[𝓝 p] centeredSectionLiftStep F k (orb i) ∘ Φ i :=
    eventually_of_mem (h.op.mem_nhds hp) fun z hz => (h.step i hi hj z hz).2
  rw [he.fderiv_eq]
  exact fderiv_comp _ ((R.hgerm_gc _ (ho i)).2.2.2.2.2.differentiableAt
    ((isOpen_eucBallC _).mem_nhds (h.step i hi hj p hp).1))
    ((h.diff i ⟨hi,hj.le⟩).differentiableAt (h.op.mem_nhds hp))

include h R ho hp in
lemma det (hJ : J ∈ Icc l u) {i : ℤ} (hi : i ∈ Icc l u) :
    Step3.det2C (fderiv ℂ (Φ i) p (1,0)) (fderiv ℂ (Φ i) p (0,1)) = 1 := by
  let δ (j : ℤ) := Step3.det2C (fderiv ℂ (Φ j) p (1,0)) (fderiv ℂ (Φ j) p (0,1))
  have hs (j) (hj : l ≤ j) (hk : j < u) : δ (j+1) = δ j := by
    dsimp only [δ]
    rw [h.fd_step R ho hp hj hk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      det2C_fderiv_of_cJacDet_one (R.hdet _ (ho j) _ (h.step j hj hk p hp).1)]
  change δ i = 1
  rw [mem_Icc] at hi hJ
  induction i using Int.inductionOn' (b := J) with
  | zero => simp [δ,Step3.det2C,h.fd_peak hp]
  | succ i _ ih => rw [hs i (by omega) (by omega)]; exact ih (by omega)
  | pred i _ ih => rw [← hs (i-1) (by omega) (by omega),sub_add_cancel]; exact ih (by omega)

include h R ho hp in
lemma fd_chain {a b : ℤ} (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u)
    {z : ℤ → V} (hz : ∀ i ∈ Icc a b, Φ i p = z i) :
    (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s:ℤ))))
      (z (a + (s:ℤ)))) (b-a).toNat).comp (fderiv ℂ (Φ a) p) = fderiv ℂ (Φ b) p := by
  let L := fun s : ℕ => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s:ℤ)))) (z (a + (s:ℤ)))
  have haux (n : ℕ) (hn : a + (n:ℤ) ≤ b) :
      (blockCompCLM L n).comp (fderiv ℂ (Φ a) p) = fderiv ℂ (Φ (a+n)) p := by
    induction n with
    | zero => simp [blockCompCLM]
    | succ n ih =>
      rw [blockCompCLM,ContinuousLinearMap.comp_assoc,ih (by omega),Nat.cast_succ,← add_assoc,
        h.fd_step R ho hp (by omega) (by omega),hz _ ⟨by omega,by omega⟩]
  convert haux (b-a).toNat (by omega) using 2
  rw [show a + ((b-a).toNat:ℤ) = b by omega]

end PeakFamily

private lemma twice_small {g B : ℝ} (hg : 10 ≤ g) (hb : 2 ≤ B) (hB : B ≤ exp g) :
    2 * exp (-4*g) < (2 * B^2)⁻¹ := by
  have hb0 : 0 < B := by linarith
  rw [← one_div,lt_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * exp (-4*g) * (2 * (exp g)^2) := by gcongr
    _ = 4 * exp (-(2*g)) := by
      rw [sq,← exp_add g g,show -(2*g) = -4*g+(g+g) by ring,exp_add (-4*g) (g+g)]; ring
    _ < 1 := by
      rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (2*g)]

variable {orb' : ℤ → Torus} {Ψ : ℤ → V → V} {W : Set V} {q : V} {g : ℝ}
    (h : PeakFamily F k orb J l u U Φ) (h' : PeakFamily F k orb' J l u W Ψ)
    (R : LiftRules F k M₀ C₁) (hJ : J ∈ Icc l u)
    (ho : ∀ i, orb i ∈ F.goodCarrier k ∧ orb (i+1) = (F.sec k).returnMap (orb i))
    (ho' : ∀ i, orb' i ∈ F.goodCarrier k ∧ orb' (i+1) = (F.sec k).returnMap (orb' i))
    (hg : 10 ≤ g)
    (hb : ∀ i ∈ Icc l u, (F.sec k).stepBound (orb i) ≤ exp g)
    (hb' : ∀ i ∈ Icc l u, (F.sec k).stepBound (orb' i) ≤ exp g)
    (hs : ∀ i ∈ Icc l u, ∀ p ∈ U, realPair p → norm2C (Φ i p) ≤ exp (-4*g))
    (hs' : ∀ i ∈ Icc l u, ∀ p ∈ W, realPair p → norm2C (Ψ i p) ≤ exp (-4*g))

include h h' R hJ ho ho' hg hb hb' hs hs' in
private lemma jac_match (hp : p ∈ U) (hq : q ∈ W) (hr : realPair p) (hr' : realPair q)
    (hm : LiftMatch F k (orb J) (orb' J) p q) {i : ℤ} (hi : i ∈ Icc l u) :
    fderiv ℂ (Φ i) p = fderiv ℂ (Ψ i) q := by
  have hc (j) (hj : l ≤ j) (hk : j < u) : ComparisonStep F k
      (orb j) (orb (j+1)) (orb' j) (orb' (j+1)) (Φ j p) (Φ (j+1) p) (Ψ j q) (Ψ (j+1) q) := by
    have ht := twice_small hg (R.hgerm_gc _ (ho j).1).2.1 (hb j ⟨hj,hk.le⟩)
    have ht' := twice_small hg (R.hgerm_gc _ (ho' j).1).2.1 (hb' j ⟨hj,hk.le⟩)
    have h₀ := hs j ⟨hj,hk.le⟩ p hp hr
    have h₁ := hs (j+1) ⟨by omega,hk⟩ p hp hr
    have h₂ := hs' j ⟨hj,hk.le⟩ q hq hr'
    have h₃ := hs' (j+1) ⟨by omega,hk⟩ q hq hr'
    exact Or.inl ⟨by linarith,by linarith,by linarith [exp_pos (-4*g)],by linarith [exp_pos (-4*g)]⟩
  have hh := (R.mixed_match (u₁ := fun j => Φ j p) (u₂ := fun j => Ψ j q)
    hJ.1 hJ.2 ho ho' (fun j hj => h.real j hj p hp hr) (fun j hj => h'.real j hj q hq hr')
    (fun j hj hk => (h.step j hj hk p hp).2) (fun j hj hk => (h'.step j hj hk q hq).2) hc
    (by rw [h.peak _ hp,h'.peak _ hq]; exact hm)).2
  have hd (j) (hj : l ≤ j) (hk : j < u) :
      fderiv ℂ (Φ (j+1)) p = fderiv ℂ (Ψ (j+1)) q ↔ fderiv ℂ (Φ j) p = fderiv ℂ (Ψ j) q := by
    rw [h.fd_step R (fun j => (ho j).1) hp hj hk,h'.fd_step R (fun j => (ho' j).1) hq hj hk,
      ← hh j hj hk]
    have hdet := R.hdet _ (ho j).1 _ (h.step j hj hk p hp).1
    exact ⟨clm2C_left_cancel_of_det_one (by
      rw [det2C_fderiv_of_cJacDet_one hdet]; simp [Step3.det2C]),fun e => by rw [e]⟩
  rw [mem_Icc] at hi hJ
  induction i using Int.inductionOn' (b := J) with
  | zero => rw [h.fd_peak hp,h'.fd_peak hq]
  | succ i _ ih => exact (hd i (by omega) (by omega)).mpr (ih (by omega))
  | pred i _ ih => apply (hd (i-1) (by omega) (by omega)).mp; rw [sub_add_cancel]; exact ih (by omega)

private lemma shift_diff {f : V → V} (w : V) (hf : DifferentiableAt ℂ (fderiv ℂ f) p) :
    HasDerivAt (fun t : ℝ => fderiv ℂ f (p + (t : ℂ) • w)) (fderiv ℂ (fderiv ℂ f) p w) 0 := by
  have he : HasDerivAt (fun t : ℝ => p + (t : ℂ) • w) w 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).smul_const w).const_add p
  have hf' : HasFDerivAt (fderiv ℂ f) ((fderiv ℂ (fderiv ℂ f) p).restrictScalars ℝ)
      (p + ((0:ℝ) : ℂ) • w) := by simpa using hf.hasFDerivAt.restrictScalars ℝ
  exact hf'.comp_hasDerivAt _ he

include h h' R hJ ho ho' hg hb hb' hs hs' in
lemma peak_match (hp : p ∈ U) (hq : q ∈ W) (hr : realPair p) (hr' : realPair q)
    (hm : LiftMatch F k (orb J) (orb' J) p q) {i : ℤ} (hi : i ∈ Icc l u) :
    fderiv ℂ (Φ i) p = fderiv ℂ (Ψ i) q ∧
    fderiv ℂ (fderiv ℂ (Φ i)) p = fderiv ℂ (fderiv ℂ (Ψ i)) q := by
  refine ⟨jac_match h h' R hJ ho ho' hg hb hb' hs hs' hp hq hr hr' hm hi,?_⟩
  have hu := h.op.mem_nhds hp
  have hw := h'.op.mem_nhds hq
  have hv (v : V) (hrv : realPair v) :
      fderiv ℂ (fderiv ℂ (Φ i)) p v = fderiv ℂ (fderiv ℂ (Ψ i)) q v := by
    have ht (a : V) : Tendsto (fun t : ℝ => a + (t:ℂ) • v) (𝓝 0) (𝓝 a) := by
      simpa [ContinuousAt] using (show Continuous (fun t : ℝ => a + (t:ℂ) • v) by fun_prop).continuousAt (x := 0)
    apply (shift_diff v ((diff_jac h.op (h.diff i hi)).differentiableAt hu)).unique
    apply (shift_diff v ((diff_jac h'.op (h'.diff i hi)).differentiableAt hw)).congr_of_eventuallyEq
    filter_upwards [(ht p).eventually (eventually_of_mem hu fun _ ha => ha),
      (ht q).eventually (eventually_of_mem hw fun _ ha => ha)] with t h₁ h₂
    apply jac_match h h' R hJ ho ho' hg hb hb' hs hs' h₁ h₂ _ _ _ hi
    · simp [realPair,hr.1,hr.2,hrv.1,hrv.2]
    · simp [realPair,hr'.1,hr'.2,hrv.1,hrv.2]
    · obtain ⟨hs,m,hx,hy⟩ := hm
      exact ⟨hs,m,by simp only [Prod.fst_add,Complex.add_re,← add_assoc,hx],
        by simp only [Prod.snd_add,Complex.add_re,← add_assoc,hy]⟩
  apply ContinuousLinearMap.ext
  intro v
  have he : v = v.1 • ((1,0):V) + v.2 • ((0,1):V) := by ext <;> simp
  rw [he,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    hv (1,0) (by simp [realPair]),hv (0,1) (by simp [realPair])]


variable {n : ℕ} {K m : ℕ} {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

/-- The anchor axis lies inside the spatial disk on the full parameter range. -/
lemma PeakDisk.mem (d : PeakDisk T deg M_idx ω idx n) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) (exp (deg.c_disk * T.x_off n ω))) :
    t • ofReal2 (colPeakVel T ω idx n) ∈ ball (0 : V) d.r := by
  obtain ⟨_,_,_,_,_,hr,ht',_⟩ := d.data
  exact mem_ball_zero_iff.mpr ((Step2.norm_le_norm2C _).trans_lt
    ((ht' t ht).trans (by linarith [exp_pos (-66*T.x_off n ω)])))

lemma PeakDisk.date_mem (d : PeakDisk T deg M_idx ω idx n) :
    let a := T.extQ_X n 0 (idx+1) ω
    T.dateQ n 0 (idx+1) ω ∈ Icc (min a 0) (max a 0) := by
  have h := d.data.2.2.2.1
  rw [mem_Icc]
  split at h <;> omega

/-- A common shift at the peak gives the same full spatial two-jet, even
when the chart used by the actual orbit has a different centre. -/
theorem peak_match_ev (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (hpeak : colPeakMatch em)
    {M₀ C₁ : ℝ} (hR : ∀ᶠ n in atTop, LiftRules F (ks (T.sub n)) M₀ C₁) :
    ∀ᶠ n in atTop,
      let s : ℂ := T.s_move n m (idx+1) ω
      let p := s • ofReal2 (colPeakVel T ω idx n)
      let q := ofReal2 (em.p₀_Q n)
      let a := T.extQ_X n 0 (idx+1) ω
      s ∈ ball (0 : ℂ) (exp (deg.c_disk * T.x_off n ω)) ∧
      ∀ d : PeakDisk T deg M_idx ω idx n, ∀ i ∈ Icc (min a 0) (max a 0),
        fderiv ℂ (d.Φ i) p = fderiv ℂ (em.Φ_Q n i) q ∧
        fderiv ℂ (fderiv ℂ (d.Φ i)) p = fderiv ℂ (fderiv ℂ (em.Φ_Q n i)) q := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop n₀,hω.D_top.eventually (eventually_ge_atTop em.C_Q),
    em.hQ_exact rfl,hpeak,hR,anc.hmain_ev] with n hn hC he hpeak' R hmain
  let c := idx+1
  let D := T.D_band n ω
  let s : ℂ := T.s_move n m c ω
  let a := T.extQ_X n 0 c ω
  let o := T.extQ_x n 0 c ω
  let o' := T.extQ_x n m c ω
  let J := T.dateQ n 0 c ω
  let W := {p : V | ‖p.1‖^2 + ‖p.2‖^2 < exp (-24*D)^2}
  let U := {p : V | ‖p.1‖^2 + ‖p.2‖^2 < (exp (-((5*D) ^ (9/10 : ℝ))) / exp (8*D))^2}
  have hD : 1 ≤ D := em.hCQ1.trans hC
  have hl := (hlaw n hn).cell
  have h₀ := hl 0 (Nat.zero_le _) c hidx
  have h₁ := hl m hm c hidx
  have hJ : T.dateQ n m c ω = J := h₁.dateQ_eq.trans h₀.dateQ_eq.symm
  obtain ⟨_,ha,_,_,hz,hrad,hid,hreg,hstep,_,hs,hq,hδ,hsm⟩ := he
  have ht : s ∈ ball (0 : ℂ) (exp (deg.c_disk * T.x_off n ω)) := by
    have ht' := (hsm (T.s_move n m c ω) ⟨sub_lt_self _ hδ,lt_add_of_pos_right _ hδ⟩).1
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact ht'.trans_le (by linarith only [hmain.radius])
  refine ⟨ht,?_⟩
  intro d i hi
  have hsub : W ⊆ U := by
    intro z hz
    exact lt_of_lt_of_le hz (pow_le_pow_left₀ (exp_pos _).le
      ((exp_le_exp.mpr (show -24*D ≤ -9*D by linarith)).trans hrad) 2)
  have hw : ofReal2 (em.p₀_Q n) ∈ W := by
    have hc' : em.C_Q < exp (172*D) := by linarith only [hC,hD,add_one_le_exp (172*D)]
    have hh := hq.trans_lt (mul_lt_mul_of_pos_right hc' (exp_pos _))
    rw [← exp_add,show 172*D + -196*T.D_band n ω = -24*D by unfold D; ring] at hh
    simpa only [W,mem_ofPred_eq,← norm2C_sq,norm2C_ofReal2] using
      pow_lt_pow_left₀ hh (show 0 ≤ norm2 (em.p₀_Q n) from sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Finset.mem_Icc] at ha hz
  have hI (j) (hj : j ∈ Icc (min a 0) (max a 0)) :
      j ∈ Finset.Icc (min (min o o') 0) (max (max o o') 0) := by
    rw [mem_Icc] at hj
    rw [Finset.mem_Icc]
    unfold a o o' c at *
    omega
  have h' : PeakFamily F (ks (T.sub n)) (T.mainOrb n m c ω) J (min a 0) (max a 0) W (em.Φ_Q n) := by
    refine ⟨isOpen_eucBallC _,fun z h => by rw [← hJ]; exact hid z (hsub h),
      fun j hj => (hreg _ (hI j hj)).2.1.mono hsub,?_,?_⟩
    · intro j hj z hz' hr
      rw [← hr.coe]
      exact (hreg _ (hI j hj)).2.2.1 _ _ (by change ofReal2 (rePair z) ∈ U; rw [hr.coe]; exact hsub hz')
    · intro j hj hk z hz'
      have ht₀ := Finset.mem_Icc.mp (hI j ⟨hj,hk.le⟩)
      have ht₁ := Finset.mem_Icc.mp (hI (j+1) ⟨by omega,hk⟩)
      exact hstep j ht₀.1 ht₁.2 z (hsub hz')
  obtain ⟨_,hg,hgD,_,_,_,_,h,hb,hsb⟩ := d.data
  refine peak_match h h' R d.date_mem (fun j => ⟨(h₀.consistent.2 j).1,(h₀.consistent.2 j).2.2.1⟩)
    (fun j => ⟨(h₁.consistent.2 j).1,(h₁.consistent.2 j).2.2.1⟩) hg (hsb 0 (Nat.zero_le _)) (hsb m hm)
    (fun j hj z hz _ => (hb j hj).2 z hz) ?_ (d.mem ht) hw
    (by simp [s,realPair,ofReal2]) (realPair.ofReal _) hpeak' hi
  intro j hj z hz' hr
  have hh : norm2 (rePair z) ≤ exp (-24*D) := by
    rw [← norm2C_ofReal2,hr.coe,← sq_le_sq₀ (norm2C_nonneg _) (exp_pos _).le,norm2C_sq]
    exact le_of_lt hz'
  rw [← (h'.real _ hj z hz' hr).coe,norm2C_ofReal2,← hr.coe]
  refine (hs _ hh j (hI _ hj)).1.trans (exp_le_exp.mpr ?_)
  linarith only [hg,hgD]


end ColumnJet

end

end SmallParameterStandardMap.R22.Step6
