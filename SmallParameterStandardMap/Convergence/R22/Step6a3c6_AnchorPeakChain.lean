module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c5_PeakMatching
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b3_AnchorTail

@[expose] public section

/-!
# R22 Step 6a3c6. Spatial derivatives along the anchor arc

Restrict the spatial motion to the axis at the Q peak. Agreement with
the deep arms on this line determines the transfer by the chain rule,
in either orientation of the two peaks.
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


private lemma arm_eq {h H : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {κ C_tr C_adj M_cut r r' : ℝ}
    {a : ℤ} {goNeg : Bool} {len splitIdx : ℕ} {v_J : ℝ × ℝ} {d_J : ℝ} {c : ℂ} {v : V}
    (hΦ : PeakFamily F k orb J l u U Φ) (hzero : ∀ i ∈ Icc l u, Φ i 0 = 0)
    (hc : IsConsistentSectionOrbit F k orb h e) (hJ : J ∈ Icc l u) (ha : a ∈ Icc l u)
    (hr : 0 < r) (hm : ∀ t ∈ ball (0 : ℂ) r, t • v ∈ U)
    (out : DeepArmMotionOutput F k orb H J goNeg len splitIdx v_J d_J κ C_tr C_adj M_cut)
    (s : Fin (out.numBlocks + 1))
    (hs : (if goNeg then J - (out.idx s : ℤ) else J + (out.idx s : ℤ)) = a)
    (hk : 0 < κ) (hr' : r' ≤ exp (8 * κ * H a))
    (hm' : ∀ t ∈ ball (0 : ℂ) r, c * t ∈ ball (0 : ℂ) r')
    (hv : c • ofReal2 (centralVel (F.sec k).returnDeriv orb H J v_J d_J J) = v) :
    ∀ i ∈ Icc (min J a) (max J a), ∀ t ∈ ball (0 : ℂ) r, Φ i (t • v) = out.u_arm i (c * t) := by
  have hd := deepArm_u_arm_holo_and_step_on_subrange (R := r') out 0 s (Nat.zero_le _) hk (by rw [hs]; exact hr')
  simp only [out.idx_zero,Nat.cast_zero,sub_zero,add_zero,ite_self,hs] at hd
  have hi (i) (h : i ∈ Icc (min J a) (max J a)) : i ∈ Icc l u := by
    rw [mem_Icc] at hJ ha h ⊢; omega
  refine holo_arm_eq_on_ball (F := F) (orb := orb) (k := k) (J_start := J) (J_end := a)
    (u₁ := fun i t => Φ i (t • v)) (u₂ := fun i t => out.u_arm i (c * t)) hr
    (fun i h => (hΦ.diff i (hi i h)).comp (differentiableOn_id.smul_const _) (fun _ ht => hm _ ht))
    (fun i h => (hd.1 i h).1.comp (differentiableOn_id.const_mul _) (fun _ ht => hm' _ ht))
    (fun i h => by rw [zero_smul,hzero i (hi _ h)]; rfl)
    (fun i h => by rw [mul_zero,(hd.1 i h).2.1]) ?_ ?_
    (fun i h h' t ht => (hd.2 i h h' _ (hm' _ ht)).2) (fun i _ _ => consistent_step_inj hc i)
  · intro t ht
    rw [hΦ.peak _ (hm _ ht),out.u_arm_peak,mul_comm,← smul_smul,hv]
  · intro i h h' t ht
    rw [mem_Icc] at hJ ha
    exact (hΦ.step i (by omega) (by omega) _ (hm _ ht)).2

private lemma inner_scale (h : ℤ → ℝ) (x : ℝ) (v : ℝ × ℝ) (d : ℝ) :
    (exp (-(5/6:ℝ)*x) : ℂ) • ofReal2
        (centralVel (F.sec k).returnDeriv orb (fun t => h t + x/6) J v d J) =
      ofReal2 (centralVel (F.sec k).returnDeriv orb (fun t => h t + x) J v d J) := by
  have he : exp (-(5/6:ℝ)*x) * (exp (-(h J+x/6)) / d) = exp (-(h J+x)) / d := by
    rw [← mul_div_assoc,← exp_add,show -(5/6:ℝ)*x + -(h J+x/6) = -(h J+x) by ring]
  simp only [centralVel,transferMat_self,matApp_one]
  apply Prod.ext <;> simp only [ofReal2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← Complex.ofReal_mul,
    ← mul_assoc,he]

private lemma left_eq_adj {A L : Lin} (hA : Step3.det2C (A (1,0)) (A (0,1)) = 1)
    (h : L.comp A = ContinuousLinearMap.id ℂ (ℂ × ℂ)) : L = clm2C_adj A := by
  have he := congrArg (fun M : Lin => M.comp (clm2C_adj A)) h
  simpa only [ContinuousLinearMap.comp_assoc,clm2C_comp_adj hA,ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp] using he

variable {n : ℕ}

namespace PeakDisk

/-- Restriction to the anchor axis and the factorization of the transfer. -/
def OnAxis (d : PeakDisk T deg M_idx ω idx n) (anc : AnchorArcData T deg M_idx ω idx false) : Prop :=
  ∀ t ∈ ball (0 : ℂ) (exp (deg.c_disk * T.x_off n ω)),
    let a := T.extQ_X n 0 (idx+1) ω
    let p := t • ofReal2 (colPeakVel T ω idx n)
    let A := fderiv ℂ (d.Φ a) p
    anc.u_a n t = d.Φ a p ∧ anc.Z_in n t = d.Φ 0 p ∧
    anc.T_az n t = (fderiv ℂ (d.Φ 0) p).comp (clm2C_adj A) ∧
    Step3.det2C (A (1,0)) (A (0,1)) = 1

set_option maxHeartbeats 1200000 in
lemma onAxis_ev (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx false)
    {M₀ C₁ : ℝ} (hR : ∀ᶠ n in atTop, LiftRules F (ks (T.sub n)) M₀ C₁) :
    ∀ᶠ n in atTop, ∀ d : PeakDisk T deg M_idx ω idx n, d.OnAxis anc := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop n₀,anc.hmain_ev,hR] with n hn hmain R
  intro d
  let x := T.x_off n ω
  let c := idx+1
  let a := T.extQ_X n 0 c ω
  let J := T.dateQ n 0 c ω
  let h := T.mainH n 0 c ω
  let r := exp (deg.c_disk*x)
  let s := exp (-(5/6:ℝ)*x)
  let v := ofReal2 (colPeakVel T ω idx n)
  let I := Icc (min a 0) (max a 0)
  have hc := ((hlaw n hn).2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) c hidx).1
  have ho := fun i => (hc.2 i).1
  obtain ⟨hx,_,_,hord,hheight,_,_,hΦ,hz,_⟩ := d.data
  have hx0 : 0 < x := by linarith
  have hk : 0 < (2 - T.lam) / 1000 := by linarith [T.lam_lt_two]
  have hrad : r ≤ exp (8 * ((2-T.lam)/1000) * (h a + x)) := by
    rw [← deg.hκ_eq,exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (c_disk_lt_kappa_div_640 deg).le hx0.le).trans
      (by nlinarith only [deg.hκ_pos,hheight,hx0])
  have hmap (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) : (s : ℂ) * t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ s from (exp_pos _).le)]
    apply (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp ht) (show 0 < s from exp_pos _)).trans_le
    unfold s r
    rw [← exp_add,exp_le_one_iff]
    nlinarith only [deg.hc_lt,hx0]
  simp only [Bool.false_eq_true,↓reduceIte] at hmain
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨out,sa,inn,L₁,L₂,hsa,hlast,hu,hz',hT,hblk⟩,_⟩ := hmain
  have ha : a ∈ I := ⟨min_le_left _ _,le_max_left _ _⟩
  have h0 : (0 : ℤ) ∈ I := ⟨min_le_right _ _,le_max_right _ _⟩
  have hJ : J ∈ I := d.date_mem
  have he₁ : (if !T.pOnLeft then J - (out.idx sa : ℤ) else J + (out.idx sa : ℤ)) = a := by
    rw [hsa]
    unfold J a c
    cases h : T.pOnLeft <;> simp only [h,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at hord ⊢ <;> omega
  have he₂ : (if T.pOnLeft then J - (inn.idx (Fin.last inn.numBlocks) : ℤ)
      else J + (inn.idx (Fin.last inn.numBlocks) : ℤ)) = 0 := by
    rw [hlast]
    unfold J c
    cases h : T.pOnLeft <;> simp only [h,Bool.false_eq_true,↓reduceIte] at hord ⊢ <;> omega
  have hout := arm_eq (v := v) (c := 1) (r' := r) hΦ (fun i hi => (hz i hi).1)
    hc hJ ha (exp_pos _) (fun _ ht => d.mem ht) out sa he₁ hk hrad
    (fun _ ht => by simpa only [one_mul] using ht) (by rw [one_smul]; rfl)
  have hin := arm_eq (v := v) (c := (s : ℂ)) (r' := 1) hΦ (fun i hi => (hz i hi).1)
    hc hJ h0 (exp_pos _) (fun _ ht => d.mem ht) inn (Fin.last inn.numBlocks) he₂ hk
    (by change 1 ≤ exp (8 * _ * (T.mainH n 0 c ω 0 + x/6)); rw [hc.1,zero_add]; exact one_le_exp_iff.mpr (by positivity))
    hmap (inner_scale _ _ _ _)
  simp only [one_mul] at hout
  intro t ht
  let p := t • v
  have hp := d.mem ht
  have hd := hΦ.det R ho hp hJ ha
  have hJp := hΦ.fd_peak hp
  have he := hblk t (ball_subset_ball (exp_le_exp.mpr
    (by nlinarith only [deg.hc_pos,hx0] : deg.c_disk*x ≤ 2*deg.c_disk*x)) ht)
  refine ⟨by rw [hu]; exact (hout a ⟨min_le_right _ _,le_max_right _ _⟩ _ ht).symm,
    by rw [hz']; exact (hin 0 ⟨min_le_right _ _,le_max_right _ _⟩ _ ht).symm,?_,hd⟩
  rw [hT]
  have h₁ : L₁ t = clm2C_adj (fderiv ℂ (d.Φ a) p) := by
    have hb := he.1
    by_cases hdir : T.pOnLeft = true
    · simp only [hdir,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hord hb
      have hJa : J ≤ a := hord.2.le
      have hh := hΦ.fd_chain R ho hp hJ.1 hJa ha.2 (z := fun i => out.u_arm i t)
        (fun i hi => hout i (by change i ∈ Icc (min J a) (max J a); simpa only [min_eq_left hJa,max_eq_right hJa] using hi) t ht)
      rw [hJp,ContinuousLinearMap.comp_id] at hh
      rw [← hh]
      exact clm2C_eq_of_left_inv hb (clm2C_comp_adj (by rw [hh]; exact hd))
    · simp only [hdir] at hord hb
      have haJ : a ≤ J := hord.1.le
      have hh := hΦ.fd_chain R ho hp ha.1 haJ hJ.2 (z := fun i => out.u_arm i t)
        (fun i hi => hout i (by change i ∈ Icc (min J a) (max J a); simpa only [min_eq_right haJ,max_eq_left haJ] using hi) t ht)
      rw [hJp] at hh
      exact left_eq_adj hd ((congrArg (fun M : Lin => M.comp (fderiv ℂ (d.Φ a) p)) hb.symm).trans hh)
  have h₂ : L₂ t = fderiv ℂ (d.Φ 0) p := by
    have hb := he.2
    by_cases hdir : T.pOnLeft = true
    · simp only [hdir,↓reduceIte] at hord hb
      have h0J : 0 ≤ J := hord.1.le
      have hh := hΦ.fd_chain R ho hp h0.1 h0J hJ.2 (z := fun i => inn.u_arm i ((s:ℂ)*t))
        (fun i hi => hin i (by change i ∈ Icc (min J 0) (max J 0); simpa only [min_eq_right h0J,max_eq_left h0J] using hi) t ht)
      simp only [zero_add,sub_zero] at hh
      rw [hJp] at hh
      exact clm2C_eq_of_left_inv hb hh
    · simp only [hdir] at hord hb
      have hJ0 : J ≤ 0 := hord.2.le
      have hh := hΦ.fd_chain R ho hp hJ.1 hJ0 h0.2 (z := fun i => inn.u_arm i ((s:ℂ)*t))
        (fun i hi => hin i (by change i ∈ Icc (min J 0) (max J 0); simpa only [min_eq_left hJ0,max_eq_right hJ0] using hi) t ht)
      rw [hJp,ContinuousLinearMap.comp_id,zero_sub] at hh
      exact hb.trans hh
  exact congrArg₂ (fun M N : Lin => M.comp N) h₂ h₁

end PeakDisk


end ColumnJet

end

end SmallParameterStandardMap.R22.Step6
