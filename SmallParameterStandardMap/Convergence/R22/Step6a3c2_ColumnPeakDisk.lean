module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c1_ColumnJetDefs

@[expose] public section

/-!
# R22 Step 6a3c2. A common spatial disk about the column peak

Apply the scale-radius hypothesis on the segment from the intermediate
exterior to the valley. The height loss in each central transfer leaves
room for both the axis motion and a complex neighborhood in peak space.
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


/-- Centered displacements for a segment, as functions of peak position. -/
structure PeakFamily (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (orb : ℤ → Torus) (J l u : ℤ) (U : Set V) (Φ : ℤ → V → V) : Prop where
  op : IsOpen U
  peak : ∀ p ∈ U, Φ J p = p
  diff : ∀ i ∈ Icc l u, DifferentiableOn ℂ (Φ i) U
  real : ∀ i ∈ Icc l u, ∀ p ∈ U, realPair p → realPair (Φ i p)
  step : ∀ i, l ≤ i → i < u → ∀ p ∈ U,
    ‖(Φ i p).1‖ ^ 2 + ‖(Φ i p).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
    Φ (i+1) p = centeredSectionLiftStep F k (orb i) (Φ i p)

/-- Quantitative spatial data at one array level. -/
structure PeakDisk (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (M_idx : ℕ) (ω : T.Ω) (idx n : ℕ) where
  r : ℝ
  Φ : ℤ → V → V
  data :
    let k := ks (T.sub n)
    let x := T.x_off n ω
    let g := deg.κ * x
    let c := idx+1
    let J := T.dateQ n 0 c ω
    let a := T.extQ_X n 0 c ω
    let orb := T.mainOrb n 0 c ω
    let I := Icc (min a 0) (max a 0)
    100 ≤ x ∧ 10 ≤ g ∧ g ≤ T.D_band n ω ∧
    (if T.pOnLeft then 0 < J ∧ J < a else a < J ∧ J < 0) ∧
    x / 200 ≤ T.mainH n 0 c ω a + x ∧
    exp (-66*x) ≤ r ∧
    (∀ s ∈ ball (0 : ℂ) (exp (deg.c_disk*x)), norm2C (s • ofReal2 (colPeakVel T ω idx n)) < r/4) ∧
    PeakFamily F k orb J (min a 0) (max a 0) (ball 0 r) Φ ∧
    (∀ i ∈ I, Φ i 0 = 0 ∧ ∀ p ∈ ball 0 r, norm2C (Φ i p) ≤ exp (-4*g)) ∧
    (∀ m ≤ M_idx, ∀ i ∈ I, (F.sec k).stepBound (T.mainOrb n m c ω i) ≤ exp g)

private lemma poly_le_exp {B c p : ℝ} (hB : 1 ≤ B) (hc : 0 < c) (hp : 0 ≤ p) :
    ∀ᶠ y : ℝ in atTop, B * (2 + y ^ p) ^ B ≤ exp (c * y) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p*B) c hc).const_mul (B * 3 ^ B)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds zero_lt_one)] with y hy hn
  have h1 := Real.one_le_rpow hy hp
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (show 2 + y ^ p ≤ 3 * y ^ p by linarith) (by linarith))
    (show 0 ≤ B by linarith)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hy0]
  rw [neg_mul, exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _),
    one_mul] at hn
  simpa only [mul_assoc] using hn.le

private lemma window {D B : ℝ} {oP oQ : ℤ} {h : ℤ → ℝ} {K : ℕ}
    (hD : 0 < D) (hB : 1 ≤ B)
    (ho : oP < 0 ∧ 0 < oQ ∨ oQ < 0 ∧ 0 < oP)
    (hend : ∀ i, min oQ 0 ≤ i → i ≤ max oQ 0 →
      min ((i-oP).natAbs : ℝ) ((i-oQ).natAbs : ℝ) ^ (4/5 : ℝ) / B - B ≤ h i)
    (hh : ∀ i, min oQ 0 ≤ i → i ≤ max oQ 0 → h i ≤ 4*D+B)
    (hd : 2 * ((B * (4 * D + 2 * B)) ^ (5/4 : ℝ) + 2) + (K : ℝ) + 1 ≤ (5*D) ^ (4/3 : ℝ))
    (i : ℤ) (hi : min oQ 0 ≤ i) (hi' : i ≤ max oQ 0) :
    ((i-oQ).natAbs : ℝ) + K ≤ (5*D) ^ (4/3 : ℝ) := by
  let R := (B * (4*D+2*B)) ^ (5/4 : ℝ)
  have hB0 : 0 < B := by linarith
  have hdi : (i-oQ).natAbs ≤ 2 * ⌈R⌉₊ + 1 := by
    apply qSide_dist_le_two_K (oP' := oP) (by rcases ho with h | h <;> [left; right] <;> omega)
    intro j hj hj'
    have h1 := hend j (by omega) (by omega)
    have h2 := hh j (by omega) (by omega)
    let d : ℝ := min ((j-oP).natAbs : ℝ) ((j-oQ).natAbs : ℝ)
    have hd0 : 0 ≤ d := by unfold d; positivity
    have h3 : d ^ (4/5 : ℝ) / B ≤ 4*D+2*B := by unfold d; linarith only [h1,h2]
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hd0 _) ((div_le_iff₀ hB0).mp h3)
      (by norm_num : (0 : ℝ) ≤ 5/4)
    rw [← Real.rpow_mul hd0, show (4/5 : ℝ) * (5/4) = 1 by norm_num, Real.rpow_one, mul_comm _ B] at h4
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_min]
    exact h4.trans (Nat.le_ceil R)
  have hcast : ((i-oQ).natAbs : ℝ) ≤ 2 * (⌈R⌉₊ : ℝ) + 1 := by exact_mod_cast hdi
  have hR : 0 ≤ R := by unfold R; positivity
  linarith only [hcast,Nat.ceil_lt_add_one hR,hd]

private lemma transfer_loss {B Ctr x lam g m H h : ℝ}
    (hB0 : 0 ≤ B) (hg : g = (2-lam)/1000*x) (hB : B ≤ g) (hlam : 1 ≤ lam) (hlt : lam < 2)
    (hm : x/100 - B ≤ m) (hs : h ≤ lam*m + B)
    (hc : Ctr * (2 + |m|) ^ Ctr ≤ exp g) :
    Ctr * (2 + |m|) ^ Ctr * exp (H+h-2*m) ≤ exp (H-7*g) := by
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have hp := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hlt.le)
  have hB' := mul_le_mul_of_nonneg_right (show 2 - lam ≤ 1 by linarith) hB0
  linarith only [hs,hp,hB',hB,hg]

private lemma shrink_peak_disk {m M g H : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {f : V → V} {p : V}
    (hM : 0 < M) (hMg : M ≤ exp (H - 7*g)) (hm : m ^ (9/10 : ℝ) ≤ g) (hg : 10 ≤ g)
    (hp : p ∈ ball (0 : V) (exp (-H + 2*g))) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < (exp (-(m ^ (9/10 : ℝ))) / M) ^ 2 ∧
    (eucOpNorm A ≤ M →
      (norm2C (f p - Step2.matAppC A p) ≤
        4 * eucOpNorm A * exp (m ^ (9/10 : ℝ)) * M * norm2C p ^ 2) →
      norm2C (f p) ≤ exp (-4*g)) := by
  have h0 := norm2C_nonneg p
  have hp2 : norm2C p ≤ 2 * exp (-H + 2*g) :=
    (norm2C_le_sqrt2_norm p).trans (mul_le_mul
      (by nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt zero_le_two]) (mem_ball_zero_iff.mp hp).le
      (norm_nonneg _) zero_le_two)
  have h1 : M * norm2C p ≤ 2 * exp (-5*g) := by
    apply (mul_le_mul hMg hp2 h0 (exp_pos _).le).trans
    rw [mul_left_comm, ← exp_add, show H - 7*g + (-H+2*g) = -5*g by ring]
  have h2 : 2 * exp (-5*g) < exp (-(m ^ (9/10 : ℝ))) := by
    rw [← lt_div_iff₀ (exp_pos _), ← exp_sub]
    linarith only [hg, hm, add_one_le_exp (-(m ^ (9/10 : ℝ)) - -5*g)]
  have h3 := h1.trans_lt h2
  have hp' := (lt_div_iff₀ hM).mpr (by rwa [mul_comm] : norm2C p * M < exp (-(m ^ (9/10 : ℝ))))
  refine ⟨by rw [← norm2C_sq]; exact pow_lt_pow_left₀ hp' h0 (by decide), ?_⟩
  intro hA herr
  have h4 : exp (m ^ (9/10 : ℝ)) * (M * norm2C p) ≤ 1 := by
    rw [exp_neg] at h3
    exact (mul_le_mul_of_nonneg_left h3.le (exp_pos _).le).trans_eq (mul_inv_cancel₀ (exp_pos _).ne')
  have h5 := (mul_le_mul_of_nonneg_right hA h0).trans h1
  have h6 : norm2C (f p - Step2.matAppC A p) ≤ 4 * (2 * exp (-5*g)) := by
    apply herr.trans
    rw [show 4 * eucOpNorm A * exp (m ^ (9/10 : ℝ)) * M * norm2C p ^ 2 =
        4 * (eucOpNorm A * norm2C p) * (exp (m ^ (9/10 : ℝ)) * (M * norm2C p)) by ring]
    exact (mul_le_of_le_one_right (by have := eucOpNorm_nonneg A; positivity) h4).trans
      (mul_le_mul_of_nonneg_left h5 (by norm_num))
  have h7 := (norm2C_matAppC_le A p).trans h5
  have h8 : 10 * exp (-5*g) ≤ exp (-4*g) := by
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
    linarith only [hg,add_one_le_exp (-4*g - -5*g)]
  have htri := norm2C_add_le (f p - Step2.matAppC A p) (Step2.matAppC A p)
  rw [sub_add_cancel] at htri
  linarith only [h6,h7,h8,htri]

private lemma peak_family_exists {m H g W B : ℝ} {o : ℤ}
    (hl : l ≤ J) (hu : J ≤ u) (hd : HasScaleTransferDisks F k orb o W B)
    (hb : B ≤ m) (hm : m ^ (9/10 : ℝ) ≤ g) (hg : 10 ≤ g)
    (hd₁ : ((l-o).natAbs : ℝ) ≤ W * m ^ (4/3 : ℝ))
    (hd₂ : ((u-o).natAbs : ℝ) ≤ W * m ^ (4/3 : ℝ))
    (ht : ∀ i ∈ Icc l u, eucOpNorm (transferMat (F.sec k).returnDeriv orb J i) ≤ exp (H - 7*g)) :
    let U := ball (0 : V) (exp (-H+2*g))
    ∃ Φ, PeakFamily F k orb J l u U Φ ∧
      ∀ i ∈ Icc l u, Φ i 0 = 0 ∧ ∀ p ∈ U, norm2C (Φ i p) ≤ exp (-4*g) := by
  intro U
  obtain ⟨Φ,DΦ,hid,hr,hs,he⟩ := hd m hb l u J hl hu hd₁ hd₂
  let T₀ i := transferMat (F.sec k).returnDeriv orb J i
  let I := Finset.Icc l u
  have hJ : J ∈ I := Finset.mem_Icc.mpr ⟨hl,hu⟩
  let M := I.sup' ⟨J,hJ⟩ (fun i => eucOpNorm (T₀ i))
  have hle : ∀ i ∈ I, eucOpNorm (T₀ i) ≤ M := fun _ hi => Finset.le_sup' (f := fun i => eucOpNorm (T₀ i)) hi
  have hM : 0 < M := by
    have h := hle J hJ
    rw [show T₀ J = 1 from transferMat_self _ _ _] at h
    exact zero_lt_one.trans_le (eucOpNorm_one_ge_one.trans h)
  have hMg : M ≤ exp (H - 7*g) :=
    Finset.sup'_le ⟨J,hJ⟩ _ fun i hi => ht i (Finset.mem_Icc.mp hi)
  let rad := exp (-(m ^ (9/10 : ℝ))) / M
  have hsub : U ⊆ {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < rad ^ 2} :=
    fun p hp => (shrink_peak_disk (A := T₀ J) (f := Φ J) hM hMg hm hg hp).1
  refine ⟨Φ,⟨isOpen_ball,fun p hp => hid p (hsub hp),
    fun i hi => (hr i (Finset.mem_Icc.mpr hi)).2.1.mono hsub,?_,
    fun i hi hi' p hp => hs i hi hi' p (hsub hp)⟩,?_⟩
  · intro i hi p hp hreal
    have h := hsub hp
    rw [← hreal.coe] at h ⊢
    exact (hr i (Finset.mem_Icc.mpr hi)).2.2.1 _ _ h
  · intro i hi
    have hi' := Finset.mem_Icc.mpr hi
    obtain ⟨h0,hdi,_,hm'⟩ := hr i hi'
    refine ⟨h0,fun p hp => (shrink_peak_disk (A := T₀ i) (f := Φ i) hM hMg hm hg hp).2 (hle i hi') ?_⟩
    exact scaleTransferDisk_integrated_error (DΦ := DΦ i) hM.le (show 0 < rad by unfold rad; positivity)
      h0 hdi hm' (he i hi') (Real.sqrt_lt' (by unfold rad; positivity) |>.mpr (hsub hp))

private lemma axis_in_disk {x g c H d : ℝ} {v : ℝ × ℝ}
    (hH : H ≤ 66*x) (hg : 10 ≤ g) (hc : c*x ≤ g)
    (hv : norm2 v = 1) (hd : 1 / Real.sqrt 2 ≤ d) :
    exp (-66*x) ≤ exp (-H+2*g) ∧
    ∀ s ∈ ball (0 : ℂ) (exp (c*x)),
      norm2C (s • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun _ => H) J v d J)) < exp (-H+2*g)/4 := by
  refine ⟨exp_le_exp.mpr (by linarith),fun s hs => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hdi : d⁻¹ ≤ 2 := by
    have h := (inv_le_comm₀ hd0 (Real.sqrt_pos.mpr zero_lt_two)).mpr (by rwa [← one_div])
    exact h.trans (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two])
  rw [norm2C_smul, norm2C_ofReal2, centralVel, transferMat_self, matApp_one, norm2_smul,
    hv, mul_one, abs_of_pos (by positivity : 0 < exp (-H) / d), div_eq_mul_inv]
  apply (mul_le_mul (mem_ball_zero_iff.mp hs).le
    (mul_le_mul_of_nonneg_left hdi (exp_pos (-H)).le) (by positivity) (exp_pos _).le).trans_lt
  rw [← mul_assoc, ← exp_add, lt_div_iff₀ (by norm_num), mul_comm (exp _), mul_right_comm,
    ← lt_div_iff₀ (exp_pos _), ← exp_sub]
  linarith only [hg,hc,add_one_le_exp (-H + 2*g - (c*x + -H))]

set_option maxHeartbeats 1600000 in
/-- A peak disk that works simultaneously for the whole family of samples. -/
theorem peak_disks (hω : GoodTwoPeakOmega T D_exc M_idx ω) (deg : R22Degrees T.lam)
    (hidx : idx < M_idx) : ∀ᶠ n in atTop, Nonempty (PeakDisk T deg M_idx ω idx n) := by
  obtain ⟨B,_,n₀,hB,_,hlaw⟩ := hω.array_laws
  have hB0 : 0 < B := by linarith
  obtain ⟨Ctr,hCtr,htr⟩ := transferMat_height_bound (C_s := 2 * B) (C_e := B)
    (K_end := 1) (by linarith) hB le_rfl
  let K := ⌈B⌉₊
  let ε := deg.κ/160
  have hε : 0 < ε := by have := deg.hκ_pos; unfold ε; positivity
  have ht := hω.D_top.const_mul_atTop (by norm_num : (0 : ℝ) < 5)
  have hx := (goodOmega_x_off_top hω).1
  have hg := hx.const_mul_atTop deg.hκ_pos
  have hwin := (row_col_thresholds (C_tr_out := 1) (C_tr_in := 1) (C_adj_out := 1)
    (C_adj_in := 1) (R_mv := 1) K T.lam_ge_one T.lam_lt_two hB zero_le_one zero_le_one le_rfl).1
  filter_upwards [eventually_ge_atTop n₀,hω.D_top.eventually hwin,
    hω.D_top.eventually (eventually_ge_atTop 32),hx.eventually (eventually_ge_atTop 100),
    hg.eventually (eventually_ge_atTop (max 10 B)),ht.eventually (poly_le_exp hB hε
      (by norm_num : (0 : ℝ) ≤ 4/3)), ht.eventually (poly_le_exp hCtr hε zero_le_one),
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/10) |>.comp ht).eventually
      (gt_mem_nhds hε)] with n hn hwd hD hx' hg' hpoly hpoly' hsub
  let D := T.D_band n ω
  let x := T.x_off n ω
  let g := deg.κ*x
  let k := ks (T.sub n)
  let c := idx+1
  let orb := T.mainOrb n 0 c ω
  let h := T.mainH n 0 c ω
  let e := T.mainVec n 0 c ω
  let oP := T.extP_x n 0 c ω
  let oQ := T.extQ_x n 0 c ω
  let a := T.extQ_X n 0 c ω
  let J := T.dateQ n 0 c ω
  let H := h J+x
  let l := min a 0
  let u := max a 0
  have hL := hlaw n hn
  have hmin : (1/32 : ℝ)*D ≤ min x (T.b_edge n ω - x) := hL.2.2.2.2.1
  have hd1 : (1/32 : ℝ)*D ≤ x := hmin.trans (min_le_left _ _)
  have hd2 := hmin.trans (min_le_right _ _)
  have hd0 : 0 < D := by linarith only [hD]
  have hg10 : 10 ≤ g := (le_max_left _ _).trans hg'
  have hBg : B ≤ g := (le_max_right _ _).trans hg'
  have hg1 : g ≤ x/1000 := by
    unfold g; rw [deg.hκ_eq]; nlinarith only [T.lam_ge_one,hx']
  have hg2 : g ≤ D := by linarith only [hg1,hd2,hL.2.2.2.1,hD]
  have he : ε*(5*D) ≤ g := by
    unfold ε g; nlinarith only [deg.hκ_pos,hd1]
  have hm9 : (5*D) ^ (9/10 : ℝ) ≤ g := by
    change (5*D) ^ (-(1/10 : ℝ)) < ε at hsub
    rw [show -(1/10 : ℝ) = 9/10 - 1 by norm_num, Real.rpow_sub (by positivity), Real.rpow_one] at hsub
    exact ((div_lt_iff₀ (by positivity : 0 < 5*D)).mp hsub).le.trans he
  have hrc := hL.2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) c hidx
  rcases hrc with ⟨hcons,_,hord,hQ,_,_,hd,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha,_,_,_,hminA,
    _,_,_,_,hsb,_,hshape,_,_,_,hin,hend,_,_,hdisk,_⟩
  have ho : (oP < 0 ∧ 0 < J ∧ J < a ∧ a < oQ) ∨
      (oQ < a ∧ a < J ∧ J < 0 ∧ 0 < oP) := by
    unfold oP oQ a J
    split at hord <;> [left; right] <;> omega
  have hord' : if T.pOnLeft then 0 < J ∧ J < a else a < J ∧ J < 0 := by
    unfold J a
    by_cases hp : T.pOnLeft = true
    · simp only [hp,↓reduceIte] at hord ⊢
      exact ⟨hord.2.2.2.1,hord.2.2.2.2.1⟩
    · simp only [hp] at hord ⊢
      exact ⟨hord.2.1,hord.2.2.1⟩
  have hJ : l ≤ J ∧ J ≤ u := by unfold l u; rcases ho with ht | ht <;> omega
  have hq : H ≤ 4*D := by
    unfold H
    have hdi : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith only [hdi,(abs_le.mp hQ).2,hD,hd2,hL.2.2.2.1]
  have hq' : H ≤ 66*x := by
    linarith only [(abs_le.mp hQ).2, inv_le_one_of_one_le₀ (show 1 ≤ D by linarith),hd1,hL.2.2.2.1,hx']
  have hax := axis_in_disk (F := F) (k := k) (orb := orb) (J := J) (c := deg.c_disk)
    hq' hg10 (mul_le_mul_of_nonneg_right
      (by linarith [c_disk_lt_kappa_div_640 deg,deg.hκ_pos]) (by linarith)) hL.2.2.2.2.2.2.1 hd
  have hside (i : ℤ) (hi : min oQ 0 ≤ i) (hi' : i ≤ max oQ 0) : h i + x ≤ 4*D+B := by
    have hb := (hshape i (by unfold oQ at hi; omega) (by unfold oQ at hi'; omega)).1
    linarith only [hb,hq]
  have hdist (i : ℤ) (hi : l ≤ i) (hi' : i ≤ u) :
      ((i-oQ).natAbs : ℝ) + K ≤ (5*D) ^ (4/3 : ℝ) := by
    apply window (h := fun i => h i+x) (oP := oP) hd0 hB
      (by rcases ho with h | h <;> [left; right] <;> omega) _ hside hwd.2.2.2.1 i
    · unfold l at hi; rcases ho with h | h <;> omega
    · unfold u at hi'; rcases ho with h | h <;> omega
    intro j hj hj'
    rw [add_comm]
    exact hend j (by rcases ho with h | h <;> omega) (by rcases ho with h | h <;> omega)
  have hwin' (i : ℤ) (hi : l ≤ i) (hi' : i ≤ u) :
      ((i-oQ).natAbs : ℝ) ≤ ((M_idx+1 : ℕ) : ℝ) * (5*D) ^ (4/3 : ℝ) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by push_cast; linarith))
    linarith only [hdist i hi hi',Nat.cast_nonneg (α := ℝ) K]
  have ha' : x/100 - B ≤ h a + x := by linarith only [(abs_le.mp ha).1]
  have htr' : ∀ i ∈ Icc l u, eucOpNorm (transferMat (F.sec k).returnDeriv orb J i) ≤ exp (H - 7*g) := by
    intro i hi
    have hi' := Set.mem_Icc.mp hi
    have hsubi (j : ℤ) (hj : j ∈ Icc (min J i) (max J i)) :
        min oP oQ ≤ j ∧ j ≤ max oP oQ ∧ min a 0 ≤ j ∧ j ≤ max a 0 := by
      unfold l u at hi'; simp only [Set.mem_Icc] at hj; rcases ho with h | h <;> omega
    obtain ⟨j,hj,hjm⟩ := Finset.exists_min_image (Finset.Icc (min J i) (max J i))
      (fun t => h t + x) ⟨J,Finset.mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩⟩
    have hj' := Finset.mem_Icc.mp hj
    have hj0 := hsubi j hj'
    have hjl : x/100 - B ≤ h j + x := by
      by_cases hjA : min J a ≤ j ∧ j ≤ max J a
      · linarith only [hminA j hjA.1 hjA.2,ha']
      · have hh := (hin j (by omega) (by omega)).1
        linarith only [hh,hx',hB]
    have hjr : |h j + x| ≤ 5*D := by
      have ht := hjm J (Finset.mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩)
      unfold H at hq
      exact abs_le.mpr ⟨by linarith only [hjl,hBg,hg1,hx',hD],by linarith only [ht,hq,hD]⟩
    have hstep : ∀ t ∈ Icc (min J i) (max J i), eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
        2 * B * (2 + (min (t-oP).natAbs (t-oQ).natAbs : ℝ)) ^ (2 * B) := by
      intro t _
      apply (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hsb t).1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by
          have h1 : 0 ≤ min ((t-oP).natAbs : ℝ) ((t-oQ).natAbs : ℝ) := by positivity
          linarith only [h1])
        (by linarith)) hB0.le)) zero_le_two
    have ht := htr (F.sec k).returnDeriv orb (fun t => h t + x) e oP oQ (min J i) (max J i)
      (h j + x) min_le_max (fun t _ => ⟨(hcons.2 t).2.2.2.1,(hcons.2 t).2.2.2.2.1,
        by rw [add_sub_add_right_eq_sub]; exact (hcons.2 t).2.2.2.2.2.1⟩) hstep
      (fun t ht => by
        rw [one_mul, add_comm (h t)]
        exact hend t (hsubi t ht).1 (hsubi t ht).2.1)
      (fun t ht => hjm t (Finset.mem_Icc.mpr ht)) J ⟨min_le_left _ _,le_max_left _ _⟩ i
        ⟨min_le_right _ _,le_max_right _ _⟩
    have hiq := hsubi i ⟨min_le_right _ _,le_max_right _ _⟩
    have hsh := (hshape i (by rcases ho with h | h <;> omega) (by rcases ho with h | h <;> omega)).2
      j hj'.1 hj'.2
    apply ht.trans
    apply transfer_loss hB0.le (by unfold g; rw [deg.hκ_eq]) hBg T.lam_ge_one T.lam_lt_two hjl
      (by rwa [add_comm (h i),add_comm (h j)])
    rw [Real.rpow_one] at hpoly'
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (add_le_add_right hjr 2)
      (by linarith only [hCtr])) (by linarith only [hCtr])).trans (hpoly'.trans (exp_le_exp.mpr he))
  obtain ⟨Φ,hfam,hs⟩ := peak_family_exists hJ.1 hJ.2 hdisk hwd.2.1 hm9 hg10
    (hwin' l le_rfl (hJ.1.trans hJ.2)) (hwin' u (hJ.1.trans hJ.2) le_rfl) htr'
  refine ⟨⟨_,Φ,hx',hg10,hg2,hord',by linarith only [ha',hBg,hg1,hx'],hax.1,hax.2,hfam,hs,?_⟩⟩
  intro m hm i hi
  have hrc' := hL.2.2.2.2.2.2.2.2.2 m hm c hidx
  have ho' : |(T.extQ_x n m c ω - oQ : ℤ)| ≤ (K : ℤ) :=
    hrc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hiq : (i - T.extQ_x n m c ω).natAbs ≤ (i-oQ).natAbs + K := by
    rw [abs_le] at ho'; omega
  have hiq' : ((i - T.extQ_x n m c ω).natAbs : ℝ) ≤ (5*D) ^ (4/3 : ℝ) :=
    (show ((i - T.extQ_x n m c ω).natAbs : ℝ) ≤ ((i-oQ).natAbs : ℝ) + K by exact_mod_cast hiq).trans
      (hdist i hi.1 hi.2)
  have hs' := (hrc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).1
  refine hs'.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ hB0.le) hB0.le).trans (hpoly.trans (exp_le_exp.mpr he)))
  exact add_le_add_right ((min_le_right _ _).trans hiq') _

end ColumnJet

end

end SmallParameterStandardMap.R22.Step6
