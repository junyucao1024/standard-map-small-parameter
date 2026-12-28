module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b7_RowEntry
public import SmallParameterStandardMap.Convergence.R22.Step6a3c1_ColumnJetDefs

@[expose] public section

/-!
# R22 Step 6a2c2b2b8. Simultaneous column disk and step bounds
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

namespace ColWindow

/-- Both outer dates and all intermediate dates down to the valley. -/
def dates (o o' : ℤ) := Finset.Icc (min (min o o') 0) (max (max o o') 0)

def radius (D : ℝ) := Real.exp (-((5*D) ^ (9/10 : ℝ))) / Real.exp (8*D)

def domain (D : ℝ) : Set (ℂ × ℂ) := {z | ‖z.1‖^2 + ‖z.2‖^2 < radius D ^ 2}

lemma domain_open (D : ℝ) : IsOpen (domain D) := isOpen_eucBallC _

lemma radius_lower {D : ℝ} (hD : 20 ≤ D) (hsub : (5*D) ^ (9/10:ℝ) ≤ D/2) :
    Real.exp (-9*D) ≤ radius D := by
  unfold radius
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith)

lemma domain_mem {D : ℝ} (hD : 20 ≤ D) (hrad : Real.exp (-9*D) ≤ radius D)
    {p : ℝ × ℝ} (hp : norm2 p ≤ Real.exp (-24*D)) : ofReal2 p ∈ domain D := by
  have h := hp.trans_lt ((Real.exp_lt_exp.mpr (show -24*D < -9*D by linarith)).trans_le hrad)
  change ‖(ofReal2 p).1‖^2 + ‖(ofReal2 p).2‖^2 < radius D ^ 2
  rw [← norm2C_sq,norm2C_ofReal2]
  exact pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide)

lemma perturbation_estimates {B D α u : ℝ} (hD : 20 ≤ D) (hsub : (5*D) ^ (9/10:ℝ) ≤ D/2)
    (hB : 4*B*Real.exp (-D/2) ≤ 1) (hα : 24 ≤ α)
    (hu : u ≤ B*Real.exp (-α*D)) (hu₀ : 0 ≤ u) :
    u < Real.exp (-((5*D) ^ (9/10:ℝ))) / (4*Real.exp (8*D)) ∧
    2*Real.exp (8*D)*u ≤ Real.exp ((9-α)*D) ∧
    4*Real.exp (8*D)^2*Real.exp ((5*D) ^ (9/10:ℝ))*u ≤ Real.exp ((17-α)*D) := by
  have hb : 4*B ≤ Real.exp (D/2) := by
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at hB
    exact hB
  have h : 4*u ≤ Real.exp (D/2-α*D) := by
    rw [sub_eq_add_neg,Real.exp_add,← neg_mul]
    nlinarith only [hu,mul_le_mul_of_nonneg_right hb (Real.exp_pos (-α*D)).le]
  refine ⟨?_,?_,?_⟩
  · rw [show Real.exp (-((5*D) ^ (9/10:ℝ))) / (4*Real.exp (8*D)) = radius D / 4 by
      unfold radius; ring]
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    rw [mul_comm]
    exact h.trans_lt ((Real.exp_lt_exp.mpr (show D/2-α*D < -9*D by nlinarith)).trans_le
      (radius_lower hD hsub))
  · calc 2*Real.exp (8*D)*u = Real.exp (8*D)*(2*u) := by ring
      _ ≤ Real.exp (8*D)*Real.exp (D/2-α*D) := mul_le_mul_of_nonneg_left
        (by linarith only [hu₀,h]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc 4*Real.exp (8*D)^2*Real.exp ((5*D) ^ (9/10:ℝ))*u =
        Real.exp (8*D)^2*(Real.exp ((5*D) ^ (9/10:ℝ))*(4*u)) := by ring
    _ ≤ Real.exp (8*D)^2*(Real.exp (D/2)*Real.exp (D/2-α*D)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr hsub) h
        (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring

/-- Travel estimates from the end bound, applied to the whole interval with the
exterior of the anchor and the exterior of the actual entry as possible ends. -/
private lemma window_size {B D : ℝ} {P o o' : ℤ} {K : ℕ}
    (hD : 20 ≤ D) (hB : 1 ≤ B)
    (ho : (P < 0 ∧ 0 < o') ∨ (o' < 0 ∧ 0 < P)) (hsh : |o'-o| ≤ (K:ℤ))
    (hb : ∀ i, min o' 0 ≤ i → i ≤ max o' 0 →
      min ((i-P).natAbs:ℝ) ((i-o').natAbs:ℝ) ^ (4/5:ℝ) / B - B ≤ 4*D+B)
    (hd : 2*((B*(4*D+2*B))^(5/4:ℝ)+2) + (K:ℝ) + 1 ≤ (5*D) ^ (4/3:ℝ)) :
    ∀ i ∈ dates o o', ((i-o').natAbs:ℝ) ≤ (5*D) ^ (4/3:ℝ) ∧
      ((i-o).natAbs:ℝ) ≤ (5*D) ^ (4/3:ℝ) := by
  let A := (B*(4*D+2*B))^(5/4:ℝ)
  have hbp : 0 < B := by linarith
  have hdp : 0 < D := by linarith
  have hdist : (0-o').natAbs ≤ 2*⌈A⌉₊+1 := by
    refine qSide_dist_le_two_K (oP' := P) ?_ ?_
    · rcases ho with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    intro i hi hi'
    let d := min ((i-P).natAbs:ℝ) ((i-o').natAbs:ℝ)
    have hd0 : 0 ≤ d := by unfold d; positivity
    have hr : d ^ (4/5:ℝ) ≤ B*(4*D+2*B) := by
      have h1 : d ^ (4/5:ℝ)/B ≤ 4*D+2*B := by linarith only [hb i hi hi']
      exact ((div_le_iff₀ hbp).mp h1).trans_eq (mul_comm _ _)
    have hr' := Real.rpow_le_rpow (Real.rpow_nonneg hd0 _) hr (by norm_num : (0:ℝ) ≤ 5/4)
    rw [← Real.rpow_mul hd0,show (4/5:ℝ)*(5/4) = 1 by norm_num,Real.rpow_one] at hr'
    have ht : d ≤ (⌈A⌉₊:ℝ) := hr'.trans (Nat.le_ceil _)
    unfold d at ht
    exact_mod_cast ht
  have hceil : (⌈A⌉₊:ℝ) ≤ A+1 := (Nat.ceil_lt_add_one (by unfold A; positivity)).le
  have htotal : ((2*⌈A⌉₊+K+1:ℕ):ℝ) ≤ (5*D)^(4/3:ℝ) := by
    change 2*(A+2)+(K:ℝ)+1 ≤ _ at hd
    push_cast
    linarith
  intro i hi
  change i ∈ Finset.Icc _ _ at hi
  rw [Finset.mem_Icc] at hi
  have hs := abs_le.mp hsh
  constructor <;> refine le_trans (Nat.cast_le.mpr ?_) htotal <;> omega

private lemma polynomial_step {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ D : ℝ in atTop, B*(2+(5*D)^(4/3:ℝ))^B ≤ Real.exp D := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4/3)*B) (1/5) (by norm_num)).const_mul
    (B * 3^B)
  rw [mul_zero] at ht
  have ht' := tendsto_id.atTop_mul_const (by norm_num : (0:ℝ) < 5)
  filter_upwards [eventually_ge_atTop 1,ht'.eventually (ht.eventually (gt_mem_nhds zero_lt_one))]
    with D hD h
  change B * 3^B * ((D*5)^((4/3)*B) * Real.exp (-(1/5)*(D*5))) < 1 at h
  rw [mul_comm D,neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _),one_mul, show (1/5:ℝ)*(5*D) = D by ring] at h
  have h1 := Real.one_le_rpow (show 1 ≤ 5*D by linarith) (by norm_num : (0:ℝ) ≤ 4/3)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity)
      (show 2+(5*D)^(4/3:ℝ) ≤ 3*(5*D)^(4/3:ℝ) by linarith) (by linarith))
    (by linarith : 0 ≤ B)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul (by positivity),← mul_assoc]
  exact h.le


private lemma build_disk {B D W : ℝ} {orb : ℤ → Torus} {J o o' : ℤ}
    (hD : 20 ≤ D) (hB : 1 ≤ B) (hB' : B ≤ 5*D) (hW : 1 ≤ W)
    (hsub : (5*D) ^ (9/10:ℝ) ≤ D/2) (hsmall : 4*B*Real.exp (-D/2) ≤ 1)
    (hJ : J ∈ dates o o') (hd : ∀ i ∈ dates o o', ((i-o').natAbs:ℝ) ≤ (5*D)^(4/3:ℝ))
    (htr : ∀ i ∈ dates o o', eucOpNorm (transferMat (F.sec k).returnDeriv orb J i) ≤ Real.exp (8*D))
    (hdisk : HasScaleTransferDisks F k orb o' W B) :
    Nonempty (QDiskWitness F k D B orb J o o') := by
  let l := min (min o o') 0
  let r := max (max o o') 0
  have hJ' : l ≤ J ∧ J ≤ r := Finset.mem_Icc.mp hJ
  have hd' : ∀ i ∈ dates o o', ((i-o').natAbs:ℝ) ≤ W*(5*D)^(4/3:ℝ) := by
    intro i hi
    exact (hd i hi).trans (le_mul_of_one_le_left (by positivity) hW)
  obtain ⟨Φ,dΦ,hid,hreg,hstep,herr⟩ := hdisk (5*D) hB' l r J hJ'.1 hJ'.2
    (hd' l (Finset.mem_Icc.mpr ⟨le_rfl,hJ'.1.trans hJ'.2⟩))
    (hd' r (Finset.mem_Icc.mpr ⟨hJ'.1.trans hJ'.2,le_rfl⟩))
  have hne : (dates o o').Nonempty := ⟨J,hJ⟩
  let M := Finset.sup' (dates o o') hne
    (fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb J i))
  have hM : 1 ≤ M := by
    have h := Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb J i)) hJ
    rw [transferMat_self] at h
    refine le_trans ?_ h
    have h' := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1,0)
    simpa [matApp,norm2,normSq2] using h'
  have hm : M ≤ Real.exp (8*D) := Finset.sup'_le hne _ htr
  have hr : radius D ≤ Real.exp (-((5*D) ^ (9/10:ℝ))) / M :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hm
  have hu : domain D ⊆ {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < (Real.exp (-((5*D) ^ (9/10:ℝ))) / M)^2} :=
    fun _ hz => lt_of_lt_of_le hz (pow_le_pow_left₀ (by unfold radius; positivity) hr 2)
  have hpert : ∀ α : ℝ, 24 ≤ α → ∀ p : ℝ × ℝ, norm2 p ≤ B*Real.exp (-α*D) →
      ∀ i ∈ dates o o', norm2 (rePair (Φ i (ofReal2 p))) ≤ Real.exp ((9-α)*D) ∧
        eucOpNorm (Matrix.of (fun a b => (dΦ i (ofReal2 p) a b).re) -
          transferMat (F.sec k).returnDeriv orb J i) ≤ Real.exp ((17-α)*D) := by
    intro α hα p hp i hi
    obtain ⟨h1,h2,h3⟩ := perturbation_estimates hD hsub hsmall hα hp (Real.sqrt_nonneg _)
    have h := Step3.shortOuter_peak_perturbation_bounds (m_Q := 5*D) (M_Q := Real.exp (8*D))
      (by linarith) (Real.one_le_exp (by linarith)) (htr i hi)
      (hreg i hi).1 ((hreg i hi).2.1.mono hu)
      (fun u v huv => (hreg i hi).2.2.1 u v (hu huv))
      (fun z hz => (hreg i hi).2.2.2 z (hu hz))
      (fun z hz a b => (herr i hi z (hu hz) a b).trans <|
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
            (Real.sqrt_nonneg _)) (eucOpNorm_nonneg _)) h1
    exact ⟨h.1.trans h2,h.2.1.trans h3⟩
  refine ⟨⟨Φ,dΦ,fun z hz => hid z (hu hz),
    fun i hi => ⟨(hreg i hi).1,(hreg i hi).2.1.mono hu,
      fun u v huv => (hreg i hi).2.2.1 u v (hu huv),
      fun z hz => (hreg i hi).2.2.2 z (hu hz)⟩,
    fun i hi hi' z hz => hstep i hi hi' z (hu hz), ?_, ?_⟩⟩
  · intro p hp i hi
    obtain ⟨h₁,h₂⟩ := hpert 196 (by norm_num) p hp i hi
    exact ⟨h₁.trans (Real.exp_le_exp.mpr (by linarith)),h₂.trans (Real.exp_le_exp.mpr (by linarith))⟩
  intro p hp i hi
  have h := hpert 24 le_rfl p (hp.trans (le_mul_of_one_le_left (Real.exp_pos _).le hB)) i hi
  norm_num only [show (9:ℝ)-24 = -15 by norm_num,show (17:ℝ)-24 = -7 by norm_num] at h
  exact h


/-- Information at a single level. All fields refer to the same peak disk. -/
structure Ready (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k D B : ℝ)
    (orb₀ orb : ℤ → Torus) (J a o o' : ℤ) where
  disk : QDiskWitness F k D B orb J o o'
  large : 100 ≤ D
  b_le : B ≤ D
  hJ : J ∈ dates o o'
  ha : a ∈ dates o o'
  ho : o ∈ dates o o'
  ho' : o' ∈ dates o o'
  hz : 0 ∈ dates o o'
  hrad : Real.exp (-9*D) ≤ radius D
  steps : ∀ i ∈ dates o o', (F.sec k).stepBound (orb₀ i) ≤ Real.exp D ∧
    (F.sec k).stepBound (orb i) ≤ Real.exp D


variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}
 {m K : ℕ}

abbrev At (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (idx m n : ℕ) (B : ℝ) :=
  Ready F (ks (T.sub n)) (T.D_band n ω) B (T.mainOrb n 0 (idx+1) ω)
    (T.mainOrb n m (idx+1) ω) (T.dateQ n 0 (idx+1) ω) (T.extQ_X n 0 (idx+1) ω)
    (T.extQ_x n 0 (idx+1) ω) (T.extQ_x n m (idx+1) ω)

set_option maxHeartbeats 1000000 in
/-- Build the column disk with the constant in the grid law. This fixes the
same constant for the peak displacement, its image, and its differential. -/
theorem ready_ev (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx) (hm : m ≤ M_idx) :
    ∀ᶠ n in atTop, Nonempty (At T ω idx m n hω.array_laws.choose) := by
  let B := hω.array_laws.choose
  obtain ⟨_,N,hB,_,hlaw⟩ := hω.array_laws.choose_spec
  obtain ⟨_,_,htr⟩ := col_shortOuter_and_peak_perturbation T hω hm hi
  have hth := (row_col_thresholds (C_B := B) (C_tr_out := 0) (C_adj_out := 0)
    (C_tr_in := 0) (C_adj_in := 0) (R_mv := 1) ⌈B⌉₊ T.lam_ge_one T.lam_lt_two hB
    le_rfl le_rfl le_rfl).1
  filter_upwards [htr,eventually_ge_atTop N, hω.D_top.eventually hth,
    hω.D_top.eventually (eventually_ge_atTop 100),hω.D_top.eventually (eventually_ge_atTop B),
    hω.D_top.eventually (polynomial_step hB),AnchorExtZData.main_step_bound hω (Nat.zero_le _) hi,
    AnchorExtZData.main_step_bound hω hm hi] with n ht hn hth' h100 hbd hpoly hs₀ hs
  let D := T.D_band n ω
  let c := idx+1
  let J := T.dateQ n 0 c ω
  let P := T.extP_x n m c ω
  let o' := T.extQ_x n m c ω
  let o := T.extQ_x n 0 c ω
  let a := T.extQ_X n 0 c ω
  let h := T.mainH n m c ω
  let x := T.x_off n ω
  let k := ks (T.sub n)
  let orb := T.mainOrb n m c ω
  let orb₀ := T.mainOrb n 0 c ω
  have hl := hlaw n hn
  have h₀ := hl.2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) c hi
  have hz := hl.2.2.2.2.2.2.2.2.2 m hm c hi
  have hj : T.dateQ n m c ω = J := hz.2.1.trans h₀.2.1.symm
  obtain ⟨h20,h5,hsub,hsize,hsmall,_⟩ := hth'
  obtain ⟨htQ,ha,_,ho,ho',hzero,_,_,_,_,htr',_⟩ := ht
  have hJ : J ∈ dates o o' := hj ▸ htQ
  have hord : (P < 0 ∧ 0 < o') ∨ (o' < 0 ∧ 0 < P) := by
    have ht' := hz.2.2.1
    dsimp only [P,o']
    split at ht'
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hshift : |o'-o| ≤ (⌈B⌉₊:ℤ) := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hside : ∀ i, min o' 0 ≤ i → i ≤ max o' 0 →
      min ((i-P).natAbs:ℝ) ((i-o').natAbs:ℝ) ^ (4/5:ℝ) / B - B ≤ 4*D+B := by
    intro i h₁ h₂
    have hend : min ((i-P).natAbs:ℝ) ((i-o').natAbs:ℝ) ^ (4/5:ℝ) / B - B ≤ x + h i :=
      hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (by rcases hord with h | h <;> dsimp only [P,o'] at * <;> omega)
        (by rcases hord with h | h <;> dsimp only [P,o'] at * <;> omega)
    have hshape : h i ≤ h (T.dateQ n m c ω) + B :=
      (hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (by dsimp only [o'] at *; omega) (by dsimp only [o'] at *; omega)).1
    have hpeak : |h (T.dateQ n m c ω) - T.b_edge n ω| ≤ D⁻¹ := hz.2.2.2.1
    have hx : D/32 ≤ T.b_edge n ω - x := by linarith only [(le_min_iff.mp hl.2.2.2.2.1).2]
    have hd : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl.2.1
    exact hend.trans (by linarith only [hd, (abs_le.mp hpeak).2, hx, hshape, hl.2.2.2.1,h100])
  have hw := window_size h20 hB hord hshift hside hsize
  have hW : 1 ≤ ((M_idx+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  have htrans : ∀ i ∈ dates o o',
      eucOpNorm (transferMat (F.sec k).returnDeriv orb J i) ≤ Real.exp (8*D) :=
    htr' J hJ
  obtain ⟨disk⟩ := build_disk h20 hB h5 hW hsub hsmall hJ
    (fun i hi => (hw i hi).1) htrans hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨disk,h100,hbd,hJ,ha,ho,ho',hzero,radius_lower h20 hsub,?_⟩⟩
  intro i hi
  have hbp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hu : ∀ d : ℕ, (d:ℝ) ≤ (5*D)^(4/3:ℝ) → B*(2+(d:ℝ))^B ≤ Real.exp D :=
    fun d hd => (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (add_le_add_right hd 2) hbp.le) hbp.le).trans hpoly
  exact ⟨(hs₀ i).2.trans (hu _ (hw i hi).2),(hs i).2.trans (hu _ (hw i hi).1)⟩

/-- Real shift of a prescribed line at the peak. -/
def correctionLine (p v : ℝ × ℝ) (s₀ s : ℝ) : ℝ × ℝ := p + (s-s₀) • v

lemma correctionLine_self (p v : ℝ × ℝ) (s : ℝ) : correctionLine p v s s = p := by
  simp [correctionLine]

lemma correctionLine_lift {z₀ z : Torus} {v p : ℝ × ℝ} {s₀ : ℝ}
    (h : LiftMatch F k z₀ z ((s₀:ℂ) • ofReal2 v) (ofReal2 p)) (s : ℝ) :
    LiftMatch F k z₀ z ((s:ℂ) • ofReal2 v) (ofReal2 (correctionLine p v s₀ s)) := by
  obtain ⟨hs,m,h₁,h₂⟩ := h
  refine ⟨hs,m,?_⟩
  simp [correctionLine,ofReal2] at h₁ h₂ ⊢
  constructor <;> linarith

lemma correctionLine_tendsto (p v : ℝ × ℝ) (s₀ : ℝ) :
    Tendsto (correctionLine p v s₀) (𝓝 s₀) (𝓝 p) := by
  have h : Continuous (correctionLine p v s₀) := by unfold correctionLine; fun_prop
  exact h.tendsto' _ _ (correctionLine_self _ _ _)

private lemma peak_correction {z₀ z : Torus} {v : ℝ × ℝ} {H x d t r : ℝ}
    (hs : (F.sec k).sheet z = (F.sec k).sheet z₀)
    (hm : ∃ m : ℤ, norm2 ((F.phaseLift k z + (m:ℝ) - F.phaseLift k z₀,
        (F.sec k).energy z - (F.sec k).energy z₀) - (Real.exp (-H-x)*t/d) • v) ≤ r) :
    ∃ p : ℝ × ℝ, norm2 p ≤ r ∧
      LiftMatch F k z₀ z ((t:ℂ) • ofReal2 ((Real.exp (-(H+x))/d) • v)) (ofReal2 p) := by
  obtain ⟨m,h⟩ := hm
  let w := (F.phaseLift k z + (m:ℝ) - F.phaseLift k z₀,
        (F.sec k).energy z - (F.sec k).energy z₀)
  refine ⟨(Real.exp (-H-x)*t/d) • v - w, (norm2_sub_comm _ _).trans_le h, hs.symm,m,?_⟩
  rw [neg_add, ← sub_eq_add_neg]
  simp [ofReal2,w,-Complex.ofReal_exp]
  constructor <;> ring

lemma correction_ev (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx) (hm : m ≤ M_idx) :
    ∀ᶠ n in atTop, ∃ p : ℝ × ℝ,
      norm2 p ≤ hω.array_laws.choose * Real.exp (-196*T.D_band n ω) ∧
      LiftMatch F (ks (T.sub n)) (T.mainOrb n 0 (idx+1) ω (T.dateQ n 0 (idx+1) ω))
        (T.mainOrb n m (idx+1) ω (T.dateQ n 0 (idx+1) ω))
        ((T.s_move n m (idx+1) ω:ℂ) • ofReal2 (colPeakVel T ω idx n)) (ofReal2 p) := by
  obtain ⟨_,N,_,_,hlaw⟩ := hω.array_laws.choose_spec
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := (hlaw n hn).2.2.2.2.2.2.2.2.2
  have hz := h m hm (idx+1) hi
  have hc := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he := hz.2.1.trans (h 0 (Nat.zero_le _) (idx+1) hi).2.1.symm
  dsimp only at hc
  rw [he] at hc
  simp only [colPeakVel,centralVel,transferMat_self,matApp_one]
  exact peak_correction hc.1 hc.2

end ColWindow

end

end SmallParameterStandardMap.R22.Step6
