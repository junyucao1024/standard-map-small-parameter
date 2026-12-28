module

public import SmallParameterStandardMap.Convergence.R22.Step6a3a2_OutwardError
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2d_RecordChoice

@[expose] public section

/-!
# R22 Step 6a3a. Outward comparison at the main path's exterior

R21 (9)–(11) with the actual section orbits, in a form uniform over both
readings, all common dates, and all choices of the main record stop.
-/

namespace SmallParameterStandardMap.R22.Step6

open Real Filter SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step4a
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k M₀ C₁ : ℝ}
  {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ} {e e' : ℤ → ℝ × ℝ}
  {o : ℤ} {goNeg : Bool}
  {B D ℓ : ℝ} {n N : ℕ}

namespace Outward

private lemma record (hB : 1 ≤ B) (hc : IsConsistentSectionOrbit F k orb h e)
    (hr : HasRecordStop F k orb (e o) o goNeg ℓ B n) :
    Record (outwardStepMat F k orb o goNeg) (e o) ℓ (recordBound B) n ∧
    ∀ m < n, 2 * (F.sec k).stepBound (orb (base o goNeg m)) ^ 2 ≤
      recordBound B * (2 + (m:ℝ)) ^ recordBound B := by
  have hdet := fun t => (hc.2 t).2.2.2.1
  have hb : ∀ m < n, 2 * (F.sec k).stepBound (orb (base o goNeg m)) ^ 2 ≤
      recordBound B * (2 + (m:ℝ)) ^ recordBound B := by
    intro m hm
    let j := if goNeg then m+1 else m
    have hj : j ≤ m+1 := by unfold j; split <;> omega
    have h := (hr.2.2 j (hj.trans hm)).2.2.2
    change (F.sec k).stepBound (orb (outwardDate o goNeg j)) ≤ _ at h
    rw [show outwardDate o goNeg j = base o goNeg m by cases goNeg <;> rfl] at h
    have h2 := (hc.2 (base o goNeg m)).2.2.2.2.2.2.1
    have hj' : (j:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hj
    calc
      _ ≤ 2 * (B * (2 + (j:ℝ)) ^ B) ^ 2 := by gcongr
      _ ≤ 2 * (B * ((2 + (m:ℝ)) ^ 2) ^ B) ^ 2 := by
        have hj₂ : 2 + (j:ℝ) ≤ (2 + (m:ℝ)) ^ 2 := by nlinarith
        gcongr
      _ = 2 * B^2 * (2 + (m:ℝ)) ^ (2*B + 2*B) := by
        rw [Real.rpow_add (by positivity),Real.rpow_mul (by positivity),Real.rpow_two]; ring
      _ ≤ _ := mul_le_mul (by unfold recordBound; nlinarith)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold recordBound; nlinarith))
        (by positivity) (by linarith [le_recordBound hB])
  have he : outTransfer (outwardStepMat F k orb o goNeg) 0 =
      fun j => transferMat (F.sec k).returnDeriv orb o (outwardDate o goNeg j) :=
    funext (outTransfer_outwardStepMat hdet o goNeg)
  have hs := hr.hrec hc hB
  refine ⟨⟨fun i => transferMat_det hdet _ _,(hc.2 o).2.2.2.2.1,?_,?_,
    fun i hi => (hs i hi).1,fun i hi => (hs i hi).2.1,(hs n le_rfl).2.2,?_⟩,hb⟩
  · unfold P E; rw [he]; exact hr.1
  · unfold P E; rw [he]; exact hr.2.1
  · intro i hi
    have h2 := (hc.2 (base o goNeg i)).2.2.2.2.2.2.1
    refine le_trans ?_ ((show 2 * (F.sec k).stepBound (orb (base o goNeg i)) ≤
      2 * (F.sec k).stepBound (orb (base o goNeg i)) ^ 2 by nlinarith).trans (hb i hi))
    rw [outwardStepMat_eq hdet]
    cases goNeg
    · exact eucOpNorm_returnDeriv_le_two_mul_stepBound hc _
    · simp only [↓reduceIte,eucOpNorm_inv_eq_of_det_one (hdet _)]
      exact eucOpNorm_returnDeriv_le_two_mul_stepBound hc _

private lemma threshold (hD : 1 ≤ D) :
    ∀ᶠ ℓ : ℝ in atTop, 0 ≤ ℓ ∧ 256 ≤ exp (0.001*ℓ) ∧ 2*D^2 ≤ exp (0.001*ℓ) ∧
      ∀ m : ℕ, (m:ℝ) ≤ D * (2 + (102/100 : ℝ)*ℓ) ^ (4/3 : ℝ) →
      D * (2 + (m:ℝ)) ^ D ≤ exp (0.001*ℓ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*D) 0.001 (by norm_num)).const_mul
    (D * (2+16*D)^D)
  rw [mul_zero] at ht
  have htop := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 0.001))
  filter_upwards [eventually_ge_atTop 1,htop.eventually (eventually_ge_atTop 256),
    htop.eventually (eventually_ge_atTop (2*D^2)),ht.eventually (gt_mem_nhds zero_lt_one)]
    with ℓ hℓ hbig hd hp
  refine ⟨by linarith,hbig,hd,fun m hm => ?_⟩
  have hc : (2 + (102/100 : ℝ)*ℓ) ^ (4/3 : ℝ) ≤ (4*ℓ)^2 := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (4/3 : ℝ) ≤ 2)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  have hm' : 2 + (m:ℝ) ≤ (2 + 16*D)*ℓ^2 := by
    nlinarith only [hm,mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ D),one_le_pow₀ hℓ (n := 2)]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm' (by linarith : 0 ≤ D))
    (by linarith : 0 ≤ D)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_two,← Real.rpow_mul (by linarith)]
  rw [← mul_assoc,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at hp
  simpa only [mul_assoc] using hp.le

private lemma coefficient (hD : 1 ≤ D) (hN : N ≤ n) (hbig : 256 ≤ exp (0.001*ℓ))
    (hd : 2*D^2 ≤ exp (0.001*ℓ)) (hp : D * (2 + (n:ℝ)) ^ D ≤ exp (0.001*ℓ)) :
    1 ≤ errCoeff D (exp (0.001*ℓ)) N ∧ errCoeff D (exp (0.001*ℓ)) N ≤ exp (0.02*ℓ) ∧
      (n:ℝ) ≤ exp (0.001*ℓ) := by
  let X := exp (0.001*ℓ)
  have hx : 256 ≤ X := hbig
  have h₁ : D ≤ X := le_trans (by nlinarith : D ≤ 2*D^2) hd
  have h₂ : (2+(n:ℝ)) ^ D ≤ X := (le_mul_of_one_le_left (by positivity) hD).trans hp
  have h₃ : 2+(n:ℝ) ≤ X := (Real.self_le_rpow_of_one_le (by linarith) hD).trans h₂
  have h₄ : (N:ℝ)+1 ≤ X := by linarith [Nat.cast_le (α := ℝ) |>.mpr hN]
  have h₅ : (2+(N:ℝ)) ^ D ≤ X := le_trans (by gcongr : (2+(N:ℝ)) ^ D ≤ (2+(n:ℝ)) ^ D) h₂
  refine ⟨?_,?_,by change (n:ℝ) ≤ X; linarith⟩
  · unfold errCoeff
    repeat' first | apply one_le_mul_of_one_le_of_one_le | apply one_le_pow₀
    all_goals first | apply Real.one_le_rpow <;> linarith | linarith
  · have hc : 64 ≤ X := by linarith
    have hc' : 3 ≤ X := by linarith
    calc
      _ ≤ X * X * (X * X^3 * X * X) * X^2 * X^2 := by unfold errCoeff; gcongr
      _ ≤ _ := by
        simp only [X,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
        have hℓ := Real.one_le_exp_iff.mp (show 1 ≤ exp (0.001*ℓ) by linarith)
        push_cast; linarith

private lemma initial {K t a p : ℝ} (s : Small D B K ℓ t a n) (hp : p ≤ (102/100 : ℝ)*ℓ) :
    2*D*a*exp ((1005/1000 : ℝ)*p) ≤ B⁻¹/4 ∧ K*a*exp ((1015/1000 : ℝ)*p) ≤ 1/2 := by
  have ha := s.ha
  have hB := s.hB
  have hd := s.twoD
  have hu := s.size
  have hk := s.k
  have hb := s.b
  have h4 : 4 ≤ exp (0.001*ℓ) := by linarith [s.big]
  have h2 : 2 ≤ exp (0.001*ℓ) := by linarith
  constructor
  · rw [le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ (by positivity)]
    calc
      _ ≤ exp (0.001*ℓ) * exp (t+0.01*ℓ) * exp ((1005/1000 : ℝ)*p) * exp (0.001*ℓ) *
          exp (0.001*ℓ) := by gcongr
      _ ≤ _ := by simp only [← exp_add,exp_le_one_iff]; linarith only [hp,s.high,s.nonneg]
  · rw [le_div_iff₀ (by norm_num)]
    calc
      _ ≤ exp (0.02*ℓ)*exp (t+0.01*ℓ)*exp ((1015/1000 : ℝ)*p)*exp (0.001*ℓ) := by gcongr
      _ ≤ _ := by simp only [← exp_add,exp_le_one_iff]; linarith only [hp,s.high,s.nonneg]

end Outward

open Outward

/-- R21 (9)–(11). Uniform exponential gain over |τ| for the main affine line
germ against the comparison unit start, at the very same exterior date. -/
theorem eventually_outward_comparison {C_B : ℝ} (hCB : 1 ≤ C_B) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ {k M₀ C₁ : ℝ} {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ}
      {e e' : ℤ → ℝ × ℝ} {o : ℤ} {goNeg : Bool} {n : ℕ} {τ : ℝ} {ζ : ℝ × ℝ},
      LiftRules F k M₀ C₁ → IsConsistentSectionOrbit F k orb h e →
      IsConsistentSectionOrbit F k orb' h' e' → HasRecordStop F k orb (e o) o goNeg ℓ C_B n →
      IsOutwardRecordAt F k orb' (e' o) o goNeg ℓ C_B →
      LiftMatch F k (orb o) (orb' o) (ofReal2 ζ) 0 → norm2 ζ ≤ exp (0.01*ℓ)*|τ| →
      exp (-1.8*ℓ) ≤ |τ| → |τ| ≤ exp (-1.6*ℓ) →
      |det2 (e o + outwardLocalForm n (outwardStepMat F k orb o goNeg)
        (outwardStepD2 F k orb o goNeg) (e o) ζ • rot90 (e o)) (e' o)| ≤ exp (-0.01*ℓ)*|τ| := by
  have hD := hCB.trans (le_recordBound hCB)
  filter_upwards [threshold hD] with ℓ hℓ'
  intro k M₀ C₁ orb orb' h h' e e' o goNeg n τ ζ R hc hc' hr hr' hi hζ hlo hhi
  obtain ⟨hℓ,hbig,hd,hpoly⟩ := hℓ'
  obtain ⟨r,hstep⟩ := record hCB hc hr
  obtain ⟨r',_⟩ := record hCB hc' (recordStop_spec hr')
  let n' := recordStop F k orb' (e' o) o goNeg ℓ C_B
  have hN : min n n' ≤ n := min_le_left _ _
  have hp := hpoly n (r.len.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (add_nonneg zero_le_two (r.nonneg n)) (add_le_add le_rfl r.hi) (by norm_num)) (by linarith)))
  obtain ⟨hk,hk',hn⟩ := coefficient hD hN hbig hd hp
  have ht := (exp_pos _).trans_le hlo
  have s : Small (recordBound C_B) (exp (0.001*ℓ))
      (errCoeff (recordBound C_B) (exp (0.001*ℓ)) (min n n')) ℓ (log |τ|) (norm2 ζ) n := by
    refine ⟨hℓ,hbig,hD,by linarith,hk,(Real.le_log_iff_exp_le ht).mpr hlo,
      (Real.log_le_iff_le_exp ht).mpr hhi,Real.sqrt_nonneg _,?_,hn,hd,le_rfl,hk'⟩
    rwa [exp_add,exp_log ht,mul_comm |τ|]
  obtain ⟨ha,hb⟩ := initial s (r.upper hN)
  obtain ⟨Z,hZ,hpert,hTaylor⟩ := inductionMatch R hc hc' hi r hN hD s.hB
    (fun m hm => (hstep m hm).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by gcongr : 2+(m:ℝ) ≤ 2+(n:ℝ)) (by linarith : 0 ≤ recordBound C_B))
      (by linarith)).trans hp)) ha hb
  rw [← hZ] at s
  have he := lineError r r' s hpert hTaylor
  rwa [hZ,sub_eq_add_neg,exp_add,exp_log ht,← neg_mul,mul_comm |τ|] at he

end

end SmallParameterStandardMap.R22.Step6
