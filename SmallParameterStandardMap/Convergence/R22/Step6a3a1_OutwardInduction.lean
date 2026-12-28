module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b2_MixedOrbitMatch
public import SmallParameterStandardMap.Convergence.R22.Step4a2b_OutwardLocalFormError

@[expose] public section

/-!
# R22 Step 6a3a1. The outward displacement and the perturbed transfer

We iterate the main path's real germs first. The perturbation estimates in R21
(9) and (10) keep the resulting points in the injectivity neighborhoods.
The lift rules then identify the perturbed Jacobians with the actual matrices
of the comparison orbit, in either reading.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step4a
open scoped BigOperators Topology Matrix Classical

noncomputable section

namespace Outward

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k M₀ C₁ : ℝ}
  {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ} {e e' : ℤ → ℝ × ℝ}
  {o : ℤ} {goNeg : Bool}

/-- Propagate the match from either endpoint of a single small step. -/
private lemma oneStep (R : LiftRules F k M₀ C₁)
    (hc : IsConsistentSectionOrbit F k orb h e) (hc' : IsConsistentSectionOrbit F k orb' h' e')
    {i : ℤ} {p q : ℝ × ℝ}
    (hp : norm2 p < (2 * (F.sec k).stepBound (orb i) ^ 2)⁻¹)
    (hq : norm2 q < (2 * (F.sec k).stepBound (orb i) ^ 2)⁻¹)
    (hs : ofReal2 q = centeredSectionLiftStep F k (orb i) (ofReal2 p))
    (hi : LiftMatch F k (orb i) (orb' i) (ofReal2 p) 0 ∨
      LiftMatch F k (orb (i+1)) (orb' (i+1)) (ofReal2 q) 0) :
    LiftMatch F k (orb i) (orb' i) (ofReal2 p) 0 ∧
    LiftMatch F k (orb (i+1)) (orb' (i+1)) (ofReal2 q) 0 ∧
    ∀ w, fderiv ℂ (centeredSectionLiftStep F k (orb i)) (ofReal2 p) w =
      matAppComplex ((F.sec k).returnDeriv (orb' i)) w := by
  let u := fun j : ℤ => ofReal2 (if j = i then p else q)
  have h0 : u i = ofReal2 p := by simp [u]
  have h1 : u (i+1) = ofReal2 q := by simp [u]
  obtain ⟨j,hij,hji,hj⟩ : ∃ j, i ≤ j ∧ j ≤ i+1 ∧ LiftMatch F k (orb j) (orb' j) (u j) 0 := by
    rcases hi with ht | ht
    · exact ⟨i,le_rfl,by omega,h0 ▸ ht⟩
    · exact ⟨i+1,by omega,le_rfl,h1 ▸ ht⟩
  obtain ⟨hm,hd⟩ := R.mixed_match (u₁ := u) (u₂ := fun _ => 0) hij hji
    (fun t => ⟨(hc.2 t).1,(hc.2 t).2.2.1⟩) (fun t => ⟨(hc'.2 t).1,(hc'.2 t).2.2.1⟩)
    (fun _ _ => realPair.ofReal _) (fun _ _ => ⟨rfl,rfl⟩)
    (fun t ht ht' => by rw [show t = i by omega,h0,h1]; exact hs)
    (fun t _ _ => by simp [centeredSectionLiftStep]; rfl) (fun t ht ht' => by
      rw [show t = i by omega,h0,h1]
      have hB := (hc'.2 i).2.2.2.2.2.2.1
      left
      simp only [norm2C_ofReal2, show norm2C 0 = 0 by simp [norm2C], add_zero]
      exact ⟨hp,hq,by positivity,by positivity⟩) hj
  have hm₀ := hm i ⟨le_rfl,by omega⟩
  have hm₁ := hm (i+1) ⟨by omega,le_rfl⟩
  have hd₀ := hd i le_rfl (by omega)
  rw [h0] at hm₀ hd₀
  rw [h1] at hm₁
  exact ⟨hm₀,hm₁,fun w => by rw [hd₀]; exact R.hfd _ (hc'.2 i).1 w⟩

private lemma realMatrix {f : ℂ × ℂ → ℂ × ℂ} {p : ℝ × ℝ} {A : Mat}
    (hd : ∀ w, fderiv ℂ f (ofReal2 p) w = matAppComplex A w) :
    germRealMat f p = A := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [germRealMat,germMatC,ofReal2] at hd ⊢ <;>
    simp [hd,matAppComplex]

/-- The step bound belongs to the earlier date in the original time order. -/
def base (o : ℤ) (goNeg : Bool) (m : ℕ) : ℤ :=
  if goNeg then o - ((m + 1 : ℕ) : ℤ) else o + (m : ℤ)

private lemma matchStep (R : LiftRules F k M₀ C₁)
    (hc : IsConsistentSectionOrbit F k orb h e) (hc' : IsConsistentSectionOrbit F k orb' h' e')
    {m : ℕ} {p q : ℝ × ℝ}
    (hp : norm2 p < (2 * (F.sec k).stepBound (orb (base o goNeg m)) ^ 2)⁻¹)
    (hq : norm2 q < (2 * (F.sec k).stepBound (orb (base o goNeg m)) ^ 2)⁻¹)
    (hs : q = germRealVal (outwardStepGerm F k orb o goNeg m) p)
    (hi : LiftMatch F k (orb (outwardDate o goNeg m)) (orb' (outwardDate o goNeg m)) (ofReal2 p) 0) :
    LiftMatch F k (orb (outwardDate o goNeg (m+1))) (orb' (outwardDate o goNeg (m+1))) (ofReal2 q) 0 ∧
    germRealMat (outwardStepGerm F k orb o goNeg m) p = outwardStepMat F k orb' o goNeg m := by
  let i := base o goNeg m
  let B := (F.sec k).stepBound (orb i)
  let g := centeredSectionLiftStep F k (orb i)
  have hB : 2 ≤ B := (hc.2 i).2.2.2.2.2.2.1
  have hp₂ : ‖(ofReal2 p).1‖ ^ 2 + ‖(ofReal2 p).2‖ ^ 2 < ((2 * B ^ 2)⁻¹) ^ 2 := by
    rw [← norm2C_sq, norm2C_ofReal2]
    exact pow_lt_pow_left₀ hp (Real.sqrt_nonneg _) two_ne_zero
  have hp₁ := hp₂.trans_le (pow_le_pow_left₀ (by positivity)
    (show (2 * B ^ 2)⁻¹ ≤ B⁻¹ from inv_anti₀ (by linarith) (by nlinarith)) 2)
  rw [outwardStepMat_eq (fun t => (hc'.2 t).2.2.2.1)]
  cases goNeg
  · change q = germRealVal g p at hs
    have hreal : realPair (g (ofReal2 p)) := R.hreal _ (hc.2 i).1 _ _ hp₁
    have hs' : ofReal2 q = g (ofReal2 p) := by rw [hs]; exact hreal.coe
    obtain ⟨_,hm,hd⟩ := oneStep R hc hc' (i := i) hp hq hs' (.inl hi)
    rw [show outwardDate o false (m+1) = i + 1 by simp [outwardDate,i,base,add_assoc]]
    exact ⟨hm,realMatrix hd⟩
  · let f := sectionLiftStepInv F k (orb i)
    change q = germRealVal f p at hs
    obtain ⟨hf,_,hinv,hr,_,_⟩ := sectionLiftStepInv_spec (F := F) (k := k) (z := orb i)
      hB (hc.2 i).2.2.2.2.2.2.2.2.2
    have hreal : realPair (f (ofReal2 p)) := hr _ _ hp₁
    have hfq : ofReal2 q = f (ofReal2 p) := by rw [hs]; exact hreal.coe
    have hint := (hinv (ofReal2 p) hp₂).2.2
    rw [show outwardDate o true m = i+1 by simp [outwardDate,i,base]; omega] at hi
    obtain ⟨hm,_,hd⟩ := oneStep R hc hc' (i := i) hq hp (by rw [hfq]; exact hint.2.symm) (.inr hi)
    have hcomp : (fderiv ℂ g (ofReal2 q)).comp (fderiv ℂ f (ofReal2 p)) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have hdf : DifferentiableAt ℂ f (ofReal2 p) :=
        hf.differentiableAt ((isOpen_eucBallC B⁻¹).mem_nhds hp₁)
      have hdg : DifferentiableAt ℂ g (f (ofReal2 p)) :=
        (R.hgerm_gc _ (hc.2 i).1).2.2.2.2.2.differentiableAt ((isOpen_eucBallC B⁻¹).mem_nhds hint.1)
      have hev : g ∘ f =ᶠ[𝓝 (ofReal2 p)] id :=
        eventually_of_mem ((isOpen_eucBallC ((2 * B ^ 2)⁻¹)).mem_nhds hp₂)
          (fun z hz => (hinv z hz).2.2.2)
      rw [hfq, ← fderiv_comp _ hdg hdf, hev.fderiv_eq, fderiv_id]
    exact ⟨hm,realMatrix (clm_eq_matAppComplex_of_comp_inv
      ((hc'.2 i).2.2.2.1.trans_ne one_ne_zero) hd hcomp)⟩

/-- Transported unit start and its running contraction record. -/
def E (A : ℕ → Mat) (v : ℝ × ℝ) (i : ℕ) := matApp (outTransfer A 0 i) v

def P (A : ℕ → Mat) (v : ℝ × ℝ) := outRecMax (E A v)

lemma zero (A : ℕ → Mat) (v : ℝ × ℝ) : E A v 0 = v := by
  rw [E,outTransfer_self,matApp_one]

lemma step (A : ℕ → Mat) (v : ℝ × ℝ) (i : ℕ) : E A v (i+1) = matApp (A i) (E A v i) := by
  rw [E,outTransfer_succ A (Nat.zero_le i),matApp_mul]; rfl

/-- The common real estimates of the two records, including the last recorded date. -/
structure Record (A : ℕ → Mat) (v : ℝ × ℝ) (ℓ D : ℝ) (n : ℕ) : Prop where
  det : ∀ m, (A m).det = 1
  unit : norm2 v = 1
  lo : (97 / 100 : ℝ) * ℓ ≤ P A v n
  hi : P A v n ≤ (102 / 100 : ℝ) * ℓ
  decay : ∀ i ≤ n, norm2 (E A v i) ≤ D * exp (-(995 / 1000 : ℝ) * P A v i)
  tr : ∀ i ≤ n, eucOpNorm (outTransfer A 0 i) ≤ D * exp ((1005 / 1000 : ℝ) * P A v i)
  len : (n : ℝ) ≤ D * (2 + P A v n) ^ (4 / 3 : ℝ)
  mat : ∀ i < n, eucOpNorm (A i) ≤ D * (2 + (i : ℝ)) ^ D

variable {A A' : ℕ → Mat} {v ζ : ℝ × ℝ} {ℓ D B K : ℝ} {n N : ℕ}

lemma Record.start (r : Record A v ℓ D n) : norm2 (E A v 0) = 1 := by rw [zero,r.unit]

lemma Record.nonneg (r : Record A v ℓ D n) (i : ℕ) : 0 ≤ P A v i :=
  outRecMax_nonneg r.start i

lemma Record.upper (r : Record A v ℓ D n) {i : ℕ} (hi : i ≤ n) :
    P A v i ≤ (102 / 100 : ℝ) * ℓ :=
  (outRecMax_mono _ hi).trans r.hi

def errCoeff (D B : ℝ) (N : ℕ) : ℝ :=
  64 * ((N : ℝ) + 1) * (3 * D ^ 3 * ((N : ℝ) + 1) * (2 + (N : ℝ)) ^ D) * B ^ 2 * D ^ 2

/-- The three estimates of R21 (10) on a common prefix. -/
structure Perturb (A A' : ℕ → Mat) (v : ℝ × ℝ) (Z : ℕ → ℝ × ℝ)
    (D K : ℝ) (N : ℕ) : Prop where
  pos : ∀ i ≤ N, norm2 (Z i) ≤ 2 * D * norm2 (Z 0) * exp ((1005 / 1000 : ℝ) * P A v i)
  lin : ∀ i ≤ N, norm2 (Z i - matApp (outTransfer A 0 i) (Z 0)) ≤
    K * norm2 (Z 0) ^ 2 * exp ((2020 / 1000 : ℝ) * P A v i)
  tr : ∀ i ≤ N, eucOpNorm (outTransfer A' 0 i - outTransfer A 0 i) ≤
    K * norm2 (Z 0) * exp ((2020 / 1000 : ℝ) * P A v i)

lemma tr_congr (hA : ∀ m < N, A m = A' m) (i : ℕ) (hi : i ≤ N) :
    outTransfer A 0 i = outTransfer A' 0 i := by
  induction i with
  | zero => rw [outTransfer_self,outTransfer_self]
  | succ i ih => rw [outTransfer_succ _ (Nat.zero_le i),outTransfer_succ _ (Nat.zero_le i),hA i hi,ih (by omega)]

/-- In the backward reading the derivative after the terminal date uses an unrecorded step
bound. Extend the prefix by identities there, preserving every product used in (10). -/
private lemma perturbPrefix {Z : ℕ → ℝ × ℝ} (r : Record A v ℓ D n) (hN : N ≤ n)
    (hD : 1 ≤ D) (hB : 2 ≤ B)
    (hs : ∀ m < N, norm2 (Z m) ≤ B⁻¹ / 4 →
      norm2 (Z (m+1) - matApp (A m) (Z m)) ≤ 16 * B ^ 2 * norm2 (Z m) ^ 2 ∧
      eucOpNorm (A' m - A m) ≤ 16 * B ^ 2 * norm2 (Z m))
    (hrad : 2 * D * norm2 (Z 0) * exp ((1005 / 1000 : ℝ) * P A v N) ≤ B⁻¹ / 4)
    (hind : errCoeff D B N * norm2 (Z 0) * exp ((1015 / 1000 : ℝ) * P A v N) ≤ 1 / 2) :
    Perturb A A' v Z D (errCoeff D B N) N := by
  let L := fun i => if i < N then A i else 1
  have hL : ∀ i < N, L i = A i := fun i hi => ite_eq_left hi
  have hT := tr_congr hL
  have hP : ∀ i ≤ N, P L v i = P A v i := by
    intro i hi
    unfold P outRecMax
    apply Finset.sup'_congr _ rfl
    intro m hm
    rw [E,hT m (by have := mem_range.mp hm; omega)]
    rfl
  have hm : ∀ i ≤ N, eucOpNorm (L i) ≤ D * (2 + (i : ℝ)) ^ D := by
    intro i hi
    by_cases h : i < N
    · rw [hL i h]; exact r.mat i (lt_of_lt_of_le h hN)
    rw [show L i = 1 from ite_eq_right h]
    have hwn : eucOpNorm (1 : Mat) ≤ 1 :=
      eucOpNorm_le_of_norm2_le _ zero_le_one fun x => by rw [matApp_one,one_mul]
    exact hwn.trans (one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow (by linarith) (by linarith)))
  have hp := outward_perturbed_induction (A := L) (A_tilde := A') (E := E L v) (ΔZ := Z)
    (N := N) hD hB
    (fun i => by unfold L; split; exact r.det i; exact Matrix.det_one)
    (by rw [zero,r.unit]) (step _ _)
    (fun i hi => by rw [← P,hP i hi,E,hT i hi]; exact r.decay i (hi.trans hN))
    (fun i hi => by rw [← P,hP i hi,hT i hi]; exact r.tr i (hi.trans hN)) hm
    (fun m h => by rw [hL m h]; exact hs m h)
    (by rw [← P,hP N le_rfl]; exact hrad) (by rw [← P,hP N le_rfl]; exact hind)
  have hr (i : ℕ) (hi : i ≤ N) := hp i hi
  constructor <;> intro i hi <;> have h := hr i hi <;> rw [← P,hP i hi,hT i hi] at h
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Taylor estimates on the main path and on the common part of the two orbits. -/
structure Taylor (A A' : ℕ → Mat) (dA : ℕ → (ℝ × ℝ) →ₗ[ℝ] Mat)
    (Z : ℕ → ℝ × ℝ) (B : ℝ) (n N : ℕ) : Prop where
  d2 : ∀ i < n, ∀ w, eucOpNorm (dA i w) ≤ 16 * B ^ 2 * norm2 w
  first : ∀ i < N, eucOpNorm (A' i - A i) ≤ 16 * B ^ 2 * norm2 (Z i)
  second : ∀ i < N, eucOpNorm (A' i - A i - dA i (Z i)) ≤ 64 * B ^ 3 * norm2 (Z i) ^ 2

set_option maxHeartbeats 800000 in
/-- Compare the actual derivatives, with no choice of lifts beyond the initial displacement. -/
lemma inductionMatch (R : LiftRules F k M₀ C₁)
    (hc : IsConsistentSectionOrbit F k orb h e) (hc' : IsConsistentSectionOrbit F k orb' h' e')
    (hi : LiftMatch F k (orb o) (orb' o) (ofReal2 ζ) 0)
    (r : Record (outwardStepMat F k orb o goNeg) (e o) ℓ D n)
    (hN : N ≤ n) (hD : 1 ≤ D) (hB : 2 ≤ B)
    (hb : ∀ m < n, 2 * (F.sec k).stepBound (orb (base o goNeg m)) ^ 2 ≤ B)
    (hrad : 2 * D * norm2 ζ * exp ((1005 / 1000 : ℝ) *
        P (outwardStepMat F k orb o goNeg) (e o) N) ≤ B⁻¹ / 4)
    (hind : errCoeff D B N * norm2 ζ * exp ((1015 / 1000 : ℝ) *
        P (outwardStepMat F k orb o goNeg) (e o) N) ≤ 1 / 2) :
    let A := outwardStepMat F k orb o goNeg
    let A' := outwardStepMat F k orb' o goNeg
    ∃ Z : ℕ → ℝ × ℝ, Z 0 = ζ ∧ Perturb A A' (e o) Z D (errCoeff D B N) N ∧
      Taylor A A' (outwardStepD2 F k orb o goNeg) Z B n N := by
  intro A A'
  let g := outwardStepGerm F k orb o goNeg
  let Z : ℕ → ℝ × ℝ := Nat.rec ζ fun m p => germRealVal (g m) p
  let L := fun i => germRealMat (g i) (Z i)
  let dA := outwardStepD2 F k orb o goNeg
  have ht : ∀ m < n, (∀ w, eucOpNorm (dA m w) ≤ 16 * B ^ 2 * norm2 w) ∧
      (norm2 (Z m) ≤ B⁻¹ / 4 →
        norm2 (Z (m+1) - matApp (A m) (Z m)) ≤ 16 * B ^ 2 * norm2 (Z m) ^ 2 ∧
        eucOpNorm (L m - A m) ≤ 16 * B ^ 2 * norm2 (Z m) ∧
        eucOpNorm (L m - A m - dA m (Z m)) ≤ 64 * B ^ 3 * norm2 (Z m) ^ 2) := by
    intro m hm
    let bₘ := (F.sec k).stepBound (orb (base o goNeg m))
    have hg := (hc.2 (base o goNeg m)).2.2.2.2.2.2
    have hbm : 2 ≤ bₘ := hg.1
    have hb' : bₘ ≤ B := le_trans (by nlinarith : bₘ ≤ 2 * bₘ ^ 2) (hb m hm)
    obtain ⟨hd,hs⟩ := outwardStepD2_norm_le (F := F) (k := k) (orb := orb) (o_start := o)
      (goNeg := goNeg) (m := m) (fun t => (hc.2 t).2.2.2.1) ⟨hg.1,hg.2.2.2⟩
    have h2 := pow_le_pow_left₀ (zero_le_two.trans hbm) hb' 2
    have h3 := pow_le_pow_left₀ (zero_le_two.trans hbm) hb' 3
    have h16 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 16)
    have h64 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 64)
    refine ⟨fun w => (hd w).trans (mul_le_mul_of_nonneg_right h16 (Real.sqrt_nonneg _)),fun h => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hs (Z m) (h.trans
      (div_le_div_of_nonneg_right (inv_anti₀ (by linarith : 0 < bₘ) hb') (by norm_num)))
    exact ⟨h₃.trans (mul_le_mul_of_nonneg_right h16 (sq_nonneg _)),
      h₁.trans (mul_le_mul_of_nonneg_right h16 (Real.sqrt_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right h64 (sq_nonneg _))⟩
  have hp : Perturb A L (e o) Z D (errCoeff D B N) N :=
    perturbPrefix r hN hD hB (fun m hm h => by
      obtain ⟨h₁,h₂,_⟩ := (ht m (lt_of_lt_of_le hm hN)).2 h
      exact ⟨h₁,h₂⟩) hrad hind
  have hr : ∀ i ≤ N, norm2 (Z i) ≤ B⁻¹ / 4 := by
    intro i hi
    have hn : 0 ≤ norm2 (Z 0) := Real.sqrt_nonneg _
    exact (hp.pos i hi).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (outRecMax_mono _ hi) (by norm_num))) (by positivity)).trans hrad)
  let M := fun i => LiftMatch F k (orb (outwardDate o goNeg i)) (orb' (outwardDate o goNeg i)) (ofReal2 (Z i)) 0
  have hs : ∀ m < N, M m → M (m+1) ∧ L m = A' m := by
    intro m hm h
    have hsb := hb m (lt_of_lt_of_le hm hN)
    have h2 := (hc.2 (base o goNeg m)).2.2.2.2.2.2.1
    have hlt : B⁻¹ / 4 < (2 * (F.sec k).stepBound (orb (base o goNeg m)) ^ 2)⁻¹ :=
      lt_of_lt_of_le (by linarith [show 0 < B⁻¹ by positivity]) (inv_anti₀ (by positivity) hsb)
    exact matchStep R hc hc' ((hr m hm.le).trans_lt hlt) ((hr (m+1) hm).trans_lt hlt) rfl h
  have hm : ∀ i ≤ N, M i := by
    intro i hin
    induction i with
    | zero => unfold M; rw [outwardDate_zero]; exact hi
    | succ i ih => exact (hs i hin (ih (by omega))).1
  have he : ∀ i < N, L i = A' i := fun i h => (hs i h (hm i h.le)).2
  refine ⟨Z,rfl,⟨hp.pos,hp.lin,fun i hi => ?_⟩,⟨fun m hm => (ht m hm).1,?_,?_⟩⟩
  · rw [← tr_congr he i hi]; exact hp.tr i hi
  · intro i hi; rw [← he i hi]
    exact ((ht i (lt_of_lt_of_le hi hN)).2 (hr i hi.le)).2.1
  · intro i hi; rw [← he i hi]
    exact ((ht i (lt_of_lt_of_le hi hN)).2 (hr i hi.le)).2.2

end Outward

end

end SmallParameterStandardMap.R22.Step6
