module

public import SmallParameterStandardMap.Convergence.R22.Step6a3a1_OutwardInduction

@[expose] public section

/-!
# R22 Step 6a3a2. Record comparison and local line error

The common interval ends at the first of the two stops. Both record heights
there exceed 0.959 ℓ. R21 (11) controls the truncated form. A separate
tail bound recovers the form at the prescribed main stop.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step4a
open scoped BigOperators Topology Matrix Classical

noncomputable section

namespace Outward

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

variable {A A' : ℕ → Mat} {dA : ℕ → (ℝ × ℝ) →ₗ[ℝ] Mat} {v w : ℝ × ℝ} {Z : ℕ → ℝ × ℝ}
  {D B K ℓ t a : ℝ} {n n' N : ℕ}

/-- Logarithmic scale t = log |τ|, initial distance a and polynomial prefactors. -/
structure Small (D B K ℓ t a : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ ℓ
  big : 256 ≤ exp (0.001 * ℓ)
  hD : 1 ≤ D
  hB : 2 ≤ B
  hK : 1 ≤ K
  low : -1.8 * ℓ ≤ t
  high : t ≤ -1.6 * ℓ
  ha : 0 ≤ a
  size : a ≤ exp (t + 0.01 * ℓ)
  len : (n : ℝ) ≤ exp (0.001 * ℓ)
  d : 2 * D ^ 2 ≤ exp (0.001 * ℓ)
  b : B ≤ exp (0.001 * ℓ)
  k : K ≤ exp (0.02 * ℓ)

lemma Small.twoD (s : Small D B K ℓ t a n) : 2 * D ≤ exp (0.001 * ℓ) :=
  le_trans (by nlinarith [s.hD] : 2 * D ≤ 2 * D ^ 2) s.d

private lemma Small.diff {p q : ℝ} (s : Small D B K ℓ t a n)
    (hp : p ≤ (102/100 : ℝ) * ℓ)
    (hq : (995/1005 : ℝ) * p - log (2 * D ^ 2) / (1005/1000 : ℝ) ≤ q) :
    K * a * exp ((2020/1000 : ℝ) * p) ≤ (2 * D)⁻¹ * exp ((995/1000 : ℝ) * q) := by
  have hD := s.hD
  have ha := s.ha
  have hlog := Real.log_le_log (by positivity) s.d
  rw [Real.log_exp] at hlog
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp (0.02*ℓ) * exp (t + 0.01*ℓ) * exp ((2020/1000 : ℝ)*p) * exp (0.001*ℓ) := by
      gcongr
      · exact s.k
      · exact s.size
      · exact s.twoD
    _ ≤ _ := by
      simp only [← Real.exp_add,Real.exp_le_exp]
      linarith only [s.nonneg,s.high,hp,hq,hlog]

/-- Comparison in both directions uses the same perturbation estimate. -/
lemma compareRecords (r : Record A v ℓ D n) (r' : Record A' w ℓ D n')
    (s : Small D B K ℓ t (norm2 (Z 0)) n) (hp : Perturb A A' v Z D K (min n n')) :
    (∀ i ≤ min n n', (995/1005 : ℝ) * P A v i - log (2 * D ^ 2) / (1005/1000 : ℝ) ≤ P A' w i) ∧
    0.959 * ℓ ≤ P A v (min n n') ∧ 0.959 * ℓ ≤ P A' w (min n n') := by
  have hD := s.hD
  have hlog := Real.log_le_log (by positivity) s.d
  rw [Real.log_exp] at hlog
  have h₁ : ∀ i ≤ min n n', (995/1005 : ℝ) * P A v i - log (2 * D ^ 2) / (1005/1000 : ℝ) ≤ P A' w i := by
    intro i hi
    obtain ⟨hin,hin'⟩ := le_min_iff.mp hi
    refine outward_record_lower_bound hD r.det r.start (step _ _) (r.decay _ hin) (r'.tr _ hin') ?_
    have hl := Real.log_nonneg (by nlinarith : 1 ≤ 2 * D ^ 2)
    exact (hp.tr i hi).trans (s.diff (r.upper hin) (q := P A v i) (by linarith only [r.nonneg i,hl]))
  refine ⟨h₁,?_⟩
  have h₂ : (995/1005 : ℝ) * P A' w (min n n') - log (2 * D ^ 2) / (1005/1000 : ℝ) ≤
      P A v (min n n') := by
    refine outward_record_lower_bound hD r'.det r'.start (step _ _) (r'.decay _ (min_le_right _ _))
      (r.tr _ (min_le_left _ _)) ?_
    rw [← neg_sub, eucOpNorm_neg]
    exact (hp.tr _ le_rfl).trans (s.diff (r.upper (min_le_left _ _)) (h₁ _ le_rfl))
  have h₃ := h₁ _ le_rfl
  rcases le_total n n' with hn | hn
  · rw [min_eq_left hn] at h₃ ⊢
    constructor <;> linarith only [s.nonneg,r.lo,hlog,h₃]
  · rw [min_eq_right hn] at h₂ ⊢
    constructor <;> linarith only [s.nonneg,r'.lo,hlog,h₂]

set_option maxHeartbeats 800000 in
/-- Absorb the four positive terms in the quantitative form of (11) at cut ℓ/10. -/
private lemma Small.error (s : Small D B K ℓ t a n) (hN : N ≤ n)
    {p q : ℝ} (hp : 0.959*ℓ ≤ p) (hq : 0.959*ℓ ≤ q) :
    let T := D^2 * exp (-(995/1000 : ℝ) * (p+q))
    let d := T + (N:ℝ) * 32 * B^2 * D^3 * (2*D^2) * a
    T + (N:ℝ) * 48 * B^2 * D^3 * (2*D^2) * a * exp (-(970/1000 : ℝ) * (ℓ/10)) +
      (N:ℝ) * (256 * B^3 * D^4 * K * a^2 * exp ((2030/1000 : ℝ) * (ℓ/10)) +
        96 * B^2 * D^4 * K * a * (a + d) * exp ((3030/1000 : ℝ) * (ℓ/10))) ≤ exp (t - 0.04*ℓ) := by
  intro T d
  let X := exp (0.001*ℓ)
  let U := exp (t - 0.05*ℓ)
  have hℓ := s.nonneg
  have hD := s.hD
  have hB := s.hB
  have hK := s.hK
  have ha := s.ha
  have hN' : (N:ℝ) ≤ X := (Nat.cast_le.mpr hN).trans s.len
  have hd : D ≤ X := le_trans (by linarith : D ≤ 2 * D) s.twoD
  have h₂ : 2 * D ^ 2 ≤ X := s.d
  have hb : B ≤ X := s.b
  have hk := s.k
  have hu := s.size
  have hbig : 256 ≤ X := s.big
  have hT : T ≤ U := by
    calc
      T ≤ X^2 * exp (-(995/1000 : ℝ) * (p+q)) := by dsimp [T]; gcongr
      _ ≤ U := by
        simp only [X,U,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
        push_cast; linarith only [s.low,hp,hq,hℓ]
  have hC (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ X) :
      (N:ℝ) * c * B^2 * D^3 * (2*D^2) * a ≤ exp (t + 0.02*ℓ) := by
    calc
      _ ≤ X * X * X^2 * X^3 * X * exp (t + 0.01*ℓ) := by gcongr
      _ ≤ _ := by
        simp only [X,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
        push_cast; linarith
  have had : a + d ≤ exp (t + 0.03*ℓ) := by
    have he : U ≤ exp (t + 0.02*ℓ) := Real.exp_le_exp.mpr (by linarith)
    have he' := hu.trans (Real.exp_le_exp.mpr (show t + 0.01*ℓ ≤ t + 0.02*ℓ by linarith))
    have h3 : 3 ≤ X := by linarith
    calc
      _ ≤ 3 * exp (t + 0.02*ℓ) := by
        dsimp only [d]; linarith only [he',hT,he,hC 32 (by norm_num) (by linarith)]
      _ ≤ X * exp (t + 0.02*ℓ) := by gcongr
      _ ≤ _ := by simp only [X,← Real.exp_add,Real.exp_le_exp]; linarith
  rw [mul_add (N:ℝ)]
  refine le_trans (b := U + U + (U + U)) (add_le_add (add_le_add hT ?_) (add_le_add ?_ ?_)) ?_
  · refine (mul_le_mul_of_nonneg_right (hC 48 (by norm_num) (by linarith)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  · calc
      _ ≤ X * (X * X^3 * X^4 * exp (0.02*ℓ) * exp (t + 0.01*ℓ)^2 * exp ((2030/1000 : ℝ)*(ℓ/10))) := by
        gcongr
      _ ≤ U := by
        simp only [U,X,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
        push_cast; linarith only [s.high,hℓ]
  · calc
      _ ≤ X * (X * X^2 * X^4 * exp (0.02*ℓ) * exp (t + 0.01*ℓ) * exp (t + 0.03*ℓ) *
          exp ((3030/1000 : ℝ)*(ℓ/10))) := by
        have hd0 : 0 ≤ d := by unfold d T; positivity
        have h96 : 96 ≤ X := by linarith
        gcongr
      _ ≤ U := by
        simp only [U,X,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
        push_cast; linarith only [s.high,hℓ]
  · calc
      _ = 4 * U := by ring
      _ ≤ X * U := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ ≤ _ := by simp only [X,U,← Real.exp_add,Real.exp_le_exp]; linarith

private lemma absDet (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have h : det2 u v ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h'

/-- The same bound with j = 0 estimates the entire form. -/
lemma formTail (r : Record A v ℓ D n) (s : Small D B K ℓ t (norm2 (Z 0)) n)
    (ht : Taylor A A' dA Z B n N) {j : ℕ} (hj : j ≤ n) :
    |outwardLocalForm n A dA v (Z 0) - outwardLocalForm j A dA v (Z 0)| ≤
      exp (t + 0.02*ℓ - 0.985 * P A v j) := by
  let f := fun i => det2 (E A v (i+1))
    (matApp (dA i (matApp (outTransfer A 0 i) (Z 0))) (E A v i))
  have hD := s.hD
  have hB := s.hB
  have ha := s.ha
  have hi : ∀ i ∈ Finset.Ico j n,
      |f i| ≤ 16 * B ^ 2 * D ^ 3 * norm2 (Z 0) * exp (-0.985 * P A v j) := by
    intro i h
    obtain ⟨hji,hin⟩ := Finset.mem_Ico.mp h
    have hT := (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_right (r.tr i hin.le) ha)
    have hd := (ht.d2 i hin _).trans (mul_le_mul_of_nonneg_left hT (by positivity))
    refine (absDet _ _).trans ?_
    refine (mul_le_mul (r.decay (i+1) hin) ((norm2_matApp_le_eucOpNorm _ _).trans
      (mul_le_mul hd (r.decay i hin.le) (Real.sqrt_nonneg _) (by positivity)))
      (Real.sqrt_nonneg _) (by positivity)).trans ?_
    calc
      _ = 16 * B^2 * D^3 * norm2 (Z 0) * (exp (-(995/1000 : ℝ) * P A v (i+1)) *
          exp ((1005/1000 : ℝ) * P A v i) * exp (-(995/1000 : ℝ) * P A v i)) := by ring
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have h₁ : P A v j ≤ P A v i := outRecMax_mono _ hji
        have h₂ : P A v i ≤ P A v (i+1) := outRecMax_mono _ (Nat.le_succ _)
        linarith
  have hsum := (Finset.abs_sum_le_sum_abs f (Finset.Ico j n)).trans (Finset.sum_le_sum hi)
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at hsum
  change |-(∑ i ∈ range n, f i) - -(∑ i ∈ range j, f i)| ≤ _
  rw [← Finset.sum_range_add_sum_Ico _ hj,neg_add,add_sub_cancel_left,abs_neg]
  refine hsum.trans ?_
  let X := exp (0.001*ℓ)
  have hn : ((n-j : ℕ):ℝ) ≤ X := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans s.len
  have hc : 16 ≤ X := le_trans (by norm_num : (16:ℝ) ≤ 256) s.big
  have hb : B ≤ X := s.b
  have hd : D ≤ X := le_trans (by linarith : D ≤ 2*D) s.twoD
  have hu := s.size
  calc
    _ ≤ X * (X * X^2 * X^3 * exp (t + 0.01*ℓ) * exp (-0.985 * P A v j)) := by gcongr
    _ ≤ _ := by
      simp only [X,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
      push_cast; linarith only [s.nonneg]

private lemma dotError (hv : norm2 v = 1) (hw : norm2 w = 1)
    (hdot : 0 ≤ v.1*w.1 + v.2*w.2) (L : ℝ) :
    |det2 (v + L • rot90 v) w| ≤ |det2 v w - L| + |L| * |det2 v w| := by
  let c := v.1*w.1 + v.2*w.2
  have hunit (x : ℝ × ℝ) (hx : norm2 x = 1) : x.1 ^ 2 + x.2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hx
    rwa [norm2,Real.sq_sqrt (by unfold normSq2; positivity),one_pow] at h
  have hpyth : c ^ 2 + (det2 v w) ^ 2 = 1 := by
    dsimp [c,det2]; nlinarith [hunit _ hv,hunit _ hw]
  have hc : c ≤ 1 := by nlinarith [sq_nonneg (det2 v w)]
  have hc' : |1-c| ≤ |det2 v w| := by
    have hc₀ : 0 ≤ c := hdot
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]; nlinarith
  rw [show det2 (v + L • rot90 v) w = det2 v w - L + L * (1-c) by
    simp [det2,c,rot90]; ring]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc' (abs_nonneg _)

private lemma oriented (r : Record A v ℓ D n) (r' : Record A' w ℓ D n')
    (s : Small D B K ℓ t (norm2 (Z 0)) n) (hp : Perturb A A' v Z D K (min n n'))
    (ht : Taylor A A' dA Z B n (min n n')) (hdot : 0 ≤ v.1*w.1 + v.2*w.2) :
    |det2 (v + outwardLocalForm n A dA v (Z 0) • rot90 v) w| ≤ exp (t - 0.01*ℓ) := by
  let N := min n n'
  let L := fun j => outwardLocalForm j A dA v (Z 0)
  have hℓ := s.nonneg
  have hn : N ≤ n := min_le_left _ _
  have hn' : N ≤ n' := min_le_right _ _
  obtain ⟨hrec,hP,hP'⟩ := compareRecords r r' s hp
  have h := outward_localForm_quantitative_error (DA := fun i => dA i) (N := N)
    (P_cut := ℓ/10) s.hD s.hB s.hK (by positivity) r.det r.start r'.start
    (by rw [zero,zero]; exact hdot) (step _ _) (step _ _)
    (fun i hi => r.decay i (hi.trans hn)) (fun i hi => r'.decay i (hi.trans hn'))
    (fun i hi => r.tr i (hi.trans hn)) hrec hp.pos hp.lin hp.tr
    (fun i _ => map_sub (dA i)) (fun i hi => ht.d2 i (lt_of_lt_of_le hi hn)) ht.first ht.second
  have hshort : |det2 v w - L N| ≤ exp (t - 0.04*ℓ) := by
    rw [zero,zero] at h
    exact h.trans (s.error hn hP hP')
  have htail := (formTail r s ht hn).trans
    (Real.exp_le_exp.mpr (show t + 0.02*ℓ - 0.985 * P A v N ≤ t - 0.04*ℓ by linarith))
  have hL : |L n| ≤ exp (t + 0.02*ℓ) := by
    have h0 := formTail r s ht (Nat.zero_le n)
    rw [show outwardLocalForm 0 A dA v (Z 0) = 0 by simp [outwardLocalForm], sub_zero] at h0
    exact h0.trans (Real.exp_le_exp.mpr (by linarith [r.nonneg 0]))
  have herr : |det2 v w - L n| ≤ 2 * exp (t - 0.04*ℓ) := by
    rw [two_mul,← sub_sub_sub_cancel_right (det2 v w) (L n) (L N)]
    exact (abs_sub _ _).trans (add_le_add hshort htail)
  have hd : |det2 v w| ≤ 3 * exp (t + 0.02*ℓ) := by
    have he := Real.exp_le_exp.mpr (show t - 0.04*ℓ ≤ t + 0.02*ℓ by linarith)
    have h' := abs_add_le (det2 v w - L n) (L n)
    rw [sub_add_cancel] at h'; linarith
  have hsq : exp (t + 0.02*ℓ) * (3 * exp (t + 0.02*ℓ)) ≤ 3 * exp (t - 0.04*ℓ) := by
    rw [mul_left_comm,← Real.exp_add]
    gcongr; linarith only [s.high,hℓ]
  refine (dotError r.unit r'.unit hdot (L n)).trans
    ((add_le_add herr ((mul_le_mul hL hd (abs_nonneg _) (exp_pos _).le).trans hsq)).trans ?_)
  rw [← add_mul]
  calc
    _ ≤ exp (0.001*ℓ) * exp (t - 0.04*ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith [s.big]) (exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith

private lemma Record.flip (r : Record A v ℓ D n) : Record A (-v) ℓ D n := by
  have h : ∀ i, norm2 (E A (-v) i) = norm2 (E A v i) := by
    intro i
    rw [show E A (-v) i = -E A v i by ext <;> simp [E,matApp] <;> ring, norm2_neg_eq]
  have hp : P A (-v) = P A v := by funext i; simp only [P,outRecMax,h]
  refine ⟨r.det,by rw [norm2_neg_eq,r.unit],by rw [hp]; exact r.lo,by rw [hp]; exact r.hi,
    fun i hi => ?_,fun i hi => ?_,by rw [hp]; exact r.len,r.mat⟩
  · rw [hp,h]; exact r.decay i hi
  · rw [hp]; exact r.tr i hi

/-- The final line comparison is independent of orientation at the comparison start. -/
theorem lineError (r : Record A v ℓ D n) (r' : Record A' w ℓ D n')
    (s : Small D B K ℓ t (norm2 (Z 0)) n) (hp : Perturb A A' v Z D K (min n n'))
    (ht : Taylor A A' dA Z B n (min n n')) :
    |det2 (v + outwardLocalForm n A dA v (Z 0) • rot90 v) w| ≤ exp (t - 0.01*ℓ) := by
  rcases le_total 0 (v.1*w.1 + v.2*w.2) with h | h
  · exact oriented r r' s hp ht h
  have hneg (u : ℝ × ℝ) : det2 u (-w) = -det2 u w := by simp [det2]; ring
  have h' := oriented r r'.flip s hp ht (by simp only [Prod.fst_neg,Prod.snd_neg]; linarith)
  rwa [hneg,abs_neg] at h'

end Outward

end

end SmallParameterStandardMap.R22.Step6
