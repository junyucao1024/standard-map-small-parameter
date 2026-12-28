module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cOut_Time

@[expose] public section

/-!
# R18 Step 9c. Comparing outward records after a bounded date shift

A shift can discard or insert a short initial segment. Its height bound controls the
difference of the two running records, including when the shifted path has yet to reach
the original endpoint.
-/

namespace SmallParameterStandardMap.TwoPeak.R18.Outward

noncomputable section

def shiftedTime (T M : ℝ) (K : ℕ) : ℝ := T * (M + 1) ^ 2 + K

lemma shiftedTime_ge_one {T M : ℝ} (hT : 1 ≤ T) (hM : 1 ≤ M) (K : ℕ) :
    1 ≤ shiftedTime T M K :=
  le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hT
    (one_le_pow₀ (by linarith : 1 ≤ M + 1))) (Nat.cast_nonneg _)

private lemma shifted_time {T M R P : ℝ} {K u v : ℕ} (hT : 1 ≤ T) (hM : 1 ≤ M)
    (hR : 0 ≤ R) (hP : 0 ≤ P) (hRP : R ≤ P + M) (hu : u ≤ v + K)
    (hv : (v : ℝ) ≤ T * (2 + R) ^ (4 / 3 : ℝ)) :
    (u : ℝ) ≤ shiftedTime T M K * (2 + P) ^ (4 / 3 : ℝ) := by
  have h1 : 1 ≤ (2 + P) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hp : (2 + R) ^ (4 / 3 : ℝ) ≤ (M + 1) ^ 2 * (2 + P) ^ (4 / 3 : ℝ) := by
    calc
      _ ≤ ((M + 1) * (2 + P)) ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by nlinarith) (by norm_num)
      _ = (M + 1) ^ (4 / 3 : ℝ) * (2 + P) ^ (4 / 3 : ℝ) :=
        Real.mul_rpow (by linarith) (by linarith)
      _ ≤ _ := by
        rw [← Real.rpow_two]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  unfold shiftedTime
  rw [add_mul, mul_assoc]
  exact (show (u : ℝ) ≤ (v : ℝ) + K by exact_mod_cast hu).trans
    (add_le_add (hv.trans (mul_le_mul_of_nonneg_left hp (by linarith)))
      (le_mul_of_one_le_right (Nat.cast_nonneg _) h1))

/-- The shifted drop is normalized to vanish at the new initial date. The shift only
costs a fixed additive error in the drop estimate and a fixed factor in the time estimate. -/
lemma shifted_stop {A M T ℓ : ℝ} {o s : ℤ} {K i : ℕ} {a : ℤ → ℝ} (goNeg : Bool)
    (hA : 0 ≤ A) (hM : 1 ≤ M) (hT : 1 ≤ T) (hℓ : 100 * (M + 1) ≤ ℓ)
    (hs : (s - o).natAbs ≤ K) (ha : 0 ≤ a o)
    (hnear : ∀ z : ℤ, (z - o).natAbs ≤ K → |a z| ≤ M)
    (htop : (99 / 100 : ℝ) * ℓ ≤ a (date goNeg o i))
    (hgood : ∀ v ≤ i,
      let R := record (a ∘ date goNeg o) v
      R - a (date goNeg o v) ≤ (1 / 1000 : ℝ) * R + A ∧
        (v : ℝ) ≤ T * (2 + R) ^ (4 / 3 : ℝ)) :
    let f := fun u => a (date goNeg s u) - a s
    ∃ n : ℕ, (98 / 100 : ℝ) * ℓ ≤ f n ∧ ∀ u ≤ n,
      record f u - f u ≤ (1 / 1000 : ℝ) * record f u + (A + 4 * M) ∧
      (u : ℝ) ≤ shiftedTime T M K * (2 + record f u) ^ (4 / 3 : ℝ) := by
  intro f
  let δ := if goNeg then o - s else s - o
  have hδ : δ.natAbs ≤ K := by unfold δ; cases goNeg <;> simp <;> omega
  have hsi : δ ≤ (i : ℤ) := by
    by_contra! hlt
    have hn := hnear (date goNeg o i) (by unfold date; cases goNeg <;> simp <;> omega)
    linarith only [htop, (abs_le.mp hn).2, hℓ, hM]
  let n := ((i : ℤ) - δ).toNat
  have heq : date goNeg s n = date goNeg o i := by
    dsimp only [date, n, δ] at hsi ⊢
    cases goNeg <;> simp at hsi ⊢ <;> omega
  obtain ⟨hsl, hsu⟩ := abs_le.mp (hnear s hs)
  refine ⟨n, ?_, ?_⟩
  · unfold f
    rw [heq]
    linarith only [htop, hsu, hℓ]
  intro u hu
  let v := ((u : ℤ) + δ).toNat
  let g := a ∘ date goNeg o
  have hvi : v ≤ i := by unfold n at hu; unfold v; omega
  have hR : 0 ≤ record g v :=
    (show 0 ≤ g 0 by simpa [g, date] using ha).trans (le_record (Nat.zero_le _))
  have hP : 0 ≤ record f u :=
    (show 0 ≤ f 0 by simp [f, date]).trans (le_record (Nat.zero_le _))
  have hnearS (j : ℕ) (hj : (j : ℤ) + δ < 0) : |a (date goNeg s j)| ≤ M := by
    apply hnear
    dsimp only [date, δ] at hj ⊢
    cases goNeg <;> simp at hj ⊢ <;> omega
  have hmatch (j l : ℕ) (hj : (j : ℤ) + δ = l) : f j = g l - a s := by
    have he : date goNeg s j = date goNeg o l := by
      dsimp only [date, δ] at hj ⊢
      cases goNeg <;> simp at hj ⊢ <;> omega
    simp only [f, g, Function.comp_apply, he]
  have hRP : record g v ≤ record f u + M := by
    apply record_le
    intro l hl
    by_cases h : δ ≤ (l : ℤ) ∧ l ≠ 0
    · let j := ((l : ℤ) - δ).toNat
      have hju : j ≤ u := by unfold v at hl; unfold j; omega
      have hj := le_record (a := f) hju
      rw [hmatch j l (by unfold j; omega)] at hj
      linarith only [hj, hsu]
    · have hn : |g l| ≤ M := hnear (date goNeg o l) (by unfold date; cases goNeg <;> simp <;> omega)
      linarith only [hP, (abs_le.mp hn).2]
  refine ⟨?_, shifted_time hT hM hR hP hRP (by unfold v; omega) (hgood v hvi).2⟩
  by_cases h : 0 ≤ (u : ℤ) + δ
  · have hPR : record f u ≤ record g v + 2 * M := by
      apply record_le
      intro j hj
      by_cases hj' : 0 ≤ (j : ℤ) + δ
      · let l := ((j : ℤ) + δ).toNat
        rw [hmatch j l (by unfold l; omega)]
        have hle : l ≤ v := by unfold l v; omega
        linarith only [le_record (a := g) hle, hsl, hM]
      · linarith only [show f j = a (date goNeg s j) - a s from rfl,
          (abs_le.mp (hnearS j (by omega))).2, hsl, hR]
    rw [hmatch u v (by unfold v; omega)]
    have hd : record g v - g v ≤ (1 / 1000 : ℝ) * record g v + A := (hgood v hvi).1
    linarith only [hPR, hRP, hsu, hd, hM]
  · have hall : ∀ j ≤ u, -2 * M ≤ f j ∧ f j ≤ 2 * M := by
      intro j hj
      obtain ⟨hl, hh⟩ := abs_le.mp (hnearS j (by omega))
      unfold f
      constructor <;> linarith only [hl, hh, hsl, hsu]
    have hle : record f u ≤ 2 * M := record_le fun j hj => (hall j hj).2
    linarith only [hle, (hall u le_rfl).1, hA, hP]

/-- Stop at the first actual drop reaching `0.98 ℓ`. A one-step estimate before that
crossing controls its overshoot and hence the supremum through the crossing. -/
lemma first_record {f : ℕ → ℝ} {ℓ : ℝ} {n : ℕ} (hℓ : 0 < ℓ) (h0 : f 0 = 0)
    (htop : (98 / 100 : ℝ) * ℓ ≤ f n)
    (hjump : ∀ u < n, record f u ≤ (98 / 100 : ℝ) * ℓ →
      f (u + 1) - f u ≤ (4 / 100 : ℝ) * ℓ) :
    ∃ m ≤ n, (97 / 100 : ℝ) * ℓ ≤ record f m ∧ record f m ≤ (102 / 100 : ℝ) * ℓ := by
  classical
  have hex : ∃ j, (98 / 100 : ℝ) * ℓ ≤ f j := ⟨n, htop⟩
  let m := Nat.find hex
  have hm : m ≤ n := Nat.find_min' hex htop
  have hfm : (98 / 100 : ℝ) * ℓ ≤ f m := Nat.find_spec hex
  have hprev : ∀ j < m, f j < (98 / 100 : ℝ) * ℓ :=
    fun _ hj => not_le.mp (Nat.find_min hex hj)
  have hm0 : m ≠ 0 := by intro he; rw [he, h0] at hfm; linarith
  refine ⟨m, hm, (show (97 / 100 : ℝ) * ℓ ≤ f m by linarith).trans (le_record le_rfl), ?_⟩
  have hj := hjump (m - 1) (by omega) (record_le fun j hj => (hprev j (by omega)).le)
  rw [Nat.sub_add_cancel (by omega)] at hj
  apply record_le
  intro j hjm
  rcases hjm.eq_or_lt with rfl | hlt
  · linarith [hprev (m - 1) (by omega)]
  · linarith [hprev j hlt]

end

end SmallParameterStandardMap.TwoPeak.R18.Outward
