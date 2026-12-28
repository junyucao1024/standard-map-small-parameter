module

public import SmallParameterStandardMap.TwoPeak.R18.Step8b2a_ValleyAveraging

@[expose] public section

/-!
# R18 Step 9c. Outward stopping times on the trimmed band

The auxiliary offset in the valley selection can have a different depth constant from the
current offset. Apply the auxiliary depth bound to a longer interval before testing for a
dyadic failure at the current offset. This gives a time bound with constants independent
of the valley, its offset, the temporal orientation and the stage.
-/

namespace SmallParameterStandardMap.TwoPeak.R18.Outward

open MeasureTheory Set SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal

noncomputable section

def date (goNeg : Bool) (o : ℤ) (u : ℕ) : ℤ :=
  if goNeg then o - (u : ℤ) else o + (u : ℤ)

def record (a : ℕ → ℝ) (u : ℕ) : ℝ :=
  (Finset.range (u + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩ a

lemma le_record {a : ℕ → ℝ} {v u : ℕ} (hv : v ≤ u) : a v ≤ record a u :=
  Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hv))

lemma record_le {a : ℕ → ℝ} {u : ℕ} {b : ℝ} (h : ∀ v ≤ u, a v ≤ b) : record a u ≤ b :=
  Finset.sup'_le _ _ fun v hv => h v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv))

/-- Rescale the time interval so its depth at constant `B₀` dominates the depth needed
for every current constant `B ≥ 1`. -/
def dilation (B₀ : ℝ) : ℕ := ⌈(B₀ * (B₀ + 1)) ^ (5 / 4 : ℝ)⌉₊ + 1

private lemma rescale_depth {B B₀ A b₀ : ℝ} (hB : 1 ≤ B) (hB₀ : 1 ≤ B₀)
    (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (q : ℕ)
    (h : (((dilation B₀ * q / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / B₀ - B₀ - A ≤ b₀) :
    (((q / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / B - B - A ≤ b₀ := by
  by_cases hq : q / 2 = 0
  · rw [hq, Nat.cast_zero, Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0), zero_div]
    linarith
  let X := ((q / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq) (by norm_num)
  have hd : B₀ * (B₀ + 1) ≤ (dilation B₀ : ℝ) ^ (4 / 5 : ℝ) := by
    have hd' : (B₀ * (B₀ + 1)) ^ (5 / 4 : ℝ) ≤ (dilation B₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have hh := Real.rpow_le_rpow (by positivity) hd' (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rwa [← Real.rpow_mul (by positivity), show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num,
      Real.rpow_one] at hh
  have hscale : X + B₀ ≤ (((dilation B₀ * q / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / B₀ := by
    rw [le_div_iff₀ (by linarith : 0 < B₀)]
    calc
      (X + B₀) * B₀ ≤ (B₀ * (B₀ + 1)) * X := by
        nlinarith [mul_nonneg (sq_nonneg B₀) (sub_nonneg.mpr hX)]
      _ ≤ (dilation B₀ : ℝ) ^ (4 / 5 : ℝ) * X :=
        mul_le_mul_of_nonneg_right hd (by linarith)
      _ = (((dilation B₀ * (q / 2) : ℕ) : ℝ)) ^ (4 / 5 : ℝ) := by
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (Nat.mul_div_le_mul_div_assoc _ _ _)) (by norm_num)
  have hdiv : X / B ≤ X := div_le_self (by linarith) hB
  linarith only [h, hscale, hdiv, hB]

def timeScale (B₀ : ℝ) (m₀ : ℕ) : ℝ :=
  (dilation B₀ : ℝ) * (((2 ^ m₀ + 2 : ℕ) : ℝ) + 1)

lemma timeScale_ge_one (B₀ : ℝ) (m₀ : ℕ) : 1 ≤ timeScale B₀ m₀ :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos _)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ m₀ + 2)])

private lemma time_bound {B B₀ A b₀ : ℝ} {m₀ i : ℕ} {a : ℕ → ℝ}
    (hB : 1 ≤ B) (hB₀ : 1 ≤ B₀) (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (ha : 0 ≤ a 0)
    (hdepth : ∀ q < i, (((q / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / B₀ - B₀ - A ≤ b₀)
    (hdrop : ∀ u ≤ i, record a u - a u ≤ (1 / 1000 : ℝ) * record a u + A)
    (hgood : ∀ m ≥ m₀,
      ((((2 ^ m / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / B - B - A ≤ b₀) →
      (∀ j ≤ 2 ^ m, -A ≤ a j ∧ a j < ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ)) → False) :
    ∀ u ≤ i, (u : ℝ) ≤ timeScale B₀ m₀ * (2 + record a u) ^ (4 / 3 : ℝ) := by
  let d := dilation B₀
  have hd : 0 < d := Nat.succ_pos _
  have hR : ∀ u, 0 ≤ record a u := fun u => ha.trans (le_record (Nat.zero_le _))
  have hrec : ∀ m ≥ m₀, 2 ^ m < i / d → (2 ^ m : ℝ) ^ (3 / 4 : ℝ) ≤ record a (2 ^ m) := by
    intro m hm hq
    have hq' : d * 2 ^ m < i :=
      (Nat.mul_lt_mul_of_pos_left hq hd).trans_le (Nat.mul_div_le _ _)
    by_contra! hlow
    apply hgood m hm (rescale_depth hB hB₀ hA hb₀ _ (hdepth _ hq'))
    intro j hj
    have hji := hj.trans (hq.le.trans (Nat.div_le_self _ _))
    refine ⟨by linarith only [hdrop j hji, hR j], ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (le_record hj).trans_lt hlow
  intro u hu
  have hu' := outward_time_bound_of_no_dyadic_fail hrec ha (u / d) (Nat.div_le_div_right hu)
  have hr : record a (u / d) ≤ record a u :=
    record_le fun _ hv => le_record (hv.trans (Nat.div_le_self _ _))
  have hp := Real.rpow_le_rpow (by linarith [hR (u / d)]) (add_le_add_right hr 2)
    (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have h1 : 1 ≤ (2 + record a u) ^ (4 / 3 : ℝ) :=
    Real.one_le_rpow (by linarith [hR u]) (by norm_num)
  calc
    (u : ℝ) ≤ (d : ℝ) * (((u / d : ℕ) : ℝ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ u hd).le
    _ ≤ _ := by
      rw [timeScale, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [add_mul, one_mul]
      exact add_le_add (hu'.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))) h1

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}

/-- The trimmed band gives `b₀ < 64 ℓ`, so the stop in Step 8a2a reaches at least `0.99 ℓ`. -/
lemma offset_stop (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D B A C₄ B₀ A₀ C₄₀ ρ β : ℝ} {GoodDisk GoodDisk₀ : Set Torus} {m₀ m₀₀ : ℕ}
    {x : LiftState Torus} {x_off : ℝ}
    (hD : 1 ≤ D) (hB : 1 ≤ B) (hA : 0 ≤ A) (hB₀ : 1 ≤ B₀)
    (hx : x ∈ GoodValleySelection SD SL D GoodDisk₀ B₀ A₀ C₄₀ m₀₀ ρ β)
    (hq : (x, x_off) ∈ GoodOffsetSet SD SL D GoodDisk B A C₄ m₀)
    (htrim : (x, x_off) ∈ TrimmedOffsetDom SL) (goNeg : Bool)
    (ha0 : 0 ≤ -x_off - SL.H x (lowerEndDate SL goNeg (x, x_off))) :
    let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    let ℓ := lowerBinEdge b₀ - x_off
    let a := fun u => -x_off - SL.H x (date goNeg (lowerEndDate SL goNeg (x, x_off)) u)
    dyadicBand b₀ / 32 < ℓ ∧ ∃ i : ℕ, (99 / 100 : ℝ) * ℓ ≤ a i ∧
      ∀ u ≤ i, record a u - a u ≤ (1 / 1000 : ℝ) * record a u + A ∧
        (u : ℝ) ≤ timeScale B₀ m₀ * (2 + record a u) ^ (4 / 3 : ℝ) := by
  intro b₀ ℓ a
  obtain ⟨hinj, hrise, htop, _, _, _, _, haux, _⟩ := hx
  obtain ⟨t, htlo, hthi, ht⟩ := nonempty_of_measure_ne_zero haux.ne'
  have hb₀ : 1 ≤ b₀ := by
    have h := ENNReal.toReal_strict_mono htop.ne hrise
    rw [ENNReal.toReal_ofReal (by exact le_trans (by norm_num) (le_max_right _ _))] at h
    exact hD.trans ((le_max_left _ _).trans h.le)
  obtain ⟨hband, _, hband', _⟩ := dyadicBand_spec hb₀
  have hedge := (lowerBinEdge_spec hb₀).2
  change (1 / 32 : ℝ) * dyadicBand b₀ < x_off ∧
    x_off < lowerBinEdge b₀ - (1 / 32 : ℝ) * dyadicBand b₀ at htrim
  have hℓ : dyadicBand b₀ / 32 < ℓ := by unfold ℓ; linarith [htrim.2]
  have hdom : ∀ s : ℝ, 0 < s → s < b₀ → (x, s) ∈ valleyDom SL D := by
    intro s hs hs'
    refine ⟨(ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans_lt hrise, hs, ?_⟩
    change ENNReal.ofReal s < valleySmallerRise (SL.H x) x.2.2
    rw [← ENNReal.ofReal_toReal htop.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans hs')).mpr hs'
  obtain ⟨hfin, hN, hno, _, _, hover, _, htime⟩ := hq
  obtain ⟨hfin', hN', hno', _, hbase, _⟩ := ht
  obtain ⟨i, hstop, _, _, hdrop, hdepth⟩ := outward_drop_bound_of_aux_and_no_overlap SL
    (θ := 1 / 6400) (β := 1 / 1000) (x_off := x_off) (x_aux := t)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hinj
    (hdom _ (by linarith [htrim.1]) (by linarith [htrim.2])) hfin hno hN
    (by linarith only [htrim.1, hband', hband]) (by linarith only [htrim.2, hband', hedge, hband])
    (hdom _ (by linarith only [htlo, hb₀]) (by linarith only [hthi, hb₀])) hfin' hno' hN'
    (by linarith only [htlo]) (by linarith only [hthi]) hover goNeg
  refine ⟨hℓ, i, ?_, ?_⟩
  · change b₀ - x_off - (1 / 6400 : ℝ) * b₀ ≤ a i at hstop
    unfold ℓ at hℓ ⊢
    linarith only [hstop, hℓ, hband', hedge]
  have ha : 0 ≤ a 0 := by simpa [a, date] using ha0
  have ht := time_bound (a := a) (i := i) (b₀ := b₀) (m₀ := m₀) hB hB₀ hA
    (zero_le_one.trans hb₀) ha (hdepth B₀ hB₀ hbase.2.2.2.2.2.2.2.2.2)
    (fun u hu => (hdrop u hu).2) (by
      intro m hm hdep hall
      have hg : (x, x_off) ∉ OutwardTimeFail SL D B A goNeg (2 ^ m) := by
        cases goNeg
        · exact (htime m hm).1
        · exact (htime m hm).2
      exact hg ⟨hfin, hN, hno, hinj, hdep, hall⟩)
  exact fun u hu => ⟨(hdrop u hu).2, ht u hu⟩

end

end SmallParameterStandardMap.TwoPeak.R18.Outward
