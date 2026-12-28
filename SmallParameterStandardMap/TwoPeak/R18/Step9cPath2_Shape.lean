module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cPath1_Defs

@[expose] public section

/-!
# R18 Step 9c. Shape on a single temporal side

The reference estimate is only needed on the side containing the chosen date.
Outside the reference pair, minimize the rank between that date and the higher
peak. The minimum is below the reference level, so the overlap exclusion controls
its rise. This argument works for either peak and includes the terminal overshoot.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
variable {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s} {q : LiftState Torus × ℝ}
    {x : LiftState Torus} {D : ℝ}

/-- Relative height is negative at the ends and positive at every interior date. -/
private lemma path_interval (hD : 0 ≤ D) (hdom : q ∈ valleyDom SL D)
    (hf : lowerPairFinite SL q) (hn : ∀ t, SL.H q.1 t ≠ -q.2) :
    let L := lowerEndDate SL true q
    let R := lowerEndDate SL false q
    SL.H q.1 L < -q.2 ∧ SL.H q.1 R < -q.2 ∧
      ∀ i : ℤ, L < i → i < R → 0 < q.2 + SL.H q.1 i := by
  let l := firstDropSide (SL.H q.1) (-1) q.2
  let r := firstDropSide (SL.H q.1) 1 q.2
  let p := lowerPairMap SL q
  have hlag : pairLag (SL.H p.1) p.2 = l + r := (lowerPairMap_spec SL hD hdom hf hn).2.2.1
  have hp := isFinitePair_pairLag (show 2 ≤ pairLag (SL.H p.1) p.2 by
    have hl : 1 ≤ l := hf.1
    have hr : 1 ≤ r := hf.2
    omega)
  have heq (i : ℤ) : SL.H p.1 i - p.2 = SL.H q.1 (i - (l : ℤ)) + q.2 := lowerPairMap_H_sub SL q i
  change SL.H q.1 (-(l : ℤ)) < -q.2 ∧ SL.H q.1 (r : ℤ) < -q.2 ∧
    ∀ i : ℤ, -(l : ℤ) < i → i < (r : ℤ) → _
  refine ⟨?_, ?_, fun i h₁ h₂ => ?_⟩
  · have h := heq 0
    rw [SL.H_zero, zero_sub, zero_sub] at h
    linarith [hp.2.1]
  · have h := heq (pairLag (SL.H p.1) p.2 : ℤ)
    rw [show (pairLag (SL.H p.1) p.2 : ℤ) - (l : ℤ) = (r : ℤ) by omega] at h
    linarith [hp.2.2.1]
  · let j := (i + (l : ℤ)).toNat
    have hj : (j : ℤ) - (l : ℤ) = i := by dsimp [j]; omega
    have h := heq (j : ℤ)
    rw [hj] at h
    linarith [hp.2.2.2 j (by omega) (by omega)]

/-- Lexicographic minimum and its rise on an arbitrary integer interval. -/
private lemma path_minimum (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (hinj : Function.Injective x.2.2) (P t : ℤ) :
    ∃ w : ℤ, min P t ≤ w ∧ w ≤ max P t ∧
      (∀ s : ℤ, min P t ≤ s → s ≤ max P t → s ≠ w → lexLt (SL.H x) x.2.2 w s) ∧
      (∀ s : ℤ, min P t ≤ s → s ≤ max P t → SL.H x w ≤ SL.H x s) ∧
      (w ≠ P → w ≠ t → ENNReal.ofReal (min (SL.H x P) (SL.H x t) - SL.H x w) ≤
        valleyRiseAt SL x w) := by
  let a := min P t
  let n := (max P t - a).toNat
  have hn : (n : ℤ) + a = max P t := by dsimp [n, a]; omega
  have hinj' : Function.Injective (liftShiftZ a x).2.2 := fun i j hij =>
    add_right_cancel (hinj (show x.2.2 (i + a) = x.2.2 (j + a) from hij))
  obtain ⟨j, hj, hmin⟩ := exists_lexMin_finset (H := SL.H (liftShiftZ a x)) hinj'
    (show (Finset.Icc 0 n).Nonempty from ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩)
  rw [Finset.mem_Icc] at hj
  let w := (j : ℤ) + a
  have hw : min P t ≤ w ∧ w ≤ max P t := by dsimp [w, a] at *; omega
  have hlex (s : ℤ) (hs : min P t ≤ s) (hs' : s ≤ max P t) (hne : s ≠ w) :
      lexLt (SL.H x) x.2.2 w s := by
    let i := (s - a).toNat
    have hi : (i : ℤ) + a = s := by dsimp [i, a]; omega
    have h := hmin i (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) (by dsimp [w] at hne; omega)
    rwa [lexLt_shiftZ, hi] at h
  refine ⟨w, hw.1, hw.2, hlex, ?_, ?_⟩
  · intro s h₁ h₂
    by_cases h : s = w
    · exact h ▸ le_rfl
    rcases hlex s h₁ h₂ h with h' | ⟨h', _⟩
    · exact h'.le
    · exact h'.le
  · intro hwP hwt
    have hj' : 0 < j ∧ j < n := by dsimp [w, a] at *; omega
    have hr := valleyRiseAt_ge_of_lexMin SL (liftShiftZ a x) hj'.1 hj'.2
      (fun i hi hi' => hmin i (Finset.mem_Icc.mpr ⟨hi, hi'⟩))
    have hends : min (SL.H x a) (SL.H x (max P t)) = min (SL.H x P) (SL.H x t) := by
      rcases le_total P t with h | h <;> simp [a, h, min_comm]
    rw [valleyRiseAt, liftShiftZ_add, H_shiftZ, H_shiftZ, H_shiftZ,
      Nat.cast_zero, zero_add, hn, min_sub_sub_right, hends, sub_sub_sub_cancel_right] at hr
    exact hr

variable {B₀ G₀ : Set Torus} {C₀ C₃₀ C₄₀ a d ρ β : ℝ} {m₀₀ : ℕ}

/-- Translate the side-specific reference estimate into valley dates. -/
lemma path_reference_side (hD : 1 ≤ D) (ha : 1 < a) (hd : 0 ≤ d) (hdD : d ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hx : x ∈ R15ValleySelection SD SL D B₀ G₀ C₀ C₃₀ C₄₀ m₀₀ a d ρ β)
    (dir : ℤ) (hdir : dir = -1 ∨ dir = 1) :
    let y₀ := ρ * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal
    let L := lowerEndDate SL true (x, y₀)
    let R := lowerEndDate SL false (x, y₀)
    let J := sidePeakDate (SL.H x) x.2.2 dir
    L < J ∧ J < R ∧
    (∀ i : ℤ, L < i → i < R → (if dir = -1 then i ≤ 0 else 0 ≤ i) →
      ∀ s : ℤ, min J i ≤ s → s ≤ max J i →
        y₀ + SL.H x i ≤ (1 + 1 / a) * (y₀ + SL.H x s) + d) ∧
    (∀ y B : ℝ, y₀ ≤ y / 12 → d ≤ B → PathInner SL (x, y) J B) := by
  intro y₀ L R J
  let l := firstDropSide (SL.H x) (-1) y₀
  let r := firstDropSide (SL.H x) 1 y₀
  let j := (J + (l : ℤ)).toNat
  have h := r15Valley_ref_shape hD ha hd hdD hρ hx
  obtain ⟨hj, hj₁, hj₂, hside, hnn, hshape⟩ := h.2.2.2.2 dir hdir
  change (j : ℤ) = J + (l : ℤ) at hj
  change 1 ≤ j at hj₁
  change j < l + r at hj₂
  change if dir = -1 then j < l else l < j at hside
  have hL : L = -(l : ℤ) := rfl
  have hR : R = (r : ℤ) := rfl
  have hshape' (i : ℤ) (hi : L < i) (hi' : i < R) (hsi : if dir = -1 then i ≤ 0 else 0 ≤ i)
      (s : ℤ) (hs : min J i ≤ s) (hs' : s ≤ max J i) :
      y₀ + SL.H x i ≤ (1 + 1 / a) * (y₀ + SL.H x s) + d := by
    let k := (i + (l : ℤ)).toNat
    let v := (s + (l : ℤ)).toNat
    have hk : (k : ℤ) - (l : ℤ) = i := by dsimp [k]; omega
    have hv : (v : ℤ) - (l : ℤ) = s := by dsimp [v]; omega
    have hb : if dir = -1 then 1 ≤ k ∧ k ≤ l else l ≤ k ∧ k < l + r := by
      split_ifs at hsi ⊢ <;> omega
    have ht := hshape k hb v (show inSeg j k v by unfold inSeg; omega)
    rw [lowerPairMap_H_sub, lowerPairMap_H_sub] at ht
    change SL.H x ((k : ℤ) - (l : ℤ)) + y₀ ≤ (1 + 1 / a) *
      (SL.H x ((v : ℤ) - (l : ℤ)) + y₀) + d at ht
    rwa [hk, hv, add_comm _ y₀, add_comm (SL.H x s)] at ht
  have hnn' (t : ℤ) (ht : min 0 J ≤ t) (ht' : t ≤ max 0 J) : 0 ≤ SL.H x t := by
    let k := (t + (l : ℤ)).toNat
    have hk : (k : ℤ) - (l : ℤ) = t := by dsimp [k]; omega
    have hv := hnn k (show inSeg j l k by unfold inSeg; omega)
    rw [lowerPairMap_H_sub] at hv
    change y₀ ≤ SL.H x ((k : ℤ) - (l : ℤ)) + y₀ at hv
    rw [hk] at hv
    linarith
  refine ⟨by omega, by omega, hshape', fun y B hy hB t ht ht' => ⟨hnn' t ht ht', ?_⟩⟩
  intro s hs hs'
  have hl : 1 ≤ l := h.2.1
  have hr : 1 ≤ r := h.2.2.1
  have htS : if dir = -1 then t ≤ 0 else 0 ≤ t := by split_ifs at hside ⊢ <;> omega
  have ht₀ := hshape' t (by omega) (by omega) htS s hs hs'
  have h₀ : 0 < y₀ := h.1.2.1
  have hs₀ := hnn' s (by omega) (by omega)
  have hmul := mul_le_mul_of_nonneg_right
    (show 1 + 1 / a ≤ 2 by linarith [(div_lt_one (by linarith : 0 < a)).mpr ha])
    (show 0 ≤ y₀ + SL.H x s by linarith)
  change SL.H x t ≤ 2 * SL.H x s + y / 12 + B
  linarith

variable {GoodDisk : Set Torus} {C_B C₃ C₄ y : ℝ} {m₀ : ℕ}

/-- The side peak bounds every height in the open piece, on either side of the valley. -/
lemma path_peak_side (hD : 0 ≤ D) (hdom : q ∈ valleyDom SL D)
    (hg : q ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀)
    (dir : ℤ) (hdir : dir = -1 ∨ dir = 1) :
    let L := lowerEndDate SL true q
    let R := lowerEndDate SL false q
    let J := sidePeakDate (SL.H q.1) q.1.2.2 dir
    (if dir = -1 then L < J ∧ J < 0 else 0 < J ∧ J < R) ∧
    (∀ t : ℤ, L < t → t < R → (if dir = -1 then t ≤ 0 else 0 ≤ t) →
      SL.H q.1 t ≤ SL.H q.1 J) := by
  intro L R J
  let l := firstDropSide (SL.H q.1) (-1) q.2
  let r := firstDropSide (SL.H q.1) 1 q.2
  let p := lowerPairMap SL q
  have hL : L = -(l : ℤ) := rfl
  have hR : R = (r : ℤ) := rfl
  have hinj := hg.2.2.2.1
  have hlag : pairLag (SL.H p.1) p.2 = l + r :=
    (lowerPairMap_spec SL hD hdom hg.1 hg.2.2.1).2.2.1
  have hpk := lowerPair_peaks_and_piece_shape SL hD hdom hinj hg.1 hg.2.2.1 hg.2.1
  have hdist : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dir ∧
      firstLowerDist (SL.H q.1) q.1.2.2 dir ≤ firstDropSide (SL.H q.1) dir q.2 := by
    rcases hdir with rfl | rfl
    · exact hpk.1
    · exact hpk.2.1
  have hsp := sidePeakDate_spec hdir hinj (SL.H_zero q.1) hdist.1
  obtain ⟨k, hk₁, hk₂, hk⟩ := hsp.1
  have hkd := hk₂.trans_le hdist.2
  change J = dir * (k : ℤ) at hk
  constructor
  · rcases hdir with rfl | rfl
    · change k < l at hkd
      simp only [↓reduceIte]; omega
    · change k < r at hkd
      simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]; omega
  intro t ht ht' hts
  by_cases ht0 : t = 0
  · rw [ht0, SL.H_zero]; exact hsp.2.2.1
  by_cases htJ : t = J
  · exact htJ ▸ le_rfl
  let i := (t + (l : ℤ)).toNat
  have hi : (i : ℤ) - (l : ℤ) = t := by dsimp [i]; omega
  have ht_le (j : ℕ) (hj : (j : ℤ) - (l : ℤ) = J)
      (hlex : lexLt (SL.H p.1) p.1.2.2 (i : ℤ) (j : ℤ)) : SL.H q.1 t ≤ SL.H q.1 J := by
    change lexLt (SL.H (liftShiftZ (-(l : ℤ)) q.1)) (liftShiftZ (-(l : ℤ)) q.1).2.2 _ _ at hlex
    rw [lexLt_shiftZ, ← sub_eq_add_neg, ← sub_eq_add_neg, hi, hj] at hlex
    exact hlex.elim (fun h => h.le) (fun h => h.1.le)
  rcases hdir with rfl | rfl
  · simp only [↓reduceIte] at hts
    obtain ⟨_, _, hj, hlex⟩ := hpk.2.2.1
    apply ht_le _ hj
    apply hlex <;> dsimp only [l, J] at * <;> omega
  · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hts
    obtain ⟨_, _, hj, hlex⟩ := hpk.2.2.2.1
    apply ht_le _ hj
    apply hlex <;> dsimp only [p, l, J] at * <;> omega

/-- Once a date leaves the reference pair, its lowest intervening rank from the global peak
is an overlap witness whenever the target rise is large. -/
private lemma path_outside_reference (hD : 0 ≤ D) (hdom : (x, y) ∈ valleyDom SL D)
    (hg : (x, y) ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀) (hC₃ : 0 ≤ C₃)
    {y₀ : ℝ} (href : (x, y₀) ∈ valleyDom SL D)
    (hf₀ : lowerPairFinite SL (x, y₀)) (hn₀ : ∀ t, SL.H x t ≠ -y₀)
    (hlo : (1 / 12800) * (valleySmallerRise (SL.H x) x.2.2).toReal ≤ y₀)
    (hhi : y ≤ (1 - 1 / 12800) * (valleySmallerRise (SL.H x) x.2.2).toReal)
    {J t : ℤ}
    (hJ : lowerEndDate SL true (x, y₀) < J) (hJ' : J < lowerEndDate SL false (x, y₀))
    (ht : lowerEndDate SL true (x, y) < t) (ht' : t < lowerEndDate SL false (x, y))
    (hout : ¬ (lowerEndDate SL true (x, y₀) < t ∧ t < lowerEndDate SL false (x, y₀)))
    (s : ℤ) (hs : min J t ≤ s) (hs' : s ≤ max J t) :
    y + SL.H x t ≤ 5 / 4 * (y + SL.H x s) + C₃ := by
  let P := valleyPDate (SL.H x) x.2.2
  have hinj : Function.Injective x.2.2 := hg.2.2.2.1
  have hp := valleyPDate_mem_lowerPair SL hD hdom hinj hg.1 hg.2.2.1
  change lowerEndDate SL true (x, y) < P ∧ P < lowerEndDate SL false (x, y) at hp
  have hp₀ := valleyPDate_mem_lowerPair SL hD href hinj hf₀ hn₀
  change lowerEndDate SL true (x, y₀) < P ∧ P < lowerEndDate SL false (x, y₀) at hp₀
  obtain ⟨hL, hR, hpos⟩ := path_interval hD hdom hg.1 hg.2.2.1
  obtain ⟨hL₀, hR₀, hpos₀⟩ := path_interval hD href hf₀ hn₀
  obtain ⟨hP, hmax⟩ := lowerPair_valleyPDate_lexMax SL hD hdom hinj hg.1 hg.2.2.1 hg.2.1
  obtain ⟨w, hw, hw', hlex, hmin, hrise⟩ := path_minimum SL hinj P t
  have hw₁ : lowerEndDate SL true (x, y) < w := by omega
  have hw₂ : w < lowerEndDate SL false (x, y) := by omega
  have hwpos : 0 < y + SL.H x w := hpos w hw₁ hw₂
  have hwneg : SL.H x w < -y₀ := by
    by_cases h : t ≤ lowerEndDate SL true (x, y₀)
    · exact (hmin _ (show min P t ≤ lowerEndDate SL true (x, y₀) by omega) (by omega)).trans_lt hL₀
    · exact (hmin _ (show min P t ≤ lowerEndDate SL false (x, y₀) by omega) (by omega)).trans_lt hR₀
  have hws : SL.H x w ≤ SL.H x s := by
    by_cases h : min P t ≤ s ∧ s ≤ max P t
    · exact hmin s h.1 h.2
    have h₀ : 0 < y₀ + SL.H x s := hpos₀ s (by omega) (by omega)
    linarith
  by_cases hsmall : SL.H x t - SL.H x w ≤ 1 / 4 * (y + SL.H x w)
  · linarith
  have ht_gt : SL.H x w < SL.H x t := by linarith
  have htP : SL.H x t ≤ SL.H x P := by
    by_cases he : t = P
    · exact he ▸ le_rfl
    exact (hmax t ht ht' he).elim (fun h => h.le) (fun h => h.1.le)
  have hwp : SL.H x w < SL.H x P := ht_gt.trans_le htP
  have hwr := hrise (fun he => hwp.ne (congrArg _ he)) (fun he => ht_gt.ne (congrArg _ he))
  rw [min_eq_right htP] at hwr
  have hsame := valleyPDate_shift_eq_of_rank_conn SL hinj hw₁ hw₂ hp.1 hp.2
    (show SL.H x (lowerEndDate SL true (x, y)) < SL.H x w by
      change SL.H x (lowerEndDate SL true (x, y)) < -y at hL; linarith)
    (show SL.H x (lowerEndDate SL false (x, y)) < SL.H x w by
      change SL.H x (lowerEndDate SL false (x, y)) < -y at hR; linarith)
    hwp hmax (fun i hi hi' => hlex i (by omega) (by omega))
  have hwit : IsOverlapWitness SL (1 / 6400) (1 / 1000) (x, y) w := by
    refine ⟨hsame, ?_, ?_, ?_⟩
    · dsimp only; linarith
    · dsimp only; linarith
    · dsimp only
      rw [abs_of_pos (by linarith : 0 < SL.H x w + y)]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hwr
  have hle : valleyRiseAt SL x w ≤ ENNReal.ofReal C₃ :=
    le_of_not_gt fun h => hg.2.2.2.2.2.1 ⟨w, hwit, h⟩
  have := (ENNReal.ofReal_le_ofReal_iff hC₃).mp (hwr.trans hle)
  linarith

/-- A shared ratio for all stages and all values of the tightness parameter. -/
def pathRatio (a : ℝ) := max (1 + 1 / a) (5 / 4 : ℝ)

lemma pathRatio_bounds (ha : 1 < a) : 1 ≤ pathRatio a ∧ pathRatio a < 2 :=
  ⟨le_trans (by norm_num) (le_max_right _ _),
    max_lt (by linarith [(div_lt_one (by linarith : 0 < a)).mpr ha]) (by norm_num)⟩

/-- Both offsets may use the same additive constant, including the two terminal overshoots. -/
def pathShapeAdd (d C₃ C_B : ℝ) := max (max d C₃) (2 * C_B)

/-- Repackage the closed-piece and lower-pair data for the two uses of the arm estimates. -/
private lemma pathOffset_mk {lam d' W L_cut : ℝ} (hD : 0 ≤ D) (hdom : q ∈ valleyDom SL D)
    (hg : q ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀)
    (hCB : 6 ≤ C_B) (hL : 2 ≤ L_cut) (hW : 1 ≤ W) (hd' : 0 ≤ d')
    (hlam : 1 ≤ lam ∧ lam < 2)
    (hGD : ∀ z ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z) 0 W L_cut)
    (hshape : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
      let J := sidePeakDate (SL.H q.1) q.1.2.2 dir
      let o := lowerEndDate SL (decide (dir = -1)) q
      ∀ t : ℤ, min (min 0 J) o ≤ t → t ≤ max (max 0 J) o →
        SL.H q.1 t ≤ SL.H q.1 J ∧
        ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
          q.2 + SL.H q.1 t ≤ lam * (q.2 + SL.H q.1 s) + d') :
    PathOffset SD SL q lam C_B (unifTriConst F M₀ M_area C₁ C₂ C_B) d' W L_cut := by
  have hbase := hg.2.2.2.2.1
  have hlag := (lowerPairMap_spec SL hD hdom hg.1 hg.2.2.1).2.2.1
  refine ⟨hCB, unifTriConst_ge_two _ _ _ _ _ _, hL, hW, hlam.1, hlam.2, hd',
    ⟨GoodDisk, hGD, hbase⟩, hlag, ?_, ?_, hshape⟩
  · have ht := (unif_triangle_bound_symm (F := F) (M₀ := M₀) (M_area := M_area)
        (C₁ := C₁) (C₂ := C₂) ((by norm_num : (2 : ℝ) ≤ 6).trans (le_max_left 6 C_B))).choose_spec
    intro p j i k m hi hk hm
    exact ht.2 SD (BaseGoodPairSet.hcons hbase)
      (by rw [max_eq_right hCB]; exact hbase.2.2.2.2.2.2.2.2.1)
      (by rw [max_eq_right hCB]; exact hbase.2.2.2.2.2.2.2.2.2) hi hk hm
  intro dir hdir p j l J p_pk
  let r := firstDropSide (SL.H q.1) 1 q.2
  have hj : j = l + r := hlag
  have hJ := (path_peak_side hD hdom hg dir hdir).1
  change if dir = -1 then -(l : ℤ) < J ∧ J < 0 else 0 < J ∧ J < (r : ℤ) at hJ
  have hcast : (p_pk : ℤ) = J + (l : ℤ) := by dsimp only [p_pk]; split_ifs at hJ <;> omega
  refine ⟨hcast, by split_ifs at hJ <;> omega, by split_ifs at hJ <;> omega,
    by split_ifs at hJ ⊢ <;> omega, fun i hi s hs => ?_⟩
  let o := lowerEndDate SL (decide (dir = -1)) q
  have ho : o = if dir = -1 then -(l : ℤ) else (r : ℤ) := by
    dsimp only [o, lowerEndDate]; simp [l, r]
  have hseg : min (min 0 J) o ≤ (i : ℤ) - (l : ℤ) ∧
      (i : ℤ) - (l : ℤ) ≤ max (max 0 J) o := by
    unfold inSeg at hi
    split_ifs at hJ ho hi <;> omega
  have h := (hshape dir hdir _ hseg.1 hseg.2).2 ((s : ℤ) - (l : ℤ))
    (by unfold inSeg at hs; dsimp only [J] at *; omega)
    (by unfold inSeg at hs; dsimp only [J] at *; omega)
  dsimp only [p]
  rw [lowerPairMap_H_sub, lowerPairMap_H_sub, add_comm _ q.2, add_comm _ q.2]
  exact h

/-- Closed side shapes at any offset in the common range containing both `x` and `X`. -/
theorem pathOffset_of_good {W L_cut : ℝ} (hD : 1 ≤ D)
    (ha : 1 < a) (hd : 0 ≤ d) (hdD : d ≤ D) (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hx : x ∈ R15ValleySelection SD SL D B₀ G₀ C₀ C₃₀ C₄₀ m₀₀ a d ρ β)
    (hg : (x, y) ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀)
    (hCB : 6 ≤ C_B) (hC₃ : 0 ≤ C₃) (hL : 2 ≤ L_cut) (hW : 1 ≤ W)
    (hGD : ∀ z ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z) 0 W L_cut)
    (hy : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal / 64 ≤ y)
    (hy' : y ≤ (valleySmallerRise (SL.H x) x.2.2).toReal -
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal / 64) :
    PathOffset SD SL (x, y) (pathRatio a) C_B (unifTriConst F M₀ M_area C₁ C₂ C_B)
      (pathShapeAdd d C₃ C_B) W L_cut := by
  let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
  let y₀ := ρ * dyadicBand b₀
  have hD₀ : 0 ≤ D := by linarith
  have hDb : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 :=
    (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans_lt hx.1.2.1
  have hb : D < b₀ := by
    have h := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hDb
    rwa [ENNReal.toReal_ofReal hD₀] at h
  have hband := dyadicBand_spec (hD.trans hb.le)
  change dyadicBand b₀ / 64 ≤ y at hy
  change y ≤ b₀ - dyadicBand b₀ / 64 at hy'
  have hlo : 1 / 12800 * b₀ ≤ y₀ := by dsimp only [y₀]; nlinarith [hρ.1, hband.1, hband.2.2.1]
  have hhi : y ≤ (1 - 1 / 12800) * b₀ := by linarith [hband.2.2.1]
  have hy₀ : y₀ < y := by dsimp only [y₀]; nlinarith [hρ.2, hband.1]
  have hdom : (x, y) ∈ valleyDom SL D := by
    refine ⟨hDb, show 0 < y by linarith [hband.1], ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < b₀)).mpr
      (show y < b₀ by linarith [hband.1]) |>.trans_eq (ENNReal.ofReal_toReal hx.1.2.2.1.ne)
  let L := lowerEndDate SL true (x, y)
  let R := lowerEndDate SL false (x, y)
  let L₀ := lowerEndDate SL true (x, y₀)
  let R₀ := lowerEndDate SL false (x, y₀)
  have hdom₀ : (x, y₀) ∈ valleyDom SL D := (r15Valley_ref_shape hD ha hd hdD hρ hx).1
  have hg₀ := hx.1.2.2.2.2.2.2.1
  have hpos₀ := (path_interval hD₀ hdom₀ hg₀.1 hg₀.2.2.1).2.2
  obtain ⟨hl, hr, hpos⟩ := path_interval hD₀ hdom hg.1 hg.2.2.1
  change SL.H x L < -y at hl
  change SL.H x R < -y at hr
  have hLneg : L < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hg.1.1)
  have hRpos : 0 < R := Nat.cast_pos.mpr hg.1.2
  have hclosed (s : ℤ) (hs : L ≤ s) (hs' : s ≤ R) : -C_B ≤ y + SL.H x s := by
    let l := firstDropSide (SL.H x) (-1) y
    let i := (s + (l : ℤ)).toNat
    change -(l : ℤ) ≤ s at hs
    change s ≤ (firstDropSide (SL.H x) 1 y : ℤ) at hs'
    have hi : (i : ℤ) - (l : ℤ) = s := by dsimp [i]; omega
    have hij : i ≤ pairLag (SL.H (lowerPairMap SL (x, y)).1) (lowerPairMap SL (x, y)).2 := by
      rw [(lowerPairMap_spec SL hD₀ hdom hg.1 hg.2.2.1).2.2.1]; dsimp [l] at *; omega
    have h := hg.2.2.2.2.1.2.2.2.2.2.2.2.2.2 i hij
    rw [lowerPairMap_H_sub] at h
    dsimp only at h
    rw [hi, add_comm _ y] at h
    refine le_trans ?_ h
    rw [le_sub_iff_add_le, neg_add_cancel]
    exact div_nonneg (Real.rpow_nonneg
      (le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hij))) _) (by linarith)
  have hratio := pathRatio_bounds ha
  have hbig : 2 * C_B ≤ pathShapeAdd d C₃ C_B := le_max_right _ _
  refine pathOffset_mk hD₀ hdom hg hCB hL hW (by linarith) hratio hGD ?_
  intro dir hdir J o t ht ht'
  have hpk := path_peak_side hD₀ hdom hg dir hdir
  have hJ := hpk.1
  change if dir = -1 then L < J ∧ J < 0 else 0 < J ∧ J < R at hJ
  have ho : o = if dir = -1 then L else R := by dsimp only [o, lowerEndDate]; simp [L, R, lowerEndDate]
  have htO : L ≤ t ∧ t ≤ R ∧ (if dir = -1 then t ≤ 0 else 0 ≤ t) := by
    split_ifs at hJ ho ⊢ <;> omega
  have hJin : L < J ∧ J < R := by split_ifs at hJ <;> omega
  by_cases he : t = L ∨ t = R
  · have htneg : y + SL.H x t ≤ 0 := by rcases he with rfl | rfl <;> linarith
    have hj : 0 < y + SL.H x J := hpos J hJin.1 hJin.2
    refine ⟨show SL.H x t ≤ SL.H x J by linarith, fun s hs hs' => ?_⟩
    have hs₀ := hclosed s (by omega) (by omega)
    change y + SL.H x t ≤ pathRatio a * (y + SL.H x s) + pathShapeAdd d C₃ C_B
    nlinarith [hratio.1, hratio.2]
  have htL : L < t := by omega
  have htR : t < R := by omega
  refine ⟨hpk.2 t htL htR htO.2.2, fun s hs hs' => ?_⟩
  obtain ⟨hJ₀, hJ₀', href, _⟩ := path_reference_side hD ha hd hdD hρ hx dir hdir
  change L₀ < J at hJ₀
  change J < R₀ at hJ₀'
  have hspos : 0 < y + SL.H x s := hpos s (by change L < s; omega) (by change s < R; omega)
  by_cases htin : L₀ < t ∧ t < R₀
  · have h := href t htin.1 htin.2 htO.2.2 s hs hs'
    change y₀ + SL.H x t ≤ (1 + 1 / a) * (y₀ + SL.H x s) + d at h
    have h₁ : 1 ≤ 1 + 1 / a := le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))
    have h₂ := mul_le_mul_of_nonneg_right (show 1 + 1 / a ≤ pathRatio a from le_max_left _ _) hspos.le
    have h₃ : d ≤ pathShapeAdd d C₃ C_B := (le_max_left _ _).trans (le_max_left _ _)
    dsimp only
    nlinarith
  · have h := path_outside_reference hD₀ hdom hg hC₃ hdom₀ hg₀.1 hg₀.2.2.1 hlo hhi
      hJ₀ hJ₀' htL htR htin s hs hs'
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hspos.le)
      ((le_max_right _ _).trans (le_max_left _ _)))

end

end SmallParameterStandardMap.TwoPeak.R18
