module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b1b2b_CollarGraphsMain
public import SmallParameterStandardMap.ReturnGeom.R02.Step4b1b_KickInvAndCylInj

@[expose] public section

/-!
# `R02` Stage 5b2a1a: Real Coordinate Maps, Measurability, Exact Reversibility, and 1D IVT Helpers

Builds on `Step5b1b2b_CollarGraphsMain` and `Step4b1b_KickInvAndCylInj` to define and prove:
1. Unconditionally Borel measurable real coordinate maps `delayCut`, `coordKick`, `coordKickInv`,
   `coordDelay`, `coordDelayInv`, `coordReturn`, `coordReturnInv`, and reversing involution
   `coordRev` on `Bool × ℝ × ℝ`.
2. Clean simplification lemmas (`delayCut_of_ne_lt`, `coordKick_of_lt`, `coordKickInv_of_lt`).
3. Exact global algebraic identities:
   `coordRev_invol`, `coordDelayInv_left`, `coordDelayInv_right`, `coordKickInv_left`,
   `coordKickInv_right`, and `coordReturn_coordRev` (`R (J (R p)) = J p`).
4. 1D IVT strip helper `ivt_strict_neg_on_Ioo`, pushforward graph builder
   `pushforward_graph_of_deriv_ge`, and surjectivity helper `surj_of_deriv_ge_half`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Unconditionally measurable real coordinate maps -/

/-- Cut-off real logarithmic delay `P_{ij}(w)` on `{w ≠ 0 ∧ |h w| < 2 C}` (and `0` outside),
making it unconditionally Borel measurable on `ℝ`. -/
noncomputable def delayCut (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (i : Bool) (w : ℝ) : ℝ :=
  if w ≠ 0 ∧ |Splitting.R01.hSaddle K * w| < 2 * C then
    delayReal pack ρ₂_s loc K b_k i w
  else 0

lemma delayCut_of_ne_lt {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ} {i : Bool} {w : ℝ}
    (hw_ne : w ≠ 0) (hw_lt : |Splitting.R01.hSaddle K * w| < 2 * C) :
    delayCut pack ρ₂_s loc K b_k C i w = delayReal pack ρ₂_s loc K b_k i w := by
  unfold delayCut; exact ite_eq_left_iff.mpr fun h => (h ⟨hw_ne, hw_lt⟩).elim

lemma delayCut_symm (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (i : Bool) (w : ℝ) :
    delayCut pack ρ₂_s loc K b_k C (if 0 < w then i else !i) w =
      delayCut pack ρ₂_s loc K b_k C i w := by
  unfold delayCut delayReal
  by_cases h : w ≠ 0 ∧ |Splitting.R01.hSaddle K * w| < 2 * C
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim), ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    have hsym := delayHolo_symm pack ρ₂_s loc K b_k i (w := (w : ℂ))
    dsimp only at hsym
    have hre : ((w : ℂ)).re = w := Complex.ofReal_re w
    rw [hre] at hsym; exact congrArg Complex.re hsym
  · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim), ite_eq_right_iff.mpr (fun hp => (h hp).elim)]

/-- Real coordinate kick map `(i, x, w) ↦ (i, fract (W_i(x, w)).1, (W_i(x, w)).2)` on `|h w| < 2 C`. -/
noncomputable def coordKick (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (p : Bool × ℝ × ℝ) : Bool × ℝ × ℝ :=
  if |Splitting.R01.hSaddle K * p.2.2| < 2 * C then
    let q := kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))
    (p.1, Int.fract q.1.re, q.2.re)
  else p

lemma coordKick_of_lt {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ} {p : Bool × ℝ × ℝ}
    (hw : |Splitting.R01.hSaddle K * p.2.2| < 2 * C) :
    coordKick pack ρ₂_s loc K b_k C p =
      let q := kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))
      (p.1, Int.fract q.1.re, q.2.re) := by
  unfold coordKick; simp only [hw, ↓reduceIte]

/-- Real coordinate inverse kick map using a chosen holomorphic inverse family `W_inv`. -/
noncomputable def coordKickInv (W_inv : Bool → ℂ × ℂ → ℂ × ℂ) (K C : ℝ)
    (p : Bool × ℝ × ℝ) : Bool × ℝ × ℝ :=
  if |Splitting.R01.hSaddle K * p.2.2| < 2 * C then
    let q := W_inv p.1 ((p.2.1 : ℂ), (p.2.2 : ℂ))
    (p.1, Int.fract q.1.re, q.2.re)
  else p

lemma coordKickInv_of_lt {W_inv : Bool → ℂ × ℂ → ℂ × ℂ} {K C : ℝ} {p : Bool × ℝ × ℝ}
    (hw : |Splitting.R01.hSaddle K * p.2.2| < 2 * C) :
    coordKickInv W_inv K C p =
      let q := W_inv p.1 ((p.2.1 : ℂ), (p.2.2 : ℂ))
      (p.1, Int.fract q.1.re, q.2.re) := by
  unfold coordKickInv; simp only [hw, ↓reduceIte]

/-- Real coordinate delay shear `(i, x, w) ↦ (j, fract(x + P_{ij}(w)), w)`. -/
noncomputable def coordDelay (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (p : Bool × ℝ × ℝ) : Bool × ℝ × ℝ :=
  (if 0 < p.2.2 then p.1 else !p.1,
    Int.fract (p.2.1 + delayCut pack ρ₂_s loc K b_k C p.1 p.2.2), p.2.2)

/-- Inverse real coordinate delay shear `(j, x, w) ↦ (i, fract(x - P_{ij}(w)), w)`. -/
noncomputable def coordDelayInv (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (p : Bool × ℝ × ℝ) : Bool × ℝ × ℝ :=
  (if 0 < p.2.2 then p.1 else !p.1,
    Int.fract (p.2.1 - delayCut pack ρ₂_s loc K b_k C p.1 p.2.2), p.2.2)

/-- Real coordinate return map `T ∘ W` on `Bool × ℝ × ℝ`. -/
noncomputable def coordReturn (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (p : Bool × ℝ × ℝ) : Bool × ℝ × ℝ :=
  coordDelay pack ρ₂_s loc K b_k C (coordKick pack ρ₂_s loc K b_k C p)

/-- Inverse real coordinate return map `W⁻¹ ∘ T⁻¹` on `Bool × ℝ × ℝ`. -/
noncomputable def coordReturnInv (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ)
    (W_inv : Bool → ℂ × ℂ → ℂ × ℂ) (p : Bool × ℝ × ℝ) : Bool × ℝ × ℝ :=
  coordKickInv W_inv K C (coordDelayInv pack ρ₂_s loc K b_k C p)

/-- Exact reversing involution `J(i, x, w) = (j_w, fract(-x + P_{ij}(w)), w)`. -/
noncomputable def coordRev (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (p : Bool × ℝ × ℝ) : Bool × ℝ × ℝ :=
  (if 0 < p.2.2 then p.1 else !p.1,
    Int.fract (-p.2.1 + delayCut pack ρ₂_s loc K b_k C p.1 p.2.2), p.2.2)

/-! ## 2. Borel measurability helpers -/

lemma measurable_ite_of_continuousOn_open {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {U : Set α} [DecidablePred (· ∈ U)] {f g : α → β}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hg : Measurable g) :
    Measurable (fun x => if x ∈ U then f x else g x) := by
  refine measurable_of_isOpen fun s hs => ?_
  have heq : (fun x => if x ∈ U then f x else g x) ⁻¹' s = (U ∩ f ⁻¹' s) ∪ (Uᶜ ∩ g ⁻¹' s) := by
    ext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [heq]
  exact (hf.isOpen_inter_preimage hU hs).measurableSet.union
    (hU.measurableSet.compl.inter (hg hs.measurableSet))

lemma measurable_bool_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : Bool × α → β}
    (ht : Measurable (fun x : α => f (true, x)))
    (hf : Measurable (fun x : α => f (false, x))) :
    Measurable f := by
  have heq : f = fun p => if p.1 = true then f (true, p.2) else f (false, p.2) := by
    funext ⟨b, x⟩; cases b <;> rfl
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
    (ht.comp measurable_snd) (hf.comp measurable_snd)

lemma measurable_delayCut {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ} (i : Bool)
    (hcont : ContinuousOn (fun w : ℝ => delayReal pack ρ₂_s loc K b_k i w)
      { w : ℝ | w ≠ 0 ∧ |Splitting.R01.hSaddle K * w| < 2 * C }) :
    Measurable (delayCut pack ρ₂_s loc K b_k C i) := by
  let U : Set ℝ := { w : ℝ | w ≠ 0 ∧ |Splitting.R01.hSaddle K * w| < 2 * C }
  have hU : IsOpen U := isOpen_ne.inter
    (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const)
  have heq : delayCut pack ρ₂_s loc K b_k C i = fun w => if w ∈ U then delayReal pack ρ₂_s loc K b_k i w else 0 := by
    funext w; unfold delayCut; rfl
  rw [heq]
  exact measurable_ite_of_continuousOn_open hU hcont measurable_const

lemma measurable_coordKick {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    (hcont : ∀ i : Bool, ContinuousOn (fun q : ℝ × ℝ =>
        let z := kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))
        (z.1.re, z.2.re))
      { q : ℝ × ℝ | |Splitting.R01.hSaddle K * q.2| < 2 * C }) :
    Measurable (coordKick pack ρ₂_s loc K b_k C) := by
  let U : Set (ℝ × ℝ) := { q : ℝ × ℝ | |Splitting.R01.hSaddle K * q.2| < 2 * C }
  have hU : IsOpen U :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const
  have hsh : ∀ i : Bool, Measurable (fun q : ℝ × ℝ => coordKick pack ρ₂_s loc K b_k C (i, q)) := fun i => by
    let raw : ℝ × ℝ → ℝ × ℝ := fun q =>
      if q ∈ U then
        let z := kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))
        (z.1.re, z.2.re)
      else q
    have hraw : Measurable raw := measurable_ite_of_continuousOn_open hU (hcont i) measurable_id
    have heq : (fun q : ℝ × ℝ => coordKick pack ρ₂_s loc K b_k C (i, q)) =
        fun q => if q ∈ U then (i, Int.fract (raw q).1, (raw q).2) else (i, q) := by
      funext q; unfold coordKick raw
      by_cases hq : q ∈ U
      · have hq' : |Splitting.R01.hSaddle K * q.2| < 2 * C := hq
        simp only [hq, hq', ↓reduceIte]
      · have hq' : ¬|Splitting.R01.hSaddle K * q.2| < 2 * C := hq
        simp only [hq, hq', ↓reduceIte]
    rw [heq]
    exact Measurable.ite hU.measurableSet
      (measurable_const.prodMk ((measurable_fract.comp (measurable_fst.comp hraw)).prodMk (measurable_snd.comp hraw)))
      (measurable_const.prodMk measurable_id)
  exact measurable_bool_prod (hsh true) (hsh false)

lemma measurable_coordKickInv {W_inv : Bool → ℂ × ℂ → ℂ × ℂ} {K C : ℝ}
    (hcont : ∀ i : Bool, ContinuousOn (fun q : ℝ × ℝ =>
        let z := W_inv i ((q.1 : ℂ), (q.2 : ℂ))
        (z.1.re, z.2.re))
      { q : ℝ × ℝ | |Splitting.R01.hSaddle K * q.2| < 2 * C }) :
    Measurable (coordKickInv W_inv K C) := by
  let U : Set (ℝ × ℝ) := { q : ℝ × ℝ | |Splitting.R01.hSaddle K * q.2| < 2 * C }
  have hU : IsOpen U :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const
  have hsh : ∀ i : Bool, Measurable (fun q : ℝ × ℝ => coordKickInv W_inv K C (i, q)) := fun i => by
    let raw : ℝ × ℝ → ℝ × ℝ := fun q =>
      if q ∈ U then
        let z := W_inv i ((q.1 : ℂ), (q.2 : ℂ))
        (z.1.re, z.2.re)
      else q
    have hraw : Measurable raw := measurable_ite_of_continuousOn_open hU (hcont i) measurable_id
    have heq : (fun q : ℝ × ℝ => coordKickInv W_inv K C (i, q)) =
        fun q => if q ∈ U then (i, Int.fract (raw q).1, (raw q).2) else (i, q) := by
      funext q; unfold coordKickInv raw
      by_cases hq : q ∈ U
      · have hq' : |Splitting.R01.hSaddle K * q.2| < 2 * C := hq
        simp only [hq, hq', ↓reduceIte]
      · have hq' : ¬|Splitting.R01.hSaddle K * q.2| < 2 * C := hq
        simp only [hq, hq', ↓reduceIte]
    rw [heq]
    exact Measurable.ite hU.measurableSet
      (measurable_const.prodMk ((measurable_fract.comp (measurable_fst.comp hraw)).prodMk (measurable_snd.comp hraw)))
      (measurable_const.prodMk measurable_id)
  exact measurable_bool_prod (hsh true) (hsh false)

lemma measurable_coordDelay_and_rev {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    (hP : ∀ i : Bool, Measurable (delayCut pack ρ₂_s loc K b_k C i)) :
    Measurable (coordDelay pack ρ₂_s loc K b_k C) ∧
    Measurable (coordDelayInv pack ρ₂_s loc K b_k C) ∧
    Measurable (coordRev pack ρ₂_s loc K b_k C) := by
  have hsh : ∀ i : Bool, Measurable (fun q : ℝ × ℝ => if 0 < q.2 then i else !i) := fun i =>
    Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet measurable_const measurable_const
  refine ⟨measurable_bool_prod
      ((hsh true).prodMk ((measurable_fract.comp (measurable_fst.add ((hP true).comp measurable_snd))).prodMk measurable_snd))
      ((hsh false).prodMk ((measurable_fract.comp (measurable_fst.add ((hP false).comp measurable_snd))).prodMk measurable_snd)),
    measurable_bool_prod
      ((hsh true).prodMk ((measurable_fract.comp (measurable_fst.sub ((hP true).comp measurable_snd))).prodMk measurable_snd))
      ((hsh false).prodMk ((measurable_fract.comp (measurable_fst.sub ((hP false).comp measurable_snd))).prodMk measurable_snd)),
    measurable_bool_prod
      ((hsh true).prodMk ((measurable_fract.comp (measurable_fst.neg.add ((hP true).comp measurable_snd))).prodMk measurable_snd))
      ((hsh false).prodMk ((measurable_fract.comp (measurable_fst.neg.add ((hP false).comp measurable_snd))).prodMk measurable_snd))⟩

/-! ## 3. Exact global algebraic identities and reversibility -/

lemma fract_neg_fract_add (x c : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    Int.fract (-Int.fract (-x + c) + c) = x := by
  have h1 : -Int.fract (-x + c) + c = x + (⌊-x + c⌋ : ℝ) := by unfold Int.fract; ring
  rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

lemma fract_fract_add_sub (x c : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    Int.fract (Int.fract (x + c) - c) = x := by
  have h1 : Int.fract (x + c) - c = x + ((-⌊x + c⌋ : ℤ) : ℝ) := by unfold Int.fract; push_cast; ring
  rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

lemma fract_fract_sub_add (x c : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    Int.fract (Int.fract (x - c) + c) = x := by
  have h1 : Int.fract (x - c) + c = x + ((-⌊x - c⌋ : ℤ) : ℝ) := by unfold Int.fract; push_cast; ring
  rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

lemma coordRev_invol (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ)
    {p : Bool × ℝ × ℝ} (hx : p.2.1 ∈ Ico (0 : ℝ) 1) :
    coordRev pack ρ₂_s loc K b_k C (coordRev pack ρ₂_s loc K b_k C p) = p := by
  rcases p with ⟨i, x, w⟩
  unfold coordRev; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · split_ifs <;> simp
  · rw [delayCut_symm]; exact fract_neg_fract_add x _ hx

lemma coordDelayInv_left (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ)
    {p : Bool × ℝ × ℝ} (hx : p.2.1 ∈ Ico (0 : ℝ) 1) :
    coordDelayInv pack ρ₂_s loc K b_k C (coordDelay pack ρ₂_s loc K b_k C p) = p := by
  rcases p with ⟨i, x, w⟩
  unfold coordDelayInv coordDelay; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · split_ifs <;> simp
  · rw [delayCut_symm]; exact fract_fract_add_sub x _ hx

lemma coordDelayInv_right (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ)
    {p : Bool × ℝ × ℝ} (hx : p.2.1 ∈ Ico (0 : ℝ) 1) :
    coordDelay pack ρ₂_s loc K b_k C (coordDelayInv pack ρ₂_s loc K b_k C p) = p := by
  rcases p with ⟨i, x, w⟩
  unfold coordDelay coordDelayInv; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · split_ifs <;> simp
  · rw [delayCut_symm]; exact fract_fract_sub_add x _ hx

lemma coordKickInv_left {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ} {W_inv : Bool → ℂ × ℂ → ℂ × ℂ}
    {p : Bool × ℝ × ℝ} (hx : p.2.1 ∈ Ico (0 : ℝ) 1)
    (hw : |Splitting.R01.hSaddle K * p.2.2| < 2 * C)
    (hw' : |Splitting.R01.hSaddle K *
        (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re| < 2 * C)
    (hreal : (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.im = 0)
    (hinv_per : ∀ (q : ℂ × ℂ) (m : ℤ), |q.1.im| ≤ 1 → ‖(Splitting.R01.hSaddle K : ℂ) * q.2‖ ≤ 2 * C →
      W_inv p.1 (q.1 + (m : ℂ), q.2) = ((W_inv p.1 q).1 + (m : ℂ), (W_inv p.1 q).2))
    (hinv_left : W_inv p.1 (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))) =
      ((p.2.1 : ℂ), (p.2.2 : ℂ))) :
    coordKickInv W_inv K C (coordKick pack ρ₂_s loc K b_k C p) = p := by
  rcases p with ⟨i, x, w⟩
  set q := kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))
  rw [coordKick_of_lt hw, coordKickInv_of_lt hw']
  set m : ℤ := ⌊q.1.re⌋
  have hq_eq : q = ((q.1.re : ℂ), (q.2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl (by simpa using hreal.1)) (Complex.ext rfl (by simpa using hreal.2))
  have hpt : (((Int.fract q.1.re : ℝ) : ℂ), (q.2.re : ℂ)) = (q.1 + ((-m : ℤ) : ℂ), q.2) := by
    refine Prod.ext ?_ (Complex.ext rfl (by simpa using hreal.2.symm))
    have h1 : q.1 = (q.1.re : ℂ) := Complex.ext rfl (by simpa using hreal.1)
    change ((Int.fract q.1.re : ℝ) : ℂ) = q.1 + ((-m : ℤ) : ℂ)
    rw [show Int.fract q.1.re = q.1.re - (m : ℝ) from rfl, h1]; simp; ring
  have hq2_norm : ‖(Splitting.R01.hSaddle K : ℂ) * q.2‖ ≤ 2 * C := by
    rw [hq_eq, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hw'.le
  dsimp only; rw [hpt, hinv_per q (-m) (by rw [hreal.1, abs_zero]; norm_num) hq2_norm, hinv_left]
  refine Prod.ext rfl (Prod.ext ?_ (by simp))
  have hre : ((x : ℂ) + ((-m : ℤ) : ℂ)).re = x + ((-m : ℤ) : ℝ) := by simp
  rw [hre, Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

lemma coordKickInv_right {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ} {W_inv : Bool → ℂ × ℂ → ℂ × ℂ}
    {q : Bool × ℝ × ℝ} (hx : q.2.1 ∈ Ico (0 : ℝ) 1)
    (hw : |Splitting.R01.hSaddle K * q.2.2| < 2 * C)
    (hw_inv : |Splitting.R01.hSaddle K * (W_inv q.1 ((q.2.1 : ℂ), (q.2.2 : ℂ))).2.re| < 2 * C)
    (hreal : (W_inv q.1 ((q.2.1 : ℂ), (q.2.2 : ℂ))).1.im = 0 ∧
      (W_inv q.1 ((q.2.1 : ℂ), (q.2.2 : ℂ))).2.im = 0)
    (hright : kickMap pack ρ₂_s loc K (sheetSign q.1) b_k (W_inv q.1 ((q.2.1 : ℂ), (q.2.2 : ℂ))) =
      ((q.2.1 : ℂ), (q.2.2 : ℂ))) :
    coordKick pack ρ₂_s loc K b_k C (coordKickInv W_inv K C q) = q := by
  rcases q with ⟨i, x, w⟩
  set p := W_inv i ((x : ℂ), (w : ℂ))
  rw [coordKickInv_of_lt hw, coordKick_of_lt hw_inv]
  set m : ℤ := ⌊p.1.re⌋
  have hp_eq : p = ((p.1.re : ℂ), (p.2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl (by simpa using hreal.1)) (Complex.ext rfl (by simpa using hreal.2))
  have hpt : (((Int.fract p.1.re : ℝ) : ℂ), (p.2.re : ℂ)) = (p.1 + ((-m : ℤ) : ℂ), p.2) := by
    refine Prod.ext ?_ (Complex.ext rfl (by simpa using hreal.2.symm))
    have h1 : p.1 = (p.1.re : ℂ) := Complex.ext rfl (by simpa using hreal.1)
    change ((Int.fract p.1.re : ℝ) : ℂ) = p.1 + ((-m : ℤ) : ℂ)
    rw [show Int.fract p.1.re = p.1.re - (m : ℝ) from rfl, h1]; simp; ring
  dsimp only; rw [hpt, kickMap_add_int, hright]
  refine Prod.ext rfl (Prod.ext ?_ (by simp))
  have hre : ((x : ℂ) + ((-m : ℤ) : ℂ)).re = x + ((-m : ℤ) : ℝ) := by simp
  rw [hre, Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

/-- Exact reversibility identity `R (J (R p)) = J p` in real coordinates. -/
lemma coordReturn_coordRev {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    {p : Bool × ℝ × ℝ}
    (hw : |Splitting.R01.hSaddle K * p.2.2| < 2 * C)
    (hw' : |Splitting.R01.hSaddle K *
        (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re| < 2 * C)
    (hreal : (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.im = 0)
    (hrev : revDiag (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k
        (revDiag (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))))) =
      ((p.2.1 : ℂ), (p.2.2 : ℂ))) :
    coordReturn pack ρ₂_s loc K b_k C
        (coordRev pack ρ₂_s loc K b_k C (coordReturn pack ρ₂_s loc K b_k C p)) =
      coordRev pack ρ₂_s loc K b_k C p := by
  rcases p with ⟨i, x, w⟩
  set W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
  set q := W ((x : ℂ), (w : ℂ))
  have hq_eq : q = ((q.1.re : ℂ), (q.2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl (by simpa using hreal.1)) (Complex.ext rfl (by simpa using hreal.2))
  have hW_rev_q : W ((-q.1.re : ℂ), (q.2.re : ℂ)) = ((-x : ℂ), (w : ℂ)) := by
    have h1 := congrArg revDiag hrev
    rw [revDiag_invol] at h1
    change W (revDiag q) = revDiag ((x : ℂ), (w : ℂ)) at h1
    rw [hq_eq] at h1; exact h1
  -- Step 1: `J (R (i, x, w)) = (i, fract (-q.1.re), q.2.re)`
  have hJR : coordRev pack ρ₂_s loc K b_k C (coordReturn pack ρ₂_s loc K b_k C (i, x, w)) =
      (i, Int.fract (-q.1.re), q.2.re) := by
    unfold coordReturn; rw [coordKick_of_lt hw]
    unfold coordDelay coordRev; dsimp only
    refine Prod.ext (by split_ifs <;> simp) (Prod.ext ?_ rfl)
    rw [delayCut_symm]
    set d := delayCut pack ρ₂_s loc K b_k C i q.2.re
    have hsum : -Int.fract (Int.fract q.1.re + d) + d = -q.1.re + ((⌊Int.fract q.1.re + d⌋ + ⌊q.1.re⌋ : ℤ) : ℝ) := by
      unfold Int.fract; push_cast; ring
    rw [hsum, Int.fract_add_intCast]
  rw [hJR]
  -- Step 2: `R (i, fract (-q.1.re), q.2.re) = J (i, x, w)`
  unfold coordReturn; rw [coordKick_of_lt hw']
  unfold coordDelay coordRev; dsimp only
  set m : ℤ := ⌊-q.1.re⌋
  have hpt : (((Int.fract (-q.1.re) : ℝ) : ℂ), (q.2.re : ℂ)) = (((-q.1.re : ℂ) + ((-m : ℤ) : ℂ)), (q.2.re : ℂ)) := by
    refine Prod.ext ?_ rfl; unfold Int.fract; push_cast; ring
  have hW_step : W (((Int.fract (-q.1.re) : ℝ) : ℂ), (q.2.re : ℂ)) = ((-x : ℂ) + ((-m : ℤ) : ℂ), (w : ℂ)) := by
    rw [hpt]; dsimp [W] at hW_rev_q ⊢
    rw [kickMap_add_int pack ρ₂_s loc K (sheetSign i) b_k ((-q.1.re : ℂ), (q.2.re : ℂ)) (-m), hW_rev_q]
  have h1 : (W (((Int.fract (-q.1.re) : ℝ) : ℂ), (q.2.re : ℂ))).1.re = -x + ((-m : ℤ) : ℝ) := by rw [hW_step]; simp
  have h2 : (W (((Int.fract (-q.1.re) : ℝ) : ℂ), (q.2.re : ℂ))).2.re = w := by rw [hW_step]; simp
  change (if 0 < (W (((Int.fract (-q.1.re) : ℝ) : ℂ), (q.2.re : ℂ))).2.re then i else !i,
      Int.fract (Int.fract (W (((Int.fract (-q.1.re) : ℝ) : ℂ), (q.2.re : ℂ))).1.re +
        delayCut pack ρ₂_s loc K b_k C i (W (((Int.fract (-q.1.re) : ℝ) : ℂ), (q.2.re : ℂ))).2.re),
      (W (((Int.fract (-q.1.re) : ℝ) : ℂ), (q.2.re : ℂ))).2.re) = _
  rw [h1, h2]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  rw [Int.fract_add_intCast]
  have hsum : Int.fract (-x) + delayCut pack ρ₂_s loc K b_k C i w =
      -x + delayCut pack ρ₂_s loc K b_k C i w + ((-⌊-x⌋ : ℤ) : ℝ) := by unfold Int.fract; push_cast; ring
  rw [hsum, Int.fract_add_intCast]

/-! ## 4. Elementary 1D IVT and pushforward-graph helpers -/

/-- A continuous nonvanishing real function on `(a, b)` that is negative at one interior point
is negative on all of `(a, b)`. -/
lemma ivt_strict_neg_on_Ioo {a b : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Ioo a b))
    (hne : ∀ w ∈ Ioo a b, φ w ≠ 0)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo a b) (hneg : φ w₀ < 0) :
    ∀ w ∈ Ioo a b, φ w < 0 := by
  intro w hw
  by_contra hge; push Not at hge
  have hpos : 0 < φ w := lt_of_le_of_ne hge (hne w hw).symm
  rcases le_total w₀ w with hle | hle
  · have hsub : Icc w₀ w ⊆ Ioo a b := fun t ht => ⟨lt_of_lt_of_le hw₀.1 ht.1, lt_of_le_of_lt ht.2 hw.2⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hle (hcont.mono hsub) ⟨hneg.le, hpos.le⟩
    exact hne t (hsub ht) ht0
  · have hsub : Icc w w₀ ⊆ Ioo a b := fun t ht => ⟨lt_of_lt_of_le hw.1 ht.1, lt_of_le_of_lt ht.2 hw₀.2⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hle (hcont.mono hsub) ⟨hneg.le, hpos.le⟩
    exact hne t (hsub ht) ht0

/-- Surjectivity of a continuous `1`-periodic-increment function with derivative `≥ 1/2`. -/
lemma surj_of_deriv_ge_half {f : ℝ → ℝ} (hcont : Continuous f)
    (hper : ∀ t, f (t + 1) = f t + 1) (hder : ∀ t, 1 / 2 ≤ deriv f t) :
    Function.Surjective f := fun y => by
  have hstrict : StrictMono f := strictMono_of_deriv_pos fun t => by linarith [hder t]
  have h_int : ∀ n : ℤ, f (n : ℝ) = f 0 + (n : ℝ) := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => push_cast at ih ⊢; rw [hper, ih]; ring
    | pred k ih =>
      have h1 := hper (-(k : ℝ) - 1); rw [show -(k : ℝ) - 1 + 1 = -(k : ℝ) by ring] at h1
      push_cast at ih ⊢; linarith
  obtain ⟨n_lo, hn_lo⟩ : ∃ n : ℤ, f (n : ℝ) ≤ y := ⟨⌊y - f 0⌋, by rw [h_int]; linarith [Int.floor_le (y - f 0)]⟩
  obtain ⟨n_hi, hn_hi⟩ : ∃ n : ℤ, y ≤ f (n : ℝ) := ⟨⌈y - f 0⌉, by rw [h_int]; linarith [Int.le_ceil (y - f 0)]⟩
  have hle : (n_lo : ℝ) ≤ (n_hi : ℝ) := by by_contra hlt; push Not at hlt; linarith [hstrict hlt]
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn_lo, hn_hi⟩
  exact ⟨a, ha⟩

/-- Build a continuous `1`-periodic pushforward graph `η` of a `C¹` `1`-periodic graph `γ` under
a real map `F = (F₁, F₂)` whose phase projection along `γ` has derivative `≥ 1/2`. -/
lemma pushforward_graph_of_deriv_ge {F : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ}
    (hF_cont : ∀ t, ContinuousAt (fun s => F (s, γ s)) t)
    (hF_per : ∀ x w, F (x + 1, w) = ((F (x, w)).1 + 1, (F (x, w)).2))
    (hγ_per : ∀ t, γ (t + 1) = γ t)
    (hder : ∀ t, 1 / 2 ≤ deriv (fun s => (F (s, γ s)).1) t) :
    ∃ η : ℝ → ℝ, Continuous η ∧ (∀ x, η (x + 1) = η x) ∧
      (∀ t, (F (t, γ t)).2 = η (F (t, γ t)).1) ∧
      (∀ x', ∃ t, F (t, γ t) = (x', η x')) := by
  let x_img : ℝ → ℝ := fun t => (F (t, γ t)).1
  let w_img : ℝ → ℝ := fun t => (F (t, γ t)).2
  have hx_cont : Continuous x_img := continuous_iff_continuousAt.mpr fun t => continuous_fst.continuousAt.comp (hF_cont t)
  have hw_cont : Continuous w_img := continuous_iff_continuousAt.mpr fun t => continuous_snd.continuousAt.comp (hF_cont t)
  have hx_strict : StrictMono x_img := strictMono_of_deriv_pos fun t => by linarith [hder t]
  have hx_per : ∀ t, x_img (t + 1) = x_img t + 1 := fun t => by dsimp [x_img]; rw [hγ_per t, hF_per]
  have hw_per : ∀ t, w_img (t + 1) = w_img t := fun t => by dsimp [w_img]; rw [hγ_per t, hF_per]
  have hx_surj : Function.Surjective x_img := surj_of_deriv_ge_half hx_cont hx_per hder
  let Θ : ℝ → ℝ := Function.surjInv hx_surj
  have hx_Θ : ∀ u, x_img (Θ u) = u := Function.surjInv_eq hx_surj
  have hΘ_x : ∀ t, Θ (x_img t) = t := fun t => hx_strict.injective (hx_Θ (x_img t))
  have hΘ_cont : Continuous Θ := by
    have heq : Θ = (hx_strict.orderIsoOfSurjective x_img hx_surj).toHomeomorph.symm := funext fun u =>
      hx_strict.injective (by rw [hx_Θ]; exact ((hx_strict.orderIsoOfSurjective x_img hx_surj).apply_symm_apply u).symm)
    rw [heq]; exact (hx_strict.orderIsoOfSurjective x_img hx_surj).toHomeomorph.symm.continuous
  let η : ℝ → ℝ := fun u => w_img (Θ u)
  refine ⟨η, hw_cont.comp hΘ_cont, fun x => ?_, fun t => by dsimp [η]; rw [hΘ_x t], fun x' => ⟨Θ x', Prod.ext (hx_Θ x') rfl⟩⟩
  have hΘ_per : Θ (x + 1) = Θ x + 1 := hx_strict.injective (by rw [hx_Θ, hx_per, hx_Θ])
  dsimp [η]; rw [hΘ_per, hw_per]

end SmallParameterStandardMap.ReturnGeom.R02
