module

public import SmallParameterStandardMap.Rigidity.R11.Propagation
public import SmallParameterStandardMap.Rigidity.R11.Nodes.Interface
public import SmallParameterStandardMap.Rigidity.R11.ArcCharts.Interface
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

/-!
# Finite grids with many compatible crossings

We use a separate finite grid at each order. First restrict the horizontal indices
to those whose missing section has length at most 1/16. For *any* list of 2n of
those indices, all but a set of vertical indices of length at most 1/8 have at
least n compatible crossings. Two different lists therefore have a large common
set of vertical indices. This replaces the need to keep nested grids.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open ArcCharts


/-- A lower bound for the remaining mass after discarding a small set. -/
lemma mass_after_discard {α : Type*} [MeasurableSpace α] {μ : Measure α} {S A B : Set α}
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : S ⊆ A ∪ B)
    (hs : ENNReal.ofReal (x + y) ≤ μ S) (hb : μ B ≤ ENNReal.ofReal y) :
    ENNReal.ofReal x ≤ μ A := by
  rw [ENNReal.ofReal_add hx hy] at hs
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
    (hs.trans ((measure_mono h).trans ((measure_union_le _ _).trans (add_le_add le_rfl hb))))

lemma markov_real_threshold {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (hf : Measurable f) {x y : ℝ} (hx : 0 < x)
    (h : ∫⁻ a, f a ∂μ ≤ ENNReal.ofReal (x * y)) :
    μ {a | ENNReal.ofReal x ≤ f a} ≤ ENNReal.ofReal y := by
  rw [ENNReal.ofReal_mul hx.le] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hx).ne'
    ENNReal.ofReal_ne_top).mp ((mul_meas_ge_le_lintegral₀ hf.aemeasurable _).trans h)

/-- Separation used in the Lagrange denominator. -/
def Spaced (C : ℝ) (A : Finset ℝ) : Prop :=
  ∀ a ∈ A, (1 / C) ^ (A.card - 1) ≤ ∏ b ∈ A.erase a, |a - b|

/-- The same constant is used for all the two-dimensional grids, and for the
one-dimensional lists on which two finite interpolants are compared. -/
def GridSupply (C : ℝ) : Prop :=
  ∀ {K : Set (ℝ × ℝ)}, MeasurableSet K → K ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 →
    ENNReal.ofReal (1/4) ≤ volume K → ∀ {n : ℕ}, 1 ≤ n →
      ∃ A B : Finset ℝ, A.card = n ∧ B.card = n ∧ (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) ⊆ K ∧
        Spaced C A ∧ Spaced C B

lemma exists_gridSupply (hnodes : Nodes.Supply) : ∃ C : ℝ, 1 ≤ C ∧ GridSupply C := by
  obtain ⟨C,hC,h⟩ := hnodes (δ := 1/4) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro _ hK hsub hp _ hn
  obtain ⟨A,B,ha,hb,hAB,hs,ht⟩ := h hK hsub hp hn
  exact ⟨A,B,ha,hb,hAB,by unfold Spaced; rw [ha]; exact hs,
    by unfold Spaced; rw [hb]; exact ht⟩

lemma GridSupply.line {C : ℝ} (h : GridSupply C) {X : Set ℝ} (hm : MeasurableSet X)
    (hx : X ⊆ Icc (-1) 1) (hp : ENNReal.ofReal (1/4) ≤ volume X)
    {n : ℕ} (hn : 1 ≤ n) : ∃ A : Finset ℝ, A.card = n ∧ (↑A : Set ℝ) ⊆ X ∧ Spaced C A := by
  have hvol : ENNReal.ofReal (1/4) ≤ volume (X ×ˢ Icc (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      mul_one]
    exact hp
  obtain ⟨A,B,ha,hb,hAB,hs,_⟩ := h (hm.prod measurableSet_Icc)
    (Set.prod_mono hx (Icc_subset_Icc (by norm_num) le_rfl)) hvol hn
  obtain ⟨b, hB⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  exact ⟨A,ha,fun a ha' => (hAB (show (a,b) ∈ (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) from ⟨ha',hB⟩)).1,hs⟩

namespace ArcCharts.Prepared

variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {r C M : ℝ}
    (P : Prepared E Θ r C M)

/-- The missing crossing set. -/
def gaps := (P.G.A ×ˢ P.H.A) \ P.K

def gapsAt (b : ℝ) := (fun a => (a,b)) ⁻¹' P.gaps

lemma gaps_meas : MeasurableSet P.gaps :=
  (P.G.compact.measurableSet.prod P.H.compact.measurableSet).diff P.compact.measurableSet

lemma gapsAt_meas (b : ℝ) : MeasurableSet (P.gapsAt b) :=
  (measurable_id.prodMk measurable_const) P.gaps_meas

/-- Choose horizontal indices with uniformly large sections. -/
def selected := P.H.A \ {b | ENNReal.ofReal (1/16) ≤ volume (P.gapsAt b)}

lemma selected_meas : MeasurableSet P.selected :=
  P.H.compact.measurableSet.diff (measurableSet_le measurable_const
    (measurable_measure_prodMk_right (μ := volume) P.gaps_meas))

lemma selected_length : ENNReal.ofReal (3/4) ≤ volume P.selected := by
  have hm : Measurable (fun b => volume (P.gapsAt b)) :=
    measurable_measure_prodMk_right P.gaps_meas
  have hi : ∫⁻ b, volume (P.gapsAt b) ∂volume ≤ ENNReal.ofReal ((1/16) * (1/4)) := by
    change ∫⁻ b, volume ((fun a => (a,b)) ⁻¹' P.gaps) ∂volume ≤ _
    rw [← Measure.prod_apply_symm P.gaps_meas, ← Measure.volume_eq_prod]
    refine P.missing.trans_eq ?_
    norm_num [ENNReal.ofReal_div_of_pos]
  refine mass_after_discard (S := P.H.A) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/4)
    ?_ ?_ (markov_real_threshold hm (by norm_num) hi)
  · unfold selected
    exact fun b hb => or_iff_not_imp_right.mpr fun hn => ⟨hb,hn⟩
  · rw [show (3:ℝ)/4 + 1/4 = 1 by norm_num, ENNReal.ofReal_one]
    exact P.H.length

lemma selected_small {b : ℝ} (hb : b ∈ P.selected) :
    volume (P.gapsAt b) ≤ ENNReal.ofReal (1/16) := (lt_of_not_ge hb.2).le

def trimmed := P.K ∩ (P.G.A ×ˢ P.selected)

lemma trimmed_meas : MeasurableSet P.trimmed :=
  P.compact.measurableSet.inter (P.G.compact.measurableSet.prod P.selected_meas)

lemma trimmed_area : ENNReal.ofReal (1/4) ≤ volume P.trimmed := by
  have hgap : volume P.gaps ≤ ENNReal.ofReal (1/2) := by
    refine P.missing.trans ?_
    rw [show (1:ℝ≥0∞)/64 = ENNReal.ofReal (1/64) by norm_num [ENNReal.ofReal_div_of_pos]]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine mass_after_discard (S := P.G.A ×ˢ P.selected) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/2)
    ?_ ?_ hgap
  · intro p hp
    by_cases h : p ∈ P.K
    · exact Or.inl ⟨h,hp⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,h⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, show (1:ℝ)/4 + 1/2 = 3/4 by norm_num]
    exact (one_mul _).symm.le.trans (mul_le_mul' P.G.length P.selected_length)

lemma trimmed_sub : P.trimmed ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 :=
  inter_subset_left.trans (P.sub.trans (Set.prod_mono P.G.sub P.H.sub))

/-- Number of missing crossings with the indicated horizontal list. -/
def missed (B : Finset ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∑ b ∈ B, (P.gapsAt b).indicator (fun _ => (1 : ℝ≥0∞)) a

lemma measurable_missed (B : Finset ℝ) : Measurable (P.missed B) :=
  Finset.measurable_fun_sum _ fun b _ => measurable_const.indicator (P.gapsAt_meas b)

lemma missed_eq (B : Finset ℝ) (a : ℝ) :
    P.missed B a = ((B.filter fun b => a ∈ P.gapsAt b).card : ℝ≥0∞) := by
  simpa only [missed, Set.indicator, Pi.one_apply] using
    (Finset.sum_boole (R := ℝ≥0∞) (fun b => a ∈ P.gapsAt b) B)

lemma missed_integral {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ P.selected) :
    ∫⁻ a, P.missed B a ∂volume ≤ (B.card : ℝ≥0∞) * ENNReal.ofReal (1/16) := by
  unfold missed
  rw [lintegral_finsetSum _ (fun b _ => measurable_const.indicator (P.gapsAt_meas b))]
  calc
    _ ≤ ∑ _b ∈ B, ENNReal.ofReal (1/16) := Finset.sum_le_sum fun b hb => by
      exact (lintegral_indicator_one (μ := volume) (P.gapsAt_meas b)).trans_le
        (P.selected_small (hB hb))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- For a list of size `2*n`, every retained row has at least `n` hits. -/
def rows (B : Finset ℝ) (n : ℕ) :=
  P.G.A \ {a | (n : ℝ≥0∞) ≤ P.missed B a}

lemma rows_meas (B : Finset ℝ) (n : ℕ) : MeasurableSet (P.rows B n) :=
  P.G.compact.measurableSet.diff (measurableSet_le measurable_const (P.measurable_missed B))

lemma rows_loss {B : Finset ℝ} {n : ℕ} (hn : 1 ≤ n) (hcard : B.card = 2*n)
    (hB : (↑B : Set ℝ) ⊆ P.selected) :
    volume (P.G.A \ P.rows B n) ≤ ENNReal.ofReal (1/8) := by
  have hle : ∫⁻ a, P.missed B a ∂volume ≤ ENNReal.ofReal ((n:ℝ) * (1/8)) := by
    refine (P.missed_integral hB).trans_eq ?_
    rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hbad := markov_real_threshold (P.measurable_missed B)
    (Nat.cast_pos.mpr (by omega : 0 < n)) hle
  rw [ENNReal.ofReal_natCast] at hbad
  refine (measure_mono ?_).trans hbad
  exact fun _ ha => by_contra fun h => ha.2 ⟨ha.1,h⟩

lemma row_hits {B : Finset ℝ} {n : ℕ} (hcard : B.card = 2*n)
    (hB : (↑B : Set ℝ) ⊆ P.selected) {a : ℝ} (ha : a ∈ P.rows B n) :
    ∃ T : Finset ℝ, T ⊆ B ∧ T.card = n ∧ ∀ b ∈ T, (a,b) ∈ P.K := by
  have hlt : P.missed B a < n := lt_of_not_ge ha.2
  rw [P.missed_eq] at hlt
  have hmiss : (B.filter fun b => a ∈ P.gapsAt b).card < n := by exact_mod_cast hlt
  have hcount := Finset.card_filter_add_card_filter_not (s := B) (fun b => a ∈ P.gapsAt b)
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq
    (show n ≤ (B.filter fun b => ¬ a ∈ P.gapsAt b).card by omega)
  refine ⟨T,hT.trans (Finset.filter_subset _ _),hTc,fun b hb => ?_⟩
  obtain ⟨hb',hnot⟩ := Finset.mem_filter.mp (hT hb)
  by_contra hn
  exact hnot ⟨⟨ha.1,(hB hb').1⟩,hn⟩


/-- A finite grid and a large set of additional vertical indices. -/
structure Grid (D : ℝ) (n : ℕ) where
  A : Finset ℝ
  B : Finset ℝ
  sizeA : A.card = 2*n
  sizeB : B.card = 2*n
  subA : (↑A : Set ℝ) ⊆ P.G.A
  subB : (↑B : Set ℝ) ⊆ P.H.A
  sepA : Spaced D A
  sepB : Spaced D B
  cross : (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) ⊆ P.K
  U : Set ℝ
  meas : MeasurableSet U
  sub : U ⊆ P.G.A
  loss : volume (P.G.A \ U) ≤ ENNReal.ofReal (1/8)
  hits : ∀ a ∈ U, ∃ T : Finset ℝ, T ⊆ B ∧ T.card = n ∧ ∀ b ∈ T, (a,b) ∈ P.K

lemma exists_grid {D : ℝ} (hs : GridSupply D) {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (P.Grid D n) := by
  obtain ⟨A,B,hA,hB,hAB,hsA,hsB⟩ :=
    hs P.trimmed_meas P.trimmed_sub P.trimmed_area (show 1 ≤ 2*n by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have hsubA : (↑A : Set ℝ) ⊆ P.G.A := fun x hx =>
    (hAB (show (x,b) ∈ (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) from ⟨hx,hb⟩)).2.1
  have hsubB : (↑B : Set ℝ) ⊆ P.selected := fun y hy =>
    (hAB (show (a,y) ∈ (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) from ⟨ha,hy⟩)).2.2
  exact ⟨⟨A,B,hA,hB,hsubA,hsubB.trans sdiff_subset,hsA,hsB,hAB.trans inter_subset_left,
    P.rows B n,P.rows_meas B n,sdiff_subset,P.rows_loss hn hB hsubB,
    fun _ h => P.row_hits hB hsubB h⟩⟩

lemma common_rows_length {U V : Set ℝ} (hu : volume (P.G.A \ U) ≤ ENNReal.ofReal (1/8))
    (hv : volume (P.G.A \ V) ≤ ENNReal.ofReal (1/8)) :
    ENNReal.ofReal (1/4) ≤ volume (U ∩ V) := by
  have hb : volume ((P.G.A \ U) ∪ (P.G.A \ V)) ≤ ENNReal.ofReal (1/4) := by
    calc
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add hu hv)
      _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  refine mass_after_discard (S := P.G.A) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/4)
    ?_ ?_ hb
  · exact fun a ha => by
      by_cases h : a ∈ U
      · by_cases h' : a ∈ V
        · exact Or.inl ⟨h,h'⟩
        · exact Or.inr (Or.inr ⟨ha,h'⟩)
      · exact Or.inr (Or.inl ⟨ha,h⟩)
  · refine le_trans ?_ P.G.length
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

lemma compatible_area {U : Set ℝ} (hu : volume (P.G.A \ U) ≤ ENNReal.ofReal (1/8)) :
    ENNReal.ofReal (1/4) ≤ volume (P.K ∩ (Prod.fst ⁻¹' U)) := by
  have hh : volume P.H.A ≤ ENNReal.ofReal 2 := by
    refine (measure_mono P.H.sub).trans_eq ?_
    rw [Real.volume_Icc]
    norm_num
  have hb : volume ((P.G.A \ U) ×ˢ P.H.A) ≤ ENNReal.ofReal (1/4) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine (mul_le_mul' hu hh).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine mass_after_discard (S := P.K) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/4)
    ?_ ?_ hb
  · intro x hx
    by_cases h : x.1 ∈ U
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨⟨(P.sub hx).1,h⟩,(P.sub hx).2⟩
  · refine le_trans ?_ P.area
    rw [show (1:ℝ)/4 + 1/4 = 1/2 by norm_num]
    norm_num [ENNReal.ofReal_div_of_pos]

/-- Even if the grids at different orders have no common indices, a positive
area of the original compatible pairs lies on good rows infinitely often. -/
lemma frequently_compatible (U : ℕ → Set ℝ) (hm : ∀ n, MeasurableSet (U n))
    (hu : ∀ n, volume (P.G.A \ U n) ≤ ENNReal.ofReal (1/8)) :
    ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧ 0 < volume S ∧ S ⊆ P.K ∧
      ∀ p ∈ S, ∃ᶠ n in atTop, p.1 ∈ U n := by
  let T := fun i : ℕ => P.K ∩ ⋃ j ≥ i, Prod.fst ⁻¹' U j
  have hmeas : ∀ i, MeasurableSet (T i) := fun i =>
    P.compact.measurableSet.inter (MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => measurable_fst (hm j))
  have hanti : Antitone T := by
    intro i j hij p hp
    obtain ⟨k,hk,hp'⟩ := mem_iUnion₂.mp hp.2
    exact ⟨hp.1,mem_iUnion₂.mpr ⟨k,hij.trans hk,hp'⟩⟩
  have ht := tendsto_measure_iInter_atTop (μ := volume)
    (fun i => (hmeas i).nullMeasurableSet) hanti
    ⟨0,ne_top_of_le_ne_top P.compact.measure_lt_top.ne (measure_mono inter_subset_left)⟩
  have hpos : ENNReal.ofReal (1/4) ≤ volume (⋂ i, T i) := by
    refine ge_of_tendsto ht (Eventually.of_forall fun i => ?_)
    exact (P.compatible_area (hu i)).trans (measure_mono
      (inter_subset_inter_right _ (subset_iUnion₂ (s := fun j (_ : j ≥ i) => Prod.fst ⁻¹' U j)
        i le_rfl)))
  refine ⟨_, MeasurableSet.iInter hmeas, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num))
    hpos, fun p hp => (mem_iInter.mp hp 0).1, fun p hp => ?_⟩
  rw [frequently_atTop]
  intro i
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (mem_iInter.mp hp i).2
  exact ⟨j,hj,h⟩

end ArcCharts.Prepared


/-! ## Evaluating a holomorphic function on a finite set of graphs -/

lemma Spaced.map {D r : ℝ} {A : Finset ℝ} (h : Spaced D A) (hr : 0 ≤ r)
    {w : ℝ → ℂ} (hd : ∀ a ∈ A, ∀ b ∈ A, r / 2 * |a - b| ≤ ‖w a - w b‖)
    {a : ℝ} (ha : a ∈ A) :
    (r / (2 * D)) ^ (A.card - 1) ≤ ∏ b ∈ A.erase a, ‖w a - w b‖ := by
  calc
    _ = (r / 2) ^ (A.card - 1) * (1 / D) ^ (A.card - 1) := by
      rw [← mul_pow, show r / (2*D) = r / 2 * (1/D) by ring]
    _ ≤ (r / 2) ^ (A.card - 1) * ∏ b ∈ A.erase a, |a - b| :=
      mul_le_mul_of_nonneg_left (h a ha) (by positivity)
    _ = ∏ b ∈ A.erase a, (r / 2) * |a-b| := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem ha]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun b hb => hd a ha b (Finset.mem_of_mem_erase hb))

private lemma prod_erase_equiv {T : Finset ℝ} {n : ℕ} (e : Fin n ≃ T) (i : Fin n) (w : ℝ → ℂ) :
    (∏ j ∈ Finset.univ.erase i, ‖w (e i) - w (e j)‖) =
      ∏ b ∈ T.erase (e i).val, ‖w (e i) - w b‖ := by
  refine Finset.prod_bij (fun j _ => (e j).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hj).1
      (e.injective (Subtype.ext he)),(e j).property⟩
  · exact fun _ _ _ _ h => e.injective (Subtype.ext h)
  · intro b hb
    obtain ⟨hne,hb'⟩ := Finset.mem_erase.mp hb
    obtain ⟨j,hj⟩ := e.surjective ⟨b,hb'⟩
    have hv : (e j).val = b := congrArg Subtype.val hj
    exact ⟨j,Finset.mem_erase.mpr ⟨fun he => hne (he ▸ hv.symm),Finset.mem_univ _⟩,hv⟩

lemma norm_le_of_finite_zeros {T : Finset ℝ} {n : ℕ} {w : ℝ → ℂ} {f : ℂ → ℂ}
    {R ρ A : ℝ} (hR : 0 < R) (hρ : ρ ≤ R / 4)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hA : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ A)
    (hcard : T.card = n) (hi : InjOn w T) (hw : ∀ a ∈ T, ‖w a‖ ≤ ρ)
    (hzero : ∀ a ∈ T, f (w a) = 0) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖f z‖ ≤ A * (8 * ρ / R) ^ n := by
  let e : Fin n ≃ T := (Finset.equivFinOfCardEq hcard).symm
  refine norm_le_of_disk_zeros (a := fun j => w (e j)) hR hρ hf hA ?_
    (fun j => hw _ (e j).property) (fun j => hzero _ (e j).property) hz
  exact fun i j h => e.injective (Subtype.ext (hi (e i).property (e j).property h))

lemma norm_le_of_finite_nodes {T : Finset ℝ} {n : ℕ} {w : ℝ → ℂ} {f : ℂ → ℂ}
    {R ρ A B D : ℝ} (hR : 0 < R) (hρ : ρ ≤ R / 4)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hA : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ A) (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hcard : T.card = n) (hi : InjOn w T) (hw : ∀ a ∈ T, ‖w a‖ ≤ ρ)
    (hsep : ∀ a ∈ T, (ρ / D) ^ (T.card - 1) ≤ ∏ b ∈ T.erase a, ‖w a - w b‖)
    (hB : ∀ a ∈ T, ‖f (w a)‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖f z‖ ≤ B * (16 * D) ^ n + A * (8 * ρ / R) ^ n := by
  let e : Fin n ≃ T := (Finset.equivFinOfCardEq hcard).symm
  refine norm_le_of_disk_nodes (a := fun j => w (e j)) hR hρ hf hA hn hD ?_
    (fun j => hw _ (e j).property) ?_ (fun j => hB _ (e j).property) hz
  · exact fun i j h => e.injective (Subtype.ext (hi (e i).property (e j).property h))
  · intro i
    have h := hsep _ (e i).property
    rw [hcard] at h
    exact h.trans_eq (prod_erase_equiv e i w).symm

end SmallParameterStandardMap.Rigidity.R11
