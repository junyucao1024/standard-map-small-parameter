module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1c2b3_GoodCompactExhaust

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c2a): Countable Disjoint Lipschitz Graphs and Atomic Conditional Weights

From Stage 2c1 (`exhaust_sigmaFin_by_goodCompactPieces`), constructs the countable disjoint
Lipschitz graph decomposition `GraphDecomp C` of `C.σ_fin` and the explicit Borel conditional
atom weight `α : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode → ℝ≥0∞`:
1. Finite small-diameter (`≤ 1` in both `z₁` and `z₂`) subdivision of every global-Lipschitz
   `GoodCompactPiece C`, giving injectivity of `Prod.fst` on each piece (`eq_of_fst_eq_on_small_globalLip`).
2. `GraphDecomp C`: countable sequence of compact pieces `P n`, measurable graph maps `Θ n`
   (continuous on `K_base n`, Lipschitz in lifted coordinates), pairwise disjoint Borel graph sets
   `G n = { x | x.1 ∈ S n ∧ x.2 = Θ n x.1 }` exhausting `C.σ_fin`, Radon–Nikodym weights `w n`,
   and combined Borel atom weight `α`.
3. Exact atomic disintegration (`lintegral_eq_sum_graphs`), positivity & upper bound
   (`0 < α x ≤ 1` `C.σ_fin`-a.e.), normalization (`∑' n, 1_{S n} w n = 1` a.e.), and
   `C.σ_fin.fst ≪ orientedArea L₁.schedule`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Lift injectivity on diameter `< 2π` and small-diameter subdivision -/

lemma radianLiftProj_inj_of_norm2_lt_two_pi {z z' : ℝ × ℝ}
    (hproj : radianLiftProj z' = radianLiftProj z) (hdist : norm2 (z' - z) < 2 * Real.pi) :
    z' = z := by
  obtain ⟨k₁, k₂, h⟩ := (radianLiftProj_eq_iff z' z).mp hproj
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hlt1 : |z'.1 - z.1| < 2 * Real.pi := by
    have hle : |z'.1 - z.1| ≤ norm2 (z' - z) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg (z'.2 - z.2)])
    exact lt_of_le_of_lt hle hdist
  have hlt2 : |z'.2 - z.2| < 2 * Real.pi := by
    have hle : |z'.2 - z.2| ≤ norm2 (z' - z) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg (z'.1 - z.1)])
    exact lt_of_le_of_lt hle hdist
  have hk1 : k₁ = 0 := by
    have hsub : z'.1 - z.1 = (k₁ : ℝ) * (2 * Real.pi) := by linarith [congrArg Prod.fst h]
    rw [hsub, abs_mul, abs_of_pos hpi_pos] at hlt1
    have hlt_one : |(k₁ : ℝ)| < 1 := by nlinarith
    have ⟨ha, hb⟩ := abs_lt.mp hlt_one
    have ha' : (-1 : ℤ) < k₁ := by exact_mod_cast ha
    have hb' : k₁ < (1 : ℤ) := by exact_mod_cast hb
    omega
  have hk2 : k₂ = 0 := by
    have hsub : z'.2 - z.2 = (k₂ : ℝ) * (2 * Real.pi) := by linarith [congrArg Prod.snd h]
    rw [hsub, abs_mul, abs_of_pos hpi_pos] at hlt2
    have hlt_one : |(k₂ : ℝ)| < 1 := by nlinarith
    have ⟨ha, hb⟩ := abs_lt.mp hlt_one
    have ha' : (-1 : ℤ) < k₂ := by exact_mod_cast ha
    have hb' : k₂ < (1 : ℤ) := by exact_mod_cast hb
    omega
  subst hk1 hk2
  simpa using h

/-- Finite subdivision of a global-Lipschitz `GoodCompactPiece C` into compact subpieces of
diameter `≤ 1` in both `P.z₁` and `P.z₂`. -/
lemma subdivide_goodCompactPiece_small_diam {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C) {C_lip : ℝ}
    (hlip : ∀ x ∈ P.K, ∀ x' ∈ P.K, projJetDist P x x' ≤ C_lip * norm2 (P.z₁ x' - P.z₁ x)) :
    ∃ (M : ℕ) (Q : Fin M → GoodCompactPiece C),
      P.K = ⋃ j : Fin M, (Q j).K ∧
      (∀ j : Fin M, (Q j).E₁ = P.E₁ ∧ (Q j).Y₁ = P.Y₁) ∧
      ∀ j : Fin M,
        (∀ x ∈ (Q j).K, ∀ x' ∈ (Q j).K,
          projJetDist (Q j) x x' ≤ C_lip * norm2 ((Q j).z₁ x' - (Q j).z₁ x) ∧
          norm2 ((Q j).z₁ x' - (Q j).z₁ x) ≤ 1 ∧
          norm2 ((Q j).z₂ x' - (Q j).z₂ x) ≤ 1) := by
  have hn2 : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  let d_pair := fun c y => max (norm2 (P.z₁ y - P.z₁ c)) (norm2 (P.z₂ y - P.z₂ c))
  have hcont_c : ∀ c, ContinuousOn (d_pair c) P.K := fun c =>
    (hn2.comp_continuousOn (P.z₁_cont.sub (continuousOn_const (c := P.z₁ c)))).sup
      (hn2.comp_continuousOn (P.z₂_cont.sub (continuousOn_const (c := P.z₂ c))))
  have hopen_c : ∀ c ∈ P.K, ∃ V : Set _, IsOpen V ∧ c ∈ V ∧ ∀ y ∈ P.K ∩ V, d_pair c y < 1 / 2 := fun c hc => by
    have h0 : d_pair c c = 0 := by simp [d_pair, norm2, normSq2]
    have hnhds : { y | d_pair c y < 1 / 2 } ∈ 𝓝[P.K] c :=
      (hcont_c c c hc).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds (show d_pair c c < 1 / 2 by rw [h0]; norm_num))
    obtain ⟨V, hV_open, hcV, hV_sub⟩ := mem_nhdsWithin.mp hnhds
    exact ⟨V, hV_open, hcV, fun y ⟨hyK, hyV⟩ => hV_sub ⟨hyV, hyK⟩⟩
  let V_of : P.K → Set _ := fun c => (hopen_c c.1 c.2).choose
  have hV_open : ∀ c : P.K, IsOpen (V_of c) := fun c => (hopen_c c.1 c.2).choose_spec.1
  have hV_mem : ∀ c : P.K, c.1 ∈ V_of c := fun c => (hopen_c c.1 c.2).choose_spec.2.1
  have hV_lt : ∀ c : P.K, ∀ y ∈ P.K ∩ V_of c, d_pair c.1 y < 1 / 2 := fun c => (hopen_c c.1 c.2).choose_spec.2.2
  have hcov : P.K ⊆ ⋃ c : P.K, V_of c := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem ⟨x, hx⟩⟩
  obtain ⟨t, ht_cov⟩ := P.K_compact.elim_finite_subcover V_of hV_open hcov
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let K_piece : Fin t.card → Set _ := fun j => P.K ∩ { y | d_pair (e j).1.1 y ≤ 1 / 2 }
  have hK_comp : ∀ j : Fin t.card, IsCompact (K_piece j) := fun j => by
    have hcl : IsClosed { y : P.K | d_pair (e j).1.1 y.1 ≤ 1 / 2 } :=
      isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp (hcont_c (e j).1.1))
    have hKsub : K_piece j = ((↑) : P.K → _) '' { y : P.K | d_pair (e j).1.1 y.1 ≤ 1 / 2 } := by
      ext y; simp only [K_piece, mem_inter_iff, mem_ofPred_eq, mem_image, Subtype.exists]
      exact ⟨fun ⟨hyK, hle⟩ => ⟨y, hyK, hle, rfl⟩, fun ⟨_, hyK, hle, heq⟩ => by subst heq; exact ⟨hyK, hle⟩⟩
    rw [hKsub]
    have : CompactSpace P.K := isCompact_iff_compactSpace.mp P.K_compact
    exact hcl.isCompact.image continuous_subtypeVal
  let Q : Fin t.card → GoodCompactPiece C := fun j => P.restrict (K_piece j) (hK_comp j) inter_subset_left
  refine ⟨t.card, Q, ?_, fun _ => ⟨rfl, rfl⟩, fun j x hx x' hx' => ?_⟩
  · ext y; simp only [mem_iUnion]
    constructor
    · intro hyK
      obtain ⟨c, hc_t, hyV⟩ := mem_iUnion₂.mp (ht_cov hyK)
      exact ⟨e.symm ⟨c, hc_t⟩, hyK, by simpa [e.apply_symm_apply] using (hV_lt c y ⟨hyK, hyV⟩).le⟩
    · rintro ⟨j, hyK, _⟩; exact hyK
  · have htri : ∀ (u v w : ℝ × ℝ), norm2 (w - v) ≤ norm2 (w - u) + norm2 (v - u) := fun u v w => by
      have h1 : w - v = (w - u) + (-(v - u)) := by ext <;> simp
      rw [h1]
      calc norm2 ((w - u) + -(v - u)) ≤ norm2 (w - u) + norm2 (-(v - u)) := norm2_add_le _ _
        _ = norm2 (w - u) + norm2 (v - u) := by
          congr 1; unfold norm2 normSq2; simp only [Prod.fst_neg, Prod.snd_neg, neg_sq]
    have hd1 : norm2 (P.z₁ x' - P.z₁ x) ≤ 1 := by
      have h1 : norm2 (P.z₁ x' - P.z₁ (e j).1.1) ≤ 1 / 2 := (le_max_left _ _).trans hx'.2
      have h2 : norm2 (P.z₁ x - P.z₁ (e j).1.1) ≤ 1 / 2 := (le_max_left _ _).trans hx.2
      linarith [htri (P.z₁ (e j).1.1) (P.z₁ x) (P.z₁ x')]
    have hd2 : norm2 (P.z₂ x' - P.z₂ x) ≤ 1 := by
      have h1 : norm2 (P.z₂ x' - P.z₂ (e j).1.1) ≤ 1 / 2 := (le_max_right _ _).trans hx'.2
      have h2 : norm2 (P.z₂ x - P.z₂ (e j).1.1) ≤ 1 / 2 := (le_max_right _ _).trans hx.2
      linarith [htri (P.z₂ (e j).1.1) (P.z₂ x) (P.z₂ x')]
    exact ⟨hlip x hx.1 x' hx'.1, hd1, hd2⟩

/-- On any small-diameter global-Lipschitz `GoodCompactPiece C`, `Prod.fst` is injective on `P.K`. -/
lemma eq_of_fst_eq_on_small_globalLip {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C) {C_lip : ℝ}
    (hlip : ∀ x ∈ P.K, ∀ x' ∈ P.K,
      projJetDist P x x' ≤ C_lip * norm2 (P.z₁ x' - P.z₁ x) ∧
      norm2 (P.z₁ x' - P.z₁ x) ≤ 1)
    {x x' : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ P.K) (hx' : x' ∈ P.K) (hfst : x.1 = x'.1) : x.2 = x'.2 := by
  have hm := P.mem_spec x hx
  have hm' := P.mem_spec x' hx'
  have hz₁_proj : radianLiftProj (P.z₁ x') = radianLiftProj (P.z₁ x) := by
    rw [hm.2.2.2.2.1, hm'.2.2.2.2.1, hfst]
  have hz₁_eq : P.z₁ x' = P.z₁ x :=
    radianLiftProj_inj_of_norm2_lt_two_pi hz₁_proj (lt_of_le_of_lt (hlip x hx x' hx').2 (by linarith [Real.pi_gt_three]))
  have hdist0 : projJetDist P x x' = 0 := by
    have hle := (hlip x hx x' hx').1
    rw [hz₁_eq, sub_self, show norm2 (0 : ℝ × ℝ) = 0 by simp [norm2, normSq2], mul_zero] at hle
    exact le_antisymm hle (projJetDist_nonneg P x x')
  unfold projJetDist at hdist0
  have hn2_eq0 : ∀ {u v : ℝ × ℝ}, norm2 (v - u) = 0 → v = u := fun {u v} h0 => by
    unfold norm2 normSq2 at h0; have hsq := Real.sqrt_eq_zero'.mp h0
    simp only [Prod.fst_sub, Prod.snd_sub] at hsq
    have h1 : v.1 - u.1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)])
    have h2 : v.2 - u.2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)])
    exact Prod.ext (by linarith) (by linarith)
  have hz₂_eq : P.z₂ x' = P.z₂ x :=
    hn2_eq0 (by linarith [hdist0, norm2_nonneg_r11 (P.z₂ x' - P.z₂ x),
      norm2_nonneg_r11 (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2),
      norm2_nonneg_r11 ((2 : ℝ) • (P.w2₂_0 x' + P.b₁ x' • x'.2.2.2.2.2.2.2) -
        (2 : ℝ) • (P.w2₂_0 x + P.b₁ x • x.2.2.2.2.2.2.2))])
  have hY₂_eq : x'.2.2.2.2.2.2.2 = x.2.2.2.2.2.2.2 :=
    hn2_eq0 (by linarith [hdist0, norm2_nonneg_r11 (P.z₂ x' - P.z₂ x),
      norm2_nonneg_r11 (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2),
      norm2_nonneg_r11 ((2 : ℝ) • (P.w2₂_0 x' + P.b₁ x' • x'.2.2.2.2.2.2.2) -
        (2 : ℝ) • (P.w2₂_0 x + P.b₁ x • x.2.2.2.2.2.2.2))])
  have hz₂_tor : x'.2.2.2.2.2.1 = x.2.2.2.2.2.1 := by
    rw [← hm.2.2.2.2.2.1, ← hm'.2.2.2.2.2.1, hz₂_eq]
  obtain ⟨χ₂, hreg₂⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨χ₂', hreg₂'⟩ := hm'.2.2.2.2.2.2.2.2.2.2.2.1
  have hbr₂ : L₂.multiplier * det2 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 = 1 := by
    have := hm.2.2.2.2.2.2.2.2.2.1; rwa [det_B_orth] at this
  have hbr₂' : L₂.multiplier * det2 x'.2.2.2.2.2.2.1 x'.2.2.2.2.2.2.2 = 1 := by
    have := hm'.2.2.2.2.2.2.2.2.2.1; rwa [det_B_orth] at this
  have hE₂_eq : x'.2.2.2.2.2.2.1 = x.2.2.2.2.2.2.1 := by
    rw [← expandVecLim_eq_of_regular hreg₂ hbr₂, ← expandVecLim_eq_of_regular hreg₂' hbr₂', hz₂_tor, hY₂_eq]
  have hlbl : labelCodeOf x.2 = labelCodeOf x'.2 := hm.2.2.1.trans hm'.2.2.1.symm
  have h1 : x.2.1 = x'.2.1 := congrArg (fun u : Bool × ℝ × ℝ => u.1) hlbl
  have h2 : x.2.2.1 = x'.2.2.1 := congrArg (fun u : Bool × ℝ × ℝ => u.2.1) hlbl
  have h3 : x.2.2.2.1 = x'.2.2.2.1 := congrArg (fun u : Bool × ℝ × ℝ => u.2.2) hlbl
  have h4 : x.2.2.2.2.1 = x'.2.2.2.2.1 := hm.2.2.2.1.trans hm'.2.2.2.1.symm
  rcases x with ⟨_, b1, A1, a1, k1, z1, E1, Y1⟩
  rcases x' with ⟨_, b2, A2, a2, k2, z2, E2, Y2⟩
  dsimp only at h1 h2 h3 h4 hz₂_tor hE₂_eq hY₂_eq
  rw [h1, h2, h3, h4, hz₂_tor, hE₂_eq, hY₂_eq]

/-! ### 2. Countable disjoint graph decomposition and conditional atom weights -/

private def defaultCrossingCode : CrossingCode :=
  (false, 1, 1, 0, radianLiftProj (0, 0), (1, 0), (0, 1))

private lemma t2Space_orientedBase (d : SineSchedule) :
    T2Space ((Fin d.period × RadianTorus) × Bool) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : T2Space RadianCircle := inferInstance
  have : T2Space RadianTorus := inferInstance
  have : T2Space (Fin d.period × RadianTorus) := inferInstance
  exact inferInstance

private lemma t2Space_compSpace (d : SineSchedule) :
    T2Space (((Fin d.period × RadianTorus) × Bool) × CrossingCode) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : T2Space RadianCircle := inferInstance
  have : T2Space RadianTorus := inferInstance
  have : T2Space (Fin d.period × RadianTorus) := inferInstance
  have : T2Space ((Fin d.period × RadianTorus) × Bool) := inferInstance
  have : T2Space ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : T2Space (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : T2Space (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : T2Space (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : T2Space (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : T2Space CrossingCode := inferInstance
  exact inferInstance

private lemma borelSpace_orientedBase (d : SineSchedule) :
    BorelSpace ((Fin d.period × RadianTorus) × Bool) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : SecondCountableTopology RadianCircle := inferInstance
  have : BorelSpace RadianCircle := inferInstance
  have : BorelSpace RadianTorus := inferInstance
  have : BorelSpace (Fin d.period × RadianTorus) := inferInstance
  exact inferInstance

private lemma borelSpace_crossingCode : BorelSpace CrossingCode := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : SecondCountableTopology RadianCircle := inferInstance
  have : BorelSpace RadianCircle := inferInstance
  have : BorelSpace RadianTorus := inferInstance
  have : BorelSpace ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have : BorelSpace (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  exact inferInstance

/-- Build a globally Borel-measurable graph function `Θ` on `Q`, continuous on `Prod.fst '' P.K`,
satisfying `Θ x.1 = x.2` for all `x ∈ P.K`, whenever `Prod.fst` is injective on compact `P.K`. -/
private lemma exists_graph_map_of_compact_inj {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C)
    (hinj : ∀ x ∈ P.K, ∀ x' ∈ P.K, x.1 = x'.1 → x.2 = x'.2) :
    ∃ Θ : ((Fin L₁.schedule.period × RadianTorus) × Bool) → CrossingCode,
      Measurable Θ ∧ ContinuousOn Θ (Prod.fst '' P.K) ∧
      ∀ x ∈ P.K, Θ x.1 = x.2 := by
  let Q := (Fin L₁.schedule.period × RadianTorus) × Bool
  have : T2Space Q := t2Space_orientedBase L₁.schedule
  have : BorelSpace Q := borelSpace_orientedBase L₁.schedule
  have : BorelSpace CrossingCode := borelSpace_crossingCode
  let K_b : Set Q := Prod.fst '' P.K
  have hKb_comp : IsCompact K_b := P.K_compact.image continuous_fst
  have hKb_cl : IsClosed K_b := hKb_comp.isClosed
  have hKb_m : MeasurableSet K_b := hKb_cl.measurableSet
  let Θ : Q → CrossingCode := fun q =>
    if h : q ∈ K_b then (Classical.choose h).2 else defaultCrossingCode
  have hΘ_eq : ∀ x ∈ P.K, Θ x.1 = x.2 := fun x hx => by
    have hmem : x.1 ∈ K_b := ⟨x, hx, rfl⟩
    simp only [Θ, hmem, ↓reduceDIte]
    exact hinj (Classical.choose hmem) (Classical.choose_spec hmem).1 x hx (Classical.choose_spec hmem).2
  have hcont_sub : Continuous (fun q : K_b => Θ q.1) := by
    rw [continuous_iff_isClosed]
    intro F_cl hF_cl
    have himg_eq : (fun q : K_b => Θ q.1) ⁻¹' F_cl =
        ((↑) : K_b → Q) ⁻¹' (Prod.fst '' (P.K ∩ Prod.snd ⁻¹' F_cl)) := by
      ext ⟨q, hq⟩
      simp only [mem_preimage, mem_image, mem_inter_iff]
      constructor
      · intro hF
        obtain ⟨x, hxK, hxq⟩ := hq
        refine ⟨x, ⟨hxK, ?_⟩, hxq⟩
        rw [← hxq, hΘ_eq x hxK] at hF; exact hF
      · rintro ⟨x, ⟨hxK, hxF⟩, hxq⟩
        rwa [← hxq, hΘ_eq x hxK]
    rw [himg_eq]
    have hcl_img : IsClosed (Prod.fst '' (P.K ∩ Prod.snd ⁻¹' F_cl)) :=
      ((P.K_compact.inter_right (hF_cl.preimage continuous_snd)).image continuous_fst).isClosed
    exact hcl_img.preimage continuous_subtypeVal
  have hcont_on : ContinuousOn Θ K_b := continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hmeas : Measurable Θ := by
    intro B hB
    have hpre_sub : MeasurableSet (K_b ∩ Θ ⁻¹' B) := by
      have hm1 : MeasurableSet ((fun q : K_b => Θ q.1) ⁻¹' B) := hcont_sub.measurable hB
      have himg : ((↑) : K_b → Q) '' ((fun q : K_b => Θ q.1) ⁻¹' B) = K_b ∩ Θ ⁻¹' B := by
        ext q; simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists]
        exact ⟨fun ⟨_, hqK, hqB, heq⟩ => by subst heq; exact ⟨hqK, hqB⟩, fun ⟨hqK, hqB⟩ => ⟨q, hqK, hqB, rfl⟩⟩
      rw [← himg]; exact hKb_m.subtype_image hm1
    have hsplit : Θ ⁻¹' B = (K_b ∩ Θ ⁻¹' B) ∪ (K_bᶜ ∩ if defaultCrossingCode ∈ B then univ else ∅) := by
      ext q; by_cases hq : q ∈ K_b
      · simp [hq]
      · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hq, false_and, false_or]
        simp only [Θ, hq, ↓reduceDIte]
        by_cases hd : defaultCrossingCode ∈ B <;> simp [hd]
    rw [hsplit]
    refine hpre_sub.union (hKb_m.compl.inter ?_)
    split_ifs <;> simp
  exact ⟨Θ, hmeas, hcont_on, hΘ_eq⟩

/-- Countable disjoint Lipschitz graph decomposition of `C.σ_fin`, together with the explicit
Borel conditional atom weights `w n` and `α`. -/
structure GraphDecomp {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) where
  P : ℕ → GoodCompactPiece C
  C_lip : ℕ → ℝ
  hClip_nn : ∀ n, 0 ≤ C_lip n
  hP_lip : ∀ n, ∀ x ∈ (P n).K, ∀ x' ∈ (P n).K,
    projJetDist (P n) x x' ≤ C_lip n * norm2 ((P n).z₁ x' - (P n).z₁ x) ∧
    norm2 ((P n).z₁ x' - (P n).z₁ x) ≤ 1 ∧
    norm2 ((P n).z₂ x' - (P n).z₂ x) ≤ 1
  Θ : ℕ → ((Fin L₁.schedule.period × RadianTorus) × Bool) → CrossingCode
  Θ_meas : ∀ n, Measurable (Θ n)
  Θ_cont : ∀ n, ContinuousOn (Θ n) (Prod.fst '' (P n).K)
  Θ_eq : ∀ n, ∀ x ∈ (P n).K, Θ n x.1 = x.2
  hK_null : C.σ_fin (⋃ n : ℕ, (P n).K)ᶜ = 0

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Compact base projection of piece `n`. -/
def K_base (n : ℕ) : Set ((Fin L₁.schedule.period × RadianTorus) × Bool) :=
  Prod.fst '' (D.P n).K

/-- Borel base domain of the `n`-th disjointified graph piece. -/
def S (n : ℕ) : Set ((Fin L₁.schedule.period × RadianTorus) × Bool) :=
  { q | q ∈ D.K_base n ∧ ∀ j < n, (q, D.Θ n q) ∉ (D.P j).K }

/-- `n`-th disjointified Borel graph piece in compensated space. -/
def G (n : ℕ) : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
  { x | x.1 ∈ D.S n ∧ x.2 = D.Θ n x.1 }

/-- Projected finite measure on the base from graph `n`. -/
def ν (n : ℕ) : Measure ((Fin L₁.schedule.period × RadianTorus) × Bool) :=
  (C.σ_fin.restrict (D.G n)).map Prod.fst

/-- Conditional atom weight of graph `n` given the oriented base `q`. -/
def w (n : ℕ) : ((Fin L₁.schedule.period × RadianTorus) × Bool) → ℝ≥0∞ :=
  (D.ν n).rnDeriv C.σ_fin.fst

/-- Combined Borel conditional atom weight `α(q, W)` on compensated space. -/
def α (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) : ℝ≥0∞ :=
  ∑' n : ℕ, if x.1 ∈ D.S n ∧ D.Θ n x.1 = x.2 then D.w n x.1 else 0

lemma isCompact_K_base (n : ℕ) : IsCompact (D.K_base n) := (D.P n).K_compact.image continuous_fst

lemma measurableSet_P_K (n : ℕ) : MeasurableSet (D.P n).K := by
  have : T2Space (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) := t2Space_compSpace L₁.schedule
  have : BorelSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) := by
    have : BorelSpace ((Fin L₁.schedule.period × RadianTorus) × Bool) := borelSpace_orientedBase L₁.schedule
    have : BorelSpace CrossingCode := borelSpace_crossingCode
    have : SecondCountableTopology ((Fin L₁.schedule.period × RadianTorus) × Bool) := by
      have : PolishSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) := polishSpace_compSpace L₁.schedule
      have : PolishSpace RadianCircle := polishSpace_radianCircle
      have : PolishSpace RadianTorus := inferInstance
      have : PolishSpace (Fin L₁.schedule.period × RadianTorus) := inferInstance
      have : PolishSpace ((Fin L₁.schedule.period × RadianTorus) × Bool) := inferInstance
      exact inferInstance
    have : SecondCountableTopology CrossingCode := by
      have : PolishSpace CrossingCode := polishSpace_crossingCode
      exact inferInstance
    exact inferInstance
  exact (D.P n).K_compact.isClosed.measurableSet

lemma measurableSet_K_base (n : ℕ) : MeasurableSet (D.K_base n) := by
  have : T2Space ((Fin L₁.schedule.period × RadianTorus) × Bool) := t2Space_orientedBase L₁.schedule
  have : BorelSpace ((Fin L₁.schedule.period × RadianTorus) × Bool) := borelSpace_orientedBase L₁.schedule
  exact (D.isCompact_K_base n).isClosed.measurableSet

lemma measurableSet_S (n : ℕ) : MeasurableSet (D.S n) := by
  have heq : D.S n = D.K_base n ∩ ⋂ j : Fin n, ((fun q => (q, D.Θ n q)) ⁻¹' (D.P j.val).K)ᶜ := by
    ext q; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j => h2 j.val j.isLt⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 ⟨j, hj⟩⟩⟩
  rw [heq]
  exact (D.measurableSet_K_base n).inter (MeasurableSet.iInter fun j =>
    ((measurable_id.prodMk (D.Θ_meas n)) (D.measurableSet_P_K j.val)).compl)

lemma G_eq_diff (n : ℕ) : D.G n = (D.P n).K \ ⋃ j < n, (D.P j).K := by
  ext x
  simp only [G, S, K_base, mem_ofPred_eq, Set.mem_sdiff, mem_image]
  constructor
  · rintro ⟨⟨⟨y, hyK, hy1⟩, hnot⟩, hx2⟩
    have hy2 : y.2 = x.2 := by rw [hx2, ← hy1, D.Θ_eq n y hyK]
    have hxy : x = y := Prod.ext hy1.symm hy2.symm
    refine ⟨hxy ▸ hyK, fun hU => ?_⟩
    obtain ⟨j, hj, hxP⟩ := mem_iUnion₂.mp hU
    exact hnot j hj (by rwa [← hx2])
  · rintro ⟨hxK, hnot⟩
    have hx2 : x.2 = D.Θ n x.1 := (D.Θ_eq n x hxK).symm
    refine ⟨⟨⟨x, hxK, rfl⟩, fun j hj hxP => hnot (mem_iUnion₂.mpr ⟨j, hj, ?_⟩)⟩, hx2⟩
    rwa [← hx2] at hxP

lemma measurableSet_G (n : ℕ) : MeasurableSet (D.G n) := by
  rw [D.G_eq_diff n]
  exact (D.measurableSet_P_K n).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => D.measurableSet_P_K j)

lemma G_pairwiseDisjoint : Pairwise (Disjoint on D.G) := by
  intro m n hmn
  change Disjoint (D.G m) (D.G n)
  rw [Set.disjoint_left]
  intro x hxm hxn
  rw [D.G_eq_diff m] at hxm; rw [D.G_eq_diff n] at hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact hxn.2 (mem_iUnion₂.mpr ⟨m, hlt, hxm.1⟩)
  · exact hxm.2 (mem_iUnion₂.mpr ⟨n, hgt, hxn.1⟩)

lemma iUnion_G_eq : (⋃ n : ℕ, D.G n) = ⋃ n : ℕ, (D.P n).K := by
  ext x; simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩; rw [D.G_eq_diff n] at hn; exact ⟨n, hn.1⟩
  · intro hex
    let m := Nat.find hex
    have hm : x ∈ (D.P m).K := Nat.find_spec hex
    refine ⟨m, ?_⟩
    rw [D.G_eq_diff m]
    exact ⟨hm, fun h => by obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h; exact Nat.find_min hex hj hxj⟩

lemma iUnion_G_compl_null : C.σ_fin (⋃ n : ℕ, D.G n)ᶜ = 0 := by
  rw [D.iUnion_G_eq]; exact D.hK_null

lemma ν_le_fst (n : ℕ) : D.ν n ≤ C.σ_fin.fst :=
  Measure.map_mono Measure.restrict_le_self measurable_fst

lemma ν_ac_fst (n : ℕ) : D.ν n ≪ C.σ_fin.fst :=
  Measure.absolutelyContinuous_of_le (D.ν_le_fst n)

lemma withDensity_w (n : ℕ) : C.σ_fin.fst.withDensity (D.w n) = D.ν n := by
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  have : IsFiniteMeasure C.σ_fin.fst := Measure.isFiniteMeasure_map C.σ_fin Prod.fst
  have : IsFiniteMeasure (D.ν n) := Measure.isFiniteMeasure_map _ Prod.fst
  exact Measure.withDensity_rnDeriv_eq (D.ν n) C.σ_fin.fst (D.ν_ac_fst n)

lemma measurable_w (n : ℕ) : Measurable (D.w n) := Measure.measurable_rnDeriv _ _

lemma measurable_α : Measurable D.α := by
  have : T2Space CrossingCode := by
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have : T2Space RadianCircle := inferInstance
    have : T2Space RadianTorus := inferInstance
    have : T2Space ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : T2Space (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : T2Space (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : T2Space (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : T2Space (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    exact inferInstance
  have : BorelSpace CrossingCode := borelSpace_crossingCode
  have : SecondCountableTopology CrossingCode := by
    have : PolishSpace CrossingCode := polishSpace_crossingCode
    exact inferInstance
  refine Measurable.tsum fun n => ?_
  have hm_set : MeasurableSet { x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
      x.1 ∈ D.S n ∧ D.Θ n x.1 = x.2 } :=
    (measurable_fst (D.measurableSet_S n)).inter
      (measurableSet_eq_fun ((D.Θ_meas n).comp measurable_fst) measurable_snd)
  exact Measurable.ite hm_set ((D.measurable_w n).comp measurable_fst) measurable_const

lemma α_eq_w_on_G {n : ℕ} {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ D.G n) : D.α x = D.w n x.1 := by
  unfold α
  rw [tsum_eq_single n]
  · have hcond : x.1 ∈ D.S n ∧ D.Θ n x.1 = x.2 := ⟨hx.1, hx.2.symm⟩
    simp only [hcond, and_self, ↓reduceIte]
  · intro m hmn
    have hnot : ¬ (x.1 ∈ D.S m ∧ D.Θ m x.1 = x.2) := fun ⟨h1, h2⟩ =>
      Set.disjoint_left.mp (D.G_pairwiseDisjoint hmn) ⟨h1, h2.symm⟩ hx
    simp only [hnot, ↓reduceIte]

lemma w_le_one_ae (n : ℕ) : ∀ᵐ q ∂C.σ_fin.fst, D.w n q ≤ 1 := by
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  have : IsFiniteMeasure C.σ_fin.fst := Measure.isFiniteMeasure_map C.σ_fin Prod.fst
  have : IsFiniteMeasure (D.ν n) := Measure.isFiniteMeasure_map _ Prod.fst
  exact Measure.rnDeriv_le_one_of_le (D.ν_le_fst n)

lemma ν_compl_S_zero (n : ℕ) : D.ν n (D.S n)ᶜ = 0 := by
  unfold ν
  rw [Measure.map_apply measurable_fst (D.measurableSet_S n).compl,
    Measure.restrict_apply (measurable_fst (D.measurableSet_S n).compl)]
  have hempty : Prod.fst ⁻¹' (D.S n)ᶜ ∩ D.G n = ∅ := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun hnot hxG => hnot hxG.1
  rw [hempty, measure_empty]

lemma lintegral_restrict_G (n : ℕ)
    {f : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in D.G n, f x ∂C.σ_fin =
      ∫⁻ q, (if q ∈ D.S n then D.w n q * f (q, D.Θ n q) else 0) ∂C.σ_fin.fst := by
  have hf_comp : Measurable (fun q => f (q, D.Θ n q)) := hf.comp (measurable_id.prodMk (D.Θ_meas n))
  have h1 : ∫⁻ x in D.G n, f x ∂C.σ_fin = ∫⁻ x in D.G n, f (x.1, D.Θ n x.1) ∂C.σ_fin :=
    setLIntegral_congr_fun (D.measurableSet_G n) fun x hx => by
      have heq : (x.1, D.Θ n x.1) = x := Prod.ext rfl hx.2.symm
      rw [heq]
  have h2 : ∫⁻ x in D.G n, f (x.1, D.Θ n x.1) ∂C.σ_fin = ∫⁻ q, f (q, D.Θ n q) ∂(D.ν n) :=
    (lintegral_map hf_comp measurable_fst).symm
  have h3 : ∫⁻ q, f (q, D.Θ n q) ∂(D.ν n) = ∫⁻ q in D.S n, f (q, D.Θ n q) ∂(D.ν n) := by
    have hsplit := lintegral_add_compl (fun q => f (q, D.Θ n q)) (D.measurableSet_S n) (μ := D.ν n)
    have h0 : ∫⁻ q in (D.S n)ᶜ, f (q, D.Θ n q) ∂(D.ν n) = 0 :=
      setLIntegral_measure_zero (D.S n)ᶜ _ (D.ν_compl_S_zero n)
    rw [h0, add_zero] at hsplit; exact hsplit.symm
  rw [h1, h2, h3, ← D.withDensity_w n,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (D.measurable_w n) hf_comp (D.measurableSet_S n),
    ← lintegral_indicator (D.measurableSet_S n)]
  congr 1

/-- **Exact atomic disintegration** of `C.σ_fin` over `C.σ_fin.fst` along the countable disjoint graphs. -/
lemma lintegral_eq_sum_graphs
    {f : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂C.σ_fin =
      ∫⁻ q, (∑' n : ℕ, if q ∈ D.S n then D.w n q * f (q, D.Θ n q) else 0) ∂C.σ_fin.fst := by
  have h1 : ∫⁻ x, f x ∂C.σ_fin = ∫⁻ x in ⋃ n : ℕ, D.G n, f x ∂C.σ_fin := by
    have hm : MeasurableSet (⋃ n : ℕ, D.G n) := MeasurableSet.iUnion D.measurableSet_G
    have hsp := lintegral_add_compl f hm (μ := C.σ_fin)
    rw [setLIntegral_measure_zero _ _ D.iUnion_G_compl_null, add_zero] at hsp
    exact hsp.symm
  rw [h1, lintegral_iUnion D.measurableSet_G D.G_pairwiseDisjoint]
  simp_rw [D.lintegral_restrict_G _ hf]
  have hm_n : ∀ n : ℕ, AEMeasurable (fun q => if q ∈ D.S n then D.w n q * f (q, D.Θ n q) else 0) C.σ_fin.fst :=
    fun n => (Measurable.ite (D.measurableSet_S n)
      ((D.measurable_w n).mul (hf.comp (measurable_id.prodMk (D.Θ_meas n)))) measurable_const).aemeasurable
  exact (lintegral_tsum hm_n).symm

lemma sum_w_eq_one_ae :
    ∀ᵐ q ∂C.σ_fin.fst, (∑' n : ℕ, if q ∈ D.S n then D.w n q else 0) = 1 := by
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  have : IsFiniteMeasure C.σ_fin.fst := Measure.isFiniteMeasure_map C.σ_fin Prod.fst
  let g := fun q => ∑' n : ℕ, if q ∈ D.S n then D.w n q else 0
  have hg_m : Measurable g :=
    Measurable.tsum fun n => Measurable.ite (D.measurableSet_S n) (D.measurable_w n) measurable_const
  have hwd : C.σ_fin.fst.withDensity g = C.σ_fin.fst := by
    ext E hE
    rw [withDensity_apply g hE]
    let indE : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞ :=
      (Prod.fst ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞))
    have h1 := D.lintegral_eq_sum_graphs (f := indE) (measurable_const.indicator (measurable_fst hE))
    rw [show ∫⁻ x, indE x ∂C.σ_fin = C.σ_fin (Prod.fst ⁻¹' E) from lintegral_indicator_one (measurable_fst hE)] at h1
    have h2 : C.σ_fin (Prod.fst ⁻¹' E) = C.σ_fin.fst E := (Measure.map_apply measurable_fst hE).symm
    rw [h2] at h1
    have h3 : (∫⁻ q, (∑' n : ℕ, if q ∈ D.S n then D.w n q * indE (q, D.Θ n q) else 0) ∂C.σ_fin.fst) =
        ∫⁻ q in E, g q ∂C.σ_fin.fst := by
      rw [← lintegral_indicator hE]
      congr 1; funext q
      by_cases hq : q ∈ E
      · simp only [indicator_of_mem hq, g]
        congr 1; funext n
        by_cases hs : q ∈ D.S n
        · simp only [hs, ↓reduceIte, indE, indicator_of_mem (show (q, D.Θ n q) ∈ Prod.fst ⁻¹' E from hq), mul_one]
        · simp only [hs, ↓reduceIte]
      · simp only [indicator_of_notMem hq]
        refine ENNReal.tsum_eq_zero.mpr fun n => ?_
        by_cases hs : q ∈ D.S n
        · simp only [hs, ↓reduceIte, indE, indicator_of_notMem (show (q, D.Θ n q) ∉ Prod.fst ⁻¹' E from hq), mul_zero]
        · simp only [hs, ↓reduceIte]
    exact h3.symm.trans h1.symm
  have h1 := Measure.rnDeriv_withDensity C.σ_fin.fst hg_m
  rw [hwd] at h1
  filter_upwards [h1, Measure.rnDeriv_self C.σ_fin.fst] with q hq1 hq2
  exact hq1.symm.trans hq2

lemma α_pos_and_le_one_ae : ∀ᵐ x ∂C.σ_fin, 0 < D.α x ∧ D.α x ≤ 1 := by
  have hzero_n : ∀ n : ℕ, C.σ_fin { x ∈ D.G n | D.w n x.1 = 0 } = 0 := fun n => by
    let E := { x ∈ D.G n | D.w n x.1 = 0 }
    have hE_m : MeasurableSet E :=
      (D.measurableSet_G n).inter (((D.measurable_w n).comp measurable_fst) (measurableSet_singleton 0))
    let indE : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞ :=
      E.indicator (fun _ => (1 : ℝ≥0∞))
    have h1 := D.lintegral_restrict_G n (f := indE) (measurable_const.indicator hE_m)
    have h_lhs : ∫⁻ x in D.G n, indE x ∂C.σ_fin = C.σ_fin E := by
      change ∫⁻ x in D.G n, E.indicator 1 x ∂C.σ_fin = C.σ_fin E
      rw [lintegral_indicator_one hE_m, Measure.restrict_apply hE_m, inter_eq_left.mpr (fun x (hx : x ∈ E) => hx.1)]
    rw [h_lhs] at h1; rw [h1]
    have hm_int : Measurable (fun q => if q ∈ D.S n then D.w n q * indE (q, D.Θ n q) else 0) :=
      Measurable.ite (D.measurableSet_S n)
        ((D.measurable_w n).mul ((measurable_const.indicator hE_m).comp (measurable_id.prodMk (D.Θ_meas n))))
        measurable_const
    refine (lintegral_eq_zero_iff hm_int).mpr (Eventually.of_forall fun q => ?_)
    change (if q ∈ D.S n then D.w n q * indE (q, D.Θ n q) else 0) = 0
    split_ifs with hq
    · by_cases hE : (q, D.Θ n q) ∈ E
      · have hw0 : D.w n q = 0 := hE.2
        simp [hw0]
      · simp [indE, indicator_of_notMem hE]
    · rfl
  have hle_n : ∀ n : ℕ, C.σ_fin { x ∈ D.G n | ¬ D.w n x.1 ≤ 1 } = 0 := fun n => by
    have hnull : C.σ_fin.fst { q | ¬ D.w n q ≤ 1 } = 0 := ae_iff.mp (D.w_le_one_ae n)
    have hsub : { x ∈ D.G n | ¬ D.w n x.1 ≤ 1 } ⊆ Prod.fst ⁻¹' { q | ¬ D.w n q ≤ 1 } := fun x hx => hx.2
    have hm : MeasurableSet { q | ¬ D.w n q ≤ 1 } := (measurableSet_le (D.measurable_w n) measurable_const).compl
    exact measure_mono_null hsub (by rw [← Measure.map_apply measurable_fst hm]; exact hnull)
  have hbad : { x | ¬ (0 < D.α x ∧ D.α x ≤ 1) } ⊆
      (⋃ n : ℕ, D.G n)ᶜ ∪ (⋃ n : ℕ, { x ∈ D.G n | D.w n x.1 = 0 }) ∪ (⋃ n : ℕ, { x ∈ D.G n | ¬ D.w n x.1 ≤ 1 }) := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    by_cases hU : x ∈ ⋃ n : ℕ, D.G n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hU
      rw [D.α_eq_w_on_G hn] at hx
      by_cases h0 : D.w n x.1 = 0
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨n, hn, h0⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨n, hn, fun hle => hx ⟨pos_iff_ne_zero.mpr h0, hle⟩⟩)
    · exact Or.inl (Or.inl hU)
  rw [ae_iff]
  refine measure_mono_null hbad ?_
  refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
  rw [measure_iUnion_null hle_n, add_zero]
  refine (measure_union_le _ _).trans ?_
  rw [D.iUnion_G_compl_null, measure_iUnion_null hzero_n, add_zero]

lemma σ_fin_fst_ac_orientedArea : C.σ_fin.fst ≪ orientedArea L₁.schedule := by
  intro E hE0
  obtain ⟨N, hEN, hNm, hN0⟩ := exists_measurable_superset_of_null hE0
  refine measure_mono_null hEN ?_
  change C.σ_fin.map Prod.fst N = 0
  rw [Measure.map_apply measurable_fst hNm]
  apply C.σ_fin_ac
  rw [← Measure.map_apply measurable_fst hNm]
  change C.σ.fst N = 0
  rw [C.σ_fst, withDensity_apply C.φ hNm]
  exact setLIntegral_measure_zero N C.φ hN0

end GraphDecomp

/-- **Stage 2c2a main theorem (with normalized velocities)**: every `CompensatedMatchLaw` admits
a `GraphDecomp C` whose pieces have `(D.P n).E₁ x = normExpandVel ... x.1` and
`(D.P n).Y₁ x = normStableVel ... x.1`. -/
theorem exists_graphDecomp_normVel {γ : ℝ} (hγ : 1 < γ)
    {L₁ L₂ : RigidityLabel γ} (hA₂_not : L₂.scale ∉ D_exc_R08 γ hγ)
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) :
    ∃ D : GraphDecomp C, ∀ n : ℕ, ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1 := by
  obtain ⟨P0, C0, hnull0, hlip0, hvel0⟩ := exhaust_sigmaFin_by_goodCompactPieces hγ hA₂_not C
  have hsub : ∀ n : ℕ, ∃ (M : ℕ) (Q : Fin M → GoodCompactPiece C),
      (P0 n).K = ⋃ j : Fin M, (Q j).K ∧
      (∀ j : Fin M, (Q j).E₁ = (P0 n).E₁ ∧ (Q j).Y₁ = (P0 n).Y₁) ∧
      ∀ j : Fin M, ∀ x ∈ (Q j).K, ∀ x' ∈ (Q j).K,
        projJetDist (Q j) x x' ≤ C0 n * norm2 ((Q j).z₁ x' - (Q j).z₁ x) ∧
        norm2 ((Q j).z₁ x' - (Q j).z₁ x) ≤ 1 ∧
        norm2 ((Q j).z₂ x' - (Q j).z₂ x) ≤ 1 := fun n =>
    subdivide_goodCompactPiece_small_diam (P0 n) (hlip0 n).2
  choose M_of Q_of hQ_cov hQ_vel hQ_lip using hsub
  let Idx := Option (Σ n : ℕ, Fin (M_of n))
  have : Countable Idx := inferInstance
  obtain ⟨e, he_surj⟩ := exists_surjective_nat Idx
  let P_empty : GoodCompactPiece C := (P0 0).restrict ∅ isCompact_empty (empty_subset _)
  let P : ℕ → GoodCompactPiece C := fun k =>
    match e k with
    | none => P_empty
    | some ⟨n, j⟩ => Q_of n j
  let C_lip : ℕ → ℝ := fun k =>
    match e k with
    | none => 0
    | some ⟨n, _⟩ => C0 n
  have hClip_nn : ∀ k, 0 ≤ C_lip k := fun k => by
    dsimp only [C_lip]; cases e k with
    | none => exact le_rfl
    | some s => exact (hlip0 s.1).1
  have hP_lip : ∀ k, ∀ x ∈ (P k).K, ∀ x' ∈ (P k).K,
      projJetDist (P k) x x' ≤ C_lip k * norm2 ((P k).z₁ x' - (P k).z₁ x) ∧
      norm2 ((P k).z₁ x' - (P k).z₁ x) ≤ 1 ∧
      norm2 ((P k).z₂ x' - (P k).z₂ x) ≤ 1 := fun k => by
    dsimp only [P, C_lip]
    cases e k with
    | none => intro x hx; exact False.elim hx
    | some s => exact hQ_lip s.1 s.2
  have hgraph : ∀ k, ∃ Θ : ((Fin L₁.schedule.period × RadianTorus) × Bool) → CrossingCode,
      Measurable Θ ∧ ContinuousOn Θ (Prod.fst '' (P k).K) ∧ ∀ x ∈ (P k).K, Θ x.1 = x.2 := fun k =>
    exists_graph_map_of_compact_inj (P k) fun x hx x' hx' hfst =>
      eq_of_fst_eq_on_small_globalLip (P k) (fun a ha b hb => ⟨(hP_lip k a ha b hb).1, (hP_lip k a ha b hb).2.1⟩)
        hx hx' hfst
  choose Θ hΘ_m hΘ_c hΘ_eq using hgraph
  have hK_null : C.σ_fin (⋃ k : ℕ, (P k).K)ᶜ = 0 := by
    have hsub_compl : (⋃ k : ℕ, (P k).K)ᶜ ⊆ (⋃ n : ℕ, (P0 n).K)ᶜ := fun x hx_not hx0 => hx_not <| by
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx0
      rw [hQ_cov n] at hn
      obtain ⟨j, hj⟩ := mem_iUnion.mp hn
      obtain ⟨k, hk⟩ := he_surj (some ⟨n, j⟩)
      refine mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [P]; rw [hk]; exact hj
    exact measure_mono_null hsub_compl hnull0
  refine ⟨⟨P, C_lip, hClip_nn, hP_lip, Θ, hΘ_m, hΘ_c, hΘ_eq, hK_null⟩, fun k x hx => ?_⟩
  dsimp only [P] at hx ⊢
  cases h : e k with
  | none => rw [h] at hx; exact False.elim hx
  | some s =>
    rcases s with ⟨n, j⟩
    rw [h] at hx
    have hx0 : x ∈ (P0 n).K := by rw [hQ_cov n]; exact mem_iUnion.mpr ⟨j, hx⟩
    rw [(hQ_vel n j).1, (hQ_vel n j).2]
    exact hvel0 n x hx0

/-- **Stage 2c2a main theorem**: every `CompensatedMatchLaw` admits a `GraphDecomp C`. -/
theorem exists_graphDecomp {γ : ℝ} (hγ : 1 < γ)
    {L₁ L₂ : RigidityLabel γ} (hA₂_not : L₂.scale ∉ D_exc_R08 γ hγ)
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) :
    Nonempty (GraphDecomp C) :=
  let ⟨D, _⟩ := exists_graphDecomp_normVel hγ hA₂_not C
  ⟨D⟩

end SmallParameterStandardMap.Rigidity.R11
