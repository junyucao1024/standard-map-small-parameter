module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a2b_QDiskLift
public import SmallParameterStandardMap.TwoPeak.R18.Step8c3b1b_FineAxisEntropy

@[expose] public section

/-!
# `R18` Step 9a3a1: `R15` Tags, Uniform Tag Cardinality Bound & Rounded Valley Frame `U` (`R15` L48–54, L78–82)

1. `signedPeakSector` and `signedAxisCoord_displacement`: refines `peakCoordAxis` to a signed
   coordinate sector `Fin 4` with `det2 e (unitSectorAxis s) ≥ 1 / √2` everywhere (including the
   diagonal `|e.1| = |e.2|`), matching `heightFrameVec` and `signedAxisCoord` identically.
2. `R15Tag`, `r15TagOf`, `measurable_r15TagOf`: the discrete countable `R15` tag carrying valley/peak
   sheets, temporal side `pOnLeft`, peak sectors `(s_P, s_Q)`, sign of `σ`, `1 / D_band`-bins for
   `(b, B - j l, log |σ|, d_P, d_Q)`, `e^{-L_D}`-bins for `(e_0, W^P, W^Q)`, exact `tQ`, and
   `tP mod D_band^3`.
3. `r15Tag_W_and_Q_bounds` and `r15Tag_finset_cover`: proves `1 ≤ ‖W^J‖ ≤ 2 C_T (2 + D_band)^{C_T}`,
   `|Q| ≤ (6 D_band)^{4/3}`, and covers all tags at dyadic band `D_band` by an explicit finite set
   `r15TagFinset` with `log card ≤ C_tag * (log (2 + D_band) + L_D)` (`log N_D / D_band → 0`).
4. `r15TagU`, `r15TagUInv`, `r15FrameDepthThresh`, and `r15Tag_frame_U_spec`: proves invertibility,
   `‖U‖, ‖U⁻¹‖` bounds (matching `r15_Q_disk_and_column_lift`), and `‖U⁻¹ W^J - e_J‖ ≤ exp (-L_D / 2)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Signed Peak Sector Matching Both `peakCoordAxis` & `signedAxisCoord` -/

/-- Signed coordinate sector `Fin 4` refining `peakCoordAxis e`: agrees with `± peakCoordAxis e`
on ALL vectors `e` (including `|e.1| = |e.2|`) and has `det2 e (unitSectorAxis (signedPeakSector e)) ≥ 1 / √2`
for every unit vector `e`. -/
def signedPeakSector (e : ℝ × ℝ) : Fin 4 :=
  if |e.1| ≤ |e.2| then
    if 0 ≤ e.2 then 2 else 3
  else
    if 0 ≤ e.1 then 0 else 1

lemma measurable_signedPeakSector : Measurable signedPeakSector := by
  have h1 : MeasurableSet { e : ℝ × ℝ | |e.1| ≤ |e.2| } :=
    measurableSet_le (measurable_abs.comp measurable_fst) (measurable_abs.comp measurable_snd)
  have h2 : MeasurableSet { e : ℝ × ℝ | (0 : ℝ) ≤ e.2 } :=
    measurableSet_le measurable_const measurable_snd
  have h3 : MeasurableSet { e : ℝ × ℝ | (0 : ℝ) ≤ e.1 } :=
    measurableSet_le measurable_const measurable_fst
  unfold signedPeakSector
  exact Measurable.ite h1
    (Measurable.ite h2 measurable_const measurable_const)
    (Measurable.ite h3 measurable_const measurable_const)

lemma norm2_unitSectorAxis (s : Fin 4) : norm2 (unitSectorAxis s) = 1 := by
  fin_cases s <;> simp [unitSectorAxis, norm2, normSq2]

/-- Core identities for `signedPeakSector`: positive transverse determinant `≥ 1 / √2`, exact
equivalence `(c / d_signed) • v_signed = (c / d_peak) • peakCoordAxis`, and exact height-frame
vector equality. -/
lemma signedPeakSector_spec {e : ℝ × ℝ} (he : normSq2 e = 1) :
    let s := signedPeakSector e
    let v := unitSectorAxis s
    norm2 v = 1 ∧
    1 / Real.sqrt 2 ≤ det2 e v ∧
    ∀ c : ℝ, (c / det2 e v) • v = (c / det2 e (peakCoordAxis e)) • peakCoordAxis e := by
  intro s v
  refine ⟨norm2_unitSectorAxis s, ?_, ?_⟩
  · have hsq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
    dsimp only [v, s, signedPeakSector]
    split_ifs with h1 h2 h3
    · simp only [unitSectorAxis, det2, mul_zero, mul_one, zero_sub, mul_neg, neg_neg]
      have hge : (1 / 2 : ℝ) ≤ e.2 ^ 2 := by
        have : e.1 ^ 2 ≤ e.2 ^ 2 := by nlinarith [sq_abs e.1, sq_abs e.2, abs_nonneg e.1, abs_nonneg e.2]
        linarith
      have hrt := Real.sqrt_le_sqrt hge
      rw [Real.sqrt_sq h2, Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt; exact hrt
    · push Not at h2
      simp only [unitSectorAxis, det2, mul_zero, mul_one, zero_sub]
      have hge : (1 / 2 : ℝ) ≤ (-e.2) ^ 2 := by
        have : e.1 ^ 2 ≤ e.2 ^ 2 := by nlinarith [sq_abs e.1, sq_abs e.2, abs_nonneg e.1, abs_nonneg e.2]
        nlinarith
      have hrt := Real.sqrt_le_sqrt hge
      rw [Real.sqrt_sq (by linarith : 0 ≤ -e.2), Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt; exact hrt
    · push Not at h1
      simp only [unitSectorAxis, det2, mul_one, mul_zero, sub_zero]
      have hge : (1 / 2 : ℝ) ≤ e.1 ^ 2 := by
        have : e.2 ^ 2 ≤ e.1 ^ 2 := by nlinarith [sq_abs e.1, sq_abs e.2, abs_nonneg e.1, abs_nonneg e.2]
        linarith
      have hrt := Real.sqrt_le_sqrt hge
      rw [Real.sqrt_sq h3, Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt; exact hrt
    · push Not at h1 h3
      simp only [unitSectorAxis, det2, mul_neg, mul_one, mul_zero, sub_zero]
      have hge : (1 / 2 : ℝ) ≤ (-e.1) ^ 2 := by
        have : e.2 ^ 2 ≤ e.1 ^ 2 := by nlinarith [sq_abs e.1, sq_abs e.2, abs_nonneg e.1, abs_nonneg e.2]
        nlinarith
      have hrt := Real.sqrt_le_sqrt hge
      rw [Real.sqrt_sq (by linarith : 0 ≤ -e.1), Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt; exact hrt
  · intro c
    dsimp only [v, s, signedPeakSector, peakCoordAxis]
    split_ifs with h1 h2 h3
    · simp only [unitSectorAxis, det2]
      ext <;> simp [div_neg]
    · simp only [unitSectorAxis, det2]
    · simp only [unitSectorAxis, det2]
    · simp only [unitSectorAxis, det2]
      ext <;> simp [div_neg]

/-- Exact displacement identity along a fixed transverse coordinate `sheetTransCoord`:
when `sheetTransCoord F k s z' = sheetTransCoord F k s z`, the physical displacement in
`(phaseLift, energy)` coordinates equals `(y' - y) • unitSectorAxis s` where
`y = (signedAxisCoord F k s z).1`. -/
lemma signedAxisCoord_displacement {d_plus d_minus h_mult b : ℝ → ℝ} {C k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (s : Fin 4) {z z' : Torus}
    (hw : sheetTransCoord F k s z' = sheetTransCoord F k s z) :
    (F.phaseLift k z' - F.phaseLift k z, (F.sec k).energy z' - (F.sec k).energy z) =
      ((signedAxisCoord F k s z').1 - (signedAxisCoord F k s z).1) • unitSectorAxis s := by
  fin_cases s <;>
    simp [signedAxisCoord, unitSectorSign, sheetActiveCoord, sheetTransCoord, unitSectorAxis] at hw ⊢ <;>
    first | linarith [hw] | (constructor <;> linarith [hw])

lemma heightFrameVec_eq_signedPeakSector {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {x : LiftState Torus} {J i : ℤ}
    (he : normSq2 (x.2.1 J) = 1) :
    let s := signedPeakSector (x.2.1 J)
    let v := unitSectorAxis s
    heightFrameVec SL x J i =
      matApp (transferMat (F.sec k).returnDeriv x.1 J i)
        ((Real.exp (-SL.H x J) / det2 (x.2.1 J) v) • v) := by
  dsimp only; unfold heightFrameVec
  exact congrArg (matApp _) ((signedPeakSector_spec he).2.2 (Real.exp (-SL.H x J))).symm

/-! ## 2. `R15` Discrete Tag Space & Measurability (`R15` L48–54) -/

/-- Discrete countable `R15` tag at a given dyadic band `D_band` (`R15` L50):
carries valley & peak sheets, temporal side `pOnLeft`, peak coordinate sectors `(s_P, s_Q)`,
sign of `σ`, `1 / D_band`-bins for `(b, B - j l, log |σ|, d_P, d_Q)`, `e^{-L_D}`-bins for
`(e_0, W^P, W^Q)`, exact `tQ`, and `tP mod D_band^3`. -/
@[ext]
structure R15Tag where
  sh_z : Bool
  sh_P : Bool
  sh_Q : Bool
  pOnLeft : Bool
  s_P : Fin 4
  s_Q : Fin 4
  σ_pos : Bool
  b_bin : ℤ
  a_bin : ℤ
  σ_bin : ℤ
  dP_bin : ℤ
  dQ_bin : ℤ
  ez_bin : ℤ × ℤ
  WP_bin : ℤ × ℤ
  WQ_bin : ℤ × ℤ
  tQ : ℤ
  tP_mod : ℤ
deriving DecidableEq

/-- Explicit equivalence of `R15Tag` with a product of countable discrete types. -/
def r15TagEquiv :
    R15Tag ≃
      ((Bool × Bool × Bool × Bool) × (Fin 4 × Fin 4 × Bool)) ×
      ((ℤ × ℤ × ℤ × ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ)) where
  toFun θ := (((θ.sh_z, θ.sh_P, θ.sh_Q, θ.pOnLeft), (θ.s_P, θ.s_Q, θ.σ_pos)),
    ((θ.b_bin, θ.a_bin, θ.σ_bin, θ.dP_bin, θ.dQ_bin), (θ.ez_bin, θ.WP_bin, θ.WQ_bin), (θ.tQ, θ.tP_mod)))
  invFun p :=
    { sh_z := p.1.1.1, sh_P := p.1.1.2.1, sh_Q := p.1.1.2.2.1, pOnLeft := p.1.1.2.2.2
      s_P := p.1.2.1, s_Q := p.1.2.2.1, σ_pos := p.1.2.2.2
      b_bin := p.2.1.1, a_bin := p.2.1.2.1, σ_bin := p.2.1.2.2.1
      dP_bin := p.2.1.2.2.2.1, dQ_bin := p.2.1.2.2.2.2
      ez_bin := p.2.2.1.1, WP_bin := p.2.2.1.2.1, WQ_bin := p.2.2.1.2.2
      tQ := p.2.2.2.1, tP_mod := p.2.2.2.2 }
  left_inv θ := by cases θ; rfl
  right_inv p := by rcases p with ⟨⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩, ⟨⟨_, _, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩⟩⟩; rfl

instance : Countable R15Tag := Function.Injective.countable r15TagEquiv.injective
instance : MeasurableSpace R15Tag := ⊤
instance : DiscreteMeasurableSpace R15Tag := ⟨fun _ => trivial⟩
instance : StandardBorelSpace R15Tag := by
  let _ : TopologicalSpace R15Tag := ⊥
  have _ : DiscreteTopology R15Tag := ⟨rfl⟩
  exact ⟨⟨⊥, ⟨borel_eq_top_of_discrete.symm⟩, inferInstance⟩⟩

/-- Deterministic `L_D = √D_band + β * D_band` bin precision scale matching `GoodValleySelection`. -/
def r15LD (β D_band : ℝ) : ℝ := Real.sqrt D_band + β * D_band

/-- Lower-bin edge of `b` at mesh `1 / D_band` extracted from tag `θ`. -/
def R15Tag.bHat (D_band : ℝ) (θ : R15Tag) : ℝ := (θ.b_bin : ℝ) / D_band

/-- Lower-bin edge of `B - j * (D_band / 8)` at mesh `1 / D_band` extracted from tag `θ`. -/
def R15Tag.aHat (D_band : ℝ) (θ : R15Tag) : ℝ := (θ.a_bin : ℝ) / D_band

/-- Lower-bin edge `B_hat_P = j * (D_band / 8) + aHat` (`R15` L21). -/
def R15Tag.BHatP (D_band : ℝ) (j : ℕ) (θ : R15Tag) : ℝ := (j : ℝ) * (D_band / 8) + θ.aHat D_band

/-- Fine-axis coarse depth `n_{P,0} = ⌈(BHatP + a₀ D_band) / log 2⌉` (`R15` L23). -/
def R15Tag.nP0 (a₀ D_band : ℝ) (j : ℕ) (θ : R15Tag) : ℕ :=
  Nat.ceil ((θ.BHatP D_band j + a₀ * D_band) / Real.log 2)

/-- Fine-axis fine depth `n_{P,1} = ⌈(BHatP + 200 D_band) / log 2⌉` (`R15` L24). -/
def R15Tag.nP1 (D_band : ℝ) (j : ℕ) (θ : R15Tag) : ℕ :=
  Nat.ceil ((θ.BHatP D_band j + 200 * D_band) / Real.log 2)

/-- `R15` tag assignment on `LiftState Torus` (`R15` L50). -/
def r15TagOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (β : ℝ) (x : LiftState Torus) : R15Tag :=
  let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
  let D_band := dyadicBand b₀
  let L_D := r15LD β D_band
  let P := valleyPDate (SL.H x) x.2.2
  let Q := valleyQDate (SL.H x) x.2.2
  let B := SL.H x P
  let l := D_band / 8
  let j := Nat.floor (B / l)
  let sP := signedPeakSector (x.2.1 P)
  let sQ := signedPeakSector (x.2.1 Q)
  let dP := det2 (x.2.1 P) (unitSectorAxis sP)
  let dQ := det2 (x.2.1 Q) (unitSectorAxis sQ)
  let WP := heightFrameVec SL x P 0
  let WQ := heightFrameVec SL x Q 0
  let σ := valleyTransverseDet SL x
  let D_int : ℤ := (Nat.floor D_band : ℤ)
  { sh_z := (F.sec k).sheet (x.1 0)
    sh_P := (F.sec k).sheet (x.1 P)
    sh_Q := (F.sec k).sheet (x.1 Q)
    pOnLeft := decide (valleyPDir (SL.H x) x.2.2 = -1)
    s_P := sP
    s_Q := sQ
    σ_pos := decide (0 ≤ σ)
    b_bin := Int.floor (b₀ * D_band)
    a_bin := Int.floor ((B - (j : ℝ) * l) * D_band)
    σ_bin := Int.floor (Real.log |σ| * D_band)
    dP_bin := Int.floor (dP * D_band)
    dQ_bin := Int.floor (dQ * D_band)
    ez_bin := (Int.floor ((x.2.1 0).1 * Real.exp L_D), Int.floor ((x.2.1 0).2 * Real.exp L_D))
    WP_bin := (Int.floor (WP.1 * Real.exp L_D), Int.floor (WP.2 * Real.exp L_D))
    WQ_bin := (Int.floor (WQ.1 * Real.exp L_D), Int.floor (WQ.2 * Real.exp L_D))
    tQ := Q
    tP_mod := P % (D_int ^ 3) }

private lemma measurable_dyn_eval {α : Type*} [MeasurableSpace α]
    {g : ℤ → LiftState Torus → α} (hg : ∀ t, Measurable (g t))
    {f : LiftState Torus → ℤ} (hf : Measurable f) :
    Measurable fun x => g (f x) x := by
  intro S hS
  have heq : (fun x => g (f x) x) ⁻¹' S = ⋃ t : ℤ, (f ⁻¹' {t}) ∩ (g t ⁻¹' S) := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨f x, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩
  rw [heq]; exact MeasurableSet.iUnion fun t => (hf (measurableSet_singleton t)).inter (hg t hS)

lemma measurable_r15TagOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (β : ℝ) :
    Measurable (r15TagOf SL β) := by
  have hm_b₀ : Measurable fun x : LiftState Torus => (valleySmallerRise (SL.H x) x.2.2).toReal :=
    ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL)
  have hm_Db : Measurable fun x : LiftState Torus => dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal :=
    measurable_dyadicBand.comp hm_b₀
  have hm_LD : Measurable fun x : LiftState Torus => r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) :=
    (Real.continuous_sqrt.measurable.comp hm_Db).add (measurable_const.mul hm_Db)
  have hm_P : Measurable fun x : LiftState Torus => valleyPDate (SL.H x) x.2.2 := measurable_valleyPDate SL
  have hm_Q : Measurable fun x : LiftState Torus => valleyQDate (SL.H x) x.2.2 := measurable_valleyQDate SL
  have hm_B : Measurable fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2) :=
    measurable_dyn_eval SL.measurable_H hm_P
  have hm_e : ∀ t : ℤ, Measurable fun x : LiftState Torus => x.2.1 t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have hm_eP : Measurable fun x : LiftState Torus => x.2.1 (valleyPDate (SL.H x) x.2.2) :=
    measurable_dyn_eval hm_e hm_P
  have hm_eQ : Measurable fun x : LiftState Torus => x.2.1 (valleyQDate (SL.H x) x.2.2) :=
    measurable_dyn_eval hm_e hm_Q
  have hm_sh : ∀ t : ℤ, Measurable fun x : LiftState Torus => (F.sec k).sheet (x.1 t) := fun t =>
    (F.sec k).measurable_sheet.comp ((measurable_pi_apply t).comp measurable_fst)
  have hm_WP : Measurable fun x : LiftState Torus => heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0 :=
    measurable_dyn_eval (fun t => measurable_heightFrameVec SL t 0) hm_P
  have hm_WQ : Measurable fun x : LiftState Torus => heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0 :=
    measurable_dyn_eval (fun t => measurable_heightFrameVec SL t 0) hm_Q
  have hm_σ : Measurable fun x : LiftState Torus => valleyTransverseDet SL x :=
    measurable_valleyTransverseDet SL
  have hm_pDir : Measurable fun x : LiftState Torus => valleyPDir (SL.H x) x.2.2 :=
    (measurable_valleyQDir SL).neg
  have hm_j : Measurable fun x : LiftState Torus =>
      Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal / 8)) :=
    Nat.measurable_floor.comp (hm_B.div (hm_Db.div_const 8))
  have hm_sP : Measurable fun x : LiftState Torus => signedPeakSector (x.2.1 (valleyPDate (SL.H x) x.2.2)) :=
    measurable_signedPeakSector.comp hm_eP
  have hm_sQ : Measurable fun x : LiftState Torus => signedPeakSector (x.2.1 (valleyQDate (SL.H x) x.2.2)) :=
    measurable_signedPeakSector.comp hm_eQ
  have hm_det : ∀ {f : LiftState Torus → ℝ × ℝ} {s : LiftState Torus → Fin 4},
      Measurable f → Measurable s → Measurable fun x => det2 (f x) (unitSectorAxis (s x)) := fun {_ s} hf hs => by
    have hv : Measurable fun x => unitSectorAxis (s x) :=
      (measurable_of_countable unitSectorAxis).comp hs
    unfold det2; exact ((measurable_fst.comp hf).mul (measurable_snd.comp hv)).sub
      ((measurable_snd.comp hf).mul (measurable_fst.comp hv))
  have hm_exp : Measurable fun x : LiftState Torus => Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal)) :=
    Real.measurable_exp.comp hm_LD
  have hm_vecBin : ∀ {f : LiftState Torus → ℝ × ℝ}, Measurable f →
      Measurable fun x =>
        (Int.floor ((f x).1 * Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal))),
         Int.floor ((f x).2 * Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal)))) := fun hf =>
    (Int.measurable_floor.comp ((measurable_fst.comp hf).mul hm_exp)).prodMk
      (Int.measurable_floor.comp ((measurable_snd.comp hf).mul hm_exp))
  have hm_tPmod : Measurable fun x : LiftState Torus =>
      valleyPDate (SL.H x) x.2.2 % ((Nat.floor (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) : ℤ) ^ 3) := by
    have hm_Dint : Measurable fun x : LiftState Torus =>
        (Nat.floor (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) : ℤ) ^ 3 :=
      (measurable_of_countable (fun n : ℕ => (n : ℤ) ^ 3)).comp (Nat.measurable_floor.comp hm_Db)
    exact (measurable_of_countable (fun p : ℤ × ℤ => p.1 % p.2)).comp (hm_P.prodMk hm_Dint)
  -- Assemble measurability through `r15TagEquiv`
  have hm_eq : Measurable (r15TagEquiv ∘ r15TagOf SL β) := by
    have hfun_eq : (r15TagEquiv ∘ r15TagOf SL β) = fun x : LiftState Torus =>
        ((((F.sec k).sheet (x.1 0),
           (F.sec k).sheet (x.1 (valleyPDate (SL.H x) x.2.2)),
           (F.sec k).sheet (x.1 (valleyQDate (SL.H x) x.2.2)),
           decide (valleyPDir (SL.H x) x.2.2 = -1)),
          (signedPeakSector (x.2.1 (valleyPDate (SL.H x) x.2.2)),
           signedPeakSector (x.2.1 (valleyQDate (SL.H x) x.2.2)),
           if (0 : ℝ) ≤ valleyTransverseDet SL x then true else false)),
         ((Int.floor ((valleySmallerRise (SL.H x) x.2.2).toReal * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal),
           Int.floor ((SL.H x (valleyPDate (SL.H x) x.2.2) -
             (Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal / 8)) : ℝ) *
               (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal / 8)) * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal),
           Int.floor (Real.log |valleyTransverseDet SL x| * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal),
           Int.floor (det2 (x.2.1 (valleyPDate (SL.H x) x.2.2)) (unitSectorAxis (signedPeakSector (x.2.1 (valleyPDate (SL.H x) x.2.2)))) *
             dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal),
           Int.floor (det2 (x.2.1 (valleyQDate (SL.H x) x.2.2)) (unitSectorAxis (signedPeakSector (x.2.1 (valleyQDate (SL.H x) x.2.2)))) *
             dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal)),
          (((Int.floor ((x.2.1 0).1 * Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal))),
             Int.floor ((x.2.1 0).2 * Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal)))),
            ((Int.floor ((heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0).1 * Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal))),
              Int.floor ((heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0).2 * Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal)))),
             (Int.floor ((heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0).1 * Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal))),
              Int.floor ((heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0).2 * Real.exp (r15LD β (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal)))))),
           (valleyQDate (SL.H x) x.2.2,
            valleyPDate (SL.H x) x.2.2 % ((Nat.floor (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) : ℤ) ^ 3))))) := by
      funext x
      have hdec : (if (0 : ℝ) ≤ valleyTransverseDet SL x then true else false) =
          decide (0 ≤ valleyTransverseDet SL x) := by by_cases h : (0 : ℝ) ≤ valleyTransverseDet SL x <;> simp [h]
      simp only [Function.comp_def, r15TagEquiv, r15TagOf, Equiv.coe_fn_mk, hdec]
    rw [hfun_eq]
    exact (((((hm_sh 0).prodMk ((measurable_dyn_eval hm_sh hm_P).prodMk
        ((measurable_dyn_eval hm_sh hm_Q).prodMk
          ((measurable_of_countable (fun z : ℤ => decide (z = -1))).comp hm_pDir)))).prodMk
      (hm_sP.prodMk (hm_sQ.prodMk
        (Measurable.ite (measurableSet_le measurable_const hm_σ) measurable_const measurable_const)))).prodMk
      (((Int.measurable_floor.comp (hm_b₀.mul hm_Db)).prodMk
        ((Int.measurable_floor.comp ((hm_B.sub (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm_j).mul (hm_Db.div_const 8))).mul hm_Db)).prodMk
          ((Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_abs.comp hm_σ)).mul hm_Db)).prodMk
            ((Int.measurable_floor.comp ((hm_det hm_eP hm_sP).mul hm_Db)).prodMk
              (Int.measurable_floor.comp ((hm_det hm_eQ hm_sQ).mul hm_Db)))))).prodMk
        (((hm_vecBin (hm_e 0)).prodMk ((hm_vecBin hm_WP).prodMk (hm_vecBin hm_WQ))).prodMk
          (hm_Q.prodMk hm_tPmod)))))
  have hcomp : r15TagOf SL β = r15TagEquiv.symm ∘ (r15TagEquiv ∘ r15TagOf SL β) :=
    funext fun x => (r15TagEquiv.symm_apply_apply _).symm
  rw [hcomp]; exact (measurable_of_countable r15TagEquiv.symm).comp hm_eq

/-- Exact lower-peak rise identity `SL.H x Q = (valleySmallerRise).toReal` and `0 ≤ SL.H x P`
for any finite positive-rise valley with injective rank. -/
lemma valley_H_Q_eq_and_nonneg_H_P {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {x : LiftState Torus}
    (hinj : Function.Injective x.2.2)
    (hpos : (0 : ℝ≥0∞) < valleySmallerRise (SL.H x) x.2.2)
    (hfin : valleySmallerRise (SL.H x) x.2.2 < ⊤) :
    SL.H x (valleyQDate (SL.H x) x.2.2) = (valleySmallerRise (SL.H x) x.2.2).toReal ∧
    0 ≤ SL.H x (valleyPDate (SL.H x) x.2.2) := by
  let dirQ := valleyQDir (SL.H x) x.2.2
  have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  have hsrQ : sideRise (SL.H x) x.2.2 dirQ = valleySmallerRise (SL.H x) x.2.2 := by
    unfold dirQ valleyQDir valleySmallerRise; split_ifs with h1 h2
    · exact (min_eq_left h1.le).symm
    · exact (min_eq_right h2.le).symm
    · have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1); simp [heq]
    · have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1); simp [heq]
  have hd2Q : 2 ≤ firstLowerDist (SL.H x) x.2.2 dirQ := by
    by_contra hlt; push Not at hlt
    rcases (by omega : firstLowerDist (SL.H x) x.2.2 dirQ = 0 ∨ firstLowerDist (SL.H x) x.2.2 dirQ = 1) with h0 | h1
    · have : sideRise (SL.H x) x.2.2 dirQ = ⊤ := by unfold sideRise; simp [h0]
      rw [hsrQ] at this; exact hfin.ne this
    · have : sideRise (SL.H x) x.2.2 dirQ = 0 := by unfold sideRise; simp [h1]
      rw [hsrQ] at this; exact hpos.ne' this
  have hpkQ := sidePeakDate_spec hdirQ hinj (SL.H_zero x) hd2Q
  have hHQ : SL.H x (valleyQDate (SL.H x) x.2.2) = (valleySmallerRise (SL.H x) x.2.2).toReal := by
    have h1 : ENNReal.ofReal (SL.H x (valleyQDate (SL.H x) x.2.2)) = valleySmallerRise (SL.H x) x.2.2 := by
      rw [← hsrQ]; exact hpkQ.2.1
    rw [← h1, ENNReal.toReal_ofReal (show 0 ≤ SL.H x (valleyQDate (SL.H x) x.2.2) from hpkQ.2.2.1)]
  refine ⟨hHQ, ?_⟩
  let dirP := valleyPDir (SL.H x) x.2.2
  have hdirP : dirP = -1 ∨ dirP = 1 := by unfold dirP valleyPDir; rcases hdirQ with h | h <;> simp [dirQ] at h <;> simp [h]
  by_cases hd2P : 2 ≤ firstLowerDist (SL.H x) x.2.2 dirP
  · exact (sidePeakDate_spec hdirP hinj (SL.H_zero x) hd2P).2.2.1
  · have hP0 : valleyPDate (SL.H x) x.2.2 = 0 := by
      change sidePeakDate (SL.H x) x.2.2 dirP = 0
      unfold sidePeakDate; simp [hd2P]
    rw [hP0, SL.H_zero]

/-! ## 3. Uniform `W^P`, `W^Q`, `tQ` Bounds & Finite Tag Cover (`R15` L78–82) -/

/-- Uniform bounds on `‖W^P‖`, `‖W^Q‖`, and `|Q|` for `x ∈ R15ValleySelection` (`R15` L79–81). -/
lemma r15Tag_W_and_Q_bounds {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D) {B_torus GoodDisk : Set Torus}
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)) {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDb_win : max (blockWinThreshold C_B) (d_shape + 10) ≤
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) :
    let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    let D_band := dyadicBand b₀
    let P := valleyPDate (SL.H x) x.2.2
    let Q := valleyQDate (SL.H x) x.2.2
    (1 ≤ norm2 (heightFrameVec SL x P 0) ∧
      norm2 (heightFrameVec SL x P 0) ≤ 2 * C_T * (2 + D_band) ^ C_T) ∧
    (1 ≤ norm2 (heightFrameVec SL x Q 0) ∧
      norm2 (heightFrameVec SL x Q 0) ≤ 2 * C_T * (2 + D_band) ^ C_T) ∧
    ((|Q| : ℤ) : ℝ) ≤ (6 * D_band) ^ (4 / 3 : ℝ) := by
  intro b₀ D_band P Q
  have hsh := r15Valley_ref_shape hD ha hd_nn hd_le hρ hx
  dsimp only at hsh
  have hb_gt : max D 100 < b₀ := by
    have := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hx.1.2.1
    rwa [ENNReal.toReal_ofReal (by linarith [le_max_left D 100])] at this
  have hDb_sp := dyadicBand_spec (by linarith [le_max_left D 100] : 1 ≤ b₀)
  have hDb_pos : 0 < D_band := by linarith [hDb_sp.1]
  have hx₀_le_D : ρ * D_band ≤ D_band := by nlinarith [hρ.2, hDb_pos]
  have hx₀_nn : 0 ≤ ρ * D_band := mul_nonneg (by linarith [hρ.1]) hDb_pos.le
  have hcons_x : IsConsistentSectionOrbit F k_s x.1 (SL.H x) x.2.1 :=
    isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  have he_sq : ∀ t : ℤ, normSq2 (x.2.1 t) = 1 := fun t => by
    have hn1 := (hcons_x.2 t).2.2.2.2.1
    have hsq := congrArg (· ^ 2) hn1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
  have hdet_W := (heightFrameVec_det_and_diff SL hcons_x).1
  have hW_side : ∀ (dir : ℤ), (dir = -1 ∨ dir = 1) →
      let J := sidePeakDate (SL.H x) x.2.2 dir
      1 ≤ norm2 (heightFrameVec SL x J 0) ∧
      norm2 (heightFrameVec SL x J 0) ≤ 2 * C_T * (2 + D_band) ^ C_T := fun dir hdir => by
    intro J
    have hge1 : 1 ≤ norm2 (heightFrameVec SL x J 0) := by
      have hd1 := hdet_W J 0
      rw [SL.H_zero, Real.exp_zero, one_smul] at hd1
      have hle := abs_det2_le_norm2_mul (x.2.1 0) (heightFrameVec SL x J 0)
      rw [hd1, abs_one, (hcons_x.2 0).2.2.2.2.1, one_mul] at hle
      exact hle
    refine ⟨hge1, ?_⟩
    let vJ := unitSectorAxis (signedPeakSector (x.2.1 J))
    have hspJ := signedPeakSector_spec (he_sq J)
    obtain ⟨ctx, hctx_orb, hctx_H, _, _, hctx_p, hctx_u, _, _, _, _, hctx_CT, _, _, _, hl_le_j, _, _⟩ :=
      r15Valley_ref_armCtx hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all hx hdir
        (le_of_eq hspJ.1) hspJ.2.1
    let x₀ := ρ * D_band
    let l_ref := firstDropSide (SL.H x) (-1) x₀
    let p_J := (J + (l_ref : ℤ)).toNat
    have hdir_sh := hsh.2.2.2.2 dir hdir
    have hpJ_cast : (p_J : ℤ) = J + (l_ref : ℤ) := hdir_sh.1
    have htr_sh : transferMat (F.sec k_s).returnDeriv x.1 J 0 =
        transferMat (F.sec k_s).returnDeriv ctx.orb (p_J : ℤ) (l_ref : ℤ) := by
      rw [hctx_orb]
      have hsh_orb : (lowerPairMap SL (x, x₀)).1.1 = fun s : ℤ => x.1 (-(l_ref : ℤ) + s) :=
        funext fun s => by change x.1 (s + -(l_ref : ℤ)) = _; rw [add_comm]
      rw [hsh_orb, transferMat_shift (F.sec k_s).returnDeriv x.1 (-(l_ref : ℤ)) (p_J : ℤ) (l_ref : ℤ)]
      congr 1 <;> omega
    have hΔp : ctx.Δ p_J = SL.H x J + x₀ := by
      change ctx.H (p_J : ℤ) - ctx.u = SL.H x J + x₀
      rw [hctx_H, hctx_u]
      have hsub := lowerPairMap_H_sub SL (x, x₀) (p_J : ℤ)
      rwa [show (p_J : ℤ) - (l_ref : ℤ) = J by omega] at hsub
    have hΔl : ctx.Δ l_ref = x₀ := by
      change ctx.H (l_ref : ℤ) - ctx.u = x₀
      rw [hctx_H, hctx_u]
      have hsub := lowerPairMap_H_sub SL (x, x₀) (l_ref : ℤ)
      rwa [sub_self, SL.H_zero, zero_add] at hsub
    have htr_le := ctx.htri (hctx_p ▸ ctx.hpj) hl_le_j (m := x₀) (fun i hi1 hi2 => by
      rw [hctx_H, hctx_u]; exact hdir_sh.2.2.2.2.1 i ⟨hi1, hi2⟩)
    change eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (p_J : ℤ) (l_ref : ℤ)) ≤
      ctx.C_T * (2 + |x₀|) ^ ctx.C_T * Real.exp (ctx.Δ p_J + ctx.Δ l_ref - 2 * x₀) at htr_le
    rw [hctx_CT, hΔp, hΔl, show SL.H x J + x₀ + x₀ - 2 * x₀ = SL.H x J by ring, abs_of_nonneg hx₀_nn] at htr_le
    have hW_eq := heightFrameVec_eq_signedPeakSector SL (J := J) (i := 0) (he_sq J)
    rw [hW_eq, htr_sh]
    have hw_le : norm2 ((Real.exp (-SL.H x J) / det2 (x.2.1 J) vJ) • vJ) ≤ 2 * Real.exp (-SL.H x J) := by
      have hd_pos : 0 < det2 (x.2.1 J) vJ := lt_of_lt_of_le (by positivity) hspJ.2.1
      rw [norm2_smul_eq, hspJ.1, mul_one, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hd_pos, div_eq_mul_inv]
      have hinv : (det2 (x.2.1 J) vJ)⁻¹ ≤ 2 := by
        have h1 : (det2 (x.2.1 J) vJ)⁻¹ ≤ Real.sqrt 2 := by
          have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hspJ.2.1; simpa [one_div] using this
        have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact h1.trans h2
      have := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-SL.H x J)).le
      linarith only [this]
    calc norm2 (matApp (transferMat (F.sec k_s).returnDeriv ctx.orb (p_J : ℤ) (l_ref : ℤ))
            ((Real.exp (-SL.H x J) / det2 (x.2.1 J) vJ) • vJ))
        ≤ eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (p_J : ℤ) (l_ref : ℤ)) *
            (2 * Real.exp (-SL.H x J)) :=
          (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_left hw_le (ContinuousLinearMap.opNorm_nonneg _))
      _ ≤ (C_T * (2 + x₀) ^ C_T * Real.exp (SL.H x J)) * (2 * Real.exp (-SL.H x J)) :=
          mul_le_mul_of_nonneg_right htr_le (by positivity)
      _ = 2 * C_T * (2 + x₀) ^ C_T * (Real.exp (SL.H x J) * Real.exp (-SL.H x J)) := by ring
      _ = 2 * C_T * (2 + x₀) ^ C_T := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 2 * C_T * (2 + D_band) ^ C_T :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith only [hx₀_nn]) (by linarith only [hx₀_le_D]) (by linarith only [hCT2]))
            (by linarith only [hCT2])
  have hQdir : valleyQDir (SL.H x) x.2.2 = -1 ∨ valleyQDir (SL.H x) x.2.2 = 1 := by
    unfold valleyQDir; split_ifs <;> simp
  have hPdir : valleyPDir (SL.H x) x.2.2 = -1 ∨ valleyPDir (SL.H x) x.2.2 = 1 := by
    unfold valleyPDir; rcases hQdir with h | h <;> simp [h]
  refine ⟨hW_side _ hPdir, hW_side _ hQdir, ?_⟩
  -- Bound `|Q| ≤ (6 * D_band)^(4/3)` via `block_within_end_window` on the `Q`-arm!
  have hQ_pos : (0 : ℝ≥0∞) < valleySmallerRise (SL.H x) x.2.2 :=
    lt_of_le_of_lt (ENNReal.ofReal_pos.mpr (by linarith [le_max_right D 100])).le hx.1.2.1
  have hHQ : SL.H x Q = b₀ := (valley_H_Q_eq_and_nonneg_H_P SL hx.1.1 hQ_pos hx.1.2.2.1).1
  let vQ := unitSectorAxis (signedPeakSector (x.2.1 Q))
  have hspQ := signedPeakSector_spec (he_sq Q)
  obtain ⟨ctx, _, hctx_H, _, _, hctx_p, hctx_u, _, _, _, hctx_CB, _, _, _, _, hl_le_j, _, _⟩ :=
    r15Valley_ref_armCtx hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all hx hQdir
      (le_of_eq hspQ.1) hspQ.2.1
  let x₀ := ρ * D_band
  let l_ref := firstDropSide (SL.H x) (-1) x₀
  let p_Q := (Q + (l_ref : ℤ)).toNat
  have hdir_sh := hsh.2.2.2.2 (valleyQDir (SL.H x) x.2.2) hQdir
  have hpQ_cast : (p_Q : ℤ) = Q + (l_ref : ℤ) := hdir_sh.1
  have hctx_p' : ctx.p = p_Q := hctx_p
  have hpQ_le_j : p_Q ≤ ctx.j := hctx_p' ▸ ctx.hpj
  have hΔpQ : ctx.Δ p_Q = b₀ + x₀ := by
    change ctx.H (p_Q : ℤ) - ctx.u = b₀ + x₀; rw [hctx_H, hctx_u]
    have hsub := lowerPairMap_H_sub SL (x, x₀) (p_Q : ℤ)
    rwa [show (p_Q : ℤ) - (l_ref : ℤ) = Q by omega, hHQ] at hsub
  have hΔ_le_6D : ∀ i : ℕ, inSeg p_Q l_ref i → ctx.Δ i ≤ 6 * D_band := fun i hi => by
    have hi_piece : if valleyQDir (SL.H x) x.2.2 = -1 then 1 ≤ i ∧ i ≤ l_ref else
        l_ref ≤ i ∧ i < l_ref + firstDropSide (SL.H x) 1 x₀ := by
      have hpQ_side := hdir_sh.2.2.2.1; have hpQ_1 := hdir_sh.2.1; have hpQ_2 := hdir_sh.2.2.1
      change (if valleyQDir (SL.H x) x.2.2 = -1 then p_Q < l_ref else l_ref < p_Q) at hpQ_side
      change 1 ≤ p_Q at hpQ_1
      change p_Q < l_ref + firstDropSide (SL.H x) 1 x₀ at hpQ_2
      dsimp only [inSeg] at hi
      rcases hQdir with h | h <;> simp only [h, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] at hpQ_side ⊢ <;> omega
    have hsh_i : ctx.Δ i ≤ (1 + 1 / a_ref) * ctx.Δ p_Q + d_shape := by
      change ctx.H (i : ℤ) - ctx.u ≤ (1 + 1 / a_ref) * (ctx.H (p_Q : ℤ) - ctx.u) + d_shape
      rw [hctx_H, hctx_u]; exact hdir_sh.2.2.2.2.2 i hi_piece p_Q ⟨min_le_left _ _, le_max_left _ _⟩
    rw [hΔpQ] at hsh_i
    have hlam2 : 1 + 1 / a_ref < 2 := by have : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha; linarith
    have hds_le : d_shape ≤ D_band := by linarith only [le_max_right (blockWinThreshold C_B) (d_shape + 10), hDb_win]
    have hbx_nn : 0 ≤ b₀ + x₀ := by linarith only [hDb_sp.2.1, hx₀_nn, hDb_pos]
    have hb_2D : b₀ < 2 * D_band := hDb_sp.2.2.1
    have hx₀_le' : x₀ ≤ D_band / 384 := (mul_le_mul_of_nonneg_right hρ.2 hDb_pos.le).trans_eq (by ring)
    nlinarith only [hsh_i, hlam2, hbx_nn, hb_2D, hx₀_le', hds_le]
  let a_Q := min p_Q l_ref
  let b_Q := max p_Q l_ref
  have hwin := block_within_end_window ctx.hCB (a := a_Q) (b := b_Q) (m := 6 * D_band) min_le_max
    (max_le hpQ_le_j hl_le_j) ctx.hdepth
    (by rw [hctx_CB]; linarith only [le_max_left (blockWinThreshold C_B) (d_shape + 10), hDb_win, hDb_pos])
    (fun i hi1 hi2 => (hΔ_le_6D i ⟨hi1, hi2⟩).trans (by linarith only [hDb_pos]))
  have hQ_abs : ((|Q| : ℤ) : ℝ) = ((b_Q - a_Q : ℕ) : ℝ) := by
    have : |Q| = ((b_Q - a_Q : ℕ) : ℤ) := by
      have h1 : (a_Q : ℤ) = min (p_Q : ℤ) (l_ref : ℤ) := Nat.cast_min _ _
      have h2 : (b_Q : ℤ) = max (p_Q : ℤ) (l_ref : ℤ) := Nat.cast_max _ _
      have hle : a_Q ≤ b_Q := min_le_max
      rw [Nat.cast_sub hle, h1, h2]
      rcases le_total (p_Q : ℤ) (l_ref : ℤ) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by omega)]; omega
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by omega)]; omega
    exact_mod_cast this
  rw [hQ_abs]
  rcases hwin with hL | hR
  · have h1 := hL b_Q min_le_max le_rfl
    have h2 : ((b_Q - a_Q : ℕ) : ℝ) ≤ (b_Q : ℝ) := by exact_mod_cast Nat.sub_le b_Q a_Q
    exact h2.trans h1
  · have h1 := hR a_Q le_rfl min_le_max
    have hbj : b_Q ≤ ctx.j := max_le hpQ_le_j hl_le_j
    have h2 : ((b_Q - a_Q : ℕ) : ℝ) ≤ ((ctx.j - a_Q : ℕ) : ℝ) := by exact_mod_cast (by omega : b_Q - a_Q ≤ ctx.j - a_Q)
    exact h2.trans h1

/-- Explicit finite set of `R15Tag` values covering all tags hit at dyadic band `D_band` and
angle cutoff `β` (`R15` L81). -/
def r15TagFinset (C_T D_band β : ℝ) : Finset R15Tag :=
  let L_D := r15LD β D_band
  let M_W : ℤ := Int.ceil (2 * C_T * (2 + D_band) ^ C_T * Real.exp L_D) + 1
  let M_e : ℤ := Int.ceil (Real.exp L_D) + 1
  let M_b : ℤ := Int.ceil (2 * D_band ^ 2) + 1
  let M_a : ℤ := Int.ceil (D_band ^ 2) + 1
  let M_σ : ℤ := Int.ceil ((L_D / 10) * D_band) + 1
  let M_d : ℤ := Int.ceil D_band + 1
  let M_Q : ℤ := Int.ceil ((6 * D_band) ^ (4 / 3 : ℝ)) + 1
  let M_P : ℤ := (Nat.floor D_band : ℤ) ^ 3
  let I (K : ℤ) : Finset ℤ := Finset.Icc (-K) K
  let S_bool : Finset (Bool × Bool × Bool × Bool) := Finset.univ
  let S_fin : Finset (Fin 4 × Fin 4 × Bool) := Finset.univ
  let S_bins : Finset (ℤ × ℤ × ℤ × ℤ × ℤ) :=
    (I M_b) ×ˢ ((I M_a) ×ˢ ((I M_σ) ×ˢ ((I M_d) ×ˢ (I M_d))))
  let S_vecs : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
    ((I M_e) ×ˢ (I M_e)) ×ˢ (((I M_W) ×ˢ (I M_W)) ×ˢ ((I M_W) ×ˢ (I M_W)))
  let S_dates : Finset (ℤ × ℤ) := (I M_Q) ×ˢ (Finset.Icc (-M_P) M_P)
  ((S_bool ×ˢ S_fin) ×ˢ (S_bins ×ˢ (S_vecs ×ˢ S_dates))).image r15TagEquiv.symm

/-- Membership in `r15TagFinset` and explicit `log card ≤ C_tag * (log (2 + D_band) + L_D)` bound
(`R15` L81), yielding `log N_D / D_band → 0`. -/
theorem r15Tag_finset_cover_and_card {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D) {B_torus GoodDisk : Set Torus}
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    {D_band : ℝ} (hDb_big : max (max (blockWinThreshold C_B) (d_shape + 10)) 100 ≤ D_band) :
    (∀ x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β,
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band →
      r15TagOf SL β x ∈ r15TagFinset C_T D_band β) ∧
    1 ≤ (r15TagFinset C_T D_band β).card ∧
    Real.log ((r15TagFinset C_T D_band β).card : ℝ) ≤
      (40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + D_band)) + 6 * r15LD β D_band := by
  have hDb100 : 100 ≤ D_band := (le_max_right _ _).trans hDb_big
  have hDb_win : max (blockWinThreshold C_B) (d_shape + 10) ≤ D_band := (le_max_left _ _).trans hDb_big
  set L_D := r15LD β D_band
  have hLD_ge10 : 10 ≤ L_D := by
    have hrt : (10 : ℝ) ≤ Real.sqrt D_band := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]; exact Real.sqrt_le_sqrt (by linarith only [hDb100])
    dsimp only [L_D, r15LD]; nlinarith only [hrt, hβ_pos, hDb100]
  have hfloor_in : ∀ (v K_r : ℝ), |v| ≤ K_r →
      Int.floor v ∈ Finset.Icc (-(Int.ceil K_r + 1)) (Int.ceil K_r + 1) := fun v K_r hv => by
    rw [Finset.mem_Icc]
    have h1 : (-(Int.ceil K_r + 1) : ℝ) ≤ (Int.floor v : ℝ) := by
      have hfl := Int.sub_one_lt_floor v
      have hce := Int.le_ceil K_r
      have hlo := (abs_le.mp hv).1
      linarith
    have h2 : (Int.floor v : ℝ) ≤ (Int.ceil K_r + 1 : ℝ) := by
      have hfl := Int.floor_le v
      have hce := Int.le_ceil K_r
      have hhi := (abs_le.mp hv).2
      linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hcard_pos : 1 ≤ (r15TagFinset C_T D_band β).card := by
    unfold r15TagFinset
    rw [Finset.card_image_of_injective _ r15TagEquiv.symm.injective]
    have hI_pos : ∀ K : ℤ, 0 ≤ K → 0 < (Finset.Icc (-K) K).card := fun K hK =>
      Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, hK⟩⟩
    have hce_nn : ∀ r : ℝ, 0 ≤ r → (0 : ℤ) ≤ Int.ceil r + 1 := fun r hr => by
      have : (0 : ℤ) ≤ Int.ceil r := Int.ceil_nonneg hr; omega
    simp only [Finset.card_product]
    exact Nat.succ_le_of_lt (mul_pos (mul_pos (by decide) (by decide))
      (mul_pos
        (mul_pos (hI_pos _ (hce_nn _ (by positivity)))
          (mul_pos (hI_pos _ (hce_nn _ (by positivity)))
            (mul_pos (hI_pos _ (hce_nn _ (by positivity)))
              (mul_pos (hI_pos _ (hce_nn _ (by positivity))) (hI_pos _ (hce_nn _ (by positivity)))))))
        (mul_pos
          (mul_pos (mul_pos (hI_pos _ (hce_nn _ (by positivity))) (hI_pos _ (hce_nn _ (by positivity))))
            (mul_pos (mul_pos (hI_pos _ (hce_nn _ (by positivity))) (hI_pos _ (hce_nn _ (by positivity))))
              (mul_pos (hI_pos _ (hce_nn _ (by positivity))) (hI_pos _ (hce_nn _ (by positivity))))))
          (mul_pos (hI_pos _ (hce_nn _ (by positivity))) (hI_pos _ (by positivity))))))
  refine ⟨?_, hcard_pos, ?_⟩
  · intro x hx hDb_eq
    have hWQ := r15Tag_W_and_Q_bounds hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all hx (hDb_eq ▸ hDb_win)
    dsimp only at hWQ
    rw [hDb_eq] at hWQ
    set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    have hb_gt : max D 100 < b₀ := by
      have := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hx.1.2.1
      rwa [ENNReal.toReal_ofReal (by linarith [le_max_left D 100])] at this
    have hDb_sp := dyadicBand_spec (by linarith [le_max_left D 100] : 1 ≤ b₀)
    rw [hDb_eq] at hDb_sp
    have hcons_x := isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
    have he_sq : ∀ t : ℤ, normSq2 (x.2.1 t) = 1 := fun t => by
      have hn1 := (hcons_x.2 t).2.2.2.2.1
      have hsq := congrArg (· ^ 2) hn1
      rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
    unfold r15TagFinset
    rw [Finset.mem_image]
    refine ⟨r15TagEquiv (r15TagOf SL β x), ?_, r15TagEquiv.symm_apply_apply _⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, r15TagEquiv, Equiv.coe_fn_mk, r15TagOf]
    rw [hDb_eq]
    have hcoord_le : ∀ v : ℝ × ℝ, |v.1| ≤ norm2 v ∧ |v.2| ≤ norm2 v := fun v =>
      ⟨by simpa [Real.norm_eq_abs] using (norm_fst_le v).trans (norm_le_norm2' v),
       by simpa [Real.norm_eq_abs] using (norm_snd_le v).trans (norm_le_norm2' v)⟩
    have hb_in : |b₀ * D_band| ≤ 2 * D_band ^ 2 := by
      rw [abs_of_nonneg (by nlinarith only [hDb_sp.2.1, hDb100])]; nlinarith only [hDb_sp.2.2.1, hDb100]
    have ha_in : |(SL.H x (valleyPDate (SL.H x) x.2.2) -
        (Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8)) : ℝ) * (D_band / 8)) * D_band| ≤ D_band ^ 2 := by
      have hQ_pos : (0 : ℝ≥0∞) < valleySmallerRise (SL.H x) x.2.2 :=
        lt_of_le_of_lt (ENNReal.ofReal_pos.mpr (by linarith [le_max_right D 100])).le hx.1.2.1
      have hB_nn : 0 ≤ SL.H x (valleyPDate (SL.H x) x.2.2) :=
        (valley_H_Q_eq_and_nonneg_H_P SL hx.1.1 hQ_pos hx.1.2.2.1).2
      have hq_nn : 0 ≤ SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8) := div_nonneg hB_nn (by linarith only [hDb100])
      have hfl1 := Nat.floor_le hq_nn
      have hfl2 := Nat.lt_floor_add_one (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8))
      have hmul1 := mul_le_mul_of_nonneg_right hfl1 (by linarith only [hDb100] : 0 ≤ D_band / 8)
      have hmul2 := mul_lt_mul_of_pos_right hfl2 (by linarith only [hDb100] : 0 < D_band / 8)
      rw [div_mul_cancel₀ _ (by linarith only [hDb100] : D_band / 8 ≠ 0)] at hmul1 hmul2
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith only [hDb100]))]
      nlinarith only [hmul2, hDb100]
    have hσ_in : |Real.log (|valleyTransverseDet SL x|) * D_band| ≤ L_D / 10 * D_band := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ D_band by linarith only [hDb100])]
      have hσ_bd : |Real.log (|valleyTransverseDet SL x|)| ≤ L_D / 10 := by
        have h := hx.1.2.2.2.2.2.1; rw [hDb_eq] at h; exact h
      exact mul_le_mul_of_nonneg_right hσ_bd (by linarith only [hDb100])
    have hd_in : ∀ t : ℤ, |det2 (x.2.1 t) (unitSectorAxis (signedPeakSector (x.2.1 t))) * D_band| ≤ D_band := fun t => by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ D_band by linarith only [hDb100])]
      have hle := abs_det2_le_norm2_mul (x.2.1 t) (unitSectorAxis (signedPeakSector (x.2.1 t)))
      rw [(hcons_x.2 t).2.2.2.2.1, norm2_unitSectorAxis, one_mul] at hle
      nlinarith only [hle, hDb100]
    have he0_bd : |(x.2.1 0).1 * Real.exp L_D| ≤ Real.exp L_D ∧ |(x.2.1 0).2 * Real.exp L_D| ≤ Real.exp L_D := by
      have hc := hcoord_le (x.2.1 0); rw [(hcons_x.2 0).2.2.2.2.1] at hc
      exact ⟨by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; nlinarith [hc.1, Real.exp_pos L_D],
             by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; nlinarith [hc.2, Real.exp_pos L_D]⟩
    have hWP_bd : |(heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0).1 * Real.exp L_D| ≤
        2 * C_T * (2 + D_band) ^ C_T * Real.exp L_D ∧
        |(heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0).2 * Real.exp L_D| ≤
        2 * C_T * (2 + D_band) ^ C_T * Real.exp L_D := by
      have hc := hcoord_le (heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0)
      exact ⟨by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hc.1.trans hWQ.1.2) (Real.exp_pos _).le,
             by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hc.2.trans hWQ.1.2) (Real.exp_pos _).le⟩
    have hWQ_bd : |(heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0).1 * Real.exp L_D| ≤
        2 * C_T * (2 + D_band) ^ C_T * Real.exp L_D ∧
        |(heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0).2 * Real.exp L_D| ≤
        2 * C_T * (2 + D_band) ^ C_T * Real.exp L_D := by
      have hc := hcoord_le (heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0)
      exact ⟨by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hc.1.trans hWQ.2.1.2) (Real.exp_pos _).le,
             by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hc.2.trans hWQ.2.1.2) (Real.exp_pos _).le⟩
    have hQ_mem : valleyQDate (SL.H x) x.2.2 ∈
        Finset.Icc (-(Int.ceil ((6 * D_band) ^ (4 / 3 : ℝ)) + 1)) (Int.ceil ((6 * D_band) ^ (4 / 3 : ℝ)) + 1) := by
      rw [Finset.mem_Icc]
      have hce : (6 * D_band) ^ (4 / 3 : ℝ) ≤ (Int.ceil ((6 * D_band) ^ (4 / 3 : ℝ)) : ℝ) := Int.le_ceil _
      have habs : ((|valleyQDate (SL.H x) x.2.2| : ℤ) : ℝ) ≤ (Int.ceil ((6 * D_band) ^ (4 / 3 : ℝ)) : ℝ) := hWQ.2.2.trans hce
      have habs_z : |valleyQDate (SL.H x) x.2.2| ≤ Int.ceil ((6 * D_band) ^ (4 / 3 : ℝ)) := by exact_mod_cast habs
      have h2 := abs_le.mp habs_z; omega
    have hPmod_mem : valleyPDate (SL.H x) x.2.2 % ((Nat.floor D_band : ℤ) ^ 3) ∈
        Finset.Icc (-((Nat.floor D_band : ℤ) ^ 3)) ((Nat.floor D_band : ℤ) ^ 3) := by
      have hD_pos : (0 : ℤ) < (Nat.floor D_band : ℤ) ^ 3 := by
        have h1 : 1 ≤ Nat.floor D_band := Nat.le_floor (by norm_num; linarith only [hDb100])
        have h2 : (1 : ℤ) ≤ (Nat.floor D_band : ℤ) := by exact_mod_cast h1
        positivity
      rw [Finset.mem_Icc]
      exact ⟨by linarith [Int.emod_nonneg (valleyPDate (SL.H x) x.2.2) hD_pos.ne'],
             (Int.emod_lt_of_pos _ hD_pos).le⟩
    exact ⟨⟨hfloor_in _ _ hb_in, hfloor_in _ _ ha_in, hfloor_in _ _ hσ_in,
        hfloor_in _ _ (hd_in _), hfloor_in _ _ (hd_in _)⟩,
      ⟨⟨hfloor_in _ _ he0_bd.1, hfloor_in _ _ he0_bd.2⟩,
       ⟨hfloor_in _ _ hWP_bd.1, hfloor_in _ _ hWP_bd.2⟩,
       ⟨hfloor_in _ _ hWQ_bd.1, hfloor_in _ _ hWQ_bd.2⟩⟩,
      ⟨hQ_mem, hPmod_mem⟩⟩
  · -- Cardinality logarithm bound: `log card ≤ (40 + 4 C_T) (log (2 + C_T) + log (2 + D_band)) + 6 L_D`
    have hI_le : ∀ {r : ℝ}, 1 ≤ r → ((Finset.Icc (-(Int.ceil r + 1)) (Int.ceil r + 1)).card : ℝ) ≤ 7 * r := fun {r} hr => by
      have hK_nn : (0 : ℤ) ≤ Int.ceil r + 1 := by have : (0 : ℤ) ≤ Int.ceil r := Int.ceil_nonneg (by linarith); omega
      have hcard : ((Finset.Icc (-(Int.ceil r + 1)) (Int.ceil r + 1)).card : ℝ) = 2 * (Int.ceil r : ℝ) + 3 := by
        rw [Int.card_Icc]; have : (Int.ceil r + 1 + 1 - -(Int.ceil r + 1)).toNat = (2 * Int.ceil r + 3).toNat := by ring_nf
        rw [this]; have hnn : (0 : ℤ) ≤ 2 * Int.ceil r + 3 := by omega
        have : ((2 * Int.ceil r + 3).toNat : ℝ) = ((2 * Int.ceil r + 3 : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
        rw [this]; push_cast; ring
      rw [hcard]; linarith [Int.ceil_lt_add_one r]
    have hP_le : ((Finset.Icc (-((Nat.floor D_band : ℤ) ^ 3)) ((Nat.floor D_band : ℤ) ^ 3)).card : ℝ) ≤ 3 * (2 + D_band) ^ 3 := by
      have hnn : (0 : ℤ) ≤ (Nat.floor D_band : ℤ) ^ 3 := by positivity
      rw [Int.card_Icc]
      have h1 : (((Nat.floor D_band : ℤ) ^ 3 + 1 - -((Nat.floor D_band : ℤ) ^ 3)).toNat : ℝ) =
          2 * ((Nat.floor D_band : ℕ) : ℝ) ^ 3 + 1 := by
        have hpos : (0 : ℤ) ≤ 2 * (Nat.floor D_band : ℤ) ^ 3 + 1 := by omega
        have : (((Nat.floor D_band : ℤ) ^ 3 + 1 - -((Nat.floor D_band : ℤ) ^ 3)).toNat : ℝ) =
            ((2 * (Nat.floor D_band : ℤ) ^ 3 + 1 : ℤ) : ℝ) := by
          have heq : (Nat.floor D_band : ℤ) ^ 3 + 1 - -((Nat.floor D_band : ℤ) ^ 3) = 2 * (Nat.floor D_band : ℤ) ^ 3 + 1 := by ring
          rw [heq]; exact_mod_cast Int.toNat_of_nonneg hpos
        rw [this]; push_cast; ring
      rw [h1]
      have hfl : ((Nat.floor D_band : ℕ) : ℝ) ≤ 2 + D_band := (Nat.floor_le (by linarith only [hDb100])).trans (by linarith)
      have hpow : ((Nat.floor D_band : ℕ) : ℝ) ^ 3 ≤ (2 + D_band) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 3
      have hge1 : (1 : ℝ) ≤ (2 + D_band) ^ 3 := one_le_pow₀ (by linarith only [hDb100])
      linarith only [hpow, hge1]
    have h6D_le : (6 * D_band) ^ (4 / 3 : ℝ) ≤ (6 * D_band) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hDb100]) (by norm_num)
    have hLD_le : L_D / 10 * D_band ≤ D_band ^ 2 := by
      have hrt : Real.sqrt D_band ≤ D_band := by
        have h1 := Real.sqrt_le_sqrt (show D_band ≤ D_band ^ 2 by nlinarith only [hDb100])
        rwa [Real.sqrt_sq (by linarith only [hDb100])] at h1
      have hLD_le2 : L_D ≤ 2 * D_band := by dsimp only [L_D, r15LD]; nlinarith only [hrt, hβ_le, hDb100]
      nlinarith only [hLD_le2, hDb100]
    have h1_le_LD : 1 ≤ L_D / 10 * D_band := by nlinarith only [hLD_ge10, hDb100]
    have hcard_le : ((r15TagFinset C_T D_band β).card : ℝ) ≤
        ((2 + C_T) ^ (40 + 4 * C_T) * (2 + D_band) ^ (40 + 4 * C_T) * Real.exp (6 * L_D)) := by
      unfold r15TagFinset
      rw [Finset.card_image_of_injective _ r15TagEquiv.symm.injective]
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      have hDb2 : 102 ≤ 2 + D_band := by linarith only [hDb100]
      have hCT4 : 4 ≤ 2 + C_T := by linarith only [hCT2]
      have hc_b := (hI_le (show 1 ≤ 2 * D_band ^ 2 by nlinarith only [hDb100])).trans
        (show 7 * (2 * D_band ^ 2) ≤ (2 + D_band) ^ 3 by nlinarith only [hDb100, sq_nonneg D_band])
      have hc_a := (hI_le (show 1 ≤ D_band ^ 2 by nlinarith only [hDb100])).trans
        (show 7 * D_band ^ 2 ≤ (2 + D_band) ^ 3 by nlinarith only [hDb100, sq_nonneg D_band])
      have hc_σ := (hI_le h1_le_LD).trans
        (show 7 * (L_D / 10 * D_band) ≤ (2 + D_band) ^ 3 by nlinarith only [hLD_le, hDb100, sq_nonneg D_band])
      have hc_d := (hI_le (by linarith only [hDb100] : 1 ≤ D_band)).trans
        (show 7 * D_band ≤ (2 + D_band) ^ 2 by nlinarith only [hDb100])
      have hc_e := (hI_le (Real.one_le_exp (by linarith only [hLD_ge10]))).trans
        (show 7 * Real.exp L_D ≤ (2 + D_band) * Real.exp L_D by nlinarith only [hDb100, Real.exp_pos L_D])
      have hW_ge1 : 1 ≤ 2 * C_T * (2 + D_band) ^ C_T * Real.exp L_D := by
        have h1 : (1 : ℝ) ≤ (2 + D_band) ^ C_T := Real.one_le_rpow (by linarith only [hDb100]) (by linarith only [hCT2])
        have h2 : (1 : ℝ) ≤ Real.exp L_D := Real.one_le_exp (by linarith only [hLD_ge10])
        have h3 : (1 : ℝ) ≤ 2 * C_T * (2 + D_band) ^ C_T := by nlinarith only [hCT2, h1]
        nlinarith only [h3, h2]
      have hc_W := (hI_le hW_ge1).trans
        (show 7 * (2 * C_T * (2 + D_band) ^ C_T * Real.exp L_D) ≤ (2 + C_T) * (2 + D_band) ^ (C_T + 1) * Real.exp L_D by
          have h1 : (2 + D_band) ^ (C_T + 1) = (2 + D_band) ^ C_T * (2 + D_band) := by
            rw [Real.rpow_add (by linarith only [hDb100]), Real.rpow_one]
          rw [h1]; have hpow_p : 0 < (2 + D_band) ^ C_T := Real.rpow_pos_of_pos (by linarith only [hDb100]) _
          have hexp_p : 0 < Real.exp L_D := Real.exp_pos _
          have h14 : 14 * C_T ≤ (2 + C_T) * (2 + D_band) := by nlinarith only [hCT2, hDb100]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h14 hpow_p.le) hexp_p.le
          linarith only [this])
      have hc_Q := (hI_le (Real.one_le_rpow (by linarith only [hDb100]) (by norm_num))).trans
        ((mul_le_mul_of_nonneg_left h6D_le (by norm_num)).trans
          (show 7 * (6 * D_band) ^ 2 ≤ (2 + D_band) ^ 4 by
            have h2 : (10000 : ℝ) ≤ (2 + D_band) ^ 2 := by nlinarith only [hDb100]
            have h3 : 7 * (6 * D_band) ^ 2 ≤ 252 * (2 + D_band) ^ 2 := by nlinarith only [hDb100]
            nlinarith only [h2, h3]))
      have hc_P := hP_le.trans (show 3 * (2 + D_band) ^ 3 ≤ (2 + D_band) ^ 4 by
        have h3 : (3 : ℝ) ≤ 2 + D_band := by linarith only [hDb100]
        calc 3 * (2 + D_band) ^ 3 ≤ (2 + D_band) * (2 + D_band) ^ 3 :=
              mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith only [hDb100]) 3)
          _ = (2 + D_band) ^ 4 := by ring)
      have h512 : (512 : ℝ) ≤ (2 + D_band) ^ 2 := by nlinarith only [hDb100]
      set A := 2 + D_band
      set B := 2 + C_T
      set P := A ^ (C_T + 1)
      set E := Real.exp L_D
      have hmul : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ c → a ≤ b → c ≤ d → a * c ≤ b * d :=
        fun ha hc h1 h2 => mul_le_mul h1 h2 hc (ha.trans h1)
      have hnn : ∀ s : Finset ℤ, (0 : ℝ) ≤ (s.card : ℝ) := fun _ => Nat.cast_nonneg _
      have h_dd := hmul (hnn _) (hnn _) hc_d hc_d
      have h_σdd := hmul (hnn _) (mul_nonneg (hnn _) (hnn _)) hc_σ h_dd
      have h_aσdd := hmul (hnn _) (mul_nonneg (hnn _) (mul_nonneg (hnn _) (hnn _))) hc_a h_σdd
      have h_bins := hmul (hnn _) (mul_nonneg (hnn _) (mul_nonneg (hnn _) (mul_nonneg (hnn _) (hnn _)))) hc_b h_aσdd
      have h_ee := hmul (hnn _) (hnn _) hc_e hc_e
      have h_WW := hmul (hnn _) (hnn _) hc_W hc_W
      have h_WWWW := hmul (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _)) h_WW h_WW
      have h_vecs := hmul (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))) h_ee h_WWWW
      have h_QP := hmul (hnn _) (hnn _) hc_Q hc_P
      have h_vd := hmul (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))))
        (mul_nonneg (hnn _) (hnn _)) h_vecs h_QP
      have h_bvd := hmul (mul_nonneg (hnn _) (mul_nonneg (hnn _) (mul_nonneg (hnn _) (mul_nonneg (hnn _) (hnn _)))))
        (mul_nonneg (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))))
          (mul_nonneg (hnn _) (hnn _))) h_bins h_vd
      have hmul_all := hmul (by norm_num) (mul_nonneg (mul_nonneg (hnn _) (mul_nonneg (hnn _) (mul_nonneg (hnn _) (mul_nonneg (hnn _) (hnn _)))))
        (mul_nonneg (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))))
          (mul_nonneg (hnn _) (hnn _)))) h512 h_bvd
      refine hmul_all.trans ?_
      have hrew : A ^ 2 * ((A ^ 3 * (A ^ 3 * (A ^ 3 * (A ^ 2 * A ^ 2)))) *
          (((A * E * (A * E)) * ((B * P * E * (B * P * E)) * (B * P * E * (B * P * E)))) * (A ^ 4 * A ^ 4))) =
          B ^ (4 : ℝ) * A ^ (29 + 4 * C_T) * Real.exp (6 * L_D) := by
        have hCT4' : B ^ (4 : ℝ) = B ^ (4 : ℕ) := Real.rpow_natCast _ 4
        have hD29 : A ^ (29 + 4 * C_T) = A ^ (25 : ℕ) * P ^ (4 : ℕ) := by
          dsimp only [P]
          rw [← Real.rpow_natCast, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith only [hDb100]),
            ← Real.rpow_add (by linarith only [hDb100])]; congr 1; push_cast; ring
        have hexp6 : Real.exp (6 * L_D) = E ^ (6 : ℕ) := by
          dsimp only [E]; rw [← Real.exp_natCast_mul]; norm_num
        rw [hCT4', hD29, hexp6]
        -- Only collect powers of the four common factors.
        generalize B = b', P = p', E = e', A = a'
        ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hCT2]) (by linarith only [hCT2]))
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hDb100]) (by linarith only [hCT2]))
        (by positivity) (by positivity)) (Real.exp_pos _).le
    have hpos : (0 : ℝ) < ((r15TagFinset C_T D_band β).card : ℝ) := by exact_mod_cast hcard_pos
    calc Real.log ((r15TagFinset C_T D_band β).card : ℝ)
        ≤ Real.log ((2 + C_T) ^ (40 + 4 * C_T) * (2 + D_band) ^ (40 + 4 * C_T) * Real.exp (6 * L_D)) :=
          Real.log_le_log hpos hcard_le
      _ = (40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + D_band)) + 6 * L_D := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by positivity) (by positivity),
            Real.log_rpow (by linarith only [hCT2]), Real.log_rpow (by linarith only [hDb100]),
            Real.log_exp, mul_add]

/-! ## 4. Rounded Valley Frame `U` & `U⁻¹` From `R15Tag` (`R15` L50, L81) -/

/-- Rounded column vectors `(W^P_hat, W^Q_hat)` from tag `θ` at scale `L_D = r15LD β D_band`. -/
def r15TagWP (β D_band : ℝ) (θ : R15Tag) : ℝ × ℝ :=
  ((θ.WP_bin.1 : ℝ) * Real.exp (-r15LD β D_band), (θ.WP_bin.2 : ℝ) * Real.exp (-r15LD β D_band))

def r15TagWQ (β D_band : ℝ) (θ : R15Tag) : ℝ × ℝ :=
  ((θ.WQ_bin.1 : ℝ) * Real.exp (-r15LD β D_band), (θ.WQ_bin.2 : ℝ) * Real.exp (-r15LD β D_band))

/-- Rounded valley frame matrix `U = [W^P_hat | W^Q_hat]`. -/
def r15TagU (β D_band : ℝ) (θ : R15Tag) : Matrix (Fin 2) (Fin 2) ℝ :=
  let wp := r15TagWP β D_band θ
  let wq := r15TagWQ β D_band θ
  !![wp.1, wq.1; wp.2, wq.2]

/-- Explicit inverse `U⁻¹ = (det U)⁻¹ • adj2 U` (exact inverse whenever `det U ≠ 0`). -/
def r15TagUInv (β D_band : ℝ) (θ : R15Tag) : Matrix (Fin 2) (Fin 2) ℝ :=
  let U := r15TagU β D_band θ
  (U.det)⁻¹ • adj2 U

/-- Explicit stage-independent dyadic-band threshold for `r15TagU` invertibility & `‖U⁻¹‖ ≤ exp ((1/10000) D_band)`. -/
def r15FrameDepthThresh (C_B C_T d_shape : ℝ) : ℝ :=
  max (max (max (blockWinThreshold C_B) (d_shape + 10)) (10 ^ (12 : ℕ) : ℝ))
      ((polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ)) ^ 2)

/-- **Rounded Valley Frame Theorem (`R15` L81)**: for `D_band ≥ r15FrameDepthThresh C_B C_T d_shape`,
`0 < β ≤ 1 / 200000`, and `x ∈ R15ValleySelection` with `dyadicBand b₀ = D_band`, `θ = r15TagOf SL β x`:
1. `|det U| ≥ (1 / 2) * exp (-L_D / 10) > 0`, `U⁻¹ * U = 1`, `U * U⁻¹ = 1`,
2. `eucOpNorm U ≤ U_norm` (`2 * U_norm ≤ exp D_band`),
3. `eucOpNorm U⁻¹ ≤ U_inv_norm ≤ exp ((1 / 10000) * D_band)`,
4. `norm2 (U⁻¹ W^P - (1, 0)) ≤ exp (-L_D / 2)` and `norm2 (U⁻¹ W^Q - (0, 1)) ≤ exp (-L_D / 2)` (`≤ 1 / 8`). -/
theorem r15Tag_frame_U_spec {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D) {B_torus GoodDisk : Set Torus}
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)) (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDb_big : r15FrameDepthThresh C_B C_T d_shape ≤
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) :
    let D_band := dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal
    let L_D := r15LD β D_band
    let θ := r15TagOf SL β x
    let U := r15TagU β D_band θ
    let U_inv := r15TagUInv β D_band θ
    let U_norm := 6 * C_T * (2 + D_band) ^ C_T
    let U_inv_norm := 12 * C_T * (2 + D_band) ^ C_T * Real.exp (L_D / 10)
    let η_bin := Real.exp (-(1 / 2 : ℝ) * L_D)
    (1 / 2 : ℝ) * Real.exp (-L_D / 10) ≤ |U.det| ∧
    U_inv * U = 1 ∧ U * U_inv = 1 ∧
    0 < U_norm ∧ 0 < U_inv_norm ∧
    eucOpNorm U ≤ U_norm ∧ eucOpNorm U_inv ≤ U_inv_norm ∧
    2 * U_norm ≤ Real.exp D_band ∧
    U_inv_norm ≤ Real.exp ((1 / 10000 : ℝ) * D_band) ∧
    η_bin ≤ 1 / 8 ∧
    norm2 (matApp U_inv (heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0) - (1, 0)) ≤ η_bin ∧
    norm2 (matApp U_inv (heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0) - (0, 1)) ≤ η_bin := by
  intro D_band L_D θ U U_inv U_norm U_inv_norm η_bin
  have hDb_win : max (blockWinThreshold C_B) (d_shape + 10) ≤ D_band :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hDb_big
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_big
  have hDb_poly : (polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ)) ^ 2 ≤ D_band :=
    (le_max_right _ _).trans hDb_big
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hWQ := r15Tag_W_and_Q_bounds hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all hx hDb_win
  dsimp only at hWQ
  set WP := heightFrameVec SL x (valleyPDate (SL.H x) x.2.2) 0
  set WQ := heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0
  set M_W : ℝ := 2 * C_T * (2 + D_band) ^ C_T
  set ε : ℝ := Real.exp (-L_D)
  have hMW_ge1 : 1 ≤ M_W := by
    have : (1 : ℝ) ≤ (2 + D_band) ^ C_T := Real.one_le_rpow (by linarith only [hDb12]) (by linarith only [hCT2])
    dsimp only [M_W]; nlinarith only [hCT2, this]
  have hcoord : ∀ v : ℝ × ℝ, norm2 v ≤ M_W → |v.1| ≤ M_W ∧ |v.2| ≤ M_W := fun v hv =>
    ⟨le_trans (by simpa [Real.norm_eq_abs] using (norm_fst_le v).trans (norm_le_norm2' v)) hv,
     le_trans (by simpa [Real.norm_eq_abs] using (norm_snd_le v).trans (norm_le_norm2' v)) hv⟩
  have hbin_err : ∀ r : ℝ, |(Int.floor (r * Real.exp L_D) : ℝ) * Real.exp (-L_D) - r| ≤ ε := fun r => by
    have h1 := Int.floor_le (r * Real.exp L_D)
    have h2 := Int.lt_floor_add_one (r * Real.exp L_D)
    have hmul : r * Real.exp L_D * Real.exp (-L_D) = r := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hhi : (Int.floor (r * Real.exp L_D) : ℝ) * Real.exp (-L_D) ≤ r := by
      calc (Int.floor (r * Real.exp L_D) : ℝ) * Real.exp (-L_D)
          ≤ (r * Real.exp L_D) * Real.exp (-L_D) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = r := hmul
    have hlo : r - ε < (Int.floor (r * Real.exp L_D) : ℝ) * Real.exp (-L_D) := by
      have h3 : r * Real.exp L_D - 1 < (Int.floor (r * Real.exp L_D) : ℝ) := by linarith
      have h4 := mul_lt_mul_of_pos_right h3 (Real.exp_pos (-L_D))
      rw [sub_mul, hmul, one_mul] at h4; exact h4
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hσ_lo : Real.exp (-L_D / 10) ≤ |det2 WP WQ| := by
    have hσ_ne : valleyTransverseDet SL x ≠ 0 := hx.1.2.2.2.2.1
    have hσ_bd : |Real.log (|valleyTransverseDet SL x|)| ≤ L_D / 10 := hx.1.2.2.2.2.2.1
    have hlo : -(L_D / 10) ≤ Real.log (|det2 WP WQ|) := (abs_le.mp hσ_bd).1
    have hpos : 0 < |det2 WP WQ| := abs_pos.mpr hσ_ne
    rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (by linarith only [hlo])
  have hsqrt_le : Real.sqrt D_band ≤ (1 / 1000000 : ℝ) * D_band := by
    have hsq : D_band ≤ ((1 / 1000000 : ℝ) * D_band) ^ 2 := by
      have : (10 : ℝ) ^ (12 : ℕ) = 1000000 ^ 2 := by norm_num
      nlinarith only [hDb12, this]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hLD_lo : 1000000 ≤ L_D := by
    have hrt : (1000000 : ℝ) ≤ Real.sqrt D_band := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000000)]
      exact Real.sqrt_le_sqrt (by norm_num at hDb12 ⊢; linarith only [hDb12])
    dsimp only [L_D, r15LD]; nlinarith only [hrt, hβ_pos, hDb_pos]
  have hLD_hi : L_D ≤ (1 / 100000 : ℝ) * D_band := by
    dsimp only [L_D, r15LD]; nlinarith only [hsqrt_le, hβ_small, hDb_pos]
  have hpoly_LD : 48 * C_T * (2 + D_band) ^ C_T ≤ Real.exp ((1 / 10 : ℝ) * L_D) := by
    set s := Real.sqrt D_band
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_ge : polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ) ≤ s := by
      have hth_nn : 0 ≤ polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ) := by
        unfold polyExpThresh; exact le_trans (by norm_num) (le_max_left _ _)
      exact (Real.sqrt_sq hth_nn).symm.trans_le (Real.sqrt_le_sqrt hDb_poly)
    have h2D_le : (2 + D_band) ^ C_T ≤ (2 + s) ^ (2 * C_T) := by
      have hsq_s : s ^ 2 = D_band := Real.sq_sqrt hDb_pos.le
      have hle : 2 + D_band ≤ (2 + s) ^ 2 := by nlinarith only [hsq_s, hs_nn]
      calc (2 + D_band) ^ C_T ≤ ((2 + s) ^ (2 : ℕ)) ^ C_T :=
            Real.rpow_le_rpow (by linarith only [hDb_pos]) hle (by linarith only [hCT2])
        _ = (2 + s) ^ (2 * C_T) := by
            rw [← Real.rpow_natCast (2 + s) 2, ← Real.rpow_mul (by linarith only [hs_nn])]; push_cast; rfl
    have hpe := poly_le_exp_of_ge (by positivity : 0 ≤ 48 * C_T) (by linarith only [hCT2] : 0 ≤ 2 * C_T)
      (by norm_num : (0 : ℝ) < 1 / 10) hs_ge
    have hs_le_LD : s ≤ L_D := by dsimp only [L_D, r15LD]; nlinarith only [hβ_pos, hDb_pos]
    calc 48 * C_T * (2 + D_band) ^ C_T ≤ 48 * C_T * (2 + s) ^ (2 * C_T) :=
          mul_le_mul_of_nonneg_left h2D_le (by positivity)
      _ ≤ Real.exp ((1 / 10 : ℝ) * s) := hpe
      _ ≤ Real.exp ((1 / 10 : ℝ) * L_D) := Real.exp_le_exp.mpr (by linarith only [hs_le_LD])
  have hε_le_1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hLD_lo])
  have hsmall_inv : 6 * M_W * ε ≤ Real.exp (-L_D / 10) / 2 := by
    have h4 : (12 : ℝ) * C_T * (2 + D_band) ^ C_T ≤ (1 / 2 : ℝ) * (48 * C_T * (2 + D_band) ^ C_T) := by
      have : 0 ≤ C_T * (2 + D_band) ^ C_T := by positivity
      linarith only [this]
    calc 6 * M_W * ε = 12 * C_T * (2 + D_band) ^ C_T * Real.exp (-L_D) := by dsimp only [M_W, ε]; ring
      _ ≤ ((1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * L_D)) * Real.exp (-L_D) :=
          mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left hpoly_LD (by norm_num))) (Real.exp_pos _).le
      _ = Real.exp (-(9 / 10 : ℝ) * L_D) / 2 := by
          rw [mul_assoc, ← Real.exp_add, show (1 / 10 : ℝ) * L_D + -L_D = -(9 / 10 : ℝ) * L_D by ring]; ring
      _ ≤ Real.exp (-L_D / 10) / 2 :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hLD_lo])) zero_le_two
  have hinv_res := rounded_valley_frame_invertibility
    (W_P_hat := r15TagWP β D_band θ) (W_Q_hat := r15TagWQ β D_band θ)
    hMW_ge1 (Real.exp_pos (-L_D / 10)) (Real.exp_pos _).le
    (hε_le_1.trans hMW_ge1) hsmall_inv (hcoord WP hWQ.1.2) (hcoord WQ hWQ.2.1.2) hσ_lo
    ⟨hbin_err WP.1, hbin_err WP.2⟩ ⟨hbin_err WQ.1, hbin_err WQ.2⟩
  have hU_det_eq : U.det = det2 (r15TagWP β D_band θ) (r15TagWQ β D_band θ) := by
    dsimp only [U, r15TagU, det2]; rw [Matrix.det_fin_two]; simp; ring
  have hU_det_lo : (1 / 2 : ℝ) * Real.exp (-L_D / 10) ≤ |U.det| := by
    rw [hU_det_eq]; linarith only [hinv_res.2.1]
  have hU_det_ne : U.det ≠ 0 := by rw [hU_det_eq]; exact hinv_res.2.2
  have hUU : U_inv * U = 1 := by
    have h1 : adj2 U * U = U.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    change ((U.det)⁻¹ • adj2 U) * U = 1
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hU_det_ne, one_smul]
  have hUU' : U * U_inv = 1 := by
    have h1 : U * adj2 U = U.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    change U * ((U.det)⁻¹ • adj2 U) = 1
    rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hU_det_ne, one_smul]
  have herr_norm : ∀ (v w : ℝ × ℝ), |w.1 - v.1| ≤ ε → |w.2 - v.2| ≤ ε → norm2 (v - w) ≤ 2 * ε := fun v w h1 h2 => by
    have hsq : normSq2 (v - w) ≤ (2 * ε) ^ 2 := by
      unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
      have h1s : (v.1 - w.1) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs, abs_sub_comm]; exact sq_le_sq' (by linarith [abs_nonneg (w.1 - v.1)]) h1
      have h2s : (v.2 - w.2) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs, abs_sub_comm]; exact sq_le_sq' (by linarith [abs_nonneg (w.2 - v.2)]) h2
      nlinarith only [h1s, h2s, Real.exp_pos (-L_D)]
    unfold norm2; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hWP_err : norm2 (WP - r15TagWP β D_band θ) ≤ 2 * ε :=
    herr_norm WP (r15TagWP β D_band θ) (hbin_err WP.1) (hbin_err WP.2)
  have hWQ_err : norm2 (WQ - r15TagWQ β D_band θ) ≤ 2 * ε :=
    herr_norm WQ (r15TagWQ β D_band θ) (hbin_err WQ.1) (hbin_err WQ.2)
  have hU_op : eucOpNorm U ≤ U_norm := by
    have hcol0 : matApp U (1, 0) = r15TagWP β D_band θ := by
      ext <;> simp [U, r15TagU, matApp]
    have hcol1 : matApp U (0, 1) = r15TagWQ β D_band θ := by
      ext <;> simp [U, r15TagU, matApp]
    have hP_le : norm2 (r15TagWP β D_band θ) ≤ 3 * C_T * (2 + D_band) ^ C_T := by
      have htri : norm2 (r15TagWP β D_band θ) ≤ norm2 WP + norm2 (WP - r15TagWP β D_band θ) := by
        have hrew : r15TagWP β D_band θ = WP + -(WP - r15TagWP β D_band θ) := by abel
        conv_lhs => rw [hrew]
        exact (norm2_add_le _ _).trans_eq (by rw [norm2_neg'])
      have h2_le : 2 * ε ≤ C_T * (2 + D_band) ^ C_T := by
        have h1 : (1 : ℝ) ≤ (2 + D_band) ^ C_T := Real.one_le_rpow (by linarith only [hDb12]) (by linarith only [hCT2])
        nlinarith only [hε_le_1, hCT2, h1]
      linarith only [htri, hWQ.1.2, hWP_err, h2_le]
    have hQ_le : norm2 (r15TagWQ β D_band θ) ≤ 3 * C_T * (2 + D_band) ^ C_T := by
      have htri : norm2 (r15TagWQ β D_band θ) ≤ norm2 WQ + norm2 (WQ - r15TagWQ β D_band θ) := by
        have hrew : r15TagWQ β D_band θ = WQ + -(WQ - r15TagWQ β D_band θ) := by abel
        conv_lhs => rw [hrew]
        exact (norm2_add_le _ _).trans_eq (by rw [norm2_neg'])
      have h2_le : 2 * ε ≤ C_T * (2 + D_band) ^ C_T := by
        have h1 : (1 : ℝ) ≤ (2 + D_band) ^ C_T := Real.one_le_rpow (by linarith only [hDb12]) (by linarith only [hCT2])
        nlinarith only [hε_le_1, hCT2, h1]
      linarith only [htri, hWQ.2.1.2, hWQ_err, h2_le]
    exact (eucOpNorm_le_add_cols U).trans (by rw [hcol0, hcol1]; dsimp only [U_norm]; linarith only [hP_le, hQ_le])
  have hUi_op : eucOpNorm U_inv ≤ U_inv_norm := by
    have hsm : eucOpNorm U_inv = |U.det|⁻¹ * eucOpNorm (adj2 U) := by
      refine le_antisymm ?_ ?_
      · refine eucOpNorm_le_of_bound U_inv (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (ContinuousLinearMap.opNorm_nonneg _)) fun u => ?_
        have h1 : matApp U_inv u = (U.det)⁻¹ • matApp (adj2 U) u := by
          ext <;> simp [U_inv, r15TagUInv, matApp] <;> ring
        rw [h1, norm2_smul_eq, abs_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm _ _) (by positivity)
      · have hpos : 0 < |U.det| := abs_pos.mpr hU_det_ne
        rw [← div_eq_inv_mul, div_le_iff₀ hpos]
        refine eucOpNorm_le_of_bound (adj2 U) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hpos.le) fun u => ?_
        have h1 : matApp (adj2 U) u = U.det • matApp U_inv u := by
          change matApp (adj2 U) u = U.det • matApp ((U.det)⁻¹ • adj2 U) u
          ext <;> simp only [matApp, Matrix.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;>
            (rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hU_det_ne, one_mul, one_mul])
        rw [h1, norm2_smul_eq, mul_comm (eucOpNorm U_inv), mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm _ _) hpos.le
    rw [hsm, eucOpNorm_adj2_eq]
    have hinv_le : |U.det|⁻¹ ≤ 2 * Real.exp (L_D / 10) := by
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2) * Real.exp (-L_D / 10)) hU_det_lo
      have h2 : ((1 / 2 : ℝ) * Real.exp (-L_D / 10))⁻¹ = 2 * Real.exp (L_D / 10) := by
        rw [mul_inv, show (-L_D / 10 : ℝ) = -(L_D / 10) by ring, Real.exp_neg, inv_inv]; norm_num
      rwa [h2] at h1
    calc |U.det|⁻¹ * eucOpNorm U ≤ (2 * Real.exp (L_D / 10)) * U_norm :=
          mul_le_mul hinv_le hU_op (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
      _ = U_inv_norm := by dsimp only [U_norm, U_inv_norm]; ring
  have h2U_exp : 2 * U_norm ≤ Real.exp D_band := by
    have h1 : 2 * U_norm ≤ 48 * C_T * (2 + D_band) ^ C_T := by
      have : 0 ≤ C_T * (2 + D_band) ^ C_T := by positivity
      dsimp only [U_norm]; linarith only [this]
    exact (h1.trans hpoly_LD).trans (Real.exp_le_exp.mpr (by linarith only [hLD_hi, hDb_pos]))
  have hUi_exp : U_inv_norm ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := by
    have h1 : 12 * C_T * (2 + D_band) ^ C_T ≤ 48 * C_T * (2 + D_band) ^ C_T := by
      have : 0 ≤ C_T * (2 + D_band) ^ C_T := by positivity
      linarith only [this]
    calc U_inv_norm ≤ Real.exp ((1 / 10 : ℝ) * L_D) * Real.exp (L_D / 10) :=
          mul_le_mul_of_nonneg_right (h1.trans hpoly_LD) (Real.exp_pos _).le
      _ = Real.exp ((1 / 5 : ℝ) * L_D) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := Real.exp_le_exp.mpr (by linarith only [hLD_hi, hDb_pos])
  have hη_le : η_bin ≤ 1 / 8 := by
    have h10 : (8 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith
    calc η_bin ≤ Real.exp (-10 : ℝ) := Real.exp_le_exp.mpr (by linarith only [hLD_lo])
      _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h10
  have hUi_2ε : U_inv_norm * (2 * ε) ≤ η_bin := by
    have h1 : 24 * C_T * (2 + D_band) ^ C_T ≤ 48 * C_T * (2 + D_band) ^ C_T := by
      have : 0 ≤ C_T * (2 + D_band) ^ C_T := by positivity
      linarith only [this]
    calc U_inv_norm * (2 * ε) = (24 * C_T * (2 + D_band) ^ C_T) * (Real.exp (L_D / 10) * Real.exp (-L_D)) := by
          dsimp only [U_inv_norm, ε]; ring
      _ ≤ Real.exp ((1 / 10 : ℝ) * L_D) * (Real.exp (L_D / 10) * Real.exp (-L_D)) :=
          mul_le_mul_of_nonneg_right (h1.trans hpoly_LD) (by positivity)
      _ = Real.exp (-(4 / 5 : ℝ) * L_D) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ η_bin := Real.exp_le_exp.mpr (by linarith only [hLD_lo])
  have hP_close : norm2 (matApp U_inv WP - (1, 0)) ≤ η_bin := by
    have h1 : matApp U_inv (r15TagWP β D_band θ) = (1, 0) := by
      have hcol : matApp U (1, 0) = r15TagWP β D_band θ := by ext <;> simp [U, r15TagU, matApp]
      rw [← hcol, show matApp U_inv (matApp U (1, 0)) = matApp (U_inv * U) (1, 0) from (sl2MatApp_mul U_inv U _).symm,
        hUU]; simp [matApp]
    have hsub : matApp U_inv WP - (1, 0) = matApp U_inv (WP - r15TagWP β D_band θ) := by
      rw [← h1]; ext <;> simp [matApp] <;> ring
    rw [hsub]
    calc norm2 (matApp U_inv (WP - r15TagWP β D_band θ))
        ≤ eucOpNorm U_inv * norm2 (WP - r15TagWP β D_band θ) := norm2_matApp_le_eucOpNorm _ _
      _ ≤ U_inv_norm * (2 * ε) := mul_le_mul hUi_op hWP_err (Real.sqrt_nonneg _) (by positivity)
      _ ≤ η_bin := hUi_2ε
  have hQ_close : norm2 (matApp U_inv WQ - (0, 1)) ≤ η_bin := by
    have h1 : matApp U_inv (r15TagWQ β D_band θ) = (0, 1) := by
      have hcol : matApp U (0, 1) = r15TagWQ β D_band θ := by ext <;> simp [U, r15TagU, matApp]
      rw [← hcol, show matApp U_inv (matApp U (0, 1)) = matApp (U_inv * U) (0, 1) from (sl2MatApp_mul U_inv U _).symm,
        hUU]; simp [matApp]
    have hsub : matApp U_inv WQ - (0, 1) = matApp U_inv (WQ - r15TagWQ β D_band θ) := by
      rw [← h1]; ext <;> simp [matApp] <;> ring
    rw [hsub]
    calc norm2 (matApp U_inv (WQ - r15TagWQ β D_band θ))
        ≤ eucOpNorm U_inv * norm2 (WQ - r15TagWQ β D_band θ) := norm2_matApp_le_eucOpNorm _ _
      _ ≤ U_inv_norm * (2 * ε) := mul_le_mul hUi_op hWQ_err (Real.sqrt_nonneg _) (by positivity)
      _ ≤ η_bin := hUi_2ε
  exact ⟨hU_det_lo, hUU, hUU', by positivity, by positivity, hU_op, hUi_op, h2U_exp, hUi_exp, hη_le, hP_close, hQ_close⟩

end

end SmallParameterStandardMap.TwoPeak.R18
