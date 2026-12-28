module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a3a1_R15TagsAndFrame

@[expose] public section

/-!
# `R18` Step 9a3a2a: `R15` Tile/Row Coordinates, Exact Row `P`-Date Lock & Row Fiber Bounds (`R15` L105–128)

1. `r15TileScale`, `r15ValleyPhysCoord`, `r15ValleyUCoord`, `r15TileIdx`, `r15TileUnitCoord`,
   `R15RowLabel`, `r15RowLabelOf`, `r15FinePCellOf`, and their Borel measurability.
2. `r15SlopeBound`, `r15RowDepthThresh`, and `r15_row_P_date_lock`: any two entries in
   `R15ValleySelection` sharing `(D_band, θ, R)` have identical higher-peak date `P' = P`.
3. `r15_row_fiber_tile_count_and_slope`: given `(D_band, θ, R)`,
   - the tile index `T(x')` takes at most `165` values (explicit `Finset (ℤ × ℤ)` cover),
   - for any two entries sharing `(D_band, θ, R, T)`, the period cut vanishes (`m₀ = 0`) and their
     unscaled `U`-coordinates satisfy `|(u'.1 - u.1) - s| ≤ ζ_D * |s|` and
     `|u'.2 - u.2| ≤ ζ_D * |s|` (hence `|u'.2 - u.2| ≤ 2 * ζ_D * |u'.1 - u.1|`), where
     `s = d_P * exp B * (y_P' - y_P)` satisfies `|s| ≤ 3 * d_tile`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. `R15` Tile, Row Label, and Fine `P`-Cell Definitions & Measurability -/

/-- Dyadic tile mesh `d_tile = 2^{-⌈a₀ D_band / log 2⌉}` (`R15` L66 & `R15.unique_dyadic_offset_depth`). -/
def r15TileScale (a₀ D_band : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(Nat.ceil (a₀ * D_band / Real.log 2) : ℤ))

lemma r15TileScale_pos (a₀ D_band : ℝ) : 0 < r15TileScale a₀ D_band := by
  unfold r15TileScale; positivity

lemma r15TileScale_bounds {a₀ D_band : ℝ} (ha₀ : 0 ≤ a₀) (hDb : 0 ≤ D_band) :
    Real.exp (-a₀ * D_band) / 2 < r15TileScale a₀ D_band ∧
    r15TileScale a₀ D_band ≤ Real.exp (-a₀ * D_band) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set k : ℕ := Nat.ceil (a₀ * D_band / Real.log 2)
  have hk_ge : a₀ * D_band / Real.log 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < a₀ * D_band / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg ha₀ hDb) hlog2_pos.le)
  have hd_eq : r15TileScale a₀ D_band = Real.exp (-(k : ℝ) * Real.log 2) := by
    have hpos : 0 < r15TileScale a₀ D_band := r15TileScale_pos a₀ D_band
    rw [← Real.exp_log hpos]; unfold r15TileScale; rw [Real.log_zpow]; congr 1; push_cast; ring
  have hk_mul_ge : a₀ * D_band ≤ (k : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hk_ge
  have hk_mul_lt : (k : ℝ) * Real.log 2 < a₀ * D_band + Real.log 2 := by
    have h := mul_lt_mul_of_pos_right hk_lt hlog2_pos
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h; exact h
  rw [hd_eq]
  refine ⟨?_, Real.exp_le_exp.mpr (by linarith)⟩
  have h2 : Real.exp (-a₀ * D_band) / 2 = Real.exp (-a₀ * D_band - Real.log 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), div_eq_mul_inv]
  rw [h2]; exact Real.exp_lt_exp.mpr (by linarith)

/-- Physical valley coordinates `(phaseLift k_s (x.1 0), energy (x.1 0))` in `ℝ × ℝ`. -/
def r15ValleyPhysCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s : ℝ) (x : LiftState Torus) : ℝ × ℝ :=
  (F.phaseLift k_s (x.1 0), (F.sec k_s).energy (x.1 0))

lemma measurable_r15ValleyPhysCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s : ℝ) :
    Measurable (r15ValleyPhysCoord F k_s) := by
  have hm0 : Measurable fun x : LiftState Torus => x.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
  exact ((F.measurable_phaseLift k_s).comp hm0).prodMk ((F.sec k_s).measurable_energy.comp hm0)

/-- Unscaled rounded-frame `U⁻¹`-coordinates of the valley point `x.1 0`. -/
def r15ValleyUCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : ℝ × ℝ :=
  matApp (r15TagUInv β D_band θ) (r15ValleyPhysCoord F k_s x)

lemma measurable_r15ValleyUCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β D_band : ℝ) (θ : R15Tag) :
    Measurable (r15ValleyUCoord F k_s β D_band θ) := by
  have hm := measurable_r15ValleyPhysCoord F k_s
  unfold r15ValleyUCoord matApp
  exact ((measurable_const.mul hm.fst).add (measurable_const.mul hm.snd)).prodMk
    ((measurable_const.mul hm.fst).add (measurable_const.mul hm.snd))

/-- Tile index `T ∈ ℤ × ℤ` of mesh `d_tile = r15TileScale a₀ D_band` in `U⁻¹`-coordinates. -/
def r15TileIdx {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : ℤ × ℤ :=
  let u := r15ValleyUCoord F k_s β D_band θ x
  let d_tile := r15TileScale a₀ D_band
  (Int.floor (u.1 / d_tile), Int.floor (u.2 / d_tile))

lemma measurable_r15TileIdx {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag) :
    Measurable (r15TileIdx F k_s β a₀ D_band θ) := by
  have hm := measurable_r15ValleyUCoord F k_s β D_band θ
  exact (Int.measurable_floor.comp (hm.fst.div_const _)).prodMk
    (Int.measurable_floor.comp (hm.snd.div_const _))

/-- Tile-rescaled `[0, 1)²` coordinate `(u / d_tile - T)` inside tile `T`. -/
def r15TileUnitCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : ℝ × ℝ :=
  let u := r15ValleyUCoord F k_s β D_band θ x
  let d_tile := r15TileScale a₀ D_band
  let T := r15TileIdx F k_s β a₀ D_band θ x
  (u.1 / d_tile - (T.1 : ℝ), u.2 / d_tile - (T.2 : ℝ))

lemma measurable_r15TileUnitCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag) :
    Measurable (r15TileUnitCoord F k_s β a₀ D_band θ) := by
  have hmu := measurable_r15ValleyUCoord F k_s β D_band θ
  have hmT := measurable_r15TileIdx F k_s β a₀ D_band θ
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  exact ((hmu.fst.div_const _).sub (hcast.comp hmT.fst)).prodMk
    ((hmu.snd.div_const _).sub (hcast.comp hmT.snd))

lemma r15TileUnitCoord_mem {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) :
    r15TileUnitCoord F k_s β a₀ D_band θ x ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
  dsimp only [r15TileUnitCoord, r15TileIdx, mem_prod, mem_Ico]
  exact ⟨⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩,
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩⟩

/-- Exact higher-peak row label `R = (j, (dyadicFloor n_{P,0} y_P, w_P))` (`R15` L22–26, L107).
Directly matches the conditioning pair `(dyadicFloor n₀ p.1, p.2)` of `axisSubLaw` at fixed `j`. -/
abbrev R15RowLabel := ℕ × (ℤ × ℝ)

/-- Exact row label map at fixed `(a₀, D_band, θ)`. -/
def r15RowLabelOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : R15RowLabel :=
  let P := valleyPDate (SL.H x) x.2.2
  let j := Nat.floor (SL.H x P / (D_band / 8))
  let p := signedAxisCoord F k_s θ.s_P (x.1 P)
  (j, (dyadicFloor (θ.nP0 a₀ D_band j) p.1, p.2))

/-- Fine higher-peak `P`-cell index `F_P = dyadicFloor n_{P,1} y_P : ℤ` (`R15` L24 & L163). -/
def r15FinePCellOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : ℤ :=
  let P := valleyPDate (SL.H x) x.2.2
  let j := Nat.floor (SL.H x P / (D_band / 8))
  let p := signedAxisCoord F k_s θ.s_P (x.1 P)
  dyadicFloor (θ.nP1 D_band j) p.1

private lemma measurable_dyn_eval_row {α : Type*} [MeasurableSpace α]
    {g : ℤ → LiftState Torus → α} (hg : ∀ t, Measurable (g t))
    {f : LiftState Torus → ℤ} (hf : Measurable f) :
    Measurable fun x => g (f x) x := by
  intro S hS
  have heq : (fun x => g (f x) x) ⁻¹' S = ⋃ t : ℤ, (f ⁻¹' {t}) ∩ (g t ⁻¹' S) := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨f x, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩
  rw [heq]; exact MeasurableSet.iUnion fun t => (hf (measurableSet_singleton t)).inter (hg t hS)

private lemma measurable_dyn_nat_eval {α : Type*} [MeasurableSpace α]
    {g : ℕ → LiftState Torus → α} (hg : ∀ j, Measurable (g j))
    {f : LiftState Torus → ℕ} (hf : Measurable f) :
    Measurable fun x => g (f x) x := by
  intro S hS
  have heq : (fun x => g (f x) x) ⁻¹' S = ⋃ j : ℕ, (f ⁻¹' {j}) ∩ (g j ⁻¹' S) := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨f x, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
  rw [heq]; exact MeasurableSet.iUnion fun j => (hf (measurableSet_singleton j)).inter (hg j hS)

lemma measurable_r15RowLabelOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (a₀ D_band : ℝ) (θ : R15Tag) :
    Measurable (r15RowLabelOf SL a₀ D_band θ) := by
  have hm_P : Measurable fun x : LiftState Torus => valleyPDate (SL.H x) x.2.2 := measurable_valleyPDate SL
  have hm_B : Measurable fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2) :=
    measurable_dyn_eval_row (fun t => SL.measurable_H t) hm_P
  have hm_j : Measurable fun x : LiftState Torus => Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8)) :=
    Nat.measurable_floor.comp (hm_B.div_const _)
  have hm_p : Measurable fun x : LiftState Torus => signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2)) :=
    measurable_dyn_eval_row (fun t => (measurable_signedAxisCoord F k_s θ.s_P).comp
      ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst)) hm_P
  have hm_c : Measurable fun x : LiftState Torus =>
      dyadicFloor (θ.nP0 a₀ D_band (Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8))))
        (signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))).1 :=
    measurable_dyn_nat_eval (fun j => (measurable_dyadicFloor (θ.nP0 a₀ D_band j)).comp hm_p.fst) hm_j
  exact hm_j.prodMk (hm_c.prodMk hm_p.snd)

lemma measurable_r15FinePCellOf {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (D_band : ℝ) (θ : R15Tag) :
    Measurable (r15FinePCellOf SL D_band θ) := by
  have hm_P : Measurable fun x : LiftState Torus => valleyPDate (SL.H x) x.2.2 := measurable_valleyPDate SL
  have hm_B : Measurable fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2) :=
    measurable_dyn_eval_row (fun t => SL.measurable_H t) hm_P
  have hm_j : Measurable fun x : LiftState Torus => Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8)) :=
    Nat.measurable_floor.comp (hm_B.div_const _)
  have hm_p : Measurable fun x : LiftState Torus => signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2)) :=
    measurable_dyn_eval_row (fun t => (measurable_signedAxisCoord F k_s θ.s_P).comp
      ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst)) hm_P
  exact measurable_dyn_nat_eval (fun j => (measurable_dyadicFloor (θ.nP1 D_band j)).comp hm_p.fst) hm_j

/-! ## 2. Uniform Slope Bound, Depth Threshold & Interval Distance Helper -/

/-- Uniform row & column slope error bound `ζ_D → 0` as `D_band → ∞`. -/
def r15SlopeBound (β a_ref D_band : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * r15LD β D_band) +
    Real.exp (-armPropEps ((2 - (1 + 1 / a_ref)) / 4) * (D_band / 512)) +
    Real.exp (-(1 / 2000 : ℝ) * D_band)

lemma r15SlopeBound_pos (β a_ref D_band : ℝ) : 0 < r15SlopeBound β a_ref D_band := by
  unfold r15SlopeBound; positivity

/-- Explicit stage-independent dyadic-band threshold for `R15` row lock & fiber bounds. -/
def r15RowDepthThresh (C_B C_T d_shape a_ref : ℝ) (L_cut : ℕ) : ℝ :=
  let lam₀ : ℝ := 1 + 1 / a_ref
  let γ : ℝ := (2 - lam₀) / 4
  let ε : ℝ := armPropEps γ
  max (max (max (r15FrameDepthThresh C_B C_T d_shape)
        (512 * refArmDepthThresh C_B C_T d_shape a_ref L_cut))
      (max (polyExpThresh (4 * C_T) C_T γ + 32 * (C_B * (2 / γ + 2)) ^ 2 + 100)
        (polyExpThresh (12 * C_T) C_T (ε / 2048))))
    (max ((4096 / ε) ^ 2) (10240 / ε))

/-- If every index `i` between `a` and `b` in `[0, j]` satisfies `min i (j - i) ≤ R`,
then `|(a : ℤ) - (b : ℤ)| ≤ 2 * R + 1`. -/
private lemma abs_sub_le_two_mul_add_one_of_min_seg {a b j : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (ha : a ≤ j) (hb : b ≤ j)
    (hmin : ∀ i : ℕ, min a b ≤ i → i ≤ max a b → ((min i (j - i) : ℕ) : ℝ) ≤ R) :
    |((a : ℤ) - (b : ℤ) : ℝ)| ≤ 2 * R + 1 := by
  have hab : |((a : ℤ) - (b : ℤ) : ℝ)| = ((max a b - min a b : ℕ) : ℝ) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
    · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]
      exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
  rw [hab]
  by_cases h1 : max a b ≤ j / 2
  · have hm := hmin (max a b) min_le_max le_rfl
    rw [min_eq_left (by omega : max a b ≤ j - max a b)] at hm
    have hle : ((max a b - min a b : ℕ) : ℝ) ≤ ((max a b : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith
  · by_cases h2 : j / 2 ≤ min a b
    · have hm := hmin (min a b) le_rfl min_le_max
      have hmi : j - min a b ≤ min (min a b) (j - min a b) + 1 := by omega
      have hle1 : ((max a b - min a b : ℕ) : ℝ) ≤ ((j - min a b : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right (max_le ha hb) _
      have hle2 : ((j - min a b : ℕ) : ℝ) ≤ ((min (min a b) (j - min a b) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hmi
      linarith
    · push Not at h1 h2
      have hm := hmin (j / 2) h2.le h1.le
      rw [min_eq_left (by omega : j / 2 ≤ j - j / 2)] at hm
      have hle1 : ((max a b - min a b : ℕ) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (Nat.sub_le _ _).trans (max_le ha hb)
      have hle2 : (j : ℝ) ≤ 2 * (j / 2 : ℕ) + 1 := by exact_mod_cast (show j ≤ 2 * (j / 2) + 1 by omega)
      linarith

/-- Helper: `1D` MVT for `f : ℝ → ℝ` on `[min 0 s, max 0 s]`. -/
private lemma abs_sub_zero_le_of_deriv_le {f : ℝ → ℝ} {s M : ℝ}
    (hf : ∀ t : ℝ, |t| ≤ |s| → HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ M) :
    |f s - f 0| ≤ M * |s| := by
  have hsub : ∀ t ∈ Icc (min 0 s) (max 0 s), |t| ≤ |s| := fun t ht => by
    rcases le_total 0 s with hs | hs
    · rw [min_eq_left hs, max_eq_right hs] at ht
      rw [abs_of_nonneg ht.1, abs_of_nonneg hs]; exact ht.2
    · rw [min_eq_right hs, max_eq_left hs] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos hs]; linarith [ht.1]
  have hmvt := (convex_Icc (min 0 s) (max 0 s)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hf t (hsub t ht)).1.differentiableAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using (hf t (hsub t ht)).2)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simpa [Real.norm_eq_abs] using hmvt

/-- Orbit consistency and unit direction vector for any `x ∈ R15ValleySelection`. -/
private lemma r15Sel_orb_and_unit {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} {B_torus GoodDisk : Set Torus} {C_B C₃ C₄ : ℝ} {m₀ : ℕ}
    {a_ref d_shape ρ β : ℝ} {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) :
    (∀ i : ℤ, x.1 i ∈ F.goodCarrier k_s ∧ x.1 (i + 1) = (F.sec k_s).returnMap (x.1 i)) ∧
    (∀ t : ℤ, normSq2 (x.2.1 t) = 1) := by
  have hcons := isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  refine ⟨fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩, fun t => ?_⟩
  have hsq := congrArg (· ^ 2) (hcons.2 t).2.2.2.2.1
  rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq

/-- Common-row higher-peak height difference and `s`-parameter bound (`R15` L107–110). -/
private lemma r15_row_height_and_s_bounds {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (_hD : 1 ≤ D) {B_torus GoodDisk : Set Torus} {C_B C₃ C₄ : ℝ} {m₀ : ℕ}
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha₀ : 1 / 128 ≤ a₀) (hDb100 : 100 ≤ D_band)
    {θ : R15Tag} {x x' : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (_hx' : x' ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDbx : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band)
    (hDbx' : dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_band)
    (hθx : r15TagOf SL β x = θ) (hθx' : r15TagOf SL β x' = θ)
    (hRx : r15RowLabelOf SL a₀ D_band θ x = r15RowLabelOf SL a₀ D_band θ x') :
    let P := valleyPDate (SL.H x) x.2.2
    let P' := valleyPDate (SL.H x') x'.2.2
    let B := SL.H x P
    let B' := SL.H x' P'
    let v_P := unitSectorAxis θ.s_P
    let d_P := det2 (x.2.1 P) v_P
    let y_P := (signedAxisCoord F k_s θ.s_P (x.1 P)).1
    let y_P' := (signedAxisCoord F k_s θ.s_P (x'.1 P')).1
    let s := d_P * Real.exp B * (y_P' - y_P)
    |B' - B| ≤ 1 / D_band ∧
    1 / Real.sqrt 2 ≤ d_P ∧ d_P ≤ 1 ∧
    |s| ≤ 3 * r15TileScale a₀ D_band ∧
    (F.sec k_s).sheet (x'.1 P') = (F.sec k_s).sheet (x.1 P) ∧
    (F.sec k_s).energy (x'.1 P') - (F.sec k_s).energy (x.1 P) = (s • ((Real.exp (-B) / d_P) • v_P)).2 ∧
    F.phaseLift k_s (x'.1 P') - F.phaseLift k_s (x.1 P) = (s • ((Real.exp (-B) / d_P) • v_P)).1 := by
  intro P P' B B' v_P d_P y_P y_P' s
  have hDb_pos : 0 < D_band := by linarith
  have ha₀_nn : 0 ≤ a₀ := by linarith
  have hsP_eq : signedPeakSector (x.2.1 P) = θ.s_P := by rw [← hθx]; rfl
  have hshP_eq : (F.sec k_s).sheet (x'.1 P') = (F.sec k_s).sheet (x.1 P) := by
    have h1 : (r15TagOf SL β x).sh_P = θ.sh_P := congrArg R15Tag.sh_P hθx
    have h2 : (r15TagOf SL β x').sh_P = θ.sh_P := congrArg R15Tag.sh_P hθx'
    exact h2.trans h1.symm
  have heP_unit : normSq2 (x.2.1 P) = 1 := (r15Sel_orb_and_unit hx).2 P
  have hsec := signedPeakSector_spec heP_unit
  rw [hsP_eq] at hsec
  have hdP_lo : 1 / Real.sqrt 2 ≤ d_P := hsec.2.1
  have hdP_le1 : d_P ≤ 1 := by
    have hcs : d_P ^ 2 ≤ normSq2 (x.2.1 P) * normSq2 v_P := by
      dsimp only [d_P, det2, normSq2]
      nlinarith [sq_nonneg ((x.2.1 P).1 * v_P.1 + (x.2.1 P).2 * v_P.2)]
    have hvsq : normSq2 v_P = 1 := by
      have h1 := hsec.1; unfold norm2 at h1
      rw [← Real.sq_sqrt (show 0 ≤ normSq2 v_P by unfold normSq2; positivity), h1, one_pow]
    rw [heP_unit, hvsq, mul_one] at hcs
    nlinarith [sq_nonneg (d_P - 1)]
  -- Height bin match `|B - BHatP| ≤ 1 / D_band`, `|B' - BHatP| ≤ 1 / D_band`, `|B' - B| ≤ 1 / D_band`
  set j : ℕ := Nat.floor (B / (D_band / 8))
  have hj_eq : j = Nat.floor (B' / (D_band / 8)) := congrArg Prod.fst hRx
  have ha_x : Int.floor ((B - (j : ℝ) * (D_band / 8)) * D_band) = θ.a_bin := by
    have h1 := congrArg R15Tag.a_bin hθx; dsimp only [r15TagOf] at h1; rwa [hDbx] at h1
  have ha_x' : Int.floor ((B' - (j : ℝ) * (D_band / 8)) * D_band) = θ.a_bin := by
    have h1 := congrArg R15Tag.a_bin hθx'; dsimp only [r15TagOf] at h1; rw [hDbx'] at h1; rwa [← hj_eq] at h1
  have hB_in : ∀ (v : ℝ), Int.floor ((v - (j : ℝ) * (D_band / 8)) * D_band) = θ.a_bin →
      θ.BHatP D_band j ≤ v ∧ v < θ.BHatP D_band j + 1 / D_band := fun v hv => by
    unfold R15Tag.BHatP R15Tag.aHat
    have h1 := (div_le_iff₀ hDb_pos).mpr (hv ▸ Int.floor_le ((v - (j : ℝ) * (D_band / 8)) * D_band))
    have h2 := (lt_div_iff₀ hDb_pos).mpr (hv ▸ Int.lt_floor_add_one ((v - (j : ℝ) * (D_band / 8)) * D_band))
    rw [add_div] at h2; exact ⟨by linarith, by linarith⟩
  have hBx := hB_in B ha_x; have hBx' := hB_in B' ha_x'
  have hB_hi : B < θ.BHatP D_band j + 1 / D_band := hBx.2
  have hBB' : |B' - B| ≤ 1 / D_band := abs_le.mpr ⟨by linarith [hBx.2, hBx'.1], by linarith [hBx'.2, hBx.1]⟩
  -- Common cell & transverse coordinate at `P`
  have hc_eq : dyadicFloor (θ.nP0 a₀ D_band j) y_P = dyadicFloor (θ.nP0 a₀ D_band j) y_P' := by
    have h1 := congrArg (fun r => r.2.1) hRx
    dsimp only [r15RowLabelOf] at h1; rwa [← hj_eq] at h1
  have hw_eq : sheetTransCoord F k_s θ.s_P (x'.1 P') = sheetTransCoord F k_s θ.s_P (x.1 P) :=
    (congrArg (fun r => r.2.2) hRx).symm
  have hy_diff : |y_P' - y_P| ≤ ((2 : ℝ) ^ (θ.nP0 a₀ D_band j))⁻¹ := by
    set n0 := θ.nP0 a₀ D_band j
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n0 := by positivity
    have h1 := Int.floor_le ((2 : ℝ) ^ n0 * y_P)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n0 * y_P)
    have h3 := Int.floor_le ((2 : ℝ) ^ n0 * y_P')
    have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ n0 * y_P')
    change ⌊(2 : ℝ) ^ n0 * y_P⌋ = ⌊(2 : ℝ) ^ n0 * y_P'⌋ at hc_eq
    rw [← hc_eq] at h3 h4
    have hab : |(2 : ℝ) ^ n0 * (y_P' - y_P)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos h2pos] at hab
    calc |y_P' - y_P| = ((2 : ℝ) ^ n0)⁻¹ * ((2 : ℝ) ^ n0 * |y_P' - y_P|) := by field_simp [h2pos.ne']
      _ ≤ ((2 : ℝ) ^ n0)⁻¹ * 1 := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = ((2 : ℝ) ^ n0)⁻¹ := mul_one _
  have h2inv_le : ((2 : ℝ) ^ (θ.nP0 a₀ D_band j))⁻¹ ≤ Real.exp (-(θ.BHatP D_band j + a₀ * D_band)) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hce : (θ.BHatP D_band j + a₀ * D_band) / Real.log 2 ≤ (θ.nP0 a₀ D_band j : ℝ) := Nat.le_ceil _
    have hmul : θ.BHatP D_band j + a₀ * D_band ≤ (θ.nP0 a₀ D_band j : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hce
    have heq : ((2 : ℝ) ^ (θ.nP0 a₀ D_band j))⁻¹ = Real.exp (-(θ.nP0 a₀ D_band j : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (θ.nP0 a₀ D_band j))⁻¹),
        Real.log_inv, Real.log_pow]; congr 1; ring
    rw [heq]; exact Real.exp_le_exp.mpr (by linarith)
  have hs_bd : |s| ≤ 3 * r15TileScale a₀ D_band := by
    have hdP_pos : 0 < d_P := lt_of_lt_of_le (by positivity) hdP_lo
    have he100 : Real.exp (1 / D_band) ≤ 3 / 2 := by
      have h1 : 1 / D_band ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hDb100
      have h2 := Real.exp_bound (x := (1 / 100 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      have h3 : Real.exp (1 / 100 : ℝ) ≤ 3 / 2 := by linarith [(abs_le.mp h2).2]
      exact (Real.exp_le_exp.mpr h1).trans h3
    have hdt_lo := (r15TileScale_bounds ha₀_nn hDb_pos.le).1
    dsimp only [s]
    rw [abs_mul, abs_mul, abs_of_pos hdP_pos, abs_of_pos (Real.exp_pos _)]
    calc d_P * Real.exp B * |y_P' - y_P|
        ≤ 1 * Real.exp (θ.BHatP D_band j + 1 / D_band) * Real.exp (-(θ.BHatP D_band j + a₀ * D_band)) :=
          mul_le_mul (mul_le_mul hdP_le1 (Real.exp_le_exp.mpr hB_hi.le) (Real.exp_pos _).le zero_le_one)
            (hy_diff.trans h2inv_le) (abs_nonneg _) (by positivity)
      _ = Real.exp (1 / D_band) * Real.exp (-a₀ * D_band) := by
          rw [one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (3 / 2) * Real.exp (-a₀ * D_band) := mul_le_mul_of_nonneg_right he100 (Real.exp_pos _).le
      _ ≤ 3 * r15TileScale a₀ D_band := by linarith
  have hdisp := signedAxisCoord_displacement θ.s_P hw_eq
  have hvec_eq : (y_P' - y_P) • v_P = s • ((Real.exp (-B) / d_P) • v_P) := by
    rw [smul_smul]; congr 1
    have hdP_ne : d_P ≠ 0 := (lt_of_lt_of_le (by positivity) hdP_lo).ne'
    have hex : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [s]; rw [div_eq_mul_inv]
    calc y_P' - y_P = (d_P * d_P⁻¹) * (Real.exp B * Real.exp (-B)) * (y_P' - y_P) := by
          rw [mul_inv_cancel₀ hdP_ne, hex]; ring
      _ = d_P * Real.exp B * (y_P' - y_P) * (Real.exp (-B) * d_P⁻¹) := by ring
  rw [hvec_eq] at hdisp
  exact ⟨hBB', hdP_lo, hdP_le1, hs_bd, hshP_eq, congrArg Prod.snd hdisp, congrArg Prod.fst hdisp⟩

/-! ## 3. Exact Row `P`-Date Lock (`R15` L111–120) -/

/-- **Exact Row `P`-Date Lock (`R15` L111–120)**: any two entries in `R15ValleySelection`
sharing `(D_band, θ, R)` have identical higher-peak date `P' = P`. -/
theorem r15_row_P_date_lock {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)) (ha₀ : 1 / 128 ≤ a₀)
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
    (hDb_big : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    {θ : R15Tag} {x₁ x₂ : LiftState Torus}
    (hx₁ : x₁ ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hx₂ : x₂ ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDb1 : dyadicBand (valleySmallerRise (SL.H x₁) x₁.2.2).toReal = D_band)
    (hDb2 : dyadicBand (valleySmallerRise (SL.H x₂) x₂.2.2).toReal = D_band)
    (hθ1 : r15TagOf SL β x₁ = θ) (hθ2 : r15TagOf SL β x₂ = θ)
    (hR12 : r15RowLabelOf SL a₀ D_band θ x₁ = r15RowLabelOf SL a₀ D_band θ x₂) :
    valleyPDate (SL.H x₂) x₂.2.2 = valleyPDate (SL.H x₁) x₁.2.2 := by
  -- Helper proving `P' = P` under `P.natAbs ≤ P'.natAbs`
  have haux : ∀ {x x' : LiftState Torus},
      x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β →
      x' ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β →
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band →
      dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_band →
      r15TagOf SL β x = θ → r15TagOf SL β x' = θ →
      r15RowLabelOf SL a₀ D_band θ x = r15RowLabelOf SL a₀ D_band θ x' →
      (valleyPDate (SL.H x) x.2.2).natAbs ≤ (valleyPDate (SL.H x') x'.2.2).natAbs →
      valleyPDate (SL.H x') x'.2.2 = valleyPDate (SL.H x) x.2.2 := fun {x x'} hx hx' hDbx hDbx' hθx hθx' hRx hle => by
    set lam₀ : ℝ := 1 + 1 / a_ref; set γ : ℝ := (2 - lam₀) / 4; set ε : ℝ := armPropEps γ
    have hlam₀_lt2 : lam₀ < 2 := by dsimp only [lam₀]; have : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha; linarith
    have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
    have hγ_le_q : γ ≤ 1 / 4 := by dsimp only [γ, lam₀]; have : 0 < 1 / a_ref := div_pos one_pos (by linarith); linarith
    have hε_pos : 0 < ε := by dsimp only [ε, armPropEps]; positivity
    have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_big
    have hDb_win : max (blockWinThreshold C_B) (d_shape + 10) ≤ D_band := ((le_max_left _ _).trans (le_max_left _ _)).trans hDb_frame
    have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
    have hDb_ref : 512 * refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_big
    have hDb_poly_m : polyExpThresh (4 * C_T) C_T γ + 32 * (C_B * (2 / γ + 2)) ^ 2 + 100 ≤ D_band := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hDb_big
    have hDb_eps : 10240 / ε ≤ D_band := ((le_max_right _ _).trans (le_max_right _ _)).trans hDb_big
    have hDb_pos : 0 < D_band := by linarith only [hDb12]
    have hDb100 : 100 ≤ D_band := by linarith only [hDb12]
    have hds_le_Db : d_shape + 10 ≤ D_band := (le_max_right _ _).trans hDb_win
    set dir := valleyPDir (SL.H x) x.2.2; have hdir : dir = -1 ∨ dir = 1 := valleyPDir_eq_neg_one_or_one _ _
    have hdir' : valleyPDir (SL.H x') x'.2.2 = dir := by
      have h3 := (congrArg R15Tag.pOnLeft hθx').trans (congrArg R15Tag.pOnLeft hθx).symm
      rcases valleyPDir_eq_neg_one_or_one (SL.H x') x'.2.2 with hp' | hp' <;>
        rcases hdir with hp | hp <;> simp [r15TagOf, dir, hp, hp'] at h3 ⊢
    set P := valleyPDate (SL.H x) x.2.2; set P' := valleyPDate (SL.H x') x'.2.2
    have hP_eq : P = sidePeakDate (SL.H x) x.2.2 dir := rfl
    have hP'_eq : P' = sidePeakDate (SL.H x') x'.2.2 dir := by dsimp only [P', valleyPDate]; rw [hdir']
    set B := SL.H x P; set B' := SL.H x' P'; set v_P := unitSectorAxis θ.s_P; set d_P := det2 (x.2.1 P) v_P
    set y_P := (signedAxisCoord F k_s θ.s_P (x.1 P)).1; set y_P' := (signedAxisCoord F k_s θ.s_P (x'.1 P')).1
    set s := d_P * Real.exp B * (y_P' - y_P)
    have hrow := r15_row_height_and_s_bounds hD ha₀ hDb100 hx hx' hDbx hDbx' hθx hθx' hRx
    dsimp only at hrow; obtain ⟨hBB', hdP_lo, _, hs_bd, hshP, henP, hphP⟩ := hrow
    set x₀ : ℝ := ρ * D_band
    have hx₀_big : refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤ ρ * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal := by
      rw [hDbx]; exact (show refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤ (1 / 512 : ℝ) * D_band by linarith only [hDb_ref]).trans (mul_le_mul_of_nonneg_right hρ.1 hDb_pos.le)
    have hs_le_exp : |s| ≤ Real.exp (-x₀) := by
      have hdt := (r15TileScale_bounds (by linarith : 0 ≤ a₀) hDb_pos.le).2
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
      calc |s| ≤ 3 * r15TileScale a₀ D_band := hs_bd
        _ ≤ Real.exp 2 * Real.exp (-a₀ * D_band) := mul_le_mul h3 hdt (r15TileScale_pos _ _).le (Real.exp_pos _).le
        _ = Real.exp (2 - a₀ * D_band) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-x₀) := Real.exp_le_exp.mpr (by
            have hx₀_hi : x₀ ≤ (1 / 384 : ℝ) * D_band := mul_le_mul_of_nonneg_right hρ.2 hDb_pos.le
            have ha₀_lo : (1 / 128 : ℝ) * D_band ≤ a₀ * D_band := mul_le_mul_of_nonneg_right ha₀ hDb_pos.le
            linarith only [hx₀_hi, ha₀_lo, hDb12])
    have hv_norm : norm2 v_P ≤ 1 := (norm2_unitSectorAxis θ.s_P).le
    have harm := r15_ref_arm_curve_and_vel_bound hD hB0 hB_step hB_avoid hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all
      hx hdir hv_norm (by rwa [← hP_eq]) hx₀_big
    dsimp only at harm
    rw [hDbx, ← hP_eq] at harm
    obtain ⟨Φ_arm, _, _, _, _, hvel, hmatch⟩ := harm
    have hcons' : IsConsistentSectionOrbit F k_s (lowerPairMap SL (x', x₀)).1.1
        (SL.H (lowerPairMap SL (x', x₀)).1) (lowerPairMap SL (x', x₀)).1.2.1 := by
      have hBGP' := hx'.1.2.2.2.2.2.2.1.2.2.2.2.1
      rw [hDbx'] at hBGP'
      by_contra hnc; exact hBGP'.2.1 (subset_toMeasurable SL.ν _ hnc)
    let l'_ref := firstDropSide (SL.H x') (-1) x₀
    have horb'_all := (r15Sel_orb_and_unit hx').1
    let orb' : ℤ → Torus := fun i => x'.1 (i + (P' - P))
    have hm_orb' := hmatch (orb' := orb') (s := s) hs_le_exp
      (fun i => by dsimp only [orb']; rw [show i + 1 + (P' - P) = (i + (P' - P)) + 1 by omega]; exact horb'_all _)
      (by dsimp only [orb']; exact hx'.2.1 _)
      (by dsimp only [orb']; rw [show P + (P' - P) = P' by omega]; exact hshP)
      (by dsimp only [orb']; rw [show P + (P' - P) = P' by omega]; exact henP)
      ⟨0, by dsimp only [orb']; rw [show P + (P' - P) = P' by omega]; simpa using hphP⟩
    -- Lower bound `1 / 2 ≤ norm2 (deriv Z_z_re s)`
    have hWQ := r15Tag_W_and_Q_bounds hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all hx (hDbx.symm ▸ hDb_win)
    dsimp only at hWQ
    have hWP_ge1 : 1 ≤ norm2 (matApp (transferMat (F.sec k_s).returnDeriv x.1 P 0) ((Real.exp (-B) / d_P) • v_P)) := by
      have hhf := heightFrameVec_eq_signedPeakSector SL (J := P) (i := 0) ((r15Sel_orb_and_unit hx).2 P)
      dsimp only at hhf
      have hsP : signedPeakSector (x.2.1 P) = θ.s_P := by rw [← hθx]; rfl
      rw [hsP] at hhf; rw [← hhf]; exact hWQ.1.1
    have hvel_s := (hvel s hs_le_exp).2
    have hexp_half : Real.exp (-2 * ε * x₀) ≤ 1 / 2 := by
      have hx₀_lo : D_band / 512 ≤ x₀ := by
        have := mul_le_mul_of_nonneg_right hρ.1 hDb_pos.le; dsimp only [x₀]; linarith
      have hge1 : 1 ≤ 2 * ε * x₀ := by
        have h1 : 10240 ≤ D_band * ε := (div_le_iff₀ hε_pos).mp hDb_eps
        have h2 : ε * (D_band / 512) ≤ ε * x₀ := mul_le_mul_of_nonneg_left hx₀_lo hε_pos.le
        nlinarith only [h1, h2]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc Real.exp (-2 * ε * x₀) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos h2e
    have hnorm_half : (1 / 2 : ℝ) ≤ norm2 (matApp (transferMat (F.sec k_s).returnDeriv orb' P 0) ((Real.exp (-B) / d_P) • v_P)) := by
      rw [hm_orb'.2]
      set Z' := deriv (fun s : ℝ => ((Φ_arm 0 ((Real.exp x₀ * s : ℝ) : ℂ)).1.re,
        (Φ_arm 0 ((Real.exp x₀ * s : ℝ) : ℂ)).2.re)) s
      set WP := matApp (transferMat (F.sec k_s).returnDeriv x.1 P 0) ((Real.exp (-B) / d_P) • v_P)
      have htri : norm2 WP ≤ norm2 Z' + norm2 (Z' - WP) := by
        have hrew : WP = Z' + -(Z' - WP) := by abel
        conv_lhs => rw [hrew]
        exact (norm2_add_le _ _).trans_eq (by rw [norm2_neg'])
      linarith only [htri, hWP_ge1, hvel_s, hexp_half]
    -- Translate `transferMat orb' P 0` into `x'`'s reference pair `p'_ref = lowerPairMap SL (x', x₀)`
    have hsh' := r15Valley_ref_shape hD ha hd_nn hd_le hρ hx'
    dsimp only at hsh'
    rw [hDbx'] at hsh'
    have hdir_sh' := hsh'.2.2.2.2 dir hdir
    rw [← hP'_eq] at hdir_sh'
    set p'_ref := lowerPairMap SL (x', x₀)
    set j' : ℕ := pairLag (SL.H p'_ref.1) p'_ref.2
    have hj'_eq : j' = l'_ref + firstDropSide (SL.H x') 1 x₀ := hsh'.2.2.2.1
    set p'_P : ℕ := (P' + (l'_ref : ℤ)).toNat
    have hp'_cast : (p'_P : ℤ) = P' + (l'_ref : ℤ) := hdir_sh'.1
    have hp'_le_j' : p'_P ≤ j' := by rw [hj'_eq]; exact hdir_sh'.2.2.1.le
    have hl'_le_j' : l'_ref ≤ j' := by rw [hj'_eq]; omega
    -- Locate `k_mid := ((P' - P) + l'_ref).toNat` on `inSeg p'_P l'_ref`
    have hP_sign : if dir = -1 then P < 0 else 0 < P := by
      have hsh := r15Valley_ref_shape hD ha hd_nn hd_le hρ hx
      dsimp only at hsh; rw [hDbx] at hsh
      have hd_sh := hsh.2.2.2.2 dir hdir
      rw [← hP_eq] at hd_sh
      have h1 := hd_sh.1; have h2 := hd_sh.2.2.2.1
      rcases hdir with hd | hd <;> simp only [hd, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] at h2 ⊢ <;> omega
    have hP'_sign : if dir = -1 then P' < 0 else 0 < P' := by
      have h1 := hdir_sh'.1; have h2 := hdir_sh'.2.2.2.1
      rcases hdir with hd | hd <;> simp only [hd, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] at h2 ⊢ <;> omega
    set k_mid : ℕ := ((P' - P) + (l'_ref : ℤ)).toNat
    have hk_cast : (k_mid : ℤ) = (P' - P) + (l'_ref : ℤ) := by
      have hge0 : 0 ≤ (P' - P) + (l'_ref : ℤ) := by
        rcases hdir with hd | hd <;> simp only [hd, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] at hP_sign hP'_sign <;> omega
      exact Int.toNat_of_nonneg hge0
    have hk_in : inSeg p'_P l'_ref k_mid := by
      dsimp only [inSeg]
      rcases hdir with hd | hd <;> simp only [hd, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] at hP_sign hP'_sign <;> omega
    have hk_le_j' : k_mid ≤ j' := hk_in.2.trans (max_le hp'_le_j' hl'_le_j')
    have hk_piece : if dir = -1 then 1 ≤ k_mid ∧ k_mid ≤ l'_ref
        else l'_ref ≤ k_mid ∧ k_mid < l'_ref + firstDropSide (SL.H x') 1 x₀ := by
      have h1 := hdir_sh'.2.1; have h2 := hdir_sh'.2.2.1; have h3 := hdir_sh'.2.2.2.1
      dsimp only [inSeg] at hk_in
      rcases hdir with hd | hd <;> simp only [hd, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] at h3 ⊢ <;> omega
    -- Identify `transferMat orb' P 0 = transferMat p'_ref.1.1 p'_P k_mid`
    have htr_eq : transferMat (F.sec k_s).returnDeriv orb' P 0 =
        transferMat (F.sec k_s).returnDeriv p'_ref.1.1 (p'_P : ℤ) (k_mid : ℤ) := by
      have h1 : orb' = fun t => x'.1 ((P' - P) + t) := funext fun t => by dsimp only [orb']; rw [add_comm]
      have h2 : p'_ref.1.1 = fun t => x'.1 (-(l'_ref : ℤ) + t) := funext fun t => by
        change x'.1 (t + -(l'_ref : ℤ)) = _; rw [add_comm]
      rw [h1, transferMat_shift _ x'.1 (P' - P) P 0, h2, transferMat_shift _ x'.1 (-(l'_ref : ℤ)) (p'_P : ℤ) (k_mid : ℤ)]
      congr 1 <;> omega
    -- Choose `m := min_{i ∈ Icc (min p'_P k_mid) (max p'_P k_mid)} Δ'_i`
    let Δ' : ℕ → ℝ := fun i => SL.H p'_ref.1 (i : ℤ) - p'_ref.2
    let I_pk : Finset ℕ := Finset.Icc (min p'_P k_mid) (max p'_P k_mid)
    have hIpk_ne : I_pk.Nonempty := ⟨k_mid, Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩⟩
    obtain ⟨i_m, hi_m_mem, hi_m_min⟩ := I_pk.exists_min_image Δ' hIpk_ne
    set m : ℝ := Δ' i_m
    have hi_m_in_pl : inSeg p'_P l'_ref i_m := by
      have hm_b := Finset.mem_Icc.mp hi_m_mem
      dsimp only [inSeg] at hk_in ⊢; omega
    have hm_ge_x₀ : x₀ ≤ m := hdir_sh'.2.2.2.2.1 i_m hi_m_in_pl
    have hm_nn : 0 ≤ m := le_trans (mul_nonneg (by linarith only [hρ.1]) hDb_pos.le) hm_ge_x₀
    -- Shape bound at `k_mid`: `Δ' k_mid ≤ lam₀ * m + d_shape`
    have hΔk_le : Δ' k_mid ≤ lam₀ * m + d_shape := by
      have hi_in_pk : inSeg p'_P k_mid i_m := Finset.mem_Icc.mp hi_m_mem
      exact hdir_sh'.2.2.2.2.2 k_mid hk_piece i_m hi_in_pk
    -- Apply `htri_all` on `p'_ref` between `p'_P` and `k_mid`
    have hBGP' := hx'.1.2.2.2.2.2.2.1.2.2.2.2.1
    rw [hDbx'] at hBGP'
    have htr_bd := htri_all hcons' hBGP'.2.2.2.2.2.2.2.2.1 hBGP'.2.2.2.2.2.2.2.2.2 hp'_le_j' hk_le_j'
      (m := m) (fun i hi1 hi2 => hi_m_min i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩))
    have hΔp'_eq : Δ' p'_P = B' + x₀ := by
      dsimp only [Δ']
      have h := lowerPairMap_H_sub SL (x', x₀) (p'_P : ℤ)
      rw [show (p'_P : ℤ) - (l'_ref : ℤ) = P' by omega] at h; exact h
    -- Combine `1/2 ≤ norm2 (...) ≤ (C_T / d_P) * (2 + m)^{C_T} * exp (B' - B + x₀ + Δ' k_mid - 2 m)`
    have hhalf_le : (1 / 2 : ℝ) ≤ (2 * C_T) * (2 + m) ^ C_T * Real.exp (1 / D_band + x₀ + d_shape - (2 - lam₀) * m) := by
      have hdP_pos : 0 < d_P := lt_of_lt_of_le (by positivity) hdP_lo
      have hdP_inv : d_P⁻¹ ≤ 2 := by
        have h1 : d_P⁻¹ ≤ Real.sqrt 2 := by
          simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hdP_lo
        have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
        exact h1.trans h2
      have hvec_n : norm2 ((Real.exp (-B) / d_P) • v_P) ≤ 2 * Real.exp (-B) := by
        rw [norm2_smul_eq', abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hdP_pos, norm2_unitSectorAxis, mul_one,
          div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right hdP_inv (Real.exp_pos _).le
      rw [htr_eq] at hnorm_half
      calc (1 / 2 : ℝ)
          ≤ eucOpNorm (transferMat (F.sec k_s).returnDeriv p'_ref.1.1 (p'_P : ℤ) (k_mid : ℤ)) *
              norm2 ((Real.exp (-B) / d_P) • v_P) :=
            hnorm_half.trans (norm2_matApp_le_eucOpNorm _ _)
        _ ≤ (C_T * (2 + |m|) ^ C_T * Real.exp (Δ' p'_P + Δ' k_mid - 2 * m)) * (2 * Real.exp (-B)) :=
            mul_le_mul htr_bd hvec_n (norm2_nonneg' _) (by positivity)
        _ = (2 * C_T) * (2 + m) ^ C_T * Real.exp ((B' - B) + x₀ + Δ' k_mid - 2 * m) := by
            rw [abs_of_nonneg hm_nn, hΔp'_eq]
            have hex : Real.exp (B' + x₀ + Δ' k_mid - 2 * m) * Real.exp (-B) =
                Real.exp ((B' - B) + x₀ + Δ' k_mid - 2 * m) := by rw [← Real.exp_add]; congr 1; ring
            calc C_T * (2 + m) ^ C_T * Real.exp (B' + x₀ + Δ' k_mid - 2 * m) * (2 * Real.exp (-B))
                = 2 * C_T * (2 + m) ^ C_T * (Real.exp (B' + x₀ + Δ' k_mid - 2 * m) * Real.exp (-B)) := by ring
              _ = _ := by rw [hex]
        _ ≤ (2 * C_T) * (2 + m) ^ C_T * Real.exp (1 / D_band + x₀ + d_shape - (2 - lam₀) * m) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have hhi := (abs_le.mp hBB').2; linarith only [hhi, hΔk_le])) (by positivity)
    -- Deduce `m ≤ (1 / γ) * D_band`!
    have hm_le : m ≤ (1 / γ) * D_band := by
      by_cases hm_poly : m ≤ polyExpThresh (4 * C_T) C_T γ
      · have h1 : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ_pos).mpr (by linarith only [hγ_le_q])
        have h2 : polyExpThresh (4 * C_T) C_T γ ≤ D_band := by
          have : 0 ≤ 32 * (C_B * (2 / γ + 2)) ^ 2 := by positivity
          linarith only [hDb_poly_m, this]
        nlinarith only [hm_poly, h1, h2, hDb_pos]
      · push Not at hm_poly
        have hpe := poly_le_exp_of_ge (by positivity : 0 ≤ 4 * C_T) (by linarith only [hCT2]) hγ_pos hm_poly.le
        have h1 : (1 : ℝ) ≤ Real.exp (1 / D_band + x₀ + d_shape - 3 * γ * m) := by
          have hmul : (1 : ℝ) ≤ (4 * C_T) * (2 + m) ^ C_T * Real.exp (1 / D_band + x₀ + d_shape - (2 - lam₀) * m) := by
            linarith only [hhalf_le]
          calc (1 : ℝ) ≤ Real.exp (γ * m) * Real.exp (1 / D_band + x₀ + d_shape - (2 - lam₀) * m) :=
                hmul.trans (mul_le_mul_of_nonneg_right hpe (Real.exp_pos _).le)
            _ = Real.exp (1 / D_band + x₀ + d_shape - 3 * γ * m) := by
                rw [← Real.exp_add]; congr 1; dsimp only [γ]; ring
        have hnn : 0 ≤ 1 / D_band + x₀ + d_shape - 3 * γ * m := Real.one_le_exp_iff.mp h1
        have hx₀_hi : x₀ ≤ D_band / 384 := by
          have := mul_le_mul_of_nonneg_right hρ.2 hDb_pos.le; dsimp only [x₀]; linarith
        have h3γm : 3 * γ * m ≤ 2 * D_band := by
          have h1D : 1 / D_band ≤ 1 := by rw [div_le_one hDb_pos]; linarith only [hDb12]
          linarith only [hnn, h1D, hx₀_hi, hds_le_Db, hDb12]
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ_pos]; linarith only [h3γm, hDb_pos]
    -- Every `i ∈ [min k_mid l'_ref, max k_mid l'_ref]` has `Δ' i ≤ (2 / γ + 1) * D_band`,
    -- hence `min i (j' - i) ≤ (C_B * (2 / γ + 2) * D_band) ^ 2`!
    set R_bd : ℝ := (C_B * (2 / γ + 2) * D_band) ^ 2
    have hR_nn : 0 ≤ R_bd := sq_nonneg _
    have hmin_bd : ∀ i : ℕ, min k_mid l'_ref ≤ i → i ≤ max k_mid l'_ref → ((min i (j' - i) : ℕ) : ℝ) ≤ R_bd := fun i hi1 hi2 => by
      have hi_le_j' : i ≤ j' := hi2.trans (max_le hk_le_j' hl'_le_j')
      have hi_piece : if dir = -1 then 1 ≤ i ∧ i ≤ l'_ref
          else l'_ref ≤ i ∧ i < l'_ref + firstDropSide (SL.H x') 1 x₀ := by
        have h1 := hdir_sh'.2.1; have h2 := hdir_sh'.2.2.1; have h3 := hdir_sh'.2.2.2.1
        dsimp only [inSeg] at hk_in
        rcases hdir with hd | hd <;> simp only [hd, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] at h3 ⊢ <;> omega
      have him_in : inSeg p'_P i i_m := by
        have hm_b := Finset.mem_Icc.mp hi_m_mem
        dsimp only [inSeg] at hk_in ⊢
        rcases hdir with hd | hd <;> simp only [hd, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] at hP_sign hP'_sign <;> omega
      have hΔi_le : Δ' i ≤ (2 / γ + 1) * D_band := by
        have h1 := hdir_sh'.2.2.2.2.2 i hi_piece i_m him_in
        have h2 : lam₀ * m ≤ 2 * ((1 / γ) * D_band) :=
          mul_le_mul hlam₀_lt2.le hm_le hm_nn zero_le_two
        have h3 : 2 * ((1 / γ) * D_band) = (2 / γ) * D_band := by ring
        linarith only [h1, h2, h3, hds_le_Db]
      have hdep := hBGP'.2.2.2.2.2.2.2.2.2 i hi_le_j'
      set r_i : ℝ := ((min i (j' - i) : ℕ) : ℝ)
      have hr_cast : r_i = min (i : ℝ) ((j' : ℝ) - (i : ℝ)) := by
        dsimp only [r_i]; rw [Nat.cast_min, Nat.cast_sub hi_le_j']
      have hdep' : r_i ^ (4 / 5 : ℝ) / C_B - C_B ≤ Δ' i := by rw [hr_cast]; exact hdep
      have hr_nn : 0 ≤ r_i := Nat.cast_nonneg _
      have hr45 : r_i ^ (4 / 5 : ℝ) ≤ C_B * (2 / γ + 2) * D_band := by
        have hCB_pos : 0 < C_B := by linarith only [hCB6]
        have h1 : r_i ^ (4 / 5 : ℝ) ≤ C_B * (Δ' i + C_B) := by
          have := (div_le_iff₀ hCB_pos).mp (show r_i ^ (4 / 5 : ℝ) / C_B ≤ Δ' i + C_B by linarith only [hdep'])
          linarith only [this]
        have hCB_le_Db : C_B ≤ D_band := by
          have h1g : (1 : ℝ) ≤ 2 / γ + 2 := by have : 0 < 2 / γ := div_pos two_pos hγ_pos; linarith
          have hpe_nn : 0 ≤ polyExpThresh (4 * C_T) C_T γ := le_trans (by norm_num) (le_max_left _ _)
          have hcb1 : C_B ≤ C_B * (2 / γ + 2) := by nlinarith only [hCB6, h1g]
          have hsq : C_B ≤ 32 * (C_B * (2 / γ + 2)) ^ 2 := by nlinarith only [hCB6, hcb1]
          linarith only [hDb_poly_m, hpe_nn, hsq]
        have h2 : Δ' i + C_B ≤ (2 / γ + 2) * D_band := by linarith only [hΔi_le, hCB_le_Db]
        calc r_i ^ (4 / 5 : ℝ) ≤ C_B * (Δ' i + C_B) := h1
          _ ≤ C_B * ((2 / γ + 2) * D_band) := mul_le_mul_of_nonneg_left h2 hCB_pos.le
          _ = C_B * (2 / γ + 2) * D_band := by ring
      have hbig_ge1 : 1 ≤ C_B * (2 / γ + 2) * D_band := by
        have h0 : 0 < 2 / γ := div_pos two_pos hγ_pos
        have h1 : 1 ≤ C_B * (2 / γ + 2) := by nlinarith only [hCB6, h0]
        nlinarith only [h1, hDb12]
      calc r_i = (r_i ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
            rw [← Real.rpow_mul hr_nn]; norm_num
        _ ≤ (C_B * (2 / γ + 2) * D_band) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hr_nn _) hr45 (by norm_num)
        _ ≤ (C_B * (2 / γ + 2) * D_band) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbig_ge1 (by norm_num)
        _ = R_bd := by dsimp only [R_bd]; exact Real.rpow_two _
    -- Conclude `|P' - P| < (Nat.floor D_band)^3`, then apply `R15.exact_row_P_date_lock`!
    have hdist_le := abs_sub_le_two_mul_add_one_of_min_seg hR_nn hk_le_j' hl'_le_j' hmin_bd
    have hsub_eq : ((k_mid : ℤ) - (l'_ref : ℤ) : ℝ) = ((P' - P : ℤ) : ℝ) := by
      have : (k_mid : ℤ) - (l'_ref : ℤ) = P' - P := by omega
      exact_mod_cast this
    rw [hsub_eq] at hdist_le
    set D_nat : ℕ := Nat.floor D_band
    have hDnat_ge : D_band / 2 ≤ (D_nat : ℝ) := by
      have h1 := Nat.lt_floor_add_one D_band; linarith only [h1, hDb12]
    have hlt_D3_real : |((P' - P : ℤ) : ℝ)| < ((D_nat : ℤ) ^ 3 : ℝ) := by
      have hpe_nn : 0 ≤ polyExpThresh (4 * C_T) C_T γ := le_trans (by norm_num) (le_max_left _ _)
      have h32 : 32 * (C_B * (2 / γ + 2)) ^ 2 + 100 ≤ D_band := by linarith only [hDb_poly_m, hpe_nn]
      have hcube : (D_band / 2) ^ 3 ≤ ((D_nat : ℤ) ^ 3 : ℝ) := by
        push_cast; exact pow_le_pow_left₀ (by positivity) hDnat_ge 3
      have h2R : 2 * R_bd + 1 < (D_band / 2) ^ 3 := by
        have h1 : 2 * R_bd = 2 * (C_B * (2 / γ + 2)) ^ 2 * D_band ^ 2 := by dsimp only [R_bd]; ring
        have h2 : (D_band / 2) ^ 3 = (1 / 8 : ℝ) * D_band * D_band ^ 2 := by ring
        have h3 : 2 * (C_B * (2 / γ + 2)) ^ 2 * D_band ^ 2 + 1 < (1 / 8 : ℝ) * D_band * D_band ^ 2 := by
          have hDb2 : (1 : ℝ) ≤ D_band ^ 2 := by nlinarith only [hDb12]
          nlinarith only [h32, hDb2]
        linarith only [h1, h2, h3]
      linarith only [hdist_le, h2R, hcube]
    have hlt_D3 : |P' - P| < (D_nat : ℤ) ^ 3 := by exact_mod_cast hlt_D3_real
    have hmod_eq : P' % ((D_nat : ℤ) ^ 3) = P % ((D_nat : ℤ) ^ 3) := by
      have h1 : (r15TagOf SL β x).tP_mod = θ.tP_mod := congrArg R15Tag.tP_mod hθx
      have h2 : (r15TagOf SL β x').tP_mod = θ.tP_mod := congrArg R15Tag.tP_mod hθx'
      dsimp only [r15TagOf] at h1 h2; rw [hDbx] at h1; rw [hDbx'] at h2
      exact h2.trans h1.symm
    have hmod0 : (P' - P) % ((D_nat : ℤ) ^ 3) = 0 := by
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    exact exact_row_P_date_lock hmod0 hlt_D3
  rcases le_total (valleyPDate (SL.H x₁) x₁.2.2).natAbs (valleyPDate (SL.H x₂) x₂.2.2).natAbs with h | h
  · exact haux hx₁ hx₂ hDb1 hDb2 hθ1 hθ2 hR12 h
  · exact (haux hx₂ hx₁ hDb2 hDb1 hθ2 hθ1 hR12.symm h).symm

/-! ## 4. Row Fiber Tile Count & Same-Tile Slope/Displacement Theorem (`R15` L122–126) -/

/-- Explicit finite tile cover (`card ≤ 165`) around a representative `x` of a fixed row fiber. -/
def r15RowTileCover {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : Finset (ℤ × ℤ) :=
  let u := r15ValleyUCoord F k_s β D_band θ x
  let d_tile := r15TileScale a₀ D_band
  let e1 := matApp (r15TagUInv β D_band θ) (1, 0)
  (Finset.Icc (-1 : ℤ) 1).biUnion fun m₀ =>
    let c1 : ℤ := Int.floor ((u.1 - (m₀ : ℝ) * e1.1) / d_tile)
    let c2 : ℤ := Int.floor ((u.2 - (m₀ : ℝ) * e1.2) / d_tile)
    Finset.Icc (c1 - 5) (c1 + 5) ×ˢ Finset.Icc (c2 - 2) (c2 + 2)

lemma r15RowTileCover_card_le {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) :
    (r15RowTileCover F k_s β a₀ D_band θ x).card ≤ 165 := by
  unfold r15RowTileCover
  refine (Finset.card_biUnion_le).trans ?_
  have hle : ∀ m₀ ∈ Finset.Icc (-1 : ℤ) 1,
      (Finset.Icc (Int.floor (((r15ValleyUCoord F k_s β D_band θ x).1 - (m₀ : ℝ) * (matApp (r15TagUInv β D_band θ) (1, 0)).1) / r15TileScale a₀ D_band) - 5)
          (Int.floor (((r15ValleyUCoord F k_s β D_band θ x).1 - (m₀ : ℝ) * (matApp (r15TagUInv β D_band θ) (1, 0)).1) / r15TileScale a₀ D_band) + 5) ×ˢ
        Finset.Icc (Int.floor (((r15ValleyUCoord F k_s β D_band θ x).2 - (m₀ : ℝ) * (matApp (r15TagUInv β D_band θ) (1, 0)).2) / r15TileScale a₀ D_band) - 2)
          (Int.floor (((r15ValleyUCoord F k_s β D_band θ x).2 - (m₀ : ℝ) * (matApp (r15TagUInv β D_band θ) (1, 0)).2) / r15TileScale a₀ D_band) + 2)).card ≤ 55 := by
    intro m₀ _
    set c1 : ℤ := Int.floor (((r15ValleyUCoord F k_s β D_band θ x).1 - (m₀ : ℝ) * (matApp (r15TagUInv β D_band θ) (1, 0)).1) / r15TileScale a₀ D_band)
    set c2 : ℤ := Int.floor (((r15ValleyUCoord F k_s β D_band θ x).2 - (m₀ : ℝ) * (matApp (r15TagUInv β D_band θ) (1, 0)).2) / r15TileScale a₀ D_band)
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc,
      show c1 + 5 + 1 - (c1 - 5) = 11 by omega, show c2 + 2 + 1 - (c2 - 2) = 5 by omega]
    norm_num
  calc ∑ m₀ ∈ Finset.Icc (-1 : ℤ) 1, _ ≤ ∑ _m₀ ∈ Finset.Icc (-1 : ℤ) 1, 55 := Finset.sum_le_sum hle
    _ = 165 := by rw [Finset.sum_const, Int.card_Icc]; decide

/-- **Row Fiber Tile-Count, Exact `P`-Displacement & Slope Theorem (`R15` L122–126)**:
for `D_band ≥ r15RowDepthThresh`, `0 < β ≤ min (1 / 200000) (armPropEps ((2 - lam₀) / 4) / 2048)`,
and any two entries `x, x' ∈ R15ValleySelection` sharing `(D_band, θ, R)`:
1. `P' = P` and `|s| ≤ 3 * d_tile`, where `s = d_P * exp B * (y_P' - y_P)`,
2. `T(x') ∈ r15RowTileCover F k_s β a₀ D_band θ x` (so at most `165` tiles per row!),
3. If `T(x') = T(x)` (same tile), then `ζ_D := r15SlopeBound β a_ref D_band ≤ 1 / 4`,
   `|(u'.1 - u.1) - s| ≤ ζ_D * |s|`, `|u'.2 - u.2| ≤ ζ_D * |s|`, and
   `|u'.2 - u.2| ≤ 2 * ζ_D * |u'.1 - u.1|`. -/
theorem r15_row_fiber_tile_count_and_slope {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    (ha₀ : 1 / 128 ≤ a₀)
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
    (hDb_big : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    {θ : R15Tag} {x x' : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hx' : x' ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDbx : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band)
    (hDbx' : dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_band)
    (hθx : r15TagOf SL β x = θ) (hθx' : r15TagOf SL β x' = θ)
    (hRx : r15RowLabelOf SL a₀ D_band θ x = r15RowLabelOf SL a₀ D_band θ x') :
    let P := valleyPDate (SL.H x) x.2.2
    let B := SL.H x P
    let v_P := unitSectorAxis θ.s_P
    let d_P := det2 (x.2.1 P) v_P
    let s := d_P * Real.exp B * ((signedAxisCoord F k_s θ.s_P (x'.1 P)).1 - (signedAxisCoord F k_s θ.s_P (x.1 P)).1)
    let u := r15ValleyUCoord F k_s β D_band θ x
    let u' := r15ValleyUCoord F k_s β D_band θ x'
    let ζ_D := r15SlopeBound β a_ref D_band
    valleyPDate (SL.H x') x'.2.2 = P ∧
    |s| ≤ 3 * r15TileScale a₀ D_band ∧
    ζ_D ≤ 1 / 4 ∧
    r15TileIdx F k_s β a₀ D_band θ x' ∈ r15RowTileCover F k_s β a₀ D_band θ x ∧
    (r15TileIdx F k_s β a₀ D_band θ x' = r15TileIdx F k_s β a₀ D_band θ x →
      |(u'.1 - u.1) - s| ≤ ζ_D * |s| ∧
      |u'.2 - u.2| ≤ ζ_D * |s| ∧
      |u'.2 - u.2| ≤ 2 * ζ_D * |u'.1 - u.1|) := by
  intro P B v_P d_P s u u' ζ_D
  -- Step 1: Lock `P' = P`
  have hP_lock : valleyPDate (SL.H x') x'.2.2 = P :=
    r15_row_P_date_lock hD hB0 hB_step hB_avoid hCB6 hCT2 hL2 ha hd_nn hd_le hρ ha₀ hW1 hGD htri_all
      hDb_big hx hx' hDbx hDbx' hθx hθx' hRx
  -- Unpack thresholds & frame bounds
  set lam₀ : ℝ := 1 + 1 / a_ref
  set γ : ℝ := (2 - lam₀) / 4
  set ε : ℝ := armPropEps γ
  have hlam₀_lt2 : lam₀ < 2 := by dsimp only [lam₀]; have : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha; linarith
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hε_pos : 0 < ε := by dsimp only [ε, armPropEps]; positivity
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_big
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_ref : 512 * refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_big
  have hDb_polyU : polyExpThresh (12 * C_T) C_T (ε / 2048) ≤ D_band :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hDb_big
  have hDb_rtε : (4096 / ε) ^ 2 ≤ D_band := ((le_max_left _ _).trans (le_max_right _ _)).trans hDb_big
  have hDb_eps : 10240 / ε ≤ D_band := ((le_max_right _ _).trans (le_max_right _ _)).trans hDb_big
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hDb100 : 100 ≤ D_band := by linarith only [hDb12]
  -- Frame `U`, `U_inv`, and `r15_row_height_and_s_bounds`
  have hU_spec := r15Tag_frame_U_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hW1 hGD htri_all hx
    (hDbx.symm ▸ hDb_frame)
  dsimp only at hU_spec
  rw [hDbx, hθx] at hU_spec
  obtain ⟨_, hUU, hUU', hUn_pos, hUin_pos, hU_op, hUi_op, _, _, hη_le, hWP_close, _⟩ := hU_spec
  set U := r15TagU β D_band θ
  set U_inv := r15TagUInv β D_band θ
  set U_norm := 6 * C_T * (2 + D_band) ^ C_T
  set U_inv_norm := 12 * C_T * (2 + D_band) ^ C_T * Real.exp (r15LD β D_band / 10)
  have hrow := r15_row_height_and_s_bounds hD ha₀ hDb100 hx hx' hDbx hDbx' hθx hθx' hRx
  dsimp only at hrow; rw [hP_lock] at hrow
  obtain ⟨_, hdP_lo, _, hs_bd, hshP, henP, hphP⟩ := hrow
  -- Show `ζ_D ≤ 1 / 4` and `U_inv_norm * exp (-2 * ε * x₀) ≤ exp (-ε * (D_band / 512))`
  set x₀ : ℝ := ρ * D_band
  have hx₀_lo : D_band / 512 ≤ x₀ := by
    have := mul_le_mul_of_nonneg_right hρ.1 hDb_pos.le; dsimp only [x₀]; linarith
  have hUi_arm : U_inv_norm * Real.exp (-2 * ε * x₀) ≤ Real.exp (-ε * (D_band / 512)) := by
    have hpoly : 12 * C_T * (2 + D_band) ^ C_T ≤ Real.exp ((ε / 2048) * D_band) :=
      poly_le_exp_of_ge (by positivity) (by linarith only [hCT2]) (by positivity) hDb_polyU
    have hrt : Real.sqrt D_band / 10 ≤ (ε / 4096) * D_band := by
      have h1 : 4096 / ε ≤ Real.sqrt D_band :=
        (Real.sqrt_sq (by positivity : 0 ≤ 4096 / ε)).symm.trans_le (Real.sqrt_le_sqrt hDb_rtε)
      have h2 : 4096 ≤ Real.sqrt D_band * ε := (div_le_iff₀ hε_pos).mp h1
      have hsq : Real.sqrt D_band * Real.sqrt D_band = D_band := Real.mul_self_sqrt hDb_pos.le
      have h3 : 4096 * Real.sqrt D_band ≤ ε * D_band := by
        calc 4096 * Real.sqrt D_band ≤ (Real.sqrt D_band * ε) * Real.sqrt D_band :=
              mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
          _ = ε * (Real.sqrt D_band * Real.sqrt D_band) := by ring
          _ = ε * D_band := by rw [hsq]
      linarith only [h3, Real.sqrt_nonneg D_band]
    have hLD10 : r15LD β D_band / 10 ≤ (ε / 2048) * D_band := by
      unfold r15LD
      have hβD : β * D_band / 10 ≤ (ε / 4096) * D_band := by
        have h1 : β / 10 ≤ ε / 4096 := by linarith only [hβ_arm, hε_pos]
        have h2 := mul_le_mul_of_nonneg_right h1 hDb_pos.le; linarith only [h2]
      linarith only [hrt, hβD]
    calc U_inv_norm * Real.exp (-2 * ε * x₀)
        ≤ Real.exp ((ε / 2048) * D_band) * Real.exp ((ε / 2048) * D_band) * Real.exp (-2 * ε * x₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hpoly (Real.exp_le_exp.mpr hLD10) (Real.exp_pos _).le (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp ((ε / 1024) * D_band - 2 * ε * x₀) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-ε * (D_band / 512)) := Real.exp_le_exp.mpr (by
          have h1 : ε * (D_band / 512) ≤ ε * x₀ := mul_le_mul_of_nonneg_left hx₀_lo hε_pos.le
          nlinarith only [h1, hε_pos, hDb_pos])
  have hζ_le : ζ_D ≤ 1 / 4 := by
    have h16 : (16 : ℝ) ≤ Real.exp 16 := by have := Real.add_one_le_exp (16 : ℝ); linarith
    have he1 : Real.exp (-ε * (D_band / 512)) ≤ 1 / 16 := by
      have hge16 : 16 ≤ ε * (D_band / 512) := by
        have h1 : 10240 ≤ D_band * ε := (div_le_iff₀ hε_pos).mp hDb_eps; nlinarith only [h1]
      calc Real.exp (-ε * (D_band / 512)) ≤ Real.exp (-16 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 16)⁻¹ := Real.exp_neg 16
        _ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) h16
    have he2 : Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ 1 / 16 := by
      calc Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ Real.exp (-16 : ℝ) := Real.exp_le_exp.mpr (by linarith only [hDb12])
        _ = (Real.exp 16)⁻¹ := Real.exp_neg 16
        _ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) h16
    dsimp only [ζ_D, r15SlopeBound]; linarith only [hη_le, he1, he2]
  -- Apply `r15_ref_arm_curve_and_vel_bound` on `x` at `dir = valleyPDir`
  set dir := valleyPDir (SL.H x) x.2.2
  have hdir : dir = -1 ∨ dir = 1 := valleyPDir_eq_neg_one_or_one _ _
  have hP_eq : P = sidePeakDate (SL.H x) x.2.2 dir := rfl
  have hx₀_big : refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤
      ρ * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal := by
    rw [hDbx]
    exact (show refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤ (1 / 512 : ℝ) * D_band by linarith only [hDb_ref]).trans
      (mul_le_mul_of_nonneg_right hρ.1 hDb_pos.le)
  have hs_le_exp : |s| ≤ Real.exp (-x₀) := by
    have hdt := (r15TileScale_bounds (by linarith : 0 ≤ a₀) hDb_pos.le).2
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    calc |s| ≤ 3 * r15TileScale a₀ D_band := hs_bd
      _ ≤ Real.exp 2 * Real.exp (-a₀ * D_band) := mul_le_mul h3 hdt (r15TileScale_pos _ _).le (Real.exp_pos _).le
      _ = Real.exp (2 - a₀ * D_band) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-x₀) := Real.exp_le_exp.mpr (by
          have hx₀_hi : x₀ ≤ (1 / 384 : ℝ) * D_band := mul_le_mul_of_nonneg_right hρ.2 hDb_pos.le
          have ha₀_lo : (1 / 128 : ℝ) * D_band ≤ a₀ * D_band := mul_le_mul_of_nonneg_right ha₀ hDb_pos.le
          linarith only [hx₀_hi, ha₀_lo, hDb12])
  have harm := r15_ref_arm_curve_and_vel_bound hD hB0 hB_step hB_avoid hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all
    hx hdir (norm2_unitSectorAxis θ.s_P).le (by rwa [← hP_eq]) hx₀_big
  dsimp only at harm; rw [hDbx, ← hP_eq] at harm
  obtain ⟨Φ_arm, _, hΦ0, _, _, hvel, hmatch⟩ := harm
  let Z : ℝ → ℝ × ℝ := fun t =>
    ((Φ_arm 0 ((Real.exp x₀ * t : ℝ) : ℂ)).1.re, (Φ_arm 0 ((Real.exp x₀ * t : ℝ) : ℂ)).2.re)
  have hZ0 : Z 0 = (0, 0) := by
    dsimp only [Z]; rw [mul_zero, Complex.ofReal_zero, hΦ0 0 (min_le_right _ _) (le_max_right _ _)]; simp
  -- Match `x'.1` with `x.1` along `[min P 0, max P 0]` (since `P' = P`!)
  have hm0 := (hmatch (orb' := x'.1) (s := s) hs_le_exp (r15Sel_orb_and_unit hx').1 (hx'.2.1 P) hshP henP ⟨0, by simpa using hphP⟩).1
    0 (min_le_right _ _) (le_max_right _ _)
  obtain ⟨_, hen0, m₀, hph0⟩ := hm0
  -- Identify `phys(x') - phys(x) = Z s - (m₀, 0)`
  have hphys_diff : r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x = Z s - ((m₀ : ℝ), 0) := by
    ext
    · change F.phaseLift k_s (x'.1 0) - F.phaseLift k_s (x.1 0) = (Z s).1 - (m₀ : ℝ); linarith only [hph0]
    · change (F.sec k_s).energy (x'.1 0) - (F.sec k_s).energy (x.1 0) = (Z s).2 - 0; linarith only [hen0]
  have hu_diff : u' - u = matApp U_inv (Z s) - (m₀ : ℝ) • matApp U_inv (1, 0) := by
    have h1 : u' - u = matApp U_inv (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x) := by
      dsimp only [u', u, r15ValleyUCoord]; ext <;> simp [matApp] <;> ring
    rw [h1, hphys_diff]; ext <;> simp [matApp] <;> ring
  -- Velocity error in `U⁻¹`-coordinates: `norm2 (U⁻¹ Z'(t) - (1, 0)) ≤ ζ_D`
  have hWP_eq : matApp (transferMat (F.sec k_s).returnDeriv x.1 P 0) ((Real.exp (-B) / d_P) • v_P) =
      heightFrameVec SL x P 0 := by
    have hhf := heightFrameVec_eq_signedPeakSector SL (J := P) (i := 0) ((r15Sel_orb_and_unit hx).2 P)
    dsimp only at hhf
    have hsP : signedPeakSector (x.2.1 P) = θ.s_P := by rw [← hθx]; rfl
    rw [hsP] at hhf; exact hhf.symm
  have hUZ_vel : ∀ t : ℝ, |t| ≤ |s| →
      HasDerivAt (fun r => (matApp U_inv (Z r)).1 - r) ((matApp U_inv (deriv Z t)).1 - 1) t ∧
      HasDerivAt (fun r => (matApp U_inv (Z r)).2) (matApp U_inv (deriv Z t)).2 t ∧
      norm2 (matApp U_inv (deriv Z t) - (1, 0)) ≤ ζ_D := fun t ht => by
    have ht_exp : |t| ≤ Real.exp (-x₀) := ht.trans hs_le_exp
    have hZt := hvel t ht_exp
    have h1 : HasDerivAt (fun r => (Z r).1) (deriv Z t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hZt.1
    have h2 : HasDerivAt (fun r => (Z r).2) (deriv Z t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hZt.1
    have hU1 : HasDerivAt (fun r => (matApp U_inv (Z r)).1 - r) ((matApp U_inv (deriv Z t)).1 - 1) t := by
      dsimp only [matApp]
      exact ((h1.const_mul (U_inv 0 0)).add (h2.const_mul (U_inv 0 1))).sub (hasDerivAt_id t)
    have hU2 : HasDerivAt (fun r => (matApp U_inv (Z r)).2) (matApp U_inv (deriv Z t)).2 t := by
      dsimp only [matApp]
      exact (h1.const_mul (U_inv 1 0)).add (h2.const_mul (U_inv 1 1))
    have hbd : norm2 (matApp U_inv (deriv Z t) - (1, 0)) ≤ ζ_D := by
      set WP := heightFrameVec SL x P 0
      have hdec : matApp U_inv (deriv Z t) - (1, 0) =
          (matApp U_inv WP - (1, 0)) + matApp U_inv (deriv Z t - WP) := by
        ext <;> simp [matApp] <;> ring
      have htri := (congrArg norm2 hdec).trans_le (norm2_add_le' _ _)
      have hrem : norm2 (matApp U_inv (deriv Z t - WP)) ≤ Real.exp (-ε * (D_band / 512)) := by
        have hvt : norm2 (deriv Z t - WP) ≤ Real.exp (-2 * ε * x₀) := by rw [← hWP_eq]; exact hZt.2
        calc norm2 (matApp U_inv (deriv Z t - WP))
            ≤ eucOpNorm U_inv * norm2 (deriv Z t - WP) := norm2_matApp_le_eucOpNorm _ _
          _ ≤ U_inv_norm * Real.exp (-2 * ε * x₀) := mul_le_mul hUi_op hvt (norm2_nonneg' _) hUin_pos.le
          _ ≤ Real.exp (-ε * (D_band / 512)) := hUi_arm
      have hnn : 0 ≤ Real.exp (-(1 / 2000 : ℝ) * D_band) := (Real.exp_pos _).le
      dsimp only [ζ_D, r15SlopeBound]; linarith only [htri, hWP_close, hrem, hnn]
    exact ⟨hU1, hU2, hbd⟩
  -- Apply 1D MVT to both coordinates of `U⁻¹ (Z s)`!
  have hUZ1 : |(matApp U_inv (Z s)).1 - s| ≤ ζ_D * |s| := by
    have hm := abs_sub_zero_le_of_deriv_le (f := fun r => (matApp U_inv (Z r)).1 - r) (s := s) (M := ζ_D)
      fun t ht => by
        have h := hUZ_vel t ht
        refine ⟨h.1.deriv.symm ▸ h.1, ?_⟩
        rw [h.1.deriv]
        have hle := (norm_fst_le (matApp U_inv (deriv Z t) - (1, 0))).trans (norm_le_norm2' _)
        simp only [Prod.fst_sub, Real.norm_eq_abs] at hle
        exact hle.trans h.2.2
    simpa [hZ0, matApp] using hm
  have hUZ2 : |(matApp U_inv (Z s)).2| ≤ ζ_D * |s| := by
    have hm := abs_sub_zero_le_of_deriv_le (f := fun r => (matApp U_inv (Z r)).2) (s := s) (M := ζ_D)
      fun t ht => by
        have h := hUZ_vel t ht
        refine ⟨h.2.1.deriv.symm ▸ h.2.1, ?_⟩
        rw [h.2.1.deriv]
        have hle := (norm_snd_le (matApp U_inv (deriv Z t) - (1, 0))).trans (norm_le_norm2' _)
        simp only [Prod.snd_sub, sub_zero, Real.norm_eq_abs] at hle
        exact hle.trans h.2.2
    simpa [hZ0, matApp] using hm
  -- Small physical norm bound `norm2 (Z s) < 1 / 16`
  have hU_dt_small : U_norm * r15TileScale a₀ D_band < 1 / 128 := by
    have hpoly_LD : 48 * C_T * (2 + D_band) ^ C_T ≤ Real.exp ((1 / 10 : ℝ) * r15LD β D_band) := by
      have hDb_poly : (polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ)) ^ 2 ≤ D_band :=
        (le_max_right _ _).trans hDb_frame
      set rt := Real.sqrt D_band
      have hrt_nn : 0 ≤ rt := Real.sqrt_nonneg _
      have hrt_ge : polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ) ≤ rt := by
        have hth_nn : 0 ≤ polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ) := le_trans (by norm_num) (le_max_left _ _)
        exact (Real.sqrt_sq hth_nn).symm.trans_le (Real.sqrt_le_sqrt hDb_poly)
      have h2D : (2 + D_band) ^ C_T ≤ (2 + rt) ^ (2 * C_T) := by
        have hsq : rt ^ 2 = D_band := Real.sq_sqrt hDb_pos.le
        have hle : 2 + D_band ≤ (2 + rt) ^ 2 := by nlinarith only [hsq, hrt_nn]
        calc (2 + D_band) ^ C_T ≤ ((2 + rt) ^ (2 : ℕ)) ^ C_T :=
              Real.rpow_le_rpow (by linarith only [hDb12]) hle (by linarith only [hCT2])
          _ = (2 + rt) ^ (2 * C_T) := by
              rw [← Real.rpow_natCast (2 + rt) 2, ← Real.rpow_mul (by linarith only [hrt_nn])]; push_cast; rfl
      have hpe := poly_le_exp_of_ge (by positivity : 0 ≤ 48 * C_T) (by linarith only [hCT2]) (by norm_num) hrt_ge
      have hrt_le : rt ≤ r15LD β D_band := by unfold r15LD; nlinarith only [hβ_pos, hDb_pos]
      calc 48 * C_T * (2 + D_band) ^ C_T ≤ 48 * C_T * (2 + rt) ^ (2 * C_T) := mul_le_mul_of_nonneg_left h2D (by positivity)
        _ ≤ Real.exp ((1 / 10 : ℝ) * rt) := hpe
        _ ≤ Real.exp ((1 / 10 : ℝ) * r15LD β D_band) := Real.exp_le_exp.mpr (by linarith only [hrt_le])
    have hLD_hi : r15LD β D_band ≤ (1 / 100000 : ℝ) * D_band := by
      have hrt : Real.sqrt D_band ≤ (1 / 1000000 : ℝ) * D_band := by
        have hsq : D_band ≤ ((1 / 1000000 : ℝ) * D_band) ^ 2 := by
          have : (10 : ℝ) ^ (12 : ℕ) = 1000000 ^ 2 := by norm_num
          nlinarith only [hDb12, this]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      unfold r15LD; nlinarith only [hrt, hβ_small, hDb_pos]
    have hdt_le := (r15TileScale_bounds (by linarith : 0 ≤ a₀) hDb_pos.le).2
    have hUn_le : U_norm ≤ Real.exp ((1 / 10 : ℝ) * r15LD β D_band) := by
      have h1 : 0 ≤ C_T * (2 + D_band) ^ C_T := by positivity
      exact (show U_norm ≤ 48 * C_T * (2 + D_band) ^ C_T by dsimp only [U_norm]; nlinarith only [h1]).trans hpoly_LD
    calc U_norm * r15TileScale a₀ D_band
        ≤ Real.exp ((1 / 10 : ℝ) * r15LD β D_band) * Real.exp (-a₀ * D_band) :=
          mul_le_mul hUn_le hdt_le (r15TileScale_pos _ _).le (Real.exp_pos _).le
      _ = Real.exp ((1 / 10 : ℝ) * r15LD β D_band - a₀ * D_band) := by rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (-10 : ℝ) := Real.exp_lt_exp.mpr (by
          have ha₀_lo : (1 / 128 : ℝ) * D_band ≤ a₀ * D_band := mul_le_mul_of_nonneg_right ha₀ hDb_pos.le
          linarith only [hLD_hi, ha₀_lo, hDb12])
      _ < 1 / 128 := by
          have h128 : (128 : ℝ) < Real.exp 10 := by
            have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
            have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith only [he]
            have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by nlinarith only [h2]
            have h8 : (2.7 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by nlinarith only [h4]
            rw [h10]; nlinarith only [h2, h8]
          rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) h128
  have hUZ1_bd : |(matApp U_inv (Z s)).1| ≤ 4 * r15TileScale a₀ D_band := by
    have := abs_sub_abs_le_abs_sub (matApp U_inv (Z s)).1 s
    nlinarith only [this, hUZ1, hζ_le, hs_bd, abs_nonneg s, r15TileScale_pos a₀ D_band]
  have hUZ2_bd : |(matApp U_inv (Z s)).2| ≤ r15TileScale a₀ D_band := by
    nlinarith only [hUZ2, hζ_le, hs_bd, abs_nonneg s, r15TileScale_pos a₀ D_band]
  have hZs_norm : norm2 (Z s) < 1 / 16 := by
    have hZ_eq : Z s = matApp U (matApp U_inv (Z s)) := by
      rw [show matApp U (matApp U_inv (Z s)) = matApp (U * U_inv) (Z s) from (sl2MatApp_mul U U_inv _).symm, hUU']
      ext <;> simp [matApp]
    have hUZ_n : norm2 (matApp U_inv (Z s)) ≤ 5 * r15TileScale a₀ D_band := by
      have hsq : normSq2 (matApp U_inv (Z s)) ≤ (5 * r15TileScale a₀ D_band) ^ 2 := by
        unfold normSq2
        have s1 : (matApp U_inv (Z s)).1 ^ 2 ≤ (4 * r15TileScale a₀ D_band) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (matApp U_inv (Z s)).1]) hUZ1_bd
        have s2 : (matApp U_inv (Z s)).2 ^ 2 ≤ (r15TileScale a₀ D_band) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (matApp U_inv (Z s)).2]) hUZ2_bd
        nlinarith only [s1, s2, r15TileScale_pos a₀ D_band]
      unfold norm2
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num) (r15TileScale_pos _ _).le))
    calc norm2 (Z s) = norm2 (matApp U (matApp U_inv (Z s))) := congrArg norm2 hZ_eq
      _ ≤ eucOpNorm U * norm2 (matApp U_inv (Z s)) := norm2_matApp_le_eucOpNorm _ _
      _ ≤ U_norm * (5 * r15TileScale a₀ D_band) := mul_le_mul hU_op hUZ_n (norm2_nonneg' _) hUn_pos.le
      _ = 5 * (U_norm * r15TileScale a₀ D_band) := by ring
      _ < 1 / 16 := by linarith only [hU_dt_small]
  have hm₀_mem : m₀ ∈ Finset.Icc (-1 : ℤ) 1 := by
    have hp1 := F.phaseLift_mem k_s (x.1 0); have hp2 := F.phaseLift_mem k_s (x'.1 0)
    have hZ1 : |(Z s).1| < 1 / 16 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using (norm_fst_le (Z s)).trans (norm_le_norm2' _)) hZs_norm
    have hm_abs : |(m₀ : ℝ)| < 2 := by
      have h1 : (m₀ : ℝ) = (Z s).1 - (F.phaseLift k_s (x'.1 0) - F.phaseLift k_s (x.1 0)) := by linarith only [hph0]
      rw [h1, abs_lt]; have hZl := abs_lt.mp hZ1
      exact ⟨by linarith only [hZl.1, hp1.1, hp1.2, hp2.1, hp2.2], by linarith only [hZl.2, hp1.1, hp1.2, hp2.1, hp2.2]⟩
    have hm_int : |m₀| < 2 := by exact_mod_cast hm_abs
    rw [abs_lt] at hm_int; rw [Finset.mem_Icc]; omega
  have hT_mem : r15TileIdx F k_s β a₀ D_band θ x' ∈ r15RowTileCover F k_s β a₀ D_band θ x := by
    set d_tile := r15TileScale a₀ D_band
    have hdt_pos : 0 < d_tile := r15TileScale_pos a₀ D_band
    have hfl_near : ∀ (a b : ℝ) (k : ℤ), |a - b| ≤ (k : ℝ) →
        Int.floor b - (k + 1) ≤ Int.floor a ∧ Int.floor a ≤ Int.floor b + (k + 1) := fun a b k hab => by
      have h1 := Int.floor_le a; have h2 := Int.lt_floor_add_one a
      have h3 := Int.floor_le b; have h4 := Int.lt_floor_add_one b; have h5 := abs_le.mp hab
      exact ⟨by exact_mod_cast (show ((Int.floor b - (k + 1) : ℤ) : ℝ) ≤ (Int.floor a : ℝ) by push_cast; linarith),
        by exact_mod_cast (show (Int.floor a : ℝ) ≤ ((Int.floor b + (k + 1) : ℤ) : ℝ) by push_cast; linarith)⟩
    unfold r15RowTileCover
    refine Finset.mem_biUnion.mpr ⟨m₀, hm₀_mem, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩⟩
    · have hu1 : u'.1 - (u.1 - (m₀ : ℝ) * (matApp U_inv (1, 0)).1) = (matApp U_inv (Z s)).1 := by
        have h := congrArg Prod.fst hu_diff; simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h; linarith only [h]
      exact hfl_near _ _ 4 (by rw [← sub_div, hu1, abs_div, abs_of_pos hdt_pos, div_le_iff₀ hdt_pos]; simpa using hUZ1_bd)
    · have hu2 : u'.2 - (u.2 - (m₀ : ℝ) * (matApp U_inv (1, 0)).2) = (matApp U_inv (Z s)).2 := by
        have h := congrArg Prod.snd hu_diff; simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h; linarith only [h]
      exact hfl_near _ _ 1 (by rw [← sub_div, hu2, abs_div, abs_of_pos hdt_pos, div_le_iff₀ hdt_pos]; simpa using hUZ2_bd)
  refine ⟨hP_lock, hs_bd, hζ_le, hT_mem, fun hT_eq => ?_⟩
  have hm₀_zero : m₀ = 0 := by
    set d_tile := r15TileScale a₀ D_band; have hdt_pos : 0 < d_tile := r15TileScale_pos a₀ D_band
    have hsame : ∀ a b : ℝ, Int.floor (a / d_tile) = Int.floor (b / d_tile) → |a - b| ≤ d_tile := fun a b heq => by
      have h1 := Int.floor_le (b / d_tile); have h2 := Int.lt_floor_add_one (b / d_tile)
      have h3 := Int.floor_le (a / d_tile); have h4 := Int.lt_floor_add_one (a / d_tile); rw [heq] at h3 h4
      have hab : |(a - b) / d_tile| ≤ 1 := by rw [sub_div]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [abs_div, abs_of_pos hdt_pos, div_le_one hdt_pos] at hab
    have hu_in : norm2 (u' - u) ≤ 2 * d_tile := by
      have hd1 := hsame u'.1 u.1 (congrArg Prod.fst hT_eq); have hd2 := hsame u'.2 u.2 (congrArg Prod.snd hT_eq)
      have hsq : normSq2 (u' - u) ≤ (2 * d_tile) ^ 2 := by
        unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
        have s1 : (u'.1 - u.1) ^ 2 ≤ d_tile ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u'.1 - u.1)]) hd1
        have s2 : (u'.2 - u.2) ^ 2 ≤ d_tile ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u'.2 - u.2)]) hd2
        nlinarith only [s1, s2, hdt_pos]
      unfold norm2; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg zero_le_two hdt_pos.le))
    have hphys_n : norm2 (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x) < 1 / 16 := by
      have hU_eq : r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x = matApp U (u' - u) := by
        have h1 : u' - u = matApp U_inv (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x) := by
          dsimp only [u', u, r15ValleyUCoord]; ext <;> simp [matApp] <;> ring
        rw [h1, show matApp U (matApp U_inv _) = matApp (U * U_inv) _ from (sl2MatApp_mul U U_inv _).symm, hUU']
        ext <;> simp [matApp]
      calc norm2 (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x)
          = norm2 (matApp U (u' - u)) := congrArg norm2 hU_eq
        _ ≤ eucOpNorm U * norm2 (u' - u) := norm2_matApp_le_eucOpNorm _ _
        _ ≤ U_norm * (2 * d_tile) := mul_le_mul hU_op hu_in (norm2_nonneg' _) hUn_pos.le
        _ = 2 * (U_norm * d_tile) := by ring
        _ < 1 / 16 := by linarith only [hU_dt_small]
    have hm_abs : |(m₀ : ℝ)| < 1 := by
      have h1 : ((m₀ : ℝ), (0 : ℝ)) = Z s - (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x) := by
        rw [hphys_diff]; ext <;> simp
      have h2 : |(m₀ : ℝ)| ≤ norm2 ((m₀ : ℝ), (0 : ℝ)) := by
        simpa [Real.norm_eq_abs] using (norm_fst_le ((m₀ : ℝ), (0 : ℝ))).trans (norm_le_norm2' _)
      rw [h1] at h2
      have h3 : norm2 (Z s - (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x)) ≤
          norm2 (Z s) + norm2 (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x) := by
        rw [sub_eq_add_neg]; exact (norm2_add_le' _ _).trans_eq (by rw [norm2_neg'])
      linarith only [h2, h3, hZs_norm, hphys_n]
    have hm_int : |m₀| < 1 := by exact_mod_cast hm_abs
    rw [abs_lt] at hm_int; omega
  rw [hm₀_zero, Int.cast_zero, zero_smul, sub_zero] at hu_diff
  have h1 : |(u'.1 - u.1) - s| ≤ ζ_D * |s| := by
    have h := congrArg Prod.fst hu_diff; simp only [Prod.fst_sub] at h; rwa [h]
  have h2 : |u'.2 - u.2| ≤ ζ_D * |s| := by
    have h := congrArg Prod.snd hu_diff; simp only [Prod.snd_sub] at h; rwa [h]
  have h3 : |u'.2 - u.2| ≤ 2 * ζ_D * |u'.1 - u.1| := by
    have hlo : (1 / 2 : ℝ) * |s| ≤ |u'.1 - u.1| := by
      have hsub := abs_sub_abs_le_abs_sub s (u'.1 - u.1)
      rw [abs_sub_comm s (u'.1 - u.1)] at hsub
      nlinarith only [hsub, h1, hζ_le, abs_nonneg s]
    nlinarith only [h2, hlo, r15SlopeBound_pos β a_ref D_band]
  exact ⟨h1, h2, h3⟩

end

end SmallParameterStandardMap.TwoPeak.R18
