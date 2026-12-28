module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b2a1a_CoordMaps

@[expose] public section

/-!
# `R02` Stage 5b2a1b: Collar Confinement and Reversal-Invariant Trapped Region `A_coord`

Builds on `Step5b2a1a_CoordMaps` to prove `collar_trapped_region_pointwise`:
given the four collar KAM boundary graphs `γ_pos i`, `γ_neg i` (`i ∈ Bool`) and the global
holomorphic kick inverse `W_inv`, elementary 1D IVT confinement constructs the `W_i`-image
graphs `η_pos i > 0 > η_neg i` and establishes that
`A_coord := Ω_trap ∩ {w ≠ 0} ∩ coordRev ⁻¹' Ω_trap`
is:
1. Trapped between `|w| < C / h - 3 C` (off `w = 0`) and `|w| < C / h + 3 C`.
2. Strictly invariant under the reversing involution `coordRev`.
3. Strictly invariant under `coordReturn` off `w' = 0` and under `coordReturnInv` off `w_b = 0`,
   with exact two-sided inverse and reversibility conjugation identities.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Bundled pointwise analytic hypotheses on the boundary graphs `γ_pos`, `γ_neg`, kick map `W`,
its inverse `W_inv`, and delay `delayReal` needed for collar confinement. -/
structure CollarConfData (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ)
    (γ_pos γ_neg : Bool → ℝ → ℝ) (W_inv : Bool → ℂ × ℂ → ℂ × ℂ) : Prop where
  hK0 : 0 < K
  hKK' : K ≤ loc.K₀'
  hh64 : Splitting.R01.hSaddle K ≤ 1 / 64
  hC4 : 4 ≤ C
  hγ : ∀ i : Bool,
    let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
    let R := sectionLiftStep pack ρ₂_s loc K b_k i
    Continuous (γ_pos i) ∧ (∀ x : ℝ, γ_pos i (x + 1) = γ_pos i x) ∧
    (∀ x : ℝ, |γ_pos i x - C / Splitting.R01.hSaddle K| ≤ 3 * C) ∧
    (∀ x : ℝ, 0 < (W ((x : ℂ), (γ_pos i x : ℂ))).2.re) ∧
    (∀ x : ℝ, (R ((x : ℂ), (γ_pos i x : ℂ))).2.re = γ_pos i ((R ((x : ℂ), (γ_pos i x : ℂ))).1.re)) ∧
    (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (W ((t : ℂ), (γ_pos i t : ℂ))).1.re) x) ∧
    (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (R ((t : ℂ), (γ_pos i t : ℂ))).1.re) x) ∧
    Continuous (γ_neg i) ∧ (∀ x : ℝ, γ_neg i (x + 1) = γ_neg i x) ∧
    (∀ x : ℝ, |γ_neg i x - (-(C / Splitting.R01.hSaddle K))| ≤ 3 * C) ∧
    (∀ x : ℝ, (W ((x : ℂ), (γ_neg i x : ℂ))).2.re < 0) ∧
    (∀ x : ℝ, (R ((x : ℂ), (γ_neg i x : ℂ))).2.re = γ_neg (!i) ((R ((x : ℂ), (γ_neg i x : ℂ))).1.re)) ∧
    (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (W ((t : ℂ), (γ_neg i t : ℂ))).1.re) x) ∧
    (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (R ((t : ℂ), (γ_neg i t : ℂ))).1.re) x)
  hW : ∀ i : Bool,
    let h := Splitting.R01.hSaddle K
    let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
    (∀ p : ℂ × ℂ, |p.1.im| ≤ 1 → ‖(h : ℂ) * p.2‖ ≤ 2 * C →
      DifferentiableAt ℂ W p ∧ W_inv i (W p) = p) ∧
    (∀ x w : ℝ, |h * w| ≤ 2 * C →
      (W ((x : ℂ), (w : ℂ))).1.im = 0 ∧ (W ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      |(W ((x : ℂ), (w : ℂ))).2.re - w| ≤ C / 2) ∧
    (∀ q : ℂ × ℂ, |q.1.im| ≤ 1 → ‖(h : ℂ) * q.2‖ ≤ 2 * C →
      DifferentiableAt ℂ (W_inv i) q ∧ W (W_inv i q) = q ∧
      W_inv i (q.1 + 1, q.2) = ((W_inv i q).1 + 1, (W_inv i q).2)) ∧
    (∀ x w : ℝ, |h * w| ≤ 2 * C →
      (W_inv i ((x : ℂ), (w : ℂ))).1.im = 0 ∧ (W_inv i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      |(W_inv i ((x : ℂ), (w : ℂ))).2.re - w| ≤ C / 2) ∧
    (∀ x w : ℝ, |h * w| ≤ (3 / 2 : ℝ) * C →
      revDiag (W (revDiag (W ((x : ℂ), (w : ℂ))))) = ((x : ℂ), (w : ℂ)))
  hP_cont : ∀ i : Bool, ContinuousOn (fun w : ℝ => delayReal pack ρ₂_s loc K b_k i w)
    { w : ℝ | w ≠ 0 ∧ |Splitting.R01.hSaddle K * w| < 2 * C }

private lemma strip_hw_between {h C a b w : ℝ} (hh0 : 0 < h)
    (ha : |h * a| < (3 / 2 : ℝ) * C) (hb : |h * b| < (3 / 2 : ℝ) * C)
    (h1 : a < w) (h2 : w < b) : |h * w| < (3 / 2 : ℝ) * C := by
  rw [abs_lt] at ha hb ⊢; constructor <;> nlinarith

private lemma per_add_int {f : ℝ → ℝ} (hf : ∀ x, f (x + 1) = f x) (x : ℝ) (m : ℤ) :
    f (x + (m : ℝ)) = f x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => push_cast at ih ⊢; rw [← add_assoc, hf, ih]
  | pred n ih =>
    push_cast at ih ⊢; have h1 := hf (x - (n : ℝ) - 1)
    rw [show x - (n : ℝ) - 1 + 1 = x - (n : ℝ) by ring] at h1
    rw [show x + (-(n : ℝ) - 1) = x - (n : ℝ) - 1 by ring, ← h1, ← ih]; congr 1

private lemma per_fract {f : ℝ → ℝ} (hf : ∀ x, f (x + 1) = f x) (x : ℝ) :
    f (Int.fract x) = f x := by
  have hx : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by unfold Int.fract; push_cast; ring
  rw [hx]; exact per_add_int hf x (-⌊x⌋)

/-- Build the `W_i`-pushforward boundary graphs `η_pos`, `η_neg` and prove forward/backward
confinement for `W_i` and `W_inv i` between `γ_±` and `η_±`. -/
private lemma collar_kick_confinement {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    {γ_pos γ_neg : Bool → ℝ → ℝ} {W_inv : Bool → ℂ × ℂ → ℂ × ℂ}
    (d : CollarConfData pack ρ₂_s loc K b_k C γ_pos γ_neg W_inv) :
    let h := Splitting.R01.hSaddle K
    let WR : Bool → ℝ × ℝ → ℝ × ℝ := fun i q =>
      ((kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))).1.re,
       (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))).2.re)
    let WR_inv : Bool → ℝ × ℝ → ℝ × ℝ := fun i q =>
      ((W_inv i ((q.1 : ℂ), (q.2 : ℂ))).1.re, (W_inv i ((q.1 : ℂ), (q.2 : ℂ))).2.re)
    ∃ η_pos η_neg : Bool → ℝ → ℝ,
      (∀ i : Bool, Continuous (η_pos i) ∧ (∀ x, η_pos i (x + 1) = η_pos i x) ∧
        (∀ t, (WR i (t, γ_pos i t)).2 = η_pos i (WR i (t, γ_pos i t)).1) ∧
        (∀ x', ∃ t, WR i (t, γ_pos i t) = (x', η_pos i x')) ∧
        (∀ x', |η_pos i x' - C / h| ≤ 4 * C) ∧
        Continuous (η_neg i) ∧ (∀ x, η_neg i (x + 1) = η_neg i x) ∧
        (∀ t, (WR i (t, γ_neg i t)).2 = η_neg i (WR i (t, γ_neg i t)).1) ∧
        (∀ x', ∃ t, WR i (t, γ_neg i t) = (x', η_neg i x')) ∧
        (∀ x', |η_neg i x' - (-(C / h))| ≤ 4 * C)) ∧
      (∀ i x w, γ_neg i x < w → w < γ_pos i x →
        η_neg i (WR i (x, w)).1 < (WR i (x, w)).2 ∧ (WR i (x, w)).2 < η_pos i (WR i (x, w)).1) ∧
      (∀ i x' w', η_neg i x' < w' → w' < η_pos i x' →
        γ_neg i (WR_inv i (x', w')).1 < (WR_inv i (x', w')).2 ∧
        (WR_inv i (x', w')).2 < γ_pos i (WR_inv i (x', w')).1) := by
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC4]
  have hCh_big : 16 * C < C / h := by rw [lt_div_iff₀ hh0]; nlinarith [d.hh64, hC0]
  let W : Bool → ℂ × ℂ → ℂ × ℂ := fun i => kickMap pack ρ₂_s loc K (sheetSign i) b_k
  let WR : Bool → ℝ × ℝ → ℝ × ℝ := fun i q => ((W i ((q.1 : ℂ), (q.2 : ℂ))).1.re, (W i ((q.1 : ℂ), (q.2 : ℂ))).2.re)
  let WR_inv : Bool → ℝ × ℝ → ℝ × ℝ := fun i q => ((W_inv i ((q.1 : ℂ), (q.2 : ℂ))).1.re, (W_inv i ((q.1 : ℂ), (q.2 : ℂ))).2.re)
  have hW_cont : ∀ i : Bool, ContinuousOn (WR i) { q : ℝ × ℝ | |h * q.2| < 2 * C } := fun i q hq => by
    have hd := ((d.hW i).1 ((q.1 : ℂ), (q.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq.le)).1.continuousAt
    have hin : ContinuousAt (fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) q :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun r : ℝ × ℝ => W i ((r.1 : ℂ), (r.2 : ℂ))) q :=
      ContinuousAt.comp (g := W i) (f := fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) hd hin
    exact ((Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp hc)).prodMk
      (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hc))).continuousWithinAt
  have hWinv_cont : ∀ i : Bool, ContinuousOn (WR_inv i) { q : ℝ × ℝ | |h * q.2| < 2 * C } := fun i q hq => by
    have hd := ((d.hW i).2.2.1 ((q.1 : ℂ), (q.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq.le)).1.continuousAt
    have hin : ContinuousAt (fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) q :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun r : ℝ × ℝ => W_inv i ((r.1 : ℂ), (r.2 : ℂ))) q :=
      ContinuousAt.comp (g := W_inv i) (f := fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) hd hin
    exact ((Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp hc)).prodMk
      (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hc))).continuousWithinAt
  have hWR_per : ∀ i x w, WR i (x + 1, w) = ((WR i (x, w)).1 + 1, (WR i (x, w)).2) := fun i x w => by
    dsimp [WR, W]; rw [Complex.ofReal_add, Complex.ofReal_one,
      kickMap_add_one pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))]; simp
  have hWR_inv_left : ∀ i x w, |h * w| ≤ 2 * C → WR_inv i (WR i (x, w)) = (x, w) := fun i x w hw => by
    have hre := (d.hW i).2.1 x w hw
    have hq_eq : ((WR i (x, w)).1 : ℂ) = (W i ((x : ℂ), (w : ℂ))).1 ∧ ((WR i (x, w)).2 : ℂ) = (W i ((x : ℂ), (w : ℂ))).2 :=
      ⟨Complex.ext rfl (by simpa using hre.1.symm), Complex.ext rfl (by simpa using hre.2.1.symm)⟩
    have hl := ((d.hW i).1 ((x : ℂ), (w : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hw)).2
    dsimp [WR_inv]; rw [hq_eq.1, hq_eq.2, hl]; simp
  have hWR_inv_right : ∀ i x w, |h * w| ≤ 2 * C → WR i (WR_inv i (x, w)) = (x, w) := fun i x w hw => by
    have hre := (d.hW i).2.2.2.1 x w hw
    have hq_eq : (((WR_inv i (x, w)).1 : ℂ), ((WR_inv i (x, w)).2 : ℂ)) = W_inv i ((x : ℂ), (w : ℂ)) :=
      Prod.ext (Complex.ext rfl (by simpa using hre.1.symm)) (Complex.ext rfl (by simpa using hre.2.1.symm))
    have hr := ((d.hW i).2.2.1 ((x : ℂ), (w : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hw)).2.1
    dsimp [WR]; rw [hq_eq]; dsimp [W]; rw [hr]; simp
  have hγ_hw : ∀ i x, |h * γ_pos i x| < (3 / 2 : ℝ) * C ∧ |h * γ_neg i x| < (3 / 2 : ℝ) * C := fun i x => by
    have hp := (d.hγ i).2.2.1 x; have hn := (d.hγ i).2.2.2.2.2.2.2.2.2.1 x
    have hhp : |γ_pos i x| ≤ C / h + 3 * C := by
      have ht := abs_add_le (γ_pos i x - C / h) (C / h); rw [sub_add_cancel, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    have hhn : |γ_neg i x| ≤ C / h + 3 * C := by
      have ht := abs_add_le (γ_neg i x - (-(C / h))) (-(C / h)); rw [sub_add_cancel, abs_neg, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    rw [abs_mul, abs_mul, abs_of_pos hh0]
    have hm : h * (C / h + 3 * C) = C + 3 * h * C := by field_simp [hh0.ne']
    exact ⟨by nlinarith [d.hh64, hC0, hh0], by nlinarith [d.hh64, hC0, hh0]⟩
  have hη_all : ∀ i : Bool, ∃ η_pos η_neg : ℝ → ℝ,
      Continuous η_pos ∧ (∀ x, η_pos (x + 1) = η_pos x) ∧
      (∀ t, (WR i (t, γ_pos i t)).2 = η_pos (WR i (t, γ_pos i t)).1) ∧
      (∀ x', ∃ t, WR i (t, γ_pos i t) = (x', η_pos x')) ∧
      (∀ x', |η_pos x' - C / h| ≤ 4 * C) ∧
      Continuous η_neg ∧ (∀ x, η_neg (x + 1) = η_neg x) ∧
      (∀ t, (WR i (t, γ_neg i t)).2 = η_neg (WR i (t, γ_neg i t)).1) ∧
      (∀ x', ∃ t, WR i (t, γ_neg i t) = (x', η_neg x')) ∧
      (∀ x', |η_neg x' - (-(C / h))| ≤ 4 * C) := fun i => by
    have hU : IsOpen { q : ℝ × ℝ | |h * q.2| < 2 * C } :=
      isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const
    obtain ⟨η_p, hηp_c, hηp_per, hηp_eq, hηp_surj⟩ := pushforward_graph_of_deriv_ge (F := WR i) (γ := γ_pos i)
      (fun t => ((hW_cont i).continuousAt (hU.mem_nhds (by show |h * γ_pos i t| < 2 * C; linarith [(hγ_hw i t).1]))).comp
        (continuous_id.continuousAt.prodMk ((d.hγ i).1.continuousAt)))
      (hWR_per i) (d.hγ i).2.1 (d.hγ i).2.2.2.2.2.1
    obtain ⟨η_n, hηn_c, hηn_per, hηn_eq, hηn_surj⟩ := pushforward_graph_of_deriv_ge (F := WR i) (γ := γ_neg i)
      (fun t => ((hW_cont i).continuousAt (hU.mem_nhds (by show |h * γ_neg i t| < 2 * C; linarith [(hγ_hw i t).2]))).comp
        (continuous_id.continuousAt.prodMk ((d.hγ i).2.2.2.2.2.2.2.1.continuousAt)))
      (hWR_per i) (d.hγ i).2.2.2.2.2.2.2.2.1 (d.hγ i).2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨η_p, η_n, hηp_c, hηp_per, hηp_eq, hηp_surj, fun x' => ?_, hηn_c, hηn_per, hηn_eq, hηn_surj, fun x' => ?_⟩
    · obtain ⟨t, ht⟩ := hηp_surj x'
      have h1 := ((d.hW i).2.1 t (γ_pos i t) (by linarith [(hγ_hw i t).1])).2.2
      have h2 := (d.hγ i).2.2.1 t
      have hη_v : η_p x' = (WR i (t, γ_pos i t)).2 := (congrArg Prod.snd ht).symm
      rw [hη_v]
      have htri := abs_add_le ((WR i (t, γ_pos i t)).2 - γ_pos i t) (γ_pos i t - C / h)
      rw [sub_add_sub_cancel] at htri; dsimp [WR] at htri; linarith
    · obtain ⟨t, ht⟩ := hηn_surj x'
      have h1 := ((d.hW i).2.1 t (γ_neg i t) (by linarith [(hγ_hw i t).2])).2.2
      have h2 := (d.hγ i).2.2.2.2.2.2.2.2.2.1 t
      have hη_v : η_n x' = (WR i (t, γ_neg i t)).2 := (congrArg Prod.snd ht).symm
      rw [hη_v]
      have htri := abs_add_le ((WR i (t, γ_neg i t)).2 - γ_neg i t) (γ_neg i t - (-(C / h)))
      rw [sub_add_sub_cancel] at htri; dsimp [WR] at htri; linarith
  choose η_pos η_neg hη_p using hη_all
  have hη_hw : ∀ i x, |h * η_pos i x| < (3 / 2 : ℝ) * C ∧ |h * η_neg i x| < (3 / 2 : ℝ) * C := fun i x => by
    have hp := (hη_p i).2.2.2.2.1 x; have hn := (hη_p i).2.2.2.2.2.2.2.2.2 x
    have hhp : |η_pos i x| ≤ C / h + 4 * C := by
      have ht := abs_add_le (η_pos i x - C / h) (C / h); rw [sub_add_cancel, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    have hhn : |η_neg i x| ≤ C / h + 4 * C := by
      have ht := abs_add_le (η_neg i x - (-(C / h))) (-(C / h)); rw [sub_add_cancel, abs_neg, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    rw [abs_mul, abs_mul, abs_of_pos hh0]
    have hm : h * (C / h + 4 * C) = C + 4 * h * C := by field_simp [hh0.ne']
    exact ⟨by nlinarith [d.hh64, hC0, hh0], by nlinarith [d.hh64, hC0, hh0]⟩
  refine ⟨η_pos, η_neg, hη_p, fun i x w hlo hhi => ?_, fun i x' w' hlo hhi => ?_⟩
  · have hw_in : ∀ u ∈ Ioo (γ_neg i x) (γ_pos i x), |h * u| < (3 / 2 : ℝ) * C := fun u hu =>
      strip_hw_between hh0 (hγ_hw i x).2 (hγ_hw i x).1 hu.1 hu.2
    have h0_mem : (0 : ℝ) ∈ Ioo (γ_neg i x) (γ_pos i x) :=
      ⟨by linarith [(abs_le.mp ((d.hγ i).2.2.2.2.2.2.2.2.2.1 x)).2],
       by linarith [(abs_le.mp ((d.hγ i).2.2.1 x)).1]⟩
    have hW0_bd : |(WR i (x, 0)).2| ≤ C / 2 := by
      have := ((d.hW i).2.1 x 0 (by simp; linarith)).2.2; simpa [WR] using this
    have hcont_w : ContinuousOn (fun u => WR i (x, u)) (Ioo (γ_neg i x) (γ_pos i x)) :=
      (hW_cont i).comp (continuous_const.prodMk continuous_id).continuousOn fun u hu => by show |h * u| < 2 * C; linarith [hw_in u hu]
    refine ⟨?_, ?_⟩
    · have hlt := ivt_strict_neg_on_Ioo (φ := fun u => η_neg i (WR i (x, u)).1 - (WR i (x, u)).2)
        (((hη_p i).2.2.2.2.2.1.comp_continuousOn (continuous_fst.comp_continuousOn hcont_w)).sub
          (continuous_snd.comp_continuousOn hcont_w))
        (fun u hu h0 => by
          have heq : (WR i (x, u)).2 = η_neg i (WR i (x, u)).1 := by linarith
          obtain ⟨t, ht⟩ := (hη_p i).2.2.2.2.2.2.2.2.1 (WR i (x, u)).1
          have hW_eq : WR i (t, γ_neg i t) = WR i (x, u) := by rw [ht]; exact Prod.ext rfl heq.symm
          have hinv := congrArg (WR_inv i) hW_eq
          rw [hWR_inv_left i t (γ_neg i t) (by linarith [(hγ_hw i t).2]),
            hWR_inv_left i x u (by linarith [hw_in u hu])] at hinv
          have htx : t = x := congrArg Prod.fst hinv
          have htu : γ_neg i t = u := congrArg Prod.snd hinv
          rw [htx] at htu; linarith [hu.1])
        h0_mem (by linarith [(abs_le.mp ((hη_p i).2.2.2.2.2.2.2.2.2 (WR i (x, 0)).1)).2, (abs_le.mp hW0_bd).1])
        w ⟨hlo, hhi⟩
      linarith
    · have hlt := ivt_strict_neg_on_Ioo (φ := fun u => (WR i (x, u)).2 - η_pos i (WR i (x, u)).1)
        ((continuous_snd.comp_continuousOn hcont_w).sub
          ((hη_p i).1.comp_continuousOn (continuous_fst.comp_continuousOn hcont_w)))
        (fun u hu h0 => by
          have heq : (WR i (x, u)).2 = η_pos i (WR i (x, u)).1 := by linarith
          obtain ⟨t, ht⟩ := (hη_p i).2.2.2.1 (WR i (x, u)).1
          have hW_eq : WR i (t, γ_pos i t) = WR i (x, u) := by rw [ht]; exact Prod.ext rfl heq.symm
          have hinv := congrArg (WR_inv i) hW_eq
          rw [hWR_inv_left i t (γ_pos i t) (by linarith [(hγ_hw i t).1]),
            hWR_inv_left i x u (by linarith [hw_in u hu])] at hinv
          have htx : t = x := congrArg Prod.fst hinv
          have htu : γ_pos i t = u := congrArg Prod.snd hinv
          rw [htx] at htu; linarith [hu.2])
        h0_mem (by linarith [(abs_le.mp ((hη_p i).2.2.2.2.1 (WR i (x, 0)).1)).1, (abs_le.mp hW0_bd).2])
        w ⟨hlo, hhi⟩
      linarith
  · have hw_in : ∀ u ∈ Ioo (η_neg i x') (η_pos i x'), |h * u| < (3 / 2 : ℝ) * C := fun u hu =>
      strip_hw_between hh0 (hη_hw i x').2 (hη_hw i x').1 hu.1 hu.2
    have h0_mem : (0 : ℝ) ∈ Ioo (η_neg i x') (η_pos i x') :=
      ⟨by linarith [(abs_le.mp ((hη_p i).2.2.2.2.2.2.2.2.2 x')).2],
       by linarith [(abs_le.mp ((hη_p i).2.2.2.2.1 x')).1]⟩
    have hW0_bd : |(WR_inv i (x', 0)).2| ≤ C / 2 := by
      have := ((d.hW i).2.2.2.1 x' 0 (by simp; linarith)).2.2; simpa [WR_inv] using this
    have hcont_w : ContinuousOn (fun u => WR_inv i (x', u)) (Ioo (η_neg i x') (η_pos i x')) :=
      (hWinv_cont i).comp (continuous_const.prodMk continuous_id).continuousOn fun u hu => by show |h * u| < 2 * C; linarith [hw_in u hu]
    refine ⟨?_, ?_⟩
    · have hlt := ivt_strict_neg_on_Ioo (φ := fun u => γ_neg i (WR_inv i (x', u)).1 - (WR_inv i (x', u)).2)
        (((d.hγ i).2.2.2.2.2.2.2.1.comp_continuousOn (continuous_fst.comp_continuousOn hcont_w)).sub
          (continuous_snd.comp_continuousOn hcont_w))
        (fun u hu h0 => by
          set p := WR_inv i (x', u)
          have hp2 : p.2 = γ_neg i p.1 := by linarith
          have hW_p : WR i (p.1, γ_neg i p.1) = (x', u) := by
            rw [← hp2]; exact hWR_inv_right i x' u (by linarith [hw_in u hu])
          have hη_eq := (hη_p i).2.2.2.2.2.2.2.1 p.1
          rw [hW_p] at hη_eq; linarith [hu.1])
        h0_mem (by linarith [(abs_le.mp ((d.hγ i).2.2.2.2.2.2.2.2.2.1 (WR_inv i (x', 0)).1)).2, (abs_le.mp hW0_bd).1])
        w' ⟨hlo, hhi⟩
      linarith
    · have hlt := ivt_strict_neg_on_Ioo (φ := fun u => (WR_inv i (x', u)).2 - γ_pos i (WR_inv i (x', u)).1)
        ((continuous_snd.comp_continuousOn hcont_w).sub
          ((d.hγ i).1.comp_continuousOn (continuous_fst.comp_continuousOn hcont_w)))
        (fun u hu h0 => by
          set p := WR_inv i (x', u)
          have hp2 : p.2 = γ_pos i p.1 := by linarith
          have hW_p : WR i (p.1, γ_pos i p.1) = (x', u) := by
            rw [← hp2]; exact hWR_inv_right i x' u (by linarith [hw_in u hu])
          have hη_eq := (hη_p i).2.2.1 p.1
          rw [hW_p] at hη_eq; linarith [hu.2])
        h0_mem (by linarith [(abs_le.mp ((d.hγ i).2.2.1 (WR_inv i (x', 0)).1)).1, (abs_le.mp hW0_bd).2])
        w' ⟨hlo, hhi⟩
      linarith

/-- Forward and backward delay confinement between `η_±` and `γ_±` off `w = 0`. -/
private lemma collar_delay_confinement {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    {γ_pos γ_neg η_pos η_neg : Bool → ℝ → ℝ} {W_inv : Bool → ℂ × ℂ → ℂ × ℂ}
    (d : CollarConfData pack ρ₂_s loc K b_k C γ_pos γ_neg W_inv)
    (hη_p : ∀ i : Bool,
      let WR : ℝ × ℝ → ℝ × ℝ := fun q =>
        ((kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))).1.re,
         (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ))).2.re)
      Continuous (η_pos i) ∧ (∀ x, η_pos i (x + 1) = η_pos i x) ∧
      (∀ t, (WR (t, γ_pos i t)).2 = η_pos i (WR (t, γ_pos i t)).1) ∧
      (∀ x', ∃ t, WR (t, γ_pos i t) = (x', η_pos i x')) ∧
      (∀ x', |η_pos i x' - C / Splitting.R01.hSaddle K| ≤ 4 * C) ∧
      Continuous (η_neg i) ∧ (∀ x, η_neg i (x + 1) = η_neg i x) ∧
      (∀ t, (WR (t, γ_neg i t)).2 = η_neg i (WR (t, γ_neg i t)).1) ∧
      (∀ x', ∃ t, WR (t, γ_neg i t) = (x', η_neg i x')) ∧
      (∀ x', |η_neg i x' - (-(C / Splitting.R01.hSaddle K))| ≤ 4 * C)) :
    (∀ i x' w', w' ≠ 0 → η_neg i x' < w' → w' < η_pos i x' →
      let j := if 0 < w' then i else !i
      let x'' := x' + delayReal pack ρ₂_s loc K b_k i w'
      γ_neg j x'' < w' ∧ w' < γ_pos j x'') ∧
    (∀ j x w, w ≠ 0 → γ_neg j x < w → w < γ_pos j x →
      let i := if 0 < w then j else !j
      let x' := x - delayReal pack ρ₂_s loc K b_k j w
      η_neg i x' < w ∧ w < η_pos i x') := by
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC4]
  have hCh_big : 16 * C < C / h := by rw [lt_div_iff₀ hh0]; nlinarith [d.hh64, hC0]
  let W : Bool → ℂ × ℂ → ℂ × ℂ := fun i => kickMap pack ρ₂_s loc K (sheetSign i) b_k
  let WR : Bool → ℝ × ℝ → ℝ × ℝ := fun i q => ((W i ((q.1 : ℂ), (q.2 : ℂ))).1.re, (W i ((q.1 : ℂ), (q.2 : ℂ))).2.re)
  have hW_cont : ∀ i : Bool, ContinuousOn (WR i) { q : ℝ × ℝ | |h * q.2| < 2 * C } := fun i q hq => by
    have hd := ((d.hW i).1 ((q.1 : ℂ), (q.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq.le)).1.continuousAt
    have hin : ContinuousAt (fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) q :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun r : ℝ × ℝ => W i ((r.1 : ℂ), (r.2 : ℂ))) q :=
      ContinuousAt.comp (g := W i) (f := fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) hd hin
    exact ((Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp hc)).prodMk
      (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hc))).continuousWithinAt
  have hWR_per : ∀ i x w, WR i (x + 1, w) = ((WR i (x, w)).1 + 1, (WR i (x, w)).2) := fun i x w => by
    dsimp [WR, W]; rw [Complex.ofReal_add, Complex.ofReal_one,
      kickMap_add_one pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))]; simp
  have hγ_hw : ∀ i x, |h * γ_pos i x| < (3 / 2 : ℝ) * C ∧ |h * γ_neg i x| < (3 / 2 : ℝ) * C := fun i x => by
    have hp := (d.hγ i).2.2.1 x; have hn := (d.hγ i).2.2.2.2.2.2.2.2.2.1 x
    have hhp : |γ_pos i x| ≤ C / h + 3 * C := by
      have ht := abs_add_le (γ_pos i x - C / h) (C / h); rw [sub_add_cancel, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    have hhn : |γ_neg i x| ≤ C / h + 3 * C := by
      have ht := abs_add_le (γ_neg i x - (-(C / h))) (-(C / h)); rw [sub_add_cancel, abs_neg, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    rw [abs_mul, abs_mul, abs_of_pos hh0]
    have hm : h * (C / h + 3 * C) = C + 3 * h * C := by field_simp [hh0.ne']
    exact ⟨by nlinarith [d.hh64, hC0, hh0], by nlinarith [d.hh64, hC0, hh0]⟩
  have hη_hw : ∀ i x, |h * η_pos i x| < (3 / 2 : ℝ) * C ∧ |h * η_neg i x| < (3 / 2 : ℝ) * C := fun i x => by
    have hp := (hη_p i).2.2.2.2.1 x; have hn := (hη_p i).2.2.2.2.2.2.2.2.2 x
    have hhp : |η_pos i x| ≤ C / h + 4 * C := by
      have ht := abs_add_le (η_pos i x - C / h) (C / h); rw [sub_add_cancel, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    have hhn : |η_neg i x| ≤ C / h + 4 * C := by
      have ht := abs_add_le (η_neg i x - (-(C / h))) (-(C / h)); rw [sub_add_cancel, abs_neg, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    rw [abs_mul, abs_mul, abs_of_pos hh0]
    have hm : h * (C / h + 4 * C) = C + 4 * h * C := by field_simp [hh0.ne']
    exact ⟨by nlinarith [d.hh64, hC0, hh0], by nlinarith [d.hh64, hC0, hh0]⟩
  have hR1_eq : ∀ (i : Bool) (γ : ℝ → ℝ) (t : ℝ), |h * γ t| < (3 / 2 : ℝ) * C →
      (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ t : ℂ))).1.re =
        (WR i (t, γ t)).1 + delayReal pack ρ₂_s loc K b_k i (WR i (t, γ t)).2 := fun i γ t hγt => by
    have hre := (d.hW i).2.1 t (γ t) (by linarith)
    have hq_eq : (W i ((t : ℂ), (γ t : ℂ))).2 = ((WR i (t, γ t)).2 : ℂ) := Complex.ext rfl (by simpa using hre.2.1)
    dsimp [sectionLiftStep, delayMap, delayReal, WR, W] at hq_eq ⊢
    conv_lhs => rw [hq_eq]
  have hη_bd : ∀ i x', |η_pos i x' - C / h| ≤ 4 * C ∧ |η_neg i x' - (-(C / h))| ≤ 4 * C := fun i x' =>
    ⟨(hη_p i).2.2.2.2.1 x', (hη_p i).2.2.2.2.2.2.2.2.2 x'⟩
  have hγ_bd : ∀ i x, |γ_pos i x - C / h| ≤ 3 * C ∧ |γ_neg i x - (-(C / h))| ≤ 3 * C := fun i x =>
    ⟨(d.hγ i).2.2.1 x, (d.hγ i).2.2.2.2.2.2.2.2.2.1 x⟩
  have hU_P : IsOpen { u : ℝ | u ≠ 0 ∧ |h * u| < 2 * C } :=
    isOpen_ne.inter (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const)
  have hU_W : IsOpen { q : ℝ × ℝ | |h * q.2| < 2 * C } :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const
  refine ⟨fun i x' w' hw'_ne hlo hhi => ?_, fun j x w hw_ne hlo hhi => ?_⟩
  · rcases lt_or_gt_of_ne hw'_ne with hw_neg | hw_pos
    · simp only [not_lt.mpr hw_neg.le, ↓reduceIte]
      refine ⟨?_, by linarith [(abs_le.mp (hγ_bd (!i) (x' + delayReal pack ρ₂_s loc K b_k i w')).1).1]⟩
      have hsub_P : Ioo (η_neg i x') 0 ⊆ { u : ℝ | u ≠ 0 ∧ |h * u| < 2 * C } := fun u hu =>
        ⟨hu.2.ne, by linarith [strip_hw_between hh0 (hη_hw i x').2 (by simp; positivity) hu.1 hu.2]⟩
      have hmid : -(C / (2 * h)) ∈ Ioo (η_neg i x') 0 :=
        ⟨by linarith [(abs_le.mp (hη_bd i x').2).2, show C / (2 * h) = (C / h) / 2 by ring],
         neg_lt_zero.mpr (by positivity)⟩
      have hR_cont : Continuous (fun t : ℝ => (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ_neg i t : ℂ))).1.re) := by
        have heq : (fun t : ℝ => (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ_neg i t : ℂ))).1.re) =
            fun t => (WR i (t, γ_neg i t)).1 + delayReal pack ρ₂_s loc K b_k i (WR i (t, γ_neg i t)).2 :=
          funext fun t => hR1_eq i (γ_neg i) t (hγ_hw i t).2
        rw [heq]; refine continuous_iff_continuousAt.mpr fun t => ?_
        have hcW : ContinuousAt (fun s => WR i (s, γ_neg i s)) t :=
          ((hW_cont i).continuousAt (hU_W.mem_nhds (by show |h * γ_neg i t| < 2 * C; linarith [(hγ_hw i t).2]))).comp
            (continuous_id.continuousAt.prodMk (d.hγ i).2.2.2.2.2.2.2.1.continuousAt)
        have hW2_in : (WR i (t, γ_neg i t)).2 ∈ { u : ℝ | u ≠ 0 ∧ |h * u| < 2 * C } := by
          refine ⟨((d.hγ i).2.2.2.2.2.2.2.2.2.2.1 t).ne, ?_⟩
          rw [(hη_p i).2.2.2.2.2.2.2.1 t]; linarith [(hη_hw i (WR i (t, γ_neg i t)).1).2]
        have hc1 : ContinuousAt (fun s => (WR i (s, γ_neg i s)).1) t :=
          ContinuousAt.comp (g := Prod.fst) (f := fun s => WR i (s, γ_neg i s)) continuous_fst.continuousAt hcW
        have hc2 : ContinuousAt (fun s => (WR i (s, γ_neg i s)).2) t :=
          ContinuousAt.comp (g := Prod.snd) (f := fun s => WR i (s, γ_neg i s)) continuous_snd.continuousAt hcW
        exact hc1.add (ContinuousAt.comp (g := fun u => delayReal pack ρ₂_s loc K b_k i u)
          (f := fun s => (WR i (s, γ_neg i s)).2) ((d.hP_cont i).continuousAt (hU_P.mem_nhds hW2_in)) hc2)
      have hR_per : ∀ t : ℝ, (sectionLiftStep pack ρ₂_s loc K b_k i (((t + 1 : ℝ) : ℂ), (γ_neg i (t + 1) : ℂ))).1.re =
          (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ_neg i t : ℂ))).1.re + 1 := fun t => by
        rw [hR1_eq i (γ_neg i) (t + 1) (hγ_hw i (t + 1)).2, hR1_eq i (γ_neg i) t (hγ_hw i t).2,
          (d.hγ i).2.2.2.2.2.2.2.2.1 t, hWR_per]; ring
      have hR_surj := surj_of_deriv_ge_half hR_cont hR_per (d.hγ i).2.2.2.2.2.2.2.2.2.2.2.2.2
      have hlt := ivt_strict_neg_on_Ioo (φ := fun u => γ_neg (!i) (x' + delayReal pack ρ₂_s loc K b_k i u) - u)
        (((d.hγ (!i)).2.2.2.2.2.2.2.1.comp_continuousOn (continuousOn_const.add ((d.hP_cont i).mono hsub_P))).sub continuousOn_id)
        (fun u hu h0 => by
          have heq : u = γ_neg (!i) (x' + delayReal pack ρ₂_s loc K b_k i u) := by linarith
          obtain ⟨t, ht⟩ := hR_surj (x' + delayReal pack ρ₂_s loc K b_k i u)
          dsimp only at ht
          have hinv := (d.hγ i).2.2.2.2.2.2.2.2.2.2.2.1 t
          change (WR i (t, γ_neg i t)).2 = γ_neg (!i) (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ_neg i t : ℂ))).1.re at hinv
          rw [ht, ← heq] at hinv
          have hR1 := hR1_eq i (γ_neg i) t (hγ_hw i t).2
          rw [ht, hinv] at hR1
          have hx_eq : (WR i (t, γ_neg i t)).1 = x' := by linarith
          have hη_eq := (hη_p i).2.2.2.2.2.2.2.1 t
          rw [hx_eq, hinv] at hη_eq; linarith [hu.1])
        hmid (by linarith [(abs_le.mp (hγ_bd (!i) (x' + delayReal pack ρ₂_s loc K b_k i (-(C / (2 * h))))).2).2, show C / (2 * h) = (C / h) / 2 by ring])
        w' ⟨hlo, hw_neg⟩
      linarith
    · simp only [hw_pos, ↓reduceIte]
      refine ⟨by linarith [(abs_le.mp (hγ_bd i (x' + delayReal pack ρ₂_s loc K b_k i w')).2).2], ?_⟩
      have hsub_P : Ioo 0 (η_pos i x') ⊆ { u : ℝ | u ≠ 0 ∧ |h * u| < 2 * C } := fun u hu =>
        ⟨hu.1.ne', by linarith [strip_hw_between hh0 (by simp; positivity) (hη_hw i x').1 hu.1 hu.2]⟩
      have hmid : C / (2 * h) ∈ Ioo 0 (η_pos i x') :=
        ⟨by positivity, by linarith [(abs_le.mp (hη_bd i x').1).1, show C / (2 * h) = (C / h) / 2 by ring]⟩
      have hR_cont : Continuous (fun t : ℝ => (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ_pos i t : ℂ))).1.re) := by
        have heq : (fun t : ℝ => (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ_pos i t : ℂ))).1.re) =
            fun t => (WR i (t, γ_pos i t)).1 + delayReal pack ρ₂_s loc K b_k i (WR i (t, γ_pos i t)).2 :=
          funext fun t => hR1_eq i (γ_pos i) t (hγ_hw i t).1
        rw [heq]; refine continuous_iff_continuousAt.mpr fun t => ?_
        have hcW : ContinuousAt (fun s => WR i (s, γ_pos i s)) t :=
          ((hW_cont i).continuousAt (hU_W.mem_nhds (by show |h * γ_pos i t| < 2 * C; linarith [(hγ_hw i t).1]))).comp
            (continuous_id.continuousAt.prodMk (d.hγ i).1.continuousAt)
        have hW2_in : (WR i (t, γ_pos i t)).2 ∈ { u : ℝ | u ≠ 0 ∧ |h * u| < 2 * C } := by
          refine ⟨((d.hγ i).2.2.2.1 t).ne', ?_⟩
          rw [(hη_p i).2.2.1 t]; linarith [(hη_hw i (WR i (t, γ_pos i t)).1).1]
        have hc1 : ContinuousAt (fun s => (WR i (s, γ_pos i s)).1) t :=
          ContinuousAt.comp (g := Prod.fst) (f := fun s => WR i (s, γ_pos i s)) continuous_fst.continuousAt hcW
        have hc2 : ContinuousAt (fun s => (WR i (s, γ_pos i s)).2) t :=
          ContinuousAt.comp (g := Prod.snd) (f := fun s => WR i (s, γ_pos i s)) continuous_snd.continuousAt hcW
        exact hc1.add (ContinuousAt.comp (g := fun u => delayReal pack ρ₂_s loc K b_k i u)
          (f := fun s => (WR i (s, γ_pos i s)).2) ((d.hP_cont i).continuousAt (hU_P.mem_nhds hW2_in)) hc2)
      have hR_per : ∀ t : ℝ, (sectionLiftStep pack ρ₂_s loc K b_k i (((t + 1 : ℝ) : ℂ), (γ_pos i (t + 1) : ℂ))).1.re =
          (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ_pos i t : ℂ))).1.re + 1 := fun t => by
        rw [hR1_eq i (γ_pos i) (t + 1) (hγ_hw i (t + 1)).1, hR1_eq i (γ_pos i) t (hγ_hw i t).1,
          (d.hγ i).2.1 t, hWR_per]; ring
      have hR_surj := surj_of_deriv_ge_half hR_cont hR_per (d.hγ i).2.2.2.2.2.2.1
      have hlt := ivt_strict_neg_on_Ioo (φ := fun u => u - γ_pos i (x' + delayReal pack ρ₂_s loc K b_k i u))
        (continuousOn_id.sub ((d.hγ i).1.comp_continuousOn (continuousOn_const.add ((d.hP_cont i).mono hsub_P))))
        (fun u hu h0 => by
          have heq : u = γ_pos i (x' + delayReal pack ρ₂_s loc K b_k i u) := by linarith
          obtain ⟨t, ht⟩ := hR_surj (x' + delayReal pack ρ₂_s loc K b_k i u)
          dsimp only at ht
          have hinv := (d.hγ i).2.2.2.2.1 t
          change (WR i (t, γ_pos i t)).2 = γ_pos i (sectionLiftStep pack ρ₂_s loc K b_k i ((t : ℂ), (γ_pos i t : ℂ))).1.re at hinv
          rw [ht, ← heq] at hinv
          have hR1 := hR1_eq i (γ_pos i) t (hγ_hw i t).1
          rw [ht, hinv] at hR1
          have hx_eq : (WR i (t, γ_pos i t)).1 = x' := by linarith
          have hη_eq := (hη_p i).2.2.1 t
          rw [hx_eq, hinv] at hη_eq; linarith [hu.2])
        hmid (by linarith [(abs_le.mp (hγ_bd i (x' + delayReal pack ρ₂_s loc K b_k i (C / (2 * h)))).1).1, show C / (2 * h) = (C / h) / 2 by ring])
        w' ⟨hw_pos, hhi⟩
      linarith
  · have hP_sym : ∀ u : ℝ, delayReal pack ρ₂_s loc K b_k (if 0 < u then j else !j) u =
        delayReal pack ρ₂_s loc K b_k j u := fun u => by
      unfold delayReal; have := delayHolo_symm pack ρ₂_s loc K b_k j (w := (u : ℂ)); simpa using congrArg Complex.re this
    rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
    · simp only [not_lt.mpr hw_neg.le, ↓reduceIte]
      refine ⟨?_, by linarith [(abs_le.mp (hη_bd (!j) (x - delayReal pack ρ₂_s loc K b_k j w)).1).1]⟩
      have hsub_P : Ioo (γ_neg j x) 0 ⊆ { u : ℝ | u ≠ 0 ∧ |h * u| < 2 * C } := fun u hu =>
        ⟨hu.2.ne, by linarith [strip_hw_between hh0 (hγ_hw j x).2 (by simp; positivity) hu.1 hu.2]⟩
      have hmid : -(C / (2 * h)) ∈ Ioo (γ_neg j x) 0 :=
        ⟨by linarith [(abs_le.mp (hγ_bd j x).2).2, show C / (2 * h) = (C / h) / 2 by ring],
         neg_lt_zero.mpr (by positivity)⟩
      have hlt := ivt_strict_neg_on_Ioo (φ := fun u => η_neg (!j) (x - delayReal pack ρ₂_s loc K b_k j u) - u)
        (((hη_p (!j)).2.2.2.2.2.1.comp_continuousOn (continuousOn_const.sub ((d.hP_cont j).mono hsub_P))).sub continuousOn_id)
        (fun u hu h0 => by
          have heq : u = η_neg (!j) (x - delayReal pack ρ₂_s loc K b_k j u) := by linarith
          obtain ⟨t, ht⟩ := (hη_p (!j)).2.2.2.2.2.2.2.2.1 (x - delayReal pack ρ₂_s loc K b_k j u)
          dsimp only at ht
          have hW_u : WR (!j) (t, γ_neg (!j) t) = (x - delayReal pack ρ₂_s loc K b_k j u, u) := by
            dsimp [WR, W]; rw [ht, ← heq]
          have hR1 := hR1_eq (!j) (γ_neg (!j)) t (hγ_hw (!j) t).2
          rw [hW_u] at hR1
          have hPs : delayReal pack ρ₂_s loc K b_k (!j) u = delayReal pack ρ₂_s loc K b_k j u := by
            have := hP_sym u; simp only [not_lt.mpr hu.2.le, ↓reduceIte] at this; exact this
          rw [hPs, sub_add_cancel] at hR1
          have hinv := (d.hγ (!j)).2.2.2.2.2.2.2.2.2.2.2.1 t
          simp only [Bool.not_not] at hinv; rw [hR1] at hinv
          have hR2 : (sectionLiftStep pack ρ₂_s loc K b_k (!j) ((t : ℂ), (γ_neg (!j) t : ℂ))).2.re = u :=
            congrArg Prod.snd hW_u
          rw [hR2] at hinv; linarith [hu.1])
        hmid (by linarith [(abs_le.mp (hη_bd (!j) (x - delayReal pack ρ₂_s loc K b_k j (-(C / (2 * h))))).2).2, show C / (2 * h) = (C / h) / 2 by ring])
        w ⟨hlo, hw_neg⟩
      linarith
    · simp only [hw_pos, ↓reduceIte]
      refine ⟨by linarith [(abs_le.mp (hη_bd j (x - delayReal pack ρ₂_s loc K b_k j w)).2).2], ?_⟩
      have hsub_P : Ioo 0 (γ_pos j x) ⊆ { u : ℝ | u ≠ 0 ∧ |h * u| < 2 * C } := fun u hu =>
        ⟨hu.1.ne', by linarith [strip_hw_between hh0 (by simp; positivity) (hγ_hw j x).1 hu.1 hu.2]⟩
      have hmid : C / (2 * h) ∈ Ioo 0 (γ_pos j x) :=
        ⟨by positivity, by linarith [(abs_le.mp (hγ_bd j x).1).1, show C / (2 * h) = (C / h) / 2 by ring]⟩
      have hlt := ivt_strict_neg_on_Ioo (φ := fun u => u - η_pos j (x - delayReal pack ρ₂_s loc K b_k j u))
        (continuousOn_id.sub ((hη_p j).1.comp_continuousOn (continuousOn_const.sub ((d.hP_cont j).mono hsub_P))))
        (fun u hu h0 => by
          have heq : u = η_pos j (x - delayReal pack ρ₂_s loc K b_k j u) := by linarith
          obtain ⟨t, ht⟩ := (hη_p j).2.2.2.1 (x - delayReal pack ρ₂_s loc K b_k j u)
          dsimp only at ht
          have hW_u : WR j (t, γ_pos j t) = (x - delayReal pack ρ₂_s loc K b_k j u, u) := by
            dsimp [WR, W]; rw [ht, ← heq]
          have hR1 := hR1_eq j (γ_pos j) t (hγ_hw j t).1
          rw [hW_u, sub_add_cancel] at hR1
          have hinv := (d.hγ j).2.2.2.2.1 t
          rw [hR1] at hinv
          have hR2 : (sectionLiftStep pack ρ₂_s loc K b_k j ((t : ℂ), (γ_pos j t : ℂ))).2.re = u :=
            congrArg Prod.snd hW_u
          rw [hR2] at hinv; linarith [hu.2])
        hmid (by linarith [(abs_le.mp (hη_bd j (x - delayReal pack ρ₂_s loc K b_k j (C / (2 * h)))).1).1, show C / (2 * h) = (C / h) / 2 by ring])
        w ⟨hw_pos, hhi⟩
      linarith

/-- Full pointwise collar trapping, reversal-invariance, and two-sided return invariance for
`A_coord := Ω_trap ∩ {w ≠ 0} ∩ coordRev ⁻¹' Ω_trap`. -/
theorem collar_trapped_region_pointwise {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    {γ_pos γ_neg : Bool → ℝ → ℝ} {W_inv : Bool → ℂ × ℂ → ℂ × ℂ}
    (d : CollarConfData pack ρ₂_s loc K b_k C γ_pos γ_neg W_inv) :
    let h := Splitting.R01.hSaddle K
    let R_c := coordReturn pack ρ₂_s loc K b_k C
    let R_inv := coordReturnInv pack ρ₂_s loc K b_k C W_inv
    let J_c := coordRev pack ρ₂_s loc K b_k C
    let Ω_trap : Set (Bool × ℝ × ℝ) := { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ γ_neg p.1 p.2.1 < p.2.2 ∧ p.2.2 < γ_pos p.1 p.2.1 }
    let A_coord : Set (Bool × ℝ × ℝ) := { p | p ∈ Ω_trap ∧ p.2.2 ≠ 0 ∧ J_c p ∈ Ω_trap }
    (∀ i : Bool, ∀ x ∈ Ico (0 : ℝ) 1, ∀ w : ℝ, w ≠ 0 → |w| < C / h - 3 * C → (i, x, w) ∈ A_coord) ∧
    (∀ p ∈ A_coord, p.2.1 ∈ Ico (0 : ℝ) 1 ∧ p.2.2 ≠ 0 ∧ |p.2.2| < C / h + 3 * C ∧ |h * p.2.2| < (3 / 2 : ℝ) * C) ∧
    (∀ p ∈ A_coord, J_c p ∈ A_coord ∧ J_c (J_c p) = p) ∧
    (∀ p ∈ A_coord,
      let w' := (kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re
      |h * w'| < (3 / 2 : ℝ) * C ∧
      (w' ≠ 0 → R_c p ∈ A_coord ∧ R_inv (R_c p) = p ∧ J_c (R_c p) = R_inv (J_c p) ∧ R_c (J_c (R_c p)) = J_c p)) ∧
    (∀ q ∈ A_coord,
      let w_b := (R_inv q).2.2
      |h * w_b| < (3 / 2 : ℝ) * C ∧
      (w_b ≠ 0 → R_inv q ∈ A_coord ∧ R_c (R_inv q) = q ∧ J_c (R_inv q) = R_c (J_c q))) := by
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC4]
  let W : Bool → ℂ × ℂ → ℂ × ℂ := fun i => kickMap pack ρ₂_s loc K (sheetSign i) b_k
  let WR : Bool → ℝ × ℝ → ℝ × ℝ := fun i q => ((W i ((q.1 : ℂ), (q.2 : ℂ))).1.re, (W i ((q.1 : ℂ), (q.2 : ℂ))).2.re)
  let WR_inv : Bool → ℝ × ℝ → ℝ × ℝ := fun i q => ((W_inv i ((q.1 : ℂ), (q.2 : ℂ))).1.re, (W_inv i ((q.1 : ℂ), (q.2 : ℂ))).2.re)
  obtain ⟨η_pos, η_neg, hη_p, hW_conf, hWinv_conf⟩ := collar_kick_confinement d
  obtain ⟨hT_conf, hTinv_conf⟩ := collar_delay_confinement d hη_p
  set R_c := coordReturn pack ρ₂_s loc K b_k C
  set R_inv := coordReturnInv pack ρ₂_s loc K b_k C W_inv
  set J_c := coordRev pack ρ₂_s loc K b_k C
  let Ω_trap : Set (Bool × ℝ × ℝ) := { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ γ_neg p.1 p.2.1 < p.2.2 ∧ p.2.2 < γ_pos p.1 p.2.1 }
  let A_coord : Set (Bool × ℝ × ℝ) := { p | p ∈ Ω_trap ∧ p.2.2 ≠ 0 ∧ J_c p ∈ Ω_trap }
  have hγ_hw : ∀ i x, |h * γ_pos i x| < (3 / 2 : ℝ) * C ∧ |h * γ_neg i x| < (3 / 2 : ℝ) * C := fun i x => by
    have hp := (d.hγ i).2.2.1 x; have hn := (d.hγ i).2.2.2.2.2.2.2.2.2.1 x
    have hhp : |γ_pos i x| ≤ C / h + 3 * C := by
      have ht := abs_add_le (γ_pos i x - C / h) (C / h); rw [sub_add_cancel, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    have hhn : |γ_neg i x| ≤ C / h + 3 * C := by
      have ht := abs_add_le (γ_neg i x - (-(C / h))) (-(C / h)); rw [sub_add_cancel, abs_neg, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    rw [abs_mul, abs_mul, abs_of_pos hh0]
    have hm : h * (C / h + 3 * C) = C + 3 * h * C := by field_simp [hh0.ne']
    exact ⟨by nlinarith [d.hh64, hC0, hh0], by nlinarith [d.hh64, hC0, hh0]⟩
  have hη_hw : ∀ i x, |h * η_pos i x| < (3 / 2 : ℝ) * C ∧ |h * η_neg i x| < (3 / 2 : ℝ) * C := fun i x => by
    have hp := (hη_p i).2.2.2.2.1 x; have hn := (hη_p i).2.2.2.2.2.2.2.2.2 x
    have hhp : |η_pos i x| ≤ C / h + 4 * C := by
      have ht := abs_add_le (η_pos i x - C / h) (C / h); rw [sub_add_cancel, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    have hhn : |η_neg i x| ≤ C / h + 4 * C := by
      have ht := abs_add_le (η_neg i x - (-(C / h))) (-(C / h)); rw [sub_add_cancel, abs_neg, abs_of_pos (div_pos hC0 hh0)] at ht; linarith
    rw [abs_mul, abs_mul, abs_of_pos hh0]
    have hm : h * (C / h + 4 * C) = C + 4 * h * C := by field_simp [hh0.ne']
    exact ⟨by nlinarith [d.hh64, hC0, hh0], by nlinarith [d.hh64, hC0, hh0]⟩
  have hΩ_hw : ∀ p ∈ Ω_trap, |p.2.2| < C / h + 3 * C ∧ |h * p.2.2| < (3 / 2 : ℝ) * C := fun p hp =>
    ⟨abs_lt.mpr ⟨by linarith [(abs_le.mp ((d.hγ p.1).2.2.2.2.2.2.2.2.2.1 p.2.1)).1, hp.2.1],
      by linarith [(abs_le.mp ((d.hγ p.1).2.2.1 p.2.1)).2, hp.2.2]⟩,
     strip_hw_between hh0 (hγ_hw p.1 p.2.1).2 (hγ_hw p.1 p.2.1).1 hp.2.1 hp.2.2⟩
  have hR_Ω : ∀ p ∈ Ω_trap,
      let w' := (W p.1 ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re
      |h * w'| < (3 / 2 : ℝ) * C ∧ (w' ≠ 0 → R_c p ∈ Ω_trap) := fun p hp => by
    have hwc := hW_conf p.1 p.2.1 p.2.2 hp.2.1 hp.2.2
    have hw'_bd : |h * (WR p.1 (p.2.1, p.2.2)).2| < (3 / 2 : ℝ) * C :=
      strip_hw_between hh0 (hη_hw p.1 _).2 (hη_hw p.1 _).1 hwc.1 hwc.2
    refine ⟨hw'_bd, fun hw'_ne => ?_⟩
    have hTc := hT_conf p.1 (WR p.1 (p.2.1, p.2.2)).1 (WR p.1 (p.2.1, p.2.2)).2 hw'_ne hwc.1 hwc.2
    have hp_hw : |Splitting.R01.hSaddle K * p.2.2| < 2 * C := by linarith [(hΩ_hw p hp).2]
    have hcut := delayCut_of_ne_lt (pack := pack) (ρ₂_s := ρ₂_s) (loc := loc) (K := K) (b_k := b_k) (C := C)
      (i := p.1) hw'_ne (by linarith : |Splitting.R01.hSaddle K * (WR p.1 (p.2.1, p.2.2)).2| < 2 * C)
    have hfx : Int.fract (Int.fract (WR p.1 (p.2.1, p.2.2)).1 + delayReal pack ρ₂_s loc K b_k p.1 (WR p.1 (p.2.1, p.2.2)).2) =
        Int.fract ((WR p.1 (p.2.1, p.2.2)).1 + delayReal pack ρ₂_s loc K b_k p.1 (WR p.1 (p.2.1, p.2.2)).2) := by
      have h1 : Int.fract (WR p.1 (p.2.1, p.2.2)).1 + delayReal pack ρ₂_s loc K b_k p.1 (WR p.1 (p.2.1, p.2.2)).2 =
          (WR p.1 (p.2.1, p.2.2)).1 + delayReal pack ρ₂_s loc K b_k p.1 (WR p.1 (p.2.1, p.2.2)).2 +
          ((-⌊(WR p.1 (p.2.1, p.2.2)).1⌋ : ℤ) : ℝ) := by unfold Int.fract; push_cast; ring
      rw [h1, Int.fract_add_intCast]
    dsimp only [Ω_trap, R_c, coordReturn]; rw [coordKick_of_lt hp_hw]; dsimp only [coordDelay]
    change Int.fract (Int.fract (WR p.1 (p.2.1, p.2.2)).1 + delayCut pack ρ₂_s loc K b_k C p.1 (WR p.1 (p.2.1, p.2.2)).2) ∈ Ico 0 1 ∧ _
    rw [hcut, hfx]
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
    · rw [per_fract (d.hγ _).2.2.2.2.2.2.2.2.1]; exact hTc.1
    · rw [per_fract (d.hγ _).2.1]; exact hTc.2
  have hRinv_Ω : ∀ q ∈ Ω_trap, q.2.2 ≠ 0 →
      R_inv q ∈ Ω_trap ∧ |h * (R_inv q).2.2| < (3 / 2 : ℝ) * C := fun q hq hq_ne => by
    have hq_hw := (hΩ_hw q hq).2
    have hTc := hTinv_conf q.1 q.2.1 q.2.2 hq_ne hq.2.1 hq.2.2
    have hcut := delayCut_of_ne_lt (pack := pack) (ρ₂_s := ρ₂_s) (loc := loc) (K := K) (b_k := b_k) (C := C)
      (i := q.1) hq_ne (by linarith : |Splitting.R01.hSaddle K * q.2.2| < 2 * C)
    set j := if 0 < q.2.2 then q.1 else !q.1
    set x' := Int.fract (q.2.1 - delayReal pack ρ₂_s loc K b_k q.1 q.2.2)
    have hη_x' : η_neg j x' < q.2.2 ∧ q.2.2 < η_pos j x' := by
      dsimp [x']; rw [per_fract (hη_p j).2.1, per_fract (hη_p j).2.2.2.2.2.2.1]; exact hTc
    have hWc := hWinv_conf j x' q.2.2 hη_x'.1 hη_x'.2
    have hRinv_eq : R_inv q = (j, Int.fract (WR_inv j (x', q.2.2)).1, (WR_inv j (x', q.2.2)).2) := by
      dsimp only [R_inv, coordReturnInv]
      rw [coordKickInv_of_lt (by dsimp [coordDelayInv]; linarith : |Splitting.R01.hSaddle K * (coordDelayInv pack ρ₂_s loc K b_k C q).2.2| < 2 * C)]
      dsimp only [coordDelayInv]; rw [hcut]
    have hmem : R_inv q ∈ Ω_trap := by
      rw [hRinv_eq]; refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
      · rw [per_fract (d.hγ j).2.2.2.2.2.2.2.2.1]; exact hWc.1
      · rw [per_fract (d.hγ j).2.1]; exact hWc.2
    exact ⟨hmem, (hΩ_hw _ hmem).2⟩
  have hWinv_per_int : ∀ (i : Bool) (q : ℂ × ℂ) (m : ℤ), |q.1.im| ≤ 1 → ‖(h : ℂ) * q.2‖ ≤ 2 * C →
      W_inv i (q.1 + (m : ℂ), q.2) = ((W_inv i q).1 + (m : ℂ), (W_inv i q).2) := fun i q m h1 h2 => by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [← add_assoc, ((d.hW i).2.2.1 (q.1 + (n : ℂ), q.2) (by simpa using h1) h2).2.2, ih]; ext <;> ring
    | pred n ih =>
      push_cast at ih ⊢
      have hsh := ((d.hW i).2.2.1 (q.1 - (n : ℂ) - 1, q.2) (by simpa using h1) h2).2.2
      rw [show q.1 - (n : ℂ) - 1 + 1 = q.1 - (n : ℂ) by ring] at hsh
      have hq1 : q.1 + (-(n : ℂ) - 1) = q.1 - (n : ℂ) - 1 := by ring
      have hq2 : q.1 + -(n : ℂ) = q.1 - (n : ℂ) := by ring
      rw [hq2] at ih; rw [hq1]; rw [hsh] at ih
      have h1' := congrArg Prod.fst ih; dsimp only at h1'
      have h2' := congrArg Prod.snd ih; dsimp only at h2'
      exact Prod.ext (by linear_combination h1') h2'
  have hinv_left : ∀ p ∈ Ω_trap,
      (W p.1 ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re ≠ 0 → R_inv (R_c p) = p := fun p hp _ => by
    have hp_hw : |Splitting.R01.hSaddle K * p.2.2| < 2 * C := by linarith [(hΩ_hw p hp).2]
    have hw'_bd := (hR_Ω p hp).1
    dsimp only [R_inv, R_c, coordReturnInv, coordReturn]
    rw [coordDelayInv_left _ _ _ _ _ _ (by rw [coordKick_of_lt hp_hw]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)]
    have hre := (d.hW p.1).2.1 p.2.1 p.2.2 hp_hw.le
    exact coordKickInv_left hp.1 hp_hw (by linarith) ⟨hre.1, hre.2.1⟩ (hWinv_per_int p.1)
      ((d.hW p.1).1 ((p.2.1 : ℂ), (p.2.2 : ℂ)) (by simp)
        (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hp_hw.le)).2
  have hinv_right : ∀ q ∈ Ω_trap, q.2.2 ≠ 0 → R_c (R_inv q) = q := fun q hq hq_ne => by
    have hq_hw := (hΩ_hw q hq).2
    have hRinv := hRinv_Ω q hq hq_ne
    dsimp only [R_c, R_inv, coordReturn, coordReturnInv]
    set q' := coordDelayInv pack ρ₂_s loc K b_k C q
    have hq'_x : q'.2.1 ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hq'_hw : |Splitting.R01.hSaddle K * q'.2.2| < 2 * C := by dsimp [q', coordDelayInv]; linarith
    have hre := (d.hW q'.1).2.2.2.1 q'.2.1 q'.2.2 hq'_hw.le
    have hr := ((d.hW q'.1).2.2.1 ((q'.2.1 : ℂ), (q'.2.2 : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq'_hw.le)).2.1
    have hwb : |Splitting.R01.hSaddle K * (W_inv q'.1 ((q'.2.1 : ℂ), (q'.2.2 : ℂ))).2.re| < 2 * C := by
      have heq : (R_inv q).2.2 = (W_inv q'.1 ((q'.2.1 : ℂ), (q'.2.2 : ℂ))).2.re := by
        dsimp only [R_inv, coordReturnInv]; rw [coordKickInv_of_lt hq'_hw]
      rw [← heq]; linarith [hRinv.2]
    rw [coordKickInv_right hq'_x hq'_hw hwb ⟨hre.1, hre.2.1⟩ hr, coordDelayInv_right _ _ _ _ _ _ hq.1]
  refine ⟨fun i x hx w hw_ne hw_bd => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun q hq => ?_⟩
  · have hΩ_any : ∀ (i' : Bool) (x' : ℝ), x' ∈ Ico (0 : ℝ) 1 → (i', x', w) ∈ Ω_trap := fun i' x' hx' =>
      ⟨hx', by linarith [(abs_le.mp ((d.hγ i').2.2.2.2.2.2.2.2.2.1 x')).2, (abs_lt.mp hw_bd).1],
       by linarith [(abs_le.mp ((d.hγ i').2.2.1 x')).1, (abs_lt.mp hw_bd).2]⟩
    exact ⟨hΩ_any i x hx, hw_ne, hΩ_any _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  · exact ⟨hp.1.1, hp.2.1, (hΩ_hw p hp.1).1, (hΩ_hw p hp.1).2⟩
  · refine ⟨⟨hp.2.2, hp.2.1, ?_⟩, coordRev_invol _ _ _ _ _ _ hp.1.1⟩
    change coordRev pack ρ₂_s loc K b_k C (coordRev pack ρ₂_s loc K b_k C p) ∈ Ω_trap
    rw [coordRev_invol _ _ _ _ _ _ hp.1.1]; exact hp.1
  · have hp_hw := (hΩ_hw p hp.1).2
    have hp_hw2 : |Splitting.R01.hSaddle K * p.2.2| < 2 * C := by linarith
    have hR := hR_Ω p hp.1
    refine ⟨hR.1, fun hw'_ne => ?_⟩
    have hre := (d.hW p.1).2.1 p.2.1 p.2.2 hp_hw2.le
    have hrev_R : R_c (J_c (R_c p)) = J_c p :=
      coordReturn_coordRev hp_hw2 (by linarith [hR.1]) ⟨hre.1, hre.2.1⟩ ((d.hW p.1).2.2.2.2 p.2.1 p.2.2 hp_hw.le)
    have hJR_w : (J_c (R_c p)).2.2 = (W p.1 ((p.2.1 : ℂ), (p.2.2 : ℂ))).2.re := by
      dsimp only [J_c, R_c, coordRev, coordReturn]; rw [coordKick_of_lt hp_hw2]; rfl
    have hhw_jr : |Splitting.R01.hSaddle K * (J_c (R_c p)).2.2| < 2 * C := by rw [hJR_w]; linarith [hR.1]
    have hW_Jr : (W (J_c (R_c p)).1 (((J_c (R_c p)).2.1 : ℂ), ((J_c (R_c p)).2.2 : ℂ))).2.re = p.2.2 := by
      have hstep : (coordDelay pack ρ₂_s loc K b_k C (coordKick pack ρ₂_s loc K b_k C (J_c (R_c p)))).2.2 = (J_c p).2.2 :=
        congrArg (fun r : Bool × ℝ × ℝ => r.2.2) hrev_R
      rw [coordKick_of_lt hhw_jr] at hstep; exact hstep
    have hJR_eq : J_c (R_c p) = R_inv (J_c p) := by
      have hre_jr := (d.hW (J_c (R_c p)).1).2.1 (J_c (R_c p)).2.1 (J_c (R_c p)).2.2 hhw_jr.le
      have hleft_jr : R_inv (R_c (J_c (R_c p))) = J_c (R_c p) := by
        change coordKickInv W_inv K C (coordDelayInv pack ρ₂_s loc K b_k C
          (coordDelay pack ρ₂_s loc K b_k C (coordKick pack ρ₂_s loc K b_k C (J_c (R_c p))))) = J_c (R_c p)
        rw [coordDelayInv_left _ _ _ _ _ _ (by rw [coordKick_of_lt hhw_jr]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)]
        exact coordKickInv_left ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hhw_jr (by rw [hW_Jr]; exact hp_hw2)
          ⟨hre_jr.1, hre_jr.2.1⟩ (hWinv_per_int _) ((d.hW _).1 _ (by simp)
            (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hhw_jr.le)).2
      rw [← hrev_R, hleft_jr]
    have hRp_mem : R_c p ∈ A_coord := by
      refine ⟨hR.2 hw'_ne, ?_, ?_⟩
      · dsimp only [R_c, coordReturn]; rw [coordKick_of_lt hp_hw2]; exact hw'_ne
      · rw [hJR_eq]; exact (hRinv_Ω (J_c p) hp.2.2 hp.2.1).1
    exact ⟨hRp_mem, hinv_left p hp.1 hw'_ne, hJR_eq, hrev_R⟩
  · have hRinv := hRinv_Ω q hq.1 hq.2.1
    refine ⟨hRinv.2, fun hwb_ne => ?_⟩
    have hRc_Rinv : R_c (R_inv q) = q := hinv_right q hq.1 hq.2.1
    have hRinv_hw2 : |Splitting.R01.hSaddle K * (R_inv q).2.2| < 2 * C := by linarith [hRinv.2]
    have hre := (d.hW (R_inv q).1).2.1 (R_inv q).2.1 (R_inv q).2.2 hRinv_hw2.le
    have hW_Rinv_w : (W (R_inv q).1 (((R_inv q).2.1 : ℂ), ((R_inv q).2.2 : ℂ))).2.re = q.2.2 := by
      have hstep : (coordDelay pack ρ₂_s loc K b_k C (coordKick pack ρ₂_s loc K b_k C (R_inv q))).2.2 = q.2.2 :=
        congrArg (fun r : Bool × ℝ × ℝ => r.2.2) hRc_Rinv
      rw [coordKick_of_lt hRinv_hw2] at hstep; exact hstep
    have hrev_R : R_c (J_c (R_c (R_inv q))) = J_c (R_inv q) :=
      coordReturn_coordRev hRinv_hw2 (by rw [hW_Rinv_w]; linarith [(hΩ_hw q hq.1).2])
        ⟨hre.1, hre.2.1⟩ ((d.hW _).2.2.2.2 _ _ hRinv.2.le)
    rw [hRc_Rinv] at hrev_R
    have hJ_Rinv_mem : J_c (R_inv q) ∈ Ω_trap := by
      rw [← hrev_R]
      refine (hR_Ω (J_c q) hq.2.2).2 ?_
      have hstep : (coordDelay pack ρ₂_s loc K b_k C (coordKick pack ρ₂_s loc K b_k C (J_c q))).2.2 = (J_c (R_inv q)).2.2 :=
        congrArg (fun r : Bool × ℝ × ℝ => r.2.2) hrev_R
      have hJq_hw : |Splitting.R01.hSaddle K * (J_c q).2.2| < 2 * C := by dsimp [J_c, coordRev]; linarith [(hΩ_hw q hq.1).2]
      rw [coordKick_of_lt hJq_hw] at hstep
      have hstep' : (W (J_c q).1 (((J_c q).2.1 : ℂ), ((J_c q).2.2 : ℂ))).2.re = (R_inv q).2.2 := hstep
      rw [hstep']; exact hwb_ne
    exact ⟨⟨hRinv.1, hwb_ne, hJ_Rinv_mem⟩, hRc_Rinv, hrev_R.symm⟩

end SmallParameterStandardMap.ReturnGeom.R02
