module

public import SmallParameterStandardMap.Convergence.R22.Step2b2a2_LargeBallCenteredInv

@[expose] public section

/-!
# R22 Step 2b2b1: Unit-Determinant Disks & Unified Outward Terminal Propagation (`R22` L99)

Provides:
1. `cJacDet` chain rule and `hasScaleTransferDisks_det_one`: every `HasScaleTransferDisks`
   transfer family along a `goodCarrier` orbit has `(DΦ i ζ).det = 1`.
2. `ConvergingExteriorSeq`, `inwardLimTriple`, and `inward_fast_state_converges`: multi-step
   fast-coordinate propagation along any converging exterior orbit (`inwardFwd = true` or `false`).
3. `exists_outward_step_seq` & `exists_terminal_outward_maps`: unified `K`-step outward
   holomorphic propagation maps `Ψ n j : ball 0 R_in → ℂ × ℂ` (`j ≤ K`) converging uniformly
   to `outLimComp`, with `Ψ n j (0, 0) = (0, 0)`, real-valuedness, `cJacDet = 1`, exact
   `sectionLiftStep` consistency, and `fderiv ℂ (Ψ n j) (0, 0) = transferMat`.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. `cJacDet` Algebra & `hasScaleTransferDisks_det_one` -/

lemma cJacDet_id (ζ : ℂ × ℂ) : cJacDet id ζ = 1 := by
  have h : fderiv ℂ (id : ℂ × ℂ → ℂ × ℂ) ζ = ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
    (hasFDerivAt_id ζ).fderiv
  dsimp [cJacDet]; rw [h]; simp

lemma cJacDet_comp {f g : ℂ × ℂ → ℂ × ℂ} {ζ : ℂ × ℂ}
    (hf : DifferentiableAt ℂ f (g ζ)) (hg : DifferentiableAt ℂ g ζ) :
    cJacDet (f ∘ g) ζ = cJacDet f (g ζ) * cJacDet g ζ := by
  have hfd : fderiv ℂ (f ∘ g) ζ = (fderiv ℂ f (g ζ)).comp (fderiv ℂ g ζ) :=
    (hf.hasFDerivAt.comp ζ hg.hasFDerivAt).fderiv
  let Df := fderiv ℂ f (g ζ)
  let Dg := fderiv ℂ g ζ
  have hdecomp : ∀ w : ℂ × ℂ, Df w = w.1 • Df (1, 0) + w.2 • Df (0, 1) := fun w => by
    conv_lhs => rw [show w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul]
  dsimp only [cJacDet]
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (Df (Dg (1, 0))).1 * (Df (Dg (0, 1))).2 - (Df (Dg (0, 1))).1 * (Df (Dg (1, 0))).2 =
    ((Df (1, 0)).1 * (Df (0, 1)).2 - (Df (0, 1)).1 * (Df (1, 0)).2) *
      ((Dg (1, 0)).1 * (Dg (0, 1)).2 - (Dg (0, 1)).1 * (Dg (1, 0)).2)
  rw [hdecomp (Dg (1, 0)), hdecomp (Dg (0, 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma cJacDet_of_mat {Φ : ℂ × ℂ → ℂ × ℂ} {ζ : ℂ × ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ w : ℂ × ℂ, fderiv ℂ Φ ζ w =
      (M 0 0 * w.1 + M 0 1 * w.2, M 1 0 * w.1 + M 1 1 * w.2)) :
    cJacDet Φ ζ = M.det := by
  dsimp [cJacDet]; rw [hM (1, 0), hM (0, 1), Matrix.det_fin_two]; ring

/-- Centered `sectionLiftStep` at `z` in physical coordinates `(x, w)`. -/
def centeredSectionLiftStep {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : Torus) (ζ : ℂ × ℂ) : ℂ × ℂ :=
  let x₀ : ℂ := (F.phaseLift k z : ℂ)
  let w₀ : ℂ := ((F.sec k).energy z : ℂ)
  let sh₀ : Bool := (F.sec k).sheet z
  let base := F.sectionLiftStep k sh₀ (x₀, w₀)
  let shifted := F.sectionLiftStep k sh₀ (x₀ + ζ.1, w₀ + ζ.2)
  (shifted.1 - base.1, shifted.2 - base.2)

lemma centeredSectionLiftStep_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : Torus) :
    centeredSectionLiftStep F k z (0, 0) = (0, 0) := by
  simp [centeredSectionLiftStep]

/-- Every scale-transfer disk family `(Φ, DΦ)` along a `goodCarrier` orbit has `(DΦ i ζ).det = 1`
at all dates `i ∈ [t₁, t₂]` and all `ζ ∈ U_disk`. -/
lemma hasScaleTransferDisks_det_one {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {orb : ℤ → Torus}
    {t₁ t₂ a : ℤ} {rad : ℝ}
    {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (ht₁ : t₁ ≤ a) (ht₂ : a ≤ t₂)
    (hgood : ∀ i : ℤ, t₁ ≤ i → i ≤ t₂ → orb i ∈ F.goodCarrier k)
    (hstep_holo : ∀ z ∈ F.goodCarrier k,
      let r := ((F.sec k).stepBound z)⁻¹
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r ∧
      ∀ ζ ∈ U_r, cJacDet (centeredSectionLiftStep F k z) ζ = 1)
    (hΦ_id : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → Φ a ζ = ζ)
    (hΦ_diff : ∀ i : ℤ, t₁ ≤ i → i ≤ t₂ →
      DifferentiableOn ℂ (Φ i) { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hΦ_mat : ∀ i : ℤ, t₁ ≤ i → i ≤ t₂ →
      ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ w : ℂ × ℂ,
        fderiv ℂ (Φ i) ζ w =
          (DΦ i ζ 0 0 * w.1 + DΦ i ζ 0 1 * w.2, DΦ i ζ 1 0 * w.1 + DΦ i ζ 1 1 * w.2))
    (hΦ_step : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) :
    ∀ i : ℤ, t₁ ≤ i → i ≤ t₂ →
      ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → (DΦ i ζ).det = 1 := by
  let U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
  have hU_open : IsOpen U_disk :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hUr_open : ∀ r : ℝ, IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 } := fun r =>
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hstep_det : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U_disk,
      cJacDet (Φ (i + 1)) ζ = cJacDet (Φ i) ζ := fun i hi1 hi2 ζ hζ => by
    have hst := hstep_holo (orb i) (hgood i hi1 hi2.le)
    have hΦi_in := (hΦ_step i hi1 hi2 ζ hζ).1
    have hda_g : DifferentiableAt ℂ (centeredSectionLiftStep F k (orb i)) (Φ i ζ) :=
      hst.1.differentiableAt ((hUr_open _).mem_nhds hΦi_in)
    have hda_Φ : DifferentiableAt ℂ (Φ i) ζ :=
      (hΦ_diff i hi1 hi2.le).differentiableAt (hU_open.mem_nhds hζ)
    have heq : Φ (i + 1) =ᶠ[𝓝 ζ] centeredSectionLiftStep F k (orb i) ∘ Φ i :=
      Filter.eventually_of_mem (hU_open.mem_nhds hζ) fun ξ hξ => (hΦ_step i hi1 hi2 ξ hξ).2
    have hfd_eq : fderiv ℂ (Φ (i + 1)) ζ = fderiv ℂ (centeredSectionLiftStep F k (orb i) ∘ Φ i) ζ :=
      heq.fderiv_eq
    have hc_eq : cJacDet (Φ (i + 1)) ζ = cJacDet (centeredSectionLiftStep F k (orb i) ∘ Φ i) ζ := by
      dsimp [cJacDet]; rw [hfd_eq]
    rw [hc_eq, cJacDet_comp hda_g hda_Φ, hst.2 (Φ i ζ) hΦi_in, one_mul]
  have ha_det : ∀ ζ ∈ U_disk, cJacDet (Φ a) ζ = 1 := fun ζ hζ => by
    have heq : Φ a =ᶠ[𝓝 ζ] id := Filter.eventually_of_mem (hU_open.mem_nhds hζ) hΦ_id
    have hc_eq : cJacDet (Φ a) ζ = cJacDet id ζ := by dsimp [cJacDet]; rw [heq.fderiv_eq]
    rw [hc_eq, cJacDet_id]
  have hfwd : ∀ n : ℕ, a + (n : ℤ) ≤ t₂ → ∀ ζ ∈ U_disk, cJacDet (Φ (a + n)) ζ = 1 := by
    intro n; induction n with
    | zero => intro _ ζ hζ; simpa using ha_det ζ hζ
    | succ n ih =>
      intro hle ζ hζ
      have h1 : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
      rw [h1, hstep_det (a + n) (by omega) (by omega) ζ hζ]; exact ih (by omega) ζ hζ
  have hbwd : ∀ n : ℕ, t₁ ≤ a - (n : ℤ) → ∀ ζ ∈ U_disk, cJacDet (Φ (a - n)) ζ = 1 := by
    intro n; induction n with
    | zero => intro _ ζ hζ; simpa using ha_det ζ hζ
    | succ n ih =>
      intro hle ζ hζ
      have h1 : (a - ((n + 1 : ℕ) : ℤ)) + 1 = a - (n : ℤ) := by push_cast; ring
      have hstep := hstep_det (a - ((n + 1 : ℕ) : ℤ)) hle (by omega) ζ hζ
      rw [h1, ih (by omega) ζ hζ] at hstep; exact hstep.symm
  intro i hi1 hi2 ζ hζ
  rw [← cJacDet_of_mat (hΦ_mat i hi1 hi2 ζ hζ)]
  by_cases hia : a ≤ i
  · have heq : a + ((i - a).toNat : ℤ) = i := by omega
    rw [← heq]; exact hfwd (i - a).toNat (by omega) ζ hζ
  · have heq : a - ((a - i).toNat : ℤ) = i := by omega
    rw [← heq]; exact hbwd (a - i).toNat (by omega) ζ hζ

/-! ## 2. Converging Exterior Sequences & Multi-Step Fast-Coordinate Propagation -/

/-- Date at inward distance `j` from exterior `o_ext`. -/
def inwardDate (o_ext : ℤ) (inwardFwd : Bool) (j : ℕ) : ℤ :=
  if inwardFwd then o_ext + (j : ℤ) else o_ext - (j : ℤ)

lemma inwardDate_zero (o_ext : ℤ) (inwardFwd : Bool) : inwardDate o_ext inwardFwd 0 = o_ext := by
  simp [inwardDate]

lemma inwardDate_succ_true (o_ext : ℤ) (j : ℕ) :
    inwardDate o_ext true (j + 1) = inwardDate o_ext true j + 1 := by
  simp [inwardDate]; ring

lemma inwardDate_succ_false (o_ext : ℤ) (j : ℕ) :
    inwardDate o_ext false (j + 1) + 1 = inwardDate o_ext false j := by
  simp [inwardDate]; ring

/-- Limiting fast triple `(sheet, q, p)` at inward index `j` starting from `(i₀, q₀, p₀)`. -/
def inwardLimTriple (D_plus D_minus s₀ : ℝ) (inwardFwd : Bool)
    (i₀ : Bool) (q₀ p₀ : ℝ) : ℕ → Bool × ℝ × ℝ
  | 0 => (i₀, q₀, p₀)
  | j + 1 =>
    let cur := inwardLimTriple D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ j
    let i_c := cur.1; let q_c := cur.2.1; let p_c := cur.2.2
    let i_step : Bool := if 0 < s₀ then i_c else !i_c
    if inwardFwd then
      (i_step, 2 * q_c - p_c + 2 * Real.pi * (sheetD D_plus D_minus i_c / |s₀|) * Real.sin q_c, q_c)
    else
      (i_step, p_c, 2 * p_c - q_c + 2 * Real.pi * (sheetD D_plus D_minus i_step / |s₀|) * Real.sin p_c)

/-- Bundled hypotheses for a converging sequence of exterior orbits (`R22` L99–140). -/
structure ConvergingExteriorSeq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) where
  D_plus : ℝ
  D_minus : ℝ
  ks : ℕ → ℝ
  hks_pos : ∀ n, 0 < ks n
  hks_lim : Tendsto ks atTop (𝓝 0)
  hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0)
  hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus)
  hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus)
  orb : ℕ → ℤ → Torus
  o_ext : ℕ → ℤ
  inwardFwd : Bool
  s₀ : ℝ
  q₀ : ℝ
  p₀ : ℝ
  i₀ : Bool
  hs₀ : s₀ ≠ 0
  hs₀_le : |s₀| ≤ C
  horb_good : ∀ᶠ n in atTop, ∀ t : ℤ, orb n t ∈ F.goodCarrier (ks n)
  horb_step : ∀ᶠ n in atTop, ∀ t : ℤ,
    orb n (t + 1) = (F.sec (ks n)).returnMap (orb n t) ∧
    orb n t = F.returnInv (ks n) (orb n (t + 1))
  hsh0 : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (orb n (o_ext n)) = i₀
  hs0 : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (orb n (o_ext n))) atTop (𝓝 s₀)
  hq0 : Tendsto (fun n =>
    let z := orb n (o_ext n)
    let s := (F.sec (ks n)).action (h_mult (ks n)) z
    ((2 * Real.pi * (F.phaseLift (ks n) z + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
    atTop (𝓝 (q₀ : RadianCircle))
  hp0 : Tendsto (fun n =>
    let z := orb n (o_ext n)
    let s := (F.sec (ks n)).action (h_mult (ks n)) z
    let q_r := 2 * Real.pi * (F.phaseLift (ks n) z + if s < 0 then (1 / 2 : ℝ) else 0)
    ((q_r - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet z) ((F.sec (ks n)).energy z) : ℝ) :
      RadianCircle)) atTop (𝓝 (p₀ : RadianCircle))

/-- Shifted version of `F.centered_germ_limit` accepting `∀ᶠ n` sheet and good-carrier hypotheses. -/
lemma centered_germ_limit_eventually {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {zs : ℕ → Torus} {s₀ q₀ p₀ : ℝ} {i₀ : Bool} (hs₀ : s₀ ≠ 0) (hs₀_le : |s₀| ≤ C)
    (hzs : ∀ᶠ n in atTop, zs n ∈ F.goodCarrier (ks n))
    (hsh : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (zs n) = i₀)
    (hs_lim : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀))
    (hq_lim : Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (zs n)
      ((2 * Real.pi * (F.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
      atTop (𝓝 (q₀ : RadianCircle)))
    (hp_lim : Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (zs n)
      let q_r := 2 * Real.pi * (F.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet (zs n)) ((F.sec (ks n)).energy (zs n)) : ℝ) :
        RadianCircle)) atTop (𝓝 (p₀ : RadianCircle))) :
    (∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun n ζ => centeredSectionLiftStep F (ks n) (zs n) ζ)
        (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀)
        atTop (closedBall ((0 : ℂ), (0 : ℂ)) R)) ∧
    (let i_step : Bool := if 0 < s₀ then i₀ else !i₀
      let q_next : ℝ := 2 * q₀ - p₀ + 2 * Real.pi * (sheetD D_plus D_minus i₀ / |s₀|) * Real.sin q₀
      let p_prev : ℝ := 2 * p₀ - q₀ + 2 * Real.pi * (sheetD D_plus D_minus i_step / |s₀|) * Real.sin p₀
      (∀ᶠ n in atTop, (F.sec (ks n)).sheet ((F.sec (ks n)).returnMap (zs n)) = i_step) ∧
      Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap (zs n)))
        atTop (𝓝 s₀) ∧
      Tendsto (fun n =>
        let z₁ := (F.sec (ks n)).returnMap (zs n)
        let s₁ := (F.sec (ks n)).action (h_mult (ks n)) z₁
        ((2 * Real.pi * (F.phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
        atTop (𝓝 (q_next : RadianCircle)) ∧
      Tendsto (fun n =>
        let z₁ := (F.sec (ks n)).returnMap (zs n)
        let s₁ := (F.sec (ks n)).action (h_mult (ks n)) z₁
        let q₁ := 2 * Real.pi * (F.phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0)
        ((q₁ - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet z₁) ((F.sec (ks n)).energy z₁) : ℝ) :
          RadianCircle)) atTop (𝓝 (q₀ : RadianCircle)) ∧
      (∀ᶠ n in atTop, (F.sec (ks n)).sheet (F.returnInv (ks n) (zs n)) = i_step) ∧
      Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (F.returnInv (ks n) (zs n)))
        atTop (𝓝 s₀) ∧
      Tendsto (fun n =>
        let z₁ := F.returnInv (ks n) (zs n)
        let s₁ := (F.sec (ks n)).action (h_mult (ks n)) z₁
        ((2 * Real.pi * (F.phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
        atTop (𝓝 (p₀ : RadianCircle)) ∧
      Tendsto (fun n =>
        let z₁ := F.returnInv (ks n) (zs n)
        let s₁ := (F.sec (ks n)).action (h_mult (ks n)) z₁
        let q₁ := 2 * Real.pi * (F.phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0)
        ((q₁ - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet z₁) ((F.sec (ks n)).energy z₁) : ℝ) :
          RadianCircle)) atTop (𝓝 (p_prev : RadianCircle))) ∧
    (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      DifferentiableOn ℂ (centeredSectionLiftStep F (ks n) (zs n)) (ball ((0 : ℂ), (0 : ℂ)) R) ∧
      ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R, cJacDet (centeredSectionLiftStep F (ks n) (zs n)) ζ = 1) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hzs.and hsh)
  let ks' : ℕ → ℝ := fun n => ks (n + N₀)
  let zs' : ℕ → Torus := fun n => zs (n + N₀)
  have hsh' : ∀ n, (F.sec (ks' n)).sheet (zs' n) = i₀ := fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).2
  have hzs' : ∀ n, zs' n ∈ F.goodCarrier (ks' n) := fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
  have hshift := tendsto_add_atTop_nat N₀
  have hp_lim' : Tendsto (fun n =>
      let s := (F.sec (ks' n)).action (h_mult (ks' n)) (zs' n)
      let q_r := 2 * Real.pi * (F.phaseLift (ks' n) (zs' n) + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay (ks' n) i₀ ((F.sec (ks' n)).energy (zs' n)) : ℝ) : RadianCircle))
      atTop (𝓝 (p₀ : RadianCircle)) :=
    (hp_lim.comp hshift).congr fun n => by dsimp only [Function.comp_apply, ks', zs']; rw [hsh' n]
  obtain ⟨hunif', hprop'⟩ := F.centered_germ_limit ks' D_plus D_minus (fun n => hks_pos _)
    (hks_lim.comp hshift) (hDp.comp hshift) (hDm.comp hshift) zs' s₀ q₀ p₀ i₀ hs₀ hs₀_le
    hsh' (hs_lim.comp hshift) (hq_lim.comp hshift) hp_lim'
  have hdet' := F.sectionLiftStep_holo_det_one.2 ks' D_plus D_minus (fun n => hks_pos _)
    (hks_lim.comp hshift) (hDp.comp hshift) (hDm.comp hshift) zs' s₀ q₀ p₀ i₀ hs₀ hs₀_le
    hsh' (hs_lim.comp hshift) (hq_lim.comp hshift) hp_lim'
  have hback_ev : ∀ {P : ℕ → Prop}, (∀ᶠ n in atTop, P (n + N₀)) → ∀ᶠ n in atTop, P n := by
    intro P hP; obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hP
    exact Filter.eventually_atTop.mpr ⟨M + N₀, fun n hn => by
      have h := hM (n - N₀) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h⟩
  have hback_lim : ∀ {α : Type} [TopologicalSpace α] {u : ℕ → α} {a : α},
      Tendsto (fun n => u (n + N₀)) atTop (𝓝 a) → Tendsto u atTop (𝓝 a) :=
    fun h => (tendsto_add_atTop_iff_nat N₀).mp h
  have hp_ev := hprop' hzs'
  refine ⟨fun R hR => ?_, ⟨hback_ev hp_ev.1, hback_lim hp_ev.2.1, hback_lim hp_ev.2.2.1,
    hback_lim hp_ev.2.2.2.1, hback_ev hp_ev.2.2.2.2.1, hback_lim hp_ev.2.2.2.2.2.1,
    hback_lim hp_ev.2.2.2.2.2.2.1, hback_lim hp_ev.2.2.2.2.2.2.2⟩, fun R hR => ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine hback_ev (((Metric.tendstoUniformlyOn_iff.mp (hunif' R hR)) ε hε).mono fun n hn ζ hζ => ?_)
    have hshn : (F.sec (ks (n + N₀))).sheet (zs (n + N₀)) = i₀ := hsh' n
    simpa only [centeredSectionLiftStep, hshn] using hn ζ hζ
  · refine hback_ev ((hdet' R hR).mono fun n hn => ?_)
    have hshn : (F.sec (ks (n + N₀))).sheet (zs (n + N₀)) = i₀ := hsh' n
    have hfun : (fun ζ : ℂ × ℂ =>
        ((F.sectionLiftStep (ks' n) i₀ ((F.phaseLift (ks' n) (zs' n) : ℂ) + ζ.1,
            ((F.sec (ks' n)).energy (zs' n) : ℂ) + ζ.2)).1 -
          (F.sectionLiftStep (ks' n) i₀ ((F.phaseLift (ks' n) (zs' n) : ℂ),
            ((F.sec (ks' n)).energy (zs' n) : ℂ))).1,
         (F.sectionLiftStep (ks' n) i₀ ((F.phaseLift (ks' n) (zs' n) : ℂ) + ζ.1,
            ((F.sec (ks' n)).energy (zs' n) : ℂ) + ζ.2)).2 -
          (F.sectionLiftStep (ks' n) i₀ ((F.phaseLift (ks' n) (zs' n) : ℂ),
            ((F.sec (ks' n)).energy (zs' n) : ℂ))).2)) =
        centeredSectionLiftStep F (ks (n + N₀)) (zs (n + N₀)) := by
      funext ζ; simp [centeredSectionLiftStep, ks', zs', hshn]
    dsimp only at hn
    rw [hfun] at hn
    exact hn

/-- Multi-step fast-coordinate convergence at every fixed inward index `j : ℕ`. -/
lemma inward_fast_state_converges {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (S : ConvergingExteriorSeq F) :
    ∀ j : ℕ,
      let tr := inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j
      let zs := fun n => S.orb n (inwardDate (S.o_ext n) S.inwardFwd j)
      (∀ᶠ n in atTop, (F.sec (S.ks n)).sheet (zs n) = tr.1) ∧
      Tendsto (fun n => (F.sec (S.ks n)).action (h_mult (S.ks n)) (zs n)) atTop (𝓝 S.s₀) ∧
      Tendsto (fun n =>
        let s := (F.sec (S.ks n)).action (h_mult (S.ks n)) (zs n)
        ((2 * Real.pi * (F.phaseLift (S.ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
        atTop (𝓝 (tr.2.1 : RadianCircle)) ∧
      Tendsto (fun n =>
        let s := (F.sec (S.ks n)).action (h_mult (S.ks n)) (zs n)
        let q_r := 2 * Real.pi * (F.phaseLift (S.ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0)
        ((q_r - 2 * Real.pi * F.delay (S.ks n) ((F.sec (S.ks n)).sheet (zs n)) ((F.sec (S.ks n)).energy (zs n)) : ℝ) :
          RadianCircle)) atTop (𝓝 (tr.2.2 : RadianCircle)) := by
  intro j
  induction j with
  | zero =>
    simpa only [inwardLimTriple, inwardDate_zero] using ⟨S.hsh0, S.hs0, S.hq0, S.hp0⟩
  | succ j ih =>
    obtain ⟨hsh_j, hs_j, hq_j, hp_j⟩ := ih
    have hlim := (centered_germ_limit_eventually F S.hks_pos S.hks_lim S.hDp S.hDm S.hs₀ S.hs₀_le
      (S.horb_good.mono fun n hn => hn _) hsh_j hs_j hq_j hp_j).2.1
    cases hf : S.inwardFwd
    · rw [hf] at hlim
      have hzeq : ∀ᶠ n in atTop,
          S.orb n (inwardDate (S.o_ext n) false (j + 1)) =
            F.returnInv (S.ks n) (S.orb n (inwardDate (S.o_ext n) false j)) :=
        S.horb_step.mono fun n hn => by
          have h1 := (hn (inwardDate (S.o_ext n) false (j + 1))).2
          rwa [inwardDate_succ_false] at h1
      simp only [inwardLimTriple, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · filter_upwards [hzeq, hlim.2.2.2.2.1] with n hzn hsn; rw [hzn]; exact hsn
      · exact hlim.2.2.2.2.2.1.congr' (hzeq.mono fun n hzn => by dsimp only; rw [hzn])
      · exact hlim.2.2.2.2.2.2.1.congr' (hzeq.mono fun n hzn => by simp only [hzn])
      · exact hlim.2.2.2.2.2.2.2.congr' (hzeq.mono fun n hzn => by simp only [hzn])
    · rw [hf] at hlim
      have hzeq : ∀ᶠ n in atTop,
          S.orb n (inwardDate (S.o_ext n) true (j + 1)) =
            (F.sec (S.ks n)).returnMap (S.orb n (inwardDate (S.o_ext n) true j)) :=
        S.horb_step.mono fun n hn => by
          rw [inwardDate_succ_true]; exact (hn (inwardDate (S.o_ext n) true j)).1
      simp only [inwardLimTriple, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · filter_upwards [hzeq, hlim.1] with n hzn hsn; rw [hzn]; exact hsn
      · exact hlim.2.1.congr' (hzeq.mono fun n hzn => by dsimp only; rw [hzn])
      · exact hlim.2.2.1.congr' (hzeq.mono fun n hzn => by simp only [hzn])
      · exact hlim.2.2.2.1.congr' (hzeq.mono fun n hzn => by simp only [hzn])

/-! ## 3. Unified Outward Step & `K`-Step Terminal Propagation Maps -/

/-- Limiting one-step outward map from inward index `j + 1` to `j`. -/
def outLimStep (D_plus D_minus s₀ : ℝ) (inwardFwd : Bool) (i₀ : Bool) (q₀ p₀ : ℝ) (j : ℕ)
    (ζ : ℂ × ℂ) : ℂ × ℂ :=
  if inwardFwd then
    let tr := inwardLimTriple D_plus D_minus s₀ true i₀ q₀ p₀ j
    limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 ζ
  else
    let tr := inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ (j + 1)
    limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 ζ

lemma differentiable_outLimStep (D_plus D_minus s₀ : ℝ) (inwardFwd : Bool) (i₀ : Bool) (q₀ p₀ : ℝ)
    (j : ℕ) : Differentiable ℂ (outLimStep D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ j) := by
  unfold outLimStep; split_ifs
  · exact differentiable_limitingCenteredPhysicalStepInv _ _ _ _ _ _
  · exact differentiable_limitingCenteredPhysicalStep _ _ _ _ _ _

lemma outLimStep_zero (D_plus D_minus s₀ : ℝ) (inwardFwd : Bool) (i₀ : Bool) (q₀ p₀ : ℝ)
    (j : ℕ) : outLimStep D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ j (0, 0) = (0, 0) := by
  unfold outLimStep; split_ifs
  · simp [limitingCenteredPhysicalStepInv, matAppComplex]
  · simp [limitingCenteredPhysicalStep, limitingComplexStep, matAppComplex]

/-- Limiting `K`-step outward composition from inward index `K` to `j` (for `j ≤ K`). -/
def outLimComp (D_plus D_minus s₀ : ℝ) (inwardFwd : Bool) (i₀ : Bool) (q₀ p₀ : ℝ) (K : ℕ) :
    ℕ → ℂ × ℂ → ℂ × ℂ := fun j =>
  Nat.rec (motive := fun _ => ℂ × ℂ → ℂ × ℂ) id
    (fun d prev ζ => outLimStep D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ (K - (d + 1)) (prev ζ))
    (K - j)

lemma outLimComp_self (D_plus D_minus s₀ : ℝ) (inwardFwd : Bool) (i₀ : Bool) (q₀ p₀ : ℝ) (K : ℕ) :
    outLimComp D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ K K = id := by
  simp [outLimComp]

lemma outLimComp_step (D_plus D_minus s₀ : ℝ) (inwardFwd : Bool) (i₀ : Bool) (q₀ p₀ : ℝ)
    {K j : ℕ} (hj : j < K) (ζ : ℂ × ℂ) :
    outLimComp D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ K j ζ =
      outLimStep D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ j
        (outLimComp D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ K (j + 1) ζ) := by
  unfold outLimComp
  have heq : K - j = (K - (j + 1)) + 1 := by omega
  have hsub : K - ((K - (j + 1)) + 1) = j := by omega
  rw [heq]; dsimp only; rw [hsub]

lemma differentiable_outLimComp (D_plus D_minus s₀ : ℝ) (inwardFwd : Bool) (i₀ : Bool) (q₀ p₀ : ℝ)
    (K j : ℕ) : Differentiable ℂ (outLimComp D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ K j) := by
  unfold outLimComp
  generalize K - j = d
  induction d with
  | zero => exact differentiable_id
  | succ d ih =>
    exact Differentiable.comp
      (differentiable_outLimStep D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ (K - (d + 1))) ih

/-- Derivative of `centeredSectionLiftStep` at `(0, 0)` on `goodCarrier k` equals `returnDeriv z`. -/
lemma fderiv_centeredSectionLiftStep_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {z : Torus}
    (hgerm :
      let Bz := (F.sec k).stepBound z
      let r := Bz⁻¹
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
      2 ≤ Bz ∧ ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
        DifferentiableOn ℂ germFwd U_r ∧
        (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k z ζ) ∧
        (∀ u v : ℝ,
          let w := matApp ((F.sec k).returnDeriv z) (u, v)
          fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ)))) :
    ∀ w : ℂ × ℂ, fderiv ℂ (centeredSectionLiftStep F k z) (0, 0) w =
      matAppComplex ((F.sec k).returnDeriv z) w := by
  obtain ⟨hBz, germFwd, _, hge, hgd⟩ := hgerm
  have hU_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 } :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 } := by
    simp; positivity
  have heq : centeredSectionLiftStep F k z =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] germFwd :=
    Filter.eventually_of_mem (hU_open.mem_nhds h0_mem) fun ξ hξ => (hge ξ hξ).symm
  intro w
  rw [heq.fderiv_eq]
  have hw : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  have h10 := hgd 1 0; have h01 := hgd 0 1
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at h10 h01
  rw [h10, h01]
  ext <;> simp [matAppComplex, matApp] <;> ring

/-- **Single-step outward holomorphic map** from inward index `j + 1` to `j` on `ball 0 R`. -/
lemma exists_outward_step_seq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (S : ConvergingExteriorSeq F)
    (j : ℕ) (R R_dom : ℝ) (hR : 0 < R) (hRdom : 0 < R_dom) :
    ∃ outStep : ℕ → ℂ × ℂ → ℂ × ℂ,
      (∀ᶠ n in atTop, DifferentiableOn ℂ (outStep n) (ball ((0 : ℂ), (0 : ℂ)) R)) ∧
      TendstoUniformlyOn outStep (outLimStep S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j)
        atTop (closedBall ((0 : ℂ), (0 : ℂ)) R) ∧
      (∀ᶠ n in atTop, outStep n (0, 0) = (0, 0)) ∧
      (∀ᶠ n in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R,
        if S.inwardFwd then
          centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) true j)) (outStep n ζ) = ζ
        else
          outStep n ζ = centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) false (j + 1))) ζ) ∧
      (∀ᶠ n in atTop, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R →
        (outStep n ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (outStep n ((u : ℂ), (v : ℂ))).2.im = 0) ∧
      (∀ᶠ n in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R, cJacDet (outStep n) ζ = 1) ∧
      (∀ᶠ n in atTop, ∀ w : ℂ × ℂ, fderiv ℂ (outStep n) (0, 0) w =
        matAppComplex (transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
          (inwardDate (S.o_ext n) S.inwardFwd (j + 1)) (inwardDate (S.o_ext n) S.inwardFwd j)) w) := by
  have hks_nhds : Tendsto S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ S.hks_lim (Eventually.of_forall S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  have hfast := inward_fast_state_converges S
  have hreal_at : ∀ j' : ℕ, ∀ R' : ℝ, 0 < R' → ∀ᶠ n in atTop, ∀ u v : ℝ,
      ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R' →
      (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) (u, v)).1.im = 0 ∧
      (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) (u, v)).2.im = 0 := by
    intro j' R' hR'
    obtain ⟨hsh_j', hs_j', hq_j', hp_j'⟩ := hfast j'
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (S.horb_good.and hsh_j')
    let ks' := fun n => S.ks (n + N₀)
    let zs' := fun n => S.orb (n + N₀) (inwardDate (S.o_ext (n + N₀)) S.inwardFwd j')
    have hshift := tendsto_add_atTop_nat N₀
    have hsh' : ∀ n, (F.sec (ks' n)).sheet (zs' n) =
        (inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j').1 :=
      fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).2
    have hp_j'' : Tendsto (fun n =>
        let s := (F.sec (ks' n)).action (h_mult (ks' n)) (zs' n)
        let q_r := 2 * Real.pi * (F.phaseLift (ks' n) (zs' n) + if s < 0 then (1 / 2 : ℝ) else 0)
        ((q_r - 2 * Real.pi * F.delay (ks' n) (inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j').1
          ((F.sec (ks' n)).energy (zs' n)) : ℝ) : RadianCircle)) atTop
        (𝓝 ((inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j').2.2 : RadianCircle)) :=
      (hp_j'.comp hshift).congr fun n => by dsimp only [Function.comp_apply, ks', zs']; rw [hsh' n]
    have hre' := centeredSectionLiftStep_real_eventually hC (F := F) (fun n => S.hks_pos _)
      (S.hks_lim.comp hshift) (S.hh_lim.comp hshift) (S.hDp.comp hshift) (S.hDm.comp hshift)
      S.hs₀ S.hs₀_le (fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).1 _) hsh'
      (hs_j'.comp hshift) (hq_j'.comp hshift) hp_j'' R' hR'
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hre'
    exact Filter.eventually_atTop.mpr ⟨M + N₀, fun n hn u v huv => by
      have hm_le : M ≤ n - N₀ := by omega
      have h := hM (n - N₀) hm_le u v huv
      have hshn : (F.sec (S.ks n)).sheet (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) =
          (inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j').1 :=
        (hN₀ n (by omega)).2
      generalize hm : n - N₀ = m at h
      have hmn : m + N₀ = n := by omega
      subst hmn
      simpa only [centeredSectionLiftStep, ks', zs', hshn] using h⟩
  cases hf : S.inwardFwd
  · -- `inwardFwd = false`
    obtain ⟨hsh_j1, hs_j1, hq_j1, hp_j1⟩ := hfast (j + 1)
    obtain ⟨hunif, _, hdet⟩ := centered_germ_limit_eventually F S.hks_pos S.hks_lim S.hDp S.hDm
      S.hs₀ S.hs₀_le (S.horb_good.mono fun n hn => hn _) hsh_j1 hs_j1 hq_j1 hp_j1
    have hlim_eq : outLimStep S.D_plus S.D_minus S.s₀ false S.i₀ S.q₀ S.p₀ j =
        limitingCenteredPhysicalStep S.D_plus S.D_minus S.s₀
          (inwardLimTriple S.D_plus S.D_minus S.s₀ false S.i₀ S.q₀ S.p₀ (j + 1)).1
          (inwardLimTriple S.D_plus S.D_minus S.s₀ false S.i₀ S.q₀ S.p₀ (j + 1)).2.1
          (inwardLimTriple S.D_plus S.D_minus S.s₀ false S.i₀ S.q₀ S.p₀ (j + 1)).2.2 := by
      funext ζ; simp [outLimStep]
    refine ⟨fun n => centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) false (j + 1))),
      (hdet R hR).mono fun n hn => by rw [hf] at hn; exact hn.1, ?_,
      Eventually.of_forall fun n => centeredSectionLiftStep_zero F _ _,
      Eventually.of_forall fun n ζ _ => by simp,
      (hreal_at (j + 1) R hR).mono fun n hn => by rw [hf] at hn; exact hn,
      (hdet R hR).mono fun n hn => by rw [hf] at hn; exact hn.2, ?_⟩
    · rw [hlim_eq]; simpa only [hf] using hunif R hR
    · filter_upwards [hks_nhds.eventually hgerms, S.horb_good] with n hg hgd w
      have hgz := hg.2.2.2.2.2 (S.orb n (inwardDate (S.o_ext n) false (j + 1))) (hgd _)
      obtain ⟨germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
      have hfd := fderiv_centeredSectionLiftStep_zero F
        ⟨hgz.2.2.2.2.2.2.1, germFwd, hg_d, hg_eq, hg_fd⟩ w
      have htr : transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
          (inwardDate (S.o_ext n) false (j + 1)) (inwardDate (S.o_ext n) false j) =
          (F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) false (j + 1))) := by
        rw [← inwardDate_succ_false (S.o_ext n) j]; simp [transferMat, forwardTransfer]
      rw [hfd, htr]
  · -- `inwardFwd = true`
    obtain ⟨hsh_j, hs_j, hq_j, hp_j⟩ := hfast j
    obtain ⟨hunif, _, hdet⟩ := centered_germ_limit_eventually F S.hks_pos S.hks_lim S.hDp S.hDm
      S.hs₀ S.hs₀_le (S.horb_good.mono fun n hn => hn _) hsh_j hs_j hq_j hp_j
    let tr := inwardLimTriple S.D_plus S.D_minus S.s₀ true S.i₀ S.q₀ S.p₀ j
    obtain ⟨cInv, hc_diff, hc_unif, hc_right, hc_left, hc_real, hc_det⟩ :=
      exists_largeBall_centeredInv
        (f := fun n => centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) true j)))
        (f_lim := limitingCenteredPhysicalStep S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2)
        (g_lim := limitingCenteredPhysicalStepInv S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2)
        (differentiable_limitingCenteredPhysicalStepInv S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2)
        (limitingCenteredPhysicalStep_left_inv S.D_plus S.D_minus S.hs₀ tr.1 tr.2.1 tr.2.2)
        (limitingCenteredPhysicalStep_right_inv S.D_plus S.D_minus S.hs₀ tr.1 tr.2.1 tr.2.2)
        (limitingCenteredPhysicalStepInv_real S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2)
        (fun R' hR' => (hdet R' hR').mono fun n hn => by rw [hf] at hn; exact hn.1)
        (fun R' hR' => (hdet R' hR').mono fun n hn => by rw [hf] at hn; exact hn.2)
        (fun R' hR' => by simpa only [hf, tr] using hunif R' hR')
        (fun R' hR' => (hreal_at j R' hR').mono fun n hn => by rw [hf] at hn; exact hn)
        R R_dom hR
    have hlim_eq : outLimStep S.D_plus S.D_minus S.s₀ true S.i₀ S.q₀ S.p₀ j =
        limitingCenteredPhysicalStepInv S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2 := by
      funext ζ; simp [outLimStep, tr]
    have hc_zero : ∀ᶠ n in atTop, cInv n (0, 0) = (0, 0) :=
      hc_left.mono fun n hn => by
        have h0 := hn (0, 0) (mem_closedBall_self hRdom.le)
          (by rw [centeredSectionLiftStep_zero]; exact mem_closedBall_self hR.le)
        rwa [centeredSectionLiftStep_zero] at h0
    refine ⟨cInv, hc_diff, by rw [hlim_eq]; exact hc_unif, hc_zero,
      hc_right.mono fun n hn ζ hζ => by simpa only [↓reduceIte] using hn ζ hζ, hc_real, hc_det, ?_⟩
    filter_upwards [hks_nhds.eventually hgerms, S.horb_good, hc_diff, hc_zero, hc_right, hdet R hR] with
      n hg hgd hcd hc0 hcr hfd_n w
    rw [hf] at hfd_n
    have hgz := hg.2.2.2.2.2 (S.orb n (inwardDate (S.o_ext n) true j)) (hgd _)
    obtain ⟨germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
    have hfd_fwd := fderiv_centeredSectionLiftStep_zero F
      ⟨hgz.2.2.2.2.2.2.1, germFwd, hg_d, hg_eq, hg_fd⟩
    have hda_c : HasFDerivAt (cInv n) (fderiv ℂ (cInv n) (0, 0)) (0, 0) :=
      (hcd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasFDerivAt
    have hda_f : HasFDerivAt (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) true j)))
        (fderiv ℂ (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) true j))) (0, 0))
        (cInv n (0, 0)) := by
      rw [hc0]; exact (hfd_n.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasFDerivAt
    have hcomp_eq : (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) true j)) ∘ cInv n) =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) fun ξ hξ =>
        hcr ξ (ball_subset_closedBall hξ)
    have hcomp_fd : (fderiv ℂ (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) true j))) (0, 0)).comp
        (fderiv ℂ (cInv n) (0, 0)) = ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
      ((hda_f.comp ((0 : ℂ), (0 : ℂ)) hda_c).congr_of_eventuallyEq hcomp_eq.symm).unique
        (hasFDerivAt_id ((0 : ℂ), (0 : ℂ)))
    have htr : transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
        (inwardDate (S.o_ext n) true (j + 1)) (inwardDate (S.o_ext n) true j) =
        ((F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) true j)))⁻¹ := by
      rw [inwardDate_succ_true]; simp [transferMat, forwardTransfer]
    rw [htr]
    set A := (F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) true j))
    have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (by rw [hgz.2.2.2.2.1]; exact isUnit_one)
    have hApp : matAppComplex A (fderiv ℂ (cInv n) (0, 0) w) = w := by
      rw [← hfd_fwd (fderiv ℂ (cInv n) (0, 0) w)]
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => T w) hcomp_fd
    calc fderiv ℂ (cInv n) (0, 0) w
        = matAppComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) (fderiv ℂ (cInv n) (0, 0) w) :=
          (matAppComplex_one _).symm
      _ = matAppComplex (A⁻¹ * A) (fderiv ℂ (cInv n) (0, 0) w) := by rw [hinvA]
      _ = matAppComplex A⁻¹ (matAppComplex A (fderiv ℂ (cInv n) (0, 0) w)) := matAppComplex_mul _ _ _
      _ = matAppComplex A⁻¹ w := by rw [hApp]

/-- **Unified `K`-step outward terminal propagation (`R22` L99):**
for any fixed depth `K : ℕ` and input radius `R_in > 0`, constructs composed outward holomorphic
maps `Ψ n j : ball 0 R_in → ℂ × ℂ` (`j ≤ K`) from inward index `K` to `j`, converging uniformly
to `outLimComp ... K j`, with `(0, 0) ↦ (0, 0)`, uniform bounds `R_out j`, real-valuedness,
`cJacDet = 1`, exact one-step `sectionLiftStep` consistency, and exact derivative `transferMat`
at `(0, 0)`. -/
theorem exists_terminal_outward_maps {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (S : ConvergingExteriorSeq F)
    (K : ℕ) (R_in : ℝ) (hRin : 0 < R_in) :
    ∃ (Ψ : ℕ → ℕ → ℂ × ℂ → ℂ × ℂ) (R_out : ℕ → ℝ),
      (∀ j ≤ K, 0 < R_out j) ∧
      (∀ n, Ψ n K = id) ∧
      (∀ j ≤ K, ∀ᶠ n in atTop, DifferentiableOn ℂ (Ψ n j) (ball ((0 : ℂ), (0 : ℂ)) R_in)) ∧
      (∀ j ≤ K, TendstoUniformlyOn (fun n => Ψ n j)
        (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K j)
        atTop (closedBall ((0 : ℂ), (0 : ℂ)) R_in)) ∧
      (∀ j ≤ K, ∀ᶠ n in atTop, Ψ n j (0, 0) = (0, 0)) ∧
      (∀ j ≤ K, ∀ᶠ n in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ n j ζ‖ < R_out j) ∧
      (∀ j ≤ K, ∀ᶠ n in atTop, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
        (Ψ n j (u, v)).1.im = 0 ∧ (Ψ n j (u, v)).2.im = 0) ∧
      (∀ j ≤ K, ∀ᶠ n in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet (Ψ n j) ζ = 1) ∧
      (∀ j < K, ∀ᶠ n in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
        if S.inwardFwd then
          centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) true j)) (Ψ n j ζ) = Ψ n (j + 1) ζ
        else
          Ψ n j ζ = centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) false (j + 1))) (Ψ n (j + 1) ζ)) ∧
      (∀ j ≤ K, ∀ᶠ n in atTop, ∀ w : ℂ × ℂ, fderiv ℂ (Ψ n j) (0, 0) w =
        matAppComplex (transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
          (inwardDate (S.o_ext n) S.inwardFwd K) (inwardDate (S.o_ext n) S.inwardFwd j)) w) := by
  have hM_lim : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
      ‖outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K j ζ‖ + 2 ≤ M := fun j => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall ((0 : ℂ), (0 : ℂ)) R_in).exists_bound_of_continuousOn
      (differentiable_outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K j).continuous.continuousOn
    exact ⟨max B 0 + 2, by linarith [le_max_right B 0], fun ζ hζ => by linarith [hB ζ hζ, le_max_left B 0]⟩
  let R_out : ℕ → ℝ := fun j => (hM_lim j).choose
  have hRout_pos : ∀ j, 0 < R_out j := fun j => (hM_lim j).choose_spec.1
  have hRout_bd : ∀ j, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
      ‖outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K j ζ‖ + 2 ≤ R_out j :=
    fun j => (hM_lim j).choose_spec.2
  have hstep_ex : ∀ j : ℕ, _ := fun j =>
    exists_outward_step_seq hC S j (R_out (j + 1)) 1 (hRout_pos (j + 1)) zero_lt_one
  let step : ℕ → ℕ → ℂ × ℂ → ℂ × ℂ := fun j => (hstep_ex j).choose
  have hstep_spec : ∀ j : ℕ, _ := fun j => (hstep_ex j).choose_spec
  let Ψ : ℕ → ℕ → ℂ × ℂ → ℂ × ℂ := fun n j =>
    Nat.rec (motive := fun _ => ℂ × ℂ → ℂ × ℂ) id
      (fun d prev ζ => step (K - (d + 1)) n (prev ζ)) (K - j)
  have hΨ_self : ∀ n, Ψ n K = id := fun n => by simp [Ψ]
  have hΨ_rec : ∀ n {j : ℕ}, j < K → ∀ ζ, Ψ n j ζ = step j n (Ψ n (j + 1) ζ) := by
    intro n j hj ζ; dsimp only [Ψ]
    have heq : K - j = (K - (j + 1)) + 1 := by omega
    have hsub : K - ((K - (j + 1)) + 1) = j := by omega
    rw [heq]; dsimp only; rw [hsub]
  have hks_nhds : Tendsto S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ S.hks_lim (Eventually.of_forall S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  have hind : ∀ d ≤ K, let j := K - d
      (∀ᶠ n in atTop, DifferentiableOn ℂ (Ψ n j) (ball ((0 : ℂ), (0 : ℂ)) R_in)) ∧
      TendstoUniformlyOn (fun n => Ψ n j)
        (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K j)
        atTop (closedBall ((0 : ℂ), (0 : ℂ)) R_in) ∧
      (∀ᶠ n in atTop, Ψ n j (0, 0) = (0, 0)) ∧
      (∀ᶠ n in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ n j ζ‖ < R_out j) ∧
      (∀ᶠ n in atTop, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
        (Ψ n j (u, v)).1.im = 0 ∧ (Ψ n j (u, v)).2.im = 0) ∧
      (∀ᶠ n in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet (Ψ n j) ζ = 1) ∧
      (∀ᶠ n in atTop, ∀ w : ℂ × ℂ, fderiv ℂ (Ψ n j) (0, 0) w =
        matAppComplex (transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
          (inwardDate (S.o_ext n) S.inwardFwd K) (inwardDate (S.o_ext n) S.inwardFwd j)) w) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hΨ_self, outLimComp_self]
      refine ⟨Eventually.of_forall fun _ => differentiableOn_id,
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε,
        Eventually.of_forall fun _ => rfl,
        Eventually.of_forall fun _ ζ hζ => by
          have h1 := hRout_bd K ζ hζ; rw [outLimComp_self] at h1; linarith,
        Eventually.of_forall fun _ u v _ => ⟨Complex.ofReal_im u, Complex.ofReal_im v⟩,
        Eventually.of_forall fun _ ζ _ => cJacDet_id ζ,
        Eventually.of_forall fun n w => by
          rw [transferMat_self, matAppComplex_one, (hasFDerivAt_id ((0 : ℂ), (0 : ℂ))).fderiv]; rfl⟩
    | succ d ih =>
      intro hdK
      obtain ⟨hdiff_p, hunif_p, h0_p, hbd_p, hre_p, hdet_p, hfd_p⟩ := ih (by omega)
      set j := K - (d + 1)
      have hjK : j < K := by omega
      have hj1 : j + 1 = K - d := by omega
      have hΨ_eq : ∀ n, Ψ n j = step j n ∘ Ψ n (j + 1) := fun n => funext (hΨ_rec n hjK)
      rw [← hj1] at hdiff_p hunif_p h0_p hbd_p hre_p hdet_p hfd_p
      obtain ⟨hs_diff, hs_unif, hs_zero, _, hs_real, hs_det, hs_fd⟩ := hstep_spec j
      have hdiff_j : ∀ᶠ n in atTop, DifferentiableOn ℂ (Ψ n j) (ball ((0 : ℂ), (0 : ℂ)) R_in) := by
        filter_upwards [hs_diff, hdiff_p, hbd_p] with n hsd hpd hpb
        rw [hΨ_eq n]
        exact hsd.comp hpd fun ζ hζ => by
          show dist (Ψ n (j + 1) ζ) (0 : ℂ × ℂ) < R_out (j + 1)
          rw [dist_zero_right]; exact hpb ζ (ball_subset_closedBall hζ)
      have hunif_j : TendstoUniformlyOn (fun n => Ψ n j)
          (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K j)
          atTop (closedBall ((0 : ℂ), (0 : ℂ)) R_in) := by
        have huc : UniformContinuousOn (outLimStep S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j)
            (closedBall ((0 : ℂ), (0 : ℂ)) (R_out (j + 1))) :=
          (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
            (differentiable_outLimStep S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j).continuous.continuousOn
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
        have h1 := (Metric.tendstoUniformlyOn_iff.mp hs_unif) (ε / 2) (half_pos hε)
        have h2 := (Metric.tendstoUniformlyOn_iff.mp hunif_p) δ hδ_pos
        filter_upwards [h1, h2, hbd_p] with n hn1 hn2 hpb ζ hζ
        rw [hΨ_rec n hjK, outLimComp_step S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ hjK]
        have hp_in : Ψ n (j + 1) ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R_out (j + 1)) := by
          show dist _ (0 : ℂ × ℂ) ≤ R_out (j + 1); rw [dist_zero_right]; exact (hpb ζ hζ).le
        have hlim_in : outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K (j + 1) ζ ∈
            closedBall ((0 : ℂ), (0 : ℂ)) (R_out (j + 1)) := by
          show dist _ (0 : ℂ × ℂ) ≤ R_out (j + 1); rw [dist_zero_right]; linarith [hRout_bd (j + 1) ζ hζ]
        exact (dist_triangle _ _ _).trans_lt (by linarith [hn1 (Ψ n (j + 1) ζ) hp_in, hδ _ hlim_in _ hp_in (hn2 ζ hζ)])
      have h0_j : ∀ᶠ n in atTop, Ψ n j (0, 0) = (0, 0) := by
        filter_upwards [hs_zero, h0_p] with n hsz hp0
        rw [hΨ_rec n hjK, hp0]; exact hsz
      have hbd_j : ∀ᶠ n in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ n j ζ‖ < R_out j := by
        have h1 := (Metric.tendstoUniformlyOn_iff.mp hunif_j) 1 zero_lt_one
        exact h1.mono fun n hn ζ hζ => by
          have hd := hn ζ hζ; rw [dist_comm, dist_eq_norm] at hd
          have htri := norm_add_le (Ψ n j ζ - outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K j ζ)
            (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ K j ζ)
          simp only [sub_add_cancel] at htri; linarith [hRout_bd j ζ hζ]
      have hre_j : ∀ᶠ n in atTop, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
          (Ψ n j (u, v)).1.im = 0 ∧ (Ψ n j (u, v)).2.im = 0 := by
        filter_upwards [hs_real, hre_p, hbd_p] with n hsr hpr hpb u v huv
        have h1 := hpr u v huv
        have hpeq : Ψ n (j + 1) (u, v) = (((Ψ n (j + 1) (u, v)).1.re : ℂ), ((Ψ n (j + 1) (u, v)).2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl h1.1) (Complex.ext rfl h1.2)
        have hmem : Ψ n (j + 1) (u, v) ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R_out (j + 1)) := by
          show dist _ (0 : ℂ × ℂ) ≤ R_out (j + 1); rw [dist_zero_right]; exact (hpb _ huv).le
        rw [hΨ_rec n hjK, hpeq]; exact hsr _ _ (hpeq ▸ hmem)
      have hdet_j : ∀ᶠ n in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet (Ψ n j) ζ = 1 := by
        filter_upwards [hs_diff, hs_det, hdiff_p, hdet_p, hbd_p] with n hsd hsdt hpd hpdt hpb ζ hζ
        have hmem : Ψ n (j + 1) ζ ∈ ball ((0 : ℂ), (0 : ℂ)) (R_out (j + 1)) := by
          show dist _ (0 : ℂ × ℂ) < R_out (j + 1); rw [dist_zero_right]; exact hpb ζ (ball_subset_closedBall hζ)
        rw [hΨ_eq n, cJacDet_comp (hsd.differentiableAt (isOpen_ball.mem_nhds hmem))
          (hpd.differentiableAt (isOpen_ball.mem_nhds hζ)), hsdt _ hmem, hpdt ζ hζ, mul_one]
      have hfd_j : ∀ᶠ n in atTop, ∀ w : ℂ × ℂ, fderiv ℂ (Ψ n j) (0, 0) w =
          matAppComplex (transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
            (inwardDate (S.o_ext n) S.inwardFwd K) (inwardDate (S.o_ext n) S.inwardFwd j)) w := by
        filter_upwards [hks_nhds.eventually hgerms, S.horb_good, hs_diff, hs_fd, hdiff_p, h0_p, hfd_p] with
          n hg hgd hsd hsf hpd hp0 hpf w
        have hda_p : HasFDerivAt (Ψ n (j + 1)) (fderiv ℂ (Ψ n (j + 1)) (0, 0)) (0, 0) :=
          (hpd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hRin))).hasFDerivAt
        have hda_s : HasFDerivAt (step j n) (fderiv ℂ (step j n) (0, 0)) (Ψ n (j + 1) (0, 0)) := by
          rw [hp0]; exact (hsd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (hRout_pos (j + 1))))).hasFDerivAt
        have hcomp : fderiv ℂ (Ψ n j) (0, 0) =
            (fderiv ℂ (step j n) (0, 0)).comp (fderiv ℂ (Ψ n (j + 1)) (0, 0)) := by
          rw [hΨ_eq n]; exact (hda_s.comp ((0 : ℂ), (0 : ℂ)) hda_p).fderiv
        rw [hcomp, ContinuousLinearMap.comp_apply, hsf, hpf, ← matAppComplex_mul]
        have hdet_all : ∀ t : ℤ, ((F.sec (S.ks n)).returnDeriv (S.orb n t)).det = 1 :=
          fun t => (hg.2.2.2.2.2 (S.orb n t) (hgd t)).2.2.2.2.1
        rw [transferMat_comp hdet_all]
      exact ⟨hdiff_j, hunif_j, h0_j, hbd_j, hre_j, hdet_j, hfd_j⟩
  have hget : ∀ j ≤ K, _ := fun j hj => by
    have h := hind (K - j) (Nat.sub_le K j); rwa [Nat.sub_sub_self hj] at h
  refine ⟨Ψ, R_out, fun j _ => hRout_pos j, hΨ_self,
    fun j hj => (hget j hj).1, fun j hj => (hget j hj).2.1,
    fun j hj => (hget j hj).2.2.1, fun j hj => (hget j hj).2.2.2.1,
    fun j hj => (hget j hj).2.2.2.2.1, fun j hj => (hget j hj).2.2.2.2.2.1, ?_,
    fun j hj => (hget j hj).2.2.2.2.2.2⟩
  intro j hj
  filter_upwards [(hstep_spec j).2.2.2.1, (hget (j + 1) hj).2.2.2.1] with n hst hbd ζ hζ
  have hmem : Ψ n (j + 1) ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R_out (j + 1)) := by
    show dist _ (0 : ℂ × ℂ) ≤ R_out (j + 1); rw [dist_zero_right]; exact (hbd ζ hζ).le
  rw [hΨ_rec n hj ζ]; exact hst (Ψ n (j + 1) ζ) hmem

end

end SmallParameterStandardMap.R22.Step2b2
