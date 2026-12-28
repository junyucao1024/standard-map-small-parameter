module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2a2_ExtCurveZAndMtr
public import SmallParameterStandardMap.Convergence.R22.Step6a2b2b_ColShortOuter

@[expose] public section

/-!
# R22 Step 6a2c2b2b1: Deep-Arm + Finite Exterior Window Match for Every Grid Entry

Connects the row/column anchor curve `(anc.u_ext, extZ.u_ext_Z, extZ.M_tr_Z, anc.L_ao, anc.T_az, anc.Y_arc)`
to every grid entry `(r, c)` (`1 ≤ m ≤ M_idx`) across both the deep arm (`[u_last, J_peak]`, `[0, J_peak]`)
and the finite exterior window (`[-K_shift, K_0]`):
1. `eventually_of_bdd_nat` & `tendsto_of_bdd_nat`: upgrade bounded-nat subsequence properties to `atTop`.
2. `fderiv_centeredSectionLiftStep_shifted_eq_at`: shifted-point `fderiv ℂ` equality requiring only
   `DifferentiableAt` (applicable on arbitrary exterior balls `ball 0 R`).
3. `M_tr_Z_eq_D_mul_inv` & `L_ao_eq_D_mul_inv`: chain `extZ.hM_step` and `anc.L_ao` against any
   `det ≠ 0` matrix family `D` matching step derivatives.
4. `finite_window_match_prop`: downward propagation of `(phaseLift mod ℤ, energy, fderiv)` across
   the finite exterior window `[-K_shift, K_0]` using `hper_cyl` and `hinj_cyl`.
5. `EntryExteriorMatch` & `build_entry_exterior_match`: exports fast-state convergence of `orb_rc`
   at `o_anc`, exact `P`-side transfer identities, and exact `Q`-side `Φ_Q` / `Y_arc` / `DΦ_Q`
   neighborhood identities near `s_move`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Finite-Range Full-Sequence Upgrades & Shifted `fderiv` Equality -/

/-- If `K n ≤ K_max` eventually and `P (σ n)` holds eventually along every strictly increasing
subsequence on which `K` is constant, then `P n` holds eventually along the full sequence. -/
lemma eventually_of_bdd_nat {K_max : ℕ} {K : ℕ → ℕ} {P : ℕ → Prop}
    (hK : ∀ᶠ n in atTop, K n ≤ K_max)
    (hsub : ∀ k ≤ K_max, ∀ σ : ℕ → ℕ, StrictMono σ → (∀ n, K (σ n) = k) → ∀ᶠ n in atTop, P (σ n)) :
    ∀ᶠ n in atTop, P n := by
  by_contra hnot
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hK
  have hex : ∀ a : ℕ, ∃ b > a, N₀ ≤ b ∧ ¬ P b := fun a => by
    by_contra hall; push Not at hall
    exact hnot (Filter.eventually_atTop.mpr ⟨max (a + 1) N₀, fun n hn => hall n (by omega) (by omega)⟩)
  let σ₀ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev => (hex prev).choose
  have hσ₀ : StrictMono σ₀ := strictMono_nat_of_lt_succ fun r => (hex (σ₀ r)).choose_spec.1
  have hσ₀_bad : ∀ r, N₀ ≤ σ₀ r ∧ ¬ P (σ₀ r) := fun r => by
    cases r with | zero => exact (hex 0).choose_spec.2 | succ r => exact (hex (σ₀ r)).choose_spec.2
  let f : ℕ → Fin (K_max + 1) := fun r => ⟨K (σ₀ r), Nat.lt_succ_of_le (hN₀ (σ₀ r) (hσ₀_bad r).1)⟩
  obtain ⟨k_fin, hk_inf⟩ := Finite.exists_infinite_fiber f
  have hinf : { r : ℕ | K (σ₀ r) = k_fin.val }.Infinite :=
    (Set.infinite_coe_iff.mp hk_inf).mono fun r hr => congrArg Fin.val (hr : f r = k_fin)
  have hex_r : ∀ a : ℕ, ∃ b > a, K (σ₀ b) = k_fin.val := fun a => by
    obtain ⟨b, hb1, hb2⟩ := hinf.exists_gt a; exact ⟨b, hb2, hb1⟩
  let τ : ℕ → ℕ := Nat.rec (hex_r 0).choose fun _ prev => (hex_r prev).choose
  have hτ : StrictMono τ := strictMono_nat_of_lt_succ fun r => (hex_r (τ r)).choose_spec.1
  have hτ_k : ∀ r, K (σ₀ (τ r)) = k_fin.val := fun r => by
    cases r with | zero => exact (hex_r 0).choose_spec.2 | succ r => exact (hex_r (τ r)).choose_spec.2
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hsub k_fin.val (Nat.lt_succ_iff.mp k_fin.isLt) (σ₀ ∘ τ) (hσ₀.comp hτ) hτ_k)
  exact (hσ₀_bad (τ M)).2 (hM M le_rfl)

/-- Topological `Tendsto` upgrade from bounded-parameter constant subsequences. -/
lemma tendsto_of_bdd_nat {α : Type*} [TopologicalSpace α] {K_max : ℕ} {K : ℕ → ℕ} {x : ℕ → α} {L : α}
    (hK : ∀ᶠ n in atTop, K n ≤ K_max)
    (hsub : ∀ k ≤ K_max, ∀ σ : ℕ → ℕ, StrictMono σ → (∀ n, K (σ n) = k) → Tendsto (fun n => x (σ n)) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) := by
  rw [Filter.tendsto_def]; intro U hU
  exact eventually_of_bdd_nat hK fun k hk σ hσ hKσ => (hsub k hk σ hσ hKσ).eventually hU

/-- Integer-turn periodicity of `F.sectionLiftStep` on the enlarged real cylinder when both
endpoints have nonzero output energy. -/
lemma sectionLiftStep_add_int_cyl {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {i : Bool} {x w : ℝ}
    (hstep : ∀ x' : ℝ, (F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).2.re ≠ 0 →
      F.sectionLiftStep k i (((x' + 1 : ℝ) : ℂ), (w : ℂ)) =
        ((F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).1 + 1,
         (F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).2))
    (m : ℤ)
    (hne₀ : (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0)
    (hne₁ : (F.sectionLiftStep k i (((x + (m : ℝ) : ℝ) : ℂ), (w : ℂ))).2.re ≠ 0) :
    F.sectionLiftStep k i (((x + (m : ℝ) : ℝ) : ℂ), (w : ℂ)) =
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + (m : ℂ),
       (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2) := by
  have hnat : ∀ (n : ℕ) (x' : ℝ), (F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).2.re ≠ 0 →
      F.sectionLiftStep k i (((x' + (n : ℝ) : ℝ) : ℂ), (w : ℂ)) =
        ((F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).1 + (n : ℂ),
         (F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).2) := by
    intro n; induction n with
    | zero => intro x' _; simp
    | succ d ih =>
      intro x' hne'
      have hih := ih x' hne'
      have hne_d : (F.sectionLiftStep k i (((x' + (d : ℝ) : ℝ) : ℂ), (w : ℂ))).2.re ≠ 0 := by rw [hih]; exact hne'
      have h1 := hstep (x' + (d : ℝ)) hne_d
      rw [show x' + ((d + 1 : ℕ) : ℝ) = (x' + (d : ℝ)) + 1 by push_cast; ring, h1, hih]
      ext <;> simp [add_assoc]
  cases m with
  | ofNat n => simpa using hnat n x hne₀
  | negSucc n =>
    have hback := hnat (n + 1) (x + (Int.negSucc n : ℝ)) hne₁
    rw [show x + (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = x by rw [Int.cast_negSucc]; push_cast; ring] at hback
    have h1 := congrArg Prod.fst hback
    have h2 := congrArg Prod.snd hback
    ext
    · rw [h1, Int.cast_negSucc]; push_cast; ring
    · exact h2.symm

/-- Shifted-point `fderiv ℂ` equality for `centeredSectionLiftStep` requiring only `DifferentiableAt`
at the two real points `u₁, u₂`. -/
lemma fderiv_centeredSectionLiftStep_shifted_eq_at {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    {z₁ z₂ : Torus} {u₁ u₂ : ℂ × ℂ} {m : ℤ}
    (hsh : (F.sec k).sheet z₁ = (F.sec k).sheet z₂)
    (hu₁_im : u₁.1.im = 0 ∧ u₁.2.im = 0) (hu₂_im : u₂.1.im = 0 ∧ u₂.2.im = 0)
    (hx : F.phaseLift k z₁ + u₁.1.re = F.phaseLift k z₂ + (m : ℝ) + u₂.1.re)
    (hw : (F.sec k).energy z₁ + u₁.2.re = (F.sec k).energy z₂ + u₂.2.re)
    (hda₁ : DifferentiableAt ℂ (centeredSectionLiftStep F k z₁) u₁)
    (hda₂ : DifferentiableAt ℂ (centeredSectionLiftStep F k z₂) u₂)
    (hcyl : |h_mult k * ((F.sec k).energy z₁ + u₁.2.re)| < (3 / 2 : ℝ) * C)
    (hne₁ : (F.sectionLiftStep k ((F.sec k).sheet z₁)
      (((F.phaseLift k z₁ + u₁.1.re : ℝ) : ℂ), (((F.sec k).energy z₁ + u₁.2.re : ℝ) : ℂ))).2.re ≠ 0)
    (hne₂ : (F.sectionLiftStep k ((F.sec k).sheet z₂)
      (((F.phaseLift k z₂ + u₂.1.re : ℝ) : ℂ), (((F.sec k).energy z₂ + u₂.2.re : ℝ) : ℂ))).2.re ≠ 0) :
    fderiv ℂ (centeredSectionLiftStep F k z₁) u₁ = fderiv ℂ (centeredSectionLiftStep F k z₂) u₂ := by
  let g₁ := centeredSectionLiftStep F k z₁
  let g₂ := centeredSectionLiftStep F k z₂
  have hu₁_eq : u₁ = ofReal2 (u₁.1.re, u₁.2.re) := Prod.ext (Complex.ext rfl hu₁_im.1) (Complex.ext rfl hu₁_im.2)
  have hu₂_eq : u₂ = ofReal2 (u₂.1.re, u₂.2.re) := Prod.ext (Complex.ext rfl hu₂_im.1) (Complex.ext rfl hu₂_im.2)
  have hline : ∀ (u : ℂ × ℂ) (v : ℝ × ℝ), HasDerivAt (fun t : ℝ => u + (t : ℂ) • ofReal2 v) (ofReal2 v) (0 : ℝ) :=
    fun u v => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (v.1 : ℂ)) (v.1 : ℂ) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (v.1 : ℂ)
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * (v.2 : ℂ)) (v.2 : ℂ) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (v.2 : ℂ)
      exact (h1.const_add u.1).prodMk (h2.const_add u.2)
  apply clm2C_eq_of_real_eq; intro v
  let γ₁ : ℝ → ℂ × ℂ := fun t => u₁ + (t : ℂ) • ofReal2 v
  let γ₂ : ℝ → ℂ × ℂ := fun t => u₂ + (t : ℂ) • ofReal2 v
  have hcomp₁ : HasDerivAt (fun t : ℝ => g₁ (γ₁ t)) (fderiv ℂ g₁ u₁ (ofReal2 v)) (0 : ℝ) := by
    have h0 : γ₁ 0 = u₁ := by simp [γ₁]
    exact (by rw [h0]; exact hda₁.hasFDerivAt.restrictScalars ℝ :
      HasFDerivAt g₁ ((fderiv ℂ g₁ u₁).restrictScalars ℝ) (γ₁ 0)).comp_hasDerivAt (0 : ℝ) (hline u₁ v)
  have hcomp₂ : HasDerivAt (fun t : ℝ => g₂ (γ₂ t)) (fderiv ℂ g₂ u₂ (ofReal2 v)) (0 : ℝ) := by
    have h0 : γ₂ 0 = u₂ := by simp [γ₂]
    exact (by rw [h0]; exact hda₂.hasFDerivAt.restrictScalars ℝ :
      HasFDerivAt g₂ ((fderiv ℂ g₂ u₂).restrictScalars ℝ) (γ₂ 0)).comp_hasDerivAt (0 : ℝ) (hline u₂ v)
  have hcyl_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |h_mult k * ((F.sec k).energy z₁ + u₁.2.re + t * v.2)| < (3 / 2 : ℝ) * C := by
    have hc : Continuous (fun t : ℝ => |h_mult k * ((F.sec k).energy z₁ + u₁.2.re + t * v.2)|) := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hcyl))
  have hne_ev : ∀ (z : Torus) (u : ℂ × ℂ), u = ofReal2 (u.1.re, u.2.re) →
      ContinuousAt (fun t : ℝ => centeredSectionLiftStep F k z (u + (t : ℂ) • ofReal2 v)) (0 : ℝ) →
      (F.sectionLiftStep k ((F.sec k).sheet z)
        (((F.phaseLift k z + u.1.re : ℝ) : ℂ), (((F.sec k).energy z + u.2.re : ℝ) : ℂ))).2.re ≠ 0 →
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        (F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + u.1.re + t * v.1 : ℝ) : ℂ),
           (((F.sec k).energy z + u.2.re + t * v.2 : ℝ) : ℂ))).2.re ≠ 0 := by
    intro z u hu_eq hcont hne
    have hc : ContinuousAt (fun t : ℝ => (centeredSectionLiftStep F k z (u + (t : ℂ) • ofReal2 v)).2.re) (0 : ℝ) :=
      Complex.reCLM.continuous.continuousAt.comp (continuous_snd.continuousAt.comp hcont)
    have hval : ∀ t : ℝ, (centeredSectionLiftStep F k z (u + (t : ℂ) • ofReal2 v)).2.re +
        (F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ))).2.re =
        (F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + u.1.re + t * v.1 : ℝ) : ℂ),
           (((F.sec k).energy z + u.2.re + t * v.2 : ℝ) : ℂ))).2.re := fun t => by
      dsimp [centeredSectionLiftStep]
      have harg : ((F.phaseLift k z : ℂ) + (u.1 + (t : ℂ) * (ofReal2 v).1),
          ((F.sec k).energy z : ℂ) + (u.2 + (t : ℂ) * (ofReal2 v).2)) =
          (((F.phaseLift k z + u.1.re + t * v.1 : ℝ) : ℂ),
           (((F.sec k).energy z + u.2.re + t * v.2 : ℝ) : ℂ)) := by
        rw [hu_eq]; ext <;> simp [ofReal2] <;> ring
      rw [harg, sub_add_cancel]
    exact ((hc.add continuousAt_const).congr (Eventually.of_forall hval)).eventually
      (isOpen_ne.mem_nhds (by simpa using hne))
  have hne₁_ev := hne_ev z₁ u₁ hu₁_eq hcomp₁.continuousAt hne₁
  have hne₂_ev := hne_ev z₂ u₂ hu₂_eq hcomp₂.continuousAt hne₂
  let base₁ := F.sectionLiftStep k ((F.sec k).sheet z₁) ((F.phaseLift k z₁ : ℂ), ((F.sec k).energy z₁ : ℂ))
  let base₂ := F.sectionLiftStep k ((F.sec k).sheet z₂) ((F.phaseLift k z₂ : ℂ), ((F.sec k).energy z₂ : ℂ))
  let c_shift : ℂ × ℂ := ((m : ℂ) + base₂.1 - base₁.1, base₂.2 - base₁.2)
  have hev_eq : (fun t : ℝ => g₁ (γ₁ t)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => g₂ (γ₂ t) + c_shift) := by
    filter_upwards [hcyl_ev, hne₁_ev, hne₂_ev] with t ht_cyl ht_ne1 ht_ne2
    have hshift := sectionLiftStep_add_int_cyl F (k := k) (i := (F.sec k).sheet z₂)
      (x := F.phaseLift k z₂ + u₂.1.re + t * v.1) (w := (F.sec k).energy z₂ + u₂.2.re + t * v.2)
      (fun x' hne' => (hper_cyl _ x' _ (by rwa [← hw])).2 hne' |>.2) m ht_ne2 (by
        have hxeq : F.phaseLift k z₂ + u₂.1.re + t * v.1 + (m : ℝ) = F.phaseLift k z₁ + u₁.1.re + t * v.1 := by linarith
        rw [hxeq, ← hw, ← hsh]; exact ht_ne1)
    have hxeq : (F.phaseLift k z₁ : ℂ) + (γ₁ t).1 = ((F.phaseLift k z₂ + u₂.1.re + t * v.1 + (m : ℝ) : ℝ) : ℂ) := by
      dsimp [γ₁]; rw [hu₁_eq, show F.phaseLift k z₂ + u₂.1.re + t * v.1 + (m : ℝ) = F.phaseLift k z₁ + u₁.1.re + t * v.1 by linarith]
      simp [ofReal2]; ring
    have hweq : ((F.sec k).energy z₁ : ℂ) + (γ₁ t).2 = (((F.sec k).energy z₂ + u₂.2.re + t * v.2 : ℝ) : ℂ) := by
      dsimp [γ₁]; rw [hu₁_eq, show (F.sec k).energy z₂ + u₂.2.re + t * v.2 = (F.sec k).energy z₁ + u₁.2.re + t * v.2 by linarith]
      simp [ofReal2]; ring
    have hxeq2 : (F.phaseLift k z₂ : ℂ) + (γ₂ t).1 = ((F.phaseLift k z₂ + u₂.1.re + t * v.1 : ℝ) : ℂ) := by
      dsimp [γ₂]; rw [hu₂_eq]; simp [ofReal2]; ring
    have hweq2 : ((F.sec k).energy z₂ : ℂ) + (γ₂ t).2 = (((F.sec k).energy z₂ + u₂.2.re + t * v.2 : ℝ) : ℂ) := by
      dsimp [γ₂]; rw [hu₂_eq]; simp [ofReal2]; ring
    dsimp only [g₁, g₂, centeredSectionLiftStep, c_shift]
    rw [hxeq, hweq, hxeq2, hweq2, hsh, hshift]
    ext <;> dsimp only [Prod.fst_add, Prod.snd_add, base₁, base₂] <;> rw [hsh] <;> ring
  exact hcomp₁.unique ((hcomp₂.add_const c_shift).congr_of_eventuallyEq hev_eq)

/-! ## 2. Matrix-Chain Identities & Finite-Window Outward Propagation -/

/-- Chaining `M_tr` against any `det ≠ 0` matrix family `D` satisfying `D (i + 1) = M_step i * D i`. -/
lemma M_tr_eq_D_mul_inv {K_shift : ℕ} {o_anc : ℤ} {inwardFwd : Bool}
    {M_tr : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {D M_step : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM0 : M_tr 0 = 1)
    (hD_det : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → (D (if inwardFwd then o_anc + k else o_anc - k)).det ≠ 0)
    (hD_step : ∀ k : ℤ, -(K_shift : ℤ) ≤ k → k < (K_shift : ℤ) →
      if inwardFwd then D (o_anc + (k + 1)) = M_step (o_anc + k) * D (o_anc + k)
      else D (o_anc - k) = M_step (o_anc - (k + 1)) * D (o_anc - (k + 1)))
    (hM_step : ∀ k : ℤ, -(K_shift : ℤ) ≤ k → k < (K_shift : ℤ) →
      if inwardFwd then M_tr (k + 1) * M_step (o_anc + k) = M_tr k
      else M_tr (k + 1) = M_tr k * M_step (o_anc - (k + 1))) :
    ∀ k : ℤ, |k| ≤ (K_shift : ℤ) →
      M_tr k = D o_anc * (D (if inwardFwd then o_anc + k else o_anc - k))⁻¹ := by
  have hbase : M_tr 0 = D o_anc * (D (if inwardFwd then o_anc + 0 else o_anc - 0))⁻¹ := by
    have hd0 := hD_det 0 (by simp)
    rw [hM0]; simp only [add_zero, sub_zero, ite_self] at hd0 ⊢
    exact (Matrix.mul_nonsing_inv (D o_anc) (isUnit_iff_ne_zero.mpr hd0)).symm
  have hstep_fwd : ∀ k : ℤ, -(K_shift : ℤ) ≤ k → k < (K_shift : ℤ) →
      M_tr k = D o_anc * (D (if inwardFwd then o_anc + k else o_anc - k))⁻¹ →
      M_tr (k + 1) = D o_anc * (D (if inwardFwd then o_anc + (k + 1) else o_anc - (k + 1)))⁻¹ := fun k hk1 hk2 heq => by
    have hDs := hD_step k hk1 hk2; have hMs := hM_step k hk1 hk2
    have hdk := hD_det k (abs_le.mpr ⟨hk1, hk2.le⟩)
    have hdk1 := hD_det (k + 1) (abs_le.mpr ⟨by omega, by omega⟩)
    by_cases hf : inwardFwd = true
    · simp only [hf, ↓reduceIte] at hDs hMs hdk hdk1 heq ⊢
      have hdetM : (M_step (o_anc + k)).det ≠ 0 := fun h0 => hdk1 (by rw [hDs, Matrix.det_mul, h0, zero_mul])
      have hM_eq : M_tr (k + 1) = M_tr k * (M_step (o_anc + k))⁻¹ := by
        rw [← hMs, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetM), Matrix.mul_one]
      have hD_inv : (D (o_anc + (k + 1)))⁻¹ = (D (o_anc + k))⁻¹ * (M_step (o_anc + k))⁻¹ := by
        rw [hDs, Matrix.mul_inv_rev]
      rw [hM_eq, heq, Matrix.mul_assoc, hD_inv]
    · have hf' : inwardFwd = false := Bool.eq_false_iff.mpr hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte] at hDs hMs hdk hdk1 heq ⊢
      have hD_inv : (D (o_anc - k))⁻¹ * M_step (o_anc - (k + 1)) = (D (o_anc - (k + 1)))⁻¹ := by
        have hdetM : (M_step (o_anc - (k + 1))).det ≠ 0 := fun h0 => hdk (by rw [hDs, Matrix.det_mul, h0, zero_mul])
        rw [hDs, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM), Matrix.mul_one]
      rw [hMs, heq, Matrix.mul_assoc, hD_inv]
  have hstep_bwd : ∀ k : ℤ, -(K_shift : ℤ) ≤ k → k < (K_shift : ℤ) →
      M_tr (k + 1) = D o_anc * (D (if inwardFwd then o_anc + (k + 1) else o_anc - (k + 1)))⁻¹ →
      M_tr k = D o_anc * (D (if inwardFwd then o_anc + k else o_anc - k))⁻¹ := fun k hk1 hk2 heq => by
    have hDs := hD_step k hk1 hk2; have hMs := hM_step k hk1 hk2
    have hdk := hD_det k (abs_le.mpr ⟨hk1, hk2.le⟩)
    have hdk1 := hD_det (k + 1) (abs_le.mpr ⟨by omega, by omega⟩)
    by_cases hf : inwardFwd = true
    · simp only [hf, ↓reduceIte] at hDs hMs hdk hdk1 heq ⊢
      have hdetM : (M_step (o_anc + k)).det ≠ 0 := fun h0 => hdk1 (by rw [hDs, Matrix.det_mul, h0, zero_mul])
      rw [← hMs, heq, Matrix.mul_assoc, hDs, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM), Matrix.mul_one]
    · have hf' : inwardFwd = false := Bool.eq_false_iff.mpr hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte] at hDs hMs hdk hdk1 heq ⊢
      have hdetM : (M_step (o_anc - (k + 1))).det ≠ 0 := fun h0 => hdk (by rw [hDs, Matrix.det_mul, h0, zero_mul])
      have hM_eq : M_tr k = M_tr (k + 1) * (M_step (o_anc - (k + 1)))⁻¹ := by
        rw [hMs, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetM), Matrix.mul_one]
      rw [hM_eq, heq, Matrix.mul_assoc, ← Matrix.mul_inv_rev, ← hDs]
  intro k hk; cases k with
  | ofNat m =>
    change |(m : ℤ)| ≤ (K_shift : ℤ) at hk
    change M_tr (m : ℤ) = D o_anc * (D (if inwardFwd then o_anc + (m : ℤ) else o_anc - (m : ℤ)))⁻¹
    have hm : m ≤ K_shift := by have := abs_le.mp hk; omega
    induction m with
    | zero => exact hbase
    | succ d ih =>
      rw [show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; ring]
      exact hstep_fwd (d : ℤ) (by omega) (by omega) (ih (by rw [abs_le]; omega) (by omega))
  | negSucc m =>
    have hm : m < K_shift := by have := abs_le.mp hk; omega
    induction m with
    | zero =>
      have hneg1 : Int.negSucc 0 = (-1 : ℤ) := rfl; rw [hneg1]
      exact hstep_bwd (-1) (by omega) (by omega) (by rw [show (-1 : ℤ) + 1 = 0 by omega]; exact hbase)
    | succ d ih =>
      exact hstep_bwd (Int.negSucc (d + 1)) (by omega) (by omega)
        (by rw [show Int.negSucc (d + 1) + 1 = Int.negSucc d by omega]; exact ih (by rw [abs_le]; omega) (by omega))

/-- Downward propagation of `(phaseLift mod ℤ, energy)` across `[-K_shift, K_0]` starting from
an exact match at `K_0`, using `hper_cyl` (forward) and `hinj_cyl` (backward). -/
lemma finite_window_match_prop {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {o_anc : ℤ} {inwardFwd : Bool}
    {K_shift K_0 : ℕ} {orb₁ orb₂ : ℤ → Torus} {u₁ : ℤ → ℂ × ℂ} {u₂ : ℤ → ℂ × ℂ}
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    (_horb₁_step : ∀ i : ℤ, orb₁ (i + 1) = (F.sec k).returnMap (orb₁ i))
    (_horb₂_step : ∀ i : ℤ, orb₂ (i + 1) = (F.sec k).returnMap (orb₂ i))
    (hmstep₁ : ∀ i : ℤ, ∃ m_st : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet (orb₁ i)) ((F.phaseLift k (orb₁ i) : ℂ), ((F.sec k).energy (orb₁ i) : ℂ)) =
        (((F.phaseLift k (orb₁ (i + 1)) + (m_st : ℝ) : ℝ) : ℂ), (((F.sec k).energy (orb₁ (i + 1)) : ℝ) : ℂ)))
    (hmstep₂ : ∀ i : ℤ, ∃ m_st : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet (orb₂ i)) ((F.phaseLift k (orb₂ i) : ℂ), ((F.sec k).energy (orb₂ i) : ℂ)) =
        (((F.phaseLift k (orb₂ (i + 1)) + (m_st : ℝ) : ℝ) : ℂ), (((F.sec k).energy (orb₂ (i + 1)) : ℝ) : ℂ)))
    (hu₁_real : ∀ j : ℤ, -(K_shift : ℤ) ≤ j → j ≤ (K_0 : ℤ) → (u₁ j).1.im = 0 ∧ (u₁ j).2.im = 0)
    (hu₂_real : ∀ j : ℤ, -(K_shift : ℤ) ≤ j → j ≤ (K_0 : ℤ) →
      let o_j := if inwardFwd then o_anc + j else o_anc - j
      (u₂ o_j).1.im = 0 ∧ (u₂ o_j).2.im = 0)
    (hu₁_step : ∀ j : ℤ, -(K_shift : ℤ) ≤ j → j < (K_0 : ℤ) →
      if inwardFwd then centeredSectionLiftStep F k (orb₁ (o_anc + j)) (u₁ j) = u₁ (j + 1)
      else u₁ j = centeredSectionLiftStep F k (orb₁ (o_anc - (j + 1))) (u₁ (j + 1)))
    (hu₂_step : ∀ j : ℤ, -(K_shift : ℤ) ≤ j → j < (K_0 : ℤ) →
      if inwardFwd then centeredSectionLiftStep F k (orb₂ (o_anc + j)) (u₂ (o_anc + j)) = u₂ (o_anc + (j + 1))
      else u₂ (o_anc - j) = centeredSectionLiftStep F k (orb₂ (o_anc - (j + 1))) (u₂ (o_anc - (j + 1))))
    (hsh_all : ∀ j : ℤ, -(K_shift : ℤ) ≤ j → j ≤ (K_0 : ℤ) →
      let o_j := if inwardFwd then o_anc + j else o_anc - j
      (F.sec k).sheet (orb₁ o_j) = (F.sec k).sheet (orb₂ o_j))
    (hcyl_all : ∀ j : ℤ, -(K_shift : ℤ) ≤ j → j ≤ (K_0 : ℤ) →
      let o_j := if inwardFwd then o_anc + j else o_anc - j
      |h_mult k * ((F.sec k).energy (orb₁ o_j) + (u₁ j).2.re)| < (3 / 2 : ℝ) * C ∧
      |h_mult k * ((F.sec k).energy (orb₂ o_j) + (u₂ o_j).2.re)| < (3 / 2 : ℝ) * C ∧
      (F.sec k).energy (orb₁ o_j) + (u₁ j).2.re ≠ 0 ∧
      (F.sec k).energy (orb₂ o_j) + (u₂ o_j).2.re ≠ 0)
    (hmatch_top : let o_top := if inwardFwd then o_anc + (K_0 : ℤ) else o_anc - (K_0 : ℤ)
      (F.sec k).energy (orb₁ o_top) + (u₁ (K_0 : ℤ)).2.re = (F.sec k).energy (orb₂ o_top) + (u₂ o_top).2.re ∧
      ∃ m : ℤ, F.phaseLift k (orb₁ o_top) + (u₁ (K_0 : ℤ)).1.re = F.phaseLift k (orb₂ o_top) + (m : ℝ) + (u₂ o_top).1.re) :
    ∀ j : ℤ, -(K_shift : ℤ) ≤ j → j ≤ (K_0 : ℤ) →
      let o_j := if inwardFwd then o_anc + j else o_anc - j
      (F.sec k).energy (orb₁ o_j) + (u₁ j).2.re = (F.sec k).energy (orb₂ o_j) + (u₂ o_j).2.re ∧
      ∃ m : ℤ, F.phaseLift k (orb₁ o_j) + (u₁ j).1.re = F.phaseLift k (orb₂ o_j) + (m : ℝ) + (u₂ o_j).1.re := by
  have heval_lift : ∀ (orb : ℤ → Torus) (hmst : ∀ i : ℤ, ∃ m_st : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet (orb i)) ((F.phaseLift k (orb i) : ℂ), ((F.sec k).energy (orb i) : ℂ)) =
        (((F.phaseLift k (orb (i + 1)) + (m_st : ℝ) : ℝ) : ℂ), (((F.sec k).energy (orb (i + 1)) : ℝ) : ℂ)))
      (i : ℤ) (u v : ℂ × ℂ), u.1.im = 0 → u.2.im = 0 → v.1.im = 0 → v.2.im = 0 →
      centeredSectionLiftStep F k (orb i) u = v →
      ∃ m_st : ℤ,
        F.sectionLiftStep k ((F.sec k).sheet (orb i))
          (((F.phaseLift k (orb i) + u.1.re : ℝ) : ℂ), (((F.sec k).energy (orb i) + u.2.re : ℝ) : ℂ)) =
          (((F.phaseLift k (orb (i + 1)) + (m_st : ℝ) + v.1.re : ℝ) : ℂ),
           (((F.sec k).energy (orb (i + 1)) + v.2.re : ℝ) : ℂ)) := fun orb hmst i u v hu1 hu2 hv1 hv2 hst => by
    obtain ⟨m_st, hm⟩ := hmst i
    refine ⟨m_st, ?_⟩
    have hu_eq : ((F.phaseLift k (orb i) : ℂ) + u.1, ((F.sec k).energy (orb i) : ℂ) + u.2) =
        (((F.phaseLift k (orb i) + u.1.re : ℝ) : ℂ), (((F.sec k).energy (orb i) + u.2.re : ℝ) : ℂ)) := by
      ext <;> apply Complex.ext <;> simp [hu1, hu2]
    dsimp only [centeredSectionLiftStep] at hst
    rw [hu_eq, hm] at hst
    have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst
    ext <;> apply Complex.ext
    · have h1r := congrArg Complex.re h1; simp only [Complex.sub_re, Complex.ofReal_re] at h1r ⊢; linarith
    · have h1i := congrArg Complex.im h1; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, hv1] at h1i ⊢; exact h1i
    · have h2r := congrArg Complex.re h2; simp only [Complex.sub_re, Complex.ofReal_re] at h2r ⊢; linarith
    · have h2i := congrArg Complex.im h2; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, hv2] at h2i ⊢; exact h2i
  intro j hj1 hj2
  induction d_len : ((K_0 : ℤ) - j).toNat generalizing j with
  | zero =>
    have hj_eq : j = (K_0 : ℤ) := by omega
    rw [hj_eq]; exact hmatch_top
  | succ d ih =>
    have hj_lt : j < (K_0 : ℤ) := by omega
    obtain ⟨hw_next, m_next, hx_next⟩ := ih (j + 1) (by omega) (by omega) (by omega)
    have hsh_j := hsh_all j hj1 hj2; have hsh_j1 := hsh_all (j + 1) (by omega) (by omega)
    have hcyl_j := hcyl_all j hj1 hj2; have hcyl_j1 := hcyl_all (j + 1) (by omega) (by omega)
    have hu1r_j := hu₁_real j hj1 hj2; have hu1r_j1 := hu₁_real (j + 1) (by omega) (by omega)
    have hu2r_j := hu₂_real j hj1 hj2; have hu2r_j1 := hu₂_real (j + 1) (by omega) (by omega)
    have hst1 := hu₁_step j hj1 hj_lt; have hst2 := hu₂_step j hj1 hj_lt
    by_cases hf : inwardFwd = true
    · simp only [hf, ↓reduceIte] at hw_next hx_next hsh_j hsh_j1 hcyl_j hcyl_j1 hu2r_j hu2r_j1 hst1 hst2 ⊢
      obtain ⟨m1, he1⟩ := heval_lift orb₁ hmstep₁ (o_anc + j) (u₁ j) (u₁ (j + 1)) hu1r_j.1 hu1r_j.2 hu1r_j1.1 hu1r_j1.2 hst1
      obtain ⟨m2, he2⟩ := heval_lift orb₂ hmstep₂ (o_anc + j) (u₂ (o_anc + j)) (u₂ (o_anc + (j + 1)))
        hu2r_j.1 hu2r_j.2 hu2r_j1.1 hu2r_j1.2 hst2
      rw [show o_anc + j + 1 = o_anc + (j + 1) by ring] at he1 he2
      have hinj := hinj_cyl ((F.sec k).sheet (orb₁ (o_anc + j))) ((F.sec k).sheet (orb₂ (o_anc + j)))
        (F.phaseLift k (orb₁ (o_anc + j)) + (u₁ j).1.re) ((F.sec k).energy (orb₁ (o_anc + j)) + (u₁ j).2.re)
        (F.phaseLift k (orb₂ (o_anc + j)) + (u₂ (o_anc + j)).1.re) ((F.sec k).energy (orb₂ (o_anc + j)) + (u₂ (o_anc + j)).2.re)
        hcyl_j.1 hcyl_j.2.1
        (by rw [he1]; simpa using hcyl_j1.2.2.1) (by rw [he2]; simpa using hcyl_j1.2.2.2)
        (by rw [he1, he2]; simp only [Complex.ofReal_re, hw_next, hsh_j])
        (by rw [he1, he2]; simpa using hw_next)
        ⟨m2 - m1 - m_next, by rw [he1, he2]; simp only [Complex.ofReal_re]; push_cast; linarith⟩
      obtain ⟨_, hw_eq, m₀, hx_eq⟩ := hinj
      exact ⟨hw_eq, -m₀, by push_cast; linarith⟩
    · have hf' : inwardFwd = false := Bool.eq_false_iff.mpr hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte] at hw_next hx_next hsh_j hsh_j1 hcyl_j hcyl_j1 hu2r_j hu2r_j1 hst1 hst2 ⊢
      obtain ⟨m1, he1⟩ := heval_lift orb₁ hmstep₁ (o_anc - (j + 1)) (u₁ (j + 1)) (u₁ j) hu1r_j1.1 hu1r_j1.2 hu1r_j.1 hu1r_j.2 hst1.symm
      obtain ⟨m2, he2⟩ := heval_lift orb₂ hmstep₂ (o_anc - (j + 1)) (u₂ (o_anc - (j + 1))) (u₂ (o_anc - j))
        hu2r_j1.1 hu2r_j1.2 hu2r_j.1 hu2r_j.2 hst2.symm
      rw [show o_anc - (j + 1) + 1 = o_anc - j by ring] at he1 he2
      have hshift := sectionLiftStep_add_int_cyl F (k := k) (i := (F.sec k).sheet (orb₂ (o_anc - (j + 1))))
        (x := F.phaseLift k (orb₂ (o_anc - (j + 1))) + (u₂ (o_anc - (j + 1))).1.re)
        (w := (F.sec k).energy (orb₂ (o_anc - (j + 1))) + (u₂ (o_anc - (j + 1))).2.re)
        (fun x' hne' => (hper_cyl _ x' _ hcyl_j1.2.1).2 hne' |>.2) m_next
        (by rw [he2]; simpa using hcyl_j.2.2.2)
        (by
          rw [show F.phaseLift k (orb₂ (o_anc - (j + 1))) + (u₂ (o_anc - (j + 1))).1.re + (m_next : ℝ) =
            F.phaseLift k (orb₁ (o_anc - (j + 1))) + (u₁ (j + 1)).1.re by linarith, ← hw_next, ← hsh_j1, he1]
          simpa using hcyl_j.2.2.1)
      rw [he2, show F.phaseLift k (orb₂ (o_anc - (j + 1))) + (u₂ (o_anc - (j + 1))).1.re + (m_next : ℝ) =
        F.phaseLift k (orb₁ (o_anc - (j + 1))) + (u₁ (j + 1)).1.re by linarith, ← hw_next, ← hsh_j1, he1] at hshift
      have h1r := congrArg (fun p : ℂ × ℂ => p.1.re) hshift
      have h2r := congrArg (fun p : ℂ × ℂ => p.2.re) hshift
      simp only [Complex.ofReal_re, Complex.add_re, Complex.intCast_re] at h1r h2r
      exact ⟨h2r, m2 + m_next - m1, by push_cast; linarith⟩

/-- Matching `L_ao` against any `det ≠ 0` matrix family `D` satisfying `D (i + 1) = M_step i * D i`
along `[min o_anc a_anc, max o_anc a_anc]`. -/
lemma L_ao_eq_D_mul_inv {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {o_anc a_anc : ℤ} {inwardFwd : Bool} {u_ext : ℕ → ℂ → ℂ × ℂ} {s : ℂ}
    {L_ao : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {D : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hord : if inwardFwd then o_anc < a_anc else a_anc < o_anc)
    (hL_id : if inwardFwd then
        (forwardChainCLM F k orb o_anc true u_ext 0 (a_anc - o_anc).natAbs s).comp L_ao = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_ao = forwardChainCLM F k orb o_anc false u_ext 0 (a_anc - o_anc).natAbs s)
    (hD_det : ∀ i ∈ Set.Icc (min o_anc a_anc) (max o_anc a_anc), (D i).det ≠ 0)
    (hD_step : ∀ j < (a_anc - o_anc).natAbs,
      if inwardFwd then
        ∀ w : ℂ × ℂ, fderiv ℂ (centeredSectionLiftStep F k (orb (o_anc + (j : ℤ)))) (u_ext j s) w =
          matAppComplex (D (o_anc + (j : ℤ) + 1) * (D (o_anc + (j : ℤ)))⁻¹) w
      else
        ∀ w : ℂ × ℂ, fderiv ℂ (centeredSectionLiftStep F k (orb (a_anc + (j : ℤ))))
            (u_ext ((a_anc - o_anc).natAbs - j) s) w =
          matAppComplex (D (a_anc + (j : ℤ) + 1) * (D (a_anc + (j : ℤ)))⁻¹) w) :
    ∀ w : ℂ × ℂ, L_ao w = matAppComplex (D o_anc * (D a_anc)⁻¹) w := by
  have hchain : ∀ (a : ℤ) (N : ℕ) (L : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      (∀ r ≤ N, (D (a + (r : ℤ))).det ≠ 0) →
      (∀ r < N, ∀ w : ℂ × ℂ, L r w = matAppComplex (D (a + (r : ℤ) + 1) * (D (a + (r : ℤ)))⁻¹) w) →
      ∀ w : ℂ × ℂ, blockCompCLM L N w = matAppComplex (D (a + (N : ℤ)) * (D a)⁻¹) w := by
    intro a N L hdet hL
    induction N with
    | zero =>
      intro w; simp only [blockCompCLM, ContinuousLinearMap.id_apply, Nat.cast_zero, add_zero]
      have hd0 : (D a).det ≠ 0 := by simpa using hdet 0 le_rfl
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd0), matAppComplex_one]
    | succ d ih =>
      intro w
      have hprev := ih (fun r hr => hdet r (Nat.le_succ_of_le hr)) (fun r hr => hL r (Nat.lt_succ_of_lt hr)) w
      simp only [blockCompCLM, ContinuousLinearMap.comp_apply]
      rw [hprev, hL d (Nat.lt_succ_self d), ← matAppComplex_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D (a + (d : ℤ)))⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet d (Nat.le_succ d))), Matrix.one_mul,
        show a + ((d + 1 : ℕ) : ℤ) = a + (d : ℤ) + 1 by push_cast; ring]
  by_cases hf : inwardFwd = true
  · simp only [hf, ↓reduceIte] at hord hL_id hD_step
    have hka : o_anc + ((a_anc - o_anc).natAbs : ℤ) = a_anc := by omega
    have hfwd : ∀ w : ℂ × ℂ, forwardChainCLM F k orb o_anc true u_ext 0 (a_anc - o_anc).natAbs s w =
        matAppComplex (D a_anc * (D o_anc)⁻¹) w := by
      intro w; dsimp only [forwardChainCLM]; simp only [↓reduceIte, Nat.sub_zero, zero_add, inwardDate]
      have hc := hchain o_anc (a_anc - o_anc).natAbs
        (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (o_anc + (r : ℤ)))) (u_ext r s))
        (fun r hr => hD_det _ ⟨by omega, by omega⟩) (fun r hr => hD_step r hr) w
      rwa [hka] at hc
    have hdo := hD_det o_anc ⟨min_le_left _ _, le_max_left _ _⟩
    have hda := hD_det a_anc ⟨min_le_right _ _, le_max_right _ _⟩
    intro w
    have h1 := congrArg (fun M : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => M w) hL_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfwd] at h1
    have h2 := congrArg (matAppComplex (D o_anc * (D a_anc)⁻¹)) h1
    rw [← matAppComplex_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D a_anc)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hda), Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdo), matAppComplex_one] at h2
    exact h2
  · have hf' : inwardFwd = false := Bool.eq_false_iff.mpr hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte] at hord hL_id hD_step
    have hka : a_anc + ((a_anc - o_anc).natAbs : ℤ) = o_anc := by omega
    intro w; rw [hL_id]; dsimp only [forwardChainCLM]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, inwardDate]
    have hc := hchain a_anc (a_anc - o_anc).natAbs
      (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (o_anc - (((a_anc - o_anc).natAbs - r : ℕ) : ℤ))))
        (u_ext ((a_anc - o_anc).natAbs - r) s))
      (fun r hr => hD_det _ ⟨by omega, by omega⟩)
      (fun r hr u => by
        rw [show o_anc - (((a_anc - o_anc).natAbs - r : ℕ) : ℤ) = a_anc + (r : ℤ) by omega]
        exact hD_step r hr u) w
    rwa [hka] at hc

/-! ## 3. `EntryExteriorMatch` Structure & Main Construction -/

/-- Exact deep-arm + finite-exterior-window matching package for a single anchor `anc` and grid
entry `1 ≤ m ≤ M_idx` (`(idx + 1, m)` for `isP = true`, `(m, idx + 1)` for `isP = false`). -/
structure EntryExteriorMatch {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (M_idx : ℕ) (ω : T.Ω) (idx : ℕ) (isP : Bool)
    (anc : AnchorArcData T deg M_idx ω idx isP) (K_shift : ℕ)
    (extZ : AnchorExtZData T deg M_idx ω idx isP anc K_shift) (m : ℕ) where
  hsh_0 : let r := if isP then idx + 1 else m; let c := if isP then m else idx + 1
    ∀ᶠ n in atTop, (F.sec (ks (T.sub n))).sheet (T.mainOrb n r c ω (anc.EA.S.o_ext n)) = anc.EA.S.i₀
  hs_0 : let r := if isP then idx + 1 else m; let c := if isP then m else idx + 1
    Tendsto (fun n => (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) (T.mainOrb n r c ω (anc.EA.S.o_ext n)))
      atTop (𝓝 anc.EA.S.s₀)
  hq_0 : let r := if isP then idx + 1 else m; let c := if isP then m else idx + 1
    let t_lim := if isP then T.t_pos (m - 1) ω else T.s_pos (m - 1) ω
    Tendsto (fun n =>
      let k := ks (T.sub n); let z := T.mainOrb n r c ω (anc.EA.S.o_ext n)
      let s := (F.sec k).action (h_mult k) z
      ((2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
      atTop (𝓝 ((if anc.EA.S.inwardFwd then (anc.EA.C_canon.Γ 0 t_lim).1 else -(anc.EA.C_canon.Γ 0 t_lim).2 : ℝ) : RadianCircle))
  hp_0 : let r := if isP then idx + 1 else m; let c := if isP then m else idx + 1
    let t_lim := if isP then T.t_pos (m - 1) ω else T.s_pos (m - 1) ω
    Tendsto (fun n =>
      let k := ks (T.sub n); let z := T.mainOrb n r c ω (anc.EA.S.o_ext n)
      let s := (F.sec k).action (h_mult k) z
      let q_r := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z) : ℝ) : RadianCircle))
      atTop (𝓝 ((if anc.EA.S.inwardFwd then (anc.EA.C_canon.Γ 0 t_lim).2 else -(anc.EA.C_canon.Γ 0 t_lim).1 : ℝ) : RadianCircle))
  hP_exact : isP = true → ∀ᶠ n in atTop,
    let r := idx + 1; let c := m; let k := ks (T.sub n)
    let orb := T.mainOrb n r c ω
    let o_anc := T.extP_x n r 0 ω; let a_anc := T.extP_X n r 0 ω; let o_rc := T.extP_x n r c ω
    let k_sh : ℤ := if anc.EA.S.inwardFwd then o_rc - o_anc else o_anc - o_rc
    let param := T.t_move n r c ω
    extZ.M_tr_Z n k_sh param = transferMat (F.sec k).returnDeriv orb o_rc o_anc ∧
    (∀ w : ℂ × ℂ, anc.L_ao n (param : ℂ) w = matAppComplex (transferMat (F.sec k).returnDeriv orb a_anc o_anc) w)
  C_Q : ℝ
  hCQ1 : 1 ≤ C_Q
  Φ_Q : ℕ → ℤ → ℂ × ℂ → ℂ × ℂ
  DΦ_Q : ℕ → ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  p₀_Q : ℕ → ℝ × ℝ
  δ_Q : ℕ → ℝ
  hQ_exact : isP = false → ∀ᶠ n in atTop,
    let r := m; let c := idx + 1; let k := ks (T.sub n); let x := T.x_off n ω; let D := T.D_band n ω
    let orb := T.mainOrb n r c ω; let orb0 := T.mainOrb n 0 c ω
    let tQ := T.dateQ n r c ω; let aQ := T.extQ_X n 0 c ω; let oQ := T.extQ_x n 0 c ω; let oQ' := T.extQ_x n r c ω
    let k_sh : ℤ := if anc.EA.S.inwardFwd then oQ' - oQ else oQ - oQ'
    let s_mv := T.s_move n r c ω
    let v_Q := centralVel (F.sec k).returnDeriv orb0 (fun t => T.mainH n 0 c ω t + x) tQ (T.axisQ n ω)
      (det2 (T.mainVec n 0 c ω tQ) (T.axisQ n ω)) tQ
    let I_Q : Finset ℤ := Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0)
    let rad_Q := Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)
    let U_Q : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_Q ^ 2 }
    tQ ∈ I_Q ∧ aQ ∈ I_Q ∧ oQ ∈ I_Q ∧ oQ' ∈ I_Q ∧ (0 : ℤ) ∈ I_Q ∧
    Real.exp (-9 * D) ≤ rad_Q ∧
    (∀ ζ ∈ U_Q, Φ_Q n tQ ζ = ζ) ∧
    (∀ i ∈ I_Q, Φ_Q n i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_Q n i) U_Q ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_Q → (Φ_Q n i (u, v)).1.im = 0 ∧ (Φ_Q n i (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U_Q, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_Q n i) ζ w =
        (DΦ_Q n i ζ 0 0 * w.1 + DΦ_Q n i ζ 0 1 * w.2, DΦ_Q n i ζ 1 0 * w.1 + DΦ_Q n i ζ 1 1 * w.2))) ∧
    (∀ i : ℤ, min (min oQ oQ') 0 ≤ i → i < max (max oQ oQ') 0 → ∀ ζ ∈ U_Q,
      ‖(Φ_Q n i ζ).1‖ ^ 2 + ‖(Φ_Q n i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
      Φ_Q n (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ_Q n i ζ)) ∧
    (∀ p : ℝ × ℝ, norm2 p ≤ C_Q * Real.exp (-196 * D) → ∀ i ∈ I_Q,
      norm2 ((Φ_Q n i (p.1, p.2)).1.re, (Φ_Q n i (p.1, p.2)).2.re) ≤ Real.exp (-187 * D) ∧
      eucOpNorm (Matrix.of (fun a b => (DΦ_Q n i (p.1, p.2) a b).re) -
        transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (-178 * D)) ∧
    (∀ p : ℝ × ℝ, norm2 p ≤ Real.exp (-24 * D) → ∀ i ∈ I_Q,
      norm2 ((Φ_Q n i (p.1, p.2)).1.re, (Φ_Q n i (p.1, p.2)).2.re) ≤ Real.exp (-15 * D) ∧
      eucOpNorm (Matrix.of (fun a b => (DΦ_Q n i (p.1, p.2) a b).re) -
        transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (-7 * D)) ∧
    norm2 (p₀_Q n) ≤ C_Q * Real.exp (-196 * D) ∧ 0 < δ_Q n ∧
    ∀ s ∈ Ioo (s_mv - δ_Q n) (s_mv + δ_Q n),
      let p_s := p₀_Q n + (s - s_mv) • v_Q
      let D_re (i : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b => (DΦ_Q n i (ofReal2 p_s) a b).re
      |s| < 4 ∧ norm2 p_s ≤ Real.exp (-24 * D) ∧ ofReal2 p_s ∈ U_Q ∧
      Φ_Q n oQ' (ofReal2 p_s) =
        extZ.u_ext_Z n k_sh (s : ℂ) - extZ.u_ext_Z n k_sh (s_mv : ℂ) + Φ_Q n oQ' (ofReal2 (p₀_Q n)) ∧
      ofReal2 (valleyCoord T ω n r c) + (Real.exp x : ℂ) • matAppComplex (valleyU T ω n)⁻¹ (Φ_Q n 0 (ofReal2 p_s)) =
        anc.Y_arc n (s : ℂ) ∧
      (∀ i ∈ I_Q, (D_re i).det = 1) ∧
      extZ.M_tr_Z n k_sh s = D_re oQ * (D_re oQ')⁻¹ ∧
      (∀ w : ℂ × ℂ, anc.L_ao n (s : ℂ) w = matAppComplex (D_re oQ * (D_re aQ)⁻¹) w) ∧
      (∀ w : ℂ × ℂ, anc.T_az n (s : ℂ) w = matAppComplex (D_re 0 * (D_re aQ)⁻¹) w)

/-- Witness bundle for the `Q`-side `col_shortOuter_and_peak_perturbation` disks at level `n`. -/
structure QDiskWitness {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k D C_Q : ℝ)
    (orb : ℤ → Torus) (tQ oQ oQ' : ℤ) where
  Φ_Q : ℤ → ℂ × ℂ → ℂ × ℂ
  DΦ_Q : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  hΦ_id : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)) ^ 2 → Φ_Q tQ ζ = ζ
  hΦ_reg : ∀ i ∈ Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0),
    let U_Q : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)) ^ 2 }
    Φ_Q i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_Q i) U_Q ∧
    (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_Q → (Φ_Q i (u, v)).1.im = 0 ∧ (Φ_Q i (u, v)).2.im = 0) ∧
    (∀ ζ ∈ U_Q, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_Q i) ζ w =
      (DΦ_Q i ζ 0 0 * w.1 + DΦ_Q i ζ 0 1 * w.2, DΦ_Q i ζ 1 0 * w.1 + DΦ_Q i ζ 1 1 * w.2))
  hΦ_step : ∀ i : ℤ, min (min oQ oQ') 0 ≤ i → i < max (max oQ oQ') 0 →
    ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)) ^ 2 →
    ‖(Φ_Q i ζ).1‖ ^ 2 + ‖(Φ_Q i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
    Φ_Q (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ_Q i ζ)
  hΦ_196 : ∀ p : ℝ × ℝ, norm2 p ≤ C_Q * Real.exp (-196 * D) →
    ∀ i ∈ Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0),
      norm2 ((Φ_Q i (p.1, p.2)).1.re, (Φ_Q i (p.1, p.2)).2.re) ≤ Real.exp (-187 * D) ∧
      eucOpNorm (Matrix.of (fun a b => (DΦ_Q i (p.1, p.2) a b).re) -
        transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (-178 * D)
  hΦ_24 : ∀ p : ℝ × ℝ, norm2 p ≤ Real.exp (-24 * D) →
    ∀ i ∈ Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0),
      norm2 ((Φ_Q i (p.1, p.2)).1.re, (Φ_Q i (p.1, p.2)).2.re) ≤ Real.exp (-15 * D) ∧
      eucOpNorm (Matrix.of (fun a b => (DΦ_Q i (p.1, p.2) a b).re) -
        transferMat (F.sec k).returnDeriv orb tQ i) ≤ Real.exp (-7 * D)

/-- Helper: `det = 1` for `D_re i` of a `Q`-side `Φ_Q` family starting at `Φ_Q tQ = id`. -/
lemma qDisk_D_re_det_one {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {p : ℝ × ℝ} (hp : ofReal2 p ∈ U)
    {t₁ t₂ tQ : ℤ} (htQ : t₁ ≤ tQ ∧ tQ ≤ t₂)
    (hΦ_id : ∀ ζ ∈ U, Φ tQ ζ = ζ)
    (hreg : ∀ i ∈ Finset.Icc t₁ t₂,
      DifferentiableOn ℂ (Φ i) U ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U → (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w =
        (DΦ i ζ 0 0 * w.1 + DΦ i ζ 0 1 * w.2, DΦ i ζ 1 0 * w.1 + DΦ i ζ 1 1 * w.2)))
    (hstep : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U,
      ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
      Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ))
    (hstep_germ : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 }
      DifferentiableOn ℂ (centeredSectionLiftStep F k (orb i)) U_r ∧
      (∀ ζ ∈ U_r, cJacDet (centeredSectionLiftStep F k (orb i)) ζ = 1) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (centeredSectionLiftStep F k (orb i) (u, v)).1.im = 0 ∧
        (centeredSectionLiftStep F k (orb i) (u, v)).2.im = 0)) :
    let D_re (i : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b => (DΦ i (ofReal2 p) a b).re
    (∀ i ∈ Finset.Icc t₁ t₂, (D_re i).det = 1) ∧
    (∀ i : ℤ, t₁ ≤ i → i < t₂ →
      D_re (i + 1) = germRealMat (centeredSectionLiftStep F k (orb i)) ((Φ i (ofReal2 p)).1.re, (Φ i (ofReal2 p)).2.re) * D_re i) := by
  intro D_re
  have hfd_re : ∀ i ∈ Finset.Icc t₁ t₂, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) (ofReal2 p) w = matAppComplex (D_re i) w :=
    fun i hi =>
      (fderiv_real_im_zero_of_real_preserving hU hp (hreg i hi).1 (fun q hq => (hreg i hi).2.1 q.1 q.2 hq)
        ((hreg i hi).2.2 _ hp)).2
  have hD_tQ : D_re tQ = 1 := by
    have hev : Φ tQ =ᶠ[𝓝 (ofReal2 p)] id := Filter.eventually_of_mem (hU.mem_nhds hp) hΦ_id
    have hfd_id : fderiv ℂ (Φ tQ) (ofReal2 p) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      rw [hev.fderiv_eq, fderiv_id]
    ext a b
    have h1 := hfd_re tQ (Finset.mem_Icc.mpr htQ) (if b = 0 then (1, 0) else (0, 1))
    rw [hfd_id, ContinuousLinearMap.id_apply] at h1
    fin_cases a <;> fin_cases b <;>
      first
      | simpa [matAppComplex] using (congrArg (fun z : ℂ × ℂ => z.1.re) h1).symm
      | simpa [matAppComplex] using (congrArg (fun z : ℂ × ℂ => z.2.re) h1).symm
  have hstep_eq : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      D_re (i + 1) = germRealMat (centeredSectionLiftStep F k (orb i)) ((Φ i (ofReal2 p)).1.re, (Φ i (ofReal2 p)).2.re) * D_re i ∧
      (germRealMat (centeredSectionLiftStep F k (orb i)) ((Φ i (ofReal2 p)).1.re, (Φ i (ofReal2 p)).2.re)).det = 1 := fun i hi1 hi2 => by
    have hi_m : i ∈ Finset.Icc t₁ t₂ := Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩
    have hi1_m : i + 1 ∈ Finset.Icc t₁ t₂ := Finset.mem_Icc.mpr ⟨by omega, hi2⟩
    have hst := hstep i hi1 hi2 (ofReal2 p) hp
    have hgi := hstep_germ i hi1 hi2
    have hUi_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } :=
      isOpen_eucBallC _
    have hΦ_im := (hreg i hi_m).2.1 p.1 p.2 hp
    let q_i : ℝ × ℝ := ((Φ i (ofReal2 p)).1.re, (Φ i (ofReal2 p)).2.re)
    have hq_eq : ofReal2 q_i = Φ i (ofReal2 p) :=
      Prod.ext (Complex.ext rfl hΦ_im.1.symm) (Complex.ext rfl hΦ_im.2.symm)
    have hda_g : HasFDerivAt (centeredSectionLiftStep F k (orb i))
        (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (Φ i (ofReal2 p))) (Φ i (ofReal2 p)) :=
      (hgi.1.differentiableAt (hUi_open.mem_nhds hst.1)).hasFDerivAt
    have hda_Φ : HasFDerivAt (Φ i) (fderiv ℂ (Φ i) (ofReal2 p)) (ofReal2 p) :=
      ((hreg i hi_m).1.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    have hev : (fun ζ => centeredSectionLiftStep F k (orb i) (Φ i ζ)) =ᶠ[𝓝 (ofReal2 p)] Φ (i + 1) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun ζ hζ => (hstep i hi1 hi2 ζ hζ).2.symm
    have hfd_comp : fderiv ℂ (Φ (i + 1)) (ofReal2 p) =
        (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (Φ i (ofReal2 p))).comp (fderiv ℂ (Φ i) (ofReal2 p)) :=
      ((hda_g.comp (ofReal2 p) hda_Φ).congr_of_eventuallyEq hev.symm).fderiv
    have hq_in : ofReal2 q_i ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } := by
      rw [hq_eq]; exact hst.1
    obtain ⟨hgi_im, hgi_fd⟩ := fderiv_real_im_zero_of_real_preserving hUi_open hq_in hgi.1
      (fun q hq => hgi.2.2 q.1 q.2 hq) (M := germMatC (centeredSectionLiftStep F k (orb i)) (ofReal2 q_i))
      (fun w => by
        have hw : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
        conv_lhs => rw [hw, map_add, map_smul, map_smul]
        apply Prod.ext <;> simp [germMatC, mul_comm])
    have hfd_g : ∀ w : ℂ × ℂ, fderiv ℂ (centeredSectionLiftStep F k (orb i)) (Φ i (ofReal2 p)) w =
        matAppComplex (germRealMat (centeredSectionLiftStep F k (orb i)) q_i) w := fun w => by
      rw [← hq_eq]
      exact hgi_fd w
    have hdet_g : (germRealMat (centeredSectionLiftStep F k (orb i)) q_i).det = 1 := by
      have hc := hgi.2.1 (Φ i (ofReal2 p)) hst.1
      rw [← hq_eq] at hc
      have hmc : ∀ a b : Fin 2, germMatC (centeredSectionLiftStep F k (orb i)) (ofReal2 q_i) a b =
          ((germRealMat (centeredSectionLiftStep F k (orb i)) q_i a b : ℝ) : ℂ) := fun a b =>
        Complex.ext rfl (hgi_im a b)
      have hre := congrArg Complex.re hc
      dsimp only [cJacDet] at hre
      have h00 := hmc 0 0; have h01 := hmc 0 1; have h10 := hmc 1 0; have h11 := hmc 1 1
      dsimp only [germMatC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10 h11
      rw [h00, h01, h10, h11] at hre
      simpa [Matrix.det_fin_two] using hre
    refine ⟨?_, hdet_g⟩
    ext a b
    have hev1 := hfd_re (i + 1) hi1_m (if b = 0 then (1, 0) else (0, 1))
    rw [hfd_comp, ContinuousLinearMap.comp_apply, hfd_re i hi_m, hfd_g, ← matAppComplex_mul] at hev1
    fin_cases a <;> fin_cases b <;>
      first
      | simpa [matAppComplex] using congrArg (fun z : ℂ × ℂ => z.1.re) hev1.symm
      | simpa [matAppComplex] using congrArg (fun z : ℂ × ℂ => z.2.re) hev1.symm
  refine ⟨fun i hi => ?_, fun i hi1 hi2 => (hstep_eq i hi1 hi2).1⟩
  have hi' := Finset.mem_Icc.mp hi
  rcases le_total tQ i with hge | hle
  · induction d : (i - tQ).toNat generalizing i with
    | zero => have : i = tQ := by omega
              rw [this, hD_tQ, Matrix.det_one]
    | succ r ih =>
      have hst := hstep_eq (i - 1) (by omega) (by omega)
      rw [sub_add_cancel] at hst
      rw [hst.1, Matrix.det_mul, hst.2, one_mul]
      exact ih (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ⟨by omega, by omega⟩ (by omega) (by omega)
  · induction d : (tQ - i).toNat generalizing i with
    | zero => have : i = tQ := by omega
              rw [this, hD_tQ, Matrix.det_one]
    | succ r ih =>
      have hst := hstep_eq i (by omega) (by omega)
      have hnext := ih (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ⟨by omega, by omega⟩ (by omega) (by omega)
      rw [hst.1, Matrix.det_mul, hst.2, one_mul] at hnext; exact hnext

end

end SmallParameterStandardMap.R22.Step6
