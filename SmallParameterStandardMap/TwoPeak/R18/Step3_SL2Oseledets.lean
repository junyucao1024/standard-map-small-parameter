module

public import SmallParameterStandardMap.TwoPeak.R18.Step3_CocycleRates

@[expose] public section

/-! # `R18` Step 3b: Two-Sided `SL(2, ℝ)` Oseledets Splitting & Angle Decay (`R18` L76–83) -/

namespace SmallParameterStandardMap.TwoPeak.R18
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators Matrix

/-- Measurable unitization fallback ensuring `sl2NormSq2 (unitizeFallback v) = 1` everywhere. -/
noncomputable def unitizeFallback (v : ℝ × ℝ) : ℝ × ℝ := if sl2NormSq2 v = 1 then v else (1, 0)

lemma measurable_unitizeFallback : Measurable unitizeFallback := by
  have hnorm : Measurable sl2NormSq2 :=
    (by unfold sl2NormSq2; fun_prop : Continuous sl2NormSq2).measurable
  exact Measurable.ite (measurableSet_eq_fun hnorm measurable_const) measurable_id measurable_const

lemma sl2NormSq2_unitizeFallback (v : ℝ × ℝ) : sl2NormSq2 (unitizeFallback v) = 1 := by
  dsimp only [unitizeFallback]; split_ifs with h
  · exact h
  · simp [sl2NormSq2]

lemma unitizeFallback_of_unit {v : ℝ × ℝ} (hv : sl2NormSq2 v = 1) : unitizeFallback v = v := by
  dsimp only [unitizeFallback]; split_ifs; rfl

lemma sl2MatApp_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ) :
    sl2MatApp M (c • v) = c • sl2MatApp M v := by
  ext <;> dsimp only [sl2MatApp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma sl2Norm2_smul (c : ℝ) (v : ℝ × ℝ) : sl2Norm2 (c • v) = |c| * sl2Norm2 v := by
  have hsq : sl2NormSq2 (c • v) = c ^ 2 * sl2NormSq2 v := by
    dsimp only [sl2NormSq2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [sl2Norm2, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← sl2Norm2]

lemma sl2Det2_smul (a b : ℝ) (u v : ℝ × ℝ) :
    sl2Det2 (a • u) (b • v) = (a * b) * sl2Det2 u v := by
  dsimp only [sl2Det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma iter_succ_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]

lemma cocycleFwd_eq_seq {X : Type*} (f : X → X) (A : X → Matrix (Fin 2) (Fin 2) ℝ)
    (x : X) (n : ℕ) :
    cocycleFwd f A x n = cocycleFwd Nat.succ (fun k => A (f^[k] x)) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [cocycleFwd]; rw [iter_succ_zero n, ih]

private lemma tendsto_div_of_succ_div {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => a (n + 1) / (n : ℝ)) atTop (𝓝 L) := by
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0; refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hne : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have hmul := h1.mul hratio; rw [mul_one] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               positivity
  simp only [Function.comp_apply]; field_simp

private lemma cocycle_oseledets_at {X : Type*} {f : X → X} {A : X → Matrix (Fin 2) (Fin 2) ℝ}
    (hd : ∀ y, (A y).det ^ 2 = 1) (x : X) {χ : ℝ} (hχ : 0 < χ)
    (hlim_T : Tendsto (fun n : ℕ => Real.log (sl2OpNorm (cocycleFwd f A x n)) / (n : ℝ)) atTop (𝓝 χ))
    (hlim_A : Tendsto (fun n : ℕ => Real.log (sl2OpNorm (A (f^[n] x))) / (n : ℝ)) atTop (𝓝 0)) :
    let v_x := unitizeFallback (oseledetsLimitDir (fun n => cocycleFwd f A x n))
    Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A x n) v_x)) / (n : ℝ))
      atTop (𝓝 (-χ)) ∧
    ∀ u : ℝ × ℝ, sl2NormSq2 u = 1 → sl2Det2 v_x u ≠ 0 →
      Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A x n) u)) / (n : ℝ))
        atTop (𝓝 χ) := by
  let A_seq (k : ℕ) := A (f^[k] x)
  have hlim_T' : Tendsto (fun n : ℕ =>
      Real.log (sl2OpNorm (cocycleFwd Nat.succ A_seq 0 n)) / (n : ℝ)) atTop (𝓝 χ) :=
    hlim_T.congr fun n => by dsimp only [A_seq]; rw [← cocycleFwd_eq_seq]
  obtain ⟨hunit, hcontr, hexp⟩ := deterministic_sl2_oseledets (fun k => hd _) hχ hlim_T' hlim_A
  have hv_eq : unitizeFallback (oseledetsLimitDir (fun n => cocycleFwd f A x n)) =
      oseledetsLimitDir (fun n => cocycleFwd Nat.succ A_seq 0 n) := by
    have hseq : (fun n => cocycleFwd f A x n) = (fun n => cocycleFwd Nat.succ A_seq 0 n) :=
      funext (cocycleFwd_eq_seq f A x)
    rw [hseq, unitizeFallback_of_unit hunit]
  dsimp only; rw [hv_eq]
  exact ⟨hcontr.congr fun n => by rw [cocycleFwd_eq_seq f A x n],
    fun u hu hne => (hexp u hu hne).congr fun n => by rw [cocycleFwd_eq_seq f A x n]⟩

private lemma cocycle_equivariant_at {X : Type*} {f : X → X} {A : X → Matrix (Fin 2) (Fin 2) ℝ}
    (hd : ∀ y, (A y).det ^ 2 = 1) (x : X) {χ : ℝ} (hχ : 0 < χ) {v₀ v₁ : ℝ × ℝ}
    (hv₀ : sl2NormSq2 v₀ = 1)
    (hcontr₀ : Tendsto
      (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A x n) v₀)) / (n : ℝ))
      atTop (𝓝 (-χ)))
    (hexp₁ : ∀ u : ℝ × ℝ, sl2NormSq2 u = 1 → sl2Det2 v₁ u ≠ 0 →
      Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A (f x) n) u)) / (n : ℝ))
        atTop (𝓝 χ)) :
    sl2Det2 v₁ (sl2MatApp (A x) v₀) = 0 := by
  set w_raw := sl2MatApp (A x) v₀
  set r := sl2Norm2 w_raw
  have hr_pos : 0 < r := lt_of_lt_of_le
    (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hd x))))
    (sl2Norm2_matApp_ge_inv_of_unit (hd x) hv₀)
  set w := r⁻¹ • w_raw
  have hw_unit : sl2NormSq2 w = 1 := by
    have hn : sl2Norm2 w = 1 := by
      rw [sl2Norm2_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    rw [← sl2Norm2_sq, hn, one_pow]
  by_contra hne
  have hne_w : sl2Det2 v₁ w ≠ 0 := fun h0 => hne (by
    have : w_raw = r • w := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    rw [this, show v₁ = (1 : ℝ) • v₁ by simp, sl2Det2_smul, h0, mul_zero])
  have hexp := hexp₁ w hw_unit hne_w
  have hcontr_w : Tendsto (fun n : ℕ =>
      Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A (f x) n) w)) / (n : ℝ)) atTop (𝓝 (-χ)) := by
    have hshift : Tendsto (fun n : ℕ => -(Real.log r / (n : ℝ)) +
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A x (n + 1)) v₀)) / (n : ℝ))
        atTop (𝓝 (-χ)) := by
      simpa only [neg_zero, zero_add] using
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).neg).add
          (tendsto_div_of_succ_div hcontr₀)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hcoc : cocycleFwd f A x (n + 1) = cocycleFwd f A (f x) n * A x := by
      simpa only [Nat.add_comm 1 n, Function.iterate_one, cocycleFwd, Function.iterate_zero, id_eq,
        Matrix.mul_one] using cocycleFwd_add f A x 1 n
    have hnorm_eq : sl2Norm2 (sl2MatApp (cocycleFwd f A (f x) n) w) =
        r⁻¹ * sl2Norm2 (sl2MatApp (cocycleFwd f A x (n + 1)) v₀) := by
      dsimp only [w, w_raw]
      rw [sl2MatApp_smul, sl2Norm2_smul, abs_of_pos (inv_pos.mpr hr_pos), ← sl2MatApp_mul, ← hcoc]
    have hpos1 : 0 < sl2Norm2 (sl2MatApp (cocycleFwd f A x (n + 1)) v₀) :=
      lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
        (sl2OpNorm_ge_one_of_det_sq_one (det_sq_cocycleFwd f hd x (n + 1)))))
        (sl2Norm2_matApp_ge_inv_of_unit (det_sq_cocycleFwd f hd x (n + 1)) hv₀)
    rw [hnorm_eq, Real.log_mul (inv_pos.mpr hr_pos).ne' hpos1.ne', Real.log_inv, add_div, neg_div]
  linarith [tendsto_nhds_unique hexp hcontr_w]

private lemma cocycle_zero_rate_unit {X : Type*} {f : X → X} {A : X → Matrix (Fin 2) (Fin 2) ℝ}
    (hd : ∀ y, (A y).det ^ 2 = 1) (x : X)
    (hlim : Tendsto (fun n : ℕ => Real.log (sl2OpNorm (cocycleFwd f A x n)) / (n : ℝ)) atTop (𝓝 0))
    {u : ℝ × ℝ} (hu : sl2NormSq2 u = 1) :
    Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A x n) u)) / (n : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hdn := det_sq_cocycleFwd f hd x n
    have hp := lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hdn)
    have hl := Real.log_le_log (inv_pos.mpr hp) (sl2Norm2_matApp_ge_inv_of_unit hdn hu)
    rw [Real.log_inv] at hl; rw [← neg_div]; exact div_le_div_of_nonneg_right hl (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hdn := det_sq_cocycleFwd f hd x n
    have hp := lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hdn)
    have hub : sl2Norm2 (sl2MatApp (cocycleFwd f A x n) u) ≤ sl2OpNorm (cocycleFwd f A x n) := by
      simpa [sl2Norm2, hu] using sl2Norm2_matApp_le _ u
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le (inv_pos.mpr hp)
        (sl2Norm2_matApp_ge_inv_of_unit hdn hu)) hub) (by positivity)

private noncomputable def squashReal (z : ℝ) : ℝ := z / (1 + |z|)
private lemma continuous_squashReal : Continuous squashReal :=
  continuous_id.div (continuous_const.add continuous_abs) fun _ => by positivity
private lemma abs_squashReal_le_one (z : ℝ) : |squashReal z| ≤ 1 := by
  dsimp only [squashReal]
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |z|), div_le_one (by positivity)]; linarith
private lemma squashReal_neg (z : ℝ) : squashReal (-z) = -squashReal z := by
  dsimp only [squashReal]; rw [abs_neg, neg_div]
private lemma squashReal_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < squashReal z :=
  div_pos hz (by positivity)

namespace InvertibleSL2System
variable {X : Type*} [MeasurableSpace X] (S : InvertibleSL2System X)

/-- Measurable unit forward-contracting Oseledets vector `Y_dir(x)`. -/
noncomputable def Y_dir (x : X) : ℝ × ℝ :=
  unitizeFallback (oseledetsLimitDir (fun n => cocycleFwd S.T S.M_clean x n))
/-- Measurable unit forward-expanding / backward-contracting Oseledets vector `E_dir(x)`. -/
noncomputable def E_dir (x : X) : ℝ × ℝ :=
  unitizeFallback (oseledetsLimitDir (fun n => cocycleFwd S.T_inv S.M_bwd x n))
lemma measurable_Y_dir : Measurable S.Y_dir :=
  measurable_unitizeFallback.comp
    (measurable_oseledetsLimitDir (measurable_cocycleFwd S.measurable_T S.measurable_M_clean))
lemma measurable_E_dir : Measurable S.E_dir :=
  measurable_unitizeFallback.comp
    (measurable_oseledetsLimitDir (measurable_cocycleFwd S.measurable_T_inv S.measurable_M_bwd))
lemma normSq2_Y_dir (x : X) : sl2NormSq2 (S.Y_dir x) = 1 := sl2NormSq2_unitizeFallback _
lemma normSq2_E_dir (x : X) : sl2NormSq2 (S.E_dir x) = 1 := sl2NormSq2_unitizeFallback _

/-- Single-point regularity predicate prior to orbit intersection and tangency removal. -/
def preGood : Set X :=
  {x | x ∈ S.G₀ ∧ S.bwdCocycle.rate x = S.chi x ∧ S.chi (S.T x) = S.chi x ∧
    S.chi (S.T_inv x) = S.chi x ∧
    Tendsto (fun n : ℕ => S.fwdCocycle.val n x / (n : ℝ)) atTop (𝓝 (S.chi x)) ∧
    Tendsto (fun n : ℕ => S.bwdCocycle.val n x / (n : ℝ)) atTop (𝓝 (S.chi x)) ∧
    Tendsto (fun n : ℕ => S.fwdCocycle.val 1 (S.T^[n] x) / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => S.bwdCocycle.val 1 (S.T_inv^[n] x) / (n : ℝ)) atTop (𝓝 0)}

lemma measurableSet_preGood : MeasurableSet S.preGood := by
  have h1 := S.measurableSet_G₀
  have h2 := measurableSet_eq_fun S.bwdCocycle.measurable_rate S.measurable_chi
  have h3 := measurableSet_eq_fun (S.measurable_chi.comp S.measurable_T) S.measurable_chi
  have h4 := measurableSet_eq_fun (S.measurable_chi.comp S.measurable_T_inv) S.measurable_chi
  have h5 := measurableSet_tendsto_real
    (fun n => (S.fwdCocycle.measurable n).div_const (n : ℝ)) S.measurable_chi
  have h6 := measurableSet_tendsto_real
    (fun n => (S.bwdCocycle.measurable n).div_const (n : ℝ)) S.measurable_chi
  have h7 := measurableSet_tendsto_real (g := fun _ => (0 : ℝ))
    (fun n => ((S.fwdCocycle.measurable 1).comp (S.measurable_T.iterate n)).div_const (n : ℝ))
    measurable_const
  have h8 := measurableSet_tendsto_real (g := fun _ => (0 : ℝ))
    (fun n => ((S.bwdCocycle.measurable 1).comp (S.measurable_T_inv.iterate n)).div_const (n : ℝ))
    measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

lemma ae_preGood : ∀ᵐ x ∂S.μ, x ∈ S.preGood := by
  have hchi_T := S.fwdCocycle.ae_rate_shift S.hT S.integrable_fwd1
  have hchi_Tinv : ∀ᵐ x ∂S.μ, S.chi (S.T_inv x) = S.chi x := by
    filter_upwards [S.ae_G₀, S.hT_inv.quasiMeasurePreserving.ae hchi_T] with x hx hsh
    dsimp only [chi] at hsh ⊢; rwa [S.right_inv x hx, eq_comm] at hsh
  filter_upwards [S.ae_G₀, S.ae_bwd_rate_eq_chi, hchi_T, hchi_Tinv,
    S.fwdCocycle.ae_tendsto_average S.hT S.integrable_fwd1,
    S.bwdCocycle.ae_tendsto_average S.hT_inv S.integrable_bwd1,
    ae_tendsto_div_atTop_zero_of_integrable S.hT
      (S.fwdCocycle.measurable 1) (S.fwdCocycle.nonneg 1) S.integrable_fwd1,
    ae_tendsto_div_atTop_zero_of_integrable S.hT_inv
      (S.bwdCocycle.measurable 1) (S.bwdCocycle.nonneg 1) S.integrable_bwd1]
    with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h2] at h6; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Forward/backward-invariant intersection of `preGood` along two-sided orbits. -/
def preInvSet : Set X :=
  {x | ∀ k : ℕ, S.T^[k] x ∈ S.preGood ∧ S.T_inv^[k] x ∈ S.preGood}

lemma measurableSet_preInvSet : MeasurableSet S.preInvSet := by
  have heq : S.preInvSet = ⋂ k : ℕ, (S.T^[k] ⁻¹' S.preGood) ∩ (S.T_inv^[k] ⁻¹' S.preGood) := by
    ext x; simp [preInvSet]
  rw [heq]
  exact MeasurableSet.iInter fun k =>
    (S.measurableSet_preGood.preimage (S.measurable_T.iterate k)).inter
      (S.measurableSet_preGood.preimage (S.measurable_T_inv.iterate k))

lemma ae_preInvSet : ∀ᵐ x ∂S.μ, x ∈ S.preInvSet :=
  ae_all_iff.mpr fun k =>
    ((S.hT.iterate k).quasiMeasurePreserving.ae S.ae_preGood).and
      ((S.hT_inv.iterate k).quasiMeasurePreserving.ae S.ae_preGood)

lemma preInvSet_subset_preGood : S.preInvSet ⊆ S.preGood := fun _ hx => (hx 0).1
lemma preInvSet_subset_G₀ : S.preInvSet ⊆ S.G₀ := fun _ hx => (hx 0).1.1

lemma mapsTo_T_preInvSet {x : X} (hx : x ∈ S.preInvSet) : S.T x ∈ S.preInvSet := by
  intro k
  refine ⟨by simpa only [Function.iterate_succ_apply] using (hx (k + 1)).1, ?_⟩
  cases k with
  | zero => simpa only [Function.iterate_zero, id_eq, Function.iterate_one] using (hx 1).1
  | succ m => rw [Function.iterate_succ_apply, S.left_inv x (hx 0).1.1]; exact (hx m).2

lemma mapsTo_T_inv_preInvSet {x : X} (hx : x ∈ S.preInvSet) : S.T_inv x ∈ S.preInvSet := by
  intro k
  refine ⟨?_, by simpa only [Function.iterate_succ_apply] using (hx (k + 1)).2⟩
  cases k with
  | zero => simpa only [Function.iterate_zero, id_eq, Function.iterate_one] using (hx 1).2
  | succ m => rw [Function.iterate_succ_apply, S.right_inv x (hx 0).1.1]; exact (hx m).1

private lemma fwd_oseledets_on_preInvSet {x : X} (hx : x ∈ S.preInvSet) (hχ : 0 < S.chi x) :
    Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M_clean x n) (S.Y_dir x))) / (n : ℝ))
      atTop (𝓝 (-S.chi x)) ∧
    ∀ u : ℝ × ℝ, sl2NormSq2 u = 1 → sl2Det2 (S.Y_dir x) u ≠ 0 →
      Tendsto (fun n : ℕ =>
          Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M_clean x n) u)) / (n : ℝ))
        atTop (𝓝 (S.chi x)) := by
  have hpg := S.preInvSet_subset_preGood hx
  refine cocycle_oseledets_at S.det_sq_M_clean x hχ hpg.2.2.2.2.1
    (hpg.2.2.2.2.2.2.1.congr fun n => ?_)
  dsimp only [fwdCocycle, logNormCocycle, cocycleFwd]
  rw [Function.iterate_zero, id_eq, Matrix.mul_one]

private lemma bwd_oseledets_on_preInvSet {x : X} (hx : x ∈ S.preInvSet) (hχ : 0 < S.chi x) :
    Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x n) (S.E_dir x))) / (n : ℝ))
      atTop (𝓝 (-S.chi x)) ∧
    ∀ u : ℝ × ℝ, sl2NormSq2 u = 1 → sl2Det2 (S.E_dir x) u ≠ 0 →
      Tendsto (fun n : ℕ =>
          Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x n) u)) / (n : ℝ))
        atTop (𝓝 (S.chi x)) := by
  have hpg := S.preInvSet_subset_preGood hx
  refine cocycle_oseledets_at S.det_sq_M_bwd x hχ hpg.2.2.2.2.2.1
    (hpg.2.2.2.2.2.2.2.congr fun n => ?_)
  dsimp only [bwdCocycle, logNormCocycle, cocycleFwd]
  rw [Function.iterate_zero, id_eq, Matrix.mul_one]

private lemma equivariant_Y_on_preInvSet {x : X} (hx : x ∈ S.preInvSet) (hχ : 0 < S.chi x) :
    sl2Det2 (S.Y_dir (S.T x)) (sl2MatApp (S.M_clean x) (S.Y_dir x)) = 0 := by
  have hTx := S.mapsTo_T_preInvSet hx
  have hχTx : 0 < S.chi (S.T x) := by rw [(S.preInvSet_subset_preGood hx).2.2.1]; exact hχ
  have hexp := (S.fwd_oseledets_on_preInvSet hTx hχTx).2
  rw [(S.preInvSet_subset_preGood hx).2.2.1] at hexp
  exact cocycle_equivariant_at S.det_sq_M_clean x hχ (S.normSq2_Y_dir x)
    (S.fwd_oseledets_on_preInvSet hx hχ).1 hexp

private lemma equivariant_E_bwd_on_preInvSet {x : X} (hx : x ∈ S.preInvSet) (hχ : 0 < S.chi x) :
    sl2Det2 (S.E_dir (S.T_inv x)) (sl2MatApp (S.M_bwd x) (S.E_dir x)) = 0 := by
  have hTx := S.mapsTo_T_inv_preInvSet hx
  have hχTx : 0 < S.chi (S.T_inv x) := by rw [(S.preInvSet_subset_preGood hx).2.2.2.1]; exact hχ
  have hexp := (S.bwd_oseledets_on_preInvSet hTx hχTx).2
  rw [(S.preInvSet_subset_preGood hx).2.2.2.1] at hexp
  exact cocycle_equivariant_at S.det_sq_M_bwd x hχ (S.normSq2_E_dir x)
    (S.bwd_oseledets_on_preInvSet hx hχ).1 hexp

private lemma equivariant_E_fwd_on_preInvSet {x : X} (hx : x ∈ S.preInvSet) (hχ : 0 < S.chi x) :
    sl2Det2 (S.E_dir (S.T x)) (sl2MatApp (S.M_clean x) (S.E_dir x)) = 0 := by
  have hTx := S.mapsTo_T_preInvSet hx
  have hχTx : 0 < S.chi (S.T x) := by rw [(S.preInvSet_subset_preGood hx).2.2.1]; exact hχ
  have hb := S.equivariant_E_bwd_on_preInvSet hTx hχTx
  have hxG : x ∈ S.G₀ := S.preInvSet_subset_G₀ hx
  rw [S.left_inv x hxG] at hb
  have hMb : S.M_bwd (S.T x) = (S.M_clean x)⁻¹ := by
    dsimp only [M_bwd]; rw [S.left_inv x hxG, sl2DetInv_eq_inv (S.det_sq_M_clean x)]
  rw [hMb] at hb
  have hne : (S.M_clean x).det ≠ 0 := fun h0 => by
    have := S.det_sq_M_clean x; rw [h0] at this; norm_num at this
  have hmul := sl2Det2_matApp (S.M_clean x) (S.E_dir x)
    (sl2MatApp (S.M_clean x)⁻¹ (S.E_dir (S.T x)))
  rw [← sl2MatApp_mul, (sl2Mat_mul_inv hne).1, sl2MatApp_one, hb, mul_zero] at hmul
  rw [show sl2Det2 (S.E_dir (S.T x)) (sl2MatApp (S.M_clean x) (S.E_dir x)) =
    -sl2Det2 (sl2MatApp (S.M_clean x) (S.E_dir x)) (S.E_dir (S.T x)) by
    dsimp only [sl2Det2]; ring, hmul, neg_zero]

private lemma iter_preInvSet_T {x : X} (hx : x ∈ S.preInvSet) (n : ℕ) :
    S.T^[n] x ∈ S.preInvSet ∧ S.chi (S.T^[n] x) = S.chi x := by
  induction n with
  | zero => exact ⟨hx, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨S.mapsTo_T_preInvSet ih.1, (S.preInvSet_subset_preGood ih.1).2.2.1.trans ih.2⟩

private lemma iter_equivariant_Y {x : X} (hx : x ∈ S.preInvSet) (hχ : 0 < S.chi x) (n : ℕ) :
    sl2Det2 (S.Y_dir (S.T^[n] x)) (sl2MatApp (cocycleFwd S.T S.M_clean x n) (S.Y_dir x)) = 0 := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, cocycleFwd, sl2MatApp_one, sl2Det2]; ring
  | succ n ih =>
    obtain ⟨hxn, hχn⟩ := S.iter_preInvSet_T hx n
    obtain ⟨hw_eq, _⟩ := collinear_unit_eq (S.normSq2_Y_dir (S.T^[n] x)) ih
    rw [Function.iterate_succ_apply', cocycleFwd, sl2MatApp_mul, hw_eq, sl2MatApp_smul,
      show S.Y_dir (S.T (S.T^[n] x)) = (1 : ℝ) • S.Y_dir (S.T (S.T^[n] x)) by simp,
      sl2Det2_smul, S.equivariant_Y_on_preInvSet hxn (hχn.symm ▸ hχ), mul_zero]

private lemma iter_equivariant_E {x : X} (hx : x ∈ S.preInvSet) (hχ : 0 < S.chi x) (n : ℕ) :
    sl2Det2 (S.E_dir (S.T^[n] x)) (sl2MatApp (cocycleFwd S.T S.M_clean x n) (S.E_dir x)) = 0 := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, cocycleFwd, sl2MatApp_one, sl2Det2]; ring
  | succ n ih =>
    obtain ⟨hxn, hχn⟩ := S.iter_preInvSet_T hx n
    obtain ⟨hw_eq, _⟩ := collinear_unit_eq (S.normSq2_E_dir (S.T^[n] x)) ih
    rw [Function.iterate_succ_apply', cocycleFwd, sl2MatApp_mul, hw_eq, sl2MatApp_smul,
      show S.E_dir (S.T (S.T^[n] x)) = (1 : ℝ) • S.E_dir (S.T (S.T^[n] x)) by simp,
      sl2Det2_smul, S.equivariant_E_fwd_on_preInvSet hxn (hχn.symm ▸ hχ), mul_zero]

/-- Exact `n`-step determinant conservation law between `E_dir` and `Y_dir`. -/
private lemma abs_det2_E_Y_step_eq {x : X} (hx : x ∈ S.preInvSet) (hχ : 0 < S.chi x) (n : ℕ) :
    |sl2Det2 (S.E_dir x) (S.Y_dir x)| =
      sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M_clean x n) (S.E_dir x)) *
      sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M_clean x n) (S.Y_dir x)) *
      |sl2Det2 (S.E_dir (S.T^[n] x)) (S.Y_dir (S.T^[n] x))| := by
  set M_n := cocycleFwd S.T S.M_clean x n
  have hd1 : |M_n.det| = 1 := sq_eq_one_iff.mp (by
    rw [sq_abs]; exact det_sq_cocycleFwd S.T S.det_sq_M_clean x n) |>.elim
    (fun h => h) (fun h => by exfalso; linarith [abs_nonneg M_n.det])
  obtain ⟨hE_eq, hE_abs⟩ := collinear_unit_eq (S.normSq2_E_dir (S.T^[n] x))
    (S.iter_equivariant_E hx hχ n)
  obtain ⟨hY_eq, hY_abs⟩ := collinear_unit_eq (S.normSq2_Y_dir (S.T^[n] x))
    (S.iter_equivariant_Y hx hχ n)
  have hdet := congr_arg abs (sl2Det2_matApp M_n (S.E_dir x) (S.Y_dir x))
  rw [abs_mul, hd1, one_mul, hE_eq, hY_eq, sl2Det2_smul, abs_mul, abs_mul, hE_abs, hY_abs] at hdet
  exact hdet.symm

/-- Null tangency locus `{x ∈ preInvSet | χ(x) > 0 ∧ [E_dir(x), Y_dir(x)] = 0}`. -/
def tangencySet : Set X := {x ∈ S.preInvSet | 0 < S.chi x ∧ sl2Det2 (S.E_dir x) (S.Y_dir x) = 0}

lemma measurableSet_tangencySet : MeasurableSet S.tangencySet := by
  have hdet : Measurable fun x => sl2Det2 (S.E_dir x) (S.Y_dir x) :=
    (S.measurable_E_dir.fst.mul S.measurable_Y_dir.snd).sub
      (S.measurable_E_dir.snd.mul S.measurable_Y_dir.fst)
  exact S.measurableSet_preInvSet.inter
    ((measurableSet_lt measurable_const S.measurable_chi).inter
      (measurableSet_eq_fun hdet measurable_const))

private lemma mapsTo_T_tangencySet {x : X} (hx : x ∈ S.tangencySet) : S.T x ∈ S.tangencySet := by
  obtain ⟨hinv, hχ, h0⟩ := hx
  have hχ1 : 0 < S.chi (S.T x) := by rw [(S.preInvSet_subset_preGood hinv).2.2.1]; exact hχ
  have heq := S.abs_det2_E_Y_step_eq hinv hχ 1
  rw [Function.iterate_one, h0, abs_zero] at heq
  have hd := det_sq_cocycleFwd S.T S.det_sq_M_clean x 1
  have hp := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hd))
  have hposEY := mul_pos (lt_of_lt_of_le hp (sl2Norm2_matApp_ge_inv_of_unit hd (S.normSq2_E_dir x)))
    (lt_of_lt_of_le hp (sl2Norm2_matApp_ge_inv_of_unit hd (S.normSq2_Y_dir x)))
  exact ⟨S.mapsTo_T_preInvSet hinv, hχ1,
    abs_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left hposEY.ne')⟩

private lemma mapsTo_T_inv_tangencySet {x : X} (hx : x ∈ S.tangencySet) :
    S.T_inv x ∈ S.tangencySet := by
  obtain ⟨hinv, hχ, h0⟩ := hx
  have hinv' := S.mapsTo_T_inv_preInvSet hinv
  have hχ' : 0 < S.chi (S.T_inv x) := by rw [(S.preInvSet_subset_preGood hinv).2.2.2.1]; exact hχ
  have heq := S.abs_det2_E_Y_step_eq hinv' hχ' 1
  rw [Function.iterate_one, S.right_inv x (S.preInvSet_subset_G₀ hinv), h0, abs_zero,
    mul_zero] at heq
  exact ⟨hinv', hχ', abs_eq_zero.mp heq⟩

private lemma iter_tangencySet_iff_of_G₀ {x : X} (hxG : x ∈ S.G₀) (n : ℕ) :
    S.T^[n] x ∈ S.tangencySet ↔ x ∈ S.tangencySet := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨fun h1 => ih.mp ?_, fun h0 => S.mapsTo_T_tangencySet (ih.mpr h0)⟩
    have hinv_back := S.mapsTo_T_inv_tangencySet h1
    rwa [S.left_inv _ (S.iter_T_mem_G₀ hxG n)] at hinv_back

private lemma measure_tangencySet_zero : S.μ S.tangencySet = 0 := by
  let g_bwd (n : ℕ) (y : X) : ℝ :=
    Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd y (n + 1)) (S.E_dir y))) /
      ((n + 1 : ℕ) : ℝ)
  have hg_meas : ∀ n, Measurable (g_bwd n) := fun n => by
    have hmat := measurable_cocycleFwd S.measurable_T_inv S.measurable_M_bwd (n + 1)
    rw [measurable_matrix_iff] at hmat
    have happ : Measurable fun y =>
        sl2MatApp (cocycleFwd S.T_inv S.M_bwd y (n + 1)) (S.E_dir y) :=
      (((hmat 0 0).mul S.measurable_E_dir.fst).add
        ((hmat 0 1).mul S.measurable_E_dir.snd)).prodMk
        (((hmat 1 0).mul S.measurable_E_dir.fst).add ((hmat 1 1).mul S.measurable_E_dir.snd))
    have hnorm : Measurable sl2Norm2 :=
      (by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable
    exact (Real.measurable_log.comp (hnorm.comp happ)).div_const _
  let f_seq (n : ℕ) (y : X) : ℝ := S.tangencySet.indicator (fun z => squashReal (g_bwd n z)) y
  let f_shift (n : ℕ) (x : X) : ℝ :=
    S.tangencySet.indicator (fun z => squashReal (g_bwd n (S.T^[n + 1] z))) x
  let f_lim (y : X) : ℝ := S.tangencySet.indicator (fun z => squashReal (S.chi z)) y
  have hf_meas : ∀ n, Measurable (f_seq n) := fun n =>
    (continuous_squashReal.measurable.comp (hg_meas n)).indicator S.measurableSet_tangencySet
  have hfs_meas : ∀ n, Measurable (f_shift n) := fun n =>
    (continuous_squashReal.measurable.comp
      ((hg_meas n).comp (S.measurable_T.iterate (n + 1)))).indicator S.measurableSet_tangencySet
  have hfl_int : Integrable f_lim S.μ :=
    (integrable_const (1 : ℝ)).mono'
      ((continuous_squashReal.measurable.comp S.measurable_chi).indicator
        S.measurableSet_tangencySet).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        classical
        by_cases hy : y ∈ S.tangencySet <;> simp [f_lim, hy, abs_squashReal_le_one])
  have hint_eq : ∀ n : ℕ, ∫ y, f_seq n y ∂S.μ = ∫ x, f_shift n x ∂S.μ := fun n => by
    rw [← integral_comp_measurePreserving (S.hT.iterate (n + 1)) (hf_meas n).aestronglyMeasurable]
    refine integral_congr_ae (S.ae_G₀.mono fun x hxG => ?_)
    dsimp only [Function.comp_apply, f_seq, f_shift]
    by_cases hxB : x ∈ S.tangencySet
    · rw [Set.indicator_of_mem ((S.iter_tangencySet_iff_of_G₀ hxG (n + 1)).mpr hxB),
        Set.indicator_of_mem hxB]
    · rw [Set.indicator_of_notMem (fun h => hxB ((S.iter_tangencySet_iff_of_G₀ hxG (n + 1)).mp h)),
        Set.indicator_of_notMem hxB]
  have hlim_lhs : Tendsto (fun n => ∫ y, f_seq n y ∂S.μ) atTop (𝓝 (- ∫ y, f_lim y ∂S.μ)) := by
    rw [← integral_neg]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hf_meas n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall fun y => by
        classical
        by_cases hy : y ∈ S.tangencySet <;> simp [f_seq, hy, abs_squashReal_le_one])
      (Eventually.of_forall fun y => ?_)
    classical
    by_cases hy : y ∈ S.tangencySet
    · simp only [f_seq, f_lim, indicator_of_mem hy, ← squashReal_neg]
      exact (continuous_squashReal.tendsto _).comp
        (((S.bwd_oseledets_on_preInvSet hy.1 hy.2.1).1).comp (tendsto_add_atTop_nat 1))
    · simp [f_seq, f_lim, hy]
  have hlim_rhs : Tendsto (fun n => ∫ x, f_shift n x ∂S.μ) atTop (𝓝 (∫ x, f_lim x ∂S.μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hfs_meas n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall fun x => by
        classical
        by_cases hx : x ∈ S.tangencySet <;> simp [f_shift, hx, abs_squashReal_le_one])
      (Eventually.of_forall fun x => ?_)
    classical
    by_cases hx : x ∈ S.tangencySet
    · simp only [f_shift, f_lim, indicator_of_mem hx]
      have hpt_eq : ∀ n : ℕ, g_bwd n (S.T^[n + 1] x) =
          -(Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M_clean x (n + 1)) (S.Y_dir x))) /
            ((n + 1 : ℕ) : ℝ)) := fun n => by
        have hTxB := (S.iter_tangencySet_iff_of_G₀ (S.preInvSet_subset_G₀ hx.1) (n + 1)).mpr hx
        set s_sgn := sl2Inner2 (S.Y_dir (S.T^[n + 1] x)) (S.E_dir (S.T^[n + 1] x))
        obtain ⟨hEY_eq, hEY_abs⟩ : S.E_dir (S.T^[n + 1] x) = s_sgn • S.Y_dir (S.T^[n + 1] x) ∧
            |s_sgn| = sl2Norm2 (S.E_dir (S.T^[n + 1] x)) :=
          collinear_unit_eq (S.normSq2_Y_dir (S.T^[n + 1] x))
            (by rw [show sl2Det2 (S.Y_dir (S.T^[n + 1] x)) (S.E_dir (S.T^[n + 1] x)) =
                  -sl2Det2 (S.E_dir (S.T^[n + 1] x)) (S.Y_dir (S.T^[n + 1] x)) by
                  dsimp only [sl2Det2]; ring, hTxB.2.2, neg_zero])
        rw [show sl2Norm2 (S.E_dir (S.T^[n + 1] x)) = 1 by simp [sl2Norm2, S.normSq2_E_dir]]
          at hEY_abs
        set cY := sl2Inner2 (S.Y_dir (S.T^[n + 1] x))
          (sl2MatApp (cocycleFwd S.T S.M_clean x (n + 1)) (S.Y_dir x))
        obtain ⟨hY_eq, hY_abs⟩ :
            sl2MatApp (cocycleFwd S.T S.M_clean x (n + 1)) (S.Y_dir x) =
              cY • S.Y_dir (S.T^[n + 1] x) ∧
            |cY| = sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M_clean x (n + 1)) (S.Y_dir x)) :=
          collinear_unit_eq (S.normSq2_Y_dir (S.T^[n + 1] x))
            (S.iter_equivariant_Y hx.1 hx.2.1 (n + 1))
        have hd := det_sq_cocycleFwd S.T S.det_sq_M_clean x (n + 1)
        have hcY_ne : cY ≠ 0 := abs_pos.mp (by
          rw [hY_abs]
          exact lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
            (sl2OpNorm_ge_one_of_det_sq_one hd)))
            (sl2Norm2_matApp_ge_inv_of_unit hd (S.normSq2_Y_dir x)))
        have hY_recover : S.Y_dir (S.T^[n + 1] x) =
            cY⁻¹ • sl2MatApp (cocycleFwd S.T S.M_clean x (n + 1)) (S.Y_dir x) := by
          rw [hY_eq, smul_smul, inv_mul_cancel₀ hcY_ne, one_smul]
        have hneM : (cocycleFwd S.T S.M_clean x (n + 1)).det ≠ 0 :=
          fun h0 => by rw [h0] at hd; norm_num at hd
        have happ_eq : sl2MatApp (cocycleFwd S.T_inv S.M_bwd (S.T^[n + 1] x) (n + 1))
            (S.E_dir (S.T^[n + 1] x)) = (s_sgn * cY⁻¹) • S.Y_dir x := by
          rw [S.cocycleFwd_bwd_eq_inv (S.preInvSet_subset_G₀ hx.1) (n + 1), hEY_eq, hY_recover,
            smul_smul, sl2MatApp_smul, ← sl2MatApp_mul, (sl2Mat_mul_inv hneM).2, sl2MatApp_one]
        dsimp only [g_bwd]
        rw [happ_eq, sl2Norm2_smul, show sl2Norm2 (S.Y_dir x) = 1 by simp [sl2Norm2, S.normSq2_Y_dir],
          mul_one, abs_mul, hEY_abs, one_mul, abs_inv, hY_abs, Real.log_inv, neg_div]
      simp_rw [hpt_eq]
      have hc := (((S.fwd_oseledets_on_preInvSet hx.1 hx.2.1).1).comp
        (tendsto_add_atTop_nat 1)).neg
      rw [neg_neg] at hc; exact (continuous_squashReal.tendsto _).comp hc
    · simp [f_shift, f_lim, hx]
  have heq_lim : - ∫ y, f_lim y ∂S.μ = ∫ y, f_lim y ∂S.μ :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (hint_eq n).symm)
  have hzero_int : ∫ y, f_lim y ∂S.μ = 0 := by linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun y => by
      classical
      by_cases hy : y ∈ S.tangencySet
      · simp only [f_lim, indicator_of_mem hy]; exact (squashReal_pos_of_pos hy.2.1).le
      · simp [f_lim, hy]) hfl_int).mp hzero_int
  have hnot : ∀ᵐ y ∂S.μ, y ∉ S.tangencySet := by
    filter_upwards [hae0] with y hy hyB
    dsimp only [f_lim, Pi.zero_apply] at hy; rw [indicator_of_mem hyB] at hy
    exact (squashReal_pos_of_pos hyB.2.1).ne' hy
  rw [ae_iff] at hnot; simpa only [not_not, ofPred_mem_eq] using hnot

/-- Forward/backward-invariant full-measure Oseledets regularity set (`R18` L76–83). -/
def oseledetsSet : Set X := S.preInvSet \ S.tangencySet
lemma measurableSet_oseledetsSet : MeasurableSet S.oseledetsSet :=
  S.measurableSet_preInvSet.diff S.measurableSet_tangencySet
lemma ae_oseledetsSet : ∀ᵐ x ∂S.μ, x ∈ S.oseledetsSet := by
  have hnotB : ∀ᵐ x ∂S.μ, x ∉ S.tangencySet := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using S.measure_tangencySet_zero
  filter_upwards [S.ae_preInvSet, hnotB] with x hx1 hx2; exact ⟨hx1, hx2⟩
lemma oseledetsSet_subset_G₀ : S.oseledetsSet ⊆ S.G₀ := fun _ hx => S.preInvSet_subset_G₀ hx.1
lemma mapsTo_T_oseledetsSet {x : X} (hx : x ∈ S.oseledetsSet) : S.T x ∈ S.oseledetsSet :=
  ⟨S.mapsTo_T_preInvSet hx.1, fun hB =>
    hx.2 (by simpa only [S.left_inv x (S.preInvSet_subset_G₀ hx.1)] using
      S.mapsTo_T_inv_tangencySet hB)⟩
lemma mapsTo_T_inv_oseledetsSet {x : X} (hx : x ∈ S.oseledetsSet) :
    S.T_inv x ∈ S.oseledetsSet :=
  ⟨S.mapsTo_T_inv_preInvSet hx.1, fun hB =>
    hx.2 (by simpa only [S.right_inv x (S.preInvSet_subset_G₀ hx.1)] using
      S.mapsTo_T_tangencySet hB)⟩
lemma chi_T_of_oseledetsSet {x : X} (hx : x ∈ S.oseledetsSet) : S.chi (S.T x) = S.chi x :=
  (S.preInvSet_subset_preGood hx.1).2.2.1
lemma chi_T_inv_of_oseledetsSet {x : X} (hx : x ∈ S.oseledetsSet) : S.chi (S.T_inv x) = S.chi x :=
  (S.preInvSet_subset_preGood hx.1).2.2.2.1

/-- On `{x ∈ oseledetsSet | χ(x) = 0}`, every unit vector has zero forward and backward rate. -/
theorem zero_chi_unit_rates {x : X} (hx : x ∈ S.oseledetsSet) (hχ : S.chi x = 0)
    {u : ℝ × ℝ} (hu : sl2NormSq2 u = 1) :
    Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x n) u)) / (n : ℝ))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x n) u)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hpg := S.preInvSet_subset_preGood hx.1
  have hf := hpg.2.2.2.2.1; rw [hχ] at hf
  have hb := hpg.2.2.2.2.2.1; rw [hχ] at hb
  refine ⟨(cocycle_zero_rate_unit S.det_sq_M_clean x hf hu).congr fun n => ?_,
    cocycle_zero_rate_unit S.det_sq_M_bwd x hb hu⟩
  rw [S.cocycleFwd_M_clean_eq (S.oseledetsSet_subset_G₀ hx) n]

/-- Complete two-sided Oseledets splitting on `{x ∈ oseledetsSet | 0 < χ(x)}` (`R18` L76–83). -/
theorem pos_chi_splitting {x : X} (hx : x ∈ S.oseledetsSet) (hχ : 0 < S.chi x) :
    sl2Det2 (S.E_dir x) (S.Y_dir x) ≠ 0 ∧
    sl2Det2 (S.Y_dir (S.T x)) (sl2MatApp (S.M x) (S.Y_dir x)) = 0 ∧
    sl2Det2 (S.E_dir (S.T x)) (sl2MatApp (S.M x) (S.E_dir x)) = 0 ∧
    Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x n) (S.Y_dir x))) / (n : ℝ))
      atTop (𝓝 (-S.chi x)) ∧
    Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x n) (S.E_dir x))) / (n : ℝ))
      atTop (𝓝 (S.chi x)) ∧
    Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x n) (S.E_dir x))) / (n : ℝ))
      atTop (𝓝 (-S.chi x)) ∧
    Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T_inv S.M_bwd x n) (S.Y_dir x))) / (n : ℝ))
      atTop (𝓝 (S.chi x)) ∧
    Tendsto (fun n : ℕ =>
        Real.log |sl2Det2 (S.E_dir (S.T^[n] x)) (S.Y_dir (S.T^[n] x))| / (n : ℝ))
      atTop (𝓝 0) := by
  have htrans : sl2Det2 (S.E_dir x) (S.Y_dir x) ≠ 0 := fun h0 => hx.2 ⟨hx.1, hχ, h0⟩
  have htrans_symm : sl2Det2 (S.Y_dir x) (S.E_dir x) ≠ 0 := fun h0 => htrans (by
    dsimp only [sl2Det2] at h0 ⊢; linarith)
  have hxG : x ∈ S.G₀ := S.oseledetsSet_subset_G₀ hx
  have hMc : S.M_clean x = S.M x := by dsimp only [M_clean]; split_ifs; rfl
  have hf := S.fwd_oseledets_on_preInvSet hx.1 hχ
  have hb := S.bwd_oseledets_on_preInvSet hx.1 hχ
  have hfY : Tendsto (fun n : ℕ =>
      Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x n) (S.Y_dir x))) / (n : ℝ))
      atTop (𝓝 (-S.chi x)) :=
    hf.1.congr fun n => by rw [S.cocycleFwd_M_clean_eq hxG n]
  have hfE : Tendsto (fun n : ℕ =>
      Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M x n) (S.E_dir x))) / (n : ℝ))
      atTop (𝓝 (S.chi x)) :=
    (hf.2 (S.E_dir x) (S.normSq2_E_dir x) htrans_symm).congr fun n => by
      rw [S.cocycleFwd_M_clean_eq hxG n]
  have hangle : Tendsto (fun n : ℕ =>
      Real.log |sl2Det2 (S.E_dir (S.T^[n] x)) (S.Y_dir (S.T^[n] x))| / (n : ℝ))
      atTop (𝓝 0) := by
    have hcomb : Tendsto (fun n : ℕ =>
        Real.log |sl2Det2 (S.E_dir x) (S.Y_dir x)| / (n : ℝ) -
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M_clean x n) (S.E_dir x))) / (n : ℝ) -
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd S.T S.M_clean x n) (S.Y_dir x))) / (n : ℝ))
        atTop (𝓝 (0 - S.chi x - (-S.chi x))) :=
      (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub
        (hf.2 (S.E_dir x) (S.normSq2_E_dir x) htrans_symm)).sub hf.1)
    rw [show 0 - S.chi x - (-S.chi x) = 0 by ring] at hcomb
    have hiter_os : ∀ m : ℕ, S.T^[m] x ∈ S.oseledetsSet := fun m => by
      induction m with
      | zero => exact hx
      | succ _ ih => rw [Function.iterate_succ_apply']; exact S.mapsTo_T_oseledetsSet ih
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hstep := S.abs_det2_E_Y_step_eq hx.1 hχ n
    have hd := det_sq_cocycleFwd S.T S.det_sq_M_clean x n
    have hp := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hd))
    have hpE := lt_of_lt_of_le hp (sl2Norm2_matApp_ge_inv_of_unit hd (S.normSq2_E_dir x))
    have hpY := lt_of_lt_of_le hp (sl2Norm2_matApp_ge_inv_of_unit hd (S.normSq2_Y_dir x))
    have hxn := hiter_os n
    have hχn : 0 < S.chi (S.T^[n] x) := by rw [(S.iter_preInvSet_T hx.1 n).2]; exact hχ
    have hpn : 0 < |sl2Det2 (S.E_dir (S.T^[n] x)) (S.Y_dir (S.T^[n] x))| :=
      abs_pos.mpr fun h0 => hxn.2 ⟨hxn.1, hχn, h0⟩
    have hlog := congr_arg Real.log hstep
    rw [Real.log_mul (mul_pos hpE hpY).ne' hpn.ne', Real.log_mul hpE.ne' hpY.ne'] at hlog
    rw [← sub_div, ← sub_div]; congr 1; linarith
  refine ⟨htrans, ?_, ?_, hfY, hfE, hb.1, hb.2 (S.Y_dir x) (S.normSq2_Y_dir x) htrans, hangle⟩
  · simpa only [hMc] using S.equivariant_Y_on_preInvSet hx.1 hχ
  · simpa only [hMc] using S.equivariant_E_fwd_on_preInvSet hx.1 hχ

end InvertibleSL2System
end SmallParameterStandardMap.TwoPeak.R18
