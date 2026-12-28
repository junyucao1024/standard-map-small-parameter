module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a3a1_LocalGermSteps
public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b2b3_PeakDispCoupling

@[expose] public section

/-!
# `R18` Step 7b2a3a2: Measurable Stage Analytic Germ Extraction (`R07` L155)

Constructs the jointly measurable local real end-to-end transfer matrix and compact-metric germ
extractor `stageGerm SD SL : LiftState Torus × ℝ → GermSpace`:
1. `matProdR`, `fwdDisp`, `bwdDisp`, `localDispAt`, `pairSeedVec`, `stageLocalTransfer`,
   `measurable_stageLocalTransfer`: measurable local displaced end-to-end transfer matrix along
   `[0, pairLag]` seeded by `t • X₀` at `pairPeakIdx`.
2. `stageTaylorCoeff`, `measurable_stageTaylorCoeff`, `GoodTaylorIdx`, `toI1Clamp`, `candGermK`,
   `zeroGerm`, `stageGerm`, `measurable_stageGerm`.
3. `stageGerm_spec_of_local_holo`: exact radius lower bound `(1/3) * min (r_end/2) (M_unif + 1)⁻¹`
   and Taylor-series recovery from any holomorphic `A_end` on `ball (0 : ℂ) r_end` matching
   `stageLocalTransfer` near `t = 0`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Forward product of `n` real `2 × 2` matrices: `M (n - 1) * ... * M 0`. -/
def matProdR (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => M n * matProdR M n

/-- Forward displacement sequence starting from `t • X₀` at `p_idx`. -/
def fwdDisp {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (orb : ℤ → Torus) (p_idx : ℕ) (X₀ : ℝ × ℝ) (t : ℝ) : ℕ → ℝ × ℝ
  | 0 => t • X₀
  | r + 1 => germFwdReal SD (orb ((p_idx : ℤ) + (r : ℤ))) (fwdDisp SD orb p_idx X₀ t r)

/-- Backward displacement sequence starting from `t • X₀` at `p_idx`. -/
def bwdDisp {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (orb : ℤ → Torus) (p_idx : ℕ) (X₀ : ℝ × ℝ) (t : ℝ) : ℕ → ℝ × ℝ
  | 0 => t • X₀
  | r + 1 => germInvReal SD (orb ((p_idx : ℤ) - ((r + 1 : ℕ) : ℤ))) (bwdDisp SD orb p_idx X₀ t r)

/-- Displaced position at date `i : ℕ` from peak seed `t • X₀` at `p_idx`. -/
def localDispAt {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (orb : ℤ → Torus) (p_idx : ℕ) (X₀ : ℝ × ℝ) (t : ℝ) (i : ℕ) : ℝ × ℝ :=
  if p_idx ≤ i then fwdDisp SD orb p_idx X₀ t (i - p_idx)
  else bwdDisp SD orb p_idx X₀ t (p_idx - i)

/-- Peak seed vector `X₀(p) = e^{-H_pk} • (det2 e_pk v)⁻¹ • v` for a left-rooted pair `p`. -/
def pairSeedVec {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (p : LiftState Torus × ℝ) : ℝ × ℝ :=
  let q := toPeakEnd SL p
  let e_pk := q.1.2.1 0
  let v := peakCoordAxis e_pk
  Real.exp (-q.2) • ((det2 e_pk v)⁻¹ • v)

/-- Measurable local real end-to-end transfer matrix `A_loc(p, t)` along `[0, pairLag]`. -/
def stageLocalTransfer {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (p : LiftState Torus × ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let j_p := pairLag (SL.H p.1) p.2
  let p_idx := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
  let X₀ := pairSeedVec SL p
  matProdR (fun i => germDerivReal SD (p.1.1 (i : ℤ)) (localDispAt SD p.1.1 p_idx X₀ t i)) j_p

private lemma measurable_pairSeedVec {d_plus d_minus h_mult b : ℝ → ℝ}
    {C C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) :
    Measurable (pairSeedVec SL) := by
  have hq := measurable_toPeakEnd SL
  have he : Measurable (fun p : LiftState Torus × ℝ => (toPeakEnd SL p).1.2.1 0) :=
    (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp hq)))
  have hv : Measurable (fun p : LiftState Torus × ℝ => peakCoordAxis ((toPeakEnd SL p).1.2.1 0)) :=
    measurable_peakCoordAxis.comp he
  have hd : Measurable (fun p : LiftState Torus × ℝ => det2 ((toPeakEnd SL p).1.2.1 0) (peakCoordAxis ((toPeakEnd SL p).1.2.1 0))) :=
    (he.fst.mul hv.snd).sub (he.snd.mul hv.fst)
  have hexp : Measurable (fun p : LiftState Torus × ℝ => Real.exp (-(toPeakEnd SL p).2)) :=
    Real.continuous_exp.measurable.comp (measurable_snd.comp hq).neg
  have hinvd : Measurable (fun p : LiftState Torus × ℝ => (det2 ((toPeakEnd SL p).1.2.1 0) (peakCoordAxis ((toPeakEnd SL p).1.2.1 0)))⁻¹) :=
    hd.inv
  have heq : pairSeedVec SL = fun p =>
      (Real.exp (-(toPeakEnd SL p).2) * ((det2 ((toPeakEnd SL p).1.2.1 0) (peakCoordAxis ((toPeakEnd SL p).1.2.1 0)))⁻¹ * (peakCoordAxis ((toPeakEnd SL p).1.2.1 0)).1),
       Real.exp (-(toPeakEnd SL p).2) * ((det2 ((toPeakEnd SL p).1.2.1 0) (peakCoordAxis ((toPeakEnd SL p).1.2.1 0)))⁻¹ * (peakCoordAxis ((toPeakEnd SL p).1.2.1 0)).2)) :=
    funext fun p => rfl
  rw [heq]
  exact (hexp.mul (hinvd.mul hv.fst)).prodMk (hexp.mul (hinvd.mul hv.snd))

private lemma measurable_stageLocalTransfer_gen {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {X₀ : (LiftState Torus × ℝ) → ℝ × ℝ} (hX₀ : Measurable X₀) (t : ℝ) (j pk : ℕ) :
    Measurable (fun p : LiftState Torus × ℝ =>
      matProdR (fun i => germDerivReal SD (p.1.1 (i : ℤ)) (localDispAt SD p.1.1 pk (X₀ p) t i)) j) := by
  have horb : ∀ m : ℤ, Measurable (fun p : LiftState Torus × ℝ => p.1.1 m) := fun m =>
    (measurable_pi_apply (X := fun _ : ℤ => Torus) m).comp (measurable_fst.comp measurable_fst)
  have htX₀ : Measurable (fun p : LiftState Torus × ℝ => t • X₀ p) := by
    have heq : (fun p : LiftState Torus × ℝ => t • X₀ p) =
        fun p => (t * (X₀ p).1, t * (X₀ p).2) := funext fun p => rfl
    rw [heq]
    exact (measurable_const.mul hX₀.fst).prodMk (measurable_const.mul hX₀.snd)
  have hfwd : ∀ r : ℕ, Measurable (fun p : LiftState Torus × ℝ => fwdDisp SD p.1.1 pk (X₀ p) t r) := fun r => by
    induction r with
    | zero => exact htX₀
    | succ r ih =>
      have hcomp := (measurable_germFwdReal SD).comp ((horb ((pk : ℤ) + (r : ℤ))).prodMk ih)
      exact hcomp
  have hbwd : ∀ r : ℕ, Measurable (fun p : LiftState Torus × ℝ => bwdDisp SD p.1.1 pk (X₀ p) t r) := fun r => by
    induction r with
    | zero => exact htX₀
    | succ r ih =>
      have hcomp := (measurable_germInvReal SD).comp ((horb ((pk : ℤ) - ((r + 1 : ℕ) : ℤ))).prodMk ih)
      exact hcomp
  have hdisp : ∀ i : ℕ, Measurable (fun p : LiftState Torus × ℝ => localDispAt SD p.1.1 pk (X₀ p) t i) := fun i => by
    unfold localDispAt; split_ifs
    · exact hfwd (i - pk)
    · exact hbwd (pk - i)
  have hmat_mul : ∀ {A B : (LiftState Torus × ℝ) → Matrix (Fin 2) (Fin 2) ℝ},
      Measurable A → Measurable B → Measurable (fun p => A p * B p) := fun {A B} hA hB =>
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => by
      have : (fun p => (A p * B p) a b) = fun p => A p a 0 * B p 0 b + A p a 1 * B p 1 b :=
        funext fun p => by simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [this]
      exact (((measurable_pi_apply 0 |>.comp (measurable_pi_apply a |>.comp hA)).mul
        (measurable_pi_apply b |>.comp (measurable_pi_apply 0 |>.comp hB))).add
        ((measurable_pi_apply 1 |>.comp (measurable_pi_apply a |>.comp hA)).mul
        (measurable_pi_apply b |>.comp (measurable_pi_apply 1 |>.comp hB))))
  induction j with
  | zero => exact measurable_const
  | succ r ih =>
    simp only [matProdR]
    have hstep := (measurable_germDerivReal SD).comp ((horb (r : ℤ)).prodMk (hdisp r))
    exact hmat_mul hstep ih

lemma measurable_stageLocalTransfer {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (t : ℝ) :
    Measurable (fun p : LiftState Torus × ℝ => stageLocalTransfer SD SL p t) :=
  measurable_of_nat_partition (measurable_pairLag SL)
    (fun j p => matProdR (fun i => germDerivReal SD (p.1.1 (i : ℤ))
      (localDispAt SD p.1.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2) (pairSeedVec SL p) t i)) j)
    fun j => measurable_of_nat_partition (measurable_pairPeakIdx SL)
      (fun pk p => matProdR (fun i => germDerivReal SD (p.1.1 (i : ℤ)) (localDispAt SD p.1.1 pk (pairSeedVec SL p) t i)) j)
      (fun pk => measurable_stageLocalTransfer_gen SD (measurable_pairSeedVec SL) t j pk)

/-- Measurable `m`-th Taylor coefficient of `stageLocalTransfer SD SL p · i j` at `0`. -/
def stageTaylorCoeff {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (p : LiftState Torus × ℝ) (m : ℕ) (i j : Fin 2) : ℝ :=
  (m.factorial : ℝ)⁻¹ * cauchyLim (fun N (_ : Unit) =>
    fwdDiff m (fun t => stageLocalTransfer SD SL p t i j) (((N + 1 : ℕ) : ℝ)⁻¹)) ()

lemma measurable_stageTaylorCoeff {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (m : ℕ) (i j : Fin 2) :
    Measurable (fun p : LiftState Torus × ℝ => stageTaylorCoeff SD SL p m i j) := by
  refine measurable_const.mul (measurable_cauchyLim fun N => ?_)
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_)
  exact measurable_const.mul
    ((measurable_pi_apply j |>.comp (measurable_pi_apply i |>.comp
      (measurable_stageLocalTransfer SD SL ((r : ℝ) * (((N + 1 : ℕ) : ℝ)⁻¹))))))

/-- Countable Cauchy-bound admissibility test at radius `ρ_K = (K + 1)⁻¹`. -/
def GoodTaylorIdx {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (p : LiftState Torus × ℝ) (K : ℕ) : Prop :=
  ∀ (m : ℕ) (i j : Fin 2), |stageTaylorCoeff SD SL p m i j| * (((K + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1) ≤ 1

/-- Clamping a real number into `I1 = [-1, 1]`. -/
def toI1Clamp (x : ℝ) : I1 :=
  ⟨max (-1) (min 1 x), le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 x)⟩

private lemma measurable_toI1Clamp : Measurable toI1Clamp :=
  (measurable_const.max (measurable_const.min measurable_id)).subtype_mk

/-- Candidate germ code at scale `ρ_K = (K + 1)⁻¹`. -/
def candGermK {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (K : ℕ) (p : LiftState Torus × ℝ) : GermSpace :=
  let ρ : ℝ := ((K + 1 : ℕ) : ℝ)⁻¹
  (⟨ρ, by linarith [inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos K))],
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos K)⟩,
   fun z ij =>
     if 0 ≤ z then toI1Clamp (stageTaylorCoeff SD SL p z.toNat ij.1 ij.2 * ρ ^ (z.toNat + 1))
     else ⟨0, by norm_num, by norm_num⟩)

/-- Zero default germ code (radius `0`). -/
def zeroGerm : GermSpace :=
  (⟨0, by norm_num, by norm_num⟩, fun _ _ => ⟨0, by norm_num, by norm_num⟩)

/-- Measurable stage germ extractor picking the minimal admissible Cauchy index `K`. -/
def stageGerm {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (p : LiftState Torus × ℝ) : GermSpace :=
  by classical exact if h : ∃ K : ℕ, GoodTaylorIdx SD SL p K then candGermK SD SL (Nat.find h) p else zeroGerm

lemma measurable_stageGerm {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) :
    Measurable (stageGerm SD SL) := by
  classical
  have hcand : ∀ K : ℕ, Measurable (candGermK SD SL K) := fun K => by
    refine measurable_const.prodMk (measurable_pi_iff.mpr fun z => measurable_pi_iff.mpr fun ij => ?_)
    split_ifs
    · exact measurable_toI1Clamp.comp ((measurable_stageTaylorCoeff SD SL z.toNat ij.1 ij.2).mul measurable_const)
    · exact measurable_const
  have hgood_m : ∀ K : ℕ, MeasurableSet { p | GoodTaylorIdx SD SL p K } := fun K => by
    have heq : { p | GoodTaylorIdx SD SL p K } =
        ⋂ m : ℕ, ⋂ i : Fin 2, ⋂ j : Fin 2,
          { p | |stageTaylorCoeff SD SL p m i j| * (((K + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1) ≤ 1 } := by
      ext p; simp [GoodTaylorIdx]
    rw [heq]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le ((continuous_abs.measurable.comp (measurable_stageTaylorCoeff SD SL m i j)).mul measurable_const)
        measurable_const
  let idxFn : LiftState Torus × ℝ → ℕ := fun p =>
    if h : ∃ K : ℕ, GoodTaylorIdx SD SL p K then Nat.find h + 1 else 0
  have hidx_single : ∀ n : ℕ, MeasurableSet (idxFn ⁻¹' {n}) := fun n => by
    cases n with
    | zero =>
      have : idxFn ⁻¹' {0} = (⋃ K : ℕ, { p | GoodTaylorIdx SD SL p K })ᶜ := by
        ext p; simp only [idxFn, mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
        by_cases h : ∃ K : ℕ, GoodTaylorIdx SD SL p K <;> simp [h]
      rw [this]; exact (MeasurableSet.iUnion hgood_m).compl
    | succ K =>
      have : idxFn ⁻¹' {K + 1} =
          { p | GoodTaylorIdx SD SL p K } \ (⋃ j ∈ Finset.range K, { p | GoodTaylorIdx SD SL p j }) := by
        ext p; simp only [idxFn, mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iUnion, Finset.mem_range]
        constructor
        · intro hEq
          by_cases h : ∃ K' : ℕ, GoodTaylorIdx SD SL p K'
          · simp only [h, ↓reduceDIte, Nat.add_right_cancel_iff] at hEq
            refine ⟨hEq ▸ Nat.find_spec h, ?_⟩
            rintro ⟨j, hjK, hj⟩; exact Nat.find_min h (hEq ▸ hjK) hj
          · simp [h] at hEq
        · rintro ⟨hK, hnone⟩
          have hex : ∃ K' : ℕ, GoodTaylorIdx SD SL p K' := ⟨K, hK⟩
          simp only [hex, ↓reduceDIte, Nat.add_right_cancel_iff]
          exact le_antisymm (Nat.find_min' hex hK) (not_lt.mp fun hlt => hnone ⟨_, hlt, Nat.find_spec hex⟩)
      rw [this]
      exact (hgood_m K).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hgood_m j)
  have hidx_m : Measurable idxFn := fun s _ => by
    rw [show idxFn ⁻¹' s = ⋃ n ∈ s, idxFn ⁻¹' {n} by ext p; simp]
    exact MeasurableSet.biUnion (to_countable s) fun n _ => hidx_single n
  let branch : ℕ → (LiftState Torus × ℝ) → GermSpace
    | 0, _ => zeroGerm
    | K + 1, p => candGermK SD SL K p
  have heq : stageGerm SD SL = fun p => branch (idxFn p) p := funext fun p => by
    dsimp only [stageGerm, idxFn]; split_ifs <;> rfl
  rw [heq]
  exact measurable_of_nat_partition hidx_m branch fun n => by
    cases n with
    | zero => exact measurable_const
    | succ K => exact hcand K

/-- Exact radius lower bound and Taylor recovery of `stageGerm SD SL p` from any holomorphic `A_end`
on `ball (0 : ℂ) r_end` agreeing with `stageLocalTransfer SD SL p` near `0`. -/
theorem stageGerm_spec_of_local_holo {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (p : LiftState Torus × ℝ)
    {A_end : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {r_end M_unif r_loc : ℝ}
    (hr_end : 0 < r_end) (hM_nn : 0 ≤ M_unif) (hr_loc : 0 < r_loc)
    (hA_diff : ∀ i j : Fin 2, DifferentiableOn ℂ (fun t => A_end t i j) (ball 0 r_end))
    (hA_bd : ∀ t ∈ ball (0 : ℂ) r_end, ∀ i j : Fin 2, ‖A_end t i j‖ ≤ M_unif)
    (hA_loc : ∀ t : ℝ, |t| < r_loc → stageLocalTransfer SD SL p t = (A_end (t : ℂ)).map Complex.re) :
    (1 / 3 : ℝ) * min (r_end / 2) (M_unif + 1)⁻¹ ≤ ((stageGerm SD SL p).1 : ℝ) ∧
    ∀ t : ℝ, |t| < min r_end ((stageGerm SD SL p).1 : ℝ) →
      evalGerm (stageGerm SD SL p) t = (A_end (t : ℂ)).map Complex.re := by
  let r₀ : ℝ := min r_end r_loc
  have hr₀ : 0 < r₀ := lt_min hr_end hr_loc
  have hcoeff : ∀ (m : ℕ) (i j : Fin 2),
      stageTaylorCoeff SD SL p m i j = ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun t => A_end t i j) 0).re := fun m i j => by
    have hfd_lim := tendsto_fwdDiff_holo_re hr₀ hM_nn
      ((hA_diff i j).mono (ball_subset_ball (min_le_left _ _)))
      (fun z hz => hA_bd z (ball_subset_ball (min_le_left _ _) hz) i j) m
    have hcongr : (fun N : ℕ => fwdDiff m (fun t => stageLocalTransfer SD SL p t i j) (((N + 1 : ℕ) : ℝ)⁻¹)) =ᶠ[atTop]
        (fun N : ℕ => fwdDiff m (fun t => (A_end (t : ℂ) i j).re) (((N + 1 : ℕ) : ℝ)⁻¹)) := by
      have hN_lim : Tendsto (fun N : ℕ => ((m + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (((m + 1 : ℕ) : ℝ))
      filter_upwards [hN_lim.eventually (Iio_mem_nhds hr_loc)] with N hN
      dsimp only [fwdDiff]; congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrl : |(r : ℝ) * (((N + 1 : ℕ) : ℝ)⁻¹)| < r_loc := by
        rw [abs_of_nonneg (by positivity)]
        have hrm : (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
        exact (mul_le_mul_of_nonneg_right hrm (by positivity)).trans_lt hN
      rw [hA_loc _ hrl]; rfl
    have hlim' : Tendsto (fun N : ℕ => fwdDiff m (fun t => stageLocalTransfer SD SL p t i j) (((N + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 ((iteratedDeriv m (fun t => A_end t i j) 0).re)) := hfd_lim.congr' hcongr.symm
    dsimp only [stageTaylorCoeff]
    rw [cauchyLim_eq_of_tendsto hlim', ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  let ρ_tgt : ℝ := min (r_end / 2) (M_unif + 1)⁻¹
  have hρ_tgt_pos : 0 < ρ_tgt := lt_min (half_pos hr_end) (inv_pos.mpr (by linarith))
  let K₀ : ℕ := Nat.ceil ρ_tgt⁻¹
  have hK₀_le : ((K₀ + 1 : ℕ) : ℝ)⁻¹ ≤ ρ_tgt := by
    have h1 : ρ_tgt⁻¹ ≤ ((K₀ + 1 : ℕ) : ℝ) := (Nat.le_ceil ρ_tgt⁻¹).trans (by exact_mod_cast Nat.le_succ K₀)
    have h2 := inv_anti₀ (inv_pos.mpr hρ_tgt_pos) h1
    rwa [inv_inv] at h2
  have hK₀_lb : (1 / 3 : ℝ) * ρ_tgt ≤ ((K₀ + 1 : ℕ) : ℝ)⁻¹ := by
    have hρ1 : ρ_tgt ≤ 1 := (min_le_right _ _).trans (inv_le_one_of_one_le₀ (by linarith))
    have hceil_lt : (K₀ : ℝ) < ρ_tgt⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hρ_tgt_pos.le)
    have hle3 : ((K₀ + 1 : ℕ) : ℝ) ≤ 3 * ρ_tgt⁻¹ := by
      have h1 : 1 ≤ ρ_tgt⁻¹ := (one_le_inv₀ hρ_tgt_pos).mpr hρ1
      push_cast; linarith
    calc (1 / 3 : ℝ) * ρ_tgt = (3 * ρ_tgt⁻¹)⁻¹ := by field_simp [hρ_tgt_pos.ne']
      _ ≤ ((K₀ + 1 : ℕ) : ℝ)⁻¹ := inv_anti₀ (by positivity) hle3
  have hgood₀ : GoodTaylorIdx SD SL p K₀ := fun m i j => by
    rw [hcoeff m i j]
    have hsub : closedBall (0 : ℂ) (r_end / 2) ⊆ ball 0 r_end := closedBall_subset_ball (by linarith)
    have hc := SmallParameterStandardMap.KAM.norm_iteratedDeriv_le_of_closedBall (hA_diff i j) (half_pos hr_end) hsub
      (fun z hz => hA_bd z (hsub hz) i j) m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have habs : |((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun t => A_end t i j) 0).re| ≤ M_unif / (r_end / 2) ^ m := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m (fun t => A_end t i j) 0‖
          ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * M_unif / (r_end / 2) ^ m) := by gcongr
        _ = M_unif / (r_end / 2) ^ m := by field_simp [hfac.ne']
    have hρ_le_r : ((K₀ + 1 : ℕ) : ℝ)⁻¹ ≤ r_end / 2 := hK₀_le.trans (min_le_left _ _)
    have hρ_le_M : ((K₀ + 1 : ℕ) : ℝ)⁻¹ ≤ (M_unif + 1)⁻¹ := hK₀_le.trans (min_le_right _ _)
    have hratio : (((K₀ + 1 : ℕ) : ℝ)⁻¹ / (r_end / 2)) ^ m ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one (half_pos hr_end)).mpr hρ_le_r)
    have hMρ : M_unif * ((K₀ + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
      calc M_unif * ((K₀ + 1 : ℕ) : ℝ)⁻¹ ≤ (M_unif + 1) * (M_unif + 1)⁻¹ :=
            mul_le_mul (by linarith) hρ_le_M (by positivity) (by linarith)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    calc |((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun t => A_end t i j) 0).re| * (((K₀ + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1)
        ≤ (M_unif / (r_end / 2) ^ m) * (((K₀ + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1) := by gcongr
      _ = (M_unif * ((K₀ + 1 : ℕ) : ℝ)⁻¹) * ((((K₀ + 1 : ℕ) : ℝ)⁻¹ / (r_end / 2)) ^ m) := by
          rw [pow_succ, div_pow]; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring
      _ ≤ 1 * 1 := mul_le_mul hMρ hratio (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hex : ∃ K : ℕ, GoodTaylorIdx SD SL p K := ⟨K₀, hgood₀⟩
  classical
  let K_star : ℕ := Nat.find hex
  have hK_le : K_star ≤ K₀ := Nat.find_min' hex hgood₀
  have hK_spec : GoodTaylorIdx SD SL p K_star := Nat.find_spec hex
  have hg_eq : stageGerm SD SL p = candGermK SD SL K_star p := by
    unfold stageGerm; simp only [hex, ↓reduceDIte]
    exact congrArg (fun K => candGermK SD SL K p)
      (le_antisymm (Nat.find_min' _ (Nat.find_spec hex)) (Nat.find_min' hex (Nat.find_spec _)))
  have hρ_star_pos : (0 : ℝ) < ((K_star + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  refine ⟨?_, fun t ht => ?_⟩
  · rw [hg_eq]; dsimp only [candGermK]
    exact hK₀_lb.trans (inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos _)) (by exact_mod_cast Nat.succ_le_succ hK_le))
  · rw [hg_eq] at ht ⊢
    have ht_r : |t| < r_end := lt_of_lt_of_le ht (min_le_left _ _)
    have ht_ρ : |t| < ((K_star + 1 : ℕ) : ℝ)⁻¹ := lt_of_lt_of_le ht (min_le_right _ _)
    ext i j
    simp only [evalGerm, Matrix.of_apply, evalGermEntry, Matrix.map_apply, candGermK, ht_ρ, ↓reduceIte]
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) r_end := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht_r
    have hs : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun z => A_end z i j) 0) * (t : ℂ) ^ m) (A_end (t : ℂ) i j) := by
      have H := Complex.hasSum_taylorSeries_on_ball (hA_diff i j) ht_ball
      convert H using 1; ext m; simp only [sub_zero, smul_eq_mul]; ring
    have hre := (Complex.reCLM.hasSum hs).tsum_eq
    simp only [Complex.reCLM_apply] at hre
    rw [← hre]
    refine tsum_congr fun m => ?_
    have hnn : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    simp only [hnn, ↓reduceIte, Int.toNat_natCast]
    have habs_le : |stageTaylorCoeff SD SL p m i j * (((K_star + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1)| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_of_pos hρ_star_pos]; exact hK_spec m i j
    have hcl : (toI1Clamp (stageTaylorCoeff SD SL p m i j * (((K_star + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1)) : ℝ) =
        stageTaylorCoeff SD SL p m i j * (((K_star + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1) := by
      dsimp only [toI1Clamp]
      rw [min_eq_right (abs_le.mp habs_le).2, max_eq_right (abs_le.mp habs_le).1]
    rw [hcl, hcoeff m i j, div_pow, pow_succ]
    have hre_t : (((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun z => A_end z i j) 0) * (t : ℂ) ^ m).re =
        ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun z => A_end z i j) 0).re * t ^ m := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre_t]; field_simp [hρ_star_pos.ne']

end

end SmallParameterStandardMap.TwoPeak.R18
