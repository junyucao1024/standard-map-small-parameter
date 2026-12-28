module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cArray2_ExteriorMoves
public import SmallParameterStandardMap.TwoPeak.R18.Step9cOut_Enlarge
public import SmallParameterStandardMap.TwoPeak.R18.Step9cTiny_Adapter

@[expose] public section

/-!
# R18. Uniform estimates on finite families of paths

The product filter lets the stage, upper bound, and positive velocity exponent
vary independently. A finite intersection therefore still admits a single
choice of both constants and a single starting date.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

namespace ArrayCoupling

/-- A stage together with the upper bound and the velocity exponent. -/
abbrev StageBounds := ℕ × ℝ × ℝ

def boundStages : Filter StageBounds := atTop ×ˢ ((atTop : Filter ℝ) ×ˢ 𝓝[>] 0)

lemma eventually_stage {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ z in boundStages, P z.1 :=
  tendsto_fst.eventually h

lemma eventually_bound (B : ℝ) : ∀ᶠ z in boundStages, B ≤ z.2.1 :=
  tendsto_snd.eventually (tendsto_fst.eventually (eventually_ge_atTop B))

lemma eventually_vel {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z in boundStages, 0 < z.2.2 ∧ z.2.2 ≤ c := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c := (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
  have h := h₁.and (h₂.mono fun _ ht => ht.le)
  exact tendsto_snd.eventually (tendsto_snd.eventually h)

/-- A property holding on this filter has a uniform tail and fixed constants. -/
theorem extract_bounds {P : ℕ → ℝ → ℝ → Prop}
    (h : ∀ᶠ z in boundStages, P z.1 z.2.1 z.2.2) :
    ∃ (B c : ℝ) (n₀ : ℕ), 1 ≤ B ∧ 0 < c ∧ ∀ n ≥ n₀, P n B c := by
  have he := h.and ((eventually_bound 1).and (eventually_vel (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp he
  obtain ⟨⟨B,c⟩,hBc⟩ := Filter.nonempty_of_mem ht
  obtain ⟨n₀,hn⟩ := mem_atTop_sets.mp hs
  have h₀ := @hst (n₀,B,c) ⟨hn n₀ le_rfl,hBc⟩
  exact ⟨B,c,n₀,h₀.2.1,h₀.2.2.1,fun n hn' => (@hst (n,B,c) ⟨hn n hn',hBc⟩).1⟩

/-- Take a finite intersection of estimates for indices at most `M`. -/
lemma eventually_bounded_indices {α : Type*} {f : Filter α} {P : α → ℕ → Prop}
    (M : ℕ) (h : ∀ i ≤ M, ∀ᶠ z in f, P z i) : ∀ᶠ z in f, ∀ i ≤ M, P z i := by
  have ha : ∀ᶠ z in f, ∀ i : Fin (M+1), P z i :=
    eventually_all.mpr fun i => h i (Nat.le_of_lt_succ i.isLt)
  exact ha.mono fun _ hz i hi => hz ⟨i, Nat.lt_succ_of_le hi⟩

lemma shift_le_ceil {t : ℤ} {K : ℕ} {B : ℝ} (ht : |t| ≤ (K : ℤ)) (hB : (K : ℝ) ≤ B) :
    |t| ≤ (⌈B⌉₊ : ℤ) := by
  have hk : K ≤ ⌈B⌉₊ := by exact_mod_cast hB.trans (Nat.le_ceil B)
  exact ht.trans (by exact_mod_cast hk)

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    {A : AsymptoticMainArraySeq L SD_all S}
    {hℓ_nn : 0 ≤ ℓ} {hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C}
    {G : PathEvents} (J : ArrayCoupling A hℓ_nn hℓ_lt G)

/-- The outward record starts at a specified date, possibly an exterior of a
different sample. Its depth always uses the common bin edge. -/
abbrev outward (r c : ℕ) (s : StageSample) (n : ℕ) (ω : J.Ω) (left : Bool)
    (o : ℤ) (B : ℝ) :=
  IsOutwardRecordAt F (ks (J.idx n)) (J.state r c s n ω).1 ((J.state r c s n ω).2.1 o)
    o left (J.depth n ω) B

/-- Lift shift bounds from a single arm to the product filter. -/
lemma ShiftBounds.eventually {J : ArrayCoupling A hℓ_nn hℓ_lt G}
    {r c r' c' : ℕ} {s : StageSample} {small left : Bool} {ω : J.Ω}
    (h : J.ShiftBounds r c r' c' s small left ω) :
    ∀ᶠ z in boundStages,
      let O := J.exterior r c .main small left z.1 ω
      let O' := J.exterior r' c' s small left z.1 ω
      |O' - O| ≤ (⌈z.2.1⌉₊ : ℤ) ∧
      |J.exteriorHeight r' c' s small z.1 ω O'| ≤ z.2.1 ∧
      |J.exteriorHeight r' c' s small z.1 ω O| ≤ z.2.1 := by
  obtain ⟨R,hR⟩ := h
  filter_upwards [eventually_stage hR, eventually_bound R] with z hn hB
  exact ⟨shift_le_ceil hn.1 hB, hn.2.1.trans hB, hn.2.2.trans hB⟩

namespace RegularPaths

variable {J} {ω : J.Ω} (p : J.RegularPaths ω)

include p

/-- Enlarge the constants after fixing a path, even at a terminal overshoot. -/
theorem uniform_path (r c : ℕ) (s : StageSample) (M : ℕ) :
    ∀ᶠ z in boundStages, ∃ K : PathConstants,
      PathFacts (J.SD z.1) (J.SL z.1) (J.entry r c s z.1 ω) A.pOnLeft (pathRatio A.a_ref)
        K.C_B K.C_T K.d_shape ((M+1 : ℕ) : ℝ) K.L_cut z.2.2 z.2.1 K.threshold K.outward := by
  obtain ⟨K,hK⟩ := p.paths r c s M
  filter_upwards [eventually_stage hK, eventually_bound K.B,
    eventually_bound (K.B * Real.exp (K.c_vel * K.B)), eventually_vel K.hc]
    with z hn hB he hc
  exact ⟨K,hn.2.enlarge K.hB hB he hc.1 hc.2⟩

/-- Read the record at any date within a fixed integer distance of the exterior.
The required band threshold is fixed before sending the stage to infinity. -/
theorem uniform_outward (r c : ℕ) (s : StageSample) (R : ℕ)
    (hedge : ∀ n, let q := J.state r c s n ω
      let b₀ := (valleySmallerRise ((J.SL n).H q) q.2.2).toReal
      dyadicBand b₀ = J.D n ω ∧ lowerBinEdge b₀ = J.edge n ω) :
    ∀ᶠ z in boundStages, ∀ left o,
      |J.exterior r c s false left z.1 ω - o| ≤ (R : ℤ) →
      J.outward r c s z.1 ω left o z.2.1 := by
  obtain ⟨K,hK⟩ := p.paths r c s 0
  filter_upwards [eventually_stage hK, eventually_stage (p.D_top.eventually_ge_atTop (K.threshold R)),
    eventually_bound (K.outward R)] with z hn hD hB left o ho
  have hdist : (o - J.exterior r c s false left z.1 ω).natAbs ≤ R := by
    rw [abs_sub_comm] at ho
    exact_mod_cast (show ((o - J.exterior r c s false left z.1 ω).natAbs : ℤ) ≤ (R : ℤ) by
      rw [Int.natCast_natAbs]
      exact ho)
  have hrec := hn.2.hout R (hD.trans (hedge z.1).1.ge) left o hdist hB
  exact (congrArg (fun e => IsOutwardRecordAt F (ks (J.idx z.1))
      (J.state r c s z.1 ω).1 ((J.state r c s z.1 ω).2.1 o) o left (e - J.x z.1 ω) z.2.1)
    (hedge z.1).2).mp hrec

theorem main_outward (r c : ℕ) :
    ∀ᶠ z in boundStages,
      J.outward r c .main z.1 ω A.pOnLeft (J.oP z.1 r c ω) z.2.1 ∧
      J.outward r c .main z.1 ω (!A.pOnLeft) (J.oQ z.1 r c ω) z.2.1 := by
  have he := p.uniform_outward r c .main 0 fun n =>
    ⟨(p.geom n).band (J.ix n r) (J.ix n c), (p.geom n).lowerEdge (J.ix n r) (J.ix n c)⟩
  filter_upwards [he] with z hz
  exact ⟨hz _ _ (by simp [oP]), hz _ _ (by simp [oQ])⟩

variable (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)

include H

theorem main_shifts (r c : ℕ) :
    ∀ᶠ z in boundStages,
      |J.oP z.1 r c ω - J.oP z.1 r 0 ω| ≤ (⌈z.2.1⌉₊ : ℤ) ∧
      |J.oQ z.1 r c ω - J.oQ z.1 0 c ω| ≤ (⌈z.2.1⌉₊ : ℤ) ∧
      |J.aP z.1 r c ω - J.aP z.1 r 0 ω| ≤ (⌈z.2.1⌉₊ : ℤ) ∧
      |J.aQ z.1 r c ω - J.aQ z.1 0 c ω| ≤ (⌈z.2.1⌉₊ : ℤ) := by
  filter_upwards [(p.row_shift H r c).1.eventually, (p.column_shift H r c).1.eventually,
    (p.row_shift_X H r c).eventually, (p.column_shift_X H r c).eventually] with z hP hQ hPX hQX
  exact ⟨hP.1,hQ.1,hPX.1,hQX.1⟩

variable (hg : ∀ n, A.ProbeGeometry (J.stage n ω))

include hg

/-- Both shifted and original starting dates are admissible for each tiny path. -/
theorem tiny_outward (r c : ℕ) (l : Fin 216) :
    ∀ᶠ z in boundStages,
      |J.toP z.1 r c l ω - J.oP z.1 r c ω| ≤ (⌈z.2.1⌉₊ : ℤ) ∧
      |J.toQ z.1 r c l ω - J.oQ z.1 r c ω| ≤ (⌈z.2.1⌉₊ : ℤ) ∧
      J.outward r c (.tiny l) z.1 ω A.pOnLeft (J.toP z.1 r c l ω) z.2.1 ∧
      J.outward r c (.tiny l) z.1 ω (!A.pOnLeft) (J.toQ z.1 r c l ω) z.2.1 ∧
      J.outward r c (.tiny l) z.1 ω A.pOnLeft (J.oP z.1 r c ω) z.2.1 ∧
      J.outward r c (.tiny l) z.1 ω (!A.pOnLeft) (J.oQ z.1 r c ω) z.2.1 := by
  obtain ⟨R,hR⟩ := p.tiny_P_shift H hg r c l
  obtain ⟨T,hT⟩ := p.tiny_Q_shift hg r c l
  have h₁ := p.uniform_outward r c (.tiny l) R (p.tiny_edges hg r c l)
  have h₂ := p.uniform_outward r c (.tiny l) T (p.tiny_edges hg r c l)
  filter_upwards [h₁, h₂, eventually_stage hR, eventually_stage hT, eventually_bound R,
    eventually_bound T] with z hoP hoQ hp hq hB hB'
  exact ⟨shift_le_ceil hp.1 hB, shift_le_ceil hq hB',
    hoP _ _ (by simp [toP]), hoQ _ _ (by simp [toQ]), hoP _ _ hp.1, hoQ _ _ hq⟩

end RegularPaths

end ArrayCoupling

end

end SmallParameterStandardMap.TwoPeak.R18
