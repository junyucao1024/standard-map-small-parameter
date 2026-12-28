module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b2c2_TwoScalePart2
public import SmallParameterStandardMap.Rigidity.R08.Step4a3b2_BranchJetNonzeroAndPart1

@[expose] public section

/-!
# Track 5 (`R08`, Aggregator): Uniform Saddle Data and Jet Obstruction

Combines the three stages of `R08`:
- `D_exc_1_R08` (`Step3b1b`, `Step3b2b2b`): countable exclusion set for nonzero saddle trace
  derivatives (`D_exc_1_R08_deriv_ne_zero`, used in `R24`), self-match equal period
  (`D_exc_1_R08_period_eq`, part 3), 4-phase self-match orbit identification
  (`fourPhase_self_match_orbit_id`, used in `Step4b` & `R10`), and positive-area two-scale trace
  matching rigidity (`uniformSaddleData_part2_of_not_mem_D_exc_1`, part 2).
- `D_exc_2_R08` (`Step4a3b2`): countable exclusion set for the transverse 2-jet obstruction on
  every saddle periodic return (`uniformSaddleData_part1_of_not_mem_D_exc_2`, part 1).

Exports `SmallParameterStandardMap.D_exc_R08` and `SmallParameterStandardMap.uniformSaddleData_proof : UniformSaddleDataProp`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap
open Filter Set Topology
open SmallParameterStandardMap.Rigidity.R08

/-- Master countable exclusion set `D_exc_R08 γ hγ ⊆ (0, ∞)` for `R08` (and downstream `R09`,
`R10`, `R24`). -/
def D_exc_R08 (γ : ℝ) (hγ : 1 < γ) : Set ℝ :=
  (D_exc_1_R08 γ hγ ∪ D_exc_2_R08 γ hγ) ∩ Ioi 0

lemma D_exc_R08_countable {γ : ℝ} (hγ : 1 < γ) : (D_exc_R08 γ hγ).Countable :=
  ((D_exc_1_R08_countable hγ).union (D_exc_2_R08_countable hγ)).mono inter_subset_left

lemma D_exc_R08_subset_Ioi {γ : ℝ} (hγ : 1 < γ) : D_exc_R08 γ hγ ⊆ Ioi 0 :=
  inter_subset_right

lemma not_mem_D_exc_1_of_not_mem_D_exc_R08 {γ : ℝ} (hγ : 1 < γ) {A : ℝ}
    (hA : 0 < A) (hnot : A ∉ D_exc_R08 γ hγ) : A ∉ D_exc_1_R08 γ hγ :=
  fun h1 => hnot ⟨Or.inl h1, hA⟩

lemma not_mem_D_exc_2_of_not_mem_D_exc_R08 {γ : ℝ} (hγ : 1 < γ) {A : ℝ}
    (hA : 0 < A) (hnot : A ∉ D_exc_R08 γ hγ) : A ∉ D_exc_2_R08 γ hγ :=
  fun h2 => hnot ⟨Or.inr h2, hA⟩

/-- **Theorem `R08` (`UniformSaddleDataProp`, `63ffb515d1bbdc09`)**. -/
theorem uniformSaddleData_proof : UniformSaddleDataProp := by
  intro γ hγ
  refine ⟨D_exc_R08 γ hγ, D_exc_R08_countable hγ, D_exc_R08_subset_Ioi hγ, ?_⟩
  intro d hd A hA hnot
  have hnot1 : A ∉ D_exc_1_R08 γ hγ := not_mem_D_exc_1_of_not_mem_D_exc_R08 hγ hA hnot
  have hnot2 : A ∉ D_exc_2_R08 γ hγ := not_mem_D_exc_2_of_not_mem_D_exc_R08 hγ hA hnot
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Transverse 2-jet obstruction at every saddle return
    intro z z_lift n hzl hn hz_per M hhyp lam hlam_lt hlam_tr y a W0 W1 W2 hdet Γ W hO1 hO2
    have hO2' : ∃ C₂ : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
        norm2 (matApp (scheduleLiftDerivIter A d z.1.val n (z_lift + t • y + (t ^ 2) • a))
            (W0 + t • W1 + (t ^ 2) • W2) -
          lam⁻¹ • (W0 + (lam * t) • W1 + ((lam * t) ^ 2) • W2)) ≤ C₂ * |t| ^ 3 := by
      rcases hO2 with ⟨C₂, hC₂⟩
      exact ⟨C₂, hC₂⟩
    exact uniformSaddleData_part1_of_not_mem_D_exc_2 hγ hA hnot2 hd z z_lift n hn hzl hz_per
      hhyp lam hlam_lt hlam_tr y a W0 W1 W2 hdet hO1 hO2'
  · -- Part (2): Positive-area trace matching forces `d' = d` and `B = A`
    intro d' hd' B hB S hpos hmatch
    exact uniformSaddleData_part2_of_not_mem_D_exc_1 hγ hd hd' hA hnot1 hB hpos hmatch
  · -- Part (3): Self trace matching on saddle periodic points implies equal period
    intro z w n m hn hm hz hw hhyp htr
    exact D_exc_1_R08_period_eq hγ hd hA hnot1 hn hm hz hw hhyp htr

end SmallParameterStandardMap
