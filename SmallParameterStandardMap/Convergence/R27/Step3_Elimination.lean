module

public import SmallParameterStandardMap.Convergence.R27.Step2_DeFinetti
public import SmallParameterStandardMap.Convergence.R27.Step3a_PolyMeasurable

@[expose] public section

/-!
# R27 Step 3 (`R25` Part 1): Conditional Polynomial Annihilation & Tensor Separation

Applies the polynomial algebra and Borel measurability helpers from `Step3a_PolyMeasurable.lean`
to `TwoListExchangeableData` from `Step2_DeFinetti.lean`, without importing `SmallParameterStandardMap.Defs`:

1. **Enlarged common data reserving `q + 1` reference rows and columns (`extTailMap`,
   `extTailLaw`, `disintegrate_ext_pair`)**:
   Reserves indices `1 .. q + 1` of both lists as conditionally independent reference lists in
   `h_ext : ExtTailSpace α_L α_R q`, keeping `(row 0, col 0)` as the primary fresh pair drawn from
   `D.μ_H h_ext.1 × D.ν_H h_ext.1`.
2. **Simultaneous column-polynomial elimination (`ae_elim_row_tuple`) & measurable tensor
   separation (`ae_tensor_separation`)**:
   Proves both assertions of `R25` Part 1 almost surely over the conditional laws.
-/

namespace SmallParameterStandardMap.R27.Step3

open MeasureTheory ProbabilityTheory Filter Set Finset Polynomial
open scoped ENNReal Topology BigOperators
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2

/-- Under `Measure.pi (fun _ : Fin K => μ)`, if `μ` has atomless first coordinate then the `K`
first coordinates are pairwise distinct a.e. -/
lemma ae_injective_fst_of_pi {α : Type*} [MeasurableSpace α] {μ : Measure (ℝ × α)}
    [IsProbabilityMeasure μ] (hatom : ∀ x : ℝ, μ (Prod.fst ⁻¹' {x}) = 0) (K : ℕ) :
    ∀ᵐ rs : Fin K → ℝ × α ∂(Measure.pi fun _ : Fin K => μ),
      Function.Injective (fun i : Fin K => (rs i).1) := by
  cases K with
  | zero => exact Eventually.of_forall fun _ i => Fin.elim0 i
  | succ n =>
      have hpair : ∀ i j : Fin (n + 1), i ≠ j →
          (Measure.pi fun _ : Fin (n + 1) => μ) { rs | (rs i).1 = (rs j).1 } = 0 := by
        intro i j hij
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
        let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × α) i
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
        let T : Set ((ℝ × α) × (Fin n → ℝ × α)) := { p | p.1.1 = (p.2 j').1 }
        have hT_meas : MeasurableSet T := measurableSet_eq_fun (by fun_prop) (by fun_prop)
        have hpre : { rs : Fin (n + 1) → ℝ × α | (rs i).1 = (rs (i.succAbove j')).1 } =
            ei ⁻¹' T := rfl
        rw [hpre, ← Measure.map_apply ei.measurable hT_meas, hmp.map_eq,
          Measure.prod_apply_symm hT_meas]
        refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hT_meas)).mpr
          (Eventually.of_forall fun w => ?_)
        exact hatom (w j').1
      have hall : ∀ᵐ rs : Fin (n + 1) → ℝ × α ∂(Measure.pi fun _ : Fin (n + 1) => μ),
          ∀ i j : Fin (n + 1), i ≠ j → (rs i).1 ≠ (rs j).1 := by
        refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
        by_cases h : i = j
        · exact Eventually.of_forall fun _ hne => False.elim (hne h)
        · exact (ae_iff.mpr (by simpa using hpair i j h)).mono fun _ h1 _ => h1
      exact hall.mono fun rs hrs i j heq => by_contra fun hne => hrs i j hne heq

/-- Enlarged common data `h_ext = (h, r_ref, c_ref)` reserving `q + 1` reference rows and
`q + 1` reference columns (`R25` L52, L89). -/
abbrev ExtTailSpace (α_L α_R : Type*) (q : ℕ) : Type _ :=
  TwoListExchangeableData.TailSpace × (Fin (q + 1) → ℝ × α_L) × (Fin (q + 1) → ℝ × α_R)

/-- Explicit measurable column polynomial `Q_b = I_{s_ref} (i ↦ F_L (A_ref i) t - F_R B (s_ref i))`
of degree `≤ q` (`R25` Proof L93). -/
noncomputable def explicitColPoly {α_L α_R : Type*} (q : ℕ)
    (F_L : α_L → ℝ → ℝ) (F_R : α_R → ℝ → ℝ)
    (h_ext : ExtTailSpace α_L α_R q) (b : ℝ × α_R) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ (fun i : Fin (q + 1) => (h_ext.2.1 i).1)
    (fun i : Fin (q + 1) => F_L (h_ext.2.1 i).2 b.1 - F_R b.2 (h_ext.2.1 i).1)

/-- Explicit measurable row polynomial `p_r = -I_{t_ref} H₀(r, ·) + I_{t_ref} (I_{s_ref} H₀)(s, ·)`
of degree `≤ q` (`R25` Proof L93). -/
noncomputable def explicitRowPoly {α_L α_R : Type*} (q : ℕ)
    (F_L : α_L → ℝ → ℝ) (F_R : α_R → ℝ → ℝ)
    (h_ext : ExtTailSpace α_L α_R q) (r : ℝ × α_L) : Polynomial ℝ :=
  -Lagrange.interpolate Finset.univ (fun j : Fin (q + 1) => (h_ext.2.2 j).1)
      (fun j : Fin (q + 1) => F_L r.2 (h_ext.2.2 j).1 - F_R (h_ext.2.2 j).2 r.1) +
    Lagrange.interpolate Finset.univ (fun j : Fin (q + 1) => (h_ext.2.2 j).1)
      (fun j : Fin (q + 1) =>
        (Lagrange.interpolate Finset.univ (fun i : Fin (q + 1) => (h_ext.2.1 i).1)
          (fun i : Fin (q + 1) =>
            F_L (h_ext.2.1 i).2 (h_ext.2.2 j).1 - F_R (h_ext.2.2 j).2 (h_ext.2.1 i).1)).eval r.1)

/-- Jointly measurable degree-`≤ q` coefficient map `(h_ext, b) ↦ Q_b` (`R25` L59–62). -/
noncomputable def explicitColPolyCoeffs {α_L α_R : Type*} (q : ℕ)
    (F_L : α_L → ℝ → ℝ) (F_R : α_R → ℝ → ℝ)
    (p : ExtTailSpace α_L α_R q × (ℝ × α_R)) : Fin (q + 1) → ℝ :=
  coeffsOfPoly q (explicitColPoly q F_L F_R p.1 p.2)

/-- Jointly measurable degree-`≤ q` coefficient map `(h_ext, r) ↦ p_r` (`R25` L59–62). -/
noncomputable def explicitRowPolyCoeffs {α_L α_R : Type*} (q : ℕ)
    (F_L : α_L → ℝ → ℝ) (F_R : α_R → ℝ → ℝ)
    (p : ExtTailSpace α_L α_R q × (ℝ × α_L)) : Fin (q + 1) → ℝ :=
  coeffsOfPoly q (explicitRowPoly q F_L F_R p.1 p.2)

lemma natDegree_explicitColPoly_le {α_L α_R : Type*} (q : ℕ)
    (F_L : α_L → ℝ → ℝ) (F_R : α_R → ℝ → ℝ)
    (h_ext : ExtTailSpace α_L α_R q) (b : ℝ × α_R) :
    (explicitColPoly q F_L F_R h_ext b).natDegree ≤ q :=
  natDegree_interpolate_le_uncond _ _

lemma natDegree_explicitRowPoly_le {α_L α_R : Type*} (q : ℕ)
    (F_L : α_L → ℝ → ℝ) (F_R : α_R → ℝ → ℝ)
    (h_ext : ExtTailSpace α_L α_R q) (r : ℝ × α_L) :
    (explicitRowPoly q F_L F_R h_ext r).natDegree ≤ q := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_neg]; exact natDegree_interpolate_le_uncond _ _
  · exact natDegree_interpolate_le_uncond _ _

lemma polyOfCoeffs_explicitColPolyCoeffs {α_L α_R : Type*} (q : ℕ)
    (F_L : α_L → ℝ → ℝ) (F_R : α_R → ℝ → ℝ)
    (h_ext : ExtTailSpace α_L α_R q) (b : ℝ × α_R) :
    polyOfCoeffs (explicitColPolyCoeffs q F_L F_R (h_ext, b)) =
      explicitColPoly q F_L F_R h_ext b :=
  polyOfCoeffs_coeffsOfPoly (natDegree_explicitColPoly_le q F_L F_R h_ext b)

lemma polyOfCoeffs_explicitRowPolyCoeffs {α_L α_R : Type*} (q : ℕ)
    (F_L : α_L → ℝ → ℝ) (F_R : α_R → ℝ → ℝ)
    (h_ext : ExtTailSpace α_L α_R q) (r : ℝ × α_L) :
    polyOfCoeffs (explicitRowPolyCoeffs q F_L F_R (h_ext, r)) =
      explicitRowPoly q F_L F_R h_ext r :=
  polyOfCoeffs_coeffsOfPoly (natDegree_explicitRowPoly_le q F_L F_R h_ext r)

lemma measurable_explicitColPolyCoeffs {α_L α_R : Type*} [MeasurableSpace α_L] [MeasurableSpace α_R]
    (q : ℕ) {F_L : α_L → ℝ → ℝ} {F_R : α_R → ℝ → ℝ}
    (hF_L : Measurable (fun p : α_L × ℝ => F_L p.1 p.2))
    (hF_R : Measurable (fun p : α_R × ℝ => F_R p.1 p.2)) :
    Measurable (explicitColPolyCoeffs q F_L F_R) :=
  measurable_pi_iff.mpr fun k => measurable_coeff_interpolate Finset.univ
    (fun i _ => measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    (fun i _ => (hF_L.comp ((measurable_snd.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
        (measurable_fst.comp measurable_snd))).sub
      (hF_R.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_snd.comp measurable_fst))))))) k.val

lemma measurable_explicitRowPolyCoeffs {α_L α_R : Type*} [MeasurableSpace α_L] [MeasurableSpace α_R]
    (q : ℕ) {F_L : α_L → ℝ → ℝ} {F_R : α_R → ℝ → ℝ}
    (hF_L : Measurable (fun p : α_L × ℝ => F_L p.1 p.2))
    (hF_R : Measurable (fun p : α_R × ℝ => F_R p.1 p.2)) :
    Measurable (explicitRowPolyCoeffs q F_L F_R) := by
  refine measurable_pi_iff.mpr fun k => ?_
  simp only [explicitRowPolyCoeffs, coeffsOfPoly, explicitRowPoly, Polynomial.coeff_add,
    Polynomial.coeff_neg]
  let X_r := ExtTailSpace α_L α_R q × (ℝ × α_L)
  have ht_ref : ∀ j, Measurable (fun p : X_r => (p.1.2.2 j).1) := fun j =>
    measurable_fst.comp ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hB_ref : ∀ j, Measurable (fun p : X_r => (p.1.2.2 j).2) := fun j =>
    measurable_snd.comp ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hs_ref : ∀ i, Measurable (fun p : X_r => (p.1.2.1 i).1) := fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hA_ref : ∀ i, Measurable (fun p : X_r => (p.1.2.1 i).2) := fun i =>
    measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hms : Measurable (fun p : X_r => p.2.1) := measurable_fst.comp measurable_snd
  have hmA : Measurable (fun p : X_r => p.2.2) := measurable_snd.comp measurable_snd
  have hm1 := measurable_coeff_interpolate Finset.univ (fun j _ => ht_ref j)
    (fun j _ => (hF_L.comp (hmA.prodMk (ht_ref j))).sub (hF_R.comp ((hB_ref j).prodMk hms))) k.val
  have hm2 := measurable_coeff_interpolate Finset.univ (fun j _ => ht_ref j)
    (fun j _ => measurable_eval_interpolate_fin hs_ref
      (fun i => (hF_L.comp ((hA_ref i).prodMk (ht_ref j))).sub
        (hF_R.comp ((hB_ref j).prodMk (hs_ref i)))) hms) k.val
  exact hm1.neg.add hm2

end SmallParameterStandardMap.R27.Step3

namespace SmallParameterStandardMap.R27.Step2.TwoListExchangeableData

open MeasureTheory ProbabilityTheory Filter Set Finset Polynomial
open scoped ENNReal Topology BigOperators
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3

variable {α_L α_R : Type*} [MeasurableSpace α_L] [MeasurableSpace α_R]
  [StandardBorelSpace α_L] [StandardBorelSpace α_R]
  [Nonempty α_L] [Nonempty α_R]
  (D : TwoListExchangeableData α_L α_R)

/-- Enlarged common data on `D.Ω` reserving indices `1 .. q + 1` of both lists as reference marks
while leaving `(D.row 0, D.col 0)` as the primary fresh pair. -/
noncomputable def extTailMap (q : ℕ) (ω : D.Ω) : ExtTailSpace α_L α_R q :=
  (D.tailMap ω, fun i : Fin (q + 1) => D.row (i.val + 1) ω,
    fun j : Fin (q + 1) => D.col (j.val + 1) ω)

lemma measurable_extTailMap (q : ℕ) : Measurable (D.extTailMap q) :=
  D.measurable_tailMap.prodMk
    ((measurable_pi_iff.mpr fun (i : Fin (q + 1)) => D.measurable_row (i.val + 1)).prodMk
      (measurable_pi_iff.mpr fun (j : Fin (q + 1)) => D.measurable_col (j.val + 1)))

/-- Law of the enlarged common data `h_ext = (h, r_ref, c_ref)`. -/
noncomputable def extTailLaw (q : ℕ) : Measure (ExtTailSpace α_L α_R q) :=
  D.π.map (D.extTailMap q)

instance isProbabilityMeasure_extTailLaw (q : ℕ) :
    IsProbabilityMeasure (D.extTailLaw q) := by
  have : IsProbabilityMeasure D.π := D.isProb
  exact ⟨by rw [extTailLaw, Measure.map_apply (D.measurable_extTailMap q) MeasurableSet.univ]; simp⟩

/-- Joint disintegration of `(D.extTailMap q ω, D.row 0 ω, D.col 0 ω)`:
`D.extTailLaw q` equals `(D.π.map D.tailMap) ⊗ₘ (kernelPiFin D.μ_H (q + 1) ×ₖ kernelPiFin D.ν_H (q + 1))`,
and conditional on `h_ext`, `(D.row 0, D.col 0)` has independent product law `D.μ_H h_ext.1 × D.ν_H h_ext.1`. -/
theorem disintegrate_ext_pair (q : ℕ) :
    D.extTailLaw q =
      (D.π.map D.tailMap) ⊗ₘ (kernelPiFin D.μ_H (q + 1) ×ₖ kernelPiFin D.ν_H (q + 1)) ∧
    D.π.map (fun ω => (D.extTailMap q ω, D.row 0 ω, D.col 0 ω)) =
      (D.extTailLaw q) ⊗ₘ
        ((D.μ_H.comap Prod.fst measurable_fst) ×ₖ (D.ν_H.comap Prod.fst measurable_fst)) := by
  have : IsProbabilityMeasure D.π := D.isProb
  have : IsProbabilityMeasure (D.π.map D.tailMap) :=
    ⟨by rw [Measure.map_apply D.measurable_tailMap MeasurableSet.univ]; simp⟩
  let eL := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 2) => ℝ × α_L) 0
  let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 2) => ℝ × α_R) 0
  let Ψ : (TailSpace × (Fin (q + 2) → ℝ × α_L) × (Fin (q + 2) → ℝ × α_R)) →
      ExtTailSpace α_L α_R q × (ℝ × α_L) × (ℝ × α_R) :=
    fun w => ((w.1, (eL w.2.1).2, (eR w.2.2).2), (eL w.2.1).1, (eR w.2.2).1)
  have hΨ_meas : Measurable Ψ :=
    (measurable_fst.prodMk
      ((measurable_snd.comp (eL.measurable.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp (eR.measurable.comp (measurable_snd.comp measurable_snd))))).prodMk
      ((measurable_fst.comp (eL.measurable.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_fst.comp (eR.measurable.comp (measurable_snd.comp measurable_snd))))
  have hΦ_meas : Measurable (fun ω => (D.tailMap ω,
      (fun k : Fin (q + 2) => D.row k.val ω), (fun k : Fin (q + 2) => D.col k.val ω))) :=
    D.measurable_tailMap.prodMk
      ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk
        (measurable_pi_iff.mpr fun _ => D.measurable_col _))
  have hcomp : Ψ ∘ (fun ω => (D.tailMap ω,
      (fun k : Fin (q + 2) => D.row k.val ω), (fun k : Fin (q + 2) => D.col k.val ω))) =
      fun ω => (D.extTailMap q ω, D.row 0 ω, D.col 0 ω) := by ext ω <;> rfl
  let μ_ext : Measure (ExtTailSpace α_L α_R q) :=
    (D.π.map D.tailMap) ⊗ₘ (kernelPiFin D.μ_H (q + 1) ×ₖ kernelPiFin D.ν_H (q + 1))
  let κ_fresh : Kernel (ExtTailSpace α_L α_R q) ((ℝ × α_L) × (ℝ × α_R)) :=
    (D.μ_H.comap Prod.fst measurable_fst) ×ₖ (D.ν_H.comap Prod.fst measurable_fst)
  have hpair_eq : D.π.map (fun ω => (D.extTailMap q ω, D.row 0 ω, D.col 0 ω)) =
      μ_ext ⊗ₘ κ_fresh := by
    rw [← hcomp, ← Measure.map_map hΨ_meas hΦ_meas, D.disintegrate_fin (q + 2) (q + 2)]
    ext S hS
    rw [Measure.map_apply hΨ_meas hS, Measure.compProd_apply (hΨ_meas hS),
      Measure.compProd_apply hS,
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hS)]
    refine lintegral_congr fun h => ?_
    rw [Kernel.prod_apply, Kernel.prod_apply]
    let sw : ((ℝ × α_L) × (Fin (q + 1) → ℝ × α_L)) × ((ℝ × α_R) × (Fin (q + 1) → ℝ × α_R)) →
        ((Fin (q + 1) → ℝ × α_L) × (Fin (q + 1) → ℝ × α_R)) × ((ℝ × α_L) × (ℝ × α_R)) :=
      fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1))
    have hsw_meas : Measurable sw := by fun_prop
    have hmpL := measurePreserving_piFinSuccAbove (fun _ : Fin (q + 2) => D.μ_H h) 0
    have hmpR := measurePreserving_piFinSuccAbove (fun _ : Fin (q + 2) => D.ν_H h) 0
    have hmp_prod : MeasurePreserving (Prod.map eL eR)
        ((kernelPiFin D.μ_H (q + 2) h).prod (kernelPiFin D.ν_H (q + 2) h))
        (((D.μ_H h).prod (kernelPiFin D.μ_H (q + 1) h)).prod
          ((D.ν_H h).prod (kernelPiFin D.ν_H (q + 1) h))) := by
      simp only [kernelPiFin_apply]
      exact hmpL.prod hmpR
    have hmp_sw : MeasurePreserving sw
        (((D.μ_H h).prod (kernelPiFin D.μ_H (q + 1) h)).prod
          ((D.ν_H h).prod (kernelPiFin D.ν_H (q + 1) h)))
        (((kernelPiFin D.μ_H (q + 1) h).prod (kernelPiFin D.ν_H (q + 1) h)).prod
          ((D.μ_H h).prod (D.ν_H h))) := by
      refine ⟨hsw_meas, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
      rw [Measure.map_apply hsw_meas (hA.prod hB),
        Measure.prod_apply (hsw_meas (hA.prod hB))]
      have h1 : ∀ x : (ℝ × α_L) × (Fin (q + 1) → ℝ × α_L),
          ((D.ν_H h).prod (kernelPiFin D.ν_H (q + 1) h)) (Prod.mk x ⁻¹' (sw ⁻¹' (A ×ˢ B))) =
            ((kernelPiFin D.ν_H (q + 1) h) (Prod.mk x.2 ⁻¹' A)) *
              ((D.ν_H h) (Prod.mk x.1 ⁻¹' B)) := by
        intro x
        have hsec : Prod.mk x ⁻¹' (sw ⁻¹' (A ×ˢ B)) =
            (Prod.mk x.1 ⁻¹' B) ×ˢ (Prod.mk x.2 ⁻¹' A) := by
          ext ⟨y1, y2⟩; simp [sw, and_comm]
        rw [hsec, Measure.prod_prod, mul_comm]
      simp_rw [h1]
      have hmeas_prod : Measurable (fun x : (ℝ × α_L) × (Fin (q + 1) → ℝ × α_L) =>
          kernelPiFin D.ν_H (q + 1) h (Prod.mk x.2 ⁻¹' A) * D.ν_H h (Prod.mk x.1 ⁻¹' B)) :=
        ((measurable_measure_prodMk_left hA).comp measurable_snd).mul
          ((measurable_measure_prodMk_left hB).comp measurable_fst)
      rw [MeasureTheory.lintegral_prod _ hmeas_prod.aemeasurable]
      simp_rw [MeasureTheory.lintegral_mul_const _ (measurable_measure_prodMk_left hA)]
      rw [MeasureTheory.lintegral_const_mul _ (measurable_measure_prodMk_left hB),
        ← Measure.prod_apply hA, ← Measure.prod_apply hB]
    have hsec_Ψ : Prod.mk h ⁻¹' (Ψ ⁻¹' S) =
        (sw ∘ Prod.map eL eR) ⁻¹' ((fun p => ((h, p.1), p.2)) ⁻¹' S) := rfl
    have hS_h : MeasurableSet ((fun p : ((Fin (q + 1) → ℝ × α_L) × (Fin (q + 1) → ℝ × α_R)) ×
        ((ℝ × α_L) × (ℝ × α_R)) => ((h, p.1), p.2)) ⁻¹' S) :=
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hS
    rw [hsec_Ψ, (hmp_sw.comp hmp_prod).measure_preimage hS_h.nullMeasurableSet,
      Measure.prod_apply hS_h]
    refine lintegral_congr fun rc => ?_
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
    rfl
  have hext_eq : D.extTailLaw q = μ_ext := by
    change D.π.map (Prod.fst ∘ fun ω => (D.extTailMap q ω, D.row 0 ω, D.col 0 ω)) = μ_ext
    rw [← Measure.map_map measurable_fst ((D.measurable_extTailMap q).prodMk
      ((D.measurable_row 0).prodMk (D.measurable_col 0))), hpair_eq]
    ext A hA
    rw [Measure.map_apply measurable_fst hA,
      show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ((ℝ × α_L) × (ℝ × α_R))) by ext ⟨x, y⟩; simp,
      Measure.compProd_apply_prod hA MeasurableSet.univ]
    simp [κ_fresh]
  rw [hext_eq]
  exact ⟨rfl, hpair_eq⟩

lemma extTailLaw_map_fst (q : ℕ) :
    (D.extTailLaw q).map Prod.fst = D.π.map D.tailMap := by
  rw [(D.disintegrate_ext_pair q).1]
  ext A hA
  rw [Measure.map_apply measurable_fst hA,
    show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ((Fin (q + 1) → ℝ × α_L) × (Fin (q + 1) → ℝ × α_R)))
      by ext ⟨x, y⟩; simp,
    Measure.compProd_apply_prod hA MeasurableSet.univ]
  simp

/-- **R25 Part 1a (`ae_elim_row_tuple`, `R25` L54–59 & Proof L87–88)**:
Under the `(q + 2) × (q + 2)` grid polynomial hypothesis, for `(D.π.map D.tailMap)`-a.e. `h`,
for `(kernelPiFin D.μ_H (q + 2) h)`-a.e. row tuple `rs`, the row positions are pairwise distinct
and there exists a degree-`≤ q` polynomial `P` satisfying both eliminated value and derivative
identities for `(D.ν_H h)`-a.e. column `b`. -/
theorem ae_elim_row_tuple (q : ℕ)
    {F_L F_L_dag : α_L → ℝ → ℝ} {F_R F_R_dag : α_R → ℝ → ℝ}
    (hF_L : Measurable (fun p : α_L × ℝ => F_L p.1 p.2))
    (hF_L_dag : Measurable (fun p : α_L × ℝ => F_L_dag p.1 p.2))
    (hF_R : Measurable (fun p : α_R × ℝ => F_R p.1 p.2))
    (hF_R_dag : Measurable (fun p : α_R × ℝ => F_R_dag p.1 p.2))
    (hgrid : ∀ᵐ ω ∂D.π,
      ∃ (p_poly q_poly L_poly : Fin (q + 2) → Polynomial ℝ),
        (∀ i, (p_poly i).natDegree ≤ q ∧ (q_poly i).natDegree ≤ q ∧ (L_poly i).natDegree ≤ q) ∧
        ∀ i j : Fin (q + 2),
          F_L (D.markL i.val ω) (D.t_pos j.val ω) + (p_poly i).eval (D.t_pos j.val ω) =
            F_R (D.markR j.val ω) (D.s_pos i.val ω) + (q_poly j).eval (D.s_pos i.val ω) ∧
          F_L_dag (D.markL i.val ω) (D.t_pos j.val ω) +
              (Polynomial.derivative (p_poly i)).eval (D.t_pos j.val ω) =
            F_R_dag (D.markR j.val ω) (D.s_pos i.val ω) +
              (Polynomial.derivative (q_poly j)).eval (D.s_pos i.val ω) +
              (L_poly j).eval (D.s_pos i.val ω)) :
    ∀ᵐ h ∂(D.π.map D.tailMap),
      ∀ᵐ rs ∂(kernelPiFin D.μ_H (q + 2) h),
        Function.Injective (fun i : Fin (q + 2) => (rs i).1) ∧
        ∃ P : Polynomial ℝ, P.natDegree ≤ q ∧
          ∀ᵐ b ∂(D.ν_H h),
            (∑ i : Fin (q + 2),
              lagrangeWeights q (fun k => (rs k).1) i *
                (F_L (rs i).2 b.1 - F_R b.2 (rs i).1)) = P.eval b.1 ∧
            (∑ i : Fin (q + 2),
              lagrangeWeights q (fun k => (rs k).1) i *
                (F_L_dag (rs i).2 b.1 - F_R_dag b.2 (rs i).1)) =
              (Polynomial.derivative P).eval b.1 := by
  let P_exp : (Fin (q + 2) → ℝ × α_L) → (Fin (q + 1) → ℝ × α_R) → Polynomial ℝ :=
    fun rs cs0 => Lagrange.interpolate Finset.univ (fun k : Fin (q + 1) => (cs0 k).1)
      (fun k : Fin (q + 1) => ∑ i : Fin (q + 2),
        lagrangeWeights q (fun l => (rs l).1) i * (F_L (rs i).2 (cs0 k).1 - F_R (cs0 k).2 (rs i).1))
  let Good : Set ((Fin (q + 2) → ℝ × α_L) × (Fin (q + 2) → ℝ × α_R)) :=
    { rc |
      let rs := rc.1
      let cs0 : Fin (q + 1) → ℝ × α_R := fun k => rc.2 k.castSucc
      let b : ℝ × α_R := rc.2 (Fin.last (q + 1))
      (∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rs l).1) i *
        (F_L (rs i).2 b.1 - F_R b.2 (rs i).1)) = (P_exp rs cs0).eval b.1 ∧
      (∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rs l).1) i *
        (F_L_dag (rs i).2 b.1 - F_R_dag b.2 (rs i).1)) =
        (Polynomial.derivative (P_exp rs cs0)).eval b.1 }
  have hGood_meas : MeasurableSet Good := by
    let X_rc := (Fin (q + 2) → ℝ × α_L) × (Fin (q + 2) → ℝ × α_R)
    have hrs_pos : ∀ i : Fin (q + 2), Measurable (fun rc : X_rc => (rc.1 i).1) :=
      fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    have hrs_mk : ∀ i : Fin (q + 2), Measurable (fun rc : X_rc => (rc.1 i).2) :=
      fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
    have hcs_pos : ∀ j : Fin (q + 2), Measurable (fun rc : X_rc => (rc.2 j).1) :=
      fun j => measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
    have hcs_mk : ∀ j : Fin (q + 2), Measurable (fun rc : X_rc => (rc.2 j).2) :=
      fun j => measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
    have hV : ∀ j : Fin (q + 2), Measurable (fun rc : X_rc =>
        ∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rc.1 l).1) i *
          (F_L (rc.1 i).2 (rc.2 j).1 - F_R (rc.2 j).2 (rc.1 i).1)) :=
      fun j => Finset.measurable_sum _ fun i _ =>
        (measurable_lagrangeWeights q hrs_pos i).mul
          ((hF_L.comp ((hrs_mk i).prodMk (hcs_pos j))).sub
            (hF_R.comp ((hcs_mk j).prodMk (hrs_pos i))))
    have hW : ∀ j : Fin (q + 2), Measurable (fun rc : X_rc =>
        ∑ i : Fin (q + 2), lagrangeWeights q (fun l => (rc.1 l).1) i *
          (F_L_dag (rc.1 i).2 (rc.2 j).1 - F_R_dag (rc.2 j).2 (rc.1 i).1)) :=
      fun j => Finset.measurable_sum _ fun i _ =>
        (measurable_lagrangeWeights q hrs_pos i).mul
          ((hF_L_dag.comp ((hrs_mk i).prodMk (hcs_pos j))).sub
            (hF_R_dag.comp ((hcs_mk j).prodMk (hrs_pos i))))
    have hP_eval := measurable_eval_interpolate_fin (fun k : Fin (q + 1) => hcs_pos k.castSucc)
      (fun k : Fin (q + 1) => hV k.castSucc) (hcs_pos (Fin.last (q + 1)))
    have hP_der := measurable_eval_deriv_interpolate_fin (fun k : Fin (q + 1) => hcs_pos k.castSucc)
      (fun k : Fin (q + 1) => hV k.castSucc) (hcs_pos (Fin.last (q + 1)))
    exact (measurableSet_eq_fun (hV (Fin.last (q + 1))) hP_eval).inter
      (measurableSet_eq_fun (hW (Fin.last (q + 1))) hP_der)
  have hΦ_meas : Measurable (fun ω => (D.tailMap ω,
      (fun k : Fin (q + 2) => D.row k.val ω), (fun k : Fin (q + 2) => D.col k.val ω))) :=
    D.measurable_tailMap.prodMk
      ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk
        (measurable_pi_iff.mpr fun _ => D.measurable_col _))
  have hae_ω : ∀ᵐ ω ∂D.π,
      ((fun k : Fin (q + 2) => D.row k.val ω), (fun k : Fin (q + 2) => D.col k.val ω)) ∈ Good := by
    filter_upwards [hgrid, D.ae_distinct_positions] with ω
      ⟨p_poly, q_poly, L_poly, hdeg, heq⟩ ⟨hs_dist, ht_dist⟩
    have hs_inj : Function.Injective (fun i : Fin (q + 2) => D.s_pos i.val ω) :=
      fun i₁ i₂ h => Fin.ext (by_contra fun hne => hs_dist i₁.val i₂.val hne h)
    have ht_inj : Function.Injective (fun k : Fin (q + 1) => D.t_pos k.castSucc.val ω) :=
      fun k₁ k₂ h => Fin.ext (by_contra fun hne => ht_dist k₁.val k₂.val hne h)
    have h1 := grid_elim_to_first_cols q
      (fun i => D.s_pos i.val ω) (fun j => D.t_pos j.val ω) hs_inj ht_inj
      (fun i j => F_L (D.markL i.val ω) (D.t_pos j.val ω) - F_R (D.markR j.val ω) (D.s_pos i.val ω))
      (fun i j => F_L_dag (D.markL i.val ω) (D.t_pos j.val ω) -
        F_R_dag (D.markR j.val ω) (D.s_pos i.val ω))
      p_poly q_poly L_poly hdeg
      (fun i j => by linarith [(heq i j).1])
      (fun i j => by linarith [(heq i j).2])
    exact ⟨h1.1 (Fin.last (q + 1)), h1.2 (Fin.last (q + 1))⟩
  have hzero : ((D.π.map D.tailMap) ⊗ₘ (kernelPiFin D.μ_H (q + 2) ×ₖ kernelPiFin D.ν_H (q + 2)))
      (Set.univ ×ˢ Goodᶜ) = 0 := by
    rw [← D.disintegrate_fin (q + 2) (q + 2),
      Measure.map_apply hΦ_meas (MeasurableSet.univ.prod hGood_meas.compl)]
    have hpre : (fun ω => (D.tailMap ω,
        (fun k : Fin (q + 2) => D.row k.val ω), (fun k : Fin (q + 2) => D.col k.val ω))) ⁻¹'
        (Set.univ ×ˢ Goodᶜ) =
        { ω | ¬ ((fun k : Fin (q + 2) => D.row k.val ω),
          (fun k : Fin (q + 2) => D.col k.val ω)) ∈ Good } := by ext ω; simp
    rw [hpre]; exact ae_iff.mp hae_ω
  rw [Measure.compProd_apply_prod MeasurableSet.univ hGood_meas.compl, setLIntegral_univ,
    lintegral_eq_zero_iff (Kernel.measurable_coe _ hGood_meas.compl)] at hzero
  change ∀ᵐ h ∂(D.π.map D.tailMap),
    ((kernelPiFin D.μ_H (q + 2) ×ₖ kernelPiFin D.ν_H (q + 2)) h) Goodᶜ = 0 at hzero
  filter_upwards [hzero, D.ae_fst_kernel_eq_unif] with h hgh ⟨hL_lt, _, hμ_unif, _⟩
  rw [Kernel.prod_apply, Measure.prod_apply hGood_meas.compl,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hGood_meas.compl)] at hgh
  change ∀ᵐ rs ∂(kernelPiFin D.μ_H (q + 2) h),
    kernelPiFin D.ν_H (q + 2) h (Prod.mk rs ⁻¹' Goodᶜ) = 0 at hgh
  have hatomL : ∀ x : ℝ, D.μ_H h (Prod.fst ⁻¹' {x}) = 0 := fun x => by
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton x), hμ_unif]
    exact unifIooMeasure_null_of_volume_null hL_lt Real.volume_singleton
  have hinjL : ∀ᵐ rs ∂(kernelPiFin D.μ_H (q + 2) h),
      Function.Injective (fun i : Fin (q + 2) => (rs i).1) := by
    rw [kernelPiFin_apply]; exact ae_injective_fst_of_pi hatomL (q + 2)
  filter_upwards [hinjL, hgh] with rs hrs_inj hrs_sec
  refine ⟨hrs_inj, ?_⟩
  let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 2) => ℝ × α_R) (Fin.last (q + 1))
  have hmp_last := measurePreserving_piFinSuccAbove (fun _ : Fin (q + 2) => D.ν_H h)
    (Fin.last (q + 1))
  let S_rs : Set ((ℝ × α_R) × (Fin (q + 1) → ℝ × α_R)) :=
    { p | (rs, e_last.symm p) ∉ Good }
  have hS_rs_meas : MeasurableSet S_rs :=
    (measurable_const.prodMk e_last.symm.measurable) hGood_meas.compl
  have hprod0 : ((D.ν_H h).prod (Measure.pi fun _ : Fin (q + 1) => D.ν_H h)) S_rs = 0 := by
    rw [← hmp_last.map_eq, Measure.map_apply e_last.measurable hS_rs_meas]
    have hpre : e_last ⁻¹' S_rs = Prod.mk rs ⁻¹' Goodᶜ := by
      ext cs; simp [S_rs]
    rw [hpre, ← kernelPiFin_apply]; exact hrs_sec
  rw [Measure.prod_apply_symm hS_rs_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_rs_meas)] at hprod0
  change ∀ᵐ cs0 ∂(Measure.pi fun _ : Fin (q + 1) => D.ν_H h),
    D.ν_H h ((fun b => (b, cs0)) ⁻¹' S_rs) = 0 at hprod0
  obtain ⟨cs0, hcs0⟩ := hprod0.exists
  refine ⟨P_exp rs cs0, natDegree_interpolate_le_uncond _ _, ?_⟩
  have hae_b : ∀ᵐ b ∂(D.ν_H h), (rs, e_last.symm (b, cs0)) ∈ Good := by
    rw [ae_iff]
    simpa [S_rs] using hcs0
  filter_upwards [hae_b] with b hb
  have hlast : e_last.symm (b, cs0) (Fin.last (q + 1)) = b :=
    congrArg Prod.fst (e_last.apply_symm_apply (b, cs0))
  have hcast : (fun k : Fin (q + 1) => e_last.symm (b, cs0) k.castSucc) = cs0 := by
    funext k; simp [e_last, MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
  dsimp [Good] at hb; rw [hlast, hcast] at hb; exact hb

/-- **R25 Part 1b (`ae_tensor_separation`, `R25` L59–63 & Proof L89–93)**:
Under the `(q + 2) × (q + 2)` grid polynomial hypothesis, for `(D.extTailLaw q)`-a.e. `h_ext`,
the reference positions on both sides are pairwise distinct and for
`((D.μ_H h_ext.1).prod (D.ν_H h_ext.1))`-a.e. `(r, b)`,
`F_L r.2 b.1 + (polyOfCoeffs (explicitRowPolyCoeffs q F_L F_R (h_ext, r))).eval b.1 =
  F_R b.2 r.1 + (polyOfCoeffs (explicitColPolyCoeffs q F_L F_R (h_ext, b))).eval r.1`. -/
theorem ae_tensor_separation (q : ℕ)
    {F_L F_L_dag : α_L → ℝ → ℝ} {F_R F_R_dag : α_R → ℝ → ℝ}
    (hF_L : Measurable (fun p : α_L × ℝ => F_L p.1 p.2))
    (hF_R : Measurable (fun p : α_R × ℝ => F_R p.1 p.2))
    (hgrid : ∀ᵐ ω ∂D.π,
      ∃ (p_poly q_poly L_poly : Fin (q + 2) → Polynomial ℝ),
        (∀ i, (p_poly i).natDegree ≤ q ∧ (q_poly i).natDegree ≤ q ∧ (L_poly i).natDegree ≤ q) ∧
        ∀ i j : Fin (q + 2),
          F_L (D.markL i.val ω) (D.t_pos j.val ω) + (p_poly i).eval (D.t_pos j.val ω) =
            F_R (D.markR j.val ω) (D.s_pos i.val ω) + (q_poly j).eval (D.s_pos i.val ω) ∧
          F_L_dag (D.markL i.val ω) (D.t_pos j.val ω) +
              (Polynomial.derivative (p_poly i)).eval (D.t_pos j.val ω) =
            F_R_dag (D.markR j.val ω) (D.s_pos i.val ω) +
              (Polynomial.derivative (q_poly j)).eval (D.s_pos i.val ω) +
              (L_poly j).eval (D.s_pos i.val ω)) :
    ∀ᵐ h_ext ∂(D.extTailLaw q),
      Function.Injective (fun i : Fin (q + 1) => (h_ext.2.1 i).1) ∧
      Function.Injective (fun j : Fin (q + 1) => (h_ext.2.2 j).1) ∧
      ∀ᵐ rb ∂((D.μ_H h_ext.1).prod (D.ν_H h_ext.1)),
        F_L rb.1.2 rb.2.1 +
            (polyOfCoeffs (explicitRowPolyCoeffs q F_L F_R (h_ext, rb.1))).eval rb.2.1 =
          F_R rb.2.2 rb.1.1 +
            (polyOfCoeffs (explicitColPolyCoeffs q F_L F_R (h_ext, rb.2))).eval rb.1.1 := by
  let Sep : Set (ExtTailSpace α_L α_R q × (ℝ × α_L) × (ℝ × α_R)) :=
    { w |
      F_L w.2.1.2 w.2.2.1 +
          (polyOfCoeffs (explicitRowPolyCoeffs q F_L F_R (w.1, w.2.1))).eval w.2.2.1 =
        F_R w.2.2.2 w.2.1.1 +
          (polyOfCoeffs (explicitColPolyCoeffs q F_L F_R (w.1, w.2.2))).eval w.2.1.1 }
  have hSep_meas : MeasurableSet Sep := by
    let W := ExtTailSpace α_L α_R q × (ℝ × α_L) × (ℝ × α_R)
    have hms : Measurable (fun w : W => w.2.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    have hmA : Measurable (fun w : W => w.2.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_snd)
    have hmt : Measurable (fun w : W => w.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hmB : Measurable (fun w : W => w.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hLHS := (hF_L.comp (hmA.prodMk hmt)).add
      (measurable_eval_polyOfCoeffs
        ((measurable_explicitRowPolyCoeffs q hF_L hF_R).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hmt)
    have hRHS := (hF_R.comp (hmB.prodMk hms)).add
      (measurable_eval_polyOfCoeffs
        ((measurable_explicitColPolyCoeffs q hF_L hF_R).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hms)
    exact measurableSet_eq_fun hLHS hRHS
  have hΨ_ω : Measurable (fun ω => (D.extTailMap q ω, D.row 0 ω, D.col 0 ω)) :=
    (D.measurable_extTailMap q).prodMk ((D.measurable_row 0).prodMk (D.measurable_col 0))
  have hae_ω : ∀ᵐ ω ∂D.π, (D.extTailMap q ω, D.row 0 ω, D.col 0 ω) ∈ Sep := by
    filter_upwards [hgrid, D.ae_distinct_positions] with ω
      ⟨p_poly, q_poly, L_poly, hdeg, heq⟩ ⟨hs_dist, ht_dist⟩
    dsimp [Sep]
    rw [polyOfCoeffs_explicitRowPolyCoeffs, polyOfCoeffs_explicitColPolyCoeffs]
    have hs_ref_inj : Function.Injective (fun i : Fin (q + 1) => D.s_pos (i.val + 1) ω) :=
      fun i₁ i₂ h => Fin.ext (Nat.succ.inj (by_contra fun hne => hs_dist _ _ hne h))
    have ht_ref_inj : Function.Injective (fun j : Fin (q + 1) => D.t_pos (j.val + 1) ω) :=
      fun j₁ j₂ h => Fin.ext (Nat.succ.inj (by_contra fun hne => ht_dist _ _ hne h))
    exact grid_commuting_lagrange_sep q
      (fun i => D.s_pos (i.val + 1) ω) (fun j => D.t_pos (j.val + 1) ω)
      hs_ref_inj ht_ref_inj
      (fun i => F_L (D.markL (i.val + 1) ω)) (fun j => F_R (D.markR (j.val + 1) ω))
      (D.s_pos 0 ω) (D.t_pos 0 ω)
      (F_L (D.markL 0 ω)) (F_R (D.markR 0 ω))
      (fun i => p_poly i.succ) (fun j => q_poly j.succ) (p_poly 0) (q_poly 0)
      (fun i => (hdeg i.succ).1) (fun j => (hdeg j.succ).2.1) (hdeg 0).1 (hdeg 0).2.1
      (fun i j => by have h1 := (heq i.succ j.succ).1; simp only [Fin.val_succ] at h1; linarith)
      (fun i => by have h1 := (heq i.succ 0).1; simp only [Fin.val_succ, Fin.val_zero] at h1; linarith)
      (fun j => by have h1 := (heq 0 j.succ).1; simp only [Fin.val_succ, Fin.val_zero] at h1; linarith)
      (by have h1 := (heq 0 0).1; simp only [Fin.val_zero] at h1; linarith)
  have hzero : ((D.extTailLaw q) ⊗ₘ
      ((D.μ_H.comap Prod.fst measurable_fst) ×ₖ (D.ν_H.comap Prod.fst measurable_fst)))
      Sepᶜ = 0 := by
    rw [← (D.disintegrate_ext_pair q).2, Measure.map_apply hΨ_ω hSep_meas.compl]
    exact ae_iff.mp hae_ω
  rw [Measure.compProd_apply hSep_meas.compl,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hSep_meas.compl)] at hzero
  change ∀ᵐ h_ext ∂(D.extTailLaw q),
    ((D.μ_H.comap Prod.fst measurable_fst ×ₖ D.ν_H.comap Prod.fst measurable_fst) h_ext)
      (Prod.mk h_ext ⁻¹' Sepᶜ) = 0 at hzero
  have hinj_map : ∀ᵐ h_ext ∂(D.extTailLaw q),
      Function.Injective (fun i : Fin (q + 1) => (h_ext.2.1 i).1) ∧
      Function.Injective (fun j : Fin (q + 1) => (h_ext.2.2 j).1) := by
    let InjSet : Set (ExtTailSpace α_L α_R q) :=
      (⋂ (i₁ : Fin (q + 1)) (i₂ : Fin (q + 1)) (_ : i₁ ≠ i₂),
        { h_ext : ExtTailSpace α_L α_R q | (h_ext.2.1 i₁).1 = (h_ext.2.1 i₂).1 }ᶜ) ∩
      (⋂ (j₁ : Fin (q + 1)) (j₂ : Fin (q + 1)) (_ : j₁ ≠ j₂),
        { h_ext : ExtTailSpace α_L α_R q | (h_ext.2.2 j₁).1 = (h_ext.2.2 j₂).1 }ᶜ)
    have hInj_meas : MeasurableSet InjSet :=
      (MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun
          (measurable_fst.comp ((measurable_pi_apply i₁).comp (measurable_fst.comp measurable_snd)))
          (measurable_fst.comp ((measurable_pi_apply i₂).comp (measurable_fst.comp measurable_snd)))).compl).inter
      (MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun
          (measurable_fst.comp ((measurable_pi_apply j₁).comp (measurable_snd.comp measurable_snd)))
          (measurable_fst.comp ((measurable_pi_apply j₂).comp (measurable_snd.comp measurable_snd)))).compl)
    have hInj_ae : ∀ᵐ h_ext ∂(D.extTailLaw q), h_ext ∈ InjSet := by
      rw [ae_iff]; change (D.π.map (D.extTailMap q)) InjSetᶜ = 0
      rw [Measure.map_apply (D.measurable_extTailMap q) hInj_meas.compl]
      refine measure_mono_null (fun ω hbad => ?_) (ae_iff.mp D.ae_distinct_positions)
      intro ⟨hs_d, ht_d⟩; apply hbad
      exact ⟨Set.mem_iInter.mpr fun i₁ => Set.mem_iInter.mpr fun i₂ => Set.mem_iInter.mpr fun hne =>
          hs_d _ _ (fun h => hne (Fin.ext (Nat.succ.inj h))),
        Set.mem_iInter.mpr fun j₁ => Set.mem_iInter.mpr fun j₂ => Set.mem_iInter.mpr fun hne =>
          ht_d _ _ (fun h => hne (Fin.ext (Nat.succ.inj h)))⟩
    filter_upwards [hInj_ae] with h_ext ⟨hL, hR⟩
    exact ⟨fun i₁ i₂ h => by_contra fun hne =>
        ((Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hL i₁) i₂) hne) : ¬ _) h,
      fun j₁ j₂ h => by_contra fun hne =>
        ((Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hR j₁) j₂) hne) : ¬ _) h⟩
  filter_upwards [hinj_map, hzero] with h_ext ⟨hL_inj, hR_inj⟩ hsec0
  refine ⟨hL_inj, hR_inj, ?_⟩
  rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply] at hsec0
  exact ae_iff.mpr hsec0

end SmallParameterStandardMap.R27.Step2.TwoListExchangeableData
