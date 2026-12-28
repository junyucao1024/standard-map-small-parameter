module

public import SmallParameterStandardMap.Rigidity.R08.Step3a2a_CyclicLaurent

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3a2b, `≤ 600` lines): Branch Trace Laurent Order & Same-Scale Period Rigidity

Using `singleScale_laurent_of_cyclic_system` (`Step3a2a`) and `movStat_matListProd_top_coeff`
(`Step2b3a`), we prove for any holomorphic `SaddleBranch d` with nonzero schedule entries:
1. `saddleBranch_trace_germ_mem_and_order`: the trace germ lies in `K_AC` and has Laurent pole
   of exact order `n = b.n` with leading coefficient `∏ j, σ_j d_{i₀ + j} ≠ 0`.
2. `saddleBranch_trace_deriv_ne_zero_germ` and `saddleBranch_rTrace_deriv_not_all_zero`:
   the real trace `b.rTrace` is non-constant on `(b.A₀ - b.r, b.A₀ + b.r)`.
3. `saddleBranch_same_scale_period_eq` and `saddleBranch_same_scale_period_eq_of_real`:
   if two branches at the same `A₀` satisfy `tr₁ = ± tr₂` locally, then `b₁.n = b₂.n` (`R08` L91).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators LaurentSeries Polynomial Topology

section MatListProdHelpers

lemma matListProdF_eq_prod {F : Type*} [Field F] (L : List (Matrix (Fin 2) (Fin 2) F)) :
    matListProdF L = L.prod := by
  induction L with | nil => rfl | cons M Ms ih => simp only [matListProdF, List.prod_cons, ih]

lemma list_prod_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List (Matrix (Fin 2) (Fin 2) R)) : L.prod.map f = (L.map (Matrix.map · f)).prod := by
  induction L with
  | nil => apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;> simp
  | cons M Ms ih =>
    simp only [List.prod_cons, List.map_cons]; rw [← ih]
    apply Matrix.ext; intro r s; simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]

lemma matListProdF_map_ringHom {F K : Type*} [Field F] [Field K] (f : F →+* K)
    (L : List (Matrix (Fin 2) (Fin 2) F)) :
    (matListProdF L).map f = matListProdF (L.map (Matrix.map · f)) := by
  rw [matListProdF_eq_prod, matListProdF_eq_prod, list_prod_map_ringHom]

lemma matListProd_eq_matListProdF {F : Type*} [Field F]
    (L : List (Matrix (Fin 2) (Fin 2) F⸨X⸩)) : matListProd L = matListProdF L := by
  induction L with | nil => rfl | cons M Ms ih => simp only [matListProd, matListProdF, ih]

lemma matListProdF_replicate_rankOne {F : Type*} [Field F] :
    ∀ k : ℕ, 0 < k → matListProdF (List.replicate k !![(1 : F), 0; 0, 0]) = !![1, 0; 0, 0]
  | 0, h => (lt_irrefl 0 h).elim
  | 1, _ => by simp [matListProdF]
  | k + 2, _ => by
    rw [List.replicate_succ, matListProdF, matListProdF_replicate_rankOne (k + 1) (Nat.succ_pos k)]
    apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma matListProdF_allMoving_trace_order {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    (cs : Fin n → F⸨X⸩) (αs : Fin n → F)
    (hspec : ∀ j : Fin n, (∀ m : ℤ, m < -1 → (cs j).coeff m = 0) ∧ (cs j).coeff (-1) = αs j) :
    let P := matListProdF (List.ofFn fun j : Fin n => stdMatL (cs j))
    (∀ m : ℤ, m < -(n : ℤ) → P.trace.coeff m = 0) ∧
    P.trace.coeff (-(n : ℤ)) = ∏ j : Fin n, αs j := by
  let L : List (Sum (F⸨X⸩ × F) F) := List.ofFn fun j : Fin n => Sum.inl (cs j, αs j)
  have hL_spec : ∀ p ∈ L, ∀ c α, p = Sum.inl (c, α) →
      (∀ m : ℤ, m < -1 → c.coeff m = 0) ∧ c.coeff (-1) = α := by
    intro p hp c α hpeq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    injection hpeq with hpair; injection hpair with hc hα
    rw [← hc, ← hα]; exact hspec j
  have hP_eq : matListProdF (List.ofFn fun j : Fin n => stdMatL (cs j)) =
      matListProd (L.map movStatMat) := by
    rw [matListProd_eq_matListProdF]; congr 1
    simp [L, List.map_ofFn, Function.comp_def, movStatMat]
  have hlen : (L.filter Sum.isLeft).length = n := by
    have hfilt : L.filter Sum.isLeft = L :=
      List.filter_eq_self.mpr fun p hp => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; rfl
    rw [hfilt, List.length_ofFn]
  have hbase : matListProdF (L.map movStatBaseMat) = !![(1 : F), 0; 0, 0] := by
    have hrep : L.map movStatBaseMat = List.replicate n !![(1 : F), 0; 0, 0] :=
      List.ext_getElem (by simp [L]) (fun _ _ _ => by simp [L, movStatBaseMat])
    rw [hrep]; exact matListProdF_replicate_rankOne n hn
  have hprod : (L.filterMap fun p => match p with | Sum.inl (_, α) => some α | Sum.inr _ => none).prod =
      ∏ j : Fin n, αs j := by
    have hfm : (L.filterMap fun p => match p with | Sum.inl (_, α) => some α | Sum.inr _ => none) =
        List.ofFn αs := by
      dsimp only [L]; clear hL_spec hP_eq hlen hbase hspec hn
      induction n with
      | zero => rfl
      | succ m ih => rw [List.ofFn_succ, List.ofFn_succ]; change αs 0 :: _ = _; rw [ih]
    rw [hfm, List.prod_ofFn]
  have h00 := movStat_matListProd_top_coeff L hL_spec 0 0
  have h11 := movStat_matListProd_top_coeff L hL_spec 1 1
  rw [hlen] at h00 h11
  dsimp only
  rw [hP_eq, Matrix.trace_fin_two]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_add, h00.1 m hm, h11.1 m hm, add_zero]
  · rw [HahnSeries.coeff_add, h00.2, h11.2, hbase]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero, add_zero]
    exact hprod

end MatListProdHelpers

section HoloGermTrig

lemma holoGermSin_mk {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    holoGermSin (mkHoloGerm f hf) =
      mkHoloGerm (fun z => Complex.sin (f z)) ((Complex.differentiable_sin.analyticAt _).comp hf) := by
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  refine Filter.Eventually.of_forall fun z => ?_
  change (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * f z) - Complex.exp (Complex.I * -f z)) =
    Complex.sin (f z)
  rw [Complex.sin, mul_inv, Complex.inv_I,
    show Complex.I * -f z = -f z * Complex.I by ring,
    show Complex.I * f z = f z * Complex.I by ring]
  ring_nf

lemma holoGermCos_mk {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    holoGermCos (mkHoloGerm f hf) =
      mkHoloGerm (fun z => Complex.cos (f z)) ((Complex.differentiable_cos.analyticAt _).comp hf) := by
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  refine Filter.Eventually.of_forall fun z => ?_
  change (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * f z) + Complex.exp (Complex.I * -f z)) =
    Complex.cos (f z)
  rw [Complex.cos, show Complex.I * f z = f z * Complex.I by ring,
    show Complex.I * -f z = -f z * Complex.I by ring]
  ring

lemma schedule_entry_pos_of_mem {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = SineSchedule.constant ∨ d = SineSchedule.alternating γ) (k : ℕ) : 0 < d.entry k := by
  rcases hd with rfl | rfl
  · simp [SineSchedule.entry]
  · simp only [SineSchedule.entry]; split_ifs <;> linarith

end HoloGermTrig

section BranchTraceOrder

/-- Phase germs along a `SaddleBranch` satisfy the cyclic sine recurrence of `Step3a2a`. -/
lemma saddleBranch_holoGerm_rec {d : SineSchedule} (b : SaddleBranch d) :
    let z₀ : ℂ := (b.A₀ : ℂ)
    let x : Fin b.n → HoloGerm z₀ :=
      fun j => mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (Metric.mem_ball_self b.hr))
    ∀ i : Fin b.n, ∃ (w : Fin b.n → ℤ) (c : ℂ),
      holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d.entry (b.i₀.val + i.val) : ℂ) * holoGermSin (x i) =
        (∑ j : Fin b.n, w j • x j) + algebraMap ℂ (HoloGerm z₀) c := by
  intro z₀ x
  obtain ⟨c_shift, hrec⟩ := b.cPhase_cyclic_recurrence
  intro i
  let j_next := finNext b.hn i
  let j_prev := (finNext b.hn).symm i
  let w : Fin b.n → ℤ := fun j =>
    (if j = j_next then 1 else 0) + (if j = j_prev then 1 else 0) - (if j = i then 2 else 0)
  refine ⟨w, (c_shift i : ℂ) * (2 * Real.pi), ?_⟩
  have hsum : ∑ j : Fin b.n, w j • x j = x j_next + x j_prev - (2 : ℤ) • x i := by
    have hsplit : ∀ j : Fin b.n, w j • x j =
        (if j = j_next then x j_next else 0) + (if j = j_prev then x j_prev else 0) -
        (if j = i then (2 : ℤ) • x i else 0) := fun j => by
      dsimp only [w]; rw [sub_smul, add_smul]
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> (split_ifs with h <;> simp [h])
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, holoGermSin_mk]
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  filter_upwards [Metric.ball_mem_nhds z₀ b.hr] with A hA
  have hAeq := hrec i A hA
  change A * (d.entry (b.i₀.val + i.val) : ℂ) * Complex.sin (b.cPhase i A) =
    (b.cPhase j_next A + b.cPhase j_prev A - (2 : ℤ) • b.cPhase i A) +
      (c_shift i : ℂ) * (2 * Real.pi)
  simp only [zsmul_eq_mul, Int.cast_ofNat]
  exact hAeq.symm

/-- Trace germ of a `SaddleBranch` expressed as the trace of `matListProdF` over its cosine germs. -/
lemma saddleBranch_trace_germ_eq {d : SineSchedule} (b : SaddleBranch d) :
    let z₀ : ℂ := (b.A₀ : ℂ)
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    let A_m := ι (holoGermVar z₀)
    let x : Fin b.n → HoloGerm z₀ :=
      fun j => mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (Metric.mem_ball_self b.hr))
    let C_m : Fin b.n → MeroGerm z₀ := fun j =>
      A_m * algebraMap ℂ (MeroGerm z₀) (d.entry (b.i₀.val + j.val) : ℂ) * ι (holoGermCos (x j))
    ι (mkHoloGerm b.cTrace (b.cTrace_analyticAt (Metric.mem_ball_self b.hr))) =
      (matListProdF (List.ofFn fun j : Fin b.n =>
        !![2 + C_m (Fin.rev j), -1; 1, 0])).trace := by
  intro z₀ ι A_m x C_m
  let M_holo : Fin b.n → Matrix (Fin 2) (Fin 2) (HoloGerm z₀) := fun j =>
    !![2 + holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d.entry (b.i₀.val + (Fin.rev j).val) : ℂ) *
        holoGermCos (x (Fin.rev j)), -1; 1, 0]
  have h_holo : mkHoloGerm b.cTrace (b.cTrace_analyticAt (Metric.mem_ball_self b.hr)) =
      (List.ofFn M_holo).prod.trace := by
    have hmat_entry : ∀ (k : ℕ) (hk : k ≤ b.n) (r s : Fin 2),
        ((List.ofFn fun j : Fin k => M_holo ⟨b.n - k + j.val, by omega⟩).prod r s : HoloGerm z₀).1 =
        (fun A => cScheduleLiftDerivIter A d b.i₀.val k (b.zC A) r s : Filter.Germ (𝓝 z₀) ℂ) := by
      intro k
      induction k with
      | zero =>
        intro _ r s
        simp only [List.ofFn_zero, List.prod_nil]
        fin_cases r <;> fin_cases s <;>
          (apply Filter.Germ.coe_eq.mpr; refine Filter.Eventually.of_forall fun _ => ?_;
            simp [cScheduleLiftDerivIter])
      | succ k ih =>
        intro hk r s
        have hstep : ∀ u : Fin 2,
            (M_holo ⟨b.n - (k + 1), by omega⟩ r u : HoloGerm z₀).1 =
            (fun A => cScheduleLiftDeriv A d (b.i₀.val + k)
              (cScheduleLiftIter A d b.i₀.val k (b.zC A)) r u : Filter.Germ (𝓝 z₀) ℂ) := fun u => by
          have hrev : (Fin.rev (⟨b.n - (k + 1), by omega⟩ : Fin b.n)).val = k := by
            simp [Fin.rev]; omega
          have hnat : ((b.i₀.val : ℤ) + (k : ℤ)).natAbs = b.i₀.val + k := by omega
          fin_cases r <;> fin_cases u
          · change (2 + holoGermVar z₀ *
                algebraMap ℂ (HoloGerm z₀) (d.entry (b.i₀.val + (Fin.rev ⟨b.n - (k + 1), by omega⟩).val) : ℂ) *
                holoGermCos (x (Fin.rev ⟨b.n - (k + 1), by omega⟩))).1 = _
            rw [hrev, holoGermCos_mk (b.cPhase_analyticAt _ (Metric.mem_ball_self b.hr))]
            apply Filter.Germ.coe_eq.mpr; refine Filter.Eventually.of_forall fun A => ?_
            simp only [cScheduleLiftDeriv, hnat, SaddleBranch.cPhase, hrev]; rfl
          · apply Filter.Germ.coe_eq.mpr; refine Filter.Eventually.of_forall fun _ => rfl
          · apply Filter.Germ.coe_eq.mpr; refine Filter.Eventually.of_forall fun _ => rfl
          · apply Filter.Germ.coe_eq.mpr; refine Filter.Eventually.of_forall fun _ => rfl
        have hhead : List.ofFn (fun j : Fin (k + 1) => M_holo ⟨b.n - (k + 1) + j.val, by omega⟩) =
            M_holo ⟨b.n - (k + 1), by omega⟩ ::
              List.ofFn (fun j : Fin k => M_holo ⟨b.n - k + j.val, by omega⟩) := by
          rw [List.ofFn_succ]; congr 1
          · congr 1; funext j; congr 1; exact Fin.ext (by simp; omega)
        rw [hhead, List.prod_cons]
        have hmul : (M_holo ⟨b.n - (k + 1), by omega⟩ *
            (List.ofFn fun j : Fin k => M_holo ⟨b.n - k + j.val, by omega⟩).prod) r s =
            M_holo ⟨b.n - (k + 1), by omega⟩ r 0 *
              (List.ofFn fun j : Fin k => M_holo ⟨b.n - k + j.val, by omega⟩).prod 0 s +
            M_holo ⟨b.n - (k + 1), by omega⟩ r 1 *
              (List.ofFn fun j : Fin k => M_holo ⟨b.n - k + j.val, by omega⟩).prod 1 s := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hmul]
        have h0 := ih (by omega) 0 s
        have h1 := ih (by omega) 1 s
        change (M_holo ⟨b.n - (k + 1), by omega⟩ r 0).1 *
            ((List.ofFn fun j : Fin k => M_holo ⟨b.n - k + j.val, by omega⟩).prod 0 s).1 +
          (M_holo ⟨b.n - (k + 1), by omega⟩ r 1).1 *
            ((List.ofFn fun j : Fin k => M_holo ⟨b.n - k + j.val, by omega⟩).prod 1 s).1 = _
        rw [hstep 0, hstep 1, h0, h1]
        apply Filter.Germ.coe_eq.mpr; refine Filter.Eventually.of_forall fun A => ?_
        simp [cScheduleLiftDerivIter, Matrix.mul_apply, Fin.sum_univ_two]
    have hlist_eq : (List.ofFn fun j : Fin b.n => M_holo ⟨b.n - b.n + j.val, by omega⟩) =
        List.ofFn M_holo := by
      congr 1; funext j; congr 1; exact Fin.ext (by simp)
    have h00 := hmat_entry b.n le_rfl 0 0; rw [hlist_eq] at h00
    have h11 := hmat_entry b.n le_rfl 1 1; rw [hlist_eq] at h11
    apply Subtype.ext
    rw [Matrix.trace_fin_two]
    change (b.cTrace : Filter.Germ (𝓝 z₀) ℂ) =
      ((List.ofFn M_holo).prod 0 0).1 + ((List.ofFn M_holo).prod 1 1).1
    rw [h00, h11]
    apply Filter.Germ.coe_eq.mpr; refine Filter.Eventually.of_forall fun A => ?_
    exact Matrix.trace_fin_two _
  rw [h_holo, matListProdF_eq_prod]
  have htr_map : ∀ M : Matrix (Fin 2) (Fin 2) (HoloGerm z₀),
      ι M.trace = (M.map ι).trace := fun M => by
    simp only [Matrix.trace_fin_two, map_add, Matrix.map_apply]
  rw [htr_map, list_prod_map_ringHom, List.map_ofFn]
  congr 3; funext j
  apply Matrix.ext; intro r s
  fin_cases r <;> fin_cases s <;>
    simp [M_holo, C_m, A_m, ι, map_ofNat, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]

/-- Given any `K_AC` and `φ : K_AC →+* F_u⸨X⸩` embedding the cosine germs `C_m j` at order `-1`
with leading coefficients `α j`, the branch trace germ lies in `K_AC` and has exact pole order
`-b.n` with leading coefficient `∏ j, α j`. -/
lemma saddleBranch_trace_germ_mem_and_order {d : SineSchedule} (b : SaddleBranch d)
    {F_u K_AC : IntermediateField ℂ (MeroGerm (b.A₀ : ℂ))} (φ : K_AC →+* F_u⸨X⸩)
    (hC_mem : ∀ j : Fin b.n,
      algebraMap (HoloGerm (b.A₀ : ℂ)) (MeroGerm (b.A₀ : ℂ)) (holoGermVar (b.A₀ : ℂ)) *
        algebraMap ℂ (MeroGerm (b.A₀ : ℂ)) (d.entry (b.i₀.val + j.val) : ℂ) *
        algebraMap (HoloGerm (b.A₀ : ℂ)) (MeroGerm (b.A₀ : ℂ))
          (holoGermCos (mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (Metric.mem_ball_self b.hr))))
        ∈ K_AC)
    (α : Fin b.n → F_u)
    (hα : ∀ j : Fin b.n,
      (∀ m : ℤ, m < -1 → (φ ⟨_, hC_mem j⟩).coeff m = 0) ∧
      (φ ⟨_, hC_mem j⟩).coeff (-1) = α j) :
    let t := algebraMap (HoloGerm (b.A₀ : ℂ)) (MeroGerm (b.A₀ : ℂ))
      (mkHoloGerm b.cTrace (b.cTrace_analyticAt (Metric.mem_ball_self b.hr)))
    ∃ ht : t ∈ K_AC,
      (∀ m : ℤ, m < -(b.n : ℤ) → (φ ⟨t, ht⟩).coeff m = 0) ∧
      (φ ⟨t, ht⟩).coeff (-(b.n : ℤ)) = ∏ j : Fin b.n, α j := by
  let z₀ : ℂ := (b.A₀ : ℂ)
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let t := ι (mkHoloGerm b.cTrace (b.cTrace_analyticAt (Metric.mem_ball_self b.hr)))
  let M_K : Fin b.n → Matrix (Fin 2) (Fin 2) K_AC := fun j =>
    !![2 + ⟨_, hC_mem (Fin.rev j)⟩, -1; 1, 0]
  have ht_eq : t = ((matListProdF (List.ofFn M_K)).trace : MeroGerm z₀) := by
    dsimp only [t, ι, z₀]
    rw [saddleBranch_trace_germ_eq b]
    have htr : ((matListProdF (List.ofFn M_K)).trace : MeroGerm (b.A₀ : ℂ)) =
        ((matListProdF (List.ofFn M_K)).map K_AC.val.toRingHom).trace := by
      simp only [Matrix.trace_fin_two, Matrix.map_apply]; rfl
    rw [htr, matListProdF_map_ringHom, List.map_ofFn]
    congr 3; funext j
    apply Matrix.ext; intro r s
    fin_cases r <;> fin_cases s <;> simp [M_K]
    rfl
  have ht_mem : t ∈ K_AC := ht_eq ▸ (matListProdF (List.ofFn M_K)).trace.2
  refine ⟨ht_mem, ?_⟩
  have hφt : φ ⟨t, ht_mem⟩ =
      (matListProdF (List.ofFn fun j : Fin b.n => stdMatL (φ ⟨_, hC_mem (Fin.rev j)⟩))).trace := by
    have hsub : (⟨t, ht_mem⟩ : K_AC) = (matListProdF (List.ofFn M_K)).trace := Subtype.ext ht_eq
    rw [hsub]
    have htr : φ (matListProdF (List.ofFn M_K)).trace =
        ((matListProdF (List.ofFn M_K)).map φ).trace := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, φ.map_add]; rfl
    rw [htr, matListProdF_map_ringHom, List.map_ofFn]
    congr 3; funext j
    apply Matrix.ext; intro r s
    fin_cases r <;> fin_cases s
    · change φ (2 + ⟨_, hC_mem (Fin.rev j)⟩) = HahnSeries.C 2 + φ ⟨_, hC_mem (Fin.rev j)⟩
      rw [φ.map_add, map_ofNat, show (2 : F_u⸨X⸩) = HahnSeries.C 2 from (map_ofNat HahnSeries.C 2).symm]
    · change φ (-1) = -1; rw [φ.map_neg, φ.map_one]
    · change φ 1 = 1; exact φ.map_one
    · change φ 0 = 0; exact φ.map_zero
  rw [hφt]
  have hord := matListProdF_allMoving_trace_order b.hn
    (fun j => φ ⟨_, hC_mem (Fin.rev j)⟩) (fun j => α (Fin.rev j))
    (fun j => hα (Fin.rev j))
  refine ⟨hord.1, ?_⟩
  rw [hord.2]
  exact Equiv.prod_comp (Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev) α

/-- Variant of `saddleBranch_trace_germ_mem_and_order` at an arbitrary `z₀ = (b.A₀ : ℂ)`. -/
lemma saddleBranch_trace_germ_mem_and_order_at {d : SineSchedule} (b : SaddleBranch d)
    {z₀ : ℂ} (hz₀ : z₀ = (b.A₀ : ℂ))
    {F_u K_AC : IntermediateField ℂ (MeroGerm z₀)} (φ : K_AC →+* F_u⸨X⸩)
    (hC_mem : ∀ j : Fin b.n,
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermVar z₀) *
        algebraMap ℂ (MeroGerm z₀) (d.entry (b.i₀.val + j.val) : ℂ) *
        algebraMap (HoloGerm z₀) (MeroGerm z₀)
          (holoGermCos (mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (hz₀ ▸ Metric.mem_ball_self b.hr))))
        ∈ K_AC)
    (α : Fin b.n → F_u)
    (hα : ∀ j : Fin b.n,
      (∀ m : ℤ, m < -1 → (φ ⟨_, hC_mem j⟩).coeff m = 0) ∧
      (φ ⟨_, hC_mem j⟩).coeff (-1) = α j) :
    let t := algebraMap (HoloGerm z₀) (MeroGerm z₀)
      (mkHoloGerm b.cTrace (b.cTrace_analyticAt (hz₀ ▸ Metric.mem_ball_self b.hr)))
    ∃ ht : t ∈ K_AC,
      (∀ m : ℤ, m < -(b.n : ℤ) → (φ ⟨t, ht⟩).coeff m = 0) ∧
      (φ ⟨t, ht⟩).coeff (-(b.n : ℤ)) = ∏ j : Fin b.n, α j := by
  subst hz₀
  exact saddleBranch_trace_germ_mem_and_order b φ hC_mem α hα

/-- **Non-Constancy of Saddle Branch Trace (`R08` L91, also used for `R24`)**:
For any `SaddleBranch d` with nonzero schedule entries, the trace germ has nonzero derivative. -/
theorem saddleBranch_trace_deriv_ne_zero_germ {d : SineSchedule} (b : SaddleBranch d)
    (hd : ∀ k : ℕ, d.entry k ≠ 0) :
    holoGermDeriv (b.A₀ : ℂ) (mkHoloGerm b.cTrace (b.cTrace_analyticAt (Metric.mem_ball_self b.hr))) ≠ 0 := by
  let z₀ : ℂ := (b.A₀ : ℂ)
  let x : Fin b.n → HoloGerm z₀ :=
    fun j => mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (Metric.mem_ball_self b.hr))
  let d_val : Fin b.n → ℂ := fun j => (d.entry (b.i₀.val + j.val) : ℂ)
  have hd_val : ∀ j : Fin b.n, d_val j ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hd _)
  obtain ⟨F_u, K_AC, φ, hFu_le, _, hC_mem, _, _, hφFu, _, hφC⟩ :=
    singleScale_laurent_of_cyclic_system x d_val hd_val (saddleBranch_holoGerm_rec b)
  choose σ hσ hlt hlead _ using fun j => hφC j (hC_mem j)
  obtain ⟨ht_mem, _, ht_lead⟩ :=
    saddleBranch_trace_germ_mem_and_order b φ hC_mem
      (fun j => (σ j : F_u) * algebraMap ℂ F_u (d_val j))
      (fun j => ⟨hlt j, hlead j⟩)
  intro hder0
  obtain ⟨c, hc⟩ := (holoGermDeriv_eq_zero_iff _).mp hder0
  have ht_const : (⟨algebraMap (HoloGerm z₀) (MeroGerm z₀)
      (mkHoloGerm b.cTrace (b.cTrace_analyticAt (Metric.mem_ball_self b.hr))), ht_mem⟩ : K_AC) =
      ⟨(algebraMap ℂ F_u c : MeroGerm z₀), hFu_le (algebraMap ℂ F_u c).2⟩ := by
    apply Subtype.ext
    change algebraMap (HoloGerm z₀) (MeroGerm z₀)
      (mkHoloGerm b.cTrace (b.cTrace_analyticAt (Metric.mem_ball_self b.hr))) = _
    rw [hc, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]; rfl
  have hbn_pos : 0 < b.n := b.hn
  rw [ht_const, hφFu, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (by omega : -(b.n : ℤ) ≠ 0)] at ht_lead
  have hprod_ne : (∏ j : Fin b.n, (σ j : F_u) * algebraMap ℂ F_u (d_val j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero ?_
      ((map_ne_zero_iff _ (algebraMap ℂ F_u).injective).mpr (hd_val j))
    rcases hσ j with h1 | h1 <;> rw [h1] <;> norm_num
  exact hprod_ne ht_lead.symm

/-- Identity principle from a real neighborhood of `A₀ : ℝ` to a complex neighborhood of `(A₀ : ℂ)`. -/
lemma analyticAt_eventually_zero_of_real_nhds {f : ℂ → ℂ} {A₀ : ℝ}
    (hf : AnalyticAt ℂ f (A₀ : ℂ)) (hreal : ∀ᶠ t : ℝ in 𝓝 A₀, f (t : ℂ) = 0) :
    ∀ᶠ z : ℂ in 𝓝 (A₀ : ℂ), f z = 0 := by
  refine hf.frequently_zero_iff_eventually_zero.mp ?_
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨V, hV_open, hA₀V, hVU⟩ := mem_nhdsWithin.mp hU
  obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV_open (A₀ : ℂ) hA₀V
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hreal
  let r₀ := min (δ / 2) (ε / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  let t := A₀ + r₀
  have ht_ball : (t : ℂ) ∈ Metric.ball (A₀ : ℂ) δ := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show t - A₀ = r₀ by ring, abs_of_pos hr₀_pos]
    linarith [min_le_left (δ / 2) (ε / 2)]
  have ht_ne : (t : ℂ) ≠ (A₀ : ℂ) := fun h => by
    have := Complex.ofReal_injective h; dsimp only [t] at this; linarith
  refine ⟨(t : ℂ), hVU ⟨hδV ht_ball, ht_ne⟩, hε ?_⟩
  rw [Real.dist_eq, show t - A₀ = r₀ by ring, abs_of_pos hr₀_pos]
  linarith [min_le_right (δ / 2) (ε / 2)]

/-- Real-interval non-constancy: `deriv b.rTrace` is not identically zero on `(b.A₀ - b.r, b.A₀ + b.r)`. -/
theorem saddleBranch_rTrace_deriv_not_all_zero {d : SineSchedule} (b : SaddleBranch d)
    (hd : ∀ k : ℕ, d.entry k ≠ 0) :
    ∃ A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r), deriv b.rTrace A ≠ 0 := by
  by_contra hall; push Not at hall
  have hr_diff : ∀ A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r), DifferentiableAt ℝ b.rTrace A := fun A hA => by
    have hball : (A : ℂ) ∈ Metric.ball (b.A₀ : ℂ) b.r := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_lt_iff]
      exact ⟨by linarith [hA.2], by linarith [hA.1]⟩
    have hc := (b.cTrace_analyticAt hball).differentiableAt.restrictScalars ℝ
    refine (Complex.reCLM.differentiableAt.comp A
      (hc.comp A Complex.ofRealCLM.differentiableAt)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hA.1 hA.2] with t ht
    change b.rTrace t = (b.cTrace (t : ℂ)).re; rw [b.cTrace_ofReal ht]; rfl
  have hconst : ∀ A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r), b.rTrace A = b.rTrace b.A₀ := fun A hA => by
    by_contra hne
    rcases lt_or_gt_of_ne (show A ≠ b.A₀ from fun h => hne (by rw [h])) with hlt | hgt
    · obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope b.rTrace hlt
        (fun x hx => (hr_diff x ⟨by linarith [hA.1, hx.1], by linarith [b.hr, hx.2]⟩).continuousAt.continuousWithinAt)
        (fun x hx => (hr_diff x ⟨by linarith [hA.1, hx.1], by linarith [b.hr, hx.2]⟩).differentiableWithinAt)
      rw [hall c ⟨by linarith [hA.1, hc.1], by linarith [b.hr, hc.2]⟩] at hder
      exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hder.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))).symm
    · obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope b.rTrace hgt
        (fun x hx => (hr_diff x ⟨by linarith [b.hr, hx.1], by linarith [hA.2, hx.2]⟩).continuousAt.continuousWithinAt)
        (fun x hx => (hr_diff x ⟨by linarith [b.hr, hx.1], by linarith [hA.2, hx.2]⟩).differentiableWithinAt)
      rw [hall c ⟨by linarith [b.hr, hc.1], by linarith [hA.2, hc.2]⟩] at hder
      exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hder.symm).resolve_right (sub_ne_zero.mpr hgt.ne')))
  have hev : ∀ᶠ z in 𝓝 (b.A₀ : ℂ), b.cTrace z = (b.rTrace b.A₀ : ℂ) := by
    have h0 := analyticAt_eventually_zero_of_real_nhds
      (f := fun z : ℂ => b.cTrace z - (b.rTrace b.A₀ : ℂ))
      ((b.cTrace_analyticAt (Metric.mem_ball_self b.hr)).sub analyticAt_const)
      (by
        filter_upwards [Ioo_mem_nhds (a := b.A₀ - b.r) (b := b.A₀ + b.r)
          (by linarith [b.hr]) (by linarith [b.hr])] with t ht
        rw [b.cTrace_ofReal ht, hconst t ht, sub_self])
    exact h0.mono fun z hz => sub_eq_zero.mp hz
  have hgerm_const : mkHoloGerm b.cTrace (b.cTrace_analyticAt (Metric.mem_ball_self b.hr)) =
      algebraMap ℂ (HoloGerm (b.A₀ : ℂ)) (b.rTrace b.A₀ : ℂ) :=
    Subtype.ext (Filter.Germ.coe_eq.mpr hev)
  exact saddleBranch_trace_deriv_ne_zero_germ b hd
    ((holoGermDeriv_eq_zero_iff _).mpr ⟨(b.rTrace b.A₀ : ℂ), hgerm_const⟩)

/-- **Same-Scale Period Rigidity (`R08` L91)**:
If two `SaddleBranch`es at the same `A₀` satisfy `b₁.cTrace =ᶠ s * b₂.cTrace` (`s ≠ 0`), then `b₁.n = b₂.n`. -/
theorem saddleBranch_same_scale_period_eq {d₁ d₂ : SineSchedule}
    (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂)
    (hd₁ : ∀ k : ℕ, d₁.entry k ≠ 0) (hd₂ : ∀ k : ℕ, d₂.entry k ≠ 0)
    (hA₀ : b₁.A₀ = b₂.A₀) {s : ℂ} (hs : s ≠ 0)
    (heq : b₁.cTrace =ᶠ[𝓝 (b₁.A₀ : ℂ)] fun A => s * b₂.cTrace A) :
    b₁.n = b₂.n := by
  let z₀ : ℂ := (b₁.A₀ : ℂ)
  have hz₂ : z₀ = (b₂.A₀ : ℂ) := congrArg Complex.ofReal hA₀
  let N := b₁.n + b₂.n
  let e : Fin b₁.n ⊕ Fin b₂.n ≃ Fin N := finSumFinEquiv
  let x₁ : Fin b₁.n → HoloGerm z₀ :=
    fun j => mkHoloGerm (b₁.cPhase j) (b₁.cPhase_analyticAt j (Metric.mem_ball_self b₁.hr))
  let x₂ : Fin b₂.n → HoloGerm z₀ :=
    fun j => mkHoloGerm (b₂.cPhase j) (b₂.cPhase_analyticAt j (hz₂ ▸ Metric.mem_ball_self b₂.hr))
  let x : Fin N → HoloGerm z₀ := fun k => Sum.elim x₁ x₂ (e.symm k)
  let d_val : Fin N → ℂ := fun k =>
    Sum.elim (fun j : Fin b₁.n => (d₁.entry (b₁.i₀.val + j.val) : ℂ))
      (fun j : Fin b₂.n => (d₂.entry (b₂.i₀.val + j.val) : ℂ)) (e.symm k)
  have hd_val : ∀ k : Fin N, d_val k ≠ 0 := fun k => by
    dsimp only [d_val]
    cases e.symm k with
    | inl j => exact Complex.ofReal_ne_zero.mpr (hd₁ _)
    | inr j => exact Complex.ofReal_ne_zero.mpr (hd₂ _)
  have hrec₂ : ∀ j : Fin b₂.n, ∃ (w : Fin b₂.n → ℤ) (c : ℂ),
      holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d₂.entry (b₂.i₀.val + j.val) : ℂ) * holoGermSin (x₂ j) =
        (∑ j' : Fin b₂.n, w j' • x₂ j') + algebraMap ℂ (HoloGerm z₀) c := by
    have haux : ∀ (z : ℂ) (hz : z = (b₂.A₀ : ℂ)), ∀ j : Fin b₂.n, ∃ (w : Fin b₂.n → ℤ) (c : ℂ),
        holoGermVar z * algebraMap ℂ (HoloGerm z) (d₂.entry (b₂.i₀.val + j.val) : ℂ) *
          holoGermSin (mkHoloGerm (b₂.cPhase j) (b₂.cPhase_analyticAt j (hz ▸ Metric.mem_ball_self b₂.hr))) =
        (∑ j' : Fin b₂.n, w j' • mkHoloGerm (b₂.cPhase j')
          (b₂.cPhase_analyticAt j' (hz ▸ Metric.mem_ball_self b₂.hr))) + algebraMap ℂ (HoloGerm z) c := by
      rintro _ rfl; exact saddleBranch_holoGerm_rec b₂
    exact haux z₀ hz₂
  have hrec : ∀ k : Fin N, ∃ (w : Fin N → ℤ) (c : ℂ),
      holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d_val k) * holoGermSin (x k) =
        (∑ l : Fin N, w l • x l) + algebraMap ℂ (HoloGerm z₀) c := fun k => by
    cases hk : e.symm k with
    | inl j =>
      obtain ⟨w₁, c₁, hw₁⟩ := saddleBranch_holoGerm_rec b₁ j
      refine ⟨fun l => match e.symm l with | Sum.inl j' => w₁ j' | Sum.inr _ => 0, c₁, ?_⟩
      have hsum : ∑ l : Fin N, (match e.symm l with | Sum.inl j' => w₁ j' | Sum.inr _ => 0) • x l =
          ∑ j' : Fin b₁.n, w₁ j' • x₁ j' := by
        rw [← Equiv.sum_comp e]
        simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, zero_smul, Finset.sum_const_zero,
          add_zero, x, Sum.elim_inl]
      rw [hsum]; dsimp only [x, d_val]; rw [hk]; exact hw₁
    | inr j =>
      obtain ⟨w₂, c₂, hw₂⟩ := hrec₂ j
      refine ⟨fun l => match e.symm l with | Sum.inl _ => 0 | Sum.inr j' => w₂ j', c₂, ?_⟩
      have hsum : ∑ l : Fin N, (match e.symm l with | Sum.inl _ => 0 | Sum.inr j' => w₂ j') • x l =
          ∑ j' : Fin b₂.n, w₂ j' • x₂ j' := by
        rw [← Equiv.sum_comp e]
        simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, zero_smul, Finset.sum_const_zero,
          zero_add, x, Sum.elim_inr]
      rw [hsum]; dsimp only [x, d_val]; rw [hk]; exact hw₂
  obtain ⟨F_u, K_AC, φ, hFu_le, _, hC_mem, _, _, hφFu, _, hφC⟩ :=
    singleScale_laurent_of_cyclic_system x d_val hd_val hrec
  choose σ hσ hlt hlead _ using fun k => hφC k (hC_mem k)
  have hC₁ : ∀ j : Fin b₁.n,
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermVar z₀) *
        algebraMap ℂ (MeroGerm z₀) (d₁.entry (b₁.i₀.val + j.val) : ℂ) *
        algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermCos (x₁ j)) ∈ K_AC := fun j => by
    have h := hC_mem (e (Sum.inl j))
    dsimp only [x, d_val] at h; rw [Equiv.symm_apply_apply] at h; exact h
  have hC₂ : ∀ j : Fin b₂.n,
      algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermVar z₀) *
        algebraMap ℂ (MeroGerm z₀) (d₂.entry (b₂.i₀.val + j.val) : ℂ) *
        algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoGermCos (x₂ j)) ∈ K_AC := fun j => by
    have h := hC_mem (e (Sum.inr j))
    dsimp only [x, d_val] at h; rw [Equiv.symm_apply_apply] at h; exact h
  have hφC₁ : ∀ j : Fin b₁.n,
      (∀ m : ℤ, m < -1 → (φ ⟨_, hC₁ j⟩).coeff m = 0) ∧
      (φ ⟨_, hC₁ j⟩).coeff (-1) =
        (σ (e (Sum.inl j)) : F_u) * algebraMap ℂ F_u (d₁.entry (b₁.i₀.val + j.val) : ℂ) := fun j => by
    have hsub : (⟨_, hC₁ j⟩ : K_AC) = ⟨_, hC_mem (e (Sum.inl j))⟩ := by
      apply Subtype.ext; dsimp only [x, d_val]; rw [Equiv.symm_apply_apply]; rfl
    rw [hsub]; refine ⟨hlt (e (Sum.inl j)), (hlead (e (Sum.inl j))).trans ?_⟩
    congr 2; dsimp only [d_val]; rw [Equiv.symm_apply_apply]; rfl
  have hφC₂ : ∀ j : Fin b₂.n,
      (∀ m : ℤ, m < -1 → (φ ⟨_, hC₂ j⟩).coeff m = 0) ∧
      (φ ⟨_, hC₂ j⟩).coeff (-1) =
        (σ (e (Sum.inr j)) : F_u) * algebraMap ℂ F_u (d₂.entry (b₂.i₀.val + j.val) : ℂ) := fun j => by
    have hsub : (⟨_, hC₂ j⟩ : K_AC) = ⟨_, hC_mem (e (Sum.inr j))⟩ := by
      apply Subtype.ext; dsimp only [x, d_val]; rw [Equiv.symm_apply_apply]; rfl
    rw [hsub]; refine ⟨hlt (e (Sum.inr j)), (hlead (e (Sum.inr j))).trans ?_⟩
    congr 2; dsimp only [d_val]; rw [Equiv.symm_apply_apply]; rfl
  obtain ⟨ht₁_mem, ht₁_lt, ht₁_lead⟩ :=
    saddleBranch_trace_germ_mem_and_order b₁ φ hC₁ _ hφC₁
  obtain ⟨ht₂_mem, ht₂_lt, ht₂_lead⟩ :=
    saddleBranch_trace_germ_mem_and_order_at b₂ hz₂ φ hC₂ _ hφC₂
  have ht₁_lead_ne : (φ ⟨_, ht₁_mem⟩).coeff (-(b₁.n : ℤ)) ≠ 0 := by
    rw [ht₁_lead]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero ?_
      ((map_ne_zero_iff _ (algebraMap ℂ F_u).injective).mpr (Complex.ofReal_ne_zero.mpr (hd₁ _)))
    rcases hσ (e (Sum.inl j)) with h1 | h1 <;> rw [h1] <;> norm_num
  have ht₂_lead_ne : (φ ⟨_, ht₂_mem⟩).coeff (-(b₂.n : ℤ)) ≠ 0 := by
    rw [ht₂_lead]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero ?_
      ((map_ne_zero_iff _ (algebraMap ℂ F_u).injective).mpr (Complex.ofReal_ne_zero.mpr (hd₂ _)))
    rcases hσ (e (Sum.inr j)) with h1 | h1 <;> rw [h1] <;> norm_num
  have hgerm_eq : mkHoloGerm b₁.cTrace (b₁.cTrace_analyticAt (Metric.mem_ball_self b₁.hr)) =
      algebraMap ℂ (HoloGerm z₀) s *
        mkHoloGerm b₂.cTrace (b₂.cTrace_analyticAt (hz₂ ▸ Metric.mem_ball_self b₂.hr)) := by
    apply Subtype.ext; exact Filter.Germ.coe_eq.mpr heq
  have hφ_eq : φ ⟨_, ht₁_mem⟩ = HahnSeries.C (algebraMap ℂ F_u s) * φ ⟨_, ht₂_mem⟩ := by
    have hK_eq : (⟨_, ht₁_mem⟩ : K_AC) =
        ⟨(algebraMap ℂ F_u s : MeroGerm z₀), hFu_le (algebraMap ℂ F_u s).2⟩ * ⟨_, ht₂_mem⟩ := by
      apply Subtype.ext
      change algebraMap (HoloGerm z₀) (MeroGerm z₀)
        (mkHoloGerm b₁.cTrace (b₁.cTrace_analyticAt (Metric.mem_ball_self b₁.hr))) = _
      rw [hgerm_eq, map_mul, ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]; rfl
    rw [hK_eq, map_mul, hφFu]
  have hs_Fu : algebraMap ℂ F_u s ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ F_u).injective).mpr hs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_n | hgt_n
  · have h0 : (φ ⟨_, ht₁_mem⟩).coeff (-(b₂.n : ℤ)) = 0 := ht₁_lt (-(b₂.n : ℤ)) (by omega)
    rw [hφ_eq, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] at h0
    exact ht₂_lead_ne ((mul_eq_zero.mp h0).resolve_left hs_Fu)
  · have h0 : (φ ⟨_, ht₂_mem⟩).coeff (-(b₁.n : ℤ)) = 0 := ht₂_lt (-(b₁.n : ℤ)) (by omega)
    have h1 := ht₁_lead_ne
    rw [hφ_eq, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, h0, mul_zero] at h1
    exact h1 rfl

/-- Real-interval version of `saddleBranch_same_scale_period_eq`. -/
theorem saddleBranch_same_scale_period_eq_of_real {d₁ d₂ : SineSchedule}
    (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂)
    (hd₁ : ∀ k : ℕ, d₁.entry k ≠ 0) (hd₂ : ∀ k : ℕ, d₂.entry k ≠ 0)
    (hA₀ : b₁.A₀ = b₂.A₀) {s : ℝ} (hs : s ≠ 0)
    (heq : b₁.rTrace =ᶠ[𝓝 b₁.A₀] fun A => s * b₂.rTrace A) :
    b₁.n = b₂.n := by
  have hev : b₁.cTrace =ᶠ[𝓝 (b₁.A₀ : ℂ)] fun z => (s : ℂ) * b₂.cTrace z := by
    have h0 := analyticAt_eventually_zero_of_real_nhds
      (f := fun z : ℂ => b₁.cTrace z - (s : ℂ) * b₂.cTrace z)
      ((b₁.cTrace_analyticAt (Metric.mem_ball_self b₁.hr)).sub
        (analyticAt_const.mul (b₂.cTrace_analyticAt (by rw [← hA₀]; exact Metric.mem_ball_self b₂.hr))))
      (by
        filter_upwards [heq,
          Ioo_mem_nhds (a := b₁.A₀ - b₁.r) (b := b₁.A₀ + b₁.r) (by linarith [b₁.hr]) (by linarith [b₁.hr]),
          Ioo_mem_nhds (a := b₂.A₀ - b₂.r) (b := b₂.A₀ + b₂.r) (by rw [hA₀]; linarith [b₂.hr])
            (by rw [hA₀]; linarith [b₂.hr])] with t ht ht1 ht2
        rw [b₁.cTrace_ofReal ht1, b₂.cTrace_ofReal ht2, ht, Complex.ofReal_mul, sub_self])
    exact h0.mono fun z hz => sub_eq_zero.mp hz
  exact saddleBranch_same_scale_period_eq b₁ b₂ hd₁ hd₂ hA₀ (Complex.ofReal_ne_zero.mpr hs) hev

end BranchTraceOrder

end SmallParameterStandardMap.Rigidity.R08
