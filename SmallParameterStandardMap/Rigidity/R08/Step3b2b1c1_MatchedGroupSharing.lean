module

public import SmallParameterStandardMap.Rigidity.R08.Step3b2b1b_ActiveGroups

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3b2b1c1, `≤ 600` lines): Matched-Pair CRS & Group Sharing

1. **Reverse-order trace identity** (`matListProdF_ofFn_rev_trace_eq`): relates `Fin.rev`-ordered
   Jacobian products to forward-ordered modified traces via conjugation by `diag(1, -1)`.
2. **Pullback at a named target point** (`holoGermCompAt`, `meroGermCompAt`): clean wrappers
   around `holoGermComp` / `meroGermComp` avoiding dependent-cast friction.
3. **Matched-pair `CyclicRelativeSystem`** (`matchedPairCRS`): packages a trace-matched pair of
   holomorphic saddle branches `(b₁, b₂ ∘ φ)` into a `CyclicRelativeSystem (b₁.A₀ : ℂ)`.
4. **Group Sharing (`R08` L95)** (`group_sharing_of_matched_branches`): every active group
   meeting the source block `b₁` also meets the target block `b₂`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Algebra IntermediateField Filter Set
open scoped BigOperators Topology Matrix

section ReverseTrace

private def flipJ (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]

private lemma flipJ_sq (R : Type*) [Ring R] : flipJ R * flipJ R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flipJ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma flipJ_conj_std {R : Type*} [Ring R] (c : R) :
    flipJ R * (!![2 + c, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R)ᵀ * flipJ R =
      !![2 + c, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [flipJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Function.swap, Matrix.vecHead, Matrix.vecTail]

private lemma flipJ_conj_rankOne (R : Type*) [Ring R] :
    flipJ R * (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)ᵀ * flipJ R = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [flipJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Function.swap, Matrix.vecHead, Matrix.vecTail]

private lemma matListProdF_rev_conj {R : Type*} [Field R] (L : List (Matrix (Fin 2) (Fin 2) R))
    (hL : ∀ M ∈ L, flipJ R * Mᵀ * flipJ R = M) :
    flipJ R * (matListProdF L)ᵀ * flipJ R = matListProdF L.reverse := by
  induction L with
  | nil => simp [matListProdF, flipJ_sq]
  | cons M L ih =>
    have hM := hL M (List.mem_cons_self ..)
    have hIH := ih fun N hN => hL N (List.mem_cons_of_mem _ hN)
    rw [matListProdF_eq_prod, matListProdF_eq_prod, List.prod_cons, List.reverse_cons,
      List.prod_append, List.prod_singleton, ← matListProdF_eq_prod, ← matListProdF_eq_prod,
      Matrix.transpose_mul, ← hIH]
    calc flipJ R * ((matListProdF L)ᵀ * Mᵀ) * flipJ R
        = (flipJ R * (matListProdF L)ᵀ * 1) * (Mᵀ * flipJ R) := by simp [Matrix.mul_assoc]
      _ = (flipJ R * (matListProdF L)ᵀ * (flipJ R * flipJ R)) * (Mᵀ * flipJ R) := by rw [flipJ_sq]
      _ = flipJ R * (matListProdF L)ᵀ * flipJ R * (flipJ R * Mᵀ * flipJ R) := by
            simp [Matrix.mul_assoc]
      _ = flipJ R * (matListProdF L)ᵀ * flipJ R * M := by rw [hM]

lemma matListProdF_ofFn_rev_trace_eq {R : Type*} [Field R] {n : ℕ}
    (keep : Fin n → Bool) (c : Fin n → R) :
    (matListProdF (List.ofFn fun j : Fin n =>
      if keep (Fin.rev j) then !![2 + c (Fin.rev j), -1; 1, 0] else !![1, 0; 0, 0])).trace =
    (matListProdF (List.ofFn fun j : Fin n =>
      if keep j then !![2 + c j, -1; 1, 0] else !![1, 0; 0, 0])).trace := by
  let f : Fin n → Matrix (Fin 2) (Fin 2) R := fun j =>
    if keep j then !![2 + c j, -1; 1, 0] else !![1, 0; 0, 0]
  have hrev : (List.ofFn fun j : Fin n => f (Fin.rev j)) = (List.ofFn f).reverse := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1; apply Fin.ext; simp only [Fin.val_rev]; simp only [List.length_ofFn] at hi₁; omega
  rw [show (List.ofFn fun j : Fin n =>
      if keep (Fin.rev j) then !![2 + c (Fin.rev j), -1; 1, 0] else !![1, 0; 0, 0]) =
      (List.ofFn f).reverse from hrev]
  have hconj := matListProdF_rev_conj (List.ofFn f) fun M hM => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hM
    dsimp only [f]
    split
    · exact flipJ_conj_std _
    · exact flipJ_conj_rankOne _
  rw [← hconj, Matrix.trace_mul_cycle, flipJ_sq, Matrix.one_mul, Matrix.trace_transpose]

lemma matListProdF_std_map' {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) {n : ℕ}
    (c : Fin n → F₁) :
    φ (matListProdF (List.ofFn fun j : Fin n => !![2 + c j, -1; 1, 0])).trace =
      (matListProdF (List.ofFn fun j : Fin n => !![2 + φ (c j), -1; 1, 0])).trace := by
  simpa using matListProdF_modMask_map φ (fun _ : Fin n => true) c

end ReverseTrace

section PullbackHelpers

/-- Pullback `HoloGerm z₂ →+* HoloGerm z₁` along `φ` satisfying `φ z₁ = z₂`. -/
def holoGermCompAt {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁) (hval : φ z₁ = z₂) :
    HoloGerm z₂ →+* HoloGerm z₁ :=
  hval ▸ holoGermComp hφ

lemma holoGermCompAt_mk {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁) (hval : φ z₁ = z₂)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₂) :
    holoGermCompAt hφ hval (mkHoloGerm f hf) = mkHoloGerm (fun z => f (φ z)) ((hval ▸ hf).comp hφ) := by
  subst hval; rfl
lemma holoGermCompAt_algebraMap {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁) (hval : φ z₁ = z₂)
    (c : ℂ) : holoGermCompAt hφ hval (algebraMap ℂ (HoloGerm z₂) c) = algebraMap ℂ (HoloGerm z₁) c := by
  subst hval; rfl
lemma holoGermCompAt_var {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁) (hval : φ z₁ = z₂) :
    holoGermCompAt hφ hval (holoGermVar z₂) = mkHoloGerm φ hφ := by subst hval; rfl
lemma holoGermCompAt_eval {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁) (hval : φ z₁ = z₂)
    (g : HoloGerm z₂) : evalHoloGerm z₁ (holoGermCompAt hφ hval g) = evalHoloGerm z₂ g := by
  subst hval; exact holoGermComp_eval hφ g
lemma holoGermCompAt_sin {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁) (hval : φ z₁ = z₂)
    (g : HoloGerm z₂) : holoGermCompAt hφ hval (holoGermSin g) = holoGermSin (holoGermCompAt hφ hval g) := by
  subst hval; exact holoGermComp_sin hφ g
lemma holoGermCompAt_cos {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁) (hval : φ z₁ = z₂)
    (g : HoloGerm z₂) : holoGermCompAt hφ hval (holoGermCos g) = holoGermCos (holoGermCompAt hφ hval g) := by
  subst hval; exact holoGermComp_cos hφ g
/-- Pullback field embedding `MeroGerm z₂ →+* MeroGerm z₁` along `φ` satisfying `φ z₁ = z₂`. -/
def meroGermCompAt {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁) (hval : φ z₁ = z₂)
    (hdφ : deriv φ z₁ ≠ 0) : MeroGerm z₂ →+* MeroGerm z₁ := hval ▸ meroGermComp hφ hdφ
lemma meroGermCompAt_algebraMap {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁)
    (hval : φ z₁ = z₂) (hdφ : deriv φ z₁ ≠ 0) (g : HoloGerm z₂) :
    meroGermCompAt hφ hval hdφ (algebraMap (HoloGerm z₂) (MeroGerm z₂) g) =
      algebraMap (HoloGerm z₁) (MeroGerm z₁) (holoGermCompAt hφ hval g) := by
  subst hval; exact meroGermComp_algebraMap hφ hdφ g
lemma meroGermCompAt_complex {z₁ z₂ : ℂ} {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₁)
    (hval : φ z₁ = z₂) (hdφ : deriv φ z₁ ≠ 0) (c : ℂ) :
    meroGermCompAt hφ hval hdφ (algebraMap ℂ (MeroGerm z₂) c) = algebraMap ℂ (MeroGerm z₁) c := by
  subst hval; exact meroGermComp_complex hφ hdφ c

end PullbackHelpers

section MatchedPairCRS

/-- Permutation of `Fin (n₁ + n₂)` cycling `Fin n₁` and `Fin n₂` independently. -/
def pairNext {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) : Equiv.Perm (Fin (n₁ + n₂)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (finNext hn₁) (finNext hn₂)).trans finSumFinEquiv)

lemma pairNext_inl {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (i : Fin n₁) :
    pairNext hn₁ hn₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (finNext hn₁ i)) := by
  simp [pairNext]

lemma pairNext_inr {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (j : Fin n₂) :
    pairNext hn₁ hn₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (finNext hn₂ j)) := by
  simp [pairNext]

lemma pairNext_symm_inl {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (i : Fin n₁) :
    (pairNext hn₁ hn₂).symm (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl ((finNext hn₁).symm i)) := by
  simp [pairNext]

lemma pairNext_symm_inr {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (j : Fin n₂) :
    (pairNext hn₁ hn₂).symm (finSumFinEquiv (Sum.inr j)) =
      finSumFinEquiv (Sum.inr ((finNext hn₂).symm j)) := by
  simp [pairNext]

lemma SaddleBranch.hA₀_pos {d : SineSchedule} (b : SaddleBranch d) : 0 < b.A₀ := by
  linarith [b.hA₀_sub, b.hr]

lemma saddleBranch_cyclic_holoGerm {d : SineSchedule} (b : SaddleBranch d) :
    ∃ c_shift : Fin b.n → ℂ,
      let z₀ : ℂ := (b.A₀ : ℂ)
      let x : Fin b.n → HoloGerm z₀ :=
        fun j => mkHoloGerm (b.cPhase j) (b.cPhase_analyticAt j (Metric.mem_ball_self b.hr))
      ∀ j : Fin b.n,
        x (finNext b.hn j) + x ((finNext b.hn).symm j) - (2 : ℤ) • x j +
          algebraMap ℂ (HoloGerm z₀) (c_shift j) =
          (holoGermVar z₀ * algebraMap ℂ (HoloGerm z₀) (d.entry (b.i₀.val + j.val) : ℂ)) *
            holoGermSin (x j) := by
  obtain ⟨c_int, hrec⟩ := b.cPhase_cyclic_recurrence
  refine ⟨fun j => (c_int j : ℂ) * (2 * Real.pi), fun j => ?_⟩
  rw [holoGermSin_mk]
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  filter_upwards [Metric.ball_mem_nhds (b.A₀ : ℂ) b.hr] with A hA
  change b.cPhase (finNext b.hn j) A + b.cPhase ((finNext b.hn).symm j) A -
      (2 : ℤ) • b.cPhase j A + (c_int j : ℂ) * (2 * Real.pi) =
    A * (d.entry (b.i₀.val + j.val) : ℂ) * Complex.sin (b.cPhase j A)
  simp only [zsmul_eq_mul, Int.cast_ofNat]; exact hrec j A hA

lemma saddleBranch_cPhase_real_at_A0 {d : SineSchedule} (b : SaddleBranch d) (j : Fin b.n) :
    b.cPhase j (b.A₀ : ℂ) =
      (((scheduleLiftIter b.A₀ d b.i₀.val j.val (b.zR b.A₀)).1 : ℝ) : ℂ) := by
  have hreal := b.h_real b.A₀ ⟨by linarith [b.hr], by linarith [b.hr]⟩
  have hzC : b.zC (b.A₀ : ℂ) = (((b.zR b.A₀).1 : ℂ), ((b.zR b.A₀).2 : ℂ)) :=
    Prod.ext (Complex.ext rfl (by simp [SaddleBranch.zR, hreal.1]))
      (Complex.ext rfl (by simp [SaddleBranch.zR, hreal.2]))
  simp only [SaddleBranch.cPhase, hzC, cScheduleLiftIter_ofReal]

/-- Construct the `CyclicRelativeSystem (b₁.A₀ : ℂ)` for a matched pair `(b₁, b₂ ∘ φ)`. -/
def matchedPairCRS {d₁ d₂ : SineSchedule} (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂)
    (hd₁ : ∀ k, 0 < d₁.entry k) (hd₂ : ∀ k, 0 < d₂.entry k)
    {φ : ℂ → ℂ} (hφ_an : AnalyticAt ℂ φ (b₁.A₀ : ℂ)) (hφ_val : φ (b₁.A₀ : ℂ) = (b₂.A₀ : ℂ))
    {k : IntermediateField ℂ (MeroGerm (b₁.A₀ : ℂ))}
    (hA_mem : algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermVar (b₁.A₀ : ℂ)) ∈ k)
    (hB_mem : algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (mkHoloGerm φ hφ_an) ∈ k)
    {r : ℕ} (u : Fin r → HoloGerm (b₁.A₀ : ℂ))
    (hu_ind : AlgebraicIndependent k
      (fun l : Fin r => algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (u l)))
    (hEu_alg : ∀ l : Fin r,
      IsAlgebraic (IntermediateField.adjoin k (Set.range fun j : Fin r =>
        algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (u j)))
        (algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermExpI (u l))))
    (P : Fin (b₁.n + b₂.n) → Fin r → ℤ) (x₀ : Fin (b₁.n + b₂.n) → HoloGerm (b₁.A₀ : ℂ))
    (hx₀_mem : ∀ i, algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (x₀ i) ∈ k)
    (hEx₀_mem : ∀ i,
      algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermExpI (x₀ i)) ∈ k)
    (hx_src : ∀ i : Fin b₁.n,
      mkHoloGerm (b₁.cPhase i) (b₁.cPhase_analyticAt i (Metric.mem_ball_self b₁.hr)) =
        (∑ l : Fin r, P (finSumFinEquiv (Sum.inl i)) l • u l) + x₀ (finSumFinEquiv (Sum.inl i)))
    (hx_tgt : ∀ j : Fin b₂.n,
      holoGermCompAt hφ_an hφ_val
        (mkHoloGerm (b₂.cPhase j) (b₂.cPhase_analyticAt j (Metric.mem_ball_self b₂.hr))) =
        (∑ l : Fin r, P (finSumFinEquiv (Sum.inr j)) l • u l) +
          x₀ (finSumFinEquiv (Sum.inr j))) :
    CyclicRelativeSystem (b₁.A₀ : ℂ) := by
  let c₁ := (saddleBranch_cyclic_holoGerm b₁).choose
  have hc₁ := (saddleBranch_cyclic_holoGerm b₁).choose_spec
  let c₂ := (saddleBranch_cyclic_holoGerm b₂).choose
  have hc₂ := (saddleBranch_cyclic_holoGerm b₂).choose_spec
  let x_src : Fin b₁.n → HoloGerm (b₁.A₀ : ℂ) :=
    fun i => mkHoloGerm (b₁.cPhase i) (b₁.cPhase_analyticAt i (Metric.mem_ball_self b₁.hr))
  let x_tgt_raw : Fin b₂.n → HoloGerm (b₂.A₀ : ℂ) :=
    fun j => mkHoloGerm (b₂.cPhase j) (b₂.cPhase_analyticAt j (Metric.mem_ball_self b₂.hr))
  let x_tgt : Fin b₂.n → HoloGerm (b₁.A₀ : ℂ) :=
    fun j => holoGermCompAt hφ_an hφ_val (x_tgt_raw j)
  let x_pair : Fin (b₁.n + b₂.n) → HoloGerm (b₁.A₀ : ℂ) := fun s =>
    match finSumFinEquiv.symm s with | Sum.inl i => x_src i | Sum.inr j => x_tgt j
  let K_holo : Fin (b₁.n + b₂.n) → HoloGerm (b₁.A₀ : ℂ) := fun s =>
    match finSumFinEquiv.symm s with
    | Sum.inl i =>
        holoGermVar (b₁.A₀ : ℂ) * algebraMap ℂ (HoloGerm (b₁.A₀ : ℂ)) (d₁.entry (b₁.i₀.val + i.val) : ℂ)
    | Sum.inr j =>
        mkHoloGerm φ hφ_an * algebraMap ℂ (HoloGerm (b₁.A₀ : ℂ)) (d₂.entry (b₂.i₀.val + j.val) : ℂ)
  let K_real : Fin (b₁.n + b₂.n) → ℝ := fun s =>
    match finSumFinEquiv.symm s with
    | Sum.inl i => b₁.A₀ * d₁.entry (b₁.i₀.val + i.val)
    | Sum.inr j => b₂.A₀ * d₂.entry (b₂.i₀.val + j.val)
  let c_shift : Fin (b₁.n + b₂.n) → ℂ := fun s =>
    match finSumFinEquiv.symm s with | Sum.inl i => c₁ i | Sum.inr j => c₂ j
  refine
    { N := b₁.n + b₂.n
      next := pairNext b₁.hn b₂.hn
      x := x_pair
      hx_real := fun s => by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s
        · simp only [x_pair, Equiv.symm_apply_apply]
          change (b₁.cPhase i (b₁.A₀ : ℂ)).im = 0
          rw [saddleBranch_cPhase_real_at_A0 b₁ i, Complex.ofReal_im]
        · simp only [x_pair, Equiv.symm_apply_apply, x_tgt]
          rw [holoGermCompAt_eval]
          change (b₂.cPhase j (b₂.A₀ : ℂ)).im = 0
          rw [saddleBranch_cPhase_real_at_A0 b₂ j, Complex.ofReal_im]
      K_holo := K_holo
      K_real := K_real
      hK_pos := fun s => by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s
        · simp only [K_real, Equiv.symm_apply_apply]; exact mul_pos b₁.hA₀_pos (hd₁ _)
        · simp only [K_real, Equiv.symm_apply_apply]; exact mul_pos b₂.hA₀_pos (hd₂ _)
      hK_eval := fun s => by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s
        · simp only [K_holo, K_real, Equiv.symm_apply_apply, map_mul]
          change (b₁.A₀ : ℂ) * (d₁.entry (b₁.i₀.val + i.val) : ℂ) = _; rw [Complex.ofReal_mul]
        · simp only [K_holo, K_real, Equiv.symm_apply_apply, map_mul]
          change φ (b₁.A₀ : ℂ) * (d₂.entry (b₂.i₀.val + j.val) : ℂ) = _; rw [hφ_val, Complex.ofReal_mul]
      c_shift := c_shift
      hrec := fun s => by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s
        · simp only [x_pair, K_holo, c_shift, pairNext_inl, pairNext_symm_inl, Equiv.symm_apply_apply]
          exact hc₁ i
        · simp only [x_pair, K_holo, c_shift, pairNext_inr, pairNext_symm_inr, Equiv.symm_apply_apply]
          have hpull := congrArg (holoGermCompAt hφ_an hφ_val) (hc₂ j)
          simpa only [x_tgt, map_add, map_sub, map_zsmul, map_mul, holoGermCompAt_algebraMap,
            holoGermCompAt_var, holoGermCompAt_sin] using hpull
      k := k
      hK_mem := fun s => by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s
        · simp only [K_holo, Equiv.symm_apply_apply, map_mul,
            ← IsScalarTower.algebraMap_apply ℂ (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ))]
          exact k.mul_mem hA_mem (k.algebraMap_mem _)
        · simp only [K_holo, Equiv.symm_apply_apply, map_mul,
            ← IsScalarTower.algebraMap_apply ℂ (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ))]
          exact k.mul_mem hB_mem (k.algebraMap_mem _)
      r := r
      u := u
      hu_ind := hu_ind
      hEu_alg := hEu_alg
      P := P
      x₀ := x₀
      hx₀_mem := hx₀_mem
      hEx₀_mem := hEx₀_mem
      hx_decomp := fun s => by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective s
        · simp only [x_pair, Equiv.symm_apply_apply]; exact hx_src i
        · simp only [x_pair, Equiv.symm_apply_apply]; exact hx_tgt j }

end MatchedPairCRS

section GroupSharingMatched

private lemma crs_L_eq_affine {z₀ : ℂ} (S : CyclicRelativeSystem z₀) (s : Fin S.N) :
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    ι (S.K_holo s) * ι (holoGermSin (S.x s)) =
      algebraMap S.k (MeroGerm z₀) (S.Kval s * S.c0Coeff s) +
        ∑ l : Fin S.r, algebraMap S.k (MeroGerm z₀) (S.Kval s * S.aCoeff s l) * ι (S.u l) := by
  intro ι
  have : CharZero (MeroGerm z₀) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (MeroGerm z₀)).injective
  have hK_ne : ι (S.K_holo s) ≠ 0 := fun h0 => S.Kval_ne_zero s (Subtype.ext h0)
  have hrec_m := congrArg ι (S.hrec s)
  rw [map_mul] at hrec_m; rw [← hrec_m]
  rw [S.hx_decomp (S.next s), S.hx_decomp (S.next.symm s), S.hx_decomp s]
  simp only [ι, map_add, map_sub, map_sum, map_zsmul, smul_add, Finset.smul_sum,
    ← IsScalarTower.algebraMap_apply ℂ (HoloGerm z₀) (MeroGerm z₀)]
  have hc0 : algebraMap S.k (MeroGerm z₀) (S.Kval s * S.c0Coeff s) =
      ι (S.x₀ (S.next s)) + ι (S.x₀ (S.next.symm s)) - 2 * ι (S.x₀ s) +
        algebraMap ℂ (MeroGerm z₀) (S.c_shift s) := by
    rw [map_mul]; change ι (S.K_holo s) * ((S.c0Coeff s : S.k) : MeroGerm z₀) = _
    dsimp only [CyclicRelativeSystem.c0Coeff]; rw [S.k.coe_div]
    change ι (S.K_holo s) * (_ / ι (S.K_holo s)) = _; rw [mul_div_cancel₀ _ hK_ne]; rfl
  have ha_sum : ∑ l : Fin S.r, algebraMap S.k (MeroGerm z₀) (S.Kval s * S.aCoeff s l) * ι (S.u l) =
      ∑ l : Fin S.r, (S.P (S.next s) l • ι (S.u l) + S.P (S.next.symm s) l • ι (S.u l) -
        (2 : ℤ) • S.P s l • ι (S.u l)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have hal : algebraMap S.k (MeroGerm z₀) (S.Kval s * S.aCoeff s l) =
        ((cyclicLap S.next (fun j => (S.P j l : ℚ)) s : ℚ) : MeroGerm z₀) := by
      rw [map_mul]; dsimp only [CyclicRelativeSystem.aCoeff]
      change ι (S.K_holo s) * ((_ / S.Kval s : S.k) : MeroGerm z₀) = _
      rw [S.k.coe_div]; change ι (S.K_holo s) * (_ / ι (S.K_holo s)) = _
      rw [mul_div_cancel₀ _ hK_ne]; exact map_ratCast S.k.val _
    rw [hal]; dsimp only [cyclicLap]
    rw [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast,
      Rat.cast_intCast, Rat.cast_intCast]
    simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  rw [hc0, ha_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [zsmul_eq_mul, Int.cast_ofNat]; ring

private lemma group_sharing_core {k M : Type*} [Field k] [DecidableEq k] [Field M] [CharZero k]
    [Algebra k M] {I_k : k} (hI : I_k ^ 2 = -1) {N r n₁ n₂ : ℕ}
    {u : Fin r → M} (hu : AlgebraicIndependent k u) (y : Fin r → k)
    (K_all : Fin N → k) (c0 : Fin N → k) (a : Fin N → Fin r → k) (L_all C_all : Fin N → M)
    (hL_eq : ∀ s, L_all s = algebraMap k M (c0 s) + ∑ l : Fin r, algebraMap k M (a s l) * u l)
    (hC_sq : ∀ s, (C_all s) ^ 2 = (algebraMap k M (K_all s)) ^ 2 - (L_all s) ^ 2)
    (s_src : Fin n₁ → Fin N) (s_tgt : Fin n₂ → Fin N) (δ_src : Fin n₁ → k)
    (hδ_src : ∀ i, ∑ l : Fin r, a (s_src i) l * y l = δ_src i)
    (hδ_tgt : ∀ j, ∑ l : Fin r, a (s_tgt j) l * y l = 0)
    (hC_src_ne : ∀ i, C_all (s_src i) ≠ 0) (hC_tgt_ne : ∀ j, C_all (s_tgt j) ≠ 0)
    (htr_eq : (matListProdF (List.ofFn fun i : Fin n₁ => !![2 + C_all (s_src i), -1; 1, 0])).trace =
      (matListProdF (List.ofFn fun j : Fin n₂ => !![2 + C_all (s_tgt j), -1; 1, 0])).trace)
    (hmov_ex : ∃ i : Fin n₁, δ_src i ≠ 0)
    (hmod_ne : (matListProdF (List.ofFn fun i : Fin n₁ =>
      if δ_src i = 0 then !![2 + C_all (s_src i), -1; 1, 0] else !![1, 0; 0, 0])).trace ≠ 0) :
    False := by
  let F := IntermediateField.adjoin k (Set.range u)
  have hL_F : ∀ s : Fin N, L_all s ∈ F := fun s => by
    rw [hL_eq s]
    exact F.add_mem (F.algebraMap_mem _) (F.sum_mem fun l _ =>
      F.mul_mem (F.algebraMap_mem _) (IntermediateField.subset_adjoin k _ ⟨l, rfl⟩))
  let S_alg : Set M := Set.range C_all
  let L_alg := IntermediateField.adjoin F S_alg
  have : CharZero L_alg := charZero_of_injective_algebraMap (algebraMap k L_alg).injective
  have hS_alg : ∀ w ∈ S_alg, IsAlgebraic F w := by
    rintro _ ⟨s, rfl⟩
    let rhs : F := algebraMap k F (K_all s) ^ 2 - ⟨L_all s, hL_F s⟩ ^ 2
    refine ⟨Polynomial.X ^ 2 - Polynomial.C rhs, fun h0 => by
      simpa [Polynomial.coeff_C] using congrArg (fun q : Polynomial F => q.coeff 2) h0, ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change C_all s ^ 2 - ((algebraMap k M (K_all s)) ^ 2 - L_all s ^ 2) = 0
    rw [hC_sq s, sub_self]
  obtain ⟨D_L, hD_u⟩ := exists_dirDeriv_adjoin_alg hu y S_alg hS_alg
  have hL_mem : ∀ s : Fin N, L_all s ∈ L_alg := fun s => L_alg.algebraMap_mem ⟨L_all s, hL_F s⟩
  have hC_mem : ∀ s : Fin N, C_all s ∈ L_alg := fun s => IntermediateField.subset_adjoin F S_alg ⟨s, rfl⟩
  let uL : Fin r → L_alg := fun l => algebraMap F L_alg ⟨u l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩
  have hD_L : ∀ s : Fin N, D_L ⟨L_all s, hL_mem s⟩ = algebraMap k L_alg (∑ l : Fin r, a s l * y l) :=
    fun s => by
      have hEq : (⟨L_all s, hL_mem s⟩ : L_alg) =
          algebraMap k L_alg (c0 s) + ∑ l : Fin r, algebraMap k L_alg (a s l) * uL l := by
        apply Subtype.ext
        change L_all s = L_alg.val (algebraMap k L_alg (c0 s) + ∑ l : Fin r, algebraMap k L_alg (a s l) * uL l)
        rw [map_add, map_sum, hL_eq s]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => by rw [map_mul]; rfl)
      rw [hEq, map_add, D_L.map_algebraMap, zero_add, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [← Algebra.smul_def, D_L.map_smul, hD_u l, Algebra.smul_def, map_mul]
  have htr_L : (matListProdF (List.ofFn fun i : Fin n₁ =>
      !![2 + (⟨C_all (s_src i), hC_mem _⟩ : L_alg), -1; 1, 0])).trace =
      (matListProdF (List.ofFn fun j : Fin n₂ =>
      !![2 + (⟨C_all (s_tgt j), hC_mem _⟩ : L_alg), -1; 1, 0])).trace := by
    apply Subtype.ext
    show L_alg.val.toRingHom (matListProdF (List.ofFn fun i : Fin n₁ =>
        !![2 + (⟨C_all (s_src i), hC_mem _⟩ : L_alg), -1; 1, 0])).trace =
      L_alg.val.toRingHom (matListProdF (List.ofFn fun j : Fin n₂ =>
        !![2 + (⟨C_all (s_tgt j), hC_mem _⟩ : L_alg), -1; 1, 0])).trace
    rw [matListProdF_std_map' L_alg.val.toRingHom, matListProdF_std_map' L_alg.val.toRingHom]
    exact htr_eq
  have hmod_L : (matListProdF (List.ofFn fun i : Fin n₁ =>
      if δ_src i = 0 then !![2 + (⟨C_all (s_src i), hC_mem _⟩ : L_alg), -1; 1, 0]
      else !![1, 0; 0, 0])).trace ≠ 0 := fun h0 => by
    have hv := congrArg L_alg.val.toRingHom h0; rw [map_zero] at hv
    let keep : Fin n₁ → Bool := fun i => decide (δ_src i = 0)
    have hc : (List.ofFn fun i : Fin n₁ =>
        if δ_src i = 0 then !![2 + (⟨C_all (s_src i), hC_mem _⟩ : L_alg), -1; 1, 0] else !![1, 0; 0, 0]) =
        List.ofFn fun i : Fin n₁ =>
          if keep i then !![2 + (⟨C_all (s_src i), hC_mem _⟩ : L_alg), -1; 1, 0] else !![1, 0; 0, 0] := by
      congr 1; funext i; simp only [keep, decide_eq_true_eq]
    rw [hc, matListProdF_modMask_map L_alg.val.toRingHom keep] at hv
    change (matListProdF (List.ofFn fun i : Fin n₁ =>
      if keep i then !![2 + C_all (s_src i), -1; 1, 0] else !![1, 0; 0, 0])).trace = 0 at hv
    exact hmod_ne (by simpa only [keep, decide_eq_true_eq] using hv)
  exact group_sharing_of_trace_eq hI D_L
    (fun i => K_all (s_src i)) (fun i => ⟨L_all (s_src i), hL_mem _⟩)
    (fun i => ⟨C_all (s_src i), hC_mem _⟩) δ_src
    (fun i h0 => hC_src_ne i (congrArg Subtype.val h0))
    (fun i => Subtype.ext (hC_sq (s_src i)))
    (fun i => by rw [hD_L (s_src i), hδ_src i])
    (fun j => K_all (s_tgt j)) (fun j => ⟨L_all (s_tgt j), hL_mem _⟩)
    (fun j => ⟨C_all (s_tgt j), hC_mem _⟩)
    (fun j h0 => hC_tgt_ne j (congrArg Subtype.val h0))
    (fun j => Subtype.ext (hC_sq (s_tgt j)))
    (fun j => by rw [hD_L (s_tgt j), hδ_tgt j, map_zero])
    htr_L hmov_ex hmod_L

/-- **Group Sharing Theorem (`R08` L95)** for a matched pair `(b₁, b₂ ∘ φ)`:
every active group meeting the source block `b₁` also meets the target block `b₂`. -/
theorem group_sharing_of_matched_branches {d₁ d₂ : SineSchedule}
    (b₁ : SaddleBranch d₁) (b₂ : SaddleBranch d₂)
    (hd₁ : ∀ k, 0 < d₁.entry k) (hd₂ : ∀ k, 0 < d₂.entry k)
    {φ : ℂ → ℂ} (hφ_an : AnalyticAt ℂ φ (b₁.A₀ : ℂ)) (hφ_val : φ (b₁.A₀ : ℂ) = (b₂.A₀ : ℂ))
    (hdφ : deriv φ (b₁.A₀ : ℂ) ≠ 0)
    (hφ_tr : (fun z => b₂.cTrace (φ z)) =ᶠ[𝓝 (b₁.A₀ : ℂ)] b₁.cTrace)
    {k : IntermediateField ℂ (MeroGerm (b₁.A₀ : ℂ))}
    (hA_mem : algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermVar (b₁.A₀ : ℂ)) ∈ k)
    (hB_mem : algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (mkHoloGerm φ hφ_an) ∈ k)
    {r : ℕ} (u : Fin r → HoloGerm (b₁.A₀ : ℂ))
    (hu_ind : AlgebraicIndependent k
      (fun l : Fin r => algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (u l)))
    (hEu_alg : ∀ l : Fin r,
      IsAlgebraic (IntermediateField.adjoin k (Set.range fun j : Fin r =>
        algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (u j)))
        (algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermExpI (u l))))
    (P : Fin (b₁.n + b₂.n) → Fin r → ℤ) (x₀ : Fin (b₁.n + b₂.n) → HoloGerm (b₁.A₀ : ℂ))
    (hx₀_mem : ∀ i, algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (x₀ i) ∈ k)
    (hEx₀_mem : ∀ i,
      algebraMap (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ)) (holoGermExpI (x₀ i)) ∈ k)
    (hx_src : ∀ i : Fin b₁.n,
      mkHoloGerm (b₁.cPhase i) (b₁.cPhase_analyticAt i (Metric.mem_ball_self b₁.hr)) =
        (∑ l : Fin r, P (finSumFinEquiv (Sum.inl i)) l • u l) + x₀ (finSumFinEquiv (Sum.inl i)))
    (hx_tgt : ∀ j : Fin b₂.n,
      holoGermCompAt hφ_an hφ_val
        (mkHoloGerm (b₂.cPhase j) (b₂.cPhase_analyticAt j (Metric.mem_ball_self b₂.hr))) =
        (∑ l : Fin r, P (finSumFinEquiv (Sum.inr j)) l • u l) +
          x₀ (finSumFinEquiv (Sum.inr j)))
    (AG : ActiveGroupData (matchedPairCRS b₁ b₂ hd₁ hd₂ hφ_an hφ_val hA_mem hB_mem
      u hu_ind hEu_alg P x₀ hx₀_mem hEx₀_mem hx_src hx_tgt))
    {j₀ : Fin AG.g} (hsrc_hit : ∃ i : Fin b₁.n, AG.grp (finSumFinEquiv (Sum.inl i)) = some j₀) :
    ∃ j : Fin b₂.n, AG.grp (finSumFinEquiv (Sum.inr j)) = some j₀ := by
  classical
  let S := matchedPairCRS b₁ b₂ hd₁ hd₂ hφ_an hφ_val hA_mem hB_mem
    u hu_ind hEu_alg P x₀ hx₀_mem hEx₀_mem hx_src hx_tgt
  by_contra htgt_miss; push Not at htgt_miss
  let z₀ : ℂ := (b₁.A₀ : ℂ)
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have : CharZero S.k := charZero_of_injective_algebraMap (algebraMap ℂ S.k).injective
  obtain ⟨y, hy⟩ := AG.he_mem j₀
  let C_all : Fin S.N → MeroGerm z₀ := fun s => ι (S.K_holo s) * ι (holoGermCos (S.x s))
  let L_all : Fin S.N → MeroGerm z₀ := fun s => ι (S.K_holo s) * ι (holoGermSin (S.x s))
  let e_vec : Fin S.N → ℚ := fun s => if AG.grp s = some j₀ then (AG.ε s : ℚ) else 0
  have he_eq : (fun s => ∑ l : Fin S.r, (S.P s l : ℚ) * y l) = e_vec :=
    funext fun s => by dsimp only [e_vec]; split_ifs with h <;> simpa [h] using (hy s).symm
  have hsum_lap : ∀ s : Fin S.N,
      ∑ l : Fin S.r, (S.Kval s * S.aCoeff s l) * (y l : S.k) = ((cyclicLap S.next e_vec s : ℚ) : S.k) :=
    fun s => by
      have hlap : cyclicLap S.next e_vec s = ∑ l : Fin S.r, cyclicLap S.next (fun i => (S.P i l : ℚ)) s * y l := by
        rw [← he_eq]; dsimp only [cyclicLap]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hlap, Rat.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Rat.cast_mul]; congr 1; dsimp only [CyclicRelativeSystem.aCoeff]
      exact mul_div_cancel₀ _ (S.Kval_ne_zero s)
  have hC_sq_all : ∀ s : Fin S.N, C_all s ^ 2 = (algebraMap S.k (MeroGerm z₀) (S.Kval s)) ^ 2 - L_all s ^ 2 :=
    fun s => by
      have hpy : (ι (holoGermSin (S.x s))) ^ 2 + (ι (holoGermCos (S.x s))) ^ 2 = 1 := by
        rw [← map_pow, ← map_pow, ← map_add, holoGermSin_sq_add_cos_sq, map_one]
      change C_all s ^ 2 = (ι (S.K_holo s)) ^ 2 - L_all s ^ 2
      dsimp only [C_all, L_all]; linear_combination (ι (S.K_holo s)) ^ 2 * hpy
  have hb₁_nz := saddleBranch_cos_and_modified_trace_ne_zero b₁ (fun k => (hd₁ k).ne')
  have hb₂_nz := saddleBranch_cos_and_modified_trace_ne_zero b₂ (fun k => (hd₂ k).ne')
  have hC_src_eq : ∀ i : Fin b₁.n, C_all (finSumFinEquiv (Sum.inl i)) =
      ι (holoGermVar z₀) * algebraMap ℂ (MeroGerm z₀) (d₁.entry (b₁.i₀.val + i.val) : ℂ) *
        ι (holoGermCos (mkHoloGerm (b₁.cPhase i) (b₁.cPhase_analyticAt i (Metric.mem_ball_self b₁.hr)))) :=
    fun i => by
      simp only [C_all, S, matchedPairCRS, Equiv.symm_apply_apply, map_mul, ι, z₀,
        ← IsScalarTower.algebraMap_apply ℂ (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ))]
  have hC_tgt_eq : ∀ j : Fin b₂.n, C_all (finSumFinEquiv (Sum.inr j)) =
      meroGermCompAt hφ_an hφ_val hdφ
        (algebraMap (HoloGerm (b₂.A₀ : ℂ)) (MeroGerm (b₂.A₀ : ℂ)) (holoGermVar (b₂.A₀ : ℂ)) *
          algebraMap ℂ (MeroGerm (b₂.A₀ : ℂ)) (d₂.entry (b₂.i₀.val + j.val) : ℂ) *
          algebraMap (HoloGerm (b₂.A₀ : ℂ)) (MeroGerm (b₂.A₀ : ℂ))
            (holoGermCos (mkHoloGerm (b₂.cPhase j) (b₂.cPhase_analyticAt j (Metric.mem_ball_self b₂.hr))))) :=
    fun j => by
      simp only [C_all, S, matchedPairCRS, Equiv.symm_apply_apply, map_mul, meroGermCompAt_algebraMap,
        meroGermCompAt_complex, holoGermCompAt_var, holoGermCompAt_cos, ι, z₀,
        ← IsScalarTower.algebraMap_apply ℂ (HoloGerm (b₁.A₀ : ℂ)) (MeroGerm (b₁.A₀ : ℂ))]
  let s_src : Fin b₁.n → Fin S.N := fun i => finSumFinEquiv (Sum.inl (Fin.rev i))
  let s_tgt : Fin b₂.n → Fin S.N := fun j => finSumFinEquiv (Sum.inr (Fin.rev j))
  let δ_src : Fin b₁.n → S.k := fun i => ((cyclicLap S.next e_vec (s_src i) : ℚ) : S.k)
  have hδ_tgt : ∀ j : Fin b₂.n, ∑ l : Fin S.r, (S.Kval (s_tgt j) * S.aCoeff (s_tgt j) l) * (y l : S.k) = 0 :=
    fun j => by
      rw [hsum_lap (s_tgt j)]
      have hlap0 : cyclicLap S.next e_vec (s_tgt j) = 0 := by
        dsimp only [cyclicLap, e_vec, s_tgt, S, matchedPairCRS]
        rw [pairNext_inr, pairNext_symm_inr, ite_eq_right (htgt_miss _), ite_eq_right (htgt_miss _),
          ite_eq_right (htgt_miss _)]; ring
      rw [hlap0, Rat.cast_zero]
  have hmov_ex : ∃ i : Fin b₁.n, δ_src i ≠ 0 := by
    by_contra hall; push Not at hall
    have hlap0 : ∀ i : Fin b₁.n,
        cyclicLap (finNext b₁.hn) (fun k => e_vec (finSumFinEquiv (Sum.inl k))) i = 0 := fun i => by
      have h0 := hall (Fin.rev i); dsimp only [δ_src, s_src] at h0; rw [Fin.rev_rev] at h0
      have hq : cyclicLap S.next e_vec (finSumFinEquiv (Sum.inl i)) = 0 := Rat.cast_eq_zero.mp h0
      dsimp only [cyclicLap, S, matchedPairCRS] at hq; rw [pairNext_inl, pairNext_symm_inl] at hq
      exact hq
    have hconst := eq_next_of_mul_cyclicLap_eq_zero (finNext b₁.hn)
      (fun k => e_vec (finSumFinEquiv (Sum.inl k))) (fun i => by rw [hlap0 i, mul_zero])
    obtain ⟨i₀, hi₀⟩ := hsrc_hit
    have hε0 : (AG.ε (finSumFinEquiv (Sum.inl i₀)) : ℚ) ≠ 0 := by
      rcases AG.hε_act _ _ hi₀ with h | h <;> rw [h] <;> norm_num
    have hall_eq : ∀ k : Fin b₁.n,
        e_vec (finSumFinEquiv (Sum.inl k)) = e_vec (finSumFinEquiv (Sum.inl i₀)) := by
      have hstep : ∀ m : ℕ, e_vec (finSumFinEquiv (Sum.inl ((finNext b₁.hn)^[m] i₀))) =
          e_vec (finSumFinEquiv (Sum.inl i₀)) := fun m => by
        induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', hconst, ih]
      intro k
      let m := (k.val + b₁.n - i₀.val) % b₁.n
      have hm : (finNext b₁.hn)^[m] i₀ = k := by
        have hiter : ∀ t : ℕ, ((finNext b₁.hn)^[t] i₀).val = (i₀.val + t) % b₁.n := fun t => by
          induction t with
          | zero => simp [Nat.mod_eq_of_lt i₀.isLt]
          | succ t ih =>
            rw [Function.iterate_succ_apply']; change (((finNext b₁.hn)^[t] i₀).val + 1) % b₁.n = _
            rw [ih, Nat.mod_add_mod, Nat.add_assoc]
        apply Fin.ext; rw [hiter m]; dsimp only [m]
        rw [Nat.add_mod_mod, show i₀.val + (k.val + b₁.n - i₀.val) = k.val + b₁.n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      rw [← hm, hstep m]
    have hall_grp : ∀ k : Fin b₁.n, AG.grp (finSumFinEquiv (Sum.inl k)) = some j₀ ∧
        AG.ε (finSumFinEquiv (Sum.inl k)) = AG.ε (finSumFinEquiv (Sum.inl i₀)) := fun k => by
      have he := hall_eq k; dsimp only [e_vec] at he; rw [ite_eq_left hi₀] at he
      by_cases hk : AG.grp (finSumFinEquiv (Sum.inl k)) = some j₀
      · rw [ite_eq_left hk] at he; exact ⟨hk, by exact_mod_cast he⟩
      · rw [ite_eq_right hk] at he; exact False.elim (hε0 he.symm)
    have hP_const : ∀ (k : Fin b₁.n) (l : Fin S.r),
        S.P (finSumFinEquiv (Sum.inl k)) l = S.P (finSumFinEquiv (Sum.inl i₀)) l := fun k l => by
      have ⟨hgk, hεk⟩ := hall_grp k
      rw [AG.hactive_row _ _ hgk l, AG.hactive_row _ _ hi₀ l, hεk]
    have ha0 : S.aCoeff (finSumFinEquiv (Sum.inl i₀)) = 0 := funext fun l => by
      have hlap_P : cyclicLap S.next (fun s => (S.P s l : ℚ)) (finSumFinEquiv (Sum.inl i₀)) = 0 := by
        dsimp only [cyclicLap]
        change (S.P (pairNext b₁.hn b₂.hn (finSumFinEquiv (Sum.inl i₀))) l : ℚ) +
          (S.P ((pairNext b₁.hn b₂.hn).symm (finSumFinEquiv (Sum.inl i₀))) l : ℚ) -
          2 * (S.P (finSumFinEquiv (Sum.inl i₀)) l : ℚ) = 0
        rw [pairNext_inl, pairNext_symm_inl, hP_const (finNext b₁.hn i₀) l,
          hP_const ((finNext b₁.hn).symm i₀) l]; ring
      change ((cyclicLap S.next (fun s => (S.P s l : ℚ)) (finSumFinEquiv (Sum.inl i₀)) : ℚ) : S.k) /
        S.Kval _ = 0
      rw [hlap_P, Rat.cast_zero, zero_div]
    have hnone := (AG.hgrp_none _).mpr ha0; rw [hi₀] at hnone; cases hnone
  have htr_eq : (matListProdF (List.ofFn fun i : Fin b₁.n => !![2 + C_all (s_src i), -1; 1, 0])).trace =
      (matListProdF (List.ofFn fun j : Fin b₂.n => !![2 + C_all (s_tgt j), -1; 1, 0])).trace := by
    have hlhs : (matListProdF (List.ofFn fun i : Fin b₁.n =>
        !![2 + C_all (s_src i), -1; 1, 0])).trace =
        ι (mkHoloGerm b₁.cTrace (b₁.cTrace_analyticAt (Metric.mem_ball_self b₁.hr))) := by
      rw [saddleBranch_trace_germ_eq b₁]
      congr 1; congr 1; congr 1; funext i; simp only [s_src, hC_src_eq]; rfl
    have hrhs : (matListProdF (List.ofFn fun j : Fin b₂.n =>
        !![2 + C_all (s_tgt j), -1; 1, 0])).trace =
        meroGermCompAt hφ_an hφ_val hdφ
          (algebraMap (HoloGerm (b₂.A₀ : ℂ)) (MeroGerm (b₂.A₀ : ℂ))
            (mkHoloGerm b₂.cTrace (b₂.cTrace_analyticAt (Metric.mem_ball_self b₂.hr)))) := by
      rw [saddleBranch_trace_germ_eq b₂, matListProdF_std_map' (meroGermCompAt hφ_an hφ_val hdφ)]
      congr 1; congr 1; congr 1; funext j; simp only [s_tgt, hC_tgt_eq]
    rw [hlhs, hrhs, meroGermCompAt_algebraMap, holoGermCompAt_mk]
    congr 1; apply Subtype.ext; exact Filter.Germ.coe_eq.mpr hφ_tr.symm
  have hmod_ne : (matListProdF (List.ofFn fun i : Fin b₁.n =>
      if δ_src i = 0 then !![2 + C_all (s_src i), -1; 1, 0] else !![1, 0; 0, 0])).trace ≠ 0 := by
    intro h0
    let keep : Fin b₁.n → Bool := fun i => decide (δ_src (Fin.rev i) = 0)
    let c_src : Fin b₁.n → MeroGerm z₀ := fun i => C_all (finSumFinEquiv (Sum.inl i))
    have hconv : (matListProdF (List.ofFn fun i : Fin b₁.n =>
        if δ_src i = 0 then !![2 + C_all (s_src i), -1; 1, 0] else !![1, 0; 0, 0])).trace =
        (matListProdF (List.ofFn fun i : Fin b₁.n =>
          if keep (Fin.rev i) then !![2 + c_src (Fin.rev i), -1; 1, 0] else !![1, 0; 0, 0])).trace := by
      congr 1; congr 1; congr 1; funext i; simp only [keep, c_src, s_src, Fin.rev_rev, decide_eq_true_eq]
    rw [hconv, matListProdF_ofFn_rev_trace_eq keep c_src] at h0
    exact hb₁_nz.2 keep (by simpa only [c_src, hC_src_eq] using h0)
  have hI_k : (algebraMap ℂ S.k Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  exact group_sharing_core (k := S.k) (M := MeroGerm z₀) hI_k S.hu_ind (fun l => (y l : S.k))
    S.Kval (fun s => S.Kval s * S.c0Coeff s) (fun s l => S.Kval s * S.aCoeff s l) L_all C_all
    (crs_L_eq_affine S) hC_sq_all s_src s_tgt δ_src (fun i => hsum_lap (s_src i)) hδ_tgt
    (fun i h0 => hb₁_nz.1 (Fin.rev i) (by simpa only [s_src, hC_src_eq] using h0))
    (fun j h0 => hb₂_nz.1 (Fin.rev j) ((map_eq_zero_iff (meroGermCompAt hφ_an hφ_val hdφ)
      (meroGermCompAt hφ_an hφ_val hdφ).injective).mp (by simpa only [s_tgt, hC_tgt_eq] using h0)))
    htr_eq hmov_ex hmod_ne

end GroupSharingMatched

end SmallParameterStandardMap.Rigidity.R08
