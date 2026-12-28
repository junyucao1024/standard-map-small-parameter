module

public import SmallParameterStandardMap.Rigidity.R08.Step3a1_HolomorphicBranches
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4a1, `≤ 600` lines): Cyclic Difference Operators & Algebraic Jet Scalar

Purely algebraic foundation for the transverse jet obstruction (`R08` L112–129) over an
arbitrary field `K`:
1. `cyclicOp hn m θ`: the `n × n` twisted cyclic second-difference operator
   `(𝓛_θ u)_i = u_{i+1} + u_{i-1} - m_i u_i` with boundary multiplier `u_{i+n} = θ u_i`, valid
   uniformly for all `n ≥ 1` (including `n = 1` and `n = 2`).
2. `cyclicOp_transpose`: `(𝓛_θ)ᵀ = 𝓛_{θ⁻¹}`.
3. `cyclicMonodromy` and `cyclicOp_det_ne_zero_of_trace_ne`: kernel of `𝓛_θ` corresponds
   bijectively to the `θ`-eigenspace of the `SL₂` monodromy matrix `M`, so `det 𝓛_θ ≠ 0`
   whenever `M.trace ≠ θ + θ⁻¹`.
4. `jetScalar`: the transverse obstruction scalar `𝓢` (`R08` eq. `(5)`), its vanishing under
   the three jet equations (`jetScalar_eq_zero_of_eqs`), field-homomorphism functoriality
   (`jetScalar_map`), reciprocal scaling invariance (`jetScalar_scaling_inv`), swap invariance
   `(λ, y, w) ↦ (λ⁻¹, w, -y)` (`jetScalar_swap_inv`), and independence of normalized eigenvector
   choice (`jetScalar_eq_of_normalized`).
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Matrix
open scoped BigOperators Matrix

section CyclicOperator

/-- Twisted cyclic second-difference operator `(𝓛_θ u)_i = u_{i+1} + u_{i-1} - m_i u_i` with
boundary multiplier `u_{i+n} = θ u_i`, valid uniformly for all `n ≥ 1`. -/
def cyclicOp {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (m : Fin n → K) (θ : K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (if j = finNext hn i then (if i.val + 1 = n then θ else 1) else 0) +
    (if j = (finNext hn).symm i then (if i.val = 0 then θ⁻¹ else 1) else 0) -
    (if j = i then m i else 0)

lemma cyclicOp_mulVec {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (m : Fin n → K) (θ : K)
    (u : Fin n → K) (i : Fin n) :
    (cyclicOp hn m θ *ᵥ u) i =
      (if i.val + 1 = n then θ else 1) * u (finNext hn i) +
      (if i.val = 0 then θ⁻¹ else 1) * u ((finNext hn).symm i) -
      m i * u i := by
  simp only [mulVec, dotProduct, cyclicOp, Matrix.of_apply, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma cyclicOp_map {K₁ K₂ : Type*} [Field K₁] [Field K₂] (f : K₁ →+* K₂)
    {n : ℕ} (hn : 0 < n) (m : Fin n → K₁) (θ : K₁) :
    (cyclicOp hn m θ).map f = cyclicOp hn (f ∘ m) (f θ) := by
  ext i j
  simp only [Matrix.map_apply, cyclicOp, Matrix.of_apply, map_sub, map_add, Function.comp_apply]
  congr 1
  · congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  · split_ifs <;> simp

lemma cyclicOp_transpose {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (m : Fin n → K) (θ : K) :
    (cyclicOp hn m θ)ᵀ = cyclicOp hn m θ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, cyclicOp, Matrix.of_apply]
  have h1 : (i = finNext hn j) ↔ (j = (finNext hn).symm i) :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  have h2 : (i = (finNext hn).symm j) ↔ (j = finNext hn i) :=
    ⟨fun h => by rw [h, Equiv.apply_symm_apply], fun h => by rw [h, Equiv.symm_apply_apply]⟩
  have h3 : (i = j) ↔ (j = i) := eq_comm
  have hA : (if i = finNext hn j then (if j.val + 1 = n then θ else 1) else 0) =
      (if j = (finNext hn).symm i then (if i.val = 0 then (θ⁻¹)⁻¹ else 1) else 0) := by
    by_cases hij : j = (finNext hn).symm i
    · have hij' : i = finNext hn j := h1.mpr hij
      rw [ite_eq_left hij', ite_eq_left hij, inv_inv]
      have hiff : j.val + 1 = n ↔ i.val = 0 := by
        have hv : i.val = (j.val + 1) % n := congrArg Fin.val hij'
        constructor
        · intro h; rw [hv, h, Nat.mod_self]
        · intro h; rw [h] at hv
          by_cases hlt : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · omega
      by_cases h0 : i.val = 0
      · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0]
      · rw [ite_eq_right (fun h => h0 (hiff.mp h)), ite_eq_right h0]
    · rw [ite_eq_right (fun h => hij (h1.mp h)), ite_eq_right hij]
  have hB : (if i = (finNext hn).symm j then (if j.val = 0 then θ⁻¹ else 1) else 0) =
      (if j = finNext hn i then (if i.val + 1 = n then θ⁻¹ else 1) else 0) := by
    by_cases hij : j = finNext hn i
    · have hij' : i = (finNext hn).symm j := h2.mpr hij
      rw [ite_eq_left hij', ite_eq_left hij]
      have hiff : j.val = 0 ↔ i.val + 1 = n := by
        have hv : j.val = (i.val + 1) % n := congrArg Fin.val hij
        constructor
        · intro h; rw [h] at hv
          by_cases hlt : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · omega
        · intro h; rw [hv, h, Nat.mod_self]
      by_cases h0 : i.val + 1 = n
      · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0]
      · rw [ite_eq_right (fun h => h0 (hiff.mp h)), ite_eq_right h0]
    · rw [ite_eq_right (fun h => hij (h2.mp h)), ite_eq_right hij]
  have hC : (if i = j then m j else 0) = (if j = i then m i else 0) := by
    by_cases hij : j = i
    · subst hij; simp
    · rw [ite_eq_right (fun h => hij h.symm), ite_eq_right hij]
  rw [hA, hB, hC, add_comm]

/-- Single-step `SL₂` companion matrix `!![m_i, -1; 1, 0]`. -/
def stepMat {K : Type*} [CommRing K] (c : K) : Matrix (Fin 2) (Fin 2) K :=
  !![c, -1; 1, 0]

lemma stepMat_det {K : Type*} [CommRing K] (c : K) : (stepMat c).det = 1 := by
  simp [stepMat, Matrix.det_fin_two]

lemma stepMat_map {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂) (c : K₁) :
    (stepMat c).map f = stepMat (f c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stepMat]

/-- Partial monodromy product `stepMat (m (k - 1)) * ... * stepMat (m 0)` for `k ≤ n`. -/
def cyclicMonoPrefix {K : Type*} [CommRing K] {n : ℕ} (m : Fin n → K) :
    (k : ℕ) → k ≤ n → Matrix (Fin 2) (Fin 2) K
  | 0, _ => 1
  | k + 1, hk => stepMat (m ⟨k, by omega⟩) * cyclicMonoPrefix m k (by omega)

/-- Full period monodromy `M = stepMat (m (n - 1)) * ... * stepMat (m 0)`. -/
def cyclicMonodromy {K : Type*} [CommRing K] {n : ℕ} (m : Fin n → K) : Matrix (Fin 2) (Fin 2) K :=
  cyclicMonoPrefix m n le_rfl

lemma cyclicMonoPrefix_det {K : Type*} [CommRing K] {n : ℕ} (m : Fin n → K)
    (k : ℕ) (hk : k ≤ n) : (cyclicMonoPrefix m k hk).det = 1 := by
  induction k with
  | zero => simp [cyclicMonoPrefix]
  | succ k ih =>
    simp only [cyclicMonoPrefix, Matrix.det_mul, stepMat_det, ih (by omega), one_mul]

lemma cyclicMonodromy_det {K : Type*} [CommRing K] {n : ℕ} (m : Fin n → K) :
    (cyclicMonodromy m).det = 1 :=
  cyclicMonoPrefix_det m n le_rfl

lemma cyclicMonoPrefix_map {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    {n : ℕ} (m : Fin n → K₁) (k : ℕ) (hk : k ≤ n) :
    (cyclicMonoPrefix m k hk).map f = cyclicMonoPrefix (f ∘ m) k hk := by
  induction k with
  | zero => simp [cyclicMonoPrefix, Matrix.map_one]
  | succ k ih =>
    simp only [cyclicMonoPrefix, Matrix.map_mul, stepMat_map, ih (by omega), Function.comp_apply]

lemma cyclicMonodromy_map {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    {n : ℕ} (m : Fin n → K₁) :
    (cyclicMonodromy m).map f = cyclicMonodromy (f ∘ m) :=
  cyclicMonoPrefix_map f m n le_rfl

/-- State vector at site `k : Fin n` associated to a `θ`-twisted sequence `u : Fin n → K`. -/
def cyclicState {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (θ : K) (u : Fin n → K)
    (k : Fin n) : Fin 2 → K :=
  ![u k, (if k.val = 0 then θ⁻¹ else 1) * u ((finNext hn).symm k)]

/-- If `cyclicOp hn m θ *ᵥ u = 0`, then `cyclicState` is transported by `cyclicMonoPrefix` and
its initial vector `cyclicState hn θ u ⟨0, hn⟩` is a `θ`-eigenvector of `cyclicMonodromy m`. -/
lemma cyclicOp_ker_to_eigenvector {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m : Fin n → K) {θ : K} (hθ : θ ≠ 0) {u : Fin n → K} (hu : cyclicOp hn m θ *ᵥ u = 0) :
    (∀ (k : ℕ) (hk : k < n),
      cyclicMonoPrefix m k (by omega) *ᵥ cyclicState hn θ u ⟨0, hn⟩ =
        cyclicState hn θ u ⟨k, hk⟩) ∧
    cyclicMonodromy m *ᵥ cyclicState hn θ u ⟨0, hn⟩ = θ • cyclicState hn θ u ⟨0, hn⟩ := by
  have hstep : ∀ (k : ℕ) (hk : k < n),
      stepMat (m ⟨k, hk⟩) *ᵥ cyclicState hn θ u ⟨k, hk⟩ =
        if hlast : k + 1 = n then θ • cyclicState hn θ u ⟨0, hn⟩
        else cyclicState hn θ u ⟨k + 1, by omega⟩ := fun k hk => by
    have h0 := congrFun hu ⟨k, hk⟩
    rw [cyclicOp_mulVec] at h0; simp only [Pi.zero_apply] at h0
    by_cases hlast : k + 1 = n
    · rw [dite_eq_left hlast]
      have hfn : finNext hn ⟨k, hk⟩ = ⟨0, hn⟩ := Fin.ext (by simp [finNext, hlast])
      rw [ite_eq_left hlast, hfn] at h0
      ext r; fin_cases r
      · change (stepMat (m ⟨k, hk⟩) *ᵥ cyclicState hn θ u ⟨k, hk⟩) 0 =
          (θ • cyclicState hn θ u ⟨0, hn⟩) 0
        simp only [stepMat, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, cyclicState, Pi.smul_apply, smul_eq_mul]
        linear_combination -h0
      · change (stepMat (m ⟨k, hk⟩) *ᵥ cyclicState hn θ u ⟨k, hk⟩) 1 =
          (θ • cyclicState hn θ u ⟨0, hn⟩) 1
        simp only [stepMat, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, cyclicState, Pi.smul_apply, smul_eq_mul,
          ↓reduceIte, one_mul, zero_mul, add_zero]
        have hsym : (finNext hn).symm ⟨0, hn⟩ = ⟨k, hk⟩ :=
          Fin.ext (by simp [finNext, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega)
        rw [hsym, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul]
    · rw [dite_eq_right hlast]
      have hfn : finNext hn ⟨k, hk⟩ = ⟨k + 1, by omega⟩ :=
        Fin.ext (by simp [finNext, Nat.mod_eq_of_lt (by omega : k + 1 < n)])
      rw [ite_eq_right hlast, one_mul, hfn] at h0
      ext r; fin_cases r
      · change (stepMat (m ⟨k, hk⟩) *ᵥ cyclicState hn θ u ⟨k, hk⟩) 0 =
          cyclicState hn θ u ⟨k + 1, by omega⟩ 0
        simp only [stepMat, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, cyclicState]
        linear_combination -h0
      · change (stepMat (m ⟨k, hk⟩) *ᵥ cyclicState hn θ u ⟨k, hk⟩) 1 =
          cyclicState hn θ u ⟨k + 1, by omega⟩ 1
        simp only [stepMat, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, cyclicState,
          show ¬ k + 1 = 0 by omega, ↓reduceIte, one_mul, zero_mul, add_zero]
        have hsym : (finNext hn).symm ⟨k + 1, by omega⟩ = ⟨k, hk⟩ := by
          apply Fin.ext; simp only [finNext, Equiv.coe_fn_symm_mk]
          rw [show k + 1 + n - 1 = k + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        rw [hsym]
  have hpref : ∀ (k : ℕ) (hk : k < n),
      cyclicMonoPrefix m k (by omega) *ᵥ cyclicState hn θ u ⟨0, hn⟩ =
        cyclicState hn θ u ⟨k, hk⟩ := fun k => by
    induction k with
    | zero => intro _; simp [cyclicMonoPrefix]
    | succ k ih =>
      intro hk
      rw [cyclicMonoPrefix, ← Matrix.mulVec_mulVec, ih (by omega), hstep k (by omega),
        dite_eq_right (by omega)]
  refine ⟨hpref, ?_⟩
  have hmono : cyclicMonodromy m =
      stepMat (m ⟨n - 1, by omega⟩) * cyclicMonoPrefix m (n - 1) (by omega) := by
    dsimp only [cyclicMonodromy]
    generalize hle : (le_refl n : n ≤ n) = hle'
    cases n with
    | zero => omega
    | succ k => rfl
  rw [hmono, ← Matrix.mulVec_mulVec, hpref (n - 1) (by omega), hstep (n - 1) (by omega),
    dite_eq_left (by omega)]

/-- Conversely, any `θ`-eigenvector `v` of `cyclicMonodromy m` generates a `θ`-twisted kernel
vector `u k = (cyclicMonoPrefix m k _ *ᵥ v) 0` of `cyclicOp hn m θ`. -/
lemma cyclicOp_ker_of_eigenvector {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m : Fin n → K) {θ : K} (hθ : θ ≠ 0) {v : Fin 2 → K}
    (hv : cyclicMonodromy m *ᵥ v = θ • v) :
    let u : Fin n → K := fun k => (cyclicMonoPrefix m k.val (by omega) *ᵥ v) 0
    cyclicOp hn m θ *ᵥ u = 0 ∧
    cyclicState hn θ u ⟨0, hn⟩ = v ∧
    ∀ k : Fin n, cyclicState hn θ u k = cyclicMonoPrefix m k.val (by omega) *ᵥ v := by
  intro u
  let w : (k : ℕ) → k ≤ n → Fin 2 → K := fun k hk => cyclicMonoPrefix m k hk *ᵥ v
  have hw_step : ∀ (k : ℕ) (hk : k < n),
      w (k + 1) (by omega) 0 = m ⟨k, hk⟩ * w k (by omega) 0 - w k (by omega) 1 ∧
      w (k + 1) (by omega) 1 = w k (by omega) 0 := fun k hk => by
    dsimp only [w, cyclicMonoPrefix]; rw [← Matrix.mulVec_mulVec]
    constructor
    · simp only [stepMat, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp [stepMat, mulVec, dotProduct, Fin.sum_univ_two]
  have hw_n : w n le_rfl = θ • v := hv
  have hst : ∀ k : Fin n, cyclicState hn θ u k = w k.val (by omega) := fun k => by
    ext r; fin_cases r
    · rfl
    · change cyclicState hn θ u k 1 = w k.val (by omega) 1
      simp only [cyclicState, Matrix.cons_val_one]
      by_cases hk0 : k.val = 0
      · rw [ite_eq_left hk0]
        have hsym : (finNext hn).symm k = ⟨n - 1, by omega⟩ :=
          Fin.ext (by simp [finNext, hk0, Nat.mod_eq_of_lt (by omega : n - 1 < n)])
        have h1 : w n le_rfl 1 = w (n - 1) (by omega) 0 := by
          have := (hw_step (n - 1) (by omega)).2
          have hnn : n - 1 + 1 = n := by omega
          simpa [w, hnn] using this
        have hv1 : w k.val (by omega) 1 = v 1 := by
          simp only [w, hk0, cyclicMonoPrefix, Matrix.one_mulVec]
        rw [hsym, hv1]; change θ⁻¹ * w (n - 1) (by omega) 0 = v 1
        rw [← h1, hw_n, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hθ, one_mul]
      · rw [ite_eq_right hk0, one_mul]
        have hsym : (finNext hn).symm k = ⟨k.val - 1, by omega⟩ := by
          apply Fin.ext; simp only [finNext, Equiv.coe_fn_symm_mk]
          rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hsym]; change w (k.val - 1) (by omega) 0 = w k.val (by omega) 1
        have hstep1 := (hw_step (k.val - 1) (by omega)).2
        have hkk : k.val - 1 + 1 = k.val := by omega
        simpa [w, hkk] using hstep1.symm
  refine ⟨funext fun k => ?_, by rw [hst ⟨0, hn⟩]; simp [w, cyclicMonoPrefix]; ext r; fin_cases r <;> rfl, hst⟩
  rw [cyclicOp_mulVec]; simp only [Pi.zero_apply]
  have h1 := (hw_step k.val k.isLt).1
  have hprev : (if k.val = 0 then θ⁻¹ else 1) * u ((finNext hn).symm k) = w k.val (by omega) 1 := by
    have := congrFun (hst k) 1; simpa [cyclicState] using this
  have hnext : (if k.val + 1 = n then θ else 1) * u (finNext hn k) = w (k.val + 1) (by omega) 0 := by
    by_cases hlast : k.val + 1 = n
    · rw [ite_eq_left hlast]
      have hfn : finNext hn k = ⟨0, hn⟩ := Fin.ext (by simp [finNext, hlast])
      rw [hfn]; change θ * (cyclicMonoPrefix m 0 _ *ᵥ v) 0 = _
      simp only [cyclicMonoPrefix, Matrix.one_mulVec]
      have h2 := congrFun hw_n 0; simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [← h2]; congr 1; simp [hlast]
    · rw [ite_eq_right hlast, one_mul]
      have hfn : finNext hn k = ⟨k.val + 1, by omega⟩ :=
        Fin.ext (by simp [finNext, Nat.mod_eq_of_lt (by omega : k.val + 1 < n)])
      rw [hfn]
  rw [hnext, hprev, h1]; change _ = 0; dsimp only [u, w]; ring

/-- **Hyperbolic Invertibility (`R08` L125)**: if `θ ≠ 0` and `(cyclicMonodromy m).trace ≠ θ + θ⁻¹`,
then `(cyclicOp hn m θ).det ≠ 0`. -/
theorem cyclicOp_det_ne_zero_of_trace_ne {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m : Fin n → K) {θ : K} (hθ : θ ≠ 0)
    (htr : (cyclicMonodromy m).trace ≠ θ + θ⁻¹) :
    (cyclicOp hn m θ).det ≠ 0 := by
  intro hdet0
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨hpref, heig⟩ := cyclicOp_ker_to_eigenvector hn m hθ hu_ker
  let v := cyclicState hn θ u ⟨0, hn⟩
  have hv_ne : v ≠ 0 := fun hv0 => hu_ne <| funext fun k => by
    have hk := congrFun (hpref k.val k.isLt) 0
    rw [show cyclicState hn θ u ⟨0, hn⟩ = v from rfl, hv0, Matrix.mulVec_zero] at hk
    simpa [cyclicState] using hk.symm
  let M := cyclicMonodromy m
  have hMdet : M.det = 1 := cyclicMonodromy_det m
  have hchar : (M - θ • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hdet_exp : (M - θ • (1 : Matrix (Fin 2) (Fin 2) K)).det =
      θ ^ 2 - M.trace * θ + M.det := by
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_zero, sub_zero]
    ring
  rw [hdet_exp, hMdet] at hchar
  have htr_eq : M.trace = θ + θ⁻¹ := by
    apply mul_right_cancel₀ hθ
    rw [add_mul, inv_mul_cancel₀ hθ]; linear_combination -hchar
  exact htr htr_eq

/-- For `lam ∈ K` with `lam ≠ 0`, `M.trace = lam + lam⁻¹`, `lam ≠ 1`, `lam ≠ -1`, and
`lam^2 + lam + 1 ≠ 0`, both `cyclicOp hn m 1` and `cyclicOp hn m (lam ^ 2)` are invertible. -/
lemma cyclicOp_one_and_sq_det_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m : Fin n → K) {lam : K} (hlam : lam ≠ 0)
    (htr : (cyclicMonodromy m).trace = lam + lam⁻¹)
    (hne1 : lam ≠ 1) (hsq : lam ^ 2 + lam + 1 ≠ 0) :
    (cyclicOp hn m 1).det ≠ 0 ∧ (cyclicOp hn m (lam ^ 2)).det ≠ 0 := by
  constructor
  · refine cyclicOp_det_ne_zero_of_trace_ne hn m one_ne_zero fun h => ?_
    rw [htr, inv_one] at h
    have h0 : (lam - 1) ^ 2 = 0 := by
      have hm := congrArg (· * lam) h
      field_simp [hlam] at hm; linear_combination hm
    exact hne1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0))
  · refine cyclicOp_det_ne_zero_of_trace_ne hn m (pow_ne_zero 2 hlam) fun h => ?_
    rw [htr] at h
    have h0 : (lam - 1) ^ 2 * (lam ^ 2 + lam + 1) = 0 := by
      have hm := congrArg (· * lam ^ 2) h
      field_simp [hlam] at hm; linear_combination -hm
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hne1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1))
    · exact hsq h2

end CyclicOperator

section JetScalar

/-- **Transverse Jet Obstruction Scalar `𝓢` (`R08` eq. `(5)`)** over an arbitrary field `K`. -/
def jetScalar {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m g j : Fin n → K) (lam : K) (y w : Fin n → K) : K :=
  let p : Fin n → K := fun i => y i * w i
  let a : Fin n → K := (cyclicOp hn m (lam ^ 2))⁻¹ *ᵥ (fun i => g i * (y i) ^ 2 / 2)
  let u : Fin n → K := (cyclicOp hn m 1)⁻¹ *ᵥ (fun i => g i * p i)
  ∑ i : Fin n, (g i * (p i * u i + (w i) ^ 2 * a i) + j i * (p i) ^ 2 / 2)

/-- Vanishing of `jetScalar` whenever the three order-2 jet equations hold (`R08` L120–128). -/
theorem jetScalar_eq_zero_of_eqs {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m g j : Fin n → K) {lam : K} (y w a u v : Fin n → K)
    (hd1 : (cyclicOp hn m 1).det ≠ 0) (hd2 : (cyclicOp hn m (lam ^ 2)).det ≠ 0)
    (hw_ker : cyclicOp hn m lam⁻¹ *ᵥ w = 0)
    (ha_eq : cyclicOp hn m (lam ^ 2) *ᵥ a = fun i => g i * (y i) ^ 2 / 2)
    (hu_eq : cyclicOp hn m 1 *ᵥ u = fun i => g i * (y i * w i))
    (hv_eq : cyclicOp hn m lam *ᵥ v = fun i => g i * (y i * u i + w i * a i) + j i * (y i) ^ 2 * w i / 2) :
    jetScalar hn m g j lam y w = 0 := by
  have ha_sol : (cyclicOp hn m (lam ^ 2))⁻¹ *ᵥ (fun i => g i * (y i) ^ 2 / 2) = a := by
    rw [← ha_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd2),
      Matrix.one_mulVec]
  have hu_sol : (cyclicOp hn m 1)⁻¹ *ᵥ (fun i => g i * (y i * w i)) = u := by
    rw [← hu_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd1),
      Matrix.one_mulVec]
  have hpair : dotProduct w (cyclicOp hn m lam *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, cyclicOp_transpose,
      dotProduct_comm, hw_ker, dotProduct_zero]
  rw [hv_eq] at hpair
  dsimp only [jetScalar]
  rw [ha_sol, hu_sol, ← hpair]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Functoriality of `jetScalar` under any ring homomorphism `f : K₁ →+* K₂` between fields. -/
theorem jetScalar_map {K₁ K₂ : Type*} [Field K₁] [Field K₂] (f : K₁ →+* K₂)
    {n : ℕ} (hn : 0 < n) (m g j : Fin n → K₁) (lam : K₁) (y w : Fin n → K₁)
    (hd1 : (cyclicOp hn m 1).det ≠ 0) (hd2 : (cyclicOp hn m (lam ^ 2)).det ≠ 0) :
    f (jetScalar hn m g j lam y w) =
      jetScalar hn (f ∘ m) (f ∘ g) (f ∘ j) (f lam) (f ∘ y) (f ∘ w) := by
  have hmap_inv : ∀ (A : Matrix (Fin n) (Fin n) K₁) (v : Fin n → K₁),
      A.det ≠ 0 → (f ∘ (A⁻¹ *ᵥ v)) = (A.map f)⁻¹ *ᵥ (f ∘ v) := fun A v hA => by
    have hdet' : (A.map f).det ≠ 0 := by
      change (f.mapMatrix A).det ≠ 0
      rw [← f.map_det]; exact (map_ne_zero_iff f f.injective).mpr hA
    have hmul : A.map f *ᵥ (f ∘ (A⁻¹ *ᵥ v)) = f ∘ v := by
      have h1 := congrArg (fun z => f ∘ z)
        (show A *ᵥ (A⁻¹ *ᵥ v) = v by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec])
      have h2 : A.map f *ᵥ (f ∘ (A⁻¹ *ᵥ v)) = f ∘ (A *ᵥ (A⁻¹ *ᵥ v)) := by
        ext i; simp only [mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum, map_mul]
      rw [h2, h1]
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec]
  have ha_map := hmap_inv (cyclicOp hn m (lam ^ 2)) (fun i => g i * (y i) ^ 2 / 2) hd2
  have hu_map := hmap_inv (cyclicOp hn m 1) (fun i => g i * (y i * w i)) hd1
  rw [cyclicOp_map, map_pow] at ha_map
  rw [cyclicOp_map, map_one] at hu_map
  dsimp only [jetScalar]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hai := congrFun ha_map i
  have hui := congrFun hu_map i
  have hf_a : (f ∘ fun k => g k * y k ^ 2 / 2) = fun k => f (g k) * f (y k) ^ 2 / 2 :=
    funext fun k => by simp [map_div₀, map_mul, map_pow, map_ofNat]
  have hf_u : (f ∘ fun k => g k * (y k * w k)) = fun k => f (g k) * (f (y k) * f (w k)) :=
    funext fun k => by simp [map_mul]
  rw [hf_a] at hai; rw [hf_u] at hui
  simp only [Function.comp_apply] at hai hui ⊢
  simp only [map_add, map_mul, map_div₀, map_pow, map_ofNat, hai, hui]

/-- Reciprocal scaling invariance `(y, w) ↦ (c • y, c⁻¹ • w)` of `jetScalar` (`R08` L129). -/
theorem jetScalar_scaling_inv {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m g j : Fin n → K) (lam : K) (y w : Fin n → K) {c : K} (hc : c ≠ 0) :
    jetScalar hn m g j lam (fun i => c * y i) (fun i => c⁻¹ * w i) =
      jetScalar hn m g j lam y w := by
  have hp : ∀ i, (c * y i) * (c⁻¹ * w i) = y i * w i := fun i => by field_simp [hc]
  have hvec_a : (fun i => g i * (c * y i) ^ 2 / 2) = c ^ 2 • (fun i => g i * (y i) ^ 2 / 2) :=
    funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  dsimp only [jetScalar]
  simp_rw [hp, hvec_a, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hc]

/-- Swap invariance `(lam, y, w) ↦ (lam⁻¹, w, -y)` of `jetScalar` (`R08` L129). -/
theorem jetScalar_swap_inv {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m g j : Fin n → K) (lam : K) (y w : Fin n → K) :
    jetScalar hn m g j lam⁻¹ w (fun i => -y i) = jetScalar hn m g j lam y w := by
  have hinv_tr : ((cyclicOp hn m (lam ^ 2))⁻¹)ᵀ = (cyclicOp hn m ((lam⁻¹) ^ 2))⁻¹ := by
    have htr : (cyclicOp hn m (lam ^ 2))ᵀ = cyclicOp hn m ((lam⁻¹) ^ 2) := by
      rw [cyclicOp_transpose, inv_pow]
    rw [Matrix.transpose_nonsing_inv, htr]
  have hmix : ∑ i : Fin n, g i * ((-y i) ^ 2 *
        ((cyclicOp hn m ((lam⁻¹) ^ 2))⁻¹ *ᵥ (fun k => g k * (w k) ^ 2 / 2)) i) =
      ∑ i : Fin n, g i * ((w i) ^ 2 *
        ((cyclicOp hn m (lam ^ 2))⁻¹ *ᵥ (fun k => g k * (y k) ^ 2 / 2)) i) := by
    let v_y : Fin n → K := fun k => g k * (y k) ^ 2
    let v_w : Fin n → K := fun k => g k * (w k) ^ 2
    have hdiv : ∀ (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K),
        A *ᵥ (fun k => v k / 2) = (2 : K)⁻¹ • (A *ᵥ v) := fun A v => by
      have : (fun k => v k / 2) = (2 : K)⁻¹ • v := funext fun k => by
        simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [this, Matrix.mulVec_smul]
    have hL : ∑ i : Fin n, g i * ((-y i) ^ 2 *
          ((cyclicOp hn m ((lam⁻¹) ^ 2))⁻¹ *ᵥ (fun k => g k * (w k) ^ 2 / 2)) i) =
        (2 : K)⁻¹ * dotProduct v_y ((cyclicOp hn m ((lam⁻¹) ^ 2))⁻¹ *ᵥ v_w) := by
      rw [show (fun k => g k * (w k) ^ 2 / 2) = fun k => v_w k / 2 from rfl, hdiv]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [v_y, v_w, Pi.smul_apply, smul_eq_mul, neg_sq]; ring
    have hR : ∑ i : Fin n, g i * ((w i) ^ 2 *
          ((cyclicOp hn m (lam ^ 2))⁻¹ *ᵥ (fun k => g k * (y k) ^ 2 / 2)) i) =
        (2 : K)⁻¹ * dotProduct v_w ((cyclicOp hn m (lam ^ 2))⁻¹ *ᵥ v_y) := by
      rw [show (fun k => g k * (y k) ^ 2 / 2) = fun k => v_y k / 2 from rfl, hdiv]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [v_y, v_w, Pi.smul_apply, smul_eq_mul]; ring
    rw [hL, hR, ← hinv_tr, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  have hu_neg : (cyclicOp hn m 1)⁻¹ *ᵥ (fun i => g i * (w i * -y i)) =
      -((cyclicOp hn m 1)⁻¹ *ᵥ (fun i => g i * (y i * w i))) := by
    have : (fun i => g i * (w i * -y i)) = -(fun i => g i * (y i * w i)) :=
      funext fun i => by simp only [Pi.neg_apply]; ring
    rw [this, Matrix.mulVec_neg]
  dsimp only [jetScalar]
  rw [hu_neg]
  simp only [Pi.neg_apply]
  have hsplit : ∀ (f₁ f₂ f₃ : Fin n → K),
      ∑ i, (f₁ i + f₂ i + f₃ i) = (∑ i, f₁ i) + (∑ i, f₂ i) + (∑ i, f₃ i) := fun _ _ _ => by
    simp only [Finset.sum_add_distrib]
  have h1 : ∀ i, g i * (w i * -y i * -((cyclicOp hn m 1)⁻¹ *ᵥ (fun k => g k * (y k * w k))) i +
        (-y i) ^ 2 * ((cyclicOp hn m (lam⁻¹ ^ 2))⁻¹ *ᵥ (fun k => g k * (w k) ^ 2 / 2)) i) +
      j i * (w i * -y i) ^ 2 / 2 =
      g i * (y i * w i * ((cyclicOp hn m 1)⁻¹ *ᵥ (fun k => g k * (y k * w k))) i) +
      g i * ((-y i) ^ 2 * ((cyclicOp hn m (lam⁻¹ ^ 2))⁻¹ *ᵥ (fun k => g k * (w k) ^ 2 / 2)) i) +
      j i * (y i * w i) ^ 2 / 2 := fun i => by ring
  have h2 : ∀ i, g i * (y i * w i * ((cyclicOp hn m 1)⁻¹ *ᵥ (fun k => g k * (y k * w k))) i +
        (w i) ^ 2 * ((cyclicOp hn m (lam ^ 2))⁻¹ *ᵥ (fun k => g k * (y k) ^ 2 / 2)) i) +
      j i * (y i * w i) ^ 2 / 2 =
      g i * (y i * w i * ((cyclicOp hn m 1)⁻¹ *ᵥ (fun k => g k * (y k * w k))) i) +
      g i * ((w i) ^ 2 * ((cyclicOp hn m (lam ^ 2))⁻¹ *ᵥ (fun k => g k * (y k) ^ 2 / 2)) i) +
      j i * (y i * w i) ^ 2 / 2 := fun i => by ring
  simp_rw [h1, h2, hsplit, hmix]

/-- Any two normalized `lam` / `lam⁻¹` eigen-solutions of `cyclicOp` with `lam ≠ lam⁻¹` yield the
exact same `jetScalar` (`R08` L129). -/
theorem jetScalar_eq_of_normalized {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (m g j : Fin n → K) {lam : K} (hlam : lam ≠ 0) (hlam_ne : lam ≠ lam⁻¹)
    {y₁ w₁ y₂ w₂ : Fin n → K}
    (hy₁ : cyclicOp hn m lam *ᵥ y₁ = 0) (hw₁ : cyclicOp hn m lam⁻¹ *ᵥ w₁ = 0)
    (hy₂ : cyclicOp hn m lam *ᵥ y₂ = 0) (hw₂ : cyclicOp hn m lam⁻¹ *ᵥ w₂ = 0)
    (hdet₁ : cyclicState hn lam⁻¹ w₁ ⟨0, hn⟩ 0 * cyclicState hn lam y₁ ⟨0, hn⟩ 1 -
      cyclicState hn lam⁻¹ w₁ ⟨0, hn⟩ 1 * cyclicState hn lam y₁ ⟨0, hn⟩ 0 = 1)
    (hdet₂ : cyclicState hn lam⁻¹ w₂ ⟨0, hn⟩ 0 * cyclicState hn lam y₂ ⟨0, hn⟩ 1 -
      cyclicState hn lam⁻¹ w₂ ⟨0, hn⟩ 1 * cyclicState hn lam y₂ ⟨0, hn⟩ 0 = 1) :
    jetScalar hn m g j lam y₂ w₂ = jetScalar hn m g j lam y₁ w₁ := by
  let v₁ := cyclicState hn lam y₁ ⟨0, hn⟩
  let z₁ := cyclicState hn lam⁻¹ w₁ ⟨0, hn⟩
  let v₂ := cyclicState hn lam y₂ ⟨0, hn⟩
  let z₂ := cyclicState hn lam⁻¹ w₂ ⟨0, hn⟩
  obtain ⟨hp_y₁, he_y₁⟩ := cyclicOp_ker_to_eigenvector hn m hlam hy₁
  obtain ⟨hp_w₁, he_w₁⟩ := cyclicOp_ker_to_eigenvector hn m (inv_ne_zero hlam) hw₁
  obtain ⟨hp_y₂, he_y₂⟩ := cyclicOp_ker_to_eigenvector hn m hlam hy₂
  obtain ⟨hp_w₂, he_w₂⟩ := cyclicOp_ker_to_eigenvector hn m (inv_ne_zero hlam) hw₂
  have hcol : ∀ (a b : Fin 2 → K) (ha : cyclicMonodromy m *ᵥ a = lam • a)
      (hb : cyclicMonodromy m *ᵥ b = lam⁻¹ • b)
      (hdet : b 0 * a 1 - b 1 * a 0 = 1) (x : Fin 2 → K) (μ : K)
      (hx : cyclicMonodromy m *ᵥ x = μ • x),
      x = (b 0 * x 1 - b 1 * x 0) • a + (x 0 * a 1 - x 1 * a 0) • b ∧
      (μ = lam → x = (b 0 * x 1 - b 1 * x 0) • a) ∧
      (μ = lam⁻¹ → x = (x 0 * a 1 - x 1 * a 0) • b) := fun a b ha hb hdet x μ hx => by
    let α := b 0 * x 1 - b 1 * x 0
    let β := x 0 * a 1 - x 1 * a 0
    have hdec : x = α • a + β • b := by
      ext r; fin_cases r
      · change x 0 = (α • a + β • b) 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]
        linear_combination -x 0 * hdet
      · change x 1 = (α • a + β • b) 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]
        linear_combination -x 1 * hdet
    have hM := congrArg (fun u => cyclicMonodromy m *ᵥ u) hdec
    rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, hb] at hM
    have hdec' : μ • x = (μ * α) • a + (μ * β) • b := by
      conv_lhs => rw [hdec]
      rw [smul_add, smul_smul, smul_smul]
    rw [hdec'] at hM
    have hzero : ((μ - lam) * α) • a + ((μ - lam⁻¹) * β) • b = 0 := by
      ext r; have hr := congrFun hM r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
      linear_combination hr
    have h00 := congrFun hzero 0; have h01 := congrFun hzero 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h00 h01
    have hA0 : (μ - lam) * α = 0 := by
      linear_combination b 0 * h01 - b 1 * h00 - ((μ - lam) * α) * hdet
    have hB0 : (μ - lam⁻¹) * β = 0 := by
      linear_combination -(a 0 * h01 - a 1 * h00) - ((μ - lam⁻¹) * β) * hdet
    refine ⟨hdec, fun hμ => ?_, fun hμ => ?_⟩
    · rw [hμ] at hB0
      have hβ0 : β = 0 := (mul_eq_zero.mp hB0).resolve_left (sub_ne_zero.mpr hlam_ne)
      calc x = α • a + β • b := hdec
        _ = α • a := by rw [hβ0, zero_smul, add_zero]
    · rw [hμ] at hA0
      have hα0 : α = 0 := (mul_eq_zero.mp hA0).resolve_left (sub_ne_zero.mpr hlam_ne.symm)
      calc x = α • a + β • b := hdec
        _ = β • b := by rw [hα0, zero_smul, zero_add]
  let c := z₁ 0 * v₂ 1 - z₁ 1 * v₂ 0
  let c' := z₂ 0 * v₁ 1 - z₂ 1 * v₁ 0
  have hv₂_eq : v₂ = c • v₁ := (hcol v₁ z₁ he_y₁ he_w₁ hdet₁ v₂ lam he_y₂).2.1 rfl
  have hz₂_eq : z₂ = c' • z₁ := (hcol v₁ z₁ he_y₁ he_w₁ hdet₁ z₂ lam⁻¹ he_w₂).2.2 rfl
  have hcc' : c * c' = 1 := by
    have h1 : z₂ 0 * v₂ 1 - z₂ 1 * v₂ 0 = c * c' * (z₁ 0 * v₁ 1 - z₁ 1 * v₁ 0) := by
      rw [hv₂_eq, hz₂_eq]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hdet₂, hdet₁, mul_one] at h1; exact h1.symm
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul_eq_one hcc'
  have hc'_eq : c' = c⁻¹ := eq_inv_of_mul_eq_one_right hcc'
  have hy₂_fun : y₂ = fun i => c * y₁ i := funext fun i => by
    have h1 := congrFun (hp_y₂ i.val i.isLt) 0
    have h2 := congrFun (hp_y₁ i.val i.isLt) 0
    rw [show cyclicState hn lam y₂ ⟨0, hn⟩ = v₂ from rfl, hv₂_eq, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, h2] at h1
    simpa [cyclicState] using h1.symm
  have hw₂_fun : w₂ = fun i => c⁻¹ * w₁ i := funext fun i => by
    have h1 := congrFun (hp_w₂ i.val i.isLt) 0
    have h2 := congrFun (hp_w₁ i.val i.isLt) 0
    rw [show cyclicState hn lam⁻¹ w₂ ⟨0, hn⟩ = z₂ from rfl, hz₂_eq, hc'_eq, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, h2] at h1
    simpa [cyclicState] using h1.symm
  rw [hy₂_fun, hw₂_fun]
  exact jetScalar_scaling_inv hn m g j lam y₁ w₁ hc_ne

end JetScalar

end SmallParameterStandardMap.Rigidity.R08
