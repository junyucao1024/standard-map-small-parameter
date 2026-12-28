module

public import SmallParameterStandardMap.Rigidity.R08.Step4a1_CyclicJetScalar

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4a3b1, `≤ 600` lines): Algebraic Eigen-Solutions & Quadratic Hom Extension

Purely algebraic helpers for transporting `jetScalar` across the `A = ∞` Laurent embedding:
1. `cyclicMonodromy_det_one`, `cyclicMonodromy_map`, `eig_trace_of_sl2`.
2. `exists_normalized_eigen_of_trace`: over any field `E`, constructs normalized eigen-solutions
   `y, w : Fin n → E` of `cyclicOp` from `lam ≠ 0`, `lam ≠ lam⁻¹`, `lam + lam⁻¹ = tr(M)`.
3. `exists_quad_extension_hom`: extends a ring hom `φ : K →+* R` from a subfield `K ≤ L` across
   a quadratic element `α ∈ L` satisfying `α^2 - tr_K * α + 1 = 0` to `Φ : E →+* R` with
   `Φ α ∈ {μ, μ⁻¹}` whenever `μ^2 - φ(tr_K) * μ + 1 = 0`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Matrix

section QuadExtensionHelpers

private lemma sl2_mul_col_eigenvector' {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (hdet : M.det = 1) (μ : K) (hμ0 : μ ≠ 0)
    (htr : μ + μ⁻¹ = M.trace) (c : Fin 2) :
    M *ᵥ (fun r => (M - μ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) K)) r c) =
      μ • (fun r => (M - μ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) K)) r c) := by
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  have hμ : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  funext r
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  fin_cases r <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, h01, h10]
  · linear_combination M 0 0 * (-htr) - hdet + hμ
  · linear_combination M 0 1 * (-htr)
  · linear_combination M 1 0 * (-htr)
  · linear_combination M 1 1 * (-htr) - hdet + hμ

lemma cyclicMonodromy_det_one {K : Type*} [Field K] {n : ℕ} (m : Fin n → K) :
    (cyclicMonodromy m).det = 1 := by
  have hpre : ∀ k : ℕ, (hk : k ≤ n) → (cyclicMonoPrefix m k hk).det = 1 := by
    intro k; induction k with
    | zero => intro _; simp [cyclicMonoPrefix]
    | succ k ih =>
      intro hk; rw [cyclicMonoPrefix, Matrix.det_mul, ih (Nat.le_of_succ_le hk), mul_one,
        Matrix.det_fin_two]; simp [stepMat]
  exact hpre n le_rfl

lemma eig_trace_of_sl2 {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hdet : M.det = 1) (μ : K) (hμ0 : μ ≠ 0) (v : Fin 2 → K) (hv0 : v ≠ 0)
    (hv : M *ᵥ v = μ • v) : μ + μ⁻¹ = M.trace := by
  have hchar : (M - μ • 1).det = 0 := by
    by_contra hdt
    have h0 : (M - μ • 1) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
    have hv_eq : v = 0 := by
      have := congrArg ((M - μ • 1)⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdt),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    exact hv0 hv_eq
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.det_fin_two] at hchar hdet
  rw [Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    ↓reduceIte, h01, h10, mul_zero, mul_one, sub_zero] at hchar
  have h1 : μ ^ 2 - (M 0 0 + M 1 1) * μ + 1 = 0 := by linear_combination hchar - hdet
  have h2 : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0
  have h3 : (μ + μ⁻¹ - (M 0 0 + M 1 1)) * μ = 0 := by linear_combination h1 + h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hμ0)

/-- Over any field `E`, construct normalized eigen-solutions `(y, w)` of `cyclicOp` from
`lam ≠ 0`, `lam ≠ lam⁻¹`, `lam + lam⁻¹ = (cyclicMonodromy m).trace`. -/
theorem exists_normalized_eigen_of_trace {E : Type*} [Field E] {n : ℕ} (hn : 0 < n)
    (m : Fin n → E) (lam : E) (hlam0 : lam ≠ 0) (hlam_ne : lam ≠ lam⁻¹)
    (htr : lam + lam⁻¹ = (cyclicMonodromy m).trace) :
    ∃ y w : Fin n → E,
      cyclicOp hn m lam *ᵥ y = 0 ∧
      cyclicOp hn m lam⁻¹ *ᵥ w = 0 ∧
      cyclicState hn lam⁻¹ w ⟨0, hn⟩ 0 * cyclicState hn lam y ⟨0, hn⟩ 1 -
        cyclicState hn lam⁻¹ w ⟨0, hn⟩ 1 * cyclicState hn lam y ⟨0, hn⟩ 0 = 1 := by
  let M := cyclicMonodromy m
  have hM_det : M.det = 1 := cyclicMonodromy_det_one m
  have hcol_y : ∃ cy : Fin 2, (fun r => (M - lam⁻¹ • (1 : Matrix (Fin 2) (Fin 2) E)) r cy) ≠ 0 := by
    by_contra h; push Not at h
    have hzero : M = lam⁻¹ • (1 : Matrix (Fin 2) (Fin 2) E) :=
      Matrix.ext fun r c => sub_eq_zero.mp (congrFun (h c) r)
    have htr' : M.trace = 2 * lam⁻¹ := by rw [hzero, Matrix.trace_fin_two]; simp; ring
    exact hlam_ne (by linear_combination htr + htr')
  have hcol_w : ∃ cw : Fin 2, (fun r => (M - lam • (1 : Matrix (Fin 2) (Fin 2) E)) r cw) ≠ 0 := by
    by_contra h; push Not at h
    have hzero : M = lam • (1 : Matrix (Fin 2) (Fin 2) E) :=
      Matrix.ext fun r c => sub_eq_zero.mp (congrFun (h c) r)
    have htr' : M.trace = 2 * lam := by rw [hzero, Matrix.trace_fin_two]; simp; ring
    exact hlam_ne (by linear_combination -htr - htr')
  obtain ⟨cy, hcy⟩ := hcol_y
  obtain ⟨cw, hcw⟩ := hcol_w
  let vy : Fin 2 → E := fun r => (M - lam⁻¹ • (1 : Matrix (Fin 2) (Fin 2) E)) r cy
  let vw : Fin 2 → E := fun r => (M - lam • (1 : Matrix (Fin 2) (Fin 2) E)) r cw
  have hMy : M *ᵥ vy = lam • vy := sl2_mul_col_eigenvector' M hM_det lam hlam0 htr cy
  have hMw : M *ᵥ vw = lam⁻¹ • vw := by
    simpa only [inv_inv] using sl2_mul_col_eigenvector' M hM_det lam⁻¹ (inv_ne_zero hlam0)
      (by rw [inv_inv, add_comm]; exact htr) cw
  let Δ : E := vw 0 * vy 1 - vw 1 * vy 0
  have hΔ_ne : Δ ≠ 0 := by
    intro hΔ0
    have hcollin : ∀ r : Fin 2, vw 0 * vy r = vy 0 * vw r ∧ vw 1 * vy r = vy 1 * vw r := fun r => by
      fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor
      · ring
      · linear_combination -hΔ0
      · linear_combination hΔ0
      · ring
    have hprop : ∀ a c : E, a • vy = c • vw → a = 0 ∧ c = 0 := fun a c hac => by
      have h1 : (lam * a) • vy = (lam⁻¹ * c) • vw := by
        have hMab := congrArg (M *ᵥ ·) hac
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hMy, hMw, smul_smul, smul_smul,
          mul_comm a, mul_comm c] at hMab
        exact hMab
      have ha0 : a = 0 := by
        by_contra ha
        have hcoeff : (lam - lam⁻¹) * a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hlam_ne) ha
        apply hcy; ext r
        have h1r := congrFun h1 r; have hacr := congrFun hac r
        simp only [Pi.smul_apply, smul_eq_mul] at h1r hacr
        have hz : ((lam - lam⁻¹) * a) * vy r = 0 := by linear_combination h1r - lam⁻¹ * hacr
        exact (mul_eq_zero.mp hz).resolve_left hcoeff
      have hc0 : c = 0 := by
        rw [ha0, zero_smul] at hac
        by_contra hc
        apply hcw; ext r
        exact (mul_eq_zero.mp (congrFun hac.symm r)).resolve_left hc
      exact ⟨ha0, hc0⟩
    have h0 := hprop (vw 0) (vy 0) (funext fun r => by simp only [Pi.smul_apply, smul_eq_mul]; exact (hcollin r).1)
    have h1 := hprop (vw 1) (vy 1) (funext fun r => by simp only [Pi.smul_apply, smul_eq_mul]; exact (hcollin r).2)
    apply hcw; ext r; fin_cases r
    · exact h0.1
    · exact h1.1
  have hy_ev := cyclicOp_ker_of_eigenvector hn m hlam0 hMy
  have hMw' : M *ᵥ (Δ⁻¹ • vw) = lam⁻¹ • (Δ⁻¹ • vw) := by rw [Matrix.mulVec_smul, hMw, smul_comm]
  have hw_ev := cyclicOp_ker_of_eigenvector hn m (inv_ne_zero hlam0) hMw'
  refine ⟨fun k => (cyclicMonoPrefix m k.val (by omega) *ᵥ vy) 0,
    fun k => (cyclicMonoPrefix m k.val (by omega) *ᵥ (Δ⁻¹ • vw)) 0, hy_ev.1, hw_ev.1, ?_⟩
  rw [hw_ev.2.1, hy_ev.2.1]
  simp only [Pi.smul_apply, smul_eq_mul]
  have : Δ⁻¹ * vw 0 * vy 1 - Δ⁻¹ * vw 1 * vy 0 = Δ⁻¹ * Δ := by dsimp only [Δ]; ring
  rw [this, inv_mul_cancel₀ hΔ_ne]

/-- Extend `φ : K →+* R` across a quadratic element `α ∈ L` satisfying `α^2 - tr_K * α + 1 = 0`
to a subfield `E ≤ L` containing `K` and `α`, sending `α` into `{μ, μ⁻¹}` whenever
`μ^2 - φ(tr_K) * μ + 1 = 0`. -/
theorem exists_quad_extension_hom {L R : Type*} [Field L] [Field R]
    (K : Subfield L) (φ : K →+* R) (tr_K : K)
    (α : L) (hα : α ^ 2 - (tr_K : L) * α + 1 = 0)
    (μ : R) (hμ0 : μ ≠ 0) (hμ : μ ^ 2 - φ tr_K * μ + 1 = 0) :
    ∃ (E : Subfield L) (Φ : E →+* R),
      K ≤ E ∧ α ∈ E ∧
      (∀ (x : K) (hx : (x : L) ∈ E), Φ ⟨x, hx⟩ = φ x) ∧
      (∀ hαE : α ∈ E, Φ ⟨α, hαE⟩ = μ ∨ Φ ⟨α, hαE⟩ = μ⁻¹) := by
  by_cases hmem : α ∈ K
  · refine ⟨K, φ, le_rfl, hmem, fun _ _ => rfl, fun hαK => ?_⟩
    have hqK : (⟨α, hαK⟩ : K) ^ 2 - tr_K * ⟨α, hαK⟩ + 1 = 0 := Subtype.ext (by simpa using hα)
    have hqR := congrArg φ hqK
    simp only [map_add, map_sub, map_pow, map_mul, map_one, map_zero] at hqR
    have hfac : (φ ⟨α, hαK⟩ - μ) * (φ ⟨α, hαK⟩ - μ⁻¹) = 0 := by
      have hμc : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0
      have htrR : φ tr_K = μ + μ⁻¹ := by
        have h1 : (μ + μ⁻¹ - φ tr_K) * μ = 0 := by linear_combination hμ + hμc
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hμ0)).symm
      rw [htrR] at hqR
      linear_combination hqR + hμc
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · have hα_sq : α ^ 2 = (tr_K : L) * α - 1 := by linear_combination hα
    have huniq : ∀ a₁ b₁ a₂ b₂ : K, (a₁ : L) + (b₁ : L) * α = (a₂ : L) + (b₂ : L) * α →
        a₁ = a₂ ∧ b₁ = b₂ := fun a₁ b₁ a₂ b₂ heq => by
      have hb : b₁ = b₂ := by
        by_contra hne
        have hsub : (b₁ : L) - (b₂ : L) ≠ 0 := fun h0 => hne (Subtype.ext (sub_eq_zero.mp h0))
        have hα_eq : α = (((a₂ - a₁) / (b₁ - b₂) : K) : L) := by
          push_cast; apply eq_div_of_mul_eq hsub; linear_combination heq
        rw [hα_eq] at hmem; exact hmem ((a₂ - a₁) / (b₁ - b₂)).2
      subst hb
      exact ⟨Subtype.ext (by linear_combination heq), rfl⟩
    let E : Subfield L :=
      { carrier := { x : L | ∃ a b : K, x = (a : L) + (b : L) * α }
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        neg_mem' := by
          rintro _ ⟨a, b, rfl⟩
          exact ⟨-a, -b, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * tr_K, ?_⟩
          push_cast; linear_combination (b₁ : L) * (b₂ : L) * hα_sq
        inv_mem' := by
          rintro x ⟨a, b, rfl⟩
          by_cases hx0 : (a : L) + (b : L) * α = 0
          · rw [hx0, _root_.inv_zero]; exact ⟨0, 0, by simp⟩
          · let N : K := a ^ 2 + tr_K * a * b + b ^ 2
            have hN_ne : (N : L) ≠ 0 := by
              intro hN0
              have hfac : ((a : L) + (b : L) * α) * ((a : L) + (b : L) * ((tr_K : L) - α)) = (N : L) := by
                dsimp only [N]; push_cast; linear_combination -(b : L) ^ 2 * hα_sq
              rw [hN0] at hfac
              have hconj0 : (a : L) + (b : L) * ((tr_K : L) - α) = 0 :=
                (mul_eq_zero.mp hfac).resolve_left hx0
              have hb0 : b = 0 := by
                by_contra hbne
                have hbl : (b : L) ≠ 0 := fun h0 => hbne (Subtype.ext h0)
                have hα_eq : α = ((tr_K + a / b : K) : L) := by
                  push_cast; field_simp [hbl]; linear_combination -hconj0
                rw [hα_eq] at hmem; exact hmem (tr_K + a / b).2
              subst hb0
              simp only [ZeroMemClass.coe_zero, zero_mul, add_zero] at hx0 hconj0
              exact hx0 hconj0
            refine ⟨(a + tr_K * b) / N, -b / N, ?_⟩
            apply inv_eq_of_mul_eq_one_left
            push_cast; field_simp [hN_ne]
            dsimp only [N]; push_cast; linear_combination -(b : L) ^ 2 * hα_sq }
    have hK_le : K ≤ E := fun x hx => ⟨⟨x, hx⟩, 0, by simp⟩
    have hα_E : α ∈ E := ⟨0, 1, by simp⟩
    let coords : E → K × K := fun x => (Classical.choose x.2, Classical.choose (Classical.choose_spec x.2))
    have hcoords_spec : ∀ x : E, (x : L) = ((coords x).1 : L) + ((coords x).2 : L) * α :=
      fun x => Classical.choose_spec (Classical.choose_spec x.2)
    have hcoords_eq : ∀ (x : E) (a b : K), (x : L) = (a : L) + (b : L) * α →
        coords x = (a, b) := fun x a b heq => by
      have h := huniq (coords x).1 (coords x).2 a b ((hcoords_spec x).symm.trans heq)
      exact Prod.ext h.1 h.2
    let Φ : E →+* R :=
      { toFun := fun x => φ (coords x).1 + φ (coords x).2 * μ
        map_zero' := by have hc : coords 0 = (0, 0) := hcoords_eq 0 0 0 (by simp); simp [hc]
        map_one' := by have hc : coords 1 = (1, 0) := hcoords_eq 1 1 0 (by simp); simp [hc]
        map_add' := fun x y => by
          have hc : coords (x + y) = ((coords x).1 + (coords y).1, (coords x).2 + (coords y).2) :=
            hcoords_eq (x + y) _ _ (by
              change (x : L) + (y : L) = _; rw [hcoords_spec x, hcoords_spec y]; push_cast; ring)
          simp only [hc, map_add]; ring
        map_mul' := fun x y => by
          let a₁ := (coords x).1; let b₁ := (coords x).2
          let a₂ := (coords y).1; let b₂ := (coords y).2
          have hc : coords (x * y) = (a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * tr_K) :=
            hcoords_eq (x * y) _ _ (by
              change (x : L) * (y : L) = _; rw [hcoords_spec x, hcoords_spec y]; push_cast
              linear_combination (b₁ : L) * (b₂ : L) * hα_sq)
          simp only [hc, map_sub, map_add, map_mul]
          linear_combination -(φ b₁ * φ b₂) * hμ }
    refine ⟨E, Φ, hK_le, hα_E, fun x hx => ?_, fun hαE => Or.inl ?_⟩
    · have hc : coords ⟨x, hx⟩ = (x, 0) := hcoords_eq ⟨x, hx⟩ x 0 (by simp); simp [Φ, hc]
    · have hc : coords ⟨α, hαE⟩ = (0, 1) := hcoords_eq ⟨α, hαE⟩ 0 1 (by simp); simp [Φ, hc]

end QuadExtensionHelpers
end SmallParameterStandardMap.Rigidity.R08
