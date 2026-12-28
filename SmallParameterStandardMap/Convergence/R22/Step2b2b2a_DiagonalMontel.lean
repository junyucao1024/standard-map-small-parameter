module

public import SmallParameterStandardMap.Convergence.R22.Step2b2b1_TerminalPropagation
public import SmallParameterStandardMap.Convergence.R27.Step4a_HolomorphicMontel
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# R22 Step 2b2b2a: Diagonal Montel Extraction & Full-Sequence Convergence on Disks

Pure complex-analytic helpers for `R22` L99–107:
1. `holo_prod_ball_subseq_limit`: wraps `R27.Step4.holomorphic_box_subseq_limit` for `ℂ → ℂ × ℂ`
   on `closedBall 0 R`, giving uniform convergence of `f`, `deriv f`, `deriv (deriv f)`.
2. `diagonal_entire_subseq_limit`: extracts a single strictly increasing subsequence `φ` and entire
   limits `u_lim j : ℂ → ℂ × ℂ` across all `(j, R) ∈ ℕ × ℕ`.
3. `entire_eq_of_real_eq`: identity theorem for entire maps `ℂ → ℂ × ℂ` agreeing on `ℝ`.
4. `full_seq_unif_of_unique_subseq`: upgrades unique subsequential limits to full-sequence uniform
   convergence of `u n j`, `deriv (u n j)`, and `deriv (deriv (u n j))` on every `closedBall 0 R`.
5. `uniform_norm2C_lower_bound_of_nonzero_real`: positive lower bound on `complexBox R r_box`
   from uniform convergence to a holomorphic limit nonvanishing on `[-R, R]`.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Classical

noncomputable section

private def prodToFin2 (p : ℂ × ℂ) : Fin 2 → ℂ := ![p.1, p.2]
private def fin2ToProd (v : Fin 2 → ℂ) : ℂ × ℂ := (v 0, v 1)

private lemma fin2ToProd_prodToFin2 (p : ℂ × ℂ) : fin2ToProd (prodToFin2 p) = p := by
  ext <;> simp [fin2ToProd, prodToFin2]

private lemma prodToFin2_norm (p : ℂ × ℂ) : ‖prodToFin2 p‖ = ‖p‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg p)]
    intro i; fin_cases i
    · rw [Prod.norm_def]; exact le_max_left _ _
    · rw [Prod.norm_def]; exact le_max_right _ _
  · rw [Prod.norm_def]
    exact max_le (by simpa [prodToFin2] using norm_le_pi_norm (prodToFin2 p) 0)
      (by simpa [prodToFin2] using norm_le_pi_norm (prodToFin2 p) 1)

private lemma prodToFin2_dist (p q : ℂ × ℂ) : dist (prodToFin2 p) (prodToFin2 q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : prodToFin2 p - prodToFin2 q = prodToFin2 (p - q) := by
    ext i; fin_cases i <;> simp [prodToFin2]
  rw [hsub, prodToFin2_norm]

private lemma differentiableOn_prodToFin2 {f : ℂ → ℂ × ℂ} {s : Set ℂ}
    (hf : DifferentiableOn ℂ f s) : DifferentiableOn ℂ (prodToFin2 ∘ f) s := by
  rw [differentiableOn_pi]
  intro i; fin_cases i
  · simpa [Function.comp_def, prodToFin2] using differentiable_fst.comp_differentiableOn hf
  · simpa [Function.comp_def, prodToFin2] using differentiable_snd.comp_differentiableOn hf

private lemma differentiableOn_fin2ToProd {g : ℂ → Fin 2 → ℂ} {s : Set ℂ}
    (hg : DifferentiableOn ℂ g s) : DifferentiableOn ℂ (fin2ToProd ∘ g) s := by
  have hpi := differentiableOn_pi.mp hg
  exact (hpi 0).prodMk (hpi 1)

private lemma deriv_prodToFin2 {f : ℂ → ℂ × ℂ} {w : ℂ} (hf : DifferentiableAt ℂ f w) :
    deriv (prodToFin2 ∘ f) w = prodToFin2 (deriv f w) := by
  have h1 : HasDerivAt (fun z => (f z).1) (deriv f w).1 w :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w hf.hasDerivAt
  have h2 : HasDerivAt (fun z => (f z).2) (deriv f w).2 w :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w hf.hasDerivAt
  have hpi : HasDerivAt (prodToFin2 ∘ f) (prodToFin2 (deriv f w)) w := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [prodToFin2, Function.comp_def] using h1
    · simpa [prodToFin2, Function.comp_def] using h2
  exact hpi.deriv

private lemma deriv_fin2ToProd {g : ℂ → Fin 2 → ℂ} {w : ℂ} (hg : DifferentiableAt ℂ g w) :
    deriv (fin2ToProd ∘ g) w = fin2ToProd (deriv g w) := by
  have h1 : HasDerivAt (fun z => g z 0) (deriv g w 0) w := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt
        w hg.hasDerivAt
  have h2 : HasDerivAt (fun z => g z 1) (deriv g w 1) w := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt
        w hg.hasDerivAt
  exact (h1.prodMk h2).deriv

private lemma closedBall_subset_complexBox_self {R : ℝ} (_hR : 0 ≤ R) :
    closedBall (0 : ℂ) R ⊆ complexBox R R := fun w hw => by
  rw [mem_closedBall, dist_zero_right] at hw
  exact ⟨(Complex.abs_re_le_norm w).trans (by linarith), (Complex.abs_im_le_norm w).trans hw⟩

private lemma openComplexBox_subset_ball_mul {R : ℝ} (_hR : 0 < R) :
    openComplexBox R (3 * R) ⊆ ball (0 : ℂ) (7 * R) := fun w hw => by
  rw [mem_ball, dist_zero_right]
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ < (R + 3 * R) + 3 * R := add_lt_add hw.1 hw.2
    _ = 7 * R := by ring

/-- Montel subsequential compactness on `closedBall 0 R` for `ℂ → ℂ × ℂ`, assuming uniform
holomorphic bounds on `ball 0 (7 * R)` (from `R27.Step4.holomorphic_box_subseq_limit`). -/
lemma holo_prod_ball_subseq_limit {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {u : ℕ → ℂ → ℂ × ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (u n) (ball (0 : ℂ) (7 * R)))
    (hbound : ∀ n, ∀ w ∈ ball (0 : ℂ) (7 * R), ‖u n w‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℂ → ℂ × ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ u_lim (ball (0 : ℂ) (R + R / 4)) ∧
      (∀ w ∈ closedBall (0 : ℂ) R, ‖u_lim w‖ ≤ M) ∧
      TendstoUniformlyOn (u ∘ φ) u_lim atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (u (φ n))) (deriv u_lim) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (u (φ n)))) (deriv (deriv u_lim)) atTop
        (closedBall (0 : ℂ) R) := by
  have hbox_sub := openComplexBox_subset_ball_mul hR
  obtain ⟨φ, Ψ, hφ_mono, hΨ_diff, hΨ_bd, hunif0, hunif1, hunif2⟩ :=
    holomorphic_box_subseq_limit (R := R) (r := 3 * R) hR (by linarith) hM
      (Φ := fun n => prodToFin2 ∘ u n)
      (fun n => differentiableOn_prodToFin2 ((hdiff n).mono hbox_sub))
      (fun n w hw => by rw [Function.comp_apply, prodToFin2_norm]; exact hbound n w (hbox_sub hw))
  let u_lim : ℂ → ℂ × ℂ := fin2ToProd ∘ Ψ
  have hcb_sub : closedBall (0 : ℂ) R ⊆ complexBox R ((3 * R) / 3) := by
    rw [show (3 * R) / 3 = R by ring]; exact closedBall_subset_complexBox_self hR.le
  have hcb_sub2 : closedBall (0 : ℂ) R ⊆ complexBox R ((3 * R) / 2) :=
    hcb_sub.trans (complexBox_mono (by linarith))
  have hball_sub : ball (0 : ℂ) (R + R / 4) ⊆ openComplexBox R ((3 * R) / 2) := fun w hw => by
    rw [mem_ball, dist_zero_right] at hw
    exact ⟨(Complex.abs_re_le_norm w).trans_lt (by linarith),
      (Complex.abs_im_le_norm w).trans_lt (by linarith)⟩
  have hU_open : IsOpen (openComplexBox R ((3 * R) / 2)) := isOpen_openComplexBox R ((3 * R) / 2)
  have hcb_in_U : closedBall (0 : ℂ) R ⊆ openComplexBox R ((3 * R) / 2) :=
    (closedBall_subset_ball (by linarith : R < R + R / 4)).trans hball_sub
  have hcb_in_big : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) (7 * R) :=
    closedBall_subset_ball (by linarith)
  have hderiv_u_eq : ∀ n, ∀ w ∈ ball (0 : ℂ) (7 * R),
      deriv (prodToFin2 ∘ u n) w = prodToFin2 (deriv (u n) w) := fun n w hw =>
    deriv_prodToFin2 ((hdiff n).differentiableAt (isOpen_ball.mem_nhds hw))
  have hderiv2_u_eq : ∀ n, ∀ w ∈ ball (0 : ℂ) (7 * R),
      deriv (deriv (prodToFin2 ∘ u n)) w = prodToFin2 (deriv (deriv (u n)) w) := fun n w hw => by
    have heq : deriv (prodToFin2 ∘ u n) =ᶠ[𝓝 w] prodToFin2 ∘ deriv (u n) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz => hderiv_u_eq n z hz
    rw [heq.deriv_eq]
    have hdu : DifferentiableOn ℂ (deriv (u n)) (ball (0 : ℂ) (7 * R)) :=
      ((hdiff n).deriv isOpen_ball)
    exact deriv_prodToFin2 (hdu.differentiableAt (isOpen_ball.mem_nhds hw))
  have hderiv_Ψ_eq : ∀ w ∈ openComplexBox R ((3 * R) / 2),
      deriv u_lim w = fin2ToProd (deriv Ψ w) := fun w hw =>
    deriv_fin2ToProd (hΨ_diff.differentiableAt (hU_open.mem_nhds hw))
  have hderiv2_Ψ_eq : ∀ w ∈ openComplexBox R ((3 * R) / 2),
      deriv (deriv u_lim) w = fin2ToProd (deriv (deriv Ψ) w) := fun w hw => by
    have heq : deriv u_lim =ᶠ[𝓝 w] fin2ToProd ∘ deriv Ψ :=
      Filter.eventually_of_mem (hU_open.mem_nhds hw) fun z hz => hderiv_Ψ_eq z hz
    rw [heq.deriv_eq]
    exact deriv_fin2ToProd ((hΨ_diff.deriv hU_open).differentiableAt (hU_open.mem_nhds hw))
  refine ⟨φ, u_lim, hφ_mono, (differentiableOn_fin2ToProd hΨ_diff).mono hball_sub,
    fun w hw => ?_, ?_, ?_, ?_⟩
  · have h1 := hΨ_bd w (hcb_sub2 hw)
    have heq : prodToFin2 (u_lim w) = Ψ w := by
      ext i; fin_cases i <;> simp [prodToFin2, u_lim, fin2ToProd]
    rwa [← prodToFin2_norm, heq]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine ((Metric.tendstoUniformlyOn_iff.mp (hunif0.mono hcb_sub2)) ε hε).mono fun n hn w hw => ?_
    have h := hn w hw
    have heq : prodToFin2 (u_lim w) = Ψ w := by
      ext i; fin_cases i <;> simp [prodToFin2, u_lim, fin2ToProd]
    rw [← prodToFin2_dist, heq]; exact h
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine ((Metric.tendstoUniformlyOn_iff.mp (hunif1.mono hcb_sub)) ε hε).mono fun n hn w hw => ?_
    have h := hn w hw
    have heq : prodToFin2 (deriv u_lim w) = deriv Ψ w := by
      rw [hderiv_Ψ_eq w (hcb_in_U hw)]; ext i; fin_cases i <;> simp [prodToFin2, fin2ToProd]
    rw [← prodToFin2_dist, heq, ← hderiv_u_eq (φ n) w (hcb_in_big hw)]; exact h
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine ((Metric.tendstoUniformlyOn_iff.mp (hunif2.mono hcb_sub)) ε hε).mono fun n hn w hw => ?_
    have h := hn w hw
    have heq : prodToFin2 (deriv (deriv u_lim) w) = deriv (deriv Ψ) w := by
      rw [hderiv2_Ψ_eq w (hcb_in_U hw)]; ext i; fin_cases i <;> simp [prodToFin2, fin2ToProd]
    rw [← prodToFin2_dist, heq, ← hderiv2_u_eq (φ n) w (hcb_in_big hw)]; exact h

/-- **Diagonal Montel extraction (`R22` L99):**
if `u n j : ℂ → ℂ × ℂ` is eventually holomorphic and uniformly bounded on every disk `ball 0 R`
for each fixed `j : ℕ`, extracts a single strictly increasing subsequence `φ : ℕ → ℕ` and entire
limits `u_lim j : ℂ → ℂ × ℂ` such that `u (φ n) j`, `deriv (u (φ n) j)`, and
`deriv (deriv (u (φ n) j))` converge uniformly to `u_lim j`, `deriv (u_lim j)`, and
`deriv (deriv (u_lim j))` on every `closedBall 0 R`. -/
theorem diagonal_entire_subseq_limit {u : ℕ → ℕ → ℂ → ℂ × ℂ}
    (hloc : ∀ (j : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      DifferentiableOn ℂ (u n j) (ball (0 : ℂ) R) ∧ ∀ w ∈ ball (0 : ℂ) R, ‖u n j w‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℕ → ℂ → ℂ × ℂ),
      StrictMono φ ∧
      (∀ j, Differentiable ℂ (u_lim j)) ∧
      (∀ (j : ℕ) (R : ℝ), 0 < R →
        TendstoUniformlyOn (fun n => u (φ n) j) (u_lim j) atTop (closedBall (0 : ℂ) R) ∧
        TendstoUniformlyOn (fun n => deriv (u (φ n) j)) (deriv (u_lim j)) atTop (closedBall (0 : ℂ) R) ∧
        TendstoUniformlyOn (fun n => deriv (deriv (u (φ n) j))) (deriv (deriv (u_lim j))) atTop
          (closedBall (0 : ℂ) R)) := by
  -- Helper: given any strictly increasing `ψ : ℕ → ℕ`, extract a further subsequence converging
  -- on `closedBall 0 (m + 1)` at index `j`
  have hstep_sub : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (g : ℂ → ℂ × ℂ),
        StrictMono τ ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) ((Nat.unpair k).2 + 1 + ((Nat.unpair k).2 + 1 : ℝ) / 4)) ∧
        TendstoUniformlyOn (fun n => u (ψ (τ n)) (Nat.unpair k).1) g atTop
          (closedBall (0 : ℂ) ((Nat.unpair k).2 + 1)) ∧
        TendstoUniformlyOn (fun n => deriv (u (ψ (τ n)) (Nat.unpair k).1)) (deriv g) atTop
          (closedBall (0 : ℂ) ((Nat.unpair k).2 + 1)) ∧
        TendstoUniformlyOn (fun n => deriv (deriv (u (ψ (τ n)) (Nat.unpair k).1))) (deriv (deriv g)) atTop
          (closedBall (0 : ℂ) ((Nat.unpair k).2 + 1)) := by
    intro k ψ hψ
    let j := (Nat.unpair k).1
    let R : ℝ := ((Nat.unpair k).2 : ℝ) + 1
    have hR : 0 < R := by positivity
    obtain ⟨M, hM, hev⟩ := hloc j (7 * R) (by linarith)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hψ.tendsto_atTop.eventually hev)
    let u' : ℕ → ℂ → ℂ × ℂ := fun n => u (ψ (n + N₀)) j
    obtain ⟨τ', g, hτ'_mono, hg_diff, _, hu0, hu1, hu2⟩ :=
      holo_prod_ball_subseq_limit hR hM (fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).1)
        (fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).2)
    refine ⟨fun n => τ' n + N₀, g, fun a b hab => Nat.add_lt_add_right (hτ'_mono hab) N₀,
      hg_diff, hu0, hu1, hu2⟩
  -- Build nested subsequences `sub k : ℕ → ℕ` inductively
  let chain : ℕ → { p : (ℕ → ℕ) × (ℂ → ℂ × ℂ) // StrictMono p.1 } :=
    Nat.rec ⟨(id, fun _ => 0), strictMono_id⟩ fun k prev =>
      let ex := hstep_sub k prev.1.1 prev.2
      ⟨(prev.1.1 ∘ ex.choose, ex.choose_spec.choose), prev.2.comp ex.choose_spec.choose_spec.1⟩
  have hchain_spec : ∀ k : ℕ,
      let j := (Nat.unpair k).1
      let R : ℝ := ((Nat.unpair k).2 : ℝ) + 1
      let ψ := (chain (k + 1)).1.1
      let g := (chain (k + 1)).1.2
      DifferentiableOn ℂ g (ball (0 : ℂ) (R + R / 4)) ∧
      TendstoUniformlyOn (fun n => u (ψ n) j) g atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (u (ψ n) j)) (deriv g) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (u (ψ n) j))) (deriv (deriv g)) atTop
        (closedBall (0 : ℂ) R) := fun k => by
    have hsp := (hstep_sub k (chain k).1.1 (chain k).2).choose_spec.choose_spec
    exact ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
  -- Each `chain (k + 1)` is a subsequence of `chain k`, hence for `k₁ ≤ k₂`, `chain k₂` is a
  -- subsequence of `chain k₁`
  have hsub_of_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ (chain k₂).1.1 = (chain k₁).1.1 ∘ σ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨σ, hσ, heq⟩ := ih
      let τ := (hstep_sub m (chain m).1.1 (chain m).2).choose
      have hτ : StrictMono τ := (hstep_sub m (chain m).1.1 (chain m).2).choose_spec.choose_spec.1
      refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
      change (chain m).1.1 ∘ τ = (chain k₁).1.1 ∘ (σ ∘ τ)
      rw [heq]; rfl
  -- Diagonal subsequence `φ n := (chain n).1.1 n`
  let φ : ℕ → ℕ := fun n => (chain n).1.1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨σ, hσ, heq⟩ := hsub_of_le (Nat.le_succ n)
    have hσ_ge : n + 1 ≤ σ (n + 1) := hσ.id_le (n + 1)
    have hlt : n < σ (n + 1) := by omega
    change (chain n).1.1 n < (chain (n + 1)).1.1 (n + 1)
    rw [heq, Function.comp_apply]
    exact (chain n).2 hlt
  -- Tail of `φ` is a subsequence of `chain (k + 1)`
  have hφ_tail : ∀ k : ℕ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n, φ (n + (k + 1)) = (chain (k + 1)).1.1 (σ n) := by
    intro k
    have hex : ∀ n : ℕ, ∃ m : ℕ, φ (n + (k + 1)) = (chain (k + 1)).1.1 m := fun n => by
      obtain ⟨τ, _, heq⟩ := hsub_of_le (show k + 1 ≤ n + (k + 1) by omega)
      exact ⟨τ (n + (k + 1)), by dsimp only [φ]; rw [heq]; rfl⟩
    choose σ hσ using hex
    refine ⟨σ, fun a b hab => ?_, hσ⟩
    have hlt : φ (a + (k + 1)) < φ (b + (k + 1)) := hφ_mono (Nat.add_lt_add_right hab (k + 1))
    rw [hσ a, hσ b] at hlt
    exact (chain (k + 1)).2.lt_iff_lt.mp hlt
  -- Uniform convergence of `u (φ n) j` on `closedBall 0 (m + 1)` to `g_{pair j m}`
  have hconv_pair : ∀ j m : ℕ,
      let k := Nat.pair j m
      let g := (chain (k + 1)).1.2
      DifferentiableOn ℂ g (ball (0 : ℂ) ((m : ℝ) + 1 + ((m : ℝ) + 1) / 4)) ∧
      TendstoUniformlyOn (fun n => u (φ n) j) g atTop (closedBall (0 : ℂ) ((m : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun n => deriv (u (φ n) j)) (deriv g) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (u (φ n) j))) (deriv (deriv g)) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1)) := by
    intro j m
    let k := Nat.pair j m
    have hunp : Nat.unpair k = (j, m) := Nat.unpair_pair j m
    have hsp := hchain_spec k
    rw [hunp] at hsp
    obtain ⟨σ, hσ, hσ_eq⟩ := hφ_tail k
    have hpull : ∀ {F_seq : ℕ → ℂ → ℂ × ℂ} {G : ℂ → ℂ × ℂ} {s : Set ℂ},
        TendstoUniformlyOn (fun n => F_seq ((chain (k + 1)).1.1 n)) G atTop s →
        TendstoUniformlyOn (fun n => F_seq (φ n)) G atTop s := by
      intro F_seq G s h
      rw [Metric.tendstoUniformlyOn_iff] at h ⊢
      intro ε hε
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hσ.tendsto_atTop.eventually (h ε hε))
      refine Filter.eventually_atTop.mpr ⟨M + (k + 1), fun n hn w hw => ?_⟩
      have h1 := hM (n - (k + 1)) (by omega) w hw
      have hsub : n - (k + 1) + (k + 1) = n := Nat.sub_add_cancel (by omega)
      have hfeq := hσ_eq (n - (k + 1))
      rw [hsub] at hfeq
      rwa [← hfeq] at h1
    exact ⟨hsp.1, hpull (F_seq := fun n => u n j) hsp.2.1,
      hpull (F_seq := fun n => deriv (u n j)) hsp.2.2.1,
      hpull (F_seq := fun n => deriv (deriv (u n j))) hsp.2.2.2⟩
  -- Glue limits across `m : ℕ` into an entire function `u_lim j`
  let u_lim : ℕ → ℂ → ℂ × ℂ := fun j w => (chain (Nat.pair j (Nat.floor ‖w‖) + 1)).1.2 w
  have hagree : ∀ j m : ℕ, ∀ w ∈ closedBall (0 : ℂ) ((m : ℝ) + 1),
      u_lim j w = (chain (Nat.pair j m + 1)).1.2 w := by
    intro j m w hw
    have hw_m0 : w ∈ closedBall (0 : ℂ) ((Nat.floor ‖w‖ : ℝ) + 1) := by
      rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖w‖).le
    have h1 := (hconv_pair j (Nat.floor ‖w‖)).2.1.tendsto_at hw_m0
    have h2 := (hconv_pair j m).2.1.tendsto_at hw
    exact tendsto_nhds_unique h1 h2
  have hlim_diff : ∀ j, Differentiable ℂ (u_lim j) := by
    intro j w
    let m := Nat.floor ‖w‖ + 1
    have hw_in : w ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]
      have hlt := Nat.lt_floor_add_one ‖w‖
      dsimp only [m]; push_cast; linarith
    have heq : u_lim j =ᶠ[𝓝 w] (chain (Nat.pair j m + 1)).1.2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_in) fun z hz =>
        hagree j m z (ball_subset_closedBall hz)
    have hda : DifferentiableAt ℂ (chain (Nat.pair j m + 1)).1.2 w :=
      (hconv_pair j m).1.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith [Nat.cast_nonneg (α := ℝ) m]) hw_in))
    exact hda.congr_of_eventuallyEq heq
  refine ⟨φ, u_lim, hφ_mono, hlim_diff, fun j R hR => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt R
  have hsub : closedBall (0 : ℂ) R ⊆ closedBall (0 : ℂ) ((m : ℝ) + 1) :=
    closedBall_subset_closedBall (by linarith)
  have hsub_open : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) ((m : ℝ) + 1) :=
    closedBall_subset_ball (by linarith)
  have hcp := hconv_pair j m
  have heq_cb : ∀ w ∈ closedBall (0 : ℂ) R, u_lim j w = (chain (Nat.pair j m + 1)).1.2 w :=
    fun w hw => hagree j m w (hsub hw)
  have hdeq_cb : ∀ w ∈ closedBall (0 : ℂ) R,
      deriv (u_lim j) w = deriv (chain (Nat.pair j m + 1)).1.2 w := fun w hw => by
    have heq : u_lim j =ᶠ[𝓝 w] (chain (Nat.pair j m + 1)).1.2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (hsub_open hw)) fun z hz =>
        hagree j m z (ball_subset_closedBall hz)
    exact heq.deriv_eq
  have hd2eq_cb : ∀ w ∈ closedBall (0 : ℂ) R,
      deriv (deriv (u_lim j)) w = deriv (deriv (chain (Nat.pair j m + 1)).1.2) w := fun w hw => by
    have h1 : deriv (u_lim j) =ᶠ[𝓝 w] deriv (chain (Nat.pair j m + 1)).1.2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (hsub_open hw)) fun z hz => by
        have heq : u_lim j =ᶠ[𝓝 z] (chain (Nat.pair j m + 1)).1.2 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun ξ hξ =>
            hagree j m ξ (ball_subset_closedBall hξ)
        exact heq.deriv_eq
    exact h1.deriv_eq
  refine ⟨?_, ?_, ?_⟩
  · exact (hcp.2.1.mono hsub).congr_right fun w hw => (heq_cb w hw).symm
  · exact (hcp.2.2.1.mono hsub).congr_right fun w hw => (hdeq_cb w hw).symm
  · exact (hcp.2.2.2.mono hsub).congr_right fun w hw => (hd2eq_cb w hw).symm

/-- Identity theorem for entire maps `ℂ → ℂ × ℂ`: if `f` and `g` are entire and agree on `ℝ`,
then `f = g` everywhere on `ℂ`. -/
lemma entire_eq_of_real_eq {f g : ℂ → ℂ × ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hreal : ∀ t : ℝ, f (t : ℂ) = g (t : ℂ)) : f = g := by
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (f w).1 = (g w).1 := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_, by rw [hreal], Complex.ofReal_ne_zero.mpr (half_pos hε).ne'⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
  have hfreq2 : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (f w).2 = (g w).2 := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_, by rw [hreal], Complex.ofReal_ne_zero.mpr (half_pos hε).ne'⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
  have hf1 : AnalyticOnNhd ℂ (fun w => (f w).1) univ :=
    (differentiable_fst.comp hf).differentiableOn.analyticOnNhd isOpen_univ
  have hg1 : AnalyticOnNhd ℂ (fun w => (g w).1) univ :=
    (differentiable_fst.comp hg).differentiableOn.analyticOnNhd isOpen_univ
  have hf2 : AnalyticOnNhd ℂ (fun w => (f w).2) univ :=
    (differentiable_snd.comp hf).differentiableOn.analyticOnNhd isOpen_univ
  have hg2 : AnalyticOnNhd ℂ (fun w => (g w).2) univ :=
    (differentiable_snd.comp hg).differentiableOn.analyticOnNhd isOpen_univ
  have h1 := hf1.eqOn_of_preconnected_of_frequently_eq hg1 isPreconnected_univ (mem_univ 0) hfreq
  have h2 := hf2.eqOn_of_preconnected_of_frequently_eq hg2 isPreconnected_univ (mem_univ 0) hfreq2
  funext w; exact Prod.ext (h1 (mem_univ w)) (h2 (mem_univ w))

/-- **Full-sequence uniform convergence from unique subsequential entire limit:**
if `u n j` is eventually uniformly bounded and holomorphic on every ball, and every convergent
subsequence `(φ, u_lim)` satisfies `u_lim = u_canon`, then the FULL sequence `u n j`,
`deriv (u n j)`, and `deriv (deriv (u n j))` converges uniformly to `u_canon j`,
`deriv (u_canon j)`, `deriv (deriv (u_canon j))` on every `closedBall 0 R`. -/
theorem full_seq_unif_of_unique_subseq {u : ℕ → ℕ → ℂ → ℂ × ℂ} {u_canon : ℕ → ℂ → ℂ × ℂ}
    (hloc : ∀ (j : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      DifferentiableOn ℂ (u n j) (ball (0 : ℂ) R) ∧ ∀ w ∈ ball (0 : ℂ) R, ‖u n j w‖ ≤ M)
    (huniq : ∀ (φ : ℕ → ℕ) (u_lim : ℕ → ℂ → ℂ × ℂ),
      StrictMono φ → (∀ j, Differentiable ℂ (u_lim j)) →
      (∀ (j : ℕ) (R : ℝ), 0 < R →
        TendstoUniformlyOn (fun n => u (φ n) j) (u_lim j) atTop (closedBall (0 : ℂ) R) ∧
        TendstoUniformlyOn (fun n => deriv (u (φ n) j)) (deriv (u_lim j)) atTop (closedBall (0 : ℂ) R) ∧
        TendstoUniformlyOn (fun n => deriv (deriv (u (φ n) j))) (deriv (deriv (u_lim j))) atTop
          (closedBall (0 : ℂ) R)) →
      ∀ j, u_lim j = u_canon j) :
    (∀ j, Differentiable ℂ (u_canon j)) ∧
    (∀ (j : ℕ) (R : ℝ), 0 < R →
      TendstoUniformlyOn (fun n => u n j) (u_canon j) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (u n j)) (deriv (u_canon j)) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (u n j))) (deriv (deriv (u_canon j))) atTop
        (closedBall (0 : ℂ) R)) := by
  -- First check `u_canon` is entire via one diagonal extraction
  obtain ⟨φ₀, u₀, hφ₀, hu₀_diff, hu₀_unif⟩ := diagonal_entire_subseq_limit hloc
  have hcanon_diff : ∀ j, Differentiable ℂ (u_canon j) := fun j => by
    rw [← huniq φ₀ u₀ hφ₀ hu₀_diff hu₀_unif j]; exact hu₀_diff j
  -- Contradiction helper: if a sequence `F n` does not converge uniformly to `G` on `K`,
  -- extract `ε > 0`, `ψ` strict mono, and `w_n ∈ K` with `ε ≤ dist (G (w_n)) (F (ψ n) (w_n))`
  have hcontra : ∀ (F : ℕ → ℂ → ℂ × ℂ) (G : ℂ → ℂ × ℂ) (K : Set ℂ),
      (∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
        TendstoUniformlyOn (fun n => F (ψ (τ n))) G atTop K) →
      TendstoUniformlyOn F G atTop K := by
    intro F G K hsub
    by_contra hnot
    rw [Metric.tendstoUniformlyOn_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    -- Extract strictly increasing `ψ` along which `∃ w ∈ K, ε ≤ dist (G w) (F (ψ n) w)`
    have hex_next : ∀ N : ℕ, ∃ n ≥ N, ∃ w ∈ K, ε ≤ dist (G w) (F n w) := fun N => by
      obtain ⟨n, hn, w, hw, hdist⟩ := (Filter.frequently_atTop.mp hfreq) N
      exact ⟨n, hn, w, hw, hdist⟩
    let ψ : ℕ → ℕ := Nat.rec (hex_next 0).choose fun _ prev => (hex_next (prev + 1)).choose
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n =>
      Nat.lt_of_succ_le (hex_next (ψ n + 1)).choose_spec.1
    have hψ_bad : ∀ n, ∃ w ∈ K, ε ≤ dist (G w) (F (ψ n) w) := fun n => by
      cases n with
      | zero => exact (hex_next 0).choose_spec.2
      | succ n => exact (hex_next (ψ n + 1)).choose_spec.2
    obtain ⟨τ, _, hτ_unif⟩ := hsub ψ hψ_mono
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hτ_unif) ε hε)
    obtain ⟨w, hw, hge⟩ := hψ_bad (τ N)
    exact not_lt.mpr hge (hN N le_rfl w hw)
  -- For any subsequence `ψ`, `diagonal_entire_subseq_limit` on `u ∘ ψ` yields a further
  -- subsequence converging to `u_canon`
  have hsub_all : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ (j : ℕ) (R : ℝ), 0 < R →
        TendstoUniformlyOn (fun n => u (ψ (τ n)) j) (u_canon j) atTop (closedBall (0 : ℂ) R) ∧
        TendstoUniformlyOn (fun n => deriv (u (ψ (τ n)) j)) (deriv (u_canon j)) atTop (closedBall (0 : ℂ) R) ∧
        TendstoUniformlyOn (fun n => deriv (deriv (u (ψ (τ n)) j))) (deriv (deriv (u_canon j))) atTop
          (closedBall (0 : ℂ) R) := by
    intro ψ hψ
    have hloc_ψ : ∀ (j : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
        DifferentiableOn ℂ (u (ψ n) j) (ball (0 : ℂ) R) ∧ ∀ w ∈ ball (0 : ℂ) R, ‖u (ψ n) j w‖ ≤ M :=
      fun j R hR => let ⟨M, hM, hev⟩ := hloc j R hR; ⟨M, hM, hψ.tendsto_atTop.eventually hev⟩
    obtain ⟨τ, u_lim, hτ, hdiff_lim, hunif_lim⟩ := diagonal_entire_subseq_limit hloc_ψ
    have heq := huniq (ψ ∘ τ) u_lim (hψ.comp hτ) hdiff_lim hunif_lim
    refine ⟨τ, hτ, fun j R hR => ?_⟩
    have h := hunif_lim j R hR
    rwa [heq j] at h
  refine ⟨hcanon_diff, fun j R hR => ⟨?_, ?_, ?_⟩⟩
  · exact hcontra _ _ _ fun ψ hψ => let ⟨τ, hτ, h⟩ := hsub_all ψ hψ; ⟨τ, hτ, (h j R hR).1⟩
  · exact hcontra _ _ _ fun ψ hψ => let ⟨τ, hτ, h⟩ := hsub_all ψ hψ; ⟨τ, hτ, (h j R hR).2.1⟩
  · exact hcontra _ _ _ fun ψ hψ => let ⟨τ, hτ, h⟩ := hsub_all ψ hψ; ⟨τ, hτ, (h j R hR).2.2⟩

/-- Positive uniform lower bound on `norm2C (f n w)` over a small complex box `complexBox R r_box`
when `f n → f_lim` uniformly on `closedBall 0 (R + 1)` and `f_lim` is continuous and nonvanishing
on `[-R, R]`. -/
lemma uniform_norm2C_lower_bound_of_nonzero_real {f : ℕ → ℂ → ℂ × ℂ} {f_lim : ℂ → ℂ × ℂ}
    {R : ℝ} (hR : 0 < R) (hcont : ContinuousOn f_lim (closedBall (0 : ℂ) (R + 1)))
    (hnonz : ∀ t ∈ Icc (-R) R, f_lim (t : ℂ) ≠ (0, 0))
    (hunif : TendstoUniformlyOn f f_lim atTop (closedBall (0 : ℂ) (R + 1))) :
    ∃ c_vel r_box : ℝ, 0 < c_vel ∧ 0 < r_box ∧ r_box ≤ 1 / 2 ∧
      (∀ w ∈ complexBox R r_box, c_vel ≤ norm2C (f_lim w)) ∧
      (∀ᶠ n in atTop, ∀ w ∈ complexBox R r_box, c_vel ≤ norm2C (f n w)) := by
  have hnorm_cont : ContinuousOn (fun w => norm2C (f_lim w)) (closedBall (0 : ℂ) (R + 1)) := by
    unfold norm2C
    exact (((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)).sqrt).comp_continuousOn hcont
  have hIcc_compact : IsCompact (Complex.ofReal '' Icc (-R) R) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hIcc_sub : Complex.ofReal '' Icc (-R) R ⊆ closedBall (0 : ℂ) (R + 1) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have habs : |t| ≤ R := abs_le.mpr ht
    linarith
  have hIcc_ne : (Complex.ofReal '' Icc (-R) R).Nonempty := ⟨(0 : ℂ), 0, ⟨by linarith, by linarith⟩, by simp⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hIcc_compact.exists_isMinOn hIcc_ne (hnorm_cont.mono hIcc_sub)
  obtain ⟨t₀, ht₀, rfl⟩ := hw₀_mem
  have hm_pos : 0 < norm2C (f_lim (t₀ : ℂ)) := by
    have hne := hnonz t₀ ht₀
    unfold norm2C
    refine Real.sqrt_pos.mpr ?_
    by_contra hle; push Not at hle
    have h1 : ‖(f_lim (t₀ : ℂ)).1‖ = 0 := by nlinarith [sq_nonneg ‖(f_lim (t₀ : ℂ)).1‖, sq_nonneg ‖(f_lim (t₀ : ℂ)).2‖]
    have h2 : ‖(f_lim (t₀ : ℂ)).2‖ = 0 := by nlinarith [sq_nonneg ‖(f_lim (t₀ : ℂ)).1‖, sq_nonneg ‖(f_lim (t₀ : ℂ)).2‖]
    exact hne (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
  set m := norm2C (f_lim (t₀ : ℂ))
  have huc : UniformContinuousOn (fun w => norm2C (f_lim w)) (closedBall (0 : ℂ) (R + 1)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hnorm_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (m / 3) (by positivity)
  let r_box : ℝ := min (1 / 2) (δ / 3)
  have hr_pos : 0 < r_box := lt_min (by norm_num) (by positivity)
  have hr_le : r_box ≤ 1 / 2 := min_le_left _ _
  have hbox_in : complexBox R r_box ⊆ closedBall (0 : ℂ) (R + 1) := fun w hw => by
    rw [mem_closedBall, dist_zero_right]
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ (R + r_box) + r_box := add_le_add hw.1 hw.2
      _ ≤ R + 1 := by linarith
  have hlim_lb : ∀ w ∈ complexBox R r_box, (2 * m / 3) ≤ norm2C (f_lim w) := by
    intro w hw
    let t_cl : ℝ := max (-R) (min R w.re)
    have ht_cl : t_cl ∈ Icc (-R) R := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hre_dist : |w.re - t_cl| ≤ r_box := by
      have h1 : -(R + r_box) ≤ w.re ∧ w.re ≤ R + r_box := abs_le.mp hw.1
      dsimp only [t_cl]
      by_cases hhi : R ≤ w.re
      · rw [min_eq_left hhi, max_eq_right (by linarith : -R ≤ R), abs_of_nonneg (by linarith)]; linarith
      · push Not at hhi; rw [min_eq_right hhi.le]
        by_cases hlo : w.re ≤ -R
        · rw [max_eq_left hlo, abs_of_nonpos (by linarith)]; linarith
        · push Not at hlo; rw [max_eq_right hlo.le, sub_self, abs_zero]; exact hr_pos.le
    have hdist_w : dist w (t_cl : ℂ) < δ := by
      rw [dist_eq_norm]
      calc ‖w - (t_cl : ℂ)‖ ≤ |(w - (t_cl : ℂ)).re| + |(w - (t_cl : ℂ)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |w.re - t_cl| + |w.im| := by simp
        _ ≤ r_box + r_box := add_le_add hre_dist hw.2
        _ < δ := by linarith [min_le_right (1 / 2 : ℝ) (δ / 3)]
    have hmin_cl : m ≤ norm2C (f_lim (t_cl : ℂ)) := hw₀_min ⟨t_cl, ht_cl, rfl⟩
    have hnd := hδ w (hbox_in hw) (t_cl : ℂ) (hIcc_sub ⟨t_cl, ht_cl, rfl⟩) hdist_w
    rw [Real.dist_eq] at hnd
    linarith [(abs_sub_le_iff.mp hnd.le).2]
  refine ⟨m / 3, r_box, by positivity, hr_pos, hr_le, fun w hw => by linarith [hlim_lb w hw], ?_⟩
  have hev := (Metric.tendstoUniformlyOn_iff.mp hunif) (m / 6) (by positivity)
  refine hev.mono fun n hn w hw => ?_
  have hd := hn w (hbox_in hw); rw [dist_comm, dist_eq_norm] at hd
  have hdiff_2c : norm2C (f n w - f_lim w) ≤ Real.sqrt 2 * (m / 6) := by
    have h1 : ‖(f n w - f_lim w).1‖ ≤ m / 6 :=
      ((le_max_left _ _).trans ((Prod.norm_def (f n w - f_lim w)).symm ▸ hd.le))
    have h2 : ‖(f n w - f_lim w).2‖ ≤ m / 6 :=
      ((le_max_right _ _).trans ((Prod.norm_def (f n w - f_lim w)).symm ▸ hd.le))
    unfold norm2C
    calc Real.sqrt (‖(f n w - f_lim w).1‖ ^ 2 + ‖(f n w - f_lim w).2‖ ^ 2)
        ≤ Real.sqrt ((m / 6) ^ 2 + (m / 6) ^ 2) :=
          Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
            (pow_le_pow_left₀ (norm_nonneg _) h2 2))
      _ = Real.sqrt (2 * (m / 6) ^ 2) := by ring_nf
      _ = Real.sqrt 2 * (m / 6) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have htri : norm2C (f_lim w) ≤ norm2C (f n w) + norm2C (f n w - f_lim w) := by
    have h := norm2C_add_le (f n w) (-(f n w - f_lim w))
    have hneg : norm2C (-(f n w - f_lim w)) = norm2C (f n w - f_lim w) := by
      simp [norm2C, norm_sub_rev]
    rw [hneg] at h
    simpa [sub_eq_add_neg, add_assoc] using h
  linarith [hlim_lb w hw, mul_le_mul_of_nonneg_right hsq2 (by positivity : (0 : ℝ) ≤ m / 6)]

end

end SmallParameterStandardMap.R22.Step2b2
