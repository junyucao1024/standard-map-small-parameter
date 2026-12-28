module

public import SmallParameterStandardMap.Rigidity.R11.Step4b1_FiniteGrids

@[expose] public section

/-!
# Comparison of the finite interpolants

On each good row, at least n of the horizontal interpolation nodes are exact
zeros of the difference from the vertical datum. This gives a geometric bound
on that row. At a fixed complex height, use n well-spaced common rows to
compare two successive interpolants throughout a small bidisk.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open ArcCharts


lemma norm_pair_le_of_zeros {T : Finset ℝ} {n : ℕ} {w : ℝ → ℂ} {f : ℂ → ℂ × ℂ}
    {R ρ A : ℝ} (hR : 0 < R) (hρ : ρ ≤ R / 4)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hA : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ A)
    (hcard : T.card = n) (hi : InjOn w T) (hw : ∀ a ∈ T, ‖w a‖ ≤ ρ)
    (hzero : ∀ a ∈ T, f (w a) = 0) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖f z‖ ≤ A * (8 * ρ / R) ^ n := by
  rw [Prod.norm_def]
  exact max_le
    (norm_le_of_finite_zeros hR hρ hf.fst
      (fun z hz => (norm_fst_le _).trans (hA z hz)) hcard hi hw
      (fun a ha => congrArg Prod.fst (hzero a ha)) hz)
    (norm_le_of_finite_zeros hR hρ hf.snd
      (fun z hz => (norm_snd_le _).trans (hA z hz)) hcard hi hw
      (fun a ha => congrArg Prod.snd (hzero a ha)) hz)

lemma norm_pair_le_of_nodes {T : Finset ℝ} {n : ℕ} {w : ℝ → ℂ} {f : ℂ → ℂ × ℂ}
    {R ρ A B D : ℝ} (hR : 0 < R) (hρ : ρ ≤ R / 4)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hA : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ A) (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hcard : T.card = n) (hi : InjOn w T) (hw : ∀ a ∈ T, ‖w a‖ ≤ ρ)
    (hsep : ∀ a ∈ T, (ρ / D) ^ (T.card - 1) ≤ ∏ b ∈ T.erase a, ‖w a - w b‖)
    (hB : ∀ a ∈ T, ‖f (w a)‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖f z‖ ≤ B * (16 * D) ^ n + A * (8 * ρ / R) ^ n := by
  rw [Prod.norm_def]
  exact max_le
    (norm_le_of_finite_nodes hR hρ hf.fst
      (fun z hz => (norm_fst_le _).trans (hA z hz)) hn hD hcard hi hw hsep
      (fun a ha => (norm_fst_le _).trans (hB a ha)) hz)
    (norm_le_of_finite_nodes hR hρ hf.snd
      (fun z hz => (norm_snd_le _).trans (hA z hz)) hn hD hcard hi hw hsep
      (fun a ha => (norm_snd_le _).trans (hB a ha)) hz)

/-- Smallness conditions independent of the number of nodes. -/
structure SmallScale (r N D K : ℝ) : Prop where
  hr : 0 < r
  hr1 : r < 1
  hN : 3 ≤ N
  hD : 1 ≤ D
  hK : 1 ≤ K
  radius : N * r ≤ Real.sqrt r / 4
  gain : K^2 * (8 * (N*r) / Real.sqrt r) * (16 * (N * (2*D))) ≤ 1/2

namespace SmallScale

variable {r N D K : ℝ}

lemma eventually_small (hN : 3 ≤ N) (hD : 1 ≤ D) (hK : 1 ≤ K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, SmallScale r N D K := by
  have ht : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have h1 : Tendsto (fun r => N * Real.sqrt r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := N)).mul ht
  have h2 : Tendsto (fun r => K^2 * (8 * N * Real.sqrt r) * (16 * (N * (2*D))))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := K^2)).mul
      ((tendsto_const_nhds (x := 8*N)).mul ht)).mul (tendsto_const_nhds (x := 16 * (N*(2*D))))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r hr hr1 hp hq
  have hr' : 0 < r := hr
  have hs := Real.sqrt_pos_of_pos hr'
  have hsq := Real.sq_sqrt hr'.le
  refine ⟨hr,hr1,hN,hD,hK,?_,?_⟩
  · calc
      _ = (N * Real.sqrt r) * Real.sqrt r := by rw [mul_assoc, ← sq, hsq]
      _ ≤ (1/4) * Real.sqrt r := mul_le_mul_of_nonneg_right (le_of_lt hp) hs.le
      _ = _ := by ring
  · rw [show 8 * (N*r) / Real.sqrt r = 8 * N * Real.sqrt r by
        rw [div_eq_iff hs.ne', mul_assoc (8*N), ← sq, hsq]; ring]
    exact le_of_lt hq

variable (S : SmallScale r N D K)

include S

lemma sqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos_of_pos S.hr

lemma sqrt_lt : Real.sqrt r < 1 :=
  (Real.sqrt_lt' zero_lt_one).mpr (by simpa using S.hr1)

lemma inner_lt : N*r < Real.sqrt r := S.radius.trans_lt (by linarith [S.sqrt_pos])

lemma inner_pos : 0 < N*r := mul_pos (by linarith [S.hN]) S.hr

lemma cross_lt : 2*r < N*r := mul_lt_mul_of_pos_right (by linarith [S.hN]) S.hr

lemma sep_one : 1 ≤ N * (2*D) := one_le_mul_of_one_le_of_one_le
  (by linarith [S.hN]) (by linarith [S.hD])

lemma factor_one : 1 ≤ 16 * (N * (2*D)) :=
  one_le_mul_of_one_le_of_one_le (by norm_num) S.sep_one

lemma decay : K^2 * (8 * (N*r) / Real.sqrt r) ≤ 1/2 := by
  have h := S.gain
  exact le_trans (le_mul_of_one_le_right
    (mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (by norm_num) S.inner_pos.le) S.sqrt_pos.le))
    S.factor_one) h

end SmallScale

namespace ArcCharts.Prepared

variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {r C M D K N : ℝ}
    (P : Prepared E Θ r C M)

/-- Interpolation at a grid of size 2n by 2n. Only the horizontal identities
are needed from this point on. -/
structure Approximation (D K : ℝ) (n : ℕ) where
  grid : P.Grid D n
  f : ℂ × ℂ → ℂ × ℂ
  diff : DifferentiableOn ℂ f (ball 0 1)
  trace : ∀ b ∈ grid.B, ∀ x : ℂ, ‖x‖ < 1 → f (x,P.H.g b x) = P.H.u b x
  bound : ∀ x y : ℂ, ‖x‖ ≤ Real.sqrt r → ‖y‖ ≤ Real.sqrt r → ‖f (x,y)‖ ≤ K ^ (2*n)

lemma cross_fst_le (S : SmallScale r N D K) {p : ℝ × ℝ} (hp : p ∈ P.K) :
    ‖((P.cross p).1 : ℂ)‖ ≤ N*r := by
  rw [Complex.norm_real]
  exact (norm_fst_le _).trans ((P.small p (P.sub hp)).trans S.cross_lt.le)

lemma cross_snd_le (S : SmallScale r N D K) {p : ℝ × ℝ} (hp : p ∈ P.K) :
    ‖((P.cross p).2 : ℂ)‖ ≤ N*r := by
  rw [Complex.norm_real]
  exact (norm_snd_le _).trans ((P.small p (P.sub hp)).trans S.cross_lt.le)

lemma cross_snd_inj (hr : 0 < r) (a : ℝ) :
    InjOn (fun b => ((P.cross (a,b)).2 : ℂ)) {b | (a,b) ∈ P.K} := by
  intro b hb c hc heq
  have h₁ : ((P.cross (a,b)).1 : ℂ) = ((P.cross (a,c)).1 : ℂ) := by
    rw [← P.eq_g (a,b) (P.sub hb), ← P.eq_g (a,c) (P.sub hc)]
    exact congrArg (P.G.g a) heq
  have hpt : P.cross (a,b) = P.cross (a,c) :=
    Prod.ext (Complex.ofReal_injective h₁) (Complex.ofReal_injective heq)
  have hle := P.lower (a,b) (P.sub hb) (a,c) (P.sub hc)
  rw [hpt,sub_self,norm_zero] at hle
  exact congrArg Prod.snd (sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right hle (by positivity))))

lemma graph_le (S : SmallScale r N D K) (hC : C ≤ N) {a : ℝ} (ha : a ∈ P.G.A)
    {y : ℂ} (hy : ‖y‖ < Real.sqrt r) :
    ‖P.G.g a y‖ ≤ N*r :=
  (P.G.g_bound a ha y (mem_ball_zero_iff.mpr (by linarith [S.sqrt_lt]))).trans
    (mul_le_mul_of_nonneg_right hC S.hr.le)

lemma graph_inj (S : SmallScale r N D K) {y : ℂ} (hy : ‖y‖ < Real.sqrt r) :
    InjOn (fun a => P.G.g a y) P.G.A := by
  intro a ha b hb heq
  have hle := P.G.lower a ha b hb y (mem_ball_zero_iff.mpr (by linarith [S.sqrt_lt]))
  dsimp only at heq
  rw [heq,sub_self,norm_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (nonpos_of_mul_nonpos_right hle (half_pos S.hr)))

namespace Approximation

variable {P} {n : ℕ} (L : P.Approximation D K n)

/-- Error on one source graph through a good row. -/
lemma row_estimate (S : SmallScale r N D K) (hC : C ≤ N) {a : ℝ} (ha : a ∈ L.grid.U)
    {y : ℂ} (hy : ‖y‖ ≤ N*r) :
    ‖L.f (P.G.g a y,y) - P.G.u a y‖ ≤
      (K^(2*n) + M) * (8 * (N*r) / Real.sqrt r)^n := by
  let f := fun w : ℂ => L.f (P.G.g a w, w) - P.G.u a w
  have ha' := L.grid.sub ha
  have hdom : ball (0 : ℂ) (Real.sqrt r) ⊆ ball (0 : ℂ) 2 :=
    ball_subset_ball (by linarith [S.sqrt_lt])
  have hmap : MapsTo (fun w => (P.G.g a w, w)) (ball 0 (Real.sqrt r)) (ball 0 1) := by
    intro w hw
    have hw' := mem_ball_zero_iff.mp hw
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((P.graph_le S hC ha' hw').trans_lt (S.inner_lt.trans S.sqrt_lt))
      (hw'.trans S.sqrt_lt)
  have hd : DifferentiableOn ℂ f (ball 0 (Real.sqrt r)) :=
    (L.diff.comp (((P.G.g_diff a ha').mono hdom).prodMk differentiableOn_id) hmap).sub
      ((P.G.u_diff a ha').mono hdom)
  have hbd : ∀ w : ℂ, ‖w‖ < Real.sqrt r → ‖f w‖ ≤ K^(2*n) + M := by
    intro w hw
    exact (norm_sub_le _ _).trans (add_le_add (L.bound _ _
      ((P.graph_le S hC ha' hw).trans S.inner_lt.le) hw.le)
        (P.G.u_bound a ha' _ (hdom (mem_ball_zero_iff.mpr hw))))
  obtain ⟨T,hT,hcard,hhits⟩ := L.grid.hits a ha
  refine norm_pair_le_of_zeros S.sqrt_pos S.radius hd hbd hcard
    ((P.cross_snd_inj S.hr a).mono (fun _ hb => hhits _ hb))
      (fun _ hb => P.cross_snd_le S (hhits _ hb)) ?_ hy
  intro b hb
  have hp := hhits b hb
  let x : ℂ := (P.cross (a,b)).1
  let y' : ℂ := (P.cross (a,b)).2
  have hx : ‖x‖ < 1 := (P.cross_fst_le S hp).trans_lt (S.inner_lt.trans S.sqrt_lt)
  have hg : P.G.g a y' = x := P.eq_g _ (P.sub hp)
  have hh : P.H.g b x = y' := P.eq_h _ (P.sub hp)
  have hdata : P.G.u a y' = P.H.u b x := (P.eq_u _ hp).trans (P.eq_v _ hp).symm
  have hl := L.trace b (hT hb) x hx
  rw [hh] at hl
  change L.f (P.G.g a y',y') - P.G.u a y' = 0
  rw [hg,hl,hdata,sub_self]


/-- Move all growth in the degree into the geometric factor. -/
private lemma row_rate {q : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K) (hM : 0 ≤ M) (n : ℕ) :
    (K^(2*n) + M) * q^n ≤ (1+M) * (K^2*q)^n := by
  rw [pow_mul,mul_pow,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq _)
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right hM (one_le_pow₀ (one_le_pow₀ hK)))

lemma row_decay (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M)
    {a : ℝ} (ha : a ∈ L.grid.U) {y : ℂ} (hy : ‖y‖ ≤ N*r) :
    ‖L.f (P.G.g a y,y) - P.G.u a y‖ ≤ (1+M) * (1/2 : ℝ)^n := by
  have hq := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) S.inner_pos.le) S.sqrt_pos.le
  exact (L.row_estimate S hC ha hy).trans ((row_rate hq S.hK hM n).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hq) S.decay _) (by positivity)))

private lemma comparison_rate {q W : ℝ} (hq : 0 ≤ q) (hW : 0 ≤ W)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hdec : K^2*q ≤ 1/2) (hgain : K^2*q*W ≤ 1/2)
    (n : ℕ) :
    ((K^(2*(n+1)) + M) * q^(n+1) + (K^(2*n) + M) * q^n) * W^n +
        (K^(2*(n+1)) + K^(2*n)) * q^n ≤ (2*(1+M)+(K^2+1)) * (1/2:ℝ)^n := by
  have hb : 0 ≤ K^2*q := mul_nonneg (sq_nonneg _) hq
  have hs : (K^2*q)^(n+1) ≤ (K^2*q)^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hb _) (by linarith)
  rw [add_mul (2*(1+M))]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ((1+M) * (K^2*q)^n + (1+M) * (K^2*q)^n) * W^n :=
        mul_le_mul_of_nonneg_right (add_le_add
          ((row_rate hq hK hM (n+1)).trans (mul_le_mul_of_nonneg_left hs (by positivity)))
          (row_rate hq hK hM n)) (pow_nonneg hW _)
      _ = 2*(1+M) * (K^2*q*W)^n := by rw [mul_pow (K^2*q)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hb hW) hgain _) (by positivity)
  · calc
      _ = (K^2+1) * (K^2*q)^n := by
        rw [pow_mul,pow_mul,pow_succ,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hdec _) (by positivity)

/-- Consecutive interpolants differ by a summable bound, uniformly on
the entire closed inner bidisk. -/
lemma compare (L' : P.Approximation D K (n+1)) (hn : 1 ≤ n) (hs : GridSupply D)
    (S : SmallScale r N D K) (hC : C ≤ N) (hM : 0 ≤ M)
    {x y : ℂ} (hx : ‖x‖ ≤ N*r) (hy : ‖y‖ ≤ N*r) :
    ‖L'.f (x,y) - L.f (x,y)‖ ≤ (2*(1+M)+(K^2+1)) * (1/2:ℝ)^n := by
  have hy' := hy.trans_lt S.inner_lt
  obtain ⟨T,hcard,hT,hsep⟩ := hs.line (L.grid.meas.inter L'.grid.meas)
    (fun _ ha => P.G.sub (L.grid.sub ha.1)) (P.common_rows_length L.grid.loss L'.grid.loss) hn
  have hT' : (↑T : Set ℝ) ⊆ P.G.A := fun _ ha => L.grid.sub (hT ha).1
  let w := fun a => P.G.g a y
  have hprod : ∀ a ∈ T, (N*r / (N * (2*D))) ^ (T.card - 1) ≤
      ∏ b ∈ T.erase a, ‖w a - w b‖ := by
    have hN : N ≠ 0 := by linarith [S.hN]
    rw [mul_div_mul_left _ _ hN]
    exact fun a ha => hsep.map S.hr.le (w := w) (fun a ha b hb =>
      P.G.lower a (hT' ha) b (hT' hb) y
        (mem_ball_zero_iff.mpr (by linarith [S.sqrt_lt]))) ha
  let f := fun z : ℂ => L'.f (z,y) - L.f (z,y)
  have hmap : MapsTo (fun z : ℂ => (z,y)) (ball 0 (Real.sqrt r)) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((mem_ball_zero_iff.mp hz).trans S.sqrt_lt) (hy'.trans S.sqrt_lt)
  have hd : DifferentiableOn ℂ f (ball 0 (Real.sqrt r)) :=
    (L'.diff.sub L.diff).comp (differentiableOn_id.prodMk (differentiableOn_const _)) hmap
  have hA : ∀ z : ℂ, ‖z‖ < Real.sqrt r → ‖f z‖ ≤ K^(2*(n+1)) + K^(2*n) :=
    fun z hz => (norm_sub_le _ _).trans
      (add_le_add (L'.bound z y hz.le hy'.le) (L.bound z y hz.le hy'.le))
  let q := 8 * (N*r) / Real.sqrt r
  have hB : ∀ a ∈ T, ‖f (w a)‖ ≤ (K^(2*(n+1)) + M) * q^(n+1) + (K^(2*n) + M) * q^n := by
    intro a ha
    have hv := L'.row_estimate S hC (hT ha).2 hy
    have hu := L.row_estimate S hC (hT ha).1 hy
    have h := (norm_sub_le _ _).trans (add_le_add hv hu)
    rw [sub_sub_sub_cancel_right] at h
    exact h
  have hq : 0 ≤ q := div_nonneg (mul_nonneg (by norm_num) S.inner_pos.le) S.sqrt_pos.le
  exact (norm_pair_le_of_nodes S.sqrt_pos S.radius hd hA hn S.sep_one hcard
    ((P.graph_inj S hy').mono hT') (fun _ ha => P.graph_le S hC (hT' ha) hy')
      hprod hB hx).trans
    (comparison_rate hq (zero_le_one.trans S.factor_one) S.hK hM S.decay S.gain n)

end Approximation

end ArcCharts.Prepared

end SmallParameterStandardMap.Rigidity.R11
