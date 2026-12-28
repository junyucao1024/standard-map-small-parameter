module

public import SmallParameterStandardMap.Rigidity.R09.Step1a_RevArcs

@[expose] public section

/-!
# Track 5 (`R09`, Stage 1b): Local Hopf Product, Essential Countability (`R09` Part 1), and Short-Arc Return Null Avoidance

Builds on `Step1a_RevArcs`:
1. Refined paired pieces `refinedTwoSidedPiece` covering `scheduleRegSet A d` on which the
   stable and unstable short arcs `S_z(s) = borelProjGamma A d m z s` and
   `U_z(t) = borelProjUnstable A d m' z t` are uniform small `C¹`/Lipschitz perturbations of a
   fixed transverse linear frame `(v₀, w₀)` with `det2 v₀ w₀ ≠ 0`.
2. 4D anti-Lipschitz null-preimage lemma `volume_prod_eq_zero_of_antilipschitz` (via the
   measure-preserving isometry `(ℝ × ℝ) × (ℝ × ℝ) ≃ᵢ (Fin 4 → ℝ)` and `hausdorffMeasure_pi_real`).
3. **Theorem `essential_countability_of_invariant` (`R09` Part 1)**: every area-measurable
   `scheduleMap`-invariant function `g : Fin d.period × RadianTorus → ℝ` is essentially
   countably valued on `scheduleRegSet A d`.
4. **Theorem `ae_shortArc_return_avoids_null` (`R09` L88 & `R24` L60)**: for every
   null set `N` (`scheduleArea d N = 0`), a.e. `z` in every refined piece has the property that
   every `w_0` on its short unstable arc with `F^m w_0` (`m > 0`) on its short stable arc
   avoids `N`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10

/-! ### 1. 4D anti-Lipschitz null-preimage lemma -/

private lemma hausdorffMeasure_prod4_real :
    (μH[(4 : ℝ)] : Measure ((ℝ × ℝ) × (ℝ × ℝ))) = volume := by
  let e1 : (Fin 2 ⊕ Fin 2 → ℝ) ≃ᵢ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    { toEquiv := Equiv.sumArrowEquivProdArrow (Fin 2) (Fin 2) ℝ
      isometry_toFun := by
        intro f g
        rw [Prod.edist_eq, edist_pi_def, edist_pi_def, edist_pi_def]
        refine le_antisymm (max_le ?_ ?_) (Finset.sup_le fun a _ => ?_)
        · exact Finset.sup_le fun i _ =>
            Finset.le_sup (f := fun a => edist (f a) (g a)) (Finset.mem_univ (Sum.inl i))
        · exact Finset.sup_le fun i _ =>
            Finset.le_sup (f := fun a => edist (f a) (g a)) (Finset.mem_univ (Sum.inr i))
        · cases a with
          | inl i =>
            exact le_max_of_le_left
              (Finset.le_sup (f := fun i => edist (f (Sum.inl i)) (g (Sum.inl i))) (Finset.mem_univ i))
          | inr i =>
            exact le_max_of_le_right
              (Finset.le_sup (f := fun i => edist (f (Sum.inr i)) (g (Sum.inr i))) (Finset.mem_univ i)) }
  let p2 := IsometryEquiv.piFinTwo fun _ => ℝ
  let e2 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵢ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toEquiv := p2.toEquiv.prodCongr p2.toEquiv
      isometry_toFun := fun x y => by
        simp [Prod.edist_eq, p2.isometry.edist_eq] }
  let e : (Fin 2 ⊕ Fin 2 → ℝ) ≃ᵢ ((ℝ × ℝ) × (ℝ × ℝ)) := e1.trans e2
  have hH : MeasurePreserving e μH[(4 : ℝ)] μH[(4 : ℝ)] := e.measurePreserving_hausdorffMeasure 4
  have hV : MeasurePreserving e volume volume := by
    have hV1 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 2 ⊕ Fin 2 => ℝ)
        volume volume := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
    have hV2 : MeasurePreserving (Prod.map (MeasurableEquiv.piFinTwo fun _ => ℝ)
        (MeasurableEquiv.piFinTwo fun _ => ℝ)) volume volume :=
      (MeasureTheory.volume_preserving_piFinTwo fun _ => ℝ).prod
        (MeasureTheory.volume_preserving_piFinTwo fun _ => ℝ)
    exact hV2.comp hV1
  rw [← hV.map_eq, ← hH.map_eq, ← hausdorffMeasure_pi_real (ι := Fin 2 ⊕ Fin 2)]
  simp

lemma volume_prod_eq_zero_of_antilipschitz
    {S U : Set ((ℝ × ℝ) × (ℝ × ℝ))} {Φ : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))}
    {K : ℝ≥0} (hanti : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (K : ℝ) * dist (Φ x) (Φ y))
    (hU : ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) U = 0) :
    ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) (S ∩ Φ ⁻¹' U) = 0 := by
  classical
  let E := S ∩ Φ ⁻¹' U
  have hinj : InjOn Φ E := fun x hx y hy hxy => by
    have h0 : dist x y ≤ 0 := (hanti x hx.1 y hy.1).trans (by rw [hxy, dist_self, mul_zero])
    exact dist_le_zero.mp h0
  let g := Function.invFunOn Φ E
  have hg_spec : ∀ v ∈ Φ '' E, g v ∈ E ∧ Φ (g v) = v := fun v hv => by
    rcases hv with ⟨x, hx, rfl⟩
    exact ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
  have hsub : E ⊆ g '' (Φ '' E) := fun x hx => by
    refine ⟨Φ x, ⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨hm, he⟩ := hg_spec (Φ x) ⟨x, hx, rfl⟩
    exact hinj hm hx he
  have hlip : LipschitzOnWith K g (Φ '' E) := by
    refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ => ?_
    obtain ⟨hm₁, he₁⟩ := hg_spec v₁ hv₁; obtain ⟨hm₂, he₂⟩ := hg_spec v₂ hv₂
    have := hanti _ hm₁.1 _ hm₂.1
    rwa [he₁, he₂] at this
  have hΦE_null : (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) (Φ '' E) = 0 :=
    measure_mono_null (image_subset_iff.mpr fun _ hx => hx.2) hU
  have himg := hlip.hausdorffMeasure_image_le (d := (4 : ℝ)) (by norm_num)
  rw [hausdorffMeasure_prod4_real, hΦE_null, mul_zero, nonpos_iff_eq_zero] at himg
  exact measure_mono_null hsub himg

/-! ### 2. Linear frame inverse & 2D contraction helper -/

lemma linear_frame_solve (v₀ w₀ b : ℝ × ℝ) (hdet : det2 v₀ w₀ ≠ 0) :
    let s := det2 b w₀ / det2 v₀ w₀
    let t := det2 b v₀ / det2 v₀ w₀
    s • v₀ - t • w₀ = b ∧
    max |s| |t| ≤ ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀|) * norm2 b := by
  intro s t
  constructor
  · have hdet' : v₀.1 * w₀.2 - v₀.2 * w₀.1 ≠ 0 := hdet
    ext <;> dsimp only [s, t, det2, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hdet']; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hdet']; ring
  · have hdet_pos : 0 < |det2 v₀ w₀| := abs_pos.mpr hdet
    have hcs : ∀ x y : ℝ × ℝ, |det2 x y| ≤ norm2 x * norm2 y := fun x y => by
      have hsq : (det2 x y) ^ 2 ≤ normSq2 x * normSq2 y := by
        unfold det2 normSq2; nlinarith [sq_nonneg (x.1 * y.1 + x.2 * y.2)]
      rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul (by unfold normSq2; positivity)]
      exact Real.sqrt_le_sqrt hsq
    have hs : |s| ≤ ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀|) * norm2 b := by
      dsimp only [s]; rw [abs_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdet_pos]
      calc |det2 b w₀| ≤ norm2 b * norm2 w₀ := hcs b w₀
        _ ≤ (norm2 v₀ + norm2 w₀ + 1) * norm2 b := by
            nlinarith [norm2_nonneg' v₀, norm2_nonneg' w₀, norm2_nonneg' b]
    have ht : |t| ≤ ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀|) * norm2 b := by
      dsimp only [t]; rw [abs_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdet_pos]
      calc |det2 b v₀| ≤ norm2 b * norm2 v₀ := hcs b v₀
        _ ≤ (norm2 v₀ + norm2 w₀ + 1) * norm2 b := by
            nlinarith [norm2_nonneg' v₀, norm2_nonneg' w₀, norm2_nonneg' b]
    exact max_le hs ht

lemma exists_fixedPoint_box {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {F : ℝ × ℝ → ℝ × ℝ}
    (hmaps : ∀ p : ℝ × ℝ, |p.1| ≤ δ₀ → |p.2| ≤ δ₀ → |(F p).1| ≤ δ₀ ∧ |(F p).2| ≤ δ₀)
    (hlip : ∀ p q : ℝ × ℝ, |p.1| ≤ δ₀ → |p.2| ≤ δ₀ → |q.1| ≤ δ₀ → |q.2| ≤ δ₀ →
      max |(F p).1 - (F q).1| |(F p).2 - (F q).2| ≤ (1 / 4 : ℝ) * max |p.1 - q.1| |p.2 - q.2|) :
    ∃ p : ℝ × ℝ, |p.1| ≤ δ₀ ∧ |p.2| ≤ δ₀ ∧ F p = p := by
  let S : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) δ₀
  have hmem_iff : ∀ p : ℝ × ℝ, p ∈ S ↔ |p.1| ≤ δ₀ ∧ |p.2| ≤ δ₀ := fun p => by
    simp only [S, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  have hdist_eq : ∀ p q : ℝ × ℝ, dist p q = max |p.1 - q.1| |p.2 - q.2| := fun p q => by
    simp [Prod.dist_eq, Real.dist_eq]
  let seq : ℕ → ℝ × ℝ := fun k => F^[k] (0, 0)
  have hseq_mem : ∀ k, seq k ∈ S := fun k => by
    induction k with
    | zero => rw [hmem_iff]; simp only [seq, Function.iterate_zero, id_eq, abs_zero]; exact ⟨hδ₀.le, hδ₀.le⟩
    | succ k ih =>
      rw [show seq (k + 1) = F (seq k) from Function.iterate_succ_apply' F k (0, 0), hmem_iff]
      exact hmaps _ ((hmem_iff _).mp ih).1 ((hmem_iff _).mp ih).2
  have hstep : ∀ k, dist (seq (k + 1)) (seq k) ≤ (1 / 4 : ℝ) ^ k * dist (F (0, 0)) (0, 0) := fun k => by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have h1 := (hmem_iff _).mp (hseq_mem (k + 1))
      have h2 := (hmem_iff _).mp (hseq_mem k)
      have hL : dist (F (seq (k + 1))) (F (seq k)) ≤ (1 / 4 : ℝ) * dist (seq (k + 1)) (seq k) := by
        rw [hdist_eq, hdist_eq]; exact hlip _ _ h1.1 h1.2 h2.1 h2.2
      rw [show seq (k + 2) = F (seq (k + 1)) from Function.iterate_succ_apply' F (k + 1) (0, 0),
        show seq (k + 1) = F (seq k) from Function.iterate_succ_apply' F k (0, 0)]
      have hrew : F (F (seq k)) = F (seq (k + 1)) := by
        rw [show seq (k + 1) = F (seq k) from Function.iterate_succ_apply' F k (0, 0)]
      rw [hrew]
      calc dist (F (seq (k + 1))) (F (seq k))
          ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * dist (F (0, 0)) (0, 0)) :=
            hL.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = (1 / 4 : ℝ) ^ (k + 1) * dist (F (0, 0)) (0, 0) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 4 : ℝ) (dist (F (0, 0)) (0, 0)) (by norm_num)
      fun k => by rw [dist_comm, mul_comm]; exact hstep k
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp_mem : p ∈ S := Metric.isClosed_closedBall.mem_of_tendsto hp_lim (Eventually.of_forall hseq_mem)
  obtain ⟨hp1, hp2⟩ := (hmem_iff p).mp hp_mem
  refine ⟨p, hp1, hp2, ?_⟩
  have hd0 : dist (F p) p = 0 := by
    refine le_antisymm ?_ dist_nonneg
    have hlim1 : Tendsto (fun k => (1 / 4 : ℝ) * dist (seq k) p) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hp_lim).const_mul (1 / 4 : ℝ)
    have hlim2 : Tendsto (fun k => dist (seq (k + 1)) p) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hp_lim.comp (tendsto_add_atTop_nat 1))
    have hlim0 : Tendsto (fun k => (1 / 4 : ℝ) * dist (seq k) p + dist (seq (k + 1)) p) atTop (𝓝 0) := by
      simpa using hlim1.add hlim2
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun k => ?_
    have htri := dist_triangle (F p) (seq (k + 1)) p
    have hk := (hmem_iff _).mp (hseq_mem k)
    have h1 : dist (F p) (seq (k + 1)) ≤ (1 / 4 : ℝ) * dist (seq k) p := by
      rw [show seq (k + 1) = F (seq k) from Function.iterate_succ_apply' F k (0, 0),
        hdist_eq, dist_comm (seq k) p, hdist_eq]
      exact hlip p (seq k) hp1 hp2 hk.1 hk.2
    linarith
  exact dist_eq_zero.mp hd0

/-! ### 3. Refined paired pieces with uniform transverse frame & local Hopf intersection -/

/-- Uniform refined piece of `twoSidedPiece A d m m'` with fixed sheet `i₀`, fixed transverse
rational frame `(v₀, w₀)`, and small lift ball `closedBall c₀ ρ`. -/
structure RefinedPieceData (A : ℝ) (d : SineSchedule) where
  m : ℕ
  m' : ℕ
  i₀ : Fin d.period
  v₀ : ℝ × ℝ
  w₀ : ℝ × ℝ
  c₀ : ℝ × ℝ
  δ₀ : ℝ
  ρ : ℝ
  L_tot : ℝ
  K_tot : ℝ
  hdet : det2 v₀ w₀ ≠ 0
  hδ₀_pos : 0 < δ₀
  hρ_pos : 0 < ρ
  hL_nn : 0 ≤ L_tot
  hK_nn : 0 ≤ K_tot
  piece : Set (Fin d.period × RadianTorus)
  hmeas : MeasurableSet piece
  hsub : piece ⊆ twoSidedPiece A d m m'
  hsh : ∀ z ∈ piece, z.1 = i₀
  hball : ∀ z ∈ piece, norm2 (torusCanonLift z.2 - c₀) ≤ ρ
  hS0 : ∀ z ∈ piece, borelProjGamma A d m z 0 = torusCanonLift z.2
  hU0 : ∀ z ∈ piece, borelProjUnstable A d m' z 0 = torusCanonLift z.2
  hS_decay : ∀ z ∈ piece, ∀ s ∈ Icc (-δ₀) δ₀,
    ∃ C β : ℝ, 0 < β ∧ ∀ n : ℕ,
      dist ((scheduleMap A d)^[n] (i₀, radianLiftProj (borelProjGamma A d m z s))).2
        ((scheduleMap A d)^[n] z).2 ≤ C * Real.exp (-β * (n : ℝ))
  hU_decay : ∀ z ∈ piece, ∀ t ∈ Icc (-δ₀) δ₀,
    ∃ C β : ℝ, 0 < β ∧ ∀ n : ℕ,
      dist ((scheduleInvMap A d)^[n] (i₀, radianLiftProj (borelProjUnstable A d m' z t))).2
        ((scheduleInvMap A d)^[n] z).2 ≤ C * Real.exp (-β * (n : ℝ))
  hS_lip_z : ∀ z ∈ piece, ∀ z' ∈ piece, ∀ s ∈ Icc (-δ₀) δ₀,
    norm2 ((borelProjGamma A d m z' s - torusCanonLift z'.2) -
      (borelProjGamma A d m z s - torusCanonLift z.2)) ≤
      L_tot * |s| * norm2 (torusCanonLift z'.2 - torusCanonLift z.2)
  hU_lip_z : ∀ z ∈ piece, ∀ z' ∈ piece, ∀ t ∈ Icc (-δ₀) δ₀,
    norm2 ((borelProjUnstable A d m' z' t - torusCanonLift z'.2) -
      (borelProjUnstable A d m' z t - torusCanonLift z.2)) ≤
      L_tot * |t| * norm2 (torusCanonLift z'.2 - torusCanonLift z.2)
  hS_c1 : ∀ z ∈ piece, ∀ s₁ ∈ Icc (-δ₀) δ₀, ∀ s₂ ∈ Icc (-δ₀) δ₀,
    norm2 ((borelProjGamma A d m z s₂ - borelProjGamma A d m z s₁) - (s₂ - s₁) • v₀) ≤
      (1 / (32 * ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀| + 1))) * |s₂ - s₁|
  hU_c1 : ∀ z ∈ piece, ∀ t₁ ∈ Icc (-δ₀) δ₀, ∀ t₂ ∈ Icc (-δ₀) δ₀,
    norm2 ((borelProjUnstable A d m' z t₂ - borelProjUnstable A d m' z t₁) - (t₂ - t₁) • w₀) ≤
      (1 / (32 * ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀| + 1))) * |t₂ - t₁|
  hL_small : L_tot * δ₀ ≤ 1 / (32 * ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀| + 1))
  hρ_small : ((norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀|) * (2 * ρ) ≤ δ₀ / 4

/-- Countable cover of `scheduleRegSet A d` by `RefinedPieceData A d` pieces. -/
lemma exists_countable_refinedPiece_cover {A : ℝ} (hA : 0 < A) (d : SineSchedule) :
    ∃ (ι : Type) (_ : Countable ι) (P : ι → RefinedPieceData A d),
      (⋃ i : ι, (P i).piece) = scheduleRegSet A d := by
  classical
  -- For each `(m, m')`, get `(δ_m, L_m, K_m)` and `(δ_{m'}, L_{m'}, K_{m'})`
  choose δ_of L_of K_of hδ_pos hδ_le1 hL_nn hK_nn hsh_of hΓ0_of hdec_of hlip_of hc1_of
    using fun m => exists_projPiece_shortArc_c1 hA d m
  -- Index by `(m, m', i₀, vq, wq, cq)` where `det2 vq wq ≠ 0`
  let Idx := { t : ℕ × ℕ × Fin d.period × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) //
    det2 ((t.2.2.2.1.1 : ℝ), (t.2.2.2.1.2 : ℝ)) ((t.2.2.2.2.1.1 : ℝ), (t.2.2.2.2.1.2 : ℝ)) ≠ 0 }
  have hIdx_cnt : Countable Idx := Subtype.countable
  let mkData (t : Idx) : RefinedPieceData A d :=
    let m := t.1.1
    let m' := t.1.2.1
    let i₀ := t.1.2.2.1
    let v₀ : ℝ × ℝ := ((t.1.2.2.2.1.1 : ℝ), (t.1.2.2.2.1.2 : ℝ))
    let w₀ : ℝ × ℝ := ((t.1.2.2.2.2.1.1 : ℝ), (t.1.2.2.2.2.1.2 : ℝ))
    let c₀ : ℝ × ℝ := ((t.1.2.2.2.2.2.1 : ℝ), (t.1.2.2.2.2.2.2 : ℝ))
    let C_inv : ℝ := (norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀|
    let L_tot : ℝ := max (L_of m) (L_of m')
    let K_tot : ℝ := max (K_of m) (K_of m')
    let ε_tol : ℝ := 1 / (64 * (C_inv + 1))
    let δ₀ : ℝ := min (min (δ_of m) (δ_of m')) (1 / (64 * (C_inv + 1) * (L_tot + K_tot + 1)))
    let ρ : ℝ := δ₀ / (8 * (C_inv + 1))
    let piece : Set (Fin d.period × RadianTorus) :=
      { z ∈ twoSidedPiece A d m m' |
        z.1 = i₀ ∧
        norm2 (torusCanonLift z.2 - c₀) ≤ ρ ∧
        norm2 (normY (decodeIdx m) A d z - v₀) ≤ ε_tol ∧
        norm2 (unstableVelOf A d m' z - w₀) ≤ ε_tol }
    { m := m
      m' := m'
      i₀ := i₀
      v₀ := v₀
      w₀ := w₀
      c₀ := c₀
      δ₀ := δ₀
      ρ := ρ
      L_tot := L_tot
      K_tot := K_tot
      hdet := t.2
      hδ₀_pos := by
        have h1 : 0 < C_inv := by
          dsimp only [C_inv]
          exact div_pos (by linarith [norm2_nonneg' v₀, norm2_nonneg' w₀]) (abs_pos.mpr t.2)
        have h2 : 0 ≤ L_tot := le_max_of_le_left (hL_nn m)
        have h3 : 0 ≤ K_tot := le_max_of_le_left (hK_nn m)
        exact lt_min (lt_min (hδ_pos m) (hδ_pos m')) (by positivity)
      hρ_pos := by
        have h1 : 0 < C_inv := div_pos (by linarith [norm2_nonneg' v₀, norm2_nonneg' w₀]) (abs_pos.mpr t.2)
        have h2 : 0 ≤ L_tot := le_max_of_le_left (hL_nn m)
        have h3 : 0 ≤ K_tot := le_max_of_le_left (hK_nn m)
        have hδp : 0 < δ₀ := lt_min (lt_min (hδ_pos m) (hδ_pos m')) (by positivity)
        positivity
      hL_nn := le_max_of_le_left (hL_nn m)
      hK_nn := le_max_of_le_left (hK_nn m)
      piece := piece
      hmeas := by
        have hm_lift : Measurable (fun z : Fin d.period × RadianTorus => torusCanonLift z.2) :=
          measurable_torusCanonLift.comp measurable_snd
        have hm_n2 : Measurable norm2 := continuous_norm2.measurable
        have hm_y : Measurable (normY (decodeIdx m) A d) := measurable_normY (decodeIdx m) A d
        have hm_u : Measurable (unstableVelOf A d m') :=
          (measurable_snd.prodMk measurable_fst).comp
            ((measurable_normY (decodeIdx m') A d).comp (measurable_scheduleRev d))
        exact (measurableSet_twoSidedPiece A d m m').inter
          ((measurableSet_eq_fun measurable_fst measurable_const).inter
            ((measurableSet_le (hm_n2.comp (hm_lift.sub measurable_const)) measurable_const).inter
              ((measurableSet_le (hm_n2.comp (hm_y.sub measurable_const)) measurable_const).inter
                (measurableSet_le (hm_n2.comp (hm_u.sub measurable_const)) measurable_const))))
      hsub := fun _ hz => hz.1
      hsh := fun _ hz => hz.2.1
      hball := fun _ hz => hz.2.2.1
      hS0 := fun z hz => hΓ0_of m z hz.1.1
      hU0 := fun z hz => by
        dsimp only [borelProjUnstable]
        rw [hΓ0_of m' (scheduleRev d z) hz.1.2, torusCanonLift_scheduleRev]
        ext <;> simp [revLift]
      hS_decay := fun z hz s hs => by
        have hδle : δ₀ ≤ δ_of m := (min_le_left _ _).trans (min_le_left _ _)
        have hs' : s ∈ Icc (-(δ_of m)) (δ_of m) :=
          ⟨by linarith only [hs.1, hδle], by linarith only [hs.2, hδle]⟩
        rw [← hz.2.1]
        exact hdec_of m z hz.1.1 s hs'
      hU_decay := fun z hz t' ht' => by
        have hδle : δ₀ ≤ δ_of m' := (min_le_left _ _).trans (min_le_right _ _)
        have ht'' : t' ∈ Icc (-(δ_of m')) (δ_of m') :=
          ⟨by linarith only [ht'.1, hδle], by linarith only [ht'.2, hδle]⟩
        obtain ⟨C, β, hβ, hbd⟩ := hdec_of m' (scheduleRev d z) hz.1.2 t' ht''
        refine ⟨C, β, hβ, fun n => ?_⟩
        have hpt_rev : scheduleRev d (i₀, radianLiftProj (borelProjUnstable A d m' z t')) =
            ((scheduleRev d z).1, radianLiftProj (borelProjGamma A d m' (scheduleRev d z) t')) := by
          rw [← hz.2.1]
          refine Prod.ext rfl ?_
          ext <;> simp [scheduleRev, borelProjUnstable, revLift, radianLiftProj]
        have hdist_swap : ∀ a b : RadianTorus, dist (a.2, a.1) (b.2, b.1) = dist a b := fun a b => by
          simp [Prod.dist_eq, max_comm]
        have h1 := hbd n
        rw [← hpt_rev, scheduleMap_iterate_scheduleRev, scheduleMap_iterate_scheduleRev] at h1
        simpa only [scheduleRev, hdist_swap] using h1
      hS_lip_z := fun z hz z' hz' s hs => by
        have hδle : δ₀ ≤ δ_of m := (min_le_left _ _).trans (min_le_left _ _)
        have hs' : s ∈ Icc (-(δ_of m)) (δ_of m) :=
          ⟨by linarith only [hs.1, hδle], by linarith only [hs.2, hδle]⟩
        exact (hlip_of m z hz.1.1 z' hz'.1.1 s hs').trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) (norm2_nonneg' _))
      hU_lip_z := fun z hz z' hz' t' ht' => by
        have hδle : δ₀ ≤ δ_of m' := (min_le_left _ _).trans (min_le_right _ _)
        have ht'' : t' ∈ Icc (-(δ_of m')) (δ_of m') :=
          ⟨by linarith only [ht'.1, hδle], by linarith only [ht'.2, hδle]⟩
        have hlin : (borelProjUnstable A d m' z' t' - torusCanonLift z'.2) -
            (borelProjUnstable A d m' z t' - torusCanonLift z.2) =
            revLift ((borelProjGamma A d m' (scheduleRev d z') t' - torusCanonLift (scheduleRev d z').2) -
              (borelProjGamma A d m' (scheduleRev d z) t' - torusCanonLift (scheduleRev d z).2)) := by
          ext <;> simp [borelProjUnstable, revLift, torusCanonLift_scheduleRev]
        have hlin2 : torusCanonLift (scheduleRev d z').2 - torusCanonLift (scheduleRev d z).2 =
            revLift (torusCanonLift z'.2 - torusCanonLift z.2) := by
          ext <;> simp [revLift, torusCanonLift_scheduleRev]
        rw [hlin, norm2_revLift]
        have h1 := hlip_of m' (scheduleRev d z) hz.1.2 (scheduleRev d z') hz'.1.2 t' ht''
        rw [hlin2, norm2_revLift] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) (norm2_nonneg' _))
      hS_c1 := fun z hz s₁ hs₁ s₂ hs₂ => by
        have h1 : 0 < C_inv := div_pos (by linarith [norm2_nonneg' v₀, norm2_nonneg' w₀]) (abs_pos.mpr t.2)
        have h2 : 0 ≤ L_tot := le_max_of_le_left (hL_nn m)
        have h3 : 0 ≤ K_tot := le_max_of_le_left (hK_nn m)
        have hδp : 0 < δ₀ := lt_min (lt_min (hδ_pos m) (hδ_pos m')) (by positivity)
        have hδm : δ₀ ≤ δ_of m := (min_le_left _ _).trans (min_le_left _ _)
        have hKδ : K_of m * δ₀ ≤ ε_tol := by
          have hle1 : δ₀ ≤ 1 / (64 * (C_inv + 1) * (L_tot + K_tot + 1)) := min_le_right _ _
          have hle2 : K_of m ≤ L_tot + K_tot + 1 := by linarith [le_max_left (K_of m) (K_of m')]
          have hden : 0 < L_tot + K_tot + 1 := by linarith
          calc K_of m * δ₀ ≤ (L_tot + K_tot + 1) * (1 / (64 * (C_inv + 1) * (L_tot + K_tot + 1))) :=
                mul_le_mul hle2 hle1 hδp.le hden.le
            _ = 1 / (64 * (C_inv + 1)) := by field_simp [hden.ne']
        have hc := hc1_of m z hz.1.1 δ₀ hδp hδm s₁ hs₁ s₂ hs₂
        have hsplit : (borelProjGamma A d m z s₂ - borelProjGamma A d m z s₁) - (s₂ - s₁) • v₀ =
            ((borelProjGamma A d m z s₂ - borelProjGamma A d m z s₁) - (s₂ - s₁) • normY (decodeIdx m) A d z) +
            (s₂ - s₁) • (normY (decodeIdx m) A d z - v₀) := by ext <;> simp <;> ring
        rw [hsplit]
        refine (norm2_add_le' _ _).trans ?_
        rw [norm2_smul']
        have hterm1 : K_of m * δ₀ * |s₂ - s₁| ≤ ε_tol * |s₂ - s₁| :=
          mul_le_mul_of_nonneg_right hKδ (abs_nonneg _)
        have hterm2 : |s₂ - s₁| * norm2 (normY (decodeIdx m) A d z - v₀) ≤ ε_tol * |s₂ - s₁| := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hz.2.2.2.1 (abs_nonneg _)
        have hsum : ε_tol + ε_tol = 1 / (32 * (C_inv + 1)) := by
          have hC1 : C_inv + 1 ≠ 0 := by linarith only [h1]
          dsimp only [ε_tol]; field_simp [hC1]; ring
        have hle : norm2 (borelProjGamma A d m z s₂ - borelProjGamma A d m z s₁ -
            (s₂ - s₁) • normY (decodeIdx m) A d z) +
            |s₂ - s₁| * norm2 (normY (decodeIdx m) A d z - v₀) ≤ (ε_tol + ε_tol) * |s₂ - s₁| := by
          linarith only [hc, hterm1, hterm2]
        simpa only [hsum] using hle
      hU_c1 := fun z hz t₁ ht₁ t₂ ht₂ => by
        have h1 : 0 < C_inv := div_pos (by linarith [norm2_nonneg' v₀, norm2_nonneg' w₀]) (abs_pos.mpr t.2)
        have h2 : 0 ≤ L_tot := le_max_of_le_left (hL_nn m)
        have h3 : 0 ≤ K_tot := le_max_of_le_left (hK_nn m)
        have hδp : 0 < δ₀ := lt_min (lt_min (hδ_pos m) (hδ_pos m')) (by positivity)
        have hδm' : δ₀ ≤ δ_of m' := (min_le_left _ _).trans (min_le_right _ _)
        have hKδ : K_of m' * δ₀ ≤ ε_tol := by
          have hle1 : δ₀ ≤ 1 / (64 * (C_inv + 1) * (L_tot + K_tot + 1)) := min_le_right _ _
          have hle2 : K_of m' ≤ L_tot + K_tot + 1 := by linarith [le_max_right (K_of m) (K_of m')]
          have hden : 0 < L_tot + K_tot + 1 := by linarith
          calc K_of m' * δ₀ ≤ (L_tot + K_tot + 1) * (1 / (64 * (C_inv + 1) * (L_tot + K_tot + 1))) :=
                mul_le_mul hle2 hle1 hδp.le hden.le
            _ = 1 / (64 * (C_inv + 1)) := by field_simp [hden.ne']
        have hc := hc1_of m' (scheduleRev d z) hz.1.2 δ₀ hδp hδm' t₁ ht₁ t₂ ht₂
        have hrev_eq : (borelProjUnstable A d m' z t₂ - borelProjUnstable A d m' z t₁) -
            (t₂ - t₁) • unstableVelOf A d m' z =
            revLift ((borelProjGamma A d m' (scheduleRev d z) t₂ - borelProjGamma A d m' (scheduleRev d z) t₁) -
              (t₂ - t₁) • normY (decodeIdx m') A d (scheduleRev d z)) := by
          ext <;> simp [borelProjUnstable, unstableVelOf, revLift]
        have hsplit : (borelProjUnstable A d m' z t₂ - borelProjUnstable A d m' z t₁) - (t₂ - t₁) • w₀ =
            ((borelProjUnstable A d m' z t₂ - borelProjUnstable A d m' z t₁) - (t₂ - t₁) • unstableVelOf A d m' z) +
            (t₂ - t₁) • (unstableVelOf A d m' z - w₀) := by ext <;> simp <;> ring
        rw [hsplit]
        refine (norm2_add_le' _ _).trans ?_
        rw [hrev_eq, norm2_revLift, norm2_smul']
        have hterm1 : K_of m' * δ₀ * |t₂ - t₁| ≤ ε_tol * |t₂ - t₁| :=
          mul_le_mul_of_nonneg_right hKδ (abs_nonneg _)
        have hterm2 : |t₂ - t₁| * norm2 (unstableVelOf A d m' z - w₀) ≤ ε_tol * |t₂ - t₁| := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hz.2.2.2.2 (abs_nonneg _)
        have hsum : ε_tol + ε_tol = 1 / (32 * (C_inv + 1)) := by
          have hC1 : C_inv + 1 ≠ 0 := by linarith only [h1]
          dsimp only [ε_tol]; field_simp [hC1]; ring
        have hle : norm2 (borelProjGamma A d m' (scheduleRev d z) t₂ -
            borelProjGamma A d m' (scheduleRev d z) t₁ -
            (t₂ - t₁) • normY (decodeIdx m') A d (scheduleRev d z)) +
            |t₂ - t₁| * norm2 (unstableVelOf A d m' z - w₀) ≤ (ε_tol + ε_tol) * |t₂ - t₁| := by
          linarith only [hc, hterm1, hterm2]
        simpa only [hsum] using hle
      hL_small := by
        have h1 : 0 < C_inv := div_pos (by linarith [norm2_nonneg' v₀, norm2_nonneg' w₀]) (abs_pos.mpr t.2)
        have h2 : 0 ≤ L_tot := le_max_of_le_left (hL_nn m)
        have h3 : 0 ≤ K_tot := le_max_of_le_left (hK_nn m)
        have hδp : 0 < δ₀ := lt_min (lt_min (hδ_pos m) (hδ_pos m')) (by positivity)
        have hle1 : δ₀ ≤ 1 / (64 * (C_inv + 1) * (L_tot + K_tot + 1)) := min_le_right _ _
        have hden : 0 < L_tot + K_tot + 1 := by linarith
        calc L_tot * δ₀ ≤ (L_tot + K_tot + 1) * (1 / (64 * (C_inv + 1) * (L_tot + K_tot + 1))) :=
              mul_le_mul (by linarith) hle1 hδp.le hden.le
          _ = 1 / (64 * (C_inv + 1)) := by field_simp [hden.ne']
          _ ≤ 1 / (32 * (C_inv + 1)) := one_div_le_one_div_of_le (by positivity) (by linarith)
      hρ_small := by
        have h1 : 0 < C_inv := div_pos (by linarith [norm2_nonneg' v₀, norm2_nonneg' w₀]) (abs_pos.mpr t.2)
        have h2 : 0 ≤ L_tot := le_max_of_le_left (hL_nn m)
        have h3 : 0 ≤ K_tot := le_max_of_le_left (hK_nn m)
        have hδp : 0 < δ₀ := lt_min (lt_min (hδ_pos m) (hδ_pos m')) (by positivity)
        have hC1 : C_inv / (C_inv + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        calc C_inv * (2 * (δ₀ / (8 * (C_inv + 1)))) = (C_inv / (C_inv + 1)) * (δ₀ / 4) := by
              have hne : C_inv + 1 ≠ 0 := by linarith only [h1]
              field_simp [hne]; ring
          _ ≤ 1 * (δ₀ / 4) := mul_le_mul_of_nonneg_right hC1 (by positivity)
          _ = δ₀ / 4 := one_mul _ }
  refine ⟨Idx, hIdx_cnt, mkData, ?_⟩
  ext z; simp only [mem_iUnion]
  constructor
  · rintro ⟨t, hzt⟩; exact hzt.1.1.1
  · intro hz
    have hcov := iUnion_twoSidedPiece_eq_regSet hA d
    have hz2 : z ∈ ⋃ m, ⋃ m', twoSidedPiece A d m m' := hcov.symm ▸ hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz2
    obtain ⟨m', hzmm'⟩ := mem_iUnion.mp hm
    set y_s := normY (decodeIdx m) A d z
    set y_u := unstableVelOf A d m' z
    have hdet_z : det2 y_s y_u ≠ 0 := det2_stable_unstable_ne_zero hzmm'
    -- Choose rational `(v₀, w₀)` close to `(y_s, y_u)` using `ContinuousAt` at `(y_s, y_u)`
    let Φ_tol : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
      1 / (64 * ((norm2 p.1 + norm2 p.2 + 1) / |det2 p.1 p.2| + 1))
    have hdet_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2) := continuous_det2
    have htol_ca : ContinuousAt Φ_tol (y_s, y_u) := by
      have hnum : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => norm2 p.1 + norm2 p.2 + 1) (y_s, y_u) :=
        (((continuous_norm2.comp continuous_fst).add (continuous_norm2.comp continuous_snd)).add
          continuous_const).continuousAt
      have hden : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |det2 p.1 p.2|) (y_s, y_u) :=
        (continuous_abs.comp hdet_cont).continuousAt
      have hq : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          (norm2 p.1 + norm2 p.2 + 1) / |det2 p.1 p.2| + 1) (y_s, y_u) :=
        (hnum.div hden (abs_ne_zero.mpr hdet_z)).add continuousAt_const
      have hq_ne : (norm2 y_s + norm2 y_u + 1) / |det2 y_s y_u| + 1 ≠ 0 := by
        have h1 : 0 ≤ (norm2 y_s + norm2 y_u + 1) / |det2 y_s y_u| :=
          div_nonneg (by linarith [norm2_nonneg' y_s, norm2_nonneg' y_u]) (abs_nonneg _)
        linarith
      exact continuousAt_const.div (continuousAt_const.mul hq) (mul_ne_zero (by norm_num) hq_ne)
    have htol_pos : 0 < Φ_tol (y_s, y_u) := by
      dsimp only [Φ_tol]
      have h1 : 0 ≤ (norm2 y_s + norm2 y_u + 1) / |det2 y_s y_u| :=
        div_nonneg (by linarith [norm2_nonneg' y_s, norm2_nonneg' y_u]) (abs_nonneg _)
      positivity
    have hopen : IsOpen { p : (ℝ × ℝ) × (ℝ × ℝ) |
        det2 p.1 p.2 ≠ 0 ∧ norm2 (y_s - p.1) < Φ_tol p ∧ norm2 (y_u - p.2) < Φ_tol p } := by
      have h1 : IsOpen { p : (ℝ × ℝ) × (ℝ × ℝ) | det2 p.1 p.2 ≠ 0 } :=
        isOpen_ne.preimage hdet_cont
      refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
      have hdet_p : det2 p.1 p.2 ≠ 0 := hp.1
      have hp_ca : ContinuousAt Φ_tol p := by
        have hnum : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => norm2 q.1 + norm2 q.2 + 1) p :=
          (((continuous_norm2.comp continuous_fst).add (continuous_norm2.comp continuous_snd)).add
            continuous_const).continuousAt
        have hden : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => |det2 q.1 q.2|) p :=
          (continuous_abs.comp hdet_cont).continuousAt
        have hq_ne : (norm2 p.1 + norm2 p.2 + 1) / |det2 p.1 p.2| + 1 ≠ 0 := by
          have : 0 ≤ (norm2 p.1 + norm2 p.2 + 1) / |det2 p.1 p.2| :=
            div_nonneg (by linarith [norm2_nonneg' p.1, norm2_nonneg' p.2]) (abs_nonneg _)
          linarith
        exact continuousAt_const.div
          (continuousAt_const.mul ((hnum.div hden (abs_ne_zero.mpr hdet_p)).add continuousAt_const))
          (mul_ne_zero (by norm_num) hq_ne)
      have hn1 : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => norm2 (y_s - q.1)) p :=
        (continuous_norm2.comp (continuous_const.sub continuous_fst)).continuousAt
      have hn2 : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => norm2 (y_u - q.2)) p :=
        (continuous_norm2.comp (continuous_const.sub continuous_snd)).continuousAt
      have hev1 : ∀ᶠ q in 𝓝 p, det2 q.1 q.2 ≠ 0 := h1.mem_nhds hp.1
      have hev2 : ∀ᶠ q in 𝓝 p, norm2 (y_s - q.1) < Φ_tol q :=
        (hp_ca.sub hn1).eventually (lt_mem_nhds (sub_pos.mpr hp.2.1)) |>.mono fun _ h => sub_pos.mp h
      have hev3 : ∀ᶠ q in 𝓝 p, norm2 (y_u - q.2) < Φ_tol q :=
        (hp_ca.sub hn2).eventually (lt_mem_nhds (sub_pos.mpr hp.2.2)) |>.mono fun _ h => sub_pos.mp h
      exact hev1.and (hev2.and hev3)
    have hmem0 : (y_s, y_u) ∈ { p : (ℝ × ℝ) × (ℝ × ℝ) |
        det2 p.1 p.2 ≠ 0 ∧ norm2 (y_s - p.1) < Φ_tol p ∧ norm2 (y_u - p.2) < Φ_tol p } := by
      refine ⟨hdet_z, ?_, ?_⟩ <;> simpa [sub_self, norm2, normSq2] using htol_pos
    obtain ⟨ε, hε_pos, hball_vw⟩ := Metric.isOpen_iff.mp hopen (y_s, y_u) hmem0
    obtain ⟨v1, hv1_gt, hv1_lt⟩ := exists_rat_btwn (show y_s.1 - ε < y_s.1 by linarith)
    obtain ⟨v2, hv2_gt, hv2_lt⟩ := exists_rat_btwn (show y_s.2 - ε < y_s.2 by linarith)
    obtain ⟨w1, hw1_gt, hw1_lt⟩ := exists_rat_btwn (show y_u.1 - ε < y_u.1 by linarith)
    obtain ⟨w2, hw2_gt, hw2_lt⟩ := exists_rat_btwn (show y_u.2 - ε < y_u.2 by linarith)
    have hvw_in : (((v1 : ℝ), (v2 : ℝ)), ((w1 : ℝ), (w2 : ℝ))) ∈ Metric.ball (y_s, y_u) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq,
        Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, max_lt_iff, max_lt_iff]
      exact ⟨⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩,
             ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩⟩
    obtain ⟨hdet_vw, hv_close, hw_close⟩ := hball_vw hvw_in
    -- Now pick rational `c₀` within `ρ` of `torusCanonLift z.2`
    let v₀ : ℝ × ℝ := ((v1 : ℝ), (v2 : ℝ))
    let w₀ : ℝ × ℝ := ((w1 : ℝ), (w2 : ℝ))
    let C_inv : ℝ := (norm2 v₀ + norm2 w₀ + 1) / |det2 v₀ w₀|
    let L_tot : ℝ := max (L_of m) (L_of m')
    let K_tot : ℝ := max (K_of m) (K_of m')
    let δ₀ : ℝ := min (min (δ_of m) (δ_of m')) (1 / (64 * (C_inv + 1) * (L_tot + K_tot + 1)))
    let ρ : ℝ := δ₀ / (8 * (C_inv + 1))
    have hρ_pos : 0 < ρ := by
      have h1 : 0 < C_inv := div_pos (by linarith [norm2_nonneg' v₀, norm2_nonneg' w₀]) (abs_pos.mpr hdet_vw)
      have h2 : 0 ≤ L_tot := le_max_of_le_left (hL_nn m)
      have h3 : 0 ≤ K_tot := le_max_of_le_left (hK_nn m)
      have hδp : 0 < δ₀ := lt_min (lt_min (hδ_pos m) (hδ_pos m')) (by positivity)
      positivity
    obtain ⟨c1, hc1_gt, hc1_lt⟩ := exists_rat_btwn (show (torusCanonLift z.2).1 - ρ / 2 < (torusCanonLift z.2).1 by linarith)
    obtain ⟨c2, hc2_gt, hc2_lt⟩ := exists_rat_btwn (show (torusCanonLift z.2).2 - ρ / 2 < (torusCanonLift z.2).2 by linarith)
    have hc_close : norm2 (torusCanonLift z.2 - ((c1 : ℝ), (c2 : ℝ))) ≤ ρ := by
      have h1 : |(torusCanonLift z.2).1 - (c1 : ℝ)| ≤ ρ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |(torusCanonLift z.2).2 - (c2 : ℝ)| ≤ ρ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hs1 : ((torusCanonLift z.2).1 - (c1 : ℝ)) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hs2 : ((torusCanonLift z.2).2 - (c2 : ℝ)) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      unfold norm2 normSq2
      simp only [Prod.fst_sub, Prod.snd_sub]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hs1, hs2, hρ_pos])).trans_eq (Real.sqrt_sq hρ_pos.le)
    let t : Idx := ⟨(m, m', z.1, (v1, v2), (w1, w2), (c1, c2)), hdet_vw⟩
    have hmem : z ∈ twoSidedPiece A d m m' ∧ z.1 = z.1 ∧
        norm2 (torusCanonLift z.2 - ((c1 : ℝ), (c2 : ℝ))) ≤ ρ ∧
        norm2 (y_s - v₀) ≤ Φ_tol (v₀, w₀) ∧ norm2 (y_u - w₀) ≤ Φ_tol (v₀, w₀) :=
      ⟨hzmm', rfl, hc_close, hv_close.le, hw_close.le⟩
    refine ⟨t, ?_⟩
    dsimp only [mkData, t, Set.mem_ofPred_eq]
    exact hmem


end SmallParameterStandardMap.Rigidity.R09
