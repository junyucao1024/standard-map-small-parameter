module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3a_AsymptoticMainArrays
public import SmallParameterStandardMap.TwoPeak.R18.Step9cShift1_ExteriorLimits
public import SmallParameterStandardMap.TwoPeak.R18.Step9cPert_Axis

@[expose] public section

/-!
# R18 Step 9c. Exterior date shifts and canonical recentering for array moves

The lower pair supplies a block chain from the moved side peak to its own
exterior. We align a second genuine orbit by the common peak date. Applying
the one-sided date estimate in both directions gives an absolute bound.
The determinant transported to the second exterior then identifies the
canonical recentering, including for the adjusted axis of a rounded move.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C}

namespace ExteriorShift

section SingleStage

variable {C₁ C₂ k lam C_B C_T d W L_cut : ℝ}
  {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k}
  {SL : SectionStationaryLift h_mult b C F C₂ k} {q : LiftState Torus × ℝ}
  (P : PathOffset SD SL q lam C_B C_T d W L_cut)
  (left : Bool) {J : ℤ} (hJ : sidePeakDate (SL.H q.1) q.1.2.2 (if left then -1 else 1) = J)

include P hJ

lemma peak_info :
    let p := lowerPairMap SL q
    let j := pairLag (SL.H p.1) p.2
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let pk := (J + (l : ℤ)).toNat
    (pk : ℤ) = J + (l : ℤ) ∧ pk ≤ j ∧
    ∀ i : ℕ, inSeg pk (if left then 0 else j) i →
      ∀ s : ℕ, inSeg pk i s →
        SL.H p.1 (i : ℤ) - p.2 ≤ lam * (SL.H p.1 (s : ℤ) - p.2) + d := by
  have h := P.hpk (if left then -1 else 1) (by cases left <;> simp)
  dsimp only at h
  rw [hJ] at h
  refine ⟨h.1, h.2.2.1.le, ?_⟩
  cases left <;> simpa only [Bool.false_eq_true, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide] using
    h.2.2.2.2

lemma peak_nonneg : 0 ≤ SL.H q.1 J := by
  rw [← hJ, ← SL.H_zero q.1]
  exact (P.hshape _ (by cases left <;> simp) 0
    ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))).1

lemma peak_side : if left then lowerEndDate SL left q ≤ J else J ≤ lowerEndDate SL left q := by
  obtain ⟨hc, hj, _⟩ := peak_info P left hJ
  have hlag := P.hlag
  cases left <;> simp only [lowerEndDate, Bool.false_eq_true, ↓reduceIte] <;> omega

variable {v : ℝ × ℝ} (hv : norm2 v ≤ 1) (hd : 1 / 4 ≤ det2 (q.1.2.1 J) v)

/-- The starting date is a side maximum. Its axis may be tilted by the
rounding correction, for which a determinant lower bound of 1/4 suffices. -/
def arm (P : PathOffset SD SL q lam C_B C_T d W L_cut) (left : Bool)
    (hJ : sidePeakDate (SL.H q.1) q.1.2.2 (if left then -1 else 1) = J)
    (hv : norm2 v ≤ 1) (hd : 1 / 4 ≤ det2 (q.1.2.1 J) v) : ArmBlockCtx SD := by
  let p := lowerPairMap SL q
  let l := firstDropSide (SL.H q.1) (-1) q.2
  let κ := (2 - lam) / 4
  have h := P.hbase.choose_spec.2
  have hc := BaseGoodPairSet.hcons h
  refine {
    orb := p.1.1
    H := SL.H p.1
    e := p.1.2.1
    hcons := hc
    j := pairLag (SL.H p.1) p.2
    hj2 := h.1
    p := (J + (l : ℤ)).toNat
    hpj := (peak_info P left hJ).2.1
    hdense := fun i _ _ => h.2.2.1 i
    u := p.2
    v := v
    hv := hv
    d := det2 (q.1.2.1 J) v
    d_min := 1 / 4
    hd_min_pos := by norm_num
    hd_ge := hd.trans (le_abs_self _)
    hdet_pk := ?_
    C_B := C_B
    hCB := (by norm_num : (2 : ℝ) ≤ 6).trans P.hCB6
    C_T := C_T
    hCT := P.hCT2
    htri := P.htri
    hdepth := h.2.2.2.2.2.2.2.2.2
    κ := κ
    hκ_pos := by dsimp only [κ]; linarith only [P.hlam2]
    hκ_lt1 := by dsimp only [κ]; linarith only [P.hlam1]
    W_const := W
    hW1 := P.hW1
    m_cut := max L_cut (shapeBlockCutoff C_B d κ)
    hdisk0 := fun m hm => hasScaleTransferDisks_of_mem_goodDisk SD hc P.hbase.choose_spec.1
      h.2.2.2.2.1 m ((le_max_left _ _).trans hm)
    hdiskj := fun m hm => hasScaleTransferDisks_of_mem_goodDisk SD hc P.hbase.choose_spec.1
      h.2.2.2.2.2.1 m ((le_max_left _ _).trans hm) }
  change det2 (q.1.2.1 (((J + (l : ℤ)).toNat : ℤ) + -(l : ℤ))) v = _
  rw [(peak_info P left hJ).1, add_neg_cancel_right]

include hv hd

lemma arm_depth :
    let ctx := arm P left hJ hv hd
    ctx.Δ ctx.p = SL.H q.1 J + q.2 := by
  intro ctx
  change SL.H (lowerPairMap SL q).1 (ctx.p : ℤ) - (lowerPairMap SL q).2 = _
  have hpk : (ctx.p : ℤ) = J + (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) :=
    (peak_info P left hJ).1
  rw [lowerPairMap_H_sub, hpk, add_sub_cancel_right]

lemma arm_seed :
    let ctx := arm P left hJ hv hd
    ctx.X₀ ctx.p = (Real.exp (-SL.H q.1 J - q.2) / det2 (q.1.2.1 J) v) • v := by
  intro ctx
  have ht : ctx.T ctx.p ctx.p = 1 := by simp [ArmBlockCtx.T, transferMat, forwardTransfer]
  rw [ArmBlockCtx.X₀, ht, show matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) _ = _ from sl2MatApp_one _,
    smul_smul, arm_depth P left hJ hv hd, neg_add, div_eq_mul_inv]
  rfl

lemma arm_chain :
    let ctx := arm P left hJ hv hd
    HasArmBlockChain ctx.Δ ctx.T ctx.j ctx.p (if left then 0 else ctx.j) ctx.κ ctx.M_cut := by
  intro ctx
  have hbj : (if left then 0 else ctx.j) ≤ ctx.j := by cases left <;> simp
  refine hasArmBlockChain_of_greedy ctx hbj fun a c ha hc _ hcut hdrop hfirst => ?_
  have haj := ha.2.trans (max_le ctx.hpj hbj)
  have hcj := hc.2.trans (max_le haj hbj)
  have hκ : ctx.κ = (2 - lam) / 4 := rfl
  refine ordinary_block_norm_of_shape SL (ctx := ctx) (x := (lowerPairMap SL q).1)
    (lam := lam) rfl rfl P.hCB6 P.hbase.choose_spec.2.2.2.2.2.2.2.2.2.1 P.hd_nn
    (by linarith only [hκ, P.hlam1]) (by linarith only [hκ]) (le_max_right _ _)
    haj hcj hcut hdrop hfirst fun i hi _ => ?_
  have hi' : inSeg ctx.p (if left then 0 else ctx.j) i := by
    unfold inSeg at ha hc hi ⊢
    omega
  have ha' : inSeg ctx.p i a := by
    unfold inSeg at ha hc hi ⊢
    omega
  exact (peak_info P left hJ).2.2 i hi' a ha'

lemma arm_step :
    let ctx := arm P left hJ hv hd
    peakStepThresh C_B ((2 - lam) / 4) ≤ SL.H q.1 J + q.2 →
    (F.sec k).stepBound (ctx.orb (ctx.p : ℤ)) <
      Real.exp ((1 - 14 * armPropEps ((2 - lam) / 4)) * ctx.Δ ctx.p) := by
  intro ctx hΔ
  rw [← arm_depth P left hJ hv hd] at hΔ
  exact stepBound_pk_lt_of_depth P.hCB6 ctx.hκ_pos ctx.hκ_lt1 ctx.hpj
    P.hbase.choose_spec.2.2.2.2.2.2.2.2.2.1 ctx.hdepth hΔ

end SingleStage

end ExteriorShift

variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  (A : AsymptoticMainArraySeq L SD_all S) {idx : ℕ → ℕ}
  {x x' : ℕ → LiftState Torus} {Y t : ℕ → ℝ} {J : ℕ → ℤ} {v : ℕ → ℝ × ℝ}
  {e e' : EndRecSpace} {τ lam C_B C_T d W L_cut lam' C_B' C_T' d' W' L_cut' : ℝ}

local notation "σA" => (S.sub' ∘ A.sub₀ ∘ idx)
local notation "SLn" => (fun n => L.SL (σA n))
local notation "kn" => (fun n => ks (L.sub (σA n)))

namespace ExteriorShift

/-- A genuine displacement along the chosen axis, with an integer lift of the phase. -/
def ExactMove (k : ℝ) (z z' : Torus) (H Y t d : ℝ) (v : ℝ × ℝ) : Prop :=
  (F.sec k).sheet z' = (F.sec k).sheet z ∧
    ∃ m : ℤ, (F.phaseLift k z' + (m : ℝ) - F.phaseLift k z,
      (F.sec k).energy z' - (F.sec k).energy z) = (Real.exp (-H - Y) * t / d) • v

lemma ExactMove.reverse {k H H' Y t d d' : ℝ} {z z' : Torus} {v : ℝ × ℝ}
    (hm : ExactMove (F := F) k z z' H Y t d v) (hd' : 1 / 4 ≤ d') :
    ExactMove (F := F) k z' z H' Y (-t * (Real.exp (H' - H) * (d' / d))) d' v := by
  obtain ⟨hs, m, h⟩ := hm
  refine ⟨hs.symm, -m, ?_⟩
  have heq : Real.exp (-H' - Y) * (-t * (Real.exp (H' - H) * (d' / d))) / d' =
      -(Real.exp (-H - Y) * t / d) := by
    have hne : d' ≠ 0 := by linarith
    rw [show -H - Y = -H' - Y + (H' - H) by ring, Real.exp_add]
    field_simp
  rw [heq, neg_smul, ← h]
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] <;> ring

/-- The primed date cannot lie far in the interior of the unprimed piece.
If the shift is bounded in both directions the same data identify the crossing. -/
lemma one_direction
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hRP : RegularProfilesProp)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hidx : StrictMono idx) (left : Bool) (hY : Tendsto Y atTop atTop)
    (ht : Tendsto t atTop (𝓝 τ)) (he : e ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (he' : e' ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (hw : ∀ l, Window SLn x Y D_plus D_minus L.C₁ l e)
    (hw' : Window SLn x' Y D_plus D_minus L.C₁ left e')
    (P : ∀ n, PathOffset (SD_all (σA n)) (SLn n) (x n, Y n) lam C_B C_T d W L_cut)
    (P' : ∀ n, PathOffset (SD_all (σA n)) (SLn n) (x' n, Y n) lam' C_B' C_T' d' W' L_cut')
    (hx' : ∀ n, x' n ∈ A.valSel (idx n))
    (hJ : ∀ n, sidePeakDate ((SLn n).H (x n)) (x n).2.2 (if left then -1 else 1) = J n)
    (hJ' : ∀ n, sidePeakDate ((SLn n).H (x' n)) (x' n).2.2 (if left then -1 else 1) = J n)
    (hv : ∀ n, norm2 (v n) ≤ 1) (hd : ∀ n, 1 / 4 ≤ det2 ((x n).2.1 (J n)) (v n))
    (hdiff : Tendsto (fun n =>
      det2 ((x' n).2.1 (J n)) (v n) - det2 ((x n).2.1 (J n)) (v n)) atTop (𝓝 0))
    (hH : Tendsto (fun n => (SLn n).H (x' n) (J n) - (SLn n).H (x n) (J n)) atTop (𝓝 0))
    (hm : ∀ n, ExactMove (F := F) (kn n) ((x n).1 (J n)) ((x' n).1 (J n))
      ((SLn n).H (x n) (J n)) (Y n) (t n) (det2 ((x n).2.1 (J n)) (v n)) (v n)) :
    let O (n : ℕ) := lowerEndDate (SLn n) left (x n, Y n)
    let O' (n : ℕ) := lowerEndDate (SLn n) left (x' n, Y n)
    (∃ R : ℕ, ∀ᶠ n in atTop, (if left then O' n - O n else O n - O' n) ≤ (R : ℤ)) ∧
    ((∃ R : ℕ, ∀ᶠ n in atTop, |O' n - O n| ≤ (R : ℤ)) →
      IsCanonicalRecentering (endCrossing hDp hDm hC left e) (endCrossing hDp hDm hC left e') τ) := by
  intro O O'
  let SD (n : ℕ) := SD_all (σA n)
  let ctx (n : ℕ) := arm (P n) left (hJ n) (hv n) (hd n)
  let l (n : ℕ) : ℤ := (firstDropSide ((SLn n).H (x n)) (-1) (Y n) : ℤ)
  let base (n : ℕ) : ℤ := if left then 0 else ((ctx n).j : ℤ)
  let orb' (n : ℕ) (i : ℤ) := (x' n).1 (-l n + i)
  let o' (n : ℕ) := O' n + l n
  let E' (n : ℕ) := Real.exp ((SLn n).H (x' n) (O' n) + Y n) • (x' n).2.1 (O' n)
  have hpk (n : ℕ) : ((ctx n).p : ℤ) = J n + l n := (peak_info (P n) left (hJ n)).1
  have hbase (n : ℕ) (i : ℤ) : base n + i - l n = O n + i := base_eq (P n) left i
  have hshift (n : ℕ) : o' n - base n = O' n - O n := by
    have := hbase n 0
    dsimp only [o']
    omega
  -- Both endpoint distances diverge, including when J is the lower peak.
  have hΔ : Tendsto (fun n => (SLn n).H (x n) (J n) + Y n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (peak_nonneg (P n) left (hJ n))) hY
  have hp : Tendsto (fun n => (ctx n).p) atTop atTop := by
    refine ((hw true).far hΔ).congr fun n => ?_
    change (J n - -l n).natAbs = (ctx n).p
    have := hpk n
    omega
  have hjp : Tendsto (fun n => (ctx n).j - (ctx n).p) atTop atTop := by
    refine ((hw false).far hΔ).congr fun n => ?_
    let r := firstDropSide ((SLn n).H (x n)) 1 (Y n)
    change (J n - (r : ℤ)).natAbs = (ctx n).j - (ctx n).p
    have hj : ((ctx n).j : ℤ) = l n + r := by
      change (pairLag _ _ : ℤ) = _
      rw [(P n).hlag, Nat.cast_add]
    have := hpk n
    have := (ctx n).hpj
    omega
  have hblk := fun n => arm_chain (P n) left (hJ n) (hv n) (hd n)
  have hstep := (hΔ.eventually (eventually_ge_atTop (peakStepThresh C_B ((2 - lam) / 4)))).mono
    fun n hn => arm_step (P n) left (hJ n) (hv n) (hd n) hn
  let w := (side left e).1
  have hf (i : ℤ) : Tendsto (fun n => fastLiftOf h_mult F (kn n) ((ctx n).orb (base n + i)))
      atTop (𝓝 (limX w i)) :=
    ((hw left).fast i).congr fun n => congrArg (fastLiftOf h_mult F _) (congrArg (x n).1 (hbase n i).symm)
  have hh (i : ℤ) : Tendsto (fun n => (ctx n).H (base n + i) - (ctx n).u) atTop
      (𝓝 (limH D_plus D_minus L.C₁ w i - level left e)) := by
    refine ((hw left).height i).congr fun n => ?_
    exact ((lowerPairMap_H_sub (SLn n) (x n, Y n) (base n + i)).trans
      (congrArg (fun t => (SLn n).H (x n) t + Y n) (hbase n i))).symm
  have hvec (i : ℤ) : Tendsto (fun n => (ctx n).e (base n + i)) atTop (𝓝 (limE w i)) :=
    ((hw left).vec i).congr fun n => congrArg (x n).2.1 (hbase n i).symm
  -- The displaced orbit is the primed path in the unprimed pair's coordinates.
  have horb (n : ℕ) (i : ℤ) : orb' n i ∈ F.goodCarrier (kn n) ∧
      orb' n (i + 1) = (F.sec (kn n)).returnMap (orb' n i) := by
    have h := (P' n).hcons.2 (-l n + i)
    exact ⟨h.1, (congrArg (x' n).1 (add_assoc (-l n) i 1).symm).trans h.2.2.1⟩
  have hJorb (n : ℕ) : orb' n ((ctx n).p : ℤ) = (x' n).1 (J n) :=
    congrArg (x' n).1 (by have := hpk n; omega : -l n + ((ctx n).p : ℤ) = J n)
  have hnotB (n : ℕ) : orb' n ((ctx n).p : ℤ) ∉ A.B_torus (idx n) := by
    rw [hJorb]
    exact (hx' n).2.1 _
  have hanc (n : ℕ) :
      let z := (ctx n).orb ((ctx n).p : ℤ)
      let z' := orb' n ((ctx n).p : ℤ)
      let v₀ := t n • (ctx n).X₀ (ctx n).p
      (F.sec (kn n)).sheet z' = (F.sec (kn n)).sheet z ∧
      (F.sec (kn n)).energy z' - (F.sec (kn n)).energy z = v₀.2 ∧
      ∃ m : ℤ, F.phaseLift (kn n) z' + (m : ℝ) - F.phaseLift (kn n) z = v₀.1 := by
    have hz : (ctx n).orb ((ctx n).p : ℤ) = (x n).1 (J n) :=
      congrArg (x n).1 (by have := hpk n; omega : ((ctx n).p : ℤ) + -l n = J n)
    have hv₀ : t n • (ctx n).X₀ (ctx n).p =
        (Real.exp (-(SLn n).H (x n) (J n) - Y n) * t n / det2 ((x n).2.1 (J n)) (v n)) • v n := by
      rw [arm_seed (P n) left (hJ n) (hv n) (hd n), smul_smul]
      congr 1
      ring
    dsimp only
    rw [hz, hJorb, hv₀]
    obtain ⟨hs, m, h⟩ := hm n
    exact ⟨hs, congrArg Prod.snd h, m, congrArg Prod.fst h⟩
  have ho_side (n : ℕ) : if left then o' n ≤ ((ctx n).p : ℤ) else ((ctx n).p : ℤ) ≤ o' n := by
    have hs : if left then O' n ≤ J n else J n ≤ O' n := peak_side (P' n) left (hJ' n)
    rw [hpk]
    dsimp only [o']
    split_ifs at hs ⊢ <;> omega
  have hE (n : ℕ) : norm2 (E' n) ≤ 1 := by
    have hneg : 0 ≤ -Y n - (SLn n).H (x' n) (O' n) := ((P' n).hheight left).1
    dsimp only [E']
    rw [norm2_smul_eq, abs_of_pos (Real.exp_pos _), ((P' n).hcons.2 (O' n)).2.2.2.2.1, mul_one]
    exact Real.exp_le_one_iff.mpr (by linarith only [hneg])
  have hbr : Tendsto (fun n => det2 (E' n) (matApp
      (transferMat (F.sec (kn n)).returnDeriv (orb' n) ((ctx n).p : ℤ) (o' n))
      ((ctx n).X₀ (ctx n).p))) atTop (𝓝 1) := by
    refine (peak_shift_parameter_limits (Eventually.of_forall hd) hdiff hH ht).1.congr fun n => ?_
    dsimp only [orb']
    rw [transferMat_shift, show -l n + ((ctx n).p : ℤ) = J n by have := hpk n; omega,
      show -l n + o' n = O' n by dsimp only [o']; omega,
      arm_seed (P n) left (hJ n) (hv n) (hd n)]
    exact (hbr_exact (P' n).hcons (J n) (O' n) (v n) ((SLn n).H (x n) (J n)) (Y n) _).symm
  obtain ⟨hwg, ⟨χ, hreg⟩, hXE, ⟨curve⟩⟩ := crossing_props hDp hDm hRP he left
  have hB0 := fun n => A.hB0 (idx n)
  have hBstep := fun n => A.hB_step (idx n)
  have hBavoid := fun n => A.hB_avoid (idx n)
  constructor
  · obtain ⟨R, hR⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hBstep hBavoid left ctx
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hp hjp hblk hstep hwg (level left e) hf hh ht horb hnotB hanc (o'_end := o')
      (E'_end := E') one_pos ho_side (Eventually.of_forall hE)
      ((hbr.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h =>
        h.trans (le_abs_self _))
    refine ⟨R, ?_⟩
    filter_upwards [hR] with n hn
    have hs := hshift n
    dsimp only [base] at hs
    split_ifs at hn hs ⊢ <;> omega
  · rintro ⟨R, hR⟩
    have hs : ∀ᶠ n in atTop, |o' n - base n| ≤ (R : ℤ) :=
      hR.mono fun n hn => by rw [hshift]; exact hn
    have hf' : Tendsto (fun n => fastLiftOf h_mult F (kn n) (orb' n (o' n))) atTop
        (𝓝 (limX (side left e').1 0)) := by
      refine (hw'.fast 0).congr fun n => congrArg (fastLiftOf h_mult F _) (congrArg (x' n).1 ?_)
      change O' n + 0 = -l n + (O' n + l n)
      omega
    have hsub := (L.sub_mono.comp (S.strictMono_sub'.comp (A.hsub₀_mono.comp hidx))).tendsto_atTop
    obtain ⟨_, ⟨χ', hreg'⟩, hXE', _⟩ := crossing_props hDp hDm hRP he' left
    rw [crossing_eq, crossing_eq]
    exact arm_end_recentering_of_bounded_shift hDp hDm hC (ks := kn)
      (fun _ => hks_pos _) (hks_lim.comp hsub) (hh_lim.comp hsub)
      (hDp_lim.comp hsub) (hDm_lim.comp hsub) SD hB0 hBstep hBavoid left ctx
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hp hjp hblk hstep hwg (level left e) (level left e') (radianLiftProj_radianTorusLift _)
      hreg hXE hreg' hXE' curve hf hh hvec ht horb hnotB hanc hs hf' hw'.end_vec hbr

end ExteriorShift

open ExteriorShift

/-- Deterministic R16 move theorem along any retained subsequence. The second
path may have its own tight constants. The hypotheses allow exact displacements
of arbitrary size tending to a finite parameter, including zero, and rounded
displacements in the lower peak regime. The bound also controls the primed
height at the unprimed date, as needed for the supplementary probes. -/
theorem AsymptoticMainArraySeq.move_shift_recentering
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hRP : RegularProfilesProp)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hidx : StrictMono idx) (isLeft : Bool) {D : ℕ → ℝ}
    (hD : Tendsto D atTop atTop) (hY : Tendsto Y atTop atTop) (ht : Tendsto t atTop (𝓝 τ))
    (he : e ∈ GoodEndRecSet D_plus D_minus L.C₁ hC) (he' : e' ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (hEnd : Tendsto (fun n => stageEndRec L (S.sub' ∘ A.sub₀) (idx n)
      (lowerPairMap (SLn n) (x n, Y n))) atTop (𝓝 e))
    (hEnd' : Tendsto (fun n => stageEndRec L (S.sub' ∘ A.sub₀) (idx n)
      (lowerPairMap (SLn n) (x' n, Y n))) atTop (𝓝 e'))
    (hg : ∀ᶠ n in atTop, x n ∈ A.valSel (idx n) ∧
      PathOffset (SD_all (σA n)) (SLn n) (x n, Y n) lam C_B C_T d W L_cut)
    (hg' : ∀ᶠ n in atTop, x' n ∈ A.valSel (idx n) ∧
      PathOffset (SD_all (σA n)) (SLn n) (x' n, Y n) lam' C_B' C_T' d' W' L_cut')
    (hm : ∀ᶠ n in atTop,
      let H := (SLn n).H (x n) (J n)
      let H' := (SLn n).H (x' n) (J n)
      let dJ := det2 ((x n).2.1 (J n)) (v n)
      let dJ' := det2 ((x' n).2.1 (J n)) (v n)
      let z := (x n).1 (J n)
      let z' := (x' n).1 (J n)
      let base := (Real.exp (-H - Y n) * t n / dJ) • v n
      sidePeakDate ((SLn n).H (x n)) (x n).2.2 (if isLeft then -1 else 1) = J n ∧
      sidePeakDate ((SLn n).H (x' n)) (x' n).2.2 (if isLeft then -1 else 1) = J n ∧
      norm2 (v n) ≤ 1 ∧ 1 / 2 ≤ dJ ∧ 1 / 2 ≤ dJ' ∧
      |H' - H| ≤ (D n)⁻¹ ∧ |dJ' - dJ| ≤ (D n)⁻¹ ∧
      (F.sec (kn n)).sheet z' = (F.sec (kn n)).sheet z ∧
      ∃ m : ℤ, let δ := (F.phaseLift (kn n) z' + (m : ℝ) - F.phaseLift (kn n) z,
        (F.sec (kn n)).energy z' - (F.sec (kn n)).energy z)
      δ = base ∨ H + Y n ≤ 4 * D n ∧ Real.exp (-50 * D n) ≤ |t n| ∧
        norm2 (δ - base) ≤ Real.exp (-196 * D n)) :
    let O (n : ℕ) := lowerEndDate (SLn n) isLeft (x n, Y n)
    let O' (n : ℕ) := lowerEndDate (SLn n) isLeft (x' n, Y n)
    (∃ R : ℕ, ∀ᶠ n in atTop, |O' n - O n| ≤ (R : ℤ) ∧
      |(SLn n).H (x' n) (O' n) + Y n| ≤ (R : ℝ) ∧
      |(SLn n).H (x' n) (O n) + Y n| ≤ (R : ℝ)) ∧
    IsCanonicalRecentering (endCrossing hDp hDm hC isLeft e)
      (endCrossing hDp hDm hC isLeft e') τ := by
  intro O O'
  let H (n : ℕ) := (SLn n).H (x n) (J n)
  let H' (n : ℕ) := (SLn n).H (x' n) (J n)
  let E (n : ℕ) := (x n).2.1 (J n)
  let E' (n : ℕ) := (x' n).2.1 (J n)
  have hsmall {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, |f n| ≤ (D n)⁻¹) : Tendsto f atTop (𝓝 0) :=
    squeeze_zero_norm' (h.mono fun _ hn => by rw [Real.norm_eq_abs]; exact hn)
      (tendsto_inv_atTop_zero.comp hD)
  have hH : Tendsto (fun n => H' n - H n) atTop (𝓝 0) :=
    hsmall (hm.mono fun _ h => h.2.2.2.2.2.1)
  have hd : Tendsto (fun n => det2 (E' n) (v n) - det2 (E n) (v n)) atTop (𝓝 0) :=
    hsmall (hm.mono fun _ h => h.2.2.2.2.2.2.1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm.mono fun _ h => h.2.2.2.2.2.2.2.2)
  choose! m hm' using hN₀
  let δ (n : ℕ) :=
    (F.phaseLift (kn n) ((x' n).1 (J n)) + (m n : ℝ) - F.phaseLift (kn n) ((x n).1 (J n)),
      (F.sec (kn n)).energy ((x' n).1 (J n)) - (F.sec (kn n)).energy ((x n).1 (J n)))
  -- Make the motion exact, preserving transversality on both paths.
  obtain ⟨w, s, hs, hdw, haxis⟩ := exists_exact_axis_of_rounded_move
    (Δ := fun n => H n + Y n) (e := E) (e' := E') (v := v) (disp := δ) hD ht
    (by
      filter_upwards [hg, hg', hm] with n hn hn' h
      exact ⟨(hn.2.hcons.2 _).2.2.2.2.1, (hn'.2.hcons.2 _).2.2.2.2.1,
        h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    hd (by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      dsimp only
      rw [show -(H n + Y n) = -H n - Y n by ring]
      exact hm' n hn)
  -- Shift to a common tail to apply the orbit lemmas, which take data at every n.
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.and (hg'.and (hm.and haxis)))
  let u (n : ℕ) := n + N
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_right h N
  have hall := fun n => hN (u n) (Nat.le_add_left _ _)
  have hσ : StrictMono (σA ∘ u) :=
    S.strictMono_sub'.comp (A.hsub₀_mono.comp (hidx.comp hu))
  have P := fun n => (hall n).1.2
  have P' := fun n => (hall n).2.1.2
  have hw := window_of_stageEndRec (L := L) (SD_all := SD_all) (x := x ∘ u)
    hks_pos hks_lim hDp_lim hDm_lim hσ (hY.comp hu.tendsto_atTop) P
    (fun n => (hall n).1.1.1.1) he (hEnd.comp hu.tendsto_atTop)
  have hw' := window_of_stageEndRec (L := L) (SD_all := SD_all) (x := x' ∘ u)
    hks_pos hks_lim hDp_lim hDm_lim hσ (hY.comp hu.tendsto_atTop) P'
    (fun n => (hall n).2.1.1.1.1) he' (hEnd'.comp hu.tendsto_atTop)
  have hJ := fun n => (hall n).2.2.1.1
  have hJ' := fun n => (hall n).2.2.1.2.1
  have hv := fun n => (hall n).2.2.2.1
  have hd₀ := fun n => (hall n).2.2.2.2.1
  have hd₁ := fun n => (hall n).2.2.2.2.2.1
  have hexact (n : ℕ) : ExactMove (F := F) (kn (u n)) ((x (u n)).1 (J (u n)))
      ((x' (u n)).1 (J (u n))) (H (u n)) (Y (u n)) (s (u n))
      (det2 (E (u n)) (w (u n))) (w (u n)) := by
    refine ⟨(hall n).2.2.1.2.2.2.2.2.2.2.1, m (u n), ?_⟩
    rw [show -H (u n) - Y (u n) = -(H (u n) + Y (u n)) by ring]
    exact (hall n).2.2.2.2.2.2
  have ht' := (peak_shift_parameter_limits (Eventually.of_forall hd₀)
    (hdw.comp hu.tendsto_atTop) (hH.comp hu.tendsto_atTop) (hs.comp hu.tendsto_atTop)).2
  have hrev {f g : ℕ → ℝ} (h : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
      Tendsto (fun n => g (u n) - f (u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_sub, neg_zero] using (h.comp hu.tendsto_atTop).neg
  obtain ⟨⟨R, hR⟩, hrec⟩ := one_direction A (J := J ∘ u) (v := w ∘ u)
    hDp hDm hRP hks_pos hks_lim hh_lim hDp_lim hDm_lim (hidx.comp hu) isLeft
    (hY.comp hu.tendsto_atTop) (hs.comp hu.tendsto_atTop) he he' hw (hw' isLeft) P P'
    (fun n => (hall n).2.1.1) hJ hJ' hv hd₀ (hdw.comp hu.tendsto_atTop) (hH.comp hu.tendsto_atTop) hexact
  obtain ⟨R', hR'⟩ := (one_direction A (J := J ∘ u) (v := w ∘ u)
    hDp hDm hRP hks_pos hks_lim hh_lim hDp_lim hDm_lim (hidx.comp hu) isLeft
    (hY.comp hu.tendsto_atTop) ht' he' he hw' (hw isLeft) P' P
    (fun n => (hall n).1.1) hJ' hJ hv hd₁ (hrev hdw) (hrev hH)
    (fun n => (hexact n).reverse (hd₁ n))).1
  have hb : ∃ B : ℕ, ∀ᶠ n in atTop, |O' (u n) - O (u n)| ≤ (B : ℤ) := by
    refine ⟨max R R', ?_⟩
    filter_upwards [hR, hR'] with n hn hn'
    change (if isLeft then O' (u n) - O (u n) else O (u n) - O' (u n)) ≤ (R : ℤ) at hn
    change (if isLeft then O (u n) - O' (u n) else O' (u n) - O (u n)) ≤ (R' : ℤ) at hn'
    rw [abs_le]
    split_ifs at hn hn' <;> omega
  obtain ⟨B, hB⟩ := (hw' isLeft).shifted_heights (o := O ∘ u) hb
  refine ⟨⟨B, ?_⟩, hrec hb⟩
  rw [← map_add_atTop_eq_nat N, eventually_map]
  exact hB

end

end SmallParameterStandardMap.TwoPeak.R18
