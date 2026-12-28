module

public import SmallParameterStandardMap.Convergence.R22.Step6a1a_DegreesAndGoodOmega

@[expose] public section

/-!
# R22 Step 6a1b: Anchor `ExteriorArmSeq` Builder (`mkAnchorExteriorArmSeq`)

Decomposed into four small helper lemmas so each elaborates cleanly under 50k heartbeats:
1. `transferMat_e_eq`: unit-vector transport along `IsConsistentSectionOrbit`.
2. `anchor_K_match`: schedule entry match `A * d.entry = 2π * sheetD / |s₀|`.
3. `anchor_height_and_lyap_lim`: inward `H_n` limit `h_lim` and Lyapunov rate `h_lim j / j → χ`.
4. `anchor_end_and_det_V0`: uniform `hend` cutoff and `det2 (B_in E) V₀ → 1`.
5. `mkAnchorExteriorArmSeq`: assembles the full `ExteriorArmSeq F` for any anchor arm.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma matApp_smul_vec (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ) :
    matApp M (c • v) = c • matApp M v := by ext <;> simp [matApp] <;> ring

lemma transferMat_e_eq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hc : IsConsistentSectionOrbit F k orb h e) (a t : ℤ) :
    matApp (transferMat (F.sec k).returnDeriv orb a t) (e a) = Real.exp (h t - h a) • e t := by
  have hstep : ∀ s : ℤ, matApp ((F.sec k).returnDeriv (orb s)) (e s) =
      Real.exp (h (s + 1) - h s) • e (s + 1) := fun s => (hc.2 s).2.2.2.2.2.1
  have hdet_s : ∀ s : ℤ, ((F.sec k).returnDeriv (orb s)).det = 1 := fun s => (hc.2 s).2.2.2.1
  have hstep_inv : ∀ s : ℤ, matApp ((F.sec k).returnDeriv (orb s))⁻¹ (e (s + 1)) =
      Real.exp (h s - h (s + 1)) • e s := fun s => by
    have h1 := congrArg (matApp ((F.sec k).returnDeriv (orb s))⁻¹) (hstep s)
    rw [← matApp_mul, Matrix.nonsing_inv_mul _ (by rw [hdet_s s]; exact isUnit_one), matApp_one, matApp_smul_vec] at h1
    have h2 := congrArg (fun v => Real.exp (h s - h (s + 1)) • v) h1.symm
    simpa [smul_smul, ← Real.exp_add] using h2
  by_cases hle : a ≤ t
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    have ht_eq : t = a + (d : ℤ) := by omega
    rw [ht_eq]; clear hd ht_eq hle t
    induction d with
    | zero => simp [transferMat_self, matApp_one]
    | succ d ih =>
      rw [show a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 by push_cast; ring,
        ← transferMat_comp hdet_s a (a + (d : ℤ)) ((a + (d : ℤ)) + 1),
        transferMat_step_fwd, matApp_mul, ih, matApp_smul_vec, hstep, smul_smul, ← Real.exp_add]
      congr 2; ring
  · push Not at hle
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle.le)
    have ht_eq : t = a - (d : ℤ) := by omega
    rw [ht_eq]; clear hd ht_eq hle t
    induction d with
    | zero => simp [transferMat_self, matApp_one]
    | succ d ih =>
      have hstep' : transferMat (F.sec k).returnDeriv orb (a - (d : ℤ)) ((a - (d : ℤ)) - 1) =
          ((F.sec k).returnDeriv (orb ((a - (d : ℤ)) - 1)))⁻¹ := by
        simpa only [sub_add_cancel] using transferMat_step_bwd hdet_s ((a - (d : ℤ)) - 1)
      have hsi := hstep_inv ((a - (d : ℤ)) - 1)
      simp only [sub_add_cancel] at hsi
      rw [show a - ((d + 1 : ℕ) : ℤ) = (a - (d : ℤ)) - 1 by push_cast; ring,
        ← transferMat_comp hdet_s a (a - (d : ℤ)) ((a - (d : ℤ)) - 1),
        hstep', matApp_mul, ih, matApp_smul_vec, hsi, smul_smul, ← Real.exp_add]
      congr 2; ring

private lemma anchor_K_match {D_plus D_minus s₀ : ℝ} (hDp_pos : 0 < D_plus) (hs₀ : s₀ ≠ 0)
    (inwardFwd sh₀ : Bool) (qp₀ : ℝ × ℝ) {W : LabeledCrossing (D_minus / D_plus)}
    (hW_sched : W.label.schedule = if 0 < s₀ then .constant else .alternating (D_minus / D_plus))
    (hW_scale : W.label.scale =
      2 * Real.pi * (if 0 < s₀ then sheetD D_plus D_minus (if inwardFwd then sh₀ else if 0 < s₀ then sh₀ else !sh₀) else D_plus) / |s₀|)
    (hW_idx : W.point.1.val = (if 0 < s₀ then 0 else if (if inwardFwd then sh₀ else if 0 < s₀ then sh₀ else !sh₀) then 0 else 1)) :
    ∀ j : ℕ, W.label.scale * W.label.schedule.entry ((W.point.1.val : ℤ) + j).natAbs =
      2 * Real.pi * (sheetD D_plus D_minus
        (inwardLimTriple D_plus D_minus s₀ inwardFwd sh₀ qp₀.1 qp₀.2
          (if inwardFwd then j else j + 1)).1 / |s₀|) := by
  intro j
  have hsh_trip : ∀ m : ℕ, (inwardLimTriple D_plus D_minus s₀ inwardFwd sh₀ qp₀.1 qp₀.2 m).1 =
      if 0 < s₀ then sh₀ else if m % 2 = 0 then sh₀ else !sh₀ := fun m => by
    induction m with
    | zero => simp [inwardLimTriple]
    | succ m ih =>
      dsimp only [inwardLimTriple]; rw [ih]
      by_cases hpos : 0 < s₀
      · cases inwardFwd <;> simp [hpos]
      · simp only [hpos, ↓reduceIte]
        by_cases hm : m % 2 = 0
        · have h1 : (m + 1) % 2 ≠ 0 := by omega
          cases inwardFwd <;> simp [hm, h1]
        · have h1 : (m + 1) % 2 = 0 := by omega
          cases inwardFwd <;> simp [hm, h1]
  rw [hsh_trip, hW_scale]
  have hentry : W.label.schedule.entry ((W.point.1.val : ℤ) + j).natAbs =
      if 0 < s₀ then 1 else if ((W.point.1.val : ℤ) + j).natAbs % 2 = 0 then 1 else D_minus / D_plus := by
    have hgen : ∀ (sc : SineSchedule) (m : ℕ), sc = (if 0 < s₀ then .constant else .alternating (D_minus / D_plus)) →
        sc.entry m = if 0 < s₀ then 1 else if m % 2 = 0 then 1 else D_minus / D_plus := fun sc m hsc => by
      rw [hsc]; by_cases hpos : 0 < s₀ <;> simp [hpos, SineSchedule.entry]
    exact hgen _ _ hW_sched
  rw [hentry]
  by_cases hpos : 0 < s₀
  · simp only [hpos, ↓reduceIte, mul_one]; cases inwardFwd <;> simp [mul_div_assoc]
  · simp only [hpos, ↓reduceIte, hW_idx]
    have hDp_ne : D_plus ≠ 0 := hDp_pos.ne'
    cases inwardFwd <;> cases sh₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
    · by_cases hj : j % 2 = 0
      · have h1 : (j + 1) % 2 ≠ 0 := by omega
        simp [hj, h1, sheetD]; ring
      · have h1 : (j + 1) % 2 = 0 := by omega
        simp [hj, h1, sheetD]; field_simp [hDp_ne, abs_ne_zero.mpr hs₀]
    · have hnat : ((1 : ℤ) + (j : ℤ)).natAbs = 1 + j := by omega
      by_cases hj : j % 2 = 0
      · have h1 : (j + 1) % 2 ≠ 0 := by omega
        have h2 : (1 + j) % 2 ≠ 0 := by omega
        simp [hnat, h1, h2, sheetD]; field_simp [hDp_ne, abs_ne_zero.mpr hs₀]
      · have h1 : (j + 1) % 2 = 0 := by omega
        have h2 : (1 + j) % 2 = 0 := by omega
        simp [hnat, h1, h2, sheetD]; ring
    · have hnat : ((1 : ℤ) + (j : ℤ)).natAbs = 1 + j := by omega
      by_cases hj : j % 2 = 0
      · have h2 : (1 + j) % 2 ≠ 0 := by omega
        simp [hnat, hj, h2, sheetD]; field_simp [hDp_ne, abs_ne_zero.mpr hs₀]
      · have h2 : (1 + j) % 2 = 0 := by omega
        simp [hnat, hj, h2, sheetD]; ring
    · by_cases hj : j % 2 = 0
      · simp [hj, sheetD]; ring
      · simp [hj, sheetD]; field_simp [hDp_ne, abs_ne_zero.mpr hs₀]

private lemma anchor_height_and_lyap_lim {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (S : ConvergingExteriorSeq F)
    {A χ : ℝ} {d : SineSchedule} {i_sched : Fin d.period} {z_mark E_ang Y_ang : ℝ × ℝ}
    (hqp_lift : (if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀)) = z_mark)
    (hK : ∀ j : ℕ, A * d.entry ((i_sched.val : ℤ) + j).natAbs =
      2 * Real.pi * (sheetD S.D_plus S.D_minus
        (inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀
          (if S.inwardFwd then j else j + 1)).1 / |S.s₀|))
    (hbr : (inwardFrame S.s₀ S.inwardFwd).det * det2 E_ang Y_ang = 1)
    (hreg : IsScheduleRegular A d (i_sched, radianLiftProj z_mark) E_ang Y_ang χ)
    {h_orb : ℕ → ℤ → ℝ} {e_orb : ℕ → ℤ → ℝ × ℝ} {x_off : ℕ → ℝ}
    (hcons_ev : ∀ᶠ n in atTop, IsConsistentSectionOrbit F (S.ks n) (S.orb n) (h_orb n) (e_orb n))
    (hE_lim : Tendsto (fun n =>
      let z := S.orb n (S.o_ext n); let s := (F.sec (S.ks n)).action (h_mult (S.ks n)) z
      Real.exp (h_orb n (S.o_ext n) + x_off n) • matApp (inwardFrame s S.inwardFwd)⁻¹ (e_orb n (S.o_ext n)))
      atTop (𝓝 E_ang)) :
    let B_in := inwardFrame S.s₀ S.inwardFwd
    let h_lim : ℕ → ℝ := fun j =>
      Real.log (norm2 (matApp B_in (matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang)))
    Tendsto (fun n => Real.exp (h_orb n (S.o_ext n) + x_off n) • e_orb n (S.o_ext n)) atTop (𝓝 (matApp B_in E_ang)) ∧
    (∀ j : ℕ, 0 < norm2 (matApp B_in (matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang))) ∧
    (∀ j : ℕ, Tendsto (fun n => h_orb n (inwardDate (S.o_ext n) S.inwardFwd j) + x_off n) atTop (𝓝 (h_lim j))) ∧
    Tendsto (fun j : ℕ => h_lim j / (j : ℝ)) atTop (𝓝 χ) := by
  intro B_in h_lim
  have hBdet_ne : B_in.det ≠ 0 := inwardFrame_det_ne_zero S.hs₀ S.inwardFwd
  have hBL : B_in⁻¹ * B_in = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBdet_ne)
  have hE_ne : E_ang ≠ (0, 0) := fun h0 => by rw [h0] at hbr; simp [det2] at hbr
  have htr_lim := returnDeriv_inward_tendsto S hK
  have hE0_phys : Tendsto (fun n => Real.exp (h_orb n (S.o_ext n) + x_off n) • e_orb n (S.o_ext n))
      atTop (𝓝 (matApp B_in E_ang)) := by
    have hM : ∀ a b : Fin 2, Tendsto (fun n =>
        inwardFrame ((F.sec (S.ks n)).action (h_mult (S.ks n)) (S.orb n (S.o_ext n))) S.inwardFwd a b)
        atTop (𝓝 (B_in a b)) := fun a b => by
      dsimp only [B_in]
      cases S.inwardFwd <;> fin_cases a <;> fin_cases b <;>
        simp [inwardFrame, actionFrame, reversalFrame, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | exact tendsto_const_nhds | exact S.hs0.mul_const _
    have h1 := ((((hM 0 0).mul (continuous_fst.continuousAt.tendsto.comp hE_lim)).add
        ((hM 0 1).mul (continuous_snd.continuousAt.tendsto.comp hE_lim))).prodMk_nhds
      (((hM 1 0).mul (continuous_fst.continuousAt.tendsto.comp hE_lim)).add
        ((hM 1 1).mul (continuous_snd.continuousAt.tendsto.comp hE_lim))))
    refine h1.congr' (S.hs0.eventually (isOpen_ne.mem_nhds S.hs₀) |>.mono fun n hsn => ?_)
    have hdet_n := inwardFrame_det_ne_zero hsn S.inwardFwd
    change matApp (inwardFrame ((F.sec (S.ks n)).action (h_mult (S.ks n)) (S.orb n (S.o_ext n))) S.inwardFwd)
      (Real.exp (h_orb n (S.o_ext n) + x_off n) •
        matApp (inwardFrame ((F.sec (S.ks n)).action (h_mult (S.ks n)) (S.orb n (S.o_ext n))) S.inwardFwd)⁻¹
          (e_orb n (S.o_ext n))) = _
    rw [matApp_smul_vec, ← matApp_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_n), matApp_one]
  have hvec_lim : ∀ j : ℕ,
      Tendsto (fun n => Real.exp (h_orb n (inwardDate (S.o_ext n) S.inwardFwd j) + x_off n) •
          e_orb n (inwardDate (S.o_ext n) S.inwardFwd j))
        atTop (𝓝 (matApp B_in (matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang))) := fun j => by
    have hM_j : ∀ a b : Fin 2, Tendsto (fun n => transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
        (S.o_ext n) (inwardDate (S.o_ext n) S.inwardFwd j) a b) atTop
        (𝓝 ((B_in * scheduleLiftDerivIter A d i_sched.val j z_mark * B_in⁻¹) a b)) := by
      have h : Tendsto (fun n => transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
          (S.o_ext n) (inwardDate (S.o_ext n) S.inwardFwd j)) atTop
          (𝓝 (B_in * scheduleLiftDerivIter A d i_sched.val j
            (if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀)) * B_in⁻¹)) := htr_lim j
      rw [hqp_lift] at h
      exact fun a b => (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h) a)) b
    have hprod := ((((hM_j 0 0).mul (continuous_fst.continuousAt.tendsto.comp hE0_phys)).add
        ((hM_j 0 1).mul (continuous_snd.continuousAt.tendsto.comp hE0_phys))).prodMk_nhds
      (((hM_j 1 0).mul (continuous_fst.continuousAt.tendsto.comp hE0_phys)).add
        ((hM_j 1 1).mul (continuous_snd.continuousAt.tendsto.comp hE0_phys))))
    have hprod' : Tendsto (fun n => matApp (transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
          (S.o_ext n) (inwardDate (S.o_ext n) S.inwardFwd j))
        (Real.exp (h_orb n (S.o_ext n) + x_off n) • e_orb n (S.o_ext n))) atTop
        (𝓝 (matApp (B_in * scheduleLiftDerivIter A d i_sched.val j z_mark * B_in⁻¹) (matApp B_in E_ang))) := hprod
    have hlim_eq : matApp (B_in * scheduleLiftDerivIter A d i_sched.val j z_mark * B_in⁻¹) (matApp B_in E_ang) =
        matApp B_in (matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang) := by
      rw [matApp_mul, matApp_mul, ← matApp_mul B_in⁻¹ B_in, hBL, matApp_one]
    rw [hlim_eq] at hprod'
    refine hprod'.congr' (hcons_ev.mono fun n hc => ?_)
    rw [matApp_smul_vec, transferMat_e_eq hc, smul_smul, ← Real.exp_add]; congr 2; ring
  have hdetM : ∀ m : ℕ, (scheduleLiftDerivIter A d i_sched.val m z_mark).det = 1 := fun m => by
    induction m with
    | zero => simp [scheduleLiftDerivIter]
    | succ m ih => rw [scheduleLiftDerivIter, Matrix.det_mul, scheduleLiftDeriv_det, ih, mul_one]
  have hnorm_pos : ∀ j : ℕ, 0 < norm2 (matApp B_in (matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang)) := fun j => by
    set w := matApp B_in (matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang)
    have hne : w ≠ (0, 0) := fun h0 => by
      have h1 : matApp B_in⁻¹ w = matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang := by
        dsimp [w]; rw [← matApp_mul, hBL, matApp_one]
      have h2 : matApp (scheduleLiftDerivIter A d i_sched.val j z_mark)⁻¹ (matApp B_in⁻¹ w) = E_ang := by
        rw [h1, ← matApp_mul, Matrix.nonsing_inv_mul _ (by rw [hdetM j]; exact isUnit_one), matApp_one]
      rw [h0] at h2; exact hE_ne (by simpa [matApp] using h2.symm)
    unfold norm2 normSq2; exact Real.sqrt_pos.mpr (by
      by_contra hle; push Not at hle
      exact hne (Prod.ext (by nlinarith [sq_nonneg w.1, sq_nonneg w.2]) (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])))
  have hH_lim : ∀ j : ℕ, Tendsto (fun n => h_orb n (inwardDate (S.o_ext n) S.inwardFwd j) + x_off n) atTop (𝓝 (h_lim j)) := fun j => by
    have hn_lim := (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt.tendsto.comp (hvec_lim j)
    have hlog := (Real.continuousAt_log (hnorm_pos j).ne').tendsto.comp hn_lim
    refine hlog.congr' (hcons_ev.mono fun n hc => ?_)
    have he1 : norm2 (e_orb n (inwardDate (S.o_ext n) S.inwardFwd j)) = 1 := (hc.2 _).2.2.2.2.1
    change Real.log (norm2 (Real.exp (h_orb n (inwardDate (S.o_ext n) S.inwardFwd j) + x_off n) •
      e_orb n (inwardDate (S.o_ext n) S.inwardFwd j))) = _
    rw [norm2_smul, he1, mul_one, abs_of_pos (Real.exp_pos _), Real.log_exp]
  have hχ_lim : Tendsto (fun j : ℕ => h_lim j / (j : ℝ)) atTop (𝓝 χ) := by
    have hcoc_eq : ∀ j : ℕ, norm2 (matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang) =
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i_sched, radianLiftProj z_mark) j) E_ang) :=
      fun j => by rw [← (scheduleLiftDerivIter_eq_cocycleProdGen A d i_sched z_mark j).2]
    have hE_pos : 0 < norm2 E_ang := by
      unfold norm2 normSq2; exact Real.sqrt_pos.mpr (by
        by_contra hle; push Not at hle
        exact hE_ne (Prod.ext (by nlinarith [sq_nonneg E_ang.1, sq_nonneg E_ang.2]) (by nlinarith [sq_nonneg E_ang.1, sq_nonneg E_ang.2])))
    have hB_pos : 0 < eucOpNorm B_in := by
      have h1 := norm2_matApp_le_eucOpNorm B_in E_ang
      have h2 := hnorm_pos 0; simp [scheduleLiftDerivIter, matApp_one] at h2; nlinarith
    have hBinv_pos : 0 < eucOpNorm B_in⁻¹ := by
      have h1 := norm2_matApp_le_eucOpNorm B_in⁻¹ (matApp B_in E_ang)
      rw [← matApp_mul, hBL, matApp_one] at h1
      have h2 := hnorm_pos 0; simp [scheduleLiftDerivIter, matApp_one] at h2; nlinarith
    have hlo : Tendsto (fun j : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
        (i_sched, radianLiftProj z_mark) j) E_ang)) / (j : ℝ) - Real.log (eucOpNorm B_in⁻¹) / (j : ℝ)) atTop (𝓝 χ) := by
      have h := hreg.2.2.1.sub ((tendsto_const_nhds (x := Real.log (eucOpNorm B_in⁻¹))).div_atTop tendsto_natCast_atTop_atTop)
      simpa using h
    have hhi : Tendsto (fun j : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
        (i_sched, radianLiftProj z_mark) j) E_ang)) / (j : ℝ) + Real.log (eucOpNorm B_in) / (j : ℝ)) atTop (𝓝 χ) := by
      have h := hreg.2.2.1.add ((tendsto_const_nhds (x := Real.log (eucOpNorm B_in))).div_atTop tendsto_natCast_atTop_atTop)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with j hj
      set v := matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang
      have hv_pos : 0 < norm2 v := by have := norm2_matApp_le_eucOpNorm B_in v; nlinarith [hnorm_pos j]
      have h1 : norm2 v ≤ eucOpNorm B_in⁻¹ * norm2 (matApp B_in v) := by
        have := norm2_matApp_le_eucOpNorm B_in⁻¹ (matApp B_in v); rwa [← matApp_mul, hBL, matApp_one] at this
      have hlog := Real.log_le_log hv_pos h1; rw [Real.log_mul hBinv_pos.ne' (hnorm_pos j).ne'] at hlog
      rw [← hcoc_eq j, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg j)
    · filter_upwards [eventually_gt_atTop 0] with j hj
      set v := matApp (scheduleLiftDerivIter A d i_sched.val j z_mark) E_ang
      have hv_pos : 0 < norm2 v := by have := norm2_matApp_le_eucOpNorm B_in v; nlinarith [hnorm_pos j]
      have hlog := Real.log_le_log (hnorm_pos j) (norm2_matApp_le_eucOpNorm B_in v)
      rw [Real.log_mul hB_pos.ne' hv_pos.ne'] at hlog
      rw [← hcoc_eq j, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg j)
  exact ⟨hE0_phys, hnorm_pos, hH_lim, hχ_lim⟩

private lemma anchor_hend_step {d_plus d_minus h_mult b : ℝ → ℝ} {C C_B : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (hCB : 1 ≤ C_B)
    {ks : ℕ → ℝ} {orb : ℕ → ℤ → Torus} {h_orb : ℕ → ℤ → ℝ} {e_orb : ℕ → ℤ → ℝ × ℝ}
    {x_off : ℕ → ℝ} {o_ext o_other J_peak : ℕ → ℤ} {inwardFwd : Bool}
    (hx_top : Tendsto x_off atTop atTop)
    (hcons_ev : ∀ᶠ n in atTop, IsConsistentSectionOrbit F (ks n) (orb n) (h_orb n) (e_orb n))
    (hord_ev : ∀ᶠ n in atTop,
      (if inwardFwd then o_ext n < J_peak n ∧ J_peak n < o_other n
        else o_other n < J_peak n ∧ J_peak n < o_ext n) ∧
      x_off n ≤ h_orb n (J_peak n) + x_off n ∧
      |h_orb n (o_other n) + x_off n| ≤ C_B ∧
      (∀ t : ℤ, (F.sec (ks n)).stepBound (orb n t) ≤
        C_B * (2 + (min (t - o_ext n).natAbs (t - o_other n).natAbs : ℝ)) ^ C_B) ∧
      (∀ t : ℤ, min (o_ext n) (o_other n) ≤ t → t ≤ max (o_ext n) (o_other n) →
        ((min (t - o_ext n).natAbs (t - o_other n).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
          x_off n + h_orb n t)) :
    ∀ M : ℝ, ∃ K_M : ℕ, ∀ᶠ n in atTop, ∀ k ≤ (J_peak n - o_ext n).natAbs,
      h_orb n (inwardDate (o_ext n) inwardFwd k) + x_off n ≤ M → k ≤ K_M := by
  intro M
  let K_M : ℕ := Nat.ceil ((C_B * (max M 0 + C_B)) ^ (5 / 4 : ℝ)) + 1
  let X_big : ℝ := C_B + (K_M : ℝ) * Real.log (4 * C_B * (2 + (K_M : ℝ)) ^ C_B) + 1
  refine ⟨K_M, ?_⟩
  filter_upwards [hcons_ev, hord_ev, hx_top.eventually (eventually_ge_atTop X_big)] with n hc ho hx k hk hHk
  have hJ_eq : inwardDate (o_ext n) inwardFwd (J_peak n - o_ext n).natAbs = J_peak n := by
    dsimp only [inwardDate]; cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho ⊢ <;> omega
  have hother_far : K_M < (J_peak n - o_other n).natAbs := by
    by_contra hle; push Not at hle
    have hstep_h : ∀ s : ℤ, min (J_peak n) (o_other n) ≤ s → s ≤ max (J_peak n) (o_other n) →
        |h_orb n (s + 1) - h_orb n s| ≤ Real.log (4 * C_B * (2 + (K_M : ℝ)) ^ C_B) := fun s hs1 hs2 => by
      have hsd : (s - o_other n).natAbs ≤ K_M := by omega
      have hm_le : (min (s - o_ext n).natAbs (s - o_other n).natAbs : ℝ) ≤ (K_M : ℝ) := by
        exact_mod_cast le_trans (Nat.min_le_right _ _) hsd
      have hop : eucOpNorm ((F.sec (ks n)).returnDeriv (orb n s)) ≤ 2 * C_B * (2 + (K_M : ℝ)) ^ C_B :=
        (eucOpNorm_returnDeriv_le_two_mul_stepBound hc s).trans (by
          have := ho.2.2.2.1 s
          have hpow := Real.rpow_le_rpow (by positivity)
            (by linarith : 2 + (min (s - o_ext n).natAbs (s - o_other n).natAbs : ℝ) ≤ 2 + (K_M : ℝ)) (by linarith : (0 : ℝ) ≤ C_B)
          nlinarith)
      have hdet1 : ((F.sec (ks n)).returnDeriv (orb n s)).det = 1 := (hc.2 s).2.2.2.1
      have he1 : norm2 (e_orb n s) = 1 := (hc.2 s).2.2.2.2.1
      have he2 : norm2 (e_orb n (s + 1)) = 1 := (hc.2 (s + 1)).2.2.2.2.1
      have hfw : Real.exp (h_orb n (s + 1) - h_orb n s) ≤ 4 * C_B * (2 + (K_M : ℝ)) ^ C_B := by
        have h1 := norm2_matApp_le_eucOpNorm ((F.sec (ks n)).returnDeriv (orb n s)) (e_orb n s)
        rw [(hc.2 s).2.2.2.2.2.1, norm2_smul, he1, he2, mul_one, mul_one, abs_of_pos (Real.exp_pos _)] at h1
        linarith [h1.trans hop, show 0 ≤ C_B * (2 + (K_M : ℝ)) ^ C_B by positivity]
      have hbw : Real.exp (h_orb n s - h_orb n (s + 1)) ≤ 4 * C_B * (2 + (K_M : ℝ)) ^ C_B := by
        have h1 := norm2_matApp_le_eucOpNorm ((F.sec (ks n)).returnDeriv (orb n s))⁻¹ (e_orb n (s + 1))
        rw [he2, mul_one] at h1
        have hinv_le : eucOpNorm ((F.sec (ks n)).returnDeriv (orb n s))⁻¹ ≤ 2 * eucOpNorm ((F.sec (ks n)).returnDeriv (orb n s)) :=
          (eucOpNorm_det_one_inv_le _ hdet1).trans (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (eucOpNorm_nonneg _))
        have h2 := congrArg (matApp ((F.sec (ks n)).returnDeriv (orb n s))⁻¹) (hc.2 s).2.2.2.2.2.1
        rw [← matApp_mul, Matrix.nonsing_inv_mul _ (by rw [hdet1]; exact isUnit_one), matApp_one, matApp_smul_vec] at h2
        have h3 := congrArg (fun x => Real.exp (h_orb n s - h_orb n (s + 1)) * x) (congrArg norm2 h2)
        rw [he1, norm2_smul, abs_of_pos (Real.exp_pos _), mul_one, ← mul_assoc, ← Real.exp_add,
          show h_orb n s - h_orb n (s + 1) + (h_orb n (s + 1) - h_orb n s) = 0 by ring, Real.exp_zero, one_mul] at h3
        rw [h3]; linarith [h1.trans hinv_le]
      have hlog1 := Real.log_le_log (Real.exp_pos _) hfw; rw [Real.log_exp] at hlog1
      have hlog2 := Real.log_le_log (Real.exp_pos _) hbw; rw [Real.log_exp] at hlog2
      exact abs_le.mpr ⟨by linarith, hlog1⟩
    set a := min (J_peak n) (o_other n); set b := max (J_peak n) (o_other n)
    have hstep_b : ∀ d : ℕ, a + (d : ℤ) ≤ b →
        |h_orb n (a + (d : ℤ)) - h_orb n a| ≤ (d : ℝ) * Real.log (4 * C_B * (2 + (K_M : ℝ)) ^ C_B) := fun d => by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega); have h2 := hstep_h (a + (d : ℤ)) (by omega) (by omega)
        rw [show a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 by push_cast; ring]
        have htri := abs_add_le (h_orb n ((a + (d : ℤ)) + 1) - h_orb n (a + (d : ℤ))) (h_orb n (a + (d : ℤ)) - h_orb n a)
        simp only [sub_add_sub_cancel] at htri; push_cast; linarith
    have hab_d : a + ((J_peak n - o_other n).natAbs : ℤ) = b := by dsimp [a, b]; omega
    have hbd := hstep_b (J_peak n - o_other n).natAbs hab_d.le; rw [hab_d] at hbd
    have hdiff_tot : |h_orb n (J_peak n) - h_orb n (o_other n)| ≤
        ((J_peak n - o_other n).natAbs : ℝ) * Real.log (4 * C_B * (2 + (K_M : ℝ)) ^ C_B) := by
      by_cases hcmp : J_peak n ≤ o_other n
      · have ha : a = J_peak n := min_eq_left hcmp; have hb : b = o_other n := max_eq_right hcmp
        rwa [ha, hb, abs_sub_comm] at hbd
      · push Not at hcmp
        have ha : a = o_other n := min_eq_right hcmp.le; have hb : b = J_peak n := max_eq_left hcmp.le
        rwa [ha, hb] at hbd
    have hlog_nn : 0 ≤ Real.log (4 * C_B * (2 + (K_M : ℝ)) ^ C_B) :=
      Real.log_nonneg (by
        have hKM_nn : (0 : ℝ) ≤ (K_M : ℝ) := Nat.cast_nonneg K_M
        have h1 : (1 : ℝ) ≤ (2 + (K_M : ℝ)) ^ C_B := Real.one_le_rpow (by linarith) (by linarith)
        nlinarith)
    have hkle_r : ((J_peak n - o_other n).natAbs : ℝ) ≤ (K_M : ℝ) := by exact_mod_cast hle
    have h1 : h_orb n (J_peak n) - h_orb n (o_other n) ≤ (K_M : ℝ) * Real.log (4 * C_B * (2 + (K_M : ℝ)) ^ C_B) :=
      (le_abs_self _).trans (hdiff_tot.trans (mul_le_mul_of_nonneg_right hkle_r hlog_nn))
    have h2 : h_orb n (o_other n) + x_off n ≤ C_B := (le_abs_self _).trans ho.2.2.1
    dsimp [X_big] at hx; linarith [ho.2.1]
  set t := inwardDate (o_ext n) inwardFwd k
  have ht_oo : min (o_ext n) (o_other n) ≤ t ∧ t ≤ max (o_ext n) (o_other n) := by
    dsimp only [t, inwardDate] at hJ_eq ⊢
    cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho hJ_eq ⊢ <;> omega
  have ht_ext : (t - o_ext n).natAbs = k := by
    dsimp only [t, inwardDate]; cases inwardFwd <;> simp
  have ht_oth : K_M < (t - o_other n).natAbs := by
    dsimp only [t, inwardDate] at hJ_eq ⊢
    cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho hJ_eq ⊢ <;> omega
  have hend_t := ho.2.2.2.2 t ht_oo.1 ht_oo.2
  have hm_le : ((min k (t - o_other n).natAbs : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (max M 0 + C_B) := by
    have h1 : ((min k (t - o_other n).natAbs : ℕ) : ℝ) ^ (4 / 5 : ℝ) / C_B - C_B ≤ M := by
      rw [Nat.cast_min, ← ht_ext]; linarith
    have h2 : ((min k (t - o_other n).natAbs : ℕ) : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ max M 0 + C_B := by
      linarith [le_max_left M 0]
    have h3 := (div_le_iff₀ (show (0 : ℝ) < C_B by linarith)).mp h2
    linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hm_le (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have hmin_le : min k (t - o_other n).natAbs ≤ K_M := by
    have h1 : ((min k (t - o_other n).natAbs : ℕ) : ℝ) ≤ (Nat.ceil ((C_B * (max M 0 + C_B)) ^ (5 / 4 : ℝ)) : ℝ) :=
      hpow.trans (Nat.le_ceil _)
    have h2 : min k (t - o_other n).natAbs ≤ Nat.ceil ((C_B * (max M 0 + C_B)) ^ (5 / 4 : ℝ)) := by exact_mod_cast h1
    dsimp [K_M]; omega
  omega

/-- Unified `ExteriorArmSeq F` constructor for any converging anchor arm (used identically for
every row anchor `(i + 1, 0)` and every column anchor `(0, j + 1)`). -/
lemma mkAnchorExteriorArmSeq {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hR23 : RegularProfilesProp) (hDp_pos : 0 < D_plus)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {lam C_B : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hCB : 1 ≤ C_B)
    {W_const : ℝ} (hW : 1 ≤ W_const)
    {inwardFwd : Bool} {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (hs₀_le : |s₀| ≤ C)
    {W : LabeledCrossing (D_minus / D_plus)} {sh₀ : Bool} {χ : ℝ}
    (hW_sched : W.label.schedule = if 0 < s₀ then .constant else .alternating (D_minus / D_plus))
    (hW_scale : W.label.scale =
      2 * Real.pi * (if 0 < s₀ then sheetD D_plus D_minus (if inwardFwd then sh₀ else if 0 < s₀ then sh₀ else !sh₀) else D_plus) / |s₀|)
    (hW_idx : W.point.1.val = (if 0 < s₀ then 0 else if (if inwardFwd then sh₀ else if 0 < s₀ then sh₀ else !sh₀) then 0 else 1))
    (hW_mul : W.label.multiplier = (inwardFrame s₀ inwardFwd).det)
    (hW_reg : IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ)
    {orb : ℕ → ℤ → Torus} {h_orb : ℕ → ℤ → ℝ} {e_orb : ℕ → ℤ → ℝ × ℝ}
    {x_off : ℕ → ℝ} {o_ext o_other J_peak : ℕ → ℤ} {v_J : ℕ → ℝ × ℝ}
    (hx_top : Tendsto x_off atTop atTop)
    (hsh_ev : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (orb n (o_ext n)) = sh₀)
    (hs_lim : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (orb n (o_ext n))) atTop (𝓝 s₀))
    (hpt_lim : Tendsto (fun n =>
      let z := orb n (o_ext n); let s := (F.sec (ks n)).action (h_mult (ks n)) z
      let qr := 2 * Real.pi * (F.phaseLift (ks n) z + if s < 0 then (1 / 2 : ℝ) else 0)
      let pr := qr - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet z) ((F.sec (ks n)).energy z)
      if inwardFwd then ((qr : RadianCircle), (pr : RadianCircle))
      else (-(pr : RadianCircle), -(qr : RadianCircle))) atTop (𝓝 W.point.2))
    (hE_lim : Tendsto (fun n =>
      let z := orb n (o_ext n); let s := (F.sec (ks n)).action (h_mult (ks n)) z
      Real.exp (h_orb n (o_ext n) + x_off n) • matApp (inwardFrame s inwardFwd)⁻¹ (e_orb n (o_ext n)))
      atTop (𝓝 W.E))
    (hcons_ev : ∀ᶠ n in atTop, IsConsistentSectionOrbit F (ks n) (orb n) (h_orb n) (e_orb n))
    (hord_ev : ∀ᶠ n in atTop,
      (if inwardFwd then o_ext n < J_peak n ∧ J_peak n < o_other n
        else o_other n < J_peak n ∧ J_peak n < o_ext n) ∧
      x_off n ≤ h_orb n (J_peak n) + x_off n ∧
      |h_orb n (o_ext n) + x_off n| ≤ C_B ∧ |h_orb n (o_other n) + x_off n| ≤ C_B ∧
      norm2 (v_J n) = 1 ∧ 1 / Real.sqrt 2 ≤ det2 (e_orb n (J_peak n)) (v_J n) ∧
      (∀ s : ℤ, min (J_peak n) (o_ext n) ≤ s → s ≤ max (J_peak n) (o_ext n) →
        h_orb n (o_ext n) ≤ h_orb n s) ∧
      (∀ t : ℤ, (F.sec (ks n)).stepBound (orb n t) ≤
        C_B * (2 + (min (t - o_ext n).natAbs (t - o_other n).natAbs : ℝ)) ^ C_B) ∧
      (∀ t : ℤ, min (J_peak n) (o_ext n) ≤ t → t ≤ max (J_peak n) (o_ext n) →
        ∀ s : ℤ, min (J_peak n) t ≤ s → s ≤ max (J_peak n) t →
          x_off n + h_orb n t ≤ lam * (x_off n + h_orb n s) + C_B) ∧
      (∀ t : ℤ, min (o_ext n) (o_other n) ≤ t → t ≤ max (o_ext n) (o_other n) →
        ((min (t - o_ext n).natAbs (t - o_other n).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
          x_off n + h_orb n t) ∧
      HasScaleTransferDisks F (ks n) (orb n) (o_ext n) W_const C_B ∧
      HasScaleTransferDisks F (ks n) (orb n) (o_other n) W_const C_B) :
    ∃ EA : ExteriorArmSeq F,
      EA.S.D_plus = D_plus ∧ EA.S.D_minus = D_minus ∧ EA.S.ks = ks ∧
      EA.S.orb = orb ∧ EA.S.o_ext = o_ext ∧ EA.S.inwardFwd = inwardFwd ∧
      EA.S.s₀ = s₀ ∧ EA.A = W.label.scale ∧ EA.d = W.label.schedule ∧
      EA.i_sched.val = W.point.1.val ∧ EA.E_ang = W.E ∧ EA.Y_ang = W.Y ∧
      (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)) =
        canonicalRadianLift W.point.2 ∧
      EA.H = (fun n t => h_orb n t + x_off n) ∧
      EA.armLen = (fun n => (J_peak n - o_ext n).natAbs) ∧
      EA.v_J = v_J ∧ EA.d_J = (fun n => det2 (e_orb n (J_peak n)) (v_J n)) ∧
      EA.κ = (2 - lam) / 1000 := by
  set z_mark := canonicalRadianLift W.point.2
  set qp₀ : ℝ × ℝ := if inwardFwd then z_mark else matApp reversalFrame z_mark
  have hqp_lift : (if inwardFwd then qp₀ else matApp reversalFrame qp₀) = z_mark := by
    cases inwardFwd <;> simp [qp₀, ← matApp_mul, reversalFrame_mul_self, matApp_one]
  have hq0_lim : Tendsto (fun n =>
      let z := orb n (o_ext n); let s := (F.sec (ks n)).action (h_mult (ks n)) z
      ((2 * Real.pi * (F.phaseLift (ks n) z + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
      atTop (𝓝 (qp₀.1 : RadianCircle)) := by
    cases hfwd : inwardFwd
    · have h2 := (continuous_snd.continuousAt.tendsto.comp hpt_lim).neg
      have hneg_qp : -(W.point.2.2 : RadianCircle) = (qp₀.1 : RadianCircle) := by
        have hp := congrArg Prod.snd (radianLiftProj_canonicalRadianLift W.point.2)
        simp only [qp₀, hfwd, Bool.false_eq_true, ↓reduceIte, matApp, reversalFrame,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, neg_one_mul, zero_add, QuotientAddGroup.mk_neg, z_mark]
        exact congrArg Neg.neg hp.symm
      rw [hneg_qp] at h2; exact h2.congr fun n => by simp [hfwd]
    · have h1 := continuous_fst.continuousAt.tendsto.comp hpt_lim
      have hpos_qp : W.point.2.1 = (qp₀.1 : RadianCircle) := by
        simp only [qp₀, hfwd, ↓reduceIte, z_mark]
        exact (congrArg Prod.fst (radianLiftProj_canonicalRadianLift W.point.2)).symm
      rw [hpos_qp] at h1; exact h1.congr fun n => by simp [hfwd]
  have hp0_lim : Tendsto (fun n =>
      let z := orb n (o_ext n); let s := (F.sec (ks n)).action (h_mult (ks n)) z
      let qr := 2 * Real.pi * (F.phaseLift (ks n) z + if s < 0 then (1 / 2 : ℝ) else 0)
      ((qr - 2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet z) ((F.sec (ks n)).energy z) : ℝ) : RadianCircle))
      atTop (𝓝 (qp₀.2 : RadianCircle)) := by
    cases hfwd : inwardFwd
    · have h1 := (continuous_fst.continuousAt.tendsto.comp hpt_lim).neg
      have hneg_qp : -(W.point.2.1 : RadianCircle) = (qp₀.2 : RadianCircle) := by
        have hp := congrArg Prod.fst (radianLiftProj_canonicalRadianLift W.point.2)
        simp only [qp₀, hfwd, Bool.false_eq_true, ↓reduceIte, matApp, reversalFrame,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          neg_one_mul, zero_mul, add_zero, QuotientAddGroup.mk_neg, z_mark]
        exact congrArg Neg.neg hp.symm
      rw [hneg_qp] at h1; exact h1.congr fun n => by simp [hfwd]
    · have h2 := continuous_snd.continuousAt.tendsto.comp hpt_lim
      have hpos_qp : W.point.2.2 = (qp₀.2 : RadianCircle) := by
        simp only [qp₀, hfwd, ↓reduceIte, z_mark]
        exact (congrArg Prod.snd (radianLiftProj_canonicalRadianLift W.point.2)).symm
      rw [hpos_qp] at h2; exact h2.congr fun n => by simp [hfwd]
  have hks_nhds : Tendsto ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_lim (Eventually.of_forall hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  let S_ext : ConvergingExteriorSeq F :=
    { D_plus := D_plus, D_minus := D_minus, ks := ks, hks_pos := hks_pos, hks_lim := hks_lim,
      hh_lim := hh_lim, hDp := hDp, hDm := hDm, orb := orb, o_ext := o_ext, inwardFwd := inwardFwd,
      s₀ := s₀, q₀ := qp₀.1, p₀ := qp₀.2, i₀ := sh₀, hs₀ := hs₀, hs₀_le := hs₀_le,
      horb_good := hcons_ev.mono fun _ hc t => (hc.2 t).1,
      horb_step := (hcons_ev.and (hks_nhds.eventually hgerms)).mono fun n ⟨hc, hg⟩ t =>
        ⟨(hc.2 t).2.2.1, by
          rw [(hc.2 t).2.2.1]; exact (hg.2.2.2.2.2 (orb n t) (hc.2 t).1).2.2.1.symm⟩,
      hsh0 := hsh_ev, hs0 := hs_lim, hq0 := hq0_lim, hp0 := hp0_lim }
  have hBdet_ne : (inwardFrame s₀ inwardFwd).det ≠ 0 := inwardFrame_det_ne_zero hs₀ inwardFwd
  have hbr_in : (inwardFrame s₀ inwardFwd).det * det2 W.E W.Y = 1 := by rw [← hW_mul]; exact W.bracket_one
  have hreg_lift : IsScheduleRegular W.label.scale W.label.schedule
      (W.point.1, radianLiftProj z_mark) W.E W.Y χ := by rwa [radianLiftProj_canonicalRadianLift]
  obtain ⟨⟨C_canon, hC_sum, _⟩, hC_uniq, _, _⟩ :=
    (hR23.1 W.label.schedule W.label.scale (inwardFrame s₀ inwardFwd) W.label.scale_pos hBdet_ne).1
      (W.point.1, radianLiftProj z_mark) z_mark W.E W.Y χ rfl hreg_lift hbr_in
  have hK_match := anchor_K_match hDp_pos hs₀ inwardFwd sh₀ qp₀ hW_sched hW_scale hW_idx
  obtain ⟨hE0_phys, hnorm_pos, hH_lim, hχ_lim⟩ :=
    anchor_height_and_lyap_lim S_ext hqp_lift hK_match hbr_in hreg_lift hcons_ev hE_lim
  obtain ⟨C_tr, C_adj, M_arm_cut, hCtr1, hCadj1, hMarm2, hdeep_arm⟩ :=
    deep_arm_motion (C_s := 2 * C_B) (C_e := C_B) (K_end := 1) (C_sh := 2 * C_B)
      (lam := lam) (W_const := W_const) (m_disk_cut := C_B)
      (by linarith) hCB le_rfl (by linarith) hlam1 hlam2 hW
  obtain ⟨C_tr0, _, hT_unif⟩ := transferMat_height_bound (C_s := 2 * C_B) (C_e := C_B) (K_end := 1)
    (by linarith) hCB le_rfl
  obtain ⟨M_half, _, hhalf⟩ := exists_half_log_cutoff (C_adj := C_adj) (by linarith)
  set C_tr_all := max C_tr C_tr0; have hCtr_all1 : 1 ≤ C_tr_all := le_trans hCtr1 (le_max_left _ _)
  set M_cut_all := max M_arm_cut M_half; have hMcut_all2 : 2 ≤ M_cut_all := le_trans hMarm2 (le_max_left _ _)
  let H_n : ℕ → ℤ → ℝ := fun n t => h_orb n t + x_off n
  let armLen_n : ℕ → ℕ := fun n => (J_peak n - o_ext n).natAbs
  let d_J_n : ℕ → ℝ := fun n => det2 (e_orb n (J_peak n)) (v_J n)
  let h_lim : ℕ → ℝ := fun j =>
    Real.log (norm2 (matApp (inwardFrame s₀ inwardFwd)
      (matApp (scheduleLiftDerivIter W.label.scale W.label.schedule W.point.1.val j z_mark) W.E)))
  have hJ_eq : ∀ᶠ n in atTop, inwardDate (o_ext n) inwardFwd (armLen_n n) = J_peak n :=
    hord_ev.mono fun n ho => by
      dsimp only [inwardDate, armLen_n]
      cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho ⊢ <;> omega
  have harmLen_top : Tendsto armLen_n atTop atTop := by
    rw [Filter.tendsto_atTop]; intro K
    let M_K : ℝ := (Finset.range (K + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos K)⟩ h_lim + 2
    have hK_ev : ∀ᶠ n in atTop, ∀ j < K + 1, H_n n (inwardDate (o_ext n) inwardFwd j) < M_K := by
      have hsub : ∀ m ≤ K + 1, ∀ᶠ n in atTop, ∀ j < m, H_n n (inwardDate (o_ext n) inwardFwd j) < M_K := fun m => by
        induction m with
        | zero => exact fun _ => Eventually.of_forall fun _ _ h => absurd h (Nat.not_lt_zero _)
        | succ m ih =>
          refine fun hm => (((hH_lim m).eventually (Iio_mem_nhds (a := M_K) (by
            have hle := Finset.le_sup' h_lim (Finset.mem_range.mpr hm)
            dsimp only [M_K, h_lim, S_ext] at hle ⊢; linarith))).and
            (ih (Nat.le_of_succ_le hm))).mono fun n hn j hj => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exact hn.2 j hlt; exact hn.1
      exact hsub (K + 1) le_rfl
    filter_upwards [hord_ev, hJ_eq, hK_ev, hx_top.eventually (eventually_ge_atTop M_K)] with n ho hJ hK hx
    by_contra hlt; push Not at hlt
    have h1 := hK (armLen_n n) (by omega)
    rw [hJ] at h1; dsimp [H_n] at h1; linarith [ho.2.1]
  have hT_arm_ev : ∀ᶠ n in atTop, ∀ (j₁ j₂ : ℕ) (m : ℝ), j₁ ≤ j₂ → j₂ ≤ armLen_n n →
      (∀ k, j₁ ≤ k → k ≤ j₂ → m ≤ H_n n (inwardDate (o_ext n) inwardFwd k)) →
      ∀ a b : ℕ, j₁ ≤ a → a ≤ j₂ → j₁ ≤ b → b ≤ j₂ →
        eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb n)
          (inwardDate (o_ext n) inwardFwd a) (inwardDate (o_ext n) inwardFwd b)) ≤
          C_tr_all * (2 + |m|) ^ C_tr_all *
            Real.exp (H_n n (inwardDate (o_ext n) inwardFwd a) +
              H_n n (inwardDate (o_ext n) inwardFwd b) - 2 * m) := by
    filter_upwards [hcons_ev, hord_ev, hJ_eq] with n hc ho hJ j₁ j₂ m hj12 hj2 hm a b ha1 ha2 hb1 hb2
    set t₁ := min (inwardDate (o_ext n) inwardFwd j₁) (inwardDate (o_ext n) inwardFwd j₂)
    set t₂ := max (inwardDate (o_ext n) inwardFwd j₁) (inwardDate (o_ext n) inwardFwd j₂)
    have hmem_k : ∀ t ∈ Set.Icc t₁ t₂, ∃ k, j₁ ≤ k ∧ k ≤ j₂ ∧ t = inwardDate (o_ext n) inwardFwd k := fun t ht => by
      simp only [Set.mem_Icc] at ht
      dsimp only [t₁, t₂, inwardDate] at ht ⊢
      cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      · rw [min_eq_right (by omega : o_ext n - (j₂ : ℤ) ≤ o_ext n - (j₁ : ℤ)),
          max_eq_left (by omega : o_ext n - (j₂ : ℤ) ≤ o_ext n - (j₁ : ℤ))] at ht
        exact ⟨(o_ext n - t).toNat, by omega, by omega, by omega⟩
      · rw [min_eq_left (by omega : o_ext n + (j₁ : ℤ) ≤ o_ext n + (j₂ : ℤ)),
          max_eq_right (by omega : o_ext n + (j₁ : ℤ) ≤ o_ext n + (j₂ : ℤ))] at ht
        exact ⟨(t - o_ext n).toNat, by omega, by omega, by omega⟩
    have hsub_oo : ∀ t ∈ Set.Icc t₁ t₂, min (o_ext n) (o_other n) ≤ t ∧ t ≤ max (o_ext n) (o_other n) := fun t ht => by
      obtain ⟨k, _, hk2, rfl⟩ := hmem_k t ht
      dsimp only [inwardDate] at hJ ⊢
      cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho hJ ⊢ <;> omega
    have hT0 := hT_unif (F.sec (ks n)).returnDeriv (orb n) (H_n n) (e_orb n) (o_ext n) (o_other n) t₁ t₂ m min_le_max
      (fun t _ => ⟨(hc.2 t).2.2.2.1, (hc.2 t).2.2.2.2.1, by
        have h1 := (hc.2 t).2.2.2.2.2.1
        rwa [show h_orb n (t + 1) - h_orb n t = H_n n (t + 1) - H_n n t by dsimp [H_n]; ring] at h1⟩)
      (fun t _ => (eucOpNorm_returnDeriv_le_two_mul_stepBound hc t).trans (by
        have hs := ho.2.2.2.2.2.2.2.1 t
        have hm_nn : (0 : ℝ) ≤ min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ) :=
          le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hpow : (2 + min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ)) ^ C_B ≤
            (2 + min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ)) ^ (2 * C_B) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc 2 * (F.sec (ks n)).stepBound (orb n t)
            ≤ (2 * C_B) * (2 + min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ)) ^ C_B := by linarith
          _ ≤ (2 * C_B) * (2 + min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ)) ^ (2 * C_B) :=
              mul_le_mul_of_nonneg_left hpow (by linarith)))
      (fun t ht => by have h1 := ho.2.2.2.2.2.2.2.2.2.1 t (hsub_oo t ht).1 (hsub_oo t ht).2; dsimp only [H_n]; linarith)
      (fun t ht => by obtain ⟨k, hk1, hk2, rfl⟩ := hmem_k t ht; exact hm k hk1 hk2)
      (inwardDate (o_ext n) inwardFwd a) (by
        dsimp only [t₁, t₂, inwardDate]; cases inwardFwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          constructor <;> [exact le_trans (min_le_right _ _) (by omega); exact le_trans (by omega) (le_max_left _ _);
            exact le_trans (min_le_left _ _) (by omega); exact le_trans (by omega) (le_max_right _ _)])
      (inwardDate (o_ext n) inwardFwd b) (by
        dsimp only [t₁, t₂, inwardDate]; cases inwardFwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          constructor <;> [exact le_trans (min_le_right _ _) (by omega); exact le_trans (by omega) (le_max_left _ _);
            exact le_trans (min_le_left _ _) (by omega); exact le_trans (by omega) (le_max_right _ _)])
    have hCtr_le : C_tr0 ≤ C_tr_all := le_max_right _ _
    refine hT0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hCtr_le (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg m]) hCtr_le)
        (Real.rpow_nonneg (by positivity) _) (by linarith)) (Real.exp_pos _).le)
  have hend := anchor_hend_step hCB hx_top hcons_ev
    (hord_ev.mono fun n ho => ⟨ho.1, ho.2.1, ho.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.1⟩)
  have hdet_V0 : Tendsto (fun n =>
      det2 (matApp (inwardFrame s₀ inwardFwd) W.E)
        (centralVel (F.sec (ks n)).returnDeriv (orb n) (H_n n)
          (inwardDate (o_ext n) inwardFwd (armLen_n n)) (v_J n) (d_J_n n) (o_ext n))) atTop (𝓝 1) := by
    set B_v := Real.sqrt 2 * C_tr_all * (2 + C_B) ^ C_tr_all * Real.exp (2 * C_B)
    have hBv_pos : 0 < B_v := by dsimp [B_v]; positivity
    have hV0_bd : ∀ᶠ n in atTop,
        norm2 (centralVel (F.sec (ks n)).returnDeriv (orb n) (H_n n)
          (inwardDate (o_ext n) inwardFwd (armLen_n n)) (v_J n) (d_J_n n) (o_ext n)) ≤ B_v := by
      filter_upwards [hord_ev, hJ_eq, hT_arm_ev] with n ho hJ hT
      have hT_o := hT 0 (armLen_n n) (H_n n (o_ext n)) (Nat.zero_le _) le_rfl
        (fun k _ hk => by
          have hk_in : min (J_peak n) (o_ext n) ≤ inwardDate (o_ext n) inwardFwd k ∧
              inwardDate (o_ext n) inwardFwd k ≤ max (J_peak n) (o_ext n) := by
            dsimp only [inwardDate] at hJ ⊢
            cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho hJ ⊢ <;> omega
          dsimp [H_n]; linarith [ho.2.2.2.2.2.2.1 _ hk_in.1 hk_in.2])
        (armLen_n n) 0 (Nat.zero_le _) le_rfl (Nat.zero_le _) (Nat.zero_le _)
      simp only [inwardDate_zero, hJ] at hT_o
      dsimp only [centralVel]; rw [hJ, matApp_smul_vec, norm2_smul]
      have hd_pos : 0 < d_J_n n := lt_of_lt_of_le (by positivity) ho.2.2.2.2.2.1
      have hd_inv : (d_J_n n)⁻¹ ≤ Real.sqrt 2 := by
        rw [inv_le_comm₀ hd_pos (Real.sqrt_pos.mpr (by norm_num))]
        simpa [one_div] using ho.2.2.2.2.2.1
      have h1 := norm2_matApp_le_eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb n) (J_peak n) (o_ext n)) (v_J n)
      rw [ho.2.2.2.2.1, mul_one] at h1
      have hneg : -H_n n (o_ext n) ≤ C_B := by linarith [neg_abs_le (H_n n (o_ext n)), ho.2.2.1]
      have hpow : (2 + |H_n n (o_ext n)|) ^ C_tr_all ≤ (2 + C_B) ^ C_tr_all :=
        Real.rpow_le_rpow (by positivity) (by linarith [ho.2.2.1]) (by linarith)
      rw [abs_of_nonneg (by positivity)]
      calc Real.exp (-H_n n (J_peak n)) / d_J_n n * norm2 (matApp (transferMat (F.sec (ks n)).returnDeriv (orb n) (J_peak n) (o_ext n)) (v_J n))
          ≤ (Real.exp (-H_n n (J_peak n)) * Real.sqrt 2) *
              (C_tr_all * (2 + |H_n n (o_ext n)|) ^ C_tr_all * Real.exp (H_n n (J_peak n) + H_n n (o_ext n) - 2 * H_n n (o_ext n))) :=
            mul_le_mul (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hd_inv (Real.exp_pos _).le)
              (h1.trans hT_o) (Real.sqrt_nonneg _) (by positivity)
        _ = Real.sqrt 2 * C_tr_all * (2 + |H_n n (o_ext n)|) ^ C_tr_all * Real.exp (-H_n n (o_ext n)) := by
            rw [show Real.exp (-H_n n (J_peak n)) * Real.sqrt 2 *
                (C_tr_all * (2 + |H_n n (o_ext n)|) ^ C_tr_all * Real.exp (H_n n (J_peak n) + H_n n (o_ext n) - 2 * H_n n (o_ext n))) =
              Real.sqrt 2 * C_tr_all * (2 + |H_n n (o_ext n)|) ^ C_tr_all *
                (Real.exp (-H_n n (J_peak n)) * Real.exp (H_n n (J_peak n) + H_n n (o_ext n) - 2 * H_n n (o_ext n))) by ring,
              ← Real.exp_add]; congr 2; ring
        _ ≤ B_v := mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    have hdiff0 : Tendsto (fun n => norm2 (matApp (inwardFrame s₀ inwardFwd) W.E - Real.exp (H_n n (o_ext n)) • e_orb n (o_ext n))) atTop (𝓝 0) := by
      have hs := (tendsto_const_nhds (x := matApp (inwardFrame s₀ inwardFwd) W.E)).sub hE0_phys; rw [sub_self] at hs
      have h1 := (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt.tendsto.comp hs
      have h2 : (((fun x : ℝ => Real.sqrt x) ∘ (Prod.fst ^ 2 + Prod.snd ^ 2)) (0 : ℝ × ℝ)) = 0 := by simp
      rw [h2] at h1; exact h1.congr fun _ => rfl
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hcons_ev, hord_ev, hJ_eq, hV0_bd, hdiff0.eventually (Iio_mem_nhds (div_pos hε hBv_pos))] with
      n hc ho hJ hVb hdn
    rw [Real.dist_eq]
    have hdet1 : det2 (Real.exp (H_n n (o_ext n)) • e_orb n (o_ext n))
        (centralVel (F.sec (ks n)).returnDeriv (orb n) (H_n n) (J_peak n) (v_J n) (d_J_n n) (o_ext n)) = 1 := by
      have hdetM := transferMat_det (fun t => (hc.2 t).2.2.2.1) (J_peak n) (o_ext n)
      have he_eq : Real.exp (H_n n (o_ext n)) • e_orb n (o_ext n) =
          matApp (transferMat (F.sec (ks n)).returnDeriv (orb n) (J_peak n) (o_ext n))
            (Real.exp (H_n n (J_peak n)) • e_orb n (J_peak n)) := by
        rw [matApp_smul_vec, transferMat_e_eq hc, smul_smul, ← Real.exp_add]; congr 2; dsimp [H_n]; ring
      dsimp only [centralVel]; rw [he_eq]
      have hdm : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) u w, det2 (matApp M u) (matApp M w) = M.det * det2 u w :=
        fun M u w => by unfold det2 matApp; simp [Matrix.det_fin_two]; ring
      rw [hdm, hdetM, one_mul]
      have hd_ne : d_J_n n ≠ 0 := (lt_of_lt_of_le (by positivity) ho.2.2.2.2.2.1).ne'
      have hcalc : det2 (Real.exp (H_n n (J_peak n)) • e_orb n (J_peak n))
            ((Real.exp (-H_n n (J_peak n)) / d_J_n n) • v_J n) =
          (Real.exp (H_n n (J_peak n)) * Real.exp (-H_n n (J_peak n))) * (d_J_n n / d_J_n n) := by
        dsimp only [d_J_n]; unfold det2; simp; ring
      rw [hcalc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, div_self hd_ne, mul_one]
    rw [hJ, ← hdet1]
    have hsub_det : det2 (matApp (inwardFrame s₀ inwardFwd) W.E) (centralVel (F.sec (ks n)).returnDeriv (orb n) (H_n n) (J_peak n) (v_J n) (d_J_n n) (o_ext n)) -
        det2 (Real.exp (H_n n (o_ext n)) • e_orb n (o_ext n)) (centralVel (F.sec (ks n)).returnDeriv (orb n) (H_n n) (J_peak n) (v_J n) (d_J_n n) (o_ext n)) =
        det2 (matApp (inwardFrame s₀ inwardFwd) W.E - Real.exp (H_n n (o_ext n)) • e_orb n (o_ext n))
          (centralVel (F.sec (ks n)).returnDeriv (orb n) (H_n n) (J_peak n) (v_J n) (d_J_n n) (o_ext n)) := by
      unfold det2; simp; ring
    rw [hsub_det]
    have habs_det : ∀ u w : ℝ × ℝ, |det2 u w| ≤ norm2 u * norm2 w := fun u w => by
      unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by unfold det2; nlinarith [sq_nonneg (u.1 * w.1 + u.2 * w.2)])
    rw [hJ] at hVb
    calc |det2 _ _| ≤ norm2 (matApp (inwardFrame s₀ inwardFwd) W.E - Real.exp (H_n n (o_ext n)) • e_orb n (o_ext n)) * B_v :=
          (habs_det _ _).trans (mul_le_mul_of_nonneg_left hVb (Real.sqrt_nonneg _))
      _ < (ε / B_v) * B_v := mul_lt_mul_of_pos_right hdn hBv_pos
      _ = ε := div_mul_cancel₀ ε hBv_pos.ne'
  have harm_motion : ∀ M_cut ≥ M_cut_all, ∀ᶠ n in atTop,
      Nonempty (DeepArmMotionOutput F (ks n) (orb n) (H_n n)
        (inwardDate (o_ext n) inwardFwd (armLen_n n)) inwardFwd (armLen_n n) 0
        (v_J n) (d_J_n n) ((2 - lam) / 1000) C_tr_all C_adj M_cut) := by
    intro M_cut hMcut
    filter_upwards [hcons_ev, hord_ev, hJ_eq, hx_top.eventually (eventually_ge_atTop M_cut)] with n hc ho hJ hx
    rw [hJ]
    have hdate_eq : ∀ j ≤ armLen_n n,
        (if inwardFwd then J_peak n - (j : ℤ) else J_peak n + (j : ℤ)) =
          inwardDate (o_ext n) inwardFwd (armLen_n n - j) := fun j hj => by
      rw [← hJ]; exact inwardDate_from_peak (o_ext n) inwardFwd hj
    have hdate_end : (if inwardFwd then J_peak n - (armLen_n n : ℤ) else J_peak n + (armLen_n n : ℤ)) = o_ext n := by
      rw [hdate_eq (armLen_n n) le_rfl, Nat.sub_self, inwardDate_zero]
    obtain ⟨out⟩ := hdeep_arm F (ks n) (orb n) (H_n n) (e_orb n) (o_ext n) (o_other n) (J_peak n)
      inwardFwd (armLen_n n) 0 (v_J n) (d_J_n n) M_cut (Nat.zero_le _) (le_trans (le_max_left _ _) hMcut)
      ho.2.2.2.2.1 ho.2.2.2.2.2.1 (fun t => (hc.2 t).2.2.2.1)
      (fun t _ => ⟨(hc.2 t).2.2.2.2.1, by
        have h1 := (hc.2 t).2.2.2.2.2.1
        rwa [show h_orb n (t + 1) - h_orb n t = H_n n (t + 1) - H_n n t by dsimp [H_n]; ring] at h1⟩)
      (fun t _ => (eucOpNorm_returnDeriv_le_two_mul_stepBound hc t).trans (by
        have hs := ho.2.2.2.2.2.2.2.1 t
        have hm_nn : (0 : ℝ) ≤ min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ) :=
          le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hpow : (2 + min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ)) ^ C_B ≤
            (2 + min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ)) ^ (2 * C_B) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc 2 * (F.sec (ks n)).stepBound (orb n t)
            ≤ (2 * C_B) * (2 + min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ)) ^ C_B := by linarith
          _ ≤ (2 * C_B) * (2 + min ((t - o_ext n).natAbs : ℝ) ((t - o_other n).natAbs : ℝ)) ^ (2 * C_B) :=
              mul_le_mul_of_nonneg_left hpow (by linarith)))
      (fun t ht => by
        simp only [Set.mem_Icc] at ht; rw [hdate_end] at ht
        have hsub : min (o_ext n) (o_other n) ≤ t ∧ t ≤ max (o_ext n) (o_other n) := by
          cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho ⊢ <;> omega
        have h1 := ho.2.2.2.2.2.2.2.2.2.1 t hsub.1 hsub.2; dsimp [H_n]; linarith)
      (fun j hj l hl => by
        set dj := if inwardFwd then J_peak n - (j : ℤ) else J_peak n + (j : ℤ)
        set dl := if inwardFwd then J_peak n - (l : ℤ) else J_peak n + (l : ℤ)
        have hdj_in : min (J_peak n) (o_ext n) ≤ dj ∧ dj ≤ max (J_peak n) (o_ext n) := by
          dsimp [dj]; rw [hdate_eq j hj]; dsimp [inwardDate] at hJ ⊢
          cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho hJ ⊢ <;> omega
        have hdl_in : min (J_peak n) dj ≤ dl ∧ dl ≤ max (J_peak n) dj := by
          dsimp [dj, dl]; cases inwardFwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> omega
        have hdl_arm : min (J_peak n) (o_ext n) ≤ dl ∧ dl ≤ max (J_peak n) (o_ext n) := by
          dsimp [dl]; rw [hdate_eq l (hl.trans hj)]; dsimp [inwardDate] at hJ ⊢
          cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho hJ ⊢ <;> omega
        have hsh := ho.2.2.2.2.2.2.2.2.1 dj hdj_in.1 hdj_in.2 dl hdl_in.1 hdl_in.2
        have hlb : -C_B ≤ H_n n dl := by
          have h1 := ho.2.2.2.2.2.2.1 dl hdl_arm.1 hdl_arm.2
          have h2 := neg_abs_le (H_n n (o_ext n)); dsimp [H_n] at h2 ⊢; linarith [ho.2.2.1]
        dsimp [H_n] at hlb ⊢; nlinarith)
      (fun j hj => by have : j = 0 := Nat.eq_zero_of_le_zero hj; subst this; exact le_rfl)
      (fun j hj => by
        dsimp only; rw [hdate_end]
        have hdj_in : min (J_peak n) (o_ext n) ≤ (if inwardFwd then J_peak n - (j : ℤ) else J_peak n + (j : ℤ)) ∧
            (if inwardFwd then J_peak n - (j : ℤ) else J_peak n + (j : ℤ)) ≤ max (J_peak n) (o_ext n) := by
          rw [hdate_eq j hj]; dsimp [inwardDate] at hJ ⊢
          cases hfwd : inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at ho hJ ⊢ <;> omega
        dsimp [H_n]; linarith [ho.2.2.2.2.2.2.1 _ hdj_in.1 hdj_in.2])
      (by dsimp [H_n]; linarith [ho.2.1])
      ho.2.2.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨deepArmMotionOutput_mono_Ctr hCtr1 (le_max_left _ _) out fun s => ?_⟩
    by_cases hs : s.val < out.numBlocks
    · have h1 := out.boundary_deep ⟨s.val, hs⟩
      change M_cut < H_n n (if inwardFwd then J_peak n - (out.idx s : ℤ) else J_peak n + (out.idx s : ℤ)) at h1
      linarith [hMcut, hMcut_all2]
    · by_cases hL0 : out.numBlocks = 0
      · have hs0 : s = 0 := Fin.ext (by omega)
        rw [hs0, out.idx_zero]; simp only [Nat.cast_zero, sub_zero, add_zero, ite_self]
        dsimp [H_n]; linarith [ho.2.1, hx, hMcut, hMcut_all2]
      · let rl : Fin out.numBlocks := ⟨out.numBlocks - 1, by omega⟩
        have hs_eq : s = rl.succ := Fin.ext (by dsimp [rl]; omega)
        rw [hs_eq]
        have h1 := out.boundary_deep rl; have h2 := (out.boundary_drop rl).1
        have h3 := hhalf _ (le_trans (le_max_right M_arm_cut M_half) (le_trans hMcut h1.le))
        linarith [hMcut, hMcut_all2]
  let C_canon_EA : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
      (if S_ext.inwardFwd then (S_ext.q₀, S_ext.p₀) else matApp reversalFrame (S_ext.q₀, S_ext.p₀))
      W.E W.Y (inwardFrame S_ext.s₀ S_ext.inwardFwd).det :=
    { Γ := C_canon.Γ, analytic := C_canon.analytic,
      base := by simpa only [S_ext, hqp_lift] using C_canon.base,
      vel0 := C_canon.vel0, transport := C_canon.transport,
      decay := fun t => by simpa only [S_ext, hqp_lift] using C_canon.decay t,
      normalization := fun t => by simpa only [S_ext, hqp_lift] using C_canon.normalization t }
  let EA : ExteriorArmSeq F :=
    { S := S_ext, A := W.label.scale, χ := χ, hχ := hW_reg.1, d := W.label.schedule,
      i_sched := W.point.1, hK := hK_match, E_ang := W.E, Y_ang := W.Y,
      hreg := by simpa [S_ext, hqp_lift] using hreg_lift,
      hbr := hbr_in,
      C_canon := C_canon_EA,
      huniq_canon := fun C' i t =>
        hC_uniq (CanonicalStableCurve.mk C'.Γ C'.analytic
          (by simpa only [S_ext, hqp_lift] using C'.base) C'.vel0 C'.transport
          (fun s => by simpa only [S_ext, hqp_lift] using C'.decay s)
          (fun s => by simpa only [S_ext, hqp_lift] using C'.normalization s)) C_canon i t,
      himm := fun t => (hC_sum t).1,
      armLen := armLen_n, harmLen_top := harmLen_top, H := H_n, h_lim := h_lim,
      hH_lim := hH_lim, hχ_lim := hχ_lim,
      hE_norm_lim := ⟨1, one_pos, fun j => by
        simp only [S_ext, hqp_lift, h_lim, one_mul, Real.exp_log (hnorm_pos j)]; exact le_rfl⟩,
      hend := hend, v_J := v_J, d_J := d_J_n, κ := (2 - lam) / 1000,
      C_tr := C_tr_all, C_adj := C_adj, M_arm_cut := M_cut_all,
      hκ := by linarith, hCtr1 := hCtr_all1, hCadj1 := hCadj1,
      hdet_V0 := hdet_V0, hT_arm := hT_arm_ev, harm_motion := harm_motion }
  exact ⟨EA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hqp_lift, rfl, rfl, rfl, rfl, rfl⟩

end

end SmallParameterStandardMap.R22.Step6
