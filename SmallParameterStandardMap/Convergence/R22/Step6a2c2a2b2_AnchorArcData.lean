module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2a2b1_ValleyCoordsAndMatch

@[expose] public section

/-!
# R22 Step 6a2c2a2b2: `AnchorArcData` Package & Construction for Every Row/Column Anchor

Exports `AnchorArcData` and `build_anchor_arc_data`: for every row anchor `(idx + 1, 0)`
(`isP = true`) and column anchor `(0, idx + 1)` (`isP = false`) with `idx < M_idx`, constructs
the full analytic arc & outer/inner transfer package:
- `EA`, `u_ext`, `u_canon`, `U_o`, `L_ao` with full-sequence convergence `[U_o]_q → G - tayQ G q`,
- `u_a`, `D_0`, `D_1`, `Z_in`, `Y_arc`, `T_az`, `N_vec`, `U_az`, `A_fn = exp (2 * x) * F_C(e_*, N)`,
- disk holomorphicity & bounds on `Ω_R = ball 0 (exp (c_disk * x))`, `R_n = exp (c_disk * x) / 2`,
- `u_a = u_ext k_a` on `ball 0 5` and `L_ao (D_1) = eucCompC (Y_o) - [U_o]_q Y_o` on `openBox 4 r₀`,
- sample positions `Y_arc (param) ≈ valleyCoord (r, c)`, exact row speed `Y_i'(t_{ij}) = α_{ij} v_{ij}`,
  and `T_az (param)` transfer-matrix match at every grid sample `1 ≤ m ≤ M_idx`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

section AnchorStage

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (M_idx : ℕ) (ω : T.Ω) (idx : ℕ) (isP : Bool)
    (EA : ExteriorArmSeq F) (r₀_box : ℝ)
    (C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in : ℝ)
    (u_ext : ℕ → ℕ → ℂ → ℂ × ℂ) (U_o U_az A_fn : ℕ → ℂ → ℂ)
    (L_ao T_az : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
    (Z_in Y_arc u_a D_1 N_vec : ℕ → ℂ → ℂ × ℂ) (n : ℕ)

local notation "r₀" => ite (isP = true) (idx + 1) (0)
local notation "c₀" => ite (isP = true) (0) (idx + 1)
local notation "k" => ks (T.sub n)
local notation "x" => T.x_off n ω
local notation "orb" => T.mainOrb n r₀ c₀ ω
local notation "h" => T.mainH n r₀ c₀ ω
local notation "e" => T.mainVec n r₀ c₀ ω
local notation "J" => ite (isP = true) (T.dateP n r₀ c₀ ω) (T.dateQ n r₀ c₀ ω)
local notation "a" => ite (isP = true) (T.extP_X n r₀ c₀ ω) (T.extQ_X n r₀ c₀ ω)
local notation "o" => ite (isP = true) (T.extP_x n r₀ c₀ ω) (T.extQ_x n r₀ c₀ ω)
local notation "k_a" => Int.natAbs (a - o)
local notation "v" => ite (isP = true) (T.axisP n ω) (T.axisQ n ω)
local notation "goNeg_out" => ite (isP = true) (T.pOnLeft) (!T.pOnLeft)
local notation "goNeg_in" => ite (isP = true) (!T.pOnLeft) (T.pOnLeft)
local notation "Ω_R" => ball (0 : ℂ) (Real.exp (deg.c_disk * x))
local notation "R_n" => Real.exp (deg.c_disk * x) / 2
local notation "e_dir" => ite (isP = true) ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ)

/-- Analytic, transfer and sampling estimates at one index of an anchor arc. -/
structure AnchorStage : Prop where
  radius : (4 : ℝ) ≤ R_n
  scalar_diff : DifferentiableOn ℂ (A_fn n) Ω_R
  scalar_bound : ∀ t ∈ Ω_R, ‖A_fn n t‖ ≤ 2 * Real.exp (2 * x)
  scalar_real : ∀ y : ℝ, |y| < Real.exp (deg.c_disk * x) → (A_fn n y).im = 0
  arc_diff : DifferentiableOn ℂ (Y_arc n) Ω_R
  arc_real : ∀ y : ℝ, |y| < Real.exp (deg.c_disk * x) → (Y_arc n y).1.im = 0 ∧ (Y_arc n y).2.im = 0
  arc_close : ∀ t ∈ closedBall (0 : ℂ) R_n,
    ‖(Y_arc n t).1 - ((valleyCoord T ω n r₀ c₀).1 : ℂ) - (e_dir.1 : ℂ) * t‖ ≤
      Real.exp (-(55 / 10000 : ℝ) * x) * ‖t‖ ∧
    ‖(Y_arc n t).2 - ((valleyCoord T ω n r₀ c₀).2 : ℂ) - (e_dir.2 : ℂ) * t‖ ≤
      Real.exp (-(55 / 10000 : ℝ) * x) * ‖t‖
  shear_diff : DifferentiableOn ℂ (U_o n) (openBox 4 r₀_box)
  shear_real : ∀ y : ℝ, |y| < 4 + r₀_box → (U_o n y).im = 0
  column_bound : ∀ t ∈ closedBall (0 : ℂ) (Real.exp (deg.c_col * x)),
    norm2C (D_1 n t) ≤ Real.exp ((45 / 1000 : ℝ) * x) ∧
    norm2C (deriv (D_1 n) t) ≤ Real.exp ((45 / 1000 : ℝ) * x)
  arm_match : ∀ t ∈ ball (0 : ℂ) 5, u_a n t = u_ext n k_a t
  chain : ∀ t ∈ openBox 4 r₀_box,
    L_ao n t (D_1 n t) = eucCompC (deriv (u_ext n 0) t) - taylorRemZero (U_o n) deg.q t • deriv (u_ext n 0) t ∧
    L_ao n t (deriv (u_a n) t) = deriv (u_ext n 0) t ∧
    (if EA.S.inwardFwd then
      (forwardChainCLM F k orb o true (u_ext n) 0 k_a t).comp (L_ao n t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      L_ao n t = forwardChainCLM F k orb o false (u_ext n) 0 k_a t)
  transfer : ∀ t ∈ Ω_R,
    N_vec n t = T_az n t (D_1 n t) ∧
    T_az n t (deriv (u_a n) t) = deriv (Z_in n) t ∧
    D_1 n t = eucCompC (deriv (u_a n) t) + taylorPolyZero (U_o n) deg.q t • deriv (u_a n) t ∧
    Step3.det2C (T_az n t (1, 0)) (T_az n t (0, 1)) = 1 ∧
    Step3.det2C (N_vec n t) (deriv (Z_in n) t) = 1 ∧
    norm2C ((Real.exp (-x) : ℂ) • N_vec n t - ofReal2 (valleyE0 T ω n)) ≤ Real.exp (-(8 / 1000 : ℝ) * x) ∧
    ‖(Real.exp (-2 * x) : ℂ) * U_az n t‖ ≤ Real.exp (-(85 / 10000 : ℝ) * x)
  blocks : ∃ (out_out : DeepArmMotionOutput F k orb (fun t => h t + x) J goNeg_out
        (J - o).natAbs (J - a).natAbs v (det2 (e J) v) ((2 - T.lam) / 1000) C_tr_out C_adj_out M_cut_out)
     (s_a : Fin (out_out.numBlocks + 1))
     (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
        (Int.natAbs J) 0 v (det2 (e J) v) ((2 - T.lam) / 1000) C_tr_in C_adj_in M_cut_in)
     (L_aJ L_Jz : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
    out_out.idx s_a = (J - a).natAbs ∧ out_in.idx (Fin.last out_in.numBlocks) = (Int.natAbs J) ∧
    u_a n = out_out.u_arm a ∧
    Z_in n = (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) ∧
    T_az n = (fun t => (L_Jz t).comp (L_aJ t)) ∧
    (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x)),
      (if goNeg_out then
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
          (out_out.u_arm (a + (s : ℤ)) t)) (J - a).toNat = L_aJ t
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_out.u_arm (J + (s : ℤ)) t)) (a - J).toNat).comp (L_aJ t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
      (if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (Int.toNat J)).comp (L_Jz t) =
            ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz t = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_in.u_arm (J + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (-J).toNat))
  sample : ∀ m : ℕ, 1 ≤ m → m ≤ M_idx →
    let r := if isP then r₀ else m
    let c := if isP then m else c₀
    let param := if isP then T.t_move n r c ω else T.s_move n r c ω
    |param| ≤ 4 ∧
    norm2C (Y_arc n (param : ℂ) - ofReal2 (valleyCoord T ω n r c)) ≤
      (if isP then 0 else Real.exp (-(1 / 2 : ℝ) * x)) ∧
    (if isP then
      ((deriv (Y_arc n) (param : ℂ)).1.re, (deriv (Y_arc n) (param : ℂ)).2.re) =
        valleyAlpha T ω n r c • valleyV T ω n r c
    else True) ∧
    (∃ M_T : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ w : ℂ × ℂ, T_az n (param : ℂ) w = matAppComplex M_T w) ∧
      eucOpNorm (M_T - transferMat (F.sec k).returnDeriv (T.mainOrb n r c ω) a 0) ≤
        (if isP then 0 else Real.exp (-150 * T.D_band n ω)))

end AnchorStage

/-- Full row (`isP = true`) or column (`isP = false`) anchor package at `(r₀, c₀)`
(`(idx + 1, 0)` or `(0, idx + 1)`), uniting exterior curve convergence, outer shear `U_o`,
global motion/transfer `(u_a, D_0, D_1, Z_in, T_az, N_vec, U_az)`, valley arc `Y_arc`,
analytic scalar `A_fn = exp (2 * x) * F_C(e_*, N_vec)`, and all sample matching bounds. -/
structure AnchorArcData {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (M_idx : ℕ) (ω : T.Ω) (idx : ℕ) (isP : Bool) where
  EA : ExteriorArmSeq F
  hEA_D : EA.S.D_plus = D_plus ∧ EA.S.D_minus = D_minus
  hEA_ks : EA.S.ks = fun n => ks (T.sub n)
  hEA_orb : EA.S.orb = fun n => T.mainOrb n (if isP then idx + 1 else 0) (if isP then 0 else idx + 1) ω
  hEA_o : EA.S.o_ext = fun n => if isP then T.extP_x n (idx + 1) 0 ω else T.extQ_x n 0 (idx + 1) ω
  hEA_fwd : EA.S.inwardFwd = if isP then T.pOnLeft else !T.pOnLeft
  hEA_s₀ : EA.S.s₀ = if isP then T.sP idx ω else T.sQ idx ω
  hEA_A : EA.A = (if isP then T.P_mark idx ω else T.Q_mark idx ω).label.scale
  hEA_d_sched : EA.d = (if isP then T.P_mark idx ω else T.Q_mark idx ω).label.schedule
  hEA_i_sched : EA.i_sched.val = (if isP then T.P_mark idx ω else T.Q_mark idx ω).point.1.val
  hEA_E : EA.E_ang = (if isP then T.P_mark idx ω else T.Q_mark idx ω).E
  hEA_Y : EA.Y_ang = (if isP then T.P_mark idx ω else T.Q_mark idx ω).Y
  hEA_lift : (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)) =
    canonicalRadianLift (if isP then T.P_mark idx ω else T.Q_mark idx ω).point.2
  hEA_H : EA.H = fun n t => T.mainH n (if isP then idx + 1 else 0) (if isP then 0 else idx + 1) ω t + T.x_off n ω
  hEA_arm : EA.armLen = fun n =>
    ((if isP then T.dateP n (idx + 1) 0 ω else T.dateQ n 0 (idx + 1) ω) -
      (if isP then T.extP_x n (idx + 1) 0 ω else T.extQ_x n 0 (idx + 1) ω)).natAbs
  hEA_v : EA.v_J = fun n => if isP then T.axisP n ω else T.axisQ n ω
  hEA_d : EA.d_J = fun n =>
    det2 (T.mainVec n (if isP then idx + 1 else 0) (if isP then 0 else idx + 1) ω
      (if isP then T.dateP n (idx + 1) 0 ω else T.dateQ n 0 (idx + 1) ω))
      (if isP then T.axisP n ω else T.axisQ n ω)
  hA_pos : 0 < EA.A
  u_ext : ℕ → ℕ → ℂ → ℂ × ℂ
  u_canon : ℕ → ℂ → ℂ × ℂ
  hcanon_diff : ∀ j, Differentiable ℂ (u_canon j)
  hcanon_real : ∀ j (t : ℝ),
    let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
    let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
    u_canon j (t : ℂ) =
      ofReal2 (matApp B_in (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift))
  hunif : ∀ (j : ℕ) (R' : ℝ), 0 < R' →
    TendstoUniformlyOn (fun n => u_ext n j) (u_canon j) atTop (closedBall (0 : ℂ) R') ∧
    TendstoUniformlyOn (fun n => deriv (u_ext n j)) (deriv (u_canon j)) atTop (closedBall (0 : ℂ) R') ∧
    TendstoUniformlyOn (fun n => deriv (deriv (u_ext n j))) (deriv (deriv (u_canon j))) atTop (closedBall (0 : ℂ) R')
  harm_full : ∀ R' : ℝ, 0 < R' → ∀ᶠ n in atTop,
    (∀ t ∈ ball (0 : ℂ) R',
      let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
      u_ext n (EA.armLen n) t =
        t • ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
          J_peak (EA.v_J n) (EA.d_J n) J_peak)) ∧
    (∀ j ≤ EA.armLen n, DifferentiableOn ℂ (u_ext n j) (ball (0 : ℂ) R') ∧ u_ext n j 0 = (0, 0) ∧
      (∀ x : ℝ, |x| < R' → (u_ext n j x).1.im = 0 ∧ (u_ext n j x).2.im = 0)) ∧
    (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R',
      if EA.S.inwardFwd then
        centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (u_ext n j w) =
          u_ext n (j + 1) w
      else
        u_ext n j w = centeredSectionLiftStep F (EA.S.ks n)
          (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1))) (u_ext n (j + 1) w))
  r₀_box : ℝ
  M_bd : ℝ
  hr₀_pos : 0 < r₀_box
  hr₀_le2 : r₀_box ≤ 1 / 2
  hMbd_nn : 0 ≤ M_bd
  U_o : ℕ → ℂ → ℂ
  L_ao : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)
  hUo_unif : TendstoUniformlyOn (fun n (t : ℝ) => (taylorRemZero (U_o n) deg.q (t : ℂ)).re)
    (fun t => curveShearSeries (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon t -
      tayQ (curveShearSeries (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon) deg.q t) atTop (Icc (-4) 4)
  hUo'_unif : TendstoUniformlyOn (fun n (t : ℝ) => (deriv (taylorRemZero (U_o n) deg.q) (t : ℂ)).re)
    (fun t => deriv (fun s => curveShearSeries (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon s -
      tayQ (curveShearSeries (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon) deg.q s) t) atTop (Icc (-4) 4)
  C_tr_out : ℝ
  C_adj_out : ℝ
  M_cut_out : ℝ
  C_tr_in : ℝ
  C_adj_in : ℝ
  M_cut_in : ℝ
  Z_in : ℕ → ℂ → ℂ × ℂ
  Y_arc : ℕ → ℂ → ℂ × ℂ
  u_a : ℕ → ℂ → ℂ × ℂ
  D_0 : ℕ → ℂ → ℂ × ℂ
  D_1 : ℕ → ℂ → ℂ × ℂ
  T_az : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)
  N_vec : ℕ → ℂ → ℂ × ℂ
  U_az : ℕ → ℂ → ℂ
  A_fn : ℕ → ℂ → ℂ
  hY_def : ∀ n t, Y_arc n t =
    ofReal2 (valleyCoord T ω n (if isP then idx + 1 else 0) (if isP then 0 else idx + 1)) +
      (Real.exp (T.x_off n ω) : ℂ) • matAppComplex (valleyU T ω n)⁻¹ (Z_in n t)
  hA_def : ∀ n t, A_fn n t = (Real.exp (2 * T.x_off n ω) : ℂ) * F_C_ratio (valleyE0 T ω n) (N_vec n t)
  hanchor_coord : ∀ᶠ n in atTop,
    let r₀ := if isP then idx + 1 else 0
    let c₀ := if isP then 0 else idx + 1
    let exp_y : ℝ × ℝ := if isP then (0, T.s_move n (idx + 1) 0 ω) else (T.t_move n 0 (idx + 1) ω, 0)
    norm2 (valleyCoord T ω n r₀ c₀ - exp_y) ≤ Real.exp (-(4 / 1000 : ℝ) * T.x_off n ω)
  hmain_ev : ∀ᶠ n in atTop, AnchorStage T deg M_idx ω idx isP EA r₀_box
    C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in
    u_ext U_o U_az A_fn L_ao T_az Z_in Y_arc u_a D_1 N_vec n

/-- Single-level witness bundle for `global_motion_at_a_and_N` at index `n`. -/
private structure GlobalMotionWitness {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (k x lam C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm c_disk c_col κ : ℝ)
    (q : ℕ) (orb : ℤ → Torus) (h : ℤ → ℝ) (e : ℤ → ℝ × ℝ)
    (J a o : ℤ) (v : ℝ × ℝ) (goNeg_out goNeg_in : Bool) (u_poly : ℂ → ℂ) where
  out_out : DeepArmMotionOutput F k orb (fun t => h t + x) J goNeg_out
    (J - o).natAbs (J - a).natAbs v (det2 (e J) v) ((2 - lam) / 1000) C_tr_out C_adj_out M_cut_out
  s_a : Fin (out_out.numBlocks + 1)
  out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
    J.natAbs 0 v (det2 (e J) v) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in
  L_aJ : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)
  L_Jz : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)
  U_az : ℂ → ℂ
  hsa_idx : out_out.idx s_a = (J - a).natAbs
  hsa_eq : (if goNeg_out then J - (out_out.idx s_a : ℤ) else J + (out_out.idx s_a : ℤ)) = a
  hin_last : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs
  hua_d : DifferentiableOn ℂ (out_out.u_arm a) (ball (0 : ℂ) (Real.exp (2 * c_disk * x)))
  hD0_d : DifferentiableOn ℂ (fun t => eucCompC (deriv (out_out.u_arm a) t)) (ball (0 : ℂ) (Real.exp (2 * c_disk * x)))
  hD1_d : DifferentiableOn ℂ (fun t => eucCompC (deriv (out_out.u_arm a) t) + u_poly t • deriv (out_out.u_arm a) t) (ball (0 : ℂ) (Real.exp (2 * c_disk * x)))
  hZin_d : DifferentiableOn ℂ (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) (ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * κ * x)))
  hUaz_d : DifferentiableOn ℂ U_az (ball (0 : ℂ) (Real.exp (2 * c_disk * x)))
  hN_d : DifferentiableOn ℂ (fun t => ((L_Jz t).comp (L_aJ t)) (eucCompC (deriv (out_out.u_arm a) t) + u_poly t • deriv (out_out.u_arm a) t)) (ball (0 : ℂ) (Real.exp (2 * c_disk * x)))
  hreal : ∀ y : ℝ, |y| < Real.exp (2 * c_disk * x) →
    let u_a := out_out.u_arm a; let Y := deriv u_a
    let D_0 := fun t => eucCompC (Y t); let D_1 := fun t => D_0 t + u_poly t • Y t
    let N := fun t => ((L_Jz t).comp (L_aJ t)) (D_1 t)
    (u_a y).1.im = 0 ∧ (u_a y).2.im = 0 ∧ (D_0 y).1.im = 0 ∧ (D_0 y).2.im = 0 ∧
    (D_1 y).1.im = 0 ∧ (D_1 y).2.im = 0 ∧ (U_az y).im = 0 ∧ (N y).1.im = 0 ∧ (N y).2.im = 0
  hpt : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * c_disk * x)),
    let u_a := out_out.u_arm a; let Y := deriv u_a
    let D_0 := fun t => eucCompC (Y t); let D_1 := fun t => D_0 t + u_poly t • Y t
    let Z_in := fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
    let B_z := fun t => (Real.exp x : ℂ) • deriv Z_in t
    let T_az := fun t => (L_Jz t).comp (L_aJ t); let N := fun t => T_az t (D_1 t)
    T_az t (Y t) = deriv Z_in t ∧
    Step3.det2C (D_0 t) (Y t) = 1 ∧ Step3.det2C (D_1 t) (Y t) = 1 ∧
    Step3.det2C (N t) (deriv Z_in t) = 1 ∧
    Step3.det2C (T_az t (1, 0)) (T_az t (0, 1)) = 1 ∧
    (Real.exp (-x) : ℂ) • N t =
      ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
      (((Real.exp (-2 * x) : ℂ) * (U_az t + u_poly t)) • B_z t) ∧
    norm2C (D_0 t) ≤ 4 * Real.exp (x / 100 + C_B_gm)
  hcol_D1 : ∀ t ∈ closedBall (0 : ℂ) (Real.exp (c_col * x)),
    let D_1 := fun s => eucCompC (deriv (out_out.u_arm a) s) + u_poly s • deriv (out_out.u_arm a) s
    norm2C (D_1 t) ≤ Real.exp ((45 / 1000 : ℝ) * x) ∧
    norm2C (deriv D_1 t) ≤ Real.exp ((45 / 1000 : ℝ) * x)
  hblk : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * c_disk * x)),
    (if goNeg_out then
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
        (out_out.u_arm (a + (s : ℤ)) t)) (J - a).toNat) = L_aJ t
    else
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
        (out_out.u_arm (J + (s : ℤ)) t)) (a - J).toNat).comp (L_aJ t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
    (if goNeg_in then
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
        (out_in.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) J.toNat).comp (L_Jz t) =
          ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      L_Jz t = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
        (out_in.u_arm (J + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (-J).toNat)

/-- Factored pointwise disk & arc properties for `build_anchor_arc_data`. -/
private lemma anchor_arc_disk_props {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) {ω : T.Ω} {n r₀ c₀ : ℕ} {isP : Bool}
    {C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm C_Win r₀_box : ℝ}
    (hCWin1 : 1 ≤ C_Win) (hr₀_pos : 0 < r₀_box)
    {U_o : ℂ → ℂ} {Z_in_seq : ℂ → ℂ × ℂ}
    (W : GlobalMotionWitness F (ks (T.sub n)) (T.x_off n ω) T.lam
      C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm deg.c_disk deg.c_col deg.κ deg.q
      (T.mainOrb n r₀ c₀ ω) (T.mainH n r₀ c₀ ω) (T.mainVec n r₀ c₀ ω)
      (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω)
      (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω)
      (if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω)
      (if isP then T.axisP n ω else T.axisQ n ω)
      (if isP then T.pOnLeft else !T.pOnLeft) (if isP then !T.pOnLeft else T.pOnLeft)
      (taylorPolyZero U_o deg.q))
    (hUo_d : DifferentiableOn ℂ U_o (openBox 4 r₀_box))
    (hUo_r : ∀ y : ℝ, |y| < 4 + r₀_box → (U_o y).im = 0)
    (hUo_c : ∀ k_deg ≤ deg.q, ‖iteratedDslope U_o k_deg 0‖ ≤ Real.exp (4 * (T.x_off n ω / 100)))
    (hcons : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n r₀ c₀ ω) (T.mainH n r₀ c₀ ω) (T.mainVec n r₀ c₀ ω))
    (hdv : 1 / Real.sqrt 2 ≤ det2 (T.mainVec n r₀ c₀ ω (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω))
      (if isP then T.axisP n ω else T.axisQ n ω))
    (he0_unit : norm2 (valleyE0 T ω n) = 1)
    (hsig_ne : valleySigma T ω n ≠ 0)
    (hUinv_bd : eucOpNorm (valleyU T ω n)⁻¹ ≤ Real.exp (T.x_off n ω / 400))
    (he_diff : norm2 (T.mainVec n r₀ c₀ ω 0 - valleyE0 T ω n) ≤ Real.exp (-(92 / 10000 : ℝ) * T.x_off n ω))
    (hW_diff : norm2 (matApp (transferMat (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r₀ c₀ ω)
        (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) 0)
        ((Real.exp (-(T.mainH n r₀ c₀ ω (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω))) /
          det2 (T.mainVec n r₀ c₀ ω (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω))
            (if isP then T.axisP n ω else T.axisQ n ω)) • (if isP then T.axisP n ω else T.axisQ n ω)) -
        (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0)) ≤ Real.exp (-(85 / 10000 : ℝ) * T.x_off n ω))
    (hZ0 : Z_in_seq 0 = (0, 0))
    (hZ_im : ∀ t : ℝ, |t| < Real.exp ((5 / 6 : ℝ) * T.x_off n ω + (4 / 3 : ℝ) * ((2 - T.lam) / 1000) * T.x_off n ω) →
      (Z_in_seq t).1.im = 0 ∧ (Z_in_seq t).2.im = 0)
    (hBz_bd : ∀ t ∈ closedBall (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * T.x_off n ω)),
      norm2C ((Real.exp (T.x_off n ω) : ℂ) • deriv Z_in_seq t) ≤ C_Win * (2 + T.x_off n ω) ^ C_Win + 1)
    (hBz_lip : ∀ t ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * T.x_off n ω)),
      norm2C ((Real.exp (T.x_off n ω) : ℂ) • deriv Z_in_seq t -
        ofReal2 (matApp (transferMat (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r₀ c₀ ω)
          (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) 0)
          ((Real.exp (-(T.mainH n r₀ c₀ ω (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω))) /
            det2 (T.mainVec n r₀ c₀ ω (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω))
              (if isP then T.axisP n ω else T.axisQ n ω)) • (if isP then T.axisP n ω else T.axisQ n ω)))) ≤
        4 * ‖t‖ * Real.exp (-(5 / 6 : ℝ) * T.x_off n ω))
    (hZ_match : ∀ w ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * T.x_off n ω)),
      W.out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * T.x_off n ω) : ℂ) * w) = Z_in_seq w)
    (hUaz_bd : ∀ t ∈ closedBall (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)),
      ‖(Real.exp (-2 * T.x_off n ω) : ℂ) * W.U_az t‖ ≤ Real.exp (-(85 / 10000 : ℝ) * T.x_off n ω))
    (hx1000 : 1000 ≤ T.x_off n ω)
    (hup_th : ((deg.q + 1 : ℕ) : ℝ) * Real.exp (4 * (T.x_off n ω / 100)) * (Real.exp (deg.c_disk * T.x_off n ω)) ^ deg.q *
      Real.exp (-2 * T.x_off n ω) ≤ Real.exp (-(1 / 2 : ℝ) * T.x_off n ω))
    (h4c_th : 4 * Real.exp (deg.c_disk * T.x_off n ω) * Real.exp (-(5 / 6 : ℝ) * T.x_off n ω) ≤
      Real.exp (-(1 / 2 : ℝ) * T.x_off n ω))
    (hpoly_th : (C_Win * (2 + T.x_off n ω) ^ C_Win + 1) * (Real.exp (-(85 / 10000 : ℝ) * T.x_off n ω) +
      Real.exp (-(1 / 2 : ℝ) * T.x_off n ω)) + 2 * Real.exp (-(1 / 2 : ℝ) * T.x_off n ω) +
      Real.exp (-(92 / 10000 : ℝ) * T.x_off n ω) ≤ Real.exp (-(8 / 1000 : ℝ) * T.x_off n ω))
    (h55_th : Real.sqrt 2 * Real.exp (T.x_off n ω / 400) * (Real.exp (-(85 / 10000 : ℝ) * T.x_off n ω) +
      4 * Real.exp (deg.c_disk * T.x_off n ω) * Real.exp (-(5 / 6 : ℝ) * T.x_off n ω)) ≤
      Real.exp (-(55 / 10000 : ℝ) * T.x_off n ω)) :
    let x := T.x_off n ω
    let a := if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω
    let Z_in := fun t => W.out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
    let Y_arc := fun t => ofReal2 (valleyCoord T ω n r₀ c₀) + (Real.exp x : ℂ) • matAppComplex (valleyU T ω n)⁻¹ (Z_in t)
    let D_1 := fun t => eucCompC (deriv (W.out_out.u_arm a) t) + taylorPolyZero U_o deg.q t • deriv (W.out_out.u_arm a) t
    let N_vec := fun t => ((W.L_Jz t).comp (W.L_aJ t)) (D_1 t)
    let A_fn := fun t => (Real.exp (2 * x) : ℂ) * F_C_ratio (valleyE0 T ω n) (N_vec t)
    let Ω_R := ball (0 : ℂ) (Real.exp (deg.c_disk * x))
    let R_n := Real.exp (deg.c_disk * x) / 2
    let e_dir : ℝ × ℝ := if isP then (1, 0) else (0, 1)
    (∀ t ∈ Ω_R, norm2C ((Real.exp (-x) : ℂ) • N_vec t - ofReal2 (valleyE0 T ω n)) ≤ Real.exp (-(8 / 1000 : ℝ) * x)) ∧
    DifferentiableOn ℂ A_fn Ω_R ∧
    (∀ t ∈ Ω_R, ‖A_fn t‖ ≤ 2 * Real.exp (2 * x)) ∧
    (∀ y : ℝ, |y| < Real.exp (deg.c_disk * x) → (A_fn y).im = 0) ∧
    DifferentiableOn ℂ Y_arc Ω_R ∧
    (∀ y : ℝ, |y| < Real.exp (deg.c_disk * x) → (Y_arc y).1.im = 0 ∧ (Y_arc y).2.im = 0) ∧
    (∀ t ∈ closedBall (0 : ℂ) R_n,
      ‖(Y_arc t).1 - ((valleyCoord T ω n r₀ c₀).1 : ℂ) - (e_dir.1 : ℂ) * t‖ ≤
        Real.exp (-(55 / 10000 : ℝ) * x) * ‖t‖ ∧
      ‖(Y_arc t).2 - ((valleyCoord T ω n r₀ c₀).2 : ℂ) - (e_dir.2 : ℂ) * t‖ ≤
        Real.exp (-(55 / 10000 : ℝ) * x) * ‖t‖) := by
  intro x a Z_in Y_arc D_1 N_vec A_fn Ω_R R_n e_dir
  let k := ks (T.sub n)
  let orb := T.mainOrb n r₀ c₀ ω; let h := T.mainH n r₀ c₀ ω; let e := T.mainVec n r₀ c₀ ω
  let J := if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω
  let W_anc : ℝ × ℝ := matApp (transferMat (F.sec k).returnDeriv orb J 0)
    ((Real.exp (-(h J)) / det2 (e J) (if isP then T.axisP n ω else T.axisQ n ω)) •
      (if isP then T.axisP n ω else T.axisQ n ω))
  have hΩ_sub : Ω_R ⊆ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x)) :=
    ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hc_pos, hx1000]))
  have hR_lt : R_n < Real.exp (deg.c_disk * x) := by dsimp [R_n]; linarith only [Real.exp_pos (deg.c_disk * x)]
  have hR_le_45 : Real.exp (deg.c_disk * x) ≤ Real.exp ((4 / 5 : ℝ) * x) :=
    Real.exp_le_exp.mpr (by nlinarith only [deg.hc_lt, hx1000])
  have hR_le_56 : Real.exp (deg.c_disk * x) ≤ Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * deg.κ * x) :=
    Real.exp_le_exp.mpr (by nlinarith only [deg.hc_lt, deg.hκ_pos, hx1000])
  have hW_det : det2 (e 0) W_anc = 1 := by
    have h1 := transferMat_det (fun s => (hcons.2 s).2.2.2.1) J 0
    have heJ : matApp (transferMat (F.sec k).returnDeriv orb J 0) (e J) = Real.exp (-(h J)) • e 0 := by
      have htr := transferMat_unit_vec (fun s => (hcons.2 s).2.2.2.1) (fun s => (hcons.2 s).2.2.2.2.2.1) J 0
      rw [hcons.1, zero_sub] at htr; exact htr
    have hd_ne : det2 (e J) (if isP then T.axisP n ω else T.axisQ n ω) ≠ 0 := by
      have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
      linarith only [hdv, hpos]
    dsimp only [W_anc]
    calc det2 (e 0) (matApp (transferMat (F.sec k).returnDeriv orb J 0)
            ((Real.exp (-(h J)) / det2 (e J) _) • _))
        = Real.exp (h J) * det2 (Real.exp (-(h J)) • e 0) (matApp (transferMat (F.sec k).returnDeriv orb J 0)
            ((Real.exp (-(h J)) / det2 (e J) _) • _)) := by
          rw [det2_smul_left, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (h J) * (det2 (e J) ((Real.exp (-(h J)) / det2 (e J) _) • _)) := by
          rw [← heJ, det2_matApp, h1, one_mul]
      _ = 1 := by
          rw [det2_smul_right, ← mul_assoc]; field_simp [hd_ne]
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hN_close : ∀ t ∈ Ω_R, norm2C ((Real.exp (-x) : ℂ) • N_vec t - ofReal2 (valleyE0 T ω n)) ≤
      Real.exp (-(8 / 1000 : ℝ) * x) := fun t ht => by
    have ht_g := hΩ_sub ht
    have ht_cb : t ∈ closedBall (0 : ℂ) (Real.exp (deg.c_disk * x)) := ball_subset_closedBall ht
    have hev : Z_in =ᶠ[𝓝 t] Z_in_seq :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun z hz =>
        hZ_match z (ball_subset_closedBall (ball_subset_ball hR_le_45 hz))
    have hBz_eq : (Real.exp x : ℂ) • deriv Z_in t = (Real.exp x : ℂ) • deriv Z_in_seq t := by rw [hev.deriv_eq]
    have hup_t : ‖(Real.exp (-2 * x) : ℂ) * taylorPolyZero U_o deg.q t‖ ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := (taylorPolyZero_real_and_bound (by norm_num : (0 : ℝ) < 4) hr₀_pos
        (Real.exp_pos _).le hUo_d hUo_r hUo_c).2.2 (Real.exp (deg.c_disk * x)) (Real.exp_pos _) t ht_cb
      rw [max_eq_right (Real.one_le_exp (by nlinarith only [deg.hc_pos, hx1000]))] at h1
      calc Real.exp (-2 * x) * ‖taylorPolyZero U_o deg.q t‖
          ≤ Real.exp (-2 * x) * (((deg.q + 1 : ℕ) : ℝ) * Real.exp (4 * (x / 100)) * (Real.exp (deg.c_disk * x)) ^ deg.q) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = ((deg.q + 1 : ℕ) : ℝ) * Real.exp (4 * (x / 100)) * (Real.exp (deg.c_disk * x)) ^ deg.q * Real.exp (-2 * x) := by ring
        _ ≤ Real.exp (-(1 / 2 : ℝ) * x) := hup_th
    have hBz_lip_t : norm2C ((Real.exp x : ℂ) • deriv Z_in t - ofReal2 W_anc) ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
      rw [hBz_eq]
      have h1 := hBz_lip t (closedBall_subset_closedBall hR_le_45 ht_cb)
      have ht_n : ‖t‖ ≤ Real.exp (deg.c_disk * x) := by simpa [mem_closedBall, dist_zero_right] using ht_cb
      exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_n (by norm_num)) (Real.exp_pos _).le).trans h4c_th)
    have hBz_bd_t : norm2C ((Real.exp x : ℂ) • deriv Z_in t) ≤ C_Win * (2 + x) ^ C_Win + 1 := by
      rw [hBz_eq]; exact hBz_bd t (closedBall_subset_closedBall (hR_le_45.trans (Real.exp_le_exp.mpr (by linarith only [hx1000]))) ht_cb)
    exact scaled_N_close_to_e0 hCWin1 hx1000 (hcons.2 0).2.2.2.2.1 hW_det he_diff
      (W.hpt t ht_g).2.2.2.2.2.1 (hUaz_bd t ht_cb) hup_t hBz_lip_t hBz_bd_t hpoly_th
  have hA_props := norm_F_C_ratio_and_diff he0_unit hx1000 (W.hN_d.mono hΩ_sub) hN_close
  have hA_real : ∀ y : ℝ, |y| < Real.exp (deg.c_disk * x) → (A_fn y).im = 0 := fun y hy => by
    have hy_g : |y| < Real.exp (2 * deg.c_disk * x) := hy.trans_le (Real.exp_le_exp.mpr (by nlinarith only [deg.hc_pos, hx1000]))
    have hNr : (N_vec y).1.im = 0 ∧ (N_vec y).2.im = 0 := ⟨(W.hreal y hy_g).2.2.2.2.2.2.2.1, (W.hreal y hy_g).2.2.2.2.2.2.2.2⟩
    have hNv : N_vec y = ofReal2 ((N_vec y).1.re, (N_vec y).2.re) := by
      ext <;> apply Complex.ext <;> simp [ofReal2, hNr.1, hNr.2]
    dsimp only [A_fn]; rw [hNv, F_C_ratio_ofReal2]; norm_cast
  have hY_diff : DifferentiableOn ℂ Y_arc Ω_R := by
    have hZd : DifferentiableOn ℂ Z_in Ω_R := W.hZin_d.mono (ball_subset_ball hR_le_56)
    have hZ1 := differentiableOn_fst.comp hZd (mapsTo_image _ _)
    have hZ2 := differentiableOn_snd.comp hZd (mapsTo_image _ _)
    have hM1 : DifferentiableOn ℂ (fun t => (matAppComplex (valleyU T ω n)⁻¹ (Z_in t)).1) Ω_R :=
      ((differentiableOn_const _).mul hZ1).add ((differentiableOn_const _).mul hZ2)
    have hM2 : DifferentiableOn ℂ (fun t => (matAppComplex (valleyU T ω n)⁻¹ (Z_in t)).2) Ω_R :=
      ((differentiableOn_const _).mul hZ1).add ((differentiableOn_const _).mul hZ2)
    exact DifferentiableOn.prodMk
      ((differentiableOn_const _).fun_add ((differentiableOn_const _).fun_mul hM1))
      ((differentiableOn_const _).fun_add ((differentiableOn_const _).fun_mul hM2))
  have hY_real : ∀ y : ℝ, |y| < Real.exp (deg.c_disk * x) → (Y_arc y).1.im = 0 ∧ (Y_arc y).2.im = 0 := fun y hy => by
    have hy_cb : (y : ℂ) ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * x)) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hy.le.trans hR_le_45
    have hZr : (Z_in y).1.im = 0 ∧ (Z_in y).2.im = 0 := by
      dsimp only [Z_in]; rw [hZ_match y hy_cb]; exact hZ_im y (by rw [← deg.hκ_eq]; exact hy.trans_le hR_le_56)
    dsimp only [Y_arc]; simp [ofReal2, matAppComplex, hZr.1, hZr.2]
  have hB_close : ∀ w ∈ closedBall (0 : ℂ) R_n,
      norm2C (matAppComplex (valleyU T ω n)⁻¹
        ((Real.exp x : ℂ) • deriv Z_in w - ofReal2 (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0))) ≤
        Real.exp (-(55 / 10000 : ℝ) * x) := fun w hw => by
    have hw_R : w ∈ Ω_R := closedBall_subset_ball hR_lt hw
    have hev : Z_in =ᶠ[𝓝 w] Z_in_seq :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_R) fun z hz =>
        hZ_match z (ball_subset_closedBall (ball_subset_ball hR_le_45 hz))
    rw [hev.deriv_eq]
    have hlip := hBz_lip w (closedBall_subset_closedBall (le_trans hR_lt.le hR_le_45) hw)
    have hw_n : ‖w‖ ≤ Real.exp (deg.c_disk * x) := by
      have : ‖w‖ ≤ R_n := by simpa [mem_closedBall, dist_zero_right] using hw
      linarith only [this, hR_lt]
    have hsplit : (Real.exp x : ℂ) • deriv Z_in_seq w - ofReal2 (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0) =
        ((Real.exp x : ℂ) • deriv Z_in_seq w - ofReal2 W_anc) +
        ofReal2 (W_anc - (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0)) := by ext <;> simp [ofReal2]
    have hsum : norm2C ((Real.exp x : ℂ) • deriv Z_in_seq w - ofReal2 (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0)) ≤
        Real.exp (-(85 / 10000 : ℝ) * x) + 4 * Real.exp (deg.c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x) := by
      rw [hsplit]; refine (norm2C_add_le _ _).trans ?_; rw [norm2C_ofReal2]
      have h1 : 4 * ‖w‖ * Real.exp (-(5 / 6 : ℝ) * x) ≤ 4 * Real.exp (deg.c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x) := by gcongr
      linarith only [hlip, h1, hW_diff]
    calc norm2C (matAppComplex (valleyU T ω n)⁻¹ _)
        ≤ Real.sqrt 2 * eucOpNorm (valleyU T ω n)⁻¹ * norm2C _ := norm2C_matAppComplex_le _ _
      _ ≤ Real.sqrt 2 * Real.exp (x / 400) * (Real.exp (-(85 / 10000 : ℝ) * x) + 4 * Real.exp (deg.c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hUinv_bd (Real.sqrt_nonneg _)) hsum (norm2C_nonneg _) (by positivity)
      _ ≤ Real.exp (-(55 / 10000 : ℝ) * x) := h55_th
  have hU_e : matApp (valleyU T ω n)⁻¹ (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0) = e_dir := by
    cases isP; exact colMat_inv_matApp_snd hsig_ne; exact colMat_inv_matApp_fst hsig_ne
  have harc_bd := integrate_Z_in_to_valley_arc (U_inv := (valleyU T ω n)⁻¹) (Z_in := Z_in)
    (W00 := if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0) (y_anchor := valleyCoord T ω n r₀ c₀)
    (e_dir := e_dir) (x := x) (R := R_n) (R_big := Real.exp (deg.c_disk * x))
    (err_v := Real.exp (-(55 / 10000 : ℝ) * x)) (by positivity) hR_lt (Real.exp_pos _).le
    (by dsimp only [Z_in]; rw [hZ_match 0 (mem_closedBall_self (Real.exp_pos _).le), hZ0])
    (W.hZin_d.mono (ball_subset_ball hR_le_56)) hU_e hB_close
  exact ⟨hN_close, hA_props.1, hA_props.2, hA_real, hY_diff, hY_real, harc_bd⟩

/-- Factored pointwise sample matching & exact row speed for `build_anchor_arc_data`. -/
private lemma anchor_arc_sample_match {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hC : 0 < C) {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) {ω : T.Ω} {n r₀ c₀ r c : ℕ} {isP : Bool}
    {C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm C_B0 M₀ C₁ : ℝ}
    (hCtri1 : 1 ≤ C_tr_in) (hCB0 : 1 ≤ C_B0) (hC₁ : 2 ≤ C₁)
    (hr0_eq : (if isP then r else 0) = r₀) (hc0_eq : (if isP then 0 else c) = c₀)
    {u_poly : ℂ → ℂ} {Z_in_seq : ℂ → ℂ × ℂ}
    (W : GlobalMotionWitness F (ks (T.sub n)) (T.x_off n ω) T.lam
      C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm deg.c_disk deg.c_col deg.κ deg.q
      (T.mainOrb n r₀ c₀ ω) (T.mainH n r₀ c₀ ω) (T.mainVec n r₀ c₀ ω)
      (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω)
      (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω)
      (if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω)
      (if isP then T.axisP n ω else T.axisQ n ω)
      (if isP then T.pOnLeft else !T.pOnLeft) (if isP then !T.pOnLeft else T.pOnLeft) u_poly)
    (hrc_m : RowColValleyMatchAt T deg ω r c isP
      C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm n)
    (hpar_m : |(if isP then T.t_move n r c ω else T.s_move n r c ω)| ≤ 4)
    (hx1000 : 1000 ≤ T.x_off n ω) (hR4 : (4 : ℝ) ≤ Real.exp (deg.c_disk * T.x_off n ω) / 2)
    (h4_56 : (4 : ℝ) ≤ Real.exp ((5 / 6 : ℝ) * T.x_off n ω))
    (h5_2c : (5 : ℝ) < Real.exp (2 * deg.c_disk * T.x_off n ω))
    (hD_ge_x2 : T.x_off n ω / 2 ≤ T.D_band n ω)
    (hUinv_bd : eucOpNorm (valleyU T ω n)⁻¹ ≤ Real.exp (T.x_off n ω / 400))
    (h187_th : Real.sqrt 2 * Real.exp (T.x_off n ω / 400) * (16 * Real.exp (-(5 / 6 : ℝ) * T.x_off n ω)) * 4 * Real.sqrt 2 +
      Real.exp (T.x_off n ω) * Real.exp (T.x_off n ω / 400) * Real.exp (-187 * (T.x_off n ω / 2)) ≤
      Real.exp (-(1 / 2 : ℝ) * T.x_off n ω))
    (hdisp0 : ∃ m0 : ℤ, norm2 (F.phaseLift (ks (T.sub n)) (T.mainOrb n r₀ c₀ ω 0) + (m0 : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
      (F.sec (ks (T.sub n))).energy (T.mainOrb n r₀ c₀ ω 0) -
        (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) ≤ Real.exp (-(999 / 1000 : ℝ) * T.x_off n ω))
    (hdisprc : ∃ m1 : ℤ, norm2 (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m1 : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
      (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
        (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) ≤ Real.exp (-(999 / 1000 : ℝ) * T.x_off n ω))
    (hZ_match : ∀ w ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * T.x_off n ω)),
      W.out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * T.x_off n ω) : ℂ) * w) = Z_in_seq w)
    (hZ_im : ∀ t : ℝ, |t| < Real.exp ((5 / 6 : ℝ) * T.x_off n ω + (4 / 3 : ℝ) * ((2 - T.lam) / 1000) * T.x_off n ω) →
      (Z_in_seq t).1.im = 0 ∧ (Z_in_seq t).2.im = 0)
    (hh_n : 0 < h_mult (ks (T.sub n)) ∧ h_mult (ks (T.sub n)) < 1 ∧ (M₀ + 2) * h_mult (ks (T.sub n)) < C / 4)
    (hcons0 : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n r₀ c₀ ω) (T.mainH n r₀ c₀ ω) (T.mainVec n r₀ c₀ ω))
    (hcons' : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n r c ω) (T.mainH n r c ω) (T.mainVec n r c ω))
    (hord0 : if T.pOnLeft then T.extP_x n r₀ c₀ ω < T.dateP n r₀ c₀ ω ∧ T.dateP n r₀ c₀ ω < 0 ∧ 0 < T.extQ_x n r₀ c₀ ω
      else T.extQ_x n r₀ c₀ ω < 0 ∧ 0 < T.dateP n r₀ c₀ ω ∧ T.dateP n r₀ c₀ ω < T.extP_x n r₀ c₀ ω)
    (hdv0 : 1 / Real.sqrt 2 ≤ det2 (T.mainVec n r₀ c₀ ω (T.dateP n r₀ c₀ ω)) (T.axisP n ω))
    (hdv' : 1 / Real.sqrt 2 ≤ det2 (T.mainVec n r c ω (T.dateP n r c ω)) (T.axisP n ω))
    (hsb0 : ∀ t : ℤ, (F.sec (ks (T.sub n))).stepBound (T.mainOrb n r₀ c₀ ω t) ≤
      C_B0 * (2 + min ((t - T.extP_x n r₀ c₀ ω).natAbs : ℝ) ((t - T.extQ_x n r₀ c₀ ω).natAbs : ℝ)) ^ C_B0)
    (hend0 : ∀ t : ℤ, min (T.extP_x n r₀ c₀ ω) (T.extQ_x n r₀ c₀ ω) ≤ t → t ≤ max (T.extP_x n r₀ c₀ ω) (T.extQ_x n r₀ c₀ ω) →
      (min ((t - T.extP_x n r₀ c₀ ω).natAbs : ℝ) ((t - T.extQ_x n r₀ c₀ ω).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B0 - C_B0 ≤
        T.x_off n ω + T.mainH n r₀ c₀ ω t)
    (hshP0 : ∀ t : ℤ, min (min 0 (T.dateP n r₀ c₀ ω)) (T.extP_x n r₀ c₀ ω) ≤ t →
      t ≤ max (max 0 (T.dateP n r₀ c₀ ω)) (T.extP_x n r₀ c₀ ω) →
      ∀ s : ℤ, min (T.dateP n r₀ c₀ ω) t ≤ s → s ≤ max (T.dateP n r₀ c₀ ω) t →
        T.x_off n ω + T.mainH n r₀ c₀ ω t ≤ T.lam * (T.x_off n ω + T.mainH n r₀ c₀ ω s) + C_B0)
    (hqth_n : ∀ m : ℝ, T.x_off n ω / 6 ≤ m →
      (1 : ℝ) ≤ Real.exp (2 * ((2 - T.lam) / 1000) * m) ∧
      32 * 1 * (C_B0 * (2 + (C_B0 * (12 * m + 2 * C_B0)) ^ (5 / 4 : ℝ)) ^ C_B0) ^ 2 <
        Real.exp (4 * ((2 - T.lam) / 1000) * m) ∧
      (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
        Real.exp (-(m / 2)) ≤ 1 ∧
      2 + C_adj_in * Real.log (2 + m) ≤ m / 2)
    (hgc_emb : ∀ z ∈ F.goodCarrier (ks (T.sub n)), |(F.sec (ks (T.sub n))).energy z| < C / h_mult (ks (T.sub n)) + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x0 w0 : ℝ, |h_mult (ks (T.sub n)) * w0| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep (ks (T.sub n)) i ((x0 : ℂ), (w0 : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep (ks (T.sub n)) i ((x0 : ℂ), (w0 : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep (ks (T.sub n)) i ((x0 : ℂ), (w0 : ℂ))).1.im = 0 ∧
        F.sectionLiftStep (ks (T.sub n)) i (((x0 + 1 : ℝ) : ℂ), (w0 : ℂ)) =
          ((F.sectionLiftStep (ks (T.sub n)) i ((x0 : ℂ), (w0 : ℂ))).1 + 1,
           (F.sectionLiftStep (ks (T.sub n)) i ((x0 : ℂ), (w0 : ℂ))).2)))
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult (ks (T.sub n)) * w₁| < (3 / 2 : ℝ) * C → |h_mult (ks (T.sub n)) * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep (ks (T.sub n)) i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep (ks (T.sub n)) i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    (hsb_gc : ∀ z ∈ F.goodCarrier (ks (T.sub n)),
      let s := (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) z
      let s' := (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) ((F.sec (ks (T.sub n))).returnMap z)
      s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec (ks (T.sub n))).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹))
    (hback_n : ∀ z₀ ∈ F.goodCarrier (ks (T.sub n)), ∀ z₀' ∈ F.goodCarrier (ks (T.sub n)),
      let k := ks (T.sub n); let z₁ := (F.sec k).returnMap z₀; let z₁' := (F.sec k).returnMap z₀'; let Bz := (F.sec k).stepBound z₀
      (F.sec k).sheet z₁' = (F.sec k).sheet z₁ → ∀ (m₁ : ℤ) (du' dv' : ℝ),
        F.phaseLift k z₁' + (m₁ : ℝ) = F.phaseLift k z₁ + du' → (F.sec k).energy z₁' = (F.sec k).energy z₁ + dv' →
        du' ^ 2 + dv' ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 →
        ∃ ζ : ℂ × ℂ, ζ.1.im = 0 ∧ ζ.2.im = 0 ∧ ζ.1.re ^ 2 + ζ.2.re ^ 2 < Bz⁻¹ ^ 2 ∧
          centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) ∧ (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
          (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧ ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re)
    (hgerm_gc : ∀ z ∈ F.goodCarrier (ks (T.sub n)),
      let k := ks (T.sub n); let Bz := (F.sec k).stepBound z; let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ, F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ, let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z; let dv := (F.sec k).energy z' - (F.sec k).energy z
        du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
        ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r)
    (hfd_zero_rc : ∀ t : ℤ, ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω t)) (0, 0) w =
        matAppComplex ((F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r c ω t)) w)
    (hsh_P : isP = true → (F.sec (ks (T.sub n))).sheet (T.mainOrb n r c ω (T.dateP n r₀ c₀ ω)) =
      (F.sec (ks (T.sub n))).sheet (T.mainOrb n r₀ c₀ ω (T.dateP n r₀ c₀ ω)))
    (hdisp_P : isP = true → ∃ m_turn : ℤ,
      (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω (T.dateP n r₀ c₀ ω)) + (m_turn : ℝ) -
          F.phaseLift (ks (T.sub n)) (T.mainOrb n r₀ c₀ ω (T.dateP n r₀ c₀ ω)),
        (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω (T.dateP n r₀ c₀ ω)) -
          (F.sec (ks (T.sub n))).energy (T.mainOrb n r₀ c₀ ω (T.dateP n r₀ c₀ ω))) =
        (Real.exp (-(T.mainH n r₀ c₀ ω (T.dateP n r₀ c₀ ω)) - T.x_off n ω) * T.t_move n r c ω /
          det2 (T.mainVec n r₀ c₀ ω (T.dateP n r₀ c₀ ω)) (T.axisP n ω)) • T.axisP n ω)
    (hdateP_eq : isP = true → T.dateP n r c ω = T.dateP n r₀ c₀ ω) :
    let x := T.x_off n ω; let k := ks (T.sub n)
    let a := if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω
    let param := if isP then T.t_move n r c ω else T.s_move n r c ω
    let Z_in := fun t => W.out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
    let Y_arc := fun t => ofReal2 (valleyCoord T ω n r₀ c₀) + (Real.exp x : ℂ) • matAppComplex (valleyU T ω n)⁻¹ (Z_in t)
    let T_az := fun t => (W.L_Jz t).comp (W.L_aJ t)
    norm2C (Y_arc (param : ℂ) - ofReal2 (valleyCoord T ω n r c)) ≤
      (if isP then 0 else Real.exp (-(1 / 2 : ℝ) * x)) ∧
    (if isP then
      ((deriv Y_arc (param : ℂ)).1.re, (deriv Y_arc (param : ℂ)).2.re) =
        valleyAlpha T ω n r c • valleyV T ω n r c
    else True) ∧
    (∃ M_T : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ w : ℂ × ℂ, T_az (param : ℂ) w = matAppComplex M_T w) ∧
      eucOpNorm (M_T - transferMat (F.sec k).returnDeriv (T.mainOrb n r c ω) a 0) ≤
        (if isP then 0 else Real.exp (-150 * T.D_band n ω))) := by
  intro x k a param Z_in Y_arc T_az
  have hR_lt : Real.exp (deg.c_disk * x) / 2 < Real.exp (deg.c_disk * x) := by linarith only [Real.exp_pos (deg.c_disk * x)]
  have hR_le_45 : Real.exp (deg.c_disk * x) ≤ Real.exp ((4 / 5 : ℝ) * x) :=
    Real.exp_le_exp.mpr (by nlinarith only [deg.hc_lt, hx1000])
  have hR_le_56 : Real.exp (deg.c_disk * x) ≤ Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * deg.κ * x) :=
    Real.exp_le_exp.mpr (by nlinarith only [deg.hc_lt, deg.hκ_pos, hx1000])
  have hrc_m' := hrc_m
  dsimp only [RowColValleyMatchAt] at hrc_m'
  rw [hr0_eq, hc0_eq] at hrc_m'
  have hrc_inst := hrc_m' W.out_out W.s_a W.out_in W.L_aJ W.L_Jz W.U_az W.hsa_eq W.hin_last
    (fun y hy => ⟨(W.hreal y hy).2.2.1, (W.hreal y hy).2.2.2.1, (W.hreal y hy).2.2.2.2.2.2.1⟩)
    (fun t ht => by
      have hp := W.hpt t ht; have hb := W.hblk t ht
      refine ⟨hp.1, hp.2.1, hp.2.2.2.2.1, ?_, hp.2.2.2.2.2.2, hb.1, hb.2⟩
      have hsub_t : (Real.exp (-x) : ℂ) • ((W.L_Jz t).comp (W.L_aJ t)) (eucCompC (deriv (W.out_out.u_arm a) t)) =
          (Real.exp (-x) : ℂ) • ((W.L_Jz t).comp (W.L_aJ t)) (eucCompC (deriv (W.out_out.u_arm a) t) + u_poly t • deriv (W.out_out.u_arm a) t) -
          ((Real.exp (-2 * x) : ℂ) * u_poly t) • ((Real.exp x : ℂ) • deriv Z_in t) := by
        rw [map_add, map_smul, smul_add, smul_smul,
          show ((W.L_Jz t).comp (W.L_aJ t)) (deriv (W.out_out.u_arm a) t) = deriv Z_in t from hp.1, smul_smul,
          show ((Real.exp (-2 * x) : ℂ) * u_poly t) * (Real.exp x : ℂ) = (Real.exp (-x) : ℂ) * u_poly t by
            rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring]
        ext <;> simp
      have h1' : (Real.exp (-x) : ℂ) • ((W.L_Jz t).comp (W.L_aJ t))
          (eucCompC (deriv (W.out_out.u_arm a) t) + u_poly t • deriv (W.out_out.u_arm a) t) =
          (Step3.det2C (ofReal2 (T.mainVec n r₀ c₀ ω 0)) ((Real.exp x : ℂ) • deriv Z_in t))⁻¹ • ofReal2 (T.mainVec n r₀ c₀ ω 0) +
          ((Real.exp (-2 * x) : ℂ) * (W.U_az t + u_poly t)) • ((Real.exp x : ℂ) • deriv Z_in t) := hp.2.2.2.2.2.1
      change (Real.exp (-x) : ℂ) • ((W.L_Jz t).comp (W.L_aJ t)) (eucCompC (deriv (W.out_out.u_arm a) t)) =
        (Step3.det2C (ofReal2 (T.mainVec n r₀ c₀ ω 0)) ((Real.exp x : ℂ) • deriv Z_in t))⁻¹ • ofReal2 (T.mainVec n r₀ c₀ ω 0) +
        ((Real.exp (-2 * x) : ℂ) * W.U_az t) • ((Real.exp x : ℂ) • deriv Z_in t)
      rw [hsub_t, h1']; ext <;> simp <;> ring)
  obtain ⟨m_rel, hm_rel, hm_rel_bd⟩ := hrc_inst.2.1
  have hsmall : ∀ u : ℝ, u ≤ Real.exp (-(999 / 1000 : ℝ) * x) → u < 1 / 4 := fun u hu => by
    refine hu.trans_lt ?_
    have := Real.add_one_le_exp ((999 / 1000 : ℝ) * x)
    rw [show -(999 / 1000 : ℝ) * x = -((999 / 1000 : ℝ) * x) by ring, Real.exp_neg, inv_eq_one_div,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith only [this, hx1000]
  have hdisp_r0 : norm2 (valleyDisp T ω n r₀ c₀) < 1 / 4 := by
    obtain ⟨m0, hm0⟩ := hdisp0
    rw [valleyDisp_eq_of_norm2_lt T ((hsmall _ hm0).trans (by norm_num))]
    exact hsmall _ hm0
  have hdisp_rc : norm2 (valleyDisp T ω n r c) < 1 / 4 := by
    obtain ⟨m1, hm1'⟩ := hdisprc
    rw [valleyDisp_eq_of_norm2_lt T ((hsmall _ hm1').trans (by norm_num))]
    exact hsmall _ hm1'
  have hdisp_rel : valleyDisp T ω n r c - valleyDisp T ω n r₀ c₀ =
      (F.phaseLift k (T.mainOrb n r c ω 0) + (m_rel : ℝ) - F.phaseLift k (T.mainOrb n r₀ c₀ ω 0),
       (F.sec k).energy (T.mainOrb n r c ω 0) - (F.sec k).energy (T.mainOrb n r₀ c₀ ω 0)) :=
    valleyDisp_sub_eq_of_norm2_lt T hdisp_r0 hdisp_rc
      (hsmall _ (hm_rel_bd.trans (Real.exp_le_exp.mpr (by linarith only [hx1000]))))
  have hpar_im : (Z_in (param : ℂ)).1.im = 0 ∧ (Z_in (param : ℂ)).2.im = 0 := by
    have hcb : (param : ℂ) ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * x)) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      linarith only [hpar_m, hR4, hR_lt, hR_le_45]
    dsimp only [Z_in]; rw [hZ_match (param : ℂ) hcb]
    exact hZ_im param (by rw [← deg.hκ_eq]; linarith only [hpar_m, hR4, hR_lt, hR_le_56])
  let z_re : ℝ × ℝ := ((Z_in (param : ℂ)).1.re, (Z_in (param : ℂ)).2.re)
  have hZ_ofRe : Z_in (param : ℂ) = ofReal2 z_re := by
    ext <;> apply Complex.ext <;> simp [ofReal2, z_re, hpar_im.1, hpar_im.2]
  have hY_diff_rc : norm2C (Y_arc (param : ℂ) - ofReal2 (valleyCoord T ω n r c)) ≤
      (if isP then 0 else Real.exp (-(1 / 2 : ℝ) * x)) := by
    have hsub_Y : Y_arc (param : ℂ) - ofReal2 (valleyCoord T ω n r c) =
        ofReal2 (matApp (valleyU T ω n)⁻¹ (Real.exp x • (z_re - (valleyDisp T ω n r c - valleyDisp T ω n r₀ c₀)))) := by
      dsimp only [Y_arc, valleyCoord]
      rw [hZ_ofRe, matAppComplex_ofReal2]
      ext <;> simp [ofReal2, matApp] <;> ring
    rw [hsub_Y, norm2C_ofReal2, matApp_smul, norm2_smul, abs_of_pos (Real.exp_pos _), hdisp_rel,
      show norm2 (matApp (valleyU T ω n)⁻¹ (z_re - (F.phaseLift k (T.mainOrb n r c ω 0) + (m_rel : ℝ) - F.phaseLift k (T.mainOrb n r₀ c₀ ω 0),
          (F.sec k).energy (T.mainOrb n r c ω 0) - (F.sec k).energy (T.mainOrb n r₀ c₀ ω 0)))) =
        norm2 (matApp (valleyU T ω n)⁻¹ ((F.phaseLift k (T.mainOrb n r c ω 0) + (m_rel : ℝ) - F.phaseLift k (T.mainOrb n r₀ c₀ ω 0),
          (F.sec k).energy (T.mainOrb n r c ω 0) - (F.sec k).energy (T.mainOrb n r₀ c₀ ω 0)) - z_re)) by
        unfold norm2 normSq2; congr 1; simp [matApp]; ring]
    cases isP
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm_rel ⊢
      have hpos_term : 0 ≤ Real.sqrt 2 * Real.exp (x / 400) * (16 * Real.exp (-(5 / 6 : ℝ) * x)) * 4 * Real.sqrt 2 := by positivity
      calc Real.exp x * norm2 (matApp (valleyU T ω n)⁻¹ _)
          ≤ Real.exp x * (eucOpNorm (valleyU T ω n)⁻¹ * norm2 _) :=
            mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm _ _) (Real.exp_pos _).le
        _ ≤ Real.exp x * (Real.exp (x / 400) * Real.exp (-187 * (x / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hUinv_bd (hm_rel.trans (Real.exp_le_exp.mpr (by linarith only [hD_ge_x2])))
              (Real.sqrt_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp x * Real.exp (x / 400) * Real.exp (-187 * (x / 2)) := by ring
        _ ≤ Real.exp (-(1 / 2 : ℝ) * x) := by linarith only [h187_th, hpos_term]
    · simp only [↓reduceIte] at hm_rel ⊢
      calc Real.exp x * norm2 (matApp (valleyU T ω n)⁻¹ _)
          ≤ Real.exp x * (eucOpNorm (valleyU T ω n)⁻¹ * norm2 _) :=
            mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm _ _) (Real.exp_pos _).le
        _ ≤ Real.exp x * (eucOpNorm (valleyU T ω n)⁻¹ * 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_rel (eucOpNorm_nonneg _)) (Real.exp_pos _).le
        _ = 0 := by ring
  refine ⟨hY_diff_rc, ?_, hrc_inst.2.2.1⟩
  cases isP
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte] at hr0_eq hc0_eq hpar_m ⊢
    have hpar_mem_g : (param : ℂ) ∈ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x)) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; dsimp only [param]; simp only [↓reduceIte]; linarith only [hpar_m, h5_2c]
    have hZin_da : DifferentiableAt ℂ Z_in (param : ℂ) :=
      W.hZin_d.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; dsimp only [param]; simp only [↓reduceIte]; linarith only [hpar_m, hR4, hR_lt, hR_le_56]))
    have hspd := exact_row_speed_at_param (U_inv := (valleyU T ω n)⁻¹) (y_anchor := valleyCoord T ω n r₀ c₀)
      F W.out_in (W.L_Jz (param : ℂ))
      hC hh_n.1 hh_n.2.1 hh_n.2.2 hC₁ T.lam_ge_one T.lam_lt_two (by linarith only [hCtri1]) hCB0 hx1000
      hpar_m h4_56 hcons0 hcons' hord0 W.hin_last hdv0 (by rw [← hdateP_eq rfl]; exact hdv')
      hsb0 hend0 hshP0 hqth_n hgc_emb hper_cyl hinj_cyl hsb_gc hback_n hgerm_gc
      hfd_zero_rc (hsh_P rfl) (hdisp_P rfl) hZin_da hpar_im (W.hblk (param : ℂ) hpar_mem_g).2
    have hα_eq : Real.exp (T.mainH n r c ω (T.dateP n r₀ c₀ ω) - T.mainH n r₀ c₀ ω (T.dateP n r₀ c₀ ω)) *
        (det2 (T.mainVec n r c ω (T.dateP n r₀ c₀ ω)) (T.axisP n ω) /
          det2 (T.mainVec n r₀ c₀ ω (T.dateP n r₀ c₀ ω)) (T.axisP n ω)) = valleyAlpha T ω n r c := by
      unfold valleyAlpha; rw [hdateP_eq rfl, ← hr0_eq, ← hc0_eq]
    have hV_eq : matApp (valleyU T ω n)⁻¹ (matApp (transferMat (F.sec k).returnDeriv (T.mainOrb n r c ω) (T.dateP n r₀ c₀ ω) 0)
        ((Real.exp (-(T.mainH n r c ω (T.dateP n r₀ c₀ ω))) / det2 (T.mainVec n r c ω (T.dateP n r₀ c₀ ω)) (T.axisP n ω)) •
          T.axisP n ω)) = valleyV T ω n r c := by
      unfold valleyV valleyWP; rw [hdateP_eq rfl]
    dsimp only at hspd
    simp only [↓reduceIte] at hspd
    rw [hα_eq, hV_eq] at hspd
    exact hspd

/-- Constructs `AnchorArcData` for any row anchor `(idx + 1, 0)` (`isP = true`) or column anchor
`(0, idx + 1)` (`isP = false`) with `idx < M_idx`. -/
theorem build_anchor_arc_data {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hR23 : RegularProfilesProp) (hDp_pos : 0 < D_plus) (hDm_pos : 0 < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {idx : ℕ} (hidx : idx < M_idx) (isP : Bool) :
    Nonempty (AnchorArcData T deg M_idx ω idx isP) := by
  let r₀ := if isP then idx + 1 else 0
  let c₀ := if isP then 0 else idx + 1
  have hr₀ : r₀ ≤ M_idx := by dsimp only [r₀]; split <;> omega
  have hc₀ : c₀ ≤ M_idx := by dsimp only [c₀]; split <;> omega
  have hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0) :=
    (h_mult_tendsto_zero hSplit).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_lim (Eventually.of_forall hks_pos))
  -- 1. Build exterior arm sequence `EA`
  have hEA_ex : ∃ EA : ExteriorArmSeq F,
      (EA.S.D_plus = D_plus ∧ EA.S.D_minus = D_minus) ∧
      EA.S.ks = (fun n => ks (T.sub n)) ∧
      EA.S.orb = (fun n => T.mainOrb n r₀ c₀ ω) ∧
      EA.S.o_ext = (fun n => if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω) ∧
      EA.S.inwardFwd = (if isP then T.pOnLeft else !T.pOnLeft) ∧
      EA.S.s₀ = (if isP then T.sP idx ω else T.sQ idx ω) ∧
      EA.A = (if isP then T.P_mark idx ω else T.Q_mark idx ω).label.scale ∧
      EA.d = (if isP then T.P_mark idx ω else T.Q_mark idx ω).label.schedule ∧
      EA.i_sched.val = (if isP then T.P_mark idx ω else T.Q_mark idx ω).point.1.val ∧
      EA.E_ang = (if isP then T.P_mark idx ω else T.Q_mark idx ω).E ∧
      EA.Y_ang = (if isP then T.P_mark idx ω else T.Q_mark idx ω).Y ∧
      (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)) =
        canonicalRadianLift (if isP then T.P_mark idx ω else T.Q_mark idx ω).point.2 ∧
      EA.H = (fun n t => T.mainH n r₀ c₀ ω t + T.x_off n ω) ∧
      EA.armLen = (fun n => ((if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) -
        (if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω)).natAbs) ∧
      EA.v_J = (fun n => if isP then T.axisP n ω else T.axisQ n ω) ∧
      EA.d_J = (fun n => det2 (T.mainVec n r₀ c₀ ω (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω))
        (if isP then T.axisP n ω else T.axisQ n ω)) := by
    cases isP
    · obtain ⟨EA, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _⟩ :=
        colAnchorExteriorArmSeq T hR23 hDp_pos hks_pos hks_lim hh_lim hDp hDm hω hidx
      exact ⟨EA, ⟨h1, h2⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    · obtain ⟨EA, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _⟩ :=
        rowAnchorExteriorArmSeq T hR23 hDp_pos hks_pos hks_lim hh_lim hDp hDm hω hidx
      exact ⟨EA, ⟨h1, h2⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  obtain ⟨EA, hEA_D, hEA_ks, hEA_orb, hEA_o, hEA_fwd, hEA_s₀, hEA_A, hEA_d_sched, hEA_i_sched,
    hEA_E, hEA_Y, hEA_lift, hEA_H, hEA_arm, hEA_v, hEA_d⟩ := hEA_ex
  have hA_pos : 0 < EA.A := by
    rw [hEA_A]; cases isP
    · have hlab := hω.labels.2.2.2 idx
      have hs : 0 < |T.sQ idx ω| := abs_pos.mpr hlab.1
      rcases hlab.2.2.2.2 with hA | hA <;> (simp only [Bool.false_eq_true, ↓reduceIte, hA]; positivity)
    · have hlab := hω.labels.2.2.1 idx
      have hs : 0 < |T.sP idx ω| := abs_pos.mpr hlab.1
      rcases hlab.2.2.2.2 with hA | hA <;> (simp only [↓reduceIte, hA]; positivity)
  -- 2. Exterior curve convergence & anchor outer shear `U_o` on `openBox 4 r₀_box`
  obtain ⟨u_ext, u_canon, hcanon_diff, hcanon_real, hunif, _, harm_full⟩ :=
    exterior_curve_full_convergence hC EA
  have hqκ3 : 3 < ((deg.q + 1 : ℕ) : ℝ) * ((2 - T.lam) / 1000) := by
    push_cast; rw [← deg.hκ_eq]; linarith [deg.hqκ]
  obtain ⟨r₀_box, M_bd, U_o, L_ao, hr₀_pos, hr₀_le2, hMbd_nn, hUo_ev, hUo_unif, hUo'_unif⟩ :=
    anchor_outer_shear_convergence hC T hR23 hω hr₀ hc₀ isP EA hA_pos
      hEA_ks hEA_orb hEA_o hEA_fwd hEA_H hEA_arm hEA_v hEA_d
      hcanon_diff hcanon_real hunif harm_full deg.hq_ge4 hqκ3 (by norm_num : (0 : ℝ) < 4)
  -- 3. Global motion at `a_n` with `u_poly n := taylorPolyZero (U_o n) deg.q`
  let u_poly : ℕ → ℂ → ℂ := fun n => taylorPolyZero (U_o n) deg.q
  have hup_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (u_poly n) (ball (0 : ℂ) (Real.exp (2 * deg.c_disk * T.x_off n ω))) :=
    hUo_ev.mono fun n hn => (taylorPolyZero_real_and_bound (by norm_num : (0 : ℝ) < 4) hr₀_pos
      (Real.exp_pos _).le hn.1 hn.2.1 hn.2.2.2.2).1.differentiableOn
  have hup_real : ∀ᶠ n in atTop, ∀ y : ℝ, |y| < Real.exp (2 * deg.c_disk * T.x_off n ω) → (u_poly n y).im = 0 :=
    hUo_ev.mono fun n hn y _ => (taylorPolyZero_real_and_bound (by norm_num : (0 : ℝ) < 4) hr₀_pos
      (Real.exp_pos _).le hn.1 hn.2.1 hn.2.2.2.2).2.1 y
  have hup_bd : ∀ᶠ n in atTop, ∀ R_bd : ℝ, 0 < R_bd → R_bd < Real.exp (2 * deg.c_disk * T.x_off n ω) →
      ∀ t ∈ closedBall (0 : ℂ) R_bd,
        ‖u_poly n t‖ ≤ ((deg.q + 1 : ℕ) : ℝ) * Real.exp (4 * (T.x_off n ω / 100)) * (max 1 R_bd) ^ deg.q :=
    hUo_ev.mono fun n hn R_bd hR_pos _ t ht =>
      (taylorPolyZero_real_and_bound (by norm_num : (0 : ℝ) < 4) hr₀_pos
        (Real.exp_pos _).le hn.1 hn.2.1 hn.2.2.2.2).2.2 R_bd hR_pos t ht
  obtain ⟨C_tr_out, C_adj_out, M_cut_out, C_tr_in, C_adj_in, M_cut_in, C_W, C_B_gm,
    hCtro1, _, _, hCtri1, _, _, _, _, hgm_ev⟩ :=
    global_motion_at_a_and_N T hks_pos hks_lim hω deg hr₀ hc₀ isP u_poly hup_diff hup_real hup_bd
  obtain ⟨C_Win, _, _, _, Z_in_seq, hCWin1, _, _, _, hinner_ev⟩ :=
    inner_arm_B_z_bounds T hks_pos hks_lim hω hr₀ hc₀ isP
  -- 4. Single-level `Classical.choice` witness
  let W_type : ℕ → Type := fun n =>
    GlobalMotionWitness F (ks (T.sub n)) (T.x_off n ω) T.lam
      C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm deg.c_disk deg.c_col deg.κ deg.q
      (T.mainOrb n r₀ c₀ ω) (T.mainH n r₀ c₀ ω) (T.mainVec n r₀ c₀ ω)
      (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω)
      (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω)
      (if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω)
      (if isP then T.axisP n ω else T.axisQ n ω)
      (if isP then T.pOnLeft else !T.pOnLeft) (if isP then !T.pOnLeft else T.pOnLeft) (u_poly n)
  have hW_ev : ∀ᶠ n in atTop, Nonempty (W_type n) :=
    hgm_ev.mono fun n hn => by
      obtain ⟨out_out, s_a, out_in, L_aJ, L_Jz, U_az, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h14⟩ := hn
      exact ⟨⟨out_out, s_a, out_in, L_aJ, L_Jz, U_az, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h14⟩⟩
  let u_a_fn : ℕ → ℂ → ℂ × ℂ := fun n => if h : Nonempty (W_type n) then (Classical.choice h).out_out.u_arm (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω) else fun _ => (0, 0)
  let Z_in_fn : ℕ → ℂ → ℂ × ℂ := fun n => if h : Nonempty (W_type n) then fun t => (Classical.choice h).out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * T.x_off n ω) : ℂ) * t) else fun _ => (0, 0)
  let T_az_fn : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun n => if h : Nonempty (W_type n) then fun t => ((Classical.choice h).L_Jz t).comp ((Classical.choice h).L_aJ t) else fun _ => 0
  let U_az_fn : ℕ → ℂ → ℂ := fun n => if h : Nonempty (W_type n) then (Classical.choice h).U_az else fun _ => 0
  let D_0_fn : ℕ → ℂ → ℂ × ℂ := fun n t => eucCompC (deriv (u_a_fn n) t)
  let D_1_fn : ℕ → ℂ → ℂ × ℂ := fun n t => D_0_fn n t + u_poly n t • deriv (u_a_fn n) t
  let N_vec_fn : ℕ → ℂ → ℂ × ℂ := fun n t => T_az_fn n t (D_1_fn n t)
  let Y_arc_fn : ℕ → ℂ → ℂ × ℂ := fun n t =>
    ofReal2 (valleyCoord T ω n r₀ c₀) + (Real.exp (T.x_off n ω) : ℂ) • matAppComplex (valleyU T ω n)⁻¹ (Z_in_fn n t)
  let A_fn : ℕ → ℂ → ℂ := fun n t => (Real.exp (2 * T.x_off n ω) : ℂ) * F_C_ratio (valleyE0 T ω n) (N_vec_fn n t)
  -- 5. Gather eventual bounds
  have hanc_coord : ∀ᶠ n in atTop,
      norm2 (valleyCoord T ω n r₀ c₀ - (if isP then (0, T.s_move n (idx + 1) 0 ω) else (T.t_move n 0 (idx + 1) ω, 0))) ≤
        Real.exp (-(4 / 1000 : ℝ) * T.x_off n ω) := by
    have hac := anchor_valleyCoord_close hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
    dsimp only [r₀, c₀]; split
    · exact hac.1 idx hidx
    · exact hac.2 idx hidx
  have heq12_ev := eq12_full_sequence_for_any_witness hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
    hr₀ hc₀ isP 4 C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in
  have hfr_ev := (valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le).1
  have hcomp_ev := all_entries_valley_comparison hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
  have hth_ev := (goodOmega_x_off_top hω).1.eventually (arc_thresholds hCWin1 deg.hc_pos deg.hc_lt deg.hqc_lt)
  have hrc_all : ∀ᶠ n in atTop, ∀ m ∈ Finset.Icc 1 M_idx,
      RowColValleyMatchAt T deg ω (if isP then r₀ else m) (if isP then m else c₀) isP
        C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm n ∧
      |(if isP then T.t_move n (if isP then r₀ else m) (if isP then m else c₀) ω
        else T.s_move n (if isP then r₀ else m) (if isP then m else c₀) ω)| ≤ 4 := by
    rw [Filter.eventually_all_finset]
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M_idx := (Finset.mem_Icc.mp hm).2
    have hr_m : (if isP then r₀ else m) ≤ M_idx := by split <;> assumption
    have hc_m : (if isP then m else c₀) ≤ M_idx := by split <;> assumption
    have hpar_m : ∀ᶠ n in atTop,
        |(if isP then T.t_move n (if isP then r₀ else m) (if isP then m else c₀) ω
          else T.s_move n (if isP then r₀ else m) (if isP then m else c₀) ω)| ≤ 4 := by
      have hm_lim := hω.moves (if isP then r₀ else m) hr_m (if isP then m else c₀) hc_m
      have hint := hω.intervals
      cases isP
      · have hlim := hm_lim.1 hm1
        have hlt3 : |T.s_pos (m - 1) ω| < 3 := abs_lt.mpr ⟨by linarith [(hint.2.2.2.2.2.2.1 (m - 1)).1, hint.1],
          by linarith [(hint.2.2.2.2.2.2.1 (m - 1)).2, hint.2.2.1]⟩
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
        rw [Real.dist_eq] at hn; simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢
        have := abs_sub_abs_le_abs_sub (T.s_move n m c₀ ω) (T.s_pos (m - 1) ω); linarith
      · have hlim := hm_lim.2.1 hm1
        have hlt3 : |T.t_pos (m - 1) ω| < 3 := abs_lt.mpr ⟨by linarith [(hint.2.2.2.2.2.2.2 (m - 1)).1, hint.2.2.2.1],
          by linarith [(hint.2.2.2.2.2.2.2 (m - 1)).2, hint.2.2.2.2.2.1]⟩
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
        rw [Real.dist_eq] at hn; simp only [↓reduceIte] at hn ⊢
        have := abs_sub_abs_le_abs_sub (T.t_move n r₀ m ω) (T.t_pos (m - 1) ω); linarith
    exact (row_col_valley_match_at_anchor hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
      hr_m hc_m isP C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B_gm
      (by linarith) (by linarith)).and hpar_m
  obtain ⟨C_B0, _, n₀, hCB0, _, hlaw⟩ := hω.array_laws
  have hks_sub_pos : ∀ n, 0 < ks (T.sub n) := fun n => hks_pos (T.sub n)
  have hks_sub_lim0 : Tendsto (fun n => ks (T.sub n)) atTop (𝓝 0) := hks_lim.comp T.strictMono_sub.tendsto_atTop
  have hks_sub_lim : Tendsto (fun n => ks (T.sub n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_sub_lim0 (Eventually.of_forall hks_sub_pos)
  obtain ⟨M₀, _, hfc_ev⟩ := F.flat_chart
  obtain ⟨C₁, _, hC₁, _, hsb_ev⟩ := F.stepBound_tail
  obtain ⟨_, _, _, _, _, hgerm_ev⟩ := F.analytic_germs
  have hback_ev := real_orbit_step_backward hSplit hC F hks_sub_pos hks_sub_lim0
    (hDp.comp T.strictMono_sub.tendsto_atTop) (hDm.comp T.strictMono_sub.tendsto_atTop)
  have hh_ev : ∀ᶠ n in atTop,
      0 < h_mult (ks (T.sub n)) ∧ h_mult (ks (T.sub n)) < 1 ∧ (M₀ + 2) * h_mult (ks (T.sub n)) < C / 4 := by
    have hhz : Tendsto (fun n => h_mult (ks (T.sub n))) atTop (𝓝 0) := (h_mult_tendsto_zero hSplit).comp hks_sub_lim
    have hpos : ∀ᶠ n in atTop, 0 < h_mult (ks (T.sub n)) := hks_sub_lim.eventually hSplit.pos_h
    have h1 := hhz.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1))
    have h2 := hhz.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < C / (4 * (max M₀ 0 + 2))))
    filter_upwards [hpos, h1, h2] with n hp hlt1 hlt2
    refine ⟨hp, hlt1, ?_⟩
    have hm : 0 < max M₀ 0 + 2 := by linarith [le_max_right M₀ 0]
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (max M₀ 0 + 2))).mp hlt2
    nlinarith [le_max_left M₀ 0]
  have hq_th_ev : ∀ᶠ n in atTop,
      ∀ m : ℝ, T.x_off n ω / 6 ≤ m →
        (1 : ℝ) ≤ Real.exp (2 * ((2 - T.lam) / 1000) * m) ∧
        32 * 1 * (C_B0 * (2 + (C_B0 * (12 * m + 2 * C_B0)) ^ (5 / 4 : ℝ)) ^ C_B0) ^ 2 <
          Real.exp (4 * ((2 - T.lam) / 1000) * m) ∧
        (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
          Real.exp (-(m / 2)) ≤ 1 ∧
        2 + C_adj_in * Real.log (2 + m) ≤ m / 2 := by
    have hx_th := (row_col_thresholds (lam := T.lam) (C_B := C_B0)
      (C_tr_out := C_tr_out) (C_adj_out := C_adj_out) (C_tr_in := C_tr_in) (C_adj_in := C_adj_in)
      (R_mv := 4) 0 T.lam_ge_one T.lam_lt_two hCB0 (by linarith) (by linarith) (by norm_num)).2
    filter_upwards [(goodOmega_x_off_top hω).1.eventually hx_th] with n hn
    exact hn.2.2.2.2.2.2.1
  have hR5_ev : ∀ᶠ n in atTop,
      (5 : ℝ) ≤ Real.exp (4 * ((2 - T.lam) / 1000) * (T.x_off n ω / 100 - C_B0)) ∧
      (4 : ℝ) ≤ Real.exp ((5 / 6 : ℝ) * T.x_off n ω) ∧
      (5 : ℝ) < Real.exp (2 * deg.c_disk * T.x_off n ω) ∧
      0 ≤ T.x_off n ω / 100 - C_B0 := by
    have ht1 : Tendsto (fun x : ℝ => Real.exp (4 * ((2 - T.lam) / 1000) * (x / 100 - C_B0))) atTop atTop := by
      have hlin : Tendsto (fun x : ℝ => x / 100 + -C_B0) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-C_B0) (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 100))
      exact (Real.tendsto_exp_atTop.comp (hlin.const_mul_atTop (by linarith [T.lam_lt_two] : 0 < 4 * ((2 - T.lam) / 1000)))).congr
        fun x => by simp only [Function.comp_def, sub_eq_add_neg]
    have ht2 := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 6))
    have ht3 := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith [deg.hc_pos] : 0 < 2 * deg.c_disk))
    filter_upwards [(goodOmega_x_off_top hω).1.eventually ((ht1.eventually (eventually_ge_atTop 5)).and
      ((ht2.eventually (eventually_ge_atTop 4)).and ((ht3.eventually (eventually_gt_atTop 5)).and (eventually_ge_atTop (100 * C_B0)))))] with n hn
    exact ⟨hn.1, hn.2.1, hn.2.2.1, by linarith only [hn.2.2.2]⟩
  refine ⟨⟨EA, hEA_D, hEA_ks, hEA_orb, (by rw [hEA_o]; funext n; dsimp only [r₀, c₀]; split <;> rfl), hEA_fwd,
    hEA_s₀, hEA_A, hEA_d_sched, hEA_i_sched, hEA_E, hEA_Y, hEA_lift, hEA_H,
    (by rw [hEA_arm]; funext n; dsimp only [r₀, c₀]; split <;> rfl), hEA_v,
    (by rw [hEA_d]; funext n; dsimp only [r₀, c₀]; split <;> rfl), hA_pos, u_ext, u_canon, hcanon_diff,
    hcanon_real, hunif, harm_full, r₀_box, M_bd, hr₀_pos, hr₀_le2, hMbd_nn, U_o, L_ao, hUo_unif, hUo'_unif,
    C_tr_out, C_adj_out, M_cut_out, C_tr_in, C_adj_in, M_cut_in, Z_in_fn, Y_arc_fn, u_a_fn,
    D_0_fn, D_1_fn, T_az_fn, N_vec_fn, U_az_fn, A_fn, fun _ _ => rfl, fun _ _ => rfl, hanc_coord, ?_⟩⟩
  filter_upwards [eventually_ge_atTop n₀, hUo_ev, hW_ev, hinner_ev, heq12_ev, hfr_ev, hcomp_ev,
    hth_ev, hrc_all, harm_full 5 (by norm_num), hR5_ev, hq_th_ev,
    hks_sub_lim.eventually hfc_ev, hks_sub_lim.eventually hsb_ev, hks_sub_lim.eventually hgerm_ev,
    hback_ev, hh_ev] with
    n hn hUo_n hW_n hinner_n heq12_n hfr_n hcomp_n hth_n hrc_n harm5_n hR5_n hqth_n
    hfc_n hsb_n hgerm_n hback_n hh_n
  let W := Classical.choice hW_n
  have hua_eq : u_a_fn n = W.out_out.u_arm (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω) := by
    dsimp only [u_a_fn, W]; simp only [hW_n, ↓reduceDIte]
  have hZin_eq : Z_in_fn n = fun t => W.out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * T.x_off n ω) : ℂ) * t) := by
    dsimp only [Z_in_fn, W]; simp only [hW_n, ↓reduceDIte]
  have hTaz_eq : T_az_fn n = fun t => (W.L_Jz t).comp (W.L_aJ t) := by
    dsimp only [T_az_fn, W]; simp only [hW_n, ↓reduceDIte]
  have hUaz_eq : U_az_fn n = W.U_az := by
    dsimp only [U_az_fn, W]; simp only [hW_n, ↓reduceDIte]
  let x := T.x_off n ω; let k := ks (T.sub n)
  let orb := T.mainOrb n r₀ c₀ ω; let h := T.mainH n r₀ c₀ ω; let e := T.mainVec n r₀ c₀ ω
  let J := if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω
  let a := if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω
  let o := if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω
  let k_a := (a - o).natAbs
  have hL := hlaw n hn
  have hrc0 := hL.cell r₀ hr₀ c₀ hc₀
  have hcomp_anc := hcomp_n r₀ hr₀ c₀ hc₀
  have hD_ge_x2 : x / 2 ≤ T.D_band n ω := by
    have := hL.edge_upper
    linarith only [this, min_le_right (T.x_off n ω) (T.b_edge n ω - T.x_off n ω), hL.width, hL.band_lower]
  obtain ⟨_, _, _, _, _, hgc_emb, _, _, _⟩ := hfc_n
  obtain ⟨hsb_gc, _, _⟩ := hsb_n
  obtain ⟨_, _, hper_cyl, hinj_cyl, _, hgerm_raw⟩ := hgerm_n
  have hgerm_gc : ∀ z ∈ F.goodCarrier k,
      let Bz := (F.sec k).stepBound z; let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ, F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ, let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z; let dv := (F.sec k).energy z' - (F.sec k).energy z
        du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
        ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r := fun z hz => by
    rcases hgerm_raw z hz with ⟨_, _, hri, _, _, _, hBz2, he2, hmstep, hstep_z, germFwd, _, hg_d, _, hg_eq, _⟩
    exact ⟨hri, hBz2, he2, hmstep, hstep_z, hg_d.congr fun ζ hζ => (hg_eq ζ hζ).symm⟩
  have hfd_zero_all : ∀ z ∈ F.goodCarrier k, ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F k z) (0, 0) w = matAppComplex ((F.sec k).returnDeriv z) w :=
    fun z hz => fderiv_centeredSectionLiftStep_zero F (by
      rcases hgerm_raw z hz with ⟨_, _, _, _, _, _, hBz2, _, _, _, germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩
      exact ⟨hBz2, germFwd, hg_d, hg_eq, hg_fd⟩)
  have hstep_inj : ∀ t : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k (orb t) ζ₁ = centeredSectionLiftStep F k (orb t) ζ₂ → ζ₁ = ζ₂ := fun t => by
    rcases hgerm_raw (orb t) (hrc0.consistent.2 t).1 with ⟨_, _, _, _, _, _, hBz2, _, _, _, gF, gI, _, _, hg_eq, _, _, hg_inv, _⟩
    exact centeredSectionLiftStep_local_inj hBz2 ⟨gF, gI, fun ζ hζ => hg_eq ζ hζ, fun ζ hζ => (hg_inv ζ hζ).2.1⟩
  have heq12_bd := heq12_n W.out_out W.s_a W.out_in W.L_aJ W.L_Jz W.U_az (u_poly n) W.hsa_eq W.hin_last fun t ht =>
    ⟨(W.hpt t ht).1, (W.hpt t ht).2.2.2.2.2.1, (W.hblk t ht).1, (W.hblk t ht).2⟩
  obtain ⟨_, hZ0, _, hZ_im, _, hBz_bd, hBz_lip, out_in2, hin2_last, hZ_eq2⟩ := hinner_n
  have hZ_match : ∀ w ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * x)),
      W.out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * w) = Z_in_seq n w := fun w hw => by
    rw [hZ_eq2 w]
    have hbw : (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * w ∈ ball (0 : ℂ) (Real.exp (2 * ((2 - T.lam) / 1000) * (x / 6))) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hw' : ‖w‖ ≤ Real.exp ((4 / 5 : ℝ) * x) := by simpa [mem_closedBall, dist_zero_right] using hw
      calc Real.exp (-(5 / 6 : ℝ) * x) * ‖w‖ ≤ Real.exp (-(5 / 6 : ℝ) * x) * Real.exp ((4 / 5 : ℝ) * x) :=
            mul_le_mul_of_nonneg_left hw' (Real.exp_pos _).le
        _ = Real.exp (-(1 / 30 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring
        _ < Real.exp (2 * ((2 - T.lam) / 1000) * (x / 6)) := Real.exp_lt_exp.mpr (by nlinarith only [T.lam_lt_two, hth_n.1])
    have hord_anc := hrc0.order
    have h0_in : (if (if isP then !T.pOnLeft else T.pOnLeft) then J - (J.natAbs : ℤ) else J + (J.natAbs : ℤ)) = 0 := by
      dsimp [J]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;>
        rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
        simp only [hp, hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_anc ⊢ <;> omega
    exact inner_u_arm_eq_on_ball (by linarith only [T.lam_lt_two]) (by linarith only [hth_n.1])
      (Real.exp_pos _) le_rfl hrc0.consistent h0_in hstep_inj W.out_in out_in2 W.hin_last hin2_last _ hbw
  have hdisk := anchor_arc_disk_props T deg hCWin1 hr₀_pos W hUo_n.1 hUo_n.2.1 hUo_n.2.2.2.2
    hrc0.consistent (by cases isP; exact hrc0.detQ; exact hrc0.detP)
    ((hL.cell 0 (Nat.zero_le _) 0 (Nat.zero_le _)).consistent.2 0).2.2.2.2.1
    hfr_n.1 hfr_n.2.2.2.2.1 hcomp_anc.2.2.1
    (by split; exact hcomp_anc.2.2.2.1; exact hcomp_anc.2.2.2.2.1)
    hZ0 hZ_im (fun t ht => (hBz_bd t ht).2) hBz_lip hZ_match heq12_bd.1
    hth_n.1 hth_n.2.2.1 hth_n.2.2.2.1 hth_n.2.2.2.2.1 hth_n.2.2.2.2.2.1
  have hY_eq_fn : Y_arc_fn n = fun t => ofReal2 (valleyCoord T ω n r₀ c₀) +
      (Real.exp x : ℂ) • matAppComplex (valleyU T ω n)⁻¹ (W.out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) := by
    funext t; dsimp only [Y_arc_fn]; rw [hZin_eq]
  have hN_eq_fn : N_vec_fn n = fun t => ((W.L_Jz t).comp (W.L_aJ t))
      (eucCompC (deriv (W.out_out.u_arm a) t) + u_poly n t • deriv (W.out_out.u_arm a) t) := by
    funext t; dsimp only [N_vec_fn, D_1_fn, D_0_fn]; rw [hTaz_eq, hua_eq]
  have hA_eq_fn : A_fn n = fun t => (Real.exp (2 * x) : ℂ) * F_C_ratio (valleyE0 T ω n)
      (((W.L_Jz t).comp (W.L_aJ t)) (eucCompC (deriv (W.out_out.u_arm a) t) + u_poly n t • deriv (W.out_out.u_arm a) t)) := by
    funext t; dsimp only [A_fn]; rw [hN_eq_fn]
  have hua_match : ∀ t ∈ ball (0 : ℂ) 5, u_a_fn n t = u_ext n k_a t := by
    rw [hua_eq]
    have hHa_lo : x / 100 - C_B0 ≤ h a + x := by
      have hbd : |h a + 99 / 100 * x| ≤ C_B0 := by
        dsimp only [a, h]; split
        · exact hrc0.innerP_height
        · exact hrc0.innerQ_height
      linarith only [(abs_le.mp hbd).1]
    have hord_sa : if (if isP then T.pOnLeft else !T.pOnLeft) then o ≤ a ∧ a < J else J < a ∧ a ≤ o := by
      have hord_anc := hrc0.order
      dsimp [o, a, J]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;>
        rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
        simp only [hp, hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_anc ⊢ <;> omega
    have hJ_inw : inwardDate o (if isP then T.pOnLeft else !T.pOnLeft) (J - o).natAbs = J := by
      rcases Bool.eq_false_or_eq_true (if isP then T.pOnLeft else !T.pOnLeft) with hg | hg <;>
        simp only [hg, inwardDate, Bool.false_eq_true, ↓reduceIte] at hord_sa ⊢ <;> omega
    rw [hEA_ks, hEA_orb, hEA_o, hEA_fwd, hEA_H, hEA_arm, hEA_v, hEA_d] at harm5_n
    exact out_u_arm_eq_u_ext_at_sa (by linarith only [T.lam_lt_two]) (by norm_num : (0 : ℝ) < 5)
      hord_sa W.out_out W.s_a W.hsa_idx (by linarith only [hHa_lo, hR5_n.2.2.2])
      (hR5_n.1.trans (Real.exp_le_exp.mpr (by nlinarith only [T.lam_lt_two, hHa_lo])))
      hstep_inj
      (fun t ht => by have h1 := harm5_n.1 t ht; dsimp only at h1; rw [hJ_inw] at h1; exact h1)
      (fun j hj => ⟨(harm5_n.2.1 j hj).1, (harm5_n.2.1 j hj).2.1⟩)
      harm5_n.2.2
  have hLao_D1 : ∀ t ∈ openBox 4 r₀_box,
      L_ao n t (D_1_fn n t) = eucCompC (deriv (u_ext n 0) t) - taylorRemZero (U_o n) deg.q t • deriv (u_ext n 0) t ∧
      L_ao n t (deriv (u_a_fn n) t) = deriv (u_ext n 0) t ∧
      (if EA.S.inwardFwd then
        (forwardChainCLM F k orb o true (u_ext n) 0 k_a t).comp (L_ao n t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_ao n t = forwardChainCLM F k orb o false (u_ext n) 0 k_a t) := fun t ht => by
    have ht_b5 : t ∈ ball (0 : ℂ) 5 := by have h1 := openBox_subset_ball hr₀_le2 ht; norm_num at h1; exact mem_ball_zero_iff.mpr h1
    have hder_eq : deriv (u_a_fn n) t = deriv (u_ext n k_a) t :=
      (show u_a_fn n =ᶠ[𝓝 t] u_ext n k_a from Filter.eventually_of_mem (isOpen_ball.mem_nhds ht_b5) hua_match).deriv_eq
    have hsh := (hUo_n.2.2.2.1 t ht).1; have hfc := (hUo_n.2.2.2.1 t ht).2
    refine ⟨?_, ?_, by rw [hEA_ks, hEA_orb, hEA_o] at hfc; exact hfc⟩
    · dsimp only [D_1_fn, D_0_fn]
      rw [hder_eq, map_add, map_smul, hsh.2, hsh.1]
      have hrem : taylorRemZero (U_o n) deg.q t = U_o n t - u_poly n t := rfl
      rw [hrem]; ext <;> simp <;> ring
    · rw [hder_eq]; exact hsh.1
  have hΩ_sub : ball (0 : ℂ) (Real.exp (deg.c_disk * x)) ⊆ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x)) :=
    ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hc_pos, hth_n.1]))
  refine ⟨hth_n.2.1, by rw [hA_eq_fn]; exact hdisk.2.1, by rw [hA_eq_fn]; exact hdisk.2.2.1,
    by rw [hA_eq_fn]; exact hdisk.2.2.2.1, by rw [hY_eq_fn]; exact hdisk.2.2.2.2.1,
    by rw [hY_eq_fn]; exact hdisk.2.2.2.2.2.1, by rw [hY_eq_fn]; exact hdisk.2.2.2.2.2.2,
    hUo_n.1, hUo_n.2.1,
    fun t ht => by dsimp only [D_1_fn, D_0_fn]; rw [hua_eq]; exact W.hcol_D1 t ht,
    hua_match, hLao_D1, fun t ht => ?_,
    ⟨W.out_out, W.s_a, W.out_in, W.L_aJ, W.L_Jz, W.hsa_idx, W.hin_last, hua_eq, hZin_eq, hTaz_eq, W.hblk⟩,
    fun m hm1 hmM => ?_⟩
  · have ht_g := hΩ_sub ht; have hp := W.hpt t ht_g
    refine ⟨rfl, ?_, rfl, ?_, ?_, by rw [hN_eq_fn]; exact hdisk.1 t ht, ?_⟩
    · rw [hTaz_eq, hua_eq, hZin_eq]; exact hp.1
    · rw [hTaz_eq]; exact hp.2.2.2.2.1
    · dsimp only [N_vec_fn, D_1_fn, D_0_fn]; rw [hTaz_eq, hua_eq, hZin_eq]; exact hp.2.2.2.1
    · rw [hUaz_eq]; exact heq12_bd.1 t (ball_subset_closedBall ht)
  · have hm_mem : m ∈ Finset.Icc 1 M_idx := Finset.mem_Icc.mpr ⟨hm1, hmM⟩
    obtain ⟨hrc_m, hpar_m⟩ := hrc_n m hm_mem
    let r := if isP then r₀ else m; let c := if isP then m else c₀
    have hr_m : r ≤ M_idx := by dsimp [r]; split <;> assumption
    have hc_m : c ≤ M_idx := by dsimp [c]; split <;> assumption
    have hrc_rc := hL.cell r hr_m c hc_m
    let hPmove := hrc_rc.moveP
    have hsamp := anchor_arc_sample_match hC T deg hCtri1 hCB0 hC₁
      (by dsimp only [r, r₀]; split <;> rfl) (by dsimp only [c, c₀]; split <;> rfl)
      W hrc_m hpar_m hth_n.1 hth_n.2.1 hR5_n.2.1 hR5_n.2.2.1 hD_ge_x2 hfr_n.2.2.2.2.1
      hth_n.2.2.2.2.2.2.2.2 hcomp_anc.2.1 (hcomp_n r hr_m c hc_m).2.1
      hZ_match hZ_im hh_n hrc0.consistent hrc_rc.consistent
      (by have := hrc0.order; rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
            simp only [hpo, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega)
      hrc0.detP hrc_rc.detP
      (fun t => (hrc0.step_bounds t).1)
      hrc0.outer_ends
      (fun t ht1 ht2 s hs1 hs2 => (hrc0.outerP_shape t ht1 ht2).2 s hs1 hs2)
      hqth_n (fun z hz => (hgc_emb z hz).1) hper_cyl hinj_cyl hsb_gc hback_n hgerm_gc
      (fun t => hfd_zero_all _ (hrc_rc.consistent.2 t).1)
      (fun hp => by subst hp; dsimp only [r, c, r₀, c₀] at hPmove ⊢; simp only [↓reduceIte] at hPmove ⊢; have h1 := hPmove.2.1; rw [← hPmove.1] at h1; exact h1)
      (fun hp => by subst hp; dsimp only [r, c, r₀, c₀] at hPmove ⊢; simp only [↓reduceIte] at hPmove ⊢; have h1 := hPmove.2.2; rw [← hPmove.1] at h1; exact h1)
      (fun hp => by subst hp; dsimp only [r, c, r₀, c₀] at hPmove ⊢; simp only [↓reduceIte] at hPmove ⊢; exact hPmove.1.symm)
    exact ⟨hpar_m, by rw [hY_eq_fn]; exact hsamp.1, by rw [hY_eq_fn]; exact hsamp.2.1, by rw [hTaz_eq]; exact hsamp.2.2⟩

end

end SmallParameterStandardMap.R22.Step6
