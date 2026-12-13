import SmallParameterAllDim.R2.Continuum.UnitMoment
import HigherDimLQGContinuity.Continuum.Scaling
import HigherDimLQGContinuity.Continuum.LowerEnvelope
import HigherDimLQGContinuity.Norm.PinGauss
import HigherDimLQGContinuity.Norm.Rho
import HigherDimLQGContinuity.Norm.Scaling
import HigherDimLQGContinuity.Events.Profile
import HigherDimLQGMetric.Modulus.Grid

/-!
# The `d = 2` Fatou output: a uniform Hölder envelope for `ρ^D` (packet RB-FAT2: `fatou_two`)

The `d = 2` version of HigherDimLQGContinuity's `continuum_fatou` (`Fatou/Main.lean`).

Proof (no convolution approximation is needed at `d = 2`): at dyadic scales `r_k = 2^{-k}` and grid centres `w` of
`B_{R+2}` (`w3bGrid 2 (R+1) 1 r_k`), exact scaling (`rho_scaling_of`, unit pin) gives
`ρ_g(B_s(z); B_{2s}(z))-diam = S_k(w) · ρ_{g'}(B_{s'}(z'); B_{2s'}(z'))-diam` with `g' = recentre 1 r_k w g`,
`‖z'‖ ≤ 1/8`, `s' ∈ (1/2, 1]`, and the latter is `≤ unitV(ρ_{g'})` (`internalDiam_le_unitV`). The energy
`1 + Σ_k Σ_w (r_k^{-σ} S_k(w) unitV(ρ_{g'}))^q` has a first moment `≲ (1 + R)^3` (sphere-average Gaussian moments,
`ab ≤ a² + b²`, `unitV_moment` of order `2q`, grid count `≲ (R + 2)² r_k^{-2}`) and HDLC's `l2_lowerEnvelope` turns it
into the envelope.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.Continuum

open HigherDimLFPP (Rd e₁ cToR2)
open HigherDimLQGMetric (DistRd ContMetric normLGFLaw IsStrongExpMetric distExp internalDiamRd sphereAvg w3bGrid)
open HigherDimLQGContinuity (rho recentre scaleS l2_lowerEnvelope)

/-! ## Dyadic scales, the grid and the energy -/

/-- `r_k = 2^{-k}`. -/
def rK (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

theorem rK_pos (k : ℕ) : 0 < rK k := by unfold rK; positivity

theorem rK_le_one (k : ℕ) : rK k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The grid at scale `r_k`: HigherDimLQGMetric's `w3bGrid 2 (R + 1) 1 r_k` (points of `B_{R+2}`). -/
def gridK (R : ℝ) (k : ℕ) : Finset (Rd 2) := w3bGrid 2 (R + 1) 1 (rK k)

/-- The term `(r_k^{-σ} S_k(w) unitV(ρ_{g'}))^q`, `g' = recentre 1 r_k w g`. -/
def termT (D : DistRd 2 → ContMetric 2) (ξ σ q : ℝ) (k : ℕ) (w : Rd 2) (g : DistRd 2) : ℝ≥0∞ :=
  (ENNReal.ofReal (rK k ^ (-σ) * scaleS 2 ξ 1 (rK k) w g) * unitV (rho D (recentre 1 (rK k) w g))) ^ q

/-- The dyadic energy `1 + Σ_k Σ_{w ∈ grid_k} term`. -/
def energy (D : DistRd 2 → ContMetric 2) (ξ σ q R : ℝ) (g : DistRd 2) : ℝ≥0∞ :=
  1 + ∑' k : ℕ, ∑ w ∈ gridK R k, termT D ξ σ q k w g

theorem measurable_scaleS (ξ r : ℝ) (w : Rd 2) : Measurable fun g : DistRd 2 => scaleS 2 ξ 1 r w g :=
  measurable_const.mul (Real.measurable_exp.comp
    ((HigherDimLQGMetric.measurable_sphereAvg_left _ w).const_mul ξ))

theorem measurable_termT {D : DistRd 2 → ContMetric 2} (hD : Measurable D) (ξ σ q : ℝ) (k : ℕ) (w : Rd 2) :
    Measurable (termT D ξ σ q k w) :=
  ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_scaleS ξ (rK k) w))).mul
    (measurable_unitV.comp ((HigherDimLQGContinuity.measurable_rho hD).comp
      (HigherDimLQGContinuity.measurable_recentre 1 (rK k) w)))).pow_const q

theorem measurable_energy {D : DistRd 2 → ContMetric 2} (hD : Measurable D) (ξ σ q R : ℝ) :
    Measurable (energy D ξ σ q R) :=
  measurable_const.add (Measurable.tsum fun k =>
    Finset.measurable_sum _ fun w _ => measurable_termT hD ξ σ q k w)

theorem termT_le_energy (D : DistRd 2 → ContMetric 2) (ξ σ q R : ℝ) {k : ℕ} {w : Rd 2} (hw : w ∈ gridK R k)
    (g : DistRd 2) : termT D ξ σ q k w g ≤ energy D ξ σ q R g := by
  calc termT D ξ σ q k w g ≤ ∑ v ∈ gridK R k, termT D ξ σ q k v g :=
        Finset.single_le_sum (f := fun v => termT D ξ σ q k v g) (fun _ _ => bot_le) hw
    _ ≤ ∑' j : ℕ, ∑ v ∈ gridK R j, termT D ξ σ q j v g :=
        ENNReal.le_tsum (f := fun j => ∑ v ∈ gridK R j, termT D ξ σ q j v g) k
    _ ≤ energy D ξ σ q R g := le_add_self

/-! ## The deterministic step -/

/-- Internal diameters under a map satisfying an internal-metric scaling identity. -/
theorem internalDiamRd_image_le {G G' : ContMetric 2} {f : Rd 2 → Rd 2} {c : ℝ≥0∞}
    (h : ∀ (U : Set (Rd 2)) (x y : Rd 2), G.internal (f '' U) (f x) (f y) = c * G'.internal U x y)
    (A U : Set (Rd 2)) :
    internalDiamRd G (f '' A) (f '' U) ≤ c * internalDiamRd G' A U := by
  unfold internalDiamRd
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  rw [h]
  exact mul_le_mul' le_rfl (le_iSup₂_of_le x' hx' (le_iSup₂_of_le y' hy' le_rfl))

/-- **The deterministic step.** On the event where exact scaling holds at all grid points, the recentred metrics are
length metrics and the energy is finite, every ball `B_s(z)`, `‖z‖ ≤ R`, `s ≤ 1`, has buffered internal diameter
`≤ 2 H₀ s^σ` with `H₀ = l2_lowerEnvelope (energy) q`. -/
theorem diam_le_of_good {D : DistRd 2 → ContMetric 2} {ξ σ q R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hq : 0 < q)
    (hR : 0 ≤ R) {g : DistRd 2}
    (hscal : ∀ k : ℕ, ∀ w ∈ gridK R k, ∀ (U : Set (Rd 2)) (x y : Rd 2),
      (rho D g).internal ((fun v => rK k • v + w) '' U) (rK k • x + w) (rK k • y + w) =
        ENNReal.ofReal (scaleS 2 ξ 1 (rK k) w g) * (rho D (recentre 1 (rK k) w g)).internal U x y)
    (hlen : ∀ k : ℕ, ∀ w ∈ gridK R k, (rho D (recentre 1 (rK k) w g)).IsLength)
    (hfin : energy D ξ σ q R g ≠ ⊤) :
    ∀ z ∈ closedBall (0 : Rd 2) R, ∀ s ∈ Ioc (0 : ℝ) 1,
      internalDiamRd (rho D g) (ball z s) (ball z (2 * s)) ≤
        ENNReal.ofReal (2 * l2_lowerEnvelope (energy D ξ σ q R) q g * s ^ σ) := by
  intro z hz s hs
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hs.1 hs.2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  set r := rK k with hr_def
  have hr : 0 < r := rK_pos k
  have hr1 : r ≤ 1 := rK_le_one k
  have hsr : s ≤ r := hk2
  have hrs : r < 2 * s := by
    rw [pow_succ] at hk1
    change (1 / 2 : ℝ) ^ k < 2 * s
    linarith
  have hzR : ‖z‖ < (R + 1) * 1 := by
    rw [mem_closedBall, dist_zero_right] at hz; linarith
  obtain ⟨w, hw, hzw⟩ := HigherDimLQGMetric.w3b_exists_grid_near (d := 2) (by norm_num) (L := R + 1) (R := 1)
    (ε := r) (by linarith) one_pos hr hr1 hzR
  set z' : Rd 2 := r⁻¹ • (z - w)
  have hz'eq : r • z' + w = z := by
    simp only [z', smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hz' : ‖z'‖ ≤ 1 / 8 := by
    simp only [z', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [inv_mul_le_iff₀ hr]; linarith
  set s' := s / r
  have hs'1 : s' ≤ 1 := (div_le_one hr).2 hsr
  have hs'2 : 1 / 2 ≤ s' := by rw [le_div_iff₀ hr]; linarith
  have hss : r * s' = s := by simp only [s']; field_simp
  have hball1 : ball z s = (fun v => r • v + w) '' ball z' s' := by
    rw [HigherDimLQGContinuity.p2_image_affine_ball hr w z' s', hz'eq, hss]
  have hball2 : ball z (2 * s) = (fun v => r • v + w) '' ball z' (2 * s') := by
    rw [HigherDimLQGContinuity.p2_image_affine_ball hr w z' (2 * s'), hz'eq, ← hss]; ring_nf
  set G' := rho D (recentre 1 r w g)
  have hunit := internalDiam_le_unitV G' (hlen k w hw) hz' hs'2 hs'1
  have hstep : internalDiamRd (rho D g) (ball z s) (ball z (2 * s)) ≤
      ENNReal.ofReal (scaleS 2 ξ 1 r w g) * unitV G' := by
    rw [hball1, hball2]
    exact (internalDiamRd_image_le (fun U x y => hscal k w hw U x y) _ _).trans
      (mul_le_mul' le_rfl hunit)
  set X := energy D ξ σ q R
  set H₀ := l2_lowerEnvelope X q g
  have hX1 : 1 ≤ X g := le_self_add
  have hHq : ENNReal.ofReal H₀ ^ q = X g := HigherDimLQGContinuity.l2_lowerEnvelope_pow hq hX1 hfin
  have hterm : termT D ξ σ q k w g ≤ X g := termT_le_energy D ξ σ q R hw g
  have hratio : ENNReal.ofReal (r ^ (-σ) * scaleS 2 ξ 1 r w g) * unitV G' ≤ ENNReal.ofReal H₀ := by
    rw [← hHq] at hterm
    exact (ENNReal.rpow_le_rpow_iff hq).1 hterm
  have hS : ENNReal.ofReal (scaleS 2 ξ 1 r w g) =
      ENNReal.ofReal (r ^ σ) * ENNReal.ofReal (r ^ (-σ) * scaleS 2 ξ 1 r w g) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← mul_assoc, ← Real.rpow_add hr, add_neg_cancel,
      Real.rpow_zero, one_mul]
  have hrσ : r ^ σ ≤ 2 * s ^ σ := by
    calc r ^ σ ≤ (2 * s) ^ σ := Real.rpow_le_rpow hr.le hrs.le hσ0.le
      _ = 2 ^ σ * s ^ σ := Real.mul_rpow (by norm_num) hs.1.le
      _ ≤ 2 * s ^ σ := by
          have h2 : (2 : ℝ) ^ σ ≤ 2 := by
            calc (2 : ℝ) ^ σ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ1
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hs.1.le _)
  have hH0 : 1 ≤ H₀ := HigherDimLQGContinuity.l2_lowerEnvelope_one_le X q g
  calc internalDiamRd (rho D g) (ball z s) (ball z (2 * s))
      ≤ ENNReal.ofReal (scaleS 2 ξ 1 r w g) * unitV G' := hstep
    _ = ENNReal.ofReal (r ^ σ) * (ENNReal.ofReal (r ^ (-σ) * scaleS 2 ξ 1 r w g) * unitV G') := by
        rw [hS, mul_assoc]
    _ ≤ ENNReal.ofReal (r ^ σ) * ENNReal.ofReal H₀ := mul_le_mul' le_rfl hratio
    _ = ENNReal.ofReal (r ^ σ * H₀) := (ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)).symm
    _ ≤ ENNReal.ofReal (2 * H₀ * s ^ σ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [Real.rpow_nonneg hs.1.le σ]

/-! ## Moments of the energy -/

/-- Variance of sphere averages under the unit pin (HDLC `exists_variance_sphereAvg_pinLaw_le`, `s₀ = 1`). -/
theorem var_sphereAvg_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ w : Rd 2,
      Var[fun g : DistRd 2 => sphereAvg g r w; normLGFLaw 2] ≤
        -Real.log r + 2 * max 0 (Real.log ‖w‖) + K := by
  obtain ⟨K, hK⟩ := HigherDimLQGContinuity.exists_variance_sphereAvg_pinLaw_le (d := 2) le_rfl
  refine ⟨max K 0, le_max_right _ _, fun {r} hr hr1 w => ?_⟩
  have h := (hK one_pos hr w).1 hr1
  rw [HigherDimLQGContinuity.pinLaw_one le_rfl, div_one, one_div, Real.log_inv] at h
  linarith [le_max_left K 0]

/-- The term as `e^{q(ϕ - σ) log r} · e^{q ξ g_r(w)} · unitV(ρ_{g'})^q`. -/
theorem termT_eq {ξ : ℝ} (hξ : 0 < ξ) (D : DistRd 2 → ContMetric 2) (σ : ℝ) {q : ℝ} (hq : 0 ≤ q) (k : ℕ)
    (w : Rd 2) (g : DistRd 2) :
    termT D ξ σ q k w g =
      ENNReal.ofReal (Real.exp (q * (ξ * distExp 2 ξ - σ) * Real.log (rK k))) *
        (ENNReal.ofReal (Real.exp ((q * ξ) * sphereAvg g (rK k) w)) *
          unitV (rho D (recentre 1 (rK k) w g)) ^ q) := by
  have hr := rK_pos k
  have e : rK k ^ (-σ) * scaleS 2 ξ 1 (rK k) w g =
      Real.exp ((ξ * distExp 2 ξ - σ) * Real.log (rK k) + ξ * sphereAvg g (rK k) w) := by
    rw [HigherDimLQGContinuity.scaleS_eq_exp_of_pos 2 hξ 1 hr w g, one_mul, Real.rpow_def_of_pos hr,
      ← Real.exp_add]
    congr 1; ring
  rw [termT, e, ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq,
    ← Real.exp_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3; ring

theorem max_log_le {w : Rd 2} {R : ℝ} (hR : 0 ≤ R) (hw : ‖w‖ ≤ R + 2) :
    max 0 (Real.log ‖w‖) ≤ Real.log (R + 2) := by
  refine max_le (Real.log_nonneg (by linarith)) ?_
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0, Real.log_zero]; exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)) hw

/-- **One term.** `E term_{k,w} ≤ (R + 2)(e^K + B) r_k³` for `‖w‖ ≤ R + 2`. -/
theorem termT_moment {ξ σ q B K R : ℝ} (hξ : 0 < ξ) (hq : 0 < q)
    (hqσ : 4 ≤ (1 - σ) * q) (hξq : ξ * q ≤ 1 / 4) (hB : 0 ≤ B) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hvar : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ w : Rd 2,
      Var[fun g : DistRd 2 => sphereAvg g r w; normLGFLaw 2] ≤
        -Real.log r + 2 * max 0 (Real.log ‖w‖) + K)
    {D : DistRd 2 → ContMetric 2} (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D)
    (hmom : ∫⁻ g, unitV (rho D g) ^ (2 * q) ∂(normLGFLaw 2) ≤ ENNReal.ofReal B)
    (k : ℕ) {w : Rd 2} (hw : ‖w‖ ≤ R + 2) :
    ∫⁻ g, termT D ξ σ q k w g ∂(normLGFLaw 2) ≤
      ENNReal.ofReal ((R + 2) * (Real.exp K + B) * rK k ^ 3) := by
  set r := rK k with hr_def
  have hr : 0 < r := rK_pos k
  have hr1 : r ≤ 1 := rK_le_one k
  have hlr : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  set ϕ := ξ * distExp 2 ξ
  have hϕ : 1 - 2 * ξ ≤ ϕ := (phiXi_two_bounds hξ).1
  set a := Real.exp (q * (ϕ - σ) * Real.log r)
  set Y : DistRd 2 → ℝ := fun g => sphereAvg g r w
  have hYm : Measurable Y := HigherDimLQGMetric.measurable_sphereAvg_left r w
  set U : DistRd 2 → ℝ≥0∞ := fun g => unitV (rho D (recentre 1 r w g))
  have hρm := HigherDimLQGContinuity.measurable_rho hD.measurable
  have hUm : Measurable U :=
    measurable_unitV.comp (hρm.comp (HigherDimLQGContinuity.measurable_recentre 1 r w))
  set v := Var[Y; normLGFLaw 2]
  have hv : v ≤ -Real.log r + 2 * max 0 (Real.log ‖w‖) + K := hvar hr hr1 w
  have hpt : ∀ g, termT D ξ σ q k w g ≤ ENNReal.ofReal a *
      (ENNReal.ofReal (Real.exp ((2 * q * ξ) * Y g)) + U g ^ (2 * q)) := by
    intro g
    rw [termT_eq hξ D σ hq.le k w g]
    refine mul_le_mul' le_rfl ((mul_le_sq_add_sq _ _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    congr 1
    · congr 2; push_cast; ring
    · rw [mul_comm]
  have hfm : Measurable fun g => ENNReal.ofReal (Real.exp ((2 * q * ξ) * Y g)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hYm.const_mul _))
  have hE : ∫⁻ g, ENNReal.ofReal (Real.exp ((2 * q * ξ) * Y g)) ∂(normLGFLaw 2) =
      ENNReal.ofReal (Real.exp (v * (2 * q * ξ) ^ 2 / 2)) :=
    HigherDimLQGContinuity.l2_lintegral_exp_sphereAvg le_rfl hr w _
  have hUq : ∫⁻ g, U g ^ (2 * q) ∂(normLGFLaw 2) ≤ ENNReal.ofReal B :=
    (HigherDimLQGContinuity.l2_lintegral_recentre le_rfl hr w (fun g => unitV (rho D g) ^ (2 * q))
      ((measurable_unitV.comp hρm).pow_const _)).trans_le hmom
  -- the real inequality
  set τ := 2 * (q * ξ) ^ 2
  have hqξ0 : 0 ≤ q * ξ := by positivity
  have hτ0 : 0 ≤ τ := by positivity
  have hτ : τ ≤ 1 / 8 := by
    have : (q * ξ) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hqξ0 (by linarith) 2
    simp only [τ]; nlinarith
  have hQ : 3 + τ ≤ q * (ϕ - σ) := by
    have h1 := mul_le_mul_of_nonneg_left hϕ hq.le
    nlinarith
  have hml := max_log_le hR hw
  have hm0 : 0 ≤ max 0 (Real.log ‖w‖) := le_max_left _ _
  have hvτ : v * (2 * q * ξ) ^ 2 / 2 ≤ τ * (-Real.log r) + Real.log (R + 2) + K := by
    have e : v * (2 * q * ξ) ^ 2 / 2 = τ * v := by simp only [τ]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hv hτ0
    nlinarith
  have hR2 : 0 < R + 2 := by linarith
  have hexp3 : Real.exp (3 * Real.log r) = r ^ 3 := by
    rw [show (3 : ℝ) * Real.log r = ((3 : ℕ) : ℝ) * Real.log r by norm_num, Real.exp_nat_mul,
      Real.exp_log hr]
  have hreal : a * (Real.exp (v * (2 * q * ξ) ^ 2 / 2) + B) ≤ (R + 2) * (Real.exp K + B) * r ^ 3 := by
    have hA1 : a * Real.exp (v * (2 * q * ξ) ^ 2 / 2) ≤ r ^ 3 * (R + 2) * Real.exp K := by
      calc a * Real.exp (v * (2 * q * ξ) ^ 2 / 2)
          = Real.exp (q * (ϕ - σ) * Real.log r + v * (2 * q * ξ) ^ 2 / 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (3 * Real.log r + Real.log (R + 2) + K) := by
            refine Real.exp_le_exp.2 ?_
            have : (q * (ϕ - σ) - τ) * Real.log r ≤ 3 * Real.log r :=
              mul_le_mul_of_nonpos_right (by linarith) hlr
            nlinarith
        _ = r ^ 3 * (R + 2) * Real.exp K := by
            rw [Real.exp_add, Real.exp_add, hexp3, Real.exp_log hR2]
    have hA2 : a * B ≤ r ^ 3 * (R + 2) * B := by
      have ha : a ≤ r ^ 3 := by
        rw [← hexp3]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (by linarith) hlr)
      have : r ^ 3 ≤ r ^ 3 * (R + 2) := le_mul_of_one_le_right (by positivity) (by linarith)
      nlinarith
    nlinarith
  calc ∫⁻ g, termT D ξ σ q k w g ∂(normLGFLaw 2)
      ≤ ∫⁻ g, ENNReal.ofReal a * (ENNReal.ofReal (Real.exp ((2 * q * ξ) * Y g)) + U g ^ (2 * q))
          ∂(normLGFLaw 2) := lintegral_mono hpt
    _ = ENNReal.ofReal a * (∫⁻ g, ENNReal.ofReal (Real.exp ((2 * q * ξ) * Y g)) ∂(normLGFLaw 2) +
          ∫⁻ g, U g ^ (2 * q) ∂(normLGFLaw 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hfm]
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal (Real.exp (v * (2 * q * ξ) ^ 2 / 2)) + ENNReal.ofReal B) := by
        rw [hE]; exact mul_le_mul' le_rfl (add_le_add le_rfl hUq)
    _ = ENNReal.ofReal (a * (Real.exp (v * (2 * q * ξ) ^ 2 / 2) + B)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le hB, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal ((R + 2) * (Real.exp K + B) * r ^ 3) := ENNReal.ofReal_le_ofReal hreal

theorem ofReal_rK (k : ℕ) : ENNReal.ofReal (rK k) = 2⁻¹ ^ k := by
  rw [rK, ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- **The energy.** `E energy ≤ (1 + 4·69²(e^K + B)) (1 + R)³`. -/
theorem energy_moment {ξ σ q B K R : ℝ} (hξ : 0 < ξ) (hq : 0 < q)
    (hqσ : 4 ≤ (1 - σ) * q) (hξq : ξ * q ≤ 1 / 4) (hB : 0 ≤ B) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hvar : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ w : Rd 2,
      Var[fun g : DistRd 2 => sphereAvg g r w; normLGFLaw 2] ≤
        -Real.log r + 2 * max 0 (Real.log ‖w‖) + K)
    {D : DistRd 2 → ContMetric 2} (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D)
    (hmom : ∫⁻ g, unitV (rho D g) ^ (2 * q) ∂(normLGFLaw 2) ≤ ENNReal.ofReal B) :
    ∫⁻ g, energy D ξ σ q R g ∂(normLGFLaw 2) ≤
      ENNReal.ofReal ((1 + 4 * 69 ^ 2 * (Real.exp K + B)) * (1 + R) ^ 3) := by
  set C₁ := Real.exp K + B
  have hC₁ : 0 ≤ C₁ := by positivity
  set c' := (32 * (R + 2) + 5) ^ 2 * ((R + 2) * C₁)
  have hc' : 0 ≤ c' := by positivity
  have hTm := measurable_termT hD.measurable ξ σ q
  have hk : ∀ k : ℕ, ∫⁻ g, ∑ w ∈ gridK R k, termT D ξ σ q k w g ∂(normLGFLaw 2) ≤
      ENNReal.ofReal c' * ENNReal.ofReal (rK k) := by
    intro k
    have hr := rK_pos k
    have hr1 := rK_le_one k
    rw [lintegral_finsetSum _ fun w _ => hTm k w]
    have hcard := HigherDimLQGMetric.w3b_card_grid_le (d := 2) (by norm_num) (L := R + 1) (R := 1)
      (ε := rK k) (by linarith) one_pos hr hr1
    push_cast at hcard
    calc ∑ w ∈ gridK R k, ∫⁻ g, termT D ξ σ q k w g ∂(normLGFLaw 2)
        ≤ ∑ w ∈ gridK R k, ENNReal.ofReal ((R + 2) * C₁ * rK k ^ 3) := by
          refine Finset.sum_le_sum fun w hw => termT_moment hξ hq hqσ hξq hB hK hR hvar hD hmom k ?_
          have := HigherDimLQGMetric.w3b_norm_lt_of_mem_grid hw
          linarith
      _ = ENNReal.ofReal ((gridK R k).card * ((R + 2) * C₁ * rK k ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (c' * rK k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((gridK R k).card : ℝ) * ((R + 2) * C₁ * rK k ^ 3)
              ≤ (16 * 2 * (R + 1 + 1) + 5) ^ 2 / rK k ^ 2 * ((R + 2) * C₁ * rK k ^ 3) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = c' * rK k := by simp only [c']; field_simp; ring
      _ = ENNReal.ofReal c' * ENNReal.ofReal (rK k) := ENNReal.ofReal_mul hc'
  have hsum : ∫⁻ g, energy D ξ σ q R g ∂(normLGFLaw 2) ≤ 1 + ENNReal.ofReal c' * 2 := by
    unfold energy
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun k => (Finset.measurable_sum _ fun w _ => hTm k w).aemeasurable]
    refine add_le_add le_rfl ((ENNReal.tsum_le_tsum hk).trans (le_of_eq ?_))
    rw [ENNReal.tsum_mul_left]
    simp_rw [ofReal_rK]
    rw [ENNReal.tsum_geometric_two]
  refine hsum.trans (le_of_eq_of_le (by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hc',
      ← ENNReal.ofReal_add zero_le_one (by positivity)]) (ENNReal.ofReal_le_ofReal ?_))
  have h1 : (32 * (R + 2) + 5) ^ 2 ≤ (69 * (1 + R)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (R + 2) * C₁ ≤ (2 * (1 + R)) * C₁ := mul_le_mul_of_nonneg_right (by linarith) hC₁
  have h3 : c' ≤ (69 * (1 + R)) ^ 2 * ((2 * (1 + R)) * C₁) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : (1 : ℝ) ≤ (1 + R) ^ 3 := one_le_pow₀ (by linarith)
  have e : (69 * (1 + R)) ^ 2 * ((2 * (1 + R)) * C₁) = 2 * 69 ^ 2 * C₁ * (1 + R) ^ 3 := by ring
  nlinarith

/-- **The `d = 2` Fatou output.** For every Hölder exponent `σ ∈ (0, 1)` and moment order `p > 0` there is a window
`(0, ξ₀]` and constants `C, A` such that for every `ξ ∈ (0, ξ₀]` and every strong `D` at `(ξ, Q(ξ))`: `log D(0, e₁)`
is integrable, and for every `R ≥ 1` a measurable envelope `H ≥ 1` with `E H^p ≤ C (1 + R)^A` bounds the buffered
internal diameters of `ρ^D` on all balls `B_s(z)`, `z ∈ B̄_R`, `s ∈ (0, 1]`, by `H s^σ` a.s. (the `d = 2` form of
HigherDimLQGContinuity's `continuum_fatou`; the window depends on `(σ, p)`, see the module doc of `InvCross.lean`). -/
theorem fatou_two :
    ∀ σ p : ℝ, 0 < σ → σ < 1 → 0 < p → ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ C A : ℝ, ∀ ξ ∈ Ioc (0 : ℝ) ξ₀,
      ∀ D : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
        Integrable (fun g => Real.log ((D g).1 (0, e₁ 2))) (normLGFLaw 2) ∧
        ∀ R : ℝ, 1 ≤ R → ∃ H : DistRd 2 → ℝ, Measurable H ∧ (∀ g, 1 ≤ H g) ∧
          (∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw 2) ≤ ENNReal.ofReal (C * (1 + R) ^ A)) ∧
          ∀ᵐ g ∂(normLGFLaw 2), ∀ z ∈ closedBall (0 : Rd 2) R, ∀ s ∈ Ioc (0 : ℝ) 1,
            internalDiamRd (rho D g) (ball z s) (ball z (2 * s)) ≤ ENNReal.ofReal (H g * s ^ σ) := by
  intro σ p hσ hσ1 hp
  set q : ℝ := max (p + 1) (4 / (1 - σ))
  have hq1 : p + 1 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  have hpq : p < q := by linarith
  have hqσ : 4 ≤ (1 - σ) * q := by
    have h := le_max_right (p + 1) (4 / (1 - σ))
    rw [div_le_iff₀ (by linarith)] at h
    linarith
  obtain ⟨ξm, hξm, -, B, hB, HB⟩ := unitV_moment (m := 2 * q) (by linarith)
  obtain ⟨K, hK, hvar⟩ := var_sphereAvg_le
  set ξ₀ := min ξm (1 / (4 * q))
  refine ⟨ξ₀, lt_min hξm (by positivity), 2 ^ p * (1 + 4 * 69 ^ 2 * (Real.exp K + B)), 3,
    fun ξ hξ D hD => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have hξq : ξ * q ≤ 1 / 4 := by
    have h := hξ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨hint, hmom⟩ := HB ξ ⟨hξ0, hξ.2.trans (min_le_left _ _)⟩ D hD
  refine ⟨hint, fun R hR => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  set X := energy D ξ σ q R
  have hXm : Measurable X := measurable_energy hD.measurable ξ σ q R
  have hXint := energy_moment hξ0 hq0 hqσ hξq hB hK hR0 hvar hD hmom
  set H : DistRd 2 → ℝ := fun g => 2 * l2_lowerEnvelope X q g
  have hH1 : ∀ g, 1 ≤ H g := fun g => by
    have := HigherDimLQGContinuity.l2_lowerEnvelope_one_le X q g
    simp only [H]; linarith
  refine ⟨H, measurable_const.mul (HigherDimLQGContinuity.l2_measurable_lowerEnvelope hXm hq0), hH1, ?_, ?_⟩
  · have hpt : ∀ g, ENNReal.ofReal (H g ^ p) ≤ ENNReal.ofReal (2 ^ p) * X g := fun g => by
      have h0 : 0 ≤ l2_lowerEnvelope X q g :=
        zero_le_one.trans (HigherDimLQGContinuity.l2_lowerEnvelope_one_le X q g)
      rw [show H g ^ p = 2 ^ p * l2_lowerEnvelope X q g ^ p from Real.mul_rpow (by norm_num) h0,
        ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl
        (HigherDimLQGContinuity.l2_lowerEnvelope_moment_pointwise hq0 hpq g le_self_add)
    calc ∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw 2)
        ≤ ∫⁻ g, ENNReal.ofReal (2 ^ p) * X g ∂(normLGFLaw 2) := lintegral_mono hpt
      _ = ENNReal.ofReal (2 ^ p) * ∫⁻ g, X g ∂(normLGFLaw 2) := lintegral_const_mul _ hXm
      _ ≤ ENNReal.ofReal (2 ^ p) * ENNReal.ofReal ((1 + 4 * 69 ^ 2 * (Real.exp K + B)) * (1 + R) ^ 3) :=
          mul_le_mul' le_rfl hXint
      _ = ENNReal.ofReal (2 ^ p * (1 + 4 * 69 ^ 2 * (Real.exp K + B)) * (1 + R) ^ (3 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          congr 1; ring
  · have hscal : ∀ᵐ g ∂(normLGFLaw 2), ∀ k : ℕ, ∀ w ∈ gridK R k, ∀ (U : Set (Rd 2)) (x y : Rd 2),
        (rho D g).internal ((fun v => rK k • v + w) '' U) (rK k • x + w) (rK k • y + w) =
          ENNReal.ofReal (scaleS 2 ξ 1 (rK k) w g) * (rho D (recentre 1 (rK k) w g)).internal U x y := by
      refine ae_all_iff.2 fun k => (Filter.eventually_all_finset _).2 fun w _ => ?_
      have hs := HigherDimLQGContinuity.rho_scaling_of le_rfl hξ0 hD (s := 1) one_pos (rK_pos k) w
      rw [HigherDimLQGContinuity.pinLaw_one le_rfl] at hs
      filter_upwards [hs] with g hg using hg.2
    have hlen : ∀ᵐ g ∂(normLGFLaw 2), ∀ k : ℕ, ∀ w ∈ gridK R k,
        (rho D (recentre 1 (rK k) w g)).IsLength := by
      refine ae_all_iff.2 fun k => (Filter.eventually_all_finset _).2 fun w _ => ?_
      have hl := HigherDimLQGContinuity.p5b_ae_isLength_rho le_rfl hD (s := 1) one_pos
      have := HigherDimLQGContinuity.ae_recentre_of_ae le_rfl (s := 1) (s₀ := 1) one_pos one_pos (rK_pos k) w hl
      rwa [HigherDimLQGContinuity.pinLaw_one le_rfl] at this
    have hfin : ∀ᵐ g ∂(normLGFLaw 2), X g < ⊤ :=
      ae_lt_top hXm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hXint)
    filter_upwards [hscal, hlen, hfin] with g h1 h2 h3 z hz s hs
    have := diam_le_of_good hσ hσ1.le hq0 hR0 h1 h2 h3.ne z hz s hs
    simpa only [H] using this

end SmallParameterAllDim.R2.Continuum
