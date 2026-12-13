import MinkowskiContent.Moments.Scale

/-! # PAR: the boundary exponents at `Q = γ` (MK §4.4, (5.1)) and the shared §9 record `Crit.Params`

Packet PAR of `planning/PACKETS-MK.md`. Graph nodes closed here (NEW):
* `MK:s4.4-delta-gt-one` — `delta_crit` (`χ(Δ) = d`, `χ'(Δ) = 0`, `Δ > 1` at `Q = γ`); parts `chi_crit_delta`,
  `hasDerivAt_chi_crit`, `one_lt_gamma_div_xi_crit`;
* `MK:eq5.1` — the headline `exists_boundary_params_crit`; the paper's literal form (α := (d−1)q/χ(q)) is `eq51_crit`;
  consumer shapes `exists_boundary_hyps_crit`.

Also the shared record `Crit.Params` (MK-B's twin of `MinkowskiContent.Prop92.Params`, the §9 parameter order
l. 1250–1265 at δ = 0) and its existence `exists_params_crit`, for L81 and P92C (plan note; disagreement A28).

The proofs follow the scratch `planning/drafts/SV-D/Par.lean` (blueprint `MK-D.md` §4): MinkowskiContent's
`Boundary.exists_boundary_params` without its conjunct `d < χ(q)`, which fails at criticality (`χ ≤ d`, `chi_crit_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace CriticalCase.MK.Crit

open MinkowskiContent
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

/-- **Boundary-only exponents** (MK §5, l. 474–485: the choice of `q`, `α`, `P` before Lemma 5.1), for **every** `γ > 0`
(no regime hypothesis): MC's `Boundary.exists_boundary_params` without its conjunct `d < χ(q)` and without
`hγd : γ < √(2d)`. -/
theorem exists_boundary_params_bdry (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) (hΔ : 1 < γ / ξ) :
    ∃ q Pm α : ℝ, γ / ξ < q ∧ q < 2 * ((d : ℝ) / γ + γ / 2) / ξ ∧
      ((d : ℝ) - 1) * q / (γ / ξ) < chi ξ ((d : ℝ) / γ + γ / 2) q ∧ 1 < Pm ∧
      Pm * ((d : ℝ) - 1) < chi ξ ((d : ℝ) / γ + γ / 2) q ∧
      ((d : ℝ) - 1) * q / chi ξ ((d : ℝ) / γ + γ / 2) q < α ∧ α < γ / ξ ∧ Pm * α < q ∧ 1 < q := by
  set Q := (d : ℝ) / γ + γ / 2 with hQ
  set Δ := γ / ξ with hΔdef
  have hΔ0 : 0 < Δ := div_pos hγ hξ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  -- the only change: `Δ < 2Q/ξ` (true for every `γ > 0`) replaces `Δ < 2Q/ξ − Δ` (true only for `δ > 0`)
  have hΔQ : Δ < 2 * Q / ξ := Moments.div_lt_two_mul_div (by omega) hγ hξ
  have hf : ∀ᶠ q in 𝓝 Δ, ((d : ℝ) - 1) * q / Δ < chi ξ Q q := by
    have hc1 : ContinuousAt (fun q : ℝ => ((d : ℝ) - 1) * q / Δ) Δ := by fun_prop
    have hc2 : ContinuousAt (fun q : ℝ => chi ξ Q q) Δ := by unfold chi; fun_prop
    refine hc1.eventually_lt hc2 ?_
    rw [hQ, hΔdef, Moments.chi_div_eq d hγ.ne' hξ.ne', mul_div_assoc, div_self (div_pos hγ hξ).ne', mul_one]
    linarith
  have hlt : ∀ᶠ q in 𝓝 Δ, q < 2 * Q / ξ := Iio_mem_nhds hΔQ
  have hev : ∀ᶠ q in 𝓝[>] Δ, Δ < q ∧ q < 2 * Q / ξ ∧ ((d : ℝ) - 1) * q / Δ < chi ξ Q q :=
    (eventually_nhdsWithin_of_forall fun q hq => hq).and
      ((hlt.filter_mono nhdsWithin_le_nhds).and (hf.filter_mono nhdsWithin_le_nhds))
  obtain ⟨q, hq1, hq2, hq3⟩ := hev.exists
  have hq0 : 0 < q := hΔ0.trans hq1
  -- `χ(q) > d − 1` from (5.1) and `q > Δ` (replaces MC's use of `d < χ(q)`)
  have hlow : (d : ℝ) - 1 < ((d : ℝ) - 1) * q / Δ := by
    rw [lt_div_iff₀ hΔ0]; nlinarith
  have hχ1 : (d : ℝ) - 1 < chi ξ Q q := hlow.trans hq3
  have hχ0 : 0 < chi ξ Q q := hd1.trans hχ1
  set Pm : ℝ := (1 + chi ξ Q q / ((d : ℝ) - 1)) / 2 with hPm
  have hr1 : 1 < chi ξ Q q / ((d : ℝ) - 1) := by rw [one_lt_div hd1]; exact hχ1
  have hPm1 : 1 < Pm := by rw [hPm]; linarith
  have hPm2 : Pm < chi ξ Q q / ((d : ℝ) - 1) := by rw [hPm]; linarith
  have hPmχ : Pm * ((d : ℝ) - 1) < chi ξ Q q := (lt_div_iff₀ hd1).1 hPm2
  set lo := ((d : ℝ) - 1) * q / chi ξ Q q with hlo
  set hi := min Δ (q / Pm) with hhi
  have hlo1 : lo < Δ := by
    rw [hlo, div_lt_iff₀ hχ0]
    have := (div_lt_iff₀ hΔ0).1 hq3
    linarith
  have hlo2 : lo < q / Pm := by
    rw [hlo, div_lt_div_iff₀ hχ0 (by linarith)]
    nlinarith
  have hlohi : lo < hi := lt_min hlo1 hlo2
  refine ⟨q, Pm, (lo + hi) / 2, hq1, hq2, hq3, hPm1, hPmχ, by linarith, ?_, ?_, by linarith⟩
  · have : hi ≤ Δ := min_le_left _ _
    linarith
  · have h1 : (lo + hi) / 2 < q / Pm := by have : hi ≤ q / Pm := min_le_right _ _; linarith
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < Pm)).1 h1
    linarith

/-- `Q = γ` at criticality, from `γ² = 2d` (the form of SV-B's headlines). -/
theorem crit_Q_eq {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) : (d : ℝ) / γ + γ / 2 = γ := by
  field_simp
  nlinarith [hγd]

/-- `χ(Δ) = d` at `Q = γ` (`γ² = 2d`). -/
theorem chi_crit_delta {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ) : chi ξ γ (γ / ξ) = d := by
  have h := Moments.chi_div_eq d hγ.ne' hξ.ne'
  rwa [crit_Q_eq hγ hγd] at h

/-- `χ(q) = d − (ξ²/2)(q − Δ)²` at `Q = γ` (MK l. 507 at `δ = 0`); in particular `χ ≤ d` (no full-cube moment). -/
theorem chi_crit_eq {γ ξ : ℝ} (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ) (q : ℝ) :
    chi ξ γ q = d - ξ ^ 2 / 2 * (q - γ / ξ) ^ 2 := by
  have e : ξ ^ 2 / 2 * (q - γ / ξ) ^ 2 = ξ ^ 2 * q ^ 2 / 2 - ξ * γ * q + γ ^ 2 / 2 := by
    field_simp; ring
  unfold chi
  rw [e]
  linear_combination (1 / 2 : ℝ) * hγd

theorem chi_crit_le {γ ξ : ℝ} (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ) (q : ℝ) : chi ξ γ q ≤ d := by
  rw [chi_crit_eq hγd hξ q]
  have : 0 ≤ ξ ^ 2 / 2 * (q - γ / ξ) ^ 2 := by positivity
  linarith

/-- PAR: the δ-free part of `Boundary.exists_boundary_params` at `Q = γ` (no `d < χ(q)`). -/
theorem exists_boundary_params_crit (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    (hΔ : 1 < γ / ξ) :
    ∃ q Pm α : ℝ, γ / ξ < q ∧ q < 2 * γ / ξ ∧ ((d : ℝ) - 1) * q / (γ / ξ) < chi ξ γ q ∧ 1 < Pm ∧
      Pm * ((d : ℝ) - 1) < chi ξ γ q ∧ ((d : ℝ) - 1) * q / chi ξ γ q < α ∧ α < γ / ξ ∧ Pm * α < q ∧ 1 < q := by
  have h := exists_boundary_params_bdry hd hγ hξ hΔ
  rwa [crit_Q_eq hγ hγd] at h

/-- **PAR, consumer form**: the exponents in exactly the hypothesis shapes of MC's δ-free consumers
(`Boundary.exists_lintegral_coverExcess_*_le_min`: `hq hq' hp hα0 hpα hα hpχ`; `Toll.lintegral_tollB_rpow_le`:
`hq hq' hPb hα0 hPα hα hPχ`; `Prop92.lintegral_bdryZ_rpow_le`: `hq0 hq hR hα0 hRα hαq hRq`;
`Boundary.exists_lintegral_diamIn_skeleton_le`/`_children_le`: `hq hq' hχ`), at `Q = γ`. -/
theorem exists_boundary_hyps_crit (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    (hΔ : 1 < γ / ξ) :
    ∃ q Pm α : ℝ, γ / ξ < q ∧ 1 < q ∧ 0 < q ∧ q < 2 * γ / ξ ∧ (d : ℝ) - 1 < chi ξ γ q ∧ 1 < Pm ∧ 0 < α ∧
      α < γ / ξ ∧ Pm * α ≤ q ∧ ((d : ℝ) - 1) * q < chi ξ γ q * α ∧ ((d : ℝ) - 1) * Pm < chi ξ γ q := by
  obtain ⟨q, Pm, α, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_boundary_params_crit hd hγ hγd hξ hΔ
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hΔ0 : 0 < γ / ξ := div_pos hγ hξ
  have hq0 : 0 < q := hΔ0.trans h1
  have hχ1 : (d : ℝ) - 1 < chi ξ γ q := by
    have : (d : ℝ) - 1 < ((d : ℝ) - 1) * q / (γ / ξ) := by rw [lt_div_iff₀ hΔ0]; nlinarith
    linarith
  have hχ0 : 0 < chi ξ γ q := hd1.trans hχ1
  have hα0 : 0 < α := lt_of_le_of_lt (div_nonneg (mul_nonneg hd1.le hq0.le) hχ0.le) h6
  refine ⟨q, Pm, α, h1, h9, hq0, h2, hχ1, h4, hα0, h7, h8.le, ?_, by linarith⟩
  have := (div_lt_iff₀ hχ0).1 h6
  linarith

/-- `Δ > 1` at `Q = γ` (MC's `Moments.one_lt_gamma_div_xi` after `crit_Q_eq`). -/
theorem one_lt_gamma_div_xi_crit [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : HigherDimLQGMetric.DistRd d → HigherDimLQGMetric.ContMetric d}
    (hD : HigherDimLQGMetric.IsStrongExpMetric d ξ γ D) : 1 < γ / ξ := by
  refine Moments.one_lt_gamma_div_xi hd hγ hξ (D := D) ?_
  rwa [crit_Q_eq hγ hγd]


/-- `χ'(Δ) = ξ(Q − γ) = 0` at `Q = γ` (MK l. 461 at δ = 0). -/
theorem hasDerivAt_chi_crit {γ ξ : ℝ} (hξ : 0 < ξ) : HasDerivAt (fun s => chi ξ γ s) 0 (γ / ξ) := by
  have h := Moments.hasDerivAt_chi_div ξ γ γ hξ.ne'
  rwa [sub_self, mul_zero] at h

/-- **Node `MK:s4.4-delta-gt-one`** (MK §4.4, l. 461–468, at `P0`: `Q = γ`, `γ² = 2d`): for a strong exponential metric
with parameters `(ξ, Q = γ)`, `χ(Δ) = d`, `χ'(Δ) = 0`, and necessarily `Δ = γ/ξ > 1`. -/
theorem delta_crit [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : HigherDimLQGMetric.DistRd d → HigherDimLQGMetric.ContMetric d}
    (hD : HigherDimLQGMetric.IsStrongExpMetric d ξ γ D) :
    chi ξ γ (γ / ξ) = d ∧ HasDerivAt (fun s => chi ξ γ s) 0 (γ / ξ) ∧ 1 < γ / ξ :=
  ⟨chi_crit_delta hγ hγd hξ, hasDerivAt_chi_crit hξ, one_lt_gamma_div_xi_crit hd hγ hγd hξ hD⟩

/-- **Node `MK:eq5.1`, literal form** (MK l. 472–485 at `P0`): there is `q ∈ (Δ, 2Q/ξ)` (here `2Q/ξ = 2γ/ξ`) with
(5.1) `χ(q) > (d−1)q/Δ`; in particular `χ(q) > d − 1` and `α := (d−1)q/χ(q) < Δ`; and there is `P > 1` with
`P < χ(q)/(d−1)`, and the same holds for every smaller exponent in `(1, P]`. -/
theorem eq51_crit (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ) (hΔ : 1 < γ / ξ) :
    ∃ q P : ℝ, γ / ξ < q ∧ q < 2 * γ / ξ ∧ ((d : ℝ) - 1) * q / (γ / ξ) < chi ξ γ q ∧ (d : ℝ) - 1 < chi ξ γ q ∧
      ((d : ℝ) - 1) * q / chi ξ γ q < γ / ξ ∧ 1 < P ∧ ∀ P' : ℝ, 1 < P' → P' ≤ P → P' < chi ξ γ q / ((d : ℝ) - 1) := by
  obtain ⟨q, Pm, α, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := exists_boundary_params_crit hd hγ hγd hξ hΔ
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hχ1 : (d : ℝ) - 1 < chi ξ γ q := by
    have : 0 < Pm * ((d : ℝ) - 1) - ((d : ℝ) - 1) := by nlinarith
    linarith
  refine ⟨q, Pm, h1, h2, h3, hχ1, h6.trans h7, h4, fun P' _ hP' => ?_⟩
  rw [lt_div_iff₀ hd1]
  calc P' * ((d : ℝ) - 1) ≤ Pm * ((d : ℝ) - 1) := mul_le_mul_of_nonneg_right hP' hd1.le
    _ < chi ξ γ q := h5

/-! ## `Crit.Params`: the §9 exponent cascade at δ = 0 -/

/-- **`Crit.Params`** (MK-B §3.10, the twin of `MinkowskiContent.Prop92.Params` at δ = 0): the exponents of MK §9
(l. 1250–1265) in the paper's order, built on PAR's boundary split. The external inputs are L81's `R₀ > 1` and
`lam > Δ` (`lemma81_crit`) and TT-2's `rb > Δ` (`lintegral_cubeExcess_rpow_le_frac`), passed as numbers.

1. PAR: `q, Pm, α` in the consumer shapes of `exists_boundary_hyps_crit`; then `R ∈ (1, R₀]` with `R < Pm` (L81, caps,
   boundary terms); the paper's `b = min(q, q̂, λ)` with `q̂ = q`.
2. `s ∈ (0, 1/2)` with `α(1+s) < Δ` and `b(1−s) > Δ`.
3. `u ∈ (Δ/(Δ+s), 1)`.
4. `r₀ ∈ (Δ, rb)` and `p ∈ (u, Δ/r₀)` with `u/p + (1−u)/R < 1`.
5. `κ` (the paper's `κ₀`): positive and at most each of `su`, `Δ − α(1+s)`, `b(1−s) − Δ`, `u(r₀+s) − Δ`.
6. `P ∈ (1, R)` with `u/p + (P−u)/R ≤ 1` and `(P−1)Δ < κ/8`. -/
structure Params (d : ℕ) (γ ξ R₀ lam rb : ℝ) where
  q : ℝ
  Pm : ℝ
  α : ℝ
  R : ℝ
  s : ℝ
  u : ℝ
  r₀ : ℝ
  p : ℝ
  κ : ℝ
  P : ℝ
  hΔq : γ / ξ < q
  hq0 : 0 < q
  hq : q < 2 * γ / ξ
  hχ : (d : ℝ) - 1 < chi ξ γ q
  hPm1 : 1 < Pm
  hα0 : 0 < α
  hαΔ : α < γ / ξ
  hPmα : Pm * α ≤ q
  hαq : ((d : ℝ) - 1) * q < chi ξ γ q * α
  hPmχ : ((d : ℝ) - 1) * Pm < chi ξ γ q
  hR1 : 1 < R
  hRR₀ : R ≤ R₀
  hRPm : R < Pm
  hs0 : 0 < s
  hs : s < 1 / 2
  hαs : α * (1 + s) < γ / ξ
  hqs : γ / ξ < q * (1 - s)
  hlams : γ / ξ < lam * (1 - s)
  hu : γ / ξ / (γ / ξ + s) < u
  hu1 : u < 1
  hr₀ : γ / ξ < r₀
  hr₀b : r₀ < rb
  hup : u < p
  hpr : p < γ / ξ / r₀
  hupR : u / p + (1 - u) / R < 1
  hκ0 : 0 < κ
  hκsu : κ ≤ s * u
  hκα : κ ≤ γ / ξ - α * (1 + s)
  hκq : κ ≤ q * (1 - s) - γ / ξ
  hκlam : κ ≤ lam * (1 - s) - γ / ξ
  hκr : κ ≤ u * (r₀ + s) - γ / ξ
  hP1 : 1 < P
  hPR : P < R
  hPu : u / p + (P - u) / R ≤ 1
  hPκ : (P - 1) * (γ / ξ) < κ / 8

namespace Params

variable {γ ξ R₀ lam rb : ℝ} (pa : Params d γ ξ R₀ lam rb)

theorem R_mul_α_le : pa.R * pa.α ≤ pa.q :=
  (mul_le_mul_of_nonneg_right pa.hRPm.le pa.hα0.le).trans pa.hPmα

theorem sub_one_mul_R_lt (hd : 2 ≤ d) : ((d : ℝ) - 1) * pa.R < chi ξ γ pa.q := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact (mul_le_mul_of_nonneg_left pa.hRPm.le hd1).trans_lt pa.hPmχ

theorem P_mul_α_le : pa.P * pa.α ≤ pa.q :=
  (mul_le_mul_of_nonneg_right (pa.hPR.trans pa.hRPm).le pa.hα0.le).trans pa.hPmα

theorem u_pos (hγ : 0 < γ) (hξ : 0 < ξ) : 0 < pa.u :=
  lt_trans (div_pos (div_pos hγ hξ) (by linarith [div_pos hγ hξ, pa.hs0])) pa.hu

theorem p_lt_one (hγ : 0 < γ) (hξ : 0 < ξ) : pa.p < 1 := by
  have hr : 0 < pa.r₀ := (div_pos hγ hξ).trans pa.hr₀
  have : γ / ξ / pa.r₀ < 1 := (div_lt_one hr).2 pa.hr₀
  linarith [pa.hpr]

end Params

set_option maxHeartbeats 400000 in
/-- **The §9 parameter order at δ = 0** (`Crit.Params` exists): for `γ² = 2d`, `Δ = γ/ξ > 1` and any L81/TT-2
exponents `R₀ > 1`, `lam > Δ`, `rb > Δ`. -/
theorem exists_params_crit (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    (hΔ : 1 < γ / ξ) {R₀ lam rb : ℝ} (hR₀ : 1 < R₀) (hlam : γ / ξ < lam) (hrb : γ / ξ < rb) :
    Nonempty (Params d γ ξ R₀ lam rb) := by
  obtain ⟨q, Pm, α, hΔq, -, hq0, hq, hχ, hPm1, hα0, hαΔ, hPmα, hαq, hPmχ⟩ :=
    exists_boundary_hyps_crit hd hγ hγd hξ hΔ
  set Δ : ℝ := γ / ξ with hΔdef
  have hΔ0 : 0 < Δ := by linarith
  have hlam0 : 0 < lam := by linarith
  clear_value Δ
  -- 1. `R`
  set R : ℝ := min R₀ ((1 + Pm) / 2) with hRdef
  have hR1 : 1 < R := lt_min hR₀ (by linarith)
  have hRR₀ : R ≤ R₀ := min_le_left _ _
  have hRPm : R < Pm := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hR0 : 0 < R := by linarith
  clear_value R
  -- 2. `s`
  set s : ℝ := min (1 / 4) (min ((Δ - α) / (2 * α)) (min ((q - Δ) / (2 * q)) ((lam - Δ) / (2 * lam))))
    with hsdef
  have hs1 : s ≤ (Δ - α) / (2 * α) := (min_le_right _ _).trans (min_le_left _ _)
  have hs2 : s ≤ (q - Δ) / (2 * q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : s ≤ (lam - Δ) / (2 * lam) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs0 : 0 < s := lt_min (by norm_num) (lt_min (div_pos (by linarith) (by positivity))
    (lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) (by positivity))))
  have hs14 : s ≤ 1 / 4 := min_le_left _ _
  clear_value s
  have hαs : α * (1 + s) < Δ := by
    have : α * s ≤ (Δ - α) / 2 := by
      calc α * s ≤ α * ((Δ - α) / (2 * α)) := mul_le_mul_of_nonneg_left hs1 hα0.le
        _ = (Δ - α) / 2 := by field_simp
    nlinarith
  have hqs : Δ < q * (1 - s) := by
    have : q * s ≤ (q - Δ) / 2 := by
      calc q * s ≤ q * ((q - Δ) / (2 * q)) := mul_le_mul_of_nonneg_left hs2 hq0.le
        _ = (q - Δ) / 2 := by field_simp
    nlinarith
  have hlams : Δ < lam * (1 - s) := by
    have : lam * s ≤ (lam - Δ) / 2 := by
      calc lam * s ≤ lam * ((lam - Δ) / (2 * lam)) := mul_le_mul_of_nonneg_left hs3 hlam0.le
        _ = (lam - Δ) / 2 := by field_simp
    nlinarith
  -- 3. `u`
  have hΔs : 0 < Δ + s := by linarith
  have hfr : Δ / (Δ + s) < 1 := (div_lt_one hΔs).2 (by linarith)
  set u : ℝ := (Δ / (Δ + s) + 1) / 2 with hudef
  have hu : Δ / (Δ + s) < u := by linarith
  have hu1 : u < 1 := by linarith
  have hu0 : 0 < u := lt_trans (div_pos hΔ0 hΔs) hu
  clear_value u
  -- 4. `r₀` and `p`
  have hden : 0 < 1 - (1 - u) / R := by
    have : (1 - u) / R < 1 := (div_lt_one hR0).2 (by linarith)
    linarith
  set pst : ℝ := u / (1 - (1 - u) / R) with hpst
  have hpst_u : u < pst := by
    rw [hpst, lt_div_iff₀ hden]
    have : 0 < (1 - u) / R := div_pos (by linarith) hR0
    nlinarith
  have hpst1 : pst < 1 := by
    rw [hpst, div_lt_one hden]
    have : (1 - u) / R < 1 - u := div_lt_self (by linarith) hR1
    linarith
  have hpst0 : 0 < pst := hu0.trans hpst_u
  have h2pst : u / pst = 1 - (1 - u) / R := by rw [hpst]; field_simp
  clear_value pst
  have hΔpst : Δ < Δ / pst := by rw [lt_div_iff₀ hpst0]; nlinarith
  set r₀ : ℝ := (Δ + min rb (Δ / pst)) / 2 with hr₀def
  have hmin : Δ < min rb (Δ / pst) := lt_min hrb hΔpst
  have hr₀ : Δ < r₀ := by linarith
  have hr₀b : r₀ < rb := by have := min_le_left rb (Δ / pst); linarith
  have hr₀p : r₀ < Δ / pst := by have := min_le_right rb (Δ / pst); linarith
  have hr₀0 : 0 < r₀ := hΔ0.trans hr₀
  clear_value r₀
  have hpstr : pst < Δ / r₀ := by
    rw [lt_div_iff₀ hr₀0]
    have := (lt_div_iff₀ hpst0).1 hr₀p
    linarith
  set p : ℝ := (pst + Δ / r₀) / 2 with hpdef
  have hpst_p : pst < p := by linarith
  have hpr : p < Δ / r₀ := by linarith
  clear_value p
  have hup : u < p := hpst_u.trans hpst_p
  have hp0 : 0 < p := hu0.trans hup
  have hupR : u / p + (1 - u) / R < 1 := by
    have h1 : u / p < u / pst := div_lt_div_of_pos_left hu0 hpst0 hpst_p
    linarith [h2pst]
  -- 5. `κ`
  have hur : Δ < u * (r₀ + s) := by
    have h1 : Δ < u * (Δ + s) := by
      have := (div_lt_iff₀ hΔs).1 hu
      linarith
    have h2 : u * (r₀ + s) - u * (Δ + s) = u * (r₀ - Δ) := by ring
    have h3 : 0 < u * (r₀ - Δ) := mul_pos hu0 (by linarith)
    linarith
  set κ : ℝ := min (min (s * u) (Δ - α * (1 + s))) (min (q * (1 - s) - Δ) (min (lam * (1 - s) - Δ) (u * (r₀ + s) - Δ)))
    with hκdef
  have hκ0 : 0 < κ := lt_min (lt_min (by positivity) (by linarith))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hκsu : κ ≤ s * u := (min_le_left _ _).trans (min_le_left _ _)
  have hκα : κ ≤ Δ - α * (1 + s) := (min_le_left _ _).trans (min_le_right _ _)
  have hκq : κ ≤ q * (1 - s) - Δ := (min_le_right _ _).trans (min_le_left _ _)
  have hκlam : κ ≤ lam * (1 - s) - Δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκr : κ ≤ u * (r₀ + s) - Δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value κ
  -- 6. `P`
  set g : ℝ := 1 - u / p - (1 - u) / R with hg
  have hg0 : 0 < g := by linarith
  clear_value g
  set e : ℝ := min (min ((R - 1) / 2) (g * R)) (κ / (16 * Δ)) with hedef
  have he0 : 0 < e := lt_min (lt_min (by linarith) (by positivity)) (by positivity)
  have he1 : e ≤ (R - 1) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : e ≤ g * R := (min_le_left _ _).trans (min_le_right _ _)
  have he3 : e ≤ κ / (16 * Δ) := min_le_right _ _
  clear_value e
  have he4 : e * Δ ≤ κ / 16 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Δ)).1 he3
    linarith
  have hPu : u / p + (1 + e - u) / R ≤ 1 := by
    have h1 : (1 + e - u) / R = (1 - u) / R + e / R := by ring
    have h2 : e / R ≤ g := by rw [div_le_iff₀ hR0]; exact he2
    rw [h1]
    linarith
  have hPκ : (1 + e - 1) * Δ < κ / 8 := by
    have h2 : (1 + e - 1) * Δ = e * Δ := by ring
    rw [h2]
    linarith
  subst hΔdef
  exact ⟨⟨q, Pm, α, R, s, u, r₀, p, κ, 1 + e, hΔq, hq0, hq, hχ, hPm1, hα0, hαΔ, hPmα, hαq, hPmχ, hR1, hRR₀,
    hRPm, hs0, by linarith, hαs, hqs, hlams, hu, hu1, hr₀, hr₀b, hup, hpr, hupR, hκ0, hκsu, hκα, hκq, hκlam, hκr,
    by linarith, by linarith, hPu, hPκ⟩⟩

end CriticalCase.MK.Crit
