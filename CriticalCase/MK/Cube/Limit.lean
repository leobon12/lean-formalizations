import CriticalCase.MK.Cube.Average

/-! # CUBE0 (δ = 0): the averaged limit (13.5) along `ε_j = e^{−ξ√j}`

`ae_tendsto_vbar_seq_crit`: a.s. `e^{−γ√j} ∫_{Z₀} V̄_{ε_j}(cube z L) dz → c_ρ ∫ w dM` (`c_ρ = cRhoCrit`, `b_γ = 1`),
for every measure family `M` with `CubeChaosFacts` and harmonic limit `H` with `BOccAt`.

Copy of `MinkowskiContent.Cube.ae_tendsto_vbar_seq` with the δ = 0 changes of blueprint MK-A §4 step 3:
* B-OCC comes from `hOcc : BOccAt …` (no `IsParam`); its absolute bound (i) holds only on the barrier event `E_a(K)`
  (at δ = 0 the unkilled scale sums have infinite mean, MK-A F4), so it is used at the barrier index of `ω`;
* (10.5) comes from `hM.eq105` (with `b_γ = 1`, so no `2δ`), the barrier cover (10.4) from `hM.barrier_ae`, the
  a.e. telescope from `ae_ae_tendsto_diam_desc_crit` (`Average.lean`).

Reused unchanged: `Cube.integral_vbar_eq_tsum` (telescope (13.1) + translation (13.3) + scaling (13.4) + Fubini),
`Cube.phiN`, `Cube.height_sub_eq`, `Cube.exists_measurable_scount`, `Cube.ae_ae_chiBar_eq_phiRho`,
`Cube.isLocalMarks_fineMark` and the `wn`/`wlim` weight lemmas.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Cube (BTollStatement markLaw phiRho profR IsRadDensity vbar wlim wn fineMark phiN)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ} [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(13.5) along `ε_j = e^{−ξ√j}` at δ = 0**: a.s., every average is integrable and
`e^{−γ√j} ∫_{Z₀} V̄_{ε_j}(cube z L) dz → c_ρ ∫ w dM`. -/
theorem ae_tendsto_vbar_seq_crit (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ} (hM : CubeChaosFacts P W γ M H)
    (hOcc : BOccAt P W γ (profR d) H) {m : ℕ} (hm : 2 ≤ m) (hToll : BTollStatement d ξ γ D m)
    (hShr : ShrinkAt P W D) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (b : Fin d → ℝ) {η : ℝ} (_hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᵐ ω ∂P, (∀ j : ℕ, Integrable (fun z : Rd d => vbar ρ (D (fieldX P W ω)) (fun i => z i) L
        (Real.exp (-(ξ * Real.sqrt j)))) (volume.restrict (cube b η))) ∧
      Tendsto (fun j : ℕ => Real.exp (-(γ * Real.sqrt j)) *
        ∫ z in cube b η, vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j))))
      atTop (𝓝 (cRhoCrit ξ γ D ρ m * ∫ x, wlim L b η x ∂(M ω))) := by
  have := hW.isProbabilityMeasure
  have hm0 : 0 < m := by omega
  have ht₀ : 0 ≤ -Real.log L := by have := Real.log_nonpos hL.le hL1; linarith
  have hℓ : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hmk := Cube.isLocalMarks_fineMark hD hW hρ.measurable hm0 ht₀ hℓ.le
  obtain ⟨η', κ', C, p, hη', hκ', hC, hp1, hφ1, hφp⟩ := hToll ρ vl vu hρ
  have hK : IsCompact (cube b (η + L)) := Scale.isCompact_cube _ _
  have hwm := (Cube.continuous_wlim (d := d) L b η).measurable
  have hw1 : ∀ x, |wlim L b η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Cube.wlim_nonneg L b η x)]; exact Cube.wlim_le_one L b hη1 x
  have hws1 : ∀ n x, |wn m L b η n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (Cube.wn_nonneg m hL.le b η n x)]; exact Cube.wn_le_one hm0 hL.le hL1 b η n x
  have hwK : ∀ x ∉ cube b (η + L), wlim L b η x = 0 := fun x hx => Cube.wlim_eq_zero hx
  have hwsK : ∀ n, ∀ x ∉ cube b (η + L), wn m L b η n x = 0 := fun n x hx => Cube.wn_eq_zero hL.le n hx hm0
  have hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |wn m L b η n x - wlim L b η x| ≤ ε := by
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => (d : ℝ) * (2 * (L / (m : ℝ) ^ n))) atTop (𝓝 0) := by
      simpa using ((Cube.tendsto_div_pow_atTop (L := L) hm).const_mul 2).const_mul (d : ℝ)
    filter_upwards [h0.eventually (Iic_mem_nhds hε)] with n hn x
    exact (Cube.abs_wn_sub_wlim_le hm0 hL hL1 b η n x).trans hn
  have hocc := fun a : ℕ => hOcc (markLaw D ρ m)
    (fineMark P W D ρ m (-Real.log L) (Real.log m)) (profR d + 2) (-Real.log L) (Real.log m)
    (by linarith [Cube.profR_pos (d := d)]) ht₀ hℓ hmk (phiRho ξ m) η' κ' C p hη' hκ' hC hp1 hφ1 hφp
    ((a : ℝ) + 1) ((a : ℝ) + 1) (by positivity) (cube b (η + L)) hK (wlim L b η) (wn m L b η) 1 hwm
    (Cube.measurable_wn m L b η) hw1 hws1 hwK hwsK hconv
  obtain ⟨SB, hSB, hSBae⟩ := Cube.exists_measurable_scount hD hW hρ.measurable
  have hsc := Cube.ae_ae_chiBar_eq_phiRho hD hW hρ hm0 hL hL1
  have htel := ae_ae_tendsto_diam_desc_crit hD hW hShr hm hL hL1
  have hocc' := ae_all_iff.2 hocc
  have hcc : HasCompactSupport (wlim L b η) := HasCompactSupport.intro hK hwK
  have htsK : tsupport (wlim L b η) ⊆ cube b (η + L) :=
    closure_minimal (Function.support_subset_iff'.2 hwK) hK.isClosed
  have h105 := ae_all_iff.2 fun a : ℕ => hM.eq105 ((a : ℝ) + 1) (by positivity) _ hK (wlim L b η)
    (Cube.continuous_wlim L b η) hcc htsK
  have hbar : ∀ᵐ ω ∂P, ω ∈ ⋃ a : ℕ, barrier P W γ a (cube b (η + L)) :=
    measure_eq_zero_iff_ae_notMem.1 (hM.barrier_ae _ hK) |>.mono fun ω hω => by simpa using hω
  filter_upwards [hSBae, hsc, htel, hocc', h105, hbar] with ω hSBω hscω htelω hoccω h105ω hbarω
  obtain ⟨a, ha⟩ := mem_iUnion.1 hbarω
  have ha' : ω ∈ barrier P W γ ((a : ℝ) + 1) (cube b (η + L)) :=
    Chaos.barrier_mono (by linarith) subset_rfl ha
  obtain ⟨hiω, hlim⟩ := hoccω a ha'
  have hfin : ∀ j : ℕ, ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log L + n * Real.log m)) *
      |wn m L b η n x| * |phiN P W D ρ ξ γ m L n j x ω|) < ⊤ := fun j => by
    have h := hiω j
    simp only [Cube.height_sub_eq] at h
    exact h
  have key := fun j : ℕ => Cube.integral_vbar_eq_tsum (W := W) (Q := γ) hρ hm0 hL b η hSB hSBω hscω htelω j
    (hfin j)
  refine ⟨fun j => (key j).1, ?_⟩
  simp only [Cube.height_sub_eq] at hlim
  have hlim2 := hlim.const_mul (Real.exp (γ * ((a : ℝ) + 1)))
  convert hlim2 using 1
  · funext j
    rw [(key j).2, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [h105ω a ha', cRhoCrit]
    ring_nf

/-- **`φ_ρ` is admissible for Theorem 12.1** (`s13.1-phi-rho-admissible`, premise discharge): `φ_ρ` is jointly
measurable (`Cube.measurable_phiRho`) and satisfies (12.1)–(12.2) for `r = 1` and some `r = p > 1` under the mark law
(B-TOLL, P92C's headline `bTollStatement_crit` at `m = 2`). -/
theorem phiRho_admissible_crit {m : ℕ} (hToll : BTollStatement d ξ γ D m) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : IsRadDensity ρ vl vu) :
    Measurable (fun p : ℝ × C(Profile.PBall d (profR d), ℝ) × Cube.MarkSp d m => phiRho ξ m p.1 p.2.1 p.2.2) ∧
      ∃ η κ C p : ℝ, 0 < η ∧ 0 < κ ∧ 0 ≤ C ∧ 1 < p ∧
        Profile.ProfChar (markLaw D ρ m) (phiRho ξ m) γ η κ C 1 ∧
        Profile.ProfChar (markLaw D ρ m) (phiRho ξ m) γ η κ C p :=
  ⟨Cube.measurable_phiRho ξ m, hToll ρ vl vu hρ⟩

/-- **(13.2) at δ = 0: `c_ρ` is an absolutely convergent integral** (`eq13.2`): the `u`-integrand
`e^{γu} E[φ_ρ(u, g_*, Z)]` of `cRhoCrit` is Lebesgue integrable (`ProfChar.integrable_cPhi_integrand`, with
`g_*` realized on the standard white noise, `map_gStar`, and `E e^{C‖g_*‖} < ∞`, `lintegral_exp_norm_gStar_le`). -/
theorem integrable_cRhoCrit_integrand {m : ℕ} (hToll : BTollStatement d ξ γ D m) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : IsRadDensity ρ vl vu) :
    Integrable (fun u : ℝ => Real.exp (γ * u) * ∫ g, ∫ z, phiRho ξ m u g z ∂(markLaw D ρ m)
      ∂(Profile.profLaw d (profR d) γ)) := by
  obtain ⟨η, κ, C, p, hη, -, hC, -, hφ1, -⟩ := hToll ρ vl vu hρ
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  set G := Profile.gStar Profile.stdP (ConformalDimension.Field.stdWN d) (profR d) γ
  have hG : Measurable G := Profile.measurable_gStar _ _
  have hint : Integrable (fun ω => Real.exp (C * ‖G ω‖)) Profile.stdP := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hG.norm)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    exact (Profile.lintegral_exp_norm_gStar_le hW Cube.profR_pos γ hC).trans_lt ENNReal.ofReal_lt_top
  have h := hφ1.integrable_cPhi_integrand hC hη hG hint
  rwa [Profile.map_gStar hW] at h

end CriticalCase.MK.Crit
