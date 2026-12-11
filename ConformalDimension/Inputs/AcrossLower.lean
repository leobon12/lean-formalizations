import ConformalDimension.Inputs.Dim2.Grid
import HigherDimLQGMetric.Sharp.W2Arith
import HigherDimLQGMetric.Sharp.GridNear
import HigherDimLQGMetric.Sec4.Lemma45Geom
import HigherDimLQGMetric.Events.ScaledEvent

/-!
# The across lower tail (blueprint D, Lemma 2.3; node D1.3a; NEW)

For a sharp weak metric `D` at `(ξ, Q)` with `ξ > 0`, `Q ≥ 0`, in every dimension `d ≥ 2`, and for `0 < a < b`,
every `p > 0`: there is `C` such that for every whole-space LGF `h`, `r > 0`, `z`, `A ≥ 1`,

  `P[D_h(across A_{ar,br}(z)) < A⁻¹ 𝔰_r(z)] ≤ C A^{-p}`,   `𝔰_r(z) = r^{ξQ} e^{ξ h_r(z)}`.

This is the lower half of [2, Prop 4.7] (Contreras Hip–Zhuang), which the HigherDimLQGMetric library did not
formalize. The proof mirrors HDM's upper half (`setDist_upper_superpoly`, `Sharp/W2Upper.lean:112`):

1. *(one scale)* the lower-good event `acrossGood c w ρ := {D_h(across A_{ρ/2,ρ}(w)) ≥ c 𝔰_ρ(w)}` has probability
   at least any prescribed `p₀ < 1` for a suitable `c > 0`, uniformly in `h, w, ρ` (`acrossGood_prob_ge`, from the
   tightness bound `IsWeakExpMetric.scaledAcrossLower`);
2. *(measurability modulo constants)* it is a.s. equal to an event of `fieldSigma0 h (ann w (ρ/4) (4ρ))`
   (`acrossGood_aeEventIn`, from `IsWeakExpMetric.exists_shellVersions`);
3. *(good radii everywhere)* with probability `1 - O(ε^M)` every point of the grid `(ε²r/(10d)) ℤ^d ∩ B(0, r/ε)`
   (shifted by `z`) has a good dyadic radius in `[ε² r, ε r]` (`acrossGood_everywhere`, from the relaxed copy
   `Dim2.w2_goodScales_shifted` of Lemma A.1's grid form);
4. *(Gaussian control)* the relaxed copy `Dim2.w2_lemma49_grid_shifted` of [2, Lemma 4.9];
5. *(deterministic)* on the good events every pair `u ∈ ∂B_{ar}(z)`, `v ∈ ∂B_{br}(z)` has
   `D_h(u, v) ≥ c ε^{2ξQ + ξ√M} 𝔰_r(z)` (`across_lower_det`): a grid point `w` near `u` has a good radius `ρ`, any
   path from `u` to `v` crosses `A_{ρ/2,ρ}(w)` (length metric), and `𝔰_ρ(w) ≥ ε^{2ξQ+ξ√M} 𝔰_r(z)`;
6. *(parameters)* `ε = A^{-1/(2κ)}`, `κ = 2ξQ + ξ√M`, with `M` so large that `(M/8 - 3d - 2) ≥ 2κp`
   (`across_choose_gaussian_exponent`), and `w2_power_choice`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension

open MeasureTheory Set Metric
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open scoped ENNReal

variable {d : ℕ}

/-- The lower-good across event at center `w` and radius `ρ`: `D_g(across A_{ρ/2,ρ}(w)) ≥ c 𝔰_ρ(w)`. -/
def acrossGood (ξ Q : ℝ) (D : DistRd d → ContMetric d) (g : DistRd d) (c : ℝ) (w : Rd d)
    (ρ : ℝ) : Prop :=
  ENNReal.ofReal (c * sNorm ξ Q g ρ w) ≤ acrossDist (D g) w (ρ / 2) ρ

/-- Moving a positive real factor across an `ℝ≥0∞` inequality. -/
theorem ofReal_mul_le_iff_le_inv_mul {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (X : ℝ≥0∞) :
    ENNReal.ofReal (x * s) ≤ X ↔ ENNReal.ofReal x ≤ ENNReal.ofReal s⁻¹ * X := by
  have hq0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hqt : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_mul hx, ← ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl hqt),
    div_eq_mul_inv, ENNReal.ofReal_inv_of_pos hs, mul_comm]

/-- **Step 2.** The lower-good across event is measurable modulo constants: it is a.s. equal to an event of the
mean-zero field pairings in `A(w, ρ/4, 4ρ)` (pattern of `w2GoodSphere_aeEventIn`). -/
theorem acrossGood_aeEventIn {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsSharpWeakExpMetric d ξ Q D) (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P)
    (w : Rd d) {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ} (hc : 0 ≤ c) :
    AEEventIn P (fieldSigma0 h (ann w (ρ / 4) (4 * ρ))) {ω | acrossGood ξ Q D (h ω) c w ρ} := by
  obtain ⟨_, Facross, _, hFm, hFae⟩ := hD.exists_shellVersions hd hh w hρ
  refine ⟨{ω | ENNReal.ofReal (c * ρ ^ (ξ * Q)) ≤ Facross ω},
    measurableSet_le measurable_const hFm, ?_⟩
  filter_upwards [hFae] with ω hω
  apply propext
  change ENNReal.ofReal (c * sNorm ξ Q (h ω) ρ w) ≤ acrossDist (D (h ω)) w (ρ / 2) ρ ↔
    ENNReal.ofReal (c * ρ ^ (ξ * Q)) ≤ Facross ω
  rw [hω.2]
  have hx : 0 ≤ c * ρ ^ (ξ * Q) := mul_nonneg hc (Real.rpow_nonneg hρ.le _)
  have he : c * sNorm ξ Q (h ω) ρ w =
      (c * ρ ^ (ξ * Q)) * Real.exp (ξ * sphereAvg (h ω) ρ w) := by
    unfold sNorm
    ring
  rw [he, ofReal_mul_le_iff_le_inv_mul hx (Real.exp_pos _), ← Real.exp_neg, ← neg_mul]

/-- The scaled form of the lower-good event: `acrossDist` of the normalized metric at least `c`. -/
theorem acrossGood_of_scaled {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsSharpWeakExpMetric d ξ Q D) (g : DistRd d) {c : ℝ} (hc : 0 ≤ c) (w : Rd d)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ENNReal.ofReal c ≤ acrossDist (weakScaledMetric ξ D (fun s => s ^ (ξ * Q)) g hρ w
      (hD.c_pos ρ hρ)) 0 (1 / 2) 1) :
    acrossGood ξ Q D g c w ρ := by
  have hpos : 0 < sNorm ξ Q g ρ w := sNorm_pos ξ Q g hρ w
  have hfac : (ρ ^ (ξ * Q))⁻¹ * Real.exp (-ξ * sphereAvg g ρ w) = (sNorm ξ Q g ρ w)⁻¹ := by
    unfold sNorm
    rw [show -ξ * sphereAvg g ρ w = -(ξ * sphereAvg g ρ w) by ring, Real.exp_neg, mul_inv_rev]
    ring
  rw [weakScaledMetric_acrossDist, hfac] at hs
  unfold acrossGood
  exact (ofReal_mul_le_iff_le_inv_mul hc hpos _).2 hs

/-- **Step 1.** For every threshold `p < 1` the lower-good across event has probability at least `p` for a suitable
`c > 0`, uniformly in the field, the center and the radius (pattern of `w2_goodSphere_prob_ge`). -/
theorem acrossGood_prob_ge {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsSharpWeakExpMetric d ξ Q D) (hd : 2 ≤ d) {p : ℝ} (hp : p < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        ∀ w : Rd d, ∀ ρ : ℝ, 0 < ρ →
        ENNReal.ofReal p ≤ P {ω | acrossGood ξ Q D (h ω) c w ρ} := by
  let δ : ℝ := (1 - p) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hp]
  obtain ⟨c, hc, hLower⟩ := hD.scaledAcrossLower hd
    (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨c, hc, ?_⟩
  intro Ω _ P _ h hh w ρ hρ
  let G : Set Ω := {ω | acrossGood ξ Q D (h ω) c w ρ}
  let B : Set Ω := {ω | acrossDist (weakScaledMetric ξ D (fun s => s ^ (ξ * Q)) (h ω) hρ w
    (hD.c_pos ρ hρ)) 0 (1 / 2) 1 < ENNReal.ofReal c}
  obtain ⟨F, hFm, hEq⟩ := acrossGood_aeEventIn hD hd hh w hρ hc.le
  have hFambient : MeasurableSet F := fieldSigma0_le_ambient hh.measurable _ F hFm
  have hEc : P Fᶜ < ENNReal.ofReal δ := by
    have hmono : P Fᶜ ≤ P B := by
      apply measure_mono_ae
      filter_upwards [hEq] with ω heq hω
      by_contra hnot
      have hscaled : ENNReal.ofReal c ≤ acrossDist (weakScaledMetric ξ D (fun s => s ^ (ξ * Q))
          (h ω) hρ w (hD.c_pos ρ hρ)) 0 (1 / 2) 1 := le_of_not_gt hnot
      have hgood : ω ∈ G := acrossGood_of_scaled hD (h ω) hc.le w hρ hscaled
      exact hω (heq.mp hgood)
    exact lt_of_le_of_lt hmono (hLower P h hh ρ hρ w)
  have hEcr : (P Fᶜ).toReal < δ := ENNReal.toReal_lt_of_lt_ofReal hEc
  have hsum := probReal_add_probReal_compl hFambient (μ := P)
  change (P F).toReal + (P Fᶜ).toReal = 1 at hsum
  have hpF : p ≤ (P F).toReal := by dsimp [δ] at hEcr; linarith only [hEcr, hsum, hp]
  have hF : ENNReal.ofReal p ≤ P F := by
    rw [← ofReal_measureReal (measure_ne_top P F)]
    exact ENNReal.ofReal_le_ofReal hpF
  change ENNReal.ofReal p ≤ P G
  rw [measure_congr hEq]
  exact hF

/-- **Step 3.** Lower-good across radii at every point of the shifted grid, with polynomially high probability
(pattern of `w2_goodSphere_everywhere`, through the relaxed copy `Dim2.w2_goodScales_shifted`). -/
theorem acrossGood_everywhere (hA1 : ShellInputA1 d) (hd : 2 ≤ d)
    {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsSharpWeakExpMetric d ξ Q D) {M : ℝ} (hM : 0 < M) :
    ∃ c K : ℝ, 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ z : Rd d, ∀ ε ∈ Ioo (0 : ℝ) 1,
        P {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
          Metric.ball (0 : Rd d) (𝕣 / ε),
          ∀ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
            ¬ acrossGood ξ Q D (h ω) c (z + w) (𝕣 / 2 ^ k)} ≤
          ENNReal.ofReal (K * ε ^ M) := by
  obtain ⟨p, hp, K, hGrid⟩ := Dim2.w2_goodScales_shifted hA1 hd hM
  obtain ⟨c, hc, hPoint⟩ := acrossGood_prob_ge hD hd hp
  refine ⟨c, K, hc, ?_⟩
  intro Ω _ P _ h hh 𝕣 h𝕣 z ε hε
  let E : Rd d → ℝ → Set Ω := fun w r => {ω | acrossGood ξ Q D (h ω) c w r}
  have hE : ∀ w r, 0 < r → AEEventIn P
      (fieldSigma0 h (ann w (r / 4) (4 * r))) (E w r) := by
    intro w r hr
    exact acrossGood_aeEventIn hD hd hh w hr hc.le
  have hpE : ∀ w r, 0 < r → ENNReal.ofReal p ≤ P (E w r) := by
    intro w r hr
    exact hPoint P h hh w r hr
  have hbound := hGrid P h hh E hE hpE 𝕣 h𝕣 z ε hε
  simpa only [E, Set.mem_ofPred_eq] using hbound

/-- The normalizer comparison of Step 5: from `ε² r ≤ ρ`, `Q ≥ 0` and the Gaussian control
`|h_ρ(w) - h_r(z)| ≤ √M log(1/ε)`, `𝔰_ρ(w) ≥ ε^{2ξQ + ξ√M} 𝔰_r(z)`. -/
theorem sNorm_ge_of_field {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q) (g : DistRd d)
    {𝕣 ε ρ M : ℝ} (h𝕣 : 0 < 𝕣) (hε0 : 0 < ε) (hlo : ε ^ 2 * 𝕣 ≤ ρ) (z w : Rd d)
    (hfield : |sphereAvg g ρ w - sphereAvg g 𝕣 z| ≤ Real.sqrt M * Real.log ε⁻¹) :
    ε ^ (2 * (ξ * Q) + ξ * Real.sqrt M) * sNorm ξ Q g 𝕣 z ≤ sNorm ξ Q g ρ w := by
  have hξQ : 0 ≤ ξ * Q := mul_nonneg hξ.le hQ
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hlo
  have hpow : (ε ^ 2 * 𝕣) ^ (ξ * Q) ≤ ρ ^ (ξ * Q) :=
    Real.rpow_le_rpow (by positivity) hlo hξQ
  have hsplit : (ε ^ 2 * 𝕣) ^ (ξ * Q) = ε ^ (2 * (ξ * Q)) * 𝕣 ^ (ξ * Q) := by
    rw [Real.mul_rpow (sq_nonneg ε) h𝕣.le, Real.rpow_mul hε0.le, Real.rpow_two]
  have hfield' : sphereAvg g 𝕣 z - Real.sqrt M * Real.log ε⁻¹ ≤ sphereAvg g ρ w := by
    linarith only [hfield, neg_abs_le (sphereAvg g ρ w - sphereAvg g 𝕣 z)]
  have hexp : ε ^ (ξ * Real.sqrt M) * Real.exp (ξ * sphereAvg g 𝕣 z) ≤
      Real.exp (ξ * sphereAvg g ρ w) := by
    rw [Real.rpow_def_of_pos hε0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.log_inv] at hfield'
    nlinarith only [hfield', hξ]
  have hsplit2 : ε ^ (2 * (ξ * Q) + ξ * Real.sqrt M) =
      ε ^ (2 * (ξ * Q)) * ε ^ (ξ * Real.sqrt M) := Real.rpow_add hε0 _ _
  unfold sNorm
  rw [hsplit2]
  calc ε ^ (2 * (ξ * Q)) * ε ^ (ξ * Real.sqrt M) *
        (𝕣 ^ (ξ * Q) * Real.exp (ξ * sphereAvg g 𝕣 z))
      = (ε ^ (2 * (ξ * Q)) * 𝕣 ^ (ξ * Q)) *
        (ε ^ (ξ * Real.sqrt M) * Real.exp (ξ * sphereAvg g 𝕣 z)) := by ring
    _ ≤ ρ ^ (ξ * Q) * Real.exp (ξ * sphereAvg g ρ w) := by
        rw [← hsplit]
        exact mul_le_mul hpow hexp (by positivity) (by positivity)

/-- **Step 5 (deterministic).** On the good grid events, every pair `u ∈ ∂B_{ar}(z)`, `v ∈ ∂B_{br}(z)` satisfies
`D_g(u, v) ≥ c ε^{2ξQ + ξ√M} 𝔰_r(z)`; hence the across distance is at least this (length metric). -/
theorem across_lower_det (hd : 0 < d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (D : DistRd d → ContMetric d) (g : DistRd d) (hL : (D g).IsLength)
    {a b 𝕣 ε c M : ℝ} (h𝕣 : 0 < 𝕣)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hεa : ε * (a + 1) < 1) (hεb : 2 * ε ≤ b - a) (hc : 0 ≤ c)
    (z : Rd d)
    (hgrid : ∀ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩ ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
      ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧ acrossGood ξ Q D g c (z + w) (𝕣 / 2 ^ k))
    (hfield : ∀ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩ ball (0 : Rd d) (𝕣 / ε), ∀ k : ℕ,
      ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
      |sphereAvg g (𝕣 / 2 ^ k) (z + w) - sphereAvg g 𝕣 z| ≤ Real.sqrt M * Real.log ε⁻¹) :
    ENNReal.ofReal ((c * ε ^ (2 * (ξ * Q) + ξ * Real.sqrt M)) * sNorm ξ Q g 𝕣 z) ≤
      acrossDist (D g) z (a * 𝕣) (b * 𝕣) := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < ε ^ 2 * 𝕣 / (10 * d) := by positivity
  unfold acrossDist
  refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
  have hun : ‖u - z‖ = a * 𝕣 := by simpa only [mem_sphere, dist_eq_norm] using hu
  have hvn : ‖v - z‖ = b * 𝕣 := by simpa only [mem_sphere, dist_eq_norm] using hv
  obtain ⟨w, hwGrid, hwNear⟩ := exists_gridPt_near hs (u - z)
  have hnear : ‖(u - z) - w‖ ≤ ε ^ 2 * 𝕣 / 10 := by
    have he : (d : ℝ) * (ε ^ 2 * 𝕣 / (10 * d)) = ε ^ 2 * 𝕣 / 10 := by
      field_simp
    rw [he] at hwNear
    exact hwNear
  have hwNorm : ‖w‖ ≤ a * 𝕣 + ε ^ 2 * 𝕣 / 10 := by
    have htri : ‖w‖ ≤ ‖u - z‖ + ‖(u - z) - w‖ := by
      calc ‖w‖ = ‖(u - z) - ((u - z) - w)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith only [htri, hun, hnear]
  have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
  have hwBall : w ∈ ball (0 : Rd d) (𝕣 / ε) := by
    rw [mem_ball, dist_zero_right]
    have hlt : a * 𝕣 + ε ^ 2 * 𝕣 / 10 < 𝕣 / ε := by
      rw [lt_div_iff₀ hε0]
      have h1 : ε * (a + ε ^ 2 / 10) < 1 := by nlinarith only [hεa, hε0, hε1, hε2]
      nlinarith only [h1, h𝕣]
    exact lt_of_le_of_lt hwNorm hlt
  obtain ⟨k, hlo, hhi, hgood⟩ := hgrid w ⟨hwGrid, hwBall⟩
  have hfld := hfield w ⟨hwGrid, hwBall⟩ k hlo hhi
  have hu'' : ‖u - (z + w)‖ ≤ ε ^ 2 * 𝕣 / 10 := by
    have he : u - (z + w) = (u - z) - w := by abel
    rw [he]
    exact hnear
  have hpos : 0 < ε ^ 2 * 𝕣 := by positivity
  have hu' : ‖u - (z + w)‖ < (𝕣 / 2 ^ k) / 2 := by
    have h1 : ε ^ 2 * 𝕣 / 10 < (𝕣 / 2 ^ k) / 2 := by linarith only [hlo, hpos]
    exact lt_of_le_of_lt hu'' h1
  have hv' : 𝕣 / 2 ^ k ≤ ‖v - (z + w)‖ := by
    have htri : ‖v - u‖ ≤ ‖v - (z + w)‖ + ‖u - (z + w)‖ := by
      calc ‖v - u‖ = ‖(v - (z + w)) - (u - (z + w))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hvu : (b - a) * 𝕣 ≤ ‖v - u‖ := by
      have h := norm_sub_norm_le (v - z) (u - z)
      have he : (v - z) - (u - z) = v - u := by abel
      rw [he, hvn, hun] at h
      linarith only [h]
    have hsum : ε * 𝕣 + ε ^ 2 * 𝕣 / 10 ≤ (b - a) * 𝕣 := by
      nlinarith only [hεb, hε2, h𝕣, hε0]
    linarith only [htri, hvu, hu'', hsum, hhi]
  have hacross : acrossDist (D g) (z + w) ((𝕣 / 2 ^ k) / 2) (𝕣 / 2 ^ k) ≤
      ENNReal.ofReal ((D g).1 (u, v)) := by
    rw [← ContMetric.internal_univ_of_isLength (D g) hL u v]
    exact l9b_acrossDist_le_internal (D g) univ hu' hv'
  have hnorm : (c * ε ^ (2 * (ξ * Q) + ξ * Real.sqrt M)) * sNorm ξ Q g 𝕣 z ≤
      c * sNorm ξ Q g (𝕣 / 2 ^ k) (z + w) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (sNorm_ge_of_field hξ hQ g h𝕣 hε0 hlo z (z + w) hfld) hc
  calc ENNReal.ofReal ((c * ε ^ (2 * (ξ * Q) + ξ * Real.sqrt M)) * sNorm ξ Q g 𝕣 z)
      ≤ ENNReal.ofReal (c * sNorm ξ Q g (𝕣 / 2 ^ k) (z + w)) := ENNReal.ofReal_le_ofReal hnorm
    _ ≤ acrossDist (D g) (z + w) ((𝕣 / 2 ^ k) / 2) (𝕣 / 2 ^ k) := hgood
    _ ≤ ENNReal.ofReal ((D g).1 (u, v)) := hacross

/-- **Step 6 (exponent).** A Gaussian cutoff `M` with `2 (2ξQ + ξ√M) p ≤ M/8 - (3d + 2)` (the analogue of
`w2_choose_gaussian_exponent`, with `2ξQ + ξ√M` in place of `2 + ξ√M`). -/
theorem across_choose_gaussian_exponent (d : ℕ) {ξ Q p : ℝ} (hξ : 0 < ξ) (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ 2 * (2 * (ξ * Q) + ξ * Real.sqrt M) * p ≤ M / 8 - (3 * d + 2) := by
  have hm1 : (1 : ℝ) ≤ max 1 (ξ * Q) := le_max_left _ _
  have hm2 : ξ * Q ≤ max 1 (ξ * Q) := le_max_right _ _
  obtain ⟨M, hM, hMb⟩ := w2_choose_gaussian_exponent d hξ
    (p := p * max 1 (ξ * Q)) (mul_pos hp (lt_of_lt_of_le one_pos hm1))
  refine ⟨M, hM, le_trans ?_ hMb⟩
  have hs : 0 ≤ ξ * Real.sqrt M := by positivity
  nlinarith only [mul_nonneg hp.le (sub_nonneg.2 hm2),
    mul_nonneg (mul_nonneg hp.le hs) (sub_nonneg.2 hm1)]

/-- **Lemma 2.3 (blueprint D): the across lower tail**, for every `d ≥ 2`. For a sharp weak metric at `(ξ, Q)`,
`ξ > 0`, `Q ≥ 0`, and `0 < a < b`, every `p > 0`: `P[D_h(across A_{ar,br}(z)) < A⁻¹ 𝔰_r(z)] ≤ C A^{-p}` for all
whole-space LGF `h`, `r > 0`, `z`, `A ≥ 1`. -/
theorem across_lower_superpoly (hA1 : ShellInputA1 d) (hd : 2 ≤ d)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsSharpWeakExpMetric d ξ Q D)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ z : Rd d, ∀ A : ℝ, 1 ≤ A →
      P {ω | acrossDist (D (h ω)) z (a * 𝕣) (b * 𝕣) <
        ENNReal.ofReal (A⁻¹ * sNorm ξ Q (h ω) 𝕣 z)} ≤ ENNReal.ofReal (C * A ^ (-p)) := by
  classical
  obtain ⟨M, hM, hMb⟩ := across_choose_gaussian_exponent d (Q := Q) hξ hp
  let κ : ℝ := 2 * (ξ * Q) + ξ * Real.sqrt M
  let β : ℝ := M / 8 - (3 * d + 2)
  have hκ : 0 < κ := by
    have h1 : 0 < ξ * Real.sqrt M := mul_pos hξ (Real.sqrt_pos.2 hM)
    have h2 : 0 ≤ 2 * (ξ * Q) := by positivity
    dsimp [κ]
    linarith only [h1, h2]
  have hβ : 2 * κ * p ≤ β := hMb
  have hβpos : 0 < β := lt_of_lt_of_le (mul_pos (mul_pos two_pos hκ) hp) hβ
  obtain ⟨c, Kg, hc, hGood⟩ := acrossGood_everywhere hA1 hd hD hβpos
  obtain ⟨Kv, hGauss⟩ := Dim2.w2_lemma49_grid_shifted hd
  have hba : 0 < b - a := sub_pos.2 hab
  let ε₀ : ℝ := min (1 / 2) (min (1 / (2 * (a + 1))) ((b - a) / 2))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let B : ℝ := max 1 c⁻¹
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨A₀, hA₀, hChoice⟩ := w2_power_choice hκ hβ hB hε₀
  let Gc : ℝ := 4 * (25 * (d : ℝ)) ^ d * Real.exp (M * Kv / 32)
  have hGc : 0 ≤ Gc := by dsimp [Gc]; positivity
  let Kc : ℝ := max 0 Kg + Gc
  have hKc : 0 ≤ Kc := add_nonneg (le_max_left _ _) hGc
  let C : ℝ := max Kc (A₀ ^ p)
  have hCK : Kc ≤ C := le_max_left _ _
  have hCA : A₀ ^ p ≤ C := le_max_right _ _
  refine ⟨C, ?_⟩
  intro Ω _ P _ h hh 𝕣 h𝕣 z A hA
  let BadA : Set Ω := {ω | acrossDist (D (h ω)) z (a * 𝕣) (b * 𝕣) <
    ENNReal.ofReal (A⁻¹ * sNorm ξ Q (h ω) 𝕣 z)}
  change P BadA ≤ _
  by_cases hlarge : A₀ ≤ A
  · let ε : ℝ := A ^ (-(1 / (2 * κ)))
    obtain ⟨hε, hBA, htail⟩ := hChoice A hlarge
    have hε0 : 0 < ε := hε.1
    have hεone : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε0, lt_of_lt_of_le hε.2 hε₀1⟩
    have hεa : ε * (a + 1) < 1 := by
      have he : ε < 1 / (2 * (a + 1)) :=
        lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
      have ha1 : 0 < 2 * (a + 1) := by positivity
      rw [lt_div_iff₀ ha1] at he
      nlinarith only [he, hε0, ha]
    have hεb : 2 * ε ≤ b - a := by
      have he : ε < (b - a) / 2 :=
        lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
      linarith only [he]
    have hAc : A⁻¹ ≤ c * ε ^ κ := by
      have hεκ : ε ^ (-κ) = (ε ^ κ)⁻¹ := Real.rpow_neg hε0.le κ
      have hX : c⁻¹ * ε ^ (-κ) ≤ A :=
        le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hBA
      have hXpos : 0 < c⁻¹ * ε ^ (-κ) := by positivity
      have hinv := inv_anti₀ hXpos hX
      have heq : (c⁻¹ * ε ^ (-κ))⁻¹ = c * ε ^ κ := by rw [hεκ, mul_inv, inv_inv, inv_inv]
      rwa [heq] at hinv
    let Gbad : Set Ω := {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
      ball (0 : Rd d) (𝕣 / ε),
      ∀ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
        ¬ acrossGood ξ Q D (h ω) c (z + w) (𝕣 / 2 ^ k)}
    let Fbad : Set Ω := {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
      ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
        ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
        Real.sqrt M * Real.log ε⁻¹ <
          |sphereAvg (h ω) (𝕣 / 2 ^ k) (z + w) - sphereAvg (h ω) 𝕣 z|}
    have hsub : P BadA ≤ P (Gbad ∪ Fbad) := by
      apply measure_mono_ae
      filter_upwards [hD.length P h hh.isLGFPlusCont] with ω hL hω
      by_contra hnot
      have hgb : ω ∉ Gbad := fun h' => hnot (Or.inl h')
      have hfb : ω ∉ Fbad := fun h' => hnot (Or.inr h')
      have hgrid : ∀ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
          ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
          ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
          acrossGood ξ Q D (h ω) c (z + w) (𝕣 / 2 ^ k) := by
        intro w hw
        by_contra hnone
        apply hgb
        refine ⟨w, hw, ?_⟩
        intro k hklo hkhi hgood
        exact hnone ⟨k, hklo, hkhi, hgood⟩
      have hfield : ∀ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
          ball (0 : Rd d) (𝕣 / ε), ∀ k : ℕ,
          ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
          |sphereAvg (h ω) (𝕣 / 2 ^ k) (z + w) - sphereAvg (h ω) 𝕣 z| ≤
            Real.sqrt M * Real.log ε⁻¹ := by
        intro w hw k hklo hkhi
        exact le_of_not_gt (fun hb => hfb ⟨w, hw, k, hklo, hkhi, hb⟩)
      have hdet := across_lower_det (by omega) hξ hQ D (h ω) hL h𝕣 hεone hεa hεb hc.le z
        hgrid hfield
      have hS : 0 ≤ sNorm ξ Q (h ω) 𝕣 z := by unfold sNorm; positivity
      have hle : ENNReal.ofReal (A⁻¹ * sNorm ξ Q (h ω) 𝕣 z) ≤
          acrossDist (D (h ω)) z (a * 𝕣) (b * 𝕣) :=
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAc hS)).trans hdet
      exact (not_lt_of_ge hle) hω
    have hG : P Gbad ≤ ENNReal.ofReal (max 0 Kg * ε ^ β) := by
      have h := hGood P h hh 𝕣 h𝕣 z ε hεone
      have hcoef : Kg * ε ^ β ≤ max 0 Kg * ε ^ β :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact h.trans (ENNReal.ofReal_le_ofReal hcoef)
    have hF : P Fbad ≤ ENNReal.ofReal (Gc * ε ^ β) := by
      simpa only [Fbad, Gc, β] using hGauss P h hh h𝕣 hεone hM.le z
    have hbound : P BadA ≤ ENNReal.ofReal (Kc * ε ^ β) := by
      calc
        P BadA ≤ P (Gbad ∪ Fbad) := hsub
        _ ≤ P Gbad + P Fbad := measure_union_le _ _
        _ ≤ ENNReal.ofReal (max 0 Kg * ε ^ β) +
            ENNReal.ofReal (Gc * ε ^ β) := add_le_add hG hF
        _ = ENNReal.ofReal (Kc * ε ^ β) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp [Kc]
          ring
    have htail' : Kc * ε ^ β ≤ C * A ^ (-p) := by
      calc
        Kc * ε ^ β ≤ Kc * A ^ (-p) := mul_le_mul_of_nonneg_left htail hKc
        _ ≤ C * A ^ (-p) := mul_le_mul_of_nonneg_right hCK (by positivity)
    exact hbound.trans (ENNReal.ofReal_le_ofReal htail')
  · have hsmall : A < A₀ := lt_of_not_ge hlarge
    have hA0 : 0 < A := by linarith only [hA]
    have hAp : A ^ p ≤ A₀ ^ p := Real.rpow_le_rpow hA0.le hsmall.le hp.le
    have hAinv : 0 ≤ A ^ (-p) := (Real.rpow_pos_of_pos hA0 _).le
    have hprod : 1 ≤ A₀ ^ p * A ^ (-p) := by
      have hmul := mul_le_mul_of_nonneg_right hAp hAinv
      rw [Real.rpow_neg hA0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hA0 p).ne'] at hmul
      rw [Real.rpow_neg hA0.le]
      exact hmul
    have hCprod : 1 ≤ C * A ^ (-p) := hprod.trans
      (mul_le_mul_of_nonneg_right hCA hAinv)
    calc
      P BadA ≤ 1 := by
        simpa only [measure_univ] using (measure_mono (subset_univ BadA) : P BadA ≤ P univ)
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C * A ^ (-p)) := ENNReal.ofReal_le_ofReal hCprod

end ConformalDimension
