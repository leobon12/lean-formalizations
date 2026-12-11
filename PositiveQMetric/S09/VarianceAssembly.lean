import PositiveQMetric.S09.EnergyAssembly
import PositiveQMetric.S09.Bernstein

/-!
# SV-09.20 from the per-block structure (SV-09.10–SV-09.19 composed)

Blueprint steps SV-09.10–SV-09.20 composed; paper Proposition 9.3, (9.9)–(9.15),
PDF pp. 35–36, text lines 1889–1956.

`fineVarianceInput_of_block_structure` derives the SV-09.20 export
`S09FineVarianceInput` (the variance bound (9.15)) from the **pointwise** per-block
data produced by the earlier steps, for every near-minimizer error `ε`:

* the refresh increment bound of SV-09.19 (`network_refresh_log_increment_le` with
  `log_one_add_div_le_split`): core ratio `u_S` + relative-arm ratio
  `w_S = (R 2^{-cL}) e^{C G} θ_S` + `λ(d_{0,S} + d_{1,S})` + `log(1 + ε/(2C_n))`;
* the SV-09.13 core bounds (individual truncated form and summed form);
* `Σ_S θ_S ≤ Θ` (SV-09.13 overlap);
* the SV-09.10/SV-09.11 entropy form of the penalty increments with common
  coefficient maximum `M`;

and from the ε-independent moment data: the SV-09.15 oscillation moments, the
Gaussian law of the coarse field at each deterministic center (SV-09.14), a fixed
high moment of the exterior products `F_S = Y_S Z_S` (Prop. 8.2 and Lemma 5.2,
`exterior_product_moment_of_inputs`), the block count, and the SV-09.10 coefficient
moment `E M² ≤ (A(K+s+L+1))²` (`max_penalty_coefficient_sq_le`).
All output constants are independent of `ε`, `n`, `m`, `λ` and the selected networks.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- **SV-09.20 from the per-block structure.** -/
theorem fineVarianceInput_of_block_structure
    {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μH : Measure H) [IsProbabilityMeasure μH] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z Z' : ∀ i, Ω → E i} (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i))
    {Y : H × (∀ i, E i) → ℝ} (hYm : Measurable Y)
    (hY : MemLp (fun q : H × Ω => Y (q.1, fun i => Z i q.2)) 2 (μH.prod P))
    (hsec : ∀ x, Integrable (fun h => Y (h, x)) μH)
    {m K L : ℕ} {R s lam Cn : ℝ} (hCn : 0 < Cn) (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (hKs : 1 ≤ (K : ℝ) + s + L + 1)
    -- coarse oscillation (SV-09.15) and Gaussian centers (SV-09.14)
    (G : H → ℝ) (hG : Measurable G) (X : ι → H → ℝ) {C H₀ aT ξ : ℝ}
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀)
    (hX : ∀ S, HasLaw (X S) (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) μH)
    (hG1 : Integrable (fun h => Real.exp (C * G h)) μH)
    (hosc1 : (∫ h, Real.exp (C * G h) ∂μH) ≤ H₀ * Real.exp (H₀ * Real.sqrt K))
    (hG2 : Integrable (fun h => Real.exp (2 * C * G h)) μH)
    (hosc2 : (∫ h, Real.exp (2 * C * G h) ∂μH) ≤ H₀ * Real.exp (H₀ * Real.sqrt K))
    -- exterior products (Prop. 8.2 × Lemma 5.2) and block count (SV-09.1)
    (F : ι → Ω → ℝ) (q : ℕ) (hq : 1 ≤ q) {N g Eexp k : ℝ} (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : g / (q : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hFm : ∀ S, Measurable (F S)) (hF0 : ∀ ω S, 0 ≤ F S ω)
    (hFq : ∀ S, Integrable (fun ω => F S ω ^ (2 * q)) P)
    (hcard : (Fintype.card ι : ℝ) ≤ N * Real.exp (g * K))
    (hmoment : ∀ S, (∫ ω, F S ω ^ (2 * q) ∂P) ≤ Real.exp (Eexp * L))
    -- relative arms (SV-09.13, SV-09.18)
    {Θ carm : ℝ} (hcarm : 0 < carm) (hΘ : 0 ≤ Θ)
    -- penalty coefficients (SV-09.10), with `δ_K = Dδ 2^{m-K}`
    (Pc : Fin 2 → ι → H × Ω → ℝ) (M : H × Ω → ℝ) {Dδ Bx Cent Aco : ℝ}
    (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hM2 : Integrable (fun p => M p ^ 2) (μH.prod P))
    (hMmom : (∫ p, M p ^ 2 ∂(μH.prod P)) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2)
    (hP1 : ∀ p i S, 1 ≤ Pc i S p) (hPM : ∀ p i S, Pc i S p ≤ M p)
    -- per-error structure produced by SV-09.10–SV-09.19
    (hstruct : ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn →
      ∃ (u θ : ι → H × Ω → ℝ) (xf d : Fin 2 → ι → H × Ω → ℝ),
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧
        (∀ S h ω, u S (h, ω) ≤ (k * R * F S ω) *
          (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))) ∧
        (∀ h ω, ∑ S, u S (h, ω) ≤
          k * R * (Finset.univ.sup' Finset.univ_nonempty fun T => F T ω) *
            Real.exp (C * G h)) ∧
        (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧ (∀ p, ∑ S, θ S p ≤ Θ) ∧
        (∀ i S, Measurable (d i S)) ∧
        (∀ S ω, Integrable (fun h => d 0 S (h, ω) + d 1 S (h, ω)) μH) ∧
        (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) ∧
        (∀ p i, ∑ S, xf i S p ≤ Bx) ∧ (∀ p i S, 0 ≤ d i S p) ∧
        (∀ p i S, xf i S p = 0 → d i S p = 0) ∧
        (∀ p i S, 0 < xf i S p → d i S p ≤ Cent * xf i S p *
          (Pc i S p + Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / xf i S p))) ∧
        (∀ S h ω, max (Y (h, Function.update (fun j => Z j ω) S (Z' S ω)) -
          Y (h, fun j => Z j ω)) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lam * (d 0 S (h, ω) + d 1 S (h, ω)) + Real.log (1 + ε / (2 * Cn)))) :
    S09FineVarianceInput P (fun ω => coarseAverage μH Y (fun i => Z i ω))
      (∫ p, Y (p.1, fun i => Z i p.2) ∂(μH.prod P)) R s lam m K L
      (4 * ((k * (Real.sqrt H₀ * Real.sqrt 2 + H₀)) ^ 2 * N ^ ((q : ℝ)⁻¹) + Θ ^ 2 * H₀ +
        64 * Cent ^ 2 * Bx * Dδ * Aco ^ 2))
      (gaussianTruncationRate aT ξ / 4) (2 * carm * Real.log 2) (Eexp * (q : ℝ)⁻¹)
      (H₀ / 2 + H₀) H₀ := by
  have hs : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  set p2 : ℝ := (2 : ℝ) ^ ((m : ℝ) - K) with hp2
  have hp2pos : 0 < p2 := by positivity
  set u₀ : ℝ := (K : ℝ) + s + L + 1 with hu₀
  have hcardF : ((Finset.univ : Finset ι).card : ℝ) ≤ N * Real.exp (g * K) := by
    simpa [Finset.card_univ] using hcard
  have hA1 : 1 ≤ Aco * u₀ := one_le_mul_of_one_le_of_one_le hAco hKs
  refine fineVarianceInput_of_blocks μH P hZ hZ' hind hlaw hYm hY hsec hCn
    (Cc := (k * (Real.sqrt H₀ * Real.sqrt 2 + H₀)) ^ 2 * N ^ ((q : ℝ)⁻¹))
    (Ca := Θ ^ 2 * H₀) (Cp := 64 * Cent ^ 2 * Bx * Dδ * Aco ^ 2)
    (by positivity) (by positivity) (by positivity) ?_
  intro ε hε hεC
  obtain ⟨u, θ, xf, d, hum, hu0, hub, hus, hθm, hθ0, hθsum, hdm, hdi, hx0, hxδ, hxB, hd0,
    hdz, hdb, hinc⟩ := hstruct ε hε hεC
  have hθle : ∀ p S, θ S p ≤ Θ := fun p S =>
    (Finset.single_le_sum (fun T _ => hθ0 p T) (Finset.mem_univ S)).trans (hθsum p)
  have hai : ∀ S ω, Integrable (fun h => u S (h, ω)) μH := by
    intro S ω
    have hF := hF0 ω S
    refine (hG1.const_mul (k * R * F S ω)).mono_nonneg
      ((hum S).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun h => hu0 S (h, ω)) (ae_of_all _ fun h => ?_)
    refine (hub S h ω).trans ?_
    have hmin : min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)) ≤ 1 := min_le_left _ _
    have hc : 0 ≤ k * R * F S ω := by positivity
    calc (k * R * F S ω) * (Real.exp (C * G h) *
          min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))
        ≤ (k * R * F S ω) * (Real.exp (C * G h) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin (Real.exp_pos _).le) hc
      _ = _ := by ring
  have hbi : ∀ S ω, Integrable (fun h => (R * (2 : ℝ) ^ (-carm * L)) *
      Real.exp (C * G h) * θ S (h, ω)) μH := by
    intro S ω
    have hA : 0 ≤ R * (2 : ℝ) ^ (-carm * L) := by positivity
    refine ((hG1.const_mul (R * (2 : ℝ) ^ (-carm * L))).mul_const Θ).mono_nonneg ?_
      (ae_of_all _ fun h => by have := hθ0 (h, ω) S; positivity) (ae_of_all _ fun h => ?_)
    · exact ((measurable_const.mul (hG.const_mul C).exp).mul
        ((hθm S).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · exact mul_le_mul_of_nonneg_left (hθle (h, ω) S) (by positivity)
  have hci : ∀ S ω, Integrable (fun h => lam * (d 0 S (h, ω) + d 1 S (h, ω))) μH :=
    fun S ω => (hdi S ω).const_mul lam
  obtain ⟨hcoreI, hcoreB⟩ := core_energy_sum_le μH P Finset.univ hs u G X F K q hq haT hξ
    hH₀ hR hk hN hqrate hG (fun S _ => hX S) hG1 hosc1 hG2 hosc2 (fun S _ => hum S) hu0
    (fun S _ => hFm S) (fun ω S _ => hF0 ω S) (fun S _ => hFq S) hcardF
    (fun S _ => hmoment S) (fun S _ h ω => hub S h ω) hus
  obtain ⟨harmI, harmB⟩ := arm_energy_sum_le μH P Finset.univ θ G K (R := R) (L := L)
    (C := C) (D := H₀) hcarm hΘ hG (fun S _ => hθm S) (fun p S _ => hθ0 p S) hθsum hG2 hosc2
  obtain ⟨hpenI, hpenB⟩ := penalty_energy_sum_le μH P Finset.univ xf Pc d M (lam := lam)
    (δ := Dδ * p2) (B := Bx) (C := Cent) (A := Aco * u₀) (by positivity) hBx hA1 hM2
    hMmom (fun i S _ => hdm i S) (fun p i S _ => hx0 p i S) (fun p i S _ => hxδ p i S)
    hxB (fun p i S _ => hP1 p i S) (fun p i S _ => hPM p i S) (fun p i S _ => hd0 p i S)
    (fun p i S _ => hdz p i S) (fun p i S _ => hdb p i S)
  refine ⟨u, fun S p => (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G p.1) * θ S p,
    fun S p => lam * (d 0 S p + d 1 S p), hu0, ?_, ?_, hai, hbi, hci, hinc,
    fun S => hcoreI S (Finset.mem_univ S), fun S => harmI S (Finset.mem_univ S),
    fun S => hpenI S (Finset.mem_univ S), ?_, ?_, ?_⟩
  · intro S p
    have := hθ0 p S
    positivity
  · intro S p
    exact mul_nonneg hlam (add_nonneg (hd0 p 0 S) (hd0 p 1 S))
  · refine hcoreB.trans_eq ?_
    ring
  · refine harmB.trans_eq ?_
    ring
  · refine hpenB.trans_eq ?_
    ring

end PositiveQMetric

#print axioms PositiveQMetric.fineVarianceInput_of_block_structure
