import PositiveQMetric.S07.CoreNormalization
import PositiveQMetric.S07.PointMomentAssembly

/-!
# SV-07.7: uniform normalized point moments, (7.4)

Paper §7, Lemma 7.2, display (7.4), text lines 1548–1563 (PDF p. 29),
using the raw random-depth construction of Lemma 4.5 (text lines
1164–1171). For every compact buffered deterministic geometry family
`Γ` (an `E22BufferedFamily`) and each order `u ∈ {p, 2p, 4p}`, the
moments `E[(Dₙ(x,y;V)/Bₙ)^u]` are bounded uniformly in the cutoff `n`
and the geometry.

The combined envelope is the literal `Bₙ = Rₙ Cₙ` of (7.1), built from
the actual reference moment `Aₙ` and any positive crossing envelope
`Cₙ`; its only property used is the upper ratio of SV-07.5 at a slack
`δ₀ < ξQ - 2pξ²`, which the source wrappers discharge from
`sharp_reference_envelope_ratios` / `convolution_reference_envelope_ratios`.

Proof: Markov gives `bⱼ ≤ (1-q)^(-1/p) Aⱼ ≤ (1-q)^(-1/p) Bⱼ`
(`pointQuantile_le_combinedEnvelope`); the raw edge thresholds of the
earlier construction are divided by `Bₙ` using the B ratio
(`raw_distance_normalized_le_budgets`); the endpoint chains are summed
by the deterministic-center tilted bound and the selected core by
Cauchy–Schwarz against its superexponential depth tail, without
independence (`normalized_point_moment_of_cost_bound`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-07.7, (7.4)**, for a combined envelope satisfying the B ratio
of SV-07.5. The macroscopic starting core is the explicit earlier raw
construction (`S04RawCoreConstructionInput`, from the proof of SV-04.14);
the endpoint and core normalizations and all integrations are proved here. -/
theorem normalized_point_moment_of_ratio
    {d : ℕ} (hd : 3 ≤ d) {ι : Type} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Γ : E22BufferedFamily d ι)
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    {ξ Q p δ K : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 0 ≤ K)
    (hLocal : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (g : ι),
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^u ∂P)
        ≤ M := by
  set B : ℕ → ℝ := combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C
    with hBdef
  have hB : ∀ n, 0 < B n := combinedEnvelope_pos hC
  obtain ⟨hu0, hu1, hu4p⟩ := point_moment_orders hp hp8 hu
  -- the explicit earlier raw construction, at a high quantile level
  obtain ⟨q0, hq0, hq01, hraw⟩ := hRaw hQ
  set q : ℝ := (q0 + 1)/2 with hqdef
  have hq0q : q0 < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  have hqpos : 0 < q := hq0.trans hq0q
  obtain ⟨Cr, Ar, ar, Rr, cr, hCr, hAr, har, hRr, hcr, j0, T, hT, hTN, htail, hrawcost⟩ :=
    hraw q hq0q hq1 Γ
  -- Markov: the high threshold is a fixed multiple of the combined envelope
  set Cq : ℝ := ((1-q) ^ (1/p))⁻¹ with hCqdef
  have hCq : 0 ≤ Cq := by
    rw [hCqdef]; exact (inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _)).le
  have hb : ∀ n, pointQuantile P X ξ q n ≤ Cq * B n := fun n =>
    pointQuantile_le_combinedEnvelope hd X hXm hp hqpos hq1 hMoment hC n
  -- fixed normalization constants
  set L : ℝ := max 1 (max (Cr*Cq*K) (Cr*K/B 0)) with hLdef
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLedge : Cr*Cq*K ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLterm : Cr*K/B 0 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  set Lf : ℝ := (2*Γ.R*Γ.segments)*K/B 0 with hLfdef
  have hLf0 : 0 ≤ Lf := by
    rw [hLfdef]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Γ.R_pos.le)
      (Nat.cast_nonneg _)) hK) (hB 0).le
  have hrate : 0 ≤ ξ*Q - δ := by nlinarith [sq_nonneg ξ, mul_pos hp (sq_pos_of_pos hξ)]
  have hcost : ∀ n g ω,
      HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g)/B n ≤
        s07_selectedCoreBudget H X ξ Cr L Lf Rr Γ.R n (T n g ω) ω +
        s07_endpointBudget H X ξ (ξ*Q-δ) L Ar ar n (Γ.x g) ω +
        s07_endpointBudget H X ξ (ξ*Q-δ) L Ar ar n (Γ.y g) ω := by
    intro n g ω
    exact raw_distance_normalized_le_budgets Γ H X hB hξ.le hCr.le hCq hK
      (by linarith) hb hratio hrate hLedge hLterm le_rfl n (T n g ω) g ω
      (fun hrn => hrawcost n g ω hrn)
  exact normalized_point_moment_of_cost_bound Γ H X hHm hXm hLocal hSup hξ hδ hu0
    hu1.le hu4p hCr.le hL1 hLf0 hRr hAr har hCr hcr j0 B hB T hT hTN htail hcost

end PositiveQMetric

#print axioms PositiveQMetric.normalized_point_moment_of_ratio
