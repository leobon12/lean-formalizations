import PositiveQMetric.S14.AllArmConnectors
import PositiveQMetric.S14.Inputs
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# SV-14.14: the high-probability all-arm connector and seed event

Proposition 13.8 and (13.10), paper text lines 3126–3212 (PDF pp. 57–59),
probabilistic part. The constants are chosen in the source order: the failure
target `p₀/3` for the mesh event, then the depth `L` with tail charge
`a_L ≤ min(ε/4, 1/4)`, then `H` from the first moment of the core envelope
(13.7) by Markov, then `b` from the D inverse crossing moment by Markov, and
finally `K > 1/4 + H/b`. All of them are chosen before `z, r`; only the
deterministic menu depends on `(z,r)`.

The joint SV-14.11–13 event (Lemma 13.7, all four clauses (13.6)–(13.9)) is
the named hypothesis `MeshCoreEventBound`; the D inverse crossing moment
(Theorem 11.1 / §12 for a canonical D, Lemma 13.2 for a strong D) is
`DInverseCrossingInput`. Menu nonsingularity (Corollary 12.12) is a clause of
`MeshCoreEventBound`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

/-- Every arm is at least as long as the annulus crossing. -/
theorem annulusCross_le_len {d : ℕ} {D : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ}
    (A : RectArm D z r) : annulusCross D z r ≤ D.len A.curve 0 A.duration :=
  ((iInf₂_le (A.curve 0) A.inner).trans (iInf₂_le (A.curve A.duration) A.outer)).trans
    (D.le_len A.curve A.duration_pos.le)

/-- Joint conclusion of SV-14.11–13 (Lemma 13.7, (13.6)–(13.9), paper lines
2997–3124), as consumed by SV-14.14: for every failure level `p > 0`, all large
depths `L₀` have a deterministic first-moment bound `Cz` for the unconditional
core envelope `Z_L` (13.7) and, uniformly in `z, r`, a deterministic finite menu
in `V(z,r)` of almost surely E-nonsingular points (12.12) and an event of failure `≤ p` on which, whenever
`Z_L ≤ H`, the mesh realization exists with core mass `H R_r sᴰ_r(z)` (note
`sᴱ = R sᴰ`) and mesh spacings `r ρ₁_ℓ`. -/
def MeshCoreEventBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (D E : Ω → LSCMetric (Fin d → ℝ)) (ρ₁ β : ℕ → ℝ) (R : ℝ → ℝ)
    (sD : (Fin d → ℝ) → ℝ → Ω → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ L₁ : ℕ, ∀ L₀ : ℕ, L₁ ≤ L₀ → ∃ Cz : ℝ,
    ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r →
      ∃ menu : Finset (Fin d → ℝ), (∀ q ∈ menu, q ∈ workingAnnulus z r) ∧
      (∀ q ∈ menu, ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q) ∧
      ∃ Z : Ω → ℝ, AEMeasurable (fun ω => ENNReal.ofReal (Z ω)) P ∧
        (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) ≤ ENNReal.ofReal Cz ∧
      ∃ event : Set Ω, P eventᶜ ≤ ENNReal.ofReal p ∧
        ∀ ω ∈ event, ∀ H : ℝ, Z ω ≤ H →
          Nonempty (MeshRealization (D ω) (E ω) z r L₀ (fun ℓ => r * ρ₁ ℓ) β (R r) menu
            (ENNReal.ofReal (H * R r * sD z r ω)))

/-- Markov for the D crossing: a deterministic `b > 0`, uniform in `z, r`. -/
theorem crossing_lower_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (D : Ω → LSCMetric (Fin d → ℝ)) (sD : (Fin d → ℝ) → ℝ → Ω → ℝ)
    (hsD : ∀ z r ω, 0 < r → 0 < sD z r ω) (hinv : DInverseCrossingInput P D sD)
    (p : ℝ) (hp : 0 < p) :
    ∃ b : ℝ, 0 < b ∧ ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r →
      P {ω | annulusCross (D ω).toExtMetric z r < ENNReal.ofReal (b * sD z r ω)} ≤
        ENNReal.ofReal p := by
  obtain ⟨C, hC, hmom⟩ := hinv
  set c : ℝ := C.toReal + 1 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨p / c, div_pos hp hcpos, fun z r hr => ?_⟩
  obtain ⟨hm, hint⟩ := hmom z r hr
  set b := p / c with hb
  have hbpos : 0 < b := div_pos hp hcpos
  have hsub : {ω | annulusCross (D ω).toExtMetric z r < ENNReal.ofReal (b * sD z r ω)} ⊆
      {ω | ENNReal.ofReal (1 / b) ≤
        ENNReal.ofReal (sD z r ω) / annulusCross (D ω).toExtMetric z r} := by
    intro ω hω
    have hs := hsD z r ω hr
    have h1 : ENNReal.ofReal (sD z r ω) / ENNReal.ofReal (b * sD z r ω) =
        ENNReal.ofReal (1 / b) := by
      rw [← ENNReal.ofReal_div_of_pos (mul_pos hbpos hs)]
      congr 1
      field_simp
    rw [← h1]
    exact ENNReal.div_le_div_left hω.le _
  have h1b : ENNReal.ofReal (1 / b) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  calc P {ω | annulusCross (D ω).toExtMetric z r < ENNReal.ofReal (b * sD z r ω)}
      ≤ P {ω | ENNReal.ofReal (1 / b) ≤
          ENNReal.ofReal (sD z r ω) / annulusCross (D ω).toExtMetric z r} := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (sD z r ω) / annulusCross (D ω).toExtMetric z r ∂P) /
          ENNReal.ofReal (1 / b) := meas_ge_le_lintegral_div hm h1b ENNReal.ofReal_ne_top
    _ ≤ C / ENNReal.ofReal (1 / b) := ENNReal.div_le_div_right hint _
    _ ≤ ENNReal.ofReal c / ENNReal.ofReal (1 / b) := by
        apply ENNReal.div_le_div_right
        rw [hc, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hC.ne]
        exact le_self_add
    _ = ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        rw [hb]
        field_simp

/-- SV-14.14 (`exists_mixed_connector_seed_event`): for all `ε, p₀ > 0` there is
a deterministic `K > 0` such that for every annulus `A(z,r)` there are a
deterministic finite menu in `V(z,r)` and an event of probability at least
`1 - p₀` on which every finite D/E arm pair has actual contacts joined in `V`
at E-length `≤ ε len_E + K R_r len_D`, and every D-arm has an actual contact
joined to an E-nonsingular point of the menu at E-length `≤ K R_r len_D`. -/
theorem exists_mixed_connector_seed_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (hd : 0 < d)
    (D E : Ω → LSCMetric (Fin d → ℝ)) (ρ₁ β : ℕ → ℝ) (R : ℝ → ℝ)
    (sD : (Fin d → ℝ) → ℝ → Ω → ℝ)
    (hβ : ∀ ℓ, 0 ≤ β ℓ) (hsum : Summable (fun ℓ => ρ₁ ℓ * β ℓ))
    (hR : ∀ r, 0 < r → 0 < R r) (hsD : ∀ z r ω, 0 < r → 0 < sD z r ω)
    (hmesh : MeshCoreEventBound P D E ρ₁ β R sD)
    (hinv : DInverseCrossingInput P D sD)
    (ε p₀ : ℝ) (hε : 0 < ε) (hp₀ : 0 < p₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r →
      ∃ menu : Finset (Fin d → ℝ), (∀ q ∈ menu, q ∈ workingAnnulus z r) ∧
      ∃ event : Set Ω, P eventᶜ ≤ ENNReal.ofReal p₀ ∧ ∀ ω ∈ event,
        MixedSuccess (D ω).toExtMetric (E ω).toExtMetric ε (K * R r) 3 z r ∧
        ∀ AD : RectArm (D ω).toExtMetric z r, ∃ q ∈ menu,
          (E ω).toExtMetric.Nonsingular q ∧ ∃ u ∈ Icc (0 : ℝ) AD.duration,
            ActualConnector (E ω).toExtMetric z r q (AD.curve u)
              (ENNReal.ofReal (K * R r) * (D ω).toExtMetric.len AD.curve 0 AD.duration) := by
  classical
  set p : ℝ := p₀ / 3 with hp
  have hppos : 0 < p := by positivity
  obtain ⟨L₁, hL₁⟩ := hmesh p hppos
  -- the deterministic tail charge `a_L = 4·5^d Σ_{k} ρ₁_{L+k} β_{L+k}` tends to zero
  have htail : Tendsto (fun L : ℕ => 4 * (5 : ℝ) ^ d * ∑' k, ρ₁ (L + k) * β (L + k))
      atTop (𝓝 0) := by
    have h := tendsto_sum_nat_add (fun ℓ => ρ₁ ℓ * β ℓ)
    simpa only [mul_zero, Nat.add_comm] using h.const_mul (4 * (5 : ℝ) ^ d)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (htail.eventually
    (Iic_mem_nhds (show (0 : ℝ) < min (ε / 4) (1 / 4) by positivity)))
  set L₀ := max L₁ L₂ with hL₀
  obtain ⟨Cz, hCz⟩ := hL₁ L₀ (le_max_left _ _)
  have ha := hL₂ L₀ (le_max_right _ _)
  set H : ℝ := max Cz 0 / p + 1 with hH
  have hH0 : 0 ≤ H := by positivity
  have hHpos : 0 < H := by positivity
  obtain ⟨b, hb, hbP⟩ := crossing_lower_probability P D sD hsD hinv p hppos
  set K : ℝ := 1 / 4 + H / b + 1 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K, hKpos, fun z r hr => ?_⟩
  obtain ⟨menu, hmenuV, hns, Z, hZm, hZint, event, hev, hreal⟩ := hCz z r hr
  let good : Set Ω := event ∩ {ω | Z ω ≤ H} ∩
    {ω | ENNReal.ofReal (b * sD z r ω) ≤ annulusCross (D ω).toExtMetric z r} ∩
    {ω | ∀ q ∈ menu, (E ω).toExtMetric.Nonsingular q}
  refine ⟨menu, hmenuV, good, ?_, ?_⟩
  · -- failure probability: `p` (mesh) + `p` (core envelope) + `p` (crossing) + `0`
    have hZ : P {ω | Z ω ≤ H}ᶜ ≤ ENNReal.ofReal p := by
      have hsub : {ω | Z ω ≤ H}ᶜ ⊆ {ω | ENNReal.ofReal H ≤ ENNReal.ofReal (Z ω)} := by
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (le_of_lt (not_le.mp hω))
      have hHne : ENNReal.ofReal H ≠ 0 := (ENNReal.ofReal_pos.mpr hHpos).ne'
      calc P {ω | Z ω ≤ H}ᶜ ≤ P {ω | ENNReal.ofReal H ≤ ENNReal.ofReal (Z ω)} := measure_mono hsub
        _ ≤ (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) / ENNReal.ofReal H :=
          meas_ge_le_lintegral_div hZm hHne
            ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal Cz / ENNReal.ofReal H := ENNReal.div_le_div_right hZint _
        _ ≤ ENNReal.ofReal (max Cz 0) / ENNReal.ofReal H :=
          ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
        _ = ENNReal.ofReal (max Cz 0 / H) := (ENNReal.ofReal_div_of_pos hHpos).symm
        _ ≤ ENNReal.ofReal p := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hHpos, hH]
          have hm : 0 ≤ max Cz 0 := le_max_right _ _
          rw [mul_add, mul_one, mul_div_cancel₀ _ hppos.ne']
          linarith
    have hX : P {ω | ENNReal.ofReal (b * sD z r ω) ≤ annulusCross (D ω).toExtMetric z r}ᶜ ≤
        ENNReal.ofReal p := by
      refine (measure_mono fun ω hω => ?_).trans (hbP z r hr)
      have hω' : ¬ ENNReal.ofReal (b * sD z r ω) ≤ annulusCross (D ω).toExtMetric z r := hω
      exact lt_of_not_ge hω'
    have hN : P {ω | ∀ q ∈ menu, (E ω).toExtMetric.Nonsingular q}ᶜ = 0 := by
      have hall : ∀ᵐ ω ∂P, ∀ q ∈ menu, (E ω).toExtMetric.Nonsingular q :=
        (Filter.eventually_all_finset menu).mpr hns
      exact ae_iff.mp hall
    calc P goodᶜ ≤ P eventᶜ + P {ω | Z ω ≤ H}ᶜ +
          P {ω | ENNReal.ofReal (b * sD z r ω) ≤ annulusCross (D ω).toExtMetric z r}ᶜ +
          P {ω | ∀ q ∈ menu, (E ω).toExtMetric.Nonsingular q}ᶜ := by
          simp only [good, compl_inter]
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal p + ENNReal.ofReal p + ENNReal.ofReal p + 0 := by
          rw [hN]
          exact add_le_add (add_le_add (add_le_add hev hZ) hX) le_rfl
      _ = ENNReal.ofReal p₀ := by
          rw [add_zero, ← ENNReal.ofReal_add hppos.le hppos.le,
            ← ENNReal.ofReal_add (by positivity) hppos.le]
          congr 1
          rw [hp]
          ring
  · rintro ω ⟨⟨⟨hω, hZ⟩, hX⟩, hN⟩
    have M := (hreal ω hω H hZ).some
    have hβ' : ∀ k, 0 ≤ β (L₀ + k) := fun k => hβ _
    have hsumL : Summable (fun k => ρ₁ (L₀ + k) * β (L₀ + k)) := by
      have := (summable_nat_add_iff L₀).mpr hsum
      simpa only [Nat.add_comm] using this
    have hsum' : Summable (fun k => (r * ρ₁ (L₀ + k)) * β (L₀ + k)) := by
      simpa only [mul_assoc] using hsumL.mul_left r
    have htsum : ∑' k, (r * ρ₁ (L₀ + k)) * β (L₀ + k) =
        r * ∑' k, ρ₁ (L₀ + k) * β (L₀ + k) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by ring
    have hscale : (4 * (5 : ℝ) ^ d / r) * ∑' k, (r * ρ₁ (L₀ + k)) * β (L₀ + k) =
        4 * (5 : ℝ) ^ d * ∑' k, ρ₁ (L₀ + k) * β (L₀ + k) := by
      rw [htsum]
      field_simp
    have ha' : 4 * (5 : ℝ) ^ d * ∑' k, ρ₁ (L₀ + k) * β (L₀ + k) ≤ min (ε / 4) (1 / 4) := ha
    exact mixedSuccess_of_meshRealization hd (D ω) (E ω) hr M hβ' hsum'
      (by rw [hscale]; exact ha'.trans (min_le_left _ _))
      (by rw [hscale]; exact ha'.trans (min_le_right _ _))
      (hR r hr) hH0 hb (hsD z r ω hr) hε (by rw [hK]; linarith)
      (fun AD => hX.trans (annulusCross_le_len AD)) hN

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.crossing_lower_probability
#print axioms PositiveQMetric.S14.exists_mixed_connector_seed_event
