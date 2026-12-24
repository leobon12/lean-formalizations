import StrongConfluence.ChnMain
import StrongConfluence.CheMain

/-!
# The chaining, all clauses

* `rep … x`: a chosen representative of `x` at the level `k`; `ā_k(x) = mpt … S k (rep … x) ω`; `Chained.isRep`.
* `Chained.link_rep`: the links for the chosen representatives, in the form of the hypothesis `hlink` of `Att.attachment_shCrossing`.
* **`chaining_all`**: the chaining, part (a) to (e): `Chained` and `Che.Low` for all `k ≥ M₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Msh StrongConfluence.Usa
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Chn

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

open Classical in
/-- a representative of `x` at the level `k` -/
def rep (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M L' : ℝ) (k : ℕ) (ω : Ω) (x : Space d) : Zd d :=
  if h : ∃ z, IsRep ξ q ρ D S R M L' k ω x z then h.choose else 0

variable {S : Setup K P} {R M L L' σ : ℝ} {k : ℕ} {ω : Ω}

theorem Chained.isRep (h : Chained ξ q ρ D S R M L L' σ k ω) (x : Space d) : IsRep ξ q ρ D S R M L' k ω x (rep ξ q ρ D S R M L' k ω x) := by
  rw [rep, dite_eq_left (h.exists_rep x)]; exact (h.exists_rep x).choose_spec

/-- The links for the chosen representatives, inside any `V ⊇ cbox x (Π(k) r)` -/
theorem Chained.link_rep (h : Chained ξ q ρ D S R M L L' σ k ω) (h' : Chained ξ q ρ D S R M L L' σ (k + 1) ω) {x : Space d} (hx : x ∈ cbox (0 : Space d) L) {V : Set (Space d)} (hV : cbox x (Pol R k * 2⁻¹ ^ k) ⊆ V) :
    ∃ (γ : ℝ → Space d) (a b : ℝ), Att.Connects (nrm ξ ρ D (field S ω)).toExtMetric V (mpt ξ q ρ D S k (rep ξ q ρ D S R M L' k ω x) ω) (mpt ξ q ρ D S (k + 1) (rep ξ q ρ D S R M L' (k + 1) ω x) ω)
      (ENNReal.ofReal ((2 : ℝ) ^ (σ * k) * Nrm.unit ξ q (field S ω) (2⁻¹ ^ k) x)) γ a b ∧ MapsTo γ (Icc a b) (cbox x (Pol R k * 2⁻¹ ^ k)) := by
  obtain ⟨γ, ℓ, h1, h2, h3, h4, h5⟩ := h.link x hx _ _ (h.isRep x) (h'.isRep x)
  exact ⟨γ, 0, ℓ, ⟨h1, h2, h3, h4.mono_right hV, h5⟩, h4⟩

variable (K) in
/-- **The chaining, clauses (a) to (e).** -/
theorem chaining_all (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) : ∃ (R M : ℝ) (Q : Polynomial ℝ), 4 < R ∧ 1 ≤ M ∧ (∀ k : ℕ, Q.eval (k : ℝ) = Pol R k) ∧ ∀ {L L' σ : ℝ}, 0 ≤ L → L < L' → 0 < σ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∃ M₀ : Ω → ℕ, Measurable M₀ ∧ (∀ m : ℕ, P {ω | m < M₀ ω} ≤ ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log (m + 2)))) ∧
      ∀ᵐ ω ∂P, ∀ k, M₀ ω ≤ k → Chained ξ q ρ D S R M L L' σ k ω ∧
        ∀ x ∈ cbox (0 : Space d) L, ∀ (γ : ℝ → Space d) (u v : ℝ), (nrm ξ ρ D (field S ω)).toExtMetric.IsCurve γ u v → γ u = x → γ v ∉ obox x (5 * 2⁻¹ ^ k) →
          ENNReal.ofReal ((2 : ℝ) ^ (-(σ * k)) * Nrm.unit ξ q (field S ω) (2⁻¹ ^ k) x) ≤ (nrm ξ ρ D (field S ω)).toExtMetric.len γ u v := by
  obtain ⟨R, M, hR, hM, h⟩ := chaining (ρ := ρ) K hd hξ hD
  obtain ⟨Q, hQ⟩ := exists_poly R
  refine ⟨R, M, Q, hR, hM, hQ, fun {L L' σ} hL hLL hσ => ?_⟩
  obtain ⟨c₁, C₁, h1, h2, h3⟩ := h hL hLL hσ
  obtain ⟨c₂, C₂, h4, h5, h6⟩ := Che.exists_low_level (ρ := ρ) K hd hξ hD ⌈L⌉₊ hσ
  refine ⟨min c₁ c₂, C₁ + C₂, lt_min h1 h4, by positivity, fun {Ω _ P} S => ?_⟩
  obtain ⟨M₁, m1, t1, a1⟩ := h3 S
  obtain ⟨M₂, m2, t2, a2⟩ := h6 S
  obtain ⟨M₀, m0, t0, a0⟩ := max_levels h2 h5 m1 m2 t1 t2 a1 a2
  exact ⟨M₀, m0, t0, a0.mono fun ω h7 k hk => ⟨(h7 k hk).1, fun x hx => (h7 k hk).2 x (Nrm.cbox_mono 0 (Nat.le_ceil L) hx)⟩⟩

end StrongConfluence.Chn
