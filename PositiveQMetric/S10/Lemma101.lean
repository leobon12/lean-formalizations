import PositiveQMetric.S10.FixedDeletion
import PositiveQMetric.S10.StoppedLaw
import PositiveQMetric.S10.InitialCutoffs
import HigherDimLQGMetric.Weak.DetLFPP
import PositiveQMetric.Field.LFPP

/-!
# SV-10.3: Lemma 10.1 / (10.1), assembled (convolution model)

Paper Lemma 10.1, text lines 1970–1997 (PDF pp. 36–37); blueprint step SV-10.3.
With the reference shell `R = 4·2^{k₀}` (any `R ≥ 2^{k₀}`, `R ≥ 1` works) and the
once-chosen large `k₀` (SV-10.1) and small `p₀` (the counting condition), for
every `0 < δ ≤ 1` there are `L_δ, a_δ > 0`, independent of `n`, with
`P[D_n(B_{δ/8}(0), B_{δ/8}(e₁); B₂) ≤ L_δ c_n] ≥ a_δ` for **every** `n ≥ 0`.

Proof: SV-10.1 (`s10_fixed_deletion`) gives `c_{n-k₀} ≤ K_del c_n`; SV-10.2
(`s10_stop_localize`) gives the bound in units `c_{n-k₀}` for `n ≥ k₀`; the
finitely many initial cutoffs are absorbed by `s10_cheap_event_all_cutoffs`
(finiteness of each prelimit distance, no atomlessness).
The only inputs are the §§2–4 inputs of SV-10.1/SV-10.2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ}

/-- **Lemma 10.1 / (10.1)** (convolution model). -/
theorem s10_lemma_10_1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    {RK Rρ : ℝ} (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hErase : S04WeightedErasureInput d) {ξ : ℝ} (hξ : 0 < ξ)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5+RK+Rρ)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x)) :
    ∃ k₁ : ℕ, ∀ k₀ : ℕ, k₁ ≤ k₀ → ∀ R : ℝ, (2 : ℝ) ^ k₀ ≤ R → 1 ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ n : ℕ,
        ENNReal.ofReal a ≤ P {ω | ENNReal.ofReal
          (lfppSetDist ξ (X n ω) (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8))) ≤
          ENNReal.ofReal (L * LQGMetric.lowerQuantile
            (P.map (fun ω => shellCrossing ξ R (X n ω))) p)} := by
  obtain ⟨k₁, hk₁⟩ := s10_fixed_deletion hW hd h210 hRestrict hRK hRρ hSupport hErase hξ
    hp0 hp1 hθ1 hpSmall hθ hXm hHm hFm
  refine ⟨k₁, fun k₀ hk₀ R hR hR1 δ hδ hδ1 => ?_⟩
  obtain ⟨Kdel, hKdel, hdel⟩ := hk₁ k₀ hk₀ R hR1
  obtain ⟨L, hL, a, ha, hlarge⟩ := s10_stop_localize hd h210 hsym hRρ hSupport hXm hHm hξ
    hp0 hp1 k₀ hR hδ hδ1
  set c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X n ω))) p with hc
  have hRpos : 0 < R := by linarith
  have hcpos : ∀ n, 0 < c n := fun n => HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_acrossDist (fun ω => (X n ω).continuous) (hXm n) ξ 0 (2*R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (X n ω).continuous hRpos.le (by linarith)) hp0 hp1
  have hafin : a ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top P _) (hlarge k₀ le_rfl)
  have hY : ∀ (n : ℕ) (ω : Ω), ENNReal.ofReal
      (lfppSetDist ξ (X n ω) (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8))) ≠ ⊤ :=
    fun _ _ => ENNReal.ofReal_ne_top
  apply s10_cheap_event_all_cutoffs P (fun n ω => ENNReal.ofReal
      (lfppSetDist ξ (X n ω) (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8))))
    hY c hcpos k₀ hKdel
  · intro n hn
    have h := hdel (n - k₀)
    rwa [Nat.sub_add_cancel hn] at h
  · refine ⟨L, a.toReal, hL, ENNReal.toReal_pos ha.ne' hafin, fun n hn => ?_⟩
    rw [ENNReal.ofReal_toReal hafin]
    refine (hlarge n hn).trans (measure_mono fun ω hω => ?_)
    exact ENNReal.ofReal_le_ofReal hω.le

/-- **SV-10.3 → SV-10.4 (path form of the cheap event).** On the event of
(10.1), with any strict slack, there is a piecewise `C¹` path in `B₂` from the
cube `B_{δ/8}(0)` to the cube `B_{δ/8}(e₁)` whose (shared, extended) LFPP length is
below `(L+1)c`. This is the `hcross` premise of `s10_localized_low_event` at
contact indices (`Cₙ = cₙ`), with `Crosses γ := γ 0 ∈ B_{δ/8}(0) ∧ γ 1 ∈ B_{δ/8}(e₁)`
and `U = B₂`. -/
theorem s10_cheap_path_of_setDist {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 0 < d)
    (h : lfppSetDist ξ φ (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8)) < x) :
    ∃ (γ : ℝ → Space d) (y z : Space d), (γ 0 ∈ obox (0 : Rd d) (δ / 8) ∧
      γ 1 ∈ obox (e₁ d) (δ / 8)) ∧ HigherDimLQGMetric.IsPiecewiseC1Path γ y z ∧
      MapsTo γ (Icc 0 1) (obox (0 : Rd d) 2) ∧ weightedLength ξ φ γ < ENNReal.ofReal x := by
  have hpair : (obox (0 : Rd d) (δ / 8) ×ˢ obox (e₁ d) (δ / 8)).Nonempty :=
    ⟨(0, e₁ d), fun i => by simp only [sub_self, abs_zero]; positivity,
      fun i => by simp only [sub_self, abs_zero]; positivity⟩
  have hne : ((fun p : Rd d × Rd d => lfppDistOn ξ φ (obox 0 2) p.1 p.2) ''
      (obox (0 : Rd d) (δ / 8) ×ˢ obox (e₁ d) (δ / 8))).Nonempty := hpair.image _
  obtain ⟨_, ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩, hyz⟩ := exists_lt_of_csInf_lt hne h
  have he₁ : ∀ i, |e₁ d i| ≤ 1 := fun i => by
    have := HigherDimLFPP.DGZ.abs_apply_le_norm (e₁ d) i
    rwa [HigherDimLFPP.Lower.norm_e₁ hd] at this
  have hyU : y ∈ obox (0 : Rd d) 2 := fun i => by have := hy i; linarith
  have hzU : z ∈ obox (0 : Rd d) 2 := fun i => by
    have h1 := hz i
    have h2 := he₁ i
    simp only [PiLp.zero_apply, sub_zero]
    have h3 : |z i| ≤ |z i - e₁ d i| + |e₁ d i| := by
      have := abs_add_le (z i - e₁ d i) (e₁ d i); simpa using this
    linarith
  obtain ⟨γ0, hγ0, hγ0V⟩ := PcwJoined.of_convex (HigherDimLFPP.DGZ.convex_obox 0 2) hyU hzU
  have hne' : Nonempty {γ : ℝ → Rd d // IsPcwC1Path γ y z ∧ MapsTo γ (Icc 0 1) (obox 0 2)} :=
    ⟨⟨γ0, hγ0, hγ0V⟩⟩
  have hyz' : (⨅ γ : {γ : ℝ → Rd d // IsPcwC1Path γ y z ∧ MapsTo γ (Icc 0 1) (obox 0 2)},
      lfppLength ξ φ γ.1) < x := hyz
  obtain ⟨γs, hγlen⟩ := exists_lt_of_ciInf_lt hyz'
  have hγ : IsPcwC1Path γs.1 y z := γs.2.1
  refine ⟨γs.1, y, z, ⟨by rw [hγ.source]; exact hy, by rw [hγ.target]; exact hz⟩, hγ, γs.2.2, ?_⟩
  rw [weightedLength, HigherDimLQGMetric.lfppLen_eq_ofReal hφ hγ]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (lfppLength_nonneg _ _ _) hγlen)).mpr hγlen

/-- **SV-10.3 in the form consumed by SV-10.4**: along any sequence of contact
indices (`Cₙ = cₙ`), the cheap crossing between the two cubes in `B₂` has
probability at least a fixed `p' > 0` (the `hcross` premise of
`s10_localized_low_event`, with cost `(L_δ+1)Cₙ`). -/
theorem s10_contact_crossing {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    {RK Rρ : ℝ} (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hErase : S04WeightedErasureInput d) {ξ : ℝ} (hξ : 0 < ξ)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5+RK+Rρ)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x)) :
    ∃ k₁ : ℕ, ∀ k₀ : ℕ, k₁ ≤ k₀ → ∀ R : ℝ, (2 : ℝ) ^ k₀ ≤ R → 1 ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L' : ℝ, 0 < L' ∧ ∃ p' : ℝ, 0 < p' ∧
        ∀ (Cn : ℕ → ℝ) (N : ℕ → ℕ),
          (∀ j, Cn (N j) = LQGMetric.lowerQuantile
            (P.map (fun ω => shellCrossing ξ R (X (N j) ω))) p) →
          ∀ j, ENNReal.ofReal p' ≤ P {ω | ∃ (γ : ℝ → Space d) (y z : Space d),
            (γ 0 ∈ obox (0 : Rd d) (δ / 8) ∧ γ 1 ∈ obox (e₁ d) (δ / 8)) ∧
            HigherDimLQGMetric.IsPiecewiseC1Path γ y z ∧ MapsTo γ (Icc 0 1) (obox (0 : Rd d) 2) ∧
            weightedLength ξ (X (N j) ω) γ < ENNReal.ofReal (L' * Cn (N j))} := by
  obtain ⟨k₁, hk₁⟩ := s10_lemma_10_1 hW hd h210 hsym hRestrict hRK hRρ hSupport hErase hξ
    hp0 hp1 hθ1 hpSmall hθ hXm hHm hFm
  refine ⟨k₁, fun k₀ hk₀ R hR hR1 δ hδ hδ1 => ?_⟩
  obtain ⟨L, a, hL, ha, hev⟩ := hk₁ k₀ hk₀ R hR hR1 δ hδ hδ1
  refine ⟨L + 1, by linarith, a, ha, fun Cn N hCn j => (hev (N j)).trans
    (measure_mono fun ω hω => ?_)⟩
  simp only [mem_ofPred_eq] at hω ⊢
  have hRpos : 0 < R := by linarith
  have hc : 0 < LQGMetric.lowerQuantile
      (P.map (fun ω => shellCrossing ξ R (X (N j) ω))) p :=
    HigherDimLFPP.Conc.lowerQuantile_map_pos
      (measurable_acrossDist (fun ω => (X (N j) ω).continuous) (hXm (N j)) ξ 0 (2*R) R).aemeasurable
      (ae_of_all _ fun ω => acrossDist_pos hd (X (N j) ω).continuous hRpos.le (by linarith)) hp0 hp1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hω
  rw [hCn j]
  exact s10_cheap_path_of_setDist (X (N j) ω).continuous hδ hδ1 hd (by nlinarith)

end PositiveQMetric

#print axioms PositiveQMetric.s10_lemma_10_1
#print axioms PositiveQMetric.s10_cheap_path_of_setDist
#print axioms PositiveQMetric.s10_contact_crossing
