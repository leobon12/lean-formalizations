import PositiveQMetric.Interfaces.I04Inputs
import PositiveQMetric.Interfaces.I02FieldError
import LQGMetric.Gaussian.SupTailField

/-!
# IF-04-c: the regularization input of interface I04 is a theorem

`I04RegularizationInput p` (SV-02.7 with `V₀ = 1` and SV-02.9's pinned correction): on any
white-noise space carrying sharp versions `H_n`, there is a normalized log-correlated field `g`
on the same space such that on every bounded open `U` the error
`|g * ρ_{2^{-t}} − H_{⌊t⌋}|` is dominated by a measurable `S ≥ 0` with
`P(S ≥ A √(⌊t⌋+1) + s) ≤ 2 exp(−s²/(2V))`, for every deterministic real cutoff `t`.

Proof (no input). `g` is F-0's sphere-pinned field `spherePinnedField F g₀` of the joint
fine/coarse realization `exists_source_field` (a normalized LGF on the same space). IF-02's
`i02_field_error` (Lemma 2.6 with (2.3), proved) bounds, on a box containing `U`,
`|g * ρ_{2^{-t}} − H_{n+1}|` for `t ∈ [n,n+1]` and `|H_n − H_{n+1}|` by
`B √(n+1) + 5σ` outside probability `K₀ e^{l(n+1)} e^{−cσ²}`, for sharp versions at every real
cutoff; the given integer family agrees with them almost surely (`sharpVersion_unique`).
`S` is the supremum over the box (measurable through a dense sequence). With
`A = 4(B + D)`, `D = 5 √((l+K₀)/c)` and `σ = (D√(n+1) + s/4)/5` the prefactor is absorbed:
`K₀ e^{l(n+1)} e^{−cσ²} ≤ e^{−cs²/400}`, so `V = 200/c`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Bounded sets lie in a closed coordinate box around the origin. -/
theorem i04c_subset_box {d : ℕ} {U : Set (Space d)} (hU : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 ≤ R ∧ U ⊆ HigherDimLFPP.Osc.box (0 : Space d) R := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun z hz i => ?_⟩
  have h := hR hz
  rw [Metric.mem_closedBall, dist_zero_right] at h
  calc |z i - (0 : Space d) i| = |z i| := by simp
    _ ≤ ‖z‖ := HigherDimLFPP.DGZ.abs_apply_le_norm _ i
    _ ≤ max R 0 := h.trans (le_max_left _ _)

/-- The supremum of `|f|` over a closed box, for a continuous, pointwise measurable random field:
measurable, nonnegative, dominating on the box, and approximated from below on the box. -/
theorem i04c_boxSup {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Space d → ℝ)
    (hc : ∀ ω, Continuous (f ω)) (hm : ∀ z, Measurable fun ω => f ω z) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (fun ω => ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |f ω z|) ∧
      (∀ ω, 0 ≤ ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |f ω z|) ∧
      (∀ ω, ∀ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
        |f ω z| ≤ ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |f ω z|) ∧
      ∀ ω (θ : ℝ), θ < ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |f ω z| →
        ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R, θ < |f ω z| := by
  have : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box _ _)
  have h0 : (0 : Space d) ∈ HigherDimLFPP.Osc.box (0 : Space d) R := fun i => by simp [hR]
  have : Nonempty (HigherDimLFPP.Osc.box (0 : Space d) R) := ⟨⟨0, h0⟩⟩
  have hcs : ∀ ω, Continuous fun z : HigherDimLFPP.Osc.box (0 : Space d) R => |f ω z| :=
    fun ω => ((hc ω).comp continuous_subtype_val).abs
  have hbdd : ∀ ω, BddAbove (Set.range fun z : HigherDimLFPP.Osc.box (0 : Space d) R =>
      |f ω z|) := fun ω => (isCompact_range (hcs ω)).bddAbove
  refine ⟨?_, fun ω => (abs_nonneg _).trans (le_ciSup (hbdd ω) ⟨0, h0⟩),
    fun ω z hz => le_ciSup (hbdd ω) ⟨z, hz⟩, fun ω θ hθ => ?_⟩
  · obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (HigherDimLFPP.Osc.box (0 : Space d) R)
    have heq : (fun ω => ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |f ω z|) =
        fun ω => ⨆ k, |f ω (u k)| := by
      funext ω
      exact LQGMetric.SupTail.iSup_eq_iSup_denseSeq (hcs ω) hu (hbdd ω)
    rw [heq]
    exact Measurable.iSup fun k => (hm (u k)).abs
  · obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup hθ
    exact ⟨z, z.2, hz⟩

/-- `K₀ e^{-K₀(n+1)} ≤ 1`. -/
theorem i04c_mul_exp_neg_le_one {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (n : ℕ) :
    K₀ * Real.exp (-(K₀ * ((n : ℝ) + 1))) ≤ 1 := by
  have h1 : K₀ ≤ Real.exp K₀ := by have := Real.add_one_le_exp K₀; linarith
  have h2 : Real.exp (-(K₀ * ((n : ℝ) + 1))) ≤ Real.exp (-K₀) := by
    apply Real.exp_le_exp.mpr
    have := Nat.cast_nonneg (α := ℝ) n
    nlinarith
  calc K₀ * Real.exp (-(K₀ * ((n : ℝ) + 1))) ≤ Real.exp K₀ * Real.exp (-K₀) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Absorbing the prefactor `K₀ e^{l(n+1)}` into the shift `D √(n+1)`:
`K₀ e^{l(n+1)} e^{-c((D√(n+1)+u)/5)²} ≤ e^{-cu²/25}` when `D = 5 √((l+K₀)/c)`. -/
theorem i04c_tail_numeric {K₀ l c D u : ℝ} (hK₀ : 0 ≤ K₀) (hl : 0 ≤ l) (hc : 0 < c)
    (hD : D = 5 * Real.sqrt ((l + K₀) / c)) (n : ℕ) (hu : 0 ≤ u) :
    K₀ * Real.exp (l * ((n : ℝ) + 1)) *
        Real.exp (-c * ((D * Real.sqrt ((n : ℝ) + 1) + u) / 5) ^ 2) ≤
      Real.exp (-c * u ^ 2 / 25) := by
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDsq : c * D ^ 2 = 25 * (l + K₀) := by
    rw [hD, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hsq : r ^ 2 = (n : ℝ) + 1 := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  rw [← hr]
  have hkey : (l + K₀) * ((n : ℝ) + 1) + c * u ^ 2 / 25 ≤ c * ((D * r + u) / 5) ^ 2 := by
    have he : c * ((D * r + u) / 5) ^ 2 =
        (c * D ^ 2 * r ^ 2 + 2 * (c * D * r * u) + c * u ^ 2) / 25 := by ring
    rw [he, hDsq, hsq]
    have : 0 ≤ c * D * r * u := by positivity
    linarith
  have hexp : Real.exp (-c * ((D * r + u) / 5) ^ 2) ≤
      Real.exp (-(l + K₀) * ((n : ℝ) + 1)) * Real.exp (-c * u ^ 2 / 25) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * ((D * r + u) / 5) ^ 2)
      ≤ K₀ * Real.exp (l * ((n : ℝ) + 1)) *
          (Real.exp (-(l + K₀) * ((n : ℝ) + 1)) * Real.exp (-c * u ^ 2 / 25)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (K₀ * Real.exp (-(K₀ * ((n : ℝ) + 1)))) * Real.exp (-c * u ^ 2 / 25) := by
        have : Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-(l + K₀) * ((n : ℝ) + 1)) =
            Real.exp (-(K₀ * ((n : ℝ) + 1))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc K₀ * Real.exp (l * ((n : ℝ) + 1)) *
              (Real.exp (-(l + K₀) * ((n : ℝ) + 1)) * Real.exp (-c * u ^ 2 / 25))
            = K₀ * (Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-(l + K₀) * ((n : ℝ) + 1))) *
                Real.exp (-c * u ^ 2 / 25) := by ring
          _ = _ := by rw [this]
    _ ≤ 1 * Real.exp (-c * u ^ 2 / 25) :=
        mul_le_mul_of_nonneg_right (i04c_mul_exp_neg_le_one hK₀ n) (Real.exp_pos _).le
    _ = _ := one_mul _

/-- Splitting a large difference: `T/2 < |a − b|` forces `T/4 < |a|` or `T/4 < |b|`. -/
theorem i04c_split {a b T : ℝ} (h : T / 2 < |a - b|) : T / 4 < |a| ∨ T / 4 < |b| := by
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  have := abs_sub a b
  linarith [hc.1, hc.2]

/-- **`I04RegularizationInput` holds**, for every parameter. -/
theorem I04RegularizationInput_holds (p : Parameters) : I04RegularizationInput p := by
  intro K Ω _ P W hW H hH
  have := hW.isProbabilityMeasure
  have hd3 := p.dimension
  have : NeZero p.d := ⟨by omega⟩
  have hd2 : 2 ≤ p.d := by omega
  obtain ⟨F, g, hF, -, hg, hp, hh⟩ := exists_source_field hd2 hW K
  choose H' hH' using fun t : ℝ≥0 => exists_sharpVersion hW K t
  refine ⟨spherePinnedField F g, hh, fun U hU => ?_⟩
  obtain ⟨R, hR, hUR⟩ := i04c_subset_box hU
  obtain ⟨B, K₀, l, c, hB, hK₀, hl, hc, herr1, herr2⟩ :=
    i02_field_error hd2 hW K p.ρ hF hg hp H' hH' hR
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 5 * Real.sqrt ((l + K₀) / c) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨4 * (B + D), 200 / c, by positivity, by positivity, fun t => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(t : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hn]
  have hnt : (n : ℝ) ≤ t := hn ▸ Nat.floor_le t.2
  have htn : (t : ℝ) ≤ n + 1 := (hn ▸ Nat.lt_floor_add_one (t : ℝ)).le
  let f : Ω → Space p.d → ℝ := fun ω z =>
    mollify p.ρ (dyadicScale t) (spherePinnedField F g ω) z - H n z ω
  have hfc : ∀ ω, Continuous (f ω) := fun ω =>
    (continuous_mollify _ _ _).sub ((hH n).continuous ω)
  have hfm : ∀ z, Measurable fun ω => f ω z := fun z =>
    ((measurable_mollify p.ρ (dyadicScale t)).comp
      (hh.1.measurable.prodMk measurable_const)).sub ((hH n).measurable z)
  obtain ⟨hSm, hS0, hSdom, hSapprox⟩ := i04c_boxSup f hfc hfm hR
  refine ⟨_, hSm, hS0, ae_of_all _ fun ω z hz => hSdom ω z (hUR hz), fun s hs => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Real.one_le_sqrt.mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  rw [← hr]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (D * r + s / 4) / 5 := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hthr : B * r + 5 * σ = (4 * (B + D) * r + s) / 4 := by rw [hσ]; ring
  -- the two bad events of IF-02's field error
  let E₁ : Set Ω := {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space p.d) R,
    B * Real.sqrt ((n : ℝ) + 1) + 5 * σ <
      |mollify p.ρ (dyadicScale t) (spherePinnedField F g ω) z - H' ((n : ℝ≥0) + 1) z ω|}
  let E₂ : Set Ω := {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space p.d) R,
    B * Real.sqrt ((n : ℝ) + 1) + 5 * σ < |H' (n : ℝ≥0) z ω - H' ((n : ℝ≥0) + 1) z ω|}
  have hP₁ : P E₁ ≤ ENNReal.ofReal (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * σ ^ 2)) :=
    herr1 n t hnt htn σ hσ0
  have hP₂ : P E₂ ≤ ENNReal.ofReal (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * σ ^ 2)) :=
    herr2 n (n : ℝ≥0) (by simp) (by simp) σ hσ0
  have hnum : K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * σ ^ 2) ≤
      Real.exp (-c * s ^ 2 / 400) := by
    have h := i04c_tail_numeric hK₀ hl hc hD n (u := s / 4) (by positivity)
    rw [← hr, ← hσ] at h
    have he : -c * (s / 4) ^ 2 / 25 = -c * s ^ 2 / 400 := by ring
    rw [he] at h
    exact h
  -- the event is almost surely inside `E₁ ∪ E₂`
  have hT0 : 0 < 4 * (B + D) * r + s := by
    have : 0 < 4 * (B + D) * r := by positivity
    linarith
  have hsub : {ω | 4 * (B + D) * r + s ≤
      ⨆ z : HigherDimLFPP.Osc.box (0 : Space p.d) R, |f ω z|} ≤ᵐ[P] (E₁ ∪ E₂ : Set Ω) := by
    filter_upwards [sharpVersion_unique K (n : ℝ≥0) (hH n) (hH' (n : ℝ≥0))] with ω hω hmem
    have hlt : (4 * (B + D) * r + s) / 2 <
        ⨆ z : HigherDimLFPP.Osc.box (0 : Space p.d) R, |f ω z| :=
      lt_of_lt_of_le (by linarith) hmem
    obtain ⟨z, hz, hzlt⟩ := hSapprox ω _ hlt
    have hfz : f ω z = (mollify p.ρ (dyadicScale t) (spherePinnedField F g ω) z -
        H' ((n : ℝ≥0) + 1) z ω) - (H' (n : ℝ≥0) z ω - H' ((n : ℝ≥0) + 1) z ω) := by
      simp only [f, hω z]
      ring
    rw [hfz] at hzlt
    rcases i04c_split hzlt with h1 | h2
    · left
      refine ⟨z, hz, ?_⟩
      rw [← hr, hthr]
      exact h1
    · right
      refine ⟨z, hz, ?_⟩
      rw [← hr, hthr]
      exact h2
  have hPev : P {ω | 4 * (B + D) * r + s ≤
      ⨆ z : HigherDimLFPP.Osc.box (0 : Space p.d) R, |f ω z|} ≤
      ENNReal.ofReal (2 * Real.exp (-c * s ^ 2 / 400)) := by
    calc _ ≤ P (E₁ ∪ E₂) := measure_mono_ae hsub
      _ ≤ P E₁ + P E₂ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-c * s ^ 2 / 400)) +
          ENNReal.ofReal (Real.exp (-c * s ^ 2 / 400)) :=
        add_le_add (hP₁.trans (ENNReal.ofReal_le_ofReal hnum))
          (hP₂.trans (ENNReal.ofReal_le_ofReal hnum))
      _ = ENNReal.ofReal (2 * Real.exp (-c * s ^ 2 / 400)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  have hV : -s ^ 2 / (2 * (200 / c)) = -c * s ^ 2 / 400 := by
    field_simp
    ring
  rw [hV, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hPev

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.I04RegularizationInput_holds
