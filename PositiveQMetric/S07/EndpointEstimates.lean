import PositiveQMetric.S07.UpperComparison

/-!
# SV-07.10: endpoint repair boxes and fine-only mass

Paper Lemma 7.3, (7.5), endpoint paragraph, text lines 1583–1597
(PDF p. 30). For finite-range fine labels with marginal bad probability
below the Peierls threshold, the literal fine-only radius `T_v`
(`fineRepairRadius`: least box radius about `v` containing a free site)
and the fine repair mass `S_v` (`fineRepairMass`: all fine edge costs in
that box, with the box cardinality as multiplicity) satisfy

* `P(T_v > t) ≤ C exp(-c t)` for real `t ≥ 1`, and
* `E[S_v^p] ≤ K_m (sup_e E[cost(e)^{2p}])^{1/2}`,

with `C, c, K_m` depending only on `d`. No independence between the radius
and the edge costs is used: each deterministic radius value is handled by
Cauchy–Schwarz (`fineRepairMass_lintegral_le_radius_sum`). With the uniform
`2p`-moment of SV-07.7, `E[cost(e)^{2p}] ≤ H (B_j r)^{2p}`, this is the
blueprint's `E[S_v^p] ≤ C (B_j r)^p` (`endpoint_repair_mass_moment`).
The full-field repair on the small-cluster event is
`full_endpoint_repair_of_smallClusters`.
-/

noncomputable section
open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox)
open scoped ENNReal

namespace PositiveQMetric

private theorem prob_le_one_exp {C c : ℝ} (hc : 0 < c) (t : ℕ) (ht : t ≤ 1) :
    (1 : ℝ) ≤ max 1 C * Real.exp c * Real.exp (-c * t) := by
  have h1 : (1:ℝ) ≤ max 1 C := le_max_left _ _
  have h2 : (1:ℝ) ≤ Real.exp c * Real.exp (-c * t) := by
    rw [← Real.exp_add]
    apply Real.one_le_exp
    have : (t:ℝ) ≤ 1 := by exact_mod_cast ht
    nlinarith
  calc (1:ℝ) = 1 * 1 := by ring
    _ ≤ max 1 C * (Real.exp c * Real.exp (-c * t)) :=
      mul_le_mul h1 h2 zero_le_one (by positivity)
    _ = _ := by ring

/-- **SV-07.10, (7.5)**: the radius tail and the fine-mass moment of the
literal endpoint construction, for every probability space, finite-range
label family, fine field, mesh and deterministic endpoint. -/
theorem endpoint_repair_estimates {d : ℕ} (hd : 2 ≤ d) :
    ∃ Ct ct Km : ℝ, 0 < Ct ∧ 0 < ct ∧ 0 < Km ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (closed : Zd d → Set Ω), (∀ z, MeasurableSet (closed z)) →
        ∀ (hf : ∀ ω, {z | ω ∈ closed z}.Finite) {range : ℕ} {ε θ : ℝ≥0∞},
        (∀ z, P (closed z) ≤ ε) → ProductBound P closed range →
        θ ≤ 1 → ε ≤ θ ^ ((range + 1) ^ d) → (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ →
        ∀ (ξ r : ℝ) (F : Ω → C(Space d, ℝ)), Measurable F →
        ∀ (v : Zd d) {p : ℝ}, 0 < p → 2 * p ≤ 1 → ∀ {H : ℝ≥0∞},
        (∀ z z' : Zd d, LAdj z z' →
          (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F ω)
            (obox (latPt r z) (2 * r)) (latPt r z) (latPt r z')) ^ (2 * p) ∂P) ≤ H) →
        (∀ t : ℝ, 1 ≤ t →
          P {ω | t < (fineRepairRadius hd {z | ω ∉ closed z}
            (by simpa only [compl_ofPred, not_not] using hf ω) v : ℝ)} ≤
            ENNReal.ofReal (Ct * Real.exp (-ct * t))) ∧
        (∫⁻ ω, ENNReal.ofReal (fineRepairMass hd ξ r F (fun ω => {z | ω ∉ closed z})
            (fun ω => by simpa only [compl_ofPred, not_not] using hf ω) v ω) ^ p ∂P) ≤
          ENNReal.ofReal Km * H ^ (1 / 2 : ℝ) := by
  obtain ⟨Ct, ct, hCt, hct, htail⟩ := fineRepairRadius_tail_exponential hd
  have hct2 : 0 < ct / 2 := half_pos hct
  have hsum := summable_box_card_exp (2 * d) hct2
  set C' : ℝ := max 1 Ct * Real.exp ct with hC'
  have hC'pos : 0 < C' := by positivity
  set f : ℕ → ℝ := fun t => Real.sqrt C' *
    ((2 * (t : ℝ) + 1) ^ (2 * d) * Real.exp (-(ct / 2) * (t : ℝ))) with hf
  have hf0 : ∀ t, 0 ≤ f t := fun t => by rw [hf]; positivity
  have hfs : Summable f := hsum.mul_left _
  have hKm : 0 < ∑' t, f t := by
    have h0 := hfs.le_tsum 0 (fun t _ => hf0 t)
    have : 0 < f 0 := by rw [hf]; simp only [Nat.cast_zero]; positivity
    linarith
  refine ⟨Ct, ct, ∑' t, f t, hCt, hct, hKm, ?_⟩
  intro Ω _ P _ closed hclosed hfin range ε θ hε hind hθ1 hεθ hθ ξ r F hF v p hp hp2 H hedge
  have hT := htail P closed hfin hε hind hθ1 hεθ hθ v
  refine ⟨hT, ?_⟩
  set Good : Ω → Set (Zd d) := fun ω => {z | ω ∉ closed z} with hGood
  have hGoodm : ∀ z, MeasurableSet {ω | z ∈ Good ω} := fun z => (hclosed z).compl
  have hGoodf : ∀ ω, (Good ω)ᶜ.Finite := fun ω => by
    show {z | ω ∉ closed z}ᶜ.Finite
    simpa only [compl_ofPred, not_not] using hfin ω
  have hcs := fineRepairMass_lintegral_le_radius_sum P hd ξ r F hF Good hGoodm hGoodf v hp hp2
    hedge
  refine hcs.trans ?_
  -- termwise bound
  have hterm : ∀ t : ℕ,
      (P {ω | fineRepairRadius hd (Good ω) (hGoodf ω) v = t}) ^ (1 / 2 : ℝ) *
        (((boxF v t).card : ℝ≥0∞) ^ (2 * p) * ((boxF v t).card : ℝ≥0∞) ^ 2 * H) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (f t) * H ^ (1 / 2 : ℝ) := by
    intro t
    have hN : 1 ≤ (boxF v t).card := by
      rw [card_boxF]; exact Nat.one_le_pow _ _ (by omega)
    have hbox := box_moment_sqrt_le hN hp2 H
    -- probability of the exact radius value
    have hprob : P {ω | fineRepairRadius hd (Good ω) (hGoodf ω) v = t} ≤
        ENNReal.ofReal (C' * Real.exp (-ct * t)) := by
      by_cases ht : t ≤ 1
      · calc _ ≤ 1 := prob_le_one
          _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by
              rw [hC']; exact prob_le_one_exp hct t ht)
      · have ht1 : (1:ℝ) ≤ (t:ℝ) - 1 := by
          have : (2:ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
          linarith
        have hsub : {ω | fineRepairRadius hd (Good ω) (hGoodf ω) v = t} ⊆
            {ω | (t:ℝ) - 1 < (fineRepairRadius hd {z | ω ∉ closed z}
              (by simpa only [compl_ofPred, not_not] using hfin ω) v : ℝ)} := by
          intro ω hω
          simp only [mem_setOf_eq] at hω ⊢
          have : fineRepairRadius hd {z | ω ∉ closed z}
              (by simpa only [compl_ofPred, not_not] using hfin ω) v = t := hω
          rw [this]; linarith
        refine (measure_mono hsub).trans ((hT _ ht1).trans (ENNReal.ofReal_le_ofReal ?_))
        rw [hC', mul_assoc, ← Real.exp_add]
        apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
          (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
    have hsqrt : (P {ω | fineRepairRadius hd (Good ω) (hGoodf ω) v = t}) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt C' * Real.exp (-(ct / 2) * t)) := by
      refine (ENNReal.rpow_le_rpow hprob (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      congr 1
      rw [Real.mul_rpow hC'pos.le (Real.exp_pos _).le, ← Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 2; ring
    have hcard : ((boxF v t).card : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal ((2 * (t : ℝ) + 1) ^ (2 * d)) := by
      rw [card_boxF, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      push_cast
      rw [← pow_mul, mul_comm d 2]
    calc _ ≤ ENNReal.ofReal (Real.sqrt C' * Real.exp (-(ct / 2) * t)) *
          (((boxF v t).card : ℝ≥0∞) ^ 2 * H ^ (1 / 2 : ℝ)) := by gcongr
      _ = ENNReal.ofReal (f t) * H ^ (1 / 2 : ℝ) := by
          rw [hcard, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hf]; ring
  calc _ ≤ ∑' t : ℕ, ENNReal.ofReal (f t) * H ^ (1 / 2 : ℝ) := ENNReal.tsum_le_tsum hterm
    _ = (∑' t : ℕ, ENNReal.ofReal (f t)) * H ^ (1 / 2 : ℝ) := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (∑' t, f t) * H ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hf0 hfs]

/-- **SV-07.10, blueprint form of the mass bound**: if every fine edge cost
has `E[cost^{2p}] ≤ H₀ (B r)^{2p}` (SV-07.7 after scaling), then
`E[S_v^p] ≤ K (B r)^p`. -/
theorem endpoint_repair_mass_moment {d : ℕ} (hd : 2 ≤ d) :
    ∃ Km : ℝ, 0 < Km ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (closed : Zd d → Set Ω), (∀ z, MeasurableSet (closed z)) →
        ∀ (hf : ∀ ω, {z | ω ∈ closed z}.Finite) {range : ℕ} {ε θ : ℝ≥0∞},
        (∀ z, P (closed z) ≤ ε) → ProductBound P closed range →
        θ ≤ 1 → ε ≤ θ ^ ((range + 1) ^ d) → (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ →
        ∀ (ξ r : ℝ) (F : Ω → C(Space d, ℝ)), Measurable F →
        ∀ (v : Zd d) {p : ℝ}, 0 < p → 2 * p ≤ 1 → ∀ {H₀ Bscale : ℝ}, 0 ≤ H₀ → 0 ≤ Bscale →
        (∀ z z' : Zd d, LAdj z z' →
          (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F ω)
            (obox (latPt r z) (2 * r)) (latPt r z) (latPt r z')) ^ (2 * p) ∂P) ≤
              ENNReal.ofReal (H₀ * (Bscale * r) ^ (2 * p))) →
        0 ≤ r →
        (∫⁻ ω, ENNReal.ofReal (fineRepairMass hd ξ r F (fun ω => {z | ω ∉ closed z})
            (fun ω => by simpa only [compl_ofPred, not_not] using hf ω) v ω) ^ p ∂P) ≤
          ENNReal.ofReal (Km * Real.sqrt H₀ * (Bscale * r) ^ p) := by
  obtain ⟨_, _, Km, _, _, hKm, h⟩ := endpoint_repair_estimates hd
  refine ⟨Km, hKm, ?_⟩
  intro Ω _ P _ closed hclosed hfin range ε θ hε hind hθ1 hεθ hθ ξ r F hF v p hp hp2 H₀ Bs
    hH₀ hBs hedge hr
  refine ((h P closed hclosed hfin hε hind hθ1 hεθ hθ ξ r F hF v hp hp2 hedge).2).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul hKm.le]
  congr 1
  rw [Real.mul_rpow hH₀ (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.sqrt_eq_rpow]
  ring_nf

end PositiveQMetric

#print axioms PositiveQMetric.endpoint_repair_estimates
#print axioms PositiveQMetric.endpoint_repair_mass_moment
