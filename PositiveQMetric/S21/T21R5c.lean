import PositiveQMetric.S21.T21R5

/-!
# T21-R5c: the step conclusions of `T21R5Input` (SV-21.10–.17) — finding and repaired form

Target: the conjuncts `hmap`, `hEv`, `hinv`, `hF`, `hshift` of `T21R5Input p Ecan Dcomp C AH`
(`S21/T21R5.lean`), SV-21.10–.17's step conclusions.

**Finding F1 (the target is not derivable as typed).** In `T21R5Input` the output map `hmap` must
put the base field into an output event for every field `g` that has the visited bin data
`S21VisitedBinData`. That predicate carries the endpoint problem, the competitor geodesic and the
visited labels, but **neither the macro near-maximality (13.25)**
`E[K](K₁,K₂) ≥ C·D[K](K₁,K₂) − δS` of the endpoint problem **nor the labels' good witnessing times**
(both are produced by T21-R5's transfer, `S21MenuEndpointData` and `T21R5VisitedMenuDataShell`, and
dropped when the bin data is formed). The shifted count `hshift` (Theorem 13.46, (13.31)) is proved
from the output event's own near-maximality at the shifted field: PR-SV-21-B's
`s21B_active_universe_card_le_of_preds` consumes the first conjunct of `S21BOutputPred` (13.38)
(`B_EventShift.lean`, `h1338`); without it the shortcuts of active labels give no bound on the
active universe. So the output events must contain (13.25), and `hmap` must then produce (13.25)
at the base field from `S21VisitedBinData` alone, which does not imply it. The paper's argument
(SV-21.10–.13 on the event of Proposition 13.31's proof, text 4410–4470) always has (13.25).

**Repair (this file).** The transfer already produces (13.25): `t21r5c_visited_event_shell` keeps
the endpoint data in the event (`T21R5cShellNM`), `t21r5c_visited_bin_data` turns it into the full
bin data `T21R5cBinData` (visited bin data + comparison + cap + (13.25) + continuity + good
witnessing times), and `T21R5cInputW`/`T21R5cInput` is `T21R5InputW`/`T21R5Input` with `hmap`
required only on `T21R5cBinData` and the core attachment in the eligible-contact form
(`S21GoodContact`, the class the transfer consumes; T21-R5a shows the region form false). Its step
part is the named predicate `T21R5cSteps` (`t21r5c_inputW_of_steps`). `t21r5c_transferCountData`
gives the same conclusion as `t21r5_transferCountData` from `T21R5cInput`; `t21r5c_input_of_input`
shows the repaired hypothesis is implied by the old one; `t21r5c_asm6TransferCountField` is the
`Theorem12OpenInputs6.transferCount` adapter.

**Evidence and satisfiability.** `t21r5c_steps_suppress`: whatever the antecedent `Ant` of `hmap`,
the step conjuncts force the `Ant`-visited event to have probability below any `p₀` at arbitrarily
small scales (Gaussian counting), so with `Ant = S21VisitedBinData` they assert the suppression of
the visited event without (13.25), which the paper never does. `t21r5c_steps_of_large_exponent`:
`T21R5cSteps` holds trivially when the occupation exponent exceeds `2d` (no one-line refutation;
rulings Q26/Q29).

**Reduction of the repaired step part.** `t21r5c_steps_of_fieldOutputs`: `T21R5cSteps` follows
from the named hypothesis `T21R5cFieldOutputs` — PR-SV-21-B's field-level output data
(`s21BOutputEvent`, restricted to monochromatic label sets of a spatial colouring), SV-21.14's
shift identities and the visited count at almost every field, pinning invariance, measurability,
Cameron–Martin bounds, and the insertion clause: at every field with `T21R5cBinData`, every
`k`-subset of the visited set has a monochromatic output in the output event. The shifted count is
`s21B_shifted_count_field` summed over the colour classes (`t21r5c_coloured_count`).
`t21r5c_steps_of_fieldInputs` goes one step further: with the data tied to the rules' endpoint
problem, the near-maximality (13.38) of the output events at the base field is *taken from the
(13.25) conjunct of `T21R5cBinData`* (the repaired antecedent), and the insertion clause is
`s21B_outputPred_of_subset` on the largest colour class (`t21r5c_insertion_of_subsets`), from
PR-SV-21-B's lower-count inputs `T21R5cSubsetInputs`; the named hypothesis is
`T21R5cFieldInputs`. Its rule-level clauses are derived rather than assumed: the comparison and
the Weyl identities of `Ecan` and of a strong `Dcomp` (`D_z := Dcomp(· - f_Z)`), continuity of the
weights, invariance and positivity of the macro unit and of the capped local units (zero sphere
means), avoidance of the null exceptional set and pinning invariance, the Cameron–Martin bounds
from a uniform profile bound, the colour-class disjointness from the residue colouring of the
label grid, and the error bounds from the bins' `q ≥ ε^{B₀}/2` (`t21r5c_shiftAt_of_rest`,
`t21r5c_subsetInputs_of_rest`, `t21r5c_error_le`,
`t21r5c_fieldInputsN_of_fieldInputs`, `t21r5cGridCol_disjoint`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-! ### The near-maximal transfer event and the full bin data -/

/-- **The near-maximal visited menu data**: menu endpoints `q₁ ∈ M₁`, `q₂ ∈ M₂` whose endpoint
problem satisfies the comparison, the cap `D[K](K₁,K₂) ≤ A_H S` and the macro near-maximality
(13.25) `C·D[K](K₁,K₂) − δS ≤ E[K](K₁,K₂)`, together with T21-R5's spatial visited menu data for
exactly these endpoints (singleton menus). -/
def T21R5cShellNM {d : ℕ} (A B : ExtMetric (Space d)) (sLoc : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C S η δ ℓ₀ AH ρ : ℝ) (J : Set ℤ)
    (V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)) : Prop :=
  ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂,
    (∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y)) ∧
    s21SetDist A (cappedConstraint 0 R) (s21EndpointSet B V₁ U₁ q₁ (η * S))
        (s21EndpointSet B V₂ U₂ q₂ (η * S)) ≤ ENNReal.ofReal (AH * S) ∧
    ENNReal.ofReal (C * (s21SetDist A (cappedConstraint 0 R) (s21EndpointSet B V₁ U₁ q₁ (η * S))
        (s21EndpointSet B V₂ U₂ q₂ (η * S))).toReal - δ * S) ≤
      s21SetDist B (cappedConstraint 0 R) (s21EndpointSet B V₁ U₁ q₁ (η * S))
        (s21EndpointSet B V₂ U₂ q₂ (η * S)) ∧
    T21R5VisitedMenuDataShell A B sLoc Work R C S η ℓ₀ AH ρ J V₁ V₂ U₁ U₂ {q₁} {q₂}

/-- **The full visited bin data** of one realization (radius `1`, centre `0`): the comparison
`E ≤ C D`, the endpoint problem of the menu pair `e` with its cap and (13.25) near-maximality
(error `δ S`), a unit-speed, Euclidean-continuous constrained competitor geodesic between the
endpoint sets of length in `[ℓ₀S, A_H S]`, and working labels with pairwise disjoint visit
intervals, each with a good witnessing time `t` (`S21GoodTime` at slack `C/2`, `2ρ`-far from both
endpoints, within `64^j/2` of the site), whose sites in the class bin `b` form `V`. It refines
`S21VisitedBinData` (`t21r5c_binData_visited`). -/
def T21R5cBinData (p : Parameters) (D E : ExtMetric (Space p.d)) (g : Distribution p.d)
    (Work : Space p.d → ℤ → Prop) (C η δ ℓ₀ AH ρ : ℝ) (J : Set ℤ)
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : ℕ × ℤ)
    (V : Finset (Space p.d)) : Prop :=
  (∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) ∧
  s21SetDist D (cappedConstraint 0 1)
      (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g))
      (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g)) ≤
    ENNReal.ofReal (AH * s21Unit p 1 0 g) ∧
  ENNReal.ofReal (C * (s21SetDist D (cappedConstraint 0 1)
      (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g))
      (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g))).toReal -
      δ * s21Unit p 1 0 g) ≤
    s21SetDist E (cappedConstraint 0 1)
      (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g))
      (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g)) ∧
  ∃ (L : ℝ) (Qp : ℝ → cappedConstraint (0 : Space p.d) 1),
    ℓ₀ * s21Unit p 1 0 g ≤ L ∧ L ≤ AH * s21Unit p 1 0 g ∧
    (Qp 0 : Space p.d) ∈ s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g) ∧
    (Qp L : Space p.d) ∈ s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g) ∧
    ConstrainedGeodesic D (cappedConstraint 0 1) Qp 0 L ∧
    HasUnitSpeedOn (D.pt ∘ fun t => (Qp t : Space p.d)) (Icc 0 L) ∧
    ContinuousOn (fun t => (Qp t : Space p.d)) (Icc 0 L) ∧
    ∃ F : Finset (ℤ × Space p.d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      (∀ i ∈ F, ∃ t ∈ Icc 0 L,
        S21GoodTime E (cappedConstraint (0 : Space p.d) 1) Qp L C (C / 2) t ∧
        2 * ρ * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp 0 : Space p.d)) ∧
        2 * ρ * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp L : Space p.d)) ∧
        cubicalRadius ((Qp t : Space p.d) - i.2) < (64 : ℝ) ^ i.1 / 2) ∧
      V = (F.filter (fun i => ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
        s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).image Prod.snd

/-- The full bin data refines the visited bin data. -/
theorem t21r5c_binData_visited {p : Parameters} {D E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C η δ ℓ₀ AH ρ : ℝ} {J : Set ℤ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)} {b : ℕ × ℤ}
    {V : Finset (Space p.d)}
    (h : T21R5cBinData p D E g Work C η δ ℓ₀ AH ρ J V₁ V₂ U₁ U₂ e b V) :
    S21VisitedBinData p D E g Work η ℓ₀ AH J V₁ V₂ U₁ U₂ e b V := by
  obtain ⟨-, -, -, L, Qp, h1, h2, h3, h4, h5, h6, -, F, hF1, hF2, -, hV⟩ := h
  exact ⟨L, Qp, h1, h2, h3, h4, h5, h6, F, hF1, hF2, hV⟩

/-- `t21r5_visited_bin_data` on the near-maximal event: the full bin data. -/
theorem t21r5c_visited_bin_data (p : Parameters) (hQ : 0 ≤ Q p) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    {C ε κ lam a ρm η δ ℓ₀ AH θ₀ CB : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : Finset (Fin p.d → ℚ))
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀) (hCB : 0 < CB)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (henv : S21UpperEnv p E g Work C κ lam a ρm J)
    (hgrid : ∀ z j, Work z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    (hcount : ((s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε).card : ℝ) ≤
      CB * (Real.log ε⁻¹) ^ (2 : ℕ))
    (hvmd : T21R5cShellNM D E (fun r z => s21Unit p r z g) Work 1 C (s21Unit p 1 0 g) η δ ℓ₀
      AH ρm J V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ : Set (Fin p.d → ℚ)))
      (HigherDimLFPP.ratPt '' (W₂ : Set (Fin p.d → ℚ)))) :
    ∃ e ∈ W₁ ×ˢ W₂, ∃ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
      ∃ V ⊆ s21BinUniverse p.d b,
        7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g * CB) /
            (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        T21R5cBinData p D E g Work C η δ ℓ₀ AH ρm J V₁ V₂ U₁ U₂ e b V := by
  classical
  obtain ⟨q₁, hq₁, q₂, hq₂, hcmp, hup, hdisp, hshell⟩ := hvmd
  obtain ⟨q₁', hq₁', q₂', hq₂', L, Qp, hL1, hL2, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2, hF3,
    hF4⟩ := hshell
  rw [Set.mem_singleton_iff] at hq₁' hq₂'
  subst hq₁' hq₂'
  obtain ⟨v₁, hv₁, rfl⟩ := hq₁
  obtain ⟨v₂, hv₂, rfl⟩ := hq₂
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε one_pos
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hε1 : ε < 1 := lt_of_le_of_lt hεe (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  obtain ⟨b, hb, hvb, -⟩ := t21r5_class_bin_of_labels p hQ D E g Work J hC hε hεe hκ hlam ha hℓ₀ hAH
    hθ₀ hCE hJ hρm habsorb hlow henv Qp hL1 hL2 hgeo hunit hcont F hF1 hF3 hF4 hWfin
  rw [← s21Bins_eq hε] at hb hvb
  set cls : ℤ × Space p.d → ℕ × ℤ := fun i => (⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
    s21Unit p 1 0 g)⁻¹⌉₊, i.1) with hcls
  set V := (F.filter (fun i => cls i = b)).image Prod.snd with hV
  have hVcard : V.card = (F.filter (fun i => cls i = b)).card :=
    s21_class_sites_card F cls (fun _ => rfl) b
  refine ⟨(v₁, v₂), Finset.mem_product.mpr ⟨hv₁, hv₂⟩, b, hb, V, ?_, ?_,
    ⟨hcmp, hup, hdisp, L, Qp, hL1, hL2, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2, hF4, rfl⟩⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiF, hib⟩ := Finset.mem_filter.mp hi
    have h2 : i.1 = b.2 := by rw [← hib]
    have := hgrid i.2 i.1 (hF1 i hiF).2
    simp only [s21BinUniverse]
    rw [← h2]; exact this
  · have hnb : 0 < (s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε).card :=
      Finset.card_pos.mpr ⟨b, hb⟩
    rw [hVcard]
    exact s21_class_v_bound (by positivity) hS hCB hε hε1 hnb hcount hvb

/-! ### The transfer chain on the near-maximal event (copies of T21-R5's, event changed) -/

open Classical in
/-- `t21r5_transferCountData_assembled` on the near-maximal event (`T21R5cShellNM`), with
the output map `hmap` required only on the full bin data `T21R5cBinData`. -/
theorem t21r5c_transferCountData_assembled (p : Parameters) (hQ : 0 ≤ Q p) (Dc Ec : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C AH pStar κ lam a ρm ℓ₀ θ₀ p₀ η εMax CM Ecost M α H K κ₂ : ℝ} {r k : ℕ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (uf δf Δf : ℝ → ℝ) (Jf : ℝ → Set ℤ)
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
    (hk : 1 ≤ k) (hC : 0 < C) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a) (hℓ₀ : 0 < ℓ₀)
    (hAH : 0 < AH) (hθ₀ : 0 < θ₀) (hη : 0 ≤ η) (hp₀η : p₀ + η ≤ pStar / 4)
    (hεMax : 0 < εMax) (hCM : 0 ≤ CM)
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K) (hκ₂ : 0 ≤ κ₂)
    (hγ : 0 ≤ α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : Ecost < (α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ))
    (hH : (37 : ℝ) ^ p.d ≤ H)
    (hCE : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ec g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc g).toExtMetric (x, y))
    -- this packet's per-scale outputs
    (hmenu : ∀ ε ∈ Ioo 0 εMax, (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost))
    (hT : ∀ ε ∈ Ioo 0 εMax, C / 2 ≤ uf ε ∧ uf ε < C ∧ ∃ B : Set (Distribution p.d),
      (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (Dc g).toExtMetric (Ec g).toExtMetric 0 1 (uf ε) (s21Unit p 1 0 g) AH} ⊆
        B ∪ {g | T21R5cShellNM (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) (Δf ε) ℓ₀ AH ρm (Jf ε)
          V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))})
    (hJ : ∀ ε ∈ Ioo 0 εMax, Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1)
    (hlow : ∀ ε ∈ Ioo 0 εMax, normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧
        ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
      ENNReal.ofReal η)
    (hside : ∀ ε ∈ Ioo 0 εMax, ε ≤ Real.exp (-1) ∧ 3 * ε * lam ≤ ρm ∧
      AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (henv : ∀ ε ∈ Ioo 0 εMax, ∀ g, S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε))
    (hgrid : ∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    -- PR-SV-21-B's SV-21.10–.17 conclusions for these objects
    (hmap : ∀ ε ∈ Ioo 0 εMax, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε → b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε →
      V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
      T21R5cBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) C (δf ε) (Δf ε) ℓ₀ AH ρm
        (Jf ε)
        V₁ V₂ U₁ U₂ e b V →
      ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I))
    (hEv : ∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id))
    (hinv : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔ addFun (id g) (F ε e b Z) ∈ Ev ε e b Z))
    (hF : ∀ ε e b Z, IsCMBounded (F ε e b Z) M)
    (hshift : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dc g).toExtMetric)
      (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set B₀ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) with hB₀def
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.ξ.2.le hQ))
    (mul_nonneg p.ξ.2.le (by positivity))
  obtain ⟨ε₁, CB₀, hε₁, hε₁h, hCB₀, hbinsF⟩ := s21_bins_fields (θ₀ := θ₀) hB₀0 p.d
  set CB := CB₀ + 1 with hCBdef
  have hCB : 0 < CB := by linarith
  set v₀ := 7 * ℓ₀ / (48 * AH) / (2 * CB) with hv₀def
  have hv₀ : 0 < v₀ := by positivity
  obtain ⟨ε₂, hε₂, hε₂1, hv1⟩ := s21_v_le_one hv₀
  obtain ⟨ε₃, hε₃, htwo⟩ := s21_class_bin_two_k hv₀ hθ₀ k (B₀ := B₀)
  set εM := min εMax (min ε₁ (min ε₂ ε₃)) with hεM
  have hεM0 : 0 < εM := lt_min hεMax (lt_min hε₁ (lt_min hε₂ hε₃))
  have hεM1 : εM ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (hε₁h.trans (by norm_num)))
  have hsub : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εMax := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hsub1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hsub2 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₂ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hsub3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the transfer failure sets
  have hT' : ∀ ε : ℝ, ∃ B : Set (Distribution p.d), ε ∈ Ioo 0 εMax →
      (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (Dc g).toExtMetric (Ec g).toExtMetric 0 1 (uf ε) (s21Unit p 1 0 g) AH} ⊆
        B ∪ {g | T21R5cShellNM (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) (Δf ε) ℓ₀ AH ρm (Jf ε)
          V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))} := by
    intro ε
    by_cases hε : ε ∈ Ioo 0 εMax
    · obtain ⟨-, -, B, hB, hW⟩ := hT ε hε
      exact ⟨B, fun _ => ⟨hB, hW⟩⟩
    · exact ⟨∅, fun h => absurd h hε⟩
  choose Bf hBf using hT'
  set Lo : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧
      ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
      s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g}
    with hLo
  set Cm := {g : Distribution p.d | ∀ x y,
      (Ec g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc g).toExtMetric (x, y)} with hCm
  have hCm0 : normLGFLaw p.d Cmᶜ = 0 := ae_iff.mp hCE
  set event : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ e ∈ W₁ ε ×ˢ W₂ ε,
      ∃ b ∈ s21Bins B₀ θ₀ ε, ∃ V ⊆ s21BinUniverse p.d b,
        v₀ / (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        T21R5cBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) C (δf ε) (Δf ε) ℓ₀ AH ρm
        (Jf ε)
          V₁ V₂ U₁ U₂ e b V} with hevent
  set bad : ℝ → Set (Distribution p.d) := fun ε => Bf ε ∪ Lo ε ∪ Cmᶜ with hbad
  refine s21B_transferCountData_of_steps_ae hd2 (normLGFLaw p.d) id hnorm
    (fun g => (Dc g).toExtMetric) (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)
    (fun ε => W₁ ε ×ˢ W₂ ε) (fun ε => s21Bins B₀ θ₀ ε) (fun _ _ b => s21BinUniverse p.d b) Ev F
    (fun _ b => (2 : ℝ)⁻¹ ^ b.1) event bad r k 2 hk (εMax := εM) (v₀ := v₀) (CM := CM) (CB := CB)
    (M := M) (α := α) (H := H) (K := K) (κ₂ := κ₂) (θ₀ := θ₀) (Ecost := Ecost)
    hεM0 hεM1 hv₀ hCM hCB.le hα0 hα1 (le_trans (one_le_pow₀ (by norm_num)) hH) hK hκ₂ hθ₀.le hγ hdecay
    (fun ε hε => hmenu ε (hsub ε hε))
    (fun ε hε => ((hbinsF ε (hsub1 ε hε)).1).trans (by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (fun ε hε => hv1 ε (hsub2 ε hε))
    (fun ε hε b hb => ((hbinsF ε (hsub1 ε hε)).2 b hb).1)
    ?_ ?_ ?_ hEv
    (fun ε hε e he b hb m hm => hinv ε (hsub ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb => le_trans ((hbinsF ε (hsub1 ε hε)).2 b hb).2
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε e he b hb m hm => hshift ε (hsub ε hε) e he b hb m hm)
  · -- htransfer
    intro ε hε
    obtain ⟨hu1, hu2, -⟩ := hT ε (hsub ε hε)
    refine ⟨uf ε, hu1, hu2, fun g hg => ?_⟩
    obtain ⟨-, hW⟩ := hBf ε (hsub ε hε)
    rcases hW hg with hb | hv
    · exact Or.inl (Or.inl (Or.inl hb))
    by_cases hlo : g ∈ Lo ε
    · exact Or.inl (Or.inl (Or.inr hlo))
    by_cases hcm : g ∈ Cm
    swap
    · exact Or.inl (Or.inr hcm)
    right
    obtain ⟨hεe, hρ, habs⟩ := hside ε (hsub ε hε)
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := t21r5c_visited_bin_data p hQ (Dc g).toExtMetric
      (Ec g).toExtMetric g (Work g) (Jf ε) (W₁ ε) (W₂ ε) hC hε.1 hεe hκ hlam ha hℓ₀ hAH hθ₀.le hCB
      hcm (hJ ε (hsub ε hε)) hρ habs hlo (henv ε (hsub ε hε) g) (hgrid g)
      ((hbinsF ε (hsub1 ε hε)).1.trans (by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hv
    refine ⟨e, he, b, hb, V, hVU, ?_, hdata⟩
    have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
    have heq : 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g * CB) = v₀ := by
      rw [hv₀def]; field_simp
    rw [heq] at hvb
    exact hvb
  · -- hbad
    intro ε hε
    have h1 : (normLGFLaw p.d).real (bad ε) ≤
        (normLGFLaw p.d).real (Bf ε) + (normLGFLaw p.d).real (Lo ε) +
          (normLGFLaw p.d).real Cmᶜ :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    have h2 := (hBf ε (hsub ε hε)).1
    have h3 : (normLGFLaw p.d).real (Lo ε) ≤ η :=
      ENNReal.toReal_le_of_le_ofReal hη (hlow ε (hsub ε hε))
    have h4 : (normLGFLaw p.d).real Cmᶜ = 0 := by
      simp only [Measure.real, hCm0, ENNReal.toReal_zero]
    linarith
  · -- hout
    intro ε hε g hg
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := hg
    have h2k : 2 * k ≤ V.card := htwo ε hε.1 (hsub3 ε hε) (s21WinFinset ε) b hb V.card hvb
    obtain ⟨out, hout⟩ := hmap ε (hsub ε hε) g e b V he hb hVU h2k hdata
    exact ⟨e, he, b, hb, V, hVU, hvb, h2k, out, hout⟩

/-- `t21r5_visited_event_shell` with the near-maximal event `T21R5cShellNM` (the endpoint
data's (13.25) and the comparison kept). Original docstring:
(repairs 2–3). As `s21_visited_event_of_inputs_far`, with the working predicate quantified after the
constants, the menus, the threshold and the failure set (none of which depends on it), and with no
modulus or far input: the far scale is the deterministic `ρm = (γ₂ - γ₁)/16`, and the failure set
also contains the event that the canonical metric crosses the middle shell
`{γ₁R + m ≤ ρ ≤ γ₂R - m}` (`m = (γ₂-γ₁)R/4`) in time `< b₄ S` (Lemma 13.2 at the centre `0`). The
mass scale is `min ℓ₀ (2ℓ₁)`, `ℓ₁ = b₄/C`. -/
theorem t21r5c_visited_event_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (S : Ω → ℝ) (hS : ∀ ω, 0 < S ω)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) S)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₁ S
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₂ S
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ℓ₀ ρm K₁ Cm₁ K₂ Cm₂ δ₀ : ℝ, 0 < ℓ₀ ∧ 0 < ρm ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀,
      ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ (u : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ P bad ≤ ENNReal.ofReal ρ ∧
        ∀ (Work : Ω → Space d → ℤ → Prop) (J : Set ℤ),
          {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (S ω) AH} ⊆
          bad ∪ {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm} ∪
            {ω | T21R5cShellNM (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C (S ω) (δ / 16) δ ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ)))} := by
  have hβ₁0 : 0 < β₁ := by linarith
  have hβ₂0 : 0 < β₂ := by linarith
  -- the crossing part first (fixes `a₀`, `ℓ₀` before `δ`)
  obtain ⟨a₀, ℓ₀, ha₀, hℓ₀, hprob⟩ := t21r5_menu_crossing_prob P (fun ω => (D ω).toExtMetric)
    (fun ω => (E ω).toExtMetric) S (fun ω => (hS ω).le) hR hC hβ₁0 hβ₁' hβ₂0 hβ₂ hγ₁ hγ hV₁γ
    hV₂γ hshell hcomp (q := ρ / 12) (by positivity)
  -- the middle shell `{r₁ ≤ ρ ≤ r₂}` and its crossing quantile (repair 2)
  set r₁ := γ₁ * R + (γ₂ * R - γ₁ * R) / 4 with hr₁
  set r₂ := γ₂ * R - (γ₂ * R - γ₁ * R) / 4 with hr₂
  have hγR : γ₁ * R < γ₂ * R := mul_lt_mul_of_pos_right hγ hR
  have hγ₁R : 0 < γ₁ * R := mul_pos hγ₁ hR
  have hr : r₁ < r₂ := by linarith
  obtain ⟨b₄, hb₄, h₄⟩ := hshell (ρ / 4) (by positivity) r₁ r₂ (by linarith) hr
  set ℓ₁ := b₄ / C with hℓ₁
  have hℓ₁0 : 0 < ℓ₁ := by positivity
  set ρm := (γ₂ - γ₁) / 16 with hρm
  have hρm0 : 0 < ρm := by rw [hρm]; linarith
  have hρmR : 2 * ρm * R = (γ₂ * R - γ₁ * R) / 8 := by rw [hρm]; ring
  have hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) + 2 * ρm * R < r₁ := by
    intro x hx; have := hV₁γ x hx; rw [hρmR]; linarith
  have hV₂r : ∀ x ∈ V₂, r₂ + 2 * ρm * R < cubicalRadius (x - 0) := by
    intro x hx; have := hV₂γ x hx; rw [hρmR]; linarith
  have hρR : 0 ≤ ρm * R := by positivity
  have hB (V : Set (Space d)) : ∀ ω x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V C x → cubicalRadius x ≤ 4 * R := by
    rintro ω x ⟨-, L, Q, -, -, t, -, -, rfl⟩
    have h := (Q t).2.2
    rwa [sub_zero] at h
  obtain ⟨K₁, Cm₁, δ₁, hδ₁, -, hmenu₁⟩ := exists_polynomial_contact_menus P
    (fun ω => (E ω).toExtMetric) U₁ S _ (by positivity) (hB V₁) hatt₁ (ζ := ρ / 4) (by positivity)
  obtain ⟨K₂, Cm₂, δ₂, hδ₂, -, hmenu₂⟩ := exists_polynomial_contact_menus P
    (fun ω => (E ω).toExtMetric) U₂ S _ (by positivity) (hB V₂) hatt₂ (ζ := ρ / 4) (by positivity)
  refine ⟨min ℓ₀ (2 * ℓ₁), ρm, K₁, Cm₁, K₂, Cm₂, min (16 * min δ₁ δ₂) (C * ℓ₁ / 320),
    lt_min hℓ₀ (by positivity), hρm0, lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < 16 * min δ₁ δ₂ := hδ.2.trans_le (min_le_left _ _)
  have hδb : δ < C * ℓ₁ / 320 := hδ.2.trans_le (min_le_right _ _)
  have hδm : δ / 16 < min δ₁ δ₂ := by linarith
  obtain ⟨W₁, hW₁, hP₁⟩ := hmenu₁ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_left _ _)⟩
  obtain ⟨W₂, hW₂, hP₂⟩ := hmenu₂ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_right _ _)⟩
  obtain ⟨u, hu1, hu2, hbad, hδu⟩ := s21_menu_threshold (η := δ / 16) (δ := δ) hC hAH ha₀
    (by linarith)
  set Bc := {ω | ¬ S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
    β₁ β₁' β₂ β₂' V₁ V₂}
  set A₁ := {ω | ¬ ∀ x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
    (cappedConstraint 0 R) V₁ C x → ∃ v ∈ W₁, RationalAccess (E ω).toExtMetric U₁ x v (δ / 16 * S ω)}
  set A₂ := {ω | ¬ ∀ x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
    (cappedConstraint 0 R) V₂ C x → ∃ v ∈ W₂, RationalAccess (E ω).toExtMetric U₂ x v (δ / 16 * S ω)}
  set F₄ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ r₁ ∧ r₂ ≤ cubicalRadius (y - 0) ∧
    (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω)} with hF₄
  refine ⟨W₁, W₂, hW₁, hW₂, u, Bc ∪ (A₁ ∪ A₂) ∪ F₄, hu1, hu2, ?_, ?_⟩
  · calc P (Bc ∪ (A₁ ∪ A₂) ∪ F₄) ≤ P Bc + (P A₁ + P A₂) + P F₄ :=
          (measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))) le_rfl)
      _ ≤ ENNReal.ofReal (3 * (ρ / 12)) + (ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4)) +
            ENNReal.ofReal (ρ / 4) :=
          add_le_add (add_le_add hprob (add_le_add hP₁ hP₂)) h₄
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · intro Work J ω hω
    by_cases hb : ω ∈ Bc ∪ (A₁ ∪ A₂) ∪ F₄
    · exact Or.inl (Or.inl hb)
    by_cases hv : T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
        (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm
    swap
    · exact Or.inl (Or.inr hv)
    right
    simp only [mem_union, not_or] at hb
    obtain ⟨⟨hcω, h₁, h₂⟩, h₄ω⟩ := hb
    have hcr : S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
        β₁ β₁' β₂ β₂' V₁ V₂ := by
      by_contra h; exact hcω h
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcr
    have hat₁ := s21_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V₁ U₁ C (δ / 16 * S ω) W₁ (by by_contra h; exact h₁ h)
    have hat₂ := s21_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V₂ U₂ C (δ / 16 * S ω) W₂ (by by_contra h; exact h₂ h)
    have hdata := s21_menu_data_of_cappedWitness (D ω).toExtMetric (E ω).toExtMetric hR hC
      (hS ω) hu2.le hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' (by positivity) hbad hδu hV₁ hV₂ hU₁ hU₂ hc1 hc2 hc3
      hc4 hat₁ hat₂ hω
    have hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
        ENNReal.ofReal (ℓ₁ * S ω) ≤ (D ω).toExtMetric (x, y) := by
      intro x y hx hy
      have hE : ¬ (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω) :=
        fun hlt => h₄ω ⟨x, y, hx, hy, hlt⟩
      calc ENNReal.ofReal (ℓ₁ * S ω) = ENNReal.ofReal (b₄ * S ω / C) := by
            rw [hℓ₁, div_mul_eq_mul_div]
        _ ≤ (D ω).toExtMetric (x, y) := s21_lower_of_comparison hC (not_lt.mp hE) (hc1 x y)
    obtain ⟨q₁, hq₁, q₂, hq₂, hlo, hup, hdisp⟩ := hdata
    exact ⟨q₁, hq₁, q₂, hq₂, hc1, hup, hdisp,
      t21r5_visited_mass_of_menu_endpoint_shell (D ω) (E ω) (fun r z => sLoc r z ω) (Work ω)
      J hC (hS ω) hAH hℓ₀ hδ0.le (by linarith) (min_le_left _ _) (min_le_right _ _) hr hρR
      hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hV₁r hV₂r hcross hc1
      ⟨q₁, Set.mem_singleton q₁, q₂, Set.mem_singleton q₂, hlo, hup, hdisp⟩ hv⟩

/-- `t21r5_transfer_fields_shell` with the near-maximal event `T21R5cShellNM` (error
`δ = ε^b`). Original docstring: (repairs 1–3). As
`s21_transfer_fields` (menu accuracy `ε^b/16`, window `Win(ε,R)`), but the mass scale `ℓ₀`, the
far scale `ρm`, the menus `W₁ ε × W₂ ε` with `≤ CM ε^{-Ecost}` elements and the thresholds
`u ε ∈ [C/2, C)` are produced before, and independently of, the working predicate; for every
working predicate with PR-SV-18's dense working-label input there is then a scale below which
near-maximal capped witnesses lie in the spatial visited menu-data event outside real probability
`p₀`. No modulus or far input. -/
theorem t21r5c_transfer_fields_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (Sfun : ℝ → Ω → ℝ)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH) (hS : ∀ ω, 0 < Sfun R ω)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) (Sfun R))
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₁ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₂ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P (fun ω => (E ω).toExtMetric) sLoc Sfun C (C / 2) κc
      outerRatio AH)
    {p₀ b : ℝ} (hp₀ : 0 < p₀) (hb : 1 ≤ b) :
    ∃ (εMax CM Ecost ℓ₀ ρm : ℝ) (W₁ W₂ : ℝ → Finset (Fin d → ℚ)) (u : ℝ → ℝ),
      0 < εMax ∧ 0 < ℓ₀ ∧ 0 < ρm ∧
      (∀ ε ∈ Ioo 0 εMax,
        (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost) ∧ C / 2 ≤ u ε ∧ u ε < C) ∧
      ∀ (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ), S18DenseWorkingLabelConcentrationInput P Work G →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Ioo 0 ε₁,
          ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard < J.ncard →
          ∃ B : Set Ω, P.real B ≤ p₀ ∧
            {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R (u ε) (Sfun R ω) AH} ⊆
              B ∪
            {ω | T21R5cShellNM (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (ε ^ b / 16) (ε ^ b) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin d → ℚ)))} := by
  obtain ⟨ℓ₀, ρm, K₁, Cm₁, K₂, Cm₂, δ₀, hℓ₀, hρm, hδ₀, hmain⟩ := t21r5c_visited_event_shell P D E
    (Sfun R) hS
    sLoc hR hC hAH hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K
    hU₁ hU₂ hshell hcomp hatt₁ hatt₂ (ρ := p₀ / 4) (by positivity)
  choose! W₁ W₂ hW₁ hW₂ u bad hu1 hu2 hbad hincl using hmain
  set εMax := min (1 / 2) δ₀ with hεMax
  have hεMax0 : 0 < εMax := lt_min (by norm_num) hδ₀
  have hδε : ∀ ε ∈ Ioo 0 εMax, ε ^ b ∈ Ioo 0 δ₀ := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (by norm_num))
    have hεb : ε ^ b ≤ ε := by
      calc ε ^ b ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hb
        _ = ε := Real.rpow_one ε
    exact ⟨Real.rpow_pos_of_pos hε0 _, hεb.trans_lt (hε.2.trans_le (min_le_right _ _))⟩
  refine ⟨εMax, |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂), b * (K₁ + K₂), ℓ₀, ρm, fun ε => W₁ (ε ^ b),
    fun ε => W₂ (ε ^ b), fun ε => u (ε ^ b), hεMax0, hℓ₀, hρm, fun ε hε => ?_, ?_⟩
  · have hε0 : 0 < ε := hε.1
    have hδ := hδε ε hε
    refine ⟨?_, hu1 _ hδ, hu2 _ hδ⟩
    have hc1 := hW₁ _ hδ
    have hc2 := hW₂ _ hδ
    have hpow : ∀ K : ℝ, (ε ^ b / 16) ^ (-K) = 16 ^ K * ε ^ (-(b * K)) := by
      intro K
      rw [Real.div_rpow (Real.rpow_pos_of_pos hε0 _).le (by norm_num), ← Real.rpow_mul hε0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), div_eq_mul_inv, inv_inv, mul_comm]
      ring_nf
    rw [Finset.card_product]
    push_cast
    rw [hpow] at hc1 hc2
    have hb1 : ((W₁ (ε ^ b)).card : ℝ) ≤ |Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁))) :=
      hc1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hb2 : ((W₂ (ε ^ b)).card : ℝ) ≤ |Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂))) :=
      hc2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc ((W₁ (ε ^ b)).card : ℝ) * ((W₂ (ε ^ b)).card : ℝ)
        ≤ (|Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁)))) * (|Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂)))) :=
          mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (by positivity)
      _ = |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂) * ε ^ (-(b * (K₁ + K₂))) := by
          rw [Real.rpow_add (by norm_num), show -(b * (K₁ + K₂)) = -(b * K₁) + -(b * K₂) by ring,
            Real.rpow_add hε0]
          ring
  · intro Work G hdense
    obtain ⟨Cw, aw, Cs, as, haw, has, henv⟩ := t21r5_env_shell_dense P
      (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric) sLoc Sfun Work G hAH hC hκc
      hratio hdense hcan hAH hρm
    set Cw' := max Cw 1 with hCw'
    set Cs' := max Cs 1 with hCs'
    have hCw'0 : 0 < Cw' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hCs'0 : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set N := max 0 (max (4 * Real.log (4 * Cw' / p₀) / aw) (Real.log (4 * Cs' / p₀) / as))
      with hN
    have hN0 : 0 ≤ N := le_max_left _ _
    set η₀ := min (1 / 64) (min (2 * ρm) ((64 : ℝ) ^ (-(N + 1)))) with hη₀
    have hη₀pos : 0 < η₀ :=
      lt_min (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
    refine ⟨min εMax η₀, lt_min hεMax0 hη₀pos, fun ε hε J hJW hJG hJcard => ?_⟩
    have hεM : ε ∈ Ioo 0 εMax := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hδ := hδε ε hεM
    have hη0 : 0 < ε := hε.1
    have hηη₀ : ε < η₀ := hε.2.trans_le (min_le_right _ _)
    have hη64 : ε < 1 / 64 := hηη₀.trans_le (min_le_left _ _)
    have hηρ : ε < 2 * ρm := hηη₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hηN : ε < (64 : ℝ) ^ (-(N + 1)) :=
      hηη₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsmall : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R, (64 : ℝ) ^ j / 2 ≤ ρm * R := by
      intro j hj
      have hup : (64 : ℝ) ^ j ≤ ε * R := hj.2
      have : ε * R ≤ 2 * ρm * R := mul_le_mul_of_nonneg_right hηρ.le hR.le
      linarith
    have hbad' := henv R hR ε hη0 hη64 hsmall J hJW hJG hJcard
    set Bad' := {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
      (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * Sfun R ω) ρm} with hBad'
    have hWlong : N < ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) :=
      scaleWin_long hη0 hη64 hR hηN
    have hJlong : N / 4 < (J.ncard : ℝ) := by linarith
    have hw : Cw * Real.exp (-aw * J.ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cw' / p₀) ≤ aw * J.ncard := by
        have : 4 * Real.log (4 * Cw' / p₀) / aw ≤ N := (le_max_left _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ haw] at this
        nlinarith
      have e2 : Real.exp (-aw * J.ncard) ≤ p₀ / (4 * Cw') := by
        rw [show p₀ / (4 * Cw') = Real.exp (-Real.log (4 * Cw' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cw * Real.exp (-aw * J.ncard) ≤ Cw' * Real.exp (-aw * J.ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cw' * (p₀ / (4 * Cw')) := mul_le_mul_of_nonneg_left e2 hCw'0.le
        _ = p₀ / 4 := by field_simp
    have hs : Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cs' / p₀) ≤ as * (HigherDimLQGMetric.scaleWin ε R).ncard := by
        have : Real.log (4 * Cs' / p₀) / as ≤ N := (le_max_right _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ has] at this
        nlinarith
      have e2 : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / (4 * Cs') := by
        rw [show p₀ / (4 * Cs') = Real.exp (-Real.log (4 * Cs' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)
          ≤ Cs' * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cs' * (p₀ / (4 * Cs')) := mul_le_mul_of_nonneg_left e2 hCs'0.le
        _ = p₀ / 4 := by field_simp
    refine ⟨bad (ε ^ b) ∪ Bad', ?_, fun ω hω => ?_⟩
    · have h1 : P (bad (ε ^ b) ∪ Bad') ≤ ENNReal.ofReal p₀ := by
        calc P (bad (ε ^ b) ∪ Bad') ≤ P (bad (ε ^ b)) + P Bad' := measure_union_le _ _
          _ ≤ ENNReal.ofReal (p₀ / 4) + (ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4)) :=
              add_le_add (hbad _ hδ) (hbad'.trans (add_le_add
                (ENNReal.ofReal_le_ofReal hw) (ENNReal.ofReal_le_ofReal hs)))
          _ ≤ ENNReal.ofReal p₀ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      exact ENNReal.toReal_le_of_le_ofReal hp₀.le h1
    · rcases hincl _ hδ Work J hω with (hb | hv) | hd
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr hd

open Classical in
/-- **`T21R5InputW` with the repaired output-map antecedent** (T21-R5c, finding F1): `hmap`
is required only on `T21R5cBinData` (the visited bin data together with the comparison, the
endpoint problem's cap and (13.25) near-maximality with error `ε^b`, continuity of the
geodesic and each label's good witnessing time), and the core attachment in the eligible-contact
form (`S21GoodContact`, the class the transfer consumes; T21-R5a shows the region form false);
every other field verbatim. Original
docstring: **The body of T21-R5's named hypothesis**, with the working-label field `WL Work G` as a
parameter (canonical rule `Ecan`, competitor `Dcomp`, optimal constant `C`, cap `AH`; no
dependence on `p_*`):

* SV-21.6's geometry (bands `β`, collars `V_i`, buffers `U_i`) and constants (`κ`, `λ`, `a`,
  menu-accuracy exponent `b ≥ 1`);
* §13's inputs used by SV-21.6 for the canonical rule: the shell crossing quantile at the centre
  `0` (`T21R5ShellCrossingAtZero`, Lemma 13.2 / §13 consequence 4) and the local core attachment
  in each buffer (`S18LocalCoreAttachmentInput`, Prop. 11.2 / Lemma 12.9 / Lemma 13.13 /
  Prop. 3.3);
* for every `ℓ₀, ρm > 0`, menu exponent `Ecost` and menus `W₁, W₂` (produced by the proved part
  `t21r5_transfer_fields_shell`): a grid-supported working predicate `Work` with the
  working-label field `WL Work G` (in `T21R5Input` PR-SV-18's dense Lemma 2.9 input; SV-21.9,
  Lemma 13.26's working events refined by the upper-range environment at scale `ρm`,
  `s21_upperEnv_of_refined`), admissible level sets `Jf ε ⊆ G` of density `> 1/4`, and
  SV-21.10–.17's step conclusions for these objects, exactly the hypotheses `hmap` (output map on
  the visited bin data), `hEv`, `hinv`, `hF`, `hshift` of `s21_transferCountData_assembled`, with
  `k`, `r` chosen after `Ecost` (`Ecost < γ r`). -/
def T21R5cInputW (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ)
    (WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    (∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- SV-21.6: §13's inputs for the canonical rule
    T21R5ShellCrossingAtZero (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p 1 0) ∧
    S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁
      (s21Unit p 1 0) (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
        (cappedConstraint 0 1) V₁ C x) ∧
    S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂
      (s21Unit p 1 0) (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
        (cappedConstraint 0 1) V₂ C x) ∧
    -- SV-21.9's working labels and SV-21.10–.17, once `ℓ₀`, `ρm`, `Ecost` and the menus are fixed
    ∀ (ℓ₀ ρm Ecost : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ WL Work G ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ε ∈ Ioo 0 εS, ∀ g,
          S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)) ∧
        ∃ (r k : ℕ)
          (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
          (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
          (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
          0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
            2 * (p.d : ℝ) * (1 - α) ∧
          Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
            2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
          -- SV-21.10–.13: the output map on the visited bin data
          (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
            e ∈ W₁ ε ×ˢ W₂ ε →
            b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
            V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
            T21R5cBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
              (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm (Jf ε) V₁ V₂ U₁ U₂ e b V →
            ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
              out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) ∧
          -- SV-21.17: null-measurability of the output events
          (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
          -- SV-21.17: invariance of the output events under the pinning constant
          (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
            ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
            ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
            ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
              (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
                addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
          -- SV-21.17: Cameron–Martin bound of the counting shifts
          (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
          -- SV-21.14–.16: the shifted count
          (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
            ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
            ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
            ((((s21BinUniverse p.d b).powersetCard m).filter
                (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
              K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

open Classical in
/-- **The step part of `T21R5cInputW`** (SV-21.10–.17 in T21-R5c's repaired form): for the
constants `κ, λ, b` of the geometry part, the outputs `ℓ₀, ρm, Ecost, W₁, W₂` of the proved
transfer and the working objects `Work, Jf, εS`, there are `r ≤ k`, output events `Ev`, counting
shifts `F` and constants with the output map on the full bin data `T21R5cBinData`, null-measurable
events, a.s. pinning invariance, Cameron–Martin bounds and the shifted count (13.31). -/
def T21R5cSteps (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm Ecost : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) : Prop :=
  ∃ (r k : ℕ)
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
    (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
    0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
      2 * (p.d : ℝ) * (1 - α) ∧
    Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
      2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
    -- SV-21.10–.13: the output map on the visited bin data
    (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε →
      b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
      V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
      T21R5cBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
        (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm (Jf ε) V₁ V₂ U₁ U₂ e b V →
      ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) ∧
    -- SV-21.17: null-measurability of the output events
    (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
    -- SV-21.17: invariance of the output events under the pinning constant
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
      ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
          addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
    -- SV-21.17: Cameron–Martin bound of the counting shifts
    (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
    -- SV-21.14–.16: the shifted count
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

open Classical in
/-- **`T21R5cInputW` from its parts**: the geometry, §13's canonical inputs, and, for every
output of the transfer, working objects with the working-label field and the step part
`T21R5cSteps` (definitional). -/
theorem t21r5c_inputW_of_steps {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    {WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop}
    (h : ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ),
        1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
        (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
          x ∈ V₁) ∧
        (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
          x ∈ V₂) ∧
        (∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
        (∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
        IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
        V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
        U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
        1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
        -- SV-21.6: §13's inputs for the canonical rule
        T21R5ShellCrossingAtZero (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
          (s21Unit p 1 0) ∧
        S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁
          (s21Unit p 1 0) (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
            (cappedConstraint 0 1) V₁ C x) ∧
        S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂
          (s21Unit p 1 0) (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
            (cappedConstraint 0 1) V₂ C x) ∧
        -- SV-21.9's working labels and SV-21.10–.17
        ∀ (ℓ₀ ρm Ecost : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
          ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
            0 < εS ∧ WL Work G ∧
            (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
              (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
            (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
              (gridPoint ((64 : ℝ) ^ j / 4))) ∧
            (∀ ε ∈ Ioo 0 εS, ∀ g,
              S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)) ∧
        T21R5cSteps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS) :
    T21R5cInputW p Ecan Dcomp C AH WL := h

/-- **T21-R5c's repaired hypothesis**: `T21R5cInputW` with PR-SV-18's dense Lemma 2.9 input
`S18DenseWorkingLabelConcentrationInput` as the working-label field (as `T21R5Input`). -/
def T21R5cInput (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  T21R5cInputW p Ecan Dcomp C AH (S18DenseWorkingLabelConcentrationInput (normLGFLaw p.d))

/-- The repaired body is implied by T21-R5's: `hmap` is weakened through
`t21r5c_binData_visited`, the region attachment gives the eligible-contact one
(`s21_attachment_of_region`), every other field is passed verbatim. -/
theorem t21r5c_inputW_of {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    {WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop}
    (h : T21R5InputW p Ecan Dcomp C AH WL) : T21R5cInputW p Ecan Dcomp C AH WL := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hshell, hatt₁, hatt₂, hsteps⟩ := h
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hshell,
    s21_attachment_of_region _ (fun g => (Dcomp g).toExtMetric) _ _ V₁ U₁ C _ hatt₁,
    s21_attachment_of_region _ (fun g => (Dcomp g).toExtMetric) _ _ V₂ U₂ C _ hatt₂,
    fun ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm => ?_⟩
  obtain ⟨Work, G, Jf, εS, hεS, hW, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  exact ⟨Work, G, Jf, εS, hεS, hW, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay,
    fun ε hε g e b V he hb hV h2k hd =>
      hmap ε hε g e b V he hb hV h2k (t21r5c_binData_visited hd),
    hEv, hinv, hF, hshift⟩

/-- `T21R5Input` gives the repaired `T21R5cInput`. -/
theorem t21r5c_input_of_input {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5Input p Ecan Dcomp C AH) : T21R5cInput p Ecan Dcomp C AH :=
  t21r5c_inputW_of h

/-! ### The target from the repaired hypothesis -/

/-- **T21-R5c: `t21r5_transferCountData` from the repaired hypothesis `T21R5cInput`.**
Original docstring:
**T21-R5: `S21TransferCountData` in IF-15's consumer form**, for every `p_* > 0`, from the
comparison `E ≤ C D`, SV-21.3's canonical density (`hcan`, produced from IF-15's sublevel data
by `s21_canonicalDensity_actual_annularMetric`) and the named hypothesis `T21R5Input`. -/
theorem t21r5c_transferCountData (p : Parameters) (hQ : 0 ≤ Q p) (Ecan Dcomp : Rule p)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5cInput p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hshell, hatt₁, hatt₂, hsteps⟩ := hin
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF, hTW⟩ := t21r5c_transfer_fields_shell
    (normLGFLaw p.d) Dcomp Ecan (fun R g => s21Unit p R 0 g) (s21Unit p) one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    hatt₁ hatt₂
    hκc (by norm_num : (1 : ℝ) < 64) hcan (p₀ := pStar / 8) (by positivity) hbexp
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  obtain ⟨ε₄, hε₄, hTJ⟩ := hTW Work G hdense
  obtain ⟨ε₂, hε₂, hlowS⟩ := s21_unit_lower_range_small_B p (B := 5) (by norm_num) (pStar / 8)
    (by positivity)
  obtain ⟨ε₃, hε₃, hsideS⟩ := s21_bin_constants_small hC hκ hlam ha hρm hAH
  set εM := min ε₁ (min ε₄ (min εS (min ε₂ (min ε₃ (1 / 64))))) with hεM
  have hεM0 : 0 < εM :=
    lt_min hε₁ (lt_min hε₄ (lt_min hεS (lt_min hε₂ (lt_min hε₃ (by norm_num)))))
  have h1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h4 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₄ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hS' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εS := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have h2 : ∀ ε ∈ Ioo 0 εM, ε < ε₂ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h64 : ∀ ε ∈ Ioo 0 εM, ε < 1 / 64 := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hq0 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have hq1 : κ / (C - C / 2 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ₀ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
    have := Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)
    have := Real.log_pos hlam
    positivity
  exact t21r5c_transferCountData_assembled p hQ Dcomp Ecan Work W₁ W₂ uf (fun ε => ε ^ bexp / 16)
    (fun ε => ε ^ bexp)
    Jf Ev F (CM := max CM 0)
    hk hC hκ hlam ha hℓ₀ hAH hθ₀ (by positivity : (0 : ℝ) ≤ pStar / 8)
    (by linarith : pStar / 8 + pStar / 8 ≤ pStar / 4) hεM0 (le_max_right _ _) hα0 hα1 hK hκ₂
    hγ' hdecay hH hcomp
    (fun ε hε => ((hTF ε (h1 ε hε)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε => by
      obtain ⟨-, hu1, hu2⟩ := hTF ε (h1 ε hε)
      obtain ⟨hJW, hJG, hJd⟩ := hJf ε hε.1 (h64 ε hε)
      exact ⟨hu1, hu2, hTJ ε (h4 ε hε) (Jf ε) hJW hJG hJd⟩)
    (fun ε hε => (hJf ε hε.1 (h64 ε hε)).1)
    (fun ε hε => hlowS ε hε.1 (h2 ε hε))
    (fun ε hε => hsideS ε hε.1 (h3 ε hε))
    (fun ε hε g => henv ε (hS' ε hε) g) hgrid
    (fun ε hε g e b V he hb hV h2k hd => hmap ε (hS' ε hε) g e b V he hb hV h2k hd) hEv
    (fun ε hε e he b hb m hm => hinv ε (hS' ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb m hm => hshift ε (hS' ε hε) e he b hb m hm)

/-! ### Evidence for finding F1: the step conjuncts suppress their own antecedent event -/

open Classical in
/-- **What the step conjuncts say, whatever the antecedent of `hmap`.** If the output map `hmap`
holds on the fields satisfying a predicate `Ant ε g e b V` (with `2k ≤ |V|`), and the output
events satisfy `hEv`, `hinv`, `hF`, `hshift` in `T21R5Input`'s form, with menus of polynomial size
and `Ecost < γ r`, then the `Ant`-visited event
`{g | ∃ e b V, v₀ (log ε⁻¹)⁻² ≤ |V| 2^{-n} ∧ Ant ε g e b V}` has probability `< p₀` at arbitrarily
small scales, for every `p₀ > 0` (Gaussian change of measure, PR-SV-21-B's
`s21B_outputMoment_of_shifted_counts_ae`, and the counting contradiction
`s21_suppression_contradiction`). With `Ant = S21VisitedBinData` (the antecedent of
`T21R5Input`) this is the suppression of the visited event **without** the near-maximality
(13.25), which Proposition 13.31's proof never asserts (it suppresses only the near-maximal
visited event, `Ant = T21R5cBinData`). -/
theorem t21r5c_steps_suppress (p : Parameters) (hQ : 0 ≤ Q p) {θ₀ Ecost CM εS v₀ : ℝ}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (Ant : ℝ → Distribution p.d → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ →
      Finset (Space p.d) → Prop)
    {r k : ℕ}
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
    {M α H K κ₂ : ℝ} (hθ₀ : 0 < θ₀) (hεS : 0 < εS) (hv₀ : 0 < v₀) (hCM : 0 ≤ CM)
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K) (hκ₂ : 0 ≤ κ₂)
    (hH : (37 : ℝ) ^ p.d ≤ H)
    (hγ : 0 ≤ α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : Ecost < (α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ))
    (hmenu : ∀ ε ∈ Ioo 0 εS, (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost))
    (hmap : ∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε → b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε →
      V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card → Ant ε g e b V →
      ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I))
    (hEv : ∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id))
    (hinv : ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔ addFun (id g) (F ε e b Z) ∈ Ev ε e b Z))
    (hF : ∀ ε e b Z, IsCMBounded (F ε e b Z) M)
    (hshift : ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    ∀ p₀ : ℝ, 0 < p₀ → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε ∈ Ioo 0 ε₀,
      (normLGFLaw p.d).real {g | ∃ e ∈ W₁ ε ×ˢ W₂ ε,
        ∃ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
        ∃ V ⊆ s21BinUniverse p.d b,
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧ Ant ε g e b V} < p₀ := by
  classical
  intro p₀ hp₀ ε₀ hε₀
  by_contra hcon
  push Not at hcon
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set B₀ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) with hB₀def
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.ξ.2.le hQ))
    (mul_nonneg p.ξ.2.le (by positivity))
  obtain ⟨ε₁, CB₀, hε₁, hε₁h, hCB₀, hbinsF⟩ := s21_bins_fields (θ₀ := θ₀) hB₀0 p.d
  obtain ⟨ε₂, hε₂, hε₂1, hv1⟩ := s21_v_le_one hv₀
  obtain ⟨ε₃, hε₃, htwo⟩ := s21_class_bin_two_k hv₀ hθ₀ k (B₀ := B₀)
  set εM := min (ε₀ / 2) (min εS (min ε₁ (min ε₂ ε₃))) with hεM
  have hεM0 : 0 < εM :=
    lt_min (by positivity) (lt_min hεS (lt_min hε₁ (lt_min hε₂ hε₃)))
  have hεMε₀ : εM < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hsubS : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εS := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hsub1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hsub2 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₂ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hsub3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  set event : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ e ∈ W₁ ε ×ˢ W₂ ε,
      ∃ b ∈ s21Bins B₀ θ₀ ε, ∃ V ⊆ s21BinUniverse p.d b,
        v₀ / (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧ Ant ε g e b V} with hevent
  have hH1 : 1 ≤ H := le_trans (one_le_pow₀ (by norm_num)) hH
  refine s21_suppression_contradiction (normLGFLaw p.d) (fun c => event (εM * (2 - c)))
    (C := 2) hp₀ ?_ (fun ε => W₁ ε ×ˢ W₂ ε) (fun ε => s21Bins B₀ θ₀ ε) event (fun _ => ∅)
    (fun ε e b m g => s21BOutputCount (s21BinUniverse p.d b) (Ev ε e b) m (id g))
    (fun _ b => (2 : ℝ)⁻¹ ^ b.1) r k 2 (εMax := εM) (v₀ := v₀) (CM := CM) (CB := CB₀)
    (Ecost := Ecost) (cCount := ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹)
    (Cmoment := Real.exp (α / (2 * (1 - α)) * M ^ 2) * H ^ ((k : ℝ) * (1 - α)) * K ^ α)
    hεM0 hγ hv₀ (by positivity) hCM hCB₀
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg hK _)) hdecay
    (fun ε hε => hmenu ε (hsubS ε hε))
    (fun ε hε => ((hbinsF ε (hsub1 ε hε)).1))
    (fun ε hε b hb => (((hbinsF ε (hsub1 ε hε)).2 b hb).1).1.le)
    (fun ε _ e _ b _ m _ g => s21BOutputCount_nonneg _ _ _ _) ?_ ?_ ?_ ?_
  · -- the uniform lower bound, from the contradiction hypothesis
    intro c hc1 hc2
    have hpos : εM * (2 - c) ∈ Ioo 0 ε₀ := by
      refine ⟨mul_pos hεM0 (by linarith), ?_⟩
      have : εM * (2 - c) ≤ εM := by nlinarith
      exact this.trans_lt hεMε₀
    exact ENNReal.ofReal_le_of_le_toReal (hcon _ hpos)
  · -- the transfer: `W (2 - ε/εM) = event ε`
    intro ε hε
    refine ⟨2 - ε / εM, ?_, ?_, fun g hg => Or.inr ?_⟩
    · have : ε / εM ≤ 1 := (div_le_one hεM0).mpr hε.2.le
      linarith
    · have : 0 < ε / εM := div_pos hε.1 hεM0
      linarith
    · have heq : εM * (2 - (2 - ε / εM)) = ε := by field_simp; ring
      change g ∈ event (εM * (2 - (2 - ε / εM))) at hg
      rwa [heq] at hg
  · intro ε _
    simp only [measureReal_empty]
    positivity
  · -- the lower count on the event
    intro ε hε
    have hε1 : ε < 1 := (hsub2 ε hε).2.trans_le hε₂1
    have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε.1).mpr hε1)
    have hv : 0 < v₀ / (Real.log ε⁻¹) ^ 2 := div_pos hv₀ (pow_pos hlog 2)
    refine s21B_weightedOutputCount_of_outputs (event ε) (W₁ ε ×ˢ W₂ ε) (s21Bins B₀ θ₀ ε)
      (fun _ b => s21BinUniverse p.d b) (Ev ε) id (fun b => (2 : ℝ)⁻¹ ^ b.1) k r hk hv
      (hv1 ε (hsub2 ε hε)) (fun b hb => (((hbinsF ε (hsub1 ε hε)).2 b hb).1).1.le) ?_
    intro g hg
    obtain ⟨e, he, b, hb, V, hVU, hvb, hant⟩ := hg
    have h2k : 2 * k ≤ V.card := htwo ε hε.1 (hsub3 ε hε) (s21WinFinset ε) b hb V.card hvb
    obtain ⟨out, hout⟩ := hmap ε (hsubS ε hε) g e b V he hb hVU h2k hant
    exact ⟨e, he, b, hb, V, hVU, hvb, h2k, out, hout⟩
  · -- the Gaussian moment bound
    intro ε hε
    exact s21B_outputMoment_of_shifted_counts_ae hd2 (normLGFLaw p.d) id hnorm
      (W₁ ε ×ˢ W₂ ε) (s21Bins B₀ θ₀ ε) (fun _ b => s21BinUniverse p.d b) (Ev ε) (hEv ε) (F ε)
      (fun b => (2 : ℝ)⁻¹ ^ b.1) r k (hinv ε (hsubS ε hε)) (hF ε) hα0 hα1 hH1 hK hε.1 hκ₂
      hθ₀.le (fun b hb => ((hbinsF ε (hsub1 ε hε)).2 b hb).1)
      (fun e he b hb => le_trans ((hbinsF ε (hsub1 ε hε)).2 b hb).2
        (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hε.1.le _)))
      (hshift ε (hsubS ε hε))

/-! ### Satisfiability of the new bundle (rulings Q26/Q29) -/

open Classical in
/-- **`T21R5cSteps` is not refuted by a one-line case**: when the occupation exponent
`θ₀ = log((κ/(C/2+κ))⁻¹)/(4 log λ)` exceeds `2d`, it holds for every working object, with the
trivial output events (`Ev = univ`, `F = 0`, `out I = I`): a bin universe has at most
`37^d ε^{-2d}` labels and `q ≤ ε^{θ₀}`, so the shifted bound `K q^{-(m - ⌈κ₂ m⌉)}` exceeds the
number of all `m`-subsets for `κ₂ = (θ₀ - 2d)/(2θ₀)` and `m ≥ 2θ₀/(θ₀ - 2d)`. (In this regime the
visited event is empty for small `ε`; SV-21.10–.17's content is the regime `θ₀ ≤ 2d`.) -/
theorem t21r5c_steps_of_large_exponent (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) (hεS : εS ≤ 1)
    (hθ : 2 * (p.d : ℝ) < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) :
    T21R5cSteps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS := by
  set θ₀ := Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 with hθ₀
  set dd : ℝ := (p.d : ℝ) with hdd
  have hdd0 : 0 ≤ dd := Nat.cast_nonneg _
  have hθpos : 0 < θ₀ := by linarith
  have hgap : 0 < θ₀ - 2 * dd := by linarith
  set κ₂ := (θ₀ - 2 * dd) / (2 * θ₀) with hκ₂
  have hκ₂0 : 0 < κ₂ := div_pos hgap (by linarith)
  have hκ₂θ : κ₂ * θ₀ = (θ₀ - 2 * dd) / 2 := by rw [hκ₂]; field_simp
  have hden : 0 < κ₂ * θ₀ + 2 * dd := by rw [hκ₂θ]; linarith
  have hfrac : 2 * dd / (κ₂ * θ₀ + 2 * dd) < 1 := (div_lt_one hden).mpr (by rw [hκ₂θ]; linarith)
  have hfrac0 : 0 ≤ 2 * dd / (κ₂ * θ₀ + 2 * dd) := div_nonneg (by positivity) hden.le
  set α := (1 + 2 * dd / (κ₂ * θ₀ + 2 * dd)) / 2 with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  have hα1 : α < 1 := by rw [hα]; linarith
  have hγpos : 0 < α * κ₂ * θ₀ - 2 * dd * (1 - α) := by
    have h1 : 2 * dd / (κ₂ * θ₀ + 2 * dd) < α := by rw [hα]; linarith
    have h2 := (div_lt_iff₀ hden).mp h1
    have h3 : α * κ₂ * θ₀ - 2 * dd * (1 - α) = α * (κ₂ * θ₀ + 2 * dd) - 2 * dd := by ring
    rw [h3]; linarith
  set γ := α * κ₂ * θ₀ - 2 * dd * (1 - α) with hγ
  set r : ℕ := max ⌈2 * θ₀ / (θ₀ - 2 * dd)⌉₊ (⌈Ecost / γ⌉₊ + 1) with hr
  have hr1 : (⌈Ecost / γ⌉₊ : ℝ) + 1 ≤ r := by
    rw [hr]; exact_mod_cast le_max_right _ _
  have hr2 : 2 * θ₀ / (θ₀ - 2 * dd) ≤ r := by
    rw [hr]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hk : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith [(Nat.cast_nonneg ⌈Ecost / γ⌉₊ : (0 : ℝ) ≤ _)]
    exact_mod_cast this
  have hdecay : Ecost < γ * (r : ℝ) := by
    have : Ecost / γ < r := (Nat.le_ceil _).trans_lt (by linarith)
    rwa [div_lt_iff₀ hγpos, mul_comm] at this
  refine ⟨r, r, fun _ _ _ _ => Set.univ, fun _ _ _ _ => 0, 0, α, (37 : ℝ) ^ p.d,
    ((37 : ℝ) ^ p.d) ^ r, κ₂, hk, hα0, hα1, by positivity, hκ₂0.le, le_rfl, hγpos.le, hdecay,
    ?_, fun _ _ _ _ => nullMeasurableSet_univ, ?_, ?_, ?_⟩
  · -- the output map: `out I = I`
    intro ε _ g e b V _ _ _ _ _
    exact ⟨id, fun I hI => ⟨subset_rfl, (Finset.mem_powersetCard.mp hI).2.ge, trivial⟩⟩
  · -- pinning invariance of `univ`
    intro ε _ e _ b _ m _
    exact Filter.Eventually.of_forall fun g Z _ => ⟨fun _ => trivial, fun _ => trivial⟩
  · -- `F = 0` is Cameron–Martin bounded by `0`
    intro ε e b Z φ
    simp
  · -- the shifted count: all `m`-subsets
    intro ε hε e _ b hb m hm
    refine Filter.Eventually.of_forall fun g => ?_
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans_le hεS
    have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε0 one_pos
    rw [s21Bins_eq hε0] at hb
    obtain ⟨⟨hq0, -, hqε⟩, hU⟩ := s21_class_bin_fields hε0 hε1 hWfin b hb
    have hU' : ((s21BinUniverse p.d b).card : ℝ) ≤ 37 ^ p.d * ε ^ (-2 * dd) := hU
    obtain ⟨hrm, hmr⟩ := Finset.mem_Icc.mp hm
    have hmR : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have hm2 : 2 * θ₀ ≤ (θ₀ - 2 * dd) * m := by
      have := hr2.trans hmR
      rw [div_le_iff₀ hgap] at this
      linarith
    have hc : (⌈κ₂ * m⌉₊ : ℝ) < κ₂ * m + 1 := Nat.ceil_lt_add_one (by positivity)
    have e1 : θ₀ * (κ₂ * m + 1) = (θ₀ - 2 * dd) / 2 * m + θ₀ := by
      rw [show θ₀ * (κ₂ * m + 1) = κ₂ * θ₀ * m + θ₀ by ring, hκ₂θ]
    have e2 : θ₀ * ⌈κ₂ * m⌉₊ < (θ₀ - 2 * dd) / 2 * m + θ₀ :=
      e1 ▸ mul_lt_mul_of_pos_left hc hθpos
    have hkey : 2 * dd * m ≤ θ₀ * ((m : ℝ) - ⌈κ₂ * m⌉₊) := by nlinarith
    have hexp : -((m : ℝ) - ⌈κ₂ * m⌉₊) ≤ 0 := by
      have : 0 ≤ θ₀ * ((m : ℝ) - ⌈κ₂ * m⌉₊) := le_trans (by positivity) hkey
      have := (mul_nonneg_iff_of_pos_left hθpos).mp this
      linarith
    have hpow : (ε ^ (-2 * dd)) ^ m = ε ^ (-(2 * dd * m)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; ring_nf
    have h1 : ε ^ (-(2 * dd * m)) ≤ ε ^ (θ₀ * (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by nlinarith)
    have h2 : ε ^ (θ₀ * (-((m : ℝ) - ⌈κ₂ * m⌉₊))) = (ε ^ θ₀) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)) :=
      Real.rpow_mul hε0.le _ _
    have h3 : (ε ^ θ₀) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)) ≤
        ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)) :=
      Real.rpow_le_rpow_of_nonpos hq0 hqε hexp
    have h37 : ((37 : ℝ) ^ p.d) ^ m ≤ ((37 : ℝ) ^ p.d) ^ r :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hmr
    refine le_trans (b := (((s21BinUniverse p.d b).powersetCard m).card : ℝ))
      (by exact_mod_cast Finset.card_filter_le _ _) ?_
    calc (((s21BinUniverse p.d b).powersetCard m).card : ℝ)
        ≤ (37 ^ p.d * ε ^ (-2 * dd)) ^ m := s21B_powersetCard_card_le _ m hU'
      _ = ((37 : ℝ) ^ p.d) ^ m * ε ^ (-(2 * dd * m)) := by rw [mul_pow, hpow]
      _ ≤ ((37 : ℝ) ^ p.d) ^ r * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)) :=
          mul_le_mul h37 (h1.trans (h2 ▸ h3)) (by positivity) (by positivity)

section T21R5cField

open S19 LQGMetric.MetricGeometry

/-! ### `T21R5cSteps` from PR-SV-21-B's field-level output data (colour classes) -/

/-- **PR-SV-21-B's field-level output data** of one endpoint-menu pair and bin: the competitor
`Dm G`, the canonical metric `Em G`, the discounted competitors `Dz Z G = D_{G - f_Z}`, the
constraint set `K`, the endpoint sets, the macro unit `Sf`, the local units `sf`, the discount
exponent `ξ`, the gain `gain`, the error `δ`, the label profiles `f` with regions `R`, the counting
shifts `Fz`, a spatial colouring `col` of the sites and an exceptional set `N` (the fields where
the almost-sure inputs fail; the step part's events are `N ∪ event`). -/
structure T21R5cFieldData (d : ℕ) where
  Dm : DistRd d → ExtMetric (Space d)
  Em : DistRd d → ExtMetric (Space d)
  Dz : Finset (Space d) → DistRd d → ExtMetric (Space d)
  K : Set (Space d)
  K₁f : DistRd d → Set (Space d)
  K₂f : DistRd d → Set (Space d)
  Sf : DistRd d → ℝ
  sf : Space d → DistRd d → ℝ
  ξ : ℝ
  gain : ℝ
  δ : ℝ
  f : Space d → Space d → ℝ
  R : Space d → Set (Space d)
  Fz : Finset (Space d) → C(Space d, ℝ)
  col : Space d → ℕ
  N : Set (DistRd d)

/-- The coloured output event: `Z` is monochromatic and the field lies in PR-SV-21-B's output
event `s21BOutputEvent` (whose first conjunct is the near-maximality (13.38)). -/
def T21R5cFieldData.event {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr : ℝ)
    (Z : Finset (Space d)) : Set (DistRd d) :=
  {G | (∃ c, ∀ x ∈ Z, X.col x = c) ∧
    G ∈ s21BOutputEvent X.Dm X.Em X.Dz X.K X.K₁f X.K₂f X.Sf X.sf X.ξ C c₁ b₀ X.gain q X.δ κ cR
      qR Hr X.f X.R Z}

/-- The step part's output events: the exceptional set together with the coloured output event. -/
def T21R5cFieldData.eventN {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr : ℝ)
    (Z : Finset (Space d)) : Set (DistRd d) :=
  X.N ∪ X.event C c₁ b₀ q κ cR qR Hr Z

open Classical in
/-- **SV-21.14 and the visited count at one field `h`** on the universe `U` (the field-level
hypotheses of `s21B_shifted_count_field`, needed only for monochromatic label sets `Z`):
continuity, the comparison, `E_{h+f_Z} = E_h·exp(ξ f_Z)`, and for monochromatic `Z ⊆ U` the
identities `D_{(h+f_Z) - f_Z} = D_h`, unchanged endpoint sets, macro unit and the units of the
labels of `Z`; positivity of the units (which may be capped at `2qS`); and, if some nonempty
`Z ⊆ U` has `h + f_Z` in its coloured output event, a `D_h`-geodesic between the endpoint sets
visiting at most `A_V/q` labels of `U`. -/
def T21R5cShiftAt {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr AV : ℝ)
    (U : Finset (Space d)) (h : DistRd d) : Prop :=
  Continuous (X.Em h).val ∧
  (∀ x y, X.Em h (x, y) ≤ ENNReal.ofReal C * X.Dm h (x, y)) ∧
  (∀ i, Continuous (S20.discount X.ξ (X.f i) ∘ (X.Em h).val)) ∧
  (∃ hwZ : ∀ Z, Continuous (s21BShiftWeight X.ξ X.f Z ∘ (X.Em h).val),
    ∀ Z, X.Em (addFun h (X.Fz Z)) =
      (X.Em h).weighted (s21BShiftWeight X.ξ X.f Z) (hwZ Z) (fun _ => Real.exp_pos _)) ∧
  (∀ Z ⊆ U, (∃ c, ∀ x ∈ Z, X.col x = c) →
    X.Dz Z (addFun h (X.Fz Z)) = X.Dm h ∧ X.K₁f (addFun h (X.Fz Z)) = X.K₁f h ∧
    X.K₂f (addFun h (X.Fz Z)) = X.K₂f h ∧ X.Sf (addFun h (X.Fz Z)) = X.Sf h ∧
    ∀ j ∈ Z, X.sf j (addFun h (X.Fz Z)) = X.sf j h) ∧
  0 < X.Sf h ∧ (∀ j ∈ U, 0 < X.sf j h) ∧ (∀ j ∈ U, X.sf j h ≤ 2 * q * X.Sf h) ∧
  ((∃ Z ⊆ U, Z.Nonempty ∧ addFun h (X.Fz Z) ∈ X.event C c₁ b₀ q κ cR qR Hr Z) →
  ∃ O : OriginalPath (X.Dm h),
    O.duration = (s21SetDist (X.Dm h) X.K (X.K₁f h) (X.K₂f h)).toReal ∧ 0 < O.duration ∧
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) ∧ O.curve 0 ∈ X.K₁f h ∧
    O.curve O.duration ∈ X.K₂f h ∧
    ((U.filter fun i => ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)).card : ℝ) ≤ AV / q)

open Classical in
/-- **`T21R5cShiftAt` without the clauses the rules supply**: no comparison, no Weyl identity
of `E`, no invariance or positivity of the macro unit, no identity `D_{(h+f_Z)-f_Z} = D_h`, no
continuity of the discounts, no invariance, positivity or cap of the local units (these
follow from `E ≤ C D`, the Weyl clause of a strong `Ecan`, convergence of the unit-sphere
averages, shifts of zero unit-sphere mean, `D_z := Dcomp(· - f_Z)` and local units
`s_j = min(s21Unit p (rad j) j, 2qS)` on whose spheres the monochromatic shifts have zero mean;
`t21r5c_shiftAt_of_rest`). -/
def T21R5cShiftRest {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr AV : ℝ)
    (U : Finset (Space d)) (h : DistRd d) : Prop :=
  Continuous (X.Em h).val ∧
  (∀ Z ⊆ U, (∃ c, ∀ x ∈ Z, X.col x = c) →
    X.K₁f (addFun h (X.Fz Z)) = X.K₁f h ∧ X.K₂f (addFun h (X.Fz Z)) = X.K₂f h) ∧
  ((∃ Z ⊆ U, Z.Nonempty ∧ addFun h (X.Fz Z) ∈ X.event C c₁ b₀ q κ cR qR Hr Z) →
  ∃ O : OriginalPath (X.Dm h),
    O.duration = (s21SetDist (X.Dm h) X.K (X.K₁f h) (X.K₂f h)).toReal ∧ 0 < O.duration ∧
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) ∧ O.curve 0 ∈ X.K₁f h ∧
    O.curve O.duration ∈ X.K₂f h ∧
    ((U.filter fun i => ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)).card : ℝ) ≤ AV / q)

/-- **SV-21.14's rule-level clauses**: with the data tied to the rules (`D = Dcomp`,
`E = Ecan`, `D_z = Dcomp(· - f_Z)`, `S = s21Unit p 1 0`, capped local units
`s_j = min(s21Unit p (rad j) j, 2qS)` with `rad j > 0`, `ξ` the rules' exponent,
`f_Z = Σ_{i∈Z} f_i` with continuous profiles of zero unit-sphere mean, monochromatic `f_Z` of
zero mean on the spheres of the units `s_j`, `j ∈ Z`),
`T21R5cShiftRest` at a field `h` where `E ≤ C D`, the Weyl identity of `Ecan` holds for every
continuous perturbation and the sphere averages of the units converge gives `T21R5cShiftAt` at
`h`. -/
theorem t21r5c_shiftAt_of_rest (p : Parameters) (Ecan Dcomp : Rule p) (X : T21R5cFieldData p.d)
    {C c₁ b₀ q κ cR qR Hr AV : ℝ} (U : Finset (Space p.d)) (h : DistRd p.d)
    (hDm : ∀ G, X.Dm G = (Dcomp G).toExtMetric) (hEm : ∀ G, X.Em G = (Ecan G).toExtMetric)
    (hDz : ∀ Z G, X.Dz Z G = (Dcomp (addFun G (-(X.Fz Z)))).toExtMetric)
    (hSf : ∀ G, X.Sf G = s21Unit p 1 0 G) (hξ : X.ξ = p.ξ.1)
    (hfc : ∀ i, Continuous (X.f i)) (hFz : ∀ Z x, X.Fz Z x = ∑ i ∈ Z, X.f i x)
    (hmean : ∀ Z ⊆ U, ∫ u, X.Fz Z u ∂(unitSphereProb p.d) = 0)
    (hq : 0 < q) (rad : Space p.d → ℝ) (hrad : ∀ j ∈ U, 0 < rad j)
    (hsf : ∀ j G, X.sf j G = min (s21Unit p (rad j) j G) (2 * q * X.Sf G))
    (hmeanL : ∀ Z ⊆ U, (∃ c, ∀ x ∈ Z, X.col x = c) →
      ∀ j ∈ Z, ∫ u, X.Fz Z (j + rad j • u) ∂(unitSphereProb p.d) = 0)
    (hrest : T21R5cShiftRest X C c₁ b₀ q κ cR qR Hr AV U h)
    (hcomp : ∀ x y,
      (Ecan h).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp h).toExtMetric (x, y))
    (hweyl : ∀ f : C(Space p.d, ℝ), ∀ x y, Ecan (addFun h f) (x, y) =
      (Ecan h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hconv : h ∈ convSet p.d)
    (hconvL : ∀ j ∈ U, ∃ a, Tendsto (sphereAvgSeq h (rad j) j) atTop (nhds a)) :
    T21R5cShiftAt X C c₁ b₀ q κ cR qR Hr AV U h := by
  obtain ⟨hvalE, hid, hgeo⟩ := hrest
  have hSpos : 0 < X.Sf h := by
    rw [hSf]
    simp only [s21Unit, abs_one, Real.one_rpow, one_mul]
    exact Real.exp_pos _
  have hsU : ∀ j ∈ U, 0 < X.sf j h := fun j hj => by
    rw [hsf]
    exact lt_min (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hrad j hj).ne') _)
      (Real.exp_pos _)) (by positivity)
  have hs2 : ∀ j ∈ U, X.sf j h ≤ 2 * q * X.Sf h := fun j _ => by
    rw [hsf]
    exact min_le_right _ _
  have hdisc : ∀ i, Continuous (S20.discount X.ξ (X.f i) ∘ (X.Em h).val) := fun i =>
    (Real.continuous_exp.comp (continuous_const.mul (hfc i))).comp hvalE
  obtain ⟨a, ha⟩ := hconv
  have hwZ : ∀ Z, Continuous (s21BShiftWeight X.ξ X.f Z ∘ (X.Em h).val) := fun Z =>
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ => hfc i))).comp hvalE
  have hwfun : ∀ Z, s21BShiftWeight X.ξ X.f Z = fun z => Real.exp (p.ξ.1 * X.Fz Z z) :=
    fun Z => funext fun z => by simp only [s21BShiftWeight, hξ, hFz]
  refine ⟨hvalE, fun x y => ?_, hdisc, ⟨hwZ, fun Z => ?_⟩, fun Z hZ hmono => ?_, ?_, hsU, hs2,
    hgeo⟩
  · rw [hEm, hDm]; exact hcomp x y
  · refine ExtMetric.ext fun pr => ?_
    change (X.Em (addFun h (X.Fz Z))).dist pr =
      (X.Em h).weightedDistOn (s21BShiftWeight X.ξ X.f Z) univ pr
    rw [hwfun Z, hEm, hEm]
    obtain ⟨x, y⟩ := pr
    exact hweyl (X.Fz Z) x y
  · obtain ⟨h2, h3⟩ := hid Z hZ hmono
    have hSZ : X.Sf (addFun h (X.Fz Z)) = X.Sf h := by
      rw [hSf, hSf]
      simp only [s21Unit]
      rw [sphereAvg_addFun_of_tendsto ha]
      simp only [zero_add, one_smul, hmean Z hZ, add_zero]
    refine ⟨by rw [hDz, addFun_neg, hDm], h2, h3, hSZ, fun j hj => ?_⟩
    obtain ⟨a', ha'⟩ := hconvL j (hZ hj)
    rw [hsf, hsf, hSZ]
    simp only [s21Unit]
    rw [sphereAvg_addFun_of_tendsto ha', hmeanL Z hZ hmono j hj, add_zero]
  · exact hSpos

/-- The output predicate depends on the local units only through the labels of `Z`. -/
theorem t21r5c_outputPred_congr_s {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    {Dz Ec Df : ExtMetric Y} {K K₁ K₂ : Set Y} {ξ C c₁ b g q S δ κ c qR Hr : ℝ}
    {f : ι → Y → ℝ} {R : ι → Set Y} {s s' : ι → ℝ} {Z : Finset ι} (hs : ∀ j ∈ Z, s j = s' j)
    (h : S21BOutputPred Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c qR Hr f R s Z) :
    S21BOutputPred Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c qR Hr f R s' Z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun O hdur hOK hO0 hOT => ?_⟩
  obtain ⟨a, a', a''⟩ := h3 O hdur hOK hO0 hOT
  exact ⟨a, a', fun j hj => hs j hj ▸ a'' j hj⟩

open Classical in
/-- **The named hypothesis of the reduction**: PR-SV-21-B's field-level output data for every
`ε, e, b`, with uniform constants, such that on the range of the step part
* the deterministic hypotheses of `s21B_shifted_count_field` hold, with regions pairwise disjoint
  on each colour class and fewer than `L` colours on the bin universe;
* almost every field satisfies SV-21.14 and the visited count (`T21R5cShiftAt`);
* almost surely the shifted and the pinned-shifted fields avoid the exceptional set `N`;
* the coloured output events are almost surely invariant under the pinning constant;
* (SV-21.10–.13, insertion) at every field outside `N` with the full bin data `T21R5cBinData`,
  every `k`-subset `I` (`k ≥ k₀`) of the visited set has a monochromatic output `Z ⊆ I` with
  `|Z| ≥ κᵢ k` in the coloured output event;

and the events `N ∪ event` are null-measurable and the shifts of at most `k` labels
Cameron–Martin bounded by some `M_k`. -/
def T21R5cFieldOutputs (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (L k₀ : ℕ) (Cb c₁ b₀ κo cR qR Hr AV κi : ℝ),
    0 ≤ c₁ ∧ c₁ < Cb ∧ 0 < cR ∧ cR < Cb ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧ 0 < κo ∧ κo ≤ 1 ∧
    0 < κi ∧ κi ≤ 1 ∧ 0 ≤ AV ∧
    (∀ ε e b Z, NullMeasurableSet
      ((X ε e b).eventN Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR qR Hr Z) ((normLGFLaw p.d).map id)) ∧
    (∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b Z, Z.card ≤ k → IsCMBounded ((X ε e b).Fz Z) M) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).R i ⊆ (X ε e b).K) ∧
      (∀ c, (↑((s21BinUniverse p.d b).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).col i < L) ∧
      0 ≤ (X ε e b).gain ∧ (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1 ≤ 1 ∧
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5cShiftAt (X ε e b) Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR qR Hr AV
          (s21BinUniverse p.d b) h) ∧
      (∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        addFun (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N ∧
          shiftNorm (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N) ∧
      (∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) ((X ε e b).Fz Z) ∈
            (X ε e b).event Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR qR Hr Z ↔
          addFun (id g) ((X ε e b).Fz Z) ∈
            (X ε e b).event Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR qR Hr Z)) ∧
      (∀ k, k₀ ≤ k → ∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
        T21R5cBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm (Jf ε) V₁ V₂ U₁ U₂ e b V → id g ∉ (X ε e b).N →
        ∀ I ∈ V.powersetCard k, ∃ Z ⊆ I, κi * k ≤ Z.card ∧
          id g ∈ (X ε e b).event Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR qR Hr Z)

open Classical in
/-- **The coloured shifted count at one field**: summing `s21B_shifted_count_field` over the
colour classes. -/
theorem t21r5c_coloured_count {d : ℕ} (X : T21R5cFieldData d) {C c₁ b₀ q κ cR qR Hr AV : ℝ}
    (U : Finset (Space d)) (L : ℕ) (hcol : ∀ i ∈ U, X.col i < L)
    (hf : ∀ i x, 0 ≤ X.f i x) (hsuppR : ∀ i, s21BSupp X.f i ⊆ X.R i)
    (hRK : ∀ i ∈ U, X.R i ⊆ X.K)
    (hRdisj : ∀ c, (↑(U.filter fun x => X.col x = c) : Set (Space d)).PairwiseDisjoint X.R)
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < cR) (hcC : cR < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hκ1 : κ ≤ 1) (hAV : 0 ≤ AV)
    (herror : X.δ / q ≤ 1) (hg : 0 ≤ X.gain) (h : DistRd d)
    (hh : T21R5cShiftAt X C c₁ b₀ q κ cR qR Hr AV U h) (k m : ℕ) (hk : 1 ≤ k) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) :
    ((((U.powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈
        X.event C c₁ b₀ q κ cR qR Hr Z).card : ℕ) : ℝ) ≤
      (L * ((2 : ℝ) ^ ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ *
        (max 1 AV) ^ k)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
  obtain ⟨hvalE, hCE, hdisc, ⟨hwZ, hEm⟩, hid, hSpos, hsU, hs2, hgeo⟩ := hh
  rcases ((U.powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈
      X.event C c₁ b₀ q κ cR qR Hr Z).eq_empty_or_nonempty with hemp | ⟨Z₀, hZ₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) _)
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))) (Real.rpow_nonneg hq.le _)
  obtain ⟨⟨hZ₀U, hZ₀m⟩, hZ₀mem⟩ := And.imp_left Finset.mem_powersetCard.mp
    (Finset.mem_filter.mp hZ₀)
  obtain ⟨O, hdur, hTpos, hOK, hO₁, hO₂, hV⟩ :=
    hgeo ⟨Z₀, hZ₀U, Finset.card_pos.mp (by omega), hZ₀mem⟩
  set n := ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ with hn
  set Uc : ℕ → Finset (Space d) := fun c => U.filter fun x => X.col x = c with hUc
  -- the output events with the endpoint sets and units frozen at `h`
  set Ev := fun Z => s21BOutputEvent X.Dm X.Em X.Dz X.K (fun _ => X.K₁f h) (fun _ => X.K₂f h)
    (fun _ => X.Sf h) (fun i _ => X.sf i h) X.ξ C c₁ b₀ X.gain q X.δ κ cR qR Hr X.f X.R Z
    with hEv
  have hκm : ⌈κ * m⌉₊ ≤ m := Nat.ceil_le.mpr (by
    have : κ * (m : ℝ) ≤ 1 * m := mul_le_mul_of_nonneg_right hκ1 (Nat.cast_nonneg _)
    linarith)
  have hmonoc : ∀ c, ∀ Z ⊆ Uc c, ∃ c', ∀ x ∈ Z, X.col x = c' := fun c Z hZ =>
    ⟨c, fun x hx => (Finset.mem_filter.mp (hZ hx)).2⟩
  -- the per-colour bound
  have hper : ∀ c, ((((Uc c).powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈ Ev Z).card
      : ℝ) ≤ ((2 : ℝ) ^ n * (max 1 AV) ^ k) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
    intro c
    have hUcU : Uc c ⊆ U := Finset.filter_subset _ _
    have hVc : (((Uc c).filter fun i => ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)).card
        : ℝ) ≤ AV / q :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUcU)) hV
    have := s21B_shifted_count_field X.Dm X.Em X.Dz X.K (fun _ => X.K₁f h) (fun _ => X.K₂f h)
      (fun _ => X.Sf h) (fun i _ => X.sf i h) (ξ := X.ξ)
      (C := C) (c₁ := c₁) (b₀ := b₀) (g := X.gain) (q := q) (δ := X.δ) (κ := κ) (c := cR)
      (qR := qR) (Hr := Hr) (AV := AV) X.f hf X.R hsuppR (Uc c) (hRdisj c)
      (fun i hi => hRK i (hUcU hi)) X.Fz h hvalE hCE hwZ hdisc
      (fun Z hZ => (hid Z (hZ.trans hUcU) (hmonoc c Z hZ)).1) hEm (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) O hdur hTpos hOK hO₁ hO₂ hc₁ hc₁C hc
      hcC hqR hHr hb₀ hq hSpos herror hg (fun j hj => hsU j (hUcU hj))
      (fun j hj => hs2 j (hUcU hj)) k m hk hmk hκm hVc
    exact s21B_shifted_count_uniform_const hq hAV hmk this
  -- the coloured family is covered by the per-colour families
  have hsub : ((U.powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈
      X.event C c₁ b₀ q κ cR qR Hr Z) ⊆
      (Finset.range L).biUnion fun c =>
        ((Uc c).powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈ Ev Z := by
    intro Z hZ
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hZ
    obtain ⟨⟨hZU, hZm⟩, ⟨c, hc'⟩, hmem⟩ := hZ
    have hne : Z.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨-, hK₁, hK₂, hS, hs⟩ := hid Z hZU ⟨c, hc'⟩
    rw [Finset.mem_biUnion]
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_range, ← hc' x₀ hx₀]; exact hcol x₀ (hZU hx₀)
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun x hx => ?_, hZm⟩, ?_⟩
      · rw [hUc, Finset.mem_filter]
        exact ⟨hZU hx, hc' x hx⟩
      · change S21BOutputPred (X.Dz Z (addFun h (X.Fz Z))) (X.Em (addFun h (X.Fz Z)))
          (X.Dm (addFun h (X.Fz Z))) X.K (X.K₁f (addFun h (X.Fz Z))) (X.K₂f (addFun h (X.Fz Z)))
          X.ξ C c₁ (b₀ * q * X.Sf (addFun h (X.Fz Z))) X.gain q (X.Sf (addFun h (X.Fz Z))) X.δ κ
          cR qR Hr X.f X.R (fun i => X.sf i (addFun h (X.Fz Z))) Z at hmem
        rw [hK₁, hK₂, hS] at hmem
        exact t21r5c_outputPred_congr_s hs hmem
  have hcard := Finset.card_le_card hsub
  calc ((((U.powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈
        X.event C c₁ b₀ q κ cR qR Hr Z).card : ℕ) : ℝ)
      ≤ ∑ c ∈ Finset.range L,
          ((((Uc c).powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈ Ev Z).card : ℝ) := by
        exact_mod_cast hcard.trans Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Finset.range L, ((2 : ℝ) ^ n * (max 1 AV) ^ k) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) :=
        Finset.sum_le_sum fun c _ => hper c
    _ = (L * ((2 : ℝ) ^ n * (max 1 AV) ^ k)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

open Classical in
/-- **`T21R5cSteps` from PR-SV-21-B's field-level output data** (CONDITIONAL reduction): if the
occupation exponent `θ₀` is positive, the named hypothesis `T21R5cFieldOutputs` gives the step part
with the coloured output events, `κ₂ = κₒ`, `r = ⌈κᵢ k⌉` for `k` large, `α` close to `1`, and
`K = L·2^{⌊A k⌋}·max(1,A_V)^k` (`t21r5c_coloured_count`). The near-maximality (13.38) needed by
the shifted count is the first conjunct of the output events, supplied at the base field by the
insertion clause on `T21R5cBinData`. -/
theorem t21r5c_steps_of_fieldOutputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ)
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (h : T21R5cFieldOutputs p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS) :
    T21R5cSteps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS := by
  obtain ⟨X, L, k₀, Cb, c₁, b₀, κo, cR, qR, Hr, AV, κi, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀,
    hκo0, hκo1, hκi, hκi1, hAV, hEv, hF, hrange⟩ := h
  set θ₀ := Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 with hθ₀
  set dd : ℝ := (p.d : ℝ) with hdd
  have hdd0 : 0 ≤ dd := Nat.cast_nonneg _
  have hκθ : 0 < κo * θ₀ := mul_pos hκo0 hθ
  have hden : 0 < κo * θ₀ + 2 * dd := by positivity
  have hfrac : 2 * dd / (κo * θ₀ + 2 * dd) < 1 := (div_lt_one hden).mpr (by linarith)
  have hfrac0 : 0 ≤ 2 * dd / (κo * θ₀ + 2 * dd) := div_nonneg (by positivity) hden.le
  set α := (1 + 2 * dd / (κo * θ₀ + 2 * dd)) / 2 with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  have hα1 : α < 1 := by rw [hα]; linarith
  have hγpos : 0 < α * κo * θ₀ - 2 * dd * (1 - α) := by
    have h1 : 2 * dd / (κo * θ₀ + 2 * dd) < α := by rw [hα]; linarith
    have h2 := (div_lt_iff₀ hden).mp h1
    have h3 : α * κo * θ₀ - 2 * dd * (1 - α) = α * (κo * θ₀ + 2 * dd) - 2 * dd := by ring
    rw [h3]; linarith
  set γ := α * κo * θ₀ - 2 * dd * (1 - α) with hγ
  set k : ℕ := max (max k₀ 1) ⌈(Ecost / γ + 1) / κi⌉₊ with hk
  set r : ℕ := ⌈κi * k⌉₊ with hr
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hκik : Ecost / γ + 1 ≤ κi * k := by
    have h1 : (Ecost / γ + 1) / κi ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hκi] at h1; linarith
  have hrk : κi * k ≤ r := Nat.le_ceil _
  have hrk' : r ≤ k := Nat.ceil_le.mpr (by
    have : κi * (k : ℝ) ≤ 1 * k := mul_le_mul_of_nonneg_right hκi1 (Nat.cast_nonneg _)
    linarith)
  have hr1 : 1 ≤ r := by
    have hpos : 0 < κi * k := mul_pos hκi (by exact_mod_cast hk1)
    have : (0 : ℝ) < r := lt_of_lt_of_le hpos hrk
    exact_mod_cast this
  have hdecay : Ecost < γ * (r : ℝ) := by
    have : Ecost / γ < r := by linarith
    rwa [div_lt_iff₀ hγpos, mul_comm] at this
  set n := ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((Cb - c₁) * b₀)) * k⌋₊ with hn
  obtain ⟨M, hM0, hMb⟩ := hF k
  -- the counting shifts, truncated to at most `k` labels
  refine ⟨r, k,
    fun ε e b Z => (X ε e b).eventN Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR qR Hr Z,
    fun ε e b Z => if Z.card ≤ k then (X ε e b).Fz Z else 0, M, α, (37 : ℝ) ^ p.d,
    L * ((2 : ℝ) ^ n * (max 1 AV) ^ k), κo, hk1, hα0, hα1, by positivity, hκo0.le, le_rfl,
    hγpos.le, hdecay, ?_, hEv, ?_, ?_, ?_⟩
  · -- SV-21.10–.13: the output map, from the insertion clause on the full bin data
    intro ε hε g e b V he hb hVU h2k hbin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hins⟩ := hrange ε hε e he b hb
    by_cases hN : id g ∈ (X ε e b).N
    · -- on the exceptional set every input set is its own output
      exact ⟨id, fun I hI => ⟨subset_rfl, (Finset.mem_powersetCard.mp hI).2 ▸ hrk', Or.inl hN⟩⟩
    have hI := hins k hk0 g V hVU h2k hbin hN
    choose! out hsub hcard hmem using hI
    exact ⟨out, fun I hI => ⟨hsub I hI, Nat.ceil_le.mpr (hcard I hI), Or.inr (hmem I hI)⟩⟩
  · -- pinning invariance
    intro ε hε e he b hb m hm
    obtain ⟨-, -, -, -, -, -, -, -, hav, hinv, -⟩ := hrange ε hε e he b hb
    filter_upwards [hinv m, hav m] with g hg hav' Z hZ
    have hZk : Z.card ≤ k := (Finset.mem_powersetCard.mp hZ).2.trans_le (Finset.mem_Icc.mp hm).2
    simp only [hZk, ↓reduceIte, T21R5cFieldData.eventN, Set.mem_union, (hav' Z hZ).1,
      (hav' Z hZ).2, false_or]
    exact hg Z hZ
  · -- Cameron–Martin bounds of the truncated shifts
    intro ε e b Z
    by_cases hZ : Z.card ≤ k
    · simp only [hZ, ↓reduceIte]
      exact hMb ε e b Z hZ
    · simp only [hZ, ↓reduceIte]
      intro φ
      simp only [ContinuousMap.coe_zero, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero,
        abs_zero]
      exact mul_nonneg hM0 (logNorm_nonneg _)
  · -- SV-21.14–.16: the shifted count, summed over colour classes
    intro ε hε e he b hb m hm
    obtain ⟨hf, hsuppR, hRK, hRdisj, hcol, hg, herror, hae, hav, -, -⟩ :=
      hrange ε hε e he b hb
    obtain ⟨hrm, hmk⟩ := Finset.mem_Icc.mp hm
    filter_upwards [hae, hav m] with g hg' hav'
    have hcongr : ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (addFun (id g) (if Z.card ≤ k then (X ε e b).Fz Z else 0) ∈
          (X ε e b).eventN Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR qR Hr Z ↔
        addFun (id g) ((X ε e b).Fz Z) ∈
          (X ε e b).event Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR qR Hr Z) := fun Z hZ => by
      simp only [(Finset.mem_powersetCard.mp hZ).2.trans_le hmk, ↓reduceIte,
        T21R5cFieldData.eventN, Set.mem_union, (hav' Z hZ).1, false_or]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (t21r5c_coloured_count (X ε e b) (s21BinUniverse p.d b) L hcol hf hsuppR hRK hRdisj
        hc₁ hc₁C hc hcC hqR hHr hb₀ (by positivity) hκo1 hAV herror hg (id g) hg' k m hk1
        (hr1.trans hrm) hmk)
    intro Z hZ
    rw [Finset.mem_filter] at hZ ⊢
    exact ⟨hZ.1, (hcongr Z hZ.1).mp hZ.2⟩

/-! ### The insertion clause from PR-SV-21-B's lower-count inputs; (13.38) from the bin data -/

open Classical in
/-- **PR-SV-21-B's lower-count inputs at a base field** (`s21B_outputPred_of_subset` with
`k := |I|`, everything except the near-maximality (13.38)): continuity, the comparison, the
discounted metrics `D_{g-f_J}` (as `LSCMetric`s, equal to `Dz J g` on subsets of `I`), compact /
closed endpoint geometry, finiteness, the constants' range, the insertion gain of `I`, positive
discounted distances, the local units, disjoint regions inside `K`, Lemma 13.37's restoration
inputs and SV-21.11's fresh contacts. -/
def T21R5cSubsetInputs {d : ℕ} (X : T21R5cFieldData d) (C q cR qR Hr ε₀ c₁ b₀ : ℝ)
    (g : DistRd d) (I : Finset (Space d)) : Prop :=
  ∃ hw : ∀ J, Continuous (s21DiscountWeight X.ξ X.f J ∘ (X.Dm g).val),
    Continuous (X.Dm g).val ∧ 0 ≤ X.ξ ∧ (∀ i x, 0 ≤ X.f i x) ∧
    (∀ x y, X.Em g (x, y) ≤ ENNReal.ofReal C * X.Dm g (x, y)) ∧
    (∃ DJ : Finset (Space d) → LSCMetric (Space d), ∀ J, (DJ J).toExtMetric =
      (X.Dm g).weighted (s21DiscountWeight X.ξ X.f J) (hw J) (fun _ => Real.exp_pos _)) ∧
    (∀ Z ⊆ I, X.Dz Z g =
      (X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _)) ∧
    IsCompact X.K ∧ IsClosed (X.K₁f g) ∧ IsClosed (X.K₂f g) ∧ X.K₁f g ⊆ X.K ∧ X.K₂f g ⊆ X.K ∧
    s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) ∅ < ⊤ ∧
    0 ≤ ε₀ ∧ ε₀ < C * X.gain / 16 ∧ 0 < X.Sf g ∧ X.δ / q ≤ C * X.gain / 4 ∧
    (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) I).toReal ≤
      (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal - X.gain * I.card * q * X.Sf g ∧
    (∀ Z ⊆ I, 0 < (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) Z).toReal) ∧
    (∀ j ∈ I, 0 < X.sf j g) ∧ (∀ j ∈ I, X.sf j g ≤ 2 * q * X.Sf g) ∧
    (↑I : Set (Space d)).PairwiseDisjoint X.R ∧ (∀ j ∈ I, X.R j ⊆ X.K) ∧
    (∀ Z ⊆ I, ∀ O : OriginalPath
        ((X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f g →
      O.curve O.duration ∈ X.K₂f g →
      ∀ j ∈ Z, S21BRestorationAvail O (X.Em g) cR qR Hr (X.sf j g) (X.R j) (s21BSupp X.f j)) ∧
    (∀ Z ⊆ I, ∀ O : OriginalPath
        ((X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f g →
      O.curve O.duration ∈ X.K₂f g →
      ∀ j ∈ Z \ s21BActiveSet (X.Em g) X.ξ c₁ (b₀ * q * X.Sf g) X.f X.R Z O.curve O.duration,
        ∀ hy : HybridCurve O (X.Em g), hy.Fresh (X.R j) →
          S21_11FreshContactsInput (X.Em g) hy.curve O.duration ε₀ (X.sf j g) (X.R j)
            (s21BSupp X.f j))

open Classical in
/-- **SV-21.13 with colours, (13.38) supplied by the caller**: if every nonempty monochromatic
subset of `V` has the lower-count inputs at `g` and the near-maximality (13.38) holds at `g`, then
every `k`-subset `I` of `V` has a monochromatic output `Z ⊆ I` with `|Z| ≥ (κ/L) k` in the coloured
output event, `κ = C·gain/(4(1+(1-q_R)H_r))` (pigeonhole on the `L` colours, then
`s21B_outputPred_of_subset` on the largest colour class). -/
theorem t21r5c_insertion_of_subsets {d : ℕ} (X : T21R5cFieldData d) {C q cR qR Hr ε₀ c₁ b₀ : ℝ}
    (hC : 0 < C) (hc : 0 < cR) (hcC : cR < C) (hqR : qR < 1) (hHr : 0 ≤ Hr) (hg : 0 < X.gain)
    (hA : C * X.gain ≤ 1 + (1 - qR) * Hr) (hq : 0 < q) (L : ℕ) (hL : 1 ≤ L) (g : DistRd d)
    (V : Finset (Space d)) (hcol : ∀ i ∈ V, X.col i < L)
    (hin : ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, X.col x = c) →
      T21R5cSubsetInputs X C q cR qR Hr ε₀ c₁ b₀ g I)
    (h1338 : ENNReal.ofReal (C * (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal -
      X.δ * X.Sf g) ≤ s21SetDist (X.Em g) X.K (X.K₁f g) (X.K₂f g))
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ I ∈ V.powersetCard k, ∃ Z ⊆ I,
      C * X.gain / (4 * (1 + (1 - qR) * Hr)) / L * k ≤ Z.card ∧
      g ∈ X.event C c₁ b₀ q (C * X.gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z := by
  intro I hI
  obtain ⟨hIV, hIk⟩ := Finset.mem_powersetCard.mp hI
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  -- pigeonhole: a colour class of `I` with at least `k / L` elements
  have hmaps : ∀ x ∈ I, X.col x ∈ Finset.range L := fun x hx =>
    Finset.mem_range.mpr (hcol x (hIV hx))
  have hne : (Finset.range L).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hb : (Finset.range L).card • ((k : ℝ) / L) ≤ (I.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, hIk, mul_div_cancel₀ _ hLpos.ne']
  obtain ⟨c, -, hcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  set Ic := I.filter fun x => X.col x = c with hIc
  have hIcI : Ic ⊆ I := Finset.filter_subset _ _
  have hkpos : (0 : ℝ) < k / L := div_pos (by exact_mod_cast hk) hLpos
  have hIcpos : (0 : ℝ) < Ic.card := lt_of_lt_of_le hkpos hcard
  have hIc1 : 1 ≤ Ic.card := by exact_mod_cast hIcpos
  have hIcne : Ic.Nonempty := Finset.card_pos.mp (by omega)
  have hmono : ∀ x ∈ Ic, X.col x = c := fun x hx => (Finset.mem_filter.mp hx).2
  obtain ⟨hw, hval, hξ, hf, hCE, ⟨DJ, hDJ⟩, hDz, hK, hK₁, hK₂, hK₁K, hK₂K, hfin, hε₀0, hε₀,
    hS, herror, hgainI, hposZ, hs, hs2, hRdisj, hRK, hSV19, hSV2111⟩ :=
    hin Ic (hIcI.trans hIV) hIcne ⟨c, hmono⟩
  have hgainI' : (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) Ic).toReal ≤
      (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal -
        X.gain * (Ic.card : ℕ) * q * X.Sf g := hgainI
  obtain ⟨Z, hZI, hZcard, hpred⟩ := s21B_outputPred_of_subset (X.Dm g) (X.Em g) hval hC hCE hξ
    X.f hf hw DJ hDJ hK hK₁ hK₂ hK₁K hK₂K hfin Ic le_rfl hIc1 (c₁ := c₁)
    (b := b₀ * q * X.Sf g) hc hcC hqR hHr hε₀0 hg hA hε₀ hq hS herror hgainI' hposZ X.R
    (fun i => X.sf i g) hs hs2 hRdisj hRK hSV19 hSV2111 h1338
  have hκ0 : 0 ≤ C * X.gain / (4 * (1 + (1 - qR) * Hr)) := by
    have : 0 < 1 + (1 - qR) * Hr := by nlinarith
    positivity
  refine ⟨Z, hZI.trans hIcI, ?_, ⟨c, fun x hx => hmono x (hZI hx)⟩, ?_⟩
  · calc C * X.gain / (4 * (1 + (1 - qR) * Hr)) / L * k
        = C * X.gain / (4 * (1 + (1 - qR) * Hr)) * (k / L) := by ring
      _ ≤ C * X.gain / (4 * (1 + (1 - qR) * Hr)) * Ic.card :=
          mul_le_mul_of_nonneg_left hcard hκ0
      _ ≤ Z.card := hZcard
  · change S21BOutputPred (X.Dz Z g) (X.Em g) (X.Dm g) X.K (X.K₁f g) (X.K₂f g) X.ξ C c₁
      (b₀ * q * X.Sf g) X.gain q (X.Sf g) X.δ (C * X.gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr
      X.f X.R (fun i => X.sf i g) Z
    rw [hDz Z hZI]
    exact hpred

open Classical in
/-- **`T21R5cSubsetInputs` without the clauses the rules and the bin data supply**: no
comparison (the first conjunct of `T21R5cBinData`), no nonnegativity of the profiles or of `ξ`
(global clauses), no positivity or cap of the local units (capped sphere units), no
continuity of the discount weights (continuous profiles), no identity
`D_z(g) = D_g·exp(-ξ f_Z)` or discounted metric `D_J` (Weyl for `Dcomp` at `g`, with
`D_z := Dcomp(· - f_Z)`), and none of the clauses on `K`, `K_i ⊆ K`, `ε₀`, `S > 0` and the regions
of `I` and on the error `δ/q` that the data and the global clauses give
(`t21r5c_subsetInputs_of_rest`).
The weight-continuity proof is quantified universally (all such proofs are equal). -/
def T21R5cSubsetRest {d : ℕ} (X : T21R5cFieldData d) (q cR qR Hr ε₀ c₁ b₀ : ℝ)
    (g : DistRd d) (I : Finset (Space d)) : Prop :=
  Continuous (X.Dm g).val ∧ ∀ hw : ∀ J, Continuous (s21DiscountWeight X.ξ X.f J ∘ (X.Dm g).val),
    IsClosed (X.K₁f g) ∧ IsClosed (X.K₂f g) ∧
    s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) ∅ < ⊤ ∧
    (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) I).toReal ≤
      (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal - X.gain * I.card * q * X.Sf g ∧
    (∀ Z ⊆ I, 0 < (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) Z).toReal) ∧
    (∀ Z ⊆ I, ∀ O : OriginalPath
        ((X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f g →
      O.curve O.duration ∈ X.K₂f g →
      ∀ j ∈ Z, S21BRestorationAvail O (X.Em g) cR qR Hr (X.sf j g) (X.R j) (s21BSupp X.f j)) ∧
    (∀ Z ⊆ I, ∀ O : OriginalPath
        ((X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f g →
      O.curve O.duration ∈ X.K₂f g →
      ∀ j ∈ Z \ s21BActiveSet (X.Em g) X.ξ c₁ (b₀ * q * X.Sf g) X.f X.R Z O.curve O.duration,
        ∀ hy : HybridCurve O (X.Em g), hy.Fresh (X.R j) →
          S21_11FreshContactsInput (X.Em g) hy.curve O.duration ε₀ (X.sf j g) (X.R j)
            (s21BSupp X.f j))

/-- `T21R5cSubsetRest` at a field `g` with `E ≤ C D` and the Weyl identity of `Dcomp` for every
continuous perturbation gives `T21R5cSubsetInputs` at `g` (data tied to the rules). -/
theorem t21r5c_subsetInputs_of_rest (p : Parameters) (Ecan Dcomp : Rule p)
    (X : T21R5cFieldData p.d) {C q cR qR Hr ε₀ c₁ b₀ : ℝ} (g : DistRd p.d)
    (I : Finset (Space p.d))
    (hDm : ∀ G, X.Dm G = (Dcomp G).toExtMetric) (hEm : ∀ G, X.Em G = (Ecan G).toExtMetric)
    (hDz : ∀ Z G, X.Dz Z G = (Dcomp (addFun G (-(X.Fz Z)))).toExtMetric)
    (hξ : X.ξ = p.ξ.1) (hfc : ∀ i, Continuous (X.f i))
    (hFz : ∀ Z x, X.Fz Z x = ∑ i ∈ Z, X.f i x) (hf : ∀ i x, 0 ≤ X.f i x)
    (hq : 0 < q) (rad : Space p.d → ℝ) (hrad : ∀ j ∈ I, 0 < rad j)
    (hsf : ∀ j G, X.sf j G = min (s21Unit p (rad j) j G) (2 * q * X.Sf G))
    (hcomp : ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hweylD : ∀ f : C(Space p.d, ℝ), ∀ x y, Dcomp (addFun g f) (x, y) =
      (Dcomp g).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hK : IsCompact X.K) (hK₁K : X.K₁f g ⊆ X.K) (hK₂K : X.K₂f g ⊆ X.K) (hε₀0 : 0 ≤ ε₀)
    (hε₀ : ε₀ < C * X.gain / 16) (hS : 0 < X.Sf g)
    (herror : X.δ / q ≤ C * X.gain / 4)
    (hRdisj : (↑I : Set (Space p.d)).PairwiseDisjoint X.R) (hRK : ∀ j ∈ I, X.R j ⊆ X.K)
    (hrest : T21R5cSubsetRest X q cR qR Hr ε₀ c₁ b₀ g I) :
    T21R5cSubsetInputs X C q cR qR Hr ε₀ c₁ b₀ g I := by
  obtain ⟨hval, hrest⟩ := hrest
  have hw : ∀ J, Continuous (s21DiscountWeight X.ξ X.f J ∘ (X.Dm g).val) := fun J =>
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => hfc i)).neg)).comp hval
  have hDzw : ∀ Z, X.Dz Z g =
      (X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _) := by
    intro Z
    refine ExtMetric.ext fun pr => ?_
    change (X.Dz Z g).dist pr = (X.Dm g).weightedDistOn (s21DiscountWeight X.ξ X.f Z) univ pr
    have hwf : s21DiscountWeight X.ξ X.f Z = fun z => Real.exp (p.ξ.1 * (-(X.Fz Z)) z) :=
      funext fun z => by
        simp only [s21DiscountWeight, hξ, ContinuousMap.neg_apply, hFz, mul_neg]
    rw [hwf, hDz, hDm]
    obtain ⟨x, y⟩ := pr
    exact hweylD (-(X.Fz Z)) x y
  obtain ⟨hK₁, hK₂, hfin, hgainI, hposZ, hSV19, hSV2111⟩ := hrest hw
  have hs : ∀ j ∈ I, 0 < X.sf j g := fun j hj => by
    rw [hsf]
    exact lt_min (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hrad j hj).ne') _)
      (Real.exp_pos _)) (by positivity)
  have hs2 : ∀ j ∈ I, X.sf j g ≤ 2 * q * X.Sf g := fun j _ => by
    rw [hsf]
    exact min_le_right _ _
  refine ⟨hw, hval, hξ ▸ p.ξ.2.le, hf, fun x y => ?_,
    ⟨fun J => Dcomp (addFun g (-(X.Fz J))), fun J => by rw [← hDz]; exact hDzw J⟩,
    fun Z _ => hDzw Z, hK, hK₁, hK₂, hK₁K, hK₂K, hfin, hε₀0, hε₀, hS, herror, hgainI, hposZ, hs,
    hs2, hRdisj, hRK, hSV19, hSV2111⟩
  rw [hEm, hDm]; exact hcomp x y

/-- With a shift of zero unit-sphere mean the pinned shift is the plain shift. -/
theorem t21r5c_shiftNorm_eq_addFun {d : ℕ} (g : DistRd d) (F : C(Space d, ℝ))
    (hF : ∫ u, F u ∂(unitSphereProb d) = 0) : shiftNorm g F = addFun g F := by
  rw [shiftNorm, hF, neg_zero, addConst_zero]

/-- A null set is almost surely avoided by the pinned Cameron–Martin shift of the normalized
field (`map_shiftNorm_ac`). -/
theorem t21r5c_avoid_of_null {d : ℕ} (hd : 2 ≤ d) (P : Measure (DistRd d))
    [IsProbabilityMeasure P] (hP : IsNormalizedLGF id P) {N : Set (DistRd d)} (hN : P N = 0)
    (F : C(Space d, ℝ))
    {M : ℝ} (hF : IsCMBounded F M) : ∀ᵐ g ∂P, shiftNorm g F ∉ N := by
  have hac := (map_shiftNorm_ac hd hP F hF).1
  have hmS : Measurable (fun ω : DistRd d => shiftNorm (id ω) F) :=
    (measurable_addConst_left _).comp ((measurable_addFun_left F).comp hP.1.measurable)
  have h0 : P.map id N = 0 := by rw [Measure.map_id]; exact hN
  have h1 : P.map (fun ω => shiftNorm (id ω) F) N = 0 := hac h0
  exact ae_of_ae_map hmS.aemeasurable (measure_eq_zero_iff_ae_notMem.mp h1)

open Classical in
/-- **`T21R5cFieldInputs` with the competitor's Weyl identity outside `N`** (the form used by
`t21r5c_steps_of_fieldInputsN`; (13.38) discharged by the bin data): as `T21R5cFieldOutputs`,
but the data are tied to the rules at every field (competitor `D_G = Dcomp G`, canonical metric
`E_G = Ecan G`, constraint `K = cappedConstraint 0 1`, the menu endpoint sets of `e` at accuracy
`ε^b/16`, macro unit `s21Unit p 1 0`, error `ε^b`, a uniform gain), and the insertion clause is
replaced by PR-SV-21-B's lower-count inputs (`T21R5cSubsetRest`: `T21R5cSubsetInputs` without
(13.38) and without the clauses derived in `t21r5c_subsetInputs_of_rest`) for every nonempty
monochromatic subset of a visited set with the full bin data, at fields outside the exceptional
set `N`. The exceptional set is null and the shifts have zero unit-sphere mean (the
repair F5 (a)); the avoidance of `N` and the pinning invariance are then derived
(`t21r5c_avoid_of_null`, `t21r5c_shiftNorm_eq_addFun`). -/
def T21R5cFieldInputsN (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (L : ℕ) (c₁ b₀ cR qR Hr AV gain ε₀ : ℝ),
    0 < C ∧ 0 ≤ c₁ ∧ c₁ < C ∧ 0 < cR ∧ cR < C ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧ 1 ≤ L ∧
    0 < gain ∧ C * gain ≤ 1 + (1 - qR) * Hr ∧ 0 ≤ AV ∧ 0 ≤ ε₀ ∧ ε₀ < C * gain / 16 ∧
    (∀ ε e b Z, NullMeasurableSet ((X ε e b).eventN C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z) ((normLGFLaw p.d).map id)) ∧
    (∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b Z, Z.card ≤ k → IsCMBounded ((X ε e b).Fz Z) M) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      -- the data at every field are the rules' endpoint problem
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (∀ G, (X ε e b).Em G = (Ecan G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).δ = ε ^ bexp ∧
      (X ε e b).gain = gain ∧
      (∀ Z G, (X ε e b).Dz Z G = (Dcomp (addFun G (-(X ε e b).Fz Z))).toExtMetric) ∧
      -- the deterministic hypotheses of the shifted count
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).R i ⊆ (X ε e b).K) ∧
      (∀ c, (↑((s21BinUniverse p.d b).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).col i < L) ∧
      (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1 ≤ 1 ∧ (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1 ≤ C * gain / 4 ∧
      -- the profiles: the rules' exponent, continuous, the shifts are their sums
      (X ε e b).ξ = p.ξ.1 ∧ (∀ i, Continuous ((X ε e b).f i)) ∧
      (∀ Z x, (X ε e b).Fz Z x = ∑ i ∈ Z, (X ε e b).f i x) ∧
      -- SV-21.14 (beyond what the rules supply) and the visited count, almost surely
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5cShiftRest (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr)))
          cR qR Hr AV (s21BinUniverse p.d b) h) ∧
      -- the exceptional set is null; the shifts have zero unit-sphere mean
      normLGFLaw p.d (X ε e b).N = 0 ∧
      (∀ Z ⊆ s21BinUniverse p.d b, ∫ u, (X ε e b).Fz Z u ∂(unitSphereProb p.d) = 0) ∧
      -- the local units are sphere units capped at `2qS`; monochromatic shifts have zero mean on
      -- the spheres
      (∃ rad : Space p.d → ℝ, (∀ j ∈ s21BinUniverse p.d b, 0 < rad j) ∧
        (∀ j G, (X ε e b).sf j G =
          min (s21Unit p (rad j) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 G)) ∧
        ∀ Z ⊆ s21BinUniverse p.d b, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
          ∀ j ∈ Z, ∫ u, (X ε e b).Fz Z (j + rad j • u) ∂(unitSphereProb p.d) = 0) ∧
      -- outside the exceptional set the competitor satisfies its Weyl identity
      (∀ g, id g ∉ (X ε e b).N → ∀ f : C(Space p.d, ℝ), ∀ x y, Dcomp (addFun g f) (x, y) =
        (Dcomp g).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)) ∧
      -- SV-21.10–.13's lower-count inputs on the full bin data, except (13.38)
      (∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5cBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm (Jf ε) V₁ V₂ U₁ U₂ e b V → id g ∉ (X ε e b).N →
        ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          T21R5cSubsetRest (X ε e b) ((2 : ℝ)⁻¹ ^ b.1) cR qR Hr ε₀ c₁ b₀ g I)

open Classical in
/-- **`T21R5cSteps` from PR-SV-21-B's inputs, with (13.38) taken from the bin data**: the
near-maximality conjunct of the output events at the base field is the (13.25) conjunct of
`T21R5cBinData` (this is where the repaired antecedent is used); the rest is
`t21r5c_insertion_of_subsets` and `t21r5c_steps_of_fieldOutputs`. -/
theorem t21r5c_steps_of_fieldInputsN (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ)
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (hEs : Strong p Ecan) (hV₁K : V₁ ⊆ cappedConstraint 0 1) (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (h : T21R5cFieldInputsN p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS) :
    T21R5cSteps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS := by
  obtain ⟨X, L, c₁, b₀, cR, qR, Hr, AV, gain, ε₀, hC, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀, hL,
    hgain, hA, hAV, hε₀0, hε₀, hEv, hF, hrange⟩ := h
  have hden : 0 < 1 + (1 - qR) * Hr := by nlinarith
  set κo := C * gain / (4 * (1 + (1 - qR) * Hr)) with hκo
  have hκo0 : 0 < κo := by positivity
  have hκo1 : κo ≤ 1 := by
    rw [hκo, div_le_one (by positivity)]
    linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hweyl := hEs.2.1.weyl (normLGFLaw p.d) id hplus
  have hconv : ∀ᵐ g ∂normLGFLaw p.d, id g ∈ convSet p.d :=
    hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 one_pos 0
  apply t21r5c_steps_of_fieldOutputs p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf hθ
  have hκL : κo / L ≤ 1 := (div_le_one hLpos).mpr (by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith)
  refine ⟨X, L, 1, C, c₁, b₀, κo, cR, qR, Hr, AV, κo / L, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀,
    hκo0, hκo1, div_pos hκo0 hLpos, hκL, hAV, hEv, hF, ?_⟩
  intro ε hε e he b hb
  obtain ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hDz, hf, hsuppR, hRK, hRdisj, hcol, herror,
    herror4, hξ,
    hfc, hFz, hrest, hNnull, hmean, ⟨rad, hrad, hsf, hmeanL⟩, hweylD, hsubI⟩ :=
    hrange ε hε e he b hb
  have hconvL : ∀ᵐ g ∂normLGFLaw p.d, ∀ j ∈ s21BinUniverse p.d b,
      ∃ a, Tendsto (sphereAvgSeq (id g) (rad j) j) atTop (nhds a) :=
    (Filter.eventually_all_finset _).2 fun j hj =>
      hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 (hrad j hj) j
  have hq : (0 : ℝ) < (2 : ℝ)⁻¹ ^ b.1 := by positivity
  have hsf' : ∀ j G, (X ε e b).sf j G =
      min (s21Unit p (rad j) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * (X ε e b).Sf G) := fun j G => by
    rw [hsf j G, hSf G]
  -- SV-21.14's rule-level clauses
  have hae : ∀ᵐ h ∂normLGFLaw p.d,
      T21R5cShiftAt (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr)))
        cR qR Hr AV (s21BinUniverse p.d b) h := by
    filter_upwards [hrest, hcomp, hweyl, hconv, hconvL] with h h1 h2 h3 h4 h5
    exact t21r5c_shiftAt_of_rest p Ecan Dcomp (X ε e b) _ h hDm hEm hDz hSf hξ hfc hFz hmean hq
      rad hrad hsf' hmeanL h1 h2 h3 h4 h5
  -- avoidance of the exceptional set, from its nullity (`map_shiftNorm_ac`)
  have hav : ∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
      addFun (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N ∧
        shiftNorm (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N := by
    intro m
    obtain ⟨M, -, hMb⟩ := hF m
    rw [eventually_all_finset]
    intro Z hZ
    obtain ⟨hZU, hZm⟩ := Finset.mem_powersetCard.mp hZ
    filter_upwards [t21r5c_avoid_of_null hd2 (normLGFLaw p.d) hnorm hNnull ((X ε e b).Fz Z)
      (hMb ε e b Z hZm.le)] with g hg
    refine ⟨?_, hg⟩
    rwa [t21r5c_shiftNorm_eq_addFun _ _ (hmean Z hZU)] at hg
  -- pinning invariance: the pinned shift is the plain shift
  have hinv : ∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
      (shiftNorm (id g) ((X ε e b).Fz Z) ∈ (X ε e b).event C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z ↔
        addFun (id g) ((X ε e b).Fz Z) ∈ (X ε e b).event C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z) := fun m =>
    Filter.Eventually.of_forall fun g Z hZ => by
      rw [t21r5c_shiftNorm_eq_addFun _ _ (hmean Z (Finset.mem_powersetCard.mp hZ).1)]
  refine ⟨hf, hsuppR, hRK, hRdisj, hcol, hgX ▸ hgain.le, herror, hae, hav, hinv, ?_⟩
  intro k hk1 g V hVU _ hbin hN I hI
  have hKc : IsCompact (X ε e b).K := by rw [hK]; exact isCompact_cappedConstraint _ _
  have hK₁K : ∀ G, (X ε e b).K₁f G ⊆ (X ε e b).K := fun G x hx => by
    rw [hK₁] at hx
    rw [hK]
    exact hV₁K hx.1
  have hK₂K : ∀ G, (X ε e b).K₂f G ⊆ (X ε e b).K := fun G x hx => by
    rw [hK₂] at hx
    rw [hK]
    exact hV₂K hx.1
  have hSpos : ∀ G, 0 < (X ε e b).Sf G := fun G => by
    rw [hSf]
    simp only [s21Unit, abs_one, Real.one_rpow, one_mul]
    exact Real.exp_pos _
  have hRdisjI : ∀ I' ⊆ V, (∃ c, ∀ x ∈ I', (X ε e b).col x = c) →
      (↑I' : Set (Space p.d)).PairwiseDisjoint (X ε e b).R := fun I' hIV ⟨c, hc⟩ =>
    (hRdisj c).subset fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hVU (hIV (Finset.mem_coe.mp hx)), hc x (Finset.mem_coe.mp hx)⟩)
  -- (13.38) at the base field: the (13.25) conjunct of the full bin data
  have h1338 : ENNReal.ofReal (C * (s21SetDist ((X ε e b).Dm g) (X ε e b).K ((X ε e b).K₁f g)
      ((X ε e b).K₂f g)).toReal - (X ε e b).δ * (X ε e b).Sf g) ≤
      s21SetDist ((X ε e b).Em g) (X ε e b).K ((X ε e b).K₁f g) ((X ε e b).K₂f g) := by
    rw [hDm, hEm, hK, hK₁, hK₂, hSf, hδ]
    exact hbin.2.2.1
  have hins := t21r5c_insertion_of_subsets (X ε e b) hC hc hcC hqR hHr (hgX ▸ hgain)
    (hgX ▸ hA) (by positivity) L hL g V (fun i hi => hcol i (hVU hi))
    (fun I hIV hne hmono => t21r5c_subsetInputs_of_rest p Ecan Dcomp (X ε e b) g I hDm hEm
      hDz hξ hfc hFz hf hq rad (fun j hj => hrad j (hVU (hIV hj))) hsf' hbin.1 (hweylD g hN)
      hKc (hK₁K g) (hK₂K g) hε₀0 (hgX ▸ hε₀) (hSpos g) (hgX ▸ herror4)
      (hRdisjI I hIV hmono)
      (fun j hj => hRK j (hVU (hIV hj))) (hsubI g V hVU hbin hN I hIV hne hmono))
    h1338 k hk1 I hI
  rw [hgX] at hins
  exact hins

/-- **The bins' lower bound on `q`**: a bin of `s21Bins B₀ θ₀ ε` (`0 ≤ B₀`, `0 < ε ≤ 1`) has
`q = 2^{-b.1} ≥ ε^{B₀}/2`. -/
theorem t21r5c_bin_q_lower {B₀ θ₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {b : ℕ × ℤ} (hb : b ∈ s21Bins B₀ θ₀ ε) : ε ^ B₀ / 2 ≤ (2 : ℝ)⁻¹ ^ b.1 := by
  rw [s21Bins_eq hε0, Finset.mem_product] at hb
  have hb1 := (Finset.mem_filter.mp hb.1).1
  rw [Finset.mem_range] at hb1
  have hL : 0 ≤ Real.logb 2 ε⁻¹ :=
    Real.logb_nonneg (by norm_num) (one_le_inv₀ hε0 |>.mpr hε1)
  have hfl : (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) ≤ B₀ * Real.logb 2 ε⁻¹ :=
    Nat.floor_le (mul_nonneg hB₀ hL)
  have hn : (b.1 : ℝ) ≤ B₀ * Real.logb 2 ε⁻¹ + 1 := by
    have : b.1 ≤ ⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 1 := by omega
    have : (b.1 : ℝ) ≤ (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have h2 : (2 : ℝ)⁻¹ ^ b.1 = (2 : ℝ) ^ (-(b.1 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hlog : (2 : ℝ) ^ Real.logb 2 ε⁻¹ = ε⁻¹ :=
    Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε0)
  have h3 : ε ^ B₀ / 2 = (2 : ℝ) ^ (-(B₀ * Real.logb 2 ε⁻¹ + 1)) := by
    have e1 : -(B₀ * Real.logb 2 ε⁻¹ + 1) = Real.logb 2 ε⁻¹ * (-B₀) + (-1) := by ring
    rw [e1, Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), hlog, Real.rpow_neg_one,
      Real.rpow_neg (inv_nonneg.mpr hε0.le), Real.inv_rpow hε0.le, inv_inv]
    ring
  rw [h2, h3]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- On a bin, `δ/q ≤ 2 εS^{bexp - B₀}` for `δ = ε^{bexp}`, `ε < εS ≤ 1`, `B₀ ≤ bexp`. -/
theorem t21r5c_error_le {B₀ θ₀ ε εS bexp : ℝ} (hB₀ : 0 ≤ B₀) (hBb : B₀ ≤ bexp) (hε0 : 0 < ε)
    (hεS : ε < εS) (hεS1 : εS ≤ 1) {b : ℕ × ℤ} (hb : b ∈ s21Bins B₀ θ₀ ε) :
    ε ^ bexp / (2 : ℝ)⁻¹ ^ b.1 ≤ 2 * εS ^ (bexp - B₀) := by
  have hq := t21r5c_bin_q_lower hB₀ hε0 (hεS.le.trans hεS1) hb
  have hpos : 0 < ε ^ B₀ / 2 := by positivity
  calc ε ^ bexp / (2 : ℝ)⁻¹ ^ b.1 ≤ ε ^ bexp / (ε ^ B₀ / 2) :=
        div_le_div_of_nonneg_left (by positivity) hpos hq
    _ = 2 * ε ^ (bexp - B₀) := by
        rw [Real.rpow_sub hε0]
        field_simp
    _ ≤ 2 * εS ^ (bexp - B₀) := by
        have := hBb
        gcongr

/-- The residue colouring of the grid of spacing `u` by `(ℤ/(m+1))^d`, read off a point by
rounding its coordinates to the grid. -/
noncomputable def t21r5cGridCol (d m : ℕ) (u : ℝ) (x : Space d) : ℕ :=
  (Fintype.equivFin (Fin d → ZMod (m + 1)) fun i => ((round (x i / u) : ℤ) : ZMod (m + 1)) : ℕ)

theorem t21r5cGridCol_lt (d m : ℕ) (u : ℝ) (x : Space d) :
    t21r5cGridCol d m u x < (m + 1) ^ d := by
  have h := (Fintype.equivFin (Fin d → ZMod (m + 1))
    fun i => ((round (x i / u) : ℤ) : ZMod (m + 1))).isLt
  unfold t21r5cGridCol
  simpa [Fintype.card_fun, ZMod.card] using h

/-- **Same-colour grid points carry disjoint regions** when every region lies within cubical
distance `(m+1)u/2` of its grid point. -/
theorem t21r5cGridCol_disjoint {d : ℕ} (m : ℕ) {u : ℝ} (hu : 0 < u) (N : ℕ)
    (R : Space d → Set (Space d))
    (hR : ∀ x ∈ (gridIndex d N).image (gridPoint u), ∀ y ∈ R x, ∀ l,
      |y l - x l| < (m + 1) * u / 2) (c : ℕ) :
    (↑(((gridIndex d N).image (gridPoint u)).filter fun x => t21r5cGridCol d m u x = c) :
      Set (Space d)).PairwiseDisjoint R := by
  intro x hx x' hx' hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_image] at hx hx'
  obtain ⟨⟨k, hk, rfl⟩, hc⟩ := hx
  obtain ⟨⟨k', hk', rfl⟩, hc'⟩ := hx'
  have hcoord : ∀ (k : Fin d → ℤ) i, (gridPoint u k : Space d) i / u = k i := fun k i => by
    simp [gridPoint, mul_div_cancel_right₀ _ hu.ne']
  have hv : (fun i => ((round ((gridPoint u k : Space d) i / u) : ℤ) : ZMod (m + 1))) =
      fun i => ((round ((gridPoint u k' : Space d) i / u) : ℤ) : ZMod (m + 1)) := by
    apply (Fintype.equivFin (Fin d → ZMod (m + 1))).injective
    apply Fin.ext
    exact hc.trans hc'.symm
  have hkk : k ≠ k' := fun h => hne (h ▸ rfl)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkk
  have hmod := congrFun hv i
  simp only [hcoord, round_intCast] at hmod
  have hdvd : ((m + 1 : ℕ) : ℤ) ∣ k' i - k i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod
  have hge : ((m + 1 : ℕ) : ℤ) ≤ |k' i - k i| := by
    rw [← Int.natAbs_dvd_natAbs] at hdvd
    have hne0 : k' i - k i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) hdvd
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hgeR : ((m : ℝ) + 1) * u ≤
      |(gridPoint u k' : Space d) i - (gridPoint u k : Space d) i| := by
    have h1 : (gridPoint u k' : Space d) i - (gridPoint u k : Space d) i =
        ((k' i - k i : ℤ) : ℝ) * u := by
      simp [gridPoint]; ring
    rw [h1, abs_mul, abs_of_pos hu]
    refine mul_le_mul_of_nonneg_right ?_ hu.le
    have : (((m + 1 : ℕ) : ℤ) : ℝ) ≤ ((|k' i - k i| : ℤ) : ℝ) := by exact_mod_cast hge
    simpa [Int.cast_abs] using this
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  have h1 := hR _ (Finset.mem_image_of_mem _ hk) y hy i
  have h2 := hR _ (Finset.mem_image_of_mem _ hk') y hy' i
  have h3 := abs_sub_le ((gridPoint u k' : Space d) i) (y i) ((gridPoint u k : Space d) i)
  rw [abs_sub_comm ((gridPoint u k' : Space d) i) (y i)] at h3
  linarith

open Classical in
/-- **The named hypothesis, with (13.38) discharged by the bin data**: as `T21R5cFieldOutputs`,
but the data are tied to the rules at every field (competitor `D_G = Dcomp G`, canonical metric
`E_G = Ecan G`, constraint `K = cappedConstraint 0 1`, the menu endpoint sets of `e` at accuracy
`ε^b/16`, macro unit `s21Unit p 1 0`, error `ε^b`, a uniform gain), and the insertion clause is
replaced by PR-SV-21-B's lower-count inputs (`T21R5cSubsetRest`: `T21R5cSubsetInputs` without
(13.38) and without the clauses derived in `t21r5c_subsetInputs_of_rest`) for every nonempty
monochromatic subset of a visited set with the full bin data, at fields outside the exceptional
set `N`. The exceptional set is null and the shifts have zero unit-sphere mean (the
repair F5 (a)); the avoidance of `N` and the pinning invariance are then derived
(`t21r5c_avoid_of_null`, `t21r5c_shiftNorm_eq_addFun`); the competitor's Weyl identity off `N`
comes from its strength, the Cameron–Martin bounds `M_k` of the shifts of at most `k` labels
from a uniform bound on the profiles, the disjointness of the regions on each colour class
from the residue colouring of the label grid, and the error bounds `δ/q ≤ 1`, `δ/q ≤ C·gain/4`
on every bin from `B₀ ≤ bexp` and a small `εS` (`t21r5c_error_le`;
`t21r5c_fieldInputsN_of_fieldInputs`). -/
def T21R5cFieldInputs (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (m : ℕ) (c₁ b₀ cR qR Hr AV gain ε₀ : ℝ),
    0 < C ∧ 0 ≤ c₁ ∧ c₁ < C ∧ 0 < cR ∧ cR < C ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧
    0 < gain ∧ C * gain ≤ 1 + (1 - qR) * Hr ∧ 0 ≤ AV ∧ 0 ≤ ε₀ ∧ ε₀ < C * gain / 16 ∧
    -- the error exponent beats the bins: `δ/q ≤ 2 εS^(bexp - B₀)` (`t21r5c_error_le`)
    0 ≤ 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ∧
    2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ≤ bexp ∧ εS ≤ 1 ∧
    2 * εS ^ (bexp - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) ≤ min 1 (C * gain / 4) ∧
    (∀ ε e b Z, NullMeasurableSet ((X ε e b).eventN C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z) ((normLGFLaw p.d).map id)) ∧
    -- the profiles: continuous and uniformly Cameron–Martin bounded; the shifts are their sums
    (∃ M₁, 0 ≤ M₁ ∧ ∀ ε e b i, Continuous ((X ε e b).f i) ∧ IsCMBounded ((X ε e b).f i) M₁) ∧
    (∀ ε e b Z x, (X ε e b).Fz Z x = ∑ i ∈ Z, (X ε e b).f i x) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      -- the data at every field are the rules' endpoint problem
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (∀ G, (X ε e b).Em G = (Ecan G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).δ = ε ^ bexp ∧
      (X ε e b).gain = gain ∧
      (∀ Z G, (X ε e b).Dz Z G = (Dcomp (addFun G (-(X ε e b).Fz Z))).toExtMetric) ∧
      -- the deterministic hypotheses of the shifted count
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).R i ⊆ (X ε e b).K) ∧
      -- the colours are the grid residues mod `m+1`; each region is near its label
      (X ε e b).col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) ∧
      (∀ i ∈ s21BinUniverse p.d b, ∀ y ∈ (X ε e b).R i, ∀ l,
        |y l - i l| < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2) ∧
      -- the rules' exponent
      (X ε e b).ξ = p.ξ.1 ∧
      -- SV-21.14 (beyond what the rules supply) and the visited count, almost surely
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5cShiftRest (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr)))
          cR qR Hr AV (s21BinUniverse p.d b) h) ∧
      -- the exceptional set is null; the shifts have zero unit-sphere mean
      normLGFLaw p.d (X ε e b).N = 0 ∧
      (∀ Z ⊆ s21BinUniverse p.d b, ∫ u, (X ε e b).Fz Z u ∂(unitSphereProb p.d) = 0) ∧
      -- the local units are sphere units capped at `2qS`; monochromatic shifts have zero mean on
      -- the spheres
      (∃ rad : Space p.d → ℝ, (∀ j ∈ s21BinUniverse p.d b, 0 < rad j) ∧
        (∀ j G, (X ε e b).sf j G =
          min (s21Unit p (rad j) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 G)) ∧
        ∀ Z ⊆ s21BinUniverse p.d b, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
          ∀ j ∈ Z, ∫ u, (X ε e b).Fz Z (j + rad j • u) ∂(unitSphereProb p.d) = 0) ∧
      -- SV-21.10–.13's lower-count inputs on the full bin data, except (13.38)
      (∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5cBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm (Jf ε) V₁ V₂ U₁ U₂ e b V → id g ∉ (X ε e b).N →
        ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          T21R5cSubsetRest (X ε e b) ((2 : ℝ)⁻¹ ^ b.1) cR qR Hr ε₀ c₁ b₀ g I)

open Classical in
/-- For a strong competitor, `T21R5cFieldInputs` gives `T21R5cFieldInputsN`: put the null set of
fields where `Dcomp`'s Weyl identity fails into the exceptional set (the output events, the
deterministic data and every other clause do not involve `N`), and bound the shifts of at most `k`
labels by `k M₁` (`IsCMBounded.sum`); the `(m+1)^d` residue colours of the grid separate the
regions (`t21r5cGridCol_disjoint`); the bins give `q ≥ ε^{B₀}/2` (`t21r5c_error_le`). -/
theorem t21r5c_fieldInputsN_of_fieldInputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) (hDs : Strong p Dcomp)
    (h : T21R5cFieldInputs p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS) :
    T21R5cFieldInputsN p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS := by
  obtain ⟨X, m, c₁, b₀, cR, qR, Hr, AV, gain, ε₀, hC, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀,
    hgain, hA, hAV, hε₀0, hε₀, hB0, hBb, hεS1, hεSb, hEv, ⟨M₁, hM₁, hprof⟩, hFz, hrange⟩ := h
  have hF : ∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b (Z : Finset (Space p.d)), Z.card ≤ k →
      IsCMBounded ((X ε e b).Fz Z) M := fun k => ⟨k * M₁, by positivity, fun ε e b Z hZ => by
    have hsum := IsCMBounded.sum Z (fun i _ => (hprof ε e b i).1) (fun i _ => (hprof ε e b i).2)
    have hfun : (fun x => ∑ i ∈ Z, (X ε e b).f i x) = ⇑((X ε e b).Fz Z) :=
      funext fun x => (hFz ε e b Z x).symm
    rw [hfun] at hsum
    refine hsum.mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) hM₁⟩
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set WF : Set (DistRd p.d) := {g | ¬ ∀ f : C(Space p.d, ℝ), ∀ x y, Dcomp (addFun g f) (x, y) =
    (Dcomp g).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)} with hWF
  have hWF0 : normLGFLaw p.d WF = 0 := ae_iff.mp (hDs.2.1.weyl (normLGFLaw p.d) id hplus)
  refine ⟨fun ε e b => { X ε e b with N := (X ε e b).N ∪ WF }, (m + 1) ^ p.d, c₁, b₀, cR, qR,
    Hr, AV, gain, ε₀, hC, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀, Nat.one_le_pow _ _ m.succ_pos,
    hgain, hA, hAV, hε₀0, hε₀, fun ε e b Z => ?_, hF, ?_⟩
  · have hset : ({ X ε e b with N := (X ε e b).N ∪ WF } : T21R5cFieldData p.d).eventN C c₁ b₀
        ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z =
        (X ε e b).eventN C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR
          Hr Z ∪ WF := by
      simp only [T21R5cFieldData.eventN, T21R5cFieldData.event]
      ext G
      simp only [Set.mem_union]
      tauto
    rw [hset]
    refine (hEv ε e b Z).union (NullMeasurableSet.of_null ?_)
    rw [Measure.map_id]
    exact hWF0
  · intro ε hε e he b hb
    obtain ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hDz, hf, hsuppR, hRK, hcolX, hRloc, hξ,
      hrest, hNnull, hmean, hloc, hsubI⟩ := hrange ε hε e he b hb
    have herr : (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1 ≤
        2 * εS ^ (bexp - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) := by
      rw [hδ]
      exact t21r5c_error_le hB0 hBb hε.1 hε.2 hεS1 hb
    have hRdisj : ∀ c, (↑((s21BinUniverse p.d b).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R := fun c => by
      rw [hcolX]
      exact t21r5cGridCol_disjoint m (by positivity) _ _ hRloc c
    have hcol : ∀ i ∈ s21BinUniverse p.d b, (X ε e b).col i < (m + 1) ^ p.d := fun i _ => by
      rw [hcolX]
      exact t21r5cGridCol_lt _ _ _ _
    exact ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hDz, hf, hsuppR, hRK, hRdisj, hcol,
      herr.trans (hεSb.trans (min_le_left _ _)),
      herr.trans (hεSb.trans (min_le_right _ _)), hξ,
      fun i => (hprof ε e b i).1, hFz ε e b, hrest, measure_union_null hNnull hWF0, hmean, hloc,
      fun g hg => not_not.mp fun hw => hg (Or.inr hw),
      fun g V hVU hbin hN => hsubI g V hVU hbin fun hg => hN (Or.inl hg)⟩

open Classical in
/-- **`T21R5cSteps` from `T21R5cFieldInputs`** for a strong canonical rule and a strong
competitor under `E ≤ C D`: `t21r5c_fieldInputsN_of_fieldInputs`, then
`t21r5c_steps_of_fieldInputsN`. -/
theorem t21r5c_steps_of_fieldInputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ)
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (hEs : Strong p Ecan) (hDs : Strong p Dcomp) (hV₁K : V₁ ⊆ cappedConstraint 0 1)
    (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (h : T21R5cFieldInputs p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS) :
    T21R5cSteps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS :=
  t21r5c_steps_of_fieldInputsN p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf hθ hEs hV₁K hV₂K hcomp
    (t21r5c_fieldInputsN_of_fieldInputs p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf hDs h)

end T21R5cField

open Classical in
/-- **`T21R5cInputW` with its step part replaced by `T21R5cFieldInputs`** (PR-SV-21-B's
field-level inputs; (13.38) is then taken from the bin data). -/
def T21R5cInputFW (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ)
    (WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    (∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- SV-21.6: §13's inputs for the canonical rule
    T21R5ShellCrossingAtZero (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p 1 0) ∧
    S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁
      (s21Unit p 1 0) (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
        (cappedConstraint 0 1) V₁ C x) ∧
    S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂
      (s21Unit p 1 0) (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
        (cappedConstraint 0 1) V₂ C x) ∧
    -- SV-21.9's working labels and SV-21.10–.17, once `ℓ₀`, `ρm` and the menus are fixed
    ∀ (ℓ₀ ρm : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ WL Work G ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ε ∈ Ioo 0 εS, ∀ g,
          S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)) ∧
        T21R5cFieldInputs p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS

/-- The occupation exponent `θ₀ = log((κ/(C/2+κ))⁻¹)/(4 log λ)` is positive for `C, κ > 0`,
`λ > 1`. -/
theorem t21r5c_theta_pos {C κ lam : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hlam : 1 < lam) :
    0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
  have h1 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have h2 : κ / (C - C / 2 + κ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h3 : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ := Real.log_pos ((one_lt_inv₀ h1).mpr h2)
  have h4 : 0 < Real.log lam := Real.log_pos hlam
  positivity

open Classical in
/-- `T21R5cInputFW` gives `T21R5cInputW` for a strong canonical rule and a strong competitor
under the comparison `E ≤ C D`: the step part from `T21R5cFieldInputs` by
`t21r5c_steps_of_fieldInputs` (for every `Ecost`), every other field verbatim. -/
theorem t21r5c_inputW_of_inputFW {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    {WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop} (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (h : T21R5cInputFW p Ecan Dcomp C AH WL) : T21R5cInputW p Ecan Dcomp C AH WL := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hshell, hatt₁, hatt₂, hsteps⟩ := h
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hshell, hatt₁, hatt₂, fun ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm => ?_⟩
  obtain ⟨Work, G, Jf, εS, hεS, hW, hJf, hgrid, henv, hFI⟩ := hsteps ℓ₀ ρm W₁ W₂ hℓ₀ hρm
  have hC : 0 < C := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hC, -⟩ := hFI
    exact hC
  exact ⟨Work, G, Jf, εS, hεS, hW, hJf, hgrid, henv,
    t21r5c_steps_of_fieldInputs p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
      (t21r5c_theta_pos hC hκ hlam) hEs hDs hV₁K hV₂K hcomp hFI⟩

/-- **The step part reduced: T21-R5c's hypothesis with `T21R5cFieldInputs` as its step part**
(PR-SV-18's dense working-label field, as `T21R5cInput`). -/
def T21R5cInputF (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  T21R5cInputFW p Ecan Dcomp C AH (S18DenseWorkingLabelConcentrationInput (normLGFLaw p.d))

/-- **`S21TransferCountData` from `T21R5cInputF`** (same conclusion and side hypotheses as
`t21r5_transferCountData`, plus strength of `Ecan` and of `Dcomp`, as in I15's consumer):
`t21r5c_transferCountData` after `t21r5c_inputW_of_inputFW`. -/
theorem t21r5c_transferCountData_of_inputF (p : Parameters) (hQ : 0 ≤ Q p)
    (Ecan Dcomp : Rule p) (hEs : Strong p Ecan) (hDs : Strong p Dcomp) {C AH pStar κc : ℝ}
    (hC : 0 < C) (hAH : 0 < AH)
    (hpStar : 0 < pStar)
    (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5cInputF p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) :=
  t21r5c_transferCountData p hQ Ecan Dcomp hC hAH hpStar hκc hcomp hcan
    (t21r5c_inputW_of_inputFW hEs hDs hcomp hin)

/-! ### `Theorem12OpenInputs6.transferCount` from the repaired hypothesis -/

namespace Interfaces

/-- `T21R5InputField` with `T21R5cInput` in place of `T21R5Input`. -/
def T21R5cInputField (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ T21R5cInput p Ecan Dcomp C AH

/-- The old field gives the repaired one. -/
theorem t21r5c_inputField_of (p : Parameters) (h : T21R5InputField p) : T21R5cInputField p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, hAH₀, hAH, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, hAH₀, hAH, t21r5c_input_of_input hin⟩

/-- **R5 as `Theorem12OpenInputs6.transferCount` from the repaired hypothesis**:
`T21R5cInputField` gives `Asm6TransferCountField`, by `t21r5c_transferCountData`. -/
theorem t21r5c_asm6TransferCountField (p : Parameters) (h : T21R5cInputField p) :
    Asm6TransferCountField p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ κc AH₀ pS₀ hκc hpS₀
  obtain ⟨AH, hAH₀, hAH, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, pS₀, hAH₀, hpS₀, le_rfl, fun hcan =>
    t21r5c_transferCountData p hE.1.le Ecan Dcomp hopt.1 hAH hpS₀ hκc.le hopt.2.1 hcan hin⟩

end Interfaces

end PositiveQMetric

#print axioms PositiveQMetric.t21r5c_binData_visited
#print axioms PositiveQMetric.t21r5c_visited_bin_data
#print axioms PositiveQMetric.t21r5c_transferCountData_assembled
#print axioms PositiveQMetric.t21r5c_visited_event_shell
#print axioms PositiveQMetric.t21r5c_transfer_fields_shell
#print axioms PositiveQMetric.t21r5c_inputW_of_steps
#print axioms PositiveQMetric.t21r5c_inputW_of
#print axioms PositiveQMetric.t21r5c_input_of_input
#print axioms PositiveQMetric.t21r5c_transferCountData
#print axioms PositiveQMetric.t21r5c_steps_suppress
#print axioms PositiveQMetric.t21r5c_steps_of_large_exponent
#print axioms PositiveQMetric.t21r5c_coloured_count
#print axioms PositiveQMetric.t21r5c_steps_of_fieldOutputs
#print axioms PositiveQMetric.t21r5c_outputPred_congr_s
#print axioms PositiveQMetric.t21r5c_insertion_of_subsets
#print axioms PositiveQMetric.t21r5c_steps_of_fieldInputsN
#print axioms PositiveQMetric.t21r5c_bin_q_lower
#print axioms PositiveQMetric.t21r5c_error_le
#print axioms PositiveQMetric.t21r5cGridCol_lt
#print axioms PositiveQMetric.t21r5cGridCol_disjoint
#print axioms PositiveQMetric.t21r5c_fieldInputsN_of_fieldInputs
#print axioms PositiveQMetric.t21r5c_steps_of_fieldInputs
#print axioms PositiveQMetric.t21r5c_shiftAt_of_rest
#print axioms PositiveQMetric.t21r5c_subsetInputs_of_rest
#print axioms PositiveQMetric.t21r5c_shiftNorm_eq_addFun
#print axioms PositiveQMetric.t21r5c_avoid_of_null
#print axioms PositiveQMetric.t21r5c_theta_pos
#print axioms PositiveQMetric.t21r5c_inputW_of_inputFW
#print axioms PositiveQMetric.t21r5c_transferCountData_of_inputF
#print axioms PositiveQMetric.Interfaces.t21r5c_inputField_of
#print axioms PositiveQMetric.Interfaces.t21r5c_asm6TransferCountField
