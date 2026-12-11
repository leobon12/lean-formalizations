import PositiveQMetric.S18.O1PortsCover

/-!
# O1-Ports, part 2: `O1PortsInputAll` from the clipped chart event

Lemma 13.28's piece (ii) (`O1PortsInputAll`, `S18/O1RealParts.lean`) follows from ONE named input,
`O1PortsChartInputAll`. It says that the chart data of `S18/O1PortsCover.lean` hold at every placement outside
failure `η'`, for a clipped-annulus menu of at most `m` annuli, with `m` chosen after `(t, η')` only. Paper
4144–4148: "Fix a high-probability common inverse-modulus, occupation and annular event. Its quantitative
constants give compact incoming-arm classes and a deterministic bound on the number of contact representatives at
any fixed intrinsic access tolerance."

`o1ports_holds : O1PortsChartInputAll p → O1PortsInputAll p` takes `N = max m 1`. The deterministic cover step
`o1ports_menu_of_charts` does the rest, for the recentred metric `E (t18wlRec r w h)`.

**What the input contains, and why it is not one of the landed events.** The menu must cover every contact inside
the *closed exterior* `2 ≤ |u| < 5`. The ports must lie strictly inside, below the layer `2 − s`, and the arcs must
be pairwise disjoint. The landed annular event `o1DensEvent` (B3, `o1ann_holds`) is *unclipped*: its connector
routes run through the whole working band `ρ/2 < |· − x₀| < 3ρ`, so they can dip a distance `≈ 4ρ` inside the
collector. Then the ports would have to lie deeper than every coarse dip, while disjoint arcs must fit in
neighbourhoods smaller than the (arbitrarily small) separation of two representatives. No choice of scales
satisfies both. The paper uses *clipped* annuli (Lemma 12.14, Lemma 13.16, 3811–3868). In Lean they appear only as
hypotheses (`S16AnchoredClippedCoreInput`, `S16AllPointClippedDensityInput`, `ClippedSymmetricConnectorInput`), and
no file produces them.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The clipped chart event** at the placement `(w, r)`: a clipped-annulus menu of `m` annuli with a success set,
constants `C0, δ ≥ 0` with the reserve `2δ + 2C0·δ < t·c(r)/4`, and the chart data (`O1ChartData`) for the
eligible contact points (`o1pContacts`, canonical arm datum) of the recentred metric `E (t18wlRec r w h)` at
tolerance `t·c(r)`. -/
def o1portsChartSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (t : ℝ)
    (m : ℕ) (w : Space p.d) (r : ℝ) : Set (Distribution p.d) :=
  {h | ∃ (ann : Fin m → S16ClippedAnnulusGeometry p.d) (good : Set (Fin m)) (C0 δ : ℝ),
    0 ≤ C0 ∧ 0 ≤ δ ∧ 2 * δ + C0 * (δ + δ) < t * c r / 4 ∧
    O1ChartData (E (t18wlRec r w h)).toExtMetric w r (t * c r)
      (o1portsPts (o1pContacts p D c c₁ K₀ w r h)) ann good C0 δ}

/-- **The named input (Lemma 13.23's quantitative event, clipped).** For every tolerance `t > 0` and failure
`η' > 0` there is a menu size `m` such that, at every shift, level shift, capped level and centre, the clipped
chart event fails with probability at most `η'`. The binders are those of `O1PortsInputAll`. -/
def O1PortsChartInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ t : ℝ, 0 < t → ∀ η' : ℝ, 0 < η' → ∃ m : ℕ,
      ∀ (v : ℤ → Space p.d) (σ : ℤ), ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1portsChartSet p D E c c₁ K₀ t m (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ≤
          ENNReal.ofReal η'

/-- On the clipped chart event with `m` annuli, the menu event holds with `N = max m 1`. -/
theorem o1ports_chartSet_subset (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (t : ℝ) (m : ℕ) (w : Space p.d) (r : ℝ) :
    o1portsChartSet p D E c c₁ K₀ t m w r ⊆ o1pMenuSet p D E c c₁ K₀ t (max m 1) w r := by
  rintro h ⟨ann, good, C0, δ, hC0, hδ, hres, H⟩
  exact o1ports_menu_of_charts hC0 hδ hres H

/-- **(ii) — Lemma 13.23's port menu (`O1PortsInputAll`), from the clipped chart event.** -/
theorem o1ports_holds (p : Parameters) (H : O1PortsChartInputAll p) : O1PortsInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ t ht η' hη'
  obtain ⟨m, hm⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ t ht η' hη'
  refine ⟨max m 1, fun v σ j hj z => ?_⟩
  exact (measure_mono (compl_subset_compl.mpr
    (o1ports_chartSet_subset p D E c c₁ K₀ t m _ _))).trans (hm v σ j hj z)

end PositiveQMetric

#print axioms PositiveQMetric.o1ports_chartSet_subset
#print axioms PositiveQMetric.o1ports_holds
