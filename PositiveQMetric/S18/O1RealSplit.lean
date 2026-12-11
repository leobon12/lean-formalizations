import PositiveQMetric.S18.O1CertSSplit3

/-!
# O1-Geo, round 4: the faithful per-realization form (geometry after the failure probability)

`O1CertSSplit3.lean` splits `O1BuildSlackInputAll` into (a) `O1PerRealInputAll` (an almost-sure construction at a
geometry fixed before any failure probability) and (b) `O1UniformInputAll`. The reduction is proved there. Starting on
(a) showed that **(a) asks for more than the paper's per-realization step.**

* **Each leaf gate has its own mark.** Definition 13.24(3) (3886: "Each leaf gate has the leaf-side values for its
  own marked middle"); the star, 3573: "For each leaf, connect `pᵢ` to the left rational endpoint of `Rᵢ`"; Lean:
  `S17.WallCertificate.leafMark_injective`. So a certificate has at most as many leaf gates as marks
  (`o1realsplit_leaves_le_marks`).
* **The paper's construction uses one leaf gate per contact representative.** Lemma 13.23 gives "disjoint pendant
  access arcs for a finite representative menu" at a fixed intrinsic access tolerance (4146–4148). These become the
  star's leaves (3573), and insertion (`Valid.insertionRoute`) runs through them.
* **The paper bounds the menu size only on a high-probability event** (4145–4147): "Fix a high-probability common
  inverse-modulus, occupation and annular event. Its quantitative constants give … a deterministic bound on the
  number of contact representatives". The number of trial boxes, hence of marks, is chosen after the failure
  probability (4136–4139).

So the paper's per-realization argument gives certificates only outside a failure event, at a box count that depends
on the failure level. (a), with the box count fixed in advance and zero failure, needs an ingredient the paper does
not contain: an almost-sure abundance of usable low-ratio marks (at finer capped levels, by near-independence across
scales), or a construction with fewer leaf gates than representatives. (a) is plausibly true, but it is not faithful.
The paper's form, stated here, is:

* **(a♭) `O1PerRealProbInputAll`**: for every `η' > 0` there is a geometry (after `η'`) at which, at every
  `σ ≥ σR`, `β`, capped level and centre, the per-realization failure on marks ∩ scale is at most `η'`.
* **(b♭) `O1UniformProbInputAll`**: at a geometry with per-realization failure at most `η'`, every target `η > η'` is
  met with deterministic `Λ, κ`. Compare 4161–4162: "The limiting strict-construction success probability is larger
  than the prescribed target".

Proved here:
* `o1realsplit_slack : (a♭) → (b♭) → O1BuildSlackInputAll p`, and `o1realsplit_target`;
* `o1realsplit_prob_of_perReal : (a) → (a♭)`, so (a♭) is weaker than (a);
* `o1realsplit_uniform_of_prob : (b♭) → (b)`, so (b♭) is the stronger uniformity, with the same proof as (b).

**Not hidden.** (b) and (b♭) are not pure uniformity. The paper reruns the construction on the limit configuration
(4160–4161: "the preceding construction applies to any such compact class"). Neither (a) nor (a♭), stated for the
field-measurable rules `D, E`, applies to a limit configuration. The split with nothing hidden states the
construction for configurations, as a deterministic implication: quantitative events ∩ marks ∩ scale ⇒ a
certificate. See `planning/reports/O1-Geo.md` §7.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-- **A certificate has at most as many leaf gates as marks** (Definition 13.24(3): each leaf gate has its own
mark, `leafMark_injective`). -/
theorem o1realsplit_leaves_le_marks {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X) :
    cert.m ≤ cert.nr := by
  simpa using Fintype.card_le_of_injective cert.leafMark cert.leafMark_injective

/-- **(a♭) at one input, failure level and geometry**: the per-realization failure on marks ∩ scale is at most `η'`
at every `σ ≥ σR`, `β > 0`, capped level and centre. -/
def O1PerRealProbAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η' : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) : Prop :=
  ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
      {h | ∀ Λ κ : ℝ, 0 < Λ → 0 < κ → h ∉ o1slackGood p D E c c₁ K₀ G.v σ j z Λ κ}) ≤
      ENNReal.ofReal η'

/-- **(a♭) — the per-realization construction in the paper's form**: for every failure level `η' > 0` a geometry,
chosen after `η'` (the trial count, the boxes and the microscopic ratio, 4136–4139), with per-realization failure at
most `η'`. -/
def O1PerRealProbInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η' : ℝ, 0 < η' → ∃ G : O1SlackGeom p.d K₀, O1PerRealProbAt p D E c c₁ ARev pRev b₂ η' G

/-- **(b♭) — the uniformity from a per-realization success probability to any smaller failure target**: at a
geometry with per-realization failure at most `η' ≥ 0`, every `η > η'` is met at deterministic `Λ, κ`. -/
def O1UniformProbInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ (η' : ℝ) (G : O1SlackGeom p.d K₀), 0 ≤ η' → O1PerRealProbAt p D E c c₁ ARev pRev b₂ η' G →
    ∀ η : ℝ, η' < η → O1UniformAt p D E c c₁ ARev pRev b₂ η G

/-- **The reduction: (a♭) and (b♭) give `O1BuildSlackInputAll`** (per-realization failure `η/2`, then the
uniformity at `η`). -/
theorem o1realsplit_slack (p : Parameters) (Ha : O1PerRealProbInputAll p) (Hb : O1UniformProbInputAll p) :
    O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨G, hG⟩ := Ha hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ (η / 2) (by positivity)
  exact o1split3_slack_of_uniform G
    (Hb hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ (η / 2) G (by positivity) hG η
      (by linarith))

/-- **(a♭) and (b♭) give the field-4 target** `O1CertInputC7rS`. -/
theorem o1realsplit_target (p : Parameters) (Ha : O1PerRealProbInputAll p) (Hb : O1UniformProbInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1robust_target p (o1realsplit_slack p Ha Hb)

/-- Zero per-realization failure is failure at most any `η' ≥ 0`. -/
theorem o1realsplit_probAt_of_perRealAt {p : Parameters} {D E : Rule p} {c : ℝ → ℝ}
    {c₁ ARev pRev b₂ : ℝ} {K₀ : T18C7Consts} {G : O1SlackGeom p.d K₀}
    (H : O1PerRealAt p D E c c₁ ARev pRev b₂ G) (η' : ℝ) :
    O1PerRealProbAt p D E c c₁ ARev pRev b₂ η' G := by
  intro σ hσ β hβ j hj z
  rw [H σ hσ β hβ j hj z]
  exact bot_le

/-- **(a) implies (a♭)**: the frozen per-realization Prop is at least as strong as the paper's form. -/
theorem o1realsplit_prob_of_perReal (p : Parameters) (H : O1PerRealInputAll p) :
    O1PerRealProbInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' _
  obtain ⟨G, hG⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  exact ⟨G, o1realsplit_probAt_of_perRealAt hG η'⟩

/-- **(b♭) implies (b)**: the paper's uniformity, from any success probability, contains the frozen one (take
`η' = 0`). -/
theorem o1realsplit_uniform_of_prob (p : Parameters) (H : O1UniformProbInputAll p) :
    O1UniformInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ G hG η hη
  exact H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ 0 G le_rfl
    (o1realsplit_probAt_of_perRealAt hG 0) η hη

end PositiveQMetric

#print axioms PositiveQMetric.o1realsplit_leaves_le_marks
#print axioms PositiveQMetric.o1realsplit_slack
#print axioms PositiveQMetric.o1realsplit_target
#print axioms PositiveQMetric.o1realsplit_probAt_of_perRealAt
#print axioms PositiveQMetric.o1realsplit_prob_of_perReal
#print axioms PositiveQMetric.o1realsplit_uniform_of_prob
