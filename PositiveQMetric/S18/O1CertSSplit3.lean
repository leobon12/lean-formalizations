import PositiveQMetric.S18.O1Robust

/-!
# O1-Geo, round 4: splitting `O1BuildSlackInput` into the per-realization construction and the uniformity

`O1BuildSlackInput` (`S18/O1Robust.lean`) asks, for every failure probability `η`, for a geometry and then
deterministic constants `Λ, κ` such that, at every capped level `j` and centre `z`, the event
"marks ∩ scale, and no `Λ`-bounded template has a certificate with slack at `2κ` and carrier margin `rκ`" has
probability at most `η`. Lemma 13.28 (paper 4144–4170) proves this in two separate steps, and this file states them
as exactly two named Props.

* **(a) `O1PerRealInputAll` — the per-realization construction** (4144–4160). For each input there is a geometry
  such that, for each `σ ≥ σR`, `β > 0`, capped level `j` and centre `z`, *almost surely on marks ∩ scale* some
  bounded template has a certificate with slack and carrier margin. `Λ` and `κ` depend on the realization
  ("All its upper costs are finite; no bound … is required", 4148–4149). This is S16's frame through the marks,
  O1-Geo's deterministic core `o1geo_cert_of_profile`, Lemma 13.23's ports and Lemma 13.12's charts.
* **(b) `O1UniformInputAll` — the uniformity in `j` and `z`** (4160–4170). For a geometry at which (a) holds, and
  every `η > 0`, `σ ≥ σR`, `β > 0`, there are deterministic `Λ, κ` with failure at most `η` at every capped level
  and every centre. The route is translation invariance for `z`. For `j`, it is the paper's compactness argument:
  * tightness of the recentred configurations across capped levels;
  * S17's persistence of one fixed certificate under convergence (`S17/Persistence.lean`, Lemma 13.25);
  * Lemma 13.27's finite prefix (`sequential_finite_prefix`, with `finite_signed_profiles_uniform` its packaged
    form).

`o1split3_slack : (a) → (b) → O1BuildSlackInputAll` is proved, and `o1split3_target` gives field 4's target
`O1CertInputC7rS` through `o1robust_target`. The geometry is chosen once, before `η`, so one geometry from (a) serves
every `η` in (b).

**Faithfulness and truth.**
* (a) is exactly the per-realization half of `O1BuildSlackInput`: the same events and the same certificate clause,
  with `∃ Λ κ` moved inside the realization. At one geometry it follows from the uniform clause at every `η`
  (`o1split3_perReal_of_uniform`, proved: take `η = 1/(n+1)`).
* (b) is an implication, and its conclusion is `O1BuildSlackInput`'s uniform clause at the given geometry. Its
  hypothesis is (a)'s clause **for the same pair**.
  - (a) is stated for the field-measurable rules `D`, `E`. A subsequential limit of recentred configurations need
    not be such a rule, so (b)'s proof cannot apply its hypothesis to the limit. It has to rerun the construction on
    the limit configuration, as the paper does: "the preceding construction applies to any such compact class",
    4160.
  - (b) is true by the paper's argument at any geometry where the construction applies. Through its hypothesis it
    is used only at geometries where (a) holds for this pair at every capped level.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-- **The geometry of the slack input** (the existential prefix of `O1BuildSlackInput`): the gate shift `v` at
cubical radius `r₀·64^J`, kept `θa` inside the template's annulus `(a_f, b_f)`; the marks' thinning `ρ'`; the `m`
mark boxes at unit offsets `u`, of relative radius `θb`; and the scale threshold `σR`. -/
structure O1SlackGeom (d : ℕ) (K₀ : T18C7Consts) where
  θa : ℝ
  r₀ : ℝ
  v : ℤ → Space d
  ρ' : ℝ
  m : ℕ
  u : Fin m → Space d
  θb : ℝ
  σR : ℤ
  hθa : 0 < θa
  hlo : K₀.a_f + θa < r₀
  hhi : r₀ + θa < K₀.b_f
  hv : ∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J
  hρ0 : 0 < ρ'
  hρ1 : ρ' < 1
  hθb : 0 < θb

/-- **The certified set at `(Λ, κ)`**: a `Λ`-bounded template, placed at `(z + v (j+σ), 64^(j+σ))`, has a
certificate with slack at `2κ`, carrier margin `64^(j+σ)·κ`, and a continuous recentred `D`. This is the set whose
complement `O1BuildSlackInput` bounds. -/
def o1slackGood (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) (Λ κ : ℝ) : Set (Distribution p.d) :=
  {h | ∃ (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
      (cert : S17.WallCertificate (Space p.d)) (eX : Set (Space p.d × Space p.d)),
    O1TplBnd K₀ Λ τ ∧
    O1RealCertWith D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
      (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h cert eX ∧
    O1RobustSlack cert p.ξ.1 (2 * κ) ∧
    {x | ∃ y ∈ cert.Z, cubicalRadius (x - y) ≤ (64 : ℝ) ^ (j + σ) * κ} ⊆
      cert.Lin ∪ ⋃ i, cert.leafHole i ∧
    Continuous (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric.val}

/-- The good event of the slack input at a geometry: marks ∩ scale at `(σ, β, z, j)`. -/
def o1slackEvent (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev b₂ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) : Set (Distribution p.d) :=
  o1pMarks p D E c ARev G.ρ' b₂ (o1placedCen G.v G.u) G.θb σ z j ∩
    o1certsScaleEvent p E c (o1placedCen G.v G.u) G.θb β σ (z + G.v (j + σ)) z j

/-- **(a) at one input and geometry — the per-realization construction** (Lemma 13.28, 4144–4160): for every
`σ ≥ σR`, `β > 0`, capped level `j` and centre `z`, almost surely on marks ∩ scale there are `Λ, κ > 0` (depending
on the realization) at which the realization is certified. -/
def O1PerRealAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) : Prop :=
  ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
      {h | ∀ Λ κ : ℝ, 0 < Λ → 0 < κ → h ∉ o1slackGood p D E c c₁ K₀ G.v σ j z Λ κ}) = 0

/-- **(b) at one input, geometry and `η` — the uniformity** (Lemma 13.28, 4160–4170): deterministic `Λ, κ > 0`,
after `σ` and `β`, with failure at most `η` at every capped level and every centre. -/
def O1UniformAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) : Prop :=
  ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
    ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
        {h | h ∉ o1slackGood p D E c c₁ K₀ G.v σ j z Λ κ}) ≤ ENNReal.ofReal η

/-- **(a) — the per-realization construction, for every input of field 4's O1 gate**: a geometry (chosen after the
pair, the profile, the cap parameters, the range, `c₁` and `K₀`) at which `O1PerRealAt` holds. -/
def O1PerRealInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∃ G : O1SlackGeom p.d K₀, O1PerRealAt p D E c c₁ ARev pRev b₂ G

/-- **(b) — the uniformity in `j` and `z`, for every input of field 4's O1 gate**: at every geometry where the
per-realization construction holds for the pair, the failure is uniformly small at deterministic `Λ, κ`. -/
def O1UniformInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ G : O1SlackGeom p.d K₀, O1PerRealAt p D E c c₁ ARev pRev b₂ G →
    ∀ η : ℝ, 0 < η → O1UniformAt p D E c c₁ ARev pRev b₂ η G

/-- The uniform clause at a geometry is `O1BuildSlackInput` at that geometry. -/
theorem o1split3_slack_of_uniform {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (H : O1UniformAt p D E c c₁ ARev pRev b₂ η G) :
    O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀ := by
  refine ⟨G.θa, G.r₀, G.v, G.ρ', G.m, G.u, G.θb, G.σR, G.hθa, G.hlo, G.hhi, G.hv, G.hρ0, G.hρ1, G.hθb,
    fun σ hσ β hβ => ?_⟩
  obtain ⟨Λ, κ, hΛ, hκ, HC⟩ := H σ hσ β hβ
  exact ⟨Λ, κ, hΛ, hκ, fun j hj z => HC j hj z⟩

/-- **The reduction: (a) and (b) give `O1BuildSlackInputAll`.** -/
theorem o1split3_slack (p : Parameters) (Ha : O1PerRealInputAll p) (Hb : O1UniformInputAll p) :
    O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨G, hG⟩ := Ha hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  exact o1split3_slack_of_uniform G (Hb hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ G hG η hη)

/-- **(a) and (b) give the field-4 target** `O1CertInputC7rS` for every input of field 4's O1 gate. -/
theorem o1split3_target (p : Parameters) (Ha : O1PerRealInputAll p) (Hb : O1UniformInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1robust_target p (o1split3_slack p Ha Hb)

/-- **Faithfulness of (a)**: at a geometry where the uniform clause holds for every `η = 1/(n+1)`, the
per-realization clause holds. So (a) asks for no more than `O1BuildSlackInput` does at one geometry for all `η`. -/
theorem o1split3_perReal_of_uniform {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (H : ∀ n : ℕ, O1UniformAt p D E c c₁ ARev pRev b₂ (1 / ((n : ℝ) + 1)) G) :
    O1PerRealAt p D E c c₁ ARev pRev b₂ G := by
  intro σ hσ β hβ j hj z
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
  obtain ⟨Λ, κ, hΛ, hκ, HC⟩ := H n σ hσ β hβ
  refine le_trans (measure_mono ?_) ((HC j hj z).trans ?_)
  · rintro h ⟨hg, hn'⟩
    exact ⟨hg, hn' Λ κ hΛ hκ⟩
  · rw [zero_add]
    exact (ENNReal.ofReal_le_ofReal hn.le).trans (by rw [ENNReal.ofReal_coe_nnreal])

end PositiveQMetric

#print axioms PositiveQMetric.o1split3_slack_of_uniform
#print axioms PositiveQMetric.o1split3_slack
#print axioms PositiveQMetric.o1split3_target
#print axioms PositiveQMetric.o1split3_perReal_of_uniform
