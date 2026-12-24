import ChargeContinuity.SkelDef2

/-!
# Words for Section 5 (`StP1` to `StP7`), also for their users in Sections 6 to 8

| notation | Lean |
|---|---|
| "the standing situation from Section 4 on": Definition 1.1 for all `ψ > 0`, `I = [a,b]`, one `β` with `inf_I (q+β) > 0`, and (low), (up) at each single `t ∈ I` with ONE `θ` and ONE `R` (`StC11` and `StD7`) | `IsWork K χ D a b β θ R p₀ p₁` |
| "the field `h`": pinned on the unit sphere, or by the pin `pinA d` at `(0,1)` | `IsWorkField S g` |
| ball or round annulus | `IsDom U` |
| `U`, `w`, `p`, plateau `Pl`, compact `Kc ⊂ U` | `IsPen U w p Pl Kc` |
| `M_D(x,y) = (w·D)(x,y;U)` | `wdist D w U x y` |
| `P` is a minimizing path for `M_D` | `IsMin D w U P u v` |
| `P*`: from the last visit of `B̄(x,ρ)` before the first visit of `B̄(y,ρ)` to that visit | `IsTrim P u v ρ u' v'` |
| the test `𝓗(b')` at `(z,r)` in the original metrics | `HTestAt D E z r cap b'` (`HTestAt D E 0 1 = HTest D E`) |
| `P(𝓗(b')) ≥ 1 - p` for `D = D_t`, `E = D_s` | `HProb K D t s M b' p` |
| "a `D`-arm and an `E`-arm of the band `6r, 7r` are `E`-joined at `w`-cost `≤ η ℓ_E + B ℓ_D`" | `MixLvl D E w V z r η B` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ}

/-! ### The standing situation -/

section Work
variable [NeZero d] {K : NoiseKernel d}

/-- **The standing situation from Section 4 on.** One `θ` and one `R` serve every single parameter `t ∈ I` (not all parameters at once). After the change of units of `StD7` this still holds, with other `θ`, `R`. No calibration is asked: Section 5 does not use `E log Z = 0`. -/
structure IsWork (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R p₀ p₁ : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ b
  fam : IsFam K χ D
  beta_nonneg : 0 ≤ β
  beta_lt : β < √(2 * d)
  charge : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, c ≤ chg χ t + β
  data : ∀ t ∈ Icc a b, IsSimData K χ D β (Icc a b) {t} θ R p₀ p₁

theorem IsWork.pos_of_mem {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {a b β θ R p₀ p₁ t : ℝ} (h : IsWork K χ D a b β θ R p₀ p₁) (ht : t ∈ Icc a b) : 0 < t := h.pos.trans_le ht.1

/-- weaker numbers are allowed -/
theorem IsWork.mono {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {a b β θ R p₀ p₁ p₀' p₁' : ℝ} (h : IsWork K χ D a b β θ R p₀ p₁) (h0 : p₀ ≤ p₀') (h1 : p₁ ≤ p₁') : IsWork K χ D a b β θ R p₀' p₁' :=
  { h with data := fun t ht => { h.data t ht with
      low := Low.mono (h.data t ht).low Subset.rfl le_rfl h0
      up := Up.mono (h.data t ht).up Subset.rfl le_rfl h1 } }

/-- **The field of Sections 4 to 8**: `h` pinned on the unit sphere (Section 8), or by the pin `pinA d` at `(0,1)` (Sections 6, 7) -/
def IsWorkField {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d) : Prop := g = S.h ∨ g = fun ω => pinF (pinA d) (S.h ω) 0 1

end Work

/-! ### Domains, weights, minimizing paths -/

/-- a ball, or a round annulus -/
def IsDom (U : Set (Space d)) : Prop := (∃ (z : Space d) (r : ℝ), 0 < r ∧ U = Metric.ball z r) ∨ ∃ (z : Space d) (r a b : ℝ), 0 < r ∧ 0 < a ∧ a < b ∧ U = oband .round z r a b

/-- `U`, the weight `w` as in (1.3) with the exponent `p` and the plateau `Pl`, and a compact `Kc ⊂ U` for the end points. `Kc` need not be in the plateau. -/
structure IsPen (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)) : Prop where
  dom : IsDom U
  weight : IsBdyWeight U w p Pl
  compact : IsCompact Kc
  subset : Kc ⊆ U

/-- **`P` is a minimizing path for `M_D = (w·D)(·,·;U)`** between its ends -/
structure IsMin (D : ExtMetric (Space d)) (w : Space d → ℝ) (U : Set (Space d)) (P : ℝ → Space d) (u v : ℝ) : Prop extends IsPath D P u v where
  mapsTo : MapsTo P (Icc u v) U
  eq : wlen D w P u v = wdist D w U (P u) (P v)

/-- **`P*`**: `v'` is the first visit to `B̄(P(v),ρ)`, `u'` the last visit to `B̄(P(u),ρ)` before `v'`. -/
structure IsTrim (P : ℝ → Space d) (u v ρ u' v' : ℝ) : Prop where
  left : u ≤ u'
  le : u' ≤ v'
  right : v' ≤ v
  near_right : ‖P v' - P v‖ ≤ ρ
  far_right : ∀ s, u ≤ s → s < v' → ρ < ‖P s - P v‖
  near_left : ‖P u' - P u‖ ≤ ρ
  far_left : ∀ s, u' < s → s ≤ v' → ρ < ‖P s - P u‖

/-- the trimmed path always exists. (If the ends are closer than `ρ` it is one point.) -/
theorem exists_trim {P : ℝ → Space d} {u v ρ : ℝ} (huv : u ≤ v) (hP : ContinuousOn P (Icc u v)) (hρ : 0 ≤ ρ) : ∃ u' v', IsTrim P u v ρ u' v' := by
  have hcl : ∀ (y : Space d) {a b : ℝ}, Icc a b ⊆ Icc u v → IsCompact {s | s ∈ Icc a b ∧ ‖P s - y‖ ≤ ρ} := fun y a b hab =>
    isCompact_Icc.of_isClosed_subset (((((hP.mono hab).sub continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)) fun s hs => hs.1
  obtain ⟨v', hv', hmin⟩ := (hcl (P v) Subset.rfl).exists_isLeast ⟨v, right_mem_Icc.2 huv, by simpa using hρ⟩
  have hsub : Icc u v' ⊆ Icc u v := Icc_subset_Icc le_rfl hv'.1.2
  obtain ⟨u', hu', hmax⟩ := (hcl (P u) hsub).exists_isGreatest ⟨u, left_mem_Icc.2 hv'.1.1, by simpa using hρ⟩
  refine ⟨u', v', hu'.1.1, hu'.1.2, hv'.1.2, hv'.2, fun s hs hs' => ?_, hu'.2, fun s hs hs' => ?_⟩
  · by_contra h
    exact absurd (hmin ⟨⟨hs, hs'.le.trans hv'.1.2⟩, not_lt.1 h⟩) (not_le.2 hs')
  · by_contra h
    exact absurd (hmax ⟨⟨hu'.1.1.trans hs.le, hs'⟩, not_lt.1 h⟩) (not_le.2 hs)

/-! ### The annular test at `(z,r)` -/

/-- **`𝓗(b')` at `(z,r)`** in the metrics `D`, `E` themselves; `cap` is the absolute bound for the length of the parent. -/
def HTestAt (D E : ExtMetric (Space d)) (z : Space d) (r cap b' : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ), IsArm .round D z r (1 / 2) 3 P u v → IsQGeo D (oband .round z r (1 / 4) 4) 2 P u v → D.len P u v ≤ ENNReal.ofReal cap →
    ∀ s t, u ≤ s → s ≤ t → t ≤ v → IsArm .round D z r 1 2 P s t → intDist E (oband .round z r (1 / 4) 4) (P s) (P t) ≤ ENNReal.ofReal b' * D.len P s t

theorem hTestAt_unit (D E : ExtMetric (Space d)) (cap b' : ℝ) : HTestAt D E 0 1 cap b' ↔ HTest D E cap b' := Iff.rfl

theorem HTestAt.mono {D E : ExtMetric (Space d)} {z : Space d} {r cap cap' b b' : ℝ} (h : HTestAt D E z r cap b) (hM : cap' ≤ cap) (hb : b ≤ b') : HTestAt D E z r cap' b' := fun P u v h1 h2 h3 s t hs hst ht h4 =>
  (h P u v h1 h2 (h3.trans (ENNReal.ofReal_le_ofReal hM)) s t hs hst ht h4).trans (by gcongr)

section Prob
variable [NeZero d] {K : NoiseKernel d}

/-- **`P(𝓗(b')) ≥ 1 - p`** for the pair `D = D_t`, `E = D_s` and the field pinned at `(0,1)`; `M` is the cap. It is asked for every noise; by `StP3` one noise is enough. -/
def HProb (K : NoiseKernel d) (D : ℝ → Distr d → LSCMetric (Space d)) (t s M b' p : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p fun ω => HTest (D t (pinF (pinA d) (S.h ω) 0 1)).toExtMetric (D s (pinF (pinA d) (S.h ω) 0 1)).toExtMetric M b'

theorem HProb.mono {D : ℝ → Distr d → LSCMetric (Space d)} {t s M M' b b' p p' : ℝ} (h : HProb K D t s M b p) (hM : M' ≤ M) (hb : b ≤ b') (hp : p ≤ p') : HProb K D t s M' b' p' :=
  fun S => ((h S).mono fun _ h1 => h1.mono hM hb).le hp

/-- extreme case: one parameter, `b' = 1` -/
theorem hProb_self (D : ℝ → Distr d → LSCMetric (Space d)) (t M : ℝ) : HProb K D t t M 1 0 := fun S => by
  simp [Off, hTest_self]

end Prob

/-! ### One level of the rough comparison -/

/-- **A mixed level**: every `D`-arm `P` and every `E`-arm `Q` of the closed band of radii `6r`, `7r` about `z` are joined, at points on them, by an `E`-path in `V` of `w`-length `≤ η ℓ_E + B ℓ_D`, `ℓ_E`, `ℓ_D` the `w`-lengths of the arms. -/
def MixLvl (D E : ExtMetric (Space d)) (w : Space d → ℝ) (V : Set (Space d)) (z : Space d) (r η B : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ) (Q : ℝ → Space d) (u' v' : ℝ), IsArm .round D z r 6 7 P u v → IsArm .round E z r 6 7 Q u' v' →
    ∃ q ∈ Icc u v, ∃ q' ∈ Icc u' v', wdist E w V (P q) (Q q') ≤ ENNReal.ofReal η * wlen E w Q u' v' + ENNReal.ofReal B * wlen D w P u v

theorem MixLvl.mono {D E : ExtMetric (Space d)} {w : Space d → ℝ} {V : Set (Space d)} {z : Space d} {r η η' B B' : ℝ} (h : MixLvl D E w V z r η B) (hη : η ≤ η') (hB : B ≤ B') : MixLvl D E w V z r η' B' := fun P u v Q u' v' h1 h2 => by
  obtain ⟨q, hq, q', hq', h3⟩ := h P u v Q u' v' h1 h2
  exact ⟨q, hq, q', hq', h3.trans (by gcongr)⟩

end ChargeContinuity.Skel
