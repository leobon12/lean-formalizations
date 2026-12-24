import ChargeContinuity.SkelPDef
import ChargeContinuity.SkelSDef

/-!
# Common words of Section 4 (`StD1` to `StD9`)

| notation | Lean |
|---|---|
| the standing hypothesis of Sections 4 to 8: family, compact interval `[a,b]`, `β`, (low) with one `θ` and (up) with one `R` at every `t ∈ I` ("`sup_I R_t < ∞`", `StC11`) | `IsWork K χ D a b β θ R p₀ p₁` (`SkelPDef`) |
| the field `h` with the sphere pin, or with a smooth pin at `(0,1)` | `nf S ν`, `ν : Nm d`, `ν = .sph` or `.pin η` |
| lengths along a path which may be weighted, or belong to a metric changed elsewhere | a nondecreasing `ℓ`, the length up to time `s`; `IsRun D E F K P ℓ s₀ s₁` |
| `T_i(P;x)` for such lengths | `rspan P ℓ s₀ s₁ B`, `B` a closed ball |
| cone with vertex `x`, axis `e`, aperture `κ` | `Cone x e κ` |
| the data `w_B, P, p` and the pin of (4.8) | `IsCal b₁ w Pw p η` |
| `Z_t`, (4.8), and its optimizing paths | `Zt M w Pw`, `IsOpt M w Pw P u v` |
| `E log Z_t = 0` on `I`, (4.11) | `IsCalib K D w Pw η a b` |
| the family `κ_t D_t` | `scalF κ D` (`SkelSDef`) |
| `g(O·)`; the field of the trial ball `O(B(o,r))` with its own pin; its unit | `rotF O g`; `pinF η (rotF O g) o r`; `unitS η χ t (rotF O g) o r` |

`IsWork` is stable under `D_t ↦ κ_t D_t` with `κ_t ∈ [1/C,C]` (then `θ/C`, `CR`), so everything stated under `IsWork` holds in the units of Section 2 and in the units `E log Z_t = 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (affineComp ofCont ann annCl)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ}

/-! ### The standing hypothesis (`IsWork` of `SkelPDef`) -/

section Work
variable [NeZero d] {K : NoiseKernel d}

/-- **From `StC11`**: in the units of Section 2, with `R_t(β) < R` for all `t ∈ I`, the standing hypothesis holds with `θ = 1` -/
theorem isWork_of_unit {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {a b β R p₀ p₁ : ℝ} (hD : IsFam K χ D) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 ≤ β) (hβ' : β < √(2 * d))
    (hq : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, c ≤ chg χ t + β) (hI : IsUnit2 K D (Icc a b) p₀) (hR : ∀ t ∈ Icc a b, Rq K χ D β p₁ t < ENNReal.ofReal R) : IsWork K χ D a b β 1 R p₀ p₁ :=
  ⟨ha, hab, hD, hβ, hβ', hq, fun t ht => IsSimData.single hI ht (hR t ht)⟩

end Work

/-! ### The working field -/

/-- the additive constant of the field (`IsWorkField` of `SkelPDef` is the case `.sph` or `.pin (pinA d)`, `IsWorkField.exists_nf`): average zero on the unit sphere, or against a smooth density -/
inductive Nm (d : ℕ) | sph | pin (η : PinDensity (Space d))

/-- **The working field**: `h`, or `h - ⟨h,η⟩` (the field pinned at `(0,1)`) -/
def nf [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : Nm d → Ω → Distr d
  | .sph => S.h
  | .pin η => fun ω => pinF η (S.h ω) 0 1

theorem IsWorkField.exists_nf [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {g : Ω → Distr d} (h : IsWorkField S g) : ∃ ν : Nm d, (ν = .sph ∨ ν = .pin (pinA d)) ∧ g = nf S ν := by
  rcases h with h | h
  exacts [⟨.sph, Or.inl rfl, h⟩, ⟨.pin (pinA d), Or.inr rfl, h⟩]

/-- `g(O·)` for a linear isometry `O` -/
def rotF (O : Space d ≃ₗᵢ[ℝ] Space d) (g : Distr d) : Distr d := AllChargeCovariance.compDist (AllChargeCovariance.ST.isoDiffeo O) g

/-! ### Paths with a length function -/

/-- **A guarded path.** `ℓ s` is "the length of `P` up to the time `s`", for some length which is known only near `E` and `F`: on arcs in `E` it is at least the `D`-length, and between two contacts with `E` it is at most `K` times the `D`-cost of a connection in `F`.
Nothing is said about `P` and `ℓ` elsewhere, except that `P` is Euclidean continuous and `ℓ` is nondecreasing.

* A `K`-quasigeodesic in `F`: `ℓ` = arclength, `E = F` (`IsQGeo.isRun`).
* A path which minimizes a weighted length `ω·D`, with `ω/ω(x) ∈ [1/2,2]` on `F`: `ℓ = 2ω(x)⁻¹ ∫ω ds`, `K = 4`; if it is minimizing only up to the factor `2`: `K = 8`.
* A path which minimizes for a field changed outside `F`: same `ℓ`. -/
structure IsRun (D : ExtMetric (Space d)) (E F : Set (Space d)) (K : ℝ) (P : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop where
  le : s₀ ≤ s₁
  cont : ContinuousOn P (Icc s₀ s₁)
  mono : MonotoneOn ℓ (Icc s₀ s₁)
  arc : ∀ s s', s₀ ≤ s → s ≤ s' → s' ≤ s₁ → MapsTo P (Icc s s') E → IsPath D P s s' ∧ D.len P s s' ≤ ENNReal.ofReal (ℓ s' - ℓ s)
  cmp : ∀ s s', s₀ ≤ s → s ≤ s' → s' ≤ s₁ → P s ∈ E → P s' ∈ E → ENNReal.ofReal (ℓ s' - ℓ s) ≤ ENNReal.ofReal K * intDist D F (P s) (P s')

/-- a path of finite length restricts to every subinterval -/
theorem IsPath.sub {D : ExtMetric (Space d)} {P : ℝ → Space d} {u v s t : ℝ} (h : IsPath D P u v) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) : IsPath D P s t :=
  ⟨⟨hst, h.curve.2.mono (Icc_subset_Icc hs ht)⟩, ne_top_of_le_ne_top h.finite (eVariationOn.mono _ (Icc_subset_Icc hs ht))⟩

/-- arclength differences -/
theorem IsPath.len_sub {D : ExtMetric (Space d)} {P : ℝ → Space d} {u v s t : ℝ} (h : IsPath D P u v) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) :
    ENNReal.ofReal ((D.len P u t).toReal - (D.len P u s).toReal) = D.len P s t := by
  have h1 := (h.sub le_rfl hs (hst.trans ht)).finite
  have h2 := (h.sub hs hst ht).finite
  rw [← D.len_add P hs hst, ENNReal.toReal_add h1 h2, add_sub_cancel_left, ENNReal.ofReal_toReal h2]

/-- a quasigeodesic in `F` is a guarded path, with its arclength -/
theorem IsQGeo.isRun {D : ExtMetric (Space d)} {F : Set (Space d)} {K : ℝ} {P : ℝ → Space d} {u v : ℝ} (h : IsQGeo D F K P u v) (hP : ContinuousOn P (Icc u v)) :
    IsRun D F F K P (fun s => (D.len P u s).toReal) u v where
  le := h.curve.1
  cont := hP
  mono := fun _ hs _ ht hst => ENNReal.toReal_mono (h.toIsPath.sub le_rfl ht.1 ht.2).finite (eVariationOn.mono _ (Icc_subset_Icc le_rfl hst))
  arc := fun _ _ hs hst ht _ => ⟨h.toIsPath.sub hs hst ht, (h.toIsPath.len_sub hs hst ht).ge⟩
  cmp := fun s s' hs hst ht h1 h2 => (h.toIsPath.len_sub hs hst ht).trans_le (h.bound s s' hs hst ht h1 h2)

/-- fewer arcs, more competitors in the comparison: a weaker statement -/
theorem IsRun.mono_sets {D : ExtMetric (Space d)} {E E' F F' : Set (Space d)} {K K' : ℝ} {P : ℝ → Space d} {ℓ : ℝ → ℝ} {s₀ s₁ : ℝ} (h : IsRun D E F K P ℓ s₀ s₁) (hE : E' ⊆ E) (hF : F' ⊆ F) (hK : K ≤ K') :
    IsRun D E' F' K' P ℓ s₀ s₁ :=
  ⟨h.le, h.cont, h.mono, fun s s' h1 h2 h3 h4 => h.arc s s' h1 h2 h3 (h4.mono_right hE), fun s s' h1 h2 h3 h4 h5 => (h.cmp s s' h1 h2 h3 (hE h4) (hE h5)).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hK) (LQGMetric.MetricGeometry.internalEDist_anti (image_mono hF) _ _))⟩

open Classical in
/-- **`T(B)`**: the length between the first and the last visit to `B`; `0` without a visit -/
def rspan (P : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ) (B : Set (Space d)) : ℝ := if (visits P s₀ s₁ B).Nonempty then ℓ (sSup (visits P s₀ s₁ B)) - ℓ (sInf (visits P s₀ s₁ B)) else 0

theorem rspan_empty (P : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ) : rspan P ℓ s₀ s₁ ∅ = 0 := by
  classical exact ite_eq_right (by rintro ⟨s, hs⟩; exact hs.2)

/-- the first and the last visit are in the time interval, in this order -/
theorem visits_bounds {P : ℝ → Space d} {s₀ s₁ : ℝ} {B : Set (Space d)} (hn : (visits P s₀ s₁ B).Nonempty) :
    s₀ ≤ sInf (visits P s₀ s₁ B) ∧ sInf (visits P s₀ s₁ B) ≤ sSup (visits P s₀ s₁ B) ∧ sSup (visits P s₀ s₁ B) ≤ s₁ :=
  ⟨le_csInf hn fun _ h => h.1.1, csInf_le_csSup hn ⟨s₀, fun _ h => h.1.1⟩ ⟨s₁, fun _ h => h.1.2⟩, csSup_le hn fun _ h => h.1.2⟩

theorem rspan_nonneg {P : ℝ → Space d} {ℓ : ℝ → ℝ} {s₀ s₁ : ℝ} (hℓ : MonotoneOn ℓ (Icc s₀ s₁)) (B : Set (Space d)) : 0 ≤ rspan P ℓ s₀ s₁ B := by
  unfold rspan
  split_ifs with hn
  · obtain ⟨h1, h2, h3⟩ := visits_bounds hn
    exact sub_nonneg.2 (hℓ ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2)
  · exact le_rfl

/-- nested balls: `T_i ≤ T_{i-1}` -/
theorem rspan_mono {P : ℝ → Space d} {ℓ : ℝ → ℝ} {s₀ s₁ : ℝ} (hℓ : MonotoneOn ℓ (Icc s₀ s₁)) {B B' : Set (Space d)} (h : B ⊆ B') : rspan P ℓ s₀ s₁ B ≤ rspan P ℓ s₀ s₁ B' := by
  by_cases hn : (visits P s₀ s₁ B).Nonempty
  · have hsub : visits P s₀ s₁ B ⊆ visits P s₀ s₁ B' := fun s hs => ⟨hs.1, h hs.2⟩
    have hn' := hn.mono hsub
    obtain ⟨h1, h2, h3⟩ := visits_bounds hn
    obtain ⟨h1', h2', h3'⟩ := visits_bounds hn'
    have e1 : sInf (visits P s₀ s₁ B') ≤ sInf (visits P s₀ s₁ B) := csInf_le_csInf ⟨s₀, fun _ h => h.1.1⟩ hn hsub
    have e2 : sSup (visits P s₀ s₁ B) ≤ sSup (visits P s₀ s₁ B') := csSup_le_csSup ⟨s₁, fun _ h => h.1.2⟩ hn hsub
    rw [rspan, rspan, ite_eq_left hn, ite_eq_left hn']
    exact sub_le_sub (hℓ ⟨h1.trans h2, h3⟩ ⟨h1'.trans h2', h3'⟩ e2) (hℓ ⟨h1', h2'.trans h3'⟩ ⟨h1, h2.trans h3⟩ e1)
  · rw [rspan, ite_eq_right hn]; exact rspan_nonneg hℓ _

/-- the span is at most the whole length -/
theorem rspan_le {P : ℝ → Space d} {ℓ : ℝ → ℝ} {s₀ s₁ : ℝ} (h0 : s₀ ≤ s₁) (hℓ : MonotoneOn ℓ (Icc s₀ s₁)) (B : Set (Space d)) : rspan P ℓ s₀ s₁ B ≤ ℓ s₁ - ℓ s₀ := by
  refine (rspan_mono hℓ (subset_univ B)).trans_eq ?_
  rw [rspan, visits_univ, csInf_Icc h0, csSup_Icc h0, ite_eq_left (nonempty_Icc.2 h0)]

/-- for the arclength it is the span `spn` of `SkelDef` -/
theorem rspan_len {D : ExtMetric (Space d)} {P : ℝ → Space d} {u v : ℝ} (h : IsPath D P u v) (B : Set (Space d)) : ENNReal.ofReal (rspan P (fun s => (D.len P u s).toReal) u v B) = spn D P u v B := by
  unfold rspan spn
  split_ifs with hn
  · obtain ⟨h1, h2, h3⟩ := visits_bounds hn
    exact h.len_sub h1 h2 h3
  · exact ENNReal.ofReal_zero

/-! ### Cones -/

/-- the closed cone with vertex `x`, axis `e` (`‖e‖ = 1`) and aperture `κ` -/
def Cone (x e : Space d) (κ : ℝ) : Set (Space d) := {z | ∃ s : ℝ, 0 ≤ s ∧ ‖z - x - s • e‖ ≤ κ * s}

theorem vertex_mem_cone (x e : Space d) (κ : ℝ) : x ∈ Cone x e κ := ⟨0, le_rfl, by simp⟩

/-! ### The local scalar, (4.8) -/

section Zt
variable [NeZero d]

/-- the data of the experiment: the weight `w` on the unit ball with `w = 1` on the half ball and `w = (1-|z|)^{-p}` near the sphere, `p > P > b₁ + 1`, a pin inside the ball; `w` is radial, so that rotated trials use the same `w` -/
structure IsCal (b₁ : ℝ) (w : Space d → ℝ) (Pw p : ℝ) (η : PinDensity (Space d)) : Prop where
  weight : IsBdyWeight (Metric.ball 0 1) w p (Metric.closedBall 0 (1 / 2))
  radial : ∀ x y : Space d, ‖x‖ = ‖y‖ → w x = w y
  lower : b₁ + 1 < Pw
  upper : Pw < p
  pin : tsupport η.toFun ⊆ Metric.ball 0 1

/-- **`Z = inf (w_B·D)(x,y;B) / (y₁ - x₁)^P`** over `x, y ∈ B` with `x₁ < y₁`, (4.8); `B` is the unit ball, the first coordinate has the index `0` -/
def Zt (M : ExtMetric (Space d)) (w : Space d → ℝ) (Pw : ℝ) : ℝ≥0∞ :=
  ⨅ (x : Space d) (y : Space d) (_ : x ∈ Metric.ball (0 : Space d) 1 ∧ y ∈ Metric.ball (0 : Space d) 1 ∧ x 0 < y 0), wdist M w (Metric.ball 0 1) x y / ENNReal.ofReal ((y 0 - x 0) ^ Pw)

/-- **an optimizing path** `γ` of `Z`, from `p₋ = P u` to `p₊ = P v` -/
structure IsOpt (M : ExtMetric (Space d)) (w : Space d → ℝ) (Pw : ℝ) (P : ℝ → Space d) (u v : ℝ) : Prop extends IsPath M P u v where
  mapsTo : MapsTo P (Icc u v) (Metric.ball 0 1)
  lt : P u 0 < P v 0
  attained : wlen M w P u v = Zt M w Pw * ENNReal.ofReal ((P v 0 - P u 0) ^ Pw)

/-- `Z` is a lower bound for every pair -/
theorem Zt_mul_le (M : ExtMetric (Space d)) (w : Space d → ℝ) (Pw : ℝ) {x y : Space d} (hx : x ∈ Metric.ball (0 : Space d) 1) (hy : y ∈ Metric.ball (0 : Space d) 1) (h : x 0 < y 0) :
    Zt M w Pw * ENNReal.ofReal ((y 0 - x 0) ^ Pw) ≤ wdist M w (Metric.ball 0 1) x y := by
  have h1 : 0 < (y 0 - x 0) ^ Pw := Real.rpow_pos_of_pos (sub_pos.2 h) _
  exact ENNReal.mul_le_of_le_div (iInf₂_le_of_le x y (iInf_le _ ⟨hx, hy, h⟩))

/-- **`E log Z_t = 0`** for all `t ∈ [a,b]`, (4.11), for the field pinned by `η` -/
def IsCalib (K : NoiseKernel d) (D : ℝ → Distr d → LSCMetric (Space d)) (w : Space d → ℝ) (Pw : ℝ) (η : PinDensity (Space d)) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∫ ω, Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal ∂P = 0

end Zt

end ChargeContinuity.Skel
