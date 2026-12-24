import ChargeContinuity.StatementModification
import ChargeContinuity.Sep
import ChargeContinuity.A1
import StrongConfluence.NoiDefs
import StrongConfluence.TktShell
import StrongConfluence.LfpShift

/-!
# The common words, part 1

**Always present:** `d` with `[NeZero d]` and `2 ≤ d`, the kernel `K`, a family `D : ℝ → Distr d → LSCMetric (Space d)` with exponents `χ : ℝ → ℝ` and `IsFam K χ D`, a compact interval `Icc a b`, `0 < a`.
One noise `S : Setup K P` on a probability space in `Type` carries all fields.

| notation | Lean |
|---|---|
| `2^{-k}` | `msh k` |
| `E_j`, `𝒯` | `A1.Tow j`, `A1.InT Φ` (`A1`, with all closure rules: `InT.add`, `InT.comp`, …) |
| "off probability `p`, `A` holds" | `Off P p A`, i.e. `P {ω \| ¬ A ω} ≤ p`. `P` is an outer measure on all sets, so `A` need not be measurable; see `Off.exists_measurable` |
| `(D_ψ)`, `χ`, Definition 1.1 for all `ψ > 0` | `IsFam K χ D` |
| `q(t) = χ(t)/t` | `chg χ t` |
| `X`, `H_k(x)`, `X_k = X - H_k` | `S.Hfine ω`, `S.H 0 k x ω`, `Xk S k ω` |
| `h = X + G` | `S.h ω`, `G = S.G ω` |
| "`g = X` or `h`" | `IsXh S g` |
| `h_k(x)` | `smoothAvg φ g k x` (`StatementAssignment`) |
| `D_t(x,y;F)` for any set `F` | `NonposCharge.intDist D F x y`; it is `AllChargeCovariance.intDist` (`intDist_eq_acc`) |
| `D(A,B;F)` | `NonposCharge.intSetDist D F A B` |
| `u_k(t,x) = 2^{-kχ(t)} e^{tH_k(x)}` | `uk S χ k t x ω` |
| `m_{z,r}`, `s_t(z,r) = r^{χ(t)}e^{t m_{z,r}}`, the field pinned at `(z,r)` | `pinM η g z r`, `unitS η χ t g z r`, `pinF η g z r`; the pin `η` is a parameter, `pinA d` is the one used in Sections 4 to 7 |
| closed and open bands about `z`, radii `ra`, `rb`, round or for the maximum norm | `cband σ z r a b`, `oband σ z r a b`, `σ : Sh` |
| path of finite length | `IsPath D P u v` |
| arm of a band, cheapest arm | `IsArm σ D z r a b P u v`, `armCost σ D z r a b` |
| regular with data `(δ,H,k₀)`, `q = q(t)` | `RegPt φ g q δ H k₀ x` |
| `z_i(x)`, `r_i = A^{-i}` | `Sep.site w A n₂ i x`, `A ^ (-i)`, `i : ℤ`; `n₂` is the finest scale in use |
| `T_i(P;x)` | `Tspan D P u v w A n₂ i x`, a special case of `spn D P u v F` |
| `K`-quasigeodesic in `F` | `IsQGeo D F K P u v` |
| `∫_P w ds_D`, `(w·D)(x,y;U)` | `wlen D w P u v`, `wdist D w U x y` |
| weight `≥ 1`, `1` on the plateau, `d_U^{-p}` at `∂U` | `IsBdyWeight U w p Pl` |
| event, function of the noise near `F` below scale `r`, of `h\|_U` modulo constants | `Sep.Loc P (nearSigma S c F r) E`, `LocF P (…) f`; `restrictionSigma h U` |
| `T_X(D)`, (low), units of Section 2 | `TX D`, `Low K D T θ p₀`, `IsUnit2 K D I p₀` |

Part 2 (`SkelDef2.lean`): sites, edge costs, (up), good points, `R_t`; the annular test of Section 5.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (affineComp ofCont ann annCl)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLFPP.DGZ (cbox obox)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

/-! ### Numbers, growth class -/

/-- the mesh `2^{-k}` -/
def msh (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

theorem msh_pos (k : ℕ) : 0 < msh k := by unfold msh; positivity
@[simp] theorem msh_zero : msh 0 = 1 := pow_zero _
theorem msh_le_one (k : ℕ) : msh k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-! The growth class `𝒯` is `InT`, with all closure rules, in `A1` (`ChargeContinuity.A1`): nondecreasing `Φ : [1,∞) → [1,∞)` with `Φ(x) ≤ E_j(C x^C)`; only the values on `[1,∞)` matter. With several variables: `Φ` of their sum. -/

/-! ### "Off probability `p`" -/

section Off
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℝ} {A B : Ω → Prop}

/-- **"Off probability `p`, `A(ω)` holds"**: the set where `A` fails has (outer) measure at most `p`. `A` need not be measurable. All quantifiers over points, paths and scales are inside `A`. -/
def Off (P : Measure Ω) (p : ℝ) (A : Ω → Prop) : Prop := P {ω | ¬ A ω} ≤ ENNReal.ofReal p

theorem Off.mono (h : Off P p A) (hAB : ∀ ω, A ω → B ω) : Off P p B := (measure_mono fun ω (hω : ¬ B ω) => show ¬ A ω from fun hA => hω (hAB ω hA)).trans h
theorem Off.le (h : Off P p A) (hpq : p ≤ q) : Off P q A := h.trans (ENNReal.ofReal_le_ofReal hpq)

/-- null sets do not matter -/
theorem Off.of_ae (h : Off P p A) (hAB : ∀ᵐ ω ∂P, A ω → B ω) : Off P p B :=
  (measure_mono_ae (hAB.mono fun _ h1 (h2 : ¬ _) => mt h1 h2)).trans h

/-- union bound -/
theorem Off.and (h : Off P p A) (h' : Off P q B) (hp : 0 ≤ p) (hq : 0 ≤ q) : Off P (p + q) fun ω => A ω ∧ B ω := by
  rw [Off, ENNReal.ofReal_add hp hq]
  exact (measure_mono fun ω (hω : ¬ _) => by by_cases h1 : A ω; exacts [Or.inr fun h2 => hω ⟨h1, h2⟩, Or.inl h1]).trans ((measure_union_le _ _).trans (add_le_add h h'))

/-- union bound over a countable index set -/
theorem Off.all {ι : Type*} [Countable ι] {A : ι → Ω → Prop} {p : ι → ℝ} (h : ∀ i, Off P (p i) (A i)) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) : Off P (∑' i, p i) fun ω => ∀ i, A i ω := by
  rw [Off, ENNReal.ofReal_tsum_of_nonneg hp hs]
  refine (measure_mono fun ω (hω : ¬ _) => ?_).trans ((measure_iUnion_le fun i => {ω | ¬ A i ω}).trans (ENNReal.tsum_le_tsum h))
  obtain ⟨i, hi⟩ := not_forall.1 hω
  exact mem_iUnion.2 ⟨i, hi⟩

/-- probability `0`: almost surely -/
theorem off_zero : Off P 0 A ↔ ∀ᵐ ω ∂P, A ω := by rw [Off, ENNReal.ofReal_zero, nonpos_iff_eq_zero]; rfl

/-- `p ≥ 1` says nothing -/
theorem off_of_one_le [IsProbabilityMeasure P] (h : 1 ≤ p) (A : Ω → Prop) : Off P p A := prob_le_one.trans (ENNReal.one_le_ofReal.2 h)

/-- there is a measurable event of probability at least `1 - p` on which `A` holds -/
theorem Off.exists_measurable (h : Off P p A) : ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ ENNReal.ofReal p ∧ ∀ ω ∈ E, A ω :=
  ⟨(toMeasurable P {ω | ¬ A ω})ᶜ, (measurableSet_toMeasurable _ _).compl, by rw [compl_compl, measure_toMeasurable]; exact h,
    fun ω hω => by_contra fun h1 => hω (subset_toMeasurable P _ h1)⟩

theorem Off.real [IsProbabilityMeasure P] (h : Off P p A) (hp : 0 ≤ p) : P.real {ω | ¬ A ω} ≤ p := ENNReal.toReal_le_of_le_ofReal hp h
end Off

variable {d : ℕ}

/-! ### Paths, internal distances -/

/-- the internal distance of `NonposCharge` is the one of the main statements -/
theorem intDist_eq_acc (D : ExtMetric (Space d)) (F : Set (Space d)) (x y : Space d) : intDist D F x y = AllChargeCovariance.intDist D F x y := rfl

/-- **a path**: a `D`-continuous curve on `[u,v]`, `u ≤ v`, of finite `D`-length. For the metrics of a family it is Euclidean continuous. -/
structure IsPath (D : ExtMetric (Space d)) (P : ℝ → Space d) (u v : ℝ) : Prop where
  curve : D.IsCurve P u v
  finite : D.len P u v ≠ ∞

/-- **`P` is a `K`-quasigeodesic in `F`**: every subarc with ends in `F` has length at most `K` times the distance of its ends in `F`. The subarc may leave `F`. -/
structure IsQGeo (D : ExtMetric (Space d)) (F : Set (Space d)) (K : ℝ) (P : ℝ → Space d) (u v : ℝ) : Prop extends IsPath D P u v where
  bound : ∀ s t, u ≤ s → s ≤ t → t ≤ v → P s ∈ F → P t ∈ F → D.len P s t ≤ ENNReal.ofReal K * intDist D F (P s) (P t)

/-! ### Bands and arms -/

/-- the shape of a band: spheres of the Euclidean norm, or of the maximum norm -/
inductive Sh | round | cubic

/-- the norm of the shape -/
def gau : Sh → Space d → ℝ
  | .round, x => ‖x‖
  | .cubic, x => ‖WithLp.ofLp x‖

/-- the closed band `ra ≤ |x - z| ≤ rb` -/
def cband (σ : Sh) (z : Space d) (r a b : ℝ) : Set (Space d) := {x | r * a ≤ gau σ (x - z) ∧ gau σ (x - z) ≤ r * b}
/-- the open band `ra < |x - z| < rb` -/
def oband (σ : Sh) (z : Space d) (r a b : ℝ) : Set (Space d) := {x | r * a < gau σ (x - z) ∧ gau σ (x - z) < r * b}

theorem cband_round (z : Space d) (r a b : ℝ) : cband .round z r a b = annCl z (r * a) (r * b) := rfl
theorem oband_round (z : Space d) (r a b : ℝ) : oband .round z r a b = ann z (r * a) (r * b) := rfl

/-- **An arm of the band**: a path inside the closed band which joins its two boundary spheres, in either direction. -/
structure IsArm (σ : Sh) (D : ExtMetric (Space d)) (z : Space d) (r a b : ℝ) (P : ℝ → Space d) (u v : ℝ) : Prop extends IsPath D P u v where
  mapsTo : MapsTo P (Icc u v) (cband σ z r a b)
  ends : (gau σ (P u - z) = r * a ∧ gau σ (P v - z) = r * b) ∨ (gau σ (P u - z) = r * b ∧ gau σ (P v - z) = r * a)

theorem gau_le_iff (x : Space d) {r : ℝ} (hr : 0 ≤ r) : gau .cubic x ≤ r ↔ ∀ i, |x i| ≤ r := pi_norm_le_iff_of_nonneg hr
theorem gau_lt_iff (x : Space d) {r : ℝ} (hr : 0 < r) : gau .cubic x < r ↔ ∀ i, |x i| < r := pi_norm_lt_iff hr

/-- the cubic bands are the shells of `StrongConfluence` -/
theorem cband_cubic (z : Space d) {r a b : ℝ} (ha : 0 < r * a) (hb : 0 ≤ r * b) : cband .cubic z r a b = Nrm.cshl z r a b := by
  ext x
  have h1 : gau .cubic (x - z) ≤ r * b ↔ x ∈ cbox z (r * b) := gau_le_iff _ hb
  have h2 : gau .cubic (x - z) < r * a ↔ x ∈ obox z (r * a) := gau_lt_iff _ ha
  rw [Nrm.cshl, Set.mem_sdiff, ← h1, ← h2, not_lt]; exact and_comm

theorem oband_cubic (z : Space d) {r a b : ℝ} (ha : 0 ≤ r * a) (hb : 0 < r * b) : oband .cubic z r a b = Nrm.shl z r a b := by
  ext x
  have h1 : gau .cubic (x - z) < r * b ↔ x ∈ obox z (r * b) := gau_lt_iff _ hb
  have h2 : gau .cubic (x - z) ≤ r * a ↔ x ∈ cbox z (r * a) := gau_le_iff _ ha
  rw [Nrm.shl, Set.mem_sdiff, ← h1, ← h2, not_le]; exact and_comm

/-- a crossing of `StrongConfluence` is an arm -/
theorem IsArm.of_shCrossing {D : ExtMetric (Space d)} {z : Space d} {r a b : ℝ} {P : ℝ → Space d} {u v : ℝ} (ha : 0 < r * a) (hb : 0 < r * b)
    (h : Tkt.ShCrossing D z r a b P u v) : IsArm .cubic D z r a b P u v := by
  have hs : ∀ {x : Space d} {s : ℝ}, 0 < s → x ∈ lsph z s → gau .cubic (x - z) = s := fun {x s} hs hx =>
    le_antisymm ((gau_le_iff _ hs.le).2 hx.1) (not_lt.1 fun h1 => hx.2 ((gau_lt_iff (x - z) hs).1 h1))
  exact ⟨⟨h.curve, h.finite⟩, by rw [cband_cubic z ha hb.le]; exact h.mapsTo, Or.inl ⟨hs ha h.left, hs hb h.right⟩⟩

/-- the infimum of the lengths of the arms; `∞` if there is none -/
def armCost (σ : Sh) (D : ExtMetric (Space d)) (z : Space d) (r a b : ℝ) : ℝ≥0∞ := ⨅ (P : ℝ → Space d) (u : ℝ) (v : ℝ) (_ : IsArm σ D z r a b P u v), D.len P u v

/-- **"`P` and `Q` are joined, at points on them, inside `F`, at `E`-cost `≤ c`"** (the infimum over the paths in `F`; it need not be attained for open `F`) -/
def Join (E : ExtMetric (Space d)) (F : Set (Space d)) (P : ℝ → Space d) (u v : ℝ) (Q : ℝ → Space d) (u' v' : ℝ) (c : ℝ≥0∞) : Prop :=
  ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', intDist E F (P s) (Q s') ≤ c

/-! ### First and last visits -/

/-- the times in `[u,v]` at which `P` is in `F` -/
def visits (P : ℝ → Space d) (u v : ℝ) (F : Set (Space d)) : Set ℝ := {s | s ∈ Icc u v ∧ P s ∈ F}

open Classical in
/-- the length of `P` between the first and the last visit to `F`; `0` without a visit -/
def spn (D : ExtMetric (Space d)) (P : ℝ → Space d) (u v : ℝ) (F : Set (Space d)) : ℝ≥0∞ :=
  if (visits P u v F).Nonempty then D.len P (sInf (visits P u v F)) (sSup (visits P u v F)) else 0

/-- **`T_i(P;x)`**, `F = B̄(z_i(x), 5 r_i)`, `r_i = A^{-i}`, `z_i(x) = Sep.site w A n₂ i x` -/
def Tspan (D : ExtMetric (Space d)) (P : ℝ → Space d) (u v : ℝ) (w A : ℝ) (n₂ i : ℤ) (x : Space d) : ℝ≥0∞ := spn D P u v (Metric.closedBall (Sep.site w A n₂ i x) (5 * A ^ (-i)))

theorem spn_empty (D : ExtMetric (Space d)) (P : ℝ → Space d) (u v : ℝ) : spn D P u v ∅ = 0 := by
  classical exact ite_eq_right (by rintro ⟨s, hs⟩; exact hs.2)

/-- a larger set is visited longer: `T_i ≤ T_{i-1}` for nested balls -/
theorem spn_mono (D : ExtMetric (Space d)) (P : ℝ → Space d) (u v : ℝ) {F F' : Set (Space d)} (h : F ⊆ F') : spn D P u v F ≤ spn D P u v F' := by
  have hsub : visits P u v F ⊆ visits P u v F' := fun s hs => ⟨hs.1, h hs.2⟩
  have hb : BddBelow (visits P u v F') := ⟨u, fun _ hs => hs.1.1⟩
  have ha : BddAbove (visits P u v F') := ⟨v, fun _ hs => hs.1.2⟩
  unfold spn
  by_cases hn : (visits P u v F).Nonempty
  · rw [ite_eq_left hn, ite_eq_left (hn.mono hsub)]
    exact eVariationOn.mono _ (Icc_subset_Icc (csInf_le_csInf hb hn hsub) (csSup_le_csSup ha hn hsub))
  · rw [ite_eq_right hn]; exact bot_le

theorem visits_univ (P : ℝ → Space d) (u v : ℝ) : visits P u v univ = Icc u v := by ext s; simp [visits]

theorem spn_univ (D : ExtMetric (Space d)) (P : ℝ → Space d) {u v : ℝ} (h : u ≤ v) : spn D P u v univ = D.len P u v := by
  rw [spn, visits_univ, csInf_Icc h, csSup_Icc h, ite_eq_left (nonempty_Icc.2 h)]

/-! ### Weights -/

open Classical in
/-- **`∫_P w ds_D`** for a path `P`; `∞` if `P` has infinite length -/
def wlen (D : ExtMetric (Space d)) (w : Space d → ℝ) (P : ℝ → Space d) (u v : ℝ) : ℝ≥0∞ := if h : IsPath D P u v then NonposCharge.arcIntegral D w P h.curve h.finite else ∞

/-- **`(w·D)(x,y;U)`**: the infimum of the weighted lengths of the paths in `U`. Only the values of `w` on `U` matter. For `U` open and `w` as in `IsBdyWeight` this is `M(x,y)` of (1.3) and the penalized distance `M_D` of Section 5. -/
def wdist (D : ExtMetric (Space d)) (w : Space d → ℝ) (U : Set (Space d)) (x y : Space d) : ℝ≥0∞ :=
  ⨅ (P : ℝ → Space d) (u : ℝ) (v : ℝ) (_ : IsPath D P u v) (_ : MapsTo P (Icc u v) U) (_ : P u = x) (_ : P v = y), wlen D w P u v

/-- weight `1`: the length -/
theorem wlen_one {D : ExtMetric (Space d)} {P : ℝ → Space d} {u v : ℝ} (h : IsPath D P u v) : wlen D (fun _ => 1) P u v = D.len P u v := by
  rw [wlen, dite_eq_left h, NonposCharge.arcIntegral]
  simp only [ENNReal.ofReal_one, lintegral_const, one_mul]
  exact curveArclengthMeasure_univ (D.pt ∘ P) h.curve.1 h.curve.2 h.finite

/-- weight `1`: the internal distance, for every set `U` -/
theorem wdist_one (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : wdist D (fun _ => 1) U x y = intDist D U x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_)
  · obtain ⟨P, L, hP, h0, h1, hL⟩ := Tkt.exists_arc_lt hc
    refine lt_of_le_of_lt ?_ hL
    have hp : IsPath D P 0 L := ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top⟩
    refine iInf₂_le_of_le P 0 <| iInf₂_le_of_le L hp <| iInf₂_le_of_le hP.mapsTo h0 <| iInf_le_of_le h1 ?_
    rw [wlen_one hp, hP.len]
  · rw [wlen_one hP, ← h0, ← h1]
    exact Tkt.intDist_le_len' hP.curve hm le_rfl hP.curve.1 le_rfl

/-- on the whole space it is `w · D` of the main statements -/
theorem wdist_univ (D : ExtMetric (Space d)) (w : Space d → ℝ) (x y : Space d) : wdist D w univ x y = NonposCharge.weyl D w (x, y) := by
  refine le_antisymm (le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hL h0 => le_iInf fun h1 => ?_) (le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun _ h0 => le_iInf fun h1 => ?_)
  · refine (iInf₂_le_of_le P u <| iInf₂_le_of_le v ⟨hP, hL⟩ <| iInf₂_le_of_le (mapsTo_univ _ _) h0 <| iInf_le_of_le h1 le_rfl).trans ?_
    rw [wlen, dite_eq_left ⟨hP, hL⟩]
  · rw [wlen, dite_eq_left hP]
    exact iInf₂_le_of_le P u <| iInf₂_le_of_le v hP.curve <| iInf₂_le_of_le hP.finite h0 <| iInf_le_of_le h1 le_rfl

/-- **The weights which blow up at the boundary**, `StA6`: `w` is smooth on `U`, `w ≥ 1`, `w = 1` on the plateau `Pl`, `w = d_U^{-p}` near `∂U`, `d_U(x)` the distance to the complement. -/
structure IsBdyWeight (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl : Set (Space d)) : Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w U
  one_le : ∀ x ∈ U, 1 ≤ w x
  plateau : ∀ x ∈ Pl, w x = 1
  boundary : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ U, Metric.infDist x Uᶜ < ε → w x = Metric.infDist x Uᶜ ^ (-p)

/-! ### Pins and local units -/

/-- a **radial** smooth probability density with support in `3.1 < |x| < 3.3` -/
theorem exists_pinA (hd : 0 < d) : ∃ η : PinDensity (Space d), tsupport η.toFun ⊆ ann 0 (31 / 10) (33 / 10) ∧ ∀ x y : Space d, ‖x‖ = ‖y‖ → η.toFun x = η.toFun y := by
  let φ : ContDiffBump (256 / 25 : ℝ) := ⟨1 / 10, 3 / 10, by norm_num, by norm_num⟩
  let f : Space d → ℝ := fun x => φ (‖x‖ ^ 2)
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := φ.contDiff.comp (contDiff_norm_sq ℝ)
  have hs : tsupport f ⊆ {x | 994 / 100 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 1054 / 100} := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_le continuous_const (continuous_norm.pow 2)).inter (isClosed_le (continuous_norm.pow 2) continuous_const))
    have h1 : ‖x‖ ^ 2 ∈ Function.support φ := hx
    rw [φ.support_eq, Metric.mem_ball, Real.dist_eq] at h1
    have h2 := abs_lt.1 h1
    have h3 : φ.rOut = 3 / 10 := rfl
    rw [h3] at h2
    constructor <;> linarith [h2.1, h2.2]
  have hann : tsupport f ⊆ ann 0 (31 / 10) (33 / 10) := fun x hx => by
    have h1 := hs hx
    constructor <;> rw [sub_zero] <;> nlinarith [h1.1, h1.2, norm_nonneg x]
  have hc : HasCompactSupport f := (isCompact_closedBall (0 : Space d) 4).of_isClosed_subset (isClosed_tsupport f) fun x hx => by
    have h1 := (hann hx).2
    rw [mem_closedBall_zero_iff]; rw [sub_zero] at h1; linarith
  have h0 : ∀ x, 0 ≤ f x := fun x => φ.nonneg
  have hpos : 0 < ∫ x, f x := by
    refine hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc h0 (x := EuclideanSpace.single ⟨0, hd⟩ (32 / 10)) ?_
    have h1 : ‖(EuclideanSpace.single ⟨0, hd⟩ (32 / 10) : Space d)‖ ^ 2 = 256 / 25 := by simp; norm_num
    change φ _ ≠ 0
    rw [h1, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; exact one_ne_zero
  refine ⟨⟨⟨fun x => (∫ y, f y)⁻¹ * f x, contDiff_const.mul hf, hc.mul_left, fun _ _ => mem_univ _⟩, fun x => mul_nonneg (inv_nonneg.2 hpos.le) (h0 x), ?_⟩, ?_, fun x y h => ?_⟩
  · change ∫ x, (∫ y, f y)⁻¹ * f x = 1
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · exact (tsupport_mul_subset_right (f := fun _ : Space d => (∫ y, f y)⁻¹) (g := f)).trans hann
  · change (∫ y, f y)⁻¹ * φ (‖x‖ ^ 2) = (∫ y, f y)⁻¹ * φ (‖y‖ ^ 2)
    rw [h]

variable (d) in
/-- **The pin**: a fixed smooth **radial** probability density with support in `3.1 < |x| < 3.3` (for `d = 0`: any density) -/
def pinA : PinDensity (Space d) := by
  classical exact if h : ∃ η : PinDensity (Space d), tsupport η.toFun ⊆ ann 0 (31 / 10) (33 / 10) ∧ ∀ x y : Space d, ‖x‖ = ‖y‖ → η.toFun x = η.toFun y then h.choose else (Pin.nonempty_pin d).some

theorem tsupport_pinA (hd : 0 < d) : tsupport (pinA d).toFun ⊆ ann 0 (31 / 10) (33 / 10) := by
  rw [pinA, dite_eq_left (exists_pinA hd)]; exact (exists_pinA hd).choose_spec.1

/-- the pin is radial, so `m_{z,r}` does not change under rotations about `z` -/
theorem pinA_radial (hd : 0 < d) (x y : Space d) (h : ‖x‖ = ‖y‖) : (pinA d).toFun x = (pinA d).toFun y := by
  have h1 := (exists_pinA hd).choose_spec.2 x y h
  rw [pinA, dite_eq_left (exists_pinA hd)]; exact h1

/-- **`m_{z,r}`** `= ⟨g(z + r·), η⟩`, the average of `g` with the density `η` moved to `(z,r)` (used for `r > 0`) -/
def pinM (η : PinDensity (Space d)) (g : Distr d) (z : Space d) (r : ℝ) : ℝ := affineComp r z g η.toFun

/-- **`s_t(z,r) = r^{χ(t)} e^{t m_{z,r}}`**, (1.6) -/
def unitS (η : PinDensity (Space d)) (χ : ℝ → ℝ) (t : ℝ) (g : Distr d) (z : Space d) (r : ℝ) : ℝ := r ^ χ t * Real.exp (t * pinM η g z r)

/-- **the field pinned at `(z,r)`**: `g(z + r·) - m_{z,r}` -/
def pinF (η : PinDensity (Space d)) (g : Distr d) (z : Space d) (r : ℝ) : Distr d := Lfp.repin η (affineComp r z g)

theorem unitS_pos (η : PinDensity (Space d)) (χ : ℝ → ℝ) (t : ℝ) (g : Distr d) (z : Space d) {r : ℝ} (hr : 0 < r) : 0 < unitS η χ t g z r := mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)

/-- `q(t) = χ(t)/t` -/
def chg (χ : ℝ → ℝ) (t : ℝ) : ℝ := χ t / t

/-- **`x` is regular with the data `(δ,H,k₀)`**, (4.1): `h_k(x) ≤ (q - δ) k log 2 + H` for all `k ≥ k₀`; "at `t`" means `q = chg χ t`. The number `k₀` is real, so that bounds like `k₀ ≤ C·N` need no rounding. -/
def RegPt (φ : PinDensity (Space d)) (g : Distr d) (q δ H k₀ : ℝ) (x : Space d) : Prop := ∀ k : ℕ, k₀ ≤ k → smoothAvg φ g k x ≤ (q - δ) * (k * Real.log 2) + H

theorem RegPt.mono {φ : PinDensity (Space d)} {g : Distr d} {q δ H k₀ δ' H' k₀' : ℝ} {x : Space d} (h : RegPt φ g q δ H k₀ x) (h1 : δ' ≤ δ) (h2 : H ≤ H') (h3 : k₀ ≤ k₀') : RegPt φ g q δ' H' k₀' x := fun k hk => by
  have h4 : (0 : ℝ) ≤ k * Real.log 2 := by positivity
  nlinarith [h k (h3.trans hk), mul_le_mul_of_nonneg_right h1 h4]

/-! ### The family, the fields -/

section Field
variable [NeZero d] {K : NoiseKernel d}

/-- **The family**: Definition 1.1 at every `ψ > 0`. Literally the hypothesis of the Main theorem. -/
def IsFam (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) : Prop := ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)

/-- `T_X(D) = D(∂Q(1), ∂Q(2); Q(2) ∖ int Q(1))`, `Q(r) = [-r,r]^d` -/
def TX (D : ExtMetric (Space d)) : ℝ≥0∞ := Tkt.shCross D 0 1 1 2

/-- **(low)**: `P(∃ t ∈ T, T_X(D_t) < θ) ≤ p₀`, for the field `X` of every noise. (The law of `X` is the same for every noise.) -/
def Low (K : NoiseKernel d) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ p₀ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Off P p₀ fun ω => ∀ t ∈ T, ENNReal.ofReal θ ≤ TX (D t (S.Hfine ω)).toExtMetric

theorem Low.mono {D : ℝ → Distr d → LSCMetric (Space d)} {T T' : Set ℝ} {θ θ' p₀ p₀' : ℝ} (h : Low K D T θ p₀) (hT : T' ⊆ T) (hθ : θ' ≤ θ) (hp : p₀ ≤ p₀') : Low K D T' θ' p₀' := fun S =>
  ((h S).mono fun _ h1 t ht => (ENNReal.ofReal_le_ofReal hθ).trans (h1 t (hT ht))).le hp

/-- (low) holds with `θ = 0` -/
theorem low_zero (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (p₀ : ℝ) : Low K D T 0 p₀ := fun S => by simp [Off]

/-- **The units of Section 2**, (2.1), at every `t ∈ I`: `P(T_X(D_t) < 1) ≤ p₀ ≤ P(T_X(D_t) ≤ 1)` -/
structure IsUnit2 (K : NoiseKernel d) (D : ℝ → Distr d → LSCMetric (Space d)) (I : Set ℝ) (p₀ : ℝ) : Prop where
  low : ∀ t ∈ I, Low K D {t} 1 p₀
  upp : ∀ t ∈ I, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ENNReal.ofReal p₀ ≤ P {ω | TX (D t (S.Hfine ω)).toExtMetric ≤ 1}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`X_k = X - H_k`**, the noise of the scales below `2^{-k}` -/
def Xk (S : Setup K P) (k : ℕ) (ω : Ω) : Distr d := S.Hfine ω - ofCont (S.sharp k ω)

theorem Xk_zero (S : Setup K P) (ω : Ω) : Xk S 0 ω = S.Hfine ω := by
  have h : S.sharp ((0 : ℕ) : ℝ≥0) ω = 0 := ContinuousMap.ext fun x => by simp [S.band_self]
  rw [Xk, h, show ofCont (0 : C(Space d, ℝ)) = 0 from HigherDimLQGMetric.ofCont_zero, sub_zero]

/-- it is the field `X_r`, `r = 2^{-k}`, of `StrongConfluence` -/
theorem Xk_eq (S : Setup K P) (k : ℕ) (ω : Ω) : Xk S k ω = Noi.X S (msh k) ω := by
  have h : Noi.H S (msh k) ω = S.g ω + S.sharp k ω := ContinuousMap.ext fun x => Noi.H_dyadic S k ω x
  rw [Xk, Noi.X, h, HigherDimLQGMetric.ofCont_add, Noi.field, PositiveQMetric.fineCoarseSum]; abel

/-- "`g = X` or `g = h`" -/
def IsXh (S : Setup K P) (g : Ω → Distr d) : Prop := g = S.Hfine ∨ g = S.h

/-- **`u_k(t,x) = 2^{-kχ(t)} e^{t H_k(x)}`** -/
def uk (S : Setup K P) (χ : ℝ → ℝ) (k : ℕ) (t : ℝ) (x : Space d) (ω : Ω) : ℝ := msh k ^ χ t * Real.exp (t * S.H 0 k x ω)

theorem uk_pos (S : Setup K P) (χ : ℝ → ℝ) (k : ℕ) (t : ℝ) (x : Space d) (ω : Ω) : 0 < uk S χ k t x ω := mul_pos (Real.rpow_pos_of_pos (msh_pos k) _) (Real.exp_pos _)

theorem uk_zero (S : Setup K P) (χ : ℝ → ℝ) (t : ℝ) (x : Space d) (ω : Ω) : uk S χ 0 t x ω = 1 := by simp [uk, S.band_self]

/-- the (completed) `σ`-algebra of the noise of the scales `u < r` within `c u` of `F` -/
@[instance_reducible] def nearSigma (S : Setup K P) (c : ℝ) (F : Set (Space d)) (r : ℝ) : MeasurableSpace Ω := noiseBlockSigma P S.W (Noi.region c F r)

end Field

/-- `f` is, up to a null set, a function measurable for `m`. For events: `Sep.Loc P m E`. -/
def LocF {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (P : Measure Ω) (m : MeasurableSpace Ω) (f : Ω → β) : Prop := ∃ f' : Ω → β, Measurable[m] f' ∧ f =ᵐ[P] f'

end ChargeContinuity.Skel
