import StrongConfluence.Lm2Regular
import NonposCharge.Proofs.S09Loc
import NonposCharge.Defs.ABPath
import PositiveQMetric.S17.PathTests
import PositiveQMetric.S21.EndpointProblems

/-!
# Toolkit, definitions: constrained and internal metrics, arcs, geodesics, minimizers, crossings

All words are for `D : ExtMetric (Space d)`; for `D : LSCMetric (Space d)` take `D.toExtMetric`. The class of metrics is `Reg D` (= `NonposCharge.IsLocallyRegular D`). It is not the class of lsc metrics, because
`w · D` need not be lsc on the whole space without confinement; it is locally regular (`weylMet_isLocallyRegular`), and constrained distances of a locally regular metric are lsc.

| notion | Lean |
|---|---|
| metric of (M1), one realization, and `w·D` | `Reg D`; `Reg.of_curves` |
| `ℓ_D(P|_{[a,b]})` | `D.len P a b` (library) |
| `D^{[F]}(x,y)`, `D_U(x,y)` as numbers | `intDist D S x y` (library `NonposCharge`), one definition for every set `S`; `∞` if no path |
| `D^{[F]}`, `D_U` as metrics | `inMet D S`: the same numbers, with `0` on the whole diagonal. `inMet D univ = D` |
| `D(A,B)`, `D^{[F]}(A,B)`, `D_U(A,B)` | `intSetDist D S A B` (library `NonposCharge`), with `S = univ` for `D(A,B)` |
| `wD` | `weylMet D w` (library `NonposCharge`) |
| path in `S` parametrized by length, `P : [0,L] → S` | `IsArc D S P L` |
| geodesic of `D` | `IsGeo D P L`; of `D_U`: `IsGeo (inMet D U) P L` |
| minimizer from `A` to `B` in `S` | `IsMinimizer D S A B K L` |
| `C`-quasigeodesic | `IsQuasi D C P a b` |
| crossing in the closed shell `S` from the boundary part `A` to `B` | `IsCrossing D S A B P a b`; `Cross` is `cross D S A B` |
| `Succ(Σ,C)` | `Succ D U S A B C`, `U` the open shell, `S` the closed one |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Tkt
variable {d : ℕ}

/-! ### Words -/

/-- The class of metrics of the toolkit: length metrics with the exit cost which are locally lsc. (M1) gives it (`Reg.of_curves`), and `w · D` stays in it. -/
abbrev Reg (D : ExtMetric (Space d)) : Prop := IsLocallyRegular D

theorem Reg.of_curves (D : LSCMetric (Space d)) (hlen : D.toExtMetric.IsLength)
    (hcurve : ∀ (P : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve P a b → D.toExtMetric.len P a b ≠ ∞ → ContinuousOn P (Icc a b)) : Reg D.toExtMetric :=
  Lm2.isLocallyRegular_of_curves D hlen hcurve

open Classical in
/-- `D^{[S]}` (`S` compact) or `D_S` (`S` open) as an extended metric on all of `ℝ^d`: the infimum of the lengths of paths in `S`. Points outside `S` have distance `∞` to all other points. -/
def inMet (D : ExtMetric (Space d)) (S : Set (Space d)) : ExtMetric (Space d) where
  dist p := if p.1 = p.2 then 0 else intDist D S p.1 p.2
  isExtMetric := by
    refine ⟨fun x => ite_eq_left rfl, fun x y h => ?_, fun x y => ?_, fun x y z => ?_⟩
    · by_contra hne
      simp only [hne, ite_false] at h
      exact hne ((D.eq_zero_iff x y).1 (le_zero_iff.1 ((edist_le_internalEDist _ _ _).trans h.le)))
    · by_cases h : x = y
      · simp [h]
      · simp only [h, Ne.symm h, ite_false]; exact internalEDist_comm _ _ _
    · by_cases h1 : x = z
      · simp [h1]
      by_cases h2 : x = y
      · simp [h2]
      by_cases h3 : y = z
      · simp [h3]
      simp only [h1, h2, h3, ite_false]
      exact internalEDist_triangle _ _ _ _

/-- `P : [0,L] → S` is a path of finite length parametrized by length. Only the values on `[0,L]` matter. -/
structure IsArc (D : ExtMetric (Space d)) (S : Set (Space d)) (P : ℝ → Space d) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  mapsTo : MapsTo P (Icc 0 L) S
  len_eq : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → D.len P s t = ENNReal.ofReal (t - s)

/-- `P : [0,L] → ℝ^d` is a finite geodesic of `D`, parametrized by length. -/
def IsGeo (D : ExtMetric (Space d)) (P : ℝ → Space d) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, D (P s, P t) = ENNReal.ofReal |s - t|

/-- `K : [0,L] → S` is a shortest path in `S` from `A` to `B`, parametrized by length: `L = D^{[S]}(A,B)`. -/
structure IsMinimizer (D : ExtMetric (Space d)) (S A B : Set (Space d)) (K : ℝ → Space d) (L : ℝ) : Prop extends IsArc D S K L where
  left : K 0 ∈ A
  right : K L ∈ B
  length : ENNReal.ofReal L = intSetDist D S A B

/-- `P : [a,b] → ℝ^d` is a `C`-quasigeodesic of `D`: `ℓ_D(P|_{[u,v]}) ≤ C D(P(u),P(v))`. Any parametrization. -/
structure IsQuasi (D : ExtMetric (Space d)) (C : ℝ) (P : ℝ → Space d) (a b : ℝ) : Prop where
  curve : D.IsCurve P a b
  finite : D.len P a b ≠ ∞
  bound : ∀ u v, a ≤ u → u ≤ v → v ≤ b → D.len P u v ≤ ENNReal.ofReal C * D (P u, P v)

/-- `P : [a,b] → S` is a crossing: a curve of finite length in the closed shell `S` from the boundary part `A` to the boundary part `B`. The other direction is `IsCrossing D S B A` (`IsCrossing.reverse`). -/
structure IsCrossing (D : ExtMetric (Space d)) (S A B : Set (Space d)) (P : ℝ → Space d) (a b : ℝ) : Prop where
  curve : D.IsCurve P a b
  finite : D.len P a b ≠ ∞
  mapsTo : MapsTo P (Icc a b) S
  left : P a ∈ A
  right : P b ∈ B

/-- `Cross(Σ)`: the infimum of the lengths of crossings (`cross_eq_iInf`). -/
abbrev cross (D : ExtMetric (Space d)) (S A B : Set (Space d)) : ℝ≥0∞ := intSetDist D S A B

/-- `Succ(Σ,C)`: any two crossings of the closed shell `S` are joined in the open shell `U` at cost `≤ (C/2)(ℓ(P₁)+ℓ(P₂))`; the infimum over the points of the two crossings in `U`. -/
def Succ (D : ExtMetric (Space d)) (U S A B : Set (Space d)) (C : ℝ) : Prop :=
  ∀ (P₁ : ℝ → Space d) (a₁ b₁ : ℝ) (P₂ : ℝ → Space d) (a₂ b₂ : ℝ), IsCrossing D S A B P₁ a₁ b₁ → IsCrossing D S A B P₂ a₂ b₂ →
    intSetDist D U (P₁ '' Icc a₁ b₁ ∩ U) (P₂ '' Icc a₂ b₂ ∩ U) ≤ ENNReal.ofReal (C / 2) * (D.len P₁ a₁ b₁ + D.len P₂ a₂ b₂)

/-! ### Constrained distance -/

variable {D : ExtMetric (Space d)} {S T A B : Set (Space d)} {x y : Space d} {P K : ℝ → Space d} {L a b : ℝ}

theorem le_intDist : D (x, y) ≤ intDist D S x y := edist_le_internalEDist (D.pt '' S) (D.pt x) (D.pt y)

theorem intDist_anti (h : S ⊆ T) (x y : Space d) : intDist D T x y ≤ intDist D S x y := internalEDist_anti (image_mono h) _ _

theorem intDist_comm (x y : Space d) : intDist D S x y = intDist D S y x := internalEDist_comm _ _ _

theorem intDist_triangle (x y z : Space d) : intDist D S x z ≤ intDist D S x y + intDist D S y z := internalEDist_triangle _ _ _ _

theorem intDist_self (hx : x ∈ S) : intDist D S x x = 0 := internalEDist_self ⟨x, hx, rfl⟩

theorem intDist_univ (hD : D.IsLength) (x y : Space d) : intDist D univ x y = D (x, y) := D.internal_univ hD x y

/-- Below `∞` both points are in the constraint. -/
theorem mem_of_intDist_lt_top (h : intDist D S x y < ∞) : x ∈ S ∧ y ∈ S := by
  obtain ⟨l, Q, hl, hQ, h0, h1, -⟩ := exists_unit_path h
  exact ⟨h0 ▸ hQ (left_mem_Icc.2 hl), h1 ▸ hQ (right_mem_Icc.2 hl)⟩

/-! ### Arcs -/

theorem isArc_iff : IsArc D S P L ↔ 0 ≤ L ∧ MapsTo P (Icc 0 L) S ∧ HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L) := by
  rw [hasUnitSpeedOn_Icc_iff]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem IsArc.dist_le (h : IsArc D S P L) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) : D (P s, P t) ≤ ENNReal.ofReal |s - t| := by
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), ← h.len_eq s t hs.1 hst ht.2]; exact D.le_len P hst
  · rw [D.comm, abs_of_nonneg (sub_nonneg.2 hst), ← h.len_eq t s ht.1 hst hs.2]; exact D.le_len P hst

theorem IsArc.isCurve (h : IsArc D S P L) : D.IsCurve P 0 L :=
  ⟨h.nonneg, (lip_iff.2 fun _ hs _ ht => h.dist_le hs ht).continuousOn⟩

theorem IsArc.len (h : IsArc D S P L) : D.len P 0 L = ENNReal.ofReal L := by rw [h.len_eq 0 L le_rfl h.nonneg le_rfl, sub_zero]

theorem IsArc.mono (h : IsArc D S P L) (hST : S ⊆ T) : IsArc D T P L := ⟨h.1, h.2.mono_right hST, h.3⟩

theorem IsArc.of_mapsTo (h : IsArc D S P L) (hT : MapsTo P (Icc 0 L) T) : IsArc D T P L := ⟨h.1, hT, h.3⟩

theorem IsArc.continuousOn (h : IsArc D S P L) (hD : Reg D) : ContinuousOn P (Icc 0 L) := isCurve_continuousOn hD h.isCurve

/-- The piece of an arc between two times, with its clock started at `0`. -/
theorem IsArc.sub (h : IsArc D S P L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) : IsArc D S (fun u => P (s + u)) (t - s) := by
  refine ⟨sub_nonneg.2 hst, fun u hu => h.mapsTo ⟨add_nonneg hs hu.1, by linarith [hu.2]⟩, fun u v hu huv hv => ?_⟩
  have h1 := h.len_eq (s + u) (s + v) (by linarith) (by linarith) (by linarith)
  have h2 : D.len (fun u => P (s + u)) u v = D.len P (s + u) (s + v) := by
    change eVariationOn ((D.pt ∘ P) ∘ (s + ·)) (Icc u v) = eVariationOn (D.pt ∘ P) (Icc (s + u) (s + v))
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h => add_le_add_right h s, image_const_add_Icc]
  rw [h2, h1]; congr 1; ring

/-- The arc run backwards. -/
theorem IsArc.reverse (h : IsArc D S P L) : IsArc D S (fun u => P (L - u)) L := by
  refine ⟨h.1, fun u hu => h.mapsTo ⟨by linarith [hu.2], by linarith [hu.1]⟩, fun u v hu huv hv => ?_⟩
  have h2 : D.len (fun u => P (L - u)) u v = D.len P (L - v) (L - u) := by
    change eVariationOn ((D.pt ∘ P) ∘ (L - ·)) (Icc u v) = eVariationOn (D.pt ∘ P) (Icc (L - v) (L - u))
    rw [eVariationOn.comp_eq_of_antitoneOn _ _ fun _ _ _ _ h => sub_le_sub_left h L, image_const_sub_Icc]
  rw [h2, h.len_eq _ _ (by linarith) (by linarith) (by linarith)]; congr 1; ring

theorem intDist_le_len' (hP : D.IsCurve P a b) (hS : MapsTo P (Icc a b) S) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    intDist D S (P s) (P t) ≤ D.len P s t :=
  intDist_le_len ⟨hst, hP.2.mono (Icc_subset_Icc hs ht)⟩ (hS.mono_left (Icc_subset_Icc hs ht))

theorem IsArc.intDist_le (h : IsArc D S P L) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) : intDist D S (P s) (P t) ≤ ENNReal.ofReal |s - t| := by
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), ← h.len_eq s t hs.1 hst ht.2]; exact intDist_le_len' h.isCurve h.mapsTo hs.1 hst ht.2
  · rw [intDist_comm, abs_of_nonneg (sub_nonneg.2 hst), ← h.len_eq t s ht.1 hst hs.2]; exact intDist_le_len' h.isCurve h.mapsTo ht.1 hst hs.2

/-- Every curve of finite length has a parametrization by length: same ends, same image, same length. -/
theorem exists_arc_of_curve (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) (hS : MapsTo P (Icc a b) S) :
    ∃ Q : ℝ → Space d, IsArc D S Q (D.len P a b).toReal ∧ Q 0 = P a ∧ Q (D.len P a b).toReal = P b ∧ Q '' Icc 0 (D.len P a b).toReal = P '' Icc a b := by
  obtain ⟨Q, σ, hQ, hσm, hσ, hPQ, hu⟩ := exists_length_param D hP hL
  have hl : 0 ≤ (D.len P a b).toReal := ENNReal.toReal_nonneg
  have himg : Q '' Icc 0 (D.len P a b).toReal = P '' Icc a b := by rw [← hσ, ← image_comp]; exact (image_congr hPQ).symm
  have ha : a ∈ Icc a b := left_mem_Icc.2 hP.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 hP.1
  have h0 : σ a = 0 := by
    obtain ⟨t, ht, h0⟩ := (hσ ▸ left_mem_Icc.2 hl : (0 : ℝ) ∈ σ '' Icc a b)
    exact le_antisymm (h0 ▸ hσm ha ht ht.1) (hσ ▸ mem_image_of_mem σ ha : σ a ∈ Icc 0 (D.len P a b).toReal).1
  have h1 : σ b = (D.len P a b).toReal := by
    obtain ⟨t, ht, h1⟩ := (hσ ▸ right_mem_Icc.2 hl : (D.len P a b).toReal ∈ σ '' Icc a b)
    exact le_antisymm (hσ ▸ mem_image_of_mem σ hb : σ b ∈ Icc 0 (D.len P a b).toReal).2 (h1.symm.le.trans (hσm ht hb ht.2))
  refine ⟨Q, ⟨hl, fun t ht => ?_, hu⟩, ?_, ?_, himg⟩
  · obtain ⟨s, hs, he⟩ := (himg ▸ mem_image_of_mem Q ht : Q t ∈ P '' Icc a b)
    exact he ▸ hS hs
  · rw [hPQ ha, Function.comp, h0]
  · rw [hPQ hb, Function.comp, h1]

/-- Below any bound larger than the constrained distance there is an arc. -/
theorem exists_arc_lt {c : ℝ≥0∞} (h : intDist D S x y < c) : ∃ (P : ℝ → Space d) (L : ℝ), IsArc D S P L ∧ P 0 = x ∧ P L = y ∧ ENNReal.ofReal L < c := by
  obtain ⟨l, P, hl, hPS, h0, h1, hc, hlip⟩ := exists_unit_path h
  have hP : D.IsCurve P 0 l := ⟨hl, (lip_iff.2 hlip).continuousOn⟩
  have hle : D.len P 0 l ≤ ENNReal.ofReal l := by
    have h1 := (lip_iff.2 hlip).comp_eVariationOn_le (mapsTo_id (Icc 0 l))
    rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul, sub_zero] at h1
    exact h1
  have hfin : D.len P 0 l ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨Q, hQ, h0', h1', -⟩ := exists_arc_of_curve hP hfin hPS
  exact ⟨Q, _, hQ, h0'.trans h0, h1'.trans h1, by rw [ENNReal.ofReal_toReal hfin]; exact hle.trans_lt hc⟩

end StrongConfluence.Tkt
