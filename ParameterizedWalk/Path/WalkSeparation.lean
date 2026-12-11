import ParameterizedWalk.Path.InterpolationMeasurable
import ReflectedWalk.UniquenessGeneralSide

/-!
# A reflected walk never skips a finite separating set (PW-WP4B)

[GS25, Lemma 3.12] (blueprint W2 (G2), (G3) and the proof of Proposition 3.15): almost surely, for all times
`s ≤ t` at which the walk sits at vertices `a`, `b`, and every finite set `S` of vertices that meets every path from
`a` to `b`, the walk visits `S` during `[s, t]`. The walk may pass through `∞` in between, so this is not
automatic: it is the statement that the visits to `∞` cannot make the walk jump over a cut.

The proof is the one of [GS25, Lemma 3.12], for an **arbitrary** process family satisfying the properties of
Theorem 1.6 (`ReflectedWalk.IsReflectedWalk`):

* `harmonicMeasure_eq_zero_of_separated`: harmonic measure on `A` seen from `x` does not charge a vertex `y ∈ A`
  that is separated from `x` by `A \ {y}` (the energy minimiser vanishes on the component of `x` in `V \ A`);
* `ae_not_hit_separated`: at a fixed time `q`, on `{X_q = a}`, the first hit of `S ∪ {b}` after `q` is not at `b`
  (Markov property (iv) at `q`, property (vi) through RW's measurable surrogate `Theorem16.nextEvent`);
* `ae_visitsSeparators`: the statement for all times at once, from the dyadic times and right regularity.

A walk in the graph from a vertex in a set to a vertex outside crosses an edge leaving the set
(`exists_mem_support_adj_not_of_walk`); this is how separating sets arise below.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

universe u

variable {V : Type u}

/-- A walk from a vertex satisfying `P` to one that does not crosses an edge leaving `P`. -/
theorem exists_mem_support_adj_not_of_walk {G : SimpleGraph V} (P : V → Prop) :
    ∀ {a b : V} (p : G.Walk a b), P a → ¬ P b → ∃ u ∈ p.support, P u ∧ ∃ w, G.Adj u w ∧ ¬ P w
  | _, _, .nil, ha, hb => absurd ha hb
  | _, _, .cons (v := c) h p, ha, hb => by
    by_cases hc : P c
    · obtain ⟨u, hu, hPu, w, hw, hPw⟩ := exists_mem_support_adj_not_of_walk P p hc hb
      exact ⟨u, by simp [hu], hPu, w, hw, hPw⟩
    · exact ⟨_, by simp, ha, c, h, hc⟩

/-- Every walk from `a ≠ b` to `b` passes through a neighbour of `b`. -/
theorem exists_mem_support_adj_of_walk {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hab : a ≠ b) : ∃ u ∈ p.support, G.Adj u b := by
  obtain ⟨u, hu, -, w, hw, hwb⟩ := exists_mem_support_adj_not_of_walk (· ≠ b) p hab (by simp)
  rw [not_not] at hwb
  exact ⟨u, hu, hwb ▸ hw⟩

/-! ## Harmonic measure does not charge separated targets -/

section HarmonicMeasure

variable (G : ConductanceGraph V)

/-- **Harmonic measure does not charge a separated target** (the input of [GS25, Lemma 3.12]): if every walk
from `x ∉ A` to `y` meets `A \ {y}`, then `hm^x_A(y) = 0`. The energy minimiser `h` with `h = 1_y` on `A` is
replaced by `0` on the set `C` of vertices reachable from `x` without meeting `A`; edges leaving `C` end in
`A \ {y}`, where `h = 0`, so the energy does not increase, and uniqueness of the minimiser gives `h(x) = 0`. -/
theorem harmonicMeasure_eq_zero_of_separated (hG : G.toSimpleGraph.Connected) {A : Finset V}
    (hA : A.Nonempty) {x y : V} (hx : x ∉ A)
    (hsep : ∀ p : G.toSimpleGraph.Walk x y, ∃ v ∈ p.support, v ∈ A ∧ v ≠ y) :
    G.harmonicMeasure hG A x y = 0 := by
  classical
  set h := G.energyMin hG A (G.indic y) with hh
  set C : Set V := {v | ∃ p : G.toSimpleGraph.Walk x v, ∀ u ∈ p.support, u ∉ A} with hC
  have hxC : x ∈ C := ⟨SimpleGraph.Walk.nil, by simpa using hx⟩
  have hCA : ∀ v ∈ C, v ∉ A := fun v ⟨p, hp⟩ => hp v p.end_mem_support
  -- leaving `C` along an edge lands in `A \ {y}`
  have hleave : ∀ v ∈ C, ∀ w, G.toSimpleGraph.Adj v w → w ∉ C → w ∈ A ∧ w ≠ y := by
    rintro v ⟨p, hp⟩ w hvw hwC
    have hwA : w ∈ A := by
      by_contra hwA
      refine hwC ⟨p.concat hvw, fun u hu => ?_⟩
      simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hp u hu
      · exact hwA
    refine ⟨hwA, ?_⟩
    rintro rfl
    obtain ⟨u, hu, huA, huy⟩ := hsep (p.concat hvw)
    simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact hp u hu huA
    · exact huy rfl
  set f : V → ℝ := fun v => if v ∈ C then 0 else h v with hf
  have hfA : Set.EqOn f (G.indic y) ↑A := by
    intro v hv
    have hvC : v ∉ C := fun hvC => hCA v hvC (Finset.mem_coe.1 hv)
    simp only [hf, hvC, ↓reduceIte]
    exact G.energyMin_eqOn hG hA (G.indic y) hv
  have hzero : ∀ v, v ∈ A → v ≠ y → h v = 0 := by
    intro v hv hvy
    rw [hh, G.energyMin_eqOn hG hA (G.indic y) (Finset.mem_coe.2 hv)]
    simp [ConductanceGraph.indic, hvy]
  have hle : ∀ p : V × V, G.gradSq f p ≤ G.gradSq h p := by
    rintro ⟨v, w⟩
    simp only [ConductanceGraph.gradSq]
    rcases (G.c_nonneg v w).eq_or_lt with hc | hc
    · rw [← hc]; simp
    have hadj : G.toSimpleGraph.Adj v w := hc
    by_cases hv : v ∈ C <;> by_cases hw : w ∈ C
    · simp only [hf, hv, hw, ↓reduceIte, sub_self]
      rw [zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (G.c_nonneg _ _) (sq_nonneg _)
    · obtain ⟨hwA, hwy⟩ := hleave v hv w hadj hw
      simp only [hf, hv, hw, ↓reduceIte, hzero w hwA hwy, sub_self]
      rw [zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (G.c_nonneg _ _) (sq_nonneg _)
    · obtain ⟨hvA, hvy⟩ := hleave w hw v hadj.symm hv
      simp only [hf, hv, hw, ↓reduceIte, hzero v hvA hvy, sub_self]
      rw [zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (G.c_nonneg _ _) (sq_nonneg _)
    · simp only [hf, hv, hw, ↓reduceIte, le_refl]
  have hhfin : G.HasFiniteEnergy h := G.energyMin_hasFiniteEnergy hG hA (G.indic y)
  have hffin : G.HasFiniteEnergy f :=
    Summable.of_nonneg_of_le (fun p => G.gradSq_nonneg f p) hle hhfin
  have hEle : G.Energy f ≤ G.Energy h := by
    unfold ConductanceGraph.Energy
    exact div_le_div_of_nonneg_right (Summable.tsum_le_tsum hle hffin hhfin) (by norm_num)
  have hfeq : f = G.energyMin hG A (G.indic y) :=
    G.energyMin_unique hG hA (G.indic y) hffin hfA fun g hg hgA =>
      hEle.trans (G.energyMin_le_energy hG hA (G.indic y) hg hgA)
  have := congrFun hfeq x
  simp only [hf, hxC, ↓reduceIte] at this
  rw [ConductanceGraph.harmonicMeasure, ← this]

end HarmonicMeasure

/-! ## The walk does not skip a separating set -/

/-- **The trajectory visits every finite separating set in between** ([GS25, Lemma 3.12], pathwise): for times
`s ≤ t` at which the path sits at vertices `a`, `b`, and every finite `S` meeting every walk from `a` to `b` in
the graph, the path is in `S` at some time of `[s, t]`. -/
def VisitsSeparators (G : ConductanceGraph V) (x : ℝ≥0 → Option V) : Prop :=
  ∀ (s t : ℝ≥0) (a b : V) (S : Finset V), s ≤ t → x s = some a → x t = some b →
    (∀ p : G.toSimpleGraph.Walk a b, ∃ v ∈ p.support, v ∈ S) →
    ∃ u ∈ Icc s t, ∃ v ∈ S, x u = some v

section Walk

variable {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}
  [Countable V]

/-- **[GS25, Lemma 3.12] at a fixed time.** On `{X_q = a}`, if every walk from `a` to `b` meets `S` (and `a`, `b`
are not in `S`, `a ≠ b`), the first hit of `S ∪ {b}` after `q` is not at `b`, almost surely. -/
theorem ae_not_hit_separated [DecidableEq V] (h : IsReflectedWalk G w hmin 𝓧)
    (hG : G.toSimpleGraph.Connected) (z : V)
    (q : ℝ≥0) {a b : V} {S : Finset V} (ha : a ∉ insert b S) (hb : b ∉ S)
    (hsep : ∀ p : G.toSimpleGraph.Walk a b, ∃ v ∈ p.support, v ∈ S) :
    ∀ᵐ ω ∂𝓧.P z, 𝓧.X q ω = some a →
      ¬ (hittingAfter 𝓧.X (some '' ↑(insert b S)) q ω ≠ ⊤ ∧
        stoppedValue 𝓧.X (hittingAfter 𝓧.X (some '' ↑(insert b S)) q) ω = some b) := by
  set A : Finset V := insert b S with hA
  have hAne : A.Nonempty := Finset.insert_nonempty b S
  set B : Set (Trajectory V) := nextEvent A Set.univ b with hB
  have hBm : MeasurableSet B := measurableSet_nextEvent A MeasurableSet.univ b
  -- the `P_a`-probability that the first hit of `A` is at `b` vanishes
  have hlaw : 𝓧.law a B = 0 := by
    rw [hB, law_nextEvent h a (h a).2.2.2.1 A MeasurableSet.univ b,
      measure_stepTime_one_of_notMem h hG hAne ha (h a).2.2.2.1 b]
    have hsep' : ∀ p : G.toSimpleGraph.Walk a b, ∃ v ∈ p.support, v ∈ A ∧ v ≠ b := by
      intro p
      obtain ⟨v, hv, hvS⟩ := hsep p
      exact ⟨v, hv, Finset.mem_insert_of_mem hvS, fun hvb => hb (hvb ▸ hvS)⟩
    rw [harmonicMeasure_eq_zero_of_separated G hG hAne ha hsep', ENNReal.ofReal_zero]
  -- Markov property (iv) at the time `q`
  have hzero : 𝓧.P z ({ω | 𝓧.X q ω = some a} ∩ shiftedPath 𝓧.X q ⁻¹' B) = 0 := by
    have hM := markov_rectangle (μ := 𝓧.law) 𝓧.measurable_X (h z).2.2.2.2.2.1 q a
      (S := Set.univ) MeasurableSet.univ hBm
    simp only [Set.preimage_univ, Set.univ_inter, hlaw, mul_zero] at hM
    exact hM
  filter_upwards [ae_rightRegularAt (h z).2.2.1 (h z).2.2.2.1, measure_eq_zero_iff_ae_notMem.1 hzero]
    with ω hω hnot hXq hhit
  apply hnot
  refine ⟨hXq, ?_⟩
  set σ : 𝓧.Ω → WithTop ℝ≥0 := fun _ => (q : WithTop ℝ≥0) with hσ
  have hfut : futureAt 𝓧.X σ ω = shiftedPath 𝓧.X q ω := futureAt_of_eq rfl
  have hiff := mem_nextEvent_futureAt_iff hω A Set.univ b (σ := σ) (a := q) rfl
  rw [hfut] at hiff
  show shiftedPath 𝓧.X q ω ∈ B
  rw [hB, hiff]
  have hσa : stoppedValue 𝓧.X σ ω ∉ some '' (A : Set V) := by
    rw [stoppedValue_of_eq (rfl : σ ω = q), hXq]
    rintro ⟨v, hv, hva⟩
    exact ha (Option.some_inj.1 hva ▸ hv)
  have hstep : nextStep 𝓧.X A σ ω = hittingAfter 𝓧.X (some '' ↑A) q ω := by
    rw [nextStep_eq_of_notMem hσa,
      hitAfter_coe (X := 𝓧.X) (S := some '' ↑A) (σ := σ) (ω := ω) (t₀ := q) rfl]
  have hval : stoppedValue 𝓧.X (nextStep 𝓧.X A σ) ω =
      stoppedValue 𝓧.X (hittingAfter 𝓧.X (some '' ↑A) q) ω := by
    simp only [stoppedValue, hstep]
  rw [hstep, hval]
  exact ⟨hhit.1, Set.mem_univ _, hhit.2⟩

/-- **[GS25, Lemma 3.12]** for an arbitrary reflected walk: almost surely the trajectory visits, between two
vertex times, every finite set separating the two vertices (`VisitsSeparators`). -/
theorem ae_visitsSeparators (h : IsReflectedWalk G w hmin 𝓧) (hG : G.toSimpleGraph.Connected) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, VisitsSeparators G (𝓧.trajectory ω) := by
  classical
  have hall : ∀ᵐ ω ∂𝓧.P z, ∀ (n k : ℕ) (a b : V) (S : Finset V), a ∉ insert b S → b ∉ S →
      (∀ p : G.toSimpleGraph.Walk a b, ∃ v ∈ p.support, v ∈ S) → 𝓧.X (dyadic n k) ω = some a →
      ¬ (hittingAfter 𝓧.X (some '' ↑(insert b S)) (dyadic n k) ω ≠ ⊤ ∧
        stoppedValue 𝓧.X (hittingAfter 𝓧.X (some '' ↑(insert b S)) (dyadic n k)) ω = some b) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
      ae_all_iff.2 fun S => ?_
    simp only [Filter.eventually_imp_distrib_left]
    intro ha hb hsep
    exact ae_not_hit_separated h hG z (dyadic n k) ha hb hsep
  filter_upwards [hall, ae_rightRegularAt (h z).2.2.1 (h z).2.2.2.1] with ω hω hreg
  intro s t a b S hst hs ht hsep
  by_contra hno
  push Not at hno
  have hs' : 𝓧.X s ω = some a := hs
  have ht' : 𝓧.X t ω = some b := ht
  have haS : a ∉ S := fun haS => hno s ⟨le_rfl, hst⟩ a haS hs
  have hbS : b ∉ S := fun hbS => hno t ⟨hst, le_rfl⟩ b hbS ht
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨v, hv, hvS⟩ := hsep SimpleGraph.Walk.nil
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact haS (hv ▸ hvS)
  have ha : a ∉ insert b S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hab, haS⟩
  obtain ⟨ε, hε, hεX⟩ := hreg.1 s ⟨a, hs'⟩
  have hts : s + ε ≤ t := by
    by_contra hlt
    have h1 := hεX t ⟨hst, not_le.1 hlt⟩
    rw [hs', ht'] at h1
    exact hab (Option.some_inj.1 h1).symm
  obtain ⟨n, k, hk1, hk2⟩ := (eventually_exists_dyadic_mem (lt_add_of_pos_right s hε)).exists
  have hXq : 𝓧.X (dyadic n k) ω = some a := (hεX _ ⟨hk1.le, hk2⟩).trans hs'
  have hqt : dyadic n k ≤ t := hk2.le.trans hts
  have hle : hittingAfter 𝓧.X (some '' ↑(insert b S)) (dyadic n k) ω ≤ t :=
    hittingAfter_le_of_mem hqt ⟨b, by simp, ht'.symm⟩
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hqr : dyadic n k ≤ r := WithTop.coe_le_coe.1 (hr ▸ le_hittingAfter ω)
  have hrt : r ≤ t := WithTop.coe_le_coe.1 (hr ▸ hle)
  obtain ⟨v, hv, hXr⟩ := mem_of_hittingAfter_eq_of_rightRegular hreg (admissibleTarget_image _) hr.symm
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hv) with rfl | hvS
  · refine hω n k a v S ha hbS hsep hXq ⟨by rw [← hr]; exact WithTop.coe_ne_top, ?_⟩
    rw [stoppedValue, ← hr]
    exact hXr.symm
  · exact hno r ⟨hk1.le.trans hqr, hrt⟩ v hvS hXr.symm

end Walk

end ParameterizedWalk
