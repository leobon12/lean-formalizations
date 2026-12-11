import PositiveQMetric.S18.O1Pers4Unif
import PositiveQMetric.S18.O1N47cReg

/-!
# O1-PersP, part 2: Lemma 13.23's port data at the canonical limit pair, probabilistically (`o1pers4_ports`)

This proves the `ports` field of `O1N47cRegFacts`. There is one menu bound `N₀`, fixed before the coupling, that
depends only on `(p, K₀, c*, C, ηp)`. For every pair of canonical PreStrong rules `(D′, E′)` and every `θ > 0`, the
configuration `(θ·D′(g), E′(g))` lies in the port set `o1n47cPortSet` (bounded balls, frame and comparability at
`(c*, C)` imply `O1CfgPorts` with `≤ N` arcs), except with `i11Law`-probability at most `ηp`.

Route.
1. **A profile with `c(1) = 1`** (`o1pers4Prof`, `o1pers4_prof`). Take any profile of `E′`
   (`i11_exists_rescalingProfile`) and reset its value at `1`. The radius-one identity holds with the rule `E′`
   itself, because the field is normalized, so `h₁(0) = 0` almost surely (`IsNormalizedLGF`).
2. **The comparison-guarded rule** `o1pers4Rule`. It is `θ·D′(g)` where `(θ·D′(g), E′(g))` is comparable at
   `(c*, C)`, and `E′(g)` elsewhere. Then `E′ ≤ max C 1 · D̃` at EVERY field. This replaces the pair-dependent
   Corollary 13.9 constant by the original pair's `C`.
3. **The uniform chart bound** (`o1pers4_chart_unif`, part 1) at the unit placement `(0, 64⁰)`, tolerance
   `c*·a′/16`, constant `max C 1`, gives the menu size before the pair.
4. **The unit transfer** (`o1pers4_unit_ports`). Where `g₁(0) = 0` and the configuration is comparable,
   recentring at `(0, 1)` is the identity and `D̃(g) = θ·D′(g)`. The pair-level contacts are then the unit
   contacts of the constant rule `θ·D′(g)` with profile `1`, and the chart data are `O1CfgPorts`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S11

variable {p : Parameters}

/-! ## §1. A rescaling profile with value `1` at radius `1` -/

/-- The profile `c` with its value at radius `1` reset to `1`. -/
def o1pers4Prof (c : ℝ → ℝ) : ℝ → ℝ := fun R => if R = 1 then 1 else c R

theorem o1pers4Prof_one (c : ℝ → ℝ) : o1pers4Prof c 1 = 1 := by
  simp [o1pers4Prof]

/-- **Resetting a profile at radius `1`** keeps it a rescaling profile of a canonical PreStrong rule: at radius `1`
the identity holds with the rule itself, since the field is normalized (`h₁(0) = 0` almost surely). -/
theorem o1pers4_prof {E : Rule p} (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) : I11RescalingProfile p E (o1pers4Prof c) := by
  intro R hR
  by_cases h1 : R = 1
  · subst h1
    refine ⟨by rw [o1pers4Prof_one]; exact one_pos, E, hE, hEpre, ?_⟩
    filter_upwards [(i11_isNormalizedLGF_id p).2] with h hh x y
    have hh' : sphereAvg h 1 0 = 0 := hh
    have hN : s19NormalizedDilation p 1 h = h := by
      rw [s19NormalizedDilation, hh', neg_zero, addConst_zero, affineComp_one_zero]
    rw [o1pers4Prof_one, hN, hh', mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, one_mul, one_smul,
      one_smul]
  · have e : o1pers4Prof c R = c R := by simp [o1pers4Prof, h1]
    rw [e]
    exact hc R hR

/-! ## §2. The comparison-guarded rule -/

open Classical in
/-- **The comparison-guarded rule**: `θ·D′(g)` where `(θ·D′(g), E′(g))` is comparable at `(c*, C)`, else `E′(g)`. -/
def o1pers4Rule (θ cstar C : ℝ) (D' E' : Rule p) : Rule p := fun g =>
  if MetricComparable (o1limSmul θ (D' g)).toExtMetric (E' g).toExtMetric cstar C then o1limSmul θ (D' g)
  else E' g

theorem o1pers4Rule_of_comp {θ cstar C : ℝ} {D' E' : Rule p} {g : Distribution p.d}
    (h : MetricComparable (o1limSmul θ (D' g)).toExtMetric (E' g).toExtMetric cstar C) :
    o1pers4Rule θ cstar C D' E' g = o1limSmul θ (D' g) := by
  classical
  simp only [o1pers4Rule, h, ↓reduceIte]

/-- **`E′ ≤ max C 1 · D̃` at every field.** -/
theorem o1pers4Rule_upper (θ cstar C : ℝ) (D' E' : Rule p) (g : Distribution p.d) (x y : Space p.d) :
    (E' g).toExtMetric (x, y) ≤ ENNReal.ofReal (max C 1) * (o1pers4Rule θ cstar C D' E' g).toExtMetric (x, y) := by
  classical
  by_cases h : MetricComparable (o1limSmul θ (D' g)).toExtMetric (E' g).toExtMetric cstar C
  · rw [o1pers4Rule_of_comp h]
    refine (h.upper x y).trans ?_
    gcongr
    exact le_max_left _ _
  · have e : o1pers4Rule θ cstar C D' E' g = E' g := by simp only [o1pers4Rule, h, ↓reduceIte]
    rw [e]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max C 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    calc (E' g).toExtMetric (x, y) = 1 * (E' g).toExtMetric (x, y) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (max C 1) * (E' g).toExtMetric (x, y) := by gcongr

/-! ## §3. The unit transfer -/

/-- **The pair-level chart data at `(0, 1)` are the unit port data** of the configuration `(θ·D′(g), E′(g))`, when
`g₁(0) = 0`, the configuration is comparable at `(c*, C)` and the profile is `1` at radius `1`. -/
theorem o1pers4_unit_ports {D' E' : Rule p} {θ cstar C c₁ : ℝ} {K₀ : T18C7Consts} {c : ℝ → ℝ} (hc1 : c 1 = 1)
    {m N : ℕ} (hmN : max m 1 ≤ N) {g : Distribution p.d} (hg : sphereAvg g 1 0 = 0)
    (hcomp : MetricComparable (o1limSmul θ (D' g)).toExtMetric (E' g).toExtMetric cstar C)
    (hch : g ∈ o1portsChartSet p (o1pers4Rule θ cstar C D' E') E' c c₁ K₀ (cstar * K₀.a' / 16) m 0
      ((64 : ℝ) ^ (0 : ℤ))) (b : ℕ → Bool) :
    O1CfgPorts p K₀ c₁ cstar N ⟨o1limSmul θ (D' g), E' g, b⟩ := by
  have hrec : t18wlRec 1 0 g = g := by rw [t18wlRec, hg, neg_zero, addConst_zero]
  have hD := o1pers4Rule_of_comp hcomp
  rw [zpow_zero] at hch
  obtain ⟨ann, good, C0, δ, hC0, hδ, hres, hdata⟩ := hch
  have hpl : o1boxPlaceC7 p.ξ.1 c c₁ K₀ (o1pCanon K₀) (0 : Space p.d) 1 =
      o1boxPlaceC7 p.ξ.1 (fun _ => 1) c₁ K₀ (o1pCanon K₀) (0 : Space p.d) 1 := by
    simp only [o1boxPlaceC7, hc1]
  have harm : ∀ K : Set (Space p.d), t18pdc3bArmMetric (o1pers4Rule θ cstar C D' E') 1 0 K g =
      t18pdc3bArmMetric (fun _ => o1limSmul θ (D' g)) 1 0 K 0 := by
    intro K
    funext x y
    simp only [t18pdc3bArmMetric, hrec, hD]
  have hcont : o1pContacts p (o1pers4Rule θ cstar C D' E') c c₁ K₀ 0 1 g =
      o1pContacts p (fun _ => o1limSmul θ (D' g)) (fun _ => 1) c₁ K₀ 0 1 0 := by
    ext xy
    simp only [o1pContacts, t18pdc3bEligible, Set.mem_ofPred_eq, hpl, harm]
  rw [hrec, hcont, hc1] at hdata
  rw [hc1] at hres
  exact ⟨m, ann, good, C0, δ, hmN, hC0, hδ, hres, hdata⟩

/-! ## §4. The port field -/

/-- **`O1N47cRegFacts.ports`, proved** (the menu bound before the pair): for every `ηp > 0` one `N₀`, depending only
on `(p, K₀, c*, C, ηp)`, such that for every `N ≥ N₀`, every pair of canonical PreStrong rules and every `θ > 0`, the
configuration `(θ·D′(g), E′(g))` misses the port set with probability at most `ηp`. -/
theorem o1pers4_ports (p : Parameters) (hQ : 0 < Q p) (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (hcs : 0 < cstar)
    {ηp : ℝ} (hηp : 0 < ηp) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {D' E' : Rule p}, Canonical p D' → PreStrong p D' → Canonical p E' →
      PreStrong p E' → ∀ θ : ℝ, 0 < θ →
        i11Law p {g | (⟨o1limSmul θ (D' g), E' g, fun _ => false⟩ : O1Cfg p.d) ∉
          o1n47cPortSet p K₀ c₁ cstar C N} ≤ ENNReal.ofReal ηp := by
  have ht : 0 < cstar * K₀.a' / 16 := by have := K₀.h_thr.1; positivity
  obtain ⟨m, hm⟩ := o1pers4_chart_unif p hQ (C₁ := max C 1) (le_max_of_le_right zero_le_one) K₀ ht hηp
  refine ⟨max m 1, fun N hN {D' E'} _ _ hE' hE'p θ _ => ?_⟩
  obtain ⟨c, -, hc⟩ := i11_exists_rescalingProfile p (s09_uniformEstimates_holds p hQ) hE' hE'p
  have hc' := o1pers4_prof hE' hE'p hc
  have hb := hm hE' hE'p hc' (o1pers4Rule_upper θ cstar C D' E') c₁ 0 0
  have hnull : i11Law p {g | ¬ sphereAvg g 1 0 = 0} = 0 := ae_iff.1 (i11_isNormalizedLGF_id p).2
  have hsub : {g | (⟨o1limSmul θ (D' g), E' g, fun _ => false⟩ : O1Cfg p.d) ∉
      o1n47cPortSet p K₀ c₁ cstar C N} ⊆
      (o1portsChartSet p (o1pers4Rule θ cstar C D' E') E' (o1pers4Prof c) c₁ K₀ (cstar * K₀.a' / 16) m 0
        ((64 : ℝ) ^ (0 : ℤ)))ᶜ ∪ {g | ¬ sphereAvg g 1 0 = 0} := by
    intro g hg
    by_contra hno
    simp only [mem_union, mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hno
    apply hg
    intro _ hcomp
    exact o1pers4_unit_ports (o1pers4Prof_one c) hN hno.2 hcomp hno.1 _
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ηp + 0 := add_le_add hb hnull.le
    _ = ENNReal.ofReal ηp := add_zero _

end PositiveQMetric

#print axioms PositiveQMetric.o1pers4_prof
#print axioms PositiveQMetric.o1pers4Rule_upper
#print axioms PositiveQMetric.o1pers4_unit_ports
#print axioms PositiveQMetric.o1pers4_ports
