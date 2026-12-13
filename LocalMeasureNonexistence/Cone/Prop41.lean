import LocalMeasureNonexistence.Cone.Identity
import LocalMeasureNonexistence.Cone.Positive
import LocalMeasureNonexistence.Ergodic.Lemma31Plug

/-!
# PROP41: Proposition 4.1 (15), infinite mass near the insertion (packet P-LM-PROP41)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (`.txt` l. 329–335: Proposition 4.1 (15), "for `ν`-almost
every `(ω,c)`, `m^{D*}_{Φ_{ω,c}}(B(0,r)∖{0}) = ∞` for every `r > 0`"; l. 368–370: "Lemma 3.1 and (14) show that almost
every cone realization gives mass exceeding `a` to infinitely many of the pairwise disjoint annuli `A_n`. All but finitely
many of these annuli lie inside any prescribed `B(0,r)`. Countable additivity proves (15)."). Plan
`planning/PACKETS-LM.md`, card PROP41; the headline `prop41` is copied byte-for-byte from the normative probe
`planning/drafts/PLAN-LM/Probe.lean` (l. 365–373).

Graph node closed here: `LM:prop4.1#eq15` (contract `lm.prop4.1#eq15`) — the headline `prop41`; its deterministic
"countable additivity" step is `puncSet_eq_top_of_frequently_annulusSet`.

Route. POS `exists_pos_coneMass` gives `a > 0` with `ν{M > a} > 0`; `{M > a}` is measurable (CONE `measurable_coneMass`),
so Lemma 3.1 (ERG-31 `Ergodic.lemma31`, fourth conjunct) gives `ν`-a.e. infinitely many `n` with `M(T^n(ω,c)) > a`; by
(14) (CONE `ae_annulus_eq_coneMass`) these are `m^{D*}_{Φ_{ω,c}}(A_n) > a`. The annuli are pairwise disjoint and
measurable, `A_n ⊆ B(0,r)∖{0}` once `e^{-n} ≤ r`, and a series of `ℝ≥0∞` with infinitely many terms `> a > 0` diverges
(its terms would tend to `0` otherwise). The null set is the union of the two null sets above and does not depend on `r`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal Function
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Cone

variable {d : ℕ}

/-- Countable additivity with a threshold: if pairwise disjoint measurable sets `A_n`, all contained in `S` from some
index `N` on, have measure `> a > 0` for infinitely many `n`, then `S` has infinite measure. -/
theorem measure_eq_top_of_frequently_lt {X : Type*} [MeasurableSpace X] (ν : Measure X) {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) (hdisj : Pairwise (Disjoint on A)) {S : Set X} {N : ℕ}
    (hsub : ∀ n, N ≤ n → A n ⊆ S) {a : ℝ≥0∞} (ha : 0 < a) (hfreq : ∃ᶠ n in atTop, a < ν (A n)) :
    ν S = ∞ := by
  have hU : ν (⋃ n, A (n + N)) = ∑' n, ν (A (n + N)) :=
    measure_iUnion (fun i j hij => hdisj (show i + N ≠ j + N by omega)) (fun n => hA _)
  have hle : ν (⋃ n, A (n + N)) ≤ ν S := measure_mono (iUnion_subset fun n => hsub _ (by omega))
  refine top_unique (le_trans ?_ hle)
  rw [hU, top_le_iff]
  by_contra htop
  have ht : Tendsto (fun n => ν (A n)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top htop)
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually ((tendsto_order.1 ht).2 a ha)).exists
  exact lt_asymm hn1 hn2

/-- The annuli `A_n = {e^{-n-1} < |x| < e^{-n}}` are pairwise disjoint (LM l. 306, 369). -/
theorem pairwise_disjoint_annulusSet (hd : 2 ≤ d) : Pairwise (Disjoint on annulusSet hd) := by
  refine (pairwise_disjoint_on _).2 fun n k hnk => Set.disjoint_left.2 fun x hx hy => ?_
  simp only [annulusSet, Set.mem_ofPred_eq] at hx hy
  have hnk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast Nat.add_one_le_iff.2 hnk
  have h1 : Real.exp (-(k : ℝ)) ≤ Real.exp (-(n : ℝ) - 1) := Real.exp_le_exp.2 (by linarith)
  exact lt_irrefl _ (hx.1.trans (hy.2.trans_le h1))

/-- `A_n ⊆ B(0,r)∖{0}` once `e^{-N} ≤ r` and `N ≤ n` (LM l. 369–370). -/
theorem annulusSet_subset_puncSet (hd : 2 ≤ d) {r : ℝ} {N n : ℕ} (hN : Real.exp (-(N : ℝ)) ≤ r) (hn : N ≤ n) :
    annulusSet hd n ⊆ puncSet hd r := by
  intro x hx
  simp only [annulusSet, puncSet, Set.mem_ofPred_eq] at hx ⊢
  have : Real.exp (-(n : ℝ)) ≤ Real.exp (-(N : ℝ)) :=
    Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hn))
  linarith [hx.2]

/-- **The countable-additivity step of (15)** (`LM:prop4.1#eq15`, deterministic part; LM l. 368–370: "mass exceeding
`a` [on] infinitely many of the pairwise disjoint annuli `A_n`. All but finitely many of these annuli lie inside any
prescribed `B(0,r)`. Countable additivity proves (15)"): for any measure on `D*`, if `A_n` has mass `> a > 0` for
infinitely many `n`, then `B(0,r)∖{0}` has infinite mass for every `r > 0`. -/
theorem puncSet_eq_top_of_frequently_annulusSet (hd : 2 ≤ d) (ν : Measure (dstar hd).1) {a : ℝ≥0∞} (ha : 0 < a)
    (hfreq : ∃ᶠ n in atTop, a < ν (annulusSet hd n)) {r : ℝ} (hr : 0 < r) : ν (puncSet hd r) = ∞ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log r)
  have hNr : Real.exp (-(N : ℝ)) ≤ r :=
    calc Real.exp (-(N : ℝ)) ≤ Real.exp (Real.log r) := Real.exp_le_exp.2 (by linarith)
      _ = r := Real.exp_log hr
  exact measure_eq_top_of_frequently_lt ν (measurableSet_annulusSet hd) (pairwise_disjoint_annulusSet hd)
    (fun n hn => annulusSet_subset_puncSet hd hNr hn) ha hfreq

/-- **PROP41 headline, Proposition 4.1 (15)** (`LM:prop4.1#eq15`, contract `lm.prop4.1#eq15`; LM l. 329–335 (statement),
l. 368–370 (proof)): if the reference field's global measure is not a.s. zero (premise on `ĥ`, GCR C8), then for
`ν`-almost every `(ω,c)`, `m^{D*}_{Φ_{ω,c}}(B(0,r)∖{0}) = ∞` for every `r > 0`; one null set for all `r`.
From POS `exists_pos_coneMass` (`#witness-aL`), ERG-31 `Ergodic.lemma31` (`LM:lem3.1`, visits), CONE
`ae_annulus_eq_coneMass` ((14)) and `puncSet_eq_top_of_frequently_annulusSet`. -/
theorem prop41 (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m)
    (hcov : IsCovariant hd Q m) {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : E → ℝ) (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1) (H : (ℤ → E) → DistRd d)
    (hH : IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ))
    (hcoc : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
      affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0)))
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0) :
    ∀ᵐ p ∂(scaleNu μ), ∀ r : ℝ, 0 < r → m (dstar hd) (Phi hd Q H p) (puncSet hd r) = ∞ := by
  obtain ⟨a, ha, hBpos⟩ := exists_pos_coneMass hd Q m hm hloc hcov μ H hH hpos
  have hB : MeasurableSet {p : (ℤ → E) × ℝ | a < coneMass hd m Q H p} :=
    measurableSet_lt measurable_const (measurable_coneMass hd m hm Q hH.measurable)
  have hvis := (Ergodic.lemma31 μ Z hZ hZlaw).2.2.2 _ hB hBpos.ne'
  filter_upwards [hvis, ae_annulus_eq_coneMass hd Q m hm hcov μ Z hZ hZlaw H hH hcoc] with p hp hcone r hr
  refine puncSet_eq_top_of_frequently_annulusSet hd _ ha (hp.mono fun n hn => ?_) hr
  rw [hcone n]
  exact hn

end LocalMeasureNonexistence.Cone
