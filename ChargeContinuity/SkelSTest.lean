import ChargeContinuity.SkelSJoin1
import ChargeContinuity.SkelSTpl
import ChargeContinuity.SkelSU
import AllChargeCovariance.PulFun

/-!
# Tests of the statements of Sections 8, 9 (extreme cases)

* `phi`, `ldist` at `0`, `∞`; the zero test function has `Y = 0`.
* `epiExt_self`: the extension at `s ∈ S` is `M_s` (`StS4a`, the remark there).
* `simEvent_empty`: for `S = ∅` the simultaneous event is not contradictory: it holds for every family, with every `C ≥ 1` and every `p ≥ 0`. `sim8_empty`: then `StS8` says nothing.
* `limits_unique`: the family of `StS8` is determined on `I`.
* `joinBand_mono`; `x2_empty`: `StX2` for `ξ₂ < ξ₁`.
* `d = 0, 1`: every step has the hypothesis `2 ≤ d`. For `d = 1` `StS6b` is false (two arms on different sides of the centre).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS.Test
open ChargeContinuity.Skel ChargeContinuity.SkelS

variable {d : ℕ}

example : phi 0 = 0 := by simp [phi]
example : phi ⊤ = 1 := by simp [phi]
example : ldist ⊤ ⊤ = 0 := ldist_self _
example : ldist ⊤ 0 = ⊤ := ldist_top ENNReal.zero_ne_top

/-- the zero function is a test function with `Y = 0` -/
theorem isTest_zero (U : Set (Space d)) : IsTest U (0 : Space d × Space d × ℝ → ℝ) :=
  ⟨fun _ => le_rfl, ⟨0, LipschitzWith.const 0⟩, ⟨∅, isCompact_empty, empty_subset _, fun _ h => absurd rfl h⟩⟩

theorem Yt_zero (U : Set (Space d)) (F : Space d → Space d → ℝ≥0∞) : Yt U 0 F = 0 := by
  unfold Yt
  rcases (epiS U F).eq_empty_or_nonempty with h | h
  · simp [h]
  · have : (0 : Space d × Space d × ℝ → ℝ) '' epiS U F = {0} := by
      ext y; constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨e, he⟩ := h; exact ⟨e, he, rfl⟩
    rw [this, csSup_singleton]

/-- **the extension at `s ∈ S` is `M_s`** -/
theorem epiExt_self {S I : Set ℝ} {U : Set (Space d)} {M F : ℝ → Space d → Space d → ℝ≥0∞} (hU : IsOpen U) (h : EpiExt S I U M F) {s : ℝ} (hs : s ∈ S) (hI : s ∈ I)
    (hM : LowerSemicontinuousOn (fun q : Space d × Space d => M s q.1 q.2) (U ×ˢ U)) : ∀ x ∈ U, ∀ y ∈ U, F s x y = M s x y := fun x hx y hy => by
  have h1 := h s hI (fun _ => s) (fun _ => hs) tendsto_const_nhds
  refine le_antisymm ?_ ?_
  · simpa using h1.lower x hx y hy (fun _ => x) (fun _ => y) tendsto_const_nhds tendsto_const_nhds
  · obtain ⟨xn, yn, h2, h3, h4⟩ := h1.recovery x hx y hy
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c', hc1, hc2⟩ := exists_between hc
    have h5 := hM (x, y) ⟨hx, hy⟩ c' hc2
    rw [(hU.prod hU).nhdsWithin_eq ⟨hx, hy⟩] at h5
    have h6 := (h2.prodMk_nhds h3).eventually h5
    exact hc1.trans_le (ge_of_tendsto h4 (h6.mono fun n hn => le_of_lt hn))

/-- `S = ∅`: the event holds -/
theorem simEvent_empty [NeZero d] (I : Set ℝ) (E : ℝ → LSCMetric (Space d)) {p C : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C) : ∃ w, SimEvent ∅ I E p w C := by
  have hw : ∀ j : ℕ, ∃ w : Space d → ℝ, IsTpl p 0 (3 * (j + 1)) w (Pj d j) := fun j => exists_tpl hp (by positivity) (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  choose w hw using hw
  exact ⟨w, hC, hw, fun s hs => hs.elim, fun s hs => hs.elim, fun j => ⟨fun _ _ _ => 0, fun t _ sn h => (h 0).elim⟩, fun j F _ _ a' _ => ⟨1, one_pos, fun s hs => hs.elim⟩,
    fun x ε hε => ⟨x, ε, hε, le_rfl, by simpa using hε.le, fun s hs => hs.elim⟩, fun M => ⟨max M 1, le_max_left _ _, by positivity, fun s hs => hs.elim⟩⟩

/-- `S = ∅`: then `I = ∅` in `StS8` -/
example (I : Set ℝ) (h : I ⊆ closure (∅ : Set ℝ)) : I = ∅ := by simpa using h

/-- the limits of `StS8` are unique -/
theorem limits_unique {S I : Set ℝ} (hI : I ⊆ closure S) {E F G : ℝ → LSCMetric (Space d)} (hF : ∀ t ∈ I, ∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → LscConverges (fun n => E (sn n)) (F t))
    (hG : ∀ t ∈ I, ∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → LscConverges (fun n => E (sn n)) (G t)) : ∀ t ∈ I, F t = G t := fun t ht => by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 (hI ht)
  exact tendsto_nhds_unique ((ST.lscConverges_iff _ _).1 (hF t ht u hu hl)) ((ST.lscConverges_iff _ _).1 (hG t ht u hu hl))

/-- a larger constant is allowed in (8.3) -/
theorem joinBand_mono {E : ExtMetric (Space d)} {z : Space d} {r C C' : ℝ} (h : JoinBand E z r C) (hC : C ≤ C') : JoinBand E z r C' := fun P u v Q u' v' h1 h2 => by
  obtain ⟨s, hs, s', hs', h3⟩ := h P u v Q u' v' h1 h2
  exact ⟨s, hs, s', hs', h3.trans (by gcongr)⟩

/-- there are a noise, a pinned field and a median: the quantifiers "for every pinned field" are not void -/
example (hd : 2 ≤ d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → Distr d), IsSpherePinnedField h P := ST.exists_isSpherePinnedField hd

/-- used in `StS9b`: the target of the Borel version is standard Borel -/
example : StandardBorelSpace (LSCMetric (Space d)) := AllChargeCovariance.Pul.std_lscMetric

end ChargeContinuity.SkelS.Test
