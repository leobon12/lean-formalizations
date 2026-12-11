import ParameterizedWalk.Revised.M2Convergence
import ParameterizedWalk.Joint.WindowSequence

/-!
# Theorem 7.1 of the revised paper: one family of couplings for all `ε` (packet PW2-M3)

Revised paper of 7 Dec 2026, §7, PDF p. 45. The printed Theorem 7.1 asks for **one** family of couplings
`{(Y^{n,z}, Ŷ^{n,z})}_{n, z ∈ U}` of the walk of §1.4 (on `(V̄_n[V], Ē_n[V])`, from the printed start `z^n`) with the time
change `X^z`, such that (7.1) holds for every `ε > 0`. PW2-M2's `eventually_exists_coupling` gives, for each `ε`, couplings
with the bound at accuracy `ε`, under each set of hypotheses of Theorem 7.1 (`CouplingHypotheses.case`); the "diagonal
argument" of the printed proof (after (7.8)) chooses one coupling per `(n, z)` with accuracy `1/(J_n + 1)`, `J_n → ∞`
(`exists_tendsto_atTop_eventually`, as in `theorem110_of_inputs`).

* `exists_couplingFamily`: for every walk family on `(V̄_n[V], Ē_n[V])` (eventually a walk), couplings `Q n z` of the walk from
  `z^n` with the Wiener law, chosen before `ε`, with `lim_n sup_{z ∈ U} Q n z[sup ≥ ε] = 0` for every `ε > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Revised

variable {d : ℕ} {U V D : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- **One family of couplings with (7.1) for all `ε`** (Theorem 7.1, the diagonal argument), for every walk family on
`(V̄_n[V], Ē_n[V])` that is eventually a walk, under each set of hypotheses of Theorem 7.1. The event is the one of (1.19),
`sup_{t : X^n_{t∧τ^n_U} ≠ ∞} |X^n_{t∧τ^n_U} - X_{t∧τ_U}| ≥ ε` (`stoppedSup`), measured by outer measure. -/
theorem exists_couplingFamily (hS : Domains d U V D) {μ : Measure (Euc d)} (hμ : IsAdmissible D μ)
    (hG : IsTilingSequenceFor G D)
    (hcase : (μ = volume.restrict D ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
      ((∀ n, Finite (G n).V) ∧ ShapeCondition G))
    (e : (n : ℕ) → (G n).V → ℕ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V))
    (hw : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) V μ (𝓧 n)) :
    ∃ Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d),
      (∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure (Q n z) ∧
        (Q n z).map Prod.fst = (𝓧 n).P v ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε ≤
        stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U ((𝓧 n).trajectory p.1)
          (targetPath U D A z p.2).path}) atTop (𝓝 0) := by
  classical
  -- the property of a coupling at level `n`, for the accuracy `1 / (j + 1)`
  let Good : (j n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d) → Prop := fun j n z Q =>
    ∃ v, startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure Q ∧ Q.map Prod.fst = (𝓧 n).P v ∧
      Q.map Prod.snd = euclideanWienerLaw d ∧
      Q {p | ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤
        stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U ((𝓧 n).trajectory p.1)
          (targetPath U D A z p.2).path} ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))
  have hstep : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ z ∈ U, ∃ Q, Good j n z Q := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    filter_upwards [eventually_exists_coupling hS hμ hG hcase e hA hF hpos, hw, eventually_startRule hS hG e]
      with n hn hwn hrule z hz
    obtain ⟨v, hv⟩ := (hrule z (hS.subset_V hz)).1
    obtain ⟨Q, hQp, hQ₁, hQ₂, hQ⟩ := hn z hz v hv (𝓧 n) hwn
    exact ⟨Q, v, hv, hQp, hQ₁, hQ₂, hQ⟩
  obtain ⟨J, hJ, hJev⟩ := exists_tendsto_atTop_eventually hstep
  have key : ∀ n z, ∃ Q : Measure ((𝓧 n).Ω × BrownianPath d), (∃ Q', Good (J n) n z Q') → Good (J n) n z Q := by
    intro n z
    by_cases h : ∃ Q', Good (J n) n z Q'
    · obtain ⟨Q', hQ'⟩ := h
      exact ⟨Q', fun _ => hQ'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using key
  refine ⟨Q, ?_, fun ε hε => ?_⟩
  · filter_upwards [hJev] with n hn z hz
    obtain ⟨v, hv, hp, h₁, h₂, -⟩ := hQ n z (hn z hz)
    exact ⟨v, hv, hp, h₁, h₂⟩
  · refine tendsto_zero_of_forall_eventually_le fun η hη => ?_
    have hlim : Tendsto (fun n => 1 / ((J n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hJ
    filter_upwards [hJev, hlim.eventually (gt_mem_nhds hε), hlim.eventually (gt_mem_nhds hη)] with n hn hnε hnη
    refine iSup₂_le fun z hz => ?_
    obtain ⟨v, hv, -, -, -, hE⟩ := hQ n z (hn z hz)
    refine le_trans (measure_mono fun p hp => ?_) (hE.trans (ENNReal.ofReal_le_ofReal hnη.le))
    exact (ENNReal.ofReal_le_ofReal hnε.le).trans hp

end ParameterizedWalk.Revised
