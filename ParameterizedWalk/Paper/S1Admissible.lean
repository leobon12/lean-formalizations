import ParameterizedWalk.Capacity.QuasiOpen
import ParameterizedWalk.Capacity.BridgeB1
import ParameterizedWalk.Capacity.BridgeB2
import ParameterizedWalk.Frozen.DecayCondition
import ParameterizedWalk.Frozen.IsAdmissible

/-!
# Definition 1.3 of the revised paper: admissible measures (packet PW2-C1)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §1.3, PDF p. 4 (text lines 167–178). Rulings
W31, W38: Definition 1.3(b) is formalized as printed, with Brownian 1-capacity, quasi-open sets and full quasi-support
(`ParameterizedWalk/Capacity/`).

Setting of §1.3 (printed): `d ≥ 2`, `U ⊆ ℝ^d` a bounded connected Lipschitz domain, `D` a bounded open set with `Ū ⊆ D`.
The definition itself only involves `D`; the theorems that use it state the setting as hypotheses.

* `definition_1_3_decayCondition`: "`µ` satisfies the decay condition" (1.15);
* `definition_1_3`: `µ` is admissible;
* `definition_1_3_iff`: the printed "Equivalently" of (b);
* `definition_1_3_isFiniteOnCompacts`: the standing "Radon on `D`" clause follows from (a);
* `definition_1_3.isAdmissible`: an admissible measure in the printed sense is admissible in the sense of the old encoding
  `IsAdmissible` (bridge B1), so `theorem_1_8` follows from `theorem_1_8_of_isAdmissible` (ruling W38);
* `definition_1_3_iff_isAdmissible`: the two notions agree (bridges B1 and B2), for `d ≥ 2` and `D` bounded open.

The relation with the old encoding `IsAdmissible` (existence of a strict PCAF with Revuz measure `µ` and full support,
README §1.3) is the pair of bridges of track T7 (ruling W38), stated in `ParameterizedWalk/Capacity/Targets.lean`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace ParameterizedWalk.Paper

open BouRabeeGwynne

variable {d : ℕ}

/-- **Definition 1.3, last sentence** ("decay condition"). Revised paper, PDF p. 4.
Printed: "If a measure `µ` just satisfies (1.15), we say that it satisfies the decay condition", (1.15) being
`µ(B_r(z)) ≤ C r^{d−δ}` for all `r ∈ [0, 1)`, `z ∈ D`, for some `0 ≤ δ < 1` and `C > 0`.
Lean: literal; (1.15) with its constants is the frozen `DecayCondition D µ δ C`. -/
def definition_1_3_decayCondition (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  ∃ δ C : ℝ, DecayCondition D μ δ C

/-- **Definition 1.3** (admissible measure). Revised paper, PDF p. 4.
Printed: let `µ` be a non-negative Radon measure on `D`, extended to be zero outside of `D`; `µ` is admissible if (a) there
are `0 ≤ δ < 1`, `C > 0` with `µ(B_r(z)) ≤ C r^{d−δ}` for all `r ∈ [0, 1)`, `z ∈ D` (1.15), and (b) `µ` has full
quasi-support in `D` ("Equivalently, for all quasi-open sets `A ⊆ D`, `Cap(A) > 0` implies `µ(A) > 0`, where `Cap` is
Brownian 1-capacity in `D`").
Lean: literal (ruling W38). The standing clause "Radon on `D`, extended by zero" is `µ Dᶜ = 0` together with finiteness on compact
subsets of `D` (implied by (a): `definition_1_3_isFiniteOnCompacts`); (a) is `definition_1_3_decayCondition`; (b) is
`HasFullQuasiSupport D µ` (`D` is a quasi-support of `µ`, [FOT11] §4.6) for the capacity `brownianCapacity D` of Brownian
motion (speed 2, generator `Δ`, ruling W8) killed on leaving `D`; the printed "Equivalently" is `definition_1_3_iff`.
Proof: — (definition). -/
def definition_1_3 (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  (μ Dᶜ = 0 ∧ ∀ K : Set (Euc d), IsCompact K → K ⊆ D → μ K < ⊤) ∧
    definition_1_3_decayCondition D μ ∧ HasFullQuasiSupport D μ

variable {D : Set (Euc d)} {μ : Measure (Euc d)}

/-- **Definition 1.3, the printed "Equivalently" of (b)**: admissibility with (b) read as "every quasi-open `A ⊆ D` with
`Cap(A) > 0` has `µ(A) > 0`". Proof: `hasFullQuasiSupport_iff` (complements in `D` of quasi-open sets are exactly the
quasi-closed sets). -/
theorem definition_1_3_iff :
    definition_1_3 D μ ↔
      (μ Dᶜ = 0 ∧ ∀ K : Set (Euc d), IsCompact K → K ⊆ D → μ K < ⊤) ∧ definition_1_3_decayCondition D μ ∧
        ∀ A : Set (Euc d), A ⊆ D → IsQuasiOpen D A → 0 < brownianCapacity D A → 0 < μ A := by
  unfold definition_1_3
  rw [hasFullQuasiSupport_iff]

/-- The decay condition (1.15) makes `µ` finite on compact subsets of `D`: the standing "Radon on `D`" clause of
Definition 1.3 is implied by (a). -/
theorem definition_1_3_isFiniteOnCompacts (h : definition_1_3_decayCondition D μ) {K : Set (Euc d)}
    (hK : IsCompact K) (hKD : K ⊆ D) : μ K < ⊤ := by
  obtain ⟨δ, C, hδ⟩ := h
  obtain ⟨t, htK, htf, hcover⟩ := hK.finite_cover_balls (e := 1 / 2) (by norm_num)
  refine (measure_mono hcover).trans_lt (measure_biUnion_lt_top htf fun z hz => ?_)
  exact (hδ.2.2.2 z (hKD (htK hz)) (1 / 2) (by norm_num) (by norm_num)).trans_lt ENNReal.ofReal_lt_top

/-- An admissible measure satisfies the decay condition. -/
theorem definition_1_3.decayCondition (h : definition_1_3 D μ) : ∃ δ C : ℝ, DecayCondition D μ δ C := h.2.1

/-- An admissible measure vanishes off `D`. -/
theorem definition_1_3.measure_compl (h : definition_1_3 D μ) : μ Dᶜ = 0 := h.1.1

/-- An admissible measure has full quasi-support in `D`. -/
theorem definition_1_3.hasFullQuasiSupport (h : definition_1_3 D μ) : HasFullQuasiSupport D μ := h.2.2

/-- Admissibility from its three ingredients, the Radon clause being automatic. -/
theorem definition_1_3_of_decayCondition (hμ : μ Dᶜ = 0) (hdec : ∃ δ C : ℝ, DecayCondition D μ δ C)
    (hq : HasFullQuasiSupport D μ) : definition_1_3 D μ :=
  ⟨⟨hμ, fun _ hK hKD => definition_1_3_isFiniteOnCompacts hdec hK hKD⟩, hdec, hq⟩

/-- **Definition 1.3 implies the old encoding** `IsAdmissible` (bridge B1, `ParameterizedWalk.bridgeB1`): for `d ≥ 2` and a
bounded open `D`, a measure admissible in the printed sense has a strict PCAF with Revuz measure `µ` that is positive at all
positive times from every start. -/
theorem definition_1_3.isAdmissible (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (h : definition_1_3 D μ) : IsAdmissible D μ := by
  obtain ⟨⟨hμ, -⟩, ⟨δ, C, hdec⟩, hq⟩ := h
  exact (isAdmissible_iff_hasFullSupport_measurePCAF hd hD hDb).2
    ⟨hμ, ⟨δ, C, hdec⟩, bridgeB1 d D μ δ C hd hD hDb hμ hdec hq⟩

/-- **Definition 1.3 agrees with the old encoding** `IsAdmissible` (bridges B1 and B2, `ParameterizedWalk.bridgeB1`,
`ParameterizedWalk.bridgeB2`): for `d ≥ 2` and a bounded open `D`, `µ` is admissible in the printed sense iff it vanishes
off `D`, has the decay condition, and has a strict PCAF with Revuz measure `µ` that is positive at all positive times from
every start. In particular an `IsAdmissible` measure (e.g. one whose clock is strictly increasing from every start, as for
GMC in Remark 1.5) has full quasi-support. -/
theorem definition_1_3_iff_isAdmissible (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    definition_1_3 D μ ↔ IsAdmissible D μ := by
  refine ⟨definition_1_3.isAdmissible hd hD hDb, fun h => ?_⟩
  obtain ⟨hμ, ⟨δ, C, hdec⟩, hfs⟩ := (isAdmissible_iff_hasFullSupport_measurePCAF hd hD hDb).1 h
  exact definition_1_3_of_decayCondition hμ ⟨δ, C, hdec⟩ (bridgeB2 d D μ δ C hd hD hDb hμ hdec hfs)

end ParameterizedWalk.Paper
