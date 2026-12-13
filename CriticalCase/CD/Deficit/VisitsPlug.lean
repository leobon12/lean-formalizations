import CriticalCase.CD.Deficit.Visits
import CriticalCase.CD.Deficit.Osc

/-!
# VIS, unconditional (PLUG-7)

The conditional theorems of `CriticalCase/CD/Deficit/Visits.lean` (P-CD-VIS), `Deficit.ae_eventually_card_visits_box_le_of`,
`Deficit.ae_eventually_card_visits_le_of` and `Deficit.eq67_of`, with OSC's landed headline
`Deficit.ae_eventually_oscCol_le` (`CriticalCase/CD/Deficit/Osc.lean`) supplied for the binder `hOSC`. The white-noise
space ranges over `Ω : Type` (GCR-VIS-1, ruling CR17); the context `[NeZero d]` is the plan's ProbeA context.
Plug-in term from `planning/reports/P-CD-VIS.md` (binder order `fun hd hW => …`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- (6.7) on the box `[−R, R]^d`, for every large `N` (not only dyadic), unconditional. -/
theorem Deficit.ae_eventually_card_visits_box_le [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ HigherDimLFPP.Osc.box 0 R,
      (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
        Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4 :=
  Deficit.ae_eventually_card_visits_box_le_of (fun hd hW => Deficit.ae_eventually_oscCol_le hd hW) hd hW hR hB

/-- **VIS headline** (PACKETS-CD.md, card VIS, verbatim at `Ω : Type`; CD (6.7), l. 925–944): for `R ≥ 0` and `B > 0`,
almost surely, for all large `N`, every `x ∈ B̄(0, R)` has at most `(log N)⁴` times `k ∈ [N, 2N]` with
`V_k(x) ≤ B log N`. -/
theorem Deficit.ae_eventually_card_visits_le [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
      (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
        Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4 :=
  Deficit.ae_eventually_card_visits_le_of (fun hd hW => Deficit.ae_eventually_oscCol_le hd hW) hd hW hR hB

/-- **Node `cd.lem.6.1#eq6.7`** (contract `cd.lem.6.1#eq6.7@crit-1`; CD l. 925–944), unconditional: for each fixed
`B > 0` and the box `J = [−R, R]^d`, almost surely, for all large dyadic `N = 2^j`,
`sup_{x ∈ J} #{k ∈ [N, 2N] : V_k(x) ≤ B log N} ≤ (log N)⁴`. -/
theorem Deficit.eq67 [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R)
    (hB : 0 < B) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ∀ x ∈ HigherDimLFPP.Osc.box 0 R,
      (((Finset.Icc (2 ^ j) (2 ^ (j + 1))).filter fun k : ℕ =>
        Deficit.defV P W k x ω ≤ B * Real.log ((2 : ℝ) ^ j)).card : ℝ) ≤ Real.log ((2 : ℝ) ^ j) ^ 4 :=
  Deficit.eq67_of (fun hd hW => Deficit.ae_eventually_oscCol_le hd hW) hd hW hR hB

end CriticalCase.CD
