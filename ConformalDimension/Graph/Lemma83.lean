import ConformalDimension.Graph.Lemma83Lower
import ConformalDimension.Graph.NetCrossing

/-!
# Lemma 8.3 and the packaged (8.5), (8.6) (blueprint A §A8.2–§A8.3; packet PA-34)

Deterministic setting: `D : ContMetric d` with `D.IsLength` and `[ProperSpace D.Space]` (where needed), parameters
`ParamsA α ζ η` (blueprint A (PA)), scale `R₀ > 0` (the paper: `R₀ = 1`), and any net system `N : NetSystem D α ζ η R₀`
(e.g. maximal `r_j`-separated sets, `NetSystem.nonempty`).

* `weights_85`: **(8.5)** for one vertex — `π(v) > 0`, `η ≤ ρ(v) ≤ 1 − η`, `ρ(v) = β` at levels `≤ 0`, and
  `η π(w) ≤ π(v) ≤ η⁻¹ π(w)` for `w ∼ v`;
* `crossing_86`: **(8.6)** (= `Vtx.one_le_sum_rhoStar`);
* `lemma83`: **Lemma 8.3** `η⁷ P(v, w) ≤ d_G(v, w) ≤ (2 + 4/η) P(v, w)` for distinct vertices.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ} {D : ContMetric d} {α ζ η R₀ : ℝ} {N : NetSystem D α ζ η R₀}

/-- **(8.5)** `π(v) > 0`; `η ≤ ρ(v) ≤ 1 − η`; `ρ(v) = β = 32α` if `lev v ≤ 0`; `η ≤ π(v)/π(w) ≤ η⁻¹` for `v ∼ w`. -/
theorem weights_85 (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) (v : Vtx N) :
    0 < v.pi ∧ η ≤ v.rho ∧ v.rho ≤ 1 - η ∧ (v.lev ≤ 0 → v.rho = 32 * α) ∧
      ∀ w : Vtx N, v.Adj w → η * w.pi ≤ v.pi ∧ η * v.pi ≤ w.pi :=
  ⟨Vtx.pi_pos hP v, Vtx.eta_le_rho hP v, Vtx.rho_le hP hR₀ v, fun h => Vtx.rho_of_nonpos hP h,
    fun _ hw => ⟨Vtx.pi_adj hP hR₀ hw, Vtx.pi_adj hP hR₀ hw.symm⟩⟩

/-- **(8.6)** A horizontal level-`j` chain from a ball meeting `B_{r_{j−1}}(y)` to a ball leaving `B_{2r_{j−1}}(y)` has
`Σ_{i<n} min(ρ_*(v_i), ρ_*(v_{i+1})) ≥ 1`. -/
theorem crossing_86 (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    {j : ℤ} (y : Rd d) (v : ℕ → Vtx N) (n : ℕ) (hlev : (v 0).lev = j)
    (hadj : ∀ i < n, (v i).Adj (v (i + 1)))
    (h0 : ({p | D.1 ((v 0).pt, p) < 4 * rScale α R₀ j} ∩ {p | D.1 (y, p) < rScale α R₀ (j - 1)}).Nonempty)
    (hn : ¬{z | D.1 ((v n).pt, z) < 4 * rScale α R₀ j} ⊆ {z | D.1 (y, z) < 2 * rScale α R₀ (j - 1)}) :
    1 ≤ ∑ i ∈ Finset.range n, min (v i).rhoStar (v (i + 1)).rhoStar :=
  Vtx.one_le_sum_rhoStar hL hP hR₀ y v n hlev hadj h0 hn

/-- **Lemma 8.3** (finite-path comparison): for distinct vertices `v, w`,
`η⁷ P(v, w) ≤ d_G(v, w) ≤ (2 + 4/η) P(v, w)`, where `P(v, w) = max(π(anc_k v), π(anc_k w))`, `k = k(v, w)`. -/
theorem lemma83 (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {v w : Vtx N}
    (hvw : v ≠ w) : η ^ 7 * v.P w ≤ v.dG w ∧ v.dG w ≤ (2 + 4 / η) * v.P w :=
  ⟨Vtx.eta7_P_le_dG hP hR₀ hL hvw, Vtx.dG_le_P hP hR₀ v w⟩

end ConformalDimension.Graph
