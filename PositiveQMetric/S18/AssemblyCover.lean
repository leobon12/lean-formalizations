import PositiveQMetric.S18.MicroscopicBin
import PositiveQMetric.S18.Constrained

/-!
# SV-18.15 for the scenes: the heavy bin and near-maximality on the menu path

Two inputs of `S18SceneData.hsurvScene` produced from this packet's step
theorems:

* `heavy_bin_of_cover` (SV-18.15, `exists_large_microscopic_bin`): the working
  labels covering the central half of the menu path (`working_labels_cover`), with
  visit intervals of length `≤ A s_i` and units in dyadic bins, give a bin `b` and
  labels `S0` of that bin with pairwise disjoint visit intervals, contained in the
  deterministic candidate grid of `b`, with the unit bound
  `v ≤ |S0| q_b` whenever `v ≤ ℓ₀/(12 A K)` (`K` the number of bins);
* `hnear_of_nearMax` (SV-18.14): the near-maximal event
  `C D[K](q₁,q₂) ≤ E[K](q₁,q₂) + δ s` with `D[K](q₁,q₂) = L` gives the scene's
  `hnear`, `C L - δ s ≤ E[K](q₁,q₂)`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.14: near-maximality on the menu path. -/
theorem hnear_of_nearMax {X : Type*} (D E : ExtMetric X) (K : Set X) (u v : K)
    {C L δ S : ℝ} (hC : 0 ≤ C) (hδS : 0 ≤ δ * S)
    (hnm : ENNReal.ofReal C * D.internal K (u, v) ≤ E.internal K (u, v) + ENNReal.ofReal (δ * S))
    (hL : D.internal K (u, v) = ENNReal.ofReal L) :
    ENNReal.ofReal (C * L - δ * S) ≤ E.internal K (u, v) := by
  rw [hL, ← ENNReal.ofReal_mul hC] at hnm
  rw [ENNReal.ofReal_sub _ hδS]
  exact tsub_le_iff_right.mpr hnm

/-- **SV-18.15, the heavy bin**: from the working-label cover of the central
half of the menu path, a bin `b` and its labels `S0 ⊆ grid b` with disjoint visit
intervals, units in the bin and `v ≤ |S0| q_b`. -/
theorem heavy_bin_of_cover {ι Lab β : Type*} [DecidableEq β] [DecidableEq Lab]
    (lab : ι → Lab) (hlab : Function.Injective lab) (α βi s : ι → ℝ) (key : ι → β)
    (Bins : Finset β) (qOf : β → ℝ) (grid : β → Finset Lab)
    {L A S ℓ₀ K v : ℝ} (hA : 0 < A) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (hK : 0 < K)
    (hL : ℓ₀ * S ≤ L)
    (hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i, α i < t ∧ t < βi i ∧ βi i - α i ≤ A * s i)
    (hkey : ∀ i, key i ∈ Bins) (hcard : (Bins.card : ℝ) ≤ K)
    (hdyadic : ∀ i, qOf (key i) * S ≤ s i ∧ s i ≤ 2 * qOf (key i) * S)
    (hgrid : ∀ i, lab i ∈ grid (key i)) (hv : v ≤ ℓ₀ / (12 * A * K)) :
    ∃ b ∈ Bins, ∃ S0 : Finset Lab, S0 ⊆ grid b ∧ v ≤ (S0.card : ℝ) * qOf b ∧
      ∃ Λ : Finset ι, S0 = Λ.map ⟨lab, hlab⟩ ∧ (∀ i ∈ Λ, key i = b) ∧
        (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → Disjoint (Icc (α i) (βi i)) (Icc (α j) (βi j))) ∧
        (∀ i ∈ Λ, qOf b * S ≤ s i ∧ s i ≤ 2 * qOf b * S) := by
  obtain ⟨b, hb, Λ, hkeyb, hdisj, hunit, hcount⟩ := exists_large_microscopic_bin α βi s key Bins
    qOf hA hS hℓ₀ hK hL hcover hkey hcard hdyadic
  refine ⟨b, hb, Λ.map ⟨lab, hlab⟩, ?_, ?_, Λ, rfl, hkeyb, hdisj, hunit⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    have := hgrid i
    rwa [hkeyb i hi] at this
  · rw [Finset.card_map]
    exact hv.trans hcount

end PositiveQMetric

#print axioms PositiveQMetric.hnear_of_nearMax
#print axioms PositiveQMetric.heavy_bin_of_cover
