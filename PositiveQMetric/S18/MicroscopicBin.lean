import PositiveQMetric.S18.CoverSavings

/-!
# SV-18.15: uniform microscopic covering and one large label bin

Proposition 13.31, display (13.26), paper text lines 4415–4426 (PDF p. 83):
"The resulting inner balls cover a fixed central portion of the original
D-geodesic. Its outer visit intervals have lengths at most `A s_i`. Summing
and binning by radius, disjoint spatial color, profile, and dyadic unit gives
`N` visited labels with `ε^{B₀}/2 ≤ q ≤ ε^{θ₀}`, `s_i ∈ [qS,2qS]`,
`Nq ≥ v_ε = c(log ε⁻¹)^{-2}`."

The deterministic core, pointwise on the near-maximal event intersected with
the common environment:

* `cover_sum_units`: if every central time of the `D[K]`-geodesic on `[0,L]`
  lies inside the outer visit interval `(α_i,β_i)` of some label `i` with
  `β_i - α_i ≤ A s_i` (the interval is a function of the label), there is a
  finite set of labels with pairwise disjoint intervals and
  `Σ s_i ≥ L/(6A)` (compactness and the greedy selection of SV-18.4);
* `exists_heavy_bin`: among at most `K` bins one carries `≥ 1/K` of the sum;
* `dyadic_bin_lower_count`: in a dyadic bin `s_i ∈ [qS,2qS]`, `Nq ≥ Σs_i/(2S)`;
* `exists_large_microscopic_bin`: with `L ≥ ℓ₀ S` this gives a bin with
  `N q ≥ ℓ₀/(12 A K)`, the source's `v_ε` once `K ≤ C (log ε⁻¹)²`, and the
  unit bounds `ε^{B₀}/2 ≤ q ≤ ε^{θ₀}` from `s_i/S ∈ [ε^{B₀}, ε^{θ₀}]`.

The density inputs that produce the per-time labels (admissible profile
levels from SV-18.5, span envelopes of Lemma 13.14, crossing levels) and the
unit bounds (13.2 with Gaussian maxima; occupation) are not reproved here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace PositiveQMetric

/-- SV-18.15: a covering of the central half by outer visit intervals of
labels gives a disjoint finite label set with `Σ s_i ≥ L/(6A)`. -/
theorem cover_sum_units {ι : Type*} (α β s : ι → ℝ) {L A : ℝ} (hL : 0 ≤ L) (hA : 0 < A)
    (hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i, α i < t ∧ t < β i ∧ β i - α i ≤ A * s i) :
    ∃ Λ : Finset ι, (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → Disjoint (Icc (α i) (β i)) (Icc (α j) (β j))) ∧
      L / (6 * A) ≤ ∑ i ∈ Λ, s i := by
  classical
  choose lab hlab using hcover
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (L / 4) (3 * L / 4) => Ioo (α (lab t.1 t.2)) (β (lab t.1 t.2)))
    (fun _ => isOpen_Ioo)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hlab x hx).1, (hlab x hx).2.1⟩)
  let Λ₀ : Finset ι := T.image fun t : Icc (L / 4) (3 * L / 4) => lab t.1 t.2
  have hab : ∀ i ∈ Λ₀, α i ≤ β i := by
    intro i hi
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hi
    exact ((hlab t.1 t.2).1.trans (hlab t.1 t.2).2.1).le
  obtain ⟨Λ, hΛ, hdisj, hvol⟩ := exists_disjoint_interval_subfamily α β Λ₀ hab
  have hcov : Icc (L / 4) (3 * L / 4) ⊆ ⋃ i ∈ Λ₀, Icc (α i) (β i) := by
    intro x hx
    have := hT hx
    simp only [mem_iUnion] at this
    obtain ⟨t, ht, hxt⟩ := this
    exact mem_iUnion₂.mpr ⟨lab t.1 t.2, Finset.mem_image_of_mem _ ht, Ioo_subset_Icc_self hxt⟩
  have hsum0 : 0 ≤ ∑ i ∈ Λ, (β i - α i) :=
    Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hab i (hΛ hi))
  have hlarge : L / 2 ≤ 3 * ∑ i ∈ Λ, (β i - α i) := by
    have h1 := (measure_mono hcov).trans hvol
    rw [Real.volume_Icc] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    linarith
  have hlen : ∀ i ∈ Λ, β i - α i ≤ A * s i := by
    intro i hi
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (hΛ hi)
    exact (hlab t.1 t.2).2.2
  refine ⟨Λ, hdisj, ?_⟩
  have h3 : ∑ i ∈ Λ, (β i - α i) ≤ A * ∑ i ∈ Λ, s i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hlen
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Pigeonhole for sums: one of at most `K` bins carries `≥ 1/K` of the sum. -/
theorem exists_heavy_bin {ι β : Type*} [DecidableEq β] (Λ : Finset ι) (key : ι → β)
    (s : ι → ℝ) (Bins : Finset β) (hkey : ∀ i ∈ Λ, key i ∈ Bins) {K T : ℝ}
    (hK : 0 < K) (hcard : (Bins.card : ℝ) ≤ K) (hT : 0 < T) (hsum : T ≤ ∑ i ∈ Λ, s i) :
    ∃ b ∈ Bins, T / K ≤ ∑ i ∈ Λ.filter (fun i => key i = b), s i := by
  by_contra hno
  push Not at hno
  have hfib : ∑ i ∈ Λ, s i = ∑ b ∈ Bins, ∑ i ∈ Λ.filter (fun i => key i = b), s i :=
    (Finset.sum_fiberwise_of_maps_to hkey s).symm
  have hne : Bins.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hfib, h, Finset.sum_empty] at hsum
    linarith
  have hlt : ∑ b ∈ Bins, ∑ i ∈ Λ.filter (fun i => key i = b), s i < ∑ _b ∈ Bins, T / K :=
    Finset.sum_lt_sum_of_nonempty hne hno
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have : (Bins.card : ℝ) * (T / K) ≤ T := by
    rw [mul_div_assoc', div_le_iff₀ hK]; nlinarith
  linarith

/-- In a dyadic bin (`s_i ≤ 2qS`), the count satisfies `N q ≥ Σ s_i/(2S)`. -/
theorem dyadic_bin_lower_count {ι : Type*} (Λ : Finset ι) (s : ι → ℝ) {q S : ℝ}
    (hS : 0 < S) (hs : ∀ i ∈ Λ, s i ≤ 2 * q * S) :
    (∑ i ∈ Λ, s i) / (2 * S) ≤ (Λ.card : ℝ) * q := by
  have h1 : ∑ i ∈ Λ, s i ≤ ∑ _i ∈ Λ, 2 * q * S := Finset.sum_le_sum hs
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- SV-18.15, assembled deterministic core: a heavy dyadic bin with
`Nq ≥ ℓ₀/(12 A K)` and disjoint outer visit intervals. The key of a label
records radius, colour, profile and the dyadic unit; within one key all units
lie in `[qS, 2qS]` (`hdyadic`). -/
theorem exists_large_microscopic_bin {ι β : Type*} [DecidableEq β]
    (α βi s : ι → ℝ) (key : ι → β) (Bins : Finset β) (qOf : β → ℝ)
    {L A S ℓ₀ K : ℝ} (hA : 0 < A) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (hK : 0 < K)
    (hL : ℓ₀ * S ≤ L)
    (hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i, α i < t ∧ t < βi i ∧ βi i - α i ≤ A * s i)
    (hkey : ∀ i, key i ∈ Bins) (hcard : (Bins.card : ℝ) ≤ K)
    (hdyadic : ∀ i, qOf (key i) * S ≤ s i ∧ s i ≤ 2 * qOf (key i) * S) :
    ∃ b ∈ Bins, ∃ Λ : Finset ι,
      (∀ i ∈ Λ, key i = b) ∧
      (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → Disjoint (Icc (α i) (βi i)) (Icc (α j) (βi j))) ∧
      (∀ i ∈ Λ, qOf b * S ≤ s i ∧ s i ≤ 2 * qOf b * S) ∧
      ℓ₀ / (12 * A * K) ≤ (Λ.card : ℝ) * qOf b := by
  classical
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  obtain ⟨Λ, hdisj, hsum⟩ := cover_sum_units α βi s hL0 hA hcover
  have hT : 0 < ℓ₀ * S / (6 * A) := by positivity
  have hsum' : ℓ₀ * S / (6 * A) ≤ ∑ i ∈ Λ, s i :=
    le_trans (div_le_div_of_nonneg_right hL (by positivity)) hsum
  obtain ⟨b, hb, hbsum⟩ := exists_heavy_bin Λ key s Bins (fun i _ => hkey i) hK hcard hT hsum'
  refine ⟨b, hb, Λ.filter (fun i => key i = b), fun i hi => (Finset.mem_filter.mp hi).2,
    fun i hi j hj hij => hdisj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij,
    fun i hi => (Finset.mem_filter.mp hi).2 ▸ hdyadic i, ?_⟩
  have hcount := dyadic_bin_lower_count (Λ.filter (fun i => key i = b)) s hS
    (fun i hi => (Finset.mem_filter.mp hi).2 ▸ (hdyadic i).2)
  have h1 : ℓ₀ / (12 * A * K) = (ℓ₀ * S / (6 * A) / K) / (2 * S) := by
    field_simp
    ring
  rw [h1]
  exact le_trans (div_le_div_of_nonneg_right hbsum (by positivity)) hcount

end PositiveQMetric

#print axioms PositiveQMetric.cover_sum_units
#print axioms PositiveQMetric.exists_heavy_bin
#print axioms PositiveQMetric.dyadic_bin_lower_count
#print axioms PositiveQMetric.exists_large_microscopic_bin
