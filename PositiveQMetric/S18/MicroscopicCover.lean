import PositiveQMetric.S18.MicroscopicBin
import PositiveQMetric.S18.CappedDensity

/-!
# SV-18.15: the microscopic labels cover the central half

Proposition 13.31, before (13.26), paper text lines 4411–4422 (PDF p. 83):
"Intersect profile levels, span-envelope levels, and lower crossing events.
The resulting inner balls cover a fixed central portion of the original
D-geodesic. Its outer visit intervals have lengths at most `A s_i`. Summing
… gives `Σ s_i ≥ c S`."

* `outer_visit_interval`: an inner visit `ρ(P t - z) < r/2` at an interior
  time, with the path ending outside radius `3r`, lies in an interval
  `(α,β)` whose endpoints are visits of the closed `3r`-ball.
* `sum_length_disjoint_Icc_le`: disjoint closed subintervals of `[m,M]` have
  total length `≤ M - m`.
* `labels_cover_sum`: if every central time has a label (site and radius)
  with an inner visit and a first-to-last visit span of the closed `3r`-ball
  bounded by `A s_label` (`SpanGood`-type bound), then some finite set of
  distinct labels has `Σ s ≥ L/(6A)`. Several selected intervals with the same
  label are charged once: they are disjoint subintervals of that label's
  visit span.
* `exists_label_of_counts`: at a central time, if the good labelled levels
  outnumber the span-bad levels, one level carries both (the density
  intersection of the source; the level densities come from SV-18.5/SV-18.12
  and the Lemma 2.9 / 13.14 inputs).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace PositiveQMetric

/-- The outer visit interval of an inner visit. -/
theorem outer_visit_interval {d : ℕ} {P : ℝ → Space d} {L t r : ℝ} {z : Space d}
    (hcont : ContinuousOn P (Icc 0 L)) (ht0 : 0 < t) (htL : t < L) (hr : 0 < r)
    (hz : cubicalRadius (P t - z) < r / 2) (hfar : 3 * r ≤ cubicalRadius (P L - z)) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < t ∧ t < β ∧ β ≤ L ∧
      cubicalRadius (P α - z) ≤ 3 * r ∧ cubicalRadius (P β - z) ≤ 3 * r := by
  set f : ℝ → ℝ := fun τ => cubicalRadius (P τ - z) with hf
  have hfc : ContinuousOn f (Icc 0 L) :=
    continuous_cubicalRadius.comp_continuousOn (hcont.sub continuousOn_const)
  obtain ⟨β, hβ, htβ, hfβ, -⟩ := exists_first_ge (c := 3 * r)
    (hfc.mono (Icc_subset_Icc ht0.le le_rfl)) (by change f t < 3 * r; linarith)
    ⟨L, ⟨htL.le, le_rfl⟩, hfar⟩
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousOn_iff.mp hfc t ⟨ht0.le, htL.le⟩ (3 * r - f t)
    (by change 0 < 3 * r - f t; linarith)
  have hmin : 0 < min t δ := lt_min ht0 hδ
  refine ⟨t - min t δ / 2, β, ?_, by linarith, htβ, hβ.2, ?_, le_of_eq hfβ⟩
  · have := min_le_left t δ; linarith
  · have hI : t - min t δ / 2 ∈ Icc 0 L := ⟨by have := min_le_left t δ; linarith, by linarith⟩
    have hd : dist (t - min t δ / 2) t < δ := by
      rw [Real.dist_eq]
      have := min_le_right t δ
      rw [abs_of_neg (by linarith)]
      linarith
    have := hδf _ hI hd
    rw [Real.dist_eq] at this
    have := (abs_lt.mp this).2
    change f (t - min t δ / 2) ≤ 3 * r
    linarith

/-- Pairwise disjoint closed subintervals of `[m,M]` have total length `≤ M-m`. -/
theorem sum_length_disjoint_Icc_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {m M : ℝ}
    (hab : ∀ i ∈ s, a i ≤ b i) (hsub : ∀ i ∈ s, m ≤ a i ∧ b i ≤ M)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hmM : m ≤ M) : ∑ i ∈ s, (b i - a i) ≤ M - m := by
  have hpd : (s : Set ι).PairwiseDisjoint fun i => Icc (a i) (b i) :=
    fun i hi j hj hij => hdisj i hi j hj hij
  have hvol : volume (⋃ i ∈ s, Icc (a i) (b i)) = ∑ i ∈ s, volume (Icc (a i) (b i)) :=
    measure_biUnion_finset hpd (fun i _ => measurableSet_Icc)
  have hle : volume (⋃ i ∈ s, Icc (a i) (b i)) ≤ volume (Icc m M) := by
    apply measure_mono
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨(hsub i hi).1.trans hxi.1, hxi.2.trans (hsub i hi).2⟩
  rw [hvol, Real.volume_Icc] at hle
  simp only [Real.volume_Icc] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => sub_nonneg.mpr (hab i hi))] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle

/-- SV-18.15: labels at every central time give `Σ s ≥ L/(6A)` over a finite
set of distinct labels. `lab t` is the label (site, radius) chosen at time
`t`; `span` is the label's visit-span bound. -/
theorem labels_cover_sum {d : ℕ} {κ : Type*} (P : ℝ → Space d) {L A : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hcont : ContinuousOn P (Icc 0 L))
    (site : κ → Space d) (rad : κ → ℝ) (s : κ → ℝ)
    (hrad : ∀ i, 0 < rad i)
    (hspan : ∀ i, ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L, cubicalRadius (P t₁ - site i) ≤ 3 * rad i →
      cubicalRadius (P t₂ - site i) ≤ 3 * rad i → t₂ - t₁ ≤ A * s i)
    (hlab : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i, cubicalRadius (P t - site i) < rad i / 2 ∧
      3 * rad i ≤ cubicalRadius (P L - site i)) :
    ∃ Λ : Finset κ, L / (6 * A) ≤ ∑ i ∈ Λ, s i := by
  classical
  -- per-time label and outer visit interval
  have hper : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i : κ, ∃ αβ : ℝ × ℝ,
      0 ≤ αβ.1 ∧ αβ.1 < t ∧ t < αβ.2 ∧ αβ.2 ≤ L ∧
      cubicalRadius (P αβ.1 - site i) ≤ 3 * rad i ∧ cubicalRadius (P αβ.2 - site i) ≤ 3 * rad i := by
    intro t ht
    obtain ⟨i, hi1, hi2⟩ := hlab t ht
    obtain ⟨α, β, h1, h2, h3, h4, h5, h6⟩ := outer_visit_interval hcont
      (by linarith [ht.1]) (by linarith [ht.2]) (hrad i) hi1 hi2
    exact ⟨i, (α, β), h1, h2, h3, h4, h5, h6⟩
  choose lab αβ hαβ using hper
  -- intervals indexed by central times
  let a : Icc (L / 4) (3 * L / 4) → ℝ := fun t => (αβ t.1 t.2).1
  let b : Icc (L / 4) (3 * L / 4) → ℝ := fun t => (αβ t.1 t.2).2
  have hcover : Icc (L / 4) (3 * L / 4) ⊆ ⋃ t : Icc (L / 4) (3 * L / 4), Ioo (a t) (b t) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hαβ x hx).2.1, (hαβ x hx).2.2.1⟩
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover (fun t => Ioo (a t) (b t))
    (fun _ => isOpen_Ioo) hcover
  have hab : ∀ t ∈ T, a t ≤ b t := fun t _ =>
    ((hαβ t.1 t.2).2.1.trans (hαβ t.1 t.2).2.2.1).le
  obtain ⟨T', hT'T, hdisj, hvol⟩ := exists_disjoint_interval_subfamily a b T hab
  have hcovT : Icc (L / 4) (3 * L / 4) ⊆ ⋃ t ∈ T, Icc (a t) (b t) := by
    intro x hx
    have := hT hx
    simp only [mem_iUnion] at this
    obtain ⟨t, ht, hxt⟩ := this
    exact mem_iUnion₂.mpr ⟨t, ht, Ioo_subset_Icc_self hxt⟩
  have hlarge : L / 2 ≤ 3 * ∑ t ∈ T', (b t - a t) := by
    have h1 := (measure_mono hcovT).trans hvol
    rw [Real.volume_Icc] at h1
    have h0 : 0 ≤ ∑ t ∈ T', (b t - a t) :=
      Finset.sum_nonneg fun t ht => sub_nonneg.mpr (hab t (hT'T ht))
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    linarith
  -- group the selected intervals by label
  let labT : Icc (L / 4) (3 * L / 4) → κ := fun t => lab t.1 t.2
  let Λ : Finset κ := T'.image labT
  have hgroup : ∑ t ∈ T', (b t - a t) =
      ∑ i ∈ Λ, ∑ t ∈ T'.filter (fun t => labT t = i), (b t - a t) :=
    (Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem labT ht) _).symm
  have hfiber : ∀ i ∈ Λ, ∑ t ∈ T'.filter (fun t => labT t = i), (b t - a t) ≤ A * s i := by
    intro i hi
    set F := T'.filter (fun t => labT t = i) with hF
    obtain ⟨t', ht'T, ht'i⟩ := Finset.mem_image.mp hi
    have hFne : F.Nonempty := ⟨t', Finset.mem_filter.mpr ⟨ht'T, ht'i⟩⟩
    · obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image F a hFne
      obtain ⟨t₁, ht₁, hmax⟩ := Finset.exists_max_image F b hFne
      have hlab₀ : labT t₀ = i := (Finset.mem_filter.mp ht₀).2
      have hlab₁ : labT t₁ = i := (Finset.mem_filter.mp ht₁).2
      have hsum := sum_length_disjoint_Icc_le F a b
        (fun t ht => hab t (hT'T (Finset.mem_filter.mp ht).1))
        (fun t ht => ⟨hmin t ht, hmax t ht⟩)
        (fun t ht t' ht' htt' => hdisj t (Finset.mem_filter.mp ht).1 t'
          (Finset.mem_filter.mp ht').1 htt')
        ((hmin t₁ ht₁).trans (hab t₁ (hT'T (Finset.mem_filter.mp ht₁).1)))
      have hs := hspan i (a t₀) ⟨(hαβ t₀.1 t₀.2).1, ((hαβ t₀.1 t₀.2).2.1.trans
          (hαβ t₀.1 t₀.2).2.2.1).le.trans (hαβ t₀.1 t₀.2).2.2.2.1⟩
        (b t₁) ⟨(hαβ t₁.1 t₁.2).1.trans ((hαβ t₁.1 t₁.2).2.1.trans
          (hαβ t₁.1 t₁.2).2.2.1).le, (hαβ t₁.1 t₁.2).2.2.2.1⟩
        (hlab₀ ▸ (hαβ t₀.1 t₀.2).2.2.2.2.1) (hlab₁ ▸ (hαβ t₁.1 t₁.2).2.2.2.2.2)
      linarith
  refine ⟨Λ, ?_⟩
  have h3 : ∑ t ∈ T', (b t - a t) ≤ A * ∑ i ∈ Λ, s i := by
    rw [hgroup, Finset.mul_sum]
    exact Finset.sum_le_sum hfiber
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- SV-18.15, density intersection at one central time: if the levels carrying
a good label outnumber the span-bad levels (both subsets of a finite window),
one level carries a good label and a good span. -/
theorem exists_label_of_counts {G₁ G₂ W : Set ℤ} (hW : W.Finite) (h₂ : G₂ ⊆ W)
    (hlt : G₂.ncard < G₁.ncard) : ∃ j ∈ G₁, j ∉ G₂ := by
  by_contra hno
  push Not at hno
  exact absurd (Set.ncard_le_ncard (fun j hj => hno j hj) (hW.subset h₂)) (not_le.mpr hlt)

end PositiveQMetric

#print axioms PositiveQMetric.outer_visit_interval
#print axioms PositiveQMetric.sum_length_disjoint_Icc_le
#print axioms PositiveQMetric.labels_cover_sum
#print axioms PositiveQMetric.exists_label_of_counts
