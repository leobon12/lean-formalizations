import PositiveQMetric.S06.SectionPenalty
import PositiveQMetric.S06.Barrier
import PositiveQMetric.S09.Coarea
import PositiveQMetric.S09.Entropy

/-!
# A uniform coefficient for replacement-section barriers (SV-09.10)

Blueprint step SV-09.10; paper Lemma 9.2, (9.7) and the subset estimate before
(9.5), PDF pp. 34–35, text lines 1846–1872.

Deterministic part. For the literal averaged section penalty of (6.1)
(`sectionPenalty`), the old mark `A` with barrier `Z`, and its replacement `A'`
with refreshed barrier `Z'`:

* the old **common** minimizing section `x(t)` (minimizing outside a null set of
  levels, as for the SV-09.9 polygonal section) is retained, with an unchanged
  barrier value, at every level where it lies outside the buffer `V`;
* at the remaining levels `E = {t ∈ I : x(t) ∈ V}` the replacement contains a
  point of the new core crossing, whose barrier `Zc t` is charged instead
  (the old nonnegative penalty is dropped).

Hence the penalty increase is at most `|I|⁻¹ ∫_E Zc`, and the subset coarea
estimate SV-09.2 on the full replacement interval `J ⊇ E` gives the
entropy form `Δ ≤ c⁻¹ ℓ (1 + log A + log (δ/ℓ))`, `ℓ = |E|/|I|`, `|J|/|I| ≤ δ`;
the positive part vanishes when `ℓ = 0`.

Probabilistic part. The coefficient `P_S` combines finitely many nonnegative
variables with exponential moments; `sq_sup_moment_le` bounds the second
moment of its maximum over all blocks by the logarithm of the summed moments
(a union bound in exponential form), which gives `‖max_S P_S‖₂ ≤ C(K+s+L+1)`
once the block count is `≤ C 2^{dK}` and each moment is `≤ e^{C(K+s+L+1)}`.
No independence between blocks is used.
-/

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

section Deterministic

/-- The pointwise comparison of section minima behind SV-09.10. -/
theorem sectionMinimum_replacement_sub_le {E : Type*} [TopologicalSpace E] [T2Space E]
    {A A' V : Set E} {coord Z Z' : E → ℝ}
    (hA : IsCompact A) (hA' : IsCompact A') (hcoord : Continuous coord)
    (hZ0 : ∀ x ∈ A, 0 ≤ Z x) (hZc : Continuous Z) (hZ'c : Continuous Z')
    (hret : A \ V ⊆ A') (hZeq : ∀ x ∈ A \ V, Z' x = Z x)
    {t : ℝ} (htA : t ∈ coord '' A) (htA' : t ∈ coord '' A')
    {x : E} (hx : x ∈ A) (hxt : coord x = t)
    (hxmin : Z x = sectionMinimum A coord Z ⟨t, htA⟩)
    {zc : ℝ} (hcross : x ∈ V → ∃ y ∈ A', coord y = t ∧ Z' y ≤ zc) :
    sectionMinimum A' coord Z' ⟨t, htA'⟩ - sectionMinimum A coord Z ⟨t, htA⟩ ≤
      (V.indicator (fun _ => zc)) x := by
  by_cases hxV : x ∈ V
  · obtain ⟨y, hy, hyt, hyz⟩ := hcross hxV
    have h1 := sectionMinimum_le hA' hcoord hZ'c.continuousOn ⟨t, htA'⟩ hy hyt
    have h2 := sectionMinimum_nonneg hA hcoord hZc.continuousOn hZ0 ⟨t, htA⟩
    rw [indicator_of_mem hxV]
    linarith
  · have hxA' : x ∈ A' := hret ⟨hx, hxV⟩
    have h1 := sectionMinimum_le hA' hcoord hZ'c.continuousOn ⟨t, htA'⟩ hxA' hxt
    rw [hZeq x ⟨hx, hxV⟩, hxmin] at h1
    rw [indicator_of_notMem hxV]
    linarith

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- **SV-09.10, integrated penalty comparison.** The increase of the literal
section penalty is at most the normalized integral of the crossing barrier over
the affected levels of the old common minimizing section. -/
theorem sectionPenalty_replacement_sub_le {A A' V : Set E} {coord Z Z' : E → ℝ}
    {a b : ℝ} (hab : a < b) (hA : IsCompact A) (hA' : IsCompact A')
    (hcoord : Continuous coord) (hZ0 : ∀ x ∈ A, 0 ≤ Z x)
    (hZc : Continuous Z) (hZ'c : Continuous Z')
    (hcov : Icc a b ⊆ coord '' A) (hcov' : Icc a b ⊆ coord '' A')
    (hret : A \ V ⊆ A') (hZeq : ∀ x ∈ A \ V, Z' x = Z x)
    (x : ℝ → E) (Nset : Set ℝ) (hN : volume Nset = 0)
    (hx : ∀ t ∈ Icc a b, t ∉ Nset → x t ∈ A ∧ coord (x t) = t ∧
      ∀ y ∈ A, coord y = t → Z (x t) ≤ Z y)
    {Eset : Set ℝ} (hEset : Eset = {t | t ∈ Icc a b ∧ x t ∈ V}) (hEm : MeasurableSet Eset)
    (Zc : ℝ → ℝ) (hZcE : IntegrableOn Zc Eset)
    (hcross : ∀ t ∈ Eset, ∃ y ∈ A', coord y = t ∧ Z' y ≤ Zc t) :
    sectionPenalty A' coord Z' a b hcov' - sectionPenalty A coord Z a b hcov ≤
      (b - a)⁻¹ * ∫ t in Eset, Zc t := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint := integrable_sectionMinimum_interval hA hcoord hZc hcov
  have hint' := integrable_sectionMinimum_interval hA' hcoord hZ'c hcov'
  have hEsub : Eset ⊆ Icc a b := by rw [hEset]; exact fun t ht => ht.1
  have hind : Integrable (Eset.indicator Zc) volume := (integrable_indicator_iff hEm).mpr hZcE
  have hind' : Integrable (fun t : Icc a b => Eset.indicator Zc t.val)
      (sectionLevelMeasure a b) := by
    rw [sectionLevelMeasure]
    have hIcc : MeasurableSet (Icc a b) := measurableSet_Icc
    exact (MeasurableEmbedding.subtype_coe hIcc).integrable_map_iff.mp
      (by rw [map_comap_subtype_coe hIcc]; exact hind.restrict)
  have hpoint : ∀ t : Icc a b, t.val ∉ Nset →
      sectionMinimum A' coord Z' ⟨t.val, hcov' t.property⟩ -
        sectionMinimum A coord Z ⟨t.val, hcov t.property⟩ ≤ Eset.indicator Zc t.val := by
    intro t htN
    obtain ⟨hxA, hxt, hxle⟩ := hx t.val t.property htN
    have hxmin : Z (x t.val) = sectionMinimum A coord Z ⟨t.val, hcov t.property⟩ := by
      have h1 : Z (x t.val) ≤ sectionMinimum A coord Z ⟨t.val, hcov t.property⟩ :=
        le_sectionMinimum (c := Z (x t.val)) hA hcoord hZc.continuousOn
          ⟨t.val, hcov t.property⟩ fun y hy hyt => hxle y hy hyt
      have h2 : sectionMinimum A coord Z ⟨t.val, hcov t.property⟩ ≤ Z (x t.val) :=
        sectionMinimum_le hA hcoord hZc.continuousOn _ hxA hxt
      exact le_antisymm h1 h2
    have h := sectionMinimum_replacement_sub_le hA hA' hcoord hZ0 hZc hZ'c hret hZeq
      (hcov t.property) (hcov' t.property) hxA hxt hxmin (zc := Zc t.val)
      (fun hxV => hcross t.val (by rw [hEset]; exact ⟨t.property, hxV⟩))
    by_cases hxV : x t.val ∈ V
    · have htE : t.val ∈ Eset := by rw [hEset]; exact ⟨t.property, hxV⟩
      rw [indicator_of_mem hxV] at h
      rw [indicator_of_mem htE]
      exact h
    · have htE : t.val ∉ Eset := by rw [hEset]; exact fun h' => hxV h'.2
      rw [indicator_of_notMem hxV] at h
      rw [indicator_of_notMem htE]
      exact h
  have hnull : sectionLevelMeasure a b {t | t.val ∈ Nset} = 0 := by
    have hIcc : MeasurableSet (Icc a b) := measurableSet_Icc
    rw [sectionLevelMeasure, (MeasurableEmbedding.subtype_coe hIcc).comap_apply]
    exact measure_mono_null (fun y ⟨t, ht, hty⟩ => hty ▸ ht) hN
  have hae : ∀ᵐ t ∂(sectionLevelMeasure a b),
      sectionMinimum A' coord Z' ⟨t.val, hcov' t.property⟩ -
        sectionMinimum A coord Z ⟨t.val, hcov t.property⟩ ≤ Eset.indicator Zc t.val := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht using hpoint t ht
  have hmono := integral_mono_ae (hint'.sub hint) hind' hae
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub hint' hint] at hmono
  have hEint : (∫ t : Icc a b, Eset.indicator Zc t.val ∂sectionLevelMeasure a b) =
      ∫ t in Eset, Zc t := by
    rw [sectionLevelMeasure, integral_subtype_comap (measurableSet_Icc : MeasurableSet (Icc a b)),
      integral_indicator hEm, Measure.restrict_restrict hEm, inter_eq_left.mpr hEsub]
  rw [hEint] at hmono
  unfold sectionPenalty
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hba.le)

/-- **SV-09.10, entropy form.** With the level tail of the crossing barrier on the
full replacement interval `J ⊇ E` (amplitude `Aamp ≥ 1`, rate `c`), and
`|J| ≤ δ |I|`, the positive part of the penalty increase is at most
`c⁻¹ ℓ (1 + log Aamp + log (δ/ℓ))` for `ℓ = |E|/|I| > 0`, and vanishes if `ℓ = 0`. -/
theorem sectionPenalty_replacement_posPart_le {A A' V : Set E} {coord Z Z' : E → ℝ}
    {a b : ℝ} (hab : a < b) (hA : IsCompact A) (hA' : IsCompact A')
    (hcoord : Continuous coord) (hZ0 : ∀ x ∈ A, 0 ≤ Z x)
    (hZc : Continuous Z) (hZ'c : Continuous Z')
    (hcov : Icc a b ⊆ coord '' A) (hcov' : Icc a b ⊆ coord '' A')
    (hret : A \ V ⊆ A') (hZeq : ∀ x ∈ A \ V, Z' x = Z x)
    (x : ℝ → E) (Nset : Set ℝ) (hN : volume Nset = 0)
    (hx : ∀ t ∈ Icc a b, t ∉ Nset → x t ∈ A ∧ coord (x t) = t ∧
      ∀ y ∈ A, coord y = t → Z (x t) ≤ Z y)
    {Eset J : Set ℝ} (hEset : Eset = {t | t ∈ Icc a b ∧ x t ∈ V}) (hEm : MeasurableSet Eset)
    (hEJ : Eset ⊆ J) (hJ : MeasurableSet J) (hJfin : volume J < ⊤)
    (hJpos : 0 < volume.real J) {δ : ℝ} (hJδ : volume.real J ≤ δ * (b - a))
    (Zc : ℝ → ℝ) (hZcm : Measurable Zc) (hZc0 : ∀ t ∈ J, 0 ≤ Zc t)
    {Aamp c : ℝ} (hc : 0 < c) (hAamp : 1 ≤ Aamp)
    (htail : ∀ v ≥ 0, volume.real {t | t ∈ J ∧ v < Zc t} ≤
      volume.real J * min 1 (Aamp * Real.exp (-c * v)))
    (hcross : ∀ t ∈ Eset, ∃ y ∈ A', coord y = t ∧ Z' y ≤ Zc t) :
    let ℓ := volume.real Eset / (b - a)
    let Δ := max (sectionPenalty A' coord Z' a b hcov' - sectionPenalty A coord Z a b hcov) 0
    0 ≤ Δ ∧ (ℓ = 0 → Δ = 0) ∧
      (0 < ℓ → Δ ≤ c⁻¹ * ℓ * ((1 + Real.log Aamp) + Real.log (δ / ℓ))) ∧ ℓ ≤ δ := by
  intro ℓ Δ
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨hZE, hpos, hnull⟩ := subset_coarea hc hAamp hJ hJfin hJpos hEm hEJ hZcm hZc0 htail
  have hinc := sectionPenalty_replacement_sub_le hab hA hA' hcoord hZ0 hZc hZ'c hcov hcov'
    hret hZeq x Nset hN hx hEset hEm Zc hZE hcross
  have hEJr : volume.real Eset ≤ volume.real J := measureReal_mono hEJ hJfin.ne
  have hℓδ : ℓ ≤ δ := by
    show volume.real Eset / (b - a) ≤ δ
    rw [div_le_iff₀ hba]
    exact hEJr.trans hJδ
  refine ⟨le_max_right _ _, ?_, ?_, hℓδ⟩
  · intro hℓ
    have he : volume.real Eset = 0 := by
      have := hℓ
      simp only [ℓ, div_eq_zero_iff] at this
      rcases this with h | h
      · exact h
      · exact absurd h hba.ne'
    have h0 := hnull he
    rw [h0, mul_zero] at hinc
    exact max_eq_right hinc
  · intro hℓ
    have he : 0 < volume.real Eset := by
      have := hℓ
      simp only [ℓ] at this
      exact (div_pos_iff_of_pos_right hba).mp this
    have hbound := hpos he
    have hδpos : 0 < δ := lt_of_lt_of_le hℓ hℓδ
    have hlogJ : Real.log (volume.real J / volume.real Eset) ≤ Real.log (δ / ℓ) := by
      apply Real.log_le_log (div_pos hJpos he)
      show volume.real J / volume.real Eset ≤ δ / (volume.real Eset / (b - a))
      rw [div_div_eq_mul_div, le_div_iff₀ he, div_mul_cancel₀ _ he.ne']
      linarith [hJδ]
    have hlogA : 0 ≤ Real.log Aamp := Real.log_nonneg hAamp
    have hlogδ : 0 ≤ Real.log (δ / ℓ) := Real.log_nonneg ((one_le_div hℓ).mpr hℓδ)
    have hrhs : 0 ≤ c⁻¹ * ℓ * ((1 + Real.log Aamp) + Real.log (δ / ℓ)) := by
      have : 0 ≤ ℓ := hℓ.le
      positivity
    apply max_le _ hrhs
    calc _ ≤ (b - a)⁻¹ * ∫ t in Eset, Zc t := hinc
      _ ≤ (b - a)⁻¹ * (volume.real Eset / c *
            (1 + Real.log Aamp + Real.log (volume.real J / volume.real Eset))) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hba.le)
      _ ≤ (b - a)⁻¹ * (volume.real Eset / c *
            (1 + Real.log Aamp + Real.log (δ / ℓ))) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hba.le)
          apply mul_le_mul_of_nonneg_left _ (div_nonneg he.le hc.le)
          linarith
      _ = c⁻¹ * ℓ * ((1 + Real.log Aamp) + Real.log (δ / ℓ)) := by
          simp only [ℓ]
          field_simp

end Deterministic

section BarrierSplit

/-- **SV-09.10, barrier decomposition.** The literal barrier (5.9) centered at
`H_m(z)` is at most the coarse increment maximum `max_{0≤j≤K-m} |H_{m+j}(x) - H_m(z)|`
plus the fine barrier of the same point from depth `K` (centered at `H_K(x)`); the
nonpositive drift `-α(K-m) log 2` is discarded. -/
theorem s06_barrier_le_coarse_add_fine {d : ℕ} (H : ℕ → Space d → ℝ) {m K n : ℕ}
    (hmK : m ≤ K) (hKn : K ≤ n) (z x : Space d) {α : ℝ} (hα : 0 ≤ α) :
    s06_barrier H m n z α x ≤
      (Finset.range (K - m + 1)).sup' Finset.nonempty_range_add_one
          (fun j => |H (m + j) x - H m z|) +
        s06_barrier H K n x α x := by
  set B := (Finset.range (K - m + 1)).sup' Finset.nonempty_range_add_one
    (fun j => |H (m + j) x - H m z|) with hBdef
  have hB0 : 0 ≤ B := (abs_nonneg _).trans
    (Finset.le_sup' (fun j => |H (m + j) x - H m z|) (by simp : 0 ∈ Finset.range (K - m + 1)))
  have hBK : H K x - H m z ≤ B := by
    have h := Finset.le_sup' (fun j => |H (m + j) x - H m z|)
      (Finset.mem_range.mpr (by omega : K - m < K - m + 1))
    have hK : m + (K - m) = K := by omega
    simp only [hK] at h
    exact (le_abs_self _).trans h
  have hfine0 := s06_barrier_nonneg H K n x α x
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  apply Finset.sup'_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  apply max_le _ (add_nonneg hB0 hfine0)
  by_cases hjK : j ≤ K - m
  · have h := Finset.le_sup' (fun j => |H (m + j) x - H m z|)
      (Finset.mem_range.mpr (by omega : j < K - m + 1))
    have hdrift : 0 ≤ α * (j : ℝ) * Real.log 2 := by positivity
    have := le_abs_self (H (m + j) x - H m z)
    linarith
  · set j' := j - (K - m) with hj'def
    have hidx : m + j = K + j' := by omega
    have hmem : j' ∈ Finset.range (n - K + 1) := Finset.mem_range.mpr (by omega)
    have hfine := (le_max_left _ _).trans
      (Finset.le_sup' (fun j => max (H (K + j) x - H K x - α * (j : ℝ) * Real.log 2) 0) hmem)
    change H (K + j') x - H K x - α * (j' : ℝ) * Real.log 2 ≤ s06_barrier H K n x α x at hfine
    have hjcast : (j : ℝ) = (j' : ℝ) + ((K - m : ℕ) : ℝ) := by
      have hnat : j = j' + (K - m) := by omega
      exact_mod_cast hnat
    have hdrift : 0 ≤ α * ((K - m : ℕ) : ℝ) * Real.log 2 := by positivity
    rw [hidx]
    have : α * (j : ℝ) * Real.log 2 =
        α * (j' : ℝ) * Real.log 2 + α * ((K - m : ℕ) : ℝ) * Real.log 2 := by
      rw [hjcast]; ring
    linarith

/-- **SV-09.10, amplitude of the shifted level tail.** If the fine crossing barrier
has level tail `min(1, A e^{-cv})` on `J` and the actual barrier exceeds it by at most
a constant `B ≥ 0`, the actual barrier has the tail with amplitude `A e^{cB}`
(so `log` of the amplitude grows by `cB`, the coarse term of `P_S`). -/
theorem level_tail_shift {J : Set ℝ} {Zc Zf : ℝ → ℝ} {A c B : ℝ} (hA : 1 ≤ A)
    (hc : 0 < c) (hJfin : volume J < ⊤)
    (hshift : ∀ t ∈ J, Zc t ≤ B + Zf t)
    (htail : ∀ v ≥ 0, volume.real {t | t ∈ J ∧ v < Zf t} ≤
      volume.real J * min 1 (A * Real.exp (-c * v))) :
    ∀ v ≥ 0, volume.real {t | t ∈ J ∧ v < Zc t} ≤
      volume.real J * min 1 ((A * Real.exp (c * B)) * Real.exp (-c * v)) := by
  intro v hv
  have hsubJ : volume.real {t | t ∈ J ∧ v < Zc t} ≤ volume.real J :=
    measureReal_mono (fun t ht => ht.1) hJfin.ne
  rcases le_or_gt B v with hBv | hvB
  · have hsub : {t | t ∈ J ∧ v < Zc t} ⊆ {t | t ∈ J ∧ v - B < Zf t} :=
      fun t ⟨htJ, ht⟩ => ⟨htJ, by linarith [hshift t htJ]⟩
    have h := (measureReal_mono hsub
      ((measure_mono (fun t ht => ht.1)).trans_lt hJfin).ne).trans
      (htail (v - B) (by linarith))
    have hexp : A * Real.exp (-c * (v - B)) = (A * Real.exp (c * B)) * Real.exp (-c * v) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring_nf
    rwa [hexp] at h
  · have hone : 1 ≤ (A * Real.exp (c * B)) * Real.exp (-c * v) := by
      rw [mul_assoc, ← Real.exp_add]
      have : 1 ≤ Real.exp (c * B + -c * v) := Real.one_le_exp (by nlinarith)
      nlinarith
    rw [min_eq_left hone, mul_one]
    exact hsubJ

end BarrierSplit

section Coefficient

/-- `y² ≤ 2 eʸ` for `y ≥ 0`. -/
theorem sq_le_two_mul_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 ≤ 2 * Real.exp y := by
  have h := Real.quadratic_le_exp_of_nonneg hy
  nlinarith

/-- The exponential of a maximum is at most the sum of the exponentials. -/
theorem exp_sup'_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) {q : ℝ}
    (_hq : 0 ≤ q) : Real.exp (q * s.sup' hs f) ≤ ∑ i ∈ s, Real.exp (q * f i) := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [heq]
  exact Finset.single_le_sum (f := fun i => Real.exp (q * f i))
    (fun j _ => (Real.exp_pos _).le) hi

/-- **Second moment of a maximum (SV-09.10, (9.7)).** For finitely many
nonnegative variables with `E e^{q X_i} ≤ M_i`, the maximum has
`E (max X)² ≤ 2 (log ΣM / q)² + 8/q²`. A union bound in exponential form; no
independence is used. -/
theorem sq_sup'_moment_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ)
    (hXm : ∀ i ∈ s, Measurable (X i)) (hX0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω)
    {q : ℝ} (hq : 0 < q) (M : ι → ℝ)
    (hint : ∀ i ∈ s, Integrable (fun ω => Real.exp (q * X i ω)) P)
    (hM : ∀ i ∈ s, (∫ ω, Real.exp (q * X i ω) ∂P) ≤ M i)
    (hMsum : 1 ≤ ∑ i ∈ s, M i) :
    Integrable (fun ω => (s.sup' hs (fun i => X i ω)) ^ 2) P ∧
      (∫ ω, (s.sup' hs (fun i => X i ω)) ^ 2 ∂P) ≤
        2 * (Real.log (∑ i ∈ s, M i) / q) ^ 2 + 8 / q ^ 2 := by
  set Λ := Real.log (∑ i ∈ s, M i) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg hMsum
  set x₀ := Λ / q with hx₀
  have hx₀0 : 0 ≤ x₀ := div_nonneg hΛ0 hq.le
  have hsupm : Measurable (fun ω => s.sup' hs (fun i => X i ω)) := by
    have h := Finset.measurable_sup' hs hXm
    convert h using 1
    ext ω
    rw [Finset.sup'_apply]
  let B : Ω → ℝ := fun ω => 2 * x₀ ^ 2 + 4 / q ^ 2 *
    (1 + Real.exp (-Λ) * ∑ i ∈ s, Real.exp (q * X i ω))
  have h2int : Integrable (fun ω => Real.exp (-Λ) * ∑ i ∈ s, Real.exp (q * X i ω)) P :=
    (integrable_finsetSum s hint).const_mul _
  have h1int : Integrable (fun ω => 4 / q ^ 2 *
      (1 + Real.exp (-Λ) * ∑ i ∈ s, Real.exp (q * X i ω))) P :=
    ((integrable_const _).add h2int).const_mul _
  have hBint : Integrable B P := (integrable_const _).add h1int
  have hpoint : ∀ ω, (s.sup' hs (fun i => X i ω)) ^ 2 ≤ B ω := by
    intro ω
    set m := s.sup' hs (fun i => X i ω)
    obtain ⟨i₀, hi₀⟩ := hs
    have hm0 : 0 ≤ m := (hX0 i₀ hi₀ ω).trans (Finset.le_sup' (fun i => X i ω) hi₀)
    set y := max (m - x₀) 0
    have hy0 : 0 ≤ y := le_max_right _ _
    have hmy : m ≤ x₀ + y := by have := le_max_left (m - x₀) 0; linarith
    have h1 : m ^ 2 ≤ 2 * x₀ ^ 2 + 2 * y ^ 2 := by
      nlinarith [mul_self_le_mul_self hm0 hmy, sq_nonneg (x₀ - y)]
    have h2 : y ^ 2 ≤ 2 / q ^ 2 * Real.exp (q * y) := by
      have h := sq_le_two_mul_exp (mul_nonneg hq.le hy0)
      rw [mul_pow] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h3 : Real.exp (q * y) ≤ 1 + Real.exp (-Λ) * ∑ i ∈ s, Real.exp (q * X i ω) := by
      have hsum := exp_sup'_le_sum s ⟨i₀, hi₀⟩ (fun i => X i ω) hq.le
      rcases le_total (m - x₀) 0 with h | h
      · have : y = 0 := max_eq_right h
        rw [this, mul_zero, Real.exp_zero]
        have : 0 ≤ Real.exp (-Λ) * ∑ i ∈ s, Real.exp (q * X i ω) :=
          mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
        linarith
      · have : y = m - x₀ := max_eq_left h
        rw [this]
        have he : Real.exp (q * (m - x₀)) = Real.exp (-Λ) * Real.exp (q * m) := by
          rw [← Real.exp_add]
          congr 1
          rw [hx₀]
          field_simp
          ring
        rw [he]
        have : Real.exp (-Λ) * Real.exp (q * m) ≤
            Real.exp (-Λ) * ∑ i ∈ s, Real.exp (q * X i ω) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
        linarith
    have h4 : 2 * y ^ 2 ≤ 4 / q ^ 2 * (1 + Real.exp (-Λ) * ∑ i ∈ s, Real.exp (q * X i ω)) := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 / q ^ 2)
      have h5 : 4 / q ^ 2 = 2 * (2 / q ^ 2) := by ring
      rw [h5]
      nlinarith
    simp only [B]
    linarith
  have hsqint : Integrable (fun ω => (s.sup' hs (fun i => X i ω)) ^ 2) P := by
    refine hBint.mono' (hsupm.pow_const 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint ω
  refine ⟨hsqint, ?_⟩
  have hBval : (∫ ω, B ω ∂P) ≤ 2 * x₀ ^ 2 + 8 / q ^ 2 := by
    have hBeq : (∫ ω, B ω ∂P) = 2 * x₀ ^ 2 + 4 / q ^ 2 *
        (1 + Real.exp (-Λ) * ∑ i ∈ s, ∫ ω, Real.exp (q * X i ω) ∂P) := by
      simp only [B]
      rw [integral_add (integrable_const _) h1int, integral_const, integral_const_mul,
        integral_add (integrable_const _) h2int, integral_const, integral_const_mul,
        integral_finsetSum s hint]
      simp
    rw [hBeq]
    have hsum : ∑ i ∈ s, (∫ ω, Real.exp (q * X i ω) ∂P) ≤ ∑ i ∈ s, M i :=
      Finset.sum_le_sum hM
    have hMpos : 0 < ∑ i ∈ s, M i := by linarith
    have hexp : Real.exp (-Λ) * ∑ i ∈ s, M i = 1 := by
      rw [hΛ, Real.exp_neg, Real.exp_log hMpos, inv_mul_cancel₀ hMpos.ne']
    have : Real.exp (-Λ) * ∑ i ∈ s, (∫ ω, Real.exp (q * X i ω) ∂P) ≤ 1 := by
      rw [← hexp]
      exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    have h8 : 4 / q ^ 2 * (1 + Real.exp (-Λ) * ∑ i ∈ s, ∫ ω, Real.exp (q * X i ω) ∂P) ≤
        8 / q ^ 2 := by
      have h4 : (0 : ℝ) ≤ 4 / q ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left (show 1 + Real.exp (-Λ) *
        ∑ i ∈ s, (∫ ω, Real.exp (q * X i ω) ∂P) ≤ 2 by linarith) h4
      calc _ ≤ 4 / q ^ 2 * 2 := h2
        _ = 8 / q ^ 2 := by ring
    linarith
  exact (integral_mono hsqint hBint hpoint).trans hBval

/-- Convexity of `exp` for a finite sum: `exp (q Σ_{k<n} y_k) ≤ n⁻¹ Σ exp (n q y_k)`. -/
theorem exp_mul_sum_le {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (q : ℝ) :
    Real.exp (q * ∑ k, y k) ≤ (n : ℝ)⁻¹ * ∑ k, Real.exp (n * q * y k) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
    (p := fun k => n * q * y k) (fun _ _ => (inv_pos.mpr hnr).le)
    (by simp [Finset.card_univ, Fintype.card_fin, hnr.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have hl : ∑ k, (n : ℝ)⁻¹ * ((n : ℝ) * q * y k) = q * ∑ k, y k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp
  have hr : ∑ k, (n : ℝ)⁻¹ * Real.exp (n * q * y k) =
      (n : ℝ)⁻¹ * ∑ k, Real.exp (n * q * y k) := by
    rw [Finset.mul_sum]
  rw [hl, hr] at h
  exact h

/-- **SV-09.10, the coefficient bound (9.7).** If at most `C₀ 2^{dK}` blocks
carry nonnegative coefficients `P_S` with `E e^{q P_S} ≤ e^{Λ₀ u}`,
`u = K + s + L + 1 ≥ 1`, then `E (max_S P_S)² ≤ C u²` with `C` depending only
on `q, Λ₀, C₀, d`. -/
theorem max_penalty_coefficient_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q Λ₀ C₀ : ℝ} (hq : 0 < q) (hΛ₀ : 0 ≤ Λ₀) (hC₀ : 1 ≤ C₀)
    (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ι) (hs : s.Nonempty) (Pc : ι → Ω → ℝ) (K : ℕ) (u : ℝ),
      (K : ℝ) + 1 ≤ u → (s.card : ℝ) ≤ C₀ * 2 ^ (d * K) →
      (∀ S ∈ s, Measurable (Pc S)) → (∀ S ∈ s, ∀ ω, 0 ≤ Pc S ω) →
      (∀ S ∈ s, Integrable (fun ω => Real.exp (q * Pc S ω)) P) →
      (∀ S ∈ s, (∫ ω, Real.exp (q * Pc S ω) ∂P) ≤ Real.exp (Λ₀ * u)) →
      Integrable (fun ω => (s.sup' hs (fun S => Pc S ω)) ^ 2) P ∧
        (∫ ω, (s.sup' hs (fun S => Pc S ω)) ^ 2 ∂P) ≤ C * u ^ 2 := by
  set a := Real.log C₀ + d * Real.log 2 + Λ₀ with ha
  have ha0 : 0 ≤ a := by
    have := Real.log_nonneg hC₀
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  refine ⟨2 * (a / q) ^ 2 + 8 / q ^ 2, by positivity, ?_⟩
  intro s hs Pc K u hKu hcard hm h0 hint hmom
  have hu1 : 1 ≤ u := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hcard1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hMsum : 1 ≤ ∑ S ∈ s, Real.exp (Λ₀ * u) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hcard1 (Real.one_le_exp (by positivity))
  obtain ⟨hI, hbound⟩ := sq_sup'_moment_le s hs Pc hm h0 hq (fun _ => Real.exp (Λ₀ * u))
    hint hmom hMsum
  refine ⟨hI, hbound.trans ?_⟩
  have hlog : Real.log (∑ S ∈ s, Real.exp (Λ₀ * u)) ≤ a * u := by
    rw [Finset.sum_const, nsmul_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]
    have hc : Real.log (s.card : ℝ) ≤ Real.log C₀ + d * K * Real.log 2 := by
      have h2 : (0 : ℝ) < 2 ^ (d * K) := by positivity
      calc Real.log (s.card : ℝ) ≤ Real.log (C₀ * 2 ^ (d * K)) :=
            Real.log_le_log (by positivity) hcard
        _ = Real.log C₀ + d * K * Real.log 2 := by
            rw [Real.log_mul (by positivity) h2.ne', Real.log_pow]
            push_cast
            ring
    have hlC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hK : (K : ℝ) ≤ u := by linarith
    have hdK : (d : ℝ) * K * Real.log 2 ≤ d * u * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hl2
      exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)
    have hlCu : Real.log C₀ ≤ Real.log C₀ * u := le_mul_of_one_le_right hlC hu1
    rw [ha]
    nlinarith
  have hlog0 : 0 ≤ Real.log (∑ S ∈ s, Real.exp (Λ₀ * u)) := Real.log_nonneg hMsum
  have hsq : (Real.log (∑ S ∈ s, Real.exp (Λ₀ * u)) / q) ^ 2 ≤ (a / q) ^ 2 * u ^ 2 := by
    rw [← mul_pow, div_mul_eq_mul_div]
    apply pow_le_pow_left₀ (div_nonneg hlog0 hq.le)
    exact div_le_div_of_nonneg_right hlog hq.le
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have h8 : 8 / q ^ 2 ≤ 8 / q ^ 2 * u ^ 2 := le_mul_of_one_le_right (by positivity) hu2
  nlinarith

end Coefficient

end PositiveQMetric

#print axioms PositiveQMetric.sectionMinimum_replacement_sub_le
#print axioms PositiveQMetric.sectionPenalty_replacement_sub_le
#print axioms PositiveQMetric.sectionPenalty_replacement_posPart_le
#print axioms PositiveQMetric.sq_sup'_moment_le
#print axioms PositiveQMetric.exp_mul_sum_le
#print axioms PositiveQMetric.max_penalty_coefficient_sq_le
#print axioms PositiveQMetric.s06_barrier_le_coarse_add_fine
#print axioms PositiveQMetric.level_tail_shift
