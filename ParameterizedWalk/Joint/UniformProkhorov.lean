import ParameterizedWalk.Joint.LaplaceLaws

/-!
# Uniform Lévy–Prokhorov convergence from Laplace transforms (the abstract core of Paper Prop 6.2)

Blueprint W4 §6.2, proof of Proposition 6.2 ("the proof of Lemma 9.16 with an index depending on `n` and with tightness only
as `n → ∞`"). Laws live on `ℝ^d × [0,∞)` (position, time), as in `LaplaceLaws.lean` (Paper Lemma 9.15, PW-WP8A).

* `laplaceCut`: the Laplace kernel `e^{-(l·x + s a)}` cut at the height `e^{|l| N}`, a bounded continuous function equal to
  the kernel on `{|x| ≤ N} × [0,∞)`;
* `isTightMeasureSet_range_of_eventually`: eventual tightness in time of a sequence of laws on `{|x| ≤ N} × [0,∞)` gives a
  tight set;
* `tendsto_of_laplace_of_tendsto`, `tendsto_levyProkhorovEDist_of_laplace_of_tendsto`: if the Laplace transforms of `β_k`
  and of `ν_k` become close, `ν_k → ν₀` weakly and `(β_k)` is eventually tight, then `β_k → ν₀` and
  `d^Pr(β_k, ν_k) → 0`;
* `forall_eventually_levyProkhorovEDist_le_of_laplace_continuousOn`: **the uniform form** used for (6.1): laws `β n i`
  indexed by `i : ι n` (an index set depending on `n`, e.g. the vertices of `V_n[B]`) with positions `p n i` approaching a
  compact set `K`, and a limit family `ν` sequentially weakly continuous near `K` (blueprint (C4)).
-/

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ## The cut Laplace kernel -/

/-- The Laplace kernel cut at the height `e^{‖l‖ N}`: bounded and continuous on `ℝ^d × [0,∞)`, equal to the kernel on
`{|x| ≤ N} × [0,∞)` (`laplaceCut_eq_of_mem`). -/
noncomputable def laplaceCut (N : ℝ) (l : Euc d) (s : ℝ≥0) : Euc d × ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun q => min (laplaceKernel l s q) (Real.exp (‖l‖ * N)))
    ((continuous_laplaceKernel l s).min continuous_const) (Real.exp (‖l‖ * N)) fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (laplaceKernel_pos l s q).le (Real.exp_pos _).le)]
      exact min_le_right _ _

lemma laplaceCut_apply (N : ℝ) (l : Euc d) (s : ℝ≥0) (q : Euc d × ℝ≥0) :
    laplaceCut N l s q = min (laplaceKernel l s q) (Real.exp (‖l‖ * N)) := rfl

lemma laplaceCut_eq_of_mem {N : ℝ} (l : Euc d) (s : ℝ≥0) {q : Euc d × ℝ≥0} (hq : q ∈ ballTime d N) :
    laplaceCut N l s q = laplaceKernel l s q := by
  rw [laplaceCut_apply, min_eq_left (laplaceKernel_le_of_norm_le hq)]

lemma ae_mem_ballTime {N : ℝ} {P : Measure (Euc d × ℝ≥0)} (hP : P (ballTime d N)ᶜ = 0) :
    ∀ᵐ q ∂P, q ∈ ballTime d N := by
  have h := compl_mem_ae_iff.2 hP
  rwa [compl_compl] at h

lemma integral_laplaceCut_eq {N : ℝ} (l : Euc d) (s : ℝ≥0) {P : Measure (Euc d × ℝ≥0)}
    (hP : P (ballTime d N)ᶜ = 0) :
    ∫ q, laplaceCut N l s q ∂P = ∫ q, laplaceKernel l s q ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_ballTime hP] with q hq
  exact laplaceCut_eq_of_mem l s hq

/-! ## Tightness -/

/-- A single finite measure on `ℝ^d × [0,∞)` is tight in time. -/
lemma exists_measure_lt_snd_le (P : Measure (Euc d × ℝ≥0)) [IsFiniteMeasure P] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ≥0, P {q | R < q.2} ≤ ε := by
  have hmeas : ∀ R : ℕ, MeasurableSet {q : Euc d × ℝ≥0 | (R : ℝ≥0) < q.2} :=
    fun R => measurableSet_lt measurable_const measurable_snd
  have hanti : Antitone fun R : ℕ => {q : Euc d × ℝ≥0 | (R : ℝ≥0) < q.2} := by
    intro a b hab q hq
    have hq' : (b : ℝ≥0) < q.2 := hq
    exact lt_of_le_of_lt (by exact_mod_cast hab) hq'
  have hempty : (⋂ R : ℕ, {q : Euc d × ℝ≥0 | (R : ℝ≥0) < q.2}) = ∅ := by
    ext q
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge q.2
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun R => (hmeas R).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  obtain ⟨R, hR⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨R, hR⟩

/-- **Tightness from eventual tightness in time** (proof of Paper Prop 6.2: "each single `β_k` with `k < k₀` is tight"). -/
lemma isTightMeasureSet_range_of_eventually {N : ℝ} (β : ℕ → ProbabilityMeasure (Euc d × ℝ≥0))
    (hβ : ∀ k, (β k : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ k in atTop, (β k : Measure (Euc d × ℝ≥0)) {q | R < q.2} ≤ ε) :
    IsTightMeasureSet {m : Measure (Euc d × ℝ≥0) | ∃ k, m = β k} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨R, hR⟩ := htight ε hε
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hR
  choose Rk hRk using fun k => exists_measure_lt_snd_le (β k : Measure (Euc d × ℝ≥0)) hε
  set R' : ℝ≥0 := max R ((Finset.range k₁).sup Rk) with hR'
  have hIic : IsCompact (Iic R') := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  refine ⟨Metric.closedBall (0 : Euc d) N ×ˢ Iic R', (isCompact_closedBall _ _).prod hIic, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hsub : (Metric.closedBall (0 : Euc d) N ×ˢ Iic R')ᶜ ⊆ (ballTime d N)ᶜ ∪ {q | R' < q.2} := by
    intro q hq
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_lt] at h
    apply hq
    refine ⟨?_, h.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact h.1
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hβ k, zero_add]
  by_cases hk : k < k₁
  · have hsub2 : {q : Euc d × ℝ≥0 | R' < q.2} ⊆ {q | Rk k < q.2} := fun q hq =>
      lt_of_le_of_lt ((Finset.le_sup (f := Rk) (Finset.mem_range.2 hk)).trans (le_max_right _ _)) hq
    exact (measure_mono hsub2).trans (hRk k)
  · have hsub2 : {q : Euc d × ℝ≥0 | R' < q.2} ⊆ {q | R < q.2} := fun q hq =>
      show R < q.2 from lt_of_le_of_lt (le_max_left _ _) hq
    exact (measure_mono hsub2).trans (hk₁ k (not_lt.1 hk))

/-! ## The sequential statement -/

/-- If `ν_k → ν₀` weakly, the `β_k` are eventually tight in time, all laws live on `{|x| ≤ N} × [0,∞)`, and the Laplace
transforms of `β_k` and `ν_k` become close, then `β_k → ν₀` weakly (Paper Lemma 9.15 identifies the limit points). -/
theorem tendsto_of_laplace_of_tendsto {N : ℝ} (β ν : ℕ → ProbabilityMeasure (Euc d × ℝ≥0))
    (ν₀ : ProbabilityMeasure (Euc d × ℝ≥0))
    (hβ : ∀ k, (β k : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0)
    (hν : ∀ k, (ν k : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0)
    (hν₀ : (ν₀ : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0) (hνlim : Tendsto ν atTop (𝓝 ν₀))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ k in atTop, (β k : Measure (Euc d × ℝ≥0)) {q | R < q.2} ≤ ε)
    (hconv : ∀ (l : Euc d) (s : ℝ≥0), Tendsto (fun k => ∫ q, laplaceKernel l s q ∂(β k : Measure (Euc d × ℝ≥0)) -
      ∫ q, laplaceKernel l s q ∂(ν k : Measure (Euc d × ℝ≥0))) atTop (𝓝 0)) :
    Tendsto β atTop (𝓝 ν₀) := by
  have hνL : ∀ l s, Tendsto (fun k => ∫ q, laplaceKernel l s q ∂(ν k : Measure (Euc d × ℝ≥0))) atTop
      (𝓝 (∫ q, laplaceKernel l s q ∂(ν₀ : Measure (Euc d × ℝ≥0)))) := by
    intro l s
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hνlim) (laplaceCut N l s)
    rw [integral_laplaceCut_eq l s hν₀] at h
    exact h.congr fun k => integral_laplaceCut_eq l s (hν k)
  have hβL : ∀ l s, Tendsto (fun k => ∫ q, laplaceKernel l s q ∂(β k : Measure (Euc d × ℝ≥0))) atTop
      (𝓝 (∫ q, laplaceKernel l s q ∂(ν₀ : Measure (Euc d × ℝ≥0)))) := by
    intro l s
    have := (hconv l s).add (hνL l s)
    simpa using this
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have htight' : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ k in atTop,
      (β (ns k) : Measure (Euc d × ℝ≥0)) {q | R < q.2} ≤ ε :=
    fun ε hε => (htight ε hε).imp fun R hR => hns.eventually hR
  have hT := isTightMeasureSet_range_of_eventually (fun k => β (ns k)) (fun k => hβ _) htight'
  have hcomp : IsCompact (closure (range fun k => β (ns k))) := by
    refine isCompact_closure_of_isTightMeasureSet (hT.subset ?_)
    rintro _ ⟨P, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨ρ, -, ms, hms, hρ⟩ := hcomp.tendsto_subseq (x := fun k => β (ns k)) (fun k => subset_closure ⟨k, rfl⟩)
  refine ⟨ms, ?_⟩
  have hρsupp : (ρ : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0 := by
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ (isClosed_ballTime (d := d) N).isOpen_compl
    have h0 : (fun k => (((fun k => β (ns k)) ∘ ms) k : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ) = fun _ => 0 := by
      funext k
      exact hβ _
    rw [h0, liminf_const] at hle
    exact le_antisymm hle zero_le
  have hLeq : ∀ l s, ∫ q, laplaceKernel l s q ∂(ρ : Measure (Euc d × ℝ≥0)) =
      ∫ q, laplaceKernel l s q ∂(ν₀ : Measure (Euc d × ℝ≥0)) := by
    intro l s
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) (laplaceCut N l s)
    rw [integral_laplaceCut_eq l s hρsupp] at h1
    have h2 := ((hβL l s).comp (hns.comp hms.tendsto_atTop))
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    exact (integral_laplaceCut_eq l s (hβ _)).symm
  have hρν : ρ = ν₀ := by
    apply Subtype.ext
    exact measure_eq_of_integral_laplaceKernel_eq (P := (ρ : Measure (Euc d × ℝ≥0)))
      (P' := (ν₀ : Measure (Euc d × ℝ≥0))) hρsupp hν₀ hLeq
  rw [hρν] at hρ
  exact hρ

/-- The Lévy–Prokhorov form of `tendsto_of_laplace_of_tendsto`: `d^Pr(β_k, ν_k) → 0`. -/
theorem tendsto_levyProkhorovEDist_of_laplace_of_tendsto {N : ℝ} (β ν : ℕ → ProbabilityMeasure (Euc d × ℝ≥0))
    (ν₀ : ProbabilityMeasure (Euc d × ℝ≥0))
    (hβ : ∀ k, (β k : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0)
    (hν : ∀ k, (ν k : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0)
    (hν₀ : (ν₀ : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0) (hνlim : Tendsto ν atTop (𝓝 ν₀))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ k in atTop, (β k : Measure (Euc d × ℝ≥0)) {q | R < q.2} ≤ ε)
    (hconv : ∀ (l : Euc d) (s : ℝ≥0), Tendsto (fun k => ∫ q, laplaceKernel l s q ∂(β k : Measure (Euc d × ℝ≥0)) -
      ∫ q, laplaceKernel l s q ∂(ν k : Measure (Euc d × ℝ≥0))) atTop (𝓝 0)) :
    Tendsto (fun k => levyProkhorovEDist (β k : Measure (Euc d × ℝ≥0)) (ν k : Measure (Euc d × ℝ≥0))) atTop
      (𝓝 0) := by
  have hβlim := tendsto_of_laplace_of_tendsto β ν ν₀ hβ hν hν₀ hνlim htight hconv
  have hLP : Continuous (LevyProkhorov.ofMeasure (α := ProbabilityMeasure (Euc d × ℝ≥0))) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure
  have h₁ : Tendsto (fun k => edist (LevyProkhorov.ofMeasure (β k)) (LevyProkhorov.ofMeasure ν₀)) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hLP.continuousAt.tendsto.comp hβlim)
  have h₂ : Tendsto (fun k => edist (LevyProkhorov.ofMeasure (ν k)) (LevyProkhorov.ofMeasure ν₀)) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hLP.continuousAt.tendsto.comp hνlim)
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun k => ?_
  simp only [LevyProkhorov.edist_probabilityMeasure_def]
  have htri := levyProkhorovEDist_triangle (β k : Measure (Euc d × ℝ≥0)) (ν₀ : Measure (Euc d × ℝ≥0))
    (ν k : Measure (Euc d × ℝ≥0))
  rwa [levyProkhorovEDist_comm (ν₀ : Measure (Euc d × ℝ≥0))] at htri

/-! ## The uniform statement -/

/-- **Uniform Lévy–Prokhorov convergence from Laplace transforms** (the argument of the proof of Paper Prop 6.2, i.e. Paper
Lemma 9.16 with an index set depending on `n` and tightness only as `n → ∞`). Let `β n i` (`i : ι n`) be laws on
`{|x| ≤ N} × [0,∞)` for large `n`, eventually tight in time uniformly in `i`, with positions `p n i` eventually within any
distance `r` of a compact set `K`, and let `ν` be a family of laws, on `{|x| ≤ N} × [0,∞)` and sequentially weakly continuous
on a neighbourhood `cthickening r₀ K` of `K`. If the Laplace transforms of `β n i` and `ν (p n i)` are uniformly close for large
`n`, then `d^Pr(β n i, ν (p n i)) → 0` uniformly in `i`. -/
theorem forall_eventually_levyProkhorovEDist_le_of_laplace_continuousOn {ι : ℕ → Type*} {N : ℝ}
    (β : ∀ n, ι n → ProbabilityMeasure (Euc d × ℝ≥0)) (p : ∀ n, ι n → Euc d)
    (ν : Euc d → ProbabilityMeasure (Euc d × ℝ≥0))
    (hβ : ∀ᶠ n in atTop, ∀ i, (β n i : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0)
    {K : Set (Euc d)} (hK : IsCompact K) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hν : ∀ z ∈ Metric.cthickening r₀ K, (ν z : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0)
    (hνc : ∀ (zs : ℕ → Euc d) (z : Euc d), (∀ k, zs k ∈ Metric.cthickening r₀ K) → Tendsto zs atTop (𝓝 z) →
      Tendsto (fun k => ν (zs k)) atTop (𝓝 (ν z)))
    (hp : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ i, p n i ∈ Metric.cthickening r K)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ∀ i,
      (β n i : Measure (Euc d × ℝ≥0)) {q | R < q.2} ≤ ε)
    (hconv : ∀ (l : Euc d) (s : ℝ≥0), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i,
      |∫ q, laplaceKernel l s q ∂(β n i : Measure (Euc d × ℝ≥0)) -
        ∫ q, laplaceKernel l s q ∂(ν (p n i) : Measure (Euc d × ℝ≥0))| ≤ ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i,
      levyProkhorovEDist (β n i : Measure (Euc d × ℝ≥0)) (ν (p n i) : Measure (Euc d × ℝ≥0)) ≤
        ENNReal.ofReal η := by
  intro η hη
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  simp only [not_forall, not_le] at hφP
  choose i hi using hφP
  have hn : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hn.eventually ((hp r₀ hr₀).and hβ))
  have hKc : IsCompact (Metric.cthickening r₀ K) := hK.cthickening
  obtain ⟨z, hz, ψ, hψ, hxz⟩ := hKc.tendsto_subseq (x := fun k => p (φ (k + k₀)) (i (k + k₀)))
    (fun k => (hk₀ (k + k₀) (by omega)).1 _)
  let m : ℕ → ℕ := fun k => ψ k + k₀
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hψ.tendsto_atTop
  have hνlim : Tendsto (fun k => ν (p (φ (m k)) (i (m k)))) atTop (𝓝 (ν z)) :=
    hνc _ z (fun k => (hk₀ (ψ k + k₀) (Nat.le_add_left k₀ (ψ k))).1 _) hxz
  have hφm : Tendsto (fun k => φ (m k)) atTop atTop := hn.comp hm'
  have hlim := tendsto_levyProkhorovEDist_of_laplace_of_tendsto (N := N) (fun k => β (φ (m k)) (i (m k)))
    (fun k => ν (p (φ (m k)) (i (m k)))) (ν z) (fun k => (hk₀ (ψ k + k₀) (Nat.le_add_left k₀ (ψ k))).2 _)
    (fun k => hν _ ((hk₀ (ψ k + k₀) (Nat.le_add_left k₀ (ψ k))).1 _)) (hν z hz) hνlim ?_ ?_
  · obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
    exact absurd (hi (m k)) (not_lt.2 hk.le)
  · intro ε hε
    obtain ⟨R, hR⟩ := htight ε hε
    exact ⟨R, (hφm.eventually hR).mono fun k hk => hk _⟩
  · intro l s
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hφm.eventually (hconv l s (ε / 2) (half_pos hε)))
    refine ⟨N₀, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hN₀ k hk (i (m k))).trans_lt (half_lt_self hε)

end ParameterizedWalk
