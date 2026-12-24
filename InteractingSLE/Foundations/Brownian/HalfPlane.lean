import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import InteractingSLE.Foundations.Harmonic.PoissonH
import InteractingSLE.Foundations.Brownian.Harmonic

/-!
# The exit law of planar Brownian motion from the upper half-plane

Packet GEO-BM of the geometry foundation (`planning/INFRA-GEO.md` §3 "exit law of planar BM from
`z ∈ ℍ` is `harmonicMeasureH z`", §4). Infrastructure ([KS] §4.2.B, pp. 243–247; [Law05] §2.3,
harmonic measure of `ℍ` and the Poisson kernel), not a frozen source-facing file.

For a planar Brownian motion `Z` started at `z ∈ ℍ`:

* `IsPlanarBrownian.ae_exitTime_H_lt_top`: `Z` leaves `ℍ` almost surely. Exits from the boxes
  `(−N, N) × (0, N)` are controlled by the harmonic functions `Im w` and
  `Re(w² − i N w) = (Re w)² − (Im w)² + N Im w`, which give
  `P(the box is left through its top or sides) ≤ y/N + (x² + N y)/N²`.
* `IsPlanarBrownian.ae_im_exitPoint_H`: the exit point is real.
* `IsPlanarBrownian.map_re_exitPoint_H`: the law of the (real) exit point is
  `harmonicMeasureH z`, the Poisson-kernel (Cauchy) law. For a bounded continuous `φ`, the
  Poisson integral `u = P[φ]` is harmonic in `ℍ`; the Brownian mean value theorem on the boxes
  `(−k, k) × (1/k, k)` gives `E u(Z_{σ_k}) = u(z)`; the box exit points converge to the
  half-plane exit point (`tendsto_exitPoint_box`, a deterministic statement about continuous
  paths), and `u` has boundary values `φ` (`tendsto_poissonIntegralH`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace Complex
open scoped NNReal ENNReal BoundedContinuousFunction
open QuantumZipper (H)

namespace InteractingSLE

/-- The open box `(−N, N) × (δ, N)`. -/
def box (N δ : ℝ) : Set ℂ := {w | |w.re| < N ∧ δ < w.im ∧ w.im < N}

lemma isOpen_box (N δ : ℝ) : IsOpen (box N δ) :=
  (isOpen_lt (continuous_re.abs) continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

lemma isBounded_box (N δ : ℝ) : Bornology.IsBounded (box N δ) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 * |N| + |δ|)).subset fun w hw => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : |w.re| ≤ |N| := hw.1.le.trans (le_abs_self N)
  have h2 : |w.im| ≤ |N| + |δ| := by
    rw [abs_le]
    constructor
    · linarith [hw.2.1, neg_abs_le δ, abs_nonneg N]
    · linarith [hw.2.2, le_abs_self N, abs_nonneg δ]
  calc ‖w‖ ≤ |w.re| + |w.im| := norm_le_abs_re_add_abs_im w
    _ ≤ 2 * |N| + |δ| := by linarith

lemma closure_box_subset (N δ : ℝ) :
    closure (box N δ) ⊆ {w | |w.re| ≤ N ∧ δ ≤ w.im ∧ w.im ≤ N} :=
  closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩)
    ((isClosed_le continuous_re.abs continuous_const).inter
      ((isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_im continuous_const)))

lemma box_subset_H {N δ : ℝ} (hδ : 0 ≤ δ) : box N δ ⊆ H := fun _ hw => hδ.trans_lt hw.2.1

lemma closure_box_subset_H {N δ : ℝ} (hδ : 0 < δ) : closure (box N δ) ⊆ H := fun _ hw =>
  hδ.trans_le (closure_box_subset N δ hw).2.1

lemma mem_box_of {N δ : ℝ} {w : ℂ} (h1 : |w.re| < N) (h2 : δ < w.im) (h3 : w.im < N) :
    w ∈ box N δ := ⟨h1, h2, h3⟩

/-- **Box exits converge to the half-plane exit.** For a continuous path started in `ℍ` that
leaves `ℍ`, the exit points from the boxes `(−k, k) × (1/k, k)` converge to the exit point from
`ℍ`. -/
lemma tendsto_exitPoint_box {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) (hT : exitTime H γ ≠ ⊤) :
    Tendsto (fun k : ℕ => exitPoint (box k (1 / k)) γ) atTop (𝓝 (exitPoint H γ)) := by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set T := exitTime H γ with hTdef
  have hle : ∀ k : ℕ, exitTime (box k (1 / k)) γ ≤ T := fun k =>
    exitTime_mono (box_subset_H (by positivity))
  -- the box exit times converge to `T`
  have hconv : Tendsto (fun k : ℕ => (exitTime (box k (1 / k)) γ).toNNReal) atTop
      (𝓝 T.toNNReal) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun k => ?_⟩
    · -- on `[0, a]` the path stays in a compact subset of `ℍ`
      have haT : (a : ℝ≥0∞) < T := by
        rw [← ENNReal.coe_toNNReal hT]; exact_mod_cast ha
      have hin : ∀ t ∈ Icc (0 : ℝ≥0) a, γ t ∈ H := fun t ht =>
        mem_of_lt_exitTime ((ENNReal.coe_le_coe.2 ht.2).trans_lt haT)
      obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := a)).exists_isMinOn
        (nonempty_Icc.2 bot_le) (continuous_im.comp hγ).continuousOn
      have hm : 0 < (γ t₀).im := hin t₀ ht₀
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := a)).image
        (continuous_norm.comp hγ)).isBounded.bddAbove
      obtain ⟨K, hK⟩ := exists_nat_gt (M + 1 / (γ t₀).im)
      filter_upwards [eventually_ge_atTop K] with k hk
      have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
      have hM0 : 0 ≤ M := (norm_nonneg (γ 0)).trans (hM ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩)
      have hMk : M < k := by
        have : 0 < 1 / (γ t₀).im := by positivity
        linarith
      have hk0 : (0 : ℝ) < k := by
        have h0' : ‖γ 0‖ ≤ M := hM ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
        linarith [norm_nonneg (γ 0)]
      have hinv : 1 / (k : ℝ) < (γ t₀).im := by
        rw [div_lt_iff₀ hk0]
        have : 1 / (γ t₀).im < k := by linarith
        rw [div_lt_iff₀ hm] at this
        linarith
      -- the box exit time exceeds `a`
      have hgt : (a : ℝ≥0∞) < exitTime (box k (1 / k)) γ := by
        by_contra hcon
        push Not at hcon
        obtain ⟨s, hsa, hs⟩ := (exitTime_le_coe_iff (isOpen_box _ _) hγ a).1 hcon
        have hsIcc : s ∈ Icc (0 : ℝ≥0) a := ⟨bot_le, hsa⟩
        have hnorm : ‖γ s‖ ≤ M := hM ⟨s, hsIcc, rfl⟩
        refine hs ⟨?_, ?_, ?_⟩
        · exact ((abs_re_le_norm _).trans hnorm).trans_lt hMk
        · exact hinv.trans_le (hmin hsIcc)
        · exact ((le_abs_self _).trans ((abs_im_le_norm _).trans hnorm)).trans_lt hMk
      have hne : exitTime (box k (1 / k)) γ ≠ ⊤ := ne_top_of_le_ne_top hT (hle k)
      rw [← ENNReal.coe_toNNReal hne] at hgt
      exact_mod_cast hgt
    · exact (ENNReal.toNNReal_le_toNNReal (ne_top_of_le_ne_top hT (hle k)) hT).2 (hle k)
        |>.trans_lt ha
  exact (hγ.tendsto _).comp hconv

lemma harmonicOnNhd_im (s : Set ℂ) : HarmonicOnNhd (fun w : ℂ => w.im) s := by
  intro w _
  have h := (analyticAt_const (v := -I).mul analyticAt_id (z := w)).harmonicAt_re
  exact (harmonicAt_congr_nhds (Eventually.of_forall fun z => by simp)).1 h

/-- `Re(w² − i N w) = (Re w)² − (Im w)² + N Im w`. -/
def boxPoly (N : ℝ) (w : ℂ) : ℝ := w.re ^ 2 - w.im ^ 2 + N * w.im

lemma harmonicOnNhd_boxPoly (N : ℝ) (s : Set ℂ) : HarmonicOnNhd (boxPoly N) s := by
  intro w _
  have h := ((analyticAt_id (z := w)).pow 2 |>.sub
    ((analyticAt_const (v := I * N)).mul analyticAt_id)).harmonicAt_re
  exact (harmonicAt_congr_nhds (Eventually.of_forall fun z => by
    simp [boxPoly, sq])).1 h

lemma closure_H_subset : closure H ⊆ {w : ℂ | 0 ≤ w.im} :=
  closure_minimal (fun w hw => (show 0 ≤ w.im from le_of_lt hw))
    (isClosed_le continuous_const continuous_im)

namespace IsPlanarBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {Z : ℝ≥0 → Ω → ℂ}

/-- One box: `P(Z never leaves ℍ) ≤ (x² + 2y)/N` for the box `(−N, N) × (0, N)` containing `z`. -/
lemma measureReal_exitTime_H_eq_top_le (hZ : IsPlanarBrownian 𝓕 Z P) {z : ℂ}
    (hz : ∀ ω, Z 0 ω = z) (hzH : z ∈ H) {N : ℝ} (hN1 : 1 ≤ N) (hxN : |z.re| < N) (hyN : z.im < N) :
    P.real {ω | exitTime H (Z · ω) = ⊤} ≤ (z.re ^ 2 + 2 * z.im) / N := by
  have hP := hZ.isProbabilityMeasure
  have hN0 : 0 < N := one_pos.trans_le hN1
  have hy : 0 < z.im := hzH
  set B := box N 0 with hB
  have hBo := isOpen_box N 0
  have hBb := isBounded_box N 0
  have hzB : z ∈ B := ⟨hxN, hy, hyN⟩
  have hfin := hZ.ae_exitTime_lt_top hz hBo hBb
  set X : Ω → ℂ := fun ω => exitPoint B (Z · ω) with hX
  have hXm : Measurable X := measurable_exitPoint hZ.measurable' hZ.continuous hBo
  have h0 : ∀ ω, (fun t => Z t ω) 0 ∈ B := fun ω => by simpa [hz ω] using hzB
  have hcl : ∀ᵐ ω ∂P, |(X ω).re| ≤ N ∧ 0 ≤ (X ω).im ∧ (X ω).im ≤ N := by
    filter_upwards [hfin] with ω hω
    exact closure_box_subset N 0 (exitPoint_mem_closure hBo (hZ.continuous ω) (h0 ω) hω.ne)
  have m1 : ∫ ω, (X ω).im ∂P = z.im :=
    hZ.integral_exitPoint_eq hz hBo hBb hzB (harmonicOnNhd_im _)
  have m2 : ∫ ω, boxPoly N (X ω) ∂P = boxPoly N z :=
    hZ.integral_exitPoint_eq hz hBo hBb hzB (harmonicOnNhd_boxPoly N _)
  set g : Ω → ℝ := fun ω => (X ω).im / N + boxPoly N (X ω) / N ^ 2 with hg
  have hpoly_nonneg : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ N → 0 ≤ boxPoly N w := fun w h1 h2 => by
    unfold boxPoly; nlinarith [sq_nonneg w.re]
  have hpoly_le : ∀ w : ℂ, |w.re| ≤ N → 0 ≤ w.im → w.im ≤ N → boxPoly N w ≤ 2 * N ^ 2 :=
    fun w h1 h2 h3 => by
      unfold boxPoly
      have : w.re ^ 2 ≤ N ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith
  have hi1 : Integrable (fun ω => (X ω).im) P :=
    Integrable.of_bound (continuous_im.measurable.comp hXm).aestronglyMeasurable N (by
      filter_upwards [hcl] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.2.1]; exact h.2.2)
  have hi2 : Integrable (fun ω => boxPoly N (X ω)) P :=
    Integrable.of_bound ((by unfold boxPoly; fun_prop : Measurable (boxPoly N)).comp hXm
      ).aestronglyMeasurable (2 * N ^ 2) (by
      filter_upwards [hcl] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (hpoly_nonneg _ h.2.1 h.2.2)]
      exact hpoly_le _ h.1 h.2.1 h.2.2)
  have hgi : Integrable g P := (hi1.div_const N).add (hi2.div_const (N ^ 2))
  have hg0 : 0 ≤ᵐ[P] g := by
    filter_upwards [hcl] with ω h
    have := hpoly_nonneg _ h.2.1 h.2.2
    exact add_nonneg (div_nonneg h.2.1 hN0.le) (div_nonneg this (by positivity))
  have hgint : ∫ ω, g ω ∂P = z.im / N + boxPoly N z / N ^ 2 := by
    rw [integral_add (hi1.div_const N) (hi2.div_const (N ^ 2)), integral_div, integral_div, m1, m2]
  have hsub : {ω | exitTime H (Z · ω) = ⊤} ≤ᵐ[P] {ω | 1 ≤ g ω} := by
    filter_upwards [hfin, hcl] with ω hω hc
    intro hT
    change exitTime H (Z · ω) = ⊤ at hT
    have hXH : X ω ∈ H := by
      have := (exitTime_eq_top_iff.1 hT) (exitTime B (Z · ω)).toNNReal
      exact this
    have hnB := exitPoint_not_mem hBo (hZ.continuous ω) hω.ne
    have hpos : 0 < (X ω).im := hXH
    have hnB' : ¬ (|(X ω).re| < N ∧ 0 < (X ω).im ∧ (X ω).im < N) := hnB
    have hp0 := hpoly_nonneg _ hc.2.1 hc.2.2
    by_cases htop : (X ω).im < N
    · have hre : |(X ω).re| = N := by
        by_contra hne
        exact hnB' ⟨lt_of_le_of_ne hc.1 hne, hpos, htop⟩
      have hpoly : N ^ 2 ≤ boxPoly N (X ω) := by
        unfold boxPoly
        have : (X ω).re ^ 2 = N ^ 2 := by rw [← sq_abs, hre]
        nlinarith [hc.2.1, hc.2.2]
      have h1 : 0 ≤ (X ω).im / N := by positivity
      have h2 : 1 ≤ boxPoly N (X ω) / N ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
      simp only [hg]; linarith
    · have him : (X ω).im = N := le_antisymm hc.2.2 (not_lt.1 htop)
      have h1 : (X ω).im / N = 1 := by rw [him, div_self hN0.ne']
      have h2 : 0 ≤ boxPoly N (X ω) / N ^ 2 := by positivity
      simp only [hg]; linarith
  have hmark := mul_meas_ge_le_integral_of_nonneg hg0 hgi 1
  rw [one_mul] at hmark
  have hmono : P.real {ω | exitTime H (Z · ω) = ⊤} ≤ P.real {ω | 1 ≤ g ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  calc P.real {ω | exitTime H (Z · ω) = ⊤} ≤ z.im / N + boxPoly N z / N ^ 2 := by linarith
    _ ≤ (z.re ^ 2 + 2 * z.im) / N := by
      unfold boxPoly
      rw [div_add_div _ _ hN0.ne' (by positivity), div_le_div_iff₀ (by positivity) hN0]
      have hNsq : N ^ 2 = N * N := sq N
      nlinarith [sq_nonneg z.im, sq_nonneg z.re, mul_le_mul_of_nonneg_left hN1 (sq_nonneg z.re)]

/-- From a point of `ℍ`, planar Brownian motion leaves `ℍ` almost surely. -/
theorem ae_exitTime_H_lt_top (hZ : IsPlanarBrownian 𝓕 Z P) {z : ℂ} (hz : ∀ ω, Z 0 ω = z)
    (hzH : z ∈ H) : ∀ᵐ ω ∂P, exitTime H (Z · ω) < ⊤ := by
  have hP := hZ.isProbabilityMeasure
  obtain ⟨K, hK⟩ := exists_nat_gt (|z.re| + z.im + 1)
  have hbd : ∀ n : ℕ, K ≤ n → P.real {ω | exitTime H (Z · ω) = ⊤} ≤ (z.re ^ 2 + 2 * z.im) / n :=
    fun n hn => by
      have hKn : (K : ℝ) ≤ n := by exact_mod_cast hn
      have hy : 0 < z.im := hzH
      exact hZ.measureReal_exitTime_H_eq_top_le hz hzH (by linarith [abs_nonneg z.re])
        (by linarith) (by linarith [abs_nonneg z.re])
  have hle0 : P.real {ω | exitTime H (Z · ω) = ⊤} ≤ 0 :=
    ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) (eventually_atTop.2 ⟨K, hbd⟩)
  have hnull : P {ω | exitTime H (Z · ω) = ⊤} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm hle0 measureReal_nonneg)
  refine ae_iff.2 ?_
  simpa only [not_lt, top_le_iff] using hnull

/-- The exit point from `ℍ` is real. -/
theorem ae_im_exitPoint_H (hZ : IsPlanarBrownian 𝓕 Z P) {z : ℂ} (hz : ∀ ω, Z 0 ω = z)
    (hzH : z ∈ H) : ∀ᵐ ω ∂P, (exitPoint H (Z · ω)).im = 0 := by
  filter_upwards [hZ.ae_exitTime_H_lt_top hz hzH] with ω hω
  have h0 : (fun t => Z t ω) 0 ∈ H := by simpa [hz ω] using hzH
  have h1 := closure_H_subset
    (exitPoint_mem_closure QuantumZipper.isOpen_H (hZ.continuous ω) h0 hω.ne)
  have h2 := exitPoint_not_mem QuantumZipper.isOpen_H (hZ.continuous ω) hω.ne
  exact le_antisymm (not_lt.1 h2) h1

end IsPlanarBrownian

lemma measurable_poissonKernelH_uncurry :
    Measurable (fun p : ℂ × ℝ => poissonKernelH p.1 p.2) := by
  unfold poissonKernelH
  fun_prop

lemma measurable_poissonIntegralH (φ : Lp ℝ ∞ (volume : Measure ℝ)) :
    Measurable (poissonIntegralH φ) := by
  have hφ : StronglyMeasurable (fun p : ℂ × ℝ => (φ : ℝ → ℝ) p.2) :=
    ((Lp.stronglyMeasurable φ).measurable.comp measurable_snd).stronglyMeasurable
  have h : StronglyMeasurable (fun p : ℂ × ℝ => poissonKernelH p.1 p.2 * (φ : ℝ → ℝ) p.2) :=
    measurable_poissonKernelH_uncurry.stronglyMeasurable.mul hφ
  exact (h.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

lemma integral_harmonicMeasureH {z : ℂ} (hz : z ∈ H) (f : ℝ → ℝ) :
    ∫ x, f x ∂(harmonicMeasureH z) = ∫ x, poissonKernelH z x * f x := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (poissonKernelH z x) :=
    (measurable_poissonKernelH_uncurry.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [harmonicMeasureH, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (poissonKernelH_pos hz x).le]

namespace IsPlanarBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {Z : ℝ≥0 → Ω → ℂ}

/-- The Brownian exit law from `ℍ` integrates bounded continuous functions as the Poisson
integral. -/
theorem integral_exitPoint_H_eq (hZ : IsPlanarBrownian 𝓕 Z P) {z : ℂ} (hz : ∀ ω, Z 0 ω = z)
    (hzH : z ∈ H) (f : ℝ →ᵇ ℝ) :
    ∫ ω, f (exitPoint H (Z · ω)).re ∂P = ∫ x, poissonKernelH z x * f x := by
  have hP := hZ.isProbabilityMeasure
  have hfm : MemLp (f : ℝ → ℝ) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  set φ : Lp ℝ ∞ (volume : Measure ℝ) := hfm.toLp f with hφ
  have hφf : ⇑φ =ᵐ[volume] f := hfm.coeFn_toLp
  set Φ := poissonIntegralH φ with hΦ
  have hΦz : Φ z = ∫ x, poissonKernelH z x * f x := by
    refine integral_congr_ae ?_
    filter_upwards [hφf] with x hx
    rw [hx]
  have hΦm : Measurable Φ := measurable_poissonIntegralH φ
  have hfin := hZ.ae_exitTime_H_lt_top hz hzH
  have him := hZ.ae_im_exitPoint_H hz hzH
  set Xk : ℕ → Ω → ℂ := fun k ω => exitPoint (box k (1 / k)) (Z · ω) with hXk
  have hXkm : ∀ k, Measurable (Xk k) := fun k =>
    measurable_exitPoint hZ.measurable' hZ.continuous (isOpen_box _ _)
  -- for large boxes, the Brownian mean value of `Φ`
  obtain ⟨K, hK⟩ := exists_nat_gt (|z.re| + z.im + 1 / z.im)
  have hy : 0 < z.im := hzH
  have hmean : ∀ k : ℕ, K ≤ k → ∫ ω, Φ (Xk k ω) ∂P = Φ z := by
    intro k hk
    have hKk : (K : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by
      have : 0 < 1 / z.im := by positivity
      linarith [abs_nonneg z.re]
    have hzB : z ∈ box k (1 / k) := by
      refine ⟨by linarith [hy, (by positivity : (0 : ℝ) < 1 / z.im)], ?_, by
        linarith [abs_nonneg z.re, (by positivity : (0 : ℝ) < 1 / z.im)]⟩
      rw [div_lt_iff₀ hk0]
      have h1 : 1 / z.im < k := by linarith [abs_nonneg z.re]
      rw [div_lt_iff₀ hy] at h1
      linarith
    exact hZ.integral_exitPoint_eq hz (isOpen_box _ _) (isBounded_box _ _) hzB
      ((harmonicOnNhd_poissonIntegralH φ).mono (closure_box_subset_H (by positivity)))
  -- every box exit point lies in `ℍ` on the event that `Z` leaves `ℍ`
  have hXkH : ∀ k : ℕ, ∀ ω, exitTime H (Z · ω) < ⊤ → Xk k ω ∈ H := by
    intro k ω hω
    have h0 : (fun t => Z t ω) 0 ∈ H := by simpa [hz ω] using hzH
    by_cases hk : (k : ℝ) = 0
    · have hBk : box k (1 / k) = ∅ := by
        ext w; simp only [box, hk, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; linarith [abs_nonneg w.re, h.1]
      have h0' : exitTime (box k (1 / k)) (Z · ω) = 0 :=
        exitTime_eq_zero_of_not_mem (γ := (Z · ω)) (by rw [hBk]; exact notMem_empty _)
      simp only [hXk, exitPoint, h0', ENNReal.toNNReal_zero]
      simpa [hz ω] using hzH
    have hk0 : (0 : ℝ) < k := lt_of_le_of_ne (Nat.cast_nonneg k) (Ne.symm hk)
    by_cases hzk : (fun t => Z t ω) 0 ∈ box k (1 / k)
    · have hne : exitTime (box k (1 / k)) (Z · ω) ≠ ⊤ :=
        ne_top_of_le_ne_top hω.ne (exitTime_mono (box_subset_H (by positivity)))
      exact closure_box_subset_H (by positivity)
        (exitPoint_mem_closure (isOpen_box _ _) (hZ.continuous ω) hzk hne)
    · have h0' : exitTime (box k (1 / k)) (Z · ω) = 0 :=
        exitTime_eq_zero_of_not_mem (γ := (Z · ω)) hzk
      simp only [hXk, exitPoint, h0', ENNReal.toNNReal_zero]
      simpa [hz ω] using hzH
  have hlim : Tendsto (fun k : ℕ => ∫ ω, Φ (Xk k ω) ∂P) atTop
      (𝓝 (∫ ω, f (exitPoint H (Z · ω)).re ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) (fun k => ?_)
      (integrable_const _) (fun k => ?_) ?_
    · exact (hΦm.comp (hXkm k)).aestronglyMeasurable
    · filter_upwards [hfin] with ω hω
      rw [Real.norm_eq_abs]
      exact abs_poissonIntegralH_le φ (hXkH k ω hω)
    · filter_upwards [hfin, him] with ω hω hωi
      have hXr : exitPoint H (Z · ω) = ((exitPoint H (Z · ω)).re : ℂ) := by
        apply Complex.ext <;> simp [hωi]
      have hconv := tendsto_exitPoint_box (hZ.continuous ω) hω.ne
      rw [hXr] at hconv
      have hwithin : Tendsto (fun k => Xk k ω) atTop
          (𝓝[H] ((exitPoint H (Z · ω)).re : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hconv, Eventually.of_forall fun k => hXkH k ω hω⟩
      exact (tendsto_poissonIntegralH hφf f.continuous.continuousAt).comp hwithin
  have hconst : Tendsto (fun k : ℕ => ∫ ω, Φ (Xk k ω) ∂P) atTop (𝓝 (Φ z)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm (eventually_atTop.2 ⟨K, hmean⟩))
  rw [tendsto_nhds_unique hlim hconst, hΦz]

/-- **The exit law of planar Brownian motion from `ℍ` is harmonic measure.** Started at `z ∈ ℍ`,
the (real) exit point from `ℍ` has law `harmonicMeasureH z`. -/
theorem map_re_exitPoint_H (hZ : IsPlanarBrownian 𝓕 Z P) {z : ℂ} (hz : ∀ ω, Z 0 ω = z)
    (hzH : z ∈ H) :
    P.map (fun ω => (exitPoint H (Z · ω)).re) = harmonicMeasureH z := by
  have hP := hZ.isProbabilityMeasure
  have hXm : Measurable fun ω => (exitPoint H (Z · ω)).re :=
    continuous_re.measurable.comp
      (measurable_exitPoint hZ.measurable' hZ.continuous QuantumZipper.isOpen_H)
  have : IsProbabilityMeasure (harmonicMeasureH z) := isProbabilityMeasure_harmonicMeasureH hzH
  have : IsProbabilityMeasure (P.map fun ω => (exitPoint H (Z · ω)).re) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hXm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_harmonicMeasureH hzH]
  exact hZ.integral_exitPoint_H_eq hz hzH f

end IsPlanarBrownian

end InteractingSLE
