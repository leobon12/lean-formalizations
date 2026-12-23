import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.S08.Arclength
import PositiveQMetric.S01.Epigraph
import PositiveQMetric.Metric.Weighted

/-!
# Extended metrics, lengths and weights (Definition 1.6, `def:metric`)

Reused from `PositiveQMetric`:

| text | Lean |
|---|---|
| extended metric `D : ℝ^d × ℝ^d → [0,∞]`, separating | `ExtMetric (Space d)` |
| lsc extended metric | `LSCMetric (Space d)`; `D.toExtMetric` forgets lower semicontinuity |
| `(ℝ^d, D)` with the topology of `D` | `D.Space`, with the identity maps `D.pt`, `D.val` |
| `D`-path on `[a,b]` | `D.IsCurve P a b` (`a ≤ b` and `P` is continuous on `[a,b]` for `D`; no Euclidean continuity) |
| `len_D(P)` | `D.len P a b`, supremum over partitions |
| `D(x,y;U)` | `D.internal U (x,y)` for `x, y ∈ U`, or `internalEDist (D.pt '' U) (D.pt x) (D.pt y)` for all `x, y` |
| `D(A,B;U)` | infimum over `x ∈ A`, `y ∈ B` |
| length metric | `D.IsLength` |
| nonsingular point | `D.Nonsingular` |

New: the action `w · D` of a weight. `PositiveQMetric` has `ExtMetric.weightedDistOn`, which differs from the text in two ways:
it admits paths of infinite `D`-length, and it integrates by lower Darboux sums. For weights that are continuous along `D`-paths
the two definitions agree (`weyl_eq_weightedDistOn`). But (A3) speaks about weights that are continuous for the Euclidean
topology, and that `D`-paths are Euclidean continuous is a theorem (`lem:axregular`) whose proof uses the restriction to
finite length. So the definition of the text is stated literally here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace NonposCharge

variable {α : Type*}

/-- `∫_P w d len_D` for a `D`-path `P` of finite length: the Lebesgue integral of `w ∘ P` for the Stieltjes measure of the
`D`-length of initial pieces of `P` (`curveArclengthMeasure` of `PositiveQMetric`). For lsc `D` and Euclidean continuous `w`, as in
Definition 1.6, the integrand is measurable (`aemeasurable_arcIntegrand`), although `P` is only continuous for `D`. So `∫⁻` is
here an integral and not a lower integral of a function that may fail to be measurable. -/
def arcIntegral (D : ExtMetric α) (w : α → ℝ) (P : ℝ → α) {a b : ℝ} (hP : D.IsCurve P a b)
    (hL : D.len P a b ≠ ∞) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (w (P t)) ∂(curveArclengthMeasure (D.pt ∘ P) hP.1 hP.2 hL)

/-- `(w · D)(x,y)` in **Definition 1.6** (`def:metric`): the infimum of `∫_P w d len_D` over all `D`-paths `P` from `x` to `y`
with `len_D(P) < ∞`, on arbitrary compact parameter intervals; `inf ∅ = ∞`. It is used for positive `w` only
(`ENNReal.ofReal` then has no effect on the values of `w`). -/
def weyl (D : ExtMetric α) (w : α → ℝ) (p : α × α) : ℝ≥0∞ :=
  ⨅ (P : ℝ → α) (a : ℝ) (b : ℝ) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) (_ : P a = p.1) (_ : P b = p.2),
    arcIntegral D w P hP hL

theorem weyl_le (D : ExtMetric α) (w : α → ℝ) {P : ℝ → α} {a b : ℝ} (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) :
    weyl D w (P a, P b) ≤ arcIntegral D w P hP hL :=
  iInf_le_of_le P <| iInf_le_of_le a <| iInf_le_of_le b <| iInf_le_of_le hP <| iInf_le_of_le hL <|
    iInf_le_of_le rfl <| iInf_le_of_le rfl le_rfl

theorem le_weyl {D : ExtMetric α} {w : α → ℝ} {p : α × α} {e : ℝ≥0∞}
    (h : ∀ (P : ℝ → α) (a b : ℝ) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞), P a = p.1 → P b = p.2 →
      e ≤ arcIntegral D w P hP hL) : e ≤ weyl D w p := by
  simp only [weyl, le_iInf_iff]
  exact h

/-- If `D` is lsc and `P` is continuous for `D`, then preimages under `P` of Euclidean compact sets are closed. -/
theorem isClosed_preimage_of_isCurve {d : ℕ} (D : LSCMetric (Space d)) {P : ℝ → Space d} {a b : ℝ}
    (hP : D.toExtMetric.IsCurve P a b) {Q : Set (Space d)} (hQ : IsCompact Q) :
    IsClosed (Icc a b ∩ P ⁻¹' Q) := by
  refine isClosed_of_closure_subset fun s hs => ?_
  obtain ⟨u, hu, hus⟩ := mem_closure_iff_seq_limit.1 hs
  have hsI : s ∈ Icc a b := isClosed_Icc.mem_of_tendsto hus (Eventually.of_forall fun n => (hu n).1)
  obtain ⟨x, hxQ, φ, hφ, hx⟩ := hQ.tendsto_subseq fun n => (hu n).2
  refine ⟨hsI, ?_⟩
  have h1 : Tendsto (D.toExtMetric.pt ∘ (fun n => P (u (φ n)))) atTop (𝓝 (D.toExtMetric.pt (P s))) := by
    have h2 := (hP.2 s hsI).tendsto
    have h3 : Tendsto (fun n => u (φ n)) atTop (𝓝[Icc a b] s) :=
      tendsto_nhdsWithin_iff.2 ⟨hus.comp hφ.tendsto_atTop, Eventually.of_forall fun n => (hu (φ n)).1⟩
    exact h2.comp h3
  have h4 : x = P s := D.eq_of_ambient_and_metric_limits (u := fun n => P (u (φ n))) hx h1
  show P s ∈ Q
  rw [← h4]; exact hxQ

/-- The integrand in `arcIntegral` is measurable: no lower integral of a non-measurable function occurs in Definition 1.6. -/
theorem aemeasurable_arcIntegrand {d : ℕ} (D : LSCMetric (Space d)) {P : ℝ → Space d} {a b : ℝ}
    (hP : D.toExtMetric.IsCurve P a b) (hL : D.toExtMetric.len P a b ≠ ∞) {w : Space d → ℝ} (hw : Continuous w) :
    AEMeasurable (fun t => ENNReal.ofReal (w (P t)))
      (curveArclengthMeasure (D.toExtMetric.pt ∘ P) hP.1 hP.2 hL) := by
  have hr : Measurable ((Icc a b).domRestrict P) := by
    refine measurable_of_isClosed fun F hF => ?_
    have he : (Icc a b).domRestrict P ⁻¹' F =
        Subtype.val ⁻¹' (⋃ n : ℕ, Icc a b ∩ P ⁻¹' (F ∩ Metric.closedBall 0 n)) := by
      ext t
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_ge ‖P t‖
        exact ⟨n, t.2, h, hn⟩
      · rintro ⟨n, -, h, -⟩; exact h
    rw [he]
    exact measurable_subtype_coe (MeasurableSet.iUnion fun n =>
      (isClosed_preimage_of_isCurve D hP ((isCompact_closedBall 0 (n : ℝ)).inter_left hF)).measurableSet)
  have h1 : AEMeasurable (fun t => ENNReal.ofReal (w (P t)))
      ((curveArclengthClock (D.toExtMetric.pt ∘ P) hP.1 hP.2 hL).measure.restrict (Icc a b)) := by
    refine (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).2 ?_
    exact ((ENNReal.measurable_ofReal.comp hw.measurable).comp hr).aemeasurable
  exact h1.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

/-- A constant weight: `c · D = c D` for a length metric, also at infinite distance. -/
theorem weyl_const (D : ExtMetric α) (hD : D.IsLength) {c : ℝ} (hc : 0 < c) (x y : α) :
    weyl D (fun _ => c) (x, y) = ENNReal.ofReal c * D (x, y) := by
  have key : ∀ (P : ℝ → α) (a b : ℝ) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞),
      arcIntegral D (fun _ => c) P hP hL = ENNReal.ofReal c * D.len P a b := fun P a b hP hL => by
    unfold arcIntegral
    rw [lintegral_const]
    exact congrArg _ (curveArclengthMeasure_univ (D.pt ∘ P) hP.1 hP.2 hL)
  apply le_antisymm
  · rw [← hD x y, internalEDist, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun γ => ?_
    have hP : D.IsCurve (D.val ∘ γ.1.extend) 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
    by_cases hL : D.len (D.val ∘ γ.1.extend) 0 1 = ∞
    · have : pathLength γ.1 = ∞ := hL
      rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']; exact le_top
    · have h := weyl_le D (fun _ => c) hP hL
      rw [key] at h
      have e0 : (D.val ∘ γ.1.extend) 0 = x := by simp
      have e1 : (D.val ∘ γ.1.extend) 1 = y := by simp
      rw [e0, e1] at h
      exact h
  · refine le_weyl fun P a b hP hL ha hb => ?_
    rw [key]
    refine mul_le_mul' le_rfl ?_
    simp only at ha hb
    rw [← ha, ← hb]
    exact D.le_len P hP.1

/-- Set integrals over consecutive intervals add up. -/
private theorem sum_setLIntegral_Ioc' (μ : Measure ℝ) (F : ℝ → ℝ≥0∞) {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫⁻ τ in Ioc (u i) (u (i + 1)), F τ ∂μ = ∫⁻ τ in Ioc (u 0) (u n), F τ ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (hu (Nat.zero_le n)) (hu (Nat.le_succ n))]

/-- For a weight that is continuous along the path, the integral against arclength is the weighted length of
`HigherDimLQGMetric` (lower Darboux-Stieltjes sums). Adapted from `weightedLength_eq_lintegral_of_curveLength` there. -/
theorem lintegral_arclength_eq_weightedLength {X : Type*} [EMetricSpace X] {v : X → ℝ} {Q : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hQ : ContinuousOn Q (Icc a b)) (hfin : curveLength Q a b ≠ ⊤)
    (hv : ContinuousOn (fun t => v (Q t)) (Icc a b)) :
    ∫⁻ t, ENNReal.ofReal (v (Q t)) ∂(curveArclengthMeasure Q hab hQ hfin) = weightedLength v Q a b := by
  set μ := curveArclengthMeasure Q hab hQ hfin with hμ
  set F : ℝ → ℝ≥0∞ := fun τ => ENNReal.ofReal (v (Q τ)) with hF
  have hIoc : ∀ u t, a ≤ u → u ≤ t → t ≤ b → curveLength Q u t = μ (Ioc u t) := fun u t h1 h2 h3 =>
    (curveArclengthMeasure_Ioc Q hab hQ hfin ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2).symm
  have htot : ∫⁻ t, F t ∂μ = ∫⁻ t in Ioc a b, F t ∂μ := by
    rw [hμ, curveArclengthMeasure, Measure.restrict_restrict measurableSet_Ioc, inter_self]
  rw [htot]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    set L := curveLength Q a b with hLdef
    set ε : ℝ := η / (L.toReal + 1) with hεdef
    have hεpos : 0 < ε := div_pos (by exact_mod_cast hη) (by positivity)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hv) ε hεpos
    obtain ⟨N, hN, hNδ⟩ := exists_uniform_fine hab hδ
    set p := IccPartition.uniform hab N hN with hp
    have hstep : ∀ k, p.t (k + 1) - p.t k = (b - a) / N := IccPartition.uniform_step hab N hN
    have hmono : Monotone p.t := fun i j hij => by
      show a + (i : ℝ) * ((b - a) / N) ≤ a + (j : ℝ) * ((b - a) / N)
      have : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.2 hab) (Nat.cast_nonneg N)
      gcongr
    have hpiece : ∀ k < N, ∀ τ ∈ Icc (p.t k) (p.t (k + 1)),
        F τ ≤ infAlong v Q (p.t k) (p.t (k + 1)) + ENNReal.ofReal ε := by
      intro k hk τ hτ
      have hsub : Icc (p.t k) (p.t (k + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (p.mem_Icc hk.le).1 (p.mem_Icc (Nat.succ_le_of_lt hk)).2
      rw [← tsub_le_iff_right]
      refine le_infAlong fun σ hσ => ?_
      rw [tsub_le_iff_right]
      have hdist : dist τ σ < δ := by
        rw [Real.dist_eq, abs_lt]
        have := hstep k
        constructor <;> linarith [hτ.1, hτ.2, hσ.1, hσ.2]
      have h1 := hδ' τ (hsub hτ) σ (hsub hσ) hdist
      rw [Real.dist_eq, abs_lt] at h1
      calc F τ ≤ ENNReal.ofReal (v (Q σ) + ε) := ENNReal.ofReal_le_ofReal (by linarith [h1.2])
        _ ≤ ENNReal.ofReal (v (Q σ)) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    have hp0 : p.t 0 = a := p.zero
    have hpN : p.t N = b := p.last
    have hsumlen : ∑ k ∈ Finset.range N, curveLength Q (p.t k) (p.t (k + 1)) = L := by
      rw [sum_curveLength_eq Q hmono N, hp0, hpN]
    calc ∫⁻ τ in Ioc a b, F τ ∂μ = ∑ k ∈ Finset.range N, ∫⁻ τ in Ioc (p.t k) (p.t (k + 1)), F τ ∂μ := by
          rw [sum_setLIntegral_Ioc' μ F hmono N, hp0, hpN]
      _ ≤ ∑ k ∈ Finset.range N, (infAlong v Q (p.t k) (p.t (k + 1)) + ENNReal.ofReal ε) *
            curveLength Q (p.t k) (p.t (k + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          rw [hIoc _ _ (p.mem_Icc hk'.le).1 (hmono (Nat.le_succ k)) (p.mem_Icc (Nat.succ_le_of_lt hk')).2,
            ← setLIntegral_const]
          exact setLIntegral_mono' measurableSet_Ioc fun τ hτ => hpiece k hk' τ ⟨hτ.1.le, hτ.2⟩
      _ = p.sum (fun u v' => infAlong v Q u v' * curveLength Q u v') + ENNReal.ofReal ε * L := by
          simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsumlen]
          rfl
      _ ≤ weightedLength v Q a b + η := by
          refine add_le_add (le_partitionSup p) ?_
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hεpos.le, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [η.coe_nonneg, (ENNReal.toReal_nonneg : 0 ≤ L.toReal)]
  · refine partitionSup_le fun p => ?_
    have hmono : Monotone fun i => p.t (min i p.n) := fun i j hij =>
      p.le_t (min_le_min_right p.n hij) (min_le_right _ _)
    calc p.sum (fun u v' => infAlong v Q u v' * curveLength Q u v')
        ≤ ∑ i ∈ Finset.range p.n, ∫⁻ τ in Ioc (p.t (min i p.n)) (p.t (min (i + 1) p.n)), F τ ∂μ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          rw [min_eq_left hi'.le, min_eq_left (by omega)]
          obtain ⟨h1, h2, h3⟩ := p.step hi'
          show infAlong v Q (p.t i) (p.t (i + 1)) * curveLength Q (p.t i) (p.t (i + 1)) ≤ _
          rw [hIoc _ _ h1 h2 h3, ← setLIntegral_const]
          exact setLIntegral_mono' measurableSet_Ioc fun τ hτ => infAlong_le ⟨hτ.1.le, hτ.2⟩
      _ = ∫⁻ τ in Ioc a b, F τ ∂μ := by
          rw [sum_setLIntegral_Ioc' μ F hmono p.n]
          simp only [Nat.zero_min, min_self, p.zero, p.last]

/-- For a positive weight that is continuous for the topology of `D`, the action `w · D` of the text is the weighted distance
`weightedDistOn` of `PositiveQMetric`. In particular they agree when `D`-continuity implies Euclidean continuity. -/
theorem weyl_eq_weightedDistOn (D : ExtMetric α) {w : α → ℝ} (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    (p : α × α) : weyl D w p = D.weightedDistOn w univ p := by
  have key : ∀ (P : ℝ → α) (a b : ℝ) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞),
      arcIntegral D w P hP hL = D.weightedLen w P a b := fun P a b hP hL =>
    lintegral_arclength_eq_weightedLength (v := w ∘ D.val) hP.1 hP.2 hL (hw.comp_continuousOn hP.2)
  apply le_antisymm
  · refine le_weylDistOn fun Q hc h0 h1 _ => ?_
    have hP : D.IsCurve (D.val ∘ Q) 0 1 := ⟨zero_le_one, hc⟩
    by_cases hL : D.len (D.val ∘ Q) 0 1 = ∞
    · obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc (0 : ℝ) 1, m ≤ (w ∘ D.val) (Q s) := by
        obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
          (hw.comp_continuousOn hc)
        exact ⟨_, hpos _, fun s hs => hs₀ hs⟩
      rw [weightedLength_eq_top hm zero_le_one hmin hL]
      exact le_top
    · have hle := weyl_le D w hP hL
      rw [key] at hle
      have he : ((D.val ∘ Q) 0, (D.val ∘ Q) 1) = p := by
        simp only [Function.comp_apply, h0, h1, ExtMetric.val_pt]
      rwa [he] at hle
  · refine le_weyl fun P a b hP hL ha hb => ?_
    rw [key]
    have := D.weightedDistOn_le_weightedLen w univ hP (mapsTo_univ _ _)
    rwa [ha, hb] at this

end NonposCharge
