import ParameterizedWalk.Brownian.PCAFRevuz
import ParameterizedWalk.Brownian.FiniteVariationMartingale

/-!
# Uniqueness of the PCAF

Blueprint W5, Lemma 9.3 (uniqueness), Lemma 9.9.D(b); ruling W17. Two functionals with the frozen `IsRevuzPCAF` for the same
`μ` (with the decay condition) agree `P_x`-almost surely, for all times, for every `x ∈ D`.

Proof. As every bounded open set has a Green function (`isGreenFunction_domainGreen`), the identity `revuz` can be used on `D`
itself. With `v(y) = ∫_D G_D(y,z) μ(dz)`, additivity and the Markov property give, for `E ∈ F_r`,
`E_x[A_{τ} - A_{r ∧ τ}; E] = E_x[v(B_r); E ∩ {r < τ}]`, independently of `A`. So `N = A_{· ∧ τ} - A'_{· ∧ τ}` has orthogonal
increments, and `ae_eq_zero_of_orthogonal_increments` applies.

* `gridSup`, `iSup_dyadic_eq_of_monotone`: a measurable version of the value at `τ`;
* `measurable_startAt_of_adapted`: a pathwise adapted measurable functional is adapted to `F_t`;
* `lintegral_terminal_sub_eq`: the Markov identity;
* `IsRevuzPCAF.ae_eq`: **uniqueness**; `IsRevuzPCAF.ae_eq_measurePCAF`: every PCAF is the mollifier limit;
* `IsRevuzPCAF.ae_eq_on_exit`, `IsRevuzPCAF.pos_of_hasFullSupport`: locality, Lemma 9.9.D;
* `IsAdmissible.isRevuzPCAF_measurePCAF`: for an admissible `μ`, the constructed functional is a PCAF with full support;
* `measure_pos_of_hasFullSupport`: every nonempty open subset of `D` has positive mass (request Q56).
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### A measurable version of the value at the exit time -/

/-- The dyadic grid `(i, k) ↦ i/2^k`. -/
noncomputable def dyadicGrid (p : ℕ × ℕ) : ℝ≥0 := (p.1 : ℝ≥0) / (2 : ℝ≥0) ^ p.2

/-- `sup_{q ≤ τ_D(f), q dyadic} A_q(f)`: a measurable version of the value of `A` at `τ_D`. -/
noncomputable def gridSup (A : BrownianPath d → ℝ≥0 → ℝ≥0) (D : Set (Euc d)) (f : BrownianPath d) : ℝ≥0∞ :=
  ⨆ p : ℕ × ℕ, if (dyadicGrid p : ℝ≥0∞) ≤ pathExitTime D f then (A f (dyadicGrid p) : ℝ≥0∞) else 0

lemma measurable_gridSup {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hm : ∀ t, Measurable fun f => A f t)
    {D : Set (Euc d)} (hD : IsOpen D) : Measurable (gridSup A D) :=
  Measurable.iSup fun _ => Measurable.ite (measurableSet_le measurable_const (measurable_pathExitTime hD))
    (hm _).coe_nnreal_ennreal measurable_const

/-- For nondecreasing continuous `a` and finite `τ`, the dyadic supremum is `a(τ)`. -/
theorem iSup_dyadic_eq_of_monotone {a : ℝ≥0 → ℝ≥0} (hm : Monotone a) (hc : Continuous a) {τ : ℝ≥0∞} (hτ : τ ≠ ⊤) :
    (⨆ p : ℕ × ℕ, if (dyadicGrid p : ℝ≥0∞) ≤ τ then (a (dyadicGrid p) : ℝ≥0∞) else 0) = a τ.toNNReal := by
  refine le_antisymm (iSup_le fun p => ?_) ?_
  · split_ifs with h
    · refine ENNReal.coe_le_coe.mpr (hm ?_)
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ]
      exact h
    · exact zero_le
  · set t : ℝ≥0 := τ.toNNReal with ht
    set q : ℕ → ℝ≥0 := fun k => dyadicGrid (⌊(2 : ℝ≥0) ^ k * t⌋₊, k) with hq
    have hqle : ∀ k, q k ≤ t := by
      intro k
      simp only [hq, dyadicGrid]
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact Nat.floor_le (by positivity)
    have hqlim : Tendsto q atTop (𝓝 t) := by
      refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun k => (hqle k).trans_lt hb⟩
      have hgap : 0 < t - b := tsub_pos_of_lt hb
      have hpow : Tendsto (fun k : ℕ => ((1 / 2 : ℝ≥0)) ^ k) atTop (𝓝 0) :=
        NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow.eventually_lt_const hgap)
      filter_upwards [eventually_ge_atTop K] with k hk
      have h1 : (1 / 2 : ℝ≥0) ^ k < t - b := hK k hk
      have h2 : (2 : ℝ≥0) ^ k * t < (⌊(2 : ℝ≥0) ^ k * t⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one _
      have h2k : (0 : ℝ≥0) < 2 ^ k := by positivity
      have h3 : b + (1 / 2 : ℝ≥0) ^ k < t := by
        rw [lt_tsub_iff_left, add_comm] at h1
        rwa [add_comm] at h1
      have h4 : (2 : ℝ≥0) ^ k * (1 / 2 : ℝ≥0) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      have h5 : (2 : ℝ≥0) ^ k * (b + (1 / 2 : ℝ≥0) ^ k) < (2 : ℝ≥0) ^ k * t := mul_lt_mul_of_pos_left h3 h2k
      rw [mul_add, h4] at h5
      have h6 : (2 : ℝ≥0) ^ k * b + 1 < (⌊(2 : ℝ≥0) ^ k * t⌋₊ : ℝ≥0) + 1 := h5.trans h2
      have h7 : (2 : ℝ≥0) ^ k * b < (⌊(2 : ℝ≥0) ^ k * t⌋₊ : ℝ≥0) := lt_of_add_lt_add_right h6
      simp only [hq, dyadicGrid]
      rwa [lt_div_iff₀ h2k, mul_comm]
    have hlim : Tendsto (fun k => (a (q k) : ℝ≥0∞)) atTop (𝓝 (a t : ℝ≥0∞)) :=
      ENNReal.continuous_coe.tendsto _ |>.comp ((hc.tendsto t).comp hqlim)
    refine le_of_tendsto' hlim fun k => ?_
    refine le_iSup_of_le (⌊(2 : ℝ≥0) ^ k * t⌋₊, k) ?_
    have hle : (q k : ℝ≥0∞) ≤ τ := by
      rw [← ENNReal.coe_toNNReal hτ]
      exact ENNReal.coe_le_coe.mpr (hqle k)
    change (a (q k) : ℝ≥0∞) ≤ if (q k : ℝ≥0∞) ≤ τ then (a (q k) : ℝ≥0∞) else 0
    split_ifs
    exact le_rfl

/-- A functional of the absolute path which is measurable and pathwise adapted is adapted to the filtration of `B`. -/
theorem measurable_startAt_of_adapted {F : BrownianPath d → ℝ} {s : ℝ≥0} (hm : Measurable F)
    (had : ∀ f g : BrownianPath d, (∀ r ≤ s, f r = g r) → F f = F g) (x : Euc d) :
    Measurable[speedTwoFiltration d s] fun ω => F (startAt x ω) := by
  let stop : BrownianPath d → BrownianPath d := fun ω =>
    (startAt x ω).comp ⟨fun t => min t s, by fun_prop⟩
  have hstop : Measurable[speedTwoFiltration d s] stop := by
    refine (@ContinuousMap.measurable_iff_eval ℝ≥0 (Euc d) _ _ _ _ _ _ _ _ (BrownianPath d)
      (speedTwoFiltration d s) stop).mpr fun t => ?_
    exact measurable_startAt_apply x (min_le_right t s)
  have heq : (fun ω => F (startAt x ω)) = F ∘ stop := by
    funext ω
    refine had _ _ fun r hr => ?_
    change startAt x ω r = startAt x ω (min r s)
    rw [min_eq_left hr]
  rw [heq]
  exact hm.comp hstop

/-- `E[H Δ] = 0` for `H` bounded and `m`-measurable, if `Δ` has mean zero on the events of `m`. -/
lemma integral_mul_eq_zero_of_setIntegral_eq_zero {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : @Measure Ω m₀} [IsFiniteMeasure P] {Z H : Ω → ℝ} (hZ : Integrable Z P)
    (hH : StronglyMeasurable[m] H) {C : ℝ} (hC : ∀ ω, |H ω| ≤ C)
    (h : ∀ E, MeasurableSet[m] E → ∫ ω in E, Z ω ∂P = 0) : ∫ ω, H ω * Z ω ∂P = 0 := by
  have hce : P[Z | m] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hZ (fun _ _ _ => integrableOn_zero) (fun E hE _ => ?_)
      aestronglyMeasurable_zero).symm
    simp [h E hE]
  have hpull := condExp_stronglyMeasurable_mul_of_bound hm hH hZ C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  have hint : ∫ ω, H ω * Z ω ∂P = ∫ ω, (P[H * Z | m]) ω ∂P := (integral_condExp hm).symm
  rw [hint, integral_congr_ae hpull, integral_congr_ae (hce.mono fun ω hω => by
    simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero] : (H * P[Z | m]) =ᵐ[P] fun _ => (0 : ℝ))]
  simp

/-! ### The functional along the stopped path -/

section Stopped

variable {A : BrownianPath d → ℝ≥0 → ℝ≥0} {D W : Set (Euc d)} {μ : Measure (Euc d)} {x : Euc d}

/-- A functional measurable in the path and a.s. continuous in time can be evaluated at measurable random times. -/
lemma aemeasurable_comp_time (hm : ∀ t, Measurable fun f => A f t)
    (hc : ∀ᵐ ω ∂euclideanWienerLaw d, Continuous (A (startAt x ω))) {σ : BrownianPath d → ℝ≥0} (hσ : Measurable σ) :
    AEMeasurable (fun ω => A (startAt x ω) (σ ω)) (euclideanWienerLaw d) := by
  set S : Set (BrownianPath d) := toMeasurable (euclideanWienerLaw d) {ω | Continuous (A (startAt x ω))}ᶜ with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : euclideanWienerLaw d S = 0 := by
    rw [hS, measure_toMeasurable]
    exact ae_iff.mp hc
  have hsub : ∀ ω, ω ∉ S → Continuous (A (startAt x ω)) := by
    intro ω hω
    by_contra hnc
    exact hω (subset_toMeasurable _ _ hnc)
  set B : ℝ≥0 → BrownianPath d → ℝ≥0 := fun t ω => Sᶜ.indicator (fun ω => A (startAt x ω) t) ω with hB
  have hBc : ∀ ω, Continuous fun t => B t ω := by
    intro ω
    by_cases hω : ω ∈ S
    · have : (fun t => B t ω) = fun _ => 0 := by
        funext t
        simp [hB, hω]
      rw [this]
      exact continuous_const
    · have : (fun t => B t ω) = A (startAt x ω) := by
        funext t
        simp [hB, hω]
      rw [this]
      exact hsub ω hω
  have hBm : ∀ t, Measurable (B t) := fun t =>
    ((hm t).comp (measurable_startAt x)).indicator hSm.compl
  have hu : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hBc hBm
  refine ⟨fun ω => B (σ ω) ω, hu.comp (hσ.prodMk measurable_id), ?_⟩
  have hae : ∀ᵐ ω ∂euclideanWienerLaw d, ω ∉ S := measure_eq_zero_iff_ae_notMem.mp hS0
  filter_upwards [hae] with ω hω
  simp [hB, hω]

/-- `A_{t ∧ τ_D}` along `B` from `x`, as a real process. -/
noncomputable def stoppedPCAF (A : BrownianPath d → ℝ≥0 → ℝ≥0) (D : Set (Euc d)) (x : Euc d) (t : ℝ≥0)
    (ω : BrownianPath d) : ℝ :=
  A (startAt x ω) (stopTimeAt (fun ω => pathExitTime D (startAt x ω)) t ω)

/-- `A_{τ_D}` along `B` from `x`, as a real variable. -/
noncomputable def terminalPCAF (A : BrownianPath d → ℝ≥0 → ℝ≥0) (D : Set (Euc d)) (x : Euc d)
    (ω : BrownianPath d) : ℝ :=
  A (startAt x ω) (pathExitTime D (startAt x ω)).toNNReal

/-- The potential `v(y) = ∫_D G_D(y,z) μ(dz)`. -/
noncomputable def greenPotential (D : Set (Euc d)) (μ : Measure (Euc d)) (y : Euc d) : ℝ≥0∞ :=
  ∫⁻ z in D, ENNReal.ofReal (domainGreen D y z) ∂μ

/-- `E_y[gridSup] = v(y)`: this is the frozen `revuz` field on `W = D`. -/
lemma brownianLIntegral_gridSup (hd : 2 ≤ d) (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hWD : W ⊆ D)
    (hA : IsRevuzPCAF D μ A) {y : Euc d} (hy : y ∈ W) : brownianLIntegral y (gridSup A W) = greenPotential W μ y := by
  have hd1 : 1 ≤ d := by omega
  rw [greenPotential, ← hA.revuz W hW hWD _ (isGreenFunction_domainGreen hd hW hWb) y hy, brownianLIntegral,
    brownianLIntegral]
  refine lintegral_congr_ae ?_
  filter_upwards [hA.pathwise y (hWD hy), ae_pathExitTime_ne_top hd1 hWb y] with ω hω hfin
  rw [gridSup, iSup_dyadic_eq_of_monotone hω.2.1 hω.2.2.1 hfin, valueUpTo_of_monotone hω.2.1 hfin]

/-- The value of `gridSup` along the shifted path, on a good path. -/
lemma gridSup_shiftPath {f : BrownianPath d} {r : ℝ≥0} (hmono : Monotone (A f)) (hcont : Continuous (A f))
    (hadd : ∀ u : ℝ≥0, A f (r + u) = A f r + A (shiftPath r f) u) (hr : (r : ℝ≥0∞) < pathExitTime D f)
    (hfin : pathExitTime D f ≠ ⊤) :
    gridSup A D (shiftPath r f) =
      ENNReal.ofReal ((A f (pathExitTime D f).toNNReal : ℝ) - A f r) := by
  have hbval : ∀ u, A (shiftPath r f) u = A f (r + u) - A f r := fun u => by
    rw [hadd u, add_tsub_cancel_left]
  have hbm : Monotone (A (shiftPath r f)) := by
    intro u v huv
    have h1 := hmono (add_le_add (le_refl r) huv)
    rw [hadd, hadd] at h1
    exact le_of_add_le_add_left h1
  have hbc : Continuous (A (shiftPath r f)) := by
    have : A (shiftPath r f) = fun u => A f (r + u) - A f r := funext hbval
    rw [this]
    exact (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hsum := add_pathExitTime_shiftPath (U := D) hr
  have hfin' : pathExitTime D (shiftPath r f) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum
    exact hfin hsum.symm
  have htn : r + (pathExitTime D (shiftPath r f)).toNNReal = (pathExitTime D f).toNNReal := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal hfin', ENNReal.coe_toNNReal hfin, hsum]
  rw [gridSup, iSup_dyadic_eq_of_monotone hbm hbc hfin', ← htn, hadd]
  push_cast
  rw [add_sub_cancel_left, ENNReal.ofReal_coe_nnreal]

/-- **The Markov identity**: `E_x[(A_τ - A_{r ∧ τ}) 1_E] = E_x[v(B_r) 1_{E ∩ {r < τ}}]` for `E ∈ F_r`. The right side does not
depend on `A`. -/
theorem lintegral_terminal_sub_eq (hd : 2 ≤ d) (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hWD : W ⊆ D)
    (hA : IsRevuzPCAF D μ A) (hx : x ∈ W) (r : ℝ≥0) {E : Set (BrownianPath d)}
    (hE : MeasurableSet[speedTwoFiltration d r] E) :
    ∫⁻ ω in E, ENNReal.ofReal (terminalPCAF A W x ω - stoppedPCAF A W x r ω) ∂euclideanWienerLaw d =
      ∫⁻ ω, (E ∩ {ω | (r : ℝ≥0∞) < pathExitTime W (startAt x ω)}).indicator
        (fun ω => greenPotential W μ (startAt x ω r)) ω ∂euclideanWienerLaw d := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hτ : IsStoppingTime (speedTwoFiltration d) (fun _ => ((r : ℝ≥0) : ℝ≥0∞)) :=
    isStoppingTime_const (speedTwoFiltration d) r
  have hms : hτ.measurableSpace = speedTwoFiltration d r :=
    IsStoppingTime.measurableSpace_const (speedTwoFiltration d) r
  have hEm : MeasurableSet E := (speedTwoFiltration d).le r _ hE
  have hT := isStoppingTime_pathExitTime hW x
  have hGset : MeasurableSet[speedTwoFiltration d r] {ω | (r : ℝ≥0∞) < pathExitTime W (startAt x ω)} := by
    have := (hT.measurableSet_le r).compl
    convert this using 1
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff]
    exact not_le.symm
  set G : Set (BrownianPath d) := E ∩ {ω | (r : ℝ≥0∞) < pathExitTime W (startAt x ω)} with hG
  have hGm : MeasurableSet[speedTwoFiltration d r] G := hE.inter hGset
  have hg : Measurable[hτ.measurableSpace] (G.indicator (1 : BrownianPath d → ℝ≥0∞)) := by
    rw [hms]
    exact (@measurable_const _ _ _ (speedTwoFiltration d r) (1 : ℝ≥0∞)).indicator hGm
  have hmain := lintegral_mul_shift_startAt hτ (Eventually.of_forall fun _ => ENNReal.coe_ne_top) x hg
    (measurable_gridSup hA.measurable hW)
  simp only [ENNReal.toNNReal_coe] at hmain
  have hright : ∫⁻ ω, G.indicator 1 ω * brownianLIntegral (startAt x ω r) (gridSup A W) ∂euclideanWienerLaw d =
      ∫⁻ ω, G.indicator (fun ω => greenPotential W μ (startAt x ω r)) ω ∂euclideanWienerLaw d := by
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ G
    · have hmem : startAt x ω r ∈ W := mem_of_lt_pathExitTime hω.2
      rw [indicator_of_mem hω, Pi.one_apply, one_mul, brownianLIntegral_gridSup hd hW hWb hWD hA hmem,
        indicator_of_mem hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  rw [← hright, ← hmain, ← lintegral_indicator hEm]
  refine lintegral_congr_ae ?_
  filter_upwards [hA.pathwise x (hWD hx), ae_pathExitTime_ne_top hd1 hWb x] with ω hω hfin
  obtain ⟨-, hmono, hcont, -, hadd⟩ := hω
  by_cases hωE : ω ∈ E
  · rw [indicator_of_mem hωE]
    by_cases hr : (r : ℝ≥0∞) < pathExitTime W (startAt x ω)
    · have hωG : ω ∈ G := ⟨hωE, hr⟩
      have hstop : stopTimeAt (fun ω => pathExitTime W (startAt x ω)) r ω = r := by
        rw [← ENNReal.coe_inj, coe_stopTimeAt, min_eq_right hr.le]
      rw [indicator_of_mem hωG, Pi.one_apply, one_mul,
        gridSup_shiftPath hmono hcont (hadd r · (hr.trans_le (pathExitTime_le_of_subset hWD _))) hr hfin,
        terminalPCAF, stoppedPCAF, hstop]
    · have hωG : ω ∉ G := fun h => hr h.2
      rw [indicator_of_notMem hωG, zero_mul, terminalPCAF, stoppedPCAF]
      have : stopTimeAt (fun ω => pathExitTime W (startAt x ω)) r ω = (pathExitTime W (startAt x ω)).toNNReal := by
        rw [stopTimeAt, min_eq_left (not_lt.mp hr)]
      rw [this, sub_self, ENNReal.ofReal_zero]
  · have hωG : ω ∉ G := fun h => hωE h.1
    rw [indicator_of_notMem hωE, indicator_of_notMem hωG, zero_mul]

section FixedStart

variable (hd : 2 ≤ d) (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hWD : W ⊆ D) (hx : x ∈ W)
include hd hW hWb hWD hx

/-- The terminal value is integrable when the potential is bounded. -/
lemma integrable_terminalPCAF (hA : IsRevuzPCAF D μ A) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hv : ∀ y ∈ W, greenPotential W μ y ≤ K) : Integrable (terminalPCAF A W x) (euclideanWienerLaw d) := by
  have hd1 : 1 ≤ d := by omega
  have hcA : ∀ᵐ ω ∂euclideanWienerLaw d, Continuous (A (startAt x ω)) := by
    filter_upwards [hA.pathwise x (hWD hx)] with ω hω using hω.2.2.1
  have hτm := (isStoppingTime_pathExitTime hW x).measurable'
  have hm : AEMeasurable (terminalPCAF A W x) (euclideanWienerLaw d) :=
    (aemeasurable_comp_time hA.measurable hcA hτm.ennreal_toNNReal).coe_nnreal_real
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have h0 : 0 ≤ᵐ[euclideanWienerLaw d] terminalPCAF A W x := Eventually.of_forall fun ω => NNReal.coe_nonneg _
  rw [hasFiniteIntegral_iff_ofReal h0]
  have heq : ∫⁻ ω, ENNReal.ofReal (terminalPCAF A W x ω) ∂euclideanWienerLaw d = greenPotential W μ x := by
    rw [← brownianLIntegral_gridSup hd hW hWb hWD hA hx, brownianLIntegral]
    refine lintegral_congr_ae ?_
    filter_upwards [hA.pathwise x (hWD hx), ae_pathExitTime_ne_top hd1 hWb x] with ω hω hfin
    rw [gridSup, iSup_dyadic_eq_of_monotone hω.2.1 hω.2.2.1 hfin, terminalPCAF, ENNReal.ofReal_coe_nnreal]
  rw [heq]
  exact (hv x hx).trans_lt hK.lt_top

omit hW in
/-- `A_{t ∧ τ} ≤ A_τ`, and the other deterministic facts along a good path. -/
lemma ae_stoppedPCAF_facts (hA : IsRevuzPCAF D μ A) :
    ∀ᵐ ω ∂euclideanWienerLaw d, (∀ t, 0 ≤ stoppedPCAF A W x t ω) ∧
      (∀ t, stoppedPCAF A W x t ω ≤ terminalPCAF A W x ω) ∧
      (∀ s t : ℝ≥0, s ≤ t → stoppedPCAF A W x s ω ≤ stoppedPCAF A W x t ω) ∧
      Continuous (fun t => stoppedPCAF A W x t ω) ∧ stoppedPCAF A W x 0 ω = 0 := by
  have hd1 : 1 ≤ d := by omega
  filter_upwards [hA.pathwise x (hWD hx), ae_pathExitTime_ne_top hd1 hWb x] with ω hω hfin
  obtain ⟨h0, hmono, hcont, -, -⟩ := hω
  refine ⟨fun t => NNReal.coe_nonneg _, fun t => ?_, fun s t hst => ?_, ?_, ?_⟩
  · refine NNReal.coe_le_coe.mpr (hmono ?_)
    exact ENNReal.toNNReal_mono hfin (min_le_left _ _)
  · exact NNReal.coe_le_coe.mpr (hmono (stopTimeAt_mono _ hst _))
  · exact NNReal.continuous_coe.comp (hcont.comp (continuous_stopTimeAt _ ω))
  · have : stopTimeAt (fun ω => pathExitTime W (startAt x ω)) 0 ω = 0 := by
      rw [← ENNReal.coe_inj, coe_stopTimeAt]
      simp
    rw [stoppedPCAF, this, h0]
    rfl

omit hd hWb in
lemma aemeasurable_stoppedPCAF (hA : IsRevuzPCAF D μ A) (t : ℝ≥0) :
    AEMeasurable (stoppedPCAF A W x t) (euclideanWienerLaw d) := by
  have hcA : ∀ᵐ ω ∂euclideanWienerLaw d, Continuous (A (startAt x ω)) := by
    filter_upwards [hA.pathwise x (hWD hx)] with ω hω using hω.2.2.1
  have hτm := (isStoppingTime_pathExitTime hW x).measurable'
  have hσ : Measurable fun ω => stopTimeAt (fun ω => pathExitTime W (startAt x ω)) t ω :=
    (hτm.min measurable_const).ennreal_toNNReal
  exact (aemeasurable_comp_time hA.measurable hcA hσ).coe_nnreal_real

lemma integrable_stoppedPCAF (hA : IsRevuzPCAF D μ A) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hv : ∀ y ∈ W, greenPotential W μ y ≤ K) (t : ℝ≥0) :
    Integrable (stoppedPCAF A W x t) (euclideanWienerLaw d) := by
  refine (integrable_terminalPCAF hd hW hWb hWD hx hA hK hv).mono'
    (aemeasurable_stoppedPCAF hW hWD hx hA t).aestronglyMeasurable ?_
  filter_upwards [ae_stoppedPCAF_facts hd hWb hWD hx hA] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (hω.1 t)]
  exact hω.2.1 t

/-- `∫_E (A_{r' ∧ τ} - A_{r ∧ τ})`, for `r ≤ r'` and `E ∈ F_r`, only depends on the potential `v`. -/
lemma setIntegral_stoppedPCAF_sub (hA : IsRevuzPCAF D μ A) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hv : ∀ y ∈ W, greenPotential W μ y ≤ K) {s t : ℝ≥0} (hst : s ≤ t) {E : Set (BrownianPath d)}
    (hE : MeasurableSet[speedTwoFiltration d s] E) :
    ∫ ω in E, (stoppedPCAF A W x t ω - stoppedPCAF A W x s ω) ∂euclideanWienerLaw d =
      (∫⁻ ω, (E ∩ {ω | (s : ℝ≥0∞) < pathExitTime W (startAt x ω)}).indicator
        (fun ω => greenPotential W μ (startAt x ω s)) ω ∂euclideanWienerLaw d).toReal -
      (∫⁻ ω, (E ∩ {ω | (t : ℝ≥0∞) < pathExitTime W (startAt x ω)}).indicator
        (fun ω => greenPotential W μ (startAt x ω t)) ω ∂euclideanWienerLaw d).toReal := by
  have hEt : MeasurableSet[speedTwoFiltration d t] E := (speedTwoFiltration d).mono hst _ hE
  have hterm := integrable_terminalPCAF hd hW hWb hWD hx hA hK hv
  have hi : ∀ r, Integrable (fun ω => terminalPCAF A W x ω - stoppedPCAF A W x r ω)
      (euclideanWienerLaw d) := fun r => hterm.sub (integrable_stoppedPCAF hd hW hWb hWD hx hA hK hv r)
  have hnn : ∀ r, 0 ≤ᵐ[(euclideanWienerLaw d).restrict E]
      fun ω => terminalPCAF A W x ω - stoppedPCAF A W x r ω := fun r =>
    ae_restrict_of_ae (by
      filter_upwards [ae_stoppedPCAF_facts hd hWb hWD hx hA] with ω hω
      exact sub_nonneg.2 (hω.2.1 r))
  have hval : ∀ r, ∫ ω in E, (terminalPCAF A W x ω - stoppedPCAF A W x r ω) ∂euclideanWienerLaw d =
      (∫⁻ ω in E, ENNReal.ofReal (terminalPCAF A W x ω - stoppedPCAF A W x r ω) ∂euclideanWienerLaw d).toReal :=
    fun r => integral_eq_lintegral_of_nonneg_ae (hnn r) (hi r).restrict.aestronglyMeasurable
  rw [← lintegral_terminal_sub_eq hd hW hWb hWD hA hx s hE, ← lintegral_terminal_sub_eq hd hW hWb hWD hA hx t hEt,
    ← hval s, ← hval t, ← integral_sub (hi s).restrict (hi t).restrict]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  ring

/-- **Uniqueness, with a bounded potential** (Paper Lemma 9.3, uniqueness part). -/
theorem IsRevuzPCAF.ae_eq_of_potential_bound {A' : BrownianPath d → ℝ≥0 → ℝ≥0} {D' : Set (Euc d)}
    {μ' : Measure (Euc d)} (hA : IsRevuzPCAF D μ A) (hWD' : W ⊆ D') (hA' : IsRevuzPCAF D' μ' A')
    (hμμ' : μ.restrict W = μ'.restrict W) {K : ℝ≥0∞} (hK : K ≠ ⊤) (hv : ∀ y ∈ W, greenPotential W μ y ≤ K) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ pathExitTime W (startAt x ω) →
      A (startAt x ω) t = A' (startAt x ω) t := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hpot : greenPotential W μ' = greenPotential W μ := by
    funext y
    simp only [greenPotential, hμμ']
  have hv' : ∀ y ∈ W, greenPotential W μ' y ≤ K := fun y hy => by rw [hpot]; exact hv y hy
  set X := stoppedPCAF A W x with hX
  set X' := stoppedPCAF A' W x with hX'
  set N : ℝ≥0 → BrownianPath d → ℝ := fun t ω => X t ω - X' t ω with hN
  set c : ℝ≥0 → BrownianPath d → ℝ := fun t ω => X t ω + X' t ω with hc
  have hXi := integrable_stoppedPCAF hd hW hWb hWD hx hA hK hv
  have hXi' := integrable_stoppedPCAF hd hW hWb hWD' hx hA' hK hv'
  have hf := ae_stoppedPCAF_facts hd hWb hWD hx hA
  have hf' := ae_stoppedPCAF_facts hd hWb hWD' hx hA'
  have hτ := isStoppingTime_pathExitTime hW x
  have horth : ∀ s t : ℝ≥0, s ≤ t → ∫ ω, regAbsDeriv (N s ω) * (N t ω - N s ω) ∂euclideanWienerLaw d = 0 := by
    intro s t hst
    have hGset : MeasurableSet[speedTwoFiltration d s] {ω | (s : ℝ≥0∞) < pathExitTime W (startAt x ω)} := by
      have := (hτ.measurableSet_le s).compl
      convert this using 1
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff]
      exact not_le.symm
    have hu : Measurable[speedTwoFiltration d s] fun ω => (A (startAt x ω) s : ℝ) :=
      measurable_startAt_of_adapted (hA.measurable s).coe_nnreal_real
        (fun f g hfg => by rw [hA.adapted s f g hfg]) x
    have hu' : Measurable[speedTwoFiltration d s] fun ω => (A' (startAt x ω) s : ℝ) :=
      measurable_startAt_of_adapted (hA'.measurable s).coe_nnreal_real
        (fun f g hfg => by rw [hA'.adapted s f g hfg]) x
    set H : BrownianPath d → ℝ := {ω | (s : ℝ≥0∞) < pathExitTime W (startAt x ω)}.indicator
      fun ω => regAbsDeriv ((A (startAt x ω) s : ℝ) - A' (startAt x ω) s) with hH
    have hHm : StronglyMeasurable[speedTwoFiltration d s] H := by
      refine Measurable.stronglyMeasurable (Measurable.indicator ?_ hGset)
      exact continuous_regAbsDeriv.measurable.comp (hu.sub hu')
    have hHb : ∀ ω, |H ω| ≤ 1 := fun ω => by
      by_cases hω : (s : ℝ≥0∞) < pathExitTime W (startAt x ω)
      · rw [hH, indicator_of_mem (show ω ∈ _ from hω)]
        exact abs_regAbsDeriv_le _
      · rw [hH, indicator_of_notMem (show ω ∉ _ from hω)]
        simp
    have hZi : Integrable (fun ω => N t ω - N s ω) (euclideanWienerLaw d) :=
      ((hXi t).sub (hXi' t)).sub ((hXi s).sub (hXi' s))
    have hset : ∀ E, MeasurableSet[speedTwoFiltration d s] E →
        ∫ ω in E, (N t ω - N s ω) ∂euclideanWienerLaw d = 0 := by
      intro E hE
      have h1 := setIntegral_stoppedPCAF_sub hd hW hWb hWD hx hA hK hv hst hE
      have h2 := setIntegral_stoppedPCAF_sub hd hW hWb hWD' hx hA' hK hv' hst hE
      rw [hpot] at h2
      have e : (fun ω => N t ω - N s ω) = fun ω => (X t ω - X s ω) - (X' t ω - X' s ω) := by
        funext ω
        simp only [hN]
        ring
      simp only [e]
      have i1 : Integrable (fun ω => X t ω - X s ω) (euclideanWienerLaw d) := (hXi t).sub (hXi s)
      have i2 : Integrable (fun ω => X' t ω - X' s ω) (euclideanWienerLaw d) := (hXi' t).sub (hXi' s)
      rw [integral_sub i1.restrict i2.restrict, h1, h2, sub_self]
    have hmain := integral_mul_eq_zero_of_setIntegral_eq_zero ((speedTwoFiltration d).le s) hZi hHm hHb hset
    rw [← hmain]
    refine integral_congr_ae ?_
    filter_upwards with ω
    by_cases hω : (s : ℝ≥0∞) < pathExitTime W (startAt x ω)
    · have hstop : stopTimeAt (fun ω => pathExitTime W (startAt x ω)) s ω = s := by
        rw [← ENNReal.coe_inj, coe_stopTimeAt, min_eq_right hω.le]
      rw [hH, indicator_of_mem (show ω ∈ _ from hω)]
      simp only [hN, hX, hX', stoppedPCAF, hstop]
    · have hstop : stopTimeAt (fun ω => pathExitTime W (startAt x ω)) t ω =
          stopTimeAt (fun ω => pathExitTime W (startAt x ω)) s ω := by
        rw [stopTimeAt, stopTimeAt, min_eq_left (not_lt.mp hω),
          min_eq_left ((not_lt.mp hω).trans (ENNReal.coe_le_coe.mpr hst))]
      have hzero : N t ω - N s ω = 0 := by
        simp only [hN, hX, hX', stoppedPCAF, hstop]
        ring
      rw [hzero, mul_zero, mul_zero]
  have hzero : ∀ t, N t =ᵐ[euclideanWienerLaw d] 0 := by
    refine ae_eq_zero_of_orthogonal_increments (N := N) (c := c) (fun t => (hXi t).sub (hXi' t))
      (fun t => (hXi t).add (hXi' t)) ?_ ?_ ?_ horth
    · filter_upwards [hf, hf'] with ω h1 h2
      exact h1.2.2.2.1.sub h2.2.2.2.1
    · filter_upwards [hf, hf'] with ω h1 h2 s t hst
      have a1 : X s ω ≤ X t ω := h1.2.2.1 s t hst
      have a2 : X' s ω ≤ X' t ω := h2.2.2.1 s t hst
      simp only [hN, hc]
      rw [abs_le]
      constructor <;> linarith
    · filter_upwards [hf, hf'] with ω h1 h2
      have e1 : X 0 ω = 0 := h1.2.2.2.2
      have e2 : X' 0 ω = 0 := h2.2.2.2.2
      simp only [hN, Pi.zero_apply]
      rw [e1, e2, sub_zero]
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hall : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t ∈ S, N t ω = 0 :=
    (ae_ball_iff hSc).2 fun t _ => hzero t
  filter_upwards [hall, hf, hf']
    with ω hω h1 h2 t ht
  have hNc : Continuous fun t => N t ω := h1.2.2.2.1.sub h2.2.2.2.1
  have hNzero : ∀ t, N t ω = 0 := fun t =>
    congrFun (Continuous.ext_on hSd hNc continuous_const hω) t
  have hstopped : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ pathExitTime W (startAt x ω) → A (startAt x ω) u = A' (startAt x ω) u := by
    intro u hu
    have hstop : stopTimeAt (fun ω => pathExitTime W (startAt x ω)) u ω = u := by
      rw [← ENNReal.coe_inj, coe_stopTimeAt, min_eq_right hu]
    have := hNzero u
    simp only [hN, hX, hX', stoppedPCAF, hstop] at this
    exact NNReal.coe_injective (by linarith)
  exact hstopped t ht

end FixedStart

end Stopped

/-! ### The final statements -/

section Final

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}

/-- The potential `v(y) = ∫_D G_D(y,z) μ(dz)` is bounded on `D` (Paper Lemma 9.9, Proposition 9.9.B). -/
theorem exists_greenPotential_le (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0)
    (h : DecayCondition D μ δ C) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ y ∈ D, greenPotential D μ y ≤ K := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨A, hA, hglobal⟩ := h.globalDecay hd1 hDb hμ
  obtain ⟨R, hR⟩ := hDb.subset_ball (0 : Euc d)
  have hfin : IsFiniteMeasure μ := ⟨by
    calc μ univ ≤ μ (D ∪ Dᶜ) := measure_mono (by simp)
      _ ≤ μ D + μ Dᶜ := measure_union_le _ _
      _ < ⊤ := by
        rw [hμ, add_zero]
        exact measure_lt_top_of_isBounded h hDb⟩
  have hρ : μ (closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (hR.trans ball_subset_closedBall)) hμ
  obtain ⟨b, hb0, hclose⟩ := exists_lintegral_measurePCAF_close hd hρ hA.le h.1 h.2.1 hglobal hD hR
  obtain ⟨k, hk⟩ := (hb0.eventually_lt_const (zero_lt_one' ℝ≥0∞)).exists
  set c : ℝ := regularizedLaplacian d (dyadicScale k) 0 * μ.real univ with hc
  refine ⟨ENNReal.ofReal c * ENNReal.ofReal (R ^ 2 / (2 * d)) + b k, ?_, fun y hy => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, hk.ne_top⟩
  · refine (lintegral_measurePCAF_exit_ge hd hρ hA.le h.1 h.2.1 hglobal hD hR hD subset_rfl hy).trans ?_
    refine ((hclose y hy (fun ω => (pathExitTime D (startAt y ω)).toNNReal) k).2).trans (add_le_add ?_ le_rfl)
    rw [lintegral_pcafApprox_exit hd1 (dyadicScale_ne_zero k) hD hDb subset_rfl y]
    calc ∫⁻ z, ENNReal.ofReal (measureDensity μ (dyadicScale k) z) ∂occupationMeasure D y
        ≤ ∫⁻ _, ENNReal.ofReal c ∂occupationMeasure D y :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (measureDensity_le hd1 (dyadicScale_ne_zero k) z)
      _ = ENNReal.ofReal c * occupationMeasure D y univ := lintegral_const _
      _ ≤ _ := by
          rw [occupationMeasure_univ hD]
          exact mul_le_mul_right (lintegral_pathExitTime_le_of_subset_ball hd1 hR y) _

/-- **Uniqueness of the PCAF** (Paper Lemma 9.3, uniqueness part; Lemma 9.9.D(b); ruling W17): two functionals with the frozen
`IsRevuzPCAF` for a measure with the decay condition are indistinguishable under `P_x`, for every `x ∈ D`. -/
theorem IsRevuzPCAF.ae_eq (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0)
    (h : DecayCondition D μ δ C) {A A' : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (hA' : IsRevuzPCAF D μ A') {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t, A (startAt x ω) t = A' (startAt x ω) t := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K, hK, hv⟩ := exists_greenPotential_le hd hD hDb hμ h
  filter_upwards [IsRevuzPCAF.ae_eq_of_potential_bound hd hD hDb subset_rfl hx hA subset_rfl hA' rfl hK hv,
    hA.pathwise x hx, hA'.pathwise x hx, ae_pathExitTime_ne_top hd1 hDb x] with ω hstopped hp hp' hfin t
  by_cases ht : (t : ℝ≥0∞) ≤ pathExitTime D (startAt x ω)
  · exact hstopped t ht
  · have hle := (not_le.mp ht).le
    have e1 := hp.2.2.2.1 t hle
    have e2 := hp'.2.2.2.1 t hle
    rw [valueUpTo_of_monotone hp.2.1 hfin] at e1
    rw [valueUpTo_of_monotone hp'.2.1 hfin] at e2
    have e3 := hstopped (pathExitTime D (startAt x ω)).toNNReal (by rw [ENNReal.coe_toNNReal hfin])
    rw [ENNReal.coe_inj] at e1 e2
    rw [e1, e2, e3]

/-- Every PCAF is the mollifier limit. -/
theorem IsRevuzPCAF.ae_eq_measurePCAF (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0)
    (h : DecayCondition D μ δ C) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) {x : Euc d}
    (hx : x ∈ D) : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t, A (startAt x ω) t = measurePCAF μ D (startAt x ω) t :=
  hA.ae_eq hd hD hDb hμ h (isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h) hx

/-- Full support is a property of the indistinguishability class of the PCAF. -/
theorem HasFullSupport.of_isRevuzPCAF (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0)
    (h : DecayCondition D μ δ C) {A A' : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (hA' : IsRevuzPCAF D μ A') (hf : HasFullSupport D A) : HasFullSupport D A' := by
  intro x hx
  filter_upwards [hf x hx, hA.ae_eq hd hD hDb hμ h hA' hx] with ω h1 h2 t ht
  rw [← h2 t]
  exact h1 t ht

/-- **For an admissible measure, the constructed functional is a PCAF with full support** (ruling W17, requests Q59; Paper
Proposition 9.9.B, Lemma 9.9.D(c)). -/
theorem IsAdmissible.isRevuzPCAF_measurePCAF (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (h : IsAdmissible D μ) : IsRevuzPCAF D μ (measurePCAF μ D) ∧ HasFullSupport D (measurePCAF μ D) := by
  obtain ⟨hμ, ⟨δ, C, hdecay⟩, A, hA, hf⟩ := h
  have hm := isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ hdecay
  exact ⟨hm, hf.of_isRevuzPCAF hd hD hDb hμ hdecay hA hm⟩

/-- **Characterisation of admissibility**: `μ` is admissible iff it lives on `D`, has the decay condition, and its mollifier limit
has full support. -/
theorem isAdmissible_iff_hasFullSupport_measurePCAF (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    IsAdmissible D μ ↔ μ Dᶜ = 0 ∧ (∃ δ C, DecayCondition D μ δ C) ∧ HasFullSupport D (measurePCAF μ D) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, (h.isRevuzPCAF_measurePCAF hd hD hDb).2⟩
  · rintro ⟨hμ, ⟨δ, C, hdecay⟩, hf⟩
    exact ⟨hμ, ⟨δ, C, hdecay⟩, measurePCAF μ D, isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ hdecay, hf⟩

/-- **Request Q56**: under a PCAF with full support, every nonempty open subset of `D` has positive mass (blueprint W1 Lemma
1.5(iv)). -/
theorem measure_pos_of_hasFullSupport (hd : 2 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (hf : HasFullSupport D A) {O : Set (Euc d)} (hO : IsOpen O) (hOD : O ⊆ D) (hne : O.Nonempty) : 0 < μ O := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨x, hxO⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO x hxO
  have hxB : x ∈ ball x r := mem_ball_self hr
  by_contra hzero
  have hμ0 : μ (ball x r) = 0 := measure_mono_null hball (le_antisymm (not_lt.mp hzero) zero_le)
  have hrev := hA.revuz (ball x r) isOpen_ball (hball.trans hOD) _ (isGreenFunction_ball hd hr) x hxB
  have hRHS : ∫⁻ y in ball x r, ENNReal.ofReal (ballGreen d x r x y) ∂μ = 0 := by
    rw [Measure.restrict_eq_zero.2 hμ0, lintegral_zero_measure]
  rw [hRHS, brownianLIntegral] at hrev
  have hgm : Measurable (gridSup A (ball x r)) := measurable_gridSup hA.measurable isOpen_ball
  have heq : ∀ᵐ ω ∂euclideanWienerLaw d, gridSup A (ball x r) (startAt x ω) =
      valueUpTo (A (startAt x ω)) (pathExitTime (ball x r) (startAt x ω)) := by
    filter_upwards [hA.pathwise x (hOD hxO), ae_pathExitTime_ne_top hd1 (isBounded_ball (x := x) (r := r)) x]
      with ω hω hfin
    rw [gridSup, iSup_dyadic_eq_of_monotone hω.2.1 hω.2.2.1 hfin, valueUpTo_of_monotone hω.2.1 hfin]
  have hzero' : ∫⁻ ω, gridSup A (ball x r) (startAt x ω) ∂euclideanWienerLaw d = 0 := by
    rw [lintegral_congr_ae heq]
    exact hrev
  have hae := (lintegral_eq_zero_iff (hgm.comp (measurable_startAt x))).1 hzero'
  obtain ⟨ω, h1, h2, h3, h4⟩ := (hae.and (heq.and ((hf x (hOD hxO)).and (ae_startAt_zero x)))).exists
  have hcont : Continuous (startAt x ω) := (startAt x ω).continuous
  have hnh : ∀ᶠ t in 𝓝 (0 : ℝ≥0), startAt x ω t ∈ ball x r :=
    hcont.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [h4]; exact hxB))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hnh
  set t : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩ with ht
  have htpos : 0 < t := by
    rw [← NNReal.coe_pos]
    exact half_pos hδ
  have hle : (t : ℝ≥0∞) ≤ pathExitTime (ball x r) (startAt x ω) := by
    rw [le_pathExitTime_iff]
    intro u hu
    refine hδb ?_
    rw [NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero]
    rw [abs_of_nonneg u.coe_nonneg]
    have : (u : ℝ) < t := NNReal.coe_lt_coe.mpr hu
    have ht2 : (t : ℝ) = δ / 2 := rfl
    linarith [half_lt_self hδ]
  have hpos : 0 < A (startAt x ω) t := h3 t htpos
  have hval : (A (startAt x ω) t : ℝ≥0∞) ≤ valueUpTo (A (startAt x ω)) (pathExitTime (ball x r) (startAt x ω)) := by
    rw [valueUpTo]
    refine le_iSup_of_le t ?_
    split_ifs
    exact le_rfl
  rw [← h2, show gridSup A (ball x r) (startAt x ω) = 0 from h1] at hval
  have : A (startAt x ω) t = 0 := by simpa using hval
  exact hpos.ne' this

/-- The potential of `W ⊆ D` is bounded on `W`. -/
theorem exists_greenPotential_le_of_subset (hd : 2 ≤ d) {W : Set (Euc d)} (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) (hWD : W ⊆ D) (h : DecayCondition D μ δ C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ y ∈ W, greenPotential W μ y ≤ K := by
  have hdec : DecayCondition W (μ.restrict W) δ C :=
    ⟨h.1, h.2.1, h.2.2.1, fun z hz r hr0 hr1 =>
      (Measure.restrict_apply_le _ _).trans (h.2.2.2 z (hWD hz) r hr0 hr1)⟩
  have hμW : (μ.restrict W) Wᶜ = 0 := by
    rw [Measure.restrict_apply hW.measurableSet.compl]
    simp
  obtain ⟨K, hK, hv⟩ := exists_greenPotential_le hd hW hWb hμW hdec
  have hpot : ∀ y, greenPotential W (μ.restrict W) y = greenPotential W μ y := fun y => by
    simp only [greenPotential, Measure.restrict_restrict hW.measurableSet, inter_self]
  exact ⟨K, hK, fun y hy => by rw [← hpot]; exact hv y hy⟩

/-- **Locality** (Paper Lemma 9.9.D(a),(b)): if `μ`, `μ'` coincide on an open `W ⊆ D ∩ D'`, then their PCAFs on `D`, `D'` agree up to
the exit from `W`. -/
theorem IsRevuzPCAF.ae_eq_on_exit (hd : 2 ≤ d) {W D' : Set (Euc d)} {μ' : Measure (Euc d)} (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) (hWD : W ⊆ D) (hWD' : W ⊆ D') (h : DecayCondition D μ δ C)
    {A A' : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (hA' : IsRevuzPCAF D' μ' A')
    (hμμ' : μ.restrict W = μ'.restrict W) {x : Euc d} (hx : x ∈ W) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ pathExitTime W (startAt x ω) →
      A (startAt x ω) t = A' (startAt x ω) t := by
  obtain ⟨K, hK, hv⟩ := exists_greenPotential_le_of_subset hd hW hWb hWD h
  exact IsRevuzPCAF.ae_eq_of_potential_bound hd hW hWb hWD hx hA hWD' hA' hμμ' hK hv

/-- A path started in an open set stays in it for a positive time. -/
lemma exists_pos_le_pathExitTime {W : Set (Euc d)} (hW : IsOpen W) {f : BrownianPath d} (h0 : f 0 ∈ W) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) ≤ pathExitTime W f := by
  have hnh : ∀ᶠ t in 𝓝 (0 : ℝ≥0), f t ∈ W := f.continuous.continuousAt.eventually (hW.mem_nhds h0)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hnh
  set t : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩ with ht
  have ht2 : (t : ℝ) = δ / 2 := rfl
  refine ⟨t, NNReal.coe_pos.mp (by rw [ht2]; exact half_pos hδ), le_pathExitTime_iff.2 fun u hu => hδb ?_⟩
  rw [NNReal.dist_eq]
  simp only [NNReal.coe_zero, sub_zero]
  rw [abs_of_nonneg u.coe_nonneg]
  have : (u : ℝ) < t := NNReal.coe_lt_coe.mpr hu
  linarith [half_lt_self hδ]

/-- **Full support passes to a larger domain** (Paper Lemma 9.9.D(c)): if `A` is a PCAF with full support on `D`, and `A₁` is a PCAF
on `D₁ ⊇ D` of a measure coinciding with `μ` on `D`, then `A₁` is positive for positive times, from every `x ∈ D`. -/
theorem IsRevuzPCAF.pos_of_hasFullSupport (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) {D₁ : Set (Euc d)}
    {μ₁ : Measure (Euc d)} (hDD₁ : D ⊆ D₁) (h : DecayCondition D μ δ C) {A A₁ : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : IsRevuzPCAF D μ A) (hf : HasFullSupport D A) (hA₁ : IsRevuzPCAF D₁ μ₁ A₁)
    (hμμ₁ : μ.restrict D = μ₁.restrict D) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, 0 < t → 0 < A₁ (startAt x ω) t := by
  filter_upwards [hA.ae_eq_on_exit hd hD hDb subset_rfl hDD₁ h hA₁ hμμ₁ hx, hf x hx, hA₁.pathwise x (hDD₁ hx),
    ae_startAt_zero x] with ω heq hpos hp h0 t ht
  obtain ⟨s, hs0, hs⟩ := exists_pos_le_pathExitTime hD (f := startAt x ω) (by rw [h0]; exact hx)
  have hmin : 0 < min s t := lt_min hs0 ht
  have hle : ((min s t : ℝ≥0) : ℝ≥0∞) ≤ pathExitTime D (startAt x ω) :=
    (ENNReal.coe_le_coe.mpr (min_le_left s t)).trans hs
  have h1 : 0 < A₁ (startAt x ω) (min s t) := by
    rw [← heq _ hle]
    exact hpos _ hmin
  exact h1.trans_le (hp.2.1 (min_le_right s t))

end Final

end ParameterizedWalk
