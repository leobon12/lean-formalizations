import LBMHigherDim.DMS.Lateral.Uniform
import GMCTilings.Cone.Spherical
import GMCTilings.Cone.Record
import Mathlib

/-!
# The Borel set of regular fields (blueprint L5B, Lemma L5B.20 (a), (b))

`E = regularFieldSet d = {g : ∀ m ≥ 1, (r ↦ g^{(n)}_r(0))_n is uniformly Cauchy on [1/m, m]}` (prototype `Prototype/DMS.lean`).

* `uniformCauchySeqOn_Icc_iff`: for continuous functions on `ℝ`, the uniform Cauchy property on `[a, b]` is a countable condition
  (rational points, clamped into `[a, b]`);
* **`measurableSet_regularFieldSet`**: `E` is Borel (`r ↦ g^{(n)}_r(0)` is continuous for every distribution `g`, host
  `continuous_sphereAvgSeq`; `g ↦ g^{(n)}_r(0)` is measurable, host `measurable_sphereAvgSeq_left`);
* `add_mem_regularFieldSet`, `smul_mem_regularFieldSet`: `E` is a linear subspace;
* `tendsto_of_mem_regularFieldSet`, `tendstoUniformlyOn_of_mem_regularFieldSet`, `continuousOn_sphereAvg_of_mem`,
  `continuous_radialProfile_of_mem`: on `E` the limits exist (they are `sphereAvg g r 0`, no junk value), locally uniformly, and
  the radial profile is continuous;
* `exists_measurable_conePath_of_regular`: a Borel `T_β` equal to `conePath β` on `E` (GMCTilings' `exists_measurable_conePath`);
* `mem_regularFieldSet_ofFun_radial`: a radial distribution `x ↦ R(|x|)` with `R` continuous on `(0, ∞)` and locally integrable
  modulus is in `E` (Lemma L5B.20(b), via `tendstoUniformlyOn_sphereAvgSeq_ofFun_radial`);
* `isSublinear_of_isSublinearPath`: the prototype's `IsSublinearPath` implies GMCTilings' `Cone.IsSublinear` (SA-LBMF SA#07);
* **`radialDist_add_mem_regularFieldSet_aux`** (Lemma L5B.20(b)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set

namespace LBMHigherDim.DMS.Lateral

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem copy_sphereAvgSeq_apply (g : DistRd d) (r : ℝ) (z : Rd d) (n : ℕ) :
    Copy.sphereAvgSeq g r z n = sphereAvgSeq g r z n := rfl

/-- `r ↦ g^{(n)}_r(0)` is continuous for every distribution `g` (host `continuous_sphereAvgSeq`). -/
theorem continuous_sphereAvgSeq_radius (g : DistRd d) (n : ℕ) :
    Continuous fun r : ℝ => Copy.sphereAvgSeq g r 0 n := by
  have h : Continuous fun r : ℝ => ((r, (0 : Rd d)) : ℝ × Rd d) := continuous_id.prodMk continuous_const
  have h2 := (continuous_sphereAvgSeq g n).comp h
  simp only [copy_sphereAvgSeq_apply]
  exact h2

/-- For continuous functions, the uniform Cauchy property on `[a, b]` is a countable condition. -/
theorem uniformCauchySeqOn_Icc_iff {F : ℕ → ℝ → ℝ} (hF : ∀ n, Continuous (F n)) {a b : ℝ} (hab : a ≤ b) :
    UniformCauchySeqOn F atTop (Icc a b) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ n' : ℕ, N ≤ n' → ∀ q : ℚ,
        |F n (max a (min b q)) - F n' (max a (min b q))| ≤ 1 / ((k : ℝ) + 1) := by
  have hcl : ∀ t : ℝ, max a (min b t) ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  rw [Metric.uniformCauchySeqOn_iff]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨N, fun n hn n' hn' q => ?_⟩
    have := hN n hn n' hn' _ (hcl q)
    rw [Real.dist_eq] at this
    exact this.le
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun n hn n' hn' x hx => ?_⟩
    have hc : Continuous fun t : ℝ => max a (min b t) := by fun_prop
    have hcont : Continuous fun t : ℝ => |F n (max a (min b t)) - F n' (max a (min b t))| :=
      (((hF n).comp hc).sub ((hF n').comp hc)).abs
    have hall : ∀ t : ℝ, |F n (max a (min b t)) - F n' (max a (min b t))| ≤ 1 / ((k : ℝ) + 1) := fun t =>
      Rat.denseRange_cast.induction_on
        (p := fun t => |F n (max a (min b t)) - F n' (max a (min b t))| ≤ 1 / ((k : ℝ) + 1)) t
        (isClosed_le hcont continuous_const) fun q => hN n hn n' hn' q
    have hx' : max a (min b x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
    have := hall x
    rw [hx'] at this
    rw [Real.dist_eq]
    exact this.trans_lt hk

theorem one_div_nat_le_self {m : ℕ} (hm : 1 ≤ m) : 1 / (m : ℝ) ≤ m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Lemma L5B.20(a), measurability**: `E` is a Borel set. -/
theorem measurableSet_regularFieldSet : MeasurableSet (regularFieldSet d) := by
  have e : regularFieldSet d = ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), ⋂ n' : ℕ,
      ⋂ (_ : N ≤ n'), ⋂ q : ℚ, {g : DistRd d |
        |Copy.sphereAvgSeq g (max (1 / (m : ℝ)) (min (m : ℝ) q)) 0 n -
          Copy.sphereAvgSeq g (max (1 / (m : ℝ)) (min (m : ℝ) q)) 0 n'| ≤ 1 / ((k : ℝ) + 1)} := by
    ext g
    simp only [regularFieldSet, mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine forall₂_congr fun m hm => ?_
    exact uniformCauchySeqOn_Icc_iff (fun n => continuous_sphereAvgSeq_radius g n) (one_div_nat_le_self hm)
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun n' => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun q => ?_
  exact measurableSet_le (((measurable_sphereAvgSeq_left _ 0 n).sub (measurable_sphereAvgSeq_left _ 0 n')).abs)
    measurable_const

/-- **Lemma L5B.20(a), linearity** (sums). -/
theorem add_mem_regularFieldSet {g g' : DistRd d} (hg : g ∈ regularFieldSet d) (hg' : g' ∈ regularFieldSet d) :
    g + g' ∈ regularFieldSet d := by
  intro m hm
  have h1 := hg m hm
  have h2 := hg' m hm
  rw [Metric.uniformCauchySeqOn_iff] at h1 h2 ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (half_pos hε)
  refine ⟨max N1 N2, fun n hn n' hn' x hx => ?_⟩
  have a1 := hN1 n (le_of_max_le_left hn) n' (le_of_max_le_left hn') x hx
  have a2 := hN2 n (le_of_max_le_right hn) n' (le_of_max_le_right hn') x hx
  simp only [copy_sphereAvgSeq_apply, sphereAvgSeq_add, Real.dist_eq] at a1 a2 ⊢
  calc |sphereAvgSeq g x 0 n + sphereAvgSeq g' x 0 n - (sphereAvgSeq g x 0 n' + sphereAvgSeq g' x 0 n')|
      = |(sphereAvgSeq g x 0 n - sphereAvgSeq g x 0 n') + (sphereAvgSeq g' x 0 n - sphereAvgSeq g' x 0 n')| := by
        ring_nf
    _ ≤ |sphereAvgSeq g x 0 n - sphereAvgSeq g x 0 n'| + |sphereAvgSeq g' x 0 n - sphereAvgSeq g' x 0 n'| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add a1 a2
    _ = ε := add_halves ε

/-- **Lemma L5B.20(a), linearity** (scalar multiples). -/
theorem smul_mem_regularFieldSet {g : DistRd d} (hg : g ∈ regularFieldSet d) (c : ℝ) : c • g ∈ regularFieldSet d := by
  intro m hm
  have h1 := hg m hm
  rw [Metric.uniformCauchySeqOn_iff] at h1 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h1 (ε / (|c| + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun n hn n' hn' x hx => ?_⟩
  have a1 := hN n hn n' hn' x hx
  simp only [copy_sphereAvgSeq_apply, sphereAvgSeq_smul, Real.dist_eq] at a1 ⊢
  rw [← mul_sub, abs_mul]
  have hc : 0 < |c| + 1 := by positivity
  calc |c| * |sphereAvgSeq g x 0 n - sphereAvgSeq g x 0 n'| ≤ (|c| + 1) * |sphereAvgSeq g x 0 n - sphereAvgSeq g x 0 n'| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left a1 hc
    _ = ε := by field_simp

/-- Every `r > 0` lies in the interior of some `[1/m, m]`. -/
theorem exists_nat_mem_Ioo {r : ℝ} (hr : 0 < r) : ∃ m : ℕ, 1 ≤ m ∧ 1 / (m : ℝ) < r ∧ r < m := by
  refine ⟨⌈max r (1 / r)⌉₊ + 1, by omega, ?_, ?_⟩
  · have h1 : 1 / r < (⌈max r (1 / r)⌉₊ + 1 : ℕ) := by
      push_cast
      exact lt_of_le_of_lt ((le_max_right _ _).trans (Nat.le_ceil _)) (lt_add_one _)
    have hpos : (0 : ℝ) < (⌈max r (1 / r)⌉₊ + 1 : ℕ) := by positivity
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hr] at h1
    linarith
  · push_cast
    exact lt_of_le_of_lt ((le_max_left _ _).trans (Nat.le_ceil _)) (lt_add_one _)

/-- **Lemma L5B.20(a), limits**: on `E`, `g^{(n)}_r(0) → sphereAvg g r 0` for every `r > 0`. -/
theorem tendsto_of_mem_regularFieldSet {g : DistRd d} (hg : g ∈ regularFieldSet d) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => Copy.sphereAvgSeq g r 0 n) atTop (𝓝 (sphereAvg g r 0)) := by
  obtain ⟨m, hm, h1, h2⟩ := exists_nat_mem_Ioo hr
  have hc := (hg m hm).cauchySeq (x := r) ⟨h1.le, h2.le⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have e : sphereAvg g r 0 = a := sphereAvg_eq_of_tendsto ha
  rw [e]
  exact ha

/-- On `E`, the convergence is uniform on every `[1/m, m]`. -/
theorem tendstoUniformlyOn_of_mem_regularFieldSet {g : DistRd d} (hg : g ∈ regularFieldSet d) {m : ℕ} (hm : 1 ≤ m) :
    TendstoUniformlyOn (fun n r => Copy.sphereAvgSeq g r 0 n) (fun r => sphereAvg g r 0) atTop
      (Icc (1 / (m : ℝ)) m) :=
  (hg m hm).tendstoUniformlyOn_of_tendsto fun r hr =>
    tendsto_of_mem_regularFieldSet hg (lt_of_lt_of_le (by positivity) hr.1)

/-- **Lemma L5B.20(a), continuity**: on `E`, `r ↦ g_r(0)` is continuous on `(0, ∞)`. -/
theorem continuousOn_sphereAvg_of_mem {g : DistRd d} (hg : g ∈ regularFieldSet d) :
    ContinuousOn (fun r => sphereAvg g r 0) (Ioi 0) := by
  intro r hr
  obtain ⟨m, hm, h1, h2⟩ := exists_nat_mem_Ioo (mem_Ioi.1 hr)
  have hcont : ContinuousOn (fun r => sphereAvg g r 0) (Icc (1 / (m : ℝ)) m) :=
    (tendstoUniformlyOn_of_mem_regularFieldSet hg hm).continuousOn
      (Frequently.of_forall fun n => (continuous_sphereAvgSeq_radius g n).continuousOn)
  exact (hcont.continuousAt (Icc_mem_nhds h1 h2)).continuousWithinAt

/-- On `E`, the radial profile `t ↦ g_{e^{−t}}(0)` is continuous. -/
theorem continuous_radialProfile_of_mem {g : DistRd d} (hg : g ∈ regularFieldSet d) :
    Continuous (radialProfile g) := by
  show Continuous fun t => sphereAvg g (Real.exp (-t)) 0
  exact (continuousOn_sphereAvg_of_mem hg).comp_continuous (by fun_prop) fun t => Real.exp_pos _

/-- A Borel map `T_β` equal to `conePath β` on `E` (GMCTilings' `exists_measurable_conePath`). -/
theorem exists_measurable_conePath_of_regular (β : ℝ) :
    ∃ T : DistRd d → C(ℝ, ℝ), Measurable T ∧ ∀ g ∈ regularFieldSet d, T g = conePath β g := by
  obtain ⟨T, hT, hTe⟩ := Cone.exists_measurable_conePath (d := d) β
  exact ⟨T, hT, fun g hg => hTe g (continuous_radialProfile_of_mem hg)⟩

/-- A uniformly convergent family is in `E`. -/
theorem mem_regularFieldSet_of_tendstoUniformlyOn {g : DistRd d} {R : ℝ → ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → TendstoUniformlyOn (fun n r => sphereAvgSeq g r 0 n) R atTop (Icc (1 / (m : ℝ)) m)) :
    g ∈ regularFieldSet d := fun m hm => (h m hm).uniformCauchySeqOn

/-- **Lemma L5B.20(b), radial part**: a radial distribution `x ↦ R(|x|)`, `R` continuous on `(0, ∞)`, `x ↦ R(|x|)` locally
integrable, lies in `E`. -/
theorem mem_regularFieldSet_ofFun_radial (hd : 1 ≤ d) {R : ℝ → ℝ} (hc : ContinuousOn R (Ioi 0))
    (hL : LocallyIntegrable (fun x : Rd d => R ‖x‖) volume) :
    (Distribution.ofFun ⊤ (fun x : Rd d => R ‖x‖) volume ⊤ : DistRd d) ∈ regularFieldSet d :=
  mem_regularFieldSet_of_tendstoUniformlyOn fun m _ =>
    tendstoUniformlyOn_sphereAvgSeq_ofFun_radial hd hc hL (by positivity)

/-- (SA-LBMF SA#07) The prototype's `IsSublinearPath` implies GMCTilings' `Cone.IsSublinear`. -/
theorem isSublinear_of_isSublinearPath {ω : C(ℝ, ℝ)} (hω : IsSublinearPath ω) : Cone.IsSublinear ω := by
  rw [Cone.isSublinear_iff_tendsto, cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have h := hω.2.neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with t ht
    rw [abs_of_neg ht, div_neg]
  · refine hω.1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [abs_of_pos ht]

/-- **Lemma L5B.20(b)**: `𝖵^β[ω] + g ∈ E` for `ω` sublinear and `g ∈ E`, and its sphere averages add. -/
theorem radialDist_add_mem_regularFieldSet_aux (hd : 1 ≤ d) (β : ℝ) {ω : C(ℝ, ℝ)} (hω : Cone.IsSublinear ω)
    {g : DistRd d} (hg : g ∈ regularFieldSet d) :
    Copy.radialDist β ω + g ∈ regularFieldSet d ∧ ∀ r : ℝ, 0 < r →
      sphereAvg (Copy.radialDist β ω + g) r 0 = ω (-Real.log r) - β * Real.log r + sphereAvg g r 0 := by
  have hc := Cone.continuousOn_radialValue β ω
  have hL := Cone.locallyIntegrable_radialFun hd β hω
  have hV : (Copy.radialDist β ω : DistRd d) ∈ regularFieldSet d := mem_regularFieldSet_ofFun_radial hd hc hL
  refine ⟨add_mem_regularFieldSet hV hg, fun r hr => ?_⟩
  have h1 : Tendsto (sphereAvgSeq (Copy.radialDist β ω : DistRd d) r 0) atTop (𝓝 (Cone.radialValue β ω r)) :=
    Cone.tendsto_sphereAvgSeq_ofFun_radial hd hc hL hr
  have h2 : Tendsto (sphereAvgSeq g r 0) atTop (𝓝 (sphereAvg g r 0)) := tendsto_of_mem_regularFieldSet hg hr
  rw [sphereAvg_add_of_tendsto h1 h2, sphereAvg_eq_of_tendsto h1]
  rfl

end LBMHigherDim.DMS.Lateral
