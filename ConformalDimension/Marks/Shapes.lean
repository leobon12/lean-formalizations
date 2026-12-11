import ConformalDimension.Marks.Chain
import ConformalDimension.Hull.All
import ConformalDimension.Inputs.MetricTails
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Shape functionals of internal metrics (packet PB7)

Countable formulas for the quantities the marks are built from, for a function `I : ℝ^d → ℝ^d → [0, ∞]` (meant to be
an internal metric `D(·, ·; V)` on an open set `V`):

* `sphInf I c r₁ r₂`: infimum of `I(u, v)` over pairs of points of the spheres `∂B(c, r₁)`, `∂B(c, r₂)`, taken over the
  normalized dense sequence of `ℝ^d` (`sphPt`); for `I` continuous at the points of the spheres it is the infimum over
  the spheres (`sphInf_le`, `le_sphInf`).
* `aroundRaw I c r₁ r₂`: supremum over a fixed countable dense family of crossings `Q, P` of the annulus
  `Ā(c; r₁, r₂)` (`crossDense`) of the infimum over rational times of `I(Q s, P t)`; for an internal metric of a length
  metric on an open `V ⊇ Ā` every two crossings come `I`-close to within `aroundRaw` (`exists_le_aroundRaw`), and
  `aroundRaw ≤ aroundDist` (HigherDimLQGMetric's around distance; `aroundRaw_le_aroundDist`).
* Crossing extraction with times (`exists_crossing_times`) and the crossing lower bound
  `sphInf (D(·,·;V)) c r₁ r₂ ≤ D(p, q)` for `|p − c| ≤ r₁ < r₂ ≤ |q − c|` (`sphInf_le_apply`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace ConformalDimension.Marks

open HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Dense points of the unit sphere -/

/-- The normalized dense sequence: `x_i / ‖x_i‖` (`x_i = denseSeq (ℝ^d) i`). -/
def sphPt (i : ℕ) : Rd d := ‖TopologicalSpace.denseSeq (Rd d) i‖⁻¹ • TopologicalSpace.denseSeq (Rd d) i

theorem norm_sphPt {i : ℕ} (hi : TopologicalSpace.denseSeq (Rd d) i ≠ 0) : ‖sphPt (d := d) i‖ = 1 := by
  rw [sphPt, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hi)]

/-- Every unit vector is approximated by normalized dense points. -/
theorem exists_sphPt_near {u : Rd d} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, TopologicalSpace.denseSeq (Rd d) i ≠ 0 ∧ ‖sphPt i - u‖ < ε := by
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt u
    (show 0 < min (ε / 2) 1 from lt_min (by positivity) one_pos)
  set x := TopologicalSpace.denseSeq (Rd d) i with hx
  rw [dist_comm, dist_eq_norm] at hi
  have hxu : ‖x - u‖ < min (ε / 2) 1 := hi
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, hu] at hxu
    exact absurd (hxu.trans_le (min_le_right _ _)) (lt_irrefl 1)
  refine ⟨i, hx0, ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h1 : ‖sphPt i - x‖ = |1 - ‖x‖| := by
    rw [sphPt, ← hx, show ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    rw [show (‖x‖⁻¹ - 1) = (1 - ‖x‖) / ‖x‖ by field_simp, abs_div, abs_of_pos hnx,
      div_mul_cancel₀ _ hnx.ne']
  have h2 : |1 - ‖x‖| ≤ ‖x - u‖ := by
    rw [← hu]; exact (abs_norm_sub_norm_le u x).trans_eq (norm_sub_rev u x)
  calc ‖sphPt i - u‖ ≤ ‖sphPt i - x‖ + ‖x - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x - u‖ + ‖x - u‖ := by rw [h1]; exact add_le_add h2 le_rfl
    _ < ε / 2 + ε / 2 := by have := hxu.trans_le (min_le_left _ _); linarith
    _ = ε := add_halves ε

/-- Points of the sphere `∂B(c, r)` are limits of `c + r • sphPt i`. -/
theorem mem_closure_sphPts {c u : Rd d} {r : ℝ} (hr : 0 < r) (hu : ‖u - c‖ = r) :
    u ∈ closure {x | ∃ i, TopologicalSpace.denseSeq (Rd d) i ≠ 0 ∧ x = c + r • sphPt i} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hu1 : ‖r⁻¹ • (u - c)‖ = 1 := by rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, hu,
    inv_mul_cancel₀ hr.ne']
  obtain ⟨i, hi, hiu⟩ := exists_sphPt_near hu1 (show 0 < ε / r by positivity)
  refine ⟨c + r • sphPt i, ⟨i, hi, rfl⟩, ?_⟩
  have e : u - (c + r • sphPt i) = r • (r⁻¹ • (u - c) - sphPt i) := by
    rw [smul_sub, smul_inv_smul₀ hr.ne']; abel
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_sub_rev]
  calc r * ‖sphPt i - r⁻¹ • (u - c)‖ < r * (ε / r) := mul_lt_mul_of_pos_left hiu hr
    _ = ε := mul_div_cancel₀ ε hr.ne'

/-! ### Infimum over pairs of sphere points -/

/-- `inf {I(u, v) : u ∈ ∂B(c, r₁), v ∈ ∂B(c, r₂)}` over the normalized dense sequence. -/
def sphInf (I : Rd d → Rd d → ℝ≥0∞) (c : Rd d) (r₁ r₂ : ℝ) : ℝ≥0∞ :=
  ⨅ (i : ℕ) (_ : TopologicalSpace.denseSeq (Rd d) i ≠ 0) (j : ℕ)
    (_ : TopologicalSpace.denseSeq (Rd d) j ≠ 0), I (c + r₁ • sphPt i) (c + r₂ • sphPt j)

theorem sphInf_le_apply' (I : Rd d → Rd d → ℝ≥0∞) (c : Rd d) (r₁ r₂ : ℝ) {i j : ℕ}
    (hi : TopologicalSpace.denseSeq (Rd d) i ≠ 0) (hj : TopologicalSpace.denseSeq (Rd d) j ≠ 0) :
    sphInf I c r₁ r₂ ≤ I (c + r₁ • sphPt i) (c + r₂ • sphPt j) :=
  iInf₂_le_of_le i hi (iInf₂_le j hj)

/-- `sphInf` is below `I(u, v)` for sphere points `u, v` at which `I` is continuous. -/
theorem sphInf_le {I : Rd d → Rd d → ℝ≥0∞} {c u v : Rd d} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hu : ‖u - c‖ = r₁) (hv : ‖v - c‖ = r₂)
    (hI : ContinuousAt (fun p : Rd d × Rd d => I p.1 p.2) (u, v)) : sphInf I c r₁ r₂ ≤ I u v := by
  set S₁ := {x | ∃ i, TopologicalSpace.denseSeq (Rd d) i ≠ 0 ∧ x = c + r₁ • sphPt i}
  set S₂ := {x | ∃ i, TopologicalSpace.denseSeq (Rd d) i ≠ 0 ∧ x = c + r₂ • sphPt i}
  have hcl : (u, v) ∈ closure (S₁ ×ˢ S₂) := by
    rw [closure_prod_eq]; exact ⟨mem_closure_sphPts hr₁ hu, mem_closure_sphPts hr₂ hv⟩
  have hne : (𝓝[S₁ ×ˢ S₂] (u, v)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have ht : Tendsto (fun p : Rd d × Rd d => I p.1 p.2) (𝓝[S₁ ×ˢ S₂] (u, v)) (𝓝 (I u v)) :=
    hI.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨⟨i, hi, hpi⟩, ⟨j, hj, hpj⟩⟩ := hp
  rw [hpi, hpj]
  exact sphInf_le_apply' I c r₁ r₂ hi hj

/-- `sphInf` is above any lower bound of `I` on pairs of sphere points (`r₁, r₂ ≥ 0`). -/
theorem le_sphInf {I : Rd d → Rd d → ℝ≥0∞} {c : Rd d} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {b : ℝ≥0∞}
    (h : ∀ u v, ‖u - c‖ = r₁ → ‖v - c‖ = r₂ → b ≤ I u v) : b ≤ sphInf I c r₁ r₂ := by
  refine le_iInf₂ fun _ hi => le_iInf₂ fun _ hj => h _ _ ?_ ?_
  · rw [add_sub_cancel_left, norm_smul, norm_sphPt hi, Real.norm_eq_abs, abs_of_nonneg hr₁, mul_one]
  · rw [add_sub_cancel_left, norm_smul, norm_sphPt hj, Real.norm_eq_abs, abs_of_nonneg hr₂, mul_one]

theorem sphInf_mono {I J : Rd d → Rd d → ℝ≥0∞} (h : ∀ u v, I u v ≤ J u v) (c : Rd d) (r₁ r₂ : ℝ) :
    sphInf I c r₁ r₂ ≤ sphInf J c r₁ r₂ :=
  iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => h _ _

theorem mul_sphInf {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) (I : Rd d → Rd d → ℝ≥0∞) (c : Rd d) (r₁ r₂ : ℝ) :
    a * sphInf I c r₁ r₂ = sphInf (fun u v => a * I u v) c r₁ r₂ := by
  simp only [sphInf, ENNReal.mul_iInf_of_ne ha0 ha]

theorem sphInf_le_mul {I J : Rd d → Rd d → ℝ≥0∞} {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤)
    (h : ∀ u v, I u v ≤ a * J u v) (c : Rd d) (r₁ r₂ : ℝ) :
    sphInf I c r₁ r₂ ≤ a * sphInf J c r₁ r₂ := by
  rw [mul_sphInf ha0 ha]; exact sphInf_mono h c r₁ r₂


/-! ### Extraction of a crossing segment -/

/-- A curve from `{|x − c| ≤ r₁}` to `{|x − c| ≥ r₂}` contains a crossing segment `[t₁, t₂]`: it starts on
`∂B(c, r₁)`, ends on `∂B(c, r₂)`, and stays in the open annulus in between. -/
theorem exists_crossing_times {π : ℝ → Rd d} {α β : ℝ} (hαβ : α ≤ β) (hπ : ContinuousOn π (Icc α β))
    {c : Rd d} {r₁ r₂ : ℝ} (h12 : r₁ < r₂) (h0 : ‖π α - c‖ ≤ r₁) (h1 : r₂ ≤ ‖π β - c‖) :
    ∃ t₁ t₂, α ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ β ∧ ‖π t₁ - c‖ = r₁ ∧ ‖π t₂ - c‖ = r₂ ∧
      ∀ t ∈ Ioo t₁ t₂, r₁ < ‖π t - c‖ ∧ ‖π t - c‖ < r₂ := by
  set f : ℝ → ℝ := fun t => ‖π t - c‖ with hf_def
  have hf : ContinuousOn f (Icc α β) := (hπ.sub continuousOn_const).norm
  obtain ⟨t₂, ht₂, hft₂, hbef⟩ := exists_first_hit (P := f) hf (isClosed_Ici (a := r₂))
    ⟨β, ⟨hαβ, le_rfl⟩, h1⟩
  have ht₂pos : α < t₂ := by
    rcases ht₂.1.eq_or_lt with h | h
    · rw [← h] at hft₂
      exact False.elim (not_lt_of_ge h0 (h12.trans_le hft₂))
    · exact h
  have hft₂eq : f t₂ = r₂ := by
    refine le_antisymm ?_ hft₂
    have hne : (𝓝[Ico α t₂] t₂).NeBot := right_nhdsWithin_Ico_neBot ht₂pos
    have hcw : ContinuousWithinAt f (Ico α t₂) t₂ :=
      (hf t₂ ht₂).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht₂.2))
    exact le_of_tendsto hcw (eventually_nhdsWithin_of_forall fun t ht =>
      (not_le.1 fun h => hbef t ht h).le)
  set S : Set ℝ := Icc α t₂ ∩ f ⁻¹' Iic r₁ with hS_def
  have hSc : IsClosed S :=
    (hf.mono (Icc_subset_Icc le_rfl ht₂.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨α, ⟨le_rfl, ht₂pos.le⟩, h0⟩
  have hSb : BddAbove S := ⟨t₂, fun t ht => ht.1.2⟩
  set t₁ := sSup S with ht₁_def
  have ht₁S : t₁ ∈ S := hSc.csSup_mem hSne hSb
  have hft₁ : f t₁ ≤ r₁ := ht₁S.2
  have hafter : ∀ t ∈ Ioc t₁ t₂, r₁ < f t := fun t ht => by
    by_contra hc
    exact absurd (le_csSup hSb ⟨⟨ht₁S.1.1.trans ht.1.le, ht.2⟩, mem_Iic.2 (not_lt.1 hc)⟩)
      (not_le.2 ht.1)
  have ht₁₂ : t₁ < t₂ := by
    rcases ht₁S.1.2.eq_or_lt with h | h
    · rw [h, hft₂eq] at hft₁
      linarith only [hft₁, h12]
    · exact h
  have hft₁eq : f t₁ = r₁ := by
    refine le_antisymm hft₁ ?_
    have hne : (𝓝[Ioc t₁ t₂] t₁).NeBot := left_nhdsWithin_Ioc_neBot ht₁₂
    have hcw : ContinuousWithinAt f (Ioc t₁ t₂) t₁ :=
      (hf t₁ ⟨ht₁S.1.1, ht₁S.1.2.trans ht₂.2⟩).mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁S.1.1 ht₂.2))
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun t ht => (hafter t ht).le)
  refine ⟨t₁, t₂, ht₁S.1.1, ht₁₂, ht₂.2, hft₁eq, hft₂eq, fun t ht => ⟨hafter t ⟨ht.1, ht.2.le⟩, ?_⟩⟩
  exact not_le.1 (hbef t ⟨ht₁S.1.1.trans ht.1.le, ht.2⟩)

/-! ### The crossing lower bound -/

/-- **Crossing lower bound.** For a length metric `D`, an open `V` containing the closed annulus
`{r₁ ≤ |x − c| ≤ r₂}` (`0 < r₁ < r₂`) and points `|p − c| ≤ r₁`, `r₂ ≤ |q − c|`:
`sphInf (D(·,·;V)) c r₁ r₂ ≤ D(p, q)`. -/
theorem sphInf_le_apply {D : ContMetric d} (hL : D.IsLength) {V : Set (Rd d)} (hV : IsOpen V) {c : Rd d}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hAV : annCl c r₁ r₂ ⊆ V) {p q : Rd d}
    (hp : ‖p - c‖ ≤ r₁) (hq : r₂ ≤ ‖q - c‖) :
    sphInf (D.internal V) c r₁ r₂ ≤ ENNReal.ofReal (D.1 (p, q)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨γ, hγ⟩ := hL (D.pt p) (D.pt q) ε (by exact_mod_cast hε)
  set π : ℝ → Rd d := fun t => D.unpt (γ.extend t) with hπ_def
  have hπc : Continuous π := D.continuous_unpt.comp γ.continuous_extend
  have hπ0 : π 0 = p := by simp [π]
  have hπ1 : π 1 = q := by simp [π]
  obtain ⟨t₁, t₂, ht₁, ht12, ht₂, hft₁, hft₂, hmid⟩ := exists_crossing_times zero_le_one hπc.continuousOn h12
    (by rw [hπ0]; exact hp) (by rw [hπ1]; exact hq)
  have hmaps : MapsTo π (Icc t₁ t₂) V := by
    intro t ht
    refine hAV ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hft₁]
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', hft₂]; exact h12.le
      · exact (hmid t ⟨h, h'⟩).1.le
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', hft₂]
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hft₁]; exact h12.le
      · exact (hmid t ⟨h, h'⟩).2.le
  have hV12 : (π t₁, π t₂) ∈ V ×ˢ V := ⟨hmaps ⟨le_rfl, ht12.le⟩, hmaps ⟨ht12.le, le_rfl⟩⟩
  have hcont : ContinuousAt (fun x : Rd d × Rd d => D.internal V x.1 x.2) (π t₁, π t₂) :=
    (D.continuousOn_internal hL hV).continuousAt ((hV.prod hV).mem_nhds hV12)
  have hpq : edist (D.pt p) (D.pt q) = ENNReal.ofReal (D.1 (p, q)) := D.edist_pt p q
  calc sphInf (D.internal V) c r₁ r₂ ≤ D.internal V (π t₁) (π t₂) :=
        sphInf_le hr₁ (hr₁.trans h12) hft₁ hft₂ hcont
    _ ≤ D.len π t₁ t₂ := D.internal_le_len ht12.le hπc.continuousOn hmaps
    _ ≤ D.len π 0 1 := D.len_mono π (by linarith) (by linarith)
    _ = pathLength γ := by
        rw [ContMetric.len_def]; rfl
    _ ≤ ENNReal.ofReal (D.1 (p, q)) + (ε : ℝ≥0∞) := by
        rw [← hpq, ← ENNReal.ofReal_coe_nnreal]; exact hγ

/-! ### Crossings and the countable around functional -/

/-- Crossings of the closed annulus `{r₁ ≤ |x − c| ≤ r₂}` as continuous maps on `[0, 1]`: from `∂B(c, r₁)` to
`∂B(c, r₂)` through the open annulus. -/
def CrossPath (c : Rd d) (r₁ r₂ : ℝ) : Set C(unitInterval, Rd d) :=
  {Q | ‖Q 0 - c‖ = r₁ ∧ ‖Q 1 - c‖ = r₂ ∧
    ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → r₁ < ‖Q t - c‖ ∧ ‖Q t - c‖ < r₂}

/-- A fixed countable dense subset of the crossings. -/
def crossDense (c : Rd d) (r₁ r₂ : ℝ) : Set (CrossPath c r₁ r₂) :=
  (TopologicalSpace.exists_countable_dense (CrossPath c r₁ r₂)).choose

theorem countable_crossDense (c : Rd d) (r₁ r₂ : ℝ) : (crossDense c r₁ r₂).Countable :=
  (TopologicalSpace.exists_countable_dense (CrossPath c r₁ r₂)).choose_spec.1

theorem dense_crossDense (c : Rd d) (r₁ r₂ : ℝ) : Dense (crossDense c r₁ r₂) :=
  (TopologicalSpace.exists_countable_dense (CrossPath c r₁ r₂)).choose_spec.2

instance (c : Rd d) (r₁ r₂ : ℝ) : Countable (crossDense c r₁ r₂) :=
  (countable_crossDense c r₁ r₂).to_subtype

/-- The point of `[0, 1]` given by a rational in `(0, 1)`. -/
def qPt (s : ℚ) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1) : unitInterval := ⟨s, Ioo_subset_Icc_self hs⟩

/-- **The around functional**: supremum over pairs of crossings of the dense family of the infimum over rational times
of `I(Q s, P t)`. -/
def aroundRaw (I : Rd d → Rd d → ℝ≥0∞) (c : Rd d) (r₁ r₂ : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : crossDense c r₁ r₂) (P : crossDense c r₁ r₂), ⨅ (s : ℚ) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1) (t : ℚ)
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1), I (Q.1.1 (qPt s hs)) (P.1.1 (qPt t ht))

theorem aroundRaw_mono {I J : Rd d → Rd d → ℝ≥0∞} (h : ∀ u v, I u v ≤ J u v) (c : Rd d) (r₁ r₂ : ℝ) :
    aroundRaw I c r₁ r₂ ≤ aroundRaw J c r₁ r₂ :=
  iSup₂_mono fun _ _ => iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => h _ _

theorem aroundRaw_le_mul {I J : Rd d → Rd d → ℝ≥0∞} {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤)
    (h : ∀ u v, I u v ≤ a * J u v) (c : Rd d) (r₁ r₂ : ℝ) :
    aroundRaw I c r₁ r₂ ≤ a * aroundRaw J c r₁ r₂ := by
  refine (aroundRaw_mono h c r₁ r₂).trans_eq ?_
  simp only [aroundRaw, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne ha0 ha]

/-- Points on a crossing lie in the closed annulus. -/
theorem CrossPath.mem_annCl {c : Rd d} {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) {Q : C(unitInterval, Rd d)}
    (hQ : Q ∈ CrossPath c r₁ r₂) (t : unitInterval) : Q t ∈ annCl c r₁ r₂ := by
  rcases eq_or_lt_of_le t.2.1 with h | h
  · have ht : t = 0 := Subtype.ext h.symm
    rw [ht, annCl]; exact ⟨hQ.1.ge, hQ.1.le.trans h12⟩
  rcases eq_or_lt_of_le t.2.2 with h' | h'
  · have ht : t = 1 := Subtype.ext h'
    rw [ht, annCl]; exact ⟨h12.trans hQ.2.1.ge, hQ.2.1.le⟩
  exact ⟨(hQ.2.2 t h h').1.le, (hQ.2.2 t h h').2.le⟩

/-- **Connection lemma.** For a length metric `D` and an open `V` containing the closed annulus, every two crossings
`Q, P` have points `Q s, P t` with `D(Q s, P t; V) ≤ aroundRaw (D(·,·;V)) c r₁ r₂`. -/
theorem exists_le_aroundRaw {D : ContMetric d} (hL : D.IsLength) {V : Set (Rd d)} (hV : IsOpen V)
    {c : Rd d} {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) (hAV : annCl c r₁ r₂ ⊆ V) {Q P : C(unitInterval, Rd d)}
    (hQ : Q ∈ CrossPath c r₁ r₂) (hP : P ∈ CrossPath c r₁ r₂) :
    ∃ s t : unitInterval, D.internal V (Q s) (P t) ≤ aroundRaw (D.internal V) c r₁ r₂ := by
  set A := aroundRaw (D.internal V) c r₁ r₂ with hA
  by_cases htop : A = ⊤
  · exact ⟨0, 0, by rw [htop]; exact le_top⟩
  -- approximating sequences from the dense family
  have hcl : ∀ R : CrossPath c r₁ r₂, ∀ n : ℕ, ∃ R' ∈ crossDense c r₁ r₂,
      dist (R'.1 : C(unitInterval, Rd d)) R.1 < 1 / (n + 1) := fun R n => by
    obtain ⟨R', hR', hd⟩ := Metric.mem_closure_iff.1 ((dense_crossDense c r₁ r₂).closure_eq ▸ mem_univ R)
      (1 / (n + 1)) (by positivity)
    exact ⟨R', hR', by rw [dist_comm]; exact hd⟩
  choose Qs hQs hQd using hcl ⟨Q, hQ⟩
  choose Ps hPs hPd using hcl ⟨P, hP⟩
  -- near-optimal rational times
  have htimes : ∀ n : ℕ, ∃ s t : unitInterval,
      D.internal V ((Qs n).1 s) ((Ps n).1 t) < A + 1 / (n + 1) := by
    intro n
    have hle : (⨅ (s : ℚ) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1) (t : ℚ) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1),
        D.internal V ((Qs n).1 (qPt s hs)) ((Ps n).1 (qPt t ht))) ≤ A :=
      le_iSup₂_of_le (f := fun (Q' P' : crossDense c r₁ r₂) => ⨅ (s : ℚ) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1)
        (t : ℚ) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1), D.internal V (Q'.1.1 (qPt s hs)) (P'.1.1 (qPt t ht)))
        ⟨Qs n, hQs n⟩ ⟨Ps n, hPs n⟩ le_rfl
    have hlt : A < A + 1 / (n + 1) := ENNReal.lt_add_right htop (by simp)
    obtain ⟨s, hs, t, ht, hst⟩ : ∃ (s : ℚ) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1) (t : ℚ) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1),
        D.internal V ((Qs n).1 (qPt s hs)) ((Ps n).1 (qPt t ht)) < A + 1 / (n + 1) := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      exact absurd (hle.trans_lt hlt) (not_lt.2 (le_iInf₂ fun s hs => le_iInf₂ fun t ht => hcon s hs t ht))
    exact ⟨qPt s hs, qPt t ht, hst⟩
  choose sn tn hstn using htimes
  -- a convergent subsequence of times
  obtain ⟨st, -, φ, hφ, hlim⟩ := (isCompact_univ : IsCompact (univ : Set (unitInterval × unitInterval))).tendsto_subseq
    (x := fun n => (sn n, tn n)) (fun n => mem_univ _)
  have hQconv : Tendsto (fun n => (Qs (φ n)).1 (sn (φ n))) atTop (𝓝 (Q st.1)) := by
    have h1 : Tendsto (fun n => Q (sn (φ n))) atTop (𝓝 (Q st.1)) :=
      (Q.continuous.tendsto st.1).comp ((continuous_fst.tendsto st).comp hlim)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n =>
      dist_triangle _ (Q (sn (φ n))) _) ?_)
    have h2 : Tendsto (fun n => dist ((Qs (φ n)).1 (sn (φ n))) (Q (sn (φ n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (ContinuousMap.dist_apply_le_dist _).trans
        (hQd (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
    simpa using h2.add (tendsto_iff_dist_tendsto_zero.1 h1)
  have hPconv : Tendsto (fun n => (Ps (φ n)).1 (tn (φ n))) atTop (𝓝 (P st.2)) := by
    have h1 : Tendsto (fun n => P (tn (φ n))) atTop (𝓝 (P st.2)) :=
      (P.continuous.tendsto st.2).comp ((continuous_snd.tendsto st).comp hlim)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n =>
      dist_triangle _ (P (tn (φ n))) _) ?_)
    have h2 : Tendsto (fun n => dist ((Ps (φ n)).1 (tn (φ n))) (P (tn (φ n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (ContinuousMap.dist_apply_le_dist _).trans
        (hPd (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
    simpa using h2.add (tendsto_iff_dist_tendsto_zero.1 h1)
  have hmem : (Q st.1, P st.2) ∈ V ×ˢ V := ⟨hAV (CrossPath.mem_annCl h12 hQ _), hAV (CrossPath.mem_annCl h12 hP _)⟩
  have hcont : ContinuousAt (fun x : Rd d × Rd d => D.internal V x.1 x.2) (Q st.1, P st.2) :=
    (D.continuousOn_internal hL hV).continuousAt ((hV.prod hV).mem_nhds hmem)
  have hconv : Tendsto (fun n => D.internal V ((Qs (φ n)).1 (sn (φ n))) ((Ps (φ n)).1 (tn (φ n)))) atTop
      (𝓝 (D.internal V (Q st.1) (P st.2))) := hcont.tendsto.comp (hQconv.prodMk_nhds hPconv)
  have hbound : Tendsto (fun n : ℕ => A + 1 / ((φ n : ℝ≥0∞) + 1)) atTop (𝓝 A) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp [Function.comp, Nat.cast_add]
    simpa using tendsto_const_nhds.add (this.comp hφ.tendsto_atTop)
  exact ⟨st.1, st.2, le_of_tendsto_of_tendsto' hconv hbound fun n => (hstn (φ n)).le⟩

/-! ### Comparison with the quantities of `MetricTails` -/

theorem acrossDist_le_sphInf (D : ContMetric d) (V : Set (Rd d)) (c : Rd d) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) : acrossDist D c r₁ r₂ ≤ sphInf (D.internal V) c r₁ r₂ := by
  refine le_sphInf hr₁ hr₂ fun u v hu hv => ?_
  refine (iInf₂_le u (by rw [mem_sphere, dist_eq_norm, hu])).trans ((iInf₂_le v
    (by rw [mem_sphere, dist_eq_norm, hv])).trans ?_)
  exact D.ofReal_le_internal V u v

/-- For a length metric and an open `V` containing both spheres, `sphInf` is below the internal set distance. -/
theorem sphInf_le_setDistIn {D : ContMetric d} (hL : D.IsLength) {V : Set (Rd d)} (hV : IsOpen V) {c : Rd d}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : sphere c r₁ ⊆ V) (h₂ : sphere c r₂ ⊆ V) :
    sphInf (D.internal V) c r₁ r₂ ≤ setDistIn D V (sphere c r₁) (sphere c r₂) := by
  refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
  have hu' : ‖u - c‖ = r₁ := by rw [← dist_eq_norm]; exact hu
  have hv' : ‖v - c‖ = r₂ := by rw [← dist_eq_norm]; exact hv
  have hmem : (u, v) ∈ V ×ˢ V := ⟨h₁ hu, h₂ hv⟩
  exact sphInf_le hr₁ hr₂ hu' hv'
    ((D.continuousOn_internal hL hV).continuousAt ((hV.prod hV).mem_nhds hmem))

/-- The extension of a crossing in `C([0,1], ℝ^d)` to `ℝ` is an `IsShellCrossing`. -/
theorem CrossPath.isShellCrossing {c : Rd d} {r₁ r₂ : ℝ} {Q : C(unitInterval, Rd d)}
    (hQ : Q ∈ CrossPath c r₁ r₂) :
    IsShellCrossing c r₁ r₂ (fun s => Q (Set.projIcc 0 1 zero_le_one s)) := by
  refine ⟨(Q.continuous.comp continuous_projIcc).continuousOn, ?_, ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, Set.projIcc_left]; exact hQ.1
  · rw [mem_sphere, dist_eq_norm, Set.projIcc_right]; exact hQ.2.1
  · intro s hs
    have h := hQ.2.2 (Set.projIcc 0 1 zero_le_one s) (by rw [Set.projIcc_of_mem _ (Ioo_subset_Icc_self hs)]; exact hs.1)
      (by rw [Set.projIcc_of_mem _ (Ioo_subset_Icc_self hs)]; exact hs.2)
    exact h

/-- For a length metric and an open `V` containing the open annulus, `aroundRaw ≤ aroundDist`. -/
theorem aroundRaw_le_aroundDist {D : ContMetric d} (hL : D.IsLength) {V : Set (Rd d)} {c : Rd d} {r₁ r₂ : ℝ}
    (hAV : ann c r₁ r₂ ⊆ V) : aroundRaw (D.internal V) c r₁ r₂ ≤ aroundDist D c r₁ r₂ := by
  refine iSup₂_le fun Q P => ?_
  set Q' : ℝ → Rd d := fun s => Q.1.1 (Set.projIcc 0 1 zero_le_one s)
  set P' : ℝ → Rd d := fun s => P.1.1 (Set.projIcc 0 1 zero_le_one s)
  refine le_trans ?_ (le_iSup_of_le Q' (le_iSup_of_le P' (le_iSup_of_le (CrossPath.isShellCrossing Q.1.2)
    (le_iSup_of_le (CrossPath.isShellCrossing P.1.2) le_rfl))))
  refine le_iInf₂ fun s hs => le_iInf₂ fun t ht => ?_
  have hQs : Q' s ∈ ann c r₁ r₂ := (CrossPath.isShellCrossing Q.1.2).inside hs
  have hPt : P' t ∈ ann c r₁ r₂ := (CrossPath.isShellCrossing P.1.2).inside ht
  have hcont : ContinuousAt (fun x : Rd d × Rd d => D.internal (ann c r₁ r₂) x.1 x.2) (Q' s, P' t) :=
    (D.continuousOn_internal hL (isOpen_ann c r₁ r₂)).continuousAt
      (((isOpen_ann c r₁ r₂).prod (isOpen_ann c r₁ r₂)).mem_nhds ⟨hQs, hPt⟩)
  -- rational times converging to `(s, t)`
  have hdense : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ q : ℕ → ℚ, (∀ n, ((q n : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto (fun n => ((q n : ℚ) : ℝ)) atTop (𝓝 x) := by
    intro x hx
    have hcl : x ∈ closure ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | (q : ℝ) ∈ Ioo (0 : ℝ) 1}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (x - ε) < min 1 x from
        max_lt_iff.2 ⟨lt_min zero_lt_one hx.1, lt_min (by linarith [hx.2]) (by linarith)⟩)
      refine ⟨q, ⟨q, ⟨(le_max_left _ _).trans_lt hq1, hq2.trans_le (min_le_left _ _)⟩, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (x - ε), min_le_right 1 x]
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
    choose q hq hqu using hu
    exact ⟨q, hq, by simpa [hqu] using hlim⟩
  obtain ⟨qs, hqs, hqsl⟩ := hdense s hs
  obtain ⟨qt, hqt, hqtl⟩ := hdense t ht
  have hQl : Tendsto (fun n => Q.1.1 (qPt (qs n) (hqs n))) atTop (𝓝 (Q' s)) := by
    have : Tendsto (fun n => Set.projIcc (0 : ℝ) 1 zero_le_one (qs n)) atTop
        (𝓝 (Set.projIcc 0 1 zero_le_one s)) := (continuous_projIcc.tendsto s).comp hqsl
    refine ((Q.1.1.continuous.tendsto _).comp this).congr fun n => ?_
    simp only [Function.comp, qPt, Set.projIcc_of_mem _ (Ioo_subset_Icc_self (hqs n))]
  have hPl : Tendsto (fun n => P.1.1 (qPt (qt n) (hqt n))) atTop (𝓝 (P' t)) := by
    have : Tendsto (fun n => Set.projIcc (0 : ℝ) 1 zero_le_one (qt n)) atTop
        (𝓝 (Set.projIcc 0 1 zero_le_one t)) := (continuous_projIcc.tendsto t).comp hqtl
    refine ((P.1.1.continuous.tendsto _).comp this).congr fun n => ?_
    simp only [Function.comp, qPt, Set.projIcc_of_mem _ (Ioo_subset_Icc_self (hqt n))]
  refine ge_of_tendsto (hcont.tendsto.comp (hQl.prodMk_nhds hPl)) (Eventually.of_forall fun n => ?_)
  exact (iInf₂_le_of_le (qs n) (hqs n) (iInf₂_le (qt n) (hqt n))).trans (D.internal_anti hAV _ _)

/-! ### Measurability -/

theorem measurable_sphInf {α : Type*} [MeasurableSpace α] {I : α → Rd d → Rd d → ℝ≥0∞}
    (hI : ∀ u v, Measurable fun a => I a u v) (c : Rd d) (r₁ r₂ : ℝ) :
    Measurable fun a => sphInf (I a) c r₁ r₂ :=
  Measurable.iInf fun _ => Measurable.iInf fun _ => Measurable.iInf fun _ => Measurable.iInf fun _ => hI _ _

theorem measurable_aroundRaw {α : Type*} [MeasurableSpace α] {I : α → Rd d → Rd d → ℝ≥0∞}
    (hI : ∀ u v, Measurable fun a => I a u v) (c : Rd d) (r₁ r₂ : ℝ) :
    Measurable fun a => aroundRaw (I a) c r₁ r₂ :=
  Measurable.iSup fun _ => Measurable.iSup fun _ => Measurable.iInf fun _ => Measurable.iInf fun _ =>
    Measurable.iInf fun _ => Measurable.iInf fun _ => hI _ _

end ConformalDimension.Marks
