import ConformalDimension.Marks.Mark

/-!
# Rescaled metrics, shell paths and crossings (packet PB7, tools for (M3))

* `normMetric D σ λ`: the metric `(x, y) ↦ λ D(σx, σy)` (`σ, λ > 0`), a length metric if `D` is; its internal metrics
  are `λ D(σ·, σ·; σV)` (`internal_normMetric`), so `sphInf` scales (`sphInf_normMetric`).
* `exists_shellPath`: from `sphInf (D(·,·;W)) 0 r₁ r₂ < b`, a curve in `W` from `∂B(0, r₁)` to `∂B(0, r₂)`, inside
  `B̄(0, r₂)`, of length `< b`.
* `crossPath_of_times`: a crossing segment of a curve (`exists_crossing_times`) as an element of `CrossPath`;
  `crossPath_smul`: crossings scale.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Pointwise

namespace ConformalDimension.Marks

open HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Rescaled metrics -/

/-- `(x, y) ↦ λ D(σx, σy)`. -/
def normMetric (D : ContMetric d) {σ : ℝ} (hσ : 0 < σ) {lam : ℝ} (hlam : 0 < lam) : ContMetric d :=
  (D.affine σ hσ.ne' 0).smul lam hlam

theorem normMetric_apply (D : ContMetric d) {σ : ℝ} (hσ : 0 < σ) {lam : ℝ} (hlam : 0 < lam) (x y : Rd d) :
    (normMetric D hσ hlam).1 (x, y) = lam * D.1 (σ • x, σ • y) := by
  simp [normMetric, ContMetric.smul_apply, ContMetric.affine_apply]

theorem isLength_normMetric {D : ContMetric d} (hL : D.IsLength) {σ : ℝ} (hσ : 0 < σ) {lam : ℝ} (hlam : 0 < lam) :
    (normMetric D hσ hlam).IsLength :=
  ContMetric.isLength_smul hlam (ContMetric.isLength_affine hσ.ne' 0 hL)

theorem image_smul_add_zero (σ : ℝ) (V : Set (Rd d)) : (fun u => σ • u + 0) '' V = σ • V := by
  ext x; simp [Set.mem_smul_set]

theorem internal_normMetric (D : ContMetric d) {σ : ℝ} (hσ : 0 < σ) {lam : ℝ} (hlam : 0 < lam) (V : Set (Rd d))
    (x y : Rd d) :
    (normMetric D hσ hlam).internal V x y = ENNReal.ofReal lam * D.internal (σ • V) (σ • x) (σ • y) := by
  rw [normMetric, ContMetric.internal_smul, ContMetric.internal_affine, image_smul_add_zero, add_zero, add_zero]

theorem sphInf_smul (I : Rd d → Rd d → ℝ≥0∞) {σ : ℝ} (r₁ r₂ : ℝ) :
    sphInf (fun u v => I (σ • u) (σ • v)) 0 r₁ r₂ = sphInf I 0 (σ * r₁) (σ * r₂) := by
  simp only [sphInf, zero_add, smul_smul]

theorem sphInf_smul_center (I : Rd d → Rd d → ℝ≥0∞) {σ : ℝ} (c : Rd d) (r₁ r₂ : ℝ) :
    sphInf (fun u v => I (σ • u) (σ • v)) c r₁ r₂ = sphInf I (σ • c) (σ * r₁) (σ * r₂) := by
  simp only [sphInf, smul_add, smul_smul]

theorem sphInf_normMetric_center (D : ContMetric d) {σ : ℝ} (hσ : 0 < σ) {lam : ℝ} (hlam : 0 < lam)
    (V : Set (Rd d)) (c : Rd d) (r₁ r₂ : ℝ) :
    sphInf ((normMetric D hσ hlam).internal V) c r₁ r₂ =
      ENNReal.ofReal lam * sphInf (D.internal (σ • V)) (σ • c) (σ * r₁) (σ * r₂) := by
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  rw [mul_sphInf hlam0 ENNReal.ofReal_ne_top, ← sphInf_smul_center]
  congr 1
  funext u v
  exact internal_normMetric D hσ hlam V u v

theorem sphInf_normMetric (D : ContMetric d) {σ : ℝ} (hσ : 0 < σ) {lam : ℝ} (hlam : 0 < lam) (V : Set (Rd d))
    (r₁ r₂ : ℝ) :
    sphInf ((normMetric D hσ hlam).internal V) 0 r₁ r₂ =
      ENNReal.ofReal lam * sphInf (D.internal (σ • V)) 0 (σ * r₁) (σ * r₂) := by
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  rw [mul_sphInf hlam0 ENNReal.ofReal_ne_top, ← sphInf_smul]
  congr 1
  funext u v
  exact internal_normMetric D hσ hlam V u v

/-! ### Shell paths -/

/-- A curve `π` with `π t ∈ W` for `t ∈ [0,1]` and `D`-length `< b` from a path of `D.Space`. -/
theorem exists_curve_of_internal_lt {D : ContMetric d} {W : Set (Rd d)} {u v : Rd d} {b : ℝ≥0∞}
    (h : D.internal W u v < b) :
    ∃ π : ℝ → Rd d, Continuous π ∧ π 0 = u ∧ π 1 = v ∧ (∀ t ∈ Icc (0 : ℝ) 1, π t ∈ W) ∧ D.len π 0 1 < b := by
  unfold ContMetric.internal internalEDist at h
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  refine ⟨fun t => D.unpt (γ.1.extend t), D.continuous_unpt.comp γ.1.continuous_extend, by simp, by simp,
    fun t ht => ?_, ?_⟩
  · have h1 : γ.1.extend t ∈ D.pt '' W := by rw [Path.extend_apply γ.1 ht]; exact γ.2 _
    exact D.mem_image_pt.1 h1
  · rw [ContMetric.len_def]; exact hγ

/-- **Shell paths.** From `sphInf (D(·,·;W)) 0 r₁ r₂ < b` (`0 ≤ r₁ < r₂`): a curve in `W` from `∂B(0, r₁)` to
`∂B(0, r₂)`, inside `B̄(0, r₂)`, of `D`-length `< b`. -/
theorem exists_shellPath {D : ContMetric d} {W : Set (Rd d)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂)
    {b : ℝ≥0∞} (hb : sphInf (D.internal W) 0 r₁ r₂ < b) :
    ∃ P : ℝ → Rd d, ContinuousOn P (Icc 0 1) ∧ ‖P 0‖ = r₁ ∧ ‖P 1‖ = r₂ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P t ∈ W ∧ ‖P t‖ ≤ r₂) ∧ D.len P 0 1 < b := by
  obtain ⟨i, hi, j, hj, hij⟩ : ∃ i, TopologicalSpace.denseSeq (Rd d) i ≠ 0 ∧ ∃ j,
      TopologicalSpace.denseSeq (Rd d) j ≠ 0 ∧ D.internal W ((0 : Rd d) + r₁ • sphPt i) (0 + r₂ • sphPt j) < b := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact absurd hb (not_lt.2 (le_iInf₂ fun i hi => le_iInf₂ fun j hj => hcon i hi j hj))
  obtain ⟨π, hπc, hπ0, hπ1, hπW, hπb⟩ := exists_curve_of_internal_lt hij
  have hn0 : ‖π 0‖ = r₁ := by
    rw [hπ0, zero_add, norm_smul, norm_sphPt hi, Real.norm_eq_abs, abs_of_nonneg hr₁, mul_one]
  have hn1 : ‖π 1‖ = r₂ := by
    rw [hπ1, zero_add, norm_smul, norm_sphPt hj, Real.norm_eq_abs, abs_of_nonneg (hr₁.trans h12.le), mul_one]
  -- first hit of `∂B(0, r₂)`
  set f : ℝ → ℝ := fun t => ‖π t‖
  have hf : Continuous f := continuous_norm.comp hπc
  obtain ⟨t₂, ht₂, hft₂, hbef⟩ := exists_first_hit (P := f) hf.continuousOn (isClosed_Ici (a := r₂))
    ⟨1, ⟨zero_le_one, le_rfl⟩, hn1.ge⟩
  have ht₂pos : 0 < t₂ := by
    rcases ht₂.1.eq_or_lt with h | h
    · rw [← h] at hft₂; exact absurd (hn0 ▸ hft₂ : r₂ ≤ r₁) (not_le.2 h12)
    · exact h
  have hft₂eq : f t₂ = r₂ := by
    refine le_antisymm ?_ hft₂
    have hne : (𝓝[Ico 0 t₂] t₂).NeBot := right_nhdsWithin_Ico_neBot ht₂pos
    exact le_of_tendsto (hf.continuousWithinAt (s := Ico 0 t₂) (x := t₂))
      (eventually_nhdsWithin_of_forall fun t ht => (not_le.1 fun h => hbef t ht h).le)
  refine ⟨fun s => π (t₂ * s), (hπc.comp (continuous_const.mul continuous_id)).continuousOn,
    by simpa using hn0, by simpa using hft₂eq, fun s hs => ⟨hπW _ ?_, ?_⟩, ?_⟩
  · exact ⟨mul_nonneg ht₂pos.le hs.1, (mul_le_of_le_one_right ht₂pos.le hs.2).trans ht₂.2⟩
  · show ‖π (t₂ * s)‖ ≤ r₂
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h, mul_one]; exact hft₂eq.le
    · exact (not_le.1 fun hge => hbef _ ⟨mul_nonneg ht₂pos.le hs.1, mul_lt_of_lt_one_right ht₂pos h⟩ hge).le
  · have hmono : MonotoneOn (fun s : ℝ => t₂ * s) (Icc 0 1) := fun x _ y _ hxy =>
      mul_le_mul_of_nonneg_left hxy ht₂pos.le
    have himg : (fun s : ℝ => t₂ * s) '' Icc 0 1 = Icc 0 t₂ := by
      rw [Set.image_mul_left_Icc ht₂pos.le zero_le_one, mul_zero, mul_one]
    calc D.len (fun s => π (t₂ * s)) 0 1 = D.len π 0 t₂ := by
          simp only [ContMetric.len_def, curveLength]
          rw [show (D.pt ∘ fun s => π (t₂ * s)) = (D.pt ∘ π) ∘ (fun s : ℝ => t₂ * s) from rfl,
            eVariationOn.comp_eq_of_monotoneOn _ _ hmono, himg]
      _ ≤ D.len π 0 1 := D.len_mono π le_rfl ht₂.2
      _ < b := hπb

/-! ### Crossings from curves -/

/-- The crossing segment `[t₁, t₂]` of a curve, reparametrized on `[0, 1]`. -/
def segPath (π : ℝ → Rd d) (hπ : Continuous π) (t₁ t₂ : ℝ) : C(unitInterval, Rd d) :=
  ⟨fun u => π (t₁ + (t₂ - t₁) * u), hπ.comp (by fun_prop)⟩

theorem segPath_apply (π : ℝ → Rd d) (hπ : Continuous π) (t₁ t₂ : ℝ) (u : unitInterval) :
    segPath π hπ t₁ t₂ u = π (t₁ + (t₂ - t₁) * u) := rfl

theorem segPath_mem {π : ℝ → Rd d} (hπ : Continuous π) {t₁ t₂ : ℝ} (h12 : t₁ < t₂) {c : Rd d} {r₁ r₂ : ℝ}
    (h₁ : ‖π t₁ - c‖ = r₁) (h₂ : ‖π t₂ - c‖ = r₂) (hmid : ∀ t ∈ Ioo t₁ t₂, r₁ < ‖π t - c‖ ∧ ‖π t - c‖ < r₂) :
    segPath π hπ t₁ t₂ ∈ CrossPath c r₁ r₂ := by
  refine ⟨by simpa [segPath_apply] using h₁, by simpa [segPath_apply] using h₂, fun u hu0 hu1 => hmid _ ⟨?_, ?_⟩⟩
  · have : 0 < (t₂ - t₁) * u := mul_pos (sub_pos.2 h12) hu0
    linarith
  · have : (t₂ - t₁) * u < t₂ - t₁ := mul_lt_of_lt_one_right (sub_pos.2 h12) hu1
    linarith

/-- A curve from `{|x − c| ≤ r₁}` to `{|x − c| ≥ r₂}` contains a crossing whose points are points of the curve. -/
theorem exists_crossPath_of_curve {π : ℝ → Rd d} (hπ : Continuous π) {α β : ℝ} (hαβ : α ≤ β) {c : Rd d}
    {r₁ r₂ : ℝ} (h12 : r₁ < r₂) (h0 : ‖π α - c‖ ≤ r₁) (h1 : r₂ ≤ ‖π β - c‖) :
    ∃ Q ∈ CrossPath c r₁ r₂, ∀ u : unitInterval, ∃ t ∈ Icc α β, Q u = π t := by
  obtain ⟨t₁, t₂, ht₁, ht12, ht₂, hf₁, hf₂, hmid⟩ := exists_crossing_times hαβ hπ.continuousOn h12 h0 h1
  refine ⟨segPath π hπ t₁ t₂, segPath_mem hπ ht12 hf₁ hf₂ hmid, fun u => ⟨_, ⟨?_, ?_⟩, rfl⟩⟩
  · have : 0 ≤ (t₂ - t₁) * u := mul_nonneg (sub_pos.2 ht12).le u.2.1
    linarith
  · have : (t₂ - t₁) * u ≤ t₂ - t₁ := mul_le_of_le_one_right (sub_pos.2 ht12).le u.2.2
    linarith

/-- Crossings scale: `σ⁻¹ Q` crosses `{r₁ ≤ |x| ≤ r₂}` if `Q` crosses `{σr₁ ≤ |x| ≤ σr₂}`. -/
theorem crossPath_smul {σ : ℝ} (hσ : 0 < σ) {r₁ r₂ : ℝ} {Q : C(unitInterval, Rd d)}
    (hQ : Q ∈ CrossPath (0 : Rd d) (σ * r₁) (σ * r₂)) :
    (⟨fun u => σ⁻¹ • Q u, by fun_prop⟩ : C(unitInterval, Rd d)) ∈ CrossPath 0 r₁ r₂ := by
  have hn : ∀ x : Rd d, ‖σ⁻¹ • x - 0‖ = σ⁻¹ * ‖x - 0‖ := fun x => by
    rw [sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ)]
  obtain ⟨h0, h1, hmid⟩ := hQ
  refine ⟨?_, ?_, fun t ht0 ht1 => ?_⟩
  · show ‖σ⁻¹ • Q 0 - 0‖ = r₁
    rw [hn, h0, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  · show ‖σ⁻¹ • Q 1 - 0‖ = r₂
    rw [hn, h1, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  · show r₁ < ‖σ⁻¹ • Q t - 0‖ ∧ ‖σ⁻¹ • Q t - 0‖ < r₂
    obtain ⟨ha, hb⟩ := hmid t ht0 ht1
    rw [hn]
    constructor
    · rw [lt_inv_mul_iff₀ hσ]; exact ha
    · rw [inv_mul_lt_iff₀ hσ]; exact hb

end ConformalDimension.Marks
