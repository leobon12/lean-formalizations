import StrongConfluence.AttLevel
import PositiveQMetric.S14.Endpoint

/-!
# The attachment, part 2: from the chosen level to a curve which ends on the arm

The links from one representative to the next are concatenated; lower semicontinuity gives the last
point (`PositiveQMetric.S14.append_endpoint_of_summable_links`).
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Att

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- `γ` on `[a, b]` is a curve from `x` to `y` inside `V` of `D`-length at most `c`. -/
def Connects (D : ExtMetric X) (V : Set X) (x y : X) (c : ℝ≥0∞) (γ : ℝ → X) (a b : ℝ) : Prop :=
  D.IsCurve γ a b ∧ γ a = x ∧ γ b = y ∧ MapsTo γ (Icc a b) V ∧ D.len γ a b ≤ c

/-- Links `q k → q (k+1)` inside `V` with summable lengths, which shrink to `x ∈ V`, give one curve in
`V` from `q 0` to `x`. -/
theorem connects_of_links (D : LSCMetric X) {V : Set X} {x : X} (hx : x ∈ V) {q : ℕ → X}
    {c : ℕ → ℝ≥0∞} (hc : ∑' k, c k ≠ ⊤) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hlink : ∀ k, ∃ (γ : ℝ → X) (a b : ℝ), Connects D.toExtMetric V (q k) (q (k + 1)) (c k) γ a b ∧
      ∀ t ∈ Icc a b, dist (γ t) x ≤ η k) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧
      Connects D.toExtMetric V (q 0) x (∑' k, c k) γ 0 1 := by
  have hJ : ∀ k, ∃ J : Path (D.toExtMetric.pt (q k)) (D.toExtMetric.pt (q (k + 1))),
      pathLength J ≤ c k ∧ ∀ t, D.toExtMetric.val (J t) ∈ V ∧
        dist (D.toExtMetric.val (J t)) x ≤ η k := by
    intro k
    obtain ⟨γ, a, b, ⟨hγ, h0, h1, hV, hl⟩, hn⟩ := hlink k
    obtain ⟨J, hJl, hJr⟩ := exists_path_of_curve (P := D.toExtMetric.pt ∘ γ) hγ.1 hγ.2
    rw [← h0, ← h1]
    refine ⟨J, hJl.trans_le hl, fun t => ?_⟩
    obtain ⟨r, hr, he⟩ := hJr (mem_range_self t)
    rw [← he]
    exact ⟨hV hr, hn r hr⟩
  choose J hJl hJV using hJ
  have hq : Tendsto q atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hη)
    have := (hJV k 0).2
    rwa [(J k).source] at this
  obtain ⟨γ, hγ, hcont, h0, h1, hl, hr⟩ := S14.append_endpoint_of_summable_links D q x J c hc hJl
    hq η hη fun k t => (hJV k t).2
  refine ⟨γ, hcont, hγ, h0, h1, fun t ht => ?_, hl⟩
  rcases hr t ht with h | h
  · obtain ⟨k, _, ⟨r, rfl⟩, hp⟩ := mem_iUnion.1 h
    rw [← hp]
    exact (hJV k r).1
  · rw [mem_singleton_iff.1 h]; exact hx

/-- **The attachment, general form.**  `ρ` is any function (radial coordinate) and `h k` any spacings.
* `hlow`: a piece of `P` from a point `x` of level in `[α, β]` which raises `ρ` by `h k` has length
  at least `low k x`;
* `hlink`: from each point `x ∈ V` of level in `[α, β]` there are representatives `rep k x` and links
  between successive ones, in `V`, of length `≤ b k * low k x`, which shrink to `x`.
Then for one level `t` the first point `x` of `P` at this level is joined in `V` to `rep 0 x` by a
curve of length `≤ (Σ b_k h_k) · len P / (β - α)`. -/
theorem attachment (D : LSCMetric X) {V : Set X} {P : ℝ → X} {ρ : X → ℝ} {u v : ℝ}
    (hP : D.toExtMetric.IsCurve P u v) (hfin : D.toExtMetric.len P u v ≠ ⊤)
    (hρ : ContinuousOn (fun r => ρ (P r)) (Icc u v)) {α β : ℝ} (hαβ : α < β) {h : ℕ → ℝ}
    (hh : ∀ k, 0 ≤ h k) (hstart : ρ (P u) ≤ α) (hend : ∀ k, β + h k ≤ ρ (P v))
    (hV : ∀ s ∈ Icc u v, ρ (P s) ∈ Icc α β → P s ∈ V) {low : ℕ → X → ℝ≥0∞}
    (hlow : ∀ k, ∀ s ∈ Icc u v, ρ (P s) ∈ Icc α β → ∀ s' ∈ Icc s v,
      ρ (P s) + h k ≤ ρ (P s') → low k (P s) ≤ D.toExtMetric.len P s s') {b : ℕ → ℝ≥0∞}
    (hsum : ∑' k, b k * ENNReal.ofReal (h k) ≠ ⊤) {rep : ℕ → X → X} {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hlink : ∀ k, ∀ x ∈ V, ρ x ∈ Icc α β → ∃ (γ : ℝ → X) (a c : ℝ),
      Connects D.toExtMetric V (rep k x) (rep (k + 1) x) (b k * low k x) γ a c ∧
        ∀ t ∈ Icc a c, dist (γ t) x ≤ η k) :
    ∃ t ∈ Icc α β, ∃ s ∈ Icc u v, ρ (P s) = t ∧ (∀ r ∈ Ico u s, ρ (P r) < t) ∧
      ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ Connects D.toExtMetric V (rep 0 (P s)) (P s)
        ((∑' k, b k * ENNReal.ofReal (h k)) * D.toExtMetric.len P u v /
          ENNReal.ofReal (β - α)) γ 0 1 := by
  obtain ⟨t, ht, s, hs, hst, hfirst, hle⟩ := exists_level D.toExtMetric hP hfin hρ hαβ hh hstart
    hend hlow b
  have hband : ρ (P s) ∈ Icc α β := hst ▸ ht
  have hc : (∑' k, b k * ENNReal.ofReal (h k)) * D.toExtMetric.len P u v /
      ENNReal.ofReal (β - α) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top hsum hfin) (ENNReal.ofReal_pos.2 (sub_pos.2 hαβ)).ne'
  obtain ⟨γ, hγc, h1, h2, h3, h4, h5⟩ := connects_of_links D (hV s hs hband)
    (q := fun k => rep k (P s)) (hle.trans_lt hc.lt_top).ne hη
    fun k => hlink k (P s) (hV s hs hband) hband
  exact ⟨t, ht, s, hs, hst, hfirst, γ, hγc, h1, h2, h3, h4, h5.trans hle⟩

end StrongConfluence.Att
