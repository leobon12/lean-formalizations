import PositiveQMetric.S20.S20cObstacleCover

/-!
# S20c-ObstacleB: global lower bounds from internal crossings (deterministic part)

Paper: Lemma 13.39's proof, pp. 89–90, text 4729–4736 ("local lower shell bounds … give
deterministic `M, a, β`"). Packet S20c-ObstacleB; see `planning/reports/S20c-ObstacleB.md`.

The metric of a canonical rule is only lower semicontinuous; what holds almost surely is that the
identity from the metric topology to the Euclidean one is continuous (`Continuous E.val`) and that
`E` is a length metric (`IsLength`). Under these two facts, *global* lower bounds on `E` follow
from lower bounds on *internal* distances in a fixed open set `U` (which are local in the field):

* `s20ob_curve_cross`: a curve whose `f`-value goes from `≤ a` to `≥ b` (for a Euclidean-continuous
  `f`) contains a sub-curve from `{f = a}` to `{f = b}` inside the band `{a ≤ f ≤ b} ⊆ U`, hence
  has length at least the internal crossing distance of the band in `U`;
* `s20ob_cross_le`: so the global distance across the band is at least that internal crossing
  distance;
* `s20ob_internal_le_of_lt`: two points of `{1 ≤ r ≤ 4}` at distance less than the internal
  crossing distances of the inner band `{1/2 ≤ r ≤ 1}` and of the outer band `{4 ≤ r ≤ 9/2}`
  have internal distance in `U` equal to their global distance (near-optimal paths cannot leave
  `{1/2 < r < 9/2}`);
* `s20ob_moduli_of_low`: the lower-bound half of `S20cModuliSample` (the two crossing bounds and the
  global inverse Hölder bound on `{1 ≤ r ≤ 4}`) from the local sample `s20obLowSample`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ### The crossing lemma -/

/-- **Crossing a band.** If a continuous curve `P` in the metric space of `E` has `f ≤ a` at time
`s₀` and `f ≥ b` at time `s₁ ≥ s₀`, then its length on `[s₀, s₁]` is at least any lower bound `κ`
for the internal distances in `U ⊇ {a ≤ f ≤ b}` from `{f = a}` to `{f = b}`. -/
theorem s20ob_curve_cross {α : Type*} [TopologicalSpace α] (E : ExtMetric α)
    (hE : Continuous E.val) {f : α → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    {U : Set α} (hU : ∀ z, a ≤ f z → f z ≤ b → z ∈ U) {κ : ℝ≥0∞}
    (hκ : ∀ x (hx : x ∈ U) y (hy : y ∈ U), f x = a → f y = b →
      κ ≤ E.internal U (⟨x, hx⟩, ⟨y, hy⟩))
    {P : ℝ → E.Space} (hP : Continuous P) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (h0 : f (E.val (P s₀)) ≤ a) (h1 : b ≤ f (E.val (P s₁))) :
    κ ≤ curveLength P s₀ s₁ := by
  set F : ℝ → ℝ := fun t => f (E.val (P t)) with hFdef
  have hF : Continuous F := hf.comp (hE.comp hP)
  -- the first time `t₂` with `F ≥ b`
  set S₂ : Set ℝ := {t | t ∈ Icc s₀ s₁ ∧ b ≤ F t} with hS₂
  have hS₂c : IsClosed S₂ := isClosed_Icc.inter (isClosed_le continuous_const hF)
  have hS₂ne : S₂.Nonempty := ⟨s₁, ⟨hs, le_rfl⟩, h1⟩
  have hS₂bdd : BddBelow S₂ := ⟨s₀, fun t ht => ht.1.1⟩
  set t₂ := sInf S₂ with ht₂def
  have ht₂ : t₂ ∈ S₂ := hS₂c.csInf_mem hS₂ne hS₂bdd
  have hbelow : ∀ t ∈ Icc s₀ s₁, t < t₂ → F t < b := fun t ht htt =>
    lt_of_not_ge fun hb => absurd (csInf_le hS₂bdd ⟨ht, hb⟩) (not_le.mpr htt)
  have hFt₂ : F t₂ = b := by
    obtain ⟨s, hs', hFs⟩ := intermediate_value_Icc ht₂.1.1 hF.continuousOn
      ⟨(show F s₀ ≤ a from h0).trans hab.le, ht₂.2⟩
    have hsS : s ∈ S₂ := ⟨⟨hs'.1, hs'.2.trans ht₂.1.2⟩, hFs.ge⟩
    have : s = t₂ := le_antisymm hs'.2 (csInf_le hS₂bdd hsS)
    rw [← this]; exact hFs
  -- the last time `t₁ ≤ t₂` with `F ≤ a`
  set S₁ : Set ℝ := {t | t ∈ Icc s₀ t₂ ∧ F t ≤ a} with hS₁
  have hS₁c : IsClosed S₁ := isClosed_Icc.inter (isClosed_le hF continuous_const)
  have hS₁ne : S₁.Nonempty := ⟨s₀, ⟨le_rfl, ht₂.1.1⟩, h0⟩
  have hS₁bdd : BddAbove S₁ := ⟨t₂, fun t ht => ht.1.2⟩
  set t₁ := sSup S₁ with ht₁def
  have ht₁ : t₁ ∈ S₁ := hS₁c.csSup_mem hS₁ne hS₁bdd
  have habove : ∀ t ∈ Icc s₀ t₂, t₁ < t → a < F t := fun t ht htt =>
    lt_of_not_ge fun ha => absurd (le_csSup hS₁bdd ⟨ht, ha⟩) (not_le.mpr htt)
  have hFt₁ : F t₁ = a := by
    obtain ⟨s, hs', hFs⟩ := intermediate_value_Icc ht₁.1.2 hF.continuousOn
      ⟨ht₁.2, by rw [hFt₂]; exact hab.le⟩
    have hsS : s ∈ S₁ := ⟨⟨ht₁.1.1.trans hs'.1, hs'.2⟩, hFs.le⟩
    have : s = t₁ := le_antisymm (le_csSup hS₁bdd hsS) hs'.1
    rw [← this]; exact hFs
  -- the band
  have hband : ∀ t ∈ Icc t₁ t₂, a ≤ F t ∧ F t ≤ b := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hFt₁]
      · exact (habove t ⟨ht₁.1.1.trans ht.1, ht.2⟩ h).le
    · rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h, hFt₂]
      · exact (hbelow t ⟨ht₁.1.1.trans ht.1, h.le.trans ht₂.1.2⟩ h).le
  have hmem : ∀ t ∈ Icc t₁ t₂, E.val (P t) ∈ U := fun t ht =>
    hU _ (hband t ht).1 (hband t ht).2
  have h12 : t₁ ≤ t₂ := ht₁.1.2
  have hmaps : MapsTo P (Icc t₁ t₂) (E.pt '' U) := fun t ht =>
    ⟨E.val (P t), hmem t ht, rfl⟩
  have hint := internalEDist_le_curveLength h12 hP.continuousOn hmaps
  have hκ' := hκ (E.val (P t₁)) (hmem t₁ ⟨le_rfl, h12⟩) (E.val (P t₂))
    (hmem t₂ ⟨h12, le_rfl⟩) hFt₁ hFt₂
  calc κ ≤ E.internal U (⟨E.val (P t₁), hmem t₁ ⟨le_rfl, h12⟩⟩,
          ⟨E.val (P t₂), hmem t₂ ⟨h12, le_rfl⟩⟩) := hκ'
    _ ≤ curveLength P t₁ t₂ := hint
    _ ≤ curveLength P s₀ s₁ := curveLength_mono P ht₁.1.1 ht₂.1.2

/-- **Global distance across a band** from internal crossings, for a length metric. -/
theorem s20ob_cross_le {α : Type*} [TopologicalSpace α] (E : ExtMetric α)
    (hE : Continuous E.val) (hL : E.IsLength) {f : α → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) {U : Set α} (hU : ∀ z, a ≤ f z → f z ≤ b → z ∈ U) {κ : ℝ≥0∞}
    (hκ : ∀ x (hx : x ∈ U) y (hy : y ∈ U), f x = a → f y = b →
      κ ≤ E.internal U (⟨x, hx⟩, ⟨y, hy⟩))
    {x y : α} (hx : f x ≤ a) (hy : b ≤ f y) : κ ≤ E (x, y) := by
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have h1 : internalEDist univ (E.pt x) (E.pt y) < κ := by rw [hL x y]; exact hlt
  unfold internalEDist at h1
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp h1
  have h0' : f (E.val (γ.1.extend 0)) ≤ a := by rw [Path.extend_zero]; exact hx
  have h1' : b ≤ f (E.val (γ.1.extend 1)) := by rw [Path.extend_one]; exact hy
  have := s20ob_curve_cross E hE hf hab hU hκ γ.1.continuous_extend zero_le_one h0' h1'
  exact absurd (this.trans_lt hγ) (lt_irrefl _)

/-- A curve of length `< κ` starting at `f ≤ a` stays in `{f < b}`. -/
theorem s20ob_curve_stays {α : Type*} [TopologicalSpace α] (E : ExtMetric α)
    (hE : Continuous E.val) {f : α → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    {U : Set α} (hU : ∀ z, a ≤ f z → f z ≤ b → z ∈ U) {κ : ℝ≥0∞}
    (hκ : ∀ x (hx : x ∈ U) y (hy : y ∈ U), f x = a → f y = b →
      κ ≤ E.internal U (⟨x, hx⟩, ⟨y, hy⟩))
    {P : ℝ → E.Space} (hP : Continuous P) {s₀ s₁ : ℝ}
    (h0 : f (E.val (P s₀)) ≤ a) (hlen : curveLength P s₀ s₁ < κ) :
    ∀ t ∈ Icc s₀ s₁, f (E.val (P t)) < b := by
  intro t ht
  by_contra hb'
  have hb := not_lt.mp hb'
  have h := s20ob_curve_cross E hE hf hab hU hκ hP ht.1 h0 hb
  exact absurd ((h.trans (curveLength_mono P le_rfl ht.2)).trans_lt hlen) (lt_irrefl _)

/-! ### Radii -/

variable {d : ℕ}

theorem s20ob_rad_le_norm (x : Space d) : s20Rad x ≤ ‖x‖ := by
  unfold s20Rad
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
  have := PiLp.norm_apply_le x i
  simpa using this

/-- The internal crossing condition of the sphere pair `(r₁, r₂)` in `U`. -/
def s20obCrossAt (E : ExtMetric (Space d)) (U : Set (Space d)) (r₁ r₂ c : ℝ) : Prop :=
  ∀ x (hx : x ∈ U) y (hy : y ∈ U), s20Rad x = r₁ → s20Rad y = r₂ →
    ENNReal.ofReal c ≤ E.internal U (⟨x, hx⟩, ⟨y, hy⟩)

/-- **The local lower-bound sample**: internal crossing bounds `c` in `U` for the sphere pairs
`(2, 3)`, `(3/2, 2)`, `(1/2, 1)`, `(4, 9/2)`, and the inverse Hölder bound with constant `M` and
exponent `α` for the internal distance in `U` on `{1 ≤ r ≤ 4}`. -/
def s20obLowSample (E : ExtMetric (Space d)) (U : Set (Space d)) (c M α : ℝ) : Prop :=
  s20obCrossAt E U 2 3 c ∧ s20obCrossAt E U (3 / 2) 2 c ∧ s20obCrossAt E U (1 / 2) 1 c ∧
    s20obCrossAt E U 4 (9 / 2) c ∧
    ∀ x (hx : x ∈ U) y (hy : y ∈ U), x ∈ s20cShell d 1 4 → y ∈ s20cShell d 1 4 →
      ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal M * E.internal U (⟨x, hx⟩, ⟨y, hy⟩) ^ α

/-- The sphere-pair crossing as a global lower bound (`r x ≥ r₂`, `r y ≤ r₁`). -/
theorem s20ob_cross_rad (E : ExtMetric (Space d)) (hE : Continuous E.val) (hL : E.IsLength)
    {U : Set (Space d)} {r₁ r₂ c : ℝ} (h12 : r₁ < r₂)
    (hU : ∀ z, r₁ ≤ s20Rad z → s20Rad z ≤ r₂ → z ∈ U) (h : s20obCrossAt E U r₁ r₂ c)
    {x y : Space d} (hx : r₂ ≤ s20Rad x) (hy : s20Rad y ≤ r₁) :
    ENNReal.ofReal c ≤ E (x, y) := by
  rw [E.comm]
  exact s20ob_cross_le E hE hL (continuous_s20Rad d) h12 hU h hy hx

/-- **Near-optimal paths between points of `{1 ≤ r ≤ 4}` stay in `U`**: if `E(x, y)` is below the
internal crossing bounds of the inner and outer bands, the internal distance in `U` is at most
`E(x, y)`. -/
theorem s20ob_internal_le_of_lt (E : ExtMetric (Space d)) (hE : Continuous E.val)
    (hL : E.IsLength) {U : Set (Space d)}
    (hU : ∀ z, 1 / 2 ≤ s20Rad z → s20Rad z ≤ 9 / 2 → z ∈ U) {c : ℝ}
    (hin : s20obCrossAt E U (1 / 2) 1 c) (hout : s20obCrossAt E U 4 (9 / 2) c)
    {x y : Space d} (hx : x ∈ s20cShell d 1 4) (hxU : x ∈ U) (hyU : y ∈ U)
    (hlt : E (x, y) < ENNReal.ofReal c) :
    E.internal U (⟨x, hxU⟩, ⟨y, hyU⟩) ≤ E (x, y) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc' => ?_
  have hlt' : E (x, y) < min c' (ENNReal.ofReal c) := lt_min hc' hlt
  have h1 : internalEDist univ (E.pt x) (E.pt y) < min c' (ENNReal.ofReal c) := by
    rw [hL x y]; exact hlt'
  unfold internalEDist at h1
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp h1
  have hlen : curveLength γ.1.extend 0 1 < ENNReal.ofReal c := hγ.trans_le (min_le_right _ _)
  -- the inner band, through `f = -r`
  have hUin : ∀ z, (-1 : ℝ) ≤ -s20Rad z → -s20Rad z ≤ -(1 / 2) → z ∈ U := fun z h1 h2 =>
    hU z (by linarith) (by linarith)
  have hκin : ∀ x' (hx' : x' ∈ U) y' (hy' : y' ∈ U), -s20Rad x' = -1 → -s20Rad y' = -(1 / 2) →
      ENNReal.ofReal c ≤ E.internal U (⟨x', hx'⟩, ⟨y', hy'⟩) := by
    intro x' hx' y' hy' h1 h2
    rw [E.internal_comm]
    exact hin y' hy' x' hx' (by linarith) (by linarith)
  have hstay_in := s20ob_curve_stays E hE (continuous_s20Rad d).neg
    (by norm_num : (-1 : ℝ) < -(1 / 2)) hUin hκin γ.1.continuous_extend
    (by rw [Path.extend_zero]; show -s20Rad x ≤ -1; linarith [hx.1]) hlen
  -- the outer band
  have hstay_out := s20ob_curve_stays E hE (continuous_s20Rad d) (by norm_num : (4 : ℝ) < 9 / 2)
    (fun z h1 h2 => hU z (by linarith) h2) hout γ.1.continuous_extend
    (by rw [Path.extend_zero]; exact hx.2) hlen
  have hmem : ∀ t, γ.1 t ∈ E.pt '' U := by
    intro t
    have h1 := hstay_in t t.2
    have h2 := hstay_out t t.2
    rw [Path.extend_extends'] at h1 h2
    have h1' : -s20Rad (E.val (γ.1 t)) < -(1 / 2) := h1
    exact ⟨E.val (γ.1 t), hU _ (by linarith) h2.le, rfl⟩
  have := internalEDist_le_pathLength γ.1 hmem
  exact (this.trans hγ.le).trans (min_le_left _ _)

/-- **The lower-bound half of `S20cModuliSample` from the local sample.** -/
theorem s20ob_moduli_of_low (E : ExtMetric (Space d)) (hE : Continuous E.val)
    (hL : E.IsLength) {U : Set (Space d)}
    (hU : ∀ z, 1 / 2 ≤ s20Rad z → s20Rad z ≤ 9 / 2 → z ∈ U) {c M α Dk : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hM : 0 ≤ M) (hDk : 0 ≤ Dk)
    (hdiam : ∀ x ∈ s20cShell d 1 4, ∀ y ∈ s20cShell d 1 4, ‖x - y‖ ≤ Dk)
    (h : s20obLowSample E U c M α) :
    (∀ x y, s20Rad x = 3 → s20Rad y = 2 → ENNReal.ofReal c ≤ E (x, y)) ∧
    (∀ x y, s20Rad x = 2 → s20Rad y = 3 / 2 → ENNReal.ofReal c ≤ E (x, y)) ∧
    (∀ x ∈ s20cShell d 1 4, ∀ y ∈ s20cShell d 1 4,
      ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal (M + Dk * (c ^ α)⁻¹) * E (x, y) ^ α) := by
  obtain ⟨h23, h32, hin, hout, hloc⟩ := h
  refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_, fun x hx y hy => ?_⟩
  · exact s20ob_cross_rad E hE hL (by norm_num) (fun z h1 h2 => hU z (by linarith) (by linarith))
      h23 hx.ge hy.le
  · exact s20ob_cross_rad E hE hL (by norm_num) (fun z h1 h2 => hU z (by linarith) (by linarith))
      h32 hx.ge hy.le
  · have hcα : 0 < c ^ α := Real.rpow_pos_of_pos hc α
    have hM' : M ≤ M + Dk * (c ^ α)⁻¹ := le_add_of_nonneg_right (by positivity)
    have hxU : x ∈ U := hU x (by linarith [hx.1]) (by linarith [hx.2])
    have hyU : y ∈ U := hU y (by linarith [hy.1]) (by linarith [hy.2])
    rcases lt_or_ge (E (x, y)) (ENNReal.ofReal c) with hlt | hge
    · have hle := s20ob_internal_le_of_lt E hE hL hU hin hout hx hxU hyU hlt
      calc ENNReal.ofReal ‖x - y‖
          ≤ ENNReal.ofReal M * E.internal U (⟨x, hxU⟩, ⟨y, hyU⟩) ^ α := hloc x hxU y hyU hx hy
        _ ≤ ENNReal.ofReal (M + Dk * (c ^ α)⁻¹) * E (x, y) ^ α := by
            gcongr
    · have hcα' : ENNReal.ofReal c ^ α = ENNReal.ofReal (c ^ α) :=
        ENNReal.ofReal_rpow_of_nonneg hc.le hα.le
      calc ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal Dk := ENNReal.ofReal_le_ofReal (hdiam x hx y hy)
        _ = ENNReal.ofReal (Dk * (c ^ α)⁻¹) * ENNReal.ofReal (c ^ α) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
        _ ≤ ENNReal.ofReal (M + Dk * (c ^ α)⁻¹) * ENNReal.ofReal c ^ α := by
            rw [hcα']
            gcongr
            linarith
        _ ≤ ENNReal.ofReal (M + Dk * (c ^ α)⁻¹) * E (x, y) ^ α := by
            gcongr

end PositiveQMetric
