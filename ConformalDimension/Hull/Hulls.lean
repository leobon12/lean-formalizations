import ConformalDimension.Hull.Escape

/-!
# Hulls, hull spheres and Euclidean radii (blueprint A §A2.1 E7–E10, §A8 preamble; packet PA-1)

With `e_y := escLevel D (cocompact _) y` (the escape level):
* `hullOpen D y ρ = H°_ρ(y) = {e_y < ρ}`, `hullClosed D y ρ = H•_ρ(y) = {e_y ≤ ρ}`,
  `hullSphere D y ρ = Σ_ρ(y) = {e_y = ρ = D(y, ·)}`;
* `inRad x H = sup {ρ ≥ 0 : B^E_ρ(x) ⊆ H}`, `outRad x H = sup {|z − x| : z ∈ H}` (Euclidean radii).

Main results: E7(a) `le_escLevel_cocompact`, E7(b) `tendsto_escLevel_cocompact`, `exists_lt_escLevel_of_norm_ge`,
E7(c) (`isOpen_hullOpen`, `isCompact_hullClosed`, boundedness, ball inclusions, monotonicity), E7(d)
(`hullOpen_subset_hullOpen_center`, `hullClosed_subset_hullClosed_center`), E8 (`frontier_hullOpen`,
`isCompact_hullSphere`, `hullSphere_nonempty`), E9 (`exists_escPath_avoiding`, `le_escLevel_of_ball_subset`), E10
(`escLevel_eq_on_of_isPreconnected`, `escLevel_eq_on_Icc`); `hullClosed_subset_ball` (exterior lower bound ⇒ hull inside
a Euclidean ball), and the `inRad`/`outRad` API.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Definitions -/

/-- The open hull `H°_ρ(y) = {e_y < ρ}`. -/
def hullOpen (D : ContMetric d) (y : Rd d) (ρ : ℝ) : Set (Rd d) :=
  {p | escLevel D (cocompact (Rd d)) y p < ρ}

/-- The closed hull `H•_ρ(y) = {e_y ≤ ρ}`. -/
def hullClosed (D : ContMetric d) (y : Rd d) (ρ : ℝ) : Set (Rd d) :=
  {p | escLevel D (cocompact (Rd d)) y p ≤ ρ}

/-- The hull sphere `Σ_ρ(y) = {p : e_y(p) = ρ = D(y, p)}` (`= ∂H°_ρ(y)` for `ρ > 0`, E8). -/
def hullSphere (D : ContMetric d) (y : Rd d) (ρ : ℝ) : Set (Rd d) :=
  {p | escLevel D (cocompact (Rd d)) y p = ρ ∧ D.1 (y, p) = ρ}

/-- The Euclidean inner radius `in_x H = sup {ρ ≥ 0 : B^E_ρ(x) ⊆ H}`. -/
def inRad (x : Rd d) (H : Set (Rd d)) : ℝ :=
  sSup {ρ | 0 ≤ ρ ∧ Metric.ball x ρ ⊆ H}

/-- The Euclidean outer radius `out_x H = sup {|z − x| : z ∈ H}`. -/
def outRad (x : Rd d) (H : Set (Rd d)) : ℝ :=
  sSup ((fun z => ‖z - x‖) '' H)

variable {D : ContMetric d}

@[simp] theorem mem_hullOpen {y p : Rd d} {ρ : ℝ} :
    p ∈ hullOpen D y ρ ↔ escLevel D (cocompact (Rd d)) y p < ρ := Iff.rfl

@[simp] theorem mem_hullClosed {y p : Rd d} {ρ : ℝ} :
    p ∈ hullClosed D y ρ ↔ escLevel D (cocompact (Rd d)) y p ≤ ρ := Iff.rfl

@[simp] theorem mem_hullSphere {y p : Rd d} {ρ : ℝ} :
    p ∈ hullSphere D y ρ ↔ escLevel D (cocompact (Rd d)) y p = ρ ∧ D.1 (y, p) = ρ := Iff.rfl

/-! ### E7(c): elementary inclusions -/

theorem hullOpen_subset_hullClosed (y : Rd d) (ρ : ℝ) : hullOpen D y ρ ⊆ hullClosed D y ρ :=
  fun _ hp => (mem_hullOpen.1 hp).le

theorem hullClosed_subset_hullOpen {y : Rd d} {ρ ρ' : ℝ} (h : ρ < ρ') : hullClosed D y ρ ⊆ hullOpen D y ρ' :=
  fun _ hp => lt_of_le_of_lt hp h

theorem hullOpen_mono {y : Rd d} {ρ ρ' : ℝ} (h : ρ ≤ ρ') : hullOpen D y ρ ⊆ hullOpen D y ρ' :=
  fun _ hp => lt_of_lt_of_le hp h

theorem hullClosed_mono {y : Rd d} {ρ ρ' : ℝ} (h : ρ ≤ ρ') : hullClosed D y ρ ⊆ hullClosed D y ρ' :=
  fun _ hp => le_trans hp h

theorem hullSphere_subset_hullClosed (y : Rd d) (ρ : ℝ) : hullSphere D y ρ ⊆ hullClosed D y ρ :=
  fun _ hp => le_of_eq hp.1

theorem hullSphere_disjoint_hullOpen (y : Rd d) (ρ : ℝ) : Disjoint (hullSphere D y ρ) (hullOpen D y ρ) :=
  disjoint_left.2 fun _ hp hp' => (lt_irrefl ρ) (hp.1 ▸ hp')

/-- **E7(c)**: `B_ρ(y) ⊆ H°_ρ(y)`. -/
theorem ballD_subset_hullOpen (y : Rd d) (ρ : ℝ) : {z | D.1 (y, z) < ρ} ⊆ hullOpen D y ρ :=
  fun z hz => lt_of_le_of_lt (escLevel_le_metric D _ y z) hz

/-- **E7(c)**: `B̄_ρ(y) ⊆ H•_ρ(y)`. -/
theorem closedBallD_subset_hullClosed (y : Rd d) (ρ : ℝ) : {z | D.1 (y, z) ≤ ρ} ⊆ hullClosed D y ρ :=
  fun z hz => le_trans (escLevel_le_metric D _ y z) hz

theorem mem_hullOpen_self {y : Rd d} {ρ : ℝ} (hρ : 0 < ρ) : y ∈ hullOpen D y ρ := by
  simp [mem_hullOpen, escLevel_self, hρ]

theorem mem_hullClosed_self {y : Rd d} {ρ : ℝ} (hρ : 0 ≤ ρ) : y ∈ hullClosed D y ρ := by
  simp [mem_hullClosed, escLevel_self, hρ]

theorem hullSphere_subset_closedBallD (y : Rd d) (ρ : ℝ) : hullSphere D y ρ ⊆ {z | D.1 (y, z) ≤ ρ} :=
  fun _ hp => le_of_eq hp.2

/-! ### E7(d): change of centre -/

/-- **E7(d)**: `H°_ρ(x) ⊆ H°_{ρ'}(x')` when `ρ + D(x, x') ≤ ρ'`. -/
theorem hullOpen_subset_hullOpen_center {x x' : Rd d} {ρ ρ' : ℝ} (h : ρ + D.1 (x, x') ≤ ρ') :
    hullOpen D x ρ ⊆ hullOpen D x' ρ' := fun p hp => by
  have := escLevel_sub_le_center (D := D) (cocompact (Rd d)) x x' p
  simp only [mem_hullOpen] at hp ⊢
  linarith

/-- **E7(d)**: `H•_ρ(x) ⊆ H•_{ρ'}(x')` when `ρ + D(x, x') ≤ ρ'`. -/
theorem hullClosed_subset_hullClosed_center {x x' : Rd d} {ρ ρ' : ℝ} (h : ρ + D.1 (x, x') ≤ ρ') :
    hullClosed D x ρ ⊆ hullClosed D x' ρ' := fun p hp => by
  have := escLevel_sub_le_center (D := D) (cocompact (Rd d)) x x' p
  simp only [mem_hullClosed] at hp ⊢
  linarith

/-! ### E7(e) for hulls: comparison and scaling of metrics -/

/-- **E7(e)** for hulls: if `c D ≤ D'` (`c > 0`) then `H°^{D'}_ρ(y) ⊆ H°^D_{ρ/c}(y)`. -/
theorem hullOpen_subset_of_mul_le {D' : ContMetric d} {c : ℝ} (hc : 0 < c)
    (h : ∀ x z, c * D.1 (x, z) ≤ D'.1 (x, z)) (y : Rd d) (ρ : ℝ) :
    hullOpen D' y ρ ⊆ hullOpen D y (ρ / c) := fun p hp => by
  have h1 := escLevel_mul_le hc.le h (cocompact (Rd d)) y p
  simp only [mem_hullOpen] at hp ⊢
  rw [lt_div_iff₀ hc]
  linarith

/-- **E7(e)** for hulls: if `c D ≤ D'` (`c > 0`) then `H•^{D'}_ρ(y) ⊆ H•^D_{ρ/c}(y)`. -/
theorem hullClosed_subset_of_mul_le {D' : ContMetric d} {c : ℝ} (hc : 0 < c)
    (h : ∀ x z, c * D.1 (x, z) ≤ D'.1 (x, z)) (y : Rd d) (ρ : ℝ) :
    hullClosed D' y ρ ⊆ hullClosed D y (ρ / c) := fun p hp => by
  have h1 := escLevel_mul_le hc.le h (cocompact (Rd d)) y p
  simp only [mem_hullClosed] at hp ⊢
  rw [le_div_iff₀ hc]
  linarith

/-- **E7(e)** for hulls: if `D' ≤ C D` (`C ≥ 0`) then `H°^D_ρ(y) ⊆ H°^{D'}_{Cρ}(y)` (`C > 0`). -/
theorem hullOpen_subset_of_le_mul {D' : ContMetric d} {C : ℝ} (hC : 0 < C)
    (h : ∀ x z, D'.1 (x, z) ≤ C * D.1 (x, z)) (y : Rd d) (ρ : ℝ) :
    hullOpen D y ρ ⊆ hullOpen D' y (C * ρ) := fun p hp => by
  have h1 := escLevel_le_mul hC.le h (cocompact (Rd d)) y p
  simp only [mem_hullOpen] at hp ⊢
  nlinarith

/-- **E7(e)** for hulls: if `D' ≤ C D` (`C ≥ 0`) then `H•^D_ρ(y) ⊆ H•^{D'}_{Cρ}(y)`. -/
theorem hullClosed_subset_of_le_mul {D' : ContMetric d} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x z, D'.1 (x, z) ≤ C * D.1 (x, z)) (y : Rd d) (ρ : ℝ) :
    hullClosed D y ρ ⊆ hullClosed D' y (C * ρ) := fun p hp => by
  have h1 := escLevel_le_mul hC h (cocompact (Rd d)) y p
  simp only [mem_hullClosed] at hp ⊢
  nlinarith

/-- **E7(e)** for hulls: `H°^{λD}_{λρ}(y) = H°^D_ρ(y)` for `λ > 0`. -/
theorem hullOpen_smul {c : ℝ} (hc : 0 < c) (y : Rd d) (ρ : ℝ) :
    hullOpen (D.smul c hc) y (c * ρ) = hullOpen D y ρ := by
  ext p
  simp only [mem_hullOpen, escLevel_smul hc]
  exact mul_lt_mul_iff_of_pos_left hc

/-- **E7(e)** for hulls: `H•^{λD}_{λρ}(y) = H•^D_ρ(y)` for `λ > 0`. -/
theorem hullClosed_smul {c : ℝ} (hc : 0 < c) (y : Rd d) (ρ : ℝ) :
    hullClosed (D.smul c hc) y (c * ρ) = hullClosed D y ρ := by
  ext p
  simp only [mem_hullClosed, escLevel_smul hc]
  exact mul_le_mul_iff_of_pos_left hc

/-- **E7(e)** for hull spheres: `Σ^{λD}_{λρ}(y) = Σ^D_ρ(y)` for `λ > 0`. -/
theorem hullSphere_smul {c : ℝ} (hc : 0 < c) (y : Rd d) (ρ : ℝ) :
    hullSphere (D.smul c hc) y (c * ρ) = hullSphere D y ρ := by
  ext p
  simp only [mem_hullSphere, escLevel_smul hc, ContMetric.smul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_left_cancel₀ hc.ne' h1, mul_left_cancel₀ hc.ne' h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], by rw [h2]⟩

/-! ### E7(a), (b): growth of the escape level -/

variable (D) in
/-- **E7(a)**: `e_y(p) ≥ m` whenever `D(y, q) ≥ m` for all `q` with `|q − y| ≥ |p − y|` (the outward ray). -/
theorem le_escLevel_cocompact {y p : Rd d} {m : ℝ} (hm : ∀ q, ‖p - y‖ ≤ ‖q - y‖ → m ≤ D.1 (y, q)) :
    m ≤ escLevel D (cocompact (Rd d)) y p := by
  by_cases hpy : p = y
  · subst hpy
    have := hm p le_rfl
    rw [D.apply_self] at this
    exact this.trans (escLevel_nonneg D _ p p)
  have hpos : 0 < ‖p - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hpy)
  let γ : C(ℝ, Rd d) := ⟨fun t => y + (1 + t) • (p - y), by fun_prop⟩
  have hnorm : ∀ t : ℝ, ‖γ t - y‖ = |1 + t| * ‖p - y‖ := fun t => by
    simp only [γ, ContinuousMap.coe_mk, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hγ : γ ∈ escPaths (cocompact (Rd d)) p := by
    refine ⟨by simp [γ], ?_⟩
    rw [tendsto_cocompact_iff_norm y]
    simp only [hnorm]
    exact (tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).atTop_mul_const hpos
  refine le_trans ?_ (lev_le_escLevel D hγ)
  refine le_lev D fun t ht => hm _ ?_
  rw [hnorm, abs_of_nonneg (by linarith)]
  nlinarith

variable (D) in
/-- **E7(b)**, quantitative: for every `M` there is `R` with `e_y(p) > M` whenever `|p − y| ≥ R`. -/
theorem exists_lt_escLevel_of_norm_ge [ProperSpace D.Space] (y : Rd d) (M : ℝ) :
    ∃ R, ∀ p, R ≤ ‖p - y‖ → M < escLevel D (cocompact (Rd d)) y p := by
  obtain ⟨R, hR⟩ := exists_lt_metric_of_norm_ge D y (M + 1)
  refine ⟨R, fun p hp => ?_⟩
  have := le_escLevel_cocompact D (y := y) (p := p) (m := M + 1) fun q hq => (hR q (hp.trans hq)).le
  linarith

variable (D) in
/-- **E7(b)**: `e_y(p) → ∞` as `|p| → ∞`. -/
theorem tendsto_escLevel_cocompact [ProperSpace D.Space] (y : Rd d) :
    Tendsto (escLevel D (cocompact (Rd d)) y) (cocompact (Rd d)) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨R, hR⟩ := exists_lt_escLevel_of_norm_ge D y M
  have h := (tendsto_cocompact_iff_norm (γ := id) y).1 tendsto_id
  filter_upwards [h.eventually_ge_atTop R] with p hp
  exact (hR p hp).le

/-- An exterior lower bound of `D(y, ·)` puts the closed hull inside a Euclidean ball: if `D(y, q) ≥ m > ρ` whenever
`|q − y| ≥ R`, then `H•_ρ(y) ⊆ B^E_R(y)`. -/
theorem hullClosed_subset_ball {y : Rd d} {ρ m R : ℝ} (hρm : ρ < m)
    (h : ∀ q, R ≤ ‖q - y‖ → m ≤ D.1 (y, q)) : hullClosed D y ρ ⊆ Metric.ball y R := by
  intro p hp
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra hR
  push Not at hR
  have := le_escLevel_cocompact D (y := y) (p := p) (m := m) fun q hq => h q (hR.trans hq)
  exact absurd (this.trans hp) (not_le.2 hρm)

/-! ### E7(c): topology of the hulls -/

theorem isOpen_hullOpen (hL : D.IsLength) [ProperSpace D.Space] (y : Rd d) (ρ : ℝ) :
    IsOpen (hullOpen D y ρ) :=
  isOpen_lt (continuous_escLevel hL _ y) continuous_const

theorem isClosed_hullClosed (hL : D.IsLength) [ProperSpace D.Space] (y : Rd d) (ρ : ℝ) :
    IsClosed (hullClosed D y ρ) :=
  isClosed_le (continuous_escLevel hL _ y) continuous_const

theorem isBounded_hullClosed [ProperSpace D.Space] (y : Rd d) (ρ : ℝ) :
    Bornology.IsBounded (hullClosed D y ρ) := by
  obtain ⟨R, hR⟩ := exists_lt_escLevel_of_norm_ge D y ρ
  refine (Metric.isBounded_closedBall (x := y) (r := R)).subset fun p hp => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  exact absurd hp (not_le.2 (hR p (not_le.1 hlt).le))

theorem isBounded_hullOpen [ProperSpace D.Space] (y : Rd d) (ρ : ℝ) : Bornology.IsBounded (hullOpen D y ρ) :=
  (isBounded_hullClosed y ρ).subset (hullOpen_subset_hullClosed y ρ)

theorem isCompact_hullClosed (hL : D.IsLength) [ProperSpace D.Space] (y : Rd d) (ρ : ℝ) :
    IsCompact (hullClosed D y ρ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_hullClosed hL y ρ) (isBounded_hullClosed y ρ)

/-- For `d ≥ 1` the hulls are not the whole space. -/
theorem exists_notMem_hullClosed (hd : 0 < d) [ProperSpace D.Space] (y : Rd d) (ρ : ℝ) :
    ∃ q, q ∉ hullClosed D y ρ := by
  have := nontrivial_rd hd
  by_contra h
  push Not at h
  exact NormedSpace.unbounded_univ ℝ (Rd d)
    ((isBounded_hullClosed (D := D) y ρ).subset fun q _ => h q)

theorem isClosed_hullSphere (hL : D.IsLength) [ProperSpace D.Space] (y : Rd d) (ρ : ℝ) :
    IsClosed (hullSphere D y ρ) :=
  (isClosed_eq (continuous_escLevel hL _ y) continuous_const).inter
    (isClosed_eq (continuous_metric_left D y) continuous_const)

/-! ### E8: hull spheres -/

/-- **E8**: `frontier H°_ρ(y) = Σ_ρ(y)` for `ρ > 0`. -/
theorem frontier_hullOpen (hL : D.IsLength) [ProperSpace D.Space] (y : Rd d) {ρ : ℝ} (hρ : 0 < ρ) :
    frontier (hullOpen D y ρ) = hullSphere D y ρ := by
  ext p
  rw [(isOpen_hullOpen hL y ρ).frontier_eq]
  constructor
  · rintro ⟨hcl, hnot⟩
    have hfr : p ∈ frontier (hullOpen D y ρ) := by
      rw [(isOpen_hullOpen hL y ρ).frontier_eq]; exact ⟨hcl, hnot⟩
    have he : escLevel D (cocompact (Rd d)) y p = ρ := by
      have h := (continuous_escLevel hL (cocompact (Rd d)) y).frontier_preimage_subset (Iio ρ) hfr
      rwa [frontier_Iio, mem_preimage, mem_singleton_iff] at h
    refine ⟨he, le_antisymm ?_ (he ▸ escLevel_le_metric D _ y p)⟩
    by_contra hgt
    push Not at hgt
    have hev := eventually_escLevel_eq D (he ▸ hgt : escLevel D (cocompact (Rd d)) y p < D.1 (y, p))
    obtain ⟨q, hq, hqe⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually hev).exists
    rw [mem_hullOpen, hqe, he] at hq
    exact lt_irrefl _ hq
  · rintro ⟨he, hD⟩
    refine ⟨?_, fun h => lt_irrefl ρ (he ▸ h)⟩
    obtain ⟨P, hP0, -, hdy, -, -⟩ := exists_geodesicMap_descent hL p y
    have hLy : D.1 (p, y) = ρ := by rw [D.apply_comm]; exact hD
    have hlim : Tendsto P (𝓝[>] 0) (𝓝 p) := by
      have := P.continuous.continuousAt (x := 0)
      rw [ContinuousAt, hP0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
    have hs' : s ∈ Icc 0 (D.1 (p, y)) := by rw [hLy]; exact ⟨hs.1.le, hs.2.le⟩
    have h1 := escLevel_le_metric D (cocompact (Rd d)) y (P s)
    rw [hdy s hs', hLy] at h1
    show escLevel D (cocompact (Rd d)) y (P s) < ρ
    linarith [hs.1]

/-- **E8**: `Σ_ρ(y)` is compact. -/
theorem isCompact_hullSphere (hL : D.IsLength) [ProperSpace D.Space] (y : Rd d) (ρ : ℝ) :
    IsCompact (hullSphere D y ρ) :=
  (isCompact_closedBallD D y ρ).of_isClosed_subset (isClosed_hullSphere hL y ρ) (hullSphere_subset_closedBallD y ρ)

/-- **E8**: `Σ_ρ(y)` is nonempty for `ρ > 0` and `d ≥ 1`. -/
theorem hullSphere_nonempty (hd : 0 < d) (hL : D.IsLength) [ProperSpace D.Space] (y : Rd d) {ρ : ℝ}
    (hρ : 0 < ρ) : (hullSphere D y ρ).Nonempty := by
  rw [← frontier_hullOpen hL y hρ, nonempty_frontier_iff]
  refine ⟨⟨y, mem_hullOpen_self hρ⟩, fun huniv => ?_⟩
  obtain ⟨q, hq⟩ := exists_notMem_hullClosed (D := D) hd y ρ
  exact hq (hullOpen_subset_hullClosed y ρ (huniv ▸ mem_univ q))

/-- `Σ_ρ(y)` is bounded in `D.Space`. -/
theorem isBounded_image_hullSphere (y : Rd d) (ρ : ℝ) : Bornology.IsBounded (D.pt '' hullSphere D y ρ) :=
  isBounded_image_pt_of_subset D fun _ hz => le_of_eq hz.2

/-- **Lemma 2.1 (ii)** (blueprint A Node A2.L21): along a geodesic `P` from `y` to `o ∈ Σ_R(y)`, `e_y(P s) = s` for
`s ∈ [0, R]`; in particular the part of `P` between levels `r` and `R` lies in the band `{r ≤ e_y ≤ R}`. -/
theorem exists_geodesic_to_hullSphere (hL : D.IsLength) [ProperSpace D.Space] {y o : Rd d} {R : ℝ}
    (ho : o ∈ hullSphere D y R) :
    ∃ P : C(ℝ, Rd d), P 0 = y ∧ P R = o ∧ ∀ s ∈ Icc 0 R,
      D.1 (y, P s) = s ∧ escLevel D (cocompact (Rd d)) y (P s) = s := by
  obtain ⟨P, hP0, hP1, hPd, -, -⟩ := exists_geodesicMap D hL y o
  have hRo : D.1 (y, o) = R := ho.2
  rw [hRo] at hP1 hPd
  have hR0 : 0 ≤ R := hRo ▸ D.nonneg y o
  have hdy : ∀ s ∈ Icc 0 R, D.1 (y, P s) = s := fun s hs => by
    rw [← hP0, hPd 0 ⟨le_rfl, hR0⟩ s hs, sub_zero, abs_of_nonneg hs.1]
  refine ⟨P, hP0, hP1, fun s hs => ⟨hdy s hs, le_antisymm ?_ ?_⟩⟩
  · exact (escLevel_le_metric D _ y (P s)).trans_eq (hdy s hs)
  · have h := min_le_escLevel_of_continuousOn D (cocompact (Rd d)) y hs.2 P.continuous.continuousOn
      (m := s) fun s' hs' => (hdy s' ⟨hs.1.trans hs'.1, hs'.2⟩).ge.trans' hs'.1
    rw [hP1, ho.1, min_eq_left hs.2] at h
    exact h

/-! ### E9: separation by levels -/

/-- **E9**: if `e^F_y ≤ c` on `K` and `c < e^F_y(q)` (`c ≥ 0`), some `γ ∈ Path(q, F)` avoids `K` (for `t ≥ 0`). -/
theorem exists_escPath_avoiding {F : Filter (Rd d)} {y q : Rd d} {K : Set (Rd d)} {c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ k ∈ K, escLevel D F y k ≤ c) (hcq : c < escLevel D F y q) :
    ∃ γ ∈ escPaths F q, ∀ t, 0 ≤ t → γ t ∉ K := by
  obtain ⟨γ, hγ, hlt⟩ := exists_lev_gt D hc hcq
  refine ⟨γ, hγ, fun t ht hK' => ?_⟩
  have h1 := lev_le_escLevel_apply D (y := y) hγ ht
  have h2 := hK _ hK'
  linarith

/-- **E9**, second form: if `B_u(x) ⊆ {e^F_y < c}` and `e^F_y(q) ≥ c`, then `e^F_x(q) ≥ u`. -/
theorem le_escLevel_of_ball_subset (hL : D.IsLength) [ProperSpace D.Space] {F : Filter (Rd d)}
    {x y q : Rd d} {u c : ℝ} (hsub : ∀ z, D.1 (x, z) < u → escLevel D F y z < c)
    (hq : c ≤ escLevel D F y q) : u ≤ escLevel D F x q := by
  refine le_of_forall_lt fun u'' hu'' => ?_
  rcases lt_or_ge u'' 0 with hneg | hnn
  · exact hneg.trans_le (escLevel_nonneg D F x q)
  set u' := (u'' + u) / 2 with hu'
  have hu'u : u' < u := by rw [hu']; linarith
  have hu'' : u'' < u' := by rw [hu']; linarith
  set K := {z | D.1 (x, z) ≤ u'} with hKdef
  have hKc : IsCompact K := isCompact_closedBallD D x u'
  have hxK : x ∈ K := by
    show D.1 (x, x) ≤ u'
    rw [D.apply_self]; linarith
  obtain ⟨k₀, hk₀K, hk₀max⟩ := hKc.exists_isMaxOn ⟨x, hxK⟩ (continuous_escLevel hL F y).continuousOn
  have hk₀c : escLevel D F y k₀ < c := hsub k₀ (lt_of_le_of_lt hk₀K hu'u)
  obtain ⟨γ, hγ, hav⟩ := exists_escPath_avoiding (escLevel_nonneg D F y k₀)
    (fun k hk => hk₀max hk) (hk₀c.trans_le hq)
  have hlev : u' ≤ lev D x γ := le_lev D fun t ht => by
    have := hav t ht
    simp only [hKdef, mem_ofPred_eq, not_le] at this
    exact this.le
  exact hu''.trans_le (hlev.trans (lev_le_escLevel D hγ))

/-! ### E10: plateau propagation -/

/-- **E10 (plateau propagation)**, general form: on a preconnected set `S`, along a map `f` continuous on `S`, if
`D(y, f x) > c` on `S` and `e^F_y(f x₀) = c` for one `x₀ ∈ S`, then `e^F_y ∘ f ≡ c` on `S`. -/
theorem escLevel_eq_on_of_isPreconnected {X : Type*} [TopologicalSpace X] (hL : D.IsLength)
    [ProperSpace D.Space] {F : Filter (Rd d)} {y : Rd d} {S : Set X} (hS : IsPreconnected S) {f : X → Rd d}
    (hf : ContinuousOn f S) {x₀ : X} (hx₀ : x₀ ∈ S) {c : ℝ} (h0 : escLevel D F y (f x₀) = c)
    (hD : ∀ x ∈ S, c < D.1 (y, f x)) : ∀ x ∈ S, escLevel D F y (f x) = c := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  let g : S → Rd d := fun x => f x
  have hg : Continuous g := hf.domRestrict
  let A : Set S := {x | escLevel D F y (g x) = c}
  have hAc : IsClosed A := isClosed_eq ((continuous_escLevel hL F y).comp hg) continuous_const
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hlt : escLevel D F y (g x) < D.1 (y, g x) := by
      have : escLevel D F y (g x) = c := hx
      rw [this]; exact hD x x.2
    have hev := eventually_escLevel_eq D hlt
    have hev' := hg.continuousAt.eventually hev
    filter_upwards [hev'] with x' hx'
    show escLevel D F y (g x') = c
    rw [hx']; exact hx
  have hA : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨⟨x₀, hx₀⟩, h0⟩
  intro x hx
  have : (⟨x, hx⟩ : S) ∈ A := hA ▸ mem_univ _
  exact this

/-- **E10** on an interval: if `π` is continuous on `[a, b]`, `D(y, π t) > c` there and `e^F_y(π b) = c`, then
`e^F_y(π t) = c` on `[a, b]`. -/
theorem escLevel_eq_on_Icc (hL : D.IsLength) [ProperSpace D.Space] {F : Filter (Rd d)} {y : Rd d}
    {π : ℝ → Rd d} {a b c : ℝ} (hab : a ≤ b) (hπ : ContinuousOn π (Icc a b))
    (h1 : escLevel D F y (π b) = c) (hD : ∀ t ∈ Icc a b, c < D.1 (y, π t)) :
    ∀ t ∈ Icc a b, escLevel D F y (π t) = c :=
  escLevel_eq_on_of_isPreconnected hL isPreconnected_Icc hπ ⟨hab, le_rfl⟩ h1 hD

/-! ### Euclidean radii -/

theorem inRad_nonneg (x : Rd d) (H : Set (Rd d)) : 0 ≤ inRad x H :=
  Real.sSup_nonneg fun _ hρ => hρ.1

/-- A point outside `H` bounds its inner radius. -/
theorem inRad_le_of_notMem {x q : Rd d} {H : Set (Rd d)} (hq : q ∉ H) : inRad x H ≤ ‖q - x‖ := by
  refine Real.sSup_le (fun ρ hρ => ?_) (norm_nonneg _)
  by_contra hlt
  push Not at hlt
  exact hq (hρ.2 (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt))

theorem le_inRad {x q : Rd d} {H : Set (Rd d)} (hq : q ∉ H) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : Metric.ball x ρ ⊆ H) : ρ ≤ inRad x H :=
  le_csSup ⟨‖q - x‖, fun _ hρ' => by
    by_contra hlt
    push Not at hlt
    exact hq (hρ'.2 (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt))⟩ ⟨hρ, h⟩

theorem ball_subset_of_lt_inRad {x : Rd d} {H : Set (Rd d)} {ρ : ℝ} (h : ρ < inRad x H) :
    Metric.ball x ρ ⊆ H := by
  have hne : {ρ | 0 ≤ ρ ∧ Metric.ball x ρ ⊆ H}.Nonempty := ⟨0, le_rfl, by simp⟩
  obtain ⟨ρ', hρ', hlt⟩ := exists_lt_of_lt_csSup hne h
  exact (Metric.ball_subset_ball hlt.le).trans hρ'.2

theorem outRad_nonneg (x : Rd d) (H : Set (Rd d)) : 0 ≤ outRad x H :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)

theorem norm_sub_le_outRad {x z : Rd d} {H : Set (Rd d)} (hH : Bornology.IsBounded H) (hz : z ∈ H) :
    ‖z - x‖ ≤ outRad x H := by
  obtain ⟨r, hr⟩ := hH.subset_closedBall x
  refine le_csSup ⟨r, ?_⟩ (mem_image_of_mem _ hz)
  rintro _ ⟨w, hw, rfl⟩
  have := hr hw
  rwa [Metric.mem_closedBall, dist_eq_norm] at this

theorem outRad_le {x : Rd d} {H : Set (Rd d)} {r : ℝ} (hr : 0 ≤ r) (h : ∀ z ∈ H, ‖z - x‖ ≤ r) :
    outRad x H ≤ r :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hr

/-- For `ρ > 0` and `d ≥ 1`: `0 < in_x H°_ρ(x)`. -/
theorem inRad_hullOpen_pos (hd : 0 < d) (hL : D.IsLength) [ProperSpace D.Space] (x : Rd d) {ρ : ℝ}
    (hρ : 0 < ρ) : 0 < inRad x (hullOpen D x ρ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_hullOpen hL x ρ) x (mem_hullOpen_self hρ)
  obtain ⟨q, hq⟩ := exists_notMem_hullClosed (D := D) hd x ρ
  have hq' : q ∉ hullOpen D x ρ := fun h => hq (hullOpen_subset_hullClosed x ρ h)
  exact hε.trans_le (le_inRad hq' hε.le hball)

/-- `in_x H°_u(x) ≤ |q − x|` when `e_x(q) ≥ u`. -/
theorem inRad_hullOpen_le {x q : Rd d} {u : ℝ} (hq : u ≤ escLevel D (cocompact (Rd d)) x q) :
    inRad x (hullOpen D x u) ≤ ‖q - x‖ :=
  inRad_le_of_notMem fun h => absurd hq (not_le.2 h)

end ConformalDimension.Hull
