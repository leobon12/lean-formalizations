import ConformalDimension.Graph.Params
import ConformalDimension.Hull.Measurability

/-!
# The weights `σ`, `τ_k` and `v_j^{(b)}` (blueprint A §A8.1 (8.1), Node A8.L82; blueprint C §C.0.e; packet PA-2)

For `D : ContMetric d`, scales `r_j = R₀ α^j`, `u_j = R₀ α^{j−1+ζ}` (`Hull.rScale`, `Hull.uScale`):

* `sigmaW D α ζ R₀ j x = σ(x, j)` **(8.1)**: `min(1, diam_E B_{4r_j}(x) / in_x H°_{u_j}(x))` if `F̃(x, j)`, else `1`
  (`B_ρ(x) = {y : D(x, y) < ρ}`, Euclidean diameter); facts `0 ≤ σ ≤ 1`, the formula when `σ < 1`;
* `tauW D α ζ η R₀ k j x = τ_k(x, j) = min(1, η + 2 sup_{D(x,y) ≤ k r_j} σ(y, j))`;
* `FStarB D α ζ R₀ b j x = F_*^{(b)}(x, j)`: `Leb{v ∈ [3b r_{j−1}/16, r_{j−1}/4] : diam_D Σ_v(x) > 32 b u_j} > 0`;
  `F_*^{(1)} = Hull.FStar` (`fStarB_one_iff`); measurable in `x` (`measurableSet_fStarB`);
* `vWeight D α ζ η R₀ b j x = v_j^{(b)}(D, x; R₀) = min(1, η + 128 out_x H•_{64 b r_j}(x) / in_x H°_{u_j/2}(x)
  + 2·1[¬F_*^{(b)}(x, j)])` (blueprint C §C.0.e; the paper's `v_j` of (5.1) is `b = 1`, `R₀ = 1`); measurable in `x`
  (`measurable_vWeight`); bounds `η ≤ v ≤ 1`;
* monotonicity used by part C (blueprint C §C.7.3.4 (iii)): `out_x H•_ρ(x)` increases and `in_x H°_ρ(x)` increases in
  `ρ`; `F_*^{(b)}` gets harder as `b` grows; `v^{(b)}` increases in `b` (`vWeight_mono_b`); the three-term comparison
  `vWeight_le_vWeight`; the scaling of the boundary event (`not_fStarB_of_scaled`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ}

/-! ### Definitions -/

open Classical in
/-- **(8.1)** The weight `σ(x, j) = min(1, diam_E B_{4r_j}(x) / in_x H°_{u_j}(x))` if `F̃(x, j)`, and `σ(x, j) = 1`
otherwise. Here `B_ρ(x) = {y : D(x, y) < ρ}` is the open `D`-ball, `diam_E` the Euclidean diameter, `r_j = R₀ α^j`,
`u_j = R₀ α^{j−1+ζ}` (the paper's case is `R₀ = 1`). -/
def sigmaW (D : ContMetric d) (α ζ R₀ : ℝ) (j : ℤ) (x : Rd d) : ℝ :=
  if FTilde D α ζ R₀ j x then
    min 1 (Metric.diam {y | D.1 (x, y) < 4 * rScale α R₀ j} / inRad x (hullOpen D x (uScale α ζ R₀ j)))
  else 1

/-- `τ_k(x, j) = min(1, η + 2 sup_{D(x,y) ≤ k r_j} σ(y, j))` (blueprint A Node A8.L82). -/
def tauW (D : ContMetric d) (α ζ η R₀ k : ℝ) (j : ℤ) (x : Rd d) : ℝ :=
  min 1 (η + 2 * sSup (sigmaW D α ζ R₀ j '' {y | D.1 (x, y) ≤ k * rScale α R₀ j}))

/-- `F_*^{(b)}(x, j)`: `Leb{v ∈ [3b r_{j−1}/16, r_{j−1}/4] : diam_D Σ_v(x) > 32 b u_j} > 0` (blueprint C §C.0.e;
`b = 1` is `Hull.FStar`, the paper's (2.1)). -/
def FStarB (D : ContMetric d) (α ζ R₀ b : ℝ) (j : ℤ) (x : Rd d) : Prop :=
  0 < volume (Icc (3 * b * rScale α R₀ (j - 1) / 16) (rScale α R₀ (j - 1) / 4) ∩
    bigSphereRadii D x (32 * b * uScale α ζ R₀ j))

open Classical in
/-- The formula `min(1, η + 128 U / V + 2·1[¬F])` of (5.1). -/
def vFormula (η U V : ℝ) (F : Prop) : ℝ :=
  min 1 (η + 128 * U / V + 2 * (if F then 0 else 1))

/-- **(5.1)**, general form of blueprint C §C.0.e: `v_j^{(b)}(D, x; R₀) = min(1, η + 128 out_x H•_{64 b r_j}(x) /
in_x H°_{u_j/2}(x) + 2·1[¬F_*^{(b)}(x, j)])`. The paper's `v_j(x)` is `vWeight D α ζ η 1 1 j x`. -/
def vWeight (D : ContMetric d) (α ζ η R₀ b : ℝ) (j : ℤ) (x : Rd d) : ℝ :=
  vFormula η (outRad x (hullClosed D x (64 * b * rScale α R₀ j))) (inRad x (hullOpen D x (uScale α ζ R₀ j / 2)))
    (FStarB D α ζ R₀ b j x)

/-! ### Small real-analysis helpers -/

/-- `a ≤ b` from `c ≤ b` for every `c ∈ [0, a)` (and `b ≥ 0`). -/
theorem le_of_forall_nonneg_lt_le {a b : ℝ} (hb : 0 ≤ b) (h : ∀ c, 0 ≤ c → c < a → c ≤ b) : a ≤ b := by
  refine le_of_forall_lt fun c hc => ?_
  rcases lt_or_ge c 0 with hneg | hnn
  · exact hneg.trans_le hb
  · have := h ((c + a) / 2) (by linarith) (by linarith)
    linarith

/-- Two distinct points of `ℝ^d` force `0 < d`. -/
theorem pos_of_ne {x y : Rd d} (h : x ≠ y) : 0 < d := by
  have h' : 0 < Module.finrank ℝ (Rd d) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨x - y, sub_ne_zero.2 h⟩
  rwa [finrank_euclideanSpace_fin] at h'

/-! ### `D`-balls -/

/-- Open `D`-balls are Euclidean-bounded when `(ℝ^d, D)` is proper. -/
theorem isBounded_ballD (D : ContMetric d) [ProperSpace D.Space] (x : Rd d) (ρ : ℝ) :
    Bornology.IsBounded {y | D.1 (x, y) < ρ} :=
  (isBounded_closedBallD D x ρ).subset fun y (hy : D.1 (x, y) < ρ) => show D.1 (x, y) ≤ ρ from hy.le

/-- **A8.SIG**: `diam_E B_ρ(x) ∈ (0, ∞)` for `ρ > 0`, `d ≥ 1` (finiteness is `isBounded_ballD`). -/
theorem diam_ballD_pos (hd : 0 < d) (D : ContMetric d) [ProperSpace D.Space] (x : Rd d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < Metric.diam {y | D.1 (x, y) < ρ} := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_metric_lt D x hρ)
  have := nontrivial_rd hd
  obtain ⟨v, hv⟩ := exists_ne (0 : Rd d)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set z := x + (ε / 2 / ‖v‖) • v with hz
  have hdz : dist z x = ε / 2 := by
    rw [hz, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hε) hvn), div_mul_cancel₀ _ hvn.ne']
  have hzmem : z ∈ {y | D.1 (x, y) < ρ} := hball (by rw [hdz]; linarith)
  have hxmem : x ∈ {y | D.1 (x, y) < ρ} := by
    show D.1 (x, x) < ρ
    rw [D.apply_self]; exact hρ
  have h := Metric.dist_le_diam_of_mem (isBounded_ballD D x ρ) hzmem hxmem
  linarith

/-- Two open `D`-balls of radius `ρ` whose centres are `< 2ρ` apart overlap (a geodesic midpoint; needs (SH)). -/
theorem exists_mid_of_lt (D : ContMetric d) (hL : D.IsLength) [ProperSpace D.Space] {x y : Rd d} {ρ : ℝ}
    (h : D.1 (x, y) < 2 * ρ) : ∃ m, D.1 (x, m) < ρ ∧ D.1 (y, m) < ρ := by
  obtain ⟨P, hP0, hP1, hPd, -, -⟩ := exists_geodesicMap D hL x y
  set L := D.1 (x, y) with hLdef
  have hL0 : 0 ≤ L := D.nonneg x y
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  refine ⟨P (L / 2), ?_, ?_⟩
  · rw [← hP0, hPd 0 ⟨le_rfl, hL0⟩ (L / 2) hmid, sub_zero, abs_of_nonneg (by linarith)]
    linarith
  · conv_lhs => rw [← hP1]
    rw [hPd L ⟨hL0, le_rfl⟩ (L / 2) hmid, abs_of_nonpos (by linarith)]
    linarith

/-! ### `σ` (8.1) -/

variable {D : ContMetric d} {α ζ η R₀ : ℝ} {j : ℤ}

theorem sigmaW_of_fTilde {x : Rd d} (h : FTilde D α ζ R₀ j x) :
    sigmaW D α ζ R₀ j x =
      min 1 (Metric.diam {y | D.1 (x, y) < 4 * rScale α R₀ j} / inRad x (hullOpen D x (uScale α ζ R₀ j))) := by
  simp only [sigmaW, h, ↓reduceIte]

theorem sigmaW_of_not_fTilde {x : Rd d} (h : ¬FTilde D α ζ R₀ j x) : sigmaW D α ζ R₀ j x = 1 := by
  simp only [sigmaW, h, ↓reduceIte]

/-- **A8.SIG**: `σ ≤ 1`. -/
theorem sigmaW_le_one (x : Rd d) : sigmaW D α ζ R₀ j x ≤ 1 := by
  by_cases h : FTilde D α ζ R₀ j x
  · rw [sigmaW_of_fTilde h]; exact min_le_left _ _
  · rw [sigmaW_of_not_fTilde h]

/-- **A8.SIG**: `0 ≤ σ`. -/
theorem sigmaW_nonneg (x : Rd d) : 0 ≤ sigmaW D α ζ R₀ j x := by
  by_cases h : FTilde D α ζ R₀ j x
  · rw [sigmaW_of_fTilde h]
    exact le_min zero_le_one (div_nonneg Metric.diam_nonneg (inRad_nonneg _ _))
  · rw [sigmaW_of_not_fTilde h]; exact zero_le_one

/-- `σ(x, j) < 1` forces `F̃(x, j)`. -/
theorem fTilde_of_sigmaW_lt_one {x : Rd d} (h : sigmaW D α ζ R₀ j x < 1) : FTilde D α ζ R₀ j x := by
  by_contra hF
  rw [sigmaW_of_not_fTilde hF] at h
  exact lt_irrefl _ h

/-- If `σ(x, j) < 1` then `σ(x, j) = diam_E B_{4r_j}(x) / in_x H°_{u_j}(x)`. -/
theorem sigmaW_eq_of_lt_one {x : Rd d} (h : sigmaW D α ζ R₀ j x < 1) :
    sigmaW D α ζ R₀ j x =
      Metric.diam {y | D.1 (x, y) < 4 * rScale α R₀ j} / inRad x (hullOpen D x (uScale α ζ R₀ j)) := by
  have hF := fTilde_of_sigmaW_lt_one h
  rw [sigmaW_of_fTilde hF] at h ⊢
  exact min_eq_right ((min_lt_iff.1 h).resolve_left (lt_irrefl 1)).le

/-! ### `τ_k` -/

theorem sSup_sigmaW_nonneg (S : Set (Rd d)) : 0 ≤ sSup (sigmaW D α ζ R₀ j '' S) :=
  Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact sigmaW_nonneg y)

theorem sSup_sigmaW_le_one (S : Set (Rd d)) : sSup (sigmaW D α ζ R₀ j '' S) ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨y, -, rfl⟩; exact sigmaW_le_one y) zero_le_one

theorem bddAbove_sigmaW (S : Set (Rd d)) : BddAbove (sigmaW D α ζ R₀ j '' S) :=
  ⟨1, by rintro _ ⟨y, -, rfl⟩; exact sigmaW_le_one y⟩

theorem sigmaW_le_sSup {S : Set (Rd d)} {y : Rd d} (hy : y ∈ S) :
    sigmaW D α ζ R₀ j y ≤ sSup (sigmaW D α ζ R₀ j '' S) :=
  le_csSup (bddAbove_sigmaW S) (mem_image_of_mem _ hy)

theorem sSup_sigmaW_mono {S T : Set (Rd d)} (h : S ⊆ T) :
    sSup (sigmaW D α ζ R₀ j '' S) ≤ sSup (sigmaW D α ζ R₀ j '' T) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, image_empty, Real.sSup_empty]; exact sSup_sigmaW_nonneg T
  · exact csSup_le_csSup (bddAbove_sigmaW T) (hS.image _) (image_mono h)

theorem tauW_le_one (k : ℝ) (x : Rd d) : tauW D α ζ η R₀ k j x ≤ 1 := min_le_left _ _

theorem eta_le_tauW (hη1 : η ≤ 1) (k : ℝ) (x : Rd d) : η ≤ tauW D α ζ η R₀ k j x :=
  le_min hη1 (le_add_of_nonneg_right (mul_nonneg zero_le_two (sSup_sigmaW_nonneg _)))

/-- `τ_k(x, j) ≥ min(1, η + 2σ(y, j))` for every `y` with `D(x, y) ≤ k r_j`. -/
theorem min_le_tauW {k : ℝ} {x y : Rd d} (hy : D.1 (x, y) ≤ k * rScale α R₀ j) :
    min 1 (η + 2 * sigmaW D α ζ R₀ j y) ≤ tauW D α ζ η R₀ k j x :=
  min_le_min_left 1 (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sigmaW_le_sSup (S := {y | D.1 (x, y) ≤ k * rScale α R₀ j}) hy) zero_le_two))

/-- `τ` increases with the sup-set. -/
theorem tauW_le_tauW {k k' : ℝ} {x x' : Rd d}
    (h : {y | D.1 (x, y) ≤ k * rScale α R₀ j} ⊆ {y | D.1 (x', y) ≤ k' * rScale α R₀ j}) :
    tauW D α ζ η R₀ k j x ≤ tauW D α ζ η R₀ k' j x' :=
  min_le_min_left 1 (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sSup_sigmaW_mono h) zero_le_two))

/-! ### `F_*^{(b)}` -/

/-- The reduction `F_*^{(1)} = F_*` (the paper's (2.1), PA-1's `Hull.FStar`). -/
theorem fStarB_one_iff {x : Rd d} : FStarB D α ζ R₀ 1 j x ↔ FStar D α ζ R₀ j x := by
  simp only [FStarB, FStar, mul_one]

/-- `F_*^{(b)}` gets harder as `b` grows. -/
theorem FStarB.mono {b b' : ℝ} (hα : 0 < α) (hR₀ : 0 ≤ R₀) (hbb : b ≤ b') {x : Rd d}
    (h : FStarB D α ζ R₀ b' j x) : FStarB D α ζ R₀ b j x := by
  have hr : 0 ≤ rScale α R₀ (j - 1) := mul_nonneg hR₀ (Real.rpow_nonneg hα.le _)
  have hu : 0 ≤ uScale α ζ R₀ j := mul_nonneg hR₀ (Real.rpow_nonneg hα.le _)
  refine lt_of_lt_of_le h (measure_mono fun v hv => ⟨⟨?_, hv.1.2⟩, ?_⟩)
  · have h1 := hv.1.1
    have : 3 * b * rScale α R₀ (j - 1) ≤ 3 * b' * rScale α R₀ (j - 1) := by nlinarith
    linarith
  · have h2 : 32 * b' * uScale α ζ R₀ j < dDiam D (hullSphere D x v) := hv.2
    show 32 * b * uScale α ζ R₀ j < dDiam D (hullSphere D x v)
    have : 32 * b * uScale α ζ R₀ j ≤ 32 * b' * uScale α ζ R₀ j := by nlinarith
    linarith

/-- `{x : F_*^{(b)}(x, j)}` is Borel (fixed `D` with (SH)). -/
theorem measurableSet_fStarB (hL : D.IsLength) [ProperSpace D.Space] (α ζ R₀ b : ℝ) (j : ℤ) :
    MeasurableSet {x : Rd d | FStarB D α ζ R₀ b j x} :=
  measurableSet_lt measurable_const (measurable_volume_bigSphereRadii hL measurableSet_Icc _)

/-- **Scaling of the boundary event** (blueprint C §C.7.3.4 (iii)). Let `Λ > 0` and suppose that on the `D₀`-interval
`v ∈ [3b₀ r⁰_{j−1}/16, r⁰_{j−1}/4]` the hull spheres compare as `diam_{D₁} Σ^{D₁}_{Λv}(x₁) ≤ Λ diam_{D₀} Σ^{D₀}_v(x₀)`.
If `Λ b₀ R₀ ≤ b₁ R₁` and `R₁ ≤ Λ R₀`, then `¬F_*^{(b₀)}` for `(D₀, x₀, R₀)` implies `¬F_*^{(b₁)}` for `(D₁, x₁, R₁)`. -/
theorem not_fStarB_of_scaled {D₀ D₁ : ContMetric d} {x₀ x₁ : Rd d} {R₁ b₀ b₁ Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ)
    (h₀ : ¬FStarB D₀ α ζ R₀ b₀ j x₀) (hlo : Λ * b₀ * R₀ ≤ b₁ * R₁) (hhi : R₁ ≤ Λ * R₀)
    (hdiam : ∀ v ∈ Icc (3 * b₀ * rScale α R₀ (j - 1) / 16) (rScale α R₀ (j - 1) / 4),
      dDiam D₁ (hullSphere D₁ x₁ (Λ * v)) ≤ Λ * dDiam D₀ (hullSphere D₀ x₀ v)) :
    ¬FStarB D₁ α ζ R₁ b₁ j x₁ := by
  have hp : 0 < α ^ ((j - 1 : ℤ) : ℝ) := Real.rpow_pos_of_pos hα _
  have hq : 0 < α ^ ((j : ℝ) - 1 + ζ) := Real.rpow_pos_of_pos hα _
  simp only [FStarB, not_lt, nonpos_iff_eq_zero] at h₀ ⊢
  set S₀ := Icc (3 * b₀ * rScale α R₀ (j - 1) / 16) (rScale α R₀ (j - 1) / 4) ∩
    bigSphereRadii D₀ x₀ (32 * b₀ * uScale α ζ R₀ j) with hS₀
  have hsub : Icc (3 * b₁ * rScale α R₁ (j - 1) / 16) (rScale α R₁ (j - 1) / 4) ∩
      bigSphereRadii D₁ x₁ (32 * b₁ * uScale α ζ R₁ j) ⊆ (fun v => Λ⁻¹ * v) ⁻¹' S₀ := by
    rintro v ⟨⟨hv1, hv2⟩, hv3⟩
    have hv3' : 32 * b₁ * uScale α ζ R₁ j < dDiam D₁ (hullSphere D₁ x₁ v) := hv3
    simp only [rScale, uScale] at hv1 hv2 hv3' ⊢
    have hlo' : Λ * b₀ * (R₀ * α ^ ((j - 1 : ℤ) : ℝ)) ≤ b₁ * (R₁ * α ^ ((j - 1 : ℤ) : ℝ)) := by
      nlinarith
    have hhi' : R₁ * α ^ ((j - 1 : ℤ) : ℝ) ≤ Λ * (R₀ * α ^ ((j - 1 : ℤ) : ℝ)) := by nlinarith
    have hlo'' : Λ * (32 * b₀ * (R₀ * α ^ ((j : ℝ) - 1 + ζ))) ≤ 32 * b₁ * (R₁ * α ^ ((j : ℝ) - 1 + ζ)) := by
      nlinarith
    have hΛv : Λ * (Λ⁻¹ * v) = v := by field_simp
    have hmem : Λ⁻¹ * v ∈ Icc (3 * b₀ * (R₀ * α ^ ((j - 1 : ℤ) : ℝ)) / 16) (R₀ * α ^ ((j - 1 : ℤ) : ℝ) / 4) := by
      constructor
      · rw [le_inv_mul_iff₀ hΛ]; linarith
      · rw [inv_mul_le_iff₀ hΛ]; linarith
    refine ⟨hmem, ?_⟩
    have hd := hdiam (Λ⁻¹ * v) (by simpa only [rScale] using hmem)
    rw [hΛv] at hd
    show 32 * b₀ * (R₀ * α ^ ((j : ℝ) - 1 + ζ)) < dDiam D₀ (hullSphere D₀ x₀ (Λ⁻¹ * v))
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_left hle hΛ.le
    linarith
  refine le_antisymm ?_ zero_le
  calc volume (Icc (3 * b₁ * rScale α R₁ (j - 1) / 16) (rScale α R₁ (j - 1) / 4) ∩
        bigSphereRadii D₁ x₁ (32 * b₁ * uScale α ζ R₁ j))
      ≤ volume ((fun v => Λ⁻¹ * v) ⁻¹' S₀) := measure_mono hsub
    _ = 0 := by rw [Real.volume_preimage_mul_left (inv_ne_zero hΛ.ne'), h₀, mul_zero]

/-! ### `v_j^{(b)}` -/

theorem vFormula_le_one (η U V : ℝ) (F : Prop) : vFormula η U V F ≤ 1 := min_le_left _ _

theorem le_vFormula {η U V : ℝ} (hη1 : η ≤ 1) (hU : 0 ≤ U) (hV : 0 ≤ V) (F : Prop) : η ≤ vFormula η U V F := by
  classical
  unfold vFormula
  refine le_min hη1 ?_
  have h1 : 0 ≤ 128 * U / V := div_nonneg (by linarith) hV
  have h2 : (0 : ℝ) ≤ 2 * (if F then 0 else 1) := by split_ifs <;> norm_num
  linarith

theorem vFormula_nonneg {η U V : ℝ} (hη : 0 ≤ η) (hU : 0 ≤ U) (hV : 0 ≤ V) (F : Prop) : 0 ≤ vFormula η U V F := by
  classical
  unfold vFormula
  refine le_min zero_le_one ?_
  have h1 : 0 ≤ 128 * U / V := div_nonneg (by linarith) hV
  have h2 : (0 : ℝ) ≤ 2 * (if F then 0 else 1) := by split_ifs <;> norm_num
  linarith

theorem vFormula_of_not {η U V : ℝ} (hη : 0 ≤ η) (hU : 0 ≤ U) (hV : 0 ≤ V) {F : Prop} (hF : ¬F) :
    vFormula η U V F = 1 := by
  classical
  unfold vFormula
  refine min_eq_left ?_
  have h1 : 0 ≤ 128 * U / V := div_nonneg (by linarith) hV
  simp only [hF, ↓reduceIte]
  linarith

theorem vFormula_of {η U V : ℝ} {F : Prop} (hF : F) : vFormula η U V F = min 1 (η + 128 * U / V) := by
  classical
  unfold vFormula
  simp only [hF, ↓reduceIte, mul_zero, add_zero]

/-- The three terms of `v` are monotone: `U ↑`, `U/V ↑`, `F ↓`. -/
theorem vFormula_mono {η U V U' V' : ℝ} {F F' : Prop} (hUV : U / V ≤ U' / V') (hF : F' → F) :
    vFormula η U V F ≤ vFormula η U' V' F' := by
  classical
  unfold vFormula
  refine min_le_min_left 1 ?_
  have h1 : 128 * U / V ≤ 128 * U' / V' := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hUV (by norm_num)
  have h2 : (if F then (0 : ℝ) else 1) ≤ if F' then 0 else 1 := by
    by_cases hF' : F'
    · simp only [hF', hF hF', ↓reduceIte, le_refl]
    · simp only [hF', ↓reduceIte]; split_ifs <;> norm_num
  linarith

theorem vWeight_le_one (b : ℝ) (x : Rd d) : vWeight D α ζ η R₀ b j x ≤ 1 := vFormula_le_one _ _ _ _

/-- `η ≤ v_j^{(b)}` (for `η ≤ 1`). -/
theorem eta_le_vWeight (hη1 : η ≤ 1) (b : ℝ) (x : Rd d) : η ≤ vWeight D α ζ η R₀ b j x :=
  le_vFormula hη1 (outRad_nonneg _ _) (inRad_nonneg _ _) _

theorem vWeight_nonneg (hη : 0 ≤ η) (b : ℝ) (x : Rd d) : 0 ≤ vWeight D α ζ η R₀ b j x :=
  vFormula_nonneg hη (outRad_nonneg _ _) (inRad_nonneg _ _) _

/-- `v_j^{(b)}(x) = 1` when `F_*^{(b)}(x, j)` fails. -/
theorem vWeight_eq_one_of_not (hη : 0 ≤ η) {b : ℝ} {x : Rd d} (h : ¬FStarB D α ζ R₀ b j x) :
    vWeight D α ζ η R₀ b j x = 1 :=
  vFormula_of_not hη (outRad_nonneg _ _) (inRad_nonneg _ _) h

/-- `v_j^{(b)}(x) = min(1, η + 128 out/in)` when `F_*^{(b)}(x, j)` holds. -/
theorem vWeight_of_fStarB {b : ℝ} {x : Rd d} (h : FStarB D α ζ R₀ b j x) :
    vWeight D α ζ η R₀ b j x = min 1 (η + 128 * outRad x (hullClosed D x (64 * b * rScale α R₀ j)) /
      inRad x (hullOpen D x (uScale α ζ R₀ j / 2))) :=
  vFormula_of h

/-- The paper's `v_j` (`b = 1`) written with PA-1's `F_*` (reduction `F_*^{(1)} = F_*`). -/
theorem vWeight_one_eq (x : Rd d) :
    vWeight D α ζ η R₀ 1 j x = vFormula η (outRad x (hullClosed D x (64 * rScale α R₀ j)))
      (inRad x (hullOpen D x (uScale α ζ R₀ j / 2))) (FStar D α ζ R₀ j x) := by
  simp only [vWeight, mul_one]
  congr 1
  exact propext fStarB_one_iff

/-- **Measurability of `v_j^{(b)}` in `x`** (fixed `D` with (SH), `d ≥ 1`). -/
theorem measurable_vWeight (hd : 0 < d) (hL : D.IsLength) [ProperSpace D.Space] (α ζ η R₀ b : ℝ) (j : ℤ) :
    Measurable (vWeight D α ζ η R₀ b j) := by
  classical
  have h1 : Measurable fun x : Rd d => outRad x (hullClosed D x (64 * b * rScale α R₀ j)) := by
    have h := (measurable_outRad_hullClosed (D := D) hL).comp (measurable_id.prodMk
      (measurable_const (a := 64 * b * rScale α R₀ j)) : Measurable fun x : Rd d => (x, 64 * b * rScale α R₀ j))
    exact h
  have h2 : Measurable fun x : Rd d => inRad x (hullOpen D x (uScale α ζ R₀ j / 2)) := by
    have h := (measurable_inRad_hullOpen (D := D) hd hL).comp (measurable_id.prodMk
      (measurable_const (a := uScale α ζ R₀ j / 2)) : Measurable fun x : Rd d => (x, uScale α ζ R₀ j / 2))
    exact h
  have h3 : Measurable fun x : Rd d => if FStarB D α ζ R₀ b j x then (0 : ℝ) else 1 :=
    Measurable.ite (measurableSet_fStarB hL α ζ R₀ b j) measurable_const measurable_const
  have h := (measurable_const (a := (1 : ℝ))).min (((measurable_const (a := η)).add
    (((measurable_const (a := (128 : ℝ))).mul h1).div h2)).add ((measurable_const (a := (2 : ℝ))).mul h3))
  unfold vWeight vFormula
  exact h

/-! ### Monotonicity of the radii and of `v` (blueprint C §C.7.3.4 (iii)) -/

/-- `out_x` is monotone in the set (the larger set bounded). -/
theorem outRad_mono {x : Rd d} {H H' : Set (Rd d)} (h : H ⊆ H') (hH' : Bornology.IsBounded H') :
    outRad x H ≤ outRad x H' :=
  outRad_le (outRad_nonneg x H') fun _ hz => norm_sub_le_outRad hH' (h hz)

/-- `in_x` is monotone in the set (the larger set not everything). -/
theorem inRad_mono {x q : Rd d} {H H' : Set (Rd d)} (h : H ⊆ H') (hq : q ∉ H') : inRad x H ≤ inRad x H' :=
  Real.sSup_le (fun _ hρ => le_inRad hq hρ.1 (hρ.2.trans h)) (inRad_nonneg x H')

/-- `ρ ↦ out_x H•_ρ(x)` is nondecreasing. -/
theorem outRad_hullClosed_mono [ProperSpace D.Space] (x : Rd d) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    outRad x (hullClosed D x ρ) ≤ outRad x (hullClosed D x ρ') :=
  outRad_mono (hullClosed_mono h) (isBounded_hullClosed x ρ')

/-- `ρ ↦ in_x H°_ρ(x)` is nondecreasing (`d ≥ 1`). -/
theorem inRad_hullOpen_mono (hd : 0 < d) [ProperSpace D.Space] (x : Rd d) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    inRad x (hullOpen D x ρ) ≤ inRad x (hullOpen D x ρ') := by
  obtain ⟨q, hq⟩ := exists_notMem_hullClosed (D := D) hd x ρ'
  exact inRad_mono (hullOpen_mono h) fun h' => hq (hullOpen_subset_hullClosed x ρ' h')

/-- `v_j^{(b)}` is nondecreasing in the multiplier `b ≥ 0`. -/
theorem vWeight_mono_b [ProperSpace D.Space] (hα : 0 < α) (hR₀ : 0 ≤ R₀) {b b' : ℝ} (hbb : b ≤ b')
    (x : Rd d) : vWeight D α ζ η R₀ b j x ≤ vWeight D α ζ η R₀ b' j x := by
  have hr : 0 ≤ rScale α R₀ j := mul_nonneg hR₀ (Real.rpow_nonneg hα.le _)
  refine vFormula_mono (div_le_div_of_nonneg_right ?_ (inRad_nonneg _ _)) (FStarB.mono hα hR₀ hbb)
  exact outRad_hullClosed_mono x (by nlinarith)

/-- **Three-term comparison** (blueprint C §C.7.3.4 (iii)): a larger outer radius, a smaller (positive) inner radius
and a harder boundary event give a larger `v`. -/
theorem vWeight_le_vWeight {D₀ D₁ : ContMetric d} {x₀ x₁ : Rd d} {R₁ b₀ b₁ : ℝ}
    (hout : outRad x₀ (hullClosed D₀ x₀ (64 * b₀ * rScale α R₀ j)) ≤
      outRad x₁ (hullClosed D₁ x₁ (64 * b₁ * rScale α R₁ j)))
    (hin : inRad x₁ (hullOpen D₁ x₁ (uScale α ζ R₁ j / 2)) ≤ inRad x₀ (hullOpen D₀ x₀ (uScale α ζ R₀ j / 2)))
    (hin₁ : 0 < inRad x₁ (hullOpen D₁ x₁ (uScale α ζ R₁ j / 2)))
    (hF : FStarB D₁ α ζ R₁ b₁ j x₁ → FStarB D₀ α ζ R₀ b₀ j x₀) :
    vWeight D₀ α ζ η R₀ b₀ j x₀ ≤ vWeight D₁ α ζ η R₁ b₁ j x₁ := by
  refine vFormula_mono ?_ hF
  calc outRad x₀ (hullClosed D₀ x₀ (64 * b₀ * rScale α R₀ j)) / inRad x₀ (hullOpen D₀ x₀ (uScale α ζ R₀ j / 2))
      ≤ outRad x₀ (hullClosed D₀ x₀ (64 * b₀ * rScale α R₀ j)) / inRad x₁ (hullOpen D₁ x₁ (uScale α ζ R₁ j / 2)) :=
        div_le_div_of_nonneg_left (outRad_nonneg _ _) hin₁ hin
    _ ≤ _ := div_le_div_of_nonneg_right hout hin₁.le

/-- **Three-term comparison from hull inclusions** (same centre `x`; blueprint C §C.7.3.4 (iii)): if
`H•^{D₀}_{64b₀r⁰_j}(x) ⊆ H•^{D₁}_{64b₁r¹_j}(x)`, `H°^{D₁}_{u¹_j/2}(x) ⊆ H°^{D₀}_{u⁰_j/2}(x)` and
`F_*^{(b₁)}(D₁) ⇒ F_*^{(b₀)}(D₀)`, then `v^{(b₀)}_j(D₀, x; R₀) ≤ v^{(b₁)}_j(D₁, x; R₁)`. -/
theorem vWeight_le_vWeight_of_subset (hd : 0 < d) {D₀ D₁ : ContMetric d} [ProperSpace D₀.Space]
    [ProperSpace D₁.Space] (hL₁ : D₁.IsLength) {x : Rd d} {R₁ b₀ b₁ : ℝ} (hu₁ : 0 < uScale α ζ R₁ j)
    (hout : hullClosed D₀ x (64 * b₀ * rScale α R₀ j) ⊆ hullClosed D₁ x (64 * b₁ * rScale α R₁ j))
    (hin : hullOpen D₁ x (uScale α ζ R₁ j / 2) ⊆ hullOpen D₀ x (uScale α ζ R₀ j / 2))
    (hF : FStarB D₁ α ζ R₁ b₁ j x → FStarB D₀ α ζ R₀ b₀ j x) :
    vWeight D₀ α ζ η R₀ b₀ j x ≤ vWeight D₁ α ζ η R₁ b₁ j x := by
  obtain ⟨q, hq⟩ := exists_notMem_hullClosed (D := D₀) hd x (uScale α ζ R₀ j / 2)
  refine vWeight_le_vWeight (outRad_mono hout (isBounded_hullClosed x _))
    (inRad_mono hin fun h => hq (hullOpen_subset_hullClosed x _ h))
    (inRad_hullOpen_pos hd hL₁ x (by linarith)) hF

end ConformalDimension.Graph
