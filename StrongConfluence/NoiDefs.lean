import StrongConfluence.StatementAssignment
import NonposCharge.Proofs.S02IndScale

/-!
# Shared definitions, part 2: the noise

The noise is a record `S : NonposCharge.Setup K P` of the finished library: a white noise `S.W` on `ℝ × ℝ^d` (scale first), with continuous versions of all bands. It exists for every white noise and every kernel `K` (`Setup.exists_setup`).
All definitions below are for every `d ≥ 1` and for every `r > 0`, also `r > 1`.

| notion | Lean |
|---|---|
| `h`, up to an additive constant | `field S ω`; pinned by `ρ`: `pinned S ρ ω = h - (h,ρ)` |
| `h = X_r + H_r` | `X S r ω`, a distribution; `H S r ω`, a continuous function (`field_eq`, for EVERY `ω`) |
| `H_r` for `r = 2^{-k}` | `g + H_{0,k}` (`H_dyadic`) |
| the noise in `E ⊆ (0,∞) × ℝ^d`, as a `σ`-algebra | `noiseBlockSigma P S.W E` (completed; library) |
| the noise which `X_r` uses at the points of `F`: `{(t,y) : 0 < t < r, |x-y| ≤ ct for an x ∈ F}` | `region c F r`; `c` is a kernel radius `IsKernelRadius K c` |
| `∫ K_t(x-y) u(t,y)` over the scales `t ∈ I` | `bump K I u x`; `f_u = bump K (Ioi 0) u`, change of `X_r`: `bump K (Ioo 0 r) u` |
| `u ∈ L²`, bounded support in space, scales in `[a,b] ⊆ (0,∞)` | `IsBoxed u a b R` |
| the shift of the noise by `u`, as a map of the probability space | `IsShift S u θ`: `W(v)(θω) = W(v)(ω) + ⟨v,u⟩`, `P ∘ θ⁻¹ = exp(W(u) - ‖u‖²/2) P` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (ofCont addConst ofCont_apply)
open HigherDimLFPP (scaleKernel)
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Noi

variable {d : ℕ}

/-! ### Regions of the noise and shifts -/

/-- `{(t,y) : 0 < t < r, |y - x| ≤ c t for an x ∈ F}` -/
def region (c : ℝ) (F : Set (Space d)) (r : ℝ) : Set (ℝ × Space d) := {p | (0 < p.1 ∧ p.1 < r) ∧ ∃ x ∈ F, ‖x - p.2‖ ≤ c * p.1}

/-- `∫ K_t(x - y) u(t,y) dt dy` over the scales in `I`, `K_t(v) = t^{-(d+1)/2} K(v/t)` -/
def bump (K : NoiseKernel d) (I : Set ℝ) (u : WhiteNoiseIndex d) (x : Space d) : ℝ :=
  ∫ p in I ×ˢ (univ : Set (Space d)), scaleKernel K.1 p.1 (x - p.2) * u p

/-- `u` is supported in `[a,b] × closedBall 0 R`, `a > 0` -/
structure IsBoxed (u : WhiteNoiseIndex d) (a b R : ℝ) : Prop where
  pos : 0 < a
  supp : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), ¬ (p.1 ∈ Icc a b ∧ ‖p.2‖ ≤ R) → u p = 0

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `θ` shifts the noise by `u`; its image law is given by the Cameron–Martin density. -/
structure IsShift (S : Setup K P) (u : WhiteNoiseIndex d) (θ : Ω → Ω) : Prop where
  measurable : Measurable θ
  law : P.map θ = P.withDensity fun ω => ENNReal.ofReal (Real.exp (S.W u ω - ‖u‖ ^ 2 / 2))
  noise : ∀ v, ∀ᵐ ω ∂P, S.W v (θ ω) = S.W v ω + ⟪v, u⟫

/-! ### The fields -/

/-- the number `s` with `2^{-s} = r` -/
def lev (r : ℝ) : ℝ := -Real.logb 2 r

theorem two_rpow_lev {r : ℝ} (hr : 0 < r) : (2 : ℝ) ^ (-lev r) = r := by
  rw [lev, neg_neg, Real.rpow_logb two_pos (by norm_num) hr]

theorem lev_two_rpow (s : ℝ) : lev ((2 : ℝ) ^ (-s)) = s := by
  rw [lev, Real.logb_rpow two_pos (by norm_num), neg_neg]

theorem lev_one : lev 1 = 0 := by rw [lev, Real.logb_one, neg_zero]

theorem lev_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : lev (r * s) = lev r + lev s := by
  rw [lev, lev, lev, Real.logb_mul hr.ne' hs.ne', neg_add]

theorem lev_le_lev {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : lev s ≤ lev r := neg_le_neg (Real.logb_le_logb_of_le one_lt_two hr h)

theorem lev_lt_lev {r s : ℝ} (hr : 0 < r) (h : r < s) : lev s < lev r := neg_lt_neg (Real.logb_lt_logb one_lt_two hr h)

/-- `h` before the pin: `H_{0,∞} + g` -/
def field (S : Setup K P) (ω : Ω) : Distribution d := fineCoarseSum S.Hfine S.g ω

/-- `h - (h,ρ)` -/
def pinned (S : Setup K P) (ρ : PinDensity (Space d)) (ω : Ω) : Distribution d := addF (field S ω) fun _ => -(field S ω ρ.toFun)

/-- `H_r`: the scales larger than `r`, up to an additive constant. For `r ≤ 1` it is `g + H_{0,s}`, for `r ≥ 1` it is `g - H_{s,0}`, `r = 2^{-s}`. -/
def H (S : Setup K P) (r : ℝ) (ω : Ω) : C(Space d, ℝ) := S.g ω + S.bandC 0 (lev r) ω - S.bandC (lev r) 0 ω

/-- `X_r`: the scales smaller than `r` -/
def X (S : Setup K P) (r : ℝ) (ω : Ω) : Distribution d := field S ω - ofCont (H S r ω)

theorem field_eq (S : Setup K P) (r : ℝ) (ω : Ω) : field S ω = X S r ω + ofCont (H S r ω) := (sub_add_cancel _ _).symm

theorem bandC_self (S : Setup K P) (s : ℝ) (ω : Ω) : S.bandC s s ω = 0 := ContinuousMap.ext fun x => by
  rw [S.bandC_apply le_rfl, S.band_self]; rfl

theorem bandC_of_lt (S : Setup K P) {s t : ℝ} (h : t < s) (ω : Ω) : S.bandC s t ω = 0 := dite_eq_right (not_le.2 h)

theorem H_of_le_one (S : Setup K P) {r : ℝ} (hr : 0 < r) (h : r ≤ 1) (ω : Ω) : H S r ω = S.g ω + S.bandC 0 (lev r) ω := by
  have h0 : 0 ≤ lev r := lev_one ▸ lev_le_lev hr h
  have : S.bandC (lev r) 0 ω = 0 := by
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1, bandC_self]
    · exact bandC_of_lt S h1 ω
  rw [H, this, sub_zero]

theorem H_of_one_le (S : Setup K P) {r : ℝ} (h : 1 ≤ r) (ω : Ω) : H S r ω = S.g ω - S.bandC (lev r) 0 ω := by
  have h0 : lev r ≤ 0 := lev_one ▸ lev_le_lev one_pos h
  have : S.bandC 0 (lev r) ω = 0 := by
    rcases h0.eq_or_lt with h1 | h1
    · rw [h1, bandC_self]
    · exact bandC_of_lt S h1 ω
  rw [H, this, add_zero]

/-- `H_r = g + H_{0,s}` for `r = 2^{-s}`, `s ≥ 0`: the sharp cutoffs of the library -/
theorem H_two_rpow (S : Setup K P) {s : ℝ} (hs : 0 ≤ s) (ω : Ω) (x : Space d) : H S ((2 : ℝ) ^ (-s)) ω x = S.g ω x + S.H 0 s x ω := by
  rw [H_of_le_one S (Real.rpow_pos_of_pos two_pos _) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hs)), lev_two_rpow]
  change S.g ω x + S.bandC 0 s ω x = _
  rw [S.bandC_apply hs]

theorem H_dyadic (S : Setup K P) (k : ℕ) (ω : Ω) (x : Space d) : H S (2⁻¹ ^ k) ω x = S.g ω x + S.H 0 k x ω := by
  rw [← H_two_rpow S k.cast_nonneg, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]

theorem H_one (S : Setup K P) (ω : Ω) : H S 1 ω = S.g ω := by rw [H_of_le_one S one_pos le_rfl, lev_one, bandC_self, add_zero]

theorem X_one (S : Setup K P) (ω : Ω) : X S 1 ω = S.Hfine ω := by
  rw [X, H_one, field, fineCoarseSum, add_sub_cancel_right]

theorem measurable_field (S : Setup K P) : Measurable (field S) := S.isPrePinned.measurable

theorem measurable_H (S : Setup K P) (r : ℝ) : Measurable (H S r) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  have h : ∀ s t, Measurable fun ω => S.bandC s t ω x := fun s t => (ContinuousMap.measurable_iff_eval.1 (S.measurable_bandC s t)) x
  exact ((S.coarse.measurable x).add (h 0 (lev r))).sub (h (lev r) 0)

theorem measurable_X (S : Setup K P) (r : ℝ) : Measurable (X S r) := (measurable_field S).sub (HigherDimLQGMetric.Measurable.ofCont (measurable_H S r))

/-! ### Regions -/

omit [NeZero d] in
theorem region_mono {c c' r r' : ℝ} {F F' : Set (Space d)} (hc : c ≤ c') (hF : F ⊆ F') (hr : r ≤ r') : region c F r ⊆ region c' F' r' :=
  fun _ ⟨h, x, hx, hd⟩ => ⟨⟨h.1, h.2.trans_le hr⟩, x, hF hx, hd.trans (mul_le_mul_of_nonneg_right hc h.1.le)⟩

omit [NeZero d] in
theorem region_union (c : ℝ) (F F' : Set (Space d)) (r : ℝ) : region c (F ∪ F') r = region c F r ∪ region c F' r := by
  ext p; simp only [region, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left]

omit [NeZero d] in
/-- Sets at distance at least `2cr` use disjoint parts of the noise below scale `r`. -/
theorem disjoint_region {c r : ℝ} (hc : 0 < c) {F F' : Set (Space d)} (h : ∀ x ∈ F, ∀ x' ∈ F', 2 * c * r ≤ ‖x - x'‖) : Disjoint (region c F r) (region c F' r) := by
  refine disjoint_left.2 fun p ⟨hp, x, hx, hd⟩ ⟨_, x', hx', hd'⟩ => (h x hx x' hx').not_gt ?_
  have h1 := norm_sub_le_norm_sub_add_norm_sub x p.2 x'
  rw [norm_sub_rev p.2 x'] at h1
  have := mul_lt_mul_of_pos_left hp.2 hc
  linarith

omit [NeZero d] in
theorem measurableSet_region (c : ℝ) {F : Set (Space d)} (hF : IsCompact F) (r : ℝ) : MeasurableSet (region c F r) := by
  have h1 : IsClosed {p : ℝ × Space d | ∃ x ∈ F, ‖x - p.2‖ ≤ c * p.1} := by
    have h : IsClosed {q : (ℝ × Space d) × F | ‖(q.2 : Space d) - q.1.2‖ ≤ c * q.1.1} := isClosed_le (by fun_prop) (by fun_prop)
    have : CompactSpace F := isCompact_iff_compactSpace.1 hF
    convert isClosedMap_fst_of_compactSpace _ h using 1
    ext p; simp
  have h2 : MeasurableSet {p : ℝ × Space d | 0 < p.1 ∧ p.1 < r} := (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_const)
  exact h2.inter h1.measurableSet

omit [NeZero d] in
/-- the region in the coordinates `z + r·` -/
theorem mem_region_sim {c r s : ℝ} (hr : 0 < r) (z : Space d) (F : Set (Space d)) (t : ℝ) (y : Space d) :
    (r * t, z + r • y) ∈ region c ((fun x => z + r • x) '' F) (r * s) ↔ (t, y) ∈ region c F s := by
  simp only [region, mem_ofPred_eq, exists_mem_image, mul_pos_iff_of_pos_left hr, mul_lt_mul_iff_right₀ hr, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
    mul_left_comm c r t, mul_le_mul_iff_right₀ hr]

end StrongConfluence.Noi
