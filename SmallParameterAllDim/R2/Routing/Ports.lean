import SmallParameterAllDim.R2.Routing.Rook
import HigherDimLQGContinuity.Routing.Leads
import HigherDimLQGContinuity.Topology.Clearance

/-!
# Port stubs, plugs, the coordinate clamp and the constants of the planar leads (packet LEAD-DG, part (d))

`planning/reports/RB-LEAD2.md` §2.2 (ports, port stubs, plugs), §2.3 (T4, the clamp), §2.1/§2.2/§2.4 (constants), and
§3.3 (d). Everything is planar (`Rd 2`).

**Stubs.** A `Stub` records a coordinate `k` (the dominant coordinate of `u`), an inward sign `σ = ±1`, a lattice
spacing `η`, the clearance unit `r`, the lattice origin `g` (the rounded tip `gridRound ν o (γ i)`) and the port `p`.
* `S.w1 = p + c σ e_k` with `c ∈ [2r, 2r + η)` and `(w₁)_k ∈ g_k + ηℤ` (`Stub.two_r_le_c`, `Stub.c_lt`);
* `S.w2 = w₁ + c' e_{k'}` with `c' ∈ [η, 2η)`, a point of the lattice `g + ηℤ²` (`Stub.onGrid_w2`);
* `S.run j = w₂ + jησ e_k` (the run; `S.run 0 = S.w2`, consecutive run points are rook neighbours);
* `S.depth x = σ (x_k - (w₁)_k)`: `p` has depth in `(-2r - η, -2r]`, `w₁, w₂` depth `0`, `run j` depth `jη`;
* `S.connector = [p, w₁] ∪ [w₁, w₂]`.
Lead 0's stub `leadStub0` (port `m - L u`, sign `domSign u`) and lead 1's stub `leadStub1` (port `m + L u`, sign
`-domSign u`) satisfy the port hypotheses `Stub.PortHyp` (`portHyp_leadStub0`, `portHyp_leadStub1`), from which:
margins `≥ 2r` of all stub points other than the port (`Stub.margin_w1`, `Stub.margin_run`), the inward bound
`σ(x_k - m_k) ≤ -L/4` on the whole stub (`Stub.inward_*`), hence clearance `≥ 7L/32` from `B̄(m, L/32)`
(`Stub.le_dist_of_inward`), and the two stubs are disjoint (`disjoint_of_inward`).

**Plugs.** `S.plug wid lo hi = {x | |x_{k'} - p_{k'}| ≤ wid, lo ≤ depth x ≤ hi}`: convex, closed, compact
(`Stub.isCompact_plug`), monotone, `connector ⊆ plug (2η) (-(2r+η)) 0`, and `δ`-neighbourhoods
(`Stub.mem_plug_of_dist_le`, `Stub.mem_plug_of_near_connector`).

**Clamp (T4).** `clampBox m ℓ` is the coordinatewise clamp onto `resBox m ℓ`: continuous, `1`-Lipschitz, the nearest
point map, fixes the box, maps into it, and moves only out-of-range coordinates (`clampBox_coord_cases`). `clampPath`
clamps a path between two box points. `Stub.mem_plug_of_clampBox_mem`: a point whose clamp lies in a plug lies in the
plug itself (given the plug's lower depth bound), the "shape of the plugs" step of §2.4 (4) and §2.5.

**Constants** (§2.1, §2.2): `leadSpacing ν r = ν⌈r/(2√2ν)⌉` (`h`; `H = 4h`), `nu_le_leadR_div` (`hνN` gives
`ν ≤ r/500`), `twenty_leadR_le_leadU`, `rJ_eq`/`forty_leadR_le_rJ` (`r_J = 20·2^{1/(αβ)²} r ≥ 40 r`) and
`lead_junction_params` (`clearance_params` at `(2A, U)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)
open HigherDimLQGContinuity.Routing (OnGrid resBox gridRound leadR leadU leadN gpC0)
open HigherDimLQGContinuity.Topology (ArcModuli clearanceConst)

namespace SmallParameterAllDim.R2.Routing

/-! ### Coordinates of the plane -/

/-- The other coordinate of `ℝ²`. -/
def oc (k : Fin 2) : Fin 2 := if k = 0 then 1 else 0

lemma oc_ne (k : Fin 2) : oc k ≠ k := by fin_cases k <;> simp [oc]

lemma ne_oc (k : Fin 2) : k ≠ oc k := (oc_ne k).symm

lemma eq_or_eq_oc (k i : Fin 2) : i = k ∨ i = oc k := by
  fin_cases k <;> fin_cases i <;> simp [oc]

lemma eq_of_coord {x y : Rd 2} (k : Fin 2) (h1 : x k = y k) (h2 : x (oc k) = y (oc k)) : x = y := by
  ext i
  rcases eq_or_eq_oc k i with rfl | rfl
  · exact h1
  · exact h2

/-- The point with coordinate `a` in `k` and `b` in the other coordinate. -/
def mkPt (k : Fin 2) (a b : ℝ) : Rd 2 := WithLp.toLp 2 fun i => if i = k then a else b

lemma mkPt_apply (k : Fin 2) (a b : ℝ) (i : Fin 2) : mkPt k a b i = if i = k then a else b := rfl

@[simp] lemma mkPt_self (k : Fin 2) (a b : ℝ) : mkPt k a b k = a := by simp [mkPt_apply]

@[simp] lemma mkPt_oc (k : Fin 2) (a b : ℝ) : mkPt k a b (oc k) = b := by simp [mkPt_apply, oc_ne]

/-- `‖u‖² = u_k² + u_{k'}²`. -/
lemma norm_sq_eq_coord (u : Rd 2) (k : Fin 2) : ‖u‖ ^ 2 = u k ^ 2 + u (oc k) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  fin_cases k <;> simp [oc]; ring

lemma abs_coord_le_norm (u : Rd 2) (i : Fin 2) : |u i| ≤ ‖u‖ := by
  have := PiLp.norm_apply_le u i
  simpa [Real.norm_eq_abs] using this

/-- Coordinates of a difference are bounded by the distance. -/
lemma abs_sub_coord_le_dist (x y : Rd 2) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  have := abs_coord_le_norm (x - y) i
  simpa using this

/-- The dominant coordinate of `u` (`|u_{k'}| ≤ |u_k|`). -/
def domCoord (u : Rd 2) : Fin 2 := if |u 1| ≤ |u 0| then 0 else 1

lemma abs_oc_domCoord_le (u : Rd 2) : |u (oc (domCoord u))| ≤ |u (domCoord u)| := by
  by_cases h : |u 1| ≤ |u 0|
  · simp [domCoord, h, oc]
  · push Not at h
    simpa [domCoord, not_le.2 h, oc] using h.le

lemma half_le_abs_domCoord {u : Rd 2} (hu : ‖u‖ = 1) : 1 / 2 ≤ |u (domCoord u)| := by
  have h1 := norm_sq_eq_coord u (domCoord u)
  have h2 := abs_oc_domCoord_le u
  rw [hu] at h1
  have h3 : u (oc (domCoord u)) ^ 2 ≤ u (domCoord u) ^ 2 := by
    rw [← sq_abs (u (oc _)), ← sq_abs (u (domCoord u))]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : (1 : ℝ) / 4 ≤ |u (domCoord u)| ^ 2 := by rw [sq_abs]; nlinarith
  nlinarith [abs_nonneg (u (domCoord u))]

lemma abs_oc_domCoord_le_three_quarters {u : Rd 2} (hu : ‖u‖ = 1) :
    |u (oc (domCoord u))| ≤ 3 / 4 := by
  have h1 := norm_sq_eq_coord u (domCoord u)
  have h2 := abs_oc_domCoord_le u
  rw [hu] at h1
  have h3 : u (oc (domCoord u)) ^ 2 ≤ u (domCoord u) ^ 2 := by
    rw [← sq_abs (u (oc _)), ← sq_abs (u (domCoord u))]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : |u (oc (domCoord u))| ^ 2 ≤ 1 / 2 := by rw [sq_abs]; nlinarith
  nlinarith [abs_nonneg (u (oc (domCoord u)))]

/-- The sign of the dominant coordinate (`+1` when `u_k ≥ 0`). -/
def domSign (u : Rd 2) : ℝ := if 0 ≤ u (domCoord u) then 1 else -1

lemma domSign_cases (u : Rd 2) : domSign u = 1 ∨ domSign u = -1 := by
  unfold domSign; split_ifs <;> simp

lemma domSign_mul (u : Rd 2) : domSign u * u (domCoord u) = |u (domCoord u)| := by
  unfold domSign
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h
    rw [abs_of_neg h]; ring

/-- A sign `σ = ±1` satisfies `σ σ = 1`. -/
lemma sign_mul_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

lemma abs_sign_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) : |σ * a| = |a| := by
  rcases hσ with rfl | rfl <;> simp

/-! ### Stubs -/

/-- The data of one port stub: coordinate `k`, inward sign `σ = ±1`, lattice spacing `η`, clearance unit `r`, lattice
origin `g` and port `p`. -/
structure Stub where
  k : Fin 2
  σ : ℝ
  η : ℝ
  r : ℝ
  g : Rd 2
  p : Rd 2

namespace Stub

variable (S : Stub)

/-- The integer step count of the first corner. -/
def cN : ℤ := ⌈(S.σ * (S.p S.k - S.g S.k) + 2 * S.r) / S.η⌉

/-- The first corner `w₁ = p + cσe_k`, `c ∈ [2r, 2r + η)`, with `(w₁)_k ∈ g_k + ηℤ`. -/
def w1 : Rd 2 := mkPt S.k (S.g S.k + S.σ * (S.η * S.cN)) (S.p (oc S.k))

/-- The integer step count of the second corner. -/
def cN' : ℤ := ⌈(S.p (oc S.k) - S.g (oc S.k)) / S.η⌉ + 1

/-- The second corner `w₂ = w₁ + c'e_{k'}`, `c' ∈ [η, 2η)`, a point of the lattice `g + ηℤ²`. -/
def w2 : Rd 2 := mkPt S.k (S.w1 S.k) (S.g (oc S.k) + S.η * S.cN')

/-- The run `w₂ + jησ e_k`. -/
def run (j : ℕ) : Rd 2 := mkPt S.k (S.w1 S.k + S.σ * (j * S.η)) (S.w2 (oc S.k))

/-- The depth `σ (x_k - (w₁)_k)`. -/
def depth (x : Rd 2) : ℝ := S.σ * (x S.k - S.w1 S.k)

/-- The connector edges `[p, w₁] ∪ [w₁, w₂]`. -/
def connector : Set (Rd 2) := segment ℝ S.p S.w1 ∪ segment ℝ S.w1 S.w2

/-- The plug rectangle `{x | |x_{k'} - p_{k'}| ≤ wid, lo ≤ depth x ≤ hi}`. -/
def plug (wid lo hi : ℝ) : Set (Rd 2) :=
  {x | |x (oc S.k) - S.p (oc S.k)| ≤ wid ∧ lo ≤ S.depth x ∧ S.depth x ≤ hi}

/-- The hypotheses on a stub used below: `σ = ±1`, `0 < η`, `0 ≤ r`. -/
structure Valid : Prop where
  sign : S.σ = 1 ∨ S.σ = -1
  η_pos : 0 < S.η
  r_nonneg : 0 ≤ S.r

variable {S}

lemma w1_k : S.w1 S.k = S.g S.k + S.σ * (S.η * S.cN) := by simp [w1]

lemma w1_oc : S.w1 (oc S.k) = S.p (oc S.k) := by simp [w1]

lemma w2_k : S.w2 S.k = S.w1 S.k := by simp [w2]

lemma w2_oc_eq : S.w2 (oc S.k) = S.g (oc S.k) + S.η * S.cN' := by simp [w2]

lemma run_zero : S.run 0 = S.w2 := by
  apply eq_of_coord S.k
  · simp [run, w2]
  · simp [run]

lemma run_k (j : ℕ) : S.run j S.k = S.w1 S.k + S.σ * (j * S.η) := by simp [run]

lemma run_oc (j : ℕ) : S.run j (oc S.k) = S.w2 (oc S.k) := by simp [run]

/-- The identity `σ ((w₁)_k - p_k) = ηN - X + 2r`. -/
lemma c_eq (hS : S.Valid) : S.σ * (S.w1 S.k - S.p S.k) =
    S.η * S.cN - (S.σ * (S.p S.k - S.g S.k) + 2 * S.r) + 2 * S.r := by
  have hσ2 := sign_mul_self hS.sign
  rw [w1_k]
  linear_combination (S.η * S.cN) * hσ2

/-- The first connector has length `c = σ((w₁)_k - p_k) ≥ 2r`. -/
lemma two_r_le_c (hS : S.Valid) : 2 * S.r ≤ S.σ * (S.w1 S.k - S.p S.k) := by
  have hN : (S.σ * (S.p S.k - S.g S.k) + 2 * S.r) / S.η ≤ (S.cN : ℝ) := Int.le_ceil _
  rw [div_le_iff₀ hS.η_pos, mul_comm] at hN
  rw [c_eq hS]
  linarith

/-- The first connector has length `c < 2r + η`. -/
lemma c_lt (hS : S.Valid) : S.σ * (S.w1 S.k - S.p S.k) < 2 * S.r + S.η := by
  have hN : (S.cN : ℝ) < (S.σ * (S.p S.k - S.g S.k) + 2 * S.r) / S.η + 1 := Int.ceil_lt_add_one _
  have := mul_lt_mul_of_pos_left hN hS.η_pos
  rw [mul_add, mul_div_cancel₀ _ hS.η_pos.ne', mul_one] at this
  rw [c_eq hS]
  linarith

/-- The second connector: `(w₂)_{k'} - p_{k'} ∈ [η, 2η)`. -/
lemma w2_oc_ge (hS : S.Valid) : S.p (oc S.k) + S.η ≤ S.w2 (oc S.k) := by
  have hN : (S.p (oc S.k) - S.g (oc S.k)) / S.η ≤ (⌈(S.p (oc S.k) - S.g (oc S.k)) / S.η⌉ : ℝ) :=
    Int.le_ceil _
  rw [div_le_iff₀ hS.η_pos, mul_comm] at hN
  rw [w2_oc_eq, cN']
  push_cast
  linarith

lemma w2_oc_lt (hS : S.Valid) : S.w2 (oc S.k) < S.p (oc S.k) + 2 * S.η := by
  have hN : (⌈(S.p (oc S.k) - S.g (oc S.k)) / S.η⌉ : ℝ) < (S.p (oc S.k) - S.g (oc S.k)) / S.η + 1 :=
    Int.ceil_lt_add_one _
  have := mul_lt_mul_of_pos_left hN hS.η_pos
  rw [mul_add, mul_div_cancel₀ _ hS.η_pos.ne', mul_one] at this
  rw [w2_oc_eq, cN']
  push_cast
  linarith

/-! #### Depths -/

lemma depth_w1 : S.depth S.w1 = 0 := by simp [depth]

lemma depth_w2 : S.depth S.w2 = 0 := by simp [depth, w2_k]

lemma depth_run (hS : S.Valid) (j : ℕ) : S.depth (S.run j) = j * S.η := by
  have hσ2 := sign_mul_self hS.sign
  simp only [depth, run_k]
  linear_combination (j * S.η) * hσ2

lemma depth_p : S.depth S.p = -(S.σ * (S.w1 S.k - S.p S.k)) := by
  simp only [depth]; ring

lemma depth_p_le (hS : S.Valid) : S.depth S.p ≤ -(2 * S.r) := by
  rw [depth_p]; linarith [two_r_le_c hS]

lemma depth_p_gt (hS : S.Valid) : -(2 * S.r + S.η) < S.depth S.p := by
  rw [depth_p]; linarith [c_lt hS]

/-- The depth is affine. -/
lemma depth_combo {a b : Rd 2} {s t : ℝ} (hst : s + t = 1) :
    S.depth (s • a + t • b) = s * S.depth a + t * S.depth b := by
  simp only [depth, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ht' : t = 1 - s := by linarith
  subst ht'
  ring

lemma depth_le_of_mem_segment {a b x : Rd 2} (hx : x ∈ segment ℝ a b) {c : ℝ} (ha : S.depth a ≤ c)
    (hb : S.depth b ≤ c) : S.depth x ≤ c := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  rw [depth_combo hst]
  have e : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]

lemma le_depth_of_mem_segment {a b x : Rd 2} (hx : x ∈ segment ℝ a b) {c : ℝ} (ha : c ≤ S.depth a)
    (hb : c ≤ S.depth b) : c ≤ S.depth x := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  rw [depth_combo hst]
  have e : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]

/-! #### Lattice and grid membership -/

/-- `w₂` is a point of the lattice `g + ηℤ²`. -/
lemma onGrid_w2 (hS : S.Valid) : OnGrid S.η S.g S.w2 := by
  rcases hS.sign with h | h
  · refine ⟨fun i => if i = S.k then S.cN else S.cN', fun i => ?_⟩
    rcases eq_or_eq_oc S.k i with rfl | rfl
    · simp [w2_k, w1_k, h]
    · simp [w2_oc_eq, oc_ne]
  · refine ⟨fun i => if i = S.k then -S.cN else S.cN', fun i => ?_⟩
    rcases eq_or_eq_oc S.k i with rfl | rfl
    · simp [w2_k, w1_k, h]
    · simp [w2_oc_eq, oc_ne]

/-- The run points are points of the lattice `g + ηℤ²`. -/
lemma onGrid_run (hS : S.Valid) (j : ℕ) : OnGrid S.η S.g (S.run j) := by
  rcases hS.sign with h | h
  · refine ⟨fun i => if i = S.k then S.cN + j else S.cN', fun i => ?_⟩
    rcases eq_or_eq_oc S.k i with rfl | rfl
    · simp [run_k, w1_k, h]; ring
    · simp [run_oc, w2_oc_eq, oc_ne]
  · refine ⟨fun i => if i = S.k then -S.cN - j else S.cN', fun i => ?_⟩
    rcases eq_or_eq_oc S.k i with rfl | rfl
    · simp [run_k, w1_k, h]; ring
    · simp [run_oc, w2_oc_eq, oc_ne]

/-- Consecutive run points are rook neighbours. -/
lemma rookAdj_run (hS : S.Valid) (j : ℕ) : RookAdj S.η (S.run j) (S.run (j + 1)) := by
  have hk : S.run (j + 1) S.k = S.run j S.k + S.σ * S.η := by
    simp only [run_k]; push_cast; ring
  have ho : S.run j (oc S.k) = S.run (j + 1) (oc S.k) := by simp only [run_oc]
  have hcases : (S.k = 0 ∧ oc S.k = 1) ∨ (S.k = 1 ∧ oc S.k = 0) := by
    generalize S.k = k; fin_cases k <;> simp [oc]
  rcases hcases with ⟨hk0, ho1⟩ | ⟨hk1, ho0⟩
  · rw [hk0] at hk; rw [ho1] at ho
    rcases hS.sign with h | h <;> rw [h] at hk
    · exact Or.inl ⟨ho, Or.inl (by linarith)⟩
    · exact Or.inl ⟨ho, Or.inr (by linarith)⟩
  · rw [hk1] at hk; rw [ho0] at ho
    rcases hS.sign with h | h <;> rw [h] at hk
    · exact Or.inr ⟨ho, Or.inl (by linarith)⟩
    · exact Or.inr ⟨ho, Or.inr (by linarith)⟩

/-- Fine-grid membership: when `η = νM`, `g` and `p` lie on `o + νℤ²`, so do `w₁`, `w₂` and the run. -/
lemma onGrid_w1_fine (hS : S.Valid) {ν : ℝ} {o : Rd 2} {M : ℤ} (hη : S.η = ν * M)
    (hg : OnGrid ν o S.g) (hp : OnGrid ν o S.p) : OnGrid ν o S.w1 := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hp
  rcases hS.sign with h | h
  · refine ⟨fun i => if i = S.k then a S.k + M * S.cN else b i, fun i => ?_⟩
    rcases eq_or_eq_oc S.k i with rfl | rfl
    · simp only [w1_k, h, ha, hη, ↓reduceIte]; push_cast; ring
    · simp only [w1_oc, hb, oc_ne, ↓reduceIte]
  · refine ⟨fun i => if i = S.k then a S.k - M * S.cN else b i, fun i => ?_⟩
    rcases eq_or_eq_oc S.k i with rfl | rfl
    · simp only [w1_k, h, ha, hη, ↓reduceIte]; push_cast; ring
    · simp only [w1_oc, hb, oc_ne, ↓reduceIte]

lemma onGrid_w2_fine (hS : S.Valid) {ν : ℝ} {o : Rd 2} {M : ℤ} (hη : S.η = ν * M)
    (hg : OnGrid ν o S.g) : OnGrid ν o S.w2 :=
  onGrid_of_coarse (K := M) hg (hη ▸ onGrid_w2 hS)

lemma onGrid_run_fine (hS : S.Valid) {ν : ℝ} {o : Rd 2} {M : ℤ} (hη : S.η = ν * M)
    (hg : OnGrid ν o S.g) (j : ℕ) : OnGrid ν o (S.run j) :=
  onGrid_of_coarse (K := M) hg (hη ▸ onGrid_run hS j)

/-! #### Margins and the inward coordinate -/

/-- The hypotheses on a stub of the box `resBox m L`: the port lies on the side `σ(x_k - m_k) ∈ [-L, -L/2]` and its
other coordinate is within `3L/4` of the centre. -/
structure PortHyp (S : Stub) (m : Rd 2) (L : ℝ) : Prop where
  valid : S.Valid
  inward_p_ge : -L ≤ S.σ * (S.p S.k - m S.k)
  inward_p_le : S.σ * (S.p S.k - m S.k) ≤ -(L / 2)
  oc_p : |S.p (oc S.k) - m (oc S.k)| ≤ 3 * L / 4

variable {m : Rd 2} {L : ℝ}

lemma inward_w1 (hP : S.PortHyp m L) :
    2 * S.r - L ≤ S.σ * (S.w1 S.k - m S.k) ∧ S.σ * (S.w1 S.k - m S.k) < 2 * S.r + S.η - L / 2 := by
  have e : S.σ * (S.w1 S.k - m S.k) = S.σ * (S.w1 S.k - S.p S.k) + S.σ * (S.p S.k - m S.k) := by ring
  have h1 := two_r_le_c hP.valid
  have h2 := c_lt hP.valid
  constructor <;> linarith [hP.inward_p_ge, hP.inward_p_le]

lemma inward_run_eq (hS : S.Valid) (j : ℕ) :
    S.σ * (S.run j S.k - m S.k) = S.σ * (S.w1 S.k - m S.k) + j * S.η := by
  have hσ2 := sign_mul_self hS.sign
  rw [run_k]
  linear_combination (j * S.η) * hσ2

/-- Margins `≥ 2r` of `w₁`. -/
lemma margin_w1 (hP : S.PortHyp m L) (hsmall : 2 * S.r + 2 * S.η ≤ L / 4) (i : Fin 2) :
    |S.w1 i - m i| + 2 * S.r ≤ L := by
  have hη := hP.valid.η_pos
  have hr := hP.valid.r_nonneg
  rcases eq_or_eq_oc S.k i with rfl | rfl
  · have h := inward_w1 hP
    rw [← abs_sign_mul hP.valid.sign]
    have : |S.σ * (S.w1 S.k - m S.k)| ≤ L - 2 * S.r := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    linarith
  · rw [w1_oc]; linarith [hP.oc_p]

/-- Margins `≥ 2r` of the run points `w₂ = run 0, …, run J`. -/
lemma margin_run (hP : S.PortHyp m L) {J : ℕ} (hsmall : 2 * S.r + (J + 2) * S.η ≤ L / 4) {j : ℕ}
    (hj : j ≤ J) (i : Fin 2) : |S.run j i - m i| + 2 * S.r ≤ L := by
  have hη := hP.valid.η_pos
  have hr := hP.valid.r_nonneg
  have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  rcases eq_or_eq_oc S.k i with rfl | rfl
  · have h := inward_w1 hP
    have e := inward_run_eq (m := m) hP.valid j
    rw [← abs_sign_mul hP.valid.sign]
    have hjη : (j : ℝ) * S.η ≤ J * S.η := mul_le_mul_of_nonneg_right hjJ hη.le
    have hj0 : 0 ≤ (j : ℝ) * S.η := by positivity
    have : |S.σ * (S.run j S.k - m S.k)| ≤ L - 2 * S.r :=
      abs_le.2 ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
    linarith
  · rw [run_oc]
    have h1 := w2_oc_ge hP.valid
    have h2 := w2_oc_lt hP.valid
    have h3 := hP.oc_p
    have hJ0 : (0 : ℝ) ≤ J := by positivity
    rw [abs_le] at h3
    have : |S.w2 (oc S.k) - m (oc S.k)| ≤ L - 2 * S.r := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith

lemma margin_w2 (hP : S.PortHyp m L) (hsmall : 2 * S.r + 2 * S.η ≤ L / 4) (i : Fin 2) :
    |S.w2 i - m i| + 2 * S.r ≤ L := by
  have := margin_run hP (J := 0) (by simpa using hsmall) le_rfl i
  rwa [run_zero] at this

/-- The inward coordinate is affine. -/
lemma inward_le_of_mem_segment {a b x : Rd 2} (hx : x ∈ segment ℝ a b) {c : ℝ}
    (ha : S.σ * (a S.k - m S.k) ≤ c) (hb : S.σ * (b S.k - m S.k) ≤ c) : S.σ * (x S.k - m S.k) ≤ c := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  have e : S.σ * ((s • a + t • b) S.k - m S.k) = s * (S.σ * (a S.k - m S.k)) + t * (S.σ * (b S.k - m S.k)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ht' : t = 1 - s := by linarith
    subst ht'; ring
  rw [e]
  have e2 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]

lemma inward_p (hP : S.PortHyp m L) : S.σ * (S.p S.k - m S.k) ≤ -(L / 4) := by
  have := hP.inward_p_le
  have hL : 0 ≤ L := by linarith [hP.inward_p_ge]
  linarith

lemma inward_w1_le (hP : S.PortHyp m L) (hsmall : 2 * S.r + 2 * S.η ≤ L / 4) :
    S.σ * (S.w1 S.k - m S.k) ≤ -(L / 4) := by
  have := (inward_w1 hP).2
  have hη := hP.valid.η_pos
  linarith

lemma inward_run_le (hP : S.PortHyp m L) {J : ℕ} (hsmall : 2 * S.r + (J + 2) * S.η ≤ L / 4) {j : ℕ}
    (hj : j ≤ J) : S.σ * (S.run j S.k - m S.k) ≤ -(L / 4) := by
  rw [inward_run_eq hP.valid]
  have := (inward_w1 (m := m) hP).2
  have hη := hP.valid.η_pos
  have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  have : (j : ℝ) * S.η ≤ J * S.η := mul_le_mul_of_nonneg_right hjJ hη.le
  nlinarith

lemma inward_w2_le (hP : S.PortHyp m L) (hsmall : 2 * S.r + 2 * S.η ≤ L / 4) :
    S.σ * (S.w2 S.k - m S.k) ≤ -(L / 4) := by
  rw [w2_k]; exact inward_w1_le hP hsmall

/-- The whole connector lies on the port side: `σ(x_k - m_k) ≤ -L/4`. -/
lemma inward_connector (hP : S.PortHyp m L) (hsmall : 2 * S.r + 2 * S.η ≤ L / 4) {x : Rd 2}
    (hx : x ∈ S.connector) : S.σ * (x S.k - m S.k) ≤ -(L / 4) := by
  rcases hx with hx | hx
  · exact inward_le_of_mem_segment hx (inward_p hP) (inward_w1_le hP hsmall)
  · exact inward_le_of_mem_segment hx (inward_w1_le hP hsmall) (inward_w2_le hP hsmall)

/-- Points on the port side are far from `B̄(m, b)`. -/
lemma le_dist_of_inward (hS : S.Valid) {x y : Rd 2} {a b : ℝ} (hx : S.σ * (x S.k - m S.k) ≤ -a)
    (hy : y ∈ closedBall m b) : a - b ≤ dist x y := by
  have h1 := abs_sub_coord_le_dist x y S.k
  have h2 := abs_sub_coord_le_dist y m S.k
  rw [mem_closedBall] at hy
  have h3 : S.σ * (x S.k - y S.k) = S.σ * (x S.k - m S.k) - S.σ * (y S.k - m S.k) := by ring
  have h4 : |S.σ * (y S.k - m S.k)| ≤ b := by rw [abs_sign_mul hS.sign]; linarith
  have h5 : |S.σ * (x S.k - y S.k)| = |x S.k - y S.k| := abs_sign_mul hS.sign _
  have h6 := neg_abs_le (S.σ * (x S.k - y S.k))
  have h7 := neg_abs_le (S.σ * (y S.k - m S.k))
  rw [abs_le] at h4
  linarith

/-! #### Plugs -/

lemma continuous_depth : Continuous S.depth := by
  unfold depth
  fun_prop

lemma isClosed_plug (wid lo hi : ℝ) : IsClosed (S.plug wid lo hi) := by
  have hc : Continuous fun x : Rd 2 => |x (oc S.k) - S.p (oc S.k)| := by fun_prop
  exact (isClosed_le hc continuous_const).inter
    ((isClosed_le continuous_const continuous_depth).inter (isClosed_le continuous_depth continuous_const))

lemma convex_plug (wid lo hi : ℝ) : Convex ℝ (S.plug wid lo hi) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · have e : (a • x + b • y) (oc S.k) - S.p (oc S.k) =
        a * (x (oc S.k) - S.p (oc S.k)) + b * (y (oc S.k) - S.p (oc S.k)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have e2 : a * wid + b * wid = wid := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · rw [depth_combo hab]
    have e2 : a * lo + b * lo = lo := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
  · rw [depth_combo hab]
    have e2 : a * hi + b * hi = hi := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]

lemma isBounded_plug (hS : S.Valid) (wid lo hi : ℝ) : Bornology.IsBounded (S.plug wid lo hi) := by
  set C := |wid| + |lo| + |hi| + |S.w1 S.k - S.p S.k| with hC
  refine (Metric.isBounded_closedBall (x := S.p) (r := √2 * C)).subset fun x hx => ?_
  rw [mem_closedBall, dist_eq_norm]
  have := HigherDimLQGContinuity.Routing.norm_le_sqrt_mul_of_abs_le (v := x - S.p) (c := C)
    (by positivity) (fun i => ?_)
  · simpa using this
  obtain ⟨h1, h2, h3⟩ := hx
  have hw := le_abs_self wid
  have hl := neg_abs_le lo
  have hh := le_abs_self hi
  have hd : |x S.k - S.w1 S.k| ≤ |lo| + |hi| := by
    rw [← abs_sign_mul hS.sign, abs_le]
    unfold depth at h2 h3
    constructor <;> linarith [abs_nonneg lo, abs_nonneg hi]
  rcases eq_or_eq_oc S.k i with rfl | rfl
  · simp only [PiLp.sub_apply]
    have : |x S.k - S.p S.k| ≤ |x S.k - S.w1 S.k| + |S.w1 S.k - S.p S.k| := by
      have := abs_add_le (x S.k - S.w1 S.k) (S.w1 S.k - S.p S.k)
      rwa [sub_add_sub_cancel] at this
    linarith [abs_nonneg wid]
  · simp only [PiLp.sub_apply]
    linarith [abs_nonneg lo, abs_nonneg hi, abs_nonneg (S.w1 S.k - S.p S.k)]

lemma isCompact_plug (hS : S.Valid) (wid lo hi : ℝ) : IsCompact (S.plug wid lo hi) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_plug wid lo hi) (isBounded_plug hS wid lo hi)

lemma plug_mono {wid lo hi wid' lo' hi' : ℝ} (h1 : wid ≤ wid') (h2 : lo' ≤ lo) (h3 : hi ≤ hi') :
    S.plug wid lo hi ⊆ S.plug wid' lo' hi' := fun _ hx =>
  ⟨hx.1.trans h1, h2.trans hx.2.1, hx.2.2.trans h3⟩

/-- The `δ`-neighbourhood of a plug lies in the plug enlarged by `δ`. -/
lemma mem_plug_of_dist_le (hS : S.Valid) {wid lo hi δ : ℝ} {x y : Rd 2} (hy : y ∈ S.plug wid lo hi)
    (hxy : dist x y ≤ δ) : x ∈ S.plug (wid + δ) (lo - δ) (hi + δ) := by
  have h1 := abs_sub_coord_le_dist x y (oc S.k)
  have h2 := abs_sub_coord_le_dist x y S.k
  have hdd : |S.depth x - S.depth y| ≤ δ := by
    have : S.depth x - S.depth y = S.σ * (x S.k - y S.k) := by unfold depth; ring
    rw [this, abs_sign_mul hS.sign]; linarith
  obtain ⟨hy1, hy2, hy3⟩ := hy
  rw [abs_le] at hdd
  refine ⟨?_, by linarith, by linarith⟩
  have : |x (oc S.k) - S.p (oc S.k)| ≤ |x (oc S.k) - y (oc S.k)| + |y (oc S.k) - S.p (oc S.k)| := by
    have := abs_add_le (x (oc S.k) - y (oc S.k)) (y (oc S.k) - S.p (oc S.k))
    rwa [sub_add_sub_cancel] at this
  linarith

/-- The connector lies in the plug `{|x_{k'} - p_{k'}| ≤ 2η, -(2r+η) ≤ depth ≤ 0}`. -/
lemma connector_subset_plug (hS : S.Valid) : S.connector ⊆ S.plug (2 * S.η) (-(2 * S.r + S.η)) 0 := by
  have hη := hS.η_pos
  have hr := hS.r_nonneg
  have hp : S.p ∈ S.plug (2 * S.η) (-(2 * S.r + S.η)) 0 :=
    ⟨by simp; linarith, (depth_p_gt hS).le, by linarith [depth_p_le hS]⟩
  have hw1 : S.w1 ∈ S.plug (2 * S.η) (-(2 * S.r + S.η)) 0 :=
    ⟨by rw [w1_oc]; simp; linarith, by rw [depth_w1]; linarith, by rw [depth_w1]⟩
  have hw2 : S.w2 ∈ S.plug (2 * S.η) (-(2 * S.r + S.η)) 0 := by
    refine ⟨?_, by rw [depth_w2]; linarith, by rw [depth_w2]⟩
    have h1 := w2_oc_ge hS
    have h2 := w2_oc_lt hS
    rw [abs_le]; constructor <;> linarith
  rintro x (hx | hx)
  · exact (convex_plug _ _ _).segment_subset hp hw1 hx
  · exact (convex_plug _ _ _).segment_subset hw1 hw2 hx

/-- Points within `δ ≤ η` of the connector at depth `≤ 0` lie in the plug `{|x_{k'} - p_{k'}| ≤ 3η, -D ≤ depth ≤ 0}`
when `D ≥ 2r + 2η`. -/
lemma mem_plug_of_near_connector (hS : S.Valid) {D δ : ℝ} (hD : 2 * S.r + 2 * S.η ≤ D) (hδ : δ ≤ S.η)
    {x y : Rd 2} (hy : y ∈ S.connector) (hxy : dist x y ≤ δ) (hx0 : S.depth x ≤ 0) :
    x ∈ S.plug (3 * S.η) (-D) 0 := by
  have h := mem_plug_of_dist_le hS (connector_subset_plug hS hy) hxy
  have hδ0 : 0 ≤ δ := dist_nonneg.trans hxy
  exact ⟨h.1.trans (by linarith), by linarith [h.2.1], hx0⟩

/-- The depth is bounded below on bounded sets. -/
lemma neg_le_depth_of_mem_closedBall (hS : S.Valid) {R : ℝ} (hw1 : |S.w1 S.k - m S.k| ≤ L) {x : Rd 2}
    (hx : x ∈ closedBall m R) : -(R + L) ≤ S.depth x := by
  have h1 := abs_sub_coord_le_dist x m S.k
  rw [mem_closedBall] at hx
  unfold depth
  have h2 := neg_abs_le (S.σ * (x S.k - S.w1 S.k))
  rw [abs_sign_mul hS.sign] at h2
  have : |x S.k - S.w1 S.k| ≤ |x S.k - m S.k| + |S.w1 S.k - m S.k| := by
    have := abs_sub_le (x S.k) (m S.k) (S.w1 S.k)
    rwa [abs_sub_comm (m S.k)] at this
  linarith

end Stub

/-! ### The coordinate clamp (T4) -/

/-- The coordinatewise clamp onto `resBox m ℓ`. -/
def clampBox (m : Rd 2) (ℓ : ℝ) (x : Rd 2) : Rd 2 :=
  WithLp.toLp 2 fun i => max (m i - ℓ) (min (x i) (m i + ℓ))

section Clamp

variable {m : Rd 2} {ℓ : ℝ}

lemma clampBox_apply (m : Rd 2) (ℓ : ℝ) (x : Rd 2) (i : Fin 2) :
    clampBox m ℓ x i = max (m i - ℓ) (min (x i) (m i + ℓ)) := rfl

lemma continuous_clampBox : Continuous (clampBox m ℓ) := by
  unfold clampBox
  fun_prop

lemma clampBox_mem (hℓ : 0 ≤ ℓ) (x : Rd 2) : clampBox m ℓ x ∈ resBox m ℓ := by
  intro i
  rw [clampBox_apply, abs_le]
  constructor
  · linarith [le_max_left (m i - ℓ) (min (x i) (m i + ℓ))]
  · have := max_le (show m i - ℓ ≤ m i + ℓ by linarith) (min_le_right (x i) (m i + ℓ))
    linarith

lemma clampBox_coord_eq {x : Rd 2} {i : Fin 2} (h : |x i - m i| ≤ ℓ) : clampBox m ℓ x i = x i := by
  rw [clampBox_apply]
  rw [abs_le] at h
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The clamp fixes the box. -/
lemma clampBox_eq_self {x : Rd 2} (hx : x ∈ resBox m ℓ) : clampBox m ℓ x = x := by
  ext i
  exact clampBox_coord_eq (hx i)

/-- The clamp moves only out-of-range coordinates, onto the face on their side. -/
lemma clampBox_coord_cases (hℓ : 0 ≤ ℓ) (x : Rd 2) (i : Fin 2) :
    clampBox m ℓ x i = x i ∨ (clampBox m ℓ x i = m i + ℓ ∧ m i + ℓ < x i) ∨
      (clampBox m ℓ x i = m i - ℓ ∧ x i < m i - ℓ) := by
  rw [clampBox_apply]
  by_cases h1 : m i + ℓ < x i
  · right; left
    exact ⟨by rw [min_eq_right h1.le, max_eq_right (by linarith)], h1⟩
  · push Not at h1
    by_cases h2 : x i < m i - ℓ
    · right; right
      exact ⟨by rw [min_eq_left h1, max_eq_left h2.le], h2⟩
    · push Not at h2
      left
      rw [min_eq_left h1, max_eq_right h2]

lemma abs_clamp_sub_le (a b x y : ℝ) : |max a (min x b) - max a (min y b)| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max a (min x b) a (min y b)).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max x b y b).trans (max_le le_rfl (by simp))

/-- The clamp is `1`-Lipschitz. -/
lemma dist_clampBox_le (x y : Rd 2) : dist (clampBox m ℓ x) (clampBox m ℓ y) ≤ dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  rw [Real.dist_eq, Real.dist_eq, clampBox_apply, clampBox_apply]
  exact abs_clamp_sub_le _ _ _ _

/-- The clamp is the nearest-point map onto the box. -/
lemma dist_clampBox_le_of_mem (hℓ : 0 ≤ ℓ) (x : Rd 2) {z : Rd 2} (hz : z ∈ resBox m ℓ) :
    dist x (clampBox m ℓ x) ≤ dist x z := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  rw [Real.dist_eq, Real.dist_eq]
  have hzi := hz i
  rw [abs_le] at hzi
  rcases clampBox_coord_cases (m := m) hℓ x i with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · simp
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

/-- A clamped point within `ℓ`-range in a coordinate is unchanged there. -/
lemma clampBox_coord_eq_of_lt (hℓ : 0 ≤ ℓ) {x : Rd 2} {i : Fin 2}
    (h : |clampBox m ℓ x i - m i| < ℓ) : clampBox m ℓ x i = x i := by
  rcases clampBox_coord_cases (m := m) hℓ x i with h' | ⟨h', -⟩ | ⟨h', -⟩
  · exact h'
  · rw [h'] at h; simp [abs_of_nonneg hℓ] at h
  · rw [h'] at h; simp [abs_of_nonneg hℓ] at h

/-- The clamp of a path between two box points, as a path between the same points. -/
def clampPath {x y : Rd 2} (c : Path x y) (hx : x ∈ resBox m ℓ) (hy : y ∈ resBox m ℓ) : Path x y where
  toFun t := clampBox m ℓ (c t)
  continuous_toFun := continuous_clampBox.comp c.continuous
  source' := by simp [clampBox_eq_self hx]
  target' := by simp [clampBox_eq_self hy]

lemma clampPath_apply {x y : Rd 2} (c : Path x y) (hx : x ∈ resBox m ℓ) (hy : y ∈ resBox m ℓ)
    (t : unitInterval) : clampPath c hx hy t = clampBox m ℓ (c t) := rfl

lemma clampPath_mem (hℓ : 0 ≤ ℓ) {x y : Rd 2} (c : Path x y) (hx : x ∈ resBox m ℓ) (hy : y ∈ resBox m ℓ)
    (t : unitInterval) : clampPath c hx hy t ∈ resBox m ℓ := clampBox_mem hℓ _

end Clamp

namespace Stub

variable {S : Stub} {m : Rd 2}

/-- **Clamp and plugs** (§2.4 (4), §2.5): if the clamp of `x` onto `resBox m ℓ` lies in a plug whose width stays inside
the box's range in the other coordinate and whose top lies below the far face, then `x` lies in the plug, provided
`x` is not below the plug's bottom. -/
theorem mem_plug_of_clampBox_mem (hS : S.Valid) {ℓ wid lo hi : ℝ} (hℓ : 0 ≤ ℓ)
    (hwid : |S.p (oc S.k) - m (oc S.k)| + wid < ℓ) (hhi : hi < ℓ + S.σ * (m S.k - S.w1 S.k)) {x : Rd 2}
    (hx : clampBox m ℓ x ∈ S.plug wid lo hi) (hlo : lo ≤ S.depth x) : x ∈ S.plug wid lo hi := by
  obtain ⟨h1, h2, h3⟩ := hx
  -- the other coordinate is not clamped
  have hoc : clampBox m ℓ x (oc S.k) = x (oc S.k) := by
    apply clampBox_coord_eq_of_lt hℓ
    have := abs_sub_le (clampBox m ℓ x (oc S.k)) (S.p (oc S.k)) (m (oc S.k))
    linarith
  rw [hoc] at h1
  refine ⟨h1, hlo, ?_⟩
  rcases clampBox_coord_cases (m := m) hℓ x S.k with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · unfold depth at h3 ⊢; rw [h] at h3; exact h3
  · unfold depth at h3 ⊢
    rw [h] at h3
    rcases hS.sign with hσ | hσ <;> rw [hσ] at h3 hhi ⊢
    · linarith
    · linarith
  · unfold depth at h3 ⊢
    rw [h] at h3
    rcases hS.sign with hσ | hσ <;> rw [hσ] at h3 hhi ⊢
    · linarith
    · linarith

end Stub

/-! ### The two lead stubs -/

/-- Lead 0's stub: port `m - L u`, inward sign `domSign u`, lattice origin `ĝ₀ = gridRound ν o (γ 0)`, spacing `η`. -/
def leadStub0 (m u o : Rd 2) (L ν r η : ℝ) (γ : ℝ → Rd 2) : Stub :=
  ⟨domCoord u, domSign u, η, r, gridRound ν o (γ 0), m - L • u⟩

/-- Lead 1's stub: port `m + L u`, inward sign `-domSign u`, lattice origin `ĝ₁ = gridRound ν o (γ 1)`, spacing `η`. -/
def leadStub1 (m u o : Rd 2) (L ν r η : ℝ) (γ : ℝ → Rd 2) : Stub :=
  ⟨domCoord u, -domSign u, η, r, gridRound ν o (γ 1), m + L • u⟩

section LeadStubs

variable {m u o : Rd 2} {L ν r η : ℝ} {γ : ℝ → Rd 2}

lemma abs_domCoord_le_one {u : Rd 2} (hu : ‖u‖ = 1) : |u (domCoord u)| ≤ 1 :=
  (abs_coord_le_norm u _).trans hu.le

lemma portHyp_leadStub0 (hu : ‖u‖ = 1) (hL : 0 ≤ L) (hη : 0 < η) (hr : 0 ≤ r) :
    (leadStub0 m u o L ν r η γ).PortHyp m L := by
  have h1 := domSign_mul u
  have h2 := half_le_abs_domCoord hu
  have h3 := abs_domCoord_le_one hu
  have h4 := abs_oc_domCoord_le_three_quarters hu
  have e : domSign u * ((m - L • u) (domCoord u) - m (domCoord u)) = -(L * |u (domCoord u)|) := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← h1]; ring
  refine ⟨⟨domSign_cases u, hη, hr⟩, ?_, ?_, ?_⟩
  · show -L ≤ domSign u * ((m - L • u) (domCoord u) - m (domCoord u))
    rw [e]; nlinarith
  · show domSign u * ((m - L • u) (domCoord u) - m (domCoord u)) ≤ -(L / 2)
    rw [e]; nlinarith
  · show |(m - L • u) (oc (domCoord u)) - m (oc (domCoord u))| ≤ 3 * L / 4
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_sub_cancel_left, abs_neg, abs_mul,
      abs_of_nonneg hL]
    nlinarith

lemma portHyp_leadStub1 (hu : ‖u‖ = 1) (hL : 0 ≤ L) (hη : 0 < η) (hr : 0 ≤ r) :
    (leadStub1 m u o L ν r η γ).PortHyp m L := by
  have h1 := domSign_mul u
  have h2 := half_le_abs_domCoord hu
  have h3 := abs_domCoord_le_one hu
  have h4 := abs_oc_domCoord_le_three_quarters hu
  have e : -domSign u * ((m + L • u) (domCoord u) - m (domCoord u)) = -(L * |u (domCoord u)|) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← h1]; ring
  have hσ : -domSign u = 1 ∨ -domSign u = -1 := by
    rcases domSign_cases u with h | h <;> rw [h] <;> norm_num
  refine ⟨⟨hσ, hη, hr⟩, ?_, ?_, ?_⟩
  · show -L ≤ -domSign u * ((m + L • u) (domCoord u) - m (domCoord u))
    rw [e]; nlinarith
  · show -domSign u * ((m + L • u) (domCoord u) - m (domCoord u)) ≤ -(L / 2)
    rw [e]; nlinarith
  · show |(m + L • u) (oc (domCoord u)) - m (oc (domCoord u))| ≤ 3 * L / 4
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_nonneg hL]
    nlinarith

/-- Points on lead 0's port side and on lead 1's port side are different. -/
lemma ne_of_inward {η₀ η₁ : ℝ} (hL : 0 < L) {x x' : Rd 2}
    (hx : (leadStub0 m u o L ν r η₀ γ).σ * (x (leadStub0 m u o L ν r η₀ γ).k - m (domCoord u)) ≤ -(L / 4))
    (hx' : (leadStub1 m u o L ν r η₁ γ).σ * (x' (leadStub1 m u o L ν r η₁ γ).k - m (domCoord u)) ≤
      -(L / 4)) : x ≠ x' := by
  rintro rfl
  change domSign u * (x (domCoord u) - m (domCoord u)) ≤ -(L / 4) at hx
  change -domSign u * (x (domCoord u) - m (domCoord u)) ≤ -(L / 4) at hx'
  linarith

end LeadStubs

/-! ### Constants (§2.1, §2.2) -/

/-- The lattice spacing `h = ν⌈r/(2√2ν)⌉` of lead 1 (`H = 4h` for lead 0). -/
def leadSpacing (ν r : ℝ) : ℝ := ν * ⌈r / (2 * √2 * ν)⌉₊

lemma le_leadSpacing {ν r : ℝ} (hν : 0 < ν) : r / (2 * √2) ≤ leadSpacing ν r := by
  have h := Nat.le_ceil (r / (2 * √2 * ν))
  have hs : 0 < 2 * √2 := by positivity
  have := mul_le_mul_of_nonneg_left h hν.le
  have e : ν * (r / (2 * √2 * ν)) = r / (2 * √2) := by field_simp
  unfold leadSpacing
  linarith

lemma leadSpacing_lt {ν r : ℝ} (hν : 0 < ν) (hr : 0 ≤ r) : leadSpacing ν r < r / (2 * √2) + ν := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ r / (2 * √2 * ν) by positivity)
  have := mul_lt_mul_of_pos_left h hν
  have e : ν * (r / (2 * √2 * ν)) = r / (2 * √2) := by field_simp
  unfold leadSpacing
  rw [mul_add, e, mul_one] at this
  exact this

lemma leadSpacing_pos {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) : 0 < leadSpacing ν r :=
  lt_of_lt_of_le (by positivity) (le_leadSpacing (r := r) hν)

/-- The integer `M₁ = ⌈r/(2√2ν)⌉₊` of `h = ν M₁`. -/
lemma leadSpacing_eq (ν r : ℝ) : leadSpacing ν r = ν * (⌈r / (2 * √2 * ν)⌉₊ : ℕ) := rfl

lemma ceil_spacing_pos {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) : 0 < ⌈r / (2 * √2 * ν)⌉₊ :=
  Nat.ceil_pos.2 (by positivity)

/-- The spacings `h`, `H = 4h` (RB-LEAD2) and `H = 5h` (needed with the landed (DL) error `2η`, see the LEAD-DG
report) satisfy the constraints of `LeadChainsInput` when `ν ≤ r/500`: `r/(2√2) ≤ h ≤ 4h ≤ 3r/2`, `5h ≤ 2r`. -/
lemma leadSpacing_bounds {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) (hνr : ν ≤ r / 500) :
    r / (2 * √2) ≤ leadSpacing ν r ∧ leadSpacing ν r ≤ 2 * r ∧
      r / (2 * √2) ≤ 4 * leadSpacing ν r ∧ 4 * leadSpacing ν r ≤ 3 / 2 * r ∧
      5 * leadSpacing ν r ≤ 2 * r := by
  have h1 := le_leadSpacing (r := r) hν
  have h2 := leadSpacing_lt hν hr.le
  have hs : (141 / 100 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : r / (2 * √2) ≤ 9 / 25 * r := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h0 : 0 ≤ r / (2 * √2) := by positivity
  refine ⟨h1, by linarith, by linarith, by linarith, by linarith⟩

/-- The levels of RB-LEAD2 §2.4 (`λ' = 13r`, `μ = λ' + 5H`, `μ₁ = λ₀ = μ + 3H`) are `≤ 25 r` when `H ≤ 3r/2` and
`≤ 29 r` when `H ≤ 2r`; both are `≤ 40 r ≤ r_J` (`forty_leadR_le_rJ`). -/
lemma lead_levels_le {r H : ℝ} (hH : H ≤ 3 / 2 * r) : 13 * r + 5 * H + 3 * H ≤ 25 * r := by linarith

lemma lead_levels_le' {r H : ℝ} (hH : H ≤ 2 * r) : 13 * r + 5 * H + 3 * H ≤ 29 * r := by linarith

/-- `hνN` at `d = 2` gives `ν ≤ r/500` (in fact `ν ≤ r/3375`). -/
lemma nu_le_div_of_hνN {ν r : ℝ} (hr : 0 < r)
    (hνN : ν ≤ gpC0 2 * (r / (4 * √((2 : ℕ) : ℝ))) / (2 * (leadN 2 r : ℝ) + 5) ^ 3) : ν ≤ r / 500 := by
  have hc0 : 0 < gpC0 2 := HigherDimLQGContinuity.Routing.gpC0_pos (d := 2) (by norm_num)
  have hc1 : gpC0 2 ≤ (√((2 : ℕ) : ℝ))⁻¹ := HigherDimLQGContinuity.Routing.gpC0_le (d := 2) (by norm_num)
  have hs : 1 ≤ √((2 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; norm_num
  have hc1' : gpC0 2 ≤ 1 := hc1.trans (inv_le_one_of_one_le₀ hs)
  have hN : (5 : ℝ) ≤ leadN 2 r := by
    unfold HigherDimLQGContinuity.Routing.leadN; push_cast; linarith [Nat.cast_nonneg (α := ℝ)
      ⌊(16 * √((2 : ℕ) : ℝ) * 5 / (20 * r) + 2) ^ 2⌋₊]
  have hY : (3375 : ℝ) ≤ (2 * (leadN 2 r : ℝ) + 5) ^ 3 := by
    have : (15 : ℝ) ≤ 2 * (leadN 2 r : ℝ) + 5 := by linarith
    calc (3375 : ℝ) = 15 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 3
  have hX : gpC0 2 * (r / (4 * √((2 : ℕ) : ℝ))) ≤ r := by
    have : r / (4 * √((2 : ℕ) : ℝ)) ≤ r := div_le_self hr.le (by linarith)
    have h0 : 0 ≤ r / (4 * √((2 : ℕ) : ℝ)) := by positivity
    nlinarith
  have hX0 : 0 ≤ gpC0 2 * (r / (4 * √((2 : ℕ) : ℝ))) := by positivity
  calc ν ≤ _ := hνN
    _ ≤ gpC0 2 * (r / (4 * √((2 : ℕ) : ℝ))) / 3375 := div_le_div_of_nonneg_left hX0 (by norm_num) hY
    _ ≤ r / 3375 := div_le_div_of_nonneg_right hX (by norm_num)
    _ ≤ r / 500 := div_le_div_of_nonneg_left hr.le (by norm_num) (by norm_num)

section Junction

variable {A α β L t₀ : ℝ}

/-- `20 r ≤ U` (`ten_leadR_le`). -/
lemma twenty_leadR_le_leadU (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht₀ : 0 < t₀) (hL : 0 < L) (hL1 : L ≤ 1) : 20 * leadR A α β L t₀ ≤ leadU A β L t₀ := by
  have := HigherDimLQGContinuity.Routing.ten_leadR_le hA hα hα1 hβ hβ1 ht₀ hL hL1
  linarith

/-- The junction-set radius `r_J = c(2A, α, β) U^{1/(αβ)²}` equals `20·2^{1/(αβ)²} r`. -/
lemma rJ_eq :
    clearanceConst (2 * A) α β * leadU A β L t₀ ^ ((α * β) ^ 2)⁻¹ =
      20 * 2 ^ ((α * β) ^ 2)⁻¹ * leadR A α β L t₀ := by
  unfold leadR HigherDimLQGContinuity.Topology.polygonalClearanceConst
  have : (0 : ℝ) < 2 ^ ((α * β) ^ 2)⁻¹ := by positivity
  field_simp
  ring

/-- `r_J ≥ 40 r`. -/
lemma forty_leadR_le_rJ (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht₀ : 0 < t₀) (hL : 0 < L) :
    40 * leadR A α β L t₀ ≤ clearanceConst (2 * A) α β * leadU A β L t₀ ^ ((α * β) ^ 2)⁻¹ := by
  rw [rJ_eq]
  have hp := HigherDimLQGContinuity.Routing.inv_sq_ge_one hα hα1 hβ hβ1
  have h2 : (2 : ℝ) ≤ 2 ^ ((α * β) ^ 2)⁻¹ := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hp
    rwa [Real.rpow_one] at this
  have hr := HigherDimLQGContinuity.Routing.leadR_pos (α := α) (β := β) hA ht₀ hL
  nlinarith

/-- **Junction parameters** (§2.1): `clearance_params` at `(2A, U)`: with `r_J = c(2A,α,β)U^{1/(αβ)²}` and
`ρ = r_J + (2A)^{1+α}(2r_J)^{αβ}`, `ρ ≤ U/12` and a level `m` with `2A·2^{-mα} ≤ U/3`, `2A(2ρ + r_J)^β < 2^{-m}`. -/
lemma lead_junction_params (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht₀ : 0 < t₀) (hL : 0 < L) (hL1 : L ≤ 1) :
    let rJ := clearanceConst (2 * A) α β * leadU A β L t₀ ^ ((α * β) ^ 2)⁻¹
    let ρ := rJ + (2 * A) ^ (1 + α) * (2 * rJ) ^ (α * β)
    40 * leadR A α β L t₀ ≤ rJ ∧ 0 < rJ ∧ ρ ≤ leadU A β L t₀ / 12 ∧ ∃ lev : ℕ,
      2 * A * ((2 : ℝ)⁻¹ ^ lev) ^ α ≤ leadU A β L t₀ / 3 ∧
      2 * A * (2 * ρ + rJ) ^ β < (2 : ℝ)⁻¹ ^ lev := by
  intro rJ ρ
  have hU := HigherDimLQGContinuity.Routing.leadU_pos (β := β) (by linarith : (0 : ℝ) < A) ht₀ hL
  have hU1 : leadU A β L t₀ ≤ 1 :=
    HigherDimLQGContinuity.Routing.leadU_le_L.trans (by linarith)
  obtain ⟨h0, h1, lev, h2, h3⟩ := HigherDimLQGContinuity.Topology.clearance_params
    (A := 2 * A) (u := leadU A β L t₀) (r := rJ) (ρ := ρ) (by linarith) hα hα1 hβ hβ1 hU hU1 rfl rfl
  exact ⟨forty_leadR_le_rJ hA hα hα1 hβ hβ1 ht₀ hL, h0, h1, lev, h2, h3⟩

end Junction

/-! ### The interface with the lead constructions (packets (e), (f)) -/

/-- **A stub chain** (the output of packets (e)/(f) for one lead, §2.4–§2.5): a rook path `z 0 = w₂, …, z K = ĝ` on the
lattice `ĝ + ηℤ²` with distinct vertices, every vertex after `w₂` at depth `≥ η` (so the chain stays behind the stub,
§2.2 "every later vertex of lead i is required to have depth ≥ H_i"), coordinate margins `≥ r/√2` (so that the
homothety pre-image of `isLead_of_moves` stays in the box), and edges at distance `≥ 11 r` from `γ(I)` (the moves cost
at most `r`). The lead is `p, w₁, z 0, …, z K` (`leadSeq`, file `Assembly.lean`). -/
structure IsStubChain (S : Stub) (m : Rd 2) (L : ℝ) (I : Set ℝ) (γ : ℝ → Rd 2) (K : ℕ) (z : ℕ → Rd 2) :
    Prop where
  rook : IsRookPath S.η S.g z K
  start : z 0 = S.w2
  stop : z K = S.g
  depth_ge : ∀ j, 1 ≤ j → j ≤ K → S.η ≤ S.depth (z j)
  margin : ∀ j ≤ K, ∀ i, |z j i - m i| + S.r / √2 ≤ L
  clear : ∀ j < K, ∀ x ∈ segment ℝ (z j) (z (j + 1)), ∀ t ∈ I, 11 * S.r ≤ dist x (γ t)

/-- **The named input of packets (e)+(f)** (LEAD-EF): under the hypotheses of `LeadsInput 2`, lead 0's and lead 1's
lattice chains (spacings `νM₀`, `νM₁` in `[r/(2√2), 2r]`; RB-LEAD2 takes `M₁ = ⌈r/(2√2ν)⌉`, `M₀ = 4M₁`), attached to
the stubs `leadStub0`, `leadStub1`, with pairwise disjoint edges across the leads, and each chain disjoint from the
other lead's connector. -/
def LeadChainsInput : Prop :=
  ∀ {A α β : ℝ} (_hA : 1 ≤ A) (_hα : 0 < α) (_hα1 : α ≤ 1) (_hβ : 0 < β) (_hβ1 : β ≤ 1)
    {m : Rd 2} {L : ℝ} (_hL : 0 < L) (_hL1 : L ≤ 1) (_hbox : resBox m L ⊆ closedBall 0 4)
    {u : Rd 2} (_hu : ‖u‖ = 1) {ν : ℝ} {o : Rd 2}
    (_hν : 0 < ν) (_hp₀ : OnGrid ν o (m - L • u)) (_hp₁ : OnGrid ν o (m + L • u))
    {γ : ℝ → Rd 2} (_hγ : ArcModuli γ A α β)
    (_hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall m (L / 32)) {t₀ : ℝ} (_ht₀ : 0 < t₀)
    (_ht₀' : t₀ ≤ 1 / 6)
    (_hνN : ν ≤ gpC0 2 * (leadR A α β L t₀ / (4 * √((2 : ℕ) : ℝ))) /
      (2 * (leadN 2 (leadR A α β L t₀) : ℝ) + 5) ^ 3)
    (_hνr : √((2 : ℕ) : ℝ) * ν ≤ leadR A α β L t₀),
    ∃ (M₀ M₁ K₀ K₁ : ℕ) (z₀ z₁ : ℕ → Rd 2),
      0 < M₀ ∧ 0 < M₁ ∧
      leadR A α β L t₀ / (2 * √2) ≤ ν * M₀ ∧ ν * M₀ ≤ 2 * leadR A α β L t₀ ∧
      leadR A α β L t₀ / (2 * √2) ≤ ν * M₁ ∧ ν * M₁ ≤ 2 * leadR A α β L t₀ ∧
      IsStubChain (leadStub0 m u o L ν (leadR A α β L t₀) (ν * M₀) γ) m L (Icc t₀ 1) γ K₀ z₀ ∧
      IsStubChain (leadStub1 m u o L ν (leadR A α β L t₀) (ν * M₁) γ) m L (Icc 0 (1 - t₀)) γ K₁ z₁ ∧
      (∀ j < K₀, ∀ j' < K₁,
        Disjoint (segment ℝ (z₀ j) (z₀ (j + 1))) (segment ℝ (z₁ j') (z₁ (j' + 1)))) ∧
      (∀ j < K₀, Disjoint (segment ℝ (z₀ j) (z₀ (j + 1)))
        (leadStub1 m u o L ν (leadR A α β L t₀) (ν * M₁) γ).connector) ∧
      (∀ j' < K₁, Disjoint (segment ℝ (z₁ j') (z₁ (j' + 1)))
        (leadStub0 m u o L ν (leadR A α β L t₀) (ν * M₀) γ).connector)

end SmallParameterAllDim.R2.Routing
